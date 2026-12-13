/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.BassilySmithShuffleSeparationCore
import PNP.CMSApproximateRankUpperBound
import PNP.COSS24RandDecodeAndVerifierCore
import PNP.ConicalJuntaAndNonnegRankCore
import PNP.IK10MomentMethodChernoffCore
import PNP.KLLRX12InfoBoundHierarchyTheorem
import PNP.KLLRX12InfoComplexityAtlas
import PNP.KLLRX12RejectionCompressionCore
import PNP.KLLRX12ZeroCommRelaxedPartCore
import PNP.KMSY14SmoothRectNonnegRankCore
import PNP.LRT22EntropyAndInfoTheoryCore

/-!
# Equivalence of Approximate Nonnegative Rank & Smooth Rectangle Bound (`KMSY14`)

This module is the second of four modules formalizing the zero-black-box core of Gillat Kol,
Shay Moran, Amir Shpilka, and Amir Yehudayoff, *"Approximate Nonnegative Rank is Equivalent to
the Smooth Rectangle Bound"*, *ICALP 2014*, LNCS Vol. 8572, pp. 701–712
(`https://doi.org/10.1007/978-3-662-43948-7_58`), *Computational Complexity* **28**(1):1–25, 2019
(`https://doi.org/10.1007/s00037-018-0176-4`), and *ECCC TR14-046*
(`https://eccc.weizmann.ac.il/report/2014/046/`).

## Main Results

1. **Theorem 5 Direction 2 & Full Equivalence (`Section 1`):**
   - Proves exact finite `[0, 1]` Hoeffding concentration on `prodSeqProbDist`
     (`hoeffding_unit_interval_prodSeq_le`, tail `2 * exp (-2 * η² / k)`) via
     `COSS24RandDecodeAndVerifierCore.hoeffding_bernoulli_mgf`.
   - Samples `k = ⌈4 W² n / ε²⌉` independent rectangles from `srec¹_{ε/2}(f)` to construct an
     `ε`-approximating nonnegative rank-`k` matrix (`kmsy14_approxNonnegRank_le_twelve_srec1`,
     `kmsy14_log_approxNonnegRank_le_srec1`), assuming `1 ≤ n = |X × Y|` and
     `∃ x y, f x y = true` (`[KMSY14-E3]`).
   - Combines Direction 1 and Direction 2 into `kmsy14_thm5_equiv`:
     `srec¹_{3ε}(f) ≤ log₂ rk⁺_ε(M_f) ≤ 2 · srec¹_{ε/2}(f) + log₂(12 n / ε²)`.
2. **Minimax Bridge & Repaired `Corollary 6` (`Section 2`):**
   - Proves LP minimax `relaxedPart f ε = ⨆ μ, relaxedPartDist f μ ε` via finite-dimensional
     Hahn–Banach separation (`geometric_hahn_banach_closed_point`) in `Fin (q + q) → ℝ`.
   - Defines worst-case information complexity `infoComplexity f ε := ⨆ μ, infoComplexityDist f μ ε`
     with uniform upper bound `π₀.C` from `exists_zero_error_protocol`.
   - Proves the `C = 64` `Corollary 6` chain (`kmsy14_cor6_infoComplexity_lb`):
     `(ε² / 576) (log₂ prt̄_{2ε}(f) - 1) - ε / 3` and
     `(ε² / 1152) (log₂ rk⁺_{4ε}(M_f) - log₂(3 n / ε²)) - ε / 3 ≤ IC_D(f, ε)`, including the exact
     `+3`-bit sign repair `kmsy14_e2_cor6_sign_repair_witness` over `log₂(3 n / (8 ε²))`.
3. **Zero-Communication Compression (`Appendix C Eq. (12)`, `Section 3`):**
   - Constructs an explicit `ZeroCommProtocol X Y Bool` from `(1/6)`-smooth covers for `f` and
     `!f` with conditional acceptance `≥ 5/7 ≥ 2/3` and non-abort probability `≥ 5 / (6 W) ≥ 1 / (2 W)`,
     proving `CC^{zero}(f) ≤ log₂(rk⁺_{1/18}(M_f) + rk⁺_{1/18}(M_{!f})) + 1`.
-/

set_option autoImplicit false

namespace PNP.KMSY14ApproxNonnegEquivTheorem

open PNP.BassilySmithShuffleSeparationCore
open PNP.CMSApproximateRankUpperBound
open PNP.COSS24RandDecodeAndVerifierCore
open PNP.ConicalJuntaAndNonnegRankCore
open PNP.IK10MomentMethodChernoffCore
open PNP.KLLRX12InfoBoundHierarchyTheorem
open PNP.KLLRX12InfoComplexityAtlas
open PNP.KLLRX12RejectionCompressionCore
open PNP.KLLRX12ZeroCommRelaxedPartCore
open PNP.KMSY14SmoothRectNonnegRankCore
open PNP.LRT22EntropyAndInfoTheoryCore

/-! ## Section 1: Exact `[0, 1]` Hoeffding, `Theorem 5` Direction 2, & Full Equivalence -/

section Theorem5Direction2

private theorem probEvent_exists_le {Ω ι : Type*} [Fintype Ω] [Fintype ι]
    (D : ProbDist Ω) (P : ι → Ω → Prop)
    [∀ i, DecidablePred (P i)] [DecidablePred (fun ω => ∃ i : ι, P i ω)] :
    probEvent D (fun ω => ∃ i : ι, P i ω) ≤ ∑ i : ι, probEvent D (P i) := by
  unfold probEvent
  calc (∑ ω : Ω, if ∃ i : ι, P i ω then D.p ω else 0)
      ≤ ∑ ω : Ω, ∑ i : ι, (if P i ω then D.p ω else 0) := by
          refine Finset.sum_le_sum fun ω _ => ?_
          by_cases hex : ∃ i : ι, P i ω
          · obtain ⟨i₀, hi₀⟩ := hex
            have htrue : ∃ i : ι, P i ω := ⟨i₀, hi₀⟩
            simp only [htrue, ↓reduceIte]
            have hle : (if P i₀ ω then D.p ω else 0) ≤
                ∑ i : ι, if P i ω then D.p ω else 0 :=
              Finset.single_le_sum (f := fun i : ι => if P i ω then D.p ω else 0)
                (fun i _ => by split_ifs <;> [exact D.nonneg ω; exact le_rfl])
                (Finset.mem_univ i₀)
            simpa [hi₀] using hle
          · simp only [hex, ↓reduceIte]
            exact Finset.sum_nonneg fun i _ => by split_ifs <;> [exact D.nonneg ω; exact le_rfl]
    _ = ∑ i : ι, ∑ ω : Ω, if P i ω then D.p ω else 0 := Finset.sum_comm

private theorem indicator_mgf_le {α : Type*} [Fintype α] (D : ProbDist α)
    (b : α → Bool) (t : ℝ) :
    let X : α → ℝ := fun a => if b a = true then 1 else 0
    let p : ℝ := expect D X
    expect D (fun a => Real.exp (t * (X a - p))) ≤ Real.exp (t ^ 2 / 8) := by
  intro X p
  have hp_eq : p = ∑ a : α, if b a = true then D.p a else 0 := by
    dsimp only [p]
    unfold expect
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases ha : b a = true
    · simp [X, ha]
    · simp [X, ha]
  have hp0 : 0 ≤ p := by
    rw [hp_eq]
    exact Finset.sum_nonneg fun a _ => by split_ifs <;> [exact D.nonneg a; exact le_rfl]
  have hp1 : p ≤ 1 := by
    rw [hp_eq]
    calc ∑ a : α, (if b a = true then D.p a else 0)
        ≤ ∑ a : α, D.p a := Finset.sum_le_sum fun a _ => by
            split_ifs <;> [exact le_rfl; exact D.nonneg a]
      _ = 1 := D.sum_one
  have h1p_eq : 1 - p = ∑ a : α, if b a = true then 0 else D.p a := by
    rw [hp_eq, ← D.sum_one, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases ha : b a = true <;> simp [ha]
  have hexp_eq : expect D (fun a => Real.exp (t * (X a - p))) =
      (1 - p) * Real.exp (-t * p) + p * Real.exp (t * (1 - p)) := by
    unfold expect
    have hsplit := (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset α)
      (fun a => b a = true) (fun a => D.p a * Real.exp (t * (X a - p)))).symm
    rw [hsplit, add_comm]
    have ht : ∑ a ∈ Finset.univ.filter (fun a => b a = true),
        D.p a * Real.exp (t * (X a - p)) = p * Real.exp (t * (1 - p)) := by
      have h1 : ∀ a ∈ Finset.univ.filter (fun a => b a = true),
          D.p a * Real.exp (t * (X a - p)) = D.p a * Real.exp (t * (1 - p)) := fun a ha => by
        simp [X, (Finset.mem_filter.mp ha).2]
      rw [Finset.sum_congr rfl h1, ← Finset.sum_mul, Finset.sum_filter, hp_eq]
    have hf : ∑ a ∈ Finset.univ.filter (fun a => ¬ b a = true),
        D.p a * Real.exp (t * (X a - p)) = (1 - p) * Real.exp (-t * p) := by
      have h1 : ∀ a ∈ Finset.univ.filter (fun a => ¬ b a = true),
          D.p a * Real.exp (t * (X a - p)) = D.p a * Real.exp (-t * p) := fun a ha => by
        have hna := (Finset.mem_filter.mp ha).2
        simp [X, hna]
      rw [Finset.sum_congr rfl h1, ← Finset.sum_mul, Finset.sum_filter, h1p_eq]
      congr 1
      refine Finset.sum_congr rfl fun a _ => ?_
      by_cases ha : b a = true <;> simp [ha]
    rw [ht, hf]
  rw [hexp_eq]
  exact hoeffding_bernoulli_mgf hp0 hp1 t

/-- **Exact `[0, 1]` Hoeffding Concentration on `prodSeqProbDist` (`hoeffding_unit_interval_prodSeq_le`):**
For `k ≥ 1`, an i.i.d. product distribution `prodSeqProbDist α k (fun _ => D)`, a Boolean predicate
`b : α → Bool` with indicator `X a := if b a then 1 else 0` and mean `p := expect D X`, and `η ≥ 0`,
`Pr[|∑ i : Fin k, (X (f i) - p)| ≥ η] ≤ 2 * exp (-2 * η² / k)`. -/
theorem hoeffding_unit_interval_prodSeq_le {α : Type*} [Fintype α] {k : Nat} (hk : 1 ≤ k)
    (D : ProbDist α) (b : α → Bool) {η : ℝ} (hη : 0 ≤ η) :
    let X : α → ℝ := fun a => if b a = true then 1 else 0
    let p : ℝ := expect D X
    probEvent (prodSeqProbDist α k (fun _ => D))
      (fun f => η ≤ |∑ i : Fin k, (X (f i) - p)|) ≤
      2 * Real.exp (-2 * η ^ 2 / (k : ℝ)) := by
  intro X p
  let P := prodSeqProbDist α k (fun _ => D)
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have htail : ∀ s : ℝ, (s = 1 ∨ s = -1) →
      probEvent P (fun f => η ≤ ∑ i : Fin k, s * (X (f i) - p)) ≤
        Real.exp (-2 * η ^ 2 / (k : ℝ)) := by
    intro s hs
    let lam : ℝ := 4 * η / (k : ℝ)
    have hlam : 0 ≤ lam := by positivity
    have hmarkov : probEvent P (fun f => η ≤ ∑ i : Fin k, s * (X (f i) - p)) ≤
        Real.exp (-lam * η) *
          expect P (fun f => Real.exp (lam * ∑ i : Fin k, s * (X (f i) - p))) := by
      have h1 : ∀ f : Fin k → α, (if η ≤ ∑ i : Fin k, s * (X (f i) - p) then (1 : ℝ) else 0) ≤
          Real.exp (lam * (∑ i : Fin k, s * (X (f i) - p) - η)) := fun f => by
        by_cases hf : η ≤ ∑ i : Fin k, s * (X (f i) - p)
        · simp only [hf, ↓reduceIte]
          exact Real.one_le_exp (mul_nonneg hlam (sub_nonneg.mpr hf))
        · simp only [hf, ↓reduceIte]
          exact (Real.exp_pos _).le
      have hexp1 : probEvent P (fun f => η ≤ ∑ i : Fin k, s * (X (f i) - p)) ≤
          expect P (fun f => Real.exp (lam * (∑ i : Fin k, s * (X (f i) - p) - η))) := by
        calc probEvent P (fun f => η ≤ ∑ i : Fin k, s * (X (f i) - p))
            = expect P (fun f => if η ≤ ∑ i : Fin k, s * (X (f i) - p) then 1 else 0) := by
                unfold probEvent expect
                refine Finset.sum_congr rfl fun f _ => ?_
                by_cases hf : η ≤ ∑ i : Fin k, s * (X (f i) - p) <;> simp [hf]
          _ ≤ expect P (fun f => Real.exp (lam * (∑ i : Fin k, s * (X (f i) - p) - η))) :=
              expect_le_expect P h1
      have hpull : expect P (fun f => Real.exp (lam * (∑ i : Fin k, s * (X (f i) - p) - η))) =
          Real.exp (-lam * η) *
            expect P (fun f => Real.exp (lam * ∑ i : Fin k, s * (X (f i) - p))) := by
        rw [← expect_const_mul]
        refine Finset.sum_congr rfl fun f _ => ?_
        dsimp only
        congr 1
        rw [← Real.exp_add]
        congr 1; ring
      exact hexp1.trans_eq hpull
    have hprod : expect P (fun f => Real.exp (lam * ∑ i : Fin k, s * (X (f i) - p))) =
        ∏ i : Fin k, expect D (fun a => Real.exp ((lam * s) * (X a - p))) := by
      have hfg : (fun f : Fin k → α => Real.exp (lam * ∑ i : Fin k, s * (X (f i) - p))) =
          fun f => ∏ i : Fin k, Real.exp ((lam * s) * (X (f i) - p)) := by
        ext f
        rw [Finset.mul_sum, Real.exp_sum]
        refine Finset.prod_congr rfl fun i _ => ?_
        congr 1; ring
      rw [hfg]
      exact expect_prodSeqProbDist_prod k (fun _ => D)
        (fun _ a => Real.exp ((lam * s) * (X a - p)))
    have hmgf : ∏ _i : Fin k, expect D (fun a => Real.exp ((lam * s) * (X a - p))) ≤
        ∏ _i : Fin k, Real.exp (lam ^ 2 / 8) := by
      have hfac : expect D (fun a => Real.exp ((lam * s) * (X a - p))) ≤ Real.exp (lam ^ 2 / 8) := by
        have hsq : (lam * s) ^ 2 / 8 = lam ^ 2 / 8 := by
          rcases hs with rfl | rfl <;> ring
        exact (indicator_mgf_le D b (lam * s)).trans_eq (congrArg Real.exp hsq)
      have hfac_nn : 0 ≤ expect D (fun a => Real.exp ((lam * s) * (X a - p))) := by
        unfold expect
        exact Finset.sum_nonneg fun a _ => mul_nonneg (D.nonneg a) (Real.exp_pos _).le
      have hbind : ∀ S : Finset (Fin k),
          (∏ _i ∈ S, expect D (fun a => Real.exp ((lam * s) * (X a - p)))) ≤
            ∏ _i ∈ S, Real.exp (lam ^ 2 / 8) := fun S => by
        classical
        induction S using Finset.induction_on with
        | empty => simp
        | @insert i S hi ih =>
            rw [Finset.prod_insert hi, Finset.prod_insert hi]
            exact mul_le_mul hfac ih (Finset.prod_nonneg fun _ _ => hfac_nn)
              (Real.exp_pos _).le
      exact hbind Finset.univ
    have hprod_eq : (∏ _i : Fin k, Real.exp (lam ^ 2 / 8)) =
        Real.exp ((k : ℝ) * (lam ^ 2 / 8)) := by
      rw [Finset.prod_const, Finset.card_fin, ← Real.exp_nat_mul]
    have hcomb : Real.exp (-lam * η) * Real.exp ((k : ℝ) * (lam ^ 2 / 8)) =
        Real.exp (-2 * η ^ 2 / (k : ℝ)) := by
      rw [← Real.exp_add]
      congr 1
      dsimp only [lam]
      field_simp [hkpos.ne']
      ring
    calc probEvent P (fun f => η ≤ ∑ i : Fin k, s * (X (f i) - p))
        ≤ Real.exp (-lam * η) *
            expect P (fun f => Real.exp (lam * ∑ i : Fin k, s * (X (f i) - p))) := hmarkov
      _ = Real.exp (-lam * η) *
            ∏ _i : Fin k, expect D (fun a => Real.exp ((lam * s) * (X a - p))) := by rw [hprod]
      _ ≤ Real.exp (-lam * η) * Real.exp ((k : ℝ) * (lam ^ 2 / 8)) :=
          mul_le_mul_of_nonneg_left (hmgf.trans_eq hprod_eq) (Real.exp_pos _).le
      _ = Real.exp (-2 * η ^ 2 / (k : ℝ)) := hcomb
  have hup := htail 1 (Or.inl rfl)
  have hlo := htail (-1) (Or.inr rfl)
  have hcov : probEvent P (fun f => η ≤ |∑ i : Fin k, (X (f i) - p)|) ≤
      probEvent P (fun f => η ≤ ∑ i : Fin k, (1 : ℝ) * (X (f i) - p)) +
      probEvent P (fun f => η ≤ ∑ i : Fin k, (-1 : ℝ) * (X (f i) - p)) := by
    have hsub : probEvent P (fun f => η ≤ |∑ i : Fin k, (X (f i) - p)|) ≤
        probEvent P (fun f =>
          (η ≤ ∑ i : Fin k, (1 : ℝ) * (X (f i) - p)) ∨
          (η ≤ ∑ i : Fin k, (-1 : ℝ) * (X (f i) - p))) := by
      refine probEvent_mono P fun f hf => ?_
      rcases abs_cases (∑ i : Fin k, (X (f i) - p)) with ⟨habs, _⟩ | ⟨habs, _⟩
      · left
        have h1 : (∑ i : Fin k, (1 : ℝ) * (X (f i) - p)) = ∑ i : Fin k, (X (f i) - p) := by
          refine Finset.sum_congr rfl fun i _ => one_mul _
        rw [h1, ← habs]; exact hf
      · right
        have hsum_neg : ∑ i : Fin k, (-1 : ℝ) * (X (f i) - p) =
            -(∑ i : Fin k, (X (f i) - p)) := by
          rw [← Finset.mul_sum]; ring
        rw [hsum_neg, ← habs]; exact hf
    exact hsub.trans (probEvent_or_le P _ _)
  linarith

/-- **Theorem 5, Direction 2 (`kmsy14_approxNonnegRank_le_twelve_srec1`):**
For every Boolean function `f : X → Y → Bool`, `0 < ε < 1`, `n := Fintype.card (X × Y) ≥ 1`, and
`1`-inhabited `f` (`∃ x y, f x y = true`):
`rk⁺_ε(M_f) ≤ (12 * n / ε²) * srec1Weight f (ε / 2)²`. -/
theorem kmsy14_approxNonnegRank_le_twelve_srec1 {X Y : Type} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] (f : X → Y → Bool) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (h1 : ∃ x y, f x y = true) :
    (approxNonnegRank ε (commMatrix ℝ f) : ℝ) ≤
      12 * (Fintype.card (X × Y) : ℝ) / ε ^ 2 * (srec1Weight f (ε / 2)) ^ 2 := by
  have hn_pos : 1 ≤ Fintype.card (X × Y) := by
    obtain ⟨x₀, y₀, _⟩ := h1
    have : Nonempty (X × Y) := ⟨(x₀, y₀)⟩
    exact Fintype.card_pos (α := X × Y)
  let n : Nat := Fintype.card (X × Y)
  have hn_real : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_pos
  have hn_pos_real : (0 : ℝ) < (n : ℝ) := by linarith
  have hε2_pos : 0 < ε / 2 := by linarith
  obtain ⟨w, hw_feas, hw_sum⟩ := exists_srec1Weight_optimal f hε2_pos.le
  let W : ℝ := srec1Weight f (ε / 2)
  have hW_lb : 1 - ε / 2 ≤ W := one_sub_eps_le_srec1Weight hε2_pos.le h1
  have hW_half : (1 / 2 : ℝ) ≤ W := by linarith
  have hW_pos : 0 < W := by linarith
  have hw_sum' : ∑ R : Rect X Y, w R = W := hw_sum
  let D : ProbDist (Rect X Y) :=
    { p := fun R => w R / W
      nonneg := fun R => div_nonneg (hw_feas.nonneg R) hW_pos.le
      sum_one := by rw [← Finset.sum_div, hw_sum', div_self hW_pos.ne'] }
  let kReal : ℝ := 4 * W ^ 2 * (n : ℝ) / ε ^ 2
  have hkReal_ge1 : 1 ≤ kReal := by
    have h4W : 1 ≤ 4 * W ^ 2 := by nlinarith
    have hnum : ε ^ 2 ≤ 4 * W ^ 2 * (n : ℝ) := by
      have hε_sq : ε ^ 2 ≤ 1 := by nlinarith
      exact hε_sq.trans (by nlinarith)
    dsimp only [kReal]
    rwa [one_le_div (by positivity)]
  let k : Nat := Nat.ceil kReal
  have hk_ge_real : kReal ≤ (k : ℝ) := Nat.le_ceil kReal
  have hk_pos : 1 ≤ k := Nat.one_le_cast.mp (hkReal_ge1.trans hk_ge_real)
  have hk_pos_real : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_pos
  have hk_le_bound : (k : ℝ) ≤ 12 * (n : ℝ) / ε ^ 2 * W ^ 2 := by
    have hceil_lt : (k : ℝ) < kReal + 1 := Nat.ceil_lt_add_one (by linarith)
    have h1_le : (k : ℝ) ≤ 2 * kReal := by linarith
    have hk2 : 2 * kReal = 8 * ((n : ℝ) / ε ^ 2 * W ^ 2) := by
      dsimp only [kReal]; ring
    have hnn : 0 ≤ (n : ℝ) / ε ^ 2 * W ^ 2 := by positivity
    calc (k : ℝ) ≤ 2 * kReal := h1_le
      _ = 8 * ((n : ℝ) / ε ^ 2 * W ^ 2) := hk2
      _ ≤ 12 * ((n : ℝ) / ε ^ 2 * W ^ 2) := by nlinarith
      _ = 12 * (n : ℝ) / ε ^ 2 * W ^ 2 := by ring
  let P : ProbDist (Fin k → Rect X Y) := prodSeqProbDist (Rect X Y) k (fun _ => D)
  let ind : X × Y → Rect X Y → ℝ := fun xy R => if rectMem R xy then 1 else 0
  let approxMat : (Fin k → Rect X Y) → Matrix X Y ℝ := fun Rs x y =>
    (W / (k : ℝ)) * ∑ i : Fin k, ind (x, y) (Rs i)
  have hrank : ∀ Rs : Fin k → Rect X Y, HasNonnegRank (approxMat Rs) k := fun Rs => by
    let u : Fin k → X → ℝ := fun i x => if x ∈ (Rs i).1 then W / (k : ℝ) else 0
    let v : Fin k → Y → ℝ := fun i y => if y ∈ (Rs i).2 then 1 else 0
    refine ⟨u, v, fun i x => by dsimp only [u]; split_ifs <;> positivity,
      fun i y => by dsimp only [v]; split_ifs <;> positivity, ?_⟩
    ext x y
    simp only [Matrix.sum_apply, Matrix.vecMulVec_apply, approxMat, ind, rectMem, u, v]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hx : x ∈ (Rs i).1 <;> by_cases hy : y ∈ (Rs i).2 <;> simp [hx, hy]
  let Bad : X × Y → (Fin k → Rect X Y) → Prop := fun xy Rs =>
    ε / 2 ≤ |∑ i : Fin k, (W / (k : ℝ)) * (ind xy (Rs i) - expect D (ind xy))|
  have hbad_pt : ∀ xy : X × Y, probEvent P (Bad xy) ≤ 2 * Real.exp (-2 * (n : ℝ)) := fun xy => by
    let η : ℝ := (k : ℝ) * ε / (2 * W)
    have hη_nn : 0 ≤ η := by positivity
    have hhoef := hoeffding_unit_interval_prodSeq_le hk_pos D (fun R => decide (rectMem R xy)) hη_nn
    have hind_eq : (fun R : Rect X Y => if decide (rectMem R xy) = true then (1 : ℝ) else 0) = ind xy := by
      ext R; simp [ind]
    rw [hind_eq] at hhoef
    have hmono : probEvent P (Bad xy) ≤
        probEvent P (fun Rs => η ≤ |∑ i : Fin k, (ind xy (Rs i) - expect D (ind xy))|) := by
      refine probEvent_mono P fun Rs hRs => ?_
      dsimp only [Bad] at hRs
      rw [← Finset.mul_sum, abs_mul, abs_of_pos (div_pos hW_pos hk_pos_real)] at hRs
      have hdiv_le : η ≤ (W / (k : ℝ))⁻¹ * (W / (k : ℝ)) *
          |∑ i : Fin k, (ind xy (Rs i) - expect D (ind xy))| := by
        have h1 : η = (W / (k : ℝ))⁻¹ * (ε / 2) := by
          dsimp only [η]; field_simp [hW_pos.ne', hk_pos_real.ne']
        rw [h1, mul_assoc]
        exact mul_le_mul_of_nonneg_left hRs (by positivity)
      have hid1 : (W / (k : ℝ))⁻¹ * (W / (k : ℝ)) = 1 :=
        inv_mul_cancel₀ (div_pos hW_pos hk_pos_real).ne'
      rwa [hid1, one_mul] at hdiv_le
    have hexp_le : Real.exp (-2 * η ^ 2 / (k : ℝ)) ≤ Real.exp (-2 * (n : ℝ)) := by
      apply Real.exp_le_exp.mpr
      have hk_id : -2 * η ^ 2 / (k : ℝ) = -((k : ℝ) * ε ^ 2 / (2 * W ^ 2)) := by
        dsimp only [η]; field_simp [hW_pos.ne', hk_pos_real.ne']
      rw [hk_id]
      have hge2n : 2 * (n : ℝ) ≤ (k : ℝ) * ε ^ 2 / (2 * W ^ 2) := by
        have h1 : 4 * W ^ 2 * (n : ℝ) ≤ (k : ℝ) * ε ^ 2 := (div_le_iff₀ (by positivity)).mp hk_ge_real
        rw [le_div_iff₀ (by positivity)]
        linarith
      linarith
    exact hmono.trans (hhoef.trans (mul_le_mul_of_nonneg_left hexp_le (by norm_num)))
  have hbad_sum : probEvent P (fun Rs => ∃ xy : X × Y, Bad xy Rs) < 1 := by
    have h1 : probEvent P (fun Rs => ∃ xy : X × Y, Bad xy Rs) ≤
        ∑ xy : X × Y, 2 * Real.exp (-2 * (n : ℝ)) :=
      (probEvent_exists_le P Bad).trans (Finset.sum_le_sum fun xy _ => hbad_pt xy)
    have h2 : ∑ _xy : X × Y, (2 : ℝ) * Real.exp (-2 * (n : ℝ)) =
        2 * (n : ℝ) * Real.exp (-2 * (n : ℝ)) := by
      simp [Finset.sum_const, nsmul_eq_mul, n]; ring
    have hexp_gt : 2 * (n : ℝ) < Real.exp (2 * (n : ℝ)) := by
      have hadd := Real.add_one_le_exp (n : ℝ)
      have hsq : ((n : ℝ) + 1) ^ 2 ≤ (Real.exp (n : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (by linarith) hadd 2
      have hsq_exp : (Real.exp (n : ℝ)) ^ 2 = Real.exp (2 * (n : ℝ)) := by
        rw [sq, ← Real.exp_add]; congr 1; ring
      have hstrict : 2 * (n : ℝ) < ((n : ℝ) + 1) ^ 2 := by nlinarith
      linarith
    have hlt1 : 2 * (n : ℝ) * Real.exp (-2 * (n : ℝ)) < 1 := by
      rw [show (-2 : ℝ) * (n : ℝ) = -(2 * (n : ℝ)) by ring, Real.exp_neg, ← div_eq_mul_inv,
        div_lt_one (Real.exp_pos _)]
      exact hexp_gt
    exact h1.trans_lt (h2.trans_lt hlt1)
  have hgood_pos : 0 < probEvent P (fun Rs => ¬ ∃ xy : X × Y, Bad xy Rs) := by
    rw [probEvent_not]
    linarith
  have hex_good : ∃ Rs : Fin k → Rect X Y, ¬ ∃ xy : X × Y, Bad xy Rs := by
    by_contra hnone; push Not at hnone
    have h0 : probEvent P (fun Rs => ¬ ∃ xy : X × Y, Bad xy Rs) = 0 := by
      unfold probEvent
      exact Finset.sum_eq_zero fun Rs _ => by simp [hnone Rs]
    linarith
  obtain ⟨Rs, hRs_good⟩ := hex_good
  have hgood_all : ∀ xy : X × Y,
      |∑ i : Fin k, (W / (k : ℝ)) * (ind xy (Rs i) - expect D (ind xy))| < ε / 2 := fun xy => by
    by_contra hge
    exact hRs_good ⟨xy, not_lt.mp hge⟩
  have hexpect_eq : ∀ xy : X × Y,
      W * expect D (ind xy) = ∑ R : Rect X Y, if rectMem R xy then w R else 0 := fun xy => by
    unfold expect
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun R _ => ?_
    dsimp only [D, ind]
    by_cases hm : rectMem R xy
    · simp only [hm, ↓reduceIte, mul_one]; field_simp [hW_pos.ne']
    · simp only [hm, ↓reduceIte, mul_zero]
  have happ : HasApproxNonnegRankLe (commMatrix ℝ f) ε k := by
    refine ⟨approxMat Rs, hrank Rs, fun x y => ?_⟩
    have hdev := hgood_all (x, y)
    have hsum_eq : ∑ i : Fin k, (W / (k : ℝ)) * (ind (x, y) (Rs i) - expect D (ind (x, y))) =
        approxMat Rs x y - ∑ R : Rect X Y, if rectMem R (x, y) then w R else 0 := by
      have h1 : ∑ i : Fin k, (W / (k : ℝ)) * (ind (x, y) (Rs i) - expect D (ind (x, y))) =
          (W / (k : ℝ)) * ∑ i : Fin k, ind (x, y) (Rs i) -
            (W / (k : ℝ)) * ((k : ℝ) * expect D (ind (x, y))) := by
        simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
          Finset.mul_sum]
        congr 1; ring
      rw [h1, ← hexpect_eq (x, y)]
      have h2 : (W / (k : ℝ)) * ((k : ℝ) * expect D (ind (x, y))) = W * expect D (ind (x, y)) := by
        field_simp [hk_pos_real.ne']
      rw [h2]
    rw [hsum_eq] at hdev
    have herr_w : |((∑ R : Rect X Y, if rectMem R (x, y) then w R else 0) -
        commMatrix ℝ f x y)| ≤ ε / 2 := by
      by_cases hf : f x y = true
      · have hcomm : commMatrix ℝ f x y = 1 := by simp [commMatrix, hf]
        have hlo := hw_feas.lower_z0 (x, y) (Finset.mem_univ _) hf
        have hhi := hw_feas.upper_z0 (x, y) (Finset.mem_univ _) hf
        rw [hcomm, abs_sub_le_iff]
        exact ⟨by linarith, by linarith⟩
      · have hff : f x y = false := Bool.eq_false_iff.mpr hf
        have hcomm : commMatrix ℝ f x y = 0 := by simp [commMatrix, hff]
        have hhi := hw_feas.upper_other (x, y) (Finset.mem_univ _) hf
        have hlo : 0 ≤ ∑ R : Rect X Y, if rectMem R (x, y) then w R else 0 :=
          Finset.sum_nonneg fun R _ => by split_ifs <;> [exact hw_feas.nonneg R; exact le_rfl]
        rw [hcomm, sub_zero, abs_of_nonneg hlo]
        exact hhi
    have htri : |approxMat Rs x y - commMatrix ℝ f x y| ≤
        |approxMat Rs x y - ∑ R : Rect X Y, if rectMem R (x, y) then w R else 0| +
        |(∑ R : Rect X Y, if rectMem R (x, y) then w R else 0) - commMatrix ℝ f x y| := by
      have hid : approxMat Rs x y - commMatrix ℝ f x y =
          (approxMat Rs x y - ∑ R : Rect X Y, if rectMem R (x, y) then w R else 0) +
          ((∑ R : Rect X Y, if rectMem R (x, y) then w R else 0) - commMatrix ℝ f x y) := by ring
      rw [hid]
      exact abs_add_le _ _
    linarith
  have hrk_le : (approxNonnegRank ε (commMatrix ℝ f) : ℝ) ≤ (k : ℝ) := by
    exact_mod_cast approxNonnegRank_le_of_witness happ
  exact hrk_le.trans hk_le_bound

/-- **Theorem 5, Direction 2 (Log Form, `kmsy14_log_approxNonnegRank_le_srec1`):**
For every Boolean function `f : X → Y → Bool`, `0 < ε < 1`, and `∃ x y, f x y = true`:
`log₂(rk⁺_ε(M_f)) ≤ 2 · srec¹_{ε/2}(f) + log₂(12 · |X × Y| / ε²)`. -/
theorem kmsy14_log_approxNonnegRank_le_srec1 {X Y : Type} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] (f : X → Y → Bool) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (h1 : ∃ x y, f x y = true) :
    log2 (approxNonnegRank ε (commMatrix ℝ f) : ℝ) ≤
      2 * logSrec1 f (ε / 2) + log2 (12 * (Fintype.card (X × Y) : ℝ) / ε ^ 2) := by
  have hrk_pos : (0 : ℝ) < (approxNonnegRank ε (commMatrix ℝ f) : ℝ) :=
    Nat.cast_pos.mpr (approxNonnegRank_pos_of_true hε0.le hε1 h1)
  have hW_pos : 0 < srec1Weight f (ε / 2) := srec1Weight_pos (by linarith) (by linarith) h1
  obtain ⟨x₀, y₀, _⟩ := h1
  have : Nonempty (X × Y) := ⟨(x₀, y₀)⟩
  have hn_pos : (0 : ℝ) < (Fintype.card (X × Y) : ℝ) :=
    Nat.cast_pos.mpr (Fintype.card_pos (α := X × Y))
  have hc_pos : 0 < 12 * (Fintype.card (X × Y) : ℝ) / ε ^ 2 := by positivity
  have hle := kmsy14_approxNonnegRank_le_twelve_srec1 f hε0 hε1 ⟨x₀, y₀, ‹_›⟩
  have hlog := log2_le_log2 hrk_pos hle
  have hsplit : log2 (12 * (Fintype.card (X × Y) : ℝ) / ε ^ 2 * (srec1Weight f (ε / 2)) ^ 2) =
      2 * logSrec1 f (ε / 2) + log2 (12 * (Fintype.card (X × Y) : ℝ) / ε ^ 2) := by
    unfold logSrec1 log2
    have hlog_mul := Real.log_mul hc_pos.ne' (pow_pos hW_pos 2).ne'
    have hlog_pow := Real.log_pow (srec1Weight f (ε / 2)) 2
    rw [hlog_mul, hlog_pow]
    push_cast
    ring
  exact hlog.trans_eq hsplit

/-- **KMSY14 Theorem 5 (`kmsy14_thm5_equiv`):**
Under `0 < ε < 1` and `1`-inhabitedness (`∃ x y, f x y = true`):
`srec¹_{3ε}(f) ≤ log₂(rk⁺_ε(M_f)) ≤ 2 · srec¹_{ε/2}(f) + log₂(12 · |X × Y| / ε²)`. -/
theorem kmsy14_thm5_equiv {X Y : Type} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] (f : X → Y → Bool) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (h1 : ∃ x y, f x y = true) :
    logSrec1 f (3 * ε) ≤ log2 (approxNonnegRank ε (commMatrix ℝ f) : ℝ) ∧
      log2 (approxNonnegRank ε (commMatrix ℝ f) : ℝ) ≤
        2 * logSrec1 f (ε / 2) + log2 (12 * (Fintype.card (X × Y) : ℝ) / ε ^ 2) :=
  ⟨kmsy14_srec1_le_log_approxNonnegRank f hε0, kmsy14_log_approxNonnegRank_le_srec1 f hε0 hε1 h1⟩

end Theorem5Direction2

/-! ## Section 2: Finite-Dimensional Minimax (`prt̄_ε = sup_μ prt̄_ε^μ`) & Repaired `Corollary 6` -/

section MinimaxAndCorollary6

private theorem continuous_finset_sum_local {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous fun a => ∑ i ∈ s, f i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact continuous_const
  | @insert i s hi ih =>
      simp_rw [Finset.sum_insert hi]
      exact (hf i (Finset.mem_insert_self _ _)).add
        (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

private theorem isClosed_setOf_forall_local {ι α : Type*} [TopologicalSpace α] {P : ι → α → Prop}
    (hP : ∀ i, IsClosed { x : α | P i x }) :
    IsClosed { x : α | ∀ i, P i x } := by
  have heq : { x : α | ∀ i, P i x } = ⋂ i, { x : α | P i x } := by ext x; simp
  rw [heq]
  exact isClosed_iInter hP

-- Abstract-dimension `(w, c, d)` polytope inside `Fin (p + (q + q)) → ℝ`, keeping `IsCompact`
-- completely decoupled from `Rect X Y` / `X × Y` `whnf` unfolding.
private noncomputable def primalImageSet {p q : Nat} (A C : Fin q → Fin p → ℝ)
    (M B : ℝ) : Set (Fin (q + q) → ℝ) :=
  { cd | ∃ w : Fin p → ℝ,
      (∀ i, 0 ≤ w i) ∧ (∑ i : Fin p, w i ≤ M) ∧
      (∀ j : Fin q, 0 ≤ cd (Fin.castAdd q j) ∧ cd (Fin.castAdd q j) ≤ B ∧
        cd (Fin.castAdd q j) ≤ ∑ i : Fin p, A j i * w i) ∧
      (∀ j : Fin q, 0 ≤ cd (Fin.natAdd q j) ∧ cd (Fin.natAdd q j) ≤ B ∧
        ∑ i : Fin p, C j i * w i ≤ cd (Fin.natAdd q j)) }

private theorem primalImageSet_zero_mem {p q : Nat} (A C : Fin q → Fin p → ℝ)
    {M B : ℝ} (hM : 0 ≤ M) (hB : 0 ≤ B) :
    (0 : Fin (q + q) → ℝ) ∈ primalImageSet A C M B := by
  refine ⟨0, fun _ => le_rfl, by simp [hM], fun j => ?_, fun j => ?_⟩
  · simp [hB]
  · simp [hB]

private theorem primalImageSet_convex {p q : Nat} (A C : Fin q → Fin p → ℝ) (M B : ℝ) :
    Convex ℝ (primalImageSet A C M B) := by
  intro cd₁ hcd₁ cd₂ hcd₂ a b ha hb hab
  obtain ⟨w₁, hw₁0, hw₁M, hc₁, hd₁⟩ := hcd₁
  obtain ⟨w₂, hw₂0, hw₂M, hc₂, hd₂⟩ := hcd₂
  refine ⟨a • w₁ + b • w₂, fun i => add_nonneg (mul_nonneg ha (hw₁0 i)) (mul_nonneg hb (hw₂0 i)),
    ?_, fun j => ?_, fun j => ?_⟩
  · calc ∑ i : Fin p, (a * w₁ i + b * w₂ i)
        = a * (∑ i, w₁ i) + b * (∑ i, w₂ i) := by
          simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ ≤ a * M + b * M := add_le_add (mul_le_mul_of_nonneg_left hw₁M ha)
          (mul_le_mul_of_nonneg_left hw₂M hb)
      _ = M := by
          calc a * M + b * M = (a + b) * M := by ring
            _ = 1 * M := by rw [hab]
            _ = M := one_mul M
  · refine ⟨add_nonneg (mul_nonneg ha (hc₁ j).1) (mul_nonneg hb (hc₂ j).1), ?_, ?_⟩
    · calc a * cd₁ (Fin.castAdd q j) + b * cd₂ (Fin.castAdd q j)
          ≤ a * B + b * B := add_le_add (mul_le_mul_of_nonneg_left (hc₁ j).2.1 ha)
              (mul_le_mul_of_nonneg_left (hc₂ j).2.1 hb)
        _ = B := by
            calc a * B + b * B = (a + b) * B := by ring
              _ = 1 * B := by rw [hab]
              _ = B := one_mul B
    · calc a * cd₁ (Fin.castAdd q j) + b * cd₂ (Fin.castAdd q j)
          ≤ a * (∑ i, A j i * w₁ i) + b * (∑ i, A j i * w₂ i) :=
            add_le_add (mul_le_mul_of_nonneg_left (hc₁ j).2.2 ha)
              (mul_le_mul_of_nonneg_left (hc₂ j).2.2 hb)
        _ = ∑ i, A j i * (a * w₁ i + b * w₂ i) := by
            simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ => by ring
  · refine ⟨add_nonneg (mul_nonneg ha (hd₁ j).1) (mul_nonneg hb (hd₂ j).1), ?_, ?_⟩
    · calc a * cd₁ (Fin.natAdd q j) + b * cd₂ (Fin.natAdd q j)
          ≤ a * B + b * B := add_le_add (mul_le_mul_of_nonneg_left (hd₁ j).2.1 ha)
              (mul_le_mul_of_nonneg_left (hd₂ j).2.1 hb)
        _ = B := by
            calc a * B + b * B = (a + b) * B := by ring
              _ = 1 * B := by rw [hab]
              _ = B := one_mul B
    · calc ∑ i : Fin p, C j i * (a * w₁ i + b * w₂ i)
          = a * (∑ i, C j i * w₁ i) + b * (∑ i, C j i * w₂ i) := by
            simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ => by ring
        _ ≤ a * cd₁ (Fin.natAdd q j) + b * cd₂ (Fin.natAdd q j) :=
            add_le_add (mul_le_mul_of_nonneg_left (hd₁ j).2.2 ha)
              (mul_le_mul_of_nonneg_left (hd₂ j).2.2 hb)

private theorem primalImageSet_isClosed {p q : Nat} (A C : Fin q → Fin p → ℝ)
    {M B : ℝ} (_hM : 0 ≤ M) (_hB : 0 ≤ B) :
    IsClosed (primalImageSet A C M B) := by
  let T : Set (Fin (p + (q + q)) → ℝ) :=
    { x | (∀ i : Fin p, 0 ≤ x (Fin.castAdd (q + q) i)) ∧
      (∑ i : Fin p, x (Fin.castAdd (q + q) i) ≤ M) ∧
      (∀ j : Fin q, 0 ≤ x (Fin.natAdd p (Fin.castAdd q j))) ∧
      (∀ j : Fin q, x (Fin.natAdd p (Fin.castAdd q j)) ≤ B) ∧
      (∀ j : Fin q, x (Fin.natAdd p (Fin.castAdd q j)) ≤
        ∑ i : Fin p, A j i * x (Fin.castAdd (q + q) i)) ∧
      (∀ j : Fin q, 0 ≤ x (Fin.natAdd p (Fin.natAdd q j))) ∧
      (∀ j : Fin q, x (Fin.natAdd p (Fin.natAdd q j)) ≤ B) ∧
      (∀ j : Fin q, ∑ i : Fin p, C j i * x (Fin.castAdd (q + q) i) ≤
        x (Fin.natAdd p (Fin.natAdd q j))) }
  have hT_sub : T ⊆ Set.pi Set.univ fun _ => Set.Icc 0 (max M B) := fun x hx idx _ => by
    refine Fin.addCases (fun i => ?_) (fun r => ?_) idx
    · refine ⟨hx.1 i, ?_⟩
      have hle := Finset.single_le_sum (fun i' _ => hx.1 i') (Finset.mem_univ i)
      exact (hle.trans hx.2.1).trans (le_max_left M B)
    · refine Fin.addCases (fun j => ?_) (fun j => ?_) r
      · exact ⟨hx.2.2.1 j, (hx.2.2.2.1 j).trans (le_max_right M B)⟩
      · exact ⟨hx.2.2.2.2.2.1 j, (hx.2.2.2.2.2.2.1 j).trans (le_max_right M B)⟩
  have hT_closed : IsClosed T := by
    have hc_sum : Continuous fun x : Fin (p + (q + q)) → ℝ =>
        ∑ i : Fin p, x (Fin.castAdd (q + q) i) :=
      continuous_finset_sum_local Finset.univ _ fun i _ => continuous_apply _
    have hc_lin : ∀ (M0 : Fin q → Fin p → ℝ) (j : Fin q),
        Continuous fun x : Fin (p + (q + q)) → ℝ =>
          ∑ i : Fin p, M0 j i * x (Fin.castAdd (q + q) i) := fun M0 j =>
      continuous_finset_sum_local Finset.univ _ fun i _ =>
        continuous_const.mul (continuous_apply _)
    have h1 : IsClosed { x : Fin (p + (q + q)) → ℝ | ∀ i : Fin p, 0 ≤ x (Fin.castAdd (q + q) i) } :=
      isClosed_setOf_forall_local fun i => isClosed_le continuous_const (continuous_apply _)
    have h2 : IsClosed { x : Fin (p + (q + q)) → ℝ | ∑ i : Fin p, x (Fin.castAdd (q + q) i) ≤ M } :=
      isClosed_le hc_sum continuous_const
    have h3 : IsClosed { x : Fin (p + (q + q)) → ℝ |
        ∀ j : Fin q, 0 ≤ x (Fin.natAdd p (Fin.castAdd q j)) } :=
      isClosed_setOf_forall_local fun j => isClosed_le continuous_const (continuous_apply _)
    have h4 : IsClosed { x : Fin (p + (q + q)) → ℝ |
        ∀ j : Fin q, x (Fin.natAdd p (Fin.castAdd q j)) ≤ B } :=
      isClosed_setOf_forall_local fun j => isClosed_le (continuous_apply _) continuous_const
    have h5 : IsClosed { x : Fin (p + (q + q)) → ℝ | ∀ j : Fin q,
        x (Fin.natAdd p (Fin.castAdd q j)) ≤ ∑ i : Fin p, A j i * x (Fin.castAdd (q + q) i) } :=
      isClosed_setOf_forall_local fun j => isClosed_le (continuous_apply _) (hc_lin A j)
    have h6 : IsClosed { x : Fin (p + (q + q)) → ℝ |
        ∀ j : Fin q, 0 ≤ x (Fin.natAdd p (Fin.natAdd q j)) } :=
      isClosed_setOf_forall_local fun j => isClosed_le continuous_const (continuous_apply _)
    have h7 : IsClosed { x : Fin (p + (q + q)) → ℝ |
        ∀ j : Fin q, x (Fin.natAdd p (Fin.natAdd q j)) ≤ B } :=
      isClosed_setOf_forall_local fun j => isClosed_le (continuous_apply _) continuous_const
    have h8 : IsClosed { x : Fin (p + (q + q)) → ℝ | ∀ j : Fin q,
        ∑ i : Fin p, C j i * x (Fin.castAdd (q + q) i) ≤ x (Fin.natAdd p (Fin.natAdd q j)) } :=
      isClosed_setOf_forall_local fun j => isClosed_le (hc_lin C j) (continuous_apply _)
    dsimp only [T]
    exact h1.inter (h2.inter (h3.inter (h4.inter (h5.inter (h6.inter (h7.inter h8))))))
  have hT_comp : IsCompact T :=
    (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset hT_closed hT_sub
  let proj : (Fin (p + (q + q)) → ℝ) → (Fin (q + q) → ℝ) := fun x r => x (Fin.natAdd p r)
  have hproj_cont : Continuous proj := continuous_pi fun r => continuous_apply (Fin.natAdd p r)
  have hEq : primalImageSet A C M B = proj '' T := by
    ext cd
    constructor
    · rintro ⟨w, hw0, hwM, hc, hd⟩
      let x : Fin (p + (q + q)) → ℝ := Fin.addCases w cd
      have hL : ∀ i, x (Fin.castAdd (q + q) i) = w i := fun i => Fin.addCases_left i
      have hR : ∀ r, x (Fin.natAdd p r) = cd r := fun r => Fin.addCases_right r
      refine ⟨x, ⟨fun i => by rw [hL]; exact hw0 i, by simp_rw [hL]; exact hwM,
        fun j => by rw [hR]; exact (hc j).1, fun j => by rw [hR]; exact (hc j).2.1,
        fun j => by simp_rw [hL, hR]; exact (hc j).2.2,
        fun j => by rw [hR]; exact (hd j).1, fun j => by rw [hR]; exact (hd j).2.1,
        fun j => by simp_rw [hL, hR]; exact (hd j).2.2⟩, funext fun r => hR r⟩
    · rintro ⟨x, hxT, rfl⟩
      refine ⟨fun i => x (Fin.castAdd (q + q) i), hxT.1, hxT.2.1,
        fun j => ⟨hxT.2.2.1 j, hxT.2.2.2.1 j, hxT.2.2.2.2.1 j⟩,
        fun j => ⟨hxT.2.2.2.2.2.1 j, hxT.2.2.2.2.2.2.1 j, hxT.2.2.2.2.2.2.2 j⟩⟩
  rw [hEq]
  exact (hT_comp.image hproj_cont).isClosed

/-- Elementary lower bound `1 - ε ≤ relaxedPartDist f μ ε` for all `μ` and `0 ≤ ε`. -/
theorem one_sub_eps_le_relaxedPartDist {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
    [DecidableEq X] [DecidableEq Y] [DecidableEq Z]
    (f : PartialFn X Y Z) (μ : ProbDist (X × Y)) {ε : ℝ} (hε : 0 ≤ ε) :
    1 - ε ≤ relaxedPartDist f μ ε := by
  obtain ⟨w₀, hw₀⟩ := exists_primalFeasible f hε
  refine le_csInf ⟨primalObj w₀, w₀, hw₀.toDist μ, rfl⟩ ?_
  rintro _ ⟨w, hw, rfl⟩
  have h1 : ∀ xy ∈ f.promise,
      ∑ R : Rect X Y, (if rectMem R xy then w R (f.val xy.1 xy.2) else 0) ≤ primalObj w := fun xy _ =>
    (Finset.sum_le_sum fun R _ => by
      split_ifs
      · exact Finset.single_le_sum (fun z _ => hw.nonneg R z) (Finset.mem_univ (f.val xy.1 xy.2))
      · exact Finset.sum_nonneg fun z _ => hw.nonneg R z)
  have h2 : ∀ xy : X × Y,
      (∑ z : Z, ∑ R : Rect X Y, if rectMem R xy then w R z else 0) ≤ primalObj w := fun xy => by
    rw [Finset.sum_comm]
    exact Finset.sum_le_sum fun R _ => Finset.sum_le_sum fun z _ => by
      split_ifs <;> [exact le_rfl; exact hw.nonneg R z]
  calc 1 - ε
      ≤ (∑ xy ∈ f.promise, μ.p xy * ∑ R : Rect X Y,
            if rectMem R xy then w R (f.val xy.1 xy.2) else 0) +
          (∑ xy ∈ Finset.univ \ f.promise, μ.p xy * ∑ z : Z, ∑ R : Rect X Y,
            if rectMem R xy then w R z else 0) := hw.correct
    _ ≤ (∑ xy ∈ f.promise, μ.p xy * primalObj w) +
          (∑ xy ∈ Finset.univ \ f.promise, μ.p xy * primalObj w) :=
        add_le_add
          (Finset.sum_le_sum fun xy hxy => mul_le_mul_of_nonneg_left (h1 xy hxy) (μ.nonneg xy))
          (Finset.sum_le_sum fun xy _ => mul_le_mul_of_nonneg_left (h2 xy) (μ.nonneg xy))
    _ = primalObj w := by
        rw [add_comm, Finset.sum_sdiff (Finset.subset_univ f.promise), ← Finset.sum_mul,
          μ.sum_one, one_mul]

private theorem minimax_fin_lp_sep {p q : Nat} (A C : Fin q → Fin p → ℝ)
    (hA01 : ∀ j i, A j i = 0 ∨ A j i = 1) (hC01 : ∀ j i, C j i = 0 ∨ C j i = 1)
    {ε M' : ℝ} (hε1 : ε < 1) (hM' : 0 < M')
    (hpStar_not : (Fin.addCases (fun _ : Fin q => 1 - ε) (fun _ : Fin q => (1 : ℝ)) :
        Fin (q + q) → ℝ) ∉ primalImageSet A C M' (max M' 1)) :
    ∃ (α' β' : Fin q → ℝ), (∀ j, 0 ≤ α' j) ∧ (∀ j, 0 ≤ β' j) ∧
      0 < (1 - ε) * (∑ j : Fin q, α' j) - ∑ j : Fin q, β' j ∧
      0 < ∑ j : Fin q, α' j ∧
      ∀ i₀ : Fin p,
        M' * (∑ j : Fin q, α' j * A j i₀ - ∑ j : Fin q, β' j * C j i₀) <
          (1 - ε) * (∑ j : Fin q, α' j) - ∑ j : Fin q, β' j := by
  let B : ℝ := max M' 1
  have hB1 : 1 ≤ B := le_max_right M' 1
  have hBM' : M' ≤ B := le_max_left M' 1
  let pStar : Fin (q + q) → ℝ := Fin.addCases (fun _ => 1 - ε) (fun _ => 1)
  obtain ⟨L, γ, hL_lt, hγ_lt⟩ := geometric_hahn_banach_closed_point
    (primalImageSet_convex A C M' B)
    (primalImageSet_isClosed A C hM'.le (zero_le_one.trans hB1)) hpStar_not
  let α₀ : Fin q → ℝ := fun j => L (Pi.single (Fin.castAdd q j) 1)
  let β₀ : Fin q → ℝ := fun j => -L (Pi.single (Fin.natAdd q j) 1)
  have hL_eval : ∀ u : Fin (q + q) → ℝ,
      L u = ∑ j : Fin q, α₀ j * u (Fin.castAdd q j) -
        ∑ j : Fin q, β₀ j * u (Fin.natAdd q j) := fun u => by
    have hdecomp : u = ∑ r : Fin (q + q), u r • Pi.single r (1 : ℝ) := by
      ext r'
      simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hdecomp]
    rw [map_sum, Fin.sum_univ_add]
    simp only [map_smul, smul_eq_mul, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun j _ => ?_; dsimp only [α₀]; ring
    · refine Finset.sum_congr rfl fun j _ => ?_; dsimp only [β₀]; ring
  let α' : Fin q → ℝ := fun j => max (α₀ j) 0
  let β' : Fin q → ℝ := fun j => max (β₀ j) 0
  have hkey : ∀ w : Fin p → ℝ, (∀ i, 0 ≤ w i) → (∑ i : Fin p, w i ≤ M') →
      ∑ j : Fin q, α' j * (∑ i : Fin p, A j i * w i) -
        ∑ j : Fin q, β' j * (∑ i : Fin p, C j i * w i) <
      (1 - ε) * (∑ j : Fin q, α' j) - ∑ j : Fin q, β' j := by
    intro w hw0 hwM'
    let cd_w : Fin (q + q) → ℝ := Fin.addCases
      (fun j => if 0 ≤ α₀ j then ∑ i : Fin p, A j i * w i else 0)
      (fun j => if 0 ≤ β₀ j then ∑ i : Fin p, C j i * w i else B)
    have hA_bd : ∀ j, 0 ≤ ∑ i : Fin p, A j i * w i ∧ ∑ i : Fin p, A j i * w i ≤ M' := fun j => by
      have hnn : 0 ≤ ∑ i : Fin p, A j i * w i := Finset.sum_nonneg fun i _ => by
        rcases hA01 j i with hval | hval <;> simp [hval, hw0 i]
      have hle : ∑ i : Fin p, A j i * w i ≤ ∑ i : Fin p, w i := Finset.sum_le_sum fun i _ => by
        rcases hA01 j i with hval | hval <;> simp [hval, hw0 i]
      exact ⟨hnn, hle.trans hwM'⟩
    have hC_bd : ∀ j, 0 ≤ ∑ i : Fin p, C j i * w i ∧ ∑ i : Fin p, C j i * w i ≤ M' := fun j => by
      have hnn : 0 ≤ ∑ i : Fin p, C j i * w i := Finset.sum_nonneg fun i _ => by
        rcases hC01 j i with hval | hval <;> simp [hval, hw0 i]
      have hle : ∑ i : Fin p, C j i * w i ≤ ∑ i : Fin p, w i := Finset.sum_le_sum fun i _ => by
        rcases hC01 j i with hval | hval <;> simp [hval, hw0 i]
      exact ⟨hnn, hle.trans hwM'⟩
    have hcd_mem : cd_w ∈ primalImageSet A C M' B := by
      refine ⟨w, hw0, hwM', fun j => ?_, fun j => ?_⟩
      · dsimp only [cd_w]; rw [Fin.addCases_left]
        split_ifs
        · exact ⟨(hA_bd j).1, (hA_bd j).2.trans hBM', le_rfl⟩
        · exact ⟨le_rfl, (by linarith : 0 ≤ B), (hA_bd j).1⟩
      · dsimp only [cd_w]; rw [Fin.addCases_right]
        split_ifs
        · exact ⟨(hC_bd j).1, (hC_bd j).2.trans hBM', le_rfl⟩
        · exact ⟨(by linarith : 0 ≤ B), le_rfl, (hC_bd j).2.trans hBM'⟩
    have hstrict : 0 < L pStar - L cd_w := sub_pos.mpr ((hL_lt cd_w hcd_mem).trans hγ_lt)
    have hdiff_c : ∀ j : Fin q,
        α₀ j * pStar (Fin.castAdd q j) - α₀ j * cd_w (Fin.castAdd q j) ≤
          α' j * (1 - ε) - α' j * (∑ i : Fin p, A j i * w i) := fun j => by
      dsimp only [pStar, cd_w, α']
      rw [Fin.addCases_left, Fin.addCases_left]
      by_cases hj : 0 ≤ α₀ j
      · simp [hj]
      · simp only [hj, ↓reduceIte, mul_zero, sub_zero, max_eq_right (le_of_not_ge hj), zero_mul]
        exact mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hj) (sub_nonneg.mpr hε1.le)
    have hdiff_d : ∀ j : Fin q,
        (-(β₀ j * pStar (Fin.natAdd q j)) + β₀ j * cd_w (Fin.natAdd q j)) ≤
          (-(β' j) + β' j * (∑ i : Fin p, C j i * w i)) := fun j => by
      dsimp only [pStar, cd_w, β']
      rw [Fin.addCases_right, Fin.addCases_right]
      by_cases hj : 0 ≤ β₀ j
      · simp [hj]
      · simp only [hj, ↓reduceIte, mul_one, max_eq_right (le_of_not_ge hj), neg_zero, zero_mul,
          add_zero]
        have h1 : β₀ j * (B - 1) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hj) (by linarith)
        linarith
    have hsum_bd : L pStar - L cd_w ≤
        ((1 - ε) * (∑ j : Fin q, α' j) - ∑ j : Fin q, β' j) -
        (∑ j : Fin q, α' j * (∑ i : Fin p, A j i * w i) -
          ∑ j : Fin q, β' j * (∑ i : Fin p, C j i * w i)) := by
      have h1 : (∑ j : Fin q, α₀ j * pStar (Fin.castAdd q j) -
            ∑ j : Fin q, β₀ j * pStar (Fin.natAdd q j)) -
            (∑ j : Fin q, α₀ j * cd_w (Fin.castAdd q j) -
            ∑ j : Fin q, β₀ j * cd_w (Fin.natAdd q j)) =
          ∑ j : Fin q, (α₀ j * pStar (Fin.castAdd q j) - α₀ j * cd_w (Fin.castAdd q j)) +
          ∑ j : Fin q, (-(β₀ j * pStar (Fin.natAdd q j)) + β₀ j * cd_w (Fin.natAdd q j)) := by
        simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_neg_distrib]
        ring
      have h2 : ((1 - ε) * (∑ j : Fin q, α' j) - ∑ j : Fin q, β' j) -
          (∑ j : Fin q, α' j * (∑ i : Fin p, A j i * w i) -
            ∑ j : Fin q, β' j * (∑ i : Fin p, C j i * w i)) =
          ∑ j : Fin q, (α' j * (1 - ε) - α' j * (∑ i : Fin p, A j i * w i)) +
          ∑ j : Fin q, (-(β' j) + β' j * (∑ i : Fin p, C j i * w i)) := by
        have hmul : (1 - ε) * ∑ j : Fin q, α' j = ∑ j : Fin q, α' j * (1 - ε) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
        rw [hmul]
        simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_neg_distrib]
        ring
      rw [hL_eval pStar, hL_eval cd_w, h1, h2]
      exact add_le_add (Finset.sum_le_sum fun j _ => hdiff_c j)
        (Finset.sum_le_sum fun j _ => hdiff_d j)
    linarith
  have h0 := hkey 0 (fun _ => le_rfl) (by simp [hM'.le])
  simp at h0
  set D₀ : ℝ := (1 - ε) * (∑ j : Fin q, α' j) - ∑ j : Fin q, β' j
  have hD₀_pos : 0 < D₀ := by dsimp only [D₀]; linarith
  have hβ'_sum_nn : 0 ≤ ∑ j : Fin q, β' j := Finset.sum_nonneg fun j _ => le_max_right _ _
  have hα'_sum_pos : 0 < ∑ j : Fin q, α' j := by nlinarith
  refine ⟨α', β', fun j => le_max_right _ _, fun j => le_max_right _ _, hD₀_pos, hα'_sum_pos,
    fun i₀ => ?_⟩
  have hsum_single : ∑ i : Fin p, (M' • Pi.single i₀ (1 : ℝ)) i ≤ M' := by
    rw [Finset.sum_eq_single i₀]
    · simp
    · intro i _ hne; simp [hne]
    · intro hn; exact absurd (Finset.mem_univ _) hn
  have hwi := hkey (M' • Pi.single i₀ 1)
    (fun i => by by_cases hi : i = i₀ <;> simp [hi, hM'.le]) hsum_single
  have hA_single : ∑ j : Fin q, α' j * (∑ i : Fin p, A j i * (M' • Pi.single i₀ (1 : ℝ)) i) =
      M' * ∑ j : Fin q, α' j * A j i₀ := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hi : ∑ i : Fin p, A j i * (M' • Pi.single i₀ (1 : ℝ)) i = A j i₀ * M' := by
      rw [Finset.sum_eq_single i₀]
      · simp
      · intro i _ hne; simp [hne]
      · intro hn; exact absurd (Finset.mem_univ _) hn
    rw [hi]; ring
  have hC_single : ∑ j : Fin q, β' j * (∑ i : Fin p, C j i * (M' • Pi.single i₀ (1 : ℝ)) i) =
      M' * ∑ j : Fin q, β' j * C j i₀ := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hi : ∑ i : Fin p, C j i * (M' • Pi.single i₀ (1 : ℝ)) i = C j i₀ * M' := by
      rw [Finset.sum_eq_single i₀]
      · simp
      · intro i _ hne; simp [hne]
      · intro hn; exact absurd (Finset.mem_univ _) hn
    rw [hi]; ring
  rw [hA_single, hC_single] at hwi
  dsimp only [D₀] at hD₀_pos ⊢
  linarith

/-- **LP Minimax for the Relaxed Partition Bound (`relaxedPart_eq_sSup_relaxedPartDist`):**
For every finite `PartialFn X Y Z` (`X, Y` nonempty) and `0 ≤ ε < 1`,
`prt̄_ε(f) = ⨆ μ, prt̄_ε^μ(f)`. -/
theorem relaxedPart_eq_sSup_relaxedPartDist {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
    [Nonempty X] [Nonempty Y] [DecidableEq X] [DecidableEq Y] [DecidableEq Z]
    (f : PartialFn X Y Z) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) :
    relaxedPart f ε = ⨆ μ : ProbDist (X × Y), relaxedPartDist f μ ε := by
  let _hnp : Nonempty (ProbDist (X × Y)) := ⟨unifProbDist (X × Y)⟩
  have hbdd : BddAbove (Set.range fun μ : ProbDist (X × Y) => relaxedPartDist f μ ε) :=
    ⟨relaxedPart f ε, by rintro _ ⟨μ, rfl⟩; exact relaxedPartDist_le_relaxedPart f μ hε0⟩
  refine le_antisymm ?_ (ciSup_le fun μ => relaxedPartDist_le_relaxedPart f μ hε0)
  by_contra hlt
  set M : ℝ := ⨆ μ : ProbDist (X × Y), relaxedPartDist f μ ε
  have hltM : M < relaxedPart f ε := lt_of_not_ge hlt
  set M' : ℝ := (M + relaxedPart f ε) / 2
  have hM_lt_M' : M < M' := by dsimp only [M']; linarith
  have hM'_lt_P : M' < relaxedPart f ε := by dsimp only [M']; linarith
  have hM_lb : 1 - ε ≤ M :=
    (one_sub_eps_le_relaxedPartDist f (unifProbDist (X × Y)) hε0).trans
      (le_ciSup hbdd (unifProbDist (X × Y)))
  have hM'_pos : 0 < M' := by linarith
  obtain ⟨eP⟩ := Fintype.truncEquivFin (Rect X Y × Z)
  obtain ⟨eQ⟩ := Fintype.truncEquivFin (X × Y)
  let p : Nat := Fintype.card (Rect X Y × Z)
  let q : Nat := Fintype.card (X × Y)
  let A : Fin q → Fin p → ℝ := fun j i =>
    let xy := eQ.symm j
    let Rz := eP.symm i
    if rectMem Rz.1 xy ∧ ((xy ∈ f.promise ∧ f.val xy.1 xy.2 = Rz.2) ∨ xy ∉ f.promise) then 1 else 0
  let C : Fin q → Fin p → ℝ := fun j i =>
    if rectMem (eP.symm i).1 (eQ.symm j) then 1 else 0
  have hpStar_not : (Fin.addCases (fun _ : Fin q => 1 - ε) (fun _ : Fin q => (1 : ℝ)) :
      Fin (q + q) → ℝ) ∉ primalImageSet A C M' (max M' 1) := by
    rintro ⟨w, hw0, hwM', hc, hd⟩
    let wR : Rect X Y → Z → ℝ := fun R z => w (eP (R, z))
    have hA_eval : ∀ xy : X × Y,
        (∑ i : Fin p, A (eQ xy) i * w i) =
          if xy ∈ f.promise then ∑ R : Rect X Y, if rectMem R xy then wR R (f.val xy.1 xy.2) else 0
          else ∑ z : Z, ∑ R : Rect X Y, if rectMem R xy then wR R z else 0 := fun xy => by
      have hpull : (∑ i : Fin p, A (eQ xy) i * w i) =
          ∑ Rz : Rect X Y × Z, if rectMem Rz.1 xy ∧
            ((xy ∈ f.promise ∧ f.val xy.1 xy.2 = Rz.2) ∨ xy ∉ f.promise) then wR Rz.1 Rz.2 else 0 := by
        refine Fintype.sum_equiv eP.symm _ _ fun i => ?_
        simp only [A, wR, Prod.mk.eta, Equiv.apply_symm_apply, Equiv.symm_apply_apply]
        split_ifs <;> simp
      rw [hpull, Fintype.sum_prod_type]
      by_cases hI : xy ∈ f.promise
      · simp only [hI, ↓reduceIte, not_true_eq_false, or_false, true_and]
        refine Finset.sum_congr rfl fun R _ => ?_
        by_cases hm : rectMem R xy
        · simp only [hm, ↓reduceIte, true_and]
          rw [Finset.sum_eq_single (f.val xy.1 xy.2)]
          · simp
          · intro z _ hne; simp [hne.symm]
          · intro hn; exact absurd (Finset.mem_univ _) hn
        · simp [hm]
      · simp only [hI, ↓reduceIte, not_false_eq_true, or_true, and_true]
        rw [Finset.sum_comm (f := fun (R : Rect X Y) (z : Z) =>
          if rectMem R xy then wR R z else 0)]
    have hC_eval : ∀ xy : X × Y,
        (∑ i : Fin p, C (eQ xy) i * w i) =
          ∑ z : Z, ∑ R : Rect X Y, if rectMem R xy then wR R z else 0 := fun xy => by
      have hpull : (∑ i : Fin p, C (eQ xy) i * w i) =
          ∑ Rz : Rect X Y × Z, if rectMem Rz.1 xy then wR Rz.1 Rz.2 else 0 := by
        refine Fintype.sum_equiv eP.symm _ _ fun i => ?_
        simp only [C, wR, Prod.mk.eta, Equiv.apply_symm_apply, Equiv.symm_apply_apply]
        split_ifs <;> simp
      rw [hpull, Fintype.sum_prod_type]
      rw [Finset.sum_comm (f := fun (R : Rect X Y) (z : Z) =>
        if rectMem R xy then wR R z else 0)]
    have hwR_feas : IsPrimalFeasible f ε wR :=
      { nonneg := fun R z => hw0 (eP (R, z))
        correct_promise := fun xy hI => by
          have h := (hc (eQ xy)).2.2
          rw [hA_eval xy] at h
          simp only [hI, ↓reduceIte] at h
          have hpL : Fin.addCases (fun _ : Fin q => 1 - ε) (fun _ : Fin q => (1 : ℝ))
              (Fin.castAdd q (eQ xy)) = 1 - ε := Fin.addCases_left _
          rwa [hpL] at h
        correct_off := fun xy hI => by
          have h := (hc (eQ xy)).2.2
          rw [hA_eval xy] at h
          simp only [hI, ↓reduceIte] at h
          have hpL : Fin.addCases (fun _ : Fin q => 1 - ε) (fun _ : Fin q => (1 : ℝ))
              (Fin.castAdd q (eQ xy)) = 1 - ε := Fin.addCases_left _
          rwa [hpL] at h
        pointwise_le := fun xy => by
          have h := (hd (eQ xy)).2.2
          rw [hC_eval xy] at h
          dsimp only at h
          rw [Fin.addCases_right] at h
          exact h }
    have hobj : primalObj wR = ∑ i : Fin p, w i := by
      unfold primalObj
      calc ∑ R : Rect X Y, ∑ z : Z, wR R z
          = ∑ Rz : Rect X Y × Z, wR Rz.1 Rz.2 :=
            (Fintype.sum_prod_type (fun Rz : Rect X Y × Z => wR Rz.1 Rz.2)).symm
        _ = ∑ i : Fin p, w i := Fintype.sum_equiv eP _ w fun _ => rfl
    have hP_le := (relaxedPart_le_of_feasible hwR_feas).trans (hobj.trans_le hwM')
    linarith
  have hA01 : ∀ j i, A j i = 0 ∨ A j i = 1 := fun j i => by
    dsimp only [A]; split_ifs <;> [exact Or.inr rfl; exact Or.inl rfl]
  have hC01 : ∀ j i, C j i = 0 ∨ C j i = 1 := fun j i => by
    dsimp only [C]; split_ifs <;> [exact Or.inr rfl; exact Or.inl rfl]
  obtain ⟨α', β', hα'0, hβ'0, hD₀_pos, hα'_sum_pos, hrect_lt⟩ :=
    minimax_fin_lp_sep A C hA01 hC01 hε1 hM'_pos hpStar_not
  set D₀ : ℝ := (1 - ε) * (∑ j : Fin q, α' j) - ∑ j : Fin q, β' j
  let μ : ProbDist (X × Y) :=
    { p := fun xy => α' (eQ xy) / (∑ j : Fin q, α' j)
      nonneg := fun xy => div_nonneg (hα'0 (eQ xy)) hα'_sum_pos.le
      sum_one := by
        rw [← Finset.sum_div]
        have hsum : ∑ xy : X × Y, α' (eQ xy) = ∑ j : Fin q, α' j :=
          Fintype.sum_equiv eQ _ _ fun _ => rfl
        rw [hsum, div_self hα'_sum_pos.ne'] }
  let scale : ℝ := M' / D₀
  have hscale_pos : 0 < scale := div_pos hM'_pos hD₀_pos
  let α_sc : ℝ := (∑ j : Fin q, α' j) * scale
  let β_sc : X × Y → ℝ := fun xy => β' (eQ xy) * scale
  have hd_feas : IsDualDistFeasible f μ α_sc β_sc :=
    { α_nonneg := mul_nonneg hα'_sum_pos.le hscale_pos.le
      β_nonneg := fun xy => mul_nonneg (hβ'0 (eQ xy)) hscale_pos.le
      rect_le := fun R z => by
        let i₀ : Fin p := eP (R, z)
        have hlt_D0 := hrect_lt i₀
        have hμ_id : ∀ xy : X × Y, α_sc * μ.p xy = α' (eQ xy) * scale := fun xy => by
          dsimp only [α_sc, μ]
          field_simp [hα'_sum_pos.ne']
        have hLHS1 : (∑ xy ∈ f.promise, if rectMem R xy ∧ f.val xy.1 xy.2 = z then α_sc * μ.p xy else 0) +
            (∑ xy ∈ Finset.univ \ f.promise, if rectMem R xy then α_sc * μ.p xy else 0) =
            scale * ∑ j : Fin q, α' j * A j i₀ := by
          have hs1 : ∑ xy : X × Y, (if rectMem R xy ∧
              ((xy ∈ f.promise ∧ f.val xy.1 xy.2 = z) ∨ xy ∉ f.promise) then
              α' (eQ xy) * scale else 0) =
              (∑ xy ∈ f.promise, if rectMem R xy ∧ f.val xy.1 xy.2 = z then α_sc * μ.p xy else 0) +
              (∑ xy ∈ Finset.univ \ f.promise, if rectMem R xy then α_sc * μ.p xy else 0) := by
            rw [← Finset.sum_sdiff (Finset.subset_univ f.promise), add_comm]
            congr 1
            · refine Finset.sum_congr rfl fun xy hxy => ?_
              rw [hμ_id xy]
              simp [hxy]
            · refine Finset.sum_congr rfl fun xy hxy => ?_
              have hni : xy ∉ f.promise := (Finset.mem_sdiff.mp hxy).2
              rw [hμ_id xy]
              simp [hni]
          rw [← hs1, Finset.mul_sum]
          refine Fintype.sum_equiv eQ _ _ fun xy => ?_
          dsimp only [A, i₀]
          rw [eQ.symm_apply_apply, eP.symm_apply_apply]
          split_ifs <;> ring
        have hLHS2 : (∑ xy : X × Y, if rectMem R xy then β_sc xy else 0) =
            scale * ∑ j : Fin q, β' j * C j i₀ := by
          rw [Finset.mul_sum]
          refine Fintype.sum_equiv eQ _ _ fun xy => ?_
          dsimp only [C, β_sc, i₀]
          rw [eQ.symm_apply_apply, eP.symm_apply_apply]
          split_ifs <;> ring
        rw [hLHS1, hLHS2, ← mul_sub]
        have hmul_lt : scale * (∑ j : Fin q, α' j * A j i₀ - ∑ j : Fin q, β' j * C j i₀) <
            scale * (D₀ / M') := by
          have : ∑ j : Fin q, α' j * A j i₀ - ∑ j : Fin q, β' j * C j i₀ < D₀ / M' :=
            (lt_div_iff₀ hM'_pos).mpr (by linarith [hlt_D0])
          exact mul_lt_mul_of_pos_left this hscale_pos
        have hsc1 : scale * (D₀ / M') = 1 := by
          dsimp only [scale]; field_simp [hM'_pos.ne', hD₀_pos.ne']
        linarith }
  have hd_obj : dualDistObj ε α_sc β_sc = M' := by
    unfold dualDistObj
    have hβ_sum : ∑ xy : X × Y, β_sc xy = (∑ j : Fin q, β' j) * scale := by
      have : ∑ xy : X × Y, β' (eQ xy) = ∑ j : Fin q, β' j :=
        Fintype.sum_equiv eQ _ _ fun _ => rfl
      simp_rw [β_sc, ← Finset.sum_mul, this]
    rw [hβ_sum]
    dsimp only [α_sc, scale, D₀]
    field_simp [hD₀_pos.ne']
    exact div_self hD₀_pos.ne'
  have hM'_le_dist := hd_obj.ge.trans (dualDistObj_le_relaxedPartDist hε0 hd_feas)
  have hdist_le_M : relaxedPartDist f μ ε ≤ M := le_ciSup hbdd μ
  linarith

private theorem internalInfoCost_nonneg {X Y Z : Type} [Fintype X] [Fintype Y]
    [Nonempty X] [Nonempty Y] [DecidableEq X] [DecidableEq Y]
    (π : TwoPartyProtocol X Y Z) (μ : ProbDist (X × Y)) :
    0 ≤ internalInfoCost π μ := by
  have h := (internalInfoCost_eq_condEntropy π μ).2
  set D := protoJointFinDist π μ
  have h1 : condEntropy D (fun ω => ω.1.1) (fun ω => (ω.1.2, ω.2)) ≤
      condEntropy D (fun ω => ω.1.1) (fun ω => ω.1.2) :=
    condEntropy_le_of_det D (fun ω => ω.1.1) (fun ω => (ω.1.2, ω.2)) (fun ω => ω.1.2)
      ⟨Prod.fst, fun _ _ => rfl⟩
  have h2 : condEntropy D (fun ω => ω.1.2) (fun ω => (ω.1.1, ω.2)) ≤
      condEntropy D (fun ω => ω.1.2) (fun ω => ω.1.1) :=
    condEntropy_le_of_det D (fun ω => ω.1.2) (fun ω => (ω.1.1, ω.2)) (fun ω => ω.1.1)
      ⟨Prod.fst, fun _ _ => rfl⟩
  linarith

/-- **Worst-Case Information Complexity `IC_D(f, ε)` (`KMSY14` §4.3):**
`IC_D(f, ε) := sup_{μ} IC_μ(f, ε)`. -/
noncomputable def infoComplexity {X Y Z : Type} [Fintype X] [Fintype Y]
    [Nonempty X] [Nonempty Y] [DecidableEq X] [DecidableEq Y] [DecidableEq Z]
    (f : PartialFn X Y Z) (ε : ℝ) : ℝ :=
  ⨆ μ : ProbDist (X × Y), infoComplexityDist f μ ε

/-- Uniform upper bound showing `infoComplexityDist f μ ε` is bounded above across all `μ`. -/
theorem infoComplexityDist_bddAbove {X Y Z : Type} [Fintype X] [Fintype Y]
    [Nonempty X] [Nonempty Y] [DecidableEq X] [DecidableEq Y] [DecidableEq Z]
    (f : PartialFn X Y Z) {ε : ℝ} (hε : 0 ≤ ε) :
    BddAbove (Set.range fun μ : ProbDist (X × Y) => infoComplexityDist f μ ε) := by
  let μ₀ := unifProbDist (X × Y)
  obtain ⟨π₀, h0⟩ := exists_zero_error_protocol f μ₀
  refine ⟨(π₀.C : ℝ), ?_⟩
  rintro _ ⟨μ, rfl⟩
  have h0_pt : ∀ xy ∈ f.promise,
      probOf (π₀.transcriptDist xy.1 xy.2) (fun u => π₀.out u.1 u.2 ≠ f.val xy.1 xy.2) = 0 := by
    intro xy hxy
    have hsum0 : ∑ p ∈ f.promise,
        μ₀.p p * probOf (π₀.transcriptDist p.1 p.2) (fun u => π₀.out u.1 u.2 ≠ f.val p.1 p.2) = 0 :=
      h0
    have hterm0 : μ₀.p xy * probOf (π₀.transcriptDist xy.1 xy.2)
        (fun u => π₀.out u.1 u.2 ≠ f.val xy.1 xy.2) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun p _ =>
        mul_nonneg (μ₀.nonneg p) (probOf_nonneg _ _)).mp hsum0 xy hxy
    have hμ₀_pos : 0 < μ₀.p xy := by
      dsimp only [μ₀, unifProbDist]
      exact inv_pos.mpr
        (Nat.cast_pos.mpr (Fintype.card_pos (α := X × Y)) : (0 : ℝ) < (Fintype.card (X × Y) : ℝ))
    exact (mul_eq_zero.mp hterm0).resolve_left hμ₀_pos.ne'
  have herr_all : π₀.errDist f μ = 0 := by
    unfold TwoPartyProtocol.errDist
    exact Finset.sum_eq_zero fun xy hxy => by rw [h0_pt xy hxy, mul_zero]
  have hbdd : BddBelow {v : ℝ | ∃ π : TwoPartyProtocol X Y Z, π.errDist f μ ≤ ε ∧
      v = internalInfoCost π μ} :=
    ⟨0, by rintro _ ⟨π, _, rfl⟩; exact internalInfoCost_nonneg π μ⟩
  have hinf : infoComplexityDist f μ ε ≤ internalInfoCost π₀ μ :=
    csInf_le hbdd ⟨π₀, herr_all.le.trans hε, rfl⟩
  exact hinf.trans (internalInfoCost_le_cost π₀ μ)

/-- **`KMSY14` Corollary 6 (`kmsy14_cor6_infoComplexity_lb`):**
For every Boolean function `f : X → Y → Bool` (`X, Y` nonempty) with `∃ x y, f x y = true`
and `0 < ε` (`4 * ε < 1`), bridging `KLLRX12` (`C = 64`, `δ = ε / 3`) via LP minimax and
`Theorem 5` yields the full chain:
1. `(ε² / 576) (log₂ prt̄_{2ε}(f) - 1) - ε / 3 ≤ IC_D(f, ε)`,
2. `(ε² / 576) (srec¹_{2ε}(f) - 1) - ε / 3 ≤ IC_D(f, ε)`,
3. `(ε² / 1152) (log₂ rk⁺_{4ε}(M_f) - log₂(3 · |X × Y| / ε²)) - ε / 3 ≤ IC_D(f, ε)`
   (with exact constant `3 n / ε²`, repairing the misprinted `3 n / (8 ε²)` by `+3` bits). -/
theorem kmsy14_cor6_infoComplexity_lb {X Y : Type} [Fintype X] [Fintype Y]
    [Nonempty X] [Nonempty Y] [DecidableEq X] [DecidableEq Y]
    (f : X → Y → Bool) {ε : ℝ} (hε0 : 0 < ε) (h4ε : 4 * ε < 1)
    (h1 : ∃ x y, f x y = true) :
    let n : ℝ := (Fintype.card (X × Y) : ℝ)
    (ε ^ 2 / 576) * (log2 (relaxedPart (totalPartialFn f) (2 * ε)) - 1) - ε / 3 ≤
        infoComplexity (totalPartialFn f) ε ∧
      (ε ^ 2 / 576) * (logSrec1 f (2 * ε) - 1) - ε / 3 ≤
        infoComplexity (totalPartialFn f) ε ∧
      (ε ^ 2 / 1152) *
          (log2 (approxNonnegRank (4 * ε) (commMatrix ℝ f) : ℝ) - log2 (3 * n / ε ^ 2)) - ε / 3 ≤
        infoComplexity (totalPartialFn f) ε := by
  intro n
  have h2ε_nn : 0 ≤ 2 * ε := by linarith
  have h2ε_lt : 2 * ε < 1 := by linarith
  have hP_lb : 1 / 2 < relaxedPart (totalPartialFn f) (2 * ε) := by
    have h := (one_sub_eps_le_relaxedPartDist (totalPartialFn f) (unifProbDist (X × Y)) h2ε_nn).trans
      (relaxedPartDist_le_relaxedPart (totalPartialFn f) (unifProbDist (X × Y)) h2ε_nn)
    linarith
  have hP_pos : 0 < relaxedPart (totalPartialFn f) (2 * ε) := by linarith
  have hbdd_ic := infoComplexityDist_bddAbove (totalPartialFn f) hε0.le
  have hpart_bound :
      (ε ^ 2 / 576) * (log2 (relaxedPart (totalPartialFn f) (2 * ε)) - 1) - ε / 3 ≤
        infoComplexity (totalPartialFn f) ε := by
    have hcoeff_pos : 0 < ε ^ 2 / 576 := by positivity
    refine le_of_forall_lt fun t ht => ?_
    have ht_lt_log : (t + ε / 3) * (576 / ε ^ 2) + 1 <
        log2 (relaxedPart (totalPartialFn f) (2 * ε)) := by
      have hsub : t + ε / 3 < (ε ^ 2 / 576) * (log2 (relaxedPart (totalPartialFn f) (2 * ε)) - 1) := by
        linarith
      have hmul := mul_lt_mul_of_pos_left hsub (by positivity : 0 < 576 / ε ^ 2)
      have hid : 576 / ε ^ 2 * ((ε ^ 2 / 576) *
          (log2 (relaxedPart (totalPartialFn f) (2 * ε)) - 1)) =
          log2 (relaxedPart (totalPartialFn f) (2 * ε)) - 1 := by
        field_simp [hε0.ne']
      rw [hid, mul_comm (576 / ε ^ 2)] at hmul
      linarith
    set u : ℝ := (t + ε / 3) * (576 / ε ^ 2) + 1
    have h2u_lt_P : (2 : ℝ) ^ u < relaxedPart (totalPartialFn f) (2 * ε) := by
      unfold log2 at ht_lt_log
      have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hmul : u * Real.log 2 < Real.log (relaxedPart (totalPartialFn f) (2 * ε)) :=
        (lt_div_iff₀ hl2).mp ht_lt_log
      have hexp := Real.exp_lt_exp.mpr hmul
      rw [Real.exp_log hP_pos] at hexp
      simpa [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm u (Real.log 2)] using hexp
    have hsup := relaxedPart_eq_sSup_relaxedPartDist (totalPartialFn f) h2ε_nn h2ε_lt
    rw [hsup] at h2u_lt_P
    let _hn : Nonempty (ProbDist (X × Y)) := ⟨unifProbDist (X × Y)⟩
    obtain ⟨_, ⟨μ, rfl⟩, hμ_gt⟩ := exists_lt_of_lt_csSup
      (Set.range_nonempty _) h2u_lt_P
    have hμ_pos : 0 < relaxedPartDist (totalPartialFn f) μ (2 * ε) :=
      lt_trans (Real.rpow_pos_of_pos (by norm_num) u) hμ_gt
    have hu_lt_logμ : u < log2 (relaxedPartDist (totalPartialFn f) μ (2 * ε)) := by
      unfold log2
      have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      rw [lt_div_iff₀ hl2]
      have hlog := Real.log_lt_log (Real.rpow_pos_of_pos (by norm_num) u) hμ_gt
      rwa [Real.log_rpow (by norm_num : (0 : ℝ) < 2)] at hlog
    have hthm := theorem1_1_infoComplexity (totalPartialFn f) μ (ε := ε) (δ := ε / 3)
      hε0.le (by positivity) (by linarith) (by linarith)
    have hcardB : log2 (Fintype.card Bool : ℝ) = 1 := by simp [Fintype.card_bool]
    rw [hcardB, show ε + 3 * (ε / 3) = 2 * ε by ring] at hthm
    have hquad : (ε / 3) ^ 2 / 64 = ε ^ 2 / 576 := by ring
    rw [hquad] at hthm
    have hstep1 : t < (ε ^ 2 / 576) * (log2 (relaxedPartDist (totalPartialFn f) μ (2 * ε)) - 1) -
        ε / 3 := by
      have hid : t = (ε ^ 2 / 576) * (u - 1) - ε / 3 := by
        dsimp only [u]; field_simp [hε0.ne']; ring
      rw [hid]
      have hmul := mul_lt_mul_of_pos_left (by linarith only [hu_lt_logμ] :
        u - 1 < log2 (relaxedPartDist (totalPartialFn f) μ (2 * ε)) - 1) hcoeff_pos
      linarith
    exact hstep1.trans_le (hthm.trans (le_ciSup hbdd_ic μ))
  have hsrec_le_part : srec1Weight f (2 * ε) ≤ relaxedPart (totalPartialFn f) (2 * ε) :=
    (lemma3_3_srec_le_relaxedPart_le_part (totalPartialFn f) h2ε_nn true).1
  have hsrec_pos : 0 < srec1Weight f (2 * ε) := srec1Weight_pos h2ε_nn h2ε_lt h1
  have hsrec_log_le : logSrec1 f (2 * ε) ≤ log2 (relaxedPart (totalPartialFn f) (2 * ε)) :=
    log2_le_log2 hsrec_pos hsrec_le_part
  have hsrec_bound : (ε ^ 2 / 576) * (logSrec1 f (2 * ε) - 1) - ε / 3 ≤
      infoComplexity (totalPartialFn f) ε := by
    have hdiff : logSrec1 f (2 * ε) - 1 ≤ log2 (relaxedPart (totalPartialFn f) (2 * ε)) - 1 :=
      sub_le_sub_right hsrec_log_le 1
    have hmul := mul_le_mul_of_nonneg_left hdiff (by positivity : 0 ≤ ε ^ 2 / 576)
    linarith [hmul, hpart_bound]
  have hthm5 := kmsy14_log_approxNonnegRank_le_srec1 f (ε := 4 * ε) (by linarith) h4ε h1
  have hdiv2 : (4 * ε) / 2 = 2 * ε := by ring
  rw [hdiv2] at hthm5
  have hn_pos : 0 < n := Nat.cast_pos.mpr (Fintype.card_pos (α := X × Y))
  have hlog_shift : log2 (12 * n / (4 * ε) ^ 2) + 2 = log2 (3 * n / ε ^ 2) := by
    have ha_eq : 12 * n / (4 * ε) ^ 2 = 3 * n / (4 * ε ^ 2) := by ring
    have ha_pos : 0 < 3 * n / (4 * ε ^ 2) := by positivity
    rw [ha_eq]
    unfold log2
    have hlog4 : Real.log 4 / Real.log 2 = 2 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow]
      push_cast
      have hl2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
      field_simp [hl2]
    have hprod : 4 * (3 * n / (4 * ε ^ 2)) = 3 * n / ε ^ 2 := by ring
    rw [← hprod, Real.log_mul (by norm_num) ha_pos.ne', add_div, hlog4]
    ring
  have hsrec_ge : (1 / 2 : ℝ) *
      (log2 (approxNonnegRank (4 * ε) (commMatrix ℝ f) : ℝ) - log2 (3 * n / ε ^ 2)) ≤
      logSrec1 f (2 * ε) - 1 := by
    linarith only [hthm5, hlog_shift]
  have hrk_bound : (ε ^ 2 / 1152) *
      (log2 (approxNonnegRank (4 * ε) (commMatrix ℝ f) : ℝ) - log2 (3 * n / ε ^ 2)) - ε / 3 ≤
      infoComplexity (totalPartialFn f) ε := by
    have hmul := mul_le_mul_of_nonneg_left hsrec_ge (by positivity : 0 ≤ ε ^ 2 / 576)
    have hid : (ε ^ 2 / 576) * ((1 / 2 : ℝ) *
        (log2 (approxNonnegRank (4 * ε) (commMatrix ℝ f) : ℝ) - log2 (3 * n / ε ^ 2))) =
        (ε ^ 2 / 1152) *
          (log2 (approxNonnegRank (4 * ε) (commMatrix ℝ f) : ℝ) - log2 (3 * n / ε ^ 2)) := by
      ring
    linarith
  exact ⟨hpart_bound, hsrec_bound, hrk_bound⟩

/-- **`[KMSY14-E2]` Exact `+3`-Bit Sign Repair Witness (`kmsy14_e2_cor6_sign_repair_witness`):**
The repaired constant `log₂(3 n / ε²)` exceeds the misprinted `log₂(3 n / (8 ε²))` by exactly `3`. -/
theorem kmsy14_e2_cor6_sign_repair_witness {n ε : ℝ} (hn : 0 < n) (hε : 0 < ε) :
    log2 (3 * n / ε ^ 2) = log2 (3 * n / (8 * ε ^ 2)) + 3 := by
  have h8 : 0 < 3 * n / (8 * ε ^ 2) := by positivity
  have hmul : 8 * (3 * n / (8 * ε ^ 2)) = 3 * n / ε ^ 2 := by ring
  unfold log2
  rw [← hmul, Real.log_mul (by norm_num) h8.ne', add_div]
  have hlog8 : Real.log 8 / Real.log 2 = 3 := by
    rw [show (8 : ℝ) = (2 : ℝ) ^ 3 by norm_num, Real.log_pow]
    push_cast
    have hl2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
    field_simp [hl2]
  rw [hlog8]
  ring

end MinimaxAndCorollary6

/-! ## Section 3: Zero-Communication Compression (`Appendix C Eq. (12)`) -/

section AppendixCEq12

/-- Feasibility predicate for `ZeroCommProtocol` compression (`Appendix C Eq. (12)`):
every input `(x, y)` has positive non-abort probability `2^{-c} ≤ Pr[π ≠ ⊥]` and conditional
correctness `Pr[accept] ≥ (2/3) Pr[π ≠ ⊥]`. -/
def IsZeroCommFeasible {X Y : Type} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y]
    (f : X → Y → Bool) (π : ZeroCommProtocol X Y Bool) (c : ℝ) : Prop :=
  (∀ x y, 0 < π.nonAbortProb x y) ∧
  (∀ x y, (2 / 3 : ℝ) * π.nonAbortProb x y ≤ π.acceptProb (totalPartialFn f) x y) ∧
  (∀ x y, (2 : ℝ) ^ (-c) ≤ π.nonAbortProb x y)

/-- Zero-communication randomized complexity `CC^{zero}(f)`: infimum cost `c` over feasible
`ZeroCommProtocol X Y Bool` protocols. -/
noncomputable def zeroCommComplexity {X Y : Type} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] (f : X → Y → Bool) : ℝ :=
  sInf { c : ℝ | ∃ π : ZeroCommProtocol X Y Bool, IsZeroCommFeasible f π c }

/-- Matrix identity `commMatrix ℝ (fun x y => !(f x y)) x y = 1 - commMatrix ℝ f x y`. -/
theorem commMatrix_not_eq_one_sub {X Y : Type} (f : X → Y → Bool) (x : X) (y : Y) :
    commMatrix ℝ (fun a b => !(f a b)) x y = 1 - commMatrix ℝ f x y := by
  by_cases hf : f x y = true <;> simp [commMatrix, hf]

/-- **Constructive `ZeroCommProtocol` Witness & `Appendix C Eq. (12)` (`kmsy14_appc_eq12_ccZero`):**
For every `f : X → Y → Bool` (`X, Y` nonempty):
- There exists `π : ZeroCommProtocol X Y Bool` with non-abort probability `≥ 1 / (2 (rk₁ + rk₀))`
  and conditional acceptance `acceptProb / nonAbortProb ≥ 5 / 7 ≥ 2 / 3` on every `(x, y)`.
- Consequently `CC^{zero}(f) ≤ log₂(rk⁺_{1/18}(M_f) + rk⁺_{1/18}(M_{!f})) + 1`. -/
theorem kmsy14_appc_eq12_ccZero {X Y : Type} [Fintype X] [Fintype Y]
    [Nonempty X] [Nonempty Y] [DecidableEq X] [DecidableEq Y]
    (f : X → Y → Bool) :
    let rk1 : Nat := approxNonnegRank (1 / 18) (commMatrix ℝ f)
    let rk0 : Nat := approxNonnegRank (1 / 18) (commMatrix ℝ (fun x y => !(f x y)))
    (∃ π : ZeroCommProtocol X Y Bool,
      IsZeroCommFeasible f π (log2 ((rk1 : ℝ) + (rk0 : ℝ)) + 1) ∧
      ∀ x y, (5 / 7 : ℝ) * π.nonAbortProb x y ≤ π.acceptProb (totalPartialFn f) x y) ∧
    zeroCommComplexity f ≤ log2 ((rk1 : ℝ) + (rk0 : ℝ)) + 1 := by
  intro rk1 rk0
  have h16_pos : (0 : ℝ) ≤ 1 / 6 := by norm_num
  obtain ⟨w₁, hw₁_feas, hw₁_sum⟩ := exists_srec1Weight_optimal f h16_pos
  obtain ⟨w₀, hw₀_feas, hw₀_sum⟩ := exists_srec1Weight_optimal (fun x y => !(f x y)) h16_pos
  let W₁ : ℝ := srec1Weight f (1 / 6)
  let W₀ : ℝ := srec1Weight (fun x y => !(f x y)) (1 / 6)
  let W : ℝ := W₁ + W₀
  have hW₁_le : W₁ ≤ (rk1 : ℝ) := by
    have h := kmsy14_srec1Weight_le_approxNonnegRank (f := f) (ε := 1 / 18) (by norm_num)
      (approxNonnegRank_spec f (by norm_num))
    rw [show (3 : ℝ) * (1 / 18) = 1 / 6 by norm_num] at h
    exact h
  have hW₀_le : W₀ ≤ (rk0 : ℝ) := by
    have h := kmsy14_srec1Weight_le_approxNonnegRank (f := fun x y => !(f x y)) (ε := 1 / 18)
      (by norm_num) (approxNonnegRank_spec (fun x y => !(f x y)) (by norm_num))
    rw [show (3 : ℝ) * (1 / 18) = 1 / 6 by norm_num] at h
    exact h
  have hW_lb : (5 / 6 : ℝ) ≤ W := by
    obtain ⟨x₀⟩ := ‹Nonempty X›
    obtain ⟨y₀⟩ := ‹Nonempty Y›
    by_cases hf : f x₀ y₀ = true
    · have h1 : 5 / 6 ≤ W₁ := by linarith [one_sub_eps_le_srec1Weight h16_pos ⟨x₀, y₀, hf⟩]
      have h0 : 0 ≤ W₀ := srec1Weight_nonneg (fun x y => !(f x y)) h16_pos
      linarith
    · have hf_f : f x₀ y₀ = false := Bool.eq_false_iff.mpr hf
      have hf0 : (!f x₀ y₀) = true := by simp [hf_f]
      have h0 : 5 / 6 ≤ W₀ := by
        have hex0 : ∃ x y, (fun a b => !(f a b)) x y = true := ⟨x₀, y₀, hf0⟩
        linarith [one_sub_eps_le_srec1Weight h16_pos hex0]
      have h1 : 0 ≤ W₁ := srec1Weight_nonneg f h16_pos
      linarith
  have hW_pos : 0 < W := by linarith
  have hW_le_rk : W ≤ (rk1 : ℝ) + (rk0 : ℝ) := add_le_add hW₁_le hW₀_le
  have hrk_ge1 : (1 : ℝ) ≤ (rk1 : ℝ) + (rk0 : ℝ) := by
    have hnat : 1 ≤ rk1 + rk0 := by
      by_contra h0
      have hzero : rk1 + rk0 = 0 := Nat.eq_zero_of_not_pos (by omega)
      have hr0 : (rk1 : ℝ) + (rk0 : ℝ) = 0 := by exact_mod_cast hzero
      linarith
    exact_mod_cast hnat
  have hrk_pos : 0 < (rk1 : ℝ) + (rk0 : ℝ) := by linarith
  let π : ZeroCommProtocol X Y Bool :=
    { Coin := Rect X Y × Bool
      coinDist :=
        { p := fun c => (if c.2 then w₁ c.1 else w₀ c.1) / W
          nonneg := fun c => div_nonneg (by
            cases c.2
            · exact hw₀_feas.nonneg c.1
            · exact hw₁_feas.nonneg c.1) hW_pos.le
          sum_one := by
            rw [Fintype.sum_prod_type]
            have h1 : ∀ R : Rect X Y,
                ∑ b : Bool, (if b then w₁ R else w₀ R) / W = (w₁ R + w₀ R) / W := fun R => by
              simp [add_div]
            simp_rw [h1, ← Finset.sum_div, Finset.sum_add_distrib, hw₁_sum, hw₀_sum]
            exact div_self hW_pos.ne' }
      run := fun c =>
        { alice := fun x => if x ∈ c.1.1 then some c.2 else none
          bob := fun y => if y ∈ c.1.2 then some c.2 else none } }
  have hout : ∀ x y b, π.outProb x y b =
      (∑ R : Rect X Y, if rectMem R (x, y) then (if b then w₁ R else w₀ R) else 0) / W := by
    intro x y b
    unfold ZeroCommProtocol.outProb
    dsimp only [π]
    rw [Fintype.sum_prod_type]
    have hinner : ∀ R : Rect X Y,
        (∑ b' : Bool, if (DetZeroCommProtocol.mk (fun x => if x ∈ R.1 then some b' else none)
            (fun y => if y ∈ R.2 then some b' else none)).eval x y = some b then
          (if b' then w₁ R else w₀ R) / W else 0) =
        (if rectMem R (x, y) then (if b then w₁ R else w₀ R) else 0) / W := fun R => by
      by_cases hrm : rectMem R (x, y)
      · have hx : x ∈ R.1 := hrm.1
        have hy : y ∈ R.2 := hrm.2
        have hev : ∀ b' : Bool,
            (DetZeroCommProtocol.mk (fun x => if x ∈ R.1 then some b' else none)
              (fun y => if y ∈ R.2 then some b' else none)).eval x y = some b' := fun b' => by
          simp [DetZeroCommProtocol.eval, hx, hy]
        simp only [hrm, ↓reduceIte, hev, Option.some.injEq]
        rw [Finset.sum_eq_single b]
        · simp
        · intro b' _ hne; simp [hne]
        · intro hn; exact absurd (Finset.mem_univ _) hn
      · have hev : ∀ b' : Bool,
            (DetZeroCommProtocol.mk (fun x => if x ∈ R.1 then some b' else none)
              (fun y => if y ∈ R.2 then some b' else none)).eval x y = none := fun b' => by
          simp only [DetZeroCommProtocol.eval]
          by_cases hx : x ∈ R.1
          · have hy : y ∉ R.2 := fun h => hrm ⟨hx, h⟩
            simp [hx, hy]
          · simp [hx]
        simp [hrm, hev]
    simp_rw [hinner, Finset.sum_div]
  have hnonAbort : ∀ x y, π.nonAbortProb x y = π.outProb x y true + π.outProb x y false := fun x y => by
    rw [π.nonAbortProb_eq_sum_outProb, Fintype.sum_bool]
  have hbounds : ∀ x y,
      (5 / 6 : ℝ) / W ≤ π.acceptProb (totalPartialFn f) x y ∧
      π.nonAbortProb x y ≤ (7 / 6 : ℝ) / W ∧
      (5 / 6 : ℝ) / W ≤ π.nonAbortProb x y := by
    intro x y
    rw [π.acceptProb_eq (totalPartialFn f) x y]
    have hmemI : (x, y) ∈ (totalPartialFn f).promise := Finset.mem_univ _
    simp only [hmemI, ↓reduceIte, hnonAbort x y]
    dsimp only [totalPartialFn]
    by_cases hf : f x y = true
    · rw [hf, hout x y true, hout x y false]
      simp only [↓reduceIte, Bool.false_eq_true]
      have hlo1 : 5 / 6 ≤ ∑ R : Rect X Y, if rectMem R (x, y) then w₁ R else 0 := by
        linarith [hw₁_feas.lower_z0 (x, y) (Finset.mem_univ _) hf]
      have hhi1 : (∑ R : Rect X Y, if rectMem R (x, y) then w₁ R else 0) ≤ 1 :=
        hw₁_feas.upper_z0 (x, y) (Finset.mem_univ _) hf
      have hhi0' : (∑ R : Rect X Y, if rectMem R (x, y) then w₀ R else 0) ≤ 1 / 6 :=
        hw₀_feas.upper_other (x, y) (Finset.mem_univ _) (by dsimp only [totalPartialFn]; simp [hf])
      have hnn0 : 0 ≤ (∑ R : Rect X Y, if rectMem R (x, y) then w₀ R else 0) / W :=
        div_nonneg (Finset.sum_nonneg fun R _ => by
          split_ifs <;> [exact hw₀_feas.nonneg R; exact le_rfl]) hW_pos.le
      refine ⟨div_le_div_of_nonneg_right hlo1 hW_pos.le, ?_, ?_⟩
      · rw [← add_div]
        exact div_le_div_of_nonneg_right (by linarith) hW_pos.le
      · exact (div_le_div_of_nonneg_right hlo1 hW_pos.le).trans (le_add_of_nonneg_right hnn0)
    · have hf_false : f x y = false := Bool.eq_false_iff.mpr hf
      rw [hf_false, hout x y false, hout x y true]
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hfnot : (totalPartialFn fun x y => !(f x y)).val (x, y).1 (x, y).2 = true := by
        dsimp only [totalPartialFn]; simp [hf_false]
      have hlo0 : 5 / 6 ≤ ∑ R : Rect X Y, if rectMem R (x, y) then w₀ R else 0 := by
        linarith [hw₀_feas.lower_z0 (x, y) (Finset.mem_univ _) hfnot]
      have hhi0 : (∑ R : Rect X Y, if rectMem R (x, y) then w₀ R else 0) ≤ 1 :=
        hw₀_feas.upper_z0 (x, y) (Finset.mem_univ _) hfnot
      have hhi1 : (∑ R : Rect X Y, if rectMem R (x, y) then w₁ R else 0) ≤ 1 / 6 :=
        hw₁_feas.upper_other (x, y) (Finset.mem_univ _) hf
      have hnn1 : 0 ≤ (∑ R : Rect X Y, if rectMem R (x, y) then w₁ R else 0) / W :=
        div_nonneg (Finset.sum_nonneg fun R _ => by
          split_ifs <;> [exact hw₁_feas.nonneg R; exact le_rfl]) hW_pos.le
      refine ⟨div_le_div_of_nonneg_right hlo0 hW_pos.le, ?_, ?_⟩
      · rw [← add_div]
        exact div_le_div_of_nonneg_right (by linarith) hW_pos.le
      · exact (div_le_div_of_nonneg_right hlo0 hW_pos.le).trans (le_add_of_nonneg_left hnn1)
  let c : ℝ := log2 ((rk1 : ℝ) + (rk0 : ℝ)) + 1
  have hrpow : (2 : ℝ) ^ (-c) = 1 / (2 * ((rk1 : ℝ) + (rk0 : ℝ))) := by
    have hl2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
    have hlog_id : (-c) * Real.log 2 = Real.log (1 / (2 * ((rk1 : ℝ) + (rk0 : ℝ)))) := by
      dsimp only [c, log2]
      rw [neg_add, add_mul, neg_mul, div_mul_cancel₀ _ hl2, Real.log_div one_ne_zero (by positivity),
        Real.log_one, Real.log_mul (by norm_num) hrk_pos.ne', zero_sub]
      ring
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm (Real.log 2), hlog_id,
      Real.exp_log (by positivity)]
  have h57 : ∀ x y, (5 / 7 : ℝ) * π.nonAbortProb x y ≤ π.acceptProb (totalPartialFn f) x y := fun x y => by
    obtain ⟨ha, hb, _⟩ := hbounds x y
    calc (5 / 7 : ℝ) * π.nonAbortProb x y
        ≤ (5 / 7 : ℝ) * ((7 / 6 : ℝ) / W) := mul_le_mul_of_nonneg_left hb (by norm_num)
      _ = (5 / 6 : ℝ) / W := by ring
      _ ≤ π.acceptProb (totalPartialFn f) x y := ha
  have hfeas : IsZeroCommFeasible f π c := by
    refine ⟨fun x y => ?_, fun x y => ?_, fun x y => ?_⟩
    · exact lt_of_lt_of_le (div_pos (by norm_num) hW_pos) (hbounds x y).2.2
    · have hn0 := (hbounds x y).2.2
      have h23 : (2 / 3 : ℝ) * π.nonAbortProb x y ≤ (5 / 7 : ℝ) * π.nonAbortProb x y :=
        mul_le_mul_of_nonneg_right (by norm_num) (lt_of_lt_of_le (div_pos (by norm_num) hW_pos) hn0).le
      exact h23.trans (h57 x y)
    · rw [hrpow]
      have h1 : 1 / (2 * ((rk1 : ℝ) + (rk0 : ℝ))) ≤ (5 / 6 : ℝ) / ((rk1 : ℝ) + (rk0 : ℝ)) := by
        have h65 : (1 / 2 : ℝ) ≤ 5 / 6 := by norm_num
        calc 1 / (2 * ((rk1 : ℝ) + (rk0 : ℝ)))
            = (1 / 2 : ℝ) / ((rk1 : ℝ) + (rk0 : ℝ)) := by field_simp
          _ ≤ (5 / 6 : ℝ) / ((rk1 : ℝ) + (rk0 : ℝ)) := div_le_div_of_nonneg_right h65 hrk_pos.le
      have h2 : (5 / 6 : ℝ) / ((rk1 : ℝ) + (rk0 : ℝ)) ≤ (5 / 6 : ℝ) / W :=
        div_le_div_of_nonneg_left (by norm_num) hW_pos hW_le_rk
      exact h1.trans (h2.trans (hbounds x y).2.2)
  refine ⟨⟨π, hfeas, h57⟩, ?_⟩
  have hbdd : BddBelow { c' : ℝ | ∃ π' : ZeroCommProtocol X Y Bool, IsZeroCommFeasible f π' c' } := by
    refine ⟨0, ?_⟩
    rintro c' ⟨π', hπ'⟩
    obtain ⟨x₀⟩ := ‹Nonempty X›
    obtain ⟨y₀⟩ := ‹Nonempty Y›
    have hle1 : (2 : ℝ) ^ (-c') ≤ 1 := (hπ'.2.2 x₀ y₀).trans (π'.nonAbortProb_bounds x₀ y₀).2
    by_contra hneg
    have hc_neg : c' < 0 := lt_of_not_ge hneg
    have hgt1 : (1 : ℝ) < (2 : ℝ) ^ (-c') :=
      Real.one_lt_rpow (by norm_num : (1 : ℝ) < 2) (by linarith)
    linarith
  exact csInf_le hbdd ⟨π, hfeas⟩

end AppendixCEq12

end PNP.KMSY14ApproxNonnegEquivTheorem
