/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.IK10MomentMethodChernoffCore
import PNP.IK10ReadOnceKWiseConcentrationCore
import PNP.BassilySmithShuffleSeparationCore
import PNP.Boppana97DNFInfluenceBoundCore
import PNP.KS04ChebyshevAndDecisionListPTFCore

/-!
# Local Couplings, Decision Lists, and Almost `k`-Wise Independence (`AGGM25LocalCouplingCore`)

This module establishes the probabilistic, coupling, and decision-list foundations for the
formalization of Alekseev, Göös, Guan, Maystre, Riazanov, Sokolov, and Yuan (*CCC 2025*,
`doi:10.4230/LIPIcs.CCC.2025.29`):

1. **Joint Distributions, Total Variation, & Repaired Product-TV Lemma 9 (`Section 1`):**
   - `JointDist α β`, marginals `fstMargin` / `sndMargin`, symmetric swap `swapJoint`, total
     variation distance `tvDist`, and coupling-to-TV inequality `tvDist_le_prob_ne`.
   - **Lemma 9 repair:** Explicitly refutes the printed `[[p > 0]]` sign typo in Lemma 9 at
     `p = 1/4` (`aggm25_lemma9_printed_sign_bug_refutation`: `Pr[u_i = 1] = 5/6 ≠ 1/2`), proves
     the repaired `[[p < 0]]` bit coupling (`lemma9BitCoupling`, `sndMargin_lemma9BitCoupling`),
     and establishes both the `2 n ε` coupling bound and the `2×` sharper `n ε` product-TV
     telescoping bound (`aggm25_lemma9_product_tv_le`, `aggm25_lemma9_coupling_tv_le`).
2. **Multiplicative `(ε, k)`-Independence, Amplification, & Padding (`Section 2`):**
   - `IsMultEpsKIndep` matching AGGM '25's multiplicative marginal definition and bridging to
     `AlmostKWiseIndep` / `KWiseIndepBool`, plus uniform-coordinate padding (`padUniformDist`).
   - **Lemma 13 repair:** Refutes the unguarded `(1 + ε)^t ≤ 1 + 2 t ε` inequality at
     `t = 4, ε = 1/2` (`aggm25_lemma13_unguarded_refutation`) and proves `aggm25_lemma13_prod`
     under the explicit guard `t * ε ≤ 1/2`.
   - **Lemma 11:** Proves both the purely rational Chebyshev majority amplification bound
     (`aggm25_lemma11_rational_chebyshev_amp`, advantage `≥ 3/4` for `t δ^2 ≥ 8`) and the
     Hoeffding form via `hoeffding_prodSeq_le` (`aggm25_lemma11_hoeffding_amp`, for `t δ^2 ≥ 2`).
3. **Local Couplings, Semi-Couplings, & Decision Lists (`Section 3`):**
   - `IsSemiCoupling`, `IsLocalCoupling`, product and uniform-padding preservation.
   - `TermDL` (width-`k` decision lists with explicit default bit, bridging to
     `KS04ChebyshevAndDecisionListPTFCore.DecisionList.eval`), proving **Theorem 3**
     (`aggm25_thm3_local_coupling_fools_decision_list`: `Pr[L(x) ≠ L(y)] ≤ 2 k ε`) together with
     `DNF` and `CNF` fooling corollaries.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.AGGM25LocalCouplingCore

open scoped BigOperators
open PNP.IK10MomentMethodChernoffCore
open PNP.IK10ReadOnceKWiseConcentrationCore
open PNP.BassilySmithShuffleSeparationCore
open PNP.Boppana97DNFInfluenceBoundCore
open PNP.KS04ChebyshevAndDecisionListPTFCore (DLRule DecisionList.eval)

/-! ## Section 1: Joint Distributions, Total Variation, & Repaired Lemma 9 -/

section JointAndTV

/-- A joint finite probability distribution on `α × β`. -/
abbrev JointDist (α β : Type*) [Fintype α] [Fintype β] := ProbDist (α × β)

/-- First marginal distribution of a `JointDist α β`. -/
noncomputable def fstMargin {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    (μ : JointDist α β) : ProbDist α :=
  mapProbDist Prod.fst μ

/-- Second marginal distribution of a `JointDist α β`. -/
noncomputable def sndMargin {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (μ : JointDist α β) : ProbDist β :=
  mapProbDist Prod.snd μ

/-- Symmetric swap of a `JointDist α β` to `JointDist β α`. -/
noncomputable def swapJoint {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (μ : JointDist α β) : JointDist β α :=
  mapProbDist Prod.swap μ

/-- Explicit formula for the point mass of `fstMargin μ`. -/
theorem fstMargin_p {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    (μ : JointDist α β) (a : α) :
    (fstMargin μ).p a = ∑ b : β, μ.p (a, b) := by
  unfold fstMargin mapProbDist
  dsimp only
  rw [Fintype.sum_prod_type]
  have h1 : ∀ x : α, (∑ b : β, if x = a then μ.p (x, b) else 0) =
      if x = a then ∑ b : β, μ.p (x, b) else 0 := by
    intro x
    split_ifs <;> simp
  simp_rw [h1, Finset.sum_ite_eq', Finset.mem_univ]
  simp

/-- Explicit formula for the point mass of `sndMargin μ`. -/
theorem sndMargin_p {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (μ : JointDist α β) (b : β) :
    (sndMargin μ).p b = ∑ a : α, μ.p (a, b) := by
  unfold sndMargin mapProbDist
  dsimp only
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  have h1 : ∀ y : β, (∑ a : α, if y = b then μ.p (a, y) else 0) =
      if y = b then ∑ a : α, μ.p (a, y) else 0 := by
    intro y
    split_ifs <;> simp
  simp_rw [h1, Finset.sum_ite_eq', Finset.mem_univ]
  simp

/-- Explicit formula for the point mass of `swapJoint μ`. -/
theorem swapJoint_p {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (μ : JointDist α β) (b : β) (a : α) :
    (swapJoint μ).p (b, a) = μ.p (a, b) := by
  unfold swapJoint mapProbDist
  dsimp only
  have h1 : ∀ p : α × β, (if p.swap = (b, a) then μ.p p else 0) =
      if p = (a, b) then μ.p (a, b) else 0 := by
    intro ⟨x, y⟩
    by_cases hx : x = a <;> by_cases hy : y = b <;> simp [Prod.swap, hx, hy]
  simp_rw [h1]
  simp

/-- Second marginal of `swapJoint μ` equals `fstMargin μ`. -/
theorem sndMargin_swapJoint {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (μ : JointDist α β) : sndMargin (swapJoint μ) = fstMargin μ := by
  ext a
  rw [sndMargin_p, fstMargin_p]
  refine Finset.sum_congr rfl fun b _ => ?_
  exact swapJoint_p μ b a

/-- First marginal of `swapJoint μ` equals `sndMargin μ`. -/
theorem fstMargin_swapJoint {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (μ : JointDist α β) : fstMargin (swapJoint μ) = sndMargin μ := by
  ext b
  rw [fstMargin_p, sndMargin_p]
  refine Finset.sum_congr rfl fun a _ => ?_
  exact swapJoint_p μ b a

/-- Event probability on `fstMargin μ` equals the corresponding joint event probability. -/
theorem probEvent_fstMargin {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    (μ : JointDist α β) (E : α → Prop) [DecidablePred E] :
    probEvent (fstMargin μ) E = probEvent μ (fun p => E p.1) := by
  unfold probEvent
  simp_rw [fstMargin_p]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  split_ifs <;> simp

/-- Event probability on `sndMargin μ` equals the corresponding joint event probability. -/
theorem probEvent_sndMargin {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (μ : JointDist α β) (E : β → Prop) [DecidablePred E] :
    probEvent (sndMargin μ) E = probEvent μ (fun p => E p.2) := by
  unfold probEvent
  simp_rw [sndMargin_p]
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  split_ifs <;> simp

/-- Event probability on `mapProbDist f D` equals the pullback event probability on `D`. -/
theorem probEvent_mapProbDist {Ω Ω' : Type*} [Fintype Ω] [Fintype Ω'] [DecidableEq Ω']
    (f : Ω → Ω') (D : ProbDist Ω) (E : Ω' → Prop) [DecidablePred E] :
    probEvent (mapProbDist f D) E = probEvent D (fun ω => E (f ω)) := by
  have h1 : probEvent (mapProbDist f D) E =
      expect (mapProbDist f D) (fun y => if E y then 1 else 0) := by
    unfold probEvent expect
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases hy : E y <;> simp [hy]
  have h2 : probEvent D (fun ω => E (f ω)) =
      expect D (fun ω => if E (f ω) then 1 else 0) := by
    unfold probEvent expect
    refine Finset.sum_congr rfl fun ω _ => ?_
    by_cases hω : E (f ω) <;> simp [hω]
  rw [h1, expect_mapProbDist, h2]

/-- Independent product of two distributions `P : ProbDist α` and `Q : ProbDist β`. -/
noncomputable def prodJoint {α β : Type*} [Fintype α] [Fintype β]
    (P : ProbDist α) (Q : ProbDist β) : JointDist α β where
  p ab := P.p ab.1 * Q.p ab.2
  nonneg ab := mul_nonneg (P.nonneg ab.1) (Q.nonneg ab.2)
  sum_one := by
    rw [Fintype.sum_prod_type]
    calc
      ∑ a : α, ∑ b : β, P.p a * Q.p b
          = ∑ a : α, P.p a * ∑ b : β, Q.p b :=
            Finset.sum_congr rfl fun a _ => (Finset.mul_sum _ _ _).symm
      _ = ∑ a : α, P.p a := by simp [Q.sum_one]
      _ = 1 := P.sum_one

/-- First marginal of `prodJoint P Q` is `P`. -/
theorem fstMargin_prodJoint {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    (P : ProbDist α) (Q : ProbDist β) : fstMargin (prodJoint P Q) = P := by
  ext a
  rw [fstMargin_p]
  dsimp only [prodJoint]
  rw [← Finset.mul_sum, Q.sum_one, mul_one]

/-- Second marginal of `prodJoint P Q` is `Q`. -/
theorem sndMargin_prodJoint {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (P : ProbDist α) (Q : ProbDist β) : sndMargin (prodJoint P Q) = Q := by
  ext b
  rw [sndMargin_p]
  dsimp only [prodJoint]
  rw [← Finset.sum_mul, P.sum_one, one_mul]

/-- Pointwise formula for `prodSeqProbDist`: `(prodSeqProbDist α n Ds).p f = ∏ i, (Ds i).p (f i)`. -/
theorem prodSeqProbDist_p {α : Type*} [Fintype α] :
    ∀ (n : ℕ) (Ds : Fin n → ProbDist α) (f : Fin n → α),
      (prodSeqProbDist α n Ds).p f = ∏ i : Fin n, (Ds i).p (f i)
  | 0, _, _ => by
      simp [prodSeqProbDist]
      rfl
  | n + 1, Ds, f => by
      have ih := prodSeqProbDist_p n (fun i => Ds i.succ) (fun i => f i.succ)
      change (Ds 0).p (f 0) * (prodSeqProbDist α n (fun i => Ds i.succ)).p (fun i => f i.succ) =
        ∏ i : Fin (n + 1), (Ds i).p (f i)
      rw [ih, Fin.prod_univ_succ]

/-- Product-distribution factorization of independent events `∀ b, P b (xs b)`. -/
theorem probEvent_prodSeq_forall {α : Type*} [Fintype α]
    (t : ℕ) (Ds : Fin t → ProbDist α) (P : Fin t → α → Prop)
    [∀ b, DecidablePred (P b)] :
    probEvent (prodSeqProbDist α t Ds) (fun xs => ∀ b : Fin t, P b (xs b)) =
      ∏ b : Fin t, probEvent (Ds b) (P b) := by
  have h1 : probEvent (prodSeqProbDist α t Ds) (fun xs => ∀ b : Fin t, P b (xs b)) =
      expect (prodSeqProbDist α t Ds) (fun xs => ∏ b : Fin t, if P b (xs b) then (1 : ℝ) else 0) := by
    unfold probEvent expect
    refine Finset.sum_congr rfl fun xs _ => ?_
    by_cases h : ∀ b : Fin t, P b (xs b)
    · have hp : (∏ b : Fin t, if P b (xs b) then (1 : ℝ) else 0) = 1 :=
        Finset.prod_eq_one fun b _ => by simp [h b]
      simp [h, hp]
    · push Not at h
      obtain ⟨b₀, hb₀⟩ := h
      have hp : (∏ b : Fin t, if P b (xs b) then (1 : ℝ) else 0) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ b₀) (by simp [hb₀])
      have hneg : ¬ ∀ b : Fin t, P b (xs b) := fun hall => hb₀ (hall b₀)
      simp [hneg, hp]
  let g : Fin t → α → ℝ := fun b ω => if P b ω then 1 else 0
  have h2 : expect (prodSeqProbDist α t Ds) (fun xs => ∏ b : Fin t, if P b (xs b) then (1 : ℝ) else 0) =
      ∏ b : Fin t, expect (Ds b) (g b) :=
    expect_prodSeqProbDist_prod t Ds g
  rw [h1, h2]
  refine Finset.prod_congr rfl fun b _ => ?_
  unfold expect probEvent
  dsimp only [g]
  refine Finset.sum_congr rfl fun ω _ => ?_
  by_cases hω : P b ω <;> simp [hω]

/-- Total variation distance `½ ∑_ω |P(ω) - Q(ω)|` between two `ProbDist`s. -/
noncomputable def tvDist {Ω : Type*} [Fintype Ω] (P Q : ProbDist Ω) : ℝ :=
  (1 / 2 : ℝ) * ∑ ω : Ω, |P.p ω - Q.p ω|

/-- Total variation distance is nonnegative. -/
theorem tvDist_nonneg {Ω : Type*} [Fintype Ω] (P Q : ProbDist Ω) :
    0 ≤ tvDist P Q := by
  unfold tvDist
  positivity

/-- Total variation distance is symmetric. -/
theorem tvDist_symm {Ω : Type*} [Fintype Ω] (P Q : ProbDist Ω) :
    tvDist P Q = tvDist Q P := by
  unfold tvDist
  congr 1
  refine Finset.sum_congr rfl fun ω _ => abs_sub_comm _ _

/-- Every event difference `|Pr_P[E] - Pr_Q[E]|` is bounded by `tvDist P Q`. -/
theorem abs_probEvent_sub_le_tvDist {Ω : Type*} [Fintype Ω]
    (P Q : ProbDist Ω) (E : Ω → Prop) [DecidablePred E] :
    |probEvent P E - probEvent Q E| ≤ tvDist P Q := by
  have h1 : probEvent P E - probEvent Q E =
      ∑ ω : Ω, (if E ω then P.p ω - Q.p ω else 0) := by
    unfold probEvent
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun ω _ => ?_
    split_ifs <;> ring
  have h2 : probEvent P E - probEvent Q E =
      -(∑ ω : Ω, (if ¬E ω then P.p ω - Q.p ω else 0)) := by
    have hsum : (∑ ω : Ω, (if E ω then P.p ω - Q.p ω else 0)) +
        (∑ ω : Ω, (if ¬E ω then P.p ω - Q.p ω else 0)) = 0 := by
      rw [← Finset.sum_add_distrib]
      calc
        ∑ ω : Ω, ((if E ω then P.p ω - Q.p ω else 0) +
            (if ¬E ω then P.p ω - Q.p ω else 0))
            = ∑ ω : Ω, (P.p ω - Q.p ω) := by
              refine Finset.sum_congr rfl fun ω _ => ?_
              by_cases h : E ω <;> simp [h]
        _ = (∑ ω : Ω, P.p ω) - (∑ ω : Ω, Q.p ω) :=
              Finset.sum_sub_distrib (f := P.p) (g := Q.p)
        _ = 1 - 1 := by rw [P.sum_one, Q.sum_one]
        _ = 0 := sub_self 1
    linarith
  have hle1 : |probEvent P E - probEvent Q E| ≤
      ∑ ω : Ω, (if E ω then |P.p ω - Q.p ω| else 0) := by
    rw [h1]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun ω _ => ?_)
    split_ifs <;> simp
  have hle2 : |probEvent P E - probEvent Q E| ≤
      ∑ ω : Ω, (if ¬E ω then |P.p ω - Q.p ω| else 0) := by
    rw [h2, abs_neg]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun ω _ => ?_)
    split_ifs <;> simp
  have hadd :
      (∑ ω : Ω, (if E ω then |P.p ω - Q.p ω| else 0)) +
        (∑ ω : Ω, (if ¬E ω then |P.p ω - Q.p ω| else 0)) =
      ∑ ω : Ω, |P.p ω - Q.p ω| := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ω _ => ?_
    by_cases h : E ω <;> simp [h]
  unfold tvDist
  linarith

/-- One-sided event difference `Pr_P[E] - Pr_Q[E] ≤ tvDist P Q`. -/
theorem probEvent_sub_le_tvDist {Ω : Type*} [Fintype Ω]
    (P Q : ProbDist Ω) (E : Ω → Prop) [DecidablePred E] :
    probEvent P E - probEvent Q E ≤ tvDist P Q :=
  (le_abs_self _).trans (abs_probEvent_sub_le_tvDist P Q E)

/-- Coupling bound: any joint distribution `μ` on `Ω × Ω` satisfies
`tvDist (fstMargin μ) (sndMargin μ) ≤ Pr_{(x, y) ~ μ}[x ≠ y]`. -/
theorem tvDist_le_prob_ne {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (μ : JointDist Ω Ω) :
    tvDist (fstMargin μ) (sndMargin μ) ≤ probEvent μ (fun p => p.1 ≠ p.2) := by
  unfold tvDist
  have hpt : ∀ ω : Ω, |(fstMargin μ).p ω - (sndMargin μ).p ω| ≤
      (∑ y : Ω, if ω ≠ y then μ.p (ω, y) else 0) +
        (∑ x : Ω, if x ≠ ω then μ.p (x, ω) else 0) := by
    intro ω
    rw [fstMargin_p, sndMargin_p]
    have hsplit1 : (∑ y : Ω, μ.p (ω, y)) =
        μ.p (ω, ω) + ∑ y : Ω, (if ω ≠ y then μ.p (ω, y) else 0) := by
      have hm : ω ∈ (Finset.univ : Finset Ω) := Finset.mem_univ ω
      rw [← Finset.add_sum_erase _ _ hm]
      congr 1
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext y
      simp [Finset.mem_erase, ne_comm]
    have hsplit2 : (∑ x : Ω, μ.p (x, ω)) =
        μ.p (ω, ω) + ∑ x : Ω, (if x ≠ ω then μ.p (x, ω) else 0) := by
      have hm : ω ∈ (Finset.univ : Finset Ω) := Finset.mem_univ ω
      rw [← Finset.add_sum_erase _ _ hm]
      congr 1
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext x
      simp [Finset.mem_erase]
    rw [hsplit1, hsplit2]
    have hsub :
        (μ.p (ω, ω) + ∑ y : Ω, if ω ≠ y then μ.p (ω, y) else 0) -
          (μ.p (ω, ω) + ∑ x : Ω, if x ≠ ω then μ.p (x, ω) else 0) =
        (∑ y : Ω, if ω ≠ y then μ.p (ω, y) else 0) -
          (∑ x : Ω, if x ≠ ω then μ.p (x, ω) else 0) := by ring
    rw [hsub]
    have ha : 0 ≤ ∑ y : Ω, if ω ≠ y then μ.p (ω, y) else 0 :=
      Finset.sum_nonneg fun y _ => by split_ifs; exact μ.nonneg _; exact le_rfl
    have hb : 0 ≤ ∑ x : Ω, if x ≠ ω then μ.p (x, ω) else 0 :=
      Finset.sum_nonneg fun x _ => by split_ifs; exact μ.nonneg _; exact le_rfl
    exact (abs_sub _ _).trans (by rw [abs_of_nonneg ha, abs_of_nonneg hb])
  have hsum : ∑ ω : Ω, |(fstMargin μ).p ω - (sndMargin μ).p ω| ≤
      2 * probEvent μ (fun p => p.1 ≠ p.2) := by
    have h1 := Finset.sum_le_sum fun ω (_ : ω ∈ Finset.univ) => hpt ω
    rw [Finset.sum_add_distrib] at h1
    have hs1 : (∑ ω : Ω, ∑ y : Ω, if ω ≠ y then μ.p (ω, y) else 0) =
        probEvent μ (fun p => p.1 ≠ p.2) := by
      unfold probEvent
      rw [Fintype.sum_prod_type]
    have hs2 : (∑ ω : Ω, ∑ x : Ω, if x ≠ ω then μ.p (x, ω) else 0) =
        probEvent μ (fun p => p.1 ≠ p.2) := by
      unfold probEvent
      rw [Fintype.sum_prod_type, Finset.sum_comm]
    linarith
  linarith

/-- Product total-variation telescoping bound: if `P` and `Q` are independent product distributions
over `Fin n → α`, then `tvDist P Q ≤ ∑ i, tvDist (Ds₁ i) (Ds₂ i)`. -/
theorem tvDist_prodSeq_le_sum {α : Type*} [Fintype α] :
    ∀ (n : ℕ) (Ds₁ Ds₂ : Fin n → ProbDist α),
      tvDist (prodSeqProbDist α n Ds₁) (prodSeqProbDist α n Ds₂) ≤
        ∑ i : Fin n, tvDist (Ds₁ i) (Ds₂ i)
  | 0, _, _ => by
      unfold tvDist prodSeqProbDist
      simp
  | n + 1, Ds₁, Ds₂ => by
      have ih := tvDist_prodSeq_le_sum n (fun i => Ds₁ i.succ) (fun i => Ds₂ i.succ)
      let e : (Fin (n + 1) → α) ≃ α × (Fin n → α) :=
        { toFun := fun f => (f 0, fun i => f i.succ)
          invFun := fun p => Fin.cases p.1 p.2
          left_inv := fun f => by funext i; cases i using Fin.cases <;> rfl
          right_inv := fun ⟨_, _⟩ => rfl }
      have hsum_eq :
          ∑ f : Fin (n + 1) → α,
              |(prodSeqProbDist α (n + 1) Ds₁).p f - (prodSeqProbDist α (n + 1) Ds₂).p f| =
            ∑ a : α, ∑ g : Fin n → α,
              |(Ds₁ 0).p a * (prodSeqProbDist α n (fun i => Ds₁ i.succ)).p g -
                (Ds₂ 0).p a * (prodSeqProbDist α n (fun i => Ds₂ i.succ)).p g| := by
        rw [Fintype.sum_equiv e
          (fun f => |(prodSeqProbDist α (n + 1) Ds₁).p f -
            (prodSeqProbDist α (n + 1) Ds₂).p f|)
          (fun p => |(Ds₁ 0).p p.1 * (prodSeqProbDist α n (fun i => Ds₁ i.succ)).p p.2 -
            (Ds₂ 0).p p.1 * (prodSeqProbDist α n (fun i => Ds₂ i.succ)).p p.2|)
          (fun _ => rfl)]
        exact Fintype.sum_prod_type _
      have htri :
          ∑ a : α, ∑ g : Fin n → α,
              |(Ds₁ 0).p a * (prodSeqProbDist α n (fun i => Ds₁ i.succ)).p g -
                (Ds₂ 0).p a * (prodSeqProbDist α n (fun i => Ds₂ i.succ)).p g| ≤
            (∑ a : α, |(Ds₁ 0).p a - (Ds₂ 0).p a|) +
              ∑ g : Fin n → α, |(prodSeqProbDist α n (fun i => Ds₁ i.succ)).p g -
                (prodSeqProbDist α n (fun i => Ds₂ i.succ)).p g| := by
        let P₁ := prodSeqProbDist α n (fun i => Ds₁ i.succ)
        let P₂ := prodSeqProbDist α n (fun i => Ds₂ i.succ)
        have hstep : ∀ a : α, ∀ g : Fin n → α,
            |(Ds₁ 0).p a * P₁.p g - (Ds₂ 0).p a * P₂.p g| ≤
              |(Ds₁ 0).p a - (Ds₂ 0).p a| * P₁.p g + (Ds₂ 0).p a * |P₁.p g - P₂.p g| := by
          intro a g
          have hid : (Ds₁ 0).p a * P₁.p g - (Ds₂ 0).p a * P₂.p g =
              ((Ds₁ 0).p a - (Ds₂ 0).p a) * P₁.p g + (Ds₂ 0).p a * (P₁.p g - P₂.p g) := by
            ring
          rw [hid]
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul, abs_mul, abs_of_nonneg (P₁.nonneg g), abs_of_nonneg ((Ds₂ 0).nonneg a)]
        calc
          ∑ a : α, ∑ g : Fin n → α, |(Ds₁ 0).p a * P₁.p g - (Ds₂ 0).p a * P₂.p g|
              ≤ ∑ a : α, ∑ g : Fin n → α,
                  (|(Ds₁ 0).p a - (Ds₂ 0).p a| * P₁.p g +
                    (Ds₂ 0).p a * |P₁.p g - P₂.p g|) := by
                refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun g _ => hstep a g
          _ = (∑ a : α, |(Ds₁ 0).p a - (Ds₂ 0).p a| * ∑ g : Fin n → α, P₁.p g) +
                ((∑ a : α, (Ds₂ 0).p a) * ∑ g : Fin n → α, |P₁.p g - P₂.p g|) := by
                simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
                congr 1
                rw [← Finset.sum_mul]
          _ = (∑ a : α, |(Ds₁ 0).p a - (Ds₂ 0).p a|) + ∑ g : Fin n → α, |P₁.p g - P₂.p g| := by
                rw [P₁.sum_one, (Ds₂ 0).sum_one, one_mul]
                simp
      unfold tvDist at ih ⊢
      rw [hsum_eq, Fin.sum_univ_succ]
      linarith

/-- Bernoulli single-bit distribution on `Bool` with `Pr[true] = p`. -/
noncomputable def bernBitDist (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : ProbDist Bool where
  p b := if b then p else 1 - p
  nonneg b := by cases b <;> simp <;> linarith
  sum_one := by simp [Fintype.sum_bool]

/-- Point mass of `bernBitDist p` at `true` equals `p`. -/
@[simp] theorem bernBitDist_true (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (bernBitDist p hp0 hp1).p true = p := rfl

/-- Point mass of `bernBitDist p` at `false` equals `1 - p`. -/
@[simp] theorem bernBitDist_false (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (bernBitDist p hp0 hp1).p false = 1 - p := rfl

/-- Total variation distance between two `bernBitDist`s equals `|p - q|`. -/
theorem tvDist_bernBitDist {p q : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    tvDist (bernBitDist p hp0 hp1) (bernBitDist q hq0 hq1) = |p - q| := by
  unfold tvDist
  rw [Fintype.sum_bool]
  simp only [bernBitDist_true, bernBitDist_false]
  have hneg : |(1 - p) - (1 - q)| = |p - q| := by
    rw [show (1 - p) - (1 - q) = -(p - q) by ring, abs_neg]
  rw [hneg]
  ring

/-- The uniform distribution on `Bool` equals `bernBitDist (1 / 2)`. -/
theorem unifProbDist_bool_eq_bern :
    unifProbDist Bool = bernBitDist (1 / 2) (by norm_num) (by norm_num) := by
  ext b
  cases b <;> norm_num [unifProbDist, bernBitDist]

/-- The uniform distribution on `Fin n → Bool` equals the `n`-fold product of `unifProbDist Bool`. -/
theorem unifProbDist_fin_bool_eq_prodSeq (n : ℕ) :
    unifProbDist (Fin n → Bool) = prodSeqProbDist Bool n (fun _ => unifProbDist Bool) := by
  ext f
  rw [prodSeqProbDist_p]
  have hcard : Fintype.card (Fin n → Bool) = 2 ^ n := by simp
  have hprod : (∏ _i : Fin n, (unifProbDist Bool).p (f _i)) = ((2 ^ n : ℕ) : ℝ)⁻¹ := by
    have hpt : ∀ i : Fin n, (unifProbDist Bool).p (f i) = (2 : ℝ)⁻¹ := by
      intro i
      simp [unifProbDist]
    rw [Finset.prod_congr rfl (fun i _ => hpt i), Finset.prod_const, Finset.card_fin]
    simp [inv_pow]
  rw [hprod]
  simp [unifProbDist, hcard]

/-- **Printed Lemma 9 Sign-Bug Refutation (`[AGGM25-E2]`):**
The printed coupling in Lemma 9 sets `u_i := [[p > 0]]` with probability
`1 - 1 / (1 + 2|p|)` when `Pr[x_i = 1] = 1/2 + p`. At `p = 1/4`, this yields
`Pr[u_i = 1] = 5/6 ≠ 1/2`, failing uniformity. -/
theorem aggm25_lemma9_printed_sign_bug_refutation :
    let p : ℝ := 1 / 4
    let stayProb : ℝ := 1 / (1 + 2 * |p|)
    let buggyProbTrue : ℝ := (1 / 2 + p) * stayProb + (if 0 < p then 1 else 0) * (1 - stayProb)
    buggyProbTrue = 5 / 6 ∧ buggyProbTrue ≠ 1 / 2 := by
  norm_num

/-- **Repaired Lemma 9 Single-Bit Coupling (`[AGGM25-E2]`):**
Given bias `p` with `|p| ≤ 1 / 2`, setting `u_i := x_i` with probability `1 / (1 + 2|p|)` and
`u_i := [[p < 0]]` with probability `1 - 1 / (1 + 2|p|)` yields an exact joint coupling of
`bernBitDist (1/2 + p)` and `unifProbDist Bool` with `Pr[x_i ≠ u_i] ≤ 2|p|`. -/
noncomputable def lemma9BitCoupling (p : ℝ) (hp : |p| ≤ 1 / 2) : JointDist Bool Bool :=
  let stay : ℝ := 1 / (1 + 2 * |p|)
  let resetBit : Bool := decide (p < 0)
  let px : ProbDist Bool := bernBitDist (1 / 2 + p) (by linarith [abs_le.mp hp])
    (by linarith [abs_le.mp hp])
  { p xy :=
      (if xy.1 = xy.2 then px.p xy.1 * stay else 0) +
      (if xy.2 = resetBit then px.p xy.1 * (1 - stay) else 0)
    nonneg := fun ⟨x, u⟩ => by
      have hden : (0 : ℝ) < 1 + 2 * |p| := by positivity
      have hstay0 : 0 ≤ stay := div_nonneg zero_le_one hden.le
      have hstay1 : stay ≤ 1 := div_le_one_of_le₀ (by linarith [abs_nonneg p]) hden.le
      have h1s : 0 ≤ 1 - stay := sub_nonneg.mpr hstay1
      have hpx := px.nonneg x
      split_ifs <;> positivity
    sum_one := by
      rw [Fintype.sum_prod_type]
      have hsum_u : ∀ x : Bool,
          ∑ u : Bool, ((if x = u then px.p x * stay else 0) +
            (if u = resetBit then px.p x * (1 - stay) else 0)) = px.p x := by
        intro x
        rw [Finset.sum_add_distrib]
        cases x <;> cases resetBit <;> simp [Fintype.sum_bool] <;> ring
      simp_rw [hsum_u]
      exact px.sum_one }

/-- First marginal of `lemma9BitCoupling p hp` is `bernBitDist (1/2 + p)`. -/
theorem fstMargin_lemma9BitCoupling (p : ℝ) (hp : |p| ≤ 1 / 2) :
    fstMargin (lemma9BitCoupling p hp) =
      bernBitDist (1 / 2 + p) (by linarith [abs_le.mp hp]) (by linarith [abs_le.mp hp]) := by
  ext x
  rw [fstMargin_p]
  dsimp only [lemma9BitCoupling]
  rw [Finset.sum_add_distrib]
  cases x <;> cases hrb : decide (p < 0) <;> simp [Fintype.sum_bool] <;> ring

/-- Second marginal of `lemma9BitCoupling p hp` is exact `unifProbDist Bool` (`Pr[u = true] = 1/2`),
repairing the `[[p > 0]]` sign bug in Lemma 9 (`[AGGM25-E2]`). -/
theorem sndMargin_lemma9BitCoupling (p : ℝ) (hp : |p| ≤ 1 / 2) :
    sndMargin (lemma9BitCoupling p hp) = unifProbDist Bool := by
  rw [unifProbDist_bool_eq_bern]
  ext u
  rw [sndMargin_p]
  dsimp only [lemma9BitCoupling]
  rw [Finset.sum_add_distrib, Fintype.sum_bool, Fintype.sum_bool]
  have hden : (0 : ℝ) < 1 + 2 * |p| := by positivity
  by_cases hp0 : p < 0
  · have hrb : decide (p < 0) = true := decide_eq_true hp0
    have habs : |p| = -p := abs_of_neg hp0
    cases u
    · simp only [hrb, Bool.false_eq_true, ↓reduceIte, Bool.true_eq_false, add_zero, zero_add,
        bernBitDist_false, bernBitDist_true]
      field_simp [ne_of_gt hden]
      rw [habs]
      ring
    · simp only [hrb, ↓reduceIte, Bool.false_eq_true, zero_add, bernBitDist_true,
        bernBitDist_false]
      field_simp [ne_of_gt hden]
      rw [habs]
      ring
  · have hp_ge : 0 ≤ p := not_lt.mp hp0
    have hrb : decide (p < 0) = false := decide_eq_false hp0
    have habs : |p| = p := abs_of_nonneg hp_ge
    cases u
    · simp only [hrb, ↓reduceIte, Bool.true_eq_false, zero_add, bernBitDist_false,
        bernBitDist_true]
      field_simp [ne_of_gt hden]
      rw [habs]
      ring
    · simp only [hrb, Bool.true_eq_false, ↓reduceIte, Bool.false_eq_true, add_zero,
        bernBitDist_true, bernBitDist_false]
      field_simp [ne_of_gt hden]
      rw [habs]

/-- Disagreement probability of `lemma9BitCoupling p hp` is at most `2 * |p|`. -/
theorem prob_ne_lemma9BitCoupling (p : ℝ) (hp : |p| ≤ 1 / 2) :
    probEvent (lemma9BitCoupling p hp) (fun xu => xu.1 ≠ xu.2) ≤ 2 * |p| := by
  have hden : (0 : ℝ) < 1 + 2 * |p| := by positivity
  have hden_ge : 1 ≤ 1 + 2 * |p| := by linarith [abs_nonneg p]
  have h1s : 1 - 1 / (1 + 2 * |p|) ≤ 2 * |p| := by
    rw [one_sub_div (ne_of_gt hden), add_sub_cancel_left]
    exact div_le_self (mul_nonneg zero_le_two (abs_nonneg p)) hden_ge
  unfold probEvent lemma9BitCoupling
  rw [Fintype.sum_prod_type]
  have hbound : ∀ x : Bool,
      ∑ u : Bool, (if x ≠ u then
        (if x = u then (bernBitDist (1 / 2 + p) (by linarith [abs_le.mp hp])
          (by linarith [abs_le.mp hp])).p x * (1 / (1 + 2 * |p|)) else 0) +
        (if u = decide (p < 0) then (bernBitDist (1 / 2 + p) (by linarith [abs_le.mp hp])
          (by linarith [abs_le.mp hp])).p x * (1 - 1 / (1 + 2 * |p|)) else 0)
        else 0) ≤
      (bernBitDist (1 / 2 + p) (by linarith [abs_le.mp hp])
        (by linarith [abs_le.mp hp])).p x * (1 - 1 / (1 + 2 * |p|)) := by
    intro x
    let px := bernBitDist (1 / 2 + p) (by linarith [abs_le.mp hp]) (by linarith [abs_le.mp hp])
    have h1s_nn : 0 ≤ 1 - (1 + 2 * |p|)⁻¹ := by
      rw [← one_div, one_sub_div (ne_of_gt hden)]
      positivity
    have hpx_f : 0 ≤ 1 - (2⁻¹ + p) := by linarith [abs_le.mp hp]
    have hpx_t : 0 ≤ 2⁻¹ + p := by linarith [abs_le.mp hp]
    cases x <;> cases hrb : decide (p < 0) <;> simp [Fintype.sum_bool, hrb]
    · exact mul_nonneg hpx_f h1s_nn
    · exact mul_nonneg hpx_t h1s_nn
  calc
    ∑ x : Bool, ∑ u : Bool, _
        ≤ ∑ x : Bool, (bernBitDist (1 / 2 + p) (by linarith [abs_le.mp hp])
            (by linarith [abs_le.mp hp])).p x * (1 - 1 / (1 + 2 * |p|)) :=
          Finset.sum_le_sum fun x _ => hbound x
    _ = 1 - 1 / (1 + 2 * |p|) := by
          rw [← Finset.sum_mul, (bernBitDist _ _ _).sum_one, one_mul]
    _ ≤ 2 * |p| := h1s

/-- **Lemma 9 (Product TV Bound, Repaired `2 n ε` & `2×` Sharper `n ε` Forms `[AGGM25-E2]`):**
If `D = prodSeqProbDist Bool n Ds` has `|(Ds i).p true - 1 / 2| ≤ ε` for every `i : Fin n`, then
`tvDist D (unifProbDist (Fin n → Bool)) ≤ n * ε` (hence also `≤ 2 * n * ε`). -/
theorem aggm25_lemma9_product_tv_le {n : ℕ} (Ds : Fin n → ProbDist Bool) {ε : ℝ}
    (hbias : ∀ i : Fin n, |(Ds i).p true - 1 / 2| ≤ ε) :
    tvDist (prodSeqProbDist Bool n Ds) (unifProbDist (Fin n → Bool)) ≤ (n : ℝ) * ε ∧
      tvDist (prodSeqProbDist Bool n Ds) (unifProbDist (Fin n → Bool)) ≤ 2 * (n : ℝ) * ε := by
  have hds_eq : ∀ i : Fin n,
      Ds i = bernBitDist ((Ds i).p true) ((Ds i).nonneg true) ((Ds i).le_one true) := by
    intro i
    ext b
    cases b
    · have hsum := (Ds i).sum_one
      rw [Fintype.sum_bool] at hsum
      simp only [bernBitDist_false]
      linarith
    · rfl
  have htv_i : ∀ i : Fin n, tvDist (Ds i) (unifProbDist Bool) = |(Ds i).p true - 1 / 2| := by
    intro i
    conv_lhs => rw [hds_eq i, unifProbDist_bool_eq_bern]
    exact tvDist_bernBitDist _ _ _ _
  have htv_sum :
      tvDist (prodSeqProbDist Bool n Ds) (unifProbDist (Fin n → Bool)) ≤
        ∑ i : Fin n, |(Ds i).p true - 1 / 2| := by
    rw [unifProbDist_fin_bool_eq_prodSeq]
    refine (tvDist_prodSeq_le_sum n Ds (fun _ => unifProbDist Bool)).trans ?_
    refine Finset.sum_le_sum fun i _ => ?_
    rw [htv_i i]
  have hle_ne : tvDist (prodSeqProbDist Bool n Ds) (unifProbDist (Fin n → Bool)) ≤ (n : ℝ) * ε := by
    refine htv_sum.trans ?_
    calc
      ∑ i : Fin n, |(Ds i).p true - 1 / 2| ≤ ∑ _i : Fin n, ε :=
        Finset.sum_le_sum fun i _ => hbias i
      _ = (n : ℝ) * ε := by simp [Finset.sum_const, nsmul_eq_mul]
  have hnn : 0 ≤ (n : ℝ) * ε := (tvDist_nonneg _ _).trans hle_ne
  exact ⟨hle_ne, by linarith⟩

/-- Coordinatewise `[[p < 0]]` product coupling for Lemma 9: when `|(Ds i).p true - 1/2| ≤ ε ≤ 1/2`,
pairs `prodSeqProbDist Bool n Ds` and `unifProbDist (Fin n → Bool)` with per-bit disagreement at
most `2 * ε` and total variation at most `2 * n * ε`. -/
theorem aggm25_lemma9_coupling_tv_le {n : ℕ} (Ds : Fin n → ProbDist Bool) {ε : ℝ}
    (hε_half : ε ≤ 1 / 2) (hbias : ∀ i : Fin n, |(Ds i).p true - 1 / 2| ≤ ε) :
    ∃ μ : JointDist (Fin n → Bool) (Fin n → Bool),
      fstMargin μ = prodSeqProbDist Bool n Ds ∧
      sndMargin μ = unifProbDist (Fin n → Bool) ∧
      (∀ i : Fin n, probEvent μ (fun xu => xu.1 i ≠ xu.2 i) ≤ 2 * ε) ∧
      tvDist (fstMargin μ) (sndMargin μ) ≤ 2 * (n : ℝ) * ε := by
  let p : Fin n → ℝ := fun i => (Ds i).p true - 1 / 2
  have hp : ∀ i : Fin n, |p i| ≤ 1 / 2 := fun i => (hbias i).trans hε_half
  let bitC : Fin n → JointDist Bool Bool := fun i => lemma9BitCoupling (p i) (hp i)
  let seqC : ProbDist (Fin n → Bool × Bool) := prodSeqProbDist (Bool × Bool) n bitC
  let splitEquiv : (Fin n → Bool × Bool) ≃ (Fin n → Bool) × (Fin n → Bool) :=
    { toFun := fun f => (fun i => (f i).1, fun i => (f i).2)
      invFun := fun xy i => (xy.1 i, xy.2 i)
      left_inv := fun _ => rfl
      right_inv := fun ⟨_, _⟩ => rfl }
  let μ : JointDist (Fin n → Bool) (Fin n → Bool) := mapProbDist splitEquiv seqC
  have hμ_p : ∀ x u : Fin n → Bool, μ.p (x, u) = seqC.p (fun i => (x i, u i)) := by
    intro x u
    unfold μ mapProbDist
    dsimp only
    have h1 : ∀ f : Fin n → Bool × Bool,
        (if splitEquiv f = (x, u) then seqC.p f else 0) =
          if f = (fun i => (x i, u i)) then seqC.p f else 0 := by
      intro f
      have heq : splitEquiv f = (x, u) ↔ f = (fun i => (x i, u i)) := by
        constructor
        · intro h
          funext i
          ext
          · exact congrFun (congrArg Prod.fst h) i
          · exact congrFun (congrArg Prod.snd h) i
        · intro h
          subst h
          rfl
      simp [heq]
    simp_rw [h1]
    simp
  have hds_eq : ∀ i : Fin n,
      Ds i = bernBitDist (1 / 2 + p i) (by linarith [abs_le.mp (hp i)])
        (by linarith [abs_le.mp (hp i)]) := by
    intro i
    ext b
    cases b
    · have hsum := (Ds i).sum_one
      rw [Fintype.sum_bool] at hsum
      simp only [bernBitDist_false, p]
      linarith
    · simp [p]
  have hfst : fstMargin μ = prodSeqProbDist Bool n Ds := by
    ext x
    rw [fstMargin_p, prodSeqProbDist_p]
    simp_rw [hμ_p, seqC, prodSeqProbDist_p]
    have hsum_prod :
        ∑ u : Fin n → Bool, ∏ i : Fin n, (bitC i).p (x i, u i) =
          ∏ i : Fin n, ∑ b : Bool, (bitC i).p (x i, b) := by
      symm
      exact Fintype.prod_sum (fun i b => (bitC i).p (x i, b))
    rw [hsum_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    have hm := fstMargin_lemma9BitCoupling (p i) (hp i)
    have hpt := congrArg (fun D : ProbDist Bool => D.p (x i)) hm
    rw [fstMargin_p] at hpt
    rw [hds_eq i]
    exact hpt
  have hsnd : sndMargin μ = unifProbDist (Fin n → Bool) := by
    rw [unifProbDist_fin_bool_eq_prodSeq]
    ext u
    rw [sndMargin_p, prodSeqProbDist_p]
    simp_rw [hμ_p, seqC, prodSeqProbDist_p]
    have hsum_prod :
        ∑ x : Fin n → Bool, ∏ i : Fin n, (bitC i).p (x i, u i) =
          ∏ i : Fin n, ∑ b : Bool, (bitC i).p (b, u i) := by
      symm
      exact Fintype.prod_sum (fun i b => (bitC i).p (b, u i))
    rw [hsum_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    have hm := sndMargin_lemma9BitCoupling (p i) (hp i)
    have hpt := congrArg (fun D : ProbDist Bool => D.p (u i)) hm
    rw [sndMargin_p] at hpt
    exact hpt
  have hcoord : ∀ i : Fin n, probEvent μ (fun xu => xu.1 i ≠ xu.2 i) ≤ 2 * ε := by
    intro i
    have h1 : probEvent μ (fun xu => xu.1 i ≠ xu.2 i) =
        probEvent seqC (fun f => (f i).1 ≠ (f i).2) := by
      unfold μ
      rw [probEvent_mapProbDist]
      rfl
    rw [h1]
    have h2 : probEvent seqC (fun f => (f i).1 ≠ (f i).2) =
        probEvent (bitC i) (fun ab => ab.1 ≠ ab.2) := by
      have hfac : probEvent seqC (fun f => (f i).1 ≠ (f i).2) =
          expect seqC (fun f => ∏ j : Fin n,
            if j = i then (if (f j).1 ≠ (f j).2 then (1 : ℝ) else 0) else 1) := by
        unfold probEvent expect
        refine Finset.sum_congr rfl fun f _ => ?_
        have hp_eq : (∏ j : Fin n, if j = i then
            (if (f j).1 ≠ (f j).2 then (1 : ℝ) else 0) else 1) =
            if (f i).1 ≠ (f i).2 then 1 else 0 := by
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
          have hrest : (∏ j ∈ Finset.univ.erase i,
              if j = i then (if (f j).1 ≠ (f j).2 then (1 : ℝ) else 0) else 1) = 1 :=
            Finset.prod_eq_one fun j hj => by
              simp [(Finset.mem_erase.mp hj).1]
          simp [hrest]
        dsimp only
        rw [hp_eq]
        by_cases hne : (f i).1 ≠ (f i).2 <;> simp [hne]
      let g : Fin n → (Bool × Bool) → ℝ :=
        fun j ab => if j = i then (if ab.1 ≠ ab.2 then (1 : ℝ) else 0) else 1
      have hexp : expect seqC (fun f => ∏ j : Fin n,
          if j = i then (if (f j).1 ≠ (f j).2 then (1 : ℝ) else 0) else 1) =
          ∏ j : Fin n, expect (bitC j) (g j) :=
        expect_prodSeqProbDist_prod n bitC g
      rw [hfac, hexp]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
      have hrest : (∏ j ∈ Finset.univ.erase i, expect (bitC j) (g j)) = 1 := by
        refine Finset.prod_eq_one fun j hj => ?_
        have hji : j ≠ i := (Finset.mem_erase.mp hj).1
        dsimp only [g]
        simp [hji, expect_const]
      rw [hrest, mul_one]
      dsimp only [g]
      simp only [↓reduceIte]
      unfold expect probEvent
      refine Finset.sum_congr rfl fun ab _ => ?_
      by_cases hne : ab.1 ≠ ab.2 <;> simp [hne]
    rw [h2]
    exact (prob_ne_lemma9BitCoupling (p i) (hp i)).trans (by linarith [hbias i])
  have htv : tvDist (fstMargin μ) (sndMargin μ) ≤ 2 * (n : ℝ) * ε := by
    rw [hfst, hsnd]
    exact (aggm25_lemma9_product_tv_le Ds hbias).2
  exact ⟨μ, hfst, hsnd, hcoord, htv⟩

end JointAndTV

/-! ## Section 2: Multiplicative `(ε, k)`-Independence, Amplification, & Padding -/

section MultEpsKIndep

/-- **Multiplicative `(ε, k)`-Independence (`IsMultEpsKIndep`, AGGM '25):**
Every coordinate subset `I : Finset (Fin n)` of size `|I| ≤ k` and every pattern `α` satisfies
`(1 - ε) * 2^{-|I|} ≤ Pr_D[x_I = α_I] ≤ (1 + ε) * 2^{-|I|}`. -/
def IsMultEpsKIndep {n : ℕ} (D : ProbDist (Fin n → Bool)) (ε : ℝ) (k : ℕ) : Prop :=
  ∀ I : Finset (Fin n), I.card ≤ k → ∀ α : Fin n → Bool,
    (1 - ε) * ((1 / 2 : ℝ) ^ I.card) ≤ probEvent D (fun x => ∀ i ∈ I, x i = α i) ∧
      probEvent D (fun x => ∀ i ∈ I, x i = α i) ≤ (1 + ε) * ((1 / 2 : ℝ) ^ I.card)

/-- Monotonicity of `IsMultEpsKIndep` in `ε` and `k`. -/
theorem IsMultEpsKIndep.mono {n : ℕ} {D : ProbDist (Fin n → Bool)} {ε₁ ε₂ : ℝ} {k₁ k₂ : ℕ}
    (h : IsMultEpsKIndep D ε₁ k₁) (hε : ε₁ ≤ ε₂) (hk : k₂ ≤ k₁) :
    IsMultEpsKIndep D ε₂ k₂ := by
  intro I hI α
  obtain ⟨hlo, hhi⟩ := h I (hI.trans hk) α
  have hpow : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ I.card := by positivity
  exact ⟨(mul_le_mul_of_nonneg_right (by linarith) hpow).trans hlo,
    hhi.trans (mul_le_mul_of_nonneg_right (by linarith) hpow)⟩

/-- Exact Boolean `k`-wise independence with uniform marginals implies `(0, k)`-independence. -/
theorem kWiseIndepBool_to_multEpsKIndep {n k : ℕ} {D : ProbDist (Fin n → Bool)}
    (hK : KWiseIndepBool D (fun i x => x i) k)
    (hUnif : ∀ i : Fin n, probEvent D (fun x => x i = true) = 1 / 2) :
    IsMultEpsKIndep D 0 k := by
  intro I hI α
  have heq : probEvent D (fun x => ∀ i ∈ I, x i = α i) =
      ∏ i ∈ I, probEvent D (fun x => x i = α i) := hK I hI α
  have hmarg : ∀ i : Fin n, probEvent D (fun x => x i = α i) = 1 / 2 := by
    intro i
    cases ha : α i
    · have hnot : probEvent D (fun x => x i = false) = probEvent D (fun x => ¬(x i = true)) := by
        unfold probEvent
        refine Finset.sum_congr rfl fun x _ => ?_
        cases x i <;> simp
      rw [hnot, probEvent_not, hUnif i]
      norm_num
    · exact hUnif i
  rw [heq, Finset.prod_congr rfl (fun i _ => hmarg i), Finset.prod_const]
  simp

/-- Elementary Bernoulli inequality in `ℝ`: `(1 - x) ^ t ≥ 1 - t * x` for `0 ≤ x ≤ 1`. -/
theorem real_one_sub_pow_ge {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ∀ t : ℕ, 1 - (t : ℝ) * x ≤ (1 - x) ^ t
  | 0 => by simp
  | t + 1 => by
      have ih := real_one_sub_pow_ge hx0 hx1 t
      have h1x : 0 ≤ 1 - x := sub_nonneg.mpr hx1
      have hmul : (1 - (t : ℝ) * x) * (1 - x) ≤ (1 - x) ^ t * (1 - x) :=
        mul_le_mul_of_nonneg_right ih h1x
      have hsq : 0 ≤ (t : ℝ) * x * x := by positivity
      rw [pow_succ]
      push_cast
      nlinarith

/-- Elementary upper bound `(1 + ε) ^ t ≤ 1 + 2 * t * ε` under the mandatory guard
`0 ≤ ε` and `t * ε ≤ 1 / 2` (`[AGGM25-E4]`). -/
theorem pow_one_add_le_one_add_two_mul {ε : ℝ} {t : ℕ}
    (hε : 0 ≤ ε) (hte : (t : ℝ) * ε ≤ 1 / 2) :
    (1 + ε) ^ t ≤ 1 + 2 * (t : ℝ) * ε := by
  cases t with
  | zero => simp
  | succ t =>
      have ht1 : (1 : ℝ) ≤ (t + 1 : ℕ) := by exact_mod_cast Nat.succ_pos t
      have hε_half : ε ≤ 1 / 2 := by nlinarith
      have h1_ε : 0 ≤ 1 - ε := by linarith
      have hbern : 1 - ((t + 1 : ℕ) : ℝ) * ε ≤ (1 - ε) ^ (t + 1) :=
        real_one_sub_pow_ge hε (by linarith) (t + 1)
      have hden_pos : 0 < 1 - ((t + 1 : ℕ) : ℝ) * ε := by linarith
      have hprod_le : (1 + ε) ^ (t + 1) * (1 - ((t + 1 : ℕ) : ℝ) * ε) ≤ 1 := by
        calc
          (1 + ε) ^ (t + 1) * (1 - ((t + 1 : ℕ) : ℝ) * ε)
              ≤ (1 + ε) ^ (t + 1) * (1 - ε) ^ (t + 1) :=
                mul_le_mul_of_nonneg_left hbern (by positivity)
          _ = (1 - ε ^ 2) ^ (t + 1) := by
                rw [← mul_pow]
                ring_nf
          _ ≤ 1 := pow_le_one₀ (by nlinarith) (by nlinarith [sq_nonneg ε])
      have hdiv : (1 + ε) ^ (t + 1) ≤ 1 / (1 - ((t + 1 : ℕ) : ℝ) * ε) :=
        (le_div_iff₀ hden_pos).mpr hprod_le
      have hquad : 1 ≤ (1 - ((t + 1 : ℕ) : ℝ) * ε) * (1 + 2 * ((t + 1 : ℕ) : ℝ) * ε) := by
        nlinarith [mul_nonneg (show (0 : ℝ) ≤ (t + 1 : ℕ) by positivity) hε]
      have hrecip : 1 / (1 - ((t + 1 : ℕ) : ℝ) * ε) ≤ 1 + 2 * ((t + 1 : ℕ) : ℝ) * ε :=
        (div_le_iff₀ hden_pos).mpr (by linarith)
      exact hdiv.trans hrecip

/-- **Lemma 13 Unguarded Refutation (`[AGGM25-E4]`):**
Without the `t * ε ≤ 1/2` guard, `(1 + ε)^t ≤ 1 + 2 t ε` fails at `t = 4, ε = 1/2`
(`(3/2)^4 = 81/16 > 5`). -/
theorem aggm25_lemma13_unguarded_refutation :
    (1 + (1 / 2 : ℝ)) ^ 4 = 81 / 16 ∧
      (1 + 2 * (4 : ℝ) * (1 / 2 : ℝ)) < (1 + (1 / 2 : ℝ)) ^ 4 := by
  norm_num

private theorem prod_le_prod_nonneg {ι : Type*} [DecidableEq ι] (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      exact mul_le_mul (hfg a (Finset.mem_insert_self a t))
        (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
          (fun i hi => hfg i (Finset.mem_insert_of_mem hi)))
        (Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi))
        ((hf a (Finset.mem_insert_self a t)).trans (hfg a (Finset.mem_insert_self a t)))

/-- Multiplicative `(ε, k)`-independence implies `AlmostKWiseIndep` (under `k * ε ≤ 1 / 2`). -/
theorem IsMultEpsKIndep.toAlmostKWiseIndep {n k : ℕ} {D : ProbDist (Fin n → Bool)}
    {ε : ℝ} (hε : 0 ≤ ε) (hke : (k : ℝ) * ε ≤ 1 / 2)
    (hD : IsMultEpsKIndep D ε k) :
    AlmostKWiseIndep D (fun i x => x i) k ((1 + 2 * (k : ℝ)) * ε) := by
  intro I hI
  rw [expect_subsetProd_eq_prob]
  by_cases hI0 : I.card = 0
  · rw [Finset.card_eq_zero.mp hI0]
    simp only [Finset.notMem_empty, IsEmpty.forall_iff, implies_true, Finset.prod_empty,
      sub_eq_zero]
    have hp1 : probEvent D (fun _ => True) = 1 := by
      unfold probEvent
      simp [D.sum_one]
    rw [hp1, sub_self, abs_zero]
    positivity
  · have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hI0 |>.trans_le hI
    have hε_half : ε ≤ 1 / 2 := by nlinarith
    have hI_bound := hD I hI (fun _ => true)
    have h1 : |probEvent D (fun x => ∀ i ∈ I, x i = true) - (1 / 2 : ℝ) ^ I.card| ≤ ε := by
      have hpow1 : (1 / 2 : ℝ) ^ I.card ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      rw [abs_le]
      constructor
      · nlinarith [hI_bound.1]
      · nlinarith [hI_bound.2]
    have hm : ∀ i ∈ I, (1 - ε) * (1 / 2 : ℝ) ≤ expect D (fun x => boolInd (x i)) ∧
        expect D (fun x => boolInd (x i)) ≤ (1 + ε) * (1 / 2 : ℝ) := by
      intro i hi
      have h1k : 1 ≤ k := (Nat.succ_le_of_lt (Finset.card_pos.mpr ⟨i, hi⟩)).trans hI
      have hi_b := hD {i} (by simpa using h1k) (fun _ => true)
      simp only [Finset.card_singleton, pow_one, Finset.mem_singleton, forall_eq] at hi_b
      rwa [expect_boolInd]
    have hnn_m : ∀ i ∈ I, 0 ≤ expect D (fun x => boolInd (x i)) := fun i _ => by
      rw [expect_boolInd]; exact probEvent_nonneg _ _
    let f_lo : Fin n → ℝ := fun _ => (1 - ε) * (1 / 2 : ℝ)
    let f_hi : Fin n → ℝ := fun _ => (1 + ε) * (1 / 2 : ℝ)
    let g_exp : Fin n → ℝ := fun i => expect D (fun x => boolInd (x i))
    have hf_lo_nn : 0 ≤ (1 - ε) * (1 / 2 : ℝ) := by nlinarith
    have hlo_p : (1 - ε) ^ I.card * (1 / 2 : ℝ) ^ I.card ≤
        ∏ i ∈ I, expect D (fun x => boolInd (x i)) := by
      have hmul_lo : ∏ i ∈ I, f_lo i ≤ ∏ i ∈ I, g_exp i :=
        prod_le_prod_nonneg I f_lo g_exp (fun _ _ => hf_lo_nn) (fun i hi => (hm i hi).1)
      simpa [f_lo, g_exp, Finset.prod_const, mul_pow] using hmul_lo
    have hhi_p : ∏ i ∈ I, expect D (fun x => boolInd (x i)) ≤
        (1 + ε) ^ I.card * (1 / 2 : ℝ) ^ I.card := by
      have hmul_hi : ∏ i ∈ I, g_exp i ≤ ∏ i ∈ I, f_hi i :=
        prod_le_prod_nonneg I g_exp f_hi hnn_m (fun i hi => (hm i hi).2)
      simpa [f_hi, g_exp, Finset.prod_const, mul_pow] using hmul_hi
    have hIe : (I.card : ℝ) * ε ≤ 1 / 2 :=
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hI) hε).trans hke
    have hbern : 1 - 2 * (k : ℝ) * ε ≤ (1 - ε) ^ I.card := by
      have hle_I : 1 - (I.card : ℝ) * ε ≤ (1 - ε) ^ I.card :=
        real_one_sub_pow_ge hε (by linarith) I.card
      have hIk : (I.card : ℝ) * ε ≤ (k : ℝ) * ε :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hI) hε
      linarith [mul_nonneg (show (0 : ℝ) ≤ (k : ℝ) by positivity) hε]
    have hup : (1 + ε) ^ I.card ≤ 1 + 2 * (k : ℝ) * ε := by
      have h1 := pow_one_add_le_one_add_two_mul hε hIe
      have hIk : (I.card : ℝ) * ε ≤ (k : ℝ) * ε :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hI) hε
      linarith
    have h2 : |∏ i ∈ I, expect D (fun x => boolInd (x i)) - (1 / 2 : ℝ) ^ I.card| ≤
        2 * (k : ℝ) * ε := by
      have hpow0 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ I.card := by positivity
      have hpow1 : (1 / 2 : ℝ) ^ I.card ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      have hke0 : 0 ≤ 2 * (k : ℝ) * ε := by positivity
      rw [abs_le]
      constructor
      · nlinarith [hlo_p, hbern]
      · nlinarith [hhi_p, hup]
    calc
      |probEvent D (fun x => ∀ i ∈ I, x i = true) - ∏ i ∈ I, expect D (fun x => boolInd (x i))|
          = |(probEvent D (fun x => ∀ i ∈ I, x i = true) - (1 / 2 : ℝ) ^ I.card) -
              (∏ i ∈ I, expect D (fun x => boolInd (x i)) - (1 / 2 : ℝ) ^ I.card)| := by ring_nf
      _ ≤ |probEvent D (fun x => ∀ i ∈ I, x i = true) - (1 / 2 : ℝ) ^ I.card| +
            |∏ i ∈ I, expect D (fun x => boolInd (x i)) - (1 / 2 : ℝ) ^ I.card| := abs_sub _ _
      _ ≤ ε + 2 * (k : ℝ) * ε := add_le_add h1 h2
      _ = (1 + 2 * (k : ℝ)) * ε := by ring

/-- Explicit equivalence `(Fin t → Fin n → Bool) ≃ (Fin (t * n) → Bool)`. -/
def flattenFunEquiv (t n : ℕ) : (Fin t → Fin n → Bool) ≃ (Fin (t * n) → Bool) :=
  let pairEquiv : Fin t × Fin n ≃ Fin (t * n) := finProdFinEquiv
  { toFun := fun xs k => xs (pairEquiv.symm k).1 (pairEquiv.symm k).2
    invFun := fun x i j => x (pairEquiv (i, j))
    left_inv := fun xs => by
      funext i j
      simp only [pairEquiv.symm_apply_apply]
    right_inv := fun x => by
      funext k
      exact congrArg x (pairEquiv.apply_symm_apply k) }

/-- `t`-fold independent product distribution pushed forward to `Fin (t * n) → Bool`. -/
noncomputable def prodBoolDist (t n : ℕ) (D : ProbDist (Fin n → Bool)) :
    ProbDist (Fin (t * n) → Bool) :=
  mapProbDist (flattenFunEquiv t n) (prodSeqProbDist (Fin n → Bool) t (fun _ => D))

/-- **Repaired Lemma 13 (`aggm25_lemma13_prod`, `[AGGM25-E4]`):**
If `D` is `(ε, k)`-independent with `0 ≤ ε` and `t * ε ≤ 1 / 2`, then `prodBoolDist t n D` is
`(2 * t * ε, k)`-independent. -/
theorem aggm25_lemma13_prod {t n k : ℕ} {D : ProbDist (Fin n → Bool)} {ε : ℝ}
    (hε : 0 ≤ ε) (hte : (t : ℝ) * ε ≤ 1 / 2) (hD : IsMultEpsKIndep D ε k) :
    IsMultEpsKIndep (prodBoolDist t n D) (2 * (t : ℝ) * ε) k := by
  cases t with
  | zero =>
      intro I hI α
      have hI0 : I = ∅ := by
        ext u
        exact Fin.elim0 (cast (by simp) u)
      subst hI0
      have hp1 : probEvent (prodBoolDist 0 n D) (fun x => ∀ u ∈ (∅ : Finset (Fin (0 * n))), x u = α u) = 1 := by
        unfold probEvent
        simp [(prodBoolDist 0 n D).sum_one]
      rw [hp1]
      simp
  | succ t =>
      intro I hI α
      let t1 := t + 1
      change (1 - 2 * ((t + 1 : ℕ) : ℝ) * ε) * ((1 / 2 : ℝ) ^ I.card) ≤
          probEvent (prodBoolDist (t + 1) n D) (fun x => ∀ u ∈ I, x u = α u) ∧
        probEvent (prodBoolDist (t + 1) n D) (fun x => ∀ u ∈ I, x u = α u) ≤
          (1 + 2 * ((t + 1 : ℕ) : ℝ) * ε) * ((1 / 2 : ℝ) ^ I.card)
      let pairEquiv : Fin (t + 1) × Fin n ≃ Fin ((t + 1) * n) := finProdFinEquiv
      let I_b : Fin (t + 1) → Finset (Fin n) := fun b =>
        Finset.univ.filter fun j : Fin n => pairEquiv (b, j) ∈ I
      let α_b : Fin (t + 1) → Fin n → Bool := fun b j => α (pairEquiv (b, j))
      have hcard_sum : ∑ b : Fin (t + 1), (I_b b).card = I.card := by
        let eI : { u : Fin ((t + 1) * n) // u ∈ I } ≃
            Σ b : Fin (t + 1), { j : Fin n // j ∈ I_b b } :=
          { toFun := fun ⟨u, hu⟩ =>
              ⟨(pairEquiv.symm u).1, ⟨(pairEquiv.symm u).2, by
                refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
                rwa [pairEquiv.apply_symm_apply u]⟩⟩
            invFun := fun ⟨b, ⟨j, hj⟩⟩ =>
              ⟨pairEquiv (b, j), (Finset.mem_filter.mp hj).2⟩
            left_inv := fun ⟨u, hu⟩ => by
              ext
              exact congrArg Fin.val (pairEquiv.apply_symm_apply u)
            right_inv := fun ⟨b, ⟨j, hj⟩⟩ => by
              ext
              · exact congrArg Fin.val (congrArg Prod.fst (pairEquiv.symm_apply_apply (b, j)))
              · exact congrArg Fin.val (congrArg Prod.snd (pairEquiv.symm_apply_apply (b, j))) }
        have hcard := Fintype.card_congr eI
        simpa [Fintype.card_sigma, Fintype.card_coe] using hcard.symm
      have hcard_le : ∀ b : Fin (t + 1), (I_b b).card ≤ k := fun b => by
        have h1 : (I_b b).card ≤ ∑ b' : Fin (t + 1), (I_b b').card :=
          Finset.single_le_sum (f := fun b' : Fin (t + 1) => (I_b b').card)
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ b)
        omega
      have hev :
          probEvent (prodBoolDist (t + 1) n D) (fun x => ∀ u ∈ I, x u = α u) =
            ∏ b : Fin (t + 1), probEvent D (fun x => ∀ j ∈ I_b b, x j = α_b b j) := by
        unfold prodBoolDist
        rw [probEvent_mapProbDist]
        have hiff : ∀ xs : Fin (t + 1) → Fin n → Bool,
            (∀ u ∈ I, flattenFunEquiv (t + 1) n xs u = α u) ↔
              (∀ b : Fin (t + 1), ∀ j ∈ I_b b, xs b j = α_b b j) := by
          intro xs
          constructor
          · intro h b j hj
            have hu : pairEquiv (b, j) ∈ I := (Finset.mem_filter.mp hj).2
            have hev_u := h (pairEquiv (b, j)) hu
            have hfl : flattenFunEquiv (t + 1) n xs (pairEquiv (b, j)) = xs b j := by
              change xs (finProdFinEquiv.symm (pairEquiv (b, j))).1
                (finProdFinEquiv.symm (pairEquiv (b, j))).2 = xs b j
              rw [pairEquiv.symm_apply_apply (b, j)]
            rwa [hfl] at hev_u
          · intro h u hu
            have hj : (pairEquiv.symm u).2 ∈ I_b (pairEquiv.symm u).1 := by
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
              rwa [pairEquiv.apply_symm_apply u]
            have h1 := h (pairEquiv.symm u).1 (pairEquiv.symm u).2 hj
            have hα : α_b (pairEquiv.symm u).1 (pairEquiv.symm u).2 = α u := by
              change α (pairEquiv (pairEquiv.symm u)) = α u
              rw [pairEquiv.apply_symm_apply u]
            rwa [hα] at h1
        have hcong :
            probEvent (prodSeqProbDist (Fin n → Bool) (t + 1) (fun _ => D))
                (fun xs => ∀ u ∈ I, flattenFunEquiv (t + 1) n xs u = α u) =
              probEvent (prodSeqProbDist (Fin n → Bool) (t + 1) (fun _ => D))
                (fun xs => ∀ b : Fin (t + 1), ∀ j ∈ I_b b, xs b j = α_b b j) := by
          unfold probEvent
          refine Finset.sum_congr rfl fun xs _ => ?_
          simp [hiff xs]
        rw [hcong]
        exact probEvent_prodSeq_forall (t + 1) (fun _ => D)
          (fun b x => ∀ j ∈ I_b b, x j = α_b b j)
      rw [hev]
      have hblock : ∀ b : Fin (t + 1),
          (1 - ε) * ((1 / 2 : ℝ) ^ (I_b b).card) ≤
            probEvent D (fun x => ∀ j ∈ I_b b, x j = α_b b j) ∧
          probEvent D (fun x => ∀ j ∈ I_b b, x j = α_b b j) ≤
            (1 + ε) * ((1 / 2 : ℝ) ^ (I_b b).card) :=
        fun b => hD (I_b b) (hcard_le b) (α_b b)
      have hpow_prod : (∏ b : Fin (t + 1), (1 / 2 : ℝ) ^ (I_b b).card) = (1 / 2 : ℝ) ^ I.card := by
        rw [Finset.prod_pow_eq_pow_sum, hcard_sum]
      have h1ε_nn : 0 ≤ 1 - ε := by
        have ht1 : (1 : ℝ) ≤ ((t + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos t
        nlinarith
      let g_b : Fin (t + 1) → ℝ := fun b =>
        probEvent D (fun x => ∀ j ∈ I_b b, x j = α_b b j)
      let f_lo : Fin (t + 1) → ℝ := fun b => (1 - ε) * (1 / 2 : ℝ) ^ (I_b b).card
      let f_hi : Fin (t + 1) → ℝ := fun b => (1 + ε) * (1 / 2 : ℝ) ^ (I_b b).card
      have hlo : (1 - 2 * ((t + 1 : ℕ) : ℝ) * ε) * ((1 / 2 : ℝ) ^ I.card) ≤
          ∏ b : Fin (t + 1), probEvent D (fun x => ∀ j ∈ I_b b, x j = α_b b j) := by
        have h1 : (1 - ε) ^ (t + 1) * (1 / 2 : ℝ) ^ I.card ≤
            ∏ b : Fin (t + 1), probEvent D (fun x => ∀ j ∈ I_b b, x j = α_b b j) := by
          rw [← hpow_prod]
          have hmul : ∏ b : Fin (t + 1), f_lo b ≤ ∏ b : Fin (t + 1), g_b b :=
            prod_le_prod_nonneg Finset.univ f_lo g_b
              (fun b _ => mul_nonneg h1ε_nn (by positivity))
              (fun b _ => (hblock b).1)
          simpa [f_lo, g_b, Finset.prod_mul_distrib, Finset.prod_const] using hmul
        have hbern : 1 - 2 * ((t + 1 : ℕ) : ℝ) * ε ≤ (1 - ε) ^ (t + 1) := by
          have hb := real_one_sub_pow_ge hε (by linarith) (t + 1)
          linarith [mul_nonneg (show (0 : ℝ) ≤ ((t + 1 : ℕ) : ℝ) by positivity) hε]
        exact (mul_le_mul_of_nonneg_right hbern (by positivity)).trans h1
      have hhi : ∏ b : Fin (t + 1), probEvent D (fun x => ∀ j ∈ I_b b, x j = α_b b j) ≤
          (1 + 2 * ((t + 1 : ℕ) : ℝ) * ε) * ((1 / 2 : ℝ) ^ I.card) := by
        have h1 : ∏ b : Fin (t + 1), probEvent D (fun x => ∀ j ∈ I_b b, x j = α_b b j) ≤
            (1 + ε) ^ (t + 1) * (1 / 2 : ℝ) ^ I.card := by
          rw [← hpow_prod]
          have hmul : ∏ b : Fin (t + 1), g_b b ≤ ∏ b : Fin (t + 1), f_hi b :=
            prod_le_prod_nonneg Finset.univ g_b f_hi
              (fun b _ => probEvent_nonneg _ _) (fun b _ => (hblock b).2)
          simpa [f_hi, g_b, Finset.prod_mul_distrib, Finset.prod_const] using hmul
        have hup := pow_one_add_le_one_add_two_mul hε hte
        exact h1.trans (mul_le_mul_of_nonneg_right hup (by positivity))
      exact ⟨hlo, hhi⟩

/-- Equivalence appending `m` padding bits to a length-`n` Boolean vector. -/
def padBitsEquiv (n m : ℕ) : (Fin n → Bool) × (Fin m → Bool) ≃ (Fin (n + m) → Bool) where
  toFun xy i := if h : i.val < n then xy.1 ⟨i.val, h⟩ else xy.2 ⟨i.val - n, by omega⟩
  invFun z := (fun i => z ⟨i.val, by omega⟩, fun j => z ⟨n + j.val, by omega⟩)
  left_inv := fun ⟨x, y⟩ => by
    ext i
    · simp [i.isLt]
    · simp [show ¬(n + i.val < n) by omega]
  right_inv := fun z => by
    funext i
    by_cases h : i.val < n
    · simp [h]
    · simp [h, show n + (i.val - n) = i.val by omega]

/-- Pad a distribution `D : ProbDist (Fin n → Bool)` with `m` independent uniform dummy bits. -/
noncomputable def padUniformDist (n m : ℕ) (D : ProbDist (Fin n → Bool)) :
    ProbDist (Fin (n + m) → Bool) :=
  mapProbDist (padBitsEquiv n m) (prodJoint D (unifProbDist (Fin m → Bool)))

/-- Padding a `(ε, k)`-independent distribution with `m` independent uniform dummy bits preserves
`IsMultEpsKIndep D ε k`. -/
theorem padUniformDist_isMultEpsKIndep {n m k : ℕ} {D : ProbDist (Fin n → Bool)} {ε : ℝ}
    (hD : IsMultEpsKIndep D ε k) :
    IsMultEpsKIndep (padUniformDist n m D) ε k := by
  intro I hI α
  let I₁ : Finset (Fin n) := Finset.univ.filter fun i : Fin n => ⟨i.val, by omega⟩ ∈ I
  let I₂ : Finset (Fin m) := Finset.univ.filter fun j : Fin m => ⟨n + j.val, by omega⟩ ∈ I
  have hcard : I₁.card + I₂.card = I.card := by
    let eI : { u : Fin (n + m) // u ∈ I } ≃
        ({ i : Fin n // i ∈ I₁ } ⊕ { j : Fin m // j ∈ I₂ }) :=
      { toFun := fun ⟨u, hu⟩ =>
          if h : u.val < n then
            Sum.inl ⟨⟨u.val, h⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              simpa using hu⟩⟩
          else
            have hu_lt : u.val < n + m := u.isLt
            Sum.inr ⟨⟨u.val - n, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              have hu' : (⟨n + (u.val - n), by omega⟩ : Fin (n + m)) = u :=
                Fin.ext (Nat.add_sub_of_le (Nat.le_of_not_lt h))
              simpa [hu'] using hu⟩⟩
        invFun := fun s => match s with
          | Sum.inl ⟨i, hi⟩ => ⟨⟨i.val, by omega⟩, (Finset.mem_filter.mp hi).2⟩
          | Sum.inr ⟨j, hj⟩ => ⟨⟨n + j.val, by omega⟩, (Finset.mem_filter.mp hj).2⟩
        left_inv := fun ⟨u, hu⟩ => by
          have hu_lt : u.val < n + m := u.isLt
          by_cases h : u.val < n
          · simp [h]
          · simp [h]
            exact Fin.ext (Nat.add_sub_of_le (Nat.le_of_not_lt h))
        right_inv := fun s => by
          cases s with
          | inl i => simp [i.1.isLt]
          | inr j => simp [show ¬(n + j.1.val < n) by omega] }
    have hcc := Fintype.card_congr eI
    simpa [Fintype.card_sum, Fintype.card_coe] using hcc.symm
  have hI₁_le : I₁.card ≤ k := by omega
  have hev :
      probEvent (padUniformDist n m D) (fun z => ∀ u ∈ I, z u = α u) =
        probEvent D (fun x => ∀ i ∈ I₁, x i = α ⟨i.val, by omega⟩) *
          probEvent (unifProbDist (Fin m → Bool))
            (fun y => ∀ j ∈ I₂, y j = α ⟨n + j.val, by omega⟩) := by
    unfold padUniformDist
    rw [probEvent_mapProbDist]
    have hiff : ∀ xy : (Fin n → Bool) × (Fin m → Bool),
        (∀ u ∈ I, padBitsEquiv n m xy u = α u) ↔
          ((∀ i ∈ I₁, xy.1 i = α ⟨i.val, by omega⟩) ∧
            (∀ j ∈ I₂, xy.2 j = α ⟨n + j.val, by omega⟩)) := by
      intro ⟨x, y⟩
      constructor
      · intro h
        constructor
        · intro i hi
          have hu := h ⟨i.val, by omega⟩ (Finset.mem_filter.mp hi).2
          simpa [padBitsEquiv, i.isLt] using hu
        · intro j hj
          have hu := h ⟨n + j.val, by omega⟩ (Finset.mem_filter.mp hj).2
          simpa [padBitsEquiv, show ¬(n + j.val < n) by omega] using hu
      · rintro ⟨hx, hy⟩ u hu
        have hu_lt : u.val < n + m := u.isLt
        by_cases h : u.val < n
        · have hi : (⟨u.val, h⟩ : Fin n) ∈ I₁ :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hu⟩
          simpa [padBitsEquiv, h] using hx ⟨u.val, h⟩ hi
        · have heq : (⟨n + (u.val - n), by omega⟩ : Fin (n + m)) = u :=
            Fin.ext (Nat.add_sub_of_le (Nat.le_of_not_lt h))
          have hj : (⟨u.val - n, by omega⟩ : Fin m) ∈ I₂ :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [heq] using hu⟩
          simpa [padBitsEquiv, h, heq] using hy ⟨u.val - n, by omega⟩ hj
    unfold probEvent prodJoint
    dsimp only
    calc
      ∑ xy : (Fin n → Bool) × (Fin m → Bool),
          (if ∀ u ∈ I, padBitsEquiv n m xy u = α u then D.p xy.1 * (unifProbDist (Fin m → Bool)).p xy.2 else 0)
          = ∑ x : Fin n → Bool, ∑ y : Fin m → Bool,
              (if (∀ i ∈ I₁, x i = α ⟨i.val, by omega⟩) ∧
                  (∀ j ∈ I₂, y j = α ⟨n + j.val, by omega⟩)
                then D.p x * (unifProbDist (Fin m → Bool)).p y else 0) := by
            rw [Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
            simp [hiff (x, y)]
      _ = (∑ x : Fin n → Bool, if ∀ i ∈ I₁, x i = α ⟨i.val, by omega⟩ then D.p x else 0) *
            (∑ y : Fin m → Bool,
              if ∀ j ∈ I₂, y j = α ⟨n + j.val, by omega⟩ then (unifProbDist (Fin m → Bool)).p y else 0) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun y _ => ?_
            by_cases h1 : ∀ i ∈ I₁, x i = α ⟨i.val, by omega⟩ <;>
              by_cases h2 : ∀ j ∈ I₂, y j = α ⟨n + j.val, by omega⟩
            · simp only [eq_true h1, eq_true h2, and_self, ite_true]
            · simp only [eq_true h1, eq_false h2, and_false, ite_false, mul_zero]
            · simp only [eq_false h1, eq_true h2, false_and, ite_false, zero_mul]
            · simp only [eq_false h1, eq_false h2, false_and, ite_false, zero_mul]
  have hunif_I₂ :
      probEvent (unifProbDist (Fin m → Bool))
          (fun y => ∀ j ∈ I₂, y j = α ⟨n + j.val, by omega⟩) =
        (1 / 2 : ℝ) ^ I₂.card := by
    rw [unifProbDist_fin_bool_eq_prodSeq]
    let P : Fin m → Bool → Prop := fun j b => j ∈ I₂ → b = α ⟨n + j.val, by omega⟩
    have hprod :
        probEvent (prodSeqProbDist Bool m (fun _ => unifProbDist Bool))
            (fun y => ∀ j ∈ I₂, y j = α ⟨n + j.val, by omega⟩) =
          ∏ j : Fin m, probEvent (unifProbDist Bool) (P j) := by
      change probEvent (prodSeqProbDist Bool m (fun _ => unifProbDist Bool))
          (fun y => ∀ j : Fin m, P j (y j)) = _
      exact probEvent_prodSeq_forall m (fun _ => unifProbDist Bool) P
    rw [hprod]
    have hfac : ∀ j : Fin m,
        probEvent (unifProbDist Bool) (P j) = if j ∈ I₂ then (1 / 2 : ℝ) else 1 := by
      intro j
      dsimp only [P]
      by_cases hj : j ∈ I₂
      · simp only [hj, ↓reduceIte, forall_true_left]
        unfold probEvent unifProbDist
        cases α ⟨n + j.val, by omega⟩ <;> norm_num [Fintype.sum_bool]
      · have htriv : ∀ b : Bool, (j ∈ I₂ → b = α ⟨n + j.val, by omega⟩) := fun _ h => absurd h hj
        have hsum1 : (∑ b : Bool, if (j ∈ I₂ → b = α ⟨n + j.val, by omega⟩)
            then (unifProbDist Bool).p b else 0) =
            ∑ b : Bool, (unifProbDist Bool).p b :=
          Finset.sum_congr rfl fun b _ => by simp only [eq_true (htriv b), ite_true]
        have hlhs : probEvent (unifProbDist Bool) (fun b => j ∈ I₂ → b = α ⟨n + j.val, by omega⟩) = 1 := by
          unfold probEvent
          rw [hsum1, (unifProbDist Bool).sum_one]
        have hrhs : (if j ∈ I₂ then (1 / 2 : ℝ) else 1) = 1 := by simp only [eq_false hj, ite_false]
        exact hlhs.trans hrhs.symm
    rw [Finset.prod_congr rfl (fun j _ => hfac j)]
    simp [Finset.prod_ite, Finset.filter_mem_eq_inter]
  rw [hev, hunif_I₂]
  have hD_b := hD I₁ hI₁_le (fun i => α ⟨i.val, by omega⟩)
  rw [← hcard, pow_add]
  have hpow2 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ I₂.card := by positivity
  constructor
  · calc
      (1 - ε) * ((1 / 2 : ℝ) ^ I₁.card * (1 / 2 : ℝ) ^ I₂.card)
          = (1 - ε) * (1 / 2 : ℝ) ^ I₁.card * (1 / 2 : ℝ) ^ I₂.card := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hD_b.1 hpow2
  · calc
      probEvent D (fun x => ∀ i ∈ I₁, x i = α ⟨i.val, by omega⟩) * (1 / 2 : ℝ) ^ I₂.card
          ≤ (1 + ε) * (1 / 2 : ℝ) ^ I₁.card * (1 / 2 : ℝ) ^ I₂.card :=
            mul_le_mul_of_nonneg_right hD_b.2 hpow2
      _ = (1 + ε) * ((1 / 2 : ℝ) ^ I₁.card * (1 / 2 : ℝ) ^ I₂.card) := by ring

/-- **Lemma 11 (Purely Rational Chebyshev Amplification `aggm25_lemma11_rational_chebyshev_amp`):**
If `Pr_D[g = 1] - Pr_U[g = 1] ≥ δ` (`0 < δ`), `α = (Pr_D[g = 1] + Pr_U[g = 1]) / 2`, and
`8 ≤ t * δ^2` (`1 ≤ t`), then the `t`-fold majority vote achieves distinguishing advantage
`≥ 3 / 4` (using zero `exp` bounds). -/
theorem aggm25_lemma11_rational_chebyshev_amp {Ω : Type*} [Fintype Ω]
    (D U : ProbDist Ω) (g : Ω → Bool) {δ : ℝ} (hδ : 0 < δ)
    (hadv : δ ≤ probEvent D (fun x => g x = true) - probEvent U (fun u => g u = true))
    {t : ℕ} (ht : 1 ≤ t) (ht_ge : 8 ≤ (t : ℝ) * δ ^ 2) :
    let α : ℝ := (probEvent D (fun x => g x = true) + probEvent U (fun u => g u = true)) / 2
    (3 / 4 : ℝ) ≤
      probEvent (prodSeqProbDist Ω t (fun _ => D))
          (fun xs => (t : ℝ) * α ≤ ∑ b : Fin t, boolInd (g (xs b))) -
        probEvent (prodSeqProbDist Ω t (fun _ => U))
          (fun us => (t : ℝ) * α ≤ ∑ b : Fin t, boolInd (g (us b))) := by
  have hvar_tail : ∀ (P : ProbDist Ω),
      let μ := probEvent P (fun ω => g ω = true)
      probEvent (prodSeqProbDist Ω t (fun _ => P))
          (fun xs => (t : ℝ) * (δ / 2) ≤ |∑ b : Fin t, (boolInd (g (xs b)) - μ)|) ≤
        1 / ((t : ℝ) * δ ^ 2) := by
    intro P μ
    let Q := prodSeqProbDist Ω t (fun _ => P)
    let Z : Ω → ℝ := fun ω => boolInd (g ω) - μ
    have hZ_mean : expect P Z = 0 := by
      unfold Z
      have h1 : expect P (fun ω => boolInd (g ω) - μ) =
          expect P (fun ω => boolInd (g ω)) - expect P (fun _ => μ) := by
        unfold expect
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun ω _ => by ring
      rw [h1, expect_boolInd, expect_const]
      exact sub_self μ
    have hZ_sq : expect P (fun ω => Z ω ^ 2) ≤ 1 / 4 := by
      have hbd : ∀ ω : Ω, Z ω ^ 2 = boolInd (g ω) - 2 * μ * boolInd (g ω) + μ ^ 2 := by
        intro ω
        unfold Z
        cases hg : g ω
        · simp [boolInd, hg]
        · simp [boolInd, hg]; ring
      have hexp : expect P (fun ω => Z ω ^ 2) = μ * (1 - μ) := by
        calc
          expect P (fun ω => Z ω ^ 2)
              = expect P (fun ω => (1 - 2 * μ) * boolInd (g ω) + μ ^ 2) := by
                unfold expect
                refine Finset.sum_congr rfl fun ω _ => ?_
                dsimp only
                rw [hbd ω]
                ring
          _ = (1 - 2 * μ) * expect P (fun ω => boolInd (g ω)) + expect P (fun _ => μ ^ 2) := by
                unfold expect
                dsimp only
                rw [show (∑ ω : Ω, P.p ω * ((1 - 2 * μ) * boolInd (g ω) + μ ^ 2)) =
                    ∑ ω : Ω, ((1 - 2 * μ) * (P.p ω * boolInd (g ω)) + P.p ω * μ ^ 2) by
                      refine Finset.sum_congr rfl fun ω _ => by ring]
                rw [Finset.sum_add_distrib, ← Finset.mul_sum]
          _ = (1 - 2 * μ) * μ + μ ^ 2 := by rw [expect_boolInd, expect_const]
          _ = μ * (1 - μ) := by ring
      rw [hexp]
      nlinarith [sq_nonneg (μ - 1 / 2)]
    have hcov : ∀ b₁ b₂ : Fin t,
        expect Q (fun xs => Z (xs b₁) * Z (xs b₂)) =
          if b₁ = b₂ then expect P (fun ω => Z ω ^ 2) else 0 := by
      intro b₁ b₂
      by_cases hb : b₁ = b₂
      · subst hb
        simp only [↓reduceIte]
        have heq : expect Q (fun xs => Z (xs b₁) * Z (xs b₁)) =
            expect Q (fun xs => ∏ j : Fin t, if j = b₁ then Z (xs j) ^ 2 else 1) := by
          unfold expect
          refine Finset.sum_congr rfl fun xs _ => ?_
          dsimp only
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ b₁)]
          have hr : (∏ j ∈ Finset.univ.erase b₁, if j = b₁ then Z (xs j) ^ 2 else 1) = 1 :=
            Finset.prod_eq_one fun j hj => by simp [(Finset.mem_erase.mp hj).1]
          rw [hr, mul_one]
          simp [sq]
        let f₁ : Fin t → Ω → ℝ := fun j ω => if j = b₁ then Z ω ^ 2 else 1
        rw [heq, show Q = prodSeqProbDist Ω t (fun _ => P) from rfl,
          expect_prodSeqProbDist_prod t (fun _ => P) f₁]
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ b₁)]
        have hr : (∏ j ∈ Finset.univ.erase b₁, expect P (f₁ j)) = 1 :=
          Finset.prod_eq_one fun j hj => by
            have hjb : j ≠ b₁ := (Finset.mem_erase.mp hj).1
            simp [f₁, hjb, expect_const]
        rw [hr, mul_one]
        simp [f₁]
      · simp only [hb, ↓reduceIte]
        have heq : expect Q (fun xs => Z (xs b₁) * Z (xs b₂)) =
            expect Q (fun xs => ∏ j : Fin t,
              if j = b₁ then Z (xs j) else if j = b₂ then Z (xs j) else 1) := by
          unfold expect
          refine Finset.sum_congr rfl fun xs _ => ?_
          dsimp only
          have hm1 : b₁ ∈ (Finset.univ : Finset (Fin t)) := Finset.mem_univ b₁
          have hm2 : b₂ ∈ (Finset.univ : Finset (Fin t)).erase b₁ :=
            Finset.mem_erase.mpr ⟨Ne.symm hb, Finset.mem_univ b₂⟩
          rw [← Finset.mul_prod_erase _ _ hm1, ← Finset.mul_prod_erase _ _ hm2]
          have hr : (∏ j ∈ (Finset.univ.erase b₁).erase b₂,
              if j = b₁ then Z (xs j) else if j = b₂ then Z (xs j) else 1) = 1 :=
            Finset.prod_eq_one fun j hj => by
              have hj2 : j ≠ b₂ := (Finset.mem_erase.mp hj).1
              have hj1 : j ≠ b₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
              simp [hj1, hj2]
          simp [hb, Ne.symm hb, hr, mul_assoc]
        let f₂ : Fin t → Ω → ℝ := fun j ω =>
          if j = b₁ then Z ω else if j = b₂ then Z ω else 1
        rw [heq, show Q = prodSeqProbDist Ω t (fun _ => P) from rfl,
          expect_prodSeqProbDist_prod t (fun _ => P) f₂]
        have hm1 : b₁ ∈ (Finset.univ : Finset (Fin t)) := Finset.mem_univ b₁
        rw [← Finset.mul_prod_erase _ _ hm1]
        simp [f₂, hZ_mean]
    have hvar_eq : expect Q (fun xs => (∑ b : Fin t, Z (xs b)) ^ 2) =
        (t : ℝ) * expect P (fun ω => Z ω ^ 2) := by
      have hsq_exp : ∀ xs : Fin t → Ω,
          (∑ b : Fin t, Z (xs b)) ^ 2 = ∑ b₁ : Fin t, ∑ b₂ : Fin t, Z (xs b₁) * Z (xs b₂) := by
        intro xs
        rw [sq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun b₁ _ => ?_
        rw [Finset.mul_sum]
      calc
        expect Q (fun xs => (∑ b : Fin t, Z (xs b)) ^ 2)
            = expect Q (fun xs => ∑ b₁ : Fin t, ∑ b₂ : Fin t, Z (xs b₁) * Z (xs b₂)) := by
              unfold expect
              refine Finset.sum_congr rfl fun xs _ => ?_
              dsimp only
              rw [hsq_exp xs]
        _ = ∑ b₁ : Fin t, ∑ b₂ : Fin t, expect Q (fun xs => Z (xs b₁) * Z (xs b₂)) := by
              rw [expect_sum]
              refine Finset.sum_congr rfl fun b₁ _ => expect_sum Q Finset.univ _
        _ = ∑ b₁ : Fin t, ∑ b₂ : Fin t, (if b₁ = b₂ then expect P (fun ω => Z ω ^ 2) else 0) := by
              refine Finset.sum_congr rfl fun b₁ _ => Finset.sum_congr rfl fun b₂ _ => hcov b₁ b₂
        _ = (t : ℝ) * expect P (fun ω => Z ω ^ 2) := by
              simp [Finset.sum_const, nsmul_eq_mul]
    have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht
    have ha_pos : (0 : ℝ) < ((t : ℝ) * (δ / 2)) ^ 2 := by positivity
    have hmarkov := markov_ineq Q (fun xs => (∑ b : Fin t, Z (xs b)) ^ 2)
      (fun xs => sq_nonneg _) ha_pos
    have hmono :
        probEvent Q (fun xs => (t : ℝ) * (δ / 2) ≤ |∑ b : Fin t, Z (xs b)|) ≤
          probEvent Q (fun xs => ((t : ℝ) * (δ / 2)) ^ 2 ≤ (∑ b : Fin t, Z (xs b)) ^ 2) := by
      refine probEvent_mono Q fun xs hxs => ?_
      have hnonneg : 0 ≤ (t : ℝ) * (δ / 2) := by positivity
      have hsq : ((t : ℝ) * (δ / 2)) ^ 2 ≤ |∑ b : Fin t, Z (xs b)| ^ 2 := by nlinarith
      simpa [sq_abs] using hsq
    calc
      probEvent Q (fun xs => (t : ℝ) * (δ / 2) ≤ |∑ b : Fin t, Z (xs b)|)
          ≤ expect Q (fun xs => (∑ b : Fin t, Z (xs b)) ^ 2) / ((t : ℝ) * (δ / 2)) ^ 2 :=
            hmono.trans hmarkov
      _ = ((t : ℝ) * expect P (fun ω => Z ω ^ 2)) / ((t : ℝ) * (δ / 2)) ^ 2 := by rw [hvar_eq]
      _ ≤ ((t : ℝ) * (1 / 4 : ℝ)) / ((t : ℝ) * (δ / 2)) ^ 2 := by
            gcongr
      _ = 1 / ((t : ℝ) * δ ^ 2) := by
            field_simp [ne_of_gt ht_pos, ne_of_gt hδ]
            ring
  dsimp only
  set px := probEvent D (fun x => g x = true)
  set pu := probEvent U (fun u => g u = true)
  set α := (px + pu) / 2
  have hden_pos : 0 < (t : ℝ) * δ ^ 2 := by
    have : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht
    positivity
  have h1_8 : 1 / ((t : ℝ) * δ ^ 2) ≤ 1 / 8 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) ht_ge
  have hD_fail :
      probEvent (prodSeqProbDist Ω t (fun _ => D))
          (fun xs => ¬ ((t : ℝ) * α ≤ ∑ b : Fin t, boolInd (g (xs b)))) ≤ 1 / 8 := by
    have hsub : probEvent (prodSeqProbDist Ω t (fun _ => D))
        (fun xs => ¬ ((t : ℝ) * α ≤ ∑ b : Fin t, boolInd (g (xs b)))) ≤
        probEvent (prodSeqProbDist Ω t (fun _ => D))
          (fun xs => (t : ℝ) * (δ / 2) ≤ |∑ b : Fin t, (boolInd (g (xs b)) - px)|) := by
      refine probEvent_mono _ fun xs hxs => ?_
      have hlt : ∑ b : Fin t, boolInd (g (xs b)) < (t : ℝ) * α := not_le.mp hxs
      have hsum_sub : ∑ b : Fin t, (boolInd (g (xs b)) - px) =
          (∑ b : Fin t, boolInd (g (xs b))) - (t : ℝ) * px := by
        rw [Finset.sum_sub_distrib]
        simp [Finset.sum_const, nsmul_eq_mul]
      rw [hsum_sub]
      have hdiff : (t : ℝ) * (δ / 2) ≤ (t : ℝ) * px - ∑ b : Fin t, boolInd (g (xs b)) := by
        have hpx_α : δ / 2 ≤ px - α := by
          dsimp only [α]
          linarith
        nlinarith [show (0 : ℝ) ≤ (t : ℝ) by positivity]
      exact hdiff.trans (by
        have hna := neg_le_abs ((∑ b : Fin t, boolInd (g (xs b))) - (t : ℝ) * px)
        rw [neg_sub] at hna
        exact hna)
    exact hsub.trans ((hvar_tail D).trans h1_8)
  have hU_fail :
      probEvent (prodSeqProbDist Ω t (fun _ => U))
          (fun us => (t : ℝ) * α ≤ ∑ b : Fin t, boolInd (g (us b))) ≤ 1 / 8 := by
    have hsub : probEvent (prodSeqProbDist Ω t (fun _ => U))
        (fun us => (t : ℝ) * α ≤ ∑ b : Fin t, boolInd (g (us b))) ≤
        probEvent (prodSeqProbDist Ω t (fun _ => U))
          (fun us => (t : ℝ) * (δ / 2) ≤ |∑ b : Fin t, (boolInd (g (us b)) - pu)|) := by
      refine probEvent_mono _ fun us hus => ?_
      have hsum_sub : ∑ b : Fin t, (boolInd (g (us b)) - pu) =
          (∑ b : Fin t, boolInd (g (us b))) - (t : ℝ) * pu := by
        rw [Finset.sum_sub_distrib]
        simp [Finset.sum_const, nsmul_eq_mul]
      rw [hsum_sub]
      have hdiff : (t : ℝ) * (δ / 2) ≤ (∑ b : Fin t, boolInd (g (us b))) - (t : ℝ) * pu := by
        have hα_pu : δ / 2 ≤ α - pu := by
          dsimp only [α]
          linarith
        nlinarith [show (0 : ℝ) ≤ (t : ℝ) by positivity]
      exact hdiff.trans (le_abs_self _)
    exact hsub.trans ((hvar_tail U).trans h1_8)
  have hD_succ : 1 - 1 / 8 ≤ probEvent (prodSeqProbDist Ω t (fun _ => D))
      (fun xs => (t : ℝ) * α ≤ ∑ b : Fin t, boolInd (g (xs b))) := by
    have hnot := probEvent_not (prodSeqProbDist Ω t (fun _ => D))
      (fun xs => (t : ℝ) * α ≤ ∑ b : Fin t, boolInd (g (xs b)))
    linarith
  linarith

/-- **Lemma 11 (Hoeffding Amplification via `BassilySmithShuffleSeparationCore.hoeffding_prodSeq_le`):**
For `t ≥ 1` and threshold `α = (px + pu) / 2`, Hoeffding's inequality gives distinguishing
advantage `≥ 1 - 4 * exp(-t * δ^2 / 8)` over `t` independent samples. -/
theorem aggm25_lemma11_hoeffding_amp {Ω : Type*} [Fintype Ω]
    (D U : ProbDist Ω) (g : Ω → Bool) {δ : ℝ} (hδ : 0 < δ)
    (hadv : δ ≤ probEvent D (fun x => g x = true) - probEvent U (fun u => g u = true))
    {t : ℕ} (ht : 1 ≤ t) :
    let α : ℝ := (probEvent D (fun x => g x = true) + probEvent U (fun u => g u = true)) / 2
    1 - 4 * Real.exp (-(t : ℝ) * δ ^ 2 / 8) ≤
      probEvent (prodSeqProbDist Ω t (fun _ => D))
          (fun xs => (t : ℝ) * α ≤ ∑ b : Fin t, boolInd (g (xs b))) -
        probEvent (prodSeqProbDist Ω t (fun _ => U))
          (fun us => (t : ℝ) * α ≤ ∑ b : Fin t, boolInd (g (us b))) := by
  dsimp only
  set px := probEvent D (fun x => g x = true)
  set pu := probEvent U (fun u => g u = true)
  set α := (px + pu) / 2
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht
  have hη : 0 ≤ (t : ℝ) * (δ / 2) := by positivity
  have hbd : ∀ (P : ProbDist Ω) (_i : Fin t) (ω : Ω),
      |boolInd (g ω) - expect P (fun ω' => boolInd (g ω'))| ≤ 1 := by
    intro P _ ω
    rw [expect_boolInd]
    have h0 : 0 ≤ boolInd (g ω) := boolInd_nonneg _
    have h1 : boolInd (g ω) ≤ 1 := boolInd_le_one _
    have hm0 : 0 ≤ probEvent P (fun ω' => g ω' = true) := probEvent_nonneg _ _
    have hm1 : probEvent P (fun ω' => g ω' = true) ≤ 1 := probEvent_le_one _ _
    rw [abs_le]
    constructor <;> linarith
  have hD_tail := hoeffding_prodSeq_le ht (fun _ : Fin t => D) (fun _ ω => boolInd (g ω))
    (B := 1) (η := (t : ℝ) * (δ / 2)) one_pos hη (fun i ω => hbd D i ω)
  have hU_tail := hoeffding_prodSeq_le ht (fun _ : Fin t => U) (fun _ ω => boolInd (g ω))
    (B := 1) (η := (t : ℝ) * (δ / 2)) one_pos hη (fun i ω => hbd U i ω)
  have hexp_eq : -((t : ℝ) * (δ / 2)) ^ 2 / (2 * (t : ℝ) * 1 ^ 2) = -(t : ℝ) * δ ^ 2 / 8 := by
    field_simp [ne_of_gt ht_pos]
    ring
  rw [hexp_eq] at hD_tail hU_tail
  have hD_sub : probEvent (prodSeqProbDist Ω t (fun _ => D))
      (fun xs => ¬ ((t : ℝ) * α ≤ ∑ b : Fin t, boolInd (g (xs b)))) ≤
      2 * Real.exp (-(t : ℝ) * δ ^ 2 / 8) := by
    refine (probEvent_mono _ fun xs hxs => ?_).trans hD_tail
    have hlt : ∑ b : Fin t, boolInd (g (xs b)) < (t : ℝ) * α := not_le.mp hxs
    have hm : expect D (fun ω => boolInd (g ω)) = px := expect_boolInd D g
    have hsum : ∑ i : Fin t, (boolInd (g (xs i)) - expect D (fun ω => boolInd (g ω))) =
        (∑ i : Fin t, boolInd (g (xs i))) - (t : ℝ) * px := by
      rw [hm, Finset.sum_sub_distrib]
      simp [Finset.sum_const, nsmul_eq_mul]
    rw [hsum]
    have hpx_α : δ / 2 ≤ px - α := by dsimp only [α]; linarith
    have hdiff : (t : ℝ) * (δ / 2) ≤ (t : ℝ) * px - ∑ i : Fin t, boolInd (g (xs i)) := by
      nlinarith
    exact hdiff.trans (by
      have hna := neg_le_abs ((∑ i : Fin t, boolInd (g (xs i))) - (t : ℝ) * px)
      rw [neg_sub] at hna
      exact hna)
  have hU_sub : probEvent (prodSeqProbDist Ω t (fun _ => U))
      (fun us => (t : ℝ) * α ≤ ∑ b : Fin t, boolInd (g (us b))) ≤
      2 * Real.exp (-(t : ℝ) * δ ^ 2 / 8) := by
    refine (probEvent_mono _ fun us hus => ?_).trans hU_tail
    have hm : expect U (fun ω => boolInd (g ω)) = pu := expect_boolInd U g
    have hsum : ∑ i : Fin t, (boolInd (g (us i)) - expect U (fun ω => boolInd (g ω))) =
        (∑ i : Fin t, boolInd (g (us i))) - (t : ℝ) * pu := by
      rw [hm, Finset.sum_sub_distrib]
      simp [Finset.sum_const, nsmul_eq_mul]
    rw [hsum]
    have hα_pu : δ / 2 ≤ α - pu := by dsimp only [α]; linarith
    have hdiff : (t : ℝ) * (δ / 2) ≤ (∑ i : Fin t, boolInd (g (us i))) - (t : ℝ) * pu := by
      nlinarith
    exact hdiff.trans (le_abs_self _)
  have hnot := probEvent_not (prodSeqProbDist Ω t (fun _ => D))
    (fun xs => (t : ℝ) * α ≤ ∑ b : Fin t, boolInd (g (xs b)))
  linarith

end MultEpsKIndep

/-! ## Section 3: Local Couplings, Semi-Couplings, & Decision Lists (`Theorem 3`) -/

section LocalCouplingAndDL

/-- **`ε`-Semi-Coupling (`Definition 2`):**
A joint distribution `μ` on `{0, 1}^n × {0, 1}^n` is an `ε`-semi-coupling if for every
`y ∈ supp(sndMargin μ)` and every coordinate `i : Fin n`,
`Pr[x_i ≠ y_i | y = y] ≤ ε`. -/
def IsSemiCoupling {n : ℕ} (μ : JointDist (Fin n → Bool) (Fin n → Bool)) (ε : ℝ) : Prop :=
  ∀ y : Fin n → Bool, 0 < (sndMargin μ).p y → ∀ i : Fin n,
    (∑ x : Fin n → Bool, if x i ≠ y i then μ.p (x, y) else 0) / (sndMargin μ).p y ≤ ε

/-- Cleared-denominator characterization of `IsSemiCoupling` when `0 ≤ ε`. -/
theorem isSemiCoupling_iff_mul {n : ℕ} (μ : JointDist (Fin n → Bool) (Fin n → Bool))
    {ε : ℝ} (hε : 0 ≤ ε) :
    IsSemiCoupling μ ε ↔
      ∀ y : Fin n → Bool, ∀ i : Fin n,
        (∑ x : Fin n → Bool, if x i ≠ y i then μ.p (x, y) else 0) ≤ ε * (sndMargin μ).p y := by
  constructor
  · intro h y i
    by_cases hy : 0 < (sndMargin μ).p y
    · exact (div_le_iff₀ hy).mp (h y hy i)
    · have hy0 : (sndMargin μ).p y = 0 :=
        le_antisymm (not_lt.mp hy) ((sndMargin μ).nonneg y)
      rw [sndMargin_p] at hy0
      have hzero : ∀ x : Fin n → Bool, μ.p (x, y) = 0 := fun x => by
        have hx_le : μ.p (x, y) ≤ ∑ x' : Fin n → Bool, μ.p (x', y) :=
          Finset.single_le_sum (fun x' _ => μ.nonneg (x', y)) (Finset.mem_univ x)
        linarith [μ.nonneg (x, y)]
      have hsum0 : (∑ x : Fin n → Bool, if x i ≠ y i then μ.p (x, y) else 0) = 0 :=
        Finset.sum_eq_zero fun x _ => by simp [hzero x]
      rw [hsum0]
      exact mul_nonneg hε ((sndMargin μ).nonneg y)
  · intro h y hy i
    exact (div_le_iff₀ hy).mpr (h y i)

/-- **Two-Sided `ε`-Local Coupling (`Definition 2`):**
Both `(x, y)` and `(y, x)` are `ε`-semi-couplings. -/
def IsLocalCoupling {n : ℕ} (μ : JointDist (Fin n → Bool) (Fin n → Bool)) (ε : ℝ) : Prop :=
  IsSemiCoupling μ ε ∧ IsSemiCoupling (swapJoint μ) ε

/-- `IsLocalCoupling` is symmetric under `swapJoint`. -/
theorem IsLocalCoupling.symm {n : ℕ} {μ : JointDist (Fin n → Bool) (Fin n → Bool)} {ε : ℝ}
    (h : IsLocalCoupling μ ε) : IsLocalCoupling (swapJoint μ) ε := by
  have hswap : swapJoint (swapJoint μ) = μ := by
    ext ⟨x, y⟩
    rw [swapJoint_p, swapJoint_p]
  exact ⟨h.2, by rw [hswap]; exact h.1⟩

/-- Monotonicity of `IsSemiCoupling` in `ε`. -/
theorem IsSemiCoupling.mono {n : ℕ} {μ : JointDist (Fin n → Bool) (Fin n → Bool)}
    {ε₁ ε₂ : ℝ} (h : IsSemiCoupling μ ε₁) (hε : ε₁ ≤ ε₂) :
    IsSemiCoupling μ ε₂ :=
  fun y hy i => (h y hy i).trans hε

/-- Monotonicity of `IsLocalCoupling` in `ε`. -/
theorem IsLocalCoupling.mono {n : ℕ} {μ : JointDist (Fin n → Bool) (Fin n → Bool)}
    {ε₁ ε₂ : ℝ} (h : IsLocalCoupling μ ε₁) (hε : ε₁ ≤ ε₂) :
    IsLocalCoupling μ ε₂ :=
  ⟨h.1.mono hε, h.2.mono hε⟩

/-- Independent product of `t` copies of a joint distribution `(x_b, y_b) ~ μ`, flattened to
`(Fin (t * n) → Bool) × (Fin (t * n) → Bool)`. -/
noncomputable def prodJointBoolDist (t n : ℕ)
    (μ : JointDist (Fin n → Bool) (Fin n → Bool)) :
    JointDist (Fin (t * n) → Bool) (Fin (t * n) → Bool) :=
  let seq := prodSeqProbDist ((Fin n → Bool) × (Fin n → Bool)) t (fun _ => μ)
  let e : (Fin t → (Fin n → Bool) × (Fin n → Bool)) →
      (Fin (t * n) → Bool) × (Fin (t * n) → Bool) :=
    fun f => (flattenFunEquiv t n (fun b => (f b).1), flattenFunEquiv t n (fun b => (f b).2))
  mapProbDist e seq

private theorem sum_ite_eq_single {α : Type*} [Fintype α] [DecidableEq α]
    (a : α) (f : α → ℝ) : (∑ z : α, if z = a then f z else 0) = f a := by
  rw [Finset.sum_eq_single a (fun z _ hz => by simp [hz])
    (fun ha => absurd (Finset.mem_univ a) ha)]
  simp

/-- `prodJointBoolDist` has marginals equal to `prodBoolDist t n (fstMargin μ)` and
`prodBoolDist t n (sndMargin μ)`. -/
theorem margins_prodJointBoolDist (t n : ℕ)
    (μ : JointDist (Fin n → Bool) (Fin n → Bool)) :
    fstMargin (prodJointBoolDist t n μ) = prodBoolDist t n (fstMargin μ) ∧
      sndMargin (prodJointBoolDist t n μ) = prodBoolDist t n (sndMargin μ) := by
  let seq := prodSeqProbDist ((Fin n → Bool) × (Fin n → Bool)) t (fun _ => μ)
  let e : (Fin t → (Fin n → Bool) × (Fin n → Bool)) →
      (Fin (t * n) → Bool) × (Fin (t * n) → Bool) :=
    fun f => (flattenFunEquiv t n (fun b => (f b).1), flattenFunEquiv t n (fun b => (f b).2))
  let splitEquiv : (Fin t → (Fin n → Bool) × (Fin n → Bool)) ≃
      (Fin t → Fin n → Bool) × (Fin t → Fin n → Bool) :=
    { toFun := fun f => (fun b => (f b).1, fun b => (f b).2)
      invFun := fun xy b => (xy.1 b, xy.2 b)
      left_inv := fun _ => rfl
      right_inv := fun ⟨_, _⟩ => rfl }
  have hseq_fst : ∀ xs : Fin t → Fin n → Bool,
      ∑ ys : Fin t → Fin n → Bool, seq.p (splitEquiv.symm (xs, ys)) =
        (prodSeqProbDist (Fin n → Bool) t (fun _ => fstMargin μ)).p xs := by
    intro xs
    dsimp only [seq]
    simp_rw [prodSeqProbDist_p]
    have hprod : (∑ ys : Fin t → Fin n → Bool, ∏ b : Fin t, μ.p (xs b, ys b)) =
        ∏ b : Fin t, ∑ y : Fin n → Bool, μ.p (xs b, y) := by
      symm
      exact Fintype.prod_sum (fun b y => μ.p (xs b, y))
    change (∑ ys : Fin t → Fin n → Bool, ∏ b : Fin t, μ.p (xs b, ys b)) =
      ∏ b : Fin t, (fstMargin μ).p (xs b)
    rw [hprod]
    refine Finset.prod_congr rfl fun b _ => ?_
    rw [fstMargin_p]
  have hseq_snd : ∀ ys : Fin t → Fin n → Bool,
      ∑ xs : Fin t → Fin n → Bool, seq.p (splitEquiv.symm (xs, ys)) =
        (prodSeqProbDist (Fin n → Bool) t (fun _ => sndMargin μ)).p ys := by
    intro ys
    dsimp only [seq]
    simp_rw [prodSeqProbDist_p]
    have hprod : (∑ xs : Fin t → Fin n → Bool, ∏ b : Fin t, μ.p (xs b, ys b)) =
        ∏ b : Fin t, ∑ x : Fin n → Bool, μ.p (x, ys b) := by
      symm
      exact Fintype.prod_sum (fun b x => μ.p (x, ys b))
    change (∑ xs : Fin t → Fin n → Bool, ∏ b : Fin t, μ.p (xs b, ys b)) =
      ∏ b : Fin t, (sndMargin μ).p (ys b)
    rw [hprod]
    refine Finset.prod_congr rfl fun b _ => ?_
    rw [sndMargin_p]
  constructor
  · ext x
    unfold fstMargin prodJointBoolDist prodBoolDist mapProbDist
    dsimp only
    rw [Fintype.sum_prod_type]
    have hinner : ∀ a : Fin (t * n) → Bool,
        (∑ b : Fin (t * n) → Bool, if a = x then
          ∑ f : Fin t → (Fin n → Bool) × (Fin n → Bool),
            (if (flattenFunEquiv t n (fun c => (f c).1), flattenFunEquiv t n (fun c => (f c).2)) =
              (a, b) then seq.p f else 0) else 0) =
        if a = x then ∑ f : Fin t → (Fin n → Bool) × (Fin n → Bool),
          if flattenFunEquiv t n (fun c => (f c).1) = a then seq.p f else 0 else 0 := by
      intro a
      by_cases ha : a = x
      · simp only [ha, ↓reduceIte]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun f _ => ?_
        by_cases hf : flattenFunEquiv t n (fun c => (f c).1) = x
        · simp [hf]
        · simp [hf]
      · simp [ha]
    have hsum_inner :
        (∑ a : Fin (t * n) → Bool, ∑ b : Fin (t * n) → Bool,
          if a = x then
            ∑ f : Fin t → (Fin n → Bool) × (Fin n → Bool),
              (if (flattenFunEquiv t n (fun c => (f c).1), flattenFunEquiv t n (fun c => (f c).2)) =
                (a, b) then seq.p f else 0)
          else 0) =
          ∑ a : Fin (t * n) → Bool,
            if a = x then ∑ f : Fin t → (Fin n → Bool) × (Fin n → Bool),
              if flattenFunEquiv t n (fun c => (f c).1) = a then seq.p f else 0 else 0 :=
      Finset.sum_congr rfl fun a _ => hinner a
    change (∑ a : Fin (t * n) → Bool, ∑ b : Fin (t * n) → Bool,
        if a = x then
          ∑ f : Fin t → (Fin n → Bool) × (Fin n → Bool),
            (if (flattenFunEquiv t n (fun c => (f c).1), flattenFunEquiv t n (fun c => (f c).2)) =
              (a, b) then seq.p f else 0)
        else 0) = _
    rw [hsum_inner]
    rw [sum_ite_eq_single x (fun a => ∑ f : Fin t → (Fin n → Bool) × (Fin n → Bool),
      if flattenFunEquiv t n (fun c => (f c).1) = a then seq.p f else 0)]
    rw [Fintype.sum_equiv splitEquiv
      (fun f => if flattenFunEquiv t n (fun c => (f c).1) = x then seq.p f else 0)
      (fun xy => if flattenFunEquiv t n xy.1 = x then seq.p (splitEquiv.symm xy) else 0)
      (fun f => by rfl)]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun xs _ => ?_
    by_cases hx : flattenFunEquiv t n xs = x
    · simp only [hx, ↓reduceIte]
      exact hseq_fst xs
    · simp [hx]
  · ext y
    unfold sndMargin prodJointBoolDist prodBoolDist mapProbDist
    dsimp only
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    have hinner : ∀ b : Fin (t * n) → Bool,
        (∑ a : Fin (t * n) → Bool, if b = y then
          ∑ f : Fin t → (Fin n → Bool) × (Fin n → Bool),
            (if (flattenFunEquiv t n (fun c => (f c).1), flattenFunEquiv t n (fun c => (f c).2)) =
              (a, b) then seq.p f else 0) else 0) =
        if b = y then ∑ f : Fin t → (Fin n → Bool) × (Fin n → Bool),
          if flattenFunEquiv t n (fun c => (f c).2) = b then seq.p f else 0 else 0 := by
      intro b
      by_cases hb : b = y
      · simp only [hb, ↓reduceIte]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun f _ => ?_
        by_cases hf : flattenFunEquiv t n (fun c => (f c).2) = y
        · simp [hf]
        · simp [hf]
      · simp [hb]
    have hsum_inner :
        (∑ b : Fin (t * n) → Bool, ∑ a : Fin (t * n) → Bool,
          if b = y then
            ∑ f : Fin t → (Fin n → Bool) × (Fin n → Bool),
              (if (flattenFunEquiv t n (fun c => (f c).1), flattenFunEquiv t n (fun c => (f c).2)) =
                (a, b) then seq.p f else 0)
          else 0) =
          ∑ b : Fin (t * n) → Bool,
            if b = y then ∑ f : Fin t → (Fin n → Bool) × (Fin n → Bool),
              if flattenFunEquiv t n (fun c => (f c).2) = b then seq.p f else 0 else 0 :=
      Finset.sum_congr rfl fun b _ => hinner b
    change (∑ b : Fin (t * n) → Bool, ∑ a : Fin (t * n) → Bool,
        if b = y then
          ∑ f : Fin t → (Fin n → Bool) × (Fin n → Bool),
            (if (flattenFunEquiv t n (fun c => (f c).1), flattenFunEquiv t n (fun c => (f c).2)) =
              (a, b) then seq.p f else 0)
        else 0) = _
    rw [hsum_inner]
    rw [sum_ite_eq_single y (fun b => ∑ f : Fin t → (Fin n → Bool) × (Fin n → Bool),
      if flattenFunEquiv t n (fun c => (f c).2) = b then seq.p f else 0)]
    rw [Fintype.sum_equiv splitEquiv
      (fun f => if flattenFunEquiv t n (fun c => (f c).2) = y then seq.p f else 0)
      (fun xy => if flattenFunEquiv t n xy.2 = y then seq.p (splitEquiv.symm xy) else 0)
      (fun f => by rfl)]
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun ys _ => ?_
    by_cases hy : flattenFunEquiv t n ys = y
    · simp only [hy, ↓reduceIte]
      exact hseq_snd ys
    · simp [hy]

/-- **Product Preservation of `IsSemiCoupling`:**
`t` independent copies of an `ε`-semi-coupling form an `ε`-semi-coupling on `t * n` bits. -/
theorem semiCoupling_prodJointBoolDist {t n : ℕ}
    {μ : JointDist (Fin n → Bool) (Fin n → Bool)} {ε : ℝ}
    (hε : 0 ≤ ε) (hμ : IsSemiCoupling μ ε) :
    IsSemiCoupling (prodJointBoolDist t n μ) ε := by
  rw [isSemiCoupling_iff_mul _ hε]
  have hmul := (isSemiCoupling_iff_mul μ hε).mp hμ
  intro y k
  let b₀ := (finProdFinEquiv.symm k).1
  let j₀ := (finProdFinEquiv.symm k).2
  let ys := (flattenFunEquiv t n).symm y
  have hy_eq : y = flattenFunEquiv t n ys := ((flattenFunEquiv t n).apply_symm_apply y).symm
  have hk_eq : k = finProdFinEquiv (b₀, j₀) := (finProdFinEquiv.apply_symm_apply k).symm
  let splitEquiv : (Fin t → (Fin n → Bool) × (Fin n → Bool)) ≃
      (Fin t → Fin n → Bool) × (Fin t → Fin n → Bool) :=
    { toFun := fun f => (fun b => (f b).1, fun b => (f b).2)
      invFun := fun xy b => (xy.1 b, xy.2 b)
      left_inv := fun _ => rfl
      right_inv := fun ⟨_, _⟩ => rfl }
  have hmass : ∀ x : Fin (t * n) → Bool,
      (prodJointBoolDist t n μ).p (x, y) =
        ∏ b : Fin t, μ.p (((flattenFunEquiv t n).symm x) b, ys b) := by
    intro x
    let xs := (flattenFunEquiv t n).symm x
    have hx_eq : x = flattenFunEquiv t n xs := ((flattenFunEquiv t n).apply_symm_apply x).symm
    unfold prodJointBoolDist mapProbDist
    dsimp only
    have huniq : ∀ f : Fin t → (Fin n → Bool) × (Fin n → Bool),
        ((flattenFunEquiv t n (fun c => (f c).1), flattenFunEquiv t n (fun c => (f c).2)) =
          (x, y)) ↔ f = splitEquiv.symm (xs, ys) := by
      intro f
      constructor
      · intro h
        have h1 := congrArg Prod.fst h
        have h2 := congrArg Prod.snd h
        have h1' := (flattenFunEquiv t n).injective (h1.trans hx_eq)
        have h2' := (flattenFunEquiv t n).injective (h2.trans hy_eq)
        funext b
        exact Prod.ext (congrFun h1' b) (congrFun h2' b)
      · intro h
        subst h
        ext <;> simp [splitEquiv, hx_eq, hy_eq]
    have hsum :
        (∑ f : Fin t → (Fin n → Bool) × (Fin n → Bool),
          if (flattenFunEquiv t n (fun c => (f c).1), flattenFunEquiv t n (fun c => (f c).2)) =
            (x, y) then (prodSeqProbDist ((Fin n → Bool) × (Fin n → Bool)) t (fun _ => μ)).p f
            else 0) =
          (prodSeqProbDist ((Fin n → Bool) × (Fin n → Bool)) t (fun _ => μ)).p
            (splitEquiv.symm (xs, ys)) := by
      have h1 : ∀ f, (if (flattenFunEquiv t n (fun c => (f c).1),
            flattenFunEquiv t n (fun c => (f c).2)) = (x, y) then
          (prodSeqProbDist ((Fin n → Bool) × (Fin n → Bool)) t (fun _ => μ)).p f else 0) =
          if f = splitEquiv.symm (xs, ys) then
            (prodSeqProbDist ((Fin n → Bool) × (Fin n → Bool)) t (fun _ => μ)).p f else 0 := by
        intro f; simp [huniq f]
      simp_rw [h1]
      simp
    rw [hsum, prodSeqProbDist_p]
    rfl
  have hsnd_eq : (sndMargin (prodJointBoolDist t n μ)).p y =
      ∏ b : Fin t, (sndMargin μ).p (ys b) := by
    rw [(margins_prodJointBoolDist t n μ).2]
    unfold prodBoolDist mapProbDist
    dsimp only
    have huniq : ∀ ys' : Fin t → Fin n → Bool,
        flattenFunEquiv t n ys' = y ↔ ys' = ys := by
      intro ys'
      constructor
      · intro h; exact (flattenFunEquiv t n).injective (h.trans hy_eq)
      · intro h; subst h; exact hy_eq.symm
    have hsum :
        (∑ ys' : Fin t → Fin n → Bool, if flattenFunEquiv t n ys' = y then
          (prodSeqProbDist (Fin n → Bool) t (fun _ => sndMargin μ)).p ys' else 0) =
          (prodSeqProbDist (Fin n → Bool) t (fun _ => sndMargin μ)).p ys := by
      have h1 : ∀ ys', (if flattenFunEquiv t n ys' = y then
          (prodSeqProbDist (Fin n → Bool) t (fun _ => sndMargin μ)).p ys' else 0) =
          if ys' = ys then
            (prodSeqProbDist (Fin n → Bool) t (fun _ => sndMargin μ)).p ys' else 0 := by
        intro ys'; simp [huniq ys']
      simp_rw [h1]; simp
    rw [hsum, prodSeqProbDist_p]
  rw [hsnd_eq]
  rw [Fintype.sum_equiv (flattenFunEquiv t n).symm
    (fun x => if x k ≠ y k then (prodJointBoolDist t n μ).p (x, y) else 0)
    (fun xs => if xs b₀ j₀ ≠ ys b₀ j₀ then ∏ b : Fin t, μ.p (xs b, ys b) else 0)
    (fun x => by
      have hxk : x k = ((flattenFunEquiv t n).symm x) b₀ j₀ := by
        change x k = x (finProdFinEquiv (b₀, j₀))
        rw [← hk_eq]
      have hyk : y k = ys b₀ j₀ := by
        change y k = y (finProdFinEquiv (b₀, j₀))
        rw [← hk_eq]
      rw [hmass x, hxk, hyk])]
  have hfactor :
      (∑ xs : Fin t → Fin n → Bool,
          if xs b₀ j₀ ≠ ys b₀ j₀ then ∏ b : Fin t, μ.p (xs b, ys b) else 0) =
        ∑ xs : Fin t → Fin n → Bool,
          ∏ b : Fin t, (if b = b₀ then (if xs b j₀ ≠ ys b j₀ then μ.p (xs b, ys b) else 0)
            else μ.p (xs b, ys b)) := by
    refine Finset.sum_congr rfl fun xs _ => ?_
    conv_rhs => rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ b₀)]
    conv_lhs =>
      arg 2
      rw [← Finset.mul_prod_erase Finset.univ (fun b => μ.p (xs b, ys b)) (Finset.mem_univ b₀)]
    have hr : (∏ b ∈ Finset.univ.erase b₀,
        (if b = b₀ then (if xs b j₀ ≠ ys b j₀ then μ.p (xs b, ys b) else 0)
          else μ.p (xs b, ys b))) = ∏ b ∈ Finset.univ.erase b₀, μ.p (xs b, ys b) :=
      Finset.prod_congr rfl fun b hb => by simp [(Finset.mem_erase.mp hb).1]
    rw [hr]
    simp only [↓reduceIte]
    split_ifs <;> ring
  rw [hfactor]
  have hprod_sum :
      (∑ xs : Fin t → Fin n → Bool,
          ∏ b : Fin t, (if b = b₀ then (if xs b j₀ ≠ ys b j₀ then μ.p (xs b, ys b) else 0)
            else μ.p (xs b, ys b))) =
        ∏ b : Fin t, ∑ x : Fin n → Bool,
          (if b = b₀ then (if x j₀ ≠ ys b j₀ then μ.p (x, ys b) else 0) else μ.p (x, ys b)) := by
    symm
    exact Fintype.prod_sum (fun b x =>
      if b = b₀ then (if x j₀ ≠ ys b j₀ then μ.p (x, ys b) else 0) else μ.p (x, ys b))
  rw [hprod_sum]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ b₀)]
  rw [← Finset.mul_prod_erase Finset.univ (fun b => (sndMargin μ).p (ys b)) (Finset.mem_univ b₀)]
  have hr : (∏ b ∈ Finset.univ.erase b₀, ∑ x : Fin n → Bool,
      (if b = b₀ then (if x j₀ ≠ ys b j₀ then μ.p (x, ys b) else 0) else μ.p (x, ys b))) =
      ∏ b ∈ Finset.univ.erase b₀, (sndMargin μ).p (ys b) :=
    Finset.prod_congr rfl fun b hb => by
      simp only [(Finset.mem_erase.mp hb).1, ↓reduceIte]
      exact (sndMargin_p μ (ys b)).symm
  rw [hr]
  simp only [↓reduceIte]
  have hrest_nn : 0 ≤ ∏ b ∈ Finset.univ.erase b₀, (sndMargin μ).p (ys b) :=
    Finset.prod_nonneg fun b _ => (sndMargin μ).nonneg (ys b)
  calc
    (∑ x : Fin n → Bool, if x j₀ ≠ ys b₀ j₀ then μ.p (x, ys b₀) else 0) *
        ∏ b ∈ Finset.univ.erase b₀, (sndMargin μ).p (ys b)
        ≤ (ε * (sndMargin μ).p (ys b₀)) *
            ∏ b ∈ Finset.univ.erase b₀, (sndMargin μ).p (ys b) :=
          mul_le_mul_of_nonneg_right (hmul (ys b₀) j₀) hrest_nn
    _ = ε * ((sndMargin μ).p (ys b₀) * ∏ b ∈ Finset.univ.erase b₀, (sndMargin μ).p (ys b)) := by
          ring

/-- Pad a joint distribution `μ` on `(Fin n → Bool) × (Fin n → Bool)` with `m` shared
identical uniform dummy coordinates. -/
noncomputable def padUniformCoupling (n m : ℕ)
    (μ : JointDist (Fin n → Bool) (Fin n → Bool)) :
    JointDist (Fin (n + m) → Bool) (Fin (n + m) → Bool) :=
  let diagU : JointDist (Fin m → Bool) (Fin m → Bool) :=
    mapProbDist (fun z => (z, z)) (unifProbDist (Fin m → Bool))
  let joint := prodJoint μ diagU
  let e : ((Fin n → Bool) × (Fin n → Bool)) × ((Fin m → Bool) × (Fin m → Bool)) →
      (Fin (n + m) → Bool) × (Fin (n + m) → Bool) :=
    fun p => (padBitsEquiv n m (p.1.1, p.2.1), padBitsEquiv n m (p.1.2, p.2.2))
  mapProbDist e joint

/-- Padding a semi-coupling with `m` shared identical uniform coordinates preserves
`IsSemiCoupling μ ε` (with the exact same `ε`) and pads both marginals via `padUniformDist`. -/
theorem padUniformCoupling_spec {n m : ℕ}
    {μ : JointDist (Fin n → Bool) (Fin n → Bool)} {ε : ℝ}
    (hε : 0 ≤ ε) (hμ : IsSemiCoupling μ ε) :
    fstMargin (padUniformCoupling n m μ) = padUniformDist n m (fstMargin μ) ∧
      sndMargin (padUniformCoupling n m μ) = padUniformDist n m (sndMargin μ) ∧
      IsSemiCoupling (padUniformCoupling n m μ) ε := by
  let diagU : JointDist (Fin m → Bool) (Fin m → Bool) :=
    mapProbDist (fun z => (z, z)) (unifProbDist (Fin m → Bool))
  have hdiag_p : ∀ u v : Fin m → Bool,
      diagU.p (u, v) = if u = v then (unifProbDist (Fin m → Bool)).p u else 0 := by
    intro u v
    unfold diagU mapProbDist
    dsimp only
    have h1 : ∀ z : Fin m → Bool,
        (if (z, z) = (u, v) then (unifProbDist (Fin m → Bool)).p z else 0) =
          if z = u then (if u = v then (unifProbDist (Fin m → Bool)).p u else 0) else 0 := by
      intro z
      by_cases hzu : z = u
      · by_cases huv : u = v <;> simp [hzu, huv]
      · by_cases huv : u = v
        · have hzv : z ≠ v := huv ▸ hzu
          simp [hzu, huv, hzv]
        · simp [hzu, huv]
    simp_rw [h1]
    simp
  have hpad_p : ∀ x y : Fin (n + m) → Bool,
      let xy₁ := (padBitsEquiv n m).symm x
      let xy₂ := (padBitsEquiv n m).symm y
      (padUniformCoupling n m μ).p (x, y) =
        if xy₁.2 = xy₂.2 then μ.p (xy₁.1, xy₂.1) * (unifProbDist (Fin m → Bool)).p xy₁.2 else 0 := by
    intro x y
    dsimp only
    let xy₁ := (padBitsEquiv n m).symm x
    let xy₂ := (padBitsEquiv n m).symm y
    have hx_eq : x = padBitsEquiv n m xy₁ := ((padBitsEquiv n m).apply_symm_apply x).symm
    have hy_eq : y = padBitsEquiv n m xy₂ := ((padBitsEquiv n m).apply_symm_apply y).symm
    unfold padUniformCoupling mapProbDist prodJoint
    dsimp only
    have huniq : ∀ p : ((Fin n → Bool) × (Fin n → Bool)) × ((Fin m → Bool) × (Fin m → Bool)),
        ((padBitsEquiv n m (p.1.1, p.2.1), padBitsEquiv n m (p.1.2, p.2.2)) = (x, y)) ↔
          p = ((xy₁.1, xy₂.1), (xy₁.2, xy₂.2)) := by
      intro p
      constructor
      · intro h
        have h1 := (padBitsEquiv n m).injective ((congrArg Prod.fst h).trans hx_eq)
        have h2 := (padBitsEquiv n m).injective ((congrArg Prod.snd h).trans hy_eq)
        ext i
        · exact congrFun (congrArg Prod.fst h1) i
        · exact congrFun (congrArg Prod.fst h2) i
        · exact congrFun (congrArg Prod.snd h1) i
        · exact congrFun (congrArg Prod.snd h2) i
      · intro h
        subst h
        ext <;> simp [hx_eq, hy_eq]
    have h1 : ∀ p : ((Fin n → Bool) × (Fin n → Bool)) × ((Fin m → Bool) × (Fin m → Bool)),
        (if (padBitsEquiv n m (p.1.1, p.2.1), padBitsEquiv n m (p.1.2, p.2.2)) = (x, y)
          then μ.p p.1 * diagU.p p.2 else 0) =
          if p = ((xy₁.1, xy₂.1), (xy₁.2, xy₂.2))
          then μ.p (xy₁.1, xy₂.1) * diagU.p (xy₁.2, xy₂.2) else 0 := by
      intro p
      by_cases hp : p = ((xy₁.1, xy₂.1), (xy₁.2, xy₂.2))
      · have hp' := (huniq p).mpr hp
        rw [ite_eq_left_of_eq_true _ _ (eq_true hp'),
          ite_eq_left_of_eq_true _ _ (eq_true hp), hp]
      · have hp' : ¬ ((padBitsEquiv n m (p.1.1, p.2.1), padBitsEquiv n m (p.1.2, p.2.2)) = (x, y)) :=
          fun h => hp ((huniq p).mp h)
        rw [ite_eq_right_of_eq_false _ _ (eq_false hp'),
          ite_eq_right_of_eq_false _ _ (eq_false hp)]
    have hsum1 :
        (∑ p : ((Fin n → Bool) × (Fin n → Bool)) × ((Fin m → Bool) × (Fin m → Bool)),
          if (padBitsEquiv n m (p.1.1, p.2.1), padBitsEquiv n m (p.1.2, p.2.2)) = (x, y)
          then μ.p p.1 * diagU.p p.2 else 0) =
          ∑ p : ((Fin n → Bool) × (Fin n → Bool)) × ((Fin m → Bool) × (Fin m → Bool)),
            if p = ((xy₁.1, xy₂.1), (xy₁.2, xy₂.2))
            then μ.p (xy₁.1, xy₂.1) * diagU.p (xy₁.2, xy₂.2) else 0 :=
      Finset.sum_congr rfl fun p _ => h1 p
    change (∑ p : ((Fin n → Bool) × (Fin n → Bool)) × ((Fin m → Bool) × (Fin m → Bool)),
        if (padBitsEquiv n m (p.1.1, p.2.1), padBitsEquiv n m (p.1.2, p.2.2)) = (x, y)
        then μ.p p.1 * diagU.p p.2 else 0) = _
    rw [hsum1, sum_ite_eq_single ((xy₁.1, xy₂.1), (xy₁.2, xy₂.2))
      (fun _ => μ.p (xy₁.1, xy₂.1) * diagU.p (xy₁.2, xy₂.2))]
    simp only [hdiag_p]
    dsimp only [xy₁, xy₂]
    split_ifs <;> ring
  have hfst : fstMargin (padUniformCoupling n m μ) = padUniformDist n m (fstMargin μ) := by
    ext x
    rw [fstMargin_p]
    let xy₁ := (padBitsEquiv n m).symm x
    have hx_eq : x = padBitsEquiv n m xy₁ := ((padBitsEquiv n m).apply_symm_apply x).symm
    have hs1 : (∑ y : Fin (n + m) → Bool, (padUniformCoupling n m μ).p (x, y)) =
        ∑ xy₂ : (Fin n → Bool) × (Fin m → Bool),
          if xy₁.2 = xy₂.2 then μ.p (xy₁.1, xy₂.1) * (unifProbDist (Fin m → Bool)).p xy₁.2 else 0 := by
      rw [Fintype.sum_equiv (padBitsEquiv n m).symm
        (fun y => (padUniformCoupling n m μ).p (x, y))
        (fun xy₂ => if xy₁.2 = xy₂.2 then μ.p (xy₁.1, xy₂.1) * (unifProbDist (Fin m → Bool)).p xy₁.2 else 0)
        (fun y => hpad_p x y)]
    rw [hs1, Fintype.sum_prod_type]
    have hcoll :
        (∑ a : Fin n → Bool, ∑ b : Fin m → Bool,
          if xy₁.2 = b then μ.p (xy₁.1, a) * (unifProbDist (Fin m → Bool)).p xy₁.2 else 0) =
          (fstMargin μ).p xy₁.1 * (unifProbDist (Fin m → Bool)).p xy₁.2 := by
      have hinner : ∀ a : Fin n → Bool,
          (∑ b : Fin m → Bool, if xy₁.2 = b then μ.p (xy₁.1, a) * (unifProbDist (Fin m → Bool)).p xy₁.2 else 0) =
            μ.p (xy₁.1, a) * (unifProbDist (Fin m → Bool)).p xy₁.2 := by
        intro a
        have : ∀ b : Fin m → Bool,
            (if xy₁.2 = b then μ.p (xy₁.1, a) * (unifProbDist (Fin m → Bool)).p xy₁.2 else 0) =
              if b = xy₁.2 then μ.p (xy₁.1, a) * (unifProbDist (Fin m → Bool)).p xy₁.2 else 0 := by
          intro b; simp [eq_comm]
        simp_rw [this]; simp
      simp_rw [hinner, ← Finset.sum_mul, fstMargin_p]
    rw [hcoll]
    unfold padUniformDist mapProbDist prodJoint
    dsimp only
    have huniq : ∀ p : (Fin n → Bool) × (Fin m → Bool),
        (if padBitsEquiv n m p = x then (fstMargin μ).p p.1 * (unifProbDist (Fin m → Bool)).p p.2 else 0) =
          if p = xy₁ then (fstMargin μ).p xy₁.1 * (unifProbDist (Fin m → Bool)).p xy₁.2 else 0 := by
      intro p
      have heq : padBitsEquiv n m p = x ↔ p = xy₁ := by
        constructor
        · intro h; exact (padBitsEquiv n m).injective (h.trans hx_eq)
        · intro h; subst h; exact hx_eq.symm
      by_cases hp : p = xy₁
      · subst hp; simp [heq]
      · simp [heq, hp]
    simp_rw [huniq]
    simp
  have hsnd : sndMargin (padUniformCoupling n m μ) = padUniformDist n m (sndMargin μ) := by
    ext y
    rw [sndMargin_p]
    let xy₂ := (padBitsEquiv n m).symm y
    have hy_eq : y = padBitsEquiv n m xy₂ := ((padBitsEquiv n m).apply_symm_apply y).symm
    have hs1 : (∑ x : Fin (n + m) → Bool, (padUniformCoupling n m μ).p (x, y)) =
        ∑ xy₁ : (Fin n → Bool) × (Fin m → Bool),
          if xy₁.2 = xy₂.2 then μ.p (xy₁.1, xy₂.1) * (unifProbDist (Fin m → Bool)).p xy₁.2 else 0 := by
      rw [Fintype.sum_equiv (padBitsEquiv n m).symm
        (fun x => (padUniformCoupling n m μ).p (x, y))
        (fun xy₁ => if xy₁.2 = xy₂.2 then μ.p (xy₁.1, xy₂.1) * (unifProbDist (Fin m → Bool)).p xy₁.2 else 0)
        (fun x => hpad_p x y)]
    rw [hs1, Fintype.sum_prod_type]
    have hcoll :
        (∑ a : Fin n → Bool, ∑ b : Fin m → Bool,
          if b = xy₂.2 then μ.p (a, xy₂.1) * (unifProbDist (Fin m → Bool)).p b else 0) =
          (sndMargin μ).p xy₂.1 * (unifProbDist (Fin m → Bool)).p xy₂.2 := by
      have hinner : ∀ a : Fin n → Bool,
          (∑ b : Fin m → Bool, if b = xy₂.2 then μ.p (a, xy₂.1) * (unifProbDist (Fin m → Bool)).p b else 0) =
            μ.p (a, xy₂.1) * (unifProbDist (Fin m → Bool)).p xy₂.2 := by
        intro a; simp
      simp_rw [hinner, ← Finset.sum_mul, sndMargin_p]
    rw [hcoll]
    unfold padUniformDist mapProbDist prodJoint
    dsimp only
    have huniq : ∀ p : (Fin n → Bool) × (Fin m → Bool),
        (if padBitsEquiv n m p = y then (sndMargin μ).p p.1 * (unifProbDist (Fin m → Bool)).p p.2 else 0) =
          if p = xy₂ then (sndMargin μ).p xy₂.1 * (unifProbDist (Fin m → Bool)).p xy₂.2 else 0 := by
      intro p
      have heq : padBitsEquiv n m p = y ↔ p = xy₂ := by
        constructor
        · intro h; exact (padBitsEquiv n m).injective (h.trans hy_eq)
        · intro h; subst h; exact hy_eq.symm
      by_cases hp : p = xy₂
      · subst hp; simp [heq]
      · simp [heq, hp]
    simp_rw [huniq]
    simp
  have hsemi : IsSemiCoupling (padUniformCoupling n m μ) ε := by
    rw [isSemiCoupling_iff_mul _ hε]
    have hmul := (isSemiCoupling_iff_mul μ hε).mp hμ
    intro y k
    let xy₂ := (padBitsEquiv n m).symm y
    have hsnd_y : (sndMargin (padUniformCoupling n m μ)).p y =
        (sndMargin μ).p xy₂.1 * (unifProbDist (Fin m → Bool)).p xy₂.2 := by
      rw [hsnd]
      have hy_eq : y = padBitsEquiv n m xy₂ := ((padBitsEquiv n m).apply_symm_apply y).symm
      unfold padUniformDist mapProbDist prodJoint
      dsimp only
      have huniq : ∀ p : (Fin n → Bool) × (Fin m → Bool),
          (if padBitsEquiv n m p = y then (sndMargin μ).p p.1 * (unifProbDist (Fin m → Bool)).p p.2 else 0) =
            if p = xy₂ then (sndMargin μ).p xy₂.1 * (unifProbDist (Fin m → Bool)).p xy₂.2 else 0 := by
        intro p
        have heq : padBitsEquiv n m p = y ↔ p = xy₂ := by
          constructor
          · intro h; exact (padBitsEquiv n m).injective (h.trans hy_eq)
          · intro h; subst h; exact hy_eq.symm
        by_cases hp : p = xy₂
        · subst hp; simp [heq]
        · simp [heq, hp]
      simp_rw [huniq]; simp
    rw [hsnd_y]
    by_cases hk : k.val < n
    · have heq_sum :
          (∑ x : Fin (n + m) → Bool, if x k ≠ y k then (padUniformCoupling n m μ).p (x, y) else 0) =
            (∑ x₁ : Fin n → Bool,
              if x₁ ⟨k.val, hk⟩ ≠ xy₂.1 ⟨k.val, hk⟩ then μ.p (x₁, xy₂.1) else 0) *
              (unifProbDist (Fin m → Bool)).p xy₂.2 := by
        rw [Fintype.sum_equiv (padBitsEquiv n m).symm
          (fun x => if x k ≠ y k then (padUniformCoupling n m μ).p (x, y) else 0)
          (fun xy₁ => if xy₁.1 ⟨k.val, hk⟩ ≠ xy₂.1 ⟨k.val, hk⟩ then
            (if xy₁.2 = xy₂.2 then μ.p (xy₁.1, xy₂.1) * (unifProbDist (Fin m → Bool)).p xy₁.2 else 0)
            else 0)
          (fun x => by
            have hxk : x k = ((padBitsEquiv n m).symm x).1 ⟨k.val, hk⟩ := by
              simp [padBitsEquiv, hk]
            have hyk : y k = xy₂.1 ⟨k.val, hk⟩ := by
              simp [xy₂, padBitsEquiv, hk]
            rw [hxk, hyk, hpad_p x y])]
        rw [Fintype.sum_prod_type]
        have hinner : ∀ x₁ : Fin n → Bool,
            (∑ x₂ : Fin m → Bool,
              if x₁ ⟨k.val, hk⟩ ≠ xy₂.1 ⟨k.val, hk⟩ then
                (if x₂ = xy₂.2 then μ.p (x₁, xy₂.1) * (unifProbDist (Fin m → Bool)).p x₂ else 0)
              else 0) =
              (if x₁ ⟨k.val, hk⟩ ≠ xy₂.1 ⟨k.val, hk⟩ then μ.p (x₁, xy₂.1) else 0) *
                (unifProbDist (Fin m → Bool)).p xy₂.2 := by
          intro x₁
          by_cases hne : x₁ ⟨k.val, hk⟩ ≠ xy₂.1 ⟨k.val, hk⟩ <;> simp [hne]
        simp_rw [hinner, ← Finset.sum_mul]
      rw [heq_sum]
      have hunif_nn : 0 ≤ (unifProbDist (Fin m → Bool)).p xy₂.2 := (unifProbDist _).nonneg _
      calc
        (∑ x₁ : Fin n → Bool, if x₁ ⟨k.val, hk⟩ ≠ xy₂.1 ⟨k.val, hk⟩ then μ.p (x₁, xy₂.1) else 0) *
            (unifProbDist (Fin m → Bool)).p xy₂.2
            ≤ (ε * (sndMargin μ).p xy₂.1) * (unifProbDist (Fin m → Bool)).p xy₂.2 :=
              mul_le_mul_of_nonneg_right (hmul xy₂.1 ⟨k.val, hk⟩) hunif_nn
        _ = ε * ((sndMargin μ).p xy₂.1 * (unifProbDist (Fin m → Bool)).p xy₂.2) := by ring
    · have heq_zero :
          (∑ x : Fin (n + m) → Bool, if x k ≠ y k then (padUniformCoupling n m μ).p (x, y) else 0) = 0 := by
        refine Finset.sum_eq_zero fun x _ => ?_
        by_cases hne : x k ≠ y k
        · rw [hpad_p x y]
          split_ifs with hsuff
          · exfalso
            have hk_lt : k.val < n + m := k.isLt
            have hxk : x k = ((padBitsEquiv n m).symm x).2 ⟨k.val - n, by omega⟩ := by
              change x k = x ⟨n + (k.val - n), by omega⟩
              congr 1; exact Fin.ext (Nat.add_sub_of_le (Nat.le_of_not_lt hk)).symm
            have hyk : y k = xy₂.2 ⟨k.val - n, by omega⟩ := by
              change y k = y ⟨n + (k.val - n), by omega⟩
              congr 1; exact Fin.ext (Nat.add_sub_of_le (Nat.le_of_not_lt hk)).symm
            apply hne
            rw [hxk, hyk, hsuff]
          · rfl
        · simp [hne]
      rw [heq_zero]
      exact mul_nonneg hε (mul_nonneg ((sndMargin μ).nonneg _) ((unifProbDist _).nonneg _))
  exact ⟨hfst, hsnd, hsemi⟩

/-- A rule inside a term-based decision list (`TermDLRule n`). -/
structure TermDLRule (n : ℕ) where
  -- Conjunction of literals triggering this rule.
  term : Term n
  -- Output bit returned when this rule is the first satisfied rule.
  out : Bool
  deriving DecidableEq, Repr

/-- **Term-Based Width-`k` Decision List (`TermDL`, `[AGGM25-E6]`):**
Ordered sequence of term rules plus an explicit fallback default bit `defaultOut` (fixing the
missing default output on inputs satisfying no rule). -/
structure TermDL (n : ℕ) where
  -- Ordered list of `(Term, out)` rules.
  rules : List (TermDLRule n)
  -- Default output returned when no rule fires.
  defaultOut : Bool
  deriving DecidableEq, Repr

/-- Recursive evaluation of a `List (TermDLRule n)` with default bit `d`. -/
def TermDL.evalRules {n : ℕ} : List (TermDLRule n) → Bool → (Fin n → Bool) → Bool
  | [], d, _ => d
  | r :: rs, d, x => if r.term.eval x then r.out else TermDL.evalRules rs d x

/-- Evaluate a `TermDL n` on input `x : Fin n → Bool`. -/
def TermDL.eval {n : ℕ} (L : TermDL n) (x : Fin n → Bool) : Bool :=
  TermDL.evalRules L.rules L.defaultOut x

/-- Width predicate for `TermDL`: every rule term has length at most `k`. -/
def TermDL.hasWidth {n : ℕ} (L : TermDL n) (k : ℕ) : Prop :=
  ∀ r ∈ L.rules, r.term.length ≤ k

/-- Compile `TermDL n` to `KS04ChebyshevAndDecisionListPTFCore.DLRule n` list. -/
def TermDL.toKS04Rules {n : ℕ} (L : TermDL n) : List (DLRule n) :=
  L.rules.map fun r => ⟨fun x => r.term.eval x, r.out⟩

/-- Exact equivalence with `KS04ChebyshevAndDecisionListPTFCore.DecisionList.eval`. -/
theorem TermDL.eval_eq_ks04 {n : ℕ} (L : TermDL n) (x : Fin n → Bool) :
    L.eval x = DecisionList.eval L.toKS04Rules L.defaultOut x := by
  unfold TermDL.eval TermDL.toKS04Rules
  induction L.rules with
  | nil => rfl
  | cons r rs ih =>
      simp only [TermDL.evalRules, List.map_cons, DecisionList.eval]
      cases r.term.eval x <;> simp [ih]

/-- First rule index matching `x` in `rs`, or `rs.length` if no rule matches. -/
def TermDL.firstMatchAux {n : ℕ} : List (TermDLRule n) → (Fin n → Bool) → ℕ
  | [], _ => 0
  | r :: rs, x => if r.term.eval x then 0 else TermDL.firstMatchAux rs x + 1

/-- Index `L(x) ∈ Fin (L.rules.length + 1)` of the first rule matching `x` (with
`L.rules.length` denoting the fallback default rule `[AGGM25-E6]`). -/
def TermDL.firstMatchIdx {n : ℕ} (L : TermDL n) (x : Fin n → Bool) : ℕ :=
  TermDL.firstMatchAux L.rules x

/-- `TermDL.firstMatchAux rs x ≤ rs.length`. -/
theorem TermDL.firstMatchAux_le {n : ℕ} (rs : List (TermDLRule n)) (x : Fin n → Bool) :
    TermDL.firstMatchAux rs x ≤ rs.length := by
  induction rs with
  | nil => simp [TermDL.firstMatchAux]
  | cons r rs ih =>
      simp only [TermDL.firstMatchAux, List.length_cons]
      split_ifs <;> omega

/-- `TermDL.firstMatchIdx L x ≤ L.rules.length`. -/
theorem TermDL.firstMatchIdx_le {n : ℕ} (L : TermDL n) (x : Fin n → Bool) :
    L.firstMatchIdx x ≤ L.rules.length :=
  TermDL.firstMatchAux_le L.rules x

/-- If `L.firstMatchAux rs x = i < rs.length`, then `(rs[i]).term.eval x = true`. -/
theorem TermDL.term_eval_at_firstMatchAux {n : ℕ} :
    ∀ (rs : List (TermDLRule n)) (x : Fin n → Bool) (h : TermDL.firstMatchAux rs x < rs.length),
      (rs[TermDL.firstMatchAux rs x]'h).term.eval x = true
  | [], _, h => by simp at h
  | r :: rs, x, h => by
      by_cases hr : r.term.eval x = true
      · simp [TermDL.firstMatchAux, hr]
      · have hrf : r.term.eval x = false := Bool.eq_false_iff.mpr hr
        have hlt : TermDL.firstMatchAux rs x < rs.length := by
          simp [TermDL.firstMatchAux, hrf] at h
          omega
        have ih := TermDL.term_eval_at_firstMatchAux rs x hlt
        simpa [TermDL.firstMatchAux, hrf] using ih

/-- If `i < rs.length` and `(rs[i]).term.eval x = true`, then `TermDL.firstMatchAux rs x ≤ i`. -/
theorem TermDL.firstMatchAux_le_of_eval {n : ℕ} :
    ∀ (rs : List (TermDLRule n)) (x : Fin n → Bool) {i : ℕ} (hi : i < rs.length),
      (rs[i]'hi).term.eval x = true → TermDL.firstMatchAux rs x ≤ i
  | [], _, _, hi, _ => by simp at hi
  | r :: rs, x, 0, _, h => by
      change Term.eval x r.term = true at h
      simp [TermDL.firstMatchAux, h]
  | r :: rs, x, i + 1, hi, h => by
      by_cases hr : r.term.eval x = true
      · simp [TermDL.firstMatchAux, hr]
      · have hrf : r.term.eval x = false := Bool.eq_false_iff.mpr hr
        have hi' : i < rs.length := by simpa using hi
        have ih := TermDL.firstMatchAux_le_of_eval rs x hi' h
        simp [TermDL.firstMatchAux, hrf]
        omega

private theorem evalRules_eq_of_firstMatchAux_eq {n : ℕ} :
    ∀ (rs : List (TermDLRule n)) (d : Bool) {x y : Fin n → Bool},
      TermDL.firstMatchAux rs x = TermDL.firstMatchAux rs y →
        TermDL.evalRules rs d x = TermDL.evalRules rs d y
  | [], _, _, _, _ => rfl
  | r :: rs, d, x, y, heq => by
      simp only [TermDL.evalRules]
      by_cases hx : r.term.eval x = true
      · have h0 : TermDL.firstMatchAux (r :: rs) x = 0 := by simp [TermDL.firstMatchAux, hx]
        rw [h0] at heq
        by_cases hy : r.term.eval y = true
        · simp [hx, hy]
        · have hyf : r.term.eval y = false := Bool.eq_false_iff.mpr hy
          simp [TermDL.firstMatchAux, hyf] at heq
      · have hxf : r.term.eval x = false := Bool.eq_false_iff.mpr hx
        by_cases hy : r.term.eval y = true
        · have h0 : TermDL.firstMatchAux (r :: rs) y = 0 := by simp [TermDL.firstMatchAux, hy]
          rw [h0] at heq
          simp [TermDL.firstMatchAux, hxf] at heq
        · have hyf : r.term.eval y = false := Bool.eq_false_iff.mpr hy
          simp only [TermDL.firstMatchAux, hxf, hyf, Bool.false_eq_true, ↓reduceIte,
            Nat.add_right_cancel_iff] at heq
          simp only [hxf, hyf, Bool.false_eq_true, ↓reduceIte]
          exact evalRules_eq_of_firstMatchAux_eq rs d heq

/-- If two inputs have the same `firstMatchIdx`, `TermDL.eval` returns the same Boolean value. -/
theorem TermDL.eval_eq_of_firstMatchIdx_eq {n : ℕ} (L : TermDL n) {x y : Fin n → Bool}
    (heq : L.firstMatchIdx x = L.firstMatchIdx y) : L.eval x = L.eval y :=
  evalRules_eq_of_firstMatchAux_eq L.rules L.defaultOut heq

/-- **One-Sided Order Bound for Semi-Couplings & Decision Lists (`Theorem 3`, `[AGGM25-E6]`):**
If `(x, y)` is an `ε`-semi-coupling (`0 ≤ ε`) and `L` is a width-`k` decision list with default
output bit, then `Pr[L(x) > L(y)] ≤ k * ε`, i.e., `1 - k * ε ≤ Pr[L(x) ≤ L(y)]`. -/
theorem aggm25_thm3_semiCoupling_order_prob {n k : ℕ}
    {μ : JointDist (Fin n → Bool) (Fin n → Bool)} {ε : ℝ}
    (hε : 0 ≤ ε) (hμ : IsSemiCoupling μ ε) (L : TermDL n) (hk : L.hasWidth k) :
    probEvent μ (fun xy => L.firstMatchIdx xy.2 < L.firstMatchIdx xy.1) ≤ (k : ℝ) * ε ∧
      1 - (k : ℝ) * ε ≤ probEvent μ (fun xy => L.firstMatchIdx xy.1 ≤ L.firstMatchIdx xy.2) := by
  have hmul := (isSemiCoupling_iff_mul μ hε).mp hμ
  have hfail :
      probEvent μ (fun xy => L.firstMatchIdx xy.2 < L.firstMatchIdx xy.1) ≤ (k : ℝ) * ε := by
    let N := L.rules.length
    have hpart :
        probEvent μ (fun xy => L.firstMatchIdx xy.2 < L.firstMatchIdx xy.1) =
          ∑ i : Fin (N + 1),
            probEvent μ (fun xy => L.firstMatchIdx xy.2 = i.val ∧ i.val < L.firstMatchIdx xy.1) := by
      unfold probEvent
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun xy _ => ?_
      by_cases hlt : L.firstMatchIdx xy.2 < L.firstMatchIdx xy.1
      · have hle : L.firstMatchIdx xy.2 ≤ N := L.firstMatchIdx_le xy.2
        have hltN : L.firstMatchIdx xy.2 < N + 1 := Nat.lt_succ_of_le hle
        have h1 : ∀ i : Fin (N + 1),
            (if L.firstMatchIdx xy.2 = i.val ∧ i.val < L.firstMatchIdx xy.1 then μ.p xy else 0) =
              if i = ⟨L.firstMatchIdx xy.2, hltN⟩ then μ.p xy else 0 := by
          intro i
          by_cases hi : i = ⟨L.firstMatchIdx xy.2, hltN⟩
          · subst hi; simp [hlt]
          · have hne : L.firstMatchIdx xy.2 ≠ i.val := fun heq => hi (Fin.ext heq.symm)
            simp [hne, hi]
        simp_rw [h1]
        simp [hlt]
      · have h0 : ∀ i : Fin (N + 1),
            (if L.firstMatchIdx xy.2 = i.val ∧ i.val < L.firstMatchIdx xy.1 then μ.p xy else 0) = 0 := by
          intro i
          by_cases heq : L.firstMatchIdx xy.2 = i.val
          · rw [← heq]
            simp [hlt]
          · simp [heq]
        simp [hlt, h0]
    have hterm : ∀ i : Fin (N + 1),
        probEvent μ (fun xy => L.firstMatchIdx xy.2 = i.val ∧ i.val < L.firstMatchIdx xy.1) ≤
          (k : ℝ) * ε * probEvent (sndMargin μ) (fun y => L.firstMatchIdx y = i.val) := by
      intro i
      by_cases hi : i.val < N
      · let r := L.rules[i.val]'hi
        have hvars_card : r.term.vars.card ≤ k :=
          (Term.card_vars_le_length r.term).trans (hk r (List.getElem_mem hi))
        have himp : ∀ x y : Fin n → Bool,
            L.firstMatchIdx y = i.val → i.val < L.firstMatchIdx x →
              ∃ j ∈ r.term.vars, x j ≠ y j := by
          intro x y hy hx
          by_contra hagree
          push Not at hagree
          have hy_eval : r.term.eval y = true := by
            have hlt : TermDL.firstMatchAux L.rules y < L.rules.length := by
              change L.firstMatchIdx y < N
              omega
            have heval := TermDL.term_eval_at_firstMatchAux L.rules y hlt
            have hidx : TermDL.firstMatchAux L.rules y = i.val := hy
            have hr_eq : L.rules[TermDL.firstMatchAux L.rules y]'hlt = r := by
              have hopt : L.rules[TermDL.firstMatchAux L.rules y]? = L.rules[i.val]? := by rw [hidx]
              rw [List.getElem?_eq_getElem hlt, List.getElem?_eq_getElem hi] at hopt
              exact Option.some.inj hopt
            rwa [hr_eq] at heval
          have hx_eval : r.term.eval x = true := by
            rw [Term.eval_eq_of_eq_on_vars r.term hagree]
            exact hy_eval
          have hle := TermDL.firstMatchAux_le_of_eval L.rules x hi hx_eval
          change L.firstMatchIdx x ≤ i.val at hle
          omega
        calc
          probEvent μ (fun xy => L.firstMatchIdx xy.2 = i.val ∧ i.val < L.firstMatchIdx xy.1)
              = ∑ y : Fin n → Bool, if L.firstMatchIdx y = i.val then
                  ∑ x : Fin n → Bool, if i.val < L.firstMatchIdx x then μ.p (x, y) else 0
                else 0 := by
                  unfold probEvent
                  rw [Fintype.sum_prod_type, Finset.sum_comm]
                  refine Finset.sum_congr rfl fun y _ => ?_
                  by_cases hy : L.firstMatchIdx y = i.val
                  · simp [hy]
                  · simp [hy]
          _ ≤ ∑ y : Fin n → Bool, if L.firstMatchIdx y = i.val then
                ∑ j ∈ r.term.vars, ∑ x : Fin n → Bool, if x j ≠ y j then μ.p (x, y) else 0
              else 0 := by
                refine Finset.sum_le_sum fun y _ => ?_
                split_ifs with hy
                · calc
                    ∑ x : Fin n → Bool, (if i.val < L.firstMatchIdx x then μ.p (x, y) else 0)
                        ≤ ∑ x : Fin n → Bool,
                            ∑ j ∈ r.term.vars, (if x j ≠ y j then μ.p (x, y) else 0) := by
                          refine Finset.sum_le_sum fun x _ => ?_
                          have hterm_nn : ∀ j : Fin n,
                              0 ≤ if x j ≠ y j then μ.p (x, y) else 0 := fun j => by
                            split_ifs
                            · exact μ.nonneg (x, y)
                            · exact le_rfl
                          by_cases hx : i.val < L.firstMatchIdx x
                          · simp only [hx, ↓reduceIte]
                            obtain ⟨j₀, hj₀, hne⟩ := himp x y hy hx
                            have hle := Finset.single_le_sum (fun j _ => hterm_nn j) hj₀
                            simpa [hne] using hle
                          · simp only [hx, ↓reduceIte]
                            exact Finset.sum_nonneg fun j _ => hterm_nn j
                    _ = ∑ j ∈ r.term.vars, ∑ x : Fin n → Bool,
                          (if x j ≠ y j then μ.p (x, y) else 0) := Finset.sum_comm
                · exact le_rfl
          _ ≤ ∑ y : Fin n → Bool, if L.firstMatchIdx y = i.val then
                (k : ℝ) * ε * (sndMargin μ).p y else 0 := by
                refine Finset.sum_le_sum fun y _ => ?_
                split_ifs with hy
                · calc
                    ∑ j ∈ r.term.vars, ∑ x : Fin n → Bool, (if x j ≠ y j then μ.p (x, y) else 0)
                        ≤ ∑ _j ∈ r.term.vars, ε * (sndMargin μ).p y :=
                          Finset.sum_le_sum fun j _ => hmul y j
                    _ = (r.term.vars.card : ℝ) * (ε * (sndMargin μ).p y) := by
                          simp [Finset.sum_const, nsmul_eq_mul]
                    _ ≤ (k : ℝ) * (ε * (sndMargin μ).p y) := by
                          gcongr
                          exact mul_nonneg hε ((sndMargin μ).nonneg y)
                    _ = (k : ℝ) * ε * (sndMargin μ).p y := by ring
                · exact le_rfl
          _ = (k : ℝ) * ε * probEvent (sndMargin μ) (fun y => L.firstMatchIdx y = i.val) := by
                unfold probEvent
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun y _ => ?_
                split_ifs <;> ring
      · have hiN : i.val = N := by omega
        have hzero : probEvent μ (fun xy => L.firstMatchIdx xy.2 = i.val ∧ i.val < L.firstMatchIdx xy.1) = 0 := by
          unfold probEvent
          refine Finset.sum_eq_zero fun xy _ => ?_
          have hle := L.firstMatchIdx_le xy.1
          change L.firstMatchIdx xy.1 ≤ N at hle
          simp [show ¬ (L.firstMatchIdx xy.2 = i.val ∧ i.val < L.firstMatchIdx xy.1) by
            rintro ⟨_, hlt⟩; omega]
        rw [hzero]
        exact mul_nonneg (mul_nonneg (Nat.cast_nonneg k) hε) (probEvent_nonneg _ _)
    have hsum_prob : (∑ i : Fin (N + 1),
        probEvent (sndMargin μ) (fun y => L.firstMatchIdx y = i.val)) = 1 := by
      unfold probEvent
      rw [Finset.sum_comm]
      calc
        ∑ y : Fin n → Bool, ∑ i : Fin (N + 1),
            (if L.firstMatchIdx y = i.val then (sndMargin μ).p y else 0)
            = ∑ y : Fin n → Bool, (sndMargin μ).p y := by
              refine Finset.sum_congr rfl fun y _ => ?_
              have hlt : L.firstMatchIdx y < N + 1 := Nat.lt_succ_of_le (L.firstMatchIdx_le y)
              have h1 : ∀ i : Fin (N + 1),
                  (if L.firstMatchIdx y = i.val then (sndMargin μ).p y else 0) =
                    if i = ⟨L.firstMatchIdx y, hlt⟩ then (sndMargin μ).p y else 0 := by
                intro i
                by_cases hi : i = ⟨L.firstMatchIdx y, hlt⟩
                · subst hi; simp
                · have hne : L.firstMatchIdx y ≠ i.val := fun heq => hi (Fin.ext heq.symm)
                  simp [hne, hi]
              simp_rw [h1]; simp
        _ = 1 := (sndMargin μ).sum_one
    calc
      probEvent μ (fun xy => L.firstMatchIdx xy.2 < L.firstMatchIdx xy.1)
          = ∑ i : Fin (N + 1),
              probEvent μ (fun xy => L.firstMatchIdx xy.2 = i.val ∧ i.val < L.firstMatchIdx xy.1) := hpart
      _ ≤ ∑ i : Fin (N + 1),
            (k : ℝ) * ε * probEvent (sndMargin μ) (fun y => L.firstMatchIdx y = i.val) :=
          Finset.sum_le_sum fun i _ => hterm i
      _ = (k : ℝ) * ε * ∑ i : Fin (N + 1),
            probEvent (sndMargin μ) (fun y => L.firstMatchIdx y = i.val) :=
          (Finset.mul_sum _ _ _).symm
      _ = (k : ℝ) * ε := by rw [hsum_prob, mul_one]
  have hnot := probEvent_not μ (fun xy => L.firstMatchIdx xy.1 ≤ L.firstMatchIdx xy.2)
  have heq_not : probEvent μ (fun xy => ¬ (L.firstMatchIdx xy.1 ≤ L.firstMatchIdx xy.2)) =
      probEvent μ (fun xy => L.firstMatchIdx xy.2 < L.firstMatchIdx xy.1) := by
    unfold probEvent
    refine Finset.sum_congr rfl fun xy _ => ?_
    simp [not_le]
  rw [heq_not] at hnot
  exact ⟨hfail, by linarith⟩

/-- **Theorem 3 (`aggm25_thm3_local_coupling_fools_decision_list`):**
Any `ε`-local coupling `(x, y)` (`0 ≤ ε`) fools every width-`k` decision list `L` with error
`Pr[L(x) ≠ L(y)] ≤ 2 * k * ε`, hence `|Pr[L(x) = 1] - Pr[L(y) = 1]| ≤ 2 * k * ε` (fixing
Aaronson's published proof gap). -/
theorem aggm25_thm3_local_coupling_fools_decision_list {n k : ℕ}
    {μ : JointDist (Fin n → Bool) (Fin n → Bool)} {ε : ℝ}
    (hε : 0 ≤ ε) (hμ : IsLocalCoupling μ ε) (L : TermDL n) (hk : L.hasWidth k) :
    probEvent μ (fun xy => L.firstMatchIdx xy.1 ≠ L.firstMatchIdx xy.2) ≤ 2 * (k : ℝ) * ε ∧
      probEvent μ (fun xy => L.eval xy.1 ≠ L.eval xy.2) ≤ 2 * (k : ℝ) * ε ∧
      |probEvent (fstMargin μ) (fun x => L.eval x = true) -
        probEvent (sndMargin μ) (fun y => L.eval y = true)| ≤ 2 * (k : ℝ) * ε := by
  have h1 := (aggm25_thm3_semiCoupling_order_prob hε hμ.1 L hk).1
  have h2 := (aggm25_thm3_semiCoupling_order_prob hε hμ.2 L hk).1
  have h2' : probEvent μ (fun xy => L.firstMatchIdx xy.1 < L.firstMatchIdx xy.2) ≤ (k : ℝ) * ε := by
    have hsw : probEvent (swapJoint μ) (fun yx => L.firstMatchIdx yx.2 < L.firstMatchIdx yx.1) =
        probEvent μ (fun xy => L.firstMatchIdx xy.1 < L.firstMatchIdx xy.2) := by
      unfold swapJoint
      rw [probEvent_mapProbDist]
      rfl
    rwa [← hsw]
  have hidx_ne :
      probEvent μ (fun xy => L.firstMatchIdx xy.1 ≠ L.firstMatchIdx xy.2) ≤ 2 * (k : ℝ) * ε := by
    have hsub : probEvent μ (fun xy => L.firstMatchIdx xy.1 ≠ L.firstMatchIdx xy.2) ≤
        probEvent μ (fun xy => L.firstMatchIdx xy.2 < L.firstMatchIdx xy.1 ∨
          L.firstMatchIdx xy.1 < L.firstMatchIdx xy.2) :=
      probEvent_mono μ fun xy hne => lt_or_gt_of_ne (Ne.symm hne)
    exact hsub.trans ((probEvent_or_le μ _ _).trans (by linarith))
  have heval_ne : probEvent μ (fun xy => L.eval xy.1 ≠ L.eval xy.2) ≤ 2 * (k : ℝ) * ε := by
    have hm := probEvent_mono μ (E₁ := fun xy => L.eval xy.1 ≠ L.eval xy.2)
      (E₂ := fun xy => L.firstMatchIdx xy.1 ≠ L.firstMatchIdx xy.2)
      (fun xy hne heq => hne (L.eval_eq_of_firstMatchIdx_eq heq))
    exact hm.trans hidx_ne
  have hdiff : |probEvent (fstMargin μ) (fun x => L.eval x = true) -
      probEvent (sndMargin μ) (fun y => L.eval y = true)| ≤ 2 * (k : ℝ) * ε := by
    rw [probEvent_fstMargin, probEvent_sndMargin]
    have hsub : probEvent μ (fun xy => L.eval xy.1 = true) -
        probEvent μ (fun xy => L.eval xy.2 = true) =
        ∑ xy : (Fin n → Bool) × (Fin n → Bool),
          ((if L.eval xy.1 = true then μ.p xy else 0) -
            (if L.eval xy.2 = true then μ.p xy else 0)) := by
      unfold probEvent
      exact (Finset.sum_sub_distrib
        (f := fun xy => if L.eval xy.1 = true then μ.p xy else 0)
        (g := fun xy => if L.eval xy.2 = true then μ.p xy else 0)).symm
    have hle : |probEvent μ (fun xy => L.eval xy.1 = true) -
        probEvent μ (fun xy => L.eval xy.2 = true)| ≤
        probEvent μ (fun xy => L.eval xy.1 ≠ L.eval xy.2) := by
      rw [hsub]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      unfold probEvent
      refine Finset.sum_le_sum fun xy _ => ?_
      cases h1 : L.eval xy.1 <;> cases h2 : L.eval xy.2 <;> simp [h1, h2, abs_of_nonneg (μ.nonneg xy)]
    exact hle.trans heval_ne
  exact ⟨hidx_ne, heval_ne, hdiff⟩

/-- Convert any `DNF n` into a `TermDL n` with `defaultOut := false`. -/
def dnfToTermDL {n : ℕ} (F : DNF n) : TermDL n where
  rules := F.map fun T => ⟨T, true⟩
  defaultOut := false

/-- `dnfToTermDL F` computes `F.eval` and preserves width `F.hasWidth k`. -/
theorem dnfToTermDL_spec {n k : ℕ} (F : DNF n) (hk : F.hasWidth k) :
    (∀ x, (dnfToTermDL F).eval x = F.eval x) ∧ (dnfToTermDL F).hasWidth k := by
  constructor
  · intro x
    unfold dnfToTermDL TermDL.eval
    induction F with
    | nil => rfl
    | cons T Ts ih =>
        simp only [List.map_cons, TermDL.evalRules, DNF.eval, List.any_cons]
        cases hT : T.eval x
        · simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_or]
          exact ih (fun T' hT' => hk T' (List.mem_cons_of_mem _ hT'))
        · simp only [↓reduceIte, Bool.true_or]
  · intro r hr
    obtain ⟨T, hT, rfl⟩ := List.mem_map.mp hr
    exact hk T hT

/-- **Theorem 3 Corollary (Local Couplings Fool DNFs):**
Any `ε`-local coupling (`0 ≤ ε`) fools every width-`k` DNF with error `≤ 2 * k * ε`. -/
theorem aggm25_thm3_local_coupling_fools_dnf {n k : ℕ}
    {μ : JointDist (Fin n → Bool) (Fin n → Bool)} {ε : ℝ}
    (hε : 0 ≤ ε) (hμ : IsLocalCoupling μ ε) (F : DNF n) (hk : F.hasWidth k) :
    probEvent μ (fun xy => F.eval xy.1 ≠ F.eval xy.2) ≤ 2 * (k : ℝ) * ε ∧
      |probEvent (fstMargin μ) (fun x => F.eval x = true) -
        probEvent (sndMargin μ) (fun y => F.eval y = true)| ≤ 2 * (k : ℝ) * ε := by
  obtain ⟨heval, hwk⟩ := dnfToTermDL_spec F hk
  have hdl := aggm25_thm3_local_coupling_fools_decision_list hε hμ (dnfToTermDL F) hwk
  have h1 : probEvent μ (fun xy => F.eval xy.1 ≠ F.eval xy.2) =
      probEvent μ (fun xy => (dnfToTermDL F).eval xy.1 ≠ (dnfToTermDL F).eval xy.2) := by
    unfold probEvent; refine Finset.sum_congr rfl fun xy _ => ?_; simp [heval]
  have h2 : probEvent (fstMargin μ) (fun x => F.eval x = true) =
      probEvent (fstMargin μ) (fun x => (dnfToTermDL F).eval x = true) := by
    unfold probEvent; refine Finset.sum_congr rfl fun x _ => ?_; simp [heval]
  have h3 : probEvent (sndMargin μ) (fun y => F.eval y = true) =
      probEvent (sndMargin μ) (fun y => (dnfToTermDL F).eval y = true) := by
    unfold probEvent; refine Finset.sum_congr rfl fun y _ => ?_; simp [heval]
  rw [h1, h2, h3]
  exact ⟨hdl.2.1, hdl.2.2⟩

/-- **Theorem 3 Corollary (Local Couplings Fool CNFs):**
Any `ε`-local coupling (`0 ≤ ε`) fools every width-`k` CNF with error `≤ 2 * k * ε`. -/
theorem aggm25_thm3_local_coupling_fools_cnf {n k : ℕ}
    {μ : JointDist (Fin n → Bool) (Fin n → Bool)} {ε : ℝ}
    (hε : 0 ≤ ε) (hμ : IsLocalCoupling μ ε) (C : CNF n) (hk : C.hasWidth k) :
    probEvent μ (fun xy => C.eval xy.1 ≠ C.eval xy.2) ≤ 2 * (k : ℝ) * ε ∧
      |probEvent (fstMargin μ) (fun x => C.eval x = true) -
        probEvent (sndMargin μ) (fun y => C.eval y = true)| ≤ 2 * (k : ℝ) * ε := by
  have hdnf_w : C.negToDNF.hasWidth k := by
    intro T hT
    obtain ⟨cl, hcl, rfl⟩ := List.mem_map.mp hT
    simpa [List.length_map] using hk cl hcl
  have hdnf := aggm25_thm3_local_coupling_fools_dnf hε hμ C.negToDNF hdnf_w
  have hev : ∀ x, C.negToDNF.eval x = !(C.eval x) := fun x => C.eval_negToDNF x
  have h1 : probEvent μ (fun xy => C.eval xy.1 ≠ C.eval xy.2) ≤ 2 * (k : ℝ) * ε := by
    have heq : probEvent μ (fun xy => C.eval xy.1 ≠ C.eval xy.2) =
        probEvent μ (fun xy => C.negToDNF.eval xy.1 ≠ C.negToDNF.eval xy.2) := by
      unfold probEvent
      refine Finset.sum_congr rfl fun xy _ => ?_
      simp [hev]
    rw [heq]
    exact hdnf.1
  have h2 : |probEvent (fstMargin μ) (fun x => C.eval x = true) -
      probEvent (sndMargin μ) (fun y => C.eval y = true)| ≤ 2 * (k : ℝ) * ε := by
    have hcompl : ∀ P : ProbDist (Fin n → Bool),
        probEvent P (fun x => C.eval x = true) =
          1 - probEvent P (fun x => C.negToDNF.eval x = true) := by
      intro P
      have hnot := probEvent_not P (fun x => C.negToDNF.eval x = true)
      have heq : probEvent P (fun x => ¬ (C.negToDNF.eval x = true)) =
          probEvent P (fun x => C.eval x = true) := by
        unfold probEvent
        refine Finset.sum_congr rfl fun x _ => ?_
        simp [hev x]
      rw [← heq, hnot]
    rw [hcompl (fstMargin μ), hcompl (sndMargin μ)]
    have hsub : (1 - probEvent (fstMargin μ) (fun x => C.negToDNF.eval x = true)) -
        (1 - probEvent (sndMargin μ) (fun y => C.negToDNF.eval y = true)) =
        -(probEvent (fstMargin μ) (fun x => C.negToDNF.eval x = true) -
          probEvent (sndMargin μ) (fun y => C.negToDNF.eval y = true)) := by ring
    rw [hsub, abs_neg]
    exact hdnf.2
  exact ⟨h1, h2⟩

end LocalCouplingAndDL

end PNP.AGGM25LocalCouplingCore
