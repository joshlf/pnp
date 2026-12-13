/-
Copyright (c) 2026 Josh Liebow-Feeser.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import PNP.JY12SmoothRectRejectionCore
import PNP.RandomizedQueryAndCommCore
import PNP.Dinur23HellingerAndMissingElementCore
import PNP.KLLRX12ZeroCommRelaxedPartCore
import PNP.Klauck10SmoothRectDualSDPTCore

/-!
# Smooth-Rectangle Strong Direct Product Theorem & Zero-Farkas LP Duality (`JY12` + `HJ14` §2)

Completes Jain and Yao (*A Strong Direct Product Theorem in Terms of the Smooth Rectangle Bound*,
`https://doi.org/10.48550/arXiv.1209.0263`) and the dual-LP smooth-rectangle interface of Harsha
and Jain (*A Strong Direct Product Theorem for the Tribes Function via the Smooth-Rectangle
Bound*, *FSTTCS 2013*, `https://doi.org/10.4230/LIPIcs.FSTTCS.2013.141`,
`https://doi.org/10.48550/arXiv.1302.0275`).

1. **Distributional Smooth Rectangle Bound (`JY12` Def 1, Lemmas 2–4, & Main Lemma 5):**
   `RelUnique`, `RelDisagree`, `HasDistRectLB`, `HasDistSmoothRectLB`,
   `jy12_lemma2_privCoin_factorization`, sharp `jy12_lemma4_zeroComm_to_srec`,
   `jy12_main_lemma5_sharp`, `jy12_main_lemma5`, and `jy12_lemma3_distCC_ge_srec`.
2. **Relative-Entropy Chain Rules, `Claims 6–8`, & General SDPT (`JY12` Thms 1–2):**
   `kl2_cond_chain`, `kl2_cond_expect_ge_mutualInfo2`, `kl2_prod_ge_add`, `kl2_iid_superadd`,
   `jy12_claim7_subnorm_embed`, `jy12_claim8_good_coord`, `jy12_claim6_inductive_coords`,
   `jy12_thm2_dist_rel_sdpt`, `jy12_thm1_rand_rel_sdpt`, and `jy12_thm1_rand_fn_sdpt`.
3. **Zero-Farkas LP Dual Smooth-Rectangle Bound & Repaired `Lemma 6` (`HJ14` §2):**
   `IsSrecDualFeasible`, `srecDualObj`, `srecDualOpt`, `srec_lp_weak_duality_general`,
   `srecDualObj_le_smoothRectBound`, `srecDualOpt_le_smoothRectBound`,
   `hj14_thm2_3_srecDualOpt_le_two_pow_randCC`, `[JY12-E5]` refutation/repair,
   `jy12Eta`, `jy12_lemma6_dual_to_dist` (valid at `δ = 0`), and `hj14_thm2_4_srecDual_sdpt`.
-/

namespace PNP.JY12SmoothRectSDPTTheorem

open scoped BigOperators
open PNP.IK10MomentMethodChernoffCore (ProbDist unifProbDist diracProbDist mapProbDist
  probEvent expect probEvent_nonneg probEvent_le_one probEvent_mono probEvent_or_le probEvent_not)
open PNP.DeterministicQueryLiftingCore (DetCommProtocol)
open PNP.LRT22EntropyAndInfoTheoryCore
open PNP.JY12SmoothRectRejectionCore
open PNP.JY12SmoothRectRejectionCore.SubnormData (iidProbDist jy12_main_lemma5_zeroComm)
open PNP.RandomizedQueryAndCommCore
open PNP.Dinur23HellingerAndMissingElementCore
open PNP.KLLRX12ZeroCommRelaxedPartCore

/-! ## Section 1: Distributional Smooth Rectangle Bound (`JY12` Def 1, Lemmas 2–4, & Main Lemma 5) -/
section DistSmoothRectAndLemmas

/-- Predicate stating that `z` is the unique valid output of relation `R` on `(x, y)`. -/
def RelUnique {X Y Z : Type} (R : X → Y → Z → Prop) (x : X) (y : Y) (z : Z) : Prop :=
  R x y z ∧ ∀ z', R x y z' → z' = z

/-- Predicate stating that relations `R` and `G` disagree on some output at `(x, y)`. -/
def RelDisagree {X Y Z : Type} (R G : X → Y → Z → Prop) (x : X) (y : Y) : Prop :=
  ∃ z, ¬ (R x y z ↔ G x y z)

/-- Distributional rectangle lower bound `rec^{μ, z}_{ε}(G) > 2^c` (`JY12` Def 1). -/
def HasDistRectLB {X Y Z : Type} [Fintype X] [Fintype Y] (G : X → Y → Z → Prop)
    (μ : ProbDist (X × Y)) (z : Z) (ε c : ℝ) : Prop :=
  ∀ W : Rect X Y, evProb μ (fun xy => rectMem W xy ∧ ¬ G xy.1 xy.2 z) < ε * evProb μ (rectMem W) →
    evProb μ (rectMem W) < (2 : ℝ) ^ (-c)

/-- Distributional smooth rectangle lower bound `srec^{μ, z}_{ε, δ}(R) > 2^c` (`JY12` Def 1). -/
def HasDistSmoothRectLB {X Y Z : Type} [Fintype X] [Fintype Y] (R : X → Y → Z → Prop)
    (μ : ProbDist (X × Y)) (z : Z) (ε δ c : ℝ) : Prop :=
  ∃ G : X → Y → Z → Prop, evProb μ (fun xy => RelDisagree R G xy.1 xy.2) ≤ δ ∧ HasDistRectLB G μ z ε c

/-- Monotonicity of `HasDistSmoothRectLB` in the exponent `c`. -/
theorem HasDistSmoothRectLB.mono_c {X Y Z : Type} [Fintype X] [Fintype Y] {R : X → Y → Z → Prop}
    {μ : ProbDist (X × Y)} {z : Z} {ε δ c₁ c₂ : ℝ} (h : HasDistSmoothRectLB R μ z ε δ c₂)
    (hle : c₁ ≤ c₂) : HasDistSmoothRectLB R μ z ε δ c₁ := by
  obtain ⟨G, hdis, hrect⟩ := h
  exact ⟨G, hdis, fun W hW => (hrect W hW).trans_le
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))⟩

/-- **`JY12` Lemma 2 (Private-Coin Transcript Rectangle Factorization):**
Wired directly to `Dinur23HellingerAndMissingElementCore.privCoinProtocol_rect`. -/
theorem jy12_lemma2_privCoin_factorization {α : Type*} (prot : PrivCoinProtocol 2 α)
    (τ : Fin prot.C → Bool) :
    ∃ (pA pB : α → ℝ), (∀ x, 0 ≤ pA x ∧ pA x ≤ 1) ∧ (∀ y, 0 ≤ pB y ∧ pB y ≤ 1) ∧
      ∀ x y, (prot.transcriptDist (fun i => if i = 0 then x else y)).p τ = pA x * pB y := by
  classical
  refine ⟨fun x => prot.partyProb 0 x τ, fun y => prot.partyProb 1 y τ,
    fun x => ⟨prot.partyProb_nonneg 0 x τ, by unfold PrivCoinProtocol.partyProb; exact probEvent_le_one _ _⟩,
    fun y => ⟨prot.partyProb_nonneg 1 y τ, by unfold PrivCoinProtocol.partyProb; exact probEvent_le_one _ _⟩,
    fun x y => ?_⟩
  rw [privCoinProtocol_rect, Fin.prod_univ_two]; simp

/-- Convert a `ProbDist ι` into a `RandomizedQueryAndCommCore.InputDist ι`. -/
def probDistToInputDist {ι : Type} [Fintype ι] (μ : ProbDist ι) : InputDist ι :=
  ⟨μ.p, μ.nonneg, μ.sum_one⟩

/-- Convert a `RandomizedQueryAndCommCore.InputDist ι` into a `ProbDist ι`. -/
def inputDistToProbDist {ι : Type} [Fintype ι] (ν : InputDist ι) : ProbDist ι :=
  ⟨ν.prob, ν.nonneg, ν.sum_one⟩

/-- Equivalence between `detCommRelDistErr` and `evProb` under `probDistToInputDist`. -/
theorem detCommRelDistErr_eq_evProb {X Y Z : Type} [Fintype X] [Fintype Y]
    (π : DetCommProtocol X Y Z) (R : X → Y → Z → Prop) (μ : ProbDist (X × Y)) :
    detCommRelDistErr π R (probDistToInputDist μ) =
      evProb μ (fun xy => ¬ R xy.1 xy.2 (π.eval xy.1 xy.2)) := by
  classical
  unfold detCommRelDistErr InputDist.expect probDistToInputDist; rw [evProb_eq_probEvent]; unfold probEvent
  exact Finset.sum_congr rfl fun xy _ => by by_cases h : R xy.1 xy.2 (π.eval xy.1 xy.2) <;> simp [h]

/-- Equivalence between `detCommDistErr` and `evProb` under `probDistToInputDist`. -/
theorem detCommDistErr_eq_evProb {X Y Z : Type} [Fintype X] [Fintype Y]
    (π : DetCommProtocol X Y Z) (f : X → Y → Z) (μ : ProbDist (X × Y)) :
    detCommDistErr π f (probDistToInputDist μ) =
      evProb μ (fun xy => π.eval xy.1 xy.2 ≠ f xy.1 xy.2) := by
  classical
  unfold detCommDistErr InputDist.expect probDistToInputDist; rw [evProb_eq_probEvent]; unfold probEvent
  exact Finset.sum_congr rfl fun xy _ => by by_cases h : π.eval xy.1 xy.2 = f xy.1 xy.2 <;> simp [h]

/-- **Sharp `JY12` Lemma 4 (Zero-Communication Protocol to Smooth-Rectangle Upper Bound):**
Any `ZeroCommProto` with agreement `≥ 2^(-c')`, marginal TV distance `≤ η`, and correctness
`≥ 1 - η` refutes `HasDistSmoothRectLB R μ z ε_tilde δ (c' + log₂(1 / η))`. -/
theorem jy12_lemma4_zeroComm_to_srec {X Y Z : Type} [Fintype X] [Fintype Y]
    (R : X → Y → Z → Prop) (μ : ProbDist (X × Y)) (z : Z) (prot : ZeroCommProto X Y Z)
    {c' η ε_tilde δ : ℝ} (hη0 : 0 < η) (hεt_nn : 0 ≤ ε_tilde)
    (hpos : 0 < evProb (prot.jointDist μ) (fun ω => prot.agree ω.1.1 ω.1.2 ω.2))
    (hprob : (2 : ℝ) ^ (-c') ≤ evProb (prot.jointDist μ) (fun ω => prot.agree ω.1.1 ω.1.2 ω.2))
    (htv : tvDist (fstMarginal (prot.condAgreeDist μ hpos)) μ ≤ η)
    (hcorr : 1 - η ≤ evProb (prot.condAgreeDist μ hpos)
      (fun ω => ∃ a, prot.alice ω.1.1 ω.2 = some a ∧ R ω.1.1 ω.1.2 a))
    (hβ : 3 * η < evProb μ (fun xy => RelUnique R xy.1 xy.2 z))
    (herr_gap : (δ + 2 * η) / (evProb μ (fun xy => RelUnique R xy.1 xy.2 z) - 3 * η) < ε_tilde) :
    ¬ HasDistSmoothRectLB R μ z ε_tilde δ (c' + Real.logb 2 (1 / η)) := by
  classical
  rintro ⟨G, hdis, hrect⟩
  set p0 := evProb (prot.jointDist μ) (fun ω => prot.agree ω.1.1 ω.1.2 ω.2)
  set β := evProb μ (fun xy => RelUnique R xy.1 xy.2 z); set condD := prot.condAgreeDist μ hpos
  let W : prot.Coin → Rect X Y := fun r =>
    (Finset.univ.filter fun x => prot.alice x r = some z,
     Finset.univ.filter fun y => prot.bob y r = some z)
  have hW_mem : ∀ r x y, rectMem (W r) (x, y) ↔ prot.agree x y r ∧ prot.alice x r = some z := by
    intro r x y; unfold W rectMem ZeroCommProto.agree
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨ha, hb⟩ => ⟨⟨ha.trans hb.symm, by simp [ha]⟩, ha⟩,
      fun ⟨⟨heq, _⟩, ha⟩ => ⟨ha, heq.symm.trans ha⟩⟩
  let α : prot.Coin → ℝ := fun r => evProb μ (rectMem (W r))
  let e : prot.Coin → ℝ := fun r => evProb μ (fun xy => rectMem (W r) xy ∧ ¬ G xy.1 xy.2 z)
  have hsum_rel : ∀ (Q : X × Y → Prop),
      (∑ r : prot.Coin, prot.coinDist.p r * evProb μ (fun xy => rectMem (W r) xy ∧ Q xy)) =
      p0 * evProb condD (fun ω => prot.alice ω.1.1 ω.2 = some z ∧ Q ω.1) := fun Q => by
    have hlhs : (∑ r : prot.Coin, prot.coinDist.p r * evProb μ (fun xy => rectMem (W r) xy ∧ Q xy)) =
        evProb (prot.jointDist μ)
          (fun ω => (prot.agree ω.1.1 ω.1.2 ω.2 ∧ prot.alice ω.1.1 ω.2 = some z) ∧ Q ω.1) := by
      unfold ZeroCommProto.jointDist; rw [evProb_eq_probEvent]; simp_rw [evProb_eq_probEvent]
      unfold probEvent prodProbDist; dsimp only; rw [Fintype.sum_prod_type, Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => ?_; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun xy _ => ?_
      by_cases h1 : rectMem (W r) xy ∧ Q xy
      · have h2 : (prot.agree xy.1 xy.2 r ∧ prot.alice xy.1 r = some z) ∧ Q xy :=
          ⟨(hW_mem r xy.1 xy.2).mp h1.1, h1.2⟩
        simp [h1, h2, mul_comm]
      · have h2 : ¬ ((prot.agree xy.1 xy.2 r ∧ prot.alice xy.1 r = some z) ∧ Q xy) :=
          fun h => h1 ⟨(hW_mem r xy.1 xy.2).mpr h.1, h.2⟩
        simp [h1, h2]
    rw [hlhs, evProb_eq_probEvent, evProb_eq_probEvent]; unfold probEvent; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ω _ => ?_
    by_cases hag : prot.agree ω.1.1 ω.1.2 ω.2
    · rw [prot.condAgreeDist_p_of_agree μ hpos hag]
      by_cases hA : prot.alice ω.1.1 ω.2 = some z <;> by_cases hQ : Q ω.1
      · simp only [hag, hA, hQ, and_self, ↓reduceIte]
        change (prot.jointDist μ).p ω = p0 * ((prot.jointDist μ).p ω / p0); field_simp [ne_of_gt hpos]
      · simp [hag, hA, hQ]
      · simp [hag, hA, hQ]
      · simp [hag, hA, hQ]
    · rw [prot.condAgreeDist_p_of_not μ hpos hag]; simp [hag]
  have hsum_α_eq : ∑ r : prot.Coin, prot.coinDist.p r * α r =
      p0 * evProb condD (fun ω => prot.alice ω.1.1 ω.2 = some z) := by
    simpa [α, evProb_congr] using hsum_rel (fun _ => True)
  have hsum_e_eq := hsum_rel (fun xy => ¬ G xy.1 xy.2 z)
  have hAz_ge : β - 2 * η ≤ evProb condD (fun ω => prot.alice ω.1.1 ω.2 = some z) := by
    have h1 : β - η ≤ evProb condD (fun ω => RelUnique R ω.1.1 ω.1.2 z) := by
      rw [evProb_fst condD (fun xy => RelUnique R xy.1 xy.2 z)]
      linarith [(abs_le.mp (tvDist_event_abs_le (fstMarginal condD) μ
        (fun xy => RelUnique R xy.1 xy.2 z))).1]
    have hor := evProb_or_le condD (fun ω => ¬ RelUnique R ω.1.1 ω.1.2 z)
      (fun ω => ¬ ∃ a, prot.alice ω.1.1 ω.2 = some a ∧ R ω.1.1 ω.1.2 a)
    have hm := evProb_mono condD (E₁ := fun ω => ¬ (prot.alice ω.1.1 ω.2 = some z))
      (E₂ := fun ω => ¬ RelUnique R ω.1.1 ω.1.2 z ∨
        ¬ ∃ a, prot.alice ω.1.1 ω.2 = some a ∧ R ω.1.1 ω.1.2 a) fun ω hne => by
        by_contra hnot; push Not at hnot; obtain ⟨⟨_, huniq⟩, ⟨a, ha, hRa⟩⟩ := hnot
        exact hne (by rw [ha, huniq a hRa])
    rw [evProb_not, evProb_not] at hor; rw [evProb_not] at hm; linarith
  have herr_le : evProb condD (fun ω => prot.alice ω.1.1 ω.2 = some z ∧ ¬ G ω.1.1 ω.1.2 z) ≤ δ + 2 * η := by
    have hdis_c : evProb condD (fun ω => RelDisagree R G ω.1.1 ω.1.2) ≤ δ + η := by
      rw [evProb_fst condD (fun xy => RelDisagree R G xy.1 xy.2)]
      linarith [(abs_le.mp (tvDist_event_abs_le (fstMarginal condD) μ (fun xy => RelDisagree R G xy.1 xy.2))).2]
    have hfail : evProb condD (fun ω => ¬ ∃ a, prot.alice ω.1.1 ω.2 = some a ∧ R ω.1.1 ω.1.2 a) ≤ η := by
      rw [evProb_not]; linarith
    have hm := evProb_mono condD (E₁ := fun ω => prot.alice ω.1.1 ω.2 = some z ∧ ¬ G ω.1.1 ω.1.2 z)
      (E₂ := fun ω => (¬ ∃ a, prot.alice ω.1.1 ω.2 = some a ∧ R ω.1.1 ω.1.2 a) ∨
        RelDisagree R G ω.1.1 ω.1.2) fun ω ⟨ha, hnG⟩ => by
        by_cases hR : R ω.1.1 ω.1.2 z
        · exact Or.inr ⟨z, fun hiff => hnG (hiff.mp hR)⟩
        · exact Or.inl fun ⟨a, ha', hRa⟩ => hR ((Option.some.inj (ha.symm.trans ha')) ▸ hRa)
    linarith [evProb_or_le condD (fun ω => ¬ ∃ a, prot.alice ω.1.1 ω.2 = some a ∧ R ω.1.1 ω.1.2 a)
      (fun ω => RelDisagree R G ω.1.1 ω.1.2)]
  let big : Finset prot.Coin := Finset.univ.filter fun r => η * p0 ≤ α r
  have hsmall_le : ∑ r ∈ Finset.univ \ big, prot.coinDist.p r * α r ≤ η * p0 := calc
    ∑ r ∈ Finset.univ \ big, prot.coinDist.p r * α r
        ≤ ∑ r ∈ Finset.univ \ big, prot.coinDist.p r * (η * p0) := Finset.sum_le_sum fun r hr =>
          mul_le_mul_of_nonneg_left
            (le_of_lt (not_le.mp (by simpa [big] using (Finset.mem_sdiff.mp hr).2))) (prot.coinDist.nonneg r)
    _ ≤ ∑ r : prot.Coin, prot.coinDist.p r * (η * p0) := Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.subset_univ _) fun r _ _ => mul_nonneg (prot.coinDist.nonneg r) (mul_nonneg hη0.le hpos.le)
    _ = η * p0 := by rw [← Finset.sum_mul, prot.coinDist.sum_one, one_mul]
  have hbig_α : p0 * (β - 3 * η) ≤ ∑ r ∈ big, prot.coinDist.p r * α r := by
    have hsp : (∑ r ∈ big, prot.coinDist.p r * α r) + (∑ r ∈ Finset.univ \ big, prot.coinDist.p r * α r) =
        ∑ r : prot.Coin, prot.coinDist.p r * α r := by rw [add_comm, Finset.sum_sdiff (Finset.subset_univ big)]
    nlinarith
  have hbig_e : ∑ r ∈ big, prot.coinDist.p r * e r ≤ p0 * (δ + 2 * η) :=
    ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun r _ _ =>
      mul_nonneg (prot.coinDist.nonneg r) (evProb_nonneg _ _)).trans (le_of_eq hsum_e_eq)).trans
      (mul_le_mul_of_nonneg_left herr_le hpos.le)
  have hstrict : ∑ r ∈ big, prot.coinDist.p r * e r < ∑ r ∈ big, prot.coinDist.p r * (ε_tilde * α r) := by
    rw [show (∑ r ∈ big, prot.coinDist.p r * (ε_tilde * α r)) = ε_tilde * ∑ r ∈ big, prot.coinDist.p r * α r by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring]
    have hgap : δ + 2 * η < ε_tilde * (β - 3 * η) := (div_lt_iff₀ (by linarith)).mp herr_gap
    exact lt_of_le_of_lt hbig_e (lt_of_lt_of_le (by nlinarith) (mul_le_mul_of_nonneg_left hbig_α hεt_nn))
  have hex : ∃ r ∈ big, prot.coinDist.p r * e r < prot.coinDist.p r * (ε_tilde * α r) := by
    by_contra hall; push Not at hall; exact not_le_of_gt hstrict (Finset.sum_le_sum hall)
  obtain ⟨r₀, hr₀_big, hr₀_lt⟩ := hex
  have hpr₀_pos : 0 < prot.coinDist.p r₀ := lt_of_le_of_ne (prot.coinDist.nonneg r₀) fun h0 => by
    rw [← h0, zero_mul, zero_mul] at hr₀_lt; exact lt_irrefl _ hr₀_lt
  have hα_ge : (2 : ℝ) ^ (-(c' + Real.logb 2 (1 / η))) ≤ α r₀ := by
    have hpow : (2 : ℝ) ^ (-(c' + Real.logb 2 (1 / η))) = η * (2 : ℝ) ^ (-c') := by
      rw [show -(c' + Real.logb 2 (1 / η)) = -Real.logb 2 (1 / η) + -c' by ring,
        Real.rpow_add (by norm_num), Real.rpow_neg (by norm_num),
        Real.rpow_logb (by norm_num) (by norm_num) (by positivity), one_div, inv_inv]
    rw [hpow]; exact (mul_le_mul_of_nonneg_left hprob hη0.le).trans (Finset.mem_filter.mp hr₀_big).2
  exact not_le_of_gt (hrect (W r₀) (lt_of_mul_lt_mul_left hr₀_lt hpr₀_pos.le)) hα_ge

/-- **Sharp `JY12` Main Lemma 5 (`2 c / ε² + 5 / ε`, unconditional for `c ≥ 0`):**
Combines Module 1's `jy12_main_lemma5_zeroComm` with sharp `jy12_lemma4_zeroComm_to_srec`. -/
theorem jy12_main_lemma5_sharp {X Y M Z : Type} [Fintype X] [Fintype Y] [Fintype M]
    [Nonempty X] [Nonempty Y] [Nonempty M] (R : X → Y → Z → Prop) (out : M → Z)
    (D : SubnormData X Y M) (z : Z) {c ε ε_tilde δ : ℝ}
    (hc : 0 ≤ c) (hε0 : 0 < ε) (hε33 : ε < 1 / 33) (hεt_nn : 0 ≤ ε_tilde)
    (hβ : 33 * ε < evProb D.p (fun xy => RelUnique R xy.1 xy.2 z))
    (herr_gap : (δ + 22 * ε) / (evProb D.p (fun xy => RelUnique R xy.1 xy.2 z) - 33 * ε) < ε_tilde)
    (hkl_xy : kl2 D.xyDist D.p ≤ ε ^ 2 / 4)
    (hinfo : ∑ xy : X × Y, D.xyDist.p xy *
      (kl2 (D.mCondXY xy) (D.mCondX xy.1) + kl2 (D.mCondXY xy) (D.mCondY xy.2)) ≤ c)
    (herr : evProb D.jointXYM (fun xym => ¬ R xym.1.1 xym.1.2 (out xym.2)) ≤ ε) :
    ¬ HasDistSmoothRectLB R D.p z ε_tilde δ (2 * c / ε ^ 2 + 5 / ε) := by
  obtain ⟨prot, c', hpos, hbd, hprob, htv, hcorr⟩ :=
    jy12_main_lemma5_zeroComm R out D hc hε0 hε33 hkl_xy hinfo herr
  intro hsrec
  exact jy12_lemma4_zeroComm_to_srec R D.p z prot (by linarith : 0 < 11 * ε) hεt_nn
    hpos hprob htv hcorr (by linarith) (by convert herr_gap using 2 <;> ring) (hsrec.mono_c hbd.le)

/-- **`JY12` Main Lemma 5 (Paper Form `2 c / (11 ε³)` for `c ≥ 1`):**
Deduces `JY12`'s published `2 c / (11 ε³)` bound directly from `jy12_main_lemma5_sharp`. -/
theorem jy12_main_lemma5 {X Y M Z : Type} [Fintype X] [Fintype Y] [Fintype M]
    [Nonempty X] [Nonempty Y] [Nonempty M] (R : X → Y → Z → Prop) (out : M → Z)
    (D : SubnormData X Y M) (z : Z) {c ε ε_tilde δ : ℝ}
    (hc1 : 1 ≤ c) (hε0 : 0 < ε) (hε33 : ε < 1 / 33) (hεt_nn : 0 ≤ ε_tilde)
    (hβ : 33 * ε < evProb D.p (fun xy => RelUnique R xy.1 xy.2 z))
    (herr_gap : (δ + 22 * ε) / (evProb D.p (fun xy => RelUnique R xy.1 xy.2 z) - 33 * ε) < ε_tilde)
    (hkl_xy : kl2 D.xyDist D.p ≤ ε ^ 2 / 4)
    (hinfo : ∑ xy : X × Y, D.xyDist.p xy *
      (kl2 (D.mCondXY xy) (D.mCondX xy.1) + kl2 (D.mCondXY xy) (D.mCondY xy.2)) ≤ c)
    (herr : evProb D.jointXYM (fun xym => ¬ R xym.1.1 xym.1.2 (out xym.2)) ≤ ε) :
    ¬ HasDistSmoothRectLB R D.p z ε_tilde δ (2 * c / (11 * ε ^ 3)) := by
  intro hsrec
  have hle : 2 * c / ε ^ 2 + 5 / ε ≤ 2 * c / (11 * ε ^ 3) := by
    rw [show 2 * c / ε ^ 2 + 5 / ε = (22 * c * ε + 55 * ε ^ 2) / (11 * ε ^ 3) by
      field_simp [ne_of_gt hε0]; ring]
    exact div_le_div_of_nonneg_right (by nlinarith) (by positivity)
  exact jy12_main_lemma5_sharp R out D z (by linarith) hε0 hε33 hεt_nn hβ herr_gap hkl_xy hinfo
    herr (hsrec.mono_c hle)

private theorem detCommLeaves_sub {X Y Z : Type} [DecidableEq X] [DecidableEq Y]
    (π : DetCommProtocol X Y Z) (R : Rect X Y) :
    ∀ p ∈ detCommLeaves π R, ∀ xy, rectMem p.1 xy → rectMem R xy := by
  induction π generalizing R with
  | leaf _ => intro p hp xy hxy; simp only [detCommLeaves, List.mem_singleton] at hp; rw [hp] at hxy; exact hxy
  | alice _ l r ihl ihr =>
      rcases R with ⟨A, B⟩; intro p hp xy hxy; rcases List.mem_append.mp hp with hl | hr
      · have h := ihl _ p hl xy hxy; exact ⟨(Finset.mem_filter.mp h.1).1, h.2⟩
      · have h := ihr _ p hr xy hxy; exact ⟨(Finset.mem_filter.mp h.1).1, h.2⟩
  | bob _ l r ihl ihr =>
      rcases R with ⟨A, B⟩; intro p hp xy hxy; rcases List.mem_append.mp hp with hl | hr
      · have h := ihl _ p hl xy hxy; exact ⟨h.1, (Finset.mem_filter.mp h.2).1⟩
      · have h := ihr _ p hr xy hxy; exact ⟨h.1, (Finset.mem_filter.mp h.2).1⟩

private theorem detCommLeaves_length_pos {X Y Z : Type} [DecidableEq X] [DecidableEq Y]
    (π : DetCommProtocol X Y Z) (R : Rect X Y) : 0 < (detCommLeaves π R).length := by
  induction π generalizing R with
  | leaf _ => simp [detCommLeaves]
  | alice g l _ ihl _ =>
      rcases R with ⟨A, B⟩; simp only [detCommLeaves, List.length_append]
      have := ihl (A.filter fun x => g x = false, B); omega
  | bob g l _ ihl _ =>
      rcases R with ⟨A, B⟩; simp only [detCommLeaves, List.length_append]
      have := ihl (A, B.filter fun y => g y = false); omega

private theorem detCommLeaves_existsUnique {X Y Z : Type} [DecidableEq X] [DecidableEq Y]
    (π : DetCommProtocol X Y Z) (R : Rect X Y) :
    (∀ xy, rectMem R xy →
      ∃! m : Fin (detCommLeaves π R).length, rectMem ((detCommLeaves π R).get m).1 xy) ∧
    (∀ (m : Fin (detCommLeaves π R).length) xy, rectMem ((detCommLeaves π R).get m).1 xy →
      ((detCommLeaves π R).get m).2 = π.eval xy.1 xy.2) := by
  have hgetL : ∀ {α : Type} (Ll Lr : List α) (m : Fin (Ll ++ Lr).length) (h : m.1 < Ll.length),
      (Ll ++ Lr).get m = Ll.get ⟨m.1, h⟩ := fun Ll Lr m h => by
    simp only [List.get_eq_getElem]; exact List.getElem_append_left h
  have hgetR : ∀ {α : Type} (Ll Lr : List α) (m : Fin (Ll ++ Lr).length) (h : Ll.length ≤ m.1),
      (Ll ++ Lr).get m = Lr.get ⟨m.1 - Ll.length, by have := m.2; simp at this; omega⟩ := fun Ll Lr m h => by
    simp only [List.get_eq_getElem]; exact List.getElem_append_right h
  have hL_app : ∀ {Ll Lr : List (Rect X Y × Z)} {xy : X × Y},
      (∃! m : Fin Ll.length, rectMem (Ll.get m).1 xy) →
      (∀ m : Fin Lr.length, ¬ rectMem (Lr.get m).1 xy) →
      ∃! m : Fin (Ll ++ Lr).length, rectMem ((Ll ++ Lr).get m).1 xy := by
    intro Ll Lr xy ⟨ml, hml, hu⟩ hR
    refine ⟨⟨ml.1, by simp; omega⟩, by dsimp only; rw [hgetL Ll Lr _ ml.2]; exact hml, fun m hm => ?_⟩
    dsimp only at hm
    by_cases hlt : m.1 < Ll.length
    · rw [hgetL Ll Lr m hlt] at hm; have hv := congrArg Fin.val (hu ⟨m.1, hlt⟩ hm); exact Fin.ext hv
    · rw [hgetR Ll Lr m (Nat.le_of_not_lt hlt)] at hm; exact (hR _ hm).elim
  have hR_app : ∀ {Ll Lr : List (Rect X Y × Z)} {xy : X × Y},
      (∃! m : Fin Lr.length, rectMem (Lr.get m).1 xy) →
      (∀ m : Fin Ll.length, ¬ rectMem (Ll.get m).1 xy) →
      ∃! m : Fin (Ll ++ Lr).length, rectMem ((Ll ++ Lr).get m).1 xy := by
    intro Ll Lr xy ⟨mr, hmr, hu⟩ hL
    refine ⟨⟨Ll.length + mr.1, by simp⟩, ?_, fun m hm => ?_⟩
    · dsimp only; rw [hgetR Ll Lr ⟨Ll.length + mr.1, by simp⟩ (Nat.le_add_right _ _)]
      have heq : (⟨Ll.length + mr.1 - Ll.length, by omega⟩ : Fin Lr.length) = mr := Fin.ext (by dsimp only; omega)
      rw [heq]; exact hmr
    · dsimp only at hm; by_cases hlt : m.1 < Ll.length
      · rw [hgetL Ll Lr m hlt] at hm; exact (hL ⟨m.1, hlt⟩ hm).elim
      · rw [hgetR Ll Lr m (Nat.le_of_not_lt hlt)] at hm
        have hv := congrArg Fin.val (hu _ hm); exact Fin.ext (by dsimp only at hv ⊢; omega)
  induction π generalizing R with
  | leaf a =>
      refine ⟨fun xy hxy => ⟨⟨0, by simp [detCommLeaves]⟩, hxy, fun m _ => Fin.ext (by
        have := m.2; simp only [detCommLeaves, List.length_singleton] at this; dsimp only; omega)⟩,
        fun m _ _ => by
          cases m with
          | mk v hv =>
              simp only [detCommLeaves, List.length_singleton] at hv
              have : v = 0 := by omega
              subst this; rfl⟩
  | alice g l r ihl ihr =>
      rcases R with ⟨A, B⟩
      have hsubL := detCommLeaves_sub l (A.filter fun x => g x = false, B)
      have hsubR := detCommLeaves_sub r (A.filter fun x => g x = true, B)
      refine ⟨fun xy hxy => ?_, fun m xy hmem => ?_⟩
      · cases hgx : g xy.1
        · exact hL_app ((ihl _).1 xy ⟨Finset.mem_filter.mpr ⟨hxy.1, hgx⟩, hxy.2⟩)
            fun mr hmr => absurd (Finset.mem_filter.mp (hsubR _ (List.get_mem _ _) xy hmr).1).2 (by simp [hgx])
        · exact hR_app ((ihr _).1 xy ⟨Finset.mem_filter.mpr ⟨hxy.1, hgx⟩, hxy.2⟩)
            fun ml hml => absurd (Finset.mem_filter.mp (hsubL _ (List.get_mem _ _) xy hml).1).2 (by simp [hgx])
      · simp only [detCommLeaves, DetCommProtocol.eval] at hmem ⊢
        by_cases hlt : m.1 < (detCommLeaves l (A.filter fun x => g x = false, B)).length
        · rw [hgetL _ _ m hlt] at hmem ⊢
          rw [(Finset.mem_filter.mp (hsubL _ (List.get_mem _ _) xy hmem).1).2]; exact (ihl _).2 ⟨m.1, hlt⟩ xy hmem
        · rw [hgetR _ _ m (Nat.le_of_not_lt hlt)] at hmem ⊢
          rw [(Finset.mem_filter.mp (hsubR _ (List.get_mem _ _) xy hmem).1).2]; exact (ihr _).2 _ xy hmem
  | bob g l r ihl ihr =>
      rcases R with ⟨A, B⟩
      have hsubL := detCommLeaves_sub l (A, B.filter fun y => g y = false)
      have hsubR := detCommLeaves_sub r (A, B.filter fun y => g y = true)
      refine ⟨fun xy hxy => ?_, fun m xy hmem => ?_⟩
      · cases hgy : g xy.2
        · exact hL_app ((ihl _).1 xy ⟨hxy.1, Finset.mem_filter.mpr ⟨hxy.2, hgy⟩⟩)
            fun mr hmr => absurd (Finset.mem_filter.mp (hsubR _ (List.get_mem _ _) xy hmr).2).2 (by simp [hgy])
        · exact hR_app ((ihr _).1 xy ⟨hxy.1, Finset.mem_filter.mpr ⟨hxy.2, hgy⟩⟩)
            fun ml hml => absurd (Finset.mem_filter.mp (hsubL _ (List.get_mem _ _) xy hml).2).2 (by simp [hgy])
      · simp only [detCommLeaves, DetCommProtocol.eval] at hmem ⊢
        by_cases hlt : m.1 < (detCommLeaves l (A, B.filter fun y => g y = false)).length
        · rw [hgetL _ _ m hlt] at hmem ⊢
          rw [(Finset.mem_filter.mp (hsubL _ (List.get_mem _ _) xy hmem).2).2]; exact (ihl _).2 ⟨m.1, hlt⟩ xy hmem
        · rw [hgetR _ _ m (Nat.le_of_not_lt hlt)] at hmem ⊢
          rw [(Finset.mem_filter.mp (hsubR _ (List.get_mem _ _) xy hmem).2).2]; exact (ihr _).2 _ xy hmem

/-- **`JY12` Lemma 3 (Distributional Communication Lower Bound from Smooth Rectangle Bound):**
If `HasDistRelCCCost R (probDistToInputDist μ) ε B` with `0 < ε`, `2 ε < β`, and
`(δ + ε) / (β - 2 ε) < ε_tilde`, then `¬ HasDistSmoothRectLB R μ z ε_tilde δ (B + log₂(4 / ε))`. -/
theorem jy12_lemma3_distCC_ge_srec {X Y Z : Type} [Fintype X] [Fintype Y]
    (R : X → Y → Z → Prop) (μ : ProbDist (X × Y)) (z : Z) {ε ε_tilde δ : ℝ} {B : ℕ}
    (hε0 : 0 < ε) (hεt_nn : 0 ≤ ε_tilde)
    (hβ : 2 * ε < evProb μ (fun xy => RelUnique R xy.1 xy.2 z))
    (herr_gap : (δ + ε) / (evProb μ (fun xy => RelUnique R xy.1 xy.2 z) - 2 * ε) < ε_tilde)
    (hcost : HasDistRelCCCost R (probDistToInputDist μ) ε B) :
    ¬ HasDistSmoothRectLB R μ z ε_tilde δ ((B : ℝ) + Real.logb 2 (4 / ε)) := by
  classical
  obtain ⟨π, hcc, herr_dist⟩ := hcost; rw [detCommRelDistErr_eq_evProb] at herr_dist
  rintro ⟨G, hdis, hrect⟩; set L := detCommLeaves π (rectUniv X Y)
  have huniq := detCommLeaves_existsUnique π (rectUniv X Y)
  have hlen : (L.length : ℝ) ≤ (2 : ℝ) ^ B := by
    exact_mod_cast (detCommLeaves_length_le π (rectUniv X Y)).trans (Nat.pow_le_pow_right (by norm_num) hcc)
  let ZIdx : Finset (Fin L.length) := Finset.univ.filter fun m => (L.get m).2 = z
  have hpart : ∀ (Q : X × Y → Prop),
      (∑ m ∈ ZIdx, evProb μ (fun xy => rectMem (L.get m).1 xy ∧ Q xy)) =
      evProb μ (fun xy => π.eval xy.1 xy.2 = z ∧ Q xy) := fun Q => by
    simp_rw [evProb_eq_probEvent]; unfold probEvent; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun xy _ => ?_
    obtain ⟨m0, hm0, hm0_u⟩ := huniq.1 xy ⟨Finset.mem_univ _, Finset.mem_univ _⟩
    have hout : (L.get m0).2 = π.eval xy.1 xy.2 := huniq.2 m0 xy hm0
    by_cases hQ : Q xy
    · by_cases hz : π.eval xy.1 xy.2 = z
      · refine (Finset.sum_eq_single_of_mem m0
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hout.trans hz⟩) fun m _ hne => ?_).trans ?_
        · have hnm : ¬ rectMem (L.get m).1 xy := fun h => hne (hm0_u m h)
          simp only [hnm, false_and, ↓reduceIte]
        · have hm0' : rectMem (L.get m0).1 xy := hm0; simp only [hm0', hQ, hz, and_self, ↓reduceIte]
      · simp only [hz, false_and, ↓reduceIte]
        exact Finset.sum_eq_zero fun m hm => by
          by_cases hmem : rectMem (L.get m).1 xy
          · exact absurd ((huniq.2 m xy hmem).symm.trans (Finset.mem_filter.mp hm).2) hz
          · simp only [hmem, false_and, ↓reduceIte]
    · simp only [hQ, and_false, ↓reduceIte, Finset.sum_const_zero]
  set β := evProb μ (fun xy => RelUnique R xy.1 xy.2 z)
  have hsum_α : β - ε ≤ ∑ m ∈ ZIdx, evProb μ (rectMem (L.get m).1) := by
    have h := hpart (fun _ => True); simp only [and_true] at h; rw [h]
    have hm := evProb_mono μ (E₁ := fun xy => ¬ (π.eval xy.1 xy.2 = z))
      (E₂ := fun xy => ¬ RelUnique R xy.1 xy.2 z ∨ ¬ R xy.1 xy.2 (π.eval xy.1 xy.2))
      fun xy hne => by by_contra hnot; push Not at hnot; exact hne (hnot.1.2 _ hnot.2)
    have hor := evProb_or_le μ (fun xy => ¬ RelUnique R xy.1 xy.2 z) (fun xy => ¬ R xy.1 xy.2 (π.eval xy.1 xy.2))
    rw [evProb_not] at hm; rw [evProb_not] at hor; linarith
  have hsum_e : ∑ m ∈ ZIdx, evProb μ (fun xy => rectMem (L.get m).1 xy ∧ ¬ G xy.1 xy.2 z) ≤ δ + ε := by
    rw [hpart (fun xy => ¬ G xy.1 xy.2 z)]
    have hm := evProb_mono μ (E₁ := fun xy => π.eval xy.1 xy.2 = z ∧ ¬ G xy.1 xy.2 z)
      (E₂ := fun xy => ¬ R xy.1 xy.2 (π.eval xy.1 xy.2) ∨ RelDisagree R G xy.1 xy.2)
      fun xy ⟨hz, hnG⟩ => by
        by_cases hR : R xy.1 xy.2 z
        · exact Or.inr ⟨z, fun hiff => hnG (hiff.mp hR)⟩
        · exact Or.inl (hz ▸ hR)
    linarith [evProb_or_le μ (fun xy => ¬ R xy.1 xy.2 (π.eval xy.1 xy.2)) (fun xy => RelDisagree R G xy.1 xy.2)]
  set thr : ℝ := (2 : ℝ) ^ (-((B : ℝ) + Real.logb 2 (4 / ε)))
  have hthr_eq : thr = (ε / 4) / (2 : ℝ) ^ B := by
    dsimp only [thr]
    rw [show -((B : ℝ) + Real.logb 2 (4 / ε)) = -(B : ℝ) + -Real.logb 2 (4 / ε) by ring,
      Real.rpow_add (by norm_num), Real.rpow_neg (by norm_num), Real.rpow_neg (by norm_num),
      Real.rpow_natCast, Real.rpow_logb (by norm_num) (by norm_num) (by positivity), inv_div]
    ring
  let big : Finset (Fin L.length) := ZIdx.filter fun m => thr ≤ evProb μ (rectMem (L.get m).1)
  have hsmall_le : ∑ m ∈ ZIdx \ big, evProb μ (rectMem (L.get m).1) ≤ ε / 4 := calc
    ∑ m ∈ ZIdx \ big, evProb μ (rectMem (L.get m).1)
        ≤ ∑ _ ∈ ZIdx \ big, thr := Finset.sum_le_sum fun m hm =>
          le_of_lt (not_le.mp (by simpa [big, (Finset.mem_sdiff.mp hm).1] using (Finset.mem_sdiff.mp hm).2))
    _ = ((ZIdx \ big).card : ℝ) * thr := by simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (L.length : ℝ) * thr := mul_le_mul_of_nonneg_right
        (by exact_mod_cast (Finset.card_le_univ (ZIdx \ big)).trans (by simp)) (by positivity)
    _ ≤ (2 : ℝ) ^ B * ((ε / 4) / (2 : ℝ) ^ B) := by rw [hthr_eq]; exact mul_le_mul_of_nonneg_right hlen (by positivity)
    _ = ε / 4 := by field_simp
  have hbig_α : β - 2 * ε ≤ ∑ m ∈ big, evProb μ (rectMem (L.get m).1) := by
    have hsp : (∑ m ∈ big, evProb μ (rectMem (L.get m).1)) + (∑ m ∈ ZIdx \ big, evProb μ (rectMem (L.get m).1)) =
        ∑ m ∈ ZIdx, evProb μ (rectMem (L.get m).1) := by rw [add_comm, Finset.sum_sdiff (Finset.filter_subset _ _)]
    linarith
  have hbig_e : ∑ m ∈ big, evProb μ (fun xy => rectMem (L.get m).1 xy ∧ ¬ G xy.1 xy.2 z) ≤ δ + ε :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => evProb_nonneg _ _).trans hsum_e
  have hstrict : ∑ m ∈ big, evProb μ (fun xy => rectMem (L.get m).1 xy ∧ ¬ G xy.1 xy.2 z) <
      ∑ m ∈ big, ε_tilde * evProb μ (rectMem (L.get m).1) := by
    rw [← Finset.mul_sum]; have hgap : δ + ε < ε_tilde * (β - 2 * ε) := (div_lt_iff₀ (by linarith)).mp herr_gap
    exact lt_of_le_of_lt hbig_e (lt_of_lt_of_le hgap (mul_le_mul_of_nonneg_left hbig_α hεt_nn))
  have hex : ∃ m ∈ big, evProb μ (fun xy => rectMem (L.get m).1 xy ∧ ¬ G xy.1 xy.2 z) <
      ε_tilde * evProb μ (rectMem (L.get m).1) := by
    by_contra hall; push Not at hall; exact not_le_of_gt hstrict (Finset.sum_le_sum hall)
  obtain ⟨m₀, hm₀_big, hm₀_lt⟩ := hex
  exact not_le_of_gt (hrect (L.get m₀).1 hm₀_lt) (Finset.mem_filter.mp hm₀_big).2

end DistSmoothRectAndLemmas

/-! ## Section 2: Relative-Entropy Chain Rules, `Claims 6–8`, & General Smooth-Rectangle SDPT -/
section GeneralSmoothRectSDPT

private theorem mapProbDist_congr_dec {α β : Type*} [Fintype α] [Fintype β]
    (d₁ d₂ : DecidableEq β) (f : α → β) (P : ProbDist α) :
    @mapProbDist α β _ _ d₁ f P = @mapProbDist α β _ _ d₂ f P := by
  ext b; unfold mapProbDist; dsimp only; exact Finset.sum_congr rfl fun _ _ => by congr 1

private theorem ite_congr_iff {α : Type*} {p q : Prop} {dp : Decidable p} {dq : Decidable q}
    {a b c d : α} (h : p ↔ q) (ha : a = c) (hb : b = d) :
    @ite α p dp a b = @ite α q dq c d := by
  by_cases hp : p
  · simp only [hp, h.mp hp, ↓reduceIte, ha]
  · simp only [hp, mt h.mpr hp, ↓reduceIte, hb]

private theorem ite_of_true {α : Type*} {p : Prop} {d : Decidable p} {a b : α} (h : p) :
    @ite α p d a b = a := by
  cases d with | isTrue _ => rfl | isFalse hn => exact absurd h hn

private theorem ite_of_false {α : Type*} {p : Prop} {d : Decidable p} {a b : α} (h : ¬ p) :
    @ite α p d a b = b := by
  cases d with | isTrue hp => exact absurd hp h | isFalse _ => rfl

private theorem mapProbDist_comp_eq {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq β] [DecidableEq γ] (g : β → γ) (f : α → β) (P : ProbDist α) :
    mapProbDist g (mapProbDist f P) = mapProbDist (g ∘ f) P := by
  ext c; unfold mapProbDist; dsimp only
  simp_rw [show ∀ b : β, (if g b = c then ∑ a : α, if f a = b then P.p a else 0 else 0) =
    ∑ a : α, if f a = b ∧ g b = c then P.p a else 0 from fun b => by by_cases h : g b = c <;> simp [h]]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ => ?_
  exact (Finset.sum_eq_single_of_mem (f a) (Finset.mem_univ _) fun _ _ hne => by simp [hne.symm]).trans (by simp)

private theorem fstMarginal_map_pair {Ω α β : Type*} [Fintype Ω] [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (f : Ω → α) (g : Ω → β) (P : ProbDist Ω) :
    fstMarginal (mapProbDist (fun ω => (f ω, g ω)) P) = mapProbDist f P := by
  ext a; unfold fstMarginal mapProbDist; dsimp only; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ω _ => ?_; by_cases h : f ω = a
  · exact (Finset.sum_eq_single_of_mem (g ω) (Finset.mem_univ _) fun _ _ hne => by simp [hne.symm]).trans (by simp [h])
  · simp only [h, ↓reduceIte]; exact Finset.sum_eq_zero fun _ _ => by simp [h]

private theorem sndMarginal_map_pair {Ω α β : Type*} [Fintype Ω] [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (f : Ω → α) (g : Ω → β) (P : ProbDist Ω) :
    sndMarginal (mapProbDist (fun ω => (f ω, g ω)) P) = mapProbDist g P := by
  ext b; unfold sndMarginal mapProbDist; dsimp only; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ω _ => ?_; by_cases h : g ω = b
  · exact (Finset.sum_eq_single_of_mem (f ω) (Finset.mem_univ _) fun _ _ hne => by simp [hne.symm]).trans (by simp [h])
  · simp only [h, ↓reduceIte]; exact Finset.sum_eq_zero fun _ _ => by simp [h]

private theorem mapProbDist_apply_pos {Ω α : Type*} [Fintype Ω] [Fintype α] [DecidableEq α]
    (f : Ω → α) (P : ProbDist Ω) {ω : Ω} (hω : 0 < P.p ω) : 0 < (mapProbDist f P).p (f ω) :=
  lt_of_lt_of_le hω ((Finset.single_le_sum (f := fun ω' => if f ω' = f ω then P.p ω' else 0)
    (fun ω' _ => by split_ifs; exact P.nonneg ω'; exact le_rfl) (Finset.mem_univ ω)).trans_eq' (by simp))

private theorem absCont_map {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (f : α → β) {P Q : ProbDist α} (hac : AbsCont P Q) : AbsCont (mapProbDist f P) (mapProbDist f Q) := by
  intro b hb; unfold mapProbDist at hb ⊢; dsimp only at hb ⊢
  obtain ⟨a, _, ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero (ne_of_gt hb)
  have hfa : f a = b := by by_contra hne; simp [hne] at ha
  exact hfa ▸ mapProbDist_apply_pos f Q (hac a (lt_of_le_of_ne (P.nonneg a) fun h0 => ha (by simp [← h0])))

private theorem absCont_fst {α β : Type*} [Fintype α] [Fintype β] {P Q : ProbDist (α × β)}
    (hac : AbsCont P Q) : AbsCont (fstMarginal P) (fstMarginal Q) := fun a ha => by
  obtain ⟨b, _, hb⟩ := Finset.exists_ne_zero_of_sum_ne_zero (ne_of_gt ha)
  exact lt_of_lt_of_le (hac (a, b) (lt_of_le_of_ne (P.nonneg (a, b)) (Ne.symm hb))) (le_fstMarginal Q a b)

private theorem absCont_snd {α β : Type*} [Fintype α] [Fintype β] {P Q : ProbDist (α × β)}
    (hac : AbsCont P Q) : AbsCont (sndMarginal P) (sndMarginal Q) := fun b hb => by
  obtain ⟨a, _, ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero (ne_of_gt hb)
  exact lt_of_lt_of_le (hac (a, b) (lt_of_le_of_ne (P.nonneg (a, b)) (Ne.symm ha))) (le_sndMarginal Q a b)

private theorem absCont_condSnd {α β : Type*} [Fintype α] [Fintype β] [Nonempty β]
    {P Q : ProbDist (α × β)} (hac : AbsCont P Q) {a : α} (ha : 0 < (fstMarginal P).p a) :
    AbsCont (condSnd P a) (condSnd Q a) := fun b hb => by
  have hQa := absCont_fst hac a ha; rw [condSnd_p_of_pos P ha b] at hb; rw [condSnd_p_of_pos Q hQa b]
  exact div_pos (hac (a, b) ((div_pos_iff_of_pos_right ha).mp hb)) hQa

private theorem prod_erase_eq_subtype {t : ℕ} (j : Fin t) (f : Fin t → ℝ) :
    ∏ l ∈ Finset.univ.erase j, f l = ∏ l : { l : Fin t // l ≠ j }, f l.1 := by
  rw [← Finset.prod_coe_sort (Finset.univ.erase j)]
  exact Finset.prod_bij (fun l _ => ⟨l.1, (Finset.mem_erase.mp l.2).1⟩) (fun _ _ => Finset.mem_univ _)
    (fun _ _ _ _ h => Subtype.ext (by simpa using congrArg Subtype.val h))
    (fun l _ => ⟨⟨l.1, Finset.mem_erase.mpr ⟨l.2, Finset.mem_univ _⟩⟩, Finset.mem_univ _, rfl⟩) fun _ _ => rfl

/-- Relative-entropy upper bound from pointwise ratio (`S(P ‖ Q) ≤ log₂ C`). -/
theorem kl2_le_of_ratio_le {Ω : Type*} [Fintype Ω] {P Q : ProbDist Ω} {C : ℝ}
    (_hC : 0 < C) (hratio : ∀ ω, P.p ω ≤ C * Q.p ω) : kl2 P Q ≤ Real.logb 2 C := by
  unfold kl2
  calc ∑ ω : Ω, (if P.p ω = 0 then 0 else P.p ω * Real.logb 2 (P.p ω / Q.p ω))
      ≤ ∑ ω : Ω, P.p ω * Real.logb 2 C := Finset.sum_le_sum fun ω _ => by
        rcases (P.nonneg ω).eq_or_lt with h0 | hP
        · simp [← h0]
        · simp only [ne_of_gt hP, ↓reduceIte]
          have hQ : 0 < Q.p ω := by
            by_contra hle; have hQ0 := le_antisymm (not_lt.mp hle) (Q.nonneg ω)
            have := hratio ω; rw [hQ0, mul_zero] at this; linarith
          exact mul_le_mul_of_nonneg_left (Real.logb_le_logb_of_le (by norm_num) (div_pos hP hQ)
            ((div_le_iff₀ hQ).mpr (by linarith [hratio ω]))) hP.le
    _ = Real.logb 2 C := by rw [← Finset.sum_mul, P.sum_one, one_mul]

/-- **`JY12` Fact 2 (Relative-Entropy Chain Rule):**
`S(P ‖ Q) = S(P_A ‖ Q_A) + E_{a ← P_A}[S(P_{B|a} ‖ Q_{B|a})]` for `P ≪ Q`. -/
theorem kl2_cond_chain {α β : Type*} [Fintype α] [Fintype β] [Nonempty β]
    {P Q : ProbDist (α × β)} (hac : AbsCont P Q) :
    kl2 P Q = kl2 (fstMarginal P) (fstMarginal Q) +
      ∑ a : α, (fstMarginal P).p a * kl2 (condSnd P a) (condSnd Q a) := by
  unfold kl2; rw [Fintype.sum_prod_type, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rcases ((fstMarginal P).nonneg a).eq_or_lt with hPa0 | hPa
  · have hP0 : ∀ b, P.p (a, b) = 0 := fun b => le_antisymm ((le_fstMarginal P a b).trans hPa0.symm.le) (P.nonneg _)
    simp [← hPa0, hP0]
  · have hQa := absCont_fst hac a hPa; simp only [ne_of_gt hPa, ↓reduceIte]; rw [Finset.mul_sum]
    have hfirst : (fstMarginal P).p a * Real.logb 2 ((fstMarginal P).p a / (fstMarginal Q).p a) =
        ∑ b : β, P.p (a, b) * Real.logb 2 ((fstMarginal P).p a / (fstMarginal Q).p a) := by rw [← Finset.sum_mul]; rfl
    rw [hfirst, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun b _ => ?_
    rcases (P.nonneg (a, b)).eq_or_lt with h0 | hP
    · rw [condSnd_p_of_pos P hPa b, ← h0]; simp
    · have hQ := hac (a, b) hP
      rw [condSnd_p_of_pos P hPa b, condSnd_p_of_pos Q hQa b]
      have hPc_ne : P.p (a, b) / (fstMarginal P).p a ≠ 0 := by positivity
      simp only [ne_of_gt hP, hPc_ne, ↓reduceIte]
      rw [show (fstMarginal P).p a * (P.p (a, b) / (fstMarginal P).p a *
          Real.logb 2 (P.p (a, b) / (fstMarginal P).p a / (Q.p (a, b) / (fstMarginal Q).p a))) =
          P.p (a, b) * Real.logb 2 (P.p (a, b) / (fstMarginal P).p a / (Q.p (a, b) / (fstMarginal Q).p a)) by
            field_simp [ne_of_gt hPa],
        ← mul_add, ← Real.logb_mul (by positivity) (by positivity)]
      congr 2; field_simp [ne_of_gt hPa, ne_of_gt hQa, ne_of_gt hQ]

private theorem kl2_cond_expect_eq {α β : Type*} [Fintype α] [Fintype β] [Nonempty β]
    (J : ProbDist (α × β)) (Q : ProbDist β) (hac : AbsCont (sndMarginal J) Q) :
    (∑ a : α, (fstMarginal J).p a * kl2 (condSnd J a) Q) = mutualInfo2 J + kl2 (sndMarginal J) Q := by
  unfold kl2 mutualInfo2
  have h1 : (∑ a : α, (fstMarginal J).p a * ∑ b : β,
      if (condSnd J a).p b = 0 then 0 else (condSnd J a).p b * Real.logb 2 ((condSnd J a).p b / Q.p b)) =
      ∑ a : α, ∑ b : β, if J.p (a, b) = 0 then 0 else
        J.p (a, b) * Real.logb 2 (J.p (a, b) / ((fstMarginal J).p a * Q.p b)) := by
    refine Finset.sum_congr rfl fun a _ => ?_
    rcases ((fstMarginal J).nonneg a).eq_or_lt with h0 | hpos
    · have hJ0 : ∀ b, J.p (a, b) = 0 := fun b => le_antisymm ((le_fstMarginal J a b).trans h0.symm.le) (J.nonneg _)
      simp [← h0, hJ0]
    · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => ?_; rw [condSnd_p_of_pos J hpos b]
      rcases (J.nonneg (a, b)).eq_or_lt with hJ0 | hJ
      · simp [← hJ0]
      · have hd : J.p (a, b) / (fstMarginal J).p a ≠ 0 := by positivity
        simp only [ne_of_gt hJ, hd, ↓reduceIte]; rw [div_div]; field_simp [ne_of_gt hpos]
  have h2 : (∑ b : β, if (sndMarginal J).p b = 0 then 0 else
      (sndMarginal J).p b * Real.logb 2 ((sndMarginal J).p b / Q.p b)) =
      ∑ a : α, ∑ b : β, if J.p (a, b) = 0 then 0 else J.p (a, b) * Real.logb 2 ((sndMarginal J).p b / Q.p b) := by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b _ => ?_
    rcases ((sndMarginal J).nonneg b).eq_or_lt with h0 | hpos
    · have hJ0 : ∀ a, J.p (a, b) = 0 := fun a => le_antisymm ((le_sndMarginal J a b).trans h0.symm.le) (J.nonneg _)
      simp [← h0, hJ0]
    · simp only [ne_of_gt hpos, ↓reduceIte]; change (∑ a : α, J.p (a, b)) * _ = _
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun a _ => by by_cases hJ : J.p (a, b) = 0 <;> simp [hJ]
  rw [h1, h2, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun b _ => ?_
  rcases (J.nonneg (a, b)).eq_or_lt with h0 | hJ
  · simp [← h0]
  · have ha := lt_of_lt_of_le hJ (le_fstMarginal J a b); have hb := lt_of_lt_of_le hJ (le_sndMarginal J a b)
    have hQ := hac b hb; simp only [ne_of_gt hJ, ↓reduceIte]
    rw [← mul_add, ← Real.logb_mul (by positivity) (by positivity)]
    congr 2; field_simp [ne_of_gt ha, ne_of_gt hb, ne_of_gt hQ]

/-- **`JY12` Fact 4 (Expected Conditional Relative Entropy Dominates Mutual Information):**
`I(A : B) ≤ ∑ a, P_A(a) S(P_{B|a} ‖ Q)` whenever `P_B ≪ Q`. -/
theorem kl2_cond_expect_ge_mutualInfo2 {α β : Type*} [Fintype α] [Fintype β] [Nonempty β]
    (J : ProbDist (α × β)) (Q : ProbDist β) (hac : AbsCont (sndMarginal J) Q) :
    mutualInfo2 J ≤ ∑ a : α, (fstMarginal J).p a * kl2 (condSnd J a) Q := by
  rw [kl2_cond_expect_eq J Q hac]; linarith [kl2_nonneg hac]

/-- Relative entropy to a product distribution dominates the sum of marginal relative entropies. -/
theorem kl2_prod_ge_add {α β : Type*} [Fintype α] [Fintype β] [Nonempty β]
    {J : ProbDist (α × β)} {P : ProbDist α} {Q : ProbDist β} (hac : AbsCont J (prodProbDist P Q)) :
    kl2 (fstMarginal J) P + kl2 (sndMarginal J) Q ≤ kl2 J (prodProbDist P Q) := by
  have h1 : fstMarginal (prodProbDist P Q) = P := by
    ext a; unfold fstMarginal prodProbDist; dsimp only; rw [← Finset.mul_sum, Q.sum_one, mul_one]
  have h2 : sndMarginal (prodProbDist P Q) = Q := by
    ext b; unfold sndMarginal prodProbDist; dsimp only; rw [← Finset.sum_mul, P.sum_one, one_mul]
  have hac_snd : AbsCont (sndMarginal J) Q := h2 ▸ absCont_snd hac
  rw [kl2_cond_chain hac, h1]
  have hcond : ∑ a : α, (fstMarginal J).p a * kl2 (condSnd J a) (condSnd (prodProbDist P Q) a) =
      ∑ a : α, (fstMarginal J).p a * kl2 (condSnd J a) Q := by
    refine Finset.sum_congr rfl fun a _ => ?_
    rcases ((fstMarginal J).nonneg a).eq_or_lt with h0 | hpos
    · simp [← h0]
    · have hPa : 0 < P.p a := h1 ▸ absCont_fst hac a hpos
      congr 2; ext b; rw [condSnd_p_of_pos (prodProbDist P Q) (h1.symm ▸ hPa) b, h1]
      unfold prodProbDist; dsimp only; exact mul_div_cancel_left₀ _ (ne_of_gt hPa)
  rw [hcond, kl2_cond_expect_eq J Q hac_snd]; linarith [mutualInfo2_nonneg J]

private theorem kl2_map_inj {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (f : α → β) {P Q : ProbDist α}
    (hinj : ∀ a₁ a₂, (0 < P.p a₁ ∨ 0 < Q.p a₁) → (0 < P.p a₂ ∨ 0 < Q.p a₂) → f a₁ = f a₂ → a₁ = a₂) :
    kl2 (mapProbDist f P) (mapProbDist f Q) = kl2 P Q := by
  have hfib : ∀ a, 0 < P.p a → (mapProbDist f P).p (f a) = P.p a ∧ (mapProbDist f Q).p (f a) = Q.p a := by
    intro a ha
    have hne : ∀ a' : α, a' ≠ a → 0 < P.p a' ∨ 0 < Q.p a' → f a' ≠ f a :=
      fun a' hne ha' h => hne (hinj a' a ha' (Or.inl ha) h)
    constructor
    · refine (Finset.sum_eq_single_of_mem a (Finset.mem_univ a) fun a' _ hne' => ?_).trans (by simp)
      rcases (P.nonneg a').eq_or_lt with h0 | hpos
      · simp [← h0]
      · simp [hne a' hne' (Or.inl hpos)]
    · refine (Finset.sum_eq_single_of_mem a (Finset.mem_univ a) fun a' _ hne' => ?_).trans (by simp)
      rcases (Q.nonneg a').eq_or_lt with h0 | hpos
      · simp [← h0]
      · simp [hne a' hne' (Or.inr hpos)]
  unfold kl2
  rw [show (∑ b : β, if (mapProbDist f P).p b = 0 then 0 else
        (mapProbDist f P).p b * Real.logb 2 ((mapProbDist f P).p b / (mapProbDist f Q).p b)) =
      ∑ b ∈ Finset.univ.filter fun b => 0 < (mapProbDist f P).p b, if (mapProbDist f P).p b = 0 then 0 else
        (mapProbDist f P).p b * Real.logb 2 ((mapProbDist f P).p b / (mapProbDist f Q).p b) by
        symm; exact Finset.sum_subset (Finset.filter_subset _ _) fun b _ hb => by
          simp [le_antisymm (not_lt.mp (by simpa using hb)) ((mapProbDist f P).nonneg b)],
      show (∑ a : α, if P.p a = 0 then 0 else P.p a * Real.logb 2 (P.p a / Q.p a)) =
      ∑ a ∈ Finset.univ.filter fun a => 0 < P.p a, if P.p a = 0 then 0 else P.p a * Real.logb 2 (P.p a / Q.p a) by
        symm; exact Finset.sum_subset (Finset.filter_subset _ _) fun a _ ha => by
          simp [le_antisymm (not_lt.mp (by simpa using ha)) (P.nonneg a)]]
  symm; refine Finset.sum_bij (fun a _ => f a)
    (fun a ha => Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (hfib a (Finset.mem_filter.mp ha).2).1 ▸ (Finset.mem_filter.mp ha).2⟩)
    (fun a₁ h1 a₂ h2 heq =>
      hinj a₁ a₂ (Or.inl (Finset.mem_filter.mp h1).2) (Or.inl (Finset.mem_filter.mp h2).2) heq)
    (fun b hb => by
      have hpos := (Finset.mem_filter.mp hb).2; unfold mapProbDist at hpos; dsimp only at hpos
      obtain ⟨a, _, ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero (ne_of_gt hpos)
      have hfa : f a = b := by by_contra hn; simp [hn] at ha
      exact ⟨a, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, lt_of_le_of_ne (P.nonneg a) fun h0 => ha (by simp [← h0])⟩, hfa⟩)
    (fun a ha => by have hp := (Finset.mem_filter.mp ha).2; rw [(hfib a hp).1, (hfib a hp).2])

/-- Superadditivity of relative entropy to an i.i.d. product distribution (`JY12` Eq. 18). -/
theorem kl2_iid_superadd {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α] :
    ∀ (t : ℕ) (J : ProbDist (Fin t → α)) (P : ProbDist α), AbsCont J (iidProbDist t P) →
      ∑ i : Fin t, kl2 (mapProbDist (fun v => v i) J) P ≤ kl2 J (iidProbDist t P)
  | 0, J, P, hac => by simp [kl2_nonneg hac]
  | t + 1, J, P, hac => by
      classical
      let e : (Fin (t + 1) → α) ≃ α × (Fin t → α) :=
        ⟨fun v => (v 0, fun i => v i.succ), fun p => Fin.cons p.1 p.2,
         fun v => funext fun i => by refine Fin.cases rfl (fun _ => rfl) i,
         fun ⟨_, _⟩ => Prod.ext rfl (funext fun _ => rfl)⟩
      have hQeq : mapProbDist e (iidProbDist (t + 1) P) = prodProbDist P (iidProbDist t P) := by
        ext ⟨a, rest⟩; unfold mapProbDist prodProbDist iidProbDist; dsimp only
        refine (Finset.sum_eq_single_of_mem (Fin.cons a rest) (Finset.mem_univ _) fun v _ hne => ?_).trans
          (by simp [e, Fin.prod_univ_succ])
        simp [show e v ≠ (a, rest) from fun h => hne (e.injective (h.trans (e.apply_symm_apply _).symm))]
      have hac' : AbsCont (mapProbDist e J) (prodProbDist P (iidProbDist t P)) := hQeq ▸ absCont_map e hac
      have hsplit := kl2_prod_ge_add hac'
      rw [← hQeq, kl2_map_inj e (fun _ _ _ _ h => e.injective h)] at hsplit
      have h0 : fstMarginal (mapProbDist e J) = mapProbDist (fun v => v 0) J := fstMarginal_map_pair _ _ J
      have hrest : ∀ i : Fin t, mapProbDist (fun v : Fin t → α => v i) (sndMarginal (mapProbDist e J)) =
          mapProbDist (fun v : Fin (t + 1) → α => v i.succ) J := fun i => by
        change mapProbDist (fun v : Fin t → α => v i)
          (sndMarginal (mapProbDist (fun v : Fin (t + 1) → α => (v 0, fun k => v k.succ)) J)) = _
        rw [sndMarginal_map_pair _ _ J, mapProbDist_comp_eq]; rfl
      have hsnd_Q : sndMarginal (prodProbDist P (iidProbDist t P)) = iidProbDist t P := by
        ext r; unfold sndMarginal prodProbDist; dsimp only; rw [← Finset.sum_mul, P.sum_one, one_mul]
      have hih := kl2_iid_superadd t (sndMarginal (mapProbDist e J)) P (hsnd_Q ▸ absCont_snd hac')
      rw [Fin.sum_univ_succ, ← h0]; simp_rw [← hrest]; linarith

private theorem condEntropy2_le_logb2_card {α β : Type*} [Fintype α] [Fintype β] (J : ProbDist (α × β)) :
    condEntropy2 J ≤ Real.logb 2 (Fintype.card α) := by
  linarith [mutualInfo2_eq_entropy2_sub_condEntropy2 J, mutualInfo2_nonneg J, entropy2_le_logb2_card (fstMarginal J)]

private theorem condEntropy2_le_of_map {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ] (J : ProbDist (α × β)) (f : β → γ) :
    condEntropy2 J ≤ condEntropy2 (mapProbDist (fun p => (p.1, f p.2)) J) := by
  let Jf := mapProbDist (fun p => (p.1, f p.2)) J
  have hJf_p : ∀ a c, Jf.p (a, c) = ∑ b : β, if f b = c then J.p (a, b) else 0 := fun a c => by
    unfold Jf mapProbDist; dsimp only; rw [Fintype.sum_prod_type]
    exact (Finset.sum_eq_single_of_mem a (Finset.mem_univ a) fun _ _ hne =>
      Finset.sum_eq_zero fun _ _ => by simp [Prod.ext_iff, hne]).trans
      (Finset.sum_congr rfl fun _ _ => by simp [Prod.ext_iff])
  have hsnd_f : ∀ c, (sndMarginal Jf).p c = ∑ b : β, if f b = c then (sndMarginal J).p b else 0 := fun c => by
    unfold sndMarginal; simp_rw [hJf_p]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun b _ => by by_cases h : f b = c <;> simp [h]
  let Qp : ProbDist (α × β) :=
    ⟨fun p => if (sndMarginal Jf).p (f p.2) = 0 then 0
        else (sndMarginal J).p p.2 * (Jf.p (p.1, f p.2) / (sndMarginal Jf).p (f p.2)),
     fun p => by
       split_ifs
       · exact le_rfl
       · exact mul_nonneg ((sndMarginal J).nonneg _) (div_nonneg (Jf.nonneg _) ((sndMarginal Jf).nonneg _)),
     by
       rw [Fintype.sum_prod_type, Finset.sum_comm]
       calc ∑ b : β, ∑ a : α, (if (sndMarginal Jf).p (f b) = 0 then 0 else
              (sndMarginal J).p b * (Jf.p (a, f b) / (sndMarginal Jf).p (f b)))
           = ∑ b : β, (sndMarginal J).p b := Finset.sum_congr rfl fun b _ => by
               by_cases h0 : (sndMarginal Jf).p (f b) = 0
               · simp only [h0, ↓reduceIte, Finset.sum_const_zero]
                 have hb0 : (sndMarginal J).p b ≤ (sndMarginal Jf).p (f b) := by
                   rw [hsnd_f]; exact (Finset.single_le_sum (f := fun b' =>
                     if f b' = f b then (sndMarginal J).p b' else 0)
                     (fun b' _ => by split_ifs; exact (sndMarginal J).nonneg b'; exact le_rfl)
                     (Finset.mem_univ b)).trans_eq' (by simp)
                 exact (le_antisymm (hb0.trans h0.le) ((sndMarginal J).nonneg b)).symm
               · simp only [h0, ↓reduceIte, ← Finset.mul_sum, ← Finset.sum_div]
                 change (sndMarginal J).p b * ((sndMarginal Jf).p (f b) / (sndMarginal Jf).p (f b)) = _
                 rw [div_self h0, mul_one]
         _ = 1 := (sndMarginal J).sum_one⟩
  have hac : AbsCont J Qp := fun ⟨a, b⟩ hJ => by
    have hb : 0 < (sndMarginal J).p b := lt_of_lt_of_le hJ (le_sndMarginal J a b)
    have hJf_pos : 0 < Jf.p (a, f b) := by
      rw [hJf_p]; exact lt_of_lt_of_le hJ ((Finset.single_le_sum (f := fun b' =>
        if f b' = f b then J.p (a, b') else 0) (fun b' _ => by split_ifs; exact J.nonneg _; exact le_rfl)
        (Finset.mem_univ b)).trans_eq' (by simp))
    have hfb : 0 < (sndMarginal Jf).p (f b) := lt_of_lt_of_le hJf_pos (le_sndMarginal Jf a (f b))
    unfold Qp; dsimp only; simp only [ne_of_gt hfb, ↓reduceIte]; positivity
  have hdiff : condEntropy2 Jf - condEntropy2 J = kl2 J Qp := by
    unfold condEntropy2 kl2; rw [Fintype.sum_prod_type]
    have hL : (∑ a : α, ∑ c : γ, -(Jf.p (a, c) * Real.logb 2 (Jf.p (a, c) / (sndMarginal Jf).p c))) =
        ∑ a : α, ∑ b : β, if J.p (a, b) = 0 then 0 else
          -(J.p (a, b) * Real.logb 2 (Jf.p (a, f b) / (sndMarginal Jf).p (f b))) := by
      refine Finset.sum_congr rfl fun a _ => ?_
      refine (Finset.sum_congr rfl fun c _ => by
        rw [show -(Jf.p (a, c) * Real.logb 2 (Jf.p (a, c) / (sndMarginal Jf).p c)) =
          -((∑ b, if f b = c then J.p (a, b) else 0) * Real.logb 2 (Jf.p (a, c) / (sndMarginal Jf).p c)) by
            rw [hJf_p a c], Finset.sum_mul, ← Finset.sum_neg_distrib]).trans ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b _ => ?_
      exact (Finset.sum_eq_single_of_mem (f b) (Finset.mem_univ _) fun _ _ hne => by simp [hne.symm]).trans
        (by by_cases h0 : J.p (a, b) = 0 <;> simp [h0])
    rw [hL, ← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun b _ => ?_
    rcases (J.nonneg (a, b)).eq_or_lt with h0 | hJ
    · simp [← h0]
    · have hb : 0 < (sndMarginal J).p b := lt_of_lt_of_le hJ (le_sndMarginal J a b)
      have hJf_pos : 0 < Jf.p (a, f b) := by
        rw [hJf_p]; exact lt_of_lt_of_le hJ ((Finset.single_le_sum (f := fun b' =>
          if f b' = f b then J.p (a, b') else 0) (fun b' _ => by split_ifs; exact J.nonneg _; exact le_rfl)
          (Finset.mem_univ b)).trans_eq' (by simp))
      have hfb : 0 < (sndMarginal Jf).p (f b) := lt_of_lt_of_le hJf_pos (le_sndMarginal Jf a (f b))
      dsimp only [Qp]; simp only [ne_of_gt hJ, ne_of_gt hfb, ↓reduceIte]
      have hrat : J.p (a, b) / ((sndMarginal J).p b * (Jf.p (a, f b) / (sndMarginal Jf).p (f b))) =
          (J.p (a, b) / (sndMarginal J).p b) / (Jf.p (a, f b) / (sndMarginal Jf).p (f b)) := by
        field_simp [ne_of_gt hb, ne_of_gt hfb]
      rw [hrat, show Real.logb 2 ((J.p (a, b) / (sndMarginal J).p b) / (Jf.p (a, f b) / (sndMarginal Jf).p (f b))) =
        Real.logb 2 (J.p (a, b) / (sndMarginal J).p b) - Real.logb 2 (Jf.p (a, f b) / (sndMarginal Jf).p (f b)) from
        Real.logb_div (by positivity) (by positivity)]; ring
  linarith [kl2_nonneg hac]

-- Three compact `ω`-pointwise pushforward identities collapsing `Claim 8` cleanly.
private theorem sum_map_eq_sum_omega {Ω α : Type*} [Fintype Ω] [Fintype α] [DecidableEq α]
    (P : ProbDist Ω) (f : Ω → α) (g : α → ℝ) :
    (∑ a : α, (mapProbDist f P).p a * g a) = ∑ ω : Ω, if P.p ω = 0 then 0 else P.p ω * g (f ω) := by
  unfold mapProbDist; simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ω _ => ?_
  refine (Finset.sum_eq_single_of_mem (f ω) (Finset.mem_univ _) fun _ _ hne => by simp [hne.symm]).trans ?_
  by_cases h0 : P.p ω = 0 <;> simp [h0]

private theorem kl2_map_eq_sum_omega {Ω α : Type*} [Fintype Ω] [Fintype α] [DecidableEq α]
    (P Q : ProbDist Ω) (f : Ω → α) :
    kl2 (mapProbDist f P) (mapProbDist f Q) =
      ∑ ω : Ω, if P.p ω = 0 then 0 else
        P.p ω * Real.logb 2 ((mapProbDist f P).p (f ω) / (mapProbDist f Q).p (f ω)) := by
  have h : kl2 (mapProbDist f P) (mapProbDist f Q) =
      ∑ a : α, (mapProbDist f P).p a * Real.logb 2 ((mapProbDist f P).p a / (mapProbDist f Q).p a) :=
    Finset.sum_congr rfl fun a _ => by by_cases h0 : (mapProbDist f P).p a = 0 <;> simp [h0]
  rw [h, sum_map_eq_sum_omega]

private theorem condEntropy2_map_eq_sum_omega_base {Ω α β : Type*} [Fintype Ω] [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (P : ProbDist Ω) (f : Ω → α) (g : Ω → β) :
    condEntropy2 (mapProbDist (fun ω => (f ω, g ω)) P) =
      ∑ ω : Ω, if P.p ω = 0 then 0 else
        -(P.p ω * Real.logb 2 ((mapProbDist (fun ω => (f ω, g ω)) P).p (f ω, g ω) /
          (mapProbDist g P).p (g ω))) := by
  unfold condEntropy2; rw [sndMarginal_map_pair _ _ P]
  have hsp : (∑ a : α, ∑ b : β, -((mapProbDist (fun ω => (f ω, g ω)) P).p (a, b) *
      Real.logb 2 ((mapProbDist (fun ω => (f ω, g ω)) P).p (a, b) / (mapProbDist g P).p b))) =
      ∑ ab : α × β, -((mapProbDist (fun ω => (f ω, g ω)) P).p ab *
        Real.logb 2 ((mapProbDist (fun ω => (f ω, g ω)) P).p ab / (mapProbDist g P).p ab.2)) :=
    (Fintype.sum_prod_type fun ab : α × β => -((mapProbDist (fun ω => (f ω, g ω)) P).p ab *
      Real.logb 2 ((mapProbDist (fun ω => (f ω, g ω)) P).p ab / (mapProbDist g P).p ab.2))).symm
  rw [hsp]
  have h : (∑ ab : α × β, -((mapProbDist (fun ω => (f ω, g ω)) P).p ab *
      Real.logb 2 ((mapProbDist (fun ω => (f ω, g ω)) P).p ab / (mapProbDist g P).p ab.2))) =
      ∑ ab : α × β, (mapProbDist (fun ω => (f ω, g ω)) P).p ab *
        (-Real.logb 2 ((mapProbDist (fun ω => (f ω, g ω)) P).p ab / (mapProbDist g P).p ab.2)) :=
    Finset.sum_congr rfl fun _ _ => by ring
  rw [h, sum_map_eq_sum_omega]; exact Finset.sum_congr rfl fun ω _ => by split_ifs <;> ring

private theorem condEntropy2_map_eq_sum_omega {Ω α β : Type*} [Fintype Ω] [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] {dAB : DecidableEq (α × β)}
    (P : ProbDist Ω) (f : Ω → α) (g : Ω → β) :
    condEntropy2 (@mapProbDist Ω (α × β) _ _ dAB (fun ω => (f ω, g ω)) P) =
      ∑ ω : Ω, if P.p ω = 0 then 0 else
        -(P.p ω * Real.logb 2 ((@mapProbDist Ω (α × β) _ _ dAB (fun ω => (f ω, g ω)) P).p (f ω, g ω) /
          (mapProbDist g P).p (g ω))) := by
  rw [@mapProbDist_congr_dec Ω (α × β) _ _ dAB instDecidableEqProd]
  exact condEntropy2_map_eq_sum_omega_base P f g

private theorem condKL_ratio_eq_sum_omega_base {Ω α β γ : Type*} [Fintype Ω] [Fintype α] [Fintype β] [Fintype γ]
    [Nonempty β] [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (P : ProbDist Ω) (fA : Ω → α) (fB : Ω → β) (fC : Ω → γ) (proj : α → γ) (hproj : ∀ ω, proj (fA ω) = fC ω) :
    (∑ a : α, (mapProbDist fA P).p a *
      kl2 (condSnd (mapProbDist (fun ω => (fA ω, fB ω)) P) a)
          (condSnd (mapProbDist (fun ω => (fC ω, fB ω)) P) (proj a))) =
    ∑ ω : Ω, if P.p ω = 0 then 0 else P.p ω * Real.logb 2
      (((mapProbDist (fun ω => (fA ω, fB ω)) P).p (fA ω, fB ω) / (mapProbDist fA P).p (fA ω)) /
       ((mapProbDist (fun ω => (fC ω, fB ω)) P).p (fC ω, fB ω) / (mapProbDist fC P).p (fC ω))) := by
  have hfAB := fstMarginal_map_pair fA fB P; have hfCB := fstMarginal_map_pair fC fB P
  have h1 : (∑ a : α, (mapProbDist fA P).p a *
      kl2 (condSnd (mapProbDist (fun ω => (fA ω, fB ω)) P) a)
          (condSnd (mapProbDist (fun ω => (fC ω, fB ω)) P) (proj a))) =
      ∑ ab : α × β, (mapProbDist (fun ω => (fA ω, fB ω)) P).p ab * Real.logb 2
        (((mapProbDist (fun ω => (fA ω, fB ω)) P).p ab / (mapProbDist fA P).p ab.1) /
         ((mapProbDist (fun ω => (fC ω, fB ω)) P).p (proj ab.1, ab.2) / (mapProbDist fC P).p (proj ab.1))) := by
    rw [Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun a _ => ?_
    rcases ((mapProbDist fA P).nonneg a).eq_or_lt with h0 | ha
    · have hab0 : ∀ b, (mapProbDist (fun ω => (fA ω, fB ω)) P).p (a, b) = 0 := fun b =>
        le_antisymm ((le_fstMarginal _ a b).trans (hfAB ▸ h0.symm.le)) (ProbDist.nonneg _ _)
      simp [← h0, hab0]
    · have hc : 0 < (mapProbDist fC P).p (proj a) := by
        obtain ⟨ω, _, hω⟩ := Finset.exists_ne_zero_of_sum_ne_zero (ne_of_gt ha)
        have hfa : fA ω = a := by by_contra hn; simp [hn] at hω
        rw [← hfa, hproj ω]
        exact mapProbDist_apply_pos fC P (lt_of_le_of_ne (P.nonneg ω) fun h0 => hω (by simp [← h0]))
      unfold kl2; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => ?_
      rw [condSnd_p_of_pos _ (hfAB ▸ ha) b, condSnd_p_of_pos _ (hfCB ▸ hc) b, hfAB, hfCB]
      rcases ((mapProbDist (fun ω => (fA ω, fB ω)) P).nonneg (a, b)).eq_or_lt with h0 | hab
      · simp [← h0]
      · have hne : (mapProbDist (fun ω => (fA ω, fB ω)) P).p (a, b) / (mapProbDist fA P).p a ≠ 0 := by positivity
        simp only [hne, ↓reduceIte]; field_simp [ne_of_gt ha]
  rw [h1, sum_map_eq_sum_omega]; exact Finset.sum_congr rfl fun ω _ => by simp [hproj ω]

private theorem condKL_ratio_eq_sum_omega {Ω α β γ : Type*} [Fintype Ω] [Fintype α] [Fintype β] [Fintype γ]
    [Nonempty β] [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    {dAB : DecidableEq (α × β)} {dCB : DecidableEq (γ × β)}
    (P : ProbDist Ω) (fA : Ω → α) (fB : Ω → β) (fC : Ω → γ) (proj : α → γ) (hproj : ∀ ω, proj (fA ω) = fC ω) :
    (∑ a : α, (mapProbDist fA P).p a *
      kl2 (condSnd (@mapProbDist Ω (α × β) _ _ dAB (fun ω => (fA ω, fB ω)) P) a)
          (condSnd (@mapProbDist Ω (γ × β) _ _ dCB (fun ω => (fC ω, fB ω)) P) (proj a))) =
    ∑ ω : Ω, if P.p ω = 0 then 0 else P.p ω * Real.logb 2
      (((@mapProbDist Ω (α × β) _ _ dAB (fun ω => (fA ω, fB ω)) P).p (fA ω, fB ω) /
          (mapProbDist fA P).p (fA ω)) /
       ((@mapProbDist Ω (γ × β) _ _ dCB (fun ω => (fC ω, fB ω)) P).p (fC ω, fB ω) /
          (mapProbDist fC P).p (fC ω))) := by
  rw [@mapProbDist_congr_dec Ω (α × β) _ _ dAB instDecidableEqProd,
    @mapProbDist_congr_dec Ω (γ × β) _ _ dCB instDecidableEqProd]
  exact condKL_ratio_eq_sum_omega_base P fA fB fC proj hproj

end GeneralSmoothRectSDPT

section DirectProductClaims
open Classical

private theorem iid_coord_marg {α : Type*} [Fintype α] [DecidableEq α] {t : ℕ} (Q0 : ProbDist α) (i : Fin t) :
    mapProbDist (fun ω : Fin t → α => ω i) (iidProbDist t Q0) = Q0 := by
  ext q; unfold mapProbDist iidProbDist; dsimp only
  let eI : α × ({ l : Fin t // l ≠ i } → α) ≃ (Fin t → α) :=
    ⟨fun p l => if h : l = i then p.1 else p.2 ⟨l, h⟩, fun ω => (ω i, fun l => ω l.1),
     fun ⟨_, _⟩ => Prod.ext (by simp) (funext fun ⟨l, hl⟩ => by simp [hl]),
     fun _ => funext fun l => by dsimp only; split_ifs with h; exact h ▸ rfl; rfl⟩
  rw [← Equiv.sum_comp eI, Fintype.sum_prod_type]
  refine (Finset.sum_eq_single_of_mem q (Finset.mem_univ q) fun _ _ hne =>
    Finset.sum_eq_zero fun _ _ => by simp [eI, hne]).trans ?_
  have hfac : ∀ g : { l : Fin t // l ≠ i } → α,
      (∏ l : Fin t, Q0.p (if h : l = i then q else g ⟨l, h⟩)) = Q0.p q * ∏ l : { l : Fin t // l ≠ i }, Q0.p (g l) :=
    fun g => by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]; simp only [↓reduceDIte]; congr 1
      exact (prod_erase_eq_subtype i _).trans (Finset.prod_congr rfl fun l _ => by simp [l.2])
  have hsum : (∑ g : { l : Fin t // l ≠ i } → α, if eI (q, g) i = q then ∏ l : Fin t, Q0.p (eI (q, g) l) else 0) =
      ∑ g : { l : Fin t // l ≠ i } → α, Q0.p q * ∏ l : { l : Fin t // l ≠ i }, Q0.p (g l) :=
    Finset.sum_congr rfl fun g _ => by
      change (if (if h : i = i then q else g ⟨i, h⟩) = q then ∏ l : Fin t, Q0.p (if h : l = i then q else g ⟨l,
          h⟩) else 0) = _
      rw [dite_eq_left_iff.mpr fun hn => absurd rfl hn, ite_eq_left_iff.mpr fun hn => absurd rfl hn]; exact hfac g
  rw [hsum, ← Finset.mul_sum, ← Fintype.prod_sum, Q0.sum_one, Finset.prod_const_one, mul_one]

private theorem iid_coord_xy_marg {X Y : Type} [Fintype X] [Fintype Y] {t : ℕ} (μ : ProbDist (X × Y)) (i : Fin t) :
    mapProbDist (fun ω : Fin t → (X × Y) × Bool => (ω i).1) (iidProbDist t (prodProbDist μ (unifProbDist Bool))) =
        μ := by
  rw [show (fun ω : Fin t → (X × Y) × Bool => (ω i).1) = Prod.fst ∘ (fun ω => ω i) from rfl,
    ← mapProbDist_comp_eq, iid_coord_marg (prodProbDist μ (unifProbDist Bool)) i]
  ext xy; unfold mapProbDist prodProbDist unifProbDist; dsimp only; rw [Fintype.sum_prod_type]
  refine (Finset.sum_eq_single_of_mem xy (Finset.mem_univ xy) fun _ _ hne =>
    Finset.sum_eq_zero fun _ _ => by simp [hne]).trans ?_
  simp only [↓reduceIte, Fintype.sum_bool, Fintype.card_bool, Nat.cast_ofNat]; ring

/-- Uniform side-information type `SideInfo X Y t` encoding `(U_{-i}, XY_{C ∪ <i})`
with zero dependent types for `JY12` Claims 7–8. -/
abbrev SideInfo (X Y : Type) (t : ℕ) := Fin t → Option (X ⊕ Y) × Option (X × Y)

private def mkU {X Y : Type} (p : (X × Y) × Bool) : X ⊕ Y :=
  if p.2 then Sum.inr p.1.2 else Sum.inl p.1.1

private def mkSideR {X Y : Type} {t : ℕ} (C : Finset (Fin t)) (i : Fin t)
    (ω : Fin t → (X × Y) × Bool) : SideInfo X Y t := fun l =>
  if l = i then (none, none) else (some (mkU (ω l)), if l ∈ C ∨ l < i then some (ω l).1 else none)

private def mkPrefixS {X Y : Type} {t : ℕ} (C : Finset (Fin t)) (k : ℕ)
    (ω : Fin t → (X × Y) × Bool) : SideInfo X Y t := fun l =>
  (some (mkU (ω l)), if l ∈ C ∨ l.1 < k then some (ω l).1 else none)

private noncomputable def condEvDist {Ω : Type*} [Fintype Ω] (Q : ProbDist Ω) (E : Ω → Prop)
    (hpos : 0 < evProb Q E) : ProbDist Ω := by
  classical
  exact ⟨fun ω => if E ω then Q.p ω / evProb Q E else 0,
    fun ω => by split_ifs; exact div_nonneg (Q.nonneg ω) hpos.le; exact le_rfl,
    by
      have h : (∑ ω, if E ω then Q.p ω / evProb Q E else 0) = evProb Q E / evProb Q E := by
        rw [evProb_eq_probEvent]; unfold probEvent; rw [Finset.sum_div]
        exact Finset.sum_congr rfl fun ω _ => by by_cases hE : E ω <;> simp [hE]
      rw [h]; exact div_self (ne_of_gt hpos)⟩

private noncomputable def leafIdxOf {X Y Z : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (π : DetCommProtocol X Y Z) (xy : X × Y) : Fin (detCommLeaves π (rectUniv X Y)).length :=
  ((detCommLeaves_existsUnique π (rectUniv X Y)).1 xy ⟨Finset.mem_univ _, Finset.mem_univ _⟩).choose

/-- **`JY12` Claim 7 (Sub-Normalized Embedding on Deterministic Protocol Leaves):**
Constructs a `SubnormData` whose `jointXYM` matches `((X_j¹, Y_j¹), (R_j¹, M¹))` under `P1`. -/
theorem jy12_claim7_subnorm_embed {X Y Z : Type} [Fintype X] [Fintype Y]
    {t : ℕ} (R : X → Y → Z → Prop) (μ : ProbDist (X × Y))
    (π : DetCommProtocol (Fin t → X) (Fin t → Y) (Fin t → Z))
    (C : Finset (Fin t)) (j : Fin t) (hjC : j ∉ C)
    (hTpos : 0 < evProb (iidProbDist t (prodProbDist μ (unifProbDist Bool)))
      (fun ω => ∀ i ∈ C, R (ω i).1.1 (ω i).1.2 (π.eval (fun l => (ω l).1.1) (fun l => (ω l).1.2) i))) :
    let Q := iidProbDist t (prodProbDist μ (unifProbDist Bool))
    let Tev : (Fin t → (X × Y) × Bool) → Prop := fun ω =>
      ∀ i ∈ C, R (ω i).1.1 (ω i).1.2 (π.eval (fun l => (ω l).1.1) (fun l => (ω l).1.2) i)
    ∃ D : SubnormData X Y (SideInfo X Y t × Fin (detCommLeaves π (rectUniv _ _)).length),
      D.p = μ ∧ D.q = evProb Q Tev ∧
      D.jointXYM = mapProbDist (fun ω =>
        ((ω j).1, (mkSideR C j ω, leafIdxOf π (fun l => (ω l).1.1, fun l => (ω l).1.2))))
        (condEvDist Q Tev hTpos) := by
  let L := detCommLeaves π (rectUniv (Fin t → X) (Fin t → Y))
  let Q := iidProbDist t (prodProbDist μ (unifProbDist Bool))
  let Tev : (Fin t → (X × Y) × Bool) → Prop := fun ω =>
    ∀ i ∈ C, R (ω i).1.1 (ω i).1.2 (π.eval (fun l => (ω l).1.1) (fun l => (ω l).1.2) i)
  set pT := evProb Q Tev; let P1 := condEvDist Q Tev hTpos
  have huniq := detCommLeaves_existsUnique π (rectUniv (Fin t → X) (Fin t → Y))
  let leafIdx : (Fin t → (X × Y) × Bool) → Fin L.length := fun ω =>
    leafIdxOf π (fun l => (ω l).1.1, fun l => (ω l).1.2)
  have hleaf_iff : ∀ ω (m : Fin L.length), leafIdx ω = m ↔
      (fun l => (ω l).1.1) ∈ (L.get m).1.1 ∧ (fun l => (ω l).1.2) ∈ (L.get m).1.2 := fun ω m => by
    have hsp := (huniq.1 (fun l => (ω l).1.1, fun l => (ω l).1.2) ⟨Finset.mem_univ _, Finset.mem_univ _⟩).choose_spec
    exact ⟨fun heq => heq ▸ hsp.1, fun hmem => (hsp.2 m hmem).symm⟩
  have hleaf_out : ∀ ω, (L.get (leafIdx ω)).2 = π.eval (fun l => (ω l).1.1) (fun l => (ω l).1.2) :=
    fun ω => huniq.2 (leafIdx ω) _ (huniq.1 _ ⟨Finset.mem_univ _, Finset.mem_univ _⟩).choose_spec.1
  let fx : Fin t → Option (X ⊕ Y) × Option (X × Y) → X → ℝ := fun l s x =>
    match s with
    | (some (Sum.inl x0), _) => if x = x0 then 1 else 0
    | (some (Sum.inr y0), opt) =>
        if l ∈ C ∨ l < j then match opt with
          | some (x0, y1) => if x = x0 ∧ y1 = y0 then μ.p (x0, y0) else 0 | none => 0
        else match opt with | none => μ.p (x, y0) | some _ => 0
    | (none, _) => 0
  let gy : Fin t → Option (X ⊕ Y) × Option (X × Y) → Y → ℝ := fun l s y =>
    match s with
    | (some (Sum.inl x0), opt) =>
        if l ∈ C ∨ l < j then match opt with
          | some (x1, y0) => if x1 = x0 ∧ y = y0 then μ.p (x0, y0) else 0 | none => 0
        else match opt with | none => μ.p (x0, y) | some _ => 0
    | (some (Sum.inr y0), _) => if y = y0 then 1 else 0
    | (none, _) => 0
  let validSide : SideInfo X Y t → Fin L.length → Prop := fun r m =>
    r j = (none, none) ∧ ∀ i ∈ C, ∃ xy, (r i).2 = some xy ∧ R xy.1 xy.2 ((L.get m).2 i)
  let ux : X → (SideInfo X Y t × Fin L.length) → ℝ := fun xj rm =>
    if validSide rm.1 rm.2 then ((2 : ℝ) ^ (t - 1))⁻¹ * ∑ x : Fin t → X,
      if x j = xj ∧ x ∈ (L.get rm.2).1.1 then ∏ l ∈ Finset.univ.erase j, fx l (rm.1 l) (x l) else 0
    else 0
  let uy : Y → (SideInfo X Y t × Fin L.length) → ℝ := fun yj rm =>
    if validSide rm.1 rm.2 then ∑ y : Fin t → Y,
      if y j = yj ∧ y ∈ (L.get rm.2).1.2 then ∏ l ∈ Finset.univ.erase j, gy l (rm.1 l) (y l) else 0
    else 0
  have hfx_nn : ∀ l s x, 0 ≤ fx l s x := fun l ⟨u, o⟩ x => by
    cases u with
    | none => exact le_rfl
    | some u => cases u with
      | inl _ => dsimp only [fx]; split_ifs <;> norm_num
      | inr _ =>
          cases o with
          | none => dsimp only [fx]; split_ifs; exact le_rfl; exact μ.nonneg _
          | some _ => dsimp only [fx]; split_ifs; exact μ.nonneg _; exact le_rfl; exact le_rfl
  have hgy_nn : ∀ l s y, 0 ≤ gy l s y := fun l ⟨u, o⟩ y => by
    cases u with
    | none => exact le_rfl
    | some u => cases u with
      | inr _ => dsimp only [gy]; split_ifs <;> norm_num
      | inl _ =>
          cases o with
          | none => dsimp only [gy]; split_ifs; exact le_rfl; exact μ.nonneg _
          | some _ => dsimp only [gy]; split_ifs; exact μ.nonneg _; exact le_rfl; exact le_rfl
  have hfx_sum_le : ∀ l s, ∑ x : X, fx l s x ≤ 1 := fun l ⟨u, o⟩ => by
    cases u with
    | none => simp [fx]
    | some u => cases u with
      | inl _ => simp [fx]
      | inr y0 => cases o with
        | none =>
            dsimp only [fx]; split_ifs
            · simp
            · exact (le_of_eq (rfl : (∑ x : X, μ.p (x, y0)) = (sndMarginal μ).p y0)).trans ((sndMarginal μ).le_one y0)
        | some p =>
            dsimp only [fx]; split_ifs
            · by_cases hy : p.2 = y0
              · simp only [hy, and_true]; rw [Finset.sum_ite_eq' Finset.univ p.1]; simp [μ.le_one]
              · simp [hy]
            · simp
  have hgy_sum_le : ∀ l s, ∑ y : Y, gy l s y ≤ 1 := fun l ⟨u, o⟩ => by
    cases u with
    | none => simp [gy]
    | some u => cases u with
      | inr _ => simp [gy]
      | inl x0 => cases o with
        | none =>
            dsimp only [gy]; split_ifs
            · simp
            · exact (le_of_eq (rfl : (∑ y : Y, μ.p (x0, y)) = (fstMarginal μ).p x0)).trans ((fstMarginal μ).le_one x0)
        | some p =>
            dsimp only [gy]; split_ifs
            · by_cases hx : p.1 = x0
              · simp only [hx, true_and]; rw [Finset.sum_ite_eq' Finset.univ p.2]; simp [μ.le_one]
              · simp [hx]
            · simp
  have hprod_le : ∀ {α : Type} [Fintype α] (w : Fin t → α → ℝ), (∀ l a, 0 ≤ w l a) →
      (∀ l, ∑ a : α, w l a ≤ 1) → ∀ (a0 : α) (S : Finset (Fin t → α)),
      (∑ v : Fin t → α, if v j = a0 ∧ v ∈ S then ∏ l ∈ Finset.univ.erase j, w l (v l) else 0) ≤ 1 := by
    intro α _ w hnn hsum a0 S
    calc (∑ v : Fin t → α, if v j = a0 ∧ v ∈ S then ∏ l ∈ Finset.univ.erase j, w l (v l) else 0)
        ≤ ∑ v : Fin t → α, if v j = a0 then ∏ l ∈ Finset.univ.erase j, w l (v l) else 0 :=
          Finset.sum_le_sum fun v _ => by
            by_cases h1 : v j = a0 <;> by_cases h2 : v ∈ S <;>
              simp [h1, h2, Finset.prod_nonneg fun l _ => hnn l (v l)]
      _ = ∏ l ∈ Finset.univ.erase j, ∑ a : α, w l a := by
          let F := Finset.univ.filter fun v : Fin t → α => v j = a0
          let e : ({ l : Fin t // l ≠ j } → α) ≃ { v : Fin t → α // v ∈ F } :=
            ⟨fun g => ⟨fun l => if h : l = j then a0 else g ⟨l, h⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩⟩,
             fun v ⟨l, _⟩ => v.1 l, fun g => funext fun ⟨l, hl⟩ => by simp [hl],
             fun v => Subtype.ext (funext fun l => by
               dsimp only; split_ifs with h
               · exact h ▸ (Finset.mem_filter.mp v.2).2.symm
               · rfl)⟩
          rw [← Finset.sum_filter, ← Finset.sum_coe_sort F, ← Equiv.sum_comp e]
          have h1 : (∑ g : { l : Fin t // l ≠ j } → α, ∏ l ∈ Finset.univ.erase j, w l ((e g).1 l)) =
              ∑ g : { l : Fin t // l ≠ j } → α, ∏ l : { l : Fin t // l ≠ j }, w l.1 (g l) :=
            Finset.sum_congr rfl fun g _ => (prod_erase_eq_subtype j _).trans
              (Finset.prod_congr rfl fun l _ => by simp [e, l.2])
          rw [h1, ← Fintype.prod_sum, ← prod_erase_eq_subtype j (fun l => ∑ a : α, w l a)]
      _ ≤ 1 := by
          have hple : ∀ s : Finset (Fin t), (∏ l ∈ s, ∑ a : α, w l a) ≤ 1 := fun s => Finset.induction_on s (by simp)
            fun a s ha ih => by
              rw [Finset.prod_insert ha]
              nlinarith [hsum a, Finset.sum_nonneg (s := Finset.univ) fun x _ => hnn a x,
                Finset.prod_nonneg (s := s) fun l _ => Finset.sum_nonneg (s := Finset.univ) fun x _ => hnn l x]
          exact hple _
  have hux_b : ∀ xj rm, 0 ≤ ux xj rm ∧ ux xj rm ≤ 1 := fun xj rm => by
    unfold ux; split_ifs
    · have hs_nn : 0 ≤ ∑ x : Fin t → X, if x j = xj ∧ x ∈ (L.get rm.2).1.1 then
          ∏ l ∈ Finset.univ.erase j, fx l (rm.1 l) (x l) else 0 :=
        Finset.sum_nonneg fun _ _ => by split_ifs; exact Finset.prod_nonneg fun l _ => hfx_nn l _ _; exact le_rfl
      have h1 := hprod_le (fun l => fx l (rm.1 l)) (fun l => hfx_nn l _) (fun l => hfx_sum_le l _) xj (L.get rm.2).1.1
      have h2 : ((2 : ℝ) ^ (t - 1))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
      exact ⟨mul_nonneg (by positivity) hs_nn, by nlinarith⟩
    · norm_num
  have huy_b : ∀ yj rm, 0 ≤ uy yj rm ∧ uy yj rm ≤ 1 := fun yj rm => by
    unfold uy; split_ifs
    · exact ⟨Finset.sum_nonneg fun _ _ => by split_ifs; exact Finset.prod_nonneg fun l _ => hgy_nn l _ _; exact le_rfl,
        hprod_le (fun l => gy l (rm.1 l)) (fun l => hgy_nn l _) (fun l => hgy_sum_le l _) yj (L.get rm.2).1.2⟩
    · norm_num
  have hcoord : ∀ l (s : Option (X ⊕ Y) × Option (X × Y)) (x : X) (y : Y),
      fx l s x * gy l s y = ∑ d : Bool,
        if (some (mkU ((x, y), d)), if l ∈ C ∨ l < j then some (x, y) else none) = s
        then μ.p (x, y) else 0 := fun l ⟨u, o⟩ x y => by
    simp only [Fintype.sum_bool, mkU, ↓reduceIte, Prod.mk.injEq]
    cases u with
    | none => simp [fx, gy]
    | some u => cases u with
      | inl x0 => cases o with
        | none =>
            dsimp only [fx, gy]; by_cases hC : l ∈ C ∨ l < j
            · simp [hC]
            · by_cases hx : x = x0 <;> simp [hC, hx]
        | some p =>
            dsimp only [fx, gy]; by_cases hC : l ∈ C ∨ l < j
            · by_cases hx : x = x0 <;> by_cases hp : (x, y) = p
              · rcases p with ⟨px, py⟩; cases hp; simp [hC, hx]
              · rcases p with ⟨px, py⟩
                by_cases h1 : px = x0 ∧ y = py
                · exact absurd (Prod.ext (hx.trans h1.1.symm) h1.2) hp
                · simp [hC, hx, h1, show (x0, y) ≠ (px, py) from hx ▸ hp]
              · simp [hC, hx]
              · simp [hC, hx]
            · simp [hC]
      | inr y0 => cases o with
        | none =>
            dsimp only [fx, gy]; by_cases hC : l ∈ C ∨ l < j
            · simp [hC]
            · by_cases hy : y = y0 <;> simp [hC, hy]
        | some p =>
            dsimp only [fx, gy]; by_cases hC : l ∈ C ∨ l < j
            · by_cases hy : y = y0 <;> by_cases hp : (x, y) = p
              · rcases p with ⟨px, py⟩; cases hp; simp [hC, hy]
              · rcases p with ⟨px, py⟩
                by_cases h1 : x = px ∧ py = y0
                · exact absurd (Prod.ext h1.1 (hy.trans h1.2.symm)) hp
                · simp [hC, hy, h1, show (x, y0) ≠ (px, py) from hy ▸ hp]
              · simp [hC, hy]
              · simp [hC, hy]
            · simp [hC]
  have hkey : ∀ xj yj r m, μ.p (xj, yj) * ux xj (r, m) * uy yj (r, m) =
      ∑ ω : Fin t → (X × Y) × Bool,
        if (ω j).1 = (xj, yj) ∧ mkSideR C j ω = r ∧ leafIdx ω = m ∧ Tev ω then Q.p ω else 0 := by
    intro xj yj r m; by_cases hval : validSide r m
    · simp only [ux, uy, hval, ↓reduceIte]
      have hlhs : μ.p (xj, yj) * (((2 : ℝ) ^ (t - 1))⁻¹ * ∑ x : Fin t → X,
            if x j = xj ∧ x ∈ (L.get m).1.1 then ∏ l ∈ Finset.univ.erase j, fx l (r l) (x l) else 0) *
          (∑ y : Fin t → Y, if y j = yj ∧ y ∈ (L.get m).1.2 then
            ∏ l ∈ Finset.univ.erase j, gy l (r l) (y l) else 0) =
          ∑ x : Fin t → X, ∑ y : Fin t → Y, if (x j = xj ∧ y j = yj) ∧
            (x ∈ (L.get m).1.1 ∧ y ∈ (L.get m).1.2) then
            ((2 : ℝ) ^ (t - 1))⁻¹ * μ.p (xj, yj) *
              ∏ l ∈ Finset.univ.erase j, (fx l (r l) (x l) * gy l (r l) (y l)) else 0 := by
        have h1 : μ.p (xj, yj) * (((2 : ℝ) ^ (t - 1))⁻¹ * ∑ x : Fin t → X,
            if x j = xj ∧ x ∈ (L.get m).1.1 then ∏ l ∈ Finset.univ.erase j, fx l (r l) (x l) else 0) =
            ∑ x : Fin t → X, if x j = xj ∧ x ∈ (L.get m).1.1 then
              ((2 : ℝ) ^ (t - 1))⁻¹ * μ.p (xj, yj) * ∏ l ∈ Finset.univ.erase j, fx l (r l) (x l) else 0 := by
          rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => by split_ifs <;> ring
        rw [h1, Finset.sum_mul]; refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ => ?_
        by_cases hx : x j = xj ∧ x ∈ (L.get m).1.1 <;> by_cases hy : y j = yj ∧ y ∈ (L.get m).1.2
        · have hall : (x j = xj ∧ y j = yj) ∧ x ∈ (L.get m).1.1 ∧ y ∈ (L.get m).1.2 := ⟨⟨hx.1, hy.1⟩, hx.2, hy.2⟩
          rw [ite_eq_left_iff.mpr fun hn => absurd hx hn, ite_eq_left_iff.mpr fun hn => absurd hy hn,
            ite_eq_left_iff.mpr fun hn => absurd hall hn, Finset.prod_mul_distrib]; ring
        · have hna : ¬ ((x j = xj ∧ y j = yj) ∧ x ∈ (L.get m).1.1 ∧ y ∈ (L.get m).1.2) := fun h => hy ⟨h.1.2, h.2.2⟩
          rw [ite_eq_left_iff.mpr fun hn => absurd hx hn, ite_eq_right_iff.mpr fun hp => absurd hp hy,
            ite_eq_right_iff.mpr fun hp => absurd hp hna, mul_zero]
        · have hna : ¬ ((x j = xj ∧ y j = yj) ∧ x ∈ (L.get m).1.1 ∧ y ∈ (L.get m).1.2) := fun h => hx ⟨h.1.1, h.2.1⟩
          rw [ite_eq_right_iff.mpr fun hp => absurd hp hx, ite_eq_right_iff.mpr fun hp => absurd hp hna, zero_mul]
        · have hna : ¬ ((x j = xj ∧ y j = yj) ∧ x ∈ (L.get m).1.1 ∧ y ∈ (L.get m).1.2) := fun h => hx ⟨h.1.1, h.2.1⟩
          rw [ite_eq_right_iff.mpr fun hp => absurd hp hx, ite_eq_right_iff.mpr fun hp => absurd hp hna, zero_mul]
      rw [hlhs]
      let eΩ : ((Fin t → X) × (Fin t → Y)) × (Fin t → Bool) ≃ (Fin t → (X × Y) × Bool) :=
        ⟨fun p l => ((p.1.1 l, p.1.2 l), p.2 l),
         fun ω => ((fun l => (ω l).1.1, fun l => (ω l).1.2), fun l => (ω l).2),
         fun ⟨⟨_, _⟩, _⟩ => rfl, fun _ => rfl⟩
      rw [← Equiv.sum_comp eΩ, Fintype.sum_prod_type, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      have hQ_eq : ∀ d : Fin t → Bool, Q.p (eΩ ((x, y), d)) = ((2 : ℝ) ^ t)⁻¹ * ∏ l : Fin t, μ.p (x l, y l) := by
        intro d; change (∏ l : Fin t, (μ.p (x l, y l) * ((Fintype.card Bool : ℝ)⁻¹))) = _
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Fintype.card_bool,
          Nat.cast_ofNat, inv_pow]; ring
      have hTev_eq : ∀ d, mkSideR C j (eΩ ((x, y), d)) = r → leafIdx (eΩ ((x, y), d)) = m →
          Tev (eΩ ((x, y), d)) := fun d hmk hlf i hi => by
        obtain ⟨xy, hxy, hRxy⟩ := hval.2 i hi; have hli : i ≠ j := fun heq => hjC (heq ▸ hi)
        have hri := congrArg Prod.snd (congrFun hmk i); unfold mkSideR eΩ at hri
        simp only [hli, ↓reduceIte, hi, true_or] at hri
        have hpair : (x i, y i) = xy := Option.some.inj (hri.trans hxy)
        have hR' : R (x i) (y i) ((L.get m).2 i) := by
          rw [show x i = xy.1 from congrArg Prod.fst hpair, show y i = xy.2 from congrArg Prod.snd hpair]; exact hRxy
        have hout := congrFun (hleaf_out (eΩ ((x, y), d))) i; rw [hlf] at hout
        change R (x i) (y i) (π.eval (fun l => (eΩ ((x, y), d) l).1.1) (fun l => (eΩ ((x, y), d) l).1.2) i)
        rw [← hout]; exact hR'
      by_cases hxy : (x j = xj ∧ y j = yj) ∧ (x ∈ (L.get m).1.1 ∧ y ∈ (L.get m).1.2)
      · rw [ite_eq_left_iff.mpr fun hn => absurd hxy hn]
        have hprod_d : ∏ l ∈ Finset.univ.erase j, (fx l (r l) (x l) * gy l (r l) (y l)) =
            ∑ d : { l : Fin t // l ≠ j } → Bool,
              if ∀ l : { l : Fin t // l ≠ j }, (some (mkU ((x l.1, y l.1), d l)),
                if l.1 ∈ C ∨ l.1 < j then some (x l.1, y l.1) else none) = r l.1
              then ∏ l ∈ Finset.univ.erase j, μ.p (x l, y l) else 0 := by
          rw [Finset.prod_congr rfl fun l _ => hcoord l (r l) (x l) (y l), prod_erase_eq_subtype j, Fintype.prod_sum]
          refine Finset.sum_congr rfl fun d _ => ?_
          by_cases hall : ∀ l : { l : Fin t // l ≠ j }, (some (mkU ((x l.1, y l.1), d l)),
              if l.1 ∈ C ∨ l.1 < j then some (x l.1, y l.1) else none) = r l.1
          · rw [ite_eq_left_iff.mpr fun hn => absurd hall hn, prod_erase_eq_subtype j (fun l => μ.p (x l, y l))]
            exact Finset.prod_congr rfl fun l _ => ite_eq_left_iff.mpr fun hn => absurd (hall l) hn
          · rw [ite_eq_right_iff.mpr fun hp => absurd hp hall]; push Not at hall; obtain ⟨l0, hl0⟩ := hall
            exact Finset.prod_eq_zero (Finset.mem_univ l0) (ite_eq_right_iff.mpr fun hp => absurd hp hl0)
        rw [hprod_d, Finset.mul_sum]
        let eD : Bool × ({ l : Fin t // l ≠ j } → Bool) ≃ (Fin t → Bool) :=
          ⟨fun p l => if h : l = j then p.1 else p.2 ⟨l, h⟩, fun d => (d j, fun l => d l.1),
           fun ⟨_, _⟩ => Prod.ext (by simp) (funext fun ⟨l, hl⟩ => by simp [hl]),
           fun _ => funext fun l => by dsimp only; split_ifs with h; exact h ▸ rfl; rfl⟩
        rw [← Equiv.sum_comp eD, Fintype.sum_prod_type, Finset.sum_comm]
        refine Finset.sum_congr rfl fun g _ => ?_
        have hcond : ∀ b : Bool, (eΩ ((x, y), eD (b, g)) j).1 = (xj, yj) ∧
            mkSideR C j (eΩ ((x, y), eD (b, g))) = r ∧ leafIdx (eΩ ((x, y), eD (b, g))) = m ∧
            Tev (eΩ ((x, y), eD (b, g))) ↔
            ∀ l : { l : Fin t // l ≠ j }, (some (mkU ((x l.1, y l.1), g l)),
              if l.1 ∈ C ∨ l.1 < j then some (x l.1, y l.1) else none) = r l.1 := fun b => by
          have hlf : leafIdx (eΩ ((x, y), eD (b, g))) = m := (hleaf_iff _ m).mpr hxy.2
          have hmk : mkSideR C j (eΩ ((x, y), eD (b, g))) = r ↔
              ∀ l : { l : Fin t // l ≠ j }, (some (mkU ((x l.1, y l.1), g l)),
                if l.1 ∈ C ∨ l.1 < j then some (x l.1, y l.1) else none) = r l.1 :=
            ⟨fun h l => by have := congrFun h l.1; unfold mkSideR eΩ eD at this; simpa [l.2] using this,
             fun hall => funext fun l => by
               by_cases h1 : l = j
               · subst h1; simp [mkSideR, hval.1]
               · simp only [mkSideR, eΩ, eD, Equiv.coe_fn_mk, h1, ↓reduceDIte, ↓reduceIte]; exact hall ⟨l, h1⟩⟩
          exact ⟨fun ⟨_, h1, _, _⟩ => hmk.mp h1, fun hall =>
            ⟨Prod.ext hxy.1.1 hxy.1.2, hmk.mpr hall, hlf, hTev_eq _ (hmk.mpr hall) hlf⟩⟩
        simp_rw [hcond, Fintype.sum_bool, hQ_eq]
        by_cases hall : ∀ l : { l : Fin t // l ≠ j }, (some (mkU ((x l.1, y l.1), g l)),
            if l.1 ∈ C ∨ l.1 < j then some (x l.1, y l.1) else none) = r l.1
        · rw [ite_eq_left_iff.mpr fun hn => absurd hall hn, ite_eq_left_iff.mpr fun hn => absurd hall hn,
            ← Finset.mul_prod_erase Finset.univ (fun l => μ.p (x l, y l)) (Finset.mem_univ j), hxy.1.1, hxy.1.2,
            show (2 : ℝ) ^ t = 2 * (2 : ℝ) ^ (t - 1) by
              conv_lhs => rw [show t = (t - 1) + 1 by have := j.2; omega, pow_succ']]
          field_simp; ring
        · rw [ite_eq_right_iff.mpr fun hp => absurd hp hall, ite_eq_right_iff.mpr fun hp => absurd hp hall]; simp
      · rw [ite_eq_right_iff.mpr fun hp => absurd hp hxy]; symm; exact Finset.sum_eq_zero fun d _ => by
          have hn : ¬ ((eΩ ((x, y), d) j).1 = (xj, yj) ∧ mkSideR C j (eΩ ((x, y), d)) = r ∧
              leafIdx (eΩ ((x, y), d)) = m ∧ Tev (eΩ ((x, y), d))) := fun ⟨h1, _, hlf, _⟩ =>
            hxy ⟨⟨congrArg Prod.fst h1, congrArg Prod.snd h1⟩, (hleaf_iff _ m).mp hlf⟩
          simp [hn]
    · simp only [ux, uy, hval, ↓reduceIte, mul_zero]; symm
      refine Finset.sum_eq_zero fun ω _ => ?_
      have hn : ¬ ((ω j).1 = (xj, yj) ∧ mkSideR C j ω = r ∧ leafIdx ω = m ∧ Tev ω) :=
        fun ⟨_, hmk, hlf, hT⟩ => hval ⟨by rw [← hmk]; simp [mkSideR], fun i hi => by
          have hli : i ≠ j := fun h => hjC (h ▸ hi)
          refine ⟨(ω i).1, by rw [← hmk]; simp [mkSideR, hli, hi], by rw [← hlf, hleaf_out]; exact hT i hi⟩⟩
      simp [hn]
  have hsum_q : ∑ xy : X × Y, ∑ rm : SideInfo X Y t × Fin L.length, μ.p xy * ux xy.1 rm * uy xy.2 rm = pT := by
    simp_rw [Fintype.sum_prod_type (f := fun rm => μ.p _ * ux _ rm * uy _ rm), hkey]
    have hsw : (∑ xy : X × Y, ∑ r : SideInfo X Y t, ∑ m : Fin L.length, ∑ ω : Fin t → (X × Y) × Bool,
        if (ω j).1 = xy ∧ mkSideR C j ω = r ∧ leafIdx ω = m ∧ Tev ω then Q.p ω else 0) =
        ∑ ω : Fin t → (X × Y) × Bool, ∑ xy : X × Y, ∑ r : SideInfo X Y t, ∑ m : Fin L.length,
        if (ω j).1 = xy ∧ mkSideR C j ω = r ∧ leafIdx ω = m ∧ Tev ω then Q.p ω else 0 := by
      refine (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm).trans ?_
      exact (Finset.sum_congr rfl fun _ _ => Finset.sum_comm).trans Finset.sum_comm
    rw [hsw]; dsimp only [pT]; rw [evProb_eq_probEvent]; unfold probEvent; refine Finset.sum_congr rfl fun ω _ => ?_
    refine (Finset.sum_eq_single_of_mem (ω j).1 (Finset.mem_univ _) fun _ _ hne =>
      Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [hne.symm]).trans ?_
    refine (Finset.sum_eq_single_of_mem (mkSideR C j ω) (Finset.mem_univ _) fun _ _ hne =>
      Finset.sum_eq_zero fun _ _ => by simp [hne.symm]).trans ?_
    exact (Finset.sum_eq_single_of_mem (leafIdx ω) (Finset.mem_univ _) fun _ _ hne => by simp [hne.symm]).trans
      (by simp)
  refine ⟨⟨μ, ux, uy, hux_b, huy_b, hsum_q ▸ hTpos⟩, rfl, hsum_q, ?_⟩
  ext ⟨⟨xj, yj⟩, ⟨r, m⟩⟩; unfold SubnormData.jointXYM mapProbDist; dsimp only [SubnormData.q, P1, condEvDist]
  rw [hsum_q, hkey xj yj r m, Finset.sum_div]; refine Finset.sum_congr rfl fun ω _ => ?_
  by_cases hT : Tev ω
  · by_cases h1 : (ω j).1 = (xj, yj) ∧ mkSideR C j ω = r ∧ leafIdx ω = m
    · have h2 : ((ω j).1, (mkSideR C j ω, leafIdx ω)) = ((xj, yj), (r, m)) :=
        Prod.ext h1.1 (Prod.ext h1.2.1 h1.2.2)
      rw [ite_of_true ⟨h1.1, h1.2.1, h1.2.2, hT⟩, ite_of_true h2, ite_of_true hT]
    · have h2 : ((ω j).1, (mkSideR C j ω, leafIdx ω)) ≠ ((xj, yj), (r, m)) := fun hp =>
        h1 ⟨congrArg Prod.fst hp, congrArg (fun p => p.2.1) hp, congrArg (fun p => p.2.2) hp⟩
      rw [ite_of_false fun hp => h1 ⟨hp.1, hp.2.1, hp.2.2.1⟩, ite_of_false h2, zero_div]
  · rw [ite_of_false fun hp => hT hp.2.2.2, ite_of_false hT, ite_self, zero_div]

private theorem jy12_coord_step_bound {X Y Z : Type} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    {t : ℕ} (R : X → Y → Z → Prop) (μ : ProbDist (X × Y))
    (π : DetCommProtocol (Fin t → X) (Fin t → Y) (Fin t → Z))
    (C : Finset (Fin t)) (i : Fin t) (hiC : i ∉ C)
    (hTpos : 0 < evProb (iidProbDist t (prodProbDist μ (unifProbDist Bool)))
      (fun ω => ∀ l ∈ C, R (ω l).1.1 (ω l).1.2 (π.eval (fun k => (ω k).1.1) (fun k => (ω k).1.2) l))) :
    let Q := iidProbDist t (prodProbDist μ (unifProbDist Bool))
    let Tev : (Fin t → (X × Y) × Bool) → Prop := fun ω =>
      ∀ l ∈ C, R (ω l).1.1 (ω l).1.2 (π.eval (fun k => (ω k).1.1) (fun k => (ω k).1.2) l)
    let P1 := condEvDist Q Tev hTpos
    let leafIdx : (Fin t → (X × Y) × Bool) → Fin (detCommLeaves π (rectUniv _ _)).length := fun ω =>
      leafIdxOf π (fun l => (ω l).1.1, fun l => (ω l).1.2)
    have _ : Nonempty (Fin (detCommLeaves π (rectUniv _ _)).length) :=
      ⟨⟨0, detCommLeaves_length_pos π _⟩⟩
    let J := mapProbDist (fun ω => ((ω i).1, (mkSideR C i ω, leafIdx ω))) P1
    let Jxm := mapProbDist (fun ω => ((ω i).1.1, (mkSideR C i ω, leafIdx ω))) P1
    let Jym := mapProbDist (fun ω => ((ω i).1.2, (mkSideR C i ω, leafIdx ω))) P1
    (1 / 2 : ℝ) * (∑ xy : X × Y, (fstMarginal J).p xy *
      (kl2 (condSnd J xy) (condSnd Jxm xy.1) + kl2 (condSnd J xy) (condSnd Jym xy.2))) ≤
    (∑ s : SideInfo X Y t, (mapProbDist (mkPrefixS C i.1) P1).p s *
      kl2 (condSnd (mapProbDist (fun ω => (mkPrefixS C i.1 ω, (ω i).1)) P1) s)
          (condSnd (mapProbDist (fun ω => (mkPrefixS C i.1 ω, (ω i).1)) Q) s)) +
    (condEntropy2 (mapProbDist (fun ω => (leafIdx ω, mkPrefixS C i.1 ω)) P1) -
     condEntropy2 (mapProbDist (fun ω => (leafIdx ω, mkPrefixS C (i.1 + 1) ω)) P1)) := by
  intro Q Tev P1 leafIdx _ J Jxm Jym
  let Q0 := prodProbDist μ (unifProbDist Bool)
  have hP1_ac : AbsCont P1 Q := fun ω hω => by
    unfold P1 condEvDist at hω; dsimp only at hω; split_ifs at hω
    · exact (div_pos_iff_of_pos_right hTpos).mp hω
    · exact absurd hω (lt_irrefl 0)
  let flip : (Fin t → (X × Y) × Bool) → (Fin t → (X × Y) × Bool) := fun ω l =>
    if l = i then ((ω i).1, !(ω i).2) else ω l
  have hflip_inv : ∀ ω, flip (flip ω) = ω := fun ω => funext fun l => by
    unfold flip; by_cases h : l = i
    · subst h; simp
    · simp [h]
  have hflip_xy : ∀ ω l, (flip ω l).1 = (ω l).1 := fun ω l => by
    unfold flip; by_cases h : l = i
    · subst h; simp
    · simp [h]
  have hflip_P1 : ∀ ω, P1.p (flip ω) = P1.p ω := fun ω => by
    have hT : Tev (flip ω) ↔ Tev ω := by unfold Tev; simp_rw [hflip_xy]
    have hQ : Q.p (flip ω) = Q.p ω := by
      unfold Q iidProbDist; dsimp only; exact Finset.prod_congr rfl fun l _ => by
        unfold prodProbDist unifProbDist; dsimp only; rw [hflip_xy]
    unfold P1 condEvDist; dsimp only; by_cases h : Tev ω
    · simp only [h, hT.mpr h, ↓reduceIte, hQ]
    · simp only [h, mt hT.mp h, ↓reduceIte]
  have hflip_side : ∀ ω, mkSideR C i (flip ω) = mkSideR C i ω ∧ leafIdx (flip ω) = leafIdx ω := fun ω =>
    ⟨funext fun l => by unfold mkSideR flip; by_cases h : l = i <;> simp [h],
     by unfold leafIdx leafIdxOf; simp_rw [hflip_xy]⟩
  have hhalf_sum : ∀ (g : (Fin t → (X × Y) × Bool) → ℝ), (∀ ω, g (flip ω) = g ω) → ∀ b : Bool,
      (∑ ω, if (ω i).2 = b then g ω else 0) = (1 / 2 : ℝ) * ∑ ω, g ω := fun g hg b => by
    have hsw : (∑ ω, if (ω i).2 = !b then g ω else 0) = ∑ ω, if (ω i).2 = b then g ω else 0 := by
      rw [← Equiv.sum_comp (⟨flip, flip, hflip_inv, hflip_inv⟩ : _ ≃ _)]
      refine Finset.sum_congr rfl fun ω _ => ?_
      change (if (flip ω i).2 = !b then g (flip ω) else 0) = _
      rw [hg ω]; exact if_congr (by unfold flip; simp) rfl rfl
    have htot : (∑ ω, if (ω i).2 = b then g ω else 0) + (∑ ω, if (ω i).2 = !b then g ω else 0) = ∑ ω, g ω := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun ω _ => by cases (ω i).2 <;> cases b <;> simp
    linarith
  have hhalf_ev : ∀ (E : (Fin t → (X × Y) × Bool) → Prop), (∀ ω, E (flip ω) ↔ E ω) → ∀ b : Bool,
      (∑ ω, if (ω i).2 = b ∧ E ω then P1.p ω else 0) = (1 / 2 : ℝ) * ∑ ω, if E ω then P1.p ω else 0 := fun E hE b => by
    have h := hhalf_sum (fun ω => if E ω then P1.p ω else 0) (fun ω => by simp [hE ω, hflip_P1 ω]) b
    convert h using 1
    exact Finset.sum_congr rfl fun ω _ => by by_cases h1 : (ω i).2 = b <;> by_cases h2 : E ω <;> simp [h1, h2]
  -- Exact characterizations of `mkPrefixS C i.1` and `mkPrefixS C (i.1 + 1)`.
  have hSi_iff : ∀ (ω' ω : Fin t → (X × Y) × Bool), mkPrefixS C i.1 ω' = mkPrefixS C i.1 ω ↔
      (ω' i).2 = (ω i).2 ∧ (if (ω i).2 then (ω' i).1.2 = (ω i).1.2 else (ω' i).1.1 = (ω i).1.1) ∧
      mkSideR C i ω' = mkSideR C i ω := fun ω' ω => by
    constructor
    · intro h; have hi := congrFun h i; unfold mkPrefixS at hi; simp only [hiC, false_or, lt_irrefl, ↓reduceIte] at hi
      have hu : mkU (ω' i) = mkU (ω i) := Option.some.inj (congrArg Prod.fst hi)
      have hb : (ω' i).2 = (ω i).2 := by
        unfold mkU at hu; cases h1 : (ω' i).2 <;> cases h2 : (ω i).2 <;> simp [h1, h2] at hu ⊢
      refine ⟨hb, ?_, funext fun l => ?_⟩
      · unfold mkU at hu; cases h2 : (ω i).2 <;> simp [hb, h2] at hu ⊢ <;> exact hu
      · unfold mkSideR; by_cases hli : l = i
        · simp [hli]
        · have hl := congrFun h l; unfold mkPrefixS at hl; simp only [hli, ↓reduceIte, Fin.lt_def]; exact hl
    · rintro ⟨hb, huv, hr⟩; funext l; unfold mkPrefixS; by_cases hli : l = i
      · subst hli; simp only [hiC, false_or, lt_irrefl, ↓reduceIte]; congr 2
        unfold mkU; cases h2 : (ω l).2 <;> simp [hb, h2] at huv ⊢ <;> exact huv
      · have hl := congrFun hr l; unfold mkSideR at hl; simp only [hli, ↓reduceIte, Fin.lt_def] at hl; exact hl
  have hSn_iff : ∀ (ω' ω : Fin t → (X × Y) × Bool), mkPrefixS C (i.1 + 1) ω' = mkPrefixS C (i.1 + 1) ω ↔
      (ω' i).2 = (ω i).2 ∧ (ω' i).1 = (ω i).1 ∧ mkSideR C i ω' = mkSideR C i ω := fun ω' ω => by
    constructor
    · intro h; have hi := congrFun h i; unfold mkPrefixS at hi; simp only [Nat.lt_succ_self, or_true, ↓reduceIte] at hi
      have hxy := Option.some.inj (congrArg Prod.snd hi); have hu := Option.some.inj (congrArg Prod.fst hi)
      have hb : (ω' i).2 = (ω i).2 := by
        unfold mkU at hu; cases h1 : (ω' i).2 <;> cases h2 : (ω i).2 <;> simp [h1, h2] at hu ⊢
      refine ⟨hb, hxy, funext fun l => ?_⟩; unfold mkSideR; by_cases hli : l = i
      · simp [hli]
      · have hl := congrFun h l; unfold mkPrefixS at hl
        have hlt : l.1 < i.1 + 1 ↔ l < i := by rw [Fin.lt_def]; have : l.1 ≠ i.1 := fun h => hli (Fin.ext h); omega
        simp only [hli, ↓reduceIte, ← hlt]; exact hl
    · rintro ⟨hb, hxy, hr⟩; funext l; unfold mkPrefixS; by_cases hli : l = i
      · subst hli; simp only [Nat.lt_succ_self, or_true, ↓reduceIte, hxy]; congr 2; unfold mkU; rw [hb, hxy]
      · have hl := congrFun hr l; unfold mkSideR at hl
        have hlt : l.1 < i.1 + 1 ↔ l < i := by rw [Fin.lt_def]; have : l.1 ≠ i.1 := fun h => hli (Fin.ext h); omega
        simp only [hli, ↓reduceIte, ← hlt] at hl; exact hl
  -- Key scaling identities for `P1` and `Q` at every `ω` with `0 < P1.p ω`.
  have hP1_Si : ∀ ω, (mapProbDist (mkPrefixS C i.1) P1).p (mkPrefixS C i.1 ω) = (1 / 2 : ℝ) *
      (if (ω i).2 then (mapProbDist (fun ω' => ((ω' i).1.2, mkSideR C i ω')) P1).p ((ω i).1.2, mkSideR C i ω)
       else (mapProbDist (fun ω' => ((ω' i).1.1, mkSideR C i ω')) P1).p ((ω i).1.1, mkSideR C i ω)) := fun ω => by
    unfold mapProbDist; dsimp only; cases hb : (ω i).2
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact (Finset.sum_congr rfl fun ω' _ => ite_congr_iff (by rw [hSi_iff, hb]; simp) rfl rfl).trans
        ((hhalf_ev (fun ω' => (ω' i).1.1 = (ω i).1.1 ∧ mkSideR C i ω' = mkSideR C i ω)
          (fun ω' => by rw [hflip_xy, (hflip_side ω').1]) false).trans
          (congrArg _ (Finset.sum_congr rfl fun _ _ => ite_congr_iff (by simp [Prod.ext_iff]) rfl rfl)))
    · simp only [↓reduceIte]
      exact (Finset.sum_congr rfl fun ω' _ => ite_congr_iff (by rw [hSi_iff, hb]; simp) rfl rfl).trans
        ((hhalf_ev (fun ω' => (ω' i).1.2 = (ω i).1.2 ∧ mkSideR C i ω' = mkSideR C i ω)
          (fun ω' => by rw [hflip_xy, (hflip_side ω').1]) true).trans
          (congrArg _ (Finset.sum_congr rfl fun _ _ => ite_congr_iff (by simp [Prod.ext_iff]) rfl rfl)))
  have hP1_SiXY : ∀ ω, (mapProbDist (fun ω' => (mkPrefixS C i.1 ω', (ω' i).1)) P1).p (mkPrefixS C i.1 ω, (ω i).1) =
      (1 / 2 : ℝ) * (mapProbDist (fun ω' => ((ω' i).1, mkSideR C i ω')) P1).p ((ω i).1, mkSideR C i ω) := fun ω => by
    unfold mapProbDist; dsimp only
    exact (Finset.sum_congr rfl fun ω' _ => ite_congr_iff (by
        rw [Prod.ext_iff, hSi_iff]; constructor
        · rintro ⟨⟨hb, _, hr⟩, hxy⟩; exact ⟨hb, hxy, hr⟩
        · rintro ⟨hb, hxy, hr⟩; refine ⟨⟨hb, ?_, hr⟩, hxy⟩; cases (ω i).2 <;> simp [hxy]) rfl rfl).trans
      ((hhalf_ev (fun ω' => (ω' i).1 = (ω i).1 ∧ mkSideR C i ω' = mkSideR C i ω)
        (fun ω' => by rw [hflip_xy, (hflip_side ω').1]) (ω i).2).trans
        (congrArg _ (Finset.sum_congr rfl fun _ _ => ite_congr_iff (by simp [Prod.ext_iff]) rfl rfl)))
  have hP1_MSi : ∀ ω, (mapProbDist (fun ω' => (leafIdx ω', mkPrefixS C i.1 ω')) P1).p (leafIdx ω, mkPrefixS C i.1 ω) =
      (1 / 2 : ℝ) * (if (ω i).2 then Jym.p ((ω i).1.2, (mkSideR C i ω, leafIdx ω))
        else Jxm.p ((ω i).1.1, (mkSideR C i ω, leafIdx ω))) := fun ω => by
    unfold Jxm Jym mapProbDist; dsimp only; cases hb : (ω i).2
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact (Finset.sum_congr rfl fun ω' _ =>
          ite_congr_iff (by rw [Prod.ext_iff, hSi_iff, hb]; simp; tauto) rfl rfl).trans
        ((hhalf_ev (fun ω' => (ω' i).1.1 = (ω i).1.1 ∧ mkSideR C i ω' = mkSideR C i ω ∧ leafIdx ω' = leafIdx ω)
          (fun ω' => by rw [hflip_xy, (hflip_side ω').1, (hflip_side ω').2]) false).trans
          (congrArg _ (Finset.sum_congr rfl fun _ _ => ite_congr_iff (by simp [Prod.ext_iff]) rfl rfl)))
    · simp only [↓reduceIte]
      exact (Finset.sum_congr rfl fun ω' _ =>
          ite_congr_iff (by rw [Prod.ext_iff, hSi_iff, hb]; simp; tauto) rfl rfl).trans
        ((hhalf_ev (fun ω' => (ω' i).1.2 = (ω i).1.2 ∧ mkSideR C i ω' = mkSideR C i ω ∧ leafIdx ω' = leafIdx ω)
          (fun ω' => by rw [hflip_xy, (hflip_side ω').1, (hflip_side ω').2]) true).trans
          (congrArg _ (Finset.sum_congr rfl fun _ _ => ite_congr_iff (by simp [Prod.ext_iff]) rfl rfl)))
  have hP1_Sn : ∀ ω, (mapProbDist (mkPrefixS C (i.1 + 1)) P1).p (mkPrefixS C (i.1 + 1) ω) =
      (1 / 2 : ℝ) * (mapProbDist (fun ω' => ((ω' i).1, mkSideR C i ω')) P1).p ((ω i).1, mkSideR C i ω) := fun ω => by
    unfold mapProbDist; dsimp only
    exact (Finset.sum_congr rfl fun ω' _ => ite_congr_iff (hSn_iff ω' ω) rfl rfl).trans
      ((hhalf_ev (fun ω' => (ω' i).1 = (ω i).1 ∧ mkSideR C i ω' = mkSideR C i ω)
        (fun ω' => by rw [hflip_xy, (hflip_side ω').1]) (ω i).2).trans
        (congrArg _ (Finset.sum_congr rfl fun _ _ => ite_congr_iff (by simp [Prod.ext_iff]) rfl rfl)))
  have hP1_MSn : ∀ ω, (mapProbDist (fun ω' => (leafIdx ω', mkPrefixS C (i.1 + 1) ω')) P1).p
      (leafIdx ω, mkPrefixS C (i.1 + 1) ω) = (1 / 2 : ℝ) * J.p ((ω i).1, (mkSideR C i ω, leafIdx ω)) := fun ω => by
    unfold J mapProbDist; dsimp only
    exact (Finset.sum_congr rfl fun ω' _ => ite_congr_iff (by rw [Prod.ext_iff, hSn_iff]; tauto) rfl rfl).trans
      ((hhalf_ev (fun ω' => (ω' i).1 = (ω i).1 ∧ mkSideR C i ω' = mkSideR C i ω ∧ leafIdx ω' = leafIdx ω)
        (fun ω' => by rw [hflip_xy, (hflip_side ω').1, (hflip_side ω').2]) (ω i).2).trans
        (congrArg _ (Finset.sum_congr rfl fun _ _ => ite_congr_iff (by simp [Prod.ext_iff]) rfl rfl)))
  have hQ_ratio : ∀ ω, 0 < P1.p ω →
      (mapProbDist (fun ω' => (mkPrefixS C i.1 ω', (ω' i).1)) Q).p (mkPrefixS C i.1 ω, (ω i).1) /
      (mapProbDist (mkPrefixS C i.1) Q).p (mkPrefixS C i.1 ω) =
      if (ω i).2 then μ.p (ω i).1 / (sndMarginal μ).p (ω i).1.2 else μ.p (ω i).1 / (fstMarginal μ).p (ω i).1.1 := by
    intro ω hω; have hQω := hP1_ac ω hω
    let eI : ((X × Y) × Bool) × ({ l : Fin t // l ≠ i } → (X × Y) × Bool) ≃ (Fin t → (X × Y) × Bool) :=
      ⟨fun p l => if h : l = i then p.1 else p.2 ⟨l, h⟩, fun ω' => (ω' i, fun l => ω' l.1),
       fun ⟨_, _⟩ => Prod.ext (by simp) (funext fun ⟨l, hl⟩ => by simp [hl]),
       fun _ => funext fun l => by dsimp only; split_ifs with h; exact h ▸ rfl; rfl⟩
    have hQ_fac : ∀ p g, Q.p (eI (p, g)) = ((1 / 2 : ℝ) * μ.p p.1) * ∏ l : { l : Fin t // l ≠ i }, Q0.p (g l) := by
      intro p g; unfold Q iidProbDist; dsimp only
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
      simp only [eI, Equiv.coe_fn_mk, ↓reduceDIte, prodProbDist, unifProbDist, Fintype.card_bool, Nat.cast_ofNat]
      rw [prod_erase_eq_subtype i (fun l => μ.p (if h : l = i then p else g ⟨l, h⟩).1 * (2 : ℝ)⁻¹)]
      have heq : (∏ l : { l : Fin t // l ≠ i }, μ.p (if h : l.1 = i then p else g ⟨l.1, h⟩).1 * (2 : ℝ)⁻¹) =
          ∏ l : { l : Fin t // l ≠ i }, Q0.p (g l) :=
        Finset.prod_congr rfl fun l _ => by unfold Q0 prodProbDist unifProbDist; simp [l.2, Fintype.card_bool]
      rw [heq]; ring
    have hR_ind : ∀ p g, mkSideR C i (eI (p, g)) = mkSideR C i ω ↔
        mkSideR C i (eI (ω i, g)) = mkSideR C i ω := fun p g => by
      have : mkSideR C i (eI (p, g)) = mkSideR C i (eI (ω i, g)) :=
        funext fun l => by unfold mkSideR eI; by_cases hli : l = i <;> simp [hli]
      rw [this]
    set Wg : ℝ := ∑ g : { l : Fin t // l ≠ i } → (X × Y) × Bool,
      if mkSideR C i (eI (ω i, g)) = mkSideR C i ω then ∏ l : { l : Fin t // l ≠ i }, Q0.p (g l) else 0
    have hnum : (mapProbDist (fun ω' => (mkPrefixS C i.1 ω', (ω' i).1)) Q).p (mkPrefixS C i.1 ω, (ω i).1) =
        ((1 / 2 : ℝ) * μ.p (ω i).1) * Wg := by
      unfold mapProbDist; dsimp only; rw [← Equiv.sum_comp eI, Fintype.sum_prod_type]
      have hiff_pg : ∀ p g, (mkPrefixS C i.1 (eI (p, g)), (eI (p, g) i).1) = (mkPrefixS C i.1 ω, (ω i).1) ↔
          p = ω i ∧ mkSideR C i (eI (ω i, g)) = mkSideR C i ω := fun p g => by
        rw [Prod.ext_iff, hSi_iff, hR_ind p g]; simp only [eI, Equiv.coe_fn_mk, ↓reduceDIte]
        constructor
        · rintro ⟨⟨hb, _, hr⟩, hxy⟩; exact ⟨Prod.ext hxy hb, hr⟩
        · rintro ⟨rfl, hr⟩; refine ⟨⟨rfl, ?_, hr⟩, rfl⟩; cases (ω i).2 <;> simp
      refine (Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun g _ =>
        ite_congr_iff (dq := Classical.propDecidable _) (hiff_pg p g) (hQ_fac p g) rfl).trans ?_
      refine (Finset.sum_eq_single_of_mem (ω i) (Finset.mem_univ _) fun _ _ hne =>
        Finset.sum_eq_zero fun _ _ => by simp [hne]).trans ?_
      simp only [true_and, Wg, Finset.mul_sum]; exact Finset.sum_congr rfl fun g _ => by split_ifs <;> ring
    have hden : (mapProbDist (mkPrefixS C i.1) Q).p (mkPrefixS C i.1 ω) =
        ((1 / 2 : ℝ) * (if (ω i).2 then (sndMarginal μ).p (ω i).1.2 else (fstMarginal μ).p (ω i).1.1)) * Wg := by
      unfold mapProbDist; dsimp only; rw [← Equiv.sum_comp eI, Fintype.sum_prod_type, Finset.sum_comm]
      have hiff_den : ∀ g p, mkPrefixS C i.1 (eI (p, g)) = mkPrefixS C i.1 ω ↔
          p.2 = (ω i).2 ∧ (if (ω i).2 then p.1.2 = (ω i).1.2 else p.1.1 = (ω i).1.1) ∧
          mkSideR C i (eI (ω i, g)) = mkSideR C i ω := fun g p => by
        rw [hSi_iff, hR_ind p g]; simp only [eI, Equiv.coe_fn_mk, ↓reduceDIte]
      refine (Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun p _ =>
        ite_congr_iff (dq := Classical.propDecidable _) (hiff_den g p) (hQ_fac p g) rfl).trans ?_
      rw [show ((1 / 2 : ℝ) * _) * Wg = ∑ g : { l : Fin t // l ≠ i } → (X × Y) × Bool,
          if mkSideR C i (eI (ω i, g)) = mkSideR C i ω then
            ((1 / 2 : ℝ) * (if (ω i).2 then (sndMarginal μ).p (ω i).1.2 else (fstMarginal μ).p (ω i).1.1)) *
              ∏ l : { l : Fin t // l ≠ i }, Q0.p (g l) else 0 by
        dsimp only [Wg]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by split_ifs <;> ring]
      refine Finset.sum_congr rfl fun g _ => ?_
      by_cases hg : mkSideR C i (eI (ω i, g)) = mkSideR C i ω
      · simp only [hg, and_true, ↓reduceIte]
        rw [show (∑ p : (X × Y) × Bool, if p.2 = (ω i).2 ∧ (if (ω i).2 then p.1.2 = (ω i).1.2 else p.1.1 =
            (ω i).1.1) then
              (1 / 2 : ℝ) * μ.p p.1 * ∏ l : { l : Fin t // l ≠ i }, Q0.p (g l) else 0) =
            (∑ p : (X × Y) × Bool, if p.2 = (ω i).2 ∧ (if (ω i).2 then p.1.2 = (ω i).1.2 else p.1.1 = (ω i).1.1) then
              (1 / 2 : ℝ) * μ.p p.1 else 0) * ∏ l : { l : Fin t // l ≠ i }, Q0.p (g l) by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by split_ifs <;> ring]
        congr 1; rw [Fintype.sum_prod_type, Finset.sum_comm]
        refine (Finset.sum_eq_single_of_mem (ω i).2 (Finset.mem_univ _) fun _ _ hne =>
          Finset.sum_eq_zero fun _ _ => by simp [hne]).trans ?_
        simp only [true_and]
        rw [show (∑ xy : X × Y, if (if (ω i).2 then xy.2 = (ω i).1.2 else xy.1 = (ω i).1.1) then (1 / 2 : ℝ) *
            μ.p xy else 0) =
            (1 / 2 : ℝ) * ∑ xy : X × Y, if (if (ω i).2 then xy.2 = (ω i).1.2 else xy.1 =
              (ω i).1.1) then μ.p xy else 0 by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by split_ifs <;> ring]
        congr 1; cases hb : (ω i).2
        · simp only [Bool.false_eq_true, ↓reduceIte]; rw [Fintype.sum_prod_type]
          exact (Finset.sum_eq_single_of_mem (ω i).1.1 (Finset.mem_univ _) fun _ _ hne =>
            Finset.sum_eq_zero fun _ _ => by simp [hne]).trans (by simp [fstMarginal])
        · simp only [↓reduceIte]; rw [Fintype.sum_prod_type, Finset.sum_comm]
          exact (Finset.sum_eq_single_of_mem (ω i).1.2 (Finset.mem_univ _) fun _ _ hne =>
            Finset.sum_eq_zero fun _ _ => by simp [hne]).trans (by simp [sndMarginal])
      · simp [hg]
    have hden_pos : 0 < (mapProbDist (mkPrefixS C i.1) Q).p (mkPrefixS C i.1 ω) := mapProbDist_apply_pos _ Q hQω
    have hWg_ne : Wg ≠ 0 := fun h0 => by rw [hden, h0, mul_zero] at hden_pos; exact lt_irrefl 0 hden_pos
    rw [hnum, hden]; split_ifs <;> field_simp [hWg_ne]
  -- Rewrite all 3 sides as `∑ ω, if P1.p ω = 0 then 0 else P1.p ω * log₂ (...)` and cancel pointwise!
  have hTkl_ω : (∑ s : SideInfo X Y t, (mapProbDist (mkPrefixS C i.1) P1).p s *
      kl2 (condSnd (mapProbDist (fun ω => (mkPrefixS C i.1 ω, (ω i).1)) P1) s)
          (condSnd (mapProbDist (fun ω => (mkPrefixS C i.1 ω, (ω i).1)) Q) s)) =
      ∑ ω, if P1.p ω = 0 then 0 else P1.p ω * Real.logb 2
        (((mapProbDist (fun ω' => (mkPrefixS C i.1 ω', (ω' i).1)) P1).p (mkPrefixS C i.1 ω, (ω i).1) /
          (mapProbDist (mkPrefixS C i.1) P1).p (mkPrefixS C i.1 ω)) /
         ((mapProbDist (fun ω' => (mkPrefixS C i.1 ω', (ω' i).1)) Q).p (mkPrefixS C i.1 ω, (ω i).1) /
          (mapProbDist (mkPrefixS C i.1) Q).p (mkPrefixS C i.1 ω))) := by
    have hc := kl2_cond_chain (absCont_map (fun ω => (mkPrefixS C i.1 ω, (ω i).1)) hP1_ac)
    have hfP : fstMarginal (mapProbDist (fun ω => (mkPrefixS C i.1 ω, (ω i).1)) P1) =
        mapProbDist (mkPrefixS C i.1) P1 := by
      rw [mapProbDist_congr_dec _ _]; exact fstMarginal_map_pair _ _ P1
    have hfQ : fstMarginal (mapProbDist (fun ω => (mkPrefixS C i.1 ω, (ω i).1)) Q) =
        mapProbDist (mkPrefixS C i.1) Q := by
      rw [mapProbDist_congr_dec _ _]; exact fstMarginal_map_pair _ _ Q
    rw [hfP, hfQ, kl2_map_eq_sum_omega, kl2_map_eq_sum_omega] at hc
    have hsub : (∑ ω, if P1.p ω = 0 then 0 else P1.p ω * Real.logb 2
          ((mapProbDist (fun ω' => (mkPrefixS C i.1 ω', (ω' i).1)) P1).p (mkPrefixS C i.1 ω, (ω i).1) /
           (mapProbDist (fun ω' => (mkPrefixS C i.1 ω', (ω' i).1)) Q).p (mkPrefixS C i.1 ω, (ω i).1))) -
        (∑ ω, if P1.p ω = 0 then 0 else P1.p ω * Real.logb 2
          ((mapProbDist (mkPrefixS C i.1) P1).p (mkPrefixS C i.1 ω) /
           (mapProbDist (mkPrefixS C i.1) Q).p (mkPrefixS C i.1 ω))) =
        ∑ ω, if P1.p ω = 0 then 0 else P1.p ω * Real.logb 2
          (((mapProbDist (fun ω' => (mkPrefixS C i.1 ω', (ω' i).1)) P1).p (mkPrefixS C i.1 ω, (ω i).1) /
            (mapProbDist (mkPrefixS C i.1) P1).p (mkPrefixS C i.1 ω)) /
           ((mapProbDist (fun ω' => (mkPrefixS C i.1 ω', (ω' i).1)) Q).p (mkPrefixS C i.1 ω, (ω i).1) /
            (mapProbDist (mkPrefixS C i.1) Q).p (mkPrefixS C i.1 ω))) := by
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun ω _ => ?_
      rcases (P1.nonneg ω).eq_or_lt with h0 | hω
      · simp [← h0]
      · have h1 := mapProbDist_apply_pos (fun ω' => (mkPrefixS C i.1 ω', (ω' i).1)) P1 hω
        have h2 := mapProbDist_apply_pos (fun ω' => (mkPrefixS C i.1 ω', (ω' i).1)) Q (hP1_ac ω hω)
        have h3 := mapProbDist_apply_pos (mkPrefixS C i.1) P1 hω
        have h4 := mapProbDist_apply_pos (mkPrefixS C i.1) Q (hP1_ac ω hω)
        simp only [ne_of_gt hω, ↓reduceIte]
        rw [← mul_sub, ← Real.logb_div (by positivity) (by positivity)]
        congr 2; field_simp [ne_of_gt h1, ne_of_gt h2, ne_of_gt h3, ne_of_gt h4]
    linarith
  have hTH_ω : condEntropy2 (mapProbDist (fun ω => (leafIdx ω, mkPrefixS C i.1 ω)) P1) -
      condEntropy2 (mapProbDist (fun ω => (leafIdx ω, mkPrefixS C (i.1 + 1) ω)) P1) =
      ∑ ω, if P1.p ω = 0 then 0 else P1.p ω * Real.logb 2
        (((mapProbDist (fun ω' => (leafIdx ω', mkPrefixS C (i.1 + 1) ω')) P1).p (leafIdx ω, mkPrefixS C (i.1 + 1) ω) /
          (mapProbDist (mkPrefixS C (i.1 + 1)) P1).p (mkPrefixS C (i.1 + 1) ω)) /
         ((mapProbDist (fun ω' => (leafIdx ω', mkPrefixS C i.1 ω')) P1).p (leafIdx ω, mkPrefixS C i.1 ω) /
          (mapProbDist (mkPrefixS C i.1) P1).p (mkPrefixS C i.1 ω))) := by
    rw [condEntropy2_map_eq_sum_omega, condEntropy2_map_eq_sum_omega, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun ω _ => ?_
    rcases (P1.nonneg ω).eq_or_lt with h0 | hω
    · simp [← h0]
    · have h1 := mapProbDist_apply_pos (fun ω' => (leafIdx ω', mkPrefixS C (i.1 + 1) ω')) P1 hω
      have h2 := mapProbDist_apply_pos (mkPrefixS C (i.1 + 1)) P1 hω
      have h3 := mapProbDist_apply_pos (fun ω' => (leafIdx ω', mkPrefixS C i.1 ω')) P1 hω
      have h4 := mapProbDist_apply_pos (mkPrefixS C i.1) P1 hω
      simp only [ne_of_gt hω, ↓reduceIte]
      conv_rhs => rw [Real.logb_div (by positivity) (by positivity)]
      ring
  let Pxy := mapProbDist (fun ω => (ω i).1) P1
  have hInfo_ω : (∑ xy : X × Y, (fstMarginal J).p xy *
      (kl2 (condSnd J xy) (condSnd Jxm xy.1) + kl2 (condSnd J xy) (condSnd Jym xy.2))) =
      (∑ ω, if P1.p ω = 0 then 0 else P1.p ω * Real.logb 2
        ((J.p ((ω i).1, (mkSideR C i ω, leafIdx ω)) / Pxy.p (ω i).1) /
         (Jxm.p ((ω i).1.1, (mkSideR C i ω, leafIdx ω)) / (mapProbDist (fun ω' => (ω' i).1.1) P1).p (ω i).1.1))) +
      (∑ ω, if P1.p ω = 0 then 0 else P1.p ω * Real.logb 2
        ((J.p ((ω i).1, (mkSideR C i ω, leafIdx ω)) / Pxy.p (ω i).1) /
         (Jym.p ((ω i).1.2, (mkSideR C i ω, leafIdx ω)) / (mapProbDist (fun ω' => (ω' i).1.2) P1).p (ω i).1.2))) := by
    have hfJ : fstMarginal J = Pxy := by unfold J; rw [mapProbDist_congr_dec _ _]; exact fstMarginal_map_pair _ _ P1
    rw [hfJ]; simp_rw [mul_add]; rw [Finset.sum_add_distrib]
    congr 1
    · exact condKL_ratio_eq_sum_omega P1 (fun ω => (ω i).1) (fun ω => (mkSideR C i ω, leafIdx ω))
        (fun ω => (ω i).1.1) Prod.fst (fun _ => rfl)
    · exact condKL_ratio_eq_sum_omega P1 (fun ω => (ω i).1) (fun ω => (mkSideR C i ω, leafIdx ω))
        (fun ω => (ω i).1.2) Prod.snd (fun _ => rfl)
  -- Pointwise cancellation identity + nonnegativity of conditional KL to `μ`!
  have hQ_xy_ac : AbsCont Pxy μ := iid_coord_xy_marg μ i ▸ absCont_map _ hP1_ac
  have hfstP : fstMarginal Pxy = mapProbDist (fun ω => (ω i).1.1) P1 := by
    simpa [Prod.eta] using fstMarginal_map_pair (fun ω => (ω i).1.1) (fun ω => (ω i).1.2) P1
  have hsndP : sndMarginal Pxy = mapProbDist (fun ω => (ω i).1.2) P1 := by
    simpa [Prod.eta] using sndMarginal_map_pair (fun ω => (ω i).1.1) (fun ω => (ω i).1.2) P1
  have hklX_nn : 0 ≤ ∑ ω, if P1.p ω = 0 then 0 else P1.p ω * Real.logb 2
      ((Pxy.p (ω i).1 / (fstMarginal Pxy).p (ω i).1.1) / (μ.p (ω i).1 / (fstMarginal μ).p (ω i).1.1)) := by
    have hnn : 0 ≤ ∑ x : X, (fstMarginal Pxy).p x * kl2 (condSnd Pxy x) (condSnd μ x) :=
      Finset.sum_nonneg fun x _ => by
        rcases ((fstMarginal Pxy).nonneg x).eq_or_lt with h0 | hx
        · simp [← h0]
        · exact mul_nonneg hx.le (kl2_nonneg (absCont_condSnd hQ_xy_ac hx))
    have heq : (∑ x : X, (fstMarginal Pxy).p x * kl2 (condSnd Pxy x) (condSnd μ x)) =
        ∑ ω, if P1.p ω = 0 then 0 else P1.p ω * Real.logb 2
          ((Pxy.p (ω i).1 / (fstMarginal Pxy).p (ω i).1.1) / (μ.p (ω i).1 / (fstMarginal μ).p (ω i).1.1)) := by
      rw [← sum_map_eq_sum_omega P1 (fun ω => (ω i).1)
        (fun xy => Real.logb 2 ((Pxy.p xy / (fstMarginal Pxy).p xy.1) / (μ.p xy / (fstMarginal μ).p xy.1)))]
      rw [Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun x _ => ?_
      rcases ((fstMarginal Pxy).nonneg x).eq_or_lt with h0 | hx
      · have h0' : ∀ y, Pxy.p (x, y) = 0 := fun y => le_antisymm ((le_fstMarginal Pxy x y).trans
            h0.symm.le) (Pxy.nonneg _)
        simp [← h0, h0']
      · have hμx := absCont_fst hQ_xy_ac x hx; unfold kl2; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => ?_; rw [condSnd_p_of_pos Pxy hx y, condSnd_p_of_pos μ hμx y]
        rcases (Pxy.nonneg (x, y)).eq_or_lt with h0 | hxy
        · simp [← h0]
        · have hne : Pxy.p (x, y) / (fstMarginal Pxy).p x ≠ 0 := by positivity
          simp only [hne, ↓reduceIte]; field_simp [ne_of_gt hx]; ring
    linarith
  have hklY_nn : 0 ≤ ∑ ω, if P1.p ω = 0 then 0 else P1.p ω * Real.logb 2
      ((Pxy.p (ω i).1 / (sndMarginal Pxy).p (ω i).1.2) / (μ.p (ω i).1 / (sndMarginal μ).p (ω i).1.2)) := by
    let Psw := mapProbDist Prod.swap Pxy; let μsw := mapProbDist Prod.swap μ
    have hsw : ∀ (D : ProbDist (X × Y)) y x, (mapProbDist Prod.swap D).p (y, x) = D.p (x, y) := fun D y x =>
      (Finset.sum_eq_single_of_mem (x, y) (Finset.mem_univ _) fun p _ hne => by
        simp [show p.swap ≠ (y, x) from fun h =>
          hne (Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))]).trans (by simp)
    have hfs : ∀ (D : ProbDist (X × Y)), fstMarginal (mapProbDist Prod.swap D) = sndMarginal D := fun D => by
      ext y; exact Finset.sum_congr rfl fun x _ => hsw D y x
    have hnn : 0 ≤ ∑ y : Y, (fstMarginal Psw).p y * kl2 (condSnd Psw y) (condSnd μsw y) :=
      Finset.sum_nonneg fun y _ => by
        rcases ((fstMarginal Psw).nonneg y).eq_or_lt with h0 | hy
        · simp [← h0]
        · exact mul_nonneg hy.le (kl2_nonneg (absCont_condSnd (absCont_map Prod.swap hQ_xy_ac) hy))
    have heq : (∑ y : Y, (fstMarginal Psw).p y * kl2 (condSnd Psw y) (condSnd μsw y)) =
        ∑ ω, if P1.p ω = 0 then 0 else P1.p ω * Real.logb 2
          ((Pxy.p (ω i).1 / (sndMarginal Pxy).p (ω i).1.2) / (μ.p (ω i).1 / (sndMarginal μ).p (ω i).1.2)) := by
      rw [← sum_map_eq_sum_omega P1 (fun ω => (ω i).1)
        (fun xy => Real.logb 2 ((Pxy.p xy / (sndMarginal Pxy).p xy.2) / (μ.p xy / (sndMarginal μ).p xy.2)))]
      rw [Fintype.sum_prod_type, Finset.sum_comm]; refine Finset.sum_congr rfl fun y _ => ?_
      rcases ((fstMarginal Psw).nonneg y).eq_or_lt with h0 | hy
      · have h0' : ∀ x, Pxy.p (x, y) = 0 := fun x =>
          le_antisymm ((le_sndMarginal Pxy x y).trans (by rw [← hfs Pxy, h0])) (Pxy.nonneg _)
        simp [← h0, h0']
      · have hμy := absCont_fst (absCont_map Prod.swap hQ_xy_ac) y hy; unfold kl2; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [condSnd_p_of_pos Psw hy x, condSnd_p_of_pos μsw hμy x, hsw Pxy, hsw μ, hfs Pxy, hfs μ]
        rcases (Pxy.nonneg (x, y)).eq_or_lt with h0 | hxy
        · simp [← h0]
        · have hy' : 0 < (sndMarginal Pxy).p y := hfs Pxy ▸ hy
          have hne : Pxy.p (x, y) / (sndMarginal Pxy).p y ≠ 0 := by positivity
          simp only [hne, ↓reduceIte]; field_simp [ne_of_gt hy']; ring
    linarith
  -- Combine `hTkl_ω + hTH_ω` pointwise and apply `hhalf_sum`!
  let gF : (Fin t → (X × Y) × Bool) → ℝ := fun ω => if P1.p ω = 0 then 0 else P1.p ω *
    (Real.logb 2 ((J.p ((ω i).1, (mkSideR C i ω, leafIdx ω)) / Pxy.p (ω i).1) /
      (Jxm.p ((ω i).1.1, (mkSideR C i ω, leafIdx ω)) / (fstMarginal Pxy).p (ω i).1.1)) +
     Real.logb 2 ((Pxy.p (ω i).1 / (fstMarginal Pxy).p (ω i).1.1) / (μ.p (ω i).1 / (fstMarginal μ).p (ω i).1.1)))
  let gT : (Fin t → (X × Y) × Bool) → ℝ := fun ω => if P1.p ω = 0 then 0 else P1.p ω *
    (Real.logb 2 ((J.p ((ω i).1, (mkSideR C i ω, leafIdx ω)) / Pxy.p (ω i).1) /
      (Jym.p ((ω i).1.2, (mkSideR C i ω, leafIdx ω)) / (sndMarginal Pxy).p (ω i).1.2)) +
     Real.logb 2 ((Pxy.p (ω i).1 / (sndMarginal Pxy).p (ω i).1.2) / (μ.p (ω i).1 / (sndMarginal μ).p (ω i).1.2)))
  have hsum_eq : (∑ ω, if P1.p ω = 0 then 0 else P1.p ω * Real.logb 2
        (((mapProbDist (fun ω' => (mkPrefixS C i.1 ω', (ω' i).1)) P1).p (mkPrefixS C i.1 ω, (ω i).1) /
          (mapProbDist (mkPrefixS C i.1) P1).p (mkPrefixS C i.1 ω)) /
         ((mapProbDist (fun ω' => (mkPrefixS C i.1 ω', (ω' i).1)) Q).p (mkPrefixS C i.1 ω, (ω i).1) /
          (mapProbDist (mkPrefixS C i.1) Q).p (mkPrefixS C i.1 ω)))) +
      (∑ ω, if P1.p ω = 0 then 0 else P1.p ω * Real.logb 2
        (((mapProbDist (fun ω' => (leafIdx ω', mkPrefixS C (i.1 + 1) ω')) P1).p (leafIdx ω, mkPrefixS C (i.1 + 1) ω) /
          (mapProbDist (mkPrefixS C (i.1 + 1)) P1).p (mkPrefixS C (i.1 + 1) ω)) /
         ((mapProbDist (fun ω' => (leafIdx ω', mkPrefixS C i.1 ω')) P1).p (leafIdx ω, mkPrefixS C i.1 ω) /
          (mapProbDist (mkPrefixS C i.1) P1).p (mkPrefixS C i.1 ω)))) =
      (∑ ω, if (ω i).2 = false then gF ω else 0) + (∑ ω, if (ω i).2 = true then gT ω else 0) := by
    have hcancel : ∀ a b c d e f g h : ℝ, 0 < a → 0 < b → 0 < c → 0 < d → 0 < e → 0 < f → 0 < g → 0 < h →
        Real.logb 2 (((1 / 2) * d / ((1 / 2) * e)) / (g / h)) +
          Real.logb 2 (((1 / 2) * a / ((1 / 2) * d)) / ((1 / 2) * b / ((1 / 2) * e))) =
        Real.logb 2 ((a / c) / (b / f)) + Real.logb 2 ((c / f) / (g / h)) :=
      fun a b c d e f g h ha hb hc hd he hf hg hh => by
        rw [← Real.logb_mul (by positivity) (by positivity), ← Real.logb_mul (by positivity) (by positivity)]
        congr 1; field_simp [ne_of_gt ha, ne_of_gt hb, ne_of_gt hc, ne_of_gt hd, ne_of_gt he, ne_of_gt hf,
          ne_of_gt hg, ne_of_gt hh]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun ω _ => ?_
    rcases (P1.nonneg ω).eq_or_lt with h0 | hω
    · simp [← h0, gF, gT]
    · have hJ := mapProbDist_apply_pos (fun ω' => ((ω' i).1, (mkSideR C i ω', leafIdx ω'))) P1 hω
      have hJxm := mapProbDist_apply_pos (fun ω' => ((ω' i).1.1, (mkSideR C i ω', leafIdx ω'))) P1 hω
      have hJym := mapProbDist_apply_pos (fun ω' => ((ω' i).1.2, (mkSideR C i ω', leafIdx ω'))) P1 hω
      have hPxy := mapProbDist_apply_pos (fun ω' => (ω' i).1) P1 hω
      have hPxyr := mapProbDist_apply_pos (fun ω' => ((ω' i).1, mkSideR C i ω')) P1 hω
      have hPxr := mapProbDist_apply_pos (fun ω' => ((ω' i).1.1, mkSideR C i ω')) P1 hω
      have hPyr := mapProbDist_apply_pos (fun ω' => ((ω' i).1.2, mkSideR C i ω')) P1 hω
      have hPx := lt_of_lt_of_le hPxy (le_fstMarginal Pxy _ _); have hPy := lt_of_lt_of_le hPxy (le_sndMarginal Pxy _ _)
      have hμ := hQ_xy_ac _ hPxy
      have hμx := lt_of_lt_of_le hμ (le_fstMarginal μ _ _); have hμy := lt_of_lt_of_le hμ (le_sndMarginal μ _ _)
      rw [hQ_ratio ω hω, hP1_Si ω, hP1_SiXY ω, hP1_MSi ω, hP1_Sn ω, hP1_MSn ω]
      cases hb : (ω i).2
      · simp only [ne_of_gt hω, ↓reduceIte, Bool.false_eq_true, add_zero, gF]
        rw [← mul_add, hcancel _ _ _ _ _ _ _ _ hJ hJxm hPxy hPxyr hPxr hPx hμ hμx]
      · simp only [ne_of_gt hω, ↓reduceIte, Bool.true_eq_false, zero_add, gT]
        rw [← mul_add, hcancel _ _ _ _ _ _ _ _ hJ hJym hPxy hPxyr hPyr hPy hμ hμy]
  have hF_inv : ∀ ω, gF (flip ω) = gF ω := fun ω => by
    unfold gF; simp only [hflip_P1 ω, hflip_xy ω i, (hflip_side ω).1, (hflip_side ω).2]
  have hT_inv : ∀ ω, gT (flip ω) = gT ω := fun ω => by
    unfold gT; simp only [hflip_P1 ω, hflip_xy ω i, (hflip_side ω).1, (hflip_side ω).2]
  have hF_split : ∑ ω, gF ω =
      (∑ ω, if P1.p ω = 0 then 0 else P1.p ω * Real.logb 2
        ((J.p ((ω i).1, (mkSideR C i ω, leafIdx ω)) / Pxy.p (ω i).1) /
         (Jxm.p ((ω i).1.1, (mkSideR C i ω, leafIdx ω)) / (mapProbDist (fun ω' => (ω' i).1.1) P1).p (ω i).1.1))) +
      (∑ ω, if P1.p ω = 0 then 0 else P1.p ω * Real.logb 2
        ((Pxy.p (ω i).1 / (fstMarginal Pxy).p (ω i).1.1) / (μ.p (ω i).1 / (fstMarginal μ).p (ω i).1.1))) := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun ω _ => by
      dsimp only [gF]; rw [hfstP]; split_ifs <;> ring
  have hT_split : ∑ ω, gT ω =
      (∑ ω, if P1.p ω = 0 then 0 else P1.p ω * Real.logb 2
        ((J.p ((ω i).1, (mkSideR C i ω, leafIdx ω)) / Pxy.p (ω i).1) /
         (Jym.p ((ω i).1.2, (mkSideR C i ω, leafIdx ω)) / (mapProbDist (fun ω' => (ω' i).1.2) P1).p (ω i).1.2))) +
      (∑ ω, if P1.p ω = 0 then 0 else P1.p ω * Real.logb 2
        ((Pxy.p (ω i).1 / (sndMarginal Pxy).p (ω i).1.2) / (μ.p (ω i).1 / (sndMarginal μ).p (ω i).1.2))) := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun ω _ => by
      dsimp only [gT]; rw [hsndP]; split_ifs <;> ring
  rw [hTkl_ω, hTH_ω, hsum_eq, hhalf_sum gF hF_inv false, hhalf_sum gT hT_inv true, hF_split, hT_split, hInfo_ω]
  linarith

/-- **`JY12` Claim 8 (Good Unconditioned Coordinate Extraction via `S_k` Telescoping):**
Given `π` with `π.ccCost ≤ B`, `2 * C.card ≤ t`, `0 < δ₁`, and `Pr[T_C] > 2^(-δ₁ t)`,
extracts `j ∉ C` whose `SubnormData` satisfies `kl2 D.xyDist μ < 8 δ₁` and
`I(X_j¹ : R_j¹ M¹ | Y_j¹) + I(Y_j¹ : R_j¹ M¹ | X_j¹) < 16 δ₁ (B / (δ₁ t) + 1)`. -/
theorem jy12_claim8_good_coord {X Y Z : Type} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    {t B : ℕ} (R : X → Y → Z → Prop) (μ : ProbDist (X × Y))
    (π : DetCommProtocol (Fin t → X) (Fin t → Y) (Fin t → Z)) (hcc : π.ccCost ≤ B)
    (C : Finset (Fin t)) (hCcard : 2 * C.card ≤ t) (ht : 0 < t) {δ₁ : ℝ} (hδ₁ : 0 < δ₁)
    (hTgt : (2 : ℝ) ^ (-(δ₁ * (t : ℝ))) <
      evProb (iidProbDist t (prodProbDist μ (unifProbDist Bool)))
        (fun ω => ∀ i ∈ C, R (ω i).1.1 (ω i).1.2 (π.eval (fun l => (ω l).1.1) (fun l => (ω l).1.2) i))) :
    let Q := iidProbDist t (prodProbDist μ (unifProbDist Bool))
    let Tev : (Fin t → (X × Y) × Bool) → Prop := fun ω =>
      ∀ i ∈ C, R (ω i).1.1 (ω i).1.2 (π.eval (fun l => (ω l).1.1) (fun l => (ω l).1.2) i)
    have hTpos : 0 < evProb Q Tev := lt_trans (by positivity) hTgt
    have _ : Nonempty (Fin (detCommLeaves π (rectUniv _ _)).length) :=
      ⟨⟨0, detCommLeaves_length_pos π _⟩⟩
    ∃ (j : Fin t) (_ : j ∉ C)
      (D : SubnormData X Y (SideInfo X Y t × Fin (detCommLeaves π (rectUniv _ _)).length)),
      D.p = μ ∧ D.q = evProb Q Tev ∧
      D.jointXYM = mapProbDist (fun ω =>
        ((ω j).1, (mkSideR C j ω, leafIdxOf π (fun l => (ω l).1.1, fun l => (ω l).1.2))))
        (condEvDist Q Tev hTpos) ∧
      kl2 D.xyDist μ < 8 * δ₁ ∧
      (∑ xy : X × Y, D.xyDist.p xy *
        (kl2 (D.mCondXY xy) (D.mCondX xy.1) + kl2 (D.mCondXY xy) (D.mCondY xy.2))) <
        16 * δ₁ * ((B : ℝ) / (δ₁ * (t : ℝ)) + 1) := by
  let L := detCommLeaves π (rectUniv (Fin t → X) (Fin t → Y))
  let Q0 := prodProbDist μ (unifProbDist Bool); let Q := iidProbDist t Q0
  let Tev : (Fin t → (X × Y) × Bool) → Prop := fun ω =>
    ∀ i ∈ C, R (ω i).1.1 (ω i).1.2 (π.eval (fun l => (ω l).1.1) (fun l => (ω l).1.2) i)
  set pT := evProb Q Tev; have hTpos : 0 < pT := lt_trans (by positivity) hTgt
  let P1 := condEvDist Q Tev hTpos
  let leafIdx : (Fin t → (X × Y) × Bool) → Fin L.length := fun ω =>
    leafIdxOf π (fun l => (ω l).1.1, fun l => (ω l).1.2)
  have hLpos : 0 < L.length := detCommLeaves_length_pos π _
  let _ : Nonempty (Fin L.length) := ⟨⟨0, hLpos⟩⟩
  have hP1_ac : AbsCont P1 Q := fun ω hω => by
    unfold P1 condEvDist at hω; dsimp only at hω; split_ifs at hω
    · exact (div_pos_iff_of_pos_right hTpos).mp hω
    · exact absurd hω (lt_irrefl 0)
  have hkl_P1 : kl2 P1 Q < δ₁ * (t : ℝ) := by
    refine (kl2_le_of_ratio_le (by positivity : 0 < 1 / pT) fun ω => by
      unfold P1 condEvDist; dsimp only; split_ifs
      · rw [one_div_mul_eq_div]
      · exact mul_nonneg (by positivity) (Q.nonneg ω)).trans_lt ?_
    have hlt : 1 / pT < (2 : ℝ) ^ (δ₁ * (t : ℝ)) := by
      rw [one_div, inv_lt_comm₀ hTpos (by positivity), ← Real.rpow_neg (by norm_num)]; exact hTgt
    calc Real.logb 2 (1 / pT) < Real.logb 2 ((2 : ℝ) ^ (δ₁ * (t : ℝ))) :=
          Real.logb_lt_logb (by norm_num) (by positivity) hlt
      _ = δ₁ * (t : ℝ) := Real.logb_rpow (by norm_num) (by norm_num)
  have hQ_marg : ∀ i : Fin t, mapProbDist (fun ω : Fin t → (X × Y) × Bool => ω i) Q = Q0 := iid_coord_marg (t := t) Q0
  have hQ_xy : ∀ i : Fin t, mapProbDist (fun ω : Fin t → (X × Y) × Bool => (ω i).1) Q = μ := iid_coord_xy_marg μ
  have hsum_A : ∑ i ∈ Finset.univ \ C, kl2 (mapProbDist (fun ω => (ω i).1) P1) μ < δ₁ * (t : ℝ) := by
    have hstep : ∀ i : Fin t,
        kl2 (mapProbDist (fun ω => (ω i).1) P1) μ ≤ kl2 (mapProbDist (fun ω => ω i) P1) Q0 := fun i => by
      have haci : AbsCont (mapProbDist (fun ω => ω i) P1) Q0 := hQ_marg i ▸ absCont_map _ hP1_ac
      have hm : fstMarginal (mapProbDist (fun ω => ω i) P1) = mapProbDist (fun ω => (ω i).1) P1 := by
        simpa [Prod.eta] using fstMarginal_map_pair (fun ω => (ω i).1) (fun ω => (ω i).2) P1
      have hge := kl2_prod_ge_add haci; rw [hm] at hge
      linarith [kl2_nonneg (fun _ _ => by unfold unifProbDist; simp [Fintype.card_bool] :
        AbsCont (sndMarginal (mapProbDist (fun ω => ω i) P1)) (unifProbDist Bool))]
    calc ∑ i ∈ Finset.univ \ C, kl2 (mapProbDist (fun ω => (ω i).1) P1) μ
        ≤ ∑ i : Fin t, kl2 (mapProbDist (fun ω => (ω i).1) P1) μ := Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.subset_univ _) fun i _ _ => kl2_nonneg (hQ_xy i ▸ absCont_map _ hP1_ac)
      _ ≤ ∑ i : Fin t, kl2 (mapProbDist (fun ω => ω i) P1) Q0 := Finset.sum_le_sum fun i _ => hstep i
      _ ≤ kl2 P1 Q := kl2_iid_superadd t P1 Q0 hP1_ac
      _ < δ₁ * (t : ℝ) := hkl_P1
  let Ps : ℕ → ProbDist (SideInfo X Y t) := fun k => mapProbDist (mkPrefixS C k) P1
  let Qs : ℕ → ProbDist (SideInfo X Y t) := fun k => mapProbDist (mkPrefixS C k) Q
  have hS_inj : Function.Injective (mkPrefixS C t (X := X) (Y := Y)) := fun ω₁ ω₂ h => funext fun l => by
    have hl := congrFun h l; unfold mkPrefixS at hl; simp only [l.2, or_true, ↓reduceIte] at hl
    have hxy := Option.some.inj (congrArg Prod.snd hl); have hu := Option.some.inj (congrArg Prod.fst hl)
    have hb : (ω₁ l).2 = (ω₂ l).2 := by
      unfold mkU at hu; cases h1 : (ω₁ l).2 <;> cases h2 : (ω₂ l).2 <;> simp [h1, h2] at hu ⊢
    exact Prod.ext hxy hb
  have hS_step : ∀ (k : ℕ) (hk : k < t), kl2 (Ps (k + 1)) (Qs (k + 1)) = kl2 (Ps k) (Qs k) +
      ∑ s : SideInfo X Y t, (Ps k).p s *
        kl2 (condSnd (mapProbDist (fun ω => (mkPrefixS C k ω, (ω ⟨k, hk⟩).1)) P1) s)
            (condSnd (mapProbDist (fun ω => (mkPrefixS C k ω, (ω ⟨k, hk⟩).1)) Q) s) := by
    intro k hk; let i : Fin t := ⟨k, hk⟩
    let eP := mapProbDist (fun ω => (mkPrefixS C k ω, (ω i).1)) P1
    let eQ := mapProbDist (fun ω => (mkPrefixS C k ω, (ω i).1)) Q
    let upd : SideInfo X Y t × (X × Y) → SideInfo X Y t := fun p l => if l = i then ((p.1 i).1, some p.2) else p.1 l
    have hcomp : upd ∘ (fun ω => (mkPrefixS C k ω, (ω i).1)) = mkPrefixS C (k + 1) :=
      funext fun ω => funext fun l => by
        dsimp only [Function.comp, upd, mkPrefixS]; by_cases hli : l = i
        · subst hli; simp [i]
        · have hlt : l.1 < k + 1 ↔ l.1 < k := by have : l.1 ≠ k := fun h => hli (Fin.ext h); omega
          rw [ite_eq_right_iff.mpr fun hp => absurd hp hli]
          exact Prod.ext rfl (if_congr (or_congr_right hlt.symm) rfl rfl)
    have hinj : ∀ p₁ p₂, (0 < eP.p p₁ ∨ 0 < eQ.p p₁) → (0 < eP.p p₂ ∨ 0 < eQ.p p₂) →
        upd p₁ = upd p₂ → p₁ = p₂ := fun p₁ p₂ h1 h2 heq => by
      have hω : ∀ p, (0 < eP.p p ∨ 0 < eQ.p p) → ∃ ω, mkPrefixS C k ω = p.1 ∧ (ω i).1 = p.2 := fun p hp => by
        rcases hp with h | h
        · obtain ⟨ω, _, hω⟩ := Finset.exists_ne_zero_of_sum_ne_zero (ne_of_gt h)
          have h' : (mkPrefixS C k ω, (ω i).1) = p := by by_contra hn; simp [hn] at hω
          exact ⟨ω, congrArg Prod.fst h', congrArg Prod.snd h'⟩
        · obtain ⟨ω, _, hω⟩ := Finset.exists_ne_zero_of_sum_ne_zero (ne_of_gt h)
          have h' : (mkPrefixS C k ω, (ω i).1) = p := by by_contra hn; simp [hn] at hω
          exact ⟨ω, congrArg Prod.fst h', congrArg Prod.snd h'⟩
      obtain ⟨ω₁, h1a, h1b⟩ := hω p₁ h1; obtain ⟨ω₂, h2a, h2b⟩ := hω p₂ h2
      have hcon : (p₁.1 i).1 = (p₂.1 i).1 ∧ p₁.2 = p₂.2 := by simpa [upd] using congrFun heq i
      refine Prod.ext (funext fun l => ?_) hcon.2
      by_cases hli : l = i
      · subst hli; have hfst := hcon.1
        rw [← congrFun h1a i, ← congrFun h2a i] at hfst ⊢; unfold mkPrefixS at hfst ⊢
        by_cases hiC : i ∈ C
        · rw [ite_eq_left_iff.mpr fun hn => absurd (Or.inl hiC) hn,
            ite_eq_left_iff.mpr fun hn => absurd (Or.inl hiC) hn, h1b, h2b, hcon.2]; exact Prod.ext hfst rfl
        · have hn : ¬ (i ∈ C ∨ i.1 < k) := by simp [hiC, i]
          rw [ite_eq_right_iff.mpr fun hp => absurd hp hn,
            ite_eq_right_iff.mpr fun hp => absurd hp hn]; exact Prod.ext hfst rfl
      · simpa [upd, hli] using congrFun heq l
    have hkl_eq : kl2 (Ps (k + 1)) (Qs (k + 1)) = kl2 eP eQ := by
      unfold Ps Qs; rw [← hcomp, ← mapProbDist_comp_eq upd _ P1, ← mapProbDist_comp_eq upd _ Q]
      exact kl2_map_inj upd hinj
    rw [hkl_eq, kl2_cond_chain (absCont_map _ hP1_ac)]; dsimp only [eP, eQ, Ps, Qs]
    have hmP : fstMarginal (mapProbDist (fun ω => (mkPrefixS C k ω, (ω i).1)) P1) = mapProbDist (mkPrefixS C k) P1 := by
      rw [mapProbDist_congr_dec _ _]; exact fstMarginal_map_pair _ _ P1
    have hmQ : fstMarginal (mapProbDist (fun ω => (mkPrefixS C k ω, (ω i).1)) Q) = mapProbDist (mkPrefixS C k) Q := by
      rw [mapProbDist_congr_dec _ _]; exact fstMarginal_map_pair _ _ Q
    rw [hmP, hmQ]
  have htel_kl : kl2 P1 Q = kl2 (Ps 0) (Qs 0) + ∑ i : Fin t, ∑ s : SideInfo X Y t, (Ps i.1).p s *
      kl2 (condSnd (mapProbDist (fun ω => (mkPrefixS C i.1 ω, (ω i).1)) P1) s)
          (condSnd (mapProbDist (fun ω => (mkPrefixS C i.1 ω, (ω i).1)) Q) s) := by
    have haux : ∀ m (_ : m ≤ t), kl2 (Ps m) (Qs m) = kl2 (Ps 0) (Qs 0) +
        ∑ i ∈ Finset.univ.filter fun i : Fin t => i.1 < m, ∑ s : SideInfo X Y t, (Ps i.1).p s *
          kl2 (condSnd (mapProbDist (fun ω => (mkPrefixS C i.1 ω, (ω i).1)) P1) s)
              (condSnd (mapProbDist (fun ω => (mkPrefixS C i.1 ω, (ω i).1)) Q) s) := fun m => by
      induction m with
      | zero => intro _; simp
      | succ m ih =>
          intro hm; rw [hS_step m (by omega), ih (by omega), add_assoc]; congr 1
          have hfi : (Finset.univ.filter fun i : Fin t => i.1 < m + 1) =
              insert ⟨m, by omega⟩ (Finset.univ.filter fun i : Fin t => i.1 < m) := by
            ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]; omega
          rw [hfi, Finset.sum_insert (by simp), add_comm]
    have h := haux t le_rfl; simp only [Fin.is_lt, Finset.filter_true] at h
    rwa [show kl2 (Ps t) (Qs t) = kl2 P1 Q from kl2_map_inj _ fun _ _ _ _ heq => hS_inj heq] at h
  have htel_H : condEntropy2 (mapProbDist (fun ω => (leafIdx ω, mkPrefixS C 0 ω)) P1) -
      condEntropy2 (mapProbDist (fun ω => (leafIdx ω, mkPrefixS C t ω)) P1) =
      ∑ i : Fin t, (condEntropy2 (mapProbDist (fun ω => (leafIdx ω, mkPrefixS C i.1 ω)) P1) -
       condEntropy2 (mapProbDist (fun ω => (leafIdx ω, mkPrefixS C (i.1 + 1) ω)) P1)) := by
    have haux : ∀ m (_ : m ≤ t), condEntropy2 (mapProbDist (fun ω => (leafIdx ω, mkPrefixS C 0 ω)) P1) -
        condEntropy2 (mapProbDist (fun ω => (leafIdx ω, mkPrefixS C m ω)) P1) =
        ∑ i ∈ Finset.univ.filter fun i : Fin t => i.1 < m,
          (condEntropy2 (mapProbDist (fun ω => (leafIdx ω, mkPrefixS C i.1 ω)) P1) -
           condEntropy2 (mapProbDist (fun ω => (leafIdx ω, mkPrefixS C (i.1 + 1) ω)) P1)) := fun m => by
      induction m with
      | zero => intro _; simp
      | succ m ih =>
          intro hm; have hfi : (Finset.univ.filter fun i : Fin t => i.1 < m + 1) =
              insert ⟨m, by omega⟩ (Finset.univ.filter fun i : Fin t => i.1 < m) := by
            ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]; omega
          rw [hfi, Finset.sum_insert (by simp), ← ih (by omega)]; ring
    simpa only [Fin.is_lt, Finset.filter_true] using haux t le_rfl
  let infoSum : Fin t → ℝ := fun i =>
    let J := mapProbDist (fun ω => ((ω i).1, (mkSideR C i ω, leafIdx ω))) P1
    let Jxm := mapProbDist (fun ω => ((ω i).1.1, (mkSideR C i ω, leafIdx ω))) P1
    let Jym := mapProbDist (fun ω => ((ω i).1.2, (mkSideR C i ω, leafIdx ω))) P1
    ∑ xy : X × Y, (fstMarginal J).p xy *
      (kl2 (condSnd J xy) (condSnd Jxm xy.1) + kl2 (condSnd J xy) (condSnd Jym xy.2))
  have hsum_I : ∑ i ∈ Finset.univ \ C, infoSum i < 2 * (δ₁ * (t : ℝ) + (B : ℝ)) := by
    have hkl0_nn : 0 ≤ kl2 (Ps 0) (Qs 0) := kl2_nonneg (absCont_map _ hP1_ac)
    have hH0_le : condEntropy2 (mapProbDist (fun ω => (leafIdx ω, mkPrefixS C 0 ω)) P1) ≤ (B : ℝ) := by
      refine (condEntropy2_le_logb2_card _).trans ?_; rw [Fintype.card_fin]
      have hlen : (L.length : ℝ) ≤ (2 : ℝ) ^ B := by
        exact_mod_cast (detCommLeaves_length_le π (rectUniv _ _)).trans (Nat.pow_le_pow_right (by norm_num) hcc)
      calc Real.logb 2 (L.length : ℝ) ≤ Real.logb 2 ((2 : ℝ) ^ B) :=
            Real.logb_le_logb_of_le (by norm_num) (Nat.cast_pos.mpr hLpos) hlen
        _ = (B : ℝ) := by rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
    have hHt_nn := condEntropy2_nonneg (mapProbDist (fun ω => (leafIdx ω, mkPrefixS C t ω)) P1)
    have hkl_nn : ∀ i : Fin t, 0 ≤ ∑ s : SideInfo X Y t, (Ps i.1).p s *
        kl2 (condSnd (mapProbDist (fun ω => (mkPrefixS C i.1 ω, (ω i).1)) P1) s)
            (condSnd (mapProbDist (fun ω => (mkPrefixS C i.1 ω, (ω i).1)) Q) s) := fun i =>
      Finset.sum_nonneg fun s _ => by
        rcases ((Ps i.1).nonneg s).eq_or_lt with h0 | hs
        · simp [← h0]
        · have hs' : 0 < (fstMarginal (mapProbDist (fun ω => (mkPrefixS C i.1 ω, (ω i).1)) P1)).p s := by
            rw [mapProbDist_congr_dec _ _, fstMarginal_map_pair]; exact hs
          exact mul_nonneg hs.le (kl2_nonneg (absCont_condSnd (absCont_map _ hP1_ac) hs'))
    have hH_nn : ∀ i : Fin t, 0 ≤ condEntropy2 (mapProbDist (fun ω => (leafIdx ω, mkPrefixS C i.1 ω)) P1) -
        condEntropy2 (mapProbDist (fun ω => (leafIdx ω, mkPrefixS C (i.1 + 1) ω)) P1) := fun i => by
      let dropAt : SideInfo X Y t → SideInfo X Y t := fun s l => if l = i ∧ i ∉ C then ((s i).1, none) else s l
      have hcomp : mapProbDist (fun p => (p.1, dropAt p.2))
          (mapProbDist (fun ω => (leafIdx ω, mkPrefixS C (i.1 + 1) ω)) P1) =
          mapProbDist (fun ω => (leafIdx ω, mkPrefixS C i.1 ω)) P1 := by
        rw [mapProbDist_comp_eq]; congr 1; funext ω; refine Prod.ext rfl (funext fun l => ?_)
        dsimp only [Function.comp, dropAt, mkPrefixS]; by_cases hli : l = i
        · subst hli; by_cases hiC : l ∈ C <;> simp [hiC]
        · have hlt : l.1 < i.1 + 1 ↔ l.1 < i.1 := by have : l.1 ≠ i.1 := fun h => hli (Fin.ext h); omega
          rw [ite_eq_right_iff.mpr fun hp => absurd hp.1 hli]
          exact Prod.ext rfl (if_congr (or_congr_right hlt) rfl rfl)
      have hle : condEntropy2 (mapProbDist (fun ω => (leafIdx ω, mkPrefixS C (i.1 + 1) ω)) P1) ≤
          condEntropy2 (mapProbDist (fun ω => (leafIdx ω, mkPrefixS C i.1 ω)) P1) :=
        (condEntropy2_le_of_map _ dropAt).trans_eq
          (congrArg condEntropy2 ((mapProbDist_congr_dec _ _ _ _).trans (hcomp.trans (mapProbDist_congr_dec _ _ _ _))))
      linarith
    have hhalf : (1 / 2 : ℝ) * ∑ i ∈ Finset.univ \ C, infoSum i ≤
        (∑ i : Fin t, ∑ s : SideInfo X Y t, (Ps i.1).p s *
          kl2 (condSnd (mapProbDist (fun ω => (mkPrefixS C i.1 ω, (ω i).1)) P1) s)
              (condSnd (mapProbDist (fun ω => (mkPrefixS C i.1 ω, (ω i).1)) Q) s)) +
        ∑ i : Fin t, (condEntropy2 (mapProbDist (fun ω => (leafIdx ω, mkPrefixS C i.1 ω)) P1) -
          condEntropy2 (mapProbDist (fun ω => (leafIdx ω, mkPrefixS C (i.1 + 1) ω)) P1)) := by
      rw [Finset.mul_sum]
      refine (Finset.sum_le_sum fun i hi => jy12_coord_step_bound R μ π C i (Finset.mem_sdiff.mp hi).2 hTpos).trans ?_
      rw [Finset.sum_add_distrib]
      exact add_le_add (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ => hkl_nn i)
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ => hH_nn i)
    linarith
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht
  set c_avg : ℝ := (B : ℝ) / (δ₁ * (t : ℝ)); have hc_nn : 0 ≤ c_avg := by positivity
  have hsum_comb : ∑ i ∈ Finset.univ \ C,
      (kl2 (mapProbDist (fun ω => (ω i).1) P1) μ / (8 * δ₁) + infoSum i / (16 * δ₁ * (c_avg + 1))) <
      ((Finset.univ \ C).card : ℝ) := by
    rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_div]
    have h1 : (∑ i ∈ Finset.univ \ C, kl2 (mapProbDist (fun ω => (ω i).1) P1) μ) / (8 * δ₁) < (t : ℝ) / 8 := by
      rw [div_lt_iff₀ (by positivity)]; linarith
    have h2 : (∑ i ∈ Finset.univ \ C, infoSum i) / (16 * δ₁ * (c_avg + 1)) < (t : ℝ) / 8 := by
      rw [div_lt_iff₀ (by positivity)]
      have hId : (t : ℝ) / 8 * (16 * δ₁ * (c_avg + 1)) = 2 * (δ₁ * (t : ℝ) + (B : ℝ)) := by
        dsimp only [c_avg]; field_simp [ne_of_gt hδ₁, ne_of_gt ht_pos]; ring
      linarith
    have hcard_ge : (t : ℝ) / 2 ≤ ((Finset.univ \ C).card : ℝ) := by
      have hsc : (Finset.univ \ C).card = t - C.card := by
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
      rw [hsc]; have : (t : ℝ) ≤ 2 * ((t - C.card : ℕ) : ℝ) := by exact_mod_cast (by omega : t ≤ 2 * (t - C.card))
      linarith
    linarith
  have hex : ∃ j ∈ Finset.univ \ C,
      kl2 (mapProbDist (fun ω => (ω j).1) P1) μ / (8 * δ₁) + infoSum j / (16 * δ₁ * (c_avg + 1)) < 1 := by
    by_contra hall; push Not at hall
    have hge : ((Finset.univ \ C).card : ℝ) ≤ _ :=
      (by simp [Finset.sum_const, nsmul_eq_mul] :
        ((Finset.univ \ C).card : ℝ) = ∑ _ ∈ Finset.univ \ C, (1 : ℝ)) ▸ Finset.sum_le_sum hall
    linarith
  obtain ⟨j, hjS, hjlt⟩ := hex; have hjC : j ∉ C := (Finset.mem_sdiff.mp hjS).2
  obtain ⟨D, hDp, hDq, hDjoint⟩ := jy12_claim7_subnorm_embed R μ π C j hjC hTpos
  have hDxy : D.xyDist = mapProbDist (fun ω => (ω j).1) P1 := by
    unfold SubnormData.xyDist; rw [hDjoint, mapProbDist_congr_dec _ _]; exact fstMarginal_map_pair _ _ P1
  have hDinfo : (∑ xy : X × Y, D.xyDist.p xy *
      (kl2 (D.mCondXY xy) (D.mCondX xy.1) + kl2 (D.mCondXY xy) (D.mCondY xy.2))) = infoSum j := by
    dsimp only [infoSum]
    have hxm : D.xmDist = mapProbDist (fun ω => ((ω j).1.1, (mkSideR C j ω, leafIdx ω))) P1 := by
      ext ⟨x, rm⟩; dsimp only [SubnormData.xmDist]; simp_rw [hDjoint]; unfold mapProbDist; dsimp only
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ω _ => ?_
      by_cases h : (ω j).1.1 = x ∧ (mkSideR C j ω, leafIdx ω) = rm
      · refine (Finset.sum_eq_single_of_mem (ω j).1.2 (Finset.mem_univ _) fun y _ hne => ?_).trans ?_
        · have hne' : ((ω j).1, (mkSideR C j ω, leafIdx ω)) ≠ ((x, y), rm) := fun hp =>
            hne.symm (congrArg (fun p => p.1.2) hp)
          dsimp only [leafIdx] at hne' ⊢; simp only [hne', ↓reduceIte]
        · have h1 : ((ω j).1, (mkSideR C j ω, leafIdx ω)) = ((x, (ω j).1.2), rm) :=
            Prod.ext (Prod.ext h.1 rfl) h.2
          have h2 : ((ω j).1.1, (mkSideR C j ω, leafIdx ω)) = (x, rm) := Prod.ext h.1 h.2
          dsimp only [leafIdx] at h1 h2 ⊢; simp only [h1, h2, ↓reduceIte]; rfl
      · have h2 : ((ω j).1.1, (mkSideR C j ω, leafIdx ω)) ≠ (x, rm) := fun hp =>
          h ⟨congrArg Prod.fst hp, congrArg Prod.snd hp⟩
        dsimp only [leafIdx] at h2 ⊢; simp only [h2, ↓reduceIte]
        exact Finset.sum_eq_zero fun y _ => by
          have h1 : ((ω j).1, (mkSideR C j ω, leafIdx ω)) ≠ ((x, y), rm) := fun hp =>
            h ⟨congrArg (fun p => p.1.1) hp, congrArg Prod.snd hp⟩
          dsimp only [leafIdx] at h1 ⊢; simp only [h1, ↓reduceIte]
    have hym : D.ymDist = mapProbDist (fun ω => ((ω j).1.2, (mkSideR C j ω, leafIdx ω))) P1 := by
      ext ⟨y, rm⟩; dsimp only [SubnormData.ymDist]; simp_rw [hDjoint]; unfold mapProbDist; dsimp only
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ω _ => ?_
      by_cases h : (ω j).1.2 = y ∧ (mkSideR C j ω, leafIdx ω) = rm
      · refine (Finset.sum_eq_single_of_mem (ω j).1.1 (Finset.mem_univ _) fun x _ hne => ?_).trans ?_
        · have hne' : ((ω j).1, (mkSideR C j ω, leafIdx ω)) ≠ ((x, y), rm) := fun hp =>
            hne.symm (congrArg (fun p => p.1.1) hp)
          dsimp only [leafIdx] at hne' ⊢; simp only [hne', ↓reduceIte]
        · have h1 : ((ω j).1, (mkSideR C j ω, leafIdx ω)) = (((ω j).1.1, y), rm) :=
            Prod.ext (Prod.ext rfl h.1) h.2
          have h2 : ((ω j).1.2, (mkSideR C j ω, leafIdx ω)) = (y, rm) := Prod.ext h.1 h.2
          dsimp only [leafIdx] at h1 h2 ⊢; simp only [h1, h2, ↓reduceIte]; rfl
      · have h2 : ((ω j).1.2, (mkSideR C j ω, leafIdx ω)) ≠ (y, rm) := fun hp =>
          h ⟨congrArg Prod.fst hp, congrArg Prod.snd hp⟩
        dsimp only [leafIdx] at h2 ⊢; simp only [h2, ↓reduceIte]
        exact Finset.sum_eq_zero fun x _ => by
          have h1 : ((ω j).1, (mkSideR C j ω, leafIdx ω)) ≠ ((x, y), rm) := fun hp =>
            h ⟨congrArg (fun p => p.1.2) hp, congrArg Prod.snd hp⟩
          dsimp only [leafIdx] at h1 ⊢; simp only [h1, ↓reduceIte]
    have hJeq : D.jointXYM = mapProbDist (fun ω => ((ω j).1, (mkSideR C j ω, leafIdx ω))) P1 :=
      hDjoint.trans (mapProbDist_congr_dec _ _ _ _)
    unfold SubnormData.xyDist SubnormData.mCondXY SubnormData.mCondX SubnormData.mCondY
    rw [hxm, hym, hJeq]
  have hA_nn : 0 ≤ kl2 D.xyDist μ := kl2_nonneg (hDxy ▸ hQ_xy j ▸ absCont_map _ hP1_ac)
  have hI_nn : 0 ≤ infoSum j := by
    rw [← hDinfo]; refine Finset.sum_nonneg fun xy _ => ?_
    rcases (D.xyDist.nonneg xy).eq_or_lt with h0 | hxy
    · simp [← h0]
    · have hacX : AbsCont (D.mCondXY xy) (D.mCondX xy.1) := fun m hm => by
        have hqx := lt_of_lt_of_le hxy (le_fstMarginal D.xyDist xy.1 xy.2)
        rw [SubnormData.mCondXY, condSnd_p_of_pos D.jointXYM hxy m] at hm
        have hm' : 0 < D.jointXYM.p (xy, m) := (div_pos_iff_of_pos_right hxy).mp hm
        have hxm_pos : 0 < D.xmDist.p (xy.1, m) := lt_of_lt_of_le hm'
          (Finset.single_le_sum (f := fun y => D.jointXYM.p ((xy.1, y), m))
            (fun _ _ => D.jointXYM.nonneg _) (Finset.mem_univ xy.2))
        have hfst : (fstMarginal D.xmDist).p xy.1 = (fstMarginal D.xyDist).p xy.1 := Finset.sum_comm
        unfold SubnormData.mCondX; rw [condSnd_p_of_pos D.xmDist (hfst ▸ hqx) m]; exact div_pos hxm_pos (hfst ▸ hqx)
      have hacY : AbsCont (D.mCondXY xy) (D.mCondY xy.2) := fun m hm => by
        have hqy := lt_of_lt_of_le hxy (le_sndMarginal D.xyDist xy.1 xy.2)
        rw [SubnormData.mCondXY, condSnd_p_of_pos D.jointXYM hxy m] at hm
        have hm' : 0 < D.jointXYM.p (xy, m) := (div_pos_iff_of_pos_right hxy).mp hm
        have hym_pos : 0 < D.ymDist.p (xy.2, m) := lt_of_lt_of_le hm'
          (Finset.single_le_sum (f := fun x => D.jointXYM.p ((x, xy.2), m))
            (fun _ _ => D.jointXYM.nonneg _) (Finset.mem_univ xy.1))
        have hfst : (fstMarginal D.ymDist).p xy.2 = (sndMarginal D.xyDist).p xy.2 := Finset.sum_comm
        unfold SubnormData.mCondY; rw [condSnd_p_of_pos D.ymDist (hfst ▸ hqy) m]; exact div_pos hym_pos (hfst ▸ hqy)
      exact mul_nonneg hxy.le (add_nonneg (kl2_nonneg hacX) (kl2_nonneg hacY))
  rw [← hDxy] at hjlt
  exact ⟨j, hjC, D, hDp, hDq, hDjoint,
    (div_lt_one (by positivity)).mp (by linarith [div_nonneg hI_nn (by positivity : 0 ≤ 16 * δ₁ * (c_avg + 1))]),
    hDinfo ▸ (div_lt_one (by positivity)).mp (by linarith [div_nonneg hA_nn (by positivity : 0 ≤ 8 * δ₁)])⟩

/-- **`JY12` Claim 6 (Inductive `r`-Coordinate Direct-Product Success Decay):**
For every `r ≤ ⌊(η² / 32) * t⌋₊`, extracts `C ⊆ Fin t` of size `r` with `Pr[∀ i ∈ C, succ_i] ≤ (1 - η)^r`. -/
theorem jy12_claim6_inductive_coords {X Y Z : Type} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    {t B : ℕ} (R : X → Y → Z → Prop) (μ : ProbDist (X × Y)) (z : Z)
    (π : DetCommProtocol (Fin t → X) (Fin t → Y) (Fin t → Z)) (hcc : π.ccCost ≤ B)
    {η ε_tilde δ s : ℝ} (hη0 : 0 < η) (hη33 : η < 1 / 33) (hεt_nn : 0 ≤ ε_tilde)
    (hβ : 33 * η < evProb μ (fun xy => RelUnique R xy.1 xy.2 z))
    (herr_gap : (δ + 22 * η) / (evProb μ (fun xy => RelUnique R xy.1 xy.2 z) - 33 * η) < ε_tilde)
    (hsrec : HasDistSmoothRectLB R μ z ε_tilde δ s)
    (hB : (B : ℝ) ≤ (η ^ 2 / 32) * (t : ℝ) * (s - 5 / η - 1)) :
    ∀ r : ℕ, (r : ℝ) ≤ (η ^ 2 / 32) * (t : ℝ) → ∃ C : Finset (Fin t), C.card = r ∧
      evProb (iidProbDist t (prodProbDist μ (unifProbDist Bool)))
        (fun ω => ∀ i ∈ C, R (ω i).1.1 (ω i).1.2 (π.eval (fun l => (ω l).1.1) (fun l => (ω l).1.2) i)) ≤
        (1 - η) ^ r := by
  set δ₁ : ℝ := η ^ 2 / 32; have hδ₁_pos : 0 < δ₁ := by positivity
  have hδ₁_le : δ₁ ≤ 1 / 2 := by dsimp only [δ₁]; nlinarith
  let Q := iidProbDist t (prodProbDist μ (unifProbDist Bool))
  let succ : Fin t → (Fin t → (X × Y) × Bool) → Prop := fun i ω =>
    R (ω i).1.1 (ω i).1.2 (π.eval (fun l => (ω l).1.1) (fun l => (ω l).1.2) i)
  intro r; induction r with
  | zero => intro _; exact ⟨∅, rfl, by simp [evProb_true]⟩
  | succ r ih =>
      intro hr1; obtain ⟨C, hCcard, hCprob⟩ := ih (by push_cast at hr1; linarith)
      have ht_pos : 0 < t := by
        by_contra h0; have ht0 := Nat.eq_zero_of_not_pos h0; subst ht0; push_cast at hr1; linarith
      have h2C : 2 * C.card ≤ t := by
        rw [hCcard]; exact_mod_cast (show ((2 * r : ℕ) : ℝ) ≤ (t : ℝ) by
          push_cast; have : (r : ℝ) ≤ (1 / 2 : ℝ) * (t : ℝ) := by
            nlinarith [Nat.cast_nonneg (α := ℝ) t, (by push_cast at hr1; linarith : (r : ℝ) ≤ δ₁ * (t : ℝ))]
          linarith)
      by_cases hsmall : evProb Q (fun ω => ∀ i ∈ C, succ i ω) ≤ (2 : ℝ) ^ (-(δ₁ * (t : ℝ)))
      · have hne : (Finset.univ \ C).Nonempty := by
          rw [Finset.nonempty_iff_ne_empty]; intro he; have h1 : (Finset.univ \ C).card = 0 := by simp [he]
          rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin] at h1; omega
        obtain ⟨j, hjS⟩ := hne; have hjC : j ∉ C := (Finset.mem_sdiff.mp hjS).2
        refine ⟨insert j C, by rw [Finset.card_insert_of_notMem hjC, hCcard], ?_⟩
        have hmon := evProb_mono Q (E₁ := fun ω => ∀ i ∈ insert j C, succ i ω)
          (E₂ := fun ω => ∀ i ∈ C, succ i ω) fun _ h i hi => h i (Finset.mem_insert_of_mem hi)
        have h2le : (2 : ℝ) ^ (-(δ₁ * (t : ℝ))) ≤ (1 - η) ^ (r + 1) := calc
          (2 : ℝ) ^ (-(δ₁ * (t : ℝ))) ≤ (2 : ℝ) ^ (-((r + 1 : ℕ) : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
          _ = (1 / 2 : ℝ) ^ (r + 1) := by rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, one_div, inv_pow]
          _ ≤ (1 - η) ^ (r + 1) := pow_le_pow_left₀ (by norm_num) (by linarith) _
        exact hmon.trans (hsmall.trans h2le)
      · have hTgt : (2 : ℝ) ^ (-(δ₁ * (t : ℝ))) < evProb Q (fun ω => ∀ i ∈ C, succ i ω) := not_le.mp hsmall
        obtain ⟨j, hjC, D, hDp, hDq, hDjoint, hkl_xy, hinfo⟩ :=
          jy12_claim8_good_coord R μ π hcc C h2C ht_pos hδ₁_pos hTgt
        let L := detCommLeaves π (rectUniv (Fin t → X) (Fin t → Y))
        let _ : Nonempty (Fin L.length) := ⟨⟨0, detCommLeaves_length_pos π _⟩⟩
        have huniq := detCommLeaves_existsUnique π (rectUniv (Fin t → X) (Fin t → Y))
        let out : SideInfo X Y t × Fin L.length → Z := fun rm => (L.get rm.2).2 j
        set c_info : ℝ := 16 * δ₁ * ((B : ℝ) / (δ₁ * (t : ℝ)) + 1)
        have hbd_s : 2 * c_info / η ^ 2 + 5 / η ≤ s := by
          have ht_r : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht_pos
          have heq : 2 * c_info / η ^ 2 + 5 / η = (B : ℝ) / (δ₁ * (t : ℝ)) + 1 + 5 / η := by
            dsimp only [c_info, δ₁]; field_simp [ne_of_gt hη0, ne_of_gt ht_r]; ring
          rw [heq]; linarith [(div_le_iff₀ (mul_pos hδ₁_pos ht_r)).mpr
            (by linarith : (B : ℝ) ≤ (s - 5 / η - 1) * (δ₁ * (t : ℝ)))]
        have herr_gt : η < evProb D.jointXYM (fun xym => ¬ R xym.1.1 xym.1.2 (out xym.2)) := by
          by_contra hle
          exact jy12_main_lemma5_sharp R out D z (by positivity) hη0 hη33 hεt_nn (hDp.symm ▸ hβ) (hDp.symm ▸ herr_gap)
            (by rw [hDp]; linarith [show 8 * δ₁ = η ^ 2 / 4 by dsimp only [δ₁]; ring])
            hinfo.le (not_lt.mp hle) ((hDp.symm ▸ hsrec).mono_c hbd_s)
        have hTpos : 0 < evProb Q (fun ω => ∀ i ∈ C, succ i ω) := lt_trans (by positivity) hTgt
        have hcond_eq : evProb D.jointXYM (fun xym => R xym.1.1 xym.1.2 (out xym.2)) =
            evProb Q (fun ω => ∀ i ∈ insert j C, succ i ω) / evProb Q (fun ω => ∀ i ∈ C, succ i ω) := by
          rw [hDjoint, evProb_map_eq, evProb_eq_probEvent]; unfold probEvent condEvDist; dsimp only
          conv_rhs => rw [evProb_eq_probEvent (E := fun ω => ∀ i ∈ insert j C, succ i ω)]
          unfold probEvent; rw [Finset.sum_div]; refine Finset.sum_congr rfl fun ω _ => ?_
          have hout : out (mkSideR C j ω, leafIdxOf π (fun l => (ω l).1.1, fun l => (ω l).1.2)) =
              π.eval (fun l => (ω l).1.1) (fun l => (ω l).1.2) j :=
            congrFun (huniq.2 _ _ (huniq.1 _ ⟨Finset.mem_univ _, Finset.mem_univ _⟩).choose_spec.1) j
          by_cases hC : ∀ i ∈ C, succ i ω
          · by_cases hj : succ j ω
            · have hins : ∀ i ∈ insert j C, succ i ω := fun i hi => by
                rcases Finset.mem_insert.mp hi with rfl | hiC; exact hj; exact hC i hiC
              rw [ite_of_true (hout.symm ▸ hj), ite_of_true hC, ite_of_true hins]
            · have hins : ¬ ∀ i ∈ insert j C, succ i ω := fun h => hj (h j (Finset.mem_insert_self j C))
              rw [ite_of_false (hout.symm ▸ hj), ite_of_false hins, zero_div]
          · have hins : ¬ ∀ i ∈ insert j C, succ i ω := fun h => hC fun i hi => h i (Finset.mem_insert_of_mem hi)
            rw [ite_of_false hC, ite_self, ite_of_false hins, zero_div]
        have hsucc_lt : evProb D.jointXYM (fun xym => R xym.1.1 xym.1.2 (out xym.2)) < 1 - η := by
          rw [evProb_not] at herr_gt; linarith
        rw [hcond_eq, div_lt_iff₀ hTpos] at hsucc_lt
        refine ⟨insert j C, by rw [Finset.card_insert_of_notMem hjC, hCcard], ?_⟩
        calc evProb Q (fun ω => ∀ i ∈ insert j C, succ i ω)
            ≤ (1 - η) * evProb Q (fun ω => ∀ i ∈ C, succ i ω) := hsucc_lt.le
          _ ≤ (1 - η) * (1 - η) ^ r := mul_le_mul_of_nonneg_left hCprob (by linarith)
          _ = (1 - η) ^ (r + 1) := by rw [pow_succ']

/-- `t`-fold direct-product relation `R^{(t)}((x_i), (y_i), (z_i)) := ∀ i, R (x i) (y i) (z i)`. -/
def relDirectProd {X Y Z : Type} (t : ℕ) (R : X → Y → Z → Prop)
    (x : Fin t → X) (y : Fin t → Y) (z : Fin t → Z) : Prop := ∀ i : Fin t, R (x i) (y i) (z i)

/-- `t`-fold direct-product total function `f^{(t)}((x_i), (y_i)) := fun i => f (x i) (y i)`. -/
def fnDirectProd {X Y Z : Type} (t : ℕ) (f : X → Y → Z) (x : Fin t → X) (y : Fin t → Y) : Fin t → Z :=
  fun i => f (x i) (y i)

/-- `t`-fold i.i.d. input distribution `μ^{\otimes t}` on `(Fin t → X) × (Fin t → Y)`. -/
noncomputable def prodInputDist {X Y : Type} [Fintype X] [Fintype Y] (t : ℕ) (μ : ProbDist (X × Y)) :
    InputDist ((Fin t → X) × (Fin t → Y)) :=
  let e : (Fin t → X × Y) ≃ (Fin t → X) × (Fin t → Y) :=
    ⟨fun v => (fun i => (v i).1, fun i => (v i).2), fun p i => (p.1 i, p.2 i), fun _ => rfl, fun ⟨_, _⟩ => rfl⟩
  ⟨fun xy => (iidProbDist t μ).p (e.symm xy), fun _ => (iidProbDist t μ).nonneg _,
   by rw [Equiv.sum_comp e.symm (iidProbDist t μ).p]; exact (iidProbDist t μ).sum_one⟩

/-- **`JY12` Theorem 2 (Distributional Smooth-Rectangle Strong Direct Product Theorem):**
If `HasDistRelCCCost (relDirectProd t R) (prodInputDist t μ) ε_err B` with
`ε_err < 1 - (1 - η)^⌊(η² / 32) t⌋₊`, then `(η² / 32) * t * (s - 5 / η - 1) ≤ B`. -/
theorem jy12_thm2_dist_rel_sdpt {X Y Z : Type} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    {t B : ℕ} (R : X → Y → Z → Prop) (μ : ProbDist (X × Y)) (z : Z)
    {η ε_tilde δ s ε_err : ℝ} (hη0 : 0 < η) (hη33 : η < 1 / 33) (hεt_nn : 0 ≤ ε_tilde)
    (hβ : 33 * η < evProb μ (fun xy => RelUnique R xy.1 xy.2 z))
    (herr_gap : (δ + 22 * η) / (evProb μ (fun xy => RelUnique R xy.1 xy.2 z) - 33 * η) < ε_tilde)
    (hsrec : HasDistSmoothRectLB R μ z ε_tilde δ s)
    (hε_lt : ε_err < 1 - (1 - η) ^ Nat.floor ((η ^ 2 / 32) * (t : ℝ)))
    (hcost : HasDistRelCCCost (relDirectProd t R) (prodInputDist t μ) ε_err B) :
    (η ^ 2 / 32) * (t : ℝ) * (s - 5 / η - 1) ≤ (B : ℝ) := by
  classical
  by_contra hlt; obtain ⟨π, hcc, herr⟩ := hcost
  set r := Nat.floor ((η ^ 2 / 32) * (t : ℝ))
  obtain ⟨C, _, hCprob⟩ := jy12_claim6_inductive_coords R μ z π hcc hη0 hη33 hεt_nn hβ herr_gap hsrec
    (le_of_not_ge hlt) r (Nat.floor_le (by positivity))
  have hsucc_eq : 1 - detCommRelDistErr π (relDirectProd t R) (prodInputDist t μ) =
      evProb (iidProbDist t (prodProbDist μ (unifProbDist Bool)))
        (fun ω => ∀ i : Fin t, R (ω i).1.1 (ω i).1.2 (π.eval (fun l => (ω l).1.1) (fun l => (ω l).1.2) i)) := by
    let eQ : (Fin t → X × Y) × (Fin t → Bool) ≃ (Fin t → (X × Y) × Bool) :=
      ⟨fun p i => (p.1 i, p.2 i), fun ω => (fun i => (ω i).1, fun i => (ω i).2), fun ⟨_, _⟩ => rfl, fun _ => rfl⟩
    let eXY : (Fin t → X × Y) ≃ (Fin t → X) × (Fin t → Y) :=
      ⟨fun v => (fun i => (v i).1, fun i => (v i).2), fun p i => (p.1 i, p.2 i), fun _ => rfl, fun ⟨_, _⟩ => rfl⟩
    rw [evProb_eq_probEvent]; unfold probEvent detCommRelDistErr InputDist.expect prodInputDist relDirectProd
    dsimp only; conv_rhs => rw [← Equiv.sum_comp eQ, Fintype.sum_prod_type]
    have hQsplit : ∀ v d, (iidProbDist t (prodProbDist μ (unifProbDist Bool))).p (eQ (v, d)) =
        (iidProbDist t μ).p v * (iidProbDist t (unifProbDist Bool)).p d := fun v d => by
      unfold iidProbDist prodProbDist; dsimp only [eQ]; exact Finset.prod_mul_distrib
    have hR : (∑ v : Fin t → X × Y, ∑ d : Fin t → Bool,
        if ∀ i : Fin t, R (eQ (v, d) i).1.1 (eQ (v, d) i).1.2
          (π.eval (fun l => (eQ (v, d) l).1.1) (fun l => (eQ (v, d) l).1.2) i)
        then (iidProbDist t (prodProbDist μ (unifProbDist Bool))).p (eQ (v, d)) else 0) =
        ∑ v : Fin t → X × Y, (iidProbDist t μ).p v *
          if ∀ i : Fin t, R (v i).1 (v i).2 (π.eval (fun l => (v l).1) (fun l => (v l).2) i) then 1 else 0 := by
      refine Finset.sum_congr rfl fun v _ => ?_
      by_cases h : ∀ i : Fin t, R (v i).1 (v i).2 (π.eval (fun l => (v l).1) (fun l => (v l).2) i)
      · have h1 : (∑ d : Fin t → Bool, if ∀ i : Fin t, R (eQ (v, d) i).1.1 (eQ (v, d) i).1.2
            (π.eval (fun l => (eQ (v, d) l).1.1) (fun l => (eQ (v, d) l).1.2) i)
            then (iidProbDist t (prodProbDist μ (unifProbDist Bool))).p (eQ (v, d)) else 0) =
            ∑ d : Fin t → Bool, (iidProbDist t μ).p v * (iidProbDist t (unifProbDist Bool)).p d :=
          Finset.sum_congr rfl fun d _ => (ite_of_true h).trans (hQsplit v d)
        rw [h1, ← Finset.mul_sum, (iidProbDist t (unifProbDist Bool)).sum_one, mul_one,
          ite_of_true h, mul_one]
      · have h1 : (∑ d : Fin t → Bool, if ∀ i : Fin t, R (eQ (v, d) i).1.1 (eQ (v, d) i).1.2
            (π.eval (fun l => (eQ (v, d) l).1.1) (fun l => (eQ (v, d) l).1.2) i)
            then (iidProbDist t (prodProbDist μ (unifProbDist Bool))).p (eQ (v, d)) else 0) = 0 :=
          Finset.sum_eq_zero fun _ _ => ite_of_false h
        rw [h1, ite_of_false h, mul_zero]
    rw [show (∑ x : Fin t → X × Y, ∑ y : Fin t → Bool,
          if ∀ i : Fin t, R (eQ (x, y) i).1.1 (eQ (x, y) i).1.2
            (π.eval (fun l => (eQ (x, y) l).1.1) (fun l => (eQ (x, y) l).1.2) i)
          then (iidProbDist t (prodProbDist μ (unifProbDist Bool))).p (eQ (x, y)) else 0) =
        ∑ v : Fin t → X × Y, (iidProbDist t μ).p v *
          if ∀ i : Fin t, R (v i).1 (v i).2 (π.eval (fun l => (v l).1) (fun l => (v l).2) i) then 1 else 0 from
      (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ite_congr_iff Iff.rfl rfl rfl).trans hR]
    have hL : (∑ x : (Fin t → X) × (Fin t → Y), (iidProbDist t μ).p (eXY.symm x) *
          if ∀ i : Fin t, R (x.1 i) (x.2 i) (π.eval x.1 x.2 i) then 0 else 1) =
        ∑ v : Fin t → X × Y, (iidProbDist t μ).p v *
          if ∀ i : Fin t, R (v i).1 (v i).2 (π.eval (fun l => (v l).1) (fun l => (v l).2) i) then 0 else 1 := by
      rw [← Equiv.sum_comp eXY]
      exact Finset.sum_congr rfl fun v _ => congrArg _ (ite_congr_iff Iff.rfl rfl rfl)
    have hsum : (∑ v : Fin t → X × Y, (iidProbDist t μ).p v *
          if ∀ i : Fin t, R (v i).1 (v i).2 (π.eval (fun l => (v l).1) (fun l => (v l).2) i) then 1 else 0) +
        (∑ v : Fin t → X × Y, (iidProbDist t μ).p v *
          if ∀ i : Fin t, R (v i).1 (v i).2 (π.eval (fun l => (v l).1) (fun l => (v l).2) i) then 0 else 1) = 1 := by
      rw [← Finset.sum_add_distrib]; conv_rhs => rw [← (iidProbDist t μ).sum_one]
      refine Finset.sum_congr rfl fun v _ => ?_
      by_cases h : ∀ i : Fin t, R (v i).1 (v i).2 (π.eval (fun l => (v l).1) (fun l => (v l).2) i)
      · rw [ite_of_true h, ite_of_true h]; ring
      · rw [ite_of_false h, ite_of_false h]; ring
    exact (congrArg (1 - ·) ((Finset.sum_congr rfl fun _ _ => congrArg _ (ite_congr_iff Iff.rfl rfl rfl)).trans
        hL)).trans
      (by linarith [hsum])
  have hmon := evProb_mono (iidProbDist t (prodProbDist μ (unifProbDist Bool)))
    (E₁ := fun ω => ∀ i : Fin t, R (ω i).1.1 (ω i).1.2 (π.eval (fun l => (ω l).1.1) (fun l => (ω l).1.2) i))
    (E₂ := fun ω => ∀ i ∈ C, R (ω i).1.1 (ω i).1.2 (π.eval (fun l => (ω l).1.1) (fun l => (ω l).1.2) i))
    fun _ h i _ => h i
  linarith

/-- **`JY12` Theorem 1 (Public-Coin Randomized Smooth-Rectangle SDPT for Arbitrary Relations):**
Bridged directly to `RandomizedQueryAndCommCore.{HasRandRelCCCost, minimax_randRelCC_iff_distRelCC}`. -/
theorem jy12_thm1_rand_rel_sdpt {X Y Z : Type} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y] [Nonempty Z]
    {t B : ℕ} (R : X → Y → Z → Prop) (μ : ProbDist (X × Y)) (z : Z)
    {η ε_tilde δ s ε_err : ℝ} (hη0 : 0 < η) (hη33 : η < 1 / 33) (hεt_nn : 0 ≤ ε_tilde)
    (hβ : 33 * η < evProb μ (fun xy => RelUnique R xy.1 xy.2 z))
    (herr_gap : (δ + 22 * η) / (evProb μ (fun xy => RelUnique R xy.1 xy.2 z) - 33 * η) < ε_tilde)
    (hsrec : HasDistSmoothRectLB R μ z ε_tilde δ s)
    (hε_lt : ε_err < 1 - (1 - η) ^ Nat.floor ((η ^ 2 / 32) * (t : ℝ)))
    (hcost : HasRandRelCCCost (relDirectProd t R) ε_err B) :
    (η ^ 2 / 32) * (t : ℝ) * (s - 5 / η - 1) ≤ (B : ℝ) :=
  jy12_thm2_dist_rel_sdpt R μ z hη0 hη33 hεt_nn hβ herr_gap hsrec hε_lt
    ((minimax_randRelCC_iff_distRelCC (relDirectProd t R) ε_err B).mp hcost (prodInputDist t μ))

/-- **`JY12` Theorem 1 (Public-Coin Randomized Smooth-Rectangle SDPT for Arbitrary Total Functions):**
Bridged directly to `RandomizedQueryAndCommCore.{HasRandCCCost, minimax_randCC_iff_distCC}`. -/
theorem jy12_thm1_rand_fn_sdpt {X Y Z : Type} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y] [Nonempty Z]
    {t B : ℕ} (f : X → Y → Z) (μ : ProbDist (X × Y)) (z : Z)
    {η ε_tilde δ s ε_err : ℝ} (hη0 : 0 < η) (hη33 : η < 1 / 33) (hεt_nn : 0 ≤ ε_tilde)
    (hβ : 33 * η < evProb μ (fun xy => f xy.1 xy.2 = z))
    (herr_gap : (δ + 22 * η) / (evProb μ (fun xy => f xy.1 xy.2 = z) - 33 * η) < ε_tilde)
    (hsrec : HasDistSmoothRectLB (fun x y o => o = f x y) μ z ε_tilde δ s)
    (hε_lt : ε_err < 1 - (1 - η) ^ Nat.floor ((η ^ 2 / 32) * (t : ℝ)))
    (hcost : HasRandCCCost (fnDirectProd t f) ε_err B) :
    (η ^ 2 / 32) * (t : ℝ) * (s - 5 / η - 1) ≤ (B : ℝ) := by
  have huniq : evProb μ (fun xy => RelUnique (fun x y o => o = f x y) xy.1 xy.2 z) =
      evProb μ (fun xy => f xy.1 xy.2 = z) :=
    evProb_congr μ fun xy => ⟨fun h => h.1.symm, fun h => ⟨h.symm, fun _ hz' => hz'.trans h⟩⟩
  have hrel : HasRandRelCCCost (relDirectProd t (fun x y o => o = f x y)) ε_err B := by
    obtain ⟨P, hPcost, hPerr⟩ := hcost; refine ⟨P, hPcost, fun x y => ?_⟩
    have heq : P.relErrProb (relDirectProd t (fun x y o => o = f x y)) x y =
        P.fnErrProb (fnDirectProd t f) x y := by
      classical
      unfold RandCommProtocol.relErrProb RandCommProtocol.fnErrProb; congr 1; funext π; congr 1
      exact propext ⟨fun h => funext h, fun h i => congrFun h i⟩
    rw [heq]; exact hPerr x y
  exact jy12_thm1_rand_rel_sdpt (fun x y o => o = f x y) μ z hη0 hη33 hεt_nn (huniq ▸ hβ) (huniq ▸ herr_gap)
    hsrec hε_lt hrel

end DirectProductClaims

/-! ## Section 3: Zero-Farkas LP Dual Smooth-Rectangle Bound, `[JY12-E3, E5]`, & `HJ14` §2 -/
section ZeroFarkasDualAndRepairedLemma6

/-- Dual feasibility for the smooth-rectangle linear program (`JY12` Def 3 / `HJ14` Def 2.2). -/
def IsSrecDualFeasible {X Y Z : Type} [Fintype X] [Fintype Y]
    (f : X → Y → Z) (z₀ : Z) (lam phi : X × Y → ℝ) : Prop :=
  open Classical in
  (∀ xy, 0 ≤ lam xy) ∧ (∀ xy, 0 ≤ phi xy) ∧
  ∀ W : Rect X Y, (∑ xy : X × Y, if rectMem W xy then
    (if f xy.1 xy.2 = z₀ then lam xy - phi xy else -lam xy) else 0) ≤ 1

/-- Dual objective of the smooth-rectangle LP (`JY12` Def 3 / `HJ14` Def 2.2). -/
noncomputable def srecDualObj {X Y Z : Type} [Fintype X] [Fintype Y]
    (f : X → Y → Z) (ε : ℝ) (z₀ : Z) (lam phi : X × Y → ℝ) : ℝ :=
  open Classical in
  ∑ xy : X × Y, if f xy.1 xy.2 = z₀ then (1 - ε) * lam xy - phi xy else -(ε * lam xy)

/-- Optimal dual value `srecDualOpt f ε z₀` of the smooth-rectangle linear program (`HJ14` Def 2.2). -/
noncomputable def srecDualOpt {X Y Z : Type} [Fintype X] [Fintype Y]
    (f : X → Y → Z) (ε : ℝ) (z₀ : Z) : ℝ :=
  sSup { v : ℝ | ∃ lam phi, IsSrecDualFeasible f z₀ lam phi ∧ v = srecDualObj f ε z₀ lam phi }

/-- **General Zero-Farkas Smooth-Rectangle LP Weak Duality (`srec_lp_weak_duality_general`):**
Generalizes `Klauck10.smooth_rect_lp_weak_duality` to arbitrary finite domains `X, Y, Z`. -/
theorem srec_lp_weak_duality_general {X Y Z : Type} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] [DecidableEq Z]
    {f : X → Y → Z} {ε : ℝ} {z₀ : Z} {w : Rect X Y → ℝ} {lam phi : X × Y → ℝ}
    (hp : IsSmoothRectFeasible (totalPartialFn f) ε z₀ w) (hd : IsSrecDualFeasible f z₀ lam phi) :
    srecDualObj f ε z₀ lam phi ≤ ∑ R : Rect X Y, w R := by
  classical
  obtain ⟨hlam, hphi, hrect⟩ := hd
  let cov : X × Y → ℝ := fun xy => ∑ R : Rect X Y, if rectMem R xy then w R else 0
  have hpt : ∀ xy : X × Y, (if f xy.1 xy.2 = z₀ then (1 - ε) * lam xy - phi xy else -(ε * lam xy)) ≤
      (if f xy.1 xy.2 = z₀ then lam xy - phi xy else -lam xy) * cov xy := fun xy => by
    by_cases hz : f xy.1 xy.2 = z₀
    · simp only [hz, ↓reduceIte]
      nlinarith [hp.lower_z0 xy (Finset.mem_univ xy) hz, hp.upper_z0 xy (Finset.mem_univ xy) hz, hlam xy, hphi xy]
    · simp only [hz, ↓reduceIte]; nlinarith [hp.upper_other xy (Finset.mem_univ xy) hz, hlam xy]
  calc srecDualObj f ε z₀ lam phi
      ≤ ∑ xy : X × Y, (if f xy.1 xy.2 = z₀ then lam xy - phi xy else -lam xy) * cov xy := by
        unfold srecDualObj; exact Finset.sum_le_sum fun xy _ => by convert hpt xy
    _ = ∑ R : Rect X Y, w R * ∑ xy : X × Y,
          if rectMem R xy then (if f xy.1 xy.2 = z₀ then lam xy - phi xy else -lam xy) else 0 := by
        simp_rw [cov, Finset.mul_sum]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun R _ => by
          exact Finset.sum_congr rfl fun _ _ => by split_ifs <;> ring
    _ ≤ ∑ R : Rect X Y, w R * 1 := Finset.sum_le_sum fun R _ =>
        mul_le_mul_of_nonneg_left (by convert hrect R) (hp.nonneg R)
    _ = ∑ R : Rect X Y, w R := by simp

/-- Every feasible dual witness lower-bounds `KLLRX12.smoothRectBound (totalPartialFn f) ε z₀`. -/
theorem srecDualObj_le_smoothRectBound {X Y Z : Type} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] [DecidableEq Z]
    {f : X → Y → Z} {ε : ℝ} {z₀ : Z} {lam phi : X × Y → ℝ}
    (hε : 0 ≤ ε) (_hε1 : ε ≤ 1) (hd : IsSrecDualFeasible f z₀ lam phi) :
    srecDualObj f ε z₀ lam phi ≤ smoothRectBound (totalPartialFn f) ε z₀ := by
  let w0 : Rect X Y → ℝ := fun R => ∑ xy : X × Y, if f xy.1 xy.2 = z₀ ∧ R = ({xy.1}, {xy.2}) then 1 else 0
  have hw0_cov : ∀ xy : X × Y, (∑ R : Rect X Y, if rectMem R xy then w0 R else 0) =
      if f xy.1 xy.2 = z₀ then 1 else 0 := fun xy => by
    unfold w0; simp_rw [show ∀ R : Rect X Y, (if rectMem R xy then
        ∑ xy' : X × Y, if f xy'.1 xy'.2 = z₀ ∧ R = ({xy'.1}, {xy'.2}) then (1 : ℝ) else 0 else 0) =
        ∑ xy' : X × Y, if f xy'.1 xy'.2 = z₀ ∧ R = ({xy'.1}, {xy'.2}) ∧ rectMem R xy then 1 else 0 from fun R => by
      by_cases h : rectMem R xy <;> simp [h]]
    rw [Finset.sum_comm]
    refine (Finset.sum_eq_single_of_mem xy (Finset.mem_univ xy) fun xy' _ hne =>
      Finset.sum_eq_zero fun R _ => by
        by_cases hR : R = ({xy'.1}, {xy'.2})
        · subst hR
          simp [rectMem, show ¬ (xy.1 = xy'.1 ∧ xy.2 = xy'.2) from fun h => hne (Prod.ext h.1 h.2).symm]
        · simp [hR]).trans ?_
    exact (Finset.sum_eq_single_of_mem ({xy.1}, {xy.2}) (Finset.mem_univ _) fun R _ hne => by
      simp only [hne, false_and, and_false, ↓reduceIte]).trans
          (by by_cases hz : f xy.1 xy.2 = z₀ <;> simp [hz, rectMem])
  have hw0 : IsSmoothRectFeasible (totalPartialFn f) ε z₀ w0 := {
    nonneg := fun _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
    lower_z0 := fun xy _ hz => by dsimp only [totalPartialFn] at hz; rw [hw0_cov]; simp [hz, hε]
    upper_z0 := fun xy _ hz => by dsimp only [totalPartialFn] at hz; rw [hw0_cov]; simp [hz]
    upper_other := fun xy _ hne => by dsimp only [totalPartialFn] at hne; rw [hw0_cov]; simp [hne, hε]
  }
  refine le_csInf ⟨∑ R : Rect X Y, w0 R, w0, hw0, rfl⟩ ?_
  rintro _ ⟨w, hw, rfl⟩; exact srec_lp_weak_duality_general hw hd

/-- Every feasible dual witness lower-bounds `srecDualOpt f ε z₀` for `0 ≤ ε ≤ 1`. -/
theorem srecDualObj_le_srecDualOpt {X Y Z : Type} [Fintype X] [Fintype Y]
    {f : X → Y → Z} {ε : ℝ} {z₀ : Z} {lam phi : X × Y → ℝ}
    (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (hd : IsSrecDualFeasible f z₀ lam phi) :
    srecDualObj f ε z₀ lam phi ≤ srecDualOpt f ε z₀ := by
  classical
  refine le_csSup ⟨smoothRectBound (totalPartialFn f) ε z₀, ?_⟩ ⟨lam, phi, hd, rfl⟩
  rintro _ ⟨lam', phi', hd', rfl⟩; exact srecDualObj_le_smoothRectBound hε hε1 hd'

/-- Zero-Farkas weak duality on the supremum: `srecDualOpt f ε z₀ ≤ smoothRectBound (totalPartialFn f) ε z₀`. -/
theorem srecDualOpt_le_smoothRectBound {X Y Z : Type} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] [DecidableEq Z]
    (f : X → Y → Z) {ε : ℝ} (z₀ : Z) (hε : 0 ≤ ε) (hε1 : ε ≤ 1) :
    srecDualOpt f ε z₀ ≤ smoothRectBound (totalPartialFn f) ε z₀ := by
  refine csSup_le ⟨0, fun _ => 0, fun _ => 0, ⟨fun _ => le_rfl, fun _ => le_rfl, fun _ => by simp⟩,
    by unfold srecDualObj; simp⟩ ?_
  rintro _ ⟨lam, phi, hd, rfl⟩; exact srecDualObj_le_smoothRectBound hε hε1 hd

/-- **`HJ14` Theorem 2.3 (Smooth Rectangle Dual Lower-Bounds Public-Coin Randomized CC):**
For any `HasRandCCCost f ε B` and feasible dual witness `IsSrecDualFeasible f z₀ lam phi`,
`srecDualObj f ε z₀ lam phi ≤ 2 ^ B`. -/
theorem hj14_thm2_3_srecDualObj_le_two_pow_randCC {X Y Z : Type} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] [DecidableEq Z]
    {f : X → Y → Z} {ε : ℝ} {B : ℕ} {z₀ : Z} {lam phi : X × Y → ℝ}
    (hd : IsSrecDualFeasible f z₀ lam phi) (hcost : HasRandCCCost f ε B) :
    srecDualObj f ε z₀ lam phi ≤ (2 : ℝ) ^ B := by
  obtain ⟨P, hPcost, hPerr⟩ := hcost
  let wDet : DetCommProtocol X Y Z → Rect X Y → ℝ := fun π R =>
    ((detCommLeaves π (rectUniv X Y)).map fun p => if p.1 = R ∧ p.2 = z₀ then (1 : ℝ) else 0).sum
  let w : Rect X Y → ℝ := fun R => P.expect fun π => wDet π R
  have hExp_le : ∀ {g₁ g₂ : DetCommProtocol X Y Z → ℝ},
      (∀ e ∈ P.entries, g₁ e.2 ≤ g₂ e.2) → P.expect g₁ ≤ P.expect g₂ := by
    intro g₁ g₂ hle; unfold PNP.RandomizedQueryAndCommCore.FinDist.expect
    have haux : ∀ L : List (ℝ × DetCommProtocol X Y Z), (∀ e ∈ L, 0 ≤ e.1) →
        (∀ e ∈ L, g₁ e.2 ≤ g₂ e.2) → (L.map fun e => e.1 * g₁ e.2).sum ≤ (L.map fun e => e.1 * g₂ e.2).sum := by
      intro L; induction L with
      | nil => intros; simp
      | cons e rest ih =>
          intro hnn h; simp only [List.map_cons, List.sum_cons]
          linarith [mul_le_mul_of_nonneg_left (h e List.mem_cons_self) (hnn e List.mem_cons_self),
            ih (fun x hx => hnn x (List.mem_cons_of_mem _ hx)) (fun x hx => h x (List.mem_cons_of_mem _ hx))]
    exact haux P.entries P.nonneg hle
  have hExp_const : ∀ c : ℝ, P.expect (fun _ => c) = c := fun c => by
    unfold PNP.RandomizedQueryAndCommCore.FinDist.expect
    have haux : ∀ L : List (ℝ × DetCommProtocol X Y Z), (L.map fun e => e.1 * c).sum = (L.map Prod.fst).sum * c := by
      intro L; induction L with | nil => simp | cons e rest ih => simp [ih, add_mul]
    rw [haux, P.sum_one, one_mul]
  have hsum_exp : ∀ (g : Rect X Y → DetCommProtocol X Y Z → ℝ),
      (∑ R : Rect X Y, P.expect (g R)) = P.expect (fun π => ∑ R : Rect X Y, g R π) := fun g => by
    unfold PNP.RandomizedQueryAndCommCore.FinDist.expect
    have haux : ∀ L : List (ℝ × DetCommProtocol X Y Z), (∑ R : Rect X Y, (L.map fun e => e.1 * g R e.2).sum) =
        (L.map fun e => e.1 * ∑ R : Rect X Y, g R e.2).sum := by
      intro L; induction L with | nil => simp | cons e rest ih => simp [Finset.sum_add_distrib, ih, ← Finset.mul_sum]
    exact haux P.entries
  have hwDet_cov : ∀ π xy, (∑ R : Rect X Y, if rectMem R xy then wDet π R else 0) =
      if π.eval xy.1 xy.2 = z₀ then 1 else 0 := fun π xy => by
    have haux : ∀ L : List (Rect X Y × Z),
        (∑ R : Rect X Y, if rectMem R xy then (L.map fun p => if p.1 = R ∧ p.2 = z₀ then (1 : ℝ) else 0).sum else 0) =
        (L.map fun p => if rectMem p.1 xy ∧ p.2 = z₀ then (1 : ℝ) else 0).sum := fun L => by
      induction L with
      | nil => simp
      | cons a rest ih =>
          simp only [List.map_cons, List.sum_cons, ← ih]
          rw [show (∑ R : Rect X Y, if rectMem R xy then (if a.1 = R ∧ a.2 = z₀ then (1 : ℝ) else 0) +
              (rest.map fun p => if p.1 = R ∧ p.2 = z₀ then (1 : ℝ) else 0).sum else 0) =
              (∑ R : Rect X Y, if rectMem R xy then (if a.1 = R ∧ a.2 = z₀ then (1 : ℝ) else 0) else 0) +
              (∑ R : Rect X Y, if rectMem R xy then
                (rest.map fun p => if p.1 = R ∧ p.2 = z₀ then (1 : ℝ) else 0).sum else 0) by
            rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ => by split_ifs <;> simp]
          congr 1; exact (Finset.sum_eq_single_of_mem a.1 (Finset.mem_univ _) fun R' _ hne => by
            by_cases hm : rectMem R' xy <;> simp [hm, hne.symm]).trans
            (by by_cases hm : rectMem a.1 xy <;> by_cases hz : a.2 = z₀ <;> simp [hm, hz])
    rw [haux, detCommLeaves_count]; simp
  have hwDet_sum : ∀ π, (∑ R : Rect X Y, wDet π R) ≤ (2 : ℝ) ^ π.ccCost := fun π => by
    have haux : ∀ L : List (Rect X Y × Z),
        (∑ R : Rect X Y, (L.map fun p => if p.1 = R ∧ p.2 = z₀ then (1 : ℝ) else 0).sum) ≤ (L.length : ℝ) := fun L => by
      induction L with
      | nil => simp
      | cons a rest ih =>
          simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one, Finset.sum_add_distrib]
          have h1 : (∑ R : Rect X Y, if a.1 = R ∧ a.2 = z₀ then (1 : ℝ) else 0) ≤ 1 := by
            rw [Finset.sum_eq_single_of_mem a.1 (Finset.mem_univ _) fun _ _ hne => by simp [hne.symm]]
            split_ifs <;> norm_num
          linarith
    exact (haux _).trans (by exact_mod_cast detCommLeaves_length_le π (rectUniv X Y))
  have hw_cov : ∀ xy, (∑ R : Rect X Y, if rectMem R xy then w R else 0) =
      P.expect fun π => if π.eval xy.1 xy.2 = z₀ then 1 else 0 := fun xy => by
    have h1 : (∑ R : Rect X Y, if rectMem R xy then w R else 0) =
        ∑ R : Rect X Y, P.expect fun π => if rectMem R xy then wDet π R else 0 := Finset.sum_congr rfl fun R _ => by
      by_cases h : rectMem R xy
      · simp [h, w]
      · simp only [h, ↓reduceIte]; unfold PNP.RandomizedQueryAndCommCore.FinDist.expect
        symm; exact List.sum_eq_zero fun x hx => by obtain ⟨e, _, rfl⟩ := List.mem_map.mp hx; simp
    rw [h1, hsum_exp]; congr 1; funext π; exact hwDet_cov π xy
  have hw_feas : IsSmoothRectFeasible (totalPartialFn f) ε z₀ w := {
    nonneg := fun R => List.sum_nonneg fun x hx => by
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
      exact mul_nonneg (P.nonneg e he) (List.sum_nonneg fun y hy => by
        obtain ⟨p, _, rfl⟩ := List.mem_map.mp hy; split_ifs <;> norm_num)
    lower_z0 := fun xy _ hz => by
      dsimp only [totalPartialFn] at hz; rw [hw_cov]; have herr := hPerr xy.1 xy.2
      have hadd : (P.expect fun π => if π.eval xy.1 xy.2 = z₀ then 1 else 0) + P.fnErrProb f xy.1 xy.2 = 1 := by
        classical
        unfold RandCommProtocol.fnErrProb PNP.RandomizedQueryAndCommCore.FinDist.expect
        have haux : ∀ L : List (ℝ × DetCommProtocol X Y Z),
            (L.map fun e => e.1 * if e.2.eval xy.1 xy.2 = z₀ then 1 else 0).sum +
            (L.map fun e => e.1 * if e.2.eval xy.1 xy.2 = f xy.1 xy.2 then 0 else 1).sum =
            (L.map Prod.fst).sum := fun L => by
          induction L with
          | nil => simp
          | cons e rest ih =>
              simp only [List.map_cons, List.sum_cons, hz] at ih ⊢
              by_cases h : e.2.eval xy.1 xy.2 = z₀
              · simp only [h, ↓reduceIte, mul_one, mul_zero]; linarith
              · simp only [h, ↓reduceIte, mul_one, mul_zero]; linarith
        have hconv : (List.map (fun e => e.1 * if e.2.eval xy.1 xy.2 = f xy.1 xy.2 then 0 else 1) P.entries).sum =
            (List.map (fun e => e.1 * @ite ℝ (e.2.eval xy.1 xy.2 = f xy.1 xy.2)
              (Classical.propDecidable _) 0 1) P.entries).sum := by
          congr 1; exact List.map_congr_left fun e _ => congrArg _ (ite_congr_iff Iff.rfl rfl rfl)
        rw [← hconv]; exact (haux P.entries).trans P.sum_one
      linarith
    upper_z0 := fun xy _ _ => by
      rw [hw_cov]; exact (hExp_le fun e _ => by split_ifs <;> norm_num).trans_eq (hExp_const 1)
    upper_other := fun xy _ hne => by
      dsimp only [totalPartialFn] at hne; rw [hw_cov]; refine le_trans ?_ (hPerr xy.1 xy.2); classical
      exact hExp_le fun e _ => by
        by_cases h : e.2.eval xy.1 xy.2 = z₀
        · simp [h, hne.symm]
        · simp [h]; split_ifs <;> norm_num
  }
  refine (srec_lp_weak_duality_general hw_feas hd).trans ?_
  rw [hsum_exp, ← hExp_const ((2 : ℝ) ^ B)]
  exact hExp_le fun e he => (hwDet_sum e.2).trans
    (pow_le_pow_right₀ (by norm_num) ((P.ccCost_le_cost e he).trans hPcost))

/-- **`HJ14` Theorem 2.3 on `srecDualOpt`:** `srecDualOpt f ε z₀ ≤ 2 ^ B` for any `HasRandCCCost f ε B`. -/
theorem hj14_thm2_3_srecDualOpt_le_two_pow_randCC {X Y Z : Type} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] [DecidableEq Z]
    {f : X → Y → Z} {ε : ℝ} {B : ℕ} (z₀ : Z) (hcost : HasRandCCCost f ε B) :
    srecDualOpt f ε z₀ ≤ (2 : ℝ) ^ B := by
  refine csSup_le ⟨0, fun _ => 0, fun _ => 0, ⟨fun _ => le_rfl, fun _ => le_rfl, fun _ => by simp⟩,
    by unfold srecDualObj; simp⟩ ?_
  rintro _ ⟨lam, phi, hd, rfl⟩; exact hj14_thm2_3_srecDualObj_le_two_pow_randCC hd hcost

/-- **Explicit `[JY12-E5]` Refutation:**
`JY12` Lemma 6 claims `(1 - ε³) / (1 - ε²) ≥ 1 + ε²`, strictly false for all `ε ∈ (0, 1)` (`7/6 < 5/4` at `1/2`). -/
theorem jy12_e5_lemma6_ineq_refutation :
    (∀ ε : ℝ, 0 < ε → ε < 1 → (1 - ε ^ 3) / (1 - ε ^ 2) < 1 + ε ^ 2) ∧
    (1 - (1 / 2 : ℝ) ^ 3) / (1 - (1 / 2 : ℝ) ^ 2) = 7 / 6 ∧ (7 / 6 : ℝ) < 1 + (1 / 2 : ℝ) ^ 2 := by
  refine ⟨fun ε hε0 hε1 => ?_, by norm_num, by norm_num⟩
  rw [div_lt_iff₀ (by nlinarith : 0 < 1 - ε ^ 2)]; nlinarith [sq_nonneg ε, mul_pos hε0 (sq_pos_of_pos hε0)]

/-- **Explicit `[JY12-E5]` Repair:** for every `ε ∈ (0, 1)`, `1 + ε² / 2 < (1 - ε³) / (1 - ε²)`. -/
theorem jy12_e5_repaired_ratio_bound {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    1 + ε ^ 2 / 2 < (1 - ε ^ 3) / (1 - ε ^ 2) := by
  rw [lt_div_iff₀ (by nlinarith : 0 < 1 - ε ^ 2)]
  have hdiff : (1 - ε ^ 3) - (1 + ε ^ 2 / 2) * (1 - ε ^ 2) = ε ^ 2 * (1 - ε) ^ 2 / 2 := by ring
  have hpos : 0 < ε ^ 2 * (1 - ε) ^ 2 / 2 := by
    have : 0 < 1 - ε := by linarith
    positivity
  linarith

/-- Explicit closed-form universal constant `η(ε₀) = ε₀³ (1 - ε₀) / (200 (1 + ε₀))` (`[JY12-E3]`). -/
noncomputable def jy12Eta (ε₀ : ℝ) : ℝ := ε₀ ^ 3 * (1 - ε₀) / (200 * (1 + ε₀))

/-- Closed-form bounds `0 < jy12Eta ε₀ < 1 / 33` for every `ε₀ ∈ (0, 1)`. -/
theorem jy12Eta_bounds {ε₀ : ℝ} (hε0 : 0 < ε₀) (hε1 : ε₀ < 1) : 0 < jy12Eta ε₀ ∧ jy12Eta ε₀ < 1 / 33 := by
  unfold jy12Eta; refine ⟨by positivity, ?_⟩; rw [div_lt_iff₀ (by linarith)]; nlinarith [sq_nonneg ε₀]

/-- **Repaired `[JY12-E3, E5]` Lemma 6 (Zero-Farkas Dual Witness to Distributional `srec`, Valid at `δ = 0`):**
Constructs `(μ, δ)` directly from any feasible dual witness `(lam, phi)` with `0 < V := srecDualObj f ε₀ z₀ lam phi`. -/
theorem jy12_lemma6_dual_to_dist {X Y Z : Type} [Fintype X] [Fintype Y]
    (f : X → Y → Z) (z₀ : Z) {ε₀ : ℝ} (hε0 : 0 < ε₀) (hε1 : ε₀ < 1)
    {lam phi : X × Y → ℝ} (hd : IsSrecDualFeasible f z₀ lam phi) (hVpos : 0 < srecDualObj f ε₀ z₀ lam phi) :
    ∃ (μ : ProbDist (X × Y)) (δ : ℝ), 0 ≤ δ ∧
      1 / 2 < evProb μ (fun xy => f xy.1 xy.2 = z₀) ∧
      33 * jy12Eta ε₀ < evProb μ (fun xy => f xy.1 xy.2 = z₀) ∧
      (δ + 22 * jy12Eta ε₀) / (evProb μ (fun xy => f xy.1 xy.2 = z₀) - 33 * jy12Eta ε₀) <
        (1 - ε₀ ^ 3) * ε₀ / (1 + ε₀) ∧
      HasDistSmoothRectLB (fun x y o => o = f x y) μ z₀ ((1 - ε₀ ^ 3) * ε₀ / (1 + ε₀)) δ
        (Real.logb 2 (srecDualObj f ε₀ z₀ lam phi) + 3 * Real.logb 2 ε₀) := by
  classical
  obtain ⟨hlam_nn, hphi_nn, hrect⟩ := hd
  let lam' : X × Y → ℝ := fun xy => if f xy.1 xy.2 = z₀ then max 0 (lam xy - phi xy) else lam xy
  let phi' : X × Y → ℝ := fun xy => if f xy.1 xy.2 = z₀ then max 0 (phi xy - lam xy) else 0
  have hdiff_eq : ∀ xy, f xy.1 xy.2 = z₀ → lam' xy - phi' xy = lam xy - phi xy := fun xy hz => by
    unfold lam' phi'; simp only [hz, ↓reduceIte]; by_cases h : lam xy ≤ phi xy
    · rw [max_eq_left (by linarith), max_eq_right (by linarith)]; ring
    · rw [max_eq_right (by linarith), max_eq_left (by linarith)]; ring
  have hV_le : srecDualObj f ε₀ z₀ lam phi ≤ srecDualObj f ε₀ z₀ lam' phi' := by
    unfold srecDualObj; refine Finset.sum_le_sum fun xy _ => ?_
    by_cases hz : f xy.1 xy.2 = z₀
    · simp only [hz, ↓reduceIte]
      have hlam_le : lam' xy ≤ lam xy := by
        unfold lam'; simp only [hz, ↓reduceIte]; exact max_le (hlam_nn xy) (by linarith [hphi_nn xy])
      nlinarith [hdiff_eq xy hz]
    · simp only [hz, ↓reduceIte, lam']; exact le_rfl
  set V := srecDualObj f ε₀ z₀ lam phi; set V' := srecDualObj f ε₀ z₀ lam' phi'
  have hV'pos : 0 < V' := lt_of_lt_of_le hVpos hV_le
  let U1 : X × Y → Prop := fun xy => f xy.1 xy.2 = z₀ ∧ 0 < lam' xy
  let U2 : X × Y → Prop := fun xy => f xy.1 xy.2 = z₀ ∧ 0 < phi' xy
  let U0 : X × Y → Prop := fun xy => f xy.1 xy.2 ≠ z₀
  let μ' : X × Y → ℝ := fun xy => if U1 xy then lam' xy else if U2 xy then ε₀ * phi' xy else ε₀ * lam' xy
  have hμ'_nn : ∀ xy, 0 ≤ μ' xy := fun xy => by
    unfold μ'; split_ifs with h1 h2
    · exact h1.2.le
    · exact mul_nonneg hε0.le h2.2.le
    · unfold lam'; split_ifs; exact mul_nonneg hε0.le (le_max_left _ _); exact mul_nonneg hε0.le (hlam_nn xy)
  have hdisj12 : ∀ xy, ¬ (U1 xy ∧ U2 xy) := fun xy ⟨⟨hz, hl⟩, ⟨_, hp⟩⟩ => by
    dsimp only [lam', phi'] at hl hp; simp only [hz, ↓reduceIte] at hl hp
    have h1 : 0 < lam xy - phi xy := by rcases max_cases (0 : ℝ) (lam xy - phi xy) with ⟨h, _⟩ | ⟨h, _⟩ <;> linarith
    have h2 : 0 < phi xy - lam xy := by rcases max_cases (0 : ℝ) (phi xy - lam xy) with ⟨h, _⟩ | ⟨h, _⟩ <;> linarith
    linarith
  have hV'_form : V' = (1 - ε₀) * (∑ xy, if U1 xy then μ' xy else 0) -
      (1 / ε₀) * (∑ xy, if U2 xy then μ' xy else 0) - ∑ xy, if U0 xy then μ' xy else 0 := by
    unfold V' srecDualObj; rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun xy _ => ?_; by_cases hz : f xy.1 xy.2 = z₀
    · have h0 : ¬ U0 xy := fun h => h hz
      by_cases h1 : 0 < lam' xy
      · have hU1 : U1 xy := ⟨hz, h1⟩; have hU2 : ¬ U2 xy := fun h => hdisj12 xy ⟨hU1, h⟩
        simp [hz, hU1, hU2, h0, μ', le_antisymm (not_lt.mp fun hp => hU2 ⟨hz, hp⟩) (by unfold phi'; simp [hz])]
      · have hU1 : ¬ U1 xy := fun h => h1 h.2
        have hl0 : lam' xy = 0 := le_antisymm (not_lt.mp h1) (by unfold lam'; simp [hz])
        by_cases h2 : 0 < phi' xy
        · simp [hz, hU1, show U2 xy from ⟨hz, h2⟩, h0, μ', hl0]; field_simp [ne_of_gt hε0]
        · simp [hz, hU1, show ¬ U2 xy from fun h => h2 h.2, h0, μ', hl0,
            le_antisymm (not_lt.mp h2) (by unfold phi'; simp [hz])]
    · simp [hz, show ¬ U1 xy from fun h => hz h.1, show ¬ U2 xy from fun h => hz h.1, show U0 xy from hz, μ']
  set mU1 := ∑ xy : X × Y, if U1 xy then μ' xy else 0
  set mU2 := ∑ xy : X × Y, if U2 xy then μ' xy else 0
  set mU0 := ∑ xy : X × Y, if U0 xy then μ' xy else 0
  set r := ∑ xy : X × Y, μ' xy
  have hmU1_nn : 0 ≤ mU1 := Finset.sum_nonneg fun xy _ => by split_ifs; exact hμ'_nn xy; exact le_rfl
  have hmU2_nn : 0 ≤ mU2 := Finset.sum_nonneg fun xy _ => by split_ifs; exact hμ'_nn xy; exact le_rfl
  have hmU0_nn : 0 ≤ mU0 := Finset.sum_nonneg fun xy _ => by split_ifs; exact hμ'_nn xy; exact le_rfl
  have hr_eq : r = mU1 + mU2 + mU0 := by
    dsimp only [r, mU1, mU2, mU0]; rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun xy _ => ?_; by_cases hz : f xy.1 xy.2 = z₀
    · have h0 : ¬ U0 xy := fun h => h hz
      by_cases h1 : U1 xy
      · simp [h1, show ¬ U2 xy from fun h => hdisj12 xy ⟨h1, h⟩, h0]
      · by_cases h2 : U2 xy
        · simp [h1, h2, h0]
        · simp [h1, h2, h0, μ', le_antisymm (not_lt.mp fun h => h1 ⟨hz, h⟩) (by unfold lam'; simp [hz])]
    · simp [show ¬ U1 xy from fun h => hz h.1, show ¬ U2 xy from fun h => hz h.1, show U0 xy from hz]
  have hV'_m : V' = (1 - ε₀) * mU1 - (1 / ε₀) * mU2 - mU0 := hV'_form
  have hr_ge_V' : V' ≤ r := by
    nlinarith [mul_nonneg hε0.le hmU1_nn, mul_nonneg (show 0 ≤ 1 / ε₀ by positivity) hmU2_nn, hr_eq, hV'_m]
  have hr_pos : 0 < r := lt_of_lt_of_le hV'pos hr_ge_V'
  let μ : ProbDist (X × Y) := ⟨fun xy => μ' xy / r, fun xy => div_nonneg (hμ'_nn xy) hr_pos.le,
    by rw [← Finset.sum_div]; exact div_self (ne_of_gt hr_pos)⟩
  set β := evProb μ (fun xy => f xy.1 xy.2 = z₀); set δ := evProb μ U2
  have hβ_eq : β = (mU1 + mU2) / r := by
    unfold β; rw [evProb_eq_probEvent]; unfold probEvent μ; dsimp only
    simp_rw [show ∀ xy, (if f xy.1 xy.2 = z₀ then μ' xy / r else 0) =
      (if f xy.1 xy.2 = z₀ then μ' xy else 0) / r from fun _ => by split_ifs <;> simp]
    rw [← Finset.sum_div]; congr 1; dsimp only [mU1, mU2]; rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun xy _ => ?_
    by_cases hz : f xy.1 xy.2 = z₀
    · by_cases h1 : U1 xy
      · simp [hz, h1, show ¬ U2 xy from fun h => hdisj12 xy ⟨h1, h⟩]
      · by_cases h2 : U2 xy
        · simp [hz, h1, h2]
        · simp [hz, h1, h2, μ', le_antisymm (not_lt.mp fun h => h1 ⟨hz, h⟩) (by unfold lam'; simp [hz])]
    · simp [hz, show ¬ U1 xy from fun h => hz h.1, show ¬ U2 xy from fun h => hz h.1]
  have hδ_eq : δ = mU2 / r := by
    unfold δ; rw [evProb_eq_probEvent]; unfold probEvent μ; dsimp only
    rw [Finset.sum_div]; exact Finset.sum_congr rfl fun _ _ => by split_ifs <;> simp
  have hβ_gt_half : 1 / 2 < β := by
    rw [hβ_eq, div_lt_div_iff₀ (by norm_num) hr_pos]
    nlinarith [mul_nonneg hε0.le hmU1_nn, mul_nonneg (show 0 ≤ 1 / ε₀ by positivity) hmU2_nn, hr_eq, hV'_m]
  have hδ_le : δ ≤ ε₀ * (1 - ε₀) * β := by
    rw [hδ_eq, hβ_eq, show ε₀ * (1 - ε₀) * ((mU1 + mU2) / r) = ε₀ * (1 - ε₀) * (mU1 + mU2) / r by ring]
    refine div_le_div_of_nonneg_right ?_ hr_pos.le
    have h2 := mul_le_mul_of_nonneg_left (show (1 / ε₀) * mU2 ≤ (1 - ε₀) * mU1 by linarith) hε0.le
    rw [show ε₀ * ((1 / ε₀) * mU2) = mU2 by field_simp [ne_of_gt hε0]] at h2
    nlinarith [mul_nonneg hε0.le (mul_nonneg (by linarith : 0 ≤ 1 - ε₀) hmU2_nn)]
  have h33_lt_β : 33 * jy12Eta ε₀ < β := by
    have : jy12Eta ε₀ < 1 / 200 := by
      unfold jy12Eta; rw [div_lt_div_iff₀ (by linarith) (by norm_num)]; nlinarith [sq_nonneg ε₀]
    linarith
  have hgap : (δ + 22 * jy12Eta ε₀) / (β - 33 * jy12Eta ε₀) < (1 - ε₀ ^ 3) * ε₀ / (1 + ε₀) := by
    set η := jy12Eta ε₀; set εt := (1 - ε₀ ^ 3) * ε₀ / (1 + ε₀)
    have hεt_diff : εt - ε₀ * (1 - ε₀) = ε₀ ^ 3 * (1 - ε₀) / (1 + ε₀) := by
      dsimp only [εt]; field_simp [show 1 + ε₀ ≠ 0 by linarith]; ring
    have hεt_le1 : εt < 1 := by dsimp only [εt]; rw [div_lt_one (by linarith)]; nlinarith [sq_nonneg ε₀]
    rw [div_lt_iff₀ (by linarith)]
    have hη_eq : 200 * η = εt - ε₀ * (1 - ε₀) := by
      rw [hεt_diff]; dsimp only [η, jy12Eta]; field_simp [show 1 + ε₀ ≠ 0 by linarith]
    have hη_pos := (jy12Eta_bounds hε0 hε1).1
    nlinarith [show εt * (β - 33 * η) - (ε₀ * (1 - ε₀) * β + 22 * η) =
      (εt - ε₀ * (1 - ε₀)) * β - (33 * εt + 22) * η by ring]
  let G : X → Y → Z → Prop := fun x y o => if U2 (x, y) then o ≠ z₀ else o = f x y
  refine ⟨μ, δ, evProb_nonneg _ _, hβ_gt_half, h33_lt_β, hgap, G,
    evProb_mono μ fun xy hdis => by by_contra hnot; obtain ⟨o, ho⟩ := hdis; exact ho (by simp [G, hnot]), ?_⟩
  intro W hWerr; by_contra hWge
  have hW_ge : (1 / V) / ε₀ ^ 3 ≤ evProb μ (rectMem W) := by
    have h := not_lt.mp hWge
    rwa [show (2 : ℝ) ^ (-(Real.logb 2 V + 3 * Real.logb 2 ε₀)) = (1 / V) / ε₀ ^ 3 by
      rw [show -(Real.logb 2 V + 3 * Real.logb 2 ε₀) = -Real.logb 2 V + -(3 * Real.logb 2 ε₀) by ring,
        Real.rpow_add (by norm_num), Real.rpow_neg (by norm_num), Real.rpow_neg (by norm_num),
        Real.rpow_logb (by norm_num) (by norm_num) hVpos,
        show (2 : ℝ) ^ (3 * Real.logb 2 ε₀) = ((2 : ℝ) ^ Real.logb 2 ε₀) ^ (3 : ℕ) by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; ring_nf,
        Real.rpow_logb (by norm_num) (by norm_num) hε0]; ring] at h
  have hdual_μ : (∑ xy : X × Y, if rectMem W xy ∧ U1 xy then μ.p xy else 0) -
      (1 / ε₀) * (∑ xy : X × Y, if rectMem W xy ∧ (U2 xy ∨ U0 xy) then μ.p xy else 0) ≤ 1 / r := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    have h1 : (∑ xy : X × Y, ((if rectMem W xy ∧ U1 xy then μ.p xy else 0) -
        (1 / ε₀) * (if rectMem W xy ∧ (U2 xy ∨ U0 xy) then μ.p xy else 0))) =
        (∑ xy : X × Y, if rectMem W xy then (if f xy.1 xy.2 = z₀ then lam xy - phi xy else -lam xy) else 0) / r := by
      rw [Finset.sum_div]; refine Finset.sum_congr rfl fun xy _ => ?_
      by_cases hW : rectMem W xy
      · by_cases hz : f xy.1 xy.2 = z₀
        · rw [← hdiff_eq xy hz]; have h0 : ¬ U0 xy := fun h => h hz
          by_cases h1 : U1 xy
          · have h2 : ¬ U2 xy := fun h => hdisj12 xy ⟨h1, h⟩
            simp [hW, hz, h1, h2, h0, μ, μ', le_antisymm (not_lt.mp fun hp => h2 ⟨hz, hp⟩) (by unfold phi'; simp [hz])]
          · have hl0 : lam' xy = 0 := le_antisymm (not_lt.mp fun h => h1 ⟨hz, h⟩) (by unfold lam'; simp [hz])
            by_cases h2 : U2 xy
            · simp [hW, hz, h1, h2, h0, μ, μ', hl0]; field_simp [ne_of_gt hε0, ne_of_gt hr_pos]
            · simp [hW, hz, h1, h2, h0, hl0,
                le_antisymm (not_lt.mp fun hp => h2 ⟨hz, hp⟩) (by unfold phi'; simp [hz])]
        · have hlam' : lam' xy = lam xy := by unfold lam'; simp [hz]
          simp [hW, hz, show ¬ U1 xy from fun h => hz h.1, show ¬ U2 xy from fun h => hz h.1,
            show U0 xy from hz, μ, μ', hlam']
          field_simp [ne_of_gt hε0, ne_of_gt hr_pos]
      · simp [hW]
    rw [h1]; exact div_le_div_of_nonneg_right (by convert hrect W) hr_pos.le
  have hsplitW : (∑ xy : X × Y, if rectMem W xy ∧ U1 xy then μ.p xy else 0) +
      (∑ xy : X × Y, if rectMem W xy ∧ (U2 xy ∨ U0 xy) then μ.p xy else 0) = evProb μ (rectMem W) := by
    rw [evProb_eq_probEvent]; unfold probEvent; rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun xy _ => ?_; by_cases hW : rectMem W xy
    · by_cases hz : f xy.1 xy.2 = z₀
      · have h0 : ¬ U0 xy := fun h => h hz
        by_cases h1 : U1 xy
        · simp [hW, h1, show ¬ U2 xy from fun h => hdisj12 xy ⟨h1, h⟩, h0]
        · by_cases h2 : U2 xy
          · simp [hW, h1, h2, h0]
          · simp [hW, h1, h2, h0, μ, μ', le_antisymm (not_lt.mp fun h => h1 ⟨hz, h⟩) (by unfold lam'; simp [hz])]
      · simp [hW, show ¬ U1 xy from fun h => hz h.1, show ¬ U2 xy from fun h => hz h.1, show U0 xy from hz]
    · simp [hW]
  have hG_err : (∑ xy : X × Y, if rectMem W xy ∧ (U2 xy ∨ U0 xy) then μ.p xy else 0) ≤
      evProb μ (fun xy => rectMem W xy ∧ ¬ G xy.1 xy.2 z₀) := by
    rw [evProb_eq_probEvent]; unfold probEvent; refine Finset.sum_le_sum fun xy _ => ?_
    split_ifs with h1 h2
    · exact le_rfl
    · exfalso; apply h2; refine ⟨h1.1, ?_⟩; unfold G
      rcases h1.2 with hU2 | hU0
      · simp [hU2]
      · simp [show ¬ U2 xy from fun h => hU0 h.1, Ne.symm hU0]
    · exact μ.nonneg xy
    · exact le_rfl
  have h1r_le : 1 / r ≤ ε₀ ^ 3 * evProb μ (rectMem W) := by
    have h1 : 1 / r ≤ 1 / V := one_div_le_one_div_of_le hVpos (hV_le.trans hr_ge_V')
    have h2 := mul_le_mul_of_nonneg_left hW_ge (by positivity : 0 ≤ ε₀ ^ 3)
    rw [show ε₀ ^ 3 * ((1 / V) / ε₀ ^ 3) = 1 / V by field_simp [ne_of_gt hε0]] at h2; linarith
  have hmul := mul_le_mul_of_nonneg_left hdual_μ hε0.le
  rw [mul_sub, show ε₀ * ((1 / ε₀) * ∑ xy : X × Y, if rectMem W xy ∧ (U2 xy ∨ U0 xy) then μ.p xy else 0) =
    ∑ xy : X × Y, if rectMem W xy ∧ (U2 xy ∨ U0 xy) then μ.p xy else 0 by field_simp [ne_of_gt hε0]] at hmul
  have hfinal : (1 - ε₀ ^ 3) * ε₀ / (1 + ε₀) * evProb μ (rectMem W) ≤
      evProb μ (fun xy => rectMem W xy ∧ ¬ G xy.1 xy.2 z₀) := by
    rw [show (1 - ε₀ ^ 3) * ε₀ / (1 + ε₀) * evProb μ (rectMem W) =
      ((1 - ε₀ ^ 3) * ε₀ * evProb μ (rectMem W)) / (1 + ε₀) by ring, div_le_iff₀ (by linarith)]
    nlinarith
  linarith

/-- **`HJ14` Theorem 2.4 (General Smooth-Rectangle Dual Strong Direct Product Theorem):**
For every `ε₀ ∈ (0, 1)`, with universal `η := jy12Eta ε₀ ∈ (0, 1 / 33)`, every total function `f`,
output `z₀`, feasible dual witness `(lam, phi)` with `0 < V := srecDualObj f ε₀ z₀ lam phi`, and `t : ℕ`,
any public-coin `t`-fold protocol with error `< 1 - (1 - η)^⌊(η² / 32) t⌋₊` requires
`(η² / 32) * t * (log₂ V + 3 log₂ ε₀ - 5 / η - 1) ≤ B`. -/
theorem hj14_thm2_4_srecDual_sdpt {X Y Z : Type} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y] [Nonempty Z]
    {t B : ℕ} (f : X → Y → Z) (z₀ : Z) {ε₀ ε_err : ℝ} (hε0 : 0 < ε₀) (hε1 : ε₀ < 1)
    {lam phi : X × Y → ℝ} (hd : IsSrecDualFeasible f z₀ lam phi) (hVpos : 0 < srecDualObj f ε₀ z₀ lam phi)
    (hε_lt : ε_err < 1 - (1 - jy12Eta ε₀) ^ Nat.floor ((jy12Eta ε₀ ^ 2 / 32) * (t : ℝ)))
    (hcost : HasRandCCCost (fnDirectProd t f) ε_err B) :
    (jy12Eta ε₀ ^ 2 / 32) * (t : ℝ) *
      (Real.logb 2 (srecDualObj f ε₀ z₀ lam phi) + 3 * Real.logb 2 ε₀ - 5 / jy12Eta ε₀ - 1) ≤ (B : ℝ) := by
  obtain ⟨μ, δ, _, _, h33, hgap, hsrec⟩ := jy12_lemma6_dual_to_dist f z₀ hε0 hε1 hd hVpos
  have hη_b := jy12Eta_bounds hε0 hε1
  have hεt_nn : 0 ≤ (1 - ε₀ ^ 3) * ε₀ / (1 + ε₀) := by
    have : 0 ≤ 1 - ε₀ ^ 3 := by nlinarith [sq_nonneg ε₀]
    positivity
  exact jy12_thm1_rand_fn_sdpt f μ z₀ hη_b.1 hη_b.2 hεt_nn h33 hgap hsrec hε_lt hcost

end ZeroFarkasDualAndRepairedLemma6

end PNP.JY12SmoothRectSDPTTheorem
