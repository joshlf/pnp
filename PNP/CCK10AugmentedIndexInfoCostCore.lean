/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Dinur23HellingerAndMissingElementCore
import PNP.MNSW98RoundEliminationCore
import PNP.FJM14TwoStreamInfoLowerBoundsCore
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Augmented Index Information-Cost Tradeoffs Under Easy Distributions (`CCK10`, Section 2)

This module formalizes Section 2 of Amit Chakrabarti, Graham Cormode, Ranganath Kondapally, and
Andrew McGregor, *"Information Cost Tradeoffs for Augmented Index and Streaming Language
Recognition"*, *FOCS 2010* (`https://doi.org/10.1109/focs.2010.44`), *SICOMP 2013*
(`https://doi.org/10.1137/100816481`), `https://arxiv.org/abs/1004.3304v1`:

1. **`AI_n`, Input Distributions `μ` & `μ₀`, and Conditioning / Chain-Rule Tools (`Section 1`):**
   - Defines `aiFn`, Bob's prefix-augmented view `BobView n` / `bobView`, the uniform distribution
     `aiUniformDist` (`μ`), and the zero-output easy distribution `aiEasyDist` (`μ₀ = μ | (X_K = C)`).
   - Proves exact entropy evaluations under `μ₀`, fiber-cardinality conditional entropy bounds,
     the binary-vector entropy chain rule, and the base-2 `L₁`-Pinsker bound via
     `PNP.MNSW98RoundEliminationCore.pinsker_ineq`.
2. **Two-Party Private/Public-Coin Protocols, `Lemma 2.2`, and Shared-Prefix `Lemma 2.5` (`Section 2`):**
   - Wraps `PNP.Dinur23HellingerAndMissingElementCore.PrivCoinProtocol` into `TwoPartyPrivProto` and
     `TwoPartyPubProto`, defines `icostA` and `icostB`, proves `icostA ≤ aliceBits` and
     `icostB ≤ bobBits` via the transcript chain rule, proves the multi-expectation averaging lemma
     (`lem_2_2_multi_expect`), and deduces the shared-prefix factorization lemma
     (`lem_2_5_shared_prefix_rect`) from `Dinur23.privCoinProtocol_rect`.
3. **Convexity of `H_b⁻¹`, `Claims 2.7–2.8`, Fat Transcript `Lemma 2.6`, & `Theorem 2.3` (`Section 3`):**
   - Proves concavity and strict monotonicity of `binEntropy` on `[0, 1/2]` via
     `PNP.FJM14TwoStreamInfoLowerBoundsCore.sum_zeroSafeBinEnt_le`, constructs `binEntropyInv`, and
     proves `ConvexOn ℝ (Set.Icc 0 1) binEntropyInv`.
   - Proves `claim_2_7`, `claim_2_8`, the Fat Transcript Lemma (`lem_2_6_fat_transcript`), and the
     main information-cost tradeoff `thm_2_3_ai_icost_tradeoff` (`icostA = Ω(n)` or `icostB = Ω(1)`).
-/

set_option autoImplicit false

namespace PNP.CCK10AugmentedIndexInfoCostCore

open scoped BigOperators
open PNP.IK10MomentMethodChernoffCore
open PNP.KLNRSLDPtoSQEquivalenceCore
open PNP.Dinur23HellingerAndMissingElementCore
open PNP.BassilySmithShuffleSeparationCore

/-! ## Section 1: `AI_n`, Distributions `μ` & `μ₀`, Chain Rule, & Pinsker Bridge -/

section SetupAndEntropy

/-- `AUGMENTED-INDEX` Boolean function `AI_n(x, k, c) = x_k ⊕ c` (`true` iff `x k ≠ c`). -/
def aiFn {n : Nat} (x : Fin n → Bool) (k : Fin n) (c : Bool) : Bool :=
  xor (x k) c

/-- Bob's input in `AI_n`: index `k`, prefix `x_{0..k-1}`, and check bit `c`. -/
abbrev BobView (n : Nat) : Type :=
  (k : Fin n) × (Fin k.1 → Bool) × Bool

/-- Extract Bob's prefix-augmented input `(k, x|_{<k}, c)` from `(x, k, c)`. -/
def bobView {n : Nat} (x : Fin n → Bool) (k : Fin n) (c : Bool) : BobView n :=
  ⟨k, fun i => x ⟨i.1, lt_trans i.2 k.isLt⟩, c⟩

/-- `bobView` equality characterizes exact prefix agreement up to `k`. -/
theorem bobView_eq_iff {n : Nat} {x₁ x₂ : Fin n → Bool} {k₁ k₂ : Fin n} {c₁ c₂ : Bool} :
    bobView x₁ k₁ c₁ = bobView x₂ k₂ c₂ ↔
      k₁ = k₂ ∧ c₁ = c₂ ∧ ∀ i : Fin n, i.1 < k₁.1 → x₁ i = x₂ i := by
  constructor
  · intro h
    cases k₁ with
    | mk v₁ hv₁ =>
      cases k₂ with
      | mk v₂ hv₂ =>
        have hk : (⟨v₁, hv₁⟩ : Fin n) = ⟨v₂, hv₂⟩ := congrArg Sigma.fst h
        cases hk
        simp only [bobView, Sigma.mk.inj_iff, heq_eq_eq, Prod.mk.injEq] at h
        refine ⟨rfl, h.2.2, fun i hi => ?_⟩
        exact congrFun h.2.1 ⟨i.1, hi⟩
  · rintro ⟨rfl, rfl, hpre⟩
    simp only [bobView, Sigma.mk.inj_iff, heq_eq_eq, Prod.mk.injEq, and_true, true_and]
    funext i
    exact hpre ⟨i.1, lt_trans i.2 k₁.isLt⟩ i.2

/-- Uniform input distribution `μ` on `{0, 1}^n × [n] × {0, 1}` (CCK10 Definition 2.1). -/
noncomputable def aiUniformDist (n : Nat) [NeZero n] :
    ProbDist ((Fin n → Bool) × Fin n × Bool) :=
  unifProbDist ((Fin n → Bool) × Fin n × Bool)

/-- Easy (`0`-output) input distribution `μ₀ := μ | (X_K = C)` on `{0, 1}^n × [n] × {0, 1}`
(CCK10 Definition 2.1). -/
noncomputable def aiEasyDist (n : Nat) [NeZero n] :
    ProbDist ((Fin n → Bool) × Fin n × Bool) where
  p z := if z.1 z.2.1 = z.2.2 then ((n : ℝ) * (2 : ℝ) ^ n)⁻¹ else 0
  nonneg z := by
    split_ifs
    · positivity
    · exact le_rfl
  sum_one := by
    have hn : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
    rw [Fintype.sum_prod_type]
    have hinner : ∀ x : Fin n → Bool,
        (∑ kc : Fin n × Bool,
          if x kc.1 = kc.2 then ((n : ℝ) * (2 : ℝ) ^ n)⁻¹ else 0) =
        ((2 : ℝ) ^ n)⁻¹ := by
      intro x
      rw [Fintype.sum_prod_type]
      have hkc : ∀ k : Fin n,
          (∑ c : Bool, if x k = c then ((n : ℝ) * (2 : ℝ) ^ n)⁻¹ else 0) =
          ((n : ℝ) * (2 : ℝ) ^ n)⁻¹ := fun k => by
        rw [Fintype.sum_bool]
        cases x k <;> simp
      simp_rw [hkc]
      simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      field_simp [hn.ne']
    simp_rw [hinner]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_bool, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    have h2 : (2 : ℝ) ^ n ≠ 0 := by positivity
    exact mul_inv_cancel₀ h2

/-- Pointwise mass formula for `aiUniformDist n`. -/
theorem aiUniformDist_p {n : Nat} [NeZero n] (x : Fin n → Bool) (k : Fin n) (c : Bool) :
    (aiUniformDist n).p (x, k, c) = (2 * (n : ℝ) * (2 : ℝ) ^ n)⁻¹ := by
  unfold aiUniformDist unifProbDist
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool,
    Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  ring_nf

/-- Under `μ`, the event `X_K = C` (`AI = 0`) has exact probability `1 / 2`. -/
theorem probEvent_aiUniformDist_easy {n : Nat} [NeZero n] :
    probEvent (aiUniformDist n) (fun z => z.1 z.2.1 = z.2.2) = 1 / 2 := by
  have hn : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  unfold probEvent
  rw [Fintype.sum_prod_type]
  have hinner : ∀ x : Fin n → Bool,
      (∑ kc : Fin n × Bool,
        if x kc.1 = kc.2 then (aiUniformDist n).p (x, kc) else 0) =
      (n : ℝ) * (2 * (n : ℝ) * (2 : ℝ) ^ n)⁻¹ := by
    intro x
    rw [Fintype.sum_prod_type]
    have hkc : ∀ k : Fin n,
        (∑ c : Bool, if x k = c then (aiUniformDist n).p (x, k, c) else 0) =
        (2 * (n : ℝ) * (2 : ℝ) ^ n)⁻¹ := fun k => by
      rw [Fintype.sum_bool]
      cases x k <;> simp [aiUniformDist_p]
    simp_rw [hkc, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  simp_rw [hinner]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_bool, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  have h2 : (2 : ℝ) ^ n ≠ 0 := by positivity
  field_simp [hn.ne', h2]

/-- `μ₀` is bounded pointwise by `2 * μ`: `∀ z, (aiEasyDist n).p z ≤ 2 * (aiUniformDist n).p z`. -/
theorem aiEasyDist_le_two_mul_aiUniformDist {n : Nat} [NeZero n]
    (z : (Fin n → Bool) × Fin n × Bool) :
    (aiEasyDist n).p z ≤ 2 * (aiUniformDist n).p z := by
  rcases z with ⟨x, k, c⟩
  rw [aiUniformDist_p x k c]
  dsimp only [aiEasyDist]
  split_ifs
  · have hn : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
    have h2 : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    have heq : 2 * (2 * (n : ℝ) * (2 : ℝ) ^ n)⁻¹ = ((n : ℝ) * (2 : ℝ) ^ n)⁻¹ := by
      field_simp [hn.ne', h2.ne']
    rw [heq]
  · positivity

/-- Conditioning a `ProbDist Ω` on a positive-probability decidable event `E`. -/
noncomputable def condOnPred {Ω : Type*} [Fintype Ω] (D : ProbDist Ω) (E : Ω → Prop)
    [DecidablePred E] (hpos : 0 < probEvent D E) : ProbDist Ω where
  p ω := if E ω then D.p ω / probEvent D E else 0
  nonneg ω := by
    split_ifs
    · exact div_nonneg (D.nonneg ω) hpos.le
    · exact le_rfl
  sum_one := by
    have hsum : ∑ ω : Ω, (if E ω then D.p ω / probEvent D E else 0) =
        (∑ ω : Ω, if E ω then D.p ω else 0) / probEvent D E := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun ω _ => ?_
      split_ifs <;> simp
    rw [hsum]
    exact div_self hpos.ne'

/-- `condOnPred` applied to `aiUniformDist n` on `X_K = C` equals `aiEasyDist n`. -/
theorem condOnPred_aiUniformDist_eq_aiEasyDist {n : Nat} [NeZero n] :
    condOnPred (aiUniformDist n) (fun z => z.1 z.2.1 = z.2.2)
      (by rw [probEvent_aiUniformDist_easy]; norm_num) = aiEasyDist n := by
  ext ⟨x, k, c⟩
  unfold condOnPred aiEasyDist
  dsimp only
  rw [probEvent_aiUniformDist_easy, aiUniformDist_p]
  split_ifs
  · have hn : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
    have h2 : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    field_simp [hn.ne', h2.ne']
  · rfl

/-- Pointwise mass formula for `condFst J b` when `0 < (sndMarginal J).p b`. -/
theorem condFst_p_of_pos {α β : Type*} [Fintype α] [Fintype β] [Nonempty α]
    (J : ProbDist (α × β)) {b : β} (hb : 0 < (sndMarginal J).p b) (a : α) :
    (condFst J b).p a = J.p (a, b) / (sndMarginal J).p b := by
  simp [condFst, hb]

/-- Conditioned on `b : β`, the conditional entropy `H₂(A | B)` is at most `log₂ M` whenever every
positive-mass fiber `b` has support size `≤ M`. -/
theorem condEntropy2_le_logb2_fiber {α β : Type*} [Fintype α] [Fintype β] [Nonempty α]
    (J : ProbDist (α × β)) {M : Nat} (_hM : 1 ≤ M)
    (hfib : ∀ b : β, 0 < (sndMarginal J).p b →
      (Finset.univ.filter fun a : α => 0 < J.p (a, b)).card ≤ M) :
    condEntropy2 J ≤ Real.logb 2 M := by
  rw [condEntropy2_eq_expect]
  have hterm : ∀ b : β, (sndMarginal J).p b * entropy2 (condFst J b) ≤
      (sndMarginal J).p b * Real.logb 2 M := fun b => by
    by_cases hb : 0 < (sndMarginal J).p b
    · refine mul_le_mul_of_nonneg_left ?_ hb.le
      let S : Finset α := Finset.univ.filter fun a : α => 0 < J.p (a, b)
      have hS_ne : S.Nonempty := by
        by_contra hne
        rw [Finset.not_nonempty_iff_eq_empty] at hne
        have hsum0 : (sndMarginal J).p b = 0 := by
          unfold sndMarginal
          refine Finset.sum_eq_zero fun a _ => ?_
          have ha : a ∉ S := by rw [hne]; exact Finset.notMem_empty a
          rw [Finset.mem_filter] at ha
          have hle : J.p (a, b) ≤ 0 := by
            by_contra hlt
            exact ha ⟨Finset.mem_univ a, not_le.mp hlt⟩
          exact le_antisymm hle (J.nonneg (a, b))
        linarith
      have hS_pos : (0 : ℝ) < S.card := Nat.cast_pos.mpr hS_ne.card_pos
      have hsub : entropy2 (condFst J b) ≤ Real.logb 2 S.card := by
        let D : ProbDist {a : α // a ∈ S} :=
          { p := fun a => (condFst J b).p a.1
            nonneg := fun a => (condFst J b).nonneg a.1
            sum_one := by
              have hrest : ∀ a : α, a ∉ S → (condFst J b).p a = 0 := fun a ha => by
                rw [Finset.mem_filter] at ha
                have hle : J.p (a, b) ≤ 0 := by
                  by_contra hlt
                  exact ha ⟨Finset.mem_univ a, not_le.mp hlt⟩
                have h0 : J.p (a, b) = 0 := le_antisymm hle (J.nonneg (a, b))
                rw [condFst_p_of_pos J hb a, h0, zero_div]
              calc ∑ a : {a : α // a ∈ S}, (condFst J b).p a.1
                  = ∑ a ∈ S, (condFst J b).p a := by
                      rw [← Finset.sum_coe_sort S]
                _ = ∑ a : α, (condFst J b).p a :=
                      Finset.sum_subset (Finset.subset_univ S) fun a _ ha => hrest a ha
                _ = 1 := (condFst J b).sum_one }
        have hD : entropy2 (condFst J b) = entropy2 D := by
          unfold entropy2
          have hzero : ∀ a : α, a ∉ S → -((condFst J b).p a * Real.logb 2 ((condFst J b).p a)) = 0 :=
            fun a ha => by
              rw [Finset.mem_filter] at ha
              have h0 : J.p (a, b) = 0 := le_antisymm (not_lt.mp fun h => ha ⟨Finset.mem_univ a, h⟩)
                (J.nonneg (a, b))
              rw [condFst_p_of_pos J hb a, h0, zero_div]
              simp
          rw [← Finset.sum_subset (Finset.subset_univ S) fun a _ ha => hzero a ha]
          exact (Finset.sum_coe_sort S fun a => -((condFst J b).p a * Real.logb 2 ((condFst J b).p a))).symm
        rw [hD]
        have hcard := entropy2_le_logb2_card D
        simpa [Fintype.card_coe] using hcard
      have hlog : Real.logb 2 (S.card : ℝ) ≤ Real.logb 2 (M : ℝ) := by
        unfold Real.logb
        refine div_le_div_of_nonneg_right ?_ (Real.log_pos (by norm_num)).le
        exact Real.log_le_log hS_pos (by exact_mod_cast hfib b hb)
      exact le_trans hsub hlog
    · have hb0 : (sndMarginal J).p b = 0 := le_antisymm (not_lt.mp hb) ((sndMarginal J).nonneg b)
      simp [hb0]
  calc ∑ b : β, (sndMarginal J).p b * entropy2 (condFst J b)
      ≤ ∑ b : β, (sndMarginal J).p b * Real.logb 2 M := Finset.sum_le_sum fun b _ => hterm b
    _ = (∑ b : β, (sndMarginal J).p b) * Real.logb 2 M := (Finset.sum_mul _ _ _).symm
    _ = Real.logb 2 M := by rw [(sndMarginal J).sum_one, one_mul]

/-- Conditioning `A` on `(B, C)` cannot increase entropy vs conditioning on `B` alone:
`H₂(A | (B, C)) ≤ H₂(A | B)`. -/
theorem condEntropy2_pair_right_le {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq α] [DecidableEq β] [Nonempty α] [Nonempty β] [Nonempty γ]
    (J : ProbDist (α × β × γ)) :
    condEntropy2 J ≤ condEntropy2 (mapProbDist (fun abc => (abc.1, abc.2.1)) J) := by
  let J' : ProbDist ((α × γ) × β) :=
    { p := fun acb => J.p (acb.1.1, (acb.2, acb.1.2))
      nonneg := fun acb => J.nonneg _
      sum_one := by
        let e : (α × γ) × β ≃ α × β × γ :=
          { toFun := fun acb => (acb.1.1, (acb.2, acb.1.2))
            invFun := fun abc => ((abc.1, abc.2.2), abc.2.1)
            left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
            right_inv := fun ⟨_, _, _⟩ => rfl }
        rw [Fintype.sum_equiv e (fun acb => J.p (acb.1.1, (acb.2, acb.1.2))) J.p (fun _ => rfl)]
        exact J.sum_one }
  have hL : condEntropy2 J = ∑ b : β, (sndMarginal J').p b *
      condEntropy2 (condFst J' b) := by
    rw [condEntropy2_eq_expect, Fintype.sum_prod_type]
    have hsb : ∀ b : β, (sndMarginal J').p b =
        ∑ c : γ, (sndMarginal J).p (b, c) := fun b => by
      unfold sndMarginal J'; dsimp only
      rw [Fintype.sum_prod_type, Finset.sum_comm]
    have hterm : ∀ b : β, (sndMarginal J').p b * condEntropy2 (condFst J' b) =
        ∑ c : γ, (sndMarginal J).p (b, c) * entropy2 (condFst J (b, c)) := fun b => by
      rw [condEntropy2_eq_expect, Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      by_cases hb : 0 < (sndMarginal J').p b
      · have hsndc : (sndMarginal (condFst J' b)).p c =
            (sndMarginal J).p (b, c) / (sndMarginal J').p b := by
          unfold sndMarginal
          simp_rw [condFst_p_of_pos J' hb]
          rw [← Finset.sum_div]
          rfl
        by_cases hbc : 0 < (sndMarginal J).p (b, c)
        · have hc_pos : 0 < (sndMarginal (condFst J' b)).p c := by
            rw [hsndc]; exact div_pos hbc hb
          have heq_dist : condFst (condFst J' b) c = condFst J (b, c) := by
            ext a
            rw [condFst_p_of_pos (condFst J' b) hc_pos a,
              condFst_p_of_pos J' hb (a, c), condFst_p_of_pos J hbc a, hsndc]
            change (J.p (a, (b, c)) / (sndMarginal J').p b) / ((sndMarginal J).p (b, c) / (sndMarginal J').p b) = _
            field_simp [hb.ne', hbc.ne']
          rw [heq_dist, hsndc]
          field_simp [hb.ne']
        · have hbc0 : (sndMarginal J).p (b, c) = 0 :=
            le_antisymm (not_lt.mp hbc) ((sndMarginal J).nonneg (b, c))
          have hc0 : (sndMarginal (condFst J' b)).p c = 0 := by rw [hsndc, hbc0, zero_div]
          simp [hc0, hbc0]
      · have hb0 : (sndMarginal J').p b = 0 := le_antisymm (not_lt.mp hb) ((sndMarginal J').nonneg b)
        have hle : (sndMarginal J).p (b, c) ≤ (sndMarginal J').p b := by
          rw [hsb b]
          exact Finset.single_le_sum (fun c' _ => (sndMarginal J).nonneg (b, c')) (Finset.mem_univ c)
        have hbc0 : (sndMarginal J).p (b, c) = 0 :=
          le_antisymm (hb0 ▸ hle) ((sndMarginal J).nonneg (b, c))
        simp [hb0, hbc0]
    symm
    refine Finset.sum_congr rfl fun b _ => hterm b
  have hR : condEntropy2 (mapProbDist (fun abc => (abc.1, abc.2.1)) J) =
      ∑ b : β, (sndMarginal J').p b * entropy2 (fstMarginal (condFst J' b)) := by
    rw [condEntropy2_eq_expect]
    have hsnd_eq : ∀ b : β, (sndMarginal (mapProbDist (fun abc => (abc.1, abc.2.1)) J)).p b =
        (sndMarginal J').p b := fun b => by
      unfold sndMarginal mapProbDist J'; dsimp only
      rw [Fintype.sum_prod_type]
      have h1 : ∀ a : α, (∑ x : α × β × γ, if (x.1, x.2.1) = (a, b) then J.p x else 0) =
          ∑ c : γ, J.p (a, (b, c)) := fun a => by
        rw [Fintype.sum_prod_type]
        have ha : ∀ a' : α, (∑ bc : β × γ, if (a', bc.1) = (a, b) then J.p (a', bc) else 0) =
            if a' = a then ∑ c : γ, J.p (a, (b, c)) else 0 := fun a' => by
          by_cases ha' : a' = a
          · subst ha'; rw [Fintype.sum_prod_type]
            have hb : ∀ b' : β, (∑ c : γ, if (a', b') = (a', b) then J.p (a', (b', c)) else 0) =
                if b' = b then ∑ c : γ, J.p (a', (b, c)) else 0 := fun b' => by
              by_cases hb' : b' = b
              · subst hb'; simp
              · simp [hb']
            simp_rw [hb]
            simp
          · simp [ha']
        simp_rw [ha]
        simp
      simp_rw [h1]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [hsnd_eq b]
    by_cases hb : 0 < (sndMarginal J').p b
    · congr 1
      have heq : condFst (mapProbDist (fun abc => (abc.1, abc.2.1)) J) b =
          fstMarginal (condFst J' b) := by
        ext a
        have hb' : 0 < (sndMarginal (mapProbDist (fun abc => (abc.1, abc.2.1)) J)).p b :=
          hsnd_eq b ▸ hb
        rw [condFst_p_of_pos _ hb' a]
        unfold fstMarginal
        simp_rw [condFst_p_of_pos J' hb]
        rw [← Finset.sum_div, hsnd_eq b]
        congr 1
        unfold mapProbDist J'; dsimp only
        rw [Fintype.sum_prod_type]
        have ha : ∀ a' : α, (∑ bc : β × γ, if (a', bc.1) = (a, b) then J.p (a', bc) else 0) =
            if a' = a then ∑ c : γ, J.p (a, (b, c)) else 0 := fun a' => by
          by_cases ha' : a' = a
          · subst ha'; rw [Fintype.sum_prod_type]
            have hb0 : ∀ b' : β, (∑ c : γ, if (a', b') = (a', b) then J.p (a', (b', c)) else 0) =
                if b' = b then ∑ c : γ, J.p (a', (b, c)) else 0 := fun b' => by
              by_cases hb' : b' = b
              · subst hb'; simp
              · simp [hb']
            simp_rw [hb0]
            simp
          · simp [ha']
        simp_rw [ha]
        simp
      rw [heq]
    · have hb0 : (sndMarginal J').p b = 0 := le_antisymm (not_lt.mp hb) ((sndMarginal J').nonneg b)
      simp [hb0]
  rw [hL, hR]
  refine Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left
    (condEntropy2_le_entropy2 (condFst J' b)) ((sndMarginal J').nonneg b)

/-- Conditioning `A` on `B` decreases under further conditioning on an event indicator `E`:
`Pr[E] * H₂(A | B, E = true) ≤ H₂(A | B)`. -/
theorem condEntropy2_ge_condOnPred_mul {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] [Nonempty α] [Nonempty β]
    (J : ProbDist (α × β)) (E : α × β → Prop) [DecidablePred E]
    (hpos : 0 < probEvent J E) :
    probEvent J E * condEntropy2 (condOnPred J E hpos) ≤ condEntropy2 J := by
  let Jext : ProbDist (α × β × Bool) :=
    { p := fun abb => if (if E (abb.1, abb.2.1) then true else false) = abb.2.2
        then J.p (abb.1, abb.2.1) else 0
      nonneg := fun abb => by
        by_cases he : E (abb.1, abb.2.1) <;> by_cases hb : abb.2.2 <;> simp [he, hb, J.nonneg]
      sum_one := by
        rw [Fintype.sum_prod_type]
        have h1 : ∀ a : α, (∑ bc : β × Bool,
            if (if E (a, bc.1) then true else false) = bc.2 then J.p (a, bc.1) else 0) =
            ∑ b : β, J.p (a, b) := fun a => by
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [Fintype.sum_bool]
          by_cases he : E (a, b) <;> simp [he]
        simp_rw [h1, ← Fintype.sum_prod_type]
        exact J.sum_one }
  have hm : mapProbDist (fun abb : α × β × Bool => (abb.1, abb.2.1)) Jext = J := by
    ext ⟨a, b⟩
    unfold mapProbDist Jext; dsimp only
    rw [Fintype.sum_prod_type]
    have ha : ∀ a' : α, (∑ bc : β × Bool,
        if (a', bc.1) = (a, b) then
          (if (if E (a', bc.1) then true else false) = bc.2 then J.p (a', bc.1) else 0)
        else 0) = if a' = a then J.p (a, b) else 0 := fun a' => by
      by_cases ha' : a' = a
      · subst ha'; rw [Fintype.sum_prod_type]
        have hb : ∀ b' : β, (∑ c : Bool,
            if (a', b') = (a', b) then
              (if (if E (a', b') then true else false) = c then J.p (a', b') else 0)
            else 0) = if b' = b then J.p (a', b) else 0 := fun b' => by
          by_cases hb' : b' = b
          · subst hb'; rw [Fintype.sum_bool]; by_cases he : E (a', b') <;> simp [he]
          · simp [hb']
        simp_rw [hb]
        simp
      · simp [ha']
    simp_rw [ha]
    simp
  have hle : condEntropy2 Jext ≤ condEntropy2 J := by
    rw [← hm]; exact condEntropy2_pair_right_le Jext
  have hfib : probEvent J E * condEntropy2 (condOnPred J E hpos) ≤ condEntropy2 Jext := by
    rw [condEntropy2_eq_expect, condEntropy2_eq_expect, Finset.mul_sum]
    have hsplit : ∑ bc : β × Bool, (sndMarginal Jext).p bc * entropy2 (condFst Jext bc) =
        (∑ b : β, (sndMarginal Jext).p (b, true) * entropy2 (condFst Jext (b, true))) +
        (∑ b : β, (sndMarginal Jext).p (b, false) * entropy2 (condFst Jext (b, false))) := by
      rw [Fintype.sum_prod_type]
      simp_rw [Fintype.sum_bool]
      rw [Finset.sum_add_distrib]
    rw [hsplit]
    have hnn_f : 0 ≤ ∑ b : β, (sndMarginal Jext).p (b, false) * entropy2 (condFst Jext (b, false)) :=
      Finset.sum_nonneg fun b _ => mul_nonneg ((sndMarginal Jext).nonneg _) (entropy2_nonneg _)
    have heq_t : ∑ b : β, probEvent J E *
          ((sndMarginal (condOnPred J E hpos)).p b * entropy2 (condFst (condOnPred J E hpos) b)) =
        ∑ b : β, (sndMarginal Jext).p (b, true) * entropy2 (condFst Jext (b, true)) := by
      refine Finset.sum_congr rfl fun b _ => ?_
      have hsnd : (sndMarginal (condOnPred J E hpos)).p b =
          (sndMarginal Jext).p (b, true) / probEvent J E := by
        unfold sndMarginal condOnPred Jext; dsimp only
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun a _ => ?_
        by_cases he : E (a, b) <;> simp [he]
      by_cases hb : 0 < (sndMarginal (condOnPred J E hpos)).p b
      · have hbt : 0 < (sndMarginal Jext).p (b, true) := by
          rw [hsnd] at hb
          exact (div_pos_iff_of_pos_right hpos).mp hb
        have hc : condFst (condOnPred J E hpos) b = condFst Jext (b, true) := by
          ext a
          rw [condFst_p_of_pos _ hb a, condFst_p_of_pos _ hbt a, hsnd]
          dsimp only [condOnPred, Jext]
          by_cases he : E (a, b)
          · simp only [he, ↓reduceIte]
            field_simp [hpos.ne', hbt.ne']
          · simp [he]
        rw [hc, hsnd]
        field_simp [hpos.ne']
      · have hb0 : (sndMarginal (condOnPred J E hpos)).p b = 0 :=
          le_antisymm (not_lt.mp hb) ((sndMarginal (condOnPred J E hpos)).nonneg b)
        have hbt0 : (sndMarginal Jext).p (b, true) = 0 := by
          rw [hsnd] at hb0
          exact (div_eq_zero_iff.mp hb0).resolve_right hpos.ne'
        simp [hb0, hbt0]
    linarith
  exact le_trans hfib hle

/-- Joint distribution of `(x k, x|_{<k})` under `P : ProbDist (Fin n → Bool)`. -/
noncomputable def bitPrefixJoint {n : Nat} (P : ProbDist (Fin n → Bool)) (k : Fin n) :
    ProbDist (Bool × (Fin k.1 → Bool)) :=
  mapProbDist (fun x : Fin n → Bool => (x k, fun i : Fin k.1 => x ⟨i.1, lt_trans i.2 k.isLt⟩)) P

/-- Marginal distribution of prefix `x|_{<k}` under `P : ProbDist (Fin n → Bool)`. -/
noncomputable def prefixMarginal {n : Nat} (P : ProbDist (Fin n → Bool)) (k : Nat) (hk : k ≤ n) :
    ProbDist (Fin k → Bool) :=
  mapProbDist (fun x : Fin n → Bool => fun i : Fin k => x ⟨i.1, lt_of_lt_of_le i.2 hk⟩) P

/-- Helper: `sndMarginal (bitPrefixJoint P k) = prefixMarginal P k.1 k.isLt.le`. -/
theorem sndMarginal_bitPrefixJoint {n : Nat} (P : ProbDist (Fin n → Bool)) (k : Fin n) :
    sndMarginal (bitPrefixJoint P k) = prefixMarginal P k.1 k.isLt.le := by
  ext u
  unfold sndMarginal bitPrefixJoint prefixMarginal mapProbDist
  dsimp only
  rw [Fintype.sum_bool]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hpre : (fun i : Fin k.1 => x ⟨i.1, lt_trans i.2 k.isLt⟩) = u
  · by_cases hxk : x k = true <;> simp [hpre, hxk]
  · simp [hpre]

/-- Base-2 entropy chain rule for binary `n`-bit vectors:
`H₂(X) = ∑_{k < n} H₂(X_k | X_{<k})`. -/
theorem entropy2_chain_rule_bits : ∀ {n : Nat} (P : ProbDist (Fin n → Bool)),
    entropy2 P = ∑ k : Fin n, condEntropy2 (bitPrefixJoint P k)
  | 0, P => by
      have h0 : entropy2 P = 0 := by
        have hle := entropy2_le_logb2_card P
        simp only [Fintype.card_fun, Fintype.card_fin, pow_zero, Nat.cast_one,
          Real.logb_one] at hle
        exact le_antisymm hle (entropy2_nonneg P)
      simp [h0]
  | m + 1, P => by
      let e : (Fin (m + 1) → Bool) ≃ Bool × (Fin m → Bool) :=
        { toFun := fun x => (x ⟨m, Nat.lt_succ_self m⟩, fun i : Fin m => x i.castSucc)
          invFun := fun bu i => if hi : i.1 < m then bu.2 ⟨i.1, hi⟩ else bu.1
          left_inv := fun x => by
            funext i
            by_cases hi : i.1 < m
            · simp [hi]
            · have him : i = ⟨m, Nat.lt_succ_self m⟩ :=
                Fin.ext (Nat.eq_of_le_of_lt_succ (Nat.not_lt.mp hi) i.isLt)
              simp only [dite_eq_right_iff, him]
              intro hlt
              exact absurd hlt (Nat.lt_irrefl m)
          right_inv := fun ⟨b, u⟩ =>
            Prod.ext (by simp) (funext fun i => by simp [i.isLt]) }
      let J := mapProbDist e P
      have hE_eq : entropy2 P = entropy2 J := by
        unfold entropy2
        rw [← Fintype.sum_equiv e (fun x => -(P.p x * Real.logb 2 (P.p x)))
          (fun bu => -(J.p bu * Real.logb 2 (J.p bu)))]
        intro x
        have hp : J.p (e x) = P.p x := by
          dsimp only [J, mapProbDist]
          rw [Finset.sum_eq_single x]
          · simp
          · intro y _ hne
            have : e y ≠ e x := fun h => hne (e.injective h)
            simp [this]
          · intro hx; exact False.elim (hx (Finset.mem_univ _))
        rw [hp]
      have hpair : entropy2 J = entropy2 (sndMarginal J) + condEntropy2 J := by
        have hmi := mutualInfo2_eq_entropy2_sub_condEntropy2 (swapProbDist J)
        have hmi2 := mutualInfo2_eq_entropy2_sub_condEntropy2 J
        rw [mutualInfo2_swap] at hmi
        have hfst : fstMarginal (swapProbDist J) = sndMarginal J := rfl
        have hsnd : sndMarginal (swapProbDist J) = fstMarginal J := rfl
        -- Direct identity `H₂(fst, snd) = H₂(snd) + H₂(fst | snd)` from the definitions.
        unfold entropy2 condEntropy2
        rw [Fintype.sum_prod_type, Finset.sum_comm]
        have hinner : ∀ u : Fin m → Bool,
            (∑ b : Bool, -(J.p (b, u) * Real.logb 2 (J.p (b, u)))) =
            -((sndMarginal J).p u * Real.logb 2 ((sndMarginal J).p u)) +
            ∑ b : Bool, -(J.p (b, u) * Real.logb 2 (J.p (b, u) / (sndMarginal J).p u)) := by
          intro u
          by_cases hu : 0 < (sndMarginal J).p u
          · have hsum_u : ∑ b : Bool, J.p (b, u) = (sndMarginal J).p u := rfl
            have hterm : ∀ b : Bool,
                -(J.p (b, u) * Real.logb 2 (J.p (b, u))) =
                -(J.p (b, u) * Real.logb 2 ((sndMarginal J).p u)) -
                  (J.p (b, u) * Real.logb 2 (J.p (b, u) / (sndMarginal J).p u)) := by
              intro b
              rcases (J.nonneg (b, u)).eq_or_lt with h0 | hbpos
              · rw [← h0]; simp
              · rw [Real.logb_div hbpos.ne' hu.ne']
                ring
            simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← Finset.sum_mul]
            rw [hsum_u]
            ring
          · have hu0 : (sndMarginal J).p u = 0 := le_antisymm (not_lt.mp hu) ((sndMarginal J).nonneg u)
            have hbu0 : ∀ b : Bool, J.p (b, u) = 0 := fun b =>
              le_antisymm (hu0 ▸ le_sndMarginal J b u) (J.nonneg (b, u))
            simp [hu0, hbu0]
        simp_rw [hinner, Finset.sum_add_distrib]
        congr 1
        exact Finset.sum_comm
      have hsnd_eq : sndMarginal J = prefixMarginal P m (Nat.le_succ m) := by
        ext u
        unfold sndMarginal J prefixMarginal mapProbDist
        dsimp only
        rw [Fintype.sum_bool, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun x _ => ?_
        by_cases hpre : (fun i : Fin m => x i.castSucc) = u
        · have hfun : (fun i : Fin m => x ⟨i.1, lt_of_lt_of_le i.2 (Nat.le_succ m)⟩) = u := hpre
          cases hxm : x ⟨m, Nat.lt_succ_self m⟩ <;> simp [e, hpre, hfun, hxm]
        · have hfun : (fun i : Fin m => x ⟨i.1, lt_of_lt_of_le i.2 (Nat.le_succ m)⟩) ≠ u := hpre
          simp [e, hpre, hfun]
      have hlast_eq : J = bitPrefixJoint P ⟨m, Nat.lt_succ_self m⟩ := by
        ext ⟨b, u⟩
        rfl
      have hprefix_ih := entropy2_chain_rule_bits (prefixMarginal P m (Nat.le_succ m))
      have hcast_joint : ∀ k : Fin m,
          bitPrefixJoint (prefixMarginal P m (Nat.le_succ m)) k = bitPrefixJoint P k.castSucc := by
        intro k
        ext ⟨b, u⟩
        unfold bitPrefixJoint prefixMarginal mapProbDist
        dsimp only
        have hcomp : ∀ (g : (Fin m → Bool) → Bool × (Fin k.1 → Bool)),
            (∑ y : Fin m → Bool, if g y = (b, u) then
              (∑ x : Fin (m + 1) → Bool,
                if (fun i : Fin m => x i.castSucc) = y then P.p x else 0) else 0) =
            ∑ x : Fin (m + 1) → Bool,
              if g (fun i : Fin m => x i.castSucc) = (b, u) then P.p x else 0 := by
          intro g
          simp_rw [Finset.ite_sum_zero]
          have hswap : ∑ y : Fin m → Bool, ∑ x : Fin (m + 1) → Bool,
              (if g y = (b, u) then (if (fun i : Fin m => x i.castSucc) = y then P.p x else 0)
               else 0) =
              ∑ x : Fin (m + 1) → Bool, ∑ y : Fin m → Bool,
                (if g y = (b, u) then (if (fun i : Fin m => x i.castSucc) = y then P.p x else 0)
                 else 0) := Finset.sum_comm
          rw [hswap]
          refine Finset.sum_congr rfl fun x _ => ?_
          have hpt : ∀ y : Fin m → Bool,
              (if g y = (b, u) then
                (if (fun i : Fin m => x i.castSucc) = y then P.p x else 0) else 0) =
              if y = (fun i : Fin m => x i.castSucc) then
                (if g (fun i : Fin m => x i.castSucc) = (b, u) then P.p x else 0) else 0 := by
            intro y
            by_cases hy : y = (fun i : Fin m => x i.castSucc)
            · subst hy; simp
            · have hy' : (fun i : Fin m => x i.castSucc) ≠ y := Ne.symm hy
              simp [hy, hy']
          simp_rw [hpt, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        exact hcomp (fun y => (y k, fun i : Fin k.1 => y ⟨i.1, lt_trans i.2 k.isLt⟩))
      rw [hE_eq, hpair, hsnd_eq, hlast_eq, hprefix_ih]
      simp_rw [hcast_joint]
      rw [Fin.sum_univ_castSucc]
      congr 1

/-- Composition law for `mapProbDist`: `mapProbDist g (mapProbDist f P) = mapProbDist (g ∘ f) P`. -/
theorem mapProbDist_comp {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq β] [DecidableEq γ] (f : α → β) (g : β → γ) (P : ProbDist α) :
    mapProbDist g (mapProbDist f P) = mapProbDist (g ∘ f) P := by
  ext c
  unfold mapProbDist
  dsimp only
  have h1 : ∀ b : β, (if g b = c then ∑ a : α, if f a = b then P.p a else 0 else 0) =
      ∑ a : α, (if g b = c then if f a = b then P.p a else 0 else 0) := fun b => by
    split_ifs <;> simp
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  have h2 : ∀ b : β, (if g b = c then if f a = b then P.p a else 0 else 0) =
      if b = f a then (if g (f a) = c then P.p a else 0) else 0 := fun b => by
    by_cases hb : b = f a
    · subst hb; simp
    · have hb' : f a ≠ b := Ne.symm hb
      simp [hb, hb']
  simp_rw [h2, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rfl

/-- Conditional entropy of a Boolean variable given `α` equals the expected `binaryEntropy` of its
`false` (or `true`) conditional probability. -/
theorem condEntropy2_bool_eq_expect {α : Type*} [Fintype α] (J : ProbDist (Bool × α)) :
    condEntropy2 J = ∑ u : α, (sndMarginal J).p u *
      PNP.Fortnow87EntropyCollisionBoundCore.binaryEntropy ((condFst J u).p false) := by
  rw [condEntropy2_eq_expect]
  refine Finset.sum_congr rfl fun u _ => ?_
  by_cases hu : 0 < (sndMarginal J).p u
  · congr 1
    have hsum : (condFst J u).p false + (condFst J u).p true = 1 := by
      have hs := (condFst J u).sum_one
      rw [Fintype.sum_bool] at hs
      linarith
    have h1m : 1 - (condFst J u).p false = (condFst J u).p true := by linarith
    unfold entropy2 PNP.Fortnow87EntropyCollisionBoundCore.binaryEntropy
    rw [Fintype.sum_bool, h1m, add_comm]
    have hc : ∀ b : Bool, -((condFst J u).p b * Real.logb 2 ((condFst J u).p b)) =
        if 0 < (condFst J u).p b then
          -(condFst J u).p b * Real.logb 2 ((condFst J u).p b) else 0 := fun b => by
      rcases ((condFst J u).nonneg b).eq_or_lt with h0 | hpos
      · simp [← h0]
      · simp [hpos, neg_mul]
    rw [hc false, hc true]
  · have hu0 : (sndMarginal J).p u = 0 := le_antisymm (not_lt.mp hu) ((sndMarginal J).nonneg u)
    simp [hu0]

/-- `L₁` distance `‖P - Q‖₁ = ∑ ω, |P.p ω - Q.p ω|` between two `ProbDist`s. -/
noncomputable def l1Dist {Ω : Type*} [Fintype Ω] (P Q : ProbDist Ω) : ℝ :=
  ∑ ω : Ω, |P.p ω - Q.p ω|

/-- Bridge from `MNSW98RoundEliminationCore.pinsker_ineq` (`2 * TV² ≤ KL_nats`) to the base-2
`L₁` Pinsker inequality: `‖P - Q‖₁ ^ 2 ≤ (2 * ln 2) * (KL(P ‖ Q) / ln 2)`. -/
theorem l1Dist_sq_le_two_ln2_mul_kl2 {Ω : Type} [Fintype Ω] (P Q : ProbDist Ω)
    (hsupp : ∀ ω, 0 < P.p ω → 0 < Q.p ω) :
    l1Dist P Q ^ 2 ≤ (2 * Real.log 2) * (realKL P Q / Real.log 2) := by
  have hp_dist : PNP.MNSW98RoundEliminationCore.IsDist P.p := probDist_toIsDist P
  have hq_dist : PNP.MNSW98RoundEliminationCore.IsDist Q.p := probDist_toIsDist Q
  have hpinsk := PNP.MNSW98RoundEliminationCore.pinsker_ineq hp_dist hq_dist hsupp
  have hl1 : l1Dist P Q = 2 * PNP.MNSW98RoundEliminationCore.tvDist P.p Q.p := by
    unfold l1Dist PNP.MNSW98RoundEliminationCore.tvDist
    ring
  have hkl : PNP.MNSW98RoundEliminationCore.klDiv P.p Q.p = realKL P Q := by
    unfold PNP.MNSW98RoundEliminationCore.klDiv realKL
    refine Finset.sum_congr rfl fun ω _ => ?_
    rcases (P.nonneg ω).eq_or_lt with h0 | hpos
    · simp [← h0]
    · simp [hpos]
  have hln2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  rw [hkl] at hpinsk
  rw [hl1]
  have hmul : (2 * Real.log 2) * (realKL P Q / Real.log 2) = 2 * realKL P Q := by
    field_simp [hln2]
  rw [hmul]
  have hsq : (2 * PNP.MNSW98RoundEliminationCore.tvDist P.p Q.p) ^ 2 =
      4 * PNP.MNSW98RoundEliminationCore.tvDist P.p Q.p ^ 2 := by ring
  rw [hsq]
  linarith

/-- Square-root form of base-2 `L₁` Pinsker via `MNSW98RoundEliminationCore.pinsker_ineq`:
if `realKL P Q / ln 2 ≤ 2 * δ`, then `‖P - Q‖₁ ≤ √(4 * ln 2 * δ)`. -/
theorem l1Dist_le_sqrt_four_ln2_of_kl2_le {Ω : Type} [Fintype Ω] (P Q : ProbDist Ω)
    (hsupp : ∀ ω, 0 < P.p ω → 0 < Q.p ω) {δ : ℝ}
    (hkl : realKL P Q / Real.log 2 ≤ 2 * δ) :
    l1Dist P Q ≤ Real.sqrt (4 * Real.log 2 * δ) := by
  have h1 := l1Dist_sq_le_two_ln2_mul_kl2 P Q hsupp
  have hln2 : 0 ≤ Real.log 2 := (Real.log_pos (by norm_num)).le
  have h2 : l1Dist P Q ^ 2 ≤ 4 * Real.log 2 * δ := by
    have hmul : (2 * Real.log 2) * (realKL P Q / Real.log 2) ≤ (2 * Real.log 2) * (2 * δ) :=
      mul_le_mul_of_nonneg_left hkl (by positivity)
    linarith
  exact Real.le_sqrt_of_sq_le h2

end SetupAndEntropy

/-! ## Section 2: Two-Party Protocols, Information Cost, `Lemma 2.2`, & `Lemma 2.5` -/

section ProtocolsAndLemma25

/-- Two-party fixed-length private-coin protocol over `X × Y` producing `Out`, embedded cleanly
into `Dinur23HellingerAndMissingElementCore.PrivCoinProtocol 2`. -/
structure TwoPartyPrivProto (X Y Out : Type) where
  -- Fixed transcript length in bits.
  C : Nat
  -- Alice's private randomness domain.
  PrivCoinA : Type
  -- Bob's private randomness domain.
  PrivCoinB : Type
  -- Fintype witness for `PrivCoinA`.
  [finA : Fintype PrivCoinA]
  -- Nonemptiness witness for `PrivCoinA`.
  [neA : Nonempty PrivCoinA]
  -- Fintype witness for `PrivCoinB`.
  [finB : Fintype PrivCoinB]
  -- Nonemptiness witness for `PrivCoinB`.
  [neB : Nonempty PrivCoinB]
  -- Alice's private coin distribution.
  coinA : ProbDist PrivCoinA
  -- Bob's private coin distribution.
  coinB : ProbDist PrivCoinB
  -- Transcript bit owner (`false` = Alice, `true` = Bob).
  owner : Fin C → Bool
  -- Alice's bit transition given `(t, x, r_A, prefix)`.
  stepA : (t : Fin C) → X → PrivCoinA → (Fin t → Bool) → Bool
  -- Bob's bit transition given `(t, y, r_B, prefix)`.
  stepB : (t : Fin C) → Y → PrivCoinB → (Fin t → Bool) → Bool
  -- Output bit/value determined by the transcript.
  out : (Fin C → Bool) → Out

attribute [instance] TwoPartyPrivProto.finA TwoPartyPrivProto.neA
  TwoPartyPrivProto.finB TwoPartyPrivProto.neB

/-- Embed `TwoPartyPrivProto X Y Out` into `Dinur23.PrivCoinProtocol 2 (Option X × Option Y)` so
`Dinur23.privCoinProtocol_rect` applies directly. -/
def TwoPartyPrivProto.toDinur {X Y Out : Type} (P : TwoPartyPrivProto X Y Out) :
    PrivCoinProtocol 2 (Option X × Option Y) where
  C := P.C
  PrivCoin i := if i.1 = 0 then P.PrivCoinA else P.PrivCoinB
  privCoinFintype i := by cases i using Fin.cases with | zero => exact P.finA | succ _ => exact P.finB
  privCoinNonempty i := by cases i using Fin.cases with | zero => exact P.neA | succ _ => exact P.neB
  coinDist i := by
    cases i using Fin.cases with
    | zero => exact P.coinA
    | succ _ => exact P.coinB
  owner t := if P.owner t then 1 else 0
  step t xy r pre :=
    if hown : P.owner t then
      let rB : P.PrivCoinB := cast (by simp [hown]) r
      match xy.2 with
      | some y => P.stepB t y rB pre
      | none => false
    else
      let rA : P.PrivCoinA := cast (by simp [hown]) r
      match xy.1 with
      | some x => P.stepA t x rA pre
      | none => false

/-- Two-player input tuple `(some x, none), (none, some y)` for `toDinur`. -/
def pairInputs {X Y : Type} (x : X) (y : Y) : Fin 2 → Option X × Option Y :=
  fun i => if i.1 = 0 then (some x, none) else (none, some y)

/-- Transcript distribution of `P` on `(x, y)` induced by `toDinur`. -/
noncomputable def TwoPartyPrivProto.transcriptDist {X Y Out : Type}
    (P : TwoPartyPrivProto X Y Out) (x : X) (y : Y) : ProbDist (Fin P.C → Bool) :=
  P.toDinur.transcriptDist (pairInputs x y)

/-- Output distribution of `P` on `(x, y)`. -/
noncomputable def TwoPartyPrivProto.outDist {X Y Out : Type} [Fintype Out] [DecidableEq Out]
    (P : TwoPartyPrivProto X Y Out) (x : X) (y : Y) : ProbDist Out :=
  mapProbDist P.out (P.transcriptDist x y)

/-- Number of transcript bits owned by Alice (`false`) in `P`. -/
def TwoPartyPrivProto.aliceBits {X Y Out : Type} (P : TwoPartyPrivProto X Y Out) : Nat :=
  (Finset.univ.filter fun t : Fin P.C => P.owner t = false).card

/-- Number of transcript bits owned by Bob (`true`) in `P`. -/
def TwoPartyPrivProto.bobBits {X Y Out : Type} (P : TwoPartyPrivProto X Y Out) : Nat :=
  (Finset.univ.filter fun t : Fin P.C => P.owner t = true).card

/-- Total transcript length equals `aliceBits + bobBits`. -/
theorem TwoPartyPrivProto.aliceBits_add_bobBits {X Y Out : Type} (P : TwoPartyPrivProto X Y Out) :
    P.aliceBits + P.bobBits = P.C := by
  unfold TwoPartyPrivProto.aliceBits TwoPartyPrivProto.bobBits
  have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin P.C)))
    (p := fun t : Fin P.C => P.owner t = false)
  have hconv : (Finset.univ.filter fun t : Fin P.C => ¬ P.owner t = false) =
      Finset.univ.filter fun t : Fin P.C => P.owner t = true := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    cases P.owner t <;> decide
  rw [hconv] at h
  simpa using h

/-- Two-party public-coin + private-coin protocol of fixed transcript length `C`. -/
structure TwoPartyPubProto (X Y Out : Type) where
  -- Fixed transcript length in bits.
  C : Nat
  -- Shared public randomness space.
  PubCoin : Type
  -- Fintype witness for `PubCoin`.
  [pubFintype : Fintype PubCoin]
  -- Nonemptiness witness for `PubCoin`.
  [pubNe : Nonempty PubCoin]
  -- Public coin distribution.
  pubDist : ProbDist PubCoin
  -- Private-coin protocol selected by public random string `r`.
  priv : PubCoin → TwoPartyPrivProto X Y Out
  -- Uniform transcript length across all public coins.
  C_eq : ∀ r : PubCoin, (priv r).C = C

attribute [instance] TwoPartyPubProto.pubFintype TwoPartyPubProto.pubNe

/-- Induced transcript distribution under `P` and `AI_n` input law `ξ`. -/
noncomputable def inducedTranscriptDist {n : Nat}
    (P : TwoPartyPrivProto (Fin n → Bool) (BobView n) Bool)
    (ξ : ProbDist ((Fin n → Bool) × Fin n × Bool)) : ProbDist (Fin P.C → Bool) :=
  bindProbDist ξ (fun z => P.transcriptDist z.1 (bobView z.1 z.2.1 z.2.2))

/-- Full joint distribution of `((X, K, C), T)` under `P` and `ξ`. -/
noncomputable def aiJointFull {n : Nat}
    (P : TwoPartyPrivProto (Fin n → Bool) (BobView n) Bool)
    (ξ : ProbDist ((Fin n → Bool) × Fin n × Bool)) :
    ProbDist (((Fin n → Bool) × Fin n × Bool) × (Fin P.C → Bool)) :=
  jointProbDist ξ (fun z => P.transcriptDist z.1 (bobView z.1 z.2.1 z.2.2))

/-- Joint distribution for `I(X; T | K, C)` = `icost^A_ξ(P)`. -/
noncomputable def aiJointXTKC {n : Nat}
    (P : TwoPartyPrivProto (Fin n → Bool) (BobView n) Bool)
    (ξ : ProbDist ((Fin n → Bool) × Fin n × Bool)) :
    ProbDist (((Fin n → Bool) × (Fin P.C → Bool)) × (Fin n × Bool)) where
  p xtkc := (aiJointFull P ξ).p ((xtkc.1.1, xtkc.2), xtkc.1.2)
  nonneg _ := (aiJointFull P ξ).nonneg _
  sum_one := by
    let e : (((Fin n → Bool) × (Fin P.C → Bool)) × (Fin n × Bool)) ≃
        (((Fin n → Bool) × Fin n × Bool) × (Fin P.C → Bool)) :=
      { toFun := fun p => ((p.1.1, p.2), p.1.2)
        invFun := fun q => ((q.1.1, q.2), q.1.2)
        left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
        right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl }
    rw [Fintype.sum_equiv e (fun p => (aiJointFull P ξ).p ((p.1.1, p.2), p.1.2))
      (aiJointFull P ξ).p (fun _ => rfl)]
    exact (aiJointFull P ξ).sum_one

/-- Joint distribution for `I((K, C); T | X)` = `icost^B_ξ(P)`. -/
noncomputable def aiJointKCTX {n : Nat}
    (P : TwoPartyPrivProto (Fin n → Bool) (BobView n) Bool)
    (ξ : ProbDist ((Fin n → Bool) × Fin n × Bool)) :
    ProbDist (((Fin n × Bool) × (Fin P.C → Bool)) × (Fin n → Bool)) where
  p kctx := (aiJointFull P ξ).p ((kctx.2, kctx.1.1), kctx.1.2)
  nonneg _ := (aiJointFull P ξ).nonneg _
  sum_one := by
    let e : (((Fin n × Bool) × (Fin P.C → Bool)) × (Fin n → Bool)) ≃
        (((Fin n → Bool) × Fin n × Bool) × (Fin P.C → Bool)) :=
      { toFun := fun p => ((p.2, p.1.1), p.1.2)
        invFun := fun q => ((q.1.2, q.2), q.1.1)
        left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
        right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl }
    rw [Fintype.sum_equiv e (fun p => (aiJointFull P ξ).p ((p.2, p.1.1), p.1.2))
      (aiJointFull P ξ).p (fun _ => rfl)]
    exact (aiJointFull P ξ).sum_one

/-- Alice's information cost `icost^A_ξ(P) = I(T : X | K, C)` for a private-coin protocol. -/
noncomputable def icostAPriv {n : Nat} [NeZero n]
    (P : TwoPartyPrivProto (Fin n → Bool) (BobView n) Bool)
    (ξ : ProbDist ((Fin n → Bool) × Fin n × Bool)) : ℝ :=
  condMutualInfo2 (aiJointXTKC P ξ)

/-- Bob's information cost `icost^B_ξ(P) = I(T : K, C | X)` for a private-coin protocol. -/
noncomputable def icostBPriv {n : Nat} [NeZero n]
    (P : TwoPartyPrivProto (Fin n → Bool) (BobView n) Bool)
    (ξ : ProbDist ((Fin n → Bool) × Fin n × Bool)) : ℝ :=
  condMutualInfo2 (aiJointKCTX P ξ)

/-- Alice's information cost `icost^A_ξ(P) = I(T : X | K, C, R)` for a public-coin protocol
(CCK10 Eq. (1)). -/
noncomputable def icostAPub {n : Nat} [NeZero n]
    (P : TwoPartyPubProto (Fin n → Bool) (BobView n) Bool)
    (ξ : ProbDist ((Fin n → Bool) × Fin n × Bool)) : ℝ :=
  ∑ r : P.PubCoin, P.pubDist.p r * icostAPriv (P.priv r) ξ

/-- Bob's information cost `icost^B_ξ(P) = I(T : K, C | X, R)` for a public-coin protocol
(CCK10 Eq. (1)). -/
noncomputable def icostBPub {n : Nat} [NeZero n]
    (P : TwoPartyPubProto (Fin n → Bool) (BobView n) Bool)
    (ξ : ProbDist ((Fin n → Bool) × Fin n × Bool)) : ℝ :=
  ∑ r : P.PubCoin, P.pubDist.p r * icostBPriv (P.priv r) ξ

/-- Distributional error probability of a private-coin protocol `P` for `AI_n` under `ξ`. -/
noncomputable def aiPrivDistErr {n : Nat}
    (P : TwoPartyPrivProto (Fin n → Bool) (BobView n) Bool)
    (ξ : ProbDist ((Fin n → Bool) × Fin n × Bool)) : ℝ :=
  expect ξ fun z =>
    probEvent (P.transcriptDist z.1 (bobView z.1 z.2.1 z.2.2))
      fun t => P.out t ≠ aiFn z.1 z.2.1 z.2.2

/-- Distributional error probability of a public-coin protocol `P` for `AI_n` under `ξ`. -/
noncomputable def aiPubDistErr {n : Nat}
    (P : TwoPartyPubProto (Fin n → Bool) (BobView n) Bool)
    (ξ : ProbDist ((Fin n → Bool) × Fin n × Bool)) : ℝ :=
  ∑ r : P.PubCoin, P.pubDist.p r * aiPrivDistErr (P.priv r) ξ

/-- Worst-case error bound `≤ ε` implies distributional error `≤ ε` under every distribution `ξ`. -/
theorem aiPubDistErr_le_of_worstCase {n : Nat}
    (P : TwoPartyPubProto (Fin n → Bool) (BobView n) Bool) {ε : ℝ}
    (hwc : ∀ x k c,
      ∑ r : P.PubCoin, P.pubDist.p r *
        probEvent ((P.priv r).transcriptDist x (bobView x k c))
          (fun t => (P.priv r).out t ≠ aiFn x k c) ≤ ε)
    (ξ : ProbDist ((Fin n → Bool) × Fin n × Bool)) :
    aiPubDistErr P ξ ≤ ε := by
  unfold aiPubDistErr aiPrivDistErr expect
  dsimp only
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  have hterm : ∀ z : (Fin n → Bool) × Fin n × Bool,
      ∑ r : P.PubCoin, P.pubDist.p r *
        (ξ.p z * probEvent ((P.priv r).transcriptDist z.1 (bobView z.1 z.2.1 z.2.2))
          (fun t => (P.priv r).out t ≠ aiFn z.1 z.2.1 z.2.2)) ≤
      ξ.p z * ε := fun z => by
    have hmul : ∀ r : P.PubCoin,
        P.pubDist.p r * (ξ.p z * probEvent ((P.priv r).transcriptDist z.1 (bobView z.1 z.2.1 z.2.2))
          (fun t => (P.priv r).out t ≠ aiFn z.1 z.2.1 z.2.2)) =
        ξ.p z * (P.pubDist.p r * probEvent ((P.priv r).transcriptDist z.1 (bobView z.1 z.2.1 z.2.2))
          (fun t => (P.priv r).out t ≠ aiFn z.1 z.2.1 z.2.2)) := fun r => by ring
    simp_rw [hmul, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hwc z.1 z.2.1 z.2.2) (ξ.nonneg z)
  calc ∑ z, ∑ r : P.PubCoin, P.pubDist.p r * (ξ.p z *
          probEvent ((P.priv r).transcriptDist z.1 (bobView z.1 z.2.1 z.2.2))
            (fun t => (P.priv r).out t ≠ aiFn z.1 z.2.1 z.2.2))
      ≤ ∑ z, ξ.p z * ε := Finset.sum_le_sum fun z _ => hterm z
    _ = (∑ z, ξ.p z) * ε := (Finset.sum_mul _ _ _).symm
    _ = ε := by rw [ξ.sum_one, one_mul]

/-- **CCK10 Lemma 2.2 (`lem_2_2_multi_expect`):**
Given `L ≥ 1` nonnegative functions `f : Fin L → D → ℝ` on a finite probability space `Z` with
`∀ i, 𝔼_Z[f i] ≤ b i`, there exists a positive-probability sample `z : D` (`0 < Z.p z`) such that
`∀ i, f i z ≤ L * b i`. -/
theorem lem_2_2_multi_expect {D : Type*} [Fintype D] (Z : ProbDist D) {L : Nat} (_hL : 1 ≤ L)
    (f : Fin L → D → ℝ) (hf_nn : ∀ i z, 0 ≤ f i z)
    (b : Fin L → ℝ) (hb_nn : ∀ i, 0 ≤ b i)
    (hexp : ∀ i, expect Z (f i) ≤ b i) :
    ∃ z : D, 0 < Z.p z ∧ ∀ i : Fin L, f i z ≤ (L : ℝ) * b i := by
  let supp : Finset D := Finset.univ.filter fun z => 0 < Z.p z
  have hsupp_ne : supp.Nonempty := by
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    have hsum0 : ∑ z : D, Z.p z = 0 := by
      refine Finset.sum_eq_zero fun z _ => ?_
      have hz : z ∉ supp := by rw [hne]; exact Finset.notMem_empty z
      rw [Finset.mem_filter] at hz
      exact le_antisymm (not_lt.mp fun h => hz ⟨Finset.mem_univ z, h⟩) (Z.nonneg z)
    linarith [Z.sum_one]
  -- If `b i = 0`, `f i z = 0` for every `z ∈ supp`.
  have hzero_b : ∀ i : Fin L, b i = 0 → ∀ z ∈ supp, f i z = 0 := by
    intro i hbi z hz
    have hz_pos : 0 < Z.p z := (Finset.mem_filter.mp hz).2
    have hle0 : expect Z (f i) ≤ 0 := by linarith [hexp i]
    have hterm : Z.p z * f i z ≤ expect Z (f i) :=
      Finset.single_le_sum (fun w _ => mul_nonneg (Z.nonneg w) (hf_nn i w)) (Finset.mem_univ z)
    have hnn : 0 ≤ Z.p z * f i z := mul_nonneg hz_pos.le (hf_nn i z)
    have hprod0 : Z.p z * f i z = 0 := le_antisymm (le_trans hterm hle0) hnn
    exact (mul_eq_zero.mp hprod0).resolve_left hz_pos.ne'
  let g : D → ℝ := fun z => ∑ i : Fin L, if 0 < b i then f i z / b i else 0
  have hexp_g : expect Z g ≤ (L : ℝ) := by
    dsimp only [g]
    rw [expect_sum]
    calc ∑ i : Fin L, expect Z (fun z => if 0 < b i then f i z / b i else 0)
        ≤ ∑ _i : Fin L, (1 : ℝ) := by
          refine Finset.sum_le_sum fun i _ => ?_
          by_cases hbi : 0 < b i
          · simp only [hbi, ↓reduceIte]
            have hdiv : expect Z (fun z => f i z / b i) = expect Z (f i) / b i := by
              unfold expect; rw [Finset.sum_div]
              refine Finset.sum_congr rfl fun z _ => by ring
            rw [hdiv]
            exact (div_le_one hbi).mpr (hexp i)
          · simp only [hbi, ↓reduceIte, expect_const]; norm_num
      _ = (L : ℝ) := by simp
  obtain ⟨z₀, hz₀_mem, hz₀_min⟩ := Finset.exists_min_image supp g hsupp_ne
  have hg_le : g z₀ ≤ (L : ℝ) := by
    by_contra hgt
    push Not at hgt
    have hexp_gt : (L : ℝ) < expect Z g := by
      have hsub : expect Z g = ∑ z ∈ supp, Z.p z * g z := by
        unfold expect
        have hzero_out : ∀ z : D, z ∉ supp → Z.p z * g z = 0 := fun z hz => by
          rw [Finset.mem_filter] at hz
          have hz0 : Z.p z = 0 := le_antisymm (not_lt.mp fun h => hz ⟨Finset.mem_univ z, h⟩) (Z.nonneg z)
          simp [hz0]
        exact (Finset.sum_subset (Finset.subset_univ supp) fun z _ hz => hzero_out z hz).symm
      have hsum1 : ∑ z ∈ supp, Z.p z = 1 := by
        have hzero_out : ∀ z : D, z ∉ supp → Z.p z = 0 := fun z hz => by
          rw [Finset.mem_filter] at hz
          exact le_antisymm (not_lt.mp fun h => hz ⟨Finset.mem_univ z, h⟩) (Z.nonneg z)
        calc ∑ z ∈ supp, Z.p z
            = ∑ z : D, Z.p z := Finset.sum_subset (Finset.subset_univ supp) fun z _ hz => hzero_out z hz
          _ = 1 := Z.sum_one
      calc (L : ℝ) = (∑ z ∈ supp, Z.p z) * (L : ℝ) := by rw [hsum1, one_mul]
        _ = ∑ z ∈ supp, Z.p z * (L : ℝ) := Finset.sum_mul _ _ _
        _ < ∑ z ∈ supp, Z.p z * g z := by
            refine Finset.sum_lt_sum (fun z hz => mul_le_mul_of_nonneg_left
              (le_trans hgt.le (hz₀_min z hz)) (Z.nonneg z))
              ⟨z₀, hz₀_mem, mul_lt_mul_of_pos_left hgt (Finset.mem_filter.mp hz₀_mem).2⟩
        _ = expect Z g := hsub.symm
    linarith
  refine ⟨z₀, (Finset.mem_filter.mp hz₀_mem).2, fun i => ?_⟩
  rcases (hb_nn i).eq_or_lt with hbi0 | hbi_pos
  · rw [hzero_b i hbi0.symm z₀ hz₀_mem, ← hbi0, mul_zero]
  · have hterm_le : f i z₀ / b i ≤ g z₀ := by
      have hnn : ∀ j : Fin L, 0 ≤ if 0 < b j then f j z₀ / b j else 0 := fun j => by
        split_ifs
        · exact div_nonneg (hf_nn j z₀) (hb_nn j)
        · exact le_rfl
      have hmem := Finset.single_le_sum (fun j _ => hnn j) (Finset.mem_univ i)
      simpa [hbi_pos] using hmem
    have hdiv_le : f i z₀ / b i ≤ (L : ℝ) := le_trans hterm_le hg_le
    exact (div_le_iff₀ hbi_pos).mp hdiv_le

/-- Conditional posterior distribution `ρ_t = ξ | (T = t)` on `(Fin n → Bool) × Fin n × Bool`
for a positive-probability transcript `t` (`0 < (inducedTranscriptDist P ξ).p t`,
CCK10 Definition 2.4). -/
noncomputable def condPostTranscript {n : Nat}
    (P : TwoPartyPrivProto (Fin n → Bool) (BobView n) Bool)
    (ξ : ProbDist ((Fin n → Bool) × Fin n × Bool))
    (t : Fin P.C → Bool) (ht : 0 < (inducedTranscriptDist P ξ).p t) :
    ProbDist ((Fin n → Bool) × Fin n × Bool) where
  p z := ξ.p z * (P.transcriptDist z.1 (bobView z.1 z.2.1 z.2.2)).p t /
    (inducedTranscriptDist P ξ).p t
  nonneg z := div_nonneg (mul_nonneg (ξ.nonneg z) (ProbDist.nonneg _ _)) ht.le
  sum_one := by
    rw [← Finset.sum_div]
    have hsum : ∑ z, ξ.p z * (P.transcriptDist z.1 (bobView z.1 z.2.1 z.2.2)).p t =
        (inducedTranscriptDist P ξ).p t := rfl
    rw [hsum]
    exact div_self ht.ne'

/-- **CCK10 Lemma 2.5 (`lem_2_5_shared_prefix_rect`):**
Under the uniform input distribution `μ = aiUniformDist n`, for every private-coin protocol `P`
and every transcript `t` with `0 < (inducedTranscriptDist P (aiUniformDist n)).p t`, the posterior
distribution `ρ_t = μ | (T = t)` factors as `ρ_t(x, k, c) = p_A(x) · p_B(x_{<k}, k, c)` with
nonnegative `p_A, p_B`. Proved via `Dinur23.privCoinProtocol_rect`. -/
theorem lem_2_5_shared_prefix_rect {n : Nat} [NeZero n]
    (P : TwoPartyPrivProto (Fin n → Bool) (BobView n) Bool)
    (t : Fin P.C → Bool) (ht : 0 < (inducedTranscriptDist P (aiUniformDist n)).p t) :
    ∃ (pA : (Fin n → Bool) → ℝ) (pB : BobView n → ℝ),
      (∀ x, 0 ≤ pA x) ∧ (∀ y, 0 ≤ pB y) ∧
      ∀ x k c, (condPostTranscript P (aiUniformDist n) t ht).p (x, k, c) =
        pA x * pB (bobView x k c) := by
  let νt := (inducedTranscriptDist P (aiUniformDist n)).p t
  let pA : (Fin n → Bool) → ℝ := fun x =>
    ((2 : ℝ) ^ n)⁻¹ / νt * P.toDinur.partyProb 0 (some x, none) t
  let pB : BobView n → ℝ := fun y =>
    (2 * (n : ℝ))⁻¹ * P.toDinur.partyProb 1 (none, some y) t
  refine ⟨pA, pB, ?_, ?_, ?_⟩
  · intro x
    exact mul_nonneg (div_nonneg (by positivity) ht.le) (P.toDinur.partyProb_nonneg 0 _ t)
  · intro y
    exact mul_nonneg (by positivity) (P.toDinur.partyProb_nonneg 1 _ t)
  · intro x k c
    have hrect := privCoinProtocol_rect P.toDinur (pairInputs x (bobView x k c)) t
    change (P.transcriptDist x (bobView x k c)).p t =
        ∏ i : Fin 2, P.toDinur.partyProb i (pairInputs x (bobView x k c) i) t at hrect
    rw [Fin.prod_univ_two] at hrect
    have h0 : pairInputs x (bobView x k c) 0 = (some x, none) := rfl
    have h1 : pairInputs x (bobView x k c) 1 = (none, some (bobView x k c)) := rfl
    rw [h0, h1] at hrect
    dsimp only [condPostTranscript, pA, pB, νt]
    rw [aiUniformDist_p x k c, hrect]
    have hn : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
    have h2n : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    field_simp [hn.ne', h2n.ne', ht.ne']

end ProtocolsAndLemma25

/-! ## Section 3: `H_b⁻¹` Convexity, `Claims 2.7–2.8`, Fat Transcript `Lemma 2.6`, & `Theorem 2.3` -/

section InverseBinaryEntropyAndFatTranscript

/-- Equivalence between `Fortnow87.binaryEntropy` and `LRT22.binEntropy`. -/
theorem fortnowBinaryEntropy_eq_binEntropy (p : ℝ) :
    PNP.Fortnow87EntropyCollisionBoundCore.binaryEntropy p =
      PNP.LRT22EntropyAndInfoTheoryCore.binEntropy p := by
  unfold PNP.Fortnow87EntropyCollisionBoundCore.binaryEntropy
    PNP.LRT22EntropyAndInfoTheoryCore.binEntropy
    PNP.LRT22EntropyAndInfoTheoryCore.negMulLog2
    PNP.LRT22EntropyAndInfoTheoryCore.log2
  have h1 : (if 0 < p then -p * Real.logb 2 p else 0) =
      if p ≤ 0 then 0 else -p * (Real.log p / Real.log 2) := by
    by_cases hp : 0 < p
    · have hle : ¬ p ≤ 0 := not_le.mpr hp
      simp only [hp, hle, ↓reduceIte, Real.logb]
    · have hle : p ≤ 0 := not_lt.mp hp
      simp only [hp, hle, ↓reduceIte]
  have h2 : (if 0 < 1 - p then -(1 - p) * Real.logb 2 (1 - p) else 0) =
      if 1 - p ≤ 0 then 0 else -(1 - p) * (Real.log (1 - p) / Real.log 2) := by
    by_cases hp : 0 < 1 - p
    · have hle : ¬ 1 - p ≤ 0 := not_le.mpr hp
      simp only [hp, hle, ↓reduceIte, Real.logb]
    · have hle : 1 - p ≤ 0 := not_lt.mp hp
      simp only [hp, hle, ↓reduceIte]
  rw [h1, h2]

/-- `binEntropy` is concave on `[0, 1]`, deduced directly from `FJM14.sum_zeroSafeBinEnt_le`
(calculus-free via `LRT22.condEntropy_le_entropy`). -/
theorem binEntropy_concaveOn :
    ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) PNP.LRT22EntropyAndInfoTheoryCore.binEntropy := by
  refine ⟨convex_Icc (0 : ℝ) 1, ?_⟩
  intro x hx y hy a b ha hb hab
  let q : Fin 2 → ℝ := ![a, b]
  let e : Fin 2 → ℝ := ![a * x, b * y]
  have he0 : ∀ t : Fin 2, 0 ≤ e t := fun t => by
    fin_cases t
    · exact mul_nonneg ha hx.1
    · exact mul_nonneg hb hy.1
  have heq : ∀ t : Fin 2, e t ≤ q t := fun t => by
    fin_cases t
    · dsimp only [e, q, Matrix.cons_val_zero]
      exact mul_le_of_le_one_right ha hx.2
    · dsimp only [e, q, Matrix.cons_val_one]
      exact mul_le_of_le_one_right hb hy.2
  have hsum := PNP.FJM14TwoStreamInfoLowerBoundsCore.sum_zeroSafeBinEnt_le q e he0 heq
  have hqsum : ∑ t : Fin 2, q t = 1 := by
    rw [Fin.sum_univ_two]
    exact hab
  have hesum : ∑ t : Fin 2, e t = a * x + b * y := by
    rw [Fin.sum_univ_two]
    rfl
  have hz_eq : ∀ (w z : ℝ), 0 ≤ w →
      PNP.FJM14TwoStreamInfoLowerBoundsCore.zeroSafeBinEnt w (w * z) =
        w * PNP.LRT22EntropyAndInfoTheoryCore.binEntropy z := fun w z hw => by
    unfold PNP.FJM14TwoStreamInfoLowerBoundsCore.zeroSafeBinEnt
    rcases hw.eq_or_lt with rfl | hwpos
    · simp
    · have hle : ¬ w ≤ 0 := not_le.mpr hwpos
      simp only [hle, ↓reduceIte]
      rw [mul_div_cancel_left₀ _ hwpos.ne']
  rw [Fin.sum_univ_two] at hsum
  dsimp only [q, e, Matrix.cons_val_zero, Matrix.cons_val_one] at hsum
  rw [hz_eq a x ha, hz_eq b y hb, hqsum, hesum] at hsum
  have hrhs : PNP.FJM14TwoStreamInfoLowerBoundsCore.zeroSafeBinEnt 1 (a * x + b * y) =
      PNP.LRT22EntropyAndInfoTheoryCore.binEntropy (a * x + b * y) := by
    unfold PNP.FJM14TwoStreamInfoLowerBoundsCore.zeroSafeBinEnt
    simp only [show ¬ (1 : ℝ) ≤ 0 by norm_num, ↓reduceIte, div_one, one_mul]
  rw [hrhs] at hsum
  simpa [smul_eq_mul] using hsum

/-- `binEntropy` is continuous on `[0, 1]`. -/
theorem binEntropy_continuousOn :
    ContinuousOn PNP.LRT22EntropyAndInfoTheoryCore.binEntropy (Set.Icc (0 : ℝ) 1) := by
  have hfun : ∀ p ∈ Set.Icc (0 : ℝ) 1,
      PNP.LRT22EntropyAndInfoTheoryCore.binEntropy p =
        (Real.negMulLog p + Real.negMulLog (1 - p)) / Real.log 2 := fun p hp => by
    unfold PNP.LRT22EntropyAndInfoTheoryCore.binEntropy
      PNP.LRT22EntropyAndInfoTheoryCore.negMulLog2
      PNP.LRT22EntropyAndInfoTheoryCore.log2
      Real.negMulLog
    have h1 : (if p ≤ 0 then 0 else -p * (Real.log p / Real.log 2)) =
        -(p * Real.log p) / Real.log 2 := by
      by_cases hp0 : p ≤ 0
      · have hpz : p = 0 := le_antisymm hp0 hp.1
        simp [hpz]
      · simp only [hp0, ↓reduceIte]; ring
    have h2 : (if 1 - p ≤ 0 then 0 else -(1 - p) * (Real.log (1 - p) / Real.log 2)) =
        -((1 - p) * Real.log (1 - p)) / Real.log 2 := by
      by_cases hp1 : 1 - p ≤ 0
      · have hpz : 1 - p = 0 := le_antisymm hp1 (sub_nonneg.mpr hp.2)
        simp [hpz]
      · simp only [hp1, ↓reduceIte]; ring
    rw [h1, h2]
    ring
  have hc : Continuous (fun p : ℝ => (Real.negMulLog p + Real.negMulLog (1 - p)) / Real.log 2) :=
    ((Real.continuous_negMulLog.add (Real.continuous_negMulLog.comp (continuous_const.sub continuous_id))).div_const _)
  exact hc.continuousOn.congr hfun

/-- `binEntropy` is strictly increasing on `[0, 1/2]`. -/
theorem binEntropy_strictMonoOn :
    StrictMonoOn PNP.LRT22EntropyAndInfoTheoryCore.binEntropy (Set.Icc (0 : ℝ) (1 / 2)) := by
  have hstrict_pos : ∀ x y : ℝ, 0 < x → x < y → y ≤ 1 / 2 →
      PNP.LRT22EntropyAndInfoTheoryCore.binEntropy x <
        PNP.LRT22EntropyAndInfoTheoryCore.binEntropy y := by
    intro x y hx hxy hy
    have hderiv : ∀ t ∈ Set.Ioo (0 : ℝ) (1 / 2),
        HasDerivAt PNP.LRT22EntropyAndInfoTheoryCore.binEntropy
          ((Real.log (1 - t) - Real.log t) / Real.log 2) t := fun t ht => by
      have ht_pos : 0 < t := ht.1
      have h1m_pos : 0 < 1 - t := by linarith [ht.2]
      have hloc : PNP.LRT22EntropyAndInfoTheoryCore.binEntropy =ᶠ[nhds t] fun u =>
          (-u * Real.log u - (1 - u) * Real.log (1 - u)) / Real.log 2 := by
        filter_upwards [Ioo_mem_nhds ht_pos (by linarith [ht.2] : t < 1)] with u hu
        unfold PNP.LRT22EntropyAndInfoTheoryCore.binEntropy
          PNP.LRT22EntropyAndInfoTheoryCore.negMulLog2
          PNP.LRT22EntropyAndInfoTheoryCore.log2
        simp only [not_le.mpr hu.1, not_le.mpr (sub_pos.mpr hu.2), ↓reduceIte]
        ring
      have d1 : HasDerivAt (fun u => -u * Real.log u)
          ((-1) * Real.log t + (-t) * t⁻¹) t :=
        (hasDerivAt_id t).neg.mul (Real.hasDerivAt_log ht_pos.ne')
      have d2 : HasDerivAt (fun u => (1 - u) * Real.log (1 - u))
          ((0 - 1) * Real.log (1 - t) + (1 - t) * ((0 - 1) / (1 - t))) t :=
        ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).mul
          (((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).log h1m_pos.ne')
      have d3 := (d1.sub d2).div_const (Real.log 2)
      have hln2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
      have hsimp : (((-1) * Real.log t + (-t) * t⁻¹) -
          ((0 - 1) * Real.log (1 - t) + (1 - t) * ((0 - 1) / (1 - t)))) / Real.log 2 =
          (Real.log (1 - t) - Real.log t) / Real.log 2 := by
        field_simp [ht_pos.ne', h1m_pos.ne', hln2]
        ring
      rw [hsimp] at d3
      exact d3.congr_of_eventuallyEq hloc
    have hcont : ContinuousOn PNP.LRT22EntropyAndInfoTheoryCore.binEntropy (Set.Ioc 0 (1 / 2)) :=
      binEntropy_continuousOn.mono fun t ht => ⟨ht.1.le, by linarith [ht.2]⟩
    have hs := strictMonoOn_of_deriv_pos (convex_Ioc (0 : ℝ) (1 / 2)) hcont fun t ht => by
      rw [interior_Ioc] at ht
      rw [(hderiv t ht).deriv]
      have hlt : t < 1 - t := by linarith [ht.2]
      have hlog_lt : Real.log t < Real.log (1 - t) := Real.log_lt_log ht.1 hlt
      exact div_pos (sub_pos.mpr hlog_lt) (Real.log_pos (by norm_num))
    exact hs ⟨hx, le_trans hxy.le hy⟩ ⟨lt_trans hx hxy, hy⟩ hxy
  intro x hx y hy hxy
  rcases hx.1.eq_or_lt with rfl | hxpos
  · rw [PNP.LRT22EntropyAndInfoTheoryCore.binEntropy_zero]
    have h1m : 0 < 1 - y := by linarith [hy.2]
    have hlt1 : y < 1 := by linarith [hy.2]
    unfold PNP.LRT22EntropyAndInfoTheoryCore.binEntropy
      PNP.LRT22EntropyAndInfoTheoryCore.negMulLog2
      PNP.LRT22EntropyAndInfoTheoryCore.log2
    simp only [not_le.mpr hxy, not_le.mpr h1m, ↓reduceIte]
    have hl1 : Real.log y < 0 := Real.log_neg hxy hlt1
    have hl2 : Real.log (1 - y) < 0 := Real.log_neg h1m (by linarith)
    have hln2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hterm1 : 0 < -y * (Real.log y / Real.log 2) := by
      rw [neg_mul]
      exact neg_pos.mpr (mul_neg_of_pos_of_neg hxy (div_neg_of_neg_of_pos hl1 hln2))
    have hterm2 : 0 < -(1 - y) * (Real.log (1 - y) / Real.log 2) := by
      rw [neg_mul]
      exact neg_pos.mpr (mul_neg_of_pos_of_neg h1m (div_neg_of_neg_of_pos hl2 hln2))
    linarith
  · exact hstrict_pos x y hxpos hxy hy.2

/-- Inverse `H_b⁻¹ : [0, 1] → [0, 1/2]` of the binary entropy function on `[0, 1/2]`. -/
noncomputable def binEntropyInv (y : ℝ) : ℝ :=
  if y ≤ 0 then 0
  else if 1 ≤ y then 1 / 2
  else sInf {x : ℝ | x ∈ Set.Icc (0 : ℝ) (1 / 2) ∧
    y ≤ PNP.LRT22EntropyAndInfoTheoryCore.binEntropy x}

/-- Every `y ∈ [0, 1]` has a unique preimage `x ∈ [0, 1/2]` with `binEntropy x = y`, equal to
`binEntropyInv y`. -/
theorem binEntropyInv_spec {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    binEntropyInv y ∈ Set.Icc (0 : ℝ) (1 / 2) ∧
      PNP.LRT22EntropyAndInfoTheoryCore.binEntropy (binEntropyInv y) = y := by
  rcases hy0.eq_or_lt with rfl | hypos
  · simp [binEntropyInv]
  rcases hy1.eq_or_lt with rfl | hylt
  · simp [binEntropyInv]; norm_num
  have hcont : ContinuousOn PNP.LRT22EntropyAndInfoTheoryCore.binEntropy (Set.Icc (0 : ℝ) (1 / 2)) :=
    binEntropy_continuousOn.mono fun t ht => ⟨ht.1, by linarith [ht.2]⟩
  have hmem : y ∈ Set.Icc (PNP.LRT22EntropyAndInfoTheoryCore.binEntropy 0)
      (PNP.LRT22EntropyAndInfoTheoryCore.binEntropy (1 / 2)) := by
    rw [PNP.LRT22EntropyAndInfoTheoryCore.binEntropy_zero,
      PNP.LRT22EntropyAndInfoTheoryCore.binEntropy_half]
    exact ⟨hy0, hy1⟩
  obtain ⟨x₀, hx₀_mem, hx₀_eq⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1 / 2) hcont hmem
  let S : Set ℝ := {x : ℝ | x ∈ Set.Icc (0 : ℝ) (1 / 2) ∧
    y ≤ PNP.LRT22EntropyAndInfoTheoryCore.binEntropy x}
  have hS_eq : sInf S = x₀ := by
    refine le_antisymm ?_ ?_
    · exact csInf_le ⟨0, fun z hz => hz.1.1⟩ ⟨hx₀_mem, hx₀_eq.ge⟩
    · refine le_csInf ⟨x₀, hx₀_mem, hx₀_eq.ge⟩ fun z hz => ?_
      by_contra hlt
      push Not at hlt
      have hcmp := binEntropy_strictMonoOn hz.1 hx₀_mem hlt
      linarith [hz.2, hx₀_eq]
  have hinv_eq : binEntropyInv y = x₀ := by
    unfold binEntropyInv
    simp only [not_le.mpr hypos, not_le.mpr hylt, ↓reduceIte]
    exact hS_eq
  rw [hinv_eq]
  exact ⟨hx₀_mem, hx₀_eq⟩

/-- Left inverse identity: `binEntropyInv (binEntropy x) = x` for every `x ∈ [0, 1/2]`. -/
theorem binEntropyInv_binEntropy {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    binEntropyInv (PNP.LRT22EntropyAndInfoTheoryCore.binEntropy x) = x := by
  have hy0 := PNP.LRT22EntropyAndInfoTheoryCore.binEntropy_nonneg hx0 (by linarith)
  have hy1 := PNP.LRT22EntropyAndInfoTheoryCore.binEntropy_le_one hx0 (by linarith)
  obtain ⟨hmem, heq⟩ := binEntropyInv_spec hy0 hy1
  rcases lt_trichotomy (binEntropyInv (PNP.LRT22EntropyAndInfoTheoryCore.binEntropy x)) x with
      hlt | heq | hgt
  · exact absurd heq (ne_of_lt (binEntropy_strictMonoOn hmem ⟨hx0, hx1⟩ hlt))
  · exact heq
  · exact absurd heq (ne_of_gt (binEntropy_strictMonoOn ⟨hx0, hx1⟩ hmem hgt))

/-- Minimum-to-inverse-entropy identity: `min p (1 - p) = binEntropyInv (binEntropy p)`
for all `p ∈ [0, 1]` (CCK10 Eq. (18)). -/
theorem min_eq_binEntropyInv_binEntropy {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    min p (1 - p) = binEntropyInv (PNP.LRT22EntropyAndInfoTheoryCore.binEntropy p) := by
  by_cases hp : p ≤ 1 / 2
  · rw [min_eq_left (by linarith), binEntropyInv_binEntropy hp0 hp]
  · rw [min_eq_right (by linarith), ← PNP.LRT22EntropyAndInfoTheoryCore.binEntropy_symm p,
      binEntropyInv_binEntropy (by linarith) (by linarith)]

/-- `binEntropyInv` is strictly increasing on `[0, 1]`. -/
theorem binEntropyInv_strictMonoOn : StrictMonoOn binEntropyInv (Set.Icc (0 : ℝ) 1) := by
  intro y₁ hy₁ y₂ hy₂ hlt
  obtain ⟨hm₁, he₁⟩ := binEntropyInv_spec hy₁.1 hy₁.2
  obtain ⟨hm₂, he₂⟩ := binEntropyInv_spec hy₂.1 hy₂.2
  by_contra hge
  push Not at hge
  rcases hge.eq_or_lt with heq | hgt
  · linarith [he₁ ▸ he₂ ▸ congrArg PNP.LRT22EntropyAndInfoTheoryCore.binEntropy heq]
  · have hcmp := binEntropy_strictMonoOn hm₂ hm₁ hgt
    linarith

/-- `binEntropyInv` is convex on `[0, 1]` (`ConvexOn ℝ (Set.Icc 0 1) binEntropyInv`), deduced
directly from `binEntropy_concaveOn` and monotonicity of `binEntropyInv`. -/
theorem binEntropyInv_convexOn : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) binEntropyInv := by
  refine ⟨convex_Icc (0 : ℝ) 1, ?_⟩
  intro y₁ hy₁ y₂ hy₂ a b ha hb hab
  obtain ⟨hm₁, he₁⟩ := binEntropyInv_spec hy₁.1 hy₁.2
  obtain ⟨hm₂, he₂⟩ := binEntropyInv_spec hy₂.1 hy₂.2
  have hcomb_mem : a * binEntropyInv y₁ + b * binEntropyInv y₂ ∈ Set.Icc (0 : ℝ) (1 / 2) := by
    refine ⟨add_nonneg (mul_nonneg ha hm₁.1) (mul_nonneg hb hm₂.1), ?_⟩
    calc a * binEntropyInv y₁ + b * binEntropyInv y₂
        ≤ a * (1 / 2) + b * (1 / 2) :=
          add_le_add (mul_le_mul_of_nonneg_left hm₁.2 ha) (mul_le_mul_of_nonneg_left hm₂.2 hb)
      _ = (a + b) * (1 / 2) := by ring
      _ = 1 / 2 := by rw [hab, one_mul]
  have hconc := binEntropy_concaveOn.2 ⟨hm₁.1, by linarith [hm₁.2]⟩
    ⟨hm₂.1, by linarith [hm₂.2]⟩ ha hb hab
  simp only [smul_eq_mul] at hconc
  rw [he₁, he₂] at hconc
  have hy_mem : a * y₁ + b * y₂ ∈ Set.Icc (0 : ℝ) 1 :=
    (convex_Icc (0 : ℝ) 1) hy₁ hy₂ ha hb hab
  have hH_mem : PNP.LRT22EntropyAndInfoTheoryCore.binEntropy
      (a * binEntropyInv y₁ + b * binEntropyInv y₂) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨PNP.LRT22EntropyAndInfoTheoryCore.binEntropy_nonneg hcomb_mem.1 (by linarith [hcomb_mem.2]),
     PNP.LRT22EntropyAndInfoTheoryCore.binEntropy_le_one hcomb_mem.1 (by linarith [hcomb_mem.2])⟩
  have hmono := binEntropyInv_strictMonoOn.monotoneOn hy_mem hH_mem hconc
  rw [binEntropyInv_binEntropy hcomb_mem.1 hcomb_mem.2] at hmono
  simpa [smul_eq_mul] using hmono

/-- **CCK10 Claim 2.7 (`claim_2_7`):**
For any joint distribution `λ` on `{0, 1}^n × [n]` with marginals `α` and `β`, if
`I(K : X) ≤ 2 · δ₄`, then `‖λ - α ⊗ β‖₁ ≤ √(4 ln 2 · δ₄)`. -/
theorem claim_2_7 {n : Nat} (lam : ProbDist ((Fin n → Bool) × Fin n)) {δ₄ : ℝ}
    (hI : mutualInfo2 lam ≤ 2 * δ₄) :
    l1Dist lam (prodProbDist (fstMarginal lam) (sndMarginal lam)) ≤
      Real.sqrt (4 * Real.log 2 * δ₄) := by
  have hkl : realKL lam (prodProbDist (fstMarginal lam) (sndMarginal lam)) / Real.log 2 ≤ 2 * δ₄ := by
    rw [← mutualInfo2_eq_realKL_div]; exact hI
  refine l1Dist_le_sqrt_four_ln2_of_kl2_le lam (prodProbDist (fstMarginal lam) (sndMarginal lam)) ?_ hkl
  intro ⟨x, k⟩ hpos
  exact mul_pos (lt_of_lt_of_le hpos (le_fstMarginal lam x k))
    (lt_of_lt_of_le hpos (le_sndMarginal lam x k))

/-- **CCK10 Claim 2.8 (`claim_2_8`):**
For any distribution `β` on `[n]` (`n ≥ 1`), if `log₂ n - H₂(β) ≤ 2 · δ₄`, then
`‖β - Unif([n])‖₁ ≤ √(4 ln 2 · δ₄)`. -/
theorem claim_2_8 {n : Nat} [NeZero n] (beta : ProbDist (Fin n)) {δ₄ : ℝ}
    (hH : Real.logb 2 n - entropy2 beta ≤ 2 * δ₄) :
    l1Dist beta (unifProbDist (Fin n)) ≤ Real.sqrt (4 * Real.log 2 * δ₄) := by
  have hn : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have hln2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hkl : realKL beta (unifProbDist (Fin n)) / Real.log 2 = Real.logb 2 n - entropy2 beta := by
    unfold realKL unifProbDist entropy2 Real.logb
    simp only [Fintype.card_fin]
    rw [Finset.sum_div]
    have hterm : ∀ k : Fin n,
        (if 0 < beta.p k then beta.p k * Real.log (beta.p k / (n : ℝ)⁻¹) else 0) / Real.log 2 =
        beta.p k * (Real.log (n : ℝ) / Real.log 2) - -(beta.p k * (Real.log (beta.p k) / Real.log 2)) :=
      fun k => by
        rcases (beta.nonneg k).eq_or_lt with h0 | hk
        · simp [← h0]
        · simp only [hk, ↓reduceIte]
          rw [div_inv_eq_mul, Real.log_mul hk.ne' hn.ne']
          ring
    simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.sum_mul, beta.sum_one, one_mul]
  refine l1Dist_le_sqrt_four_ln2_of_kl2_le beta (unifProbDist (Fin n)) ?_ (hkl ▸ hH)
  intro k _
  unfold unifProbDist
  simp only [Fintype.card_fin]
  exact inv_pos.mpr hn

/-- Alice's private-coin information cost is bounded by total transcript length `P.C`. -/
theorem icostAPriv_le_C {n : Nat} [NeZero n]
    (P : TwoPartyPrivProto (Fin n → Bool) (BobView n) Bool)
    (ξ : ProbDist ((Fin n → Bool) × Fin n × Bool)) :
    icostAPriv P ξ ≤ (P.C : ℝ) := by
  unfold icostAPriv condMutualInfo2
  have hterm : ∀ kc : Fin n × Bool,
      (sndMarginal (aiJointXTKC P ξ)).p kc *
        mutualInfo2 (condFst (aiJointXTKC P ξ) kc) ≤
      (sndMarginal (aiJointXTKC P ξ)).p kc * (P.C : ℝ) := fun kc => by
    refine mul_le_mul_of_nonneg_left ?_ ((sndMarginal (aiJointXTKC P ξ)).nonneg kc)
    exact le_trans (mutualInfo2_le_entropy2_snd _) (entropy2_bits_le _)
  calc ∑ kc : Fin n × Bool, (sndMarginal (aiJointXTKC P ξ)).p kc *
          mutualInfo2 (condFst (aiJointXTKC P ξ) kc)
      ≤ ∑ kc : Fin n × Bool, (sndMarginal (aiJointXTKC P ξ)).p kc * (P.C : ℝ) :=
        Finset.sum_le_sum fun kc _ => hterm kc
    _ = (∑ kc : Fin n × Bool, (sndMarginal (aiJointXTKC P ξ)).p kc) * (P.C : ℝ) :=
        (Finset.sum_mul _ _ _).symm
    _ = (P.C : ℝ) := by rw [(sndMarginal (aiJointXTKC P ξ)).sum_one, one_mul]

/-- Alice's public-coin information cost is bounded by transcript length `P.C`. -/
theorem icostAPub_le_C {n : Nat} [NeZero n]
    (P : TwoPartyPubProto (Fin n → Bool) (BobView n) Bool)
    (ξ : ProbDist ((Fin n → Bool) × Fin n × Bool)) :
    icostAPub P ξ ≤ (P.C : ℝ) := by
  unfold icostAPub
  have hterm : ∀ r : P.PubCoin, P.pubDist.p r * icostAPriv (P.priv r) ξ ≤
      P.pubDist.p r * (P.C : ℝ) := fun r => by
    refine mul_le_mul_of_nonneg_left ?_ (P.pubDist.nonneg r)
    exact (icostAPriv_le_C (P.priv r) ξ).trans (by rw [P.C_eq r])
  calc ∑ r : P.PubCoin, P.pubDist.p r * icostAPriv (P.priv r) ξ
      ≤ ∑ r : P.PubCoin, P.pubDist.p r * (P.C : ℝ) := Finset.sum_le_sum fun r _ => hterm r
    _ = (∑ r : P.PubCoin, P.pubDist.p r) * (P.C : ℝ) := (Finset.sum_mul _ _ _).symm
    _ = (P.C : ℝ) := by rw [P.pubDist.sum_one, one_mul]

/-- Project a distribution on `(Fin n → Bool) × Fin n × Bool` onto `(X, (K, C))`. -/
noncomputable def projXKC {n : Nat} (ρ : ProbDist ((Fin n → Bool) × Fin n × Bool)) :
    ProbDist ((Fin n → Bool) × (Fin n × Bool)) where
  p xkc := ρ.p (xkc.1, xkc.2)
  nonneg _ := ρ.nonneg _
  sum_one := by
    rw [Fintype.sum_prod_type]
    have h := ρ.sum_one
    rwa [Fintype.sum_prod_type] at h

/-- Project a distribution on `(Fin n → Bool) × Fin n × Bool` onto `((K, C), X)`. -/
noncomputable def projKCX {n : Nat} (ρ : ProbDist ((Fin n → Bool) × Fin n × Bool)) :
    ProbDist ((Fin n × Bool) × (Fin n → Bool)) where
  p kcx := ρ.p (kcx.2, kcx.1)
  nonneg _ := ρ.nonneg _
  sum_one := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    have h := ρ.sum_one
    rwa [Fintype.sum_prod_type] at h

/-- Project a distribution on `(Fin n → Bool) × Fin n × Bool` onto `(X, K)`. -/
noncomputable def projXK {n : Nat} (ρ : ProbDist ((Fin n → Bool) × Fin n × Bool)) :
    ProbDist ((Fin n → Bool) × Fin n) where
  p xk := ρ.p (xk.1, xk.2, false) + ρ.p (xk.1, xk.2, true)
  nonneg _ := add_nonneg (ρ.nonneg _) (ρ.nonneg _)
  sum_one := by
    rw [Fintype.sum_prod_type]
    have h := ρ.sum_one
    rw [Fintype.sum_prod_type] at h
    rw [← h]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Fintype.sum_bool, add_comm]

/-- Exact split-and-splice equivalence `(Fin k.1 → Bool) × Bool × (Fin (n - 1 - k.1) → Bool) ≃
(Fin n → Bool)` around coordinate `k : Fin n`. -/
def spliceVecEquiv {n : Nat} (k : Fin n) :
    ((Fin k.1 → Bool) × Bool × (Fin (n - 1 - k.1) → Bool)) ≃ (Fin n → Bool) where
  toFun := fun ⟨u, b, v⟩ i =>
    if h1 : i.1 < k.1 then u ⟨i.1, h1⟩
    else if h2 : i.1 = k.1 then b
    else v ⟨i.1 - (k.1 + 1), by have := k.isLt; have := i.isLt; omega⟩
  invFun := fun x =>
    (fun i : Fin k.1 => x ⟨i.1, lt_trans i.2 k.isLt⟩,
     x k,
     fun j : Fin (n - 1 - k.1) => x ⟨k.1 + 1 + j.1, by have := j.isLt; omega⟩)
  left_inv := fun ⟨u, b, v⟩ => by
    refine Prod.ext (funext fun i => ?_) (Prod.ext ?_ (funext fun j => ?_))
    · simp [i.isLt]
    · simp
    · have hlt : ¬ (k.1 + 1 + j.1 < k.1) := by omega
      have hne : ¬ (k.1 + 1 + j.1 = k.1) := by omega
      simp [hlt, hne]
  right_inv := fun x => by
    funext i
    by_cases h1 : i.1 < k.1
    · simp [h1]
    · by_cases h2 : i.1 = k.1
      · have hik : i = k := Fin.ext h2
        simp [hik]
      · simp only [h1, h2, ↓reduceDIte]
        congr 1
        ext
        dsimp only
        omega

/-- `spliceVecEquiv k (u, b, v)` evaluates to `b` at index `k`. -/
@[simp] theorem spliceVecEquiv_at {n : Nat} (k : Fin n)
    (u : Fin k.1 → Bool) (b : Bool) (v : Fin (n - 1 - k.1) → Bool) :
    spliceVecEquiv k (u, b, v) k = b := by
  simp [spliceVecEquiv]

/-- `bobView` on `spliceVecEquiv k (u, b, v)` equals `⟨k, u, c⟩` (independent of `b` and `v`). -/
theorem bobView_spliceVecEquiv {n : Nat} (k : Fin n)
    (u : Fin k.1 → Bool) (b : Bool) (v : Fin (n - 1 - k.1) → Bool) (c : Bool) :
    bobView (spliceVecEquiv k (u, b, v)) k c = ⟨k, u, c⟩ := by
  dsimp only [bobView]
  simp only [Sigma.mk.inj_iff, heq_eq_eq, Prod.mk.injEq, and_true, true_and]
  funext i
  dsimp only [spliceVecEquiv]
  rw [Equiv.coe_fn_mk]
  have hi : i.1 < k.1 := i.2
  split_ifs with h1
  · rfl
  · exact absurd hi h1

/-- Prefix marginal `prefixMarginal alpha k.1 _` evaluated at `u` equals the sum of
`alpha (spliceVecEquiv k (u, b, v))` over `b, v`. -/
theorem prefixMarginal_p_eq_sum {n : Nat} (alpha : ProbDist (Fin n → Bool)) (k : Fin n)
    (u : Fin k.1 → Bool) :
    (prefixMarginal alpha k.1 k.isLt.le).p u =
      (∑ v : Fin (n - 1 - k.1) → Bool, alpha.p (spliceVecEquiv k (u, false, v))) +
      (∑ v : Fin (n - 1 - k.1) → Bool, alpha.p (spliceVecEquiv k (u, true, v))) := by
  unfold prefixMarginal mapProbDist
  dsimp only
  have hfun : ∀ x : Fin n → Bool,
      (fun i : Fin k.1 => x ⟨i.1, lt_of_lt_of_le i.2 k.isLt.le⟩) =
        ((spliceVecEquiv k).symm x).1 := fun _ => rfl
  simp_rw [hfun]
  rw [← (spliceVecEquiv k).sum_comp
    (fun x : Fin n → Bool => if ((spliceVecEquiv k).symm x).1 = u then alpha.p x else 0)]
  simp only [Equiv.symm_apply_apply]
  rw [Fintype.sum_prod_type]
  have h1 : ∀ u' : Fin k.1 → Bool,
      (∑ bv : Bool × (Fin (n - 1 - k.1) → Bool),
        if u' = u then alpha.p (spliceVecEquiv k (u', bv)) else 0) =
      if u' = u then
        (∑ v : Fin (n - 1 - k.1) → Bool, alpha.p (spliceVecEquiv k (u, false, v))) +
        (∑ v : Fin (n - 1 - k.1) → Bool, alpha.p (spliceVecEquiv k (u, true, v)))
      else 0 := fun u' => by
    by_cases hu : u' = u
    · subst hu
      simp only [↓reduceIte]
      rw [Fintype.sum_prod_type, Fintype.sum_bool, add_comm]
    · simp [hu]
  simp_rw [h1]
  simp

/-- Under `μ₀ = aiEasyDist n`, `H₂(X | K, C) = n - 1` (for `1 ≤ n`). -/
theorem condEntropy2_projXKC_aiEasyDist {n : Nat} [NeZero n] :
    condEntropy2 (projXKC (aiEasyDist n)) = ((n : ℝ) - 1) := by
  have hn_pos : 1 ≤ n := NeZero.pos n
  have hn : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  have h2n : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  rw [condEntropy2_eq_expect]
  have hsnd : ∀ kc : Fin n × Bool, (sndMarginal (projXKC (aiEasyDist n))).p kc =
      (2 * (n : ℝ))⁻¹ := fun ⟨k, c⟩ => by
    unfold sndMarginal projXKC aiEasyDist; dsimp only
    rw [Fintype.sum_equiv (spliceVecEquiv k).symm
      (fun x => if x k = c then ((n : ℝ) * (2 : ℝ) ^ n)⁻¹ else 0)
      (fun p => if p.2.1 = c then ((n : ℝ) * (2 : ℝ) ^ n)⁻¹ else 0)
      (fun x => by
        have hx : ((spliceVecEquiv k).symm x).2.1 = x k := rfl
        rw [hx])]
    rw [Fintype.sum_prod_type]
    have hu : (∑ bv : Bool × (Fin (n - 1 - k.1) → Bool),
          if bv.1 = c then ((n : ℝ) * (2 : ℝ) ^ n)⁻¹ else 0) =
        (2 : ℝ) ^ (n - 1 - k.1) * ((n : ℝ) * (2 : ℝ) ^ n)⁻¹ := by
      rw [Fintype.sum_prod_type, Fintype.sum_bool]
      have hconst : ∀ b : Bool,
          (∑ _v : Fin (n - 1 - k.1) → Bool,
            if b = c then ((n : ℝ) * (2 : ℝ) ^ n)⁻¹ else 0) =
          if b = c then (2 : ℝ) ^ (n - 1 - k.1) * ((n : ℝ) * (2 : ℝ) ^ n)⁻¹ else 0 := fun b => by
        by_cases hb : b = c
        · simp [hb, Finset.sum_const, Finset.card_univ, Fintype.card_fin, Fintype.card_bool]
        · simp [hb]
      rw [hconst true, hconst false]
      cases c <;> simp
    rw [Finset.sum_congr rfl fun _ _ => hu]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_bool, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    have hpow : (2 : ℝ) ^ k.1 * ((2 : ℝ) ^ (n - 1 - k.1) * ((n : ℝ) * (2 : ℝ) ^ n)⁻¹) =
        (2 : ℝ) ^ (n - 1) * ((n : ℝ) * (2 : ℝ) ^ n)⁻¹ := by
      rw [← mul_assoc, ← pow_add, show k.1 + (n - 1 - k.1) = n - 1 by have := k.isLt; omega]
    rw [hpow, show (2 : ℝ) ^ n = 2 * (2 : ℝ) ^ (n - 1) by
      rw [← pow_succ', show n - 1 + 1 = n by omega]]
    have h2n1 : (2 : ℝ) ^ (n - 1) ≠ 0 := by positivity
    field_simp [hn.ne', h2n1]
  have hent : ∀ kc : Fin n × Bool,
      entropy2 (condFst (projXKC (aiEasyDist n)) kc) = ((n : ℝ) - 1) := fun ⟨k, c⟩ => by
    have hpos : 0 < (sndMarginal (projXKC (aiEasyDist n))).p (k, c) := by
      rw [hsnd (k, c)]; positivity
    unfold entropy2
    simp_rw [condFst_p_of_pos (projXKC (aiEasyDist n)) hpos, hsnd (k, c)]
    dsimp only [projXKC, aiEasyDist]
    rw [Fintype.sum_equiv (spliceVecEquiv k).symm
      (fun x => -(((if x k = c then ((n : ℝ) * (2 : ℝ) ^ n)⁻¹ else 0) / (2 * (n : ℝ))⁻¹) *
        Real.logb 2 ((if x k = c then ((n : ℝ) * (2 : ℝ) ^ n)⁻¹ else 0) / (2 * (n : ℝ))⁻¹)))
      (fun p => -(((if p.2.1 = c then ((n : ℝ) * (2 : ℝ) ^ n)⁻¹ else 0) / (2 * (n : ℝ))⁻¹) *
        Real.logb 2 ((if p.2.1 = c then ((n : ℝ) * (2 : ℝ) ^ n)⁻¹ else 0) / (2 * (n : ℝ))⁻¹)))
      (fun x => rfl)]
    rw [Fintype.sum_prod_type]
    have hratio : ((n : ℝ) * (2 : ℝ) ^ n)⁻¹ / (2 * (n : ℝ))⁻¹ = ((2 : ℝ) ^ (n - 1))⁻¹ := by
      rw [show (2 : ℝ) ^ n = 2 * (2 : ℝ) ^ (n - 1) by
        rw [← pow_succ', show n - 1 + 1 = n by omega]]
      have h2n1 : (2 : ℝ) ^ (n - 1) ≠ 0 := by positivity
      field_simp [hn.ne', h2n1]
    have hlog : Real.logb 2 (((2 : ℝ) ^ (n - 1))⁻¹) = -((n : ℝ) - 1) := by
      rw [Real.logb_inv, Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one,
        Nat.cast_sub hn_pos, Nat.cast_one]
    have hinner : (∑ bv : Bool × (Fin (n - 1 - k.1) → Bool),
          -(((if bv.1 = c then ((n : ℝ) * (2 : ℝ) ^ n)⁻¹ else 0) / (2 * (n : ℝ))⁻¹) *
            Real.logb 2 ((if bv.1 = c then ((n : ℝ) * (2 : ℝ) ^ n)⁻¹ else 0) /
              (2 * (n : ℝ))⁻¹))) =
        (2 : ℝ) ^ (n - 1 - k.1) * (((2 : ℝ) ^ (n - 1))⁻¹ * ((n : ℝ) - 1)) := by
      rw [Fintype.sum_prod_type, Fintype.sum_bool]
      have hb : ∀ b : Bool,
          (∑ _v : Fin (n - 1 - k.1) → Bool,
            -(((if b = c then ((n : ℝ) * (2 : ℝ) ^ n)⁻¹ else 0) / (2 * (n : ℝ))⁻¹) *
              Real.logb 2 ((if b = c then ((n : ℝ) * (2 : ℝ) ^ n)⁻¹ else 0) /
                (2 * (n : ℝ))⁻¹))) =
          if b = c then (2 : ℝ) ^ (n - 1 - k.1) * (((2 : ℝ) ^ (n - 1))⁻¹ * ((n : ℝ) - 1))
          else 0 := fun b => by
        by_cases hbc : b = c
        · simp only [hbc, ↓reduceIte, hratio, hlog, Finset.sum_const, Finset.card_univ,
            Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul, Nat.cast_pow,
            Nat.cast_ofNat]
          ring
        · simp [hbc]
      rw [hb true, hb false]
      cases c <;> simp
    rw [Finset.sum_congr rfl fun _ _ => hinner]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_bool, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    have hpow : (2 : ℝ) ^ k.1 * ((2 : ℝ) ^ (n - 1 - k.1) * (((2 : ℝ) ^ (n - 1))⁻¹ * ((n : ℝ) - 1))) =
        (2 : ℝ) ^ (n - 1) * (((2 : ℝ) ^ (n - 1))⁻¹ * ((n : ℝ) - 1)) := by
      rw [← mul_assoc, ← pow_add, show k.1 + (n - 1 - k.1) = n - 1 by have := k.isLt; omega]
    rw [hpow, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
  calc ∑ kc : Fin n × Bool, (sndMarginal (projXKC (aiEasyDist n))).p kc *
          entropy2 (condFst (projXKC (aiEasyDist n)) kc)
      = ∑ kc : Fin n × Bool, (sndMarginal (projXKC (aiEasyDist n))).p kc * ((n : ℝ) - 1) :=
        Finset.sum_congr rfl fun kc _ => by rw [hent kc]
    _ = (∑ kc : Fin n × Bool, (sndMarginal (projXKC (aiEasyDist n))).p kc) * ((n : ℝ) - 1) :=
        (Finset.sum_mul _ _ _).symm
    _ = (n : ℝ) - 1 := by rw [(sndMarginal (projXKC (aiEasyDist n))).sum_one, one_mul]

/-- Under `μ₀ = aiEasyDist n`, `H₂(K, C | X) = log₂ n` (for `1 ≤ n`). -/
theorem condEntropy2_projKCX_aiEasyDist {n : Nat} [NeZero n] :
    condEntropy2 (projKCX (aiEasyDist n)) = Real.logb 2 n := by
  have hn_pos : 1 ≤ n := NeZero.pos n
  have hn : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  have h2n : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  rw [condEntropy2_eq_expect]
  have hsnd : ∀ x : Fin n → Bool, (sndMarginal (projKCX (aiEasyDist n))).p x =
      ((2 : ℝ) ^ n)⁻¹ := fun x => by
    unfold sndMarginal projKCX aiEasyDist; dsimp only
    rw [Fintype.sum_prod_type]
    have hk : ∀ k : Fin n,
        (∑ c : Bool, if x k = c then ((n : ℝ) * (2 : ℝ) ^ n)⁻¹ else 0) =
        ((n : ℝ) * (2 : ℝ) ^ n)⁻¹ := fun k => by
      rw [Fintype.sum_bool]
      cases x k <;> simp
    simp_rw [hk, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    field_simp [hn.ne']
  have hent : ∀ x : Fin n → Bool,
      entropy2 (condFst (projKCX (aiEasyDist n)) x) = Real.logb 2 n := fun x => by
    have hpos : 0 < (sndMarginal (projKCX (aiEasyDist n))).p x := by
      rw [hsnd x]; positivity
    unfold entropy2
    simp_rw [condFst_p_of_pos (projKCX (aiEasyDist n)) hpos, hsnd x]
    dsimp only [projKCX, aiEasyDist]
    rw [Fintype.sum_prod_type]
    have hratio : ((n : ℝ) * (2 : ℝ) ^ n)⁻¹ / ((2 : ℝ) ^ n)⁻¹ = (n : ℝ)⁻¹ := by
      field_simp [hn.ne', h2n.ne']
    have hk : ∀ k : Fin n,
        (∑ c : Bool,
          -(((if x k = c then ((n : ℝ) * (2 : ℝ) ^ n)⁻¹ else 0) / ((2 : ℝ) ^ n)⁻¹) *
            Real.logb 2 ((if x k = c then ((n : ℝ) * (2 : ℝ) ^ n)⁻¹ else 0) /
              ((2 : ℝ) ^ n)⁻¹))) =
        (n : ℝ)⁻¹ * Real.logb 2 n := fun k => by
      cases hxk : x k
      · simp only [Fintype.sum_bool, Bool.false_eq_true, ↓reduceIte, zero_div, zero_mul,
          Real.logb_zero, neg_zero, zero_add]
        rw [hratio, Real.logb_inv]
        ring
      · simp only [Fintype.sum_bool, ↓reduceIte, Bool.true_eq_false, zero_div, zero_mul,
          Real.logb_zero, neg_zero, add_zero]
        rw [hratio, Real.logb_inv]
        ring
    simp_rw [hk, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← mul_assoc,
      mul_inv_cancel₀ hn.ne', one_mul]
  calc ∑ x : Fin n → Bool, (sndMarginal (projKCX (aiEasyDist n))).p x *
          entropy2 (condFst (projKCX (aiEasyDist n)) x)
      = ∑ x : Fin n → Bool, (sndMarginal (projKCX (aiEasyDist n))).p x * Real.logb 2 n :=
        Finset.sum_congr rfl fun x _ => by rw [hent x]
    _ = (∑ x : Fin n → Bool, (sndMarginal (projKCX (aiEasyDist n))).p x) * Real.logb 2 n :=
        (Finset.sum_mul _ _ _).symm
    _ = Real.logb 2 n := by rw [(sndMarginal (projKCX (aiEasyDist n))).sum_one, one_mul]

/-- Exact transcript-conditioning formula for `icost^A_{μ₀}(P)`:
`icostAPriv P (aiEasyDist n) = (n - 1) - ∑ t, ν₀(t) * H₂(X | K, C, T = t)`. -/
theorem icostAPriv_aiEasyDist_eq {n : Nat} [NeZero n]
    (P : TwoPartyPrivProto (Fin n → Bool) (BobView n) Bool) :
    let ν₀ := inducedTranscriptDist P (aiEasyDist n)
    icostAPriv P (aiEasyDist n) = ((n : ℝ) - 1) - ∑ t : Fin P.C → Bool,
      if ht : 0 < ν₀.p t then
        ν₀.p t * condEntropy2 (projXKC (condPostTranscript P (aiEasyDist n) t ht))
      else 0 := by
  intro ν₀
  unfold icostAPriv condMutualInfo2
  have hterm : ∀ kc : Fin n × Bool,
      (sndMarginal (aiJointXTKC P (aiEasyDist n))).p kc *
        mutualInfo2 (condFst (aiJointXTKC P (aiEasyDist n)) kc) =
      (sndMarginal (aiJointXTKC P (aiEasyDist n))).p kc *
        entropy2 (fstMarginal (condFst (aiJointXTKC P (aiEasyDist n)) kc)) -
      (sndMarginal (aiJointXTKC P (aiEasyDist n))).p kc *
        condEntropy2 (condFst (aiJointXTKC P (aiEasyDist n)) kc) := fun kc => by
    rw [mutualInfo2_eq_entropy2_sub_condEntropy2, mul_sub]
  simp_rw [hterm, Finset.sum_sub_distrib]
  have hsnd_eq : sndMarginal (aiJointXTKC P (aiEasyDist n)) =
      sndMarginal (projXKC (aiEasyDist n)) := by
    ext kc
    unfold sndMarginal aiJointXTKC aiJointFull jointProbDist projXKC
    dsimp only
    rw [Fintype.sum_prod_type]
    dsimp only
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.mul_sum, (P.transcriptDist x (bobView x kc.1 kc.2)).sum_one, mul_one]
  have h1 : ∑ kc : Fin n × Bool, (sndMarginal (aiJointXTKC P (aiEasyDist n))).p kc *
        entropy2 (fstMarginal (condFst (aiJointXTKC P (aiEasyDist n)) kc)) =
      (n : ℝ) - 1 := by
    rw [← condEntropy2_projXKC_aiEasyDist (n := n), condEntropy2_eq_expect]
    refine Finset.sum_congr rfl fun kc _ => ?_
    rw [hsnd_eq]
    by_cases hkc : 0 < (sndMarginal (projXKC (aiEasyDist n))).p kc
    · have hkc' : 0 < (sndMarginal (aiJointXTKC P (aiEasyDist n))).p kc := hsnd_eq ▸ hkc
      congr 2
      ext x
      rw [condFst_p_of_pos _ hkc x]
      unfold fstMarginal
      simp_rw [condFst_p_of_pos _ hkc']
      rw [← Finset.sum_div, hsnd_eq]
      congr 1
      unfold aiJointXTKC aiJointFull jointProbDist projXKC
      dsimp only
      rw [← Finset.mul_sum, (P.transcriptDist x (bobView x kc.1 kc.2)).sum_one, mul_one]
    · have hkc0 : (sndMarginal (projXKC (aiEasyDist n))).p kc = 0 :=
        le_antisymm (not_lt.mp hkc) ((sndMarginal (projXKC (aiEasyDist n))).nonneg kc)
      simp [hkc0]
  have h2 : ∑ kc : Fin n × Bool, (sndMarginal (aiJointXTKC P (aiEasyDist n))).p kc *
        condEntropy2 (condFst (aiJointXTKC P (aiEasyDist n)) kc) =
      ∑ t : Fin P.C → Bool, if ht : 0 < ν₀.p t then
        ν₀.p t * condEntropy2 (projXKC (condPostTranscript P (aiEasyDist n) t ht))
      else 0 := by
    let Jfull := aiJointFull P (aiEasyDist n)
    have hL : ∑ kc : Fin n × Bool, (sndMarginal (aiJointXTKC P (aiEasyDist n))).p kc *
          condEntropy2 (condFst (aiJointXTKC P (aiEasyDist n)) kc) =
        ∑ x : Fin n → Bool, ∑ kc : Fin n × Bool, ∑ t : Fin P.C → Bool,
          -(Jfull.p ((x, kc), t) *
            Real.logb 2 (Jfull.p ((x, kc), t) / ∑ x' : Fin n → Bool, Jfull.p ((x', kc), t))) := by
      have hkc_term : ∀ kc : Fin n × Bool,
          (sndMarginal (aiJointXTKC P (aiEasyDist n))).p kc *
            condEntropy2 (condFst (aiJointXTKC P (aiEasyDist n)) kc) =
          ∑ x : Fin n → Bool, ∑ t : Fin P.C → Bool,
            -(Jfull.p ((x, kc), t) *
              Real.logb 2 (Jfull.p ((x, kc), t) / ∑ x' : Fin n → Bool, Jfull.p ((x', kc), t))) := by
        intro kc
        unfold condEntropy2
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun t _ => ?_
        by_cases hkc : 0 < (sndMarginal (aiJointXTKC P (aiEasyDist n))).p kc
        · have hfst : (condFst (aiJointXTKC P (aiEasyDist n)) kc).p (x, t) =
              Jfull.p ((x, kc), t) / (sndMarginal (aiJointXTKC P (aiEasyDist n))).p kc :=
            condFst_p_of_pos _ hkc (x, t)
          have hsnd : (sndMarginal (condFst (aiJointXTKC P (aiEasyDist n)) kc)).p t =
              (∑ x' : Fin n → Bool, Jfull.p ((x', kc), t)) /
                (sndMarginal (aiJointXTKC P (aiEasyDist n))).p kc := by
            unfold sndMarginal
            simp_rw [condFst_p_of_pos _ hkc]
            rw [← Finset.sum_div]
            rfl
          rw [hfst, hsnd]
          rcases (Jfull.nonneg ((x, kc), t)).eq_or_lt with h0 | hpos
          · simp [← h0]
          · have hden : (∑ x' : Fin n → Bool, Jfull.p ((x', kc), t)) ≠ 0 := by
              have hle : Jfull.p ((x, kc), t) ≤ ∑ x' : Fin n → Bool, Jfull.p ((x', kc), t) :=
                Finset.single_le_sum (fun x' _ => Jfull.nonneg ((x', kc), t)) (Finset.mem_univ x)
              linarith
            have hdiv : (Jfull.p ((x, kc), t) / (sndMarginal (aiJointXTKC P (aiEasyDist n))).p kc) /
                ((∑ x' : Fin n → Bool, Jfull.p ((x', kc), t)) /
                  (sndMarginal (aiJointXTKC P (aiEasyDist n))).p kc) =
                Jfull.p ((x, kc), t) / ∑ x' : Fin n → Bool, Jfull.p ((x', kc), t) := by
              field_simp [hkc.ne', hden]
            rw [hdiv]
            field_simp [hkc.ne']
        · have hkc0 : (sndMarginal (aiJointXTKC P (aiEasyDist n))).p kc = 0 :=
            le_antisymm (not_lt.mp hkc) ((sndMarginal (aiJointXTKC P (aiEasyDist n))).nonneg kc)
          have hJ0 : Jfull.p ((x, kc), t) = 0 := by
            have hle : Jfull.p ((x, kc), t) ≤ (sndMarginal (aiJointXTKC P (aiEasyDist n))).p kc :=
              le_sndMarginal (aiJointXTKC P (aiEasyDist n)) (x, t) kc
            exact le_antisymm (hkc0 ▸ hle) (Jfull.nonneg ((x, kc), t))
          simp [hkc0, hJ0]
      simp_rw [hkc_term]
      exact Finset.sum_comm
    have hR : (∑ t : Fin P.C → Bool, if ht : 0 < ν₀.p t then
          ν₀.p t * condEntropy2 (projXKC (condPostTranscript P (aiEasyDist n) t ht))
        else 0) =
        ∑ x : Fin n → Bool, ∑ kc : Fin n × Bool, ∑ t : Fin P.C → Bool,
          -(Jfull.p ((x, kc), t) *
            Real.logb 2 (Jfull.p ((x, kc), t) / ∑ x' : Fin n → Bool, Jfull.p ((x', kc), t))) := by
      have ht_term : ∀ t : Fin P.C → Bool,
          (if ht : 0 < ν₀.p t then
            ν₀.p t * condEntropy2 (projXKC (condPostTranscript P (aiEasyDist n) t ht))
          else 0) =
          ∑ x : Fin n → Bool, ∑ kc : Fin n × Bool,
            -(Jfull.p ((x, kc), t) *
              Real.logb 2 (Jfull.p ((x, kc), t) / ∑ x' : Fin n → Bool, Jfull.p ((x', kc), t))) := by
        intro t
        by_cases ht : 0 < ν₀.p t
        · simp only [ht, ↓reduceDIte]
          unfold condEntropy2
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun kc _ => ?_
          have hp : (projXKC (condPostTranscript P (aiEasyDist n) t ht)).p (x, kc) =
              Jfull.p ((x, kc), t) / ν₀.p t := rfl
          have hs : (sndMarginal (projXKC (condPostTranscript P (aiEasyDist n) t ht))).p kc =
              (∑ x' : Fin n → Bool, Jfull.p ((x', kc), t)) / ν₀.p t := by
            unfold sndMarginal projXKC condPostTranscript; dsimp only
            rw [← Finset.sum_div]
            rfl
          rw [hp, hs]
          rcases (Jfull.nonneg ((x, kc), t)).eq_or_lt with h0 | hpos
          · simp [← h0]
          · have hden : (∑ x' : Fin n → Bool, Jfull.p ((x', kc), t)) ≠ 0 := by
              have hle : Jfull.p ((x, kc), t) ≤ ∑ x' : Fin n → Bool, Jfull.p ((x', kc), t) :=
                Finset.single_le_sum (fun x' _ => Jfull.nonneg ((x', kc), t)) (Finset.mem_univ x)
              linarith
            have hdiv : (Jfull.p ((x, kc), t) / ν₀.p t) /
                ((∑ x' : Fin n → Bool, Jfull.p ((x', kc), t)) / ν₀.p t) =
                Jfull.p ((x, kc), t) / ∑ x' : Fin n → Bool, Jfull.p ((x', kc), t) := by
              field_simp [ht.ne', hden]
            rw [hdiv]
            field_simp [ht.ne']
        · simp only [ht, ↓reduceDIte]
          have ht0 : ν₀.p t = 0 := le_antisymm (not_lt.mp ht) (ν₀.nonneg t)
          symm
          refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun kc _ => ?_
          have hJ0 : Jfull.p ((x, kc), t) = 0 := by
            have hle : Jfull.p ((x, kc), t) ≤ ν₀.p t := by
              unfold Jfull aiJointFull jointProbDist ν₀ inducedTranscriptDist bindProbDist
              dsimp only
              have h := Finset.single_le_sum (fun z _ => mul_nonneg ((aiEasyDist n).nonneg z)
                ((P.transcriptDist z.1 (bobView z.1 z.2.1 z.2.2)).nonneg t))
                (Finset.mem_univ (x, kc))
              exact h
            exact le_antisymm (ht0 ▸ hle) (Jfull.nonneg ((x, kc), t))
          simp [hJ0]
      simp_rw [ht_term]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_comm
    rw [hL, hR]
  rw [h1, h2]

/-- Exact transcript-conditioning formula for `icost^B_{μ₀}(P)`:
`icostBPriv P (aiEasyDist n) = log₂ n - ∑ t, ν₀(t) * H₂(K, C | X, T = t)`. -/
theorem icostBPriv_aiEasyDist_eq {n : Nat} [NeZero n]
    (P : TwoPartyPrivProto (Fin n → Bool) (BobView n) Bool) :
    let ν₀ := inducedTranscriptDist P (aiEasyDist n)
    icostBPriv P (aiEasyDist n) = Real.logb 2 n - ∑ t : Fin P.C → Bool,
      if ht : 0 < ν₀.p t then
        ν₀.p t * condEntropy2 (projKCX (condPostTranscript P (aiEasyDist n) t ht))
      else 0 := by
  intro ν₀
  unfold icostBPriv condMutualInfo2
  have hterm : ∀ x : Fin n → Bool,
      (sndMarginal (aiJointKCTX P (aiEasyDist n))).p x *
        mutualInfo2 (condFst (aiJointKCTX P (aiEasyDist n)) x) =
      (sndMarginal (aiJointKCTX P (aiEasyDist n))).p x *
        entropy2 (fstMarginal (condFst (aiJointKCTX P (aiEasyDist n)) x)) -
      (sndMarginal (aiJointKCTX P (aiEasyDist n))).p x *
        condEntropy2 (condFst (aiJointKCTX P (aiEasyDist n)) x) := fun x => by
    rw [mutualInfo2_eq_entropy2_sub_condEntropy2, mul_sub]
  simp_rw [hterm, Finset.sum_sub_distrib]
  have hsnd_eq : sndMarginal (aiJointKCTX P (aiEasyDist n)) =
      sndMarginal (projKCX (aiEasyDist n)) := by
    ext x
    unfold sndMarginal aiJointKCTX aiJointFull jointProbDist projKCX
    dsimp only
    rw [Fintype.sum_prod_type]
    dsimp only
    refine Finset.sum_congr rfl fun kc _ => ?_
    rw [← Finset.mul_sum, (P.transcriptDist x (bobView x kc.1 kc.2)).sum_one, mul_one]
  have h1 : ∑ x : Fin n → Bool, (sndMarginal (aiJointKCTX P (aiEasyDist n))).p x *
        entropy2 (fstMarginal (condFst (aiJointKCTX P (aiEasyDist n)) x)) =
      Real.logb 2 n := by
    rw [← condEntropy2_projKCX_aiEasyDist (n := n), condEntropy2_eq_expect]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [hsnd_eq]
    by_cases hx : 0 < (sndMarginal (projKCX (aiEasyDist n))).p x
    · have hx' : 0 < (sndMarginal (aiJointKCTX P (aiEasyDist n))).p x := hsnd_eq ▸ hx
      congr 2
      ext kc
      rw [condFst_p_of_pos _ hx kc]
      unfold fstMarginal
      simp_rw [condFst_p_of_pos _ hx']
      rw [← Finset.sum_div, hsnd_eq]
      congr 1
      unfold aiJointKCTX aiJointFull jointProbDist projKCX
      dsimp only
      rw [← Finset.mul_sum, (P.transcriptDist x (bobView x kc.1 kc.2)).sum_one, mul_one]
    · have hx0 : (sndMarginal (projKCX (aiEasyDist n))).p x = 0 :=
        le_antisymm (not_lt.mp hx) ((sndMarginal (projKCX (aiEasyDist n))).nonneg x)
      simp [hx0]
  have h2 : ∑ x : Fin n → Bool, (sndMarginal (aiJointKCTX P (aiEasyDist n))).p x *
        condEntropy2 (condFst (aiJointKCTX P (aiEasyDist n)) x) =
      ∑ t : Fin P.C → Bool, if ht : 0 < ν₀.p t then
        ν₀.p t * condEntropy2 (projKCX (condPostTranscript P (aiEasyDist n) t ht))
      else 0 := by
    let Jfull := aiJointFull P (aiEasyDist n)
    have hL : ∑ x : Fin n → Bool, (sndMarginal (aiJointKCTX P (aiEasyDist n))).p x *
          condEntropy2 (condFst (aiJointKCTX P (aiEasyDist n)) x) =
        ∑ x : Fin n → Bool, ∑ kc : Fin n × Bool, ∑ t : Fin P.C → Bool,
          -(Jfull.p ((x, kc), t) *
            Real.logb 2 (Jfull.p ((x, kc), t) / ∑ kc' : Fin n × Bool, Jfull.p ((x, kc'), t))) := by
      refine Finset.sum_congr rfl fun x _ => ?_
      unfold condEntropy2
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun kc _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      by_cases hx : 0 < (sndMarginal (aiJointKCTX P (aiEasyDist n))).p x
      · have hfst : (condFst (aiJointKCTX P (aiEasyDist n)) x).p (kc, t) =
            Jfull.p ((x, kc), t) / (sndMarginal (aiJointKCTX P (aiEasyDist n))).p x :=
          condFst_p_of_pos _ hx (kc, t)
        have hsnd : (sndMarginal (condFst (aiJointKCTX P (aiEasyDist n)) x)).p t =
            (∑ kc' : Fin n × Bool, Jfull.p ((x, kc'), t)) /
              (sndMarginal (aiJointKCTX P (aiEasyDist n))).p x := by
          unfold sndMarginal
          simp_rw [condFst_p_of_pos _ hx]
          rw [← Finset.sum_div]
          rfl
        rw [hfst, hsnd]
        rcases (Jfull.nonneg ((x, kc), t)).eq_or_lt with h0 | hpos
        · simp [← h0]
        · have hden : (∑ kc' : Fin n × Bool, Jfull.p ((x, kc'), t)) ≠ 0 := by
            have hle : Jfull.p ((x, kc), t) ≤ ∑ kc' : Fin n × Bool, Jfull.p ((x, kc'), t) :=
              Finset.single_le_sum (fun kc' _ => Jfull.nonneg ((x, kc'), t)) (Finset.mem_univ kc)
            linarith
          have hdiv : (Jfull.p ((x, kc), t) / (sndMarginal (aiJointKCTX P (aiEasyDist n))).p x) /
              ((∑ kc' : Fin n × Bool, Jfull.p ((x, kc'), t)) /
                (sndMarginal (aiJointKCTX P (aiEasyDist n))).p x) =
              Jfull.p ((x, kc), t) / ∑ kc' : Fin n × Bool, Jfull.p ((x, kc'), t) := by
            field_simp [hx.ne', hden]
          rw [hdiv]
          field_simp [hx.ne']
      · have hx0 : (sndMarginal (aiJointKCTX P (aiEasyDist n))).p x = 0 :=
          le_antisymm (not_lt.mp hx) ((sndMarginal (aiJointKCTX P (aiEasyDist n))).nonneg x)
        have hJ0 : Jfull.p ((x, kc), t) = 0 := by
          have hle : Jfull.p ((x, kc), t) ≤ (sndMarginal (aiJointKCTX P (aiEasyDist n))).p x :=
            le_sndMarginal (aiJointKCTX P (aiEasyDist n)) (kc, t) x
          exact le_antisymm (hx0 ▸ hle) (Jfull.nonneg ((x, kc), t))
        simp [hx0, hJ0]
    have hR : (∑ t : Fin P.C → Bool, if ht : 0 < ν₀.p t then
          ν₀.p t * condEntropy2 (projKCX (condPostTranscript P (aiEasyDist n) t ht))
        else 0) =
        ∑ x : Fin n → Bool, ∑ kc : Fin n × Bool, ∑ t : Fin P.C → Bool,
          -(Jfull.p ((x, kc), t) *
            Real.logb 2 (Jfull.p ((x, kc), t) / ∑ kc' : Fin n × Bool, Jfull.p ((x, kc'), t))) := by
      have ht_term : ∀ t : Fin P.C → Bool,
          (if ht : 0 < ν₀.p t then
            ν₀.p t * condEntropy2 (projKCX (condPostTranscript P (aiEasyDist n) t ht))
          else 0) =
          ∑ kc : Fin n × Bool, ∑ x : Fin n → Bool,
            -(Jfull.p ((x, kc), t) *
              Real.logb 2 (Jfull.p ((x, kc), t) / ∑ kc' : Fin n × Bool, Jfull.p ((x, kc'), t))) := by
        intro t
        by_cases ht : 0 < ν₀.p t
        · simp only [ht, ↓reduceDIte]
          unfold condEntropy2
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun kc _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => ?_
          have hp : (projKCX (condPostTranscript P (aiEasyDist n) t ht)).p (kc, x) =
              Jfull.p ((x, kc), t) / ν₀.p t := rfl
          have hs : (sndMarginal (projKCX (condPostTranscript P (aiEasyDist n) t ht))).p x =
              (∑ kc' : Fin n × Bool, Jfull.p ((x, kc'), t)) / ν₀.p t := by
            unfold sndMarginal projKCX condPostTranscript; dsimp only
            rw [← Finset.sum_div]
            rfl
          rw [hp, hs]
          rcases (Jfull.nonneg ((x, kc), t)).eq_or_lt with h0 | hpos
          · simp [← h0]
          · have hden : (∑ kc' : Fin n × Bool, Jfull.p ((x, kc'), t)) ≠ 0 := by
              have hle : Jfull.p ((x, kc), t) ≤ ∑ kc' : Fin n × Bool, Jfull.p ((x, kc'), t) :=
                Finset.single_le_sum (fun kc' _ => Jfull.nonneg ((x, kc'), t)) (Finset.mem_univ kc)
              linarith
            have hdiv : (Jfull.p ((x, kc), t) / ν₀.p t) /
                ((∑ kc' : Fin n × Bool, Jfull.p ((x, kc'), t)) / ν₀.p t) =
                Jfull.p ((x, kc), t) / ∑ kc' : Fin n × Bool, Jfull.p ((x, kc'), t) := by
              field_simp [ht.ne', hden]
            rw [hdiv]
            field_simp [ht.ne']
        · simp only [ht, ↓reduceDIte]
          have ht0 : ν₀.p t = 0 := le_antisymm (not_lt.mp ht) (ν₀.nonneg t)
          symm
          refine Finset.sum_eq_zero fun kc _ => Finset.sum_eq_zero fun x _ => ?_
          have hJ0 : Jfull.p ((x, kc), t) = 0 := by
            have hle : Jfull.p ((x, kc), t) ≤ ν₀.p t := by
              unfold Jfull aiJointFull jointProbDist ν₀ inducedTranscriptDist bindProbDist
              dsimp only
              exact Finset.single_le_sum (fun z _ => mul_nonneg ((aiEasyDist n).nonneg z)
                ((P.transcriptDist z.1 (bobView z.1 z.2.1 z.2.2)).nonneg t))
                (Finset.mem_univ (x, kc))
            exact le_antisymm (ht0 ▸ hle) (Jfull.nonneg ((x, kc), t))
          simp [hJ0]
      simp_rw [ht_term]
      have hswap : ∀ t : Fin P.C → Bool,
          (∑ kc : Fin n × Bool, ∑ x : Fin n → Bool,
            -(Jfull.p ((x, kc), t) *
              Real.logb 2 (Jfull.p ((x, kc), t) / ∑ kc' : Fin n × Bool, Jfull.p ((x, kc'), t)))) =
          ∑ x : Fin n → Bool, ∑ kc : Fin n × Bool,
            -(Jfull.p ((x, kc), t) *
              Real.logb 2 (Jfull.p ((x, kc), t) / ∑ kc' : Fin n × Bool, Jfull.p ((x, kc'), t))) :=
        fun t => Finset.sum_comm
      simp_rw [hswap]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_comm
    rw [hL, hR]
  rw [h1, h2]

/-- Bayes commutation between `T = t` and `X_K = C`: conditioning `μ` on `T = t` and then on
`X_K = C` equals conditioning `μ₀` on `T = t`. -/
theorem condOnPred_condPostTranscript_eq {n : Nat} [NeZero n]
    (P : TwoPartyPrivProto (Fin n → Bool) (BobView n) Bool) (t : Fin P.C → Bool)
    (ht₀ : 0 < (inducedTranscriptDist P (aiEasyDist n)).p t)
    (ht : 0 < (inducedTranscriptDist P (aiUniformDist n)).p t)
    (hpos : 0 < probEvent (condPostTranscript P (aiUniformDist n) t ht)
      (fun z => z.1 z.2.1 = z.2.2)) :
    condOnPred (condPostTranscript P (aiUniformDist n) t ht)
      (fun z => z.1 z.2.1 = z.2.2) hpos =
      condPostTranscript P (aiEasyDist n) t ht₀ := by
  have hprob : probEvent (condPostTranscript P (aiUniformDist n) t ht)
      (fun z => z.1 z.2.1 = z.2.2) =
      (inducedTranscriptDist P (aiEasyDist n)).p t /
        (2 * (inducedTranscriptDist P (aiUniformDist n)).p t) := by
    unfold probEvent condPostTranscript inducedTranscriptDist bindProbDist
    dsimp only
    have hif : ∀ z : (Fin n → Bool) × Fin n × Bool,
        (if z.1 z.2.1 = z.2.2 then
          (aiUniformDist n).p z * (P.transcriptDist z.1 (bobView z.1 z.2.1 z.2.2)).p t /
            ∑ a, (aiUniformDist n).p a * (P.transcriptDist a.1 (bobView a.1 a.2.1 a.2.2)).p t
        else 0) =
        (if z.1 z.2.1 = z.2.2 then
          (aiUniformDist n).p z * (P.transcriptDist z.1 (bobView z.1 z.2.1 z.2.2)).p t else 0) /
            ∑ a, (aiUniformDist n).p a * (P.transcriptDist a.1 (bobView a.1 a.2.1 a.2.2)).p t :=
      fun z => by split_ifs <;> simp
    simp_rw [hif, ← Finset.sum_div]
    have hnum : (∑ z : (Fin n → Bool) × Fin n × Bool,
        if z.1 z.2.1 = z.2.2 then
          (aiUniformDist n).p z * (P.transcriptDist z.1 (bobView z.1 z.2.1 z.2.2)).p t
        else 0) =
        (∑ z : (Fin n → Bool) × Fin n × Bool,
          (aiEasyDist n).p z * (P.transcriptDist z.1 (bobView z.1 z.2.1 z.2.2)).p t) / 2 := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun ⟨x, k, c⟩ _ => ?_
      have hn : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
      have h2n : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
      by_cases heq : x k = c
      · simp only [heq, ↓reduceIte, aiEasyDist, aiUniformDist_p]
        field_simp [hn.ne', h2n.ne']
      · simp only [heq, ↓reduceIte, aiEasyDist, zero_mul, zero_div]
    rw [hnum]
    ring
  ext ⟨x, k, c⟩
  dsimp only [condOnPred]
  rw [hprob]
  dsimp only [condPostTranscript]
  by_cases heq : x k = c
  · simp only [heq, ↓reduceIte]
    have h2 : (aiEasyDist n).p (x, k, c) = 2 * (aiUniformDist n).p (x, k, c) := by
      have hn : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
      have h2n : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
      simp only [aiEasyDist, heq, ↓reduceIte, aiUniformDist_p]
      field_simp [hn.ne', h2n.ne']
    rw [h2]
    field_simp [ht.ne', ht₀.ne']
  · simp only [heq, ↓reduceIte]
    simp [aiEasyDist, heq]

/-- Project a distribution on `(Fin n → Bool) × Fin n × Bool` onto `(K, X)` by summing out `C`. -/
noncomputable def projKX {n : Nat} (ρ : ProbDist ((Fin n → Bool) × Fin n × Bool)) :
    ProbDist (Fin n × (Fin n → Bool)) where
  p kx := ρ.p (kx.2, kx.1, false) + ρ.p (kx.2, kx.1, true)
  nonneg _ := add_nonneg (ρ.nonneg _) (ρ.nonneg _)
  sum_one := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    have h := ρ.sum_one
    rw [Fintype.sum_prod_type] at h
    rw [← h]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Fintype.sum_bool, add_comm]

/-- When `ρ` is supported on `X_K = C`, `H₂(K, C | X) = H₂(K | X)`. -/
theorem condEntropy2_projKCX_eq_projKX {n : Nat} [NeZero n]
    (ρ : ProbDist ((Fin n → Bool) × Fin n × Bool))
    (heasy : ∀ x k c, x k ≠ c → ρ.p (x, k, c) = 0) :
    condEntropy2 (projKCX ρ) = condEntropy2 (projKX ρ) := by
  rw [condEntropy2_eq_expect, condEntropy2_eq_expect]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hsnd : (sndMarginal (projKCX ρ)).p x = (sndMarginal (projKX ρ)).p x := by
    unfold sndMarginal projKCX projKX; dsimp only
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Fintype.sum_bool, add_comm]
  rw [hsnd]
  by_cases hx : 0 < (sndMarginal (projKX ρ)).p x
  · have hx' : 0 < (sndMarginal (projKCX ρ)).p x := hsnd ▸ hx
    congr 1
    unfold entropy2
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Fintype.sum_bool]
    have hp_t : (condFst (projKCX ρ) x).p (k, true) =
        if x k = true then (condFst (projKX ρ) x).p k else 0 := by
      rw [condFst_p_of_pos _ hx' (k, true), condFst_p_of_pos _ hx k, hsnd]
      dsimp only [projKCX, projKX]
      cases hxk : x k
      · have h0 : ρ.p (x, k, true) = 0 := heasy x k true (by simp [hxk])
        simp [h0]
      · have h0 : ρ.p (x, k, false) = 0 := heasy x k false (by simp [hxk])
        simp [h0]
    have hp_f : (condFst (projKCX ρ) x).p (k, false) =
        if x k = false then (condFst (projKX ρ) x).p k else 0 := by
      rw [condFst_p_of_pos _ hx' (k, false), condFst_p_of_pos _ hx k, hsnd]
      dsimp only [projKCX, projKX]
      cases hxk : x k
      · have h0 : ρ.p (x, k, true) = 0 := heasy x k true (by simp [hxk])
        simp [h0]
      · have h0 : ρ.p (x, k, false) = 0 := heasy x k false (by simp [hxk])
        simp [h0]
    rw [hp_t, hp_f]
    cases x k <;> simp
  · have hx0 : (sndMarginal (projKX ρ)).p x = 0 :=
      le_antisymm (not_lt.mp hx) ((sndMarginal (projKX ρ)).nonneg x)
    simp [hx0]

/-- Conditioning on `E := (X_K = C)` reduces `H₂(K | X)` by at most the `Pr[E]` factor:
`Pr[X_K = C] * H₂(K | X, X_K = C) ≤ H₂(K | X)`. -/
theorem probEvent_mul_condEntropy2_projKX_le {n : Nat} [NeZero n]
    (ρ : ProbDist ((Fin n → Bool) × Fin n × Bool))
    (hpos : 0 < probEvent ρ (fun z => z.1 z.2.1 = z.2.2)) :
    probEvent ρ (fun z => z.1 z.2.1 = z.2.2) *
        condEntropy2 (projKX (condOnPred ρ (fun z => z.1 z.2.1 = z.2.2) hpos)) ≤
      condEntropy2 (projKX ρ) := by
  let JKI : ProbDist (Fin n × (Fin n → Bool) × Bool) :=
    { p := fun kxb => ρ.p (kxb.2.1, kxb.1, if kxb.2.2 then kxb.2.1 kxb.1 else !(kxb.2.1 kxb.1))
      nonneg := fun _ => ρ.nonneg _
      sum_one := by
        calc ∑ kxb : Fin n × (Fin n → Bool) × Bool,
              ρ.p (kxb.2.1, kxb.1, if kxb.2.2 then kxb.2.1 kxb.1 else !(kxb.2.1 kxb.1))
            = ∑ k : Fin n, ∑ x : Fin n → Bool, ∑ b : Bool,
                ρ.p (x, k, if b then x k else !(x k)) := by
                rw [Fintype.sum_prod_type]
                exact Finset.sum_congr rfl fun k _ => Fintype.sum_prod_type _
          _ = ∑ k : Fin n, ∑ x : Fin n → Bool, (ρ.p (x, k, false) + ρ.p (x, k, true)) := by
                refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun x _ => ?_
                rw [Fintype.sum_bool]
                cases x k <;> simp [add_comm]
          _ = ∑ x : Fin n → Bool, ∑ kc : Fin n × Bool, ρ.p (x, kc) := by
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun x _ => ?_
                rw [Fintype.sum_prod_type]
                refine Finset.sum_congr rfl fun k _ => ?_
                rw [Fintype.sum_bool, add_comm]
          _ = 1 := by rw [← Fintype.sum_prod_type, ρ.sum_one] }
  have hmarg : mapProbDist (fun kxb : Fin n × (Fin n → Bool) × Bool => (kxb.1, kxb.2.1)) JKI =
      projKX ρ := by
    ext ⟨k, x⟩
    unfold mapProbDist JKI projKX; dsimp only
    rw [Fintype.sum_prod_type]
    have hk : ∀ k' : Fin n, (∑ xb : (Fin n → Bool) × Bool,
        if (k', xb.1) = (k, x) then
          ρ.p (xb.1, k', if xb.2 then xb.1 k' else !xb.1 k') else 0) =
        if k' = k then ρ.p (x, k, false) + ρ.p (x, k, true) else 0 := fun k' => by
      by_cases hk' : k' = k
      · subst hk'
        rw [Fintype.sum_prod_type]
        have hx : ∀ x' : Fin n → Bool, (∑ b : Bool,
            if (k', x') = (k', x) then
              ρ.p (x', k', if b then x' k' else !x' k') else 0) =
            if x' = x then ρ.p (x, k', false) + ρ.p (x, k', true) else 0 := fun x' => by
          by_cases hx' : x' = x
          · subst hx'; simp; cases x' k' <;> simp [add_comm]
          · simp [hx']
        simp_rw [hx]
        simp
      · simp [hk']
    simp_rw [hk]
    simp
  have hle : condEntropy2 JKI ≤ condEntropy2 (projKX ρ) := by
    rw [← hmarg]
    exact condEntropy2_pair_right_le JKI
  let pE := probEvent ρ (fun z => z.1 z.2.1 = z.2.2)
  have hsplit : pE * condEntropy2 (projKX (condOnPred ρ (fun z => z.1 z.2.1 = z.2.2) hpos)) ≤
      condEntropy2 JKI := by
    rw [condEntropy2_eq_expect, condEntropy2_eq_expect, Finset.mul_sum]
    rw [Fintype.sum_prod_type]
    have hsum_b : ∑ x : Fin n → Bool, ∑ b : Bool,
          (sndMarginal JKI).p (x, b) * entropy2 (condFst JKI (x, b)) =
        (∑ x : Fin n → Bool, (sndMarginal JKI).p (x, true) * entropy2 (condFst JKI (x, true))) +
        (∑ x : Fin n → Bool, (sndMarginal JKI).p (x, false) * entropy2 (condFst JKI (x, false))) := by
      simp_rw [Fintype.sum_bool, Finset.sum_add_distrib]
    rw [hsum_b]
    have hnn : 0 ≤ ∑ x : Fin n → Bool,
        (sndMarginal JKI).p (x, false) * entropy2 (condFst JKI (x, false)) :=
      Finset.sum_nonneg fun x _ => mul_nonneg ((sndMarginal JKI).nonneg _) (entropy2_nonneg _)
    have heq_t : ∑ x : Fin n → Bool, pE *
          ((sndMarginal (projKX (condOnPred ρ (fun z => z.1 z.2.1 = z.2.2) hpos))).p x *
            entropy2 (condFst (projKX (condOnPred ρ (fun z => z.1 z.2.1 = z.2.2) hpos)) x)) =
        ∑ x : Fin n → Bool, (sndMarginal JKI).p (x, true) * entropy2 (condFst JKI (x, true)) := by
      refine Finset.sum_congr rfl fun x _ => ?_
      have hsnd : (sndMarginal (projKX (condOnPred ρ (fun z => z.1 z.2.1 = z.2.2) hpos))).p x =
          (sndMarginal JKI).p (x, true) / pE := by
        unfold sndMarginal projKX condOnPred JKI; dsimp only
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun k _ => ?_
        by_cases hxk : x k = true
        · simp [hxk, pE]
        · have hxkf : x k = false := Bool.eq_false_iff.mpr hxk
          simp [hxkf, pE]
      by_cases hx : 0 < (sndMarginal (projKX (condOnPred ρ (fun z => z.1 z.2.1 = z.2.2) hpos))).p x
      · have hxt : 0 < (sndMarginal JKI).p (x, true) := by
          rw [hsnd] at hx; exact (div_pos_iff_of_pos_right hpos).mp hx
        have hc : condFst (projKX (condOnPred ρ (fun z => z.1 z.2.1 = z.2.2) hpos)) x =
            condFst JKI (x, true) := by
          ext k
          rw [condFst_p_of_pos _ hx k, condFst_p_of_pos _ hxt k, hsnd]
          dsimp only [projKX, condOnPred, JKI]
          by_cases hxk : x k = true
          · simp only [hxk, Bool.true_eq_false, ↓reduceIte, zero_add]
            dsimp only [pE]
            rw [div_div_div_cancel_right₀ hpos.ne']
          · have hxkf : x k = false := Bool.eq_false_iff.mpr hxk
            simp only [hxkf, Bool.false_eq_true, ↓reduceIte, add_zero]
            dsimp only [pE]
            rw [div_div_div_cancel_right₀ hpos.ne']
        rw [hc, hsnd, ← mul_assoc, mul_div_cancel₀ _ hpos.ne']
      · have hx0 : (sndMarginal (projKX (condOnPred ρ (fun z => z.1 z.2.1 = z.2.2) hpos))).p x = 0 :=
          le_antisymm (not_lt.mp hx) ((sndMarginal _).nonneg x)
        have hxt0 : (sndMarginal JKI).p (x, true) = 0 := by
          rw [hsnd] at hx0; exact (div_eq_zero_iff.mp hx0).resolve_right hpos.ne'
        simp [hx0, hxt0]
    linarith
  exact le_trans hsplit hle

/-- Conditioning on `E := (X_K = C)` reduces `H₂(X | K, C)` by at most the `Pr[E]` factor:
`Pr[X_K = C] * H₂(X | K, C, X_K = C) ≤ H₂(X | K, C)`. -/
theorem probEvent_mul_condEntropy2_projXKC_le {n : Nat} [NeZero n]
    (ρ : ProbDist ((Fin n → Bool) × Fin n × Bool))
    (hpos : 0 < probEvent ρ (fun z => z.1 z.2.1 = z.2.2)) :
    probEvent ρ (fun z => z.1 z.2.1 = z.2.2) *
        condEntropy2 (projXKC (condOnPred ρ (fun z => z.1 z.2.1 = z.2.2) hpos)) ≤
      condEntropy2 (projXKC ρ) := by
  have hprob_eq : probEvent (projXKC ρ) (fun xkc => xkc.1 xkc.2.1 = xkc.2.2) =
      probEvent ρ (fun z => z.1 z.2.1 = z.2.2) := by
    unfold probEvent projXKC; rfl
  have hpos' : 0 < probEvent (projXKC ρ) (fun xkc => xkc.1 xkc.2.1 = xkc.2.2) :=
    hprob_eq.symm ▸ hpos
  have hcond_eq : condOnPred (projXKC ρ) (fun xkc => xkc.1 xkc.2.1 = xkc.2.2) hpos' =
      projXKC (condOnPred ρ (fun z => z.1 z.2.1 = z.2.2) hpos) := by
    ext ⟨x, k, c⟩
    simp [condOnPred, projXKC]
  have hle := condEntropy2_ge_condOnPred_mul (projXKC ρ)
    (fun xkc => xkc.1 xkc.2.1 = xkc.2.2) hpos'
  rwa [hprob_eq, hcond_eq] at hle

/-- `bitPrefixJoint alpha k` evaluated at `(b, u)` equals the sum of `alpha` over suffixes
`v : Fin (n - 1 - k.1) → Bool`. -/
theorem bitPrefixJoint_p_eq_sum {n : Nat} (alpha : ProbDist (Fin n → Bool)) (k : Fin n)
    (b : Bool) (u : Fin k.1 → Bool) :
    (bitPrefixJoint alpha k).p (b, u) =
      ∑ v : Fin (n - 1 - k.1) → Bool, alpha.p (spliceVecEquiv k (u, b, v)) := by
  unfold bitPrefixJoint mapProbDist; dsimp only
  have hfun : ∀ x : Fin n → Bool,
      ((x k, fun i : Fin k.1 => x ⟨i.1, lt_trans i.2 k.isLt⟩) = (b, u)) ↔
        (((spliceVecEquiv k).symm x).2.1 = b ∧ ((spliceVecEquiv k).symm x).1 = u) :=
    fun x => by simp only [Prod.mk.injEq]; rfl
  have hsum : (∑ x : Fin n → Bool,
      if (x k, fun i : Fin k.1 => x ⟨i.1, lt_trans i.2 k.isLt⟩) = (b, u) then alpha.p x else 0) =
      ∑ x : Fin n → Bool,
        if (((spliceVecEquiv k).symm x).2.1 = b ∧ ((spliceVecEquiv k).symm x).1 = u)
        then alpha.p x else 0 := by
    refine Finset.sum_congr rfl fun x _ => ?_
    simp [hfun x]
  rw [hsum]
  rw [← (spliceVecEquiv k).sum_comp (fun x : Fin n → Bool =>
    if (((spliceVecEquiv k).symm x).2.1 = b ∧ ((spliceVecEquiv k).symm x).1 = u)
    then alpha.p x else 0)]
  simp only [Equiv.symm_apply_apply]
  rw [Fintype.sum_prod_type]
  have h1 : ∀ u' : Fin k.1 → Bool,
      (∑ bv : Bool × (Fin (n - 1 - k.1) → Bool),
        if bv.1 = b ∧ u' = u then alpha.p (spliceVecEquiv k (u', bv)) else 0) =
      if u' = u then ∑ v : Fin (n - 1 - k.1) → Bool, alpha.p (spliceVecEquiv k (u, b, v)) else 0 :=
    fun u' => by
      by_cases hu : u' = u
      · subst hu
        rw [Fintype.sum_prod_type, Fintype.sum_bool]
        cases b <;> simp
      · simp [hu]
  simp_rw [h1]
  simp

/-- Fiber-size upper bound `H₂(X | K, C) ≤ n - 1` whenever `ρ` vanishes off `X_K = C`. -/
theorem condEntropy2_projXKC_le_sub_one {n : Nat} [NeZero n]
    (ρ : ProbDist ((Fin n → Bool) × Fin n × Bool))
    (heasy : ∀ x k c, x k ≠ c → ρ.p (x, k, c) = 0) :
    condEntropy2 (projXKC ρ) ≤ (n : ℝ) - 1 := by
  have hn_pos : 1 ≤ n := NeZero.pos n
  have hM : 1 ≤ 2 ^ (n - 1) := Nat.one_le_pow _ 2 (by norm_num)
  have hle := condEntropy2_le_logb2_fiber (projXKC ρ) hM (fun ⟨k, c⟩ _ => by
    let S : Finset (Fin n → Bool) := Finset.univ.filter fun x => 0 < ρ.p (x, k, c)
    let T : Finset ((Fin k.1 → Bool) × (Fin (n - 1 - k.1) → Bool)) := Finset.univ
    have hsub : S ⊆ T.image (fun uv => spliceVecEquiv k (uv.1, c, uv.2)) := by
      intro x hx
      rw [Finset.mem_filter] at hx
      have hxk : x k = c := by
        by_contra hne
        have h0 := heasy x k c hne
        linarith [hx.2]
      rw [Finset.mem_image]
      refine ⟨(((spliceVecEquiv k).symm x).1, ((spliceVecEquiv k).symm x).2.2), Finset.mem_univ _, ?_⟩
      have hmid : ((spliceVecEquiv k).symm x).2.1 = c := hxk
      rw [← hmid]
      exact (spliceVecEquiv k).apply_symm_apply x
    calc S.card ≤ (T.image (fun uv => spliceVecEquiv k (uv.1, c, uv.2))).card :=
          Finset.card_le_card hsub
      _ ≤ T.card := Finset.card_image_le
      _ = 2 ^ k.1 * 2 ^ (n - 1 - k.1) := by
          simp [T, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
      _ = 2 ^ (n - 1) := by
          rw [← pow_add, show k.1 + (n - 1 - k.1) = n - 1 by have := k.isLt; omega])
  have hlog : Real.logb 2 ((2 ^ (n - 1) : Nat) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow, Real.logb_self_eq_one (by norm_num),
      mul_one, Nat.cast_sub hn_pos, Nat.cast_one]
  rwa [hlog] at hle

/-- Fiber-size upper bound `H₂(K, C | X) ≤ log₂ n` whenever `ρ` vanishes off `X_K = C`. -/
theorem condEntropy2_projKCX_le_logb2 {n : Nat} [NeZero n]
    (ρ : ProbDist ((Fin n → Bool) × Fin n × Bool))
    (heasy : ∀ x k c, x k ≠ c → ρ.p (x, k, c) = 0) :
    condEntropy2 (projKCX ρ) ≤ Real.logb 2 n := by
  have hle := condEntropy2_le_logb2_fiber (projKCX ρ) (NeZero.pos n) (fun x _ => by
    let S : Finset (Fin n × Bool) := Finset.univ.filter fun kc => 0 < ρ.p (x, kc.1, kc.2)
    have hsub : S ⊆ Finset.univ.image (fun k : Fin n => (k, x k)) := by
      intro ⟨k, c⟩ hkc
      rw [Finset.mem_filter] at hkc
      have hxk : x k = c := by
        by_contra hne
        have h0 := heasy x k c hne
        linarith [hkc.2]
      rw [Finset.mem_image]
      exact ⟨k, Finset.mem_univ k, by simp [hxk]⟩
    calc S.card ≤ (Finset.univ.image (fun k : Fin n => (k, x k))).card := Finset.card_le_card hsub
      _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_image_le
      _ = n := Finset.card_fin n)
  exact hle

/-- Sum of prefix-L1 deviations for `(λ - α ⊗ β)` over `(k, u, b)` equals `‖λ - α ⊗ β‖₁`. -/
theorem sum_prefix_l1_le_l1Dist {n : Nat} [NeZero n]
    (lam : ProbDist ((Fin n → Bool) × Fin n)) :
    let alpha := fstMarginal lam
    let beta := sndMarginal lam
    ∑ k : Fin n, ∑ u : Fin k.1 → Bool,
      (|(∑ v : Fin (n - 1 - k.1) → Bool, lam.p (spliceVecEquiv k (u, false, v), k)) -
          beta.p k * (∑ v : Fin (n - 1 - k.1) → Bool, alpha.p (spliceVecEquiv k (u, false, v)))| +
       |(∑ v : Fin (n - 1 - k.1) → Bool, lam.p (spliceVecEquiv k (u, true, v), k)) -
          beta.p k * (∑ v : Fin (n - 1 - k.1) → Bool, alpha.p (spliceVecEquiv k (u, true, v)))|) ≤
      l1Dist lam (prodProbDist alpha beta) := by
  intro alpha beta
  have hk_bound : ∀ k : Fin n,
      (∑ u : Fin k.1 → Bool,
        (|(∑ v : Fin (n - 1 - k.1) → Bool, lam.p (spliceVecEquiv k (u, false, v), k)) -
            beta.p k * (∑ v : Fin (n - 1 - k.1) → Bool, alpha.p (spliceVecEquiv k (u, false, v)))| +
         |(∑ v : Fin (n - 1 - k.1) → Bool, lam.p (spliceVecEquiv k (u, true, v), k)) -
            beta.p k * (∑ v : Fin (n - 1 - k.1) → Bool, alpha.p (spliceVecEquiv k (u, true, v)))|)) ≤
      ∑ x : Fin n → Bool, |lam.p (x, k) - alpha.p x * beta.p k| := by
    intro k
    have hb_bound : ∀ u : Fin k.1 → Bool, ∀ b : Bool,
        |(∑ v : Fin (n - 1 - k.1) → Bool, lam.p (spliceVecEquiv k (u, b, v), k)) -
            beta.p k * (∑ v : Fin (n - 1 - k.1) → Bool, alpha.p (spliceVecEquiv k (u, b, v)))| ≤
        ∑ v : Fin (n - 1 - k.1) → Bool,
          |lam.p (spliceVecEquiv k (u, b, v), k) - alpha.p (spliceVecEquiv k (u, b, v)) * beta.p k| := by
      intro u b
      have hsub : (∑ v : Fin (n - 1 - k.1) → Bool, lam.p (spliceVecEquiv k (u, b, v), k)) -
            beta.p k * (∑ v : Fin (n - 1 - k.1) → Bool, alpha.p (spliceVecEquiv k (u, b, v))) =
          ∑ v : Fin (n - 1 - k.1) → Bool,
            (lam.p (spliceVecEquiv k (u, b, v), k) - alpha.p (spliceVecEquiv k (u, b, v)) * beta.p k) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun v _ => by ring
      rw [hsub]
      exact Finset.abs_sum_le_sum_abs _ _
    let g : (Fin n → Bool) → ℝ := fun x => |lam.p (x, k) - alpha.p x * beta.p k|
    have hu_bound : ∀ u : Fin k.1 → Bool,
        (|(∑ v : Fin (n - 1 - k.1) → Bool, lam.p (spliceVecEquiv k (u, false, v), k)) -
            beta.p k * (∑ v : Fin (n - 1 - k.1) → Bool, alpha.p (spliceVecEquiv k (u, false, v)))| +
         |(∑ v : Fin (n - 1 - k.1) → Bool, lam.p (spliceVecEquiv k (u, true, v), k)) -
            beta.p k * (∑ v : Fin (n - 1 - k.1) → Bool, alpha.p (spliceVecEquiv k (u, true, v)))|) ≤
        ∑ bv : Bool × (Fin (n - 1 - k.1) → Bool), g (spliceVecEquiv k (u, bv)) := by
      intro u
      have hb0 : |(∑ v : Fin (n - 1 - k.1) → Bool, lam.p (spliceVecEquiv k (u, false, v), k)) -
          beta.p k * (∑ v : Fin (n - 1 - k.1) → Bool, alpha.p (spliceVecEquiv k (u, false, v)))| ≤
          ∑ v : Fin (n - 1 - k.1) → Bool, g (spliceVecEquiv k (u, false, v)) := hb_bound u false
      have hb1 : |(∑ v : Fin (n - 1 - k.1) → Bool, lam.p (spliceVecEquiv k (u, true, v), k)) -
          beta.p k * (∑ v : Fin (n - 1 - k.1) → Bool, alpha.p (spliceVecEquiv k (u, true, v)))| ≤
          ∑ v : Fin (n - 1 - k.1) → Bool, g (spliceVecEquiv k (u, true, v)) := hb_bound u true
      have hsum_bv : ∑ bv : Bool × (Fin (n - 1 - k.1) → Bool), g (spliceVecEquiv k (u, bv)) =
          (∑ v : Fin (n - 1 - k.1) → Bool, g (spliceVecEquiv k (u, false, v))) +
          (∑ v : Fin (n - 1 - k.1) → Bool, g (spliceVecEquiv k (u, true, v))) := by
        rw [Fintype.sum_prod_type, Fintype.sum_bool, add_comm]
      rw [hsum_bv]
      exact add_le_add hb0 hb1
    have hprod_eq : (∑ u : Fin k.1 → Bool,
          ∑ bv : Bool × (Fin (n - 1 - k.1) → Bool), g (spliceVecEquiv k (u, bv))) =
        ∑ x : Fin n → Bool, g x := by
      rw [← Fintype.sum_prod_type (fun p : (Fin k.1 → Bool) × Bool × (Fin (n - 1 - k.1) → Bool) =>
        g (spliceVecEquiv k p))]
      exact Fintype.sum_equiv (spliceVecEquiv k)
        (fun p => g (spliceVecEquiv k p)) g (fun _ => rfl)
    calc ∑ u : Fin k.1 → Bool, _
        ≤ ∑ u : Fin k.1 → Bool, ∑ bv : Bool × (Fin (n - 1 - k.1) → Bool),
            g (spliceVecEquiv k (u, bv)) :=
          Finset.sum_le_sum fun u _ => hu_bound u
      _ = ∑ x : Fin n → Bool, |lam.p (x, k) - alpha.p x * beta.p k| := hprod_eq
  calc ∑ k : Fin n, _
      ≤ ∑ k : Fin n, ∑ x : Fin n → Bool, |lam.p (x, k) - alpha.p x * beta.p k| :=
        Finset.sum_le_sum fun k _ => hk_bound k
    _ = ∑ x : Fin n → Bool, ∑ k : Fin n, |lam.p (x, k) - alpha.p x * beta.p k| :=
        Finset.sum_comm
    _ = l1Dist lam (prodProbDist alpha beta) := by
        unfold l1Dist prodProbDist; dsimp only
        rw [Fintype.sum_prod_type]

/-- **CCK10 Lemma 2.6 (Fat Transcript Lemma, `lem_2_6_fat_transcript`):**
Let `n ≥ 2 ^ 9600`, `δ₃ = 1 / 20`, `δ₄ = 1 / 400`, and let `ρ` be any distribution over
`{0, 1}^n × [n] × {0, 1}` satisfying the Lemma 2.5 rectangle property
`ρ(x, k, c) = pA(x) · pB(bobView x k c)` (`pA, pB ≥ 0`). If `ρ₀ := ρ | (X_K = C)` satisfies
`H₂(X | K, C, X_K = C) ≥ (1 - δ₃) · n`, `H₂(K, C | X, X_K = C) ≥ log₂ n - δ₄`, and
`Pr_ρ[X_K ≠ C] ≤ 24 / (log₂ n)²`, we reach a contradiction. -/
theorem lem_2_6_fat_transcript {n : Nat} [NeZero n] (hn_ge : 2 ^ 9600 ≤ n)
    (ρ : ProbDist ((Fin n → Bool) × Fin n × Bool))
    (pA : (Fin n → Bool) → ℝ) (pB : BobView n → ℝ)
    (_hpA : ∀ x, 0 ≤ pA x) (hpB : ∀ y, 0 ≤ pB y)
    (hrect : ∀ x k c, ρ.p (x, k, c) = pA x * pB (bobView x k c))
    (hpos : 0 < probEvent ρ (fun z => z.1 z.2.1 = z.2.2))
    (hHX : (1 - (1 / 20 : ℝ)) * (n : ℝ) ≤
      condEntropy2 (projXKC (condOnPred ρ (fun z => z.1 z.2.1 = z.2.2) hpos)))
    (hHK : Real.logb 2 n - (1 / 400 : ℝ) ≤
      condEntropy2 (projKCX (condOnPred ρ (fun z => z.1 z.2.1 = z.2.2) hpos)))
    (herr : probEvent ρ (fun z => z.1 z.2.1 ≠ z.2.2) ≤ 24 / (Real.logb 2 n) ^ 2) :
    False := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hL_ge : (9600 : ℝ) ≤ Real.logb 2 n := by
    have h1 : (2 ^ 9600 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_ge
    have hlog := Real.log_le_log (by positivity) h1
    have hdiv : Real.log ((2 : ℝ) ^ 9600) / Real.log 2 ≤ Real.log (n : ℝ) / Real.log 2 :=
      div_le_div_of_nonneg_right hlog hlog2_pos.le
    change Real.logb 2 ((2 : ℝ) ^ 9600) ≤ Real.logb 2 n at hdiv
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at hdiv
    simpa using hdiv
  let δ₃ : ℝ := 1 / 20
  let δ₄ : ℝ := 1 / 400
  let δ₅ : ℝ := Real.sqrt (4 * Real.log 2 * δ₄)
  let ε : ℝ := probEvent ρ (fun z => z.1 z.2.1 ≠ z.2.2)
  have hε_nn : 0 ≤ ε := Finset.sum_nonneg fun z _ => by
    split_ifs <;> [exact ρ.nonneg z; exact le_rfl]
  have hε_le_ratio : ε ≤ 24 / (Real.logb 2 n) ^ 2 := herr
  have hε_lt : ε < 1 / 1000 := by
    have hden : (9600 : ℝ) ^ 2 ≤ (Real.logb 2 n) ^ 2 := by nlinarith
    have h2 : 24 / (Real.logb 2 n) ^ 2 ≤ 24 / (9600 : ℝ) ^ 2 :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) hden
    linarith
  have hε_le_δ₃ : ε ≤ δ₃ := by dsimp only [δ₃]; linarith
  have hεL_le_δ₄ : ε * Real.logb 2 n ≤ δ₄ := by
    calc ε * Real.logb 2 n ≤ (24 / (Real.logb 2 n) ^ 2) * Real.logb 2 n :=
          mul_le_mul_of_nonneg_right hε_le_ratio (by linarith)
      _ = 24 / Real.logb 2 n := by
          have hne : Real.logb 2 n ≠ 0 := by linarith
          field_simp [hne]
      _ ≤ 24 / 9600 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hL_ge
      _ = δ₄ := by norm_num [δ₄]
  have hp_compl : probEvent ρ (fun z => z.1 z.2.1 = z.2.2) = 1 - ε := by
    have hsum : probEvent ρ (fun z => z.1 z.2.1 = z.2.2) + ε = 1 := by
      unfold ε probEvent
      rw [← Finset.sum_add_distrib]
      have hterm : ∀ z : (Fin n → Bool) × Fin n × Bool,
          (if z.1 z.2.1 = z.2.2 then ρ.p z else 0) +
          (if z.1 z.2.1 ≠ z.2.2 then ρ.p z else 0) = ρ.p z := fun z => by
        by_cases hz : z.1 z.2.1 = z.2.2 <;> simp [hz]
      simp_rw [hterm]
      exact ρ.sum_one
    linarith
  let lam : ProbDist ((Fin n → Bool) × Fin n) := projXK ρ
  let alpha : ProbDist (Fin n → Bool) := fstMarginal lam
  let beta : ProbDist (Fin n) := sndMarginal lam
  -- Step 1: `H₂(X) ≥ (1 - 2*δ₃) * n` from `(10)`.
  have hH_X : (1 - 2 * δ₃) * (n : ℝ) ≤ entropy2 alpha := by
    have halpha : alpha = fstMarginal (projXKC ρ) := by
      ext x
      unfold alpha lam fstMarginal projXK projXKC; dsimp only
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Fintype.sum_bool, add_comm]
    have h1 : (1 - ε) * ((1 - δ₃) * (n : ℝ)) ≤ condEntropy2 (projXKC ρ) := by
      calc (1 - ε) * ((1 - δ₃) * (n : ℝ))
          ≤ (1 - ε) * condEntropy2 (projXKC (condOnPred ρ (fun z => z.1 z.2.1 = z.2.2) hpos)) :=
            mul_le_mul_of_nonneg_left hHX (by linarith)
        _ = probEvent ρ (fun z => z.1 z.2.1 = z.2.2) *
              condEntropy2 (projXKC (condOnPred ρ (fun z => z.1 z.2.1 = z.2.2) hpos)) := by
            rw [hp_compl]
        _ ≤ condEntropy2 (projXKC ρ) := probEvent_mul_condEntropy2_projXKC_le ρ hpos
    have h2 : (1 - 2 * δ₃) * (n : ℝ) ≤ (1 - ε) * ((1 - δ₃) * (n : ℝ)) := by
      have hfac : 1 - 2 * δ₃ ≤ (1 - ε) * (1 - δ₃) := by nlinarith [hε_le_δ₃, show (0 : ℝ) ≤ δ₃ by norm_num [δ₃]]
      have hfac' := mul_le_mul_of_nonneg_right hfac hn_pos.le
      nlinarith
    have h3 : condEntropy2 (projXKC ρ) ≤ entropy2 alpha := by
      rw [halpha]
      exact condEntropy2_le_entropy2 (projXKC ρ)
    linarith
  -- Step 2: `H₂(K | X) ≥ log₂ n - 2*δ₄` from `(11)`.
  have hH_K : Real.logb 2 n - 2 * δ₄ ≤ condEntropy2 (swapProbDist lam) := by
    have hswap : swapProbDist lam = projKX ρ := by
      ext ⟨k, x⟩
      rfl
    rw [hswap]
    have heasy0 : ∀ x k c, x k ≠ c →
        (condOnPred ρ (fun z => z.1 z.2.1 = z.2.2) hpos).p (x, k, c) = 0 := fun x k c hne => by
      simp [condOnPred, hne]
    have hHK' : Real.logb 2 n - δ₄ ≤
        condEntropy2 (projKX (condOnPred ρ (fun z => z.1 z.2.1 = z.2.2) hpos)) := by
      rw [← condEntropy2_projKCX_eq_projKX _ heasy0]
      exact hHK
    have h1 : (1 - ε) * (Real.logb 2 n - δ₄) ≤ condEntropy2 (projKX ρ) := by
      calc (1 - ε) * (Real.logb 2 n - δ₄)
          ≤ (1 - ε) * condEntropy2 (projKX (condOnPred ρ (fun z => z.1 z.2.1 = z.2.2) hpos)) :=
            mul_le_mul_of_nonneg_left hHK' (by linarith)
        _ = probEvent ρ (fun z => z.1 z.2.1 = z.2.2) *
              condEntropy2 (projKX (condOnPred ρ (fun z => z.1 z.2.1 = z.2.2) hpos)) := by
            rw [hp_compl]
        _ ≤ condEntropy2 (projKX ρ) := probEvent_mul_condEntropy2_projKX_le ρ hpos
    have h2 : Real.logb 2 n - 2 * δ₄ ≤ (1 - ε) * (Real.logb 2 n - δ₄) := by
      nlinarith [hε_nn, hεL_le_δ₄, show (0 : ℝ) ≤ δ₄ by norm_num [δ₄]]
    linarith
  -- Step 3: Claim 2.7 (`‖λ - α ⊗ β‖₁ ≤ δ₅`) and Claim 2.8 (`‖β - Unif([n])‖₁ ≤ δ₅`).
  have hI_lam : mutualInfo2 lam ≤ 2 * δ₄ := by
    rw [← mutualInfo2_swap lam, mutualInfo2_eq_entropy2_sub_condEntropy2]
    have hbeta : fstMarginal (swapProbDist lam) = beta := by
      ext k; rfl
    have hH_le : entropy2 beta ≤ Real.logb 2 n := by
      have hcard := entropy2_le_logb2_card beta
      simpa [Fintype.card_fin] using hcard
    rw [hbeta]
    linarith
  have hclaim27 : l1Dist lam (prodProbDist alpha beta) ≤ δ₅ :=
    claim_2_7 lam hI_lam
  have hH_beta : Real.logb 2 n - entropy2 beta ≤ 2 * δ₄ := by
    have hbeta : fstMarginal (swapProbDist lam) = beta := by
      ext k; rfl
    have hle : condEntropy2 (swapProbDist lam) ≤ entropy2 beta := by
      rw [← hbeta]
      exact condEntropy2_le_entropy2 (swapProbDist lam)
    linarith
  have hclaim28 : l1Dist beta (unifProbDist (Fin n)) ≤ δ₅ :=
    claim_2_8 beta hH_beta
  -- Step 4: Lower bound `ε = Pr_ρ[X_K ≠ C]` via rectangle property `(16)`.
  have hε_eq : ε = ∑ k : Fin n, ∑ u : Fin k.1 → Bool,
      ((∑ v : Fin (n - 1 - k.1) → Bool, ρ.p (spliceVecEquiv k (u, false, v), k, true)) +
       (∑ v : Fin (n - 1 - k.1) → Bool, ρ.p (spliceVecEquiv k (u, true, v), k, false))) := by
    unfold ε probEvent
    rw [Fintype.sum_prod_type]
    have hswap : (∑ x : Fin n → Bool, ∑ kc : Fin n × Bool,
        if x kc.1 ≠ kc.2 then ρ.p (x, kc) else 0) =
        ∑ k : Fin n, ∑ x : Fin n → Bool, ∑ c : Bool,
          if x k ≠ c then ρ.p (x, k, c) else 0 := by
      rw [Finset.sum_comm, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_comm
    rw [hswap]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← (spliceVecEquiv k).sum_comp (fun x : Fin n → Bool =>
      ∑ c : Bool, if x k ≠ c then ρ.p (x, k, c) else 0)]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Fintype.sum_prod_type, Fintype.sum_bool]
    have hfalse : (∑ v : Fin (n - 1 - k.1) → Bool, ∑ c : Bool,
        if spliceVecEquiv k (u, false, v) k ≠ c then ρ.p (spliceVecEquiv k (u, false, v), k, c) else 0) =
        ∑ v : Fin (n - 1 - k.1) → Bool, ρ.p (spliceVecEquiv k (u, false, v), k, true) := by
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [Fintype.sum_bool, spliceVecEquiv_at]
      simp
    have htrue : (∑ v : Fin (n - 1 - k.1) → Bool, ∑ c : Bool,
        if spliceVecEquiv k (u, true, v) k ≠ c then ρ.p (spliceVecEquiv k (u, true, v), k, c) else 0) =
        ∑ v : Fin (n - 1 - k.1) → Bool, ρ.p (spliceVecEquiv k (u, true, v), k, false) := by
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [Fintype.sum_bool, spliceVecEquiv_at]
      simp
    rw [hfalse, htrue, add_comm]
  have h16 : ∑ k : Fin n, ∑ u : Fin k.1 → Bool,
      min (∑ v : Fin (n - 1 - k.1) → Bool, lam.p (spliceVecEquiv k (u, false, v), k))
          (∑ v : Fin (n - 1 - k.1) → Bool, lam.p (spliceVecEquiv k (u, true, v), k)) ≤ ε := by
    rw [hε_eq]
    refine Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun u _ => ?_
    let b₀ := pB ⟨k, u, false⟩
    let b₁ := pB ⟨k, u, true⟩
    let A₀ := ∑ v : Fin (n - 1 - k.1) → Bool, pA (spliceVecEquiv k (u, false, v))
    let A₁ := ∑ v : Fin (n - 1 - k.1) → Bool, pA (spliceVecEquiv k (u, true, v))
    have hb₀ : 0 ≤ b₀ := hpB _
    have hb₁ : 0 ≤ b₁ := hpB _
    have hL₀ : (∑ v : Fin (n - 1 - k.1) → Bool, lam.p (spliceVecEquiv k (u, false, v), k)) =
        (b₀ + b₁) * A₀ := by
      dsimp only [lam, projXK]
      have hterm : ∀ v : Fin (n - 1 - k.1) → Bool,
          ρ.p (spliceVecEquiv k (u, false, v), k, false) +
            ρ.p (spliceVecEquiv k (u, false, v), k, true) =
          pA (spliceVecEquiv k (u, false, v)) * (b₀ + b₁) := fun v => by
        rw [hrect, hrect, bobView_spliceVecEquiv, bobView_spliceVecEquiv]
        ring
      simp_rw [hterm, ← Finset.sum_mul]
      dsimp only [A₀]; ring
    have hL₁ : (∑ v : Fin (n - 1 - k.1) → Bool, lam.p (spliceVecEquiv k (u, true, v), k)) =
        (b₀ + b₁) * A₁ := by
      dsimp only [lam, projXK]
      have hterm : ∀ v : Fin (n - 1 - k.1) → Bool,
          ρ.p (spliceVecEquiv k (u, true, v), k, false) +
            ρ.p (spliceVecEquiv k (u, true, v), k, true) =
          pA (spliceVecEquiv k (u, true, v)) * (b₀ + b₁) := fun v => by
        rw [hrect, hrect, bobView_spliceVecEquiv, bobView_spliceVecEquiv]
        ring
      simp_rw [hterm, ← Finset.sum_mul]
      dsimp only [A₁]; ring
    have hR : (∑ v : Fin (n - 1 - k.1) → Bool, ρ.p (spliceVecEquiv k (u, false, v), k, true)) +
          (∑ v : Fin (n - 1 - k.1) → Bool, ρ.p (spliceVecEquiv k (u, true, v), k, false)) =
        b₁ * A₀ + b₀ * A₁ := by
      have ht0 : ∀ v : Fin (n - 1 - k.1) → Bool,
          ρ.p (spliceVecEquiv k (u, false, v), k, true) =
          pA (spliceVecEquiv k (u, false, v)) * b₁ := fun v => by
        rw [hrect, bobView_spliceVecEquiv]
      have ht1 : ∀ v : Fin (n - 1 - k.1) → Bool,
          ρ.p (spliceVecEquiv k (u, true, v), k, false) =
          pA (spliceVecEquiv k (u, true, v)) * b₀ := fun v => by
        rw [hrect, bobView_spliceVecEquiv]
      simp_rw [ht0, ht1, ← Finset.sum_mul]
      dsimp only [A₀, A₁]; ring
    rw [hL₀, hL₁, hR]
    have hm : min ((b₀ + b₁) * A₀) ((b₀ + b₁) * A₁) = (b₀ + b₁) * min A₀ A₁ := by
      by_cases hA : A₀ ≤ A₁
      · have hle : (b₀ + b₁) * A₀ ≤ (b₀ + b₁) * A₁ := mul_le_mul_of_nonneg_left hA (by linarith)
        rw [min_eq_left hA, min_eq_left hle]
      · have hgt : A₁ ≤ A₀ := le_of_not_ge hA
        have hle : (b₀ + b₁) * A₁ ≤ (b₀ + b₁) * A₀ := mul_le_mul_of_nonneg_left hgt (by linarith)
        rw [min_eq_right hgt, min_eq_right hle]
    rw [hm]
    have h1 : (b₀ + b₁) * min A₀ A₁ = b₁ * min A₀ A₁ + b₀ * min A₀ A₁ := by ring
    rw [h1]
    exact add_le_add (mul_le_mul_of_nonneg_left (min_le_left A₀ A₁) hb₁)
      (mul_le_mul_of_nonneg_left (min_le_right A₀ A₁) hb₀)
  -- Step 5: Replace `λ` by `α ⊗ β` using Claim 2.7 (`(17)`).
  have h17 : ∑ k : Fin n, beta.p k * ∑ u : Fin k.1 → Bool,
      min (∑ v : Fin (n - 1 - k.1) → Bool, alpha.p (spliceVecEquiv k (u, false, v)))
          (∑ v : Fin (n - 1 - k.1) → Bool, alpha.p (spliceVecEquiv k (u, true, v))) ≤ ε + δ₅ := by
    have hdiff : ∑ k : Fin n, beta.p k * ∑ u : Fin k.1 → Bool,
          min (∑ v : Fin (n - 1 - k.1) → Bool, alpha.p (spliceVecEquiv k (u, false, v)))
              (∑ v : Fin (n - 1 - k.1) → Bool, alpha.p (spliceVecEquiv k (u, true, v))) ≤
        ∑ k : Fin n, ∑ u : Fin k.1 → Bool,
          (min (∑ v : Fin (n - 1 - k.1) → Bool, lam.p (spliceVecEquiv k (u, false, v), k))
               (∑ v : Fin (n - 1 - k.1) → Bool, lam.p (spliceVecEquiv k (u, true, v), k)) +
           (|(∑ v : Fin (n - 1 - k.1) → Bool, lam.p (spliceVecEquiv k (u, false, v), k)) -
               beta.p k * (∑ v : Fin (n - 1 - k.1) → Bool, alpha.p (spliceVecEquiv k (u, false, v)))| +
            |(∑ v : Fin (n - 1 - k.1) → Bool, lam.p (spliceVecEquiv k (u, true, v), k)) -
               beta.p k * (∑ v : Fin (n - 1 - k.1) → Bool, alpha.p (spliceVecEquiv k (u, true, v)))|)) := by
      refine Finset.sum_le_sum fun k _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun u _ => ?_
      have hmul_min : beta.p k *
            min (∑ v : Fin (n - 1 - k.1) → Bool, alpha.p (spliceVecEquiv k (u, false, v)))
                (∑ v : Fin (n - 1 - k.1) → Bool, alpha.p (spliceVecEquiv k (u, true, v))) =
          min (beta.p k * ∑ v : Fin (n - 1 - k.1) → Bool, alpha.p (spliceVecEquiv k (u, false, v)))
              (beta.p k * ∑ v : Fin (n - 1 - k.1) → Bool, alpha.p (spliceVecEquiv k (u, true, v))) := by
        by_cases hmin : (∑ v, alpha.p (spliceVecEquiv k (u, false, v))) ≤
            (∑ v, alpha.p (spliceVecEquiv k (u, true, v)))
        · have hmul := mul_le_mul_of_nonneg_left hmin (beta.nonneg k)
          rw [min_eq_left hmin, min_eq_left hmul]
        · have hge := le_of_not_ge hmin
          have hmul := mul_le_mul_of_nonneg_left hge (beta.nonneg k)
          rw [min_eq_right hge, min_eq_right hmul]
      rw [hmul_min]
      have hl : (beta.p k * ∑ v : Fin (n - 1 - k.1) → Bool, alpha.p (spliceVecEquiv k (u, false, v))) -
          (∑ v : Fin (n - 1 - k.1) → Bool, lam.p (spliceVecEquiv k (u, false, v), k)) ≤
          |(∑ v : Fin (n - 1 - k.1) → Bool, lam.p (spliceVecEquiv k (u, false, v), k)) -
            beta.p k * ∑ v : Fin (n - 1 - k.1) → Bool, alpha.p (spliceVecEquiv k (u, false, v))| := by
        simpa [neg_sub] using neg_le_abs
          ((∑ v : Fin (n - 1 - k.1) → Bool, lam.p (spliceVecEquiv k (u, false, v), k)) -
            beta.p k * ∑ v : Fin (n - 1 - k.1) → Bool, alpha.p (spliceVecEquiv k (u, false, v)))
      have hr : (beta.p k * ∑ v : Fin (n - 1 - k.1) → Bool, alpha.p (spliceVecEquiv k (u, true, v))) -
          (∑ v : Fin (n - 1 - k.1) → Bool, lam.p (spliceVecEquiv k (u, true, v), k)) ≤
          |(∑ v : Fin (n - 1 - k.1) → Bool, lam.p (spliceVecEquiv k (u, true, v), k)) -
            beta.p k * ∑ v : Fin (n - 1 - k.1) → Bool, alpha.p (spliceVecEquiv k (u, true, v))| := by
        simpa [neg_sub] using neg_le_abs
          ((∑ v : Fin (n - 1 - k.1) → Bool, lam.p (spliceVecEquiv k (u, true, v), k)) -
            beta.p k * ∑ v : Fin (n - 1 - k.1) → Bool, alpha.p (spliceVecEquiv k (u, true, v)))
      have ha0 : 0 ≤ |(∑ v : Fin (n - 1 - k.1) → Bool, lam.p (spliceVecEquiv k (u, false, v), k)) -
          beta.p k * ∑ v : Fin (n - 1 - k.1) → Bool, alpha.p (spliceVecEquiv k (u, false, v))| :=
        abs_nonneg _
      have ha1 : 0 ≤ |(∑ v : Fin (n - 1 - k.1) → Bool, lam.p (spliceVecEquiv k (u, true, v), k)) -
          beta.p k * ∑ v : Fin (n - 1 - k.1) → Bool, alpha.p (spliceVecEquiv k (u, true, v))| :=
        abs_nonneg _
      have hL_le : min (beta.p k * ∑ v, alpha.p (spliceVecEquiv k (u, false, v)))
          (beta.p k * ∑ v, alpha.p (spliceVecEquiv k (u, true, v))) ≤
          (∑ v, lam.p (spliceVecEquiv k (u, false, v), k)) +
            (|(∑ v, lam.p (spliceVecEquiv k (u, false, v), k)) -
                beta.p k * ∑ v, alpha.p (spliceVecEquiv k (u, false, v))| +
             |(∑ v, lam.p (spliceVecEquiv k (u, true, v), k)) -
                beta.p k * ∑ v, alpha.p (spliceVecEquiv k (u, true, v))|) := by
        have h1 := min_le_left (beta.p k * ∑ v, alpha.p (spliceVecEquiv k (u, false, v)))
          (beta.p k * ∑ v, alpha.p (spliceVecEquiv k (u, true, v)))
        linarith
      have hR_le : min (beta.p k * ∑ v, alpha.p (spliceVecEquiv k (u, false, v)))
          (beta.p k * ∑ v, alpha.p (spliceVecEquiv k (u, true, v))) ≤
          (∑ v, lam.p (spliceVecEquiv k (u, true, v), k)) +
            (|(∑ v, lam.p (spliceVecEquiv k (u, false, v), k)) -
                beta.p k * ∑ v, alpha.p (spliceVecEquiv k (u, false, v))| +
             |(∑ v, lam.p (spliceVecEquiv k (u, true, v), k)) -
                beta.p k * ∑ v, alpha.p (spliceVecEquiv k (u, true, v))|) := by
        have h1 := min_le_right (beta.p k * ∑ v, alpha.p (spliceVecEquiv k (u, false, v)))
          (beta.p k * ∑ v, alpha.p (spliceVecEquiv k (u, true, v)))
        linarith
      have hmin2 : min (beta.p k * ∑ v, alpha.p (spliceVecEquiv k (u, false, v)))
          (beta.p k * ∑ v, alpha.p (spliceVecEquiv k (u, true, v))) -
          (|(∑ v, lam.p (spliceVecEquiv k (u, false, v), k)) -
              beta.p k * ∑ v, alpha.p (spliceVecEquiv k (u, false, v))| +
           |(∑ v, lam.p (spliceVecEquiv k (u, true, v), k)) -
              beta.p k * ∑ v, alpha.p (spliceVecEquiv k (u, true, v))|) ≤
          min (∑ v, lam.p (spliceVecEquiv k (u, false, v), k))
              (∑ v, lam.p (spliceVecEquiv k (u, true, v), k)) :=
        le_min (by linarith) (by linarith)
      linarith
    have hsplit_sum : (∑ k : Fin n, ∑ u : Fin k.1 → Bool,
          (min (∑ v : Fin (n - 1 - k.1) → Bool, lam.p (spliceVecEquiv k (u, false, v), k))
               (∑ v : Fin (n - 1 - k.1) → Bool, lam.p (spliceVecEquiv k (u, true, v), k)) +
           (|(∑ v : Fin (n - 1 - k.1) → Bool, lam.p (spliceVecEquiv k (u, false, v), k)) -
               beta.p k * (∑ v : Fin (n - 1 - k.1) → Bool, alpha.p (spliceVecEquiv k (u, false, v)))| +
            |(∑ v : Fin (n - 1 - k.1) → Bool, lam.p (spliceVecEquiv k (u, true, v), k)) -
               beta.p k * (∑ v : Fin (n - 1 - k.1) → Bool, alpha.p (spliceVecEquiv k (u, true, v)))|))) =
        (∑ k : Fin n, ∑ u : Fin k.1 → Bool,
          min (∑ v : Fin (n - 1 - k.1) → Bool, lam.p (spliceVecEquiv k (u, false, v), k))
              (∑ v : Fin (n - 1 - k.1) → Bool, lam.p (spliceVecEquiv k (u, true, v), k))) +
        ∑ k : Fin n, ∑ u : Fin k.1 → Bool,
          (|(∑ v : Fin (n - 1 - k.1) → Bool, lam.p (spliceVecEquiv k (u, false, v), k)) -
              beta.p k * (∑ v : Fin (n - 1 - k.1) → Bool, alpha.p (spliceVecEquiv k (u, false, v)))| +
           |(∑ v : Fin (n - 1 - k.1) → Bool, lam.p (spliceVecEquiv k (u, true, v), k)) -
              beta.p k * (∑ v : Fin (n - 1 - k.1) → Bool, alpha.p (spliceVecEquiv k (u, true, v)))|) := by
      simp_rw [Finset.sum_add_distrib]
    have hlam_l1 := (sum_prefix_l1_le_l1Dist lam).trans hclaim27
    linarith
  -- Step 6: Rewrite via `H_b⁻¹` (`(18)`) and apply Jensen twice (`(19)` and `(20)`).
  have h18 : ∀ k : Fin n,
      binEntropyInv (condEntropy2 (bitPrefixJoint alpha k)) ≤
        ∑ u : Fin k.1 → Bool,
          min (∑ v : Fin (n - 1 - k.1) → Bool, alpha.p (spliceVecEquiv k (u, false, v)))
              (∑ v : Fin (n - 1 - k.1) → Bool, alpha.p (spliceVecEquiv k (u, true, v))) := by
    intro k
    let alphak := prefixMarginal alpha k.1 k.isLt.le
    have hmin_eq : ∀ u : Fin k.1 → Bool,
        min (∑ v : Fin (n - 1 - k.1) → Bool, alpha.p (spliceVecEquiv k (u, false, v)))
            (∑ v : Fin (n - 1 - k.1) → Bool, alpha.p (spliceVecEquiv k (u, true, v))) =
          alphak.p u * binEntropyInv (entropy2 (condFst (bitPrefixJoint alpha k) u)) := fun u => by
      by_cases hu : 0 < alphak.p u
      · have hsu : 0 < (sndMarginal (bitPrefixJoint alpha k)).p u := by
          rw [sndMarginal_bitPrefixJoint]; exact hu
        have hf : (condFst (bitPrefixJoint alpha k) u).p false =
            (∑ v : Fin (n - 1 - k.1) → Bool, alpha.p (spliceVecEquiv k (u, false, v))) / alphak.p u := by
          rw [condFst_p_of_pos _ hsu false, sndMarginal_bitPrefixJoint, bitPrefixJoint_p_eq_sum]
        have ht : (condFst (bitPrefixJoint alpha k) u).p true =
            (∑ v : Fin (n - 1 - k.1) → Bool, alpha.p (spliceVecEquiv k (u, true, v))) / alphak.p u := by
          rw [condFst_p_of_pos _ hsu true, sndMarginal_bitPrefixJoint, bitPrefixJoint_p_eq_sum]
        have hbin : entropy2 (condFst (bitPrefixJoint alpha k) u) =
            PNP.LRT22EntropyAndInfoTheoryCore.binEntropy
              ((condFst (bitPrefixJoint alpha k) u).p false) := by
          rw [← fortnowBinaryEntropy_eq_binEntropy]
          have hs := (condFst (bitPrefixJoint alpha k) u).sum_one
          rw [Fintype.sum_bool] at hs
          have h1m : 1 - (condFst (bitPrefixJoint alpha k) u).p false =
              (condFst (bitPrefixJoint alpha k) u).p true := by linarith
          unfold entropy2 PNP.Fortnow87EntropyCollisionBoundCore.binaryEntropy
          rw [Fintype.sum_bool, h1m, add_comm]
          have hc : ∀ b : Bool,
              -((condFst (bitPrefixJoint alpha k) u).p b *
                Real.logb 2 ((condFst (bitPrefixJoint alpha k) u).p b)) =
              if 0 < (condFst (bitPrefixJoint alpha k) u).p b then
                -(condFst (bitPrefixJoint alpha k) u).p b *
                  Real.logb 2 ((condFst (bitPrefixJoint alpha k) u).p b)
              else 0 := fun b => by
            rcases ((condFst (bitPrefixJoint alpha k) u).nonneg b).eq_or_lt with h0 | hpos
            · simp [← h0]
            · simp [hpos, neg_mul]
          rw [hc false, hc true]
        have ht_sub : (condFst (bitPrefixJoint alpha k) u).p true =
            1 - (condFst (bitPrefixJoint alpha k) u).p false := by
          have hs := (condFst (bitPrefixJoint alpha k) u).sum_one
          rw [Fintype.sum_bool] at hs
          linarith
        have hmin_div := min_eq_binEntropyInv_binEntropy
          ((condFst (bitPrefixJoint alpha k) u).nonneg false)
          ((condFst (bitPrefixJoint alpha k) u).le_one false)
        rw [← hbin, ← ht_sub, hf, ht] at hmin_div
        have hmul_div : alphak.p u *
            min ((∑ v, alpha.p (spliceVecEquiv k (u, false, v))) / alphak.p u)
                ((∑ v, alpha.p (spliceVecEquiv k (u, true, v))) / alphak.p u) =
            min (∑ v, alpha.p (spliceVecEquiv k (u, false, v)))
                (∑ v, alpha.p (spliceVecEquiv k (u, true, v))) := by
          have hl : alphak.p u * ((∑ v, alpha.p (spliceVecEquiv k (u, false, v))) / alphak.p u) =
              ∑ v, alpha.p (spliceVecEquiv k (u, false, v)) := mul_div_cancel₀ _ hu.ne'
          have hr : alphak.p u * ((∑ v, alpha.p (spliceVecEquiv k (u, true, v))) / alphak.p u) =
              ∑ v, alpha.p (spliceVecEquiv k (u, true, v)) := mul_div_cancel₀ _ hu.ne'
          rw [mul_min_of_nonneg _ _ hu.le, hl, hr]
        rw [← hmin_div, hmul_div]
      · have hu0 : alphak.p u = 0 := le_antisymm (not_lt.mp hu) (alphak.nonneg u)
        have hsum0 := prefixMarginal_p_eq_sum alpha k u
        have hf0 : ∑ v : Fin (n - 1 - k.1) → Bool, alpha.p (spliceVecEquiv k (u, false, v)) = 0 := by
          have hnn0 : 0 ≤ ∑ v : Fin (n - 1 - k.1) → Bool, alpha.p (spliceVecEquiv k (u, false, v)) :=
            Finset.sum_nonneg fun v _ => alpha.nonneg _
          have hnn1 : 0 ≤ ∑ v : Fin (n - 1 - k.1) → Bool, alpha.p (spliceVecEquiv k (u, true, v)) :=
            Finset.sum_nonneg fun v _ => alpha.nonneg _
          change alphak.p u = _ at hsum0
          linarith
        rw [hu0, hf0, zero_mul, min_eq_left]
        exact Finset.sum_nonneg fun v _ => alpha.nonneg _
    simp_rw [hmin_eq]
    have hmem : ∀ u ∈ (Finset.univ : Finset (Fin k.1 → Bool)),
        entropy2 (condFst (bitPrefixJoint alpha k) u) ∈ Set.Icc (0 : ℝ) 1 := fun u _ => by
      refine ⟨entropy2_nonneg _, ?_⟩
      have hcard := entropy2_le_logb2_card (condFst (bitPrefixJoint alpha k) u)
      simpa [Fintype.card_bool, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)] using hcard
    have hjensen := binEntropyInv_convexOn.map_sum_le
      (fun u _ => alphak.nonneg u) alphak.sum_one hmem
    simp only [smul_eq_mul] at hjensen
    have hcond_eq : ∑ u : Fin k.1 → Bool,
          alphak.p u * entropy2 (condFst (bitPrefixJoint alpha k) u) =
        condEntropy2 (bitPrefixJoint alpha k) := by
      dsimp only [alphak]
      rw [condEntropy2_eq_expect]
      simp_rw [sndMarginal_bitPrefixJoint]
    rwa [hcond_eq] at hjensen
  have h19 : binEntropyInv (∑ k : Fin n, beta.p k * condEntropy2 (bitPrefixJoint alpha k)) ≤
      ∑ k : Fin n, beta.p k * ∑ u : Fin k.1 → Bool,
        min (∑ v : Fin (n - 1 - k.1) → Bool, alpha.p (spliceVecEquiv k (u, false, v)))
            (∑ v : Fin (n - 1 - k.1) → Bool, alpha.p (spliceVecEquiv k (u, true, v))) := by
    have hmem : ∀ k ∈ (Finset.univ : Finset (Fin n)),
        condEntropy2 (bitPrefixJoint alpha k) ∈ Set.Icc (0 : ℝ) 1 := fun k _ => by
      refine ⟨condEntropy2_nonneg _, ?_⟩
      have h1 := condEntropy2_le_entropy2 (bitPrefixJoint alpha k)
      have h2 := entropy2_le_logb2_card (fstMarginal (bitPrefixJoint alpha k))
      simp only [Fintype.card_bool, Nat.cast_ofNat, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)] at h2
      linarith
    have hjensen := binEntropyInv_convexOn.map_sum_le
      (fun k _ => beta.nonneg k) beta.sum_one hmem
    simp only [smul_eq_mul] at hjensen
    refine le_trans hjensen (Finset.sum_le_sum fun k _ => ?_)
    exact mul_le_mul_of_nonneg_left (h18 k) (beta.nonneg k)
  -- Step 7: Replace `β` by `Unif([n])` using Claim 2.8 (`(20)-(21)`).
  have h21_arg : 1 - 2 * δ₃ - δ₅ ≤
      ∑ k : Fin n, beta.p k * condEntropy2 (bitPrefixJoint alpha k) := by
    have hchain := entropy2_chain_rule_bits alpha
    have hdiff : (1 / (n : ℝ)) * entropy2 alpha -
          ∑ k : Fin n, beta.p k * condEntropy2 (bitPrefixJoint alpha k) ≤ δ₅ := by
      rw [hchain, Finset.mul_sum, ← Finset.sum_sub_distrib]
      calc ∑ k : Fin n, ((1 / (n : ℝ)) * condEntropy2 (bitPrefixJoint alpha k) -
              beta.p k * condEntropy2 (bitPrefixJoint alpha k))
          = ∑ k : Fin n, ((n : ℝ)⁻¹ - beta.p k) * condEntropy2 (bitPrefixJoint alpha k) := by
            refine Finset.sum_congr rfl fun k _ => by ring
        _ ≤ ∑ k : Fin n, |(n : ℝ)⁻¹ - beta.p k| := by
            refine Finset.sum_le_sum fun k _ => ?_
            have h0 : 0 ≤ condEntropy2 (bitPrefixJoint alpha k) := condEntropy2_nonneg _
            have h1 : condEntropy2 (bitPrefixJoint alpha k) ≤ 1 := by
              have hle1 := condEntropy2_le_entropy2 (bitPrefixJoint alpha k)
              have hle2 := entropy2_le_logb2_card (fstMarginal (bitPrefixJoint alpha k))
              simp only [Fintype.card_bool, Nat.cast_ofNat,
                Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)] at hle2
              linarith
            calc ((n : ℝ)⁻¹ - beta.p k) * condEntropy2 (bitPrefixJoint alpha k)
                ≤ |(n : ℝ)⁻¹ - beta.p k| * condEntropy2 (bitPrefixJoint alpha k) :=
                  mul_le_mul_of_nonneg_right (le_abs_self _) h0
              _ ≤ |(n : ℝ)⁻¹ - beta.p k| * 1 := mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
              _ = |(n : ℝ)⁻¹ - beta.p k| := mul_one _
        _ = l1Dist beta (unifProbDist (Fin n)) := by
            unfold l1Dist unifProbDist
            simp only [Fintype.card_fin]
            refine Finset.sum_congr rfl fun k _ => abs_sub_comm _ _
        _ ≤ δ₅ := hclaim28
    have hdiv : 1 - 2 * δ₃ ≤ (1 / (n : ℝ)) * entropy2 alpha := by
      have hmul := mul_le_mul_of_nonneg_left hH_X (inv_nonneg.mpr hn_pos.le)
      have heq1 : (n : ℝ)⁻¹ * ((1 - 2 * δ₃) * (n : ℝ)) = 1 - 2 * δ₃ := by field_simp [hn_pos.ne']
      have heq2 : (n : ℝ)⁻¹ * entropy2 alpha = (1 / (n : ℝ)) * entropy2 alpha := by ring
      linarith
    exact le_trans (sub_le_sub_right hdiv δ₅) (sub_le_iff_le_add.mp hdiff |> fun h => by linarith)
  have hδ₅_le : δ₅ ≤ 1 / 10 := by
    have hlog2_le : Real.log 2 ≤ 1 := by
      have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      linarith
    have hrad : 4 * Real.log 2 * δ₄ ≤ 1 / 100 := by
      dsimp only [δ₄]; linarith
    calc δ₅ = Real.sqrt (4 * Real.log 2 * δ₄) := rfl
      _ ≤ Real.sqrt (1 / 100) := Real.sqrt_le_sqrt hrad
      _ = 1 / 10 := by
          rw [show (1 / 100 : ℝ) = (1 / 10 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have harg1_mem : 1 - 2 * δ₃ - δ₅ ∈ Set.Icc (0 : ℝ) 1 := by
    refine ⟨?_, ?_⟩
    · dsimp only [δ₃]; linarith [Real.sqrt_nonneg (4 * Real.log 2 * δ₄)]
    · dsimp only [δ₃]; linarith [Real.sqrt_nonneg (4 * Real.log 2 * δ₄)]
  have harg2_mem : (∑ k : Fin n, beta.p k * condEntropy2 (bitPrefixJoint alpha k)) ∈ Set.Icc (0 : ℝ) 1 := by
    refine ⟨Finset.sum_nonneg fun k _ => mul_nonneg (beta.nonneg k) (condEntropy2_nonneg _), ?_⟩
    calc ∑ k : Fin n, beta.p k * condEntropy2 (bitPrefixJoint alpha k)
        ≤ ∑ k : Fin n, beta.p k * 1 := by
          refine Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left ?_ (beta.nonneg k)
          have hle1 := condEntropy2_le_entropy2 (bitPrefixJoint alpha k)
          have hle2 := entropy2_le_logb2_card (fstMarginal (bitPrefixJoint alpha k))
          simp only [Fintype.card_bool, Nat.cast_ofNat,
            Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)] at hle2
          linarith
      _ = ∑ k : Fin n, beta.p k := by simp
      _ = 1 := beta.sum_one
  have hinv_le : binEntropyInv (1 - 2 * δ₃ - δ₅) ≤ ε + δ₅ :=
    (binEntropyInv_strictMonoOn.monotoneOn harg1_mem harg2_mem h21_arg).trans (h19.trans h17)
  have hleft_nn : 0 ≤ binEntropyInv (1 - 2 * δ₃ - δ₅) :=
    (binEntropyInv_spec harg1_mem.1 harg1_mem.2).1.1
  have hright_le : ε + δ₅ ≤ 1 / 9 := by linarith
  have hH_mono : PNP.LRT22EntropyAndInfoTheoryCore.binEntropy (binEntropyInv (1 - 2 * δ₃ - δ₅)) ≤
      PNP.LRT22EntropyAndInfoTheoryCore.binEntropy (1 / 9 : ℝ) :=
    le_trans (PNP.FJM14TwoStreamInfoLowerBoundsCore.binEntropy_mono_on_Icc hleft_nn hinv_le
        (by linarith))
      (PNP.FJM14TwoStreamInfoLowerBoundsCore.binEntropy_mono_on_Icc
        (le_trans hleft_nn hinv_le) hright_le (by norm_num))
  have hspec_eq := (binEntropyInv_spec harg1_mem.1 harg1_mem.2).2
  have hninth := PNP.FJM14TwoStreamInfoLowerBoundsCore.binEntropy_one_ninth_le
  dsimp only [δ₃] at hspec_eq hH_mono
  linarith

/-- Core private-coin `Theorem 2.3` under error `≤ 3 / (log₂ n)²`: any private-coin protocol `P`
for `AI_n` (`n ≥ 2 ^ 9600`) with `aiPrivDistErr P (aiUniformDist n) ≤ 3 / (log₂ n)²` satisfies
`icostAPriv P (aiEasyDist n) ≥ (1 / 160) * n` or `icostBPriv P (aiEasyDist n) ≥ 1 / 1600`. -/
theorem thm_2_3_ai_icost_tradeoff_priv_three {n : Nat} [NeZero n] (hn_ge : 2 ^ 9600 ≤ n)
    (P : TwoPartyPrivProto (Fin n → Bool) (BobView n) Bool)
    (herr : aiPrivDistErr P (aiUniformDist n) ≤ 3 / (Real.logb 2 n) ^ 2) :
    (1 / 160 : ℝ) * (n : ℝ) ≤ icostAPriv P (aiEasyDist n) ∨
      (1 / 1600 : ℝ) ≤ icostBPriv P (aiEasyDist n) := by
  by_contra hlt
  push Not at hlt
  rcases hlt with ⟨hA_lt, hB_lt⟩
  let ν := inducedTranscriptDist P (aiUniformDist n)
  let ν₀ := inducedTranscriptDist P (aiEasyDist n)
  have hν_le : ∀ t : Fin P.C → Bool, ν₀.p t ≤ 2 * ν.p t := fun t => by
    unfold ν₀ ν inducedTranscriptDist bindProbDist
    dsimp only
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun z _ => ?_
    have hmul : 2 * ((aiUniformDist n).p z * (P.transcriptDist z.1 (bobView z.1 z.2.1 z.2.2)).p t) =
        (2 * (aiUniformDist n).p z) * (P.transcriptDist z.1 (bobView z.1 z.2.1 z.2.2)).p t := by
      ring
    rw [hmul]
    exact mul_le_mul_of_nonneg_right (aiEasyDist_le_two_mul_aiUniformDist z)
      ((P.transcriptDist z.1 (bobView z.1 z.2.1 z.2.2)).nonneg t)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hL_ge : (9600 : ℝ) ≤ Real.logb 2 n := by
    have h1 : (2 ^ 9600 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_ge
    have hlog := Real.log_le_log (by positivity) h1
    have hdiv : Real.log ((2 : ℝ) ^ 9600) / Real.log 2 ≤ Real.log (n : ℝ) / Real.log 2 :=
      div_le_div_of_nonneg_right hlog hlog2_pos.le
    change Real.logb 2 ((2 : ℝ) ^ 9600) ≤ Real.logb 2 n at hdiv
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at hdiv
    simpa using hdiv
  let f : Fin 4 → (Fin P.C → Bool) → ℝ := fun i t =>
    match i with
    | ⟨0, _⟩ => if ht : 0 < ν₀.p t then
        ((n : ℝ) - 1) - condEntropy2 (projXKC (condPostTranscript P (aiEasyDist n) t ht)) else 0
    | ⟨1, _⟩ => if ht : 0 < ν₀.p t then
        Real.logb 2 n - condEntropy2 (projKCX (condPostTranscript P (aiEasyDist n) t ht)) else 0
    | ⟨2, _⟩ => if ht : 0 < ν.p t then
        probEvent (condPostTranscript P (aiUniformDist n) t ht)
          (fun z => P.out t ≠ aiFn z.1 z.2.1 z.2.2) else 0
    | ⟨3, _⟩ => if P.out t = true then 1 else 0
  have heasy_post : ∀ t (ht : 0 < ν₀.p t) x k c, x k ≠ c →
      (condPostTranscript P (aiEasyDist n) t ht).p (x, k, c) = 0 := fun t ht x k c hne => by
    simp [condPostTranscript, aiEasyDist, hne]
  have hf_nn : ∀ i t, 0 ≤ f i t := fun i t => by
    fin_cases i
    · dsimp only [f]
      split_ifs with ht
      · linarith [condEntropy2_projXKC_le_sub_one (condPostTranscript P (aiEasyDist n) t ht)
          (heasy_post t ht)]
      · exact le_rfl
    · dsimp only [f]
      split_ifs with ht
      · linarith [condEntropy2_projKCX_le_logb2 (condPostTranscript P (aiEasyDist n) t ht)
          (heasy_post t ht)]
      · exact le_rfl
    · dsimp only [f]
      split_ifs with ht
      · exact Finset.sum_nonneg fun z _ => by
          split_ifs <;> [exact (condPostTranscript _ _ t ht).nonneg z; exact le_rfl]
      · exact le_rfl
    · dsimp only [f]; split_ifs <;> norm_num
  let b : Fin 4 → ℝ := fun i =>
    match i with
    | ⟨0, _⟩ => (1 / 160 : ℝ) * (n : ℝ)
    | ⟨1, _⟩ => (1 / 1600 : ℝ)
    | ⟨2, _⟩ => 6 / (Real.logb 2 n) ^ 2
    | ⟨3, _⟩ => 6 / (Real.logb 2 n) ^ 2
  have hb_nn : ∀ i, 0 ≤ b i := fun i => by
    fin_cases i <;> dsimp only [b] <;> positivity
  have herr_sum_eq : aiPrivDistErr P (aiUniformDist n) =
      ∑ t : Fin P.C → Bool,
        if ht : 0 < ν.p t then
          ν.p t * probEvent (condPostTranscript P (aiUniformDist n) t ht)
            (fun z => P.out t ≠ aiFn z.1 z.2.1 z.2.2)
        else 0 := by
    unfold aiPrivDistErr expect probEvent
    dsimp only
    have hmul : ∀ z : (Fin n → Bool) × Fin n × Bool,
        (aiUniformDist n).p z * ∑ t : Fin P.C → Bool,
          (if P.out t ≠ aiFn z.1 z.2.1 z.2.2 then
            (P.transcriptDist z.1 (bobView z.1 z.2.1 z.2.2)).p t else 0) =
        ∑ t : Fin P.C → Bool,
          if P.out t ≠ aiFn z.1 z.2.1 z.2.2 then
            (aiUniformDist n).p z * (P.transcriptDist z.1 (bobView z.1 z.2.1 z.2.2)).p t else 0 :=
      fun z => by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun t _ => by split_ifs <;> simp
    simp_rw [hmul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    by_cases ht : 0 < ν.p t
    · simp only [ht, ↓reduceDIte]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ => ?_
      dsimp only [condPostTranscript]
      split_ifs
      · change _ = ν.p t * ((aiUniformDist n).p z *
            (P.transcriptDist z.1 (bobView z.1 z.2.1 z.2.2)).p t / ν.p t)
        field_simp [ht.ne']
      · simp
    · have ht0 : ν.p t = 0 := le_antisymm (not_lt.mp ht) (ν.nonneg t)
      simp only [ht, ↓reduceDIte]
      refine Finset.sum_eq_zero fun z _ => ?_
      have hle : (aiUniformDist n).p z * (P.transcriptDist z.1 (bobView z.1 z.2.1 z.2.2)).p t ≤ ν.p t := by
        unfold ν inducedTranscriptDist bindProbDist; dsimp only
        exact Finset.single_le_sum (fun w _ => mul_nonneg ((aiUniformDist n).nonneg w)
          ((P.transcriptDist w.1 (bobView w.1 w.2.1 w.2.2)).nonneg t)) (Finset.mem_univ z)
      have hz0 : (aiUniformDist n).p z * (P.transcriptDist z.1 (bobView z.1 z.2.1 z.2.2)).p t = 0 :=
        le_antisymm (ht0 ▸ hle) (mul_nonneg ((aiUniformDist n).nonneg z)
          ((P.transcriptDist z.1 (bobView z.1 z.2.1 z.2.2)).nonneg t))
      split_ifs <;> simp [hz0]
  have herr_easy_eq : aiPrivDistErr P (aiEasyDist n) =
      ∑ t : Fin P.C → Bool, ν₀.p t * if P.out t = true then (1 : ℝ) else 0 := by
    unfold aiPrivDistErr expect probEvent ν₀ inducedTranscriptDist bindProbDist
    dsimp only
    have hmul : ∀ z : (Fin n → Bool) × Fin n × Bool,
        (aiEasyDist n).p z * ∑ t : Fin P.C → Bool,
          (if P.out t ≠ aiFn z.1 z.2.1 z.2.2 then
            (P.transcriptDist z.1 (bobView z.1 z.2.1 z.2.2)).p t else 0) =
        ∑ t : Fin P.C → Bool,
          (aiEasyDist n).p z * (P.transcriptDist z.1 (bobView z.1 z.2.1 z.2.2)).p t *
            if P.out t = true then (1 : ℝ) else 0 := fun z => by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      rcases z with ⟨x, k, c⟩
      by_cases heq : x k = c
      · have hai : aiFn x k c = false := by simp [aiFn, heq]
        rw [hai]
        cases P.out t <;> simp
      · have ha0 : (aiEasyDist n).p (x, k, c) = 0 := by simp [aiEasyDist, heq]
        simp [ha0]
    simp_rw [hmul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [← Finset.sum_mul]
  have herr_easy_le : aiPrivDistErr P (aiEasyDist n) ≤ 2 * aiPrivDistErr P (aiUniformDist n) := by
    unfold aiPrivDistErr expect
    dsimp only
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun z _ => ?_
    have hmul : 2 * ((aiUniformDist n).p z * probEvent (P.transcriptDist z.1 (bobView z.1 z.2.1 z.2.2))
        (fun t => P.out t ≠ aiFn z.1 z.2.1 z.2.2)) =
        (2 * (aiUniformDist n).p z) * probEvent (P.transcriptDist z.1 (bobView z.1 z.2.1 z.2.2))
          (fun t => P.out t ≠ aiFn z.1 z.2.1 z.2.2) := by ring
    rw [hmul]
    refine mul_le_mul_of_nonneg_right (aiEasyDist_le_two_mul_aiUniformDist z) ?_
    exact Finset.sum_nonneg fun t _ => by
      split_ifs <;> [exact (P.transcriptDist _ _).nonneg t; exact le_rfl]
  have hexp : ∀ i, expect ν₀ (f i) ≤ b i := fun i => by
    fin_cases i
    · have hEq := icostAPriv_aiEasyDist_eq P
      have he : expect ν₀ (f 0) = icostAPriv P (aiEasyDist n) := by
        rw [hEq]
        unfold expect
        have hterm : ∀ t : Fin P.C → Bool,
            ν₀.p t * f 0 t =
              ν₀.p t * ((n : ℝ) - 1) -
              (if ht : 0 < ν₀.p t then
                ν₀.p t * condEntropy2 (projXKC (condPostTranscript P (aiEasyDist n) t ht))
              else 0) := fun t => by
          dsimp only [f]
          split_ifs with ht
          · ring
          · have ht0 : ν₀.p t = 0 := le_antisymm (not_lt.mp ht) (ν₀.nonneg t)
            simp [ht0]
        simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.sum_mul, ν₀.sum_one, one_mul]
        dsimp only [ν₀]
      rw [he]
      exact hA_lt.le
    · have hEq := icostBPriv_aiEasyDist_eq P
      have he : expect ν₀ (f 1) = icostBPriv P (aiEasyDist n) := by
        rw [hEq]
        unfold expect
        have hterm : ∀ t : Fin P.C → Bool,
            ν₀.p t * f 1 t =
              ν₀.p t * Real.logb 2 n -
              (if ht : 0 < ν₀.p t then
                ν₀.p t * condEntropy2 (projKCX (condPostTranscript P (aiEasyDist n) t ht))
              else 0) := fun t => by
          dsimp only [f]
          split_ifs with ht
          · ring
          · have ht0 : ν₀.p t = 0 := le_antisymm (not_lt.mp ht) (ν₀.nonneg t)
            simp [ht0]
        simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.sum_mul, ν₀.sum_one, one_mul]
        dsimp only [ν₀]
      rw [he]
      exact hB_lt.le
    · unfold expect
      dsimp only [b]
      calc ∑ t : Fin P.C → Bool, ν₀.p t * f 2 t
          ≤ ∑ t : Fin P.C → Bool, (2 * ν.p t) * f 2 t := by
            refine Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_right (hν_le t) (hf_nn 2 t)
        _ = 2 * ∑ t : Fin P.C → Bool, ν.p t * f 2 t := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun t _ => by ring
        _ = 2 * aiPrivDistErr P (aiUniformDist n) := by
            congr 1
            rw [herr_sum_eq]
            refine Finset.sum_congr rfl fun t _ => ?_
            dsimp only [f]
            split_ifs with ht <;> simp
        _ ≤ 2 * (3 / (Real.logb 2 n) ^ 2) := by linarith
        _ = 6 / (Real.logb 2 n) ^ 2 := by ring
    · unfold expect
      dsimp only [b]
      rw [← herr_easy_eq]
      have h2x : 2 * aiPrivDistErr P (aiUniformDist n) ≤ 6 / (Real.logb 2 n) ^ 2 :=
        calc 2 * aiPrivDistErr P (aiUniformDist n)
            ≤ 2 * (3 / (Real.logb 2 n) ^ 2) := mul_le_mul_of_nonneg_left herr (by norm_num)
          _ = 6 / (Real.logb 2 n) ^ 2 := by ring
      exact le_trans herr_easy_le h2x
  obtain ⟨t₀, ht₀, hbound⟩ := lem_2_2_multi_expect ν₀ (by norm_num) f hf_nn b hb_nn hexp
  have ht_pos : 0 < ν.p t₀ := by
    have h := hν_le t₀
    linarith
  have hf3 : f ⟨3, by norm_num⟩ t₀ ≤ (4 : ℝ) * (6 / (Real.logb 2 n) ^ 2) := by
    simpa [b] using hbound ⟨3, by norm_num⟩
  have hf2 : f ⟨2, by norm_num⟩ t₀ ≤ (4 : ℝ) * (6 / (Real.logb 2 n) ^ 2) := by
    simpa [b] using hbound ⟨2, by norm_num⟩
  have hf0 : f ⟨0, by norm_num⟩ t₀ ≤ (4 : ℝ) * ((1 / 160 : ℝ) * (n : ℝ)) := by
    simpa [b] using hbound ⟨0, by norm_num⟩
  have hf1 : f ⟨1, by norm_num⟩ t₀ ≤ (4 : ℝ) * (1 / 1600 : ℝ) := by
    simpa [b] using hbound ⟨1, by norm_num⟩
  have hout : P.out t₀ = false := by
    by_contra htrue
    have ht_eq : P.out t₀ = true := Bool.eq_true_of_not_eq_false htrue
    have hval : f ⟨3, by norm_num⟩ t₀ = 1 := by simp [f, ht_eq]
    have hden : (9600 : ℝ) ^ 2 ≤ (Real.logb 2 n) ^ 2 := by nlinarith
    have h2 : 4 * (6 / (Real.logb 2 n) ^ 2) ≤ 4 * (6 / (9600 : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by norm_num) (by positivity) hden)
        (by norm_num)
    rw [hval] at hf3
    linarith
  let ρ := condPostTranscript P (aiUniformDist n) t₀ ht_pos
  have herr_ρ : probEvent ρ (fun z => z.1 z.2.1 ≠ z.2.2) ≤ 24 / (Real.logb 2 n) ^ 2 := by
    have heq : probEvent ρ (fun z => z.1 z.2.1 ≠ z.2.2) = f ⟨2, by norm_num⟩ t₀ := by
      dsimp only [f, ρ]
      simp only [ht_pos, ↓reduceDIte]
      unfold probEvent
      refine Finset.sum_congr rfl fun ⟨x, k, c⟩ _ => ?_
      have hiff : P.out t₀ ≠ aiFn x k c ↔ x k ≠ c := by simp [hout, aiFn]
      simp [hiff]
    rw [heq]
    rw [show (4 : ℝ) * (6 / (Real.logb 2 n) ^ 2) = 24 / (Real.logb 2 n) ^ 2 by ring] at hf2
    exact hf2
  have hp_easy_pos : 0 < probEvent ρ (fun z => z.1 z.2.1 = z.2.2) := by
    have hsum : probEvent ρ (fun z => z.1 z.2.1 = z.2.2) +
        probEvent ρ (fun z => z.1 z.2.1 ≠ z.2.2) = 1 := by
      unfold probEvent
      rw [← Finset.sum_add_distrib]
      have hterm : ∀ z : (Fin n → Bool) × Fin n × Bool,
          (if z.1 z.2.1 = z.2.2 then ρ.p z else 0) +
          (if z.1 z.2.1 ≠ z.2.2 then ρ.p z else 0) = ρ.p z := fun z => by
        by_cases hz : z.1 z.2.1 = z.2.2 <;> simp [hz]
      simp_rw [hterm]
      exact ρ.sum_one
    have hden : (9600 : ℝ) ^ 2 ≤ (Real.logb 2 n) ^ 2 := by nlinarith
    have h2 : 24 / (Real.logb 2 n) ^ 2 ≤ 24 / (9600 : ℝ) ^ 2 :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) hden
    linarith
  have hρ₀ : condOnPred ρ (fun z => z.1 z.2.1 = z.2.2) hp_easy_pos =
      condPostTranscript P (aiEasyDist n) t₀ ht₀ :=
    condOnPred_condPostTranscript_eq P t₀ ht₀ ht_pos hp_easy_pos
  have hHX_ρ₀ : (1 - (1 / 20 : ℝ)) * (n : ℝ) ≤
      condEntropy2 (projXKC (condOnPred ρ (fun z => z.1 z.2.1 = z.2.2) hp_easy_pos)) := by
    rw [hρ₀]
    dsimp only [f] at hf0
    simp only [ht₀, ↓reduceDIte] at hf0
    have hn40 : (40 : ℝ) ≤ (n : ℝ) := by
      by_contra hlt
      push Not at hlt
      have h64 : (n : ℝ) ≤ (2 : ℝ) ^ 6 := by linarith
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
      have hlog : Real.logb 2 n ≤ 6 := by
        calc Real.logb 2 n = Real.log n / Real.log 2 := rfl
          _ ≤ Real.log ((2 : ℝ) ^ 6) / Real.log 2 :=
              div_le_div_of_nonneg_right (Real.log_le_log hn_pos h64) hlog2_pos.le
          _ = 6 := by
              rw [← Real.logb, Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
              norm_num
      linarith
    linarith
  have hHK_ρ₀ : Real.logb 2 n - (1 / 400 : ℝ) ≤
      condEntropy2 (projKCX (condOnPred ρ (fun z => z.1 z.2.1 = z.2.2) hp_easy_pos)) := by
    rw [hρ₀]
    dsimp only [f] at hf1
    simp only [ht₀, ↓reduceDIte] at hf1
    linarith
  obtain ⟨pA, pB, hpA, hpB, hrect⟩ := lem_2_5_shared_prefix_rect P t₀ ht_pos
  exact lem_2_6_fat_transcript hn_ge ρ pA pB hpA hpB hrect hp_easy_pos hHX_ρ₀ hHK_ρ₀ herr_ρ

/-- **CCK10 Theorem 2.3 (Private-Coin `AI_n` Information Cost Tradeoff):**
Every private-coin protocol `P` solving `AI_n` (`n ≥ 2 ^ 9600`) with distributional error at most
`1 / (log₂ n)²` under `μ` satisfies `icost^A_{μ₀}(P) ≥ (1 / 480) · n` or
`icost^B_{μ₀}(P) ≥ 1 / 4800`. -/
theorem thm_2_3_ai_icost_tradeoff {n : Nat} [NeZero n] (hn_ge : 2 ^ 9600 ≤ n)
    (P : TwoPartyPrivProto (Fin n → Bool) (BobView n) Bool)
    (herr : aiPrivDistErr P (aiUniformDist n) ≤ 1 / (Real.logb 2 n) ^ 2) :
    (1 / 480 : ℝ) * (n : ℝ) ≤ icostAPriv P (aiEasyDist n) ∨
      (1 / 4800 : ℝ) ≤ icostBPriv P (aiEasyDist n) := by
  have herr3 : aiPrivDistErr P (aiUniformDist n) ≤ 3 / (Real.logb 2 n) ^ 2 :=
    le_trans herr (div_le_div_of_nonneg_right (by norm_num) (sq_nonneg _))
  rcases thm_2_3_ai_icost_tradeoff_priv_three hn_ge P herr3 with hA | hB
  · exact Or.inl (le_trans (mul_le_mul_of_nonneg_right (by norm_num) (Nat.cast_nonneg n)) hA)
  · exact Or.inr (le_trans (by norm_num) hB)

/-- **CCK10 Theorem 2.3 (Public-Coin `AI_n` Information Cost Tradeoff):**
Every public-coin protocol `P` solving `AI_n` (`n ≥ 2 ^ 9600`) with distributional error at most
`1 / (log₂ n)²` under `μ` satisfies `icost^A_{μ₀}(P) ≥ (1 / 480) · n` or
`icost^B_{μ₀}(P) ≥ 1 / 4800`. -/
theorem thm_2_3_ai_icost_tradeoff_pub {n : Nat} [NeZero n] (hn_ge : 2 ^ 9600 ≤ n)
    (P : TwoPartyPubProto (Fin n → Bool) (BobView n) Bool)
    (herr : aiPubDistErr P (aiUniformDist n) ≤ 1 / (Real.logb 2 n) ^ 2) :
    (1 / 480 : ℝ) * (n : ℝ) ≤ icostAPub P (aiEasyDist n) ∨
      (1 / 4800 : ℝ) ≤ icostBPub P (aiEasyDist n) := by
  by_contra hlt
  push Not at hlt
  rcases hlt with ⟨hA_lt, hB_lt⟩
  let f : Fin 3 → P.PubCoin → ℝ := fun i r =>
    match i with
    | ⟨0, _⟩ => icostAPriv (P.priv r) (aiEasyDist n)
    | ⟨1, _⟩ => icostBPriv (P.priv r) (aiEasyDist n)
    | ⟨2, _⟩ => aiPrivDistErr (P.priv r) (aiUniformDist n)
  have hf_nn : ∀ i r, 0 ≤ f i r := fun i r => by
    fin_cases i
    · unfold f icostAPriv condMutualInfo2
      exact Finset.sum_nonneg fun kc _ => mul_nonneg ((sndMarginal _).nonneg kc) (mutualInfo2_nonneg _)
    · unfold f icostBPriv condMutualInfo2
      exact Finset.sum_nonneg fun x _ => mul_nonneg ((sndMarginal _).nonneg x) (mutualInfo2_nonneg _)
    · unfold f aiPrivDistErr expect probEvent
      exact Finset.sum_nonneg fun z _ => mul_nonneg ((aiUniformDist n).nonneg z)
        (Finset.sum_nonneg fun t _ => by split_ifs <;> [exact ((P.priv r).transcriptDist _ _).nonneg t; exact le_rfl])
  let b : Fin 3 → ℝ := fun i =>
    match i with
    | ⟨0, _⟩ => icostAPub P (aiEasyDist n)
    | ⟨1, _⟩ => icostBPub P (aiEasyDist n)
    | ⟨2, _⟩ => 1 / (Real.logb 2 n) ^ 2
  have hb_nn : ∀ i, 0 ≤ b i := fun i => by
    fin_cases i
    · exact Finset.sum_nonneg fun r _ => mul_nonneg (P.pubDist.nonneg r)
        (Finset.sum_nonneg fun kc _ => mul_nonneg ((sndMarginal _).nonneg kc) (mutualInfo2_nonneg _))
    · exact Finset.sum_nonneg fun r _ => mul_nonneg (P.pubDist.nonneg r)
        (Finset.sum_nonneg fun x _ => mul_nonneg ((sndMarginal _).nonneg x) (mutualInfo2_nonneg _))
    · dsimp only [b]; positivity
  have hexp : ∀ i, expect P.pubDist (f i) ≤ b i := fun i => by
    fin_cases i
    · exact le_rfl
    · exact le_rfl
    · exact herr
  obtain ⟨r₀, _, hbound⟩ := lem_2_2_multi_expect P.pubDist (by norm_num) f hf_nn b hb_nn hexp
  have hA_r : icostAPriv (P.priv r₀) (aiEasyDist n) ≤ (3 : ℝ) * icostAPub P (aiEasyDist n) := by
    simpa [f, b] using hbound ⟨0, by norm_num⟩
  have hB_r : icostBPriv (P.priv r₀) (aiEasyDist n) ≤ (3 : ℝ) * icostBPub P (aiEasyDist n) := by
    simpa [f, b] using hbound ⟨1, by norm_num⟩
  have hE_r : aiPrivDistErr (P.priv r₀) (aiUniformDist n) ≤
      (3 : ℝ) * (1 / (Real.logb 2 n) ^ 2) := by
    simpa [f, b] using hbound ⟨2, by norm_num⟩
  have herr_r : aiPrivDistErr (P.priv r₀) (aiUniformDist n) ≤ 3 / (Real.logb 2 n) ^ 2 := by
    rw [mul_one_div] at hE_r
    exact hE_r
  rcases thm_2_3_ai_icost_tradeoff_priv_three hn_ge (P.priv r₀) herr_r with hA | hB
  · linarith
  · linarith

/-- Worst-case-error corollary of `Theorem 2.3` for public-coin protocols. -/
theorem thm_2_3_ai_icost_tradeoff_pub_worstCase {n : Nat} [NeZero n] (hn_ge : 2 ^ 9600 ≤ n)
    (P : TwoPartyPubProto (Fin n → Bool) (BobView n) Bool)
    (hwc : ∀ x k c,
      ∑ r : P.PubCoin, P.pubDist.p r *
        probEvent ((P.priv r).transcriptDist x (bobView x k c))
          (fun t => (P.priv r).out t ≠ aiFn x k c) ≤ 1 / (Real.logb 2 n) ^ 2) :
    (1 / 480 : ℝ) * (n : ℝ) ≤ icostAPub P (aiEasyDist n) ∨
      (1 / 4800 : ℝ) ≤ icostBPub P (aiEasyDist n) :=
  thm_2_3_ai_icost_tradeoff_pub hn_ge P (aiPubDistErr_le_of_worstCase P hwc (aiUniformDist n))

end InverseBinaryEntropyAndFatTranscript




