/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Cast.Defs
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import PNP.HardnessVsRandomnessNW
import PNP.NisanZuckermanExtractorCore
import PNP.SpaceBoundedPRGNisanZuckermanAtlas
import PNP.BISRandomGraphIndSetConcentration
import PNP.RandomKCNFExpansionConcentrationCore
import PNP.IK10MomentMethodChernoffCore
import PNP.IK10ReadOnceKWiseConcentrationCore
import PNP.IK10ConstructiveConcentrationTheorem

/-!
# Constructive Concentration Bounds (`Impagliazzo–Kabanets 2010`) Capstone Atlas

This capstone module unifies the 4-module formalization of Russell Impagliazzo and Valentine
Kabanets (*"Constructive Proofs of Concentration Bounds"*, *APPROX/RANDOM 2010*, LNCS 6302,
pp. 617–631, `doi:10.1007/978-3-642-15369-3_46`) across:

- `PNP.IK10MomentMethodChernoffCore`: finite real probability spaces `ProbDist`, randomized
  `k`-subset and Bernoulli-coin subset-product tests, exact binomial-subset tail bounds, full
  multiplicative KL-divergence Chernoff–Hoeffding, Pinsker quadratic Hoeffding, multiplicative
  `exp(-ε² δ n / 3)` Chernoff, and symmetric lower-tail / two-sided Hoeffding bounds;
- `PNP.IK10ReadOnceKWiseConcentrationCore`: `k`-wise and `(k, ε)`-almost `k`-wise independence,
  `ε`-biased Fourier-to-subset-product reduction, `2^(-Ω(k))` tail bounds, derandomized
  `ε`-biased concentration, negative correlation, and exact hypergeometric sampling without
  replacement via falling-factorial subset products;
- `PNP.IK10ConstructiveConcentrationTheorem`: computable rational `k`-subset pessimistic estimator
  and greedy deterministic rounding (`ik10DetRound`), general-distribution conditional-expectation
  rounding (`ik10Dist_constructive_good_point`), read-once/threshold fooling and expander-walk
  unification, explicit `ZMod p` degree-`< k` polynomial `k`-wise witness (`polyInd`), and the
  Hadamard pairwise-independence sharpness witness (`pairwise_indep_sharpness_witness`).

It further builds explicit verified bridges into five published repository modules:

1. **Bridge 1 — Nisan–Wigderson Method of Conditional Expectations (`PNP.HardnessVsRandomnessNW`):**
   Unifies `IK10ConstructiveConcentrationTheorem.ik10DetRound_good` (exact `k`-subset pessimistic
   estimator rounding) with `HardnessVsRandomnessNW.condExpSearchB2_spec` (CAPP-estimator
   conditional-expectation search over `B2Circuit`), and proves an exact `acceptCount`-to-`probEvent`
   bridge (`probEvent_unif_eq_acceptCount_div_pow`) connecting the uniform Boolean distribution on
   `Fin n → Bool` to `HardnessVsRandomnessNW.acceptCount`.
2. **Bridge 2 — Nisan–Zuckerman `k`-Wise Polynomial Hashing (`PNP.NisanZuckermanExtractorCore`):**
   Lifts `NisanZuckermanExtractorCore.polyEvalZMod` and `kWisePolyHash_uniform_on_tuples` directly
   into `IK10ConstructiveConcentrationTheorem.polyInd_kWiseIndepBool` and compares the IK10
   binomial-subset tail bound (`ik10_polyZMod_tail_bound`, `ik10_polyZMod_exp_two_tail`) alongside
   `NisanZuckermanExtractorCore.kWise_zero_prob_le` (`2r`-th central moment zero-hit bound).
3. **Bridge 3 — Space-Bounded PRGs & Read-Once Branching Programs
   (`PNP.SpaceBoundedPRGNisanZuckermanAtlas`):**
   Proves `robp_threshold_fooling_bridge`: any ROBP-fooling generator `G` that fools a threshold
   ROBP `M` (counting `hitCount ≥ m` in width `m + 1 ≤ W`) directly transfers the exact IK10
   uniform Chernoff–Hoeffding tail bound `exp(-2 (γ - 1/2)² n)` to `G`'s pseudorandom output up
   to additive error `ε`, and instantiates this directly with Nisan–Zuckerman's `nzPRG c S` from
   `SpaceBoundedPRGNisanZuckermanAtlas`.
4. **Bridge 4 — Random-Graph & Random-`k`-CNF Concentration
   (`PNP.BISRandomGraphIndSetConcentration`, `PNP.RandomKCNFExpansionConcentrationCore`):**
   Translates the finite counting inequalities of `goodBISRandomGraphs_exp_whp` (BIS 2007 random
   graphs) and `goodRandomKCNF_simultaneous_whp` (CS/BSW random `k`-CNFs) into `ProbDist` event
   probability bounds (`bis_good_graphs_probEvent_compl_le`, `random_kcnf_good_probEvent_compl_le`)
   and unites them with the IK10 subset-product / hypergeometric / `k`-wise concentration pillars.

## Scope & Honest Limitations

- **Exact Distribution Models:** All probability theorems operate on finite sample spaces
  `[Fintype Ω]` with exact `ℝ`-valued `ProbDist Ω` (and computable `ℚ`-valued pessimistic estimator
  `ik10PessEst` / `ik10DetRound`), covering Boolean indicator families `X : Fin n → Ω → Bool`.
- **Concrete Witnesses:** Non-vacuity and constructive derandomization are witnessed unconditionally
  by degree-`< k` polynomials over any prime field `ZMod p` (`polyInd`, seed size `p^k`), ordered
  hypergeometric sampling without replacement (`HypergeomSample N n`), and the `2`-wise independent
  Hadamard sharpness family (`hadamardPairwiseInd r`, `n = 2^r - 1`, `r ≥ 3`).
- **Out of Scope:** Continuous or non-Boolean real-valued martingales (Azuma–Hoeffding /
  McDiarmid), measure-theoretic infinite probability spaces, and the subsequent
  Kabanets–Impagliazzo (*CCC 2014*) Fourier-shrinkage / decision-tree extensions are intentionally
  outside the scope of this 4-module formalization.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.ConstructiveConcentrationIK10Atlas

open scoped BigOperators
open PNP.IK10MomentMethodChernoffCore
open PNP.IK10ReadOnceKWiseConcentrationCore
open PNP.IK10ConstructiveConcentrationTheorem

attribute [local instance 2000] Fintype.decidablePiFintype

/-! ## Section 1: Bridges to Published Repository Modules -/

section Bridges

/-- **Bridge 1 (`probEvent_unif_eq_acceptCount_div_pow`):**
Exact identity linking `IK10MomentMethodChernoffCore.probEvent` under `unifProbDist (Fin n → Bool)`
to `HardnessVsRandomnessNW.acceptCount n P / 2^n`. -/
theorem probEvent_unif_eq_acceptCount_div_pow (n : Nat) (P : (Fin n → Bool) → Bool) :
    probEvent (unifProbDist (Fin n → Bool)) (fun v => P v = true) =
      (HardnessVsRandomnessNW.acceptCount n P : ℝ) / (2 : ℝ) ^ n := by
  unfold probEvent unifProbDist HardnessVsRandomnessNW.acceptCount
  dsimp only
  have hcard_univ : (Fintype.card (Fin n → Bool) : ℝ) = (2 : ℝ) ^ n := by
    simp [Fintype.card_pi]
  rw [hcard_univ]
  have hlen : ((HardnessVsRandomnessNW.allFinVecs n).filter P).length =
      ((Finset.univ : Finset (Fin n → Bool)).filter (fun v => P v = true)).card := by
    have hnd : ((HardnessVsRandomnessNW.allFinVecs n).filter P).Nodup :=
      (HardnessVsRandomnessNW.allFinVecs_nodup n).filter P
    rw [← List.toFinset_card_of_nodup hnd]
    congr 1
    ext v
    simp [HardnessVsRandomnessNW.mem_allFinVecs]
  rw [hlen, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]

/-- **Bridge 1b (`ik10_and_nw_condExp_bridge`):**
Unifies the two constructive Method-of-Conditional-Expectations engines in the repository:
1. IK10's exact `k`-subset pessimistic estimator rounding (`ik10DetRound_good`) producing a
   low-weight point `hitCount x* < m`, and
2. Nisan–Wigderson's CAPP-estimator conditional-expectation search (`condExpSearchB2_spec`)
   producing a satisfying input for any `B2Circuit` with sufficiently large `acceptCount`. -/
theorem ik10_and_nw_condExp_bridge :
    (∀ {n k m : Nat} (q : Fin n → ℚ) {δ : ℚ},
      k ≤ m → δ ≤ 1 → (∀ i, 0 ≤ q i ∧ q i ≤ δ) →
      ((Nat.choose n k : ℚ) / (Nat.choose m k : ℚ)) * δ ^ k < 1 →
      hitCount (fun i (v : Fin n → Bool) => v i) (ik10DetRound k m q) < m) ∧
    (∀ {s scale invErr : Nat} {est : NearMaxCircuitAndLinearBounds.B2Circuit → Nat},
      HardnessVsRandomnessNW.IsCAPPEstimatorB2 s scale invErr est →
      ∀ (N : Nat) (C : NearMaxCircuitAndLinearBounds.B2Circuit),
        C.WellFormed → C.varCount = N → C.size ≤ s →
        2 * N * 2 ^ N <
          HardnessVsRandomnessNW.acceptCount N (HardnessVsRandomnessNW.evalB2Fin C) * invErr →
        C.eval (HardnessVsRandomnessNW.condExpSearchB2 est N C) = true) :=
  ⟨fun {_ k m} q {_} hkm hδ1 hq hcrit => ik10_constructive_good_point_of_kSubset k m hkm q hδ1 hq hcrit,
   fun hEst => HardnessVsRandomnessNW.condExpSearchB2_spec hEst⟩

/-- **Bridge 2 (`ik10_and_nz_kWise_polynomial_bridge`):**
Unites `NisanZuckermanExtractorCore.polyEvalZMod` (`2r`-th moment zero-hit concentration
`kWise_zero_prob_le`) with the IK10 `k`-subset-product concentration theorem over `ZMod p`
(`polyInd_kWiseIndepBool`, `ik10_polyZMod_tail_bound`, and `ik10_polyZMod_exp_two_tail`). -/
theorem ik10_and_nz_kWise_polynomial_bridge {p k n m : Nat} [Fact p.Prime]
    (hk : 1 ≤ k) (hnp : n ≤ p) (hkm : k ≤ m) (hmn : m ≤ n) (B : ZMod p → Bool) :
    KWiseIndepBool (unifProbDist (Fin k → ZMod p)) (polyInd (k := k) (n := n) B) k ∧
    probEvent (unifProbDist (Fin k → ZMod p))
        (fun a => m ≤ hitCount (polyInd (k := k) (n := n) B) a) ≤
      ((Nat.choose n k : ℝ) / (Nat.choose m k : ℝ)) * (zmodDensity B) ^ k ∧
    (2 * (n : ℝ) * zmodDensity B + (k : ℝ) ≤ (m : ℝ) →
      probEvent (unifProbDist (Fin k → ZMod p))
          (fun a => m ≤ hitCount (polyInd (k := k) (n := n) B) a) ≤ ((1 : ℝ) / 2) ^ k) ∧
    (∀ {r : Nat}, 1 ≤ r → 1 ≤ n →
      let μ : ℚ :=
        NisanZuckermanExtractorCore.probEvent (NisanZuckermanExtractorCore.unifDist (ZMod p)) B
      0 < μ →
      NisanZuckermanExtractorCore.probEvent
        (NisanZuckermanExtractorCore.unifDist (Fin (2 * r) → ZMod p))
        (fun a => decide (∀ u : Fin n,
          B (NisanZuckermanExtractorCore.polyEvalZMod a (u.1 : ZMod p)) = false)) ≤
        ((n : ℚ) ^ r * (r : ℚ) ^ (2 * r)) / ((n : ℚ) * μ) ^ (2 * r)) :=
  ⟨polyInd_kWiseIndepBool hnp B,
   ik10_polyZMod_tail_bound hk hnp hkm B,
   fun hgap => ik10_polyZMod_exp_two_tail hk hnp hmn B hgap,
   fun hr hn1 hμ => NisanZuckermanExtractorCore.kWise_zero_prob_le hr hnp hn1 B hμ⟩

/-- Exact independent-coordinate subset-product identity for the uniform distribution on
`Fin n → Bool`: every `S ⊆ Fin n` satisfies `𝔼[∏_{i ∈ S} v_i] = (1/2)^|S|`. -/
theorem unifBool_hasAllSubsetProdBound (n : Nat) :
    HasAllSubsetProdBound (unifProbDist (Fin n → Bool)) (fun i (v : Fin n → Bool) => v i)
      ((1 : ℝ) / 2) := by
  intro S
  rw [expect_subsetProd_eq_prob]
  unfold probEvent unifProbDist
  dsimp only
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hcard_tot : (Fintype.card (Fin n → Bool) : ℝ) = (2 : ℝ) ^ n := by
    simp [Fintype.card_pi]
  have hcard_flt :
      ((Finset.univ : Finset (Fin n → Bool)).filter (fun v => ∀ i ∈ S, v i = true)).card =
        2 ^ (n - S.card) := by
    let comp : Finset (Fin n) := Finset.univ \ S
    have hcomp_card : comp.card = n - S.card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, Fintype.card_fin]
    have hbij :
        ((Finset.univ : Finset (Fin n → Bool)).filter (fun v => ∀ i ∈ S, v i = true)).card =
          Fintype.card (comp → Bool) := by
      rw [← Fintype.card_coe]
      refine Fintype.card_congr
        { toFun := fun v j => v.1 j.1
          invFun := fun g => ⟨fun i => if hi : i ∈ S then true else g ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i hi => by simp [hi]⟩⟩
          left_inv := fun ⟨v, hv⟩ => by
            apply Subtype.ext
            funext i
            by_cases hi : i ∈ S
            · have hvt : v i = true := (Finset.mem_filter.mp hv).2 i hi
              simp [hi, hvt]
            · simp [hi]
          right_inv := fun g => by
            funext ⟨i, hi⟩
            have hni : i ∉ S := (Finset.mem_sdiff.mp hi).2
            simp [hni] }
    rw [hbij, Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_coe, hcomp_card]
    simp
  rw [hcard_tot, hcard_flt]
  have hS_le : S.card ≤ n := by
    calc
      S.card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ S
      _ = n := by simp
  have hpow_split : (2 : ℝ) ^ n = (2 : ℝ) ^ S.card * (2 : ℝ) ^ (n - S.card) := by
    rw [← pow_add, Nat.add_sub_of_le hS_le]
  rw [hpow_split, one_div, inv_pow]
  have h2ne : (2 : ℝ) ^ (n - S.card) ≠ 0 := by positivity
  have h2sne : (2 : ℝ) ^ S.card ≠ 0 := by positivity
  have heq : ((2 ^ (n - S.card) : Nat) : ℝ) * ((2 : ℝ) ^ S.card * (2 : ℝ) ^ (n - S.card))⁻¹ =
      ((2 : ℝ) ^ S.card)⁻¹ := by
    push_cast
    field_simp [h2ne, h2sne]
  exact le_of_eq heq

/-- **Bridge 3 (`robp_threshold_fooling_bridge`):**
Connects `NisanZuckermanBlockSourcePRG.robpFools` (and therefore `nzPRG c S` from
`SpaceBoundedPRGNisanZuckermanAtlas`) to the IK10 Hoeffding concentration bound:
if a generator `G : Seed → (Fin n → Bool)` fools width-`W` ROBPs with error `ε` and `M : ROBP W n`
computes the threshold event `γ * n ≤ hitCount v` (`1/2 ≤ γ ≤ 1`), then under `G`'s pseudorandom
distribution the threshold probability is at most `exp(-2 * (γ - 1/2)^2 * n) + ε`. -/
theorem robp_threshold_fooling_bridge {Seed : Type} [Fintype Seed] [Nonempty Seed]
    {W n : Nat} {G : Seed → (Fin n → Bool)} {ε : ℚ} {γ : ℝ}
    (hγ_lo : (1 : ℝ) / 2 ≤ γ) (hγ_hi : γ ≤ 1)
    (hFool : NisanZuckermanBlockSourcePRG.robpFools W n G ε)
    (M : NisanZuckermanBlockSourcePRG.ROBP W n)
    (hM : ∀ v : Fin n → Bool,
      NisanZuckermanBlockSourcePRG.robpEval M v = true ↔
        γ * (n : ℝ) ≤ (hitCount (fun i (w : Fin n → Bool) => w i) v : ℝ)) :
    ((NisanZuckermanBlockSourcePRG.robpProb M
        (NisanZuckermanExtractorCore.mapDist G (NisanZuckermanExtractorCore.unifDist Seed)) : ℚ) : ℝ) ≤
      Real.exp (-2 * (γ - 1 / 2) ^ 2 * (n : ℝ)) + (ε : ℝ) := by
  have hdiffQ := hFool M
  have hdiffR :
      ((NisanZuckermanBlockSourcePRG.robpProb M
          (NisanZuckermanExtractorCore.mapDist G (NisanZuckermanExtractorCore.unifDist Seed)) : ℚ) : ℝ) ≤
      ((NisanZuckermanBlockSourcePRG.robpProb M
          (NisanZuckermanExtractorCore.unifDist (Fin n → Bool)) : ℚ) : ℝ) + (ε : ℝ) := by
    have hq : NisanZuckermanBlockSourcePRG.robpProb M
          (NisanZuckermanExtractorCore.mapDist G (NisanZuckermanExtractorCore.unifDist Seed)) -
        NisanZuckermanBlockSourcePRG.robpProb M
          (NisanZuckermanExtractorCore.unifDist (Fin n → Bool)) ≤ ε := (abs_le.mp hdiffQ).2
    have hqr : ((NisanZuckermanBlockSourcePRG.robpProb M
          (NisanZuckermanExtractorCore.mapDist G (NisanZuckermanExtractorCore.unifDist Seed)) -
        NisanZuckermanBlockSourcePRG.robpProb M
          (NisanZuckermanExtractorCore.unifDist (Fin n → Bool)) : ℚ) : ℝ) ≤ (ε : ℝ) := by
      exact_mod_cast hq
    push_cast at hqr
    linarith
  have hunif_eq :
      ((NisanZuckermanBlockSourcePRG.robpProb M
          (NisanZuckermanExtractorCore.unifDist (Fin n → Bool)) : ℚ) : ℝ) =
      probEvent (unifProbDist (Fin n → Bool))
        (fun v => γ * (n : ℝ) ≤ (hitCount (fun i (w : Fin n → Bool) => w i) v : ℝ)) := by
    unfold NisanZuckermanBlockSourcePRG.robpProb
    rw [← probEvent_probDistOfRatDist, probDistOfRatDist_unif]
    unfold probEvent
    refine Finset.sum_congr rfl fun v _ => ?_
    by_cases hv : NisanZuckermanBlockSourcePRG.robpEval M v = true
    · have hvr : γ * (n : ℝ) ≤ (hitCount (fun i (w : Fin n → Bool) => w i) v : ℝ) := (hM v).mp hv
      simp [hv, hvr]
    · have hvr : ¬ (γ * (n : ℝ) ≤ (hitCount (fun i (w : Fin n → Bool) => w i) v : ℝ)) :=
        fun h => hv ((hM v).mpr h)
      simp [hv, hvr]
  have hhoeff := ik10_hoeffding_upper (unifProbDist (Fin n → Bool))
    (fun i (v : Fin n → Bool) => v i) (by norm_num : (0 : ℝ) ≤ 1 / 2) hγ_lo hγ_hi
    (unifBool_hasAllSubsetProdBound n)
  linarith

/-- **Bridge 3b (`nzPRG_threshold_hoeffding_corollary`):**
Instantiates `robp_threshold_fooling_bridge` directly with Nisan–Zuckerman's explicit
linear-seed polynomial-stretch generator `nzPRG c S` from `SpaceBoundedPRGNisanZuckermanAtlas`:
for `c ≥ 1`, there exist `C, S₀ ≥ 1` such that for every `S ≥ S₀`, `nzPRG c S` has seed length
`≤ C * S` and bounds any width-`2^S` ROBP threshold event `hitCount ≥ γ * S^c` by
`exp(-2 * (γ - 1/2)^2 * S^c) + 1 / S^c`. -/
theorem nzPRG_threshold_hoeffding_corollary (c : Nat) (hc : 1 ≤ c) :
    ∃ C S₀ : Nat, 1 ≤ C ∧ 1 ≤ S₀ ∧ ∀ S : Nat, S₀ ≤ S →
      NisanZuckermanRLVsSpacePRG.nzPRGSeedLen c S ≤ C * S ∧
      ∀ {γ : ℝ}, (1 : ℝ) / 2 ≤ γ → γ ≤ 1 →
      ∀ M : NisanZuckermanBlockSourcePRG.ROBP (2 ^ S) (S ^ c),
        (∀ v : Fin (S ^ c) → Bool,
          NisanZuckermanBlockSourcePRG.robpEval M v = true ↔
            γ * ((S ^ c : Nat) : ℝ) ≤
              (hitCount (fun i (w : Fin (S ^ c) → Bool) => w i) v : ℝ)) →
        ((NisanZuckermanBlockSourcePRG.robpProb M
            (NisanZuckermanExtractorCore.mapDist (NisanZuckermanRLVsSpacePRG.nzPRG c S)
              (NisanZuckermanExtractorCore.unifDist
                (Fin (NisanZuckermanRLVsSpacePRG.nzPRGSeedLen c S) → Bool))) : ℚ) : ℝ) ≤
          Real.exp (-2 * (γ - 1 / 2) ^ 2 * ((S ^ c : Nat) : ℝ)) +
            (1 : ℝ) / ((S : ℝ) ^ c) := by
  obtain ⟨C, S₀, hC, hS₀, hNZ⟩ :=
    SpaceBoundedPRGNisanZuckermanAtlas.space_bounded_prg_nisan_zuckerman_grand_atlas.2.1 c hc
  refine ⟨C, S₀, hC, hS₀, fun S hS => ?_⟩
  obtain ⟨hseed, hFool, _, _⟩ := hNZ S hS
  refine ⟨hseed, fun hγ_lo hγ_hi M hM => ?_⟩
  have hb := robp_threshold_fooling_bridge hγ_lo hγ_hi hFool M hM
  simpa using hb

/-- Uniform `ProbDist` on `EdgeSeq n (Δ * n)` given any witness of nonemptiness. -/
noncomputable def edgeSeqUnifDist {n Δ : Nat}
    (hne : Nonempty (BCMMRandomGraphKColorLB.EdgeSeq n (Δ * n))) :
    ProbDist (BCMMRandomGraphKColorLB.EdgeSeq n (Δ * n)) :=
  @unifProbDist _ _ hne

/-- Uniform `ProbDist` on `KCNF n k (Δ * n)` whenever `1 ≤ n`. -/
noncomputable def kcnfUnifDist {n k Δ : Nat} (hn : 1 ≤ n) :
    ProbDist (HrubesPudlakRandomCNFCPLB.KCNF n k (Δ * n)) :=
  letI : Nonempty (HrubesPudlakRandomCNFCPLB.KCNF n k (Δ * n)) :=
    ⟨fun _ _ => ⟨⟨0, by omega⟩, false⟩⟩
  unifProbDist (HrubesPudlakRandomCNFCPLB.KCNF n k (Δ * n))

/-- **Bridge 4a (`bis_good_graphs_probEvent_compl_le`):**
Expresses the exponential concentration bound `BISRandomGraphIndSetConcentration.goodBISRandomGraphs_exp_whp`
directly inside `IK10MomentMethodChernoffCore.ProbDist`: under the uniform distribution on
`EdgeSeq n (Δ * n)`, the probability of a bad graph outside `goodBISRandomGraphs n k Δ` is at most
`2 ^ (-(n / (512 * Δ) - 1))`. -/
theorem bis_good_graphs_probEvent_compl_le {n k Δ : Nat} (hΔ : 2 ≤ Δ) (hn : 8192 * Δ ≤ n)
    (hk2 : 2 ≤ k) (hkn : k ≤ n)
    (hk_thr : (4 * (n : ℝ) * Real.log (3 * (Δ : ℝ))) / (Δ : ℝ) + 1 ≤ (k : ℝ)) :
    let hne : Nonempty (BCMMRandomGraphKColorLB.EdgeSeq n (Δ * n)) :=
      ⟨(BISRandomGraphIndSetConcentration.goodBISRandomGraphs_nonempty hΔ hn hk2 hkn hk_thr).choose⟩
    probEvent (edgeSeqUnifDist hne)
        (fun E => E ∉ BISRandomGraphIndSetConcentration.goodBISRandomGraphs n k Δ) ≤
      (1 : ℝ) / (2 : ℝ) ^ (n / (512 * Δ) - 1) := by
  classical
  have hne : Nonempty (BCMMRandomGraphKColorLB.EdgeSeq n (Δ * n)) :=
    ⟨(BISRandomGraphIndSetConcentration.goodBISRandomGraphs_nonempty hΔ hn hk2 hkn hk_thr).choose⟩
  have hwhp := BISRandomGraphIndSetConcentration.goodBISRandomGraphs_exp_whp hΔ hn hk2 hkn hk_thr
  unfold probEvent edgeSeqUnifDist unifProbDist
  dsimp only
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, ← div_eq_mul_inv]
  have hcard_eq :
      ((Finset.univ.filter fun E : BCMMRandomGraphKColorLB.EdgeSeq n (Δ * n) =>
        E ∉ BISRandomGraphIndSetConcentration.goodBISRandomGraphs n k Δ).card) =
      (Finset.univ \ BISRandomGraphIndSetConcentration.goodBISRandomGraphs n k Δ).card := by
    congr 1
    ext E
    simp
  rw [hcard_eq]
  have hcard_pos : (0 : ℝ) < (Fintype.card (BCMMRandomGraphKColorLB.EdgeSeq n (Δ * n)) : ℝ) := by
    exact_mod_cast @Fintype.card_pos _ _ hne
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (n / (512 * Δ) - 1) := by positivity
  rw [div_le_div_iff₀ hcard_pos hpow_pos, one_mul]
  have hcard_dec :
      (Finset.univ \ BISRandomGraphIndSetConcentration.goodBISRandomGraphs n k Δ).card =
        (@sdiff (Finset (BCMMRandomGraphKColorLB.EdgeSeq n (Δ * n)))
          (@Finset.instSDiff _ fun a b => Fintype.decidablePiFintype a b)
          Finset.univ (BISRandomGraphIndSetConcentration.goodBISRandomGraphs n k Δ)).card := rfl
  rw [hcard_dec]
  have hwhp_cast :
      (((@sdiff (Finset (BCMMRandomGraphKColorLB.EdgeSeq n (Δ * n)))
            (@Finset.instSDiff _ fun a b => Fintype.decidablePiFintype a b)
            Finset.univ (BISRandomGraphIndSetConcentration.goodBISRandomGraphs n k Δ)).card : Nat) : ℝ) *
          ((2 ^ (n / (512 * Δ) - 1) : Nat) : ℝ) ≤
        (Fintype.card (BCMMRandomGraphKColorLB.EdgeSeq n (Δ * n)) : ℝ) := by
    exact_mod_cast hwhp
  simpa using hwhp_cast

/-- **Bridge 4b (`random_kcnf_good_probEvent_compl_le`):**
Expresses the simultaneous unsatisfiability + fractional boundary-expansion concentration bound
`RandomKCNFExpansionConcentrationCore.goodRandomKCNF_simultaneous_whp` directly inside
`IK10MomentMethodChernoffCore.ProbDist`: under the uniform distribution on `KCNF n k (Δ * n)`,
the bad complement has probability at most `goodRandomKCNFBadConst k Δ / n`. -/
theorem random_kcnf_good_probEvent_compl_le {n k Δ : Nat} (hn : 1 ≤ n) (hk : 3 ≤ k)
    (hΔ_thresh : (2 : ℝ) ^ k * Real.log 2 ≤ (Δ : ℝ)) :
    probEvent (kcnfUnifDist (k := k) (Δ := Δ) hn)
        (fun F => F ∉ RandomKCNFExpansionConcentrationCore.goodRandomKCNFs n k Δ) ≤
      (RandomKCNFExpansionConcentrationCore.goodRandomKCNFBadConst k Δ : ℝ) / (n : ℝ) := by
  classical
  have hne : Nonempty (HrubesPudlakRandomCNFCPLB.KCNF n k (Δ * n)) :=
    ⟨fun _ _ => ⟨⟨0, by omega⟩, false⟩⟩
  have hwhp := (RandomKCNFExpansionConcentrationCore.goodRandomKCNF_simultaneous_whp hn hk hΔ_thresh).2.2
  unfold probEvent kcnfUnifDist unifProbDist
  dsimp only
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, ← div_eq_mul_inv]
  have hcard_eq :
      ((Finset.univ.filter fun F : HrubesPudlakRandomCNFCPLB.KCNF n k (Δ * n) =>
        F ∉ RandomKCNFExpansionConcentrationCore.goodRandomKCNFs n k Δ).card) =
      (@sdiff (Finset (HrubesPudlakRandomCNFCPLB.KCNF n k (Δ * n)))
          (@Finset.instSDiff _ fun a b => Fintype.decidablePiFintype a b)
          Finset.univ (RandomKCNFExpansionConcentrationCore.goodRandomKCNFs n k Δ)).card := by
    congr 1
    ext F
    simp
  rw [hcard_eq]
  have hcard_pos : (0 : ℝ) < (Fintype.card (HrubesPudlakRandomCNFCPLB.KCNF n k (Δ * n)) : ℝ) := by
    exact_mod_cast @Fintype.card_pos _ _ hne
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  rw [div_le_div_iff₀ hcard_pos hn_pos]
  have hwhp_cast :
      (((@sdiff (Finset (HrubesPudlakRandomCNFCPLB.KCNF n k (Δ * n)))
            (@Finset.instSDiff _ fun a b => Fintype.decidablePiFintype a b)
            Finset.univ (RandomKCNFExpansionConcentrationCore.goodRandomKCNFs n k Δ)).card : Nat) : ℝ) *
          (n : ℝ) ≤
        (RandomKCNFExpansionConcentrationCore.goodRandomKCNFBadConst k Δ : ℝ) *
          (Fintype.card (HrubesPudlakRandomCNFCPLB.KCNF n k (Δ * n)) : ℝ) := by
    exact_mod_cast hwhp
  simpa using hwhp_cast

end Bridges

/-! ## Section 2: Unified Capstone Atlas Pillars & Master Synthesis -/

section AtlasPillars

/-- **Pillar 1 (`ik10_subset_test_and_chernoff_pillar`):**
Bundles the core Impagliazzo–Kabanets (2010) randomized subset-product test, exact `k`-subset
binomial tail bound (with additive error), full multiplicative KL-divergence Chernoff–Hoeffding,
Pinsker quadratic Hoeffding, multiplicative `exp(-ε² δ n / 3)` Chernoff, and two-sided Hoeffding. -/
theorem ik10_subset_test_and_chernoff_pillar :
    (∀ {n m k : Nat} {Ω : Type} [Fintype Ω] (D : ProbDist Ω) (X : Fin n → Ω → Bool) {δ ε : ℝ},
      k ≤ m → HasKSubsetProdBound D X k δ ε →
      probEvent D (fun ω => m ≤ hitCount X ω) ≤
        ((Nat.choose n k : ℝ) / (Nat.choose m k : ℝ)) * (δ ^ k + ε)) ∧
    (∀ {n : Nat} {Ω : Type} [Fintype Ω] (D : ProbDist Ω) (X : Fin n → Ω → Bool) {γ δ : ℝ},
      0 < δ → δ < γ → γ < 1 → HasAllSubsetProdBound D X δ →
      probEvent D (fun ω => γ * (n : ℝ) ≤ (hitCount X ω : ℝ)) ≤
        Real.exp (-(n : ℝ) * klDiv γ δ)) ∧
    (∀ {n : Nat} {Ω : Type} [Fintype Ω] (D : ProbDist Ω) (X : Fin n → Ω → Bool) {δ ε : ℝ},
      0 ≤ δ → 0 ≤ ε → ε ≤ 1 → HasAllSubsetProdBound D X δ →
      probEvent D (fun ω => (1 + ε) * δ * (n : ℝ) ≤ (hitCount X ω : ℝ)) ≤
        Real.exp (-(ε ^ 2 * δ * (n : ℝ)) / 3)) ∧
    (∀ {n : Nat} {Ω : Type} [Fintype Ω] (D : ProbDist Ω) (X : Fin n → Ω → Bool) {δ η : ℝ},
      0 ≤ η → η ≤ δ → δ + η ≤ 1 →
      HasAllSubsetProdBound D X δ →
      HasAllSubsetProdBound D (fun i ω => !X i ω) (1 - δ) →
      probEvent D (fun ω => η * (n : ℝ) ≤ |(hitCount X ω : ℝ) - δ * (n : ℝ)|) ≤
        2 * Real.exp (-2 * η ^ 2 * (n : ℝ))) :=
  ⟨fun {_ _ _ _ _} D X {_ _} hkm hB => ik10_kSubset_tail_bound_additive D X hkm hB,
   fun {_ _ _} D X {_ _} hδ0 hδγ hγ1 hA => ik10_chernoff_kl_upper D X hδ0 hδγ hγ1 hA,
   fun {_ _ _} D X {_ _} hδ0 hε0 hε1 hA => ik10_chernoff_mult_upper D X hδ0 hε0 hε1 hA,
   fun {_ _ _} D X {_ _} hη0 hlo hhi hU hL => ik10_hoeffding_two_sided D X hη0 hlo hhi hU hL⟩

/-- **Pillar 2 (`ik10_kWise_epsBiased_and_hypergeom_pillar`):**
Bundles `k`-wise exponential `2^(-k)` concentration, `(k, ε)`-almost `k`-wise and `ε`-biased
derandomized concentration, negatively correlated KL Chernoff, and hypergeometric sampling
without replacement (KL upper tail and two-sided Hoeffding). -/
theorem ik10_kWise_epsBiased_and_hypergeom_pillar :
    (∀ {n m k : Nat} {Ω : Type} [Fintype Ω] (D : ProbDist Ω) (X : Fin n → Ω → Bool) {δ : ℝ},
      0 ≤ δ → 1 ≤ k → m ≤ n → 2 * (n : ℝ) * δ + (k : ℝ) ≤ (m : ℝ) →
      (∀ i, probEvent D (fun ω => X i ω = true) ≤ δ) →
      KWiseIndep D X k →
      probEvent D (fun ω => m ≤ hitCount X ω) ≤ ((1 : ℝ) / 2) ^ k) ∧
    (∀ {s n m k : Nat} (G : (Fin s → Bool) → (Fin n → Bool)) {ε : ℝ},
      0 ≤ ε → ε ≤ ((1 : ℝ) / 2) ^ k → 1 ≤ k → k ≤ m → m ≤ n →
      2 * (n - k + 1) ≤ 3 * (m - k + 1) →
      IsKWiseEpsBiased (unifProbDist (Fin s → Bool)) (fun i z => G z i) k ε →
      probEvent (unifProbDist (Fin s → Bool)) (fun z => m ≤ hitCount (fun i w => G w i) z) ≤
        2 * ((3 : ℝ) / 4) ^ k) ∧
    (∀ {N n : Nat} (_hN : 1 ≤ N) (hnN : n ≤ N) (A : Finset (Fin N)) {γ : ℝ},
      0 < A.card → (A.card : ℝ) / (N : ℝ) < γ → γ < 1 →
      probEvent (hypergeomDist hnN)
          (fun f => γ * (n : ℝ) ≤ (hitCount (hypergeomInd A) f : ℝ)) ≤
        Real.exp (-(n : ℝ) * klDiv γ ((A.card : ℝ) / (N : ℝ)))) ∧
    (∀ {N n : Nat} (_hN : 1 ≤ N) (hnN : n ≤ N) (A : Finset (Fin N)) {η : ℝ},
      0 ≤ η → η ≤ (A.card : ℝ) / (N : ℝ) → (A.card : ℝ) / (N : ℝ) + η ≤ 1 →
      probEvent (hypergeomDist hnN)
          (fun f => η * (n : ℝ) ≤ |(hitCount (hypergeomInd A) f : ℝ) -
            ((A.card : ℝ) / (N : ℝ)) * (n : ℝ)|) ≤
        2 * Real.exp (-2 * η ^ 2 * (n : ℝ))) :=
  ⟨fun {_ _ _ _ _} D X {_} hδ hk hmn hgap hM hI => ik10_kWise_exp_two_tail D X hδ hk hmn hgap hM hI,
   fun {_ _ _ _} G {_} hε0 hεl hk hkm hmn hgap hB =>
     ik10_derandomized_epsBiased_concentration G hε0 hεl hk hkm hmn hgap hB,
   fun {_ _} hN hnN A {_} hA hδγ hγ1 => ik10_hypergeom_chernoff_kl hN hnN A hA hδγ hγ1,
   fun {_ _} hN hnN A {_} hη0 hlo hhi => ik10_hypergeom_hoeffding_two_sided hN hnN A hη0 hlo hhi⟩

/-- **Pillar 3 (`ik10_constructive_rounding_witness_and_sharpness_pillar`):**
Bundles the computable deterministic pessimistic-estimator rounding algorithm (`ik10DetRound`),
general-distribution conditional-expectation rounding (`ik10Dist_constructive_good_point`),
expander-walk KL Chernoff unification (`ik10_expander_walk_chernoff_kl`), the explicit `ZMod p`
`k`-wise polynomial witness (`ik10_polyZMod_exp_two_tail`), and the Hadamard `2`-wise sharpness
witness (`pairwise_indep_sharpness_witness`). -/
theorem ik10_constructive_rounding_witness_and_sharpness_pillar :
    (∀ {n k m : Nat} (q : Fin n → ℚ) {δ : ℚ},
      k ≤ m → δ ≤ 1 → (∀ i, 0 ≤ q i ∧ q i ≤ δ) →
      ((Nat.choose n k : ℚ) / (Nat.choose m k : ℚ)) * δ ^ k < 1 →
      hitCount (fun i (v : Fin n → Bool) => v i) (ik10DetRound k m q) < m) ∧
    (∀ {n : Nat} (D : ProbDist (Fin n → Bool)) (k m : Nat) {δ ε : ℝ},
      k ≤ m → HasKSubsetProdBound D (fun i v => v i) k δ ε →
      ((Nat.choose n k : ℝ) / (Nat.choose m k : ℝ)) * (δ ^ k + ε) < 1 →
      ∃ x : Fin n → Bool, 0 < D.p x ∧ hitCount (fun i v => v i) x < m) ∧
    (∀ {n : Nat} {Ω : Type} [Fintype Ω] (D : ProbDist Ω) (X : Fin n → Ω → Bool) {μ lam γ : ℝ},
      0 < μ + lam → μ + lam < γ → γ < 1 → IsSpectralWalkHitting D X μ lam →
      probEvent D (fun ω => γ * (n : ℝ) ≤ (hitCount X ω : ℝ)) ≤
        Real.exp (-(n : ℝ) * klDiv γ (μ + lam))) ∧
    (∀ {p k n m : Nat} [Fact p.Prime],
      1 ≤ k → n ≤ p → m ≤ n → ∀ B : ZMod p → Bool,
      2 * (n : ℝ) * zmodDensity B + (k : ℝ) ≤ (m : ℝ) →
      probEvent (unifProbDist (Fin k → ZMod p))
          (fun a => m ≤ hitCount (polyInd (k := k) (n := n) B) a) ≤ ((1 : ℝ) / 2) ^ k) ∧
    (∀ r : Nat, 3 ≤ r →
      let n : Nat := 2 ^ r - 1
      KWiseIndepBool (unifProbDist (Fin r → Bool)) (hadamardPairwiseInd r) 2 ∧
      (∀ i : Fin n,
        probEvent (unifProbDist (Fin r → Bool)) (fun s => hadamardPairwiseInd r i s = true) =
          (1 : ℝ) / 2) ∧
      Real.exp (-2 * ((1 : ℝ) - 1 / 2) ^ 2 * (n : ℝ)) <
        probEvent (unifProbDist (Fin r → Bool)) (fun s => n ≤ hitCount (hadamardPairwiseInd r) s)) :=
  ⟨fun {_ k m} q {_} hkm hδ1 hq hcrit => ik10_constructive_good_point_of_kSubset k m hkm q hδ1 hq hcrit,
   fun {_} D k m {_ _} hkm hB hcrit => ik10Dist_constructive_good_point D k m hkm hB hcrit,
   fun {_ _ _} D X {_ _ _} hpos hgap hγ1 hW => ik10_expander_walk_chernoff_kl D X hpos hgap hγ1 hW,
   fun hk hnp hmn B hgap => ik10_polyZMod_exp_two_tail hk hnp hmn B hgap,
   pairwise_indep_sharpness_witness⟩

/-- **Constructive Concentration Bounds (`Impagliazzo–Kabanets 2010`) Grand Capstone Atlas
(`constructive_concentration_ik10_atlas`):**
Master synthesis of all three IK10 concentration pillars together with the five verified bridges
into `HardnessVsRandomnessNW`, `NisanZuckermanExtractorCore`, `SpaceBoundedPRGNisanZuckermanAtlas`,
`BISRandomGraphIndSetConcentration`, and `RandomKCNFExpansionConcentrationCore`. -/
theorem constructive_concentration_ik10_atlas :
    (∀ {n : Nat} {Ω : Type} [Fintype Ω] (D : ProbDist Ω) (X : Fin n → Ω → Bool) {γ δ : ℝ},
      0 < δ → δ < γ → γ < 1 → HasAllSubsetProdBound D X δ →
      probEvent D (fun ω => γ * (n : ℝ) ≤ (hitCount X ω : ℝ)) ≤
        Real.exp (-(n : ℝ) * klDiv γ δ)) ∧
    (∀ {N n : Nat} (_hN : 1 ≤ N) (hnN : n ≤ N) (A : Finset (Fin N)) {η : ℝ},
      0 ≤ η → η ≤ (A.card : ℝ) / (N : ℝ) → (A.card : ℝ) / (N : ℝ) + η ≤ 1 →
      probEvent (hypergeomDist hnN)
          (fun f => η * (n : ℝ) ≤ |(hitCount (hypergeomInd A) f : ℝ) -
            ((A.card : ℝ) / (N : ℝ)) * (n : ℝ)|) ≤
        2 * Real.exp (-2 * η ^ 2 * (n : ℝ))) ∧
    (∀ {n k m : Nat} (q : Fin n → ℚ) {δ : ℚ},
      k ≤ m → δ ≤ 1 → (∀ i, 0 ≤ q i ∧ q i ≤ δ) →
      ((Nat.choose n k : ℚ) / (Nat.choose m k : ℚ)) * δ ^ k < 1 →
      hitCount (fun i (v : Fin n → Bool) => v i) (ik10DetRound k m q) < m) ∧
    (∀ {p k n m : Nat} [Fact p.Prime],
      1 ≤ k → n ≤ p → m ≤ n → ∀ B : ZMod p → Bool,
      2 * (n : ℝ) * zmodDensity B + (k : ℝ) ≤ (m : ℝ) →
      probEvent (unifProbDist (Fin k → ZMod p))
          (fun a => m ≤ hitCount (polyInd (k := k) (n := n) B) a) ≤ ((1 : ℝ) / 2) ^ k) ∧
    (∀ r : Nat, 3 ≤ r →
      let n : Nat := 2 ^ r - 1
      KWiseIndepBool (unifProbDist (Fin r → Bool)) (hadamardPairwiseInd r) 2 ∧
      Real.exp (-2 * ((1 : ℝ) - 1 / 2) ^ 2 * (n : ℝ)) <
        probEvent (unifProbDist (Fin r → Bool)) (fun s => n ≤ hitCount (hadamardPairwiseInd r) s)) ∧
    (∀ c : Nat, 1 ≤ c →
      ∃ C S₀ : Nat, 1 ≤ C ∧ 1 ≤ S₀ ∧ ∀ S : Nat, S₀ ≤ S →
        NisanZuckermanRLVsSpacePRG.nzPRGSeedLen c S ≤ C * S ∧
        ∀ {γ : ℝ}, (1 : ℝ) / 2 ≤ γ → γ ≤ 1 →
        ∀ M : NisanZuckermanBlockSourcePRG.ROBP (2 ^ S) (S ^ c),
          (∀ v : Fin (S ^ c) → Bool,
            NisanZuckermanBlockSourcePRG.robpEval M v = true ↔
              γ * ((S ^ c : Nat) : ℝ) ≤
                (hitCount (fun i (w : Fin (S ^ c) → Bool) => w i) v : ℝ)) →
          ((NisanZuckermanBlockSourcePRG.robpProb M
              (NisanZuckermanExtractorCore.mapDist (NisanZuckermanRLVsSpacePRG.nzPRG c S)
                (NisanZuckermanExtractorCore.unifDist
                  (Fin (NisanZuckermanRLVsSpacePRG.nzPRGSeedLen c S) → Bool))) : ℚ) : ℝ) ≤
            Real.exp (-2 * (γ - 1 / 2) ^ 2 * ((S ^ c : Nat) : ℝ)) +
              (1 : ℝ) / ((S : ℝ) ^ c)) ∧
    (∀ (n : Nat) (P : (Fin n → Bool) → Bool),
      probEvent (unifProbDist (Fin n → Bool)) (fun v => P v = true) =
        (HardnessVsRandomnessNW.acceptCount n P : ℝ) / (2 : ℝ) ^ n) ∧
    (∀ {n k Δ : Nat} (hn : 1 ≤ n) (_hk : 3 ≤ k)
      (_hΔ_thresh : (2 : ℝ) ^ k * Real.log 2 ≤ (Δ : ℝ)),
      probEvent (kcnfUnifDist (k := k) (Δ := Δ) hn)
          (fun F => F ∉ RandomKCNFExpansionConcentrationCore.goodRandomKCNFs n k Δ) ≤
        (RandomKCNFExpansionConcentrationCore.goodRandomKCNFBadConst k Δ : ℝ) / (n : ℝ)) :=
  ⟨ik10_subset_test_and_chernoff_pillar.2.1,
   ik10_kWise_epsBiased_and_hypergeom_pillar.2.2.2,
   ik10_constructive_rounding_witness_and_sharpness_pillar.1,
   ik10_constructive_rounding_witness_and_sharpness_pillar.2.2.2.1,
   fun r hr =>
     let hw := pairwise_indep_sharpness_witness r hr
     ⟨hw.1, hw.2.2⟩,
   nzPRG_threshold_hoeffding_corollary,
   probEvent_unif_eq_acceptCount_div_pow,
   fun hn hk hΔ => random_kcnf_good_probEvent_compl_le hn hk hΔ⟩

end AtlasPillars

end PNP.ConstructiveConcentrationIK10Atlas
