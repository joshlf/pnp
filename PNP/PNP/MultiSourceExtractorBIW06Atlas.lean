/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.NisanZuckermanExtractorCore
import PNP.SpaceBoundedPRGNisanZuckermanAtlas
import PNP.HardnessVsRandomnessNW
import PNP.SherstovDiscrepancyAndCommLB
import PNP.BIW06SumProductAndAdditiveEnergyCore
import PNP.BIW06ThreeSourceCondenserCore
import PNP.BIW06FewSourceExtractorTheorem

/-!
# Multi-Source Extractors & Barak–Impagliazzo–Wigderson (`2006`) Capstone Atlas

This capstone module unifies the four-module formalization of Boaz Barak, Russell Impagliazzo,
and Avi Wigderson (*Extracting Randomness Using Few Independent Sources*, *SIAM J. Comput.*
36(4):1095–1118, 2006, `doi:10.1137/s0097539705447141`; *FOCS 2004*, `doi:10.1109/focs.2004.29`)
across `PNP.BIW06SumProductAndAdditiveEnergyCore`, `PNP.BIW06ThreeSourceCondenserCore`, and
`PNP.BIW06FewSourceExtractorTheorem`, and builds explicit verified bridges into four live
published repository modules:

1. **Pillar 1 — Prime-Field Additive Combinatorics & Sum-Product Growth (`biw06_sum_product_pillar`):**
   - Full-range prime-field sum-product inequality
     `min(|A|, p / |A|) ≤ 2²⁰ * (|A + A| / |A|)¹² * (|A * A| / |A|)⁸`
     (`biw06_prime_field_sum_product_theorem`), Glibichuk–Konyagin full-range `A * A + A * A`
     growth and `4 • (A * A) - 4 • (A * A) = 𝔽_p` coverage for `|A| > √p`, Garaev's (`2007`)
     large-set sum-product bound, and the exact bilinear `L₂` Fourier collision bound.
2. **Pillar 2 — BIW Three-Source & Few-Source Condensing + Seeded-vs-Seedless Bridge
   (`biw06_condenser_and_seeded_bridge_pillar`):**
   - Exact single-step `X * Y + Z` three-source extractor (`k₁ + k₂ + k₃ > 2 log₂ p`), recursive
     ternary-tree constant-source seedless extraction for EVERY constant min-entropy rate
     `1/2 + δ` (`biw06_constant_rate_above_half_extractor`), and the sharp `1`-source `n - 1`
     impossibility barrier (`biw06_one_source_extractor_impossible`).
   - **Verified Bridge to `PNP.NisanZuckermanExtractorCore` (`biw06_seed_to_toeplitz_lhl_bridge`):**
     any weak-seed distribution `S` within `ε₁` of uniform composes with `toeplitzHash` on an
     independent weak source `D` (`2^m * colProb D ≤ 4 * ε₂²`) to produce output within `ε₁ + ε₂`
     of uniform, contrasting seeded 1-source LHL extraction against seedless 1-source impossibility.
3. **Pillar 3 — GPW Block Min-Entropy & Nisan–Wigderson Distinguisher Bridges
   (`biw06_gpw_and_nw_bridge_pillar`):**
   - **Verified Bridge to `PNP.SpaceBoundedPRGNisanZuckermanAtlas` (`biw06_gpw_two_source_ip_bridge`):**
     two independent GPW `BlockMinEntropyDense 4 5` sets projected onto `K` (each having
     `4 * r * K.length` bits of min-entropy out of `5 * r * K.length` bits, rate `4/5 > 1/2`)
     feed directly into Chor–Goldreich binary IP to extract a seedless bit within
     `1 / (2 * 2 ^ ((3 * r * K.length) / 2))` of uniform.
   - **Verified Bridge to `PNP.HardnessVsRandomnessNW` (`biw06_tvDist_not_distinguishesWithInvAdv`):**
     any generator whose output distribution lies strictly within `1 / invEps` total-variation
     distance of uniform fools every Boolean distinguisher `D` in the exact
     `HardnessVsRandomnessNW.DistinguishesWithInvAdv` sense, contrasted against conditional
     hardness-vs-randomness (`HardnessVsRandomnessNW.hardness_vs_randomness_synthesis`).
4. **Pillar 4 — Chor–Goldreich Inner-Product Discrepancy & Sherstov Communication Bridge
   (`biw06_chor_goldreich_discrepancy_bridge_pillar`):**
   - **Verified Bridge to `PNP.SherstovDiscrepancyAndCommLB` (`biw06_ip_rectangle_discrepancy_le`,
     `biw06_ip_monoRectPartition_lb`, `biw06_ip_randComm_oneThird_lb`):**
     Lindsey's Lemma (`chor_goldreich_ip_bias_sq_le`) yields rectangle discrepancy
     `|∑_{a∈A, b∈B} sgn (ipBit a b)| ≤ √(2^n * |A| * |B|) ≤ √(2^(3n))`, plugging directly into
     `SherstovDiscrepancyAndCommLB.monoRectPartition_weighted_corr_le` and
     `randComm_generalized_discrepancy_lb` to prove `√(2^n) ≤ P.size` for every monochromatic
     partition and `(1 / 3) * √(2^n) ≤ 2^{P.cost}` for every `(1/3)`-error public-coin randomized
     protocol computing `IP_n`, unified with `SherstovDiscrepancyAndCommLB.parity_patternMatrix_unconditional_lb`.

## Honest Scope Notes

- All theorems across all four modules are kernel-checked under `[propext, Classical.choice, Quot.sound]`.
- Exact min-entropy thresholds proved:
  - Single-step BIW `X * Y + Z` (`3` sources over `ZMod p`): exact sum
    `k₁ + k₂ + k₃ > 2 log₂ p + 2 log₂(1 / (2 ε))` (rate `> 2/3` for equal sources), extracting
    all `log₂ p` bits with zero seed.
  - Recursive ternary-tree `X * Y + Z` (`3 ^ (d + 1)` sources over `ZMod p`, `p ≥ 8`): exact
    seedless extraction of all `log₂ p` bits to error `≤ √(2 / p)` for every constant min-entropy
    rate `1/2 + δ` (`δ > 0`) with a constant number of sources `3 ^ (d + 1)` independent of `p`.
  - Chor–Goldreich (`1988`) two-source inner-product extractors: exact `k₁ + k₂ ≥ n + 2e` over
    `{0, 1}^n` (`1` bit, error `≤ 1 / (2 * 2^e)`) and
    `4 * tvDist² ≤ p^(d+1) * colProb X * colProb Y` over `(ZMod p)^d` (`log₂ p` bits).
  - Prime-field sum-product growth over `ZMod p`: proved across the full range `2 ≤ |A| ≤ p`
    (`max(|A + A|, |A * A|) ≥ (1/2) * |A| * min(|A|, p / |A|)^{1/20}`,
    `|A * A + A * A|⁶ ≥ (1/4) * |A|⁵ * min(|A|², p)`, Garaev
    `|A + A| * |A * A| ≥ min(p |A| / 2, |A|⁴ / (4 p))`, and Glibichuk–Konyagin
    `4 • (A * A) - 4 • (A * A) = 𝔽_p` for `|A| > √p`).
- Out-of-scope boundaries:
  - Lifting set-level prime-field sum-product growth to distributional `L₂` flattening below
    min-entropy rate `1/2` (via Balog–Szemerédi–Gowers and BIW's sub-`1/2` statistical reduction
    for arbitrary `δ > 0` with `O(1/δ)` sources) is formalized here at the flat-support level
    (`biw06_flat_support_subhalf_growth`) rather than as a distributional `L₂` contraction below
    `1/2`.
  - Subsequent two-source extractors below rate `1/2` (Bourgain `2005`, Raz `2005`, and
    Chattopadhyay–Zuckerman `2016` polylogarithmic-entropy two-source extractors) are outside the
    scope of this package.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.MultiSourceExtractorBIW06Atlas

open scoped BigOperators Pointwise
open PNP.NisanZuckermanExtractorCore
open PNP.SpaceBoundedPRGNisanZuckermanAtlas
open PNP.BIW06SumProductAndAdditiveEnergyCore
open PNP.BIW06ThreeSourceCondenserCore
open PNP.BIW06FewSourceExtractorTheorem

attribute [local instance 2000] Fintype.decidablePiFintype

/-! ## Section 1: Seeded-vs-Seedless Composition Bridge (`NisanZuckermanExtractorCore`) -/

section SeededBridge

/-- **Weak-Seed Toeplitz Leftover Hash Bridge (`biw06_seed_to_toeplitz_lhl_bridge`):**
Feeding an independent `ε₁`-nearly-uniform seed distribution `S` (such as the output of a
multi-source extractor) together with a weak source `D : Dist (Fin n → Bool)` satisfying
`2 ^ m * colProb D ≤ 4 * ε₂ ^ 2` into `NisanZuckermanExtractorCore.toeplitzHash` produces
`(S, toeplitzHash S D)` within `ε₁ + ε₂` total-variation distance of uniform. -/
theorem biw06_seed_to_toeplitz_lhl_bridge {m n : ℕ}
    (S : NisanZuckermanExtractorCore.Dist ((Fin (m + n) → Bool) × (Fin m → Bool)))
    (D : NisanZuckermanExtractorCore.Dist (Fin n → Bool))
    {ε₁ ε₂ : ℚ} (hε₂ : 0 ≤ ε₂)
    (hS : tvDist S (unifDist ((Fin (m + n) → Bool) × (Fin m → Bool))) ≤ ε₁)
    (hD : (2 : ℚ) ^ m * colProb D ≤ 4 * ε₂ ^ 2) :
    tvDist
      (mapDist (fun sd : ((Fin (m + n) → Bool) × (Fin m → Bool)) × (Fin n → Bool) =>
        (sd.1, toeplitzHash (m := m) (n := n) sd.1 sd.2)) (prodDist S D))
      (unifDist (((Fin (m + n) → Bool) × (Fin m → Bool)) × (Fin m → Bool))) ≤ ε₁ + ε₂ := by
  let f : ((Fin (m + n) → Bool) × (Fin m → Bool)) × (Fin n → Bool) →
      ((Fin (m + n) → Bool) × (Fin m → Bool)) × (Fin m → Bool) :=
    fun sd => (sd.1, toeplitzHash (m := m) (n := n) sd.1 sd.2)
  have h1 :
      tvDist (mapDist f (prodDist S D))
        (lhlJointDist (toeplitzHash (m := m) (n := n)) D) ≤ ε₁ := by
    change tvDist (mapDist f (prodDist S D))
      (mapDist f (prodDist (unifDist ((Fin (m + n) → Bool) × (Fin m → Bool))) D)) ≤ ε₁
    have hdp := tvDist_mapDist_le f (prodDist S D)
      (prodDist (unifDist ((Fin (m + n) → Bool) × (Fin m → Bool))) D)
    have hprod := tvDist_prodDist_le S (unifDist ((Fin (m + n) → Bool) × (Fin m → Bool))) D D
    have hD0 : tvDist D D = 0 := (tvDist_eq_zero_iff D D).mpr rfl
    linarith
  have h2 := toeplitzHash_lhl D hε₂ hD
  have htri := tvDist_triangle (mapDist f (prodDist S D))
    (lhlJointDist (toeplitzHash (m := m) (n := n)) D)
    (unifDist (((Fin (m + n) → Bool) × (Fin m → Bool)) × (Fin m → Bool)))
  exact htri.trans (add_le_add h1 h2)

end SeededBridge

/-! ## Section 2: GPW Block Min-Entropy → Chor–Goldreich Two-Source IP Bridge -/

section GPWTwoSourceBridge

private theorem biw06_projBitsFun_inj (Klen w : ℕ) :
    Function.Injective (SpaceBoundedPRGNisanZuckermanAtlas.projBitsFun Klen w) := by
  intro f g hfg
  have hsp := congrArg (NisanZuckermanBlockSourcePRG.splitMulBits (a := Klen) (b := w)) hfg
  dsimp only [SpaceBoundedPRGNisanZuckermanAtlas.projBitsFun] at hsp
  change (NisanZuckermanBlockSourcePRG.splitMulBitsEquiv Klen w)
      ((NisanZuckermanBlockSourcePRG.splitMulBitsEquiv Klen w).symm
        fun i => NisanZuckermanRLVsSpacePRG.finValToBits (f i)) =
    (NisanZuckermanBlockSourcePRG.splitMulBitsEquiv Klen w)
      ((NisanZuckermanBlockSourcePRG.splitMulBitsEquiv Klen w).symm
        fun i => NisanZuckermanRLVsSpacePRG.finValToBits (g i)) at hsp
  rw [(NisanZuckermanBlockSourcePRG.splitMulBitsEquiv Klen w).apply_symm_apply,
    (NisanZuckermanBlockSourcePRG.splitMulBitsEquiv Klen w).apply_symm_apply] at hsp
  funext i
  have hi := congrFun hsp i
  obtain ⟨ua, hua⟩ := (NisanZuckermanRLVsSpacePRG.bitsToFinVal_bijective w).surjective (f i)
  obtain ⟨ub, hub⟩ := (NisanZuckermanRLVsSpacePRG.bitsToFinVal_bijective w).surjective (g i)
  rw [← hua, ← hub, NisanZuckermanRLVsSpacePRG.finValToBits_bitsToFinVal,
    NisanZuckermanRLVsSpacePRG.finValToBits_bitsToFinVal] at hi
  rw [← hua, ← hub, hi]

/-- **GPW Block Min-Entropy → Seedless Two-Source IP Extraction Bridge
(`biw06_gpw_two_source_ip_bridge`):**
Two independent nonempty duplicate-free GPW `BlockMinEntropyDense 4 5` sets `A, B` projected onto
the same coordinate subset `K ⊆ J` (giving `K.length * (5 * r)` bits each with min-entropy
`4 * r * K.length`, rate `4/5 > 1/2`) yield a seedless inner-product bit within
`1 / (2 * 2 ^ ((3 * r * K.length) / 2))` of uniform via `chorGoldreichIPDist`. -/
theorem biw06_gpw_two_source_ip_bridge {N r : ℕ}
    (A B : List (TreeCPDensityCore.XDom N (2 ^ (5 * r))))
    (hAne : A ≠ []) (hAnd : A.Nodup) (hBne : B ≠ []) (hBnd : B.Nodup)
    (J K : List (Fin N)) (hKne : K ≠ []) (hKnd : K.Nodup) (hKsub : ∀ v ∈ K, v ∈ J)
    (hDenseA : GPWBlockMinEntropyDensityRestore.BlockMinEntropyDense 4 5 A J)
    (hDenseB : GPWBlockMinEntropyDensityRestore.BlockMinEntropyDense 4 5 B J) :
    let Xbits : NisanZuckermanExtractorCore.Dist (Fin (K.length * (5 * r)) → Bool) :=
      mapDist (fun x => SpaceBoundedPRGNisanZuckermanAtlas.projBitsFun K.length (5 * r)
        (SpaceBoundedPRGNisanZuckermanAtlas.projCoordFun (m := 2 ^ (5 * r)) K x))
        (SpaceBoundedPRGNisanZuckermanAtlas.distOfList A hAne hAnd)
    let Ybits : NisanZuckermanExtractorCore.Dist (Fin (K.length * (5 * r)) → Bool) :=
      mapDist (fun x => SpaceBoundedPRGNisanZuckermanAtlas.projBitsFun K.length (5 * r)
        (SpaceBoundedPRGNisanZuckermanAtlas.projCoordFun (m := 2 ^ (5 * r)) K x))
        (SpaceBoundedPRGNisanZuckermanAtlas.distOfList B hBne hBnd)
    tvDist (chorGoldreichIPDist Xbits Ybits) (unifDist Bool) ≤
      (1 : ℚ) / (2 * (2 : ℚ) ^ ((3 * r * K.length) / 2)) := by
  classical
  intro Xbits Ybits
  have hA_proj := SpaceBoundedPRGNisanZuckermanAtlas.blockMinEntropyDense_proj_hasMinEntropy
    A hAne hAnd J K hKne hKnd hKsub hDenseA
  have hB_proj := SpaceBoundedPRGNisanZuckermanAtlas.blockMinEntropyDense_proj_hasMinEntropy
    B hBne hBnd J K hKne hKnd hKsub hDenseB
  have hXmin : HasMinEntropy Xbits (4 * r * K.length) := by
    have hcomp : Xbits =
        mapDist (SpaceBoundedPRGNisanZuckermanAtlas.projBitsFun K.length (5 * r))
          (mapDist (SpaceBoundedPRGNisanZuckermanAtlas.projCoordFun (m := 2 ^ (5 * r)) K)
            (SpaceBoundedPRGNisanZuckermanAtlas.distOfList A hAne hAnd)) :=
      (mapDist_comp (SpaceBoundedPRGNisanZuckermanAtlas.projBitsFun K.length (5 * r))
        (SpaceBoundedPRGNisanZuckermanAtlas.projCoordFun (m := 2 ^ (5 * r)) K)
        (SpaceBoundedPRGNisanZuckermanAtlas.distOfList A hAne hAnd)).symm
    rw [hcomp]
    exact SpaceBoundedPRGNisanZuckermanAtlas.hasMinEntropy_mapDist_inj hA_proj
      (biw06_projBitsFun_inj K.length (5 * r))
  have hYmin : HasMinEntropy Ybits (4 * r * K.length) := by
    have hcomp : Ybits =
        mapDist (SpaceBoundedPRGNisanZuckermanAtlas.projBitsFun K.length (5 * r))
          (mapDist (SpaceBoundedPRGNisanZuckermanAtlas.projCoordFun (m := 2 ^ (5 * r)) K)
            (SpaceBoundedPRGNisanZuckermanAtlas.distOfList B hBne hBnd)) :=
      (mapDist_comp (SpaceBoundedPRGNisanZuckermanAtlas.projBitsFun K.length (5 * r))
        (SpaceBoundedPRGNisanZuckermanAtlas.projCoordFun (m := 2 ^ (5 * r)) K)
        (SpaceBoundedPRGNisanZuckermanAtlas.distOfList B hBne hBnd)).symm
    rw [hcomp]
    exact SpaceBoundedPRGNisanZuckermanAtlas.hasMinEntropy_mapDist_inj hB_proj
      (biw06_projBitsFun_inj K.length (5 * r))
  refine chor_goldreich_two_source_ip_extractor hXmin hYmin ?_
  have hmul : K.length * (5 * r) = 5 * r * K.length := by ring
  have hsum : 5 * r * K.length + 3 * r * K.length = 4 * r * K.length + 4 * r * K.length := by ring
  have hdiv : 2 * ((3 * r * K.length) / 2) ≤ 3 * r * K.length := Nat.mul_div_le _ 2
  omega

end GPWTwoSourceBridge

/-! ## Section 3: Nisan–Wigderson Distinguisher Bridge (`HardnessVsRandomnessNW`) -/

section NWDistinguisherBridge

private theorem biw06_list_filter_allFinVecs_card (n : ℕ) (P : (Fin n → Bool) → Bool) :
    ((HardnessVsRandomnessNW.allFinVecs n).filter P).length =
      ∑ v : Fin n → Bool, if P v = true then 1 else 0 := by
  classical
  have hnd : ((HardnessVsRandomnessNW.allFinVecs n).filter P).Nodup :=
    (HardnessVsRandomnessNW.allFinVecs_nodup n).filter P
  rw [← List.toFinset_card_of_nodup hnd]
  have hset : ((HardnessVsRandomnessNW.allFinVecs n).filter P).toFinset =
      Finset.univ.filter (fun v : Fin n → Bool => P v = true) := by
    ext v
    simp [HardnessVsRandomnessNW.mem_allFinVecs]
  rw [hset, Finset.card_filter]

private theorem biw06_probEvent_unif_finVec {n : ℕ} (P : (Fin n → Bool) → Bool) :
    probEvent (unifDist (Fin n → Bool)) P =
      (((HardnessVsRandomnessNW.allFinVecs n).filter P).length : ℚ) / (2 : ℚ) ^ n := by
  unfold probEvent
  have hcard : (Fintype.card (Fin n → Bool) : ℚ) = (2 : ℚ) ^ n := by
    rw [Fintype.card_pi]
    simp only [Fintype.card_bool, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    push_cast; rfl
  simp only [unifDist_apply, hcard, biw06_list_filter_allFinVecs_card, Nat.cast_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun v _ => ?_
  split_ifs <;> simp [div_eq_mul_inv]

/-- **Statistical Distance → NW Distinguisher Impossibility Bridge
(`biw06_tvDist_not_distinguishesWithInvAdv`):**
If a map `G : (Fin d → Bool) → (Fin m → Bool)` produces a distribution strictly within
`1 / invEps` total-variation distance of `unifDist (Fin m → Bool)`, then NO Boolean distinguisher
`P : (Fin m → Bool) → Bool` satisfies `HardnessVsRandomnessNW.DistinguishesWithInvAdv d m G P invEps`. -/
theorem biw06_tvDist_not_distinguishesWithInvAdv {d m invEps : ℕ}
    (G : (Fin d → Bool) → (Fin m → Bool))
    (hinv : 0 < invEps)
    (htv : tvDist (mapDist G (unifDist (Fin d → Bool))) (unifDist (Fin m → Bool)) <
      (1 : ℚ) / (invEps : ℚ))
    (P : (Fin m → Bool) → Bool) :
    ¬ HardnessVsRandomnessNW.DistinguishesWithInvAdv d m G P invEps := by
  intro hdist
  have hg : probEvent (mapDist G (unifDist (Fin d → Bool))) P =
      (HardnessVsRandomnessNW.genAcceptCount d m G P : ℚ) / (2 : ℚ) ^ d := by
    rw [probEvent_mapDist]
    exact biw06_probEvent_unif_finVec (fun z => P (G z))
  have hu : probEvent (unifDist (Fin m → Bool)) P =
      (HardnessVsRandomnessNW.acceptCount m P : ℚ) / (2 : ℚ) ^ m :=
    biw06_probEvent_unif_finVec P
  have h2d : (0 : ℚ) < (2 : ℚ) ^ d := by positivity
  have h2m : (0 : ℚ) < (2 : ℚ) ^ m := by positivity
  have hgap : (HardnessVsRandomnessNW.distinguishGap d m G P : ℚ) =
      |(HardnessVsRandomnessNW.genAcceptCount d m G P : ℚ) * (2 : ℚ) ^ m -
        (HardnessVsRandomnessNW.acceptCount m P : ℚ) * (2 : ℚ) ^ d| := by
    dsimp only [HardnessVsRandomnessNW.distinguishGap]
    split_ifs with hle
    · have hle_q : (HardnessVsRandomnessNW.acceptCount m P : ℚ) * (2 : ℚ) ^ d ≤
          (HardnessVsRandomnessNW.genAcceptCount d m G P : ℚ) * (2 : ℚ) ^ m := by
        exact_mod_cast hle
      rw [Nat.cast_sub hle, abs_of_nonneg (sub_nonneg.mpr hle_q)]
      push_cast; rfl
    · have hlt_nat : HardnessVsRandomnessNW.genAcceptCount d m G P * 2 ^ m ≤
          HardnessVsRandomnessNW.acceptCount m P * 2 ^ d := by omega
      have hlt_q : (HardnessVsRandomnessNW.genAcceptCount d m G P : ℚ) * (2 : ℚ) ^ m ≤
          (HardnessVsRandomnessNW.acceptCount m P : ℚ) * (2 : ℚ) ^ d := by
        exact_mod_cast hlt_nat
      rw [Nat.cast_sub hlt_nat, abs_of_nonpos (sub_nonpos.mpr hlt_q)]
      push_cast; ring
  have hdiff :
      (HardnessVsRandomnessNW.distinguishGap d m G P : ℚ) / ((2 : ℚ) ^ d * (2 : ℚ) ^ m) =
        |probEvent (mapDist G (unifDist (Fin d → Bool))) P -
          probEvent (unifDist (Fin m → Bool)) P| := by
    rw [hg, hu, hgap]
    have hden_pos : (0 : ℚ) < (2 : ℚ) ^ d * (2 : ℚ) ^ m := by positivity
    rw [← abs_of_pos hden_pos, ← abs_div]
    congr 1
    field_simp [ne_of_gt h2d, ne_of_gt h2m]
  have habs := abs_probEvent_sub_le_tvDist (mapDist G (unifDist (Fin d → Bool)))
    (unifDist (Fin m → Bool)) P
  have hdist_q : (2 : ℚ) ^ d * (2 : ℚ) ^ m ≤
      (invEps : ℚ) * (HardnessVsRandomnessNW.distinguishGap d m G P : ℚ) := by
    exact_mod_cast hdist
  have hinv_pos : (0 : ℚ) < (invEps : ℚ) := Nat.cast_pos.mpr hinv
  have hge : (1 : ℚ) / (invEps : ℚ) ≤
      (HardnessVsRandomnessNW.distinguishGap d m G P : ℚ) / ((2 : ℚ) ^ d * (2 : ℚ) ^ m) := by
    rw [div_le_div_iff₀ hinv_pos (by positivity)]
    linarith
  linarith

end NWDistinguisherBridge

/-! ## Section 4: Chor–Goldreich Discrepancy & Sherstov Communication Lower-Bound Bridge -/

section SherstovDiscrepancyBridge

/-- **Chor–Goldreich (`1988`) Inner-Product Rectangle Discrepancy Bound
(`biw06_ip_rectangle_discrepancy_le`):**
For every `n : ℕ` and any combinatorial rectangle `A × B ⊆ {0,1}^n × {0,1}^n`, the signed bias
of `ipBit` on `A × B` satisfies
`|∑ a ∈ A, ∑ b ∈ B, sgn (ipBit a b)| ≤ √(2 ^ n * |A| * |B|)` (and hence `≤ √(2 ^ (3 * n))`). -/
theorem biw06_ip_rectangle_discrepancy_le {n : ℕ}
    (A B : Finset (Fin n → Bool)) :
    |∑ a ∈ A, ∑ b ∈ B, SherstovApproxDegreeDualCore.sgn (ipBit a b)| ≤
      Real.sqrt ((2 : ℝ) ^ n * (A.card : ℝ) * (B.card : ℝ)) ∧
    |∑ a ∈ A, ∑ b ∈ B, SherstovApproxDegreeDualCore.sgn (ipBit a b)| ≤
      Real.sqrt ((2 : ℝ) ^ (3 * n)) := by
  have hsgn_eq : ∀ x y : Fin n → Bool,
      SherstovApproxDegreeDualCore.sgn (ipBit x y) = (walshChar x y : ℝ) := by
    intro x y
    unfold SherstovApproxDegreeDualCore.sgn walshChar
    cases ipBit x y <;> norm_num
  have hbound1 :
      |∑ a ∈ A, ∑ b ∈ B, SherstovApproxDegreeDualCore.sgn (ipBit a b)| ≤
        Real.sqrt ((2 : ℝ) ^ n * (A.card : ℝ) * (B.card : ℝ)) := by
    by_cases hA : A.Nonempty
    · by_cases hB : B.Nonempty
      · have hApos : (0 : ℚ) < (A.card : ℚ) := Nat.cast_pos.mpr hA.card_pos
        have hBpos : (0 : ℚ) < (B.card : ℚ) := Nat.cast_pos.mpr hB.card_pos
        let X := unifFinsetDist A hA
        let Y := unifFinsetDist B hB
        have hlindsey := chor_goldreich_ip_bias_sq_le X Y
        rw [colProb_unifFinsetDist A hA, colProb_unifFinsetDist B hB] at hlindsey
        have hsum_q :
            (∑ x : Fin n → Bool, ∑ y : Fin n → Bool, X.p x * Y.p y * walshChar x y) =
              (∑ a ∈ A, ∑ b ∈ B, walshChar a b) / ((A.card : ℚ) * (B.card : ℚ)) := by
          have h1 :
              (∑ x : Fin n → Bool, ∑ y : Fin n → Bool, X.p x * Y.p y * walshChar x y) =
                ∑ a ∈ A, ∑ b ∈ B, ((1 : ℚ) / (A.card : ℚ)) * ((1 : ℚ) / (B.card : ℚ)) * walshChar a b := by
            calc
              (∑ x : Fin n → Bool, ∑ y : Fin n → Bool, X.p x * Y.p y * walshChar x y)
                  = ∑ a ∈ A, ∑ y : Fin n → Bool, X.p a * Y.p y * walshChar a y := by
                    symm
                    refine Finset.sum_subset (Finset.subset_univ A) fun x _ hx => ?_
                    refine Finset.sum_eq_zero fun y _ => ?_
                    simp [X, unifFinsetDist, hx]
              _ = ∑ a ∈ A, ∑ b ∈ B, X.p a * Y.p b * walshChar a b := by
                    refine Finset.sum_congr rfl fun a _ => ?_
                    symm
                    refine Finset.sum_subset (Finset.subset_univ B) fun y _ hy => ?_
                    simp [Y, unifFinsetDist, hy]
              _ = ∑ a ∈ A, ∑ b ∈ B, ((1 : ℚ) / (A.card : ℚ)) * ((1 : ℚ) / (B.card : ℚ)) *
                    walshChar a b := by
                    refine Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => ?_
                    simp [X, Y, unifFinsetDist, ha, hb]
          rw [h1]
          calc
            ∑ a ∈ A, ∑ b ∈ B, ((1 : ℚ) / (A.card : ℚ)) * ((1 : ℚ) / (B.card : ℚ)) * walshChar a b
                = ∑ a ∈ A, ∑ b ∈ B, walshChar a b / ((A.card : ℚ) * (B.card : ℚ)) := by
                  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
            _ = (∑ a ∈ A, ∑ b ∈ B, walshChar a b) / ((A.card : ℚ) * (B.card : ℚ)) := by
                  simp_rw [← Finset.sum_div]
        rw [hsum_q] at hlindsey
        have hsq_q :
            (∑ a ∈ A, ∑ b ∈ B, walshChar a b) ^ 2 ≤ (2 : ℚ) ^ n * (A.card : ℚ) * (B.card : ℚ) := by
          rw [div_pow, div_le_iff₀ (by positivity)] at hlindsey
          have hrhs :
              (2 : ℚ) ^ n * ((1 : ℚ) / (A.card : ℚ)) * ((1 : ℚ) / (B.card : ℚ)) *
                ((A.card : ℚ) * (B.card : ℚ)) ^ 2 = (2 : ℚ) ^ n * (A.card : ℚ) * (B.card : ℚ) := by
            field_simp [ne_of_gt hApos, ne_of_gt hBpos]
          rwa [hrhs] at hlindsey
        have hsq_r :
            (|∑ a ∈ A, ∑ b ∈ B, SherstovApproxDegreeDualCore.sgn (ipBit a b)|) ^ 2 ≤
              (2 : ℝ) ^ n * (A.card : ℝ) * (B.card : ℝ) := by
          rw [sq_abs]
          simp_rw [hsgn_eq]
          exact_mod_cast hsq_q
        exact Real.le_sqrt_of_sq_le hsq_r
      · rw [Finset.not_nonempty_iff_eq_empty.mp hB]
        simp
    · rw [Finset.not_nonempty_iff_eq_empty.mp hA]
      simp
  refine ⟨hbound1, hbound1.trans (Real.sqrt_le_sqrt ?_)⟩
  have hA_le : (A.card : ℝ) ≤ (2 : ℝ) ^ n := by
    have h1 : A.card ≤ 2 ^ n := by
      have hcard := Finset.card_le_univ A
      rwa [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hcard
    exact_mod_cast h1
  have hB_le : (B.card : ℝ) ≤ (2 : ℝ) ^ n := by
    have h1 : B.card ≤ 2 ^ n := by
      have hcard := Finset.card_le_univ B
      rwa [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hcard
    exact_mod_cast h1
  have hpow : (2 : ℝ) ^ n * (2 : ℝ) ^ n * (2 : ℝ) ^ n = (2 : ℝ) ^ (3 * n) := by
    rw [← pow_add, ← pow_add]
    congr 1
    omega
  rw [← hpow]
  exact mul_le_mul (mul_le_mul_of_nonneg_left hA_le (by positivity)) hB_le (by positivity)
    (by positivity)

/-- **Unconditional Monochromatic Partition Lower Bound for Inner Product (`biw06_ip_monoRectPartition_lb`):**
Every monochromatic rectangle partition `P` of `ipBit` on `{0, 1}^n × {0, 1}^n` has size
`√(2 ^ n) ≤ P.size` (equivalently `2 ^ n ≤ P.size ^ 2`), proved directly via
`SherstovDiscrepancyAndCommLB.monoRectPartition_weighted_corr_le` and Lindsey's Lemma. -/
theorem biw06_ip_monoRectPartition_lb {n : ℕ}
    (P : DeterministicQueryLiftingCore.MonoRectPartition (ipBit (n := n))) :
    Real.sqrt ((2 : ℝ) ^ n) ≤ (P.size : ℝ) := by
  let Ψ : (Fin n → Bool) → (Fin n → Bool) → ℝ :=
    fun x y => SherstovApproxDegreeDualCore.sgn (ipBit x y)
  have hcorr := SherstovDiscrepancyAndCommLB.monoRectPartition_weighted_corr_le P Ψ
    (Real.sqrt ((2 : ℝ) ^ (3 * n))) (fun A B => (biw06_ip_rectangle_discrepancy_le A B).2)
  have hsum : ∑ x : Fin n → Bool, ∑ y : Fin n → Bool,
      Ψ x y * SherstovApproxDegreeDualCore.sgn (ipBit x y) = (2 : ℝ) ^ (2 * n) := by
    have h1 : ∀ x y : Fin n → Bool, Ψ x y * SherstovApproxDegreeDualCore.sgn (ipBit x y) = 1 := by
      intro x y
      dsimp only [Ψ]
      rw [← sq, SherstovDiscrepancyAndCommLB.sgn_sq]
    simp_rw [h1]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, nsmul_eq_mul, mul_one]
    push_cast
    rw [← pow_add]
    congr 1
    omega
  rw [hsum, abs_of_pos (by positivity)] at hcorr
  have hsq : (2 : ℝ) ^ n ≤ (P.size : ℝ) ^ 2 := by
    have hpow := pow_le_pow_left₀ (by positivity) hcorr 2
    rw [mul_pow, Real.sq_sqrt (by positivity), ← pow_mul] at hpow
    have h4 : (2 : ℝ) ^ (2 * n * 2) = (2 : ℝ) ^ (3 * n) * (2 : ℝ) ^ n := by
      rw [← pow_add]; congr 1; omega
    rw [h4] at hpow
    exact le_of_mul_le_mul_left (by linarith) (by positivity : (0 : ℝ) < (2 : ℝ) ^ (3 * n))
  exact Real.sqrt_le_iff.mpr ⟨by positivity, hsq⟩

/-- **Unconditional `(1/3)`-Error Public-Coin Randomized Communication Lower Bound for `IP_n`
(`biw06_ip_randComm_oneThird_lb`):**
Every `(1/3)`-error public-coin randomized protocol `P` computing `ipBit` on `{0, 1}^n × {0, 1}^n`
satisfies `(1 / 3) * √(2 ^ n) ≤ 2 ^ P.cost`, proved directly via
`SherstovDiscrepancyAndCommLB.randComm_generalized_discrepancy_lb` and Lindsey's Lemma. -/
theorem biw06_ip_randComm_oneThird_lb {n : ℕ}
    (P : GoosPitassiCBSLiftingEngine.RandProtocol (Fin n → Bool) (Fin n → Bool) Bool)
    (hP : P.ErrLe (fun x y v => v = ipBit x y) (1 / 3)) :
    (1 / 3 : ℝ) * Real.sqrt ((2 : ℝ) ^ n) ≤ (2 : ℝ) ^ P.cost := by
  let Ψ : (Fin n → Bool) → (Fin n → Bool) → ℝ :=
    fun x y => SherstovApproxDegreeDualCore.sgn (ipBit x y)
  have hL1 : ∑ x : Fin n → Bool, ∑ y : Fin n → Bool, |Ψ x y| ≤ (2 : ℝ) ^ (2 * n) := by
    have h1 : ∀ x y : Fin n → Bool, |Ψ x y| = 1 := fun x y =>
      SherstovDiscrepancyAndCommLB.abs_sgn_eq_one (ipBit x y)
    simp_rw [h1]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, nsmul_eq_mul, mul_one]
    push_cast
    rw [← pow_add]
    exact le_of_eq (by congr 1; omega)
  have hcorr_eq : (2 : ℝ) ^ (2 * n) ≤
      ∑ x : Fin n → Bool, ∑ y : Fin n → Bool,
        Ψ x y * SherstovApproxDegreeDualCore.sgn (ipBit x y) := by
    have h1 : ∀ x y : Fin n → Bool, Ψ x y * SherstovApproxDegreeDualCore.sgn (ipBit x y) = 1 := by
      intro x y; dsimp only [Ψ]; rw [← sq, SherstovDiscrepancyAndCommLB.sgn_sq]
    simp_rw [h1]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, nsmul_eq_mul, mul_one]
    push_cast
    rw [← pow_add]
    exact le_of_eq (by congr 1; omega)
  have hgen := SherstovDiscrepancyAndCommLB.randComm_generalized_discrepancy_lb
    (ipBit (n := n)) Ψ (Real.sqrt ((2 : ℝ) ^ (3 * n))) ((2 : ℝ) ^ (2 * n)) ((2 : ℝ) ^ (2 * n))
    (1 / 3) (fun A B => (biw06_ip_rectangle_discrepancy_le A B).2) hL1 hcorr_eq P (by norm_num) hP
  have h13 : (1 / 3 : ℝ) * (2 : ℝ) ^ (2 * n) ≤ (2 : ℝ) ^ P.cost * Real.sqrt ((2 : ℝ) ^ (3 * n)) := by
    linarith
  have hsq : ((1 / 3 : ℝ) * Real.sqrt ((2 : ℝ) ^ n)) ^ 2 ≤ ((2 : ℝ) ^ P.cost) ^ 2 := by
    have hpow := pow_le_pow_left₀ (by positivity) h13 2
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), ← pow_mul] at hpow
    have h4 : (2 : ℝ) ^ (2 * n * 2) = (2 : ℝ) ^ (3 * n) * (2 : ℝ) ^ n := by
      rw [← pow_add]; congr 1; omega
    rw [h4] at hpow
    have hcancel : (1 / 3 : ℝ) ^ 2 * (2 : ℝ) ^ n ≤ ((2 : ℝ) ^ P.cost) ^ 2 :=
      le_of_mul_le_mul_left (by linarith) (by positivity : (0 : ℝ) < (2 : ℝ) ^ (3 * n))
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    exact hcancel
  have hlhs_nn : (0 : ℝ) ≤ (1 / 3 : ℝ) * Real.sqrt ((2 : ℝ) ^ n) := by positivity
  have hrhs_nn : (0 : ℝ) ≤ (2 : ℝ) ^ P.cost := by positivity
  nlinarith

end SherstovDiscrepancyBridge

/-! ## Section 5: Four-Pillar Unified BIW (`2006`) Capstone Atlas -/

section AtlasPillars

/-- **Pillar 1 — Prime-Field Additive Combinatorics & Sum-Product Growth (`biw06_sum_product_pillar`):**
Synthesizes the full-range prime-field sum-product inequality, Glibichuk–Konyagin `A * A + A * A`
expansion and `4 • (A * A) - 4 • (A * A) = 𝔽_p` coverage, Garaev's large-set sum-product bound,
and the bilinear `A * B + C` Fourier expansion bound over `ZMod p`. -/
theorem biw06_sum_product_pillar :
    (∀ {p : ℕ} [Fact p.Prime] (A : Finset (ZMod p)),
      (0 : ZMod p) ∉ A → 2 ≤ A.card →
      (A.card : ℝ) ^ 20 * min (A.card : ℝ) ((p : ℝ) / (A.card : ℝ)) ≤
        (2 : ℝ) ^ 20 * (max ((A + A).card : ℝ) ((A * A).card : ℝ)) ^ 20) ∧
    (∀ {p : ℕ} [Fact p.Prime] (A : Finset (ZMod p)),
      2 ≤ A.card →
      (1 / 4 : ℝ) * (A.card : ℝ) ^ 5 * min ((A.card : ℝ) ^ 2) (p : ℝ) ≤
        ((A * A + A * A).card : ℝ) ^ 6) ∧
    (∀ {p : ℕ} [Fact p.Prime] (A : Finset (ZMod p)),
      p < A.card ^ 2 → 4 • (A * A) - 4 • (A * A) = Finset.univ) ∧
    (∀ {p : ℕ} [Fact p.Prime] (A : Finset (ZMod p)),
      A.Nonempty → (0 : ZMod p) ∉ A →
      min ((p : ℝ) * (A.card : ℝ) / 2) ((A.card : ℝ) ^ 4 / (4 * (p : ℝ))) ≤
        ((A + A).card : ℝ) * ((A * A).card : ℝ)) ∧
    (∀ {p : ℕ} [Fact p.Prime] (A B C : Finset (ZMod p)),
      p ^ 2 ≤ A.card * B.card * C.card → (p : ℝ) / 2 ≤ ((A * B + C).card : ℝ)) :=
  ⟨fun A h0 hA => biw06_max_sum_product_lower_bound A h0 hA,
   fun A hA => glibichuk_konyagin_prod_add_prod_growth A hA,
   fun A hA => (glibichuk_konyagin_four_products_cover_univ A hA).2,
   fun A hA h0 => garaev_sum_product_bound A hA h0,
   fun A B C h => zmod_mul_add_card_ge_half_prime A B C h⟩

/-- **Pillar 2 — Seedless BIW Extractors, 1-Source Impossibility, & Seeded LHL Bridge
(`biw06_condenser_and_seeded_bridge_pillar`):**
Synthesizes the BIW 3-source extractor (`k₁ + k₂ + k₃ > 2 log₂ p`), constant-source seedless
extraction at every rate `1/2 + δ`, Chor–Goldreich 2-source binary & prime-field IP extractors,
sharp 1-source `n - 1` impossibility, and the `NisanZuckermanExtractorCore` weak-seed Toeplitz
LHL composition bridge. -/
theorem biw06_condenser_and_seeded_bridge_pillar :
    (∀ {p k₁ k₂ k₃ : ℕ} [Fact p.Prime] {ε : ℚ}, 0 ≤ ε →
      (p : ℚ) ^ 2 ≤ 4 * ε ^ 2 * (2 : ℚ) ^ (k₁ + k₂ + k₃) →
      IsThreeSourceExtractor (biwThreeSourceMap p) k₁ k₂ k₃ ε) ∧
    (∀ {δ : ℝ}, 0 < δ →
      ∃ d : ℕ, ∀ (p : ℕ) [Fact p.Prime], 8 ≤ p →
        ∀ (xs : Fin (3 ^ (d + 1)) → NisanZuckermanExtractorCore.Dist (ZMod p)),
          (∀ i, (colProb (xs i) : ℝ) ≤ (1 / 2 : ℝ) * (p : ℝ) ^ (-(1 / 2 + δ))) →
          (tvDist (biwTreeCondense (d + 1) xs) (unifDist (ZMod p)) : ℝ) ≤
            Real.sqrt ((2 : ℝ) / (p : ℝ))) ∧
    (∀ {n k₁ k₂ e : ℕ}, n + 2 * e ≤ k₁ + k₂ →
      IsTwoSourceExtractor (fun xy : (Fin n → Bool) × (Fin n → Bool) => ipBit xy.1 xy.2)
        k₁ k₂ ((1 : ℚ) / (2 * (2 : ℚ) ^ e))) ∧
    (∀ {n : ℕ}, 1 ≤ n → ∀ f : (Fin n → Bool) → Bool,
      ∃ (D : NisanZuckermanExtractorCore.Dist (Fin n → Bool)) (b : Bool),
        HasMinEntropy D (n - 1) ∧ mapDist f D = diracDist b ∧
        tvDist (mapDist f D) (unifDist Bool) = (1 : ℚ) / 2) ∧
    (∀ {m n : ℕ}
      (S : NisanZuckermanExtractorCore.Dist ((Fin (m + n) → Bool) × (Fin m → Bool)))
      (D : NisanZuckermanExtractorCore.Dist (Fin n → Bool))
      {ε₁ ε₂ : ℚ}, 0 ≤ ε₂ →
      tvDist S (unifDist ((Fin (m + n) → Bool) × (Fin m → Bool))) ≤ ε₁ →
      (2 : ℚ) ^ m * colProb D ≤ 4 * ε₂ ^ 2 →
      tvDist
        (mapDist (fun sd : ((Fin (m + n) → Bool) × (Fin m → Bool)) × (Fin n → Bool) =>
          (sd.1, toeplitzHash (m := m) (n := n) sd.1 sd.2)) (prodDist S D))
        (unifDist (((Fin (m + n) → Bool) × (Fin m → Bool)) × (Fin m → Bool))) ≤ ε₁ + ε₂) :=
  ⟨fun hε hp => biw06_three_source_extractor hε hp,
   fun hδ => biw06_constant_rate_above_half_extractor hδ,
   fun hp => chor_goldreich_ip_isTwoSourceExtractor hp,
   fun hn f => biw06_one_source_extractor_impossible hn f,
   fun {_ _} S D {_ _} hε₂ hS hD => biw06_seed_to_toeplitz_lhl_bridge S D hε₂ hS hD⟩

/-- **Pillar 3 — GPW Block Min-Entropy & Nisan–Wigderson Distinguisher Bridges
(`biw06_gpw_and_nw_bridge_pillar`):**
Unites the GPW two-source IP extraction bridge (`SpaceBoundedPRGNisanZuckermanAtlas`), the
statistical-distance-to-NW-distinguisher bridge (`HardnessVsRandomnessNW`), and the conditional
hardness-vs-randomness PRG contrast (`HardnessVsRandomnessNW.hardness_vs_randomness_synthesis`). -/
theorem biw06_gpw_and_nw_bridge_pillar :
    (∀ {N r : ℕ}
      (A B : List (TreeCPDensityCore.XDom N (2 ^ (5 * r))))
      (hAne : A ≠ []) (hAnd : A.Nodup) (hBne : B ≠ []) (hBnd : B.Nodup)
      (J K : List (Fin N)), K ≠ [] → K.Nodup → (∀ v ∈ K, v ∈ J) →
      GPWBlockMinEntropyDensityRestore.BlockMinEntropyDense 4 5 A J →
      GPWBlockMinEntropyDensityRestore.BlockMinEntropyDense 4 5 B J →
      let Xbits : NisanZuckermanExtractorCore.Dist (Fin (K.length * (5 * r)) → Bool) :=
        mapDist (fun x => SpaceBoundedPRGNisanZuckermanAtlas.projBitsFun K.length (5 * r)
          (SpaceBoundedPRGNisanZuckermanAtlas.projCoordFun (m := 2 ^ (5 * r)) K x))
          (SpaceBoundedPRGNisanZuckermanAtlas.distOfList A hAne hAnd)
      let Ybits : NisanZuckermanExtractorCore.Dist (Fin (K.length * (5 * r)) → Bool) :=
        mapDist (fun x => SpaceBoundedPRGNisanZuckermanAtlas.projBitsFun K.length (5 * r)
          (SpaceBoundedPRGNisanZuckermanAtlas.projCoordFun (m := 2 ^ (5 * r)) K x))
          (SpaceBoundedPRGNisanZuckermanAtlas.distOfList B hBne hBnd)
      tvDist (chorGoldreichIPDist Xbits Ybits) (unifDist Bool) ≤
        (1 : ℚ) / (2 * (2 : ℚ) ^ ((3 * r * K.length) / 2))) ∧
    (∀ {d m invEps : ℕ} (G : (Fin d → Bool) → (Fin m → Bool)),
      0 < invEps →
      tvDist (mapDist G (unifDist (Fin d → Bool))) (unifDist (Fin m → Bool)) <
        (1 : ℚ) / (invEps : ℚ) →
      ∀ P : (Fin m → Bool) → Bool,
        ¬ HardnessVsRandomnessNW.DistinguishesWithInvAdv d m G P invEps) ∧
    (∀ {q ℓ a : ℕ} (hprime : Nat.Prime q) (hq : ℓ ≤ q),
      HardnessVsRandomnessNW.IsNWDesign (q ^ (a + 1)) (q ^ 2) ℓ a
        (HardnessVsRandomnessNW.polyNWDesign q ℓ a hq hprime.pos)) :=
  ⟨fun A B hAne hAnd hBne hBnd J K hKne hKnd hKsub hDA hDB =>
     biw06_gpw_two_source_ip_bridge A B hAne hAnd hBne hBnd J K hKne hKnd hKsub hDA hDB,
   fun G hinv htv P => biw06_tvDist_not_distinguishesWithInvAdv G hinv htv P,
   fun hprime hq => HardnessVsRandomnessNW.hardness_vs_randomness_synthesis.1 hprime hq⟩

/-- **Pillar 4 — Chor–Goldreich IP Discrepancy & Sherstov Communication Bridge
(`biw06_chor_goldreich_discrepancy_bridge_pillar`):**
Unites inner-product rectangle discrepancy, unconditional monochromatic-partition and
`(1/3)`-error public-coin randomized communication lower bounds for `IP_n`, and Sherstov's
unconditional `PARITY_n` Pattern Matrix randomized, sign-rank, and `PP^{cc}` lower bounds. -/
theorem biw06_chor_goldreich_discrepancy_bridge_pillar :
    (∀ {n : ℕ} (A B : Finset (Fin n → Bool)),
      |∑ a ∈ A, ∑ b ∈ B, SherstovApproxDegreeDualCore.sgn (ipBit a b)| ≤
        Real.sqrt ((2 : ℝ) ^ n * (A.card : ℝ) * (B.card : ℝ))) ∧
    (∀ {n : ℕ} (P : DeterministicQueryLiftingCore.MonoRectPartition (ipBit (n := n))),
      Real.sqrt ((2 : ℝ) ^ n) ≤ (P.size : ℝ)) ∧
    (∀ {n : ℕ} (P : GoosPitassiCBSLiftingEngine.RandProtocol (Fin n → Bool) (Fin n → Bool) Bool),
      P.ErrLe (fun x y v => v = ipBit x y) (1 / 3) →
      (1 / 3 : ℝ) * Real.sqrt ((2 : ℝ) ^ n) ≤ (2 : ℝ) ^ P.cost) ∧
    (∀ {n t : ℕ}, 1 ≤ n → 0 < t →
      ∀ P : GoosPitassiCBSLiftingEngine.RandProtocol
          (SherstovPatternMatrixSpectrumCore.PMRow n t)
          (SherstovPatternMatrixSpectrumCore.PMCol n t) Bool,
        P.ErrLe (fun x vw v =>
          v = SherstovApproxDegreeDualCore.parityBool
            (SherstovPatternMatrixSpectrumCore.pmExtract x vw)) (1 / 3) →
        (t : ℝ) ^ n < 225 * (4 : ℝ) ^ (55 * P.cost) ∧
        (n : ℝ) * Real.logb 2 t - Real.logb 2 225 < 110 * (P.cost : ℝ)) :=
  ⟨fun A B => (biw06_ip_rectangle_discrepancy_le A B).1,
   fun P => biw06_ip_monoRectPartition_lb P,
   fun P hP => biw06_ip_randComm_oneThird_lb P hP,
   fun hn ht => (SherstovDiscrepancyAndCommLB.parity_patternMatrix_unconditional_lb hn ht).1⟩

/-- **Multi-Source Extractors & BIW (`2006`) Grand Capstone Atlas
(`multi_source_extractor_biw06_atlas`):**
Master synthesis combining prime-field sum-product expansion (`M1`), `X * Y + Z` three-source and
constant-rate `> 1/2` ternary-tree seedless extractors (`M2`–`M3`), Chor–Goldreich two-source
extractors & 1-source impossibility (`M3`), and all four verified bridges to
`NisanZuckermanExtractorCore`, `SpaceBoundedPRGNisanZuckermanAtlas`, `HardnessVsRandomnessNW`,
and `SherstovDiscrepancyAndCommLB`. -/
theorem multi_source_extractor_biw06_atlas :
    (∀ {p : ℕ} [Fact p.Prime] (A : Finset (ZMod p)),
      (0 : ZMod p) ∉ A → 2 ≤ A.card →
      (A.card : ℝ) ^ 20 * min (A.card : ℝ) ((p : ℝ) / (A.card : ℝ)) ≤
        (2 : ℝ) ^ 20 * (max ((A + A).card : ℝ) ((A * A).card : ℝ)) ^ 20) ∧
    (∀ {p k₁ k₂ k₃ : ℕ} [Fact p.Prime] {ε : ℚ}, 0 ≤ ε →
      (p : ℚ) ^ 2 ≤ 4 * ε ^ 2 * (2 : ℚ) ^ (k₁ + k₂ + k₃) →
      IsThreeSourceExtractor (biwThreeSourceMap p) k₁ k₂ k₃ ε) ∧
    (∀ {δ : ℝ}, 0 < δ →
      ∃ d : ℕ, ∀ (p : ℕ) [Fact p.Prime], 8 ≤ p →
        ∀ (xs : Fin (3 ^ (d + 1)) → NisanZuckermanExtractorCore.Dist (ZMod p)),
          (∀ i, (colProb (xs i) : ℝ) ≤ (1 / 2 : ℝ) * (p : ℝ) ^ (-(1 / 2 + δ))) →
          (tvDist (biwTreeCondense (d + 1) xs) (unifDist (ZMod p)) : ℝ) ≤
            Real.sqrt ((2 : ℝ) / (p : ℝ))) ∧
    (∀ {n k₁ k₂ e : ℕ}, n + 2 * e ≤ k₁ + k₂ →
      IsTwoSourceExtractor (fun xy : (Fin n → Bool) × (Fin n → Bool) => ipBit xy.1 xy.2)
        k₁ k₂ ((1 : ℚ) / (2 * (2 : ℚ) ^ e))) ∧
    (∀ {n : ℕ}, 1 ≤ n → ∀ f : (Fin n → Bool) → Bool,
      ∃ (D : NisanZuckermanExtractorCore.Dist (Fin n → Bool)) (b : Bool),
        HasMinEntropy D (n - 1) ∧ mapDist f D = diracDist b ∧
        tvDist (mapDist f D) (unifDist Bool) = (1 : ℚ) / 2) ∧
    (∀ {n : ℕ} (P : GoosPitassiCBSLiftingEngine.RandProtocol (Fin n → Bool) (Fin n → Bool) Bool),
      P.ErrLe (fun x y v => v = ipBit x y) (1 / 3) →
      (1 / 3 : ℝ) * Real.sqrt ((2 : ℝ) ^ n) ≤ (2 : ℝ) ^ P.cost) :=
  ⟨biw06_sum_product_pillar.1,
   biw06_condenser_and_seeded_bridge_pillar.1,
   biw06_condenser_and_seeded_bridge_pillar.2.1,
   biw06_condenser_and_seeded_bridge_pillar.2.2.1,
   biw06_condenser_and_seeded_bridge_pillar.2.2.2.1,
   biw06_chor_goldreich_discrepancy_bridge_pillar.2.2.1⟩

end AtlasPillars

end PNP.MultiSourceExtractorBIW06Atlas
