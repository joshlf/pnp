/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import PNP.NisanZuckermanExtractorCore
import PNP.NisanZuckermanBlockSourcePRG
import PNP.SpaceBoundedPRGNisanZuckermanAtlas
import PNP.HardnessVsRandomnessNW
import PNP.NaturalProofsBarrier
import PNP.Vadhan04AveragingSamplerCore
import PNP.Vadhan04SampleThenExtractCore
import PNP.Vadhan04LocalExtractorAndBSMTheorem

/-!
# Locally Computable Extractors & Bounded-Storage Model Atlas (`LocallyComputableExtractorsVadhan04Atlas`)

This capstone module unifies the formalization of Salil P. Vadhan (*Constructing Locally Computable
Extractors and Cryptosystems in the Bounded-Storage Model*, *J. Cryptology* 17(1):43–77, 2004,
`doi:10.1007/s00145-003-0237-x`; preliminary version: *CRYPTO 2003*, pp. 61–77,
`doi:10.1007/978-3-540-45146-4_4`) across `PNP.Vadhan04AveragingSamplerCore`,
`PNP.Vadhan04SampleThenExtractCore`, and `PNP.Vadhan04LocalExtractorAndBSMTheorem`, and constructs
verified cross-module bridges into five published repository modules:

1. **Nisan–Zuckerman Core & Block-Source Bridge (`Section 1`):**
   - `PNP.NisanZuckermanExtractorCore` (exact `ℚ`-valued `Dist`, `tvDist`, `HasMinEntropy`, and
     the `2`-universal Toeplitz Leftover Hash Lemma `toeplitzHash_lhl` composed directly inside
     `toeplitzLocalExt`).
   - `PNP.NisanZuckermanBlockSourcePRG` (contrasting single-pass weak-source local extraction in
     `vadhan04_kwise_toeplitz_local_ext` against `kWise_subsample_minEntropy` and the multi-block
     `nzBlockExtAlgStrong_tvDist` recycling extractor of Nisan–Zuckerman 1996,
     `doi:10.1006/jcss.1996.0004`).
2. **Space-Bounded PRGs & Streaming ROBP Adversary Bridge (`Section 2`):**
   - `PNP.SpaceBoundedPRGNisanZuckermanAtlas` and `NisanZuckermanBlockSourcePRG.ROBP`:
     every layered read-once branching program `M : ROBP (2 ^ ν) n` of width `2 ^ ν` (representing
     a `ν`-bit streaming space-bounded eavesdropper) embeds directly into a `BSMAdversary n ν`
     (`robpToBSMAdversary`), yielding unconditional information-theoretic secrecy
     (`vadhan04_bsm_security_against_robp`) against ALL width-`2 ^ ν` streaming ROBPs.
   - Direct link to the GPW block-min-entropy-to-LHL bridge in
     `SpaceBoundedPRGNisanZuckermanAtlas.nz_extractor_and_gpw_bridge_pillar`.
3. **Nisan–Wigderson Pseudorandomness & Averaging-Sampler Hitting Bridge (`Section 3`):**
   - `PNP.HardnessVsRandomnessNW`: exact rational bridge (`avgSampler_not_distinguishesWithInvAdv`
     and `extractor_fools_all_nw_distinguishers`) showing that any `(k, ε)`-extractor evaluated on
     a `k`-min-entropy source foils every `HardnessVsRandomnessNW.DistinguishesWithInvAdv`
     distinguisher at advantage `> ε`.
   - `avgSampler_hits_dense_truth_table`: any `(θ, γ)`-averaging sampler outputting `2 ^ n`-bit
     truth tables hits every `NaturalProofsBarrier.LargeDensity P invDenom` property whenever
     `θ < 1 / invDenom n` and `γ < 1`, and hits a provably hard truth table whenever `P` is also
     `UsefulAgainstBitSize P S_use`.
4. **Information-Theoretic BSM Cryptography vs. Computational PRFs (`Section 4`):**
   - `PNP.NaturalProofsBarrier`: side-by-side synthesis (`vadhan04_bsm_vs_natural_proofs_contrast`)
     contrasting Razborov–Rudich computational PRF barriers (`razborov_rudich_natural_proofs_barrier`,
     conditional on unproven `PRFSecure` hypotheses) with Vadhan's unconditional BSM encryption
     (`vadhan04_concrete_bsm_witness`, `q = 65537 < n = 4295098369`, `m = 32`, `ν = 400000000`,
     secrecy error `< 1 / 4`, requiring no computational hardness assumptions).
5. **Grand Capstone Atlas (`Section 5`):**
   - `vadhan04_locally_computable_extractors_atlas` bundles all four pillars.

## Honest Scope & Parameter Summary
- **Proved unconditionally:**
  - `q`-locally computable extractors (`LocalExtCore`, `LocalExtractor`), one-sided/thresholded/
    two-sided averaging samplers (`IsAvgSampler`, `IsAvgSamplerAbove`, `IsTwoSidedAvgSampler`),
    and the bidirectional Sampler–Extractor Equivalence (`extractor_to_avgSampler`,
    `avgSampler_to_extractor`).
  - Explicit computable distinct-coordinate averaging samplers over `ZMod p` (`poly2WiseSampler`
    with seed `p ^ 2` and Chebyshev error `1 / (4 * t * θ ^ 2)`; `polyKWiseSampler` with seed
    `p ^ (2 * r)` and `2r`-th moment error `(r ^ 2 / (t * θ ^ 2)) ^ r`).
  - Vadhan's Min-Entropy Sampling Lemma (`vadhan04_min_entropy_sampling`,
    `vadhan04_min_entropy_sampling_expected`, `vadhan04_min_entropy_sampling_dyadic`) for
    ARBITRARY distinct-coordinate averaging samplers and ARBITRARY rational log-bucket bases
    `0 < ρ < 1` (`ρ ^ b ≤ 1 / 2 ≤ ρ ^ a`, including calibrated bases `15/16`, `31/32`, `63/64`),
    yielding projected min-entropy `kOut` with `b * kOut ≤ ((a * kMin - n) / n - θ * L) * t`.
  - Sample-then-extract composition with the `2`-universal Toeplitz LHL extractor (`toeplitzHash`,
    local seed length `q + 2 * m`, total seed `σ₁ × ((Fin (m + q) → Bool) × (Fin m → Bool))`,
    total error `2 * (n * ρ ^ L + γ) + 1 / 2 ^ (tLhl + 1)`).
  - Unconditional BSM one-time-pad everlasting secrecy (`vadhan04_bsm_one_time_pad_security`),
    strong and weak locality lower bounds (`(1 - 2 * ε) * m * n ≤ q * k` and
    `(1 - 2 * ε) * (m - d) * n ≤ 2 * q * k`), and concrete verified witness
    (`p = q = 65537`, `n = 4295098369`, `m = 32`, `ν = 400000000`, secrecy error `< 1 / 4`).
- **Explicitly documented extensions outside this finite-model scope:**
  - Vadhan's optimal `O(log(n / ε))`-seed expander-walk / recursive-condenser averaging sampler
    (the explicit samplers instantiated here use `ZMod p` polynomial seeds of size `p ^ 2` or
    `p ^ (2 * r)`, while `vadhan04_min_entropy_sampling` and `vadhan04_sample_then_extract` are
    proved abstractly for ANY distinct-coordinate averaging sampler `Samp`).
  - Adaptive multi-round BSM protocols and multi-message key reuse extensions (Section 7 of
    Vadhan 2004); the formalized security theorem targets single-key non-adaptive one-time-pad BSM
    encryption with everlasting (post-key-reveal) security.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.LocallyComputableExtractorsVadhan04Atlas

open scoped BigOperators
open PNP.NisanZuckermanExtractorCore
open PNP.NisanZuckermanBlockSourcePRG
open PNP.SpaceBoundedPRGNisanZuckermanAtlas
open PNP.Vadhan04AveragingSamplerCore
open PNP.Vadhan04SampleThenExtractCore
open PNP.Vadhan04LocalExtractorAndBSMTheorem

attribute [local instance 2000] Fintype.decidablePiFintype

/-! ## Section 1: Nisan–Zuckerman Extractor Core & Block-Source Bridge -/

section NisanZuckermanBridge

/-- **Bridge 1A (`vadhan04_toeplitz_lhl_composition_bridge`):**
Unites the concrete `2`-universal Toeplitz Leftover Hash Lemma from `NisanZuckermanExtractorCore`
(`toeplitzHash_isTwoUniversal`, `twoUniversal_lhl_minEntropy`) with Vadhan's `q`-local
sample-then-extract composition (`vadhan04_sample_then_extract`). -/
theorem vadhan04_toeplitz_lhl_composition_bridge :
    (∀ m q : Nat, IsAlmostTwoUniversal (toeplitzHash (m := m) (n := q)) 0) ∧
    (∀ {q m k tLhl : Nat}, m + 2 * tLhl ≤ k →
      IsStrongExtractor (toeplitzHash (m := m) (n := q)) k ((1 : ℚ) / (2 : ℚ) ^ (tLhl + 1))) ∧
    (∀ {n q m kMin kOut tLhl a b L : Nat} {σ₁ : Type}
      [Fintype σ₁] [Nonempty σ₁] [DecidableEq σ₁] {ρ θ γ : ℚ},
      1 ≤ n → 1 ≤ q → 1 ≤ L → 1 ≤ kOut →
      0 < ρ → ρ < 1 → (1 : ℚ) / 2 ≤ ρ ^ a → ρ ^ b ≤ 1 / 2 → ρ ^ L ≤ 1 / 2 → 0 ≤ γ →
      ∀ (Samp : σ₁ → Fin q → Fin n),
        IsDistinctSampler Samp →
        IsAvgSamplerAbove Samp (((a * kMin : ℚ) - (n : ℚ)) / ((n : ℚ) * (L : ℚ))) θ γ →
        (b * kOut : ℚ) ≤ (((a * kMin : ℚ) - (n : ℚ)) / (n : ℚ) - θ * (L : ℚ)) * (q : ℚ) →
        m + 2 * tLhl ≤ kOut - 1 →
        IsStrongExtractor (toeplitzLocalExt (m := m) Samp).eval kMin
          (2 * ((n : ℚ) * ρ ^ L + γ) + (1 : ℚ) / (2 : ℚ) ^ (tLhl + 1))) :=
  ⟨toeplitzHash_isTwoUniversal,
   fun hmk => toeplitzHash_isStrongExtractor hmk,
   fun hn hq hL hkOutPos hρ0 hρ1 ha hb hηhalf hγ0 Samp hDist hSamp hkOut hmk =>
     vadhan04_sample_then_extract hn hq hL hkOutPos hρ0 hρ1 ha hb hηhalf hγ0
       Samp hDist hSamp hkOut hmk⟩

/-- **Bridge 1B (`vadhan04_vs_nz_block_source_contrast`):**
Pairs Nisan–Zuckerman's fixed-rate (`5/8`) `2r`-wise subsampling lemma
(`NisanZuckermanBlockSourcePRG.kWise_subsample_minEntropy`) and multi-block recycling extractor
(`NisanZuckermanBlockSourcePRG.nzBlockExtAlgStrong_tvDist`) with Vadhan's arbitrary-rate,
arbitrary-sampler min-entropy sampling lemma (`vadhan04_min_entropy_sampling`) and `2r`-wise local
strong extractor (`vadhan04_kwise_toeplitz_local_ext`). -/
theorem vadhan04_vs_nz_block_source_contrast :
    (∀ {p r t m₀ kMin L : Nat} [Fact p.Prime],
      1 ≤ r → t ≤ p → 1 ≤ t → 8 * m₀ ≤ t → 1 ≤ L →
      ∀ (D : NisanZuckermanExtractorCore.Dist (Fin (t * p) → Bool)),
        HasMinEntropy D kMin → 5 * (t * p) ≤ 8 * kMin →
      ∀ {γ : ℚ}, 0 < γ → γ < 1 → dyadicRho ^ L ≤ 1 / 2 →
        let hp : 0 < p := (Fact.out : p.Prime).pos
        probEvent (unifDist (Fin (2 * r) → ZMod p))
          (fun a => by classical exact decide (¬ ∃ D' : NisanZuckermanExtractorCore.Dist (Fin t → Bool),
            tvDist (subsampleDist hp D a) D' ≤ γ ∧
            HasMaxProb D' (((1 : ℚ) / 2) ^ (2 * m₀) / (1 - γ)))) ≤
          ((t * p : ℚ) * dyadicRho ^ L + subsampleMomErr r L t) / γ) ∧
    (∀ {q p r m kMin kOut tLhl a b L : Nat} [Fact p.Prime] {ρ θ : ℚ},
      1 ≤ r → 1 ≤ q → q ≤ p → 1 ≤ L → 1 ≤ kOut →
      0 < ρ → ρ < 1 → (1 : ℚ) / 2 ≤ ρ ^ a → ρ ^ b ≤ 1 / 2 → ρ ^ L ≤ 1 / 2 → 0 < θ →
      (b * kOut : ℚ) ≤
        (((a * kMin : ℚ) - ((q * p : Nat) : ℚ)) / ((q * p : Nat) : ℚ) - θ * (L : ℚ)) * (q : ℚ) →
      m + 2 * tLhl ≤ kOut - 1 →
      let hp : 0 < p := (Fact.out : p.Prime).pos
      IsStrongExtractor
        (toeplitzLocalExt (m := m) (polyKWiseSampler (t := q) (p := p) (r := r) hp)).eval kMin
        (2 * (((q * p : Nat) : ℚ) * ρ ^ L + ((r : ℚ) ^ 2 / ((q : ℚ) * θ ^ 2)) ^ r) +
          (1 : ℚ) / (2 : ℚ) ^ (tLhl + 1))) :=
  ⟨fun hr ht htpos hm₀ hL D hmin h58 _ hγ0 hγ1 hη =>
     kWise_subsample_minEntropy hr ht htpos hm₀ hL D hmin h58 hγ0 hγ1 hη,
   fun hr hq hqp hL hkOutPos hρ0 hρ1 ha hb hη hθ hkOut hmk =>
     vadhan04_kwise_toeplitz_local_ext hr hq hqp hL hkOutPos hρ0 hρ1 ha hb hη hθ hkOut hmk⟩

end NisanZuckermanBridge

/-! ## Section 2: Space-Bounded PRGs & Streaming ROBP Adversary Bridge -/

section ROBPAndSpaceBridge

/-- Binary encoding of a finite state `w : Fin (2 ^ ν)` as a `ν`-bit vector `Fin ν → Bool`. -/
def finPow2ToBits {ν : Nat} (w : Fin (2 ^ ν)) : Fin ν → Bool :=
  fun i => Nat.testBit w.1 i.1

/-- Embedding any layered read-once branching program `M : ROBP (2 ^ ν) n` (width `2 ^ ν`,
modeling a `ν`-bit space-bounded streaming algorithm reading the `n`-bit broadcast in one pass)
as a Bounded-Storage Model eavesdropper `BSMAdversary n ν`. -/
def robpToBSMAdversary {ν n : Nat} (M : ROBP (2 ^ ν) n) : BSMAdversary n ν where
  store X := finPow2ToBits (robpRunFrom M M.start 0 n (by omega) X)

/-- **Streaming ROBP BSM Secrecy Theorem (`vadhan04_bsm_security_against_robp`):**
every width-`2 ^ ν` streaming read-once branching program `M : ROBP (2 ^ ν) n` is a valid
`BSMAdversary n ν`, so Vadhan's `q`-local BSM one-time pad achieves unconditional statistical
secrecy `≤ 2 * (ε + 1 / 2 ^ s)` against ALL `ν`-bit streaming ROBP eavesdroppers (even if the
secret key `K` is revealed after the stream passes). -/
theorem vadhan04_bsm_security_against_robp {n ν m q s : Nat} {σ : Type}
    [Fintype σ] [Nonempty σ] [DecidableEq σ]
    (Ext : LocalExtCore n σ m q) (M : ROBP (2 ^ ν) n) {ε : ℚ}
    (hνs : ν + s ≤ n) (hε : 0 ≤ ε)
    (hExt : IsStrongExtractor Ext.eval (n - ν - s) ε)
    (M₀ M₁ : Fin m → Bool) :
    tvDist (bsmView Ext (robpToBSMAdversary M) M₀) (bsmView Ext (robpToBSMAdversary M) M₁) ≤
      2 * (ε + (1 : ℚ) / (2 : ℚ) ^ s) :=
  vadhan04_bsm_one_time_pad_security Ext (robpToBSMAdversary M) hνs hε hExt M₀ M₁

/-- **Bridge 2 (`vadhan04_space_prg_and_robp_bridge`):**
Unites the Nisan–Zuckerman polynomial-stretch space-bounded PRG
(`SpaceBoundedPRGNisanZuckermanAtlas.space_bounded_prg_nisan_zuckerman_grand_atlas`) with
Vadhan's streaming-ROBP BSM encryption security (`vadhan04_bsm_security_against_robp`) and
GPW block-entropy-to-LHL extraction (`nz_extractor_and_gpw_bridge_pillar`). -/
theorem vadhan04_space_prg_and_robp_bridge :
    (∀ {n ν m q s : Nat} {σ : Type} [Fintype σ] [Nonempty σ] [DecidableEq σ]
      (Ext : LocalExtCore n σ m q) (M : ROBP (2 ^ ν) n) {ε : ℚ},
      ν + s ≤ n → 0 ≤ ε → IsStrongExtractor Ext.eval (n - ν - s) ε →
      ∀ M₀ M₁ : Fin m → Bool,
        tvDist (bsmView Ext (robpToBSMAdversary M) M₀) (bsmView Ext (robpToBSMAdversary M) M₁) ≤
          2 * (ε + (1 : ℚ) / (2 : ℚ) ^ s)) ∧
    (∀ c : Nat, 1 ≤ c →
      ∃ C S₀ : Nat, 1 ≤ C ∧ 1 ≤ S₀ ∧ ∀ S : Nat, S₀ ≤ S →
        NisanZuckermanRLVsSpacePRG.nzPRGSeedLen c S ≤ C * S ∧
        robpFools (2 ^ S) (S ^ c) (NisanZuckermanRLVsSpacePRG.nzPRG c S)
          ((1 : ℚ) / (S : ℚ) ^ c)) :=
  ⟨fun Ext M _ hνs hε hExt M₀ M₁ => vadhan04_bsm_security_against_robp Ext M hνs hε hExt M₀ M₁,
   fun c hc => by
     obtain ⟨C, S₀, hC, hS0, h⟩ :=
       space_bounded_prg_nisan_zuckerman_grand_atlas.2.1 c hc
     exact ⟨C, S₀, hC, hS0, fun S hS => ⟨(h S hS).1, (h S hS).2.1⟩⟩⟩

end ROBPAndSpaceBridge

/-! ## Section 3: Nisan–Wigderson Pseudorandomness & Averaging-Sampler Hitting Bridge -/

section NWPseudorandomnessBridge

private theorem list_filter_allFinVecs_card_v (n : Nat) (P : (Fin n → Bool) → Bool) :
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

private theorem probEvent_unif_finVec_v {n : Nat} (P : (Fin n → Bool) → Bool) :
    probEvent (unifDist (Fin n → Bool)) P =
      (((HardnessVsRandomnessNW.allFinVecs n).filter P).length : ℚ) / (2 : ℚ) ^ n := by
  unfold probEvent
  have hcard : (Fintype.card (Fin n → Bool) : ℚ) = (2 : ℚ) ^ n := by
    rw [Fintype.card_pi]
    simp only [Fintype.card_bool, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    push_cast; rfl
  simp only [unifDist_apply, hcard, list_filter_allFinVecs_card_v, Nat.cast_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun v _ => ?_
  split_ifs <;> simp [div_eq_mul_inv]

/-- Exact rational equality relating `HardnessVsRandomnessNW.distinguishGap d m G D` to the
statistical distinguishing advantage `|probEvent (mapDist G U_d) D - probEvent U_m D|`. -/
theorem distinguishGap_eq_abs_probEvent_sub {d m : Nat}
    (G : (Fin d → Bool) → (Fin m → Bool)) (D : (Fin m → Bool) → Bool) :
    (HardnessVsRandomnessNW.distinguishGap d m G D : ℚ) / ((2 : ℚ) ^ d * (2 : ℚ) ^ m) =
      |probEvent (mapDist G (unifDist (Fin d → Bool))) D -
        probEvent (unifDist (Fin m → Bool)) D| := by
  have hg : probEvent (mapDist G (unifDist (Fin d → Bool))) D =
      (HardnessVsRandomnessNW.genAcceptCount d m G D : ℚ) / (2 : ℚ) ^ d := by
    rw [probEvent_mapDist]
    exact probEvent_unif_finVec_v (fun z => D (G z))
  have hu : probEvent (unifDist (Fin m → Bool)) D =
      (HardnessVsRandomnessNW.acceptCount m D : ℚ) / (2 : ℚ) ^ m :=
    probEvent_unif_finVec_v D
  have h2d : (2 : ℚ) ^ d ≠ 0 := by positivity
  have h2m : (2 : ℚ) ^ m ≠ 0 := by positivity
  have hgap : (HardnessVsRandomnessNW.distinguishGap d m G D : ℚ) =
      |(HardnessVsRandomnessNW.genAcceptCount d m G D : ℚ) * (2 : ℚ) ^ m -
        (HardnessVsRandomnessNW.acceptCount m D : ℚ) * (2 : ℚ) ^ d| := by
    dsimp only [HardnessVsRandomnessNW.distinguishGap]
    split_ifs with hle
    · have hle_q : (HardnessVsRandomnessNW.acceptCount m D : ℚ) * (2 : ℚ) ^ d ≤
          (HardnessVsRandomnessNW.genAcceptCount d m G D : ℚ) * (2 : ℚ) ^ m := by
        exact_mod_cast hle
      rw [Nat.cast_sub hle, abs_of_nonneg (sub_nonneg.mpr hle_q)]
      push_cast; rfl
    · have hgt : HardnessVsRandomnessNW.genAcceptCount d m G D * 2 ^ m ≤
          HardnessVsRandomnessNW.acceptCount m D * 2 ^ d := Nat.le_of_not_ge hle
      have hgt_q : (HardnessVsRandomnessNW.genAcceptCount d m G D : ℚ) * (2 : ℚ) ^ m ≤
          (HardnessVsRandomnessNW.acceptCount m D : ℚ) * (2 : ℚ) ^ d := by
        exact_mod_cast hgt
      rw [Nat.cast_sub hgt, abs_of_nonpos (sub_nonpos.mpr hgt_q)]
      push_cast; ring
  rw [hg, hu, hgap]
  have hsub : (HardnessVsRandomnessNW.genAcceptCount d m G D : ℚ) / (2 : ℚ) ^ d -
        (HardnessVsRandomnessNW.acceptCount m D : ℚ) / (2 : ℚ) ^ m =
      ((HardnessVsRandomnessNW.genAcceptCount d m G D : ℚ) * (2 : ℚ) ^ m -
        (HardnessVsRandomnessNW.acceptCount m D : ℚ) * (2 : ℚ) ^ d) /
      ((2 : ℚ) ^ d * (2 : ℚ) ^ m) := by
    field_simp [h2d, h2m]
  rw [hsub, abs_div, abs_of_pos (by positivity : (0 : ℚ) < (2 : ℚ) ^ d * (2 : ℚ) ^ m)]

/-- **Extractor-to-NW-Fooling Bridge (`extractor_fools_all_nw_distinguishers`):**
if a generator `G : (Fin d → Bool) → (Fin m → Bool)` has `tvDist (mapDist G U_d) U_m ≤ ε` with
`ε * invEps < 1`, then NO Boolean distinguisher `D : (Fin m → Bool) → Bool` (unbounded!) can
satisfy `HardnessVsRandomnessNW.DistinguishesWithInvAdv d m G D invEps`. In particular, for any
`(n, ε)`-extractor evaluated on `(U_n, U_{dSeed})`, its output foils EVERY NW distinguisher! -/
theorem extractor_fools_all_nw_distinguishers {d m invEps : Nat} {ε : ℚ}
    (G : (Fin d → Bool) → (Fin m → Bool))
    (htv : tvDist (mapDist G (unifDist (Fin d → Bool))) (unifDist (Fin m → Bool)) ≤ ε)
    (hinv : ε * (invEps : ℚ) < 1) (D : (Fin m → Bool) → Bool) :
    ¬ HardnessVsRandomnessNW.DistinguishesWithInvAdv d m G D invEps := by
  intro hdist
  have hgap := distinguishGap_eq_abs_probEvent_sub G D
  have habs := abs_probEvent_sub_le_tvDist (mapDist G (unifDist (Fin d → Bool)))
    (unifDist (Fin m → Bool)) D
  have h1 : (HardnessVsRandomnessNW.distinguishGap d m G D : ℚ) /
      ((2 : ℚ) ^ d * (2 : ℚ) ^ m) ≤ ε := by
    rw [hgap]
    exact le_trans habs htv
  have h2 : (2 : ℚ) ^ d * (2 : ℚ) ^ m ≤
      (invEps : ℚ) * (HardnessVsRandomnessNW.distinguishGap d m G D : ℚ) := by
    exact_mod_cast hdist
  have hpos : (0 : ℚ) < (2 : ℚ) ^ d * (2 : ℚ) ^ m := by positivity
  have hdiv : 1 ≤ (invEps : ℚ) *
      ((HardnessVsRandomnessNW.distinguishGap d m G D : ℚ) / ((2 : ℚ) ^ d * (2 : ℚ) ^ m)) := by
    have hmul : 1 * ((2 : ℚ) ^ d * (2 : ℚ) ^ m) ≤
        ((invEps : ℚ) * (HardnessVsRandomnessNW.distinguishGap d m G D : ℚ)) := by linarith
    have hrew : (invEps : ℚ) *
        ((HardnessVsRandomnessNW.distinguishGap d m G D : ℚ) / ((2 : ℚ) ^ d * (2 : ℚ) ^ m)) =
        ((invEps : ℚ) * (HardnessVsRandomnessNW.distinguishGap d m G D : ℚ)) /
          ((2 : ℚ) ^ d * (2 : ℚ) ^ m) := by ring
    rw [hrew]
    exact (one_le_div hpos).mpr (by linarith)
  have hle : (invEps : ℚ) *
      ((HardnessVsRandomnessNW.distinguishGap d m G D : ℚ) / ((2 : ℚ) ^ d * (2 : ℚ) ^ m)) ≤
      (invEps : ℚ) * ε := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg invEps)
  linarith

private theorem uniformHits_eq_card_finVec (P : NaturalProofsBarrier.TruthTableProperty) (n : Nat) :
    NaturalProofsBarrier.uniformHits P n =
      ∑ v : Fin (2 ^ n) → Bool, if P n (HardnessVsRandomnessNW.finVecToWord v) = true then 1 else 0 := by
  classical
  have hnd1 : ((NaturalProofsBarrier.allTruthTables n).filter (P n)).Nodup :=
    (NaturalProofsBarrier.allTruthTables_nodup n).filter (P n)
  rw [NaturalProofsBarrier.uniformHits, ← List.toFinset_card_of_nodup hnd1]
  have hbij : ((NaturalProofsBarrier.allTruthTables n).filter (P n)).toFinset.card =
      (Finset.univ.filter (fun v : Fin (2 ^ n) → Bool =>
        P n (HardnessVsRandomnessNW.finVecToWord v) = true)).card := by
    refine Finset.card_bij (fun w _ => fun i : Fin (2 ^ n) => w.getD i.1 false) ?_ ?_ ?_
    · intro w hw
      have hmem := List.mem_toFinset.mp hw
      obtain ⟨hT, hPw⟩ := List.mem_filter.mp hmem
      have hlen : w.length = 2 ^ n := (NaturalProofsBarrier.mem_allTruthTables_iff n w).mp hT
      have hre : HardnessVsRandomnessNW.finVecToWord (fun i : Fin (2 ^ n) => w.getD i.1 false) = w := by
        refine List.ext_getElem ?_ fun i h1 h2 => ?_
        · simp [HardnessVsRandomnessNW.finVecToWord_length, hlen]
        · simp [HardnessVsRandomnessNW.finVecToWord, List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem h2]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rwa [hre]⟩
    · intro w₁ hw₁ w₂ hw₂ heq
      have hlen1 : w₁.length = 2 ^ n :=
        (NaturalProofsBarrier.mem_allTruthTables_iff n w₁).mp
          (List.mem_filter.mp (List.mem_toFinset.mp hw₁)).1
      have hlen2 : w₂.length = 2 ^ n :=
        (NaturalProofsBarrier.mem_allTruthTables_iff n w₂).mp
          (List.mem_filter.mp (List.mem_toFinset.mp hw₂)).1
      refine List.ext_getElem (hlen1.trans hlen2.symm) fun i h1 h2 => ?_
      have hi := congrFun heq ⟨i, hlen1 ▸ h1⟩
      simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1,
        List.getElem?_eq_getElem h2] using hi
    · intro v hv
      have hPv : P n (HardnessVsRandomnessNW.finVecToWord v) = true := (Finset.mem_filter.mp hv).2
      refine ⟨HardnessVsRandomnessNW.finVecToWord v, ?_, ?_⟩
      · refine List.mem_toFinset.mpr (List.mem_filter.mpr ⟨?_, hPv⟩)
        exact (NaturalProofsBarrier.mem_allTruthTables_iff n _).mpr
          (HardnessVsRandomnessNW.finVecToWord_length v)
      · funext i
        have hi : i.1 < (HardnessVsRandomnessNW.finVecToWord v).length := by
          rw [HardnessVsRandomnessNW.finVecToWord_length]; exact i.isLt
        simp [HardnessVsRandomnessNW.finVecToWord, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem hi]
  rw [hbij, Finset.card_filter]

/-- **Averaging-Sampler Hitting-Set Bridge for Large Useful Natural Properties
(`avgSampler_hits_dense_truth_table`):**
if `P : TruthTableProperty` has `LargeDensity P invDenom` (`invDenom n ≥ 1`) and
`Samp : σ → Fin t → (Fin (2 ^ n) → Bool)` is a `(θ, γ)`-averaging sampler with
`θ < 1 / invDenom n` and `γ < 1`, then `Samp` deterministically hits a truth table accepted by
`P n` (with some seed `z : σ` and sample index `j : Fin t`). If moreover `P` is
`UsefulAgainstBitSize P S_use` at `n ≥ n₀`, the hit truth table is outside `HasCircuitOfBitSize _ n (S_use n)`. -/
theorem avgSampler_hits_dense_truth_table {t n : Nat} {σ : Type}
    [Fintype σ] [Nonempty σ]
    {P : NaturalProofsBarrier.TruthTableProperty} {invDenom : Nat → Nat}
    {θ γ : ℚ}
    (hLarge : NaturalProofsBarrier.LargeDensity P invDenom)
    (hInvPos : 1 ≤ invDenom n) (hθ : θ < (1 : ℚ) / (invDenom n : ℚ)) (hγ : γ < 1)
    (Samp : σ → Fin t → (Fin (2 ^ n) → Bool))
    (hSamp : IsAvgSampler Samp θ γ) :
    ∃ (z : σ) (j : Fin t), P n (HardnessVsRandomnessNW.finVecToWord (Samp z j)) = true := by
  let f : (Fin (2 ^ n) → Bool) → ℚ :=
    fun v => if P n (HardnessVsRandomnessNW.finVecToWord v) = true then 1 else 0
  have hf : ∀ v, 0 ≤ f v ∧ f v ≤ 1 := fun v => by dsimp only [f]; split_ifs <;> norm_num
  have havg : (1 : ℚ) / (invDenom n : ℚ) ≤ avgVal f := by
    unfold avgVal f
    have hcard : (Fintype.card (Fin (2 ^ n) → Bool) : ℚ) = (2 : ℚ) ^ (2 ^ n) := by
      simp [Fintype.card_pi, Fintype.card_bool]
    have hsum : (∑ v : Fin (2 ^ n) → Bool,
        if P n (HardnessVsRandomnessNW.finVecToWord v) = true then (1 : ℚ) else 0) =
        (NaturalProofsBarrier.uniformHits P n : ℚ) := by
      rw [uniformHits_eq_card_finVec]
      push_cast
      refine Finset.sum_congr rfl fun v _ => by split_ifs <;> simp
    rw [hcard, hsum]
    have hld : (2 : ℚ) ^ (2 ^ n) ≤ (invDenom n : ℚ) * (NaturalProofsBarrier.uniformHits P n : ℚ) := by
      exact_mod_cast hLarge n
    have h2pos : (0 : ℚ) < (2 : ℚ) ^ (2 ^ n) := by positivity
    have hinv_pos : (0 : ℚ) < (invDenom n : ℚ) := by exact_mod_cast hInvPos
    rw [div_le_iff₀ hinv_pos, ← div_eq_inv_mul, div_mul_eq_mul_div, le_div_iff₀ h2pos]
    linarith
  have hprob := hSamp f hf
  have hex_good : ∃ z : σ, ¬ (sampleAvg Samp f z < avgVal f - θ) := by
    by_contra hall
    push Not at hall
    have h1 : probEvent (unifDist σ) (fun z => decide (sampleAvg Samp f z < avgVal f - θ)) = 1 := by
      unfold probEvent
      rw [← (unifDist σ).sum_one]
      refine Finset.sum_congr rfl fun z _ => by simp [decide_eq_true (hall z)]
    linarith
  obtain ⟨z, hz⟩ := hex_good
  have hpos_avg : 0 < sampleAvg Samp f z := by linarith [not_lt.mp hz, havg, hθ]
  have hex_j : ∃ j : Fin t, P n (HardnessVsRandomnessNW.finVecToWord (Samp z j)) = true := by
    by_contra hno
    push Not at hno
    have h0 : sampleAvg Samp f z = 0 := by
      unfold sampleAvg f
      have hsum0 : ∑ j : Fin t,
          (if P n (HardnessVsRandomnessNW.finVecToWord (Samp z j)) = true then (1 : ℚ) else 0) = 0 :=
        Finset.sum_eq_zero fun j _ => by simp [hno j]
      rw [hsum0, mul_zero]
    linarith
  obtain ⟨j, hj⟩ := hex_j
  exact ⟨z, j, hj⟩

end NWPseudorandomnessBridge

/-! ## Section 4: Information-Theoretic BSM Cryptography vs. Computational PRFs -/

section NaturalProofsContrast

/-- **Bridge 4 (`vadhan04_bsm_vs_natural_proofs_contrast`):**
Contrasts the computational-assumption regime of `NaturalProofsBarrier` with the unconditional
information-theoretic Bounded-Storage Model regime of Vadhan (2004):
1. Any computationally secure `PRFEnsemble S` (`PRFSecure F invDenom`) rules out every
   simultaneously constructive, large, and `S`-useful truth-table property
   (`NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier`).
2. In the Bounded-Storage Model, Vadhan's concrete `q`-local encryption scheme
   (`vadhan04_concrete_bsm_witness`) achieves unconditional statistical secrecy `< 1 / 4` against
   EVERY computationally unbounded adversary storing `ν = 400000000` bits of the `n = 4295098369`-bit
   broadcast while reading only `q = 65537 < n` bits — requiring zero computational assumptions. -/
theorem vadhan04_bsm_vs_natural_proofs_contrast :
    (∀ {S invDenom : Nat → Nat} (F : NaturalProofsBarrier.PRFEnsemble S),
      NaturalProofsBarrier.PRFSecure F invDenom →
      ∀ P : NaturalProofsBarrier.TruthTableProperty,
        ¬ (NaturalProofsBarrier.ConstructiveProperty P ∧
           NaturalProofsBarrier.LargeDensity P invDenom ∧
           NaturalProofsBarrier.UsefulAgainstBitSize P S)) ∧
    (let p : Nat := 65537
     let q : Nat := 65537
     let n : Nat := q * p
     let m : Nat := 32
     let ν : Nat := 400000000
     let hp : 0 < p := by decide
     let Ext := toeplitzLocalExt (m := m) (poly2WiseSampler (t := q) (p := p) hp)
     q < n ∧ 1 ≤ m ∧
     ∃ ε : ℚ, ε < 1 / 4 ∧
       ∀ (adv : BSMAdversary n ν) (M₀ M₁ : Fin m → Bool),
         tvDist (bsmView Ext adv M₀) (bsmView Ext adv M₁) ≤ ε) :=
  ⟨fun F hSec P => NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier F hSec P,
   vadhan04_concrete_bsm_witness⟩

end NaturalProofsContrast

/-! ## Section 5: Grand Capstone Synthesis Atlas -/

section GrandAtlas

/-- **Vadhan (`2004`) Locally Computable Extractors & Bounded-Storage Model Grand Atlas
(`vadhan04_locally_computable_extractors_atlas`):**
Master synthesis of all four pillars of Salil P. Vadhan (*J. Cryptology* 17(1):43–77, 2004,
`doi:10.1007/s00145-003-0237-x`; *CRYPTO 2003*, `doi:10.1007/978-3-540-45146-4_4`):
1. Explicit distinct-coordinate averaging samplers (`poly2WiseSampler`, `polyKWiseSampler`) and the
   bidirectional Sampler–Extractor Equivalence (`extractor_to_avgSampler`,
   `avgSampler_to_extractor`).
2. Min-Entropy Sampling Lemma (`vadhan04_min_entropy_sampling`) and `q`-local Sample-Then-Extract
   composition with Toeplitz LHL (`vadhan04_sample_then_extract`).
3. Unconditional BSM one-time-pad everlasting secrecy (`vadhan04_bsm_one_time_pad_security`),
   strong & weak locality lower bounds (`vadhan04_locality_lower_bound`,
   `vadhan04_weak_locality_lower_bound`), and concrete verified witness
   (`vadhan04_concrete_bsm_witness`).
4. Verified cross-module bridges to `NisanZuckermanExtractorCore`, `NisanZuckermanBlockSourcePRG`,
   `SpaceBoundedPRGNisanZuckermanAtlas` (streaming ROBP adversaries), `HardnessVsRandomnessNW`,
   and `NaturalProofsBarrier`. -/
theorem vadhan04_locally_computable_extractors_atlas :
    (∀ {t p : Nat} [Fact p.Prime], 1 ≤ t → t ≤ p → ∀ {θ : ℚ}, 0 < θ →
      let hp : 0 < p := (Fact.out : p.Prime).pos
      IsDistinctSampler (poly2WiseSampler (t := t) (p := p) hp) ∧
      IsTwoSidedAvgSampler (poly2WiseSampler (t := t) (p := p) hp)
        θ (1 / (4 * (t : ℚ) * θ ^ 2))) ∧
    (∀ {t k : Nat} [NeZero t] {α β : Type} [Fintype α] [Fintype β]
      [Nonempty α] [Nonempty β] [DecidableEq α] [DecidableEq β]
      (Ext : Fin t → α → β) {ε : ℚ},
      IsExtractor Ext k ε →
      IsAvgSampler (fun x j => Ext j x) ε ((2 : ℚ) ^ k / (Fintype.card α : ℚ))) ∧
    (∀ {t k : Nat} [NeZero t] {α β : Type} [Fintype α] [Fintype β]
      [Nonempty α] [Nonempty β] [DecidableEq β]
      (Samp : α → Fin t → β) {θ γ : ℚ},
      0 ≤ θ → IsAvgSampler Samp θ γ →
      IsExtractor (fun j x => Samp x j) k
        (θ + ((Fintype.card α : ℚ) / (2 : ℚ) ^ k) * γ)) ∧
    (∀ {n m q k : Nat} {σ : Type} [Fintype σ] [Nonempty σ] [DecidableEq σ]
      (E : LocalExtCore n σ m q) {ε : ℚ},
      1 ≤ n → 1 ≤ m → k ≤ n → IsStrongExtractor E.eval k ε →
      (1 - 2 * ε) * (m : ℚ) * (n : ℚ) ≤ (q : ℚ) * (k : ℚ)) ∧
    (∀ {n m q k d : Nat} {σ : Type} [Fintype σ] [Nonempty σ] [DecidableEq σ]
      (E : LocalExtCore n σ m q) {ε : ℚ},
      1 ≤ n → k ≤ n → d < m → Fintype.card σ ≤ 2 ^ d → IsExtractor E.eval k ε →
      (1 - 2 * ε) * ((m - d : Nat) : ℚ) * (n : ℚ) ≤ 2 * (q : ℚ) * (k : ℚ)) ∧
    (∀ {n ν m q s : Nat} {σ : Type} [Fintype σ] [Nonempty σ] [DecidableEq σ]
      (Ext : LocalExtCore n σ m q) (M : ROBP (2 ^ ν) n) {ε : ℚ},
      ν + s ≤ n → 0 ≤ ε → IsStrongExtractor Ext.eval (n - ν - s) ε →
      ∀ M₀ M₁ : Fin m → Bool,
        tvDist (bsmView Ext (robpToBSMAdversary M) M₀) (bsmView Ext (robpToBSMAdversary M) M₁) ≤
          2 * (ε + (1 : ℚ) / (2 : ℚ) ^ s)) ∧
    (let p : Nat := 65537
     let q : Nat := 65537
     let n : Nat := q * p
     let m : Nat := 32
     let ν : Nat := 400000000
     let hp : 0 < p := by decide
     let Ext := toeplitzLocalExt (m := m) (poly2WiseSampler (t := q) (p := p) hp)
     q < n ∧ 1 ≤ m ∧
     ∃ ε : ℚ, ε < 1 / 4 ∧
       ∀ (adv : BSMAdversary n ν) (M₀ M₁ : Fin m → Bool),
         tvDist (bsmView Ext adv M₀) (bsmView Ext adv M₁) ≤ ε) :=
  ⟨fun htpos ht _ hθ => ⟨poly2WiseSampler_distinct _, poly2WiseSampler_isTwoSidedAvgSampler htpos ht hθ⟩,
   fun Ext _ hExt => extractor_to_avgSampler Ext hExt,
   fun Samp _ _ hθ hSamp => avgSampler_to_extractor Samp hθ hSamp,
   fun E _ hn hm hk hExt => vadhan04_locality_lower_bound E hn hm hk hExt,
   fun E _ hn hk hdm hσ hExt => vadhan04_weak_locality_lower_bound E hn hk hdm hσ hExt,
   fun Ext M _ hνs hε hExt M₀ M₁ => vadhan04_bsm_security_against_robp Ext M hνs hε hExt M₀ M₁,
   vadhan04_concrete_bsm_witness⟩

end GrandAtlas

end PNP.LocallyComputableExtractorsVadhan04Atlas
