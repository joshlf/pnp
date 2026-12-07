/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.KornerHypergraphEntropyCore
import PNP.HypergraphEntropyFormulaAtlas
import PNP.McM56EntropyOptimalityTheorem
import PNP.GrandBarrierSynthesis
import PNP.GelfandPinsker80NonCausalStateCore
import PNP.Costa83DirtyPaperGaussianCore
import PNP.Marton79BroadcastInnerOuterCore

/-!
# Non-Causal State-Dependent Channels, Dirty-Paper Coding, and Broadcast Regions Atlas

This atlas integrates the three core formalizations of multi-terminal information theory—non-causal
state-dependent channels, Gaussian dirty-paper coding, and general discrete memoryless broadcast
channels—with the repository's hypergraph-entropy, noiseless source-coding, and complexity-barrier
anchors.

## Main Components

1. **Non-Causal State-Dependent Channels (`GelfandPinskerSourceChannelPackage`):**
   - Gel'fand–Pinsker (1980) / Heegard–El Gamal (1983) single-letter Fano converse and random-binning
     achievability for `C_GP = max_{p(u,x|s)} [I(U; Y) - I(U; S)]` (`gelfand_pinsker_fano_converse`,
     `gelfand_pinsker_binning_achievability`).
   - Exact embedding of Shannon (1958) causal strategy capacity into `gpRate`
     (`shannon_causal_eq_gpRate`) and strict non-causal vs. causal capacity separation on the binary
     stuck-at defect memory (`stuckAt_gp_upper`, `stuckAt_gp_achievable`, `stuckAt_causal_upper`,
     `stuckAt_causal_achievable`, `stuckAt_gp_strictly_beats_causal`) plus a kernel-verified 2-cell
     combinatorial separation (`witness_stuckAt_2cell_noncausal_vs_causal_decide`).
   - Cover–Chiang (2002) algebraic duality between Gel'fand–Pinsker channel coding with encoder state
     and Wyner–Ziv source coding with decoder side information (`cover_chiang_gp_wz_duality`).
   - Direct bridges to finite-alphabet KL divergence, Shannon entropy upper bounds, Körner hypergraph
     covering bounds (`KornerHypergraphEntropyCore`, `HypergraphEntropyFormulaAtlas`), and
     McMillan–Shannon noiseless coding optimality (`McM56EntropyOptimalityTheorem`).

2. **Dirty-Paper Coding and Scalar Gaussian Broadcast Channels
   (`CostaDirtyPaperGaussianBroadcastPackage`):**
   - Exact Gaussian differential entropy, KL divergence identity, and exact Entropy Power Inequality
     (`gaussKL_eq_zero_iff`, `gauss_epi_exact`).
   - Costa (1983) dirty-paper invariance: at optimal inflation `α* = P / (P + N)`, the achievable rate
     equals `½ log₂(1 + P / N)` independent of arbitrary known interference power `Q ≥ 0`, with strict
     suboptimality for every `α ≠ α*`, correlated-input converse, and Wiener MMSE capacity identity
     (`costa_dirty_paper_exact_invariance`, `costaRate_le_awgnCapacity`,
     `costaRate_lt_awgnCapacity_of_ne`, `costa_correlated_input_converse`,
     `costa_mmse_capacity_identity`).
   - Naive-strategy failure regimes (`α = 0` vanishes as `Q → ∞`; `α = 1` turns negative at low SNR),
     Bergmans (1974) scalar Gaussian broadcast superposition strictly beating time-sharing, and four
     exact algebraic witnesses (`witness_costa_exact_one_bit`, `witness_costa_exact_two_bits`,
     `witness_costa_low_snr_separation`, `witness_bergmans74_concrete`).

3. **Broadcast Channel Hierarchy, Marton Inner Bound, Nair–El Gamal Outer Bound, and the Blackwell
   Separation (`MartonBroadcastBlackwellSeparationPackage`):**
   - Marginal-invariance of broadcast decoding error (`bc3Error_eq_of_sameMarginals`), stochastic vs.
     physical degradation equivalence (`isStochDegraded_iff_exists_physDegraded`), and the 4-tier
     Cover–Bergmans–Körner–Marton–El Gamal degradation hierarchy (`dmbc_degradation_hierarchy`).
   - Single-letter Fano converses for physically and stochastically degraded broadcast channels
     (`degraded_bc_fano_converse`, `stochDegraded_bc_fano_converse`), Nair–El Gamal (2007) general UVW
     outer bound (`nair_el_gamal_uvw_fano_converse`), Körner–Marton (1977) degraded message sets
     (`korner_marton_degraded_msg_fano_converse`), and El Gamal (1979) more-capable and less-noisy
     broadcast channels (`moreCapable_bc_fano_converse`, `lessNoisy_bc_fano_converse`).
   - Marton (1979) correlated-auxiliary inner bound via Fourier–Motzkin elimination
     (`marton_fourier_motzkin_elimination`), containment inside the Nair–El Gamal outer bound
     (`martonCommonInner_subset_nairElGamalOuter`), and exact sum-rate slack decomposition
     (`marton_sum_rate_slack_identity`).
   - Exact Blackwell broadcast channel separation: non-comparability under `IsMoreCapable`
     (`blackwell_not_moreCapable_both_ways`), attainment of `log₂ 3` with correlated auxiliaries
     (`blackwell_correlated_achieves_log2_3`), time-sharing ceiling `1` beaten by independent binary
     auxiliaries (`blackwell_timeSharing_le_one`, `blackwell_indep_binary_beats_timeSharing`), and
     strict impossibility `< log₂ 3` for **every** finite independent auxiliary pair `U₁ ⊥ U₂`
     (`blackwell_independent_aux_strictly_below_log2_3`).

4. **Master Unconditional Atlas & Optional `Peano`-Guarded Grand Capstone:**
   - `nonCausal_state_and_broadcast_coding_atlas` holds unconditionally without any consistency
     assumption (`0` `Peano` hypotheses).
   - `nonCausal_state_broadcast_and_barriers_grand_capstone` isolates
     `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` strictly to a single final theorem
     combining the unconditional coding atlas with `GrandBarrierSynthesis`.

## Literature & Related Formalizations

- S. I. Gel'fand & M. S. Pinsker, *Coding for channel with random parameters*, Probl. Control Inform.
  Theory 9(1):19–31 (1980).
- C. Heegard & A. El Gamal, *On the capacity of computer memory with defects*, IEEE Trans. Inform.
  Theory 29(5):731–739 (1983), `doi:10.1109/TIT.1983.1056723`.
- T. M. Cover & M. Chiang, *Duality between channel capacity and rate distortion with two-sided state
  information*, IEEE Trans. Inform. Theory 48(6):1629–1638 (2002), `doi:10.1109/TIT.2002.1003843`.
- C. E. Shannon, *Channels with side information at the transmitter*, IBM J. Res. Dev. 2(4):289–293
  (1958), `doi:10.1147/rd.24.0289`.
- M. H. M. Costa, *Writing on dirty paper*, IEEE Trans. Inform. Theory 29(3):439–441 (1983),
  `doi:10.1109/TIT.1983.1056659`.
- T. M. Cover, *Broadcast channels*, IEEE Trans. Inform. Theory 18(1):2–14 (1972),
  `doi:10.1109/TIT.1972.1054727`.
- P. P. Bergmans, *Random coding theorem for broadcast channels with degraded components*, IEEE Trans.
  Inform. Theory 19(2):197–207 (1973), `doi:10.1109/TIT.1973.1054980`.
- P. P. Bergmans, *A simple converse for broadcast channels with additive white Gaussian noise*, IEEE
  Trans. Inform. Theory 20(2):279–280 (1974), `doi:10.1109/TIT.1974.1055184`.
- J. Körner & K. Marton, *General broadcast channels with degraded message sets*, IEEE Trans. Inform.
  Theory 23(1):60–64 (1977), `doi:10.1109/TIT.1977.1055655`.
- A. El Gamal, *The capacity of a class of broadcast channels*, IEEE Trans. Inform. Theory
  25(2):166–169 (1979), `doi:10.1109/TIT.1979.1056029`.
- K. Marton, *A coding theorem for the discrete memoryless broadcast channel*, IEEE Trans. Inform.
  Theory 25(3):306–311 (1979), `doi:10.1109/TIT.1979.1056046`.
- C. Nair & A. El Gamal, *An outer bound to the capacity region of the broadcast channel*, IEEE Trans.
  Inform. Theory 53(1):350–355 (2007), `doi:10.1109/TIT.2006.887492`.
- A. El Gamal & Y.-H. Kim, *Network Information Theory*, Cambridge University Press (2011),
  `doi:10.1017/CBO9781139030687`.

Related Lean 4 formalizations credited for complementary scope:
- `https://github.com/google-deepmind/formal-papers` (`CausalState*`, `ComputationBroadcast` —
  causal encoder state and interactive broadcast computation).
- `https://github.com/cslib-community/cslib-frontier` (`MartonTransportation.lean` — Marton's
  transportation-cost inequality in probability theory, distinct from Marton's 1979 broadcast channel
  inner bound formalized here).
-/

set_option autoImplicit false

namespace PNP.NonCausalStateAndBroadcastCodingAtlas

open PNP.HypergraphEntropy
open PNP.HypergraphEntropyFormulaAtlas
open PNP.McM56UniqueDecodabilityCore
open PNP.McM56McMillanAndSardinasCore
open PNP.McM56EntropyOptimalityTheorem
open PNP.GelfandPinsker80NonCausalStateCore
open PNP.Costa83DirtyPaperGaussianCore
open PNP.Marton79BroadcastInnerOuterCore

/-! ## Section 1: Gel'fand–Pinsker Non-Causal State & Source-Coding Bridges -/

/-- **Package 1: Gel'fand–Pinsker Non-Causal State Capacity, Causal Separation, & Source-Coding
Bridges (`GelfandPinskerSourceChannelPackage`):**
Collects the single-letter Fano converse, random-binning achievability, Shannon causal embedding,
binary stuck-at memory exact non-causal vs. causal separation, Cover–Chiang Gel'fand–Pinsker /
Wyner–Ziv duality, and bridges to finite-alphabet KL divergence, Körner hypergraph entropy, and
McMillan–Shannon noiseless source coding. -/
structure GelfandPinskerSourceChannelPackage : Prop where
  -- Fano converse for arbitrary non-causal state-dependent block codes.
  gpConverse : ∀ {S X Y : Type} [Fintype S] [Fintype X] [Fintype Y]
    [DecidableEq S] [DecidableEq X] [DecidableEq Y] [Nonempty X]
    {M n : ℕ} (_hM : 2 ≤ M) (_hn : 1 ≤ n)
    (ch : StateDMC S X Y) (code : NonCausalBlockCode S X Y M n),
    ∃ (K : ℕ) (tc : GPTestChannel S (Fin K) X), 1 ≤ K ∧
      Real.logb 2 (M : ℝ) / (n : ℝ) ≤ gpRate ch tc +
        (binaryEntropy (blockErrorProb (by omega) ch code) +
          blockErrorProb (by omega) ch code * Real.logb 2 ((M : ℝ) - 1)) / (n : ℝ)
  -- Random-binning achievability below `gpRate ch tc`.
  gpAchievability : ∀ {S U X Y : Type} [Fintype S] [Fintype U] [Fintype X] [Fintype Y]
    [DecidableEq S] [DecidableEq U] [DecidableEq X] [DecidableEq Y] [Nonempty U] [Nonempty X]
    (ch : StateDMC S X Y) (tc : GPTestChannel S U X) {R ε : ℝ},
    0 ≤ R → R < gpRate ch tc → 0 < ε →
    ∃ (n M : ℕ) (hM : 2 ≤ M) (code : NonCausalBlockCode S X Y M n),
      1 ≤ n ∧ R ≤ Real.logb 2 (M : ℝ) / (n : ℝ) ∧ blockErrorProb (by omega) ch code ≤ ε
  -- Exact embedding of Shannon (1958) causal strategies into `gpRate`.
  shannonCausalEmbedding : ∀ {S X Y : Type} [Fintype S] [Fintype X] [Fintype Y]
    [DecidableEq S] [DecidableEq X] [DecidableEq Y] (ch : StateDMC S X Y) (T : FinDist (S → X)),
    shannonStrategyRate ch T = gpRate ch (shannonStrategyTC T)
  -- Exact binary stuck-at memory capacities and strict non-causal vs. causal separation.
  stuckAtNonCausalExact : ∀ {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1),
    (∀ {U : Type} [Fintype U] [DecidableEq U] (tc : GPTestChannel (Fin 3) U Bool),
      gpRate (stuckAtChannel p hp0 hp1) tc ≤ 1 - p) ∧
    gpRate (stuckAtChannel p hp0 hp1) stuckAtOptimalTC = 1 - p
  stuckAtCausalExact : ∀ {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1),
    (∀ (T : FinDist (Fin 3 → Bool)),
      shannonStrategyRate (stuckAtChannel p hp0 hp1) T ≤ 1 - binaryEntropy (p / 2)) ∧
    shannonStrategyRate (stuckAtChannel p hp0 hp1) stuckAtOptimalCausalStrategy =
      1 - binaryEntropy (p / 2)
  stuckAtStrictSeparation : ∀ {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (T : FinDist (Fin 3 → Bool)),
    shannonStrategyRate (stuckAtChannel p hp0.le hp1.le) T ≤ 1 - binaryEntropy (p / 2) ∧
    1 - binaryEntropy (p / 2) < 1 - p ∧
    1 - p = gpRate (stuckAtChannel p hp0.le hp1.le) stuckAtOptimalTC
  -- Kernel-verified 2-cell non-causal achievability vs. causal impossibility witness.
  stuckAt2CellWitness : (∀ (m : Bool) (s₀ s₁ : Fin 3), (s₀ = 2 ∨ s₁ = 2) →
      let s : Fin 2 → Fin 3 := fun i => if i = 0 then s₀ else s₁
      xor (stuckAtOut (stuckAt2CellEnc m s 0) (s 0))
          (stuckAtOut (stuckAt2CellEnc m s 1) (s 1)) = m) ∧
    (∀ (dec : Bool × Bool → Bool) (f₀ : Bool → Fin 3 → Bool),
      ∃ (m : Bool) (s₀ s₁ : Fin 3), (s₀ = 2 ∨ s₁ = 2) ∧
        ∀ x₁ : Bool, dec (stuckAtOut (f₀ m s₀) s₀, stuckAtOut x₁ s₁) ≠ m)
  -- Cover–Chiang (2002) Gel'fand–Pinsker / Wyner–Ziv duality.
  coverChiangDuality : ∀ {S X Y U : Type} [Fintype S] [Fintype X] [Fintype Y] [Fintype U]
    [DecidableEq S] [DecidableEq X] [DecidableEq Y] [DecidableEq U]
    (ch : StateDMC S X Y) (tc : GPTestChannel S U X) (wz : WynerZivScheme Y S U),
    (IsCondIndep (wynerZivJoint wz) (fun ω => ω.2.2) (fun ω => ω.2.1) (fun ω => ω.1) ∧
      wynerZivRate wz =
        rvCondMutualInfo (wynerZivJoint wz) (fun ω => ω.2.2) (fun ω => ω.1) (fun ω => ω.2.1) ∧
      0 ≤ wynerZivRate wz) ∧
    (finDistMap (gpJoint ch tc) (fun ω => (ω.1, ω.2.1, ω.2.2.2)) =
        finDistMap (wynerZivJoint wz) (fun ω => (ω.2.1, ω.2.2, ω.1)) →
      gpRate ch tc = wynerZivRate wz)
  -- Finite-alphabet KL divergence, Shannon entropy, and McMillan–Shannon noiseless coding bridges.
  klNonnegAndMaxEntropy :
    (∀ {V : Type} [Fintype V] (P Q : FinDist V),
      (∀ v, 0 < P.prob v → 0 < Q.prob v) → 0 ≤ klDiv P.prob Q.prob) ∧
    (∀ {V : Type} [Fintype V] [Nonempty V] (P : FinDist V),
      shannonEntropy P ≤ Real.logb 2 (Fintype.card V))
  mcm56SourceCodingOptimality :
    (∀ {m : ℕ} {Γ : Type} [Fintype Γ], 2 ≤ Fintype.card Γ → ∀ {p : Fin m → ℝ},
      IsProbDist p → ∀ (c : CodeBook (Fin m) Γ), IsUniquelyDecodable c →
      shannonEntropyD (Fintype.card Γ) p ≤ expectedLength p c) ∧
    (∀ {m : ℕ} {Γ : Type} [Fintype Γ], 2 ≤ m → 2 ≤ Fintype.card Γ → ∀ {p : Fin m → ℝ},
      IsProbDist p →
      ∃ c : CodeBook (Fin m) Γ, IsPrefixFree c ∧
        expectedLength p c < shannonEntropyD (Fintype.card Γ) p + 1)
  kornerEntropyCovering : KornerEntropyCoveringPackage

/-- Unconditional instantiation of `GelfandPinskerSourceChannelPackage`. -/
theorem gelfand_pinsker_source_channel_package : GelfandPinskerSourceChannelPackage where
  gpConverse := fun hM hn ch code => gelfand_pinsker_fano_converse hM hn ch code
  gpAchievability := fun ch tc => fun hR0 hR hε => gelfand_pinsker_binning_achievability ch tc hR0 hR hε
  shannonCausalEmbedding := fun ch T => shannon_causal_eq_gpRate ch T
  stuckAtNonCausalExact := fun hp0 hp1 => ⟨fun tc => stuckAt_gp_upper hp0 hp1 tc, stuckAt_gp_achievable hp0 hp1⟩
  stuckAtCausalExact := fun hp0 hp1 =>
    ⟨fun T => stuckAt_causal_upper hp0 hp1 T, stuckAt_causal_achievable hp0 hp1⟩
  stuckAtStrictSeparation := fun hp0 hp1 T => stuckAt_gp_strictly_beats_causal hp0 hp1 T
  stuckAt2CellWitness := witness_stuckAt_2cell_noncausal_vs_causal_decide
  coverChiangDuality := fun ch tc wz => cover_chiang_gp_wz_duality ch tc wz
  klNonnegAndMaxEntropy := ⟨fun P Q hdom => klDiv_finDist_nonneg P Q hdom, fun P => shannonEntropy_le_logb_card P⟩
  mcm56SourceCodingOptimality :=
    ⟨mcm56_gibbs_and_shannon_noiseless_bound.2.1, mcm56_gibbs_and_shannon_noiseless_bound.2.2.1⟩
  kornerEntropyCovering := korner_entropy_covering_package

/-! ## Section 2: Costa Dirty-Paper Coding & Scalar Gaussian Broadcast Channels -/

/-- **Package 2: Costa (1983) Dirty-Paper Coding & Bergmans (1974) Gaussian Broadcast
(`CostaDirtyPaperGaussianBroadcastPackage`):**
Collects exact Gaussian KL divergence and EPI, interference-independent dirty-paper invariance at
`α* = P / (P + N)`, strict optimality and correlated-input converse, Wiener MMSE capacity identity,
naive-strategy (`α = 0`, `α = 1`) failure separations, Bergmans superposition strictly beating
time-sharing, and four exact algebraic witnesses. -/
structure CostaDirtyPaperGaussianBroadcastPackage : Prop where
  -- Exact Gaussian KL zero-iff characterization and exact Entropy Power Inequality.
  gaussKLAndEPI :
    (∀ {v₁ v₂ : ℝ}, 0 < v₁ → 0 < v₂ → (gaussKL v₁ v₂ = 0 ↔ v₁ = v₂)) ∧
    (∀ {v₁ v₂ : ℝ}, 0 < v₁ → 0 < v₂ →
      (2 : ℝ) ^ (2 * gaussDiffEntropy (v₁ + v₂)) =
        (2 : ℝ) ^ (2 * gaussDiffEntropy v₁) + (2 : ℝ) ^ (2 * gaussDiffEntropy v₂))
  -- Exact Costa dirty-paper invariance, upper bound, and unique strict maximizer `α* = P / (P + N)`.
  costaInvarianceAndUniqueness : ∀ {P Q N : ℝ}, 0 < P → 0 ≤ Q → 0 < N →
    costaRate P Q N (costaAlphaStar P N) = awgnCapacity P N ∧
    (∀ α : ℝ, costaRate P Q N α ≤ awgnCapacity P N) ∧
    (0 < Q → ∀ {α : ℝ}, α ≠ costaAlphaStar P N → costaRate P Q N α < awgnCapacity P N)
  -- Correlated-input converse and Wiener MMSE capacity identity.
  costaConverseAndMMSE :
    (∀ {P Q N vX ρ : ℝ}, 0 < Q → 0 < N → vX ≤ P → ρ ^ 2 ≤ vX * Q →
      awgnCapacity (vX - ρ ^ 2 / Q) N ≤ awgnCapacity P N) ∧
    (∀ {P N : ℝ}, 0 < P → 0 < N →
      (1 / 2 : ℝ) * Real.logb 2 (P / wienerMSE P N (costaAlphaStar P N)) = awgnCapacity P N)
  -- Failure regimes for naive interference-as-noise (`α = 0`) and full cancellation (`α = 1`).
  naiveAlphaFailureRegimes :
    (∀ {P N ε : ℝ}, 0 < P → 0 < N → 0 < ε →
      ∃ Q : ℝ, 0 < Q ∧ costaRate P Q N 0 < ε ∧
        costaRate P Q N (costaAlphaStar P N) = awgnCapacity P N) ∧
    (∀ {P Q N : ℝ}, 0 < P → 0 ≤ Q → 0 < N →
      (costaRate P Q N 1 < 0 ↔ P * (P + Q + N) < N * (P + Q)))
  -- Bergmans (1974) Gaussian broadcast superposition strictly beats time-sharing.
  bergmansSuperpositionBeatsTS : ∀ {P N₁ N₂ lam : ℝ},
    0 < P → 0 < N₁ → N₁ < N₂ → 0 < lam → lam < 1 →
    ∃ β : ℝ, 0 < β ∧ β < 1 ∧
      gaussBCRate2 P N₂ β = (1 - lam) * awgnCapacity P N₂ ∧
      lam * awgnCapacity P N₁ < gaussBCRate1 P N₁ β
  -- Four exact algebraic witnesses (1-bit, 2-bit, low-SNR separation, and Bergmans concrete witness).
  concreteWitnesses :
    (∀ Q : ℝ, 0 ≤ Q → costaAlphaStar 3 1 = 3 / 4 ∧ costaRate 3 Q 1 (3 / 4) = 1) ∧
    (∀ Q : ℝ, 0 ≤ Q → costaAlphaStar 15 1 = 15 / 16 ∧ costaRate 15 Q 1 (15 / 16) = 2) ∧
    (costaAlphaStar 1 2 = 1 / 3 ∧ costaRate 1 100 2 1 < 0 ∧ 0 < costaRate 1 100 2 0 ∧
      costaRate 1 100 2 0 < costaRate 1 100 2 (1 / 3) ∧
      costaRate 1 100 2 (1 / 3) = (1 / 2 : ℝ) * Real.logb 2 (3 / 2)) ∧
    (gaussBCRate1 3 1 (1 / 3) = 1 / 2 ∧
      (1 / 2 : ℝ) * awgnCapacity 3 1 = 1 / 2 ∧
      (1 / 2 : ℝ) * awgnCapacity 3 4 < gaussBCRate2 3 4 (1 / 3))

/-- Unconditional instantiation of `CostaDirtyPaperGaussianBroadcastPackage`. -/
theorem costa_dirty_paper_gaussian_broadcast_package : CostaDirtyPaperGaussianBroadcastPackage where
  gaussKLAndEPI := ⟨fun h1 h2 => gaussKL_eq_zero_iff h1 h2, fun h1 h2 => gauss_epi_exact h1 h2⟩
  costaInvarianceAndUniqueness := fun hP hQ hN =>
    ⟨costa_dirty_paper_exact_invariance hP hQ hN,
     fun α => costaRate_le_awgnCapacity hP hQ hN α,
     fun hQpos => fun hne => costaRate_lt_awgnCapacity_of_ne hP hQpos hN hne⟩
  costaConverseAndMMSE :=
    ⟨fun hQ hN hv hcs => costa_correlated_input_converse hQ hN hv hcs,
     fun hP hN => costa_mmse_capacity_identity hP hN⟩
  naiveAlphaFailureRegimes :=
    ⟨fun hP hN hε => costaRate_zero_vanishes hP hN hε,
     fun hP hQ hN => costaRate_one_neg_iff hP hQ hN⟩
  bergmansSuperpositionBeatsTS := fun hP hN1 hN12 h0 h1 =>
    bergmans74_superposition_beats_timesharing hP hN1 hN12 h0 h1
  concreteWitnesses :=
    ⟨witness_costa_exact_one_bit,
     witness_costa_exact_two_bits,
     ⟨witness_costa_low_snr_separation.1, witness_costa_low_snr_separation.2.2.2.2.1,
      witness_costa_low_snr_separation.2.2.2.2.2.1, witness_costa_low_snr_separation.2.2.2.2.2.2.1,
      witness_costa_low_snr_separation.2.2.2.2.2.2.2⟩,
     ⟨witness_bergmans74_concrete.1, witness_bergmans74_concrete.2.2.1,
      witness_bergmans74_concrete.2.2.2⟩⟩

/-! ## Section 3: Marton Broadcast Inner/Outer Bounds & Blackwell Separation -/

/-- **Package 3: Broadcast Degradation Hierarchy, Single-Letter Converses, Marton Inner Bound,
Nair–El Gamal Outer Bound, & Blackwell Separation (`MartonBroadcastBlackwellSeparationPackage`):**
Unites the marginal-invariance principle, 4-tier degradation hierarchy, degraded / more-capable /
less-noisy / degraded-message-set / Nair–El Gamal UVW Fano converses, Marton Fourier–Motzkin
elimination and UVW containment, exact sum-rate slack identity, and the complete Blackwell broadcast
channel separation (correlated `log₂ 3` vs. independent `< log₂ 3` and time-sharing `≤ 1`), bridged
to `KornerNewmanWigdersonAtlas`. -/
structure MartonBroadcastBlackwellSeparationPackage : Prop where
  -- Marginal invariance of broadcast decoding error and 4-tier degradation hierarchy.
  marginalInvarianceAndHierarchy :
    (∀ {X Y₁ Y₂ : Type} [Fintype Y₁] [Fintype Y₂] [DecidableEq Y₁] [DecidableEq Y₂]
      {M₀ M₁ M₂ n : ℕ} (hM₀ : 1 ≤ M₀) (hM₁ : 1 ≤ M₁) (hM₂ : 1 ≤ M₂)
      {ch₁ ch₂ : DMBC X Y₁ Y₂}, SameMarginals ch₁ ch₂ →
      ∀ (code : BC3BlockCode X Y₁ Y₂ M₀ M₁ M₂ n),
      bc3Err1 hM₀ hM₁ hM₂ ch₁ code = bc3Err1 hM₀ hM₁ hM₂ ch₂ code ∧
      bc3Err2 hM₀ hM₁ hM₂ ch₁ code = bc3Err2 hM₀ hM₁ hM₂ ch₂ code) ∧
    (∀ {X Y₁ Y₂ : Type} [Fintype Y₁] [Fintype Y₂] [DecidableEq Y₁] [DecidableEq Y₂]
      (ch : DMBC X Y₁ Y₂),
      IsStochDegraded ch ↔ ∃ ch' : DMBC X Y₁ Y₂, SameMarginals ch ch' ∧ IsPhysDegraded ch') ∧
    (∀ {X Y₁ Y₂ : Type} [Fintype X] [Fintype Y₁] [Fintype Y₂]
      [DecidableEq X] [DecidableEq Y₁] [DecidableEq Y₂] (ch : DMBC X Y₁ Y₂),
      (IsPhysDegraded ch → IsStochDegraded ch) ∧
      (IsStochDegraded ch → IsLessNoisy ch) ∧
      (IsLessNoisy ch → IsMoreCapable ch))
  -- Cover–Bergmans stochastically degraded broadcast Fano converse.
  stochDegradedConverse : ∀ {X Y₁ Y₂ : Type} [Fintype X] [Fintype Y₁] [Fintype Y₂]
    [DecidableEq X] [DecidableEq Y₁] [DecidableEq Y₂]
    {M₁ M₂ n : ℕ} (hM₁ : 1 ≤ M₁) (hM₂ : 1 ≤ M₂) (_hn : 1 ≤ n)
    {ch : DMBC X Y₁ Y₂}, IsStochDegraded ch → ∀ (code : BCBlockCode X Y₁ Y₂ M₁ M₂ n),
    ∃ (K : ℕ) (P_UX : FinDist (Fin K × X)), 1 ≤ K ∧
      let Q := auxBcJoint ch P_UX
      Real.logb 2 (M₂ : ℝ) / (n : ℝ) ≤ rvMutualInfo Q (fun ω => ω.1.1) (fun ω => ω.2.2) +
          fanoAllowance M₂ (bcErr2 hM₁ hM₂ ch code) / (n : ℝ) ∧
      Real.logb 2 (M₁ : ℝ) / (n : ℝ) ≤ rvCondMutualInfo Q (fun ω => ω.1.2) (fun ω => ω.2.1) (fun ω => ω.1.1) +
          fanoAllowance M₁ (bcErr1 hM₁ hM₂ ch code) / (n : ℝ)
  -- Nair–El Gamal (2007) general UVW Fano converse and Körner–Marton (1977) degraded message sets.
  nairElGamalUVWConverse : ∀ {X Y₁ Y₂ : Type} [Fintype X] [Fintype Y₁] [Fintype Y₂]
    [DecidableEq X] [DecidableEq Y₁] [DecidableEq Y₂]
    {M₀ M₁ M₂ n : ℕ} (hM₀ : 1 ≤ M₀) (hM₁ : 1 ≤ M₁) (hM₂ : 1 ≤ M₂) (_hn : 1 ≤ n)
    (ch : DMBC X Y₁ Y₂) (code : BC3BlockCode X Y₁ Y₂ M₀ M₁ M₂ n),
    ∃ (Kw Ku Kv : ℕ) (P_WUVX : FinDist ((Fin Kw × Fin Ku × Fin Kv) × X)), 1 ≤ Kw ∧ 1 ≤ Ku ∧ 1 ≤ Kv ∧
      let Q := auxBcJoint ch P_WUVX
      let δ₀₁ := fanoAllowance M₀ (bc3Err01 hM₀ hM₁ hM₂ ch code)
      let δ₀₂ := fanoAllowance M₀ (bc3Err02 hM₀ hM₁ hM₂ ch code)
      let δ₁ := fanoAllowance (M₀ * M₁) (bc3Err1 hM₀ hM₁ hM₂ ch code)
      let δ₂ := fanoAllowance (M₀ * M₂) (bc3Err2 hM₀ hM₁ hM₂ ch code)
      rvCondEntropy Q (fun ω => ω.1.1.1) (fun ω => ω.1.1.2.1) = 0 ∧
      rvCondEntropy Q (fun ω => ω.1.1.1) (fun ω => ω.1.1.2.2) = 0 ∧
      rvCondEntropy Q (fun ω => ω.1.2) (fun ω => (ω.1.1.2.1, ω.1.1.2.2)) = 0 ∧
      (M₂ = 1 → rvCondMutualInfo Q (fun ω => ω.1.1.2.2) (fun ω => ω.2.2) (fun ω => ω.1.1.2.1) = 0) ∧
      Real.logb 2 (M₀ : ℝ) / (n : ℝ) ≤ rvMutualInfo Q (fun ω => ω.1.1.1) (fun ω => ω.2.1) + δ₀₁ / (n : ℝ) ∧
      Real.logb 2 (M₀ : ℝ) / (n : ℝ) ≤ rvMutualInfo Q (fun ω => ω.1.1.1) (fun ω => ω.2.2) + δ₀₂ / (n : ℝ) ∧
      (Real.logb 2 (M₀ : ℝ) + Real.logb 2 (M₁ : ℝ)) / (n : ℝ) ≤
        rvMutualInfo Q (fun ω => ω.1.1.2.1) (fun ω => ω.2.1) + δ₁ / (n : ℝ) ∧
      (Real.logb 2 (M₀ : ℝ) + Real.logb 2 (M₂ : ℝ)) / (n : ℝ) ≤
        rvMutualInfo Q (fun ω => ω.1.1.2.2) (fun ω => ω.2.2) + δ₂ / (n : ℝ) ∧
      (Real.logb 2 (M₀ : ℝ) + Real.logb 2 (M₁ : ℝ) + Real.logb 2 (M₂ : ℝ)) / (n : ℝ) ≤
        rvMutualInfo Q (fun ω => ω.1.1.1) (fun ω => ω.2.2) +
          rvCondMutualInfo Q (fun ω => ω.1.1.2.1) (fun ω => ω.2.1) (fun ω => ω.1.1.1) +
          rvCondMutualInfo Q (fun ω => ω.1.1.2.2) (fun ω => ω.2.2) (fun ω => ω.1.1.2.1) +
          (δ₁ + δ₂) / (n : ℝ) ∧
      (Real.logb 2 (M₀ : ℝ) + Real.logb 2 (M₁ : ℝ) + Real.logb 2 (M₂ : ℝ)) / (n : ℝ) ≤
        rvMutualInfo Q (fun ω => ω.1.1.1) (fun ω => ω.2.1) +
          rvCondMutualInfo Q (fun ω => ω.1.1.2.2) (fun ω => ω.2.2) (fun ω => ω.1.1.1) +
          rvCondMutualInfo Q (fun ω => ω.1.1.2.1) (fun ω => ω.2.1) (fun ω => ω.1.1.2.2) +
          (δ₁ + δ₂) / (n : ℝ)
  kornerMartonAndMoreCapableConverses :
    (∀ {X Y₁ Y₂ : Type} [Fintype X] [Fintype Y₁] [Fintype Y₂]
      [DecidableEq X] [DecidableEq Y₁] [DecidableEq Y₂]
      {M₀ M₁ n : ℕ} (hM₀ : 1 ≤ M₀) (hM₁ : 1 ≤ M₁) (_hn : 1 ≤ n)
      (ch : DMBC X Y₁ Y₂) (code : BC3BlockCode X Y₁ Y₂ M₀ M₁ 1 n),
      ∃ (Kw : ℕ) (P_WX : FinDist (Fin Kw × X)), 1 ≤ Kw ∧
        let Q := auxBcJoint ch P_WX
        let δ₀₁ := fanoAllowance M₀ (bc3Err01 hM₀ hM₁ le_rfl ch code)
        let δ₀₂ := fanoAllowance M₀ (bc3Err02 hM₀ hM₁ le_rfl ch code)
        let δ₁ := fanoAllowance (M₀ * M₁) (bc3Err1 hM₀ hM₁ le_rfl ch code)
        Real.logb 2 (M₀ : ℝ) / (n : ℝ) ≤ rvMutualInfo Q (fun ω => ω.1.1) (fun ω => ω.2.1) + δ₀₁ / (n : ℝ) ∧
        Real.logb 2 (M₀ : ℝ) / (n : ℝ) ≤ rvMutualInfo Q (fun ω => ω.1.1) (fun ω => ω.2.2) + δ₀₂ / (n : ℝ) ∧
        (Real.logb 2 (M₀ : ℝ) + Real.logb 2 (M₁ : ℝ)) / (n : ℝ) ≤
          rvMutualInfo Q (fun ω => ω.1.2) (fun ω => ω.2.1) + δ₁ / (n : ℝ) ∧
        (Real.logb 2 (M₀ : ℝ) + Real.logb 2 (M₁ : ℝ)) / (n : ℝ) ≤ rvMutualInfo Q (fun ω => ω.1.1) (fun ω => ω.2.2) +
            rvCondMutualInfo Q (fun ω => ω.1.2) (fun ω => ω.2.1) (fun ω => ω.1.1) + (δ₁ + δ₀₂) / (n : ℝ)) ∧
    (∀ {X Y₁ Y₂ : Type} [Fintype X] [Fintype Y₁] [Fintype Y₂]
      [DecidableEq X] [DecidableEq Y₁] [DecidableEq Y₂]
      {M₁ M₂ n : ℕ} (hM₁ : 1 ≤ M₁) (hM₂ : 1 ≤ M₂) (_hn : 1 ≤ n)
      {ch : DMBC X Y₁ Y₂}, IsMoreCapable ch → ∀ (code : BCBlockCode X Y₁ Y₂ M₁ M₂ n),
      ∃ (K : ℕ) (P_UX : FinDist (Fin K × X)), 1 ≤ K ∧
        let Q := auxBcJoint ch P_UX
        Real.logb 2 (M₂ : ℝ) / (n : ℝ) ≤ rvMutualInfo Q (fun ω => ω.1.1) (fun ω => ω.2.2) +
            fanoAllowance M₂ (bcErr2 hM₁ hM₂ ch code) / (n : ℝ) ∧
        (Real.logb 2 (M₁ : ℝ) + Real.logb 2 (M₂ : ℝ)) / (n : ℝ) ≤ rvMutualInfo Q (fun ω => ω.1.1) (fun ω => ω.2.2) +
            rvCondMutualInfo Q (fun ω => ω.1.2) (fun ω => ω.2.1) (fun ω => ω.1.1) +
            (fanoAllowance M₁ (bcErr1 hM₁ hM₂ ch code) + fanoAllowance M₂ (bcErr2 hM₁ hM₂ ch code)) / (n : ℝ) ∧
        (Real.logb 2 (M₁ : ℝ) + Real.logb 2 (M₂ : ℝ)) / (n : ℝ) ≤ rvMutualInfo Q (fun ω => ω.1.2) (fun ω => ω.2.1) +
            (fanoAllowance M₁ (bcErr1 hM₁ hM₂ ch code) + fanoAllowance M₂ (bcErr2 hM₁ hM₂ ch code)) / (n : ℝ))
  -- Marton Fourier–Motzkin elimination, UVW containment, and exact sum-rate slack identity.
  martonInnerOuterAndSlack :
    (∀ {R₁ R₂ I₁ I₂ I₁₂ : ℝ}, 0 ≤ I₁₂ →
      ((∃ R₁' R₂' : ℝ, 0 ≤ R₁' ∧ 0 ≤ R₂' ∧ I₁₂ ≤ R₁' + R₂' ∧ R₁ + R₁' ≤ I₁ ∧ R₂ + R₂' ≤ I₂) ↔
        (R₁ ≤ I₁ ∧ R₂ ≤ I₂ ∧ R₁ + R₂ ≤ I₁ + I₂ - I₁₂))) ∧
    (∀ {X Y₁ Y₂ : Type} [Fintype X] [Fintype Y₁] [Fintype Y₂]
      [DecidableEq X] [DecidableEq Y₁] [DecidableEq Y₂] {ch : DMBC X Y₁ Y₂} {R₀ R₁ R₂ : ℝ},
      InMartonCommonInner ch R₀ R₁ R₂ → InNairElGamalOuter ch R₀ R₁ R₂) ∧
    (∀ {Ω A₁ A₂ B₁ B₂ : Type} [Fintype Ω] [Fintype A₁] [Fintype A₂] [Fintype B₁] [Fintype B₂]
      [DecidableEq A₁] [DecidableEq A₂] [DecidableEq B₁] [DecidableEq B₂]
      (Q : FinDist Ω) (U₁ : Ω → A₁) (U₂ : Ω → A₂) (Y₁ : Ω → B₁) (Y₂ : Ω → B₂),
      rvEntropy Q (fun ω => (Y₁ ω, Y₂ ω)) -
        (rvMutualInfo Q U₁ Y₁ + rvMutualInfo Q U₂ Y₂ - rvMutualInfo Q U₁ U₂) =
      rvCondEntropy Q (fun ω => (Y₁ ω, Y₂ ω)) (fun ω => (U₁ ω, U₂ ω)) +
        rvCondMutualInfo Q U₁ Y₂ Y₁ + rvCondMutualInfo Q U₂ (fun ω => (U₁ ω, Y₁ ω)) Y₂)
  -- Complete Blackwell broadcast channel separation (correlated `log₂ 3` vs. independent `< log₂ 3`).
  blackwellSeparation :
    ((blackwellOut 0 = (false, false) ∧ blackwellOut 1 = (false, true) ∧
        blackwellOut 2 = (true, false)) ∧
      (∀ x y : Fin 3, blackwellOut x = blackwellOut y → x = y) ∧
      (∀ x : Fin 3, blackwellOut x ≠ (true, true))) ∧
    (¬ IsMoreCapable blackwellBC ∧ ¬ IsMoreCapable blackwellBC.swap) ∧
    ((2 / 3 + binaryEntropy (1 / 3) = Real.logb 2 3) ∧
      InMartonPrivateInner blackwellBC (2 / 3) (binaryEntropy (1 / 3)) ∧
      InMartonPrivateInner blackwellBC (binaryEntropy (1 / 3)) (2 / 3)) ∧
    ((∀ (P₁ P₂ : FinDist (Fin 3)) {lam : ℝ}, 0 ≤ lam → lam ≤ 1 →
        lam * rvMutualInfo (finDistBind P₁ blackwellBC.channel) Prod.fst (fun ω => ω.2.1) +
          (1 - lam) * rvMutualInfo (finDistBind P₂ blackwellBC.channel) Prod.fst (fun ω => ω.2.2) ≤ 1) ∧
      1 < (1 / 2 : ℝ) + binaryEntropy (1 / 4) ∧
      InMartonPrivateInner blackwellBC 1 (binaryEntropy (1 / 4) - 1 / 2)) ∧
    (∀ {U₁ U₂ : Type} [Fintype U₁] [Fintype U₂] [DecidableEq U₁] [DecidableEq U₂]
      (P_AUX : FinDist ((U₁ × U₂) × Fin 3)),
      let Q := auxBcJoint blackwellBC P_AUX
      rvMutualInfo Q (fun ω => ω.1.1.1) (fun ω => ω.1.1.2) = 0 →
      rvMutualInfo Q (fun ω => ω.1.1.1) (fun ω => ω.2.1) +
        rvMutualInfo Q (fun ω => ω.1.1.2) (fun ω => ω.2.2) < Real.logb 2 3)
  -- Bridge to the repository's Körner hypergraph-entropy and Newman–Wigderson formula atlas.
  hypergraphFormulaAtlas : KornerNewmanWigdersonAtlas

/-- Unconditional instantiation of `MartonBroadcastBlackwellSeparationPackage`. -/
theorem marton_broadcast_blackwell_separation_package :
    MartonBroadcastBlackwellSeparationPackage where
  marginalInvarianceAndHierarchy :=
    ⟨fun hM₀ hM₁ hM₂ => fun hsm code => bc3Error_eq_of_sameMarginals hM₀ hM₁ hM₂ hsm code,
     fun ch => isStochDegraded_iff_exists_physDegraded ch,
     fun ch => dmbc_degradation_hierarchy ch⟩
  stochDegradedConverse := fun hM₁ hM₂ hn => fun hsd code =>
    stochDegraded_bc_fano_converse hM₁ hM₂ hn hsd code
  nairElGamalUVWConverse := fun hM₀ hM₁ hM₂ hn ch code =>
    nair_el_gamal_uvw_fano_converse hM₀ hM₁ hM₂ hn ch code
  kornerMartonAndMoreCapableConverses :=
    ⟨fun hM₀ hM₁ hn ch code => korner_marton_degraded_msg_fano_converse hM₀ hM₁ hn ch code,
     fun hM₁ hM₂ hn => fun hMC code => moreCapable_bc_fano_converse hM₁ hM₂ hn hMC code⟩
  martonInnerOuterAndSlack :=
    ⟨fun hI₁₂ => marton_fourier_motzkin_elimination hI₁₂,
     fun hm => martonCommonInner_subset_nairElGamalOuter hm,
     fun Q U₁ U₂ Y₁ Y₂ => marton_sum_rate_slack_identity Q U₁ U₂ Y₁ Y₂⟩
  blackwellSeparation :=
    ⟨witness_blackwell_transitions_decide,
     blackwell_not_moreCapable_both_ways,
     ⟨blackwell_correlated_achieves_log2_3.{0}.2.1,
      blackwell_correlated_achieves_log2_3.{0}.2.2.1,
      blackwell_correlated_achieves_log2_3.{0}.2.2.2⟩,
     ⟨fun P₁ P₂ => fun h0 h1 => blackwell_timeSharing_le_one P₁ P₂ h0 h1,
      blackwell_indep_binary_beats_timeSharing.1,
      blackwell_indep_binary_beats_timeSharing.2⟩,
     fun P_AUX hind => blackwell_independent_aux_strictly_below_log2_3.1 P_AUX hind⟩
  hypergraphFormulaAtlas := hypergraph_entropy_newman_wigderson_grand_atlas

/-! ## Section 4: Master Unconditional Atlas & Single Optional `Peano`-Guarded Grand Capstone -/

/-- **Master Unconditional Atlas (`NonCausalStateAndBroadcastAtlas`):**
Unites non-causal state-dependent channel coding, dirty-paper Gaussian broadcast coding, and general
2-receiver broadcast inner/outer bounds with the Blackwell separation, hypergraph entropy, noiseless
source coding, and unconditional complexity anchors (`0` `Peano` consistency assumptions). -/
structure NonCausalStateAndBroadcastAtlas : Prop where
  -- Gel'fand–Pinsker non-causal state capacity, stuck-at separation, Cover–Chiang duality, & coding bridges.
  gpSourceChannel : GelfandPinskerSourceChannelPackage
  -- Costa dirty-paper invariance, MMSE identity, naive-alpha failures, & Bergmans superposition.
  costaGaussianBroadcast : CostaDirtyPaperGaussianBroadcastPackage
  -- Broadcast degradation hierarchy, UVW/more-capable/KM converses, Marton inner bound, & Blackwell separation.
  martonBroadcastBlackwell : MartonBroadcastBlackwellSeparationPackage
  -- Sharpness hierarchy and concrete kernel-verified witnesses from `McM56EntropyOptimalityTheorem`.
  mcm56Sharpness :
    (IsPrefixFree prefixCode01011 ∧
      (IsUniquelyDecodable suffixCode01 ∧ ¬ IsPrefixFree suffixCode01)) ∧
    (decideUniquelyDecodable prefixCode01011 = true ∧
      decideUniquelyDecodable ambiguousFourCode = false)
  -- Unconditional `NaturalProofsBarrier.switchedHardTable_collapses_iff` anchor.
  switchedCollapseEquiv : ∀ (n : Nat), 4 ≤ n →
    (PNP.ConstructiveKarpLipton.HasCircuitOfBitSize
      (PNP.ConstructiveKarpLipton.evalTable n (PNP.NaturalProofsBarrier.switchedHardTable n (2 ^ n - 1)))
      n (2 ^ n - 1) ↔
      PNP.NaturalProofsBarrier.switchedCollapseTrigger n = true)

/-- **Master Unconditional Atlas Theorem (`nonCausal_state_and_broadcast_coding_atlas`):**
Instantiates `NonCausalStateAndBroadcastAtlas` unconditionally (`0` `Peano` consistency hypotheses)
using only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). -/
theorem nonCausal_state_and_broadcast_coding_atlas : NonCausalStateAndBroadcastAtlas where
  gpSourceChannel := gelfand_pinsker_source_channel_package
  costaGaussianBroadcast := costa_dirty_paper_gaussian_broadcast_package
  martonBroadcastBlackwell := marton_broadcast_blackwell_separation_package
  mcm56Sharpness :=
    ⟨⟨mcm56_sharpness_and_concrete_witnesses.1.1, mcm56_sharpness_and_concrete_witnesses.1.2.1⟩,
     ⟨mcm56_sharpness_and_concrete_witnesses.2.2.2.1,
      mcm56_sharpness_and_concrete_witnesses.2.2.2.2.2.2.2.2.2⟩⟩
  switchedCollapseEquiv := fun n hn => PNP.NaturalProofsBarrier.switchedHardTable_collapses_iff n hn

/-- **Single `Peano`-Guarded Grand Capstone
(`nonCausal_state_broadcast_and_barriers_grand_capstone`):**
Isolates `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` strictly to this single final
capstone theorem, combining:
1. All unconditional non-causal state-dependent channel, dirty-paper Gaussian, broadcast inner/outer
   bound, Blackwell separation, hypergraph-entropy, and noiseless coding theorems
   (`nonCausal_state_and_broadcast_coding_atlas`,
   `GrandBarrierSynthesis.unconditional_constructive_separations_choice_free`,
   `GrandBarrierSynthesis.seven_way_not_inP_satWord_equivalence`);
2. The `Peano`-consistent anti-largeness and Gödel-incompleteness barrier theorems
   (`NaturalProofsBarrier.switchedHardTable_genuinely_hard_in_nat`,
   `NaturalProofsBarrier.pa_cannot_prove_no_contradiction_trigger`);
3. The four-barrier synthesis (`GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`). -/
theorem nonCausal_state_broadcast_and_barriers_grand_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    Nonempty NonCausalStateAndBroadcastAtlas ∧
    ((∀ n : Nat, PNP.NaturalProofsBarrier.switchedCollapseTrigger n = false) ∧
      (∀ n S : Nat, PNP.NaturalProofsBarrier.switchedHardTable n S =
        PNP.ConstructiveKarpLipton.firstHardTable n S) ∧
      (∀ n S : Nat, S + 1 ≤ 2 ^ n →
        ¬ PNP.ConstructiveKarpLipton.HasCircuitOfBitSize
          (PNP.ConstructiveKarpLipton.evalTable n (PNP.NaturalProofsBarrier.switchedHardTable n S)) n S)) ∧
    ((∀ K : Nat, FFL.FirstOrder.Arithmetic.Peano ⊢
        ∼ PNP.FiniteObstruction.boundedProofLE K) ∧
      (FFL.FirstOrder.Arithmetic.Peano ⊬ PNP.NaturalProofsBarrier.switchedGuardASTSentence) ∧
      (FFL.FirstOrder.Arithmetic.Peano ⊬ PNP.NaturalProofsBarrier.switchedGuardBlueprintSentence) ∧
      (FFL.FirstOrder.Arithmetic.Peano ⊬ PNP.NaturalProofsBarrier.switchedNonCollapsePiSentence)) ∧
    (¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang) ∧
    ((¬ PNP.SATCertificate.InP PNP.SATCertificate.satWord) ↔
      (¬ PNP.SATCertificate.satExists.Evalb (M := Nat) ![])) ∧
    (∃ p₁ p₂ : PNP.BinaryMachine.Program,
      (∀ (x : PNP.BinaryMachine.Word) (m T : Nat) (w : PNP.BinaryMachine.Word),
        w.length = m →
        PNP.BinaryMachine.evaluate p₁ (x ++ w) T = PNP.BinaryMachine.evaluate p₂ (x ++ w) T) ∧
      (∀ (x : PNP.BinaryMachine.Word) (m T : Nat),
        PNP.SATCertificate.compileTableauWord p₁ x m T ≠
          PNP.SATCertificate.compileTableauWord p₂ x m T)) :=
  let hnat := PNP.NaturalProofsBarrier.switchedHardTable_genuinely_hard_in_nat
  let hpa := PNP.NaturalProofsBarrier.pa_cannot_prove_no_contradiction_trigger
  let hcore := PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free
  let h7 := PNP.GrandBarrierSynthesis.seven_way_not_inP_satWord_equivalence
  let h4 := PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  ⟨⟨nonCausal_state_and_broadcast_coding_atlas⟩,
   hnat,
   ⟨hpa.1, hpa.2.1, hpa.2.2.1, hpa.2.2.2.1⟩,
   hcore.2.1,
   h7.1,
   h4.1.2⟩

end PNP.NonCausalStateAndBroadcastCodingAtlas
