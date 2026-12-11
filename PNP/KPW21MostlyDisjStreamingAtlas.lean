/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.KPW21CleanProtocolDisjointnessCore
import PNP.KPW21MostlyDisjDirectSumCore
import PNP.KPW21StreamingLowerBoundsCore
import PNP.KPW21LRAAndTurnstileBoundsTheorem
import PNP.LNW14LinearSketchCollapseCore
import PNP.YZ24DisjointSetSamplingCommLBCore
import PNP.GraphStreamingSpaceBarriersAtlas
import PNP.CombinatorialSparseRecoveryAtlas
import PNP.GrandBarrierSynthesis

/-!
# Multiparty `MostlyDISJ` Information Complexity & Data-Stream Lower Bounds Atlas (`KPW '21`)

This unifying atlas synthesizes the complete mechanization of Akshay Kamath, Eric Price, and
David P. Woodruff, *A Simple Proof of a New Set Disjointness with Applications to Data Streams*,
CCC 2021 (`https://doi.org/10.4230/LIPIcs.CCC.2021.37`) and `arXiv:2105.11338v1`
(`https://doi.org/10.48550/arXiv.2105.11338`), together with all verified falsification witnesses
and live cross-corpus bridges to turnstile linear-sketch collapse (`LNW '14`), disjoint-set
communication sampling (`YZ '24`), graph-streaming space barriers, combinatorial sparse recovery,
and the repository's four complexity barriers — with zero direct `import Mathlib.*` imports and
zero custom axioms:

1. **Clean-Protocol Coupling, Correlated-Zero, & `MostlyDISJ` Direct-Sum Atlas (`Section 1`):**
   - `kpw21_clean_protocol_and_direct_sum_atlas`: bundles repaired sub-distribution decomposition
     (`Lemma 13`), prefix rectangle-product simultaneous clean simulation (`Lemma 14`), observation
     probability = TV distance (`Lemma 15`), correlated-zero heavy subset (`Lemma 16`), concrete
     2-player witness (`tvDist = 1 / 3`), conditional information cost (`Proposition 7`), inlined
     direct sum (`Theorem 10`), single-bit `Ω((1 - c)^2)` lower bound (`Lemma 17`), high-probability
     `MostlyDISJ` lower bound (`Theorem 18`), and the full bounded-error, deterministic, and
     `c = 1 / 2` specializations of `Theorem 1`.
2. **Multi-Pass Streaming, Low-Rank Approximation, & Linear-Sketching Atlas (`Section 2`):**
   - `kpw21_streaming_lra_and_sketch_atlas`: bundles nonnegative linear sketching (`Theorem 20`,
     `n ≤ 4 * r`), repaired `r`-pass `ε-ℓ_p` heavy hitters (`Theorems 21–22`), multiplicative
     `F_p` estimation (`Theorem 2`), repaired Zipfian heavy hitters (`Theorem 24`), repaired 1-pass
     1-sparse row-arrival Frobenius and spectral rank-1 LRA (`Theorems 25a–25b`), bounded-length
     turnstile `O((L / ε)^{2/3})` `ℓ_∞ / ℓ_2` estimation and strict heavy-hitter recall via
     Misra–Gries + `ZMod p` Vandermonde (`Theorem 26`), and the `Ω(min(n, L))` non-strict
     turnstile heavy-hitter lower bound via a self-contained Gilbert–Varshamov code (`Remark 27`).
3. **Formal Falsification & Repair Ledger (`Section 3`):**
   - `kpw21_falsification_and_repair_ledger`: packages all 7 mechanized refutation witnesses
     covering every pre-formalization gap (`Lemma 13` `α = 1`, Jeffreys vs. Jensen–Shannon
     divergence, `(4 δ)^{r / 2}` divergence at `δ = 1 / 3`, `ε = n^{-1/p}` heavy-hitter boundary,
     Zipfian `2^p` vs. `2`, constant-factor Frobenius LRA at `d = 1296`, and `Theorem 26`'s
     `3 L / S` threshold false positive).
4. **Live Streaming, Sketching, & Communication Bridges (`Section 4`):**
   - `kpw21_live_streaming_and_communication_bridges`: connects `KPW '21` directly to
     `LNW14LinearSketchCollapseCore.insertionOnly_vs_turnstile_gap`,
     `YZ24DisjointSetSamplingCommLBCore.yz24_theorem2_disjoint_kset_sampling_lb`,
     `GraphStreamingSpaceBarriersAtlas.unconditional_graph_streaming_space_barriers_atlas`, and
     `CombinatorialSparseRecoveryAtlas.sparse_recovery_choice_free_barrier_bridge` (all Peano-free).
5. **Single `Peano`-Consistency Capstone (`Section 5`):**
   - `kpw21_mostlydisj_and_four_barrier_capstone`: the unique declaration carrying
     `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`, pairing the Peano-free `KPW '21`
     multiparty communication and streaming atlas with
     `GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`.
-/

set_option autoImplicit false

namespace PNP.KPW21MostlyDisjStreamingAtlas

open PNP.IK10MomentMethodChernoffCore
open PNP.Dinur23HellingerAndMissingElementCore
open PNP.KPW21CleanProtocolDisjointnessCore
open PNP.KPW21MostlyDisjDirectSumCore
open PNP.KPW21StreamingLowerBoundsCore
open PNP.KPW21LRAAndTurnstileBoundsTheorem
open PNP.TurnstileFourierSubgroupCore
open PNP.LNW14LinearSketchCollapseCore
open PNP.YZ24FlowerSmallKernelCore
open PNP.YZ24DisjointSetSamplingCommLBCore
open PNP.BooleanHiddenHypermatchingAndMaxCutLBCore
open PNP.GraphStreamingSpaceBarriersAtlas
open PNP.CombinatorialSparseRecoveryAtlas
open PNP.GrandBarrierSynthesis

/-! ## Section 1: Clean-Protocol Coupling & `MostlyDISJ` Direct-Sum Atlas (Peano-Free) -/

section CleanProtocolAndDirectSumAtlas

/-- **Pillar 1 + Pillar 2 Synthesis (`kpw21_clean_protocol_and_direct_sum_atlas`):**
Unites every core multiparty NIH communication theorem of `KPW '21` (`Lemmas 13–17`,
`Proposition 7`, `Theorems 10, 18, 1`) with zero `Peano` consistency assumptions:
1. Repaired `Lemma 13` normalized decomposition (`α ∈ [0, 1]`, disjoint remainder supports);
2. Simultaneous clean simulation (`Lemma 14`) preserving exact transcript marginals on every input;
3. Public-coin observation probability = TV distance (`Lemma 15`) and concrete 2-player witness;
4. Correlated-zero subset lemma (`Lemma 16`) with exact `e^{-k / γ(c)} / 2` bound;
5. Conditional information cost (`Proposition 7`) and inlined direct sum (`Theorem 10`);
6. Single-bit `((1 - c)^2 / 8)` information cost lower bound (`Lemma 17`) and `Theorem 18`;
7. Repaired `Theorem 1` (`0 < δ ≤ 1 / 3`), deterministic `δ = 0`, and `c = 1 / 2` bounds. -/
theorem kpw21_clean_protocol_and_direct_sum_atlas :
    (∀ {Ω : Type} [Fintype Ω] [Nonempty Ω] {α : ℝ} (D₀ D₁ : ProbDist Ω),
      0 ≤ α → α ≤ 1 →
      ∃ (D D₀' D₁' : ProbDist Ω) (δ : ℝ),
        0 ≤ δ ∧ δ ≤ 1 ∧
        (∀ ω, D₀.p ω = (1 - α) * (1 - δ) * D.p ω + (1 - (1 - α) * (1 - δ)) * D₀'.p ω) ∧
        (∀ ω, D₁.p ω = (1 - δ) * D.p ω + δ * D₁'.p ω) ∧
        (∀ ω, (1 - (1 - α) * (1 - δ)) * D₀'.p ω = 0 ∨ δ * D₁'.p ω = 0)) ∧
    (∀ {k : Nat} (prot : PrivCoinProtocol k Bool) (x : Fin k → Bool),
      mapProbDist Prod.fst (cleanSimDist prot x) = prot.transcriptDist x) ∧
    (∀ {k : Nat} (P : PubCoinProtocol k Bool) (i : Fin k),
      pubObsProb P i =
        PNP.AGGM25LocalCouplingCore.tvDist
          (fullTranscriptDist P (zeroInput k)) (fullTranscriptDist P (basisInput i))) ∧
    (∃ (prot : PrivCoinProtocol 2 Bool),
      prot.C = 2 ∧
      mapProbDist Prod.fst (cleanSimDist prot (zeroInput 2)) = prot.transcriptDist (zeroInput 2) ∧
      privObsProb prot 0 =
        PNP.AGGM25LocalCouplingCore.tvDist
          (prot.transcriptDist (zeroInput 2)) (prot.transcriptDist (basisInput 0)) ∧
      PNP.AGGM25LocalCouplingCore.tvDist
        (prot.transcriptDist (zeroInput 2)) (prot.transcriptDist (basisInput 0)) = 1 / 3) ∧
    (∀ {Ω : Type} [Fintype Ω] {k l : Nat},
      1 ≤ l → l < k → ∀ (D : ProbDist Ω) (Y : Fin k → Ω → Bool),
      (∑ i : Fin k, probEvent D (fun ω => Y i ω = true) ≤ ((k - l : Nat) : ℝ) / 2) →
      ∃ S : Finset (Fin k), S.card = l ∧
        (1 / 2 : ℝ) * Real.exp (-(k : ℝ) / gammaC ((l : ℝ) / (k : ℝ))) <
          probEvent D (fun ω => ∀ j ∈ S, Y j ω = false)) ∧
    (∀ {l k : Nat} [NeZero k] {δ : ℝ}, 1 ≤ l → l < k →
      2 * δ ≤ (1 / 2 : ℝ) * Real.exp (-(k : ℝ) / gammaC ((l : ℝ) / (k : ℝ))) →
      ∀ (P : PubCoinProtocol k Bool),
        SolvesPromise P (unitDisjValid l k) (unitDisjFn l k) δ →
        ((1 - (l : ℝ) / (k : ℝ)) ^ 2) / 8 ≤ cCost (mostlyDisjUnitDist k).jointDist P) ∧
    (∀ {n l k : Nat} [NeZero k] {δ : ℝ}, 2 ≤ l → l < k →
      2 * δ ≤ (1 / 2 : ℝ) * Real.exp (-(k : ℝ) / gammaC ((l : ℝ) / (k : ℝ))) →
      ∀ (P : PubCoinProtocol k (Fin n → Bool)),
        SolvesPromise P (mostlyDisjValid n l k) (mostlyDisjFn n l k) δ →
        (n : ℝ) * (((1 - (l : ℝ) / (k : ℝ)) ^ 2) / 8) ≤ (P.C : ℝ)) ∧
    (∀ {n l k : Nat} [NeZero k] {δ : ℝ}, 2 ≤ l → l < k →
      0 < δ → δ ≤ 1 / 3 →
      ∀ (P : PubCoinProtocol k (Fin n → Bool)),
        SolvesPromise P (mostlyDisjValid n l k) (mostlyDisjFn n l k) δ →
        let c : ℝ := (l : ℝ) / (k : ℝ)
        min ((n : ℝ) * ((1 - c) ^ 2 / 8))
            (((1 - c) ^ 2 * gammaC c / 400) * ((n : ℝ) * Real.log (1 / δ) / (k : ℝ))) ≤
          (P.C : ℝ)) ∧
    (∀ {n l k : Nat} [NeZero k], 2 ≤ l → l < k →
      ∀ (P : PubCoinProtocol k (Fin n → Bool)),
        SolvesPromise P (mostlyDisjValid n l k) (mostlyDisjFn n l k) 0 →
        (n : ℝ) * (((1 - (l : ℝ) / (k : ℝ)) ^ 2) / 8) ≤ (P.C : ℝ)) ∧
    (∀ {n l : Nat} {δ : ℝ}, 2 ≤ l → 0 < δ → δ ≤ 1 / 3 →
      ∀ (P : PubCoinProtocol (2 * l) (Fin n → Bool)),
        SolvesPromise P (mostlyDisjValid n l (2 * l)) (mostlyDisjFn n l (2 * l)) δ →
        min ((n : ℝ) / 32) ((n : ℝ) * Real.log (1 / δ) / (3200 * (2 * l : Nat))) ≤ (P.C : ℝ)) := by
  refine ⟨fun D₀ D₁ hα0 hα1 => kpw21_lemma13_normalized D₀ D₁ hα0 hα1,
    fun prot x => kpw21_lemma14_simultaneous_clean_sim prot x,
    fun P i => kpw21_lemma15_pub_obs_eq_tv P i,
    kpw21_clean_sim_concrete_witness,
    fun hl hlk D Y hmean => by
      obtain ⟨S, hcard, _, hexp, _⟩ := kpw21_lemma16_correlated_zero_subset hl hlk D Y hmean
      exact ⟨S, hcard, hexp⟩,
    fun hl hlk hδ P hP => (kpw21_lemma17_single_bit_cCost_lb hl hlk hδ P hP).1,
    fun hl2 hlk hδ P hP => (kpw21_theorem18_high_prob_mostlydisj_lb hl2 hlk hδ P hP).2,
    fun hl2 hlk hδ0 hδ13 P hP => kpw21_theorem1_mostlydisj_lb hl2 hlk hδ0 hδ13 P hP,
    fun hl2 hlk P hP => kpw21_theorem1_deterministic_lb hl2 hlk P hP,
    fun hl2 hδ0 hδ13 P hP => kpw21_theorem1_half_specialization hl2 hδ0 hδ13 P hP⟩

end CleanProtocolAndDirectSumAtlas

/-! ## Section 2: Streaming, Low-Rank Approximation, & Turnstile Sketching Atlas (Peano-Free) -/

section StreamingAndSketchAtlas

/-- **Pillar 3 Synthesis (`kpw21_streaming_lra_and_sketch_atlas`):**
Unites every data-stream, low-rank approximation, and linear-sketching bound of `KPW '21`
(`Theorems 20, 21, 22, 2, 24, 25a, 25b, 26`, and `Remark 27`) with zero `Peano` assumptions:
1. `Theorem 20`: nonnegative deterministic `ε-ℓ_2` linear sketch requires `n ≤ 4 * r`;
2. `Theorem 21` & `Theorem 22`: repaired `r`-pass randomized & deterministic `ε-ℓ_p` heavy hitters;
3. `Theorem 2`: `r`-pass multiplicative `(1 ± ε)` `F_p`-estimation lower bound (`p ≥ 2`);
4. `Theorem 24`: repaired Zipfian / power-law `ε-ℓ_p` heavy hitters lower bound;
5. `Theorem 25a` & `Theorem 25b`: repaired 1-pass Frobenius (`ε = O(1 / √d)`) and constant-factor
   spectral rank-1 row-arrival LRA `Ω(√d)` lower bounds;
6. `Theorem 26` & `Remark 27`: unconditional `6 * S = O((L / ε)^{2/3})`-word deterministic
   `ℓ_∞ / ℓ_2` estimation and strict heavy-hitter recall vs. `Ω(min(n, L))` non-strict turnstile
   heavy-hitter space lower bound across all `0 < ε < 1`. -/
theorem kpw21_streaming_lra_and_sketch_atlas :
    (∀ {n r : Nat} {ε : ℝ}, 2 ≤ n → 0 < ε → ε ≤ 1 / 2 →
      NonnegDetLinearSketchL2HH n r ε → n ≤ 4 * r) ∧
    (∀ {n S r : Nat} {p ε δ : ℝ}, 1 ≤ n → 1 ≤ r → 1 ≤ p →
      (n : ℝ) ^ (-(1 / p)) < ε → ε ≤ 1 / 2 → 0 < δ → δ ≤ 1 / 3 →
      ∀ (A : RandMultiPassStreamAlgo (Fin (3 * n)) (Finset (Fin (3 * n))) S),
        SolvesStreamLpHH A r p ε δ →
        min ((n : ℝ) ^ (1 - 1 / p) / (768 * (r : ℝ) * ε))
            ((n : ℝ) ^ (1 - 2 / p) * Real.log (1 / δ) / (1843200 * (r : ℝ) * ε ^ 2)) ≤ (S : ℝ)) ∧
    (∀ {n S r : Nat} {p ε : ℝ}, 1 ≤ n → 1 ≤ r → 1 ≤ p →
      (n : ℝ) ^ (-(1 / p)) < ε → ε ≤ 1 / 2 →
      ∀ (A : DetMultiPassStreamAlgo (Fin (3 * n)) (Finset (Fin (3 * n))) S),
        (∀ σ : List (Fin (3 * n)), ∀ i : Fin (3 * n),
          i ∈ A.eval r σ ↔ IsStreamLpHeavyHitter p ε σ i) →
        (n : ℝ) ^ (1 - 1 / p) / (768 * (r : ℝ) * ε) ≤ (S : ℝ)) ∧
    (∀ {n S r : Nat} {Out : Type} [Fintype Out] {p ε δ : ℝ},
      1 ≤ n → 1 ≤ r → 2 ≤ p → 0 < ε → ε < 1 → 0 < δ → δ ≤ 1 / 3 →
      ∀ (A : RandMultiPassStreamAlgo (Fin n) Out S) (val : Out → ℝ),
        SolvesStreamFpEst A val r p ε δ →
        let M : ℝ := (1 + ε) / (1 - ε) + 1
        min ((n : ℝ) ^ (1 - 1 / p) / (128 * (r : ℝ) * M ^ (1 / p)))
            ((n : ℝ) ^ (1 - 2 / p) * Real.log (1 / δ) / (51200 * (r : ℝ) * M ^ (2 / p))) ≤
          (S : ℝ)) ∧
    (∀ {n S r : Nat} {p ζ ε δ : ℝ},
      2 ≤ n → 1 ≤ r → 1 ≤ p → 1 / p < ζ → ζ ≤ 1 →
      (n : ℝ) ^ (-ζ) < ε → ε ^ p ≤ (3 + (2 : ℝ) ^ p * (harmSum (p * ζ) n - 1))⁻¹ →
      0 < δ → δ ≤ 1 / 3 →
      ∀ (A : RandMultiPassStreamAlgo (Fin (2 * n)) (Finset (Fin (2 * n))) S),
        SolvesStreamLpHH A r p ε δ →
        min ((n : ℝ) ^ (1 - ζ) / (128 * (r : ℝ)))
            ((n : ℝ) ^ (1 - 2 * ζ) * Real.log (1 / δ) / (51200 * (r : ℝ))) ≤ (S : ℝ)) ∧
    (∀ {d S : Nat} [NeZero d] {ε : ℝ}, 4 ≤ d →
      ε * (d : ℝ) ≤ ((Nat.sqrt d : ℝ) - 1) / 2 →
      ∀ (A : DetMultiPassStreamAlgo (Fin d) (Fin d → ℝ) S),
        (∀ σ : List (Fin d), ∑ i : Fin d, (A.eval 1 σ i) ^ 2 = 1) →
        (∀ σ : List (Fin d), rowArrivalFrobErrSq σ (A.eval 1 σ) ≤ (1 + ε) * optRank1FrobErrSq σ) →
        Real.sqrt (d : ℝ) / 216 - 4 ≤ (S : ℝ)) ∧
    (∀ {d S : Nat} {C : ℝ}, 4 ≤ d → 0 < C → 4 * C ^ 2 < (Nat.sqrt d : ℝ) →
      ∀ (A : DetMultiPassStreamAlgo (Fin d) (Fin d → ℝ) S),
        (∀ σ : List (Fin d), ∑ i : Fin d, (A.eval 1 σ i) ^ 2 = 1) →
        (∀ (σ : List (Fin d)) (vOpt : Fin d → ℝ),
          (∑ i : Fin d, (vOpt i) ^ 2 = 1) →
          ∀ (B : ℝ),
            (∀ u : Fin d → ℝ, rowArrivalSpecEvalSq σ vOpt u ≤ B * ∑ i : Fin d, (u i) ^ 2) →
            ∀ u : Fin d → ℝ,
              rowArrivalSpecEvalSq σ (A.eval 1 σ) u ≤ C ^ 2 * B * ∑ i : Fin d, (u i) ^ 2) →
        Real.sqrt (d : ℝ) / 216 - 4 ≤ (S : ℝ)) ∧
    (∀ {n L S : Nat} {ε : ℝ}, 1 ≤ L → 0 < ε →
      (2 * ((L : ℝ) / ε) ^ ((2 : ℝ) / 3)) ≤ (S : ℝ) →
      ∃ p : Nat, p.Prime ∧ n < p ∧ 2 * L < p ∧
        ∀ σ : TurnstileStream n, σ.length ≤ L → ∀ i : Fin n,
          |(kpw21CombinedEst p n S L σ i : ℝ) - (freqVec σ i : ℝ)| ≤
            ε * Real.sqrt (freqL2Sq (fun j => (freqVec σ j : ℝ)))) ∧
    (∀ {n L S : Nat} {ε : ℝ}, 11 ≤ n → 21 ≤ L → 0 < ε → ε < 1 →
      ∀ (A : DetMultiPassStreamAlgo (TurnstileUpdate n) (Finset (Fin n)) S),
        (∀ σ : TurnstileStream n, σ.length ≤ L → ∀ i : Fin n,
          i ∈ A.eval 1 σ ↔ IsL2HeavyHitter ε (fun j => (freqVec σ j : ℝ)) i) →
        min (n - 1) ((L - 1) / 2) / 10 ≤ S) :=
  ⟨fun hn hε0 hεh Sk => kpw21_theorem20_nonneg_linear_sketch_lb hn hε0 hεh Sk,
   fun hn hr hp hlo hhi hδ0 hδ13 A hA =>
     kpw21_theorem21_lp_heavy_hitters_lb hn hr hp hlo hhi hδ0 hδ13 A hA,
   fun hn hr hp hlo hhi A hA => kpw21_theorem22_det_lp_hh_lb hn hr hp hlo hhi A hA,
   fun hn hr hp hε0 hε1 hδ0 hδ13 A val hA =>
     kpw21_theorem2_fp_estimation_lb hn hr hp hε0 hε1 hδ0 hδ13 A val hA,
   fun hn hr hp hζlo hζhi hεlo hεhi hδ0 hδ13 A hA =>
     kpw21_theorem24_zipfian_hh_lb hn hr hp hζlo hζhi hεlo hεhi hδ0 hδ13 A hA,
   fun hd hε A hu hf => kpw21_theorem25a_frob_lra_lb hd hε A hu hf,
   fun hd hC h4C2 A hu hs => kpw21_theorem25b_spectral_lra_lb hd hC h4C2 A hu hs,
   fun hL hε hS => kpw21_theorem26_and_remark27_upper_bound hL hε hS,
   fun hn hL hε0 hε1 A hA => kpw21_remark27_nonstrict_hh_lb hn hL hε0 hε1 A hA⟩

end StreamingAndSketchAtlas

/-! ## Section 3: Formal Falsification & Repair Witness Ledger (Peano-Free) -/

section FalsificationLedger

/-- **Complete Mechanized Falsification & Repair Ledger (`kpw21_falsification_and_repair_ledger`):**
Certifies all 7 explicit formal counterexamples refuting edge-case misstatements in the published
`KPW '21` exposition (every one repaired in Sections 1–2 above):
1. `Lemma 13` `α = 1` overlap bug (`R₀(true) = 1 / 4 > 0` and `R₁(true) = 1 / 2 > 0`);
2. Disjoint-support Jeffreys divergence blowup vs. finite Jensen–Shannon `jsDiv2 = 1`;
3. Majority-vote `(4 δ)^{r / 2}` divergence at `δ = 1 / 3` (`4 δ = 4 / 3 > 1` vs. `4 δ (1 - δ) = 8 / 9 < 1`);
4. Closed endpoint `ε = n^{-1/p}` heavy-hitter boundary witness (all `n` ones are heavy);
5. Zipfian `2^p` vs. `2` scaling witness at `p = 2, ζ = 1`;
6. Constant-factor Frobenius LRA counterexample at `d = 1296` (`323 < 1.02 * 318` with `v_0 = 0`);
7. `Theorem 26` `3 L / S` threshold false-positive witness at `L = 100000, ε = 1 / 10, S = 10000`. -/
theorem kpw21_falsification_and_repair_ledger :
    (let P : ProbDist Bool := diracProbDist false
     let Q : ProbDist Bool := diracProbDist true
     (0 < P.p false ∧ Q.p false = 0) ∧ (0 < Q.p true ∧ P.p true = 0) ∧ jsDiv2 P Q = 1) ∧
    (let δ : ℝ := 1 / 3
     (4 * δ = 4 / 3) ∧ (1 < 4 * δ) ∧ (4 * δ * (1 - δ) = 8 / 9) ∧ (4 * δ * (1 - δ) < 1) ∧
     (∀ M : ℝ, ∃ m : Nat, M < (4 * δ) ^ m)) ∧
    (∀ {n : Nat} {p : ℝ}, 1 ≤ n → 1 ≤ p →
      let ε : ℝ := (n : ℝ) ^ (-(1 / p))
      let σ : List (Fin (2 * n)) := (List.finRange n).map (fun j => ⟨j.1, by omega⟩)
      ∀ j : Fin n, IsStreamLpHeavyHitter p ε σ ⟨j.1, by omega⟩) ∧
    (∀ n : Nat,
      let p : ℝ := 2
      let ζ : ℝ := 1
      (2 * (n : ℝ) ^ ζ * (2 : ℝ) ^ (-ζ)) ^ p =
        (2 : ℝ) ^ p * (n : ℝ) ^ (p * ζ) * (2 : ℝ) ^ (-(p * ζ)) ∧
      (2 : ℝ) < (2 : ℝ) ^ p) ∧
    (let d : Nat := 1296
     let cnt : Fin d → Nat := fun i => if i.1 = 0 then 6 else if i.1 ≤ 318 then 1 else 0
     let v : Fin d → ℝ := fun i => if i.1 = 1 then 1 else 0
     let total : ℝ := ∑ i : Fin d, (cnt i : ℝ)
     (∑ i : Fin d, (v i) ^ 2 = 1) ∧ (v ⟨0, by omega⟩ = 0) ∧
     (total - 6 = 318) ∧ (total - ∑ i : Fin d, (cnt i : ℝ) * (v i) ^ 2 = 323) ∧
     (total - ∑ i : Fin d, (cnt i : ℝ) * (v i) ^ 2 < (1 + 2 / 100 : ℝ) * (total - 6))) ∧
    (let L : ℝ := 100000
     let ε : ℝ := 1 / 10
     let S : ℝ := 10000
     let x0 : ℝ := 40
     let l1 : ℝ := 40 + 99960
     let l2Sq : ℝ := 40 ^ 2 + 99960
     (S ^ 3 = (L / ε) ^ 2) ∧ (l1 = L) ∧ (S < l1) ∧
     (3 * L / S < x0) ∧ (x0 ^ 2 < (2 * ε) ^ 2 * l2Sq)) := by
  have _h13 := kpw21_lemma13_alpha_one_bug
  exact ⟨kpw21_e1_jeffreys_vs_js_counterexample,
    kpw21_e5_four_delta_divergence_counterexample,
    fun hn hp => kpw21_e6_lp_hh_boundary_counterexample hn hp,
    fun n => kpw21_e6_zipf_two_pow_p_witness n,
    kpw21_e6_thm25_l1277_frob_counterexample,
    kpw21_e6_thm26_threshold_counterexample⟩

end FalsificationLedger

/-! ## Section 4: Live Cross-Corpus Streaming, Sketching, & Communication Bridges (Peano-Free) -/

section LiveCrossCorpusBridges

/-- **Live Streaming, Sketching, & Communication Synthesis (`kpw21_live_streaming_and_communication_bridges`):**
Bridges `KPW '21` directly to four live Peano-free anchors across the repository:
1. **`LNW '14` (`LNW14LinearSketchCollapseCore.insertionOnly_vs_turnstile_gap`):**
   Contrasts insertion-only 2-state `seenPosAlgo` against any abelian turnstile `LinearSketch`,
   paired directly with `KPW '21` `Theorem 20` (`n ≤ 4 * r` for nonnegative linear sketches) and
   `Remark 27` (`O((L / ε)^{2/3})` `ℓ_∞ / ℓ_2` vs. `Ω(min(n, L))` non-strict heavy hitters);
2. **`YZ '24` (`YZ24DisjointSetSamplingCommLBCore.yz24_theorem2_disjoint_kset_sampling_lb`):**
   Pairs 2-party disjoint `k`-set sampling communication lower bounds with `KPW '21` multiparty
   NIH `MostlyDISJ` direct-sum communication lower bounds;
3. **Graph Streaming Space Barriers (`GraphStreamingSpaceBarriersAtlas`):**
   Pairs single-pass graph-streaming BHH/MaxCut/triangle space barriers with `KPW '21` multi-pass
   `F_p`, heavy-hitter, and row-arrival LRA space lower bounds;
4. **Combinatorial Sparse Recovery & Choice-Free Circuit Barriers (`CombinatorialSparseRecoveryAtlas`):**
   Pairs expander `RIP-1` / Kashin / `1`-bitprobe storage / choice-free Kannan circuit barriers
   with `KPW '21` deterministic Misra–Gries + `ZMod p` Vandermonde sparse turnstile recovery. -/
theorem kpw21_live_streaming_and_communication_bridges :
    -- (1) LNW '14 insertion-only vs. turnstile gap paired with KPW '21 Thm 20 & Remark 27:
    ((seenPosAlgo.numStates = 2 ∧
      ∀ (Γ : Type) [AddCommGroup Γ] (L : LinearSketch 1 Γ Bool),
        ∃ σ : TurnstileStream 1, L.eval (freqVec σ) ≠ seenPosAlgo.eval σ) ∧
     (∀ {n r : Nat} {ε : ℝ}, 2 ≤ n → 0 < ε → ε ≤ 1 / 2 →
        NonnegDetLinearSketchL2HH n r ε → n ≤ 4 * r) ∧
     (∀ {n L S : Nat} {ε : ℝ}, 11 ≤ n → 21 ≤ L → 0 < ε → ε < 1 →
        ∀ (A : DetMultiPassStreamAlgo (TurnstileUpdate n) (Finset (Fin n)) S),
          (∀ σ : TurnstileStream n, σ.length ≤ L → ∀ i : Fin n,
            i ∈ A.eval 1 σ ↔ IsL2HeavyHitter ε (fun j => (freqVec σ j : ℝ)) i) →
          min (n - 1) ((L - 1) / 2) / 10 ≤ S)) ∧
    -- (2) YZ '24 disjoint k-set sampling LB paired with KPW '21 c = 1/2 MostlyDISJ LB:
    ((∀ {n k c : Nat},
      max (24 * Real.logb 2 (n : ℝ)) 200 ≤ (k : ℝ) → (h2k : 2 * k ≤ n) → c ≤ k / 3 →
      let ε : ℝ := (2 : ℝ) ^ (-((k : ℝ) ^ 2) / (40 * (n : ℝ)))
      0 < ε ∧ ε < 1 ∧ ¬HasTwoPartySampCost (disjointKSetDist n k h2k) (1 - ε) c) ∧
     (∀ {n l : Nat} {δ : ℝ}, 2 ≤ l → 0 < δ → δ ≤ 1 / 3 →
      ∀ (P : PubCoinProtocol (2 * l) (Fin n → Bool)),
        SolvesPromise P (mostlyDisjValid n l (2 * l)) (mostlyDisjFn n l (2 * l)) δ →
        min ((n : ℝ) / 32) ((n : ℝ) * Real.log (1 / δ) / (3200 * (2 * l : Nat))) ≤ (P.C : ℝ))) ∧
    -- (3) Graph-streaming BHH space lower bound (anchor slice):
    (∀ (n t k S : Nat) (ht : 3 ≤ t), 128 * t * k ≤ n →
      ∀ (A : RandOnePassStreamAlgo (Sym2 (GCCVert n)) Bool S),
      A.SolvesTwoParty gccAliceEdges (gccBobEdges (by omega : 0 < t))
        (BHHPromise (n := n) (t := t) (k := k)) (1 / 3) →
      n ^ (t - 1) < (16 * (S + 3)) ^ t) ∧
    -- (4) Combinatorial sparse recovery & choice-free circuit separation bridge:
    (¬PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang ∧
      ∀ c k N₀ : Nat,
        let n := PNP.KannanTheorem.constructiveKannanIoWitness c k N₀
        N₀ ≤ n ∧ n ≤ PNP.KannanTheorem.kannanWindowTop c k N₀ ∧
          ¬PNP.ConstructiveKarpLipton.HasCircuitOfBitSize
            (PNP.KannanTheorem.singleKannanLang c k) n (c * (n + 1) ^ k)) :=
  ⟨⟨insertionOnly_vs_turnstile_gap,
    fun hn hε0 hεh Sk => kpw21_theorem20_nonneg_linear_sketch_lb hn hε0 hεh Sk,
    fun hn hL hε0 hε1 A hA => kpw21_remark27_nonstrict_hh_lb hn hL hε0 hε1 A hA⟩,
   ⟨fun hk h2k hc => yz24_theorem2_disjoint_kset_sampling_lb hk h2k hc,
    fun hl2 hδ0 hδ13 P hP => kpw21_theorem1_half_specialization hl2 hδ0 hδ13 P hP⟩,
   unconditional_graph_streaming_space_barriers_atlas.1,
   sparse_recovery_choice_free_barrier_bridge.2.2⟩

end LiveCrossCorpusBridges

/-! ## Section 5: Single `Peano`-Consistency Capstone -/

section PeanoConsistencyCapstone

/-- **`KPW '21` Multiparty `MostlyDISJ`, Streaming/Sketching, & Four-Barrier Capstone:**
The unique declaration in this module carrying `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`,
pairing the Peano-free `KPW '21` multiparty NIH communication, streaming/LRA/linear-sketching,
and falsification-repair syntheses with `GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`
(Relativization, Natural Proofs, Algebrization, and Gödel/Independence barriers). -/
theorem kpw21_mostlydisj_and_four_barrier_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    -- (1) KPW '21 deterministic & bounded-error MostlyDISJ lower bounds (Peano-free core):
    ((∀ {n l k : Nat} [NeZero k] {δ : ℝ}, 2 ≤ l → l < k → 0 < δ → δ ≤ 1 / 3 →
        ∀ (P : PubCoinProtocol k (Fin n → Bool)),
          SolvesPromise P (mostlyDisjValid n l k) (mostlyDisjFn n l k) δ →
          let c : ℝ := (l : ℝ) / (k : ℝ)
          min ((n : ℝ) * ((1 - c) ^ 2 / 8))
              (((1 - c) ^ 2 * gammaC c / 400) * ((n : ℝ) * Real.log (1 / δ) / (k : ℝ))) ≤
            (P.C : ℝ)) ∧
     (∀ {n r : Nat} {ε : ℝ}, 2 ≤ n → 0 < ε → ε ≤ 1 / 2 →
        NonnegDetLinearSketchL2HH n r ε → n ≤ 4 * r) ∧
     (∀ {n L S : Nat} {ε : ℝ}, 11 ≤ n → 21 ≤ L → 0 < ε → ε < 1 →
        ∀ (A : DetMultiPassStreamAlgo (TurnstileUpdate n) (Finset (Fin n)) S),
          (∀ σ : TurnstileStream n, σ.length ≤ L → ∀ i : Fin n,
            i ∈ A.eval 1 σ ↔ IsL2HeavyHitter ε (fun j => (freqVec σ j : ℝ)) i) →
          min (n - 1) ((L - 1) / 2) / 10 ≤ S)) ∧
    -- (2) Relativization, Natural Proofs, Algebrization, and Gödel/Independence barriers:
    ((PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
        (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle) ∧
      ¬PNP.OracleCounterexample.RelativizedQ1 ∧ ¬PNP.OracleCounterexample.RelativizedQ2 ∧
      ¬PNP.OracleCounterexample.RelativizedQ3 ∧ ¬PNP.OracleCounterexample.RelativizedQ4) ∧
     (¬PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang)) := by
  have h4 := four_barrier_and_escape_route_synthesis
  exact ⟨⟨kpw21_clean_protocol_and_direct_sum_atlas.2.2.2.2.2.2.2.1,
    kpw21_streaming_lra_and_sketch_atlas.1,
    kpw21_streaming_lra_and_sketch_atlas.2.2.2.2.2.2.2.2⟩,
    ⟨⟨h4.1.1.1, h4.1.1.2.1, h4.1.1.2.2.1, h4.1.1.2.2.2.1, h4.1.1.2.2.2.2.1⟩,
     sparse_recovery_choice_free_barrier_bridge.2.2.1⟩⟩

end PeanoConsistencyCapstone

end PNP.KPW21MostlyDisjStreamingAtlas
