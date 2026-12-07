/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.CoveringKnapsackCoverInequalitiesCore
import PNP.LandlordVariableSizeCachingCore
import PNP.RandomizedGeneralizedCachingAndHardnessTheorem
import PNP.GrigorievKnapsackSoSLowerBound
import PNP.AlgebrizationBarrier
import PNP.NaturalProofsBarrier
import PNP.PichVTC0AndVNC1Unprovability
import PNP.GrandBarrierSynthesis

/-!
# Generalized Caching, Covering Knapsack-Cover Inequalities, & Complexity Barrier Synthesis Atlas

This zero-direct-Mathlib capstone module synthesizes the three generalized-caching and covering
Knapsack-Cover core libraries (`CoveringKnapsackCoverInequalitiesCore`,
`LandlordVariableSizeCachingCore`, and `RandomizedGeneralizedCachingAndHardnessTheorem`) with the
repository's live Grigoriev–Laurent Knapsack `SoS` degree lower/upper bounds and complexity-theoretic
barrier libraries:

1. **Covering `KC` Inequalities & Grigoriev–Laurent Knapsack `SoS` Degree Duality (`Section 1`):**
   - Synthesizes `Carnes–Shmoys '15` covering `KC` inequalities (`∑_{j ∉ A} min(s_j, D(A)) x_j ≥ D(A)`),
     the certified `91/1` unbounded naive-LP integrality-gap witness (`OPT = 91`, naive LP `= 1`,
     closed to `91` by a single `KC` cut), the primal-dual `2`-approximation (`≤ 2 * KC-LP`,
     `≤ 2 * OPT`), and asymptotic `2 - 2 / n → 2` tightness.
   - Contrasts covering `KC` polyhedral strength against
     `PNP.GrigorievKnapsackSoSLowerBound.grigoriev_knapsack_half_linear_sos_degree_lb` (`Ω(n)`
     `SoS` refutation degree lower bound for half-integer knapsack `∑ x_i = ⌊n / 2⌋ + 1 / 2`) and
     `knapsack_sos_degree_upper_bound` (`2 * min (k + 1) (n - k) + 2`).
2. **Deterministic Variable-Size Caching (`Young '02` `Landlord` & `Irani '02` Size Classes,
   `Section 2`):**
   - Packages `Young '02` integer-size `k / (k - h + 1)` competitiveness (`s_p ∈ ℤ_{≥ 1}`,
     `1 ≤ h ≤ k`, exact `k`-competitiveness at `k = h`), the explicit non-integer potential failure
     counterexample (`k = h = 4`, `LL = {3, 1 / 5}`, `s_q = 1 ⇒ ΔΦ_ℤ / Δ = +12 / 5 > 0`), the
     separate arbitrary positive real-size `k / (k - h)` (`0 ≤ h < k`) theorem, and the matching
     `k / (k - h + 1)` deterministic online lower bound.
   - Packages `Irani '02` consecutive-ones total unimodularity, exact `[0, 1]` TU box-LP rounding,
     and the offline `4 * (Nat.log2 M + 1)` approximation against the multi-time covering `KC`-LP
     (Fault, Bit, and general weighted caching).
3. **Randomized Generalized Caching (`BBN '12` → `ACER '19`) & Fault-Model Strong `NP`-Hardness
   (`CWMX '12`, `Section 3`):**
   - Synthesizes `BBN '12` online fractional `6 ln(k + 1)` `KC` primal-dual competitiveness,
     uniform-size exact dependent rounding, and `O(log² k)` randomized generalized caching.
   - Synthesizes `ACER '19` geometric-series dyadic rounding slack (`∑_{i=0}^m 2^{i+1} < 2 ε k`),
     large-page cardinality bound (`< 1 / ε`), deterministic product-cache feasibility, optimal
     `O(log k)` randomized generalized caching, and the matching `H_k ≥ ln(k + 1)` lower bound.
   - Synthesizes `CWMX '12` `4 < 5` tie-free Belady `MIN` failure witness on sizes `(1, 2, 2)`,
     capacity `3`, sequence `[0, 1, 2, 1, 0]` and the polynomial-value `3-SAT → UFP-Unit →
     Fault-Model Variable-Size Caching` strong `NP`-hardness reduction (`IsStronglyNPHard`).
4. **Peano-Free Unconditional Core & Four-Declaration Complexity Barrier Fence (`Section 4`):**
   - Bundles Sections 1–3 with all four live Peano-free barrier declarations:
     `PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis`,
     `PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier`,
     `PNP.PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_circuitLB_of_tc0_refutation_resistant`,
     and `PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast`, plus
     Peano-free `PNP.GrandBarrierSynthesis` constructive separations.
5. **Single Optional `Peano`-Consistency Grand Capstone (`Section 5`):**
   - Strictly isolates `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` to a single
     optional capstone (`generalized_caching_and_knapsack_cover_grand_atlas`) uniting Section 4
     with `PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis` and
     `PNP.AlgebrizationBarrier.three_barriers_with_nonextensional_counterexample`.

## Verified Literature (`6` Crossref DOIs, `0` Preprints)

- Tim Carnes and David B. Shmoys (2015), *Primal-Dual Schema for Capacitated Covering Problems*,
  *Mathematical Programming* 153(2):289–308, `doi:10.1007/s10107-014-0803-z`.
- Neal E. Young (2002), *On-Line File Caching*, *Algorithmica* 33(3):371–383,
  `doi:10.1007/s00453-001-0124-5`.
- Sandy Irani (2002), *Page Replacement with Multi-Size Pages and Applications to Web Caching*,
  *Algorithmica* 33(3):384–409, `doi:10.1007/s00453-001-0125-4`.
- Nikhil Bansal, Niv Buchbinder, and Joseph (Seffi) Naor (2012), *Randomized Competitive
  Algorithms for Generalized Caching*, *SIAM J. Comput.* 41(2):391–413,
  `doi:10.1137/090779000`.
- Anna Adamaszek, Artur Czumaj, Matthias Englert, and Harald Räcke (2019), *An `O(log k)`-Competitive
  Algorithm for Generalized Caching*, *ACM Trans. Algorithms* 15(1):Article 6,
  `doi:10.1145/3280826`.
- Marek Chrobak, Gerhard J. Woeginger, Kazuhisa Makino, and Haifeng Xu (2012), *Caching Is
  Hard—Even in the Fault Model*, *Algorithmica* 63(4):781–794,
  `doi:10.1007/s00453-011-9502-9`.

## External Lean 4 Prior-Art Attribution & Barrier Honesty

- Strictly credits and deducts:
  * Unweighted paging and Belady's algorithm in `cslib-community/cslib-frontier` and
    `facebookresearch/atlas-lean`.
  * Uniform-size weighted paging (Bansal–Buchbinder–Naor, *J. ACM*, 2012,
    `doi:10.1145/2339123.2339126`).
  * 0–1 *packing* knapsack cover facets in `https://github.com/google-deepmind/formal-papers`
    (commit `91adefe6461210c45db016e24d90cbff62062886`: `KnapsackCover/Basic.lean`,
    `KnapsackCover/BalasZemel.lean`, `KnapsackCover/SequenceIndependent.lean`).
- **Barrier Honesty:** Covering `KC`-LP primal-dual approximations, Grigoriev `SoS` degree lower
  bounds, online caching competitive ratios, and Fault-Model variable-size caching strong
  `NP`-hardness reductions do not establish unconditional `P ≠ NP` or non-uniform `P/poly` circuit
  lower bounds.
-/

set_option autoImplicit false

namespace PNP.GeneralizedCachingAndKnapsackCoverAtlas

open scoped BigOperators
open PNP.CoveringKnapsackCoverInequalitiesCore
open PNP.LandlordVariableSizeCachingCore
open PNP.RandomizedGeneralizedCachingAndHardnessTheorem
open PNP.GrigorievKnapsackSoSLowerBound
open PNP.KnapsackSymmetricPseudoExpCore
open PNP.GJ78StrongNP

/-! ## Section 1: Covering `KC` Inequalities & Grigoriev–Laurent Knapsack `SoS` Degree Bridge -/

/-- **Bridge 1 (`bridge_covering_kc_and_grigoriev_knapsack_sos`):**
Unites `Carnes–Shmoys '15` covering `KC` polyhedral inequalities (`91/1` naive-LP gap closure,
primal-dual `2`-approximation vs. `KC`-LP and `OPT`, and `2 - 2 / n` tightness) with the
repository's live Grigoriev–Laurent linear `Ω(n)` Knapsack `SoS` degree lower bound and matching
`2 * min (k + 1) (n - k) + 2` upper bound. -/
theorem bridge_covering_kc_and_grigoriev_knapsack_sos :
    -- (1) Certified `91/1` naive-LP integrality-gap witness & exact `KC`-LP closure to `91`:
    ((∀ S : Finset (Fin 2), IsIntegralCover gap91Inst S → 91 ≤ coverCost gap91Inst S) ∧
     coverCost gap91Inst {1} / lpObj gap91Inst (gapNaivePoint 91) = 91 ∧
     (∀ x : Fin 2 → ℝ, IsKCLPFeas gap91Inst x → 1 ≤ x 1 ∧ 91 ≤ lpObj gap91Inst x)) ∧
    -- (2) `Carnes–Shmoys '15` primal-dual `2`-approximation vs. `KC`-LP & integral `OPT`:
    (∀ {n : ℕ} (inst : MinKnapsackInst n), IsIntegralCover inst Finset.univ →
      ∃ S : Finset (Fin n), IsIntegralCover inst S ∧
        (∀ x : Fin n → ℝ, IsKCLPFeas inst x → coverCost inst S ≤ 2 * lpObj inst x) ∧
        (∀ S_opt : Finset (Fin n), IsIntegralCover inst S_opt →
          coverCost inst S ≤ 2 * coverCost inst S_opt)) ∧
    -- (3) Asymptotic factor-`2` tightness (`2 * (n - 1) / n → 2`):
    (∀ (n : ℕ) (hn : 2 ≤ n),
      (∀ S : Finset (Fin n), IsIntegralCover (tightKCInst n hn) S →
        (2 : ℝ) ≤ coverCost (tightKCInst n hn) S) ∧
      IsKCLPFeas (tightKCInst n hn) (fun _ => 1 / ((n : ℝ) - 1)) ∧
      (2 : ℝ) / lpObj (tightKCInst n hn) (fun _ => 1 / ((n : ℝ) - 1)) =
        2 * ((n : ℝ) - 1) / (n : ℝ)) ∧
    -- (4) Live `Grigoriev '01` / `Laurent '03` sharp linear `Ω(n)` Knapsack `SoS` LB & UB:
    ((∀ {n : Nat}, 1 ≤ n →
        ∀ π : KnapsackSoSRefutation n (knapsackHalfInt (n / 2)), n ≤ π.degree) ∧
     (∀ {n k : Nat}, k < n →
        ∃ π : KnapsackSoSRefutation n (knapsackHalfInt k),
          π.degree ≤ 2 * min (k + 1) (n - k) + 2)) :=
  ⟨⟨naiveLP_gap_91_witness.1,
    naiveLP_gap_91_witness.2.2.1.2.2,
    naiveLP_gap_91_witness.2.2.2⟩,
   by intro n inst hfeas
      obtain ⟨S, hS, hlp⟩ := carnesShmoys_two_approx_vs_kcLP inst hfeas
      exact ⟨S, hS, hlp, fun S_opt hopt => by
        rw [← lpObj_indicatorVec inst S_opt]
        exact hlp (indicatorVec S_opt) (kcInequality_valid_for_integral_cover inst S_opt hopt)⟩,
   fun n hn =>
     let h := kcLP_integrality_gap_approaches_two n hn
     ⟨h.1, h.2.1.1, by rw [h.2.1.2]; exact h.2.2⟩,
   ⟨fun hn => (grigoriev_knapsack_half_linear_sos_degree_lb hn).1,
    fun hk => knapsack_sos_degree_upper_bound hk⟩⟩

/-! ## Section 2: `Young '02` `Landlord` Integrality Sharpness & `Irani '02` Size-Class Bridge -/

/-- **Bridge 2 (`bridge_young02_landlord_and_irani02_size_classes`):**
Unites `Young '02` `Landlord` integer-size `k / (k - h + 1)` competitiveness (`s_p ∈ ℤ_{≥ 1}`),
the mandatory non-integer potential failure witness (`ΔΦ_ℤ / Δ = +12 / 5 > 0` at `k = h = 4`,
`LL = {3, 1 / 5}`, `s_q = 1`), the separate real-size `k / (k - h)` (`0 ≤ h < k`) theorem, the
matching `k / (k - h + 1)` deterministic lower bound, and `Irani '02` consecutive-ones TU rounding
+ offline `4 * (Nat.log2 M + 1)` `KC`-LP approximation. -/
theorem bridge_young02_landlord_and_irani02_size_classes :
    -- (1) `Young '02` integer-size `k / (k - h + 1)` & exact `k`-competitiveness at `k = h`:
    (∀ {P : Type} [DecidableEq P] (spec : IntPageSpec P) {k h : ℤ},
      1 ≤ h → h ≤ k →
      ∀ {s₂ : JointCacheState P} {tLL tOPT : ℝ},
        JointTrace spec.toPageSpec (k : ℝ) (h : ℝ) (JointCacheState.empty P) s₂ tLL tOPT →
        tLL ≤ ((k : ℝ) / ((k - h + 1 : ℤ) : ℝ)) * tOPT ∧
        (k = h → tLL ≤ (k : ℝ) * tOPT)) ∧
    -- (2) Non-integer potential failure witness (`ΔΦ_ℤ / Δ = +12 / 5 > 0` at `k = h = 4`):
    ((cacheSize nonIntCounterexSpec ({0, 1} : Finset (Fin 3)) = 16 / 5 ∧
      cacheSize nonIntCounterexSpec ({0, 2} : Finset (Fin 3)) = 4 ∧
      (4 : ℝ) < cacheSize nonIntCounterexSpec ({0, 1} : Finset (Fin 3)) +
        nonIntCounterexSpec.size 2) ∧
     (∀ (cr : Fin 3 → ℝ), (∀ p ∉ ({0, 1} : Finset (Fin 3)), cr p = 0) →
       ∀ (Δ : ℝ), 0 < Δ →
         (landlordPotential nonIntCounterexSpec
             (((4 - 1 : ℤ) : ℝ) / ((4 - 4 + 1 : ℤ) : ℝ))
             ((4 : ℝ) / ((4 - 4 + 1 : ℤ) : ℝ))
             ⟨{0, 1}, {0, 2}, creditDecFn nonIntCounterexSpec {0, 1} cr Δ⟩ -
           landlordPotential nonIntCounterexSpec
             (((4 - 1 : ℤ) : ℝ) / ((4 - 4 + 1 : ℤ) : ℝ))
             ((4 : ℝ) / ((4 - 4 + 1 : ℤ) : ℝ))
             ⟨{0, 1}, {0, 2}, cr⟩) / Δ = 12 / 5)) ∧
    -- (3) `Young '02` arbitrary positive real page sizes `k / (k - h)` (`0 ≤ h < k`):
    (∀ {P : Type} [DecidableEq P] (spec : PageSpec P) {k h : ℝ},
      0 ≤ h → h < k →
      ∀ {s₁ s₂ : JointCacheState P} {tLL tOPT : ℝ},
        s₁.Valid spec k h → JointTrace spec k h s₁ s₂ tLL tOPT →
        tLL ≤ (k / (k - h)) * tOPT + landlordPotentialReal spec k h s₁) ∧
    -- (4) Matching deterministic online lower bound `k / (k - h + 1)`:
    (∀ {k h : ℕ}, 1 ≤ h → h ≤ k → ∀ (alg : DetUnitPagingAlg k) (L : ℕ),
      let p0 : Fin (k + 1) := ⟨0, Nat.succ_pos k⟩
      let S0 := alg.step ∅ p0
      let σ := cruelSeq alg L S0
      detAlgFaults alg S0 σ = L ∧
      ∃ (O0 : Finset (Fin (k + 1))) (f : ℕ),
        O0.card = h ∧ p0 ∈ O0 ∧ validOfflineRun h O0 σ f ∧
        ((k : ℝ) / ((k - h + 1 : ℕ) : ℝ)) * (f : ℝ) ≤ (L : ℝ)) ∧
    -- (5) `Irani '02` consecutive-ones TU & offline `4 * (Nat.log2 M + 1)` `KC`-LP rounding:
    ((∀ {T m : ℕ} {A : Matrix (Fin T) (Fin m) ℤ},
        HasConsecutiveOnesCols A → A.IsTotallyUnimodular) ∧
     (∀ {T m M : ℕ} (inst : IntervalCoverInst T m),
        (∀ j : Fin m, (1 : ℝ) ≤ inst.size j ∧ inst.size j ≤ (M : ℝ)) →
        ∀ (x : Fin m → ℝ), IsIntervalKCLPFeas inst x →
        ∃ E : Finset (Fin m), IsIntervalCover inst E ∧
          ∑ j ∈ E, inst.cost j ≤
            4 * ((Nat.log2 M + 1 : ℕ) : ℝ) * ∑ j : Fin m, inst.cost j * x j)) :=
  ⟨by intro P _ spec k h hh1 hhk s₂ tLL tOPT htr
      exact young02_landlord_int_empty_and_equal_cap spec hh1 hhk htr,
   ⟨⟨young02_noninteger_potential_counterexample.1.1,
     young02_noninteger_potential_counterexample.2.1.1,
     young02_noninteger_potential_counterexample.2.2.1.2.2⟩,
    fun cr hcr Δ hΔ => (young02_noninteger_potential_counterexample.2.2.2 cr hcr Δ hΔ).1⟩,
   by intro P _ spec k h hh0 hhk s₁ s₂ tLL tOPT hv htr
      exact (young02_landlord_real_competitive spec hh0 hhk hv htr).2,
   fun hh1 hhk alg L =>
     let h := deterministic_caching_competitive_lb hh1 hhk alg L
     ⟨h.1, let ⟨O0, f, h1, h2, h3, _, h5⟩ := h.2; ⟨O0, f, h1, h2, h3, h5⟩⟩,
   ⟨fun hA => consecutiveOnes_isTotallyUnimodular hA,
    fun inst hsize x hx => irani02_offline_log_approx inst hsize x hx⟩⟩

/-! ## Section 3: `BBN '12`, `ACER '19`, & `CWMX '12` Randomized / Strong `NP`-Hardness Bridge -/

/-- **Bridge 3 (`bridge_bbn12_acer19_and_cwmx12_hardness`):**
Unites `BBN '12` (`6 ln(k + 1)` online fractional `KC` primal-dual & `O(log² k)` randomized),
`ACER '19` (`< 2 ε k` dyadic slack, `< 1 / ε` large-page bound, optimal `O(log k)` randomized, &
matching `H_k ≥ ln(k + 1)` lower bound), and `CWMX '12` (`4 < 5` Belady `MIN` witness &
`3-SAT → UFP-Unit → Fault-Model Variable-Size Caching` strong `NP`-hardness). -/
theorem bridge_bbn12_acer19_and_cwmx12_hardness :
    -- (1) `BBN '12` `6 ln(k + 1)` online fractional `KC` & `O(log² k)` randomized composition:
    (∀ {T m M : ℕ} (inst : IntervalCoverInst T m),
      (∀ j, 0 < inst.cost j) → ∀ {k C_r : ℝ}, 1 ≤ k → 0 ≤ C_r →
      ∀ {st : BBNFracState T m}, BBNExpTrace inst k (BBNFracState.zero T m) st →
      ∀ (expectedCost : ℝ),
        expectedCost ≤
          C_r * ((Nat.log2 M + 1 : ℕ) : ℝ) * ∑ j : Fin m, inst.cost j * min 1 (2 * st.x j) →
      ∀ (xStar : Fin m → ℝ), IsIntervalKCLPFeas inst xStar →
        expectedCost ≤
          6 * C_r * ((Nat.log2 M + 1 : ℕ) : ℝ) * Real.log (k + 1) *
            ∑ j : Fin m, inst.cost j * xStar j) ∧
    -- (2) `ACER '19` `< 2 ε k` dyadic slack, optimal `O(log k)` randomized, & `H_k ≥ ln(k + 1)` LB:
    ((∀ (m : ℕ) {ε k : ℝ}, (2 : ℝ) ^ (m + 1) ≤ ε * k →
        (∑ i : Fin (m + 1), (2 : ℝ) ^ (i.1 + 1)) < 2 * ε * k) ∧
     (∀ {T m : ℕ} (inst : IntervalCoverInst T m),
        (∀ j, 0 < inst.cost j) → ∀ {k C_acer : ℝ}, 1 ≤ k → 0 ≤ C_acer →
        ∀ {st : BBNFracState T m}, BBNExpTrace inst k (BBNFracState.zero T m) st →
        ∀ (expectedCost : ℝ),
          expectedCost ≤ C_acer * ∑ j : Fin m, inst.cost j * min 1 (2 * st.x j) →
        ∀ (xStar : Fin m → ℝ), IsIntervalKCLPFeas inst xStar →
          expectedCost ≤ 6 * C_acer * Real.log (k + 1) * ∑ j : Fin m, inst.cost j * xStar j) ∧
     (∀ {k : ℕ}, 1 ≤ k → ∀ (E : ℕ → ℝ), E 0 = 0 →
        (∀ r : ℕ, 1 ≤ r → r ≤ k →
          E r = 1 + (1 - (r : ℝ) / (k : ℝ)) * E r + ((r : ℝ) / (k : ℝ)) * E (r - 1)) →
        (1 / (k : ℝ)) * E k = harmonic k ∧ Real.log ((k : ℝ) + 1) ≤ (1 / (k : ℝ)) * E k)) ∧
    -- (3) `CWMX '12` `4 < 5` Belady `MIN` witness & Fault-Model Strong `NP`-Hardness:
    ((FaultServable beladyCounterexInst ∅ beladyCounterexInst.seq 4 ∧
      (∀ f : ℕ, FaultServable beladyCounterexInst ∅ beladyCounterexInst.seq f → 4 ≤ f) ∧
      BeladyMinRun beladyCounterexInst ∅ beladyCounterexInst.seq 5 ∧
      (∀ f : ℕ, BeladyMinRun beladyCounterexInst ∅ beladyCounterexInst.seq f → f = 5)) ∧
     (∀ (φ : Formula3SAT),
        (Satisfiable3SAT φ ↔ FaultCachingYes (reduce3SATToFaultCaching φ)) ∧
        faultCachingProblem.bitLen (reduce3SATToFaultCaching φ) ≤
          (⟨26, 2⟩ : Poly).eval (threeSATProblem.bitLen φ) ∧
        faultCachingProblem.maxVal (reduce3SATToFaultCaching φ) ≤
          (⟨2, 2⟩ : Poly).eval (faultCachingProblem.bitLen (reduce3SATToFaultCaching φ))) ∧
     (∀ {M : CompModel} {pT : Poly},
        M.Computes reduce3SATToFaultCaching (fun φ => pT.eval (threeSATProblem.bitLen φ)) →
        IsStronglyNPHard M threeSATProblem faultCachingProblem)) :=
  ⟨by intro T m M inst hcost k C_r hk hCr st htr expC hround xStar hxStar
      exact bbn12_randomized_O_log_sq_k inst hcost hk hCr htr expC hround xStar hxStar,
   ⟨by intro m ε k hmax
       exact (acer19_geometric_series_rounding_slack m hmax).2,
    by intro T m inst hcost k C_acer hk hC st htr expC hround xStar hxStar
       exact acer19_optimal_O_log_k_generalized_caching inst hcost hk hC htr expC hround xStar hxStar,
    fun hk E hE0 hrec =>
      let h := randomized_caching_harmonic_lower_bound hk E hE0 hrec
      ⟨h.2.1, h.2.2⟩⟩,
   ⟨⟨cwmx12_belady_min_4_vs_5_witness.1,
     cwmx12_belady_min_4_vs_5_witness.2.1,
     cwmx12_belady_min_4_vs_5_witness.2.2.1,
     cwmx12_belady_min_4_vs_5_witness.2.2.2.1⟩,
    cwmx12_fault_caching_poly_val_reduction,
    fun hComp => cwmx12_fault_caching_isStronglyNPHard hComp⟩⟩

/-! ## Section 4: Peano-Free Unconditional Core & Four-Declaration Barrier Fence -/

section UnconditionalCore

/-- **Peano-Free Unconditional Synthesis (`generalized_caching_and_knapsack_cover_unconditional_core`):**
Unites the entire four-module generalized-caching and covering Knapsack-Cover suite with the
repository's live **Peano-free** complexity-barrier declarations —
`three_barriers_p_vs_np_synthesis`, `razborov_rudich_natural_proofs_barrier`,
`vtc0_cannot_prove_circuitLB_of_tc0_refutation_resistant`,
`v0_vtc0_vnc1_unconditional_witnessing_contrast`, and Peano-free `GrandBarrierSynthesis`
constructive separations — with **ZERO** `FFL.Entailment.Consistent Peano` assumptions. -/
theorem generalized_caching_and_knapsack_cover_unconditional_core :
    -- (1) `Carnes–Shmoys '15` `91/1` witness + `Grigoriev '01` linear `Ω(n)` Knapsack `SoS` LB:
    ((coverCost gap91Inst {1} / lpObj gap91Inst (gapNaivePoint 91) = 91) ∧
     (∀ x : Fin 2 → ℝ, IsKCLPFeas gap91Inst x → 91 ≤ lpObj gap91Inst x) ∧
     (∀ {n : Nat}, 1 ≤ n →
        ∀ π : KnapsackSoSRefutation n (knapsackHalfInt (n / 2)), n ≤ π.degree)) ∧
    -- (2) `Young '02` non-integer `+12/5` failure witness & `Irani '02` consecutive-ones TU:
    ((cacheSize nonIntCounterexSpec ({0, 1} : Finset (Fin 3)) = 16 / 5 ∧
      (∀ (cr : Fin 3 → ℝ), (∀ p ∉ ({0, 1} : Finset (Fin 3)), cr p = 0) →
        ∀ (Δ : ℝ), 0 < Δ →
          (landlordPotential nonIntCounterexSpec
              (((4 - 1 : ℤ) : ℝ) / ((4 - 4 + 1 : ℤ) : ℝ))
              ((4 : ℝ) / ((4 - 4 + 1 : ℤ) : ℝ))
              ⟨{0, 1}, {0, 2}, creditDecFn nonIntCounterexSpec {0, 1} cr Δ⟩ -
            landlordPotential nonIntCounterexSpec
              (((4 - 1 : ℤ) : ℝ) / ((4 - 4 + 1 : ℤ) : ℝ))
              ((4 : ℝ) / ((4 - 4 + 1 : ℤ) : ℝ))
              ⟨{0, 1}, {0, 2}, cr⟩) / Δ = 12 / 5)) ∧
     (∀ {T m : ℕ} {A : Matrix (Fin T) (Fin m) ℤ},
        HasConsecutiveOnesCols A → A.IsTotallyUnimodular)) ∧
    -- (3) `ACER '19` `H_k` LB + `CWMX '12` `4 < 5` Belady witness & Fault-Model Strong `NP`-Hardness:
    ((∀ k : ℕ, Real.log ((k : ℝ) + 1) ≤ harmonic k) ∧
     FaultServable beladyCounterexInst ∅ beladyCounterexInst.seq 4 ∧
     BeladyMinRun beladyCounterexInst ∅ beladyCounterexInst.seq 5 ∧
     (∀ (φ : Formula3SAT),
        Satisfiable3SAT φ ↔ FaultCachingYes (reduce3SATToFaultCaching φ))) ∧
    -- (4) All four live Peano-free complexity-theoretic barrier fences + `GrandBarrierSynthesis`:
    ((∀ L : List Bool → Bool,
        PNP.OracleComplexityClasses.InNPA
          (PNP.AlgebrizationBarrier.algExtOracle PNP.AlgebrizationBarrier.algFixOracle) L →
        PNP.OracleComplexityClasses.InPA
          (PNP.AlgebrizationBarrier.algExtOracle PNP.AlgebrizationBarrier.algFixOracle) L) ∧
     (∀ {S invDenom : Nat → Nat} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
        PNP.NaturalProofsBarrier.PRFSecure F invDenom →
        ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
          ¬(PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
            PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
            PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S)) ∧
     (∀ {cVar xVar wVar : Nat}, cVar ≠ xVar → cVar ≠ wVar → xVar ≠ wVar →
        ∀ {nTerm sTerm : PNP.ParisWilkieAC0FregeIndependence.NumTerm},
          nTerm.hasStrVar cVar = false → sTerm.hasStrVar cVar = false →
          nTerm.hasStrVar xVar = false → sTerm.hasStrVar xVar = false →
          nTerm.hasStrVar wVar = false → sTerm.hasStrVar wVar = false →
        ∀ (f : PNP.ParisWilkieAC0FregeIndependence.Word → Bool)
          (fBit : PNP.ParisWilkieAC0FregeIndependence.SigmaB0Form),
          fBit.hasStrVar cVar = false → fBit.hasStrVar wVar = false →
        ∀ (ρ : Nat → Nat → Nat) (s : Nat → Nat),
          (∃ e0 : Nat, ∀ n, (∀ v, ρ n v ≤ (n + 2) ^ e0) ∧ s n ≤ (n + 2) ^ e0) →
          (∀ n, nTerm.eval (ρ n) (fun _ => []) = n) →
          (∀ n, sTerm.eval (ρ n) (fun _ => []) = s n) →
          (∀ n, 1 ≤ s n) →
          (∀ n (x : PNP.ParisWilkieAC0FregeIndependence.Word),
            PNP.ParisWilkieAC0FregeIndependence.satSigmaB0 (ρ n)
              (PNP.ParisWilkieAC0FregeIndependence.updateEnv (fun _ => []) xVar x) fBit = f x) →
          PNP.PichVTC0AndVNC1Unprovability.TC0RefutationResistant f s →
          IsEmpty (PNP.VTC0AndVNC1KPTWitnessing.SecondOrderKPTProof .vtc0
            [(cVar, PNP.SecondOrderBoundedArith.circuitEncLenTerm nTerm sTerm)]
            [PNP.SecondOrderBoundedArith.circuitWellFormedForm cVar nTerm sTerm
              (max (max nTerm.maxVar sTerm.maxVar) fBit.maxVar + 1)]
            [PNP.VTC0AndVNC1KPTWitnessing.circuitLBBodyS2 cVar xVar wVar nTerm sTerm fBit])) ∧
     (Nonempty (PNP.SecondOrderBoundedArith.VTC0Proof [] []
        [.bExStr 1 (.len 0) PNP.ParisWilkieAC0FregeIndependence.isParityPrefixForm]) ∧
      IsEmpty (PNP.SecondOrderBoundedArith.V0CalcProof [] []
        [.bExStr 1 (.len 0) PNP.ParisWilkieAC0FregeIndependence.isParityPrefixForm])) ∧
     (¬PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang ∧
      ((¬PNP.SATCertificate.InP PNP.SATCertificate.satWord) ↔
        (¬PNP.SATCertificate.satExists.Evalb (M := Nat) ![])))) :=
  ⟨⟨bridge_covering_kc_and_grigoriev_knapsack_sos.1.2.1,
    fun x hx => (bridge_covering_kc_and_grigoriev_knapsack_sos.1.2.2 x hx).2,
    bridge_covering_kc_and_grigoriev_knapsack_sos.2.2.2.1⟩,
   ⟨⟨bridge_young02_landlord_and_irani02_size_classes.2.1.1.1,
     bridge_young02_landlord_and_irani02_size_classes.2.1.2⟩,
    bridge_young02_landlord_and_irani02_size_classes.2.2.2.2.1⟩,
   ⟨log_succ_le_harmonic,
    bridge_bbn12_acer19_and_cwmx12_hardness.2.2.1.1,
    bridge_bbn12_acer19_and_cwmx12_hardness.2.2.1.2.2.1,
    fun φ => (bridge_bbn12_acer19_and_cwmx12_hardness.2.2.2.1 φ).1⟩,
   ⟨PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis.2.2.2.2.1,
    by intro S invDenom F hsec P
       exact PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier F hsec P,
    by intro cVar xVar wVar hcx hcw hxw nTerm sTerm hcn hcs hxn hxs hwn hws f fBit hfc hfw ρ s
         hP hn hs hsp hf hR
       exact PNP.PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_circuitLB_of_tc0_refutation_resistant
         hcx hcw hxw hcn hcs hxn hxs hwn hws f fBit hfc hfw ρ s hP hn hs hsp hf hR,
    ⟨PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast.1.2.2.2.1,
     PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast.1.2.2.2.2.2⟩,
    ⟨PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free.2.1,
     PNP.GrandBarrierSynthesis.seven_way_not_inP_satWord_equivalence.1⟩⟩⟩

end UnconditionalCore

/-! ## Section 5: Single Optional `Peano`-Consistency Grand Capstone -/

section GrandCapstone

/-- **Optional `Peano`-Consistency Grand Capstone
(`generalized_caching_and_knapsack_cover_grand_atlas`):**
Strictly isolates `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` to this single
optional theorem uniting `generalized_caching_and_knapsack_cover_unconditional_core` with the
consistency-scoped `GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis` and
`AlgebrizationBarrier.three_barriers_with_nonextensional_counterexample` capstones. -/
theorem generalized_caching_and_knapsack_cover_grand_atlas
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    -- (1) `Carnes–Shmoys '15` `91/1` witness, `Young '02` `+12/5` witness, & `CWMX '12` `4 < 5`:
    (coverCost gap91Inst {1} / lpObj gap91Inst (gapNaivePoint 91) = 91 ∧
     cacheSize nonIntCounterexSpec ({0, 1} : Finset (Fin 3)) = 16 / 5 ∧
     FaultServable beladyCounterexInst ∅ beladyCounterexInst.seq 4 ∧
     BeladyMinRun beladyCounterexInst ∅ beladyCounterexInst.seq 5) ∧
    -- (2) `Grigoriev '01` linear `SoS` LB & `CWMX '12` `3-SAT ↔ FaultCachingYes`:
    ((∀ {n : Nat}, 1 ≤ n →
        ∀ π : KnapsackSoSRefutation n (knapsackHalfInt (n / 2)), n ≤ π.degree) ∧
     (∀ (φ : Formula3SAT),
        Satisfiable3SAT φ ↔ FaultCachingYes (reduce3SATToFaultCaching φ))) ∧
    -- (3) Consistency-scoped `GrandBarrierSynthesis` & non-extensional barrier counterexamples:
    (PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
       (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle) ∧
     (FFL.FirstOrder.Arithmetic.Peano ⊬
       PNP.OracleCounterexample.counterexampleWordwiseEqBstar) ∧
     PNP.SATTimeSpaceTradeoff.SATInDTIMESpace PNP.SATTimeSpaceTradeoff.barrierModel 2 0) :=
  ⟨⟨generalized_caching_and_knapsack_cover_unconditional_core.1.1,
    generalized_caching_and_knapsack_cover_unconditional_core.2.1.1.1,
    generalized_caching_and_knapsack_cover_unconditional_core.2.2.1.2.1,
    generalized_caching_and_knapsack_cover_unconditional_core.2.2.1.2.2.1⟩,
   ⟨generalized_caching_and_knapsack_cover_unconditional_core.1.2.2,
    generalized_caching_and_knapsack_cover_unconditional_core.2.2.1.2.2.2⟩,
   ⟨PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis.1.1.1,
    PNP.AlgebrizationBarrier.three_barriers_with_nonextensional_counterexample.2.2.2.1,
    PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis.2.2.1.2.2⟩⟩

end GrandCapstone

end PNP.GeneralizedCachingAndKnapsackCoverAtlas
