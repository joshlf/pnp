/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.PaghRodlerSharpLoadAndStashCore
import PNP.KAryCuckooTwoCoreOrientabilityCore
import PNP.BucketizedCuckooAndF2RetrievalCore
import PNP.LMSS01PeelingDensityEvolutionCore
import PNP.RatelessFountainAndPeelingCodingAtlas
import PNP.Sipser83LinearHashCodingCore
import PNP.BHL95SparseTallyAndCRTHashingCore
import PNP.GZ97ErrorReductionAndUniversalHashCore
import PNP.GM07SuccinctRedundancyLBTheorem
import PNP.AlgebrizationBarrier
import PNP.NaturalProofsBarrier
import PNP.PichVTC0AndVNC1Unprovability
import PNP.GrandBarrierSynthesis

/-!
# Sharp Cuckoo `2`-Core Thresholds, Stash Tails, Bucketization, & `F_2` Static Retrieval Atlas

This zero-direct-Mathlib capstone module synthesizes the three cuckoo hashing, hypergraph `2`-core
peeling, bucketized cuckoo, and `F_2` static retrieval core libraries
(`PaghRodlerSharpLoadAndStashCore`, `KAryCuckooTwoCoreOrientabilityCore`, and
`BucketizedCuckooAndF2RetrievalCore`) with the repository's live sparse-hashing, density-evolution,
succinct-data-structure, and complexity-theoretic barrier libraries:

1. **`Pagh–Rodler '04`, `Devroye–Morin '03`, `KMW '10`, & `cslib-frontier` / `atlas-lean`
   Deduction (`Section 1`):**
   - Explicitly deducts `cslib-frontier` (`CuckooHashing.lean`,
     `WordRAM/CuckooHashing/Analysis.lean#L95-L99`: `m ≥ 32 * max(n_max, 4)`, two-table load
     `α = n / (2m) ≤ 1/64`, zero stash, `k = 2`) and `atlas-lean`
     (`CSLibExt/Algorithms/Lean/DataStructures/CuckooHashing.lean`) inside the subcritical `< 1/2`
     regime (`cslib_frontier_quarter64_deduction_bridge`), leaving `31/64` headroom below the sharp
     Pagh–Rodler phase transition (`1/2`) and placing it inside both `pagh_rodler_subcritical_walk_sum`
     (`≤ 1/31`) and `kmw10_stash_failure_tail` (`s = 0`).
   - Synthesizes the complete sharp `< 1/2` unicyclic phase transition, `KMW '10` `N1`-exact stash
     convention (`Pr[S > s] = O(n^{-(s+1)})` and `Pr[S ≥ s] = O(n^{-s})` for stash capacity
     `s - 1`), the concrete `K_4` witness (`s_min(K_4) = 2`), Borel–Tanner series (`r ∈ {0, 1}`),
     Pitman's labeled-tree count, and supercritical `> 1/2` linear-stash explosion (`Pr[minStash < δ M] ≤ exp(-γ M)`).
2. **`k`-Ary Peeling vs. `2`-Core Orientability & `LMSS '01` / `RatelessFountain` Bridge
   (`Section 2`):**
   - Unites `DGMPR '10`, `FP '12`, `FM '12`, and `Lelarge '12` strict `k`-ary separation between
     decreasing peeling thresholds `c_k^{peel}` (`0.8185 > 0.7723 > 0.7018 > 0.6371`) and increasing
     `2`-core orientability thresholds `c_k^{orient}` (`0.9179 < 0.9768 < 0.9924 < 0.9974`) plus the
     `K_4^{(3)}` `2`-core-stalled orientable witness with `PNP.LMSS01PeelingDensityEvolutionCore`
     (`threshold_gap_irregular_regular36`, `cycle_code_deThreshold`, `heavyTail_deThreshold`) and
     `PNP.RatelessFountainAndPeelingCodingAtlas.rateless_fountain_peeling_unconditional_core`
     (including cubic Gaussian elimination complexity).
3. **`(2, b)` Bucketized Cuckoo, `DP '08` `F_2` Static Retrieval, & Sparse-Hash / Succinct Barriers
   (`Section 3`):**
   - Unites `Dietzfelbinger–Weidling '07` & `FKP '16` `(2, b)` bucketized cuckoo thresholds
     (`0.5 = cBucket 1 < 0.8970 < 0.9592 < 0.9804 < 1`) and `Dietzfelbinger–Pagh '08`
     `(1 + O(e^{-k}))nr`-bit `F_2` static retrieval (`dp08_odd_k_full_rank_tail`,
     `dp08_retrieval_overhead_vs_peeling`, `peel_plus_gaussian_elim_solves`, and `K_4^{(3)}` /
     `dualK4Graph` strict inclusions `Peelable ⊂ FullRowRank2 ⊂ Orientable`) with live sparse-hashing
     and succinct lower-bound libraries: `PNP.Sipser83.sipser83_isolation_gap`,
     `PNP.BHL95.bhl95_crt_prime_isolator`, `PNP.GZ97ErrorReductionAndUniversalHashCore`, and
     `PNP.GM07SuccinctRedundancyLBTheorem`.
4. **Peano-Free Unconditional Core & Four-Declaration Barrier Fence (`Section 4`):**
   - Bundles Sections 1–3 with all four live Peano-free complexity-barrier declarations:
     `PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis`,
     `PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier`,
     `PNP.PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_circuitLB_of_tc0_refutation_resistant`, and
     `PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast`, plus Peano-free
     `PNP.GrandBarrierSynthesis` constructive separations, with **ZERO**
     `FFL.Entailment.Consistent Peano` assumptions.
5. **Single Optional `Peano`-Consistency Grand Capstone (`Section 5`):**
   - Strictly isolates `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` to
     `cuckoo_twocore_and_retrieval_grand_atlas`, uniting the unconditional core with
     `PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`,
     `PNP.AlgebrizationBarrier.three_barriers_with_nonextensional_counterexample`, and
     `PNP.RatelessFountainAndPeelingCodingAtlas.rateless_fountain_and_peeling_grand_capstone`.

## Verified Literature (`10` Crossref DOIs, Peer-Reviewed Publications Only)

- Rasmus Pagh and Flemming Friche Rodler (2004), *Cuckoo hashing*, *Journal of Algorithms*
  51(2):122–144, `doi:10.1016/j.jalgor.2003.12.002`.
- Luc Devroye and Pat Morin (2003), *Cuckoo hashing: Further analysis*, *Information Processing
  Letters* 86(4):215–219, `doi:10.1016/S0020-0190(02)00500-8`.
- Adam Kirsch, Michael Mitzenmacher, and Udi Wieder (2010), *More Robust Hashing: Cuckoo Hashing
  with a Stash*, *SIAM Journal on Computing* 39(4):1543–1561, `doi:10.1137/080728743`.
- Martin Dietzfelbinger and Christoph Weidling (2007), *Balanced allocation and dictionaries with
  tightly packed constant size bins*, *Theoretical Computer Science* 380(1–2):47–68,
  `doi:10.1016/j.tcs.2007.02.054`.
- Martin Dietzfelbinger and Rasmus Pagh (2008), *Succinct Data Structures for Retrieval and
  Approximate Membership (Extended Abstract)*, *ICALP 2008*, `doi:10.1007/978-3-540-70575-8_32`.
- Martin Dietzfelbinger, Andreas Goerdt, Michael Mitzenmacher, Andrea Montanari, Rasmus Pagh,
  and Michael Rink (2010), *Tight Thresholds for Cuckoo Hashing via XORSAT*, *ICALP 2010*,
  `doi:10.1007/978-3-642-14165-2_19`.
- Nikolaos Fountoulakis and Konstantinos Panagiotou (2012), *Sharp load thresholds for cuckoo
  hashing*, *Random Structures & Algorithms* 41(3):306–333, `doi:10.1002/rsa.20426`.
- Alan Frieze and Páll Melsted (2012), *Maximum matchings in random bipartite graphs and the space
  utilization of Cuckoo Hash tables*, *Random Structures & Algorithms* 41(3):334–364,
  `doi:10.1002/rsa.20427`.
- Marc Lelarge (2012), *A New Approach to the Orientation of Random Hypergraphs*, *SODA 2012*,
  `doi:10.1137/1.9781611973099.23`.
- Nikolaos Fountoulakis, Megha Khosla, and Konstantinos Panagiotou (2016), *The
  Multiple-Orientability Thresholds for Random Hypergraphs*, *Combinatorics, Probability and
  Computing* 25(6):870–908, `doi:10.1017/S0963548315000334`.

## Prior-Art Credits & Barrier Honesty

- Strictly credits and deducts existing verified `k = 2`, zero-stash, subcritical cuckoo hashing
  infrastructure in:
  * `https://github.com/cslib-community/cslib-frontier` (commit
    `c61e3ea199cbfc9b9c0d4aaaaabf1f500c510029`): `CuckooHashing.lean` and
    `WordRAM/CuckooHashing/Analysis.lean#L95-L99` (table-size guard `m ≥ 32 * max(n_max, 4)`,
    two-table load `α = n / (2m) ≤ 1/64`, zero stash, `k = 2`).
  * `https://github.com/facebookresearch/atlas-lean` (commit
    `0be3f06b649648a28a6336b08ddb3fc4f9d17dcd`):
    `CSLibExt/Algorithms/Lean/DataStructures/CuckooHashing.lean`.
- **Barrier Honesty:** Sharp cuckoo phase transitions, `KMW '10` stash tails, `k`-ary `2`-core vs.
  orientability separations, `(2, b)` bucketized thresholds, `(1 + O(e^{-k}))nr`-bit `F_2` static
  retrieval, density-evolution thresholds, and sparse hashing (`Sipser '83`, `BHL '95`, `GZ '97`)
  do not establish unconditional `P ≠ NP` or non-uniform `P/poly` circuit lower bounds.
-/

set_option autoImplicit false

namespace PNP.CuckooTwoCoreAndRetrievalAtlas

open scoped BigOperators
open Filter Topology
open PNP.PaghRodlerSharpLoadAndStashCore
open PNP.KAryCuckooTwoCoreOrientabilityCore
open PNP.BucketizedCuckooAndF2RetrievalCore

/-! ## Section 1: `Pagh–Rodler '04`, `DM '03`, `KMW '10`, & `cslib-frontier` / `atlas-lean` Deduction -/

/-- **Prior-Art Deduction Bridge (`cslib_frontier_quarter64_deduction_bridge`):**
Formal deduction linking `cslib-frontier` (`WordRAM/CuckooHashing/Analysis.lean#L95-L99`,
`m ≥ 32 * max(n_max, 4)`, `0` stash, `k = 2`) and `atlas-lean`
(`CSLibExt/Algorithms/Lean/DataStructures/CuckooHashing.lean`) into `PaghRodlerSharpLoadAndStashCore`:
1. The `cslib-frontier` guard forces two-table load `α = n / (2m) ≤ 1/64`, leaving `31/64` subcritical
   headroom below Pagh–Rodler's `1/2` phase transition.
2. In the two-table alternating-walk model (`pagh_rodler_subcritical_walk_sum`), `n / m ≤ 1/32` and
   every geometric walk sum is bounded by `1/31`.
3. In the single-table zero-stash regime (`kmw10_stash_failure_tail` at `c = 1/32`, `s = 0`), stash
   failure probability satisfies `Pr[0 < minStash] ≤ C / (2m)` (contrasted with `k4_minStash_eq_two`
   where `s = 0, 1` fail and `s = 2` succeeds). -/
theorem cslib_frontier_quarter64_deduction_bridge :
    (∀ {n n_max m : ℕ}, n ≤ n_max → 32 * max n_max 4 ≤ m →
      0 < m ∧ n < m ∧ (n : ℝ) / (m : ℝ) ≤ 1 / 32 ∧
      (n : ℝ) / (2 * (m : ℝ)) ≤ 1 / 64 ∧ (1 / 2 : ℝ) - (n : ℝ) / (2 * (m : ℝ)) ≥ 31 / 64 ∧
      (∀ (v : Fin m) (K : ℕ), ∑ L ∈ Finset.range K,
        unifProb (fun h : Fin n → Fin m × Fin m => HasAltWalk h v (L + 1)) ≤ (1 / 31 : ℝ))) ∧
    (∃ C : ℝ, 0 ≤ C ∧ ∀ {n m : ℕ}, 0 < m → 32 * n ≤ m →
      unifProb (fun h : Fin n → Fin (2 * m) × Fin (2 * m) =>
        0 < minStash (toSingleTableCuckoo h)) ≤ C / ((2 * m : ℕ) : ℝ) ^ 1) ∧
    (minStash k4Graph = 2 ∧ HasStashCapacity k4Graph 2 ∧ ¬ HasStashCapacity k4Graph 1) := by
  refine ⟨fun {n n_max m} hnn hm => ?_, ?_,
    ⟨k4_minStash_eq_two.2.2, k4_minStash_eq_two.1, k4_minStash_eq_two.2.1⟩⟩
  · have hm_pos : 0 < m := by omega
    have h32n : 32 * n ≤ m := by omega
    have hnm : n < m := by omega
    have hmR : (0 : ℝ) < m := by exact_mod_cast hm_pos
    have h32R : 32 * (n : ℝ) ≤ (m : ℝ) := by exact_mod_cast h32n
    have hnm_le : (n : ℝ) / (m : ℝ) ≤ 1 / 32 := by rw [div_le_iff₀ hmR]; linarith
    have hα_le : (n : ℝ) / (2 * (m : ℝ)) ≤ 1 / 64 := by rw [div_le_iff₀ (by linarith)]; linarith
    have hwalk : ∀ (v : Fin m) (K : ℕ), ∑ L ∈ Finset.range K,
        unifProb (fun h : Fin n → Fin m × Fin m => HasAltWalk h v (L + 1)) ≤ (1 / 31 : ℝ) := by
      intro v K
      have hw := (pagh_rodler_subcritical_walk_sum hm_pos hnm v).1 K
      have hsub : 31 / 32 ≤ 1 - (n : ℝ) / (m : ℝ) := by linarith
      have hrat : ((n : ℝ) / (m : ℝ)) / (1 - (n : ℝ) / (m : ℝ)) ≤ (1 / 32) / (31 / 32) :=
        div_le_div₀ (by positivity) hnm_le (by norm_num) hsub
      linarith [hw, hrat, show ((1 / 32 : ℝ) / (31 / 32 : ℝ)) = 1 / 31 by norm_num]
    exact ⟨hm_pos, hnm, hnm_le, hα_le, by linarith, hwalk⟩
  · obtain ⟨C, hC0, hC⟩ := kmw10_stash_failure_tail (c := 1 / 32) (by norm_num) (by norm_num) 0
    refine ⟨C, hC0, fun {n m} hm h32 => ?_⟩
    have h2m : 0 < 2 * m := by omega
    have hload : 2 * (n : ℝ) ≤ (1 / 32 : ℝ) * ((2 * m : ℕ) : ℝ) := by
      push_cast; have : 32 * (n : ℝ) ≤ (m : ℝ) := by exact_mod_cast h32
      linarith
    exact (hC h2m hload).1

section
open Classical

/-- **Bridge 1 (`bridge_pagh_rodler_dm03_kmw10_sharp_transition`):**
Bundles the complete Pagh–Rodler '04, Devroye–Morin '03, and Kirsch–Mitzenmacher–Wieder '10
(`N1` stash convention) sharp `< 1/2` unicyclic transition alongside the `cslib-frontier` /
`atlas-lean` `α ≤ 1/64` deduction. -/
theorem bridge_pagh_rodler_dm03_kmw10_sharp_transition :
    (∀ {n m : ℕ}, 0 < m → n < m → ∀ (v : Fin m) (K : ℕ),
      ∑ L ∈ Finset.range K,
        unifProb (fun h : Fin n → Fin m × Fin m => HasAltWalk h v (L + 1)) ≤
          ((n : ℝ) / (m : ℝ)) / (1 - (n : ℝ) / (m : ℝ))) ∧
    (∀ {c : ℝ}, 0 ≤ c → c < 1 → ∀ s : ℕ,
      (∃ C : ℝ, 0 ≤ C ∧ ∀ {n M : ℕ}, 0 < M → 2 * (n : ℝ) ≤ c * (M : ℝ) →
        unifProb (fun h : Fin n → Fin M × Fin M => s < minStash (toSingleTableCuckoo h)) ≤
          C / (M : ℝ) ^ (s + 1)) ∧
      (1 ≤ s → ∃ C' : ℝ, 0 ≤ C' ∧ ∀ {n M : ℕ}, 0 < M → 2 * (n : ℝ) ≤ c * (M : ℝ) →
        unifProb (fun h : Fin n → Fin M × Fin M => s ≤ minStash (toSingleTableCuckoo h)) ≤
          C' / (M : ℝ) ^ s)) ∧
    (minStash k4Graph = 2 ∧ HasStashCapacity k4Graph 2 ∧ ¬ HasStashCapacity k4Graph 1) ∧
    (∀ {α : ℝ}, 0 < α →
      (2 * α ≤ 1 → ∀ ρ ∈ Set.Icc (0 : ℝ) 1, ρ = 1 - Real.exp (-2 * α * ρ) → ρ = 0) ∧
      (1 < 2 * α → ∃! ρ : ℝ, ρ ∈ Set.Ioo (0 : ℝ) 1 ∧ ρ = 1 - Real.exp (-2 * α * ρ))) ∧
    (∀ {u : ℝ}, u ∈ Set.Ioo (-1 / 12 : ℝ) 1 →
      (∑' k : ℕ, ((k + 1 : ℝ) ^ k / (Nat.factorial (k + 1) : ℝ)) *
        (u * Real.exp (-u)) ^ (k + 1)) = u) ∧
    (∀ k : ℕ, (hk : 0 < k) →
      (k : ℝ) ^ (k - 1) * (Nat.factorial (k - 1) : ℝ) * (2 : ℝ) ^ (k - 1) ≤
        (k : ℝ) * ((Finset.univ.filter fun d : Fin (k - 1) → Fin k × Fin k =>
          IsConnectedCuckooTree k hk d).card : ℝ)) ∧
    (∀ {α : ℝ}, 1 / 2 < α → ∃ δ γ : ℝ, ∃ M₀ : ℕ, 0 < δ ∧ 0 < γ ∧
      ∀ {n M : ℕ}, M₀ ≤ M → α * (M : ℝ) ≤ (n : ℝ) →
        unifProb (fun h : Fin n → Fin M × Fin M => (minStash (toSingleTableCuckoo h) : ℝ) < δ * (M : ℝ)) ≤
          Real.exp (-γ * (M : ℝ))) ∧
    (∀ {n n_max m : ℕ}, n ≤ n_max → 32 * max n_max 4 ≤ m →
      (n : ℝ) / (2 * (m : ℝ)) ≤ 1 / 64 ∧ (1 / 2 : ℝ) - (n : ℝ) / (2 * (m : ℝ)) ≥ 31 / 64) :=
  ⟨pagh_rodler_dm03_sharp_phase_transition.1,
   pagh_rodler_dm03_sharp_phase_transition.2.1,
   pagh_rodler_dm03_sharp_phase_transition.2.2.1,
   pagh_rodler_dm03_sharp_phase_transition.2.2.2.1,
   pagh_rodler_dm03_sharp_phase_transition.2.2.2.2.1,
   pagh_rodler_dm03_sharp_phase_transition.2.2.2.2.2.1,
   pagh_rodler_dm03_sharp_phase_transition.2.2.2.2.2.2,
   fun hnn hm =>
     let h := cslib_frontier_quarter64_deduction_bridge.1 hnn hm
     ⟨h.2.2.2.1, h.2.2.2.2.1⟩⟩

end

/-! ## Section 2: `k`-Ary Peeling vs. Orientability & `LMSS '01` / `RatelessFountain` Bridge -/

/-- **Bridge 2 (`bridge_kary_two_core_vs_lmss01_density_evolution`):**
Unites the `DGMPR '10` / `FP '12` / `FM '12` / `Lelarge '12` `k`-ary peeling vs. `2`-core
orientability separation (decreasing `cPeel` `0.8185 > 0.7723 > 0.7018 > 0.6371` vs. increasing
`cOrient` `0.9179 < 0.9768 < 0.9924 < 0.9974`, `K_4^{(3)}` witness, and density-evolution dichotomy)
with the repository's live `LMSS '01` density-evolution thresholds (`threshold_gap_irregular_regular36`,
`cycle_code_deThreshold`, `heavyTail_deThreshold`) and `RatelessFountainAndPeelingCodingAtlas`
(explicit expander peeling and cubic Gaussian-elimination overhead). -/
theorem bridge_kary_two_core_vs_lmss01_density_evolution :
    -- (1) `k`-ary `2`-core peeling vs. orientability separation & `K_4^{(3)}` witness:
    ((twoCore k43Hypergraph = Finset.univ ∧ ¬ Peelable k43Hypergraph ∧ Orientable k43Hypergraph) ∧
     (∀ {k : ℕ}, 3 ≤ k → cPeel (k + 1) < cPeel k) ∧
     (∀ {k : ℕ} {c : ℝ}, 3 ≤ k → 0 ≤ c → (Tendsto (peelIter k c) atTop (𝓝 0) ↔ c < cPeel k)) ∧
     ((8184 / 10000 : ℝ) < cPeel 3 ∧ cPeel 3 < 8186 / 10000) ∧
     ((6370 / 10000 : ℝ) < cPeel 6 ∧ cPeel 6 < 6372 / 10000) ∧
     (∀ {k : ℕ}, 3 ≤ k → cOrient k < cOrient (k + 1) ∧ cOrient k < 1) ∧
     ((9178 / 10000 : ℝ) < cOrient 3 ∧ cOrient 3 < 9180 / 10000) ∧
     ((9973 / 10000 : ℝ) < cOrient 6 ∧ cOrient 6 < 9975 / 10000) ∧
     (∀ {k : ℕ}, 3 ≤ k → cPeel k < cOrient k)) ∧
    -- (2) Live `LMSS '01` irregular vs. `(3, 6)`-regular, cycle-code, & heavy-tail thresholds:
    ((21 / 50 : ℝ) ≤ PNP.LMSS01PeelingDensityEvolutionCore.deThreshold
        (PNP.LMSS01PeelingDensityEvolutionCore.regularPair 1 4) ∧
      PNP.LMSS01PeelingDensityEvolutionCore.deThreshold
        (PNP.LMSS01PeelingDensityEvolutionCore.regularPair 1 4) + 3 / 100 ≤
        PNP.LMSS01PeelingDensityEvolutionCore.deThreshold
          PNP.LMSS01PeelingDensityEvolutionCore.irregularPair ∧
      (∀ b : ℕ, 1 ≤ b →
        PNP.LMSS01PeelingDensityEvolutionCore.deThreshold
          (PNP.LMSS01PeelingDensityEvolutionCore.regularPair 0 b) = 1 / ((b : ℝ) + 1)) ∧
      (∀ (D : ℕ) (hD : 1 ≤ D) {α : ℝ} (hα : 0 < α),
        ((harmonic D : ℚ) : ℝ) ≤ α →
        PNP.LMSS01PeelingDensityEvolutionCore.deThreshold
          (PNP.LMSS01PeelingDensityEvolutionCore.heavyTailPoissonPair D hD α hα.le) =
            ((harmonic D : ℚ) : ℝ) / α)) ∧
    -- (3) Live `RatelessFountainAndPeelingCodingAtlas` expander peeling & cubic Gaussian elim:
    ((∀ (n : ℕ), 8 ≤ n → ∀ E : Finset (Fin (2 * n)), E.card ≤ n / 604 →
        PNP.Luby02SolitonFountainRippleCore.peelFrom
          (PNP.RatelessFountainAndPeelingCodingAtlas.checkSets (PNP.ABSRWGenerator.explicitExpanderMat n))
          (Finset.univ \ E) E.card = Finset.univ) ∧
      (∀ m n : ℕ,
        PNP.QuantumTannerAndLiftedProductQLDPCCore.gaussianEliminationOps m n ≤ (m + n) ^ 3)) :=
  ⟨⟨kary_peel_vs_orient_separation.1,
    kary_peel_vs_orient_separation.2.1.1,
    kary_peel_vs_orient_separation.2.1.2.1,
    kary_peel_vs_orient_separation.2.1.2.2.1,
    kary_peel_vs_orient_separation.2.1.2.2.2.2.2,
    kary_peel_vs_orient_separation.2.2.1.1,
    kary_peel_vs_orient_separation.2.2.1.2.2.1,
    kary_peel_vs_orient_separation.2.2.1.2.2.2.2.2,
    kary_peel_vs_orient_separation.2.2.2⟩,
   ⟨PNP.LMSS01PeelingDensityEvolutionCore.threshold_gap_irregular_regular36.1,
    PNP.LMSS01PeelingDensityEvolutionCore.threshold_gap_irregular_regular36.2.2.2,
    fun b hb => PNP.LMSS01PeelingDensityEvolutionCore.cycle_code_deThreshold b hb,
    fun D hD _ hα hHα => (PNP.LMSS01PeelingDensityEvolutionCore.heavyTail_deThreshold D hD hα hHα).1⟩,
   ⟨PNP.RatelessFountainAndPeelingCodingAtlas.rateless_fountain_peeling_unconditional_core.2.2.2.2.1,
    PNP.RatelessFountainAndPeelingCodingAtlas.rateless_fountain_peeling_unconditional_core.2.2.2.2.2⟩⟩

/-! ## Section 3: `(2, b)` Bucketized Cuckoo, `DP '08` `F_2` Retrieval, & Sparse Hashing Bridge -/

/-- **Bridge 3 (`bridge_bucketized_dp08_retrieval_and_sparse_hashing`):**
Unites `DW '07` / `FKP '16` `(2, b)` bucketized thresholds (`0.5, 0.8970, 0.9592, 0.9804`) and
`DP '08` `(1 + O(e^{-k}))nr`-bit `F_2` static retrieval (`dp08_odd_k_full_rank_tail`,
`dp08_retrieval_overhead_vs_peeling`, `peel_plus_gaussian_elim_solves`, and `K_4^{(3)}` / `C_4`
separations) with the live sparse-hashing and succinct lower-bound libraries: `Sipser '83` linear
`F_2` isolation, `BHL '95` CRT prime isolation, `GZ '97` expander/universal hash bad-set
compression, and `GM '07` non-systematic / systematic succinct redundancy lower bounds. -/
theorem bridge_bucketized_dp08_retrieval_and_sparse_hashing :
    -- (1) `DW '07` / `FKP '16` `(2, b)` bucketized thresholds & `b`-core reduction:
    (((1 / 2 : ℝ) = cBucket 1 ∧ cBucket 1 < cBucket 2 ∧ cBucket 2 < cBucket 3 ∧
        cBucket 3 < cBucket 4 ∧ cBucket 4 < 1) ∧
      ((8969 / 10000 : ℝ) < cBucket 2 ∧ cBucket 2 < 8971 / 10000) ∧
      ((9591 / 10000 : ℝ) < cBucket 3 ∧ cBucket 3 < 9593 / 10000) ∧
      ((9803 / 10000 : ℝ) < cBucket 4 ∧ cBucket 4 < 9805 / 10000) ∧
      (∀ {n m : ℕ} (G : BucketCuckoo n m) (b : ℕ),
        BucketOrientable G b ↔ BucketOrientableSub G b (bCore G b))) ∧
    -- (2) `DP '08` `(1 + e^{-k})nr`-bit `F_2` static retrieval & `Peel ⊂ FullRowRank2 ⊂ Orient`:
    ((FullRowRank2 (setIncidence2 k43Hypergraph) ∧ ¬ Peelable k43Hypergraph) ∧
      (Orientable dualK4Graph ∧ ¬ FullRowRank2 (setIncidence2 dualK4Graph)) ∧
      (∀ {k : ℕ}, 5 ≤ k → Odd k → ∃ δ C : ℝ, 0 < δ ∧ 0 ≤ C ∧
        (∀ {n m : ℕ}, 1 ≤ m → 1 ≤ n →
          (n : ℝ) ≤ (1 - 3 * Real.exp (-(k : ℝ))) * (m : ℝ) →
          dp08UnifProb (fun h : Fin n → Fin k → Fin m =>
              ¬ FullRowRank2 (parityIncidence2 ⟨h⟩)) ≤
            ((m + 1 : ℕ) : ℝ) * Real.exp (-δ * (m : ℝ)) + C / (m : ℝ))) ∧
      (∀ {k : ℕ}, 3 ≤ k →
        1 - 2 * Real.exp (-(k : ℝ)) ≤ cOrient k ∧ 1 - cOrient k < 1 - cPeel k)) ∧
    -- (3) Live `Sipser '83`, `BHL '95`, & `GZ '97` sparse/linear/universal hashing:
    ((∀ (m k : ℕ) (S : Finset (PNP.Sipser83.BinVec m)),
        (2 * S.card ≤ 2 ^ k → ∃ Hs : Fin k → PNP.Sipser83.BinMat k m,
          PNP.Sipser83.FamilyIsolates Hs S) ∧
        (k * 2 ^ k < S.card → ∀ Hs : Fin k → PNP.Sipser83.BinMat k m,
          ¬ PNP.Sipser83.FamilyIsolates Hs S)) ∧
      (∀ {n s : ℕ} (S_n : Finset (Fin n → Bool)), S_n.card ≤ s → ∀ x : Fin n → Bool,
        x ∈ S_n ↔ ∀ i < s * n + 1, ∃ y ∈ S_n,
          PNP.BHL95.wordToNat (List.ofFn x) % Nat.nth Nat.Prime i =
            PNP.BHL95.wordToNat (List.ofFn y) % Nat.nth Nat.Prime i) ∧
      (∀ {L : PNP.GZ97ErrorReductionAndUniversalHashCore.Word → Bool},
        PNP.GZ97ErrorReductionAndUniversalHashCore.InBPP L →
        ∃ P' : PNP.GZ97ErrorReductionAndUniversalHashCore.RandWordProg, ∀ x,
          let m' := P'.rLen x.length
          18 ≤ m' ∧
          16 * (PNP.GZ97ErrorReductionAndUniversalHashCore.errorCount (P'.eval x) (L x)) ^ 2 < 2 ^ m' ∧
          2 ^ (x.length + 2) *
            PNP.GZ97ErrorReductionAndUniversalHashCore.errorCount (P'.eval x) (L x) < 2 ^ m')) ∧
    -- (4) Live `GM '07` succinct redundancy & systematic vs. non-systematic trade-offs:
    ((∀ (n p s w r t : ℕ) [Fact p.Prime], 4 * n ≤ p → 1 ≤ t → 8 * t ≤ s →
        PNP.GM07SuccinctCellProbeCore.SuccinctDS (Fin n → ZMod p) (ZMod p) (ZMod p)
          s (Fin (2 ^ w)) t (PNP.GM07SuccinctCellProbeCore.polyEvalTarget n p) →
        PNP.GM07SuccinctCellProbeCore.HasRedundancyBits (Fin n → ZMod p) s (Fin (2 ^ w)) r →
        n * Nat.log 2 p ≤ (r + 1) * (4 * t)) ∧
      (∀ (n r : ℕ), 8 ≤ n →
        PNP.GM07SuccinctCellProbeCore.SystematicDS n Bool (Fin n) (ZMod 2) (Fin (2 ^ r)) 1
          (PNP.GM07CodeRedundancyTradeoffCore.prefixParityTarget n) →
        n ≤ 24 * (r + 1))) :=
  ⟨⟨cBucket_strictMono_four,
    cBucket_b2_to_b4_intervals.1,
    cBucket_b2_to_b4_intervals.2.1,
    cBucket_b2_to_b4_intervals.2.2,
    fun G b => bucketOrientable_iff_bCore G b⟩,
   ⟨k43_fullRowRank2_not_peelable,
    dualK4_orientable_not_fullRowRank2,
    fun hk hodd => let ⟨δ, C, hδ, hC, htail, _⟩ := dp08_odd_k_full_rank_tail hk hodd; ⟨δ, C, hδ, hC, htail⟩,
    fun hk => ⟨(dp08_retrieval_overhead_vs_peeling hk).1,
      (dp08_retrieval_overhead_vs_peeling hk).2.1⟩⟩,
   ⟨PNP.Sipser83.sipser83_isolation_gap,
    fun S_n hcard x => PNP.BHL95.bhl95_crt_prime_isolator S_n hcard x,
    fun hBPP => PNP.GZ97ErrorReductionAndUniversalHashCore.gz97_subexp_bad_set_compression hBPP⟩,
   ⟨fun n p s w r t _ hp ht hst ds hred =>
      PNP.GM07SuccinctRedundancyLBTheorem.gm07_nonsystematic_succinct_barrier.1 n p s w r t hp ht hst ds hred,
    PNP.GM07SuccinctRedundancyLBTheorem.gm07_systematic_vs_nonsystematic_separation.2.2.1⟩⟩

/-! ## Section 4: Peano-Free Unconditional Core & Four-Declaration Barrier Fence -/

section UnconditionalCore

/-- **Peano-Free Unconditional Synthesis (`cuckoo_twocore_and_retrieval_unconditional_core`):**
Unites the four-module cuckoo phase-transition, `k`-ary `2`-core orientability, `(2, b)`
bucketized cuckoo, and `DP '08` `F_2` static retrieval suite (along with `cslib-frontier` /
`atlas-lean` deduction and live `LMSS '01`, `Sipser '83`, `BHL '95`, `GZ '97`, `GM '07` bridges)
with all four live **Peano-free** complexity-barrier declarations —
`three_barriers_p_vs_np_synthesis`, `razborov_rudich_natural_proofs_barrier`,
`vtc0_cannot_prove_circuitLB_of_tc0_refutation_resistant`,
`v0_vtc0_vnc1_unconditional_witnessing_contrast`, and Peano-free `GrandBarrierSynthesis` — with
**ZERO** `FFL.Entailment.Consistent Peano` assumptions. -/
theorem cuckoo_twocore_and_retrieval_unconditional_core :
    -- (1) `Pagh–Rodler '04` / `KMW '10` `N1` stash convention & `K_4` witness + `cslib-frontier` `1/64`:
    ((minStash k4Graph = 2 ∧ HasStashCapacity k4Graph 2 ∧ ¬ HasStashCapacity k4Graph 1) ∧
     (∀ {n n_max m : ℕ}, n ≤ n_max → 32 * max n_max 4 ≤ m →
       (n : ℝ) / (2 * (m : ℝ)) ≤ 1 / 64 ∧ (1 / 2 : ℝ) - (n : ℝ) / (2 * (m : ℝ)) ≥ 31 / 64) ∧
     (∀ {α : ℝ}, 1 / 2 < α → ∃ δ γ : ℝ, ∃ M₀ : ℕ, 0 < δ ∧ 0 < γ ∧
       ∀ {n M : ℕ}, M₀ ≤ M → α * (M : ℝ) ≤ (n : ℝ) →
         unifProb (fun h : Fin n → Fin M × Fin M => (minStash (toSingleTableCuckoo h) : ℝ) < δ * (M : ℝ)) ≤
           Real.exp (-γ * (M : ℝ)))) ∧
    -- (2) `k`-ary peeling vs. orientability (`K_4^{(3)}`, `cPeel < cOrient`) & `LMSS '01` gap:
    ((twoCore k43Hypergraph = Finset.univ ∧ ¬ Peelable k43Hypergraph ∧ Orientable k43Hypergraph) ∧
     (∀ {k : ℕ}, 3 ≤ k → cPeel k < cOrient k) ∧
     (PNP.LMSS01PeelingDensityEvolutionCore.deThreshold
        (PNP.LMSS01PeelingDensityEvolutionCore.regularPair 1 4) + 3 / 100 ≤
        PNP.LMSS01PeelingDensityEvolutionCore.deThreshold
          PNP.LMSS01PeelingDensityEvolutionCore.irregularPair)) ∧
    -- (3) `(2, b)` bucket ladder, `DP '08` `1 - 2e^{-k} ≤ cOrient k`, & `GM '07` parity LB:
    (((1 / 2 : ℝ) = cBucket 1 ∧ cBucket 1 < cBucket 2 ∧ cBucket 2 < cBucket 3 ∧
        cBucket 3 < cBucket 4 ∧ cBucket 4 < 1) ∧
     (∀ {k : ℕ}, 3 ≤ k → 1 - 2 * Real.exp (-(k : ℝ)) ≤ cOrient k) ∧
     (∀ (n r : ℕ), 8 ≤ n →
       PNP.GM07SuccinctCellProbeCore.SystematicDS n Bool (Fin n) (ZMod 2) (Fin (2 ^ r)) 1
         (PNP.GM07CodeRedundancyTradeoffCore.prefixParityTarget n) →
       n ≤ 24 * (r + 1))) ∧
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
  ⟨⟨bridge_pagh_rodler_dm03_kmw10_sharp_transition.2.2.1,
    bridge_pagh_rodler_dm03_kmw10_sharp_transition.2.2.2.2.2.2.2,
    bridge_pagh_rodler_dm03_kmw10_sharp_transition.2.2.2.2.2.2.1⟩,
   ⟨bridge_kary_two_core_vs_lmss01_density_evolution.1.1,
    bridge_kary_two_core_vs_lmss01_density_evolution.1.2.2.2.2.2.2.2.2,
    bridge_kary_two_core_vs_lmss01_density_evolution.2.1.2.1⟩,
   ⟨bridge_bucketized_dp08_retrieval_and_sparse_hashing.1.1,
    fun hk => (bridge_bucketized_dp08_retrieval_and_sparse_hashing.2.1.2.2.2 hk).1,
    bridge_bucketized_dp08_retrieval_and_sparse_hashing.2.2.2.2⟩,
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

/-- **Optional `Peano`-Consistency Grand Capstone (`cuckoo_twocore_and_retrieval_grand_atlas`):**
Strictly isolates `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` to this single
optional theorem uniting `cuckoo_twocore_and_retrieval_unconditional_core` with the
consistency-scoped `GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`,
`AlgebrizationBarrier.three_barriers_with_nonextensional_counterexample`, and
`RatelessFountainAndPeelingCodingAtlas.rateless_fountain_and_peeling_grand_capstone`. -/
theorem cuckoo_twocore_and_retrieval_grand_atlas
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    (minStash k4Graph = 2 ∧ HasStashCapacity k4Graph 2 ∧ ¬ HasStashCapacity k4Graph 1) ∧
    (twoCore k43Hypergraph = Finset.univ ∧ ¬ Peelable k43Hypergraph ∧ Orientable k43Hypergraph) ∧
    ((1 / 2 : ℝ) = cBucket 1 ∧ cBucket 1 < cBucket 2 ∧ cBucket 2 < cBucket 3 ∧
      cBucket 3 < cBucket 4 ∧ cBucket 4 < 1) ∧
    (∀ k L : ℕ, 1 ≤ L → L ≤ k →
      ∑ d ∈ Finset.Icc 1 k, PNP.Luby02SolitonFountainRippleCore.idealSoliton k d *
        PNP.Luby02SolitonFountainRippleCore.releaseProb k d L = 1 / (k : ℚ)) ∧
    (PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
       (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle) ∧
     (FFL.FirstOrder.Arithmetic.Peano ⊬
       PNP.OracleCounterexample.counterexampleWordwiseEqBstar) ∧
     PNP.SATTimeSpaceTradeoff.SATInDTIMESpace PNP.SATTimeSpaceTradeoff.barrierModel 2 0) :=
  ⟨cuckoo_twocore_and_retrieval_unconditional_core.1.1,
   cuckoo_twocore_and_retrieval_unconditional_core.2.1.1,
   cuckoo_twocore_and_retrieval_unconditional_core.2.2.1.1,
   PNP.RatelessFountainAndPeelingCodingAtlas.rateless_fountain_and_peeling_grand_capstone.1,
   ⟨PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis.1.1.1,
    PNP.AlgebrizationBarrier.three_barriers_with_nonextensional_counterexample.2.2.2.1,
    PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis.2.2.1.2.2⟩⟩

end GrandCapstone

end PNP.CuckooTwoCoreAndRetrievalAtlas
