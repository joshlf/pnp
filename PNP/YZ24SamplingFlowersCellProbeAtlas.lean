/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.YZ24PermutationAndAdaptiveSamplingTheorem
import PNP.ALWZSpreadDistributionCore
import PNP.GM07SuccinctCellProbeCore
import PNP.PD06LogCellProbeLowerBoundTheorem
import PNP.CommunicationComplexityClassesCore
import PNP.NaturalProofsBarrier
import PNP.GrandBarrierSynthesis

/-!
# Sampling, Flowers, Communication, and Cell-Probe Complexity Atlas (Yu & Zhan, 2024)

This top-level atlas integrates the three mechanization modules—with zero direct `import Mathlib.*`
lines—for Huacheng Yu and Wei Zhan (*"Sampling, Flowers and Communication"*, *15th Innovations in
Theoretical Computer Science Conference (ITCS 2024)*, LIPIcs Vol. 287, pp. 100:1–100:11,
`doi:10.4230/LIPIcs.ITCS.2024.100`), bridging them to the live repository sunflower/spread,
succinct cell-probe, dynamic cell-probe, communication-complexity, and meta-mathematical barrier
anchors:

1. **Complete Sampling-Flowers-Communication Theorem Suite (`yz24_complete_sampling_flowers_suite`):**
   Unites repaired `Theorem 7` (extraction of `k`-petal flowers with kernel `|K| ≤ h` under
   `2 * s ^ 2 ≤ h ≤ 4 * k * s ^ 3` and `((8 * k * s ^ 4) / h) ^ s * (2 * k) ≤ |I₀|`), `Remark 8`
   (probabilistic counting optimality at `⌊(1 / (4e)) * (k / (2h)) ^ s * k⌋`), repaired `Theorem 1`
   (locality-to-communication sampling reduction with numerator `log₂ (n / (2k))`), Mixture
   Statistical-Distance Inequality `(2)` and its division-free large/small rectangle split,
   repaired `Lemma 9` (Alon–Frankl disjoint-set density `≤ 2^{-k^2 / (20 n)}`), repaired `Lemma 10`
   (point-mass-safe `2 ⌈log₂ N⌉ + 1` uniform mixture decomposition within `< 1 / N`), repaired
   `Theorem 2` (`Samp_{1 - ε}(D_{n, k}) > k / 3` for `max(24 log₂ n, 200) ≤ k ≤ n / 2`),
   `Theorem 3` (`Ω(log n / log log n)` non-adaptive cell-probe lower bound for uniform
   permutations), inline `Corollary 4` (`log₂(n!) + Ω(n^{1 - δ})` succinct permutation space lower
   bound for both `IsSLocalMap` and `GM07SuccinctCellProbeCore.SuccinctDS`), `Lemmas 11 & 12`,
   repaired `Corollary 13` (`S_n`-symmetric pointwise-minimum transfer with factor
   `C(k, k / 4)^{-2}`), and `Theorem 5` (exact `2`-probe adaptive `CellProbeTree` sampling vs.
   `Ω(log n / log log n)` non-adaptive sampling lower bounds).
2. **Kernel-Verified Finite Witnesses of Published-Proof Repairs (Section 2):**
   Packages concrete finite witnesses demonstrating why each published-proof repair is necessary:
   - `s = 1, k = 10, h = 100, n = 8` counterexample showing `Theorem 7` fails without the upper
     guard `h ≤ 4 * k * s ^ 3`, plus the `k = 4, s = 1, n_t = 4` stopping-round witness showing the
     terminal `2 * k` factor cannot be dropped to `k`;
   - `N = 4` distribution `(3/16, 3/16, 3/16, 7/16)` showing `Lemma 10` leaves residual mass
     `3 / 4 > 1 / 4` under a single `log₂ N` bit cutoff vs. `0` under `2 log₂ N`;
   - `k = 1, 2` vs. `k = 3` binomial witnesses for `2 ^ (k + 1) ≤ C(n, k)` and `k = 20, n = 2 ^ 100`
     witness showing Eq. `(6)` in `Theorem 2` becomes negative below logarithmic `k`;
   - `k = 4, m = 1` subset-pair witness in `Fin 7` showing independent uniform subsampling collides
     with probability `1 / 16 = C(4, 1)^{-2} < C(4, 1)^{-1} = 1 / 4` in `Corollary 13`;
   - Exact kernel-evaluated support cardinalities `|permSet 3| = 6`, `|disjointPairs 6 2| = 90`,
     and `|equalPairs 6 2| = 15`.
3. **Peano-Free Live-Anchor & Complexity-Barrier Bridge (Section 3):**
   Connects Yu & Zhan (2024) directly to `ALWZSpreadDistributionCore` (`spread_reduction_core`),
   `GM07SuccinctCellProbeCore` (`SuccinctDS` and `CellProbeTree`),
   `PD06LogCellProbeLowerBoundTheorem` (`pd06_dynamic_partial_sums_log_lb` and
   `segment_tree_upper_bound`, `doi:10.1137/s0097539705447256`),
   `CommunicationComplexityClassesCore` (`aho_ullman_yannakakis_collapse` and
   `pcc_eq_npcc_inter_conpcc`, `doi:10.1007/s00037-018-0166-6`),
   `NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier`, and the choice-free constructive
   core of `GrandBarrierSynthesis` (`unconditional_constructive_separations_choice_free`).
4. **Isolated Arithmetic-Consistency Capstone (Section 4):**
   Isolates `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` exclusively to the final
   capstone theorem `yz24_sampling_flowers_and_barrier_capstone`.
-/

set_option autoImplicit false
set_option linter.style.haveILetI false

namespace PNP.YZ24SamplingFlowersCellProbeAtlas

open PNP.YZ24FlowerSmallKernelCore
open PNP.YZ24DisjointSetSamplingCommLBCore
open PNP.YZ24PermutationAndAdaptiveSamplingTheorem
open PNP.ALWZSpreadDistributionCore
open PNP.GM07SuccinctCellProbeCore
open PNP.PD06InformationTransferTreeCore
open PNP.PD06DynamicPartialSumsLBCore
open PNP.PD06LogCellProbeLowerBoundTheorem
open PNP.DeterministicQueryLiftingCore
open PNP.CommunicationComplexityClassesCore
open PNP.GrandBarrierSynthesis

attribute [local instance 10000] Fintype.decidablePiFintype

/-! ## Section 1: Complete Yu–Zhan (2024) Theorem Suite (Peano-Free) -/

/-- **Complete Yu–Zhan (2024) Sampling, Flowers, and Cell-Probe Suite (Peano-Free):**
Unites every core combinatorial, communication-complexity, and cell-probe theorem from Yu and Zhan
(`doi:10.4230/LIPIcs.ITCS.2024.100`) without any arithmetic-consistency assumption:
1. Repaired `Theorem 7` (`yz24_theorem7_flower_small_kernel`) and `Remark 8`
   (`yz24_remark8_flower_optimality`);
2. Repaired `Theorem 1` (`yz24_theorem1_local_sampling_to_comm`);
3. Mixture TV Inequality `(2)` (`one_sub_tvDist_mix_le`) and its division-free rectangle-split
   refinement (`one_sub_tvDist_mix_split_le`);
4. Repaired `Lemma 9` (`yz24_lemma9_disjoint_density_half`), repaired `Lemma 10`
   (`yz24_lemma10_uniform_decomposition`), and repaired `Theorem 2`
   (`yz24_theorem2_disjoint_kset_sampling_lb`);
5. `Theorem 3` (`yz24_theorem3_nonadaptive_perm_sampling_lb`) and inline `Corollary 4`
   (`yz24_corollary4_succinct_perm_space_lb` and `yz24_corollary4_gm07_nonadaptive_ds`);
6. `Lemma 11` (`yz24_lemma11_equal_kset_sampling_lb`), `Lemma 12`
   (`yz24_lemma12_sampled_sets_inter_lb`), repaired `Corollary 13`
   (`yz24_corollary13_pointwise_min_transfer` and `yz24_corollary13_sampled_pair_comm_lb`), and
   `Theorem 5` (`yz24_theorem5_adaptive_two_probe_homog` and
   `yz24_theorem5_adaptive_vs_nonadaptive_separation`). -/
theorem yz24_complete_sampling_flowers_suite :
    -- (1) Repaired Theorem 7: k-petal flower with kernel |K| ≤ h:
    (∀ {ι α : Type} [DecidableEq ι] [DecidableEq α]
      {I₀ : Finset ι} {S : ι → Finset α} {s k h : ℕ},
      0 < s → 0 < k → 2 * s ^ 2 ≤ h → h ≤ 4 * k * s ^ 3 → IsSFamily I₀ S s →
      ((8 * (k : ℝ) * (s : ℝ) ^ 4) / (h : ℝ)) ^ s * (2 * (k : ℝ)) ≤ (I₀.card : ℝ) →
      ∃ (F : Finset ι) (K : Finset α),
        F ⊆ I₀ ∧ F.card = k ∧ K.card ≤ h ∧ IsFlowerWithKernel F S K) ∧
    -- (2) Remark 8: Probabilistic counting optimality of Theorem 7:
    (∀ {s h k : ℕ}, 0 < s → 0 < h → 0 < k →
      let n : ℕ := Nat.floor ((1 / (4 * Real.exp 1)) * ((k : ℝ) / (2 * (h : ℝ))) ^ s * (k : ℝ))
      ∃ S : Fin n → Finset (Fin ((k + 1) / 2 + 1)),
        IsSFamily (Finset.univ : Finset (Fin n)) S s ∧
        ¬∃ (F : Finset (Fin n)) (K : Finset (Fin ((k + 1) / 2 + 1))),
          F.card = k ∧ K.card ≤ h ∧ IsFlowerWithKernel F S K) ∧
    -- (3) Repaired Theorem 1: Locality-to-communication sampling reduction:
    (∀ {n k h s ℓ : ℕ} {ε : ℝ} (hh_pos : 0 < h) (hhk : h ≤ k) (h2kn : 2 * k < n),
      0 < ε → ε ≤ 1 → ∀ (D : FinProb (Fin n → Fin n)),
      (∀ I : Finset (Fin n), I.card = k →
        ¬HasMultiPartySampCost (marginalOn D I) (1 - ε) (h * Nat.clog 2 n)) →
      2 * s ^ 2 ≤ h →
      (s : ℝ) ≤
        Real.logb 2 ((n : ℝ) / (2 * (k : ℝ))) /
          (Real.logb 2 (8 * (k : ℝ) / (h : ℝ)) +
            4 * Real.logb 2 (Nat.ceil (Real.logb 2 ((n : ℝ) / (2 * (k : ℝ)))) : ℝ)) →
      ∀ (f : (Fin ℓ → Fin n) → (Fin n → Fin n)), IsSLocalMap f s →
        letI : Nonempty (Fin n) := ⟨⟨0, lt_of_le_of_lt (Nat.zero_le _) h2kn⟩⟩
        1 - ε < tvDist ((FinProb.unifUniv (Fin ℓ → Fin n)).map f) D) ∧
    -- (4) Mixture TV Inequality (2) & division-free large/small rectangle split:
    ((∀ {ι α : Type} [Fintype ι] [Fintype α]
        (w : FinProb ι) (F : ι → FinProb α) (D : FinProb α),
        1 - tvDist (FinProb.mix w F) D ≤ Finset.univ.sum fun i : ι => (1 - tvDist (F i) D)) ∧
      (∀ {ι α : Type} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α]
        (w : FinProb ι) (F : ι → FinProb α) (D : FinProb α)
        (I : Finset ι) (E : Finset α) (B : ℝ),
        (∀ x : α, x ∉ E → D.pmf x = 0) → 0 ≤ B →
        (∀ i ∈ I, (F i).eventProb E ≤ B) →
        1 - tvDist (FinProb.mix w F) D ≤ B + Iᶜ.sum fun i => (1 - tvDist (F i) D))) ∧
    -- (5) Repaired Lemma 9 & Repaired Lemma 10:
    ((∀ {n k : ℕ} {X_set Y_set : Finset (KSet n k)},
        4 ≤ k → 2 * k ≤ n →
        (Nat.choose n k : ℝ) * (2 : ℝ) ^ (-(k : ℝ) / 2) ≤ (X_set.card : ℝ) →
        (Nat.choose n k : ℝ) * (2 : ℝ) ^ (-(k : ℝ) / 2) ≤ (Y_set.card : ℝ) →
        rectDisjointDensity X_set Y_set ≤ (2 : ℝ) ^ (-((k : ℝ) ^ 2) / (20 * (n : ℝ)))) ∧
      (∀ {α : Type} [Fintype α] [DecidableEq α] [Nonempty α] (D : FinProb α),
        let m : ℕ := 2 * Nat.clog 2 (Fintype.card α) + 1
        ∃ (S : Fin m → Finset α) (hS : ∀ i : Fin m, (S i).Nonempty) (w : FinProb (Fin m)),
          tvDist D (FinProb.mix w (fun i => FinProb.unifSet (S i) (hS i))) <
            1 / (Fintype.card α : ℝ))) ∧
    -- (6) Repaired Theorem 2: Ω(k) disjoint k-set sampling communication lower bound:
    (∀ {n k c : ℕ},
      max (24 * Real.logb 2 (n : ℝ)) 200 ≤ (k : ℝ) →
      (h2k : 2 * k ≤ n) → c ≤ k / 3 →
      ¬HasTwoPartySampCost (disjointKSetDist n k h2k)
        (1 - (2 : ℝ) ^ (-((k : ℝ) ^ 2) / (40 * (n : ℝ)))) c) ∧
    -- (7) Theorem 3 & Corollary 4 (including GM07 SuccinctDS non-adaptive permutation bridge):
    ((∀ {δ : ℝ}, 0 < δ →
        ∃ (c₁ c₂ : ℝ) (N₀ : ℕ) (_hN₀ : 16 ≤ N₀),
          0 < c₁ ∧ 0 < c₂ ∧
          ∀ (n : ℕ) (_hn : N₀ ≤ n) (s ℓ : ℕ),
            (s : ℝ) ≤ c₁ * Real.logb 2 (n : ℝ) / Real.logb 2 (Real.logb 2 (n : ℝ)) →
            ∀ f : (Fin ℓ → Fin n) → (Fin n → Fin n), IsSLocalMap f s →
              letI : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
              1 - (2 : ℝ) ^ (-c₂ * (n : ℝ) ^ (1 - δ)) ≤
                tvDist ((FinProb.unifUniv (Fin ℓ → Fin n)).map f) (unifPermDist n)) ∧
      (∀ {δ : ℝ}, 0 < δ →
        ∃ (c₁ c₂ : ℝ) (N₀ : ℕ),
          0 < c₁ ∧ 0 < c₂ ∧ 16 ≤ N₀ ∧
          ∀ (n : ℕ), N₀ ≤ n → ∀ (s ℓ : ℕ),
            (s : ℝ) ≤ c₁ * Real.logb 2 (n : ℝ) / Real.logb 2 (Real.logb 2 (n : ℝ)) →
            ∀ (ds : SuccinctDS (Equiv.Perm (Fin n)) (Fin n) (Fin n) ℓ (Fin n) s (fun π i => π i))
              (S : Fin n → Finset (Fin ℓ)),
              (∀ i : Fin n, (S i).card ≤ s) →
              (∀ (i : Fin n) (mem : Fin ℓ → Fin n), (ds.query i).probedCells mem ⊆ S i) →
              Real.logb 2 (n.factorial : ℝ) + c₂ * (n : ℝ) ^ (1 - δ) ≤
                (ℓ : ℝ) * Real.logb 2 (n : ℝ))) ∧
    -- (8) Lemma 11, Lemma 12, Repaired Corollary 13:
    ((∀ {n m c : ℕ} {ε : ℝ} (hmn : m ≤ n),
        3 * (2 : ℝ) ^ c * (Nat.choose n m : ℝ) ^ (-(1 / 3 : ℝ)) < ε →
        ¬HasTwoPartySampCost (equalKSetDist n m hmn) (1 - ε) c) ∧
      (∀ {n k : ℕ} (hk80 : 80 ≤ k) (h6k : 6 * k ≤ n),
        let hn : 0 < n := by omega
        let hk : 0 < k := by omega
        (sampledPairDist n k hn hk).eventProb
          (Finset.univ.filter fun p => (p.1 ∩ p.2).card < k / 4) ≤
          (2 : ℝ) ^ (-(k : ℝ) / 80)) ∧
      (∀ {n k : ℕ} (hn : 0 < n) (hk : 0 < k) (hkn : k ≤ n) (Z₀ : KSet n (k / 4))
        {Q : FinProb (Finset (Fin n) × Finset (Fin n))} {ε : ℝ},
        tvDist Q (sampledPairDist n k hn hk) ≤ 1 - ε →
        let m : ℕ := k / 4
        let hmn : m ≤ n := le_trans (Nat.div_le_self k 4) hkn
        let η : ℝ := (sampledPairDist n k hn hk).eventProb
          (Finset.univ.filter fun p => (p.1 ∩ p.2).card < m)
        (ε - η) / ((Nat.choose k m : ℝ) ^ 2) ≤
          1 - tvDist (subsamplePairChannel k Z₀ Q) (equalKSetDist n m hmn)) ∧
      (∀ {n k c : ℕ} {δ : ℝ},
        0 < δ → δ < 1 → (hk160 : 160 ≤ k) → (h6k : 6 * k ≤ n) →
        (k : ℝ) ≤ (n : ℝ) ^ (1 - δ) →
        150 ≤ δ * Real.logb 2 (n : ℝ) →
        (c : ℝ) ≤ (δ / 30) * (k : ℝ) * Real.logb 2 (n : ℝ) →
        let hn : 0 < n := by omega
        let hk : 0 < k := by omega
        ¬HasTwoPartySampCost (sampledPairDist n k hn hk)
          (1 - (2 : ℝ) ^ (-(k : ℝ) / 160)) c)) ∧
    -- (9) Theorem 5: 2-probe adaptive CellProbeTree UB (homogeneous & pair) vs. non-adaptive LB:
    ((∀ {n k : ℕ} (hn : 0 < n) (hk : 0 < k), k ∣ n →
        letI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
        (∀ i : Fin n, (adaptiveAtMostKTreeHomog n k hk i).HasDepthLe 2) ∧
        (FinProb.unifUniv (Fin (n + k) → Fin n)).map
          (fun mem i => (adaptiveAtMostKTreeHomog n k hk i).eval mem) =
          atMostKDistinctDist n k hn hk) ∧
      (∀ {δ : ℝ}, 0 < δ → δ < 1 →
        ∃ (c₁ : ℝ) (N₀ : ℕ) (_hN₀ : 16 ≤ N₀),
          0 < c₁ ∧
          ∀ (n : ℕ) (_hn : N₀ ≤ n) (k : ℕ) (_hk160 : 160 ≤ k),
            (60 / δ) * (3 * (Real.logb 2 (n : ℝ)) ^ 2) ≤ (k : ℝ) →
            (k : ℝ) ≤ (n : ℝ) ^ (1 - δ) →
            let hn_pos : 0 < n := by omega
            let hk_pos : 0 < k := by omega
            letI : Nonempty (Fin n) := ⟨⟨0, hn_pos⟩⟩
            letI : Nonempty (Fin k) := ⟨⟨0, hk_pos⟩⟩
            ((∀ i : Fin n, (adaptiveAtMostKTreePair n k i).HasDepthLe 2) ∧
              (FinProb.unifUniv (Fin (n + k) → Fin k × Fin n)).map
                (fun mem i => (adaptiveAtMostKTreePair n k i).eval mem) =
                atMostKDistinctDist n k hn_pos hk_pos) ∧
            (∀ s ℓ : ℕ,
              (s : ℝ) ≤ c₁ * Real.logb 2 (n : ℝ) / Real.logb 2 (Real.logb 2 (n : ℝ)) →
              ∀ f : (Fin ℓ → Fin n) → (Fin n → Fin n), IsSLocalMap f s →
                1 - (2 : ℝ) ^ (-(k : ℝ) / 160) ≤
                  tvDist ((FinProb.unifUniv (Fin ℓ → Fin n)).map f)
                    (atMostKDistinctDist n k hn_pos hk_pos)))) :=
  ⟨fun hs hk hlb hub hfam hn =>
     yz24_theorem7_flower_small_kernel hs hk hlb hub hfam hn,
   fun hs hh hk => yz24_remark8_flower_optimality hs hh hk,
   fun hh_pos hhk h2kn hε0 hε1 D hcomm hhs2 hslog f hloc =>
     (yz24_theorem1_local_sampling_to_comm hh_pos hhk h2kn hε0 hε1 D hcomm hhs2 hslog f hloc).1,
   ⟨fun w F D => one_sub_tvDist_mix_le w F D,
    fun w F D I E B hsupp hB hI => one_sub_tvDist_mix_split_le w F D I E B hsupp hB hI⟩,
   ⟨fun hk4 h2k hX hY => yz24_lemma9_disjoint_density_half hk4 h2k hX hY,
    fun D =>
      let ⟨S, hS, w, hlt, _⟩ := yz24_lemma10_uniform_decomposition D
      ⟨S, hS, w, hlt⟩⟩,
   fun hk_lb h2k hc => (yz24_theorem2_disjoint_kset_sampling_lb hk_lb h2k hc).2.2,
   ⟨fun hδ => yz24_theorem3_nonadaptive_perm_sampling_lb hδ,
    fun hδ => yz24_corollary4_gm07_nonadaptive_ds hδ⟩,
   ⟨fun hmn hlt => (yz24_lemma11_equal_kset_sampling_lb hmn).1 hlt,
    fun hk80 h6k => (yz24_lemma12_sampled_sets_inter_lb hk80 h6k).1,
    fun hn hk hkn Z₀ _ _ hQ => yz24_corollary13_pointwise_min_transfer hn hk hkn Z₀ hQ,
    fun hδ0 hδ1 hk160 h6k hkub hlog hcub =>
      (yz24_corollary13_sampled_pair_comm_lb hδ0 hδ1 hk160 h6k hkub hlog hcub).2.2⟩,
   ⟨fun hn hk hdvd => yz24_theorem5_adaptive_two_probe_homog hn hk hdvd,
    fun hδ0 hδ1 => yz24_theorem5_adaptive_vs_nonadaptive_separation hδ0 hδ1⟩⟩

/-! ## Section 2: Kernel-Verified Finite Witnesses of Published-Proof Repairs -/

/-- **Kernel-Verified Finite Witnesses for Yu–Zhan (2024) Repairs & Support Cardinalities:**
Certifies all six published-proof repair witnesses alongside exact kernel-checked permutation,
disjoint-pair, and equal-pair support cardinalities:
1. `Theorem 7` upper-`h` guard necessity at `s = 1, k = 10, h = 100, n = 8`;
2. `Theorem 7` terminal `2 * k` factor necessity at `k = 4, s = 1, n_t = 4`;
3. `Lemma 10` `2 ⌈log₂ N⌉` truncation necessity on `Fin 4` (`(3/16, 3/16, 3/16, 7/16)`);
4. `Theorem 2` Eq. `(5)` binomial threshold (`k < 3` failure vs. `2 ^ 4 ≤ C(6, 3)`);
5. `Theorem 2` Eq. `(6)` vacuity below logarithmic `k` (`k = 20, n = 2 ^ 100`);
6. `Corollary 13` squared collision factor `C(4, 1)^{-2} = 1 / 16 < 1 / 4 = C(4, 1)^{-1}`;
7. Concrete finite support counts `|permSet 3| = 6`, `|disjointPairs 6 2| = 90`, and
   `|equalPairs 6 2| = 15`. -/
theorem yz24_published_proof_repairs_and_combinatorial_witnesses :
    -- (1) Theorem 7 missing upper-h guard counterexample (s = 1, k = 10, h = 100, n = 8):
    ((2 * 1 ^ 2 ≤ 100) ∧
      (((8 * (10 : ℝ) * (1 : ℝ) ^ 4) / (100 : ℝ)) ^ 1 * (10 : ℝ) ≤ (8 : ℝ)) ∧
      ¬∃ (F : Finset (Fin 8)) (K : Finset (Fin 1)),
        F.card = 10 ∧ K.card ≤ 200 ∧
          IsFlowerWithKernel F (fun _ : Fin 8 => (∅ : Finset (Fin 1))) K) ∧
    -- (2) Theorem 7 terminal factor-2 round witness (k = 4, s = 1, n_t = 4):
    (let S : Fin 4 → Finset (Fin 3) := ![{0}, {0}, ∅, ∅];
      let I₀ : Finset (Fin 4) := Finset.univ;
      IsSFamily I₀ S 1 ∧ I₀.card = 4 ∧
      ∃ F0 : Finset (Fin 4),
        I₀.card ≤ 2 * F0.card ∧ F0.card = 2 ∧
        ¬∃ F : Finset (Fin 4), F ⊆ F0 ∧ F.card = 4) ∧
    -- (3) Lemma 10 single-log₂-N cutoff insufficiency on Fin 4:
    (let d : Fin 4 → ℚ := ![3 / 16, 3 / 16, 3 / 16, 7 / 16];
      (Finset.univ.sum d = 1) ∧
      (1 - Finset.univ.sum (fun x : Fin 4 => (Nat.floor (2 ^ 2 * d x) : ℚ) / 2 ^ 2) = 3 / 4) ∧
      ((3 / 4 : ℚ) > 1 / 4) ∧
      (1 - Finset.univ.sum (fun x : Fin 4 => (Nat.floor (2 ^ 4 * d x) : ℚ) / 2 ^ 4) = 0)) ∧
    -- (4) Theorem 2 Eq. (5) binomial guard k ≥ 3 witness:
    (Nat.choose 2 1 < 2 ^ (1 + 1) ∧
      Nat.choose 4 2 < 2 ^ (2 + 1) ∧
      2 ^ (3 + 1) ≤ Nat.choose 6 3) ∧
    -- (5) Theorem 2 Eq. (6) vacuity at k = 20, n = 2 ^ 100:
    (1 - (2 : ℝ) ^ (-((20 : ℝ) ^ 2) / (20 * (2 : ℝ) ^ (100 : ℕ))) -
      1 * (2 : ℝ) ^ (-(20 : ℝ) / 2) < 0) ∧
    -- (6) Corollary 13 squared binomial collision factor 1 / 16 < 1 / 4 at k = 4, m = 1:
    (let X : Finset (Fin 7) := {0, 1, 2, 3};
      let Y : Finset (Fin 7) := {0, 4, 5, 6};
      X.card = 4 ∧ Y.card = 4 ∧ (X ∩ Y).card = 1 ∧
      (((X.powersetCard 1 ×ˢ Y.powersetCard 1).filter fun p => p.1 = p.2).card : ℚ) /
        ((X.powersetCard 1 ×ˢ Y.powersetCard 1).card : ℚ) =
        ((Nat.choose 4 1 : ℚ) ^ 2)⁻¹ ∧
      (((Nat.choose 4 1 : ℚ) ^ 2)⁻¹) < (Nat.choose 4 1 : ℚ)⁻¹) ∧
    -- (7) Kernel-evaluated permutation, disjoint-pair, and equal-pair support cardinalities:
    ((permSet 3).card = 6 ∧ (disjointPairs 6 2).card = 90 ∧ (equalPairs 6 2).card = 15) := by
  have hc7 := theorem7_missing_upper_h_counterexample (fun _ : Fin 8 => (∅ : Finset (Fin 1)))
  have hf2 := theorem7_factor2_drop_round_witness
  have hp3 : (permSet 3).card = 6 := by rw [card_permSet]; decide
  have hd62 : (disjointPairs 6 2).card = 90 := by rw [card_disjointPairs]; decide
  have he62 : (equalPairs 6 2).card = 15 := by rw [card_equalPairs]; decide
  exact ⟨⟨hc7.1, hc7.2.1, hc7.2.2.2⟩,
    ⟨hf2.1, hf2.2.1, _, hf2.2.2.1, hf2.2.2.2.1, hf2.2.2.2.2⟩,
    lemma10_single_log_cutoff_insufficient_witness,
    choose_lt_two_pow_succ_below_three_witness,
    theorem2_eq6_vacuous_below_log_witness,
    corollary13_collision_square_witness,
    ⟨hp3, hd62, he62⟩⟩

/-! ## Section 3: Peano-Free Live-Anchor & Complexity-Barrier Bridge -/

/-- **Unconditional Yu–Zhan (2024) & Live Repository Anchors Bridge (Zero Peano Assumption):**
Bridges the flower-kernel, sampling-communication, and cell-probe theorems of Yu and Zhan (2024)
to the live repository anchors and Peano-free complexity barriers:
1. `ALWZSpreadDistributionCore`: maximal-violating-subset `κ`-spread link extraction
   (`spread_reduction_core`) for disjoint-petal sunflowers, paired with `Theorem 7`
   heavy-threshold iterative extraction (`yz24_theorem7_flower_small_kernel`) for `≤ h`-kernel
   flowers;
2. `GM07SuccinctCellProbeCore` (`doi:10.1016/j.tcs.2007.02.047`): `SuccinctDS` non-adaptive
   permutation space lower bound (`yz24_corollary4_gm07_nonadaptive_ds`) paired with `2`-probe
   adaptive `CellProbeTree` exact sampling (`yz24_theorem5_adaptive_two_probe_pair_alphabet`);
3. `PD06LogCellProbeLowerBoundTheorem` (`doi:10.1137/s0097539705447256`): Pǎtraşcu–Demaine dynamic
   partial sums `Ω((δ / w) * log N)` cell-probe lower bound (`pd06_dynamic_partial_sums_log_lb`) and
   matching `O(log N)` segment-tree upper bound (`segment_tree_upper_bound`);
4. `CommunicationComplexityClassesCore` (`doi:10.1007/s00037-018-0166-6`): Aho–Ullman–Yannakakis
   monochromatic rectangle-cover collapse (`aho_ullman_yannakakis_collapse` and
   `pcc_eq_npcc_inter_conpcc`) paired with distributional product-rectangle mixture decomposition
   (`twoPartySampTree_is_product_mixture`);
5. `NaturalProofsBarrier` & `GrandBarrierSynthesis`: Razborov–Rudich natural proofs barrier
   (`razborov_rudich_natural_proofs_barrier`) and choice-free constructive active-variable SAT /
   Shannon `P/poly` diagonalization (`unconditional_constructive_separations_choice_free`). -/
theorem yz24_peano_free_anchors_and_barriers_atlas :
    -- (1) ALWZ κ-spread link reduction vs. Yu–Zhan bounded-kernel flower extraction:
    (∀ {α : Type} [DecidableEq α] (F : Finset (Finset α)) (κ : ℝ),
      0 < κ → F.Nonempty →
      ∃ T : Finset α,
        (F.filter (T ⊆ ·)).Nonempty ∧
        (F.card : ℝ) ≤ ((F.filter (T ⊆ ·)).card : ℝ) * κ ^ T.card ∧
        IsSpread ((F.filter (T ⊆ ·)).image (· \ T)) κ) ∧
    -- (2) GM07 SuccinctDS non-adaptive permutation LB & 2-probe adaptive CellProbeTree UB:
    ((∀ {δ : ℝ}, 0 < δ →
        ∃ (c₁ c₂ : ℝ) (N₀ : ℕ),
          0 < c₁ ∧ 0 < c₂ ∧ 16 ≤ N₀ ∧
          ∀ (n : ℕ), N₀ ≤ n → ∀ (s ℓ : ℕ),
            (s : ℝ) ≤ c₁ * Real.logb 2 (n : ℝ) / Real.logb 2 (Real.logb 2 (n : ℝ)) →
            ∀ (ds : SuccinctDS (Equiv.Perm (Fin n)) (Fin n) (Fin n) ℓ (Fin n) s (fun π i => π i))
              (S : Fin n → Finset (Fin ℓ)),
              (∀ i : Fin n, (S i).card ≤ s) →
              (∀ (i : Fin n) (mem : Fin ℓ → Fin n), (ds.query i).probedCells mem ⊆ S i) →
              Real.logb 2 (n.factorial : ℝ) + c₂ * (n : ℝ) ^ (1 - δ) ≤
                (ℓ : ℝ) * Real.logb 2 (n : ℝ)) ∧
      (∀ {n k : ℕ} (hn : 0 < n) (hk : 0 < k),
        letI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
        letI : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
        (∀ i : Fin n, (adaptiveAtMostKTreePair n k i).HasDepthLe 2) ∧
        (FinProb.unifUniv (Fin (n + k) → Fin k × Fin n)).map
          (fun mem i => (adaptiveAtMostKTreePair n k i).eval mem) =
          atMostKDistinctDist n k hn hk)) ∧
    -- (3) PD06 dynamic partial sums Θ(log N) cell-probe lower and upper bounds:
    ((∀ {k δ w : ℕ}
        (ds : CellProbeDS (PartialSumOp (2 ^ k) (2 ^ δ)) (ZMod (2 ^ δ)) w),
        CorrectPartialSumDS ds → 3 ≤ k → 1 ≤ δ → 1 ≤ w → k ≤ 2 ^ w →
        (1 / 768 : ℝ) * ((δ : ℝ) / (w : ℝ)) * ((k - 2 : ℕ) : ℝ) ≤
          ((Finset.univ.sum fun Δ : Fin (2 ^ k) → ZMod (2 ^ δ) =>
            (totalProbes ds (bitRevOps k δ Δ) : ℝ)) /
            (Fintype.card (Fin (2 ^ k) → ZMod (2 ^ δ)) : ℝ)) /
            ((2 ^ (k + 1) : ℕ) : ℝ)) ∧
      (∀ (k δ w : ℕ) (hδw : δ ≤ w),
        CorrectPartialSumDS (segTreeDS k δ w hδw) ∧
        (∀ (idx : Fin (2 ^ k)) (delta : ZMod (2 ^ δ)) (m : Mem w),
          treeProbes ((segTreeDS k δ w hδw).prog (.update idx delta)) m = 2 * k + 2) ∧
        (∀ (idx : Fin (2 ^ k)) (m : Mem w),
          treeProbes ((segTreeDS k δ w hδw).prog (.query idx)) m ≤ k + 1))) ∧
    -- (4) Aho–Ullman–Yannakakis Boolean rectangle collapse vs. distributional product mixtures:
    ((∀ {X Y : Type} [Fintype X] [Fintype Y] {f : X → Y → Bool} {c₁ c₀ : ℕ},
        HasN1Cost f c₁ → HasN0Cost f c₀ → HasCCCost f ((c₀ + 1) * (c₁ + 2))) ∧
      (∀ (F : CommFamily), InPcc F ↔ InNPcc F ∧ InCoNPcc F) ∧
      (∀ {RA RB α β : Type} [Fintype RA] [Fintype RB] [Fintype α] [DecidableEq α]
        [Fintype β] [DecidableEq β] {c : ℕ}
        (T : TwoPartySampTree RA RB α β) (coinA : FinProb RA) (coinB : FinProb RB),
        T.depth ≤ c →
        ∃ (w : FinProb (Fin (2 ^ c))) (DX : Fin (2 ^ c) → FinProb α)
          (DY : Fin (2 ^ c) → FinProb β),
          T.outDist coinA coinB = FinProb.mix w (fun t => (DX t).prod (DY t)))) ∧
    -- (5) Razborov–Rudich natural proofs barrier & choice-free constructive separations:
    ((∀ {S invDenom : ℕ → ℕ} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
        PNP.NaturalProofsBarrier.PRFSecure F invDenom →
        ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
          ¬(PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
            PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
            PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S)) ∧
      (∀ {n : ℕ} (f : PNP.FiniteSearch.Formula n),
        PNP.WhiteBoxTableauDiagonal.satActiveVars f = PNP.FiniteSearch.sat f) ∧
      ¬PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang) :=
  ⟨fun F κ hκ hF => spread_reduction_core F κ hκ hF,
   ⟨fun hδ => yz24_corollary4_gm07_nonadaptive_ds hδ,
    fun hn hk => yz24_theorem5_adaptive_two_probe_pair_alphabet hn hk⟩,
   ⟨fun ds hcorr hk hδ hw hkw => pd06_dynamic_partial_sums_log_lb ds hcorr hk hδ hw hkw,
    fun k δ w hδw => segment_tree_upper_bound k δ w hδw⟩,
   ⟨fun h1 h0 => aho_ullman_yannakakis_collapse h1 h0,
    fun F => pcc_eq_npcc_inter_conpcc F,
    fun T cA cB hdep => twoPartySampTree_is_product_mixture T cA cB hdep⟩,
   ⟨PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier,
    unconditional_constructive_separations_choice_free.1,
    unconditional_constructive_separations_choice_free.2.1⟩⟩

/-! ## Section 4: Isolated Arithmetic-Consistency Capstone -/

/-- **Yu–Zhan (2024) & Four-Barrier Complexity Capstone
(Isolated `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`):**
Isolates the Peano arithmetic consistency assumption exclusively to this final capstone theorem,
uniting:
1. The complete Yu–Zhan (2024) sampling, flower-kernel, succinct permutation, and adaptive vs.
   non-adaptive cell-probe suite (`yz24_complete_sampling_flowers_suite`);
2. All finite witnesses certifying the published-proof repairs and exact combinatorial support
   cardinalities (`yz24_published_proof_repairs_and_combinatorial_witnesses`);
3. The live Peano-free cell-probe, sunflower-spread, and communication-complexity anchor bridges
   (`yz24_peano_free_anchors_and_barriers_atlas`);
4. The four meta-mathematical complexity barriers and their syntactic/algorithmic escape routes
   from `GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`:
   - `Peano ⊬ counterexampleWordwiseEqBstar` alongside non-extensional white-box tableau
     compilation (`compileTableauWord p₁ x m T ≠ compileTableauWord p₂ x m T` for extensionally
     equal `BinaryMachine` programs `p₁, p₂`);
   - Anti-large first-hard-table evasion of Razborov–Rudich natural proofs
     (`uniformHits (isFirstHardProp S) n = 1`);
   - Quartic `200 * T ^ 4` indirect-diagonalization tableau lower bound;
   - Williams `AlgorithmicLowerBoundHypothesis → False` algorithmic-to-circuit bridge. -/
theorem yz24_sampling_flowers_and_barrier_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    -- (1) Headline Yu–Zhan (2024) flower, disjoint-set, permutation, succinct DS, and adaptive separation:
    ((∀ {ι α : Type} [DecidableEq ι] [DecidableEq α]
        {I₀ : Finset ι} {S : ι → Finset α} {s k h : ℕ},
        0 < s → 0 < k → 2 * s ^ 2 ≤ h → h ≤ 4 * k * s ^ 3 → IsSFamily I₀ S s →
        ((8 * (k : ℝ) * (s : ℝ) ^ 4) / (h : ℝ)) ^ s * (2 * (k : ℝ)) ≤ (I₀.card : ℝ) →
        ∃ (F : Finset ι) (K : Finset α),
          F ⊆ I₀ ∧ F.card = k ∧ K.card ≤ h ∧ IsFlowerWithKernel F S K) ∧
      (∀ {n k c : ℕ},
        max (24 * Real.logb 2 (n : ℝ)) 200 ≤ (k : ℝ) →
        (h2k : 2 * k ≤ n) → c ≤ k / 3 →
        ¬HasTwoPartySampCost (disjointKSetDist n k h2k)
          (1 - (2 : ℝ) ^ (-((k : ℝ) ^ 2) / (40 * (n : ℝ)))) c) ∧
      (∀ {δ : ℝ}, 0 < δ →
        ∃ (c₁ c₂ : ℝ) (N₀ : ℕ),
          0 < c₁ ∧ 0 < c₂ ∧ 16 ≤ N₀ ∧
          ∀ (n : ℕ), N₀ ≤ n → ∀ (s ℓ : ℕ),
            (s : ℝ) ≤ c₁ * Real.logb 2 (n : ℝ) / Real.logb 2 (Real.logb 2 (n : ℝ)) →
            ∀ (ds : SuccinctDS (Equiv.Perm (Fin n)) (Fin n) (Fin n) ℓ (Fin n) s (fun π i => π i))
              (S : Fin n → Finset (Fin ℓ)),
              (∀ i : Fin n, (S i).card ≤ s) →
              (∀ (i : Fin n) (mem : Fin ℓ → Fin n), (ds.query i).probedCells mem ⊆ S i) →
              Real.logb 2 (n.factorial : ℝ) + c₂ * (n : ℝ) ^ (1 - δ) ≤
                (ℓ : ℝ) * Real.logb 2 (n : ℝ)) ∧
      ((permSet 3).card = 6 ∧ (disjointPairs 6 2).card = 90 ∧ (equalPairs 6 2).card = 15)) ∧
    -- (2) Four-barrier & escape-route synthesis (isolated Peano consistency):
    ((FFL.FirstOrder.Arithmetic.Peano ⊬
        PNP.OracleCounterexample.counterexampleWordwiseEqBstar) ∧
      (∃ p₁ p₂ : BinaryMachine.Program,
        (∀ (x : GrandBarrierSynthesis.Word) (m T : ℕ) (w : GrandBarrierSynthesis.Word),
          w.length = m →
          BinaryMachine.evaluate p₁ (x ++ w) T = BinaryMachine.evaluate p₂ (x ++ w) T) ∧
        (∀ (x : GrandBarrierSynthesis.Word) (m T : ℕ),
          SATCertificate.compileTableauWord p₁ x m T ≠
            SATCertificate.compileTableauWord p₂ x m T)) ∧
      (∀ (S : ℕ → ℕ), (∃ n₀ : ℕ, ∀ n ≥ n₀, S n + 1 ≤ 2 ^ n) →
        PNP.NaturalProofsBarrier.UsefulAgainstBitSize
          (PNP.NaturalProofsBarrier.isFirstHardProp S) S ∧
        (∀ n : ℕ, S n + 1 ≤ 2 ^ n →
          PNP.NaturalProofsBarrier.uniformHits
            (PNP.NaturalProofsBarrier.isFirstHardProp S) n = 1)) ∧
      (∀ (p : BinaryMachine.Program) (x : GrandBarrierSynthesis.Word) (m T : ℕ),
        20 * T ^ 2 ≤ (PNP.WhiteBoxTableauDiagonal.usedVars
          (SATCertificate.compileTableauFormula p x m T)).card ∧
        200 * T ^ 4 ≤ (SATCertificate.compileTableauWord p x m T).length) ∧
      (∀ {B S D_bound T_fast : ℕ → ℕ},
        PNP.EasyWitnessWilliamsBridge.AlgorithmicLowerBoundHypothesis B S D_bound T_fast →
          False)) :=
  let hw := yz24_published_proof_repairs_and_combinatorial_witnesses
  let hb := four_barrier_and_escape_route_synthesis
  ⟨⟨fun hs hk hlb hub hfam hn =>
      yz24_theorem7_flower_small_kernel hs hk hlb hub hfam hn,
    fun hk_lb h2k hc => (yz24_theorem2_disjoint_kset_sampling_lb hk_lb h2k hc).2.2,
    fun hδ => yz24_corollary4_gm07_nonadaptive_ds hδ,
    hw.2.2.2.2.2.2⟩,
   ⟨hb.1.1.2.2.2.2.2.2,
    hb.1.2,
    hb.2.1.2,
    hb.2.2.1.1,
    hb.2.2.2.1⟩⟩

end PNP.YZ24SamplingFlowersCellProbeAtlas
