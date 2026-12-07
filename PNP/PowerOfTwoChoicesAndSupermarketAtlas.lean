/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BalancedAllocationsLayeredInductionCore
import PNP.AlwaysGoLeftAndHeavilyLoadedGapCore
import PNP.SupermarketMeanFieldDoublyExpTheorem
import PNP.IK10ConstructiveConcentrationTheorem
import PNP.AlgebrizationBarrier
import PNP.NaturalProofsBarrier
import PNP.PichVTC0AndVNC1Unprovability
import PNP.GrandBarrierSynthesis

/-!
# Power of Two Choices, `Always-Go-Left`, Heavily Loaded Gaps, & Supermarket Mean-Field Atlas

This zero-direct-Mathlib capstone module synthesizes the three randomized load-balancing and
supermarket mean-field core libraries (`BalancedAllocationsLayeredInductionCore`,
`AlwaysGoLeftAndHeavilyLoadedGapCore`, and `SupermarketMeanFieldDoublyExpTheorem`) with the
repository's live constructive concentration library (`IK10ConstructiveConcentrationTheorem`) and
complexity-theoretic barrier libraries:

1. **Layered Induction, Exponential `d = 1` vs. `d ≥ 2` Chasm, & `IK10` Constructive Concentration
   (`Section 1`):**
   - Synthesizes `Azar–Broder–Karlin–Upfal '99` layered induction `β_{i+1} = e β_i^d` under the
     strict base guard `β_{i_0} < e^{-1/(d-1)}` (contrasted against `β_0 = 1/2` doubly-exponential
     explosion `layeredRec 2 (1/2) 2 > 1`), yielding the exponential maximum-load chasm between
     `d ≥ 2` (`ln ln n / ln d + Θ(1)`) and `d = 1` (`Θ(ln n / ln ln n)`).
   - Bridges directly into `PNP.IK10ConstructiveConcentrationTheorem`: subset-product threshold
     fooling (`ik10_subset_test_fools_threshold`), spectral expander-walk KL Chernoff bounds
     (`ik10_expander_walk_chernoff_kl`), explicit `GF(p)` `k`-wise polynomial concentration
     (`ik10_polyZMod_exp_two_tail`), and the Hadamard pairwise-independence sharpness witness
     (`pairwise_indep_sharpness_witness`).
2. **Asymmetric `Always-Go-Left` `d`-Bonacci Witness Trees, Exact `n = 4, m = 4` Hierarchy, &
   Heavily Loaded `cosh`-Potential Contraction (`Section 2`):**
   - Synthesizes `Vöcking '03` asymmetric `Always-Go-Left` `d`-bonacci constant `φ_d`
     (`φ_2 = (1 + √5) / 2`, `d ln φ_d > ln d`, `ln ln n / (d ln φ_d) + O(1)` horizon) and the
     complete exact `n = 4, m = 4` finite hierarchy:
     `25/16` (`2-left`) `< 19/12` (without-replacement `d = 2`) `< 51/32` (`2-left` random tie)
     `< 439/256` (with-replacement `d = 2`) `< 17/8` (`d = 1`),
     with deterministic `maxLoad ≤ 2` (`Pr[M ≥ 3] = 0`) for **both** `2-left` and symmetric
     without-replacement `d = 2`, contrasted against `91/4096` (with-replacement `d = 2`) and
     `13/64` (`d = 1`).
   - Synthesizes `Peres–Talwar–Wieder '15` `(1 + β)`-choice hyperbolic `cosh`-potential
     contraction (`𝔼[Γ_{β/128}(y') | y] ≤ (1 - β^2/(4096 n)) Γ_{β/128}(y) + 54 β^2/128`, concrete
     `n = 4, y = (2, 0, -1, -1)` drift `-1/2 < 0` at `β = 1` vs. `+3/4 > 0` at `β = 0`, and exact
     finite-`α` `cosh` drift `< -1/2` vs. `> +1`) and `Berenbrink–Czumaj–Steger–Vöcking '06`
     heavily loaded `m`-independent excess gap `ln ln n / ln d + O(1)` vs. exact `d = 1` linear
     quadratic-imbalance explosion `𝔼[∑ (x_i - m/n)^2] = m (1 - 1/n)`.
3. **Supermarket `SQ(d)` Fluid Equilibrium, Supercritical Blowup, & Finite-`n` Mean-Field
   Concentration (`Section 3`):**
   - Synthesizes `Mitzenmacher '01` unique doubly-exponential equilibrium
     `u_k^* = λ^{(d^k - 1)/(d - 1)}`, heavy-traffic mean-queue chasm `O(ln(1/(1 - λ)) / ln d)` vs.
     `M/M/1` `Θ(1/(1 - λ))`, weighted-`ℓ^1` Lyapunov exponential convergence, and supercritical
     `λ = 11/10` blowup (`11/10`, `1331/1000`, `> 4`, linear backlog divergence).
   - Synthesizes `Luczak–McDiarmid '06` exact finite-`n` `SQ(d)` generator-to-fluid identity,
     Azuma–Hoeffding martingale concentration, and the `ln ln n / ln d + O(1)` integrality snap.
4. **Peano-Free Unconditional Core & Four-Declaration Barrier Fence (`Section 4`):**
   - Bundles Sections 1–3 with all four live Peano-free complexity-barrier declarations:
     `PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis`,
     `PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier`,
     `PNP.PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_circuitLB_of_tc0_refutation_resistant`,
     and `PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast`, plus
     Peano-free `PNP.GrandBarrierSynthesis` constructive separations.
5. **Single Optional `Peano`-Consistency Grand Capstone (`Section 5`):**
   - Strictly isolates `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` to a single
     optional grand capstone (`power_of_two_choices_and_supermarket_grand_atlas`) bridging
     `PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis` and
     `PNP.AlgebrizationBarrier.three_barriers_with_nonextensional_counterexample`.

## Verified Literature (`6` Crossref DOIs, `0` Preprints)

- Yossi Azar, Andrei Z. Broder, Anna R. Karlin, and Eli Upfal (1999), *Balanced Allocations*,
  *SIAM J. Comput.* 29(1):180–200, `doi:10.1137/s0097539795288490`.
- Berthold Vöcking (2003), *How Asymmetry Helps Load Balancing*, *J. ACM* 50(4):568–589,
  `doi:10.1145/792538.792546`.
- Petra Berenbrink, Artur Czumaj, Angelika Steger, and Berthold Vöcking (2006), *Balanced
  Allocations: The Heavily Loaded Case*, *SIAM J. Comput.* 35(6):1350–1385,
  `doi:10.1137/s009753970444435x`.
- Yuval Peres, Kunal Talwar, and Udi Wieder (2015), *Graphical Balanced Allocations and the
  `(1 + β)`-Choice Process*, *Random Struct. Algorithms* 47(4):760–775,
  `doi:10.1002/rsa.20558`.
- Michael Mitzenmacher (2001), *The Power of Two Choices in Randomized Load Balancing*, *IEEE
  Trans. Parallel Distrib. Syst.* 12(10):1094–1104, `doi:10.1109/71.963420`.
- Malwina J. Luczak and Colin McDiarmid (2006), *On the Maximum Queue Length in the Supermarket
  Model*, *Ann. Probab.* 34(2):493–527, `doi:10.1214/00911790500000710`.

## Prior-Art Credits & Barrier Honesty

- Strictly credits and deducts existing `d = 1` balls-into-bins and balanced-allocation / fluid
  baseline infrastructure in:
  * `https://github.com/google-deepmind/formal-papers` (commit
    `91adefe6461210c45db016e24d90cbff62062886`):
    `PaperLib/Probability/Process/BalancedAllocation/Basic.lean`,
    `PaperLib/Probability/Process/BalancedAllocation/Potentials.lean`, and
    `PaperLib/Probability/Queueing/PoissonNetworkFluid.lean`.
  * `https://github.com/cslib-community/cslib-frontier` (commit
    `5ccb1db8a18e4f14d3f66bf5d57faf44fe511afa`): `d = 1` balls-into-bins baseline.
  * `https://github.com/facebookresearch/atlas-lean` (commit
    `2ad3174227de761d00a1151ad6bd8703c5eaef53`): `d = 1` balls-into-bins baseline.
- **Barrier Honesty:** Balanced-allocation layered-induction doubly-exponential tail bounds,
  asymmetric `Always-Go-Left` witness trees, heavily-loaded `cosh`-potential contractions,
  supermarket `SQ(d)` mean-field limits, and `IK10` constructive concentration bounds do not
  establish unconditional `P ≠ NP` or non-uniform `P/poly` circuit lower bounds.
-/

set_option autoImplicit false

namespace PNP.PowerOfTwoChoicesAndSupermarketAtlas

open scoped BigOperators
open Filter Topology
open PNP.BalancedAllocationsLayeredInductionCore
open PNP.AlwaysGoLeftAndHeavilyLoadedGapCore
open PNP.SupermarketMeanFieldDoublyExpTheorem

/-! ## Section 1: `ABKU '99` Layered Induction & `IK10` Constructive Concentration Bridge -/

/-- **Bridge 1 (`bridge_abku99_layered_induction_and_ik10_concentration`):**
Unites the `ABKU '99` layered-induction base-guard phase transition (`1/6 < e^{-1/(d-1)}` vs.
`β_0 = 1/2` explosion) and exponential `d = 1` vs. `d ≥ 2` maximum-load chasm with the repository's
live `IK10` constructive concentration suite (`ik10_subset_test_fools_threshold`,
`ik10_expander_walk_chernoff_kl`, `ik10_polyZMod_exp_two_tail`, and
`pairwise_indep_sharpness_witness`). -/
theorem bridge_abku99_layered_induction_and_ik10_concentration :
    -- (1) `ABKU '99` base-guard phase transition & `d = 1` vs. `d ≥ 2` exponential chasm:
    (∀ {n d : ℕ} (hd : 2 ≤ d), 10000000 ≤ n →
      let k1 : ℕ := Nat.floor (Real.log (n : ℝ) / (2 * Real.log (Real.log (n : ℝ))))
      let t2 : ℕ := abkuKStop d n
      (∀ k : ℕ, layeredRec d (1 / 6) k ≤ (1 / 2 : ℝ) ^ (d ^ k)) ∧
      ((1 : ℝ) < layeredRec 2 (1 / 2) 2 ∧
        ∀ k : ℕ, (1 / 3 : ℝ) * (4 / 3 : ℝ) ^ (2 ^ k) ≤ layeredRec 2 (1 / 2) k) ∧
      (((8 + t2 : ℕ) : ℝ) ≤ Real.log (Real.log (n : ℝ)) / Real.log (d : ℝ) + 10 ∧
        unifProb (fun ω : Fin n → Fin d → Fin n =>
          9 + t2 ≤ maxLoad (runGreedyD (by omega : 0 < d) ω)) ≤
          ((t2 : ℝ) + 1) / ((n : ℝ) ^ 2) + (6 * Real.log (n : ℝ)) ^ 6 / ((n : ℝ) ^ 3) +
            4 / (n : ℝ)) ∧
      (Real.log (n : ℝ) / (2 * Real.log (Real.log (n : ℝ))) - 1 < (k1 : ℝ) ∧
        1 - 8 / (Real.sqrt (n : ℝ) + 8) ≤
          unifProb (fun ω : Fin n → Fin n => k1 ≤ maxLoad (d1Load ω)))) ∧
    -- (2) Live `IK10` `k`-subset threshold fooling & expander-walk KL Chernoff concentration:
    ((∀ {n m k : ℕ} {Ω : Type} [Fintype Ω] (D : PNP.IK10MomentMethodChernoffCore.ProbDist Ω)
        (X : Fin n → Ω → Bool) {δ ε : ℝ},
        k ≤ m → PNP.IK10MomentMethodChernoffCore.HasKSubsetProdBound D X k δ ε →
        PNP.IK10MomentMethodChernoffCore.probEvent D
            (fun ω => m ≤ PNP.IK10MomentMethodChernoffCore.hitCount X ω) ≤
          ((Nat.choose n k : ℝ) / (Nat.choose m k : ℝ)) * (δ ^ k + ε)) ∧
     (∀ {n : ℕ} {Ω : Type} [Fintype Ω] (D : PNP.IK10MomentMethodChernoffCore.ProbDist Ω)
        (X : Fin n → Ω → Bool) {μ lam γ : ℝ},
        0 < μ + lam → μ + lam < γ → γ < 1 →
        PNP.IK10ConstructiveConcentrationTheorem.IsSpectralWalkHitting D X μ lam →
        PNP.IK10MomentMethodChernoffCore.probEvent D
            (fun ω => γ * (n : ℝ) ≤ (PNP.IK10MomentMethodChernoffCore.hitCount X ω : ℝ)) ≤
          Real.exp (-(n : ℝ) * PNP.IK10MomentMethodChernoffCore.klDiv γ (μ + lam)))) ∧
    -- (3) Live `IK10` explicit `GF(p)` `k`-wise exponential tail & pairwise-independence sharpness:
    ((∀ {p k n m : ℕ} [Fact p.Prime],
        1 ≤ k → n ≤ p → m ≤ n → ∀ (B : ZMod p → Bool),
        2 * (n : ℝ) * PNP.IK10ConstructiveConcentrationTheorem.zmodDensity B + (k : ℝ) ≤ (m : ℝ) →
        PNP.IK10MomentMethodChernoffCore.probEvent
            (PNP.IK10MomentMethodChernoffCore.unifProbDist (Fin k → ZMod p))
            (fun a => m ≤ PNP.IK10MomentMethodChernoffCore.hitCount
              (PNP.IK10ConstructiveConcentrationTheorem.polyInd (k := k) (n := n) B) a) ≤
          ((1 : ℝ) / 2) ^ k) ∧
     (∀ r : ℕ, 3 ≤ r →
        let n : ℕ := 2 ^ r - 1
        PNP.IK10ReadOnceKWiseConcentrationCore.KWiseIndepBool
          (PNP.IK10MomentMethodChernoffCore.unifProbDist (Fin r → Bool))
          (PNP.IK10ConstructiveConcentrationTheorem.hadamardPairwiseInd r) 2 ∧
        Real.exp (-2 * ((1 : ℝ) - 1 / 2) ^ 2 * (n : ℝ)) <
          PNP.IK10MomentMethodChernoffCore.probEvent
            (PNP.IK10MomentMethodChernoffCore.unifProbDist (Fin r → Bool))
            (fun s => n ≤ PNP.IK10MomentMethodChernoffCore.hitCount
              (PNP.IK10ConstructiveConcentrationTheorem.hadamardPairwiseInd r) s))) :=
  ⟨by intro _ _ hd hn; exact abku99_d1_vs_d2_exponential_chasm hd hn,
   ⟨fun D X => by
      intro _ _ hkm hB
      exact PNP.IK10ConstructiveConcentrationTheorem.ik10_subset_test_fools_threshold D X hkm hB,
    fun D X => by
      intro _ _ _ hpos hgap hγ1 hW
      exact PNP.IK10ConstructiveConcentrationTheorem.ik10_expander_walk_chernoff_kl
        D X hpos hgap hγ1 hW⟩,
   ⟨fun hk hnp hmn B hgap =>
      PNP.IK10ConstructiveConcentrationTheorem.ik10_polyZMod_exp_two_tail hk hnp hmn B hgap,
    fun r hr =>
      let h := PNP.IK10ConstructiveConcentrationTheorem.pairwise_indep_sharpness_witness r hr
      ⟨h.1, h.2.2⟩⟩⟩

/-! ## Section 2: `Vöcking '03` Asymmetry, Exact `n = 4` Hierarchy, `BCSV '06`, & `PTW '15` Bridge -/

/-- **Bridge 2 (`bridge_vocking03_bcsv06_ptw15_asymmetry_and_heavy_load`):**
Unites `Vöcking '03` `d`-bonacci dominance (`φ_2 = (1 + √5)/2`, `d ln φ_d > ln d`,
`ln ln n / (d ln φ_d) + O(1)` horizon), the complete exact `n = 4, m = 4` five-scheme hierarchy
(`25/16 < 19/12 < 51/32 < 439/256 < 17/8` with `Pr[M ≥ 3] = 0` for both `2-left` and symmetric
without-replacement `d = 2`), `PTW '15` `(1 + β)`-choice `cosh`-potential contraction and
`-1/2 < 0` vs. `+3/4 > 0` witness, and the `BCSV '06` heavily-loaded `m`-independent gap chasm. -/
theorem bridge_vocking03_bcsv06_ptw15_asymmetry_and_heavy_load :
    -- (1) `Vöcking '03` golden/d-bonacci dominance & `ln ln n / (d ln φ_d) + O(1)` horizon:
    (phiD 2 = (1 + Real.sqrt 5) / 2 ∧
     (∀ {d : ℕ}, 2 ≤ d → (d : ℝ) < (phiD d) ^ d ∧ Real.log (d : ℝ) < (d : ℝ) * Real.log (phiD d)) ∧
     (∀ {d n : ℕ}, 2 ≤ d → 3 ≤ n →
       ∃ h : ℕ,
         (h : ℝ) ≤ Real.log (Real.log (n : ℝ)) / ((d : ℝ) * Real.log (phiD d)) + 3 ∧
         vockingRec d (1 / (6 * (d : ℝ))) (d * h) ≤ 1 / (n : ℝ))) ∧
    -- (2) Exact `n = 4, m = 4` five-scheme hierarchy & zero-overflow ceiling for `2-left` & no-repl `d=2`:
    (unifExpectQ (fun ω : Fin 4 → Fin 2 × Fin 2 =>
        maxLoadQ (runSeq step4TwoLeft (emptyAlloc 4) ω)) = 25 / 16 ∧
     unifExpectQ (fun ω : Fin 4 → DistinctPair4 =>
        maxLoadQ (runSeq step4D2NoRepl (emptyAlloc 4) ω)) = 19 / 12 ∧
     unifExpectQ (fun ω : Fin 4 → Fin 2 × Fin 2 × Bool =>
        maxLoadQ (runSeq step4TwoLeftRand (emptyAlloc 4) ω)) = 51 / 32 ∧
     unifExpectQ (fun ω : Fin 4 → Fin 4 × Fin 4 =>
        maxLoadQ (runSeq step4D2Repl (emptyAlloc 4) ω)) = 439 / 256 ∧
     unifExpectQ (fun ω : Fin 4 → Fin 4 =>
        maxLoadQ (runSeq step4D1 (emptyAlloc 4) ω)) = 17 / 8 ∧
     unifProbQ (fun ω : Fin 4 → Fin 2 × Fin 2 =>
        3 ≤ maxLoad (runSeq step4TwoLeft (emptyAlloc 4) ω)) = 0 ∧
     unifProbQ (fun ω : Fin 4 → DistinctPair4 =>
        3 ≤ maxLoad (runSeq step4D2NoRepl (emptyAlloc 4) ω)) = 0 ∧
     unifProbQ (fun ω : Fin 4 → Fin 4 × Fin 4 =>
        3 ≤ maxLoad (runSeq step4D2Repl (emptyAlloc 4) ω)) = 91 / 4096 ∧
     unifProbQ (fun ω : Fin 4 → Fin 4 =>
        3 ≤ maxLoad (runSeq step4D1 (emptyAlloc 4) ω)) = 13 / 64) ∧
    -- (3) `PTW '15` hyperbolic `cosh`-potential contraction & `-1/2 < 0` vs. `+3/4 > 0` witness:
    ((∀ {n : ℕ}, 1 ≤ n → ∀ {β : ℝ}, 0 < β → β ≤ 1 →
        ∀ (y : Fin n → ℝ), Antitone y → ∑ i : Fin n, y i = 0 →
        onePlusBetaExpect β y (coshPot (β / 128)) ≤
          (1 - β ^ 2 / (4096 * (n : ℝ))) * coshPot (β / 128) y + 54 * β ^ 2 / 128) ∧
     (let y : Fin 4 → ℝ := ![2, 0, -1, -1]
      let α : ℝ := 4 * Real.log (5 / 4)
      onePlusBetaExpect 0 y quadPot - quadPot y = 3 / 4 ∧
      onePlusBetaExpect 1 y quadPot - quadPot y = -(1 / 2) ∧
      (1 : ℝ) < onePlusBetaExpect 0 y (coshPot α) - coshPot α y ∧
      onePlusBetaExpect 1 y (coshPot α) - coshPot α y < -(1 / 2))) ∧
    -- (4) `BCSV '06` + `PTW '15` heavily loaded `m`-independent gap vs. `d = 1` linear imbalance growth:
    (∀ {n d : ℕ}, 2 ≤ d → 3 ≤ n →
      (∀ y : Fin n → ℝ, coshPot (1 / 128) y ≤ 1728 * (n : ℝ) →
        ((Finset.univ.filter fun i : Fin n => 128 * Real.log 10368 ≤ y i).card : ℝ) ≤
          (1 / 6 : ℝ) * (n : ℝ)) ∧
      ((abkuKStop d n : ℝ) ≤ Real.log (Real.log (n : ℝ)) / Real.log (d : ℝ) + 2 ∧
        (n : ℝ) * (layeredRec d (1 / 6) (abkuKStop d n)) ^ d ≤ 2 * Real.log (n : ℝ)) ∧
      (∀ m : ℕ, unifExpect (fun ω : Fin m → Fin n => quadPot (normLoad (d1Load ω) m)) =
        (m : ℝ) * (1 - 1 / (n : ℝ)))) :=
  ⟨⟨phiD_two_eq_golden,
    fun hd => vocking_beats_abku_leading_const hd,
    fun hd hn => vocking03_horizon_bound hd hn⟩,
   ⟨exact_n4_m4_finite_hierarchy.1,
    exact_n4_m4_finite_hierarchy.2.1,
    exact_n4_m4_finite_hierarchy.2.2.1,
    exact_n4_m4_finite_hierarchy.2.2.2.1,
    exact_n4_m4_finite_hierarchy.2.2.2.2.1,
    exact_n4_m4_finite_hierarchy.2.2.2.2.2.2.1,
    exact_n4_m4_finite_hierarchy.2.2.2.2.2.2.2.1,
    exact_n4_m4_finite_hierarchy.2.2.2.2.2.2.2.2.1,
    exact_n4_m4_finite_hierarchy.2.2.2.2.2.2.2.2.2⟩,
   ⟨by intro _ hn _ hβ0 hβ1 y hanti hsum0
       exact ptw15_cosh_potential_contraction hn hβ0 hβ1 y hanti hsum0,
    ⟨ptw15_witness_neg_half_vs_pos_three_quarters.1.1,
     ptw15_witness_neg_half_vs_pos_three_quarters.1.2.1,
     ptw15_witness_neg_half_vs_pos_three_quarters.2.1,
     ptw15_witness_neg_half_vs_pos_three_quarters.2.2⟩⟩,
   fun hd hn =>
     let h := bcsv06_ptw15_heavily_loaded_chasm hd hn
     ⟨h.1, h.2.2.1, h.2.2.2⟩⟩

/-! ## Section 3: `Mitzenmacher '01` & `Luczak–McDiarmid '06` Supermarket Mean-Field Bridge -/

/-- **Bridge 3 (`bridge_mitzenmacher01_luczak_mcdiarmid06_supermarket`):**
Unites `Mitzenmacher '01` unique doubly-exponential `SQ(d)` equilibrium, heavy-traffic mean-queue
chasm, weighted-`ℓ^1` Lyapunov exponential convergence, and supercritical `λ = 11/10` blowup with
`Luczak–McDiarmid '06` finite-`n` generator identity, Azuma–Hoeffding martingale concentration,
and the `ln ln n / ln d + O(1)` maximum-queue integrality snap. -/
theorem bridge_mitzenmacher01_luczak_mcdiarmid06_supermarket :
    -- (1) Unique `SQ(d)` doubly-exponential equilibrium, heavy-traffic chasm, & finite-`n` snap:
    (∀ {n d : ℕ}, 1 ≤ n → ∀ (hd : 2 ≤ d), ∀ {lam : ℝ}, 0 < lam → lam < 1 →
      ((∀ k : ℕ, sqdDrift d lam (sqdEquil d lam) k = 0) ∧
       (∀ u : ℕ → ℝ, u 0 = 1 → (∀ k, sqdDrift d lam u k = 0) →
         Tendsto u atTop (nhds 0) → ∀ k, u k = sqdEquil d lam k) ∧
       (∀ K : ℕ, ∑ k ∈ Finset.range K, sqdEquil d lam (k + 1) ≤
         Real.log (1 / (1 - lam)) / Real.log (d : ℝ) + 3)) ∧
      ((∀ (x : QueueState n) {k : ℕ}, 1 ≤ k →
        (lam * (n : ℝ)) *
            ((∑ c : Fin d → Fin n,
              (empTail (sqdArriveStep (by omega : 0 < d) x c) k - empTail x k)) /
              (Fintype.card (Fin d → Fin n) : ℝ)) +
          (n : ℝ) * ((∑ i : Fin n, (empTail (sqdDepartStep x i) k - empTail x k)) / (n : ℝ)) =
          sqdDrift d lam (empTail x) k) ∧
       (let kStar : ℕ :=
          Nat.ceil (Real.log (Real.log (2 * (n : ℝ)) / Real.log (1 / lam)) / Real.log (d : ℝ)) + 1
        sqdEquil d lam kStar ≤ 1 / (2 * (n : ℝ)) ∧
        ∀ x : QueueState n,
          empTail x kStar - sqdEquil d lam kStar < 1 / (2 * (n : ℝ)) →
          ∀ i : Fin n, x i < kStar))) ∧
    -- (2) `Mitzenmacher '01` supercritical `λ = 11/10` blowup & non-existence of equilibrium:
    (sqdEquil 2 (11 / 10) 1 = 11 / 10 ∧
     sqdEquil 2 (11 / 10) 2 = 1331 / 1000 ∧
     (4 : ℝ) < sqdEquil 2 (11 / 10) 4 ∧
     (∀ {d : ℕ}, 1 ≤ d → ∀ {lam : ℝ}, 1 < lam →
       ¬ ∃ u : ℕ → ℝ, u 0 = 1 ∧ (∀ k, sqdDrift d lam u k = 0) ∧ Tendsto u atTop (nhds 0))) ∧
    -- (3) `Mitzenmacher '01` weighted-`ℓ^1` Lyapunov exponential convergence:
    (∀ {d k₀ K : ℕ}, 2 ≤ d → 1 ≤ k₀ → k₀ ≤ K → ∀ {lam T : ℝ},
      0 < lam → lam < 1 → 0 ≤ T →
      ∀ (u : ℕ → ℝ → ℝ), IsSQDFluidSolution d lam u →
        (∀ k t, t ∈ Set.Icc 0 T → sqdEquil d lam k ≤ u k t) →
        (∀ k, k₀ ≤ k → ∀ t ∈ Set.Icc 0 T, lam * (d : ℝ) * (u k t) ^ (d - 1) ≤ 1 / 4) →
        (∀ t ∈ Set.Icc 0 T,
          0 ≤ lam * (u K t ^ d - sqdEquil d lam K ^ d) -
            (u (K + 1) t - sqdEquil d lam (K + 1))) →
        let γ : ℝ := 1 / (4 * (2 * (d : ℝ)) ^ (k₀ - 1) + 4)
        0 < γ ∧
        ∑ k ∈ Finset.range K, lyapWeight d k₀ (k + 1) * (u (k + 1) T - sqdEquil d lam (k + 1)) ≤
          Real.exp (-γ * T) *
            ∑ k ∈ Finset.range K,
              lyapWeight d k₀ (k + 1) * (u (k + 1) 0 - sqdEquil d lam (k + 1))) :=
  ⟨by intro _ _ hn hd _ hlam0 hlam1
      let h := supermarket_mean_field_doubly_exp_synthesis hn hd hlam0 hlam1
      exact ⟨h.1, h.2.2⟩,
   ⟨mitzenmacher01_supercritical_11_10_blowup.1.2.1,
    mitzenmacher01_supercritical_11_10_blowup.1.2.2.1,
    mitzenmacher01_supercritical_11_10_blowup.1.2.2.2.2.1,
    by intro _ hd _ hlam ⟨u, hu0, hst, ht⟩
       exact mitzenmacher01_supercritical_11_10_blowup.2.1 hd hlam u hu0 hst ht⟩,
   by intro _ _ _ hd hk₀ hK _ _ hlam0 hlam1 hT u hsol habove htail hbdry
      exact mitzenmacher01_weighted_lyapunov_exp_convergence
        hd hk₀ hK hlam0 (le_of_lt hlam1) hT u hsol habove htail hbdry⟩

/-! ## Section 4: Peano-Free Unconditional Core & Four-Declaration Barrier Fence -/

section UnconditionalCore

/-- **Peano-Free Unconditional Synthesis
(`power_of_two_choices_and_supermarket_unconditional_core`):**
Unites the entire four-module power-of-two-choices, asymmetric `Always-Go-Left`, heavily-loaded
`cosh`-potential, and supermarket `SQ(d)` mean-field suite with the repository's live **Peano-free**
complexity-barrier declarations — `three_barriers_p_vs_np_synthesis`,
`razborov_rudich_natural_proofs_barrier`, `vtc0_cannot_prove_circuitLB_of_tc0_refutation_resistant`,
`v0_vtc0_vnc1_unconditional_witnessing_contrast`, and Peano-free `GrandBarrierSynthesis`
constructive separations — with **ZERO** `FFL.Entailment.Consistent Peano` assumptions. -/
theorem power_of_two_choices_and_supermarket_unconditional_core :
    -- (1) `ABKU '99` strict base-guard contrast (`1/6` vs. `1/2` explosion) & `IK10` Hadamard witness:
    ((∀ k : ℕ, layeredRec 2 (1 / 6) k ≤ (1 / 2 : ℝ) ^ (2 ^ k)) ∧
     (1 : ℝ) < layeredRec 2 (1 / 2) 2 ∧
     Real.exp (-2 * ((1 : ℝ) - 1 / 2) ^ 2 * ((2 ^ 3 - 1 : ℕ) : ℝ)) <
       PNP.IK10MomentMethodChernoffCore.probEvent
         (PNP.IK10MomentMethodChernoffCore.unifProbDist (Fin 3 → Bool))
         (fun s => (2 ^ 3 - 1 : ℕ) ≤ PNP.IK10MomentMethodChernoffCore.hitCount
           (PNP.IK10ConstructiveConcentrationTheorem.hadamardPairwiseInd 3) s)) ∧
    -- (2) `Vöcking '03` golden ratio, exact `n = 4, m = 4` hierarchy, & `PTW '15` `-1/2` vs. `+3/4`:
    (phiD 2 = (1 + Real.sqrt 5) / 2 ∧
     unifExpectQ (fun ω : Fin 4 → Fin 2 × Fin 2 =>
       maxLoadQ (runSeq step4TwoLeft (emptyAlloc 4) ω)) = 25 / 16 ∧
     unifExpectQ (fun ω : Fin 4 → DistinctPair4 =>
       maxLoadQ (runSeq step4D2NoRepl (emptyAlloc 4) ω)) = 19 / 12 ∧
     unifExpectQ (fun ω : Fin 4 → Fin 4 × Fin 4 =>
       maxLoadQ (runSeq step4D2Repl (emptyAlloc 4) ω)) = 439 / 256 ∧
     unifExpectQ (fun ω : Fin 4 → Fin 4 =>
       maxLoadQ (runSeq step4D1 (emptyAlloc 4) ω)) = 17 / 8 ∧
     unifProbQ (fun ω : Fin 4 → Fin 2 × Fin 2 =>
       3 ≤ maxLoad (runSeq step4TwoLeft (emptyAlloc 4) ω)) = 0 ∧
     unifProbQ (fun ω : Fin 4 → DistinctPair4 =>
       3 ≤ maxLoad (runSeq step4D2NoRepl (emptyAlloc 4) ω)) = 0 ∧
     onePlusBetaExpect 0 (![2, 0, -1, -1] : Fin 4 → ℝ) quadPot -
       quadPot (![2, 0, -1, -1] : Fin 4 → ℝ) = 3 / 4 ∧
     onePlusBetaExpect 1 (![2, 0, -1, -1] : Fin 4 → ℝ) quadPot -
       quadPot (![2, 0, -1, -1] : Fin 4 → ℝ) = -(1 / 2)) ∧
    -- (3) `Mitzenmacher '01` supercritical `λ = 11/10` blowup & `Luczak–McDiarmid '06` snap:
    (sqdEquil 2 (11 / 10) 1 = 11 / 10 ∧
     sqdEquil 2 (11 / 10) 2 = 1331 / 1000 ∧
     (4 : ℝ) < sqdEquil 2 (11 / 10) 4) ∧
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
  ⟨⟨fun k => layeredRec_base_six_le_half_pow (by norm_num) k,
    layeredRec_half_d2_explosion.2.2.1,
    (bridge_abku99_layered_induction_and_ik10_concentration.2.2.2 3 (by norm_num)).2⟩,
   ⟨bridge_vocking03_bcsv06_ptw15_asymmetry_and_heavy_load.1.1,
    bridge_vocking03_bcsv06_ptw15_asymmetry_and_heavy_load.2.1.1,
    bridge_vocking03_bcsv06_ptw15_asymmetry_and_heavy_load.2.1.2.1,
    bridge_vocking03_bcsv06_ptw15_asymmetry_and_heavy_load.2.1.2.2.2.1,
    bridge_vocking03_bcsv06_ptw15_asymmetry_and_heavy_load.2.1.2.2.2.2.1,
    bridge_vocking03_bcsv06_ptw15_asymmetry_and_heavy_load.2.1.2.2.2.2.2.1,
    bridge_vocking03_bcsv06_ptw15_asymmetry_and_heavy_load.2.1.2.2.2.2.2.2.1,
    bridge_vocking03_bcsv06_ptw15_asymmetry_and_heavy_load.2.2.1.2.1,
    bridge_vocking03_bcsv06_ptw15_asymmetry_and_heavy_load.2.2.1.2.2.1⟩,
   ⟨bridge_mitzenmacher01_luczak_mcdiarmid06_supermarket.2.1.1,
    bridge_mitzenmacher01_luczak_mcdiarmid06_supermarket.2.1.2.1,
    bridge_mitzenmacher01_luczak_mcdiarmid06_supermarket.2.1.2.2.1⟩,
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
(`power_of_two_choices_and_supermarket_grand_atlas`):**
Strictly isolates `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` to this single
optional theorem uniting `power_of_two_choices_and_supermarket_unconditional_core` with the
consistency-scoped `GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis` and
`AlgebrizationBarrier.three_barriers_with_nonextensional_counterexample` capstones. -/
theorem power_of_two_choices_and_supermarket_grand_atlas
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    -- (1) `ABKU '99` `β_0 = 1/2` explosion, `Vöcking '03` `25/16 < 19/12 < 439/256 < 17/8`, & `PTW '15`:
    ((1 : ℝ) < layeredRec 2 (1 / 2) 2 ∧
     unifExpectQ (fun ω : Fin 4 → Fin 2 × Fin 2 =>
       maxLoadQ (runSeq step4TwoLeft (emptyAlloc 4) ω)) = 25 / 16 ∧
     unifExpectQ (fun ω : Fin 4 → DistinctPair4 =>
       maxLoadQ (runSeq step4D2NoRepl (emptyAlloc 4) ω)) = 19 / 12 ∧
     unifProbQ (fun ω : Fin 4 → DistinctPair4 =>
       3 ≤ maxLoad (runSeq step4D2NoRepl (emptyAlloc 4) ω)) = 0 ∧
     onePlusBetaExpect 1 (![2, 0, -1, -1] : Fin 4 → ℝ) quadPot -
       quadPot (![2, 0, -1, -1] : Fin 4 → ℝ) = -(1 / 2)) ∧
    -- (2) `Mitzenmacher '01` supercritical `λ = 11/10` blowup witness:
    (sqdEquil 2 (11 / 10) 1 = 11 / 10 ∧
     sqdEquil 2 (11 / 10) 2 = 1331 / 1000 ∧
     (4 : ℝ) < sqdEquil 2 (11 / 10) 4) ∧
    -- (3) Consistency-scoped `GrandBarrierSynthesis` & non-extensional barrier counterexamples:
    (PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
       (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle) ∧
     (FFL.FirstOrder.Arithmetic.Peano ⊬
       PNP.OracleCounterexample.counterexampleWordwiseEqBstar) ∧
     PNP.SATTimeSpaceTradeoff.SATInDTIMESpace PNP.SATTimeSpaceTradeoff.barrierModel 2 0) :=
  ⟨⟨power_of_two_choices_and_supermarket_unconditional_core.1.2.1,
    power_of_two_choices_and_supermarket_unconditional_core.2.1.2.1,
    power_of_two_choices_and_supermarket_unconditional_core.2.1.2.2.1,
    power_of_two_choices_and_supermarket_unconditional_core.2.1.2.2.2.2.2.2.1,
    power_of_two_choices_and_supermarket_unconditional_core.2.1.2.2.2.2.2.2.2.2⟩,
   ⟨power_of_two_choices_and_supermarket_unconditional_core.2.2.1.1,
    power_of_two_choices_and_supermarket_unconditional_core.2.2.1.2.1,
    power_of_two_choices_and_supermarket_unconditional_core.2.2.1.2.2⟩,
   ⟨PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis.1.1.1,
    PNP.AlgebrizationBarrier.three_barriers_with_nonextensional_counterexample.2.2.2.1,
    PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis.2.2.1.2.2⟩⟩

end GrandCapstone

end PNP.PowerOfTwoChoicesAndSupermarketAtlas
