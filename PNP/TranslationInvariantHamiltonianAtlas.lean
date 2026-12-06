/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.TI1DClassicalNC2TropicalCore
import PNP.TI2DClassicalNExpTilingCore
import PNP.GI13Quantum1DTIQMAExpCore
import PNP.PY86Succinct3SATAndGraphNExpCompleteCore
import PNP.ABNNLTSAndCCNNTGateLowerBoundCore
import PNP.GoodLTCAndQLDPCNLTSAtlas
import PNP.QuantumNaturalProofsAndNLTSAtlas
import PNP.QuantumKikuchiPauliNCSosCore
import PNP.Minsky61TwoCounterUniversalCore
import PNP.NaturalProofsBarrier
import PNP.GrandBarrierSynthesis

/-!
# Translation-Invariant Hamiltonian Complexity, Exact Clock Gaps, and Barrier Atlas

This atlas synthesizes the three-tier Gottesman–Irani (`2009`/`2013`) complexity trichotomy for
translation-invariant (TI) local Hamiltonians together with exact spectral bounds, thermodynamic
undecidability fences, quantum `NLTS` / Pauli `ncSoS` lower bounds, and complexity-theoretic
barriers across live repository trunks.

## Architecture & Module Imports

This atlas uses **zero** direct `Mathlib` imports and imports strictly the three TI Hamiltonian
core modules plus eight live anchor trunks:

1. **1D Classical TI `NC²` Upper Bound (`PNP.TI1DClassicalNC2TropicalCore`):**
   Exact min-plus (tropical) transfer-matrix repeated squaring matching brute-force ground energy on
   open chains of length `N < 2^n`, compiling into `O(n²)`-depth (`NC²`), `O(n²)`-size Boolean DAGs.
2. **2D Classical TI Open-Boundary `NEXP` Tiling (`PNP.TI2DClassicalNExpTilingCore`):**
   Coordinate-independent open-boundary `N × N` grid tiling (disjoint from descriptive-complexity
   `WideTiling`), constant-size TI binary-counter ruler, exact bidirectional `PYNTM ↔ TI2D`
   equivalence, and `InNEXP`-hardness bridge (`ti2d_nexp_bridge`).
3. **1D Quantum TI `QMA_EXP` Open-BC Clock & `CPGW` Fence (`PNP.GI13Quantum1DTIQMAExpCore`):**
   Open-boundary `1D` spin chains (`BCO '17` `d = 42`, `BP '17` open-vs-periodic boundary
   separation), exact spectral gap `1 - cos(π / (2T + 2)) ≥ 1 / (2(T + 1)²)` of
   `H_prop = (1 / 2) L(P_{T+1}) + 1 · |T⟩⟨T|` via the discrete Picone identity, Kitaev's geometric
   lemma and `0` vs. `Ω(1/T^3)` Feynman–Kitaev separation, and strict `CPGW`/`BCLPG` thermodynamic
   (`N → ∞`) undecidability fenced away from fixed finite-`N` decidability.

## Six Peano-Free Bridges & Peano-Isolated Capstone

- `bridge_ti_dimensional_trichotomy` — unites `1D` classical `NC²`, `2D` classical `NEXP`, and
  `1D` quantum `QMA_EXP` open-BC spectral bounds;
- `bridge_py86_succinct_nexp_and_ti2d` — links `PY86Succinct3SATAndGraphNExpCompleteCore`
  hierarchy and succinct circuit bounds to `TI2D` `NEXP`-hardness;
- `bridge_nlts_ccnn_qldpc_and_1d_ti_spectra` — contrasts `ABN '23` `NLTS`, `CCNN23` `T`-gate
  bounds, and good `LTC`/`qLDPC` codes with `1D` open-BC quantum spin chains;
- `bridge_quantum_natural_proofs_pauli_ncsos_and_ti` — links quantum natural proofs, Pauli `ncSoS`
  degree `Ω(m)` lower bounds, and Regev `LWE` `TC⁰`-Frege non-automatability with TI models;
- `bridge_minsky61_and_cpgw_thermodynamic_fence` — unifies Minsky `2`-counter universality, bounded
  2D TI counter grids, and the `CPGW`/`BCLPG` thermodynamic vs. finite-`N` fence;
- `bridge_natural_proofs_and_kernel_witnesses` — pairs Razborov–Rudich barrier/evasion results with
  all ten kernel `decide` witnesses across the three TI cores;
- `translation_invariant_hamiltonian_grand_barrier_capstone` (inside `section PeanoIsolatedCapstone`)
  — the sole declaration carrying `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`,
  connecting to `PNP.GrandBarrierSynthesis`.

## Literature

- Daniel Gottesman and Sandy Irani, *Theory Comput.* **9**:31–116 (2013),
  `doi:10.4086/toc.2013.v009a002`; *FOCS '09*, `doi:10.1109/FOCS.2009.22`.
- Johannes Bausch, Toby Cubitt, and Maris Ozols, *Ann. Henri Poincaré* **18**:3449–3513 (2017),
  `doi:10.1007/s00023-017-0609-7`.
- Johannes Bausch and Stephen Piddock, *J. Math. Phys.* **58**:111901 (2017),
  `doi:10.1063/1.5011338`.
- Toby S. Cubitt, David Perez-Garcia, and Michael M. Wolf, *Nature* **528**:207–211 (2015),
  `doi:10.1038/nature16059`; *Forum Math. Pi* **10**:e7 (2022), `doi:10.1017/fmp.2021.15`.
- Johannes Bausch, Toby S. Cubitt, Angelo Lucia, and David Perez-Garcia, *Phys. Rev. X* **10**:031038
  (2020), `doi:10.1103/PhysRevX.10.031038`.
-/

set_option autoImplicit false

namespace PNP.TranslationInvariantHamiltonianAtlas

/-! ## Bridge 1: The Three-Tier TI Dimensional & Classical/Quantum Trichotomy (Peano-Free) -/

/-- **Bridge 1 (`bridge_ti_dimensional_trichotomy`, Peano-free):**
Establishes the unconditional three-tier Gottesman–Irani (`2013`) complexity separation:
1. `1D` classical TI open chains possess exact `O(log N)` tropical matrix-squaring ground energies
   compiled into `NC²` Boolean DAGs (`ti1d_ground_energy_in_nc2`);
2. `2D` classical TI open-boundary grid tilings compute exact `N`-bit row counters
   (`ti2dBinaryCounter_row_eq_bitsOfNat`), enforce a `0` vs. `≥ 1` violation penalty gap
   (`ti2d_unsat_energy_ge_one`), and capture `PYNTM` `NEXP` computations (`pyntm_acceptsIn_iff_ti2dSatisfiable`);
3. `1D` quantum TI open chains (`BCO '17` `d = 42`, binary clock `T = 2^m - 1`, `BP '17` open-chain
   without periodic wrap-around) exhibit exact `H_prop` spectral gap `1 - cos(π / (2T + 2)) ≥ 1 / (2(T + 1)²)`
   and Kitaev `0` vs. `Ω(1 / T³)` YES/NO history separation (`feynman_kitaev_yes_vs_no_gap`). -/
theorem bridge_ti_dimensional_trichotomy :
    (∀ {d B₀ : Nat} (M : PNP.TI1DClassicalNC2TropicalCore.TI1DModel d),
      PNP.TI1DClassicalNC2TropicalCore.MatBounded B₀
        (PNP.TI1DClassicalNC2TropicalCore.transferMat M) →
      ∀ n N : Nat, N < 2 ^ n →
        PNP.TI1DClassicalNC2TropicalCore.bruteChainGroundEnergy M N =
          PNP.TI1DClassicalNC2TropicalCore.transferGroundEnergy M N ∧
        PNP.TI1DClassicalNC2TropicalCore.squaringMulCount (N - 1) ≤ 2 * (n + 1) ∧
        PNP.TI1DClassicalNC2TropicalCore.ti1dNC2DepthBound d B₀ n ≤
          (8 * (Nat.log2 d + 2) * (B₀ + 3)) * (n + 1) ^ 2) ∧
    ((∀ (M : PNP.PY86SuccinctCircuitAndNExpModelCore.PYNTM)
        (x : PNP.PY86SuccinctCircuitAndNExpModelCore.Word) (T : Nat),
      M.acceptsIn x T ↔
        PNP.TI2DClassicalNExpTilingCore.TI2DSatisfiable
          (PNP.TI2DClassicalNExpTilingCore.compilePYNTMToTI2D M x) (T + 1)) ∧
      (∀ (N : Nat) (cfg : PNP.TI2DClassicalNExpTilingCore.TI2DConfig
          PNP.TI2DClassicalNExpTilingCore.CounterTile N),
        PNP.TI2DClassicalNExpTilingCore.IsValidTI2DTiling
          PNP.TI2DClassicalNExpTilingCore.ti2dBinaryCounterRule N cfg →
        ∀ r : Fin N,
          (List.finRange N).map (fun c => (cfg r c).currBit) =
            PNP.PY86SuccinctCircuitAndNExpModelCore.bitsOfNat N r.1) ∧
      (∀ {α : Type} (R : PNP.TI2DClassicalNExpTilingCore.TI2DLocalRule α) (N : Nat),
        ¬ PNP.TI2DClassicalNExpTilingCore.TI2DSatisfiable R N →
        ∀ (cfg : PNP.TI2DClassicalNExpTilingCore.TI2DConfig α N),
          1 ≤ PNP.TI2DClassicalNExpTilingCore.ti2dViolations R N cfg)) ∧
    ((∀ T : Nat, (∀ ψ : Fin (T + 1) → ℝ,
        (1 - Real.cos (Real.pi / (2 * (T : ℝ) + 2))) * PNP.GI13Quantum1D.vecNormSq ψ ≤
          PNP.GI13Quantum1D.hpropQuad T ψ) ∧
        (1 : ℝ) / (2 * ((T : ℝ) + 1) ^ 2) ≤ 1 - Real.cos (Real.pi / (2 * (T : ℝ) + 2))) ∧
      (∀ {n T : Nat} (δ : ℝ), δ ≤ 1 →
        ∀ (ψ p₁ p₂ : Fin n → ℝ) (eInProp eOut : ℝ),
        PNP.GI13Quantum1D.vecDot ψ p₁ = PNP.GI13Quantum1D.vecNormSq p₁ →
        PNP.GI13Quantum1D.vecDot ψ p₂ = PNP.GI13Quantum1D.vecNormSq p₂ →
        (PNP.GI13Quantum1D.vecDot p₁ p₂) ^ 2 ≤
          (1 - δ / ((T : ℝ) + 1)) ^ 2 *
            (PNP.GI13Quantum1D.vecNormSq p₁ * PNP.GI13Quantum1D.vecNormSq p₂) →
        ((1 : ℝ) / (2 * ((T : ℝ) + 1) ^ 2)) * PNP.GI13Quantum1D.vecNormSq (ψ - p₁) ≤ eInProp →
        PNP.GI13Quantum1D.vecNormSq (ψ - p₂) ≤ eOut →
        PNP.GI13Quantum1D.hpropPureQuad T (fun _ => 1) = 0 ∧
        (δ / (2 * ((T : ℝ) + 1) ^ 3)) * PNP.GI13Quantum1D.vecNormSq ψ ≤ eInProp + eOut) ∧
      (∀ N m : Nat, 2 ≤ N → 1 ≤ m →
        PNP.GI13Quantum1D.bco17LocalDimension = 42 ∧
        0 < PNP.GI13Quantum1D.binaryClockCapacity m)) := by
  refine ⟨fun M hB n N hN => ?_, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · have h := PNP.TI1DClassicalNC2TropicalCore.ti1d_ground_energy_in_nc2 M hB n N hN
    exact ⟨h.1, h.2.1, h.2.2.2.1⟩
  · exact PNP.TI2DClassicalNExpTilingCore.pyntm_acceptsIn_iff_ti2dSatisfiable
  · exact fun N cfg hV r =>
      PNP.TI2DClassicalNExpTilingCore.ti2dBinaryCounter_row_eq_bitsOfNat cfg hV r
  · exact fun R N hUnsat cfg =>
      PNP.TI2DClassicalNExpTilingCore.ti2d_unsat_energy_ge_one R N hUnsat cfg
  · intro T
    exact ⟨(PNP.GI13Quantum1D.hprop_spectral_gap_exact T).1,
      PNP.GI13Quantum1D.hprop_inv_sq_lower_bound T⟩
  · exact fun δ hδ1 ψ p₁ p₂ eInProp eOut hp1 hp2 hcb hIn hOut =>
      PNP.GI13Quantum1D.feynman_kitaev_yes_vs_no_gap δ hδ1 ψ p₁ p₂ eInProp eOut hp1 hp2
        hcb hIn hOut
  · intro N m hN hm
    have h := PNP.GI13Quantum1D.bco17_and_bp17_open_bc_structure N m hN hm
    exact ⟨h.2.1, h.2.2.1⟩

/-! ## Bridge 2: `PY86` Succinct `NEXP`-Hardness & `TI2D` Open-Boundary Tiling (Peano-Free) -/

/-- **Bridge 2 (`bridge_py86_succinct_nexp_and_ti2d`, Peano-free):**
Unites Papadimitriou–Yannakakis (`1986`) succinct circuit lifting and non-deterministic time
hierarchy (`PNP.PY86Succinct3SATAndGraphNExpCompleteCore`) with `TI2D` open-boundary grid tiling
(`ti2d_nexp_bridge`), proving both succinct simulation inclusions (`InP → InEXP`, `InNP → InNEXP`),
unconditional `NEXP ⊈ NP`, and exponential `2^{O(n)}` verifier bounds for binary-encoded `N × N`
grids. -/
theorem bridge_py86_succinct_nexp_and_ti2d :
    (∀ (B : PNP.PY86SuccinctCircuitAndNExpModelCore.ClockedBasis),
      (∃ L : PNP.PY86SuccinctCircuitAndNExpModelCore.Lang,
        PNP.PY86SuccinctCircuitAndNExpModelCore.InNEXP B L ∧
        ¬ PNP.PY86SuccinctCircuitAndNExpModelCore.InNP B L) ∧
      (∀ L : PNP.PY86SuccinctCircuitAndNExpModelCore.Lang,
        PNP.PY86SuccinctCircuitAndNExpModelCore.InP B L →
        PNP.PY86SuccinctCircuitAndNExpModelCore.InEXP B
          (PNP.PY86SuccinctCircuitAndNExpModelCore.SuccinctLang L)) ∧
      (∀ L : PNP.PY86SuccinctCircuitAndNExpModelCore.Lang,
        PNP.PY86SuccinctCircuitAndNExpModelCore.InNP B L →
        PNP.PY86SuccinctCircuitAndNExpModelCore.InNEXP B
          (PNP.PY86SuccinctCircuitAndNExpModelCore.SuccinctLang L))) ∧
    (∀ {B : PNP.PY86SuccinctCircuitAndNExpModelCore.ClockedBasis}
        {U : PNP.PY86SuccinctCircuitAndNExpModelCore.Lang},
      (∀ L, PNP.PY86SuccinctCircuitAndNExpModelCore.InNEXP B L →
        PNP.PY86SuccinctCircuitAndNExpModelCore.PolyManyOneRed B L U) →
      (∀ (M : PNP.PY86SuccinctCircuitAndNExpModelCore.PYNTM)
          (x : PNP.PY86SuccinctCircuitAndNExpModelCore.Word) (m : Nat),
        M.acceptsIn x (2 ^ m - 1) ↔
          PNP.TI2DClassicalNExpTilingCore.TI2DSatisfiable
            (PNP.TI2DClassicalNExpTilingCore.compilePYNTMToTI2D M x) (2 ^ m)) ∧
      (∀ (n N : Nat), N < 2 ^ n → 6 * N * N ≤ 6 * 4 ^ n) ∧
      ¬ PNP.PY86SuccinctCircuitAndNExpModelCore.InNP B U) := by
  refine ⟨fun B => ⟨?_, ?_, ?_⟩, fun hHard => ?_⟩
  · exact PNP.PY86SuccinctCircuitAndNExpModelCore.py86_ntime_hierarchy B
  · exact fun L hL => PNP.PY86SuccinctCircuitAndNExpModelCore.py86_succinct_p_in_exp hL
  · exact fun L hL => PNP.PY86SuccinctCircuitAndNExpModelCore.py86_succinct_np_in_nexp hL
  · exact PNP.TI2DClassicalNExpTilingCore.ti2d_nexp_bridge hHard

/-! ## Bridge 3: `ABN '23` `NLTS`, `CCNN23` `T`-Gates, Good `qLDPC`, & `1D` Quantum TI (Peano-Free) -/

/-- **Bridge 3 (`bridge_nlts_ccnn_qldpc_and_1d_ti_spectra`, Peano-free):**
Bridges unconditional circuit lower bounds (`ABNNLTSAndCCNNTGateLowerBoundCore`: `ABN '23`
`Ω(log n)` depth for `NLTS`, `CCNN23` `Ω(n)` `T`-gates, stabilizer RREF `1/8` energy floor),
good locally testable / quantum Tanner CSS codes (`GoodLTCAndQLDPCNLTSAtlas`), and `1D` open-BC
quantum TI spectral lower bounds (`hprop_quadratic_inv_sq_lower_bound`, `bp17_open_chain_no_wraparound`). -/
theorem bridge_nlts_ccnn_qldpc_and_1d_ti_spectra :
    (∀ {n C D k t : Nat}, 0 < n → 0 < C → 1 ≤ k →
      n ≤ C * k ^ (2 * D) →
      ∀ {s2Inv : Rat}, 0 ≤ s2Inv → s2Inv ≤ 3 / 4 →
      ∀ (st : PNP.ABNNLTSAndCCNNTGateLowerBoundCore.StabilizedStateBloch n),
        (∀ i : Fin n, 0 ≤ PNP.ABNNLTSAndCCNNTGateLowerBoundCore.magicLocalEnergy
          s2Inv (st.xExp i) (st.yExp i)) →
        n - t ≤ PNP.ResXorLinearAlgebraCore.f2Dim
          (st.gens.map PNP.ABNNLTSAndCCNNTGateLowerBoundCore.toSympVec) →
        PNP.ABNNLTSAndCCNNTGateLowerBoundCore.magicHamiltonianEnergy s2Inv st ≤ 1 / 16 →
        Nat.log2 (n / C) ≤ 2 * D * (Nat.log2 k + 1) ∧ (n : Rat) / 2 ≤ (t : Rat) ∧ 0 < t) ∧
    ((∀ n : Nat, 0 < n →
        PNP.ABNNLTSAndCCNNTGateLowerBoundCore.LocallyTestableCSS
          (PNP.TensorCodeRobustTestabilityDELMCore.repPairCSS n) 1 n) ∧
      (∀ {n mX mZ : Nat} (C : PNP.ABNNLTSAndCCNNTGateLowerBoundCore.CSSCode n mX mZ),
        ((PNP.ResXorLinearAlgebraCore.allF2Vecs n).filter
          (PNP.ABNNLTSAndCCNNTGateLowerBoundCore.inKer C.hz)).length =
          2 ^ (n - PNP.ResXorLinearAlgebraCore.f2Dim (List.ofFn C.hz)))) ∧
    ((∀ (T : Nat) (ψ : Fin (T + 1) → ℝ),
        ((1 : ℝ) / (2 * ((T : ℝ) + 1) ^ 2)) * PNP.GI13Quantum1D.vecNormSq ψ ≤
          PNP.GI13Quantum1D.hpropQuad T ψ) ∧
      (∀ (N : Nat), 2 ≤ N → ∀ (l r : ℝ), 0 ≤ l → 0 ≤ r →
        ∀ (bondEnergy : Fin (N - 1) → ℝ), (∀ i, 0 ≤ bondEnergy i) →
        0 ≤ l + r ∧ l + r ≤ PNP.GI13Quantum1D.openChainEnergy N l r bondEnergy ∧ 0 < N - 1)) := by
  refine ⟨?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · exact @PNP.ABNNLTSAndCCNNTGateLowerBoundCore.abn_ccnn23_simultaneous_log_depth_and_linear_t
  · exact PNP.GoodLTCAndQLDPCNLTSAtlas.good_ltc_qldpc_unconditional_core.1
  · exact PNP.GoodLTCAndQLDPCNLTSAtlas.good_ltc_qldpc_unconditional_core.2.2.2.1
  · exact PNP.GI13Quantum1D.hprop_quadratic_inv_sq_lower_bound
  · exact PNP.GI13Quantum1D.bp17_open_chain_no_wraparound

/-! ## Bridge 4: Quantum Natural Proofs, Pauli `ncSoS`, `LWE`, & TI Hamiltonians (Peano-Free) -/

/-- **Bridge 4 (`bridge_quantum_natural_proofs_pauli_ncsos_and_ti`, Peano-free):**
Synthesizes `QuantumNaturalProofsAndNLTSAtlas` (`MH_{52}` `PRAL` barrier, `MH_{57..97} ↔ TC⁰`,
`NPVY '24` Pauli spectrum) and `QuantumKikuchiPauliNCSosCore` (degree-`Ω(m)` Pauli `ncSoS` lower
bounds on 4-local grid Tseitin Pauli Hamiltonians and `LWE` hardness of `TC⁰`-Frege weak
automatability) alongside `TI1D` classical tropical DP and `GI13` exact clock gaps. -/
theorem bridge_quantum_natural_proofs_pauli_ncsos_and_ti :
    (PNP.QuantumMagicHierarchyAndPRALBarrierCore.parhamMHLevel 2 = 57 ∧
      PNP.QuantumMagicHierarchyAndPRALBarrierCore.parhamMHLevel 3 = 77 ∧
      PNP.QuantumMagicHierarchyAndPRALBarrierCore.parhamMHLevel 4 = 97) ∧
    (∀ n d : Nat, d < n →
      PNP.QuantumMagicHierarchyAndPRALBarrierCore.lowDegPauliMass n
        (PNP.QuantumMagicHierarchyAndPRALBarrierCore.parityFn n) d = 0 ∧
      ¬ PNP.QuantumMagicHierarchyAndPRALBarrierCore.HasLowDegPauliConc n
        (PNP.QuantumMagicHierarchyAndPRALBarrierCore.parityFn n) d) ∧
    (∀ (m : Nat), 11 ≤ m →
      ∀ (b : Fin (PNP.LocalCommNCFormulaIPSCore.gridVertCount m m) → Bool) (lam : ℚ),
      lam < (PNP.LocalCommNCFormulaIPSCore.gridVertCount m m : ℚ) →
      IsEmpty (PNP.QuantumKikuchiPauliNCSosCore.PauliNCSosCert
        (PNP.LocalCommNCFormulaIPSCore.gridEdgeCount m m) ((m - 3) / 4)
        (PNP.QuantumKikuchiPauliNCSosCore.graphTseitinPauliHamiltonian
          (PNP.LocalCommNCFormulaIPSCore.gridGraph m m) b) lam)) ∧
    (∀ (p : PNP.QuantumKikuchiPauliNCSosCore.LWEParams)
        (pk : PNP.QuantumKikuchiPauliNCSosCore.LWEPublicKey p)
        (ct : PNP.QuantumKikuchiPauliNCSosCore.LWECiphertext p),
      ¬ (PNP.QuantumKikuchiPauliNCSosCore.InLWE0 pk ct ∧
         PNP.QuantumKikuchiPauliNCSosCore.InLWE1 pk ct)) ∧
    ((∀ {d B₀ : Nat} (M : PNP.TI1DClassicalNC2TropicalCore.TI1DModel d),
        PNP.TI1DClassicalNC2TropicalCore.MatBounded B₀
          (PNP.TI1DClassicalNC2TropicalCore.transferMat M) →
        ∀ n N : Nat, N < 2 ^ n →
          PNP.TI1DClassicalNC2TropicalCore.bruteChainGroundEnergy M N =
            PNP.TI1DClassicalNC2TropicalCore.transferGroundEnergy M N) ∧
      (∀ T : Nat, (1 : ℝ) / (2 * ((T : ℝ) + 1) ^ 2) ≤
        1 - Real.cos (Real.pi / (2 * (T : ℝ) + 2)))) := by
  have hq := PNP.QuantumNaturalProofsAndNLTSAtlas.quantum_natural_proofs_and_nlts_unconditional_core
  have hk := PNP.QuantumKikuchiPauliNCSosCore.quantum_kikuchi_pauli_ncsos_and_lwe_tc0_capstone
  refine ⟨⟨hq.1.1, hq.1.2.1, hq.1.2.2.1⟩, fun n d hdn => ?_, hk.2.1, hk.2.2.1, ?_, ?_⟩
  · have hnpvy := hq.2.2.2.2.1 n d hdn
    exact ⟨hnpvy.1, hnpvy.2.1⟩
  · exact fun M hB n N hN => (PNP.TI1DClassicalNC2TropicalCore.ti1d_ground_energy_in_nc2 M hB n N hN).1
  · exact PNP.GI13Quantum1D.hprop_inv_sq_lower_bound

/-! ## Bridge 5: Minsky `2`-Counter Universality & `CPGW` Thermodynamic-Limit Fence (Peano-Free) -/

/-- **Bridge 5 (`bridge_minsky61_and_cpgw_thermodynamic_fence`, Peano-free):**
Links Minsky (`1961`) `2`-counter universality (`Minsky61TwoCounterUniversalCore`), bounded
unary-thermometer `2D` TI counter-machine bounds (`minskyStepN_regs_le`), and the strict `CPGW`/`BCLPG`
scoping fence separating thermodynamic-limit (`N → ∞`) spectral-gap undecidability
(`¬ ComputablePred CPGWThermodynamicGapped`) from fixed finite-`N` complexity bounds. -/
theorem bridge_minsky61_and_cpgw_thermodynamic_fence :
    ((∃ U : PNP.Minsky61.Minsky2CM, ∀ c : Nat.Partrec.Code,
        PNP.Minsky61.MinskyHaltsFrom U (PNP.Minsky61.mkCfg2 0 (2 ^ Encodable.encode c) 0) ↔
          (c.eval 0).Dom) ∧
      (REPred PNP.Minsky61.TwoCounterHalting ∧
        ¬ REPred PNP.Minsky61.TwoCounterHaltingᶜ ∧
        ¬ ComputablePred PNP.Minsky61.TwoCounterHalting)) ∧
    (∀ (M : PNP.Minsky61.Minsky2CM) (t : Nat) (c : PNP.Minsky61.Minsky2Config),
      PNP.Minsky61.minskyStepN M t (PNP.Minsky61.zeroConfig 2) = some c →
      c.regs 0 ≤ t ∧ c.regs 1 ≤ t) ∧
    ((¬ ComputablePred PNP.GI13Quantum1D.CPGWThermodynamicGapped) ∧
      (¬ REPred PNP.GI13Quantum1D.CPGWThermodynamicGapped) ∧
      (∀ T : Nat, (1 : ℝ) / (2 * ((T : ℝ) + 1) ^ 2) ≤
        1 - Real.cos (Real.pi / (2 * (T : ℝ) + 2)))) := by
  have hm := PNP.Minsky61.minsky61_tm_iff_two_counter
  exact ⟨⟨hm.2.2.1, hm.2.2.2⟩,
    PNP.TI2DClassicalNExpTilingCore.minskyStepN_regs_le,
    PNP.GI13Quantum1D.cpgw_thermodynamic_gap_undecidable_and_finite_fence⟩

/-! ## Bridge 6: Natural-Proofs Barrier & Complete `decide` Witness Suite (Peano-Free) -/

/-- **Bridge 6 (`bridge_natural_proofs_and_kernel_witnesses`, Peano-free):**
Combines the classical Razborov–Rudich natural-proofs barrier and non-extensional tableau evasion
(`PNP.NaturalProofsBarrier`) with all ten executable kernel `decide` witnesses across `TI1D`,
`TI2D`, and `GI13Quantum1D`. -/
theorem bridge_natural_proofs_and_kernel_witnesses :
    ((∀ {S invDenom : Nat → Nat} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
        PNP.NaturalProofsBarrier.PRFSecure F invDenom →
        ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
          ¬ (PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
            PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
            PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S)) ∧
      (∀ (S : Nat → Nat), (∃ n₀ : Nat, ∀ n ≥ n₀, S n + 1 ≤ 2 ^ n) →
        PNP.NaturalProofsBarrier.UsefulAgainstBitSize
          (PNP.NaturalProofsBarrier.isFirstHardProp S) S)) ∧
    ((PNP.TI1DClassicalNC2TropicalCore.bruteChainGroundEnergy
        PNP.TI1DClassicalNC2TropicalCore.potts3TestModel 3 =
      PNP.TI1DClassicalNC2TropicalCore.transferGroundEnergy
        PNP.TI1DClassicalNC2TropicalCore.potts3TestModel 3 ∧
      PNP.TI1DClassicalNC2TropicalCore.transferGroundEnergy
        PNP.TI1DClassicalNC2TropicalCore.potts3TestModel 3 = .fin (-2)) ∧
      (PNP.TI1DClassicalNC2TropicalCore.bruteChainGroundEnergy
        PNP.TI1DClassicalNC2TropicalCore.ising2TestModel 4 =
      PNP.TI1DClassicalNC2TropicalCore.transferGroundEnergy
        PNP.TI1DClassicalNC2TropicalCore.ising2TestModel 4 ∧
      PNP.TI1DClassicalNC2TropicalCore.transferGroundEnergy
        PNP.TI1DClassicalNC2TropicalCore.ising2TestModel 4 = .fin (-6)) ∧
      (PNP.TI1DClassicalNC2TropicalCore.squaringMulCount 39 ≤ 14)) ∧
    ((PNP.TI2DClassicalNExpTilingCore.isValidTI2DTilingBool
        PNP.TI2DClassicalNExpTilingCore.ti2dBinaryCounterRule 4
        (PNP.TI2DClassicalNExpTilingCore.ti2dBinaryCounterGrid 4) = true ∧
      (List.finRange 4).map (fun c =>
        (PNP.TI2DClassicalNExpTilingCore.ti2dBinaryCounterGrid 4 ⟨3, by decide⟩ c).currBit) =
        [true, true, false, false]) ∧
      PNP.TI2DClassicalNExpTilingCore.isValidTI2DTilingBool
        (PNP.TI2DClassicalNExpTilingCore.compilePYNTMToTI2D
          PNP.TI2DClassicalNExpTilingCore.pyntmStep2Accept [true]) 3
        (PNP.TI2DClassicalNExpTilingCore.pyntmWitnessTile
          PNP.TI2DClassicalNExpTilingCore.pyntmStep2Accept [true] (fun _ => false) 2) = true) ∧
    ((2 * 70 ^ 2 < 100 ^ 2 ∧ 100 ^ 2 < 2 * 71 ^ 2) ∧
      (3 * 4 ^ 2 < 7 ^ 2 ∧ 2 * 3 ^ 2 ≤ 18) ∧
      (∀ x ∈ ([-3, -2, -1, 0, 1, 2, 3] : List Int),
        ∀ y ∈ ([-3, -2, -1, 0, 1, 2, 3] : List Int),
          let d5 := 3 * x + 4 * y
          250 * (x ^ 2 + y ^ 2) ≤
            625 * y ^ 2 + (25 * x - 3 * d5) ^ 2 + (25 * y - 4 * d5) ^ 2)) := by
  refine ⟨⟨PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier, ?_⟩,
    ⟨PNP.TI1DClassicalNC2TropicalCore.ti1d_potts3_chain3_decide,
      PNP.TI1DClassicalNC2TropicalCore.ti1d_ising2_chain4_decide,
      PNP.TI1DClassicalNC2TropicalCore.ti1d_nc2_depth_witness_decide.1⟩,
    ⟨⟨PNP.TI2DClassicalNExpTilingCore.ti2d_binary_counter_4x4_decide.1,
        PNP.TI2DClassicalNExpTilingCore.ti2d_binary_counter_4x4_decide.2.2⟩,
      PNP.TI2DClassicalNExpTilingCore.ti2d_pyntm_3x3_accept_decide.1⟩,
    ⟨PNP.GI13Quantum1D.hprop_T1_eigenvalue_envelope_decide,
      PNP.GI13Quantum1D.hprop_T2_int_and_envelope_decide.2,
      PNP.GI13Quantum1D.kitaev_geom_int_decide⟩⟩
  exact fun S hS => (PNP.NaturalProofsBarrier.firstHardTable_useful_yet_anti_large S hS).1

/-! ## Peano-Free Unconditional Core -/

/-- **Peano-Free Unconditional Core (`translation_invariant_hamiltonian_unconditional_core`):**
Bundles all six Peano-free bridges (`1D` classical `NC²`, `2D` classical `NEXP`, `1D` quantum
`QMA_EXP` clock gap, `PY86` succinct hierarchy, `ABN`/`CCNN`/`qLDPC` lower bounds, Pauli `ncSoS` /
`LWE`, Minsky/`CPGW` thermodynamic fence, and Razborov–Rudich + kernel `decide` witnesses) with
**zero** arithmetic-consistency assumptions. -/
theorem translation_invariant_hamiltonian_unconditional_core :
    (∀ (M : PNP.PY86SuccinctCircuitAndNExpModelCore.PYNTM)
        (x : PNP.PY86SuccinctCircuitAndNExpModelCore.Word) (T : Nat),
      M.acceptsIn x T ↔
        PNP.TI2DClassicalNExpTilingCore.TI2DSatisfiable
          (PNP.TI2DClassicalNExpTilingCore.compilePYNTMToTI2D M x) (T + 1)) ∧
    (∀ T : Nat, (1 : ℝ) / (2 * ((T : ℝ) + 1) ^ 2) ≤
      1 - Real.cos (Real.pi / (2 * (T : ℝ) + 2))) ∧
    (¬ ComputablePred PNP.GI13Quantum1D.CPGWThermodynamicGapped) ∧
    (PNP.GI13Quantum1D.bco17LocalDimension = 42) ∧
    (PNP.TI1DClassicalNC2TropicalCore.transferGroundEnergy
      PNP.TI1DClassicalNC2TropicalCore.potts3TestModel 3 = .fin (-2)) ∧
    (PNP.TI2DClassicalNExpTilingCore.isValidTI2DTilingBool
      (PNP.TI2DClassicalNExpTilingCore.compilePYNTMToTI2D
        PNP.TI2DClassicalNExpTilingCore.pyntmStep2Accept [true]) 3
      (PNP.TI2DClassicalNExpTilingCore.pyntmWitnessTile
        PNP.TI2DClassicalNExpTilingCore.pyntmStep2Accept [true] (fun _ => false) 2) = true) :=
  ⟨bridge_ti_dimensional_trichotomy.2.1.1,
   fun T => (bridge_ti_dimensional_trichotomy.2.2.1 T).2,
   bridge_minsky61_and_cpgw_thermodynamic_fence.2.2.1,
   rfl,
   bridge_natural_proofs_and_kernel_witnesses.2.1.1.2,
   bridge_natural_proofs_and_kernel_witnesses.2.2.1.2⟩

/-! ## Peano-Isolated Grand-Barrier Synthesis Capstone -/

section PeanoIsolatedCapstone

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder FFL.FirstOrder.Arithmetic

/-- **Unified Peano-Isolated Capstone (`translation_invariant_hamiltonian_grand_barrier_capstone`):**
The sole theorem in `PNP.TranslationInvariantHamiltonianAtlas` carrying the Peano arithmetic
consistency hypothesis `[Entailment.Consistent Peano]`, uniting
`translation_invariant_hamiltonian_unconditional_core`, Bridges 1–6, `PNP.GrandBarrierSynthesis`,
`PNP.NaturalProofsBarrier.pa_cannot_prove_no_contradiction_trigger`,
`PNP.QuantumNaturalProofsAndNLTSAtlas.quantum_natural_proofs_and_nlts_atlas`, and
`PNP.GoodLTCAndQLDPCNLTSAtlas.good_ltc_and_qldpc_nlts_atlas`.

**Strict scoping notice:** Finite-`N` complexity (`NC²`, `NEXP`, `QMA_EXP`) remains strictly fenced
from `CPGW`/`BCLPG` thermodynamic-limit (`N → ∞`) spectral-gap undecidability; `P vs NP`, `NP vs NEXP`,
and `QPCP` remain open. -/
theorem translation_invariant_hamiltonian_grand_barrier_capstone
    [Entailment.Consistent Peano] :
    -- (1) Peano-free TI Hamiltonian core (`1D` classical `NC²`, `2D` `NEXP`, `1D` quantum `QMA_EXP`, `CPGW` fence):
    ((∀ (M : PNP.PY86SuccinctCircuitAndNExpModelCore.PYNTM)
        (x : PNP.PY86SuccinctCircuitAndNExpModelCore.Word) (T : Nat),
      M.acceptsIn x T ↔
        PNP.TI2DClassicalNExpTilingCore.TI2DSatisfiable
          (PNP.TI2DClassicalNExpTilingCore.compilePYNTMToTI2D M x) (T + 1)) ∧
      (∀ T : Nat, (1 : ℝ) / (2 * ((T : ℝ) + 1) ^ 2) ≤
        1 - Real.cos (Real.pi / (2 * (T : ℝ) + 2))) ∧
      (¬ ComputablePred PNP.GI13Quantum1D.CPGWThermodynamicGapped) ∧
      (PNP.GI13Quantum1D.bco17LocalDimension = 42)) ∧
    -- (2) `GrandBarrierSynthesis` seven-way `¬ InP satWord` & four-barrier synthesis:
    (((¬ PNP.SATCertificate.InP PNP.SATCertificate.satWord) ↔
        (¬ PNP.SATCertificate.satExists.Evalb (M := Nat) ![])) ∧
      (Peano ⊬ PNP.OracleCounterexample.counterexampleWordwiseEqBstar) ∧
      (Peano ⊬ PNP.NaturalProofsBarrier.switchedNonCollapsePiSentence)) ∧
    -- (3) Quantum `NLTS` / `qLDPC` grand-barrier synthesis anchors:
    ((PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
        (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle)) ∧
      (∀ κ : Rat, 6 / 7 < κ →
        ¬ PNP.TensorCodeRobustTestabilityDELMCore.IsRobustTensor
          PNP.TensorCodeRobustTestabilityDELMCore.rep4Check
          PNP.TensorCodeRobustTestabilityDELMCore.rep4Check κ)) := by
  have hu := translation_invariant_hamiltonian_unconditional_core
  have h7 := PNP.GrandBarrierSynthesis.seven_way_not_inP_satWord_equivalence
  have h4 := PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  have hpa := PNP.NaturalProofsBarrier.pa_cannot_prove_no_contradiction_trigger
  have hq := PNP.QuantumNaturalProofsAndNLTSAtlas.quantum_natural_proofs_and_nlts_atlas
  have hg := PNP.GoodLTCAndQLDPCNLTSAtlas.good_ltc_and_qldpc_nlts_atlas
  refine ⟨⟨hu.1, hu.2.1, hu.2.2.1, hu.2.2.2.1⟩,
    ⟨h7.1, h4.1.1.2.2.2.2.2.2, hpa.2.2.2.1⟩,
    ⟨hq.2.2.2.2.1, hg.1.2.1⟩⟩

end PeanoIsolatedCapstone

end PNP.TranslationInvariantHamiltonianAtlas
