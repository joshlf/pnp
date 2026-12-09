/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.GKPV12ArbitraryGateCodeMatroid
import PNP.GKPV12Depth2And3CodeWireBounds
import PNP.GKPV12XORCircuitAndChernoffCore
import PNP.GKPV12HigherDepthRangeDetectors
import PNP.GKPV12Depth3AndLinearTradeoff
import PNP.AKS87ExpanderWalkHittingCore
import PNP.GM07CodeRedundancyTradeoffCore
import PNP.SuperconcentratorGraphCore
import PNP.NaturalProofsBarrier
import PNP.AlgebrizationBarrier
import PNP.PichVTC0AndVNC1Unprovability
import PNP.GrandBarrierSynthesis

/-!
# Densely-Regular Higher-Depth Lower Bounds, IKOS '08 Hashing, and Cross-Trunk Synthesis

This module completes the formalization of:
- Anna Gál, Kristoffer Arnsfelt Hansen, Michal Koucký, Pavel Pudlák, and Emanuele Viola,
  *Tight bounds on computing error-correcting codes by bounded-depth circuits with arbitrary gates*,
  STOC 2012 (`https://doi.org/10.1145/2213977.2214023`) and IEEE Trans. Inf. Theory 59(10):6611–6627,
  2013 (`https://doi.org/10.1109/tit.2013.2270275`).
- Yuval Ishai, Eyal Kushilevitz, Rafail Ostrovsky, and Amit Sahai, *Cryptography with constant
  computational overhead*, STOC 2008 (`https://doi.org/10.1145/1374376.1374438`).
- Benny Chor, Oded Goldreich, Johan Håstad, Joel Friedman, Steven Rudich, and Roman Smolensky,
  *The bit extraction problem or t-resilient functions*, FOCS 1985
  (`https://doi.org/10.1109/SFCS.1985.55`).
- Miklós Ajtai, János Komlós, and Endre Szemerédi, *Deterministic simulation in LOGSPACE*,
  STOC 1987 (`https://doi.org/10.1145/28395.28410`).

## Contents

1. **Densely-Regular Higher-Depth Lower Bounds (`Thm 14` Fence, `Thm 16`, & `Thm 1`):**
   - `DenselyRegularWireLB`: explicit, non-vacuous hypothesis package parameterizing Pudlák's
     (Combinatorica 1994, `https://doi.org/10.1007/BF01215351`) densely-regular graph wire lower
     bounds (`d = 3` `Ω(n lg lg (1/μ))` and `d = 2k, 2k + 1` `Ω(n λ_k(1/μ))`).
   - **Theorem 16** (`theorem16_higher_depth_code_wire_lb`) and **Theorem 1**
     (`theorem1_tight_code_wire_bounds`): full matching upper and lower bounds across all depths
     `d = 1, 2, 3, 2k, 2k + 1`, plus **Theorem 2** and **Fact 4** depth-`≥ 3` hashing lower bounds.
2. **Alphabet Amplification (`Lem 31`), Transpose Resilience (`Fact 32`, `Cor 33`), & IKOS '08 (`Thm 5`):**
   - `lemma31_spectral_expander_amplification`: literal spectral-expander walk alphabet amplification
     using `AKS87ExpanderWalkHittingCore.aks87_expander_walk_hitting` and exact `InRegular` wire
     conservation.
   - `lemma31_unconditional_alphabet_amplification`: unconditional probabilistic depth-`d` alphabet
     amplification via `uniformTupleDist`, Chernoff tail, and Markov wire control.
   - `IsResilient`, **Fact 32** (`fact32_transpose_resilient`), and **Corollary 33**
     (`corollary33_depth_d_resilient_xor`) proved via `XORCircuit.transpose_dot_eq` and binary
     Fourier character orthogonality (`AKS87ExpanderWalkHittingCore.sum_chi`).
   - `affineSymbolHash`, `collapseAffineWalkHash`, `ArbitraryGateCircuit.comp`, and **Theorem 5**
     (`theorem5_ikos_pairwise_indep_hash`): depth-`2d`, `O(w(c m))`-wire arbitrary-gate
     pairwise-independent hash functions from depth-`d` XOR codes.
3. **Live Cross-Trunk Bridges (Peano-Free) & Isolated Peano Capstone:**
   - `gkpv12_superconcentrator_depth2_contrast`: contrasts Valiant/Pippenger linear superconcentrators
     and pebbling bottlenecks (`SuperconcentratorGraphCore`) with GKPV Property-2 code circuits.
   - `gkpv12_gm07_code_cell_probe_bridge`: direct bridge from GKPV `IsGoodCode` into Gál–Miltersen
     `HasMinDistance` / `HasAgreementThreshold` and cell-probe redundancy–query lower bounds.
   - `gkpv12_peano_free_barrier_landscape`: Peano-free cross-trunk synthesis with Natural Proofs,
     Relativization/Algebrization, and bounded-arithmetic unprovability.
   - `gkpv12_grand_barrier_capstone`: standalone Peano-consistent capstone (sole Peano-consistent
     theorem across the GKPV12 module suite).
-/

namespace PNP.GKPV12DenselyRegularAndHash

open scoped BigOperators
open PNP.GKPV12ArbitraryGateCodeMatroid
open PNP.GKPV12Depth2And3CodeWireBounds
open PNP.GKPV12XORCircuitAndChernoffCore
open PNP.GKPV12HigherDepthRangeDetectors
open PNP.GKPV12Depth3AndLinearTradeoff

/-! ## Section 1: Pudlák '94 Densely-Regular Fence (`Thm 14`), `Thm 16`, & Master `Thm 1` -/

/-- **Pudlák '94 Densely-Regular Wire Lower-Bound Hypothesis (Theorem 14 of GKPV 2012/2013):**
Parameterizes the external graph-theoretic wire lower bounds of Pavel Pudlák
(*Communication in bounded depth circuits*, Combinatorica 14(2):203–216, 1994,
`https://doi.org/10.1007/BF01215351`, extending Dolev–Dwork–Pippenger–Wigderson, STOC 1983) for
`(ε, δ, μ)`-densely-regular `n`-input `n`-output DAGs (`1 / n ≤ μ ≤ 1`):
1. Depth `3`: `D(n, 3, ε, δ, μ) = Ω(n · lg lg (1 / μ))` (`c₃ > 0`, threshold `N₃`).
2. Depth `2 * k` and `2 * k + 1` (`k ≥ 2`): `D(n, 2 k, ε, δ, μ), D(n, 2 k + 1, ε, δ, μ) = Ω(n · λ_k(1 / μ))`
   (`c_k > 0`, threshold `N_k`). -/
structure DenselyRegularWireLB where
  -- Depth-3 lower bound: `Ω(n · lg lg (1 / μ))` on `(ε, δ, μ)`-densely-regular graphs.
  depth3_lb : ∀ {ε δ : ℝ}, 0 < ε → 0 < δ →
    ∃ (c₃ : ℝ) (N₃ : Nat), 0 < c₃ ∧
      ∀ {V : Type} [Fintype V] [DecidableEq V] {n : Nat} {μ : ℝ}
        (H : DiGraph V) (ins outs : Fin n ↪ V),
        N₃ ≤ n → 1 / (n : ℝ) ≤ μ → μ ≤ 1 →
        GraphHasDepth H 3 → IsDenselyRegular H ins outs ε δ μ →
        c₃ * (n : ℝ) * Real.logb 2 (Real.logb 2 (1 / μ)) ≤ (H.edgeCount : ℝ)
  -- Depth-`(2 * k)` and `(2 * k + 1)` (`k ≥ 2`) lower bound: `Ω(n · λ_k(⌈1 / μ⌉))`.
  higher_depth_lb : ∀ (k : Nat), 2 ≤ k → ∀ {ε δ : ℝ}, 0 < ε → 0 < δ →
    ∃ (c_k : ℝ) (N_k : Nat), 0 < c_k ∧
      ∀ {V : Type} [Fintype V] [DecidableEq V] {n : Nat} {μ : ℝ}
        (H : DiGraph V) (ins outs : Fin n ↪ V),
        N_k ≤ n → 1 / (n : ℝ) ≤ μ → μ ≤ 1 →
        (GraphHasDepth H (2 * k) ∨ GraphHasDepth H (2 * k + 1)) →
        IsDenselyRegular H ins outs ε δ μ →
        c_k * (n : ℝ) * (gkpvLambda k (Nat.ceil (1 / μ)) : ℝ) ≤ (H.edgeCount : ℝ)

/-- **Theorem 16 (Higher-Depth Arbitrary-Gate Code Wire Lower Bounds, GKPV 2012/2013):**
Under `DenselyRegularWireLB` (Pudlák '94 Theorem 14), combining **Corollary 15**
(`corollary15_densely_regular`) with `depth_d_code_wire_lb_of_densely_regular_lb` yields, for any
constants `0 < ρ ≤ 1` and `0 < δ`:
1. Depth `3`: `w_{ρ, δ, 3}(n) ≥ c₃ · n · lg lg n` for all `n ≥ N₃` (`c₃ > 0`).
2. Depth `2 * k` and `2 * k + 1` (`k ≥ 2`): `w_{ρ, δ, 2k}(n), w_{ρ, δ, 2k+1}(n) ≥ c_k · n · λ_k(n)`
   for all `n ≥ N_k` (`c_k > 0`).
3. Both lower bounds transfer verbatim (via **Fact 4** + `fixRightInputs`) to depth-`3` and
   depth-`(2k)/(2k+1)` arbitrary-gate pairwise-independent hash circuits. -/
theorem theorem16_higher_depth_code_wire_lb (hPud : DenselyRegularWireLB)
    {ρ δ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (hδ0 : 0 < δ) :
    (∃ (c₃ : ℝ) (N₃ : Nat), 0 < c₃ ∧
      ∀ {m n N : Nat} (G : ArbitraryGateCircuit m n N),
        m ≤ n → max 1 N₃ ≤ n → G.HasDepth 3 → IsGoodCode G.eval ρ δ →
        c₃ * (n : ℝ) * Real.logb 2 (Real.logb 2 (n : ℝ)) ≤ (G.wireCount : ℝ)) ∧
    (∀ k : Nat, 2 ≤ k → ∃ (c_k : ℝ) (N_k : Nat), 0 < c_k ∧
      ∀ {m n N : Nat} (G : ArbitraryGateCircuit m n N),
        m ≤ n → max 1 N_k ≤ n → (G.HasDepth (2 * k) ∨ G.HasDepth (2 * k + 1)) →
        IsGoodCode G.eval ρ δ →
        c_k * (n : ℝ) * (gkpvLambda k n : ℝ) ≤ (G.wireCount : ℝ)) := by
  have hρδ0 : 0 < ρ * δ := mul_pos hρ0 hδ0
  refine ⟨?_, ?_⟩
  · obtain ⟨c₃, N₃, hc₃, hlb3⟩ := hPud.depth3_lb hρδ0 hρ0
    refine ⟨c₃, N₃, hc₃, ?_⟩
    intro m n N G hmn hn hdep hgood
    have hn0 : 0 < n := lt_of_lt_of_le (by omega) (le_trans (le_max_left 1 N₃) hn)
    have hN₃ : N₃ ≤ n := le_trans (le_max_right 1 N₃) hn
    have hμ1 : 1 / (n : ℝ) ≤ 1 := (div_le_one (by exact_mod_cast hn0)).mpr (by exact_mod_cast hn0)
    have hreg := corollary15_densely_regular G hρ0 hρ1 hδ0 hmn hn0 hgood
    have hdepP := paddedDiGraph_hasDepth G hdep
    have hbound := hlb3 (paddedDiGraph G) (paddedInputs G hmn) (paddedOutputs G)
      hN₃ le_rfl hμ1 hdepP hreg
    rw [paddedDiGraph_edgeCount, one_div_one_div] at hbound
    exact hbound
  · intro k hk
    obtain ⟨c_k, N_k, hc_k, hlbk⟩ := hPud.higher_depth_lb k hk hρδ0 hρ0
    refine ⟨c_k, N_k, hc_k, ?_⟩
    intro m n N G hmn hn hdep hgood
    have hn0 : 0 < n := lt_of_lt_of_le (by omega) (le_trans (le_max_left 1 N_k) hn)
    have hNk : N_k ≤ n := le_trans (le_max_right 1 N_k) hn
    have hμ1 : 1 / (n : ℝ) ≤ 1 := (div_le_one (by exact_mod_cast hn0)).mpr (by exact_mod_cast hn0)
    have hreg := corollary15_densely_regular G hρ0 hρ1 hδ0 hmn hn0 hgood
    have hdepP : GraphHasDepth (paddedDiGraph G) (2 * k) ∨
        GraphHasDepth (paddedDiGraph G) (2 * k + 1) :=
      hdep.imp (paddedDiGraph_hasDepth G) (paddedDiGraph_hasDepth G)
    have hbound := hlbk (paddedDiGraph G) (paddedInputs G hmn) (paddedOutputs G)
      hNk le_rfl hμ1 hdepP hreg
    rw [paddedDiGraph_edgeCount, one_div_one_div, Nat.ceil_natCast] at hbound
    exact hbound

/-- **Higher-Depth Wire Lower Bounds for Pairwise-Independent Hash Circuits (Theorem 16 + Fact 4):**
Under `DenselyRegularWireLB` (Pudlák '94 Theorem 14), any depth-`3` or depth-`2k` / `(2k + 1)`
(`k ≥ 2`) arbitrary-gate circuit `G : ArbitraryGateCircuit (m + r) n N` (`m ≤ n`) computing a
pairwise-independent hash function satisfying the **Fact 4** volume bound inherits the `Ω(n lg lg n)`
and `Ω(n λ_k(n))` wire lower bounds. -/
theorem hash_circuit_higher_depth_wire_lb (hPud : DenselyRegularWireLB)
    {ρ δ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (hδ0 : 0 < δ) :
    (∃ (c₃ : ℝ) (N₃ : Nat), 0 < c₃ ∧
      ∀ {m r n N : Nat} (G : ArbitraryGateCircuit (m + r) n N),
        m ≤ n → max 1 N₃ ≤ n → ρ * (n : ℝ) ≤ (m : ℝ) →
        IsPairwiseIndepHash (fun x R => G.eval (Fin.append x R)) →
        (2 : ℝ) ^ (2 * m) *
          (∑ j ∈ Finset.range (Nat.ceil (δ * (n : ℝ))), (Nat.choose n j : ℝ)) < 2 * (2 : ℝ) ^ n →
        G.HasDepth 3 →
        c₃ * (n : ℝ) * Real.logb 2 (Real.logb 2 (n : ℝ)) ≤ (G.wireCount : ℝ)) ∧
    (∀ k : Nat, 2 ≤ k → ∃ (c_k : ℝ) (N_k : Nat), 0 < c_k ∧
      ∀ {m r n N : Nat} (G : ArbitraryGateCircuit (m + r) n N),
        m ≤ n → max 1 N_k ≤ n → ρ * (n : ℝ) ≤ (m : ℝ) →
        IsPairwiseIndepHash (fun x R => G.eval (Fin.append x R)) →
        (2 : ℝ) ^ (2 * m) *
          (∑ j ∈ Finset.range (Nat.ceil (δ * (n : ℝ))), (Nat.choose n j : ℝ)) < 2 * (2 : ℝ) ^ n →
        (G.HasDepth (2 * k) ∨ G.HasDepth (2 * k + 1)) →
        c_k * (n : ℝ) * (gkpvLambda k n : ℝ) ≤ (G.wireCount : ℝ)) := by
  obtain ⟨⟨c₃, N₃, hc₃, hlb3⟩, hlbk⟩ := theorem16_higher_depth_code_wire_lb hPud hρ0 hρ1 hδ0
  refine ⟨⟨c₃, N₃, hc₃, ?_⟩, fun k hk => ?_⟩
  · intro m r n N G hmn hn hρ hpi hvol hdep
    obtain ⟨R₀, hgood⟩ := fact4_hash_implies_good_code hpi hρ hvol
    have hgood' : IsGoodCode (fixRightInputs G R₀).eval ρ δ := by
      convert hgood using 1; funext x; exact fixRightInputs_eval G R₀ x
    have hlb := hlb3 (fixRightInputs G R₀) hmn hn (fixRightInputs_hasDepth G R₀ hdep) hgood'
    rwa [fixRightInputs_wireCount] at hlb
  · obtain ⟨c_k, N_k, hc_k, hlb_k⟩ := hlbk k hk
    refine ⟨c_k, N_k, hc_k, ?_⟩
    intro m r n N G hmn hn hρ hpi hvol hdep
    obtain ⟨R₀, hgood⟩ := fact4_hash_implies_good_code hpi hρ hvol
    have hgood' : IsGoodCode (fixRightInputs G R₀).eval ρ δ := by
      convert hgood using 1; funext x; exact fixRightInputs_eval G R₀ x
    have hdep' : (fixRightInputs G R₀).HasDepth (2 * k) ∨
        (fixRightInputs G R₀).HasDepth (2 * k + 1) :=
      hdep.imp (fixRightInputs_hasDepth G R₀) (fixRightInputs_hasDepth G R₀)
    have hlb := hlb_k (fixRightInputs G R₀) hmn hn hdep' hgood'
    rwa [fixRightInputs_wireCount] at hlb

/-- **Theorem 1 (Tight Bounded-Depth Arbitrary-Gate Wire Bounds for Good Codes, GKPV 2012/2013):**
Unites all matching upper bounds (witnessed by linear `XORCircuit`s) and arbitrary-gate lower bounds
(holding for arbitrary, possibly nonlinear, `(ρ, δ)`-good codes) across all depths `d ≥ 1`,
together with **Theorem 2**'s linear-wire slow-depth tradeoff:
1. **Depth 1 (`Θ(n²)`):** unconditional arbitrary-gate `Ω(n²)` LB + `O(n²)` XOR UB (`Prop 17`).
2. **Depth 2 (`Θ(n (lg n / lg lg n)²)`):** unconditional arbitrary-gate `Ω(n (lg n / lg lg n)²)`
   LB (`Thm 8`) + `O(m (lg m / lg lg m)²)` XOR UB (`Thm 20`).
3. **Depth 3 (`Θ(n lg lg n)`):** `Ω(n lg lg n)` arbitrary-gate LB (`Thm 16` under
   `DenselyRegularWireLB`) + `O(m (lg lg m + 1))` XOR UB (`Thm 28`).
4. **Depth `2k, 2k + 1` (`k ≥ 2`, `Θ(n λ_k(n))`):** `Ω(n λ_k(n))` arbitrary-gate LB (`Thm 16` under
   `DenselyRegularWireLB`) + `O(m (λ_k(m) + 1))` XOR UB (`Cor 27`).
5. **Slowly growing depth `λ_d(m)` (`d ≥ 1`, `O(m)` wires):** linear-wire XOR UB (`Thm 2`). -/
theorem theorem1_tight_code_wire_bounds (hPud : DenselyRegularWireLB)
    {ρ δ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1 / 32) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 8) :
    -- (1) Depth 1: unconditional `Ω(n²)` LB + `O(m²)` XOR UB.
    ((∀ {m n N : Nat} (G : ArbitraryGateCircuit m n N), 1 ≤ n → G.HasDepth 1 →
        IsGoodCode G.eval ρ δ → 2 ≤ δ * (n : ℝ) → (ρ * δ / 2) * (n : ℝ) ^ 2 ≤ (G.wireCount : ℝ)) ∧
     (∀ m : Nat, 1 ≤ m → ∃ (N : Nat) (C : XORCircuit m (2 * m) N),
        C.HasDepth 1 ∧ C.wireCount ≤ m ^ 2 ∧
        C.IsRangeDetector 1 m (Nat.ceil ((m : ℝ) / 16)) (2 * m))) ∧
    -- (2) Depth 2: unconditional `Ω(n (lg n / lg lg n)²)` LB + `O(m (lg m / lg lg m)²)` XOR UB.
    ((∃ (c : ℝ) (N₀ : Nat), 0 < c ∧ ∀ {m n N : Nat} (G : ArbitraryGateCircuit m n N),
        N₀ ≤ n → G.HasDepth 2 → IsGoodCode G.eval ρ δ →
        c * (n : ℝ) * (Real.logb 2 (n : ℝ) / Real.logb 2 (Real.logb 2 (n : ℝ))) ^ 2 ≤
          (G.wireCount : ℝ)) ∧
     (∃ (C_w : ℝ) (m₀ : Nat), 0 < C_w ∧ ∀ m : Nat, m₀ ≤ m →
        ∃ (N : Nat) (C : XORCircuit m (32 * m) N),
          C.HasDepth 2 ∧ IsGoodCode C.toArbitraryGateCircuit.eval ρ δ ∧
          (C.wireCount : ℝ) ≤ C_w * (m : ℝ) *
            (Real.logb 2 (m : ℝ) / Real.logb 2 (Real.logb 2 (m : ℝ))) ^ 2)) ∧
    -- (3) Depth 3: `Ω(n lg lg n)` LB (under `hPud`) + `O(m (lg lg m + 1))` XOR UB.
    ((∃ (c₃ : ℝ) (N₃ : Nat), 0 < c₃ ∧ ∀ {m n N : Nat} (G : ArbitraryGateCircuit m n N),
        m ≤ n → max 1 N₃ ≤ n → G.HasDepth 3 → IsGoodCode G.eval ρ δ →
        c₃ * (n : ℝ) * Real.logb 2 (Real.logb 2 (n : ℝ)) ≤ (G.wireCount : ℝ)) ∧
     (∃ c₃ : ℝ, 0 < c₃ ∧ ∀ m : Nat, 1 ≤ m →
        ∃ (N : Nat) (C : XORCircuit m (32 * m) N),
          C.HasDepth 3 ∧ (C.wireCount : ℝ) ≤ c₃ * (m : ℝ) * ((ceilLog2 (ceilLog2 m) : ℝ) + 1) ∧
          IsGoodCode C.toArbitraryGateCircuit.eval ρ δ)) ∧
    -- (4) Depth `2k, 2k+1` (`k ≥ 2`): `Ω(n λ_k(n))` LB (under `hPud`) + `O(m (λ_k(m) + 1))` XOR UB.
    (∀ k : Nat, 2 ≤ k →
      (∃ (c_k : ℝ) (N_k : Nat), 0 < c_k ∧ ∀ {m n N : Nat} (G : ArbitraryGateCircuit m n N),
          m ≤ n → max 1 N_k ≤ n → (G.HasDepth (2 * k) ∨ G.HasDepth (2 * k + 1)) →
          IsGoodCode G.eval ρ δ → c_k * (n : ℝ) * (gkpvLambda k n : ℝ) ≤ (G.wireCount : ℝ)) ∧
      (∃ c_k : ℝ, 0 < c_k ∧ ∀ m : Nat, 1 ≤ m →
          ∃ (N : Nat) (C : XORCircuit m (32 * m) N),
            C.HasDepth (2 * k) ∧ C.HasDepth (2 * k + 1) ∧
            (C.wireCount : ℝ) ≤ c_k * (m : ℝ) * ((gkpvLambda k m : ℝ) + 1) ∧
            IsGoodCode C.toArbitraryGateCircuit.eval ρ δ)) ∧
    -- (5) Unbounded slowly-growing depth `λ_d(m)`: linear `O(m)` wire XOR UB (`Thm 2`).
    (∀ d : Nat, 1 ≤ d → ∃ c : ℝ, 0 < c ∧ ∀ m : Nat, 1 ≤ m →
      ∃ (N : Nat) (C : XORCircuit m (32 * m) N),
        C.HasDepth (max 1 (gkpvLambda d m)) ∧ (C.wireCount : ℝ) ≤ c * (m : ℝ) ∧
        IsGoodCode C.toArbitraryGateCircuit.eval ρ δ) := by
  have hρ_le1 : ρ ≤ 1 := le_trans hρ1 (by norm_num)
  have hmono_good : ∀ {m n : Nat} {E : (Fin m → Bool) → (Fin n → Bool)},
      IsGoodCode E (1 / 32) (1 / 8) → IsGoodCode E ρ δ := by
    intro m n E hE
    refine ⟨?_, ?_⟩
    · have hnn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      exact (mul_le_mul_of_nonneg_right hρ1 hnn).trans hE.1
    · intro x y hxy
      have hnn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      exact (mul_le_mul_of_nonneg_right hδ1 hnn).trans (hE.2 x y hxy)
  obtain ⟨hlb3, hlbk⟩ := theorem16_higher_depth_code_wire_lb hPud hρ0 hρ_le1 hδ0
  refine ⟨⟨fun G hn hdep hgood h2 => (depth1_code_wire_lb G hδ0 hn hdep hgood).2 h2,
      fun m hm => proposition17_depth1_good_code m hm⟩,
    ⟨theorem8_depth2_code_wire_lb hρ0 hδ0, ?_⟩,
    ⟨hlb3, ?_⟩, ?_, ?_⟩
  · obtain ⟨C_w, _, m₀, hCw, _, hthm20⟩ :=
      theorem20_depth2_xor_good_code (κ := 1 / 2) (by norm_num) (by norm_num)
    refine ⟨C_w, m₀, hCw, fun m hm => ?_⟩
    obtain ⟨N, C, hdep, hgood, hwire, _⟩ := hthm20 m hm
    exact ⟨N, C, hdep, hmono_good hgood, hwire⟩
  · obtain ⟨c₃, hc₃, h28⟩ := theorem28_depth3_loglog
    refine ⟨c₃, hc₃, fun m hm => ?_⟩
    obtain ⟨N, C, hdep, hwire, _, hgood⟩ := h28 m hm
    exact ⟨N, C, hdep, hwire, hmono_good hgood⟩
  · intro k hk
    refine ⟨hlbk k hk, ?_⟩
    obtain ⟨c_k, hc_k, h27⟩ := corollary27_higher_depth_lambda hk
    refine ⟨c_k, hc_k, fun m hm => ?_⟩
    obtain ⟨N, C, hdep1, hdep2, hwire, _, hgood⟩ := h27 m hm
    exact ⟨N, C, hdep1, hdep2, hwire, hmono_good hgood⟩
  · intro d hd
    obtain ⟨c, hc, h2⟩ := theorem2_linear_wire_slow_depth hd hρ1 hδ1
    refine ⟨c, hc, fun m hm => ?_⟩
    obtain ⟨N, C, hdep, hwire, _, hgood⟩ := h2 m hm
    exact ⟨N, C, hdep, hwire, hgood⟩

/-! ## Section 2: Alphabet Amplification (`Lem 31`), Resilience (`Fact 32`, `Cor 33`), & IKOS '08 (`Thm 5`) -/

/-- Exact `InRegular` walk-step marginal invariance on `AKS87ExpanderWalkHittingCore.LabelledGraph`:
for any in-regular graph `G` on `V`, any `t : Nat`, any step `s : Fin (t + 1)`, and any real
function `g : V → ℝ`, the expectation of `g (walkPath G t u es s)` over uniform `(u, es)` equals
`avg g`. -/
theorem avg_walkPath_eq_avg {V L : Type*} [Fintype V] [Fintype L] [Nonempty V] [Nonempty L]
    {G : PNP.AKS87ExpanderWalkHittingCore.LabelledGraph V L}
    (hreg : PNP.AKS87ExpanderWalkHittingCore.InRegular G) :
    ∀ (t : Nat) (s : Fin (t + 1)) (g : V → ℝ),
      PNP.AKS87ExpanderWalkHittingCore.avg
        (fun p : V × (Fin t → L) => g (PNP.AKS87ExpanderWalkHittingCore.walkPath G t p.1 p.2 s)) =
      PNP.AKS87ExpanderWalkHittingCore.avg g := by
  intro t
  induction t with
  | zero =>
      intro s g
      have hs0 : s = 0 := Fin.ext (Nat.lt_one_iff.mp s.isLt)
      subst hs0
      unfold PNP.AKS87ExpanderWalkHittingCore.avg PNP.AKS87ExpanderWalkHittingCore.walkPath
      rw [Fintype.sum_prod_type, Fintype.card_prod]
      have hcard : Fintype.card (Fin 0 → L) = 1 := by simp
      simp only [hcard, mul_one, Finset.sum_const, Finset.card_univ, one_nsmul]
  | succ t ih =>
      intro s g
      refine Fin.cases ?_ (fun s' => ?_) s
      · -- `s = 0`: `walkPath G (t + 1) u es 0 = u`.
        unfold PNP.AKS87ExpanderWalkHittingCore.avg
        simp only [PNP.AKS87ExpanderWalkHittingCore.walkPath_zero]
        rw [Fintype.sum_prod_type, Fintype.card_prod]
        have hsum : ∑ u : V, ∑ _es : Fin (t + 1) → L, g u =
            (Fintype.card (Fin (t + 1) → L) : ℝ) * ∑ u : V, g u := by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro u _
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        rw [hsum, Nat.cast_mul]
        have hne : (Fintype.card (Fin (t + 1) → L) : ℝ) ≠ 0 := by
          exact_mod_cast Fintype.card_ne_zero
        field_simp
      · -- `s = s'.succ`: split `(es 0, Fin.tail es)` and apply `InRegular G` + `ih s' g`!
        let splitEq : (V × (Fin (t + 1) → L)) ≃ (V × L) × (Fin t → L) :=
          { toFun := fun p => ((p.1, p.2 0), Fin.tail p.2)
            invFun := fun q => (q.1.1, Fin.cons q.1.2 q.2)
            left_inv := fun ⟨u, es⟩ => Prod.ext rfl (Fin.cons_self_tail es)
            right_inv := fun ⟨⟨u, e0⟩, tail⟩ => by
              refine Prod.ext (Prod.ext rfl ?_) ?_
              · simp [Fin.cons_zero]
              · funext i; exact Fin.cons_succ (α := fun _ => L) e0 tail i }
        unfold PNP.AKS87ExpanderWalkHittingCore.avg
        rw [Fintype.card_congr splitEq, Fintype.sum_equiv splitEq _
          (fun q : (V × L) × (Fin t → L) =>
            g (PNP.AKS87ExpanderWalkHittingCore.walkPath G t (G.nbr q.1.1 q.1.2) q.2 s'))
          (fun ⟨u, es⟩ => by simp [splitEq, PNP.AKS87ExpanderWalkHittingCore.walkPath])]
        rw [Fintype.sum_prod_type, Fintype.card_prod, Fintype.card_prod]
        -- Inner sum over `tail : Fin t → L` gives `Fintype.card (Fin t → L) * walkStep`, outer is `avg (walk G ...)`.
        let hstep (v : V) : ℝ :=
          PNP.AKS87ExpanderWalkHittingCore.avg
            (fun tail : Fin t → L => g (PNP.AKS87ExpanderWalkHittingCore.walkPath G t v tail s'))
        have hrew : (∑ ul : V × L, ∑ tail : Fin t → L,
            g (PNP.AKS87ExpanderWalkHittingCore.walkPath G t (G.nbr ul.1 ul.2) tail s')) =
            (Fintype.card (Fin t → L) : ℝ) *
              ∑ u : V, ∑ e0 : L, hstep (G.nbr u e0) := by
          rw [Fintype.sum_prod_type, Finset.mul_sum]
          apply Finset.sum_congr rfl; intro u _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro e0 _
          unfold hstep PNP.AKS87ExpanderWalkHittingCore.avg
          have hne : (Fintype.card (Fin t → L) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
          field_simp
        rw [hrew, Nat.cast_mul, Nat.cast_mul]
        have hne_tail : (Fintype.card (Fin t → L) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
        have hne_L : (Fintype.card L : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
        have hne_V : (Fintype.card V : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
        have hwalk_eq : (∑ u : V, ∑ e0 : L, hstep (G.nbr u e0)) / ((Fintype.card V : ℝ) * (Fintype.card L : ℝ)) =
            PNP.AKS87ExpanderWalkHittingCore.avg (PNP.AKS87ExpanderWalkHittingCore.walk G hstep) := by
          unfold PNP.AKS87ExpanderWalkHittingCore.walk
          unfold PNP.AKS87ExpanderWalkHittingCore.avg
          rw [← Finset.sum_div, div_div, mul_comm (Fintype.card L : ℝ)]
        have hcancel : (Fintype.card (Fin t → L) : ℝ) * (∑ u : V, ∑ e0 : L, hstep (G.nbr u e0)) /
            ((Fintype.card V : ℝ) * (Fintype.card L : ℝ) * (Fintype.card (Fin t → L) : ℝ)) =
            (∑ u : V, ∑ e0 : L, hstep (G.nbr u e0)) / ((Fintype.card V : ℝ) * (Fintype.card L : ℝ)) := by
          field_simp
        rw [hcancel, hwalk_eq, hreg hstep]
        -- `avg hstep = avg (fun (v, tail) => g (walkPath G t v tail s')) = avg g` by `ih s' g`!
        change PNP.AKS87ExpanderWalkHittingCore.avg hstep = PNP.AKS87ExpanderWalkHittingCore.avg g
        rw [← ih s' g]
        unfold hstep PNP.AKS87ExpanderWalkHittingCore.avg
        rw [Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul, ← Finset.sum_div, div_div,
          mul_comm (Fintype.card (Fin t → L) : ℝ)]

/-- Elementary Archimedean geometric decay: for `0 ≤ q < 1` and `0 < ε`, `∃ t : Nat, q ^ t < ε`. -/
private theorem exists_pow_lt_of_lt_one {q ε : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (hε : 0 < ε) :
    ∃ t : Nat, q ^ t < ε := by
  let a : ℝ := 1 - q
  have ha : 0 < a := by unfold a; linarith
  have hber : ∀ n : Nat, 1 + (n : ℝ) * a ≤ (1 + a) ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
        rw [pow_succ]
        have h1 : (1 + (n : ℝ) * a) * (1 + a) ≤ (1 + a) ^ n * (1 + a) :=
          mul_le_mul_of_nonneg_right ih (by positivity)
        push_cast
        nlinarith [sq_nonneg a]
  have hq_inv : q ≤ 1 / (1 + a) := by
    rw [le_div_iff₀ (by positivity)]
    unfold a; nlinarith [sq_nonneg (1 - q)]
  let t : Nat := Nat.ceil (1 / (a * ε)) + 1
  refine ⟨t, ?_⟩
  have ht_gt : 1 / ε < 1 + (t : ℝ) * a := by
    have hc : 1 / (a * ε) ≤ (Nat.ceil (1 / (a * ε)) : ℝ) := Nat.le_ceil _
    have ht_cast : (t : ℝ) = (Nat.ceil (1 / (a * ε)) : ℝ) + 1 := by dsimp only [t]; push_cast; ring
    have hmul : a * (1 / (a * ε)) ≤ a * (Nat.ceil (1 / (a * ε)) : ℝ) :=
      mul_le_mul_of_nonneg_left hc (le_of_lt ha)
    have hsimp : a * (1 / (a * ε)) = 1 / ε := by field_simp
    rw [hsimp] at hmul
    rw [ht_cast]; linarith
  have hpow_le : q ^ t ≤ 1 / (1 + a) ^ t := by
    calc q ^ t ≤ (1 / (1 + a)) ^ t := pow_le_pow_left₀ hq0 hq_inv t
      _ = 1 / (1 + a) ^ t := one_div_pow (1 + a) t
  have hinv_lt : 1 / (1 + a) ^ t < ε := by
    have hden_pos : 0 < (1 + a) ^ t := by positivity
    rw [div_lt_iff₀ hden_pos]
    have h2 : 1 / ε < (1 + a) ^ t := lt_of_lt_of_le ht_gt (hber t)
    have h3 : ε * (1 / ε) < ε * (1 + a) ^ t := mul_lt_mul_of_pos_left h2 hε
    have h4 : ε * (1 / ε) = 1 := by field_simp
    linarith
  exact lt_of_le_of_lt hpow_le hinv_lt

/-- **Lemma 31 (Spectral Expander Walk Alphabet Amplification, GKPV 2012/2013 + AKS '87):**
Given a `lam`-spectral `D`-regular expander `G` on `Fin n` (`0 < n`, `0 < D`, `lam < 1`), a binary
`[n, m, δ n]`-code computed by a depth-`d` `XORCircuit C` (`0 < δ ≤ 1`, `C.wireCount ≤ w`), and any
target error `0 < ε`, there exists a constant walk length `t` (depending only on `δ, lam, ε`) such
that the walk-amplified code over alphabet `{0, 1}^{t + 1}` and block length `B = n * D ^ t`
(mapping `x` to `p ↦ (s ↦ C.eval x (walkPath G t p.1 p.2 s))`) has:
1. relative symbol Hamming distance at least `1 - ε`, and
2. exact copied-output wire count `∑ p, ∑ s, C.indeg (C.outputs (walkPath G t p.1 p.2 s)) ≤ (t + 1) * D ^ t * w`
   (depth `d` unchanged). -/
theorem lemma31_spectral_expander_amplification {m n N D : Nat} {δ lam ε : ℝ}
    (hn : 0 < n) (hD : 0 < D) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hlam1 : lam < 1) (hε0 : 0 < ε)
    (G : PNP.AKS87ExpanderWalkHittingCore.LabelledGraph (Fin n) (Fin D))
    (hG : PNP.AKS87ExpanderWalkHittingCore.IsSpectral G lam)
    (C : XORCircuit m n N)
    (hdist : ∀ x y : Fin m → Bool, x ≠ y → δ * (n : ℝ) ≤ (hammingDist (C.eval x) (C.eval y) : ℝ)) :
    ∃ t : Nat,
      (∀ x y : Fin m → Bool, x ≠ y →
        (1 - ε) * ((n * D ^ t : Nat) : ℝ) ≤
          ((Finset.univ.filter (fun p : Fin n × (Fin t → Fin D) =>
            (fun s : Fin (t + 1) => C.eval x (PNP.AKS87ExpanderWalkHittingCore.walkPath G t p.1 p.2 s)) ≠
            (fun s : Fin (t + 1) => C.eval y (PNP.AKS87ExpanderWalkHittingCore.walkPath G t p.1 p.2 s)))).card : ℝ)) ∧
      (∑ p : Fin n × (Fin t → Fin D), ∑ s : Fin (t + 1),
        C.indeg (C.outputs (PNP.AKS87ExpanderWalkHittingCore.walkPath G t p.1 p.2 s))) ≤
        (t + 1) * D ^ t * C.wireCount := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have : Nonempty (Fin D) := ⟨⟨0, hD⟩⟩
  -- Decay base `q := 1 - (1 - lam) * δ ∈ [0, 1)`.
  let q : ℝ := 1 - (1 - lam) * δ
  have hq0 : 0 ≤ q := by
    unfold q; have := hG.1; nlinarith
  have hq1 : q < 1 := by
    unfold q; nlinarith
  -- Choose `t` with `q ^ t ≤ ε`.
  obtain ⟨t, ht_lt⟩ := exists_pow_lt_of_lt_one hq0 hq1 hε0
  have ht : q ^ t ≤ ε := le_of_lt ht_lt
  refine ⟨t, ?_, ?_⟩
  · intro x y hxy
    let Bad : Finset (Fin n) := Finset.univ.filter (fun v : Fin n => C.eval x v = C.eval y v)
    have hcard_split : Bad.card + hammingDist (C.eval x) (C.eval y) = n := by
      unfold Bad hammingDist
      have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
        (p := fun v : Fin n => C.eval x v = C.eval y v)
      simpa using h
    have hdens_Bad : PNP.AKS87ExpanderWalkHittingCore.density Bad ≤ 1 - δ := by
      rw [PNP.AKS87ExpanderWalkHittingCore.density_eq_card, Fintype.card_fin]
      have hn_rpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
      rw [div_le_iff₀ hn_rpos]
      have h1 : (Bad.card : ℝ) + (hammingDist (C.eval x) (C.eval y) : ℝ) = (n : ℝ) := by
        exact_mod_cast hcard_split
      have h2 := hdist x y hxy
      linarith
    have hhit := (PNP.AKS87ExpanderWalkHittingCore.aks87_expander_walk_hitting hG (le_of_lt hlam1) t Bad).1
    have hstep_le : PNP.AKS87ExpanderWalkHittingCore.density Bad +
        lam * (1 - PNP.AKS87ExpanderWalkHittingCore.density Bad) ≤ q := by
      unfold q; have := hG.1; nlinarith
    have hdens_le1 : PNP.AKS87ExpanderWalkHittingCore.density Bad ≤ 1 :=
      PNP.AKS87ExpanderWalkHittingCore.density_le_one Bad
    have hdens_nn : 0 ≤ PNP.AKS87ExpanderWalkHittingCore.density Bad :=
      PNP.AKS87ExpanderWalkHittingCore.density_nonneg Bad
    have hbase_nn : 0 ≤ PNP.AKS87ExpanderWalkHittingCore.density Bad +
        lam * (1 - PNP.AKS87ExpanderWalkHittingCore.density Bad) := by
      have := hG.1; nlinarith
    have hwalk_le_ε : PNP.AKS87ExpanderWalkHittingCore.walkProb G t (fun _ => Bad) ≤ ε := by
      calc PNP.AKS87ExpanderWalkHittingCore.walkProb G t (fun _ => Bad)
          ≤ PNP.AKS87ExpanderWalkHittingCore.density Bad *
              (PNP.AKS87ExpanderWalkHittingCore.density Bad +
                lam * (1 - PNP.AKS87ExpanderWalkHittingCore.density Bad)) ^ t := hhit
        _ ≤ 1 * q ^ t := mul_le_mul hdens_le1 (pow_le_pow_left₀ hbase_nn hstep_le t)
              (pow_nonneg hbase_nn t) (by norm_num)
        _ = q ^ t := one_mul _
        _ ≤ ε := ht
    -- Relate `walkProb G t (fun _ => Bad)` to the agreeing-walk fraction!
    let Agree := Finset.univ.filter (fun p : Fin n × (Fin t → Fin D) =>
      (fun s : Fin (t + 1) => C.eval x (PNP.AKS87ExpanderWalkHittingCore.walkPath G t p.1 p.2 s)) =
      (fun s : Fin (t + 1) => C.eval y (PNP.AKS87ExpanderWalkHittingCore.walkPath G t p.1 p.2 s)))
    have hwalk_eq : PNP.AKS87ExpanderWalkHittingCore.walkProb G t (fun _ => Bad) =
        (Agree.card : ℝ) / ((n * D ^ t : Nat) : ℝ) := by
      unfold PNP.AKS87ExpanderWalkHittingCore.walkProb PNP.AKS87ExpanderWalkHittingCore.avg
      have hcard_sp : Fintype.card (Fin n × (Fin t → Fin D)) = n * D ^ t := by
        simp [Fintype.card_prod]
      rw [hcard_sp]
      congr 1
      have hprod_ind : ∀ p : Fin n × (Fin t → Fin D),
          (∏ s : Fin (t + 1), PNP.AKS87ExpanderWalkHittingCore.ind Bad
            (PNP.AKS87ExpanderWalkHittingCore.walkPath G t p.1 p.2 s)) =
          if p ∈ Agree then (1 : ℝ) else 0 := by
        intro p
        by_cases hp : p ∈ Agree
        · simp only [hp, ↓reduceIte]
          apply Finset.prod_eq_one; intro s _
          have heq : C.eval x (PNP.AKS87ExpanderWalkHittingCore.walkPath G t p.1 p.2 s) =
              C.eval y (PNP.AKS87ExpanderWalkHittingCore.walkPath G t p.1 p.2 s) :=
            congrFun (Finset.mem_filter.mp hp).2 s
          simp [PNP.AKS87ExpanderWalkHittingCore.ind, Bad, heq]
        · simp only [hp, ↓reduceIte]
          have hne : ∃ s : Fin (t + 1),
              C.eval x (PNP.AKS87ExpanderWalkHittingCore.walkPath G t p.1 p.2 s) ≠
              C.eval y (PNP.AKS87ExpanderWalkHittingCore.walkPath G t p.1 p.2 s) := by
            by_contra hall; push Not at hall
            exact hp (Finset.mem_filter.mpr ⟨Finset.mem_univ _, funext hall⟩)
          rcases hne with ⟨s₀, hs₀⟩
          exact Finset.prod_eq_zero (Finset.mem_univ s₀) (by
            simp [PNP.AKS87ExpanderWalkHittingCore.ind, Bad, hs₀])
      simp_rw [hprod_ind, Finset.sum_boole]
      simp
    have hsplit_ag : Agree.card + (Finset.univ.filter (fun p : Fin n × (Fin t → Fin D) =>
        (fun s : Fin (t + 1) => C.eval x (PNP.AKS87ExpanderWalkHittingCore.walkPath G t p.1 p.2 s)) ≠
        (fun s : Fin (t + 1) => C.eval y (PNP.AKS87ExpanderWalkHittingCore.walkPath G t p.1 p.2 s)))).card =
        n * D ^ t := by
      have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n × (Fin t → Fin D))))
        (p := fun p =>
          (fun s : Fin (t + 1) => C.eval x (PNP.AKS87ExpanderWalkHittingCore.walkPath G t p.1 p.2 s)) =
          (fun s : Fin (t + 1) => C.eval y (PNP.AKS87ExpanderWalkHittingCore.walkPath G t p.1 p.2 s)))
      simpa [Agree, Fintype.card_prod, Fintype.card_fun] using h
    have hsp_pos : (0 : ℝ) < ((n * D ^ t : Nat) : ℝ) := by positivity
    rw [hwalk_eq, div_le_iff₀ hsp_pos] at hwalk_le_ε
    have hsp_r : (Agree.card : ℝ) + ((Finset.univ.filter (fun p : Fin n × (Fin t → Fin D) =>
        (fun s : Fin (t + 1) => C.eval x (PNP.AKS87ExpanderWalkHittingCore.walkPath G t p.1 p.2 s)) ≠
        (fun s : Fin (t + 1) => C.eval y (PNP.AKS87ExpanderWalkHittingCore.walkPath G t p.1 p.2 s)))).card : ℝ) =
        ((n * D ^ t : Nat) : ℝ) := by exact_mod_cast hsplit_ag
    linarith
  · -- Wire count via `avg_walkPath_eq_avg hG.2.1`!
    have hsum_indeg : (∑ j : Fin n, C.indeg (C.outputs j)) ≤ C.wireCount := by
      unfold XORCircuit.wireCount ArbitraryGateCircuit.wireCount ArbitraryGateCircuit.toDiGraph
        DiGraph.edgeCount XORCircuit.toArbitraryGateCircuit XORCircuit.indeg
      rw [Finset.card_filter, Fintype.sum_prod_type]
      dsimp only
      rw [Finset.sum_comm]
      calc ∑ j : Fin n, (Finset.univ.filter (fun u : Fin N => C.edge u (C.outputs j) = true)).card
          = ∑ v ∈ Finset.univ.image C.outputs,
              (Finset.univ.filter (fun u : Fin N => C.edge u v = true)).card :=
            (Finset.sum_image (f := fun v => (Finset.univ.filter (fun u : Fin N => C.edge u v = true)).card)
              (fun a _ b _ h => C.outputs.injective h)).symm
        _ ≤ ∑ v : Fin N, (Finset.univ.filter (fun u : Fin N => C.edge u v = true)).card :=
            Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
        _ = ∑ v : Fin N, ∑ u : Fin N, if C.edge u v = true then 1 else 0 :=
            Finset.sum_congr rfl (fun v _ => Finset.card_filter _ _)
    have hper_s : ∀ s : Fin (t + 1),
        (∑ p : Fin n × (Fin t → Fin D),
          C.indeg (C.outputs (PNP.AKS87ExpanderWalkHittingCore.walkPath G t p.1 p.2 s))) =
        D ^ t * ∑ v : Fin n, C.indeg (C.outputs v) := by
      intro s
      have havg := avg_walkPath_eq_avg hG.2.1 t s (fun v => (C.indeg (C.outputs v) : ℝ))
      unfold PNP.AKS87ExpanderWalkHittingCore.avg at havg
      have hcard_sp : Fintype.card (Fin n × (Fin t → Fin D)) = n * D ^ t := by
        simp [Fintype.card_prod]
      rw [hcard_sp, Fintype.card_fin] at havg
      have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
      have hD_ne : ((D ^ t : Nat) : ℝ) ≠ 0 := by positivity
      have hr : (∑ p : Fin n × (Fin t → Fin D),
          (C.indeg (C.outputs (PNP.AKS87ExpanderWalkHittingCore.walkPath G t p.1 p.2 s)) : ℝ)) =
          ((D ^ t : Nat) : ℝ) * ∑ v : Fin n, (C.indeg (C.outputs v) : ℝ) := by
        rw [Nat.cast_mul] at havg
        have := congrArg (· * ((n : ℝ) * ((D ^ t : Nat) : ℝ))) havg
        field_simp at this
        linarith
      exact_mod_cast hr
    rw [Finset.sum_comm]
    calc ∑ s : Fin (t + 1), ∑ p : Fin n × (Fin t → Fin D),
            C.indeg (C.outputs (PNP.AKS87ExpanderWalkHittingCore.walkPath G t p.1 p.2 s))
        = ∑ _s : Fin (t + 1), (D ^ t * ∑ v : Fin n, C.indeg (C.outputs v)) :=
          Finset.sum_congr rfl (fun s _ => hper_s s)
      _ = (t + 1) * D ^ t * ∑ v : Fin n, C.indeg (C.outputs v) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]; ring
      _ ≤ (t + 1) * D ^ t * C.wireCount := Nat.mul_le_mul_left _ hsum_indeg

/-- **Lemma 31 (Unconditional Probabilistic Alphabet Amplification, Zero External Expander Hypothesis):**
For any `0 < δ ≤ 1` and `0 < ε < 1`, there exists a constant `t ≥ 1` (depending only on `δ, ε`)
such that for EVERY `1 ≤ m ≤ n` and EVERY `XORCircuit m n N` whose nonzero inputs satisfy
`δ * n ≤ hammingWeight (C.eval x)`, there exists a symbol-gathering map `walk : Fin n → Fin t → Fin n`
such that:
1. On every nonzero input `x`, at least `(1 - ε) * n` of the `n` `t`-bit symbols are nonzero
   (so for any `x ≠ y`, at least `(1 - ε) * n` symbols disagree by linearity of `C`).
2. Total copied-output wire count satisfies
   `∑ q : Fin n, ∑ a : Fin t, C.indeg (C.outputs (walk q a)) ≤ 4 * t * C.wireCount`. -/
theorem lemma31_unconditional_alphabet_amplification {δ ε : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ t : Nat, 1 ≤ t ∧ ∀ {m n N : Nat} (_hm : 1 ≤ m) (_hmn : m ≤ n) (C : XORCircuit m n N),
      (∀ x : Fin m → Bool, 1 ≤ hammingWeight x → δ * (n : ℝ) ≤ (hammingWeight (C.eval x) : ℝ)) →
      ∃ walk : Fin n → Fin t → Fin n,
        (∀ x : Fin m → Bool, 1 ≤ hammingWeight x →
          (1 - ε) * (n : ℝ) ≤
            ((Finset.univ.filter (fun q : Fin n => ∃ a : Fin t, C.eval x (walk q a) = true)).card : ℝ)) ∧
        (∑ q : Fin n, ∑ a : Fin t, C.indeg (C.outputs (walk q a))) ≤ 4 * t * C.wireCount := by
  classical
  -- Choose `t ≥ 1` so `p_miss := (1 - δ)^t < ε` AND `(e * p_miss / ε) ^ ε ≤ 1 / 4`.
  have h1d0 : 0 ≤ 1 - δ := by linarith
  have h1d1 : 1 - δ < 1 := by linarith
  have hthr_pos : 0 < min (ε / 2) ((ε / Real.exp 1) * (1 / 4 : ℝ) ^ (1 / ε)) := by positivity
  obtain ⟨t₀, ht₀⟩ : ∃ t₀ : Nat, (1 - δ) ^ t₀ < min (ε / 2) ((ε / Real.exp 1) * (1 / 4 : ℝ) ^ (1 / ε)) :=
    exists_pow_lt_of_lt_one h1d0 h1d1 hthr_pos
  let t : Nat := max 1 t₀
  have ht1 : 1 ≤ t := le_max_left 1 t₀
  have hp_lt_half : (1 - δ) ^ t < ε / 2 :=
    lt_of_le_of_lt (pow_le_pow_of_le_one h1d0 (le_of_lt h1d1) (le_max_right 1 t₀))
      (lt_of_lt_of_le ht₀ (min_le_left _ _))
  have hp_lt_thr : (1 - δ) ^ t < (ε / Real.exp 1) * (1 / 4 : ℝ) ^ (1 / ε) :=
    lt_of_le_of_lt (pow_le_pow_of_le_one h1d0 (le_of_lt h1d1) (le_max_right 1 t₀))
      (lt_of_lt_of_le ht₀ (min_le_right _ _))
  refine ⟨t, ht1, ?_⟩
  intro m n N hm hmn C hwt
  have hn_pos : 0 < n := lt_of_lt_of_le hm hmn
  have hn_rpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
  -- Sample space: `n` independent `t`-tuples from `uniformTupleDist t n hn_pos`.
  let RowSample := Fin t → Fin n
  let rDist : FinDist RowSample := uniformTupleDist t n hn_pos
  let ProdSample := Fin n → RowSample
  let pDist : FinDist ProdSample :=
    { wt := fun W => ∏ q : Fin n, rDist.wt (W q)
      nonneg := fun W => Finset.prod_nonneg (fun q _ => rDist.nonneg (W q))
      sum_one := by
        rw [← Fintype.prod_sum (f := fun (_q : Fin n) (f : RowSample) => rDist.wt f)]
        apply Finset.prod_eq_one; intro _ _; exact rDist.sum_one }
  -- Wire sum expectation `= t * ∑ j, C.indeg (C.outputs j) ≤ t * C.wireCount`.
  have hsum_indeg : (∑ j : Fin n, C.indeg (C.outputs j)) ≤ C.wireCount := by
    unfold XORCircuit.wireCount ArbitraryGateCircuit.wireCount ArbitraryGateCircuit.toDiGraph
      DiGraph.edgeCount XORCircuit.toArbitraryGateCircuit XORCircuit.indeg
    rw [Finset.card_filter, Fintype.sum_prod_type]
    dsimp only
    rw [Finset.sum_comm]
    calc ∑ j : Fin n, (Finset.univ.filter (fun u : Fin N => C.edge u (C.outputs j) = true)).card
        = ∑ v ∈ Finset.univ.image C.outputs,
            (Finset.univ.filter (fun u : Fin N => C.edge u v = true)).card :=
          (Finset.sum_image (f := fun v => (Finset.univ.filter (fun u : Fin N => C.edge u v = true)).card)
            (fun a _ b _ h => C.outputs.injective h)).symm
      _ ≤ ∑ v : Fin N, (Finset.univ.filter (fun u : Fin N => C.edge u v = true)).card :=
          Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
      _ = ∑ v : Fin N, ∑ u : Fin N, if C.edge u v = true then 1 else 0 :=
          Finset.sum_congr rfl (fun v _ => Finset.card_filter _ _)
  let wireVal (W : ProdSample) : ℝ :=
    ∑ q : Fin n, ∑ a : Fin t, (C.indeg (C.outputs (W q a)) : ℝ)
  have hE_wire : pDist.expect wireVal ≤ (t : ℝ) * (C.wireCount : ℝ) := by
    have hstep_qa : ∀ (q : Fin n) (a : Fin t),
        pDist.expect (fun W => (C.indeg (C.outputs (W q a)) : ℝ)) =
        (1 / (n : ℝ)) * ∑ j : Fin n, (C.indeg (C.outputs j) : ℝ) := by
      intro q a
      have hmarg_q : pDist.expect (fun W => (C.indeg (C.outputs (W q a)) : ℝ)) =
          rDist.expect (fun f => (C.indeg (C.outputs (f a)) : ℝ)) := by
        unfold FinDist.expect pDist; simp only
        have hrew : ∀ W : ProdSample,
            (∏ q' : Fin n, rDist.wt (W q')) * (C.indeg (C.outputs (W q a)) : ℝ) =
            ∏ q' : Fin n, if q' = q then rDist.wt (W q') * (C.indeg (C.outputs (W q' a)) : ℝ)
              else rDist.wt (W q') := by
          intro W
          rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ q),
              ← Finset.mul_prod_erase _ _ (Finset.mem_univ q)]
          simp only [↓reduceIte]; rw [mul_right_comm]; congr 1
          apply Finset.prod_congr rfl; intro q' hq'; simp [(Finset.mem_erase.mp hq').1]
        simp_rw [hrew]
        rw [← Fintype.prod_sum (f := fun (q' : Fin n) (f : RowSample) =>
          if q' = q then rDist.wt f * (C.indeg (C.outputs (f a)) : ℝ) else rDist.wt f)]
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ q)]
        simp only [↓reduceIte]
        have hone : ∏ q' ∈ Finset.univ.erase q, ∑ f : RowSample,
            (if q' = q then rDist.wt f * (C.indeg (C.outputs (f a)) : ℝ) else rDist.wt f) = 1 := by
          apply Finset.prod_eq_one; intro q' hq'
          simp only [(Finset.mem_erase.mp hq').1, ↓reduceIte]; exact rDist.sum_one
        rw [hone, mul_one]
      rw [hmarg_q]
      unfold FinDist.expect rDist uniformTupleDist; simp only
      have hprod_wt : ∀ f : RowSample, (1 / (n : ℝ) ^ t) = ∏ _a' : Fin t, (1 / (n : ℝ)) := by
        intro _; simp [Finset.prod_const]
      have hrew2 : ∀ f : RowSample,
          (1 / (n : ℝ) ^ t) * (C.indeg (C.outputs (f a)) : ℝ) =
          ∏ a' : Fin t, if a' = a then (1 / (n : ℝ)) * (C.indeg (C.outputs (f a')) : ℝ) else (1 / (n : ℝ)) := by
        intro f; rw [hprod_wt f, ← Finset.mul_prod_erase _ _ (Finset.mem_univ a),
          ← Finset.mul_prod_erase _ _ (Finset.mem_univ a)]
        simp only [↓reduceIte]; rw [mul_right_comm]; congr 1
        apply Finset.prod_congr rfl; intro a' ha'; simp [(Finset.mem_erase.mp ha').1]
      simp_rw [hrew2]
      rw [← Fintype.prod_sum (f := fun (a' : Fin t) (j : Fin n) =>
        if a' = a then (1 / (n : ℝ)) * (C.indeg (C.outputs j) : ℝ) else (1 / (n : ℝ)))]
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ a)]
      simp only [↓reduceIte]
      have hone2 : ∏ a' ∈ Finset.univ.erase a, ∑ j : Fin n,
          (if a' = a then (1 / (n : ℝ)) * (C.indeg (C.outputs j) : ℝ) else (1 / (n : ℝ))) = 1 := by
        apply Finset.prod_eq_one; intro a' ha'
        simp only [(Finset.mem_erase.mp ha').1, ↓reduceIte, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
        field_simp
      rw [hone2, mul_one, ← Finset.mul_sum]
    unfold wireVal
    rw [FinDist.expect_sum]
    calc ∑ q : Fin n, pDist.expect (fun W => ∑ a : Fin t, (C.indeg (C.outputs (W q a)) : ℝ))
        = ∑ q : Fin n, ∑ a : Fin t, pDist.expect (fun W => (C.indeg (C.outputs (W q a)) : ℝ)) :=
          Finset.sum_congr rfl (fun q _ => FinDist.expect_sum _ _ _)
      _ = ∑ _q : Fin n, ∑ _a : Fin t, ((1 / (n : ℝ)) * ∑ j : Fin n, (C.indeg (C.outputs j) : ℝ)) :=
          Finset.sum_congr rfl (fun q _ => Finset.sum_congr rfl (fun a _ => hstep_qa q a))
      _ = (t : ℝ) * ∑ j : Fin n, (C.indeg (C.outputs j) : ℝ) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp
      _ ≤ (t : ℝ) * (C.wireCount : ℝ) :=
          mul_le_mul_of_nonneg_left (by exact_mod_cast hsum_indeg) (Nat.cast_nonneg t)
  -- Markov tail: `Pr[wireVal W > 4 * t * C.wireCount] ≤ 1 / 4`.
  have hprob_wire : pDist.prob (fun W => 4 * (t : ℝ) * (C.wireCount : ℝ) < wireVal W) ≤ 1 / 4 := by
    by_cases hw0 : C.wireCount = 0
    · have hzero : ∀ W : ProdSample, wireVal W = 0 := by
        intro W
        have hind0 : ∀ j : Fin n, C.indeg (C.outputs j) = 0 := fun j => by
          have := Finset.single_le_sum (f := fun j => C.indeg (C.outputs j))
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
          omega
        unfold wireVal; apply Finset.sum_eq_zero; intro q _
        apply Finset.sum_eq_zero; intro a _; simp [hind0 (W q a)]
      have h0 : pDist.prob (fun W => 4 * (t : ℝ) * (C.wireCount : ℝ) < wireVal W) = 0 := by
        unfold FinDist.prob
        have hfilt : Finset.univ.filter (fun W : ProdSample =>
            4 * (t : ℝ) * (C.wireCount : ℝ) < wireVal W) = ∅ := by
          ext W; simp [hw0, hzero W]
        rw [hfilt]; simp
      rw [h0]; norm_num
    · have hw_pos : (0 : ℝ) < (C.wireCount : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hw0
      have hthr_pos : (0 : ℝ) < 4 * (t : ℝ) * (C.wireCount : ℝ) := by positivity
      have hmono : pDist.prob (fun W => 4 * (t : ℝ) * (C.wireCount : ℝ) < wireVal W) ≤
          pDist.prob (fun W => 4 * (t : ℝ) * (C.wireCount : ℝ) ≤ wireVal W) := by
        unfold FinDist.prob
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro W hW; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hW ⊢; exact le_of_lt hW
        · intro W _ _; exact pDist.nonneg W
      have hwire_nn : ∀ W : ProdSample, 0 ≤ wireVal W :=
        fun W => Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _))
      have hmark := pDist.markov_ineq (f := wireVal) hwire_nn hthr_pos
      calc _ ≤ pDist.expect wireVal / (4 * (t : ℝ) * (C.wireCount : ℝ)) := hmono.trans hmark
        _ ≤ ((t : ℝ) * (C.wireCount : ℝ)) / (4 * (t : ℝ) * (C.wireCount : ℝ)) :=
            div_le_div_of_nonneg_right hE_wire (le_of_lt hthr_pos)
        _ = 1 / 4 := by field_simp
  -- For each nonzero `x`, upper Chernoff shows `Pr[miss > ε * n] ≤ (1 / 4) ^ n`.
  let NonZero : Finset (Fin m → Bool) := Finset.univ.filter (fun x => 1 ≤ hammingWeight x)
  have hNZ_lt : NonZero.card < 2 ^ m := by
    have hnot : (fun _ : Fin m => false) ∉ NonZero := by
      simp only [NonZero, Finset.mem_filter, Finset.mem_univ, true_and]
      have hz : hammingWeight (fun _ : Fin m => false) = 0 := by simp [hammingWeight]
      omega
    have hss : NonZero ⊂ Finset.univ := Finset.ssubset_iff_of_subset (Finset.subset_univ _) |>.mpr
      ⟨fun _ => false, Finset.mem_univ _, hnot⟩
    simpa [Finset.card_univ] using Finset.card_lt_card hss
  have hfail_x : ∀ x ∈ NonZero,
      pDist.prob (fun W =>
        ((Finset.univ.filter (fun q : Fin n => ∃ a : Fin t, C.eval x (W q a) = true)).card : ℝ) <
          (1 - ε) * (n : ℝ)) ≤ (1 / 4 : ℝ) ^ n := by
    intro x hx
    have hx1 : 1 ≤ hammingWeight x := (Finset.mem_filter.mp hx).2
    have hcx := hwt x hx1
    let MissSet : Finset (Fin n) := Finset.univ.filter (fun j : Fin n => C.eval x j = false)
    have hMiss_card : (MissSet.card : ℝ) ≤ (1 - δ) * (n : ℝ) := by
      have hsplit : (Finset.univ.filter (fun j : Fin n => C.eval x j = true)).card + MissSet.card = n := by
        have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
          (p := fun j : Fin n => C.eval x j = true)
        have hEq : Finset.univ.filter (fun j : Fin n => ¬ C.eval x j = true) = MissSet := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, MissSet]
          cases C.eval x j <;> decide
        rw [hEq] at h; simpa using h
      have h1 : (hammingWeight (C.eval x) : ℝ) + (MissSet.card : ℝ) = (n : ℝ) := by
        unfold hammingWeight; exact_mod_cast hsplit
      linarith
    let missRow (f : RowSample) : Bool := decide (∀ a : Fin t, f a ∈ MissSet)
    let pM : ℝ := rDist.prob (fun f => missRow f = true)
    have hpM_eq : pM = ((MissSet.card : ℝ) / (n : ℝ)) ^ t := by
      unfold pM FinDist.prob rDist uniformTupleDist
      have hcard : (Finset.univ.filter (fun f : RowSample => missRow f = true)).card = MissSet.card ^ t := by
        have hbij : (Finset.univ.filter (fun f : RowSample => missRow f = true)).card =
            Fintype.card (Fin t → MissSet) := by
          refine Finset.card_bij (fun f hf a => ⟨f a, by
            have := (Finset.mem_filter.mp hf).2
            simp only [missRow, decide_eq_true_eq] at this; exact this a⟩) ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro f₁ _ f₂ _ heq; funext a; exact congrArg Subtype.val (congrFun heq a)
          · intro g _
            refine ⟨fun a => (g a).val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by funext a; rfl⟩
            simp only [missRow, decide_eq_true_eq]; exact fun a => (g a).property
        rw [hbij, Fintype.card_fun, Fintype.card_coe, Fintype.card_fin]
      rw [Finset.sum_const, hcard, nsmul_eq_mul, Nat.cast_pow, div_pow]; ring
    have hpM_le : pM ≤ (1 - δ) ^ t := by
      rw [hpM_eq]
      have h1 : (MissSet.card : ℝ) / (n : ℝ) ≤ 1 - δ := (div_le_iff₀ hn_rpos).mpr hMiss_card
      exact pow_le_pow_left₀ (by positivity) h1 t
    have hpM0 : 0 ≤ pM := rDist.prob_nonneg _
    have hpM1 : pM ≤ 1 := rDist.prob_le_one _
    -- Push forward to `bernoulliProdIndepDist n (fun _ => pM)`!
    let bDist := bernoulliProdIndepDist n (fun _ => pM) (fun _ => hpM0) (fun _ => hpM1)
    have hpush : pDist.prob (fun W =>
        ((Finset.univ.filter (fun q : Fin n => ∃ a : Fin t, C.eval x (W q a) = true)).card : ℝ) <
          (1 - ε) * (n : ℝ)) =
        bDist.prob (fun ω => ε * (n : ℝ) < ((Finset.univ.filter (fun q : Fin n => ω q = true)).card : ℝ)) := by
      have hev_iff : ∀ W : ProdSample,
          (((Finset.univ.filter (fun q : Fin n => ∃ a : Fin t, C.eval x (W q a) = true)).card : ℝ) <
            (1 - ε) * (n : ℝ)) ↔
          (ε * (n : ℝ) < ((Finset.univ.filter (fun q : Fin n => missRow (W q) = true)).card : ℝ)) := by
        intro W
        have hsplit : (Finset.univ.filter (fun q : Fin n => ∃ a : Fin t, C.eval x (W q a) = true)).card +
            (Finset.univ.filter (fun q : Fin n => missRow (W q) = true)).card = n := by
          have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
            (p := fun q : Fin n => ∃ a : Fin t, C.eval x (W q a) = true)
          have hEq : Finset.univ.filter (fun q : Fin n => ¬ ∃ a : Fin t, C.eval x (W q a) = true) =
              Finset.univ.filter (fun q : Fin n => missRow (W q) = true) := by
            ext q; simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_exists, missRow,
              MissSet, decide_eq_true_eq, Bool.eq_false_iff]
          rw [hEq] at h; simpa using h
        have hr : ((Finset.univ.filter (fun q : Fin n => ∃ a : Fin t, C.eval x (W q a) = true)).card : ℝ) +
            ((Finset.univ.filter (fun q : Fin n => missRow (W q) = true)).card : ℝ) = (n : ℝ) := by
          exact_mod_cast hsplit
        constructor <;> intro h <;> linarith
      unfold FinDist.prob
      have hfilt_eq : Finset.univ.filter (fun W : ProdSample =>
          ((Finset.univ.filter (fun q : Fin n => ∃ a : Fin t, C.eval x (W q a) = true)).card : ℝ) <
            (1 - ε) * (n : ℝ)) =
          Finset.univ.filter (fun W : ProdSample =>
            ε * (n : ℝ) < ((Finset.univ.filter (fun q : Fin n => missRow (W q) = true)).card : ℝ)) := by
        ext W; simp [hev_iff W]
      rw [hfilt_eq]
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun W : ProdSample => fun q => missRow (W q))
        (t := (Finset.univ : Finset (Fin n → Bool)).filter (fun ω =>
          ε * (n : ℝ) < ((Finset.univ.filter (fun q : Fin n => ω q = true)).card : ℝ)))
        (fun W hW => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hW ⊢; exact hW)]
      apply Finset.sum_congr rfl; intro ω hω
      have hfib : (Finset.univ.filter (fun W : ProdSample =>
          ε * (n : ℝ) < ((Finset.univ.filter (fun q : Fin n => missRow (W q) = true)).card : ℝ))).filter
          (fun W => (fun q => missRow (W q)) = ω) =
          Finset.univ.filter (fun W : ProdSample => ∀ q : Fin n, missRow (W q) = ω q) := by
        ext W; simp only [Finset.mem_filter, Finset.mem_univ, true_and, funext_iff]
        exact ⟨fun h => h.2, fun h => ⟨by
          have hfeq : Finset.univ.filter (fun q : Fin n => missRow (W q) = true) =
              Finset.univ.filter (fun q : Fin n => ω q = true) := by ext q; simp [h q]
          rw [hfeq]; exact (Finset.mem_filter.mp hω).2, h⟩⟩
      rw [hfib]
      have hrew : ∑ W ∈ Finset.univ.filter (fun W : ProdSample => ∀ q : Fin n, missRow (W q) = ω q),
          pDist.wt W =
          ∑ W : ProdSample, ∏ q : Fin n, if missRow (W q) = ω q then rDist.wt (W q) else 0 := by
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl; intro W _
        by_cases hall : ∀ q : Fin n, missRow (W q) = ω q
        · rw [ite_eq_left_iff.mpr (fun hn => absurd hall hn)]
          dsimp only [pDist]
          apply Finset.prod_congr rfl; intro q _; simp [hall q]
        · rw [ite_eq_right_iff.mpr (fun hp => absurd hp hall)]
          push Not at hall; rcases hall with ⟨q₀, hq₀⟩
          symm; exact Finset.prod_eq_zero (Finset.mem_univ q₀) (by simp [hq₀])
      rw [hrew, ← Fintype.prod_sum (f := fun (q : Fin n) (f : RowSample) =>
        if missRow f = ω q then rDist.wt f else 0)]
      unfold bDist bernoulliProdIndepDist; simp only
      apply Finset.prod_congr rfl; intro q _
      rw [← Finset.sum_filter]
      cases hωq : ω q
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hnot := rDist.prob_not (fun f => missRow f = true)
        unfold pM FinDist.prob at hnot ⊢
        have hfilt : Finset.univ.filter (fun f : RowSample => missRow f = false) =
            Finset.univ.filter (fun f : RowSample => ¬ missRow f = true) := by ext f; cases missRow f <;> simp
        rw [hfilt]; linarith
      · simp only [↓reduceIte]; rfl
    rw [hpush]
    by_cases hpM_zero : pM = 0
    · -- If `pM = 0`, every `ω` with `ω q = true` has weight `0`, so `bDist.prob = 0 ≤ (1/4)^n`!
      have h0 : bDist.prob (fun ω =>
          ε * (n : ℝ) < ((Finset.univ.filter (fun q : Fin n => ω q = true)).card : ℝ)) = 0 := by
        unfold FinDist.prob
        apply Finset.sum_eq_zero; intro ω hω
        have hpos : 0 < (Finset.univ.filter (fun q : Fin n => ω q = true)).card := by
          by_contra hle; have hz : (Finset.univ.filter (fun q : Fin n => ω q = true)).card = 0 := by omega
          have hgt := (Finset.mem_filter.mp hω).2; rw [hz, Nat.cast_zero] at hgt; linarith [mul_pos hε0 hn_rpos]
        obtain ⟨q₀, hq₀⟩ := Finset.card_pos.mp hpos
        have hωq : ω q₀ = true := (Finset.mem_filter.mp hq₀).2
        unfold bDist bernoulliProdIndepDist; simp only
        exact Finset.prod_eq_zero (Finset.mem_univ q₀) (by simp [hωq, hpM_zero])
      rw [h0]; positivity
    · have hpM_pos : 0 < pM := lt_of_le_of_ne hpM0 (Ne.symm hpM_zero)
      let η : ℝ := ε / pM - 1
      have hη_pos : 0 < η := by
        have : pM < ε := lt_of_le_of_lt hpM_le (by linarith)
        unfold η; rw [sub_pos, one_lt_div hpM_pos]; exact this
      have hch := lemma35_chernoff_upper (M := n) (p := fun _ => pM) (fun _ => hpM0) (fun _ => hpM1) hη_pos
      have hμ : (∑ _q : Fin n, pM) = (n : ℝ) * pM := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have h1η : 1 + η = ε / pM := by unfold η; ring
      have hprod_eq : (1 + η) * (∑ _q : Fin n, pM) = ε * (n : ℝ) := by
        rw [h1η, hμ]; field_simp
      have hsub : bDist.prob (fun ω => ε * (n : ℝ) < ((Finset.univ.filter (fun q : Fin n => ω q = true)).card : ℝ)) ≤
          bDist.prob (fun ω => (1 + η) * (∑ _q : Fin n, pM) ≤
            ∑ q : Fin n, if ω q = true then (1 : ℝ) else 0) := by
        unfold FinDist.prob
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro ω hω; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω ⊢
          rw [hprod_eq, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
          exact le_of_lt hω
        · intro ω _ _; exact bDist.nonneg ω
      have hbound : (Real.exp 1 / (1 + η)) ^ ((1 + η) * (∑ _q : Fin n, pM)) ≤ (1 / 4 : ℝ) ^ n := by
        rw [hprod_eq, h1η]
        have hbase : Real.exp 1 / (ε / pM) ≤ (1 / 4 : ℝ) ^ (1 / ε) := by
          have h1 : Real.exp 1 / (ε / pM) = (Real.exp 1 / ε) * pM := by field_simp
          rw [h1]
          have h2 : (Real.exp 1 / ε) * pM ≤ (Real.exp 1 / ε) * ((ε / Real.exp 1) * (1 / 4 : ℝ) ^ (1 / ε)) :=
            mul_le_mul_of_nonneg_left (hpM_le.trans (le_of_lt hp_lt_thr)) (by positivity)
          have h3 : (Real.exp 1 / ε) * ((ε / Real.exp 1) * (1 / 4 : ℝ) ^ (1 / ε)) = (1 / 4 : ℝ) ^ (1 / ε) := by
            have hene : Real.exp 1 ≠ 0 := ne_of_gt (Real.exp_pos 1)
            have hεne : ε ≠ 0 := ne_of_gt hε0
            field_simp
          linarith
        calc (Real.exp 1 / (ε / pM)) ^ (ε * (n : ℝ))
            ≤ ((1 / 4 : ℝ) ^ (1 / ε)) ^ (ε * (n : ℝ)) :=
              Real.rpow_le_rpow (by positivity) hbase (by positivity)
          _ = (1 / 4 : ℝ) ^ ((1 / ε) * (ε * (n : ℝ))) := (Real.rpow_mul (by norm_num) _ _).symm
          _ = (1 / 4 : ℝ) ^ (n : ℝ) := by congr 1; field_simp
          _ = (1 / 4 : ℝ) ^ n := Real.rpow_natCast _ n
      exact hsub.trans ((hch.1.trans hch.2).trans hbound)
  -- Union bound: `Pr[wire > 4 t w] + ∑_{x ∈ NonZero} Pr[fail x] ≤ 1/4 + 2^m * (1/4)^n ≤ 1/4 + 1/2 = 3/4 < 1`!
  have hbad_lt1 : pDist.prob (fun W => 4 * (t : ℝ) * (C.wireCount : ℝ) < wireVal W ∨
      ∃ x ∈ NonZero, ((Finset.univ.filter (fun q : Fin n => ∃ a : Fin t, C.eval x (W q a) = true)).card : ℝ) <
        (1 - ε) * (n : ℝ)) < 1 := by
    have h1 := pDist.prob_or_le (fun W => 4 * (t : ℝ) * (C.wireCount : ℝ) < wireVal W)
      (fun W => ∃ x ∈ NonZero,
        ((Finset.univ.filter (fun q : Fin n => ∃ a : Fin t, C.eval x (W q a) = true)).card : ℝ) <
          (1 - ε) * (n : ℝ))
    have h2 : pDist.prob (fun W => ∃ x ∈ NonZero,
        ((Finset.univ.filter (fun q : Fin n => ∃ a : Fin t, C.eval x (W q a) = true)).card : ℝ) <
          (1 - ε) * (n : ℝ)) ≤
        ∑ x ∈ NonZero, pDist.prob (fun W =>
          ((Finset.univ.filter (fun q : Fin n => ∃ a : Fin t, C.eval x (W q a) = true)).card : ℝ) <
            (1 - ε) * (n : ℝ)) := by
      rw [FinDist.prob_eq_expect_ite]; simp_rw [FinDist.prob_eq_expect_ite]; rw [← FinDist.expect_sum]
      apply FinDist.expect_mono; intro W
      by_cases hex : ∃ x ∈ NonZero,
          ((Finset.univ.filter (fun q : Fin n => ∃ a : Fin t, C.eval x (W q a) = true)).card : ℝ) <
            (1 - ε) * (n : ℝ)
      · simp only [hex, ↓reduceIte]; rcases hex with ⟨x₀, hx₀, hlt⟩
        calc (1 : ℝ) = (if ((Finset.univ.filter (fun q : Fin n => ∃ a : Fin t, C.eval x₀ (W q a) = true)).card : ℝ) <
              (1 - ε) * (n : ℝ) then (1 : ℝ) else 0) := by simp [hlt]
          _ ≤ _ := Finset.single_le_sum (f := fun x =>
              if ((Finset.univ.filter (fun q : Fin n => ∃ a : Fin t, C.eval x (W q a) = true)).card : ℝ) <
                (1 - ε) * (n : ℝ) then (1 : ℝ) else 0) (fun _ _ => by split_ifs <;> norm_num) hx₀
      · simp only [hex, ↓reduceIte]; exact Finset.sum_nonneg (fun _ _ => by split_ifs <;> norm_num)
    have hsum_code : ∑ x ∈ NonZero, pDist.prob (fun W =>
        ((Finset.univ.filter (fun q : Fin n => ∃ a : Fin t, C.eval x (W q a) = true)).card : ℝ) <
          (1 - ε) * (n : ℝ)) ≤ 1 / 2 := by
      have hNZ_le : (NonZero.card : ℝ) ≤ (2 : ℝ) ^ n := by
        have h1 : NonZero.card ≤ 2 ^ n := (le_of_lt hNZ_lt).trans (Nat.pow_le_pow_right (by omega) hmn)
        exact_mod_cast h1
      calc _ ≤ ∑ _x ∈ NonZero, (1 / 4 : ℝ) ^ n := Finset.sum_le_sum hfail_x
        _ = (NonZero.card : ℝ) * (1 / 4 : ℝ) ^ n := by simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (2 : ℝ) ^ n * (1 / 4 : ℝ) ^ n := mul_le_mul_of_nonneg_right hNZ_le (by positivity)
        _ = (1 / 2 : ℝ) ^ n := by rw [← mul_pow]; norm_num
        _ ≤ (1 / 2 : ℝ) ^ 1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hn_pos
        _ = 1 / 2 := pow_one _
    linarith
  have hex_W : ∃ W₀ : ProdSample, ¬ (4 * (t : ℝ) * (C.wireCount : ℝ) < wireVal W₀ ∨
      ∃ x ∈ NonZero, ((Finset.univ.filter (fun q : Fin n => ∃ a : Fin t, C.eval x (W₀ q a) = true)).card : ℝ) <
        (1 - ε) * (n : ℝ)) := by
    by_contra hno; push Not at hno
    have hprob1 : pDist.prob (fun W => 4 * (t : ℝ) * (C.wireCount : ℝ) < wireVal W ∨
        ∃ x ∈ NonZero, ((Finset.univ.filter (fun q : Fin n => ∃ a : Fin t, C.eval x (W q a) = true)).card : ℝ) <
          (1 - ε) * (n : ℝ)) = 1 := by
      unfold FinDist.prob
      have hfilt : Finset.univ.filter (fun W : ProdSample => 4 * (t : ℝ) * (C.wireCount : ℝ) < wireVal W ∨
          ∃ x ∈ NonZero, ((Finset.univ.filter (fun q : Fin n => ∃ a : Fin t, C.eval x (W q a) = true)).card : ℝ) <
            (1 - ε) * (n : ℝ)) = Finset.univ := by
        ext W; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; exact hno W
      rw [hfilt]; exact pDist.sum_one
    linarith
  rcases hex_W with ⟨W₀, hW₀⟩
  push Not at hW₀
  refine ⟨W₀, fun x hx1 => hW₀.2 x (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx1⟩), ?_⟩
  have hr : ((∑ q : Fin n, ∑ a : Fin t, C.indeg (C.outputs (W₀ q a)) : Nat) : ℝ) ≤
      ((4 * t * C.wireCount : Nat) : ℝ) := by
    have h1 := hW₀.1
    unfold wireVal at h1
    push_cast at h1 ⊢
    linarith
  exact_mod_cast hr

/-- **`k`-Resilient Boolean Function (`[CGH+ 85]`):**
A map `f : {0,1}^n → {0,1}^m` is `k`-resilient if for every subset `Fix : Finset (Fin n)` of at most
`k` fixed coordinates and every fixed assignment `c : Fin n → Bool` on `Fix`, when the remaining
coordinates `Free = Finset.univ \ Fix` are drawn uniformly at random, `f` outputs every `y ∈ {0,1}^m`
with exact probability `1 / 2 ^ m`. -/
def IsResilient {n m : Nat} (f : (Fin n → Bool) → (Fin m → Bool)) (k : Nat) : Prop :=
  ∀ (Fix : Finset (Fin n)) (_hFix : Fix.card ≤ k) (c : Fin n → Bool) (y : Fin m → Bool),
    ((Finset.univ.filter (fun z : {j : Fin n // j ∉ Fix} → Bool =>
      f (fun j => if hj : j ∈ Fix then c j else z ⟨j, hj⟩) = y)).card : ℝ) /
      ((2 : ℝ) ^ (n - Fix.card)) = 1 / ((2 : ℝ) ^ m)

/-- **Fact 32 (Transpose of a Linear Code Is Resilient, `[CGH+ 85]` / GKPV 2012/2013):**
If `C : XORCircuit m n N` computes an `[n, m, D]` linear code (every nonzero `x` has
`D ≤ hammingWeight (C.eval x)`), then its transpose `C.transpose.eval : {0,1}^n → {0,1}^m` is
`k`-resilient for every `k < D` (i.e., `(D - 1)`-resilient). Proved via `XORCircuit.transpose_dot_eq`
and binary Walsh–Fourier character orthogonality (`AKS87ExpanderWalkHittingCore.sum_chi`). -/
theorem fact32_transpose_resilient {m n N D k : Nat} (C : XORCircuit m n N)
    (hdist : ∀ x : Fin m → Bool, 1 ≤ hammingWeight x → D ≤ hammingWeight (C.eval x))
    (hk : k < D) :
    IsResilient C.transpose.eval k := by
  classical
  intro Fix hFix c y
  let FreeType := {j : Fin n // j ∉ Fix}
  let patch (z : FreeType → Bool) : Fin n → Bool := fun j => if hj : j ∈ Fix then c j else z ⟨j, hj⟩
  let patchZ2 (z : FreeType → Bool) : Fin n → ZMod 2 := fun j => boolToZ2 (patch z j)
  let yZ2 : PNP.AKS87ExpanderWalkHittingCore.Cube m := fun i => boolToZ2 (y i)
  -- Character sum: `∑ a : Cube m, chi a (out + yZ2) = if out = yZ2 then 2^m else 0`.
  have hchar_ind : ∀ z : FreeType → Bool,
      (∑ a : PNP.AKS87ExpanderWalkHittingCore.Cube m,
        PNP.AKS87ExpanderWalkHittingCore.chi a (C.transpose.evalZ2 (patchZ2 z) + yZ2)) =
      if C.transpose.eval (patch z) = y then (2 : ℝ) ^ m else 0 := by
    intro z
    have hcomm : (∑ a : PNP.AKS87ExpanderWalkHittingCore.Cube m,
        PNP.AKS87ExpanderWalkHittingCore.chi a (C.transpose.evalZ2 (patchZ2 z) + yZ2)) =
        ∑ a : PNP.AKS87ExpanderWalkHittingCore.Cube m,
          PNP.AKS87ExpanderWalkHittingCore.chi (C.transpose.evalZ2 (patchZ2 z) + yZ2) a :=
      Finset.sum_congr rfl (fun a _ => PNP.AKS87ExpanderWalkHittingCore.chi_comm a _)
    rw [hcomm, PNP.AKS87ExpanderWalkHittingCore.sum_chi]
    have hiff : C.transpose.evalZ2 (patchZ2 z) + yZ2 = 0 ↔ C.transpose.eval (patch z) = y := by
      constructor
      · intro h0; funext i
        have hi := congrFun h0 i
        simp only [Pi.add_apply, Pi.zero_apply, yZ2] at hi
        rw [XORCircuit.eval_eq_z2ToBool]
        change z2ToBool (C.transpose.evalZ2 (patchZ2 z) i) = y i
        cases hy : y i <;>
          rcases z2_eq_zero_or_one (C.transpose.evalZ2 (patchZ2 z) i) with hv | hv <;>
          simp [hy, hv, boolToZ2, z2ToBool] at hi ⊢
      · intro heq; funext i
        simp only [Pi.add_apply, Pi.zero_apply, yZ2]
        have hi := congrFun heq i
        rw [XORCircuit.eval_eq_z2ToBool] at hi
        change z2ToBool (C.transpose.evalZ2 (patchZ2 z) i) = y i at hi
        rcases z2_eq_zero_or_one (C.transpose.evalZ2 (patchZ2 z) i) with hv | hv
        · simp [hv, ← hi, boolToZ2, z2ToBool]
        · simp [hv, ← hi, boolToZ2, z2ToBool]; decide
    by_cases h : C.transpose.eval (patch z) = y
    · simp [h, hiff.mpr h]
    · have hne : C.transpose.evalZ2 (patchZ2 z) + yZ2 ≠ 0 := fun h0 => h (hiff.mp h0)
      simp [h, hne]
  -- For every nonzero `a : Cube m`, `C.evalZ2 a` has weight `≥ D > Fix.card`, hence hits some `j₀ ∉ Fix`!
  have hzero_a : ∀ a : PNP.AKS87ExpanderWalkHittingCore.Cube m, a ≠ 0 →
      (∑ z : FreeType → Bool,
        PNP.AKS87ExpanderWalkHittingCore.chi a (C.transpose.evalZ2 (patchZ2 z) + yZ2)) = 0 := by
    intro a ha
    let aBool : Fin m → Bool := fun i => z2ToBool (a i)
    have ha_wt : 1 ≤ hammingWeight aBool := by
      obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp ha
      have ha1 : a i₀ = 1 := by rcases z2_eq_zero_or_one (a i₀) with h | h; exact absurd h hi₀; exact h
      exact Finset.card_pos.mpr ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [aBool, ha1, z2ToBool]⟩⟩
    have hCa_wt : D ≤ hammingWeight (C.eval aBool) := hdist aBool ha_wt
    have hsupp_gt : Fix.card < (Finset.univ.filter (fun j : Fin n => C.eval aBool j = true)).card := by
      unfold hammingWeight at hCa_wt; omega
    obtain ⟨j₀, hj₀_mem, hj₀_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hsupp_gt
    have hj₀_one : C.evalZ2 a j₀ = 1 := by
      have htr := (Finset.mem_filter.mp hj₀_mem).2
      rw [XORCircuit.eval_eq_z2ToBool] at htr
      have hba : (fun i => boolToZ2 (aBool i)) = a := funext (fun i => boolToZ2_z2ToBool (a i))
      rw [hba] at htr
      rcases z2_eq_zero_or_one (C.evalZ2 a j₀) with h0 | h1
      · simp [h0, z2ToBool] at htr
      · exact h1
    let j0 : FreeType := ⟨j₀, hj₀_not⟩
    -- Involution flipping coordinate `j0` negates `chi a (C.transpose.evalZ2 (patchZ2 z) + yZ2)`.
    let flip : (FreeType → Bool) ≃ (FreeType → Bool) :=
      { toFun := fun z u => if u = j0 then !(z u) else z u
        invFun := fun z u => if u = j0 then !(z u) else z u
        left_inv := fun z => by funext u; by_cases hu : u = j0 <;> simp [hu]
        right_inv := fun z => by funext u; by_cases hu : u = j0 <;> simp [hu] }
    have hneg : ∀ z : FreeType → Bool,
        PNP.AKS87ExpanderWalkHittingCore.chi a (C.transpose.evalZ2 (patchZ2 (flip z)) + yZ2) =
        - PNP.AKS87ExpanderWalkHittingCore.chi a (C.transpose.evalZ2 (patchZ2 z) + yZ2) := by
      intro z
      have hdot_diff : PNP.AKS87ExpanderWalkHittingCore.dot a (C.transpose.evalZ2 (patchZ2 (flip z))) =
          PNP.AKS87ExpanderWalkHittingCore.dot a (C.transpose.evalZ2 (patchZ2 z)) + 1 := by
        unfold PNP.AKS87ExpanderWalkHittingCore.dot
        rw [← C.transpose_dot_eq a (patchZ2 (flip z)), ← C.transpose_dot_eq a (patchZ2 z)]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀),
            ← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]
        have hrest : ∑ j ∈ Finset.univ.erase j₀, C.evalZ2 a j * patchZ2 (flip z) j =
            ∑ j ∈ Finset.univ.erase j₀, C.evalZ2 a j * patchZ2 z j := by
          apply Finset.sum_congr rfl; intro j hj
          have hne : j ≠ j₀ := (Finset.mem_erase.mp hj).1
          have hp_eq : patchZ2 (flip z) j = patchZ2 z j := by
            by_cases hj_fix : j ∈ Fix
            · simp [patchZ2, patch, hj_fix]
            · have hj_ne : (⟨j, hj_fix⟩ : FreeType) ≠ j0 := fun h => hne (congrArg Subtype.val h)
              simp [patchZ2, patch, flip, hj_fix, hj_ne]
          rw [hp_eq]
        rw [hrest, hj₀_one, one_mul, one_mul]
        have hflip_j0 : patchZ2 (flip z) j₀ = patchZ2 z j₀ + 1 := by
          dsimp only [patchZ2, patch]
          simp only [hj₀_not, ↓reduceDIte]
          have hfj0 : flip z j0 = !(z j0) := by simp [flip]
          change boolToZ2 (flip z j0) = boolToZ2 (z j0) + 1
          rw [hfj0]
          rcases Bool.dichotomy (z j0) with hb | hb <;> (rw [hb]; decide)
        rw [hflip_j0]; ring
      unfold PNP.AKS87ExpanderWalkHittingCore.chi
      rw [PNP.AKS87ExpanderWalkHittingCore.dot_add_right, PNP.AKS87ExpanderWalkHittingCore.dot_add_right,
        hdot_diff]
      have hrew : PNP.AKS87ExpanderWalkHittingCore.dot a (C.transpose.evalZ2 (patchZ2 z)) + 1 +
          PNP.AKS87ExpanderWalkHittingCore.dot a yZ2 =
          (PNP.AKS87ExpanderWalkHittingCore.dot a (C.transpose.evalZ2 (patchZ2 z)) +
            PNP.AKS87ExpanderWalkHittingCore.dot a yZ2) + 1 := by ring
      rw [hrew, PNP.AKS87ExpanderWalkHittingCore.sgn_add, PNP.AKS87ExpanderWalkHittingCore.sgn_one]
      ring
    have hsum_eq : (∑ z : FreeType → Bool,
        PNP.AKS87ExpanderWalkHittingCore.chi a (C.transpose.evalZ2 (patchZ2 z) + yZ2)) =
        - ∑ z : FreeType → Bool,
          PNP.AKS87ExpanderWalkHittingCore.chi a (C.transpose.evalZ2 (patchZ2 z) + yZ2) := by
      calc _ = ∑ z : FreeType → Bool,
              PNP.AKS87ExpanderWalkHittingCore.chi a (C.transpose.evalZ2 (patchZ2 (flip z)) + yZ2) :=
            (Fintype.sum_equiv flip _ _ (fun _ => rfl)).symm
        _ = ∑ z : FreeType → Bool,
              - PNP.AKS87ExpanderWalkHittingCore.chi a (C.transpose.evalZ2 (patchZ2 z) + yZ2) :=
            Finset.sum_congr rfl (fun z _ => hneg z)
        _ = - _ := by simp [Finset.sum_neg_distrib]
    linarith
  -- Sum `hchar_ind` over all `z : FreeType → Bool` and swap sums!
  have htot : ((Finset.univ.filter (fun z : FreeType → Bool => C.transpose.eval (patch z) = y)).card : ℝ) *
      (2 : ℝ) ^ m = (2 : ℝ) ^ (n - Fix.card) := by
    have hcard_free : Fintype.card (FreeType → Bool) = 2 ^ (n - Fix.card) := by
      rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe]
    calc ((Finset.univ.filter (fun z : FreeType → Bool => C.transpose.eval (patch z) = y)).card : ℝ) *
            (2 : ℝ) ^ m
        = ∑ z : FreeType → Bool, if C.transpose.eval (patch z) = y then (2 : ℝ) ^ m else 0 := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      _ = ∑ z : FreeType → Bool, ∑ a : PNP.AKS87ExpanderWalkHittingCore.Cube m,
            PNP.AKS87ExpanderWalkHittingCore.chi a (C.transpose.evalZ2 (patchZ2 z) + yZ2) :=
          Finset.sum_congr rfl (fun z _ => (hchar_ind z).symm)
      _ = ∑ a : PNP.AKS87ExpanderWalkHittingCore.Cube m, ∑ z : FreeType → Bool,
            PNP.AKS87ExpanderWalkHittingCore.chi a (C.transpose.evalZ2 (patchZ2 z) + yZ2) := Finset.sum_comm
      _ = ∑ z : FreeType → Bool,
            PNP.AKS87ExpanderWalkHittingCore.chi 0 (C.transpose.evalZ2 (patchZ2 z) + yZ2) := by
          rw [Finset.sum_eq_single (0 : PNP.AKS87ExpanderWalkHittingCore.Cube m)]
          · intro a _ ha; exact hzero_a a ha
          · intro h0; exact absurd (Finset.mem_univ _) h0
      _ = (2 : ℝ) ^ (n - Fix.card) := by
          simp only [PNP.AKS87ExpanderWalkHittingCore.chi_zero_left, Finset.sum_const,
            Finset.card_univ, hcard_free, nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat]
  have h2r : (0 : ℝ) < (2 : ℝ) ^ (n - Fix.card) := by positivity
  have h2m : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  rw [div_eq_div_iff (ne_of_gt h2r) (ne_of_gt h2m), one_mul]
  exact htot

/-- **Corollary 33 (Depth-`d`, `w`-Wire Resilient `XORCircuit` from a Depth-`d` XOR Code, GKPV 2012/2013):**
Any depth-`d`, `w`-wire `XORCircuit m n N` computing a `(ρ, δ)`-good code yields a depth-`d`, `w`-wire
`XORCircuit n m N` (`C.transpose`) whose Boolean evaluation is `k`-resilient for every `k < δ * n`. -/
theorem corollary33_depth_d_resilient_xor {m n N d : Nat} {ρ δ : ℝ}
    (C : XORCircuit m n N) (hdep : C.HasDepth d)
    (hgood : IsGoodCode C.toArbitraryGateCircuit.eval ρ δ) :
    C.transpose.HasDepth d ∧ C.transpose.wireCount = C.wireCount ∧
    (∀ k : Nat, (k : ℝ) < δ * (n : ℝ) → IsResilient C.transpose.eval k) := by
  refine ⟨C.transpose_hasDepth hdep, C.transpose_wireCount, fun k hk => ?_⟩
  have hD : ∀ x : Fin m → Bool, 1 ≤ hammingWeight x → Nat.ceil (δ * (n : ℝ)) ≤ hammingWeight (C.eval x) := by
    intro x hx1
    have hne : x ≠ (fun _ => false) := by
      intro h0; subst h0; simp [hammingWeight] at hx1
    have hd := hgood.2 x (fun _ => false) hne
    have hzero : C.toArbitraryGateCircuit.eval (fun _ => false) = fun _ => false := by
      funext j
      change C.eval (fun _ => false) j = false
      rw [XORCircuit.eval_eq_z2ToBool]
      have hz0 : (fun _ : Fin m => boolToZ2 false) = fun _ => 0 := by funext _; rfl
      rw [hz0]
      change z2ToBool (C.evalValZ2 (fun _ => 0) (C.outputs j)) = false
      rw [C.evalValZ2_zero]; rfl
    have heq : hammingDist (C.toArbitraryGateCircuit.eval x) (C.toArbitraryGateCircuit.eval (fun _ => false)) =
        hammingWeight (C.eval x) := by
      rw [hzero]; unfold hammingDist hammingWeight; congr 1; ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      change (C.eval x j ≠ false) ↔ (C.eval x j = true); cases C.eval x j <;> decide
    rw [heq] at hd
    exact Nat.ceil_le.mpr hd
  have hk_lt : k < Nat.ceil (δ * (n : ℝ)) := by
    by_contra hge; push Not at hge
    have h1 : (Nat.ceil (δ * (n : ℝ)) : ℝ) ≤ (k : ℝ) := by exact_mod_cast hge
    linarith [Nat.le_ceil (δ * (n : ℝ))]
  exact fact32_transpose_resilient C hD hk_lt

/-! ### Section 2b: Per-Symbol Affine Hashing, Top-Layer Collapse, & IKOS '08 (`Theorem 5`) -/

/-- Binary matrix-plus-shift per-symbol hash `h_sym : {0,1}^t × {0,1}^{t(t+1)} → {0,1}^t`:
using `finProdFinEquiv : Fin t × Fin (t + 1) ≃ Fin (t * (t + 1))`, row `j : Fin t` computes
`b_j ⊕ ⨁_{a : Fin t} (A_{j, a} ∧ s_a)` over `𝔽₂`. -/
def affineSymbolHash {t : Nat} (s : Fin t → Bool) (seed : Fin (t * (t + 1)) → Bool) :
    Fin t → Bool :=
  fun j =>
    z2ToBool (boolToZ2 (seed (finProdFinEquiv (j, Fin.last t))) +
      ∑ a : Fin t, boolToZ2 (seed (finProdFinEquiv (j, a.castSucc))) * boolToZ2 (s a))

/-- `affineSymbolHash` is unconditionally pairwise independent for every symbol width `t : Nat`. -/
theorem affineSymbolHash_pairwise_indep {t : Nat} :
    IsPairwiseIndepHash (affineSymbolHash (t := t)) := by
  intro s₁ s₂ hne y₁ y₂
  obtain ⟨a₀, ha₀⟩ := Function.ne_iff.mp hne
  let shift (δ₁ δ₂ : Fin t → Bool) (seed : Fin (t * (t + 1)) → Bool) :
      Fin (t * (t + 1)) → Bool :=
    fun k =>
      let jc := finProdFinEquiv.symm k
      if jc.2 = Fin.last t then xor (seed k) (if s₁ a₀ then δ₂ jc.1 else δ₁ jc.1)
      else if jc.2 = a₀.castSucc then xor (seed k) (xor (δ₁ jc.1) (δ₂ jc.1))
      else seed k
  have hxor_cancel : ∀ a b : Bool, xor (xor a b) b = a := by decide
  have hshift_inv : ∀ (δ₁ δ₂ : Fin t → Bool) (seed : Fin (t * (t + 1)) → Bool),
      shift δ₁ δ₂ (shift δ₁ δ₂ seed) = seed := by
    intro δ₁ δ₂ seed; funext k; dsimp only [shift]
    split_ifs <;> simp [hxor_cancel]
  have hcast_ne_last : ∀ a : Fin t, a.castSucc ≠ Fin.last t := fun a h => by
    have hv := congrArg Fin.val h; simp at hv; omega
  have hshift_eval : ∀ (δ₁ δ₂ : Fin t → Bool) (seed : Fin (t * (t + 1)) → Bool),
      affineSymbolHash s₁ (shift δ₁ δ₂ seed) = (fun j => xor (affineSymbolHash s₁ seed j) (δ₁ j)) ∧
      affineSymbolHash s₂ (shift δ₁ δ₂ seed) = (fun j => xor (affineSymbolHash s₂ seed j) (δ₂ j)) := by
    intro δ₁ δ₂ seed
    have hgen : ∀ (s : Fin t → Bool) (j : Fin t),
        affineSymbolHash s (shift δ₁ δ₂ seed) j =
          xor (affineSymbolHash s seed j)
            (z2ToBool (boolToZ2 (if s₁ a₀ then δ₂ j else δ₁ j) +
              boolToZ2 (xor (δ₁ j) (δ₂ j)) * boolToZ2 (s a₀))) := by
      intro s j
      unfold affineSymbolHash
      rw [← z2ToBool_add]
      congr 1
      have hlast : shift δ₁ δ₂ seed (finProdFinEquiv (j, Fin.last t)) =
          xor (seed (finProdFinEquiv (j, Fin.last t))) (if s₁ a₀ then δ₂ j else δ₁ j) := by
        dsimp only [shift]; simp [Equiv.symm_apply_apply]
      have ha0 : shift δ₁ δ₂ seed (finProdFinEquiv (j, a₀.castSucc)) =
          xor (seed (finProdFinEquiv (j, a₀.castSucc))) (xor (δ₁ j) (δ₂ j)) := by
        dsimp only [shift]; simp [Equiv.symm_apply_apply, hcast_ne_last a₀]
      have hother : ∀ a ∈ Finset.univ.erase a₀,
          shift δ₁ δ₂ seed (finProdFinEquiv (j, a.castSucc)) =
            seed (finProdFinEquiv (j, a.castSucc)) := by
        intro a ha
        have hne_a : a.castSucc ≠ a₀.castSucc := fun h =>
          (Finset.mem_erase.mp ha).1 (Fin.castSucc_inj.mp h)
        dsimp only [shift]; simp [Equiv.symm_apply_apply, hcast_ne_last a, hne_a]
      rw [hlast, boolToZ2_xor,
        ← Finset.add_sum_erase Finset.univ (fun a : Fin t =>
          boolToZ2 (shift δ₁ δ₂ seed (finProdFinEquiv (j, a.castSucc))) * boolToZ2 (s a))
          (Finset.mem_univ a₀),
        ← Finset.add_sum_erase Finset.univ (fun a : Fin t =>
          boolToZ2 (seed (finProdFinEquiv (j, a.castSucc))) * boolToZ2 (s a))
          (Finset.mem_univ a₀),
        ha0, boolToZ2_xor,
        Finset.sum_congr rfl (fun a ha => by rw [hother a ha])]
      ring
    refine ⟨funext (fun j => ?_), funext (fun j => ?_)⟩
    · rw [hgen s₁ j]; congr 1
      cases s₁ a₀ <;> cases δ₁ j <;> cases δ₂ j <;> decide
    · rw [hgen s₂ j]; congr 1
      cases hs1 : s₁ a₀ <;> cases hs2 : s₂ a₀
      · exact absurd (hs1.trans hs2.symm) ha₀
      · cases δ₁ j <;> cases δ₂ j <;> decide
      · cases δ₁ j <;> cases δ₂ j <;> decide
      · exact absurd (hs1.trans hs2.symm) ha₀
  let fib (α β : Fin t → Bool) : Finset (Fin (t * (t + 1)) → Bool) :=
    Finset.univ.filter (fun seed => affineSymbolHash s₁ seed = α ∧ affineSymbolHash s₂ seed = β)
  have hfib_eq : ∀ α β : Fin t → Bool, (fib α β).card = (fib y₁ y₂).card := by
    intro α β
    let d₁ : Fin t → Bool := fun j => xor (α j) (y₁ j)
    let d₂ : Fin t → Bool := fun j => xor (β j) (y₂ j)
    refine Finset.card_bij (fun seed _ => shift d₁ d₂ seed) ?_ ?_ ?_
    · intro seed hseed
      rcases (Finset.mem_filter.mp hseed).2 with ⟨h1, h2⟩
      rcases hshift_eval d₁ d₂ seed with ⟨he1, he2⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
      · rw [he1, h1]; funext j; dsimp only [d₁]; cases α j <;> cases y₁ j <;> rfl
      · rw [he2, h2]; funext j; dsimp only [d₂]; cases β j <;> cases y₂ j <;> rfl
    · intro u₁ _ u₂ _ heq
      have := congrArg (shift d₁ d₂) heq
      rwa [hshift_inv, hshift_inv] at this
    · intro seed hseed
      rcases (Finset.mem_filter.mp hseed).2 with ⟨h1, h2⟩
      rcases hshift_eval d₁ d₂ seed with ⟨he1, he2⟩
      refine ⟨shift d₁ d₂ seed, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, hshift_inv _ _ _⟩
      · rw [he1, h1]; funext j; dsimp only [d₁]; cases α j <;> cases y₁ j <;> rfl
      · rw [he2, h2]; funext j; dsimp only [d₂]; cases β j <;> cases y₂ j <;> rfl
  have hpart : 2 ^ (2 * t) * (fib y₁ y₂).card = 2 ^ (t * (t + 1)) := by
    have hunion : (Finset.univ : Finset (Fin (t * (t + 1)) → Bool)) =
        (Finset.univ : Finset ((Fin t → Bool) × (Fin t → Bool))).biUnion (fun ab => fib ab.1 ab.2) := by
      ext seed; simp [fib]
    have hdisj : ∀ ab₁ ∈ (Finset.univ : Finset ((Fin t → Bool) × (Fin t → Bool))),
        ∀ ab₂ ∈ (Finset.univ : Finset ((Fin t → Bool) × (Fin t → Bool))),
        ab₁ ≠ ab₂ → Disjoint (fib ab₁.1 ab₁.2) (fib ab₂.1 ab₂.2) := by
      intro ab₁ _ ab₂ _ hne_ab
      rw [Finset.disjoint_left]; intro seed h1 h2
      rcases (Finset.mem_filter.mp h1).2 with ⟨ha1, hb1⟩
      rcases (Finset.mem_filter.mp h2).2 with ⟨ha2, hb2⟩
      exact hne_ab (Prod.ext (ha1.symm.trans ha2) (hb1.symm.trans hb2))
    have hcard_u : (Finset.univ : Finset (Fin (t * (t + 1)) → Bool)).card = 2 ^ (t * (t + 1)) := by
      simp
    have hcard_ab : (Finset.univ : Finset ((Fin t → Bool) × (Fin t → Bool))).card = 2 ^ (2 * t) := by
      rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
        ← pow_add, two_mul]
    calc 2 ^ (2 * t) * (fib y₁ y₂).card
        = ∑ _ab ∈ (Finset.univ : Finset ((Fin t → Bool) × (Fin t → Bool))), (fib y₁ y₂).card := by
          rw [Finset.sum_const, hcard_ab, smul_eq_mul]
      _ = ∑ ab ∈ (Finset.univ : Finset ((Fin t → Bool) × (Fin t → Bool))), (fib ab.1 ab.2).card :=
          Finset.sum_congr rfl (fun ab _ => (hfib_eq ab.1 ab.2).symm)
      _ = (Finset.univ : Finset (Fin (t * (t + 1)) → Bool)).card := by
          rw [hunion, Finset.card_biUnion hdisj]
      _ = 2 ^ (t * (t + 1)) := hcard_u
  have hr : (2 : ℝ) ^ (2 * t) * ((fib y₁ y₂).card : ℝ) = (2 : ℝ) ^ (t * (t + 1)) := by
    exact_mod_cast hpart
  have hpos1 : (0 : ℝ) < (2 : ℝ) ^ (t * (t + 1)) := by positivity
  have hpos2 : (0 : ℝ) < (2 : ℝ) ^ (2 * t) := by positivity
  rw [div_eq_div_iff (ne_of_gt hpos1) (ne_of_gt hpos2), one_mul]
  have hr' : ((fib y₁ y₂).card : ℝ) * (2 : ℝ) ^ (2 * t) = (2 : ℝ) ^ (t * (t + 1)) := by
    linarith only [hr]
  convert hr' using 3
  apply congrArg Finset.card
  ext R; simp [fib]

/-- Exact natural-number fiber size of `affineSymbolHash` when `1 ≤ t` and `s₁ ≠ s₂`:
every joint output pair `(y₁, y₂)` has `2 ^ (t * (t + 1) - 2 * t)` matching seeds. -/
theorem affineSymbolHash_fiber_card {t : Nat} (ht : 1 ≤ t) {s₁ s₂ : Fin t → Bool} (hne : s₁ ≠ s₂)
    (y₁ y₂ : Fin t → Bool) :
    (Finset.univ.filter (fun seed : Fin (t * (t + 1)) → Bool =>
      affineSymbolHash s₁ seed = y₁ ∧ affineSymbolHash s₂ seed = y₂)).card =
    2 ^ (t * (t + 1) - 2 * t) := by
  have h2le : 2 * t ≤ t * (t + 1) := by nlinarith
  have hpi := affineSymbolHash_pairwise_indep s₁ s₂ hne y₁ y₂
  have hpos1 : (0 : ℝ) < (2 : ℝ) ^ (t * (t + 1)) := by positivity
  have hpos2 : (0 : ℝ) < (2 : ℝ) ^ (2 * t) := by positivity
  rw [div_eq_div_iff (ne_of_gt hpos1) (ne_of_gt hpos2), one_mul] at hpi
  have hnat : (Finset.univ.filter (fun seed : Fin (t * (t + 1)) → Bool =>
      affineSymbolHash s₁ seed = y₁ ∧ affineSymbolHash s₂ seed = y₂)).card * 2 ^ (2 * t) =
      2 ^ (t * (t + 1) - 2 * t) * 2 ^ (2 * t) := by
    have hcast : ((Finset.univ.filter (fun seed : Fin (t * (t + 1)) → Bool =>
        affineSymbolHash s₁ seed = y₁ ∧ affineSymbolHash s₂ seed = y₂)).card : ℝ) *
        (2 : ℝ) ^ (2 * t) = (2 : ℝ) ^ (t * (t + 1)) := by
      convert hpi using 3
      apply congrArg Finset.card
      ext R; simp only [Finset.mem_filter]
    have h1 : (Finset.univ.filter (fun seed : Fin (t * (t + 1)) → Bool =>
        affineSymbolHash s₁ seed = y₁ ∧ affineSymbolHash s₂ seed = y₂)).card * 2 ^ (2 * t) =
        2 ^ (t * (t + 1)) := by exact_mod_cast hcast
    rw [h1, ← pow_add, Nat.sub_add_cancel h2le]
  exact Nat.eq_of_mul_eq_mul_right (by positivity : 0 < 2 ^ (2 * t)) hnat

/-- Projecting a `k`-resilient function `f : {0,1}^n → {0,1}^{m'}` onto its first `m ≤ m'`
output coordinates preserves `k`-resilience. -/
theorem IsResilient.truncate {n m' m k : Nat} {f : (Fin n → Bool) → (Fin m' → Bool)}
    (hres : IsResilient f k) (hm : m ≤ m') :
    IsResilient (fun z (i : Fin m) => f z (Fin.castLE hm i)) k := by
  classical
  intro Fix hFix c y
  let FreeType := {j : Fin n // j ∉ Fix}
  let patch (z : FreeType → Bool) : Fin n → Bool := fun j => if hj : j ∈ Fix then c j else z ⟨j, hj⟩
  let ExtY : Finset (Fin m' → Bool) :=
    Finset.univ.filter (fun y' => ∀ i : Fin m, y' (Fin.castLE hm i) = y i)
  have hExt_card : ExtY.card = 2 ^ (m' - m) := by
    have hbij : ExtY.card = (Finset.univ : Finset (Fin (m' - m) → Bool)).card := by
      refine Finset.card_bij
        (fun y' _ (r : Fin (m' - m)) => y' ⟨m + r.val, by omega⟩) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro y₁ hy₁ y₂ hy₂ heq
        have h1 := (Finset.mem_filter.mp hy₁).2
        have h2 := (Finset.mem_filter.mp hy₂).2
        funext j
        by_cases hjm : j.val < m
        · have hj_eq : j = Fin.castLE hm ⟨j.val, hjm⟩ := by ext; rfl
          rw [hj_eq, h1 ⟨j.val, hjm⟩, h2 ⟨j.val, hjm⟩]
        · have hj_eq : j = ⟨m + (j.val - m), by omega⟩ := by ext; dsimp only; omega
          rw [hj_eq]
          exact congrFun heq ⟨j.val - m, by omega⟩
      · intro tail _
        refine ⟨fun j => if hj : j.val < m then y ⟨j.val, hj⟩ else tail ⟨j.val - m, by omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i => by simp [i.isLt]⟩, ?_⟩
        funext r
        have hnot : ¬ (m + r.val < m) := by omega
        simp only [hnot, ↓reduceDIte]
        congr 1; ext; dsimp only; omega
    rw [hbij, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  have hpart : (Finset.univ.filter (fun z : FreeType → Bool =>
      (fun i : Fin m => f (patch z) (Fin.castLE hm i)) = y)).card =
      ∑ y' ∈ ExtY, (Finset.univ.filter (fun z : FreeType → Bool => f (patch z) = y')).card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext z
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, ExtY, funext_iff]
      exact ⟨fun h => ⟨f (patch z), h, fun _ => rfl⟩, fun ⟨y', hy', hf⟩ i => (hf _).trans (hy' i)⟩
    · intro y₁ _ y₂ _ hne_y
      change Disjoint _ _
      rw [Finset.disjoint_left]; intro z h1 h2
      exact hne_y ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  have hr_part : ((Finset.univ.filter (fun z : FreeType → Bool =>
      (fun i : Fin m => f (patch z) (Fin.castLE hm i)) = y)).card : ℝ) =
      ∑ y' ∈ ExtY, ((Finset.univ.filter (fun z : FreeType → Bool => f (patch z) = y')).card : ℝ) := by
    exact_mod_cast hpart
  rw [hr_part, Finset.sum_div]
  calc ∑ y' ∈ ExtY,
          ((Finset.univ.filter (fun z : FreeType → Bool => f (patch z) = y')).card : ℝ) /
            ((2 : ℝ) ^ (n - Fix.card))
      = ∑ _y' ∈ ExtY, (1 / ((2 : ℝ) ^ m')) :=
        Finset.sum_congr rfl (fun y' _ => hres Fix hFix c y')
    _ = (ExtY.card : ℝ) * (1 / ((2 : ℝ) ^ m')) := by simp [Finset.sum_const, nsmul_eq_mul]
    _ = ((2 : ℝ) ^ (m' - m)) / ((2 : ℝ) ^ m') := by rw [hExt_card]; push_cast; ring
    _ = 1 / ((2 : ℝ) ^ m) := by
        have hsplit : (2 : ℝ) ^ m' = (2 : ℝ) ^ (m' - m) * (2 : ℝ) ^ m := by
          rw [← pow_add, Nat.sub_add_cancel hm]
        rw [hsplit]; field_simp

/-- Truncate an `ArbitraryGateCircuit m n' N` to its first `n ≤ n'` output gates without changing
vertices, wires, or depth. -/
def truncateOutputsCircuit {m n' n N : Nat}
    (G : ArbitraryGateCircuit m n' N) (hn : n ≤ n') : ArbitraryGateCircuit m n N where
  edge := G.edge
  dag := G.dag
  inputs := G.inputs
  outputs := ⟨fun j => G.outputs (Fin.castLE hn j),
    fun _ _ h => Fin.ext (by simpa using congrArg Fin.val (G.outputs.injective h))⟩
  inputs_indeg_zero := G.inputs_indeg_zero
  gate := G.gate

/-- Truncating output gates preserves `wireCount`, `HasDepth`, and the first `n` output bits. -/
theorem truncateOutputsCircuit_spec {m n' n N d : Nat}
    (G : ArbitraryGateCircuit m n' N) (hn : n ≤ n') :
    (truncateOutputsCircuit G hn).wireCount = G.wireCount ∧
    (G.HasDepth d → (truncateOutputsCircuit G hn).HasDepth d) ∧
    (∀ (x : Fin m → Bool) (j : Fin n),
      (truncateOutputsCircuit G hn).eval x j = G.eval x (Fin.castLE hn j)) := by
  refine ⟨rfl, id, fun x j => ?_⟩
  have hval : ∀ v : Fin N, (truncateOutputsCircuit G hn).evalVal x v = G.evalVal x v := by
    intro v
    induction hk : v.val using Nat.strong_induction_on generalizing v with
    | h idx ih =>
        by_cases hex : ∃ i : Fin m, G.inputs i = v
        · rcases hex with ⟨i, rfl⟩
          exact ((truncateOutputsCircuit G hn).evalVal_input x i).trans (G.evalVal_input x i).symm
        · have hno : ∀ i : Fin m, G.inputs i ≠ v := fun i hi => hex ⟨i, hi⟩
          rw [(truncateOutputsCircuit G hn).evalVal_nonInput x hno, G.evalVal_nonInput x hno]
          congr 1; funext u hu
          exact ih u.val (hk ▸ G.dag u v hu) u rfl
  exact hval (G.outputs (Fin.castLE hn j))

/-- Re-index the input arity of `G : ArbitraryGateCircuit m n N` along `hm : m' = m`. -/
def castInputsCircuit {m m' n N : Nat}
    (G : ArbitraryGateCircuit m n N) (hm : m' = m) : ArbitraryGateCircuit m' n N where
  edge := G.edge
  dag := G.dag
  inputs := ⟨fun i => G.inputs (Fin.cast hm i),
    fun _ _ h => Fin.ext (by simpa using congrArg Fin.val (G.inputs.injective h))⟩
  outputs := G.outputs
  inputs_indeg_zero i u := G.inputs_indeg_zero (Fin.cast hm i) u
  gate := G.gate

/-- Re-indexing inputs along `hm : m' = m` preserves `wireCount`, `HasDepth`, and evaluation. -/
theorem castInputsCircuit_spec {m m' n N d : Nat}
    (G : ArbitraryGateCircuit m n N) (hm : m' = m) :
    (castInputsCircuit G hm).wireCount = G.wireCount ∧
    (G.HasDepth d → (castInputsCircuit G hm).HasDepth d) ∧
    (∀ x : Fin m' → Bool,
      (castInputsCircuit G hm).eval x = G.eval (fun i => x (Fin.cast hm.symm i))) := by
  cases hm
  exact ⟨rfl, id, fun _ => rfl⟩

/-- Sequential composition `compArbitrary G₁ G₂` of `G₁ : ArbitraryGateCircuit m₁ m₂ N₁` followed
by `G₂ : ArbitraryGateCircuit m₂ m₃ N₂`, redirecting edges out of `G₂.inputs r` directly from
`G₁.outputs r` on `Fin (N₁ + N₂)` so depth adds (`d₁ + d₂`) with zero identity-wire overhead. -/
noncomputable def compArbitrary {m₁ m₂ m₃ N₁ N₂ : Nat}
    (G₁ : ArbitraryGateCircuit m₁ m₂ N₁) (G₂ : ArbitraryGateCircuit m₂ m₃ N₂) :
    ArbitraryGateCircuit m₁ m₃ (N₁ + N₂) := by
  classical
  exact
  { edge := fun u v =>
      if hu : u.val < N₁ then
        if hv : v.val < N₁ then G₁.edge ⟨u.val, hu⟩ ⟨v.val, hv⟩
        else
          if h : ∃ r : Fin m₂, G₁.outputs r = ⟨u.val, hu⟩ then
            G₂.edge (G₂.inputs h.choose) ⟨v.val - N₁, by omega⟩
          else false
      else
        if hv : v.val < N₁ then false
        else
          if ∃ r : Fin m₂, G₂.inputs r = ⟨u.val - N₁, by omega⟩ then false
          else G₂.edge ⟨u.val - N₁, by omega⟩ ⟨v.val - N₁, by omega⟩
    dag := fun u v he => by
      split_ifs at he with hu hv h1 hv2 h2
      · exact G₁.dag _ _ he
      · omega
      · have hlt := G₂.dag ⟨u.val - N₁, by omega⟩ ⟨v.val - N₁, by omega⟩ he
        dsimp only at hlt; omega
    inputs := G₁.inputs.trans (Fin.castAddEmb N₂)
    outputs := G₂.outputs.trans (Fin.natAddEmb N₁)
    inputs_indeg_zero := fun i u => by
      simp only [Function.Embedding.trans_apply, Fin.castAddEmb_apply, Fin.val_castAdd,
        (G₁.inputs i).isLt, ↓reduceDIte]
      split_ifs with hu
      · exact G₁.inputs_indeg_zero i ⟨u.val, hu⟩
      · rfl
    gate := fun v f =>
      if hv : v.val < N₁ then
        G₁.gate ⟨v.val, hv⟩ (fun u₁ hu₁ =>
          f (Fin.castAdd N₂ u₁) (by simp [u₁.isLt, hv, hu₁]))
      else
        let v₂ : Fin N₂ := ⟨v.val - N₁, by omega⟩
        G₂.gate v₂ (fun u₂ hu₂ =>
          if hr : ∃ r : Fin m₂, G₂.inputs r = u₂ then
            f (Fin.castAdd N₂ (G₁.outputs hr.choose)) (by
              have hex : ∃ r' : Fin m₂, G₁.outputs r' = G₁.outputs hr.choose := ⟨hr.choose, rfl⟩
              simp only [Fin.val_castAdd, (G₁.outputs hr.choose).isLt, hv, ↓reduceDIte, hex]
              rw [G₁.outputs.injective hex.choose_spec, hr.choose_spec]
              exact hu₂)
          else
            f (Fin.natAdd N₁ u₂) (by
              have hnu : ¬ (N₁ + u₂.val < N₁) := by omega
              have hsub : (⟨N₁ + u₂.val - N₁, by omega⟩ : Fin N₂) = u₂ := by ext; simp
              simp only [Fin.val_natAdd, hnu, hv, ↓reduceDIte, hsub, hr]
              exact hu₂)) }

/-- Depth additivity for `compArbitrary`: `(compArbitrary G₁ G₂).HasDepth (d₁ + d₂)`. -/
theorem compArbitrary_hasDepth {m₁ m₂ m₃ N₁ N₂ d₁ d₂ : Nat}
    (G₁ : ArbitraryGateCircuit m₁ m₂ N₁) (G₂ : ArbitraryGateCircuit m₂ m₃ N₂)
    (h1 : G₁.HasDepth d₁) (h2 : G₂.HasDepth d₂) :
    (compArbitrary G₁ G₂).HasDepth (d₁ + d₂) := by
  classical
  rcases h1 with ⟨L₁, hs₁, hl₁⟩
  rcases h2 with ⟨L₂, hs₂, hl₂⟩
  refine ⟨fun v => if hv : v.val < N₁ then L₁ ⟨v.val, hv⟩ else d₁ + L₂ ⟨v.val - N₁, by omega⟩,
    ?_, ?_⟩
  · intro u v he
    simp only [compArbitrary] at he
    split_ifs at he with hu hv hex hv2 h2in
    · simp only [hu, hv, ↓reduceDIte]; exact hs₁ _ _ he
    · simp only [hu, hv, ↓reduceDIte]
      have hstep := hs₂ _ _ he
      have hle := hl₁ ⟨u.val, hu⟩
      omega
    · simp only [hu, hv2, ↓reduceDIte]
      have hstep := hs₂ _ _ he
      omega
  · intro v; dsimp only; split_ifs with hv
    · have := hl₁ ⟨v.val, hv⟩; omega
    · have := hl₂ ⟨v.val - N₁, by omega⟩; omega

/-- Exact wire-count additivity for `compArbitrary`. -/
theorem compArbitrary_wireCount {m₁ m₂ m₃ N₁ N₂ : Nat}
    (G₁ : ArbitraryGateCircuit m₁ m₂ N₁) (G₂ : ArbitraryGateCircuit m₂ m₃ N₂) :
    (compArbitrary G₁ G₂).wireCount = G₁.wireCount + G₂.wireCount := by
  classical
  unfold ArbitraryGateCircuit.wireCount ArbitraryGateCircuit.toDiGraph DiGraph.edgeCount
  rw [Finset.card_filter, Finset.card_filter, Finset.card_filter,
    Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
  dsimp only
  rw [Fin.sum_univ_add]
  have hleft : ∑ u : Fin N₁, ∑ v : Fin (N₁ + N₂),
      (if (compArbitrary G₁ G₂).edge (Fin.castAdd N₂ u) v = true then 1 else 0) =
      (∑ u : Fin N₁, ∑ v : Fin N₁, if G₁.edge u v = true then 1 else 0) +
      (∑ r : Fin m₂, ∑ v : Fin N₂, if G₂.edge (G₂.inputs r) v = true then 1 else 0) := by
    trans (∑ u : Fin N₁, ∑ v : Fin N₁, if G₁.edge u v = true then 1 else 0) +
        (∑ u : Fin N₁, ∑ v : Fin N₂,
          if (compArbitrary G₁ G₂).edge (Fin.castAdd N₂ u) (Fin.natAdd N₁ v) = true then 1 else 0)
    · rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro u _
      rw [Fin.sum_univ_add]; congr 1
      apply Finset.sum_congr rfl; intro v _
      simp [compArbitrary, u.isLt, v.isLt]
    · congr 1
      have hsupp : ∑ u : Fin N₁, ∑ v : Fin N₂,
          (if (compArbitrary G₁ G₂).edge (Fin.castAdd N₂ u) (Fin.natAdd N₁ v) = true then 1 else 0) =
          ∑ u ∈ Finset.univ.image G₁.outputs, ∑ v : Fin N₂,
            if (compArbitrary G₁ G₂).edge (Fin.castAdd N₂ u) (Fin.natAdd N₁ v) = true then 1 else 0 := by
        symm; apply Finset.sum_subset (Finset.subset_univ _)
        intro u _ hnot; apply Finset.sum_eq_zero; intro v _
        have hno : ¬ ∃ r : Fin m₂, G₁.outputs r = u := fun ⟨r, hr⟩ =>
          hnot (Finset.mem_image.mpr ⟨r, Finset.mem_univ _, hr⟩)
        simp [compArbitrary, u.isLt, Nat.not_lt.mpr (Nat.le_add_right N₁ v.val), hno]
      rw [hsupp, Finset.sum_image (fun a _ b _ h => G₁.outputs.injective h)]
      apply Finset.sum_congr rfl; intro r _
      apply Finset.sum_congr rfl; intro v _
      have hex : ∃ r' : Fin m₂, G₁.outputs r' = G₁.outputs r := ⟨r, rfl⟩
      simp only [compArbitrary, Fin.val_castAdd, (G₁.outputs r).isLt, ↓reduceDIte, Fin.val_natAdd,
        Nat.not_lt.mpr (Nat.le_add_right N₁ v.val), Nat.add_sub_cancel_left, hex]
      rw [G₁.outputs.injective hex.choose_spec]
  have hright : ∑ u : Fin N₂, ∑ v : Fin (N₁ + N₂),
      (if (compArbitrary G₁ G₂).edge (Fin.natAdd N₁ u) v = true then 1 else 0) =
      ∑ u ∈ (Finset.univ : Finset (Fin N₂)) \ Finset.univ.image G₂.inputs,
        ∑ v : Fin N₂, if G₂.edge u v = true then 1 else 0 := by
    have hstep1 : ∑ u : Fin N₂, ∑ v : Fin (N₁ + N₂),
        (if (compArbitrary G₁ G₂).edge (Fin.natAdd N₁ u) v = true then 1 else 0) =
        ∑ u : Fin N₂, ∑ v : Fin N₂,
          if (compArbitrary G₁ G₂).edge (Fin.natAdd N₁ u) (Fin.natAdd N₁ v) = true then 1 else 0 := by
      apply Finset.sum_congr rfl; intro u _
      rw [Fin.sum_univ_add]
      have hz : ∑ v : Fin N₁,
          (if (compArbitrary G₁ G₂).edge (Fin.natAdd N₁ u) (Fin.castAdd N₂ v) = true then 1 else 0) = 0 :=
        Finset.sum_eq_zero (fun v _ => by
          simp [compArbitrary, v.isLt, Nat.not_lt.mpr (Nat.le_add_right N₁ u.val)])
      rw [hz, zero_add]
    rw [hstep1]
    have hsupp : ∑ u : Fin N₂, ∑ v : Fin N₂,
        (if (compArbitrary G₁ G₂).edge (Fin.natAdd N₁ u) (Fin.natAdd N₁ v) = true then 1 else 0) =
        ∑ u ∈ (Finset.univ : Finset (Fin N₂)) \ Finset.univ.image G₂.inputs, ∑ v : Fin N₂,
          if (compArbitrary G₁ G₂).edge (Fin.natAdd N₁ u) (Fin.natAdd N₁ v) = true then 1 else 0 := by
      symm; apply Finset.sum_subset (Finset.subset_univ _)
      intro u _ hnot
      have hin : u ∈ Finset.univ.image G₂.inputs := by
        by_contra hc; exact hnot (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hc⟩)
      rcases Finset.mem_image.mp hin with ⟨r, _, rfl⟩
      apply Finset.sum_eq_zero; intro v _
      simp [compArbitrary, Nat.not_lt.mpr (Nat.le_add_right N₁ (G₂.inputs r).val),
        Nat.not_lt.mpr (Nat.le_add_right N₁ v.val)]
    rw [hsupp]
    apply Finset.sum_congr rfl; intro u hu
    have hno : ¬ ∃ r : Fin m₂, G₂.inputs r = u := fun ⟨r, hr⟩ =>
      (Finset.mem_sdiff.mp hu).2 (Finset.mem_image.mpr ⟨r, Finset.mem_univ _, hr⟩)
    apply Finset.sum_congr rfl; intro v _
    simp [compArbitrary, Nat.not_lt.mpr (Nat.le_add_right N₁ u.val),
      Nat.not_lt.mpr (Nat.le_add_right N₁ v.val), hno]
  rw [hleft, hright]
  have hpart : (∑ r : Fin m₂, ∑ v : Fin N₂, if G₂.edge (G₂.inputs r) v = true then 1 else 0) +
      (∑ u ∈ (Finset.univ : Finset (Fin N₂)) \ Finset.univ.image G₂.inputs,
        ∑ v : Fin N₂, if G₂.edge u v = true then 1 else 0) =
      ∑ u : Fin N₂, ∑ v : Fin N₂, if G₂.edge u v = true then 1 else 0 := by
    rw [← Finset.sum_image (f := fun u : Fin N₂ => ∑ v : Fin N₂, if G₂.edge u v = true then 1 else 0)
      (g := G₂.inputs) (fun a _ b _ h => G₂.inputs.injective h), add_comm]
    exact Finset.sum_sdiff (Finset.subset_univ _)
  omega

/-- Semantic correctness of `compArbitrary` when `G₂`'s outputs are disjoint from `G₂`'s inputs. -/
theorem compArbitrary_eval {m₁ m₂ m₃ N₁ N₂ : Nat}
    (G₁ : ArbitraryGateCircuit m₁ m₂ N₁) (G₂ : ArbitraryGateCircuit m₂ m₃ N₂)
    (hdisj : ∀ (r : Fin m₂) (j : Fin m₃), G₂.inputs r ≠ G₂.outputs j)
    (x : Fin m₁ → Bool) :
    (compArbitrary G₁ G₂).eval x = G₂.eval (G₁.eval x) := by
  classical
  have hleft : ∀ u₁ : Fin N₁,
      (compArbitrary G₁ G₂).evalVal x (Fin.castAdd N₂ u₁) = G₁.evalVal x u₁ := by
    intro u₁
    induction hk : u₁.val using Nat.strong_induction_on generalizing u₁ with
    | h idx ih =>
        by_cases hex : ∃ i : Fin m₁, G₁.inputs i = u₁
        · rcases hex with ⟨i, rfl⟩
          rw [G₁.evalVal_input]
          exact (compArbitrary G₁ G₂).evalVal_input x i
        · have hno1 : ∀ i : Fin m₁, G₁.inputs i ≠ u₁ := fun i hi => hex ⟨i, hi⟩
          have hnoC : ∀ i : Fin m₁, (compArbitrary G₁ G₂).inputs i ≠ Fin.castAdd N₂ u₁ := by
            intro i hi
            have hv := congrArg Fin.val hi
            simp only [compArbitrary, Function.Embedding.trans_apply, Fin.castAddEmb_apply,
              Fin.val_castAdd] at hv
            exact hno1 i (Fin.ext hv)
          rw [(compArbitrary G₁ G₂).evalVal_nonInput x hnoC, G₁.evalVal_nonInput x hno1]
          change (if hv : (Fin.castAdd N₂ u₁).val < N₁ then
              G₁.gate ⟨(Fin.castAdd N₂ u₁).val, hv⟩ (fun w hw =>
                (compArbitrary G₁ G₂).evalVal x (Fin.castAdd N₂ w))
            else _) = _
          simp only [Fin.val_castAdd, u₁.isLt, ↓reduceDIte, Fin.eta]
          congr 1; funext w hw
          exact ih w.val (hk ▸ G₁.dag w u₁ hw) w rfl
  have hright : ∀ v₂ : Fin N₂, (∀ r : Fin m₂, G₂.inputs r ≠ v₂) →
      (compArbitrary G₁ G₂).evalVal x (Fin.natAdd N₁ v₂) = G₂.evalVal (G₁.eval x) v₂ := by
    intro v₂
    induction hk : v₂.val using Nat.strong_induction_on generalizing v₂ with
    | h idx ih =>
        intro hv₂
        have hnoC : ∀ i : Fin m₁, (compArbitrary G₁ G₂).inputs i ≠ Fin.natAdd N₁ v₂ := by
          intro i hi
          have hv := congrArg Fin.val hi
          simp only [compArbitrary, Function.Embedding.trans_apply, Fin.castAddEmb_apply,
            Fin.val_castAdd, Fin.val_natAdd] at hv
          have := (G₁.inputs i).isLt; omega
        rw [(compArbitrary G₁ G₂).evalVal_nonInput x hnoC, G₂.evalVal_nonInput (G₁.eval x) hv₂]
        have hnv : ¬ ((Fin.natAdd N₁ v₂).val < N₁) := by simp
        have hsub : (⟨(Fin.natAdd N₁ v₂).val - N₁, by simp⟩ : Fin N₂) = v₂ := by ext; simp
        change (if hv : (Fin.natAdd N₁ v₂).val < N₁ then _ else _) = _
        simp only [hnv, ↓reduceDIte]
        have hgate_eq : ∀ (v' : Fin N₂) (_hv' : v' = v₂)
            (g : (u₂ : Fin N₂) → G₂.edge u₂ v' = true → Bool)
            (_hg : ∀ (u₂ : Fin N₂) (hu' : G₂.edge u₂ v' = true),
              g u₂ hu' = G₂.evalVal (G₁.eval x) u₂),
            G₂.gate v' g = G₂.gate v₂ (fun u₂ _ => G₂.evalVal (G₁.eval x) u₂) := by
          rintro v' rfl g hg; congr 1; funext u₂ hu₂; exact hg u₂ hu₂
        apply hgate_eq ⟨(Fin.natAdd N₁ v₂).val - N₁, by omega⟩ hsub
        intro u₂ hu'
        have hu₂ : G₂.edge u₂ v₂ = true := hsub ▸ hu'
        split_ifs with hr
        · have h2_in : ∀ (r₀ : Fin m₂), G₂.inputs r₀ = u₂ →
              G₂.evalVal (G₁.eval x) u₂ = G₁.eval x r₀ := by
            intro r₀ hr₀; rw [← hr₀, G₂.evalVal_input]
          rw [hleft, h2_in hr.choose hr.choose_spec]; rfl
        · have hno2 : ∀ r : Fin m₂, G₂.inputs r ≠ u₂ := fun r h => hr ⟨r, h⟩
          exact ih u₂.val (hk ▸ G₂.dag u₂ v₂ hu₂) u₂ rfl hno2
  funext j
  exact hright (G₂.outputs j) (fun r => hdisj r j)

/-- Edge relation of `collapseAffineWalkHash C walk` on `Fin ((N₁ + n₁ * (t * (t + 1))) + n₁ * t)`. -/
def collapseEdge {m n₁ N₁ t : Nat}
    (C : XORCircuit m n₁ N₁) (walk : Fin n₁ → Fin t → Fin n₁)
    (u v : Fin ((N₁ + n₁ * (t * (t + 1))) + n₁ * t)) : Bool :=
  let r := n₁ * (t * (t + 1))
  let n₀ := n₁ * t
  if hu : u.val < N₁ then
    if hv : v.val < N₁ then C.edge ⟨u.val, hu⟩ ⟨v.val, hv⟩
    else if hv2 : N₁ + r ≤ v.val then
      let p : Fin n₀ := ⟨v.val - (N₁ + r), by omega⟩
      let q : Fin n₁ := (finProdFinEquiv.symm p).1
      decide (∃ a : Fin t, C.edge ⟨u.val, hu⟩ (C.outputs (walk q a)) = true)
    else false
  else if _hu1 : u.val < N₁ + r then
    if hv2 : N₁ + r ≤ v.val then
      let s : Fin r := ⟨u.val - N₁, by omega⟩
      let p : Fin n₀ := ⟨v.val - (N₁ + r), by omega⟩
      decide ((finProdFinEquiv.symm s).1 = (finProdFinEquiv.symm p).1)
    else false
  else false

private theorem collapseEdge_b0_b0 {m n₁ N₁ t : Nat}
    (C : XORCircuit m n₁ N₁) (walk : Fin n₁ → Fin t → Fin n₁) (u₀ v₀ : Fin N₁) :
    collapseEdge C walk
      (Fin.castAdd (n₁ * t) (Fin.castAdd (n₁ * (t * (t + 1))) u₀))
      (Fin.castAdd (n₁ * t) (Fin.castAdd (n₁ * (t * (t + 1))) v₀)) = C.edge u₀ v₀ := by
  unfold collapseEdge
  have hu : (Fin.castAdd (n₁ * t) (Fin.castAdd (n₁ * (t * (t + 1))) u₀)).val < N₁ := by
    simp [u₀.isLt]
  have hv : (Fin.castAdd (n₁ * t) (Fin.castAdd (n₁ * (t * (t + 1))) v₀)).val < N₁ := by
    simp [v₀.isLt]
  simp only [hu, hv, ↓reduceDIte]
  rfl

private theorem collapseEdge_b0_b1 {m n₁ N₁ t : Nat}
    (C : XORCircuit m n₁ N₁) (walk : Fin n₁ → Fin t → Fin n₁)
    (u₀ : Fin N₁) (s : Fin (n₁ * (t * (t + 1)))) :
    collapseEdge C walk
      (Fin.castAdd (n₁ * t) (Fin.castAdd (n₁ * (t * (t + 1))) u₀))
      (Fin.castAdd (n₁ * t) (Fin.natAdd N₁ s)) = false := by
  unfold collapseEdge
  have hu : (Fin.castAdd (n₁ * t) (Fin.castAdd (n₁ * (t * (t + 1))) u₀)).val < N₁ := by
    simp [u₀.isLt]
  have hnv : ¬ ((Fin.castAdd (n₁ * t) (Fin.natAdd N₁ s)).val < N₁) := by simp
  have hnv2 : ¬ (N₁ + n₁ * (t * (t + 1)) ≤
      (Fin.castAdd (n₁ * t) (Fin.natAdd N₁ s)).val) := by
    simp [Nat.not_le.mpr s.isLt]
  simp only [hu, hnv, hnv2, ↓reduceDIte]

private theorem collapseEdge_b0_b2 {m n₁ N₁ t : Nat}
    (C : XORCircuit m n₁ N₁) (walk : Fin n₁ → Fin t → Fin n₁)
    (u₀ : Fin N₁) (p : Fin (n₁ * t)) :
    collapseEdge C walk
      (Fin.castAdd (n₁ * t) (Fin.castAdd (n₁ * (t * (t + 1))) u₀))
      (Fin.natAdd (N₁ + n₁ * (t * (t + 1))) p) =
    decide (∃ a : Fin t, C.edge u₀ (C.outputs (walk (finProdFinEquiv.symm p).1 a)) = true) := by
  unfold collapseEdge
  have hu : (Fin.castAdd (n₁ * t) (Fin.castAdd (n₁ * (t * (t + 1))) u₀)).val < N₁ := by
    simp [u₀.isLt]
  have hnv : ¬ ((Fin.natAdd (N₁ + n₁ * (t * (t + 1))) p).val < N₁) := by
    simp only [Fin.val_natAdd]; omega
  have hv2 : N₁ + n₁ * (t * (t + 1)) ≤ (Fin.natAdd (N₁ + n₁ * (t * (t + 1))) p).val := by
    simp only [Fin.val_natAdd]; omega
  have hp : (⟨(Fin.natAdd (N₁ + n₁ * (t * (t + 1))) p).val - (N₁ + n₁ * (t * (t + 1))),
      by omega⟩ : Fin (n₁ * t)) = p := by ext; simp
  simp only [hu, hnv, hv2, ↓reduceDIte, hp]
  rfl

private theorem collapseEdge_b1_b01 {m n₁ N₁ t : Nat}
    (C : XORCircuit m n₁ N₁) (walk : Fin n₁ → Fin t → Fin n₁)
    (s : Fin (n₁ * (t * (t + 1)))) (v' : Fin (N₁ + n₁ * (t * (t + 1)))) :
    collapseEdge C walk
      (Fin.castAdd (n₁ * t) (Fin.natAdd N₁ s))
      (Fin.castAdd (n₁ * t) v') = false := by
  unfold collapseEdge
  have hnu : ¬ ((Fin.castAdd (n₁ * t) (Fin.natAdd N₁ s)).val < N₁) := by simp
  have hu1 : (Fin.castAdd (n₁ * t) (Fin.natAdd N₁ s)).val < N₁ + n₁ * (t * (t + 1)) := by
    simp only [Fin.val_castAdd, Fin.val_natAdd]; omega
  have hnv2 : ¬ (N₁ + n₁ * (t * (t + 1)) ≤ (Fin.castAdd (n₁ * t) v').val) := by
    simp [Nat.not_le.mpr v'.isLt]
  simp only [hnu, hu1, hnv2, ↓reduceDIte]

private theorem collapseEdge_b1_b2 {m n₁ N₁ t : Nat}
    (C : XORCircuit m n₁ N₁) (walk : Fin n₁ → Fin t → Fin n₁)
    (s : Fin (n₁ * (t * (t + 1)))) (p : Fin (n₁ * t)) :
    collapseEdge C walk
      (Fin.castAdd (n₁ * t) (Fin.natAdd N₁ s))
      (Fin.natAdd (N₁ + n₁ * (t * (t + 1))) p) =
    decide ((finProdFinEquiv.symm s).1 = (finProdFinEquiv.symm p).1) := by
  unfold collapseEdge
  have hnu : ¬ ((Fin.castAdd (n₁ * t) (Fin.natAdd N₁ s)).val < N₁) := by simp
  have hu1 : (Fin.castAdd (n₁ * t) (Fin.natAdd N₁ s)).val < N₁ + n₁ * (t * (t + 1)) := by
    simp only [Fin.val_castAdd, Fin.val_natAdd]; omega
  have hv2 : N₁ + n₁ * (t * (t + 1)) ≤ (Fin.natAdd (N₁ + n₁ * (t * (t + 1))) p).val := by
    simp only [Fin.val_natAdd]; omega
  simp only [hnu, hu1, hv2, ↓reduceDIte]
  have hs : (⟨(Fin.castAdd (n₁ * t) (Fin.natAdd N₁ s)).val - N₁, by omega⟩ :
      Fin (n₁ * (t * (t + 1)))) = s := by ext; simp
  have hp : (⟨(Fin.natAdd (N₁ + n₁ * (t * (t + 1))) p).val - (N₁ + n₁ * (t * (t + 1))),
      by omega⟩ : Fin (n₁ * t)) = p := by ext; simp
  rw [hs, hp]

private theorem collapseEdge_b2_out {m n₁ N₁ t : Nat}
    (C : XORCircuit m n₁ N₁) (walk : Fin n₁ → Fin t → Fin n₁)
    (p : Fin (n₁ * t)) (v : Fin ((N₁ + n₁ * (t * (t + 1))) + n₁ * t)) :
    collapseEdge C walk (Fin.natAdd (N₁ + n₁ * (t * (t + 1))) p) v = false := by
  unfold collapseEdge
  have h1 : ¬ ((Fin.natAdd (N₁ + n₁ * (t * (t + 1))) p).val < N₁) := by
    simp only [Fin.val_natAdd]; omega
  have h2 : ¬ ((Fin.natAdd (N₁ + n₁ * (t * (t + 1))) p).val < N₁ + n₁ * (t * (t + 1))) := by
    simp only [Fin.val_natAdd]; omega
  simp only [h1, h2, ↓reduceDIte]

/-- **Top-Layer Affine Symbol-Hash Collapse (`collapseAffineWalkHash`):**
Given a depth-`d` (`1 ≤ d`) `XORCircuit m n₁ N₁` and an alphabet-amplification map
`walk : Fin n₁ → Fin t → Fin n₁`, collapses `C`'s output parity gates directly into `n₁ * t`
arbitrary Boolean output gates computing `affineSymbolHash` on the `t`-bit symbol
`a ↦ C.eval x (walk q a)` and per-symbol `t * (t + 1)`-bit seed `R_q`, keeping circuit depth
at most `d` without adding an extra layer. -/
noncomputable def collapseAffineWalkHash {m n₁ N₁ t : Nat}
    (C : XORCircuit m n₁ N₁) (walk : Fin n₁ → Fin t → Fin n₁) :
    ArbitraryGateCircuit (m + n₁ * (t * (t + 1))) (n₁ * t)
      ((N₁ + n₁ * (t * (t + 1))) + n₁ * t) :=
  let r := n₁ * (t * (t + 1))
  let n₀ := n₁ * t
  { edge := collapseEdge C walk
    dag := fun u v he => by
      unfold collapseEdge at he
      dsimp only at he
      split_ifs at he with hu hv hv2 hu1 hv2'
      · exact C.dag _ _ he
      · omega
      · omega
    inputs :=
      { toFun := fun idx =>
          if h : idx.val < m then
            Fin.castAdd n₀ (Fin.castAdd r (C.inputs ⟨idx.val, h⟩))
          else
            Fin.castAdd n₀ (Fin.natAdd N₁ ⟨idx.val - m, by omega⟩)
        inj' := fun i₁ i₂ heq => by
          have hv := congrArg Fin.val heq
          dsimp only at hv
          split_ifs at hv with h1 h2 h2
          · simp only [Fin.val_castAdd] at hv
            have hi := C.inputs.injective (Fin.ext hv)
            exact Fin.ext (by simpa using congrArg Fin.val hi)
          · simp only [Fin.val_castAdd, Fin.val_natAdd] at hv
            have := (C.inputs ⟨i₁.val, h1⟩).isLt; omega
          · simp only [Fin.val_castAdd, Fin.val_natAdd] at hv
            have := (C.inputs ⟨i₂.val, h2⟩).isLt; omega
          · simp only [Fin.val_castAdd, Fin.val_natAdd] at hv
            ext; omega }
    outputs := Fin.natAddEmb (N₁ + r)
    inputs_indeg_zero := fun idx u => by
      change collapseEdge C walk u
        (if h : idx.val < m then Fin.castAdd n₀ (Fin.castAdd r (C.inputs ⟨idx.val, h⟩))
         else Fin.castAdd n₀ (Fin.natAdd N₁ (⟨idx.val - m, by omega⟩ : Fin r))) = false
      by_cases hidx : idx.val < m
      · simp only [hidx, ↓reduceDIte]
        unfold collapseEdge
        have hv0 : (Fin.castAdd n₀ (Fin.castAdd r (C.inputs ⟨idx.val, hidx⟩))).val < N₁ := by
          simp [(C.inputs ⟨idx.val, hidx⟩).isLt]
        have hnv2 : ¬ (N₁ + n₁ * (t * (t + 1)) ≤
            (Fin.castAdd n₀ (Fin.castAdd r (C.inputs ⟨idx.val, hidx⟩))).val) := by
          simp only [Fin.val_castAdd]; have := (C.inputs ⟨idx.val, hidx⟩).isLt; omega
        by_cases hu : u.val < N₁
        · simp only [hu, hv0, ↓reduceDIte]
          exact C.inputs_indeg_zero ⟨idx.val, hidx⟩ ⟨u.val, hu⟩
        · by_cases hu1 : u.val < N₁ + n₁ * (t * (t + 1))
          · simp only [hu, hu1, hnv2, ↓reduceDIte]
          · simp only [hu, hu1, ↓reduceDIte]
      · simp only [hidx, ↓reduceDIte]
        unfold collapseEdge
        have hnv0 : ¬ ((Fin.castAdd n₀ (Fin.natAdd N₁ (⟨idx.val - m, by omega⟩ : Fin r))).val <
            N₁) := by
          simp
        have hnv2 : ¬ (N₁ + n₁ * (t * (t + 1)) ≤
            (Fin.castAdd n₀ (Fin.natAdd N₁ (⟨idx.val - m, by omega⟩ : Fin r))).val) := by
          simp only [Fin.val_castAdd, Fin.val_natAdd]; omega
        by_cases hu : u.val < N₁
        · simp only [hu, hnv0, hnv2, ↓reduceDIte]
        · by_cases hu1 : u.val < N₁ + n₁ * (t * (t + 1))
          · simp only [hu, hu1, hnv2, ↓reduceDIte]
          · simp only [hu, hu1, ↓reduceDIte]
    gate := fun v f =>
      if hv0 : v.val < N₁ then
        C.toArbitraryGateCircuit.gate ⟨v.val, hv0⟩ (fun u₁ hu₁ =>
          f (Fin.castAdd n₀ (Fin.castAdd r u₁)) (by
            unfold collapseEdge
            have hu' : (Fin.castAdd n₀ (Fin.castAdd r u₁)).val < N₁ := by simp [u₁.isLt]
            simp only [hu', hv0, ↓reduceDIte]
            exact hu₁))
      else if hv2 : N₁ + r ≤ v.val then
        let p : Fin n₀ := ⟨v.val - (N₁ + r), by omega⟩
        let qj := finProdFinEquiv.symm p
        affineSymbolHash
          (fun a : Fin t => z2ToBool (∑ u₁ : Fin N₁,
            if h : C.edge u₁ (C.outputs (walk qj.1 a)) = true then
              boolToZ2 (f (Fin.castAdd n₀ (Fin.castAdd r u₁)) (by
                have hv_eq : v = Fin.natAdd (N₁ + r) p := by ext; dsimp only [p]; simp; omega
                rw [hv_eq, collapseEdge_b0_b2]
                exact decide_eq_true ⟨a, h⟩))
            else 0))
          (fun k : Fin (t * (t + 1)) =>
            let s : Fin r := finProdFinEquiv (qj.1, k)
            f (Fin.castAdd n₀ (Fin.natAdd N₁ s)) (by
              have hv_eq : v = Fin.natAdd (N₁ + r) p := by ext; dsimp only [p]; simp; omega
              rw [hv_eq, collapseEdge_b1_b2]
              apply decide_eq_true
              dsimp only [s, qj]
              rw [Equiv.symm_apply_apply]))
          qj.2
      else false }

/-- If `1 ≤ d` and `C` has depth `d`, then `collapseAffineWalkHash C walk` also has depth `d`. -/
theorem collapseAffineWalkHash_hasDepth {m n₁ N₁ t d : Nat}
    (C : XORCircuit m n₁ N₁) (walk : Fin n₁ → Fin t → Fin n₁)
    (hd1 : 1 ≤ d) (hdep : C.HasDepth d) :
    (collapseAffineWalkHash C walk).HasDepth d := by
  rcases hdep with ⟨L, hs, hl⟩
  refine ⟨fun v =>
      if hv0 : v.val < N₁ then L ⟨v.val, hv0⟩
      else if N₁ + n₁ * (t * (t + 1)) ≤ v.val then d else 0, ?_, ?_⟩
  · intro u v he
    change collapseEdge C walk u v = true at he
    unfold collapseEdge at he
    dsimp only at he
    split_ifs at he with hu hv hv2 hu1 hv2'
    · simp only [hu, hv, ↓reduceDIte]; exact hs _ _ he
    · simp only [hu, hv, hv2, ↓reduceIte, ↓reduceDIte]
      rcases of_decide_eq_true he with ⟨a, ha⟩
      exact lt_of_lt_of_le (hs _ _ ha) (hl _)
    · have hnu2 : ¬ (N₁ + n₁ * (t * (t + 1)) ≤ u.val) := by omega
      have hnv0 : ¬ (v.val < N₁) := by omega
      simp only [hu, hnu2, hnv0, hv2', ↓reduceIte, ↓reduceDIte]
      exact hd1
  · intro v; dsimp only; split_ifs with hv0 hv2
    · exact hl ⟨v.val, hv0⟩
    · exact le_rfl
    · exact Nat.zero_le d

/-- Wire-count upper bound for `collapseAffineWalkHash C walk` directly in terms of copied output
indegrees and seed wires. -/
theorem collapseAffineWalkHash_wireCount_le {m n₁ N₁ t : Nat}
    (C : XORCircuit m n₁ N₁) (walk : Fin n₁ → Fin t → Fin n₁) :
    (collapseAffineWalkHash C walk).wireCount ≤
      C.wireCount + t * (∑ q : Fin n₁, ∑ a : Fin t, C.indeg (C.outputs (walk q a))) +
      n₁ * t * (t * (t + 1)) := by
  classical
  let r := n₁ * (t * (t + 1))
  let n₀ := n₁ * t
  unfold ArbitraryGateCircuit.wireCount ArbitraryGateCircuit.toDiGraph DiGraph.edgeCount
  rw [Finset.card_filter, Fintype.sum_prod_type]
  change (∑ u : Fin ((N₁ + r) + n₀), ∑ v : Fin ((N₁ + r) + n₀),
      if collapseEdge C walk u v = true then 1 else 0) ≤ _
  rw [Fin.sum_univ_add]
  have hb2 : ∑ u : Fin n₀, ∑ v : Fin ((N₁ + r) + n₀),
      (if collapseEdge C walk (Fin.natAdd (N₁ + r) u) v = true then 1 else 0) = 0 :=
    Finset.sum_eq_zero (fun u _ => Finset.sum_eq_zero (fun v _ => by
      rw [collapseEdge_b2_out]; rfl))
  rw [hb2, add_zero, Fin.sum_univ_add]
  -- Part 1: wires out of Block 0 (`u₀ : Fin N₁`).
  have hb0 : ∑ u₀ : Fin N₁, ∑ v : Fin ((N₁ + r) + n₀),
      (if collapseEdge C walk (Fin.castAdd n₀ (Fin.castAdd r u₀)) v = true then 1 else 0) ≤
      C.wireCount + t * (∑ q : Fin n₁, ∑ a : Fin t, C.indeg (C.outputs (walk q a))) := by
    have hsplit0 : (∑ u₀ : Fin N₁, ∑ v : Fin ((N₁ + r) + n₀),
        if collapseEdge C walk (Fin.castAdd n₀ (Fin.castAdd r u₀)) v = true then 1 else 0) =
        C.wireCount + ∑ u₀ : Fin N₁, ∑ p : Fin n₀,
          if collapseEdge C walk (Fin.castAdd n₀ (Fin.castAdd r u₀))
            (Fin.natAdd (N₁ + r) p) = true then 1 else 0 := by
      have hcw : C.wireCount =
          ∑ u₀ : Fin N₁, ∑ v₀ : Fin N₁, if C.edge u₀ v₀ = true then 1 else 0 := by
        unfold XORCircuit.wireCount ArbitraryGateCircuit.wireCount ArbitraryGateCircuit.toDiGraph
          DiGraph.edgeCount XORCircuit.toArbitraryGateCircuit
        rw [Finset.card_filter, Fintype.sum_prod_type]
      rw [hcw, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro u₀ _
      rw [Fin.sum_univ_add]; congr 1
      rw [Fin.sum_univ_add]
      have hz1 : ∑ s : Fin r,
          (if collapseEdge C walk (Fin.castAdd n₀ (Fin.castAdd r u₀))
            (Fin.castAdd n₀ (Fin.natAdd N₁ s)) = true then 1 else 0) = 0 :=
        Finset.sum_eq_zero (fun s _ => by rw [collapseEdge_b0_b1]; rfl)
      rw [hz1, add_zero]
      apply Finset.sum_congr rfl; intro v₀ _
      rw [collapseEdge_b0_b0]
    rw [hsplit0]
    apply Nat.add_le_add_left
    have hpt : ∀ (u₀ : Fin N₁) (p : Fin n₀),
        (if collapseEdge C walk (Fin.castAdd n₀ (Fin.castAdd r u₀))
            (Fin.natAdd (N₁ + r) p) = true then 1 else 0) ≤
        ∑ a : Fin t,
          if C.edge u₀ (C.outputs (walk (finProdFinEquiv.symm p).1 a)) = true then 1 else 0 := by
      intro u₀ p
      rw [collapseEdge_b0_b2]
      by_cases hex : ∃ a : Fin t, C.edge u₀ (C.outputs (walk (finProdFinEquiv.symm p).1 a)) = true
      · rw [decide_eq_true hex]; simp only [↓reduceIte]
        rcases hex with ⟨a₀, ha₀⟩
        have hle1 : 1 ≤
            (if C.edge u₀ (C.outputs (walk (finProdFinEquiv.symm p).1 a₀)) = true then 1 else 0) :=
          by rw [ha₀]; simp
        exact le_trans hle1 (Finset.single_le_sum (f := fun a : Fin t =>
          if C.edge u₀ (C.outputs (walk (finProdFinEquiv.symm p).1 a)) = true then 1 else 0)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ a₀))
      · rw [decide_eq_false hex]; simp
    have hstep1 : (∑ u₀ : Fin N₁, ∑ p : Fin n₀,
        if collapseEdge C walk (Fin.castAdd n₀ (Fin.castAdd r u₀))
          (Fin.natAdd (N₁ + r) p) = true then 1 else 0) ≤
        ∑ p : Fin n₀, ∑ a : Fin t, C.indeg (C.outputs (walk (finProdFinEquiv.symm p).1 a)) := by
      calc (∑ u₀ : Fin N₁, ∑ p : Fin n₀,
              if collapseEdge C walk (Fin.castAdd n₀ (Fin.castAdd r u₀))
                (Fin.natAdd (N₁ + r) p) = true then 1 else 0)
          ≤ ∑ u₀ : Fin N₁, ∑ p : Fin n₀, ∑ a : Fin t,
              if C.edge u₀ (C.outputs (walk (finProdFinEquiv.symm p).1 a)) = true then 1 else 0 :=
            Finset.sum_le_sum (fun u₀ _ => Finset.sum_le_sum (fun p _ => hpt u₀ p))
        _ = ∑ p : Fin n₀, ∑ a : Fin t, ∑ u₀ : Fin N₁,
              if C.edge u₀ (C.outputs (walk (finProdFinEquiv.symm p).1 a)) = true then 1 else 0 := by
            rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro p _; rw [Finset.sum_comm]
        _ = ∑ p : Fin n₀, ∑ a : Fin t, C.indeg (C.outputs (walk (finProdFinEquiv.symm p).1 a)) := by
            apply Finset.sum_congr rfl; intro p _; apply Finset.sum_congr rfl; intro a _
            unfold XORCircuit.indeg; rw [Finset.card_filter]
    have hstep2 : (∑ p : Fin n₀, ∑ a : Fin t,
        C.indeg (C.outputs (walk (finProdFinEquiv.symm p).1 a))) =
        t * ∑ q : Fin n₁, ∑ a : Fin t, C.indeg (C.outputs (walk q a)) := by
      have heq1 : (∑ p : Fin n₀, ∑ a : Fin t,
          C.indeg (C.outputs (walk (finProdFinEquiv.symm p).1 a))) =
          ∑ qj : Fin n₁ × Fin t, ∑ a : Fin t, C.indeg (C.outputs (walk qj.1 a)) :=
        Fintype.sum_equiv finProdFinEquiv.symm _ _ (fun _ => rfl)
      rw [heq1, Fintype.sum_prod_type]
      have hconst : ∀ q : Fin n₁,
          (∑ _j : Fin t, ∑ a : Fin t, C.indeg (C.outputs (walk q a))) =
          t * ∑ a : Fin t, C.indeg (C.outputs (walk q a)) := by
        intro q; simp [Finset.sum_const, smul_eq_mul]
      simp_rw [hconst, ← Finset.mul_sum]
    rwa [← hstep2]
  -- Part 2: wires out of Block 1 (`s : Fin r`).
  have hb1 : ∑ s : Fin r, ∑ v : Fin ((N₁ + r) + n₀),
      (if collapseEdge C walk (Fin.castAdd n₀ (Fin.natAdd N₁ s)) v = true then 1 else 0) =
      n₁ * t * (t * (t + 1)) := by
    have hs_each : ∀ s : Fin r,
        (∑ v : Fin ((N₁ + r) + n₀),
          if collapseEdge C walk (Fin.castAdd n₀ (Fin.natAdd N₁ s)) v = true then 1 else 0) = t := by
      intro s
      rw [Fin.sum_univ_add]
      have hz0 : ∑ v' : Fin (N₁ + r),
          (if collapseEdge C walk (Fin.castAdd n₀ (Fin.natAdd N₁ s))
            (Fin.castAdd n₀ v') = true then 1 else 0) = 0 :=
        Finset.sum_eq_zero (fun v' _ => by rw [collapseEdge_b1_b01]; rfl)
      rw [hz0, zero_add]
      have hp_rew : (∑ p : Fin n₀,
          if collapseEdge C walk (Fin.castAdd n₀ (Fin.natAdd N₁ s))
            (Fin.natAdd (N₁ + r) p) = true then 1 else 0) =
          ∑ p : Fin n₀, if (finProdFinEquiv.symm s).1 = (finProdFinEquiv.symm p).1 then 1 else 0 := by
        apply Finset.sum_congr rfl; intro p _
        rw [collapseEdge_b1_b2]
        simp only [decide_eq_true_eq]
      rw [hp_rew]
      refine (Fintype.sum_equiv finProdFinEquiv.symm _
        (fun qj : Fin n₁ × Fin t => if (finProdFinEquiv.symm s).1 = qj.1 then 1 else 0)
        (fun _ => rfl)).trans ?_
      rw [Fintype.sum_prod_type]
      have hq : ∀ q : Fin n₁,
          (∑ _j : Fin t, if (finProdFinEquiv.symm s).1 = q then (1 : Nat) else 0) =
          if q = (finProdFinEquiv.symm s).1 then t else 0 := by
        intro q
        by_cases h : (finProdFinEquiv.symm s).1 = q
        · rw [h]; simp
        · have h' : q ≠ (finProdFinEquiv.symm s).1 := Ne.symm h
          simp only [h, h', ↓reduceIte, Finset.sum_const_zero]
      simp_rw [hq]
      simp [Finset.sum_ite_eq']
    simp_rw [hs_each]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, r]
    ring
  rw [hb1]
  exact Nat.add_le_add_right hb0 _

/-- Exact output evaluation of `collapseAffineWalkHash C walk` on `Fin.append x R`. -/
theorem collapseAffineWalkHash_eval {m n₁ N₁ t : Nat}
    (C : XORCircuit m n₁ N₁) (walk : Fin n₁ → Fin t → Fin n₁)
    (x : Fin m → Bool) (R : Fin (n₁ * (t * (t + 1))) → Bool) (p : Fin (n₁ * t)) :
    (collapseAffineWalkHash C walk).eval (Fin.append x R) p =
      affineSymbolHash
        (fun a : Fin t => C.eval x (walk (finProdFinEquiv.symm p).1 a))
        (fun k : Fin (t * (t + 1)) => R (finProdFinEquiv ((finProdFinEquiv.symm p).1, k)))
        (finProdFinEquiv.symm p).2 := by
  classical
  let r := n₁ * (t * (t + 1))
  let n₀ := n₁ * t
  let H := collapseAffineWalkHash C walk
  have hH_in_left : ∀ i : Fin m,
      H.inputs (Fin.castAdd r i) = Fin.castAdd n₀ (Fin.castAdd r (C.inputs i)) := by
    intro i
    change (if h : (Fin.castAdd r i).val < m then
        Fin.castAdd n₀ (Fin.castAdd r (C.inputs ⟨(Fin.castAdd r i).val, h⟩))
      else _) = _
    simp only [Fin.val_castAdd, i.isLt, ↓reduceDIte, Fin.eta]
  have hH_in_right : ∀ s : Fin r,
      H.inputs (Fin.natAdd m s) = Fin.castAdd n₀ (Fin.natAdd N₁ s) := by
    intro s
    have hnm : ¬ ((Fin.natAdd m s).val < m) := by simp
    change (if h : (Fin.natAdd m s).val < m then _
      else Fin.castAdd n₀ (Fin.natAdd N₁ ⟨(Fin.natAdd m s).val - m, by omega⟩)) = _
    simp only [hnm, ↓reduceDIte]
    congr 2; ext; simp
  have hb0 : ∀ u₀ : Fin N₁,
      H.evalVal (Fin.append x R) (Fin.castAdd n₀ (Fin.castAdd r u₀)) =
        C.toArbitraryGateCircuit.evalVal x u₀ := by
    intro u₀
    induction hk : u₀.val using Nat.strong_induction_on generalizing u₀ with
    | h idx ih =>
        by_cases hex : ∃ i : Fin m, C.inputs i = u₀
        · rcases hex with ⟨i, rfl⟩
          rw [← hH_in_left i, H.evalVal_input, Fin.append_left]
          exact (C.toArbitraryGateCircuit.evalVal_input x i).symm
        · have hno1 : ∀ i : Fin m, C.inputs i ≠ u₀ := fun i hi => hex ⟨i, hi⟩
          have hnoH : ∀ idx_in : Fin (m + r),
              H.inputs idx_in ≠ Fin.castAdd n₀ (Fin.castAdd r u₀) := by
            intro idx_in hi
            by_cases hm : idx_in.val < m
            · have heq_idx : idx_in = Fin.castAdd r ⟨idx_in.val, hm⟩ := by ext; rfl
              rw [heq_idx, hH_in_left] at hi
              have hv := congrArg Fin.val hi
              simp only [Fin.val_castAdd] at hv
              exact hno1 ⟨idx_in.val, hm⟩ (Fin.ext hv)
            · have heq_idx : idx_in = Fin.natAdd m ⟨idx_in.val - m, by omega⟩ := by
                ext; simp; omega
              rw [heq_idx, hH_in_right] at hi
              have hv := congrArg Fin.val hi
              simp only [Fin.val_castAdd, Fin.val_natAdd] at hv
              have := u₀.isLt; omega
          rw [H.evalVal_nonInput _ hnoH, C.toArbitraryGateCircuit.evalVal_nonInput x hno1]
          have hu0_lt : (Fin.castAdd n₀ (Fin.castAdd r u₀)).val < N₁ := by simp [u₀.isLt]
          have hu0_eq : (⟨(Fin.castAdd n₀ (Fin.castAdd r u₀)).val, hu0_lt⟩ : Fin N₁) = u₀ := by
            ext; simp
          change (if hv0 : (Fin.castAdd n₀ (Fin.castAdd r u₀)).val < N₁ then
              C.toArbitraryGateCircuit.gate ⟨(Fin.castAdd n₀ (Fin.castAdd r u₀)).val, hv0⟩
                (fun u₁ _ => H.evalVal (Fin.append x R) (Fin.castAdd n₀ (Fin.castAdd r u₁)))
            else _) = _
          simp only [hu0_lt, ↓reduceDIte]
          have hgate_eq : ∀ (v' : Fin N₁) (_ : v' = u₀)
              (g : (u₁ : Fin N₁) → C.edge u₁ v' = true → Bool)
              (_ : ∀ (u₁ : Fin N₁) (hu' : C.edge u₁ v' = true),
                g u₁ hu' = C.toArbitraryGateCircuit.evalVal x u₁),
              C.toArbitraryGateCircuit.gate v' g =
                C.toArbitraryGateCircuit.gate u₀
                  (fun u₁ _ => C.toArbitraryGateCircuit.evalVal x u₁) := by
            rintro v' rfl g hg; congr 1; funext u₁ hu₁; exact hg u₁ hu₁
          apply hgate_eq _ hu0_eq
          intro u₁ hu'
          have hu₁ : C.edge u₁ u₀ = true := hu0_eq ▸ hu'
          exact ih u₁.val (hk ▸ C.dag u₁ u₀ hu₁) u₁ rfl
  have hb1 : ∀ s : Fin r,
      H.evalVal (Fin.append x R) (Fin.castAdd n₀ (Fin.natAdd N₁ s)) = R s := by
    intro s
    rw [← hH_in_right s, H.evalVal_input, Fin.append_right]
  have hno_out : ∀ idx_in : Fin (m + r), H.inputs idx_in ≠ H.outputs p := by
    intro idx_in hi
    by_cases hm : idx_in.val < m
    · have heq_idx : idx_in = Fin.castAdd r ⟨idx_in.val, hm⟩ := by ext; rfl
      rw [heq_idx, hH_in_left] at hi
      have hv := congrArg Fin.val hi
      simp only [H, collapseAffineWalkHash, Fin.val_castAdd, Fin.natAddEmb_apply,
        Fin.val_natAdd] at hv
      have := (C.inputs ⟨idx_in.val, hm⟩).isLt; omega
    · have heq_idx : idx_in = Fin.natAdd m ⟨idx_in.val - m, by omega⟩ := by ext; simp; omega
      rw [heq_idx, hH_in_right] at hi
      have hv := congrArg Fin.val hi
      simp only [H, collapseAffineWalkHash, Fin.val_castAdd, Fin.val_natAdd,
        Fin.natAddEmb_apply] at hv
      omega
  change H.evalVal (Fin.append x R) (H.outputs p) = _
  rw [H.evalVal_nonInput _ hno_out]
  have hnv0 : ¬ ((H.outputs p).val < N₁) := by
    simp only [H, collapseAffineWalkHash, Fin.natAddEmb_apply, Fin.val_natAdd]; omega
  have hv2 : N₁ + r ≤ (H.outputs p).val := by
    simp only [H, collapseAffineWalkHash, Fin.natAddEmb_apply, Fin.val_natAdd]; omega
  have hp_eq : (⟨(H.outputs p).val - (N₁ + r), by omega⟩ : Fin n₀) = p := by
    ext; simp [H, collapseAffineWalkHash, r]
  have hgate_out : H.gate (H.outputs p) (fun u _ => H.evalVal (Fin.append x R) u) =
      affineSymbolHash
        (fun a : Fin t => z2ToBool (∑ u₁ : Fin N₁,
          if C.edge u₁ (C.outputs (walk (finProdFinEquiv.symm p).1 a)) = true then
            boolToZ2 (H.evalVal (Fin.append x R) (Fin.castAdd n₀ (Fin.castAdd r u₁)))
          else 0))
        (fun k : Fin (t * (t + 1)) =>
          H.evalVal (Fin.append x R)
            (Fin.castAdd n₀ (Fin.natAdd N₁ (finProdFinEquiv ((finProdFinEquiv.symm p).1, k)))))
        (finProdFinEquiv.symm p).2 := by
    change (if hv0' : (H.outputs p).val < N₁ then _
      else if hv2' : N₁ + r ≤ (H.outputs p).val then _ else false) = _
    simp only [hnv0, hv2, ↓reduceDIte, dite_eq_ite]
    rw [hp_eq]
  rw [hgate_out]
  congr 1
  · funext a
    rw [C.eval_eq_z2ToBool]
    congr 1
    unfold XORCircuit.evalZ2
    rw [C.evalValZ2_nonInput _ (fun i => C.inputs_outputs_disjoint i _)]
    apply Finset.sum_congr rfl; intro u₁ _
    rw [hb0 u₁]
    split_ifs with he
    · rw [C.evalVal_eq_z2ToBool, boolToZ2_z2ToBool]
    · rfl
  · funext k
    exact hb1 (finProdFinEquiv ((finProdFinEquiv.symm p).1, k))

/-- **Resilient Function Composed with Per-Symbol Affine Hash is Pairwise Independent (IKOS '08):**
Let `1 ≤ t` and let `L : (Fin (n₁ * t) → Bool) → (Fin m → Bool)` be `k`-resilient. For any two
`t`-bit symbol vectors `S₁, S₂ : Fin n₁ → Fin t → Bool` agreeing on at most `k / t` coordinates
(`Same.card * t ≤ k`), applying independent copies of `affineSymbolHash` to the `n₁` symbols
followed by `L` achieves exact collision probability `1 / 2 ^ (2 * m)` for every output pair
`(y₁, y₂)`. -/
theorem resilient_comp_symbol_hash_pairwise_indep {n₁ t m k : Nat} (ht : 1 ≤ t)
    {L : (Fin (n₁ * t) → Bool) → (Fin m → Bool)} (hres : IsResilient L k)
    (S₁ S₂ : Fin n₁ → Fin t → Bool)
    (hSame_le : ((Finset.univ : Finset (Fin n₁)).filter (fun q => S₁ q = S₂ q)).card * t ≤ k)
    (y₁ y₂ : Fin m → Bool) :
    let symVec (S : Fin n₁ → Fin t → Bool) (R : Fin (n₁ * (t * (t + 1))) → Bool) :
        Fin (n₁ * t) → Bool :=
      fun p => affineSymbolHash (S (finProdFinEquiv.symm p).1)
        (fun c => R (finProdFinEquiv ((finProdFinEquiv.symm p).1, c)))
        (finProdFinEquiv.symm p).2
    ((Finset.univ.filter (fun R : Fin (n₁ * (t * (t + 1))) → Bool =>
      L (symVec S₁ R) = y₁ ∧ L (symVec S₂ R) = y₂)).card : ℝ) /
      ((2 : ℝ) ^ (n₁ * (t * (t + 1)))) =
    1 / ((2 : ℝ) ^ (2 * m)) := by
  classical
  intro symVec
  let Same : Finset (Fin n₁) := Finset.univ.filter (fun q => S₁ q = S₂ q)
  let Fix : Finset (Fin (n₁ * t)) :=
    Finset.univ.filter (fun p => (finProdFinEquiv.symm p).1 ∈ Same)
  have hFix_card : Fix.card = Same.card * t := by
    have hbij : (Same ×ˢ (Finset.univ : Finset (Fin t))).card = Fix.card := by
      refine Finset.card_bij (fun qj _ => finProdFinEquiv qj) ?_ ?_ ?_
      · intro qj hqj
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          simpa [Equiv.symm_apply_apply] using (Finset.mem_product.mp hqj).1⟩
      · intro a _ b _ h; exact finProdFinEquiv.injective h
      · intro p hp
        refine ⟨finProdFinEquiv.symm p,
          Finset.mem_product.mpr ⟨(Finset.mem_filter.mp hp).2, Finset.mem_univ _⟩,
          finProdFinEquiv.apply_symm_apply p⟩
    rw [← hbij, Finset.card_product, Finset.card_univ, Fintype.card_fin]
  have hFix_le : Fix.card ≤ k := hFix_card ▸ hSame_le
  have hSame_le_n1 : Same.card ≤ n₁ :=
    (Finset.card_le_univ Same).trans (by simp)
  let SameType := {q : Fin n₁ // q ∈ Same}
  let DiffType := {q : Fin n₁ // q ∉ Same}
  let SameSeed := SameType → Fin (t * (t + 1)) → Bool
  let DiffSeed := DiffType → Fin (t * (t + 1)) → Bool
  let FreeType := {p : Fin (n₁ * t) // p ∉ Fix}
  have hDiff_card : Fintype.card DiffType = n₁ - Same.card := by
    have h1 : Finset.univ.filter (fun q : Fin n₁ => q ∉ Same) = Finset.univ \ Same := by
      ext q; simp
    have h2 : (Finset.univ.filter (fun q : Fin n₁ => q ∉ Same)).card = n₁ - Same.card := by
      rw [h1, Finset.card_sdiff_of_subset (Finset.subset_univ Same), Finset.card_univ,
        Fintype.card_fin]
    simpa [DiffType, Fintype.card_subtype] using h2
  have hSame_card_t : Fintype.card SameType = Same.card := Fintype.card_coe Same
  -- Merge `(rSame, rDiff)` into a full seed `Fin (n₁ * (t * (t + 1))) → Bool`.
  let mergeSeed (rs : SameSeed) (rd : DiffSeed) : Fin (n₁ * (t * (t + 1))) → Bool :=
    fun idx =>
      let qk := finProdFinEquiv.symm idx
      if h : qk.1 ∈ Same then rs ⟨qk.1, h⟩ qk.2 else rd ⟨qk.1, h⟩ qk.2
  let splitSeed (R : Fin (n₁ * (t * (t + 1))) → Bool) : SameSeed × DiffSeed :=
    (fun q k => R (finProdFinEquiv (q.val, k)), fun q k => R (finProdFinEquiv (q.val, k)))
  have hequiv_seed : Function.Bijective (fun p : SameSeed × DiffSeed => mergeSeed p.1 p.2) := by
    refine Function.bijective_iff_has_inverse.mpr ⟨splitSeed, ?_, ?_⟩
    · rintro ⟨rs, rd⟩
      apply Prod.ext
      · funext q k; dsimp only [splitSeed, mergeSeed]
        rw [Equiv.symm_apply_apply]; dsimp only
        simp only [q.property, ↓reduceDIte, Subtype.eta]
      · funext q k; dsimp only [splitSeed, mergeSeed]
        rw [Equiv.symm_apply_apply]; dsimp only
        simp only [q.property, ↓reduceDIte, Subtype.eta]
    · intro R; funext idx; dsimp only [splitSeed, mergeSeed]
      split_ifs <;> rw [Prod.mk.eta, finProdFinEquiv.apply_symm_apply]
  have hSameSeed_card : Fintype.card SameSeed = 2 ^ (Same.card * (t * (t + 1))) := by
    rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, hSame_card_t,
      ← pow_mul, mul_comm]
  have hDiffSeed_card : Fintype.card DiffSeed = 2 ^ ((n₁ - Same.card) * (t * (t + 1))) := by
    rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, hDiff_card,
      ← pow_mul, mul_comm]
  -- For fixed `rs : SameSeed`, evaluate the exact number of matching `rd : DiffSeed`.
  have hslice : ∀ rs : SameSeed,
      ((Finset.univ.filter (fun rd : DiffSeed =>
        L (symVec S₁ (mergeSeed rs rd)) = y₁ ∧
        L (symVec S₂ (mergeSeed rs rd)) = y₂)).card : ℝ) =
      (Fintype.card DiffSeed : ℝ) / ((2 : ℝ) ^ (2 * m)) := by
    intro rs
    let cFix : Fin (n₁ * t) → Bool := fun p =>
      let qj := finProdFinEquiv.symm p
      if h : qj.1 ∈ Same then affineSymbolHash (S₁ qj.1) (rs ⟨qj.1, h⟩) qj.2 else false
    let patch (z : FreeType → Bool) : Fin (n₁ * t) → Bool :=
      fun p => if hp : p ∈ Fix then cFix p else z ⟨p, hp⟩
    let freeOf (v : Fin (n₁ * t) → Bool) : FreeType → Bool := fun p => v p.val
    have hsym_patch1 : ∀ rd : DiffSeed,
        symVec S₁ (mergeSeed rs rd) = patch (freeOf (symVec S₁ (mergeSeed rs rd))) := by
      intro rd; funext p
      by_cases hp : p ∈ Fix
      · have hq : (finProdFinEquiv.symm p).1 ∈ Same := (Finset.mem_filter.mp hp).2
        simp only [patch, hp, ↓reduceDIte, cFix, hq, symVec, mergeSeed, Equiv.symm_apply_apply]
      · simp [patch, hp, freeOf]
    have hsym_patch2 : ∀ rd : DiffSeed,
        symVec S₂ (mergeSeed rs rd) = patch (freeOf (symVec S₂ (mergeSeed rs rd))) := by
      intro rd; funext p
      by_cases hp : p ∈ Fix
      · have hq : (finProdFinEquiv.symm p).1 ∈ Same := (Finset.mem_filter.mp hp).2
        have hS12 : S₁ (finProdFinEquiv.symm p).1 = S₂ (finProdFinEquiv.symm p).1 :=
          (Finset.mem_filter.mp hq).2
        simp only [patch, hp, ↓reduceDIte, cFix, hq, symVec, mergeSeed, Equiv.symm_apply_apply,
          hS12]
      · simp [patch, hp, freeOf]
    -- For every `(z₁, z₂) : (FreeType → Bool) × (FreeType → Bool)`, count `rd` inducing `(z₁, z₂)`.
    have hrd_fiber : ∀ (z₁ z₂ : FreeType → Bool),
        (Finset.univ.filter (fun rd : DiffSeed =>
          freeOf (symVec S₁ (mergeSeed rs rd)) = z₁ ∧
          freeOf (symVec S₂ (mergeSeed rs rd)) = z₂)).card =
        (2 ^ (t * (t + 1) - 2 * t)) ^ (n₁ - Same.card) := by
      intro z₁ z₂
      have hp_not_fix : ∀ (q : DiffType) (j : Fin t), finProdFinEquiv (q.val, j) ∉ Fix := by
        intro q j hmem
        have := (Finset.mem_filter.mp hmem).2
        rw [Equiv.symm_apply_apply] at this
        exact q.property this
      let z1At (q : DiffType) : Fin t → Bool :=
        fun j => z₁ ⟨finProdFinEquiv (q.val, j), hp_not_fix q j⟩
      let z2At (q : DiffType) : Fin t → Bool :=
        fun j => z₂ ⟨finProdFinEquiv (q.val, j), hp_not_fix q j⟩
      let P (q : DiffType) (seed : Fin (t * (t + 1)) → Bool) : Prop :=
        affineSymbolHash (S₁ q.val) seed = z1At q ∧ affineSymbolHash (S₂ q.val) seed = z2At q
      have hsym_diff : ∀ (S : Fin n₁ → Fin t → Bool) (rd : DiffSeed)
          (q : Fin n₁) (hq : q ∉ Same) (j : Fin t),
          symVec S (mergeSeed rs rd) (finProdFinEquiv (q, j)) =
            affineSymbolHash (S q) (rd ⟨q, hq⟩) j := by
        intro S rd q hq j
        dsimp only [symVec, mergeSeed]
        simp only [Equiv.symm_apply_apply, hq, ↓reduceDIte]
      have hiff : ∀ rd : DiffSeed,
          (freeOf (symVec S₁ (mergeSeed rs rd)) = z₁ ∧
           freeOf (symVec S₂ (mergeSeed rs rd)) = z₂) ↔
          ∀ q : DiffType, P q (rd q) := by
        intro rd
        constructor
        · rintro ⟨h1, h2⟩ q
          refine ⟨funext (fun j => ?_), funext (fun j => ?_)⟩
          · have hv := congrFun h1 ⟨finProdFinEquiv (q.val, j), hp_not_fix q j⟩
            dsimp only [freeOf, z1At] at hv ⊢
            rwa [hsym_diff S₁ rd q.val q.property j] at hv
          · have hv := congrFun h2 ⟨finProdFinEquiv (q.val, j), hp_not_fix q j⟩
            dsimp only [freeOf, z2At] at hv ⊢
            rwa [hsym_diff S₂ rd q.val q.property j] at hv
        · intro hall
          refine ⟨funext (fun p => ?_), funext (fun p => ?_)⟩
          · let qj := finProdFinEquiv.symm p.val
            have hq_not : qj.1 ∉ Same :=
              fun h => p.property (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
            have hv := congrFun (hall ⟨qj.1, hq_not⟩).1 qj.2
            have hp_val : finProdFinEquiv (qj.1, qj.2) = p.val := by
              dsimp only [qj]; rw [Prod.mk.eta, finProdFinEquiv.apply_symm_apply]
            have hp_eta : (⟨finProdFinEquiv (qj.1, qj.2),
                hp_not_fix ⟨qj.1, hq_not⟩ qj.2⟩ : FreeType) = p :=
              Subtype.ext hp_val
            dsimp only [freeOf]; rw [← hp_val, hsym_diff S₁ rd qj.1 hq_not qj.2, hv]
            dsimp only [z1At]; rw [hp_eta]
          · let qj := finProdFinEquiv.symm p.val
            have hq_not : qj.1 ∉ Same :=
              fun h => p.property (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
            have hv := congrFun (hall ⟨qj.1, hq_not⟩).2 qj.2
            have hp_val : finProdFinEquiv (qj.1, qj.2) = p.val := by
              dsimp only [qj]; rw [Prod.mk.eta, finProdFinEquiv.apply_symm_apply]
            have hp_eta : (⟨finProdFinEquiv (qj.1, qj.2),
                hp_not_fix ⟨qj.1, hq_not⟩ qj.2⟩ : FreeType) = p :=
              Subtype.ext hp_val
            dsimp only [freeOf]; rw [← hp_val, hsym_diff S₂ rd qj.1 hq_not qj.2, hv]
            dsimp only [z2At]; rw [hp_eta]
      have hcard_sub : (Finset.univ.filter (fun rd : DiffSeed => ∀ q : DiffType, P q (rd q))).card =
          Fintype.card (∀ q : DiffType, {seed : Fin (t * (t + 1)) → Bool // P q seed}) := by
        rw [← Fintype.card_subtype]
        refine Fintype.card_congr
          { toFun := fun r q => ⟨r.val q, r.property q⟩
            invFun := fun g => ⟨fun q => (g q).val, fun q => (g q).property⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
      have hfilt_eq : Finset.univ.filter (fun rd : DiffSeed =>
          freeOf (symVec S₁ (mergeSeed rs rd)) = z₁ ∧
          freeOf (symVec S₂ (mergeSeed rs rd)) = z₂) =
          Finset.univ.filter (fun rd : DiffSeed => ∀ q : DiffType, P q (rd q)) := by
        ext rd; simp [hiff rd]
      rw [hfilt_eq, hcard_sub, Fintype.card_pi]
      have hpt_card : ∀ q : DiffType,
          Fintype.card {seed : Fin (t * (t + 1)) → Bool // P q seed} =
          2 ^ (t * (t + 1) - 2 * t) := by
        intro q
        rw [Fintype.card_subtype]
        have hne_q : S₁ q.val ≠ S₂ q.val :=
          fun h => q.property (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        exact affineSymbolHash_fiber_card ht hne_q (z1At q) (z2At q)
      simp_rw [hpt_card]
      rw [Finset.prod_const, Finset.card_univ, hDiff_card]
    let Good₁ : Finset (FreeType → Bool) := Finset.univ.filter (fun z => L (patch z) = y₁)
    let Good₂ : Finset (FreeType → Bool) := Finset.univ.filter (fun z => L (patch z) = y₂)
    have hbiu : Finset.univ.filter (fun rd : DiffSeed =>
        L (symVec S₁ (mergeSeed rs rd)) = y₁ ∧ L (symVec S₂ (mergeSeed rs rd)) = y₂) =
        (Good₁ ×ˢ Good₂).biUnion (fun zz =>
          Finset.univ.filter (fun rd : DiffSeed =>
            freeOf (symVec S₁ (mergeSeed rs rd)) = zz.1 ∧
            freeOf (symVec S₂ (mergeSeed rs rd)) = zz.2)) := by
      ext rd
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Finset.mem_product, Good₁, Good₂]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨(freeOf (symVec S₁ (mergeSeed rs rd)), freeOf (symVec S₂ (mergeSeed rs rd))),
          ⟨?_, ?_⟩, rfl, rfl⟩
        · rwa [← hsym_patch1 rd]
        · rwa [← hsym_patch2 rd]
      · rintro ⟨⟨z₁, z₂⟩, ⟨hz1, hz2⟩, hf1, hf2⟩
        rw [hsym_patch1 rd, hf1, hsym_patch2 rd, hf2]
        exact ⟨hz1, hz2⟩
    have hdisj : ∀ a ∈ Good₁ ×ˢ Good₂, ∀ b ∈ Good₁ ×ˢ Good₂, a ≠ b →
        Disjoint
          (Finset.univ.filter (fun rd : DiffSeed =>
            freeOf (symVec S₁ (mergeSeed rs rd)) = a.1 ∧
            freeOf (symVec S₂ (mergeSeed rs rd)) = a.2))
          (Finset.univ.filter (fun rd : DiffSeed =>
            freeOf (symVec S₁ (mergeSeed rs rd)) = b.1 ∧
            freeOf (symVec S₂ (mergeSeed rs rd)) = b.2)) := by
      intro a _ b _ hne
      rw [Finset.disjoint_left]; intro rd h1 h2
      rcases (Finset.mem_filter.mp h1).2 with ⟨ha1, ha2⟩
      rcases (Finset.mem_filter.mp h2).2 with ⟨hb1, hb2⟩
      exact hne (Prod.ext (ha1.symm.trans hb1) (ha2.symm.trans hb2))
    have hcnt_nat : (Finset.univ.filter (fun rd : DiffSeed =>
        L (symVec S₁ (mergeSeed rs rd)) = y₁ ∧ L (symVec S₂ (mergeSeed rs rd)) = y₂)).card =
        Good₁.card * Good₂.card * (2 ^ (t * (t + 1) - 2 * t)) ^ (n₁ - Same.card) := by
      rw [hbiu, Finset.card_biUnion hdisj]
      trans (∑ _zz ∈ Good₁ ×ˢ Good₂, (2 ^ (t * (t + 1) - 2 * t)) ^ (n₁ - Same.card))
      · apply Finset.sum_congr rfl; intro zz _; exact hrd_fiber zz.1 zz.2
      · rw [Finset.sum_const, Finset.card_product, smul_eq_mul]
    have hr1 := hres Fix hFix_le cFix y₁
    have hr2 := hres Fix hFix_le cFix y₂
    have hfree_exp : n₁ * t - Fix.card = (n₁ - Same.card) * t := by
      rw [hFix_card, ← Nat.sub_mul]
    have h2free : (0 : ℝ) < (2 : ℝ) ^ ((n₁ - Same.card) * t) := by positivity
    have hg1 : (Good₁.card : ℝ) =
        ((2 : ℝ) ^ ((n₁ - Same.card) * t)) * (1 / ((2 : ℝ) ^ m)) := by
      have hr1' : (Good₁.card : ℝ) / ((2 : ℝ) ^ ((n₁ - Same.card) * t)) = 1 / ((2 : ℝ) ^ m) := by
        simpa [Good₁, patch, hfree_exp] using hr1
      have h := (div_eq_iff (ne_of_gt h2free)).mp hr1'; linarith
    have hg2 : (Good₂.card : ℝ) =
        ((2 : ℝ) ^ ((n₁ - Same.card) * t)) * (1 / ((2 : ℝ) ^ m)) := by
      have hr2' : (Good₂.card : ℝ) / ((2 : ℝ) ^ ((n₁ - Same.card) * t)) = 1 / ((2 : ℝ) ^ m) := by
        simpa [Good₂, patch, hfree_exp] using hr2
      have h := (div_eq_iff (ne_of_gt h2free)).mp hr2'; linarith
    have h2le : 2 * t ≤ t * (t + 1) := by nlinarith
    have hexp_join : (n₁ - Same.card) * t + (n₁ - Same.card) * t +
        (t * (t + 1) - 2 * t) * (n₁ - Same.card) =
        (n₁ - Same.card) * (t * (t + 1)) := by
      have h1 : (n₁ - Same.card) * t + (n₁ - Same.card) * t = 2 * t * (n₁ - Same.card) := by ring
      rw [h1, ← Nat.add_mul, Nat.add_sub_of_le h2le, mul_comm]
    calc ((Finset.univ.filter (fun rd : DiffSeed =>
            L (symVec S₁ (mergeSeed rs rd)) = y₁ ∧
            L (symVec S₂ (mergeSeed rs rd)) = y₂)).card : ℝ)
        = (Good₁.card : ℝ) * (Good₂.card : ℝ) *
            ((2 : ℝ) ^ ((t * (t + 1) - 2 * t) * (n₁ - Same.card))) := by
          rw [hcnt_nat, ← pow_mul]; push_cast; ring
      _ = ((2 : ℝ) ^ ((n₁ - Same.card) * t + (n₁ - Same.card) * t +
            (t * (t + 1) - 2 * t) * (n₁ - Same.card))) / ((2 : ℝ) ^ (2 * m)) := by
          have h2m : (2 : ℝ) ^ (2 * m) = (2 : ℝ) ^ m * (2 : ℝ) ^ m := by rw [two_mul, pow_add]
          rw [hg1, hg2, pow_add, pow_add, h2m]
          field_simp
      _ = (Fintype.card DiffSeed : ℝ) / ((2 : ℝ) ^ (2 * m)) := by
          rw [hexp_join, hDiffSeed_card]; push_cast; rfl
  -- Sum over all `rs : SameSeed` using the seed bijection `hequiv_seed`.
  have htot_bij : (Finset.univ.filter (fun R : Fin (n₁ * (t * (t + 1))) → Bool =>
      L (symVec S₁ R) = y₁ ∧ L (symVec S₂ R) = y₂)).card =
      ∑ rs : SameSeed, (Finset.univ.filter (fun rd : DiffSeed =>
        L (symVec S₁ (mergeSeed rs rd)) = y₁ ∧
        L (symVec S₂ (mergeSeed rs rd)) = y₂)).card := by
    have h1 : (Finset.univ.filter (fun R : Fin (n₁ * (t * (t + 1))) → Bool =>
        L (symVec S₁ R) = y₁ ∧ L (symVec S₂ R) = y₂)).card =
        (Finset.univ.filter (fun p : SameSeed × DiffSeed =>
          L (symVec S₁ (mergeSeed p.1 p.2)) = y₁ ∧
          L (symVec S₂ (mergeSeed p.1 p.2)) = y₂)).card := by
      symm
      refine Finset.card_bij (fun p _ => mergeSeed p.1 p.2) ?_ ?_ ?_
      · intro p hp
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩
      · intro a _ b _ h; exact hequiv_seed.1 h
      · intro R hR
        obtain ⟨p, rfl⟩ := hequiv_seed.2 R
        exact ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hR).2⟩, rfl⟩
    rw [h1, Finset.card_filter, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl; intro rs _
    rw [Finset.card_filter]
  have htot_real : ((Finset.univ.filter (fun R : Fin (n₁ * (t * (t + 1))) → Bool =>
      L (symVec S₁ R) = y₁ ∧ L (symVec S₂ R) = y₂)).card : ℝ) =
      ((2 : ℝ) ^ (n₁ * (t * (t + 1)))) / ((2 : ℝ) ^ (2 * m)) := by
    have hcast : ((Finset.univ.filter (fun R : Fin (n₁ * (t * (t + 1))) → Bool =>
        L (symVec S₁ R) = y₁ ∧ L (symVec S₂ R) = y₂)).card : ℝ) =
        ∑ rs : SameSeed, ((Finset.univ.filter (fun rd : DiffSeed =>
          L (symVec S₁ (mergeSeed rs rd)) = y₁ ∧
          L (symVec S₂ (mergeSeed rs rd)) = y₂)).card : ℝ) := by exact_mod_cast htot_bij
    rw [hcast]
    calc ∑ rs : SameSeed, ((Finset.univ.filter (fun rd : DiffSeed =>
            L (symVec S₁ (mergeSeed rs rd)) = y₁ ∧
            L (symVec S₂ (mergeSeed rs rd)) = y₂)).card : ℝ)
        = ∑ _rs : SameSeed, ((Fintype.card DiffSeed : ℝ) / ((2 : ℝ) ^ (2 * m))) :=
          Finset.sum_congr rfl (fun rs _ => hslice rs)
      _ = (Fintype.card SameSeed : ℝ) * ((Fintype.card DiffSeed : ℝ) / ((2 : ℝ) ^ (2 * m))) := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ = ((2 : ℝ) ^ (Same.card * (t * (t + 1)) + (n₁ - Same.card) * (t * (t + 1)))) /
            ((2 : ℝ) ^ (2 * m)) := by
          rw [hSameSeed_card, hDiffSeed_card, pow_add]; push_cast; ring
      _ = ((2 : ℝ) ^ (n₁ * (t * (t + 1)))) / ((2 : ℝ) ^ (2 * m)) := by
          rw [← Nat.add_mul, Nat.add_sub_of_le hSame_le_n1]
  rw [htot_real]
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (n₁ * (t * (t + 1))) := by positivity
  field_simp

/-- **Theorem 5 (Bounded-Depth Arbitrary-Gate Pairwise-Independent Hash Circuits, IKOS '08 / GKPV 2012/2013):**
Given any family of depth-`d` (`1 ≤ d`) `XORCircuit`s computing `(1 / M_rate, δ)`-good linear codes
(`1 ≤ M_rate`, `0 < δ ≤ 1`, `m ≥ m₀ ≥ 1`) with wire bound `w : Nat → ℝ`, combining:
1. `lemma31_unconditional_alphabet_amplification` (amplifying distance `δ` to `1 - δ / 2` over `{0,1}^t`),
2. `collapseAffineWalkHash` (collapsing the top XOR layer with per-symbol `affineSymbolHash` in depth `d`),
3. `corollary33_depth_d_resilient_xor` + `IsResilient.truncate` (depth-`d` `k`-resilient linear extractor),
and `compArbitrary` yields a depth-`(2 * d)` `ArbitraryGateCircuit (m + r) m N_H` (`r ≤ c * m`)
computing an exact pairwise-independent hash function with `(H.wireCount : ℝ) ≤ c * (w m + w (t * m) + m)`. -/
theorem theorem5_ikos_pairwise_indep_hash {d M_rate m₀ : Nat} {δ : ℝ} {w : Nat → ℝ}
    (hd1 : 1 ≤ d) (hM : 1 ≤ M_rate) (hm₀ : 1 ≤ m₀) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hcode : ∀ k : Nat, m₀ ≤ k →
      ∃ (N : Nat) (C : XORCircuit k (M_rate * k) N),
        C.HasDepth d ∧ (C.wireCount : ℝ) ≤ w k ∧
        IsGoodCode C.toArbitraryGateCircuit.eval (1 / (M_rate : ℝ)) δ) :
    ∃ (t c : Nat), 1 ≤ t ∧ 1 ≤ c ∧ t ≤ c ∧
      ∀ m : Nat, m₀ ≤ m →
        ∃ (r N_H : Nat) (H : ArbitraryGateCircuit (m + r) m N_H),
          r ≤ c * m ∧
          H.HasDepth (2 * d) ∧
          (H.wireCount : ℝ) ≤ (c : ℝ) * (w m + w (t * m) + (m : ℝ)) ∧
          IsPairwiseIndepHash (fun (x : Fin m → Bool) (R : Fin r → Bool) =>
            H.eval (Fin.append x R)) := by
  have hε0 : 0 < δ / 2 := by linarith
  have hε1 : δ / 2 < 1 := by linarith
  obtain ⟨t, ht1, hamp⟩ := lemma31_unconditional_alphabet_amplification hδ0 hδ1 hε0 hε1
  let c : Nat := max t ((1 + 4 * t ^ 2) + M_rate * t ^ 2 * (t + 1) + M_rate * (t * (t + 1)))
  have hc1 : 1 ≤ c := le_trans ht1 (le_max_left _ _)
  have htc : t ≤ c := le_max_left _ _
  refine ⟨t, c, ht1, hc1, htc, fun m hm => ?_⟩
  have hm1 : 1 ≤ m := le_trans hm₀ hm
  -- Stage 1: depth-`d` XOR code `C₁` at message length `m` (`n₁ = M_rate * m`) + walk amplification.
  obtain ⟨N₁, C₁, hdep₁, hwire₁, hgood₁⟩ := hcode m hm
  let n₁ := M_rate * m
  have hn₁_pos : 1 ≤ n₁ := Nat.mul_pos hM hm1
  have hmn₁ : m ≤ n₁ := Nat.le_mul_of_pos_left m hM
  have hwt₁ : ∀ x : Fin m → Bool, 1 ≤ hammingWeight x →
      δ * (n₁ : ℝ) ≤ (hammingWeight (C₁.eval x) : ℝ) := by
    intro x hx1
    have hne : x ≠ (fun _ => false) := by intro h0; subst h0; simp [hammingWeight] at hx1
    have hd := hgood₁.2 x (fun _ => false) hne
    have hzero : C₁.toArbitraryGateCircuit.eval (fun _ => false) = fun _ => false := by
      funext j
      change C₁.eval (fun _ => false) j = false
      rw [XORCircuit.eval_eq_z2ToBool]
      have hz0 : (fun _ : Fin m => boolToZ2 false) = fun _ => 0 := by funext _; rfl
      rw [hz0]
      change z2ToBool (C₁.evalValZ2 (fun _ => 0) (C₁.outputs j)) = false
      rw [C₁.evalValZ2_zero]; rfl
    have heq : hammingDist (C₁.toArbitraryGateCircuit.eval x)
        (C₁.toArbitraryGateCircuit.eval (fun _ => false)) = hammingWeight (C₁.eval x) := by
      rw [hzero]; unfold hammingDist hammingWeight; congr 1; ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      change (C₁.eval x j ≠ false) ↔ (C₁.eval x j = true); cases C₁.eval x j <;> decide
    rwa [heq] at hd
  obtain ⟨walk, hwalk_wt, hwalk_wires⟩ := hamp hm1 hmn₁ C₁ hwt₁
  let r := n₁ * (t * (t + 1))
  let n₀ := n₁ * t
  let G₁ := collapseAffineWalkHash C₁ walk
  have hG₁_dep : G₁.HasDepth d := collapseAffineWalkHash_hasDepth C₁ walk hd1 hdep₁
  have hG₁_wire : G₁.wireCount ≤ (1 + 4 * t ^ 2) * C₁.wireCount + n₁ * t * (t * (t + 1)) := by
    have hw := collapseAffineWalkHash_wireCount_le C₁ walk
    calc G₁.wireCount
        ≤ C₁.wireCount + t * (∑ q : Fin n₁, ∑ a : Fin t, C₁.indeg (C₁.outputs (walk q a))) +
            n₁ * t * (t * (t + 1)) := hw
      _ ≤ C₁.wireCount + t * (4 * t * C₁.wireCount) + n₁ * t * (t * (t + 1)) :=
          Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left t hwalk_wires) _) _
      _ = (1 + 4 * t ^ 2) * C₁.wireCount + n₁ * t * (t * (t + 1)) := by ring
  -- Stage 2: depth-`d` XOR code `C₂` at message length `t * m ≥ m₀` (`n₂ = M_rate * (t * m) = n₀`).
  have htm_ge : m₀ ≤ t * m :=
    le_trans hm (Nat.le_mul_of_pos_left m ht1)
  obtain ⟨N₂, C₂, hdep₂, hwire₂, hgood₂⟩ := hcode (t * m) htm_ge
  have hn₂_eq : n₀ = M_rate * (t * m) := by dsimp only [n₀, n₁]; ring
  have hm_le_tm : m ≤ t * m := Nat.le_mul_of_pos_left m ht1
  have ⟨hC2T_dep, hC2T_wire, hC2T_res⟩ := corollary33_depth_d_resilient_xor C₂ hdep₂ hgood₂
  -- Cast `C₂.transpose`'s input width from `M_rate * (t * m)` to `n₀` and truncate outputs to `m`.
  let G₂_raw := castInputsCircuit C₂.transpose.toArbitraryGateCircuit hn₂_eq
  let G₂ := truncateOutputsCircuit G₂_raw hm_le_tm
  have hG₂_dep : G₂.HasDepth d :=
    (truncateOutputsCircuit_spec G₂_raw hm_le_tm).2.1
      ((castInputsCircuit_spec C₂.transpose.toArbitraryGateCircuit hn₂_eq).2.1 hC2T_dep)
  have hG₂_wire : G₂.wireCount = C₂.wireCount := by
    rw [(truncateOutputsCircuit_spec (d := d) G₂_raw hm_le_tm).1,
      (castInputsCircuit_spec (d := d) C₂.transpose.toArbitraryGateCircuit hn₂_eq).1]
    exact hC2T_wire
  have hG₂_disj : ∀ (p : Fin n₀) (j : Fin m), G₂.inputs p ≠ G₂.outputs j := by
    intro p j
    exact C₂.transpose.inputs_outputs_disjoint (Fin.cast hn₂_eq p) (Fin.castLE hm_le_tm j)
  -- Compose `G₁` and `G₂` into `H : ArbitraryGateCircuit (m + r) m _`.
  let H := compArbitrary G₁ G₂
  have hH_dep : H.HasDepth (2 * d) := by
    rw [two_mul]
    exact compArbitrary_hasDepth G₁ G₂ hG₁_dep hG₂_dep
  have hr_le : r ≤ c * m := by
    have hc_r : M_rate * (t * (t + 1)) ≤ c :=
      le_trans (by omega) (le_max_right t _)
    calc r = (M_rate * (t * (t + 1))) * m := by dsimp only [r, n₁]; ring
      _ ≤ c * m := Nat.mul_le_mul_right m hc_r
  have hH_wire : (H.wireCount : ℝ) ≤ (c : ℝ) * (w m + w (t * m) + (m : ℝ)) := by
    have hw_nat : H.wireCount ≤
        (1 + 4 * t ^ 2) * C₁.wireCount + C₂.wireCount + (M_rate * t ^ 2 * (t + 1)) * m := by
      rw [compArbitrary_wireCount, hG₂_wire]
      calc G₁.wireCount + C₂.wireCount
          ≤ ((1 + 4 * t ^ 2) * C₁.wireCount + n₁ * t * (t * (t + 1))) + C₂.wireCount :=
            Nat.add_le_add_right hG₁_wire _
        _ = (1 + 4 * t ^ 2) * C₁.wireCount + C₂.wireCount + (M_rate * t ^ 2 * (t + 1)) * m := by
            dsimp only [n₁]; ring
    have hw_real : (H.wireCount : ℝ) ≤
        ((1 + 4 * t ^ 2 : Nat) : ℝ) * (C₁.wireCount : ℝ) + (C₂.wireCount : ℝ) +
        ((M_rate * t ^ 2 * (t + 1) : Nat) : ℝ) * (m : ℝ) := by
      exact_mod_cast hw_nat
    have hc_a : ((1 + 4 * t ^ 2 : Nat) : ℝ) ≤ (c : ℝ) := by
      exact_mod_cast le_trans (by omega : 1 + 4 * t ^ 2 ≤
        (1 + 4 * t ^ 2) + M_rate * t ^ 2 * (t + 1) + M_rate * (t * (t + 1))) (le_max_right t _)
    have hc_1 : (1 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc1
    have hc_b : ((M_rate * t ^ 2 * (t + 1) : Nat) : ℝ) ≤ (c : ℝ) := by
      exact_mod_cast le_trans (by omega : M_rate * t ^ 2 * (t + 1) ≤
        (1 + 4 * t ^ 2) + M_rate * t ^ 2 * (t + 1) + M_rate * (t * (t + 1))) (le_max_right t _)
    have hwm_nn : (0 : ℝ) ≤ w m := le_trans (Nat.cast_nonneg _) hwire₁
    have hwtm_nn : (0 : ℝ) ≤ w (t * m) := le_trans (Nat.cast_nonneg _) hwire₂
    have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    have hc_nn : (0 : ℝ) ≤ (c : ℝ) := Nat.cast_nonneg c
    have h1_nn : (0 : ℝ) ≤ ((1 + 4 * t ^ 2 : Nat) : ℝ) := Nat.cast_nonneg _
    calc (H.wireCount : ℝ)
        ≤ ((1 + 4 * t ^ 2 : Nat) : ℝ) * (C₁.wireCount : ℝ) + (C₂.wireCount : ℝ) +
            ((M_rate * t ^ 2 * (t + 1) : Nat) : ℝ) * (m : ℝ) := hw_real
      _ ≤ ((1 + 4 * t ^ 2 : Nat) : ℝ) * w m + 1 * w (t * m) +
            ((M_rate * t ^ 2 * (t + 1) : Nat) : ℝ) * (m : ℝ) := by
          linarith [mul_le_mul_of_nonneg_left hwire₁ h1_nn]
      _ ≤ (c : ℝ) * w m + (c : ℝ) * w (t * m) + (c : ℝ) * (m : ℝ) := by
          linarith [mul_le_mul_of_nonneg_right hc_a hwm_nn,
            mul_le_mul_of_nonneg_right hc_1 hwtm_nn,
            mul_le_mul_of_nonneg_right hc_b hm_nn]
      _ = (c : ℝ) * (w m + w (t * m) + (m : ℝ)) := by ring
  -- Pairwise independence via `resilient_comp_symbol_hash_pairwise_indep`.
  refine ⟨r, (N₁ + r + n₀) + N₂, H, hr_le, hH_dep, hH_wire, ?_⟩
  intro x₁ x₂ hne y₁ y₂
  have hn₀_pos : 0 < (n₀ : ℝ) := by
    have : 1 ≤ n₀ := Nat.mul_pos hn₁_pos ht1
    exact_mod_cast this
  let k_res : Nat := Nat.ceil (δ * (n₀ : ℝ)) - 1
  have hδn₀_pos : 1 ≤ Nat.ceil (δ * (n₀ : ℝ)) :=
    Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (mul_pos hδ0 hn₀_pos)).ne'
  have hk_lt : (k_res : ℝ) < δ * (n₀ : ℝ) := by
    by_cases hle1 : δ * (n₀ : ℝ) ≤ 1
    · have hceil1 : Nat.ceil (δ * (n₀ : ℝ)) = 1 :=
        le_antisymm (Nat.ceil_le.mpr (by simpa using hle1)) hδn₀_pos
      have hk0 : k_res = 0 := by dsimp only [k_res]; omega
      rw [hk0]; push_cast; exact mul_pos hδ0 hn₀_pos
    · push Not at hle1
      have hlt_ceil := Nat.ceil_lt_add_one (le_of_lt (mul_pos hδ0 hn₀_pos))
      have hk_cast : (k_res : ℝ) + 1 = (Nat.ceil (δ * (n₀ : ℝ)) : ℝ) := by
        exact_mod_cast Nat.sub_add_cancel hδn₀_pos
      linarith
  have hk_lt_n2 : (k_res : ℝ) < δ * ((M_rate * (t * m) : Nat) : ℝ) := by
    rwa [← hn₂_eq]
  have hres_raw : IsResilient C₂.transpose.eval k_res := hC2T_res k_res hk_lt_n2
  have hres_cast : IsResilient G₂_raw.eval k_res := by
    have hcast_ev : G₂_raw.eval =
        fun z : Fin n₀ → Bool => C₂.transpose.eval (fun i => z (Fin.cast hn₂_eq.symm i)) := by
      funext z
      exact (castInputsCircuit_spec (d := d) C₂.transpose.toArbitraryGateCircuit hn₂_eq).2.2 z
    rw [hcast_ev]
    have hgen : ∀ {a b : Nat} {f : (Fin b → Bool) → (Fin (t * m) → Bool)} (hab : a = b),
        IsResilient f k_res →
        IsResilient (fun z : Fin a → Bool => f (fun i => z (Fin.cast hab.symm i))) k_res := by
      rintro a _ f rfl hf; exact hf
    exact hgen hn₂_eq hres_raw
  have hres_G₂ : IsResilient G₂.eval k_res := by
    have htr_ev : G₂.eval = fun z (j : Fin m) => G₂_raw.eval z (Fin.castLE hm_le_tm j) := by
      funext z j; exact (truncateOutputsCircuit_spec (d := d) G₂_raw hm_le_tm).2.2 z j
    rw [htr_ev]
    exact hres_cast.truncate hm_le_tm
  let S₁ : Fin n₁ → Fin t → Bool := fun q a => C₁.eval x₁ (walk q a)
  let S₂ : Fin n₁ → Fin t → Bool := fun q a => C₁.eval x₂ (walk q a)
  have hSame_le : ((Finset.univ : Finset (Fin n₁)).filter (fun q => S₁ q = S₂ q)).card * t ≤ k_res := by
    let dx : Fin m → Bool := fun i => xor (x₁ i) (x₂ i)
    have hdx1 : 1 ≤ hammingWeight dx := by
      obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hne
      rw [one_le_hammingWeight_iff]
      refine ⟨i₀, ?_⟩
      dsimp only [dx]
      cases h1 : x₁ i₀ <;> cases h2 : x₂ i₀
      · exact absurd (h1.trans h2.symm) hi₀
      · rfl
      · rfl
      · exact absurd (h1.trans h2.symm) hi₀
    have hdiff_ge := hwalk_wt dx hdx1
    have hpart : ((Finset.univ : Finset (Fin n₁)).filter (fun q => S₁ q = S₂ q)).card +
        ((Finset.univ : Finset (Fin n₁)).filter (fun q => S₁ q ≠ S₂ q)).card = n₁ := by
      classical
      rw [← Finset.card_union_of_disjoint]
      · have hun : (Finset.univ.filter (fun q : Fin n₁ => S₁ q = S₂ q)) ∪
            (Finset.univ.filter (fun q : Fin n₁ => S₁ q ≠ S₂ q)) = Finset.univ := by
          ext q; simp [em]
        rw [hun, Finset.card_univ, Fintype.card_fin]
      · rw [Finset.disjoint_left]; intro q h1 h2
        exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
    have hpart_r : (((Finset.univ : Finset (Fin n₁)).filter (fun q => S₁ q = S₂ q)).card : ℝ) +
        (((Finset.univ : Finset (Fin n₁)).filter (fun q => S₁ q ≠ S₂ q)).card : ℝ) = (n₁ : ℝ) := by
      exact_mod_cast hpart
    have hsame_lt_n1 : (((Finset.univ : Finset (Fin n₁)).filter (fun q => S₁ q = S₂ q)).card : ℝ) ≤
        (δ / 2) * (n₁ : ℝ) := by
      have hd' : (1 - δ / 2) * (n₁ : ℝ) ≤
          (((Finset.univ : Finset (Fin n₁)).filter (fun q => S₁ q ≠ S₂ q)).card : ℝ) := by
        have hfeq : (Finset.univ.filter (fun q : Fin n₁ => ∃ a : Fin t, C₁.eval dx (walk q a) = true)).card =
            (Finset.univ.filter (fun q : Fin n₁ => S₁ q ≠ S₂ q)).card := by
          congr 1; ext q
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, S₁, S₂, ne_eq, funext_iff,
            not_forall]
          constructor <;> rintro ⟨a, ha⟩ <;> refine ⟨a, ?_⟩
          · rw [C₁.eval_xor] at ha
            intro heq; rw [heq] at ha
            rcases Bool.dichotomy (C₁.eval x₂ (walk q a)) with hb | hb <;> simp [hb] at ha
          · rw [C₁.eval_xor]
            cases h1 : C₁.eval x₁ (walk q a) <;> cases h2 : C₁.eval x₂ (walk q a)
            · exact absurd (h1.trans h2.symm) ha
            · rfl
            · rfl
            · exact absurd (h1.trans h2.symm) ha
        rwa [hfeq] at hdiff_ge
      linarith
    have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht1
    have hn1_pos_r : (0 : ℝ) < (n₁ : ℝ) := by exact_mod_cast hn₁_pos
    have hsame_t_lt : ((((Finset.univ : Finset (Fin n₁)).filter (fun q => S₁ q = S₂ q)).card * t : Nat) : ℝ) <
        δ * (n₀ : ℝ) := by
      have hmul : (((Finset.univ : Finset (Fin n₁)).filter (fun q => S₁ q = S₂ q)).card : ℝ) * (t : ℝ) ≤
          (δ / 2) * ((n₁ : ℝ) * (t : ℝ)) := by
        have := mul_le_mul_of_nonneg_right hsame_lt_n1 (le_of_lt ht_pos)
        linarith
      have hn₀_r : (n₀ : ℝ) = (n₁ : ℝ) * (t : ℝ) := by dsimp only [n₀]; push_cast; ring
      rw [← hn₀_r] at hmul
      have hhalf : (δ / 2) * (n₀ : ℝ) < δ * (n₀ : ℝ) := by nlinarith
      push_cast
      linarith
    have hlt_ceil : ((Finset.univ : Finset (Fin n₁)).filter (fun q => S₁ q = S₂ q)).card * t <
        Nat.ceil (δ * (n₀ : ℝ)) := by
      by_contra hge; push Not at hge
      have : (Nat.ceil (δ * (n₀ : ℝ)) : ℝ) ≤
          ((((Finset.univ : Finset (Fin n₁)).filter (fun q => S₁ q = S₂ q)).card * t : Nat) : ℝ) := by
        exact_mod_cast hge
      linarith [Nat.le_ceil (δ * (n₀ : ℝ))]
    dsimp only [k_res]; omega
  have hH_ev : ∀ (x : Fin m → Bool) (R : Fin r → Bool),
      H.eval (Fin.append x R) =
        G₂.eval (fun p => affineSymbolHash (fun a => C₁.eval x (walk (finProdFinEquiv.symm p).1 a))
          (fun k => R (finProdFinEquiv ((finProdFinEquiv.symm p).1, k)))
          (finProdFinEquiv.symm p).2) := by
    intro x R
    rw [compArbitrary_eval G₁ G₂ hG₂_disj]
    congr 1; funext p
    exact collapseAffineWalkHash_eval C₁ walk x R p
  simp_rw [hH_ev]
  exact resilient_comp_symbol_hash_pairwise_indep ht1 hres_G₂ S₁ S₂ hSame_le y₁ y₂

/-- **Concrete GKPV Instantiations of Theorem 5 (Depth `4`, Depth `6`, Depth `4k`, and Linear-Wire):**
Plugging **Theorem 20** (`d = 2 → 4`), **Theorem 28** (`d = 3 → 6`), **Corollary 27**
(`d = 2k → 4k` for `k ≥ 2`), and **Theorem 2** (slowly growing depth `O(m)` wires) into
`theorem5_ikos_pairwise_indep_hash` yields explicit bounded-depth arbitrary-gate
pairwise-independent hash circuits with linear seed length `r = O(m)` across every depth regime. -/
theorem theorem5_gkpv_depth_instantiations :
    -- (1) Depth 4 (`2 * 2`): `O(m (lg m / lg lg m)²)` wires and linear seed `r ≤ c₄ * m`.
    (∃ (c₄ M₄ : Nat) (C₄ : ℝ), 1 ≤ c₄ ∧ 0 < C₄ ∧
      ∀ m : Nat, M₄ ≤ m →
        ∃ (r N_H : Nat) (H : ArbitraryGateCircuit (m + r) m N_H),
          r ≤ c₄ * m ∧ H.HasDepth 4 ∧
          (H.wireCount : ℝ) ≤
            C₄ * (m : ℝ) * (Real.logb 2 (m : ℝ) / Real.logb 2 (Real.logb 2 (m : ℝ))) ^ 2 ∧
          IsPairwiseIndepHash (fun x R => H.eval (Fin.append x R))) ∧
    -- (2) Depth 6 (`2 * 3`): `O(m (lg lg m + 1))` wires and linear seed `r ≤ c₆ * m` for all `m ≥ 1`.
    (∃ (c₆ : Nat) (C₆ : ℝ), 1 ≤ c₆ ∧ 0 < C₆ ∧
      ∀ m : Nat, 1 ≤ m →
        ∃ (r N_H : Nat) (H : ArbitraryGateCircuit (m + r) m N_H),
          r ≤ c₆ * m ∧ H.HasDepth 6 ∧
          (H.wireCount : ℝ) ≤ C₆ * (m : ℝ) * ((ceilLog2 (ceilLog2 (c₆ * m)) : ℝ) + 1) ∧
          IsPairwiseIndepHash (fun x R => H.eval (Fin.append x R))) ∧
    -- (3) Depth `4 * k` (`k ≥ 2`): `O(m (λ_k(c_k m) + 1))` wires for all `m ≥ 1`.
    (∀ k : Nat, 2 ≤ k →
      ∃ (c_k : Nat) (C_k : ℝ), 1 ≤ c_k ∧ 0 < C_k ∧
        ∀ m : Nat, 1 ≤ m →
          ∃ (r N_H : Nat) (H : ArbitraryGateCircuit (m + r) m N_H),
            r ≤ c_k * m ∧ H.HasDepth (4 * k) ∧
            (H.wireCount : ℝ) ≤ C_k * (m : ℝ) * ((gkpvLambda k (c_k * m) : ℝ) + 1) ∧
            IsPairwiseIndepHash (fun x R => H.eval (Fin.append x R))) := by
  refine ⟨?_, ?_, ?_⟩
  · -- (1) Depth 4 from Theorem 20 (`d = 2`).
    obtain ⟨C_w, _, m₀_raw, hCw_pos, _, h20⟩ :=
      theorem20_depth2_xor_good_code (κ := 1 / 2) (by norm_num) (by norm_num)
    let m₀ : Nat := max 1 m₀_raw
    have hm₀_1 : 1 ≤ m₀ := le_max_left 1 m₀_raw
    let w₂ (k : Nat) : ℝ :=
      C_w * (k : ℝ) * (Real.logb 2 (k : ℝ) / Real.logb 2 (Real.logb 2 (k : ℝ))) ^ 2
    obtain ⟨t, c, ht1, hc1, htc, h5⟩ :=
      theorem5_ikos_pairwise_indep_hash (d := 2) (M_rate := 32) (m₀ := m₀) (δ := 1 / 8) (w := w₂)
        (by omega) (by omega) hm₀_1 (by norm_num) (by norm_num)
        (fun k hk => by
          obtain ⟨N, C, hdep, hgood, hwire, _⟩ := h20 k (le_trans (le_max_right 1 m₀_raw) hk)
          exact ⟨N, C, hdep, hwire, hgood⟩)
    let M₄ : Nat := max m₀ (max 16 t)
    refine ⟨c, M₄, (c : ℝ) * (C_w + 4 * (t : ℝ) * C_w + 1), hc1, by positivity, fun m hm => ?_⟩
    have hm_m0 : m₀ ≤ m := le_trans (le_max_left _ _) hm
    have hm_16 : 16 ≤ m := le_trans (le_trans (le_max_left 16 t) (le_max_right _ _)) hm
    have hm_t : t ≤ m := le_trans (le_trans (le_max_right 16 t) (le_max_right _ _)) hm
    obtain ⟨r, N_H, H, hr_le, hdep, hwire, hpi⟩ := h5 m hm_m0
    refine ⟨r, N_H, H, hr_le, hdep, ?_, hpi⟩
    -- Bound `w₂ (t * m) ≤ 4 * t * w₂ m` and `m ≤ m * (lg m / lg lg m)²` for `m ≥ max 16 t`.
    have hb2 : (1 : ℝ) < 2 := by norm_num
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have htm_pos : (0 : ℝ) < ((t * m : Nat) : ℝ) := by
      exact_mod_cast Nat.mul_pos ht1 (by omega : 0 < m)
    have hlog_ge4 : (4 : ℝ) ≤ Real.logb 2 (m : ℝ) := by
      have h16 : ((2 : ℝ) ^ (4 : Nat)) ≤ (m : ℝ) := by
        have : (16 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_16
        linarith [show ((2 : ℝ) ^ (4 : Nat)) = 16 by norm_num]
      calc (4 : ℝ) = Real.logb 2 ((2 : ℝ) ^ (4 : Nat)) := by
            rw [Real.logb_pow, Real.logb_self_eq_one hb2]; norm_num
        _ ≤ Real.logb 2 (m : ℝ) := Real.logb_le_logb_of_le hb2 (by positivity) h16
    have hlog_pos : (0 : ℝ) < Real.logb 2 (m : ℝ) := by linarith
    have hllog_ge2 : (2 : ℝ) ≤ Real.logb 2 (Real.logb 2 (m : ℝ)) := by
      have h4 : ((2 : ℝ) ^ (2 : Nat)) ≤ Real.logb 2 (m : ℝ) := by
        linarith [show ((2 : ℝ) ^ (2 : Nat)) = 4 by norm_num]
      calc (2 : ℝ) = Real.logb 2 ((2 : ℝ) ^ (2 : Nat)) := by
            rw [Real.logb_pow, Real.logb_self_eq_one hb2]; norm_num
        _ ≤ Real.logb 2 (Real.logb 2 (m : ℝ)) := Real.logb_le_logb_of_le hb2 (by positivity) h4
    have hllog_pos : (0 : ℝ) < Real.logb 2 (Real.logb 2 (m : ℝ)) := by linarith
    have hlog_le_m : Real.logb 2 (m : ℝ) ≤ (m : ℝ) := by
      have hpow : (m : ℝ) ≤ (2 : ℝ) ^ m := by exact_mod_cast le_of_lt (@Nat.lt_two_pow_self m)
      calc Real.logb 2 (m : ℝ) ≤ Real.logb 2 ((2 : ℝ) ^ m) :=
            Real.logb_le_logb_of_le hb2 hm_pos hpow
        _ = (m : ℝ) := by rw [Real.logb_pow, Real.logb_self_eq_one hb2, mul_one]
    have hllog_le_log : Real.logb 2 (Real.logb 2 (m : ℝ)) ≤ Real.logb 2 (m : ℝ) :=
      Real.logb_le_logb_of_le hb2 hlog_pos hlog_le_m
    have hratio_ge1 : 1 ≤ Real.logb 2 (m : ℝ) / Real.logb 2 (Real.logb 2 (m : ℝ)) :=
      (one_le_div hllog_pos).mpr hllog_le_log
    have hsq_ge1 : 1 ≤ (Real.logb 2 (m : ℝ) / Real.logb 2 (Real.logb 2 (m : ℝ))) ^ 2 := by
      nlinarith
    have htm_ge_m : (m : ℝ) ≤ ((t * m : Nat) : ℝ) := by
      exact_mod_cast Nat.le_mul_of_pos_left m ht1
    have htm_le_sq : ((t * m : Nat) : ℝ) ≤ (m : ℝ) ^ 2 := by
      have : t * m ≤ m * m := Nat.mul_le_mul_right m hm_t
      have h1 : ((t * m : Nat) : ℝ) ≤ ((m * m : Nat) : ℝ) := by exact_mod_cast this
      simpa [sq] using h1
    have hlog_tm_ge : Real.logb 2 (m : ℝ) ≤ Real.logb 2 ((t * m : Nat) : ℝ) :=
      Real.logb_le_logb_of_le hb2 hm_pos htm_ge_m
    have hllog_tm_ge : Real.logb 2 (Real.logb 2 (m : ℝ)) ≤
        Real.logb 2 (Real.logb 2 ((t * m : Nat) : ℝ)) :=
      Real.logb_le_logb_of_le hb2 hlog_pos hlog_tm_ge
    have hlog_tm_le : Real.logb 2 ((t * m : Nat) : ℝ) ≤ 2 * Real.logb 2 (m : ℝ) := by
      calc Real.logb 2 ((t * m : Nat) : ℝ)
          ≤ Real.logb 2 ((m : ℝ) ^ (2 : Nat)) := Real.logb_le_logb_of_le hb2 htm_pos htm_le_sq
        _ = 2 * Real.logb 2 (m : ℝ) := by rw [Real.logb_pow]; norm_num
    have hllog_tm_pos : (0 : ℝ) < Real.logb 2 (Real.logb 2 ((t * m : Nat) : ℝ)) :=
      lt_of_lt_of_le hllog_pos hllog_tm_ge
    have hratio_tm : Real.logb 2 ((t * m : Nat) : ℝ) / Real.logb 2 (Real.logb 2 ((t * m : Nat) : ℝ)) ≤
        2 * (Real.logb 2 (m : ℝ) / Real.logb 2 (Real.logb 2 (m : ℝ))) := by
      rw [div_le_iff₀ hllog_tm_pos]
      calc Real.logb 2 ((t * m : Nat) : ℝ)
          ≤ 2 * Real.logb 2 (m : ℝ) := hlog_tm_le
        _ = (2 * (Real.logb 2 (m : ℝ) / Real.logb 2 (Real.logb 2 (m : ℝ)))) *
              Real.logb 2 (Real.logb 2 (m : ℝ)) := by field_simp
        _ ≤ (2 * (Real.logb 2 (m : ℝ) / Real.logb 2 (Real.logb 2 (m : ℝ)))) *
              Real.logb 2 (Real.logb 2 ((t * m : Nat) : ℝ)) :=
            mul_le_mul_of_nonneg_left hllog_tm_ge (by positivity)
    have hratio_tm_nn : (0 : ℝ) ≤
        Real.logb 2 ((t * m : Nat) : ℝ) / Real.logb 2 (Real.logb 2 ((t * m : Nat) : ℝ)) :=
      div_nonneg (le_of_lt (lt_of_lt_of_le hlog_pos hlog_tm_ge)) (le_of_lt hllog_tm_pos)
    have hsq_tm : (Real.logb 2 ((t * m : Nat) : ℝ) /
        Real.logb 2 (Real.logb 2 ((t * m : Nat) : ℝ))) ^ 2 ≤
        4 * (Real.logb 2 (m : ℝ) / Real.logb 2 (Real.logb 2 (m : ℝ))) ^ 2 := by
      nlinarith
    have hw2_tm : w₂ (t * m) ≤
        4 * (t : ℝ) * C_w * (m : ℝ) *
          (Real.logb 2 (m : ℝ) / Real.logb 2 (Real.logb 2 (m : ℝ))) ^ 2 := by
      dsimp only [w₂]
      have hcast_tm : ((t * m : Nat) : ℝ) = (t : ℝ) * (m : ℝ) := by push_cast; ring
      rw [hcast_tm]
      calc C_w * ((t : ℝ) * (m : ℝ)) *
              (Real.logb 2 ((t : ℝ) * (m : ℝ)) / Real.logb 2 (Real.logb 2 ((t : ℝ) * (m : ℝ)))) ^ 2
          ≤ C_w * ((t : ℝ) * (m : ℝ)) *
              (4 * (Real.logb 2 (m : ℝ) / Real.logb 2 (Real.logb 2 (m : ℝ))) ^ 2) :=
            mul_le_mul_of_nonneg_left (by simpa [hcast_tm] using hsq_tm) (by positivity)
        _ = 4 * (t : ℝ) * C_w * (m : ℝ) *
              (Real.logb 2 (m : ℝ) / Real.logb 2 (Real.logb 2 (m : ℝ))) ^ 2 := by ring
    have hm_le_sq : (m : ℝ) ≤
        (m : ℝ) * (Real.logb 2 (m : ℝ) / Real.logb 2 (Real.logb 2 (m : ℝ))) ^ 2 :=
      le_mul_of_one_le_right (le_of_lt hm_pos) hsq_ge1
    calc (H.wireCount : ℝ)
        ≤ (c : ℝ) * (w₂ m + w₂ (t * m) + (m : ℝ)) := hwire
      _ ≤ (c : ℝ) * (w₂ m +
            4 * (t : ℝ) * C_w * (m : ℝ) *
              (Real.logb 2 (m : ℝ) / Real.logb 2 (Real.logb 2 (m : ℝ))) ^ 2 +
            (m : ℝ) * (Real.logb 2 (m : ℝ) / Real.logb 2 (Real.logb 2 (m : ℝ))) ^ 2) :=
          mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg c)
      _ = ((c : ℝ) * (C_w + 4 * (t : ℝ) * C_w + 1)) * (m : ℝ) *
            (Real.logb 2 (m : ℝ) / Real.logb 2 (Real.logb 2 (m : ℝ))) ^ 2 := by
          dsimp only [w₂]; ring
  · -- (2) Depth 6 from Theorem 28 (`d = 3`).
    obtain ⟨c₃, hc₃, h28⟩ := theorem28_depth3_loglog
    let w₃ (k : Nat) : ℝ := c₃ * (k : ℝ) * ((ceilLog2 (ceilLog2 k) : ℝ) + 1)
    obtain ⟨t, c, ht1, hc1, htc, h5⟩ :=
      theorem5_ikos_pairwise_indep_hash (d := 3) (M_rate := 32) (m₀ := 1) (δ := 1 / 8) (w := w₃)
        (by omega) (by omega) le_rfl (by norm_num) (by norm_num)
        (fun k hk => by
          obtain ⟨N, C, hdep, hwire, _, hgood⟩ := h28 k hk
          exact ⟨N, C, hdep, hwire, hgood⟩)
    refine ⟨c, (c : ℝ) * (c₃ + (t : ℝ) * c₃ + 1), hc1, by positivity, fun m hm => ?_⟩
    obtain ⟨r, N_H, H, hr_le, hdep, hwire, hpi⟩ := h5 m hm
    refine ⟨r, N_H, H, hr_le, hdep, ?_, hpi⟩
    have hm_le_cm : m ≤ c * m := Nat.le_mul_of_pos_left m hc1
    have htm_le_cm : t * m ≤ c * m := Nat.mul_le_mul_right m htc
    have hcl1 : (ceilLog2 (ceilLog2 m) : ℝ) + 1 ≤ (ceilLog2 (ceilLog2 (c * m)) : ℝ) + 1 := by
      exact_mod_cast Nat.add_le_add_right (ceilLog2_mono (ceilLog2_mono hm_le_cm)) 1
    have hcl2 : (ceilLog2 (ceilLog2 (t * m)) : ℝ) + 1 ≤ (ceilLog2 (ceilLog2 (c * m)) : ℝ) + 1 := by
      exact_mod_cast Nat.add_le_add_right (ceilLog2_mono (ceilLog2_mono htm_le_cm)) 1
    have hcl_ge1 : (1 : ℝ) ≤ (ceilLog2 (ceilLog2 (c * m)) : ℝ) + 1 := by
      exact_mod_cast Nat.le_add_left 1 (ceilLog2 (ceilLog2 (c * m)))
    have hw3_m : w₃ m ≤ c₃ * (m : ℝ) * ((ceilLog2 (ceilLog2 (c * m)) : ℝ) + 1) :=
      mul_le_mul_of_nonneg_left hcl1 (by positivity)
    have hw3_tm : w₃ (t * m) ≤ (t : ℝ) * c₃ * (m : ℝ) * ((ceilLog2 (ceilLog2 (c * m)) : ℝ) + 1) := by
      dsimp only [w₃]
      have hcast : ((t * m : Nat) : ℝ) = (t : ℝ) * (m : ℝ) := by push_cast; ring
      rw [hcast]
      calc c₃ * ((t : ℝ) * (m : ℝ)) * ((ceilLog2 (ceilLog2 (t * m)) : ℝ) + 1)
          ≤ c₃ * ((t : ℝ) * (m : ℝ)) * ((ceilLog2 (ceilLog2 (c * m)) : ℝ) + 1) :=
            mul_le_mul_of_nonneg_left hcl2 (by positivity)
        _ = (t : ℝ) * c₃ * (m : ℝ) * ((ceilLog2 (ceilLog2 (c * m)) : ℝ) + 1) := by ring
    have hm_le : (m : ℝ) ≤ (m : ℝ) * ((ceilLog2 (ceilLog2 (c * m)) : ℝ) + 1) :=
      le_mul_of_one_le_right (Nat.cast_nonneg m) hcl_ge1
    calc (H.wireCount : ℝ)
        ≤ (c : ℝ) * (w₃ m + w₃ (t * m) + (m : ℝ)) := hwire
      _ ≤ (c : ℝ) * (c₃ * (m : ℝ) * ((ceilLog2 (ceilLog2 (c * m)) : ℝ) + 1) +
            (t : ℝ) * c₃ * (m : ℝ) * ((ceilLog2 (ceilLog2 (c * m)) : ℝ) + 1) +
            (m : ℝ) * ((ceilLog2 (ceilLog2 (c * m)) : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg c)
      _ = ((c : ℝ) * (c₃ + (t : ℝ) * c₃ + 1)) * (m : ℝ) *
            ((ceilLog2 (ceilLog2 (c * m)) : ℝ) + 1) := by ring
  · -- (3) Depth `4 * k` (`k ≥ 2`) from Corollary 27 (`d = 2 * k`).
    intro k hk
    obtain ⟨c_k, hc_k, h27⟩ := corollary27_higher_depth_lambda hk
    let wk (n : Nat) : ℝ := c_k * (n : ℝ) * ((gkpvLambda k n : ℝ) + 1)
    obtain ⟨t, c, ht1, hc1, htc, h5⟩ :=
      theorem5_ikos_pairwise_indep_hash (d := 2 * k) (M_rate := 32) (m₀ := 1) (δ := 1 / 8) (w := wk)
        (by omega) (by omega) le_rfl (by norm_num) (by norm_num)
        (fun n hn => by
          obtain ⟨N, C, hdep, _, hwire, _, hgood⟩ := h27 n hn
          exact ⟨N, C, hdep, hwire, hgood⟩)
    refine ⟨c, (c : ℝ) * (c_k + (t : ℝ) * c_k + 1), hc1, by positivity, fun m hm => ?_⟩
    obtain ⟨r, N_H, H, hr_le, hdep, hwire, hpi⟩ := h5 m hm
    have h4k : 2 * (2 * k) = 4 * k := by ring
    rw [h4k] at hdep
    refine ⟨r, N_H, H, hr_le, hdep, ?_, hpi⟩
    have hm_le_cm : m ≤ c * m := Nat.le_mul_of_pos_left m hc1
    have htm_le_cm : t * m ≤ c * m := Nat.mul_le_mul_right m htc
    have hlam1 : (gkpvLambda k m : ℝ) + 1 ≤ (gkpvLambda k (c * m) : ℝ) + 1 := by
      exact_mod_cast Nat.add_le_add_right (gkpvLambda_mono k (by omega) _ _ hm_le_cm) 1
    have hlam2 : (gkpvLambda k (t * m) : ℝ) + 1 ≤ (gkpvLambda k (c * m) : ℝ) + 1 := by
      exact_mod_cast Nat.add_le_add_right (gkpvLambda_mono k (by omega) _ _ htm_le_cm) 1
    have hlam_ge1 : (1 : ℝ) ≤ (gkpvLambda k (c * m) : ℝ) + 1 := by
      exact_mod_cast Nat.le_add_left 1 (gkpvLambda k (c * m))
    have hwk_m : wk m ≤ c_k * (m : ℝ) * ((gkpvLambda k (c * m) : ℝ) + 1) :=
      mul_le_mul_of_nonneg_left hlam1 (by positivity)
    have hwk_tm : wk (t * m) ≤ (t : ℝ) * c_k * (m : ℝ) * ((gkpvLambda k (c * m) : ℝ) + 1) := by
      dsimp only [wk]
      have hcast : ((t * m : Nat) : ℝ) = (t : ℝ) * (m : ℝ) := by push_cast; ring
      rw [hcast]
      calc c_k * ((t : ℝ) * (m : ℝ)) * ((gkpvLambda k (t * m) : ℝ) + 1)
          ≤ c_k * ((t : ℝ) * (m : ℝ)) * ((gkpvLambda k (c * m) : ℝ) + 1) :=
            mul_le_mul_of_nonneg_left hlam2 (by positivity)
        _ = (t : ℝ) * c_k * (m : ℝ) * ((gkpvLambda k (c * m) : ℝ) + 1) := by ring
    have hm_le : (m : ℝ) ≤ (m : ℝ) * ((gkpvLambda k (c * m) : ℝ) + 1) :=
      le_mul_of_one_le_right (Nat.cast_nonneg m) hlam_ge1
    calc (H.wireCount : ℝ)
        ≤ (c : ℝ) * (wk m + wk (t * m) + (m : ℝ)) := hwire
      _ ≤ (c : ℝ) * (c_k * (m : ℝ) * ((gkpvLambda k (c * m) : ℝ) + 1) +
            (t : ℝ) * c_k * (m : ℝ) * ((gkpvLambda k (c * m) : ℝ) + 1) +
            (m : ℝ) * ((gkpvLambda k (c * m) : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg c)
      _ = ((c : ℝ) * (c_k + (t : ℝ) * c_k + 1)) * (m : ℝ) *
            ((gkpvLambda k (c * m) : ℝ) + 1) := by ring

/-! ## Section 3: Peano-Free Live Cross-Trunk Bridges (`Superconcentrators`, `GM07`, & `Barriers`) -/

/-- **Cross-Trunk Bridge 1: Unbounded-Depth Linear Superconcentrators vs. Depth-2 Code Wire Separation:**
Contrasts Valiant's linear-size `n`-superconcentrator (`valiantSC n`, `size ≤ 512 * n`,
`IsSuperconcentratorCut`) from `SuperconcentratorGraphCore` against GKPV's unconditional depth-2
arbitrary-gate superlinear wire lower bound (`Ω(n (lg n / lg lg n)²)` for every `(ρ, δ)`-good code)
and matching depth-2 XOR upper bound (`Theorem 8` + `Theorem 20`). -/
theorem gkpv12_superconcentrator_depth2_contrast {ρ δ : ℝ} (hρ0 : 0 < ρ) (hδ0 : 0 < δ) :
    ((∀ n : Nat, (PNP.SuperconcentratorGraphCore.valiantSC n).size ≤ 512 * n) ∧
     (∀ n : Nat,
       PNP.SuperconcentratorGraphCore.IsSuperconcentratorCut
         (PNP.SuperconcentratorGraphCore.valiantSC n))) ∧
    (∃ (c : ℝ) (N₀ : Nat), 0 < c ∧ ∀ {m n N : Nat} (G : ArbitraryGateCircuit m n N),
      N₀ ≤ n → G.HasDepth 2 → IsGoodCode G.eval ρ δ →
      c * (n : ℝ) * (Real.logb 2 (n : ℝ) / Real.logb 2 (Real.logb 2 (n : ℝ))) ^ 2 ≤
        (G.wireCount : ℝ)) ∧
    (∃ (m₀ : Nat) (C_w : ℝ), 0 < C_w ∧ ∀ m : Nat, m₀ ≤ m →
      ∃ (N : Nat) (C : XORCircuit m (32 * m) N),
        C.HasDepth 2 ∧ IsGoodCode C.toArbitraryGateCircuit.eval (1 / 32) (1 / 8) ∧
        (C.wireCount : ℝ) ≤
          C_w * (m : ℝ) * (Real.logb 2 (m : ℝ) / Real.logb 2 (Real.logb 2 (m : ℝ))) ^ 2) := by
  refine ⟨⟨PNP.SuperconcentratorGraphCore.valiantSC_size_le,
      PNP.SuperconcentratorGraphCore.valiantSC_isSuperconcentrator⟩,
    theorem8_depth2_code_wire_lb hρ0 hδ0, ?_⟩
  obtain ⟨C_w, _, m₀, hCw, _, h20⟩ :=
    theorem20_depth2_xor_good_code (κ := 1 / 2) (by norm_num) (by norm_num)
  exact ⟨m₀, C_w, hCw, fun m hm =>
    let ⟨N, C, hdep, hgood, hwire, _⟩ := h20 m hm
    ⟨N, C, hdep, hgood, hwire⟩⟩

/-- Every GKPV `(ρ, δ)`-good binary code `E : {0,1}^m → {0,1}^n` directly satisfies Gál–Miltersen's
`HasMinDistance E ⌈δ n⌉₊` (`GM07SuccinctCellProbeCore`). -/
theorem isGoodCode_hasMinDistance {m n : Nat} {E : (Fin m → Bool) → (Fin n → Bool)} {ρ δ : ℝ}
    (hgood : IsGoodCode E ρ δ) :
    PNP.GM07SuccinctCellProbeCore.HasMinDistance E (Nat.ceil (δ * (n : ℝ))) :=
  fun x₁ x₂ hne => Nat.ceil_le.mpr (hgood.2 x₁ x₂ hne)

/-- Every GKPV `(ρ, δ)`-good binary code `E : {0,1}^m → {0,1}^n` directly satisfies Gál–Miltersen's
`HasAgreementThreshold E (n - ⌈δ n⌉₊ + 1)` (`GM07SuccinctCellProbeCore`). -/
theorem isGoodCode_hasAgreementThreshold {m n : Nat} {E : (Fin m → Bool) → (Fin n → Bool)}
    {ρ δ : ℝ} (hgood : IsGoodCode E ρ δ) :
    PNP.GM07SuccinctCellProbeCore.HasAgreementThreshold E (n - Nat.ceil (δ * (n : ℝ)) + 1) := by
  have h := PNP.GM07SuccinctCellProbeCore.hasAgreementThreshold_of_minDistance
    (isGoodCode_hasMinDistance hgood)
  simpa [Fintype.card_fin] using h

/-- **Cross-Trunk Bridge 2: GKPV Good Codes into Gál–Miltersen (2007) Cell-Probe Lower Bounds:**
Connects any circuit `G : ArbitraryGateCircuit m n N` computing a `(ρ, δ)`-good code (`0 < δ`,
`1 ≤ n`, `⌈δ n⌉₊ ≤ n`) directly into `GM07CodeRedundancyTradeoffCore`'s non-systematic redundancy
bound (`|W|^d ≤ 2^(r + 1)`) and systematic auxiliary-space bound (`2^d ≤ 2 * |Aux|`). -/
theorem gkpv12_gm07_code_cell_probe_bridge {m n N : Nat}
    (G : ArbitraryGateCircuit m n N) {ρ δ : ℝ}
    (hδ0 : 0 < δ) (hn1 : 1 ≤ n) (hD_le : Nat.ceil (δ * (n : ℝ)) ≤ n)
    (hgood : IsGoodCode G.eval ρ δ) :
    (∀ {W : Type} [Fintype W] {s t d r : Nat}
      (_ds : PNP.GM07SuccinctCellProbeCore.SuccinctDS (Fin m → Bool) (Fin n) Bool s W t G.eval),
      PNP.GM07SuccinctCellProbeCore.HasRedundancyBits (Fin m → Bool) s W r →
      d ≤ s → 2 * n * t * d ≤ s * Nat.ceil (δ * (n : ℝ)) →
      Fintype.card W ^ d ≤ 2 ^ (r + 1)) ∧
    (∀ {Aux : Type} [Fintype Aux] [DecidableEq Aux] {t d : Nat}
      (_sys : PNP.GM07SuccinctCellProbeCore.SystematicDS m Bool (Fin n) Bool Aux t G.eval),
      d ≤ m → 2 * n * t * d ≤ m * Nat.ceil (δ * (n : ℝ)) →
      2 ^ d ≤ 2 * Fintype.card Aux) := by
  have hM := isGoodCode_hasAgreementThreshold hgood
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hD_pos : 1 ≤ Nat.ceil (δ * (n : ℝ)) :=
    Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (mul_pos hδ0 hn_pos)).ne'
  have hMN : n - Nat.ceil (δ * (n : ℝ)) + 1 ≤ Fintype.card (Fin n) := by
    rw [Fintype.card_fin]; omega
  have hslack : n - (n - Nat.ceil (δ * (n : ℝ)) + 1) + 1 = Nat.ceil (δ * (n : ℝ)) := by
    omega
  have : Nonempty (Fin m → Bool) := ⟨fun _ => false⟩
  refine ⟨fun ds hred hds hcond => ?_, fun sys hdm hcond => ?_⟩
  · apply PNP.GM07CodeRedundancyTradeoffCore.gm07_nonsystematic_ecc_redundancy_bound ds hred hM hMN hds
    rwa [Fintype.card_fin, hslack]
  · have h := PNP.GM07CodeRedundancyTradeoffCore.gm07_systematic_ecc_pow_bound sys hM hMN hdm
      (by rwa [Fintype.card_fin, hslack])
    simpa [Fintype.card_bool] using h

/-- **Cross-Trunk Bridge 3: Peano-Free GKPV Bounded-Depth Wire Bounds & Complexity-Barrier Landscape:**
Unites GKPV's unconditional bounded-depth code and hashing bounds (`Theorem 8`, `Theorem 28`,
`Corollary 27`, `Theorem 2`, `Theorem 5`) with the Peano-free three-barriers theorem
(`AlgebrizationBarrier.three_barriers_p_vs_np_synthesis`) and unconditional `V⁰` vs. `VTC⁰` vs.
`VNC¹` bounded-arithmetic witnessing/unprovability (`PichVTC0AndVNC1Unprovability`). -/
theorem gkpv12_peano_free_barrier_landscape :
    -- (1) GKPV unconditional depth-2 arbitrary-gate wire LB (`Thm 8`) & depth-3 XOR UB (`Thm 28`).
    ((∃ (c : ℝ) (N₀ : Nat), 0 < c ∧ ∀ {m n N : Nat} (G : ArbitraryGateCircuit m n N),
        N₀ ≤ n → G.HasDepth 2 → IsGoodCode G.eval (1 / 32) (1 / 8) →
        c * (n : ℝ) * (Real.logb 2 (n : ℝ) / Real.logb 2 (Real.logb 2 (n : ℝ))) ^ 2 ≤
          (G.wireCount : ℝ)) ∧
     (∃ c₃ : ℝ, 0 < c₃ ∧ ∀ m : Nat, 1 ≤ m →
        ∃ (N : Nat) (C : XORCircuit m (32 * m) N),
          C.HasDepth 3 ∧ (C.wireCount : ℝ) ≤ c₃ * (m : ℝ) * ((ceilLog2 (ceilLog2 m) : ℝ) + 1) ∧
          IsGoodCode C.toArbitraryGateCircuit.eval (1 / 32) (1 / 8))) ∧
    -- (2) GKPV linear-wire slow-depth tradeoff (`Thm 2`) & depth-6 pairwise-indep hashing (`Thm 5`).
    ((∀ d : Nat, 1 ≤ d → ∃ c : ℝ, 0 < c ∧ ∀ m : Nat, 1 ≤ m →
        ∃ (N : Nat) (C : XORCircuit m (32 * m) N),
          C.HasDepth (max 1 (gkpvLambda d m)) ∧ (C.wireCount : ℝ) ≤ c * (m : ℝ) ∧
          IsGoodCode C.toArbitraryGateCircuit.eval (1 / 32) (1 / 8)) ∧
     (∃ (c₆ : Nat) (C₆ : ℝ), 1 ≤ c₆ ∧ 0 < C₆ ∧ ∀ m : Nat, 1 ≤ m →
        ∃ (r N_H : Nat) (H : ArbitraryGateCircuit (m + r) m N_H),
          r ≤ c₆ * m ∧ H.HasDepth 6 ∧
          (H.wireCount : ℝ) ≤ C₆ * (m : ℝ) * ((ceilLog2 (ceilLog2 (c₆ * m)) : ℝ) + 1) ∧
          IsPairwiseIndepHash (fun x R => H.eval (Fin.append x R)))) ∧
    -- (3) Razborov–Rudich Natural Proofs & Aaronson–Wigderson bi-directional Algebrization.
    ((∀ {S invDenom : Nat → Nat} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
        PNP.NaturalProofsBarrier.PRFSecure F invDenom →
        ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
          ¬ (PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
             PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
             PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S)) ∧
     (PNP.OracleComplexityClasses.InNPA PNP.AlgebrizationBarrier.sepOracle
        (PNP.CircuitClosureOracle.satBool PNP.AlgebrizationBarrier.sepOracle) ∧
      ¬ PNP.OracleComplexityClasses.InPA
          (PNP.AlgebrizationBarrier.algExtOracle PNP.AlgebrizationBarrier.sepOracle)
          (PNP.CircuitClosureOracle.satBool PNP.AlgebrizationBarrier.sepOracle))) ∧
    -- (4) Unconditional `V⁰ ⊊ VTC⁰` parity separation & `V⁰` witnessed-lower-bound impossibility.
    ((Nonempty (PNP.SecondOrderBoundedArith.VTC0Proof [] []
        [.bExStr 1 (.len 0) PNP.ParisWilkieAC0FregeIndependence.isParityPrefixForm]) ∧
      IsEmpty (PNP.SecondOrderBoundedArith.V0CalcProof [] []
        [.bExStr 1 (.len 0) PNP.ParisWilkieAC0FregeIndependence.isParityPrefixForm])) ∧
     (∀ (lenTerm : PNP.ParisWilkieAC0FregeIndependence.NumTerm)
        (fBit : PNP.ParisWilkieAC0FregeIndependence.SigmaB0Form),
        (∀ n : Nat,
          let N := n + (5 * n + 1) + 2 +
            PNP.SecondOrderBoundedArith.circuitEncLen n (5 * n + 1)
          n + (5 * n + 1) ≤
            lenTerm.evalLen (fun _ => 0) (PNP.ParisWilkieAC0FregeIndependence.singleLen N)) →
        IsEmpty (PNP.SecondOrderBoundedArith.V0CalcProof [] []
          [.bExStr 1 lenTerm (PNP.PichVTC0AndVNC1Unprovability.witnessedCircuitLBMatrix fBit)]))) :=
  ⟨⟨theorem8_depth2_code_wire_lb (by norm_num) (by norm_num),
    let ⟨c₃, hc₃, h28⟩ := theorem28_depth3_loglog
    ⟨c₃, hc₃, fun m hm =>
      let ⟨N, C, hd, hw, _, hg⟩ := h28 m hm
      ⟨N, C, hd, hw, hg⟩⟩⟩,
   ⟨fun d hd =>
      let ⟨c, hc, h2⟩ := theorem2_linear_wire_slow_depth hd le_rfl le_rfl
      ⟨c, hc, fun m hm =>
        let ⟨N, C, hdep, hw, _, hg⟩ := h2 m hm
        ⟨N, C, hdep, hw, hg⟩⟩,
    theorem5_gkpv_depth_instantiations.2.1⟩,
   ⟨PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier,
    PNP.AlgebrizationBarrier.algebrizing_separation_np_not_in_p_tilde.1⟩,
   ⟨⟨PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast.1.2.2.2.1,
     PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast.1.2.2.2.2.2⟩,
    PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast.2.1⟩⟩

/-! ## Section 4: Isolated Peano-Consistent Grand Barrier Capstone -/

/-- **GKPV12 & Grand Complexity-Barrier Capstone (Sole Peano-Consistent Theorem in the GKPV12 Suite):**
Combines the full GKPV tight arbitrary-gate wire hierarchy (`Theorem 1` under `DenselyRegularWireLB`
and `Theorem 5` IKOS '08 pairwise-independent hash circuits) with the Peano-consistent non-extensional
oracle separation, `switchedHardTable` circuit hardness, and Williams `CAPP`/Circuit-SAT frontier
(`AlgebrizationBarrier.three_barriers_with_nonextensional_counterexample` and
`GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`). -/
theorem gkpv12_grand_barrier_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    -- (1) Higher-depth arbitrary-gate code wire lower bounds (`Thm 16` under `DenselyRegularWireLB`).
    (DenselyRegularWireLB →
      (∃ (c₃ : ℝ) (N₃ : Nat), 0 < c₃ ∧ ∀ {m n N : Nat} (G : ArbitraryGateCircuit m n N),
        m ≤ n → max 1 N₃ ≤ n → G.HasDepth 3 → IsGoodCode G.eval (1 / 32) (1 / 8) →
        c₃ * (n : ℝ) * Real.logb 2 (Real.logb 2 (n : ℝ)) ≤ (G.wireCount : ℝ)) ∧
      (∀ k : Nat, 2 ≤ k → ∃ (c_k : ℝ) (N_k : Nat), 0 < c_k ∧
        ∀ {m n N : Nat} (G : ArbitraryGateCircuit m n N),
          m ≤ n → max 1 N_k ≤ n → (G.HasDepth (2 * k) ∨ G.HasDepth (2 * k + 1)) →
          IsGoodCode G.eval (1 / 32) (1 / 8) →
          c_k * (n : ℝ) * (gkpvLambda k n : ℝ) ≤ (G.wireCount : ℝ))) ∧
    -- (2) Explicit depth-4, depth-6, and depth-`4k` pairwise-independent hash circuits (`Thm 5`).
    ((∃ (c₄ M₄ : Nat) (C₄ : ℝ), 1 ≤ c₄ ∧ 0 < C₄ ∧ ∀ m : Nat, M₄ ≤ m →
        ∃ (r N_H : Nat) (H : ArbitraryGateCircuit (m + r) m N_H),
          r ≤ c₄ * m ∧ H.HasDepth 4 ∧
          (H.wireCount : ℝ) ≤
            C₄ * (m : ℝ) * (Real.logb 2 (m : ℝ) / Real.logb 2 (Real.logb 2 (m : ℝ))) ^ 2 ∧
          IsPairwiseIndepHash (fun x R => H.eval (Fin.append x R))) ∧
     (∀ k : Nat, 2 ≤ k → ∃ (c_k : Nat) (C_k : ℝ), 1 ≤ c_k ∧ 0 < C_k ∧ ∀ m : Nat, 1 ≤ m →
        ∃ (r N_H : Nat) (H : ArbitraryGateCircuit (m + r) m N_H),
          r ≤ c_k * m ∧ H.HasDepth (4 * k) ∧
          (H.wireCount : ℝ) ≤ C_k * (m : ℝ) * ((gkpvLambda k (c_k * m) : ℝ) + 1) ∧
          IsPairwiseIndepHash (fun x R => H.eval (Fin.append x R)))) ∧
    -- (3) Peano-consistent non-extensional oracle separation, `switchedHardTable`, & Williams frontier.
    ((FFL.FirstOrder.Arithmetic.Peano ⊬
        PNP.OracleCounterexample.counterexampleWordwiseEqBstar) ∧
     (∀ n S : Nat, S + 1 ≤ 2 ^ n →
        ¬ PNP.ConstructiveKarpLipton.HasCircuitOfBitSize
            (PNP.ConstructiveKarpLipton.evalTable n
              (PNP.NaturalProofsBarrier.switchedHardTable n S)) n S) ∧
     (∀ {B S D_bound T_fast : Nat → Nat},
        PNP.EasyWitnessWilliamsBridge.AlgorithmicLowerBoundHypothesis B S D_bound T_fast → False)) :=
  ⟨fun hPud => theorem16_higher_depth_code_wire_lb hPud (by norm_num) (by norm_num) (by norm_num),
   ⟨theorem5_gkpv_depth_instantiations.1, theorem5_gkpv_depth_instantiations.2.2⟩,
   ⟨PNP.AlgebrizationBarrier.three_barriers_with_nonextensional_counterexample.2.2.2.1,
    PNP.AlgebrizationBarrier.three_barriers_with_nonextensional_counterexample.2.2.2.2,
    PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis.2.2.2.1⟩⟩

end PNP.GKPV12DenselyRegularAndHash
