/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.AlonBoppanaSunflowerApproxCore
import PNP.TardosLovaszThetaMonotoneFunction
import PNP.TardosNonMonotonePolyCircuitAndGap
import PNP.LovaszThetaSDPInterpolation
import PNP.MonotoneKWAndRazborovBarrier
import PNP.MonotoneTFNPDualityAtlas
import PNP.CuttingPlanesRealInterpolationAtlas

/-!
# Monotone vs. Non-Monotone Circuit Complexity Exponential Gap Atlas

This capstone atlas unites the three core modules establishing the exponential gap between monotone
and non-monotone Boolean circuit complexity (Alon & Boppana 1987; Tardos 1988; Göös–Kamath–Robere–
Sokolov 2019) with the surrounding published monotone-complexity, Lovász-theta SDP, `TFNP` duality,
and real-interpolation atlases:

1. **Pillar 1 (`AlonBoppanaSunflowerPackage`, `PNP.AlonBoppanaSunflowerApproxCore`):**
   - Choice-free Erdős–Rado sunflower lemma (`ab_erdos_rado_sunflower`, `ab_erdos_rado_sunflower_pow`)
     and Alon–Boppana approximator algebra (`ABApproximator`, exact join/meet witnesses);
   - Sharp exponential monotone circuit lower bound `2 ^ t ≤ C.size` for `Clique–Coloring(n, t² + 1, s)`
     (`s ≥ t²`) at vertex threshold `abVertexThreshold t = 512 * t ^ 6 * (Nat.log 2 t + 2) ^ 2`
     (i.e. `2 ^ Ω((n / log² n) ^ (1 / 6))`), together with `CLIQUE`, arbitrary monotone-separator,
     and superpolynomial corollaries.

2. **Pillar 2 (`TardosLovaszThetaPackage`, `PNP.TardosLovaszThetaMonotoneFunction`):**
   - General rational-threshold Lovász-theta monotone SDP circuit `lovaszThetaMSDPQ n τ` of size
     `≤ 3 n² + 4 n + 4`, bridged to `PNP.LovaszThetaSDPInterpolation.lovaszThetaMSDP`;
   - Real-valued Lovász sandwich theorem `ω(G) ≤ ϑ(Ḡ) ≤ χ(G)` (`lovasz_theta_sandwich`);
   - Exact monotone threshold functions `tardosFn` / `tardosRealFn` and Tardos's perturbed
     rational-grid rounding `tardosApproxFn` (`1 / (8 (n² + 1))`-accurate approximations, strictly
     monotone even for non-monotone approximations), each separating `k`-cliques from
     `(k - 1)`-colorable graphs and requiring `≥ 2 ^ t` monotone circuit size at
     `n ≥ abVertexThreshold t`.

3. **Pillar 3 (`MonotoneVsNonMonotoneGapPackage`, `PNP.TardosNonMonotonePolyCircuitAndGap`):**
   - `InMonotoneP ⊆ InGeneralPPoly` (`monotoneP_subset_generalPPoly`);
   - Constructive `𝔽₂` incremental row-echelon Gaussian elimination compiler `mspToGeneralCircuit`
     (`mSP_{𝔽₂} ⊆ P/poly` with explicit `≤ (r + 1) (9 c² + 6 c) + c + 1` gate bound);
   - **Unconditional self-contained exponential `mP ⊊ P/poly` separation** via `tardosLinearFn`
     (`≤ 2 ^ 21 * (n + 2) ^ 27` general circuits vs. `2 ^ (d * Nat.log 2 M)` monotone circuits,
     `tardos_unconditional_mP_vs_PPoly_exp_gap` and `mP_strict_subset_generalPPoly`);
   - **Unconditional `O(n²)` `MonotoneSDPCircuit` vs. `2 ^ Ω((n / log² n) ^ (1 / 6))`
     `MonotoneCircuit` gap** on `tardosFn` (`tardos_msdp_vs_monotoneCircuit_exp_gap`);
   - **Tardos's (1988) explicit ellipsoid-SDP interface bridge** (`PolyTimeLovaszThetaApprox` ⇒
     `tardosApproxFamily E ∈ P/poly \ mP` with explicit `2 ^ t` monotone lower bound,
     `tardos_theta_gap_of_sdp_poly`).

4. **Cross-Atlas Unification (`MonotoneVsNonMonotoneGapGrandAtlas`):**
   - Connects Pillars 1–3 with `PNP.LovaszThetaSDPInterpolation` (`MonotoneSDPCircuit` vs.
     `MonotoneRealCircuit`), `PNP.MonotoneKWAndRazborovBarrier` (Karchmer–Wigderson monotone depth,
     `DAGRes` feasible interpolation, `PARITY` barrier), `PNP.MonotoneTFNPDualityAtlas` (GKRS
     monotone–`TFNP`–proof-complexity grand atlas), and `PNP.CuttingPlanesRealInterpolationAtlas`
     (Pudlák / Hrubeš–Pudlák real interpolation and random `k`-CNF lower bounds).

## Literature References

- **Éva Tardos (1988):** *The Gap Between Monotone and Non-Monotone Circuit Complexity Is
  Exponential*, *Combinatorica* 8(1):141–142, 1988, `doi:10.1007/BF02122563`.
- **Noga Alon & Ravi B. Boppana (1987):** *The Monotone Circuit Complexity of Boolean Functions*,
  *Combinatorica* 7(1):1–22, 1987, `doi:10.1007/BF02579196`.
- **Martin Grötschel, László Lovász, & Alexander Schrijver (1981):** *The Ellipsoid Method and Its
  Consequences in Combinatorial Optimization*, *Combinatorica* 1(2):169–197, 1981.
- **Mika Göös, Pritish Kamath, Robert Robere, & Dmitry Sokolov (2019):** *Adventures in Monotone
  Complexity and TFNP*, *Proc. 10th ITCS*, LIPIcs vol. 124, Art. 38, pp. 38:1–38:19, 2019.
-/

namespace PNP.MonotoneVsNonMonotoneGapAtlas

open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution hiding Word
open PNP.DAGResolutionWidthSize
open PNP.BoundedDepthFregeAndInterpolation hiding Word
open PNP.MonotoneKWAndRazborovBarrier
open PNP.PudlakRealMonotoneCore
open PNP.PudlakCuttingPlanesLowerBound
open PNP.CuttingPlanesRealInterpolationCore
open PNP.LovaszThetaSDPInterpolation
open PNP.MonotoneNCHierarchyCore
open PNP.GKRSQueryTFNPDuality
open PNP.GKRSMonotoneCircuitFromTFNP
open PNP.GKRSTFNPBlackBoxAndMonotoneSeps
open PNP.AlonBoppanaSunflowerApproxCore
open PNP.TardosLovaszThetaMonotoneFunction
open PNP.TardosNonMonotonePolyCircuitAndGap
open PNP.MonotoneTFNPDualityAtlas
open PNP.CuttingPlanesRealInterpolationAtlas

/-! ## Section 1: Pillar 1 — Alon–Boppana Sharp Sunflower & Exponential Monotone Lower Bounds -/

/-- **Pillar 1 (`AlonBoppanaSunflowerPackage`):**
Bundles the choice-free Erdős–Rado sunflower lemma, Alon–Boppana approximator join/meet witnesses,
the general `Clique–Coloring(n, k, s)` master dichotomy, and the sharp
`2 ^ Ω((n / log² n) ^ (1 / 6))` exponential monotone circuit lower bounds. -/
structure AlonBoppanaSunflowerPackage : Prop where
  -- Choice-free Erdős–Rado sunflower lemma (`ℓ! · (p - 1)^ℓ < |F|`).
  erdos_rado_sunflower :
    ∀ {α : Type} [DecidableEq α] (ℓ p : Nat), 1 ≤ p →
      ∀ F : Finset (Finset α), (∀ A ∈ F, A.card ≤ ℓ) →
        ℓ.factorial * (p - 1) ^ ℓ < F.card →
        ∃ S ⊆ F, ∃ core : Finset α, S.card = p ∧ IsSunflower S core
  -- Coarse power bound `p! · ℓ^p` variant for uniform sunflower extraction.
  erdos_rado_sunflower_pow :
    ∀ {α : Type} [DecidableEq α] (ℓ p : Nat), 1 ≤ p →
      ∀ F : Finset (Finset α), (∀ A ∈ F, A.card ≤ ℓ) →
        ℓ.factorial * p ^ ℓ < F.card →
        ∃ S ⊆ F, ∃ core : Finset α, S.card = p ∧ IsSunflower S core
  -- Constructive Alon–Boppana join approximator witness (`⊔_approx`).
  exists_joinApprox :
    ∀ {n k c ℓ p : Nat} (A B : ABApproximator n ℓ p),
      2 ≤ p → 2 ≤ ℓ → ℓ + 1 ≤ k → k ≤ n → 2 * ℓ.choose 2 ≤ c →
      Nonempty (ABJoinWitness (k := k) (c := c) A B)
  -- Constructive Alon–Boppana meet approximator witness (`⊓_approx`).
  exists_meetApprox :
    ∀ {n k c ℓ p : Nat} (A B : ABApproximator n ℓ p),
      2 ≤ p → 2 ≤ ℓ → ℓ + 1 ≤ k → k ≤ n → 2 * ℓ.choose 2 ≤ c →
      Nonempty (ABMeetWitness (k := k) (c := c) A B)
  -- General exact `Nat` master dichotomy for `Clique–Coloring(n, k, s)`.
  general_master_bound :
    ∀ {n k s ℓ p : Nat}, 2 ≤ p → 2 ≤ ℓ → ℓ + 1 ≤ k → k ≤ n →
      2 * ℓ.choose 2 ≤ s →
      ∀ {C : MonotoneCircuit (n * n)}, SeparatesCliqueSColoring n k s C →
        let m := sunflowerThreshold ℓ p
        n ^ (ℓ + 1) ≤ C.size * m ^ 2 * k ^ (ℓ + 1) ∨
        2 ^ (p - 1) ≤ C.size * m ^ 2
  -- Sharp `2 ^ Ω((n / log² n) ^ (1 / 6))` lower bound at `abVertexThreshold t`.
  sharp_clique_coloring_lb :
    ∀ {t n s : Nat}, 2 ≤ t → abVertexThreshold t ≤ n → t ^ 2 ≤ s →
      ∀ {C : MonotoneCircuit (n * n)}, SeparatesCliqueSColoring n (t ^ 2 + 1) s C →
        2 ^ t ≤ C.size
  -- Direct corollary for `hasClique n (t² + 1)`.
  sharp_clique_lb :
    ∀ {t n : Nat}, 2 ≤ t → abVertexThreshold t ≤ n →
      ∀ {C : MonotoneCircuit (n * n)}, ComputesClique n (t ^ 2 + 1) C →
        2 ^ t ≤ C.size
  -- Direct corollary for any Boolean separator `f` computed by a monotone circuit.
  any_monotone_separator_lb :
    ∀ {t n s : Nat}, 2 ≤ t → abVertexThreshold t ≤ n → t ^ 2 ≤ s →
      ∀ {f : Assignment (n * n) → Bool}, SeparatesCliqueSColoringFn n (t ^ 2 + 1) s f →
      ∀ {C : MonotoneCircuit (n * n)}, (∀ z, C.eval z = f z) →
        2 ^ t ≤ C.size
  -- Superpolynomial monotone circuit lower bound for `Clique–Coloring`.
  superpoly_clique_coloring_lb :
    ∀ A d : Nat, ∃ t : Nat, 2 ≤ t ∧
      ∀ C : MonotoneCircuit (abVertexThreshold t * abVertexThreshold t),
        SeparatesCliqueSColoring (abVertexThreshold t) (t ^ 2 + 1) (t ^ 2) C →
          A * (abVertexThreshold t * abVertexThreshold t + 2) ^ d < C.size

/-- Pillar 1 holds unconditionally. -/
theorem alon_boppana_sunflower_package : AlonBoppanaSunflowerPackage where
  erdos_rado_sunflower := fun {_ _} ℓ p hp F hcard hbig =>
    ab_erdos_rado_sunflower ℓ p hp F hcard hbig
  erdos_rado_sunflower_pow := fun {_ _} ℓ p hp F hcard hbig =>
    ab_erdos_rado_sunflower_pow ℓ p hp F hcard hbig
  exists_joinApprox := fun {_ _ _ _ _} A B hp _ _ _ h2l =>
    ABApproximator.exists_joinApprox hp h2l A B
  exists_meetApprox := fun {_ _ _ _ _} A B hp _ hℓk hkn h2l =>
    ABApproximator.exists_meetApprox hp hℓk hkn h2l A B
  general_master_bound := fun {_ _ _ _ _} hp hℓ hℓk hkn h2l {_} hsep =>
    alon_boppana_general_master_bound hp hℓ hℓk hkn h2l hsep
  sharp_clique_coloring_lb := fun {_ _ _} ht hn hs {_} hsep =>
    alon_boppana_clique_coloring_monotone_lb ht hn hs hsep
  sharp_clique_lb := fun {_ _} ht hn {_} hC =>
    alon_boppana_clique_monotone_lb ht hn hC
  any_monotone_separator_lb := fun {_ _ _} ht hn hs {_} hf {_} hC =>
    alon_boppana_any_monotone_separator_lb ht hn hs hf hC
  superpoly_clique_coloring_lb := alon_boppana_superpoly_clique_coloring_lb

/-! ## Section 2: Pillar 2 — Tardos's Monotone Lovász-Theta Function & Sandwich Theorem -/

/-- **Pillar 2 (`TardosLovaszThetaPackage`):**
Bundles the rational-threshold Lovász-theta SDP circuit `lovaszThetaMSDPQ`, the real-valued
sandwich theorem `ω(G) ≤ ϑ(Ḡ) ≤ χ(G)`, the exact and perturbed Tardos monotone threshold functions
(`tardosFn`, `tardosRealFn`, `tardosApproxFn`), and their sharp `2 ^ t` monotone circuit lower
bounds. -/
structure TardosLovaszThetaPackage : Prop where
  -- Quadratic-size rational-threshold Lovász-theta monotone SDP circuit (`≤ 3 n² + 4 n + 4`).
  msdpQ_size_and_iff :
    ∀ (n : Nat) (τ : ℚ),
      (lovaszThetaMSDPQ n τ).size ≤ 3 * n * n + 4 * n + 4 ∧
      ∀ z : Assignment (n * n),
        (lovaszThetaMSDPQ n τ).Accepts z ↔ lovaszThetaFeasible n z τ
  -- Exact bridge to published `PNP.LovaszThetaSDPInterpolation.lovaszThetaMSDP`.
  msdp_bridge :
    ∀ (n k : Nat) (z : Assignment (n * n)),
      (lovaszThetaMSDP n k).Accepts z ↔ lovaszThetaFeasible n z (k : ℚ)
  -- Real-valued Lovász sandwich theorem `ω(G) ≤ ϑ(Ḡ) ≤ χ(G)` + edge monotonicity.
  lovasz_sandwich_and_mono :
    (∀ (n : Nat) (z : Assignment (n * n)),
      (∀ k : Nat, hasClique n k z → (k : ℝ) ≤ lovaszThetaVal n z) ∧
      (∀ s : Nat, isColorable n s z → lovaszThetaVal n z ≤ (s : ℝ))) ∧
    (∀ {n : Nat} {z₁ z₂ : Assignment (n * n)},
      (∀ e, z₁ e = true → z₂ e = true) → lovaszThetaVal n z₁ ≤ lovaszThetaVal n z₂)
  -- Exact Tardos monotone threshold function `tardosFn`: monotonicity, separation, & `2 ^ t` LB.
  tardosFn_properties :
    (∀ (n k : Nat) {z₁ z₂ : Assignment (n * n)},
      (∀ e, z₁ e = true → z₂ e = true) → tardosFn n k z₁ = true → tardosFn n k z₂ = true) ∧
    (∀ {n k : Nat}, 1 ≤ k →
      SeparatesCliqueSColoringFn n k (k - 1) (tardosFn n k)) ∧
    (∀ {t n : Nat}, 2 ≤ t → abVertexThreshold t ≤ n →
      ∀ {C : MonotoneCircuit (n * n)},
        (∀ z, C.eval z = tardosFn n (t ^ 2 + 1) z) → 2 ^ t ≤ C.size)
  -- Real-supremum threshold function `tardosRealFn`: monotonicity, separation, & `2 ^ t` LB.
  tardosRealFn_properties :
    (∀ (n k : Nat) {z₁ z₂ : Assignment (n * n)},
      (∀ e, z₁ e = true → z₂ e = true) → tardosRealFn n k z₁ = true → tardosRealFn n k z₂ = true) ∧
    (∀ {n k : Nat}, 1 ≤ k →
      SeparatesCliqueSColoringFn n k (k - 1) (tardosRealFn n k)) ∧
    (∀ {t n : Nat}, 2 ≤ t → abVertexThreshold t ≤ n →
      ∀ {C : MonotoneCircuit (n * n)},
        (∀ z, C.eval z = tardosRealFn n (t ^ 2 + 1) z) → 2 ^ t ≤ C.size)
  -- Perturbed rational-grid rounding `tardosApproxFn`: strict monotonicity even for non-monotone
  -- `1 / (8 (n² + 1))`-approximations, exact separation, and `2 ^ t` monotone circuit LB.
  tardosApproxFn_properties :
    (∀ {n k : Nat} {θApprox : Assignment (n * n) → ℚ},
      IsLovaszThetaApprox n θApprox →
      ∀ {z₁ z₂ : Assignment (n * n)}, (∀ e, z₁ e = true → z₂ e = true) →
        tardosApproxFn n k θApprox z₁ = true → tardosApproxFn n k θApprox z₂ = true) ∧
    (∀ {n k : Nat} {θApprox : Assignment (n * n) → ℚ},
      1 ≤ k → IsLovaszThetaApprox n θApprox →
      SeparatesCliqueSColoringFn n k (k - 1) (tardosApproxFn n k θApprox)) ∧
    (∀ {t n : Nat} {θApprox : Assignment (n * n) → ℚ},
      2 ≤ t → abVertexThreshold t ≤ n → IsLovaszThetaApprox n θApprox →
      ∀ {C : MonotoneCircuit (n * n)},
        (∀ z, C.eval z = tardosApproxFn n (t ^ 2 + 1) θApprox z) → 2 ^ t ≤ C.size)
  -- Superpolynomial monotone circuit lower bound directly for `tardosFn`.
  tardosFn_not_monotone_poly :
    ∀ A d : Nat, ∃ t : Nat, 2 ≤ t ∧
      ∀ C : MonotoneCircuit (abVertexThreshold t * abVertexThreshold t),
        (∀ z, C.eval z = tardosFn (abVertexThreshold t) (t ^ 2 + 1) z) →
          A * (abVertexThreshold t * abVertexThreshold t + 2) ^ d < C.size

/-- Pillar 2 holds unconditionally. -/
theorem tardos_lovasz_theta_package : TardosLovaszThetaPackage where
  msdpQ_size_and_iff := fun n τ =>
    ⟨lovaszThetaMSDPQ_size_le n τ, lovaszThetaMSDPQ_accepts_iff n τ⟩
  msdp_bridge := lovaszThetaMSDP_accepts_iff
  lovasz_sandwich_and_mono :=
    ⟨fun _ z => lovasz_theta_sandwich z, fun {_ _ _} hle => lovaszThetaVal_mono hle⟩
  tardosFn_properties :=
    ⟨fun n k {_ _} hle h => tardosFn_monotone n k hle h,
     fun {_ _} hk => tardosFn_separates_clique_coloring hk,
     fun {_ _} ht hn {_} hC => tardosFn_monotone_circuit_exp_lb ht hn hC⟩
  tardosRealFn_properties :=
    ⟨fun n k {_ _} hle h => tardosRealFn_monotone n k hle h,
     fun {_ _} hk => tardosRealFn_separates_clique_coloring hk,
     fun {_ _} ht hn {_} hC => tardosRealFn_monotone_circuit_exp_lb ht hn hC⟩
  tardosApproxFn_properties :=
    ⟨fun {_ _ _} hA {_ _} hle h => tardosApproxFn_monotone hA hle h,
     fun {_ _ _} hk hA => tardosApproxFn_separates_clique_coloring hk hA,
     fun {_ _ _} ht hn hA {_} hC => tardosApproxFn_monotone_circuit_exp_lb ht hn hA hC⟩
  tardosFn_not_monotone_poly := tardosFn_not_in_monotone_poly

/-! ## Section 3: Pillar 3 — Polynomial Non-Monotone Circuits & Exponential `mP ⊊ P/poly` Gap -/

/-- **Pillar 3 (`MonotoneVsNonMonotoneGapPackage`):**
Bundles:
1. `InMonotoneP ⊆ InGeneralPPoly` and the constructive `mSP_{𝔽₂} → InterpCircuit` compiler
   (`mspToGeneralCircuit_spec`);
2. The 100% unconditional exponential `mP ⊊ P/poly` separation (`tardosLinearFn`,
   `tardos_unconditional_mP_vs_PPoly_exp_gap`, `mP_strict_subset_generalPPoly`);
3. The unconditional `O(n²)` `MonotoneSDPCircuit` vs. `2 ^ Ω((n / log² n) ^ (1 / 6))`
   `MonotoneCircuit` gap on `tardosFn` (`tardos_msdp_vs_monotoneCircuit_exp_gap`);
4. Tardos's (1988) explicit ellipsoid-SDP interface bridge (`PolyTimeLovaszThetaApprox` ⇒
   `tardosApproxFamily E ∈ P/poly \ mP`, `tardos_theta_gap_of_sdp_poly`). -/
structure MonotoneVsNonMonotoneGapPackage : Prop where
  -- Inclusion `mP ⊆ P/poly`.
  mP_subset_PPoly : ∀ F : BoolFamily, InMonotoneP F → InGeneralPPoly F
  -- Constructive `𝔽₂` Gaussian elimination compiler `mSP_{𝔽₂} → InterpCircuit`.
  msp_to_general_circuit :
    ∀ {n : Nat} (P : MonotoneSpanProgram (ZMod 2) n),
      (mspToGeneralCircuit P).WellFormed ∧
      (mspToGeneralCircuit P).size ≤ (P.rows + 1) * (9 * P.cols ^ 2 + 6 * P.cols) + P.cols + 1 ∧
      ∀ u : Assignment n, (mspToGeneralCircuit P).eval u = mspEvalBool P u
  -- Unconditional self-contained exponential `mP` vs. `P/poly` gap on `tardosLinearFn`.
  unconditional_mP_vs_PPoly_exp_gap :
    ∀ (g : Nat) (hg : 4 ≤ g),
      let hg2 : 2 ≤ g := by omega
      let N := (grid4Graph g hg2).numE
      let M := 512 * N
      let m := M ^ 5
      let d := (g ^ 3 / 9 - 1) / 3
      let n := tardosLinearLen g hg
      n ≤ (gridTseitinCNF g hg2).length * m ^ 8 ∧
      (∀ u v : Assignment n, (∀ q, u q = true → v q = true) →
        tardosLinearFn g hg u = true → tardosLinearFn g hg v = true) ∧
      (ComputesGeneralFn (tardosLinearCircuit g hg) (tardosLinearFn g hg) ∧
       (tardosLinearCircuit g hg).size ≤ 2 ^ 21 * (n + 2) ^ 27) ∧
      (∀ C : MonotoneCircuit n, C.WellFormed → (∀ u, C.eval u = tardosLinearFn g hg u) →
        M ^ d < 4 * (3 * C.size + 1) ∧ 2 ^ (d * Nat.log 2 M) < 4 * (3 * C.size + 1))
  -- Unconditional strict inclusion `mP ⊊ P/poly` witnessed by `tardosLinearFamily`.
  mP_strict_subset_PPoly :
    IsMonotoneFamily tardosLinearFamily ∧
    InGeneralPPoly tardosLinearFamily ∧
    ¬ InMonotoneP tardosLinearFamily
  -- Unconditional `O(n²)` `MonotoneSDPCircuit` vs. `2 ^ t` `MonotoneCircuit` gap on `tardosFn`.
  tardos_msdp_vs_monotone_gap :
    ∀ {t n : Nat}, 2 ≤ t → abVertexThreshold t ≤ n →
      (lovaszThetaMSDPQ n (((t ^ 2 + 1 : Nat) : ℚ) - 1 / 2)).size ≤ 3 * n * n + 4 * n + 4 ∧
      (∀ z : Assignment (n * n),
        tardosFn n (t ^ 2 + 1) z = true ↔
          (lovaszThetaMSDPQ n (((t ^ 2 + 1 : Nat) : ℚ) - 1 / 2)).Accepts z) ∧
      (∀ C : MonotoneCircuit (n * n),
        (∀ z, C.eval z = tardosFn n (t ^ 2 + 1) z) → 2 ^ t ≤ C.size)
  -- Explicit ellipsoid-SDP interface bridge (`PolyTimeLovaszThetaApprox` ⇒ `tardosApproxFamily`).
  tardos_theta_of_sdp_poly :
    ∀ E : PolyTimeLovaszThetaApprox,
      (∀ {t n : Nat}, 2 ≤ t → abVertexThreshold t ≤ n →
        let f := tardosApproxFn n (t ^ 2 + 1) (E.approx n)
        (∀ z₁ z₂, (∀ e, z₁ e = true → z₂ e = true) → f z₁ = true → f z₂ = true) ∧
        SeparatesCliqueSColoringFn n (t ^ 2 + 1) (t ^ 2) f ∧
        (ComputesGeneralFn (E.thresholdCircuit n (t ^ 2 + 1)) f ∧
          (E.thresholdCircuit n (t ^ 2 + 1)).size ≤ E.cPoly * (n * n + 2) ^ E.degPoly + E.cPoly) ∧
        (∀ C : MonotoneCircuit (n * n), (∀ z, C.eval z = f z) → 2 ^ t ≤ C.size)) ∧
      (IsMonotoneFamily (tardosApproxFamily E) ∧
       InGeneralPPoly (tardosApproxFamily E) ∧
       ¬ InMonotoneP (tardosApproxFamily E))

/-- Pillar 3 holds unconditionally. -/
theorem monotone_vs_nonmonotone_gap_package : MonotoneVsNonMonotoneGapPackage where
  mP_subset_PPoly := fun _ h => monotoneP_subset_generalPPoly h
  msp_to_general_circuit := fun P => mspToGeneralCircuit_spec P
  unconditional_mP_vs_PPoly_exp_gap := tardos_unconditional_mP_vs_PPoly_exp_gap
  mP_strict_subset_PPoly :=
    ⟨isMonotone_tardosLinearFamily, tardosLinearFamily_in_generalPPoly,
     tardosLinearFamily_not_in_monotoneP⟩
  tardos_msdp_vs_monotone_gap := fun ht hn =>
    let h := tardos_msdp_vs_monotoneCircuit_exp_gap ht hn
    ⟨h.2.1, h.2.2.1, h.2.2.2⟩
  tardos_theta_of_sdp_poly := tardos_theta_gap_of_sdp_poly

/-! ## Section 4: Cross-Atlas Unification & Grand Capstone Theorem -/

/-- **Cross-Atlas Monotone Complexity Context (`CrossAtlasMonotoneContextPackage`):**
Links the Tardos / Alon–Boppana exponential gap stack directly with four published atlases:
1. `LovaszThetaSDPInterpolation` (`O(n²)` `MonotoneSDPCircuit` vs. `2 ^ t` `MonotoneRealCircuit`);
2. `MonotoneKWAndRazborovBarrier` (`CLIQUE`, Karchmer–Wigderson depth, `DAGRes`, `PARITY` barrier);
3. `MonotoneTFNPDualityAtlas` (GKRS `TFNP^{dt}` ↔ proof systems ↔ monotone models);
4. `CuttingPlanesRealInterpolationAtlas` (Pudlák / Hrubeš–Pudlák `CP` real interpolation). -/
structure CrossAtlasMonotoneContextPackage : Prop where
  -- Semidefinite interpolation horizon separation (`MonotoneSDPCircuit` vs. `MonotoneRealCircuit`).
  lsPlus_msdp_vs_monotone_real :
    ∀ {t n : Nat}, 2 ≤ t → 2048 * t ^ 8 ≤ n →
      (lovaszThetaMSDP n (t ^ 2 + 1)).size ≤ 3 * n * n + 4 * n + 4 ∧
      SeparatesMSDP (lovaszThetaMSDP n (t ^ 2 + 1))
        (fun z => ∃ S : Finset (Fin n), S.card = t ^ 2 + 1 ∧ z = cliqueAssign S)
        (fun z => ∃ col : Fin n → Fin (t ^ 2), z = coloringAssign col) ∧
      ∀ C : MonotoneRealCircuit (n * n),
        SeparatesMRCCliqueColoring n (t ^ 2 + 1) C → 2 ^ t ≤ C.size
  -- Monotone `KW`, Razborov `CLIQUE`, `DAGRes` interpolation, & `PARITY` barrier synthesis.
  monotone_kw_razborov_barrier :
    (∀ (α : Type) [DecidableEq α] (ℓ p : Nat), 1 ≤ p →
      ∀ F : Finset (Finset α), (∀ A ∈ F, A.card ≤ ℓ) →
        ℓ.factorial * (p - 1) ^ ℓ < F.card →
        ∃ S ⊆ F, ∃ core : Finset α, S.card = p ∧ IsSunflower S core) ∧
    (∀ t n : Nat, 2 ≤ t → 256 * t ^ 8 ≤ n →
      ∀ C : MonotoneCircuit (n * n), ComputesClique n (t ^ 2 + 1) C → 2 ^ t ≤ C.size) ∧
    (∀ (n : Nat) (_ : 0 < n) (f : Assignment n → Bool) (d : Nat),
      (∃ π : KWProtocol n, π.depth ≤ d ∧ π.SolvesMonoKW f) ↔
      (∃ φ : MonoFormula n, φ.depth ≤ d ∧ ∀ x, φ.eval x = f x)) ∧
    (∀ t n : Nat, 2 ≤ t → 256 * t ^ 8 ≤ n →
      ∀ π : DAGResProof (cliqueColoringSplitCNF n (t ^ 2 + 1)).toCNF,
        2 ^ (t - 1) ≤ π.size) ∧
    (∀ m : Nat, 2 ≤ m →
      (parityInterpCircuit m).size = 4 * m ∧
      (∀ x, (parityInterpCircuit m).eval x = parityFn m x) ∧
      ∀ C : MonotoneCircuit m,
        2 ^ (m - 2) ≤ (Finset.univ.filter (fun x => C.eval x ≠ parityFn m x)).card)
  -- GKRS Monotone–`TFNP`–Proof-Complexity Grand Atlas.
  gkrs_tfnp_duality : MonotoneTFNPDualityGrandAtlas
  -- Cutting Planes Real-Interpolation & Random-SAT Grand Atlas.
  cp_real_interpolation : CuttingPlanesRealInterpolationAtlasPackage

/-- Cross-atlas context package holds unconditionally. -/
theorem cross_atlas_monotone_context_package : CrossAtlasMonotoneContextPackage where
  lsPlus_msdp_vs_monotone_real := fun ht hn => lsPlus_msdp_vs_monotone_real_separation ht hn
  monotone_kw_razborov_barrier := monotone_kw_razborov_barrier_synthesis
  gkrs_tfnp_duality := gkrs_monotone_tfnp_duality_grand_atlas
  cp_real_interpolation := cutting_planes_real_interpolation_and_random_sat_atlas

/-- **Grand Monotone-vs.-Non-Monotone Exponential Gap Atlas
(`MonotoneVsNonMonotoneGapGrandAtlas`):**
Unifies all four packages:
1. `alonBoppana` (`AlonBoppanaSunflowerPackage`),
2. `tardosTheta` (`TardosLovaszThetaPackage`),
3. `exponentialGap` (`MonotoneVsNonMonotoneGapPackage`),
4. `crossAtlas` (`CrossAtlasMonotoneContextPackage`). -/
structure MonotoneVsNonMonotoneGapGrandAtlas : Prop where
  -- Pillar 1: Alon–Boppana sharp sunflower & `2 ^ Ω((n / log² n) ^ (1 / 6))` monotone LBs.
  alonBoppana : AlonBoppanaSunflowerPackage
  -- Pillar 2: Tardos Lovász-theta monotone function, sandwich theorem, & perturbed rounding.
  tardosTheta : TardosLovaszThetaPackage
  -- Pillar 3: `mSP_{𝔽₂} → P/poly` compiler, unconditional `mP ⊊ P/poly`, & Tardos SDP bridge.
  exponentialGap : MonotoneVsNonMonotoneGapPackage
  -- Cross-atlas unification with `LovaszThetaSDPInterpolation`, `KW`/Razborov, GKRS, and `CP`.
  crossAtlas : CrossAtlasMonotoneContextPackage

/-- **Grand Monotone-vs.-Non-Monotone Exponential Gap Atlas Theorem
(`monotone_vs_nonmonotone_gap_grand_atlas`):**
All four packages of `MonotoneVsNonMonotoneGapGrandAtlas` hold unconditionally. -/
theorem monotone_vs_nonmonotone_gap_grand_atlas : MonotoneVsNonMonotoneGapGrandAtlas where
  alonBoppana := alon_boppana_sunflower_package
  tardosTheta := tardos_lovasz_theta_package
  exponentialGap := monotone_vs_nonmonotone_gap_package
  crossAtlas := cross_atlas_monotone_context_package

/-- **Headline Monotone-vs.-Non-Monotone Exponential Gap Summary
(`monotone_vs_nonmonotone_exponential_gap_summary`):**
Self-contained one-theorem summary exposing:
1. Alon–Boppana's sharp `2 ^ Ω((n / log² n) ^ (1 / 6))` monotone circuit lower bound on
   `Clique–Coloring`;
2. The Lovász sandwich `ω(G) ≤ ϑ(Ḡ) ≤ χ(G)` and Tardos's monotone function `tardosFn` requiring
   `≥ 2 ^ t` monotone circuits while decided in `≤ 3 n² + 4 n + 4` `MonotoneSDPCircuit` size;
3. The 100% unconditional exponential `mP ⊊ P/poly` separation (`tardosLinearFn` /
   `tardosLinearFamily` via `𝔽₂` Gaussian elimination);
4. Tardos's (1988) explicit ellipsoid-SDP polynomial-circuit bridge (`PolyTimeLovaszThetaApprox`). -/
theorem monotone_vs_nonmonotone_exponential_gap_summary :
    -- (1) Sharp Alon–Boppana `2 ^ Ω((n / log² n) ^ (1 / 6))` monotone lower bound
    (∀ {t n s : Nat}, 2 ≤ t → abVertexThreshold t ≤ n → t ^ 2 ≤ s →
      ∀ {C : MonotoneCircuit (n * n)}, SeparatesCliqueSColoring n (t ^ 2 + 1) s C →
        2 ^ t ≤ C.size) ∧
    -- (2) Lovász sandwich `ω(G) ≤ ϑ(Ḡ) ≤ χ(G)` & `tardosFn` `O(n²)` MSDP vs. `2 ^ t` monotone LB
    ((∀ (n : Nat) (z : Assignment (n * n)),
      (∀ k : Nat, hasClique n k z → (k : ℝ) ≤ lovaszThetaVal n z) ∧
      (∀ s : Nat, isColorable n s z → lovaszThetaVal n z ≤ (s : ℝ))) ∧
     (∀ {t n : Nat}, 2 ≤ t → abVertexThreshold t ≤ n →
      (lovaszThetaMSDPQ n (((t ^ 2 + 1 : Nat) : ℚ) - 1 / 2)).size ≤ 3 * n * n + 4 * n + 4 ∧
      (∀ z, tardosFn n (t ^ 2 + 1) z = true ↔
        (lovaszThetaMSDPQ n (((t ^ 2 + 1 : Nat) : ℚ) - 1 / 2)).Accepts z) ∧
      (∀ C : MonotoneCircuit (n * n),
        (∀ z, C.eval z = tardosFn n (t ^ 2 + 1) z) → 2 ^ t ≤ C.size))) ∧
    -- (3) Unconditional exponential `mP ⊊ P/poly` separation (`tardosLinearFn` / `tardosLinearFamily`)
    ((∀ F : BoolFamily, InMonotoneP F → InGeneralPPoly F) ∧
     (IsMonotoneFamily tardosLinearFamily ∧
      InGeneralPPoly tardosLinearFamily ∧
      ¬ InMonotoneP tardosLinearFamily) ∧
     (∀ (g : Nat) (hg : 4 ≤ g),
        let hg2 : 2 ≤ g := by omega
        let M := 512 * (grid4Graph g hg2).numE
        let d := (g ^ 3 / 9 - 1) / 3
        let n := tardosLinearLen g hg
        ComputesGeneralFn (tardosLinearCircuit g hg) (tardosLinearFn g hg) ∧
        (tardosLinearCircuit g hg).size ≤ 2 ^ 21 * (n + 2) ^ 27 ∧
        ∀ C : MonotoneCircuit n, C.WellFormed → (∀ u, C.eval u = tardosLinearFn g hg u) →
          2 ^ (d * Nat.log 2 M) < 4 * (3 * C.size + 1))) ∧
    -- (4) Conditional Tardos (1988) ellipsoid-SDP bridge (`PolyTimeLovaszThetaApprox`)
    (∀ E : PolyTimeLovaszThetaApprox,
      IsMonotoneFamily (tardosApproxFamily E) ∧
      InGeneralPPoly (tardosApproxFamily E) ∧
      ¬ InMonotoneP (tardosApproxFamily E)) :=
  ⟨fun {_ _ _} ht hn hs {_} hsep => alon_boppana_clique_coloring_monotone_lb ht hn hs hsep,
   ⟨fun _ z => lovasz_theta_sandwich z, tardos_exponential_monotone_vs_nonmonotone_gap.2.1⟩,
   tardos_exponential_monotone_vs_nonmonotone_gap.1,
   tardos_exponential_monotone_vs_nonmonotone_gap.2.2⟩

end PNP.MonotoneVsNonMonotoneGapAtlas
