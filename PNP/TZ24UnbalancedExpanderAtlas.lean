/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.AKS87ExpanderWalkHittingCore
import PNP.AKS87ExpanderChernoffCore
import PNP.AlgebrizationBarrier
import PNP.GrandBarrierSynthesis
import PNP.HPV24SpectralINWLowerBoundCore
import PNP.NaturalProofsBarrier
import PNP.ParisWilkieAC0FregeIndependence
import PNP.PichVTC0AndVNC1Unprovability
import PNP.SelfReduciblePSPACE
import PNP.TZ24FlowMatrixCalculusCore
import PNP.TZ24UnbalancedExpanderConfinementCore
import PNP.TZ24SumModDFoolingAndBiasTheorem

/-!
# Unbalanced Expander Walk Confinement, Non-Symmetric & `Sum_d` Fooling (`TZ '24` Atlas)

This synthesis atlas imports **zero** Mathlib modules directly; it unites the three-module
formalization of Amnon Ta-Shma and Ron Zadicario, *The Expander Hitting Property When the Sets Are
Arbitrarily Unbalanced* (*APPROX/RANDOM 2024*, LIPIcs Vol. 317, Art. 31, pp. 31:1–31:22,
`doi:10.4230/LIPIcs.APPROX/RANDOM.2024.31`; full version ECCC `TR24-118`,
https://eccc.weizmann.ac.il/report/2024/118/) with the repository's live expander-walk hitting,
Chernoff, spectral INW, and four-barrier framework.

## Architectural Map

1. **Core Formalization Across Modules 1–3 (`Section 1`):**
   - **Unified `ℂ`/`ℝ` Flow-Matrix Calculus & `ZMod d` XOR Lemma (`PNP.TZ24FlowMatrixCalculusCore`):**
     parallel/orthogonal projections `Π₀ = J`, `Π₁ = I - J`, unified `2 × 2` complex flow matrix
     `flowMat`, `Claim 3.1` submultiplicativity, `Lemmas 3.1–3.3` (with finite geometric-series
     telescoping `finite_geom_telescope_le_one` avoiding `0 / 0` at `x = 1`), `Lemmas 3.4–3.7` +
     `Corollary 3.1`, and `Lemma 2.1` (`ZMod d` XOR Lemma).
   - **Unbalanced Expander Confinement & Non-Symmetric Fooling
     (`PNP.TZ24UnbalancedExpanderConfinementCore`):**
     exact linear-algebraic bridge atop `AKS87ExpanderWalkHittingCore.walkProb` and
     `HPV24SpectralINWLowerBoundCore.IsUndirectedSpectral`; `Proposition 4.1`; `Lemma 4.1`,
     `Corollaries 4.1–4.2`, `Lemmas 4.2–4.4` (with `σ_i = 0` / `λ = 0` boundary discharge),
     `AFWZ '95` `Theorem 1.2`, and flagship `Theorem 1.3` (`walkProb ≥ ρ (ρ - λ (1 - ρ²))^n`,
     uniform error `≤ 2 ρ λ`); `Proposition 5.1`, flagship `Theorem 1.4` (`≤ 3 ρ_max λ`),
     repaired `Corollary 1.1` (`≤ 3 max(ρ, 1 - ρ) λ`), and the explicit lazy-`K_{100}` counterexample
     showing printed `3 ρ λ` fails by `> 12×`.
   - **`Sum_d` & `Parity` Fooling + Heaviest-Label Bias Bound
     (`PNP.TZ24SumModDFoolingAndBiasTheorem`):**
     `Lemma 6.1` character bias amplification; unitary diagonal flow matrix `P = diag(χ(val))`;
     flagship `Theorem 1.5` (`d_TV(Sum_d) ≤ 5 √d · λ`) and `Corollary 6.1` (`Parity ≤ 5 √2 · λ`);
     `Lemma 7.1` and `Proposition 1.6` (`1 - ρ_max` character bias bound over `ZMod p`).
2. **Live Expander-Walk & Pseudorandomness Contrast (`Section 2`):**
   - Contrasts `TZ '24`'s sharp unbalanced lower bound and bias-independent total variation fooling
     against classical `AKS '87` hitting (`aks87_expander_walk_hitting`) and two-sided Chernoff
     (`aks87_expander_two_sided_chernoff`) as well as `HPV '24`'s lazy complete graph expanders.
3. **Four Peano-Free Complexity-Barrier Bridges & Isolated Peano Capstone (`Sections 3–4`):**
   - Bridges unconditionally to `AlgebrizationBarrier`, `NaturalProofsBarrier`,
     `PichVTC0AndVNC1Unprovability`, and `GrandBarrierSynthesis.unconditional_constructive_separations_choice_free`,
     followed by the **sole** theorem across all four `TZ '24` modules carrying
     `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`
     (`tz24_unbalanced_expander_peano_grand_barrier_capstone`) and concrete `decide` witnesses.
-/

set_option autoImplicit false

namespace PNP.TZ24UnbalancedExpanderAtlas

open PNP.TZ24FlowMatrixCalculusCore
open PNP.TZ24UnbalancedExpanderConfinementCore
open PNP.TZ24SumModDFoolingAndBiasTheorem
open PNP.AKS87ExpanderWalkHittingCore
open PNP.AKS87ExpanderChernoffCore
open PNP.HPV24SpectralINWLowerBoundCore
open PNP.SelfReduciblePSPACE (bstarQBF qbfOracleSatBool)
open PNP.SecondOrderBoundedArith (V0CalcProof VTC0Proof VNC1Proof V1Proof phpSigmaB0Form)
open PNP.ParisWilkieAC0FregeIndependence (isParityPrefixForm)
open PNP.AlgebrizationBarrier
open PNP.NaturalProofsBarrier
open PNP.PichVTC0AndVNC1Unprovability
open PNP.GrandBarrierSynthesis

/-! ## Section 1: Audited Errata, Counterexample Witnesses & Full-Paper Theorem Suite -/

/-- **Audited Errata, Boundary Guards & Quantitative Witnesses (`TZ '24`):**
packages the verified counterexample, boundary-guard, and algebraic-slack witnesses across
Modules 1–3:
1. Explicit lazy-`K_{100}` counterexample (`λ = 1 / 10 ≤ 1 / 3`, `ρ = 1 / 100`, `t = 100`,
   `T i = Sᶜ`) proving the printed `Corollary 1.1` bound `3 ρ λ` fails by `> 12×`, while the
   repaired `3 max(ρ, 1 - ρ) λ` bound holds;
2. Quantitative `AFWZ '95` vs `TZ '24` gap at `t = 20`, `ρ = 19 / 20`, `λ = 1 / 10`
   (`AFWZ '95` loses `> 3 / 10`, whereas `TZ '24` loses `< 7 / 100`);
3. Exact finite telescoping at boundary `x = 1` (`0 ≤ 1`, avoiding `0 / 0`);
4. Exact algebraic slacks `3 - (1 + ρ)(2 - ρ²) = (1 - ρ)² + ρ³`,
   `5 λ - (3 (1 - λ)² λ + 2 λ (1 - λ) + λ²) = λ² (7 - 3 λ)`, and
   `1 - (μ + (1 / 2) (1 - μ²)) = (1 / 2) (1 - μ)²`. -/
theorem tz24_errata_and_quantitative_witnesses :
    (let G := ofINWGraph (lazyCompleteGraph (Fin 100) 1 10)
     let S : Finset (Fin 100) := {0}
     let T : Fin 100 → Finset (Fin 100) := fun _ => Sᶜ
     IsUndirectedExpander G (1 / 10) ∧
       (1 / 10 : ℝ) ≤ 1 / 3 ∧
       (∀ i, T i = S ∨ T i = Sᶜ) ∧
       density S = 1 / 100 ∧
       12 * (3 * density S * (1 / 10)) < tvDist (confWalkDist G 99 T) (confIndDist 99 T) ∧
       tvDist (confWalkDist G 99 T) (confIndDist 99 T) <
         3 * max (density S) (1 - density S) * (1 / 10)) ∧
    (let ρ : ℝ := 19 / 20
     let lam : ℝ := 1 / 10
     lam ≤ ρ ^ 2 / 3 ∧
       (3 / 10 : ℝ) < ρ ^ 20 - ρ * (ρ - lam) ^ 19 ∧
       ρ ^ 20 - ρ * (ρ - lam * (1 - ρ ^ 2)) ^ 19 < 7 / 100) ∧
    (∀ (x : ℝ) (m : ℕ), 0 ≤ x → (1 - x) * ∑ k ∈ Finset.range m, x ^ k ≤ 1) ∧
    (∀ ρ : ℝ, 3 - (1 + ρ) * (2 - ρ ^ 2) = (1 - ρ) ^ 2 + ρ ^ 3) ∧
    (∀ lam : ℝ, 5 * lam - (3 * (1 - lam) ^ 2 * lam + 2 * lam * (1 - lam) + lam ^ 2) =
      lam ^ 2 * (7 - 3 * lam)) ∧
    (∀ μ : ℝ, 1 - (μ + (1 / 2 : ℝ) * (1 - μ ^ 2)) = (1 / 2 : ℝ) * (1 - μ) ^ 2) :=
  ⟨tz24_cor1_1_printed_counterexample,
   afwz95_vs_tz24_gap_witness,
   fun _ m hx => finite_geom_telescope_le_one hx m,
   tz24_cubic_slack,
   tz24_thm15_case1_slack,
   tz24_thm15_case2_slack⟩

/-- **Complete `TZ '24` Full-Paper Headline Theorem Suite (`tz24_full_paper_theorem_suite`):**
re-exports the unified `§4.4` theorem panorama covering `Proposition 4.1`, `Theorem 1.3` + uniform
`2 ρ λ` error bound, `Theorem 1.4`, repaired `Corollary 1.1` + lazy-`K_{100}` counterexample,
`Theorem 1.5`, `Corollary 6.1`, and `Proposition 1.6`. -/
theorem tz24_full_paper_theorem_suite :
    (∀ {V L : Type} [Fintype V] [DecidableEq V] [Fintype L] [Nonempty V] [Nonempty L]
      {G : AKSGraph V L} {lam : ℝ},
      AKS87ExpanderWalkHittingCore.IsSpectral G lam → lam ≤ 1 →
      ∀ (n : ℕ) (S : Fin (n + 1) → Finset V),
        walkProb G n S ≤
          Real.sqrt (density (S 0) * density (S (Fin.last n))) *
          ∏ i : Fin n, ((1 - lam) * Real.sqrt (density (S i.castSucc) * density (S i.succ)) + lam)) ∧
    (∀ {V L : Type} [Fintype V] [DecidableEq V] [Fintype L] [Nonempty V] [Nonempty L]
      {G : AKSGraph V L} {lam ρ : ℝ},
      IsUndirectedExpander G lam → ∀ {n : ℕ} (S : Fin (n + 1) → Finset V),
      (∀ i, density (S i) = ρ) → lam ≤ ρ ^ 2 / 3 →
        ρ * (ρ - lam * (1 - ρ ^ 2)) ^ n ≤ walkProb G n S ∧
        |walkProb G n S - ρ ^ (n + 1)| ≤ 2 * ρ * lam) ∧
    (∀ {V L : Type} [Fintype V] [DecidableEq V] [Fintype L] [Nonempty V] [Nonempty L]
      {G : AKSGraph V L} {lam : ℝ},
      IsUndirectedExpander G lam → lam ≤ 1 / 3 →
      ∀ (n : ℕ) (S : Fin (n + 1) → Finset V),
      (∀ i, setVar (S i) ≤ Real.sqrt (maxDensity S * (1 - maxDensity S))) →
        tvDist (confWalkDist G n S) (confIndDist n S) ≤ 3 * maxDensity S * lam) ∧
    (∀ {V L : Type} [Fintype V] [DecidableEq V] [Fintype L] [Nonempty V] [Nonempty L]
      {G : AKSGraph V L} {lam : ℝ},
      IsUndirectedExpander G lam → lam ≤ 1 / 3 →
      ∀ (n : ℕ) (S : Finset V) (T : Fin (n + 1) → Finset V),
      (∀ i, T i = S ∨ T i = Sᶜ) →
        tvDist (confWalkDist G n T) (confIndDist n T) ≤
          3 * max (density S) (1 - density S) * lam) ∧
    (∀ {V L : Type} [Fintype V] [DecidableEq V] [Fintype L] [Nonempty V] [Nonempty L]
      {G : AKSGraph V L} {lam : ℝ},
      IsUndirectedExpander G lam → lam ≤ 1 / 6 →
      ∀ (n d : ℕ) [NeZero d] {d' : ℕ} (val : V → ZMod d'),
        tvDist (sumWalkDist G n d val) (sumIndDist n d val) ≤ 5 * Real.sqrt (d : ℝ) * lam) ∧
    (∀ {V L : Type} [Fintype V] [DecidableEq V] [Fintype L] [Nonempty V] [Nonempty L]
      {G : AKSGraph V L} {lam : ℝ},
      IsUndirectedExpander G lam → lam ≤ 1 / 6 →
      ∀ (n : ℕ) (val : V → Bool),
        tvDist (parityWalkDist G n val) (parityIndDist n val) ≤ 5 * Real.sqrt 2 * lam) ∧
    (∀ {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
      {p : ℕ}, Nat.Prime p → ∀ [NeZero p] (val : V → ZMod p) {b : ZMod p}, b ≠ 0 →
        charBias p b val ≤
          Real.sqrt (1 - (1 - Real.cos (2 * Real.pi / (p : ℝ))) * (1 - maxLabelDensity val))) :=
  ⟨tz24_section44_master_theorem.1,
   tz24_section44_master_theorem.2.1,
   tz24_section44_master_theorem.2.2.1,
   tz24_section44_master_theorem.2.2.2.1,
   tz24_section44_master_theorem.2.2.2.2.2.1,
   tz24_section44_master_theorem.2.2.2.2.2.2.1,
   tz24_section44_master_theorem.2.2.2.2.2.2.2⟩

/-! ## Section 2: Live `§4.4` Expander-Walk & Pseudorandomness Contrast -/

/-- **Live `§4.4` Expander-Walk Comparison Bridge (`AKS '87` × `HPV '24` × `TZ '24`):**
unites classical `AKS '87` hitting (`aks87_expander_walk_hitting`) and two-sided Chernoff bounds
(`aks87_expander_two_sided_chernoff`) with `TZ '24`'s sharp unbalanced lower bound (`Theorem 1.3`),
bias-independent non-symmetric confinement fooling (`Theorem 1.4` / repaired `Corollary 1.1`),
and `Sum_d` fooling (`Theorem 1.5`) on the same `LabelledGraph` / `walkProb` carrier. -/
theorem tz24_expander_walk_derand_contrast :
    (∀ {V L : Type} [Fintype V] [Fintype L] [DecidableEq V] [Nonempty V] [Nonempty L]
      {G : AKSGraph V L} {lam : ℝ},
      AKS87ExpanderWalkHittingCore.IsSpectral G lam → lam ≤ 1 →
      ∀ (n : ℕ) (B : Finset V),
        walkProb G n (fun _ => B) ≤ density B * (density B + lam * (1 - density B)) ^ n ∧
        walkProb G n (fun _ => B) ≤ (density B + lam) ^ (n + 1)) ∧
    (∀ {V L : Type} [Fintype V] [Fintype L] [DecidableEq V] [Nonempty V] [Nonempty L]
      {G : AKSGraph V L} {lam ε : ℝ},
      AKS87ExpanderWalkHittingCore.IsSpectral G lam → lam ≤ 1 → 0 ≤ ε → ε ≤ 2 →
      ∀ (n : ℕ) (B : Finset V),
        deviationProb G n B (lam + ε) ≤
          2 * Real.exp (-((1 - lam) * ε ^ 2 * (n + 1) / 4))) ∧
    (∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V] {a b : ℕ}, a ≤ b → 0 < b →
      IsUndirectedSpectral (lazyCompleteGraph V a b) ((a : ℝ) / (b : ℝ))) ∧
    (∀ {V L : Type} [Fintype V] [DecidableEq V] [Fintype L] [Nonempty V] [Nonempty L]
      {G : AKSGraph V L} {lam ρ : ℝ},
      IsUndirectedExpander G lam → ∀ {n : ℕ} (S : Fin (n + 1) → Finset V),
      (∀ i, density (S i) = ρ) → lam ≤ ρ ^ 2 / 3 →
        |walkProb G n S - ρ ^ (n + 1)| ≤ 2 * ρ * lam) :=
  ⟨fun hG hlam1 n B => aks87_expander_walk_hitting hG hlam1 n B,
   fun hG hlam1 hε0 hε2 n B => aks87_expander_two_sided_chernoff hG hlam1 n B hε0 hε2,
   fun V _ _ _ _ _ hab hb => lazyCompleteGraph_isUndirectedSpectral V hab hb,
   fun hG _ S hρ hlam => tz24_theorem_1_3_error_bound hG S hρ hlam⟩

/-! ## Section 3: Four Peano-Free Complexity-Barrier Bridges -/

/-- **Peano-Free Barrier Bridge 1 — Relativization & Algebrization (`AlgebrizationBarrier`):**
pairs `TZ '24`'s sharp unbalanced confinement lower bound (`Theorem 1.3`) with Aaronson–Wigderson
algebrization (`algebrization_prevents_p_eq_np_and_p_neq_np`). -/
theorem tz24_relativization_algebrization_bridge :
    (∀ {V L : Type} [Fintype V] [DecidableEq V] [Fintype L] [Nonempty V] [Nonempty L]
      {G : AKSGraph V L} {lam ρ : ℝ},
      IsUndirectedExpander G lam → ∀ {n : ℕ} (S : Fin (n + 1) → Finset V),
      (∀ i, density (S i) = ρ) → lam ≤ ρ ^ 2 / 3 →
        ρ * (ρ - lam * (1 - ρ ^ 2)) ^ n ≤ walkProb G n S) ∧
    ((∀ L : List Bool → Bool,
        PNP.OracleComplexityClasses.InNPA (algExtOracle algFixOracle) L →
          PNP.OracleComplexityClasses.InPA (algExtOracle algFixOracle) L) ∧
      PNP.OracleComplexityClasses.InPA (algExtOracle bstarQBF) (qbfOracleSatBool bstarQBF)) ∧
    ((PNP.OracleComplexityClasses.InNPA sepOracle (PNP.CircuitClosureOracle.satBool sepOracle) ∧
        ¬ PNP.OracleComplexityClasses.InPA (algExtOracle sepOracle)
            (PNP.CircuitClosureOracle.satBool sepOracle)) ∧
      (PNP.OracleComplexityClasses.InNPA (algExtOracle sepOracle)
          (PNP.CircuitClosureOracle.satBool (algExtOracle sepOracle)) ∧
        ¬ PNP.OracleComplexityClasses.InPA sepOracle
            (PNP.CircuitClosureOracle.satBool (algExtOracle sepOracle)))) :=
  ⟨fun hG _ S hρ hlam => tz24_theorem_1_3 hG S hρ hlam,
   algebrization_prevents_p_eq_np_and_p_neq_np.1,
   algebrization_prevents_p_eq_np_and_p_neq_np.2.1⟩

/-- **Peano-Free Barrier Bridge 2 — Razborov–Rudich Natural Proofs (`NaturalProofsBarrier`):**
pairs `TZ '24`'s bias-independent non-symmetric confinement fooling (`Theorem 1.4`) with the
Razborov–Rudich natural proofs barrier (`razborov_rudich_natural_proofs_barrier`). -/
theorem tz24_natural_proofs_bridge :
    (∀ {V L : Type} [Fintype V] [DecidableEq V] [Fintype L] [Nonempty V] [Nonempty L]
      {G : AKSGraph V L} {lam : ℝ},
      IsUndirectedExpander G lam → lam ≤ 1 / 3 →
      ∀ (n : ℕ) (S : Fin (n + 1) → Finset V),
      (∀ i, setVar (S i) ≤ Real.sqrt (maxDensity S * (1 - maxDensity S))) →
        tvDist (confWalkDist G n S) (confIndDist n S) ≤ 3 * maxDensity S * lam) ∧
    (∀ {S invDenom : ℕ → ℕ} (F : PRFEnsemble S), PRFSecure F invDenom →
      ∀ P : TruthTableProperty,
        ¬ (ConstructiveProperty P ∧ LargeDensity P invDenom ∧ UsefulAgainstBitSize P S)) :=
  ⟨fun hG hlam n S hv => (tz24_theorem_1_4 hG hlam n S hv).1,
   fun {_ _} F hSec P => razborov_rudich_natural_proofs_barrier F hSec P⟩

/-- **Peano-Free Barrier Bridge 3 — Pich Bounded-Arithmetic Witnessing (`V⁰ ⊊ VTC⁰ ⊆ VNC¹ ⊆ V¹`):**
pairs `TZ '24`'s bias-independent `Sum_d` fooling (`Theorem 1.5`) with Pich's unconditional
witnessing contrast (`v0_vtc0_vnc1_unconditional_witnessing_contrast`). -/
theorem tz24_pich_bounded_arithmetic_bridge :
    (∀ {V L : Type} [Fintype V] [DecidableEq V] [Fintype L] [Nonempty V] [Nonempty L]
      {G : AKSGraph V L} {lam : ℝ},
      IsUndirectedExpander G lam → lam ≤ 1 / 6 →
      ∀ (n d : ℕ) [NeZero d] {d' : ℕ} (val : V → ZMod d'),
        tvDist (sumWalkDist G n d val) (sumIndDist n d val) ≤ 5 * Real.sqrt (d : ℝ) * lam) ∧
    ((∀ L Γ Δ, Nonempty (V0CalcProof L Γ Δ) → Nonempty (VTC0Proof L Γ Δ)) ∧
     (∀ L Γ Δ, Nonempty (VTC0Proof L Γ Δ) → Nonempty (VNC1Proof L Γ Δ)) ∧
     (∀ L Γ Δ, Nonempty (VNC1Proof L Γ Δ) → Nonempty (V1Proof L Γ Δ)) ∧
     Nonempty (VTC0Proof [] [] [.bExStr 1 (.len 0) isParityPrefixForm]) ∧
     Nonempty (VTC0Proof [] [] [.s0 (.neg phpSigmaB0Form)]) ∧
     IsEmpty (V0CalcProof [] [] [.bExStr 1 (.len 0) isParityPrefixForm])) :=
  ⟨fun hG hlam n d _ _ val => (tz24_theorem_1_5 hG hlam n d val).1,
   v0_vtc0_vnc1_unconditional_witnessing_contrast.1⟩

/-- **Peano-Free Barrier Bridge 4 — Choice-Free Constructive Separations (`GrandBarrierSynthesis`):**
pairs `TZ '24`'s heaviest-label character bias bound (`Proposition 1.6`) with
`unconditional_constructive_separations_choice_free`. -/
theorem tz24_choice_free_constructive_bridge :
    (∀ {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
      {p : ℕ}, Nat.Prime p → ∀ [NeZero p] (val : V → ZMod p) {b : ZMod p}, b ≠ 0 →
        charBias p b val ≤
          Real.sqrt (1 - (1 - Real.cos (2 * Real.pi / (p : ℝ))) * (1 - maxLabelDensity val))) ∧
    (∀ {n : ℕ} (f : PNP.FiniteSearch.Formula n),
      PNP.WhiteBoxTableauDiagonal.satActiveVars f = PNP.FiniteSearch.sat f) :=
  ⟨fun hp _ val _ hb => tz24_prop_1_6 hp val hb,
   unconditional_constructive_separations_choice_free.1⟩

/-- **Peano-Free Unconditional `TZ '24` Unbalanced Expander Atlas
(`tz24_unbalanced_expander_unconditional_atlas`):**
unites without any Peano consistency hypothesis:
1. Flagship `Theorem 1.3` unbalanced confinement lower bound + `2 ρ λ` error bound;
2. Flagship `Theorem 1.4` non-symmetric TV fooling & repaired `Corollary 1.1` + `K_{100}` refutation;
3. Flagship `Theorem 1.5` (`Sum_d`), `Corollary 6.1` (`Parity`), and `Proposition 1.6` (`1 - ρ_max`);
4. All four Peano-free complexity-barrier bridges. -/
theorem tz24_unbalanced_expander_unconditional_atlas :
    (∀ {V L : Type} [Fintype V] [DecidableEq V] [Fintype L] [Nonempty V] [Nonempty L]
      {G : AKSGraph V L} {lam ρ : ℝ},
      IsUndirectedExpander G lam → ∀ {n : ℕ} (S : Fin (n + 1) → Finset V),
      (∀ i, density (S i) = ρ) → lam ≤ ρ ^ 2 / 3 →
        ρ * (ρ - lam * (1 - ρ ^ 2)) ^ n ≤ walkProb G n S ∧
        |walkProb G n S - ρ ^ (n + 1)| ≤ 2 * ρ * lam) ∧
    (∀ {V L : Type} [Fintype V] [DecidableEq V] [Fintype L] [Nonempty V] [Nonempty L]
      {G : AKSGraph V L} {lam : ℝ},
      IsUndirectedExpander G lam → lam ≤ 1 / 3 →
      ∀ (n : ℕ) (S : Fin (n + 1) → Finset V),
      (∀ i, setVar (S i) ≤ Real.sqrt (maxDensity S * (1 - maxDensity S))) →
        tvDist (confWalkDist G n S) (confIndDist n S) ≤ 3 * maxDensity S * lam) ∧
    (∀ {V L : Type} [Fintype V] [DecidableEq V] [Fintype L] [Nonempty V] [Nonempty L]
      {G : AKSGraph V L} {lam : ℝ},
      IsUndirectedExpander G lam → lam ≤ 1 / 6 →
      ∀ (n d : ℕ) [NeZero d] {d' : ℕ} (val : V → ZMod d'),
        tvDist (sumWalkDist G n d val) (sumIndDist n d val) ≤ 5 * Real.sqrt (d : ℝ) * lam) ∧
    (let G := ofINWGraph (lazyCompleteGraph (Fin 100) 1 10)
     let S : Finset (Fin 100) := {0}
     let T : Fin 100 → Finset (Fin 100) := fun _ => Sᶜ
     12 * (3 * density S * (1 / 10)) < tvDist (confWalkDist G 99 T) (confIndDist 99 T)) ∧
    ((PNP.OracleComplexityClasses.InNPA sepOracle (PNP.CircuitClosureOracle.satBool sepOracle) ∧
        ¬ PNP.OracleComplexityClasses.InPA (algExtOracle sepOracle)
            (PNP.CircuitClosureOracle.satBool sepOracle)) ∧
      (PNP.OracleComplexityClasses.InNPA (algExtOracle sepOracle)
          (PNP.CircuitClosureOracle.satBool (algExtOracle sepOracle)) ∧
        ¬ PNP.OracleComplexityClasses.InPA sepOracle
            (PNP.CircuitClosureOracle.satBool (algExtOracle sepOracle)))) ∧
    (∀ {S invDenom : ℕ → ℕ} (F : PRFEnsemble S), PRFSecure F invDenom →
      ∀ P : TruthTableProperty,
        ¬ (ConstructiveProperty P ∧ LargeDensity P invDenom ∧ UsefulAgainstBitSize P S)) ∧
    IsEmpty (V0CalcProof [] [] [.bExStr 1 (.len 0) isParityPrefixForm]) ∧
    (∀ {n : ℕ} (f : PNP.FiniteSearch.Formula n),
      PNP.WhiteBoxTableauDiagonal.satActiveVars f = PNP.FiniteSearch.sat f) :=
  ⟨tz24_full_paper_theorem_suite.2.1,
   tz24_natural_proofs_bridge.1,
   tz24_pich_bounded_arithmetic_bridge.1,
   tz24_cor1_1_printed_counterexample.2.2.2.2.1,
   tz24_relativization_algebrization_bridge.2.2,
   tz24_natural_proofs_bridge.2,
   tz24_pich_bounded_arithmetic_bridge.2.2.2.2.2.2,
   tz24_choice_free_constructive_bridge.2⟩

/-! ## Section 4: Isolated Peano Grand-Barrier Capstone & Concrete `decide` Witnesses -/

/-- **Isolated Peano-Consistency Grand-Barrier Capstone
(`tz24_unbalanced_expander_peano_grand_barrier_capstone`):**
the *sole* theorem across all four `TZ '24` modules carrying
`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`, pairing the unconditional
unbalanced expander confinement & `Sum_d` fooling theorems with the repository's four-barrier
synthesis (`GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`). -/
theorem tz24_unbalanced_expander_peano_grand_barrier_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    (∀ {V L : Type} [Fintype V] [DecidableEq V] [Fintype L] [Nonempty V] [Nonempty L]
      {G : AKSGraph V L} {lam ρ : ℝ},
      IsUndirectedExpander G lam → ∀ {n : ℕ} (S : Fin (n + 1) → Finset V),
      (∀ i, density (S i) = ρ) → lam ≤ ρ ^ 2 / 3 →
        ρ * (ρ - lam * (1 - ρ ^ 2)) ^ n ≤ walkProb G n S ∧
        |walkProb G n S - ρ ^ (n + 1)| ≤ 2 * ρ * lam) ∧
    (∀ {V L : Type} [Fintype V] [DecidableEq V] [Fintype L] [Nonempty V] [Nonempty L]
      {G : AKSGraph V L} {lam : ℝ},
      IsUndirectedExpander G lam → lam ≤ 1 / 3 →
      ∀ (n : ℕ) (S : Fin (n + 1) → Finset V),
      (∀ i, setVar (S i) ≤ Real.sqrt (maxDensity S * (1 - maxDensity S))) →
        tvDist (confWalkDist G n S) (confIndDist n S) ≤ 3 * maxDensity S * lam) ∧
    (∀ {V L : Type} [Fintype V] [DecidableEq V] [Fintype L] [Nonempty V] [Nonempty L]
      {G : AKSGraph V L} {lam : ℝ},
      IsUndirectedExpander G lam → lam ≤ 1 / 6 →
      ∀ (n d : ℕ) [NeZero d] {d' : ℕ} (val : V → ZMod d'),
        tvDist (sumWalkDist G n d val) (sumIndDist n d val) ≤ 5 * Real.sqrt (d : ℝ) * lam) ∧
    (∀ {S invDenom : ℕ → ℕ} (F : PRFEnsemble S), PRFSecure F invDenom →
      ∀ P : TruthTableProperty,
        ¬ (ConstructiveProperty P ∧ LargeDensity P invDenom ∧ UsefulAgainstBitSize P S)) ∧
    (PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
        (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle) ∧
      ¬ PNP.OracleCounterexample.RelativizedQ1 ∧
      ¬ PNP.OracleCounterexample.RelativizedQ2 ∧
      ¬ PNP.OracleCounterexample.RelativizedQ3 ∧
      ¬ PNP.OracleCounterexample.RelativizedQ4) := by
  have h1 := tz24_unbalanced_expander_unconditional_atlas
  have h4 := four_barrier_and_escape_route_synthesis
  exact ⟨h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.2.2.1,
    ⟨h4.1.1.1, h4.1.1.2.1, h4.1.1.2.2.1, h4.1.1.2.2.2.1, h4.1.1.2.2.2.2.1⟩⟩

/-- Concrete `decide` witnesses exercising `Type 0` finite-state modular sum, Boolean parity,
and discrete integer parameters of the lazy-`K_{100}` `Corollary 1.1` counterexample. -/
theorem tz24_decide_witnesses :
    sumModD 3 (d' := 5) ![((2 : ZMod 5)), (4 : ZMod 5), (3 : ZMod 5)] = 0 ∧
    boolParity ![true, false, true] = false ∧
    boolParity ![true, true, true] = true ∧
    1 ≤ 10 ∧
    10 * 1 < 10 * 3 + 1 ∧
    9053 * 1000 ^ 11 ≤ 10000 * 991 ^ 11 ∧
    10000 * 99 ^ 10 ≤ 9044 * 100 ^ 10 := by
  decide

end PNP.TZ24UnbalancedExpanderAtlas
