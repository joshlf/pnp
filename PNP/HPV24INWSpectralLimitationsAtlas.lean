/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.AKS87ExpanderWalkHittingCore
import PNP.AlgebrizationBarrier
import PNP.Borodin77SpaceDepthEquivTheorem
import PNP.BRRY14RegularAndKNP11PermROBPPRGCore
import PNP.ExpanderSpacePRGINW94Atlas
import PNP.ForrelationQuantumQueryCore
import PNP.GMRTV12PseudorandomRestrictCore
import PNP.GrandBarrierSynthesis
import PNP.HardnessVsRandomnessNW
import PNP.HeytingFPBinaryBridgeCore
import PNP.HeytingFPBinaryBridge
import PNP.HeytingRefutationLattice
import PNP.Hoza21SubSaksZhouAndPyneVadhan
import PNP.HPV24GeneralROBPsAndPRGLowerBounds
import PNP.HPV24ReversibleBacktrackingAndSpectralNorm
import PNP.HPV24SpectralINWLowerBoundCore
import PNP.HPV24WidthHSGAndOptimalINWExistence
import PNP.HZ18HitterComposedHSGTheorem
import PNP.HZ18ROBPProgressSetCore
import PNP.INW94ROBPAndNetworkFoolingTheorem
import PNP.INW94RecursiveGeneratorCore
import PNP.INW94SpectralExpanderCore
import PNP.LPV22CoinAndPermPRGTheorem
import PNP.LPV22RegularROBPFirstLevelCore
import PNP.NaturalProofsBarrier
import PNP.NisanZuckermanBlockSourcePRG
import PNP.NisanZuckermanExtractorCore
import PNP.NisanZuckermanRLVsSpacePRG
import PNP.ParisWilkieAC0FregeIndependence
import PNP.PichVTC0AndVNC1Unprovability
import PNP.PolarizingRandomWalkCore
import PNP.RazTalAC0FourierTailCore
import PNP.SelfReduciblePSPACE
import PNP.UnorderedROBPFourierGrowthCore
import PNP.WeightedPRGPseudodistCore

/-!
# Spectral INW Limitations Against Permutation & General Branching Programs (HPV '24 Atlas)

This synthesis atlas imports **zero** Mathlib modules directly; it unites the four-module
formalization of William M. Hoza, Edward Pyne, and Salil Vadhan (*Limitations of the
Impagliazzo–Nisan–Wigderson Pseudorandom Generator Against Permutation Branching Programs*,
*COCOON '21*, `doi:10.1007/978-3-030-89543-3_1` / *Algorithmica* 86:3153–3185, 2024,
`doi:10.1007/s00453-024-01251-2`) with the repository's live space-bounded derandomization
upper bounds and complexity-barrier framework:

## Architectural Map

1. **Core Formalization Across Modules 1–4 (`Sections 1`):**
   - **Spectral-only INW definition & peeling (`PNP.HPV24SpectralINWLowerBoundCore`):**
     undirected regular graphs (`IsUndirectedSpectral`), `sINW d ℓ lam`, repaired `Proposition 2.6`
     with explicit Petersen and `C₅` counterexamples (`[F-HPV24-1]`), dense-graph peeling
     (`hpv24_lemma2_7_sINW_uniform`), repaired parity-set `Lemma 3.2` (`[F-HPV24-2]`), and error
     dependence `Theorem 3.1` (`Ω(log n · log(1 / ε))`, `[F-HPV24-3]`).
   - **Reversible backtracking & spectral-norm lower bounds
     (`PNP.HPV24ReversibleBacktrackingAndSpectralNorm`):** `IsReversible` (`Lemma 4.4`, `Lemma 4.5`),
     large-alphabet lazy `ℤ₂` cycles (`Lemma 4.10`, `Claim 4.11`, `Theorem 4.9`, `[F-HPV24-4]`),
     and spectral-norm fooling lower bounds on undirected cycles (`Lemma 4.15`, `Claim 4.16`,
     `Theorem 4.12`, `[F-HPV24-5]`).
   - **Width HSG lower bounds & non-explicit INW existence
     (`PNP.HPV24WidthHSGAndOptimalINWExistence`):** `Proposition 5.4` via `cubeExpander` (`[F-HPV24-7]`),
     Cloud-graph `Proposition 5.5`, width-`w` permutation-ROBP HSG obstruction `Lemma 5.3` / `Claim 5.6` /
     `Theorem 5.2` (`Ω(log w · (log n - log log w))`), and repaired non-explicit optimal INW existence
     `Theorem B.1` + `Corollary B.2` (`O(log(n w d / ε))`, `[F-HPV24-6]`).
   - **General ROBPs & arbitrary-PRG / spectral-norm lower bounds
     (`PNP.HPV24GeneralROBPsAndPRGLowerBounds`):** width-`3` general ordered branching program
     `Ω(log² n)` lower bound (`Lemma A.2`, `Theorem A.1`) and general PRG / spectral-norm seed
     lower bounds (`Proposition C.1`, `Proposition C.2`).
2. **Related Prior Work Without Duplication:**
   - The positive upper-bound companion of Hoza–Pyne–Vadhan (*ITCS '21*,
     `doi:10.4230/LIPIcs.ITCS.2021.7`) on spectrally scheduled INW walks for unbounded-width
     permutation branching programs is formalized separately in `cslib-frontier`'s
     `SpectrallyScheduledINW.lean`; this atlas cross-references it without duplicating its
     definitions or proofs.
3. **Live Space-Bounded Upper-Bound & PRG Contrast (`Section 2`):**
   - Contrasts spectral-only INW lower bounds with classical `INW '94` (`ExpanderSpacePRGINW94Atlas`),
     standard-order `BRRY '14` (`O(log n · log log n)`) and `KNP '11` (`O(log n)` for constant-width
     permutation ROBPs), `CHHL '19` polarizing-walk PRGs, `LPV '22` clocked sublinear PRGs, Hoza '21
     sub-Saks–Zhou (`DSPACE(S^{3/2}/√log S)`), Pyne–Vadhan '21 (`Õ(log^{3/2} n)` WPRGs),
     `HZ '18` optimal `O(log w)` polylog-length HSGs, and explicit `l_eq_bpl_explicitly_open`.
4. **Four Peano-Free Complexity-Barrier Bridges & Isolated Peano Capstone (`Sections 3–4`):**
   - Bridges unconditionally to `AlgebrizationBarrier`, `NaturalProofsBarrier`,
     `PichVTC0AndVNC1Unprovability`, and `GrandBarrierSynthesis.unconditional_constructive_separations_choice_free`,
     followed by the **sole** theorem across all five `HPV '24` modules carrying
     `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`
     (`hpv24_inw_spectral_limitations_peano_grand_barrier_capstone`) and decidable `decide` witnesses.
-/

set_option autoImplicit false

namespace PNP.HPV24INWSpectralLimitationsAtlas

open PNP.INW94SpectralExpanderCore
open PNP.INW94RecursiveGeneratorCore
open PNP.INW94ROBPAndNetworkFoolingTheorem
open PNP.HPV24SpectralINWLowerBoundCore
open PNP.HPV24ReversibleBacktrackingAndSpectralNorm
open PNP.HPV24WidthHSGAndOptimalINWExistence
open PNP.HPV24GeneralROBPsAndPRGLowerBounds
open PNP.ExpanderSpacePRGINW94Atlas
open PNP.ForrelationQuantumQueryCore
open PNP.RazTalAC0FourierTailCore
open PNP.HeytingRefutationLattice (pairWord)
open PNP.HeytingFPBinaryBridge
open PNP.NisanZuckermanExtractorCore (unifDist)
open PNP.NisanZuckermanBlockSourcePRG
open PNP.NisanZuckermanRLVsSpacePRG (nzPRGSeedLen nzPRG takePrefixBits)
open PNP.WeightedPRGPseudodistCore
open PNP.BRRY14RegularAndKNP11PermROBPPRGCore
open PNP.GMRTV12PseudorandomRestrictCore (PermROBP)
open PNP.PolarizingRandomWalkCore
open PNP.LPV22RegularROBPFirstLevelCore
open PNP.LPV22CoinAndPermPRGTheorem
open PNP.Hoza21SubSaksZhouAndPyneVadhan
open PNP.HZ18HitterComposedHSGTheorem
open PNP.Borodin77SpaceDepthEquivTheorem (InDSPACE)
open PNP.SelfReduciblePSPACE (bstarQBF qbfOracleSatBool)
open PNP.SecondOrderBoundedArith (V0CalcProof VTC0Proof VNC1Proof V1Proof phpSigmaB0Form)
open PNP.ParisWilkieAC0FregeIndependence (isParityPrefixForm)
open PNP.AlgebrizationBarrier
open PNP.NaturalProofsBarrier
open PNP.PichVTC0AndVNC1Unprovability
open PNP.GrandBarrierSynthesis

/-! ## Section 1: Repaired `[F-HPV24-1..7]` Witnesses & Core Theorem Panorama -/

/-- **Cold-P2 Audited Errata & Structural Counterexamples (`[F-HPV24-1..7]`):**
packages all seven explicit proof-errata witnesses verified across Modules 1–3:
1. `[F-HPV24-1]`: Petersen graph (`V = 10, d = 3, λ = 2 / 3`) and `C₅` refute printed
   `Proposition 2.6`;
2. `[F-HPV24-2]`: at `d = 2`, printed `T_bug = {0, ..., ⌊d / 2⌋}` collapses the parity
   distinguisher to constant `0`;
3. `[F-HPV24-3]`: corrected threshold `1 / (18 ε²)` differs by exact factor `36` from printed
   `2 / ε²`;
4. `[F-HPV24-4]`: `ℓ = 6, t = 3, i = 2` witnesses that `j ≥ t` overwrites active levels
   whereas `j ≥ i + t` isolates the `2^6 - 2^5 = 32` suffix;
5. `[F-HPV24-5]`: `ℓ = 2` boundary on `Lemma 4.10`, `cos(2 π / 3) = -1 / 2` negativity on `C₃`,
   and `d = 1` trivial collapse `sINW 1 ℓ lam = 0`;
6. `[F-HPV24-6]`: at `d = 2 ^ 100`, `100 ≤ T.seedLen` while the printed `log log d` expression
   evaluates strictly below `12`;
7. `[F-HPV24-7]`: at `m = 57`, floor `57 / 8 = 7` fails `2 ^ (-t) ≤ (2 ^ 57) ^ (-1 / 8)` while
   ceiling `(57 + 7) / 8 = 8` succeeds. -/
theorem hpv24_cold_p2_errata_witnesses :
    (IsUndirectedSpectral petersenGraph (2 / 3) ∧
      (Fintype.card (Fin 3) : ℝ) < min (2 / (2 / 3 : ℝ) ^ 2) (((Fintype.card (Fin 10) : ℝ) + 1) / 2) ∧
      min (1 / (2 * (2 / 3 : ℝ) ^ 2)) (((Fintype.card (Fin 10) : ℝ) + 1) / 2) ≤
        (Fintype.card (Fin 3) : ℝ)) ∧
    (IsUndirectedSpectral cycle5Graph ((1 + Real.sqrt 5) / 4) ∧
      (Fintype.card (Fin 2) : ℝ) <
        min (2 / ((1 + Real.sqrt 5) / 4) ^ 2) (((Fintype.card (Fin 5) : ℝ) + 1) / 2)) ∧
    (∀ r : ℕ,
      let T_bug : Finset (Fin 2) := Finset.univ.filter fun a : Fin 2 => a.1 ≤ 2 / 2
      T_bug = Finset.univ ∧
        (∀ x : Word (Fin 2) (r + 1), run (fullParityProg T_bug (r + 1)) 0 x = 0) ∧
        uniAccept (fullParityProg T_bug (r + 1)) 0 {1} = 0) ∧
    (∀ {ε : ℝ}, ε ≠ 0 → (1 / (2 * (3 * ε) ^ 2)) = 1 / (18 * ε ^ 2) ∧
      36 * (1 / (18 * ε ^ 2)) = 2 / ε ^ 2) ∧
    (let ℓ := 6
     let t := 3
     let i := 2
     i + t ≤ ℓ ∧
       (∃ j : ℕ, i ≤ j ∧ j < i + t ∧ t ≤ j) ∧
       (∀ j : ℕ, i ≤ j → j < i + t → ¬ (i + t ≤ j)) ∧
       2 ^ ℓ - 2 ^ (i + t) = 32 ∧ 2 ^ ℓ - 2 ^ t = 56) ∧
    ((99 / 100 : ℝ) * (1 - 1 / (2 ^ 2 : ℝ)) ^ (2 ^ 2 / 4) = 297 / 400 ∧
      (297 / 400 : ℝ) < 3 / 4 ∧
      (3 / 4 : ℝ) < (99 / 100 : ℝ) * (1 - 1 / (2 ^ 4 : ℝ)) ^ (2 ^ 4 / 4)) ∧
    (Real.cos (2 * Real.pi / 3) = -(1 / 2 : ℝ) ∧
      Real.cos (2 * Real.pi / 3) ^ 1 < Real.cos (2 * Real.pi / 3) ^ 2) ∧
    (∀ (ℓ w : ℕ) (lam : Fin ℓ → ℝ) (_ : ∀ i, 0 ≤ lam i) {ε : ℝ} (_ : 0 ≤ ε),
      FoolsPermROBP 1 ℓ lam w 0 ∧ (0 < w → IsHSGPermROBP 1 ℓ lam w ε) ∧ sINW 1 ℓ lam = 0) ∧
    (∀ T : INWGraphTower (2 ^ 100) 1,
      100 ≤ T.seedLen ∧
      Real.logb 2 (Real.logb 2 (4 : ℝ) + 2) + Real.logb 2 (8 : ℝ) +
        Real.logb 2 (Real.logb 2 ((2 ^ 100 : ℕ) : ℝ)) < 12) ∧
    (57 / 8 = 7 ∧ (57 + 7) / 8 = 8 ∧
      ((2 ^ 57 : ℕ) : ℝ) ^ (-(1 / 8 : ℝ)) < (1 : ℝ) / (2 : ℝ) ^ (57 / 8) ∧
      (1 : ℝ) / (2 : ℝ) ^ ((57 + 7) / 8) ≤ ((2 ^ 57 : ℕ) : ℝ) ^ (-(1 / 8 : ℝ))) :=
  ⟨petersenGraph_refutes_printed_prop2_6,
   cycle5Graph_refutes_printed_prop2_6,
   hpv24_erratum_f2_d2_parity_vanishes,
   fun hε => hpv24_erratum_f3_threshold_ratio hε,
   hpv24_erratum_f4_overwrite_witness,
   hpv24_erratum_f5_ell2_boundary,
   hpv24_erratum_f5_cycle3_neg_eigenvalue,
   fun ℓ w lam hlam0 {_} hε => hpv24_erratum_f5_d1_hsg ℓ w lam hlam0 hε,
   hpv24_erratum_f6_log_d_witness,
   hpv24_erratum_f7_floor_refutation⟩

/-- **Unified `HPV '24` Main Lower & Non-Explicit Upper Bound Theorem Suite
(`hpv24_main_bounds_suite`):**
packages the six headline quantitative theorems across Sections 3–5 and Appendices A–C:
1. `hpv24_theorem3_1`: error dependence `Ω(log n · log(1 / ε))` for width-`2` permutation ROBPs;
2. `hpv24_theorem4_9`: alphabet-size lower bound `Ω(log n · log log(min(n, d)))` for width-`2`;
3. `hpv24_theorem4_12`: spectral-norm width lower bound `Ω(log n · log log(min(n, w)))`;
4. `hpv24_theorem5_2`: width HSG lower bound `Ω(log w · (log n - log log w))`;
5. `hpv24_theorem_A1`: width-`3` general ROBP HSG lower bound `Ω(log² n)`;
6. `hpv24_corollary_B2` × `hpv24_prop_C1` × `hpv24_prop_C2`: non-explicit optimal
   `O(log(n w d / ε))` INW existence matching the `Ω(log(n d / ε))` and `Ω(log w)` PRG bounds. -/
theorem hpv24_main_bounds_suite :
    (∀ {d ℓ : ℕ} (_ : 2 ≤ d) {ε : ℝ} (_ : 0 < ε) (_ : 3 * ε < 1) {lam : Fin ℓ → ℝ}
      (_ : ∀ i, 0 ≤ lam i) (_ : Nat.log 2 (Nat.floor (Real.logb 2 (1 / ε))) ≤ ℓ),
      FoolsPermROBP d ℓ lam 2 ε →
      ((ℓ - Nat.log 2 (Nat.floor (Real.logb 2 (1 / ε))) : ℕ) : ℝ) *
        Real.logb 2 (1 / ε) / 8 ≤ sINW d ℓ lam) ∧
    (∀ {d ℓ : ℕ} (_ : 64 ≤ ℓ) (_ : 2 ^ 64 ≤ d) {lam : Fin ℓ → ℝ} (_ : ∀ j, 0 ≤ lam j),
      FoolsPermROBP d ℓ lam 2 (1 / 20) →
      ((ℓ : ℝ) / 8) * Real.logb 2 ((min ℓ (Nat.log 2 d) : ℝ) / 32) ≤ sINW d ℓ lam) ∧
    (∀ {ℓ w : ℕ} (_ : 64 ≤ ℓ) (_ : 2 ^ 36 ≤ w) {lam : Fin ℓ → ℝ} (_ : ∀ j, 0 ≤ lam j),
      FoolsPermROBPSpectral 2 ℓ lam w (1 / 3) →
      ((ℓ : ℝ) / 8) * Real.logb 2 ((min ℓ (2 * (Nat.log 2 w - 4)) : ℝ) / 32) ≤ sINW 2 ℓ lam) ∧
    (∀ {d ℓ w : ℕ} (_ : 2 ≤ d) (_ : 2 ≤ ℓ) (_ : 2 ^ 4096 ≤ w) (_ : w ≤ 2 ^ (2 ^ (ℓ - 1)))
      {lam : Fin ℓ → ℝ} (_ : ∀ j, 0 ≤ lam j),
      IsHSGPermROBP d ℓ lam w (1 / 2) →
      (((ℓ : ℝ) - Real.logb 2 (Real.logb 2 (w : ℝ)) - 2) * Real.logb 2 (w : ℝ)) / 16384 ≤
        sINW d ℓ lam) ∧
    (∀ {ℓ : ℕ} (_ : 1024 ≤ ℓ) {lam : Fin ℓ → ℝ} (_ : ∀ i, 0 ≤ lam i),
      IsHSGGeneralROBP 2 ℓ lam 3 (1 - Real.exp (-((2 ^ (ℓ / 4) : ℕ) : ℝ))) →
      (ℓ : ℝ) ^ 2 / 1024 ≤ sINW 2 ℓ lam) ∧
    (∀ {d ℓ w : ℕ} (_ : 2 ≤ d) (_ : 1 ≤ w) {ε : ℝ} (_ : 0 < ε) (_ : ε ≤ 1),
      ∃ T : INWGraphTower d ℓ,
        (∀ (P : Prog w (Fin d) ℓ) (s : Fin w) (acc : Finset (Fin w)),
          |T.genAccept P s acc - uniAccept P s acc| ≤ ε) ∧
        T.seedLen ≤ 8 * Real.logb 2 (((2 ^ ℓ : ℕ) : ℝ) / ε) +
          4 * Real.logb 2 (w : ℝ) + 5 * Real.logb 2 (d : ℝ) + 8) ∧
    (∀ {d ℓ : ℕ} (_ : 2 ≤ d) (_ : 1 ≤ ℓ) {lam : Fin ℓ → ℝ} (_ : ∀ i, 0 ≤ lam i) {ε : ℝ}
      (_ : (2 : ℝ) ^ (-((2 ^ ℓ : ℕ) : ℝ)) ≤ ε) (_ : ε < 1 / 3),
      FoolsPermROBP d ℓ lam 2 ε ∨ FoolsPermROBPSpectral d ℓ lam 2 ε →
      Real.logb 2 (((2 ^ ℓ : ℕ) : ℝ) * (d : ℝ) / ε) / 4 - 1 ≤ sINW d ℓ lam) ∧
    (∀ {d ℓ w : ℕ} (_ : 2 ≤ d) (_ : 1 ≤ ℓ) (_ : 1 ≤ w) (_ : w ≤ d ^ (2 ^ ℓ))
      {lam : Fin ℓ → ℝ} (_ : ∀ i, 0 ≤ lam i),
      FoolsPermROBP d ℓ lam w (1 / 3) →
      Real.logb 2 (w : ℝ) / 2 - 1 ≤ sINW d ℓ lam) :=
  ⟨fun {_ _} hd {_} hε0 hε1 {_} hlam0 htℓ hf => hpv24_theorem3_1 hd hε0 hε1 hlam0 htℓ hf,
   fun {_ _} hℓ hd {_} hlam0 hf => hpv24_theorem4_9 hℓ hd hlam0 hf,
   fun {_ _} hℓ hw {_} hlam0 hf => hpv24_theorem4_12 hℓ hw hlam0 hf,
   fun {_ _ _} hd hℓ hw0 hw1 {_} hlam0 hh => hpv24_theorem5_2 hd hℓ hw0 hw1 hlam0 hh,
   fun {_} hℓ {_} hlam0 hh => hpv24_theorem_A1 hℓ hlam0 hh,
   fun {_ _ _} hd hw {_} hε0 hε1 => hpv24_corollary_B2 hd hw hε0 hε1,
   fun {_ _} hd hℓ {_} hlam0 {_} hlo hhi hf => hpv24_prop_C1 hd hℓ hlam0 hlo hhi hf,
   fun {_ _ _} hd hℓ hw1 hhi {_} hlam0 hf => hpv24_prop_C2 hd hℓ hw1 hhi hlam0 hf⟩

/-! ## Section 2: Live Space-Bounded Upper-Bound & PRG Comparison Bridges -/

/-- **Live Space-Bounded Upper-Bound Contrast Bridge (`INW '94` × `BRRY '14` × `KNP '11` ×
`CHHL '19` × `LPV '22` × `Hoza '21` × `PV '21` × `HZ '18`):**
contrasts the negative limitations of spectral-only INW PRGs/HSGs against the repository's live
positive derandomization theorems:
1. `INW '94` classical expander/fooling/bridge pillars (`ExpanderSpacePRGINW94Atlas`);
2. `BRRY '14` (`O(log n · log log n)`) and `KNP '11` (`O(log n)` constant-width permutation)
   strictly beating `INW '94`'s `O(log² n)` (`BRRY14RegularAndKNP11PermROBPPRGCore`);
3. `CHHL '19` polarizing-walk PRG (`chhl19_polarizing_walk_prg_theorem`);
4. `LPV '22` clocked sublinear-seed unbounded-width permutation PRG (`lpv22_theorem13_unbounded_perm_prg`);
5. `Hoza '21` sub-Saks–Zhou (`DSPACE(S^{3/2}/√log S)`), `PV '21` (`Õ(log^{3/2} n)` unweighted WPRG),
   and explicit openness of `L = BPL` (`l_eq_bpl_explicitly_open`);
6. `HZ '18` optimal `O(log w)` polylog-length HSGs (`hz18_nz_optimal_polylog_hsg`). -/
theorem hpv24_upper_bound_contrast_bridges :
    (∀ C b k c e : ℕ, b ≤ C * (k + 1) → c ≤ C * (k + 1) → e ≤ C * (k + 1) →
      inwSeedBits b k c e ≤ (25 * C + 30) * (k + 1) ^ 2) ∧
    (∀ (c e : ℕ) (α : ℝ), 0 < α →
      ∃ K₀ : ℕ, ∀ k : ℕ, K₀ ≤ k → (brrySeedBits k c e : ℝ) < α * ((k + 1 : ℝ)) ^ 2) ∧
    (∀ (c e : ℕ), ∃ K₀ : ℕ, ∀ k : ℕ, K₀ ≤ k →
      knpPermSeedLen c k e < brrySeedBits k c e ∧ knpPermSeedLen c k e < inwSeedBits 1 k c e) ∧
    (∀ {n A_nat tNat invEps : ℕ}, 1 ≤ n → 1 ≤ A_nat → 1 ≤ tNat → 1 ≤ invEps →
      ∀ {f : (Fin n → Bool) → ℝ}, (∀ z, |f z| ≤ 1) →
      (∀ (ρ : Fin n → Option Bool) (k : ℕ), 1 ≤ k →
        fourierL1Level (restrictFn f ρ) k ≤ (A_nat : ℝ) * (tNat : ℝ) ^ k) →
      |distExpectR (unifDist (Fin (chhlSeedLen n A_nat tNat invEps) → Bool))
            (fun seed => f (chhlPRG n A_nat tNat invEps seed)) -
          uniformExpect f| ≤ (1 : ℝ) / (invEps : ℝ) ∧
        chhlSeedLen n A_nat tNat invEps ≤
          2 * 256 * tNat ^ 2 *
            (Nat.clog 2 (4 * n * invEps + 2) + 2) *
            (Nat.clog 2 (8 * chhlSteps n tNat invEps * n * A_nat * invEps +
              512 * n * tNat ^ 2 + 2) + 8)) ∧
    (∀ {δ : ℝ}, 0 < δ → δ < 1 / 2 →
      ∃ (num den n₀ : ℕ), 0 < num ∧ 2 * num < den ∧ 1 ≤ n₀ ∧
        CorePolyTimeFn (lpv22PrgWord num den) ∧
        BMPolyTimeFn (lpv22PrgWord num den) ∧
        binaryEntropy (1 / 2 + (499 / 1000 : ℝ) * δ) < 1 ∧
        ∀ (n : ℕ), n₀ ≤ n →
          (lpv22Thm13SeedLen num den n : ℝ) ≤
            (n : ℝ) * binaryEntropy (1 / 2 + (499 / 1000 : ℝ) * δ) +
              Real.log ((n + 1 : ℕ) : ℝ) / Real.log 2 +
              2 * Real.log ((600 * den : ℕ) : ℝ) / Real.log 2 + 2 ∧
          ∀ {W : ℕ} (B : UnorderedStatePermROBP W n),
            robpAcceptCount B.toPermROBP.prog = 1 →
            |uniformExpect (fun seed : Fin (lpv22Thm13SeedLen num den n) → Bool =>
                B.evalReal (wordToFinVec n (lpv22PrgWord num den
                  (pairWord (List.replicate n true) (List.ofFn seed))))) -
              uniformExpect B.evalReal| ≤ δ / (1 - δ) + δ / 100) ∧
    ((∀ (c c₀ C_w : ℕ) (α : ℝ), 0 < α →
        ∃ S₀ : ℕ, ∀ S : ℕ, S₀ ≤ S →
          (hoza21SpaceBound c c₀ C_w S : ℝ) < α * ((S : ℝ) * Real.sqrt (S : ℝ))) ∧
      (∀ (C : ℕ) (α : ℝ), 0 < α →
        ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
          (pv21SeedLen C n (Nat.log2 (n + 2) + 1) : ℝ) < α * ((Nat.log2 (n + 2) + 1 : ℝ)) ^ 2) ∧
      (∀ (c c₀ C_w C : ℕ), 1 ≤ c → 1 ≤ C → ∀ K : ℕ,
        (∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
          K * (Nat.log2 (n + 2) + 1) < hoza21SpaceBound c c₀ C_w (Nat.log2 (n + 2) + 1)) ∧
        (∃ N₁ : ℕ, ∀ n : ℕ, N₁ ≤ n →
          K * (Nat.log2 (n + 2) + 1) < pv21SeedLen C n (Nat.log2 (n + 2) + 1)))) ∧
    (∀ (k C_H : ℕ), 1 ≤ k →
      ∃ C S₀ : ℕ, 1 ≤ C ∧ 1 ≤ S₀ ∧ ∀ (S invEps ℓ d : ℕ) (hS : max S₀ 8 ≤ S), 1 ≤ invEps →
        ℓ ≤ C_H * (nzPRGSeedLen (2 * k) S + S + Nat.clog 2 (S ^ k)) →
        d ≤ C_H * Nat.clog 2 (S ^ k) →
        ∀ (Hit : (Fin ℓ → Bool) → (Fin d → Bool) → (Fin (nzPRGSeedLen (2 * k) S) → Bool)),
          IsHitter Hit (1 / ((S ^ k : ℕ) : ℚ) ^ 2)
            (1 / (2 * ((2 ^ S : ℕ) : ℚ) * ((S ^ k : ℕ) : ℚ))) →
          hzSeedBits ℓ d (S ^ k) (hzStepBound (S ^ k) invEps) ≤
            (C_H * (C + k + 1) + k * (C_H + 1) + 1) * S + (4 * C_H + 5) * Nat.clog 2 invEps ∧
          IsHSG (2 ^ S) (S ^ k)
            (hzBitGen
              (Nat.pow_pos (by have := le_trans (le_max_right S₀ 8) hS; omega : 0 < S))
              (hzStepBound_pos (S ^ k) invEps)
              (fun seed => takePrefixBits
                (Nat.pow_le_pow_right (by have := le_trans (le_max_right S₀ 8) hS; omega : 1 ≤ S)
                  (by omega : k ≤ 2 * k))
                (nzPRG (2 * k) S seed))
              Hit)
            (1 / (invEps : ℚ))) :=
  by refine ⟨inw94_fooling_pillar.2.1, brry14_beats_inw94_seed,
       knp11_const_width_beats_brry14_and_inw94, ?_, ?_, ?_, hz18_nz_optimal_polylog_hsg⟩
     · exact fun {_ _ _ _} hn hA ht heps {_} hf hL1 =>
         chhl19_polarizing_walk_prg_theorem hn hA ht heps hf hL1
     · exact fun {_} hδ0 hδ1 => lpv22_theorem13_unbounded_perm_prg hδ0 hδ1
     · exact ⟨hoza21_strictly_beats_saks_zhou, pv21_beats_classical_unweighted_prg_seed,
         fun c c₀ C_w C hc hC K => l_eq_bpl_explicitly_open c c₀ C_w C hc hC K⟩

/-! ## Section 3: Four Peano-Free Complexity-Barrier Bridges -/

/-- **Peano-Free Barrier Bridge 1 — Relativization & Algebrization (`AlgebrizationBarrier`):**
pairs `HPV '24`'s non-explicit optimal INW existence (`Theorem B.1`, `Corollary B.2`) and `Ω(log² n)`
width-`3` general ROBP separation (`Theorem A.1`) with Aaronson–Wigderson algebrization
(`algebrization_prevents_p_eq_np_and_p_neq_np`). -/
theorem hpv24_relativization_algebrization_bridge :
    (∀ {ℓ : ℕ}, 1024 ≤ ℓ → ∀ {lam : Fin ℓ → ℝ}, (∀ i, 0 ≤ lam i) →
      IsHSGGeneralROBP 2 ℓ lam 3 (1 - Real.exp (-((2 ^ (ℓ / 4) : ℕ) : ℝ))) →
      (ℓ : ℝ) ^ 2 / 1024 ≤ sINW 2 ℓ lam) ∧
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
  ⟨fun {_} hℓ {_} hlam0 hh => hpv24_theorem_A1 hℓ hlam0 hh,
   algebrization_prevents_p_eq_np_and_p_neq_np.1,
   algebrization_prevents_p_eq_np_and_p_neq_np.2.1⟩

/-- **Peano-Free Barrier Bridge 2 — Razborov–Rudich Natural Proofs (`NaturalProofsBarrier`):**
pairs `HPV '24` spectral-norm & reversible-backtracking lower bounds (`Theorem 4.12`, `Theorem 5.2`)
with the Razborov–Rudich natural proofs barrier (`razborov_rudich_natural_proofs_barrier`). -/
theorem hpv24_natural_proofs_bridge :
    (∀ {ℓ w : ℕ}, 64 ≤ ℓ → 2 ^ 36 ≤ w → ∀ {lam : Fin ℓ → ℝ}, (∀ j, 0 ≤ lam j) →
      FoolsPermROBPSpectral 2 ℓ lam w (1 / 3) →
      ((ℓ : ℝ) / 8) * Real.logb 2 ((min ℓ (2 * (Nat.log 2 w - 4)) : ℝ) / 32) ≤ sINW 2 ℓ lam) ∧
    (∀ {S invDenom : ℕ → ℕ} (F : PRFEnsemble S), PRFSecure F invDenom →
      ∀ P : TruthTableProperty,
        ¬ (ConstructiveProperty P ∧ LargeDensity P invDenom ∧ UsefulAgainstBitSize P S)) :=
  ⟨fun {_ _} hℓ hw {_} hlam0 hf => hpv24_theorem4_12 hℓ hw hlam0 hf,
   fun {_ _} F hSec P => razborov_rudich_natural_proofs_barrier F hSec P⟩

/-- **Peano-Free Barrier Bridge 3 — Pich Bounded-Arithmetic Witnessing (`V⁰ ⊊ VTC⁰ ⊆ VNC¹ ⊆ V¹`):**
pairs `HPV '24`'s non-explicit optimal INW existence (`Corollary B.2`) and arbitrary-PRG bounds
(`Proposition C.1`) with Pich's unconditional witnessing contrast
(`v0_vtc0_vnc1_unconditional_witnessing_contrast`). -/
theorem hpv24_pich_bounded_arithmetic_bridge :
    (∀ {d ℓ w : ℕ}, 2 ≤ d → 1 ≤ w → ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 →
      ∃ T : INWGraphTower d ℓ,
        (∀ (P : Prog w (Fin d) ℓ) (s : Fin w) (acc : Finset (Fin w)),
          |T.genAccept P s acc - uniAccept P s acc| ≤ ε) ∧
        T.seedLen ≤ 8 * Real.logb 2 (((2 ^ ℓ : ℕ) : ℝ) / ε) +
          4 * Real.logb 2 (w : ℝ) + 5 * Real.logb 2 (d : ℝ) + 8) ∧
    ((∀ L Γ Δ, Nonempty (V0CalcProof L Γ Δ) → Nonempty (VTC0Proof L Γ Δ)) ∧
     (∀ L Γ Δ, Nonempty (VTC0Proof L Γ Δ) → Nonempty (VNC1Proof L Γ Δ)) ∧
     (∀ L Γ Δ, Nonempty (VNC1Proof L Γ Δ) → Nonempty (V1Proof L Γ Δ)) ∧
     Nonempty (VTC0Proof [] [] [.bExStr 1 (.len 0) isParityPrefixForm]) ∧
     Nonempty (VTC0Proof [] [] [.s0 (.neg phpSigmaB0Form)]) ∧
     IsEmpty (V0CalcProof [] [] [.bExStr 1 (.len 0) isParityPrefixForm])) :=
  ⟨fun {_ _ _} hd hw {_} hε0 hε1 => hpv24_corollary_B2 hd hw hε0 hε1,
   v0_vtc0_vnc1_unconditional_witnessing_contrast.1⟩

/-- **Peano-Free Barrier Bridge 4 — Choice-Free Constructive Separations (`GrandBarrierSynthesis`):**
pairs `HPV '24`'s explicit error-dependence and HSG lower bounds (`Theorem 3.1`, `Theorem 5.2`)
with `unconditional_constructive_separations_choice_free`. -/
theorem hpv24_choice_free_constructive_bridge :
    (∀ {d ℓ : ℕ}, 2 ≤ d → ∀ {ε : ℝ}, 0 < ε → 3 * ε < 1 → ∀ {lam : Fin ℓ → ℝ},
      (∀ i, 0 ≤ lam i) → Nat.log 2 (Nat.floor (Real.logb 2 (1 / ε))) ≤ ℓ →
      FoolsPermROBP d ℓ lam 2 ε →
      ((ℓ - Nat.log 2 (Nat.floor (Real.logb 2 (1 / ε))) : ℕ) : ℝ) *
        Real.logb 2 (1 / ε) / 8 ≤ sINW d ℓ lam) ∧
    (∀ {n : ℕ} (f : PNP.FiniteSearch.Formula n),
      PNP.WhiteBoxTableauDiagonal.satActiveVars f = PNP.FiniteSearch.sat f) :=
  ⟨fun {_ _} hd {_} hε0 hε1 {_} hlam0 htℓ hf => hpv24_theorem3_1 hd hε0 hε1 hlam0 htℓ hf,
   unconditional_constructive_separations_choice_free.1⟩

/-- **Peano-Free Unconditional `HPV '24` INW Spectral-Limitations Atlas
(`hpv24_inw_spectral_limitations_unconditional_atlas`):**
unites without any Peano consistency hypothesis:
1. All Cold-P2 errata & structural refutation witnesses `[F-HPV24-1..7]` (`hpv24_cold_p2_errata_witnesses`);
2. Full `HPV '24` analytical suite (`Theorem 3.1`, `Theorem 4.9`, `Theorem 4.12`, `Theorem 5.2`,
   `Theorem A.1`, `Corollary B.2`, `Proposition C.1`, `Proposition C.2`);
3. Live upper-bound & PRG comparisons (`INW '94`, `BRRY '14`, `KNP '11`, `CHHL '19`, `LPV '22`,
   `Hoza '21`, `PV '21`, `HZ '18`, and `l_eq_bpl_explicitly_open`);
4. All four Peano-free complexity-barrier bridges. -/
theorem hpv24_inw_spectral_limitations_unconditional_atlas :
    (∀ {d ℓ : ℕ}, 2 ≤ d → ∀ {ε : ℝ}, 0 < ε → 3 * ε < 1 → ∀ {lam : Fin ℓ → ℝ},
      (∀ i, 0 ≤ lam i) → Nat.log 2 (Nat.floor (Real.logb 2 (1 / ε))) ≤ ℓ →
      FoolsPermROBP d ℓ lam 2 ε →
      ((ℓ - Nat.log 2 (Nat.floor (Real.logb 2 (1 / ε))) : ℕ) : ℝ) *
        Real.logb 2 (1 / ε) / 8 ≤ sINW d ℓ lam) ∧
    (∀ {ℓ w : ℕ}, 64 ≤ ℓ → 2 ^ 36 ≤ w → ∀ {lam : Fin ℓ → ℝ}, (∀ j, 0 ≤ lam j) →
      FoolsPermROBPSpectral 2 ℓ lam w (1 / 3) →
      ((ℓ : ℝ) / 8) * Real.logb 2 ((min ℓ (2 * (Nat.log 2 w - 4)) : ℝ) / 32) ≤ sINW 2 ℓ lam) ∧
    (∀ {ℓ : ℕ}, 1024 ≤ ℓ → ∀ {lam : Fin ℓ → ℝ}, (∀ i, 0 ≤ lam i) →
      IsHSGGeneralROBP 2 ℓ lam 3 (1 - Real.exp (-((2 ^ (ℓ / 4) : ℕ) : ℝ))) →
      (ℓ : ℝ) ^ 2 / 1024 ≤ sINW 2 ℓ lam) ∧
    (∀ (c c₀ C_w C : ℕ), 1 ≤ c → 1 ≤ C → ∀ K : ℕ,
      (∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
        K * (Nat.log2 (n + 2) + 1) < hoza21SpaceBound c c₀ C_w (Nat.log2 (n + 2) + 1)) ∧
      (∃ N₁ : ℕ, ∀ n : ℕ, N₁ ≤ n →
        K * (Nat.log2 (n + 2) + 1) < pv21SeedLen C n (Nat.log2 (n + 2) + 1))) ∧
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
  ⟨hpv24_choice_free_constructive_bridge.1,
   hpv24_natural_proofs_bridge.1,
   hpv24_relativization_algebrization_bridge.1,
   hpv24_upper_bound_contrast_bridges.2.2.2.2.2.1.2.2,
   hpv24_relativization_algebrization_bridge.2.2,
   hpv24_natural_proofs_bridge.2,
   hpv24_pich_bounded_arithmetic_bridge.2.2.2.2.2.2,
   hpv24_choice_free_constructive_bridge.2⟩

/-! ## Section 4: Isolated Peano Grand-Barrier Capstone & Concrete `decide` Witnesses -/

/-- **Isolated Peano-Consistency Grand-Barrier Capstone
(`hpv24_inw_spectral_limitations_peano_grand_barrier_capstone`):**
the *sole* theorem across all five `HPV '24` modules carrying
`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`, pairing the unconditional spectral
INW limitations frontier and `L = BPL` openness context with the repository's four-barrier
synthesis (`GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`). -/
theorem hpv24_inw_spectral_limitations_peano_grand_barrier_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    (∀ {d ℓ : ℕ}, 2 ≤ d → ∀ {ε : ℝ}, 0 < ε → 3 * ε < 1 → ∀ {lam : Fin ℓ → ℝ},
      (∀ i, 0 ≤ lam i) → Nat.log 2 (Nat.floor (Real.logb 2 (1 / ε))) ≤ ℓ →
      FoolsPermROBP d ℓ lam 2 ε →
      ((ℓ - Nat.log 2 (Nat.floor (Real.logb 2 (1 / ε))) : ℕ) : ℝ) *
        Real.logb 2 (1 / ε) / 8 ≤ sINW d ℓ lam) ∧
    (∀ {ℓ w : ℕ}, 64 ≤ ℓ → 2 ^ 36 ≤ w → ∀ {lam : Fin ℓ → ℝ}, (∀ j, 0 ≤ lam j) →
      FoolsPermROBPSpectral 2 ℓ lam w (1 / 3) →
      ((ℓ : ℝ) / 8) * Real.logb 2 ((min ℓ (2 * (Nat.log 2 w - 4)) : ℝ) / 32) ≤ sINW 2 ℓ lam) ∧
    (∀ {d ℓ w : ℕ}, 2 ≤ d → 1 ≤ w → ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 →
      ∃ T : INWGraphTower d ℓ,
        (∀ (P : Prog w (Fin d) ℓ) (s : Fin w) (acc : Finset (Fin w)),
          |T.genAccept P s acc - uniAccept P s acc| ≤ ε) ∧
        T.seedLen ≤ 8 * Real.logb 2 (((2 ^ ℓ : ℕ) : ℝ) / ε) +
          4 * Real.logb 2 (w : ℝ) + 5 * Real.logb 2 (d : ℝ) + 8) ∧
    (∀ {S invDenom : ℕ → ℕ} (F : PRFEnsemble S), PRFSecure F invDenom →
      ∀ P : TruthTableProperty,
        ¬ (ConstructiveProperty P ∧ LargeDensity P invDenom ∧ UsefulAgainstBitSize P S)) ∧
    (PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
        (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle) ∧
      ¬ PNP.OracleCounterexample.RelativizedQ1 ∧
      ¬ PNP.OracleCounterexample.RelativizedQ2 ∧
      ¬ PNP.OracleCounterexample.RelativizedQ3 ∧
      ¬ PNP.OracleCounterexample.RelativizedQ4) := by
  have h1 := hpv24_inw_spectral_limitations_unconditional_atlas
  have h4 := four_barrier_and_escape_route_synthesis
  exact ⟨h1.1, h1.2.1, hpv24_pich_bounded_arithmetic_bridge.1, h1.2.2.2.2.2.1,
    ⟨h4.1.1.1, h4.1.1.2.1, h4.1.1.2.2.1, h4.1.1.2.2.2.1, h4.1.1.2.2.2.2.1⟩⟩

/-- Concrete `decide` witnesses exercising `[F-HPV24-1..7]` discrete combinatorial invariants
(`petersenAdj_srg`, `cycle5Adj_srg`, `57 / 8 = 7` vs `(57 + 7) / 8 = 8`, `eight_mul_add_seventeen_le_two_pow`
at `m = 53`, and `2 ^ 6 - 2 ^ 5 = 32` overwrite gap). -/
theorem hpv24_inw_spectral_limitations_decide_witness :
    (∀ u v : Fin 10, petersenAdj u v = petersenAdj v u) ∧
    (∀ u v : Fin 5, cycle5Adj u v = cycle5Adj v u) ∧
    57 / 8 = 7 ∧
    (57 + 7) / 8 = 8 ∧
    8 * 53 + 17 ≤ 2 ^ 53 ∧
    2 ^ 6 - 2 ^ 5 = 32 ∧
    2 ^ 6 - 2 ^ 3 = 56 := by
  decide

end PNP.HPV24INWSpectralLimitationsAtlas
