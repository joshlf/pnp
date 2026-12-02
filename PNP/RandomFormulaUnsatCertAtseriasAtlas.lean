/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Tactic.Ring
import PNP.AtseriasEvenCoverAnd3XORCore
import PNP.AtseriasHighDensityRandom3SATCore
import PNP.AtseriasPolynomialRefutationThreshold
import PNP.RandomSATDensityPhaseAtlas
import PNP.RandomSATProofComplexityAtlas
import PNP.Res2BottleneckLowerBoundsAtlas
import PNP.RandomGraphIndSetResolutionAtlas

/-!
# Capstone Atlas: Sufficient Conditions for Unsatisfiability of Random Formulas (Atserias 2004)

Unifies the three-module Lean 4 mechanization of Albert Atserias (*"On Sufficient Conditions for
Unsatisfiability of Random Formulas"*, *J. ACM* **51**(2):281–311, 2004,
`doi:10.1145/972639.972645`; preliminary *LICS 2002*, pp. 325–334) with the library's neighboring
random-SAT, `Res(2)`, and random-graph atlases:

1. **Pillar 1 — Even-Cover, `2`-Projection, & Spectral Certificates
   (`PNP.AtseriasEvenCoverAnd3XORCore`, `AtseriasEvenCoverAndSpectralPillar`):**
   - `F2EvenCover`, `EvenCoverWitness`, `KCNF3XORBlockCover` -> unconditional unsatisfiability plus
     simultaneous polynomial-size compilations into `PC(𝔽₂)`, `Res(⊕)`, bounded-depth `AC⁰[2]`-Frege
     (`depth = 6`), and `TC⁰`-Frege (`PKT`, `depth ≥ 26`).
   - `TwoClauseProjWitness` -> unsatisfiability and linear-size `DAGResProof`.
   - `kcnf3_sat_polynomial_identity`, `SignedPairSpectralCert`, `MismatchCover`, and
     `PairGraphSpectralCert` -> unconditional unsatisfiability from deterministic quadratic
     Rayleigh bounds (`RayleighBound`, `ZeroSumRayleighBound`, `rayleighBound_of_gram`,
     `rayleighBound_of_frobenius_sq`).

2. **Pillar 2 — Finite Subcritical Expansion & Simultaneous Lower Bounds
   (`PNP.AtseriasHighDensityRandom3SATCore`, `PNP.AtseriasPolynomialRefutationThreshold`,
   `AtseriasSubcriticalDensityPillar`):**
   - Finite `3`-CNF unsatisfiability decay (`4 * |satKCNFs n 3 m| ≤ |KCNF n 3 m|` for
     `m ≥ 6 * n + 12`), constant-density `2 ^ (- (n / (2 * 7 ^ Δ)))`, and `k`-CNF uniform
     `2 ^ (- (n / 4))` decay.
   - Parametric sublinear boundary expansion (`2 * b < d` for `3`-CNFs) and local satisfiability
     (every `≤ R` clauses simultaneously satisfiable).
   - Simultaneous subcritical lower bounds: `DAGRes`, `TreeRes`, & `CDCL` up to `m ≤ n ^ (5/4 - ε)`,
     `DAGRes` width + `TreeRes`/`DPLL`/`BKPSDLL` size + **`SoS`/`SA` degree `Ω(n ^ Ω(ε))` all the
     way up to `m ≤ n ^ (3/2 - ε)`**, all-field `PC_F`/`PCR_F` up to `n ^ (9/8 - ε)` / `n ^ (17/16 - ε)`,
     and **unconditional `2 ^ Ω(n ^ Ω(ε))` `Res(2)`/`Res(k)`** on constant-size XOR-lifted
     subcritical random `3`-CNFs up to `m ≤ n ^ (3/2 - ε)` (alongside `benSassonTseitin` and the
     conditional ABE `Res(2)` route).

3. **Pillar 3 — Supercritical Threshold & Feige–Cook–Reckhow Bridges
   (`PNP.AtseriasPolynomialRefutationThreshold`, `AtseriasSupercriticalAndFeigePillar`):**
   - High-density `m ≥ 32 * n ^ 2 * (Nat.log2 n + 1)`: `DPLL`/`TreeRes`/`DAGRes` size `≤ 16 * n + 8`
     plus an explicit **width-`≤ 3`, linear-size (`≤ 24 * n + 11`) `DAGResProof`**.
   - BKPS Theorem 3 transition window `2 ^ (32 * n / Δ + 2) * (8 * n + 4)` for `Δ ≥ 33`.
   - Exact `SATCertificate` CNF bridge (`cnfToFormula`, `coSatWord_encodeFormula_cnf_iff`),
     `SoundCNFRefuter`, `Feige3SATHypothesis`, constructive `augmentWithBlockRefuter` compilation
     into `CookReckhowVerifier` (`O(1)` empty proof `[]`), `optimalSimulates`/`IsOptimalProofSystem`
     refuter-capture & contrapositive barrier, and `atserias_inP_sound_refuter_verifier`.

4. **Cross-Atlas Unification (`Section 2` & `Section 3`):**
   - Explicit `Res(⊕)` / `AC⁰[2]` / `PC(𝔽₂)` vs `DAGRes` / `Res(2)` separations on bounded-degree
     `3`-CNF `benSassonTseitin` and torus `grid2DTseitinCNF` (`atserias_parity_vs_resolution_res2_separation`).
   - Full four-atlas grand unification (`random_formula_unsat_cert_atserias_grand_atlas`) synthesizing
     `Atserias` with `RandomSATDensityPhaseAtlas`, `RandomGraphIndSetResolutionAtlas`, and
     `Res2BottleneckLowerBoundsAtlas`.

**Honest Scope Notes:**
- Full random-matrix `λ₂` concentration (`O(√(Δ log n))` whp at `m = Ω(n ^ (3 / 2) √log n)`) is
  not proved here; `PairGraphSpectralCert` takes `ZeroSumRayleighBound` explicitly.
- Unconditional `Res(2)` lower bounds on **raw** random `3`-CNFs remain open against ABE counting;
  the unconditional `m ≤ n ^ (3 / 2 - ε)` `Res(2)` / `Res(k)` lower bound applies to XOR-lifted
  subcritical random `3`-CNFs (`liftXorCNF`).
- BSW gives `DAGRes` exponential size up to `m ≤ n ^ (5 / 4 - ε)`, whereas `DAGRes` width,
  `TreeRes`/`DPLL`/`BKPSDLL`, `SoS`/`SA` degree, and XOR-lifted `Res(2)` reach `n ^ (3 / 2 - ε)`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.RandomFormulaUnsatCertAtseriasAtlas

open scoped Classical
open PNP.FiniteSearch
open PNP.BinaryMachine PNP.BinarySubroutineComposition PNP.BinaryBlock
open PNP.ClockedSearch PNP.FramedCallLayout
open PNP.SATCertificate hiding Word
open PNP.SATUniversalSearch
open PNP.PigeonholeTreeResolution hiding Word nodup_length_le_of_subset
open PNP.BoundedDepthFregeAndInterpolation hiding Word
open PNP.BussFregePHP
open PNP.GridTseitinBlockAndKTreeCore
open PNP.AC0FregePHPLowerBound
open PNP.AC0FregeTseitinCore
open PNP.DAGResolutionWidthSize
open PNP.HrubesPudlakRandomCNFCPLB
open PNP.BoundaryExpanderKCNFCore
open PNP.RandomKCNFExpansionConcentrationCore
open PNP.ChvatalSzemerediRandomResLB
open PNP.AlgebraicProofCore
open PNP.BenSassonImpagliazzoRandomPCRLB
open PNP.SumOfSquaresCoreAndDuality
open PNP.SheraliAdamsCore
open PNP.CDCLAssertingLearningCore (CDCLRefutation)
open PNP.RandomSATProofComplexityAtlas
open PNP.RandomSATDensityPhaseAtlas
open PNP.BKPSDenseRandomKCNFExpansionCore
open PNP.BKPSSuperlinearResolutionLB
open PNP.BKPSDPLLOrderedAverageCase
open PNP.ResKCoreAndHierarchy
open PNP.ResKSwitchingCore
open PNP.SBISmallRestrictionCore
open PNP.SBIKDNFResolutionLowerBounds
open PNP.ABERes2BottleneckCore
open PNP.ABERes2RandomAndExpanderLB
open PNP.Res2BottleneckLowerBoundsAtlas
open PNP.RandomGraphIndSetResolutionAtlas
open PNP.AC02FregeWRPBarrier hiding Word
open PNP.TC0Frege
open PNP.OptimalProofSystems
open PNP.AtseriasEvenCoverAnd3XORCore
open PNP.AtseriasHighDensityRandom3SATCore
open PNP.AtseriasPolynomialRefutationThreshold

/-! ## Section 1: Three Core Atserias Pillars -/

/-- **Pillar 1 (`AtseriasEvenCoverAndSpectralPillar`):** `𝔽₂` even covers, `k`-CNF parity covers,
`2`-projection cycles (`DAGRes`), cubic `{±1}^n` identities, Feige–Kim–Ofek mismatch covers,
deterministic Rayleigh/Gram spectral pair-graph certificates, and exact proof-system compilations
(`PC(𝔽₂)`, `Res(⊕)`, `AC⁰[2]`-Frege, `TC⁰`-Frege). -/
structure AtseriasEvenCoverAndSpectralPillar : Prop where
  evenCover_to_all_systems :
    ∀ {n m : Nat} (F : KCNF n 3 m),
      (∀ W : EvenCoverWitness F.toCNF,
        F.toCNF.Unsatisfiable ∧
        (∃ π : PCProof (ZMod 2) (F.toCNF.map (clausePoly (ZMod 2))),
          π.deg ≤ max W.width 1 ∧
          π.size ≤ (2 * (W.blockCount * 2 ^ W.width) + 1) * (W.blockCount * 4 ^ W.width) + 1) ∧
        (∃ π : ParityExtendedResProof F.toCNF, π.size ≤ 2 * W.blockCount + 3) ∧
        (∃ π : AC02BoundedProof F.toCNF 6,
          let w := W.width
          π.proof.stepCount ≤
            (2 * W.blockCount + 3) * (2 ^ w * (8 * w ^ 2 + 46 * w + 20) + 20 * n + w + 8) + 6) ∧
        (∀ d : Nat, 26 ≤ d →
          ∃ π : PKTRefutation F.toCNF d,
            let w := W.width
            let Wbig := max w (2 * n)
            let perStep := 2 ^ w * (8 * w ^ 2 + 46 * w + 20) + 20 * n + w + 8
            π.symbolSize ≤
              2 ^ 38 * 6 ^ 7 *
                (((2 * W.blockCount + 3) * perStep + 6) * (32 * Wbig + 280) + 3) ^ 15))
  twoProj_linear_dagRes :
    ∀ {n : Nat} {cnf : CNF n} (W : TwoClauseProjWitness cnf),
      cnf.Unsatisfiable ∧ ∃ π : DAGResProof cnf, π.size ≤ 3 * W.clauses.length + 16 * n + 6
  xorCover_and_mismatch_unsat :
    (∀ {n m : Nat} {F : KCNF n 3 m}, KCNF3XORBlockCover F → F.toCNF.Unsatisfiable) ∧
    (∀ {n m : Nat} {F : KCNF n 3 m}, MismatchCover F → F.toCNF.Unsatisfiable) ∧
    (∀ {n : Nat} {cnf : CNF n}, PairGraphSpectralCert cnf → cnf.Unsatisfiable)

/-- Constructive proof of `AtseriasEvenCoverAndSpectralPillar`. -/
theorem atserias_evenCover_and_spectral_pillar : AtseriasEvenCoverAndSpectralPillar where
  evenCover_to_all_systems F := (atserias_3cnf_evenCover_and_spectral_ub F).1
  twoProj_linear_dagRes W := ⟨twoClauseProjWitness_unsat W, twoClauseProjWitness_to_dagRes W⟩
  xorCover_and_mismatch_unsat :=
    ⟨fun C => kcnf3XORBlockCover_unsat C, fun C => mismatchCover_unsat C,
     fun C => pairGraphSpectralCert_unsat C⟩

/-- **Pillar 2 (`AtseriasSubcriticalDensityPillar`):** finite random `3`-CNF/`k`-CNF unsatisfiability
decay, sublinear boundary expansion, local satisfiability, `m ≤ n ^ (5 / 4 - ε)` `DAGRes`/`CDCL`
lower bounds, `m ≤ n ^ (3 / 2 - ε)` `DAGRes` width, `TreeRes`/`DPLL`, `SoS`/`SA`, all-field
`PC_F`/`PCR_F`, and XOR-lifted `Res(2)`/`Res(k)` lower bounds. -/
structure AtseriasSubcriticalDensityPillar : Prop where
  unsat_decay_3cnf :
    ∀ {n m : Nat}, 6 * n + 12 ≤ m → 4 * (satKCNFs n 3 m).card ≤ Fintype.card (KCNF n 3 m)
  unsat_decay_kcnf :
    ∀ {n k m Δ : Nat}, 3 ≤ k → 1 ≤ n → 1 ≤ Δ → n * 2 ^ k ≤ m → m ≤ Δ * n →
      (satKCNFs n k m).card * 2 ^ (n / 4) ≤ Fintype.card (KCNF n k m)
  subcritical_expansion_and_local_sat :
    ∀ {n m r b d Δ : Nat}, 1 ≤ n → 1 ≤ Δ → 6 * n + 12 ≤ m → m ≤ Δ * n →
      1 ≤ b → 1 ≤ d → 2 * b < d → 3 * r ≤ n →
      (12 * d + 1) ^ b * (expConcBase 3 * Δ) ^ d * r ^ b ≤ n ^ b →
      2 * (Finset.univ \ goodSuperlinearKCNFs n 3 m r b d).card ≤ Fintype.card (KCNF n 3 m) ∧
      (goodSuperlinearKCNFs n 3 m r b d).Nonempty ∧
      ∀ F ∈ goodSuperlinearKCNFs n 3 m r b d,
        F.toCNF.Unsatisfiable ∧
        IsFracBoundaryExpander (kcnfMatrix F) r (d - 2 * b) d ∧
        ∀ I : List (Fin m), I.Nodup → I.length ≤ r →
          ∃ a : Assignment n, ∀ i ∈ I, (F i).toClause.eval a = true
  subcritical_dagRes_5quarters :
    ∀ {n Δ p q : Nat}, 1 ≤ q → 8 ≤ Δ → 4 * p < q → Δ ^ q ≤ n ^ p →
      bkpsDAGRootThreshold 3 p q ≤ natRootFloor (6 * bkpsDAGParamB 3 p q) n →
      let b := bkpsDAGParamB 3 p q
      let d := bkpsDAGParamD q
      let g := bkpsDAGGap 3 p q
      let y := natRootFloor (6 * b) n
      let R := y ^ (3 * b + 3 * g - 2)
      (Finset.univ \ goodSuperlinearKCNFs n 3 (Δ * n) R b d).card * y ≤
        (3 * d + 1) * Fintype.card (KCNF n 3 (Δ * n)) ∧
      ∀ F ∈ goodSuperlinearKCNFs n 3 (Δ * n) R b d,
        F.toCNF.Unsatisfiable ∧
        (∀ π : DAGResProof F.toCNF, R / (4 * q) ≤ π.width ∧ 2 ^ y ≤ π.size) ∧
        (∀ t : TreeResProof F.toCNF, R / (4 * q) ≤ treeResWidth t.tree ∧ 2 ^ y ≤ t.tree.size) ∧
        (∀ π : CDCLRefutation F.toCNF, 2 ^ (y / 2) ≤ π.size)
  subcritical_width_dll_sos_sa_3halves :
    ∀ {n Δ p q : Nat}, 1 ≤ q → 8 ≤ Δ → 2 * p < q → Δ ^ q ≤ n ^ p →
      max (max (expConcBase 3 ^ bkpsWidthParamD q) (max 3 2)) (bkpsDLLRootThreshold 3 q) ≤
        natRootFloor (3 * bkpsWidthParamB 3 p q) n →
      let b := bkpsWidthParamB 3 p q
      let d := bkpsWidthParamD q
      let g := bkpsWidthGap 3 p q
      let y := natRootFloor (3 * b) n
      let R := y ^ (3 * g - 2)
      let D := ((d - 2 * b) * (R / 2)) / d - 6
      (Finset.univ \ goodSuperlinearKCNFs n 3 (Δ * n) R b d).card * y ≤
        (3 * d + 1) * Fintype.card (KCNF n 3 (Δ * n)) ∧
      ∀ F ∈ goodSuperlinearKCNFs n 3 (Δ * n) R b d,
        F.toCNF.Unsatisfiable ∧
        (∀ π : DAGResProof F.toCNF, (g * R) / (4 * q) ≤ π.width) ∧
        (∀ dp : DPLLRefutation F.toCNF, 2 ^ (y / (8 * q)) ≤ dp.tree.size) ∧
        (∀ π : SoSProof F.toCNF, D < π.degree) ∧
        (∀ d' : Nat, 2 * d' ≤ D → ∀ π : SAProof F.toCNF, d' < π.degree)
  subcritical_pc_and_resK_lifted :
    (∀ {n m r T Δ : Nat}, 1 ≤ n → 1 ≤ Δ → 6 * n + 12 ≤ m → m ≤ Δ * n →
      2 ≤ T → 3 * r ≤ n → T * (expConcBase 3 * Δ) ^ 8 * r ≤ n →
      ∀ F_cnf : KCNF n 3 m, F_cnf ∉ satKCNFs n 3 m → F_cnf ∉ badVertexExpKCNFs n 3 m r 1 8 →
        ∀ (F : Type) [Field F],
          (48 ≤ r → ∀ π : PCProof F (F_cnf.toCNF.map (clausePoly F)), r / 208 + 1 ≤ π.deg) ∧
          ∀ π : PCRProof F F_cnf.toCNF, 2 ^ ((r / 208 - 3) ^ 2 / (8 * n)) ≤ π.size) ∧
    (∀ {k n Δ p q : Nat}, 1 ≤ k → 1 ≤ q → 8 ≤ Δ → 2 * p < q → Δ ^ q ≤ n ^ p →
      max (max (expConcBase 3 ^ bkpsWidthParamD q) (max 3 2)) (bkpsDLLRootThreshold 3 q) ≤
        natRootFloor (3 * bkpsWidthParamB 3 p q) n →
      (let b := bkpsWidthParamB 3 p q
       let E := k * k + 1
       let K := 3 * b * E + 2
       let R_sbi := natRootFloor E (natRootFloor (3 * b) n)
       2 ^ (3 * b) * (K + 1) < R_sbi ^ 2 ∧
       (3 * (K + 1) + 1) * (4 * q) ≤ R_sbi ∧
       (24 * q * sbiLiftConst k + 1) * (4 * q) ≤ R_sbi) →
      let b := bkpsWidthParamB 3 p q
      let d := bkpsWidthParamD q
      let g := bkpsWidthGap 3 p q
      let y := natRootFloor (3 * b) n
      let R := y ^ (3 * g - 2)
      let E := k * k + 1
      let K := 3 * b * E + 2
      let R_sbi := natRootFloor E y
      let s := R_sbi / (24 * q * sbiLiftConst k + 1)
      ∀ F ∈ goodSuperlinearKCNFs n 3 (Δ * n) R b d,
        1 ≤ s ∧ ∀ π : ResKProof k (liftXorCNF F.toCNF K), 2 ^ (s - 1) < π.symbolSize)

/-- Constructive proof of `AtseriasSubcriticalDensityPillar`. -/
theorem atserias_subcritical_density_pillar : AtseriasSubcriticalDensityPillar where
  unsat_decay_3cnf hm := atserias_3cnf_unsat_ratio_decay hm
  unsat_decay_kcnf hk hn hΔ hm_lo hm_hi :=
    atserias_kcnf_unsat_quarter_decay hk hn hΔ hm_lo hm_hi
  subcritical_expansion_and_local_sat hn hΔ hm_lo hm_hi hb1 hd1 h2b hkr hcond := by
    have hex := atserias_high_density_expansion_existence hn hΔ hm_lo hm_hi hb1 hd1 h2b hkr hcond
    refine ⟨by convert hex.2.1, hex.2.2.1, fun F hF => ?_⟩
    have hspec := hex.2.2.2 F hF
    refine ⟨hspec.1, hspec.2, fun I hnd hlen => ?_⟩
    exact (atserias_subcritical_no_small_unsat_core (k := 3) (by decide) hd1
      (by simpa using h2b) hF I hnd hlen).1
  subcritical_dagRes_5quarters hq hΔ8 hpq hpoly hy := by
    intro b d g y R
    have h := atserias_subcritical_dagRes_5quarters_lb hq hΔ8 hpq hpoly hy
    exact ⟨by convert h.1, h.2⟩
  subcritical_width_dll_sos_sa_3halves hq hΔ8 hpq hpoly hy := by
    obtain ⟨hbad, hw, _⟩ := atserias_subcritical_width_and_dll_3halves_lb hq hΔ8 hpq hpoly hy
    obtain ⟨_, hsos⟩ := atserias_subcritical_sos_sa_3halves_lb hq hΔ8 hpq hpoly hy
    refine ⟨by convert hbad, fun F hF => ?_⟩
    obtain ⟨hunsat, _, hdag_w, _, hdp_sz, _⟩ := hw F hF
    obtain ⟨_, _, hdeg_sos, _, hdeg_sa⟩ := hsos F hF
    exact ⟨hunsat, hdag_w, hdp_sz, hdeg_sos, fun d' hd' => (hdeg_sa d' hd').2.1⟩
  subcritical_pc_and_resK_lifted := by
    refine ⟨fun hn hΔ hm_lo hm_hi hT hkr hr_cond F_cnf hnsat hnbad F _ => ?_,
      fun hk hq hΔ8 hpq hpoly hy hlift => ?_⟩
    · have hpc := ((atserias_subcritical_pc_deg_size_lb.1 hn hΔ hm_lo hm_hi hT hkr hr_cond).2.2
        F_cnf hnsat hnbad).2.2 F
      exact ⟨fun h48 => (hpc.1 h48).1, hpc.2⟩
    · exact (atserias_subcritical_res2_and_resK_lifted_lb hk hq hΔ8 hpq hpoly hy hlift).1

/-- **Pillar 3 (`AtseriasSupercriticalAndFeigePillar`):** high-density width-`≤ 3` / linear-size
`DAGRes` refutations, BKPS Theorem 3 transition upper bounds, Cook–Reckhow compilation of sound
block refuters and `InP` refuters, and optimality / Feige proof-size barriers. -/
structure AtseriasSupercriticalAndFeigePillar : Prop where
  high_density_width3_ub :
    ∀ {n m : Nat} (hn : 1 ≤ n) (_hm : 32 * n ^ 2 * (Nat.log2 n + 1) ≤ m),
      2 ^ ((Nat.log2 n + 1) * n) * (badHighDensityKCNFs n 3 m (by omega) (by omega)).card ≤
        Fintype.card (KCNF n 3 m) ∧
      ∀ F : KCNF n 3 m, F ∉ badHighDensityKCNFs n 3 m (by omega) (by omega) →
        F.toCNF.Unsatisfiable ∧
        (∃ d : DPLLRefutation F.toCNF, d.tree.size ≤ 16 * n + 8) ∧
        (∃ π : DAGResProof F.toCNF, π.size ≤ 24 * n + 11 ∧ π.width ≤ 3)
  transition_dpll_ub :
    ∀ {n Δ : Nat}, 33 ≤ n → 33 ≤ Δ →
      let B := 32 * n / Δ + 1
      2 ^ n * (badPrefixBKCNFs n 3 (Δ * n) (by omega) B).card ≤ Fintype.card (KCNF n 3 (Δ * n)) ∧
      ∀ F : KCNF n 3 (Δ * n), F ∉ badPrefixBKCNFs n 3 (Δ * n) (by omega) B →
        F.toCNF.Unsatisfiable ∧
        (∃ dp : DPLLRefutation F.toCNF, dp.tree.size ≤ 2 ^ B * (8 * n + 4))
  cnf_codec_equiv :
    ∀ {n : Nat} (F : CNF n),
      coSatWord (encodeFormula (cnfToFormula F)) = true ↔ F.Unsatisfiable
  blockRefuter_optimal_bridge :
    ∀ {U : CookReckhowVerifier} (R : ClockedBlockRefuter),
      optimalSimulates U (augmentWithBlockRefuter R truthTableVerifier) →
      ∃ c k : Nat, ∀ x : Word, R.refutes x = true →
        ∃ π : Word, π.length ≤ c * (x.length + 1) ^ k ∧ U.accepts x π = true
  optimal_proof_lb_rules_out_refuter :
    ∀ {U : CookReckhowVerifier}, IsOptimalProofSystem U → ∀ R : ClockedBlockRefuter,
      ∃ c k : Nat, ∀ {n m : Nat},
        let bad : Finset (KCNF n 3 m) := (Finset.univ : Finset (KCNF n 3 m)).filter fun F =>
          ∀ π : Word, U.accepts (encodeFormula (cnfToFormula F.toCNF)) π = true →
            c * ((encodeFormula (cnfToFormula F.toCNF)).length + 1) ^ k < π.length
        Fintype.card (KCNF n 3 m) < 2 * bad.card →
        2 * ((Finset.univ : Finset (KCNF n 3 m)).filter fun F =>
          R.refutes (encodeFormula (cnfToFormula F.toCNF))).card <
          Fintype.card (KCNF n 3 m)
  inP_refuter_verifier_bridge :
    ∀ {refutes : Word → Bool}, SATCertificate.InP refutes →
      (∀ x : Word, refutes x = true → coSatWord x = true) →
      ∃ (prog : Program) (c k : Nat),
        (∀ x pf : Word,
          evaluate prog (pairProof x pf) (c * ((pairProof x pf).length + 1) ^ k) = some true →
            coSatWord x = true) ∧
        (∀ x : Word, refutes x = true →
          evaluate prog (pairProof x []) (c * ((pairProof x []).length + 1) ^ k) = some true)

/-- Constructive proof of `AtseriasSupercriticalAndFeigePillar`. -/
theorem atserias_supercritical_and_feige_pillar : AtseriasSupercriticalAndFeigePillar where
  high_density_width3_ub hn hm := by
    obtain ⟨hbad, hgood⟩ := atserias_high_density_width3_dagRes_ub hn hm
    refine ⟨hbad, fun F hF => ?_⟩
    obtain ⟨hunsat, hd, _, _, hdagw⟩ := hgood F hF
    exact ⟨hunsat, hd, hdagw⟩
  transition_dpll_ub hn hΔ := by
    obtain ⟨_, hbad, hgood⟩ := atserias_supercritical_transition_dpll_ub hn hΔ
    exact ⟨hbad, fun F hF => ⟨(hgood F hF).1, (hgood F hF).2.1⟩⟩
  cnf_codec_equiv F := coSatWord_encodeFormula_cnf_iff F
  blockRefuter_optimal_bridge R hsim := atserias_optimal_proofSystem_captures_refuter R hsim
  optimal_proof_lb_rules_out_refuter hOpt R := atserias_proof_lb_rules_out_refuters hOpt R
  inP_refuter_verifier_bridge hinP hsound := by
    obtain ⟨prog, c, k, _, h1, h2⟩ := atserias_inP_sound_refuter_verifier hinP hsound
    exact ⟨prog, c, k, h1, h2⟩

/-! ## Section 2: Concrete Parity vs. Resolution & `Res(2)` Separations -/

/-- **Explicit Parity / Even-Cover vs. Resolution & `Res(2)` Separation Package
(`atserias_parity_vs_resolution_res2_separation`):**
combines Module 1's even-cover compilations with explicit bounded-degree `3`-CNF and torus
`Res(2)` lower bounds:
1. `benSassonTseitin n`: `3`-CNF family admitting polynomial `𝔽₂`-Nullstellensatz and depth-`6`
   `AC⁰[2]`-Frege refutations while requiring `2 ^ (⌊n ^ (1 / 5 ^ 6)⌋ / 8)` `Res(2)` size;
2. `grid2DTseitinCNF N hN`: `4`-CNF torus family admitting linear `≤ 2 * N ^ 2 + 1` `Res(⊕)`
   refutations while forcing `N / 9` `DAGRes` width and `2 ^ Ω(((N - 3) / 3) ^ (1 / 5 ^ 7))`
   `Res(2)` size;
3. Every `3`-CNF `F` carrying an `EvenCoverWitness F.toCNF` compiles polynomially (in
   `W.blockCount` and `2 ^ W.width`) into `PC(𝔽₂)`, `Res(⊕)`, `AC⁰[2]`-Frege, and `TC⁰`-Frege. -/
theorem atserias_parity_vs_resolution_res2_separation :
    (∃ N₁ : Nat, ∀ n : Nat, N₁ ≤ n →
      (benSassonTseitin n).Unsatisfiable ∧ (∀ c ∈ benSassonTseitin n, c.length ≤ 3) ∧
      (∀ π : Res2Proof (benSassonTseitin n), 2 ^ (natRoot bsRootExp n / 8) ≤ π.symbolSize) ∧
      (∃ π : AlgNSRefutation (ZMod 2) ((benSassonTseitin n).map (clausePoly (ZMod 2))),
        π.size ≤ 1025 * (n + 2) ^ 2) ∧
      (∃ π : AC02BoundedProof (benSassonTseitin n) 6,
        π.proof.stepCount ≤ 2 ^ 14 * (n + 2) ^ 4)) ∧
    (∀ (N : Nat) (hN : 2 ≤ N),
      cnfWidth (grid2DTseitinCNF N hN) ≤ 4 ∧
      (∀ δ : DAGResProof (grid2DTseitinCNF N hN), N / 9 ≤ δ.width) ∧
      (torusThreshold ≤ (N - 3) / 3 → ∀ π : Res2Proof (grid2DTseitinCNF N hN),
        2 ^ natRoot torusRootExp ((N - 3) / 3) ≤
          1585 * (200 * (π.symbolSize + cnfSize (grid2DTseitinCNF N hN) + 2) ^ 4)) ∧
      (∃ π : ParityExtendedResProof (grid2DTseitinCNF N hN), π.size ≤ 2 * (N * N) + 1)) ∧
    (∀ {n m : Nat} (F : KCNF n 3 m) (W : EvenCoverWitness F.toCNF),
      F.toCNF.Unsatisfiable ∧
      (∃ π : PCProof (ZMod 2) (F.toCNF.map (clausePoly (ZMod 2))), π.deg ≤ max W.width 1) ∧
      (∃ π : ParityExtendedResProof F.toCNF, π.size ≤ 2 * W.blockCount + 3) ∧
      (∃ π : AC02BoundedProof F.toCNF 6,
        let w := W.width
        π.proof.stepCount ≤
          (2 * W.blockCount + 3) * (2 ^ w * (8 * w ^ 2 + 46 * w + 20) + 20 * n + w + 8) + 6)) := by
  refine ⟨?_, ?_, fun F W => ?_⟩
  · obtain ⟨N₁, hN₁, hlb⟩ := res2_benSasson_tseitin_exp_lb
    have hpos : 1 ≤ N₁ := Nat.le_trans (Nat.one_le_pow _ _ (by decide)) hN₁
    refine ⟨N₁, fun n hn => ?_⟩
    have hn1 : 1 ≤ n := Nat.le_trans hpos hn
    obtain ⟨hns, hac⟩ := benSasson_parity_upper_bounds n hn1
    obtain ⟨πac, hsteps, _⟩ := hac
    exact ⟨benSassonTseitin_unsat hn1, benSassonTseitin_width_le n, hlb n hn, hns, ⟨πac, hsteps⟩⟩
  · intro N hN
    obtain ⟨hw, _, hdag, hres2, hxor⟩ := res2_torus_tseitin_lb N hN
    exact ⟨hw, hdag, hres2, hxor⟩
  · obtain ⟨hu, ⟨πpc, hdeg, _⟩, hxor, hac, _⟩ :=
      (atserias_3cnf_evenCover_and_spectral_ub F).1 W
    exact ⟨hu, ⟨πpc, hdeg⟩, hxor, hac⟩

/-! ## Section 3: Grand Unified Random-Formula Atlas Synthesis -/

/-- **Grand Unified Atserias & Library Random-Formula Atlas Package
(`RandomFormulaUnsatCertAtseriasAtlasPackage`):**
single structure combining all three Atserias pillars with `RandomSATDensityPhaseDiagramPackage`,
`BIS07RandomGraphIndSetResolutionAtlas`, and the `Res(2)` proof-complexity position summary. -/
structure RandomFormulaUnsatCertAtseriasAtlasPackage : Prop where
  evenCoverSpectral : AtseriasEvenCoverAndSpectralPillar
  subcriticalDensity : AtseriasSubcriticalDensityPillar
  supercriticalFeige : AtseriasSupercriticalAndFeigePillar
  densityPhaseDiagram : RandomSATDensityPhaseDiagramPackage
  bis07RandomGraphAtlas : BIS07RandomGraphIndSetResolutionAtlas
  res2HierarchyAndSim :
    PSimulates res2System dagResSystem ∧
    (PSimulates res2System (resKSystem 1) ∧ ¬ PSimulates (resKSystem 1) res2System) ∧
    (PSimulates (resKSystem 3) res2System ∧ ¬ PSimulates res2System (resKSystem 3)) ∧
    ¬ PSimulates res2System cuttingPlanesSystem

/-- **Grand Capstone Theorem (`random_formula_unsat_cert_atserias_grand_atlas`):**
unifies the complete four-module Atserias (2004) mechanization with `RandomSATDensityPhaseAtlas`,
`RandomSATProofComplexityAtlas`, `Res2BottleneckLowerBoundsAtlas`, and
`RandomGraphIndSetResolutionAtlas` using only Lean's standard three axioms (`propext`,
`Classical.choice`, `Quot.sound`). -/
theorem random_formula_unsat_cert_atserias_grand_atlas :
    RandomFormulaUnsatCertAtseriasAtlasPackage where
  evenCoverSpectral := atserias_evenCover_and_spectral_pillar
  subcriticalDensity := atserias_subcritical_density_pillar
  supercriticalFeige := atserias_supercritical_and_feige_pillar
  densityPhaseDiagram := random_sat_density_phase_diagram_atlas
  bis07RandomGraphAtlas := bis07_random_graph_indset_resolution_atlas
  res2HierarchyAndSim :=
    ⟨res2_position_pillar.1,
     res2_position_pillar.2.1,
     res2_position_pillar.2.2.1,
     res2_pigeonhole_pillar.2.1⟩

end PNP.RandomFormulaUnsatCertAtseriasAtlas
