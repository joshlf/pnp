/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.GPV08DiscreteGaussianTrapdoorCore
import PNP.Peikert09ClassicalGapSVPToLWECore
import PNP.BLPRS13ModulusSwitchBinaryLWETheorem
import PNP.BogdanovTrevisanBlackBoxBarrier
import PNP.BlackBoxCryptoSeparationsAtlas
import PNP.ImpagliazzoFiveWorldsCore
import PNP.HiraharaNonBlackBoxGapKt
import PNP.QuantumKikuchiPauliNCSosCore
import PNP.PichVTC0AndVNC1Unprovability
import PNP.NaturalProofsBarrier
import PNP.GrandBarrierSynthesis

/-!
# Classical `LWE` Worst-to-Average-Case Reductions Unified Atlas (`GPV08`, `Peikert09`, `BLPRS13`)

Bridges the classical worst-to-average-case `LWE` stack (`PNP.GPV08DiscreteGaussianTrapdoorCore`,
`PNP.Peikert09ClassicalGapSVPToLWECore`, `PNP.BLPRS13ModulusSwitchBinaryLWETheorem`) with the
eight live repository barrier, cryptography, meta-complexity, and proof-complexity anchors
with zero direct `Mathlib` imports:

1. **Evading `PNP.BogdanovTrevisanBlackBoxBarrier` (`lwe_evades_bogdanov_trevisan_bridge`):**
   Contrasts `bogdanov_trevisan_bb_implies_coNP_poly` and
   `satWord_no_bb_worst_to_avg_unless_np_in_coNP_poly` (which rule out smooth non-adaptive
   black-box reductions from `NP`-complete languages unless `NP ⊆ coNP/poly`) with
   `GapSVP_{Õ(n/α)} → LWE_{n, p, α}`: `GapSVP` is a disjoint promise problem (`IsGapSVPYes` vs
   `IsGapSVPNo` with `γ ≥ 1`, lying in `NP ∩ coNP` / `AM ∩ coAM` for `γ ≥ √n`) rather than an
   `NP`-complete total language, and the `SampleD` + `BDD` + `BLPRS '13` reduction uses
   adaptive lattice coset rerandomization rather than a `SmoothNonAdaptiveBBReduction`.
2. **Cryptomania, Five Worlds, & `HiraharaNonBlackBoxGapKt` (`lwe_five_worlds_and_hirahara_bridge`):**
   Connects `GPV '08` / `Peikert '09` / `BLPRS '13` polynomial-modulus `LWE` public-key
   cryptography (`ExistsPKC → ExistsOWF`, landing in `Cryptomania` and excluding `Pessiland`)
   to `PNP.ImpagliazzoFiveWorldsCore`, `PNP.BlackBoxCryptoSeparationsAtlas`, and
   `PNP.HiraharaNonBlackBoxGapKt` (`pessiland_excluded_under_gapBMKt_owf_bridge`).
3. **`TC⁰`-Frege Weak Automatability & `PichVTC0AndVNC1Unprovability`
   (`lwe_tc0_frege_and_pich_unprovability_bridge`):**
   Unites `PNP.QuantumKikuchiPauliNCSosCore` (`regev_ct0_ct1_disjoint`,
   `weak_automatable_tc0Frege_breaks_lwe_indcpa`, `indcpa_advantage_implies_decision_lwe_gap`,
   `lweDisjCompiler17`), `PNP.PichVTC0AndVNC1Unprovability` (`VTC⁰` / `VNC¹` unprovability
   under `TC0PRF` / `NC1PRF`), and `PNP.NaturalProofsBarrier`.
4. **Unconditional `GrandBarrierSynthesis` Bridge (`lwe_grand_barrier_unconditional_bridge`):**
   Packages the choice-free constructive separations and seven-way `¬InP satWord` equivalence
   alongside the `GPV '08`, `Peikert '09`, and `BLPRS '13` classical `LWE` theorems.
5. **Final `Peano` Consistency Capstone (`classical_lwe_worst_to_average_peano_capstone`):**
   Isolates `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` strictly to the
   final theorem uniting all five components with `four_barrier_and_escape_route_synthesis`
   and `black_box_crypto_separations_peano_capstone`.

## References

* Gentry, Peikert, & Vaikuntanathan (2008), STOC 2008 (`doi:10.1145/1374376.1374407`).
* Peikert (2009), STOC 2009 (`doi:10.1145/1536414.1536461`).
* Brakerski, Langlois, Peikert, Regev, & Stehlé (2013), STOC 2013
  (`doi:10.1145/2488608.2488680`).
* Bogdanov & Trevisan (2006), SIAM J. Comput. 36(4) (`doi:10.1137/s0097539705446974`).
-/

set_option autoImplicit false

namespace PNP.ClassicalLWEWorstToAverageAtlas

open PNP.GPV08DiscreteGaussianTrapdoorCore
open PNP.Peikert09ClassicalGapSVPToLWECore
open PNP.BLPRS13ModulusSwitchBinaryLWETheorem
open PNP.BogdanovTrevisanBlackBoxBarrier
open PNP.BlackBoxCryptoSeparationsAtlas
open PNP.ImpagliazzoFiveWorldsCore
open PNP.HiraharaNonBlackBoxGapKt
open PNP.QuantumKikuchiPauliNCSosCore
open PNP.PichVTC0AndVNC1Unprovability
open PNP.NaturalProofsBarrier
open PNP.GrandBarrierSynthesis

/-! ## Section 1: Evading `BogdanovTrevisanBlackBoxBarrier` -/

/-- Structural witness explaining how `GapSVP → LWE` evades `BogdanovTrevisanBlackBoxBarrier`:
1. `BogdanovTrevisanBlackBoxBarrier` blocks any `SmoothNonAdaptiveBBReduction` from an `NP`
   total language (`satWord`) to an `NP` language unless `NP ⊆ coNP/poly`;
2. `GapSVP_{ζ, γ}` is a disjoint promise problem (`¬ (IsGapSVPYes ∧ IsGapSVPNo)`), and
   Peikert '09 / BLPRS '13 combine adaptive `BDD` decoding, `GPV '08` `SampleD` discrete
   Gaussian sampling (`TV ≤ 2ε`), and `Q → p` modulus switching under `ModSwitchGuards`. -/
theorem lwe_evades_bogdanov_trevisan_bridge :
    -- (1) Bogdanov–Trevisan non-adaptive black-box barrier for NP-complete total languages:
    ((∀ {L L' : PNP.ImpagliazzoFiveWorldsCore.Word → Bool} {D : PTimeSampler},
        SmoothNonAdaptiveBBReduction L L' D → InNP L' →
          InCoNPPoly L ∧ InNPPoly L) ∧
     ((∃ (L' : PNP.ImpagliazzoFiveWorldsCore.Word → Bool) (D : PTimeSampler),
        InNP L' ∧ SmoothNonAdaptiveBBReduction SATCertificate.satWord L' D) →
       InCoNPPoly SATCertificate.satWord ∧ InNPPoly SATCertificate.satWord)) ∧
    -- (2) Promise-problem disjointness + GPV08 SampleD + below-smoothing & BLPRS13 guards:
    ((∀ {n : Nat} (inst : GapSVPInstance n), ¬ (IsGapSVPYes inst ∧ IsGapSVPNo inst)) ∧
     (∀ {n : Nat}, 0 < n → ∀ (B : FullRankLatticeBasis n) {s eps : ℝ},
       0 < eps → eps ≤ 1 → gsMaxNorm B.vecs * etaFactor n eps ≤ s → ∀ t : LatticeVec n,
       totalVariationDist (sampleDPMF B s t) (discreteGaussPMF B s t) ≤ 2 * eps) ∧
     (∀ {n : Nat}, 0 < n → ∀ {q alpha d s0 : ℝ},
       0 < q → 0 < alpha → 0 < d → 0 < s0 →
       q < (Real.sqrt (n : ℝ) / alpha) * (2 : ℝ) ^ (((n : ℝ) - 1) / 2) →
       ¬ ((2 : ℝ) ^ (((n : ℝ) - 1) / 2) / d ≤ q * s0 ∧ s0 * Real.sqrt (n : ℝ) * d ≤ alpha)) ∧
     (∀ {n Q p : Nat}, 0 < Q → ∀ (a s : Fin n → ℤ) (b e k_mod : ℤ),
       b = (∑ i : Fin n, a i * s i) + e + k_mod * (Q : ℤ) →
       ModSwitchGuards n Q p s e →
       |(scaleRound p Q b : ℝ) -
         (∑ i : Fin n, (scaleRound p Q (a i) : ℝ) * (s i : ℝ)) -
         (k_mod : ℝ) * (p : ℝ)| < (p : ℝ) / 2)) :=
  ⟨⟨fun hRed hNP => bogdanov_trevisan_bb_implies_coNP_poly hRed hNP,
    satWord_no_bb_worst_to_avg_unless_np_in_coNP_poly⟩,
   ⟨gapSVP_yes_no_disjoint,
    gpv08_sampleD_tv_le,
    peikert09_subexp_q_inconsistent,
    blprs13_no_wraparound_of_guards⟩⟩

/-! ## Section 2: Cryptomania, Five Worlds, & `HiraharaNonBlackBoxGapKt` Bridge -/

/-- Bridges classical `GPV '08` trapdoor regularity + `BLPRS '13` `LWE` public-key
foundations to Impagliazzo's Five Worlds (`PNP.ImpagliazzoFiveWorldsCore`,
`PNP.BlackBoxCryptoSeparationsAtlas`) and Hirahara's non-black-box `GapBMKt`
Pessiland exclusion (`PNP.HiraharaNonBlackBoxGapKt`). -/
theorem lwe_five_worlds_and_hirahara_bridge :
    -- (1) Five Worlds partition, `ExistsPKC → ExistsOWF`, & Cryptomania placement:
    ((∀ U : PNP.RTV04.FiveWorldsUniverse,
        U.Algorithmica ∨ U.Heuristica ∨ U.Pessiland ∨ U.Minicrypt ∨ U.Cryptomania) ∧
     (PNP.ImpagliazzoFiveWorldsCore.ExistsPKC → PNP.ImpagliazzoFiveWorldsCore.ExistsOWF) ∧
     (pnpConcreteFiveWorlds.Cryptomania ↔ PNP.ImpagliazzoLevinFiveWorlds.Cryptomania)) ∧
    -- (2) Hirahara's non-black-box `GapBMKt` Pessiland exclusion:
    (∀ {solve : PNP.ImpagliazzoFiveWorldsCore.Word → PNP.ImpagliazzoFiveWorldsCore.Word},
      IsAvgPGapBMKtSolver (fun m => m / 4) (fun m => m / 2) solve →
      (∀ cNo kNo : Nat,
        WorstCaseApproxGapBMKtInBPP (fun n s => cNo * (s + PNP.UniversalMachineNKt.bitWidth n + 2) ^ kNo) →
          PNP.ImpagliazzoLevinFiveWorlds.AllDistNPInHeurBPP ∨
          PNP.ImpagliazzoFiveWorldsCore.ExistsOWF) →
      (PNP.ImpagliazzoLevinFiveWorlds.Algorithmica ∨
       PNP.ImpagliazzoLevinFiveWorlds.Heuristica ∨
       PNP.ImpagliazzoLevinFiveWorlds.Minicrypt ∨
       PNP.ImpagliazzoLevinFiveWorlds.Cryptomania)) ∧
    -- (3) GPV08 trapdoor regularity (`TV ≤ 2ε`) & BLPRS13 LHL binary-secret extraction (`≤ ε`):
    ((∀ {m n q : Nat} (T : TrapdoorMatrix m n q) {eps : ℝ}, 0 < eps →
        ∀ (M : (Fin n → ZMod q) → ℝ), (∀ u, 0 < M u) →
        (∀ u₁ u₂ : Fin n → ZMod q, (1 - 2 * eps) * M u₂ ≤ M u₁) →
        haveI : NeZero q := ⟨by have := T.hq; omega⟩
        let Z : ℝ := ∑ u : Fin n → ZMod q, M u
        let P : (Fin n → ZMod q) → ℝ := fun u => M u / Z
        let U : (Fin n → ZMod q) → ℝ := fun _ => 1 / (Fintype.card (Fin n → ZMod q) : ℝ)
        (1 / 2 : ℝ) * ∑ u : Fin n → ZMod q, |P u - U u| ≤ 2 * eps) ∧
     (∀ P : BLPRSDimExpandParams,
        (1 / 2 : ℝ) * Real.sqrt ((P.Q : ℝ) ^ P.k / (2 : ℝ) ^ P.n) ≤ P.eps)) :=
  ⟨⟨fun U => U.five_worlds_partition.1,
    PNP.ImpagliazzoFiveWorldsCore.existsPKC_implies_existsOWF,
    fiveWorlds_bridge_iff.2.2.2.2⟩,
   fun hsolve hB =>
     pessiland_excluded_implies_other_worlds
       (pessiland_excluded_under_gapBMKt_owf_bridge hsolve hB),
   ⟨gpv08_trapdoor_regularity,
    blprs13_lhl_binary_secret_bound⟩⟩

/-! ## Section 3: `TC⁰`-Frege Weak Automatability, `PichVTC0AndVNC1`, & `NaturalProofsBarrier` -/

/-- Bridges classical polynomial-modulus `LWE` (`Peikert '09` + `BLPRS '13`) with
`PNP.QuantumKikuchiPauliNCSosCore` (`TC⁰`-Frege weak automatability breaks `LWE` IND-CPA
and Decision-`LWE`), `PNP.PichVTC0AndVNC1Unprovability` (`V⁰` / `VTC⁰` / `VNC¹` barriers),
and `PNP.NaturalProofsBarrier`. -/
theorem lwe_tc0_frege_and_pich_unprovability_bridge :
    -- (1) Regev LWE disjointness, TC⁰-Frege weak-automator attack, & q=17 witness:
    ((∀ (p : LWEParams) (pk : LWEPublicKey p) (ct : LWECiphertext p),
        ¬ (InLWE0 pk ct ∧ InLWE1 pk ct)) ∧
     (∀ (p : LWEParams) (pk : LWEPublicKey p) (d S : Nat)
        (C : LWEDisjointCNFCompiler p pk d S)
        (accProb : ∀ {n : Nat}, PNP.PigeonholeTreeResolution.CNF n → Nat → ℚ),
        IsWeakAutomatorForTC0Frege d accProb →
        let D : LWECiphertext p → ℚ := fun ct => accProb (C.disjCNF ct) S
        (1 : ℚ) / 3 ≤ regevEncExpectation pk false D - regevEncExpectation pk true D ∧
        ((1 : ℚ) / 6 ≤ ratAbs (regevEncExpectation pk false D - uniformCiphertextExpectation D) ∨
         (1 : ℚ) / 6 ≤ ratAbs (regevEncExpectation pk true D - uniformCiphertextExpectation D))) ∧
     (Nonempty (LWEDisjointCNFCompiler lweParams17 lwePK17 1 300) ∧
      pktRefutationAllFour2.symbolSize ≤ 300)) ∧
    -- (2) Pich VTC⁰/VNC¹ KPT unprovability under PRFs & Razborov–Rudich natural proofs barrier:
    ((∀ {S invDenom : Nat → Nat} (F : PRFEnsemble S),
        PRFSecure F invDenom →
        ∀ P : TruthTableProperty,
          ¬ (ConstructiveProperty P ∧ LargeDensity P invDenom ∧ UsefulAgainstBitSize P S)) ∧
     (∀ {A k : Nat} {invDenom : Nat → Nat},
        PNP.Depth3TC0AndPRFFrontier.TC0Depth3PRF A k invDenom →
        ∀ {tVar mVar cVar xVar wVar : Nat},
        tVar ≠ mVar → tVar ≠ cVar → tVar ≠ xVar → tVar ≠ wVar →
        mVar ≠ cVar → mVar ≠ xVar → mVar ≠ wVar →
        cVar ≠ xVar → cVar ≠ wVar → xVar ≠ wVar →
        ∀ {nTerm pow2Term sTerm : PNP.ParisWilkieAC0FregeIndependence.NumTerm},
        nTerm.hasStrVar tVar = false → pow2Term.hasStrVar tVar = false →
        sTerm.hasStrVar tVar = false →
        nTerm.hasStrVar mVar = false → pow2Term.hasStrVar mVar = false →
        sTerm.hasStrVar mVar = false →
        nTerm.hasStrVar cVar = false → pow2Term.hasStrVar cVar = false →
        sTerm.hasStrVar cVar = false →
        nTerm.hasStrVar xVar = false → pow2Term.hasStrVar xVar = false →
        sTerm.hasStrVar xVar = false →
        nTerm.hasStrVar wVar = false → pow2Term.hasStrVar wVar = false →
        sTerm.hasStrVar wVar = false →
        ∀ (premForm : PNP.ParisWilkieAC0FregeIndependence.SigmaB0Form),
        premForm.hasStrVar cVar = false →
        ∀ (ρ : Nat → Nat → Nat) (n₀ : Nat),
        (∀ n ≥ n₀, nTerm.eval (ρ n) (fun _ => []) = n) →
        (∀ n ≥ n₀, pow2Term.eval (ρ n) (fun _ => []) = 2 ^ n) →
        (∀ n ≥ n₀,
          PNP.Depth3TC0AndPRFFrontier.tc0CompiledPolyBound A k n + 1 ≤
            sTerm.eval (ρ n) (fun _ => [])) →
        ∀ (P : PNP.ImpagliazzoFiveWorldsCore.Word → Bool),
        PNP.SecondOrderBoundedArith.InUniformTC0 P →
        LargeDensity (fun _ T => P T) invDenom →
        (∀ n ≥ n₀, ∀ T : PNP.ImpagliazzoFiveWorldsCore.Word,
          T.length = 2 ^ n → P T = true →
          PNP.ParisWilkieAC0FregeIndependence.satSigmaB0 (ρ n)
            (PNP.ParisWilkieAC0FregeIndependence.updateEnv
              (PNP.ParisWilkieAC0FregeIndependence.updateEnv (fun _ => []) tVar T)
              mVar (PNP.SecondOrderBoundedArith.pow2Table n)) premForm = true) →
        IsEmpty (PNP.VTC0AndVNC1KPTWitnessing.SecondOrderKPTProof .vtc0
          [(tVar, pow2Term), (mVar, .mul nTerm pow2Term),
           (cVar, PNP.SecondOrderBoundedArith.circuitEncLenTerm nTerm sTerm)]
          [PNP.SecondOrderBoundedArith.isPow2TableForm mVar nTerm pow2Term
             (max nTerm.maxVar (max pow2Term.maxVar sTerm.maxVar) + 1),
           premForm,
           PNP.SecondOrderBoundedArith.circuitWellFormedForm cVar nTerm sTerm
             (max (max nTerm.maxVar sTerm.maxVar)
               (PNP.VTC0AndVNC1KPTWitnessing.ttBitAtWord tVar mVar xVar nTerm pow2Term
                 (max nTerm.maxVar (max pow2Term.maxVar sTerm.maxVar) + 1)).maxVar + 1)]
          [PNP.VTC0AndVNC1KPTWitnessing.circuitLBTTBodyS2
            tVar mVar cVar xVar wVar nTerm pow2Term sTerm]))) ∧
    -- (3) Concrete LWE negative controls & binary vs small-p falsifiers:
    ((3 : ℝ) / 4 ≤ |rho1D (1 / 2) 0 - rho1D (1 / 2) (1 / 2)| ∧
     (257 : Nat) < 8 * 100 * 2 ^ 31 ∧
     (8 * 100 * 2 ^ 32 ≤ 2 ^ 42) ∧
     (let s : Fin 32 → ℤ := fun _ => 1
      let a : Fin 32 → ℤ := fun _ => 1000
      let b : ℤ := (∑ i : Fin 32, a i * s i) + 1000
      let a' : Fin 32 → ℤ := fun i => roundRatInt 257 (2 ^ 20) (a i)
      let b' : ℤ := roundRatInt 257 (2 ^ 20) b
      let e' : ℤ := b' - ∑ i : Fin 32, a' i * s i
      2 * e'.natAbs < 257 ∧ centeredModInt 257 e' = e') ∧
     (let s : Fin 32 → ℤ := fun _ => 1
      let a : Fin 32 → ℤ := fun _ => 1
      let b : ℤ := ∑ i : Fin 32, a i * s i
      let a' : Fin 32 → ℤ := fun i => roundRatInt 7 14 (a i)
      let b' : ℤ := roundRatInt 7 14 b
      let e' : ℤ := b' - ∑ i : Fin 32, a' i * s i
      7 < 2 * e'.natAbs ∧ centeredModInt 7 e' ≠ 0)) := by
  have hqk := quantum_kikuchi_pauli_ncsos_and_lwe_tc0_capstone
  have hneg := below_smoothing_distortion_witness
  have hpk := peikert09_lll_gap_concrete_witness
  have hgood := blprs13_binary_secret_good_witness
  have hsmall := blprs13_small_p_wraparound_falsifier
  exact ⟨⟨hqk.2.2.1, hqk.2.2.2.1, hqk.2.2.2.2⟩,
    ⟨razborov_rudich_natural_proofs_barrier,
     vtc0_cannot_prove_superpoly_circuit_lb_of_depth3_tc0_prf⟩,
    ⟨hneg.2.2.2.1, hpk.1, hpk.2, ⟨hgood.2.2.2.1, hgood.2.2.2.2⟩, ⟨hsmall.2.2.2.1, hsmall.2.2.2.2.2⟩⟩⟩

/-! ## Section 4: Unconditional `GrandBarrierSynthesis` Bridge -/

/-- Unites the unconditional choice-free separations and seven-way `¬ InP satWord`
equivalence (`PNP.GrandBarrierSynthesis`, `PNP.BlackBoxCryptoSeparationsAtlas`) with the
complete `GPV '08` / `Peikert '09` / `BLPRS '13` classical `LWE` stack. -/
theorem lwe_grand_barrier_unconditional_bridge :
    -- (1) Choice-free unconditional separations & 7-way `¬InP satWord` equivalence:
    (¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang ∧
     ((¬ SATCertificate.InP SATCertificate.satWord) ↔
       (¬ SATCertificate.satExists.Evalb (M := Nat) ![]))) ∧
    -- (2) `V⁰` vs `VTC⁰` vs `VNC¹` unconditional witnessing contrast:
    (Nonempty (PNP.SecondOrderBoundedArith.VTC0Proof [] []
       [.bExStr 1 (.len 0) PNP.ParisWilkieAC0FregeIndependence.isParityPrefixForm]) ∧
     IsEmpty (PNP.SecondOrderBoundedArith.V0CalcProof [] []
       [.bExStr 1 (.len 0) PNP.ParisWilkieAC0FregeIndependence.isParityPrefixForm])) ∧
    -- (3) End-to-end BLPRS '13 polynomial-modulus `GapSVP → LWE` reduction:
    (∀ {P_dim : Nat} (P09 : Peikert09ReductionParams P_dim)
      (Pdim : BLPRSDimExpandParams) (inst : GapSVPInstance P_dim)
      {r r_tail : ℝ}, 0 < r → 0 < r_tail →
      2 * r_tail < inst.gamma * inst.d →
      BDDOracle P_dim inst.basis r_tail →
      (tDual : LatticeVec P_dim) →
      ∀ {p : Nat} (a s : Fin Pdim.n → ℤ) (b e k_mod : ℤ),
      b = (∑ i : Fin Pdim.n, a i * s i) + e + k_mod * (Pdim.Q : ℤ) →
      ModSwitchGuards Pdim.n Pdim.Q p s e →
      (totalVariationDist (sampleDPMF P09.dualBasis (P09.q * P09.s0) tDual)
        (discreteGaussPMF P09.dualBasis (P09.q * P09.s0) tDual) ≤ 2 * P09.eps ∧
       (Real.sqrt (P_dim : ℝ) / P09.alpha) * (2 : ℝ) ^ ((P_dim : ℝ) / 2) ≤ P09.q) ∧
      (1 / 2 : ℝ) * Real.sqrt ((Pdim.Q : ℝ) ^ Pdim.k / (2 : ℝ) ^ Pdim.n) ≤ Pdim.eps ∧
      l1NormInt s ≤ Pdim.n ∧
      |(scaleRound p Pdim.Q b : ℝ) -
        (∑ i : Fin Pdim.n, (scaleRound p Pdim.Q (a i) : ℝ) * (s i : ℝ)) -
        (k_mod : ℝ) * (p : ℝ)| < (p : ℝ) / 2) :=
  ⟨bb_crypto_and_grand_unconditional_bridge.1,
   ⟨v0_vtc0_vnc1_unconditional_witnessing_contrast.1.2.2.2.1,
    v0_vtc0_vnc1_unconditional_witnessing_contrast.1.2.2.2.2.2⟩,
   blprs13_classical_poly_modulus_gapSVP_to_LWE⟩

/-! ## Section 5: Final `Peano` Consistency Capstone -/

/-- **Final `Peano` Consistency Capstone (`classical_lwe_worst_to_average_peano_capstone`):**
unites the `GPV '08` `SampleD` & trapdoor regularity core, `Peikert '09` classical
`GapSVP → LWE` reduction with exponential-`q` guard, `BLPRS '13` binary-secret &
modulus-switching reduction with both falsifier guards, `Bogdanov–Trevisan` evasion,
Impagliazzo's Five Worlds / `HiraharaNonBlackBoxGapKt`, `TC⁰`-Frege `LWE` hardness,
`PichVTC0AndVNC1Unprovability`, `NaturalProofsBarrier`, `BlackBoxCryptoSeparationsAtlas`,
and `GrandBarrierSynthesis`.
`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` is isolated strictly to
this single final capstone theorem. -/
theorem classical_lwe_worst_to_average_peano_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    -- (1) GPV08 SampleD closeness & below-smoothing distortion witness:
    ((∀ {n : Nat}, 0 < n → ∀ (B : FullRankLatticeBasis n) {s eps : ℝ},
        0 < eps → eps ≤ 1 → gsMaxNorm B.vecs * etaFactor n eps ≤ s → ∀ t : LatticeVec n,
        totalVariationDist (sampleDPMF B s t) (discreteGaussPMF B s t) ≤ 2 * eps) ∧
     (3 : ℝ) / 4 ≤ |rho1D (1 / 2) 0 - rho1D (1 / 2) (1 / 2)|) ∧
    -- (2) Peikert '09 exponential-q guard & BLPRS '13 binary-secret / small-p witnesses:
    (((257 : Nat) < 8 * 100 * 2 ^ 31 ∧ 8 * 100 * 2 ^ 32 ≤ 2 ^ 42) ∧
     (257 < l1NormInt (fun _ : Fin 32 => ((2 ^ 20 / 2 : Nat) : ℤ)) + 1 ∧
      centeredModInt 7 (-16) ≠ 0)) ∧
    -- (3) Bogdanov–Trevisan evasion, Five Worlds, & TC⁰-Frege LWE disjointness:
    (((∃ (L' : PNP.ImpagliazzoFiveWorldsCore.Word → Bool) (D : PTimeSampler),
        InNP L' ∧ SmoothNonAdaptiveBBReduction SATCertificate.satWord L' D) →
       InCoNPPoly SATCertificate.satWord ∧ InNPPoly SATCertificate.satWord) ∧
     (PNP.ImpagliazzoFiveWorldsCore.ExistsPKC → PNP.ImpagliazzoFiveWorldsCore.ExistsOWF) ∧
     (∀ (p : LWEParams) (pk : LWEPublicKey p) (ct : LWECiphertext p),
        ¬ (InLWE0 pk ct ∧ InLWE1 pk ct))) ∧
    -- (4) GrandBarrierSynthesis & BlackBoxCryptoSeparationsAtlas Peano capstones:
    ((¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang ∧
      ((¬ SATCertificate.InP SATCertificate.satWord) ↔
        (¬ SATCertificate.satExists.Evalb (M := Nat) ![]))) ∧
     (∀ {S invDenom : Nat → Nat} (F : PRFEnsemble S),
        PRFSecure F invDenom →
        ∀ P : TruthTableProperty,
          ¬ (ConstructiveProperty P ∧ LargeDensity P invDenom ∧ UsefulAgainstBitSize P S))) := by
  have hbt := lwe_evades_bogdanov_trevisan_bridge
  have hfw := lwe_five_worlds_and_hirahara_bridge
  have htc := lwe_tc0_frege_and_pich_unprovability_bridge
  have hgrand := four_barrier_and_escape_route_synthesis
  have hbb := black_box_crypto_separations_peano_capstone
  have hunif := blprs13_uniform_secret_wraparound_falsifier
  have hsmall := blprs13_small_p_wraparound_falsifier
  exact ⟨⟨hbt.2.2.1, htc.2.2.1⟩,
    ⟨⟨htc.2.2.2.1, htc.2.2.2.2.1⟩, ⟨hunif.1, hsmall.2.2.2.2.2⟩⟩,
    ⟨hbt.1.2, hfw.1.2.1, htc.1.1⟩,
    ⟨hbb.2.2.2.2.2, hgrand.2.1.1⟩⟩

end PNP.ClassicalLWEWorstToAverageAtlas
