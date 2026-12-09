/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.AlgebrizationBarrier
import PNP.Borodin77SpaceDepthEquivTheorem
import PNP.BRRY14RegularAndKNP11PermROBPPRGCore
import PNP.ExpanderSpacePRGINW94Atlas
import PNP.ForrelationQuantumQueryCore
import PNP.GMRTV12PseudorandomRestrictCore
import PNP.GrandBarrierSynthesis
import PNP.HeytingFPBinaryBridge
import PNP.HeytingRefutationLattice
import PNP.Hoza21SubSaksZhouAndPyneVadhan
import PNP.HozaLv25INWIncomparabilityCore
import PNP.HozaLv25SumOfINWRobustCore
import PNP.HozaLv25SumsetSmallBiasBarrier
import PNP.HPV24GeneralROBPsAndPRGLowerBounds
import PNP.HPV24INWSpectralLimitationsAtlas
import PNP.HPV24ReversibleBacktrackingAndSpectralNorm
import PNP.HPV24SpectralINWLowerBoundCore
import PNP.HPV24WidthHSGAndOptimalINWExistence
import PNP.HZ18HitterComposedHSGTheorem
import PNP.HZ18ROBPProgressSetCore
import PNP.INW94RecursiveGeneratorCore
import PNP.INW94ROBPAndNetworkFoolingTheorem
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
import PNP.WeightedPRGPseudodistCore

/-!
# Sums of INW Pseudorandom Generators: Synthesis Atlas (Hoza–Lv '25)

This synthesis atlas imports **zero** Mathlib modules directly; it unites the three core
formalization modules of William M. Hoza and Zelin Lv, *On Sums of INW Pseudorandom Generators*
(*APPROX/RANDOM '25*, `https://doi.org/10.4230/LIPIcs.APPROX/RANDOM.2025.67`, ECCC TR25-050,
`https://eccc.weizmann.ac.il/report/2025/050/`, Gold-OA CC-BY 4.0) with the repository's
space-bounded derandomization upper bounds, spectral-INW limitations, and complexity-barrier
framework:

## Architectural Map

1. **Core Formalization Across Modules 1–3 (`Section 1`):**
   - **Robust `ROEP` & `Theorem 1.7` (`PNP.HozaLv25SumOfINWRobustCore`):** standard-order read-once
     evaluation programs (`ROEP`), repaired nonnegative robust PRGs (`[0, ∞)^t` replacing open
     `(0, 1)^t` per `[F-HOZALV25-2]`), `(J + E)^{\otimes t}` Kronecker inductive step (`Lemma 3.2`
     with all Section 3 index/factor repairs `[F-HOZALV25-3]`), `Theorem 1.7`, and explicit
     `O(log² n · log w + log n · log(1 / ε))` instantiation via `cubeExpander`
     (`hozaLv25_thm1_7_explicit_seed`).
   - **Small-Sumset Noise-Codeword & Width-3 `INW^{⊕ t}` Barrier (`PNP.HozaLv25SumsetSmallBiasBarrier`):**
     Gilbert–Varshamov `Cor 2.17`, Lee–Viola `Lemma 4.2` with repaired `L1192` additive `+1` and `Λ = 1`
     noise budget (`[F-HOZALV25-3]`), `Remark 4.3` support bound, `Proposition 2.7`, `Lemma 4.4`, and
     the unconditional `Ω(log² n)` width-`3` standard-order ROBP lower bound `Theorem 1.8 / 4.5`.
   - **Spectral Incomparability `INW` vs. `INW^{⊕ t}` (`PNP.HozaLv25INWIncomparabilityCore`):**
     self-contained `[KNP11]` small-bias elimination (`inw_tower_small_bias`) and `[BV10a]`/`[Vio09]`
     character-duality `Theorem 1.9` Item 1, Hadamard inner-product expander `H*_{2^m}` (`Prop 5.1`),
     repaired `Theorem 1.9` Item 2 (`j ≥ 4`, `[F-HOZALV25-4]`), collision distinguisher `F_{m,w,ℓ}`
     (`Lemma 6.2`, `Lemma 6.3`, `Proposition 6.4`, `Lemma 6.5`), and repaired `Theorem 1.10`
     (`λ ∈ (10000 log₂ n / n, 1 / 2)` with explicit pigeonhole refutation of `λ ≥ 1000 / n`,
     `[F-HOZALV25-1]`).
2. **Space-Bounded PRG & Spectral Limitation Contrast (`Section 2`):**
   - Contrasts `INW^{⊕ t}` (`Theorem 1.7`, `Theorem 1.8`, `Theorem 1.9`, `Theorem 1.10`) directly against
     classical `INW '94` (`ExpanderSpacePRGINW94Atlas`), `HPV '24` spectral-INW lower bounds and
     non-explicit optimal `INW` existence (`HPV24INWSpectralLimitationsAtlas`), `BRRY '14`, `KNP '11`,
     `CHHL '19`, `LPV '22`, `Hoza '21`, `PV '21` (`l_eq_bpl_explicitly_open`), and `HZ '18`.
3. **Four Peano-Free Complexity-Barrier Bridges & Isolated Peano Capstone (`Sections 3–4`):**
   - Bridges unconditionally to `AlgebrizationBarrier`, `NaturalProofsBarrier`,
     `PichVTC0AndVNC1Unprovability`, and `GrandBarrierSynthesis.unconditional_constructive_separations_choice_free`
     (`.1`), followed by the **sole** theorem across all four `Hoza–Lv '25` modules carrying
     `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`
     (`hozaLv25_sums_of_inw_peano_grand_barrier_capstone`) and concrete `decide` witnesses.
-/

set_option autoImplicit false

namespace PNP.HozaLv25SumOfINWAtlas

open scoped BigOperators
open PNP.INW94SpectralExpanderCore
open PNP.INW94RecursiveGeneratorCore
open PNP.INW94ROBPAndNetworkFoolingTheorem
open PNP.ExpanderSpacePRGINW94Atlas
open PNP.BRRY14RegularAndKNP11PermROBPPRGCore
open PNP.GMRTV12PseudorandomRestrictCore (PermROBP)
open PNP.PolarizingRandomWalkCore
open PNP.ForrelationQuantumQueryCore
open PNP.RazTalAC0FourierTailCore
open PNP.NisanZuckermanExtractorCore (unifDist)
open PNP.NisanZuckermanBlockSourcePRG
open PNP.NisanZuckermanRLVsSpacePRG (nzPRGSeedLen nzPRG takePrefixBits)
open PNP.WeightedPRGPseudodistCore
open PNP.LPV22RegularROBPFirstLevelCore
open PNP.Hoza21SubSaksZhouAndPyneVadhan
open PNP.HZ18HitterComposedHSGTheorem
open PNP.HeytingRefutationLattice (pairWord)
open PNP.HeytingFPBinaryBridge
open PNP.SelfReduciblePSPACE (bstarQBF qbfOracleSatBool)
open PNP.SecondOrderBoundedArith (V0CalcProof VTC0Proof VNC1Proof V1Proof phpSigmaB0Form)
open PNP.ParisWilkieAC0FregeIndependence (isParityPrefixForm)
open PNP.AlgebrizationBarrier
open PNP.NaturalProofsBarrier
open PNP.PichVTC0AndVNC1Unprovability
open PNP.GrandBarrierSynthesis
open PNP.HPV24SpectralINWLowerBoundCore
open PNP.HPV24ReversibleBacktrackingAndSpectralNorm
open PNP.HPV24WidthHSGAndOptimalINWExistence
open PNP.HPV24GeneralROBPsAndPRGLowerBounds
open PNP.HPV24INWSpectralLimitationsAtlas
open PNP.HozaLv25SumOfINWRobustCore
open PNP.HozaLv25SumsetSmallBiasBarrier
open PNP.HozaLv25INWIncomparabilityCore

/-! ## Section 1: Audited `[F-HOZALV25-1..4]` Boundary Witnesses & Main Theorem Panorama -/

/-- **Audited Errata & Boundary Refutation Suite (`[F-HOZALV25-1..4]`):**
unites all six explicit errata and structural boundary refutations across Modules 1–3:
1. `[F-HOZALV25-2]`: open `(0, 1)^t` excludes base generator `G₀` (`λ = 0`) and `Theorem 1.7`
   weight-`1` row sum `∑_{j < k} 1 = k ∉ [0, 1]`;
2. `[F-HOZALV25-3]` Section 3: repaired `i ∈ A` product, `f_left(G(X))`, and `W · ∏_{i ∈ A} (ε_i + λ_i)`
   (vs. `A · ...`) witness;
3. `[F-HOZALV25-3]` Section 4 (`L1192` & `Λ = 1`): `⌈25 ln(1/1)⌉ = 0` and exact `+1` shift in `Lemma 4.2`;
4. `[F-HOZALV25-4]`: `j = 3` (`m_3 = 4`, `15/32 < 0.49`) and `m = 5` (`31/64 < 0.49`) fail `0.49`-nonfooling;
5. `[F-HOZALV25-1]` (`Lemma 6.3` + `Theorem 1.10`): pigeonhole impossibility of injective sums for
   `δ ≤ 2 ^ (-n)` and printed `(n = 2 ^ 30, λ = 1001 / 2 ^ 30)` vs. repaired `10000 · log₂ n / n`. -/
theorem hozalv25_errata_and_boundary_witnesses :
    (∀ (t k : ℕ), 1 ≤ t → 2 ≤ k →
      (¬ ∀ _i : Fin t, (0 : ℝ) < (0 : ℝ) ∧ (0 : ℝ) < 1) ∧
      (∀ _i : Fin t, (0 : ℝ) ≤ (0 : ℝ) ∧ (0 : ℝ) ≤ 1) ∧
      (1 : ℝ) < ∑ _j : Fin k, (1 : ℝ)) ∧
    ((∀ {w k : ℕ} (P : ROEP w (Fin 2) (k + 1)) (s : Fin w) (z _z₁ _z₂ : Word (Fin 2) k),
        P.leftHalf.eval s z = P.leftHalf.eval s z ∧
        (∀ (W eps lam : ℝ), 0 ≤ W → 0 ≤ eps → 0 ≤ lam →
          (∑ _u : Fin w, W * (eps + lam)) + W * eps ≤ W * (w + 1) * (eps + lam))) ∧
      ((2 : ℝ) * (1 / 2 + 1 / 4) = 3 / 2 ∧ (1 : ℝ) * (1 / 2 + 1 / 4) = 3 / 4 ∧
        (3 / 4 : ℝ) ≠ 3 / 2)) ∧
    (Nat.ceil (25 * Real.log (1 / (1 : ℝ))) = 0 ∧
      (∀ m : ℕ, 1 ≤ m →
        (Nat.ceil (binaryEntropy (1 / 25) * m) : ℝ) + binaryEntropy (1 / 25) * m <
          2 * binaryEntropy (1 / 25) * m + 1 ∧
        2 * binaryEntropy (1 / 25) * m + 1 < (m : ℝ) / 2 + 1)) ∧
    (((1 - (2 : ℝ) ^ (-(4 : ℝ))) / 2 = 15 / 32 ∧ (15 / 32 : ℝ) < 49 / 100 ∧
        5 * (2 : ℝ) ^ (-(4 : ℝ) / 2) = 5 / 4 ∧ (1 : ℝ) < 5 / 4) ∧
      ((1 - (2 : ℝ) ^ (-(5 : ℝ))) / 2 = 31 / 64 ∧ (31 / 64 : ℝ) < 49 / 100) ∧
      ((49 : ℝ) / 100 < (1 - (2 : ℝ) ^ (-(6 : ℝ))) / 2 ∧
        5 * (2 : ℝ) ^ (-(7 : ℝ) / 2) < (2 : ℝ) ^ (-(7 : ℝ) / 8))) ∧
    ((∀ {n s t : ℕ}, 1 ≤ n → 1 ≤ t → ∀ {δ : ℝ}, 0 < δ → δ ≤ (2 : ℝ) ^ (-(n : ℝ)) →
        2 * Real.logb 2 (1 / δ) + Real.logb 2 (n : ℝ) < (s : ℝ) →
        ∀ G : Fin t → Cube s → Cube n,
          ¬ Function.Injective (fun x : Fin t → Cube s => ∑ i : Fin t, G i (x i))) ∧
      (let n : ℕ := 2 ^ 30
       let lam : ℝ := 1001 / (n : ℝ)
       let k_ℓ : ℕ := 25
       let m : ℕ := n / (2 * 2 ^ k_ℓ)
       (1000 / (n : ℝ) < lam ∧ lam < 1 / 2) ∧
       (19 / lam ≤ ((2 ^ k_ℓ : ℕ) : ℝ) ∧ ((2 ^ k_ℓ : ℕ) : ℝ) ≤ 38 / lam) ∧
       (m / 2 = 8 ∧ lam ≤ (2 : ℝ) ^ (-((m / 2 : ℕ) : ℝ))) ∧
       (∀ (s t : ℕ), 1 ≤ t →
         2 * Real.logb 2 (1 / lam) + Real.logb 2 ((m / 2 : ℕ) : ℝ) < (s : ℝ) →
         ∀ G : Fin t → Cube s → Cube (m / 2),
           ¬ Function.Injective (fun x : Fin t → Cube s => ∑ i : Fin t, G i (x i))) ∧
       (10000 * (30 : ℝ) / ((2 ^ 30 : ℕ) : ℝ) < (1 : ℝ) / (2 ^ 10 : ℕ) ∧
         (1 : ℝ) / ((2 ^ 10 : ℕ) : ℝ) < 1 / 2))) :=
  ⟨hozalv25_f2_domain_refutation,
   hozalv25_f3_section3_witnesses,
   hozalv25_f3_l1192_and_lambda1_witness,
   hozalv25_f4_j3_m5_refutations,
   ⟨fun {_ _ _} hn ht {_} hδ0 hδt hs G => hozalv25_f1_lemma6_3_pigeonhole_refutation hn ht hδ0 hδt hs G,
    hozalv25_f1_thm1_10_pigeonhole_refutation⟩⟩

/-- **Unified `Hoza–Lv '25` Main Theorem Panorama (`hozaLv25_main_theorem_panorama`):**
packages all four headline theorems (`Theorem 1.7`, `Theorem 1.8`, `Theorem 1.9`, and repaired
`Theorem 1.10`) together with their explicit instantiation and structural building blocks
(`Lemma 4.2`, `Proposition 2.7`, `Lemma 4.4`, `inw_tower_small_bias`, `prop5_1_hadamard_expander`,
`Lemma 6.2`, `Lemma 6.3`, `Proposition 6.4`, and `Lemma 6.5`):
1. `hozaLv25_thm1_7` & `hozaLv25_thm1_7_explicit_seed`: `INW^{⊕ t}` fooling of `ROEP`/`ROBP`
   with explicit `O(log² n · log w + log n · log(1 / ε))` seed length;
2. `hozaLv25_lemma4_2` & `hozaLv25_thm1_8`: `Ω(log² n)` unconditional width-`3` ROBP seed lower bound;
3. `hozaLv25_thm1_9`: quadratic `𝔽₂`-polynomial separation (`INW^{⊕ 2}` fools vs. `Ω(n)` for `INW`);
4. `hozaLv25_thm1_10`: collision-avoidance separation (`INW^{⊕ t}(λ)` fails on `F_{m,w,ℓ}` while
   every `INW(λ² / 200000)` fools `F_{m,w,ℓ}` within `0.01`). -/
theorem hozaLv25_main_theorem_panorama :
    (∀ {t k w : ℕ} (T : Fin t → INWGraphTower 2 k) {Λ : Fin t → Fin k → ℝ},
      (∀ i : Fin t, SatisfiesConstraint (T i) (Λ i)) →
      ∀ (P : ROEP w (Fin 2) k) (s : Fin w),
        |P.genExpect (inwXorGen T) s - P.uniExpect s| ≤
          ((w + 1 : ℝ) ^ k) * ∏ i : Fin t, ∑ j : Fin k, Λ i j ∧
        ((w + 1 : ℝ) ^ k) = ((2 ^ k : ℕ) : ℝ) ^ Real.logb 2 (w + 1 : ℝ)) ∧
    (∀ k w e : ℕ, 2 ≤ k → 1 ≤ e →
      ∃ (t : ℕ) (T : Fin t → INWGraphTower 2 k) (S : ℕ),
        inwXorSeedCard T = 2 ^ S ∧
        S ≤ 126 * (k ^ 2 * (Nat.clog 2 (w + 1) + 1) + k * e) ∧
        ∀ (P : ROEP w (Fin 2) k) (s : Fin w),
          |P.genExpect (inwXorGen T) s - P.uniExpect s| ≤ 1 / 2 ^ e) ∧
    (∀ {m t : ℕ}, 25 ≤ m → ∀ eps : Fin t → ℝ, (∀ i, 0 < eps i) → (∀ i, eps i ≤ 1) →
      (∑ i : Fin t, Nat.ceil (25 * Real.log (1 / eps i))) ≤ m / 25 →
      ∃ (L : Fin t → Type) (_ : ∀ i, Fintype (L i)) (_ : ∀ i, Nonempty (L i))
        (SB : ∀ i : Fin t, L i → Cube m) (Supp : Fin t → Finset (Cube m)),
        (∀ i l, SB i l ∈ Supp i) ∧
        (∀ i, ∀ a : Cube m, a ≠ 0 → |bias (SB i) a| ≤ eps i) ∧
        ((finCubeSumset Supp).card : ℝ) < 2 * (2 : ℝ) ^ ((m : ℝ) / 2)) ∧
    (∀ {ℓ t : ℕ}, 4096 ≤ ℓ → ∀ {Λ : Fin t → Fin ℓ → ℝ}, (∀ i j, Λ i j ≤ 1) →
      INWXorFoolsROBP t ℓ 3 Λ (99 / 100) →
      ∀ (T : Fin t → INWGraphTower 2 ℓ), (∀ i : Fin t, SatisfiesConstraint (T i) (Λ i)) →
      (ℓ : ℝ) ^ 2 / 160000 ≤ inwXorSeedLen T) ∧
    (∀ {ℓ : ℕ}, 5 ≤ ℓ →
      (∀ (T : Fin 2 → INWGraphTower 2 ℓ) {lam : ℝ}, 0 ≤ lam → lam < 1 / 2 →
        (∀ i : Fin 2, SatisfiesConstraint (T i) (fun _ : Fin ℓ => lam)) →
        ∀ (q : QuadPoly (2 ^ ℓ)),
          |avg (fun z : ∀ i : Fin 2, Seed (Fin 2) (extLab ℓ (T i).deg) ℓ =>
              if q.eval (wordToCube (inwXorGen T z)) = 0 then (0 : ℝ) else 1) -
            avg (fun u : Cube (2 ^ ℓ) => if q.eval u = 0 then (0 : ℝ) else 1)| ≤
              2 * Real.sqrt (lam / (1 - lam))) ∧
      (∀ {lam : Fin ℓ → ℝ}, (∀ j, 0 ≤ lam j) →
        (∀ (T : INWGraphTower 2 ℓ), SatisfiesConstraint T lam →
          ∀ (q : QuadPoly (2 ^ ℓ)),
            |avg (fun z : Seed (Fin 2) (extLab ℓ T.deg) ℓ =>
                if q.eval (wordToCube (T.gen z)) = 0 then (0 : ℝ) else 1) -
              avg (fun u : Cube (2 ^ ℓ) => if q.eval u = 0 then (0 : ℝ) else 1)| ≤ 49 / 100) →
        (∀ r : Fin ℓ, 3 ≤ r.1 →
          lam r < 5 * (2 : ℝ) ^ (-((2 ^ r.1 : ℕ) : ℝ) / 2) ∧
            5 * (2 : ℝ) ^ (-((2 ^ r.1 : ℕ) : ℝ) / 2) < (2 : ℝ) ^ (-((2 ^ r.1 : ℕ) : ℝ) / 8)) ∧
        (∀ T : INWGraphTower 2 ℓ, SatisfiesConstraint T lam →
          ((2 ^ ℓ : ℕ) : ℝ) / 16 + 1 ≤ T.seedLen))) ∧
    (∀ {e_n : ℕ}, 20 ≤ e_n → ∀ {lam : ℝ},
      10000 * (e_n : ℝ) / ((2 ^ e_n : ℕ) : ℝ) < lam → lam < 1 / 2 →
      let c : ℝ := 1 / 200000
      let lam' : ℝ := c * lam ^ 2
      ∃ (k_m k_ℓ q t : ℕ) (he_eq : k_m + 1 + k_ℓ = e_n),
        let m : ℕ := 2 ^ k_m
        let ℓ : ℕ := 2 ^ k_ℓ
        let w : ℕ := 2 ^ q
        3 ≤ k_m ∧ 1 ≤ t ∧ 1 ≤ q ∧ 2 / lam ≤ (w : ℝ) ∧ (w : ℝ) ≤ 4 / lam ∧
        ∃ (T : Fin t → INWGraphTower 2 e_n) (h : Cube m → Fin w),
          (∀ i : Fin t, SatisfiesConstraint (T i) (fun _ => lam)) ∧
          (∀ z : ∀ i : Fin t, Seed (Fin 2) (extLab e_n (T i).deg) e_n,
            fFmwl h (wordToPairs k_m k_ℓ (cast (congrArg (Word (Fin 2)) he_eq.symm)
              (inwXorGen T z))) = 1) ∧
          (∀ T' : INWGraphTower 2 e_n, SatisfiesConstraint T' (fun _ => lam') →
            |avg (fun z : Seed (Fin 2) (extLab e_n T'.deg) e_n =>
                fFmwl h (wordToPairs k_m k_ℓ (cast (congrArg (Word (Fin 2))
                  he_eq.symm) (T'.gen z)))) -
              avg (fun x : Fin ℓ → Cube m × Cube m => fFmwl h x)| ≤ 1 / 100 ∧
            Real.logb 2 (1 / lam') *
              Real.logb 2 (((2 ^ e_n : ℕ) : ℝ) / (16 * Real.logb 2 (1 / lam'))) ≤ T'.seedLen)) :=
  ⟨fun {_ _ _} T {_} hT P s => hozaLv25_thm1_7 T hT P s,
   hozaLv25_thm1_7_explicit_seed,
   fun {_ _} hm eps heps0 heps1 hrSum =>
     let ⟨L, hLF, hLN, SB, Supp, hS, hb, _, _, hlt⟩ := hozaLv25_lemma4_2 hm eps heps0 heps1 hrSum
     ⟨L, hLF, hLN, SB, Supp, hS, hb, hlt⟩,
   fun {_ _} hℓ {_} hΛ1 hf T hT => hozaLv25_thm1_8 hℓ hΛ1 hf T hT,
   fun {_} hℓ => hozaLv25_thm1_9 hℓ,
   fun {_} he_n {_} hlo hhi => hozaLv25_thm1_10 he_n hlo hhi⟩

/-! ## Section 2: Space-Bounded Derandomization & `HPV '24` Contrast Bridges -/

/-- **Live Space-Bounded Upper-Bound & `HPV '24` Contrast Bridge
(`INW '94` × `HPV '24` × `BRRY '14` × `KNP '11` × `CHHL '19` × `LPV '22` × `Hoza '21` ×
`PV '21` × `HZ '18`):**
situates `Hoza–Lv '25`'s `INW^{⊕ t}` results inside the repository's full space-bounded
derandomization landscape:
1. `INW '94` classical expander fooling and `O(log² n)` seed bound (`inw94_fooling_pillar`);
2. `HPV '24` single-`INW` lower bounds (`Theorem 3.1`, `Theorem 4.12`, width-`3` general ROBP
   `Theorem A.1`, and non-explicit `O(log(n w d / ε))` `Corollary B.2`);
3. `BRRY '14` (`O(log n · log log n)`) and `KNP '11` (`O(log n)` constant-width permutation)
   strictly beating `INW '94` and the `Ω(log² n)` general width-`3` ROBP barrier (`Theorem 1.8`);
4. `CHHL '19`, `LPV '22`, `Hoza '21`, `PV '21` (`l_eq_bpl_explicitly_open`), and `HZ '18`. -/
theorem hozaLv25_space_bounded_prg_contrast_bridges :
    (∀ (b k c e w : ℕ) (P : Prog w (Block b) k) (s : Fin w) (acc : Finset (Fin w)),
      w ≤ 2 ^ c →
      |genAccept (concreteTower b (inwEll_ne_zero b k c e)) k P s acc - uniAccept P s acc| ≤
        1 / 2 ^ e) ∧
    (∀ {ℓ : ℕ}, 1024 ≤ ℓ → ∀ {lam : Fin ℓ → ℝ}, (∀ i, 0 ≤ lam i) →
      IsHSGGeneralROBP 2 ℓ lam 3 (1 - Real.exp (-((2 ^ (ℓ / 4) : ℕ) : ℝ))) →
      (ℓ : ℝ) ^ 2 / 1024 ≤ sINW 2 ℓ lam) ∧
    (∀ {d ℓ w : ℕ}, 2 ≤ d → 1 ≤ w → ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 →
      ∃ T : INWGraphTower d ℓ,
        (∀ (P : Prog w (Fin d) ℓ) (s : Fin w) (acc : Finset (Fin w)),
          |T.genAccept P s acc - uniAccept P s acc| ≤ ε) ∧
        T.seedLen ≤ 8 * Real.logb 2 (((2 ^ ℓ : ℕ) : ℝ) / ε) +
          4 * Real.logb 2 (w : ℝ) + 5 * Real.logb 2 (d : ℝ) + 8) ∧
    (∀ (c e : ℕ) (α : ℝ), 0 < α →
      ∃ K₀ : ℕ, ∀ k : ℕ, K₀ ≤ k → (brrySeedBits k c e : ℝ) < α * ((k + 1 : ℝ)) ^ 2) ∧
    (∀ (c e : ℕ), ∃ K₀ : ℕ, ∀ k : ℕ, K₀ ≤ k →
      knpPermSeedLen c k e < brrySeedBits k c e ∧ knpPermSeedLen c k e < inwSeedBits 1 k c e) ∧
    (∀ (c c₀ C_w C : ℕ), 1 ≤ c → 1 ≤ C → ∀ K : ℕ,
      (∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
        K * (Nat.log2 (n + 2) + 1) < hoza21SpaceBound c c₀ C_w (Nat.log2 (n + 2) + 1)) ∧
      (∃ N₁ : ℕ, ∀ n : ℕ, N₁ ≤ n →
        K * (Nat.log2 (n + 2) + 1) < pv21SeedLen C n (Nat.log2 (n + 2) + 1))) ∧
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
  ⟨inw94_fooling_pillar.1,
   hpv24_main_bounds_suite.2.2.2.2.1,
   hpv24_main_bounds_suite.2.2.2.2.2.1,
   hpv24_upper_bound_contrast_bridges.2.1,
   hpv24_upper_bound_contrast_bridges.2.2.1,
   hpv24_upper_bound_contrast_bridges.2.2.2.2.2.1.2.2,
   hpv24_upper_bound_contrast_bridges.2.2.2.2.2.2⟩

/-! ## Section 3: Four Peano-Free Complexity-Barrier Bridges -/

/-- **Peano-Free Barrier Bridge 1 — Relativization & Algebrization (`AlgebrizationBarrier`):**
pairs `Theorem 1.7` explicit `O(log² n · log w + log n · log(1 / ε))` seed fooling and
`Theorem 1.8`'s unconditional `Ω(log² n)` width-`3` `INW^{⊕ t}` barrier with Aaronson–Wigderson
algebrization (`algebrization_prevents_p_eq_np_and_p_neq_np`). -/
theorem hozaLv25_relativization_algebrization_bridge :
    (∀ {ℓ t : ℕ}, 4096 ≤ ℓ → ∀ {Λ : Fin t → Fin ℓ → ℝ}, (∀ i j, Λ i j ≤ 1) →
      INWXorFoolsROBP t ℓ 3 Λ (99 / 100) →
      ∀ (T : Fin t → INWGraphTower 2 ℓ), (∀ i : Fin t, SatisfiesConstraint (T i) (Λ i)) →
      (ℓ : ℝ) ^ 2 / 160000 ≤ inwXorSeedLen T) ∧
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
  ⟨fun {_ _} hℓ {_} hΛ1 hf T hT => hozaLv25_thm1_8 hℓ hΛ1 hf T hT,
   algebrization_prevents_p_eq_np_and_p_neq_np.1,
   algebrization_prevents_p_eq_np_and_p_neq_np.2.1⟩

/-- **Peano-Free Barrier Bridge 2 — Razborov–Rudich Natural Proofs (`NaturalProofsBarrier`):**
pairs `Theorem 1.9`'s quadratic `𝔽₂`-polynomial separation (`INW(λ)^{⊕ 2}` fools within
`2 √(λ / (1 - λ))` while `INW` requires `Ω(n)` seed length) with the Razborov–Rudich natural
proofs barrier (`razborov_rudich_natural_proofs_barrier`). -/
theorem hozaLv25_natural_proofs_bridge :
    (∀ {ℓ : ℕ}, 5 ≤ ℓ →
      (∀ (T : Fin 2 → INWGraphTower 2 ℓ) {lam : ℝ}, 0 ≤ lam → lam < 1 / 2 →
        (∀ i : Fin 2, SatisfiesConstraint (T i) (fun _ : Fin ℓ => lam)) →
        ∀ (q : QuadPoly (2 ^ ℓ)),
          |avg (fun z : ∀ i : Fin 2, Seed (Fin 2) (extLab ℓ (T i).deg) ℓ =>
              if q.eval (wordToCube (inwXorGen T z)) = 0 then (0 : ℝ) else 1) -
            avg (fun u : Cube (2 ^ ℓ) => if q.eval u = 0 then (0 : ℝ) else 1)| ≤
              2 * Real.sqrt (lam / (1 - lam))) ∧
      (∀ {lam : Fin ℓ → ℝ}, (∀ j, 0 ≤ lam j) →
        (∀ (T : INWGraphTower 2 ℓ), SatisfiesConstraint T lam →
          ∀ (q : QuadPoly (2 ^ ℓ)),
            |avg (fun z : Seed (Fin 2) (extLab ℓ T.deg) ℓ =>
                if q.eval (wordToCube (T.gen z)) = 0 then (0 : ℝ) else 1) -
              avg (fun u : Cube (2 ^ ℓ) => if q.eval u = 0 then (0 : ℝ) else 1)| ≤ 49 / 100) →
        (∀ r : Fin ℓ, 3 ≤ r.1 →
          lam r < 5 * (2 : ℝ) ^ (-((2 ^ r.1 : ℕ) : ℝ) / 2) ∧
            5 * (2 : ℝ) ^ (-((2 ^ r.1 : ℕ) : ℝ) / 2) < (2 : ℝ) ^ (-((2 ^ r.1 : ℕ) : ℝ) / 8)) ∧
        (∀ T : INWGraphTower 2 ℓ, SatisfiesConstraint T lam →
          ((2 ^ ℓ : ℕ) : ℝ) / 16 + 1 ≤ T.seedLen))) ∧
    (∀ {S invDenom : ℕ → ℕ} (F : PRFEnsemble S), PRFSecure F invDenom →
      ∀ P : TruthTableProperty,
        ¬ (ConstructiveProperty P ∧ LargeDensity P invDenom ∧ UsefulAgainstBitSize P S)) :=
  ⟨fun {_} hℓ => hozaLv25_thm1_9 hℓ,
   fun {_ _} F hSec P => razborov_rudich_natural_proofs_barrier F hSec P⟩

/-- **Peano-Free Barrier Bridge 3 — Pich Bounded-Arithmetic Witnessing (`V⁰ ⊊ VTC⁰ ⊆ VNC¹ ⊆ V¹`):**
pairs repaired `Theorem 1.10` (`INW^{⊕ t}(λ)` defeated on `F_{m,w,ℓ}` while every `INW(λ² / 200000)`
fools `F_{m,w,ℓ}` within `0.01`) with Pich's unconditional witnessing contrast
(`v0_vtc0_vnc1_unconditional_witnessing_contrast`). -/
theorem hozaLv25_pich_bounded_arithmetic_bridge :
    (∀ {e_n : ℕ}, 20 ≤ e_n → ∀ {lam : ℝ},
      10000 * (e_n : ℝ) / ((2 ^ e_n : ℕ) : ℝ) < lam → lam < 1 / 2 →
      let c : ℝ := 1 / 200000
      let lam' : ℝ := c * lam ^ 2
      ∃ (k_m k_ℓ q t : ℕ) (he_eq : k_m + 1 + k_ℓ = e_n),
        let m : ℕ := 2 ^ k_m
        let ℓ : ℕ := 2 ^ k_ℓ
        let w : ℕ := 2 ^ q
        3 ≤ k_m ∧ 1 ≤ t ∧ 1 ≤ q ∧ 2 / lam ≤ (w : ℝ) ∧ (w : ℝ) ≤ 4 / lam ∧
        ∃ (T : Fin t → INWGraphTower 2 e_n) (h : Cube m → Fin w),
          (∀ i : Fin t, SatisfiesConstraint (T i) (fun _ => lam)) ∧
          (∀ z : ∀ i : Fin t, Seed (Fin 2) (extLab e_n (T i).deg) e_n,
            fFmwl h (wordToPairs k_m k_ℓ (cast (congrArg (Word (Fin 2)) he_eq.symm)
              (inwXorGen T z))) = 1) ∧
          (∀ T' : INWGraphTower 2 e_n, SatisfiesConstraint T' (fun _ => lam') →
            |avg (fun z : Seed (Fin 2) (extLab e_n T'.deg) e_n =>
                fFmwl h (wordToPairs k_m k_ℓ (cast (congrArg (Word (Fin 2))
                  he_eq.symm) (T'.gen z)))) -
              avg (fun x : Fin ℓ → Cube m × Cube m => fFmwl h x)| ≤ 1 / 100 ∧
            Real.logb 2 (1 / lam') *
              Real.logb 2 (((2 ^ e_n : ℕ) : ℝ) / (16 * Real.logb 2 (1 / lam'))) ≤ T'.seedLen)) ∧
    ((∀ L Γ Δ, Nonempty (V0CalcProof L Γ Δ) → Nonempty (VTC0Proof L Γ Δ)) ∧
     (∀ L Γ Δ, Nonempty (VTC0Proof L Γ Δ) → Nonempty (VNC1Proof L Γ Δ)) ∧
     (∀ L Γ Δ, Nonempty (VNC1Proof L Γ Δ) → Nonempty (V1Proof L Γ Δ)) ∧
     Nonempty (VTC0Proof [] [] [.bExStr 1 (.len 0) isParityPrefixForm]) ∧
     Nonempty (VTC0Proof [] [] [.s0 (.neg phpSigmaB0Form)]) ∧
     IsEmpty (V0CalcProof [] [] [.bExStr 1 (.len 0) isParityPrefixForm])) :=
  ⟨fun {_} he_n {_} hlo hhi => hozaLv25_thm1_10 he_n hlo hhi,
   v0_vtc0_vnc1_unconditional_witnessing_contrast.1⟩

/-- **Peano-Free Barrier Bridge 4 — Choice-Free Constructive Separations (`GrandBarrierSynthesis`):**
pairs `Theorem 1.7`'s explicit `cubeExpander` fooling instantiation with
`unconditional_constructive_separations_choice_free.1`. -/
theorem hozaLv25_choice_free_constructive_bridge :
    (∀ k w e : ℕ, 2 ≤ k → 1 ≤ e →
      ∃ (t : ℕ) (T : Fin t → INWGraphTower 2 k) (S : ℕ),
        inwXorSeedCard T = 2 ^ S ∧
        S ≤ 126 * (k ^ 2 * (Nat.clog 2 (w + 1) + 1) + k * e) ∧
        ∀ (P : ROEP w (Fin 2) k) (s : Fin w),
          |P.genExpect (inwXorGen T) s - P.uniExpect s| ≤ 1 / 2 ^ e) ∧
    (∀ {n : ℕ} (f : PNP.FiniteSearch.Formula n),
      PNP.WhiteBoxTableauDiagonal.satActiveVars f = PNP.FiniteSearch.sat f) :=
  ⟨hozaLv25_thm1_7_explicit_seed,
   unconditional_constructive_separations_choice_free.1⟩

/-- **Peano-Free Unconditional `Hoza–Lv '25` Sums-of-INW Synthesis Atlas
(`hozaLv25_sums_of_inw_unconditional_atlas`):**
unites without any Peano consistency hypothesis:
1. Audited errata & boundary witnesses (`[F-HOZALV25-1..4]`);
2. Explicit `Theorem 1.7` (`O(log² n · log w + log n · log(1/ε))`), unconditional `Ω(log² n)` width-3
   `INW^{⊕ t}` barrier (`Theorem 1.8`), quadratic `𝔽₂`-polynomial separation (`Theorem 1.9`), and
   repaired collision-avoidance separation (`Theorem 1.10`);
3. Live `INW '94` / `HPV '24` / `Hoza '21` / `PV '21` contrast context;
4. All four Peano-free complexity-barrier bridges. -/
theorem hozaLv25_sums_of_inw_unconditional_atlas :
    (∀ k w e : ℕ, 2 ≤ k → 1 ≤ e →
      ∃ (t : ℕ) (T : Fin t → INWGraphTower 2 k) (S : ℕ),
        inwXorSeedCard T = 2 ^ S ∧
        S ≤ 126 * (k ^ 2 * (Nat.clog 2 (w + 1) + 1) + k * e) ∧
        ∀ (P : ROEP w (Fin 2) k) (s : Fin w),
          |P.genExpect (inwXorGen T) s - P.uniExpect s| ≤ 1 / 2 ^ e) ∧
    (∀ {ℓ t : ℕ}, 4096 ≤ ℓ → ∀ {Λ : Fin t → Fin ℓ → ℝ}, (∀ i j, Λ i j ≤ 1) →
      INWXorFoolsROBP t ℓ 3 Λ (99 / 100) →
      ∀ (T : Fin t → INWGraphTower 2 ℓ), (∀ i : Fin t, SatisfiesConstraint (T i) (Λ i)) →
      (ℓ : ℝ) ^ 2 / 160000 ≤ inwXorSeedLen T) ∧
    (∀ {ℓ : ℕ}, 5 ≤ ℓ →
      (∀ (T : Fin 2 → INWGraphTower 2 ℓ) {lam : ℝ}, 0 ≤ lam → lam < 1 / 2 →
        (∀ i : Fin 2, SatisfiesConstraint (T i) (fun _ : Fin ℓ => lam)) →
        ∀ (q : QuadPoly (2 ^ ℓ)),
          |avg (fun z : ∀ i : Fin 2, Seed (Fin 2) (extLab ℓ (T i).deg) ℓ =>
              if q.eval (wordToCube (inwXorGen T z)) = 0 then (0 : ℝ) else 1) -
            avg (fun u : Cube (2 ^ ℓ) => if q.eval u = 0 then (0 : ℝ) else 1)| ≤
              2 * Real.sqrt (lam / (1 - lam))) ∧
      (∀ {lam : Fin ℓ → ℝ}, (∀ j, 0 ≤ lam j) →
        (∀ (T : INWGraphTower 2 ℓ), SatisfiesConstraint T lam →
          ∀ (q : QuadPoly (2 ^ ℓ)),
            |avg (fun z : Seed (Fin 2) (extLab ℓ T.deg) ℓ =>
                if q.eval (wordToCube (T.gen z)) = 0 then (0 : ℝ) else 1) -
              avg (fun u : Cube (2 ^ ℓ) => if q.eval u = 0 then (0 : ℝ) else 1)| ≤ 49 / 100) →
        (∀ r : Fin ℓ, 3 ≤ r.1 →
          lam r < 5 * (2 : ℝ) ^ (-((2 ^ r.1 : ℕ) : ℝ) / 2) ∧
            5 * (2 : ℝ) ^ (-((2 ^ r.1 : ℕ) : ℝ) / 2) < (2 : ℝ) ^ (-((2 ^ r.1 : ℕ) : ℝ) / 8)) ∧
        (∀ T : INWGraphTower 2 ℓ, SatisfiesConstraint T lam →
          ((2 ^ ℓ : ℕ) : ℝ) / 16 + 1 ≤ T.seedLen))) ∧
    (∀ {e_n : ℕ}, 20 ≤ e_n → ∀ {lam : ℝ},
      10000 * (e_n : ℝ) / ((2 ^ e_n : ℕ) : ℝ) < lam → lam < 1 / 2 →
      let c : ℝ := 1 / 200000
      let lam' : ℝ := c * lam ^ 2
      ∃ (k_m k_ℓ q t : ℕ) (he_eq : k_m + 1 + k_ℓ = e_n),
        let m : ℕ := 2 ^ k_m
        let ℓ : ℕ := 2 ^ k_ℓ
        let w : ℕ := 2 ^ q
        3 ≤ k_m ∧ 1 ≤ t ∧ 1 ≤ q ∧ 2 / lam ≤ (w : ℝ) ∧ (w : ℝ) ≤ 4 / lam ∧
        ∃ (T : Fin t → INWGraphTower 2 e_n) (h : Cube m → Fin w),
          (∀ i : Fin t, SatisfiesConstraint (T i) (fun _ => lam)) ∧
          (∀ z : ∀ i : Fin t, Seed (Fin 2) (extLab e_n (T i).deg) e_n,
            fFmwl h (wordToPairs k_m k_ℓ (cast (congrArg (Word (Fin 2)) he_eq.symm)
              (inwXorGen T z))) = 1) ∧
          (∀ T' : INWGraphTower 2 e_n, SatisfiesConstraint T' (fun _ => lam') →
            |avg (fun z : Seed (Fin 2) (extLab e_n T'.deg) e_n =>
                fFmwl h (wordToPairs k_m k_ℓ (cast (congrArg (Word (Fin 2))
                  he_eq.symm) (T'.gen z)))) -
              avg (fun x : Fin ℓ → Cube m × Cube m => fFmwl h x)| ≤ 1 / 100 ∧
            Real.logb 2 (1 / lam') *
              Real.logb 2 (((2 ^ e_n : ℕ) : ℝ) / (16 * Real.logb 2 (1 / lam'))) ≤ T'.seedLen)) ∧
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
  ⟨hozaLv25_choice_free_constructive_bridge.1,
   hozaLv25_relativization_algebrization_bridge.1,
   hozaLv25_natural_proofs_bridge.1,
   hozaLv25_pich_bounded_arithmetic_bridge.1,
   hozaLv25_relativization_algebrization_bridge.2.2,
   hozaLv25_natural_proofs_bridge.2,
   v0_vtc0_vnc1_unconditional_witnessing_contrast.1.2.2.2.2.2,
   hozaLv25_choice_free_constructive_bridge.2⟩

/-! ## Section 4: Isolated Peano Grand-Barrier Capstone & Concrete `decide` Witnesses -/

/-- **Isolated Peano-Consistency Grand-Barrier Capstone
(`hozaLv25_sums_of_inw_peano_grand_barrier_capstone`):**
the *sole* theorem across all four `Hoza–Lv '25` modules carrying
`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`, pairing the unconditional
`INW^{⊕ t}` robust-PRG / barrier / spectral-incomparability frontier with the repository's
four-barrier synthesis (`GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`). -/
theorem hozaLv25_sums_of_inw_peano_grand_barrier_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    (∀ k w e : ℕ, 2 ≤ k → 1 ≤ e →
      ∃ (t : ℕ) (T : Fin t → INWGraphTower 2 k) (S : ℕ),
        inwXorSeedCard T = 2 ^ S ∧
        S ≤ 126 * (k ^ 2 * (Nat.clog 2 (w + 1) + 1) + k * e) ∧
        ∀ (P : ROEP w (Fin 2) k) (s : Fin w),
          |P.genExpect (inwXorGen T) s - P.uniExpect s| ≤ 1 / 2 ^ e) ∧
    (∀ {ℓ t : ℕ}, 4096 ≤ ℓ → ∀ {Λ : Fin t → Fin ℓ → ℝ}, (∀ i j, Λ i j ≤ 1) →
      INWXorFoolsROBP t ℓ 3 Λ (99 / 100) →
      ∀ (T : Fin t → INWGraphTower 2 ℓ), (∀ i : Fin t, SatisfiesConstraint (T i) (Λ i)) →
      (ℓ : ℝ) ^ 2 / 160000 ≤ inwXorSeedLen T) ∧
    (∀ {S invDenom : ℕ → ℕ} (F : PRFEnsemble S), PRFSecure F invDenom →
      ∀ P : TruthTableProperty,
        ¬ (ConstructiveProperty P ∧ LargeDensity P invDenom ∧ UsefulAgainstBitSize P S)) ∧
    (PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
        (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle) ∧
      ¬ PNP.OracleCounterexample.RelativizedQ1 ∧
      ¬ PNP.OracleCounterexample.RelativizedQ2 ∧
      ¬ PNP.OracleCounterexample.RelativizedQ3 ∧
      ¬ PNP.OracleCounterexample.RelativizedQ4) := by
  have h1 := hozaLv25_sums_of_inw_unconditional_atlas
  have h4 := four_barrier_and_escape_route_synthesis
  exact ⟨h1.1, h1.2.1, h1.2.2.2.2.2.1,
    ⟨h4.1.1.1, h4.1.1.2.1, h4.1.1.2.2.1, h4.1.1.2.2.2.1, h4.1.1.2.2.2.2.1⟩⟩

/-- Concrete `decide` witnesses exercising `[F-HOZALV25-1..4]` discrete arithmetic and `Fin 2`
XOR invariants (`xorFin2` involutivity/identity, `explicitTowerBits 2 0 = 1`, `j = 3` and `m = 5`
thresholds, `64 * (11 + 4) ≤ 2 ^ 11`, `32 * (2 * 19 + 18) ≤ 2 ^ 19`, and `n = 2 ^ 30` pigeonhole
parameter checks). -/
theorem hozaLv25_sums_of_inw_decide_witness :
    (∀ a b : Fin 2, xorFin2 (xorFin2 a b) b = a) ∧
    explicitTowerBits 2 0 = 1 ∧
    (64 * (11 + 4) ≤ 2 ^ 11) ∧
    (32 * (2 * 19 + 18) ≤ 2 ^ 19) ∧
    ((2 ^ 30) / (2 * 2 ^ 25) / 2 = 8) ∧
    (16 * 15 < 256 ∧ 16 * 31 < 512 ∧ 49 * 64 < 100 * 32) := by
  decide

end PNP.HozaLv25SumOfINWAtlas
