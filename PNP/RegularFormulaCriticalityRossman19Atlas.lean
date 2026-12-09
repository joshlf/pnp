/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Boppana97AverageSensitivityCore
import PNP.Boppana97DNFInfluenceBoundCore
import PNP.Boppana97AC0AvgSensTheorem
import PNP.AC0ParityLowerBound
import PNP.RazTalAC0FourierTailCore
import PNP.ThresholdAndNaturalProofsFrontier
import PNP.GKKRWHypercontractivityKKLCore
import PNP.BBCMWBlockSensitivityDegreeCore
import PNP.AC0AverageSensitivityBoppana97Atlas
import PNP.Rossman19CriticalityCore
import PNP.Rossman19SizeDNFSwitchingAndAvgSensCore
import PNP.Rossman19CriticalityDTSizeCore
import PNP.Rossman19CanonicalTreeUnpackCore
import PNP.Rossman19RegularFormulaCriticalityTheorem
import PNP.AlgebrizationBarrier
import PNP.NaturalProofsBarrier
import PNP.PichVTC0AndVNC1Unprovability
import PNP.GrandBarrierSynthesis

/-!
# Regular `AC⁰` Formula Criticality, Switching, and Complexity-Barrier Atlas (Rossman 2019)

This synthesis atlas imports **zero** Mathlib modules directly; it unites the five-module
formalization of Benjamin Rossman (*Criticality of Regular Formulas*, *CCC 2019*, LIPIcs
Vol. 137, pp. 1:1–1:28, `doi:10.4230/LIPIcs.CCC.2019.1`) with the repository's live `AC⁰`
sensitivity/Fourier, `TC⁰`, hypercontractivity, block-sensitivity, and complexity-barrier
infrastructure:

1. **Unified Rossman (2019) Criticality Panorama & Errata Ledger (`Section 1`):**
   - `rossman19_errata_repair_atlas` packages all explicit counterexamples, quantitative refutations,
     and repaired theorems across `[R19-E1]` through `[R19-E9]`: the `8×` chain-normalization factor
     and `60^d` crossover at `d = 140` (`R19-E1`), the `Bin(10, 1/2)` anticoncentration
     counterexample (`R19-E3`), the Lemma 28 disjointness refutation and coordinate-by-coordinate
     serial repair (`R19-E4`), the `PARITY_{200}` point-mass counterexample, `90 ≠ 10`
     negative-binomial witness, and tail-hypothesis Proposition 15 repair (`R19-E5`), the unguarded
     `e^{-5}` Lemma 12 counterexample and `t ≥ 0` sub-distribution repair (`R19-E6`), the corrected
     Theorem 3 bound (`R19-E7`), the Section 9 canonical-tree monotonicity refutation `7 < 8` &
     `2^m + 3 < 2^{m + 1}` (`R19-E8`), and the `-k / (e λ)` Theorem 14(4) LMN Fourier tail repair
     with the `1/15 > 2e · e^{-5}` printed-exponent counterexample (`R19-E9`).
   - `rossman19_core_criticality_panorama` packages Theorems 2, 3, 14, and 31, Corollaries 18,
     Propositions 15, 25, and 27, Lemma 17, and `DeMorganAC0` criticality in one interface.
2. **General Pure `AC⁰`, Fourier, Influence, and Query Bridges (`Section 2`):**
   - `ac0Circuit_criticality_bound`: compiles arbitrary well-formed `mod3`-free `AC0Circuit`s
     via `ac0ToDeMorgan_spec` to obtain `8 * (8 e²)^d * (ln (2 s) + 1)^d`-criticality.
   - `deMorganAC0_fourier_lmn_vs_boppana_and_raztal`: contrasts Rossman's exponential Fourier
     `L₂` tail `W^{≥ k}[C] ≤ 2 exp(-k / (e λ))`, decision-tree size, and parity correlation for
     depth-`d + 1` `DeMorganAC0` circuits against Boppana's `(896 (log₂ s + 1))^d / k` `L₂` tail
     and Raz–Tal's `L₁` level-2 Fourier bound `ac0_fourier_l1_level2_bound`.
   - `ac0_criticality_boppana_gkkrw_bbcmw_bridge`: combines criticality, Boppana's `PARITY` and
     `MAJ ∈ TC⁰ \ pure AC⁰` separations, KKL level weights, and `avgSens ≤ bs ≤ exactDeg²`.
3. **Four Peano-Free Complexity-Barrier Bridges & Unconditional Atlas (`Section 3`):**
   - Connects the unconditional Rossman (2019) criticality frontier without any Peano consistency
     hypothesis to: (a) Baker–Gill–Solovay relativization and Aaronson–Wigderson algebrization
     (`AlgebrizationBarrier`), (b) Razborov–Rudich natural proofs (`NaturalProofsBarrier`),
     (c) Pich's bounded-arithmetic witnessing barriers (`V⁰ ⊊ VTC⁰ ⊆ VNC¹ ⊆ V¹`), and
     (d) choice-free constructive separations (`unconditional_constructive_separations_choice_free`).
4. **Isolated Peano Grand-Barrier Capstone & Concrete Witnesses (`Section 4`):**
   - `regular_formula_criticality_peano_grand_barrier_capstone` is the *sole* theorem across all
     six Rossman (2019) modules carrying `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`,
     paired with `GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`, followed by
     concrete `decide` witnesses.
-/

set_option autoImplicit false

namespace PNP.RegularFormulaCriticalityRossman19Atlas

open PNP.Boppana97AverageSensitivityCore
open PNP.Boppana97DNFInfluenceBoundCore
open PNP.Boppana97AC0AvgSensTheorem
open PNP.Rossman19CriticalityCore
open PNP.Rossman19SizeDNFSwitchingAndAvgSensCore
  (emptyRestr CanonDNF normDNF sizeDNFCDT rossman19_lemma17_size_dnf_switching
    rossman19_cor18_size_dnf_criticality rossman19_cor18_size_cnf_criticality
    rossman19_theorem31_dnf_avgSens rossman19_theorem31_sharpness_witness
    parityAndDNF parityAndFun)
open PNP.Rossman19CriticalityDTSizeCore
open PNP.Rossman19CanonicalTreeUnpackCore
open PNP.Rossman19RegularFormulaCriticalityTheorem
open PNP.AC0AverageSensitivityBoppana97Atlas
open PNP.AlgebrizationBarrier
open PNP.NaturalProofsBarrier
open PNP.PichVTC0AndVNC1Unprovability
open PNP.GrandBarrierSynthesis

/-! ## Section 1: Unified Rossman (2019) Errata Ledger & Analytical Panorama -/

/-- **Complete `[R19-E1]`–`[R19-E9]` Rossman (2019) Errata & Repair Atlas (`rossman19_errata_repair_atlas`):**
packages every verified counterexample witness and repaired theorem across all nine paper errata:
1. `[R19-E1]` & `[R19-E7]`: Theorem 3 (`8 * (8 e²)^d * ((1/d) ln s + 1)^d`) with the `1/8`
   chain-normalization identity and `60^d` vs `8 (8 e²)^d` crossover between `d = 139` and `d = 140`;
2. `[R19-E3]`: `Bin(10, 1/2)` printed Proposition 13 refutation (`11/1024 < 1/20`);
3. `[R19-E4]`: Lemma 28 coordinate-by-coordinate depth-1 serial switching + `V₁ ∩ V₂ ≠ ∅` witness;
4. `[R19-E5]`: Proposition 15 tail repair + `PARITY_{200}` point-mass & `90 ≠ 10` sum witnesses;
5. `[R19-E6]`: Lemma 12 `t ≥ 0` sub-distribution repair (`1 ≤ M`) + `e^{-5}` unguarded witness;
6. `[R19-E8]`: Section 9 canonical-tree monotonicity refutation (`7 < 8`, `2^m + 3 < 2^{m + 1}`);
7. `[R19-E9]`: Theorem 14(4) sharp & `-k / (e λ)` LMN Fourier tail bounds + `1/15 > 2e · e^{-5}`
   printed-exponent counterexample. -/
theorem rossman19_errata_repair_atlas :
    -- [R19-E1] Theorem 3 chain factor & d=139/140 crossover:
    (((1 / (4 * Real.exp 1)) * ((8 * (8 * Real.exp 1 ^ 2)) / (16 * Real.exp 1)) = 1 ∧
      8 * Real.exp 1 ^ 2 < 60 ∧
      (60 : ℝ) ^ 139 < 8 * (8 * Real.exp 1 ^ 2) ^ 139 ∧
      8 * (8 * Real.exp 1 ^ 2) ^ 140 < (60 : ℝ) ^ 140) ∧
    -- [R19-E7] Repaired Theorem 3 regularity bound:
    (∀ {n d : ℕ} (fanins : Fin (d + 1) → ℕ), (∀ i, 1 ≤ fanins i) →
      ∀ (F : RegFormula n (d + 1)), F.IsRegular fanins →
        IsCritical F.eval (rossmanRegularCriticalityBound d (regFaninSize fanins)))) ∧
    -- [R19-E3] Proposition 13 counterexample:
    (let τ : ℝ := (10 : ℝ) * (1 / 2) + Real.sqrt ((10 : ℝ) * (1 / 2)) + 1
     8 < τ ∧ τ < 9 ∧ binTailGe 10 (1 / 2) τ = 11 / 1024 ∧
       binTailGe 10 (1 / 2) τ < (1 : ℝ) / 20) ∧
    -- [R19-E4] Repaired Lemma 28 & V₁ ∩ V₂ ≠ ∅ counterexample:
    ((∀ {n : ℕ} {ps : Fin 1 → ℝ}, 0 ≤ ps 0 → ps 0 ≤ 1 →
        ∀ (steps : List (SerialStep n 1)), SerialStepsValid 1 steps 0 →
          chainProb ps (fun δs => ∃ αs, SerialSat δs [] steps αs) ≤
            (2 * ps 0) ^ (steps.map (·.branchBits.length)).sum) ∧
      (let F₁ : RegFormula 3 1 := RegFormula.gate false [RegFormula.lit ⟨0, true⟩, RegFormula.lit ⟨1, true⟩]
       let F₂ : RegFormula 3 1 := RegFormula.gate true [RegFormula.lit ⟨2, true⟩, RegFormula.lit ⟨0, true⟩]
       let st₁ : SerialStep 3 1 := ⟨F₁, [true, false], []⟩
       let st₂ : SerialStep 3 1 := ⟨F₂, [true], [false, false]⟩
       0 ∈ F₁.supp ∩ F₂.supp ∧ SerialStepsValid 1 [st₁, st₂] 0 ∧
         ∃ αs : List (OrdRestr 3), SerialSat (constChain1 (emptyRestr : Restriction 3)) [] [st₁, st₂] αs)) ∧
    -- [R19-E5] Repaired Proposition 15 + PARITY_200 & 90 ≠ 10 witnesses:
    ((∀ {n : ℕ} {f : (Fin n → Bool) → Bool} {q ε : ℝ},
        0 < q → q ≤ 1 → 0 < ε → ε ≤ 1 →
        (∀ k : ℕ, restrictProb q (fun ρ => k ≤ dtDepth (restrictBool f ρ)) ≤ (1 - ε) ^ k) →
        IsCritical f (2 / (ε * q))) ∧
      ((∀ k : ℕ, restrictProb (1 / 2) (fun ρ : Restriction 200 =>
          dtDepth (restrictBool (@parityVec 200) ρ) = k) ≤ (1 - (1 : ℝ) / 40) ^ k) ∧
        ¬ IsCritical (@parityVec 200) (2 / (((1 : ℝ) / 40) * (1 / 2)))) ∧
      (HasSum (fun k : ℕ => (1 - (1 : ℝ) / 10) ^ (k + 1) * (Nat.choose (k + 1) 1 : ℝ)) 90 ∧
        (1 - (1 : ℝ) / 10) ^ 0 / ((1 : ℝ) / 10) ^ 1 = 10 ∧ (90 : ℝ) ≠ 10)) ∧
    -- [R19-E6] Repaired Lemma 12 & e^{-5} counterexample:
    ((∀ {ι : Type*} {μ t : ι → ℝ} {s M : ℝ} (I : Finset ι),
        (∀ i ∈ I, 0 ≤ μ i) → ∑ i ∈ I, μ i ≤ 1 → (∀ i ∈ I, 0 ≤ t i) → 1 ≤ s → 1 ≤ M →
        ∑ i ∈ I, Real.exp (t i) * μ i ≤ M →
        ∑ i ∈ I, (t i / s) ^ s * μ i ≤ ((1 / s) * Real.log M + 1) ^ s) ∧
      (let μ : Fin 1 → ℝ := fun _ => Real.exp (-5)
       let t : Fin 1 → ℝ := fun _ => 1
       (∀ i, 0 ≤ μ i) ∧ (∑ i : Fin 1, μ i ≤ 1) ∧ (∀ i, 1 ≤ t i) ∧
         ((1 / 1) * Real.log (∑ i : Fin 1, Real.exp (t i) * μ i) + 1) ^ (1 : ℝ) <
           ∑ i : Fin 1, (t i / 1) ^ (1 : ℝ) * μ i)) ∧
    -- [R19-E8] Section 9 canonical-tree monotonicity refutation:
    (((canonTree (constChain2 (emptyRestr : Restriction 4)) (sec9Formula 2)).branchCount = 7 ∧
      (canonTree (constChain2 (emptyRestr : Restriction 4))
        ((sec9Formula 2).restrict (singleRestr 0 false))).branchCount = 8 ∧ 7 < 8) ∧
      ∀ m : ℕ, 2 ≤ m →
        (sec9Formula m).IsRegular ![m + 2, 2 ^ m + 1] ∧
        (canonTree (constChain2 (emptyRestr : Restriction (m + 2))) (sec9Formula m)).branchCount = 2 ^ m + 3 ∧
        (canonTree (constChain2 (emptyRestr : Restriction (m + 2)))
          ((sec9Formula m).restrict (singleRestr 0 false))).branchCount = 2 ^ (m + 1) ∧
        (canonTree (constChain2 (emptyRestr : Restriction (m + 2))) (sec9Formula m)).branchCount <
          (canonTree (constChain2 (emptyRestr : Restriction (m + 2)))
            ((sec9Formula m).restrict (singleRestr 0 false))).branchCount) ∧
    -- [R19-E9] Repaired Theorem 14(4) LMN Fourier tail & printed-exponent refutation:
    ((∀ {n : ℕ} {f : (Fin n → Bool) → Bool} {lam : ℝ}, IsCritical f lam → ∀ k : ℕ,
        fourierTailWeightGe f k ≤ 2 * (1 + 1 / (2 * lam))⁻¹ ^ k ∧
        fourierTailWeightGe f k ≤ 2 * Real.exp (-(k : ℝ) / (Real.exp 1 * lam)) ∧
        fourierTailWeightGe f k ≤ 2 * Real.exp 1 * Real.exp (-(k : ℝ) / (Real.exp 1 * lam))) ∧
      (let g : (Fin 10 → Bool) → ℝ := fun x => (1 / Real.sqrt 15) * fourierChar Finset.univ x
       (∀ x, |g x| ≤ 1) ∧
       (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin 10) => 10 ≤ S.card), (fourierCoeff g S) ^ 2 =
         (1 : ℝ) / 15) ∧
       (∀ p : ℝ, 0 ≤ p → p ≤ 1 → ∀ t : ℕ, 1 ≤ t →
         ((1 : ℝ) / 15) * binTailGe 10 p (t : ℝ) ≤ (p * 2) ^ t) ∧
       2 * Real.exp 1 * Real.exp (-(10 : ℝ) / 2) < (1 : ℝ) / 15)) :=
  ⟨⟨rossman19_theorem3_one_eighth_and_crossover_witness,
      fun fanins hm F hreg => rossman19_theorem3_regular_formula_criticality fanins hm F hreg⟩,
   rossman19_prop13_anticonc_counterexample,
   ⟨fun {_ _} h0 h1 steps hval => rossman19_lemma28_depth1_serial h0 h1 steps hval,
      rossman19_lemma28_disjoint_claim_refutation⟩,
   ⟨fun hq0 hq1 hε0 hε1 htail => rossman19_prop15_repaired hq0 hq1 hε0 hε1 htail,
      rossman19_prop15_point_mass_refutation,
      rossman19_prop15_sum_error_witness⟩,
   ⟨fun I hμ0 hμ1 ht0 hs hM1 hsumM => lemma12_convexity_subdist I hμ0 hμ1 ht0 hs hM1 hsumM,
      lemma12_unguarded_counterexample⟩,
   rossman19_sec9_monotonicity_refutation,
   ⟨fun hcrit k => ⟨rossman19_theorem14_fourier_tail_sharp hcrit k,
        rossman19_theorem14_fourier_tail_lmn hcrit k⟩,
      rossman19_thm14_lmn_printed_bound_refutation⟩⟩

/-- **Unified Rossman (2019) Analytical Panorama (`rossman19_core_criticality_panorama`):**
combines the main constructive results of Rossman (2019) Sections 1–8 and Appendix A:
1. Product-form and closed-form Theorem 3 regularity criticality, plus general `DeMorganAC0`
   circuit criticality;
2. Depth-`d` serial and single-formula canonical-tree switching (`Propositions 27 & 25`);
3. Size-`m` DNF switching (`Lemma 17`) and `16 e log₂(e m)` DNF/CNF criticality (`Corollary 18`);
4. All consequences of `λ`-criticality (`Theorem 2`, `Theorem 14(1)–(4)`, exact `PARITY_n`
   criticality, and `avgSens ≤ λ`);
5. Appendix A DNF average-sensitivity entropy bound (`Theorem 31`) and `PARITY_k ∧ AND_t` sharpness. -/
theorem rossman19_core_criticality_panorama :
    -- (1) Regular formula (product & Theorem 3) and general DeMorganAC0 criticality:
    ((∀ {n d : ℕ} (fanins : Fin (d + 1) → ℕ), (∀ i, 1 ≤ fanins i) →
        ∀ (F : RegFormula n (d + 1)), F.IsRegular fanins →
          IsCritical F.eval (rossmanProdCriticalityBound fanins) ∧
          IsCritical F.eval (rossmanRegularCriticalityBound d (regFaninSize fanins))) ∧
      (∀ {n d s : ℕ}, 1 ≤ s → ∀ (C : DeMorganAC0 n),
        C.WellFormed → C.depth ≤ d + 1 → C.gates.length ≤ s →
        IsCritical C.eval (8 * (8 * Real.exp 1 ^ 2) ^ d * (Real.log (s : ℝ) + 1) ^ d))) ∧
    -- (2) Depth-d serial & single-formula switching (Props. 27 & 25):
    ((∀ {n d m : ℕ} {Psub : RegFormula n d → Prop} {ps : Fin (d + 1) → ℝ}, 1 ≤ m →
        (∀ i, 0 ≤ ps i) → (∀ i, ps i ≤ 1) → SerialSwitchingHyp Psub (Fin.init ps) →
        ∀ (steps : List (SerialStep n (d + 1))), SerialStepsValid (d + 1) steps 0 →
        (∀ st ∈ steps, st.formula.2.length ≤ m) → (∀ st ∈ steps, ∀ c ∈ st.formula.2, Psub c) →
        chainProb ps (fun δs => ∃ αs, SerialSat δs [] steps αs) ≤
          (4 * Real.exp 1 * ps (Fin.last d) * (Real.log (m : ℝ) + 1)) ^
            (steps.map (·.branchBits.length)).sum) ∧
      (∀ {n d m : ℕ} {Psub : RegFormula n d → Prop} {ps : Fin (d + 1) → ℝ}, 1 ≤ m →
        (∀ i, 0 ≤ ps i) → (∀ i, ps i ≤ 1) → SerialSwitchingHyp Psub (Fin.init ps) →
        ∀ (F : RegFormula n (d + 1)), F.2.length ≤ m → (∀ c ∈ F.2, Psub c) →
        ∀ (a : List Bool), 1 ≤ a.length →
        chainProb ps (fun δs => ∃ α, (canonTree δs F).follow a = some α) ≤
          (4 * Real.exp 1 * ps (Fin.last d) * (Real.log (m : ℝ) + 1)) ^ a.length)) ∧
    -- (3) Size-m DNF switching (Lemma 17) and DNF/CNF criticality (Corollary 18):
    ((∀ {n s : ℕ} {p : ℝ} (F : CanonDNF n), 1 ≤ F.length → 0 ≤ p → p ≤ 1 → 1 ≤ s →
        restrictProb p (fun ρ => (sizeDNFCDT F ρ).depth = s) ≤
          (8 * Real.exp 1 * p * Real.logb 2 (Real.exp 1 * (F.length : ℝ))) ^ s) ∧
      (∀ {n : ℕ} (F : DNF n), 1 ≤ F.length →
        IsCritical (DNF.eval F) (16 * Real.exp 1 * Real.logb 2 (Real.exp 1 * (F.length : ℝ)))) ∧
      (∀ {n : ℕ} (F : CNF n), 1 ≤ F.length →
        IsCritical (CNF.eval F) (16 * Real.exp 1 * Real.logb 2 (Real.exp 1 * (F.length : ℝ))))) ∧
    -- (4) Universal consequences of lambda-criticality + PARITY exactness:
    ((∀ {n : ℕ} {f : (Fin n → Bool) → Bool} {lam : ℝ}, IsCritical f lam →
        avgSens f ≤ lam ∧
        (dtSize f : ℝ) ≤ dtSizeUniversalConst * (2 : ℝ) ^ ((1 - 1 / (2 * lam)) * (n : ℝ)) ∧
        agreeProb f (@parityVec n) ≤
          1 / 2 + (dtSizeUniversalConst / 2) * (2 : ℝ) ^ (-((n : ℝ) / (2 * lam))) ∧
        (∀ {p : ℝ}, 0 ≤ p → p ≤ 1 → ∀ t : ℕ,
          restrictProb p (fun ρ => t ≤ fourierDeg (restrictBool f ρ)) ≤ (p * lam) ^ t) ∧
        (∀ k : ℕ, fourierTailWeightGe f k ≤ 2 * Real.exp (-(k : ℝ) / (Real.exp 1 * lam)))) ∧
      (∀ {n : ℕ}, 1 ≤ n → ∀ lam : ℝ, IsCritical (@parityVec n) lam ↔ (n : ℝ) ≤ lam)) ∧
    -- (5) Appendix A DNF entropy bound (Theorem 31) and PARITY_k && AND_t sharpness:
    ((∀ {n : ℕ} (F : DNF n),
        avgSens (DNF.eval F) ≤ 2 * Real.logb 2 ((F.length : ℝ) + 1) ∧
        (0 < acceptProb (DNF.eval F) →
          avgSens (DNF.eval F) ≤
            2 * acceptProb (DNF.eval F) *
              Real.logb 2 ((F.length : ℝ) / acceptProb (DNF.eval F)))) ∧
      (∀ {k : ℕ} (hk : 1 ≤ k) (t : ℕ),
        (parityAndDNF k t hk).length = 2 ^ (k - 1) ∧
        (∀ x, (parityAndDNF k t hk).eval x = parityAndFun k t x) ∧
        acceptProb (parityAndFun k t) = (2 : ℝ)⁻¹ ^ (t + 1) ∧
        avgSens (parityAndFun k t) = ((k + t : ℕ) : ℝ) * (2 : ℝ)⁻¹ ^ t ∧
        avgSens (parityAndFun k t) =
          2 * acceptProb (parityAndFun k t) *
            Real.logb 2 (((parityAndDNF k t hk).length : ℝ) / acceptProb (parityAndFun k t)))) :=
  ⟨⟨fun fanins hm F hreg =>
        ⟨rossman19_theorem3_product_criticality fanins hm F hreg,
         rossman19_theorem3_regular_formula_criticality fanins hm F hreg⟩,
      fun hs C hwf hdep hsz => deMorganAC0_criticality_bound hs C hwf hdep hsz⟩,
   ⟨fun hm h0 h1 hih steps hval hfan hP =>
        rossman19_prop27_serial_switching hm h0 h1 hih steps hval hfan hP,
      fun hm h0 h1 hih F hfan hP a ha =>
        rossman19_prop25_depth_d_switching hm h0 h1 hih F hfan hP a ha⟩,
   ⟨fun F hm hp0 hp1 hs => rossman19_lemma17_size_dnf_switching F hm hp0 hp1 hs,
      fun F hm => rossman19_cor18_size_dnf_criticality F hm,
      fun F hm => rossman19_cor18_size_cnf_criticality F hm⟩,
   ⟨fun hcrit =>
        ⟨avgSens_le_criticality hcrit,
         rossman19_theorem2_dtSize_bound hcrit,
         rossman19_theorem14_parity_correlation hcrit,
         fun hp0 hp1 t => rossman19_theorem14_deg_tail hcrit hp0 hp1 t,
         fun k => (rossman19_theorem14_fourier_tail_lmn hcrit k).1⟩,
      fun hn lam => parityVec_criticality_exact hn lam⟩,
   ⟨fun F => ⟨(rossman19_theorem31_dnf_avgSens F).1, (rossman19_theorem31_dnf_avgSens F).2.2.1⟩,
      fun hk t => rossman19_theorem31_sharpness_witness hk t⟩⟩

/-! ## Section 2: Pure `AC0Circuit` Criticality & Live Fourier / Influence Bridges -/

/-- **General Pure `AC⁰` Circuit Criticality Bound (`ac0Circuit_criticality_bound`):**
Every well-formed `mod3`-free `AC0Circuit` on `n` variables of depth `≤ d + 1` and gate count
`≤ s` (`1 ≤ s`) compiles via `ac0ToDeMorgan_spec` to a `DeMorganAC0 n` circuit of size `≤ 2 * s`
and depth `≤ d + 1`, hence is `(8 * (8 e²)^d * (ln (2 s) + 1)^d)`-critical. -/
theorem ac0Circuit_criticality_bound {n d s : ℕ} (_hs : 1 ≤ s)
    (C : PNP.AC0ParityLowerBound.AC0Circuit) (hwf : C.WellFormed)
    (hvc : C.varCount = n) (hpure : IsPureAC0 C)
    (hdep : C.depth ≤ d + 1) (hlen : C.gates.length ≤ s) :
    IsCritical (fun x : Fin n → Bool => C.eval (List.ofFn x))
      (8 * (8 * Real.exp 1 ^ 2) ^ d * (Real.log ((2 * s : ℕ) : ℝ) + 1) ^ d) := by
  obtain ⟨hdwf, hddep, hdlen, hdeval⟩ := ac0ToDeMorgan_spec C hwf hvc hpure
  have heq : (fun x : Fin n → Bool => C.eval (List.ofFn x)) = (ac0ToDeMorgan n C).eval :=
    funext (fun x => (hdeval x).symm)
  rw [heq]
  exact deMorganAC0_criticality_bound (by omega : 1 ≤ 2 * s) (ac0ToDeMorgan n C)
    hdwf (hddep.trans hdep) (hdlen.trans (by omega))

/-- **Rossman Exponential Fourier Tail vs. Boppana `L₂` & Raz–Tal `L₁` Bridge:**
For every well-formed `DeMorganAC0 n` circuit (`C.depth ≤ d + 1`, `C.gates.length ≤ s`, `1 ≤ d`,
`2 ≤ s`) and every `1 ≤ k`, sets `λ_R := 8 * (8 e²)^d * (ln s + 1)^d` and establishes:
1. Rossman criticality `IsCritical C.eval λ_R`, exponential LMN Fourier `L₂` tail
   `fourierTailWeightGe C.eval k ≤ 2 * exp(-k / (e λ_R))`, decision-tree size bound, and parity
   correlation bound;
2. Boppana's polynomial-in-`k` `L₂` tail `(896 (log₂ s + 1))^d / k`;
3. The exact `{±1}`-to-`{0, 1}` Fourier coefficient identity (`fourierCoeff_pm1_eq_neg_two_mul_boolToReal`);
4. Raz–Tal's `L₁` level-2 Fourier bound (`ac0_fourier_l1_level2_bound`) on `AC0Formula`s. -/
theorem deMorganAC0_fourier_lmn_vs_boppana_and_raztal {n d s k : ℕ}
    (hd : 1 ≤ d) (hs : 2 ≤ s) (hk : 1 ≤ k) (C : DeMorganAC0 n)
    (hwf : C.WellFormed) (hdep : C.depth ≤ d + 1) (hlen : C.gates.length ≤ s) :
    let lamR : ℝ := 8 * (8 * Real.exp 1 ^ 2) ^ d * (Real.log (s : ℝ) + 1) ^ d
    (IsCritical C.eval lamR ∧
      fourierTailWeightGe C.eval k ≤ 2 * Real.exp (-(k : ℝ) / (Real.exp 1 * lamR)) ∧
      (dtSize C.eval : ℝ) ≤ dtSizeUniversalConst * (2 : ℝ) ^ ((1 - 1 / (2 * lamR)) * (n : ℝ)) ∧
      agreeProb C.eval (@parityVec n) ≤
        1 / 2 + (dtSizeUniversalConst / 2) * (2 : ℝ) ^ (-((n : ℝ) / (2 * lamR)))) ∧
    fourierTailWeight C.eval k ≤ (896 * (Real.logb 2 (s : ℝ) + 1)) ^ d / (k : ℝ) ∧
    (∀ S : Finset (Fin n), S ≠ ∅ →
      fourierCoeff (pm1 C.eval) S =
        -2 * PNP.RazTalAC0FourierTailCore.fourierCoeff
          (fun x => PNP.RazTalAC0FourierTailCore.boolToReal (C.eval x)) S) ∧
    (∀ (m d' w' S' : ℕ) (F : PNP.RazTalAC0FourierTailCore.AC0Formula m),
      F.depth ≤ d' → F.bottomWidth ≤ w' → F.gateCount ≤ S' →
      4 * (32 * PNP.RazTalAC0FourierTailCore.switchingDepthParam d' w' S' m) ^ d' ≤ m →
      PNP.RazTalAC0FourierTailCore.fourierL1Level
        (fun x => PNP.RazTalAC0FourierTailCore.boolToReal (F.eval x)) 2 ≤
        PNP.RazTalAC0FourierTailCore.ac0L1Level2Bound d' w' S' m) := by
  have hs1 : 1 ≤ s := by omega
  have hcrit := deMorganAC0_criticality_bound hs1 C hwf hdep hlen
  have hbop := boppana97_vs_raztal_fourier_contrast (by omega : 2 ≤ d + 1) hs hk C hwf hdep hlen
  refine ⟨⟨hcrit, (rossman19_theorem14_fourier_tail_lmn hcrit k).1,
      rossman19_theorem2_dtSize_bound hcrit, rossman19_theorem14_parity_correlation hcrit⟩, ?_,
    hbop.2.1, hbop.2.2⟩
  simpa [Nat.add_sub_cancel] using hbop.1

/-- **Cross-Module `AC⁰` Criticality, `TC⁰`, KKL, and `BBCMW` Bridge:**
pairs:
1. Pure `AC0Circuit` criticality (`ac0Circuit_criticality_bound`) alongside `PARITY` and `MAJ`
   separating `TC⁰` from pure `AC⁰` (`boppana97_maj_tc0_vs_pure_ac0`,
   `boppana97_parity_pure_ac0_lb`);
2. Any `λ`-critical function's KKL level-`k` bound `4 * levelWeight A_f k / 4^n ≤ λ / k` (`1 ≤ k`)
   combined with `boppana97_ac0_gkkrw_level_bound`;
3. `avgSens ≤ min λ (bs f)` with `avgSens ≤ exactDeg²` and `avgSens ≤ 5 * approxDeg²`
   (`avgSens_le_degree_sq_and_gap`). -/
theorem ac0_criticality_boppana_gkkrw_bbcmw_bridge :
    (∀ {n d s : ℕ}, 1 ≤ s → ∀ (C : PNP.AC0ParityLowerBound.AC0Circuit),
      C.WellFormed → C.varCount = n → IsPureAC0 C → C.depth ≤ d + 1 → C.gates.length ≤ s →
      IsCritical (fun x : Fin n → Bool => C.eval (List.ofFn x))
        (8 * (8 * Real.exp 1 ^ 2) ^ d * (Real.log ((2 * s : ℕ) : ℝ) + 1) ^ d)) ∧
    (PNP.ThresholdAndNaturalProofsFrontier.InTC0 majWord ∧
      (∀ {n d s : ℕ}, 1 ≤ n → 2 ≤ d → 1 ≤ s → ∀ (C : PNP.AC0ParityLowerBound.AC0Circuit),
        C.WellFormed → C.varCount = n → IsPureAC0 C → C.depth ≤ d → C.gates.length ≤ s →
        (∀ w ∈ PNP.ConstructiveKarpLipton.wordsOfLen n, C.eval w = majWord w) →
        Real.sqrt (n : ℝ) / 2 ≤ (896 * (Real.logb 2 ((2 * s : ℕ) : ℝ) + 1)) ^ (d - 1)) ∧
      PNP.ThresholdAndNaturalProofsFrontier.InTC0 PNP.AC0ParityLowerBound.parityWord) ∧
    (∀ {n k : ℕ}, 1 ≤ k → ∀ {f : (Fin n → Bool) → Bool} {lam : ℝ}, IsCritical f lam →
      4 * PNP.GKKRWHypercontractivityKKLCore.levelWeight
          (Finset.univ.filter (fun x : Fin n → Bool => f x = true)) k / (4 : ℝ) ^ n ≤
        lam / (k : ℝ)) ∧
    (∀ {n : ℕ} {f : (Fin n → Bool) → Bool} {lam : ℝ}, IsCritical f lam →
      avgSens f ≤ min lam (PNP.BBCMWBlockSensitivityDegreeCore.bs f : ℝ) ∧
      avgSens f ≤ ((PNP.BBCMWQuantumQueryPolyCore.exactDeg f : ℕ) : ℝ) ^ 2 ∧
      avgSens f ≤ 5 * ((PNP.BBCMWQuantumQueryPolyCore.approxDeg f : ℕ) : ℝ) ^ 2) := by
  refine ⟨fun hs C hwf hvc hpure hdep hlen =>
      ac0Circuit_criticality_bound hs C hwf hvc hpure hdep hlen,
    boppana97_maj_tc0_vs_pure_ac0, ?_, ?_⟩
  · intro n k hk f lam hcrit
    have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    rw [le_div_iff₀ hkpos, mul_comm]
    exact (gkkrw_levelWeight_le_avgSens hk f).trans (avgSens_le_criticality hcrit)
  · intro n f lam hcrit
    have hdeg := avgSens_le_degree_sq_and_gap f
    exact ⟨le_min (avgSens_le_criticality hcrit) (avgSens_le_bs f), hdeg.1, hdeg.2.1⟩

/-! ## Section 3: Four Peano-Free Complexity-Barrier Bridges & Unconditional Atlas -/

/-- **Peano-Free Barrier Bridge 1 — Relativization & Algebrization (`AlgebrizationBarrier`):**
pairs Rossman's Theorem 3 regular-formula criticality and `DeMorganAC0` criticality with
Aaronson–Wigderson bidirectional algebrization (`algebrization_prevents_p_eq_np_and_p_neq_np`). -/
theorem rossman19_relativization_algebrization_bridge :
    (∀ {n d : ℕ} (fanins : Fin (d + 1) → ℕ), (∀ i, 1 ≤ fanins i) →
      ∀ (F : RegFormula n (d + 1)), F.IsRegular fanins →
        IsCritical F.eval (rossmanRegularCriticalityBound d (regFaninSize fanins))) ∧
    ((∀ L : List Bool → Bool,
        PNP.OracleComplexityClasses.InNPA (algExtOracle algFixOracle) L →
          PNP.OracleComplexityClasses.InPA (algExtOracle algFixOracle) L) ∧
      PNP.OracleComplexityClasses.InPA (algExtOracle PNP.SelfReduciblePSPACE.bstarQBF)
        (PNP.SelfReduciblePSPACE.qbfOracleSatBool PNP.SelfReduciblePSPACE.bstarQBF)) ∧
    ((PNP.OracleComplexityClasses.InNPA sepOracle (PNP.CircuitClosureOracle.satBool sepOracle) ∧
        ¬ PNP.OracleComplexityClasses.InPA (algExtOracle sepOracle)
            (PNP.CircuitClosureOracle.satBool sepOracle)) ∧
      (PNP.OracleComplexityClasses.InNPA (algExtOracle sepOracle)
          (PNP.CircuitClosureOracle.satBool (algExtOracle sepOracle)) ∧
        ¬ PNP.OracleComplexityClasses.InPA sepOracle
            (PNP.CircuitClosureOracle.satBool (algExtOracle sepOracle)))) :=
  ⟨fun fanins hm F hreg => rossman19_theorem3_regular_formula_criticality fanins hm F hreg,
   algebrization_prevents_p_eq_np_and_p_neq_np.1,
   algebrization_prevents_p_eq_np_and_p_neq_np.2.1⟩

/-- **Peano-Free Barrier Bridge 2 — Razborov–Rudich Natural Proofs (`NaturalProofsBarrier`):**
pairs Theorem 2 / Theorem 14(2) subexponential decision-tree size and parity-correlation bounds
for critical functions (and general `DeMorganAC0` circuits) with the Razborov–Rudich natural proofs
barrier (`razborov_rudich_natural_proofs_barrier`). -/
theorem rossman19_natural_proofs_bridge :
    (∀ {n d s : ℕ}, 1 ≤ s → ∀ (C : DeMorganAC0 n),
      C.WellFormed → C.depth ≤ d + 1 → C.gates.length ≤ s →
      let lam : ℝ := 8 * (8 * Real.exp 1 ^ 2) ^ d * (Real.log (s : ℝ) + 1) ^ d
      (dtSize C.eval : ℝ) ≤ dtSizeUniversalConst * (2 : ℝ) ^ ((1 - 1 / (2 * lam)) * (n : ℝ)) ∧
      agreeProb C.eval (@parityVec n) ≤
        1 / 2 + (dtSizeUniversalConst / 2) * (2 : ℝ) ^ (-((n : ℝ) / (2 * lam)))) ∧
    (∀ {S invDenom : Nat → Nat} (F : PRFEnsemble S), PRFSecure F invDenom →
      ∀ P : TruthTableProperty,
        ¬ (ConstructiveProperty P ∧ LargeDensity P invDenom ∧ UsefulAgainstBitSize P S)) :=
  ⟨fun hs C hwf hdep hsz =>
      let hcrit := deMorganAC0_criticality_bound hs C hwf hdep hsz
      ⟨rossman19_theorem2_dtSize_bound hcrit, rossman19_theorem14_parity_correlation hcrit⟩,
   fun F hSec P => razborov_rudich_natural_proofs_barrier F hSec P⟩

/-- **Peano-Free Barrier Bridge 3 — Pich Bounded-Arithmetic Witnessing (`V⁰ ⊊ VTC⁰ ⊆ VNC¹ ⊆ V¹`):**
pairs Rossman's exponential Fourier `L₂` tail (`Theorem 14(4)`), Proposition 15 tail repair, and
pure `AC0Circuit` criticality with Pich's unconditional witnessing contrast
(`v0_vtc0_vnc1_unconditional_witnessing_contrast`). -/
theorem rossman19_pich_bounded_arithmetic_bridge :
    (∀ {n d s k : ℕ}, 1 ≤ s → ∀ (C : PNP.AC0ParityLowerBound.AC0Circuit),
      C.WellFormed → C.varCount = n → IsPureAC0 C → C.depth ≤ d + 1 → C.gates.length ≤ s →
      fourierTailWeightGe (fun x : Fin n → Bool => C.eval (List.ofFn x)) k ≤
        2 * Real.exp (-(k : ℝ) /
          (Real.exp 1 * (8 * (8 * Real.exp 1 ^ 2) ^ d * (Real.log ((2 * s : ℕ) : ℝ) + 1) ^ d)))) ∧
    ((∀ L Γ Δ, Nonempty (PNP.SecondOrderBoundedArith.V0CalcProof L Γ Δ) →
        Nonempty (PNP.SecondOrderBoundedArith.VTC0Proof L Γ Δ)) ∧
     (∀ L Γ Δ, Nonempty (PNP.SecondOrderBoundedArith.VTC0Proof L Γ Δ) →
        Nonempty (PNP.SecondOrderBoundedArith.VNC1Proof L Γ Δ)) ∧
     (∀ L Γ Δ, Nonempty (PNP.SecondOrderBoundedArith.VNC1Proof L Γ Δ) →
        Nonempty (PNP.SecondOrderBoundedArith.V1Proof L Γ Δ)) ∧
     Nonempty (PNP.SecondOrderBoundedArith.VTC0Proof [] []
       [.bExStr 1 (.len 0) PNP.ParisWilkieAC0FregeIndependence.isParityPrefixForm]) ∧
     Nonempty (PNP.SecondOrderBoundedArith.VTC0Proof [] []
       [.s0 (.neg PNP.SecondOrderBoundedArith.phpSigmaB0Form)]) ∧
     IsEmpty (PNP.SecondOrderBoundedArith.V0CalcProof [] []
       [.bExStr 1 (.len 0) PNP.ParisWilkieAC0FregeIndependence.isParityPrefixForm])) :=
  ⟨fun hs C hwf hvc hpure hdep hlen =>
      (rossman19_theorem14_fourier_tail_lmn
        (ac0Circuit_criticality_bound hs C hwf hvc hpure hdep hlen) _).1,
   v0_vtc0_vnc1_unconditional_witnessing_contrast.1⟩

/-- **Peano-Free Barrier Bridge 4 — Choice-Free Constructive Separations (`GrandBarrierSynthesis`):**
pairs Rossman's Appendix A `PARITY_k ∧ AND_t` average-sensitivity sharpness (`Theorem 31`) and
Section 9 canonical-tree monotonicity refutation (`7 < 8`, `2^m + 3 < 2^{m + 1}`) with
`unconditional_constructive_separations_choice_free`. -/
theorem rossman19_choice_free_constructive_bridge :
    (∀ {k : ℕ} (hk : 1 ≤ k) (t : ℕ),
      avgSens (parityAndFun k t) = ((k + t : ℕ) : ℝ) * (2 : ℝ)⁻¹ ^ t ∧
      avgSens (parityAndFun k t) =
        2 * acceptProb (parityAndFun k t) *
          Real.logb 2 (((parityAndDNF k t hk).length : ℝ) / acceptProb (parityAndFun k t))) ∧
    (∀ m : ℕ, 2 ≤ m →
      (sec9Formula m).IsRegular ![m + 2, 2 ^ m + 1] ∧
      (canonTree (constChain2 (emptyRestr : Restriction (m + 2))) (sec9Formula m)).branchCount = 2 ^ m + 3 ∧
      (canonTree (constChain2 (emptyRestr : Restriction (m + 2)))
        ((sec9Formula m).restrict (singleRestr 0 false))).branchCount = 2 ^ (m + 1)) ∧
    (∀ {n : Nat} (f : PNP.FiniteSearch.Formula n),
      PNP.WhiteBoxTableauDiagonal.satActiveVars f = PNP.FiniteSearch.sat f) :=
  ⟨fun hk t =>
      let h := rossman19_theorem31_sharpness_witness hk t
      ⟨h.2.2.2.1, h.2.2.2.2⟩,
   fun m hm =>
      let h := (rossman19_sec9_monotonicity_refutation.2 m hm)
      ⟨h.1, h.2.1, h.2.2.1⟩,
   unconditional_constructive_separations_choice_free.1⟩

/-- **Peano-Free Unconditional Regular-Formula Criticality Atlas
(`regular_formula_criticality_unconditional_atlas`):**
unites without any Peano consistency hypothesis:
1. Full Rossman (2019) Theorem 3 regular-formula criticality, `DeMorganAC0` criticality, and
   `[R19-E1]`–`[R19-E9]` errata witnesses & repairs;
2. Pure `AC0Circuit` criticality and cross-module Fourier/KKL/BBCMW bridges;
3. All four Peano-free complexity-barrier bridges (algebrization, natural proofs, Pich
   `V⁰`/`VTC⁰`/`VNC¹`, and choice-free constructive separations). -/
theorem regular_formula_criticality_unconditional_atlas :
    (∀ {n d : ℕ} (fanins : Fin (d + 1) → ℕ), (∀ i, 1 ≤ fanins i) →
      ∀ (F : RegFormula n (d + 1)), F.IsRegular fanins →
        IsCritical F.eval (rossmanRegularCriticalityBound d (regFaninSize fanins))) ∧
    (∀ {n d s : ℕ}, 1 ≤ s → ∀ (C : PNP.AC0ParityLowerBound.AC0Circuit),
      C.WellFormed → C.varCount = n → IsPureAC0 C → C.depth ≤ d + 1 → C.gates.length ≤ s →
      IsCritical (fun x : Fin n → Bool => C.eval (List.ofFn x))
        (8 * (8 * Real.exp 1 ^ 2) ^ d * (Real.log ((2 * s : ℕ) : ℝ) + 1) ^ d)) ∧
    (∀ {n d s k : ℕ}, 1 ≤ d → 2 ≤ s → 1 ≤ k → ∀ (C : DeMorganAC0 n),
      C.WellFormed → C.depth ≤ d + 1 → C.gates.length ≤ s →
      fourierTailWeightGe C.eval k ≤
        2 * Real.exp (-(k : ℝ) /
          (Real.exp 1 * (8 * (8 * Real.exp 1 ^ 2) ^ d * (Real.log (s : ℝ) + 1) ^ d))) ∧
      fourierTailWeight C.eval k ≤ (896 * (Real.logb 2 (s : ℝ) + 1)) ^ d / (k : ℝ)) ∧
    ((PNP.OracleComplexityClasses.InNPA sepOracle (PNP.CircuitClosureOracle.satBool sepOracle) ∧
        ¬ PNP.OracleComplexityClasses.InPA (algExtOracle sepOracle)
            (PNP.CircuitClosureOracle.satBool sepOracle)) ∧
      (PNP.OracleComplexityClasses.InNPA (algExtOracle sepOracle)
          (PNP.CircuitClosureOracle.satBool (algExtOracle sepOracle)) ∧
        ¬ PNP.OracleComplexityClasses.InPA sepOracle
            (PNP.CircuitClosureOracle.satBool (algExtOracle sepOracle)))) ∧
    (∀ {S invDenom : Nat → Nat} (F : PRFEnsemble S), PRFSecure F invDenom →
      ∀ P : TruthTableProperty,
        ¬ (ConstructiveProperty P ∧ LargeDensity P invDenom ∧ UsefulAgainstBitSize P S)) ∧
    IsEmpty (PNP.SecondOrderBoundedArith.V0CalcProof [] []
      [.bExStr 1 (.len 0) PNP.ParisWilkieAC0FregeIndependence.isParityPrefixForm]) ∧
    (∀ {n : Nat} (f : PNP.FiniteSearch.Formula n),
      PNP.WhiteBoxTableauDiagonal.satActiveVars f = PNP.FiniteSearch.sat f) :=
  ⟨rossman19_relativization_algebrization_bridge.1,
   ac0_criticality_boppana_gkkrw_bbcmw_bridge.1,
   fun hd hs hk C hwf hdep hlen =>
     let h := deMorganAC0_fourier_lmn_vs_boppana_and_raztal hd hs hk C hwf hdep hlen
     ⟨h.1.2.1, h.2.1⟩,
   rossman19_relativization_algebrization_bridge.2.2,
   rossman19_natural_proofs_bridge.2,
   rossman19_pich_bounded_arithmetic_bridge.2.2.2.2.2.2,
   rossman19_choice_free_constructive_bridge.2.2⟩

/-! ## Section 4: Isolated Peano Grand-Barrier Capstone & Concrete `decide` Witness -/

/-- **Isolated Peano-Consistency Grand-Barrier Capstone
(`regular_formula_criticality_peano_grand_barrier_capstone`):**
the *sole* theorem across all six Rossman (2019) modules carrying
`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`, pairing the unconditional regular
`AC⁰` formula and circuit criticality frontier with the repository's four-barrier synthesis
(`GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`). -/
theorem regular_formula_criticality_peano_grand_barrier_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    (∀ {n d : ℕ} (fanins : Fin (d + 1) → ℕ), (∀ i, 1 ≤ fanins i) →
      ∀ (F : RegFormula n (d + 1)), F.IsRegular fanins →
        IsCritical F.eval (rossmanRegularCriticalityBound d (regFaninSize fanins))) ∧
    (∀ {n d s : ℕ}, 1 ≤ s → ∀ (C : PNP.AC0ParityLowerBound.AC0Circuit),
      C.WellFormed → C.varCount = n → IsPureAC0 C → C.depth ≤ d + 1 → C.gates.length ≤ s →
      IsCritical (fun x : Fin n → Bool => C.eval (List.ofFn x))
        (8 * (8 * Real.exp 1 ^ 2) ^ d * (Real.log ((2 * s : ℕ) : ℝ) + 1) ^ d)) ∧
    (∀ {S invDenom : Nat → Nat} (F : PRFEnsemble S), PRFSecure F invDenom →
      ∀ P : TruthTableProperty,
        ¬ (ConstructiveProperty P ∧ LargeDensity P invDenom ∧ UsefulAgainstBitSize P S)) ∧
    (PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
        (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle) ∧
      ¬ PNP.OracleCounterexample.RelativizedQ1 ∧
      ¬ PNP.OracleCounterexample.RelativizedQ2 ∧
      ¬ PNP.OracleCounterexample.RelativizedQ3 ∧
      ¬ PNP.OracleCounterexample.RelativizedQ4) := by
  have h1 := regular_formula_criticality_unconditional_atlas
  have h4 := four_barrier_and_escape_route_synthesis
  exact ⟨h1.1, h1.2.1, h1.2.2.2.2.1,
    ⟨h4.1.1.1, h4.1.1.2.1, h4.1.1.2.2.1, h4.1.1.2.2.2.1, h4.1.1.2.2.2.2.1⟩⟩

/-- Concrete `decide` witnesses exercising `regFaninSize`, `sec9Formula`, `parityVec`,
`parityAndFun`, and `majWord` across the Rossman (2019) formalization. -/
theorem regular_formula_criticality_atlas_decide_witness :
    regFaninSize ![4, 5] = 5 ∧
    (sec9Formula 2).2.length = 5 ∧
    parityVec (fun i : Fin 4 => decide (i.val = 0 ∨ i.val = 2)) = false ∧
    parityAndFun 3 2 (fun _ => true) = true ∧
    majWord [true, false, true] = true := by
  decide

end PNP.RegularFormulaCriticalityRossman19Atlas
