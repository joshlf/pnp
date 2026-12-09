/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.KS22SetMultilinearFormulaLBTheorem
import PNP.LSTSharpnessAndWitnessTheorem
import PNP.AlgebrizationBarrier
import PNP.NaturalProofsBarrier
import PNP.PichVTC0AndVNC1Unprovability
import PNP.GrandBarrierSynthesis

/-!
# Kush–Saraf '22 Sharpness Atlas, `IMM` vs. `NW` Escalation Contrast, and Four-Barrier Integration

This atlas module unifies the bounded-depth (`Theorem 9`, `1/Δ` exponent) and unbounded-depth
(`Theorem 12`, `log d` exponent) Nisan–Wigderson set-multilinear lower bounds of Deepanshu Kush and
Shubhangi Saraf (*Improved Low-Depth Set-Multilinear Circuit Lower Bounds*, *CCC '22*, LIPIcs
Vol. 234, pp. 38:1–38:17, `doi:10.4230/LIPIcs.CCC.2022.38`, preprint `arXiv:2205.00611`,
`doi:10.48550/arXiv.2205.00611`) with the `IMM` sharpness frontiers (`LST '21`, matching
`cslib-frontier`'s `SetMultilinearLowerBound.lean` scope on `IMM`), repaired literature errata
`[KS22-E1..E4]` / `[P2-KS22-CATCH-1]`, and the repository's four complexity barriers:

1. **All-Field Bounded & Unbounded `NW` Lower-Bound Atlas (`Section 1`):**
   - Full imbalanced relative partial-derivative rank `= 1` for `nwPolyGF2` across every `[Field F]`
     and every balanced word (`nwPolyGF2_evalImbalancedRelRank_eq_one`).
   - Bounded-depth `d^{Ω(d^{1/Δ} / Δ)}` formula and tree-DAG lower bounds
     (`ks22_nw_boundedDepth_formula_lb`, `ks22_nw_boundedDepth_treeDAG_circuit_lb`) with explicit
     `48 * Δ ≤ rootFloor (2 * n') Δ` threshold (`[P2-KS22-CATCH-1]`).
   - Unbounded-depth `d^{Ω(log d)}` binary formula, n-ary `SetMultilinFormula`, and `AlgIsTreeDAG`
     lower bounds (`ks22_nw_unbounded_binFormula_lb`, `ks22_nw_unbounded_setMultilin_formula_lb`,
     `ks22_nw_unbounded_treeDAG_circuit_lb`), paired with general centroid balancing
     (`ks22_arithFormula_centroid_bridge`).
2. **Sharpness Contrasts: `IMM` `1/(2^Δ - 1)` Escalation Limit vs. `NW` `1/Δ` & Errata (`Section 2`):**
   - Contrasts `LST`'s `Δ = Ω(log log d)` escalation limit on `immPoly` (`1/(2^Δ - 1)`, together
     with the explicit poly-size `O(log d)`-depth `immPoly` upper bound in
     `sharpness_depth_loglog_escalation_limit` and `witness_loglog_depth_threshold`, complementing
     `cslib-frontier`'s `SetMultilinearLowerBound.lean`) against KS '22's `1/Δ` bounded-depth
     `NW` scaling (`Δ ≤ o(log d / log log d)`) and `log d` unbounded-depth scaling.
   - Contrasts balanced `1:1` collapse (`sharpness_balanced_word_collapse`) with KS '22's balanced
     `{±k}`-valued NW concentration (`ks22_claim15_first_quarter_concentration`,
     `ks22_boundedDepth_relRank_ub`, `ks22_unbounded_relRank_ub`) and attaches all four kernel-verified
     counterexamples to `[KS22-E1..E4]`.
3. **Barrier Integration (`Sections 3–4`):**
   - Connects directly to Aaronson–Wigderson algebrization (`AlgebrizationBarrier`),
     Razborov–Rudich natural proofs (`NaturalProofsBarrier`), and Pich–Krajíček `V⁰` / `VTC⁰` /
     `VNC¹` bounded-arithmetic unprovability (`PichVTC0AndVNC1Unprovability`), with
     `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` isolated strictly to the final
     capstone (`ks22_grand_barrier_and_sharpness_capstone`).
-/

set_option autoImplicit false

namespace PNP.KS22SetMultilinearSharpnessAtlas

open PNP.LSTSetMultilinearImbalancedCore
open PNP.KS22NWSetMultilinearCore
open PNP.KS22ClubbingAndBinomialCore
open PNP.KS22SetMultilinearFormulaLBTheorem
open PNP.LSTSharpnessAndWitnessTheorem
open PNP.ArithmeticFormulaCentroidBalancingCore

/-! ## Section 1: All-Field Bounded & Unbounded `NW` Set-Multilinear Lower-Bound Atlas -/

/-- **All-Field Kush–Saraf '22 `NW` Separation Atlas (`ks22_all_field_nw_separation_atlas`):**
Packages over every `[Field F]` and `[CommSemiring R]`:
1. Full imbalanced rank `= 1` for `nwPolyGF2` (`Claim 8`),
2. Bounded-depth formula and `AlgIsTreeDAG` lower bounds (`Theorem 9`: `d^{r/(48Δ)} < size`),
3. Saptharishi centroid product decomposition (`Lemma 13`) & general formula centroid balancing,
4. Unbounded-depth binary formula, n-ary `SetMultilinFormula`, and `AlgIsTreeDAG` lower bounds
   (`Theorem 12`: `d^{Nat.log 2 d / 240} < size`). -/
theorem ks22_all_field_nw_separation_atlas :
    (∀ (F : Type) [Field F] {n' k : Nat} (hk : 1 ≤ k) {w : WordSig (2 * n')}
        (hw : ∀ i, (w i).natAbs = k) (hd : 2 * n' ≤ 4 ^ k),
        IsSetMultilinearOn w Finset.univ (nwPolyGF2 F hk hw hd) ∧
        ((posIndices w Finset.univ).card = n' →
          evalImbalancedRelRank F w Finset.univ (nwPolyGF2 F hk hw hd) = 1)) ∧
    (∀ (F : Type) [Field F] {n' k Δ : Nat} (hk : 1 ≤ k) (hd : 2 * n' ≤ 4 ^ k),
        1 ≤ Δ → 48 * Δ ≤ rootFloor (2 * n') Δ →
        ∀ (F₀ : SetMultilinFormula F (constWord (2 * n') k)),
        F₀.WellFormed → F₀.blockSet = Finset.univ → F₀.prodDepth ≤ Δ →
        F₀.eval = nwPolyGF2 F hk (constWord_natAbs (2 * n') k) hd →
        (2 * n') ^ (rootFloor (2 * n') Δ / (48 * Δ)) < F₀.size) ∧
    (∀ (F : Type) [Field F] {n' k Δ : Nat} (hk : 1 ≤ k) (hd : 2 * n' ≤ 4 ^ k),
        1 ≤ Δ → 48 * Δ ≤ rootFloor (2 * n') Δ →
        ∀ (C : SetMultilinAlgCircuit F (constWord (2 * n') k)),
        C.WellFormed → AlgIsTreeDAG C → C.wireSet C.out = Finset.univ → C.prodDepth ≤ Δ →
        C.eval = nwPolyGF2 F hk (constWord_natAbs (2 * n') k) hd →
        (2 * n') ^ (rootFloor (2 * n') Δ / (48 * Δ)) < C.size) ∧
    (∀ (R : Type) [CommSemiring R] {d : Nat} {w : WordSig d}
        (G : BinSetMultilinFormula R w), G.WellFormed → 1 ≤ G.blockSet.card →
        ∃ summands : List (R × List (BinSetMultilinFormula R w)),
          summands.length ≤ G.leafSize ∧
          G.eval = (summands.map fun p => p.1 • (p.2.map BinSetMultilinFormula.eval).prod).sum ∧
          ∀ p ∈ summands, CentroidProductTerm G.blockSet p.2) ∧
    (∀ (F : Type) [Field F] {n' k : Nat} (hk : 1 ≤ k) (hd : 2 * n' ≤ 4 ^ k),
        256 ≤ Nat.log 2 (2 * n') →
        ∀ (G : BinSetMultilinFormula F (constWord (2 * n') k)),
        G.WellFormed → G.blockSet = Finset.univ →
        G.eval = nwPolyGF2 F hk (constWord_natAbs (2 * n') k) hd →
        (2 * n') ^ (Nat.log 2 (2 * n') / 240) < G.leafSize) ∧
    (∀ (F : Type) [Field F] {n' k : Nat} (hk : 1 ≤ k) (hd : 2 * n' ≤ 4 ^ k),
        256 ≤ Nat.log 2 (2 * n') →
        ∀ (F₀ : SetMultilinFormula F (constWord (2 * n') k)),
        F₀.WellFormed → F₀.blockSet = Finset.univ →
        F₀.eval = nwPolyGF2 F hk (constWord_natAbs (2 * n') k) hd →
        (2 * n') ^ (Nat.log 2 (2 * n') / 240) < F₀.size) ∧
    (∀ (F : Type) [Field F] {n' k : Nat} (hk : 1 ≤ k) (hd : 2 * n' ≤ 4 ^ k),
        256 ≤ Nat.log 2 (2 * n') →
        ∀ (C : SetMultilinAlgCircuit F (constWord (2 * n') k)),
        C.WellFormed → AlgIsTreeDAG C → C.wireSet C.out = Finset.univ →
        C.eval = nwPolyGF2 F hk (constWord_natAbs (2 * n') k) hd →
        (2 * n') ^ (Nat.log 2 (2 * n') / 240) < C.size) :=
  ⟨fun F _ _ _ hk _ hw hd =>
      ⟨nwPolyGF2_isSetMultilinearOn F hk hw hd,
       fun hpos => nwPolyGF2_evalImbalancedRelRank_eq_one F hk hw hd hpos⟩,
    fun F _ _ _ _ hk hd hΔ hthresh F₀ hWF huni hpd hev =>
      ks22_nw_boundedDepth_formula_lb F hk hd hΔ hthresh F₀ hWF huni hpd hev,
    fun F _ _ _ _ hk hd hΔ hthresh C hWF hTree huni hpd hev =>
      ks22_nw_boundedDepth_treeDAG_circuit_lb F hk hd hΔ hthresh C hWF hTree huni hpd hev,
    fun R _ _ _ G hWF hS => ks22_product_lemma R G hWF hS,
    fun F _ _ _ hk hd hm G hWF huni hev =>
      ks22_nw_unbounded_binFormula_lb F hk hd hm G hWF huni hev,
    fun F _ _ _ hk hd hm F₀ hWF huni hev =>
      ks22_nw_unbounded_setMultilin_formula_lb F hk hd hm F₀ hWF huni hev,
    fun F _ _ _ hk hd hm C hWF hTree huni hev =>
      ks22_nw_unbounded_treeDAG_circuit_lb F hk hd hm C hWF hTree huni hev⟩

/-! ## Section 2: Sharpness Atlas — `IMM` `1/(2^Δ - 1)` vs. `NW` `1/Δ` & Errata Witnesses -/

/-- **Kush–Saraf '22 vs. `LST '21` Sharpness Atlas (`ks22_vs_lst_imm_sharpness_atlas`):**
Contrasts:
1. Balanced `1:1` deterministic collapse (`sharpness_balanced_word_collapse`) vs. KS '22's
   random-sign `{±k}` concentration (`ks22_boundedDepth_relRank_ub`,
   `ks22_claim15_first_quarter_concentration`, `ks22_unbounded_relRank_ub`),
2. `LST`'s `Δ = Ω(log log d)` escalation limit on `immPoly` (`sharpness_depth_loglog_escalation_limit`
   + `O(log d)` poly-size upper bound, matching `cslib-frontier`'s `SetMultilinearLowerBound.lean`)
   vs. KS '22's `1/Δ` and `log d` unbounded-depth bounds (`Theorem 9` & `Theorem 12`),
3. General `{+, *}` `ArithFormula` centroid depth balancing (`ks22_arithFormula_centroid_bridge`),
4. All four kernel-verified counterexamples `[KS22-E1..E4]`. -/
theorem ks22_vs_lst_imm_sharpness_atlas :
    (∀ (F : Type) [Field F] {K m : Nat}, 1 ≤ K →
      (∀ k : Fin m, signedWeight (balWord K m) ({balEven k, balOdd k} : Finset _) = 0) ∧
      evalImbalancedRelRank F (balWord K m) Finset.univ (balDiagPoly F K m) = 1 ∧
      (∃ C : SetMultilinAlgCircuit F (balWord K m),
        C.WellFormed ∧ C.prodDepth ≤ 2 ∧ C.wireSet C.out = Finset.univ ∧
        C.eval = balDiagPoly F K m ∧ C.size ≤ m * (3 * 4 ^ K + 1) + 2)) ∧
    ((∀ {d Δ Λ : Nat}, 1 ≤ d → 1 ≤ Δ → 2 ≤ Λ → Nat.log 2 d + 2 ≤ 2 ^ (2 * Δ - 1) →
        d < Λ * lstBeta Λ (2 * Δ)) ∧
      (∀ (R : Type) [CommRing R] {n d : Nat} [NeZero n], 1 ≤ d →
        ∃ C : ConstDepthAlgCircuit R (d * (n * n)),
          C.WellFormed ∧ C.prodDepth ≤ Nat.log 2 d + 1 ∧
          C.eval = PNP.IteratedMatrixMultCore.immPoly R n d ∧
          C.wireSize ≤ 8 * d * (n ^ 3 + n ^ 2) + 1) ∧
      (2 * lstBeta 2 2 ≤ 100 ∧ 100 < 2 * lstBeta 2 4)) ∧
    (∀ (F : Type) [Field F] {d k : Nat}, 1 ≤ k → d ≤ 4 ^ k →
        ∀ (Δ : Nat), 1 ≤ Δ → ∀ (F₀ : SetMultilinFormula F (constWord d k)),
        F₀.WellFormed → F₀.prodDepth ≤ Δ → 2 ≤ F₀.blockSet.card →
        let r := rootFloor F₀.blockSet.card Δ
        signProb d (fun σ =>
          (F₀.size : ℚ) * (1 / 2 : ℚ) ^ (k * (r / 10)) < relrkAt F F₀ σ) ^ (12 * Δ) *
          (F₀.blockSet.card : ℚ) ^ r ≤ (F₀.size : ℚ) ^ (12 * Δ)) ∧
    (∀ {d : Nat} (S : Finset (Fin d)) (ps : List (Finset (Fin d))),
        CentroidBlockChain S ps → 256 ≤ Nat.log 2 S.card →
        let m := Nat.log 2 S.card
        signProb d (fun σ => (ps.map fun A => (signSum σ A).natAbs).sum ≤ m / 100) ^ 60 *
          (S.card : ℚ) ^ m ≤ 1) ∧
    (∀ (F : Type) [Field F] {d k : Nat}, 1 ≤ k →
        ∀ (G : BinSetMultilinFormula F (constWord d k)),
        G.WellFormed → 256 ≤ Nat.log 2 G.blockSet.card →
        let m := Nat.log 2 G.blockSet.card
        signProb d (fun σ =>
          (G.leafSize : ℚ) * (1 / 2 : ℚ) ^ (k * (m / 100 + 1)) < relrkAt F G.toFormula σ) ^ 60 *
          (G.blockSet.card : ℚ) ^ m ≤ (G.leafSize : ℚ) ^ 60) ∧
    (∀ (R : Type) (S : Type) [CommSemiring R] [CommSemiring S] {n : Nat}
        (φ : R →+* S) (x : Fin n → S) (F : ArithFormula R n),
        let B := balanceFormula F
        B.toMvPoly = F.toMvPoly ∧ B.evalRing φ x = F.evalRing φ x ∧
        B.leafSize ≤ 2 * F.leafSize ^ 2 ∧ B.depth ≤ 3 * ceilLog2 F.leafSize ∧
        B.prodDepth ≤ 2 * ceilLog2 F.leafSize) ∧
    ((∀ (w : WordSig 5), IsNonzeroWord w →
        (posIndices w Finset.univ).card ≠ (negIndices w Finset.univ).card) ∧
      (165625 * (2 ^ 36) ^ 12 < Nat.choose 24 12 * (Nat.choose 36 18) ^ 12 * 1296 ^ 3 ∧
        71479315 * (3195 ^ 6) < 2 ^ 24 * 113 ^ 6 * 1296 ^ 3) ∧
      (((List.range 32).countP fun j => decide (27 * 3 ^ (j + 1) ≤ 531441)) = 9 ∧
        9 < 3 * 32 / 4) ∧
      (let S : List Nat :=
        [2863311530, 954437177, 318145726, 106048575, 35349525, 11783175, 3927725, 1309242,
         436414, 145471, 48490, 16164, 5388, 1796, 598, 100, 67, 45, 30, 20, 13, 9, 6, 4, 2,
         2, 1, 1]
      S.length = 28 ∧ S.sum = 2 ^ 32 ∧
      (∀ j (hj : j + 1 < S.length),
        let R := (S.drop j).sum
        R ≤ 3 * S[j] ∧ 3 * S[j] ≤ 2 * R) ∧
      (S.countP fun s => decide (256 ≤ s)) = 15 ∧ 15 < 3 * S.length / 4)) :=
  ⟨fun F _ _ _ hK => sharpness_balanced_word_collapse F hK,
    ⟨sharpness_depth_loglog_escalation_limit.1,
     sharpness_depth_loglog_escalation_limit.2,
     witness_loglog_depth_threshold⟩,
    fun F _ _ _ hk hd4 Δ hΔ F₀ hWF hpd hS =>
      ks22_boundedDepth_relRank_ub F hk hd4 Δ hΔ F₀ hWF hpd hS,
    fun S ps hc hm => ks22_claim15_first_quarter_concentration S ps hc hm,
    fun F _ _ _ hk G hWF hm => ks22_unbounded_relRank_ub F hk G hWF hm,
    fun _ _ _ _ _ φ x F => ks22_arithFormula_centroid_bridge φ x F,
    ⟨ks22_erratum_e1_odd_degree_counterexample,
     ks22_erratum_e2_delta1_counterexample,
     ks22_erratum_e3_literal_three_quarters_counterexample,
     ks22_erratum_e4_residual_three_quarters_counterexample⟩⟩

/-! ## Section 3: Algebrization, Natural Proofs, and Bounded-Arithmetic Barriers -/

/-- **Classical & Bounded-Arithmetic Barrier Anchors (`ks22_classical_and_bounded_arithmetic_barrier_anchors`):**
Links KS '22 algebraic set-multilinear lower bounds directly to the repository's unconditional
and PRF-conditional barriers (with zero arithmetic consistency assumption):
1. Aaronson–Wigderson bidirectional algebrization barrier (`algebrization_prevents_p_eq_np_and_p_neq_np`),
2. Razborov–Rudich natural proofs barrier (`razborov_rudich_natural_proofs_barrier`),
3. Unconditional `V⁰ ⊊ VTC⁰ ⊆ VNC¹` witnessing separation and `TC⁰`/`NC¹`-PRF unprovability
   (`v0_vtc0_vnc1_unconditional_witnessing_contrast`,
   `vtc0_cannot_prove_superpoly_circuit_lb_of_tc0_prf`,
   `vnc1_cannot_prove_superpoly_circuit_lb_of_nc1_prf`). -/
theorem ks22_classical_and_bounded_arithmetic_barrier_anchors :
    (((∀ L : List Bool → Bool,
          PNP.OracleComplexityClasses.InNPA
            (PNP.AlgebrizationBarrier.algExtOracle PNP.AlgebrizationBarrier.algFixOracle) L →
          PNP.OracleComplexityClasses.InPA
            (PNP.AlgebrizationBarrier.algExtOracle PNP.AlgebrizationBarrier.algFixOracle) L) ∧
        PNP.OracleComplexityClasses.InPA
          (PNP.AlgebrizationBarrier.algExtOracle PNP.SelfReduciblePSPACE.bstarQBF)
          (PNP.SelfReduciblePSPACE.qbfOracleSatBool PNP.SelfReduciblePSPACE.bstarQBF)) ∧
      ((PNP.OracleComplexityClasses.InNPA PNP.AlgebrizationBarrier.sepOracle
            (PNP.CircuitClosureOracle.satBool PNP.AlgebrizationBarrier.sepOracle) ∧
          ¬ PNP.OracleComplexityClasses.InPA
            (PNP.AlgebrizationBarrier.algExtOracle PNP.AlgebrizationBarrier.sepOracle)
            (PNP.CircuitClosureOracle.satBool PNP.AlgebrizationBarrier.sepOracle)) ∧
        (PNP.OracleComplexityClasses.InNPA
            (PNP.AlgebrizationBarrier.algExtOracle PNP.AlgebrizationBarrier.sepOracle)
            (PNP.CircuitClosureOracle.satBool
              (PNP.AlgebrizationBarrier.algExtOracle PNP.AlgebrizationBarrier.sepOracle)) ∧
          ¬ PNP.OracleComplexityClasses.InPA PNP.AlgebrizationBarrier.sepOracle
            (PNP.CircuitClosureOracle.satBool
              (PNP.AlgebrizationBarrier.algExtOracle PNP.AlgebrizationBarrier.sepOracle))))) ∧
    (∀ {S invDenom : Nat → Nat} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
      PNP.NaturalProofsBarrier.PRFSecure F invDenom →
      ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
        ¬ (PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
          PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
          PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S)) ∧
    ((∀ L Γ Δ,
        Nonempty (PNP.SecondOrderBoundedArith.V0CalcProof L Γ Δ) →
        Nonempty (PNP.SecondOrderBoundedArith.VTC0Proof L Γ Δ)) ∧
      (∀ L Γ Δ,
        Nonempty (PNP.SecondOrderBoundedArith.VTC0Proof L Γ Δ) →
        Nonempty (PNP.SecondOrderBoundedArith.VNC1Proof L Γ Δ)) ∧
      (∀ L Γ Δ,
        Nonempty (PNP.SecondOrderBoundedArith.VNC1Proof L Γ Δ) →
        Nonempty (PNP.SecondOrderBoundedArith.V1Proof L Γ Δ)) ∧
      IsEmpty (PNP.SecondOrderBoundedArith.V0CalcProof [] []
        [.bExStr 1 (.len 0) PNP.ParisWilkieAC0FregeIndependence.isParityPrefixForm])) :=
  ⟨⟨PNP.AlgebrizationBarrier.algebrization_prevents_p_eq_np_and_p_neq_np.1,
    PNP.AlgebrizationBarrier.algebrization_prevents_p_eq_np_and_p_neq_np.2.1⟩,
   PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier,
   ⟨PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast.1.1,
    PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast.1.2.1,
    PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast.1.2.2.1,
    PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast.1.2.2.2.2.2⟩⟩

/-! ## Section 4: Four-Barrier & Kush–Saraf '22 Grand Capstone -/

section Capstone

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder FFL.FirstOrder.Arithmetic

/-- **Grand Four-Barrier & Kush–Saraf '22 Sharpness Capstone
(`ks22_grand_barrier_and_sharpness_capstone`):**
Unites KS '22's bounded-depth (`1/Δ`) and unbounded-depth (`log d`) NW lower bounds, the `LST`
`IMM` sharpness frontiers (`1/(2^Δ - 1)` vs `1/Δ`), all four errata counterexamples
`[KS22-E1..E4]`, classical/bounded-arithmetic barrier anchors, and the full four-barrier
synthesis of `PNP.GrandBarrierSynthesis` (`[Entailment.Consistent Peano]` isolated strictly here). -/
theorem ks22_grand_barrier_and_sharpness_capstone [Entailment.Consistent Peano] :
    (∀ (F : Type) [Field F] {n' k Δ : Nat} (hk : 1 ≤ k) (hd : 2 * n' ≤ 4 ^ k),
        1 ≤ Δ → 48 * Δ ≤ rootFloor (2 * n') Δ →
        ∀ (F₀ : SetMultilinFormula F (constWord (2 * n') k)),
        F₀.WellFormed → F₀.blockSet = Finset.univ → F₀.prodDepth ≤ Δ →
        F₀.eval = nwPolyGF2 F hk (constWord_natAbs (2 * n') k) hd →
        (2 * n') ^ (rootFloor (2 * n') Δ / (48 * Δ)) < F₀.size) ∧
    (∀ (F : Type) [Field F] {n' k : Nat} (hk : 1 ≤ k) (hd : 2 * n' ≤ 4 ^ k),
        256 ≤ Nat.log 2 (2 * n') →
        ∀ (F₀ : SetMultilinFormula F (constWord (2 * n') k)),
        F₀.WellFormed → F₀.blockSet = Finset.univ →
        F₀.eval = nwPolyGF2 F hk (constWord_natAbs (2 * n') k) hd →
        (2 * n') ^ (Nat.log 2 (2 * n') / 240) < F₀.size) ∧
    ((∀ {d Δ Λ : Nat}, 1 ≤ d → 1 ≤ Δ → 2 ≤ Λ → Nat.log 2 d + 2 ≤ 2 ^ (2 * Δ - 1) →
        d < Λ * lstBeta Λ (2 * Δ)) ∧
      (∀ (R : Type) [CommRing R] {n d : Nat} [NeZero n], 1 ≤ d →
        ∃ C : ConstDepthAlgCircuit R (d * (n * n)),
          C.WellFormed ∧ C.prodDepth ≤ Nat.log 2 d + 1 ∧
          C.eval = PNP.IteratedMatrixMultCore.immPoly R n d ∧
          C.wireSize ≤ 8 * d * (n ^ 3 + n ^ 2) + 1)) ∧
    (∀ {S invDenom : Nat → Nat} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
      PNP.NaturalProofsBarrier.PRFSecure F invDenom →
      ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
        ¬ (PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
          PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
          PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S)) ∧
    (∀ q : PNP.GrandBarrierSynthesis.Word,
      PNP.OracleCounterexample.counterexampleOracle q = PNP.CircuitClosureOracle.bstar q) ∧
    (Peano ⊬ PNP.OracleCounterexample.counterexampleWordwiseEqBstar) ∧
    (∀ {B S D_bound T_fast : Nat → Nat},
      PNP.EasyWitnessWilliamsBridge.AlgorithmicLowerBoundHypothesis B S D_bound T_fast → False) := by
  have hgb := PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  exact ⟨ks22_all_field_nw_separation_atlas.2.1,
    ks22_all_field_nw_separation_atlas.2.2.2.2.2.1,
    ⟨ks22_vs_lst_imm_sharpness_atlas.2.1.1, ks22_vs_lst_imm_sharpness_atlas.2.1.2.1⟩,
    hgb.2.1.1,
    hgb.1.1.2.2.2.2.2.1,
    hgb.1.1.2.2.2.2.2.2,
    hgb.2.2.2.1⟩

end Capstone

end PNP.KS22SetMultilinearSharpnessAtlas
