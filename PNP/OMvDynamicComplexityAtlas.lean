/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.OMvAndDynamicReductionsCore
import PNP.DynamicMatrixInverseAndDETCore
import PNP.LarsenWilliamsOMvPolyMethodCore
import PNP.SparsificationAndFineGrainedETHAtlas
import PNP.IPZSERFReductionsAndETHSETH
import PNP.BerkowitzNC2DeterminantCore
import PNP.Mulmuley87ArbitraryFieldRankNC2Core
import PNP.WilliamsPolynomialMethod
import PNP.WilliamsACC0Bridge
import PNP.BeigelTaruiACCToSymPlusTheorem
import PNP.NaturalProofsBarrier
import PNP.GrandBarrierSynthesis

/-!
# `OMv` and Fine-Grained Dynamic Complexity Atlas

This capstone atlas unifies the three fine-grained dynamic complexity modules with the existing
library anchors across four architectural pillars:

1. **Fine-Grained `OMv`/`OuMv` & `ETH`/`SETH` Synthesis (`omv_eth_seth_fine_grained_atlas`):**
   Combines Boolean `OMv ↔ OuMv` equivalence (`omv_equiv_oumv_conjecture`), `HKNS '15` dynamic
   graph reductions (`s-t` reachability, shortest path, subgraph connectivity, triangle detection,
   bipartite matching, and diameter `3` vs. `4`), conditional dynamic lower bounds
   (`oumv_conjecture_implies_dynamic_lb`), and `CKL '18` cell-probe lower bounds
   (`ckl18_regime1_tradeoff`, `ckl18_regime2_tradeoff`, `ckl18_balance_point_tight`) with
   `SparsificationAndFineGrainedETHAtlas` (`sparsificationAtlas`) and
   `IPZSERFReductionsAndETHSETH` (`eth_of_seth`, `p_ne_np_of_seth`).

2. **Dynamic Algebraic Matrix Inverse, Determinant & `VNC²`/`NC²` Synthesis
   (`dynamic_algebraic_det_rank_atlas`):**
   Combines Sherman–Morrison–Woodbury (`sherman_morrison_inv`, `woodbury_inv`), the Matrix
   Determinant Lemma (`matrix_determinant_lemma`, `rankOneUpdate_isUnit_det_iff`), mandatory
   `ZMod 5` / `ZMod 2` invertibility guard counterexamples, and `BNS '19` dynamic inverse /
   determinant reductions (`bns19_block_inv_src_sink_eq_bilinear`, `bns19_oumv_via_dynamic_det`,
   `bns19_berkowitz_mulmuley_bridge`) with `BerkowitzNC2DeterminantCore` (`det_in_log2_depth_vp`,
   `detF2_in_NC2`) and `Mulmuley87ArbitraryFieldRankNC2Core` (`mulmuley_rank_formula`).

3. **`SYM⁺` / Polynomial Method & Larsen–Williams `OMv` Synthesis
   (`symPlus_poly_method_larsen_williams_atlas`):**
   Combines block-partitioned `OMv` (`boolMatVec_block_or`), `ACC⁰[2] ⊆ SYM⁺` compilation
   (`blockDotACC0_to_symPlus`), Razborov–Smolensky `𝔽₂` probabilistic polynomials
   (`or_prob_poly_exact_half`, `amplified_or_prob_poly_error`, `dotF2_fastZetaF2_batch`),
   Larsen–Williams's `n³ / 2^{Ω(√log n)}` speedup (`lw17_n3_over_exp_sqrt_log_n`), and
   `CKL '18` redundancy reconciliation (`lw17_respects_ckl18_barrier`) with
   `WilliamsPolynomialMethod` (`fastZetaF2_spec`), `WilliamsACC0Bridge`
   (`symPlus_batch_eval_spec`, `williams_symPlus_implies_nexp_lower_bound`), and
   `BeigelTaruiACCToSymPlusTheorem` (`beigelTarui_acc0_subset_symPlus`).

4. **Standard-Axiom Barriers & `Peano` Consistency Capstone
   (`omv_barriers_and_evasion_atlas`, `omv_dynamic_complexity_peano_capstone`):**
   Assembles the Razborov–Rudich barrier, anti-largeness, non-extensionality, and 7-way
   `¬InP satWord` equivalence without `Peano` consistency assumptions, isolating
   `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` strictly to the single final
   capstone theorem `omv_dynamic_complexity_peano_capstone`.

## References

- Monika Henzinger, Sebastian Krinninger, Danupon Nanongkai, and Thatchaphol Saranurak,
  *Unifying and Strengthening Hardness for Dynamic Problems via the Online Matrix-Vector
  Multiplication Conjecture*, STOC 2015, pp. 21–30, `doi:10.1145/2746539.2746609`.
- Jan van den Brand, Danupon Nanongkai, and Thatchaphol Saranurak, *Dynamic Matrix Inverse:
  Improved Algorithms and Matching Conditional Lower Bounds*, FOCS 2019, pp. 456–467,
  `doi:10.1109/FOCS.2019.00036`.
- Kasper Green Larsen and Ryan Williams, *Faster Online Matrix-Vector Multiplication*, SODA 2017,
  pp. 2182–2189, `doi:10.1137/1.9781611974782.142`.
- Diptarka Chakraborty, Lior Kamma, and Kasper Green Larsen, *Tight cell probe bounds for succinct
  Boolean matrix-vector multiplication*, STOC 2018, pp. 1297–1306,
  `doi:10.1145/3188745.3188830`.
-/

namespace PNP.OMvDynamicComplexityAtlas

open PNP.OMvAndDynamicReductionsCore
open PNP.DynamicMatrixInverseAndDETCore
open PNP.LarsenWilliamsOMvPolyMethodCore
open PNP.SparsificationAndFineGrainedETHAtlas
open PNP.IPZSERFReductionsAndETHSETH
open PNP.BerkowitzNC2Determinant
open PNP.Mulmuley87ArbitraryFieldRankNC2
open PNP.WilliamsPolynomialMethod
open PNP.WilliamsACC0Bridge
open PNP.BeigelTarui
open PNP.NaturalProofsBarrier
open PNP.GrandBarrierSynthesis

/-! ## Section 1: Fine-Grained `OMv`/`OuMv`, `HKNS '15`, `CKL '18`, & `ETH`/`SETH` Synthesis -/

/-- **Pillar 1 (`omv_eth_seth_fine_grained_atlas`):**
Unifies the static fine-grained complexity atlas (`SparsificationAndFineGrainedETHAtlas`,
`IPZSERFReductionsAndETHSETH`) with the dynamic fine-grained `OMv`/`OuMv` framework (`HKNS '15`)
and unconditional succinct cell-probe bounds (`CKL '18`). -/
theorem omv_eth_seth_fine_grained_atlas :
    -- (1) Static Sparsification & Fine-Grained ETH/SETH Atlas (`SETH ⇒ ETH ⇒ P ≠ NP`):
    (SparsificationAtlas ∧
      (∀ (M : TimeModel), (∀ k, (kSATtoThreeSAT k).Efficient M) →
        SETH M → (∀ NP : ParamProblem → Prop, NP (kSAT 3) → ¬ ∀ A, NP A → InP M A))) ∧
    -- (2) Exact `OMv ↔ OuMv` bilinear identity & rectangular `γ`-`OuMv` padding:
    ((∀ {m n : ℕ} (u : BoolVec m) (M : BoolMat m n) (v : BoolVec n),
        boolBilinear u M v = boolDot u (boolMatVec M v)) ∧
      (∀ {n₁ n₂ n₃ N : ℕ} (_ : n₁ ≤ N) (_ : n₂ ≤ N) (I : GammaOuMvInstance n₁ n₂ n₃)
        (t : Fin n₃),
        boolBilinear (padBoolVec (N := N) (I.uQueries t)) (padBoolMat (N := N) I.mat)
          (padBoolVec (N := N) (I.vQueries t)) = I.answers t)) ∧
    -- (3) `HKNS '15` Dynamic Graph Reductions (`s-t` reachability, subgraph conn., triangle,
    --     bipartite matching, and diameter `3` vs. `4`):
    ((∀ {n : ℕ} (M : BoolMat n n) (u v : BoolVec n),
        (boolBilinear u M v = true ↔ HasDirPath (oumvReachEdge M u v) .src .sink) ∧
        (boolBilinear u M v = true ↔
          HasDirPath (activeSubgraphEdge (oumvSubgraphBaseEdge M) (oumvSubgraphActive u v))
            .src .sink) ∧
        (boolBilinear u M v = true ↔ HasTriangle (oumvTriangleEdge M u v)) ∧
        (boolBilinear u M v = true ↔
          Nonempty (EdgeMatching (oumvMatchEdge M u v) (2 * n + 1)))) ∧
      (∀ {n : ℕ} (M : BoolMat n n) (u v : BoolVec n) {i₀ j₀ : Fin n},
        u i₀ = true → v j₀ = true →
        ((∃ k ≤ 3, DirPath (oumvDiamEdge M u v) .src .sink k) ↔ boolBilinear u M v = true) ∧
        DirPath (oumvDiamEdge M u v) .src .sink 4)) ∧
    -- (4) Conditional `OuMv` dynamic lower bound (`HKNS '15`) & unconditional `CKL '18` bounds:
    ((∀ {OuMvModel : OnlineSolverCost → Prop} {c_u : ℕ}, 1 ≤ c_u →
        OuMvConjecture OuMvModel → ∀ D : DynamicAlgCost,
        OuMvModel (dynamicToOuMvCost D c_u) → ¬ BreaksDynamicOMvThreshold D) ∧
      (∀ {P : CellProbeOMvParams} {B_saved metaBits L : ℕ},
        P.n < P.r → P.r < P.n * P.n →
        CKL18EncodingCertificate P B_saved metaBits L →
        P.n ^ 3 ≤ P.r * B_saved →
        P.n ^ 3 ≤ 2 * L * (P.t_q * P.w * P.r)) ∧
      (∀ (m w : ℕ), 2 ≤ m → 1 ≤ w →
        let n := m ^ 2
        let r := m ^ 3
        let t_q := m ^ 3
        r * t_q = n ^ 3 ∧ n ^ 3 ≤ t_q * w * r)) := by
  refine ⟨⟨sparsificationAtlas, fun M hR hseth NP h3 => p_ne_np_of_seth M hR hseth NP h3⟩,
    ⟨fun u M v => boolBilinear_eq_dot_matVec u M v, fun h1 h2 I t => gammaOuMv_pad_exact h1 h2 I t⟩,
    ⟨fun M u v => ⟨(oumv_iff_dynamic_reachability M u v).1,
        oumv_iff_subgraph_connectivity M u v,
        oumv_iff_dynamic_triangle M u v,
        (oumv_iff_dynamic_matching M u v).2.2⟩,
      by
        intro _n M u v _i0 _j0 hu hv
        exact let hd := oumv_iff_dynamic_diameter M u v hu hv; ⟨hd.2.2.1, hd.2.2.2⟩⟩,
    ⟨fun hc hO D hR => oumv_conjecture_implies_dynamic_lb hc hO D hR,
      fun hlo hhi E hreg => ckl18_regime1_tradeoff hlo hhi E hreg,
      fun m w hm hw => let hb := ckl18_balance_point_tight m w 1 hm hw
        ⟨hb.2.2.1, hb.2.2.2.1⟩⟩⟩

/-! ## Section 2: Dynamic Algebraic Matrix Inverse, Determinant & `VNC²`/`NC²` Synthesis -/

/-- **Pillar 2 (`dynamic_algebraic_det_rank_atlas`):**
Unifies Sherman–Morrison–Woodbury, the Matrix Determinant Lemma with its exact `1 + vᵀ A⁻¹ u ≠ 0`
guard, mandatory `ZMod 5` / `ZMod 2` singular counterexamples, `BNS '19` nilpotent-series dynamic
inverse & determinant reductions, Berkowitz's `DET ∈ VNC² ⊆ VP` / `DET_{𝔽₂} ∈ NC²`, and
Mulmuley's arbitrary-field rank formula. -/
theorem dynamic_algebraic_det_rank_atlas :
    -- (1) Sherman–Morrison, Woodbury, and Matrix Determinant Lemma over every field `F`:
    ((∀ {F : Type*} [Field F] {n : ℕ} (A : Matrix (Fin n) (Fin n) F) (u v : Fin n → F),
        IsUnit A.det → smDenom A u v ≠ 0 →
        IsUnit (rankOneUpdate A u v).det ∧
        (rankOneUpdate A u v)⁻¹ = shermanMorrisonCandidate A u v) ∧
      (∀ {F : Type*} [Field F] {n k : ℕ} (A : Matrix (Fin n) (Fin n) F)
        (U : Matrix (Fin n) (Fin k) F) (V : Matrix (Fin k) (Fin n) F),
        IsUnit A.det → IsUnit (1 + V * A⁻¹ * U).det →
        IsUnit (A + U * V).det ∧ (A + U * V)⁻¹ = woodburyCandidate A U V) ∧
      (∀ {F : Type*} [Field F] {n : ℕ} (A : Matrix (Fin n) (Fin n) F) (u v : Fin n → F),
        IsUnit A.det →
        (rankOneUpdate A u v).det = A.det * smDenom A u v ∧
        (IsUnit (rankOneUpdate A u v).det ↔ smDenom A u v ≠ 0))) ∧
    -- (2) Mandatory `ZMod 5` and `ZMod 2` guard-violation witnesses:
    ((IsUnit zmod5BaseA.det ∧ smDenom zmod5BaseA zmod5SingU zmod5SingV = 0 ∧
        ¬ IsUnit (rankOneUpdate zmod5BaseA zmod5SingU zmod5SingV).det) ∧
      (IsUnit (1 : Matrix (Fin 2) (Fin 2) (ZMod 2)).det ∧
        smDenom (1 : Matrix (Fin 2) (Fin 2) (ZMod 2)) zmod2UnitE0 zmod2UnitE0 = 0 ∧
        ¬ IsUnit
          (rankOneUpdate (1 : Matrix (Fin 2) (Fin 2) (ZMod 2)) zmod2UnitE0 zmod2UnitE0).det)) ∧
    -- (3) `BNS '19` dynamic matrix inverse & dynamic determinant reductions + `Berkowitz`/`Mulmuley`:
    ((∀ {F : Type*} [Field F] {n : ℕ} (M : Matrix (Fin n) (Fin n) F) (u v : Fin n → F),
        dotProduct u (Matrix.mulVec M v) ≠ 0 ↔
          (1 - bnsFinAdj M u v)⁻¹ (bnsIdxEquiv n (bnsSrc n)) (bnsIdxEquiv n (bnsSink n)) ≠ 0) ∧
      (∀ {F : Type*} [Field F] {n : ℕ} (M : Matrix (Fin n) (Fin n) F) (u v : Fin n → F),
        let A := 1 - bnsFinAdj M u v
        let eSrc := bnsUnitVec (F := F) (n := n) (bnsSrc n)
        let eSink := bnsUnitVec (F := F) (n := n) (bnsSink n)
        (rankOneUpdate A eSink eSrc).det = 1 + dotProduct u (Matrix.mulVec M v)) ∧
      (∀ (R : Type) [CommRing R],
        InVNC2 R (PNP.MultilinearCircuitVsFormulaAtlas.detFamily R) ∧
        PNP.IdealProofSystem.InVP R (PNP.MultilinearCircuitVsFormulaAtlas.detFamily R)) ∧
      InBoolNC2 (fun m => m * m) detF2Bool ∧
      (∀ {K : Type} [Field K] {m n : ℕ} (A : Matrix (Fin m) (Fin n) K),
        2 * A.rank + (mulmuleyFinMat A).charpoly.natTrailingDegree = m + n)) := by
  refine ⟨⟨fun A u v hA hsm => sherman_morrison_inv A u v hA hsm,
      fun A U V hA hC => woodbury_inv A U V hA hC,
      fun A u v hA => ⟨matrix_determinant_lemma A u v hA,
        rankOneUpdate_isUnit_det_iff A u v hA⟩⟩,
    ⟨⟨zmod5_sherman_morrison_guard_violation.1, zmod5_sherman_morrison_guard_violation.2.1,
        zmod5_sherman_morrison_guard_violation.2.2.2⟩,
      ⟨zmod2_sherman_morrison_guard_violation.1, zmod2_sherman_morrison_guard_violation.2.1,
        zmod2_sherman_morrison_guard_violation.2.2.2⟩⟩,
    ⟨fun M u v => bns19_oumv_via_dynamic_inverse M u v,
      fun M u v => (bns19_oumv_via_dynamic_det M u v).1,
      fun R _ => det_in_log2_depth_vp R,
      detF2_in_NC2,
      fun A => mulmuleyFinMat_rank_formula A⟩⟩

/-! ## Section 3: `SYM⁺` / Polynomial Method & Larsen–Williams `OMv` Synthesis -/

/-- **Pillar 3 (`symPlus_poly_method_larsen_williams_atlas`):**
Unifies `WilliamsPolynomialMethod` (`fastZetaF2`, `williams_polynomial_batch_implies_nexp_lower_bound`),
`WilliamsACC0Bridge` (`symPlus_batch_eval_spec`, `williams_symPlus_implies_nexp_lower_bound`),
`BeigelTaruiACCToSymPlusTheorem` (`beigelTarui_acc0_subset_symPlus`,
`beigelTarui_modPoly_williams_nexp_lower_bound`), and `LarsenWilliamsOMvPolyMethodCore`
(`blockDotACC0_to_symPlus`, `or_prob_poly_exact_half`, `amplified_or_prob_poly_error`,
`lw17_n3_over_exp_sqrt_log_n`, `lw17_respects_ckl18_barrier`). -/
theorem symPlus_poly_method_larsen_williams_atlas :
    -- (1) Block `ACC⁰[2] ⊆ SYM⁺` compilation via `BeigelTarui`:
    ((∀ {s : ℕ} (row : BoolVec s),
        ∃ SP : SymPlusCircuit s,
          ∀ w : PNP.OracleCircuit.Word, w.length = s →
            SP.evalWord w = boolDot row (wordToFinVec (n := s) w)) ∧
      (∀ (m n d : ℕ) (C : ACC0Circuit m),
        2 ≤ m → C.WellFormed → C.varCount = n → C.depth ≤ d →
        ∃ SP : SymPlusCircuit n,
          ∀ w : PNP.OracleCircuit.Word, w.length = n → SP.evalWord w = C.eval w)) ∧
    -- (2) Razborov–Smolensky `𝔽₂` probabilistic polynomial error & `fastZetaF2` / `fastZetaNat`:
    ((∀ {s : ℕ} (v : BoolVec s), (∃ j₀, v j₀ = true) →
        2 * (Finset.univ.filter (fun r : BoolVec s => dotF2 r v = false)).card = 2 ^ s) ∧
      (∀ {s t : ℕ} (v : BoolVec s), (∃ j₀, v j₀ = true) →
        2 ^ t * (Finset.univ.filter (fun rs : Fin t → BoolVec s =>
          amplifiedOrPoly rs v = false)).card = (2 ^ s) ^ t) ∧
      (∀ (s : ℕ) (p : F2Poly s),
        fastZetaF2XorCount s < 4 ^ s ∧
        ∀ mask < 2 ^ s, (fastZetaF2 s p.coeffs).getD mask false = p.eval mask)) ∧
    -- (3) Larsen–Williams (`2017`) `n³ / 2^{Ω(√log n)}` `OMv` speedup & `CKL '18` reconciliation:
    ((∀ n : ℕ, 1 ≤ n →
        lw17TotalCost n * 2 ^ lwSavingExp n ≤ 64 * n ^ 3 ∧
        (512 ≤ n → lw17TotalCost n * 2 ^ lwSavingExp n ≤ 3 * n ^ 3)) ∧
      (∀ {P : CellProbeOMvParams} {metaBits L : ℕ},
        P.r ≤ P.n →
        CKL18EncodingCertificate P (P.n * P.n) metaBits L →
        ¬ (2 * L * (P.t_q * P.w) < P.n ^ 2))) ∧
    -- (4) Williams `SYM⁺` / Beigel–Tarui `NEXP` lower-bound bridges (`Classical.choice`-free):
    (PNP.EasyWitnessWilliamsBridge.WilliamsComplexitySystem →
      ∀ {S D_bound splitK M_bound T_compile : ℕ → ℕ},
      (∀ V : PNP.EasyWitnessWilliamsBridge.SuccinctTableVerifier,
        PNP.EasyWitnessWilliamsBridge.HasEasyWitnesses V S) →
      (∀ V : PNP.EasyWitnessWilliamsBridge.SuccinctTableVerifier,
        PNP.EasyWitnessWilliamsBridge.DefectCircuitSpec V D_bound) →
      AdmitsSymPlusBatchSAT D_bound splitK M_bound T_compile →
      (∃ n₀ : ℕ, ∀ n ≥ n₀,
        (S n + symPlusSatTime splitK M_bound T_compile n + D_bound n + n + 1) *
          (n + 1) * (n + 1) < 2 ^ n) →
      False) := by
  refine ⟨⟨fun row => by
        obtain ⟨SP, hword, _⟩ := blockDotACC0_to_symPlus row
        exact ⟨SP, hword⟩,
      fun m n d C hm hwf hvar _hdep => by
        subst hvar
        obtain ⟨SP, _, _, _, _, _, hword, _⟩ :=
          beigelTarui_acc0_subset_symPlus hm C hwf
        exact ⟨SP, hword⟩⟩,
    ⟨fun v hnz => or_prob_poly_exact_half v hnz,
      fun v hnz => (amplified_or_prob_poly_error v).2 hnz,
      fun s p => let hb := dotF2_fastZetaF2_batch s p
        ⟨hb.2.2.1, hb.2.2.2⟩⟩,
    ⟨fun n hn => lw17_n3_over_exp_sqrt_log_n n hn,
      fun hr E hfast => lw17_respects_ckl18_barrier hr E hfast⟩,
    fun sys {_ _ _ _ _} hEasy hDefect hBatch hFast =>
      williams_symPlus_implies_nexp_lower_bound sys hEasy hDefect hBatch hFast⟩

/-! ## Section 4: Standard-Axiom Barriers & Single Final `Peano` Capstone -/

/-- **Pillar 4 (`omv_barriers_and_evasion_atlas`):**
Collects the Razborov–Rudich natural-proofs barrier, anti-largeness evasion (`firstHardTable`),
non-extensional tableau compilation, and the 7-way `¬InP satWord` equivalence **without** any
`Peano` consistency assumption. -/
theorem omv_barriers_and_evasion_atlas :
    (∀ {S invDenom : ℕ → ℕ} (F : PRFEnsemble S), PRFSecure F invDenom →
      ∀ P : TruthTableProperty,
        ¬ (ConstructiveProperty P ∧ LargeDensity P invDenom ∧ UsefulAgainstBitSize P S)) ∧
    (∀ (S : ℕ → ℕ), (∃ n₀ : ℕ, ∀ n ≥ n₀, S n + 1 ≤ 2 ^ n) →
      UsefulAgainstBitSize (isFirstHardProp S) S ∧
      (∀ n : ℕ, S n + 1 ≤ 2 ^ n → uniformHits (isFirstHardProp S) n = 1)) ∧
    (∃ p₁ p₂ : PNP.BinaryMachine.Program,
      (∀ (x : PNP.OracleCircuit.Word) (m T : ℕ) (w : PNP.OracleCircuit.Word), w.length = m →
        PNP.BinaryMachine.evaluate p₁ (x ++ w) T = PNP.BinaryMachine.evaluate p₂ (x ++ w) T) ∧
      (∀ (x : PNP.OracleCircuit.Word) (m T : ℕ),
        PNP.SATCertificate.compileTableauWord p₁ x m T ≠
          PNP.SATCertificate.compileTableauWord p₂ x m T)) := by
  refine ⟨razborov_rudich_natural_proofs_barrier, ?_, ?_⟩
  · intro S hS
    have h := firstHardTable_useful_yet_anti_large S hS
    exact ⟨h.1, h.2.1⟩
  · obtain ⟨p₁, p₂, h1, _, h2⟩ := compileTableauWord_non_extensional
    exact ⟨p₁, p₂, h1, h2⟩

/-- **Single Final `Peano`-Consistency Capstone (`omv_dynamic_complexity_peano_capstone`):**
The **unique** theorem in this module carrying `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`,
uniting Pillars 1–4 (`OMv`/`OuMv` + `ETH`/`SETH` + `HKNS '15` + `CKL '18`, `BNS '19` dynamic
inverse/determinant + `Berkowitz` `VNC²`/`NC²` + `Mulmuley` rank, and `LW '17` `SYM⁺` /
probabilistic polynomial speedup) with `NaturalProofsBarrier` (`switchedHardTable_genuinely_hard_in_nat`,
`pa_cannot_prove_no_contradiction_trigger`) and `GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`. -/
theorem omv_dynamic_complexity_peano_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    -- (1) Pillar 1: Fine-Grained `OMv`/`OuMv`, `HKNS '15`, `CKL '18`, & `ETH`/`SETH` Atlas:
    (SparsificationAtlas ∧
      (∀ {n : ℕ} (M : BoolMat n n) (u v : BoolVec n),
        (boolBilinear u M v = true ↔ HasDirPath (oumvReachEdge M u v) .src .sink) ∧
        (boolBilinear u M v = true ↔
          Nonempty (EdgeMatching (oumvMatchEdge M u v) (2 * n + 1)))) ∧
      (∀ m w : ℕ, 2 ≤ m → 1 ≤ w →
        let n := m ^ 2; let r := m ^ 3; let t_q := m ^ 3
        r * t_q = n ^ 3 ∧ n ^ 3 ≤ t_q * w * r)) ∧
    -- (2) Pillar 2: Sherman–Morrison–Woodbury, `BNS '19`, `ZMod 5` Guard Violation, & `Berkowitz`/`Mulmuley`:
    ((IsUnit zmod5BaseA.det ∧ smDenom zmod5BaseA zmod5SingU zmod5SingV = 0 ∧
        ¬ IsUnit (rankOneUpdate zmod5BaseA zmod5SingU zmod5SingV).det) ∧
      (∀ (R : Type) [CommRing R],
        InVNC2 R (PNP.MultilinearCircuitVsFormulaAtlas.detFamily R) ∧
        PNP.IdealProofSystem.InVP R (PNP.MultilinearCircuitVsFormulaAtlas.detFamily R)) ∧
      InBoolNC2 (fun m => m * m) detF2Bool ∧
      (∀ {K : Type} [Field K] {m n : ℕ} (A : Matrix (Fin m) (Fin n) K),
        2 * A.rank + (mulmuleyFinMat A).charpoly.natTrailingDegree = m + n)) ∧
    -- (3) Pillar 3: Larsen–Williams (`2017`) `n³ / 2^{Ω(√log n)}` Speedup & `BT94` `ACC⁰[2] ⊆ SYM⁺`:
    ((∀ n : ℕ, 1 ≤ n → lw17TotalCost n * 2 ^ lwSavingExp n ≤ 64 * n ^ 3) ∧
      (∀ {s : ℕ} (row : BoolVec s),
        ∃ SP : SymPlusCircuit s,
          ∀ w : PNP.OracleCircuit.Word, w.length = s →
            SP.evalWord w = boolDot row (wordToFinVec (n := s) w))) ∧
    -- (4) `Peano`-Consistency Barrier Capstone (`NaturalProofsBarrier` + `GrandBarrierSynthesis`):
    ((∀ n S : ℕ, S + 1 ≤ 2 ^ n →
        ¬ PNP.ConstructiveKarpLipton.HasCircuitOfBitSize
          (PNP.ConstructiveKarpLipton.evalTable n (switchedHardTable n S)) n S) ∧
      (FFL.FirstOrder.Arithmetic.Peano ⊬ switchedNonCollapsePiSentence) ∧
      (∀ (S : ℕ → ℕ), (∃ n₀ : ℕ, ∀ n ≥ n₀, S n + 1 ≤ 2 ^ n) →
        UsefulAgainstBitSize (isFirstHardProp S) S)) := by
  have p1 := omv_eth_seth_fine_grained_atlas
  have p2 := dynamic_algebraic_det_rank_atlas.{0, 0, 0, 0, 0}
  have p3 := symPlus_poly_method_larsen_williams_atlas
  have p4 := omv_barriers_and_evasion_atlas
  have _gbs := four_barrier_and_escape_route_synthesis
  refine ⟨⟨p1.1.1, fun M u v => ⟨(p1.2.2.1.1 M u v).1, (p1.2.2.1.1 M u v).2.2.2⟩,
      p1.2.2.2.2.2⟩,
    ⟨p2.2.1.1, p2.2.2.2.2.1, p2.2.2.2.2.2.1, p2.2.2.2.2.2.2⟩,
    ⟨fun n hn => (p3.2.2.1.1 n hn).1, p3.1.1⟩,
    ⟨switchedHardTable_genuinely_hard_in_nat.2.2,
      pa_cannot_prove_no_contradiction_trigger.2.2.2.1,
      fun S hS => (p4.2.1 S hS).1⟩⟩

end PNP.OMvDynamicComplexityAtlas
