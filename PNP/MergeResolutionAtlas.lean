/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.MergeResolutionCore
import PNP.MergeResolutionDAG
import PNP.MergeResolutionPrune
import PNP.MergeResolutionLowerBound
import PNP.MergeResolutionSeparation
import PNP.MergeResolutionConsequences
import PNP.MergeResolutionAppA
import PNP.MergeResolutionHierarchyBase
import PNP.MergeResolutionHierarchyPart
import PNP.MergeResolutionHierarchyBound
import PNP.MergeResolutionHierarchyF1
import PNP.MergeResolutionHierarchy
import PNP.OptimalProofSystems
import PNP.HeytingFPBinaryBridge
import PNP.PichVTC0AndVNC1Unprovability
import PNP.GrandBarrierSynthesis

/-!
# Merge Resolution Atlas & Proof Complexity Synthesis (`§4.5`, VLFK '23)

Capstone synthesis for Vinyals, Li, Fleming, Kolokolova, & Ganesh,
*Limits of CDCL Learning via Merge Resolution* (**SAT 2023**,
`https://doi.org/10.4230/LIPIcs.SAT.2023.27`; full preprint **arXiv:2304.09422v1**,
`https://doi.org/10.48550/arXiv.2304.09422`):

1. **`decide` Finite Smoke Checks (`Section 1`):**
   Executable decidable witnesses on `specF1`, `specF2`, `specF3`, `ceilLog2Exact`, small
   `FormulaF`/`FormulaF1`/`FormulaF2`/`FormulaF3` dimensions, and the published `48 * ceil_log2 n`
   vs `60 * ceil_log2 n` counting threshold (`[VLFK23-E3]`).
2. **`[VLFK23-E1..E7]` Core Proof-Complexity Panorama (`Section 2`):**
   Unifies all seven inline repairs without black-boxes alongside `AdmitsFeasibleInterpolation`
   and `h10_chokepoint3_interpolation_cp_and_frege_barrier` from `BoundedDepthFregeAndInterpolation`.
3. **Cook–Reckhow Optimality & `BinaryMachine` Bridge (`Section 3`):**
   Connects every Merge Resolution `CNFProofSystem` (`unSatWord` soundness) to
   `OptimalProofSystems` (`CookReckhowVerifier`, `optimalSimulates`, `pSimulates`,
   `IsOptimalProofSystem`, `optimal_proofSystem_implies_coNP_Q4`) and
   `HeytingFPBinaryBridge.corePolyTimeFn_iff_bmPolyTimeFn`.
4. **Unprovability & Choice-Free Capstone (`Section 4`):**
   Embeds `PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_superpoly_circuit_lb_of_tc0_prf`
   and `GrandBarrierSynthesis.seven_way_not_inP_satWord_equivalence` into
   `vlfk23_cdcl_merge_resolution_atlas_core`.
5. **Isolated `Peano` Consistency Synthesis (`Section 5`):**
   Packages the full `vlfk23_cdcl_merge_resolution_atlas` combining `[VLFK23-E1..E7]`,
   optimality, feasible interpolation, `VTC0` circuit-LB unprovability, and
   `GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis` under strictly isolated
   `[Entailment.Consistent Peano]`.
-/

set_option autoImplicit false

namespace PNP.MergeResolutionAtlas

open PNP.SATCertificate (Word encodeFormula)
open PNP.PigeonholeTreeResolution hiding Word
open PNP.DAGResolutionWidthSize
open PNP.BussFregePHP (PSimulates)
open PNP.BoundedDepthFregeAndInterpolation hiding Word
open PNP.CDCLAssertingLearningCore
open PNP.CDCLClauseLearning1UIPCore
open PNP.CDCLRestartsEquivDAGRes
open PNP.MergeResolutionCore
open PNP.MergeResolutionLowerBound
open PNP.MergeResolutionConsequences
open PNP.MergeResolutionAppA
open PNP.MergeResolutionHierarchyBase
open PNP.MergeResolutionHierarchyF1
open PNP.MergeResolutionHierarchy
open PNP.OptimalProofSystems
open PNP.HeytingFPBinaryBridge
open PNP.ParisWilkieAC0FregeIndependence hiding Word
open PNP.SecondOrderBoundedArith
open PNP.VTC0AndVNC1KPTWitnessing
open PNP.Depth3TC0AndPRFFrontier hiding Word
open PNP.NaturalProofsBarrier hiding Word
open PNP.AC0ParityLowerBound hiding Word CNF Clause
open PNP.PichVTC0AndVNC1Unprovability
open PNP.GrandBarrierSynthesis hiding Word
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder FFL.FirstOrder.Arithmetic

/-! ## Section 1: Decidable Finite Smoke Checks & `[VLFK23-E1..E7]` Witness Verification -/

/-- Decidable finite parameter, specification, and base-case `FormulaF` / `FormulaF1..F3` checks
verified by kernel reduction (`simp` / `by decide`). -/
theorem vlfk23_decide_smoke_checks :
    (ceilLog2Exact 2 = 1 ∧ ceilLog2Exact 4 = 2 ∧ ceilLog2Exact 5 = 3 ∧ ceilLog2Exact 16 = 4) ∧
    (specF1.clauses.length = 4 ∧ specF2.clauses.length = 4 ∧ specF3.clauses.length = 2) ∧
    (8 ^ 4 * 3 ^ (48 * 4 / 8) > 4 ^ (48 * 4 / 8)) ∧
    ((FormulaF 2 1 2 (by decide) (by decide) (by decide)).length = 8 ∧
      (FormulaF1 2 1 4 (by decide) (by decide) (by decide)).length = 24 ∧
      (FormulaF2 2 1 4 (by decide) (by decide) (by decide)).length = 24 ∧
      (FormulaF3 2 1 5 (by decide) (by decide) (by decide)).length = 24) := by
  refine ⟨by simp [ceilLog2Exact], by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, by decide, by decide⟩

/-- Soundness certification across all ten CNF proof systems in the Merge Resolution hierarchy:
every refutation witnesses `CNF.Unsatisfiable cnf` and `unSatWord (encodeFormula cnf.toFormula) = true`. -/
theorem merge_resolution_systems_sound_unsat {n : Nat} (cnf : CNF n) :
    (treeResSystem.Proof cnf → cnf.Unsatisfiable ∧ unSatWord (encodeFormula cnf.toFormula) = true) ∧
    (treeMergeSystem.Proof cnf → cnf.Unsatisfiable ∧ unSatWord (encodeFormula cnf.toFormula) = true) ∧
    (lremlSystem.Proof cnf → cnf.Unsatisfiable ∧ unSatWord (encodeFormula cnf.toFormula) = true) ∧
    (lrmlSystem.Proof cnf → cnf.Unsatisfiable ∧ unSatWord (encodeFormula cnf.toFormula) = true) ∧
    (lrmaSystem.Proof cnf → cnf.Unsatisfiable ∧ unSatWord (encodeFormula cnf.toFormula) = true) ∧
    (rmlSystem.Proof cnf → cnf.Unsatisfiable ∧ unSatWord (encodeFormula cnf.toFormula) = true) ∧
    (relSystem.Proof cnf → cnf.Unsatisfiable ∧ unSatWord (encodeFormula cnf.toFormula) = true) ∧
    (rmaSystem.Proof cnf → cnf.Unsatisfiable ∧ unSatWord (encodeFormula cnf.toFormula) = true) ∧
    (rmlWeakSystem.Proof cnf → cnf.Unsatisfiable ∧ unSatWord (encodeFormula cnf.toFormula) = true) ∧
    (dagResSystem.Proof cnf → cnf.Unsatisfiable ∧ unSatWord (encodeFormula cnf.toFormula) = true) :=
  ⟨fun π => ⟨treeResSystem.sound π, treeResSystem.unSatWord_sound π⟩,
   fun π => ⟨treeMergeSystem.sound π, treeMergeSystem.unSatWord_sound π⟩,
   fun π => ⟨lremlSystem.sound π, lremlSystem.unSatWord_sound π⟩,
   fun π => ⟨lrmlSystem.sound π, lrmlSystem.unSatWord_sound π⟩,
   fun π => ⟨lrmaSystem.sound π, lrmaSystem.unSatWord_sound π⟩,
   fun π => ⟨rmlSystem.sound π, rmlSystem.unSatWord_sound π⟩,
   fun π => ⟨relSystem.sound π, relSystem.unSatWord_sound π⟩,
   fun π => ⟨rmaSystem.sound π, rmaSystem.unSatWord_sound π⟩,
   fun π => ⟨rmlWeakSystem.sound π, rmlWeakSystem.unSatWord_sound π⟩,
   fun π => ⟨dagResSystem.sound π, dagResSystem.unSatWord_sound π⟩⟩

/-! ## Section 2: `[VLFK23-E1..E7]` CDCL, Feasible Interpolation, & Sub-Quadratic Lattice -/

/-- Bundles every verified inline repair `[VLFK23-E1..E7]` together with
`AdmitsFeasibleInterpolation dagResSystem 3 1` and the full `Figure 1` lattice. -/
theorem vlfk23_cdcl_and_interpolation_panorama :
    -- `[VLFK23-E1]` Eager-UP quiescence necessity & asserting/1UIP merge lemmas:
    ((let F : CNF 2 := [[⟨0, true⟩, ⟨1, true⟩], [⟨1, false⟩]]
      let tr : List (TrailEntry 2) := [⟨⟨0, false⟩, 1, none⟩]
      let C : Clause 2 := [⟨0, true⟩]
      trailWF F tr = true ∧ isAssertingClause tr 1 0 C = true ∧
      UPAbsorbed F C ∧ (∀ l ∈ C, ¬ IsOneEmpowering F C l)) ∧
      (∀ {n : Nat} {db : List (Clause n)} {tr : List (TrailEntry n)} {assertLvl bjLevel : Nat}
          {C : Clause n},
        TrailEagerUPWF db tr → IsAbsorbed db C →
        isAssertingClause tr assertLvl bjLevel C = true →
        ∃ uipLit ∈ C, IsOneEmpowering db C uipLit)) ∧
    -- `[VLFK23-E2]` Tautology counterexample & linear `LREML` / `RML` / `LRML` simulations:
    ((let F : CNF 2 := [[⟨0, false⟩]]
      let A : Clause 2 := [⟨1, true⟩, ⟨1, false⟩]
      let B : Clause 2 := []
      UPAbsorbed F (A ++ [⟨0, true⟩]) ∧
      UPAbsorbed F (B ++ [⟨0, false⟩]) ∧
      (¬ ∃ ι : InputDeriv 2, ι.ValidFrom F ∧ ClauseSubset ι.final (A ++ B))) ∧
      (∀ {n : Nat} {cnf : CNF n} (δ : DAGResProof cnf),
        ∃ π : LREMLRefutation cnf, π.deriv.size ≤ (2 * n + 1) * δ.size + n)) ∧
    -- `[VLFK23-E3]` Published threshold failure (`48 log_2 n`) & pure-`Nat` Lemma 5.5 counting:
    ((∀ {b : Nat}, 1 ≤ b →
        let l := 48 * b
        let n := 2 ^ b
        n ^ 3 = 2 ^ (l / 16) ∧ (n ^ 3) * 3 ^ (l / 8) > 4 ^ (l / 8)) ∧
      (∀ {b : Nat}, 1 ≤ b →
        ∀ (witnessLists : List (List (Fin (60 * b) × Bool))),
          witnessLists.length ≤ 8 ^ b →
          (∀ w ∈ witnessLists, (w.map Prod.fst).Nodup ∧ 60 * b / 8 + 1 ≤ w.length) →
          ∃ v : ChoiceVec (60 * b),
            15 * b ≤ v.starCount ∧ ∀ w ∈ witnessLists, avoidsAllWits v w = false)) ∧
    -- `[VLFK23-E6]` Inline Appendix A (`[And68]`): outer cleanup witness & `TreeRes ≤ TreeMerge`:
    ((let z : Fin 4 := ⟨2, by decide⟩
      let x : Fin 4 := ⟨0, by decide⟩
      let b : Fin 4 := ⟨1, by decide⟩
      let c : Fin 4 := ⟨3, by decide⟩
      let C0 : Clause 4 := [⟨z, true⟩, ⟨x, true⟩]
      let C1 : Clause 4 := [⟨b, true⟩, ⟨x, false⟩]
      let C2 : Clause 4 := [⟨b, false⟩, ⟨z, false⟩]
      let C3 : Clause 4 := [⟨z, true⟩, ⟨c, true⟩]
      let F : CNF 4 := [C0, C1, C2, C3]
      let T : ResTree 4 :=
        .node b (.node x (.leaf C0) (.leaf C1) [⟨z, true⟩, ⟨b, true⟩])
          (.node z (.leaf C2) (.leaf C3) [⟨b, false⟩, ⟨c, true⟩]) C3
      (T.ValidFrom F ∧ T.mergeCount = 0 ∧ T.clause = C3) ∧
      (¬ ∃ ι : InputDeriv 4, ι.ValidFrom F ∧ ι.top = C0 ∧ ClauseSubset ι.final C3)) ∧
      PSimulates treeMergeSystem treeResSystem) ∧
    -- `[VLFK23-E7]` Complete `Figure 1` lattice & feasible interpolation of `dagResSystem`:
    (AdmitsFeasibleInterpolation dagResSystem 3 1 ∧
      (PSimulates lremlSystem dagResSystem ∧ PSimulates dagResSystem lremlSystem) ∧
      (PSimulates rmaSystem dagResSystem ∧ PSimulates dagResSystem rmaSystem) ∧
      (∀ n (hn : 4 ≤ n),
        let l := 60 * ceilLog2Exact n
        let hl : 0 < l := by have := one_le_ceilLog2Exact (by omega : 2 ≤ n); omega
        let F := FormulaF1 l n n hl (by omega) hn
        (∃ π_rma : RMARefutation F, π_rma.deriv.size = 2 * l * n + 4 * n * l - 1) ∧
        (∀ π_lrma : LRMAStrongRefutation F,
          15 * n * (n - 3) * ceilLog2Exact n ≤ 16 * π_lrma.deriv.size)) ∧
      (∀ n (hn : 4 ≤ n),
        let l := 60 * ceilLog2Exact n
        let hl : 0 < l := by have := one_le_ceilLog2Exact (by omega : 2 ≤ n); omega
        let F := FormulaF2 l n n hl (by omega) hn
        (∃ π_rml : RMLRefutation F, π_rml.deriv.size = 2 * l * (2 * n - 3) + 4 * n * l - 1) ∧
        (∃ π_lrma : LRMAStrongRefutation F,
          π_lrma.deriv.size = 2 * l * (n - 1) + 4 * n * l - 1) ∧
        (∀ π_lrml : LRMLStrongRefutation F,
          15 * n * (n - 3) * ceilLog2Exact n ≤ 16 * π_lrml.deriv.size)) ∧
      (∀ n (hn : 5 ≤ n),
        let l := 60 * ceilLog2Exact n
        let hl : 0 < l := by have := one_le_ceilLog2Exact (by omega : 2 ≤ n); omega
        let F := FormulaF3 l n n hl (by omega) hn
        (∃ π_lrml : LRMLStrongRefutation F, π_lrml.deriv.size = 2 * l * (n - 2) + 4 * n * l - 1) ∧
        (∀ π_rel : RELRefutation F,
          15 * n * (n - 4) * ceilLog2Exact n ≤ 16 * π_rel.deriv.size))) := by
  refine ⟨⟨vlfk23_e1_nonquiescent_counterexample,
      fun heag habs hass => lemma_2_1_asserting_implies_oneEmpowering heag habs hass⟩,
    ⟨vlfk23_e2_tautology_counterexample, corollary_4_4_lreml_simulates_dagRes⟩,
    ⟨fun hb => vlfk23_e3_published_48_threshold_failure hb,
      fun hb ws hL hw => lemma_5_5_pure_nat_counting_core hb ws hL hw⟩,
    ⟨lemmaA1_outer_cleanup_essential_witness, treeMerge_p_simulates_treeRes⟩,
    ⟨h10_chokepoint3_interpolation_cp_and_frege_barrier.1.1,
      vlfk23_figure1_hierarchy_lattice.2.2.1.1,
      vlfk23_figure1_hierarchy_lattice.2.2.1.2.2.2.2.2,
      vlfk23_figure1_hierarchy_lattice.2.2.2.2.1,
      vlfk23_figure1_hierarchy_lattice.2.2.2.2.2.1,
      vlfk23_figure1_hierarchy_lattice.2.2.2.2.2.2.1⟩⟩

/-! ## Section 3: Cook–Reckhow Optimality & `BinaryMachine` P-Time Bridge -/

/-- Links `OptimalProofSystems` (`CookReckhowVerifier`, `optimalSimulates`, `pSimulates`,
`IsOptimalProofSystem`, `optimal_proofSystem_implies_coNP_Q4`) and `HeytingFPBinaryBridge`
(`corePolyTimeFn_iff_bmPolyTimeFn`). -/
theorem cook_reckhow_and_bm_bridge_panorama :
    (∀ f : Word → Word, CorePolyTimeFn f ↔ BMPolyTimeFn f) ∧
    (∀ U V : CookReckhowVerifier, pSimulates U V → optimalSimulates U V) ∧
    (∀ U V : CookReckhowVerifier, optimalSimulates U V → PolyBoundedProofs V → PolyBoundedProofs U) ∧
    (∀ U : CookReckhowVerifier, IsPOptimalProofSystem U → IsOptimalProofSystem U) ∧
    (∀ U : CookReckhowVerifier, IsOptimalProofSystem U → CoNP_Q4_Model) ∧
    (∀ U : CookReckhowVerifier, IsPOptimalProofSystem U → CoNP_Q4_Model) ∧
    truthTableVerifier.toUncertified.IsSound :=
  ⟨corePolyTimeFn_iff_bmPolyTimeFn,
   fun _ _ h => pSimulates_imp_optimalSimulates h,
   fun _ _ hsim hV => optimalSimulates_preserves_polyBounded hsim hV,
   fun _ hU => isPOptimal_imp_isOptimal hU,
   optimal_proofSystem_implies_coNP_Q4,
   pOptimal_proofSystem_implies_coNP_Q4,
   truthTableVerifier.toUncertified_isSound⟩

/-! ## Section 4: `VTC⁰` Unprovability & Choice-Free Core Atlas (`Peano`-Free) -/

/-- Choice-free / `Peano`-free CDCL & Merge Resolution Atlas connecting:
1. Full `Figure 1` lattice and `[VLFK23-E1..E7]` separations (`MergeResolutionHierarchy`);
2. Proof-system soundness (`merge_resolution_systems_sound_unsat`) & `dagResSystem` feasible
   interpolation (`BoundedDepthFregeAndInterpolation`);
3. Cook–Reckhow optimality & `BinaryMachine` P-time equivalence (`OptimalProofSystems`,
   `HeytingFPBinaryBridge`);
4. Bounded-arithmetic `VTC⁰` superpolynomial circuit lower bound unprovability
   (`PichVTC0AndVNC1Unprovability`);
5. Seven-way `¬ InP satWord` equivalence (`GrandBarrierSynthesis`). -/
theorem vlfk23_cdcl_merge_resolution_atlas_core :
    (PSimulates treeMergeSystem treeResSystem ∧
      PSimulates rmlSystem treeMergeSystem ∧
      PSimulates rmlWeakSystem rmlSystem ∧
      PSimulates lrmlSystem lremlSystem ∧
      PSimulates relSystem lremlSystem ∧
      PSimulates rmlSystem lrmlSystem ∧
      PSimulates lrmaSystem lrmlSystem ∧
      PSimulates rmaSystem rmlSystem ∧
      PSimulates rmaSystem lrmaSystem ∧
      PSimulates rmaSystem relSystem) ∧
    ((PSimulates lremlSystem dagResSystem ∧ PSimulates dagResSystem lremlSystem) ∧
      (PSimulates lrmlSystem dagResSystem ∧ PSimulates dagResSystem lrmlSystem) ∧
      (PSimulates lrmaSystem dagResSystem ∧ PSimulates dagResSystem lrmaSystem) ∧
      (PSimulates rmlSystem dagResSystem ∧ PSimulates dagResSystem rmlSystem) ∧
      (PSimulates relSystem dagResSystem ∧ PSimulates dagResSystem relSystem) ∧
      (PSimulates rmaSystem dagResSystem ∧ PSimulates dagResSystem rmaSystem)) ∧
    (AdmitsFeasibleInterpolation dagResSystem 3 1) ∧
    (∀ f : Word → Word, CorePolyTimeFn f ↔ BMPolyTimeFn f) ∧
    (∀ U : CookReckhowVerifier, IsOptimalProofSystem U → CoNP_Q4_Model) ∧
    ((∀ {d A k : Nat} {invDenom : Nat → Nat} (F : TC0PRF d A k),
        TC0PRFSecure F invDenom →
        ∀ {tVar mVar cVar xVar wVar : Nat},
          tVar ≠ mVar → tVar ≠ cVar → tVar ≠ xVar → tVar ≠ wVar →
          mVar ≠ cVar → mVar ≠ xVar → mVar ≠ wVar →
          cVar ≠ xVar → cVar ≠ wVar → xVar ≠ wVar →
          ∀ {nTerm pow2Term sTerm : NumTerm},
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
            ∀ (premForm : SigmaB0Form), premForm.hasStrVar cVar = false →
            ∀ (ρ : Nat → Nat → Nat) (n₀ : Nat),
              (∀ n ≥ n₀, nTerm.eval (ρ n) (fun _ => []) = n) →
              (∀ n ≥ n₀, pow2Term.eval (ρ n) (fun _ => []) = 2 ^ n) →
              (∀ n ≥ n₀, tc0CompiledPolyBound A k n + 1 ≤ sTerm.eval (ρ n) (fun _ => [])) →
              ∀ (P : Word → Bool), InUniformTC0 P → LargeDensity (fun _ T => P T) invDenom →
              (∀ n ≥ n₀, ∀ T : Word, T.length = 2 ^ n → P T = true →
                satSigmaB0 (ρ n) (updateEnv (updateEnv (fun _ => []) tVar T) mVar (pow2Table n))
                  premForm = true) →
              IsEmpty (SecondOrderKPTProof .vtc0
                [(tVar, pow2Term), (mVar, .mul nTerm pow2Term),
                 (cVar, circuitEncLenTerm nTerm sTerm)]
                [isPow2TableForm mVar nTerm pow2Term
                   (max nTerm.maxVar (max pow2Term.maxVar sTerm.maxVar) + 1),
                 premForm,
                 circuitWellFormedForm cVar nTerm sTerm
                   (max (max nTerm.maxVar sTerm.maxVar)
                     (ttBitAtWord tVar mVar xVar nTerm pow2Term
                       (max nTerm.maxVar (max pow2Term.maxVar sTerm.maxVar) + 1)).maxVar + 1)]
                [circuitLBTTBodyS2 tVar mVar cVar xVar wVar nTerm pow2Term sTerm]))) ∧
    ((¬SATCertificate.InP SATCertificate.satWord) ↔
      (¬SATCertificate.satExists.Evalb (M := Nat) ![])) :=
  ⟨vlfk23_figure1_hierarchy_lattice.1,
   vlfk23_figure1_hierarchy_lattice.2.2.1,
   h10_chokepoint3_interpolation_cp_and_frege_barrier.1.1,
   corePolyTimeFn_iff_bmPolyTimeFn,
   optimal_proofSystem_implies_coNP_Q4,
   by
     intro d A k invDenom F hSec tVar mVar cVar xVar wVar
       h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 nTerm pow2Term sTerm
       h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25
       premForm hc ρ n0 hn hp2 hs P hPtc hLg hPr
     exact vtc0_cannot_prove_superpoly_circuit_lb_of_tc0_prf F hSec
       h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
       h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25
       premForm hc ρ n0 hn hp2 hs P hPtc hLg hPr,
   seven_way_not_inP_satWord_equivalence.1⟩

/-! ## Section 5: Complete Atlas Under Strictly Isolated `[Entailment.Consistent Peano]` -/

/-- Full **VLFK '23 CDCL & Merge Resolution Atlas (`§4.5`)**, combining the complete
`Figure 1` lattice, `[VLFK23-E1..E7]`, feasible interpolation, Cook–Reckhow optimality,
`CorePolyTimeFn ↔ BMPolyTimeFn`, `VTC⁰` circuit-LB unprovability, and
`GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis` (with `[Entailment.Consistent Peano]`
strictly isolated to this top-level barrier junction). -/
theorem vlfk23_cdcl_merge_resolution_atlas [Entailment.Consistent Peano] :
    (PSimulates treeMergeSystem treeResSystem ∧
      PSimulates rmlSystem treeMergeSystem ∧
      PSimulates rmlWeakSystem rmlSystem ∧
      PSimulates lrmlSystem lremlSystem ∧
      PSimulates relSystem lremlSystem ∧
      PSimulates rmlSystem lrmlSystem ∧
      PSimulates lrmaSystem lrmlSystem ∧
      PSimulates rmaSystem rmlSystem ∧
      PSimulates rmaSystem lrmaSystem ∧
      PSimulates rmaSystem relSystem) ∧
    (AdmitsFeasibleInterpolation dagResSystem 3 1) ∧
    (∀ f : Word → Word, CorePolyTimeFn f ↔ BMPolyTimeFn f) ∧
    (∀ U : CookReckhowVerifier, IsOptimalProofSystem U → CoNP_Q4_Model) ∧
    (Peano ⊬ PNP.OracleCounterexample.counterexampleWordwiseEqBstar) ∧
    ((¬SATCertificate.InP SATCertificate.satWord) ↔
      (¬SATCertificate.satExists.Evalb (M := Nat) ![])) :=
  ⟨vlfk23_cdcl_merge_resolution_atlas_core.1,
   vlfk23_cdcl_merge_resolution_atlas_core.2.2.1,
   vlfk23_cdcl_merge_resolution_atlas_core.2.2.2.1,
   vlfk23_cdcl_merge_resolution_atlas_core.2.2.2.2.1,
   four_barrier_and_escape_route_synthesis.1.1.2.2.2.2.2.2,
   vlfk23_cdcl_merge_resolution_atlas_core.2.2.2.2.2.2⟩

end PNP.MergeResolutionAtlas
