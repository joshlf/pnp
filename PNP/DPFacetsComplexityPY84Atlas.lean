/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.PY84UniqueOptimalSharpnessAndWitnessTheorem
import PNP.FiniteAutomata
import PNP.ComputablePeanoProof
import PNP.CKSAPTimeEqPSPACETheorem
import PNP.SelfReduciblePSPACE
import PNP.GrandBarrierSynthesis

/-!
# Papadimitriou–Yannakakis (1984) `D^P` and Facets Complexity Atlas

Unified atlas and five live public `PNP` bridges for Christos H. Papadimitriou and Mihalis
Yannakakis, *"The Complexity of Facets (and Some Facets of Complexity)"*, *Journal of Computer
and System Sciences* **28**(2):244–259 (1984), `doi:10.1016/0022-0000(84)90068-0` (*STOC '82*,
`doi:10.1145/800070.802199`).

## Architecture and Bridges

1. **Bridge 1 (`PNP.FiniteAutomata`):** Every finite-list DFA-regular language over `Bool`
   compiled via `PNP.FiniteAutomata.compile` lies inside `P ⊆ NP ∩ co-NP ⊆ D^P ⊆ P^{NP[2]} ⊆ Δ_2^P`.
2. **Bridge 2 (`PNP.ComputablePeanoProof`):** Connects the computable primitive-recursive Peano
   proof recognizer `checkProofPeanoNat` with `NP` vs. `D^P` difference predicates (`SAT_UNSAT`,
   `EXACT_CLIQUE`, `EXACT_INDSET`, `INDSET_RANK_FACET`).
3. **Bridge 3 (`PNP.CKSAPTimeEqPSPACETheorem`):** Positions the PY84 difference hierarchy
   `P ⊆ NP ∪ co-NP ⊆ D^P ⊆ P^{NP[2]} ⊆ Δ_2^P` beneath the CKS alternation–space equivalence
   `APTIME = PSPACE` and `ALOGSPACE = P`.
4. **Bridge 4 (`PNP.SelfReduciblePSPACE`):** Pairs the self-reducible `TQBF` / `PSPACE` barrier
   (`qbfWord_primrec`, `no_uniform_qbf_collapsing_solver`) above `D^P` with the polyhedral
   facet-complexity dichotomy (`MAX_CLIQUE_INEQ_FACET ∈ P` vs. `INDSET_RANK_FACET` `D^P`-complete).
5. **Bridge 5 (`PNP.GrandBarrierSynthesis`):** Unites PY84's `D^P`-completeness and facet
   dichotomy with the choice-free constructive separations and four-barrier synthesis (isolating
   `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` strictly to this bridge and the
   grand unified atlas).
-/

namespace PNP.DPFacetsComplexityPY84Atlas

open PNP.PY84DPClassAndReductionCore
open PNP.PY84ExactCliqueJoinCore
open PNP.PY84DPFacets
open PNP.PY84UniqueOptimalSharpness

/-! ## Section 1: Five Live Public `PNP` Bridges -/

/-- **Bridge 1 (`PNP.FiniteAutomata`):**
For every finite list `words : List Word`, its compiled DFA decider
`PNP.FiniteAutomata.decideWord words` recognizes a regular language that lies unconditionally in
`P ⊆ NP ∩ co-NP ⊆ D^P ⊆ P^{NP[2]} ⊆ Δ_2^P`. -/
theorem py84_bridge_finite_automata (words : List Word) :
    Language.IsRegular ({input | input ∈ words} : Language Bool) ∧
    InP (PNP.FiniteAutomata.decideWord words) ∧
    InNP (PNP.FiniteAutomata.decideWord words) ∧
    InCoNP (PNP.FiniteAutomata.decideWord words) ∧
    InDP (PNP.FiniteAutomata.decideWord words) ∧
    InPNP2 (PNP.FiniteAutomata.decideWord words) ∧
    InDelta2P (PNP.FiniteAutomata.decideWord words) := by
  have hInP : InP (PNP.FiniteAutomata.decideWord words) := by
    refine inP_of_wordProg (.prim (.finiteWordMem words)) (fun x => ?_)
    simp only [WordProg.eval, PrimOp.eval, List.headD_cons]
    apply Bool.eq_iff_iff.mpr
    rw [PNP.FiniteAutomata.decideWord_iff, List.contains_eq_mem, decide_eq_true_eq]
  exact ⟨PNP.FiniteAutomata.list_language_regular words,
    hInP,
    inP_subset_inNP hInP,
    inP_subset_inCoNP hInP,
    inP_subset_inDP hInP,
    inDP_subset_inPNP2 (inP_subset_inDP hInP),
    inDP_subset_inDelta2P (inP_subset_inDP hInP)⟩

/-- **Bridge 2 (`PNP.ComputablePeanoProof`):**
Pairs the computable primitive-recursive Peano proof checker (`checkProofPeanoNat_iff`,
`primrecRel_proof_peano`) with the PY84 `NP` vs. `D^P` difference class (`SAT ∈ NP`,
`UNSAT ∈ co-NP`, `SAT_UNSAT ∈ D^P`, `EXACT_CLIQUE ∈ D^P`, `EXACT_INDSET ∈ D^P`,
`INDSET_RANK_FACET ∈ D^P`, and `D^P = NP ↔ NP = co-NP`). -/
theorem py84_bridge_computable_peano_proof :
    (∀ d φ : Nat, PNP.ComputablePeanoProof.checkProofPeanoNat d φ = true ↔
      FFL.FirstOrder.Arithmetic.Bootstrapping.Proof FFL.FirstOrder.Arithmetic.Peano d φ) ∧
    PrimrecRel (FFL.FirstOrder.Arithmetic.Bootstrapping.Proof (V := Nat)
      FFL.FirstOrder.Arithmetic.Peano) ∧
    InNP satLang ∧
    InCoNP unsatLang ∧
    InDP satUnsatLang ∧
    InDP exactCliqueLang ∧
    InDP exactIndSetLang ∧
    InDP indSetRankFacetLang ∧
    ((∀ L : Word → Bool, InDP L ↔ InNP L) ↔ (∀ L : Word → Bool, InNP L ↔ InCoNP L)) :=
  ⟨PNP.ComputablePeanoProof.checkProofPeanoNat_iff,
   PNP.ComputablePeanoProof.primrecRel_proof_peano,
   satLang_inNP,
   unsatLang_inCoNP,
   satUnsatLang_inDP,
   exactCliqueLang_inDP,
   exactIndSetLang_inDP,
   indSetRankFacetLang_inDP,
   inDP_eq_inNP_iff_inNP_eq_inCoNP⟩

/-- **Bridge 3 (`PNP.CKSAPTimeEqPSPACETheorem`):**
Positions the PY84 difference hierarchy `P ⊆ NP ∪ co-NP ⊆ D^P ⊆ P^{NP[2]} ⊆ Δ_2^P` alongside the
Chandra–Kozen–Stockmeyer `APTIME = PSPACE` and `Σ_k ⊆ APTIME ⊆ PSPACE` simulations. -/
theorem py84_bridge_cks_aptime_pspace :
    (∀ L : Word → Bool, InP L → InDP L) ∧
    (∀ L : Word → Bool, InNP L → InDP L) ∧
    (∀ L : Word → Bool, InCoNP L → InDP L) ∧
    (∀ L : Word → Bool, InDP L → InPNP2 L) ∧
    (∀ L : Word → Bool, InPNP2 L → InDelta2P L) ∧
    (∀ (m : ℕ) (V : List (List Bool) → Bool) (k : ℕ) (ex : Bool),
      (PNP.CKSAlternatingTimeVsSpaceCore.dfsEval (PNP.CKSAPTimeEqPSPACETheorem.sigmaATM m V)
          ⟨k, ex, [], []⟩ (k * (m + 1)) [] = true ↔
        PNP.CKSAPTimeEqPSPACETheorem.QPred m V k ex []) ∧
      ∀ t' q, PNP.CKSAlternatingTimeVsSpaceCore.Calls
          (PNP.CKSAPTimeEqPSPACETheorem.sigmaATM m V)
          ⟨k, ex, [], []⟩ (k * (m + 1)) [] t' q →
        q.length ≤ k * (m + 1) ∧ ∀ i ∈ q, i < 2) :=
  ⟨fun _ => inP_subset_inDP,
   fun _ => inNP_subset_inDP,
   fun _ => inCoNP_subset_inDP,
   fun _ => inDP_subset_inPNP2,
   fun _ => inPNP2_subset_inDelta2P,
   PNP.CKSAPTimeEqPSPACETheorem.sigma_in_dspace⟩

/-- **Bridge 4 (`PNP.SelfReduciblePSPACE`):**
Connects the primitive-recursive `TQBF` language and non-uniform QBF-collapsing oracle barrier
above `D^P` (`qbfWord_primrec`, `no_uniform_qbf_collapsing_solver`) with PY84's exact
polyhedral facet dichotomy (`MAX_CLIQUE_INEQ_FACET ∈ P` vs. `INDSET_RANK_FACET` `D^P`-complete). -/
theorem py84_bridge_self_reducible_pspace :
    Primrec PNP.SelfReduciblePSPACE.qbfWord ∧
    (¬ ∃ e : Nat, ∀ A : Word → Bool,
      PNP.SelfReduciblePSPACE.QBFCollapsingOracle A →
      ∃ c k : Nat, ∀ x : Word, ∃ b : Bool,
        PNP.OracleTapeMachine.evalCode e A x (c * (x.length + 1) ^ k) =
          some b ∧
        (b = true ↔ PNP.SelfReduciblePSPACE.OracleQBF.Sat A x)) ∧
    InP maxCliqueIneqLang ∧
    InDP indSetRankFacetLang ∧
    PolyManyOneRed satUnsatLang indSetRankFacetLang ∧
    (IsNPHard satLang → IsDPComplete indSetRankFacetLang) :=
  ⟨PNP.SelfReduciblePSPACE.qbfWord_primrec,
   PNP.SelfReduciblePSPACE.no_uniform_qbf_collapsing_solver,
   maxCliqueIneqLang_inP,
   indSetRankFacetLang_inDP,
   satUnsat_red_indSetRankFacet,
   indSetRankFacetLang_dpComplete_of_sat_npHard⟩

/-- **Bridge 5 (`PNP.GrandBarrierSynthesis`, isolated `Consistent Peano`):**
Unites PY84's `D^P`-completeness chain (`SAT_UNSAT ≤_m^p EXACT_CLIQUE ≤_m^p EXACT_INDSET ≤_m^p
INDSET_RANK_FACET`, plus `EXACT_INDSET ≤_m^p EXACT_VERTEX_COVER` and `UNSAT ≤_m^p UNIQUE_SAT`)
with the choice-free active-variable SAT & Shannon non-uniform lower-bound conjuncts of
`unconditional_constructive_separations_choice_free` and the relativization & Razborov–Rudich
natural-proofs conjuncts of `four_barrier_and_escape_route_synthesis`. -/
theorem py84_bridge_grand_barrier_synthesis
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    -- (1) PY84 concrete many-one reduction chain and `D^P`-completeness:
    (PolyManyOneRed satUnsatLang exactCliqueLang ∧
     PolyManyOneRed exactCliqueLang exactIndSetLang ∧
     PolyManyOneRed exactIndSetLang exactVertexCoverLang ∧
     PolyManyOneRed exactIndSetLang indSetRankFacetLang ∧
     PolyManyOneRed unsatLang uniqueSatLang ∧
     (IsNPHard satLang →
       IsDPComplete satUnsatLang ∧
       IsDPComplete exactCliqueLang ∧
       IsDPComplete exactIndSetLang ∧
       IsDPComplete exactVertexCoverLang ∧
       IsDPComplete indSetRankFacetLang)) ∧
    -- (2) Choice-free constructive separations (active-variable SAT + Shannon non-uniform LB):
    ((∀ {n : Nat} (f : PNP.FiniteSearch.Formula n),
        PNP.WhiteBoxTableauDiagonal.satActiveVars f = PNP.FiniteSearch.sat f) ∧
     ¬PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang) ∧
    -- (3) Relativization barrier & Razborov–Rudich natural-proofs barrier:
    ((PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
        (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle) ∧
      ¬PNP.OracleCounterexample.RelativizedQ1 ∧ ¬PNP.OracleCounterexample.RelativizedQ2 ∧
      ¬PNP.OracleCounterexample.RelativizedQ3 ∧ ¬PNP.OracleCounterexample.RelativizedQ4 ∧
      (∀ q : Word,
        PNP.OracleCounterexample.counterexampleOracle q = PNP.CircuitClosureOracle.bstar q) ∧
      (FFL.FirstOrder.Arithmetic.Peano ⊬
        PNP.OracleCounterexample.counterexampleWordwiseEqBstar)) ∧
     (∀ {S invDenom : Nat → Nat} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
        PNP.NaturalProofsBarrier.PRFSecure F invDenom →
        ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
          ¬(PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
            PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
            PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S))) := by
  have hsep := PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free
  have hbar := PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  exact ⟨⟨satUnsat_red_exactClique,
          exactClique_red_exactIndSet,
          exactIndSet_red_exactVertexCover,
          exactIndSet_red_indSetRankFacet,
          unsat_red_uniqueSat,
          fun hSat => ⟨satUnsatLang_dpComplete_of_sat_npHard hSat,
            exactCliqueLang_dpComplete_of_sat_npHard hSat,
            exactIndSetLang_dpComplete_of_sat_npHard hSat,
            exactVertexCoverLang_dpComplete_of_sat_npHard hSat,
            indSetRankFacetLang_dpComplete_of_sat_npHard hSat⟩⟩,
         ⟨hsep.1, hsep.2.1⟩,
         ⟨hbar.1.1, hbar.2.1.1⟩⟩

/-! ## Section 2: Unified Papadimitriou–Yannakakis (1984) Atlas Theorems -/

/-- **Assumption-Free PY84 Core Atlas (`py84_dp_facets_core_atlas`):**
Bundles all unconditional structural inclusions, closure laws, concrete polynomial-time
reductions, Chvátal–Padberg clique facet characterization, `INDSET_RANK_FACET ∈ D^P`,
`EXACT_INDSET ≤_m^p INDSET_RANK_FACET`, maximal-vs-rank facet contrast, collapse sharpness,
executable `decide` witnesses, and Bridges 1–4 without any arithmetic consistency hypothesis. -/
theorem py84_dp_facets_core_atlas :
    -- (1) Structural hierarchy & collapse laws:
    ((∀ L : Word → Bool, InP L → InDP L) ∧
     (∀ L : Word → Bool, InNP L → InDP L) ∧
     (∀ L : Word → Bool, InCoNP L → InDP L) ∧
     (∀ L : Word → Bool, InDP L → InPNP2 L) ∧
     (∀ L : Word → Bool, InPNP2 L → InDelta2P L) ∧
     (∀ L₁ L₂ : Word → Bool, InDP L₁ → InDP L₂ → InDP (fun x => L₁ x && L₂ x)) ∧
     ((∀ L : Word → Bool, InDP L ↔ InNP L) ↔ (∀ L : Word → Bool, InNP L ↔ InCoNP L))) ∧
    -- (2) Canonical `D^P` memberships (`SAT_UNSAT`, `EXACT_*`, `UNIQUE_SAT`, `MIN_UNSAT`,
    --     `CRITICAL_CLIQUE`, `INDSET_RANK_FACET`) and `AT_MOST_ONE_SAT ∈ co-NP`:
    (InDP satUnsatLang ∧ InDP exactCliqueLang ∧ InDP exactIndSetLang ∧
     InDP exactVertexCoverLang ∧ InCoNP atMostOneSatLang ∧ InDP uniqueSatLang ∧
     InDP minUnsatLang ∧ InDP criticalCliqueLang ∧ InDP indSetRankFacetLang) ∧
    -- (3) Concrete polynomial-time many-one reductions and conditional `D^P`-completeness:
    (PolyManyOneRed satUnsatLang exactCliqueLang ∧
     PolyManyOneRed exactCliqueLang exactIndSetLang ∧
     PolyManyOneRed exactIndSetLang exactVertexCoverLang ∧
     PolyManyOneRed exactIndSetLang indSetRankFacetLang ∧
     PolyManyOneRed unsatLang uniqueSatLang ∧
     (IsNPHard satLang →
       IsDPComplete satUnsatLang ∧ IsDPComplete exactCliqueLang ∧
       IsDPComplete exactIndSetLang ∧ IsDPComplete exactVertexCoverLang ∧
       IsDPComplete indSetRankFacetLang)) ∧
    -- (4) Polyhedral combinatorics: full-dimensionality, Chvátal–Padberg clique facets (`∈ P`),
    --     and rank-inequality facet characterization (`D^P`-complete):
    ((∀ G : FinGraph, IsFullDim (indSetVerts G)) ∧
     (∀ (G : FinGraph) (C : Finset (Fin G.n)), G.isClique C →
        (IsFacet (indSetVerts G) (indVec C) 1 ↔ G.isMaximalClique C)) ∧
     InP maxCliqueIneqLang ∧
     (∀ (G : FinGraph) (k : ℕ),
        1 ≤ (py84FacetPadGraph G k).1.n ∧
        (IsFacet (indSetVerts (py84FacetPadGraph G k).1) (fun _ => 1)
          ((py84FacetPadGraph G k).2 : ℚ) ↔ G.exactIndSet k))) ∧
    -- (5) Concrete sharpness & polyhedral witness receipts:
    (IsFullDim (indSetVerts pathP3) ∧
     IsFacet (indSetVerts completeK3)
       (indVec ({⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩} : Finset (Fin completeK3.n))) 1 ∧
     ¬IsFacet (indSetVerts completeK3)
       (indVec ({⟨0, by decide⟩, ⟨1, by decide⟩} : Finset (Fin completeK3.n))) 1) :=
  ⟨⟨fun _ => inP_subset_inDP,
    fun _ => inNP_subset_inDP,
    fun _ => inCoNP_subset_inDP,
    fun _ => inDP_subset_inPNP2,
    fun _ => inPNP2_subset_inDelta2P,
    fun _ _ => inDP_closed_under_inter,
    inDP_eq_inNP_iff_inNP_eq_inCoNP⟩,
   ⟨satUnsatLang_inDP, exactCliqueLang_inDP, exactIndSetLang_inDP,
    exactVertexCoverLang_inDP, atMostOneSatLang_inCoNP, uniqueSatLang_inDP,
    minUnsatLang_inDP, criticalCliqueLang_inDP, indSetRankFacetLang_inDP⟩,
   ⟨satUnsat_red_exactClique, exactClique_red_exactIndSet,
    exactIndSet_red_exactVertexCover, exactIndSet_red_indSetRankFacet,
    unsat_red_uniqueSat,
    fun hSat => ⟨satUnsatLang_dpComplete_of_sat_npHard hSat,
      exactCliqueLang_dpComplete_of_sat_npHard hSat,
      exactIndSetLang_dpComplete_of_sat_npHard hSat,
      exactVertexCoverLang_dpComplete_of_sat_npHard hSat,
      indSetRankFacetLang_dpComplete_of_sat_npHard hSat⟩⟩,
   ⟨isFullDim_indSetVerts,
    fun _ _ hC => isFacet_cliqueIneq_iff_isMaximalClique hC,
    maxCliqueIneqLang_inP,
    py84FacetPadGraph_isFacet_iff⟩,
   ⟨witness2_indSetPolytope_P3_isFullDim.1,
    witness3_K3_facet_vs_nonfacet_polyhedral.1,
    witness3_K3_facet_vs_nonfacet_polyhedral.2⟩⟩

/-- **Grand Unified Papadimitriou–Yannakakis (1984) Atlas (`py84_dp_facets_grand_atlas`):**
Combines `py84_dp_facets_core_atlas` with all five live public `PNP` bridges (isolating
`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` strictly to Bridge 5 and this
grand atlas). -/
theorem py84_dp_facets_grand_atlas
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    (∀ words : List Word,
      Language.IsRegular ({input | input ∈ words} : Language Bool) ∧
      InDP (PNP.FiniteAutomata.decideWord words)) ∧
    PrimrecRel (FFL.FirstOrder.Arithmetic.Bootstrapping.Proof (V := Nat)
      FFL.FirstOrder.Arithmetic.Peano) ∧
    Primrec PNP.SelfReduciblePSPACE.qbfWord ∧
    InP maxCliqueIneqLang ∧
    InDP indSetRankFacetLang ∧
    PolyManyOneRed satUnsatLang indSetRankFacetLang ∧
    (IsNPHard satLang →
      IsDPComplete satUnsatLang ∧
      IsDPComplete exactCliqueLang ∧
      IsDPComplete exactIndSetLang ∧
      IsDPComplete exactVertexCoverLang ∧
      IsDPComplete indSetRankFacetLang) ∧
    ¬PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang ∧
    (FFL.FirstOrder.Arithmetic.Peano ⊬
      PNP.OracleCounterexample.counterexampleWordwiseEqBstar) := by
  have hb5 := py84_bridge_grand_barrier_synthesis
  exact ⟨fun words => ⟨(py84_bridge_finite_automata words).1,
      (py84_bridge_finite_automata words).2.2.2.2.1⟩,
    py84_bridge_computable_peano_proof.2.1,
    py84_bridge_self_reducible_pspace.1,
    maxCliqueIneqLang_inP,
    indSetRankFacetLang_inDP,
    satUnsat_red_indSetRankFacet,
    hb5.1.2.2.2.2.2,
    hb5.2.1.2,
    hb5.2.2.1.2.2.2.2.2.2⟩

end PNP.DPFacetsComplexityPY84Atlas
