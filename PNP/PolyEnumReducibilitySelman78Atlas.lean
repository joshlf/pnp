/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.Selman78SharpnessAndWitnessTheorem
import PNP.ConstructiveKarpLipton
import PNP.SelfReduciblePSPACE
import PNP.FiniteAutomata
import PNP.CKSAPTimeEqPSPACETheorem
import PNP.GrandBarrierSynthesis

/-!
# Selman (1978) Polynomial-Time Enumeration Reducibility Unified Atlas

Unified public entry point for Alan L. Selman, *"Polynomial Time Enumeration Reducibility"*,
*SIAM Journal on Computing* **7**(4):440–457 (Nov 1978), `doi:10.1137/0207035`, connecting the
complete `Selman78` formalization (`PNP.Selman78WordMachineCore`,
`PNP.Selman78PolyEnumOperatorCore`, `PNP.Selman78TowerDiagCore`,
`PNP.Selman78NPCharacterizationAndSepCore`, `PNP.Selman78SharpnessAndWitnessTheorem`) to five
checked-in modules of the `PNP` repository:

1. **Bridge 1 (`selman78_bridge_constructive_karp_lipton`):** connects `PNP.ConstructiveKarpLipton`
   (`diagonalHardLang_not_inPPoly`, `shannon_hard_slice`, `inPPoly_satWord_imp_pi2_iff_sigma2`,
   `constructive_karp_lipton_word_packet`) to uniform `≤_e^p` downward closure on `NP`, `prefixTree`
   positive enumeration on `diagonalHardLang`, and `P = NP` vs. `E`-level reducibility separations.
2. **Bridge 2 (`selman78_bridge_self_reducible_pspace`):** connects `PNP.SelfReduciblePSPACE`
   (`qbfWord_encode_eq_evalQBF`, `passesQBFLocalTests_iff_correct`, `bstarQBF_collapsing`,
   `no_uniform_qbf_collapsing_solver`) to downward self-reducible `prefixTree` reductions on
   `qbfWord` and `diagExistB` (`PolyEnumRed ∧ ¬ PolyTuringRed ∧ ¬ PolyPosRed`).
3. **Bridge 3 (`selman78_bridge_finite_automata`):** proves `InP`, `InNP`, `InCoNP`, and `InE` for
   every compiled finite automaton `PNP.FiniteAutomata.decideWord words`, yielding exact
   characterizations `InNP A ↔ PolyEnumRed A (decideWord words)` and
   `Sigma01 A ↔ UnboundedEnumRed A (decideWord words)` alongside `Language.IsRegular`.
4. **Bridge 4 (`selman78_bridge_cks_aptime_pspace`):** connects `PNP.CKSAPTimeEqPSPACETheorem`
   (`qbfATM_eval`, `qbf_in_dspace`, `aptime_pspace_simulations`) — where `APTIME` is
   unconditionally complement-closed — against Selman (1978)'s exact `NP = co-NP` closure
   equivalences for `≤_e^p`, `≤_T^p`, and `≤_{1-neg}^p` and the `diagPosSep`/`diagEnumSep`
   separations.
5. **Bridge 5 (`selman78_bridge_grand_barrier_synthesis`):** isolates
   `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` strictly to Bridge 5 and the
   unified Atlas `selman78_poly_enum_atlas`, linking Selman (1978)'s positive-vs-Turing degree
   structure to `unconditional_constructive_separations_choice_free` and
   `four_barrier_and_escape_route_synthesis`.
-/

set_option autoImplicit false

namespace PNP.Selman78

/-! ## Section 1: Compiled Finite Automaton `InP` / `InNP` / `Sigma01` Bridge Lemmas -/

/-- Every finite word-list language compiled by `PNP.FiniteAutomata.decideWord words` belongs to
uniform polynomial time `InP`. -/
theorem inP_finiteAutomata_decideWord (words : List Word) :
    InP (PNP.FiniteAutomata.decideWord words) := by
  refine ⟨fun x => [tableOracle (encodeWordList words) x],
    polyFn_tableMem (polyFn_const (encodeWordList words)) polyFn_id, fun x => ?_⟩
  simp only [wordToBool_singleton]
  apply Bool.eq_iff_iff.mpr
  rw [tableOracle_encodeWordList_iff, PNP.FiniteAutomata.decideWord_iff]

/-- Every compiled finite automaton `PNP.FiniteAutomata.decideWord words` sits in `InP ∩ InNP ∩
InCoNP ∩ InE` and recognizes a regular language `Language.IsRegular`. -/
theorem finiteAutomata_decideWord_classes (words : List Word) :
    Language.IsRegular ({x : Word | PNP.FiniteAutomata.decideWord words x = true} : Language Bool) ∧
    InP (PNP.FiniteAutomata.decideWord words) ∧
    InNP (PNP.FiniteAutomata.decideWord words) ∧
    InCoNP (PNP.FiniteAutomata.decideWord words) ∧
    InE (PNP.FiniteAutomata.decideWord words) := by
  have hP := inP_finiteAutomata_decideWord words
  have hReg : Language.IsRegular
      ({x : Word | PNP.FiniteAutomata.decideWord words x = true} : Language Bool) := by
    have hEq : ({x : Word | PNP.FiniteAutomata.decideWord words x = true} : Language Bool) =
        ({x : Word | x ∈ words} : Language Bool) := by
      ext x; exact PNP.FiniteAutomata.decideWord_iff words x
    rw [hEq]
    exact PNP.FiniteAutomata.list_language_regular words
  exact ⟨hReg, hP, inP_subset_inNP hP, inP_subset_inCoNP hP, inP_subset_inE hP⟩

/-! ## Section 2: Bridge 1 — Constructive Karp–Lipton & Circuit Lower Bounds -/

/-- **Bridge 1 (`ConstructiveKarpLipton` × `Selman 1978`):**
Connects unconditional non-uniform circuit hardness (`diagonalHardLang_not_inPPoly`,
`shannon_hard_slice`) and constructive Karp–Lipton collapse (`inPPoly_satWord_imp_pi2_iff_sigma2`,
`constructive_karp_lipton_word_packet`) to uniform `≤_e^p` closure on `SATCertificate.satWord`,
positive enumeration of `prefixTree diagonalHardLang`, and the `P = NP` collapse boundary. -/
theorem selman78_bridge_constructive_karp_lipton :
    -- (1) Constructive Shannon non-uniform circuit lower bounds:
    (¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang ∧
      (∀ {n S : Nat}, S + 1 ≤ 2 ^ n →
        ∀ C : PNP.OracleCircuit.Circuit, (PNP.OracleCircuit.encode C).length ≤ S →
          ¬ PNP.ConstructiveKarpLipton.ComputesSlice C
              (PNP.ConstructiveKarpLipton.hardSliceLang S) n)) ∧
    -- (2) Constructive Karp–Lipton `Π₂ ↔ Σ₂` and single-word packet collapse:
    ((PNP.ConstructiveKarpLipton.InPPoly PNP.SATCertificate.satWord →
        ∃ c k : Nat, ∀ (n₁ n₂ : Nat) (φ : PNP.FiniteSearch.Formula (n₁ + n₂)),
          PNP.ConstructiveKarpLipton.evalPi2 n₁ n₂ φ = true ↔
            ∃ Cs : List PNP.OracleCircuit.Circuit,
              Cs.length = (PNP.SATCertificate.encodeFormula φ).length + 1 ∧
              (∀ (m : Nat) (hm : m < Cs.length),
                (PNP.OracleCircuit.encode Cs[m]).length ≤ c * (m + 1) ^ k) ∧
              ∀ (u : Word) (hu : u.length = n₁),
                (PNP.ConstructiveKarpLipton.restrictMany φ u hu).eval
                  (fun i => PNP.OracleCircuit.lookup
                    (PNP.ConstructiveKarpLipton.circuitSelfReduce Cs
                      (PNP.ConstructiveKarpLipton.restrictMany φ u hu)) i) = true) ∧
      (∀ {n₁ n₂ c k : Nat} (φ : PNP.FiniteSearch.Formula (n₁ + n₂)),
        (∀ m ≤ (PNP.SATCertificate.encodeFormula φ).length,
          ∃ C : PNP.OracleCircuit.Circuit,
            (PNP.OracleCircuit.encode C).length ≤ c * (m + 1) ^ k ∧
            PNP.ConstructiveKarpLipton.ComputesSlice C PNP.SATCertificate.satWord m) →
        (PNP.ConstructiveKarpLipton.evalPi2 n₁ n₂ φ = true ↔
          ∃ pkt : Word,
            pkt.length ≤ (2 * c + 3) * ((PNP.SATCertificate.encodeFormula φ).length + 1) ^ (k + 1) ∧
            ∀ (u : Word) (hu : u.length = n₁),
              (PNP.ConstructiveKarpLipton.restrictMany φ u hu).eval
                (fun i => PNP.OracleCircuit.lookup
                  (PNP.ConstructiveKarpLipton.circuitSelfReduce
                    (PNP.ConstructiveKarpLipton.packetCircuits pkt)
                    (PNP.ConstructiveKarpLipton.restrictMany φ u hu)) i) = true))) ∧
    -- (3) Selman (1978) uniform `≤_e^p` bridge on `satWord` and `diagonalHardLang`:
    ((InNP PNP.SATCertificate.satWord →
        ∀ A : Lang, PolyEnumRed A PNP.SATCertificate.satWord → InNP A) ∧
      PolyEnumRed (prefixTree PNP.ConstructiveKarpLipton.diagonalHardLang)
        PNP.ConstructiveKarpLipton.diagonalHardLang ∧
      PolyTuringRed (compLang PNP.ConstructiveKarpLipton.diagonalHardLang)
        PNP.ConstructiveKarpLipton.diagonalHardLang ∧
      ((∀ L : Lang, InP L ↔ InNP L) ↔
        (∀ A B : Lang, PolyEnumRed A B → InP B → InP A))) :=
  ⟨⟨PNP.ConstructiveKarpLipton.diagonalHardLang_not_inPPoly,
     fun hS C hlen => PNP.ConstructiveKarpLipton.shannon_hard_slice hS C hlen⟩,
   ⟨PNP.ConstructiveKarpLipton.inPPoly_satWord_imp_pi2_iff_sigma2,
     fun φ hSat => PNP.ConstructiveKarpLipton.constructive_karp_lipton_word_packet φ hSat⟩,
   ⟨fun hSat _ hRed => inNP_closed_downward_under_enum hRed hSat,
     prefixTree_polyEnumRed_self PNP.ConstructiveKarpLipton.diagonalHardLang,
     compLang_polyTuringRed_self PNP.ConstructiveKarpLipton.diagonalHardLang,
     inP_closed_downward_under_enum_iff_p_eq_np.1⟩⟩

/-! ## Section 3: Bridge 2 — Self-Reducible `PSPACE` & Downward Prefix Trees -/

/-- **Bridge 2 (`SelfReduciblePSPACE` × `Selman 1978`):**
Connects downward local-consistency self-reducibility of `QBF` (`qbfWord_encode_eq_evalQBF`,
`passesQBFLocalTests_iff_correct`) and non-uniformity of `QBF`-collapsing oracles
(`bstarQBF_collapsing`, `no_uniform_qbf_collapsing_solver`) to Selman (1978)'s positive
enumeration closure on `qbfWord` and `prefixTree`, paired with the downward self-reducible
separation `prefixTree diagExistB`. -/
theorem selman78_bridge_self_reducible_pspace :
    -- (1) Published `QBF` encoding and downward local-test self-reducibility:
    ((∀ (qs : List Bool) (f : PNP.FiniteSearch.Formula qs.length),
        PNP.SelfReduciblePSPACE.qbfWord (PNP.SelfReduciblePSPACE.encodeQBF qs f) =
          PNP.SelfReduciblePSPACE.evalQBF qs f) ∧
      (∀ run : PNP.SelfReduciblePSPACE.BoundedQBFCandidate,
        (∀ qs f, PNP.SelfReduciblePSPACE.qbfLocalTest run qs f = true) ↔
          ∀ qs f, run qs f = some (PNP.SelfReduciblePSPACE.evalQBF qs f))) ∧
    -- (2) `QBF`-collapsing oracle existence vs. uniform solver refutation:
    (PNP.SelfReduciblePSPACE.QBFCollapsingOracle PNP.SelfReduciblePSPACE.bstarQBF ∧
      ¬ ∃ e : Nat, ∀ A : Word → Bool, PNP.SelfReduciblePSPACE.QBFCollapsingOracle A →
        ∃ c k : Nat, ∀ x : Word, ∃ b : Bool,
          PNP.OracleTapeMachine.evalCode e A x (c * (x.length + 1) ^ k) = some b ∧
          (b = true ↔ PNP.SelfReduciblePSPACE.OracleQBF.Sat A x)) ∧
    -- (3) Selman (1978) `≤_e^p` / `≤_{pos}^p` / `prefixTree` bridge on `qbfWord` and `diagExistB`:
    (PolyEnumRed (prefixTree PNP.SelfReduciblePSPACE.qbfWord) PNP.SelfReduciblePSPACE.qbfWord ∧
      (InNP PNP.SelfReduciblePSPACE.qbfWord →
        InNP (prefixTree PNP.SelfReduciblePSPACE.qbfWord)) ∧
      (∀ A : Lang, PolyPosRed A PNP.SelfReduciblePSPACE.qbfWord →
        InNP PNP.SelfReduciblePSPACE.qbfWord → InNP A) ∧
      (PolyEnumRed (prefixTree diagExistB) diagExistB ∧
        ¬ PolyTuringRed (prefixTree diagExistB) diagExistB ∧
        ¬ PolyPosRed (prefixTree diagExistB) diagExistB)) :=
  ⟨⟨PNP.SelfReduciblePSPACE.qbfWord_encode_eq_evalQBF,
     PNP.SelfReduciblePSPACE.passesQBFLocalTests_iff_correct⟩,
   ⟨PNP.SelfReduciblePSPACE.bstarQBF_collapsing,
     PNP.SelfReduciblePSPACE.no_uniform_qbf_collapsing_solver⟩,
   ⟨prefixTree_polyEnumRed_self PNP.SelfReduciblePSPACE.qbfWord,
     inNP_prefixTree,
     fun _ hPos hQ => inNP_closed_downward_under_pos hPos hQ,
     prefixTree_diagExistB_separation⟩⟩

/-! ## Section 4: Bridge 3 — Compiled Finite Automata & Bottom `≤_e^p` / `Σ⁰_1` Degree -/

/-- **Bridge 3 (`FiniteAutomata` × `Selman 1978`):**
For every finite word list `words`, the compiled DFA decider `PNP.FiniteAutomata.decideWord words`
is regular, lies in `P ∩ NP ∩ co-NP ∩ E`, is closed downward in `P` under `≤_T^p`, and
simultaneously characterizes `NP` under bounded `≤_e^p` (`InNP A ↔ PolyEnumRed A D`) and `Σ⁰_1`
under unbounded `≤_{e,unb}^p` (`Sigma01 A ↔ UnboundedEnumRed A D`). -/
theorem selman78_bridge_finite_automata (words : List Word) :
    let D := PNP.FiniteAutomata.decideWord words
    Language.IsRegular ({x : Word | D x = true} : Language Bool) ∧
    InP D ∧ InNP D ∧ InCoNP D ∧ InE D ∧
    (∀ A : Lang, PolyTuringRed A D → InP A) ∧
    (∀ A : Lang, InNP A ↔ PolyEnumRed A D) ∧
    (∀ A : Lang, Sigma01 A ↔ UnboundedEnumRed A D) := by
  dsimp only
  obtain ⟨hReg, hP, hNP, hCoNP, hE⟩ := finiteAutomata_decideWord_classes words
  have hSigD : Sigma01 (PNP.FiniteAutomata.decideWord words) := inNP_subset_sigma01 hNP
  refine ⟨hReg, hP, hNP, hCoNP, hE,
    fun _ hT => inP_closed_downward_under_turing hT hP,
    fun A => inNP_iff_polyEnumRed_of_inNP hNP A,
    fun A => ⟨fun hA => sigma01_imp_unboundedEnumRed_any hA _,
      fun hRed => sigma01_closed_downward_under_unboundedEnumRed hRed hSigD⟩⟩

/-! ## Section 5: Bridge 4 — CKS `APTIME = PSPACE` vs. Positive Monotonicity Asymmetry -/

/-- **Bridge 4 (`CKSAPTimeEqPSPACETheorem` × `Selman 1978`):**
Contrasts unconditional complement closure of alternating polynomial time (`APTIME = PSPACE`,
`TQBF ∈ ATIME(n) ⊆ PSPACE`) with Selman (1978)'s exact `NP = co-NP` closure equivalences for
`≤_e^p`, `≤_T^p`, and single-negation `≤_{1-neg}^p`, plus the unconditional positive-vs-Turing
separations `diagPosSep` and `diagEnumSep`. -/
theorem selman78_bridge_cks_aptime_pspace :
    -- (1) CKS `TQBF ∈ ATIME(n) ⊆ PSPACE` and `APTIME = PSPACE` with unconditional complement closure:
    ((∀ (qs : List Bool) (f : PNP.FiniteSearch.Formula qs.length),
        PNP.CKSAPTimeEqPSPACETheorem.qbfATM.eval qs.length ⟨qs, f⟩ =
          PNP.SelfReduciblePSPACE.evalQBF qs f) ∧
      (∀ (qs : List Bool) (f : PNP.FiniteSearch.Formula qs.length),
        PNP.CKSAlternatingTimeVsSpaceCore.dfsEval
            PNP.CKSAPTimeEqPSPACETheorem.qbfATM ⟨qs, f⟩ qs.length [] =
            PNP.SelfReduciblePSPACE.evalQBF qs f ∧
          ∀ t' q, PNP.CKSAlternatingTimeVsSpaceCore.Calls PNP.CKSAPTimeEqPSPACETheorem.qbfATM
              ⟨qs, f⟩ qs.length [] t' q → q.length ≤ qs.length ∧ ∀ i ∈ q, i < 2) ∧
      (∀ L, PNP.CKSAPTimeEqPSPACETheorem.APTIME L →
        PNP.CKSAPTimeEqPSPACETheorem.APTIME (fun x => !L x)) ∧
      (∀ L, PNP.CKSAPTimeEqPSPACETheorem.PSPACE L →
        PNP.CKSAPTimeEqPSPACETheorem.NPSPACE L)) ∧
    -- (2) Selman (1978) `NP = co-NP` closure asymmetry & unconditional positive-vs-Turing separations:
    (((∀ A B : Lang, PolyEnumRed A B → InCoNP B → InCoNP A) ↔ (∀ L : Lang, InNP L ↔ InCoNP L)) ∧
      ((∀ A B : Lang, PolyTuringRed A B → InNP B → InNP A) ↔ (∀ L : Lang, InNP L ↔ InCoNP L)) ∧
      ((∀ A B : Lang, PolyOneNegRed A B → InNP B → InNP A) ↔ (∀ L : Lang, InNP L ↔ InCoNP L)) ∧
      (InE diagPosSep ∧ PolyTuringRed (compLang diagPosSep) diagPosSep ∧
        ¬ PolyPosRed (compLang diagPosSep) diagPosSep) ∧
      (InComputable diagEnumSep ∧ PolyTuringRed (compLang diagEnumSep) diagEnumSep ∧
        ¬ PolyEnumRed (compLang diagEnumSep) diagEnumSep)) :=
  ⟨⟨PNP.CKSAPTimeEqPSPACETheorem.qbfATM_eval,
     PNP.CKSAPTimeEqPSPACETheorem.qbf_in_dspace,
     PNP.CKSAPTimeEqPSPACETheorem.aptime_pspace_simulations.2.2,
     PNP.CKSAPTimeEqPSPACETheorem.aptime_pspace_simulations.2.1⟩,
   ⟨inCoNP_closed_downward_under_enum_iff_np_eq_conp,
     inNP_closed_downward_under_turing_iff_np_eq_conp,
     inNP_closed_under_oneNeg_iff_np_eq_conp,
     ⟨diagPosSep_inE, diagPosSep_compl_turingRed, diagPosSep_compl_not_posRed⟩,
     ⟨diagEnumSep_inComputable, diagEnumSep_compl_turingRed, diagEnumSep_compl_not_enumRed⟩⟩⟩

/-! ## Section 6: Bridge 5 — Grand Barrier Synthesis (`Consistent Peano` Isolated Here) -/

/-- **Bridge 5 (`GrandBarrierSynthesis` × `Selman 1978`):**
Isolates `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` strictly to this bridge
and the unified Atlas, pairing the choice-free constructive separation core and four-barrier
synthesis (`PNP.GrandBarrierSynthesis`) with Selman (1978)'s `NP = co-NP` characterization,
strict reducibility separations (`≤_m^p ⊊ ≤_c^p ⊊ ≤_{pos}^p ⊊ ≤_e^p`, `≤_e^p ⋈ ≤_T^p`), and
sharpness witnesses. -/
theorem selman78_bridge_grand_barrier_synthesis
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    -- (1) Choice-free constructive separations from `GrandBarrierSynthesis`:
    ((∀ {n : Nat} (f : PNP.FiniteSearch.Formula n),
        PNP.WhiteBoxTableauDiagonal.satActiveVars f = PNP.FiniteSearch.sat f) ∧
      ¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang) ∧
    -- (2) Four-barrier relativization & natural-proofs headlines from `GrandBarrierSynthesis`:
    ((PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
          (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle) ∧
        ¬ PNP.OracleCounterexample.RelativizedQ1 ∧
        (FFL.FirstOrder.Arithmetic.Peano ⊬
          PNP.OracleCounterexample.counterexampleWordwiseEqBstar)) ∧
      (PNP.SATCertificate.InNP (fun x => !PNP.SATCertificate.satWord x) ↔
        PNP.CoNPQuestionsAndKPT.coSatExists.Evalb (M := Nat) ![])) ∧
    -- (3) Selman (1978) flagship theorems & sharpness master:
    ((∀ K : Lang, IsNPComplete K →
        (PolyEnumRed (compLang K) K ↔ (∀ L : Lang, InNP L ↔ InCoNP L))) ∧
      (InE diagExistA ∧ InE diagExistB ∧
        PolyEnumRed diagExistA diagExistB ∧ ¬ PolyTuringRed diagExistA diagExistB) ∧
      (InComputable diagEnumSep ∧
        PolyTuringRed (compLang diagEnumSep) diagEnumSep ∧
        ¬ PolyEnumRed (compLang diagEnumSep) diagEnumSep) ∧
      (Sigma01 haltLang ∧ UnboundedEnumRed haltLang emptyOracle ∧
        ¬ Sigma01 (compLang haltLang) ∧ ¬ InComputable haltLang)) := by
  have hcf := PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free
  have hfb := PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  exact ⟨⟨fun f => hcf.1 f, hcf.2.1⟩,
    ⟨⟨hfb.1.1.1, hfb.1.1.2.1, hfb.1.1.2.2.2.2.2.2⟩, hfb.2.2.2.2.2.2⟩,
    ⟨fun K hK => npComplete_compl_enum_iff_np_eq_conp (K := K) hK,
     ⟨diagExistA_inE, diagExistB_inE, diagExistA_enumRed_diagExistB,
       diagExistA_not_turingRed_diagExistB⟩,
     ⟨diagEnumSep_inComputable, diagEnumSep_compl_turingRed, diagEnumSep_compl_not_enumRed⟩,
     ⟨haltLang_sigma01, (unboundedEnumRed_emptyOracle_iff_sigma01 haltLang).mpr haltLang_sigma01,
       haltLang_compl_not_sigma01, haltLang_not_inComputable_and_not_inNP.1⟩⟩⟩

/-! ## Section 7: Unified Selman (1978) Atlas Capstone -/

/-- **Unified Atlas (`Selman 1978` — Polynomial-Time Enumeration Reducibility):**
Packages the complete formalization of Alan L. Selman's 1978 *SIAM J. Comput.* paper:
1. Operator core, inclusion chain, `universalNP` completeness, and `A ∈ NP ↔ A ≤_e^p K`;
2. Flagship Theorem 1 (`selman78_np_equals_conp_iff_closed_under_enum`);
3. Flagship Theorem 2 (`selman78_enum_vs_turing_and_pos_separations`);
4. Sharpness Contrasts 1–3 & six executable `decide` witnesses
   (`selman78_sharpness_and_witnesses_master`);
5. All five live `PNP` repository bridges (`ConstructiveKarpLipton`, `SelfReduciblePSPACE`,
   `FiniteAutomata`, `CKSAPTimeEqPSPACETheorem`, `GrandBarrierSynthesis`). -/
theorem selman78_poly_enum_atlas
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    -- (1) Operator core, inclusion chain & `NP` completeness characterization:
    ((∀ A B : Lang,
        (PolyManyOneRed A B → PolyConjRed A B) ∧
        (PolyConjRed A B → PolyPosRed A B) ∧
        (PolyManyOneRed A B → PolyDisjRed A B) ∧
        (PolyDisjRed A B → PolyPosRed A B) ∧
        (PolyPosRed A B → PolyEnumRed A B) ∧
        (PolyPosRed A B → PolyTuringRed A B) ∧
        (PolyEnumRed A B → PolyNPTuringRed A B) ∧
        (PolyTuringRed A B → PolyNPTuringRed A B)) ∧
      IsNPComplete universalNP ∧
      (∀ K : Lang, IsNPComplete K → ∀ A : Lang, InNP A ↔ PolyEnumRed A K)) ∧
    -- (2) Flagship Theorem 1 (`NP = co-NP` & `P = NP` closure equivalences):
    ((∀ A B : Lang, PolyEnumRed A B → InNP B → InNP A) ∧
      ((∀ A B : Lang, PolyEnumRed A B → InCoNP B → InCoNP A) ↔ (∀ L : Lang, InNP L ↔ InCoNP L)) ∧
      ((∀ A B : Lang, PolyTuringRed A B → InNP B → InNP A) ↔ (∀ L : Lang, InNP L ↔ InCoNP L)) ∧
      (∀ K : Lang, IsNPComplete K →
        (PolyEnumRed (compLang K) K ↔ (∀ L : Lang, InNP L ↔ InCoNP L))) ∧
      ((∀ L : Lang, InP L ↔ InNP L) ↔ (∀ A B : Lang, PolyEnumRed A B → InP B → InP A))) ∧
    -- (3) Flagship Theorem 2 (strict `E` / computable reducibility hierarchy & `≤_e^p ⋈ ≤_T^p`):
    ((InE diagConjA ∧ InE diagConjB ∧
        PolyConjRed diagConjA diagConjB ∧ ¬ PolyManyOneRed diagConjA diagConjB) ∧
      (InE diagDisjA ∧ InE diagDisjB ∧
        PolyDisjRed diagDisjA diagDisjB ∧ PolyPosRed diagDisjA diagDisjB ∧
        ¬ PolyConjRed diagDisjA diagDisjB) ∧
      (InE diagExistA ∧ InE diagExistB ∧
        PolyEnumRed diagExistA diagExistB ∧ ¬ PolyPosRed diagExistA diagExistB ∧
        ¬ PolyTuringRed diagExistA diagExistB) ∧
      (InE diagPosSep ∧ PolyTuringRed (compLang diagPosSep) diagPosSep ∧
        ¬ PolyPosRed (compLang diagPosSep) diagPosSep) ∧
      (InComputable diagEnumSep ∧ PolyTuringRed (compLang diagEnumSep) diagEnumSep ∧
        ¬ PolyEnumRed (compLang diagEnumSep) diagEnumSep)) ∧
    -- (4) Sharpness Contrasts 1–3 & executable `decide` witnesses:
    (((∀ A B : Lang, PolyOneNegRed A B → InNP B → InNP A) ↔ (∀ L : Lang, InNP L ↔ InCoNP L)) ∧
      (∀ A : Lang, UnboundedEnumRed A emptyOracle ↔ Sigma01 A) ∧
      (InComputable diagNotNP ∧ Sigma01 diagNotNP ∧
        UnboundedEnumRed diagNotNP emptyOracle ∧ ¬ PolyEnumRed diagNotNP emptyOracle ∧
        ¬ InNP diagNotNP) ∧
      (Sigma01 haltLang ∧ ¬ Sigma01 (compLang haltLang) ∧ ¬ InComputable haltLang) ∧
      (IsTally diagConjA ∧ IsTally diagDisjA ∧ IsTally diagExistA ∧
        IsTally diagPosSep ∧ IsTally diagEnumSep) ∧
      (PolyEnumRed (prefixTree diagExistB) diagExistB ∧
        ¬ PolyTuringRed (prefixTree diagExistB) diagExistB) ∧
      ((evalProg (fun q => decide (q ∈ ([[false], [true]] : List Word)))
          witnessConjProg [[]] 40).map (fun r => (wordToBool r.1, r.2.2)) =
          some (true, [[false], [true]])) ∧
      (prefixTree (fun q => q == [true, false]) (pairWord [true, true] []) = true)) ∧
    -- (5) Five live `PNP` bridges:
    (¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang ∧
      PNP.SelfReduciblePSPACE.QBFCollapsingOracle PNP.SelfReduciblePSPACE.bstarQBF ∧
      (∀ words : List Word,
        InP (PNP.FiniteAutomata.decideWord words) ∧
        ∀ A : Lang, InNP A ↔ PolyEnumRed A (PNP.FiniteAutomata.decideWord words)) ∧
      (∀ L, PNP.CKSAPTimeEqPSPACETheorem.APTIME L →
        PNP.CKSAPTimeEqPSPACETheorem.APTIME (fun x => !L x)) ∧
      (PNP.SATCertificate.InNP (fun x => !PNP.SATCertificate.satWord x) ↔
        PNP.CoNPQuestionsAndKPT.coSatExists.Evalb (M := Nat) ![])) := by
  have hB1 := selman78_bridge_constructive_karp_lipton
  have hB2 := selman78_bridge_self_reducible_pspace
  have hB4 := selman78_bridge_cks_aptime_pspace
  have hB5 := selman78_bridge_grand_barrier_synthesis
  have hF1 := selman78_np_equals_conp_iff_closed_under_enum
  have hF2 := selman78_enum_vs_turing_and_pos_separations
  have hSW := selman78_sharpness_and_witnesses_master
  exact ⟨⟨selman78_reducibility_inclusion_chain, universalNP_isNPComplete,
      fun K hK => inNP_iff_polyEnumRed_complete (K := K) hK⟩,
    ⟨hF1.1, hF1.2.2.1, hF1.2.2.2.2.1, fun K hK => (hF1.2.2.2.2.2.2.2.1 K hK).1,
      hF1.2.2.2.2.2.2.2.2.1⟩,
    hF2,
    ⟨hSW.1.2.2.1, hSW.2.1.1, hSW.2.1.2.2.1,
      ⟨hSW.2.1.2.2.2.1, hSW.2.1.2.2.2.2.2.1, hSW.2.1.2.2.2.2.2.2.1⟩,
      hSW.2.2.1.1,
      ⟨hSW.2.2.1.2.2.2.1, hSW.2.2.1.2.2.2.2.1⟩,
      hSW.2.2.2.1, hSW.2.2.2.2.2.2.2.1⟩,
    ⟨hB1.1.1, hB2.2.1.1,
      fun words => ⟨(selman78_bridge_finite_automata words).2.1,
        (selman78_bridge_finite_automata words).2.2.2.2.2.2.1⟩,
      hB4.1.2.2.1, hB5.2.1.2⟩⟩

end PNP.Selman78
