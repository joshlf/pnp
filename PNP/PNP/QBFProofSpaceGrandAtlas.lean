/-
Copyright (c) 2026 Josh Liebow-Feeser.
Released under either of Apache License 2.0 or MIT license at your option.
-/
import PNP.QBFBlackboardSpaceCore
import PNP.QBFTreeStrahlerSpaceCore
import PNP.QBFExistentialSpaceBridge
import PNP.QBFStrategyCapacitySpaceLB
import PNP.QBFQuantifierGatedSpaceLB
import PNP.QBFSpaceHierarchyAndTradeoffs
import PNP.ResolutionSpaceTimeGrandAtlas
import PNP.TotalSymbolSpaceLowerBoundsAndAtlas
import PNP.QBFSemanticLowerBoundGrandAtlas
import PNP.QRATAndDQBFGrandAtlas

/-!
# QBF Proof Space Complexity Grand Atlas

Unifies the entire formalization of Quantified Boolean Formula (QBF) proof space complexity across
`Tree-Q-Res`, `Q-Res`, `QU-Res`, `∀Exp+Res`, and `LD-Q-Res` with the existing propositional space,
total-symbol-space, QBF semantic/Frege lower-bound, and QRAT/DQBF grand atlases:

1. **Pillar 1 (`qbf_space_foundations_and_strahler_pillar`):**
   Universal linear clause-space upper bounds (`≤ numExistVars Φ.qprefix + 2`) in `Q-Res` and
   `∀Exp+Res`, exact `Tree-Q-Res` Horton–Strahler slot-space characterization and logarithmic
   blackboard simulation, soundness/strategy extraction, and sequential↔blackboard compilers.
2. **Pillar 2 (`qbf_existential_and_gated_transfer_pillar`):**
   Bidirectional propositional-to-QBF space transfer on both purely existential embeddings
   (`embedExistentialCNF`) and genuine non-vacuous `Π₂` quantifier-gated formulas (`qGateCNF`),
   lifting tree pebbling, quadratic PHP total space, and bounded-width expander Tseitin bounds.
3. **Pillar 3 (`qbf_semantic_capacity_and_essential_clause_pillar`):**
   Esteban–Torán minimum-axiom-cardinality and Atserias–Dalmau width-to-clause-space bridges,
   strategy-capacity `∀Exp+Res` linear clause-space and `Tree-Q-Res` Strahler/leaf lower bounds,
   and essential-clause total-space/variable-space lower bounds on `equalityQBF`, `completionQBF`,
   `kbkfPCNF`, `kbkflqPCNF`, and `qparityPCNF`.
4. **Pillar 4 (`qbf_space_hierarchy_and_tradeoffs_pillar`):**
   Complete space and size–space separation hierarchy (`Tree-Q-Res ⊊ Q-Res`,
   `Tree-Q-Res ⊊ LD-Q-Res`, `Q-Res/QU-Res/∀Exp+Res ⊊ LD-Q-Res`, `Q-Res ⊊ QU-Res`,
   `LD-Q-Res ⊊ QU-Res`, `Q-Res ⊥ ∀Exp+Res`, plus `Π₂` tree pebbling) and genuine `Π₂`
   multiplicative size–space trade-offs on `qPebXorPCNF (csTradeoffDAG k L m)`.
5. **Grand Unified Synthesis (`qbf_proof_space_grand_atlas`):**
   Joins Pillars 1–4 with `resolution_space_time_width_grand_atlas`,
   `propositional_proof_space_grand_atlas`, `qbf_semantic_vs_circuit_lb_grand_atlas`, and
   `qrat_and_dqbf_proof_complexity_grand_atlas`.
-/

namespace PNP.QBFProofSpaceGrandAtlas

open PNP
open PNP.QBFProofComplexityCore
open PNP.QBFBlackboardSpaceCore
open PNP.QBFTreeStrahlerSpaceCore
open PNP.QBFExistentialSpaceBridge
open PNP.QBFStrategyCapacitySpaceLB
open PNP.QBFQuantifierGatedSpaceLB
open PNP.QBFSpaceHierarchyAndTradeoffs
open PNP.BlackboardProofSpaceCore
open PNP.ResolutionBlackboardSpaceCore
open PNP.BlackboardFregeSpaceCore
open PNP.EstebanToranStrahlerTreeSpace
open PNP.GalesiPudlakThapenCPSpace
open PNP.GalesiKolodziejczykThapenPCRSpace
open PNP.QBFCostAndCapacityCore
open PNP.QBFFregeStrategyCore
open PNP.QBFSemanticHardFamilies
open PNP.QBFStrategyLowerBounds
open PNP.QBFStrategyAndSeparations
open PNP.QBFKBKFAndIRCalcBounds
open PNP.LongDistanceQResCore
open PNP.QuantifiedRATProofSystemCore
open PNP.QRATSimulatesQEFAndSeparations
open PNP.HenkinDQBFAndDependencyCalc
open PNP.PigeonholeTreeResolution hiding Word nodup_length_le_of_subset
open PNP.DAGResolutionWidthSize
open PNP.FregeTreeAndDepth
open PNP.FregeTreeAndLogDepth
open PNP.ConstantFormulaSpaceFregeAndAC0
open PNP.BlackboardSpaceSimulations
open PNP.ABSRWGenerator
open PNP.AlgebraicVsSemiAlgebraicSpaceAtlas
open PNP.BonacinaTotalSpaceLowerBounds
open PNP.ResolutionSpaceTimeGrandAtlas
open PNP.TotalSymbolSpaceLowerBoundsAndAtlas
open PNP.QBFSemanticLowerBoundGrandAtlas
open PNP.QRATAndDQBFGrandAtlas

/-- **Pillar 1 — QBF Space Foundations, Soundness, Compilers, & Horton–Strahler Space:**
Combines universal `numExistVars + 2` clause-space upper bounds for `Q-Res` and `∀Exp+Res`, exact
`Tree-Q-Res` Strahler slot-space characterization and logarithmic blackboard compilation, soundness
and causal strategy extraction across all blackboard QBF calculi, and sequential-to-blackboard
compilers (`Q-Res`, `QU-Res`, `LD-Q-Res`). -/
theorem qbf_space_foundations_and_strahler_pillar :
    ((∀ {Φ : PCNF}, evalPCNF Φ = false →
        ∃ π : QResSpaceProof Φ,
          π.clauseSpace ≤ numExistVars Φ.qprefix + 2 ∧ π.clauseSpace ≤ Φ.qprefix.length + 2) ∧
     (∀ {Φ : PCNF}, evalPCNF Φ = false →
        ∃ π : ForallExpSpaceProof Φ,
          π.clauseSpace ≤ numExistVars Φ.qprefix + 2 ∧ π.clauseSpace ≤ Φ.qprefix.length + 2)) ∧
    ((∀ (Φ : PCNF) (S : Nat),
        (∃ π : TreeQResProof Φ, π.strahlerSpace ≤ S) ↔
        (∃ π : TreeQResBBProof Φ, π.slotSpace ≤ S)) ∧
     (∀ {Φ : PCNF} (π : TreeQResProof Φ),
        π.toQResSpace.clauseSpace ≤ π.strahlerSpace + 1 ∧
        π.toQResSpace.clauseSpace ≤ Nat.log2 π.leaves + 2 ∧
        π.toQResSpace.length ≤ 3 * π.nodeSize) ∧
     (∀ {Φ : PCNF} (π : TreeQResProof Φ),
        ∃ π' : ForallExpSpaceProof Φ,
          π'.clauseSpace ≤ π.strahlerSpace + 1 ∧
          π'.clauseSpace ≤ Nat.log2 π.leaves + 2 ∧
          π'.length ≤ 2 * π.nodeSize)) ∧
    ((∀ {Φ : PCNF} (π : QResSpaceProof Φ),
        evalPCNF Φ = false ∧ (extractQResStrategy π.toQRes).falsifies) ∧
     (∀ {Φ : PCNF}, QUResSpaceProof Φ → evalPCNF Φ = false) ∧
     (∀ {Φ : PCNF}, ForallExpSpaceProof Φ → evalPCNF Φ = false) ∧
     (∀ {Φ : PCNF} (π : LDQResSpaceProof Φ),
        evalPCNF Φ = false ∧ (extractLDQResStrategy π.toLDQRes).falsifies) ∧
     (∀ {Φ : PCNF}, TreeQResProof Φ → evalPCNF Φ = false)) ∧
    ((∀ {Φ : PCNF} (π : QResProof Φ),
        ∃ πs : QResSpaceProof Φ, πs.length = π.size ∧ πs.clauseSpace ≤ π.size) ∧
     (∀ {Φ : PCNF} (π : QUResProof Φ),
        ∃ πs : QUResSpaceProof Φ, πs.length = π.size ∧ πs.clauseSpace ≤ π.size) ∧
     (∀ {Φ : PCNF} (π : LDQResProof Φ),
        ∃ πs : LDQResSpaceProof Φ, πs.length = π.size ∧ πs.clauseSpace ≤ π.size)) := by
  refine ⟨⟨fun h => qRes_universal_linear_clause_space h, fun h => forallExp_clause_space_ub h⟩,
    ⟨treeQRes_space_eq_strahler, fun π => treeQRes_to_qResSpace_spec π,
     fun π => ⟨(treeQRes_to_forallExpSpace π).1, (treeQRes_to_forallExpSpace π).2⟩⟩,
    ⟨fun π => ⟨qResSpace_sound π, qResSpace_extracts_winning_strategy π⟩,
     fun π => quResSpace_sound π, fun π => forallExpSpace_sound π,
     fun π => ⟨ldQResSpace_sound π, ldQResSpace_extracts_winning_strategy π⟩,
     fun π => treeQRes_sound π⟩,
    ⟨fun π => qResProof_to_qResSpace π, fun π => quResProof_to_quResSpace π,
     fun π => ldQResProof_to_ldQResSpace π⟩⟩

/-- **Pillar 2 — Propositional-to-QBF Space Transfer (`embedExistentialCNF` & `qGateCNF`):**
Captures bidirectional space preservation between propositional `ResConfigProof` and all four
blackboard QBF calculi on both purely existential embeddings (`embedExistentialCNF`) and genuine
non-vacuous `Π₂` quantifier-gated formulas (`qGateCNF`), together with lifted tree pebbling,
quadratic PHP total space, and bounded-width expander Tseitin space lower bounds. -/
theorem qbf_existential_and_gated_transfer_pillar :
    ((∀ {m : Nat} {cnf : CNF m} (π : ResConfigProof cnf),
        ∃ πq : QResSpaceProof (embedExistentialCNF cnf),
          πq.clauseSpace ≤ π.clauseSpace ∧ πq.totalSpace ≤ π.totalSpace ∧
          πq.varSpace ≤ π.varSpace ∧ πq.length ≤ π.length) ∧
     (∀ {m : Nat} {cnf : CNF m} (π : QResSpaceProof (embedExistentialCNF cnf)),
        ∃ πr : ResConfigProof cnf,
          πr.clauseSpace ≤ π.clauseSpace ∧ πr.totalSpace ≤ π.totalSpace ∧
          πr.varSpace ≤ π.varSpace ∧ πr.length ≤ π.length) ∧
     (∀ {m : Nat} {cnf : CNF m} (π : QUResSpaceProof (embedExistentialCNF cnf)),
        ∃ πr : ResConfigProof cnf,
          πr.clauseSpace ≤ π.clauseSpace ∧ πr.totalSpace ≤ π.totalSpace ∧
          πr.varSpace ≤ π.varSpace ∧ πr.length ≤ π.length) ∧
     (∀ {m : Nat} {cnf : CNF m} (π : ForallExpSpaceProof (embedExistentialCNF cnf)),
        ∃ πr : ResConfigProof cnf,
          πr.clauseSpace ≤ π.clauseSpace ∧ πr.totalSpace ≤ π.totalSpace ∧
          πr.varSpace ≤ π.varSpace ∧ πr.length ≤ π.length) ∧
     (∀ {m : Nat} {cnf : CNF m} (π : LDQResSpaceProof (embedExistentialCNF cnf)),
        ∃ πr : ResConfigProof cnf,
          πr.clauseSpace ≤ π.clauseSpace ∧ πr.totalSpace ≤ π.totalSpace ∧ πr.length ≤ π.length)) ∧
    ((∀ (h : Nat) (hh : 1 ≤ h),
        (∀ π : TreeQResProof (embedExistentialCNF (pebXorCNF (treePebDAG h hh))),
          h / 2 ≤ π.strahlerSpace + 1) ∧
        (∀ π : TreeQResBBProof (embedExistentialCNF (pebXorCNF (treePebDAG h hh))),
          h / 2 ≤ π.slotSpace + 1)) ∧
     (∀ n : Nat,
        (∀ π : QResSpaceProof (embedExistentialCNF (phpCNF n)), n ^ 2 / 4 ≤ π.totalSpace) ∧
        (∀ π : QUResSpaceProof (embedExistentialCNF (phpCNF n)), n ^ 2 / 4 ≤ π.totalSpace) ∧
        (∀ π : ForallExpSpaceProof (embedExistentialCNF (phpCNF n)), n ^ 2 / 4 ≤ π.totalSpace) ∧
        (∀ π : LDQResSpaceProof (embedExistentialCNF (phpCNF n)), n ^ 2 / 4 ≤ π.totalSpace)) ∧
     (∀ (m : Nat) (hm : 1208 ≤ m),
        ∃ b : Fin (2 * m) → Bool,
          let Φ := embedExistentialCNF
            (expanderTseitin3CNF (explicitExpanderMat m)
              (explicitExpanderMat_exactRowWeight m (Nat.le_trans (Nat.le_add_right 8 1200) hm)) b)
          evalPCNF Φ = false ∧
          (∀ π : QResSpaceProof Φ,
            m / 4832 - 3 ≤ π.clauseSpace ∧ (m / 4832 - 3) ^ 2 / 8 ≤ π.totalSpace) ∧
          (∀ π : QUResSpaceProof Φ,
            m / 4832 - 3 ≤ π.clauseSpace ∧ (m / 4832 - 3) ^ 2 / 8 ≤ π.totalSpace) ∧
          (∀ π : ForallExpSpaceProof Φ,
            m / 4832 - 3 ≤ π.clauseSpace ∧ (m / 4832 - 3) ^ 2 / 8 ≤ π.totalSpace) ∧
          (∀ π : LDQResSpaceProof Φ,
            m / 4832 - 3 ≤ π.clauseSpace ∧ (m / 4832 - 3) ^ 2 / 8 ≤ π.totalSpace))) ∧
    ((∀ {m : Nat} (cnf : CNF m),
        (evalPCNF (qGateCNF cnf) = false ↔ cnf.Unsatisfiable) ∧
        (isUnivVar (qGateCNF cnf).qprefix m = true ∧
          (∀ c ∈ (qGateCNF cnf).matrix, ∃ l ∈ c, l.var = m))) ∧
     (∀ {m : Nat} {cnf : CNF m} (π : ResConfigProof cnf),
        ∃ πq : QResSpaceProof (qGateCNF cnf),
          πq.clauseSpace ≤ π.clauseSpace + 1 ∧ πq.length ≤ π.length + 2) ∧
     (∀ {m : Nat} {cnf : CNF m} (π : QResSpaceProof (qGateCNF cnf)),
        ∃ πr : ResConfigProof cnf,
          πr.clauseSpace ≤ π.clauseSpace ∧ πr.totalSpace ≤ π.totalSpace ∧
          πr.varSpace ≤ π.varSpace ∧ πr.length ≤ π.length) ∧
     (∀ {m : Nat} {cnf : CNF m} (π : QUResSpaceProof (qGateCNF cnf)),
        ∃ πr : ResConfigProof cnf,
          πr.clauseSpace ≤ π.clauseSpace ∧ πr.totalSpace ≤ π.totalSpace ∧
          πr.varSpace ≤ π.varSpace ∧ πr.length ≤ π.length) ∧
     (∀ {m : Nat} {cnf : CNF m} (π : ForallExpSpaceProof (qGateCNF cnf)),
        ∃ πr : ResConfigProof cnf,
          πr.clauseSpace ≤ π.clauseSpace ∧ πr.totalSpace ≤ π.totalSpace ∧
          πr.varSpace ≤ π.varSpace ∧ πr.length ≤ π.length) ∧
     (∀ {m : Nat} {cnf : CNF m} (π : LDQResSpaceProof (qGateCNF cnf)),
        ∃ πr : ResConfigProof cnf,
          πr.clauseSpace ≤ π.clauseSpace ∧ πr.totalSpace ≤ π.totalSpace ∧ πr.length ≤ π.length)) ∧
    ((∀ (h : Nat) (hh : 1 ≤ h) (π : TreeQResProof (qPebXorPCNF (treePebDAG h hh))),
        h / 2 ≤ π.toQResSpace.clauseSpace ∧ h / 2 ≤ π.strahlerSpace + 1) ∧
     (∀ n : Nat,
        (∀ π : QResSpaceProof (qPhpPCNF n), n ^ 2 / 4 ≤ π.totalSpace) ∧
        (∀ π : QUResSpaceProof (qPhpPCNF n), n ^ 2 / 4 ≤ π.totalSpace) ∧
        (∀ π : ForallExpSpaceProof (qPhpPCNF n), n ^ 2 / 4 ≤ π.totalSpace) ∧
        (∀ π : LDQResSpaceProof (qPhpPCNF n), n ^ 2 / 4 ≤ π.totalSpace))) := by
  refine ⟨⟨fun π => resConfig_to_qResSpace_existential π,
      fun π => qResSpace_to_resConfig_existential π,
      fun π => quResSpace_to_resConfig_existential π,
      fun π => forallExpSpace_to_resConfig_existential π,
      fun π => ldQResSpace_to_resConfig_existential π⟩,
    ⟨fun h hh => qbf_pebXor_tree_clauseSpace_lb h hh, fun n => qbf_php_totalSpace_lb n,
     fun m hm => qbf_tseitin_space_lb m hm⟩,
    ⟨fun cnf => ⟨evalPCNF_qGateCNF_eq_false_iff cnf,
        ⟨(qGateCNF_nonvacuous cnf).1, (qGateCNF_nonvacuous cnf).2.2.1⟩⟩,
     fun π => resConfig_to_qResSpace_qGate π,
     fun π => qResSpace_to_resConfig_qGate π,
     fun π => quResSpace_to_resConfig_qGate π,
     fun π => forallExpSpace_to_resConfig_qGate π,
     fun π => ldQResSpace_to_resConfig_qGate π⟩,
    ⟨fun h hh π => qPebXorPCNF_clauseSpace_lb h hh π, fun n => qPhpPCNF_totalSpace_lb n⟩⟩

/-- **Pillar 3 — Semantic Strategy-Capacity, Width, and Essential-Clause Lower Bounds:**
Combines Esteban–Torán minimum-axiom-cardinality and Atserias–Dalmau width-to-clause-space
lower bounds, semantic strategy-capacity `∀Exp+Res` linear clause-space and `Tree-Q-Res`
Strahler/leaf bounds, and the essential-clause total-space/variable-space barrier across
`equalityQBF`, `completionQBF`, `kbkfPCNF`, `kbkflqPCNF`, and `qparityPCNF`. -/
theorem qbf_semantic_capacity_and_essential_clause_pillar :
    ((∀ {N : Nat} {cnf : CNF N} (w : Nat),
        (∀ A ∈ cnf, w ≤ (clauseSet A).card) →
        ∀ π : ResConfigProof cnf, w + 1 ≤ π.clauseSpace) ∧
     (∀ {n : Nat} {cnf : CNF n} (k w : Nat),
        cnfWidth cnf ≤ k → (∀ π_dag : DAGResProof cnf, w ≤ π_dag.width) →
        ∀ π : ResConfigProof cnf, w - k ≤ π.clauseSpace)) ∧
    ((∀ {Φ : PCNF} {c : QClause}, evalPCNF (dropClausePCNF Φ c) = true →
        (∀ π : QResSpaceProof Φ,
          (qClauseSet c).card ≤ π.totalSpace ∧
          (c.map QLit.var).toFinset.card ≤ π.varSpace ∧ qClauseWidth c ≤ π.maxWidth) ∧
        (∀ π : QUResSpaceProof Φ,
          (qClauseSet c).card ≤ π.totalSpace ∧
          (c.map QLit.var).toFinset.card ≤ π.varSpace ∧ qClauseWidth c ≤ π.maxWidth) ∧
        (∀ π : LDQResSpaceProof Φ, (c.map QLit.var).toFinset.card ≤ π.totalSpace)) ∧
     (∀ (n : Nat) (π : ForallExpSpaceProof (equalityQBF n)), n + 1 ≤ π.clauseSpace) ∧
     (∀ (n : Nat) (π : ForallExpSpaceProof (completionQBF n)), n + 1 ≤ π.clauseSpace)) ∧
    ((∀ n : Nat,
        (∀ π : QResSpaceProof (equalityQBF n),
          n ≤ π.totalSpace ∧ n ≤ π.varSpace ∧ 2 ^ n ≤ π.length) ∧
        (∀ π : QUResSpaceProof (equalityQBF n), n ≤ π.totalSpace ∧ n ≤ π.varSpace) ∧
        (∀ π : LDQResSpaceProof (equalityQBF n), n ≤ π.totalSpace) ∧
        (∀ π : ForallExpSpaceProof (equalityQBF n),
          n + 1 ≤ π.clauseSpace ∧ 2 ^ n ≤ π.length + 1)) ∧
     (∀ n : Nat,
        (∀ π : QResSpaceProof (completionQBF n), n ≤ π.totalSpace ∧ n ≤ π.varSpace) ∧
        (∀ π : QUResSpaceProof (completionQBF n), n ≤ π.totalSpace ∧ n ≤ π.varSpace) ∧
        (∀ π : LDQResSpaceProof (completionQBF n), n ≤ π.totalSpace) ∧
        (∀ π : ForallExpSpaceProof (completionQBF n),
          n + 1 ≤ π.clauseSpace ∧ 2 ^ n ≤ π.length + 1)) ∧
     (∀ n : Nat,
        (∀ π : QResSpaceProof (kbkfPCNF n),
          n + 1 ≤ π.totalSpace ∧ n + 1 ≤ π.varSpace ∧ 2 ^ n ≤ π.length) ∧
        (∀ π : QUResSpaceProof (kbkfPCNF n), n + 1 ≤ π.totalSpace ∧ n + 1 ≤ π.varSpace) ∧
        (∀ π : LDQResSpaceProof (kbkfPCNF n), n + 1 ≤ π.totalSpace)) ∧
     (∀ (n : Nat) (π : LDQResSpaceProof (kbkflqPCNF n)), 2 ^ n ≤ π.length) ∧
     (∀ (n : Nat) (π : QResSpaceProof (qparityPCNF n)),
        n + 1 ≤ π.totalSpace ∧ n + 1 ≤ π.varSpace ∧ n + 1 ≤ π.maxWidth ∧
        (∀ {ℓ : Nat}, 1 ≤ n → 1 ≤ ℓ →
          16 * ((2 * ℓ) ^ 3 + 1) ^ 2 ≤ n + 1 → 3 ^ ℓ ≤ 4 * (2 * n + 2 * π.length + 2)))) ∧
    ((∀ (n : Nat) (π : TreeQResProof (equalityQBF n)),
        n ≤ π.strahlerSpace ∧ 2 ^ (n - 1) ≤ π.leaves ∧ 2 ^ n ≤ 2 * π.nodeSize + 1) ∧
     (∀ (n : Nat) (π : TreeQResProof (completionQBF n)),
        n ≤ π.strahlerSpace ∧ 2 ^ (n - 1) ≤ π.leaves ∧ 2 ^ n ≤ 2 * π.nodeSize + 1) ∧
     (∀ (n : Nat) (π : TreeQResProof (kbkfPCNF n)),
        n + 1 ≤ π.toQResSpace.totalSpace ∧ n + 1 ≤ π.toQResSpace.varSpace ∧ 2 ^ n ≤ 3 * π.nodeSize) ∧
     (∀ (n : Nat) (π : TreeQResProof (qparityPCNF n)),
        n + 1 ≤ π.toQResSpace.totalSpace ∧ n + 1 ≤ π.toQResSpace.varSpace ∧
        n + 1 ≤ π.toQResSpace.maxWidth ∧
        (∀ {ℓ : Nat}, 1 ≤ n → 1 ≤ ℓ →
          16 * ((2 * ℓ) ^ 3 + 1) ^ 2 ≤ n + 1 → 3 ^ ℓ ≤ 4 * (2 * n + 6 * π.nodeSize + 2)))) := by
  refine ⟨⟨fun w hw π => estebanToran_minAxiomCard_clauseSpace_lb w hw π,
      fun k w hk hdag π => resConfig_atseriasDalmau_clauseSpace_lb k w hk hdag π⟩,
    ⟨fun htrue => essential_clause_totalSpace_lb htrue,
     forallExpSpace_equalityQBF_clauseSpace_lb, forallExpSpace_completionQBF_clauseSpace_lb⟩,
    ⟨equalityQBF_totalSpace_lb, completionQBF_totalSpace_lb, kbkf_totalSpace_and_exp_length_lb,
     kbkflq_exp_length_lb, qparity_totalSpace_and_length_lb⟩,
    ⟨treeQRes_equalityQBF_space_lb, treeQRes_completionQBF_space_lb,
     treeQRes_kbkf_space_lb, treeQRes_qparity_totalSpace_lb⟩⟩

/-- **Pillar 4 — QBF Proof-Space Separation Hierarchy & Genuine `Π₂` Size–Space Trade-Offs:**
Combines the full QBF space separation hierarchy (`Tree-Q-Res ⊊ Q-Res`, `Tree-Q-Res ⊊ LD-Q-Res`,
`Q-Res/QU-Res/∀Exp+Res ⊊ LD-Q-Res`, `Q-Res ⊊ QU-Res`, `LD-Q-Res ⊊ QU-Res`, `Q-Res ⊥ ∀Exp+Res`,
and `Π₂` tree pebbling) with the genuine `Π₂` multiplicative size–space trade-offs across
`Q-Res`, `QU-Res`, `∀Exp+Res`, and `LD-Q-Res` on `qPebXorPCNF (csTradeoffDAG k L m)`. -/
theorem qbf_space_hierarchy_and_tradeoffs_pillar :
    ((∀ n : Nat,
        (∃ π : QResSpaceProof (completionQBF n), π.clauseSpace ≤ 8 ∧ π.length ≤ 8 * n + 1) ∧
        (∀ π : TreeQResProof (completionQBF n),
          n ≤ π.strahlerSpace ∧ 2 ^ (n - 1) ≤ π.leaves ∧ 2 ^ n ≤ 2 * π.nodeSize + 1)) ∧
     (∀ (h : Nat) (hh : 1 ≤ h),
        (∃ π : QResSpaceProof (qPebXorPCNF (treePebDAG h hh)),
          π.length ≤ 26 * (treePebDAG h hh).numVerts + 7) ∧
        (∀ π : TreeQResProof (qPebXorPCNF (treePebDAG h hh)),
          h / 2 ≤ π.toQResSpace.clauseSpace ∧ h / 2 ≤ π.strahlerSpace + 1)) ∧
     (∀ n : Nat,
        (∃ π : LDQResSpaceProof (equalityQBF n), π.length = 5 * n + 1 ∧ π.clauseSpace ≤ 5 * n + 1) ∧
        (∀ π : QResSpaceProof (equalityQBF n),
          n ≤ π.totalSpace ∧ n ≤ π.varSpace ∧ 2 ^ n ≤ π.length) ∧
        (∀ π : QUResSpaceProof (equalityQBF n),
          n ≤ π.totalSpace ∧ n ≤ π.varSpace ∧ 2 ^ n ≤ π.length) ∧
        (∀ π : ForallExpSpaceProof (equalityQBF n),
          n + 1 ≤ π.clauseSpace ∧ n ≤ π.totalSpace ∧ 2 ^ n ≤ π.length + 1)) ∧
     (∀ n : Nat,
        ((∃ π : QUResSpaceProof (kbkfPCNF n), π.length ≤ 13 * n + 5 ∧ π.clauseSpace ≤ 13 * n + 5) ∧
         (∃ π : LDQResSpaceProof (kbkfPCNF n), π.length ≤ 11 * n + 5 ∧ π.clauseSpace ≤ 11 * n + 5) ∧
         (∀ π : QResSpaceProof (kbkfPCNF n),
            n + 1 ≤ π.totalSpace ∧ n + 1 ≤ π.varSpace ∧ 2 ^ n ≤ π.length)) ∧
        ((∃ π : QUResSpaceProof (kbkflqPCNF n), π.length ≤ 17 * n + 7 ∧ π.clauseSpace ≤ 17 * n + 7) ∧
         (∀ π : LDQResSpaceProof (kbkflqPCNF n), 2 ^ n ≤ π.length))) ∧
     ((∀ n : Nat,
          (∃ π : QResSpaceProof (completionQBF n), π.clauseSpace ≤ 8 ∧ π.length ≤ 8 * n + 1) ∧
          (∀ π : ForallExpSpaceProof (completionQBF n),
            n + 1 ≤ π.clauseSpace ∧ n ≤ π.totalSpace ∧ 2 ^ n ≤ π.length + 1)) ∧
      (∀ n : Nat, 1 ≤ n →
          (∃ π : ForallExpSpaceProof (qparityPCNF n),
            π.length ≤ 18 * n + 4 ∧ π.clauseSpace ≤ 18 * n + 4) ∧
          (∃ π : LDQResSpaceProof (qparityPCNF n),
            π.length ≤ 10 * n + 2 ∧ π.clauseSpace ≤ 10 * n + 2)) ∧
      (∀ (A k : Nat) (π : (n : Nat) → 1 ≤ n → QUResSpaceProof (qparityPCNF n)),
          ¬ (∀ n (hn : 1 ≤ n), (π n hn).length ≤ A * (n + 2) ^ k)))) ∧
    (∀ (k L m : Nat) (hk : 2 ≤ k) (hL : 1 ≤ L) (hm : 1 ≤ m),
      let G := csTradeoffDAG k L m hk hL hm
      let Φ := qPebXorPCNF G
      evalPCNF Φ = false ∧
      Φ.qprefix.head? = some (.univ, 2 * G.numVerts) ∧
      (∃ pi1 : QResSpaceProof Φ, pi1.length ≤ 26 * G.numVerts + 7) ∧
      (∃ pi2 : QResSpaceProof Φ, pi2.clauseSpace ≤ 35) ∧
      (∀ (π : QResSpaceProof Φ) (q : Nat),
        q * (2 * π.clauseSpace) < m → q * ((k - 2 * π.clauseSpace) * L - 1) < π.length) ∧
      (∀ (π : QUResSpaceProof Φ) (q : Nat),
        q * (2 * π.clauseSpace) < m → q * ((k - 2 * π.clauseSpace) * L - 1) < π.length) ∧
      (∀ (π : ForallExpSpaceProof Φ) (q : Nat),
        q * (2 * π.clauseSpace) < m → q * ((k - 2 * π.clauseSpace) * L - 1) < π.length) ∧
      (∀ (π : LDQResSpaceProof Φ) (q : Nat),
        q * (2 * π.clauseSpace) < m → q * ((k - 2 * π.clauseSpace) * L - 1) < π.length)) :=
  ⟨⟨qbf_space_calculi_hierarchy_separations.1,
    treeQRes_vs_qRes_pi2_pebbling_separation,
    qbf_space_calculi_hierarchy_separations.2.1,
    qbf_space_calculi_hierarchy_separations.2.2.1,
    qbf_space_calculi_hierarchy_separations.2.2.2⟩,
   qbf_pi2_size_space_tradeoff⟩

/-- **Grand Synthesis Atlas of QBF Proof Space Complexity (`qbf_proof_space_grand_atlas`):**
Unifies all four QBF proof-space pillars (`qbf_space_foundations_and_strahler_pillar`,
`qbf_existential_and_gated_transfer_pillar`, `qbf_semantic_capacity_and_essential_clause_pillar`,
`qbf_space_hierarchy_and_tradeoffs_pillar`) directly with:
- `resolution_space_time_width_grand_atlas` (Esteban–Torán propositional Strahler space, BW
  pebbling vs. width, `csTradeoffDAG` Resolution trade-offs, and quadratic `PHP_n` total space),
- `propositional_proof_space_grand_atlas` (`TreeFrege` logarithmic Strahler slot space,
  `≤ 5`-formula Frege/EF/AC⁰-Frege constant symbol space, and `MinimallyUnsat` `phpCNF` barrier),
- `qbf_semantic_vs_circuit_lb_grand_atlas` (BBH semantic `qbfCost` / `qbfTotalCost` capacity
  bounds, `Q-Res`/`QU-Res` vs. `AC⁰-Frege + ∀-red`, and the `equalityQBF`/`qparity`/`parityGadget`
  dichotomy), and
- `qrat_and_dqbf_proof_complexity_grand_atlas` (`QRAT`/`ExtQRAT` soundness & `P`-simulations,
  `BBCP` barrier, and Henkin `DQBF` `DQ-ForallExp+Res` vs. `DQ-Res` separation). -/
theorem qbf_proof_space_grand_atlas :
    -- I. Universal linear QBF clause space, Tree-Q-Res Strahler space, soundness & compilers
    (((∀ {Φ : PCNF}, evalPCNF Φ = false →
        ∃ π : QResSpaceProof Φ,
          π.clauseSpace ≤ numExistVars Φ.qprefix + 2 ∧ π.clauseSpace ≤ Φ.qprefix.length + 2) ∧
      (∀ {Φ : PCNF}, evalPCNF Φ = false →
        ∃ π : ForallExpSpaceProof Φ,
          π.clauseSpace ≤ numExistVars Φ.qprefix + 2 ∧ π.clauseSpace ≤ Φ.qprefix.length + 2)) ∧
     ((∀ (Φ : PCNF) (S : Nat),
        (∃ π : TreeQResProof Φ, π.strahlerSpace ≤ S) ↔
        (∃ π : TreeQResBBProof Φ, π.slotSpace ≤ S)) ∧
      (∀ {Φ : PCNF} (π : TreeQResProof Φ),
        π.toQResSpace.clauseSpace ≤ π.strahlerSpace + 1 ∧
        π.toQResSpace.clauseSpace ≤ Nat.log2 π.leaves + 2 ∧
        π.toQResSpace.length ≤ 3 * π.nodeSize) ∧
      (∀ {Φ : PCNF} (π : TreeQResProof Φ),
        ∃ π' : ForallExpSpaceProof Φ,
          π'.clauseSpace ≤ π.strahlerSpace + 1 ∧
          π'.clauseSpace ≤ Nat.log2 π.leaves + 2 ∧
          π'.length ≤ 2 * π.nodeSize)) ∧
     ((∀ {Φ : PCNF} (π : QResProof Φ),
        ∃ πs : QResSpaceProof Φ, πs.length = π.size ∧ πs.clauseSpace ≤ π.size) ∧
      (∀ {Φ : PCNF} (π : QUResProof Φ),
        ∃ πs : QUResSpaceProof Φ, πs.length = π.size ∧ πs.clauseSpace ≤ π.size) ∧
      (∀ {Φ : PCNF} (π : LDQResProof Φ),
        ∃ πs : LDQResSpaceProof Φ, πs.length = π.size ∧ πs.clauseSpace ≤ π.size))) ∧
    -- II. Existential (`embedExistentialCNF`) & genuine `Π₂` (`qGateCNF`) space transfer
    (((∀ {m : Nat} {cnf : CNF m} (π : ResConfigProof cnf),
        ∃ πq : QResSpaceProof (embedExistentialCNF cnf),
          πq.clauseSpace ≤ π.clauseSpace ∧ πq.totalSpace ≤ π.totalSpace ∧
          πq.varSpace ≤ π.varSpace ∧ πq.length ≤ π.length) ∧
      (∀ {m : Nat} {cnf : CNF m} (π : QResSpaceProof (embedExistentialCNF cnf)),
        ∃ πr : ResConfigProof cnf,
          πr.clauseSpace ≤ π.clauseSpace ∧ πr.totalSpace ≤ π.totalSpace ∧
          πr.varSpace ≤ π.varSpace ∧ πr.length ≤ π.length)) ∧
     ((∀ {m : Nat} (cnf : CNF m),
        (evalPCNF (qGateCNF cnf) = false ↔ cnf.Unsatisfiable) ∧
        (isUnivVar (qGateCNF cnf).qprefix m = true ∧
          (∀ c ∈ (qGateCNF cnf).matrix, ∃ l ∈ c, l.var = m))) ∧
      (∀ {m : Nat} {cnf : CNF m} (π : ResConfigProof cnf),
        ∃ πq : QResSpaceProof (qGateCNF cnf),
          πq.clauseSpace ≤ π.clauseSpace + 1 ∧ πq.length ≤ π.length + 2) ∧
      (∀ {m : Nat} {cnf : CNF m} (π : QResSpaceProof (qGateCNF cnf)),
        ∃ πr : ResConfigProof cnf,
          πr.clauseSpace ≤ π.clauseSpace ∧ πr.totalSpace ≤ π.totalSpace ∧
          πr.varSpace ≤ π.varSpace ∧ πr.length ≤ π.length) ∧
      (∀ {m : Nat} {cnf : CNF m} (π : LDQResSpaceProof (qGateCNF cnf)),
        ∃ πr : ResConfigProof cnf,
          πr.clauseSpace ≤ π.clauseSpace ∧ πr.totalSpace ≤ π.totalSpace ∧ πr.length ≤ π.length)) ∧
     (∀ n : Nat,
        (∀ π : QResSpaceProof (qPhpPCNF n), n ^ 2 / 4 ≤ π.totalSpace) ∧
        (∀ π : QUResSpaceProof (qPhpPCNF n), n ^ 2 / 4 ≤ π.totalSpace) ∧
        (∀ π : ForallExpSpaceProof (qPhpPCNF n), n ^ 2 / 4 ≤ π.totalSpace) ∧
        (∀ π : LDQResSpaceProof (qPhpPCNF n), n ^ 2 / 4 ≤ π.totalSpace))) ∧
    -- III. Semantic strategy-capacity & essential-clause lower bounds
    (((∀ {Φ : PCNF} {c : QClause}, evalPCNF (dropClausePCNF Φ c) = true →
        (∀ π : QResSpaceProof Φ,
          (qClauseSet c).card ≤ π.totalSpace ∧
          (c.map QLit.var).toFinset.card ≤ π.varSpace ∧ qClauseWidth c ≤ π.maxWidth) ∧
        (∀ π : QUResSpaceProof Φ,
          (qClauseSet c).card ≤ π.totalSpace ∧
          (c.map QLit.var).toFinset.card ≤ π.varSpace ∧ qClauseWidth c ≤ π.maxWidth) ∧
        (∀ π : LDQResSpaceProof Φ, (c.map QLit.var).toFinset.card ≤ π.totalSpace)) ∧
      (∀ (n : Nat) (π : ForallExpSpaceProof (equalityQBF n)), n + 1 ≤ π.clauseSpace) ∧
      (∀ (n : Nat) (π : ForallExpSpaceProof (completionQBF n)), n + 1 ≤ π.clauseSpace)) ∧
     ((∀ (n : Nat) (π : TreeQResProof (equalityQBF n)),
        n ≤ π.strahlerSpace ∧ 2 ^ (n - 1) ≤ π.leaves ∧ 2 ^ n ≤ 2 * π.nodeSize + 1) ∧
      (∀ (n : Nat) (π : TreeQResProof (completionQBF n)),
        n ≤ π.strahlerSpace ∧ 2 ^ (n - 1) ≤ π.leaves ∧ 2 ^ n ≤ 2 * π.nodeSize + 1) ∧
      (∀ (n : Nat) (π : TreeQResProof (kbkfPCNF n)),
        n + 1 ≤ π.toQResSpace.totalSpace ∧ n + 1 ≤ π.toQResSpace.varSpace ∧ 2 ^ n ≤ 3 * π.nodeSize) ∧
      (∀ (n : Nat) (π : TreeQResProof (qparityPCNF n)),
        n + 1 ≤ π.toQResSpace.totalSpace ∧ n + 1 ≤ π.toQResSpace.varSpace ∧
        n + 1 ≤ π.toQResSpace.maxWidth ∧
        (∀ {ℓ : Nat}, 1 ≤ n → 1 ≤ ℓ →
          16 * ((2 * ℓ) ^ 3 + 1) ^ 2 ≤ n + 1 → 3 ^ ℓ ≤ 4 * (2 * n + 6 * π.nodeSize + 2))))) ∧
    -- IV. Complete QBF space hierarchy separations & genuine `Π₂` size–space trade-offs
    (((∀ n : Nat,
        (∃ π : QResSpaceProof (completionQBF n), π.clauseSpace ≤ 8 ∧ π.length ≤ 8 * n + 1) ∧
        (∀ π : TreeQResProof (completionQBF n),
          n ≤ π.strahlerSpace ∧ 2 ^ (n - 1) ≤ π.leaves ∧ 2 ^ n ≤ 2 * π.nodeSize + 1)) ∧
      (∀ (h : Nat) (hh : 1 ≤ h),
        (∃ π : QResSpaceProof (qPebXorPCNF (treePebDAG h hh)),
          π.length ≤ 26 * (treePebDAG h hh).numVerts + 7) ∧
        (∀ π : TreeQResProof (qPebXorPCNF (treePebDAG h hh)),
          h / 2 ≤ π.toQResSpace.clauseSpace ∧ h / 2 ≤ π.strahlerSpace + 1)) ∧
      (∀ n : Nat,
        (∃ π : LDQResSpaceProof (equalityQBF n), π.length = 5 * n + 1 ∧ π.clauseSpace ≤ 5 * n + 1) ∧
        (∀ π : QResSpaceProof (equalityQBF n),
          n ≤ π.totalSpace ∧ n ≤ π.varSpace ∧ 2 ^ n ≤ π.length) ∧
        (∀ π : QUResSpaceProof (equalityQBF n),
          n ≤ π.totalSpace ∧ n ≤ π.varSpace ∧ 2 ^ n ≤ π.length) ∧
        (∀ π : ForallExpSpaceProof (equalityQBF n),
          n + 1 ≤ π.clauseSpace ∧ n ≤ π.totalSpace ∧ 2 ^ n ≤ π.length + 1)) ∧
      (∀ n : Nat,
        ((∃ π : QUResSpaceProof (kbkfPCNF n), π.length ≤ 13 * n + 5 ∧ π.clauseSpace ≤ 13 * n + 5) ∧
         (∃ π : LDQResSpaceProof (kbkfPCNF n), π.length ≤ 11 * n + 5 ∧ π.clauseSpace ≤ 11 * n + 5) ∧
         (∀ π : QResSpaceProof (kbkfPCNF n),
            n + 1 ≤ π.totalSpace ∧ n + 1 ≤ π.varSpace ∧ 2 ^ n ≤ π.length)) ∧
        ((∃ π : QUResSpaceProof (kbkflqPCNF n), π.length ≤ 17 * n + 7 ∧ π.clauseSpace ≤ 17 * n + 7) ∧
         (∀ π : LDQResSpaceProof (kbkflqPCNF n), 2 ^ n ≤ π.length))) ∧
      ((∀ n : Nat,
          (∃ π : QResSpaceProof (completionQBF n), π.clauseSpace ≤ 8 ∧ π.length ≤ 8 * n + 1) ∧
          (∀ π : ForallExpSpaceProof (completionQBF n),
            n + 1 ≤ π.clauseSpace ∧ n ≤ π.totalSpace ∧ 2 ^ n ≤ π.length + 1)) ∧
       (∀ n : Nat, 1 ≤ n →
          (∃ π : ForallExpSpaceProof (qparityPCNF n),
            π.length ≤ 18 * n + 4 ∧ π.clauseSpace ≤ 18 * n + 4) ∧
          (∃ π : LDQResSpaceProof (qparityPCNF n),
            π.length ≤ 10 * n + 2 ∧ π.clauseSpace ≤ 10 * n + 2)) ∧
       (∀ (A k : Nat) (π : (n : Nat) → 1 ≤ n → QUResSpaceProof (qparityPCNF n)),
          ¬ (∀ n (hn : 1 ≤ n), (π n hn).length ≤ A * (n + 2) ^ k)))) ∧
     (∀ (k L m : Nat) (hk : 2 ≤ k) (hL : 1 ≤ L) (hm : 1 ≤ m),
        let G := csTradeoffDAG k L m hk hL hm
        let Φ := qPebXorPCNF G
        evalPCNF Φ = false ∧
        Φ.qprefix.head? = some (.univ, 2 * G.numVerts) ∧
        (∃ pi1 : QResSpaceProof Φ, pi1.length ≤ 26 * G.numVerts + 7) ∧
        (∃ pi2 : QResSpaceProof Φ, pi2.clauseSpace ≤ 35) ∧
        (∀ (π : QResSpaceProof Φ) (q : Nat),
          q * (2 * π.clauseSpace) < m → q * ((k - 2 * π.clauseSpace) * L - 1) < π.length) ∧
        (∀ (π : QUResSpaceProof Φ) (q : Nat),
          q * (2 * π.clauseSpace) < m → q * ((k - 2 * π.clauseSpace) * L - 1) < π.length) ∧
        (∀ (π : ForallExpSpaceProof Φ) (q : Nat),
          q * (2 * π.clauseSpace) < m → q * ((k - 2 * π.clauseSpace) * L - 1) < π.length) ∧
        (∀ (π : LDQResSpaceProof Φ) (q : Nat),
          q * (2 * π.clauseSpace) < m → q * ((k - 2 * π.clauseSpace) * L - 1) < π.length))) ∧
    -- V. Companion Grand-Atlas Synthesis (Resolution Space–Time, Total Symbol Space, QBF Semantic/Frege, QRAT/DQBF)
    (((∀ {n : Nat} {cnf : CNF n} (p : TreeResProof cnf),
        ∃ π : ResConfigProof cnf,
          π.clauseSpace ≤ Nat.clog 2 (p.tree.size + 1) + 2 ∧ π.length ≤ 2 * p.tree.size) ∧
      (∀ (n : Nat) (π : ResConfigProof (phpCNF n)),
        n ^ 2 / 4 ≤ π.totalSpace ∧ (8 ≤ n → n ^ 2 / 64 ≤ π.totalSpace))) ∧
     ((∀ {φ : BForm} (π : TreeFregeProof φ),
        ∃ b : FregeBlackboardDeriv [] φ,
          b.formulaSpace ≤ b.slotFormulaSpace ∧
          b.slotFormulaSpace ≤ strahlerRank (treeFregeToBinTree π) + 1 ∧
          b.slotFormulaSpace ≤ Nat.log2 π.treeSize + 2 ∧
          b.stepTime ≤ 2 * π.treeSize) ∧
      (∀ n : Nat,
        MinimallyUnsat (phpCNF n) ∧
        (∀ π : FregeBlackboardDeriv ((phpCNF n).map clauseToBalBForm) .bot,
          n ≤ π.totalSymbolSpace ∧ (phpCNF n).length ≤ π.stepTime ∧ n + 1 ≤ π.stepTime))) ∧
     ((∀ (Φ : PCNF) (π : QResProof Φ), qbfCost Φ ≤ π.size) ∧
      (∀ (Φ : PCNF) (π : ForallExpResProof Φ), qbfCost Φ ≤ π.size ∧ qbfTotalCost Φ ≤ π.size) ∧
      (∀ n : Nat, 1 ≤ n → qbfCost (equalityQBF n) = 2 ^ n ∧ qbfTotalCost (equalityQBF n) = 2 ^ n)) ∧
     ((∀ {Φ : PCNF}, QRATProof Φ → evalPCNF Φ = false) ∧
      (∀ {Φ : PCNF}, ExtQRATProof Φ → evalPCNF Φ = false) ∧
      (∀ {n : Nat}, 1 ≤ n →
        Nonempty (DQForallExpResProof (nonLinearEqDQBF n)) ∧
        (DQResProof (nonLinearEqDQBF n) → False)))) := by
  have hp1 := qbf_space_foundations_and_strahler_pillar
  have hp2 := qbf_existential_and_gated_transfer_pillar
  have hp3 := qbf_semantic_capacity_and_essential_clause_pillar
  have hp4 := qbf_space_hierarchy_and_tradeoffs_pillar
  have hrs := resolution_space_time_width_grand_atlas
  have hts := propositional_proof_space_grand_atlas
  have hqs := qbf_semantic_vs_circuit_lb_grand_atlas
  have hqr := qrat_and_dqbf_proof_complexity_grand_atlas
  refine ⟨⟨hp1.1, hp1.2.1, hp1.2.2.2⟩,
    ⟨⟨hp2.1.1, hp2.1.2.1⟩,
     ⟨hp2.2.2.1.1, hp2.2.2.1.2.1, hp2.2.2.1.2.2.1, hp2.2.2.1.2.2.2.2.2⟩,
     hp2.2.2.2.2⟩,
    ⟨hp3.2.1, hp3.2.2.2⟩,
    hp4,
    ⟨⟨hrs.2.1, hrs.2.2.2.2.2.1⟩,
     ⟨hts.2.2.2.2.2.2.2.2.2.2.2.1, fun n => ⟨(hts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 n).1,
       (hts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 n).2.1⟩⟩,
     ⟨hqs.1.1, hqs.1.2.2.1, hqs.2.2.1.1⟩,
     ⟨hqr.1.2.1, hqr.1.2.2.2, fun hn => hqr.2.2.2.2.2.2.2.2.2.2.2.1 hn⟩⟩⟩

end PNP.QBFProofSpaceGrandAtlas
