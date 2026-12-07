/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Gold67InductiveInferenceCore
import PNP.Gold67SuperfiniteAndInformantCore
import PNP.Gold67TellTaleAndFiniteThicknessTheorem
import PNP.FiniteAutomata
import PNP.ComputablePeanoProof
import PNP.CKSAPTimeEqPSPACETheorem
import PNP.SelfReduciblePSPACE
import PNP.GrandBarrierSynthesis

/-!
# Gold (1967) Language Identification in the Limit Atlas (`PNP.LimitLearningGold67Atlas`)

Unified capstone atlas synthesizing the formalization of E. Mark Gold, *"Language identification in
the limit"*, *Information and Control* 10(5):447–474 (May 1967),
`doi:10.1016/s0019-9958(67)91165-5`, together with the Blum–Blum locking-sequence lemma and
Angluin's (1980) tell-tale and finite-thickness characterizations, and bridging them to five live
modules in `PNP`:

1. **`PNP.FiniteAutomata` (`gold67_finiteAutomata_reg_not_txtex`,
   `gold67_finiteAutomata_reg_in_infex`, `gold67_finiteAutomata_reg_sharp_separation`):**
   Connects `PNP.FiniteAutomata.compile`, `PNP.FiniteAutomata.decideWord`, and
   `PNP.FiniteAutomata.diagonal_language_regular` with `univBoolDFA` and `regDecFamily` to prove
   directly on the repository's live `DFA` compiler that `REG ∈ InfEx \ TxtEx`.
2. **`PNP.ComputablePeanoProof` (`gold67_computable_peano_proof_bridge`):**
   Instantiates Gold's computable identification-by-enumeration learner `enumInfLearner` on the
   primitive-recursive Peano proof relation `checkProofPeanoNat`, proving that the indexed family
   of single-formula Peano proof-code languages lies in `InfEx`, in contrast with superfinite
   positive-text non-identifiability.
3. **`PNP.CKSAPTimeEqPSPACETheorem` (`gold67_cks_pspace_vs_limit_learning_bridge`):**
   Contrasts bounded-space deterministic replay (`sigma_in_dspace`, using a fixed stack depth
   `k (m + 1)` per quantifier block) with unbounded-mind-change convergence in Gold's limit-learning
   model (`gold67_fin_unbounded_mind_changes` and `FinIdent ⊊ TxtEx ⊊ InfEx`).
4. **`PNP.SelfReduciblePSPACE` (`gold67_self_reducible_pspace_oracle_bridge`):**
   Builds an explicit indexed decidable family `qbfCollapsingFamily` of finite-oracle `TQBF`
   languages backed by `PNP.SelfReduciblePSPACE.finiteOracle_bstarQBF_collapsing` and
   `qbfSolver_decides`, proving `InfEx qbfCollapsingFamily.toLangFamily` alongside
   `no_uniform_qbf_collapsing_solver_unbounded_fuel` and Gold's text-versus-informant separation.
5. **`PNP.GrandBarrierSynthesis` (`gold67_grand_barrier_synthesis_atlas`,
   `gold67_four_barrier_corollary`):**
   Synthesizes the full inductive-inference hierarchy (`FinIdent ⊊ TxtEx ⊊ InfEx`), the live `REG`
   separation, and the repository's unconditional complexity-barrier panorama.

## Honest Scope & Attribution Notes
- **Arbitrary vs. Computable Learners:** Gold's (1967) superfinite non-identifiability theorem
  (`gold67_superfinite_not_txtex`) and the tell-tale necessity theorem (`gold67_telltale_necessary`)
  hold for *arbitrary* learners `List (Option α) → ℕ`, computable or not. Conversely, Gold's
  informant learner `enumInfLearner F` and the `FIN` bitmask learner `memorizeNatLearner` are fully
  computable (and kernel-checked via `by decide` in `PNP.Gold67TellTaleAndFiniteThicknessTheorem`).
- **Angluin (1980) Attribution:** The tell-tale condition and finite-thickness sufficiency are due
  to Dana Angluin (1980, *"Inductive inference of formal languages from positive data"*). Full
  equivalence for *computable* learners requires Angluin's effective tell-tale enumeration condition,
  which is outside the set-theoretic learner interface formalized here.
- **Prior Art:** Active query learning (e.g., membership/equivalence queries such as
  `cslib-frontier`'s `MembershipQuery.lean`) is distinct from Gold's passive limit-identification
  model formalized across these four modules.
-/

namespace PNP.LimitLearningGold67Atlas

open PNP.Gold67InductiveInferenceCore
open PNP.Gold67SuperfiniteAndInformantCore
open PNP.Gold67TellTaleAndFiniteThicknessTheorem
open PNP.CKSAlternatingTMCore PNP.CKSAlternatingTimeVsSpaceCore
open PNP.OracleTapeMachine PNP.CircuitClosureOracle PNP.CircuitClosureCollapse
open PNP.FiniteSearch (Formula)
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping

/-! ## Bridge 1: `PNP.FiniteAutomata` (`REG ∈ InfEx \ TxtEx` on the Live `DFA` Compiler) -/

/-- Every explicit finite bitstring list compiled by `PNP.FiniteAutomata.compile words` produces a
language contained in `regDecFamily.toLangFamily`, decided executably by
`PNP.FiniteAutomata.decideWord words`. -/
theorem gold67_finiteAutomata_compile_in_reg (words : List (List Bool)) :
    regDecFamily.toLangFamily.Contains (PNP.FiniteAutomata.compile words).accepts ∧
      ∀ w : List Bool, PNP.FiniteAutomata.decideWord words w = true ↔
        w ∈ (PNP.FiniteAutomata.compile words).accepts := by
  refine ⟨?_, fun w => (PNP.FiniteAutomata.decideWord_iff words w).trans
    (PNP.FiniteAutomata.compile_accepts words w).symm⟩
  have hreg : Language.IsRegular (PNP.FiniteAutomata.compile words).accepts :=
    ⟨PNP.FiniteAutomata.ListState words, inferInstance, PNP.FiniteAutomata.compile words, rfl⟩
  exact regDecFamily_contains_regular hreg

/-- Every finite diagonal language `{w | PNP.FiniteDiagonal.language run p w = true}` belongs to
`regDecFamily.toLangFamily`, via `PNP.FiniteAutomata.diagonal_language_regular`. -/
theorem gold67_finiteAutomata_diagonal_in_reg (run : PNP.FiniteDiagonal.Runs) (p : ℕ) :
    regDecFamily.toLangFamily.Contains
      ({w : List Bool | PNP.FiniteDiagonal.language run p w = true} : Language Bool) :=
  regDecFamily_contains_regular (PNP.FiniteAutomata.diagonal_language_regular run p)

/-- **`REG ∉ TxtEx` on the Live `PNP.FiniteAutomata` Compiler
(`gold67_finiteAutomata_reg_not_txtex`):**
Because `PNP.FiniteAutomata.compile` realizes every finite bitstring language as a `DFA` and
`univBoolDFA` realizes `Set.univ`, `regDecFamily.toLangFamily` is superfinite and cannot be
`TxtEx`-identified by any learner. -/
theorem gold67_finiteAutomata_reg_not_txtex :
    ¬ TxtEx regDecFamily.toLangFamily :=
  gold67_reg_not_txtex

/-- **`REG ∈ InfEx` on `regDecFamily` (`gold67_finiteAutomata_reg_in_infex`):**
Gold's computable identification-by-enumeration learner `enumInfLearner regDecFamily` identifies
every `DFA`-regular language in the limit from informants. -/
theorem gold67_finiteAutomata_reg_in_infex :
    InfEx regDecFamily.toLangFamily :=
  gold67_reg_in_infex

/-- **Bridge 1 Summary (`gold67_finiteAutomata_reg_sharp_separation`):**
Unifies `PNP.FiniteAutomata.compile`, `PNP.FiniteAutomata.diagonal_language_regular`, and
`univBoolDFA` with the unconditional `REG ∈ InfEx \ TxtEx` separation. -/
theorem gold67_finiteAutomata_reg_sharp_separation :
    (∀ words : List (List Bool),
      regDecFamily.toLangFamily.Contains (PNP.FiniteAutomata.compile words).accepts) ∧
    (∀ (run : PNP.FiniteDiagonal.Runs) (p : ℕ),
      regDecFamily.toLangFamily.Contains
        ({w : List Bool | PNP.FiniteDiagonal.language run p w = true} : Language Bool)) ∧
    regDecFamily.toLangFamily.Contains univBoolDFA.accepts ∧
    InfEx regDecFamily.toLangFamily ∧
    ¬ TxtEx regDecFamily.toLangFamily :=
  ⟨fun words => (gold67_finiteAutomata_compile_in_reg words).1,
   gold67_finiteAutomata_diagonal_in_reg,
   by rw [univBoolDFA_accepts]; exact regDecFamily_contains_regular univ_language_regular,
   gold67_finiteAutomata_reg_in_infex,
   gold67_finiteAutomata_reg_not_txtex⟩

/-! ## Bridge 2: `PNP.ComputablePeanoProof` (Primitive-Recursive Proof Families in `InfEx`) -/

/-- The indexed decidable family of Peano proof-code sets: index `φ` represents the set of valid
Peano proof codes `d` proving sentence code `φ`, decided by
`PNP.ComputablePeanoProof.checkProofPeanoNat`. -/
def peanoProofFamily : DecFamily ℕ :=
  fun φ d => PNP.ComputablePeanoProof.checkProofPeanoNat d φ

/-- Membership in `peanoProofFamily.toLangFamily φ` matches `Proof Peano d φ` exactly. -/
theorem peanoProofFamily_mem_iff (φ d : ℕ) :
    d ∈ peanoProofFamily.toLangFamily φ ↔ Proof Peano d φ :=
  PNP.ComputablePeanoProof.checkProofPeanoNat_iff d φ

/-- **Bridge 2 (`gold67_computable_peano_proof_bridge`):**
The primitive-recursive Peano proof relation (`PNP.ComputablePeanoProof.primrecRel_proof_peano`)
yields an explicit decidable indexed family `peanoProofFamily` that is `InfEx`-identifiable via
Gold's computable `enumInfLearner`, whereas superfinite families (`finUnionUnivNat`) remain outside
`TxtEx` even for non-computable learners. -/
theorem gold67_computable_peano_proof_bridge :
    (∀ φ d : ℕ, d ∈ peanoProofFamily.toLangFamily φ ↔ Proof Peano d φ) ∧
    InfEx peanoProofFamily.toLangFamily ∧
    PrimrecRel (Proof (V := Nat) Peano) ∧
    PrimrecPred PNP.FiniteObstruction.badCode ∧
    ¬ TxtEx finUnionUnivNat.toLangFamily :=
  ⟨peanoProofFamily_mem_iff,
   gold67_indexed_decidable_infex peanoProofFamily,
   PNP.ComputablePeanoProof.primrecRel_proof_peano,
   PNP.ComputablePeanoProof.primrecPred_badCode,
   gold67_fin_union_univ_not_txtex⟩

/-! ## Bridge 3: `PNP.CKSAPTimeEqPSPACETheorem` (Bounded-Space Replay vs. Unbounded Mind Changes) -/

/-- **Bridge 3 (`gold67_cks_pspace_vs_limit_learning_bridge`):**
Contrasts finite-memory bounded-space decision in `PNP.CKSAPTimeEqPSPACETheorem` (where
`sigma_in_dspace` decides every `k`-block quantified predicate over `m`-bit blocks with stack depth
at most `k * (m + 1)`) against Gold's limit-learning paradigm, where even `FIN` requires unbounded
mind changes (`∀ k, ¬ MindChangeBounded k finFamilyNat.toLangFamily`) and `FIN ∪ {ℕ}` separates
`TxtEx` from `InfEx`. -/
theorem gold67_cks_pspace_vs_limit_learning_bridge :
    (∀ (m : ℕ) (V : List (List Bool) → Bool) (k : ℕ) (ex : Bool),
      (dfsEval (PNP.CKSAPTimeEqPSPACETheorem.sigmaATM m V)
          ⟨k, ex, [], []⟩ (k * (m + 1)) [] = true ↔
        PNP.CKSAPTimeEqPSPACETheorem.QPred m V k ex []) ∧
      ∀ t' q, Calls (PNP.CKSAPTimeEqPSPACETheorem.sigmaATM m V)
          ⟨k, ex, [], []⟩ (k * (m + 1)) [] t' q →
        q.length ≤ k * (m + 1) ∧ ∀ i ∈ q, i < 2) ∧
    (TxtEx finFamilyNat.toLangFamily ∧
      ¬ FinIdent finFamilyNat.toLangFamily ∧
      ∀ k : ℕ, ¬ MindChangeBounded k finFamilyNat.toLangFamily) ∧
    (InfEx finUnionUnivNat.toLangFamily ∧ ¬ TxtEx finUnionUnivNat.toLangFamily) :=
  ⟨fun m V k ex => PNP.CKSAPTimeEqPSPACETheorem.sigma_in_dspace m V k ex,
   ⟨gold67_fin_in_txtex, gold67_fin_not_finIdent, gold67_fin_unbounded_mind_changes⟩,
   ⟨gold67_indexed_decidable_infex finUnionUnivNat, gold67_fin_union_univ_not_txtex⟩⟩

/-! ## Bridge 4: `PNP.SelfReduciblePSPACE` (Oracle Query Power & `QBF` Collapsing Families) -/

/-- Canonical `k`-element list of `true`-prefixed oracle query words `true :: 0^i` for `i < k`. -/
def shiftedUnitList (k : ℕ) : List (List Bool) :=
  (List.range k).map fun i => true :: List.replicate i false

/-- Every word in `shiftedUnitList k` begins with `true`. -/
theorem shiftedUnitList_prefixed (k : ℕ) :
    ∀ q ∈ shiftedUnitList k, ∃ z : List Bool, q = true :: z := by
  intro q hq
  rw [shiftedUnitList, List.mem_map] at hq
  rcases hq with ⟨i, _, rfl⟩
  exact ⟨List.replicate i false, rfl⟩

/-- Indexed decidable family of `OracleQBF.Sat` languages parameterized by the `true`-prefixed
finite oracle extensions `finiteOracle bstarQBF (shiftedUnitList k)`. -/
def qbfCollapsingFamily : DecFamily (List Bool) :=
  fun k x =>
    PNP.SelfReduciblePSPACE.qbfOracleSatBool
      (finiteOracle PNP.SelfReduciblePSPACE.bstarQBF (shiftedUnitList k)) x

/-- Every language in `qbfCollapsingFamily` matches `OracleQBF.Sat` over a `QBFCollapsingOracle`. -/
theorem qbfCollapsingFamily_spec (k : ℕ) :
    PNP.SelfReduciblePSPACE.QBFCollapsingOracle
      (finiteOracle PNP.SelfReduciblePSPACE.bstarQBF (shiftedUnitList k)) ∧
    ∀ x : List Bool, x ∈ qbfCollapsingFamily.toLangFamily k ↔
      PNP.SelfReduciblePSPACE.OracleQBF.Sat
        (finiteOracle PNP.SelfReduciblePSPACE.bstarQBF (shiftedUnitList k))
        x :=
  ⟨PNP.SelfReduciblePSPACE.finiteOracle_bstarQBF_collapsing
      (shiftedUnitList k) (shiftedUnitList_prefixed k),
   fun x => (PNP.SelfReduciblePSPACE.qbfSolver_decides
      (shiftedUnitList k) (shiftedUnitList_prefixed k) x).2⟩

/-- **Bridge 4 (`gold67_self_reducible_pspace_oracle_bridge`):**
Connects Gold's positive-vs.-two-sided information asymmetry (`TxtEx ⊊ InfEx`) with oracle query
power in `PNP.SelfReduciblePSPACE`:
1. Each finite-oracle `TQBF` family member in `qbfCollapsingFamily` is polynomial-time collapsing
   and the indexed family lies in `InfEx` via `enumInfLearner`,
2. Yet no single uniform oracle machine decides `OracleQBF.Sat A` across all `QBFCollapsingOracle A`
   even with unbounded per-input fuel (`no_uniform_qbf_collapsing_solver_unbounded_fuel`),
3. Paralleling Gold's strict separation between positive texts and full informants. -/
theorem gold67_self_reducible_pspace_oracle_bridge :
    (∀ k : ℕ,
      PNP.SelfReduciblePSPACE.QBFCollapsingOracle
        (finiteOracle PNP.SelfReduciblePSPACE.bstarQBF
          (shiftedUnitList k))) ∧
    InfEx qbfCollapsingFamily.toLangFamily ∧
    PNP.SelfReduciblePSPACE.QBFCollapsingOracle PNP.SelfReduciblePSPACE.bstarQBF ∧
    (¬ ∃ e : Nat,
      (∃ c₀ k₀ : Nat, ∀ x : List Bool, ∃ b : Bool,
        evalCode e PNP.SelfReduciblePSPACE.bstarQBF x
          (c₀ * (x.length + 1) ^ k₀) = some b ∧
        (b = true ↔
          PNP.SelfReduciblePSPACE.OracleQBF.Sat PNP.SelfReduciblePSPACE.bstarQBF x)) ∧
      (∀ A : List Bool → Bool, PNP.SelfReduciblePSPACE.QBFCollapsingOracle A →
        ∀ x : List Bool, ∃ t : Nat, ∃ b : Bool,
          evalCode e A x t = some b ∧
          (b = true ↔ PNP.SelfReduciblePSPACE.OracleQBF.Sat A x))) ∧
    (InfEx regDecFamily.toLangFamily ∧ ¬ TxtEx regDecFamily.toLangFamily) :=
  ⟨fun k => (qbfCollapsingFamily_spec k).1,
   gold67_indexed_decidable_infex qbfCollapsingFamily,
   PNP.SelfReduciblePSPACE.bstarQBF_collapsing,
   PNP.SelfReduciblePSPACE.no_uniform_qbf_collapsing_solver_unbounded_fuel,
   ⟨gold67_reg_in_infex, gold67_reg_not_txtex⟩⟩

/-! ## Bridge 5: `PNP.GrandBarrierSynthesis` (Grand Atlas Synthesis) -/

/-- **Bridge 5 — Grand Gold (1967) Limit-Learning & Barrier Atlas
(`gold67_grand_barrier_synthesis_atlas`):**
Synthesizes the complete inductive-inference hierarchy alongside the live `PNP.FiniteAutomata`
regular-language separation and the choice-free unconditional complexity separations of
`PNP.GrandBarrierSynthesis`:
1. Strict hierarchy `FinIdent ⊊ TxtEx ⊊ InfEx` witnessed by `FIN`, `FIN ∪ {ℕ}`, and `REG`;
2. Blum–Blum locking-sequence existence, Angluin tell-tale necessity on countable domains, and
   finite-thickness sufficiency (witnessed on infinite languages by `rayFamily`);
3. Unbounded mind changes for `FIN` (`∀ k, ¬ MindChangeBounded k finFamilyNat.toLangFamily`);
4. Live `PNP.FiniteAutomata` separation (`REG ∈ InfEx \ TxtEx`);
5. Choice-free unconditional circuit and uniform lower-bound separations from
   `PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free`. -/
theorem gold67_grand_barrier_synthesis_atlas :
    -- (1) Strict hierarchy `FinIdent ⊊ TxtEx ⊊ InfEx`:
    ((∀ (α : Type) (F : LangFamily α), FinIdent F → TxtEx F) ∧
      (∀ (α : Type) (F : LangFamily α), TxtEx F → InfEx F) ∧
      (TxtEx finFamilyNat.toLangFamily ∧ ¬ FinIdent finFamilyNat.toLangFamily) ∧
      (InfEx finUnionUnivNat.toLangFamily ∧ ¬ TxtEx finUnionUnivNat.toLangFamily)) ∧
    -- (2) Tell-tale necessity, finite-thickness sufficiency, and infinite-language `rayFamily`:
    ((∀ (α : Type) [Countable α] (F : LangFamily α), TxtEx F → ∀ i : ℕ, HasTellTale F (F i)) ∧
      (∀ (α : Type) (F : LangFamily α), HasFiniteThickness F → TxtEx F) ∧
      (HasFiniteThickness rayFamily.toLangFamily ∧ TxtEx rayFamily.toLangFamily)) ∧
    -- (3) Unbounded mind changes for `FIN`:
    (∀ k : ℕ, ¬ MindChangeBounded k finFamilyNat.toLangFamily) ∧
    -- (4) Live `PNP.FiniteAutomata` regular-language separation (`REG ∈ InfEx \ TxtEx`):
    ((∀ L : Language Bool, Language.IsRegular L ↔ regDecFamily.toLangFamily.Contains L) ∧
      InfEx regDecFamily.toLangFamily ∧ ¬ TxtEx regDecFamily.toLangFamily) ∧
    -- (5) Unconditional constructive complexity separations (`GrandBarrierSynthesis`):
    ((∀ {n : Nat} (f : Formula n),
        PNP.WhiteBoxTableauDiagonal.satActiveVars f = PNP.FiniteSearch.sat f) ∧
      ¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang) :=
  ⟨⟨fun _ _ h => gold67_finIdent_implies_txtex h,
    fun _ _ h => gold67_txtex_implies_infex h,
    ⟨gold67_fin_in_txtex, gold67_fin_not_finIdent⟩,
    ⟨gold67_indexed_decidable_infex finUnionUnivNat, gold67_fin_union_univ_not_txtex⟩⟩,
   ⟨fun _ _ _ h => gold67_telltale_necessary h,
    fun _ _ h => gold67_finite_thickness_implies_txtex h,
    ⟨rayFamily_hasFiniteThickness, rayFamily_txtex⟩⟩,
   gold67_fin_unbounded_mind_changes,
   ⟨regDecFamily_iff_isRegular, gold67_reg_in_infex, gold67_reg_not_txtex⟩,
   ⟨PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free.1,
    PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free.2.1⟩⟩

/-- **Consistency-Conditional Four-Barrier Corollary (`gold67_four_barrier_corollary`):**
Pairs Gold's strict `TxtEx ⊊ InfEx` separation with `PNP.GrandBarrierSynthesis`'s full four-barrier
synthesis (`Relativization`, `Natural Proofs`, `Indirect Diagonalization`, and `Williams CAPP` /
`Kt` polarity) under `[Entailment.Consistent Peano]`. -/
theorem gold67_four_barrier_corollary [Entailment.Consistent Peano] :
    (InfEx regDecFamily.toLangFamily ∧ ¬ TxtEx regDecFamily.toLangFamily) ∧
    (PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
      (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle) ∧
      ¬ PNP.OracleCounterexample.RelativizedQ1 ∧ ¬ PNP.OracleCounterexample.RelativizedQ2 ∧
      ¬ PNP.OracleCounterexample.RelativizedQ3 ∧ ¬ PNP.OracleCounterexample.RelativizedQ4) := by
  have hfb := PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  exact ⟨⟨gold67_reg_in_infex, gold67_reg_not_txtex⟩,
    ⟨hfb.1.1.1, hfb.1.1.2.1, hfb.1.1.2.2.1, hfb.1.1.2.2.2.1, hfb.1.1.2.2.2.2.1⟩⟩

end PNP.LimitLearningGold67Atlas
