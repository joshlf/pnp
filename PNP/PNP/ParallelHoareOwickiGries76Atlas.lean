/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.OG76ParallelWhileSemanticsCore
import PNP.OG76InterferenceFreedomCore
import PNP.OG76AuxVarAndCompletenessTheorem
import PNP.ComputablePeanoProof
import PNP.FiniteAutomata
import PNP.CKSAPTimeEqPSPACETheorem
import PNP.SelfReduciblePSPACE
import PNP.GrandBarrierSynthesis

/-!
# Axiomatic Proof Technique for Parallel Programs (Owicki & Gries 1976 Atlas)

This capstone atlas synthesizes the complete four-module formalization of Susan Owicki and
David Gries's 1976 landmark (*An axiomatic proof technique for parallel programs I*,
*Acta Informatica* **6**(4):319–340, 1976, `doi:10.1007/bf00268134`), together with five live
cross-module bridges across the repository's computability, automata, alternation,
self-reducibility, and barrier infrastructure:

1. **Shared-Memory Parallel `While` Language & Interleaving Semantics
   (`PNP.OG76ParallelWhileSemanticsCore`):**
   - Annotated parallel `While` commands (`AnnCmd`: `skip`, `assign`, `seq`, `ite`, `whileLoop`,
     `await b do body end`, `cobegin c₁ ‖ ... ‖ c_n coend`) over shared-memory stores (`State`).
   - Interleaving small-step operational semantics (`PStep`, `PStepStar`), proving **Await
     Atomicity** (`og76_await_atomicity`), unmodified-variable preservation
     (`pStep_preserves_unmodified`, `pStepStar_preserves_unmodified`), annotation independence
     (`pStepStar_sameSkeleton`), and a sound computable schedule interpreter
     (`execSchedule_sound`).
2. **Proof Outlines, Pairwise Interference-Freedom, Auxiliary Variables, & Soundness
   (`PNP.OG76InterferenceFreedomCore`):**
   - Sequential Hoare logic `SeqHoare` with soundness (`seqHoare_sound`) and Cook-style
     completeness (`seqHoare_complete`), annotated proof outlines `SeqOutline`, and the
     **Owicki–Gries Interference-Freedom Condition** (`InterfereFreeAtom`, `InterfereFree`,
     `PairwiseInterfereFree`).
   - Bidirectional auxiliary-variable erasure simulation (`ErasesAux`, `pStepStar_erasesAux_lift`,
     `pStepStar_erasesAux_project`, `partialCorrect_erasesAux_iff`).
   - **Flagship Theorem 1 (`og76_soundness`):** every derivable `OGProof P c Q` (including
     `cobegin`, `await`, and `auxVar`) implies `PartialCorrect P c Q` across ALL possible
     interleavings.
3. **Parallel Increment, Auxiliary-Variable Necessity, Sharpness, & Relative Completeness
   (`PNP.OG76AuxVarAndCompletenessTheorem`):**
   - **Flagship Theorem 2 (`og76_parInc_aux_prog_proof`, `og76_parInc_erased_proof`,
     `og76_parInc_erased_sound`):** full Owicki–Gries proof of `{x = 0} (⟨x := x + 1; y := 1⟩ ‖
     ⟨x := x + 1; z := 1⟩) {x = 2}` and Auxiliary-Variable Erasure yielding
     `{x = 0} (⟨x := x + 1⟩ ‖ ⟨x := x + 1⟩) {x = 2}`.
   - **Flagship Theorem 3A (`og76_non_interfere_free_unsound`):** omitting
     `PairwiseInterfereFree` derives the false triple `{x = 0} (x := 1 ‖ x := 2) {x = 1}`,
     refuted by a concrete interleaving reaching `x = 2`.
   - **Flagship Theorem 3B (`og76_parInc_impossible_without_auxVars`,
     `og76_parInc_impossible_any_upper_bound`,
     `og76_auxVar_necessity_and_sufficiency_separation`):** proves Owicki–Gries §4
     incompleteness without auxiliary variables (no `x`-only interference-free outline exists for
     `{x = 0} (⟨x := x + 1⟩ ‖ ⟨x := x + 1⟩) {x = 2}`, nor for any upper bound `x ≤ N`).
   - **Flagship Theorem 3C (`og76_relative_completeness_seq`,
     `og76_relative_completeness_atomic_cobegin`):** proves sequential Cook completeness and
     parallel relative completeness for arbitrary `n`-thread atomic `cobegin` programs via fresh
     program-counter auxiliary variables (`GhostPCReach`) and `OGProof.auxVar`.
   - **Producer/Flag Sync & Kernel-Checked Traces (`og76_prodCons_proof`,
     `og76_concrete_interleaving_traces`):** verified synchronization proof and `decide`-checked
     schedules for parallel increment, race refutation, and producer/flag handoff.
4. **Five Live Cross-Module Bridges:**
   - **Bridge 1 (`PNP.ComputablePeanoProof`):** pairs primitive-recursive Peano proof checking
     with Owicki–Gries unconditional soundness and interference-freedom soundness sharpness.
   - **Bridge 2 (`PNP.FiniteAutomata`):** compiles the finite set of complete two-thread
     interleaving schedules of `⟨x := x + 1⟩ ‖ ⟨x := x + 1⟩` into an explicit DFA via
     `PNP.FiniteAutomata.compile` / `decideWord` (`og76_parInc_schedule_dfa_iff`), proving
     exact equivalence between DFA acceptance and terminating `x = 2` executions alongside
     `await` atomicity and regular decidability.
   - **Bridge 3 (`PNP.CKSAPTimeEqPSPACETheorem`):** encodes the universal interleaving trees
     of parallel increment (`parIncUnivATM`) and the race counterexample (`raceUnivATM`) as
     explicit `PNP.CKSAlternatingTMCore.ATM` configuration graphs — exhibiting universal
     verification vs. dual existential counterexample reachability — and pairs them with
     Chandra–Kozen–Stockmeyer bounded alternation (`sigmaATM_eval`, `sigma_in_dspace`) and
     Owicki–Gries ghost-PC relative completeness (`og76_relative_completeness_seq`,
     `og76_relative_completeness_atomic_cobegin`).
   - **Bridge 4 (`PNP.SelfReduciblePSPACE`):** pairs local downward Bellman certification for
     `TQBF` (`passesQBFLocalTests_iff_correct`, `qbfWord_primrec`) with local thread outline
     preservation (`seqOutline_step_preservation`) and auxiliary-variable necessity/sufficiency
     separation (`og76_auxVar_necessity_and_sufficiency_separation`).
   - **Bridge 5 (`PNP.GrandBarrierSynthesis`):** unites all three Owicki–Gries Flagship
     Theorems and concrete `decide` witnesses with the repository's unconditional constructive
     separations (`unconditional_constructive_separations_choice_free`) and consistency-conditional
     four-barrier synthesis (`four_barrier_and_escape_route_synthesis`).

## Prior Art & Honest Scope Disclosure

- **Foundations & Existing Mechanizations:** Axiomatic verification of sequential programs was
  introduced by Hoare (1969), extended to shared-memory parallel programs with interference-freedom
  and auxiliary variables by Owicki and Gries (1976, `doi:10.1007/bf00268134`), and generalized to
  compositional Rely-Guarantee reasoning by Jones (1983). Notable prior mechanizations include
  Nieto's Isabelle/HOL `HOL-Hoare_Parallel`, Preoteasa's formalizations, and Coq and Lean
  Owicki–Gries libraries. The present four-module Lean 4 development provides a self-contained
  mechanization bridged into this repository's computability, automata, and complexity modules.
- **Scope Notes:**
  - Assertions are shallowly embedded (`State → Prop`) rather than first-order syntactic formulas,
    so relative completeness (`og76_relative_completeness_seq`,
    `og76_relative_completeness_atomic_cobegin`) is semantic (Cook-style expressiveness is built
    into `State → Prop`).
  - Parallel relative completeness is proved explicitly for arbitrary `n`-thread `cobegin`
    compositions of atomic `await b do body end` threads (covering single-step assignments and
    arbitrary atomic critical sections, including the parallel increment and producer/flag
    benchmarks); multi-step sequential control flow inside `cobegin` threads requires
    multi-valued program counters per control point (the same construction generalized from
    `{0, 1}` to finite control-location indices).
  - All theorems are kernel-checked purely from Lean's standard logical foundation
    (`[propext, Classical.choice, Quot.sound]`) with no custom postulates or unverified
    computational shortcuts.

## References

- S. Owicki and D. Gries, *An axiomatic proof technique for parallel programs I*,
  *Acta Informatica* **6**(4):319–340, 1976, `doi:10.1007/bf00268134`.
- C. A. R. Hoare, *An axiomatic basis for computer programming*, *Communications of the ACM*
  **12**(10):576–580, 1969.
- C. B. Jones, *Tentative steps toward a development method for interfering programs*,
  *ACM TOPLAS* **5**(4):596–619, 1983.
- L. P. Nieto, *Verification of parallel programs with the Owicki–Gries and rely-guarantee
  methods in Isabelle/HOL*, PhD thesis & Archive of Formal Proofs (`HOL-Hoare_Parallel`), 2002.
-/

set_option autoImplicit false

namespace PNP.ParallelHoareOwickiGries76Atlas

open PNP.OG76ParallelWhileSemanticsCore
open PNP.OG76InterferenceFreedomCore
open PNP.OG76AuxVarAndCompletenessTheorem
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open FFL.FirstOrder.Arithmetic.Bootstrapping.Arithmetic

/-- **Bridge 1 (`PNP.ComputablePeanoProof`):**
Pairs primitive-recursive proof checking in Peano arithmetic (`primrecRel_proof_peano`,
`primrecPred_badCode`) with unconditional Owicki–Gries soundness (`og76_soundness`) and the
sharpness witness proving that omitting pairwise interference-freedom destroys soundness
(`og76_non_interfere_free_unsound`). -/
theorem og76_bridge_peano_sound_parallel_proof_systems :
    (PrimrecRel (Proof (V := Nat) Peano) ∧
     PrimrecPred PNP.FiniteObstruction.badCode) ∧
    (∀ P c Q, OGProof P c Q → PartialCorrect P c Q) ∧
    (∃ P Q c, OGProofUnchecked P c Q ∧ ¬ PartialCorrect P c Q) :=
  ⟨⟨PNP.ComputablePeanoProof.primrecRel_proof_peano,
    PNP.ComputablePeanoProof.primrecPred_badCode⟩,
   fun _ _ _ h => og76_soundness h,
   og76_non_interfere_free_unsound⟩

/-- Binary encodings of the complete two-thread interleaving schedules of `⟨x := x + 1⟩ ‖
⟨x := x + 1⟩` (`false` = thread 0, `true` = thread 1). -/
def parIncScheduleWords : List (List Bool) :=
  [[false, true], [true, false]]

/-- Decodes a binary thread-selection word into a `StepChoice` schedule ending in a parallel
`cobegin` join step. -/
def decodeParIncSchedule (w : List Bool) : List StepChoice :=
  (w.map fun b => StepChoice.thread (if b then 1 else 0) .localStep) ++ [.localStep]

/-- Structural DFA-schedule equivalence: the compiled finite automaton
`PNP.FiniteAutomata.compile parIncScheduleWords` accepts a binary schedule `w` iff executing
`decodeParIncSchedule w` on `⟨x := x + 1⟩ ‖ ⟨x := x + 1⟩` from `zeroState` terminates at
`(.skip, x = 2)`. -/
theorem og76_parInc_schedule_dfa_iff (w : List Bool) :
    PNP.FiniteAutomata.decideWord parIncScheduleWords w = true ↔
      runParIncSummary (decodeParIncSchedule w) = some (true, 2) := by
  rw [PNP.FiniteAutomata.decideWord_iff]
  cases w with
  | nil => decide
  | cons b₁ t₁ =>
    cases t₁ with
    | nil => cases b₁ <;> decide
    | cons b₂ t₂ =>
      cases t₂ with
      | nil => cases b₁ <;> cases b₂ <;> decide
      | cons b₃ t₃ =>
        have hnotmem : (b₁ :: b₂ :: b₃ :: t₃) ∉ parIncScheduleWords := by
          simp [parIncScheduleWords]
        have hnone : runParIncSummary (decodeParIncSchedule (b₁ :: b₂ :: b₃ :: t₃)) = none := by
          cases b₁ <;> cases b₂ <;> cases b₃ <;>
            simp [decodeParIncSchedule, runParIncSummary, execSchedule, execStep,
              parIncErasedCobegin, seqIncX, seqEvalFuel, BExpr.eval]
        simp [hnotmem, hnone]

/-- **Bridge 2 (`PNP.FiniteAutomata`):**
Compiles the complete interleaving schedule language of `⟨x := x + 1⟩ ‖ ⟨x := x + 1⟩` into a
regular DFA (`og76_parInc_schedule_dfa_iff`, `list_language_regular`,
`diagonal_language_regular`), and pairs it with `await` atomicity (`og76_await_atomicity`) and
verified `OGProof` derivations for parallel increment and producer/flag synchronization. -/
theorem og76_bridge_finite_automata_interleaving_traces :
    ((∀ w : List Bool,
        PNP.FiniteAutomata.decideWord parIncScheduleWords w = true ↔
          runParIncSummary (decodeParIncSchedule w) = some (true, 2)) ∧
     Language.IsRegular ({ w | w ∈ parIncScheduleWords } : Language Bool) ∧
     (∀ (run : PNP.FiniteDiagonal.Runs) (p : Nat),
        Language.IsRegular ({ input | PNP.FiniteDiagonal.language run p input = true } :
          Language Bool))) ∧
    ((∀ P b body σ σ' c', PStepStar (.await P b body, σ) (c', σ') →
        (c' = .await P b body ∧ σ' = σ) ∨
          (c' = .skip ∧ b.eval σ = true ∧ SeqEval body σ σ')) ∧
     OGProof assnXEq0 parIncErasedCobegin assnXEq2 ∧
     OGProof (fun σ => σ varFlag = 0) prodConsCmd consPost) :=
  ⟨⟨og76_parInc_schedule_dfa_iff,
    PNP.FiniteAutomata.list_language_regular parIncScheduleWords,
    PNP.FiniteAutomata.diagonal_language_regular⟩,
   ⟨fun _ _ _ _ _ _ h => og76_await_atomicity h,
    og76_parInc_erased_proof,
    og76_prodCons_proof⟩⟩

/-- Universal alternating configuration graph modeling all interleavings of
`⟨x := x + 1⟩ ‖ ⟨x := x + 1⟩`: configurations `(done₁, done₂, x)` branch universally over
pending threads and accept iff `x = 2` upon termination. -/
def parIncUnivATM : PNP.CKSAlternatingTMCore.ATM (Bool × Bool × Val) where
  mode := fun (d₁, d₂, x) =>
    if d₁ && d₂ then (if x = 2 then .acc else .rej) else .univ
  next := fun (d₁, d₂, x) =>
    (if d₁ then [] else [(true, d₂, x + 1)]) ++
    (if d₂ then [] else [(d₁, true, x + 1)])

/-- Universal alternating configuration graph modeling all interleavings of the race
`x := 1 ‖ x := 2` checked against postcondition `x = 1`: rejects universally because one
interleaving ends in `x = 2`, while its dual `raceUnivATM.dual` accepts existentially. -/
def raceUnivATM : PNP.CKSAlternatingTMCore.ATM (Bool × Bool × Val) where
  mode := fun (d₁, d₂, x) =>
    if d₁ && d₂ then (if x = 1 then .acc else .rej) else .univ
  next := fun (d₁, d₂, _) =>
    (if d₁ then [] else [(true, d₂, 1)]) ++
    (if d₂ then [] else [(d₁, true, 2)])

/-- Exact alternating-tree verification vs. dual counterexample reachability for parallel
increment and the non-interference-free race (`decide`). -/
theorem og76_parInc_race_atm_duality :
    parIncUnivATM.eval 2 (false, false, 0) = true ∧
    raceUnivATM.eval 2 (false, false, 0) = false ∧
    raceUnivATM.dual.eval 2 (false, false, 0) = true := by
  decide

/-- **Bridge 3 (`PNP.CKSAPTimeEqPSPACETheorem`):**
Connects universal alternating-tree interleaving verification (`parIncUnivATM`, `raceUnivATM`,
`og76_parInc_race_atm_duality`) with Chandra–Kozen–Stockmeyer bounded alternation
(`sigmaATM_eval`, `sigma_in_dspace`) and Owicki–Gries relative completeness for sequential
commands (`og76_relative_completeness_seq`) and `n`-thread atomic `cobegin` programs
(`og76_relative_completeness_atomic_cobegin`). -/
theorem og76_bridge_cks_alternation_and_completeness :
    ((parIncUnivATM.eval 2 (false, false, 0) = true ∧
      raceUnivATM.eval 2 (false, false, 0) = false ∧
      raceUnivATM.dual.eval 2 (false, false, 0) = true) ∧
     (∀ (m : Nat) (V : List (List Bool) → Bool) (k : Nat) (ex : Bool),
        PNP.CKSAlternatingTimeVsSpaceCore.dfsEval
          (PNP.CKSAPTimeEqPSPACETheorem.sigmaATM m V) ⟨k, ex, [], []⟩ (k * (m + 1)) [] = true ↔
          PNP.CKSAPTimeEqPSPACETheorem.QPred m V k ex []) ∧
     (∀ (m : Nat) (V : List (List Bool) → Bool) (k : Nat) (ex : Bool)
        (ys : List (List Bool)),
        (PNP.CKSAPTimeEqPSPACETheorem.sigmaATM m V).eval (k * (m + 1)) ⟨k, ex, ys, []⟩ = true ↔
          PNP.CKSAPTimeEqPSPACETheorem.QPred m V k ex ys)) ∧
    ((∀ P Q c, IsSequential c → PartialCorrect P c Q → OGProof P c Q) ∧
     (∀ specs pcs P Q, FreshPCVars specs pcs → AssnIndepSet P pcs → AssnIndepSet Q pcs →
        PartialCorrect P (rawCobegin specs) Q → OGProof P (rawCobegin specs) Q)) :=
  ⟨⟨og76_parInc_race_atm_duality,
    fun m V k ex => (PNP.CKSAPTimeEqPSPACETheorem.sigma_in_dspace m V k ex).1,
    PNP.CKSAPTimeEqPSPACETheorem.sigmaATM_eval⟩,
   ⟨fun _ _ _ hseq hv => og76_relative_completeness_seq hseq hv,
    fun _ _ _ _ hf hP hQ hv => og76_relative_completeness_atomic_cobegin hf hP hQ hv⟩⟩

/-- **Bridge 4 (`PNP.SelfReduciblePSPACE`):**
Pairs local downward Bellman certification for `TQBF` (`passesQBFLocalTests_iff_correct`,
`qbfWord_primrec`) with Owicki–Gries local step preservation (`seqOutline_step_preservation`),
bidirectional auxiliary-variable semantic equivalence (`partialCorrect_erasesAux_iff`), and the
auxiliary-variable necessity/sufficiency separation
(`og76_auxVar_necessity_and_sufficiency_separation`,
`og76_parInc_impossible_any_upper_bound`). -/
theorem og76_bridge_self_reducible_local_invariants :
    ((∀ run : PNP.SelfReduciblePSPACE.BoundedQBFCandidate,
        (∀ qs f, PNP.SelfReduciblePSPACE.qbfLocalTest run qs f = true) ↔
          (∀ qs f, run qs f = some (PNP.SelfReduciblePSPACE.evalQBF qs f))) ∧
     Primrec PNP.SelfReduciblePSPACE.qbfWord) ∧
    ((∀ c c' Q σ σ', SeqOutline c Q → entryPre c Q σ → PStep (c, σ) (c', σ') →
        SeqOutline c' Q ∧ entryPre c' Q σ' ∧
        (∀ R : Assn, (∀ a ∈ actionsOf c, InterfereFreeAtom a R) → R σ → R σ')) ∧
     (∀ P Q A c c', ErasesAux A c c' → AssnIndepSet P A → AssnIndepSet Q A →
        (PartialCorrect P c Q ↔ PartialCorrect P c' Q)) ∧
     (∀ N : Nat, ¬ ∃ P₁ Q₁ P₂ Q₂ : Assn,
        aEntails assnXEq0 (aAnd P₁ P₂) ∧
        SeqOutline (.await P₁ .btrue seqIncX) Q₁ ∧
        SeqOutline (.await P₂ .btrue seqIncX) Q₂ ∧
        InterfereFree (.await P₁ .btrue seqIncX, Q₁) (.await P₂ .btrue seqIncX, Q₂) ∧
        InterfereFree (.await P₂ .btrue seqIncX, Q₂) (.await P₁ .btrue seqIncX, Q₁) ∧
        aEntails (aAnd Q₁ Q₂) (fun σ => σ varX ≤ N))) :=
  ⟨⟨PNP.SelfReduciblePSPACE.passesQBFLocalTests_iff_correct,
    PNP.SelfReduciblePSPACE.qbfWord_primrec⟩,
   ⟨fun _ _ _ _ _ ho hp hs => seqOutline_step_preservation ho hp hs,
    fun _ _ _ _ _ he hP hQ => partialCorrect_erasesAux_iff he hP hQ,
    og76_parInc_impossible_any_upper_bound⟩⟩

/-- **Bridge 5a (Unconditional Grand Atlas — `PNP.GrandBarrierSynthesis`):**
Unites all three Owicki–Gries (1976) Flagship Theorems (unconditional interleaving soundness,
verified parallel increment with auxiliary-variable erasure, interference-freedom unsoundness
sharpness, incompleteness without auxiliary variables, and ghost-PC relative completeness) plus
concrete `decide` witnesses with the repository's unconditional constructive complexity
separations (`unconditional_constructive_separations_choice_free`). -/
theorem parallelHoare_owickiGries76_grand_atlas :
    -- 1. Flagship Theorem 1: Unconditional Owicki–Gries soundness & await atomicity
    ((∀ P c Q, OGProof P c Q → PartialCorrect P c Q) ∧
     (∀ P b body σ σ' c', PStepStar (.await P b body, σ) (c', σ') →
        (c' = .await P b body ∧ σ' = σ) ∨
          (c' = .skip ∧ b.eval σ = true ∧ SeqEval body σ σ'))) ∧
    -- 2. Flagship Theorem 2: Verified parallel increment with aux vars & erasure + producer/flag
    (OGProof assnParIncInit parIncAuxCobegin assnXEq2 ∧
     OGProof assnXEq0 parIncErasedCobegin assnXEq2 ∧
     PartialCorrect assnXEq0 parIncErasedCobegin assnXEq2 ∧
     OGProof (fun σ => σ varFlag = 0) prodConsCmd consPost) ∧
    -- 3. Flagship Theorem 3: Interference-freedom & aux-var necessity + relative completeness
    ((∃ P Q c, OGProofUnchecked P c Q ∧ ¬ PartialCorrect P c Q) ∧
     (¬ ∃ (P₁ Q₁ P₂ Q₂ : Assn),
        OnlyDependsOn varX P₁ ∧ OnlyDependsOn varX Q₁ ∧
        OnlyDependsOn varX P₂ ∧ OnlyDependsOn varX Q₂ ∧
        aEntails assnXEq0 (aAnd P₁ P₂) ∧
        SeqOutline (.await P₁ .btrue seqIncX) Q₁ ∧
        SeqOutline (.await P₂ .btrue seqIncX) Q₂ ∧
        InterfereFree (.await P₁ .btrue seqIncX, Q₁) (.await P₂ .btrue seqIncX, Q₂) ∧
        InterfereFree (.await P₂ .btrue seqIncX, Q₂) (.await P₁ .btrue seqIncX, Q₁) ∧
        aEntails (aAnd Q₁ Q₂) assnXEq2) ∧
     (∀ specs pcs P Q, FreshPCVars specs pcs → AssnIndepSet P pcs → AssnIndepSet Q pcs →
        PartialCorrect P (rawCobegin specs) Q → OGProof P (rawCobegin specs) Q)) ∧
    -- 4. Kernel-checked executable interleaving traces
    (runParIncSummary [.thread 0 .localStep, .thread 1 .localStep, .localStep] = some (true, 2) ∧
     runParIncSummary [.thread 1 .localStep, .thread 0 .localStep, .localStep] = some (true, 2) ∧
     runRaceSummary [.thread 0 .localStep, .thread 1 .localStep, .localStep] = some (true, 2) ∧
     runProdConsSummary [.thread 0 .localStep, .thread 1 .localStep, .localStep] =
       some (true, 1, 42, 42)) ∧
    -- 5. Live GrandBarrierSynthesis unconditional constructive separation core
    (¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang ∧
     ∀ {n : Nat} (f : PNP.FiniteSearch.Formula n),
       PNP.WhiteBoxTableauDiagonal.satActiveVars f = PNP.FiniteSearch.sat f) :=
  ⟨⟨fun _ _ _ h => og76_soundness h,
    fun _ _ _ _ _ _ h => og76_await_atomicity h⟩,
   ⟨og76_parInc_aux_cobegin_proof,
    og76_parInc_erased_proof,
    og76_parInc_erased_sound,
    og76_prodCons_proof⟩,
   ⟨og76_non_interfere_free_unsound,
    og76_parInc_impossible_without_auxVars,
    fun _ _ _ _ hf hP hQ hv => og76_relative_completeness_atomic_cobegin hf hP hQ hv⟩,
   ⟨og76_concrete_interleaving_traces.1,
    og76_concrete_interleaving_traces.2.1,
    og76_concrete_interleaving_traces.2.2.1,
    og76_concrete_interleaving_traces.2.2.2.2.2⟩,
   ⟨PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free.2.1,
    PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free.1⟩⟩

/-- **Bridge 5b (Consistency-Conditional Barrier Pairing — `PNP.GrandBarrierSynthesis`):**
Pairs Owicki–Gries soundness and ghost-PC relative completeness with the repository's
consistency-conditional four-barrier synthesis under `[Entailment.Consistent Peano]`. -/
theorem parallelHoare_owickiGries76_with_barriers [Entailment.Consistent Peano] :
    (∀ P c Q, OGProof P c Q → PartialCorrect P c Q) ∧
    (¬ PNP.OracleCounterexample.RelativizedQ1 ∧
     ¬ PNP.OracleCounterexample.RelativizedQ2 ∧
     ¬ PNP.OracleCounterexample.RelativizedQ3 ∧
     ¬ PNP.OracleCounterexample.RelativizedQ4) := by
  have hbar := PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  exact ⟨fun _ _ _ h => og76_soundness h,
         ⟨hbar.1.1.2.1, hbar.1.1.2.2.1, hbar.1.1.2.2.2.1, hbar.1.1.2.2.2.2.1⟩⟩

end PNP.ParallelHoareOwickiGries76Atlas
