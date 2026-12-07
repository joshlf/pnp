/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Cousot77GaloisLatticeCore
import PNP.Cousot77WideningAndTransferCore
import PNP.Cousot77IntervalAndSignAnalysisTheorem
import PNP.ComputablePeanoProof
import PNP.FiniteAutomata
import PNP.CKSAPTimeEqPSPACETheorem
import PNP.SelfReduciblePSPACE
import PNP.GrandBarrierSynthesis

/-!
# Abstract Interpretation & Fixpoint Approximation (Cousot & Cousot 1977 Atlas)

This capstone atlas synthesizes the complete four-module formalization of Patrick Cousot and
Radhia Cousot's POPL '77 landmark (*Abstract interpretation: a unified lattice model for static
analysis of programs by construction or approximation of fixpoints*, pp. 238–252,
`doi:10.1145/512950.512973`), together with five live cross-module bridges across the
repository's computability, automata, and complexity infrastructure:

1. **Galois-Connection Lattice Core (`PNP.Cousot77GaloisLatticeCore`):**
   - Soundness triangle (`SoundAbstraction`, `SoundAbstractionAlpha`, `SoundAbstractionConcrete`)
     and **Best Correct Abstract Transformer** `bestAbstractTransformer gc F` (`α ∘ F ∘ γ`),
     proving unique optimality (`cousot77_best_transformer_optimal`).
   - Non-relational environment lifting (`envGaloisConnection`) from value abstractions to state
     sets `Set (Var → V)` and abstract environments `Var → A`.
   - **Flagship Theorem 1 (Cousot–Cousot Sound Fixpoint Transfer & Completeness):**
     - `cousot77_lfp_soundness`: `α F.lfp ≤ Fa.lfp` and `F.lfp ≤ γ Fa.lfp`,
     - `cousot77_postfixpoint_soundness`: every abstract post-fixpoint `Fa a ≤ a` certifies
       `F.lfp ≤ γ a`,
     - `cousot77_lfp_completeness`: exact forward commutation `α ∘ F = Fa ∘ α` yields exact
       abstract fixpoints `α F.lfp = Fa.lfp`,
     - `acc_lfp_computable` and `computeLfpFuel_eq_lfp`: finite ascending chain height `H`
       makes `Fa.lfp = Fa^[H] ⊥` computable in at most `H` Kleene steps.
2. **Widening, Narrowing & Convergence (`PNP.Cousot77WideningAndTransferCore`):**
   - `Widening A` (upper-bound + chain stabilization), `Narrowing A` (sandwich + descending
     chain stabilization), potential-function criteria (`widenChain_stabilizes_of_potential`,
     `narrowChain_stabilizes_of_potential`), finite-height `joinWidening`/`meetNarrowing`,
     pointwise product liftings (`piWidening`, `piNarrowing`), delayed widening
     (`cousot77_delayed_widening_sound`), and computable fuel-bounded drivers
     (`computeWidenFuel_sound`, `computeNarrowSteps_sound`).
   - **Flagship Theorem 2 (Widening Sound Termination & Narrowing Precision Refinement):**
     - `cousot77_widening_sound_termination`: widened Kleene iteration terminates in finitely
       many steps at a sound post-fixpoint `w*` (`F.lfp ≤ γ w*`) even on infinite-height
       complete lattices.
     - `cousot77_narrowing_sound_refinement` & `cousot77_widen_then_narrow_sound`: finite
       narrowing from `w*` monotonically sharpens precision (`u_{k+1} ≤ u_k ≤ w*`) while
       preserving soundness (`F.lfp ≤ γ u_k`) at every step.
3. **Verified Sign & Interval Analyzers and Sharpness
   (`PNP.Cousot77IntervalAndSignAnalysisTheorem`):**
   - Concrete imperative `While` language (`AExpr`, `BExpr`, `Stmt`), big-step operational
     semantics (`BigStep`), and monotone collecting semantics (`collectStmt`,
     `bigStep_mem_collectStmt`).
   - **Sign Domain (`SignDom`):** 7-element complete lattice of exact height `3`
     (`signDom_finiteHeight`), exact Galois insertion `αSign ⊣ γSign`, sound arithmetic
     (`signAdd`, `signSub`, `signMul`), guard filtering (`signFilter`), and computable
     `≤ 3 · |Var|`-step fixpoint analyzer (`analyzeSign`, `analyzeSign_sound`).
   - **Integer Interval Domain (`IntervalDom`):** infinite-height complete lattice
     (`intervalDom_infinite_height`), exact Galois insertion `αInt ⊣ γInt`, sound arithmetic
     (`intAdd`, `intSub`, `intMul`), guard narrowing (`intFilter`), Cousot–Cousot standard
     interval widening `intWidening` (`∇_int`, potential `≤ 3`, stabilizing in `≤ 2` non-bottom
     steps per variable), interval narrowing `intNarrowing` (`Δ_int`), and sound loop/program
     analyzers (`solveIntervalLoop_sound`, `analyzeInterval_zero_narrow_sound`).
   - **Flagship Theorem 3 (Sharpness & Kernel-Checked Witnesses):**
     - `cousot77_sign_precision_loss`: non-relational precision loss on `x - x` in both
       `SignDom` (`pos -♯ pos = ⊤` vs. `{0}`) and `IntervalDom` (`[0, 10] -♯ [0, 10] = [-10, 10]`
       vs. `{0}`), separating soundness from exact completeness (`¬ ExactForwardComplete`).
     - `cousot77_interval_needs_widening`: bounded loop `x := 0; while x < 10 do x := x + 1`
       takes `11` unwidened Kleene steps, whereas `∇_int` stabilizes in `2` steps at `[0, +∞)`,
       `Δ_int` recovers exact `[0, 10]` in `1` step (proving `σ' () = 10` on every concrete
       `BigStep` execution), and unbounded `while true do x := x + 1` never stabilizes without
       widening yet stabilizes in `2` steps with `∇_int` — verified by `decide`.
4. **Five Live Cross-Module Bridges:**
   - **Bridge 1 (`PNP.ComputablePeanoProof`):** Pairs primitive-recursive Peano proof-checking
     (`primrecRel_proof_peano`, `primrecPred_badCode`) with Galois-connection sound
     over-approximation and relational precision loss (`cousot77_sign_precision_loss`), framing
     how decidability boundaries motivate sound abstract interpretation.
   - **Bridge 2 (`PNP.FiniteAutomata`):** Pairs finite-state regular decidability
     (`list_language_regular`, `decideWord_iff`, `diagonal_language_regular`) with finite-height
     ACC fixpoint computability (`acc_lfp_computable`, `signEnv_finiteHeight`, `analyzeSign_sound`)
     in contrast to infinite-height `IntervalDom`.
   - **Bridge 3 (`PNP.CKSAPTimeEqPSPACETheorem`):** Pairs alternating time/space simulation
     (`pspace_subset_npspace`, `aptime_compl`, `sigma_in_dspace`) with finite-step widening
     convergence and narrowing precision recovery (`cousot77_widen_then_narrow_sound`,
     `cousot77_interval_needs_widening`).
   - **Bridge 4 (`PNP.SelfReduciblePSPACE`):** Pairs local downward self-testing certification
     for `TQBF` (`passesQBFLocalTests_iff_correct`, `decodeQBF_sound`, `qbfWord_primrec`) with
     local post-fixpoint soundness certification (`cousot77_postfixpoint_soundness`,
     `solveIntervalLoop_sound`) and exact completeness (`cousot77_lfp_completeness`).
   - **Bridge 5 (`PNP.GrandBarrierSynthesis`):** Unites the full Cousot–Cousot 1977 theory and
     verified analyzers with the repository's unconditional constructive complexity separations
     (`unconditional_constructive_separations_choice_free`) and consistency-conditional barrier
     synthesis (`four_barrier_and_escape_route_synthesis`).

## Prior Art & Honest Scope Disclosure

- **Foundations & Existing Mechanizations:** Abstract interpretation via Galois connections,
  fixpoint transfer, widening, and narrowing was founded by Patrick Cousot and Radhia Cousot
  (POPL '77, POPL '79, PLILP '92). Landmark prior mechanizations of abstract interpretation in
  interactive theorem provers include David Cachera and David Pichardie's Coq formalization of
  certified abstract interpreters (and later Verasco in CompCert), Tobias Nipkow's Isabelle/HOL
  `HOL-IMP` `Abs_Int` development (verifying Sign and Interval analyzers with widening and
  narrowing over `IMP`), and Mathlib's order-theoretic foundations (`GaloisConnection`,
  `GaloisInsertion`, `CompleteLattice`, `OrderHom.lfp`, `OrderHom.gfp`, and
  `Int.exists_least_of_bdd`). The present four-module development builds cleanly on Mathlib's
  `CompleteLattice`, `GaloisConnection`, and `OrderHom.lfp` to provide a self-contained Lean 4
  formalization integrated with this repository's automata, computability, and complexity
  modules.
- **Scope Notes:**
  - All lattice binary operations (`⊔`, `⊓`, `⊥`, `⊤`), widening (`intWiden`), narrowing
    (`intNarrow`), abstract arithmetic, guard filters, and the Sign/Interval analyzers
    (`analyzeSignFun`, `solveIntervalLoop`, `analyzeInterval`) are fully kernel-computable and
    exercised by `decide`; only arbitrary-set `αSign`, `αInt`, `sSup`, and `sInf` (which
    quantify over arbitrary `Set ℤ` / `Set A`) use classical logic (`Classical.choice`).
  - `analyzeInterval_zero_narrow_sound` proves soundness of the computable widening analyzer
    for arbitrary (including arbitrarily nested) `While` loops; `solveIntervalLoop_sound` and
    `cousot77_narrowing_sound_refinement` prove soundness of widening followed by arbitrary
    finite narrowing steps for any monotone abstract loop body (such as all loop-free /
    sign-or-interval monotone bodies, demonstrated end-to-end on `progBoundedLoop`).

## References

- P. Cousot and R. Cousot, *Abstract interpretation: a unified lattice model for static
  analysis of programs by construction or approximation of fixpoints*, POPL '77, pp. 238–252,
  1977, `doi:10.1145/512950.512973`.
- P. Cousot and R. Cousot, *Systematic design of program analysis frameworks*, POPL '79,
  pp. 269–282, 1979.
- D. Cachera and D. Pichardie, *A certified denotational abstract interpreter*, ITP 2010,
  LNCS 6172, pp. 9–24, 2010.
- T. Nipkow and G. Klein, *Concrete Semantics: With Isabelle/HOL* (`HOL-IMP` `Abs_Int`),
  Springer, 2014.
-/

namespace PNP.AbstractInterpretationCousot77Atlas

open PNP.Cousot77GaloisLatticeCore
open PNP.Cousot77WideningAndTransferCore
open PNP.Cousot77IntervalAndSignAnalysisTheorem
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open FFL.FirstOrder.Arithmetic.Bootstrapping.Arithmetic

/-- **Bridge 1 (`PNP.ComputablePeanoProof`):**
Connects primitive-recursive proof checking in Peano arithmetic (`primrecRel_proof_peano`,
`primrecPred_badCode`) with Galois-connection fixpoint soundness, best-transformer optimality,
and relational precision loss (`cousot77_sign_precision_loss`), illustrating why effective
static analyzers over-approximate undecidable semantic collecting fixpoints via sound Galois
abstractions rather than demanding exactness. -/
theorem cousot77_bridge_peano_sound_approximation :
    (PrimrecRel (Proof (V := Nat) Peano) ∧
     PrimrecPred PNP.FiniteObstruction.badCode) ∧
    (∀ {C A : Type} [CompleteLattice C] [CompleteLattice A]
      {α : C → A} {γ : A → C} (gc : GaloisConnection α γ) (F : C →o C),
      IsLeast { Fa : A →o A | SoundAbstraction γ F Fa } (bestAbstractTransformer gc F) ∧
      ∀ Fa : A →o A, SoundAbstraction γ F Fa → α F.lfp ≤ Fa.lfp ∧ F.lfp ≤ γ Fa.lfp) ∧
    (¬ ExactForwardComplete (αEnv (Var := XVar) αSign)
        (collectAssign () exprXSubX) (signAssign () exprXSubX) ∧
     ¬ ExactForwardComplete (αEnv (Var := XVar) αInt)
        (collectAssign () exprXSubX) (intAssign () exprXSubX)) := by
  refine ⟨⟨PNP.ComputablePeanoProof.primrecRel_proof_peano,
           PNP.ComputablePeanoProof.primrecPred_badCode⟩,
          fun gc F => ⟨(cousot77_best_transformer_optimal gc F).2,
                       fun _ h => cousot77_lfp_soundness gc h⟩,
          ⟨cousot77_sign_precision_loss.2.2.1, cousot77_sign_precision_loss.2.2.2⟩⟩

/-- **Bridge 2 (`PNP.FiniteAutomata`):**
Connects finite-state regular language compilation and diagonal DFA decidability
(`list_language_regular`, `decideWord_iff`, `diagonal_language_regular`) with finite-height
ACC abstract fixpoint computation (`acc_lfp_computable`, `signDom_finiteHeight`,
`analyzeSign_sound`, `cousot77_sign_analyzer_concrete_witness`) and contrasts finite-height
`SignDom` against infinite-height `IntervalDom` (`intervalDom_infinite_height`). -/
theorem cousot77_bridge_finite_automata_acc :
    ((∀ {α : Type} [DecidableEq α] (words : List (List α)),
        Language.IsRegular ({ input | input ∈ words } : Language α) ∧
        ∀ input, PNP.FiniteAutomata.decideWord words input = true ↔ input ∈ words) ∧
     (∀ (run : PNP.FiniteDiagonal.Runs) (p : Nat),
        Language.IsRegular ({ input | PNP.FiniteDiagonal.language run p input = true } :
          Language Bool))) ∧
    (HasFiniteHeight SignDom 3 ∧
     (∀ H : ℕ, ¬ HasFiniteHeight IntervalDom H) ∧
     (∀ {Var : Type} [Fintype Var] [DecidableEq Var] (c : Stmt Var),
        SoundAbstraction (γEnv γSign) (collectStmt c) (analyzeSign c))) ∧
    (∀ {A : Type} [CompleteLattice A] [DecidableEq A] {H : ℕ},
      HasFiniteHeight A H → ∀ Fa : A →o A,
      Fa.lfp = Fa^[H] ⊥ ∧ computeLfpFuel Fa H ⊥ = Fa.lfp) := by
  refine ⟨⟨fun words => ⟨PNP.FiniteAutomata.list_language_regular words,
                         PNP.FiniteAutomata.decideWord_iff words⟩,
           PNP.FiniteAutomata.diagonal_language_regular⟩,
          ⟨signDom_finiteHeight, intervalDom_infinite_height, fun c => analyzeSign_sound c⟩,
          fun hH Fa => ⟨acc_lfp_computable hH Fa, computeLfpFuel_eq_lfp hH Fa⟩⟩

/-- **Bridge 3 (`PNP.CKSAPTimeEqPSPACETheorem`):**
Connects Chandra–Kozen–Stockmeyer bounded-space / alternating-time closure
(`pspace_subset_npspace`, `aptime_compl`, `sigma_in_dspace`) with Cousot–Cousot two-phase
widening/narrowing convergence (`cousot77_widen_then_narrow_sound`) and concrete
infinite-height loop convergence vs. unwidened non-termination
(`cousot77_interval_needs_widening`). -/
theorem cousot77_bridge_cks_pspace_widening :
    ((∀ {L : List Bool → Bool},
        PNP.CKSAPTimeEqPSPACETheorem.PSPACE L → PNP.CKSAPTimeEqPSPACETheorem.NPSPACE L) ∧
     (∀ {L : List Bool → Bool},
        PNP.CKSAPTimeEqPSPACETheorem.APTIME L →
          PNP.CKSAPTimeEqPSPACETheorem.APTIME (fun x => !L x)) ∧
     (∀ (m : ℕ) (V : List (List Bool) → Bool) (k : ℕ) (ex : Bool),
        PNP.CKSAlternatingTimeVsSpaceCore.dfsEval
          (PNP.CKSAPTimeEqPSPACETheorem.sigmaATM m V) ⟨k, ex, [], []⟩ (k * (m + 1)) [] = true ↔
          PNP.CKSAPTimeEqPSPACETheorem.QPred m V k ex [])) ∧
    (∀ {C A : Type} [CompleteLattice C] [CompleteLattice A]
      {α : C → A} {γ : A → C}, GaloisConnection α γ →
      ∀ {F : C →o C} {Fa : A →o A}, SoundAbstraction γ F Fa →
      ∀ (W : Widening A) (N : Narrowing A),
      ∃ (Nw Kn : ℕ),
        let wStar := widenIter W Fa Nw
        let uStar := narrowIter N Fa wStar Kn
        Fa uStar ≤ uStar ∧ uStar ≤ wStar ∧ Fa.lfp ≤ uStar ∧ F.lfp ≤ γ uStar) ∧
    ((∀ N : ℕ, kleeneIter unboundedLoopFa (N + 1) ≠ kleeneIter unboundedLoopFa N) ∧
     widenIter intEnvWidening unboundedLoopFa 2 () = IntervalDom.atLeast 0 ∧
     ∀ σ σ' : State XVar, BigStep progBoundedLoop σ σ' → σ' () = 10) := by
  refine ⟨⟨fun h => PNP.CKSAPTimeEqPSPACETheorem.pspace_subset_npspace h,
           fun h => PNP.CKSAPTimeEqPSPACETheorem.aptime_compl h,
           fun m V k ex => (PNP.CKSAPTimeEqPSPACETheorem.sigma_in_dspace m V k ex).1⟩,
          ?_,
          ⟨cousot77_interval_needs_widening.2.2.2.1,
           cousot77_interval_needs_widening.2.2.2.2.1.1,
           cousot77_interval_needs_widening.2.2.2.2.2⟩⟩
  intro C A _ _ α γ gc F Fa hsound W N
  rcases cousot77_widen_then_narrow_sound gc hsound W N with
    ⟨Nw, Kn, _, _, hu_post, hu_le, hu_lfp, _, hu_γ, _⟩
  exact ⟨Nw, Kn, hu_post, hu_le, hu_lfp, hu_γ⟩

/-- **Bridge 4 (`PNP.SelfReduciblePSPACE`):**
Contrasts `PSPACE`-complete `TQBF` local downward self-testing certification
(`passesQBFLocalTests_iff_correct`, `decodeQBF_sound`, `qbfWord_primrec`) with Cousot–Cousot
local post-fixpoint soundness certification (`cousot77_postfixpoint_soundness`,
`solveIntervalLoop_sound`), exact forward completeness (`cousot77_lfp_completeness`), and
operational-to-collecting soundness (`bigStep_mem_collectStmt`). -/
theorem cousot77_bridge_self_reducible_qbf_certificates :
    ((∀ run : PNP.SelfReduciblePSPACE.BoundedQBFCandidate,
        (∀ qs f, PNP.SelfReduciblePSPACE.qbfLocalTest run qs f = true) ↔
          (∀ qs f, run qs f = some (PNP.SelfReduciblePSPACE.evalQBF qs f))) ∧
     Primrec PNP.SelfReduciblePSPACE.qbfWord) ∧
    (∀ {C A : Type} [CompleteLattice C] [CompleteLattice A]
      {α : C → A} {γ : A → C}, GaloisConnection α γ →
      ∀ {F : C →o C} {Fa : A →o A},
      (SoundAbstraction γ F Fa → ∀ a : A, Fa a ≤ a → α F.lfp ≤ a ∧ F.lfp ≤ γ a) ∧
      (ExactForwardComplete α F Fa → α F.lfp = Fa.lfp)) ∧
    (∀ {Var : Type} [Fintype Var] [DecidableEq Var] (c : Stmt Var) (ρ : Var → IntervalDom)
      {σ σ' : State Var},
      BigStep c σ σ' → σ ∈ γEnv γInt ρ → σ' ∈ γEnv γInt (analyzeInterval 0 c ρ)) := by
  refine ⟨⟨PNP.SelfReduciblePSPACE.passesQBFLocalTests_iff_correct,
           PNP.SelfReduciblePSPACE.qbfWord_primrec⟩,
          fun gc _ _ => ⟨fun hs _ hp => cousot77_postfixpoint_soundness gc hs hp,
                         fun he => cousot77_lfp_completeness gc he⟩,
          fun c ρ _ _ hstep hσ =>
            analyzeInterval_zero_narrow_sound c ρ (bigStep_mem_collectStmt hstep hσ)⟩

/-- **Bridge 5a (Unconditional Grand Atlas — `PNP.GrandBarrierSynthesis`):**
Unites all three Cousot–Cousot (1977) Flagship Theorems, verified Sign and Interval analyzers,
and concrete `decide`-checked precision-loss and widening/narrowing witnesses with the
repository's unconditional constructive complexity separations. -/
theorem abstractInterpretation_cousot77_grand_atlas :
    -- 1. Flagship Theorem 1: Galois fixpoint transfer, optimality, completeness, and ACC
    (∀ {C A : Type} [CompleteLattice C] [CompleteLattice A]
      {α : C → A} {γ : A → C} (gc : GaloisConnection α γ) (F : C →o C),
      IsLeast { Fa : A →o A | SoundAbstraction γ F Fa } (bestAbstractTransformer gc F) ∧
      (∀ Fa : A →o A, SoundAbstraction γ F Fa → α F.lfp ≤ Fa.lfp ∧ F.lfp ≤ γ Fa.lfp) ∧
      (∀ Fa : A →o A, ExactForwardComplete α F Fa → α F.lfp = Fa.lfp) ∧
      (∀ H : ℕ, HasFiniteHeight A H → ∀ Fa : A →o A, Fa.lfp = Fa^[H] ⊥)) ∧
    -- 2. Flagship Theorem 2: Widening sound termination & narrowing precision refinement
    (∀ {C A : Type} [CompleteLattice C] [CompleteLattice A]
      {α : C → A} {γ : A → C}, GaloisConnection α γ →
      ∀ {F : C →o C} {Fa : A →o A}, SoundAbstraction γ F Fa →
      ∀ (W : Widening A) (N : Narrowing A),
      ∃ (Nw Kn : ℕ),
        let wStar := widenIter W Fa Nw
        let uStar := narrowIter N Fa wStar Kn
        (∀ n ≥ Nw, widenIter W Fa n = wStar) ∧
        (∀ k ≥ Kn, narrowIter N Fa wStar k = uStar) ∧
        Fa uStar ≤ uStar ∧ uStar ≤ wStar ∧ Fa.lfp ≤ uStar ∧ F.lfp ≤ γ uStar) ∧
    -- 3. Flagship Theorem 3: Sign/Interval precision loss, infinite height, widening/narrowing
    ((evalAExprSign exprXSubX (fun _ => SignDom.pos) = SignDom.top ∧
      evalAExprInt exprXSubX (fun _ => IntervalDom.ofBounds 0 10) =
        IntervalDom.ofBounds (-10) 10) ∧
     (kleeneIter boundedLoopFa 11 () = IntervalDom.ofBounds 0 10 ∧
      widenIter intEnvWidening boundedLoopFa 2 () = IntervalDom.atLeast 0 ∧
      narrowIter intEnvNarrowing boundedLoopFa (widenIter intEnvWidening boundedLoopFa 2) 1 () =
        IntervalDom.ofBounds 0 10 ∧
      ∀ N : ℕ, kleeneIter unboundedLoopFa (N + 1) ≠ kleeneIter unboundedLoopFa N)) ∧
    -- 4. Verified Sign & Interval analyzers + concrete witnesses
    ((∀ {Var : Type} [Fintype Var] [DecidableEq Var] (c : Stmt Var),
        SoundAbstraction (γEnv γSign) (collectStmt c) (analyzeSign c) ∧
        ∀ ρ : Var → IntervalDom,
          collectStmt c (γEnv γInt ρ) ⊆ γEnv γInt (analyzeInterval 0 c ρ)) ∧
     (∀ σ σ' : State XVar, BigStep progBoundedLoop σ σ' → σ' () = 10)) ∧
    -- 5. Live GrandBarrierSynthesis unconditional constructive separation core
    (¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang ∧
     ∀ c k : Nat,
       PNP.KannanTheorem.InPolySigma3 (PNP.KannanTheorem.kannanHardLang c k) ∧
       ∀ n ≥ 2 ^ (c + k + 5),
         ¬ PNP.ConstructiveKarpLipton.HasCircuitOfBitSize
           (PNP.KannanTheorem.kannanHardLang c k) n (c * (n + 1) ^ k)) := by
  refine ⟨fun gc F => cousot77_galois_fixpoint_transfer_summary gc F,
          ?_,
          ⟨⟨cousot77_sign_precision_loss.1.1, cousot77_sign_precision_loss.2.1.1⟩,
           ⟨cousot77_interval_needs_widening.1.2.1,
            cousot77_interval_needs_widening.2.1.2.1,
            cousot77_interval_needs_widening.2.2.1.1,
            cousot77_interval_needs_widening.2.2.2.1⟩⟩,
          ⟨fun c => ⟨analyzeSign_sound c, analyzeInterval_zero_narrow_sound c⟩,
           cousot77_interval_needs_widening.2.2.2.2.2⟩,
          ⟨PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free.2.1,
           PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free.2.2.1⟩⟩
  intro C A _ _ α γ gc F Fa hsound W N
  rcases cousot77_widen_then_narrow_sound gc hsound W N with
    ⟨Nw, Kn, hw_const, hu_const, hu_post, hu_le, hu_lfp, _, hu_γ, _⟩
  exact ⟨Nw, Kn, hw_const, hu_const, hu_post, hu_le, hu_lfp, hu_γ⟩

/-- **Bridge 5b (Consistency-Conditional Barrier Pairing — `PNP.GrandBarrierSynthesis`):**
Pairs the unconditional Cousot–Cousot 1977 grand atlas with the consistency-conditional
four-barrier synthesis under `[Entailment.Consistent Peano]`. -/
theorem abstractInterpretation_cousot77_with_barriers [Entailment.Consistent Peano] :
    (∀ {C A : Type} [CompleteLattice C] [CompleteLattice A]
      {α : C → A} {γ : A → C}, GaloisConnection α γ →
      ∀ {F : C →o C} {Fa : A →o A},
      SoundAbstraction γ F Fa → F.lfp ≤ γ Fa.lfp) ∧
    (¬ PNP.OracleCounterexample.RelativizedQ1 ∧
     ¬ PNP.OracleCounterexample.RelativizedQ2 ∧
     ¬ PNP.OracleCounterexample.RelativizedQ3 ∧
     ¬ PNP.OracleCounterexample.RelativizedQ4) := by
  have hbar := PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  exact ⟨fun gc _ _ h => (cousot77_lfp_soundness gc h).2,
         ⟨hbar.1.1.2.1, hbar.1.1.2.2.1, hbar.1.1.2.2.2.1, hbar.1.1.2.2.2.2.1⟩⟩

end PNP.AbstractInterpretationCousot77Atlas
