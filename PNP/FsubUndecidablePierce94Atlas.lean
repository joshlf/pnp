/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Pierce94FullFsubCore
import PNP.Pierce94TwoCounterEncodingCore
import PNP.Pierce94SubtypingUndecidabilityTheorem
import PNP.ComputablePeanoProof
import PNP.FiniteAutomata
import PNP.CKSAPTimeEqPSPACETheorem
import PNP.SelfReduciblePSPACE
import PNP.GrandBarrierSynthesis

/-!
# Undecidability of Bounded Quantification in Full `F_<:` (Pierce 1994 Atlas)

This capstone atlas synthesizes the complete four-module formalization of Benjamin C. Pierce's
landmark theorem (*Bounded Quantification Is Undecidable*, *Information and Computation*
112(1):131–165, July 1994, `doi:10.1006/inco.1994.1055`; preliminary POPL 1992), together with
five structural cross-module bridges across the repository's computability, automata,
alternation, self-reducibility, and barrier infrastructure:

1. **Full & Kernel `F_<:` Subtyping Core (`PNP.Pierce94FullFsubCore`):**
   - Concrete de Bruijn–indexed Full `F_<:` syntax (`FTy`, `Ctx`, `shift`, `ctxLookup`, Pierce's
     negation macro `neg S := ∀ X <: S. X`), declarative Full `F_<:` (`DeclSub`), and guarded
     syntax-directed algorithmic Full `F_<:` (`AlgSub`, `AlgSubD`).
   - Deterministic syntax-directed inversion (`algStep`, `algSub_iff_algStep`), simultaneous
     strong-induction **Transitivity Elimination** (`algSub_trans`) and **Narrowing**
     (`algSub_narrow`), and exact equivalence `declSub_iff_algSub : DeclSub Γ S T ↔ AlgSub Γ S T`.
   - Equal-bounds Kernel `F_<:` (`KernelDeclSub`, `KernelAlgSub`, `kernelDeclSub_iff_kernelAlgSub`,
     `kernelDeclSub_to_declSub`) with context-aware termination weight (`tyWeight`,
     `tyWeight_ctxLookup_lt`) and total computable decider (`decideKernelSub`,
     `decideKernelSub_iff`, `decideKernelSub_iff_decl`).
   - Fuel-bounded algorithmic search (`searchAlgSubFuel`, `algSub_iff_exists_searchAlgSubFuel`).
2. **Two-Counter Machines & Pierce's `F_<:` Encoding (`PNP.Pierce94TwoCounterEncodingCore`):**
   - Concrete two-counter Minsky machines (`P2CM`, `P2CMInstr`, `p2cmStep`, `P2CMHalts`).
   - Constructive Gödel-prime compilation from `PNP.MinskyPartrec`'s multi-register `RawRegProg`
     to `P2CM` (`nthPrime`, `godelRegs`, `mulBlock`, `divTestBlock`, `compileRegToP2CM`,
     `compileCodeToP2CM_halts_iff`).
   - Acyclic closed-context Full `F_<:` encoding (`zeroTy`, `succTy`, `tupleTy`, `pickTy`,
     `callRHS`, `progTy`, `encodeConfig`) with exact step-by-step lockstep simulation
     (`encode_halt_algSub`, `encode_step_lockstep`) and strict `AlgSubD` size decrease.
3. **Flagship Undecidability & Kernel Sharpness (`PNP.Pierce94SubtypingUndecidabilityTheorem`):**
   - **Flagship Theorem 1 (Exact Bidirectional Reduction, Halting ↔ Derivability):**
     `p2cmHalts_iff_algSub`, `p2cmHalts_iff_declSub`, and `code_dom_iff_fullFsub`.
   - **Flagship Theorem 2 (Unconditional Undecidability of Full `F_<:`):**
     `Primcodable FTy`, `computable_encodeCodeToFsub`, `pierce94_fullFsub_undecidable`,
     `pierce94_algSub_undecidable`, `pierce94_fullFsub_encoded_undecidable`, and
     `pierce94_fullFsub_not_co_re`.
   - **Flagship Theorem 3 (Sharpness & Kernel-Checked Traces):**
     - Pierce/Ghelli non-terminating acyclic loop (`thetaLoop`, `loopCtx`,
       `pierce94_loop_step_cycle`, `pierce94_nonterminating_loop`),
     - Strict inclusion `Kernel F_<: ⊊ Full F_<:` (`pierce94_kernel_strict_subset_full`), and
     - `rfl`-verified `P2CM` → Full `F_<:` execution trace (`sampleIncDecHalt`) vs. diverging
       loop (`sampleLoop`, `pierce94_sharpness_and_witnesses`).
4. **Five Structural Cross-Module Bridges:**
   - **Bridge 1 (`PNP.ComputablePeanoProof`):** Primitive-recursive Peano proof checking vs.
     semi-decidable yet undecidable Full `F_<:` subtyping and decidable Kernel `F_<:`.
   - **Bridge 2 (`PNP.FiniteAutomata`):** Finite-state regular decidability vs. context-weight
     termination of Kernel `F_<:` and growing-context non-termination of Full `F_<:`.
   - **Bridge 3 (`PNP.CKSAPTimeEqPSPACETheorem`):** Bounded alternating evaluation (`PSPACE` /
     `APTIME`) vs. unbounded contravariant-quantifier recursion simulating universal `P2CM`s.
   - **Bridge 4 (`PNP.SelfReduciblePSPACE`):** Local Bellman downward self-testing for `TQBF` vs.
     deterministic syntax-directed inversion and transitivity elimination in Full `F_<:`.
   - **Bridge 5 (`PNP.GrandBarrierSynthesis`):** Unconditional grand atlas and consistency-
     conditional barrier pairing under `[Entailment.Consistent Peano]`.

## Prior Art & Honest Scope Disclosure

- **Foundations & Existing Mechanizations:** Full `F_<:` subtyping equivalence (transitivity
  elimination and narrowing) is due to Curien and Ghelli (1992) and Cardelli, Martini, Mitchell,
  and Scedrov (1994); two-counter machine universality is due to Minsky (1961); undecidability of
  Full `F_<:` subtyping, the non-terminating Ghelli–Pierce example, and the sharpness separation
  from Kernel `F_<:` are due to Benjamin C. Pierce (POPL 1992; *Information and Computation*
  112(1):131–165, 1994, `doi:10.1006/inco.1994.1055`). Prior interactive theorem prover
  mechanizations include the POPLmark Challenge 1A formalizations, Forster and Kirst's Coq Library
  of Undecidability Proofs (`Fsub` undecidability), and `cslib`.
- **Scope Notes:**
  - All syntactic definitions, `AlgSub`/`DeclSub`/`KernelAlgSub`/`KernelDeclSub`, the total
    Kernel `F_<:` decider `decideKernelSub`, the bounded Full `F_<:` searcher `searchAlgSubFuel`,
    the two-counter machine encoding `encodeConfig`, and the concrete execution witnesses are
    completely kernel-executable (`rfl`-verified); only the prime-enumeration helper `nthPrime`
    (via `Nat.find` / `Computable.find`), `ComputablePred` / `REPred`, and `GrandBarrierSynthesis`
    bridges invoke standard classical axioms (`propext`, `Classical.choice`, `Quot.sound`).
  - The proven reduction polarity is **Halting ↔ Derivability**: halting configurations
    terminate proof search in `⊤`, so Full `F_<:` derivability is recursively enumerable
    (`algSub_iff_exists_searchAlgSubFuel`) while non-derivability is not recursively enumerable
    (`pierce94_fullFsub_not_co_re`).

## References

- B. C. Pierce, *Bounded Quantification Is Undecidable*, *Information and Computation*
  112(1):131–165, July 1994, `doi:10.1006/inco.1994.1055` (preliminary version POPL 1992).
- P.-L. Curien and G. Ghelli, *Coherence of subsumption, minimum typing and type-checking in
  `F_≤`*, *Mathematical Structures in Computer Science* 2(1):55–91, 1992.
- L. Cardelli, S. Martini, J. C. Mitchell, and A. Scedrov, *An extension of System F with
  subtyping*, *Information and Computation* 109(1–2):4–56, 1994.
- M. L. Minsky, *Recursive unsolvability of Post's problem of "Tag" and other topics in theory
  of Turing machines*, *Annals of Mathematics* 74(3):437–455, 1961.
- Y. Forster, D. Larchey-Wendling, A. Dudenhefner, E. Heiter, D. Kirst, F. Kunze, G. Smolka,
  S. Spies, D. Wehr, and M. Wuttke, *A Coq library of undecidable problems*, CoqPL 2020.
-/

namespace PNP.FsubUndecidablePierce94Atlas

open PNP.Pierce94FullFsubCore
open PNP.Pierce94TwoCounterEncodingCore
open PNP.Pierce94SubtypingUndecidabilityTheorem
open Nat.Partrec (Code)
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open FFL.FirstOrder.Arithmetic.Bootstrapping.Arithmetic

/-- **Bridge 1 (`PNP.ComputablePeanoProof`):**
Pairs primitive-recursive Peano proof checking (`primrecRel_proof_peano`, `primrecPred_badCode`)
with the exact computability dichotomy inside `F_<:`: Kernel `F_<:` is constructively decidable
(`decideKernelSub_iff_decl`), whereas Full `F_<:` is semi-decidable via finite-fuel proof search
(`algSub_iff_exists_searchAlgSubFuel`), unconditionally undecidable
(`pierce94_fullFsub_undecidable`, `pierce94_fullFsub_encoded_undecidable`), and not
co-semi-decidable (`pierce94_fullFsub_not_co_re`). -/
theorem pierce94_bridge_peano_proof_vs_fsub :
    (PrimrecRel (Proof (V := Nat) Peano) ∧
     PrimrecPred PNP.FiniteObstruction.badCode) ∧
    (∀ Γ S T, decideKernelSub Γ S T = true ↔ KernelDeclSub Γ S T) ∧
    (∀ Γ S T, DeclSub Γ S T ↔ ∃ fuel, searchAlgSubFuel fuel Γ S T = true) ∧
    (¬ ComputablePred FullFsubSubQuery ∧
     ¬ ComputablePred FullFsubSubEncoded ∧
     ¬ REPred (fun q : Ctx × FTy × FTy => ¬ DeclSub q.1 q.2.1 q.2.2)) := by
  refine ⟨⟨PNP.ComputablePeanoProof.primrecRel_proof_peano,
           PNP.ComputablePeanoProof.primrecPred_badCode⟩,
          decideKernelSub_iff_decl,
          fun Γ S T => (declSub_iff_algSub Γ S T).trans (algSub_iff_exists_searchAlgSubFuel Γ S T),
          ⟨pierce94_fullFsub_undecidable,
           pierce94_fullFsub_encoded_undecidable,
           pierce94_fullFsub_not_co_re⟩⟩

/-- **Bridge 2 (`PNP.FiniteAutomata`):**
Contrasts finite-state regular decidability (`list_language_regular`, `decideWord_iff`,
`diagonal_language_regular`) and context-weight-bounded Kernel `F_<:` termination
(`tyWeight_ctxLookup_lt`, `decideKernelSub_iff`) against the unbounded growing-context
non-terminating loop (`thetaLoop`, `loopCtx`, `pierce94_nonterminating_loop`) and strict
inclusion `Kernel F_<: ⊊ Full F_<:` (`pierce94_kernel_strict_subset_full`). -/
theorem pierce94_bridge_finite_automata_vs_loop :
    ((∀ {α : Type} [DecidableEq α] (words : List (List α)),
        Language.IsRegular ({ input | input ∈ words } : Language α) ∧
        ∀ input, PNP.FiniteAutomata.decideWord words input = true ↔ input ∈ words) ∧
     (∀ (run : PNP.FiniteDiagonal.Runs) (p : Nat),
        Language.IsRegular ({ input | PNP.FiniteDiagonal.language run p input = true } :
          Language Bool))) ∧
    ((∀ {Γ : Ctx} {i : Nat} {U : FTy}, ctxLookup Γ i = some U →
        tyWeight (ctxWeights Γ) U < tyWeight (ctxWeights Γ) (.tvar i)) ∧
     (∀ Γ S T, decideKernelSub Γ S T = true ↔ KernelAlgSub Γ S T)) ∧
    (Closed thetaLoop ∧
     (∀ k fuel, searchAlgSubFuel (fuel + k + 4) (loopCtx k) (.tvar 0) loopRHS =
       searchAlgSubFuel (fuel + 1) (loopCtx (k + 1)) (.tvar 0) loopRHS) ∧
     ¬ DeclSub [thetaLoop] (.tvar 0) loopRHS ∧
     decideKernelSub [thetaLoop] (.tvar 0) loopRHS = false) ∧
    (DeclSub [] witnessFullOnlyS witnessFullOnlyT ∧
     ¬ KernelDeclSub [] witnessFullOnlyS witnessFullOnlyT) := by
  refine ⟨⟨fun words => ⟨PNP.FiniteAutomata.list_language_regular words,
                         PNP.FiniteAutomata.decideWord_iff words⟩,
           PNP.FiniteAutomata.diagonal_language_regular⟩,
          ⟨fun hlu => tyWeight_ctxLookup_lt hlu, decideKernelSub_iff⟩,
          ⟨pierce94_nonterminating_loop.1,
           pierce94_nonterminating_loop.2.1,
           pierce94_nonterminating_loop.2.2.2.2.1,
           pierce94_nonterminating_loop.2.2.2.2.2.1⟩,
          ⟨pierce94_kernel_strict_subset_full.2.2.1,
           pierce94_kernel_strict_subset_full.2.2.2.2⟩⟩

/-- **Bridge 3 (`PNP.CKSAPTimeEqPSPACETheorem`):**
Contrasts Chandra–Kozen–Stockmeyer bounded alternation and space-bounded evaluation
(`pspace_subset_npspace`, `aptime_compl`, `sigma_in_dspace`) against unbounded contravariant
quantifier recursion in Full `F_<:`, which simulates arbitrary two-counter Minsky machines and
`Nat.Partrec.Code` programs in lockstep (`p2cmHalts_iff_declSub`, `code_dom_iff_fullFsub`,
`computable_encodeCodeToFsub`). -/
theorem pierce94_bridge_cks_alternation_vs_fsub_sim :
    ((∀ {L : List Bool → Bool},
        PNP.CKSAPTimeEqPSPACETheorem.PSPACE L → PNP.CKSAPTimeEqPSPACETheorem.NPSPACE L) ∧
     (∀ {L : List Bool → Bool},
        PNP.CKSAPTimeEqPSPACETheorem.APTIME L →
          PNP.CKSAPTimeEqPSPACETheorem.APTIME (fun x => !L x)) ∧
     (∀ (m : ℕ) (V : List (List Bool) → Bool) (k : ℕ) (ex : Bool),
        PNP.CKSAlternatingTimeVsSpaceCore.dfsEval
          (PNP.CKSAPTimeEqPSPACETheorem.sigmaATM m V) ⟨k, ex, [], []⟩ (k * (m + 1)) [] = true ↔
          PNP.CKSAPTimeEqPSPACETheorem.QPred m V k ex [])) ∧
    ((∀ M cfg, P2CMHalts M cfg ↔
        DeclSub (encodeConfig M cfg).1 (encodeConfig M cfg).2.1 (encodeConfig M cfg).2.2) ∧
     (∀ c : Code, (c.eval 0).Dom ↔
        DeclSub (encodeCodeToFsub c).1 (encodeCodeToFsub c).2.1 (encodeCodeToFsub c).2.2) ∧
     Computable encodeCodeToFsub) := by
  exact ⟨⟨fun h => PNP.CKSAPTimeEqPSPACETheorem.pspace_subset_npspace h,
          fun h => PNP.CKSAPTimeEqPSPACETheorem.aptime_compl h,
          fun m V k ex => (PNP.CKSAPTimeEqPSPACETheorem.sigma_in_dspace m V k ex).1⟩,
         ⟨p2cmHalts_iff_declSub, code_dom_iff_fullFsub, computable_encodeCodeToFsub⟩⟩

/-- **Bridge 4 (`PNP.SelfReduciblePSPACE`):**
Contrasts local Bellman downward self-testing for prenex `QBF` (`passesQBFLocalTests_iff_correct`,
`qbfWord_primrec`) against Full `F_<:`'s syntax-directed deterministic inversion
(`algSub_iff_algStep`), transitivity elimination (`algSub_trans`), narrowing (`algSub_narrow`),
and declarative/algorithmic equivalence (`declSub_iff_algSub`): deterministic local inversion
eliminates nondeterminism without guaranteeing termination. -/
theorem pierce94_bridge_self_reducible_qbf_vs_inversion :
    ((∀ run : PNP.SelfReduciblePSPACE.BoundedQBFCandidate,
        (∀ qs f, PNP.SelfReduciblePSPACE.qbfLocalTest run qs f = true) ↔
          (∀ qs f, run qs f = some (PNP.SelfReduciblePSPACE.evalQBF qs f))) ∧
     Primrec PNP.SelfReduciblePSPACE.qbfWord) ∧
    ((∀ Γ S T, DeclSub Γ S T ↔ AlgSub Γ S T) ∧
     (∀ {Γ S Q T}, AlgSub Γ S Q → AlgSub Γ Q T → AlgSub Γ S T) ∧
     (∀ {Δ Γ P Q S T}, AlgSub Γ P Q → AlgSub (Δ ++ Q :: Γ) S T → AlgSub (Δ ++ P :: Γ) S T) ∧
     (∀ Γ S T, AlgSub Γ S T ↔
        match algStep Γ S T with
        | .accept => True
        | .reject => False
        | .one Γ' S' T' => AlgSub Γ' S' T'
        | .two Γ₁ S₁ T₁ Γ₂ S₂ T₂ => AlgSub Γ₁ S₁ T₁ ∧ AlgSub Γ₂ S₂ T₂)) := by
  exact ⟨⟨PNP.SelfReduciblePSPACE.passesQBFLocalTests_iff_correct,
          PNP.SelfReduciblePSPACE.qbfWord_primrec⟩,
         ⟨declSub_iff_algSub,
          fun h1 h2 => algSub_trans h1 h2,
          fun hPQ h => algSub_narrow hPQ h,
          algSub_iff_algStep⟩⟩

/-- **Bridge 5a (Unconditional Grand Atlas — `PNP.GrandBarrierSynthesis`):**
Unites all three Pierce (1994) Flagship Theorems, transitivity elimination, Kernel `F_<:`
decidability, Pierce's non-terminating loop, strict inclusion `Kernel ⊊ Full`, and kernel-checked
`rfl` execution witnesses with the repository's unconditional constructive separations from
`PNP.GrandBarrierSynthesis`. -/
theorem fsubUndecidable_pierce94_grand_atlas :
    -- 1. Full F_<: declarative/algorithmic equivalence, transitivity elimination, & Kernel decider
    ((∀ Γ S T, DeclSub Γ S T ↔ AlgSub Γ S T) ∧
     (∀ Γ S T, decideKernelSub Γ S T = true ↔ KernelDeclSub Γ S T) ∧
     (∀ Γ S T, KernelDeclSub Γ S T → DeclSub Γ S T)) ∧
    -- 2. Flagship Theorem 1: Exact bidirectional Halting ↔ Full F_<: reduction
    ((∀ M cfg, P2CMHalts M cfg ↔
        DeclSub (encodeConfig M cfg).1 (encodeConfig M cfg).2.1 (encodeConfig M cfg).2.2) ∧
     (∀ c : Code, (c.eval 0).Dom ↔
        DeclSub (encodeCodeToFsub c).1 (encodeCodeToFsub c).2.1 (encodeCodeToFsub c).2.2) ∧
     Computable encodeCodeToFsub) ∧
    -- 3. Flagship Theorem 2: Unconditional undecidability & non-co-RE
    (¬ ComputablePred FullFsubSubQuery ∧
     ¬ ComputablePred FullFsubSubEncoded ∧
     ¬ REPred (fun q : Ctx × FTy × FTy => ¬ DeclSub q.1 q.2.1 q.2.2)) ∧
    -- 4. Flagship Theorem 3: Non-terminating loop, strict inclusion, & rfl-verified traces
    ((Closed thetaLoop ∧
      (∀ fuel, searchAlgSubFuel fuel [thetaLoop] (.tvar 0) loopRHS = false) ∧
      ¬ DeclSub [thetaLoop] (.tvar 0) loopRHS ∧
      decideKernelSub [thetaLoop] (.tvar 0) loopRHS = false) ∧
     (DeclSub [] witnessFullOnlyS witnessFullOnlyT ∧
      ¬ KernelDeclSub [] witnessFullOnlyS witnessFullOnlyT) ∧
     (searchAlgSubFuel 80
        (encodeConfig sampleIncDecHalt ⟨0, 0, 0⟩).1
        (encodeConfig sampleIncDecHalt ⟨0, 0, 0⟩).2.1
        (encodeConfig sampleIncDecHalt ⟨0, 0, 0⟩).2.2 = true ∧
      decideKernelSub
        (encodeConfig sampleIncDecHalt ⟨0, 0, 0⟩).1
        (encodeConfig sampleIncDecHalt ⟨0, 0, 0⟩).2.1
        (encodeConfig sampleIncDecHalt ⟨0, 0, 0⟩).2.2 = false ∧
      ¬ DeclSub
        (encodeConfig sampleLoop ⟨0, 0, 0⟩).1
        (encodeConfig sampleLoop ⟨0, 0, 0⟩).2.1
        (encodeConfig sampleLoop ⟨0, 0, 0⟩).2.2)) ∧
    -- 5. Live GrandBarrierSynthesis unconditional constructive separation core
    ((∀ {n : Nat} (f : PNP.FiniteSearch.Formula n),
        PNP.WhiteBoxTableauDiagonal.satActiveVars f = PNP.FiniteSearch.sat f) ∧
     ¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang) := by
  exact ⟨⟨declSub_iff_algSub, decideKernelSub_iff_decl, fun _ _ _ h => kernelDeclSub_to_declSub h⟩,
         ⟨p2cmHalts_iff_declSub, code_dom_iff_fullFsub, computable_encodeCodeToFsub⟩,
         ⟨pierce94_fullFsub_undecidable, pierce94_fullFsub_encoded_undecidable,
          pierce94_fullFsub_not_co_re⟩,
         ⟨⟨pierce94_nonterminating_loop.1,
           pierce94_nonterminating_loop.2.2.1,
           pierce94_nonterminating_loop.2.2.2.2.1,
           pierce94_nonterminating_loop.2.2.2.2.2.1⟩,
          ⟨pierce94_kernel_strict_subset_full.2.2.1,
           pierce94_kernel_strict_subset_full.2.2.2.2⟩,
          ⟨pierce94_sharpness_and_witnesses.2.1.2.2.1,
           pierce94_sharpness_and_witnesses.2.1.2.2.2.2,
           pierce94_sharpness_and_witnesses.2.2.2⟩⟩,
         ⟨PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free.1,
          PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free.2.1⟩⟩

/-- **Bridge 5b (Consistency-Conditional Barrier Pairing — `PNP.GrandBarrierSynthesis`):**
Pairs Pierce's unconditional Full `F_<:` undecidability with the consistency-conditional
four-barrier synthesis under `[Entailment.Consistent Peano]`. -/
theorem fsubUndecidable_pierce94_with_barriers [Entailment.Consistent Peano] :
    (¬ ComputablePred FullFsubSubEncoded ∧
     ∀ Γ S T, decideKernelSub Γ S T = true ↔ KernelDeclSub Γ S T) ∧
    (¬ PNP.OracleCounterexample.RelativizedQ1 ∧
     ¬ PNP.OracleCounterexample.RelativizedQ2 ∧
     ¬ PNP.OracleCounterexample.RelativizedQ3 ∧
     ¬ PNP.OracleCounterexample.RelativizedQ4) := by
  have hbar := PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  exact ⟨⟨pierce94_fullFsub_encoded_undecidable, decideKernelSub_iff_decl⟩,
         ⟨hbar.1.1.2.1, hbar.1.1.2.2.1, hbar.1.1.2.2.2.1, hbar.1.1.2.2.2.2.1⟩⟩

end PNP.FsubUndecidablePierce94Atlas
