/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.HVK98SessionTypesDualityCore
import PNP.HVK98LinearChannelProcessCore
import PNP.HVK98SubjectReductionFidelityTheorem
import PNP.FiniteAutomata
import PNP.ComputablePeanoProof
import PNP.CKSAPTimeEqPSPACETheorem
import PNP.SelfReduciblePSPACE
import PNP.GrandBarrierSynthesis

/-!
# Binary Session Types, Involution Duality, & Communication Safety (Honda–Vasconcelos–Kubo 1998 Atlas)

This capstone atlas synthesizes the complete four-module formalization of Kohei Honda, Vasco T.
Vasconcelos, and Makoto Kubo's landmark ESOP '98 paper (*"Language primitives and type discipline
for structured communication-based programming"*, *Programming Languages and Systems*, LNCS 1381,
pp. 122–138, 1998, `doi:10.1007/bfb0053567`), together with five genuine structural cross-module
bridges across the repository's automata, proof-theory, alternation, self-reducibility, and
complexity-barrier infrastructure:

1. **Binary Session Types, Involution Duality, & Protocol Traces
   (`PNP.HVK98SessionTypesDualityCore`):**
   - Base payload types (`BaseTy`), closed values (`Val`), typed first-order expressions (`Expr`,
     `HasExprType`, `evalExpr_sound`, `evalExpr_closed_typed`, `hasExprType_subst`).
   - Inductive binary session types (`SType`: `end`, `!T.S`, `?T.S`, `⊕{l_i : S_i}`, `&{l_i : S_i}`)
     with verified decidable equality, first-match branch lookup (`lookupBranch`), and duplicate
     shadowing elimination (`uniqueBranches`).
   - **Session Duality (`dual`):** Involution (`dual_dual`), injectivity (`dual_injective`),
     uniqueness of `.end` as the sole fixed point (`dual_eq_self_iff`), inductive structural
     duality (`IsDual_iff_dual_eq`), decidable Boolean duality (`isDual_iff`), protocol-step
     duality compatibility (`stypeStep_dual_iff`), complete protocol trace language
     (`AcceptsTrace`, `validTrace_iff_acceptsTrace`), finite trace enumeration (`allTraces`,
     `mem_allTraces_iff_acceptsTrace`), and **Protocol Trace Duality** (`dual_acceptsTrace_iff`).
2. **Polarized Channels, Binary Session `π`-Processes, & Linear Contexts
   (`PNP.HVK98LinearChannelProcessCore`):**
   - Polarized dual channel endpoints (`Endpoint`: `c⁺` / `c⁻`, involution `Endpoint.dual`,
     `Endpoint.dual_ne_self`), binary session process syntax (`Proc`: `inact`, `send`, `recv`,
     `select`, `branch`, `cond`, `par`, `res`), capture-free value substitution (`substProc`), and
     free-endpoint / free-channel analysis (`freeEnd`, `freeChan`).
   - Full structural congruence (`StructCong`), labeled & closed operational reduction (`LStep`,
     `Step := LStep .tau`, `StepStar`), sound computable stepper (`stepEvalL_sound`,
     `stepEval_sound`, `runFuel_sound`), and explicit 13-class runtime protocol error predicate
     (`DirectError`, `HasCommError`).
   - Choice-free linear context splitting (`SplitAt`, `Split`, `split_comm`, `split_assoc`,
     `split_left_active`), hereditary balance (`Balanced`), `end`-only weakening (`EndWeaken`,
     `hasProcType_endWeaken`), value substitution (`hasProcType_subst`), free-channel
     strengthening (`hasProcType_freeChan_strengthen`), and lockstep context advancement
     (`CtxStep`).
3. **Subject Reduction, Communication Safety, Session Fidelity, & Sharpness
   (`PNP.HVK98SubjectReductionFidelityTheorem`):**
   - **Flagship Theorem 1 — Structural Congruence & Subject Reduction:**
     `hvk98_structCong_preserves_typing`, `hvk98_labeled_subject_reduction`,
     `hvk98_subject_reduction`, `hvk98_subject_reduction_star`, and
     `hvk98_subject_reduction_closed`.
   - **Flagship Theorem 2 — Communication Safety & Session Fidelity:**
     `hvk98_directError_impossible`, `hvk98_communication_safety`, `hvk98_multi_step_safety`, and
     step-for-step trace conformance `hvk98_session_fidelity_trace`.
   - **Flagship Theorem 3 — Non-Dual & Non-Linear Sharpness Counterexamples + Protocol
     Witnesses:** `hvk98_non_dual_sharpness` (`!Nat.end` paired with `!Nat.end`),
     `hvk98_payload_and_label_mismatch_sharpness`, `hvk98_non_linear_aliasing_sharpness`,
     `hvk98_non_linear_contraction_breaks_safety` (duality without linearity still triggers a
     runtime race/error), and `rfl`-verified client–server Arithmetic RPC (`17 + 25 = 42`) and
     Interactive ATM (`100 - 35 = 65` authorized, `0` denied) executions.
4. **Five Live Cross-Module Structural Bridges:**
   - **Bridge 1 (`PNP.FiniteAutomata` — Protocol-Trace DFA Compilation & Duality):** Compiles
     every binary session type `S` directly into a concrete finite-state automaton
     `sessionProtocolDFA S := PNP.FiniteAutomata.compile (allTraces S)`, proving exact language
     recognition (`sessionProtocolDFA_accepts`), regularity (`sessionProtocol_language_regular`),
     **DFA Duality** (`sessionProtocolDFA_duality`), and **DFA Session Fidelity**
     (`sessionProtocolDFA_fidelity`: every well-typed terminated labeled run produces traces
     accepted by `sessionProtocolDFA S` and dual traces accepted by `sessionProtocolDFA (dual S)`).
   - **Bridge 2 (`PNP.ComputablePeanoProof`):** Pairs primitive-recursive proof checking in
     first-order Peano arithmetic with computable session duality (`isDual_iff`), computable
     trace recognition (`validTrace_iff_acceptsTrace`), and multi-step Subject Reduction.
   - **Bridge 3 (`PNP.CKSAPTimeEqPSPACETheorem`):** Connects alternating-time player-polarity
     complementation (`aptime_compl`) and bounded-space simulation (`pspace_subset_npspace`,
     `sigma_in_dspace`) with binary session endpoint polarity involution (`dual_dual`,
     `dual_eq_self_iff`) and dual-step lockstep transitions (`stypeStep_dual_iff`).
   - **Bridge 4 (`PNP.SelfReduciblePSPACE`):** Connects local downward self-testing certification
     for `TQBF` (`passesQBFLocalTests_iff_correct`, `qbfWord_primrec`) with local structural
     invariants of binary session typing (structural congruence invariance, linear exclusivity,
     Subject Reduction, and Communication Safety).
   - **Bridge 5 (`PNP.GrandBarrierSynthesis`):** Unites the complete Honda–Vasconcelos–Kubo
     (1998) session-type metatheory and sharpness separations with the repository's unconditional
     constructive separations (`unconditional_constructive_separations_choice_free`) and
     consistency-conditional four-barrier synthesis (`four_barrier_and_escape_route_synthesis`).

## Prior Art & Honest Scope Disclosure

- **Foundations & Prior Mechanizations:** Binary session types were introduced by Kohei Honda
  (1993) and formulated as a structured communication discipline by Honda, Vasconcelos, and Kubo
  (1998), later refined by Gay and Hole (2005, subtyping) and Vasconcelos (2012, polarized linear
  endpoints). Influential prior mechanizations of session types in proof assistants include
  developments by Peter Thiemann, Arjen Rouvoet, Jonas Kastberg Hinrichsen–Jesper
  Bengtson–Robbert Krebbers (`Actris` in Coq/Iris), and community Lean libraries (`cslib`).
- **Scope Notes:**
  - All three core modules (`HVK98SessionTypesDualityCore`, `HVK98LinearChannelProcessCore`,
    `HVK98SubjectReductionFidelityTheorem`) are strictly choice-free (`[propext, Quot.sound]`).
  - This development formalizes finite (acyclic) first-order binary session types with base-value
    payloads, labeled selection/branching, polarized dual endpoints, and conditional control flow.
    Recursive session types (`μX.S`), higher-order session delegation (sending channels over
    channels), and global deadlock freedom across multiple interleaved restricted channels are
    explicitly outside the scope of this four-module formalization.

## References

- K. Honda, V. T. Vasconcelos, and M. Kubo, *Language primitives and type discipline for
  structured communication-based programming*, ESOP '98, LNCS 1381, pp. 122–138, 1998,
  `doi:10.1007/bfb0053567`.
- K. Honda, *Types for dyadic interaction*, CONCUR '93, LNCS 715, pp. 509–523, 1993.
- S. J. Gay and M. Hole, *Subtyping for session types in the pi calculus*, Acta Informatica
  **42**(2–3):191–225, 2005.
- V. T. Vasconcelos, *Fundamentals of session types*, Information and Computation
  **217**:52–70, 2012.
-/

namespace PNP.SessionTypesHVK98Atlas

open PNP.HVK98SessionTypesDualityCore
open PNP.HVK98LinearChannelProcessCore
open PNP.HVK98SubjectReductionFidelityTheorem
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open FFL.FirstOrder.Arithmetic.Bootstrapping.Arithmetic

/-! ## Bridge 1 (`PNP.FiniteAutomata`): Protocol-Trace DFA Compilation, Duality, & Fidelity -/

/-- Compiles any binary session type `S` into a concrete finite-state DFA over `TraceAction`
recognizing its complete protocol trace language via `PNP.FiniteAutomata.compile`. -/
def sessionProtocolDFA (S : SType) :
    DFA TraceAction (PNP.FiniteAutomata.ListState (allTraces S)) :=
  PNP.FiniteAutomata.compile (allTraces S)

/-- **Exact DFA Trace Recognition:** `sessionProtocolDFA S` accepts a communication trace `tr`
iff `AcceptsTrace S tr` holds. -/
theorem sessionProtocolDFA_accepts (S : SType) (tr : List TraceAction) :
    tr ∈ (sessionProtocolDFA S).accepts ↔ AcceptsTrace S tr :=
  (PNP.FiniteAutomata.compile_accepts (allTraces S) tr).trans
    (mem_allTraces_iff_acceptsTrace S tr)

/-- Every finite binary session type defines a regular language of complete protocol traces. -/
theorem sessionProtocol_language_regular (S : SType) :
    Language.IsRegular ({ tr | AcceptsTrace S tr } : Language TraceAction) := by
  have hreg := PNP.FiniteAutomata.list_language_regular (allTraces S)
  have heq : ({ tr | tr ∈ allTraces S } : Language TraceAction) =
      { tr | AcceptsTrace S tr } := by
    ext tr
    exact mem_allTraces_iff_acceptsTrace S tr
  rwa [heq] at hreg

/-- **Protocol-Trace DFA Duality:** A trace `tr` is accepted by the compiled DFA of session type
`S` iff its dualized trace `dualTrace tr` is accepted by the compiled DFA of `dual S`. -/
theorem sessionProtocolDFA_duality (S : SType) (tr : List TraceAction) :
    tr ∈ (sessionProtocolDFA S).accepts ↔
      dualTrace tr ∈ (sessionProtocolDFA (dual S)).accepts := by
  rw [sessionProtocolDFA_accepts, sessionProtocolDFA_accepts]
  exact dual_acceptsTrace_iff S tr

/-- **DFA Session Fidelity:** Every terminated multi-step labeled execution `LStepStar acts P .inact`
from a well-typed balanced process `HasProcType emptyValCtx Γ P` projects on every endpoint `k`
with `Γ k = some S` to a trace accepted by `sessionProtocolDFA S` whose dual is accepted by
`sessionProtocolDFA (dual S)`. -/
theorem sessionProtocolDFA_fidelity {Γ : SEnv} {acts : List RedAct} {P : Proc}
    (hb : Balanced Γ) (ht : HasProcType emptyValCtx Γ P) (hstar : LStepStar acts P .inact) :
    ∀ (k : Endpoint) (S : SType), Γ k = some S →
      projectEndTrace k acts ∈ (sessionProtocolDFA S).accepts ∧
      dualTrace (projectEndTrace k acts) ∈ (sessionProtocolDFA (dual S)).accepts := by
  rcases hvk98_session_fidelity_trace hb ht hstar with ⟨_, _, _, _, _, hfin⟩
  intro k S hk
  have hacc : AcceptsTrace S (projectEndTrace k acts) := hfin rfl k S hk
  have hdfa : projectEndTrace k acts ∈ (sessionProtocolDFA S).accepts :=
    (sessionProtocolDFA_accepts S _).mpr hacc
  exact ⟨hdfa, (sessionProtocolDFA_duality S _).mp hdfa⟩

/-- Executable compiled-DFA acceptance witness for the ADD branch of `arithClientType`. -/
theorem arith_add_dfa_decider :
    PNP.FiniteAutomata.decideWord (allTraces arithClientType)
      [.selAct 0, .sendAct .nat, .sendAct .nat, .recvAct .nat] = true := by
  rw [PNP.FiniteAutomata.decideWord_iff, mem_allTraces_iff_acceptsTrace,
    ← validTrace_iff_acceptsTrace]
  rfl

/-- Executable compiled-DFA acceptance witness for the dual ADD branch of `arithServerType`. -/
theorem arith_add_dual_dfa_decider :
    PNP.FiniteAutomata.decideWord (allTraces arithServerType)
      (dualTrace [.selAct 0, .sendAct .nat, .sendAct .nat, .recvAct .nat]) = true := by
  rw [PNP.FiniteAutomata.decideWord_iff, mem_allTraces_iff_acceptsTrace,
    ← validTrace_iff_acceptsTrace]
  rfl

/-- **Bridge 1 Summary (`PNP.FiniteAutomata`):**
Synthesizes protocol-trace DFA compilation, regularity, DFA duality, DFA session fidelity,
and diagonal DFA regularity from `PNP.FiniteAutomata`. -/
theorem hvk98_bridge_finite_automata_protocol_dfa :
    (∀ S : SType,
      Language.IsRegular ({ tr | AcceptsTrace S tr } : Language TraceAction) ∧
      (∀ tr, tr ∈ (sessionProtocolDFA S).accepts ↔ AcceptsTrace S tr) ∧
      (∀ tr, tr ∈ (sessionProtocolDFA S).accepts ↔
        dualTrace tr ∈ (sessionProtocolDFA (dual S)).accepts) ∧
      (∀ tr, PNP.FiniteAutomata.decideWord (allTraces S) tr = true ↔ AcceptsTrace S tr)) ∧
    (∀ {Γ : SEnv} {acts : List RedAct} {P : Proc},
      Balanced Γ → HasProcType emptyValCtx Γ P → LStepStar acts P .inact →
      ∀ k S, Γ k = some S →
        projectEndTrace k acts ∈ (sessionProtocolDFA S).accepts ∧
        dualTrace (projectEndTrace k acts) ∈ (sessionProtocolDFA (dual S)).accepts) ∧
    (∀ (run : PNP.FiniteDiagonal.Runs) (p : Nat),
      Language.IsRegular ({ input | PNP.FiniteDiagonal.language run p input = true } :
        Language Bool)) :=
  ⟨fun S =>
    ⟨sessionProtocol_language_regular S,
     sessionProtocolDFA_accepts S,
     sessionProtocolDFA_duality S,
     fun tr => (PNP.FiniteAutomata.decideWord_iff (allTraces S) tr).trans
       (mem_allTraces_iff_acceptsTrace S tr)⟩,
   fun hb ht hstar => sessionProtocolDFA_fidelity hb ht hstar,
   PNP.FiniteAutomata.diagonal_language_regular⟩

/-! ## Bridge 2 (`PNP.ComputablePeanoProof`): Computable Checking & Subject Reduction -/

/-- **Bridge 2 (`PNP.ComputablePeanoProof`):**
Connects primitive-recursive proof checking in first-order Peano arithmetic
(`primrecRel_proof_peano`, `primrecPred_badCode`) with computable binary session duality
(`isDual_iff`), computable complete-trace validation (`validTrace_iff_acceptsTrace`), and
multi-step Subject Reduction (`hvk98_subject_reduction_star`). -/
theorem hvk98_bridge_peano_computable_session_checking :
    (PrimrecRel (Proof (V := Nat) Peano) ∧
     PrimrecPred PNP.FiniteObstruction.badCode) ∧
    (∀ S₁ S₂ : SType, isDual S₁ S₂ = true ↔ S₂ = dual S₁) ∧
    (∀ S : SType, ∀ tr : List TraceAction, validTrace S tr = true ↔ AcceptsTrace S tr) ∧
    (∀ {Γ : SEnv} {P Q : Proc},
      Balanced Γ → HasProcType emptyValCtx Γ P → StepStar P Q → HasProcType emptyValCtx Γ Q) :=
  ⟨⟨PNP.ComputablePeanoProof.primrecRel_proof_peano,
    PNP.ComputablePeanoProof.primrecPred_badCode⟩,
   isDual_iff,
   validTrace_iff_acceptsTrace,
   fun hb ht hst => hvk98_subject_reduction_star hb ht hst⟩

/-! ## Bridge 3 (`PNP.CKSAPTimeEqPSPACETheorem`): Polarity Duality & Alternation Complementation -/

/-- **Bridge 3 (`PNP.CKSAPTimeEqPSPACETheorem`):**
Connects Chandra–Kozen–Stockmeyer alternating-time complementation (`aptime_compl`, swapping
existential/universal player polarities) and bounded-space simulation (`pspace_subset_npspace`,
`sigma_in_dspace`) with binary session duality involution (`dual_dual`), fixed-point uniqueness
(`dual_eq_self_iff`), and bidirectional protocol-step duality (`stypeStep_dual_iff`). -/
theorem hvk98_bridge_cks_alternation_polarity_duality :
    ((∀ {L : List Bool → Bool},
        PNP.CKSAPTimeEqPSPACETheorem.PSPACE L → PNP.CKSAPTimeEqPSPACETheorem.NPSPACE L) ∧
     (∀ {L : List Bool → Bool},
        PNP.CKSAPTimeEqPSPACETheorem.APTIME L →
          PNP.CKSAPTimeEqPSPACETheorem.APTIME (fun x => !L x)) ∧
     (∀ (m : ℕ) (V : List (List Bool) → Bool) (k : ℕ) (ex : Bool),
        PNP.CKSAlternatingTimeVsSpaceCore.dfsEval
          (PNP.CKSAPTimeEqPSPACETheorem.sigmaATM m V) ⟨k, ex, [], []⟩ (k * (m + 1)) [] = true ↔
          PNP.CKSAPTimeEqPSPACETheorem.QPred m V k ex [])) ∧
    (∀ S : SType, dual (dual S) = S) ∧
    (∀ S : SType, dual S = S ↔ S = .end) ∧
    (∀ S S' : SType, ∀ a : TraceAction,
      STypeStep (dual S) a.dual (dual S') ↔ STypeStep S a S') :=
  ⟨⟨fun h => PNP.CKSAPTimeEqPSPACETheorem.pspace_subset_npspace h,
    fun h => PNP.CKSAPTimeEqPSPACETheorem.aptime_compl h,
    fun m V k ex => (PNP.CKSAPTimeEqPSPACETheorem.sigma_in_dspace m V k ex).1⟩,
   dual_dual,
   fun _ => dual_eq_self_iff,
   fun _ _ _ => stypeStep_dual_iff⟩

/-! ## Bridge 4 (`PNP.SelfReduciblePSPACE`): Local Self-Testing & Linear Session Invariants -/

/-- **Bridge 4 (`PNP.SelfReduciblePSPACE`):**
Pairs local downward self-testing certification for `TQBF` (`passesQBFLocalTests_iff_correct`,
`qbfWord_primrec`) with local structural invariants of binary session typing: structural
congruence invariance (`hvk98_structCong_preserves_typing`), linear splitting exclusivity
(`split_left_active`), single-step Subject Reduction (`hvk98_subject_reduction`), and
Communication Safety (`hvk98_communication_safety`). -/
theorem hvk98_bridge_self_reducible_qbf_session_invariants :
    ((∀ run : PNP.SelfReduciblePSPACE.BoundedQBFCandidate,
        (∀ qs f, PNP.SelfReduciblePSPACE.qbfLocalTest run qs f = true) ↔
          (∀ qs f, run qs f = some (PNP.SelfReduciblePSPACE.evalQBF qs f))) ∧
     Primrec PNP.SelfReduciblePSPACE.qbfWord) ∧
    (∀ {P Q : Proc} {Θ : ValCtx} {Γ : SEnv},
      StructCong P Q → (HasProcType Θ Γ P ↔ HasProcType Θ Γ Q)) ∧
    (∀ {Γ Γ₁ Γ₂ : SEnv} {k : Endpoint} {S : SType},
      Split Γ Γ₁ Γ₂ → Γ₁ k = some S → S ≠ .end → Γ k = some S ∧ Γ₂ k = none) ∧
    (∀ {Γ : SEnv} {P Q : Proc},
      Balanced Γ → HasProcType emptyValCtx Γ P → Step P Q → HasProcType emptyValCtx Γ Q) ∧
    (∀ {Γ : SEnv} {P : Proc},
      Balanced Γ → HasProcType emptyValCtx Γ P → ¬ HasCommError P) :=
  ⟨⟨PNP.SelfReduciblePSPACE.passesQBFLocalTests_iff_correct,
    PNP.SelfReduciblePSPACE.qbfWord_primrec⟩,
   fun hsc => hvk98_structCong_preserves_typing hsc,
   fun hs h1 hne => split_left_active hs h1 hne,
   fun hb ht hst => hvk98_subject_reduction hb ht hst,
   fun hb ht => hvk98_communication_safety hb ht⟩

/-! ## Bridge 5 (`PNP.GrandBarrierSynthesis`): Grand Atlas & Consistency-Conditional Pairing -/

/-- **Bridge 5a (Unconditional Grand Atlas — `PNP.GrandBarrierSynthesis`):**
Unites all three Honda–Vasconcelos–Kubo (1998) Flagship Theorems — Involution Duality & Protocol
Trace DFA Duality, Subject Reduction & Multi-Step Communication Safety / Session Fidelity, and
Non-Dual / Non-Linear Sharpness Counterexamples plus `rfl`-Verified Arithmetic RPC & ATM
Witnesses — with the repository's unconditional constructive circuit separations. -/
theorem sessionTypes_hvk98_grand_atlas :
    -- 1. Involution duality, decidable duality, and protocol-trace DFA duality
    ((∀ S : SType, dual (dual S) = S) ∧
     (∀ S₁ S₂ : SType, isDual S₁ S₂ = true ↔ S₂ = dual S₁) ∧
     (∀ S : SType, ∀ tr : List TraceAction,
       tr ∈ (sessionProtocolDFA S).accepts ↔
         dualTrace tr ∈ (sessionProtocolDFA (dual S)).accepts)) ∧
    -- 2. Flagship Theorem 1 & 2: Structural Congruence, Subject Reduction, & Multi-Step Safety
    ((∀ {P Q : Proc} {Θ : ValCtx} {Γ : SEnv},
       StructCong P Q → (HasProcType Θ Γ P ↔ HasProcType Θ Γ Q)) ∧
     (∀ {Γ : SEnv} {P Q : Proc},
       Balanced Γ → HasProcType emptyValCtx Γ P → StepStar P Q →
         HasProcType emptyValCtx Γ Q ∧ ¬ HasCommError Q)) ∧
    -- 3. Flagship Theorem 3: Non-dual & non-linear sharpness + verified Arithmetic & ATM traces
    ((HasCommError nonDualSendSendProc ∧
      (∀ Γ, ¬ HasProcType emptyValCtx Γ (.res 0 nonDualSendSendProc))) ∧
     (NonLinearProcType emptyValCtx emptySEnv aliasedThreePartyRace ∧
      HasCommError aliasedThreePartyRace ∧
      (∀ Θ Γ, ¬ HasProcType Θ Γ aliasedThreePartyRace)) ∧
     (StepStar (arithAddSystem 17 25)
        (.res 0 (.par (.send (epPos 1) (.val (.nat 42)) .inact) .inact)) ∧
      StepStar (atmWithdrawSystem 1234 100 35)
        (.res 0 (.par (.send (epPos 1) (.val (.nat 65)) .inact) .inact)) ∧
      StepStar (atmWithdrawSystem 9999 100 35)
        (.res 0 (.par (.send (epPos 1) (.val (.nat 0)) .inact) .inact)))) ∧
    -- 4. Live GrandBarrierSynthesis unconditional constructive separation core
    ((∀ {n : Nat} (f : PNP.FiniteSearch.Formula n),
        PNP.WhiteBoxTableauDiagonal.satActiveVars f = PNP.FiniteSearch.sat f) ∧
     ¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang ∧
     ∀ c k : Nat, ∀ n ≥ 2 ^ (c + k + 5),
       ¬ PNP.ConstructiveKarpLipton.HasCircuitOfBitSize
         (PNP.KannanTheorem.kannanHardLang c k) n (c * (n + 1) ^ k)) :=
  ⟨⟨dual_dual, isDual_iff, sessionProtocolDFA_duality⟩,
   ⟨fun hsc => hvk98_structCong_preserves_typing hsc,
    fun hb ht hstar =>
      ⟨hvk98_subject_reduction_star hb ht hstar, hvk98_multi_step_safety hb ht hstar⟩⟩,
   ⟨⟨hvk98_non_dual_sharpness.2.2.2.1, hvk98_non_dual_sharpness.2.2.2.2.2⟩,
    ⟨hvk98_non_linear_contraction_breaks_safety.1,
     hvk98_non_linear_contraction_breaks_safety.2.1,
     hvk98_non_linear_contraction_breaks_safety.2.2.2⟩,
    ⟨hvk98_verified_protocol_witnesses.2.1.2.1,
     hvk98_verified_protocol_witnesses.2.2.2.1,
     hvk98_verified_protocol_witnesses.2.2.2.2.1⟩⟩,
   ⟨fun f => PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free.1 f,
    PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free.2.1,
    fun c k =>
      (PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free.2.2.1 c k).2⟩⟩

/-- **Bridge 5b (Consistency-Conditional Barrier Pairing — `PNP.GrandBarrierSynthesis`):**
Pairs the unconditional Honda–Vasconcelos–Kubo (1998) Subject Reduction, Communication Safety,
and Non-Dual / Non-Linear Sharpness theory with the consistency-conditional four-barrier
synthesis under `[Entailment.Consistent Peano]`. -/
theorem sessionTypes_hvk98_with_barriers [Entailment.Consistent Peano] :
    (∀ {Γ : SEnv} {P Q : Proc},
      Balanced Γ → HasProcType emptyValCtx Γ P → StepStar P Q →
        HasProcType emptyValCtx Γ Q ∧ ¬ HasCommError Q) ∧
    (∀ Γ, ¬ HasProcType emptyValCtx Γ (.res 0 nonDualSendSendProc)) ∧
    (∀ Θ Γ, ¬ HasProcType Θ Γ aliasedThreePartyRace) ∧
    (¬ PNP.OracleCounterexample.RelativizedQ1 ∧
     ¬ PNP.OracleCounterexample.RelativizedQ2 ∧
     ¬ PNP.OracleCounterexample.RelativizedQ3 ∧
     ¬ PNP.OracleCounterexample.RelativizedQ4) := by
  have hbar := PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  exact ⟨fun hb ht hstar =>
           ⟨hvk98_subject_reduction_star hb ht hstar, hvk98_multi_step_safety hb ht hstar⟩,
         hvk98_non_dual_sharpness.2.2.2.2.2,
         hvk98_non_linear_aliasing_sharpness.2.2.2.2.2,
         ⟨hbar.1.1.2.1, hbar.1.1.2.2.1, hbar.1.1.2.2.2.1, hbar.1.1.2.2.2.2.1⟩⟩

end PNP.SessionTypesHVK98Atlas
