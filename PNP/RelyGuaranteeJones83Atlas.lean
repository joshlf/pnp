/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.Jones83RelyGuaranteeSemCore
import PNP.Jones83CompositionalProofRulesCore
import PNP.Jones83SoundnessAndLockFreeTheorem
import PNP.ComputablePeanoProof
import PNP.FiniteAutomata
import PNP.CKSAPTimeEqPSPACETheorem
import PNP.SelfReduciblePSPACE
import PNP.GrandBarrierSynthesis

/-!
# Compositional Rely-Guarantee Concurrency Verification (Jones 1983 Atlas)

This capstone atlas synthesizes the complete four-module formalization of Cliff B. Jones's
TOPLAS 1983 landmark (*Tentative steps toward a development method for interfering programs*,
*ACM Transactions on Programming Languages and Systems* **5**(4):596–619, October 1983,
`doi:10.1145/69575.69577`), together with five live structural bridges across the repository's
computability, automata, alternating-complexity, self-reducibility, and barrier infrastructure:

1. **Aczel Program/Environment Trace Semantics (`PNP.Jones83RelyGuaranteeSemCore`):**
   - Concrete shared-memory concurrent `While` language (`AExpr`, `BExpr`, `Cmd`) with `skip`,
     atomic `assign`, hardware `cas`, guarded atomic `await`, `seq`, `if_`, `while_`, and `par`.
   - Aczel-style interleaved traces (`RGStep`, `RGTrace`) distinguishing component transitions
     (`StepKind.prog`) from environment interference (`StepKind.env`), structural decomposition
     lemmas (`rgTrace_split_first_prog`, `rgTrace_seq_split`), and **Aczel parallel trace
     projection** (`rgTrace_par_project`, `ParCoupled`, `ParCoupled.concat_inv`).
   - Unary assertion stability (`Stable`), two-sided relational postcondition stability
     (`StableLeft`, `StableRight`, `StableRel`), semantic quintuple `RGValid`, closed-system
     embedding (`ClosedTrace`, `closedTrace_to_rgTrace`), and computable simulator `execTrace`
     (`execTrace_sound`).
2. **Compositional Rely-Guarantee Proof System (`PNP.Jones83CompositionalProofRulesCore`):**
   - Inductive proof system `RGProof P R G Q c` featuring Jones's strictly compositional
     parallel rule (`RGProof.par`): from `RGProof P R₁ G₁ Q₁ c₁` and `RGProof P R₂ G₂ Q₂ c₂`
     with mutual compatibility `G₁ ⊆ R₂` and `G₂ ⊆ R₁`, deduce
     `RGProof P (R₁ ∩ R₂) (G₁ ∪ G₂) (Q₁ ∩ Q₂) (par c₁ c₂)`.
   - Derived uniform and heterogeneous `n`-thread parallel rules (`rgProof_par_symmetric`,
     `rgProof_parList_uniform`, `rgProof_parN_pos`, `rgProof_parList_hetero`), avoiding the
     quadratic cross-thread proof-outline checks of Owicki–Gries (1976).
   - Defective proof systems (`RGProofNoCompat`, `RGProofUnstablePre`, `RGProofUnstablePost`)
     isolating individual side conditions for sharpness proofs.
3. **Unconditional Soundness, Verified Case Studies, & Sharpness
   (`PNP.Jones83SoundnessAndLockFreeTheorem`):**
   - **Flagship Theorem 1 (`rgProof_sound`, `rgProof_closed_sound`,
     `jones83_soundness_theorem`):** every `RGProof` derivation implies `RGValid` over all
     interleaved Aczel traces, and guarantees `Q σ₀ σ_f` on every terminating closed-system
     execution.
   - **Flagship Theorem 2 (Verified Compositional Case Studies):**
     - Monotonic `2`-thread and `(n + 1)`-thread parallel counters (`parInc2_rgProof`,
       `parIncN_rgProof`) plus an exact auxiliary-variable parallel counter (`auxCounter_rgProof`,
       `auxCounter_exact`: `σ_f x = σ₀ x + 2`).
     - Jones's classic parallel `FINDP` (`findp_rgProof`, `jones83_findp_exact`) computing the
       exact smallest index `k < N` satisfying an arbitrary decidable predicate `pred`.
     - Lock-Free CAS Maximum (`casMax_rgProof`, `jones83_casMax_exact`) computing exact
       `σ_f x = Nat.max (σ₀ x) (Nat.max v₁ v₂)` under all retry interleavings.
   - **Flagship Theorem 3 (`jones83_sharpness_and_traces`):**
     - Counterexamples proving omitting `G₁ ⊆ R₂` (`rg_noCompat_unsound`), `Stable P R`
       (`rg_unstablePre_unsound`), or `StableRight Q R` (`rg_unstablePost_unsound`) destroys
       soundness.
     - Kernel-verified `rfl` concrete Aczel trace witnesses (`demoParIncSummary`,
       `demoFindPSummary`, `demoCasMaxSummary`) lifted into semantic `RGTrace` derivations
       (`demoFindP_rgTrace_witness`, `demoCasMax_rgTrace_witness`).
4. **Five Live Structural Cross-Module Bridges:**
   - **Bridge 1 (`PNP.ComputablePeanoProof`):** connects primitive-recursive proof checking in
     Peano arithmetic (`primrecRel_proof_peano`, `primrecPred_badCode`) with compositional
     Rely-Guarantee soundness and all three side-condition sharpness separations.
   - **Bridge 2 (`PNP.FiniteAutomata`):** instantiates Jones's verified parallel `FINDP`
     directly over finite-list DFA acceptance (`PNP.FiniteAutomata.decideWord`), proving every
     closed execution finds the exact shortest unary word `List.replicate k true ∈ words` below
     `N` (`jones83_bridge_finite_automata_findp`).
   - **Bridge 3 (`PNP.CKSAPTimeEqPSPACETheorem`):** instantiates parallel `FINDP` directly over
     the `Σ_k` alternating Turing machine evaluator `dfsEval (sigmaATM m V)` to locate the exact
     least alternation depth `k < N` satisfying `QPred m V k ex []`, while connecting
     alternating-time/space closure (`pspace_subset_npspace`, `aptime_compl`) with `prog`/`env`
     trace alternation and lock-free CAS verification (`jones83_bridge_cks_alternation_rg`).
   - **Bridge 4 (`PNP.SelfReduciblePSPACE`):** pairs local downward self-testing certification
     for `TQBF` (`passesQBFLocalTests_iff_correct`, `qbfWord_primrec`) with Aczel parallel
     trace projection (`rgTrace_par_project`), non-circular rely/guarantee prefix coupling
     (`rgValid_par_prefix_guarantees`), and exact compositional parallel counter verification.
   - **Bridge 5 (`PNP.GrandBarrierSynthesis`):** unites all three Jones (1983) Flagship
     Theorems and concrete witnesses with the repository's choice-free active-variable SAT
     equivalence and non-uniform circuit lower bound (`unconditional_constructive_separations_choice_free`),
     plus consistency-conditional four-barrier synthesis (`four_barrier_and_escape_route_synthesis`).

## Prior Art & Honest Scope Disclosure

- **Foundations & Existing Mechanizations:** Rely-guarantee concurrency verification was
  introduced by Cliff B. Jones (1981 PhD thesis; 1983 TOPLAS, `doi:10.1145/69575.69577`),
  building on Aczel's program/environment trace semantics and generalizing Owicki and Gries's
  (1976) interference-freedom method. Influential follow-up studies and theorem-prover
  mechanizations include Xu, de Roever, and He (1997) on compositional soundness and
  completeness, Leonor Prensa Nieto's Isabelle/HOL mechanization (`HOL-Rely_Guarantee`, 2003),
  Vafeiadis and Parkinson's RGSep (2007), and subsequent Coq, Isabelle, and Lean rely-guarantee
  and concurrent separation logic frameworks. The present four-module development provides a
  self-contained Lean 4 mechanization of Jones's (1983) compositional proof system and Aczel
  trace soundness integrated with this repository's computability, automata, and complexity
  infrastructure.
- **Scope Notes:**
  - The formalized semantics establishes **partial correctness** and **safety** (guarantee
    conformance along every finite Aczel trace and postcondition satisfaction upon termination);
    liveness/termination under weak or strong fairness (e.g., guaranteeing that a lock-free CAS
    retry loop eventually terminates under unbounded contention) is outside the scope of this
    partial-correctness core.
  - Sequential composition (`RGProof.seq`) and loops (`RGProof.while_`) assume atomic
    expression evaluation for `assign`, `cas`, `if_`, and `while_` guards; fine-grained
    non-atomic expression reads can be modeled by decomposing reads into explicit `assign`
    steps (as illustrated by `old1 := x; cas x old1 ...` in `casMaxThread1`).
  - Relative completeness (e.g., Xu–de Roever–He 1997 with history/auxiliary variables) is
    not formalized here; all three core modules prove soundness, compositional case studies,
    and side-condition sharpness counterexamples directly over core Lean types.

## References

- C. B. Jones, *Tentative steps toward a development method for interfering programs*,
  *ACM Transactions on Programming Languages and Systems* **5**(4):596–619, October 1983,
  `doi:10.1145/69575.69577`.
- S. Owicki and D. Gries, *An axiomatic proof technique for parallel programs I*,
  *Acta Informatica* **6**(4):319–340, 1976.
- Q. Xu, W.-P. de Roever, and J. He, *The rely-guarantee method for verifying shared variable
  concurrent programs*, *Formal Aspects of Computing* **9**(2):149–174, 1997.
- L. Prensa Nieto, *The rely-guarantee method in Isabelle/HOL*, ESOP 2003, LNCS 2618,
  pp. 348–362, 2003 (`HOL-Rely_Guarantee`).
- V. Vafeiadis and M. Parkinson, *A marriage of rely/guarantee and separation logic*,
  CONCUR 2007, LNCS 4703, pp. 256–271, 2007.
-/

set_option autoImplicit false

namespace PNP.RelyGuaranteeJones83Atlas

open PNP.Jones83RelyGuaranteeSemCore
open PNP.Jones83CompositionalProofRulesCore
open PNP.Jones83SoundnessAndLockFreeTheorem
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open FFL.FirstOrder.Arithmetic.Bootstrapping.Arithmetic

/-- **Bridge 1 (`PNP.ComputablePeanoProof`):**
Connects primitive-recursive proof checking in Peano arithmetic (`primrecRel_proof_peano`,
`primrecPred_badCode`) with compositional Rely-Guarantee soundness (`rgProof_sound`,
`rgProof_closed_sound`) and all three side-condition sharpness counterexamples
(`rg_noCompat_unsound`, `rg_unstablePre_unsound`, `rg_unstablePost_unsound`). -/
theorem jones83_bridge_peano_sound_and_sharp :
    (PrimrecRel (Proof (V := Nat) Peano) ∧
     PrimrecPred PNP.FiniteObstruction.badCode) ∧
    (∀ {Var : Type} [DecidableEq Var] (P : Pred Var) (R G Q : Rel Var) (c : Cmd Var),
      RGProof P R G Q c → RGValid P R G Q c) ∧
    ((∃ (P : Pred SharpVar) (R₁ R₂ G₁ G₂ Q₁ Q₂ : Rel SharpVar) (c₁ c₂ : Cmd SharpVar),
        RGProof P R₁ G₁ Q₁ c₁ ∧ RGProof P R₂ G₂ Q₂ c₂ ∧ SubRel G₂ R₁ ∧
        RGProofNoCompat P (RelInter R₁ R₂) (RelUnion G₁ G₂) (RelInter Q₁ Q₂) (.par c₁ c₂) ∧
        ¬ RGValid P (RelInter R₁ R₂) (RelUnion G₁ G₂) (RelInter Q₁ Q₂) (.par c₁ c₂)) ∧
     (∃ (P : Pred SharpVar) (R G Q : Rel SharpVar) (v : SharpVar) (e : AExpr SharpVar),
        StableRel Q R ∧ RGProofUnstablePre P R G Q (.assign v e) ∧
        ¬ RGValid P R G Q (.assign v e)) ∧
     (∃ (P : Pred SharpVar) (R G Q : Rel SharpVar) (v : SharpVar) (e : AExpr SharpVar),
        Stable P R ∧ StableLeft Q R ∧ RGProofUnstablePost P R G Q (.assign v e) ∧
        ¬ RGValid P R G Q (.assign v e))) :=
  ⟨⟨PNP.ComputablePeanoProof.primrecRel_proof_peano,
    PNP.ComputablePeanoProof.primrecPred_badCode⟩,
   fun _ _ _ _ _ h => rgProof_sound h,
   ⟨rg_noCompat_unsound, rg_unstablePre_unsound, rg_unstablePost_unsound⟩⟩

/-- **Bridge 2 (`PNP.FiniteAutomata`):**
Instantiates Jones's verified parallel `FINDP` algorithm directly over the computable
finite-list DFA membership decider `PNP.FiniteAutomata.decideWord`: every terminating closed
execution from `top = N, iEven = 0, iOdd = 1` returns the exact shortest unary word length
`k < N` with `List.replicate k true ∈ words` (or `N` if none exists), paired with regular
language compilation and diagonal DFA regularity. -/
theorem jones83_bridge_finite_automata_findp :
    ((∀ {α : Type} [DecidableEq α] (words : List (List α)),
        Language.IsRegular ({ input | input ∈ words } : Language α) ∧
        ∀ input, PNP.FiniteAutomata.decideWord words input = true ↔ input ∈ words) ∧
     (∀ (run : PNP.FiniteDiagonal.Runs) (p : Nat),
        Language.IsRegular ({ input | PNP.FiniteDiagonal.language run p input = true } :
          Language Bool))) ∧
    (∀ (words : List (List Bool)) (N : ℕ) (σ₀ σ_f : State FindPVar),
      let dfaPred : ℕ → Bool := fun k => PNP.FiniteAutomata.decideWord words (List.replicate k true)
      findpInit N σ₀ →
      ClosedTrace (some (findpProg dfaPred), σ₀) (none, σ_f) →
      σ_f .top ≤ N ∧
      (∀ k < σ_f .top, List.replicate k true ∉ words) ∧
      (σ_f .top < N → List.replicate (σ_f .top) true ∈ words)) := by
  refine ⟨⟨fun words => ⟨PNP.FiniteAutomata.list_language_regular words,
                         PNP.FiniteAutomata.decideWord_iff words⟩,
           PNP.FiniteAutomata.diagonal_language_regular⟩, ?_⟩
  intro words N σ₀ σ_f dfaPred hInit hClosed
  rcases jones83_findp_exact N dfaPred hInit hClosed with ⟨hle, hnone, hhit⟩
  refine ⟨hle, ?_, ?_⟩
  · intro k hk hmem
    have htrue : dfaPred k = true := (PNP.FiniteAutomata.decideWord_iff words _).mpr hmem
    have hfalse : dfaPred k = false := hnone k hk
    rw [htrue] at hfalse
    cases hfalse
  · intro hlt
    exact (PNP.FiniteAutomata.decideWord_iff words _).mp (hhit hlt)

/-- **Bridge 3 (`PNP.CKSAPTimeEqPSPACETheorem`):**
Connects Chandra–Kozen–Stockmeyer alternating-time and bounded-space closure
(`pspace_subset_npspace`, `aptime_compl`, `sigma_in_dspace`) with Aczel `prog`/`env` trace
alternation: instantiates parallel `FINDP` over `dfsEval (sigmaATM m V)` to locate the exact
least alternation depth `k < N` satisfying `QPred m V k ex []`, alongside verified `n`-thread
parallel counters and exact lock-free CAS Maximum. -/
theorem jones83_bridge_cks_alternation_rg :
    ((∀ {L : List Bool → Bool},
        PNP.CKSAPTimeEqPSPACETheorem.PSPACE L → PNP.CKSAPTimeEqPSPACETheorem.NPSPACE L) ∧
     (∀ {L : List Bool → Bool},
        PNP.CKSAPTimeEqPSPACETheorem.APTIME L →
          PNP.CKSAPTimeEqPSPACETheorem.APTIME (fun x => !L x))) ∧
    (∀ (m : ℕ) (V : List (List Bool) → Bool) (ex : Bool) (N : ℕ) (σ₀ σ_f : State FindPVar),
      let atmPred : ℕ → Bool := fun k =>
        PNP.CKSAlternatingTimeVsSpaceCore.dfsEval
          (PNP.CKSAPTimeEqPSPACETheorem.sigmaATM m V) ⟨k, ex, [], []⟩ (k * (m + 1)) []
      findpInit N σ₀ →
      ClosedTrace (some (findpProg atmPred), σ₀) (none, σ_f) →
      σ_f .top ≤ N ∧
      (∀ k < σ_f .top, ¬ PNP.CKSAPTimeEqPSPACETheorem.QPred m V k ex []) ∧
      (σ_f .top < N → PNP.CKSAPTimeEqPSPACETheorem.QPred m V (σ_f .top) ex [])) ∧
    ((∀ n : ℕ, RGValid (fun _ => True) monoRel monoRel
        (fun σ₀ σ_f => σ₀ () + 1 ≤ σ_f ()) (parN (n + 1) incCmd)) ∧
     (∀ (v₁ v₂ : ℕ) (σ₀ σ_f : State CasMaxVar),
        ClosedTrace (some (.par (casMaxThread1 v₁) (casMaxThread2 v₂)), σ₀) (none, σ_f) →
        σ_f .x = Nat.max (σ₀ .x) (Nat.max v₁ v₂))) := by
  refine ⟨⟨fun h => PNP.CKSAPTimeEqPSPACETheorem.pspace_subset_npspace h,
           fun h => PNP.CKSAPTimeEqPSPACETheorem.aptime_compl h⟩, ?_,
          ⟨fun n => rgProof_sound (parIncN_rgProof n),
           fun v₁ v₂ _ _ hc => jones83_casMax_exact v₁ v₂ hc⟩⟩
  intro m V ex N σ₀ σ_f atmPred hInit hClosed
  rcases jones83_findp_exact N atmPred hInit hClosed with ⟨hle, hnone, hhit⟩
  refine ⟨hle, ?_, ?_⟩
  · intro k hk hq
    have htrue : atmPred k = true := (PNP.CKSAPTimeEqPSPACETheorem.sigma_in_dspace m V k ex).1.mpr hq
    have hfalse : atmPred k = false := hnone k hk
    rw [htrue] at hfalse
    cases hfalse
  · intro hlt
    exact (PNP.CKSAPTimeEqPSPACETheorem.sigma_in_dspace m V (σ_f .top) ex).1.mp (hhit hlt)

/-- **Bridge 4 (`PNP.SelfReduciblePSPACE`):**
Pairs local downward self-testing certification for `TQBF` (`passesQBFLocalTests_iff_correct`,
`qbfWord_primrec`) with Jones's compositional local contract certification: Aczel parallel
trace projection (`rgTrace_par_project`), non-circular prefix discharge
(`rgValid_par_prefix_guarantees`), compositional `Par` soundness, and exact auxiliary-variable
parallel counter verification (`auxCounter_exact`). -/
theorem jones83_bridge_self_reducible_local_contracts :
    ((∀ run : PNP.SelfReduciblePSPACE.BoundedQBFCandidate,
        (∀ qs f, PNP.SelfReduciblePSPACE.qbfLocalTest run qs f = true) ↔
          (∀ qs f, run qs f = some (PNP.SelfReduciblePSPACE.evalQBF qs f))) ∧
     Primrec PNP.SelfReduciblePSPACE.qbfWord) ∧
    (∀ {Var : Type} [DecidableEq Var] {c₁ c₂ : Cmd Var} {oc_f : Option (Cmd Var)}
      {σ₀ σ_f : State Var} {tr : List (TraceEvent Var)},
      RGTrace (some (.par c₁ c₂), σ₀) tr (oc_f, σ_f) →
      ∃ (oc₁' oc₂' : Option (Cmd Var)) (tr₁ tr₂ : List (TraceEvent Var)),
        oc_f = parCtrl oc₁' oc₂' ∧
        RGTrace (some c₁, σ₀) tr₁ (oc₁', σ_f) ∧
        RGTrace (some c₂, σ₀) tr₂ (oc₂', σ_f) ∧
        ParCoupled tr tr₁ tr₂) ∧
    (∀ {Var : Type} [DecidableEq Var] (P : Pred Var) (R₁ R₂ G₁ G₂ Q₁ Q₂ : Rel Var)
      (c₁ c₂ : Cmd Var),
      RGProof P R₁ G₁ Q₁ c₁ → RGProof P R₂ G₂ Q₂ c₂ →
      SubRel G₁ R₂ → SubRel G₂ R₁ →
      RGValid P (RelInter R₁ R₂) (RelUnion G₁ G₂) (RelInter Q₁ Q₂) (.par c₁ c₂)) ∧
    (∀ σ₀ σ_f : State AuxCounterVar,
      (σ₀ .d1 = 0 ∧ σ₀ .d2 = 0) →
      ClosedTrace (some (.par auxInc1 auxInc2), σ₀) (none, σ_f) →
      σ_f .x = σ₀ .x + 2) :=
  ⟨⟨PNP.SelfReduciblePSPACE.passesQBFLocalTests_iff_correct,
    PNP.SelfReduciblePSPACE.qbfWord_primrec⟩,
   fun htr => rgTrace_par_project htr,
   fun _ _ _ _ _ _ _ _ _ h₁ h₂ hc₁ hc₂ => rgProof_sound (.par h₁ h₂ hc₁ hc₂),
   fun _ _ hInit hClosed => auxCounter_exact hInit hClosed⟩

/-- **Bridge 5a (Unconditional Grand Atlas — `PNP.GrandBarrierSynthesis`):**
Unites all three Jones (1983) Flagship Theorems (unconditional Aczel & closed-system soundness,
verified compositional counters / `FINDP` / lock-free CAS Maximum, and compatibility/stability
sharpness counterexamples + concrete `rfl` trace witnesses) with the repository's choice-free
active-variable SAT equivalence and constructive non-uniform circuit lower bound. -/
theorem relyGuarantee_jones83_grand_atlas :
    -- 1. Flagship Theorem 1: Unconditional Aczel trace soundness & closed-system soundness
    (∀ {Var : Type} [DecidableEq Var] (P : Pred Var) (R G Q : Rel Var) (c : Cmd Var),
      RGProof P R G Q c →
      RGValid P R G Q c ∧
      ∀ σ₀ σ_f, P σ₀ → ClosedTrace (some c, σ₀) (none, σ_f) → Q σ₀ σ_f) ∧
    -- 2. Flagship Theorem 2: Verified monotonic/exact counters, parallel `FINDP`, & CAS Maximum
    ((∀ n : ℕ, RGProof (fun _ => True) monoRel monoRel
        (fun σ₀ σ_f => σ₀ () + 1 ≤ σ_f ()) (parN (n + 1) incCmd)) ∧
     (∀ σ₀ σ_f : State AuxCounterVar,
        (σ₀ .d1 = 0 ∧ σ₀ .d2 = 0) →
        ClosedTrace (some (.par auxInc1 auxInc2), σ₀) (none, σ_f) →
        σ_f .x = σ₀ .x + 2) ∧
     (∀ (N : ℕ) (pred : ℕ → Bool) (σ₀ σ_f : State FindPVar),
        findpInit N σ₀ →
        ClosedTrace (some (findpProg pred), σ₀) (none, σ_f) →
        σ_f .top ≤ N ∧ (∀ k < σ_f .top, pred k = false) ∧
        (σ_f .top < N → pred (σ_f .top) = true)) ∧
     (∀ (v₁ v₂ : ℕ) (σ₀ σ_f : State CasMaxVar),
        ClosedTrace (some (.par (casMaxThread1 v₁) (casMaxThread2 v₂)), σ₀) (none, σ_f) →
        σ_f .x = Nat.max (σ₀ .x) (Nat.max v₁ v₂))) ∧
    -- 3. Flagship Theorem 3: Sharpness counterexamples & kernel-verified Aczel traces
    ((∃ (P : Pred SharpVar) (R₁ R₂ G₁ G₂ Q₁ Q₂ : Rel SharpVar) (c₁ c₂ : Cmd SharpVar),
        RGProof P R₁ G₁ Q₁ c₁ ∧ RGProof P R₂ G₂ Q₂ c₂ ∧ SubRel G₂ R₁ ∧
        RGProofNoCompat P (RelInter R₁ R₂) (RelUnion G₁ G₂) (RelInter Q₁ Q₂) (.par c₁ c₂) ∧
        ¬ RGValid P (RelInter R₁ R₂) (RelUnion G₁ G₂) (RelInter Q₁ Q₂) (.par c₁ c₂)) ∧
     (∃ (P : Pred SharpVar) (R G Q : Rel SharpVar) (v : SharpVar) (e : AExpr SharpVar),
        StableRel Q R ∧ RGProofUnstablePre P R G Q (.assign v e) ∧
        ¬ RGValid P R G Q (.assign v e)) ∧
     (∃ (P : Pred SharpVar) (R G Q : Rel SharpVar) (v : SharpVar) (e : AExpr SharpVar),
        Stable P R ∧ StableLeft Q R ∧ RGProofUnstablePost P R G Q (.assign v e) ∧
        ¬ RGValid P R G Q (.assign v e)) ∧
     demoParIncSummary = some (true, [2], 2) ∧
     demoFindPSummary = some (true, [3, 4, 3], 17) ∧
     demoCasMaxSummary = some (true, [7, 5, 1, 2, 1], 13)) ∧
    -- 4. Semantic `RGTrace` lifts of the concrete `FINDP` and CAS Maximum retry witnesses
    ((∃ (σ_f : State FindPVar) (tr : List (TraceEvent FindPVar)),
        RGTrace (some (findpProg demoFindPPred), demoFindPInit) tr (none, σ_f) ∧
        σ_f .top = 3 ∧ tr.length = 17) ∧
     (∃ (σ_f : State CasMaxVar) (tr : List (TraceEvent CasMaxVar)),
        RGTrace (some (.par (casMaxThread1 7) (casMaxThread2 5)), demoCasMaxInit) tr (none, σ_f) ∧
        σ_f .x = 7 ∧ σ_f .old1 = 5 ∧ σ_f .done1 = 1 ∧ σ_f .done2 = 1 ∧ tr.length = 13)) ∧
    -- 5. Live GrandBarrierSynthesis choice-free active-variable SAT & circuit lower bound
    ((∀ {n : Nat} (f : PNP.FiniteSearch.Formula n),
        PNP.WhiteBoxTableauDiagonal.satActiveVars f = PNP.FiniteSearch.sat f) ∧
     ¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang) :=
  ⟨fun _ _ _ _ _ h => ⟨rgProof_sound h, fun _ _ hP hc => rgProof_closed_sound h hP hc⟩,
   ⟨parIncN_rgProof,
    fun _ _ hInit hc => auxCounter_exact hInit hc,
    fun N pred _ _ hInit hc => jones83_findp_exact N pred hInit hc,
    fun v₁ v₂ _ _ hc => jones83_casMax_exact v₁ v₂ hc⟩,
   jones83_sharpness_and_traces,
   ⟨demoFindP_rgTrace_witness, demoCasMax_rgTrace_witness⟩,
   ⟨PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free.1,
    PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free.2.1⟩⟩

/-- **Bridge 5b (Consistency-Conditional Barrier Pairing — `PNP.GrandBarrierSynthesis`):**
Pairs compositional Rely-Guarantee soundness (`rgProof_sound`) with the repository's
consistency-conditional four-barrier synthesis under `[Entailment.Consistent Peano]`. -/
theorem relyGuarantee_jones83_with_barriers [Entailment.Consistent Peano] :
    (∀ {Var : Type} [DecidableEq Var] (P : Pred Var) (R G Q : Rel Var) (c : Cmd Var),
      RGProof P R G Q c → RGValid P R G Q c) ∧
    (¬ PNP.OracleCounterexample.RelativizedQ1 ∧
     ¬ PNP.OracleCounterexample.RelativizedQ2 ∧
     ¬ PNP.OracleCounterexample.RelativizedQ3 ∧
     ¬ PNP.OracleCounterexample.RelativizedQ4) := by
  have hbar := PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  exact ⟨fun _ _ _ _ _ h => rgProof_sound h,
         ⟨hbar.1.1.2.1, hbar.1.1.2.2.1, hbar.1.1.2.2.2.1, hbar.1.1.2.2.2.2.1⟩⟩

end PNP.RelyGuaranteeJones83Atlas
