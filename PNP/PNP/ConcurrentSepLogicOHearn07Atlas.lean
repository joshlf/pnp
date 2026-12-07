/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.OH07ParallelHeapAndPermCore
import PNP.OH07ConcurrentSepLogicCore
import PNP.OH07DataRaceFreedomAndBufferTheorem
import PNP.ComputablePeanoProof
import PNP.FiniteAutomata
import PNP.CKSAPTimeEqPSPACETheorem
import PNP.SelfReduciblePSPACE
import PNP.GrandBarrierSynthesis

/-!
# Concurrent Separation Logic, Ownership Transfer, and Data-Race Freedom (O'Hearn 2007 Atlas)

This capstone atlas synthesizes the complete four-module Lean 4 formalization of
Peter W. O'Hearn (*Resources, concurrency, and local reasoning*, *Theoretical Computer Science*
**375**(1–3):271–307, May 2007, `doi:10.1016/j.tcs.2006.12.035`) together with fractional
permissions (Bornat–Calcagno–O'Hearn–Parkinson 2005), Vafeiadis-style operational soundness
(2011), Producer–Consumer dynamic ownership transfer, concurrent read-sharing, Reynolds'
imprecise-invariant sharpness counterexample, and five live cross-module bridges across the
repository:

1. **Fractional-Permission Heap PCM & Precise Assertions (`PNP.OH07ParallelHeapAndPermCore`):**
   - Rational permission algebra `Perm` in `(0, 1]` with `full = 1`, `half = 1/2`, arbitrary
     halving (`Perm.halve`), write-exclusivity (`not_permCompat_full_left`), and concurrent
     read-sharing (`permAdd_half_half`).
   - Finite-domain partial heaps `PHeap` forming a cancellative, positive partial commutative
     monoid (`heapAdd_comm`, `heapAdd_assoc_left`, `heapAdd_cancel_left`, `heapAdd_pos`,
     `heapAdd_full_left_none`, `heapAdd_singleton_half_half`) with permission erasure
     `PHeap.erasePerm : PHeap → Mem`.
   - Precision theory (`Precise`, `precise_emp`, `precise_ptsTo`, `precise_sepConj`,
     `precise_iterSep`, `precise_disjoint_or`, `precise_exists_ptsTo_chain`), O'Hearn's precise
     distributivity theorem (`precise_sepConj_and_distrib`), and the imprecision witness
     `not_precise_emp_or_ptsTo`.
2. **Concurrent Pointer Language & Operational Soundness (`PNP.OH07ConcurrentSepLogicCore`):**
   - Concurrent pointer language `CCmd` with `lookup`, `mutate`, `alloc`, `dispose`, parallel
     composition `par`, and conditional critical regions `withLock` / runtime `inLock`.
   - Interleaving small-step semantics `CStep` / `CStepStar` over concrete permission-erased
     memories `Mem`, with explicit operational `HasRace` (detecting write–write and write–read
     races while permitting concurrent reads) and `MemFault` (dangling heap access).
   - Inductive CSL proof system `CSLHoare` (`CSL-Frame`, `CSL-Par`, `CSL-With`, `CSL-Exists`,
     `CSL-Disj`, and precision-gated `CSL-Conj`) and **Flagship Theorem 1**
     (`ohearn07_csl_soundness`): Vafeiadis operational soundness establishing memory safety,
     Data-Race Freedom (DRF), and partial-correctness postconditions across all interleavings.
3. **Producer–Consumer Ownership Transfer, Fractional Read-Sharing, and Sharpness
   (`PNP.OH07DataRaceFreedomAndBufferTheorem`):**
   - **Flagship Theorem 2A (`ohearn07_prodCons_ownership_transfer`):** O'Hearn (2007 §4) 1-slot
     bounded buffer with precise invariant `bufInv := (full = 0 ∧ emp) ∨ (full = 1 ∧ ∃ p v,
     buf ↦ p ∗ p ↦ v)`, proving dynamic pointer ownership transfer from Producer to Consumer
     with zero memory faults, zero data races, and exact zero-leak empty-memory termination
     (`s' varFull = 0 ∧ m' = emptyMem`).
   - **Flagship Theorem 2B (`ohearn07_parRead_fractional_sharing`):** Splitting `full = half + half`
     across `x := [l] ‖ y := [l]`, proving concurrent read-sharing succeeds race-free and
     recombines to `l ↦_full v`.
   - **Flagship Theorem 3 (`ohearn07_sharpness_imprecise_and_races`):** Reynolds' imprecise
     resource-invariant counterexample (`badInv := emp ∨ (0 ↦ 0)`) showing `CSLHoareUnrestricted`
     (omitting `PreciseLockEnv` on `conj`) derives an unsatisfiable postcondition on a terminating
     2-step program, alongside write–write and write–read data-race underivability witnesses and
     kernel-checked `rfl`/`decide` concrete interleaving traces (`trace_prodCons_verified`,
     `trace_parRead_both_interleavings_verified`, `witness_writeWriteRace_decide`).
4. **Five Live Cross-Module Bridges:**
   - **Bridge 1 (`PNP.ComputablePeanoProof`):** Pairs primitive-recursive Peano proof checking
     (`primrecRel_proof_peano`, `primrecPred_badCode`) with CSL's syntactic proof rules,
     operational soundness (`ohearn07_csl_soundness`), race underivability, and precision sharpness.
   - **Bridge 2 (`PNP.FiniteAutomata`):** Formalizes single-lock mutual-exclusion acquire/release
     alternation as a 3-state `DFA Bool (Option Bool)` (`lockProtocolDFA`, proving balanced
     acquire–release safety and double-acquire sink rejection), compiles encoded concurrent
     interleaving schedules via `FiniteAutomata.compile` / `decideWord_iff`, and pairs them with
     Producer–Consumer and fractional read-sharing soundness.
   - **Bridge 3 (`PNP.CKSAPTimeEqPSPACETheorem`):** Contrasts CSL's universal safety across
     exponentially many concurrent thread interleavings with Chandra–Kozen–Stockmeyer alternating
     Turing machine simulations (`pspace_subset_npspace`, `aptime_compl`, `sigma_in_dspace`,
     `qbfATM_eval`).
   - **Bridge 4 (`PNP.SelfReduciblePSPACE`):** Pairs local downward self-testing certification for
     `TQBF` (`passesQBFLocalTests_iff_correct`, `decodeQBF_encodeQBF`, `qbfWord_primrec`) with
     O'Hearn's local reasoning via precise distributivity (`precise_sepConj_and_distrib`) and
     Reynolds' non-precise conjunction failure.
   - **Bridge 5 (`PNP.GrandBarrierSynthesis`):** Unites all three O'Hearn (2007) Flagship Theorems
     and kernel-checked interleaving witnesses with the repository's unconditional constructive
     complexity separations (`concurrentSepLogic_ohearn07_grand_atlas`) and consistency-conditional
     four-barrier synthesis (`concurrentSepLogic_ohearn07_with_barriers`).

## Prior Art & Honest Scope Disclosure

- **Foundations & Mechanized Prior Art:** Concurrent Separation Logic was introduced by
  Peter W. O'Hearn (CONCUR 2004; TCS 2007), with action-trace denotational soundness by Stephen
  Brookes (TCS 2007), fractional permissions by Bornat–Calcagno–O'Hearn–Parkinson (POPL 2005),
  and simplified operational soundness by Viktor Vafeiadis (CONCUR 2011). Major mechanized CSL
  and higher-order concurrent separation logic frameworks include Iris (Coq), Verified Software
  Toolchain (VST, Coq), Viktor Vafeiadis's original Isabelle/HOL operational CSL soundness
  formalization, and Lean 4 separation-logic libraries. The present four-module development
  provides a self-contained Lean 4 formalization of fractional-permission CSL, Vafeiadis
  operational soundness, DRF, O'Hearn's 1-slot buffer, and Reynolds' precision counterexample
  integrated directly with the repository's computability, automata, and complexity modules.
- **Scope Notes:**
  - Locks form a static duplicate-free environment `LockEnv` with statically declared resource
    invariants and owned variables (matching O'Hearn 2007 §4–§7 and Vafeiadis 2011); dynamic lock
    allocation (`newlock`/`freelock`), higher-order storable locks, and Brookes's action-trace
    denotational semantics are outside the scope of this four-module development.
  - Soundness proves partial correctness, memory safety, and Data-Race Freedom across all finite
    interleavings (`CStepStar`), not termination or deadlock freedom.
  - Concrete interleaving traces (`trace_prodCons_rfl`, `trace_parRead_LR_rfl`,
    `trace_parRead_RL_rfl`) and race witnesses (`witness_writeWriteRace_decide`,
    `witness_writeReadRace_decide`) are kernel-checked by `rfl` and `decide`.

## References

- P. W. O'Hearn, *Resources, concurrency, and local reasoning*, *Theoretical Computer Science*
  **375**(1–3):271–307, May 2007, `doi:10.1016/j.tcs.2006.12.035`.
- S. Brookes, *A semantics for concurrent separation logic*, *Theoretical Computer Science*
  **375**(1–3):227–270, May 2007.
- R. Bornat, C. Calcagno, P. W. O'Hearn, and M. J. Parkinson, *Permission accounting in
  separation logic*, POPL 2005, pp. 259–270, 2005.
- V. Vafeiadis, *Concurrent separation logic and operational semantics*, MFPS XXVII / ENTCS
  **276**:335–351, 2011.
-/

namespace PNP.ConcurrentSepLogicOHearn07Atlas

open PNP.OH07ParallelHeapAndPermCore
open PNP.OH07ConcurrentSepLogicCore
open PNP.OH07DataRaceFreedomAndBufferTheorem
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open FFL.FirstOrder.Arithmetic.Bootstrapping.Arithmetic

/-! ## Section 1: Bridge 1 — `PNP.ComputablePeanoProof` (Syntactic Derivability & Soundness) -/

/-- **Bridge 1 (`ohearn07_bridge_peano_proof_systems`):**
Pairs primitive-recursive Peano arithmetic proof checking (`primrecRel_proof_peano`,
`primrecPred_badCode`) with Concurrent Separation Logic's syntactic derivation system
(`ohearn07_csl_soundness`), proving that CSL derivations guarantee operational memory safety and
Data-Race Freedom while excluding racy parallel writes (`writeWriteRace_underivable`) and showing
the exact soundness failure when precision is dropped from `CSL-Conj`. -/
theorem ohearn07_bridge_peano_proof_systems :
    (PrimrecRel (Proof (V := Nat) Peano) ∧
     PrimrecPred PNP.FiniteObstruction.badCode) ∧
    (∀ {Γ : LockEnv} {P Q : SAssn} {c : CCmd},
      CSLHoare Γ [] P c Q →
      ∀ {s₀ : Store} {h₀ h_J0 h_tot0 : PHeap},
        P s₀ h₀ → iterSep Γ.locks Γ.inv s₀ h_J0 → HeapAdd h₀ h_J0 h_tot0 →
        ∀ {c' : CCmd} {s' : Store} {m' : Mem} {L' : LockState},
          CStepStar c s₀ h_tot0.erasePerm lockFreeAll c' s' m' L' →
          ¬ MemFault c' s' m' ∧ ¬ HasRace c' s') ∧
    (∀ (l : Loc) (v : Val) (Q : SAssn),
      ¬ CSLHoare emptyLockEnv [] (ptsTo Perm.full (.lit l) (.lit v))
          (writeWriteRaceCmd l) Q) ∧
    (¬ PreciseLockEnv badLockEnv ∧
      CSLHoareUnrestricted badLockEnv []
        (ptsTo Perm.full (.lit 0) (.lit 0))
        (.withLock 0 .btrue .skip)
        (assnAnd (ptsTo Perm.full (.lit 0) (.lit 0)) assnEmp)) := by
  refine ⟨⟨PNP.ComputablePeanoProof.primrecRel_proof_peano,
           PNP.ComputablePeanoProof.primrecPred_badCode⟩,
          fun hderiv _ _ _ _ hP hJ0 hadd0 _ _ _ _ hreach =>
            let h := ohearn07_csl_soundness hderiv hP hJ0 hadd0 hreach
            ⟨h.1, h.2.1⟩,
          writeWriteRace_underivable,
          ⟨not_preciseLockEnv_badLockEnv, reynolds_unrestricted_absurd_deriv⟩⟩

/-! ## Section 2: Bridge 2 — `PNP.FiniteAutomata` (Lock Protocol DFA & Regular Schedules) -/

/-- Single-lock mutual-exclusion transition step on `Option Bool`:
    `some false` = lock free, `some true` = lock held, `none` = protocol violation sink
    (double-acquire or releasing an unheld lock). Input `true` = acquire, `false` = release. -/
def lockProtocolStep : Option Bool → Bool → Option Bool
  | some false, true => some true
  | some true, false => some false
  | _, _ => none

/-- Three-state deterministic finite automaton recognizing balanced acquire–release lock traces
    that start and end with the lock free and never double-acquire or double-release. -/
def lockProtocolDFA : DFA Bool (Option Bool) where
  step := lockProtocolStep
  start := some false
  accept := {some false}

/-- Once `lockProtocolDFA` enters the violation sink `none`, every extension remains rejected. -/
theorem lockProtocolDFA_sink (w : List Bool) :
    lockProtocolDFA.evalFrom none w = none := by
  induction w with
  | nil => rfl
  | cons a tl ih => simpa [DFA.evalFrom, lockProtocolDFA, lockProtocolStep] using ih

/-- A balanced acquire–release pair `[true, false]` returns `lockProtocolDFA` to `some false`
    (accepted), whereas a double-acquire `[true, true]` drops immediately to the violation sink. -/
theorem lockProtocolDFA_balanced_vs_double :
    [true, false] ∈ lockProtocolDFA.accepts ∧
    [true, false, true, false] ∈ lockProtocolDFA.accepts ∧
    lockProtocolDFA.evalFrom (some false) [true, true] = none := by
  refine ⟨rfl, rfl, rfl⟩

/-- Binary encoding of a scheduler action (`false` = left/head thread step, `true` = right thread). -/
def encodeStepAction : StepAction → Bool
  | .parR _ => true
  | _ => false

/-- Encode a concrete concurrent schedule as a binary interleaving word. -/
def encodeSchedule (tr : List StepAction) : List Bool :=
  tr.map encodeStepAction

/-- **Bridge 2 (`ohearn07_bridge_finite_automata_lock_dfa`):**
Unites the 3-state mutual-exclusion lock-protocol DFA (`lockProtocolDFA_balanced_vs_double`,
`lockProtocolDFA_sink`), exact DFA compilation of finite concurrent interleaving schedule sets
(`FiniteAutomata.compile`, `decideWord_iff`, `list_language_regular`) instantiated on the
Producer–Consumer and fractional read-sharing schedules, and both Flagship Theorem 2 soundness
guarantees (`ohearn07_prodCons_ownership_transfer`, `ohearn07_parRead_fractional_sharing`). -/
theorem ohearn07_bridge_finite_automata_lock_dfa :
    let benchSchedules : List (List Bool) :=
      [encodeSchedule prodConsSchedule,
       encodeSchedule parReadScheduleLR,
       encodeSchedule parReadScheduleRL]
    ([true, false] ∈ lockProtocolDFA.accepts ∧
     lockProtocolDFA.evalFrom (some false) [true, true] = none ∧
     ∀ w : List Bool, lockProtocolDFA.evalFrom none w = none) ∧
    (Language.IsRegular ({ w | w ∈ benchSchedules } : Language Bool) ∧
     ∀ w : List Bool,
       PNP.FiniteAutomata.decideWord benchSchedules w = true ↔ w ∈ benchSchedules) ∧
    (∀ (v₀ : Val) (s₀ : Store), s₀ varFull = 0 →
      ∀ {c' : CCmd} {s' : Store} {m' : Mem} {L' : LockState},
        CStepStar (prodConsCmd v₀) s₀ emptyMem lockFreeAll c' s' m' L' →
        ¬ MemFault c' s' m' ∧ ¬ HasRace c' s' ∧
          (c' = CCmd.skip → L' = lockFreeAll ∧ s' varFull = 0 ∧ m' = emptyMem)) ∧
    (∀ (l : Loc) (v : Val) (s₀ : Store) {c' : CCmd} {s' : Store} {m' : Mem} {L' : LockState},
      CStepStar (parReadCmd l) s₀ (memUpdate emptyMem l (some v)) lockFreeAll c' s' m' L' →
      ¬ MemFault c' s' m' ∧ ¬ HasRace c' s' ∧
        (c' = CCmd.skip → m' = memUpdate emptyMem l (some v) ∧ s' varX = v ∧ s' varY = v)) := by
  let benchSchedules : List (List Bool) :=
    [encodeSchedule prodConsSchedule,
     encodeSchedule parReadScheduleLR,
     encodeSchedule parReadScheduleRL]
  refine ⟨⟨lockProtocolDFA_balanced_vs_double.1,
           lockProtocolDFA_balanced_vs_double.2.2,
           lockProtocolDFA_sink⟩,
          ⟨PNP.FiniteAutomata.list_language_regular benchSchedules,
           PNP.FiniteAutomata.decideWord_iff benchSchedules⟩,
          fun v₀ s₀ h0 _ _ _ _ hreach => ohearn07_prodCons_ownership_transfer v₀ h0 hreach,
          fun l v s₀ _ _ _ _ hreach => ohearn07_parRead_fractional_sharing l v s₀ hreach⟩

/-! ## Section 3: Bridge 3 — `PNP.CKSAPTimeEqPSPACETheorem` (Interleaving vs. Alternation) -/

/-- **Bridge 3 (`ohearn07_bridge_cks_interleaving_vs_alternation`):**
Contrasts CSL's universal safety across all adversarial thread interleavings
(`ohearn07_csl_soundness`, `ohearn07_parRead_fractional_sharing`) — decomposed compositionally via
`CSL-Par` and fractional permission splitting (`ptsTo_split_half`) — with Chandra–Kozen–Stockmeyer
alternating Turing machine simulations (`pspace_subset_npspace`, `aptime_compl`, `sigma_in_dspace`,
`qbfATM_eval`). -/
theorem ohearn07_bridge_cks_interleaving_vs_alternation :
    ((∀ {L : List Bool → Bool},
        PNP.CKSAPTimeEqPSPACETheorem.PSPACE L → PNP.CKSAPTimeEqPSPACETheorem.NPSPACE L) ∧
     (∀ {L : List Bool → Bool},
        PNP.CKSAPTimeEqPSPACETheorem.APTIME L →
          PNP.CKSAPTimeEqPSPACETheorem.APTIME (fun x => !L x)) ∧
     (∀ (qs : List Bool) (f : PNP.FiniteSearch.Formula qs.length),
        PNP.CKSAPTimeEqPSPACETheorem.qbfATM.eval qs.length ⟨qs, f⟩ =
          PNP.SelfReduciblePSPACE.evalQBF qs f)) ∧
    (∀ (e₁ e₂ : Expr),
      assnEntails (ptsTo Perm.full e₁ e₂)
        (sepConj (ptsTo Perm.half e₁ e₂) (ptsTo Perm.half e₁ e₂))) ∧
    (∀ (l : Loc) (v : Val) (s₀ : Store) {c' : CCmd} {s' : Store} {m' : Mem} {L' : LockState},
      CStepStar (parReadCmd l) s₀ (memUpdate emptyMem l (some v)) lockFreeAll c' s' m' L' →
      ¬ MemFault c' s' m' ∧ ¬ HasRace c' s' ∧
        (c' = CCmd.skip → m' = memUpdate emptyMem l (some v) ∧ s' varX = v ∧ s' varY = v)) ∧
    (CStepStar (prodConsCmd 42) (cstoreGet []) emptyMem lockFreeAll
       .skip (cstoreGet prodConsFinal.store) emptyMem lockFreeAll ∧
     cstoreGet prodConsFinal.store varZ = 42 ∧
     cstoreGet prodConsFinal.store varFull = 0) :=
  ⟨⟨fun h => PNP.CKSAPTimeEqPSPACETheorem.pspace_subset_npspace h,
    fun h => PNP.CKSAPTimeEqPSPACETheorem.aptime_compl h,
    PNP.CKSAPTimeEqPSPACETheorem.qbfATM_eval⟩,
   ptsTo_split_half,
   fun l v s₀ _ _ _ _ hreach => ohearn07_parRead_fractional_sharing l v s₀ hreach,
   trace_prodCons_verified⟩

/-! ## Section 4: Bridge 4 — `PNP.SelfReduciblePSPACE` (Local Reasoning & Precision) -/

/-- **Bridge 4 (`ohearn07_bridge_self_reducible_local_reasoning`):**
Pairs downward self-reducibility local test certification for `TQBF`
(`passesQBFLocalTests_iff_correct`, `decodeQBF_encodeQBF`, `qbfWord_primrec`) with O'Hearn's
local-reasoning foundation: precise distributivity over conjunction
(`precise_sepConj_and_distrib`), precision of the bounded-buffer invariant (`precise_bufInv`),
and the failure of precision for `emp ∨ (0 ↦ 0)` (`not_precise_badInv`). -/
theorem ohearn07_bridge_self_reducible_local_reasoning :
    ((∀ run : PNP.SelfReduciblePSPACE.BoundedQBFCandidate,
        (∀ qs f, PNP.SelfReduciblePSPACE.qbfLocalTest run qs f = true) ↔
          (∀ qs f, run qs f = some (PNP.SelfReduciblePSPACE.evalQBF qs f))) ∧
     (∀ (qs : List Bool) (f : PNP.FiniteSearch.Formula qs.length),
        PNP.SelfReduciblePSPACE.decodeQBF (PNP.SelfReduciblePSPACE.encodeQBF qs f) =
          some ⟨qs, f⟩) ∧
     Primrec PNP.SelfReduciblePSPACE.qbfWord) ∧
    (∀ {P Q R : SAssn}, Precise R →
      assnEquiv (sepConj (assnAnd P Q) R) (assnAnd (sepConj P R) (sepConj Q R))) ∧
    (Precise bufInv ∧ ¬ Precise badInv) ∧
    (∀ v₀ : Val, CSLHoare bufLockEnv [] assnEmp (prodConsCmd v₀) assnEmp) :=
  ⟨⟨PNP.SelfReduciblePSPACE.passesQBFLocalTests_iff_correct,
    PNP.SelfReduciblePSPACE.decodeQBF_encodeQBF,
    PNP.SelfReduciblePSPACE.qbfWord_primrec⟩,
   fun hR => precise_sepConj_and_distrib hR,
   ⟨precise_bufInv, not_precise_badInv⟩,
   prodCons_csl⟩

/-! ## Section 5: Bridge 5 — `PNP.GrandBarrierSynthesis` (Grand Atlas Capstone) -/

/-- **Bridge 5a (Unconditional Grand Atlas — `concurrentSepLogic_ohearn07_grand_atlas`):**
Unites every flagship result of the O'Hearn (2007) Concurrent Separation Logic formalization —
(1) Fractional-permission PCM & precise distributivity,
(2) Flagship Theorem 1 (Vafeiadis operational soundness, memory safety, DRF, postconditions),
(3) Flagship Theorem 2A & 2B (Producer–Consumer ownership transfer with zero leaks & concurrent
fractional read-sharing),
(4) Flagship Theorem 3 (Reynolds' imprecise-invariant sharpness & data-race underivability) plus
kernel-checked concrete interleaving traces — with the repository's unconditional constructive
complexity separation core (`unconditional_constructive_separations_choice_free`). -/
theorem concurrentSepLogic_ohearn07_grand_atlas :
    -- 1. Permission-heap PCM write-exclusivity, read-sharing, and precise distributivity:
    ((∀ p : Perm, ¬ PermCompat Perm.full p) ∧
     PermAdd Perm.half Perm.half Perm.full ∧
     ∀ {P Q R : SAssn}, Precise R →
       assnEquiv (sepConj (assnAnd P Q) R) (assnAnd (sepConj P R) (sepConj Q R))) ∧
    -- 2. Flagship Theorem 1 (Vafeiadis Operational Soundness & Data-Race Freedom):
    (∀ {Γ : LockEnv} {P Q : SAssn} {c : CCmd},
      CSLHoare Γ [] P c Q →
      ∀ {s₀ : Store} {h₀ h_J0 h_tot0 : PHeap},
        P s₀ h₀ → iterSep Γ.locks Γ.inv s₀ h_J0 → HeapAdd h₀ h_J0 h_tot0 →
        ∀ {c' : CCmd} {s' : Store} {m' : Mem} {L' : LockState},
          CStepStar c s₀ h_tot0.erasePerm lockFreeAll c' s' m' L' →
          (¬ MemFault c' s' m') ∧ (¬ HasRace c' s') ∧
          (c' = CCmd.skip →
            L' = lockFreeAll ∧
            ∃ h_tot', h_tot'.erasePerm = m' ∧
              sepConj Q (iterSep Γ.locks Γ.inv) s' h_tot')) ∧
    -- 3. Flagship Theorems 2A & 2B (Producer–Consumer & Fractional Read-Sharing):
    ((∀ (v₀ : Val) (s₀ : Store), s₀ varFull = 0 →
        ∀ {c' : CCmd} {s' : Store} {m' : Mem} {L' : LockState},
          CStepStar (prodConsCmd v₀) s₀ emptyMem lockFreeAll c' s' m' L' →
          ¬ MemFault c' s' m' ∧ ¬ HasRace c' s' ∧
            (c' = CCmd.skip → L' = lockFreeAll ∧ s' varFull = 0 ∧ m' = emptyMem)) ∧
     (∀ (l : Loc) (v : Val) (s₀ : Store) {c' : CCmd} {s' : Store} {m' : Mem} {L' : LockState},
        CStepStar (parReadCmd l) s₀ (memUpdate emptyMem l (some v)) lockFreeAll c' s' m' L' →
        ¬ MemFault c' s' m' ∧ ¬ HasRace c' s' ∧
          (c' = CCmd.skip → m' = memUpdate emptyMem l (some v) ∧ s' varX = v ∧ s' varY = v))) ∧
    -- 4. Flagship Theorem 3 (Sharpness: Reynolds Imprecise Invariant & Race Underivability)
    --    + kernel-verified concrete traces:
    ((¬ PreciseLockEnv badLockEnv) ∧
     (∀ Q, ¬ CSLHoare emptyLockEnv [] (ptsTo Perm.full (.lit 0) (.lit 0))
        (writeWriteRaceCmd 0) Q) ∧
     (∀ Q, ¬ CSLHoare emptyLockEnv [] (ptsTo Perm.full (.lit 0) (.lit 0))
        (writeReadRaceCmd 0) Q) ∧
     (HasRace (writeWriteRaceCmd 0) (fun _ => 0) ∧
      ¬ HasRace (parReadCmd 0) (fun _ => 0) ∧
      cstoreGet prodConsFinal.store varZ = 42)) ∧
    -- 5. Live `PNP.GrandBarrierSynthesis` unconditional constructive separation core:
    ¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang :=
  ⟨⟨not_permCompat_full_left, permAdd_half_half, fun hR => precise_sepConj_and_distrib hR⟩,
   fun hderiv _ _ _ _ hP hJ0 hadd0 _ _ _ _ hreach =>
     ohearn07_csl_soundness hderiv hP hJ0 hadd0 hreach,
   ⟨fun v₀ _ h0 _ _ _ _ hreach => ohearn07_prodCons_ownership_transfer v₀ h0 hreach,
    fun l v s₀ _ _ _ _ hreach => ohearn07_parRead_fractional_sharing l v s₀ hreach⟩,
   ⟨ohearn07_sharpness_imprecise_and_races.1,
    ohearn07_sharpness_imprecise_and_races.2.2.2.1,
    ohearn07_sharpness_imprecise_and_races.2.2.2.2,
    ⟨witness_writeWriteRace_decide,
     trace_parRead_both_interleavings_verified.1,
     trace_prodCons_verified.2.1⟩⟩,
   PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free.2.1⟩

/-- **Bridge 5b (Consistency-Conditional Four-Barrier Pairing — `PNP.GrandBarrierSynthesis`):**
Pairs O'Hearn's CSL soundness and sharpness atlas with the consistency-conditional four-barrier
complexity synthesis under `[Entailment.Consistent Peano]`. -/
theorem concurrentSepLogic_ohearn07_with_barriers [Entailment.Consistent Peano] :
    (∀ {Γ : LockEnv} {P Q : SAssn} {c : CCmd},
      CSLHoare Γ [] P c Q →
      ∀ {s₀ : Store} {h₀ h_J0 h_tot0 : PHeap},
        P s₀ h₀ → iterSep Γ.locks Γ.inv s₀ h_J0 → HeapAdd h₀ h_J0 h_tot0 →
        ∀ {c' : CCmd} {s' : Store} {m' : Mem} {L' : LockState},
          CStepStar c s₀ h_tot0.erasePerm lockFreeAll c' s' m' L' →
          ¬ HasRace c' s') ∧
    (¬ PreciseLockEnv badLockEnv) ∧
    (¬ PNP.OracleCounterexample.RelativizedQ1 ∧
     ¬ PNP.OracleCounterexample.RelativizedQ2 ∧
     ¬ PNP.OracleCounterexample.RelativizedQ3 ∧
     ¬ PNP.OracleCounterexample.RelativizedQ4) := by
  have hbar := PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  exact ⟨fun hderiv _ _ _ _ hP hJ0 hadd0 _ _ _ _ hreach =>
           ohearn07_csl_drf_corollary hderiv hP hJ0 hadd0 hreach,
         not_preciseLockEnv_badLockEnv,
         ⟨hbar.1.1.2.1, hbar.1.1.2.2.1, hbar.1.1.2.2.2.1, hbar.1.1.2.2.2.2.1⟩⟩

end PNP.ConcurrentSepLogicOHearn07Atlas
