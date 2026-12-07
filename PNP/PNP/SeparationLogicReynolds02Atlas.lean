/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.Reynolds02HeapAndSepConjCore
import PNP.Reynolds02SepLogicFrameRuleCore
import PNP.Reynolds02ListReversalAndAliasingTheorem
import PNP.ComputablePeanoProof
import PNP.FiniteAutomata
import PNP.CKSAPTimeEqPSPACETheorem
import PNP.SelfReduciblePSPACE
import PNP.GrandBarrierSynthesis

/-!
# Separation Logic & Local Heap Reasoning (Reynolds 2002 Atlas)

This capstone atlas synthesizes the complete four-module formalization of John C. Reynolds's
LICS 2002 landmark (*Separation logic: a logic for shared mutable data structures*, Proceedings
of the 17th Annual IEEE Symposium on Logic in Computer Science, pp. 55–74, July 2002,
`doi:10.1109/lics.2002.1029817`), together with five live cross-module bridges across the
repository's computability, automata, and complexity infrastructure:

1. **Partial-Heap PCM & Bunched-Implications (`BI`) Algebra
   (`PNP.Reynolds02HeapAndSepConjCore`):**
   - Finite-domain partial heaps (`Heap`) with full partial commutative monoid laws
     (`heap_pcm_laws`), extensionality (`Heap.ext`), and unconditional fresh-address existence
     (`Heap.exists_fresh`, `Heap.exists_fresh_pair`).
   - Separation Logic assertion algebra (`SAssn`) with `emp`, exact and existential points-to
     (`sPtsTo`, `sPtsToAny`), separating conjunction (`∗`), magic wand (`-∗`), iterated `bigSep`,
     and semantic assertion classes (`IsPure`, `IsIntuitionistic`, `IsPrecise`,
     `IsStrictlyExact`).
   - **Flagship Theorem 1 (`reynolds02_bi_algebra_theorem`):** commutative monoid laws for
     `(SAssn, ∗, emp)`, `(∗, -∗)` adjunction and modus ponens, non-aliasing
     (`(e₁ ↦ v₁ ∗ e₂ ↦ v₂) ⊢ₛ ⌜e₁ ≠ e₂⌝`), and substructural failure of both contraction and
     weakening.
2. **Fault-Avoiding Pointer Semantics, Locality, & Frame Rule Soundness
   (`PNP.Reynolds02SepLogicFrameRuleCore`):**
   - Concrete imperative pointer language (`HeapCmd`) with stack assignment, heap lookup,
     mutation, 1-cell `alloc`, 2-cell `allocCons`, `dispose`, sequential composition,
     conditionals, and `while` loops.
   - Fault-avoiding big-step operational semantics (`HeapEval`, `Safe`) satisfying **Safety
     Monotonicity** (`reynolds02_safety_monotonicity`) and the **Frame Property**
     (`reynolds02_frame_property`) via a unified induction (`reynolds02_locality`).
   - **Flagship Theorem 2 (`reynolds02_sepHoare_sound` &
     `reynolds02_sepLogic_frame_and_wand_theorem`):** full fault-avoiding partial-correctness
     soundness of the small-footprint proof system `SepHoare` (including the Frame Rule), plus
     syntactic derivations of Reynolds's global/backwards mutation, deallocation, allocation,
     and lookup axioms directly from the small axioms, the Frame Rule, and magic wand `-∗`.
3. **In-Place Singly-Linked List Reversal & Sharpness
   (`PNP.Reynolds02ListReversalAndAliasingTheorem`):**
   - Inductive acyclic linked-list segments (`listSeg`, `sll`) with append/split laws,
     null-pointer separation (`sll_null_iff`), precision (`isPrecise_sll`), and disjoint-list
     non-aliasing (`sll_sepConj_non_aliasing`).
   - **Flagship Theorem 3 (`reynolds02_reverseList_spec`, `reynolds02_reverseList_framed`,
     `reynolds02_reverseList_sound`):** full Separation Logic verification of Reynolds's
     in-place pointer-reversing loop `reverseList` (`{sll i xs} reverseList {sll j xs.reverse}`),
     Frame-Rule composition preserving an untouched disjoint list `sll r ws`, and semantic
     memory safety.
   - **Sharpness & Kernel-Checked Trace:**
     - Necessity of the Frame Rule's modified-variable side condition
       (`frame_rule_unsound_without_modvar_check`),
     - Classical vs. separating conjunction aliasing separation (`reynolds02_aliasing_separation`),
     - Kernel-verified `decide` concrete execution trace (`reynolds02_reverseList_concrete_trace`)
       reversing `[10, 20, 30] ↦ [30, 20, 10]` in place while preserving disjoint cell `50 ↦ 999`.
4. **Five Live Cross-Module Bridges:**
   - **Bridge 1 (`PNP.ComputablePeanoProof`):** pairs primitive-recursive Peano proof checking
     with small-footprint Separation Logic soundness and Frame-Rule side-condition sharpness.
   - **Bridge 2 (`PNP.FiniteAutomata`):** pairs finite-state regular decidability with
     substructural BI pointer algebra (non-aliasing, failure of contraction/weakening) and
     heap precision (`isPrecise_sll`).
   - **Bridge 3 (`PNP.CKSAPTimeEqPSPACETheorem`):** pairs space-bounded / alternating
     computation with in-place `O(1)`-extra-space pointer reversal (`reverseList`), framed
     disjoint-list preservation, and the concrete `decide` heap trace.
   - **Bridge 4 (`PNP.SelfReduciblePSPACE`):** pairs local downward self-testing certification
     for `TQBF` with local heap certification via Safety Monotonicity, the Frame Property, and
     backwards magic-wand weakest preconditions.
   - **Bridge 5 (`PNP.GrandBarrierSynthesis`):** unites all three Reynolds (2002) Flagship
     Theorems and concrete witnesses with the repository's unconditional constructive
     complexity separations (`unconditional_constructive_separations_choice_free`) and
     consistency-conditional four-barrier synthesis (`four_barrier_and_escape_route_synthesis`).

## Prior Art & Honest Scope Disclosure

- **Foundations & Existing Mechanizations:** Local reasoning and Separation Logic were founded
  by Ishtiaq and O'Hearn (2001), O'Hearn, Reynolds, and Yang (2001), Reynolds (2002), and Yang
  and O'Hearn (2002). Landmark prior mechanizations of Separation Logic in interactive theorem
  provers include Iris, VST (Verified Software Toolchain), Bedrock, and Charge! in Coq,
  Isabelle/HOL Separation Logic libraries, and Lean 4 separation-logic frameworks. The present
  four-module formalization provides a self-contained Lean 4 development built directly over
  core Lean types and bridged into this repository's computability, automata, and complexity
  modules.
- **Scope Notes:**
  - The formalized language is Reynolds's sequential heap-manipulating pointer language with
    nondeterministic fresh allocation (`alloc`, `allocCons`) over finite-domain partial heaps;
    concurrent separation logic, fractional/counting permissions, and step-indexed higher-order
    ghost state (as in Iris) are outside the scope of this sequential Reynolds (2002) core.
  - All core PCM laws, locality proofs (Safety Monotonicity and Frame Property), Separation
    Logic soundness, `reverseList` verification, aliasing/modvar sharpness, and the computable
    `evalFinFuel` interpreter are elementary and require no custom axioms.

## References

- J. C. Reynolds, *Separation logic: a logic for shared mutable data structures*, Proceedings
  of the 17th Annual IEEE Symposium on Logic in Computer Science (LICS 2002), pp. 55–74,
  July 2002, `doi:10.1109/lics.2002.1029817`.
- S. Ishtiaq and P. W. O'Hearn, *BI as an assertion language for mutable data structures*,
  POPL 2001, pp. 14–26, 2001.
- P. W. O'Hearn, J. C. Reynolds, and H. Yang, *Local reasoning about programs that alter data
  structures*, CSL 2001, LNCS 2142, pp. 1–19, 2001.
- H. Yang and P. W. O'Hearn, *A semantic basis for local reasoning*, FoSSaCS 2002, LNCS 2303,
  pp. 402–416, 2002.
-/

set_option autoImplicit false

namespace PNP.SeparationLogicReynolds02Atlas

open PNP.Reynolds02HeapAndSepConjCore
open PNP.Reynolds02SepLogicFrameRuleCore
open PNP.Reynolds02ListReversalAndAliasingTheorem
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open FFL.FirstOrder.Arithmetic.Bootstrapping.Arithmetic

/-- **Bridge 1 (`PNP.ComputablePeanoProof`):**
Pairs primitive-recursive proof checking in Peano arithmetic (`primrecRel_proof_peano`,
`primrecPred_badCode`) with small-footprint Separation Logic soundness
(`reynolds02_sepHoare_sound`) and the sharpness witness proving that omitting the Frame Rule's
modified-variable side condition destroys soundness (`frame_rule_unsound_without_modvar_check`). -/
theorem reynolds02_bridge_peano_sound_proof_systems :
    (PrimrecRel (Proof (V := Nat) Peano) ∧
     PrimrecPred PNP.FiniteObstruction.badCode) ∧
    (∀ P c Q, SepHoare P c Q → SepValid P c Q) ∧
    (∃ P c Q, SepHoareUnchecked P c Q ∧ ¬ SepValid P c Q) :=
  ⟨⟨PNP.ComputablePeanoProof.primrecRel_proof_peano,
    PNP.ComputablePeanoProof.primrecPred_badCode⟩,
   fun _ _ _ h => reynolds02_sepHoare_sound h,
   frame_rule_unsound_without_modvar_check.2.2⟩

/-- **Bridge 2 (`PNP.FiniteAutomata`):**
Pairs finite-state regular decidability (`list_language_regular`, `decideWord_iff`,
`diagonal_language_regular`) with the substructural BI pointer algebra
(`reynolds02_bi_algebra_theorem`, failure of contraction and weakening, non-aliasing) and
subheap precision of null-terminated linked lists (`isPrecise_sll`). -/
theorem reynolds02_bridge_finite_automata_substructural_bi :
    ((∀ {α : Type} [DecidableEq α] (words : List (List α)),
        Language.IsRegular ({ input | input ∈ words } : Language α) ∧
        ∀ input, PNP.FiniteAutomata.decideWord words input = true ↔ input ∈ words) ∧
     (∀ (run : PNP.FiniteDiagonal.Runs) (p : Nat),
        Language.IsRegular ({ input | PNP.FiniteDiagonal.language run p input = true } :
          Language Bool))) ∧
    ((∀ P Q R : SAssn, (sepConj P Q ⊢ₛ R) ↔ (P ⊢ₛ sepWand Q R)) ∧
     (∀ l v, ¬ (sPtsTo (.const l) (.const v) ⊢ₛ
       sepConj (sPtsTo (.const l) (.const v)) (sPtsTo (.const l) (.const v)))) ∧
     (∀ l₁ l₂ v₁ v₂, l₁ ≠ l₂ →
       ¬ (sepConj (sPtsTo (.const l₁) (.const v₁)) (sPtsTo (.const l₂) (.const v₂)) ⊢ₛ
         sPtsTo (.const l₁) (.const v₁))) ∧
     (∀ e xs, IsPrecise (sll e xs))) :=
  ⟨⟨fun words => ⟨PNP.FiniteAutomata.list_language_regular words,
                  PNP.FiniteAutomata.decideWord_iff words⟩,
    PNP.FiniteAutomata.diagonal_language_regular⟩,
   ⟨sepConj_sepWand_adjunction,
    sepConj_no_contraction,
    fun _ _ v₁ v₂ hne => sepConj_no_weakening hne v₁ v₂,
    isPrecise_sll⟩⟩

/-- **Bridge 3 (`PNP.CKSAPTimeEqPSPACETheorem`):**
Pairs Chandra–Kozen–Stockmeyer bounded-space / alternating-time closure
(`pspace_subset_npspace`, `aptime_compl`, `sigma_in_dspace`) with in-place `O(1)`-extra-space
pointer reversal (`reynolds02_reverseList_spec`, `reynolds02_reverseList_framed`,
`reynolds02_reverseList_sound`) and its kernel-verified concrete execution trace
(`reynolds02_reverseList_concrete_trace`). -/
theorem reynolds02_bridge_cks_pspace_inplace_reversal :
    ((∀ {L : List Bool → Bool},
        PNP.CKSAPTimeEqPSPACETheorem.PSPACE L → PNP.CKSAPTimeEqPSPACETheorem.NPSPACE L) ∧
     (∀ {L : List Bool → Bool},
        PNP.CKSAPTimeEqPSPACETheorem.APTIME L →
          PNP.CKSAPTimeEqPSPACETheorem.APTIME (fun x => !L x)) ∧
     (∀ (m : ℕ) (V : List (List Bool) → Bool) (k : ℕ) (ex : Bool),
        PNP.CKSAlternatingTimeVsSpaceCore.dfsEval
          (PNP.CKSAPTimeEqPSPACETheorem.sigmaATM m V) ⟨k, ex, [], []⟩ (k * (m + 1)) [] = true ↔
          PNP.CKSAPTimeEqPSPACETheorem.QPred m V k ex [])) ∧
    ((∀ xs ws : List Val,
        SepHoare (sll (.var varI) xs) reverseList (sll (.var varJ) xs.reverse) ∧
        SepValid
          (sepConj (sll (.var varI) xs) (sll (.var varR) ws))
          reverseList
          (sepConj (sll (.var varJ) xs.reverse) (sll (.var varR) ws))) ∧
     demoReverseSummary =
       some (0, 30, 50,
         [some 30, some 20, some 20, some 10, some 10, some 0, some 999])) :=
  ⟨⟨fun h => PNP.CKSAPTimeEqPSPACETheorem.pspace_subset_npspace h,
    fun h => PNP.CKSAPTimeEqPSPACETheorem.aptime_compl h,
    fun m V k ex => (PNP.CKSAPTimeEqPSPACETheorem.sigma_in_dspace m V k ex).1⟩,
   ⟨fun xs ws => ⟨reynolds02_reverseList_spec xs, (reynolds02_reverseList_sound xs ws).2⟩,
    reynolds02_reverseList_concrete_trace.1⟩⟩

/-- **Bridge 4 (`PNP.SelfReduciblePSPACE`):**
Pairs local downward self-testing certification for `TQBF` (`passesQBFLocalTests_iff_correct`,
`qbfWord_primrec`) with local heap certification: Safety Monotonicity, the Frame Property,
and Reynolds's derived backwards magic-wand weakest preconditions for mutation, deallocation,
and allocation (`reynolds02_sepLogic_frame_and_wand_theorem`). -/
theorem reynolds02_bridge_self_reducible_local_reasoning :
    ((∀ run : PNP.SelfReduciblePSPACE.BoundedQBFCandidate,
        (∀ qs f, PNP.SelfReduciblePSPACE.qbfLocalTest run qs f = true) ↔
          (∀ qs f, run qs f = some (PNP.SelfReduciblePSPACE.evalQBF qs f))) ∧
     Primrec PNP.SelfReduciblePSPACE.qbfWord) ∧
    ((∀ c s h₁ h₂, Safe c s h₁ → HeapDisj h₁ h₂ → Safe c s (heapUnion h₁ h₂)) ∧
     (∀ c s s' h₁ h₂ h', Safe c s h₁ → HeapDisj h₁ h₂ →
       HeapEval c s (heapUnion h₁ h₂) (.ok s' h') →
       ∃ h₁', HeapDisj h₁' h₂ ∧ h' = heapUnion h₁' h₂ ∧ HeapEval c s h₁ (.ok s' h₁')) ∧
     (∀ e₁ e₂ Q, SepHoare (sepConj (sPtsToAny e₁) (sepWand (sPtsTo e₁ e₂) Q))
       (.mutate e₁ e₂) Q) ∧
     (∀ x e Q, ¬ e.FreeIn x →
       SepHoare
         (sForall (fun l : Loc =>
           sImp (sPureProp (l ≠ 0)) (sepWand (sPtsTo (.const l) e) (assnSubst Q x (.const l)))))
         (.alloc x e) Q)) :=
  ⟨⟨PNP.SelfReduciblePSPACE.passesQBFLocalTests_iff_correct,
    PNP.SelfReduciblePSPACE.qbfWord_primrec⟩,
   ⟨fun _ _ _ _ hs hd => reynolds02_safety_monotonicity hs hd,
    fun _ _ _ _ _ _ hs hd he => reynolds02_frame_property hs hd he,
    sepHoare_mutate_backwards,
    fun _ _ Q hx => sepHoare_alloc_backwards hx Q⟩⟩

/-- **Bridge 5a (Unconditional Grand Atlas — `PNP.GrandBarrierSynthesis`):**
Unites all three Reynolds (2002) Flagship Theorems (BI algebra, locality + Separation Logic
soundness + magic-wand backwards axioms, in-place `reverseList` + framed composition),
aliasing and Frame-Rule side-condition sharpness, and the concrete `decide`-verified heap trace
with the repository's unconditional constructive complexity separations. -/
theorem separationLogic_reynolds02_grand_atlas :
    -- 1. Flagship Theorem 1: Partial-heap PCM & BI algebra (`∗`, `-∗`, non-aliasing, substructural)
    ((∀ P Q : SAssn, sepConj P Q ≡ₛ sepConj Q P) ∧
     (∀ P Q R : SAssn, sepConj (sepConj P Q) R ≡ₛ sepConj P (sepConj Q R)) ∧
     (∀ P Q R : SAssn, (sepConj P Q ⊢ₛ R) ↔ (P ⊢ₛ sepWand Q R)) ∧
     (∀ e₁ e₂ e₃ e₄ : Expr,
       sepConj (sPtsTo e₁ e₂) (sPtsTo e₃ e₄) ⊢ₛ sPure (fun s => e₁.eval s ≠ e₃.eval s)) ∧
     (∀ l v, ¬ (sPtsTo (.const l) (.const v) ⊢ₛ
       sepConj (sPtsTo (.const l) (.const v)) (sPtsTo (.const l) (.const v)))) ∧
     (∀ l₁ l₂ v₁ v₂, l₁ ≠ l₂ →
       ¬ (sepConj (sPtsTo (.const l₁) (.const v₁)) (sPtsTo (.const l₂) (.const v₂)) ⊢ₛ
         sPtsTo (.const l₁) (.const v₁)))) ∧
    -- 2. Flagship Theorem 2: Locality, Separation Logic & Frame Rule soundness, backwards axioms
    ((∀ c s h₁ h₂, Safe c s h₁ → HeapDisj h₁ h₂ → Safe c s (heapUnion h₁ h₂)) ∧
     (∀ c s s' h₁ h₂ h', Safe c s h₁ → HeapDisj h₁ h₂ →
       HeapEval c s (heapUnion h₁ h₂) (.ok s' h') →
       ∃ h₁', HeapDisj h₁' h₂ ∧ h' = heapUnion h₁' h₂ ∧ HeapEval c s h₁ (.ok s' h₁')) ∧
     (∀ P c Q, SepHoare P c Q → SepValid P c Q) ∧
     (∀ e₁ e₂ Q, SepHoare (sepConj (sPtsToAny e₁) (sepWand (sPtsTo e₁ e₂) Q))
       (.mutate e₁ e₂) Q)) ∧
    -- 3. Flagship Theorem 3: In-place `reverseList` + framed disjoint list + concrete trace
    ((∀ xs ws : List Val,
        SepHoare (sll (.var varI) xs) reverseList (sll (.var varJ) xs.reverse) ∧
        SepHoare
          (sepConj (sll (.var varI) xs) (sll (.var varR) ws))
          reverseList
          (sepConj (sll (.var varJ) xs.reverse) (sll (.var varR) ws))) ∧
     demoReverseSummary =
       some (0, 30, 50,
         [some 30, some 20, some 20, some 10, some 10, some 0, some 999])) ∧
    -- 4. Sharpness: Frame-Rule modvar necessity & classical vs. separating aliasing separation
    ((∃ P c Q, SepHoareUnchecked P c Q ∧ ¬ SepValid P c Q) ∧
     ¬ SepValid
         (sAnd (sPtsTo (.var 0) (.const 1)) (sPtsTo (.var 1) (.const 1)))
         (.mutate (.var 0) (.const 2))
         (sPtsTo (.var 1) (.const 1)) ∧
     SepValid
         (sepConj (sPtsTo (.var 0) (.const 1)) (sPtsTo (.var 1) (.const 1)))
         (.mutate (.var 0) (.const 2))
         (sepConj (sPtsTo (.var 0) (.const 2)) (sPtsTo (.var 1) (.const 1)))) ∧
    -- 5. Live GrandBarrierSynthesis unconditional constructive separation core
    (¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang ∧
     ∀ c k : Nat,
       PNP.KannanTheorem.InPolySigma3 (PNP.KannanTheorem.kannanHardLang c k) ∧
       ∀ n ≥ 2 ^ (c + k + 5),
         ¬ PNP.ConstructiveKarpLipton.HasCircuitOfBitSize
           (PNP.KannanTheorem.kannanHardLang c k) n (c * (n + 1) ^ k)) :=
  ⟨⟨sepConj_comm,
    sepConj_assoc,
    sepConj_sepWand_adjunction,
    sepConj_ptsTo_non_aliasing,
    sepConj_no_contraction,
    fun _ _ v₁ v₂ hne => sepConj_no_weakening hne v₁ v₂⟩,
   ⟨fun _ _ _ _ hs hd => reynolds02_safety_monotonicity hs hd,
    fun _ _ _ _ _ _ hs hd he => reynolds02_frame_property hs hd he,
    fun _ _ _ h => reynolds02_sepHoare_sound h,
    sepHoare_mutate_backwards⟩,
   ⟨fun xs ws => ⟨reynolds02_reverseList_spec xs, reynolds02_reverseList_framed xs ws⟩,
    reynolds02_reverseList_concrete_trace.1⟩,
   ⟨frame_rule_unsound_without_modvar_check.2.2,
    reynolds02_aliasing_separation.1,
    reynolds02_aliasing_separation.2.2⟩,
   ⟨PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free.2.1,
    PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free.2.2.1⟩⟩

/-- **Bridge 5b (Consistency-Conditional Barrier Pairing — `PNP.GrandBarrierSynthesis`):**
Pairs Separation Logic soundness and the Frame Rule with the repository's consistency-conditional
four-barrier synthesis under `[Entailment.Consistent Peano]`. -/
theorem separationLogic_reynolds02_with_barriers [Entailment.Consistent Peano] :
    (∀ P c Q, SepHoare P c Q → SepValid P c Q) ∧
    (¬ PNP.OracleCounterexample.RelativizedQ1 ∧
     ¬ PNP.OracleCounterexample.RelativizedQ2 ∧
     ¬ PNP.OracleCounterexample.RelativizedQ3 ∧
     ¬ PNP.OracleCounterexample.RelativizedQ4) := by
  have hbar := PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  exact ⟨fun _ _ _ h => reynolds02_sepHoare_sound h,
         ⟨hbar.1.1.2.1, hbar.1.1.2.2.1, hbar.1.1.2.2.2.1, hbar.1.1.2.2.2.2.1⟩⟩

end PNP.SeparationLogicReynolds02Atlas
