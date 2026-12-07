/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.CES86KripkeAndCTLSemanticsCore
import PNP.CES86FixedPointLabelingCore
import PNP.CES86LinearModelCheckAndFairnessTheorem
import PNP.FiniteAutomata
import PNP.CKSAPTimeEqPSPACETheorem
import PNP.SelfReduciblePSPACE
import PNP.SATTimeSpaceTradeoff
import PNP.GrandBarrierSynthesis

/-!
# Clarke–Emerson–Sistla (1986) CTL Model Checking Atlas

This atlas unifies the 4-module mechanization of E. M. Clarke, E. A. Emerson, and A. P. Sistla,
*"Automatic verification of finite-state concurrent systems using temporal logic specifications"*,
*ACM Transactions on Programming Languages and Systems* **8**(2):244–263 (April 1986),
`doi:10.1145/5397.5399`, together with five cross-module bridges to live modules in this
repository covering finite-state automata, Chandra–Kozen–Stockmeyer alternation (`APTIME = PSPACE`,
`ALOGSPACE = P`), self-reducible `PSPACE` (`TQBF`), alternating time–space trade-offs, and the
constructive complexity barrier landscape.

## 4-Module Architecture

1. **`PNP.CES86KripkeAndCTLSemanticsCore`**:
   Left-total Kripke structures (`KripkeStruct`), finite walks (`FinWalk`, `ReachWithin`,
   `ReachWithinPos`), infinite execution paths (`KPath`, `KPath.ofLasso`), branching-time CTL
   syntax and semantics in the minimal adequate basis `{EX, EU, EG}` (`CTLFormula`, `ctlSat`),
   direct `FullCTL` path semantics (`fullCtlSat`) with full adequate-basis equivalence
   (`fullCtlSat_iff_toAdequate`), and bisimulation invariance (`ctlSat_bisimulation_invariant`,
   `fullCtlSat_bisimulation_invariant`, `traces_eq_of_bisimilar`).
2. **`PNP.CES86FixedPointLabelingCore`**:
   Tarski–Knaster monotone fixed-point characterizations for all CTL modalities (`satSet_EX`,
   `satSet_AX`, `satSet_EU_eq_lfp`, `satSet_EG_eq_gfp`, `satSet_EF_eq_lfp`, `satSet_AG_eq_gfp`,
   `satSet_AU_eq_lfp`, `satSet_AF_eq_lfp`), finite-lattice Kleene stabilization within `|S|`
   rounds (`finset_lfp_stabilizes`, `finset_gfp_stabilizes`, `coe_euIterSet_eq_lfp`,
   `coe_egIterSet_eq_gfp`), non-trivial cycle / SCC characterization of `EG`
   (`ctlSat_EG_iff_hasCycleIn`, `ctlSat_EG_iff_nonTrivialSCC`), and **Flagship Theorem 1**:
   executable bottom-up labeling (`ctlLabel_sound_complete`, `decideCTLSat_iff`) with elementary
   iterative (`iterWorkCost_le`) and bilinear (`bilinearWorkCost_le`) work-cost bounds.
3. **`PNP.CES86LinearModelCheckAndFairnessTheorem`**:
   - **Flagship Theorem 2 (Fair CTL & Fair-SCC Model Checking, CES86 §4):** Büchi / weak-fairness
     constraints (`Fairness`, `IsFairPath`, `fairCtlSat`), Fair-SCC characterization
     (`exists_fair_pathG_iff_fairSCC`, `fairCtlSat_EG_iff_fairSCC`), verified executable
     fair-CTL decider (`fairCtlLabel_sound_complete`, `decideFairCTLSat_iff`) with
     `O(|φ| · (|C| + 1) · (|S| + |R|))` bound (`fairWorkCost_le`), and explicit backward-BFS
     worklist propagation (`euBackward_exact_and_linear`, `bilinearCtlLabel_correct_and_bound`)
     achieving exact `≤ 3 · |φ| · (|S| + |R|)` bilinear edge-visit complexity.
   - **Flagship Theorem 3 (CTL vs. LTL Incomparability & Concurrency Benchmark):** Explicit
     3-state separation between linear `F G p` and branching `AF AG p` (`mBranch_all_paths_FG_p`,
     `mBranch_not_AF_AG_p`), trace-equivalent 3-state vs. 4-state separation proving
     unconditional linear-time non-expressibility of `AG EF p` (`mReset_traces_eq`,
     `not_traceDetermined_AGEFp`), and kernel-verified 8-state 2-process mutual-exclusion
     benchmark (`mutex_benchmark_complete`: safety, unfair starvation, and fair liveness).
4. **`PNP.CTLModelCheckingCES86Atlas`** (this module):
   Packages the three CES86 pillars, establishes a direct alternating-game embedding
   (`exAxGameATM_eval_iff`) mapping CTL `EX`/`AX` alternation formulas into
   `PNP.CKSAlternatingTMCore.ATM`, and connects CES86 to five live repository modules:
   `PNP.FiniteAutomata`, `PNP.CKSAPTimeEqPSPACETheorem`, `PNP.SelfReduciblePSPACE`,
   `PNP.SATTimeSpaceTradeoff`, and `PNP.GrandBarrierSynthesis`.

## Prior-Art Context and Honest Scope

- **Prior formalizations:** CTL, modal μ-calculus, and branching-time model checking have been
  formalized in Isabelle/HOL, Coq, and Lean, alongside the complementary linear-time
  automata-theoretic LTL verification framework of Vardi and Wolper (1994). Only the primary
  landmark DOI `10.1145/5397.5399` is cited here.
- **Explicit finite state spaces and step-count models:** The executable deciders
  (`decideCTLSat`, `decideFairCTLSat`) operate on explicit finite `Fintype S` (and bitmask
  `Fin n`) Kripke structures. The bilinear complexity theorem
  (`bilinearCtlLabel_correct_and_bound`, `euBackward_exact_and_linear`) proves exact node-pop
  and reverse-edge-visit accounting (`≤ 3 · |φ| · (|S| + |R|)`) in the graph RAM / worklist
  model rather than compiling the algorithm to a single-tape Turing machine. Likewise, the
  `exAxGameATM` bridge embeds the alternation-free fixpoint-free `EX`/`AX` fragment directly
  into `PNP.CKSAlternatingTMCore.ATM` configuration graphs, complementing CKS81's bottom-up
  fixed-point evaluator for `ALOGSPACE = P`.
-/

namespace PNP.CTLModelCheckingCES86Atlas

open PNP.CES86KripkeAndCTLSemanticsCore
open PNP.CES86FixedPointLabelingCore
open PNP.CES86LinearModelCheckAndFairnessTheorem

/-! ## Section 1: Direct Alternating-Game Embedding (`EX`/`AX` CTL → CKS81 `ATM`) -/

/-- Negation-normal-form modal alternation fragment (`EX`/`AX`, `∧`/`∨`, positive/negative
atomic propositions), isolating the alternation game structure of CTL next-state modalities. -/
inductive ModalGameFormula (AP : Type) where
  -- Positive atomic proposition `p`.
  | pos : AP → ModalGameFormula AP
  -- Negated atomic proposition `¬p`.
  | negAtom : AP → ModalGameFormula AP
  -- Universal conjunction `φ ∧ ψ`.
  | and : ModalGameFormula AP → ModalGameFormula AP → ModalGameFormula AP
  -- Existential disjunction `φ ∨ ψ`.
  | or : ModalGameFormula AP → ModalGameFormula AP → ModalGameFormula AP
  -- Existential next-state modality `EX φ`.
  | EX : ModalGameFormula AP → ModalGameFormula AP
  -- Universal next-state modality `AX φ`.
  | AX : ModalGameFormula AP → ModalGameFormula AP
  deriving DecidableEq, Repr

namespace ModalGameFormula

variable {AP : Type}

/-- Embed a `ModalGameFormula` into standard `CTLFormula`. -/
def toCTL : ModalGameFormula AP → CTLFormula AP
  | .pos p => .atom p
  | .negAtom p => .neg (.atom p)
  | .and φ ψ => .and φ.toCTL ψ.toCTL
  | .or φ ψ => .or φ.toCTL ψ.toCTL
  | .EX φ => .EX φ.toCTL
  | .AX φ => .AX φ.toCTL

/-- Game-tree depth of a `ModalGameFormula` (`0` for literals, `+ 1` per connective/modality). -/
def depth : ModalGameFormula AP → Nat
  | .pos _ => 0
  | .negAtom _ => 0
  | .and φ ψ => max φ.depth ψ.depth + 1
  | .or φ ψ => max φ.depth ψ.depth + 1
  | .EX φ => φ.depth + 1
  | .AX φ => φ.depth + 1

end ModalGameFormula

/-- Direct Chandra–Kozen–Stockmeyer alternating configuration-graph machine (`ATM`) for
evaluating `ModalGameFormula` over a finite `Fin n` Kripke structure:
`EX` and `∨` are existential (`.exist`) configurations; `AX` and `∧` are universal (`.univ`)
configurations; atomic literals are halting (`.acc` / `.rej`) configurations. -/
def exAxGameATM {n : Nat} {AP : Type} (M : KripkeStruct (Fin n) AP) :
    PNP.CKSAlternatingTMCore.ATM (Fin n × ModalGameFormula AP) where
  mode cfg :=
    match cfg.2 with
    | .pos p => if M.label cfg.1 p then .acc else .rej
    | .negAtom p => if M.label cfg.1 p then .rej else .acc
    | .and _ _ => .univ
    | .or _ _ => .exist
    | .EX _ => .exist
    | .AX _ => .univ
  next cfg :=
    match cfg.2 with
    | .pos _ => []
    | .negAtom _ => []
    | .and φ ψ => [(cfg.1, φ), (cfg.1, ψ)]
    | .or φ ψ => [(cfg.1, φ), (cfg.1, ψ)]
    | .EX φ => ((List.finRange n).filter (fun t => M.rel cfg.1 t)).map (fun t => (t, φ))
    | .AX φ => ((List.finRange n).filter (fun t => M.rel cfg.1 t)).map (fun t => (t, φ))

/-- **Exact `EX`/`AX` CTL-to-CKS81 `ATM` Game Equivalence (`exAxGameATM_eval_iff`):**
For every finite `Fin n` Kripke structure `M`, state `s`, `ModalGameFormula` `φ`, and depth
budget `d ≥ φ.depth`, the CKS81 alternating game-tree evaluator `(exAxGameATM M).eval d (s, φ)`
accepts iff `ctlSat M s φ.toCTL` holds. -/
theorem exAxGameATM_eval_iff {n : Nat} {AP : Type} (M : KripkeStruct (Fin n) AP)
    (φ : ModalGameFormula AP) :
    ∀ (s : Fin n) (d : Nat), φ.depth ≤ d →
      ((exAxGameATM M).eval d (s, φ) = true ↔ ctlSat M s φ.toCTL) := by
  induction φ with
  | pos p =>
      intro s d _
      rcases hb : M.label s p with _ | _
      · have hm : (exAxGameATM M).mode (s, .pos p) = .rej := by simp [exAxGameATM, hb]
        rw [PNP.CKSAlternatingTMCore.ATM.eval_rej d hm]
        simp [ModalGameFormula.toCTL, ctlSat, hb]
      · have hm : (exAxGameATM M).mode (s, .pos p) = .acc := by simp [exAxGameATM, hb]
        rw [PNP.CKSAlternatingTMCore.ATM.eval_acc d hm]
        simp [ModalGameFormula.toCTL, ctlSat, hb]
  | negAtom p =>
      intro s d _
      rcases hb : M.label s p with _ | _
      · have hm : (exAxGameATM M).mode (s, .negAtom p) = .acc := by simp [exAxGameATM, hb]
        rw [PNP.CKSAlternatingTMCore.ATM.eval_acc d hm]
        simp [ModalGameFormula.toCTL, ctlSat, hb]
      · have hm : (exAxGameATM M).mode (s, .negAtom p) = .rej := by simp [exAxGameATM, hb]
        rw [PNP.CKSAlternatingTMCore.ATM.eval_rej d hm]
        simp [ModalGameFormula.toCTL, ctlSat, hb]
  | and φ ψ ih₁ ih₂ =>
      intro s d hd
      cases d with
      | zero => simp [ModalGameFormula.depth] at hd
      | succ d' =>
          have hd1 : φ.depth ≤ d' := by simp [ModalGameFormula.depth] at hd; omega
          have hd2 : ψ.depth ≤ d' := by simp [ModalGameFormula.depth] at hd; omega
          have hm : (exAxGameATM M).mode (s, .and φ ψ) = .univ := rfl
          rw [PNP.CKSAlternatingTMCore.ATM.eval_succ_univ d' hm]
          have hnext : (exAxGameATM M).next (s, .and φ ψ) = [(s, φ), (s, ψ)] := rfl
          rw [hnext, ModalGameFormula.toCTL, ctlSat]
          simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq,
            ih₁ s d' hd1, ih₂ s d' hd2]
  | or φ ψ ih₁ ih₂ =>
      intro s d hd
      cases d with
      | zero => simp [ModalGameFormula.depth] at hd
      | succ d' =>
          have hd1 : φ.depth ≤ d' := by simp [ModalGameFormula.depth] at hd; omega
          have hd2 : ψ.depth ≤ d' := by simp [ModalGameFormula.depth] at hd; omega
          have hm : (exAxGameATM M).mode (s, .or φ ψ) = .exist := rfl
          rw [PNP.CKSAlternatingTMCore.ATM.eval_succ_exist d' hm, ModalGameFormula.toCTL,
            ctlSat_or_iff]
          have hnext : (exAxGameATM M).next (s, .or φ ψ) = [(s, φ), (s, ψ)] := rfl
          rw [hnext]
          simp only [List.mem_cons, List.mem_nil_iff, or_false, exists_eq_or_imp, exists_eq_left,
            ih₁ s d' hd1, ih₂ s d' hd2]
  | EX φ ih =>
      intro s d hd
      cases d with
      | zero => simp [ModalGameFormula.depth] at hd
      | succ d' =>
          have hd1 : φ.depth ≤ d' := by simp [ModalGameFormula.depth] at hd; omega
          have hm : (exAxGameATM M).mode (s, .EX φ) = .exist := rfl
          rw [PNP.CKSAlternatingTMCore.ATM.eval_succ_exist d' hm]
          simp only [exAxGameATM, List.mem_map, List.mem_filter, List.mem_finRange, true_and,
            ModalGameFormula.toCTL, ctlSat]
          constructor
          · rintro ⟨_, ⟨t, hrel, rfl⟩, heval⟩
            exact ⟨t, hrel, (ih t d' hd1).mp heval⟩
          · rintro ⟨t, hrel, hsat⟩
            exact ⟨(t, φ), ⟨t, hrel, rfl⟩, (ih t d' hd1).mpr hsat⟩
  | AX φ ih =>
      intro s d hd
      cases d with
      | zero => simp [ModalGameFormula.depth] at hd
      | succ d' =>
          have hd1 : φ.depth ≤ d' := by simp [ModalGameFormula.depth] at hd; omega
          have hm : (exAxGameATM M).mode (s, .AX φ) = .univ := rfl
          rw [PNP.CKSAlternatingTMCore.ATM.eval_succ_univ d' hm, ModalGameFormula.toCTL,
            ctlSat_AX_iff]
          simp only [exAxGameATM, List.mem_map, List.mem_filter, List.mem_finRange, true_and]
          constructor
          · intro hall t hrel
            exact (ih t d' hd1).mp (hall (t, φ) ⟨t, hrel, rfl⟩)
          · rintro hall _ ⟨t, hrel, rfl⟩
            exact (ih t d' hd1).mpr (hall t hrel)

/-! ## Section 2: The Three Clarke–Emerson–Sistla (1986) Pillars -/

/-- **Pillar 1 (`ces86_semantics_and_bisimulation_pillar`):**
Adequate-basis equivalence of full branching-time CTL (`FullCTL`) with `{EX, EU, EG}`,
bisimulation invariance of CTL and `FullCTL`, and trace-set preservation under bisimilarity. -/
theorem ces86_semantics_and_bisimulation_pillar :
    (∀ {S AP : Type} (M : KripkeStruct S AP) (φ : FullCTL AP) (s : S),
      fullCtlSat M s φ ↔ ctlSat M s φ.toAdequate) ∧
    (∀ {S₁ S₂ AP : Type} {M₁ : KripkeStruct S₁ AP} {M₂ : KripkeStruct S₂ AP}
      {s₁ : S₁} {s₂ : S₂}, Bisimilar M₁ M₂ s₁ s₂ →
      ∀ φ : CTLFormula AP, ctlSat M₁ s₁ φ ↔ ctlSat M₂ s₂ φ) ∧
    (∀ {S₁ S₂ AP : Type} {M₁ : KripkeStruct S₁ AP} {M₂ : KripkeStruct S₂ AP}
      {s₁ : S₁} {s₂ : S₂}, Bisimilar M₁ M₂ s₁ s₂ →
      ∀ φ : FullCTL AP, fullCtlSat M₁ s₁ φ ↔ fullCtlSat M₂ s₂ φ) ∧
    (∀ {S₁ S₂ AP : Type} {M₁ : KripkeStruct S₁ AP} {M₂ : KripkeStruct S₂ AP}
      {s₁ : S₁} {s₂ : S₂}, Bisimilar M₁ M₂ s₁ s₂ → traces M₁ s₁ = traces M₂ s₂) :=
  ⟨fun M φ s => fullCtlSat_iff_toAdequate M φ s,
   fun h φ => ctlSat_of_bisimilar h φ,
   fun h φ => fullCtlSat_bisimulation_invariant h φ,
   fun h => traces_eq_of_bisimilar h⟩

/-- **Pillar 2 (`ces86_fixpoint_and_bilinear_decider_pillar`):**
Tarski–Knaster fixed-point characterizations (`EU = lfp`, `EG = gfp`), finite Kleene
stabilization (`euIter`, `egIter`), non-trivial SCC characterization of `EG`, Flagship
Theorem 1 (`ctlLabel_sound_complete`, `decideCTLSat_iff`), and exact bilinear work bound
`≤ 3 · |φ| · (|S| + |R|)` (`bilinearCtlLabel_correct_and_bound`). -/
theorem ces86_fixpoint_and_bilinear_decider_pillar :
    (∀ {S AP : Type} (M : KripkeStruct S AP) (φ ψ : CTLFormula AP),
      satSet M (.EU φ ψ) = (euStepHom M (satSet M φ) (satSet M ψ)).lfp) ∧
    (∀ {S AP : Type} (M : KripkeStruct S AP) (φ : CTLFormula AP),
      satSet M (.EG φ) = (egStepHom M (satSet M φ)).gfp) ∧
    (∀ {S AP : Type} [Fintype S] [DecidableEq S] (M : KripkeStruct S AP) (φ : CTLFormula AP)
      (s : S),
      ctlSat M s (.EG φ) ↔
        ∃ C : Finset S, NonTrivialSCC M (fun u => ctlSat M u φ) C ∧
          ∃ c ∈ C, ReachWithin M (fun u => ctlSat M u φ) s c) ∧
    (∀ {S AP : Type} [Fintype S] [DecidableEq S] (M : KripkeStruct S AP) (s : S)
      (φ : CTLFormula AP), decideCTLSat M s φ = true ↔ ctlSat M s φ) ∧
    (∀ {S AP : Type} [Fintype S] [DecidableEq S] (M : KripkeStruct S AP) (φ : CTLFormula AP),
      (bilinearCtlLabel M φ).1 = ctlLabel M φ ∧
        (bilinearCtlLabel M φ).2 ≤ 3 * φ.size * graphSize M) :=
  ⟨fun M φ ψ => satSet_EU_eq_lfp M φ ψ,
   fun M φ => satSet_EG_eq_gfp M φ,
   fun M φ s => ctlSat_EG_iff_nonTrivialSCC M φ s,
   fun M s φ => decideCTLSat_iff M s φ,
   fun M φ => bilinearCtlLabel_correct_and_bound M φ⟩

/-- **Pillar 3 (`ces86_fairness_and_separations_pillar`):**
Fair-SCC characterization (`fairCtlSat_EG_iff_fairSCC`), verified Fair-CTL decider with
`O(|φ| · (|C| + 1) · (|S| + |R|))` bound (`decideFairCTLSat_iff`, `fairWorkCost_le`),
`F G p` vs. `AF AG p` branching-vs.-linear separation, unconditional trace-logic
non-expressibility of `AG EF p`, and the complete 2-process mutual exclusion benchmark. -/
theorem ces86_fairness_and_separations_pillar :
    (∀ {S AP : Type} [Fintype S] [DecidableEq S] (M : KripkeStruct S AP) (C : Fairness S)
      (s : S) (φ : CTLFormula AP), decideFairCTLSat M C s φ = true ↔ fairCtlSat M C s φ) ∧
    (∀ {S AP : Type} [Fintype S] (M : KripkeStruct S AP) (C : Fairness S) (φ : CTLFormula AP),
      fairWorkCost M C φ ≤ (C.length + 3) * φ.size * graphSize M) ∧
    ((∀ π : KPath mBranch 0, PathFG (fun u => mBranch.label u .p = true) π) ∧
      ¬ ctlSat mBranch 0 (.AF (.AG (.atom .p)))) ∧
    (traces mResetYes 0 = traces mResetNo 0 ∧ ¬ IsTraceDetermined ResetAP (.AG (.EF (.atom .p)))) ∧
    (ctlSat mutexKripke 0 mutexSafetySpec ∧
      ¬ ctlSat mutexKripke 0 mutexLiveness1Spec ∧
      fairCtlSat mutexKripke mutexFairness 0 mutexLiveness1Spec ∧
      fairCtlSat mutexKripke mutexFairness 0 mutexLiveness2Spec) :=
  ⟨fun M C s φ => decideFairCTLSat_iff M C s φ,
   fun M C φ => fairWorkCost_le M C φ,
   ⟨mBranch_all_paths_FG_p, mBranch_not_AF_AG_p⟩,
   ⟨mReset_traces_eq, not_traceDetermined_AGEFp⟩,
   mutex_benchmark_complete⟩

/-! ## Section 3: Five Cross-Module Atlas Bridges -/

/-- **Bridge 1 (`ces86_bridge_finite_automata`):**
Contrasts finite-state linear-word recognition in `PNP.FiniteAutomata` (`compile_accepts`,
`decideWord_iff`, `list_language_regular`) with branching-time Kripke model checking in CES86
(`decideCTLSat_iff`, `not_traceDetermined_AGEFp`): finite-word DFAs inspect linear traces,
whereas CTL distinguishes trace-equivalent branching structures (`mResetYes` vs. `mResetNo`). -/
theorem ces86_bridge_finite_automata :
    (∀ {S AP : Type} [Fintype S] [DecidableEq S] (M : KripkeStruct S AP) (s : S)
      (φ : CTLFormula AP), decideCTLSat M s φ = true ↔ ctlSat M s φ) ∧
    (traces mResetYes 0 = traces mResetNo 0 ∧ ¬ IsTraceDetermined ResetAP (.AG (.EF (.atom .p)))) ∧
    (∀ {α : Type} [DecidableEq α] (words : List (List α)) (input : List α),
      PNP.FiniteAutomata.decideWord words input = true ↔ input ∈ words) ∧
    (∀ {α : Type} [DecidableEq α] (words : List (List α)),
      Language.IsRegular ({input | input ∈ words} : Language α)) :=
  ⟨fun M s φ => decideCTLSat_iff M s φ,
   ⟨mReset_traces_eq, not_traceDetermined_AGEFp⟩,
   fun words input => PNP.FiniteAutomata.decideWord_iff words input,
   fun words => PNP.FiniteAutomata.list_language_regular words⟩

/-- **Bridge 2 (`ces86_bridge_cks_alternation`):**
Unites our direct CTL-to-CKS81 `ATM` game embedding (`exAxGameATM_eval_iff`) and CES86's
bilinear bottom-up fixed-point labeling (`bilinearCtlLabel_correct_and_bound`) with
Chandra–Kozen–Stockmeyer's `ALOGSPACE = P` bottom-up fixed-point simulation
(`alogspace_p_simulations`) and `APTIME = PSPACE` (`aptime_pspace_simulations`, `qbfATM_eval`):
existential/universal CTL next-state games directly instantiate CKS81 alternation, and
polynomial-time CTL model checking shares the bottom-up finite-graph fixed-point mechanism of
`ALOGSPACE ⊆ P` while remaining exponentially faster than `PSPACE`-complete linear-time LTL. -/
theorem ces86_bridge_cks_alternation :
    (∀ {n : Nat} {AP : Type} (M : KripkeStruct (Fin n) AP) (φ : ModalGameFormula AP)
      (s : Fin n) (d : Nat), φ.depth ≤ d →
      ((exAxGameATM M).eval d (s, φ) = true ↔ ctlSat M s φ.toCTL)) ∧
    (∀ {S AP : Type} [Fintype S] [DecidableEq S] (M : KripkeStruct S AP) (φ : CTLFormula AP),
      (bilinearCtlLabel M φ).1 = ctlLabel M φ ∧
        (bilinearCtlLabel M φ).2 ≤ 3 * φ.size * graphSize M) ∧
    (∀ (qs : List Bool) (f : PNP.FiniteSearch.Formula qs.length),
      PNP.CKSAPTimeEqPSPACETheorem.qbfATM.eval qs.length ⟨qs, f⟩ =
        PNP.SelfReduciblePSPACE.evalQBF qs f) ∧
    (∀ L, PNP.CKSAPTimeEqPSPACETheorem.ALOGSPACE L →
      ∃ (Q Γ : Type) (_ : Fintype Q) (_ : DecidableEq Q) (_ : Fintype Γ) (_ : DecidableEq Γ)
        (M : PNP.CKSAlternatingTMCore.TapeATM Q Γ) (c b : ℕ), ∀ x : List Bool,
        (L x = true ↔ M.init ∈ PNP.CKSAlternatingTimeVsSpaceCore.labels (M.toATM x)
            (PNP.CKSAlternatingTimeVsSpaceCore.cfgSet x.length (c * Nat.log 2 x.length + c))
            (PNP.CKSAlternatingTimeVsSpaceCore.cfgSet (Q := Q) (Γ := Γ) x.length
              (c * Nat.log 2 x.length + c)).card) ∧
        (PNP.CKSAlternatingTimeVsSpaceCore.cfgSet (Q := Q) (Γ := Γ) x.length
          (c * Nat.log 2 x.length + c)).card ≤
          Fintype.card Q * ((x.length + 1) * ((c * Nat.log 2 x.length + c) *
            ((Fintype.card Γ + 1) ^ c * (x.length + 1) ^ (c * Fintype.card Γ)))) ∧
        PNP.CKSAlternatingTimeVsSpaceCore.fixpointTests (M.toATM x)
          (PNP.CKSAlternatingTimeVsSpaceCore.cfgSet x.length (c * Nat.log 2 x.length + c)) ≤
          (PNP.CKSAlternatingTimeVsSpaceCore.cfgSet (Q := Q) (Γ := Γ) x.length
            (c * Nat.log 2 x.length + c)).card *
            (PNP.CKSAlternatingTimeVsSpaceCore.cfgSet (Q := Q) (Γ := Γ) x.length
              (c * Nat.log 2 x.length + c)).card * (b + 1)) ∧
    (∀ L, PNP.CKSAPTimeEqPSPACETheorem.APTIME L →
      PNP.CKSAPTimeEqPSPACETheorem.APTIME (fun x => !L x)) :=
  ⟨fun M φ s d hd => exAxGameATM_eval_iff M φ s d hd,
   fun M φ => bilinearCtlLabel_correct_and_bound M φ,
   PNP.CKSAPTimeEqPSPACETheorem.qbfATM_eval,
   PNP.CKSAPTimeEqPSPACETheorem.alogspace_p_simulations.1,
   PNP.CKSAPTimeEqPSPACETheorem.aptime_pspace_simulations.2.2⟩

/-- **Bridge 3 (`ces86_bridge_self_reducible_pspace`):**
Juxtaposes CTL's bilinear `O(|φ| · (|S| + |R|))` polynomial-time verification and Fair-CTL's
`O(|φ| · (|C| + 1) · (|S| + |R|))` decidability with the `PSPACE`-complete `TQBF` regime in
`PNP.SelfReduciblePSPACE` (`passesQBFLocalTests_iff_correct`, `bstarQBF_collapsing`,
`no_uniform_qbf_collapsing_solver`). -/
theorem ces86_bridge_self_reducible_pspace :
    (∀ {S AP : Type} [Fintype S] [DecidableEq S] (M : KripkeStruct S AP) (φ : CTLFormula AP),
      (bilinearCtlLabel M φ).1 = ctlLabel M φ ∧
        (bilinearCtlLabel M φ).2 ≤ 3 * φ.size * graphSize M) ∧
    (∀ run : PNP.SelfReduciblePSPACE.BoundedQBFCandidate,
      (∀ qs f, PNP.SelfReduciblePSPACE.qbfLocalTest run qs f = true) ↔
        (∀ qs f, run qs f = some (PNP.SelfReduciblePSPACE.evalQBF qs f))) ∧
    PNP.SelfReduciblePSPACE.QBFCollapsingOracle PNP.SelfReduciblePSPACE.bstarQBF ∧
    (¬ ∃ e : Nat, ∀ A : PNP.OracleCircuit.Word → Bool,
      PNP.SelfReduciblePSPACE.QBFCollapsingOracle A →
      ∃ c k : Nat, ∀ x : PNP.OracleCircuit.Word, ∃ b : Bool,
        PNP.OracleTapeMachine.evalCode e A x (c * (x.length + 1) ^ k) = some b ∧
        (b = true ↔ PNP.SelfReduciblePSPACE.OracleQBF.Sat A x)) :=
  ⟨fun M φ => bilinearCtlLabel_correct_and_bound M φ,
   PNP.SelfReduciblePSPACE.passesQBFLocalTests_iff_correct,
   PNP.SelfReduciblePSPACE.bstarQBF_collapsing,
   PNP.SelfReduciblePSPACE.no_uniform_qbf_collapsing_solver⟩

/-- **Bridge 4 (`ces86_bridge_sat_time_space_tradeoff`):**
Pairs CES86's explicit work-cost upper bounds (`iterWorkCost_le`, `bilinearWorkCost_le`,
`fairWorkCost_le`) with `PNP.SATTimeSpaceTradeoff`'s alternating indirect-diagonalization
time–space lower bounds (`one_round_indirect_diag_contradiction`) and finite-exponent ceiling
barrier (`indirect_diag_ceiling_barrier`, `indirect_diag_barrier_model`). -/
theorem ces86_bridge_sat_time_space_tradeoff :
    (∀ {S AP : Type} [Fintype S] (M : KripkeStruct S AP) (φ : CTLFormula AP),
      bilinearWorkCost M φ ≤ 3 * φ.size * graphSize M) ∧
    (∀ {S AP : Type} [Fintype S] (M : KripkeStruct S AP) (C : Fairness S) (φ : CTLFormula AP),
      fairWorkCost M C φ ≤ (C.length + 3) * φ.size * graphSize M) ∧
    (∀ {Lang : Type} (sys : PNP.SATTimeSpaceTradeoff.TimeSpaceSystem Lang) {c ε : ℚ},
      0 ≤ c → 0 ≤ ε → PNP.SATTimeSpaceTradeoff.SATInDTIMESpace sys c ε →
      sys.D ^ 2 * c * (c + ε) < 2 → False) ∧
    (∀ (D c ε a₀ : ℚ), 1 ≤ D → 2 ≤ c → 0 ≤ ε → 0 < a₀ →
      (∀ r : Nat, a₀ ≤ PNP.SATTimeSpaceTradeoff.iterOneRoundExp D c ε a₀ r) ∧
      (∀ r : Nat, a₀ ≤ PNP.SATTimeSpaceTradeoff.iterTwoRoundExp D c ε a₀ r) ∧
      ¬ (D ^ 2 * c * (c + ε) < 2) ∧
      ¬ (D ^ 3 * c ^ 2 * (c + ε) < 2) ∧
      ¬ (c ^ 2 < c + 1)) ∧
    PNP.SATTimeSpaceTradeoff.SATInDTIMESpace PNP.SATTimeSpaceTradeoff.barrierModel 2 0 :=
  ⟨fun M φ => bilinearWorkCost_le M φ,
   fun M C φ => fairWorkCost_le M C φ,
   PNP.SATTimeSpaceTradeoff.one_round_indirect_diag_contradiction,
   PNP.SATTimeSpaceTradeoff.indirect_diag_ceiling_barrier,
   PNP.SATTimeSpaceTradeoff.indirect_diag_barrier_model⟩

/-- **Bridge 5 (`ces86_bridge_grand_barrier_synthesis`):**
Situates CES86's kernel-verified mutual-exclusion concurrency benchmark
(`mutex_benchmark_complete`) and unconditional branching-vs.-linear separations
(`mBranch_not_AF_AG_p`, `not_traceDetermined_AGEFp`) alongside the constructive circuit
lower-bound core of `PNP.GrandBarrierSynthesis`
(`unconditional_constructive_separations_choice_free`). -/
theorem ces86_bridge_grand_barrier_synthesis :
    (ctlSat mutexKripke 0 mutexSafetySpec ∧
      ¬ ctlSat mutexKripke 0 mutexLiveness1Spec ∧
      fairCtlSat mutexKripke mutexFairness 0 mutexLiveness1Spec ∧
      fairCtlSat mutexKripke mutexFairness 0 mutexLiveness2Spec) ∧
    ¬ IsTraceDetermined ResetAP (.AG (.EF (.atom .p))) ∧
    (¬PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang ∧
      (∀ c k : Nat,
        PNP.KannanTheorem.InPolySigma3 (PNP.KannanTheorem.kannanHardLang c k) ∧
        ∀ n ≥ 2 ^ (c + k + 5),
          ¬PNP.ConstructiveKarpLipton.HasCircuitOfBitSize
            (PNP.KannanTheorem.kannanHardLang c k) n (c * (n + 1) ^ k))) :=
  ⟨mutex_benchmark_complete,
   not_traceDetermined_AGEFp,
   ⟨PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free.2.1,
    PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free.2.2.1⟩⟩

/-! ## Section 4: Master Atlas -/

/-- **Clarke–Emerson–Sistla (1986) Master Atlas (`ces86_ctl_model_checking_atlas`):**
Single-entry summary uniting adequate-basis equivalence, bisimulation invariance, Tarski–Knaster
fixed-point soundness and completeness, bilinear `O(|φ| · (|S| + |R|))` backward-BFS model
checking, Fair-CTL Fair-SCC verification, `F G p` vs. `AF AG p` and `AG EF p` trace-logic
separations, the 2-process mutual exclusion benchmark, the `EX`/`AX` CKS81 `ATM` game embedding,
and all five cross-module bridges. -/
theorem ces86_ctl_model_checking_atlas :
    (∀ {S AP : Type} (M : KripkeStruct S AP) (φ : FullCTL AP) (s : S),
      fullCtlSat M s φ ↔ ctlSat M s φ.toAdequate) ∧
    (∀ {S₁ S₂ AP : Type} {M₁ : KripkeStruct S₁ AP} {M₂ : KripkeStruct S₂ AP}
      {s₁ : S₁} {s₂ : S₂}, Bisimilar M₁ M₂ s₁ s₂ →
      ∀ φ : CTLFormula AP, ctlSat M₁ s₁ φ ↔ ctlSat M₂ s₂ φ) ∧
    (∀ {S AP : Type} [Fintype S] [DecidableEq S] (M : KripkeStruct S AP) (s : S)
      (φ : CTLFormula AP), decideCTLSat M s φ = true ↔ ctlSat M s φ) ∧
    (∀ {S AP : Type} [Fintype S] [DecidableEq S] (M : KripkeStruct S AP) (φ : CTLFormula AP),
      (bilinearCtlLabel M φ).1 = ctlLabel M φ ∧
        (bilinearCtlLabel M φ).2 ≤ 3 * φ.size * graphSize M) ∧
    (∀ {S AP : Type} [Fintype S] [DecidableEq S] (M : KripkeStruct S AP) (C : Fairness S)
      (s : S) (φ : CTLFormula AP), decideFairCTLSat M C s φ = true ↔ fairCtlSat M C s φ) ∧
    (∀ {S AP : Type} [Fintype S] (M : KripkeStruct S AP) (C : Fairness S) (φ : CTLFormula AP),
      fairWorkCost M C φ ≤ (C.length + 3) * φ.size * graphSize M) ∧
    ((∀ π : KPath mBranch 0, PathFG (fun u => mBranch.label u .p = true) π) ∧
      ¬ ctlSat mBranch 0 (.AF (.AG (.atom .p)))) ∧
    (traces mResetYes 0 = traces mResetNo 0 ∧ ¬ IsTraceDetermined ResetAP (.AG (.EF (.atom .p)))) ∧
    (ctlSat mutexKripke 0 mutexSafetySpec ∧
      ¬ ctlSat mutexKripke 0 mutexLiveness1Spec ∧
      fairCtlSat mutexKripke mutexFairness 0 mutexLiveness1Spec ∧
      fairCtlSat mutexKripke mutexFairness 0 mutexLiveness2Spec) ∧
    (∀ {n : Nat} {AP : Type} (M : KripkeStruct (Fin n) AP) (φ : ModalGameFormula AP)
      (s : Fin n) (d : Nat), φ.depth ≤ d →
      ((exAxGameATM M).eval d (s, φ) = true ↔ ctlSat M s φ.toCTL)) ∧
    (∀ {α : Type} [DecidableEq α] (words : List (List α)) (input : List α),
      PNP.FiniteAutomata.decideWord words input = true ↔ input ∈ words) ∧
    PNP.SelfReduciblePSPACE.QBFCollapsingOracle PNP.SelfReduciblePSPACE.bstarQBF ∧
    PNP.SATTimeSpaceTradeoff.SATInDTIMESpace PNP.SATTimeSpaceTradeoff.barrierModel 2 0 ∧
    ¬PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang :=
  ⟨fun M φ s => fullCtlSat_iff_toAdequate M φ s,
   fun h φ => ctlSat_of_bisimilar h φ,
   fun M s φ => decideCTLSat_iff M s φ,
   fun M φ => bilinearCtlLabel_correct_and_bound M φ,
   fun M C s φ => decideFairCTLSat_iff M C s φ,
   fun M C φ => fairWorkCost_le M C φ,
   ⟨mBranch_all_paths_FG_p, mBranch_not_AF_AG_p⟩,
   ⟨mReset_traces_eq, not_traceDetermined_AGEFp⟩,
   mutex_benchmark_complete,
   fun M φ s d hd => exAxGameATM_eval_iff M φ s d hd,
   fun words input => PNP.FiniteAutomata.decideWord_iff words input,
   PNP.SelfReduciblePSPACE.bstarQBF_collapsing,
   PNP.SATTimeSpaceTradeoff.indirect_diag_barrier_model,
   PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free.2.1⟩

end PNP.CTLModelCheckingCES86Atlas
