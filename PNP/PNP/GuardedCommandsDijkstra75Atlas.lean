/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.Dijkstra75GuardedCommandCore
import PNP.Dijkstra75WPHealthinessCore
import PNP.Dijkstra75CompletenessAndDemonicTheorem
import PNP.ComputablePeanoProof
import PNP.FiniteAutomata
import PNP.CKSAPTimeEqPSPACETheorem
import PNP.SelfReduciblePSPACE
import PNP.GrandBarrierSynthesis

/-!
# Dijkstra (1975) Guarded Commands Atlas and Cross-Module Bridges

This atlas module packages the formalization of Edsger W. Dijkstra's 1975 guarded-command
calculus (*Guarded commands, nondeterminacy and formal derivation of programs*,
*Communications of the ACM* 18(8):453–457, August 1975, `doi:10.1145/360933.360975`) and
establishes five machine-checked bridges to live modules in this repository:

1. **Bridge 1 (`PNP.CKSAPTimeEqPSPACETheorem` / `PNP.CKSAlternatingTMCore`):**
   **Demonic `wp` as Universal (`∀`) Branching in Alternating Computation Trees.**
   Given any finite-state transition system compiled to a guarded repetition `do gs od` where each
   guarded branch deterministically updates state `σ ↦ f σ`, we build an explicit universal-only
   CKS alternating machine (`demonicLoopATM`) whose accepting computation tree `ATM.Accepts` and
   depth-`k` minimax evaluator `ATM.eval k` coincide **exactly** with `wp (.doOd gs) Q` and
   Dijkstra's `k`-th finite-iteration approximant `wpDoIter gs Q k` (`demonicLoopATM_eval_iff_wpDoIter`,
   `demonicLoopATM_accepts_iff_wp`). Paired directly with CKS `aptime_pspace_simulations` and
   `alogspace_p_simulations`.
2. **Bridge 2 (`PNP.ComputablePeanoProof`):**
   **Total-Correctness `wp` Specifications vs. Primitive-Recursive Peano Proof Checking.**
   Pairs `PNP.ComputablePeanoProof.checkProofPeanoNat_primrec` and `primrecRel_proof_peano` with
   `wp`-verified total-correctness specifications (`wp_gcdProg_correct`, `wp_divProg_correct`),
   showing that verifying a Peano proof of a total-correctness postcondition is primitive recursive
   while semantic `wp` total correctness holds unconditionally over all inputs `a, b : Nat`.
3. **Bridge 3 (`PNP.FiniteAutomata`):**
   **Verified `DFA → Deterministic GCL` Compiler vs. Guarded Nondeterminism.**
   Every finite-state `DFA Bool (Fin n)` and input word `w : List Bool` compiles into a
   syntactically deterministic `GCL` command `compileDFARun M w` (`compileDFARun_deterministic`)
   whose `wp` acceptance predicate coincides identically with `w ∈ M.accepts`
   (`wp_compileDFARun_accepts`). Instantiated on `PNP.FiniteAutomata.diagonalDFA run p`, every
   finite diagonal language `FiniteDiagonal.language run p` is decided by `wp` of a deterministic
   `GCL` program obeying Law 4 disjunctivity with equality, contrasting with `nondetCoin` whose
   Law 4 inclusion is strictly proper.
4. **Bridge 4 (`PNP.SelfReduciblePSPACE`):**
   **Universal-Quantifier Spoofing Barrier vs. Demonic `wp` Soundness.**
   Pairs `PNP.SelfReduciblePSPACE.universal_one_sided_spoofing_barrier` (one-sided spoofing of
   purely universal `∀`-QBF formulas) and `no_uniform_qbf_collapsing_solver` with demonic `wp`
   operational completeness (`wp_iff_mustTerm_and_eval`) and the Law 4 sharpness counterexample
   `nondetCoin_law4_strict`, highlighting that demonic `∀`-branching requires *every* branch to
   satisfy the postcondition rather than a single existential witness.
5. **Bridge 5 (`PNP.GrandBarrierSynthesis`):**
   **Program-Derivation Total Correctness Alongside the Seven-Way `¬ InP satWord` Equivalence.**
   Packages Dijkstra's five healthiness laws, operational completeness, and verified derivations
   alongside `PNP.GrandBarrierSynthesis.seven_way_not_inP_satWord_equivalence` (keeping
   `SATCertificate.InP SATCertificate.satWord` completely neutral and unresolved).

## Prior Art and Scope Disclosure

- **Foundational literature:** Edsger W. Dijkstra (1975), *Guarded commands, nondeterminacy and
  formal derivation of programs*, Comm. ACM 18(8):453–457, `doi:10.1145/360933.360975`; Edsger W.
  Dijkstra (1976), *A Discipline of Programming*; C. A. R. Hoare (1969), *An Axiomatic Basis for
  Computer Programming*; Ralph-Johan Back & Joakim von Wright, *Refinement Calculus*.
- **Mechanization prior art:** Prior formalizations of guarded commands, weakest preconditions,
  and refinement calculi exist in Isabelle/HOL, Coq, and Lean.
- **Scope notes:**
  - `GCL` in this four-module package models **finite-branching bounded nondeterminism** (finite
    lists of guarded branches), which is why Law 5 (`ω`-continuity) holds for all `Cmd` while
    unbounded demonic choice (`wpChooseAnyNat`) violates Law 5. Unbounded angelic/demonic choice
    operators from Back–von Wright refinement calculus are outside the `Cmd` grammar.
  - Predicates are represented **semantically** (`Pred := State → Prop`) rather than as a
    syntactic first-order assertion language with an explicit substitution lemma and Cook relative
    completeness encoding.
  - Nothing in these modules assumes or resolves `P = NP` or any open complexity separation.
-/

namespace PNP.Dijkstra75.Atlas

open PNP.Dijkstra75
open PNP.CKSAlternatingTMCore PNP.CKSAlternatingTimeVsSpaceCore PNP.CKSAPTimeEqPSPACETheorem

/-! ## Bridge 1: Demonic `wp` as Universal (`∀`) Branching in CKS Alternating Machines -/

/-- A guarded-assignment branch `(b, x, e)` represents the guarded command `b → x := e`. -/
abbrev AssignGuard := BExpr × Var × AExpr

/-- Convert a list of guarded assignments into a `GCL` guarded command list. -/
def assignGuardsToCmds (gs : List AssignGuard) : List (BExpr × Cmd) :=
  gs.map (fun g => (g.1, .assign g.2.1 g.2.2))

/-- Next-state list of all enabled guarded assignments from state `σ`. -/
def enabledNextStates (gs : List AssignGuard) (σ : State) : List State :=
  (gs.filter (fun g => evalBExpr g.1 σ)).map (fun g => update σ g.2.1 (evalAExpr g.2.2 σ))

/-- Membership characterization for `enabledNextStates`. -/
theorem mem_enabledNextStates_iff (gs : List AssignGuard) (σ σ' : State) :
    σ' ∈ enabledNextStates gs σ ↔
      ∃ g ∈ gs, evalBExpr g.1 σ = true ∧ σ' = update σ g.2.1 (evalAExpr g.2.2 σ) := by
  simp only [enabledNextStates, List.mem_map, List.mem_filter]
  constructor
  · rintro ⟨g, ⟨hg, hb⟩, rfl⟩
    exact ⟨g, hg, hb, rfl⟩
  · rintro ⟨g, hg, hb, rfl⟩
    exact ⟨g, ⟨hg, hb⟩, rfl⟩

/-- `anyGuard (assignGuardsToCmds gs) σ` holds iff `enabledNextStates gs σ` is nonempty. -/
theorem anyGuard_assignGuards_iff_nonempty (gs : List AssignGuard) (σ : State) :
    anyGuard (assignGuardsToCmds gs) σ ↔ enabledNextStates gs σ ≠ [] := by
  constructor
  · rintro ⟨c, hc, hb⟩ hNil
    simp only [assignGuardsToCmds, List.mem_map] at hc
    rcases hc with ⟨g, hg, rfl⟩
    have hMem : update σ g.2.1 (evalAExpr g.2.2 σ) ∈ enabledNextStates gs σ :=
      (mem_enabledNextStates_iff gs σ _).mpr ⟨g, hg, hb, rfl⟩
    rw [hNil] at hMem
    cases hMem
  · intro hNe
    cases hEq : enabledNextStates gs σ with
    | nil => exact False.elim (hNe hEq)
    | cons s _ =>
      have hMem : s ∈ enabledNextStates gs σ := by rw [hEq]; exact List.mem_cons_self ..
      rcases (mem_enabledNextStates_iff gs σ s).mp hMem with ⟨g, hg, hb, _⟩
      exact ⟨(g.1, .assign g.2.1 g.2.2),
        List.mem_map.mpr ⟨g, hg, rfl⟩, hb⟩

/-- **Universal-Only CKS Alternating Machine for a Demonic `do ... od` Loop:**
for a decidable postcondition `q : State → Bool` and guarded-assignment list `gs`:
- If no guard holds (`¬ anyGuard`), the state halts as `.acc` when `q σ = true` and `.rej` when
  `q σ = false`.
- If at least one guard holds (`anyGuard`), the state is a **universal** (`Mode.univ`) CKS
  configuration whose finite successor list is `enabledNextStates gs σ`, capturing demonic choice
  (all enabled transitions must accept). -/
def demonicLoopATM (gs : List AssignGuard) (q : State → Bool) : ATM State where
  mode σ :=
    if anyGuardBool (assignGuardsToCmds gs) σ then
      .univ
    else if q σ then
      .acc
    else
      .rej
  next σ := enabledNextStates gs σ

/-- Exact step-for-step identity between CKS depth-`k` universal game-tree evaluation
`(demonicLoopATM gs q).eval k σ = true` and Dijkstra's `k`-th finite-iteration approximant
`wpDoIter (assignGuardsToCmds gs) (fun s => q s = true) k σ`. -/
theorem demonicLoopATM_eval_iff_wpDoIter (gs : List AssignGuard) (q : State → Bool) :
    ∀ k σ, (demonicLoopATM gs q).eval k σ = true ↔
      wpDoIter (assignGuardsToCmds gs) (fun s => q s = true) k σ
  | 0, σ => by
    rw [ATM.eval_zero_iff, wpDoIter_zero]
    dsimp only [demonicLoopATM]
    cases hA : anyGuardBool (assignGuardsToCmds gs) σ with
    | true =>
      have hAny : anyGuard (assignGuardsToCmds gs) σ :=
        (anyGuardBool_eq_true_iff _ _).mp hA
      simp [hAny]
    | false =>
      have hNo : ¬ anyGuard (assignGuardsToCmds gs) σ :=
        (anyGuardBool_eq_false_iff _ _).mp hA
      cases hq : q σ <;> simp [hNo]
  | k + 1, σ => by
    rw [wpDoIter_succ, wpDoIter_zero, wp_ifFi]
    cases hA : anyGuardBool (assignGuardsToCmds gs) σ with
    | false =>
      have hNo : ¬ anyGuard (assignGuardsToCmds gs) σ :=
        (anyGuardBool_eq_false_iff _ _).mp hA
      cases hq : q σ with
      | true =>
        have hMode : (demonicLoopATM gs q).mode σ = .acc := by
          simp [demonicLoopATM, hNo, hq]
        simp [ATM.eval_succ_acc k hMode, hNo]
      | false =>
        have hMode : (demonicLoopATM gs q).mode σ = .rej := by
          simp [demonicLoopATM, hNo, hq]
        simp [ATM.eval_succ_rej k hMode, hNo]
    | true =>
      have hAny : anyGuard (assignGuardsToCmds gs) σ :=
        (anyGuardBool_eq_true_iff _ _).mp hA
      have hMode : (demonicLoopATM gs q).mode σ = .univ := by
        simp [demonicLoopATM, hAny]
      rw [ATM.eval_succ_univ k hMode]
      constructor
      · intro hAll
        refine Or.inr ⟨hAny, fun c hc hb => ?_⟩
        simp only [assignGuardsToCmds, List.mem_map] at hc
        rcases hc with ⟨g, hg, rfl⟩
        rw [wp_assign]
        have hMem : update σ g.2.1 (evalAExpr g.2.2 σ) ∈ (demonicLoopATM gs q).next σ :=
          (mem_enabledNextStates_iff gs σ _).mpr ⟨g, hg, hb, rfl⟩
        exact (demonicLoopATM_eval_iff_wpDoIter gs q k _).mp (hAll _ hMem)
      · rintro (⟨hNo, _⟩ | ⟨_, hB⟩)
        · exact False.elim (hNo hAny)
        · intro σ' hMem
          rcases (mem_enabledNextStates_iff gs σ σ').mp hMem with ⟨g, hg, hb, rfl⟩
          have hc : (g.1, Cmd.assign g.2.1 g.2.2) ∈ assignGuardsToCmds gs :=
            List.mem_map.mpr ⟨g, hg, rfl⟩
          have hwp := hB _ hc hb
          rw [wp_assign] at hwp
          exact (demonicLoopATM_eval_iff_wpDoIter gs q k _).mpr hwp

/-- **Exact Equivalence of CKS Universal Acceptance Trees and Dijkstra's `wp`:**
`(demonicLoopATM gs q).Accepts σ ↔ wp (.doOd (assignGuardsToCmds gs)) (fun s => q s = true) σ`. -/
theorem demonicLoopATM_accepts_iff_wp (gs : List AssignGuard) (q : State → Bool) (σ : State) :
    (demonicLoopATM gs q).Accepts σ ↔
      wp (.doOd (assignGuardsToCmds gs)) (fun s => q s = true) σ := by
  rw [ATM.accepts_iff_exists_eval, wp_doOd]
  exact exists_congr (fun k => demonicLoopATM_eval_iff_wpDoIter gs q k σ)

/-- Guarded-assignment presentation of Dijkstra's Euclidean `gcd` loop, matching `gcdGuards`. -/
def gcdAssignGuards : List AssignGuard :=
  [ (BExpr.gt (.var varX) (.var varY), varX, .sub (.var varX) (.var varY))
  , (BExpr.gt (.var varY) (.var varX), varY, .sub (.var varY) (.var varX)) ]

/-- Compiling `gcdAssignGuards` produces `gcdGuards` identically. -/
theorem assignGuardsToCmds_gcd : assignGuardsToCmds gcdAssignGuards = gcdGuards := rfl

/-- Dijkstra's Euclidean `gcd` loop accepts as a universal CKS alternating computation tree on
every positive input `(a, b)`. -/
theorem gcd_demonicLoopATM_accepts (a b : Nat) (ha : 0 < a) (hb : 0 < b) (σ : State)
    (hx : σ varX = a) (hy : σ varY = b) :
    (demonicLoopATM gcdAssignGuards
      (fun s => decide (s varX = Nat.gcd a b ∧ s varY = Nat.gcd a b))).Accepts σ := by
  rw [demonicLoopATM_accepts_iff_wp, assignGuardsToCmds_gcd]
  refine wp_monotonic gcdProg ?_ σ (wp_gcdProg_correct a b ha hb σ hx hy)
  intro s hs
  exact decide_eq_true hs

/-- **Bridge 1 (`bridge_demonic_wp_cks_universal_alternation`):**
Links demonic `wp` directly to CKS alternating computation trees (`demonicLoopATM_accepts_iff_wp`,
`demonicLoopATM_eval_iff_wpDoIter`, and `gcd_demonicLoopATM_accepts`) alongside the CKS
`APTIME ⊆ PSPACE` depth-first path-replay simulation (`aptime_pspace_simulations`). -/
theorem bridge_demonic_wp_cks_universal_alternation :
    -- (1) Exact Kleene-depth and tree-acceptance correspondence:
    (∀ (gs : List AssignGuard) (q : State → Bool) (k : Nat) (σ : State),
      (demonicLoopATM gs q).eval k σ = true ↔
        wpDoIter (assignGuardsToCmds gs) (fun s => q s = true) k σ) ∧
    (∀ (gs : List AssignGuard) (q : State → Bool) (σ : State),
      (demonicLoopATM gs q).Accepts σ ↔
        wp (.doOd (assignGuardsToCmds gs)) (fun s => q s = true) σ) ∧
    -- (2) Concrete CKS universal-tree acceptance of Dijkstra's Euclidean `gcd`:
    (∀ a b, 0 < a → 0 < b → ∀ σ, σ varX = a → σ varY = b →
      (demonicLoopATM gcdAssignGuards
        (fun s => decide (s varX = Nat.gcd a b ∧ s varY = Nat.gcd a b))).Accepts σ) ∧
    -- (3) CKS `APTIME ⊆ PSPACE` path-replay simulation for alternating tape machines:
    (∀ L, APTIME L →
      ∃ (Q Γ : Type) (M : TapeATM Q Γ) (k b : ℕ), ∀ x : List Bool,
        dfsEval (M.toATM x) M.init (x.length ^ k + k) [] = L x ∧
        ∀ t' q, Calls (M.toATM x) M.init (x.length ^ k + k) [] t' q →
          q.length ≤ x.length ^ k + k ∧ (∀ i ∈ q, i < b) ∧
            ∃ d, follow (M.toATM x) M.init q = some d ∧ d.size ≤ x.length ^ k + k + 1) :=
  ⟨demonicLoopATM_eval_iff_wpDoIter,
   demonicLoopATM_accepts_iff_wp,
   gcd_demonicLoopATM_accepts,
   aptime_pspace_simulations.1⟩

/-! ## Bridge 2: Computable Peano Proof Checking vs. `wp` Total Correctness -/

/-- **Bridge 2 (`bridge_peano_proof_check_and_wp_derivations`):**
Pairs the primitive-recursive Peano proof checker `PNP.ComputablePeanoProof.checkProofPeanoNat_primrec`
(which decides whether a natural-number proof code `d` proves sentence `φ` in `Peano`) with
Dijkstra's operational `wp` completeness and the kernel-verified `gcd` and `div` derivations. -/
theorem bridge_peano_proof_check_and_wp_derivations :
    Primrec₂ PNP.ComputablePeanoProof.checkProofPeanoNat ∧
    (∀ S Q σ, wp S Q σ ↔ MustTerm S σ ∧ ∀ σ', Eval S σ σ' → Q σ') ∧
    (∀ a b, 0 < a → 0 < b → ∀ σ, σ varX = a → σ varY = b →
      wp gcdProg (fun σ' => σ' varX = Nat.gcd a b ∧ σ' varY = Nat.gcd a b) σ) ∧
    (∀ a b, 0 < b → ∀ σ, σ varX = a → σ varY = b →
      wp divProg (fun σ' =>
        σ' varQ = a / b ∧ σ' varR = a % b ∧ a = σ' varQ * b + σ' varR ∧ σ' varR < b) σ) :=
  ⟨PNP.ComputablePeanoProof.checkProofPeanoNat_primrec,
   wp_iff_mustTerm_and_eval,
   wp_gcdProg_correct,
   wp_divProg_correct⟩

/-! ## Bridge 3: Verified `DFA → Deterministic GCL` Compiler vs. Guarded Nondeterminism -/

/-- Variable index storing the current encoded automaton state (`0`). -/
abbrev varState : Var := 0

/-- Compile one transition step of a finite-state `DFA α (Fin n)` on input symbol `a` into a
guarded `if ... fi` command with mutually exclusive state-equality guards `varState = q`. -/
def dfaStepCmd {α : Type} {n : Nat} (M : DFA α (Fin n)) (a : α) : Cmd :=
  .ifFi ((List.finRange n).map fun q =>
    (.eq (.var varState) (.lit q.val), .assign varState (.lit (M.step q a).val)))

/-- Compile a run of `M : DFA α (Fin n)` over input word `w : List α` into a sequential `GCL`
command. -/
def compileDFARun {α : Type} {n : Nat} (M : DFA α (Fin n)) : List α → Cmd
  | [] => .skip
  | a :: as => .seq (dfaStepCmd M a) (compileDFARun M as)

/-- Acceptance postcondition for a `DFA α (Fin n)` encoded in `varState`. -/
def dfaAcceptPred {α : Type} {n : Nat} (M : DFA α (Fin n)) : Pred :=
  fun σ => ∃ h : σ varState < n, ⟨σ varState, h⟩ ∈ M.accept

/-- Each compiled single-step DFA command `dfaStepCmd M a` is syntactically deterministic. -/
theorem dfaStepCmd_deterministic {α : Type} {n : Nat} (M : DFA α (Fin n)) (a : α) :
    IsDeterministic (dfaStepCmd M a) := by
  rw [dfaStepCmd, isDeterministic_ifFi]
  refine ⟨?_, ?_⟩
  · rw [MutuallyExclusiveGuards, List.pairwise_map]
    refine (List.nodup_finRange n).imp ?_
    intro q₁ q₂ hne σ ⟨h₁, h₂⟩
    simp only [evalBExpr_eq, evalAExpr_var, evalAExpr_lit] at h₁ h₂
    exact hne (Fin.ext (h₁.symm.trans h₂))
  · intro g hg
    simp only [List.mem_map] at hg
    rcases hg with ⟨_, _, rfl⟩
    simp

/-- Every compiled DFA run `compileDFARun M w` is syntactically deterministic. -/
theorem compileDFARun_deterministic {α : Type} {n : Nat} (M : DFA α (Fin n)) (w : List α) :
    IsDeterministic (compileDFARun M w) := by
  induction w with
  | nil => simp [compileDFARun]
  | cons a as ih =>
    rw [compileDFARun, isDeterministic_seq]
    exact ⟨dfaStepCmd_deterministic M a, ih⟩

/-- Exact `wp` semantics of a single compiled DFA transition `dfaStepCmd M a`. -/
theorem wp_dfaStepCmd {α : Type} {n : Nat} (M : DFA α (Fin n)) (a : α) (Q : Pred)
    (σ : State) (q : Fin n) (hq : σ varState = q.val) :
    wp (dfaStepCmd M a) Q σ ↔ Q (update σ varState (M.step q a).val) := by
  rw [dfaStepCmd, wp_ifFi]
  constructor
  · rintro ⟨_, hB⟩
    have hMem : (BExpr.eq (.var varState) (.lit q.val),
        Cmd.assign varState (.lit (M.step q a).val)) ∈
        (List.finRange n).map (fun r =>
          (BExpr.eq (.var varState) (.lit r.val), Cmd.assign varState (.lit (M.step r a).val))) :=
      List.mem_map.mpr ⟨q, List.mem_finRange q, rfl⟩
    have hwp := hB _ hMem (by simp [hq])
    simpa [wp_assign] using hwp
  · intro hQ
    refine ⟨?_, ?_⟩
    · exact ⟨(BExpr.eq (.var varState) (.lit q.val),
        Cmd.assign varState (.lit (M.step q a).val)),
        List.mem_map.mpr ⟨q, List.mem_finRange q, rfl⟩, by simp [hq]⟩
    · intro g hg hb
      simp only [List.mem_map] at hg
      rcases hg with ⟨r, _, rfl⟩
      simp only [evalBExpr_eq, evalAExpr_var, evalAExpr_lit] at hb
      have hrq : r = q := Fin.ext (hb.symm.trans hq)
      subst hrq
      simpa [wp_assign] using hQ

/-- Exact `wp` correctness of the compiled DFA run `compileDFARun M w`:
from any store with `σ varState = q.val`, `wp (compileDFARun M w) (dfaAcceptPred M) σ` holds iff
`M.evalFrom q w ∈ M.accept`. -/
theorem wp_compileDFARun_iff {α : Type} {n : Nat} (M : DFA α (Fin n)) (w : List α) :
    ∀ (σ : State) (q : Fin n), σ varState = q.val →
      (wp (compileDFARun M w) (dfaAcceptPred M) σ ↔ M.evalFrom q w ∈ M.accept) := by
  induction w with
  | nil =>
    intro σ q hq
    rw [compileDFARun, wp_skip, DFA.evalFrom_nil]
    constructor
    · rintro ⟨hLt, hAcc⟩
      have hEq : (⟨σ varState, hLt⟩ : Fin n) = q := Fin.ext hq
      exact hEq ▸ hAcc
    · intro hAcc
      exact ⟨hq ▸ q.isLt, by simpa [hq] using hAcc⟩
  | cons a as ih =>
    intro σ q hq
    rw [compileDFARun, wp_seq, wp_dfaStepCmd M a _ σ q hq, DFA.evalFrom_cons]
    exact ih (update σ varState (M.step q a).val) (M.step q a) (by simp)

/-- Transport any `Fintype`-state DFA to a `Fin (Fintype.card S)` DFA via `Fintype.equivFin`. -/
noncomputable def reindexDFA {α S : Type} [Fintype S] (M : DFA α S) :
    DFA α (Fin (Fintype.card S)) where
  step q a := Fintype.equivFin S (M.step ((Fintype.equivFin S).symm q) a)
  start := Fintype.equivFin S M.start
  accept := { q | (Fintype.equivFin S).symm q ∈ M.accept }

/-- Reindexing preserves `evalFrom`. -/
theorem reindexDFA_evalFrom {α S : Type} [Fintype S] (M : DFA α S) (q : S) (w : List α) :
    (reindexDFA M).evalFrom (Fintype.equivFin S q) w = Fintype.equivFin S (M.evalFrom q w) := by
  induction w generalizing q with
  | nil => rfl
  | cons a as ih =>
    simp only [DFA.evalFrom_cons, reindexDFA, Equiv.symm_apply_apply]
    exact ih (M.step q a)

/-- Reindexing preserves the accepted language identically. -/
theorem reindexDFA_accepts_iff {α S : Type} [Fintype S] (M : DFA α S) (w : List α) :
    w ∈ (reindexDFA M).accepts ↔ w ∈ M.accepts := by
  change (reindexDFA M).evalFrom (reindexDFA M).start w ∈ (reindexDFA M).accept ↔
    M.evalFrom M.start w ∈ M.accept
  change (reindexDFA M).evalFrom (Fintype.equivFin S M.start) w ∈ (reindexDFA M).accept ↔ _
  rw [reindexDFA_evalFrom]
  simp [reindexDFA]

/-- **Bridge 3 (`bridge_finite_automata_vs_nondet_law4`):**
Every finite diagonal language `FiniteDiagonal.language run p` is both regular
(`PNP.FiniteAutomata.diagonal_language_regular`) and compiled into deterministic `GCL` programs
`compileDFARun M w` obeying Law 4 disjunctivity with exact equality and deciding membership via
`wp` — contrasting directly with `nondetCoin` where Law 4 inclusion is strictly proper. -/
theorem bridge_finite_automata_vs_nondet_law4 (run : PNP.FiniteDiagonal.Runs) (p : Nat) :
    Language.IsRegular ({ w | PNP.FiniteDiagonal.language run p w = true } : Language Bool) ∧
    (∃ (n : Nat) (M : DFA Bool (Fin n)),
      ∀ w : List Bool,
        IsDeterministic (compileDFARun M w) ∧
        (∀ P Q : Pred,
          wp (compileDFARun M w) (Pred.or P Q) =
            Pred.or (wp (compileDFARun M w) P) (wp (compileDFARun M w) Q)) ∧
        (wp (compileDFARun M w) (dfaAcceptPred M) (initState [(varState, M.start.val)]) ↔
          PNP.FiniteDiagonal.language run p w = true)) ∧
    (∀ σ, wp nondetCoin (Pred.or (fun s => s 0 = 0) (fun s => s 0 = 1)) σ) ∧
    (∀ σ, ¬ Pred.or (wp nondetCoin (fun s => s 0 = 0))
                    (wp nondetCoin (fun s => s 0 = 1)) σ) := by
  rcases nondetCoin_law4_strict with ⟨hYes, hNo, _⟩
  refine ⟨PNP.FiniteAutomata.diagonal_language_regular run p, ?_, hYes, hNo⟩
  let D := PNP.FiniteAutomata.diagonalDFA run p
  refine ⟨Fintype.card _, reindexDFA D, fun w => ?_⟩
  have hDet : IsDeterministic (compileDFARun (reindexDFA D) w) :=
    compileDFARun_deterministic (reindexDFA D) w
  refine ⟨hDet, fun P Q => wp_disjunctive_of_deterministic hDet P Q, ?_⟩
  have hWp := wp_compileDFARun_iff (reindexDFA D) w
    (initState [(varState, (reindexDFA D).start.val)]) (reindexDFA D).start (by simp [initState])
  exact hWp.trans ((reindexDFA_accepts_iff D w).trans
    (PNP.FiniteAutomata.diagonalDFA_accepts run p w))

/-! ## Bridge 4: Universal-Quantifier Spoofing Barrier vs. Demonic `wp` Completeness -/

/-- **Bridge 4 (`bridge_self_reducible_qbf_vs_demonic_wp`):**
Connects the universal-quantifier one-sided spoofing barrier
(`PNP.SelfReduciblePSPACE.universal_one_sided_spoofing_barrier`) and uniform QBF oracle barrier
(`no_uniform_qbf_collapsing_solver`) with demonic `wp` universal branching
(`wp_iff_mustTerm_and_eval`) and the failure of deterministic `wlp`/`wp` duality under
nondeterminism (`nondetCoin_duality_fails`). -/
theorem bridge_self_reducible_qbf_vs_demonic_wp :
    (∀ (qs : List Bool), (∀ q ∈ qs, q = false) →
      ∀ (Q : List (PNP.FiniteSearch.Assignment qs.length)), Q.length < 2 ^ qs.length →
        ∃ s : PNP.FiniteSearch.Assignment qs.length,
          PNP.SelfReduciblePSPACE.evalQBF qs (PNP.SelfReduciblePSPACE.avoidSecret s) = false ∧
          PNP.SelfReduciblePSPACE.evalQBF qs (PNP.SelfReduciblePSPACE.tautFormula qs.length) = true) ∧
    (∀ S Q σ, wp S Q σ ↔ MustTerm S σ ∧ ∀ σ', Eval S σ σ' → Q σ') ∧
    (∀ σ, ¬ wp nondetCoin (Pred.not (fun s => s 0 = 0)) σ ∧
          ¬ wlp nondetCoin (fun s => s 0 = 0) σ) ∧
    (¬ ∃ e : Nat, ∀ A : List Bool → Bool,
      PNP.SelfReduciblePSPACE.QBFCollapsingOracle A →
      ∃ c k : Nat, ∀ x : List Bool, ∃ b : Bool,
        PNP.OracleTapeMachine.evalCode e A x (c * (x.length + 1) ^ k) = some b ∧
        (b = true ↔ PNP.SelfReduciblePSPACE.OracleQBF.Sat A x)) := by
  refine ⟨?_, wp_iff_mustTerm_and_eval, nondetCoin_duality_fails,
    PNP.SelfReduciblePSPACE.no_uniform_qbf_collapsing_solver⟩
  intro qs hq Q hQ
  rcases PNP.SelfReduciblePSPACE.universal_one_sided_spoofing_barrier qs hq Q hQ with
    ⟨s, hAvoid, hTaut, _⟩
  exact ⟨s, hAvoid, hTaut⟩

/-! ## Bridge 5: Grand Barrier Synthesis -/

/-- **Bridge 5 (`bridge_grand_barrier_dijkstra75_synthesis`):**
Synthesizes Dijkstra's five healthiness laws and `wp`–`wlp` pairing law alongside
`PNP.GrandBarrierSynthesis.seven_way_not_inP_satWord_equivalence`, keeping
`SATCertificate.InP SATCertificate.satWord` completely neutral and unresolved. -/
theorem bridge_grand_barrier_dijkstra75_synthesis :
    (∀ S : Cmd, wp S Pred.false = Pred.false) ∧
    (∀ S Q σ, wp S Q σ ↔ wp S Pred.true σ ∧ wlp S Q σ) ∧
    ((¬ PNP.SATCertificate.InP PNP.SATCertificate.satWord) ↔
      ComputablePred (PNP.CounterexampleSearch.Correct PNP.SATPerturbation.satCheck)) := by
  have h7 := PNP.GrandBarrierSynthesis.seven_way_not_inP_satWord_equivalence
  exact ⟨wp_excluded_miracle, wp_eq_term_and_wlp, h7.1.trans (h7.2.1.trans h7.2.2.1)⟩

/-! ## Capstone Atlas Synthesis -/

/-- **Grand Atlas Capstone (`dijkstra75_guarded_commands_grand_atlas_synthesis`):**
Packages all three flagship theorems of Dijkstra (1975) — the five healthiness laws, exact
operational completeness & loop invariance/variant, refinement & verified `max`/`gcd`/`div`
derivations — together with the Law 4 / Law 5 sharpness counterexamples, kernel-checked traces,
and the cross-module CKS / Peano / Automata / QBF / GrandBarrier bridges. -/
theorem dijkstra75_guarded_commands_grand_atlas_synthesis :
    -- (1) All 5 Dijkstra healthiness laws for every GCL command:
    (∀ S : Cmd,
      (wp S Pred.false = Pred.false) ∧
      (∀ P Q : Pred, Pred.entails P Q → Pred.entails (wp S P) (wp S Q)) ∧
      (∀ P Q : Pred, wp S (Pred.and P Q) = Pred.and (wp S P) (wp S Q)) ∧
      ((∀ P Q : Pred, Pred.entails (Pred.or (wp S P) (wp S Q)) (wp S (Pred.or P Q))) ∧
       (IsDeterministic S → ∀ P Q : Pred, wp S (Pred.or P Q) = Pred.or (wp S P) (wp S Q))) ∧
      (∀ F : Nat → Pred, IsAscendingChain F →
        wp S (Pred.iSup F) = Pred.iSup (fun n => wp S (F n)))) ∧
    -- (2) Fundamental wp-wlp pairing law & operational completeness:
    ((∀ S Q σ, wp S Q σ ↔ wp S Pred.true σ ∧ wlp S Q σ) ∧
     (∀ S Q σ, wp S Q σ ↔ MustTerm S σ ∧ ∀ σ', Eval S σ σ' → Q σ') ∧
     (∀ S Q σ, wlp S Q σ ↔ ∀ σ', Eval S σ σ' → Q σ')) ∧
    -- (3) Sharpness counterexamples (Law 4 nondeterminism & Law 5 unbounded choice):
    ((wp nondetCoin (Pred.or (fun s => s 0 = 0) (fun s => s 0 = 1)) ≠
      Pred.or (wp nondetCoin (fun s => s 0 = 0)) (wp nondetCoin (fun s => s 0 = 1))) ∧
     (wpChooseAnyNat 0 (Pred.iSup (boundedVarChain 0)) ≠
      Pred.iSup (fun n => wpChooseAnyNat 0 (boundedVarChain 0 n)))) ∧
    -- (4) Verified canonical Dijkstra derivations & concrete traces:
    (Refines maxProg maxDetProg ∧
     ((execFirst 10 maxProg (initState [(varX, 3), (varY, 7)])).map (fun σ => σ varM) = some 7) ∧
     ((execFirst 30 gcdProg (initState [(varX, 48), (varY, 18)])).map
        (fun σ => (σ varX, σ varY)) = some (6, 6)) ∧
     ((execFirst 40 divProg (initState [(varX, 47), (varY, 5)])).map
        (fun σ => (σ varQ, σ varR)) = some (9, 2))) ∧
    -- (5) Bridge 1 (CKS universal alternation = demonic wp):
    (∀ (gs : List AssignGuard) (q : State → Bool) (σ : State),
      (demonicLoopATM gs q).Accepts σ ↔
        wp (.doOd (assignGuardsToCmds gs)) (fun s => q s = true) σ) ∧
    -- (6) Bridge 5 (GrandBarrierSynthesis):
    ((¬ PNP.SATCertificate.InP PNP.SATCertificate.satWord) ↔
      ComputablePred (PNP.CounterexampleSearch.Correct PNP.SATPerturbation.satCheck)) :=
  ⟨dijkstra75_five_healthiness_laws,
   ⟨wp_eq_term_and_wlp, wp_iff_mustTerm_and_eval, wlp_iff_forall_eval⟩,
   ⟨nondetCoin_law4_strict.2.2, (chooseAnyNat_violates_law5 0).2.2.2⟩,
   ⟨maxProg_refines_maxDetProg, maxProg_trace_3_7, gcdProg_trace_48_18, divProg_trace_47_5⟩,
   demonicLoopATM_accepts_iff_wp,
   bridge_grand_barrier_dijkstra75_synthesis.2.2⟩

end PNP.Dijkstra75.Atlas
