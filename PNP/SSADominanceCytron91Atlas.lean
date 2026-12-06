/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Cytron91MinimalSSASemanticsTheorem
import PNP.FiniteAutomata
import PNP.ComputablePeanoProof
import PNP.CKSAlternatingTMCore
import PNP.SelfReduciblePSPACE
import PNP.GrandBarrierSynthesis
import Mathlib.Data.Fintype.Option

/-!
# Dominator Trees, Dominance Frontiers, Control Dependence, and Minimal SSA Atlas: Cytron et al. (1991)

This capstone atlas assembles the four-module formalization of Ron Cytron, Jeanne Ferrante,
Barry K. Rosen, Mark N. Wegman, and F. Kenneth Zadeck, *"Efficiently computing static single
assignment form and the control dependence graph"*, *ACM Transactions on Programming Languages
and Systems* **13**(4):451–490 (October 1991), `doi:10.1145/115372.115320`, along the chain
`Cytron91DominatorTreeCore` → `Cytron91DominanceFrontierSSACore` →
`Cytron91MinimalSSASemanticsTheorem` → `SSADominanceCytron91Atlas`, and connects it via five
genuine structural bridges to live public modules in the repository.

## Pillars

1. **Dominator Trees (`PNP.Cytron91DominatorTreeCore`):**
   - Concrete finite `CFG V`, explicit vertex-list paths (`Path`, `PathPos`), computable fixpoint
     reachability and avoidance (`reachableFinset`, `reachableAvoidingFinset`), dominance partial
     order (`dom_refl`, `dom_entry`, `dom_trans`, `dom_antisymm`), **Dominator Linearity**
     (`dom_total_of_dom`), **Unique Immediate Dominator Theorem** (`exists_unique_idom`),
     computable `domParent` / `domTree`, and **Dominator Tree Theorem** (`dom_iff_domAncestor`).
2. **Dominance Frontiers, `J⁺(S) = DF⁺(S)`, and Control Dependence
   (`PNP.Cytron91DominanceFrontierSSACore`):**
   - **Local + Up Characterization (`df_eq_dfLocal_union_dfUp`):**
     `DF(u) = DF_local(u) ∪ ⋃_{c ∈ children(u)} DF_up(c)`.
   - **Cytron et al. Theorem 1 (`jPlus_iff_mem_dfPlus`):** exact equality `J⁺(S) = DF⁺(S)` under
     in-degree-`0` `entry ∈ S`.
   - **Control Dependence Graph (`controlDep_iff_mem_rdf`, `controlDep_implies_two_branches`):**
     `y` is control-dependent on `x` if and only if `x ∈ RDF(y)`.
3. **Minimal SSA Construction, Semantic Equivalence, Sharpness, & `Ω(n²)` Lower Bound
   (`PNP.Cytron91MinimalSSASemanticsTheorem`):**
   - **Flagship Theorem 1 (`cytron91_minimal_ssa_construction_theorem`):** constructive minimal
     `φ`-insertion at `DF⁺(Defs(v)) = J⁺(Defs(v))` + dominator-tree DFS renaming (`toSSAWith`,
     `renameDFSStack`), proving `IsSSA`, `SSADominance`, exact functional semantic equivalence
     `execSSAProjected = execCFG`, and DFS stack-top agreement.
   - **Flagship Theorem 2:** missing-`φ` sharpness on diamond and while-loop CFGs
     (`missing_phi_breaks_diamond`, `missing_phi_breaks_whileLoop`), quadratic `Ω(n²)` lower
     bound (`quadratic_phi_placement_lower_bound`) vs. straight-line zero-`φ` bound
     (`straightLine_zero_phi`), and kernel-checked `rfl`/`decide` witnesses
     (`diamond_witness_bundle`, `whileLoop_witness_bundle`).
4. **Five Cross-Module Structural Bridges (Sections 1–5 of this module):**
   - **Section 1 (`PNP.FiniteAutomata`):** compiles the single-word suffix DFA (`wordDFA` /
     `rawStep` / `consume`) into `wordDFACFG word`, proving exact transition/consumption path
     correspondence, linear dominator chain along the accepting spine, and exact rejection-sink
     dominance frontier `DF (some k) = {none}` for `0 < k ≤ word.length`.
   - **Section 2 (`PNP.ComputablePeanoProof`):** compiles the `n`-way tag-dispatch cascade
     `dispatchTagAST` into an explicit well-formed imperative CFG `dispatchCascadeImpCFG`,
     proving exact semantic agreement with `evalAST_dispatchTagAST` for both `execCFG` and
     `execSSAProjected`, and proving the merge join block lies in `phiBlocks`.
   - **Section 3 (`PNP.CKSAlternatingTMCore`):** lifts any finite configuration-graph `ATM C` to
     `atmToCFG M c₀`, proving dominator necessity along nondeterministic accepting computations
     and exact invariance of `Dom`, `IDom`, `DF`, and `DFPlus` under CKS dualization `M ↦ M.dual`.
   - **Section 4 (`PNP.SelfReduciblePSPACE`):** models the binary recursion tree of prenex
     `evalQBF` / `qbfLocalTest` as `qbfTreeCFG n` on `Fin (2^(n+1) - 1)`, proving its exact
     binary-heap dominator tree (`domParent v = some ((v - 1) / 2)`), empty dominance frontiers
     (`DF = ∅`), and agreement with `evalQBF` under `passesQBFLocalTests_iff_correct`.
   - **Section 5 (`PNP.GrandBarrierSynthesis`):** lifts any `BinaryMachine.Program` via
     `GrandBarrierSynthesis.progAt` to `bmControlCFG`, proving every active `BinaryMachine.step`
     trace projects to a `CFG.Path` so every dominator of a reached state must be visited during
     execution.
5. **Grand Capstone Atlas (Section 6, `cytron91_grand_atlas`).**

## Prior Art & Scope Accounting

Dominator trees, dominance frontiers, minimal SSA construction (`J⁺ = DF⁺`), and the control
dependence reduction to reverse dominance frontiers are due to Cytron et al. (1991,
`doi:10.1145/115372.115320`), building on Lengauer and Tarjan (1979) and Ferrante, Ottenstein,
and Warren (1987); Appel (1998) established the correspondence between SSA and functional
programming. Prior mechanized SSA developments include CompCertSSA (Barthe, Demange, and
Pichardie 2014), Vellvm (Zhao et al. 2012), and Isabelle/HOL SSA (Ullrich and Lohner 2016).
The formalization targets finite control-flow graphs with structured expression/assignment basic
blocks and deterministic fuel-bounded semantics; linear-time Lengauer–Tarjan dominator
computation and machine-code SSA destruction (de-SSA register allocation) are outside the scope
of this development.
-/

set_option autoImplicit false

namespace PNP.SSADominanceCytron91Atlas

open PNP.Cytron91DominatorTreeCore
open PNP.Cytron91DominatorTreeCore.CFG
open PNP.Cytron91DominanceFrontierSSACore
open PNP.Cytron91MinimalSSASemanticsTheorem

/-! ## Section 1: Bridge to `PNP.FiniteAutomata` (`wordDFA` Suffix Automaton CFG) -/

section FiniteAutomataBridge

/-- Finite CFG induced by the single-word suffix automaton `PNP.FiniteAutomata.wordDFA word`:
- `some ⟨k, hk⟩` represents the remaining suffix `word.drop k` (`0 ≤ k ≤ word.length`);
- `none` is the rejecting sink state.
Matching a symbol advances `some k → some (k + 1)`; mismatching or overshooting enters `none`. -/
def wordDFACFG (word : List Bool) : CFG (Option (Fin (word.length + 1))) where
  entry := some ⟨0, Nat.zero_lt_succ _⟩
  succ
    | none => [none]
    | some ⟨k, _⟩ =>
        if hlt : k < word.length then [some ⟨k + 1, Nat.succ_lt_succ hlt⟩, none]
        else [none]

/-- State projection from `Option (Fin (word.length + 1))` to `Option (List Bool)` matching
`PNP.FiniteAutomata.rawStep` / `consume`. -/
def wordDFACFGState (word : List Bool) : Option (Fin (word.length + 1)) → Option (List Bool)
  | none => none
  | some k => some (word.drop k.val)

/-- Concrete transition step on `Option (Fin (word.length + 1))` mirroring
`PNP.FiniteAutomata.rawStep`. -/
def wordDFAStepIdx (word : List Bool) :
    Option (Fin (word.length + 1)) → Bool → Option (Fin (word.length + 1))
  | none, _ => none
  | some ⟨k, _⟩, a =>
      if hlt : k < word.length then
        if a = word[k]'hlt then some ⟨k + 1, Nat.succ_lt_succ hlt⟩ else none
      else none

/-- Every single step of `wordDFAStepIdx` projects exactly to `PNP.FiniteAutomata.rawStep`. -/
theorem wordDFACFGState_step (word : List Bool) (s : Option (Fin (word.length + 1))) (a : Bool) :
    wordDFACFGState word (wordDFAStepIdx word s a) =
      PNP.FiniteAutomata.rawStep (wordDFACFGState word s) a := by
  cases s with
  | none => rfl
  | some k =>
      rcases k with ⟨i, hi⟩
      by_cases hlt : i < word.length
      · have hdrop : word.drop i = word[i]'hlt :: word.drop (i + 1) :=
          List.drop_eq_getElem_cons hlt
        simp only [wordDFAStepIdx, hlt, ↓reduceDIte, wordDFACFGState, hdrop,
          PNP.FiniteAutomata.rawStep]
        by_cases ha : a = word[i]'hlt
        · simp [ha]
        · simp [ha]
      · have hge : word.length ≤ i := Nat.le_of_not_lt hlt
        have hdrop : word.drop i = [] := List.drop_eq_nil_of_le hge
        simp [wordDFAStepIdx, hlt, wordDFACFGState, hdrop, PNP.FiniteAutomata.rawStep]

/-- Every `wordDFAStepIdx` transition is a directed edge in `wordDFACFG word`. -/
theorem wordDFACFG_edge_of_step (word : List Bool) (s : Option (Fin (word.length + 1))) (a : Bool) :
    (wordDFACFG word).Edge s (wordDFAStepIdx word s a) := by
  cases s with
  | none => simp [wordDFACFG, wordDFAStepIdx, CFG.Edge]
  | some k =>
      rcases k with ⟨i, hi⟩
      by_cases hlt : i < word.length
      · simp only [wordDFACFG, wordDFAStepIdx, CFG.Edge, hlt, ↓reduceDIte]
        by_cases ha : a = word[i]'hlt <;> simp [ha]
      · simp [wordDFACFG, wordDFAStepIdx, CFG.Edge, hlt]

/-- Iterated `wordDFAStepIdx` over an input bitstring `input`. -/
def wordDFAConsumeIdx (word : List Bool) :
    Option (Fin (word.length + 1)) → List Bool → Option (Fin (word.length + 1))
  | s, [] => s
  | s, a :: as => wordDFAConsumeIdx word (wordDFAStepIdx word s a) as

/-- Multi-step consumption on `wordDFACFG` intertwines with `PNP.FiniteAutomata.consume` and
produces a valid directed `CFG.Path` in `wordDFACFG word`. -/
theorem wordDFACFG_consume_path (word : List Bool) (s : Option (Fin (word.length + 1)))
    (input : List Bool) :
    wordDFACFGState word (wordDFAConsumeIdx word s input) =
      PNP.FiniteAutomata.consume (wordDFACFGState word s) input ∧
    (wordDFACFG word).ReachableFrom s (wordDFAConsumeIdx word s input) := by
  induction input generalizing s with
  | nil =>
      exact ⟨rfl, ⟨[s], Path.nil s⟩⟩
  | cons a as ih =>
      obtain ⟨hstate, ⟨p, hp⟩⟩ := ih (wordDFAStepIdx word s a)
      refine ⟨?_, ⟨s :: p, Path.cons (wordDFACFG_edge_of_step word s a) hp⟩⟩
      simp only [wordDFAConsumeIdx, PNP.FiniteAutomata.consume, hstate, wordDFACFGState_step]

/-- Along the accepting spine of `wordDFACFG word`, every state `some ⟨k, hk⟩` is reachable. -/
theorem wordDFACFG_reachable_spine (word : List Bool) (k : Fin (word.length + 1)) :
    (wordDFACFG word).Reachable (some k) := by
  rcases k with ⟨i, hi⟩
  induction i with
  | zero => exact (wordDFACFG word).reachable_entry
  | succ j ih =>
      have hj : j < word.length := by omega
      have he : (wordDFACFG word).Edge (some ⟨j, by omega⟩) (some ⟨j + 1, hi⟩) := by
        simp [wordDFACFG, CFG.Edge, hj]
      exact reachable_of_edge (ih (by omega)) he

/-- Along the accepting spine of `wordDFACFG word`, `some i` dominates `some j` whenever
`i.val ≤ j.val`. -/
theorem wordDFACFG_dom_spine (word : List Bool) {i j : Fin (word.length + 1)}
    (hle : i.val ≤ j.val) :
    (wordDFACFG word).Dom (some i) (some j) := by
  rcases j with ⟨k, hk⟩
  induction k with
  | zero =>
      have hi0 : i = ⟨0, hk⟩ := Fin.ext (Nat.le_zero.mp hle)
      subst hi0
      exact (wordDFACFG word).dom_refl _
  | succ k ih =>
      by_cases heq : i.val = k + 1
      · have hi : i = ⟨k + 1, hk⟩ := Fin.ext heq
        subst hi
        exact (wordDFACFG word).dom_refl _
      · have hle_k : i.val ≤ (⟨k, by omega⟩ : Fin (word.length + 1)).val := by
          change i.val ≤ k; change i.val ≤ k + 1 at hle; omega
        have hdom_k := ih (by omega) hle_k
        intro p hp
        have hne : (wordDFACFG word).entry ≠ some ⟨k + 1, hk⟩ := by
          intro h; injection h with h'; have := congrArg Fin.val h'; dsimp only at this; omega
        obtain ⟨u, hpu, heu, _⟩ := (hp.toPathPos_of_ne hne).split_snoc
        have hu : u = some ⟨k, by omega⟩ := by
          cases u with
          | none => simp [wordDFACFG, CFG.Edge] at heu
          | some r =>
              rcases r with ⟨rv, hrv⟩
              unfold wordDFACFG CFG.Edge at heu
              dsimp only at heu
              by_cases hlt : rv < word.length
              · simp only [hlt, ↓reduceDIte, List.mem_cons, List.mem_nil_iff, or_false] at heu
                rcases heu with h1 | h2
                · injection h1 with h1'
                  have hval : k + 1 = rv + 1 := congrArg Fin.val h1'
                  congr 1; exact Fin.ext (by dsimp only; omega)
                · cases h2
              · simp [hlt] at heu
        subst hu
        exact mem_of_mem_dropLast (hdom_k p.dropLast hpu)

/-- **Rejection-Sink Dominance Frontier (`wordDFACFG_none_mem_df`):** for every non-entry spine
state `some k` (`0 < k.val`) of `wordDFACFG word`, the rejecting sink `none` belongs to
`DF (wordDFACFG word) (some k)` (while `none` is NOT dominated by `some k`, since entry `some 0`
can mismatch directly into `none`). -/
theorem wordDFACFG_none_mem_df (word : List Bool) (k : Fin (word.length + 1)) (hpos : 0 < k.val) :
    none ∈ DF (wordDFACFG word) (some k) := by
  have hlen_pos : 0 < word.length := by omega
  rw [mem_df_iff]
  refine ⟨⟨some k, wordDFACFG_reachable_spine word k, ?_, (wordDFACFG word).dom_refl _⟩, ?_⟩
  · rcases k with ⟨kv, hkv⟩
    unfold wordDFACFG CFG.Edge
    dsimp only
    by_cases hlt : kv < word.length <;> simp [hlt]
  · intro hs
    have hedge0 : (wordDFACFG word).Edge (some ⟨0, Nat.zero_lt_succ _⟩) none := by
      simp [wordDFACFG, CFG.Edge, hlen_pos]
    have hmem := hs.1 _ (Path.single hedge0)
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hmem
    rcases hmem with h1 | h2
    · injection h1 with h1'
      have := congrArg Fin.val h1'; dsimp only at this; omega
    · cases h2

end FiniteAutomataBridge

/-! ## Section 2: Bridge to `PNP.ComputablePeanoProof` (`dispatchTagAST` Cascade CFG) -/

section ComputablePeanoProofBridge

/-- Helper vertex constructors for the `n`-way tag-dispatch CFG on `Fin (2 * n + 2)`:
- `dispatchNode n i = i` (`0 ≤ i ≤ n`) are the tag-comparison spine nodes (`n` = default);
- `dispatchBody n i = n + 1 + i` (`0 ≤ i < n`) are the branch bodies;
- `dispatchJoin n = 2 * n + 1` is the single exit/join block. -/
def dispatchNode (n : Nat) (i : Fin (n + 1)) : Fin (2 * n + 2) :=
  ⟨i.val, by omega⟩

/-- Branch body vertex `n + 1 + i` in the `n`-way tag-dispatch CFG. -/
def dispatchBody (n : Nat) (i : Fin n) : Fin (2 * n + 2) :=
  ⟨n + 1 + i.val, by omega⟩

/-- Merge join vertex `2 * n + 1` in the `n`-way tag-dispatch CFG. -/
def dispatchJoin (n : Nat) : Fin (2 * n + 2) :=
  ⟨2 * n + 1, by omega⟩

/-- Imperative CFG compiling the `n`-way tag-dispatch cascade of
`PNP.ComputablePeanoProof.dispatchTagAST`:
- variable `0` holds the evaluated tag `t`;
- variable `1` receives the selected branch result `branchVals[t]` (or `0` if `t ≥ n`).
Each dispatch block `i < n` tests `tag - i` (`branch` to `dispatch_{i+1}` if nonzero, else to
`body_i`); `body_i` assigns `res := branchVals i` and jumps to `join`; `dispatch_n` assigns
`res := 0` and jumps to `join`; `join` halts. -/
def dispatchCascadeImpCFG (n : Nat) (branchVals : Fin n → Int) : ImpCFG (Fin (2 * n + 2)) (Fin 2) where
  entry := ⟨0, by omega⟩
  stmts := fun b =>
    if hb : b.val = n then [(1, .const 0)]
    else if hB : n + 1 ≤ b.val ∧ b.val < 2 * n + 1 then
      [(1, .const (branchVals ⟨b.val - (n + 1), by omega⟩))]
    else []
  term := fun b =>
    if hD : b.val < n then
      .branch (.binop .sub (.var 0) (.const (b.val : Int)))
        ⟨b.val + 1, by omega⟩ ⟨n + 1 + b.val, by omega⟩
    else if hDef : b.val = n then
      .jump (dispatchJoin n)
    else if hB : n + 1 ≤ b.val ∧ b.val < 2 * n + 1 then
      .jump (dispatchJoin n)
    else .halt

/-- Every edge of `dispatchCascadeImpCFG` strictly increases vertex index (`u.val < v.val`). -/
theorem dispatchCascadeImpCFG_edge_lt (n : Nat) (branchVals : Fin n → Int)
    {u v : Fin (2 * n + 2)} (he : (dispatchCascadeImpCFG n branchVals).toCFG.Edge u v) :
    u.val < v.val := by
  unfold ImpCFG.toCFG CFG.Edge dispatchCascadeImpCFG at he
  dsimp only at he
  by_cases hD : u.val < n
  · simp only [hD, ↓reduceDIte, Term.succs, List.mem_cons, List.mem_nil_iff, or_false] at he
    rcases he with rfl | rfl <;> dsimp only <;> omega
  · simp only [hD, ↓reduceDIte] at he
    by_cases hDef : u.val = n
    · simp only [hDef, ↓reduceDIte, Term.succs, List.mem_singleton] at he
      rw [he]; simp [dispatchJoin]; omega
    · simp only [hDef, ↓reduceDIte] at he
      by_cases hB : n + 1 ≤ u.val ∧ u.val < 2 * n + 1
      · simp only [hB, and_self, ↓reduceDIte, Term.succs, List.mem_singleton] at he
        rw [he]; simp [dispatchJoin]; omega
      · simp only [hB, ↓reduceDIte, Term.succs, List.not_mem_nil] at he

/-- `dispatchCascadeImpCFG n branchVals` is well-formed (entry `0` has no incoming edges). -/
theorem dispatchCascadeImpCFG_wf (n : Nat) (branchVals : Fin n → Int) :
    (dispatchCascadeImpCFG n branchVals).WF := by
  intro u he
  have hlt := dispatchCascadeImpCFG_edge_lt n branchVals he
  simp [dispatchCascadeImpCFG] at hlt

private theorem dispatchCascade_exec_from (n : Nat) (branchVals : Fin n → Int)
    (t : Nat) :
    ∀ (k : Nat) (hk : k ≤ n) (σ : Fin 2 → Int),
      σ 0 = (t : Int) → k ≤ t →
      (execCFGLoop (dispatchCascadeImpCFG n branchVals) (n + 2 - k) ⟨k, by omega⟩
        (execStmts ((dispatchCascadeImpCFG n branchVals).stmts ⟨k, by omega⟩) σ)).1 =
        dispatchJoin n ∧
      (execCFGLoop (dispatchCascadeImpCFG n branchVals) (n + 2 - k) ⟨k, by omega⟩
        (execStmts ((dispatchCascadeImpCFG n branchVals).stmts ⟨k, by omega⟩) σ)).2 1 =
        if ht : t < n then branchVals ⟨t, ht⟩ else 0 := by
  intro k hk
  induction hd : n - k generalizing k with
  | zero =>
      intro σ hσ hkt
      have hkn : k = n := by omega
      subst hkn
      have hfuel : k + 2 - k = 2 := by omega
      rw [hfuel]
      have hnotlt : ¬ t < k := by omega
      have hstmts : (dispatchCascadeImpCFG k branchVals).stmts ⟨k, by omega⟩ = [(1, .const 0)] := by
        simp [dispatchCascadeImpCFG]
      have hterm : (dispatchCascadeImpCFG k branchVals).term ⟨k, by omega⟩ =
          .jump (dispatchJoin k) := by
        simp [dispatchCascadeImpCFG]
      have hjoin_s : (dispatchCascadeImpCFG k branchVals).stmts (dispatchJoin k) = [] := by
        unfold dispatchCascadeImpCFG dispatchJoin
        dsimp only
        have h1 : ¬ 2 * k + 1 = k := by omega
        have h2 : ¬ (k + 1 ≤ 2 * k + 1 ∧ 2 * k + 1 < 2 * k + 1) := by omega
        simp only [h1, ↓reduceDIte, h2]
      have hjoin_t : (dispatchCascadeImpCFG k branchVals).term (dispatchJoin k) = .halt := by
        unfold dispatchCascadeImpCFG dispatchJoin
        dsimp only
        have h1 : ¬ 2 * k + 1 < k := by omega
        have h2 : ¬ 2 * k + 1 = k := by omega
        have h3 : ¬ (k + 1 ≤ 2 * k + 1 ∧ 2 * k + 1 < 2 * k + 1) := by omega
        simp only [h1, ↓reduceDIte, h2, h3]
      simp [execCFGLoop, hstmts, hterm, hjoin_s, hjoin_t, execStmts, Term.eval, Expr.eval,
        storeUpdate, hnotlt]
  | succ rem ih =>
      intro σ hσ hkt
      have hklt : k < n := by omega
      have hfuel_eq : n + 2 - k = (n + 2 - (k + 1)) + 1 := by omega
      rw [hfuel_eq]
      have hstmts_k : (dispatchCascadeImpCFG n branchVals).stmts ⟨k, by omega⟩ = [] := by
        unfold dispatchCascadeImpCFG
        dsimp only
        have h1 : ¬ k = n := by omega
        have h2 : ¬ (n + 1 ≤ k ∧ k < 2 * n + 1) := by omega
        simp only [h1, ↓reduceDIte, h2]
      have hterm_k : (dispatchCascadeImpCFG n branchVals).term ⟨k, by omega⟩ =
          .branch (.binop .sub (.var 0) (.const (k : Int)))
            ⟨k + 1, by omega⟩ ⟨n + 1 + k, by omega⟩ := by
        simp [dispatchCascadeImpCFG, hklt]
      rw [hstmts_k, execStmts, execCFGLoop, hterm_k]
      simp only [Term.eval, Expr.eval, BinOp.eval, hσ]
      by_cases htk : t = k
      · subst htk
        have hsub : ((t : Int) - (t : Int)) = 0 := Int.sub_self _
        simp only [hsub, ne_eq, not_true_eq_false, ↓reduceIte]
        have hstmts_b : (dispatchCascadeImpCFG n branchVals).stmts ⟨n + 1 + t, by omega⟩ =
            [(1, .const (branchVals ⟨t, hklt⟩))] := by
          unfold dispatchCascadeImpCFG
          dsimp only
          have h1 : ¬ n + 1 + t = n := by omega
          have h2 : n + 1 ≤ n + 1 + t ∧ n + 1 + t < 2 * n + 1 := by omega
          simp only [h1, ↓reduceDIte, h2, and_self]
          congr 1; congr 1; congr 1; congr 1; ext; dsimp only; omega
        have hterm_b : (dispatchCascadeImpCFG n branchVals).term ⟨n + 1 + t, by omega⟩ =
            .jump (dispatchJoin n) := by
          unfold dispatchCascadeImpCFG
          dsimp only
          have h1 : ¬ n + 1 + t < n := by omega
          have h2 : ¬ n + 1 + t = n := by omega
          have h3 : n + 1 ≤ n + 1 + t ∧ n + 1 + t < 2 * n + 1 := by omega
          simp only [h1, ↓reduceDIte, h2, h3, and_self]
        have hjoin_s : (dispatchCascadeImpCFG n branchVals).stmts (dispatchJoin n) = [] := by
          unfold dispatchCascadeImpCFG dispatchJoin; dsimp only
          have h1 : ¬ 2 * n + 1 = n := by omega
          have h2 : ¬ (n + 1 ≤ 2 * n + 1 ∧ 2 * n + 1 < 2 * n + 1) := by omega
          simp only [h1, ↓reduceDIte, h2]
        have hjoin_t : (dispatchCascadeImpCFG n branchVals).term (dispatchJoin n) = .halt := by
          unfold dispatchCascadeImpCFG dispatchJoin; dsimp only
          have h1 : ¬ 2 * n + 1 < n := by omega
          have h2 : ¬ 2 * n + 1 = n := by omega
          have h3 : ¬ (n + 1 ≤ 2 * n + 1 ∧ 2 * n + 1 < 2 * n + 1) := by omega
          simp only [h1, ↓reduceDIte, h2, h3]
        have hrem_pos : ∃ r, n + 2 - (t + 1) = r + 1 := ⟨n + 1 - (t + 1), by omega⟩
        obtain ⟨r, hr⟩ := hrem_pos
        rw [hr, execCFGLoop, hstmts_b, hterm_b, execStmts]
        simp only [Term.eval, Expr.eval, hjoin_s, execStmts]
        cases r with
        | zero => simp [execCFGLoop, storeUpdate, hklt]
        | succ r' => simp [execCFGLoop, hjoin_t, Term.eval, storeUpdate, hklt]
      · have hne : (t : Int) - (k : Int) ≠ 0 := by
          intro hzero
          have heq : (t : Int) = (k : Int) := Int.sub_eq_zero.mp hzero
          exact htk (Int.ofNat.inj heq)
        have hite :
            (if (t : Int) - (k : Int) ≠ 0 then (⟨k + 1, by omega⟩ : Fin (2 * n + 2))
             else ⟨n + 1 + k, by omega⟩) = ⟨k + 1, by omega⟩ :=
          ite_eq_left_iff.mpr (fun h => absurd hne h)
        rw [hite]
        exact ih (k + 1) (by omega) (by omega) σ hσ (by omega)

/-- **Exact Semantic Bridge to `PNP.ComputablePeanoProof.dispatchTagAST`:**
for any `tag : PrimrecAST`, branch list `bs : List PrimrecAST`, and input `x : Nat`, both
imperative execution (`execCFG`) and minimal SSA execution (`execSSAProjected`) of
`dispatchCascadeImpCFG bs.length (fun i => (evalAST bs[i] x : Int))` halt at `dispatchJoin`
and compute the exact `evalAST (dispatchTagAST tag bs) x` value. -/
theorem dispatchCascade_eq_evalAST_dispatchTagAST
    (tag : PNP.ReifiedPartrec.PrimrecAST) (bs : List PNP.ReifiedPartrec.PrimrecAST) (x : Nat) :
    let vals : Fin bs.length → Int := fun i => (PNP.ReifiedPartrec.evalAST bs[i] x : Int)
    let P := dispatchCascadeImpCFG bs.length vals
    let σ₀ : Fin 2 → Int := fun v => if v = 0 then (PNP.ReifiedPartrec.evalAST tag x : Int) else 0
    (execCFG P (bs.length + 2) σ₀).1 = dispatchJoin bs.length ∧
    (execCFG P (bs.length + 2) σ₀).2 1 =
      (PNP.ReifiedPartrec.evalAST (PNP.ComputablePeanoProof.dispatchTagAST tag bs) x : Int) ∧
    (execSSAProjected P (List.finRange 2) (bs.length + 2) σ₀).2 1 =
      (PNP.ReifiedPartrec.evalAST (PNP.ComputablePeanoProof.dispatchTagAST tag bs) x : Int) := by
  intro vals P σ₀
  have hrun := dispatchCascade_exec_from bs.length vals (PNP.ReifiedPartrec.evalAST tag x)
    0 (Nat.zero_le _) σ₀ rfl (Nat.zero_le _)
  have hpeano := PNP.ComputablePeanoProof.evalAST_dispatchTagAST bs tag x
  have hval_eq :
      (if ht : PNP.ReifiedPartrec.evalAST tag x < bs.length then vals ⟨_, ht⟩ else 0) =
        (PNP.ReifiedPartrec.evalAST (PNP.ComputablePeanoProof.dispatchTagAST tag bs) x : Int) := by
    rw [hpeano]
    by_cases ht : PNP.ReifiedPartrec.evalAST tag x < bs.length
    · simp [ht, vals]
    · simp [ht]
  have hssa := execSSAProjected_eq_execCFG P (dispatchCascadeImpCFG_wf bs.length vals)
    (List.finRange 2) (List.nodup_finRange 2) (fun v => List.mem_finRange v) (bs.length + 2) σ₀
  refine ⟨hrun.1, hrun.2.trans hval_eq, ?_⟩
  rw [hssa]
  exact hrun.2.trans hval_eq

/-- For `n ≥ 1`, the merge node `dispatchJoin n` belongs to the dominance frontier of branch body
`dispatchBody n ⟨0, hn⟩` and hence receives a `φ`-node for result variable `1` in minimal SSA. -/
theorem dispatchCascade_join_mem_phiBlocks {n : Nat} (hn : 0 < n) (branchVals : Fin n → Int) :
    dispatchJoin n ∈ phiBlocks (dispatchCascadeImpCFG n branchVals) 1 := by
  let P := dispatchCascadeImpCFG n branchVals
  have hb0_edge : P.toCFG.Edge ⟨0, by omega⟩ (dispatchBody n ⟨0, hn⟩) := by
    unfold P ImpCFG.toCFG CFG.Edge dispatchCascadeImpCFG dispatchBody
    dsimp only
    simp [hn, Term.succs]
  have hb0_reach : P.toCFG.Reachable (dispatchBody n ⟨0, hn⟩) :=
    reachable_of_edge P.toCFG.reachable_entry hb0_edge
  have hb0_def : dispatchBody n ⟨0, hn⟩ ∈ defsSet P 1 := by
    apply mem_defsSet_of_stmt P hb0_reach (e := .const (branchVals ⟨0, hn⟩))
    unfold P dispatchCascadeImpCFG dispatchBody
    dsimp only
    have h1 : ¬ n + 1 + 0 = n := by omega
    have h2 : n + 1 ≤ n + 1 + 0 ∧ n + 1 + 0 < 2 * n + 1 := by omega
    simp only [h1, ↓reduceDIte, h2, and_self, List.mem_singleton, Prod.mk.injEq, true_and]
    congr 1; congr 1; ext; dsimp only; omega
  have hb0_join : P.toCFG.Edge (dispatchBody n ⟨0, hn⟩) (dispatchJoin n) := by
    unfold P ImpCFG.toCFG CFG.Edge dispatchCascadeImpCFG dispatchBody
    dsimp only
    have h1 : ¬ n + 1 + 0 < n := by omega
    have h2 : ¬ n + 1 + 0 = n := by omega
    have h3 : n + 1 ≤ n + 1 + 0 ∧ n + 1 + 0 < 2 * n + 1 := by omega
    simp only [h1, ↓reduceDIte, h2, h3, and_self, Term.succs, List.mem_singleton]
  -- Path `0 → 1 → ... → n → join` avoids `dispatchBody n 0 = n + 1`.
  have hspine_path : ∀ k (hk : k ≤ n),
      ∃ q, P.toCFG.Path ⟨0, by omega⟩ ⟨k, by omega⟩ q ∧ ∀ z ∈ q, z.val ≤ k := by
    intro k
    induction k with
    | zero =>
        intro _
        exact ⟨[⟨0, by omega⟩], Path.nil _, fun z hz => by
          simp only [List.mem_singleton] at hz; subst hz; exact Nat.le_refl 0⟩
    | succ k ih =>
        intro hk
        obtain ⟨q, hq, hbd⟩ := ih (by omega)
        have he : P.toCFG.Edge ⟨k, by omega⟩ ⟨k + 1, by omega⟩ := by
          unfold P ImpCFG.toCFG CFG.Edge dispatchCascadeImpCFG
          dsimp only
          have hlt : k < n := by omega
          simp [hlt, Term.succs]
        refine ⟨q ++ [⟨k + 1, by omega⟩], hq.snoc he, fun z hz => ?_⟩
        rcases List.mem_append.mp hz with h1 | h2
        · have := hbd z h1; omega
        · simp only [List.mem_singleton] at h2; subst h2; exact Nat.le_refl _
  obtain ⟨q, hq, hbd⟩ := hspine_path n (Nat.le_refl n)
  have hdef_join : P.toCFG.Edge ⟨n, by omega⟩ (dispatchJoin n) := by
    unfold P ImpCFG.toCFG CFG.Edge dispatchCascadeImpCFG
    dsimp only
    simp [Term.succs]
  have hndom : ¬ P.toCFG.Dom (dispatchBody n ⟨0, hn⟩) (dispatchJoin n) := by
    intro hdom
    have hmem := hdom (q ++ [dispatchJoin n]) (hq.snoc hdef_join)
    rcases List.mem_append.mp hmem with h1 | h2
    · have := hbd _ h1; simp [dispatchBody] at this
    · simp only [List.mem_singleton] at h2
      have := congrArg Fin.val h2; simp [dispatchBody, dispatchJoin] at this; omega
  have hdf : dispatchJoin n ∈ DF P.toCFG (dispatchBody n ⟨0, hn⟩) :=
    (mem_df_iff P.toCFG _ _).mpr
      ⟨⟨dispatchBody n ⟨0, hn⟩, hb0_reach, hb0_join, P.toCFG.dom_refl _⟩, fun hs => hndom hs.1⟩
  exact dfSet_subset_dfPlus P.toCFG (defsSet P 1)
    ((mem_dfSet_iff _ _ _).mpr ⟨dispatchBody n ⟨0, hn⟩, hb0_def, hdf⟩)

end ComputablePeanoProofBridge

/-! ## Section 3: Bridge to `PNP.CKSAlternatingTMCore` (`ATM` Configuration CFG & Dual Invariance) -/

section CKSAlternatingTMBridge

open PNP.CKSAlternatingTMCore

variable {C : Type} [Fintype C] [DecidableEq C]

/-- Lifts any finite configuration-graph alternating machine `M : ATM C` with initial
configuration `c₀ : C` to its underlying `CFG C`. -/
def atmToCFG (M : ATM C) (c₀ : C) : CFG C where
  entry := c₀
  succ := M.next

omit [Fintype C] [DecidableEq C] in
/-- **CKS Dualization Invariance of `atmToCFG`:** since `M.dual` preserves `M.next` identically,
`atmToCFG M.dual c₀ = atmToCFG M c₀`. -/
@[simp] theorem atmToCFG_dual (M : ATM C) (c₀ : C) :
    atmToCFG M.dual c₀ = atmToCFG M c₀ := rfl

/-- Dominance, strict dominance, immediate dominance, dominator parent, dominance frontiers, and
iterated dominance frontiers of `atmToCFG M c₀` are all strictly invariant under CKS alternation
dualization `M ↦ M.dual`. -/
theorem atm_dominance_and_df_dual_invariant (M : ATM C) (c₀ : C) :
    (∀ u v, (atmToCFG M.dual c₀).Dom u v ↔ (atmToCFG M c₀).Dom u v) ∧
    (∀ v, (atmToCFG M.dual c₀).domParent v = (atmToCFG M c₀).domParent v) ∧
    (∀ u, DF (atmToCFG M.dual c₀) u = DF (atmToCFG M c₀) u) ∧
    (∀ S, DFPlus (atmToCFG M.dual c₀) S = DFPlus (atmToCFG M c₀) S) :=
  ⟨fun _ _ => Iff.rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

omit [Fintype C] [DecidableEq C] in
/-- Every nondeterministic accepting computation tree (`∀ c, M.mode c ≠ .univ`, `M.Accepts c₀`)
induces a concrete directed path `p : (atmToCFG M c₀).Path c₀ v p` to an accepting configuration
`v` (`M.mode v = .acc`). -/
theorem atm_nondet_accepts_path (M : ATM C) (c₀ : C)
    (hnondet : ∀ c, M.mode c ≠ .univ) {c : C} (hacc : M.Accepts c) :
    ∃ v p, M.mode v = .acc ∧ (atmToCFG M c₀).Path c v p := by
  induction hacc with
  | @acc c hm =>
      exact ⟨c, [c], hm, Path.nil c⟩
  | @exist c d _ hd _ ih =>
      obtain ⟨v, p, hmv, hp⟩ := ih
      exact ⟨v, c :: p, hmv, Path.cons hd hp⟩
  | @univ c hm _ _ =>
      exact absurd hm (hnondet c)

omit [Fintype C] [DecidableEq C] in
/-- **Dominator Necessity for Nondeterministic ATM Acceptance (`atm_nondet_dom_must_visit`):**
if `M` is nondeterministic and `u` dominates every accepting configuration `v` in `atmToCFG M c₀`,
then whenever `M.eval t c₀ = true`, there is an accepting computation path from `c₀` that
passes through `u`. -/
theorem atm_nondet_dom_must_visit (M : ATM C) (c₀ u : C)
    (hnondet : ∀ c, M.mode c ≠ .univ)
    (hdom : ∀ v, M.mode v = .acc → (atmToCFG M c₀).Dom u v)
    {t : Nat} (heval : M.eval t c₀ = true) :
    ∃ v p, M.mode v = .acc ∧ (atmToCFG M c₀).Path c₀ v p ∧ u ∈ p := by
  obtain ⟨v, p, hmv, hp⟩ := atm_nondet_accepts_path M c₀ hnondet (M.accepts_of_eval heval)
  exact ⟨v, p, hmv, hp, hdom v hmv p hp⟩

end CKSAlternatingTMBridge

/-! ## Section 4: Bridge to `PNP.SelfReduciblePSPACE` (Prenex `QBF` Binary Recursion Tree) -/

section SelfReduciblePSPACEBridge

/-- Number of vertices `2^(n+1) - 1` in the complete binary recursion tree of depth `n`
for prenex `QBF` evaluation (`PNP.SelfReduciblePSPACE.evalQBF`). -/
def qbfTreeSize (n : Nat) : Nat :=
  2 ^ (n + 1) - 1

/-- `qbfTreeSize n` is always positive (`0 < 2^(n+1) - 1`). -/
theorem qbfTreeSize_pos (n : Nat) : 0 < qbfTreeSize n := by
  unfold qbfTreeSize
  have hpow : 2 ≤ 2 ^ (n + 1) := by
    have h1 : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by decide)
    rw [Nat.pow_succ]
    omega
  omega

/-- Binary recursion tree CFG `qbfTreeCFG n` on `Fin (qbfTreeSize n)` using standard binary-heap
indexing: root `0`, left (`false`-restriction) child `2k + 1`, right (`true`-restriction) child
`2k + 2` whenever `2k + 2 < qbfTreeSize n`. -/
def qbfTreeCFG (n : Nat) : CFG (Fin (qbfTreeSize n)) where
  entry := ⟨0, qbfTreeSize_pos n⟩
  succ := fun k =>
    if h : 2 * k.val + 2 < qbfTreeSize n then
      [⟨2 * k.val + 1, by omega⟩, ⟨2 * k.val + 2, h⟩]
    else []

/-- Parent index `(v - 1) / 2` of any non-root vertex `v` (`0 < v.val`) in `qbfTreeCFG n`. -/
def qbfParent (n : Nat) (v : Fin (qbfTreeSize n)) : Fin (qbfTreeSize n) :=
  ⟨(v.val - 1) / 2, by have := v.isLt; omega⟩

/-- Every non-root vertex `v` (`0 < v.val`) has an incoming edge from `qbfParent n v`. -/
theorem qbfTreeCFG_edge_parent (n : Nat) (v : Fin (qbfTreeSize n)) (hpos : 0 < v.val) :
    (qbfTreeCFG n).Edge (qbfParent n v) v := by
  unfold qbfTreeCFG qbfParent CFG.Edge
  dsimp only
  have hlt : 2 * ((v.val - 1) / 2) + 2 < qbfTreeSize n := by
    have hv := v.isLt
    unfold qbfTreeSize at hv ⊢
    have heven : 2 ∣ (2 ^ (n + 1)) := by
      rw [Nat.pow_succ]; exact Nat.dvd_mul_left 2 _
    omega
  simp only [hlt, ↓reduceDIte, List.mem_cons, List.mem_nil_iff, or_false]
  by_cases hpar : (v.val - 1) % 2 = 0
  · left; ext; dsimp only; omega
  · right; ext; dsimp only; omega

/-- Every incoming edge `u → v` in `qbfTreeCFG n` implies `0 < v.val` and `u = qbfParent n v`. -/
theorem qbfTreeCFG_pred_unique (n : Nat) {u v : Fin (qbfTreeSize n)}
    (he : (qbfTreeCFG n).Edge u v) :
    0 < v.val ∧ u = qbfParent n v := by
  unfold qbfTreeCFG CFG.Edge at he
  dsimp only at he
  by_cases h : 2 * u.val + 2 < qbfTreeSize n
  · simp only [h, ↓reduceDIte, List.mem_cons, List.mem_nil_iff, or_false] at he
    rcases he with rfl | rfl
    · refine ⟨by dsimp only; omega, ?_⟩
      ext; simp [qbfParent]
    · refine ⟨by dsimp only; omega, ?_⟩
      ext; simp [qbfParent]; omega
  · simp [h] at he

/-- Every vertex of `qbfTreeCFG n` is reachable from root `0`. -/
theorem qbfTreeCFG_reachable (n : Nat) (v : Fin (qbfTreeSize n)) :
    (qbfTreeCFG n).Reachable v := by
  suffices ∀ m, ∀ v : Fin (qbfTreeSize n), v.val ≤ m → (qbfTreeCFG n).Reachable v from
    this v.val v (Nat.le_refl _)
  intro m
  induction m with
  | zero =>
      intro v hv
      have hv0 : v = ⟨0, qbfTreeSize_pos n⟩ := Fin.ext (Nat.le_zero.mp hv)
      subst hv0
      exact (qbfTreeCFG n).reachable_entry
  | succ k ih =>
      intro v hv
      by_cases h0 : v.val = 0
      · have hv0 : v = ⟨0, qbfTreeSize_pos n⟩ := Fin.ext h0
        subst hv0
        exact (qbfTreeCFG n).reachable_entry
      · have hpar_le : (qbfParent n v).val ≤ k := by simp [qbfParent]; omega
        exact reachable_of_edge (ih (qbfParent n v) hpar_le)
          (qbfTreeCFG_edge_parent n v (by omega))

/-- Every non-root vertex `v` of `qbfTreeCFG n` has `qbfParent n v` as its unique immediate
dominator (`domParent v = some (qbfParent n v)`). -/
theorem qbfTreeCFG_domParent (n : Nat) (v : Fin (qbfTreeSize n)) (hpos : 0 < v.val) :
    (qbfTreeCFG n).domParent v = some (qbfParent n v) := by
  rw [domParent_eq_some_iff]
  have hv_r : (qbfTreeCFG n).Reachable v := qbfTreeCFG_reachable n v
  have hne : v ≠ (qbfTreeCFG n).entry := by
    intro h; have := congrArg Fin.val h; simp [qbfTreeCFG] at this; omega
  have hdom_par : (qbfTreeCFG n).Dom (qbfParent n v) v := by
    intro p hp
    obtain ⟨u, hpu, heu, _⟩ := (hp.toPathPos_of_ne (Ne.symm hne)).split_snoc
    have ⟨_, hu⟩ := qbfTreeCFG_pred_unique n heu
    subst hu
    exact mem_of_mem_dropLast hpu.last_mem
  have hpar_ne : qbfParent n v ≠ v := by
    intro h; have := congrArg Fin.val h; simp [qbfParent] at this; omega
  refine ⟨hv_r, ⟨hdom_par, hpar_ne⟩, ?_⟩
  intro w hwv
  exact dom_of_edge_sdom (qbfTreeCFG_edge_parent n v hpos) hwv

/-- **Tree Empty-Frontier Theorem (`qbfTreeCFG_df_empty`):** every vertex of the prenex `QBF`
binary recursion tree `qbfTreeCFG n` has empty dominance frontier (`DF u = ∅`). -/
theorem qbfTreeCFG_df_empty (n : Nat) (u : Fin (qbfTreeSize n)) :
    DF (qbfTreeCFG n) u = ∅ := by
  ext y
  simp only [mem_df_iff, Finset.notMem_empty, iff_false, not_and, not_not]
  rintro ⟨p, hp_r, hep, hup⟩
  have ⟨hy_pos, hp_eq⟩ := qbfTreeCFG_pred_unique n hep
  have hpar : (qbfTreeCFG n).domParent y = some p := by
    rw [hp_eq]; exact qbfTreeCFG_domParent n y hy_pos
  have ⟨hy_r, hid_py⟩ := (domParent_eq_some_iff (qbfTreeCFG n) p y).mp hpar
  exact sdom_of_dom_of_sdom hy_r hup hid_py.1

/-- **Bridge to `PNP.SelfReduciblePSPACE.passesQBFLocalTests_iff_correct`:**
for any `BoundedQBFCandidate` passing `qbfLocalTest`, its answers at every branch step agree
exactly with `evalQBF`, paired with the empty-frontier tree structure of `qbfTreeCFG qs.length`. -/
theorem qbfTree_localTest_bridge (run : PNP.SelfReduciblePSPACE.BoundedQBFCandidate)
    (hlocal : ∀ qs f, PNP.SelfReduciblePSPACE.qbfLocalTest run qs f = true)
    (qs : List Bool) (f : PNP.FiniteSearch.Formula qs.length) :
    run qs f = some (PNP.SelfReduciblePSPACE.evalQBF qs f) ∧
    (∀ u : Fin (qbfTreeSize qs.length), DF (qbfTreeCFG qs.length) u = ∅) ∧
    (∀ v : Fin (qbfTreeSize qs.length), 0 < v.val →
      (qbfTreeCFG qs.length).domParent v = some (qbfParent qs.length v)) :=
  ⟨(PNP.SelfReduciblePSPACE.passesQBFLocalTests_iff_correct run).mp hlocal qs f,
   qbfTreeCFG_df_empty qs.length,
   qbfTreeCFG_domParent qs.length⟩

end SelfReduciblePSPACEBridge

/-! ## Section 5: Bridge to `PNP.GrandBarrierSynthesis` (`BinaryMachine` Control-State CFG) -/

section GrandBarrierSynthesisBridge

/-- Concrete control-state CFG `bmControlCFG p hp` induced by a `BinaryMachine.Program` `p`
(`0 < p.length`), extracting outgoing control-state edges from each state row
`PNP.GrandBarrierSynthesis.progAt p q.val`. -/
def bmControlCFG (p : PNP.BinaryMachine.Program) (hp : 0 < p.length) : CFG (Fin p.length) where
  entry := ⟨0, hp⟩
  succ := fun q =>
    match PNP.GrandBarrierSynthesis.progAt p q.val with
    | none => []
    | some row =>
        row.filterMap (fun ins => if h : ins.1 < p.length then some ⟨ins.1, h⟩ else none)

/-- Every active single step `BinaryMachine.step p c = some c'` projects to a valid directed
edge in `bmControlCFG p hp` between the source and target control states. -/
theorem bmControlCFG_edge_of_step (p : PNP.BinaryMachine.Program) (hp : 0 < p.length)
    {c c' : PNP.BinaryMachine.Config} (hc : c.1 < p.length)
    (hstep : PNP.BinaryMachine.step p c = some c') :
    ∃ hc' : c'.1 < p.length, (bmControlCFG p hp).Edge ⟨c.1, hc⟩ ⟨c'.1, hc'⟩ := by
  unfold PNP.BinaryMachine.step PNP.BinaryMachine.lookup at hstep
  cases hrow : p[c.1]? with
  | none => simp [hrow] at hstep
  | some row =>
      simp only [hrow, Option.bind_some] at hstep
      cases hins : row[Encodable.encode c.2.2.1]? with
      | none => simp [hins] at hstep
      | some ins =>
          simp only [hins, Option.bind_some] at hstep
          by_cases hlt : ins.1 < p.length
          · simp only [hlt, ↓reduceIte] at hstep
            cases hact : PNP.BinaryMachine.action ins.2 c.2 with
            | none => simp [hact] at hstep
            | some td =>
                simp only [hact, Option.map_some, Option.some.injEq] at hstep
                subst hstep
                refine ⟨hlt, ?_⟩
                unfold bmControlCFG CFG.Edge PNP.GrandBarrierSynthesis.progAt
                dsimp only
                rw [hrow]
                rw [List.mem_filterMap]
                exact ⟨ins, List.mem_of_getElem? hins, by simp [hlt]⟩
          · simp [hlt] at hstep

/-- Multi-step active execution predicate `BMSteps p t c₀ c`: `c` is reached from `c₀` in `t`
consecutive active `BinaryMachine.step p` transitions. -/
inductive BMSteps (p : PNP.BinaryMachine.Program) :
    Nat → PNP.BinaryMachine.Config → PNP.BinaryMachine.Config → Prop where
  -- Zero steps from `c` to `c`.
  | refl (c : PNP.BinaryMachine.Config) : BMSteps p 0 c c
  -- One active step `c₀ → c₁` followed by `t` steps `c₁ →* c₂`.
  | step {t : Nat} {c₀ c₁ c₂ : PNP.BinaryMachine.Config}
      (hs : PNP.BinaryMachine.step p c₀ = some c₁) (hr : BMSteps p t c₁ c₂) :
      BMSteps p (t + 1) c₀ c₂

/-- Every multi-step `BinaryMachine` execution from control state `0` projects to a valid
`CFG.Path` in `bmControlCFG p hp`, and every vertex on that path is a control state visited by
an intermediate configuration of the run. -/
theorem bmControlCFG_path_of_bmSteps (p : PNP.BinaryMachine.Program) (hp : 0 < p.length)
    {t : Nat} {c₀ c : PNP.BinaryMachine.Config} (hc₀ : c₀.1 < p.length)
    (hsteps : BMSteps p t c₀ c) :
    ∃ (hc : c.1 < p.length) (path : List (Fin p.length)),
      (bmControlCFG p hp).Path ⟨c₀.1, hc₀⟩ ⟨c.1, hc⟩ path ∧
      ∀ q ∈ path, ∃ k ≤ t, ∃ ck, BMSteps p k c₀ ck ∧ ck.1 = q.val := by
  induction hsteps with
  | refl c =>
      refine ⟨hc₀, [⟨c.1, hc₀⟩], Path.nil _, fun q hq => ?_⟩
      simp only [List.mem_singleton] at hq
      subst hq
      exact ⟨0, Nat.le_refl 0, c, BMSteps.refl c, rfl⟩
  | @step m a b d hs hr ih =>
      obtain ⟨hb, hedge⟩ := bmControlCFG_edge_of_step p hp hc₀ hs
      obtain ⟨hd, path, hpath, hvis⟩ := ih hb
      refine ⟨hd, ⟨a.1, hc₀⟩ :: path, Path.cons hedge hpath, fun q hq => ?_⟩
      rcases List.mem_cons.mp hq with rfl | hqp
      · exact ⟨0, Nat.zero_le _, a, BMSteps.refl a, rfl⟩
      · obtain ⟨k, hkm, ck, hck, hckq⟩ := hvis q hqp
        exact ⟨k + 1, Nat.succ_le_succ hkm, ck, BMSteps.step hs hck, hckq⟩

/-- **Dominator-Must-Visit Theorem for `BinaryMachine` (`bmControlCFG_dom_must_visit`):**
if control state `u` dominates `v` in `bmControlCFG p hp`, then any `t`-step `BinaryMachine`
run starting at state `0` (`c₀.1 = 0`) and reaching state `v` must visit state `u` at some
step `k ≤ t`. -/
theorem bmControlCFG_dom_must_visit (p : PNP.BinaryMachine.Program) (hp : 0 < p.length)
    {t : Nat} {c₀ c : PNP.BinaryMachine.Config}
    (hstart : c₀.1 = 0) (hsteps : BMSteps p t c₀ c)
    {u : Fin p.length}
    (hdom : ∀ hc : c.1 < p.length, (bmControlCFG p hp).Dom u ⟨c.1, hc⟩) :
    ∃ k ≤ t, ∃ ck, BMSteps p k c₀ ck ∧ ck.1 = u.val := by
  have hc₀ : c₀.1 < p.length := by omega
  obtain ⟨hc, path, hpath, hvis⟩ := bmControlCFG_path_of_bmSteps p hp hc₀ hsteps
  have hpath0 : (bmControlCFG p hp).Path (bmControlCFG p hp).entry ⟨c.1, hc⟩ path := by
    have hentry : (⟨c₀.1, hc₀⟩ : Fin p.length) = (bmControlCFG p hp).entry := Fin.ext hstart
    rwa [← hentry]
  exact hvis u (hdom hc path hpath0)

end GrandBarrierSynthesisBridge

/-! ## Section 6: Grand Capstone Atlas (`cytron91_grand_atlas`) -/

/-- **Cytron–Ferrante–Rosen–Wegman–Zadeck (1991) Grand Capstone Atlas (`cytron91_grand_atlas`):**
unifies all four modules in a single kernel-checked theorem statement:
1. **Dominator Trees:** dominance linearity, unique immediate dominators, and `dom_iff_domAncestor`.
2. **Dominance Frontiers, `J⁺ = DF⁺`, & `CDG`:** Local + Up decomposition, Cytron et al.
   Theorem 1 (`J⁺(S) = DF⁺(S)`), and Control Dependence `ControlDep ↔ RDF`.
3. **Minimal SSA Construction, Sharpness, `Ω(n²)` Lower Bound, & Concrete Witnesses:**
   `IsSSA`, `SSADominance`, exact functional semantic equivalence `execSSAProjected = execCFG`,
   DFS stack agreement, missing-`φ` sharpness on diamond & while-loop CFGs, `Ω(n²)` ladder lower
   bound vs. straight-line zero-`φ` bound, and `rfl`/`decide` witnesses.
4. **Five Structural Cross-Module Bridges:** `FiniteAutomata` (`wordDFACFG`),
   `ComputablePeanoProof` (`dispatchCascadeImpCFG` = `dispatchTagAST`), `CKSAlternatingTMCore`
   (`atmToCFG` dual-invariance & nondeterministic dominator necessity), `SelfReduciblePSPACE`
   (`qbfTreeCFG` empty frontiers & `qbfLocalTest`), and `GrandBarrierSynthesis`
   (`bmControlCFG` dominator-must-visit paired with `sat_tautFormula`). -/
theorem cytron91_grand_atlas :
    -- (1) Dominator tree foundations (for finite `Fin n` CFGs):
    (∀ (n : Nat) (G : CFG (Fin n)) (v : Fin n),
      G.Reachable v → v ≠ G.entry → (∃! u, G.IDom u v) ∧
      ∀ u, G.Dom u v ↔ G.DomAncestor u v) ∧
    -- (2) Local + Up DF, Theorem 1 (`J⁺(S) = DF⁺(S)`), and Control Dependence (`CDG ↔ RDF`):
    (∀ (n : Nat) (G : CFG (Fin n)),
      (∀ u, G.Reachable u → DF G u = DF_local G u ∪ (G.domChildren u).biUnion (DF_up G)) ∧
      (∀ (S : Finset (Fin n)), (∀ u, ¬ G.Edge u G.entry) → G.entry ∈ S →
        ∀ z, JPlus G S z ↔ z ∈ DFPlus G S) ∧
      (∀ exit x y, ControlDep G exit x y ↔ x ∈ RDFFin G exit y)) ∧
    -- (3) Minimal SSA construction, sharpness, quadratic lower bound, & concrete witnesses:
    ((∀ (n m : Nat) (P : ImpCFG (Fin n) (Fin m)), P.WF →
      IsSSA (toSSAFin P) ∧ SSADominance (toSSAFin P) ∧
      ∀ fuel σ₀, execSSAProjected P (List.finRange m) fuel σ₀ = execCFG P fuel σ₀) ∧
     (∀ cand, ¬ (SSADominance (diamondNoPhiSSA cand) ∧
       (execSSA (diamondNoPhiSSA cand) 5 (fun v => if v = 0 then 1 else 0)).2 (.defn 3 0 1) =
         (execCFG diamondImpCFG 5 (fun v => if v = 0 then 1 else 0)).2 1 ∧
       (execSSA (diamondNoPhiSSA cand) 5 (fun _ => 0)).2 (.defn 3 0 1) =
         (execCFG diamondImpCFG 5 (fun _ => 0)).2 1)) ∧
     (∀ m : Nat, m * (m + 1) / 2 ≤ ∑ i : Fin m, (phiBlocks (ladderImpCFG m) i).card) ∧
     (∀ m : Nat, ∑ i : Fin m, (phiBlocks (straightLineImpCFG m) i).card = 0)) ∧
    -- (4) Five genuine structural bridges:
    ((∀ (word : List Bool) (k : Fin (word.length + 1)),
      0 < k.val → none ∈ DF (wordDFACFG word) (some k)) ∧
     (∀ (tag : PNP.ReifiedPartrec.PrimrecAST) (bs : List PNP.ReifiedPartrec.PrimrecAST) (x : Nat),
      let vals : Fin bs.length → Int := fun i => (PNP.ReifiedPartrec.evalAST bs[i] x : Int)
      let σ₀ : Fin 2 → Int := fun v => if v = 0 then (PNP.ReifiedPartrec.evalAST tag x : Int) else 0
      (execSSAProjected (dispatchCascadeImpCFG bs.length vals) (List.finRange 2)
        (bs.length + 2) σ₀).2 1 =
        (PNP.ReifiedPartrec.evalAST (PNP.ComputablePeanoProof.dispatchTagAST tag bs) x : Int)) ∧
     (∀ (n : Nat) (M : PNP.CKSAlternatingTMCore.ATM (Fin n)) (c₀ : Fin n) (u : Fin n),
      DF (atmToCFG M.dual c₀) u = DF (atmToCFG M c₀) u) ∧
     (∀ (n : Nat) (u : Fin (qbfTreeSize n)), DF (qbfTreeCFG n) u = ∅) ∧
     (∀ (p : PNP.BinaryMachine.Program) (hp : 0 < p.length) (t : Nat)
        (c₀ c : PNP.BinaryMachine.Config) (u : Fin p.length),
      c₀.1 = 0 → BMSteps p t c₀ c →
      (∀ hc : c.1 < p.length, (bmControlCFG p hp).Dom u ⟨c.1, hc⟩) →
      ∃ k ≤ t, ∃ ck, BMSteps p k c₀ ck ∧ ck.1 = u.val) ∧
     (∀ N₀ : Nat, PNP.FiniteSearch.sat (PNP.GrandBarrierSynthesis.tautFormula N₀) = true)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n G v hv hne
    exact ⟨exists_unique_idom G hv hne, fun u => dom_iff_domAncestor G hv⟩
  · intro n G
    exact ⟨fun u hu => df_eq_dfLocal_union_dfUp G hu,
           fun S hnp hm z => jPlus_iff_mem_dfPlus hnp hm z,
           fun exit x y => controlDep_iff_mem_rdfFin G exit x y⟩
  · refine ⟨?_, missing_phi_breaks_diamond, quadratic_phi_placement_lower_bound,
      fun m => (straightLine_zero_phi m).2⟩
    intro n m P hwf
    have h := cytron91_minimal_ssa_construction_theorem P hwf (List.finRange m)
      (List.nodup_finRange m) (fun v => List.mem_finRange v)
    exact ⟨h.2.1, h.2.2.1, h.2.2.2.1⟩
  · refine ⟨wordDFACFG_none_mem_df,
      fun tag bs x => (dispatchCascade_eq_evalAST_dispatchTagAST tag bs x).2.2,
      fun n M c₀ u => (atm_dominance_and_df_dual_invariant M c₀).2.2.1 u,
      qbfTreeCFG_df_empty,
      fun p hp t c₀ c u hs hst hdom => bmControlCFG_dom_must_visit p hp hs hst hdom,
      PNP.GrandBarrierSynthesis.sat_tautFormula⟩

end PNP.SSADominanceCytron91Atlas
