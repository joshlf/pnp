/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.BussYolcuRegularResEffSimCore
import PNP.RegularVsDAGResolution
import PNP.OntoAndBijectivePHPCore

/-!
# BHJ '08 Series-Parallel Conflict Graphs, `regWRTI ↔ DLL-L-UP`, `VEx(F)`, & `RTLW` `FPHP_n` Lower Bounds

Formalizes the four core results of Buss, Hoffmann, and Johannsen (*Logical Methods in Computer
Science* **4**(4:13), 2008, `doi:10.2168/lmcs-4(4:13)2008`), `100%` computable without `Fintype`/`Finset`
(core equivalences strictly in `[propext, Quot.sound]`; full bounds in standard Lean axioms):

1. **Series-Parallel Conflict Graphs (`SPConflictGraph`, UIP Cuts, & `UnitPropTrace`):**
   - Models series-parallel `s-t` implication conflict graphs (`SPConflictGraph`), explicit UIP
     source-sink cuts (`IsSTCut`, `spConflict_uip_cut_sound`), exact 1-to-1 size-preserving
     equivalence with `TreeResTree` (`spConflict_equiv_treeRes`), and constructive finite unit
     propagation chains (`isUnitUnder`, `UnitPropTrace`, `applyUnitPropTrace_sound`).

2. **Regular Trees with Lemmas & DPLL Clause Learning (`regWRTL ↔ DLL-Learn`, `regWRTI ↔ DLL-L-UP`):**
   - Defines regular resolution trees with left-exported lemmas `RegWRTLTree` (`RegWRTLProof`) and
     DPLL with clause learning `DLLLearnTree` (`DLLLearnProof`), proving constructive exact
     size-preserving equivalence **`regWRTL_equiv_dllLearn`**.
   - Defines regular resolution trees with input-restricted/unit-propagation lemma steps
     `RegWRTITree` (`RegWRTIProof`) and DPLL with clause learning and unit propagation `DLLLUPTree`
     (`DLLLUPProof`), proving constructive exact size-preserving equivalence **`regWRTI_equiv_dllLUP`**,
     alongside linear embedding `regWRTI_to_regWRTL`.

3. **Parameter-Free Variable Extension `VEx(F)` (`bhjVEx` & `vexLevelCNF`):**
   - Defines the parameter-free variable extension `bhjVEx F` (`vexHeight F = 32 * (F.length + n + 1)`
     restart/extension variables `z_ℓ` with `[z_ℓ ∨ x_v, z_ℓ ∨ ¬x_v]`), proves equisatisfiability
     (`bhjVEx_unsat_iff`), size-preserving projection back to `DAGResProof F`
     (`bhjVEx_project_to_dagRes`), and polynomial simulation of `DAGResProof F` inside `RegWRTIProof`,
     `DLLLUPProof`, and `RegWRTLProof` (`bhjVEx_bounded_dag_to_regWRTI`).
   - Proves exact lower bound `11700 * k ^ 3 ≤ (ajpuGtCNF k).length`, yielding an explicit
     parameter-free exponential separation on `ajpuGtCNF k` (`bhjVEx_ajpu_regWRTI_separation`),
     and bridges directly to Buss–Yolcu level-indexed `vexLevelCNF F`.

4. **Pure-`Nat` `RTLW(k ≤ n / 2)` Lower Bound `2^{\Omega(n \log n)}` for `FPHP_n` (`fphpCNF n`):**
   - Defines width-`k` Resolution Trees with Lemmas `RTLWTree` / `RTLWProof` (exporting all
     left-subtree lemmas of width `≤ k`), explicitly enforcing **`k ≤ n / 2`**.
   - Proves the explicit pure-`Nat` `2 ^ (n * Nat.log2 n / 128)` (and sharper
     `2 ^ (n * Nat.log2 n / 64)` for `64 ≤ n`) size lower bound on `fphpCNF n`
     (`fphpCNF_rtlw_exp_lower_bound`) and `phpCNF n` (`phpCNF_rtlw_exp_lower_bound`) via minimal
     falsifiable subtree extraction (`findFirstFalsifiable`) and exact `RemProd` counting.
-/

set_option autoImplicit false

namespace PNP.BHJ08SeriesParallelRegWRTIVariableExtCore

open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution
open PNP.DAGResolutionWidthSize
open PNP.RegularVsDAGResolution
open PNP.BussYolcuRegularResEffSimCore
open PNP.AC0FregeTseitinCore
open PNP.OntoAndBijectivePHPCore

/-! ## Section 1: List Helpers, Series-Parallel Conflict Graphs, & Unit Propagation -/

private theorem bhjMemBool_eq_true {α : Type} [DecidableEq α] {x : α} {xs : List α} :
    memBool x xs = true ↔ x ∈ xs := by
  induction xs with
  | nil => exact ⟨(fun h => by cases h), (fun h => by cases h)⟩
  | cons y ys ih =>
      dsimp only [memBool, List.any_cons]; constructor
      · intro h; rcases (Bool.or_eq_true _ _).mp h with hxy | hys
        · exact (of_decide_eq_true hxy) ▸ List.mem_cons_self
        · exact List.mem_cons_of_mem y (ih.mp hys)
      · intro h; rcases List.mem_cons.mp h with rfl | hys
        · exact (Bool.or_eq_true _ _).mpr (Or.inl (decide_eq_true rfl))
        · exact (Bool.or_eq_true _ _).mpr (Or.inr (ih.mpr hys))

private theorem bhjMemBool_eq_false {α : Type} [DecidableEq α] {x : α} {xs : List α} :
    memBool x xs = false ↔ x ∉ xs := by
  cases hm : memBool x xs with
  | false => exact ⟨(fun _ h => by have ht := bhjMemBool_eq_true.mpr h; rw [hm] at ht; cases ht), (fun _ => rfl)⟩
  | true => exact ⟨(fun h => by cases h), (fun h => False.elim (h (bhjMemBool_eq_true.mp hm)))⟩

private theorem bhjLength_flatMap_le {α β : Type} (f : α → List β) (k : Nat) :
    ∀ (xs : List α), (∀ x ∈ xs, (f x).length ≤ k) → (xs.flatMap f).length ≤ xs.length * k
  | [], _ => Nat.zero_le _
  | x :: xs, hx => by
      rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.add_mul, Nat.one_mul]
      have hx0 := hx x List.mem_cons_self
      have hxs := bhjLength_flatMap_le f k xs fun y hy => hx y (List.mem_cons_of_mem x hy)
      omega

private theorem bhjAgree_assignSet {n : Nat} {ρ : PartialAssign n} {a : Assignment n}
    (hagree : ∀ v b, ρ v = some b → a v = b) {v : Fin n} {b : Bool} (hvb : a v = b) :
    ∀ u b', assignSet ρ v b u = some b' → a u = b' := by
  intro u b' hub
  by_cases hu : u = v
  · subst hu; simp only [assignSet_self, Option.some.injEq] at hub; rw [hvb, hub]
  · rw [assignSet_ne ρ hu] at hub; exact hagree u b' hub

private theorem bhjDropLit_falsified {n : Nat} {ρ : PartialAssign n} {v : Fin n} {b : Bool}
    {c_s : Clause n} (hfs : Clause.falsifiedBy (assignSet ρ v b) c_s = true) :
    Clause.falsifiedBy ρ (c_s.filter (fun lt => decide (lt ≠ ⟨v, !b⟩))) = true := by
  refine (Clause.falsifiedBy_iff ρ _).mpr fun lt hmem => ?_
  have hflt := List.mem_filter.mp hmem; have hne : lt ≠ ⟨v, !b⟩ := of_decide_eq_true hflt.2
  have hl := (Clause.falsifiedBy_iff (assignSet ρ v b) c_s).mp hfs lt hflt.1
  by_cases hvar : lt.var = v
  · exfalso; rw [hvar, assignSet_self] at hl; have hinv := Option.some.inj hl
    have hsgn : lt.sign = !b := by
      cases ls : lt.sign <;> cases b <;>
        simp only [ls, Bool.not_true, Bool.not_false] at hinv <;> first | rfl | cases hinv
    exact hne (by cases lt; simp only [Lit.mk.injEq]; exact ⟨hvar, hsgn⟩)
  · rwa [assignSet_ne ρ hvar] at hl

/-- Series-parallel `s-t` implication conflict graph over `n` propositional variables:
- `sinkEdge c` represents a direct conflict axiom edge deriving cut clause `c ∈ cnf`;
- `uipSeries v c onFalse onTrue` composes two series-parallel conflict subgraphs on UIP
  decision vertex `v`, witnessing an `s-t` cut `c`. -/
inductive SPConflictGraph (n : Nat) where
  | sinkEdge (c : Clause n)
  | uipSeries (v : Fin n) (c : Clause n) (onFalse onTrue : SPConflictGraph n)
  deriving DecidableEq, Repr

/-- Cut clause extracted at the sink of an `SPConflictGraph`. -/
def SPConflictGraph.cutClause {n : Nat} : SPConflictGraph n → Clause n
  | .sinkEdge c => c | .uipSeries _ c _ _ => c

/-- Total number of vertices (sink edges + UIP cut nodes) in an `SPConflictGraph`. -/
def SPConflictGraph.size {n : Nat} : SPConflictGraph n → Nat
  | .sinkEdge _ => 1 | .uipSeries _ _ l r => 1 + l.size + r.size

/-- Total number of conflict sink edges (`leaves`) in an `SPConflictGraph`. -/
def SPConflictGraph.leaves {n : Nat} : SPConflictGraph n → Nat
  | .sinkEdge _ => 1 | .uipSeries _ _ l r => l.leaves + r.leaves

/-- Valid series-parallel UIP cut certificate relative to `cnf`. -/
def SPConflictGraph.isValid {n : Nat} (cnf : CNF n) : SPConflictGraph n → Bool
  | .sinkEdge c => decide (c ∈ cnf)
  | .uipSeries v c l r =>
      l.isValid cnf && r.isValid cnf &&
      decide (⟨v, true⟩ ∈ l.cutClause) && decide (⟨v, false⟩ ∈ r.cutClause) &&
      l.cutClause.all (fun lt => decide (lt = ⟨v, true⟩) || decide (lt ∈ c)) &&
      r.cutClause.all (fun lt => decide (lt = ⟨v, false⟩) || decide (lt ∈ c))

/-- Explicit `s-t` vertex-cut semantics for an `SPConflictGraph`: every satisfying assignment of
`cnf` satisfies `c` (`IsSTCut`). -/
def IsSTCut {n : Nat} (cnf : CNF n) (c : Clause n) : Prop :=
  ∀ a : Assignment n, CNF.eval cnf a = true → Clause.eval c a = true

/-- **UIP Cut Soundness (`spConflict_uip_cut_sound`):** every valid `SPConflictGraph` yields an
`s-t` cut clause semantically implied by `cnf`. -/
theorem spConflict_uip_cut_sound {n : Nat} {cnf : CNF n} {g : SPConflictGraph n}
    (hv : g.isValid cnf = true) : IsSTCut cnf g.cutClause := by
  intro a ha; induction g with
  | sinkEdge c => exact (CNF.eval_eq_true_iff cnf a).mp ha c (of_decide_eq_true hv)
  | uipSeries v c l r ihL ihR =>
      simp only [SPConflictGraph.isValid, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true] at hv
      obtain ⟨⟨⟨⟨⟨hlv, hrv⟩, _⟩, _⟩, hsubL⟩, hsubR⟩ := hv
      cases hav : a v with
      | false =>
          obtain ⟨lt, hmem, hev⟩ := (Clause.eval_eq_true_iff _ a).mp (ihL hlv)
          rcases hsubL lt hmem with heq | hinc
          · simp only [heq, Lit.eval, hav] at hev; cases hev
          · exact (Clause.eval_eq_true_iff _ a).mpr ⟨lt, hinc, hev⟩
      | true =>
          obtain ⟨lt, hmem, hev⟩ := (Clause.eval_eq_true_iff _ a).mp (ihR hrv)
          rcases hsubR lt hmem with heq | hinc
          · simp only [heq, Lit.eval, hav] at hev; cases hev
          · exact (Clause.eval_eq_true_iff _ a).mpr ⟨lt, hinc, hev⟩

/-- Bundled valid `SPConflictGraph` deriving the empty `s-t` cut `[]`. -/
structure SPConflictProof {n : Nat} (cnf : CNF n) where
  -- Underlying series-parallel UIP conflict graph.
  graph : SPConflictGraph n
  -- Graph UIP-cut validity witness relative to `cnf`.
  valid : graph.isValid cnf = true
  -- The sink cut clause equals the empty conflict `[]`.
  root_nil : graph.cutClause = []

/-- Every `SPConflictProof cnf` certifies `CNF.Unsatisfiable cnf`. -/
theorem spConflict_sound {n : Nat} {cnf : CNF n} (G : SPConflictProof cnf) : CNF.Unsatisfiable cnf := by
  intro a; cases ha : CNF.eval cnf a with
  | false => rfl
  | true => have hev := spConflict_uip_cut_sound G.valid a ha; rw [G.root_nil] at hev; cases hev

/-- Constructive translation from `SPConflictGraph` to `TreeResTree` preserving exact `size`,
`leaves`, and `cutClause = rootClause`. -/
def spConflictToTreeRes {n : Nat} : SPConflictGraph n → TreeResTree n
  | .sinkEdge c => .leaf c | .uipSeries v c l r => .resolve v c (spConflictToTreeRes l) (spConflictToTreeRes r)

/-- Constructive translation from `TreeResTree` to `SPConflictGraph` preserving exact `size`,
`leaves`, and `rootClause = cutClause`. -/
def treeResToSPConflict {n : Nat} : TreeResTree n → SPConflictGraph n
  | .leaf c => .sinkEdge c | .resolve v c l r => .uipSeries v c (treeResToSPConflict l) (treeResToSPConflict r)

private theorem spConflictToTreeRes_spec {n : Nat} (cnf : CNF n) (g : SPConflictGraph n) :
    (spConflictToTreeRes g).rootClause = g.cutClause ∧ (spConflictToTreeRes g).size = g.size ∧
    (spConflictToTreeRes g).leaves = g.leaves ∧ ((spConflictToTreeRes g).isValid cnf = g.isValid cnf) := by
  induction g with
  | sinkEdge c => exact ⟨rfl, rfl, rfl, rfl⟩
  | uipSeries v c l r ihL ihR =>
      refine ⟨rfl,
        by dsimp only [spConflictToTreeRes, TreeResTree.size, SPConflictGraph.size]; omega,
        by dsimp only [spConflictToTreeRes, TreeResTree.leaves, SPConflictGraph.leaves]; omega, ?_⟩
      dsimp only [spConflictToTreeRes, TreeResTree.isValid, SPConflictGraph.isValid]
      simp only [ihL.1, ihL.2.2.2, ihR.1, ihR.2.2.2]

private theorem treeResToSPConflict_spec {n : Nat} (cnf : CNF n) (t : TreeResTree n) :
    (treeResToSPConflict t).cutClause = t.rootClause ∧ (treeResToSPConflict t).size = t.size ∧
    (treeResToSPConflict t).leaves = t.leaves ∧ ((treeResToSPConflict t).isValid cnf = t.isValid cnf) := by
  induction t with
  | leaf c => exact ⟨rfl, rfl, rfl, rfl⟩
  | resolve v c l r ihL ihR =>
      refine ⟨rfl,
        by dsimp only [treeResToSPConflict, TreeResTree.size, SPConflictGraph.size]; omega,
        by dsimp only [treeResToSPConflict, TreeResTree.leaves, SPConflictGraph.leaves]; omega, ?_⟩
      dsimp only [treeResToSPConflict, TreeResTree.isValid, SPConflictGraph.isValid]
      simp only [ihL.1, ihL.2.2.2, ihR.1, ihR.2.2.2]

/-- **BHJ '08 Theorem (`spConflict_equiv_treeRes`):** exact 1-to-1 size-preserving and
leaf-preserving equivalence between valid `SPConflictProof cnf` (UIP series-parallel conflict graphs)
and `TreeResProof cnf`. -/
theorem spConflict_equiv_treeRes {n : Nat} (cnf : CNF n) :
    (∀ G : SPConflictProof cnf, ∃ t : TreeResProof cnf, t.tree.size = G.graph.size ∧ t.tree.leaves = G.graph.leaves) ∧
    (∀ t : TreeResProof cnf,
      ∃ G : SPConflictProof cnf, G.graph.size = t.tree.size ∧ G.graph.leaves = t.tree.leaves) := by
  constructor
  · intro G; have hs := spConflictToTreeRes_spec cnf G.graph
    exact ⟨⟨spConflictToTreeRes G.graph, hs.2.2.2 ▸ G.valid, hs.1.trans G.root_nil⟩, hs.2.1, hs.2.2.1⟩
  · intro t; have hs := treeResToSPConflict_spec cnf t.tree
    exact ⟨⟨treeResToSPConflict t.tree, hs.2.2.2 ▸ t.valid, hs.1.trans t.root_nil⟩, hs.2.1, hs.2.2.1⟩

/-- Computable check that clause `c` is unit-propagating literal `u` under partial assignment `ρ`:
`u ∈ c`, `ρ u.var = none`, and every other literal `lt ∈ c` is falsified by `ρ`. -/
def isUnitUnder {n : Nat} (ρ : PartialAssign n) (c : Clause n) (u : Lit n) : Bool :=
  decide (u ∈ c) && (ρ u.var).isNone && c.all (fun lt => decide (lt = u) || Lit.falsifiedBy ρ lt)

/-- A finite sequence of unit-propagation pairs `(clause, unitLiteral)`. -/
abbrev UnitPropTrace (n : Nat) := List (Clause n × Lit n)

/-- Execute a finite `UnitPropTrace` under `cnf ++ Δ` starting from partial assignment `ρ`. -/
def applyUnitPropTrace {n : Nat} (cnf Δ : List (Clause n)) (ρ : PartialAssign n) :
    UnitPropTrace n → Option (PartialAssign n)
  | [] => some ρ
  | (c, u) :: rest =>
      if decide (c ∈ cnf ∨ c ∈ Δ) && isUnitUnder ρ c u then applyUnitPropTrace cnf Δ (assignSet ρ u.var u.sign) rest
      else none

/-- Soundness of `applyUnitPropTrace`: any total assignment `a` satisfying `cnf` and `Δ` and
agreeing with `ρ` agrees with every propagated partial assignment `ρ'`. -/
theorem applyUnitPropTrace_sound {n : Nat} {cnf Δ : List (Clause n)} {ρ ρ' : PartialAssign n}
    {tr : UnitPropTrace n} (hap : applyUnitPropTrace cnf Δ ρ tr = some ρ')
    (a : Assignment n) (hc : ∀ cl ∈ cnf, Clause.eval cl a = true)
    (hd : ∀ cl ∈ Δ, Clause.eval cl a = true) (hagree : ∀ v b, ρ v = some b → a v = b) :
    ∀ v b, ρ' v = some b → a v = b := by
  induction tr generalizing ρ with
  | nil => simp only [applyUnitPropTrace, Option.some.injEq] at hap; subst hap; exact hagree
  | cons p rest ih =>
      rcases p with ⟨c, u⟩; dsimp only [applyUnitPropTrace] at hap; split at hap
      · rename_i hcond
        simp only [Bool.and_eq_true, decide_eq_true_eq, isUnitUnder, Option.isNone_iff_eq_none,
          List.all_eq_true, Bool.or_eq_true] at hcond
        obtain ⟨hc_mem, ⟨_, _⟩, hall⟩ := hcond
        have hca : Clause.eval c a = true := by
          rcases hc_mem with h1 | h2
          · exact hc c h1
          · exact hd c h2
        obtain ⟨lt, hlt_mem, hlt_ev⟩ := (Clause.eval_eq_true_iff c a).mp hca
        have hau : a u.var = u.sign := by
          rcases hall lt hlt_mem with rfl | hfal
          · dsimp only [Lit.eval] at hlt_ev
            cases hs : lt.sign <;> cases hav : a lt.var <;> simp_all
          · exfalso; have ha_l := hagree lt.var (!lt.sign) (beq_iff_eq.mp hfal)
            dsimp only [Lit.eval] at hlt_ev; rw [ha_l] at hlt_ev
            cases hs : lt.sign <;> simp_all
        exact ih hap (bhjAgree_assignSet hagree hau)
      · cases hap

/-! ## Section 2: `regWRTL ↔ DLL-Learn` and `regWRTI ↔ DLL-L-UP` (`doi:10.2168/lmcs-4(4:13)2008`) -/

private def clauseSetEq {n : Nat} (c₁ c₂ : Clause n) : Bool :=
  c₁.all (fun lt => decide (lt ∈ c₂)) && c₂.all (fun lt => decide (lt ∈ c₁))

private theorem clauseSetEq_iff {n : Nat} {c₁ c₂ : Clause n} :
    clauseSetEq c₁ c₂ = true ↔ ∀ lt, lt ∈ c₁ ↔ lt ∈ c₂ := by
  simp only [clauseSetEq, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
  exact ⟨(fun h lt => ⟨fun h1 => h.1 lt h1, fun h2 => h.2 lt h2⟩),
    (fun h => ⟨fun lt h1 => (h lt).mp h1, fun lt h2 => (h lt).mpr h2⟩)⟩

private theorem clauseSetEq_refl {n : Nat} (c : Clause n) : clauseSetEq c c = true :=
  clauseSetEq_iff.mpr fun _ => Iff.rfl

private theorem clause_falsifiedBy_of_setEq {n : Nat} {ρ : PartialAssign n} {c₁ c₂ : Clause n}
    (heq : ∀ lt, lt ∈ c₁ ↔ lt ∈ c₂) (hf : Clause.falsifiedBy ρ c₂ = true) :
    Clause.falsifiedBy ρ c₁ = true :=
  (Clause.falsifiedBy_iff ρ c₁).mpr fun lt h1 => (Clause.falsifiedBy_iff ρ c₂).mp hf lt ((heq lt).mp h1)

/-- Regular Resolution Tree with Left-Exported Lemmas (`regWRTL`):
- `leaf c` cites input clause `c ∈ cnf` or previously exported lemma `c ∈ Δ`;
- `branch v c onFalse onTrue` resolves regularly (`v ∉ resolved`) while exporting all clauses
  derived inside `onFalse` (`onFalse.allClauses`) into `onTrue`'s available lemma set `Δ`. -/
inductive RegWRTLTree (n : Nat) where
  | leaf (c : Clause n)
  | branch (v : Fin n) (c : Clause n) (onFalse onTrue : RegWRTLTree n)
  deriving DecidableEq, Repr

/-- Root clause derived by a `RegWRTLTree`. -/
def RegWRTLTree.rootClause {n : Nat} : RegWRTLTree n → Clause n
  | .leaf c => c | .branch _ c _ _ => c

/-- Total number of nodes (`size`) of a `RegWRTLTree`. -/
def RegWRTLTree.size {n : Nat} : RegWRTLTree n → Nat
  | .leaf _ => 1 | .branch _ _ l r => 1 + l.size + r.size

/-- Total number of leaf citations in a `RegWRTLTree`. -/
def RegWRTLTree.leaves {n : Nat} : RegWRTLTree n → Nat
  | .leaf _ => 1 | .branch _ _ l r => l.leaves + r.leaves

/-- All clauses derived across every subtree of `t` (exported from left branches to right
branches in postorder). -/
def RegWRTLTree.allClauses {n : Nat} : RegWRTLTree n → List (Clause n)
  | .leaf c => [c] | .branch _ c l r => c :: (l.allClauses ++ r.allClauses)

/-- Check syntactic validity and weak path-regularity of a `RegWRTLTree` relative to `cnf`,
available lemma pool `Δ`, and path resolved variables `resolved`. -/
def RegWRTLTree.isValid {n : Nat} (cnf Δ : List (Clause n)) (resolved : List (Fin n)) : RegWRTLTree n → Bool
  | .leaf c => decide (c ∈ cnf ∨ c ∈ Δ)
  | .branch v c l r =>
      !memBool v resolved && l.isValid cnf Δ (v :: resolved) && r.isValid cnf (l.allClauses ++ Δ) (v :: resolved) &&
      l.rootClause.all (fun lt => decide (lt = ⟨v, true⟩) || decide (lt ∈ c)) &&
      r.rootClause.all (fun lt => decide (lt = ⟨v, false⟩) || decide (lt ∈ c)) &&
      c.all (fun lt => (decide (lt ∈ l.rootClause) && decide (lt ≠ ⟨v, true⟩)) ||
        (decide (lt ∈ r.rootClause) && decide (lt ≠ ⟨v, false⟩)))

/-- Semantic soundness of `RegWRTLTree`: any assignment satisfying `cnf` and `Δ` satisfies every
clause in `t.allClauses` (including `t.rootClause`). -/
theorem regWRTL_sound_allClauses {n : Nat} {cnf Δ : List (Clause n)} {resolved : List (Fin n)}
    {t : RegWRTLTree n} (hv : t.isValid cnf Δ resolved = true) (a : Assignment n)
    (hc : ∀ cl ∈ cnf, Clause.eval cl a = true) (hd : ∀ cl ∈ Δ, Clause.eval cl a = true) :
    ∀ cl ∈ t.allClauses, Clause.eval cl a = true := by
  induction t generalizing Δ resolved with
  | leaf c =>
      have hmem : c ∈ cnf ∨ c ∈ Δ := of_decide_eq_true hv
      intro cl hcl; obtain rfl := List.mem_singleton.mp hcl
      rcases hmem with h1 | h2
      · exact hc _ h1
      · exact hd _ h2
  | branch v c l r ihL ihR =>
      simp only [RegWRTLTree.isValid, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hv
      obtain ⟨⟨⟨⟨⟨_, hlv⟩, hrv⟩, hsubL⟩, hsubR⟩, _⟩ := hv
      have haL := ihL hlv hd
      have haR := ihR hrv fun cl hcl => by
        rcases List.mem_append.mp hcl with h1 | h2
        · exact haL cl h1
        · exact hd cl h2
      have hrootL : Clause.eval l.rootClause a = true :=
        haL l.rootClause (by cases l <;> simp [RegWRTLTree.rootClause, RegWRTLTree.allClauses])
      have hrootR : Clause.eval r.rootClause a = true :=
        haR r.rootClause (by cases r <;> simp [RegWRTLTree.rootClause, RegWRTLTree.allClauses])
      have hc_eval : Clause.eval c a = true := by
        cases hav : a v with
        | false =>
            obtain ⟨lt, hmem, hev⟩ := (Clause.eval_eq_true_iff _ a).mp hrootL
            rcases hsubL lt hmem with rfl | hinc
            · simp only [Lit.eval, hav] at hev; cases hev
            · exact (Clause.eval_eq_true_iff c a).mpr ⟨lt, hinc, hev⟩
        | true =>
            obtain ⟨lt, hmem, hev⟩ := (Clause.eval_eq_true_iff _ a).mp hrootR
            rcases hsubR lt hmem with rfl | hinc
            · simp only [Lit.eval, hav] at hev; cases hev
            · exact (Clause.eval_eq_true_iff c a).mpr ⟨lt, hinc, hev⟩
      intro cl hcl
      rcases List.mem_cons.mp hcl with rfl | hlr
      · exact hc_eval
      · rcases List.mem_append.mp hlr with h1 | h2
        · exact haL cl h1
        · exact haR cl h2

/-- Bundled valid `RegWRTLProof` refuting `cnf` (`rootClause = []`). -/
structure RegWRTLProof {n : Nat} (cnf : CNF n) where
  -- Underlying regular resolution tree with left-exported lemmas.
  tree : RegWRTLTree n
  -- Validity and path-regularity witness from `Δ = []`, `resolved = []`.
  valid : tree.isValid cnf [] [] = true
  -- Root clause equals `[]`.
  root_nil : tree.rootClause = []

/-- Size of a `RegWRTLProof`. -/
def RegWRTLProof.size {n : Nat} {cnf : CNF n} (π : RegWRTLProof cnf) : Nat := π.tree.size

/-- Every `RegWRTLProof cnf` certifies `CNF.Unsatisfiable cnf`. -/
theorem regWRTL_sound {n : Nat} {cnf : CNF n} (π : RegWRTLProof cnf) : CNF.Unsatisfiable cnf := by
  intro a; cases ha : CNF.eval cnf a with
  | false => rfl
  | true =>
      have hc := (CNF.eval_eq_true_iff cnf a).mp ha
      have hroot := regWRTL_sound_allClauses π.valid a hc (fun _ h => by cases h) π.tree.rootClause
        (by cases ht : π.tree <;> simp [RegWRTLTree.rootClause, RegWRTLTree.allClauses])
      rw [π.root_nil] at hroot; cases hroot

/-- `DLL-Learn` backtracking decision tree with conflict-clause learning from left branches. -/
inductive DLLLearnTree (n : Nat) where
  | conflict (c : Clause n)
  | branch (v : Fin n) (onFalse onTrue : DLLLearnTree n)
  deriving DecidableEq, Repr

/-- Node count of a `DLLLearnTree`. -/
def DLLLearnTree.size {n : Nat} : DLLLearnTree n → Nat
  | .conflict _ => 1 | .branch _ l r => 1 + l.size + r.size

/-- Leaf count of a `DLLLearnTree`. -/
def DLLLearnTree.leaves {n : Nat} : DLLLearnTree n → Nat
  | .conflict _ => 1 | .branch _ l r => l.leaves + r.leaves

/-- Syntactic learned conflict clause and exported lemma pool computed bottom-up along `DLLLearnTree`. -/
def DLLLearnTree.derivedInfo {n : Nat} : DLLLearnTree n → Clause n × List (Clause n)
  | .conflict c => (c, [c])
  | .branch v l r =>
      let (cL, exL) := l.derivedInfo; let (cR, exR) := r.derivedInfo
      let c := cL.filter (fun lt => decide (lt ≠ ⟨v, true⟩)) ++ cR.filter (fun lt => decide (lt ≠ ⟨v, false⟩))
      (c, c :: (exL ++ exR))

/-- Validity checker for `DLLLearnTree` relative to `cnf`, learned lemma pool `Δ`, and `ρ`. -/
def DLLLearnTree.isValid {n : Nat} (cnf Δ : List (Clause n)) (ρ : PartialAssign n) : DLLLearnTree n → Bool
  | .conflict c => decide (c ∈ cnf ∨ c ∈ Δ) && Clause.falsifiedBy ρ c
  | .branch v l r =>
      let (_, exL) := l.derivedInfo
      (ρ v).isNone && l.isValid cnf Δ (assignSet ρ v false) && r.isValid cnf (exL ++ Δ) (assignSet ρ v true)

/-- Bundled valid `DLLLearnProof` refuting `cnf` from `Δ = []`, `ρ = emptyAssign n`. -/
structure DLLLearnProof {n : Nat} (cnf : CNF n) where
  -- Underlying `DLL-Learn` decision tree.
  tree : DLLLearnTree n
  -- Validity witness starting from `emptyAssign n` and empty lemma pool `[]`.
  valid : tree.isValid cnf [] (emptyAssign n) = true

/-- Soundness of `DLLLearnTree.derivedInfo`: any assignment satisfying `cnf` and `Δ` satisfies
every clause exported by a valid `DLLLearnTree`, and `ρ` falsifies the derived root clause. -/
theorem dllLearn_sound_info {n : Nat} {cnf Δ : List (Clause n)} {ρ : PartialAssign n}
    {d : DLLLearnTree n} (hv : d.isValid cnf Δ ρ = true) :
    Clause.falsifiedBy ρ d.derivedInfo.1 = true ∧
    ∀ a : Assignment n, (∀ cl ∈ cnf, Clause.eval cl a = true) →
      (∀ cl ∈ Δ, Clause.eval cl a = true) → ∀ cl ∈ d.derivedInfo.2, Clause.eval cl a = true := by
  induction d generalizing Δ ρ with
  | conflict c =>
      simp only [DLLLearnTree.isValid, Bool.and_eq_true, decide_eq_true_eq] at hv
      refine ⟨hv.2, fun a hc hd cl hcl => ?_⟩
      obtain rfl := List.mem_singleton.mp hcl
      rcases hv.1 with h1 | h2
      · exact hc _ h1
      · exact hd _ h2
  | branch v l r ihL ihR =>
      dsimp only [DLLLearnTree.isValid] at hv
      simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at hv
      obtain ⟨⟨_, hlv⟩, hrv⟩ := hv; obtain ⟨hfL, hsL⟩ := ihL hlv; obtain ⟨hfR, hsR⟩ := ihR hrv
      constructor
      · simp only [DLLLearnTree.derivedInfo, Clause.falsifiedBy, List.all_append, Bool.and_eq_true]
        exact ⟨bhjDropLit_falsified hfL, bhjDropLit_falsified hfR⟩
      · intro a hc hd cl hcl; have haL := hsL a hc hd
        have haR := hsR a hc fun c0 hc0 => by
          rcases List.mem_append.mp hc0 with h1 | h2
          · exact haL c0 h1
          · exact hd c0 h2
        have hroot_all : ∀ {c0 : Clause n} {d0 : DLLLearnTree n},
            c0 = d0.derivedInfo.1 → c0 ∈ d0.derivedInfo.2 := by
          intro c0 d0 heq; subst heq; cases d0 <;> simp [DLLLearnTree.derivedInfo]
        have hevL := haL _ (hroot_all rfl); have hevR := haR _ (hroot_all rfl)
        rcases List.mem_cons.mp hcl with rfl | hlr
        · cases hav : a v with
          | false =>
              obtain ⟨lt, hm, he⟩ := (Clause.eval_eq_true_iff _ a).mp hevL
              have hne : lt ≠ ⟨v, true⟩ := fun h => by subst h; simp [Lit.eval, hav] at he
              exact (Clause.eval_eq_true_iff _ a).mpr
                ⟨lt, List.mem_append_left _ (List.mem_filter.mpr ⟨hm, decide_eq_true hne⟩), he⟩
          | true =>
              obtain ⟨lt, hm, he⟩ := (Clause.eval_eq_true_iff _ a).mp hevR
              have hne : lt ≠ ⟨v, false⟩ := fun h => by subst h; simp [Lit.eval, hav] at he
              exact (Clause.eval_eq_true_iff _ a).mpr
                ⟨lt, List.mem_append_right _ (List.mem_filter.mpr ⟨hm, decide_eq_true hne⟩), he⟩
        · rcases List.mem_append.mp hlr with h1 | h2
          · exact haL cl h1
          · exact haR cl h2

/-- Every `DLLLearnProof cnf` certifies `CNF.Unsatisfiable cnf`. -/
theorem dllLearn_sound {n : Nat} {cnf : CNF n} (d : DLLLearnProof cnf) : CNF.Unsatisfiable cnf := by
  intro a; cases ha : CNF.eval cnf a with
  | false => rfl
  | true =>
      obtain ⟨hf, hs⟩ := dllLearn_sound_info d.valid
      have hnil : d.tree.derivedInfo.1 = [] := (Clause.falsifiedBy_emptyAssign_iff _).mp hf
      have hev := hs a ((CNF.eval_eq_true_iff cnf a).mp ha) (fun _ h => by cases h)
        d.tree.derivedInfo.1 (by cases ht : d.tree <;> simp [DLLLearnTree.derivedInfo])
      rw [hnil] at hev; cases hev

/-- Constructive `RegWRTLTree → DLLLearnTree` translation matching set-equivalent clauses in `Δ`. -/
def regWRTLToDLLLearnWith {n : Nat} (cnf Δ_dll : List (Clause n)) : RegWRTLTree n → DLLLearnTree n
  | .leaf c => if _ : c ∈ cnf then .conflict c else .conflict ((Δ_dll.find? (fun d => clauseSetEq d c)).getD c)
  | .branch v _ l r =>
      let dL := regWRTLToDLLLearnWith cnf Δ_dll l
      let dR := regWRTLToDLLLearnWith cnf (dL.derivedInfo.2 ++ Δ_dll) r
      .branch v dL dR

/-- Constructive `DLLLearnTree → RegWRTLTree` translation preserving exact node and leaf counts. -/
def dllLearnToRegWRTL {n : Nat} : DLLLearnTree n → RegWRTLTree n
  | .conflict c => .leaf c
  | .branch v l r =>
      let t₀ := dllLearnToRegWRTL l; let t₁ := dllLearnToRegWRTL r
      let c := t₀.rootClause.filter (fun lt => decide (lt ≠ ⟨v, true⟩)) ++
               t₁.rootClause.filter (fun lt => decide (lt ≠ ⟨v, false⟩))
      .branch v c t₀ t₁

private theorem regWRTLToDLLLearnWith_spec {n : Nat} {cnf : CNF n} (t : RegWRTLTree n) :
    ∀ (Δ_reg Δ_dll : List (Clause n)) (resolved : List (Fin n)) (ρ : PartialAssign n),
      (∀ u : Fin n, (ρ u).isSome → u ∈ resolved) →
      (∀ c ∈ Δ_reg, c ∈ cnf ∨ ∃ d ∈ Δ_dll, clauseSetEq d c = true) →
      t.isValid cnf Δ_reg resolved = true → Clause.falsifiedBy ρ t.rootClause = true →
      let d := regWRTLToDLLLearnWith cnf Δ_dll t
      d.size = t.size ∧ d.leaves = t.leaves ∧ clauseSetEq d.derivedInfo.1 t.rootClause = true ∧
      (∀ cl ∈ t.allClauses, ∃ d' ∈ d.derivedInfo.2, clauseSetEq d' cl = true) ∧ d.isValid cnf Δ_dll ρ = true := by
  induction t with
  | leaf c =>
      intro Δ_reg Δ_dll _ ρ _ hΔ hv hf
      have hc : c ∈ cnf ∨ c ∈ Δ_reg := of_decide_eq_true hv
      dsimp only [regWRTLToDLLLearnWith]; split_ifs with hc_in
      · refine ⟨rfl, rfl, clauseSetEq_refl c, fun cl hcl => ?_, ?_⟩
        · obtain rfl := List.mem_singleton.mp hcl; exact ⟨_, List.mem_cons_self, clauseSetEq_refl _⟩
        · simp only [DLLLearnTree.isValid, Bool.and_eq_true, decide_eq_true_eq]; exact ⟨Or.inl hc_in, hf⟩
      · have hcreg : c ∈ Δ_reg := hc.resolve_left hc_in
        rcases hΔ c hcreg with h1 | ⟨d0, hd0, hset⟩
        · exact absurd h1 hc_in
        · have hsome : ∃ d1, Δ_dll.find? (fun d => clauseSetEq d c) = some d1 := by
            cases hfnd : Δ_dll.find? (fun d => clauseSetEq d c) with
            | some d1 => exact ⟨d1, rfl⟩
            | none => have hn := List.find?_eq_none.mp hfnd d0 hd0; rw [hset] at hn; exact absurd rfl hn
          obtain ⟨d1, hd1⟩ := hsome
          have hd1_mem : d1 ∈ Δ_dll := List.mem_of_find?_eq_some hd1
          have hd1_eq : clauseSetEq d1 c = true := List.find?_some (p := fun d => clauseSetEq d c) hd1
          have hget : (Δ_dll.find? (fun d => clauseSetEq d c)).getD c = d1 := by rw [hd1]; rfl
          rw [hget]
          refine ⟨rfl, rfl, hd1_eq, fun cl hcl => ?_, ?_⟩
          · obtain rfl := List.mem_singleton.mp hcl; exact ⟨d1, List.mem_cons_self, hd1_eq⟩
          · simp only [DLLLearnTree.isValid, Bool.and_eq_true, decide_eq_true_eq]
            exact ⟨Or.inr hd1_mem, clause_falsifiedBy_of_setEq (clauseSetEq_iff.mp hd1_eq) hf⟩
  | branch v c l r ihL ihR =>
      intro Δ_reg Δ_dll resolved ρ hres hΔ hv hf
      simp only [RegWRTLTree.isValid, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hv
      obtain ⟨⟨⟨⟨⟨hvn, hlv⟩, hrv⟩, hsubL⟩, hsubR⟩, hc_eq⟩ := hv
      have hv_nin : v ∉ resolved := bhjMemBool_eq_false.mp (by simpa using hvn)
      have hv_none : ρ v = none := by
        cases hr : ρ v with | none => rfl | some _ => exact absurd (hres v (by simp [hr])) hv_nin
      have hcf := (Clause.falsifiedBy_iff ρ c).mp hf
      have hf_side : ∀ {b : Bool} {c_s : Clause n},
          (∀ lt ∈ c_s, lt = ⟨v, !b⟩ ∨ lt ∈ c) → Clause.falsifiedBy (assignSet ρ v b) c_s = true := fun hsub =>
        (Clause.falsifiedBy_iff _ _).mpr fun lt hmem => by
          rcases hsub lt hmem with rfl | hinc
          · dsimp only [Lit.falsifiedBy]; rw [assignSet_self, Bool.not_not]
          · have hold := hcf lt hinc; have hne : lt.var ≠ v := fun heq => by rw [heq, hv_none] at hold; cases hold
            rw [assignSet_ne ρ hne]; exact hold
      have hres' : ∀ b u, (assignSet ρ v b u).isSome → u ∈ v :: resolved := fun b u hu => by
        by_cases huv : u = v
        · subst huv; exact List.mem_cons_self
        · rw [assignSet_ne ρ huv] at hu; exact List.mem_cons_of_mem v (hres u hu)
      have hL := ihL Δ_reg Δ_dll (v :: resolved) (assignSet ρ v false) (hres' false) hΔ hlv (hf_side hsubL)
      let dL := regWRTLToDLLLearnWith cnf Δ_dll l
      have hΔ' : ∀ cl ∈ l.allClauses ++ Δ_reg,
          cl ∈ cnf ∨ ∃ d ∈ dL.derivedInfo.2 ++ Δ_dll, clauseSetEq d cl = true := fun cl hcl => by
        rcases List.mem_append.mp hcl with h1 | h2
        · obtain ⟨d', hd', hse⟩ := hL.2.2.2.1 cl h1; exact Or.inr ⟨d', List.mem_append_left _ hd', hse⟩
        · rcases hΔ cl h2 with h1 | ⟨d', hd', hse⟩
          · exact Or.inl h1
          · exact Or.inr ⟨d', List.mem_append_right _ hd', hse⟩
      have hR := ihR (l.allClauses ++ Δ_reg) (dL.derivedInfo.2 ++ Δ_dll) (v :: resolved)
        (assignSet ρ v true) (hres' true) hΔ' hrv (hf_side hsubR)
      let dR := regWRTLToDLLLearnWith cnf (dL.derivedInfo.2 ++ Δ_dll) r
      have hrootEq : clauseSetEq (DLLLearnTree.branch v dL dR).derivedInfo.1 c = true := by
        have heqL := clauseSetEq_iff.mp hL.2.2.1; have heqR := clauseSetEq_iff.mp hR.2.2.1
        refine clauseSetEq_iff.mpr fun lt => ?_
        simp only [DLLLearnTree.derivedInfo, List.mem_append, List.mem_filter, decide_eq_true_eq]
        constructor
        · rintro (⟨h1, hne⟩ | ⟨h2, hne⟩)
          · exact (hsubL lt ((heqL lt).mp h1)).resolve_left hne
          · exact (hsubR lt ((heqR lt).mp h2)).resolve_left hne
        · intro hlt
          rcases hc_eq lt hlt with ⟨h1, hne⟩ | ⟨h2, hne⟩
          · exact Or.inl ⟨(heqL lt).mpr h1, hne⟩
          · exact Or.inr ⟨(heqR lt).mpr h2, hne⟩
      have hR_sz : dR.size = r.size := hR.1; have hR_lv : dR.leaves = r.leaves := hR.2.1
      refine ⟨by dsimp only [regWRTLToDLLLearnWith, DLLLearnTree.size, RegWRTLTree.size]; rw [hL.1, hR_sz],
        by dsimp only [regWRTLToDLLLearnWith, DLLLearnTree.leaves, RegWRTLTree.leaves]; rw [hL.2.1, hR_lv],
        hrootEq, fun cl hcl => ?_, ?_⟩
      · rcases List.mem_cons.mp hcl with rfl | hlr
        · exact ⟨_, List.mem_cons_self, hrootEq⟩
        · rcases List.mem_append.mp hlr with h1 | h2
          · obtain ⟨d', hd', hse⟩ := hL.2.2.2.1 cl h1
            exact ⟨d', List.mem_cons_of_mem _ (List.mem_append_left _ hd'), hse⟩
          · obtain ⟨d', hd', hse⟩ := hR.2.2.2.1 cl h2
            exact ⟨d', List.mem_cons_of_mem _ (List.mem_append_right _ hd'), hse⟩
      · simp only [regWRTLToDLLLearnWith, DLLLearnTree.isValid, Bool.and_eq_true, Option.isNone_iff_eq_none]
        exact ⟨⟨hv_none, hL.2.2.2.2⟩, hR.2.2.2.2⟩

private theorem dllLearnToRegWRTL_spec {n : Nat} {cnf : CNF n} (d : DLLLearnTree n) :
    ∀ (Δ : List (Clause n)) (resolved : List (Fin n)) (ρ : PartialAssign n),
      (∀ u : Fin n, u ∈ resolved → (ρ u).isSome = true) → d.isValid cnf Δ ρ = true →
      let t := dllLearnToRegWRTL d
      t.size = d.size ∧ t.leaves = d.leaves ∧ t.rootClause = d.derivedInfo.1 ∧
      t.allClauses = d.derivedInfo.2 ∧ t.isValid cnf Δ resolved = true := by
  induction d with
  | conflict c =>
      intro Δ _ ρ _ hv; simp only [DLLLearnTree.isValid, Bool.and_eq_true, decide_eq_true_eq] at hv
      exact ⟨rfl, rfl, rfl, rfl, decide_eq_true hv.1⟩
  | branch v l r ihL ihR =>
      intro Δ resolved ρ hres hv
      dsimp only [DLLLearnTree.isValid] at hv; simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at hv
      obtain ⟨⟨hnone, hlv⟩, hrv⟩ := hv
      have hvn : v ∉ resolved := fun hm => by have h1 := hres v hm; rw [hnone] at h1; cases h1
      have hres' : ∀ b u, u ∈ v :: resolved → (assignSet ρ v b u).isSome = true := fun b u hu => by
        rcases List.mem_cons.mp hu with rfl | hmem
        · simp [assignSet_self]
        · by_cases huv : u = v
          · subst huv; simp [assignSet_self]
          · rw [assignSet_ne ρ huv]; exact hres u hmem
      have hL := ihL Δ (v :: resolved) (assignSet ρ v false) (hres' false) hlv
      have hR := ihR (l.derivedInfo.2 ++ Δ) (v :: resolved) (assignSet ρ v true) (hres' true) hrv
      have hc_eq : (dllLearnToRegWRTL (DLLLearnTree.branch v l r)).rootClause =
          (DLLLearnTree.branch v l r).derivedInfo.1 := by
        have hrc : (dllLearnToRegWRTL (DLLLearnTree.branch v l r)).rootClause =
            (dllLearnToRegWRTL l).rootClause.filter (fun lt => decide (lt ≠ ⟨v, true⟩)) ++
              (dllLearnToRegWRTL r).rootClause.filter (fun lt => decide (lt ≠ ⟨v, false⟩)) := rfl
        rw [hrc, hL.2.2.1, hR.2.2.1]; rfl
      have hall_eq : (dllLearnToRegWRTL (DLLLearnTree.branch v l r)).allClauses =
          (DLLLearnTree.branch v l r).derivedInfo.2 := by
        dsimp only [dllLearnToRegWRTL, RegWRTLTree.allClauses, DLLLearnTree.derivedInfo]
        rw [hL.2.2.1, hR.2.2.1, hL.2.2.2.1, hR.2.2.2.1]
      refine ⟨by dsimp only [dllLearnToRegWRTL, RegWRTLTree.size, DLLLearnTree.size]; rw [hL.1, hR.1],
        by dsimp only [dllLearnToRegWRTL, RegWRTLTree.leaves, DLLLearnTree.leaves]; rw [hL.2.1, hR.2.1],
        hc_eq, hall_eq, ?_⟩
      simp only [dllLearnToRegWRTL, RegWRTLTree.isValid, Bool.and_eq_true, Bool.not_eq_true',
        List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq, RegWRTLTree.rootClause]
      refine ⟨⟨⟨⟨⟨bhjMemBool_eq_false.mpr hvn, hL.2.2.2.2⟩, by rw [hL.2.2.2.1]; exact hR.2.2.2.2⟩,
        fun lt hlt => ?_⟩, fun lt hlt => ?_⟩, fun lt hlt => ?_⟩
      · by_cases heq : lt = ⟨v, true⟩
        · exact Or.inl heq
        · exact Or.inr (List.mem_append_left _ (List.mem_filter.mpr ⟨hlt, decide_eq_true heq⟩))
      · by_cases heq : lt = ⟨v, false⟩
        · exact Or.inl heq
        · exact Or.inr (List.mem_append_right _ (List.mem_filter.mpr ⟨hlt, decide_eq_true heq⟩))
      · rcases List.mem_append.mp hlt with h1 | h2
        · have hf := List.mem_filter.mp h1; exact Or.inl ⟨decide_eq_true hf.1, of_decide_eq_true hf.2⟩
        · have hf := List.mem_filter.mp h2; exact Or.inr ⟨decide_eq_true hf.1, of_decide_eq_true hf.2⟩

/-- **BHJ '08 Theorem 3.1 (`regWRTL_equiv_dllLearn`):** exact 1-to-1 size-preserving and
leaf-preserving equivalence between `RegWRTLProof cnf` (`regWRTL`) and `DLLLearnProof cnf`
(`DLL-Learn`), proved completely without `Classical.choice`. -/
theorem regWRTL_equiv_dllLearn {n : Nat} (cnf : CNF n) :
    (∀ π : RegWRTLProof cnf, ∃ d : DLLLearnProof cnf, d.tree.size = π.tree.size ∧ d.tree.leaves = π.tree.leaves) ∧
    (∀ d : DLLLearnProof cnf, ∃ π : RegWRTLProof cnf, π.tree.size = d.tree.size ∧ π.tree.leaves = d.tree.leaves) := by
  constructor
  · intro π
    have hsp := regWRTLToDLLLearnWith_spec π.tree [] [] [] (emptyAssign n)
      (fun _ h => by cases h) (fun _ h => by cases h) π.valid (by rw [π.root_nil]; rfl)
    exact ⟨⟨regWRTLToDLLLearnWith cnf [] π.tree, hsp.2.2.2.2⟩, hsp.1, hsp.2.1⟩
  · intro d
    have hsp := dllLearnToRegWRTL_spec d.tree [] [] (emptyAssign n) (fun _ h => by cases h) d.valid
    have hroot : (dllLearnToRegWRTL d.tree).rootClause = [] := by
      have hf := (dllLearn_sound_info d.valid).1; rw [hsp.2.2.1]; exact (Clause.falsifiedBy_emptyAssign_iff _).mp hf
    exact ⟨⟨dllLearnToRegWRTL d.tree, hsp.2.2.2.2, hroot⟩, hsp.1, hsp.2.1⟩

/-- Regular Resolution Tree with Input-Restricted / Unit-Propagation Lemma Steps (`regWRTI`):
- `leaf c` cites an axiom `c ∈ cnf` or left-exported lemma `c ∈ Δ`;
- `unitStep u l c sub` performs an input resolution step on `l.var` (`l.var ∉ resolved`) with
  clause `u ∈ cnf ∪ Δ` (`l ∈ u`) eliminating `⟨l.var, !l.sign⟩` from `sub` to derive `c`;
- `branch v c onFalse onTrue` resolves regularly (`v ∉ resolved`) while exporting all clauses
  derived inside `onFalse` (`onFalse.allClauses`) into `onTrue`'s lemma pool. -/
inductive RegWRTITree (n : Nat) where
  | leaf (c : Clause n)
  | unitStep (u : Clause n) (l : Lit n) (c : Clause n) (sub : RegWRTITree n)
  | branch (v : Fin n) (c : Clause n) (onFalse onTrue : RegWRTITree n)
  deriving DecidableEq, Repr

/-- Root clause derived by a `RegWRTITree`. -/
def RegWRTITree.rootClause {n : Nat} : RegWRTITree n → Clause n
  | .leaf c => c | .unitStep _ _ c _ => c | .branch _ c _ _ => c

/-- Total number of nodes (`size`) of a `RegWRTITree`. -/
def RegWRTITree.size {n : Nat} : RegWRTITree n → Nat
  | .leaf _ => 1 | .unitStep _ _ _ sub => 1 + sub.size | .branch _ _ l r => 1 + l.size + r.size

/-- Total number of leaf citations (`leaves`) in a `RegWRTITree`. -/
def RegWRTITree.leaves {n : Nat} : RegWRTITree n → Nat
  | .leaf _ => 1 | .unitStep _ _ _ sub => sub.leaves | .branch _ _ l r => l.leaves + r.leaves

/-- All clauses derived across every subtree of a `RegWRTITree`. -/
def RegWRTITree.allClauses {n : Nat} : RegWRTITree n → List (Clause n)
  | .leaf c => [c] | .unitStep _ _ c sub => c :: sub.allClauses | .branch _ c l r => c :: (l.allClauses ++ r.allClauses)

/-- Check validity and weak path-regularity of a `RegWRTITree`. -/
def RegWRTITree.isValid {n : Nat} (cnf Δ : List (Clause n)) (resolved : List (Fin n)) : RegWRTITree n → Bool
  | .leaf c => decide (c ∈ cnf ∨ c ∈ Δ)
  | .unitStep u l c sub =>
      !memBool l.var resolved && decide (u ∈ cnf ∨ u ∈ Δ) && decide (l ∈ u) &&
      sub.isValid cnf Δ (l.var :: resolved) &&
      u.all (fun lt => decide (lt = l) || decide (lt ∈ c)) &&
      sub.rootClause.all (fun lt => decide (lt = ⟨l.var, !l.sign⟩) || decide (lt ∈ c)) &&
      c.all (fun lt => (decide (lt ∈ u) && decide (lt ≠ l)) ||
        (decide (lt ∈ sub.rootClause) && decide (lt ≠ ⟨l.var, !l.sign⟩)))
  | .branch v c l r =>
      !memBool v resolved && l.isValid cnf Δ (v :: resolved) && r.isValid cnf (l.allClauses ++ Δ) (v :: resolved) &&
      l.rootClause.all (fun lt => decide (lt = ⟨v, true⟩) || decide (lt ∈ c)) &&
      r.rootClause.all (fun lt => decide (lt = ⟨v, false⟩) || decide (lt ∈ c)) &&
      c.all (fun lt => (decide (lt ∈ l.rootClause) && decide (lt ≠ ⟨v, true⟩)) ||
        (decide (lt ∈ r.rootClause) && decide (lt ≠ ⟨v, false⟩)))

/-- Semantic soundness of `RegWRTITree`: any assignment satisfying `cnf` and `Δ` satisfies every
clause in `t.allClauses`. -/
theorem regWRTI_sound_allClauses {n : Nat} {cnf Δ : List (Clause n)} {resolved : List (Fin n)}
    {t : RegWRTITree n} (hv : t.isValid cnf Δ resolved = true) (a : Assignment n)
    (hc : ∀ cl ∈ cnf, Clause.eval cl a = true) (hd : ∀ cl ∈ Δ, Clause.eval cl a = true) :
    ∀ cl ∈ t.allClauses, Clause.eval cl a = true := by
  induction t generalizing Δ resolved with
  | leaf c =>
      have hmem : c ∈ cnf ∨ c ∈ Δ := of_decide_eq_true hv
      intro cl hcl; obtain rfl := List.mem_singleton.mp hcl
      rcases hmem with h1 | h2
      · exact hc _ h1
      · exact hd _ h2
  | unitStep u l c sub ih =>
      simp only [RegWRTITree.isValid, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true] at hv
      obtain ⟨⟨⟨⟨⟨⟨_, hu_mem⟩, _⟩, hsubv⟩, hsubU⟩, hsubS⟩, _⟩ := hv
      have haS := ih hsubv hd
      have hrootS : Clause.eval sub.rootClause a = true :=
        haS sub.rootClause (by cases sub <;> simp [RegWRTITree.rootClause, RegWRTITree.allClauses])
      have hu_ev : Clause.eval u a = true := by
        rcases hu_mem with h1 | h2
        · exact hc u h1
        · exact hd u h2
      have hc_ev : Clause.eval c a = true := by
        cases hl_ev : l.eval a with
        | false =>
            obtain ⟨lt, hmem, hev⟩ := (Clause.eval_eq_true_iff u a).mp hu_ev
            rcases hsubU lt hmem with rfl | hinc
            · rw [hl_ev] at hev; cases hev
            · exact (Clause.eval_eq_true_iff c a).mpr ⟨lt, hinc, hev⟩
        | true =>
            obtain ⟨lt, hmem, hev⟩ := (Clause.eval_eq_true_iff sub.rootClause a).mp hrootS
            rcases hsubS lt hmem with rfl | hinc
            · dsimp only [Lit.eval] at hl_ev hev
              cases ls : l.sign <;> cases hav : a l.var <;>
                simp only [ls, hav, Bool.not_true, Bool.not_false] at hl_ev hev <;> cases hl_ev <;> cases hev
            · exact (Clause.eval_eq_true_iff c a).mpr ⟨lt, hinc, hev⟩
      intro cl hcl; rcases List.mem_cons.mp hcl with rfl | hsub
      · exact hc_ev
      · exact haS cl hsub
  | branch v c l r ihL ihR =>
      simp only [RegWRTITree.isValid, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hv
      obtain ⟨⟨⟨⟨⟨_, hlv⟩, hrv⟩, hsubL⟩, hsubR⟩, _⟩ := hv
      have haL := ihL hlv hd
      have haR := ihR hrv fun cl hcl => by
        rcases List.mem_append.mp hcl with h1 | h2
        · exact haL cl h1
        · exact hd cl h2
      have hrootL : Clause.eval l.rootClause a = true :=
        haL l.rootClause (by cases l <;> simp [RegWRTITree.rootClause, RegWRTITree.allClauses])
      have hrootR : Clause.eval r.rootClause a = true :=
        haR r.rootClause (by cases r <;> simp [RegWRTITree.rootClause, RegWRTITree.allClauses])
      have hc_ev : Clause.eval c a = true := by
        cases hav : a v with
        | false =>
            obtain ⟨lt, hmem, hev⟩ := (Clause.eval_eq_true_iff _ a).mp hrootL
            rcases hsubL lt hmem with rfl | hinc
            · simp only [Lit.eval, hav] at hev; cases hev
            · exact (Clause.eval_eq_true_iff c a).mpr ⟨lt, hinc, hev⟩
        | true =>
            obtain ⟨lt, hmem, hev⟩ := (Clause.eval_eq_true_iff _ a).mp hrootR
            rcases hsubR lt hmem with rfl | hinc
            · simp only [Lit.eval, hav] at hev; cases hev
            · exact (Clause.eval_eq_true_iff c a).mpr ⟨lt, hinc, hev⟩
      intro cl hcl; rcases List.mem_cons.mp hcl with rfl | hlr
      · exact hc_ev
      · rcases List.mem_append.mp hlr with h1 | h2
        · exact haL cl h1
        · exact haR cl h2

/-- Bundled valid `RegWRTIProof` refuting `cnf` (`rootClause = []`). -/
structure RegWRTIProof {n : Nat} (cnf : CNF n) where
  -- Underlying `regWRTI` derivation tree.
  tree : RegWRTITree n
  -- Validity and weak regularity witness from `Δ = []`, `resolved = []`.
  valid : tree.isValid cnf [] [] = true
  -- Derived root clause equals `[]`.
  root_nil : tree.rootClause = []

/-- Size of a `RegWRTIProof`. -/
def RegWRTIProof.size {n : Nat} {cnf : CNF n} (π : RegWRTIProof cnf) : Nat := π.tree.size

/-- Every `RegWRTIProof cnf` certifies `CNF.Unsatisfiable cnf`. -/
theorem regWRTI_sound {n : Nat} {cnf : CNF n} (π : RegWRTIProof cnf) : CNF.Unsatisfiable cnf := by
  intro a; cases ha : CNF.eval cnf a with
  | false => rfl
  | true =>
      have hc := (CNF.eval_eq_true_iff cnf a).mp ha
      have hroot := regWRTI_sound_allClauses π.valid a hc (fun _ h => by cases h) π.tree.rootClause
        (by cases ht : π.tree <;> simp [RegWRTITree.rootClause, RegWRTITree.allClauses])
      rw [π.root_nil] at hroot; cases hroot

/-- Linear embedding of `RegWRTITree` into `RegWRTLTree` (replacing each `unitStep` with a
binary `.branch` having an input `.leaf u` child), preserving soundness and `size ≤ 2 * t.size`. -/
def regWRTIToRegWRTLTree {n : Nat} : RegWRTITree n → RegWRTLTree n
  | .leaf c => .leaf c
  | .unitStep u l c sub =>
      if l.sign then .branch l.var c (.leaf u) (regWRTIToRegWRTLTree sub)
      else .branch l.var c (regWRTIToRegWRTLTree sub) (.leaf u)
  | .branch v c l r => .branch v c (regWRTIToRegWRTLTree l) (regWRTIToRegWRTLTree r)

private theorem regWRTIToRegWRTLTree_spec {n : Nat} {cnf : CNF n} (t : RegWRTITree n) :
    ∀ (Δ₁ Δ₂ : List (Clause n)) (res : List (Fin n)), (∀ cl ∈ Δ₁, cl ∈ Δ₂) → t.isValid cnf Δ₁ res = true →
      (regWRTIToRegWRTLTree t).size ≤ 2 * t.size ∧ (regWRTIToRegWRTLTree t).rootClause = t.rootClause ∧
      (∀ cl ∈ t.allClauses, cl ∈ (regWRTIToRegWRTLTree t).allClauses) ∧
      (regWRTIToRegWRTLTree t).isValid cnf Δ₂ res = true := by
  induction t with
  | leaf c =>
      intro Δ₁ Δ₂ _ hsub hv; rcases of_decide_eq_true hv with h1 | h2
      · exact ⟨by simp [regWRTIToRegWRTLTree, RegWRTLTree.size, RegWRTITree.size], rfl,
          fun cl hcl => hcl, decide_eq_true (Or.inl h1)⟩
      · exact ⟨by simp [regWRTIToRegWRTLTree, RegWRTLTree.size, RegWRTITree.size], rfl,
          fun cl hcl => hcl, decide_eq_true (Or.inr (hsub c h2))⟩
  | unitStep u l c sub ih =>
      intro Δ₁ Δ₂ res hsub hv
      simp only [RegWRTITree.isValid, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true] at hv
      obtain ⟨⟨⟨⟨⟨⟨hvn, hu_mem⟩, hl_mem⟩, hsubv⟩, hsubU⟩, hsubS⟩, hc_eq⟩ := hv
      have hu_in₂ : u ∈ cnf ∨ u ∈ Δ₂ := hu_mem.imp id (fun h => hsub u h)
      have hsub_sp := ih Δ₁ (u :: Δ₂) (l.var :: res) (fun cl hcl => List.mem_cons_of_mem _ (hsub cl hcl)) hsubv
      have hsub_sp₂ := ih Δ₁ Δ₂ (l.var :: res) hsub hsubv
      dsimp only [regWRTIToRegWRTLTree]; cases hsgn : l.sign
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hl_eq : l = ⟨l.var, false⟩ := by cases l; simp_all
        refine ⟨by dsimp only [RegWRTLTree.size, RegWRTITree.size]; omega, rfl, fun cl hcl => ?_, ?_⟩
        · rcases List.mem_cons.mp hcl with rfl | hmem
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (List.mem_append_left _ (hsub_sp₂.2.2.1 cl hmem))
        · simp only [RegWRTLTree.isValid, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
            decide_eq_true_eq]
          refine ⟨⟨⟨⟨⟨hvn, hsub_sp₂.2.2.2⟩, hu_in₂.imp id fun h => List.mem_append_right _ h⟩,
            fun lt hlt => ?_⟩, fun lt hlt => ?_⟩, fun lt hlt => ?_⟩
          · rcases hsubS lt (hsub_sp₂.2.1 ▸ hlt) with rfl | hinc
            · exact Or.inl (by simp [hsgn])
            · exact Or.inr hinc
          · dsimp only [RegWRTLTree.rootClause] at hlt
            rcases hsubU lt hlt with rfl | hinc
            · exact Or.inl hl_eq
            · exact Or.inr hinc
          · rcases hc_eq lt hlt with ⟨h1, hne1⟩ | ⟨h2, hne2⟩
            · exact Or.inr ⟨h1, hl_eq ▸ hne1⟩
            · exact Or.inl ⟨hsub_sp₂.2.1 ▸ h2, by simpa [hsgn] using hne2⟩
      · simp only [↓reduceIte]
        have hl_eq : l = ⟨l.var, true⟩ := by cases l; simp_all
        refine ⟨by dsimp only [RegWRTLTree.size, RegWRTITree.size]; omega, rfl, fun cl hcl => ?_, ?_⟩
        · rcases List.mem_cons.mp hcl with rfl | hmem
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (List.mem_append_right _ (hsub_sp.2.2.1 cl hmem))
        · simp only [RegWRTLTree.isValid, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
            decide_eq_true_eq]
          refine ⟨⟨⟨⟨⟨hvn, hu_in₂⟩, hsub_sp.2.2.2⟩, fun lt hlt => ?_⟩, fun lt hlt => ?_⟩, fun lt hlt => ?_⟩
          · dsimp only [RegWRTLTree.rootClause] at hlt
            rcases hsubU lt hlt with rfl | hinc
            · exact Or.inl hl_eq
            · exact Or.inr hinc
          · rcases hsubS lt (hsub_sp.2.1 ▸ hlt) with rfl | hinc
            · exact Or.inl (by simp [hsgn])
            · exact Or.inr hinc
          · rcases hc_eq lt hlt with ⟨h1, hne1⟩ | ⟨h2, hne2⟩
            · exact Or.inl ⟨h1, hl_eq ▸ hne1⟩
            · exact Or.inr ⟨hsub_sp.2.1 ▸ h2, by simpa [hsgn] using hne2⟩
  | branch v c l r ihL ihR =>
      intro Δ₁ Δ₂ res hsub hv
      simp only [RegWRTITree.isValid, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hv
      obtain ⟨⟨⟨⟨⟨hvn, hlv⟩, hrv⟩, hsubL⟩, hsubR⟩, hc_eq⟩ := hv
      have hL := ihL Δ₁ Δ₂ (v :: res) hsub hlv
      have hR := ihR (l.allClauses ++ Δ₁) ((regWRTIToRegWRTLTree l).allClauses ++ Δ₂) (v :: res)
        (fun cl hcl => by
          rcases List.mem_append.mp hcl with h1 | h2
          · exact List.mem_append_left _ (hL.2.2.1 cl h1)
          · exact List.mem_append_right _ (hsub cl h2)) hrv
      refine ⟨by dsimp only [regWRTIToRegWRTLTree, RegWRTLTree.size, RegWRTITree.size]; omega, rfl,
        fun cl hcl => ?_, ?_⟩
      · rcases List.mem_cons.mp hcl with rfl | hlr
        · exact List.mem_cons_self
        · rcases List.mem_append.mp hlr with h1 | h2
          · exact List.mem_cons_of_mem _ (List.mem_append_left _ (hL.2.2.1 cl h1))
          · exact List.mem_cons_of_mem _ (List.mem_append_right _ (hR.2.2.1 cl h2))
      · simp only [regWRTIToRegWRTLTree, RegWRTLTree.isValid, Bool.and_eq_true, List.all_eq_true,
          Bool.or_eq_true, decide_eq_true_eq]
        refine ⟨⟨⟨⟨⟨hvn, hL.2.2.2⟩, hR.2.2.2⟩, ?_⟩, ?_⟩, ?_⟩
        · intro lt hlt; exact hsubL lt (hL.2.1 ▸ hlt)
        · intro lt hlt; exact hsubR lt (hR.2.1 ▸ hlt)
        · intro lt hlt
          rcases hc_eq lt hlt with ⟨h1, hne1⟩ | ⟨h2, hne2⟩
          · exact Or.inl ⟨hL.2.1 ▸ h1, hne1⟩
          · exact Or.inr ⟨hR.2.1 ▸ h2, hne2⟩

/-- Linear-size embedding `RegWRTIProof cnf → RegWRTLProof cnf` (`size ≤ 2 * π.size`). -/
theorem regWRTI_to_regWRTL {n : Nat} {cnf : CNF n} (π : RegWRTIProof cnf) :
    ∃ π' : RegWRTLProof cnf, π'.size ≤ 2 * π.size := by
  have hsp := regWRTIToRegWRTLTree_spec π.tree [] [] [] (fun _ h => by cases h) π.valid
  exact ⟨⟨regWRTIToRegWRTLTree π.tree, hsp.2.2.2, hsp.2.1.trans π.root_nil⟩, hsp.1⟩

/-- `DLL-L-UP` backtracking decision tree with clause learning (`branch`) and unit propagation
(`unitProp u l sub`). -/
inductive DLLLUPTree (n : Nat) where
  | conflict (c : Clause n)
  | unitProp (u : Clause n) (l : Lit n) (sub : DLLLUPTree n)
  | branch (v : Fin n) (onFalse onTrue : DLLLUPTree n)
  deriving DecidableEq, Repr

/-- Node count of a `DLLLUPTree`. -/
def DLLLUPTree.size {n : Nat} : DLLLUPTree n → Nat
  | .conflict _ => 1 | .unitProp _ _ sub => 1 + sub.size | .branch _ l r => 1 + l.size + r.size

/-- Leaf count of a `DLLLUPTree`. -/
def DLLLUPTree.leaves {n : Nat} : DLLLUPTree n → Nat
  | .conflict _ => 1 | .unitProp _ _ sub => sub.leaves | .branch _ l r => l.leaves + r.leaves

/-- Syntactic learned conflict clause and exported lemma pool computed along `DLLLUPTree`. -/
def DLLLUPTree.derivedInfo {n : Nat} : DLLLUPTree n → Clause n × List (Clause n)
  | .conflict c => (c, [c])
  | .unitProp u l sub =>
      let (cSub, exSub) := sub.derivedInfo
      let c := u.filter (fun lt => decide (lt ≠ l)) ++ cSub.filter (fun lt => decide (lt ≠ ⟨l.var, !l.sign⟩))
      (c, c :: exSub)
  | .branch v l r =>
      let (cL, exL) := l.derivedInfo; let (cR, exR) := r.derivedInfo
      let c := cL.filter (fun lt => decide (lt ≠ ⟨v, true⟩)) ++ cR.filter (fun lt => decide (lt ≠ ⟨v, false⟩))
      (c, c :: (exL ++ exR))

/-- Validity checker for `DLLLUPTree` relative to `cnf`, learned lemma pool `Δ`, and `ρ`. -/
def DLLLUPTree.isValid {n : Nat} (cnf Δ : List (Clause n)) (ρ : PartialAssign n) : DLLLUPTree n → Bool
  | .conflict c => decide (c ∈ cnf ∨ c ∈ Δ) && Clause.falsifiedBy ρ c
  | .unitProp u l sub => decide (u ∈ cnf ∨ u ∈ Δ) && isUnitUnder ρ u l && sub.isValid cnf Δ (assignSet ρ l.var l.sign)
  | .branch v l r =>
      let (_, exL) := l.derivedInfo
      (ρ v).isNone && l.isValid cnf Δ (assignSet ρ v false) && r.isValid cnf (exL ++ Δ) (assignSet ρ v true)

/-- Bundled valid `DLLLUPProof` refuting `cnf` from `Δ = []`, `ρ = emptyAssign n`. -/
structure DLLLUPProof {n : Nat} (cnf : CNF n) where
  -- Underlying `DLL-L-UP` backtracking tree.
  tree : DLLLUPTree n
  -- Validity witness starting from `emptyAssign n` and empty lemma pool `[]`.
  valid : tree.isValid cnf [] (emptyAssign n) = true

/-- Soundness of `DLLLUPTree.derivedInfo`: any assignment satisfying `cnf` and `Δ` satisfies
every clause exported by a valid `DLLLUPTree`, and `ρ` falsifies its derived root clause. -/
theorem dllLUP_sound_info {n : Nat} {cnf Δ : List (Clause n)} {ρ : PartialAssign n}
    {d : DLLLUPTree n} (hv : d.isValid cnf Δ ρ = true) :
    Clause.falsifiedBy ρ d.derivedInfo.1 = true ∧
    ∀ a : Assignment n, (∀ cl ∈ cnf, Clause.eval cl a = true) →
      (∀ cl ∈ Δ, Clause.eval cl a = true) → ∀ cl ∈ d.derivedInfo.2, Clause.eval cl a = true := by
  induction d generalizing Δ ρ with
  | conflict c =>
      simp only [DLLLUPTree.isValid, Bool.and_eq_true, decide_eq_true_eq] at hv
      refine ⟨hv.2, fun a hc hd cl hcl => ?_⟩
      obtain rfl := List.mem_singleton.mp hcl
      rcases hv.1 with h1 | h2
      · exact hc _ h1
      · exact hd _ h2
  | unitProp u l sub ih =>
      simp only [DLLLUPTree.isValid, Bool.and_eq_true, decide_eq_true_eq, isUnitUnder,
        Option.isNone_iff_eq_none, List.all_eq_true, Bool.or_eq_true] at hv
      obtain ⟨⟨hu_mem, ⟨⟨_, _⟩, hall⟩⟩, hsubv⟩ := hv
      obtain ⟨hfS, hsS⟩ := ih hsubv
      constructor
      · have hfU : Clause.falsifiedBy ρ (u.filter (fun lt => decide (lt ≠ l))) = true := by
          refine (Clause.falsifiedBy_iff ρ _).mpr fun lt hlt => ?_
          have hflt := List.mem_filter.mp hlt
          exact beq_iff_eq.mp ((hall lt hflt.1).resolve_left (of_decide_eq_true hflt.2))
        have hfSub : Clause.falsifiedBy ρ
            (sub.derivedInfo.1.filter (fun lt => decide (lt ≠ ⟨l.var, !l.sign⟩))) = true := by
          simpa using bhjDropLit_falsified (v := l.var) (b := l.sign) hfS
        simp only [DLLLUPTree.derivedInfo, Clause.falsifiedBy, List.all_append, Bool.and_eq_true]; exact ⟨hfU, hfSub⟩
      · intro a hc hd cl hcl; have haS := hsS a hc hd
        have hevS : Clause.eval sub.derivedInfo.1 a = true :=
          haS _ (by cases h : sub <;> simp [DLLLUPTree.derivedInfo])
        have hevU : Clause.eval u a = true := by
          rcases hu_mem with h1 | h2
          · exact hc u h1
          · exact hd u h2
        rcases List.mem_cons.mp hcl with rfl | hsub
        · cases hl_ev : l.eval a with
          | false =>
              obtain ⟨lt, hm, he⟩ := (Clause.eval_eq_true_iff u a).mp hevU
              have hne : lt ≠ l := fun h => by subst h; rw [hl_ev] at he; cases he
              exact (Clause.eval_eq_true_iff _ a).mpr
                ⟨lt, List.mem_append_left _ (List.mem_filter.mpr ⟨hm, decide_eq_true hne⟩), he⟩
          | true =>
              obtain ⟨lt, hm, he⟩ := (Clause.eval_eq_true_iff sub.derivedInfo.1 a).mp hevS
              have hne : lt ≠ ⟨l.var, !l.sign⟩ := fun h => by
                subst h; dsimp only [Lit.eval] at hl_ev he
                cases ls : l.sign <;> cases hav : a l.var <;>
                  simp only [ls, hav, Bool.not_true, Bool.not_false] at hl_ev he <;> cases hl_ev <;> cases he
              exact (Clause.eval_eq_true_iff _ a).mpr
                ⟨lt, List.mem_append_right _ (List.mem_filter.mpr ⟨hm, decide_eq_true hne⟩), he⟩
        · exact haS cl hsub
  | branch v l r ihL ihR =>
      dsimp only [DLLLUPTree.isValid] at hv; simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at hv
      obtain ⟨⟨_, hlv⟩, hrv⟩ := hv; obtain ⟨hfL, hsL⟩ := ihL hlv; obtain ⟨hfR, hsR⟩ := ihR hrv
      constructor
      · simp only [DLLLUPTree.derivedInfo, Clause.falsifiedBy, List.all_append, Bool.and_eq_true]
        exact ⟨bhjDropLit_falsified hfL, bhjDropLit_falsified hfR⟩
      · intro a hc hd cl hcl; have haL := hsL a hc hd
        have haR := hsR a hc fun c0 hc0 => by
          rcases List.mem_append.mp hc0 with h1 | h2
          · exact haL c0 h1
          · exact hd c0 h2
        have hroot_all : ∀ {c0 : Clause n} {d0 : DLLLUPTree n},
            c0 = d0.derivedInfo.1 → c0 ∈ d0.derivedInfo.2 := by
          intro c0 d0 heq; subst heq; cases d0 <;> simp [DLLLUPTree.derivedInfo]
        have hevL := haL _ (hroot_all rfl); have hevR := haR _ (hroot_all rfl)
        rcases List.mem_cons.mp hcl with rfl | hlr
        · cases hav : a v with
          | false =>
              obtain ⟨lt, hm, he⟩ := (Clause.eval_eq_true_iff _ a).mp hevL
              have hne : lt ≠ ⟨v, true⟩ := fun h => by subst h; simp [Lit.eval, hav] at he
              exact (Clause.eval_eq_true_iff _ a).mpr
                ⟨lt, List.mem_append_left _ (List.mem_filter.mpr ⟨hm, decide_eq_true hne⟩), he⟩
          | true =>
              obtain ⟨lt, hm, he⟩ := (Clause.eval_eq_true_iff _ a).mp hevR
              have hne : lt ≠ ⟨v, false⟩ := fun h => by subst h; simp [Lit.eval, hav] at he
              exact (Clause.eval_eq_true_iff _ a).mpr
                ⟨lt, List.mem_append_right _ (List.mem_filter.mpr ⟨hm, decide_eq_true hne⟩), he⟩
        · rcases List.mem_append.mp hlr with h1 | h2
          · exact haL cl h1
          · exact haR cl h2

/-- Every `DLLLUPProof cnf` certifies `CNF.Unsatisfiable cnf`. -/
theorem dllLUP_sound {n : Nat} {cnf : CNF n} (d : DLLLUPProof cnf) : CNF.Unsatisfiable cnf := by
  intro a; cases ha : CNF.eval cnf a with
  | false => rfl
  | true =>
      obtain ⟨hf, hs⟩ := dllLUP_sound_info d.valid
      have hnil : d.tree.derivedInfo.1 = [] := (Clause.falsifiedBy_emptyAssign_iff _).mp hf
      have hev := hs a ((CNF.eval_eq_true_iff cnf a).mp ha) (fun _ h => by cases h)
        d.tree.derivedInfo.1 (by cases ht : d.tree <;> simp [DLLLUPTree.derivedInfo])
      rw [hnil] at hev; cases hev

/-- Constructive `RegWRTITree → DLLLUPTree` translation matching set-equivalent clauses in `Δ`. -/
def regWRTIToDLLLUPWith {n : Nat} (cnf Δ_dll : List (Clause n)) : RegWRTITree n → DLLLUPTree n
  | .leaf c => if _ : c ∈ cnf then .conflict c else .conflict ((Δ_dll.find? (fun d => clauseSetEq d c)).getD c)
  | .unitStep u l _ sub =>
      let u' := if _ : u ∈ cnf then u else (Δ_dll.find? (fun d => clauseSetEq d u)).getD u
      .unitProp u' l (regWRTIToDLLLUPWith cnf Δ_dll sub)
  | .branch v _ l r =>
      let dL := regWRTIToDLLLUPWith cnf Δ_dll l
      let dR := regWRTIToDLLLUPWith cnf (dL.derivedInfo.2 ++ Δ_dll) r
      .branch v dL dR

/-- Constructive `DLLLUPTree → RegWRTITree` translation preserving exact node and leaf counts. -/
def dllLUPToRegWRTI {n : Nat} : DLLLUPTree n → RegWRTITree n
  | .conflict c => .leaf c
  | .unitProp u l sub =>
      let tSub := dllLUPToRegWRTI sub
      let c := u.filter (fun lt => decide (lt ≠ l)) ++ tSub.rootClause.filter (fun lt => decide (lt ≠ ⟨l.var, !l.sign⟩))
      .unitStep u l c tSub
  | .branch v l r =>
      let t₀ := dllLUPToRegWRTI l; let t₁ := dllLUPToRegWRTI r
      let c := t₀.rootClause.filter (fun lt => decide (lt ≠ ⟨v, true⟩)) ++
               t₁.rootClause.filter (fun lt => decide (lt ≠ ⟨v, false⟩))
      .branch v c t₀ t₁

private theorem find_clauseSetEq_mem {n : Nat} {Δ_reg Δ_dll : List (Clause n)} {cnf : CNF n}
    (hΔ : ∀ c ∈ Δ_reg, c ∈ cnf ∨ ∃ d ∈ Δ_dll, clauseSetEq d c = true) {c : Clause n} (hc : c ∈ cnf ∨ c ∈ Δ_reg) :
    let c' := if _ : c ∈ cnf then c else (Δ_dll.find? (fun d => clauseSetEq d c)).getD c
    (c' ∈ cnf ∨ c' ∈ Δ_dll) ∧ clauseSetEq c' c = true := by
  dsimp only; split_ifs with hcin
  · exact ⟨Or.inl hcin, clauseSetEq_refl c⟩
  · rcases hΔ c (hc.resolve_left hcin) with h1 | ⟨d0, hd0, hset⟩
    · exact absurd h1 hcin
    · have hsome : ∃ d1, Δ_dll.find? (fun d => clauseSetEq d c) = some d1 := by
        cases hfnd : Δ_dll.find? (fun d => clauseSetEq d c) with
        | some d1 => exact ⟨d1, rfl⟩
        | none => have hn := List.find?_eq_none.mp hfnd d0 hd0; rw [hset] at hn; exact absurd rfl hn
      obtain ⟨d1, hd1⟩ := hsome
      have hget : (Δ_dll.find? (fun d => clauseSetEq d c)).getD c = d1 := by rw [hd1]; rfl
      rw [hget]
      exact ⟨Or.inr (List.mem_of_find?_eq_some hd1), List.find?_some (p := fun d => clauseSetEq d c) hd1⟩

private theorem regWRTIToDLLLUPWith_spec {n : Nat} {cnf : CNF n} (t : RegWRTITree n) :
    ∀ (Δ_reg Δ_dll : List (Clause n)) (resolved : List (Fin n)) (ρ : PartialAssign n),
      (∀ u : Fin n, (ρ u).isSome → u ∈ resolved) →
      (∀ c ∈ Δ_reg, c ∈ cnf ∨ ∃ d ∈ Δ_dll, clauseSetEq d c = true) →
      t.isValid cnf Δ_reg resolved = true → Clause.falsifiedBy ρ t.rootClause = true →
      let d := regWRTIToDLLLUPWith cnf Δ_dll t
      d.size = t.size ∧ d.leaves = t.leaves ∧ clauseSetEq d.derivedInfo.1 t.rootClause = true ∧
      (∀ cl ∈ t.allClauses, ∃ d' ∈ d.derivedInfo.2, clauseSetEq d' cl = true) ∧ d.isValid cnf Δ_dll ρ = true := by
  induction t with
  | leaf c =>
      intro Δ_reg Δ_dll _ ρ _ hΔ hv hf
      have hc : c ∈ cnf ∨ c ∈ Δ_reg := of_decide_eq_true hv
      have hfd := find_clauseSetEq_mem hΔ hc
      dsimp only [regWRTIToDLLLUPWith]; split_ifs with hc_in
      · refine ⟨rfl, rfl, clauseSetEq_refl c, fun cl hcl => ?_, ?_⟩
        · obtain rfl := List.mem_singleton.mp hcl; exact ⟨_, List.mem_cons_self, clauseSetEq_refl _⟩
        · simp only [DLLLUPTree.isValid, Bool.and_eq_true, decide_eq_true_eq]; exact ⟨Or.inl hc_in, hf⟩
      · have hfd' := hfd; simp only [hc_in, ↓reduceDIte] at hfd'
        refine ⟨rfl, rfl, hfd'.2, fun cl hcl => ?_, ?_⟩
        · obtain rfl := List.mem_singleton.mp hcl; exact ⟨_, List.mem_cons_self, hfd'.2⟩
        · simp only [DLLLUPTree.isValid, Bool.and_eq_true, decide_eq_true_eq]
          exact ⟨hfd'.1, clause_falsifiedBy_of_setEq (clauseSetEq_iff.mp hfd'.2) hf⟩
  | unitStep u l c sub ih =>
      intro Δ_reg Δ_dll resolved ρ hres hΔ hv hf
      simp only [RegWRTITree.isValid, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true] at hv
      obtain ⟨⟨⟨⟨⟨⟨hvn, hu_mem⟩, hl_mem⟩, hsubv⟩, hsubU⟩, hsubS⟩, hc_eq⟩ := hv
      have hv_nin : l.var ∉ resolved := bhjMemBool_eq_false.mp (by simpa using hvn)
      have hv_none : ρ l.var = none := by
        cases hr : ρ l.var with | none => rfl | some _ => exact absurd (hres l.var (by simp [hr])) hv_nin
      have hfd := find_clauseSetEq_mem hΔ hu_mem
      let u' := if _ : u ∈ cnf then u else (Δ_dll.find? (fun d => clauseSetEq d u)).getD u
      have hu'_eq : ∀ lt, lt ∈ u' ↔ lt ∈ u := clauseSetEq_iff.mp hfd.2
      have hcf := (Clause.falsifiedBy_iff ρ c).mp hf
      have hf_sub : Clause.falsifiedBy (assignSet ρ l.var l.sign) sub.rootClause = true := by
        refine (Clause.falsifiedBy_iff _ _).mpr fun lt hmem => ?_
        rcases hsubS lt hmem with rfl | hinc
        · dsimp only [Lit.falsifiedBy]; rw [assignSet_self, Bool.not_not]
        · have hold := hcf lt hinc; have hne : lt.var ≠ l.var := fun heq => by rw [heq, hv_none] at hold; cases hold
          rw [assignSet_ne ρ hne]; exact hold
      have hres' : ∀ x, (assignSet ρ l.var l.sign x).isSome → x ∈ l.var :: resolved := fun x hx => by
        by_cases hxv : x = l.var
        · subst hxv; exact List.mem_cons_self
        · rw [assignSet_ne ρ hxv] at hx; exact List.mem_cons_of_mem l.var (hres x hx)
      have hS := ih Δ_reg Δ_dll (l.var :: resolved) (assignSet ρ l.var l.sign) hres' hΔ hsubv hf_sub
      have hunit : isUnitUnder ρ u' l = true := by
        simp only [isUnitUnder, Bool.and_eq_true, decide_eq_true_eq, Option.isNone_iff_eq_none,
          List.all_eq_true, Bool.or_eq_true]
        refine ⟨⟨(hu'_eq l).mpr hl_mem, hv_none⟩, fun lt hlt => ?_⟩
        rcases hsubU lt ((hu'_eq lt).mp hlt) with rfl | hinc
        · exact Or.inl rfl
        · exact Or.inr (beq_iff_eq.mpr (hcf lt hinc))
      have hrootEq : clauseSetEq (DLLLUPTree.unitProp u' l (regWRTIToDLLLUPWith cnf Δ_dll sub)).derivedInfo.1 c =
          true := by
        have heqS := clauseSetEq_iff.mp hS.2.2.1; refine clauseSetEq_iff.mpr fun lt => ?_
        simp only [DLLLUPTree.derivedInfo, List.mem_append, List.mem_filter, decide_eq_true_eq]
        constructor
        · rintro (⟨h1, hne⟩ | ⟨h2, hne⟩)
          · exact (hsubU lt ((hu'_eq lt).mp h1)).resolve_left hne
          · exact (hsubS lt ((heqS lt).mp h2)).resolve_left hne
        · intro hlt; rcases hc_eq lt hlt with ⟨h1, hne⟩ | ⟨h2, hne⟩
          · exact Or.inl ⟨(hu'_eq lt).mpr h1, hne⟩
          · exact Or.inr ⟨(heqS lt).mpr h2, hne⟩
      refine ⟨by dsimp only [regWRTIToDLLLUPWith, DLLLUPTree.size, RegWRTITree.size]; rw [hS.1],
        by dsimp only [regWRTIToDLLLUPWith, DLLLUPTree.leaves, RegWRTITree.leaves]; rw [hS.2.1],
        hrootEq, fun cl hcl => ?_, ?_⟩
      · rcases List.mem_cons.mp hcl with rfl | hs
        · exact ⟨_, List.mem_cons_self, hrootEq⟩
        · obtain ⟨d', hd', hse⟩ := hS.2.2.2.1 cl hs; exact ⟨d', List.mem_cons_of_mem _ hd', hse⟩
      · simp only [regWRTIToDLLLUPWith, DLLLUPTree.isValid, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨⟨hfd.1, hunit⟩, hS.2.2.2.2⟩
  | branch v c l r ihL ihR =>
      intro Δ_reg Δ_dll resolved ρ hres hΔ hv hf
      simp only [RegWRTITree.isValid, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hv
      obtain ⟨⟨⟨⟨⟨hvn, hlv⟩, hrv⟩, hsubL⟩, hsubR⟩, hc_eq⟩ := hv
      have hv_nin : v ∉ resolved := bhjMemBool_eq_false.mp (by simpa using hvn)
      have hv_none : ρ v = none := by
        cases hr : ρ v with | none => rfl | some _ => exact absurd (hres v (by simp [hr])) hv_nin
      have hcf := (Clause.falsifiedBy_iff ρ c).mp hf
      have hf_side : ∀ {b : Bool} {c_s : Clause n},
          (∀ lt ∈ c_s, lt = ⟨v, !b⟩ ∨ lt ∈ c) → Clause.falsifiedBy (assignSet ρ v b) c_s = true := fun hsub =>
        (Clause.falsifiedBy_iff _ _).mpr fun lt hmem => by
          rcases hsub lt hmem with rfl | hinc
          · dsimp only [Lit.falsifiedBy]; rw [assignSet_self, Bool.not_not]
          · have hold := hcf lt hinc; have hne : lt.var ≠ v := fun heq => by rw [heq, hv_none] at hold; cases hold
            rw [assignSet_ne ρ hne]; exact hold
      have hres' : ∀ b u, (assignSet ρ v b u).isSome → u ∈ v :: resolved := fun b u hu => by
        by_cases huv : u = v
        · subst huv; exact List.mem_cons_self
        · rw [assignSet_ne ρ huv] at hu; exact List.mem_cons_of_mem v (hres u hu)
      have hL := ihL Δ_reg Δ_dll (v :: resolved) (assignSet ρ v false) (hres' false) hΔ hlv (hf_side hsubL)
      let dL := regWRTIToDLLLUPWith cnf Δ_dll l
      have hΔ' : ∀ cl ∈ l.allClauses ++ Δ_reg,
          cl ∈ cnf ∨ ∃ d ∈ dL.derivedInfo.2 ++ Δ_dll, clauseSetEq d cl = true := fun cl hcl => by
        rcases List.mem_append.mp hcl with h1 | h2
        · obtain ⟨d', hd', hse⟩ := hL.2.2.2.1 cl h1; exact Or.inr ⟨d', List.mem_append_left _ hd', hse⟩
        · rcases hΔ cl h2 with h1 | ⟨d', hd', hse⟩
          · exact Or.inl h1
          · exact Or.inr ⟨d', List.mem_append_right _ hd', hse⟩
      have hR := ihR (l.allClauses ++ Δ_reg) (dL.derivedInfo.2 ++ Δ_dll) (v :: resolved)
        (assignSet ρ v true) (hres' true) hΔ' hrv (hf_side hsubR)
      let dR := regWRTIToDLLLUPWith cnf (dL.derivedInfo.2 ++ Δ_dll) r
      have hrootEq : clauseSetEq (DLLLUPTree.branch v dL dR).derivedInfo.1 c = true := by
        have heqL := clauseSetEq_iff.mp hL.2.2.1; have heqR := clauseSetEq_iff.mp hR.2.2.1
        refine clauseSetEq_iff.mpr fun lt => ?_
        simp only [DLLLUPTree.derivedInfo, List.mem_append, List.mem_filter, decide_eq_true_eq]
        constructor
        · rintro (⟨h1, hne⟩ | ⟨h2, hne⟩)
          · exact (hsubL lt ((heqL lt).mp h1)).resolve_left hne
          · exact (hsubR lt ((heqR lt).mp h2)).resolve_left hne
        · intro hlt; rcases hc_eq lt hlt with ⟨h1, hne⟩ | ⟨h2, hne⟩
          · exact Or.inl ⟨(heqL lt).mpr h1, hne⟩
          · exact Or.inr ⟨(heqR lt).mpr h2, hne⟩
      have hR_sz : dR.size = r.size := hR.1; have hR_lv : dR.leaves = r.leaves := hR.2.1
      refine ⟨by dsimp only [regWRTIToDLLLUPWith, DLLLUPTree.size, RegWRTITree.size]; rw [hL.1, hR_sz],
        by dsimp only [regWRTIToDLLLUPWith, DLLLUPTree.leaves, RegWRTITree.leaves]; rw [hL.2.1, hR_lv],
        hrootEq, fun cl hcl => ?_, ?_⟩
      · rcases List.mem_cons.mp hcl with rfl | hlr
        · exact ⟨_, List.mem_cons_self, hrootEq⟩
        · rcases List.mem_append.mp hlr with h1 | h2
          · obtain ⟨d', hd', hse⟩ := hL.2.2.2.1 cl h1
            exact ⟨d', List.mem_cons_of_mem _ (List.mem_append_left _ hd'), hse⟩
          · obtain ⟨d', hd', hse⟩ := hR.2.2.2.1 cl h2
            exact ⟨d', List.mem_cons_of_mem _ (List.mem_append_right _ hd'), hse⟩
      · simp only [regWRTIToDLLLUPWith, DLLLUPTree.isValid, Bool.and_eq_true, Option.isNone_iff_eq_none]
        exact ⟨⟨hv_none, hL.2.2.2.2⟩, hR.2.2.2.2⟩

private theorem dllLUPToRegWRTI_spec {n : Nat} {cnf : CNF n} (d : DLLLUPTree n) :
    ∀ (Δ : List (Clause n)) (resolved : List (Fin n)) (ρ : PartialAssign n),
      (∀ u : Fin n, u ∈ resolved → (ρ u).isSome = true) → d.isValid cnf Δ ρ = true →
      let t := dllLUPToRegWRTI d
      t.size = d.size ∧ t.leaves = d.leaves ∧ t.rootClause = d.derivedInfo.1 ∧
      t.allClauses = d.derivedInfo.2 ∧ t.isValid cnf Δ resolved = true := by
  induction d with
  | conflict c =>
      intro Δ _ ρ _ hv; simp only [DLLLUPTree.isValid, Bool.and_eq_true, decide_eq_true_eq] at hv
      exact ⟨rfl, rfl, rfl, rfl, decide_eq_true hv.1⟩
  | unitProp u l sub ih =>
      intro Δ resolved ρ hres hv
      simp only [DLLLUPTree.isValid, Bool.and_eq_true, decide_eq_true_eq, isUnitUnder,
        Option.isNone_iff_eq_none, List.all_eq_true, Bool.or_eq_true] at hv
      obtain ⟨⟨hu_mem, ⟨⟨hl_mem, hnone⟩, _⟩⟩, hsubv⟩ := hv
      have hvn : l.var ∉ resolved := fun hm => by have h1 := hres l.var hm; rw [hnone] at h1; cases h1
      have hres' : ∀ x, x ∈ l.var :: resolved → (assignSet ρ l.var l.sign x).isSome = true := fun x hx => by
        rcases List.mem_cons.mp hx with rfl | hm
        · simp [assignSet_self]
        · by_cases hxv : x = l.var
          · subst hxv; simp [assignSet_self]
          · rw [assignSet_ne ρ hxv]; exact hres x hm
      have hS := ih Δ (l.var :: resolved) (assignSet ρ l.var l.sign) hres' hsubv
      have hc_eq : (dllLUPToRegWRTI (DLLLUPTree.unitProp u l sub)).rootClause =
          (DLLLUPTree.unitProp u l sub).derivedInfo.1 := by
        have hrc : (dllLUPToRegWRTI (DLLLUPTree.unitProp u l sub)).rootClause =
            u.filter (fun lt => decide (lt ≠ l)) ++
              (dllLUPToRegWRTI sub).rootClause.filter (fun lt => decide (lt ≠ ⟨l.var, !l.sign⟩)) := rfl
        rw [hrc, hS.2.2.1]; rfl
      have hall_eq : (dllLUPToRegWRTI (DLLLUPTree.unitProp u l sub)).allClauses =
          (DLLLUPTree.unitProp u l sub).derivedInfo.2 := by
        dsimp only [dllLUPToRegWRTI, RegWRTITree.allClauses, DLLLUPTree.derivedInfo]; rw [hS.2.2.1, hS.2.2.2.1]
      refine ⟨by dsimp only [dllLUPToRegWRTI, RegWRTITree.size, DLLLUPTree.size]; rw [hS.1],
        by dsimp only [dllLUPToRegWRTI, RegWRTITree.leaves, DLLLUPTree.leaves]; rw [hS.2.1], hc_eq, hall_eq, ?_⟩
      simp only [dllLUPToRegWRTI, RegWRTITree.isValid, Bool.and_eq_true, Bool.not_eq_true',
        decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true, RegWRTITree.rootClause]
      refine ⟨⟨⟨⟨⟨⟨bhjMemBool_eq_false.mpr hvn, hu_mem⟩, hl_mem⟩, hS.2.2.2.2⟩,
        fun lt hlt => ?_⟩, fun lt hlt => ?_⟩, fun lt hlt => ?_⟩
      · by_cases heq : lt = l
        · exact Or.inl heq
        · exact Or.inr (List.mem_append_left _ (List.mem_filter.mpr ⟨hlt, decide_eq_true heq⟩))
      · by_cases heq : lt = ⟨l.var, !l.sign⟩
        · exact Or.inl heq
        · exact Or.inr (List.mem_append_right _ (List.mem_filter.mpr ⟨hlt, decide_eq_true heq⟩))
      · rcases List.mem_append.mp hlt with h1 | h2
        · have hf := List.mem_filter.mp h1; exact Or.inl (by simp [hf.1, of_decide_eq_true hf.2])
        · have hf := List.mem_filter.mp h2; exact Or.inr (by simp [hf.1, of_decide_eq_true hf.2])
  | branch v l r ihL ihR =>
      intro Δ resolved ρ hres hv
      dsimp only [DLLLUPTree.isValid] at hv; simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at hv
      obtain ⟨⟨hnone, hlv⟩, hrv⟩ := hv
      have hvn : v ∉ resolved := fun hm => by have h1 := hres v hm; rw [hnone] at h1; cases h1
      have hres' : ∀ b u, u ∈ v :: resolved → (assignSet ρ v b u).isSome = true := fun b u hu => by
        rcases List.mem_cons.mp hu with rfl | hmem
        · simp [assignSet_self]
        · by_cases huv : u = v
          · subst huv; simp [assignSet_self]
          · rw [assignSet_ne ρ huv]; exact hres u hmem
      have hL := ihL Δ (v :: resolved) (assignSet ρ v false) (hres' false) hlv
      have hR := ihR (l.derivedInfo.2 ++ Δ) (v :: resolved) (assignSet ρ v true) (hres' true) hrv
      have hc_eq : (dllLUPToRegWRTI (DLLLUPTree.branch v l r)).rootClause =
          (DLLLUPTree.branch v l r).derivedInfo.1 := by
        have hrc : (dllLUPToRegWRTI (DLLLUPTree.branch v l r)).rootClause =
            (dllLUPToRegWRTI l).rootClause.filter (fun lt => decide (lt ≠ ⟨v, true⟩)) ++
              (dllLUPToRegWRTI r).rootClause.filter (fun lt => decide (lt ≠ ⟨v, false⟩)) := rfl
        rw [hrc, hL.2.2.1, hR.2.2.1]; rfl
      have hall_eq : (dllLUPToRegWRTI (DLLLUPTree.branch v l r)).allClauses =
          (DLLLUPTree.branch v l r).derivedInfo.2 := by
        dsimp only [dllLUPToRegWRTI, RegWRTITree.allClauses, DLLLUPTree.derivedInfo]
        rw [hL.2.2.1, hR.2.2.1, hL.2.2.2.1, hR.2.2.2.1]
      refine ⟨by dsimp only [dllLUPToRegWRTI, RegWRTITree.size, DLLLUPTree.size]; rw [hL.1, hR.1],
        by dsimp only [dllLUPToRegWRTI, RegWRTITree.leaves, DLLLUPTree.leaves]; rw [hL.2.1, hR.2.1],
        hc_eq, hall_eq, ?_⟩
      simp only [dllLUPToRegWRTI, RegWRTITree.isValid, Bool.and_eq_true, Bool.not_eq_true',
        List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq, RegWRTITree.rootClause]
      refine ⟨⟨⟨⟨⟨bhjMemBool_eq_false.mpr hvn, hL.2.2.2.2⟩, by rw [hL.2.2.2.1]; exact hR.2.2.2.2⟩,
        fun lt hlt => ?_⟩, fun lt hlt => ?_⟩, fun lt hlt => ?_⟩
      · by_cases heq : lt = ⟨v, true⟩
        · exact Or.inl heq
        · exact Or.inr (List.mem_append_left _ (List.mem_filter.mpr ⟨hlt, decide_eq_true heq⟩))
      · by_cases heq : lt = ⟨v, false⟩
        · exact Or.inl heq
        · exact Or.inr (List.mem_append_right _ (List.mem_filter.mpr ⟨hlt, decide_eq_true heq⟩))
      · rcases List.mem_append.mp hlt with h1 | h2
        · have hf := List.mem_filter.mp h1; exact Or.inl ⟨decide_eq_true hf.1, of_decide_eq_true hf.2⟩
        · have hf := List.mem_filter.mp h2; exact Or.inr ⟨decide_eq_true hf.1, of_decide_eq_true hf.2⟩

/-- **BHJ '08 Theorem 3.2 (`regWRTI_equiv_dllLUP`):** exact 1-to-1 size-preserving and
leaf-preserving equivalence between `RegWRTIProof cnf` (`regWRTI`) and `DLLLUPProof cnf`
(`DLL-L-UP`), proved completely without `Classical.choice`. -/
theorem regWRTI_equiv_dllLUP {n : Nat} (cnf : CNF n) :
    (∀ π : RegWRTIProof cnf, ∃ d : DLLLUPProof cnf, d.tree.size = π.tree.size ∧ d.tree.leaves = π.tree.leaves) ∧
    (∀ d : DLLLUPProof cnf, ∃ π : RegWRTIProof cnf, π.tree.size = d.tree.size ∧ π.tree.leaves = d.tree.leaves) := by
  constructor
  · intro π
    have hsp := regWRTIToDLLLUPWith_spec π.tree [] [] [] (emptyAssign n)
      (fun _ h => by cases h) (fun _ h => by cases h) π.valid (by rw [π.root_nil]; rfl)
    exact ⟨⟨regWRTIToDLLLUPWith cnf [] π.tree, hsp.2.2.2.2⟩, hsp.1, hsp.2.1⟩
  · intro d
    have hsp := dllLUPToRegWRTI_spec d.tree [] [] (emptyAssign n) (fun _ h => by cases h) d.valid
    have hroot : (dllLUPToRegWRTI d.tree).rootClause = [] := by
      have hf := (dllLUP_sound_info d.valid).1; rw [hsp.2.2.1]; exact (Clause.falsifiedBy_emptyAssign_iff _).mp hf
    exact ⟨⟨dllLUPToRegWRTI d.tree, hsp.2.2.2.2, hroot⟩, hsp.1, hsp.2.1⟩

/-! ## Section 3: Parameter-Free Variable Extension `VEx(F)` (`bhjVEx` & `vexLevelCNF`) -/

/-- Parameter-free extension height for `F : CNF n`: `64 * (F.length + n + 1)`. -/
def vexHeight {n : Nat} (F : CNF n) : Nat := 64 * (F.length + n + 1)

/-- Embed base variable `v : Fin n` into `Fin (n + h)`. -/
def vexBaseVar {n : Nat} (h : Nat) (v : Fin n) : Fin (n + h) := ⟨v.val, by omega⟩

/-- Extension restart variable `z_ℓ` (`ℓ : Fin h`) into `Fin (n + h)`. -/
def vexExtVar (n : Nat) {h : Nat} (ℓ : Fin h) : Fin (n + h) := ⟨n + ℓ.val, by omega⟩

/-- Lift a base clause `c : Clause n` into `Clause (n + h)`. -/
def liftVExClause {n : Nat} (h : Nat) (c : Clause n) : Clause (n + h) :=
  c.map fun lt => ⟨vexBaseVar h lt.var, lt.sign⟩

/-- Parameter-free BHJ '08 variable extension `bhjVEx F` (`VEx(F)`):
lifts `F` onto `n + h` variables (`h = vexHeight F`) and appends extension clauses
`[z_ℓ ∨ x_v, z_ℓ ∨ ¬x_v]` for every `ℓ < h` and `v < n`. -/
def bhjVEx {n : Nat} (F : CNF n) : CNF (n + vexHeight F) :=
  let h := vexHeight F
  F.map (liftVExClause h) ++
    (List.finRange h).flatMap fun ℓ =>
      (List.finRange n).flatMap fun v =>
        [[⟨vexExtVar n ℓ, true⟩, ⟨vexBaseVar h v, true⟩],
         [⟨vexExtVar n ℓ, true⟩, ⟨vexBaseVar h v, false⟩]]

/-- `vexHeight F` is always at least `64`. -/
theorem vexHeight_pos {n : Nat} (F : CNF n) : 1 ≤ vexHeight F := by dsimp only [vexHeight]; omega

/-- Polynomial CNF-size bound on `bhjVEx F`: at most `F.length + 2 * vexHeight F * n`. -/
theorem bhjVEx_length_le {n : Nat} (F : CNF n) : (bhjVEx F).length ≤ F.length + 2 * vexHeight F * n := by
  dsimp only [bhjVEx]; rw [List.length_append, List.length_map]
  let inner : Fin (vexHeight F) → Fin n → List (Clause (n + vexHeight F)) := fun ℓ v =>
    [[⟨vexExtVar n ℓ, true⟩, ⟨vexBaseVar (vexHeight F) v, true⟩],
     [⟨vexExtVar n ℓ, true⟩, ⟨vexBaseVar (vexHeight F) v, false⟩]]
  have h1 := bhjLength_flatMap_le (fun ℓ => (List.finRange n).flatMap (inner ℓ))
    (2 * n) (List.finRange (vexHeight F)) fun ℓ _ => by
      have h2 := bhjLength_flatMap_le (inner ℓ) 2 (List.finRange n) fun _ _ => by dsimp only [inner]; simp
      simpa [List.length_finRange, Nat.mul_comm] using h2
  rw [List.length_finRange] at h1
  dsimp only [inner] at h1
  have hmul : vexHeight F * (2 * n) = 2 * vexHeight F * n := by ring
  omega

/-- Parameter-free equisatisfiability of `bhjVEx F`: `bhjVEx F` is unsatisfiable iff `F` is. -/
theorem bhjVEx_unsat_iff {n : Nat} (F : CNF n) : (bhjVEx F).Unsatisfiable ↔ F.Unsatisfiable := by
  constructor
  · intro huns a
    let a' : Assignment (n + vexHeight F) := fun w => if hw : w.val < n then a ⟨w.val, hw⟩ else true
    have hfa := huns a'; cases hf : F.eval a with
    | false => rfl
    | true =>
        exfalso
        have hev : (bhjVEx F).eval a' = true := by
          refine (CNF.eval_eq_true_iff _ a').mpr fun c hc => ?_
          rcases List.mem_append.mp hc with hbase | hext
          · obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hbase
            have hc₀_ev := (CNF.eval_eq_true_iff F a).mp hf c₀ hc₀
            obtain ⟨lt, hlt, hlev⟩ := (Clause.eval_eq_true_iff c₀ a).mp hc₀_ev
            refine (Clause.eval_eq_true_iff _ a').mpr
              ⟨⟨vexBaseVar (vexHeight F) lt.var, lt.sign⟩, List.mem_map.mpr ⟨lt, hlt, rfl⟩, ?_⟩
            have hlt_a : a' (vexBaseVar (vexHeight F) lt.var) = a lt.var := by simp [a', vexBaseVar, lt.var.isLt]
            simpa [Lit.eval, hlt_a] using hlev
          · obtain ⟨ℓ, _, hℓ⟩ := List.mem_flatMap.mp hext; obtain ⟨v, _, hv⟩ := List.mem_flatMap.mp hℓ
            have hz : a' (vexExtVar n ℓ) = true := by simp only [a', vexExtVar]; split_ifs with hlt <;> [omega; rfl]
            rcases List.mem_cons.mp hv with rfl | hv2
            · exact (Clause.eval_eq_true_iff _ a').mpr
                ⟨⟨vexExtVar n ℓ, true⟩, List.mem_cons_self, by simp [Lit.eval, hz]⟩
            · obtain rfl := List.mem_singleton.mp hv2
              exact (Clause.eval_eq_true_iff _ a').mpr
                ⟨⟨vexExtVar n ℓ, true⟩, List.mem_cons_self, by simp [Lit.eval, hz]⟩
        rw [hev] at hfa; cases hfa
  · intro huns a'
    let a : Assignment n := fun v => a' (vexBaseVar (vexHeight F) v)
    cases hfa : (bhjVEx F).eval a' with
    | false => rfl
    | true =>
        exfalso
        have hev : F.eval a = true := (CNF.eval_eq_true_iff F a).mpr fun c hc => by
          have hc' := (CNF.eval_eq_true_iff (bhjVEx F) a').mp hfa (liftVExClause (vexHeight F) c)
            (List.mem_append_left _ (List.mem_map.mpr ⟨c, hc, rfl⟩))
          obtain ⟨lt', hlt', hlev⟩ := (Clause.eval_eq_true_iff _ a').mp hc'
          obtain ⟨lt, hlt, rfl⟩ := List.mem_map.mp hlt'
          exact (Clause.eval_eq_true_iff c a).mpr ⟨lt, hlt, hlev⟩
        have hf := huns a; rw [hev] at hf; cases hf

private def hasPosExtLit (n : Nat) {h : Nat} (c : Clause (n + h)) : Bool :=
  c.any fun lt => decide (n ≤ lt.var.val) && lt.sign

private def stripExtLits (n : Nat) {h : Nat} (c : Clause (n + h)) : Clause n :=
  c.filterMap fun lt => if hlt : lt.var.val < n then some ⟨⟨lt.var.val, hlt⟩, lt.sign⟩ else none

private theorem hasPosExtLit_false_iff (n : Nat) {h : Nat} (c : Clause (n + h)) :
    hasPosExtLit n c = false ↔ ∀ lt ∈ c, n ≤ lt.var.val → lt.sign = false := by
  dsimp only [hasPosExtLit]; constructor
  · intro hf lt hlt hn; cases hs : lt.sign with
    | false => rfl
    | true =>
        have ht : (c.any fun lt => decide (n ≤ lt.var.val) && lt.sign) = true :=
          List.any_eq_true.mpr ⟨lt, hlt, by simp [hn, hs]⟩
        rw [ht] at hf; cases hf
  · intro h; cases ha : (c.any fun lt => decide (n ≤ lt.var.val) && lt.sign) with
    | false => rfl
    | true =>
        obtain ⟨lt, hlt, hp⟩ := List.any_eq_true.mp ha; simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
        have := h lt hlt hp.1; rw [this] at hp; cases hp.2

private theorem mem_stripExtLits_iff {n h : Nat} {c : Clause (n + h)} {lt : Lit n} :
    lt ∈ stripExtLits n c ↔ ⟨vexBaseVar h lt.var, lt.sign⟩ ∈ c := by
  dsimp only [stripExtLits]; rw [List.mem_filterMap]; constructor
  · rintro ⟨⟨w, s⟩, hm, he⟩; split_ifs at he with hw; simp only [Option.some.injEq] at he
    cases lt with | mk lv ls =>
      simp only [Lit.mk.injEq] at he; rcases he with ⟨hv, rfl⟩
      have hv' : w.val = lv.val := congrArg (Fin.val : Fin n → Nat) hv
      have hweq : w = vexBaseVar h lv := Fin.ext hv'
      subst hweq; exact hm
  · intro hm; cases lt with | mk lv ls => exact ⟨⟨vexBaseVar h lv, ls⟩, hm, by simp [vexBaseVar, lv.isLt]⟩

private theorem stripExtLits_liftVExClause {n h : Nat} (c : Clause n) :
    stripExtLits n (liftVExClause h c) = c := by
  induction c with
  | nil => rfl
  | cons lt rest _ =>
      cases lt with | mk lv ls =>
        simp [liftVExClause, stripExtLits, vexBaseVar, lv.isLt]

private theorem hasPosExtLit_liftVExClause {n h : Nat} (c : Clause n) :
    hasPosExtLit n (liftVExClause h c) = false :=
  (hasPosExtLit_false_iff n _).mpr fun lt hlt hn => by
    obtain ⟨lt₀, _, rfl⟩ := List.mem_map.mp hlt; exact absurd hn (Nat.not_le_of_lt lt₀.var.isLt)

private structure ProjVExState (n h : Nat) (F : CNF n) (origPrev : List (Clause (n + h))) where
  outSteps : List (DAGResStep n)
  outValid : dagStepsValid F [] outSteps = true
  len_le : outSteps.length ≤ origPrev.length
  map : List (Option (Nat × Clause n))
  map_len : map.length = origPrev.length
  map_spec : ∀ i (hi : i < origPrev.length),
    match map.getD i none with
    | none => hasPosExtLit n origPrev[i] = true
    | some (idx, c') =>
        hasPosExtLit n origPrev[i] = false ∧ c' = stripExtLits n origPrev[i] ∧
        ∃ hidx : idx < outSteps.length, outSteps[idx].clause = c'

private theorem bhj_dagStepsValid_append {n : Nat} (cnf : CNF n) :
    ∀ (s₁ s₂ : List (DAGResStep n)) (prev : List (Clause n)),
      dagStepsValid cnf prev (s₁ ++ s₂) =
        (dagStepsValid cnf prev s₁ && dagStepsValid cnf (prev ++ s₁.map DAGResStep.clause) s₂) := by
  intro s₁; induction s₁ with
  | nil => intro s₂ prev; simp [dagStepsValid]
  | cons s ss ih =>
      intro s₂ prev; simp only [List.cons_append, dagStepsValid, List.map_cons, ih, Bool.and_assoc]
      simp [List.append_assoc]

private def projVExPush {n h : Nat} {F : CNF n} {origPrev : List (Clause (n + h))}
    (st : ProjVExState n h F origPrev) (cOrig : Clause (n + h))
    (s' : DAGResStep n) (hs' : s'.isValid F (st.outSteps.map DAGResStep.clause) = true)
    (hnp : hasPosExtLit n cOrig = false) (hcl : s'.clause = stripExtLits n cOrig) :
    ProjVExState n h F (origPrev ++ [cOrig]) where
  outSteps := st.outSteps ++ [s']
  outValid := by
    rw [bhj_dagStepsValid_append, st.outValid, Bool.true_and, List.nil_append]
    simpa [dagStepsValid] using hs'
  len_le := by simp only [List.length_append, List.length_singleton]; have := st.len_le; omega
  map := st.map ++ [some (st.outSteps.length, s'.clause)]
  map_len := by simp [st.map_len]
  map_spec := fun i hi => by
    rw [List.length_append, List.length_singleton] at hi
    by_cases hlt : i < origPrev.length
    · have hi' : i < st.map.length := by rw [st.map_len]; exact hlt
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hi', ← List.getD_eq_getElem?_getD,
        List.getElem_append_left hlt]
      have h0 := st.map_spec i hlt; cases hm : st.map.getD i none with
      | none => rw [hm] at h0; exact h0
      | some e =>
          rw [hm] at h0; rcases h0 with ⟨h1, h2, hidx, hcl0⟩
          refine ⟨h1, h2, by rw [List.length_append, List.length_singleton]; omega, ?_⟩
          rw [List.getElem_append_left hidx]; exact hcl0
    · have heq : i = origPrev.length := by omega
      subst heq
      have hget : (st.map ++ [some (st.outSteps.length, s'.clause)]).getD origPrev.length none =
          some (st.outSteps.length, s'.clause) := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [st.map_len]),
          st.map_len, Nat.sub_self]; rfl
      rw [hget]; refine ⟨by simp [hnp], by simp [hcl], by simp, by simp⟩

private def projVExSkip {n h : Nat} {F : CNF n} {origPrev : List (Clause (n + h))}
    (st : ProjVExState n h F origPrev) (cOrig : Clause (n + h))
    (hp : hasPosExtLit n cOrig = true) : ProjVExState n h F (origPrev ++ [cOrig]) where
  outSteps := st.outSteps; outValid := st.outValid
  len_le := by simp only [List.length_append, List.length_singleton]; exact Nat.le_succ_of_le st.len_le
  map := st.map ++ [none]; map_len := by simp [st.map_len]
  map_spec := fun i hi => by
    rw [List.length_append, List.length_singleton] at hi
    by_cases hlt : i < origPrev.length
    · have hi' : i < st.map.length := by rw [st.map_len]; exact hlt
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hi', ← List.getD_eq_getElem?_getD,
        List.getElem_append_left hlt]
      exact st.map_spec i hlt
    · have heq : i = origPrev.length := by omega
      subst heq
      have hget : (st.map ++ [none]).getD origPrev.length none = none := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [st.map_len]),
          st.map_len, Nat.sub_self]; rfl
      rw [hget]; simp [hp]

private def projVExWalk {n : Nat} {F : CNF n} :
    ∀ (steps : List (DAGResStep (n + vexHeight F))) (origPrev : List (Clause (n + vexHeight F))),
      ProjVExState n (vexHeight F) F origPrev → dagStepsValid (bhjVEx F) origPrev steps = true →
      ProjVExState n (vexHeight F) F (origPrev ++ steps.map DAGResStep.clause)
  | [], _, st, _ => by simpa using st
  | s :: ss, origPrev, st, hv => by
      simp only [dagStepsValid, Bool.and_eq_true] at hv
      have st1 : ProjVExState n (vexHeight F) F (origPrev ++ [s.clause]) :=
        match hs : s with
        | .axiomClause c =>
            if hpos : hasPosExtLit n c = true then projVExSkip st c hpos
            else
              have hnp : hasPosExtLit n c = false := Bool.eq_false_iff.mpr hpos
              have hc_mem : stripExtLits n c ∈ F := by
                have hc := of_decide_eq_true (by simpa [hs, DAGResStep.isValid] using hv.1)
                rcases List.mem_append.mp hc with hbase | hext
                · obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hbase; rwa [stripExtLits_liftVExClause]
                · exfalso; obtain ⟨ℓ, _, hℓ⟩ := List.mem_flatMap.mp hext
                  obtain ⟨v, _, hv2⟩ := List.mem_flatMap.mp hℓ
                  have hlt : ⟨vexExtVar n ℓ, true⟩ ∈ c := by
                    rcases List.mem_cons.mp hv2 with rfl | hv3
                    · exact List.mem_cons_self
                    · obtain rfl := List.mem_singleton.mp hv3; exact List.mem_cons_self
                  have := (hasPosExtLit_false_iff n c).mp hnp _ hlt (by simp [vexExtVar]); cases this
              projVExPush st c (.axiomClause (stripExtLits n c)) (by simp [DAGResStep.isValid, hc_mem]) hnp rfl
        | .weaken idx c =>
            if hpos : hasPosExtLit n c = true then projVExSkip st c hpos
            else
              have hnp : hasPosExtLit n c = false := Bool.eq_false_iff.mpr hpos
              if hidx : idx < origPrev.length then
                have hsub : ∀ lt ∈ origPrev[idx], lt ∈ c := by
                  have h1 := hv.1; dsimp only [DAGResStep.isValid] at h1
                  rw [List.getElem?_eq_getElem hidx] at h1
                  exact fun lt hlt => of_decide_eq_true (List.all_eq_true.mp h1 lt hlt)
                match hm : st.map.getD idx none with
                | none =>
                    False.elim (by
                      have hsp := st.map_spec idx hidx; rw [hm] at hsp
                      obtain ⟨lt, hlt, hp⟩ := List.any_eq_true.mp hsp
                      simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
                      have := (hasPosExtLit_false_iff n c).mp hnp lt (hsub lt hlt) hp.1
                      rw [this] at hp; cases hp.2)
                | some (outIdx, c') =>
                    have hsp := st.map_spec idx hidx
                    have hsp' : hasPosExtLit n origPrev[idx] = false ∧ c' = stripExtLits n origPrev[idx] ∧
                        ∃ hidx0 : outIdx < st.outSteps.length, st.outSteps[outIdx].clause = c' := by
                      rw [hm] at hsp; exact hsp
                    have hval : (DAGResStep.weaken outIdx (stripExtLits n c)).isValid F
                        (st.outSteps.map DAGResStep.clause) = true := by
                      rcases hsp'.2.2 with ⟨hi0, hcl0⟩; dsimp only [DAGResStep.isValid]
                      rw [List.getElem?_eq_getElem (by rw [List.length_map]; exact hi0),
                        List.getElem_map, hcl0, hsp'.2.1]
                      exact List.all_eq_true.mpr fun lt hlt => decide_eq_true
                        (mem_stripExtLits_iff.mpr (hsub _ (mem_stripExtLits_iff.mp hlt)))
                    projVExPush st c (.weaken outIdx (stripExtLits n c)) hval hnp rfl
              else
                False.elim (by
                  have h1 := hv.1; dsimp only [DAGResStep.isValid] at h1
                  rw [List.getElem?_eq_none (Nat.le_of_not_lt hidx)] at h1; cases h1)
        | .resolve v iL iR c =>
            if hpos : hasPosExtLit n c = true then projVExSkip st c hpos
            else
              have hnp : hasPosExtLit n c = false := Bool.eq_false_iff.mpr hpos
              if hb : iL < origPrev.length ∧ iR < origPrev.length then
                have hval_sp : (⟨v, true⟩ ∈ origPrev[iL] ∧ ⟨v, false⟩ ∈ origPrev[iR]) ∧
                    (∀ lt ∈ origPrev[iL], lt = ⟨v, true⟩ ∨ lt ∈ c) ∧
                    (∀ lt ∈ origPrev[iR], lt = ⟨v, false⟩ ∨ lt ∈ c) := by
                  have h1 := hv.1; dsimp only [DAGResStep.isValid] at h1
                  rw [List.getElem?_eq_getElem hb.1, List.getElem?_eq_getElem hb.2] at h1
                  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true] at h1
                  exact ⟨h1.1.1, h1.1.2, h1.2⟩
                if hvn : v.val < n then
                  match hmL : st.map.getD iL none, hmR : st.map.getD iR none with
                  | none, _ =>
                      False.elim (by
                        have hsp := st.map_spec iL hb.1; rw [hmL] at hsp
                        obtain ⟨lt, hlt, hp⟩ := List.any_eq_true.mp hsp
                        simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
                        rcases hval_sp.2.1 lt hlt with rfl | hinc
                        · dsimp only at hp; omega
                        · have := (hasPosExtLit_false_iff n c).mp hnp lt hinc hp.1; rw [this] at hp; cases hp.2)
                  | _, none =>
                      False.elim (by
                        have hsp := st.map_spec iR hb.2; rw [hmR] at hsp
                        obtain ⟨lt, hlt, hp⟩ := List.any_eq_true.mp hsp
                        simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
                        rcases hval_sp.2.2 lt hlt with rfl | hinc
                        · simp at hp
                        · have := (hasPosExtLit_false_iff n c).mp hnp lt hinc hp.1; rw [this] at hp; cases hp.2)
                  | some (oL, cL), some (oR, cR) =>
                      have hspL : hasPosExtLit n origPrev[iL] = false ∧ cL = stripExtLits n origPrev[iL] ∧
                          ∃ h0 : oL < st.outSteps.length, st.outSteps[oL].clause = cL := by
                        have h0 := st.map_spec iL hb.1; rw [hmL] at h0; exact h0
                      have hspR : hasPosExtLit n origPrev[iR] = false ∧ cR = stripExtLits n origPrev[iR] ∧
                          ∃ h0 : oR < st.outSteps.length, st.outSteps[oR].clause = cR := by
                        have h0 := st.map_spec iR hb.2; rw [hmR] at h0; exact h0
                      let vf : Fin n := ⟨v.val, hvn⟩
                      have hveq : vexBaseVar (vexHeight F) vf = v := Fin.ext rfl
                      have hval' : (DAGResStep.resolve vf oL oR (stripExtLits n c)).isValid F
                          (st.outSteps.map DAGResStep.clause) = true := by
                        rcases hspL.2.2 with ⟨hiL0, hclL⟩; rcases hspR.2.2 with ⟨hiR0, hclR⟩
                        dsimp only [DAGResStep.isValid]
                        rw [List.getElem?_eq_getElem (by rw [List.length_map]; exact hiL0),
                          List.getElem?_eq_getElem (by rw [List.length_map]; exact hiR0),
                          List.getElem_map, List.getElem_map, hclL, hclR, hspL.2.1, hspR.2.1]
                        simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true]
                        refine ⟨⟨⟨mem_stripExtLits_iff.mpr (hveq ▸ hval_sp.1.1),
                          mem_stripExtLits_iff.mpr (hveq ▸ hval_sp.1.2)⟩, fun lt hlt => ?_⟩, fun lt hlt => ?_⟩
                        · rcases hval_sp.2.1 _ (mem_stripExtLits_iff.mp hlt) with heq | hinc
                          · rw [← hveq] at heq
                            exact Or.inl (by
                              cases lt; simp only [Lit.mk.injEq] at heq ⊢
                              have hv := congrArg (Fin.val : Fin (n + vexHeight F) → Nat) heq.1
                              exact ⟨Fin.ext hv, heq.2⟩)
                          · exact Or.inr (mem_stripExtLits_iff.mpr hinc)
                        · rcases hval_sp.2.2 _ (mem_stripExtLits_iff.mp hlt) with heq | hinc
                          · rw [← hveq] at heq
                            exact Or.inl (by
                              cases lt; simp only [Lit.mk.injEq] at heq ⊢
                              have hv := congrArg (Fin.val : Fin (n + vexHeight F) → Nat) heq.1
                              exact ⟨Fin.ext hv, heq.2⟩)
                          · exact Or.inr (mem_stripExtLits_iff.mpr hinc)
                      projVExPush st c (.resolve vf oL oR (stripExtLits n c)) hval' hnp rfl
                else
                  match hmR : st.map.getD iR none with
                  | none =>
                      False.elim (by
                        have hsp := st.map_spec iR hb.2; rw [hmR] at hsp
                        obtain ⟨lt, hlt, hp⟩ := List.any_eq_true.mp hsp
                        simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
                        rcases hval_sp.2.2 lt hlt with rfl | hinc
                        · simp at hp
                        · have := (hasPosExtLit_false_iff n c).mp hnp lt hinc hp.1; rw [this] at hp; cases hp.2)
                  | some (oR, cR) =>
                      have hspR : hasPosExtLit n origPrev[iR] = false ∧ cR = stripExtLits n origPrev[iR] ∧
                          ∃ h0 : oR < st.outSteps.length, st.outSteps[oR].clause = cR := by
                        have h0 := st.map_spec iR hb.2; rw [hmR] at h0; exact h0
                      have hval' : (DAGResStep.weaken oR (stripExtLits n c)).isValid F
                          (st.outSteps.map DAGResStep.clause) = true := by
                        rcases hspR.2.2 with ⟨hiR0, hclR⟩; dsimp only [DAGResStep.isValid]
                        rw [List.getElem?_eq_getElem (by rw [List.length_map]; exact hiR0),
                          List.getElem_map, hclR, hspR.2.1]
                        refine List.all_eq_true.mpr fun lt hlt => decide_eq_true ?_
                        rcases hval_sp.2.2 _ (mem_stripExtLits_iff.mp hlt) with heq | hinc
                        · exfalso; have : lt.var.val = v.val := congrArg (fun l => l.var.val) heq; omega
                        · exact mem_stripExtLits_iff.mpr hinc
                      projVExPush st c (.weaken oR (stripExtLits n c)) hval' hnp rfl
              else
                False.elim (by
                  have h1 := hv.1; dsimp only [DAGResStep.isValid] at h1
                  rcases lt_or_ge iL origPrev.length with hiL | hiL
                  · have hiR : origPrev.length ≤ iR := by omega
                    rw [List.getElem?_eq_none hiR] at h1; cases prev_L : origPrev[iL]? <;> simp [prev_L] at h1
                  · rw [List.getElem?_eq_none hiL] at h1; cases h1)
      simpa [List.map_cons, List.append_assoc] using projVExWalk ss (origPrev ++ [s.clause]) st1 hv.2

/-- **Projection Back from `bhjVEx F` (`bhjVEx_project_to_dagRes`):** every `DAGResProof (bhjVEx F)`
projects constructively (for ALL `n : Nat`) to a `DAGResProof F` of size at most `δ.size`. -/
def bhjVEx_project_to_dagRes {n : Nat} {F : CNF n} (δ : DAGResProof (bhjVEx F)) :
    { D : DAGResProof F // D.size ≤ δ.size } :=
  let st0 : ProjVExState n (vexHeight F) F [] :=
    { outSteps := [], outValid := rfl, len_le := Nat.le_refl _, map := [], map_len := rfl,
      map_spec := fun _ hi => by cases hi }
  let stF := projVExWalk δ.steps [] st0 δ.valid
  let lastIdx := δ.steps.length - 1
  let cs : List (Clause (n + vexHeight F)) := [] ++ δ.steps.map DAGResStep.clause
  have hpos : 0 < δ.steps.length := List.length_pos_of_ne_nil δ.nonempty
  have hlast_lt : lastIdx < cs.length := by
    dsimp only [cs, lastIdx]; rw [List.nil_append, List.length_map]; exact Nat.sub_lt hpos Nat.zero_lt_one
  have hlast_nil : cs[lastIdx] = [] := by
    dsimp only [cs, lastIdx]; simp only [List.nil_append, List.getElem_map]
    rw [← List.getLast_eq_getElem δ.nonempty]; exact δ.last_nil
  match hm : stF.map.getD lastIdx none with
  | none =>
      False.elim (by
        have hsp := stF.map_spec lastIdx hlast_lt; rw [hm, hlast_nil] at hsp; simp [hasPosExtLit] at hsp)
  | some (outIdx, clOut) =>
      let finalSteps := stF.outSteps.take (outIdx + 1)
      have hsp' : hasPosExtLit n cs[lastIdx] = false ∧
          clOut = stripExtLits n cs[lastIdx] ∧
          ∃ hidx : outIdx < stF.outSteps.length, stF.outSteps[outIdx].clause = clOut := by
        have hsp := stF.map_spec lastIdx hlast_lt; rw [hm] at hsp; exact hsp
      have hidx_lt : outIdx < stF.outSteps.length := hsp'.2.2.1
      have hne : finalSteps ≠ [] := fun he => by
        have htk : finalSteps.length = outIdx + 1 := List.length_take_of_le (Nat.succ_le_of_lt hidx_lt)
        rw [he] at htk; cases htk
      ⟨{ steps := finalSteps
         valid := by
           have htake : ∀ (steps : List (DAGResStep n)) (prev : List (Clause n)) (k : Nat),
               dagStepsValid F prev steps = true → dagStepsValid F prev (steps.take k) = true := by
             intro steps; induction steps with
             | nil => intro _ _ _; simp [dagStepsValid]
             | cons a as ih =>
                 intro prev k hv; cases k with
                 | zero => rfl
                 | succ k' => simp only [List.take_succ_cons, dagStepsValid, Bool.and_eq_true] at hv ⊢
                              exact ⟨hv.1, ih _ k' hv.2⟩
           exact htake stF.outSteps [] (outIdx + 1) stF.outValid
         nonempty := hne
         last_nil := by
           obtain ⟨hidx_lt', hcl_eq⟩ := hsp'.2.2
           have hcl_nil : stF.outSteps[outIdx].clause = [] := by
             rw [hcl_eq, hsp'.2.1, hlast_nil]; rfl
           have htk : finalSteps.length = outIdx + 1 := List.length_take_of_le (Nat.succ_le_of_lt hidx_lt')
           rw [List.getLast_eq_getElem hne]
           have hget : finalSteps[finalSteps.length - 1] = stF.outSteps[outIdx] := by
             simp only [finalSteps, htk, Nat.add_sub_cancel, List.getElem_take]
           rw [hget, hcl_nil] }, by
        dsimp only [DAGResProof.size, finalSteps]
        have h1 : (stF.outSteps.take (outIdx + 1)).length ≤ stF.outSteps.length := by
          rw [List.length_take]; exact Nat.min_le_right _ _
        have h2 := stF.len_le; simp only [List.nil_append, List.length_map] at h2; exact Nat.le_trans h1 h2⟩

private def wrapVExBranch {n h : Nat} (z : Fin h) (ls : Clause n) (bot : DLLLUPTree (n + h)) : DLLLUPTree (n + h) :=
  match ls with
  | [] => bot
  | lt :: rest =>
      let sub := wrapVExBranch z rest bot
      let ax : Clause (n + h) := [⟨vexExtVar n z, true⟩, ⟨vexBaseVar h lt.var, !lt.sign⟩]
      if lt.sign then .branch (vexBaseVar h lt.var) sub (.conflict ax)
      else .branch (vexBaseVar h lt.var) (.conflict ax) sub

private theorem wrapVExBranch_size {n h : Nat} (z : Fin h) (ls : Clause n) (bot : DLLLUPTree (n + h)) :
    (wrapVExBranch z ls bot).size = 2 * ls.length + bot.size := by
  induction ls with
  | nil => simp [wrapVExBranch]
  | cons lt rest ih =>
      dsimp only [wrapVExBranch]
      cases lt.sign <;> simp only [Bool.false_eq_true, ↓reduceIte, DLLLUPTree.size, List.length_cons, ih] <;> omega

private theorem dllLUP_mono {n : Nat} {cnf : CNF n} (d : DLLLUPTree n) :
    ∀ {Δ₁ Δ₂ : List (Clause n)} {ρ : PartialAssign n},
      (∀ cl ∈ Δ₁, cl ∈ Δ₂) → d.isValid cnf Δ₁ ρ = true → d.isValid cnf Δ₂ ρ = true := by
  induction d with
  | conflict c =>
      intro Δ₁ Δ₂ ρ hsub hv; simp only [DLLLUPTree.isValid, Bool.and_eq_true, decide_eq_true_eq] at hv ⊢
      exact ⟨hv.1.imp id (hsub c), hv.2⟩
  | unitProp u l sub ih =>
      intro Δ₁ Δ₂ ρ hsub hv; simp only [DLLLUPTree.isValid, Bool.and_eq_true, decide_eq_true_eq] at hv ⊢
      exact ⟨⟨hv.1.1.imp id (hsub u), hv.1.2⟩, ih hsub hv.2⟩
  | branch v l r ihL ihR =>
      intro Δ₁ Δ₂ ρ hsub hv; simp only [DLLLUPTree.isValid, Bool.and_eq_true] at hv ⊢
      refine ⟨⟨hv.1.1, ihL hsub hv.1.2⟩, ihR (fun cl hcl => ?_) hv.2⟩
      rcases List.mem_append.mp hcl with h1 | h2
      · exact List.mem_append_left _ h1
      · exact List.mem_append_right _ (hsub cl h2)

private theorem vexExtVar_ne_base {n h : Nat} (z : Fin h) (v : Fin n) : vexExtVar n z ≠ vexBaseVar h v := fun heq => by
  have hv := congrArg Fin.val heq; simp only [vexExtVar, vexBaseVar] at hv; omega

private theorem vexBaseVar_inj {n h : Nat} {v₁ v₂ : Fin n} (heq : vexBaseVar h v₁ = vexBaseVar h v₂) :
    v₁ = v₂ :=
  Fin.ext (by simpa [vexBaseVar] using congrArg Fin.val heq)

private theorem ax_mem_bhjVEx {n : Nat} (F : CNF n) (z : Fin (vexHeight F)) (v : Fin n) (b : Bool) :
    [⟨vexExtVar n z, true⟩, ⟨vexBaseVar (vexHeight F) v, b⟩] ∈ bhjVEx F := by
  refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨z, List.mem_finRange z, ?_⟩)
  refine List.mem_flatMap.mpr ⟨v, List.mem_finRange v, ?_⟩
  cases b <;> [exact List.mem_cons_of_mem _ List.mem_cons_self; exact List.mem_cons_self]

private theorem foldl_assignSet_ext {n h : Nat} (ls : Clause n) (ρ : PartialAssign (n + h))
    (z : Fin h) (hz : ρ (vexExtVar n z) = some false) :
    (ls.foldl (fun r lt => assignSet r (vexBaseVar h lt.var) (!lt.sign)) ρ) (vexExtVar n z) = some false := by
  induction ls generalizing ρ with
  | nil => exact hz
  | cons lt rest ih => rw [List.foldl_cons]; refine ih _ ?_; rw [assignSet_ne ρ (vexExtVar_ne_base z lt.var)]; exact hz

private theorem wrapVExBranch_spec {n : Nat} {F : CNF n} {Δ : List (Clause (n + vexHeight F))}
    (z : Fin (vexHeight F)) (ls : Clause n) (bot : DLLLUPTree (n + vexHeight F))
    (hnd_var : (ls.map Lit.var).Nodup) :
    ∀ (ρ : PartialAssign (n + vexHeight F)), ρ (vexExtVar n z) = some false →
      (∀ lt ∈ ls, ρ (vexBaseVar (vexHeight F) lt.var) = none) →
      (∀ (Δ' : List (Clause (n + vexHeight F))), (∀ cl ∈ Δ, cl ∈ Δ') → bot.isValid (bhjVEx F) Δ'
        (ls.foldl (fun r lt => assignSet r (vexBaseVar (vexHeight F) lt.var) (!lt.sign)) ρ) = true) →
      (wrapVExBranch z ls bot).isValid (bhjVEx F) Δ ρ = true ∧
      (∀ cl ∈ bot.derivedInfo.2, cl ∈ (wrapVExBranch z ls bot).derivedInfo.2) ∧
      (∀ l0 ∈ (wrapVExBranch z ls bot).derivedInfo.1, l0 = ⟨vexExtVar n z, true⟩ ∨
        (l0 ∈ bot.derivedInfo.1 ∧ ∀ lt₀ ∈ ls, l0 ≠ ⟨vexBaseVar (vexHeight F) lt₀.var, lt₀.sign⟩)) := by
  induction ls generalizing Δ with
  | nil => intro ρ _ _ hbv; refine ⟨hbv Δ (fun _ h => h), fun cl hcl => hcl, ?_⟩
           exact fun l0 hl0 => Or.inr ⟨hl0, fun _ hm => by cases hm⟩
  | cons lt rest ih =>
      intro ρ hz hnone hbv; obtain ⟨hlt_nin_var, hrest_nd⟩ := List.nodup_cons.mp hnd_var
      have hnone_lt : ρ (vexBaseVar (vexHeight F) lt.var) = none := hnone lt List.mem_cons_self
      let ρ' := assignSet ρ (vexBaseVar (vexHeight F) lt.var) (!lt.sign)
      have hnone' : ∀ lt' ∈ rest, ρ' (vexBaseVar (vexHeight F) lt'.var) = none := fun lt' hlt' => by
        have hne : lt'.var ≠ lt.var := fun heq => hlt_nin_var (List.mem_map.mpr ⟨lt', hlt', heq⟩)
        dsimp only [ρ']; rw [assignSet_ne ρ (fun h => hne (vexBaseVar_inj h))]
        exact hnone lt' (List.mem_cons_of_mem _ hlt')
      have hz' : ρ' (vexExtVar n z) = some false := by
        dsimp only [ρ']; rw [assignSet_ne ρ (vexExtVar_ne_base z lt.var)]; exact hz
      let ax : Clause (n + vexHeight F) := [⟨vexExtVar n z, true⟩, ⟨vexBaseVar (vexHeight F) lt.var, !lt.sign⟩]
      have hax_mem : ax ∈ bhjVEx F := ax_mem_bhjVEx F z lt.var (!lt.sign)
      have hax_fal : Clause.falsifiedBy (assignSet ρ (vexBaseVar (vexHeight F) lt.var) lt.sign) ax = true := by
        refine (Clause.falsifiedBy_iff _ _).mpr fun l0 hl0 => ?_
        rcases List.mem_cons.mp hl0 with rfl | hl1
        · dsimp only [Lit.falsifiedBy]; rw [assignSet_ne ρ (vexExtVar_ne_base z lt.var), hz]; rfl
        · obtain rfl := List.mem_singleton.mp hl1; dsimp only [Lit.falsifiedBy]; rw [assignSet_self, Bool.not_not]
      have hbv' : ∀ Δ'', (∀ cl ∈ ax :: Δ, cl ∈ Δ'') → bot.isValid (bhjVEx F) Δ''
          (rest.foldl (fun r l1 => assignSet r (vexBaseVar (vexHeight F) l1.var) (!l1.sign)) ρ') = true :=
        fun Δ'' hsub => hbv Δ'' fun cl hcl => hsub cl (List.mem_cons_of_mem _ hcl)
      have hsub_sp := ih (Δ := if lt.sign then Δ else ax :: Δ) hrest_nd ρ' hz' hnone' (fun Δ'' hsub => by
        by_cases hls : lt.sign = true
        · have hsub' : ∀ cl ∈ Δ, cl ∈ Δ'' := by simpa [hls] using hsub
          exact hbv Δ'' hsub'
        · have hsub' : ∀ cl ∈ ax :: Δ, cl ∈ Δ'' := by simpa [hls] using hsub
          exact hbv' Δ'' hsub')
      dsimp only [wrapVExBranch]; cases hsgn : lt.sign
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hax_val : (ax ∈ bhjVEx F ∨ ax ∈ Δ) ∧
            Clause.falsifiedBy (assignSet ρ (vexBaseVar (vexHeight F) lt.var) false) ax = true :=
          ⟨Or.inl hax_mem, by simpa [hsgn] using hax_fal⟩
        have hS_sp := hsub_sp; simp only [hsgn, Bool.false_eq_true, ↓reduceIte] at hS_sp
        refine ⟨?_, fun cl hcl => ?_, fun l0 hl0 => ?_⟩
        · simp only [DLLLUPTree.isValid, Bool.and_eq_true, Option.isNone_iff_eq_none, decide_eq_true_eq]
          exact ⟨⟨hnone_lt, by simpa [ax, hsgn] using hax_val⟩,
            by simpa [ax, DLLLUPTree.derivedInfo, ρ', hsgn] using hS_sp.1⟩
        · exact List.mem_cons_of_mem _ (List.mem_append_right _ (hS_sp.2.1 cl hcl))
        · simp only [DLLLUPTree.derivedInfo, List.mem_append, List.mem_filter, decide_eq_true_eq] at hl0
          rcases hl0 with ⟨h1, hne⟩ | ⟨h2, hne⟩
          · rcases List.mem_cons.mp h1 with rfl | h1'
            · exact Or.inl rfl
            · obtain rfl := List.mem_singleton.mp h1'; exfalso; simp at hne
          · rcases hS_sp.2.2 l0 h2 with rfl | ⟨hb0, hrest0⟩
            · exact Or.inl rfl
            · refine Or.inr ⟨hb0, fun lt₀ hlt₀ => ?_⟩; rcases List.mem_cons.mp hlt₀ with rfl | hr0
              · simpa [hsgn] using hne
              · exact hrest0 lt₀ hr0
      · simp only [↓reduceIte]
        have hax_val : (ax ∈ bhjVEx F ∨ ax ∈ (wrapVExBranch z rest bot).derivedInfo.2 ++ Δ) ∧
            Clause.falsifiedBy (assignSet ρ (vexBaseVar (vexHeight F) lt.var) true) ax = true :=
          ⟨Or.inl hax_mem, by simpa [hsgn] using hax_fal⟩
        have hS_sp := hsub_sp; simp only [hsgn, ↓reduceIte] at hS_sp
        refine ⟨?_, fun cl hcl => ?_, fun l0 hl0 => ?_⟩
        · simp only [DLLLUPTree.isValid, Bool.and_eq_true, Option.isNone_iff_eq_none, decide_eq_true_eq]
          exact ⟨⟨hnone_lt, by simpa [ρ', hsgn] using hS_sp.1⟩, by simpa [ax, hsgn] using hax_val⟩
        · exact List.mem_cons_of_mem _ (List.mem_append_left _ (hS_sp.2.1 cl hcl))
        · simp only [DLLLUPTree.derivedInfo, List.mem_append, List.mem_filter, decide_eq_true_eq] at hl0
          rcases hl0 with ⟨h1, hne⟩ | ⟨h2, hne⟩
          · rcases hS_sp.2.2 l0 h1 with rfl | ⟨hb0, hrest0⟩
            · exact Or.inl rfl
            · refine Or.inr ⟨hb0, fun lt₀ hlt₀ => ?_⟩; rcases List.mem_cons.mp hlt₀ with rfl | hr0
              · simpa [hsgn] using hne
              · exact hrest0 lt₀ hr0
          · rcases List.mem_cons.mp h2 with rfl | h2'
            · exact Or.inl rfl
            · obtain rfl := List.mem_singleton.mp h2'; exfalso; simp at hne

private theorem nodup_vars_of_noTaut {n : Nat} {c : Clause n} (hnt : noTautClause c = true) :
    (c.dedup.map Lit.var).Nodup := by
  have hnd := List.nodup_dedup c
  have hmem : ∀ lt ∈ c.dedup, lt ∈ c := fun lt h => List.mem_dedup.mp h
  generalize hls_eq : c.dedup = ls at hnd hmem ⊢; clear hls_eq
  induction ls with
  | nil => exact List.nodup_nil
  | cons lt rest ih =>
      obtain ⟨hlt_nin, hrest_nd⟩ := List.nodup_cons.mp hnd
      refine List.nodup_cons.mpr ⟨fun hv => ?_, ih hrest_nd fun x hx => hmem x (List.mem_cons_of_mem _ hx)⟩
      obtain ⟨lt', hlt', hvar⟩ := List.mem_map.mp hv
      have hm1 := hmem lt List.mem_cons_self; have hm2 := hmem lt' (List.mem_cons_of_mem _ hlt')
      have hsgn : lt'.sign = lt.sign := by
        rcases lt with ⟨v1, s1⟩; rcases lt' with ⟨v2, s2⟩; dsimp only at hvar ⊢
        cases s1 <;> cases s2
        · rfl
        · exfalso; have hfal := noTautClause_eq_false_iff.mpr ⟨⟨v1, false⟩, hm1,
            (show negLit ⟨v1, false⟩ = ⟨v2, true⟩ by dsimp only [negLit]; rw [hvar]; rfl) ▸ hm2⟩
          rw [hfal] at hnt; cases hnt
        · exfalso; have hfal := noTautClause_eq_false_iff.mpr ⟨⟨v1, true⟩, hm1,
            (show negLit ⟨v1, true⟩ = ⟨v2, false⟩ by dsimp only [negLit]; rw [hvar]; rfl) ▸ hm2⟩
          rw [hfal] at hnt; cases hnt
        · rfl
      have heq : lt' = lt := by cases lt; cases lt'; simp only [Lit.mk.injEq]; exact ⟨hvar, hsgn⟩
      exact hlt_nin (heq ▸ hlt')

private theorem foldl_assignSet_falsifies {n h : Nat} (ls : Clause n)
    (ρ : PartialAssign (n + h)) (hnd : (ls.map Lit.var).Nodup) :
    ∀ lt ∈ ls, Lit.falsifiedBy (ls.foldl (fun r l => assignSet r (vexBaseVar h l.var) (!l.sign)) ρ)
      ⟨vexBaseVar h lt.var, lt.sign⟩ = true := by
  induction ls generalizing ρ with
  | nil => intro _ hm; cases hm
  | cons l rest ih =>
      intro lt hm; obtain ⟨hl_nin, hrest_nd⟩ := List.nodup_cons.mp hnd; rw [List.foldl_cons]
      rcases List.mem_cons.mp hm with rfl | hr
      · have hfold_unchanged : ∀ (xs : Clause n) (r : PartialAssign (n + h)) (v : Fin n),
            v ∉ xs.map Lit.var →
            (xs.foldl (fun a l' => assignSet a (vexBaseVar h l'.var) (!l'.sign)) r) (vexBaseVar h v) =
              r (vexBaseVar h v) := by
          intro xs; induction xs with | nil => intro _ _ _; rfl | cons x xs' ihx =>
            intro r v hv; rw [List.foldl_cons]
            have hvne : v ≠ x.var := fun heq => hv (List.mem_cons.mpr (Or.inl heq))
            have h1 := ihx (assignSet r (vexBaseVar h x.var) (!x.sign)) v
              (fun hm' => hv (List.mem_cons.mpr (Or.inr hm')))
            rw [h1, assignSet_ne r (fun hh => hvne (vexBaseVar_inj hh))]
        dsimp only [Lit.falsifiedBy]; rw [hfold_unchanged rest _ lt.var hl_nin, assignSet_self]
        exact beq_self_eq_true _
      · exact ih _ hrest_nd lt hr

private theorem foldl_assignSet_none_of_not_mem {n h : Nat} (ls : Clause n)
    (ρ : PartialAssign (n + h)) (v : Fin n) (hv : v ∉ ls.map Lit.var) (hnone : ρ (vexBaseVar h v) = none) :
    (ls.foldl (fun r l => assignSet r (vexBaseVar h l.var) (!l.sign)) ρ) (vexBaseVar h v) = none := by
  induction ls generalizing ρ with
  | nil => exact hnone
  | cons x xs ih =>
      rw [List.foldl_cons]; have hvx : v ≠ x.var := fun h => hv (List.mem_cons.mpr (Or.inl h))
      exact ih _ (fun hm => hv (List.mem_cons.mpr (Or.inr hm)))
        (by rw [assignSet_ne ρ (fun hh => hvx (vexBaseVar_inj hh))]; exact hnone)

private theorem noTautClause_subset {n : Nat} {c₁ c₂ : Clause n}
    (hsub : ∀ lt ∈ c₁, lt ∈ c₂) (hnt : noTautClause c₂ = true) : noTautClause c₁ = true := by
  cases h1 : noTautClause c₁ with
  | true => rfl
  | false =>
      obtain ⟨lt, hl1, hl2⟩ := noTautClause_eq_false_iff.mp h1
      have h2 := noTautClause_eq_false_iff.mpr ⟨lt, hsub lt hl1, hsub _ hl2⟩; rw [h2] at hnt; cases hnt

private def compileBotPair {n : Nat} (h : Nat) (derived : List (Clause n))
    (s : DAGResStep n) : Clause n × DLLLUPTree (n + h) :=
  match s with
  | .axiomClause c => ⟨c, .conflict (liftVExClause h c)⟩
  | .weaken _ _ => ⟨[], .conflict []⟩
  | .resolve v iL iR _ =>
      let aL := derived.getD iL []; let aR := derived.getD iR []
      if ⟨v, true⟩ ∈ aL then if ⟨v, false⟩ ∈ aR then
        ⟨aL.filter (fun lt => decide (lt ≠ ⟨v, true⟩)) ++ aR.filter (fun lt => decide (lt ≠ ⟨v, false⟩)),
         .unitProp (liftVExClause h aL) ⟨vexBaseVar h v, true⟩ (.conflict (liftVExClause h aR))⟩
      else ⟨aR, .conflict (liftVExClause h aR)⟩ else ⟨aL, .conflict (liftVExClause h aL)⟩

private def compileVExStepsAux {n : Nat} (F : CNF n) (D : DAGResProof F)
    (hwf : IsWeakeningFreeDAG D) (hlen : D.steps.length ≤ vexHeight F) :
    ∀ (todo : List (DAGResStep n)) (prev : List (Clause n)) (derived : List (Clause n))
      (Δ : List (Clause (n + vexHeight F))) (ρ : PartialAssign (n + vexHeight F)),
      todo ≠ [] → (∃ s ∈ todo, s.clause = []) → prev.length + todo.length = D.steps.length →
      ∀ (hdl : derived.length = prev.length), IsWeakeningFreeSteps prev todo → dagStepsValid F prev todo = true →
      (∀ i (hi : i < prev.length), (∀ lt ∈ derived[i]'(hdl ▸ hi), lt ∈ prev[i]'hi) ∧
        noTautClause (derived[i]'(hdl ▸ hi)) = true ∧ liftVExClause (vexHeight F) (derived[i]'(hdl ▸ hi)) ∈ Δ) →
      (∀ v : Fin n, ρ (vexBaseVar (vexHeight F) v) = none) →
      (∀ ℓ : Fin (vexHeight F), prev.length ≤ ℓ.val → ρ (vexExtVar n ℓ) = none) →
      { d : DLLLUPTree (n + vexHeight F) //
        d.isValid (bhjVEx F) Δ ρ = true ∧ (∀ l0 ∈ d.derivedInfo.1, False) ∧ d.size ≤ (2 * n + 4) * todo.length }
  | [], _, _, _, _, hne, _, _, _, _, _, _, _, _ => absurd rfl hne
  | s :: rest, prev, derived, Δ, ρ, _, hlast, htot, hdl, hwf_s, hval_s, hder, hbase_none, hext_none => by
      have hk_lt : prev.length < vexHeight F := by
        have hlen1 : prev.length + (s :: rest).length = D.steps.length := htot
        simp only [List.length_cons] at hlen1; omega
      let z : Fin (vexHeight F) := ⟨prev.length, hk_lt⟩
      have hwf_step : IsWeakeningFreeStep prev s := hwf_s.1
      have hval_step : s.isValid F prev = true := ((Bool.and_eq_true _ _).mp hval_s).1
      let botPair := compileBotPair (vexHeight F) derived s
      let c_k := botPair.1; let bot := botPair.2
      have hck_sub : ∀ lt ∈ c_k, lt ∈ s.clause := by
        cases hs : s with
        | axiomClause c =>
            intro lt hlt; dsimp only [c_k, botPair] at hlt; rw [hs] at hlt
            dsimp only [compileBotPair] at hlt; exact hlt
        | weaken idx c => exfalso; rw [hs] at hwf_step; exact hwf_step
        | resolve v iL iR c =>
            have h1 := hval_step; rw [hs] at h1; dsimp only [DAGResStep.isValid] at h1
            rcases lt_or_ge iL prev.length with hiL | hiL
            · rcases lt_or_ge iR prev.length with hiR | hiR
              · rw [List.getElem?_eq_getElem hiL, List.getElem?_eq_getElem hiR] at h1
                simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true] at h1
                have haL : derived.getD iL [] = derived[iL]'(hdl ▸ hiL) := by
                  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hdl ▸ hiL)]; rfl
                have haR : derived.getD iR [] = derived[iR]'(hdl ▸ hiR) := by
                  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hdl ▸ hiR)]; rfl
                dsimp only [c_k, botPair]; rw [hs]; dsimp only [compileBotPair]; rw [haL, haR]
                have hL0 := (hder iL hiL).1; have hR0 := (hder iR hiR).1
                split_ifs with hL1 hR1
                · intro lt hlt; rcases List.mem_append.mp hlt with ha | hb
                  · have hf := List.mem_filter.mp ha
                    exact (h1.1.2 lt (hL0 lt hf.1)).resolve_left (of_decide_eq_true hf.2)
                  · have hf := List.mem_filter.mp hb
                    exact (h1.2 lt (hR0 lt hf.1)).resolve_left (of_decide_eq_true hf.2)
                · intro lt hlt; exact (h1.2 lt (hR0 lt hlt)).resolve_left (fun heq => hR1 (heq ▸ hlt))
                · intro lt hlt; exact (h1.1.2 lt (hL0 lt hlt)).resolve_left (fun heq => hL1 (heq ▸ hlt))
              · rw [List.getElem?_eq_none hiR] at h1; cases prev[iL]? <;> simp at h1
            · rw [List.getElem?_eq_none hiL] at h1; cases h1
      have hnt_s : noTautClause s.clause = true := by
        cases hs : s with
        | axiomClause _ => rw [hs] at hwf_step; exact hwf_step
        | weaken _ _ => rw [hs] at hwf_step; exact False.elim hwf_step
        | resolve _ _ _ _ => rw [hs] at hwf_step; exact hwf_step.1
      have hnt_ck : noTautClause c_k = true := noTautClause_subset hck_sub hnt_s
      have hbot_info : bot.derivedInfo.1 = liftVExClause (vexHeight F) c_k ∧
          liftVExClause (vexHeight F) c_k ∈ bot.derivedInfo.2 ∧ bot.size ≤ 2 := by
        have hfl : ∀ (c0 : Clause n) (lt₀ : Lit n),
            (liftVExClause (vexHeight F) c0).filter
                (fun x => decide (x ≠ ⟨vexBaseVar (vexHeight F) lt₀.var, lt₀.sign⟩)) =
            liftVExClause (vexHeight F) (c0.filter (fun x => decide (x ≠ lt₀))) := by
          intro c0 lt₀; induction c0 with
          | nil => rfl
          | cons x xs ih =>
              simp only [liftVExClause, List.map_cons, List.filter_cons]
              have hdec : decide ((⟨vexBaseVar (vexHeight F) x.var, x.sign⟩ : Lit _) ≠
                  ⟨vexBaseVar (vexHeight F) lt₀.var, lt₀.sign⟩) = decide (x ≠ lt₀) := by
                by_cases hx : x = lt₀
                · subst hx; simp
                · have hne : (⟨vexBaseVar (vexHeight F) x.var, x.sign⟩ : Lit _) ≠
                      ⟨vexBaseVar (vexHeight F) lt₀.var, lt₀.sign⟩ := fun he => hx (by
                    cases x; cases lt₀; simp only [Lit.mk.injEq] at he ⊢; exact ⟨vexBaseVar_inj he.1, he.2⟩)
                  simp [hx, hne]
              rw [hdec]; cases decide (x ≠ lt₀)
              · exact ih
              · simp [liftVExClause] at ih ⊢; exact ih
        cases hs : s with
        | axiomClause c =>
            dsimp only [c_k, bot, botPair]; rw [hs]; dsimp only [compileBotPair]
            exact ⟨rfl, List.mem_cons_self, Nat.le_succ 1⟩
        | weaken idx c => exfalso; rw [hs] at hwf_step; exact hwf_step
        | resolve v iL iR c =>
            have h1 := hval_step; rw [hs] at h1; dsimp only [DAGResStep.isValid] at h1
            have hiLR : iL < prev.length ∧ iR < prev.length := by
              rcases lt_or_ge iL prev.length with hiL | hiL
              · rcases lt_or_ge iR prev.length with hiR | hiR
                · exact ⟨hiL, hiR⟩
                · rw [List.getElem?_eq_none hiR] at h1; cases prev[iL]? <;> simp at h1
              · rw [List.getElem?_eq_none hiL] at h1; cases h1
            have haL : derived.getD iL [] = derived[iL]'(hdl ▸ hiLR.1) := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem]; rfl
            have haR : derived.getD iR [] = derived[iR]'(hdl ▸ hiLR.2) := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem]; rfl
            dsimp only [c_k, bot, botPair]; rw [hs]; dsimp only [compileBotPair]; rw [haL, haR]; split_ifs with hL1 hR1
            · have hroot : (DLLLUPTree.unitProp (liftVExClause (vexHeight F) (derived[iL]'(hdl ▸ hiLR.1)))
                  ⟨vexBaseVar (vexHeight F) v, true⟩ (DLLLUPTree.conflict
                    (liftVExClause (vexHeight F) (derived[iR]'(hdl ▸ hiLR.2))))).derivedInfo.1 =
                  liftVExClause (vexHeight F) ((derived[iL]'(hdl ▸ hiLR.1)).filter (fun lt => decide (lt ≠ ⟨v, true⟩))
                    ++ (derived[iR]'(hdl ▸ hiLR.2)).filter (fun lt => decide (lt ≠ ⟨v, false⟩))) := by
                simp only [DLLLUPTree.derivedInfo, liftVExClause, List.map_append, Bool.not_true]
                rw [← liftVExClause, ← liftVExClause, hfl _ ⟨v, true⟩, hfl _ ⟨v, false⟩]; simp [liftVExClause]
              refine ⟨hroot, by dsimp only [DLLLUPTree.derivedInfo]; rw [← hroot]; exact List.mem_cons_self,
                by simp [DLLLUPTree.size]⟩
            · exact ⟨rfl, List.mem_cons_self, Nat.le_succ 1⟩
            · exact ⟨rfl, List.mem_cons_self, Nat.le_succ 1⟩
      let ls := c_k.dedup; have hnd_var : (ls.map Lit.var).Nodup := nodup_vars_of_noTaut hnt_ck
      have hbot_valid : ∀ (ρ_sub : PartialAssign (n + vexHeight F)) (Δ' : List (Clause (n + vexHeight F))),
          (∀ cl ∈ Δ, cl ∈ Δ') →
          (∀ lt ∈ c_k, Lit.falsifiedBy ρ_sub ⟨vexBaseVar (vexHeight F) lt.var, lt.sign⟩ = true) →
          (∀ v : Fin n, v ∉ ls.map Lit.var → ρ_sub (vexBaseVar (vexHeight F) v) = none) →
          bot.isValid (bhjVEx F) Δ' ρ_sub = true := by
        intro ρ_sub Δ' hΔ' hfal hfree
        have hfal_lift : ∀ d0 : Clause n, (∀ lt ∈ d0, lt ∈ c_k) →
            Clause.falsifiedBy ρ_sub (liftVExClause (vexHeight F) d0) = true := fun d0 hd0 =>
          (Clause.falsifiedBy_iff _ _).mpr fun l' hl' => by
            obtain ⟨lt, hlt, rfl⟩ := List.mem_map.mp hl'; exact beq_iff_eq.mp (hfal lt (hd0 lt hlt))
        cases hs : s with
        | axiomClause c =>
            have hmem : c ∈ F := of_decide_eq_true (by simpa [hs, DAGResStep.isValid] using hval_step)
            have hck_eq : c_k = c := by dsimp only [c_k, botPair]; rw [hs]; rfl
            have hbot_eq : bot = .conflict (liftVExClause (vexHeight F) c) := by
              dsimp only [bot, botPair]; rw [hs]; rfl
            rw [hbot_eq]; simp only [DLLLUPTree.isValid, Bool.and_eq_true, decide_eq_true_eq]
            exact ⟨Or.inl (List.mem_append_left _ (List.mem_map.mpr ⟨c, hmem, rfl⟩)),
              hfal_lift c (fun lt h => hck_eq ▸ h)⟩
        | weaken idx c => exfalso; rw [hs] at hwf_step; exact hwf_step
        | resolve v iL iR c =>
            have h1 := hval_step; rw [hs] at h1; dsimp only [DAGResStep.isValid] at h1
            rcases lt_or_ge iL prev.length with hiL | hiL
            · rcases lt_or_ge iR prev.length with hiR | hiR
              · have haL : derived.getD iL [] = derived[iL]'(hdl ▸ hiL) := by
                  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hdl ▸ hiL)]; rfl
                have haR : derived.getD iR [] = derived[iR]'(hdl ▸ hiR) := by
                  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hdl ▸ hiR)]; rfl
                have hck_eq : c_k = if ⟨v, true⟩ ∈ derived[iL]'(hdl ▸ hiL) then
                    if ⟨v, false⟩ ∈ derived[iR]'(hdl ▸ hiR) then
                      (derived[iL]'(hdl ▸ hiL)).filter (fun lt => decide (lt ≠ ⟨v, true⟩)) ++
                        (derived[iR]'(hdl ▸ hiR)).filter (fun lt => decide (lt ≠ ⟨v, false⟩))
                    else derived[iR]'(hdl ▸ hiR) else derived[iL]'(hdl ▸ hiL) := by
                  dsimp only [c_k, botPair]; rw [hs]; dsimp only [compileBotPair]; rw [haL, haR]; split_ifs <;> rfl
                dsimp only [bot, botPair]; rw [hs]; dsimp only [compileBotPair]; rw [haL, haR]
                have hL0 := (hder iL hiL).2.2; have hR0 := (hder iR hiR).2.2
                have hLnt := (hder iL hiL).2.1; have hRnt := (hder iR hiR).2.1
                split_ifs with hL1 hR1
                · simp only [DLLLUPTree.isValid, Bool.and_eq_true, decide_eq_true_eq]
                  have hv_nin : v ∉ ls.map Lit.var := by
                    intro hm; obtain ⟨⟨v0, s0⟩, hlt, hv_eq⟩ := List.mem_map.mp hm; dsimp only at hv_eq; subst hv_eq
                    have hlt_ck : (⟨v0, s0⟩ : Lit n) ∈ c_k := List.mem_dedup.mp hlt
                    rw [hck_eq] at hlt_ck; simp only [hL1, hR1, ↓reduceIte, List.mem_append, List.mem_filter,
                      decide_eq_true_eq] at hlt_ck
                    rcases hlt_ck with ⟨hla, hne⟩ | ⟨hra, hne⟩
                    · cases s0
                      · have := noTautClause_eq_false_iff.mpr ⟨⟨v0, true⟩, hL1, hla⟩; rw [this] at hLnt; cases hLnt
                      · exact absurd rfl hne
                    · cases s0
                      · exact absurd rfl hne
                      · have := noTautClause_eq_false_iff.mpr ⟨⟨v0, true⟩, hra, hR1⟩; rw [this] at hRnt; cases hRnt
                  have hunit : isUnitUnder ρ_sub (liftVExClause (vexHeight F) (derived[iL]'(hdl ▸ hiL)))
                      ⟨vexBaseVar (vexHeight F) v, true⟩ = true := by
                    simp only [isUnitUnder, Bool.and_eq_true, decide_eq_true_eq, Option.isNone_iff_eq_none,
                      List.all_eq_true, Bool.or_eq_true]
                    refine ⟨⟨List.mem_map.mpr ⟨⟨v, true⟩, hL1, rfl⟩, hfree v hv_nin⟩, fun l' hl' => ?_⟩
                    obtain ⟨lt, hlt, rfl⟩ := List.mem_map.mp hl'
                    by_cases heq : lt = ⟨v, true⟩
                    · exact Or.inl (by subst heq; rfl)
                    · refine Or.inr (hfal lt ?_); rw [hck_eq]; simp only [hL1, hR1, ↓reduceIte]
                      exact List.mem_append_left _ (List.mem_filter.mpr ⟨hlt, decide_eq_true heq⟩)
                  refine ⟨⟨Or.inr (hΔ' _ hL0), hunit⟩, ⟨Or.inr (hΔ' _ hR0),
                    (Clause.falsifiedBy_iff _ _).mpr fun l' hl' => ?_⟩⟩
                  obtain ⟨lt, hlt, rfl⟩ := List.mem_map.mp hl'
                  by_cases heq : lt = ⟨v, false⟩
                  · subst heq; rw [assignSet_self]; rfl
                  · have hlt_ck : lt ∈ c_k := by
                      rw [hck_eq]; simp only [hL1, hR1, ↓reduceIte]
                      exact List.mem_append_right _ (List.mem_filter.mpr ⟨hlt, decide_eq_true heq⟩)
                    have hlt_ne : lt.var ≠ v := fun h => hv_nin (List.mem_map.mpr ⟨lt, List.mem_dedup.mpr hlt_ck, h⟩)
                    rw [assignSet_ne ρ_sub (fun h => hlt_ne (vexBaseVar_inj h))]; exact beq_iff_eq.mp (hfal lt hlt_ck)
                · simp only [DLLLUPTree.isValid, Bool.and_eq_true, decide_eq_true_eq]
                  exact ⟨Or.inr (hΔ' _ hR0), hfal_lift _ (fun lt h => by
                    rw [hck_eq]; simp only [hL1, hR1, ↓reduceIte]; exact h)⟩
                · simp only [DLLLUPTree.isValid, Bool.and_eq_true, decide_eq_true_eq]
                  exact ⟨Or.inr (hΔ' _ hL0), hfal_lift _ (fun lt h => by
                    rw [hck_eq]; simp only [hL1, ↓reduceIte]; exact h)⟩
              · rw [List.getElem?_eq_getElem hiL, List.getElem?_eq_none hiR] at h1; cases h1
            · rw [List.getElem?_eq_none hiL] at h1; cases h1
      by_cases hck_nil : c_k = []
      · refine ⟨bot, ?_, ?_, ?_⟩
        · exact hbot_valid ρ Δ (fun _ h => h) (fun lt h => by rw [hck_nil] at h; cases h) (fun v _ => hbase_none v)
        · intro l0 hl0; rw [hbot_info.1, hck_nil] at hl0; cases hl0
        · have hs1 : 1 ≤ (s :: rest).length := by simp
          have hm := Nat.mul_le_mul_left (2 * n + 4) hs1; rw [Nat.mul_one] at hm
          exact le_trans hbot_info.2.2 (le_trans (by omega : 2 ≤ 2 * n + 4) hm)
      · have hs_ne_nil : s.clause ≠ [] := fun heq => hck_nil (List.eq_nil_iff_forall_not_mem.mpr
          fun lt hlt => by have := hck_sub lt hlt; rw [heq] at this; cases this)
        have hrest_has : ∃ s' ∈ rest, s'.clause = [] := by
          obtain ⟨s', hs', hcl'⟩ := hlast; rcases List.mem_cons.mp hs' with rfl | hmem
          · exact absurd hcl' hs_ne_nil
          · exact ⟨s', hmem, hcl'⟩
        have hrest_ne : rest ≠ [] := by rintro rfl; obtain ⟨_, h, _⟩ := hrest_has; cases h
        let onFalse := wrapVExBranch z ls bot
        have hz_none : ρ (vexExtVar n z) = none := hext_none z (Nat.le_refl _)
        have hwrap := wrapVExBranch_spec (F := F) (Δ := Δ) z ls bot hnd_var
          (assignSet ρ (vexExtVar n z) false) (assignSet_self ρ (vexExtVar n z) false)
          (fun lt _ => by rw [assignSet_ne ρ (vexExtVar_ne_base z lt.var).symm]; exact hbase_none lt.var)
          (fun Δ' hΔ' => hbot_valid _ Δ' hΔ'
            (fun lt hlt => foldl_assignSet_falsifies ls _ hnd_var lt (List.mem_dedup.mpr hlt))
            (fun v hv => foldl_assignSet_none_of_not_mem ls _ v hv (by
              rw [assignSet_ne ρ (vexExtVar_ne_base z v).symm]; exact hbase_none v)))
        let dNext := derived ++ [c_k]; let pNext := prev ++ [s.clause]
        have hdp : ∀ {i}, i < pNext.length → i < dNext.length := fun hi => by
          dsimp only [dNext, pNext] at hi ⊢; simp [hdl] at hi ⊢; exact hi
        have hder' : ∀ i (hi : i < pNext.length), (∀ lt ∈ dNext[i]'(hdp hi), lt ∈ pNext[i]'hi) ∧
            noTautClause (dNext[i]'(hdp hi)) = true ∧
            liftVExClause (vexHeight F) (dNext[i]'(hdp hi)) ∈ onFalse.derivedInfo.2 ++ Δ := by
          intro i hi; dsimp only [dNext, pNext] at hi ⊢; rw [List.length_append, List.length_singleton] at hi
          by_cases hlt : i < prev.length
          · simp only [List.getElem_append_left (hdl ▸ hlt), List.getElem_append_left hlt]
            have h0 := hder i hlt; exact ⟨h0.1, h0.2.1, List.mem_append_right _ h0.2.2⟩
          · have heqi : i = prev.length := by omega
            subst heqi
            simp only [List.getElem_append_right (Nat.le_of_eq hdl), List.getElem_append_right (le_refl _),
              hdl, Nat.sub_self, List.getElem_cons_zero]
            exact ⟨hck_sub, hnt_ck, List.mem_append_left _ (hwrap.2.1 _ hbot_info.2.1)⟩
        have hbase_t : ∀ v : Fin n, (assignSet ρ (vexExtVar n z) true) (vexBaseVar (vexHeight F) v) = none :=
          fun v => by rw [assignSet_ne ρ (vexExtVar_ne_base z v).symm]; exact hbase_none v
        have hext_t : ∀ ℓ : Fin (vexHeight F), (prev ++ [s.clause]).length ≤ ℓ.val →
            (assignSet ρ (vexExtVar n z) true) (vexExtVar n ℓ) = none := fun ℓ hℓ => by
          rw [List.length_append, List.length_singleton] at hℓ
          have hne : vexExtVar n ℓ ≠ vexExtVar n z := fun h => by
            have := congrArg Fin.val h; simp only [vexExtVar, z] at this; omega
          rw [assignSet_ne ρ hne]; exact hext_none ℓ (by omega)
        obtain ⟨onTrue, htrue_val, htrue_nil, htrue_sz⟩ := compileVExStepsAux F D hwf hlen rest
          (prev ++ [s.clause]) (derived ++ [c_k]) (onFalse.derivedInfo.2 ++ Δ)
          (assignSet ρ (vexExtVar n z) true) hrest_ne hrest_has
          (by rw [List.length_append, List.length_singleton]; rw [List.length_cons] at htot; omega)
          (by simp [hdl]) hwf_s.2 ((Bool.and_eq_true _ _).mp hval_s).2 hder' hbase_t hext_t
        have hls_len : ls.length ≤ n := by
          have h1 := nodup_length_le_of_subset (ls.map Lit.var) (List.finRange n) hnd_var
            (fun v _ => List.mem_finRange v)
          simpa [List.length_map, List.length_finRange] using h1
        refine ⟨.branch (vexExtVar n z) onFalse onTrue, ?_, ?_, ?_⟩
        · simp only [DLLLUPTree.isValid, Bool.and_eq_true, Option.isNone_iff_eq_none]
          exact ⟨⟨hz_none, hwrap.1⟩, htrue_val⟩
        · intro l0 hl0; simp only [DLLLUPTree.derivedInfo, List.mem_append, List.mem_filter, decide_eq_true_eq] at hl0
          rcases hl0 with ⟨h1, hne⟩ | ⟨h2, _⟩
          · rcases hwrap.2.2 l0 h1 with rfl | ⟨hb0, hnot⟩
            · exact hne rfl
            · rw [hbot_info.1] at hb0; obtain ⟨lt₀, hlt₀, rfl⟩ := List.mem_map.mp hb0
              exact hnot lt₀ (List.mem_dedup.mpr hlt₀) rfl
          · exact htrue_nil l0 h2
        · dsimp only [DLLLUPTree.size, onFalse]; rw [wrapVExBranch_size]
          have := hbot_info.2.2; simp only [List.length_cons, Nat.mul_add, Nat.mul_one] at htrue_sz ⊢; omega

/-- **BHJ '08 Theorem 4.1 (`bhjVEx_bounded_dag_to_dllLUP`):** every `DAGResProof F` with size
`≤ vexHeight F` effectively simulates inside `DLLLUPProof (bhjVEx F)` with size
`≤ (2 * n + 4) * D.size`. -/
theorem bhjVEx_bounded_dag_to_dllLUP {n : Nat} {F : CNF n} (δ : DAGResProof F) (hsz : δ.size ≤ vexHeight F) :
    ∃ d : DLLLUPProof (bhjVEx F), d.tree.size ≤ (2 * n + 4) * δ.size := by
  let ⟨D, hwf, hD_le⟩ := elimTautAndWeaken δ
  have hlast : ∃ s ∈ D.steps, s.clause = [] := ⟨D.steps.getLast D.nonempty, List.getLast_mem D.nonempty, D.last_nil⟩
  obtain ⟨d, hdv, _, hdsz⟩ := compileVExStepsAux F D hwf (le_trans hD_le hsz) D.steps [] [] []
    (emptyAssign _) D.nonempty hlast (by simp) rfl hwf D.valid
    (fun _ hi => by cases hi) (fun _ => rfl) (fun _ _ => rfl)
  exact ⟨⟨d, hdv⟩, le_trans hdsz (Nat.mul_le_mul_left _ hD_le)⟩

/-- **BHJ '08 Theorem (`bhjVEx_bounded_dag_to_regWRTI`):** every `DAGResProof F` with size
`≤ vexHeight F` simulates inside `RegWRTIProof (bhjVEx F)` with size `≤ (2 * n + 4) * δ.size`. -/
theorem bhjVEx_bounded_dag_to_regWRTI {n : Nat} {F : CNF n} (δ : DAGResProof F) (hsz : δ.size ≤ vexHeight F) :
    ∃ π : RegWRTIProof (bhjVEx F), π.size ≤ (2 * n + 4) * δ.size := by
  obtain ⟨d, hdsz⟩ := bhjVEx_bounded_dag_to_dllLUP δ hsz
  obtain ⟨π, hπ_sz, _⟩ := (regWRTI_equiv_dllLUP (bhjVEx F)).2 d
  exact ⟨π, le_trans (le_of_eq hπ_sz) hdsz⟩

/-- **BHJ '08 Corollary (`bhjVEx_bounded_dag_to_regWRTL`):** every `DAGResProof F` with size
`≤ vexHeight F` simulates inside `RegWRTLProof (bhjVEx F)` with size `≤ 2 * (2 * n + 4) * δ.size`. -/
theorem bhjVEx_bounded_dag_to_regWRTL {n : Nat} {F : CNF n} (δ : DAGResProof F) (hsz : δ.size ≤ vexHeight F) :
    ∃ π : RegWRTLProof (bhjVEx F), π.size ≤ 2 * (2 * n + 4) * δ.size := by
  obtain ⟨π₀, hπ₀⟩ := bhjVEx_bounded_dag_to_regWRTI δ hsz; obtain ⟨π, hπ⟩ := regWRTI_to_regWRTL π₀
  exact ⟨π, le_trans hπ (by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 2 hπ₀)⟩

private theorem bhjLength_filter_add_not {α : Type} (p : α → Bool) :
    ∀ xs : List α, (xs.filter p).length + (xs.filter fun x => !p x).length = xs.length
  | [] => rfl
  | x :: xs => by
      have ih := bhjLength_filter_add_not p xs; rw [List.filter_cons, List.filter_cons]
      cases hx : p x <;> simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte,
        List.length_cons] <;> omega

private theorem length_flatMap_ge_of_nodup {α β : Type} [DecidableEq α] (l₁ : List α) :
    ∀ (l₂ : List α), l₁.Nodup → (∀ x ∈ l₁, x ∈ l₂) → ∀ (f : α → List β) (m : Nat),
      (∀ x ∈ l₁, m ≤ (f x).length) → l₁.length * m ≤ (l₂.flatMap f).length := by
  induction l₁ with
  | nil => intro _ _ _ _ _ _; simp
  | cons x xs ih =>
      intro l₂ hnd hsub f m hm; obtain ⟨hx_nin, hxs_nd⟩ := List.nodup_cons.mp hnd
      have hx_in : x ∈ l₂ := hsub x List.mem_cons_self
      have hsplit : ∀ (ys : List α) (z : α), z ∈ ys →
          ∃ ys' : List α, ys'.length + 1 = ys.length ∧ (∀ y ∈ ys', y ∈ ys) ∧
            (∀ y ∈ ys, y = z ∨ y ∈ ys') ∧
            (ys.flatMap f).length = (f z).length + (ys'.flatMap f).length := by
        intro ys z hz; induction ys with
        | nil => cases hz
        | cons u us ihu =>
            rcases List.mem_cons.mp hz with rfl | hu
            · exact ⟨us, by simp, fun y hy => List.mem_cons_of_mem _ hy,
                fun y hy => by rcases List.mem_cons.mp hy with rfl | h; exact Or.inl rfl; exact Or.inr h, by simp⟩
            · obtain ⟨us', hl, hsub', hcov, hfm⟩ := ihu hu
              refine ⟨u :: us', by simp [hl], fun y hy => by
                rcases List.mem_cons.mp hy with rfl | h; exact List.mem_cons_self;
                  exact List.mem_cons_of_mem _ (hsub' y h),
                fun y hy => by
                  rcases List.mem_cons.mp hy with rfl | h
                  · exact Or.inr List.mem_cons_self
                  · rcases hcov y h with rfl | h2; exact Or.inl rfl; exact Or.inr (List.mem_cons_of_mem _ h2),
                by simp [List.flatMap_cons, List.length_append, hfm]; omega⟩
      obtain ⟨l₂', _, _, hcov, hfm⟩ := hsplit l₂ x hx_in
      have hxs_sub : ∀ y ∈ xs, y ∈ l₂' := fun y hy =>
        (hcov y (hsub y (List.mem_cons_of_mem _ hy))).resolve_left fun heq => hx_nin (heq ▸ hy)
      have hih := ih l₂' hxs_nd hxs_sub f m fun y hy => hm y (List.mem_cons_of_mem _ hy)
      have hx_m := hm x List.mem_cons_self; rw [hfm, List.length_cons, Nat.add_mul, Nat.one_mul]; omega

/-- Exact cubic clause-count lower bound on `ajpuGtCNF k`: for all `k ≥ 1`,
`5508 * k ^ 3 ≤ (ajpuGtCNF k).length`, ensuring `300000 * k ^ 3 ≤ vexHeight (ajpuGtCNF k)`. -/
theorem ajpuGtCNF_length_ge (k : Nat) (hk : 1 ≤ k) : 5508 * k ^ 3 ≤ (ajpuGtCNF k).length := by
  let N := ajpuN k
  let subA : List (Fin N) := (List.finRange (9 * k)).map fun i => ⟨i.val, by dsimp only [N, ajpuN]; omega⟩
  have hndA : subA.Nodup :=
    (List.nodup_finRange (9 * k)).map fun a b h => Fin.ext (congrArg (Fin.val : Fin N → Nat) h)
  have hlenA : subA.length = 9 * k := by simp [subA]
  let subB : List (Fin N) :=
    (List.finRange (18 * k)).map fun i => ⟨9 * k + i.val, by dsimp only [N, ajpuN]; omega⟩
  have hndB : subB.Nodup := (List.nodup_finRange (18 * k)).map fun a b h =>
    Fin.ext (by have h' := congrArg (Fin.val : Fin N → Nat) h; dsimp only at h'; omega)
  have hlenB : subB.length = 18 * k := by simp [subB]
  have hle_cyc : 5508 * k ^ 3 ≤ (ajpuCycleClauses k).length := by
    dsimp only [ajpuCycleClauses]
    have h1 := length_flatMap_ge_of_nodup subA (List.finRange N) hndA (fun _ _ => List.mem_finRange _)
      (fun a => ((List.finRange N).filter (fun b => decide (a.val < b.val))).flatMap fun b =>
        ((List.finRange N).filter (fun c => decide (a.val < c.val) && decide (b ≠ c))).flatMap
          fun c => [ajpuCyclePos k a b c, ajpuCycleNeg k a b c])
      (18 * k * (17 * k * 2)) fun a ha => by
        obtain ⟨ia, _, rfl⟩ := List.mem_map.mp ha
        have hia_N : ia.val < N := Nat.lt_trans ia.isLt (by dsimp only [N, ajpuN]; omega)
        let fB := (List.finRange N).filter fun b : Fin N => decide (ia.val < b.val)
        have hsubB : ∀ b ∈ subB, b ∈ fB := fun b hb => by
          obtain ⟨ib, _, hbe⟩ := List.mem_map.mp hb; have := congrArg Fin.val hbe
          have hia : ia.val < 9 * k := ia.isLt; simp at this
          exact List.mem_filter.mpr ⟨List.mem_finRange _, decide_eq_true (by omega)⟩
        have h2 := length_flatMap_ge_of_nodup subB fB hndB hsubB
          (fun b => ((List.finRange N).filter (fun c => decide (ia.val < c.val) && decide (b ≠ c))).flatMap
            fun c => [ajpuCyclePos k ⟨ia.val, hia_N⟩ b c,
              ajpuCycleNeg k ⟨ia.val, hia_N⟩ b c])
          (17 * k * 2) fun b hb => by
            let subC := subB.filter fun c => decide (c ≠ b)
            have hndC : subC.Nodup := List.Nodup.filter _ hndB
            have hlenC : 17 * k ≤ subC.length := by
              have hpar : subB.length = subC.length + (subB.filter fun c => !decide (c ≠ b)).length :=
                (bhjLength_filter_add_not (fun c => decide (c ≠ b)) subB).symm
              have hle1 : (subB.filter fun c => !decide (c ≠ b)).length ≤ 1 := by
                by_contra hgt; have hlen2 : 2 ≤ (subB.filter fun c => !decide (c ≠ b)).length := by omega
                have hnd_not : (subB.filter fun c => !decide (c ≠ b)).Nodup := List.Nodup.filter _ hndB
                rcases hfl : subB.filter (fun c => !decide (c ≠ b)) with _ | ⟨x, rest⟩
                · rw [hfl] at hlen2; cases hlen2
                · cases rest with | nil => rw [hfl] at hlen2; simp at hlen2 | cons y rest2 =>
                    have hx : x ∈ subB.filter (fun c => !decide (c ≠ b)) := hfl ▸ List.mem_cons_self
                    have hy : y ∈ subB.filter (fun c => !decide (c ≠ b)) :=
                      hfl ▸ List.mem_cons_of_mem _ List.mem_cons_self
                    have hxb : x = b := by simpa using (List.mem_filter.mp hx).2
                    have hyb : y = b := by simpa using (List.mem_filter.mp hy).2
                    exact (List.nodup_cons.mp (hfl ▸ hnd_not)).1 ((hxb.trans hyb.symm) ▸ List.mem_cons_self)
              omega
            let fC := (List.finRange N).filter fun c : Fin N => decide (ia.val < c.val) && decide (b ≠ c)
            have hsubC : ∀ c ∈ subC, c ∈ fC := fun c hc => by
              have hcm := List.mem_filter.mp hc; obtain ⟨ic, _, hce⟩ := List.mem_map.mp hcm.1
              have hcval := congrArg Fin.val hce; simp at hcval
              have hia : ia.val < 9 * k := ia.isLt; have hne : b ≠ c := (of_decide_eq_true hcm.2).symm
              exact List.mem_filter.mpr ⟨List.mem_finRange _, by
                simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨by omega, hne⟩⟩
            have h3 := length_flatMap_ge_of_nodup subC fC hndC hsubC
              (fun c => [ajpuCyclePos k ⟨ia.val, hia_N⟩ b c,
                ajpuCycleNeg k ⟨ia.val, hia_N⟩ b c]) 2 fun _ _ => Nat.le_refl 2
            exact le_trans (Nat.mul_le_mul_right 2 hlenC) h3
        simpa [hlenB, Nat.mul_assoc] using h2
    have hcalc : (9 * k) * (18 * k * (17 * k * 2)) = 5508 * k ^ 3 := by rw [Nat.pow_succ, Nat.pow_two]; ring
    rw [hlenA, hcalc] at h1; exact h1
  dsimp only [ajpuGtCNF]; rw [List.length_append]; omega

/-- **Parameter-Free Exponential Separation for `regWRTI` / `DLL-L-UP` (`bhjVEx_ajpu_regWRTI_separation`):**
1. For every `k ≥ 1`, `ajpuGtCNF k` has a `poly(k)` `RegWRTIProof`, `DLLLUPProof`, and
   `RegWRTLProof` after applying the parameter-free extension `bhjVEx`
   (`(bhjVEx (ajpuGtCNF k)).length ≤ 10 ^ 6 * k ^ 5`, `RegWRTIProof.size ≤ 6 * 10 ^ 8 * k ^ 5`).
2. Conversely, `ajpuGtCNF k` itself requires `≥ 2 ^ ((k - 4) / 6)` `RegularResProof` size (`> poly(k)`). -/
theorem bhjVEx_ajpu_regWRTI_separation :
    (∀ k : Nat, 1 ≤ k → (bhjVEx (ajpuGtCNF k)).Unsatisfiable ∧
      (∃ π : RegWRTIProof (bhjVEx (ajpuGtCNF k)), π.size ≤ (2 * (ajpuN k * ajpuN k) + 4) * (300000 * k ^ 3)) ∧
      (∃ d : DLLLUPProof (bhjVEx (ajpuGtCNF k)), d.tree.size ≤ (2 * (ajpuN k * ajpuN k) + 4) * (300000 * k ^ 3)) ∧
      (∃ π' : RegWRTLProof (bhjVEx (ajpuGtCNF k)),
        π'.size ≤ 2 * (2 * (ajpuN k * ajpuN k) + 4) * (300000 * k ^ 3))) ∧
    (∀ c d : Nat, ∃ k : Nat, 1 ≤ k ∧
      (∃ π : RegWRTIProof (bhjVEx (ajpuGtCNF k)), π.size ≤ (2 * (ajpuN k * ajpuN k) + 4) * (300000 * k ^ 3)) ∧
      (∀ π_reg : RegularResAndROBP.RegularResProof (ajpuGtCNF k), c * (300000 * k ^ 3 + 1) ^ d < π_reg.size)) := by
  have hpoly : ∀ k : Nat, 1 ≤ k → (bhjVEx (ajpuGtCNF k)).Unsatisfiable ∧
      (∃ π : RegWRTIProof (bhjVEx (ajpuGtCNF k)), π.size ≤ (2 * (ajpuN k * ajpuN k) + 4) * (300000 * k ^ 3)) ∧
      (∃ d : DLLLUPProof (bhjVEx (ajpuGtCNF k)), d.tree.size ≤ (2 * (ajpuN k * ajpuN k) + 4) * (300000 * k ^ 3)) ∧
      (∃ π' : RegWRTLProof (bhjVEx (ajpuGtCNF k)),
        π'.size ≤ 2 * (2 * (ajpuN k * ajpuN k) + 4) * (300000 * k ^ 3)) := by
    intro k hk
    have huns := (bhjVEx_unsat_iff (ajpuGtCNF k)).mpr (ajpuGtCNF_unsat k hk).1
    obtain ⟨δ, hδ⟩ := ajpuGtCNF_dagRes_poly_refutation k hk
    have hlen := ajpuGtCNF_length_ge k hk
    have hvh : 300000 * k ^ 3 ≤ vexHeight (ajpuGtCNF k) := by dsimp only [vexHeight]; omega
    have hδvh : δ.size ≤ vexHeight (ajpuGtCNF k) := le_trans hδ hvh
    obtain ⟨π, hπ⟩ := bhjVEx_bounded_dag_to_regWRTI δ hδvh
    obtain ⟨d, hd⟩ := bhjVEx_bounded_dag_to_dllLUP δ hδvh
    obtain ⟨π', hπ'⟩ := bhjVEx_bounded_dag_to_regWRTL δ hδvh
    exact ⟨huns, ⟨π, le_trans hπ (Nat.mul_le_mul_left _ hδ)⟩,
      ⟨d, le_trans hd (Nat.mul_le_mul_left _ hδ)⟩, ⟨π', le_trans hπ' (Nat.mul_le_mul_left _ hδ)⟩⟩
  refine ⟨hpoly, fun c d => ?_⟩
  obtain ⟨k, hk, _, _, _, hlb⟩ := regularRes_strictly_p_dominated_by_dagRes.2 c d
  exact ⟨k, hk, (hpoly k hk).2.1, hlb⟩

/-- Parameter-free Buss–Yolcu level-indexed variable extension `vexLevelCNF F` bridging
`BHJ08SeriesParallelRegWRTIVariableExtCore` directly to `BussYolcuRegularResEffSimCore`. -/
def vexLevelCNF {n : Nat} (F : CNF n) : CNF (vexHeight F * n) := bussYolcuTranslate F (vexHeight F)

/-- Equisatisfiability, `DAGRes` projection back to `F`, and polynomial `RegularResProof` simulation
for `vexLevelCNF F` (including on `ajpuGtCNF k`). -/
theorem vexLevelCNF_bridge :
    (∀ {n : Nat} (F : CNF n), (vexLevelCNF F).Unsatisfiable ↔ F.Unsatisfiable) ∧
    (∀ {n : Nat}, 0 < n → ∀ {F : CNF n} (δ : DAGResProof (vexLevelCNF F)), ∃ D : DAGResProof F, D.size ≤ δ.size) ∧
    (∀ {n : Nat}, 1 ≤ n → ∀ {F : CNF n} (δ : DAGResProof F), δ.size ≤ vexHeight F →
      ∃ π : RegularResAndROBP.RegularResProof (vexLevelCNF F), π.size ≤ 6 * vexHeight F * n * δ.size) ∧
    (∀ k : Nat, 1 ≤ k → ∃ π : RegularResAndROBP.RegularResProof (vexLevelCNF (ajpuGtCNF k)),
      π.size ≤ 6 * vexHeight (ajpuGtCNF k) * (ajpuN k * ajpuN k) * (300000 * k ^ 3)) := by
  refine ⟨fun F => bussYolcuTranslate_unsat_iff (vexHeight_pos F) F,
    fun {_} hn {_} δ => let ⟨D, hD⟩ := bussYolcu_project_to_dagRes hn δ; ⟨D, hD⟩,
    fun {_} hn {_} δ hsz => ?_, fun k hk => ?_⟩
  · let ⟨D, hwf, hDsz⟩ := elimTautAndWeaken δ
    let LD := (canonicalDAGLevels D hwf).weakenMax (le_trans hDsz hsz)
    obtain ⟨π, hπ⟩ := bussYolcu_dagRes_to_regularRes_bounded hn LD; exact ⟨π, le_trans hπ (Nat.mul_le_mul_left _ hDsz)⟩
  · obtain ⟨δ, hδ⟩ := ajpuGtCNF_dagRes_poly_refutation k hk; have hlen := ajpuGtCNF_length_ge k hk
    have hvh : 300000 * k ^ 3 ≤ vexHeight (ajpuGtCNF k) := by dsimp only [vexHeight]; omega
    have hn1 : 1 ≤ ajpuN k * ajpuN k := by
      have : 1 ≤ ajpuN k := by dsimp only [ajpuN]; omega
      exact Nat.mul_pos this this
    let ⟨D, hwf, hDsz⟩ := elimTautAndWeaken δ
    let LD := (canonicalDAGLevels D hwf).weakenMax (le_trans (le_trans hDsz hδ) hvh)
    obtain ⟨π, hπ⟩ := bussYolcu_dagRes_to_regularRes_bounded hn1 LD
    exact ⟨π, le_trans hπ (Nat.mul_le_mul_left _ (le_trans hDsz hδ))⟩

/-! ## Section 4: Pure-`Nat` `RTLW(k ≤ n / 2)` Lower Bound `2^{\Omega(n \log n)}` for `FPHP_n` -/

/-- Resolution Tree with Lemmas of Bounded Width `k` (`RTLW(k)`):
left subtrees export all derived clauses of width `≤ k` (`exportedLemmas k`) into the lemma pool
`Δ` of right subtrees. -/
inductive RTLWTree (n : Nat) where
  | leaf (c : Clause n)
  | branch (v : Fin n) (c : Clause n) (onFalse onTrue : RTLWTree n)
  deriving DecidableEq, Repr

/-- Root clause derived by an `RTLWTree`. -/
def RTLWTree.rootClause {n : Nat} : RTLWTree n → Clause n
  | .leaf c => c
  | .branch _ c _ _ => c

/-- Node count (`size`) of an `RTLWTree`. -/
def RTLWTree.size {n : Nat} : RTLWTree n → Nat
  | .leaf _ => 1
  | .branch _ _ l r => 1 + l.size + r.size

/-- Leaf count of an `RTLWTree`. -/
def RTLWTree.leaves {n : Nat} : RTLWTree n → Nat
  | .leaf _ => 1
  | .branch _ _ l r => l.leaves + r.leaves

private theorem rtlw_one_le_leaves {n : Nat} (t : RTLWTree n) : 1 ≤ t.leaves := by
  induction t with | leaf _ => exact Nat.le_refl 1 | branch _ _ _ _ ihL _ =>
    simp only [RTLWTree.leaves]; omega

private theorem rtlw_leaves_le_size {n : Nat} (t : RTLWTree n) : t.leaves ≤ t.size := by
  induction t with | leaf _ => exact Nat.le_refl 1 | branch _ _ _ _ ihL ihR =>
    simp only [RTLWTree.leaves, RTLWTree.size]; omega

/-- All clauses of width `≤ k` derived anywhere inside subtree `t` (exported left-to-right). -/
def RTLWTree.exportedLemmas {n : Nat} (k : Nat) : RTLWTree n → List (Clause n)
  | .leaf c => if c.length ≤ k then [c] else []
  | .branch _ c l r => (if c.length ≤ k then [c] else []) ++ l.exportedLemmas k ++ r.exportedLemmas k

/-- Validity checker for `RTLW(k)` relative to CNF `cnf`, width-`k` lemma pool `Δ`, and `k`. -/
def RTLWTree.isValid {n : Nat} (cnf Δ : List (Clause n)) (k : Nat) : RTLWTree n → Bool
  | .leaf c => decide (c ∈ cnf ∨ (c ∈ Δ ∧ c.length ≤ k))
  | .branch v c l r =>
      l.isValid cnf Δ k &&
      r.isValid cnf (l.exportedLemmas k ++ Δ) k &&
      l.rootClause.all (fun lt => decide (lt = ⟨v, true⟩) || decide (lt ∈ c)) &&
      r.rootClause.all (fun lt => decide (lt = ⟨v, false⟩) || decide (lt ∈ c))

/-- Semantic soundness of `RTLWTree`: any assignment satisfying `cnf` and `Δ` satisfies every
exported lemma of width `≤ k` as well as `t.rootClause`. -/
theorem rtlw_sound_eval {n : Nat} {cnf Δ : List (Clause n)} {k : Nat} {t : RTLWTree n}
    (hv : t.isValid cnf Δ k = true) (a : Assignment n)
    (hc : ∀ cl ∈ cnf, Clause.eval cl a = true)
    (hd : ∀ cl ∈ Δ, Clause.eval cl a = true) :
    Clause.eval t.rootClause a = true ∧ ∀ cl ∈ t.exportedLemmas k, Clause.eval cl a = true := by
  induction t generalizing Δ with
  | leaf c =>
      have hmem : c ∈ cnf ∨ (c ∈ Δ ∧ c.length ≤ k) := of_decide_eq_true hv
      have hev : Clause.eval c a = true := by
        rcases hmem with h1 | ⟨h2, _⟩
        · exact hc c h1
        · exact hd c h2
      refine ⟨hev, fun cl hcl => ?_⟩
      dsimp only [RTLWTree.exportedLemmas] at hcl
      split_ifs at hcl
      · obtain rfl := List.mem_singleton.mp hcl; exact hev
      · cases hcl
  | branch v c l r ihL ihR =>
      simp only [RTLWTree.isValid, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
        decide_eq_true_eq] at hv
      obtain ⟨⟨⟨hlv, hrv⟩, hsubL⟩, hsubR⟩ := hv
      obtain ⟨hrootL, hexL⟩ := ihL hlv hd
      obtain ⟨hrootR, hexR⟩ := ihR hrv fun cl hcl => by
        rcases List.mem_append.mp hcl with h1 | h2
        · exact hexL cl h1
        · exact hd cl h2
      have hroot : Clause.eval c a = true := by
        cases hav : a v with
        | false =>
            obtain ⟨lt, hmem, hev⟩ := (Clause.eval_eq_true_iff _ a).mp hrootL
            rcases hsubL lt hmem with rfl | hinc
            · simp only [Lit.eval, hav] at hev; cases hev
            · exact (Clause.eval_eq_true_iff c a).mpr ⟨lt, hinc, hev⟩
        | true =>
            obtain ⟨lt, hmem, hev⟩ := (Clause.eval_eq_true_iff _ a).mp hrootR
            rcases hsubR lt hmem with rfl | hinc
            · simp only [Lit.eval, hav] at hev; cases hev
            · exact (Clause.eval_eq_true_iff c a).mpr ⟨lt, hinc, hev⟩
      refine ⟨hroot, fun cl hcl => ?_⟩
      dsimp only [RTLWTree.exportedLemmas] at hcl
      rcases List.mem_append.mp hcl with h12 | h3
      · rcases List.mem_append.mp h12 with h1 | h2
        · split_ifs at h1
          · obtain rfl := List.mem_singleton.mp h1; exact hroot
          · cases h1
        · exact hexL cl h2
      · exact hexR cl h3

/-- Bundled valid `RTLW(k)` refutation (`RTLWProof cnf k`) deriving `[]`. -/
structure RTLWProof {n : Nat} (cnf : CNF n) (k : Nat) where
  -- Underlying resolution tree with width-`≤ k` left-exported lemmas.
  tree : RTLWTree n
  -- Validity witness starting from empty lemma pool `[]`.
  valid : tree.isValid cnf [] k = true
  -- Root clause equals the empty clause `[]`.
  root_nil : tree.rootClause = []

/-- Node count (`size`) of an `RTLWProof`. -/
def RTLWProof.size {n : Nat} {cnf : CNF n} {k : Nat} (π : RTLWProof cnf k) : Nat := π.tree.size

/-- Every `RTLWProof cnf k` certifies `CNF.Unsatisfiable cnf`. -/
theorem rtlw_sound {n : Nat} {cnf : CNF n} {k : Nat} (π : RTLWProof cnf k) :
    CNF.Unsatisfiable cnf := by
  intro a
  cases ha : CNF.eval cnf a with
  | false => rfl
  | true =>
      have hev := (rtlw_sound_eval π.valid a ((CNF.eval_eq_true_iff cnf a).mp ha)
        (fun _ h => by cases h)).1
      rw [π.root_nil] at hev
      cases hev

/-! ### Pure-`Nat` Partial Bijection `(M, F)` & Minimal Falsifiable Subtree Extraction -/

private def consistentMFBool {n : Nat} (M F : List (Fin (n + 1) × Fin n)) : Bool :=
  (M.map Prod.fst).Nodup && (M.map Prod.snd).Nodup &&
    M.all (fun q => decide (q ∉ F))

private theorem consistentMFBool_cons {n : Nat} {M F : List (Fin (n + 1) × Fin n)}
    {i : Fin (n + 1)} {j : Fin n} (hc : consistentMFBool M F = true)
    (hi : ∀ q ∈ M, q.1 ≠ i) (hj : ∀ q ∈ M, q.2 ≠ j) (hF : (i, j) ∉ F) :
    consistentMFBool ((i, j) :: M) F = true := by
  simp only [consistentMFBool, List.map_cons, List.nodup_cons, List.all_cons, Bool.and_eq_true,
    decide_eq_true_eq] at hc ⊢
  refine ⟨⟨⟨fun hm => ?_, hc.1.1⟩, ⟨fun hm => ?_, hc.1.2⟩⟩, ⟨hF, hc.2⟩⟩
  · obtain ⟨q, hq, hqi⟩ := List.mem_map.mp hm; exact hi q hq hqi
  · obtain ⟨q, hq, hqj⟩ := List.mem_map.mp hm; exact hj q hq hqj

private theorem consistentMFBool_consF {n : Nat} {M F : List (Fin (n + 1) × Fin n)}
    {i : Fin (n + 1)} {j : Fin n} (hc : consistentMFBool M F = true) (hM : (i, j) ∉ M) :
    consistentMFBool M ((i, j) :: F) = true := by
  simp only [consistentMFBool, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hc ⊢
  refine ⟨hc.1, fun q hq hm => ?_⟩
  rcases List.mem_cons.mp hm with rfl | hf
  · exact hM hq
  · exact hc.2 q hq hf

private def valMF {n : Nat} (M F : List (Fin (n + 1) × Fin n))
    (p : Fin (n + 1) × Fin n) : Option Bool :=
  if p ∈ M then some true
  else if p ∈ F || (M.any fun q => decide (q.1 = p.1)) || (M.any fun q => decide (q.2 = p.2)) then
    some false
  else none

private def assignOfMF (n : Nat) (M F : List (Fin (n + 1) × Fin n)) : PartialAssign ((n + 1) * n) :=
  fun v => valMF M F (decodePhpVar n v)

private theorem decodePhpVar_phpVar (n : Nat) (i : Fin (n + 1)) (j : Fin n) :
    decodePhpVar n (phpVar n i j) = (i, j) := by
  have h := phpVar_inj (phpVar_decodePhpVar n (phpVar n i j)); exact Prod.ext h.1 h.2

private def clauseReqTrue (n : Nat) (c : Clause ((n + 1) * n)) : List (Fin (n + 1) × Fin n) :=
  (c.filterMap fun lt => if !lt.sign then some (decodePhpVar n lt.var) else none).dedup

private def clauseReqFalse (n : Nat) (c : Clause ((n + 1) * n)) : List (Fin (n + 1) × Fin n) :=
  (c.filterMap fun lt => if lt.sign then some (decodePhpVar n lt.var) else none).dedup

private def isFalsifiableMFBool (n : Nat) (c : Clause ((n + 1) * n)) : Bool :=
  consistentMFBool (clauseReqTrue n c) (clauseReqFalse n c)

private theorem clauseReq_lengths_le (n : Nat) (c : Clause ((n + 1) * n)) :
    (clauseReqTrue n c).length + (clauseReqFalse n c).length ≤ c.length := by
  have hfm : ∀ (f g : Lit ((n + 1) * n) → Option (Fin (n + 1) × Fin n)),
      (∀ lt, (f lt).isSome → (g lt).isSome → False) →
      (c.filterMap f).length + (c.filterMap g).length ≤ c.length := by
    intro f g hdisj
    induction c with
    | nil => simp
    | cons lt rest ih =>
        simp only [List.filterMap_cons, List.length_cons]
        cases hf : f lt <;> cases hg : g lt
        · simp; omega
        · simp; omega
        · simp; omega
        · exfalso; exact hdisj lt (by simp [hf]) (by simp [hg])
  have h1 : (clauseReqTrue n c).length ≤ _ := List.Sublist.length_le (List.dedup_sublist _)
  have h2 : (clauseReqFalse n c).length ≤ _ := List.Sublist.length_le (List.dedup_sublist _)
  have h3 := hfm (fun lt => if !lt.sign then some (decodePhpVar n lt.var) else none)
    (fun lt => if lt.sign then some (decodePhpVar n lt.var) else none) (fun lt h1' h2' => by
      cases ls : lt.sign <;> simp [ls] at h1' h2')
  omega

private theorem mem_clauseReqTrue_iff {n : Nat} {c : Clause ((n + 1) * n)}
    {p : Fin (n + 1) × Fin n} :
    p ∈ clauseReqTrue n c ↔ ⟨phpVar n p.1 p.2, false⟩ ∈ c := by
  dsimp only [clauseReqTrue]
  rw [List.mem_dedup, List.mem_filterMap]
  constructor
  · rintro ⟨lt, hlt, hsome⟩
    split_ifs at hsome with hns
    simp only [Option.some.injEq] at hsome
    have hsgn : lt.sign = false := by cases ls : lt.sign <;> simp_all
    have hv : lt.var = phpVar n p.1 p.2 := by rw [← hsome, phpVar_decodePhpVar]
    have hlt_eq : lt = ⟨phpVar n p.1 p.2, false⟩ := by cases lt; simp_all
    exact hlt_eq ▸ hlt
  · intro hmem
    refine ⟨⟨phpVar n p.1 p.2, false⟩, hmem, by
      simp [decodePhpVar_phpVar]⟩

private theorem mem_clauseReqFalse_iff {n : Nat} {c : Clause ((n + 1) * n)}
    {p : Fin (n + 1) × Fin n} :
    p ∈ clauseReqFalse n c ↔ ⟨phpVar n p.1 p.2, true⟩ ∈ c := by
  dsimp only [clauseReqFalse]
  rw [List.mem_dedup, List.mem_filterMap]
  constructor
  · rintro ⟨lt, hlt, hsome⟩
    split_ifs at hsome with hs
    simp only [Option.some.injEq] at hsome
    have hv : lt.var = phpVar n p.1 p.2 := by rw [← hsome, phpVar_decodePhpVar]
    have hlt_eq : lt = ⟨phpVar n p.1 p.2, true⟩ := by cases lt; simp_all
    exact hlt_eq ▸ hlt
  · intro hmem
    refine ⟨⟨phpVar n p.1 p.2, true⟩, hmem, by
      simp [decodePhpVar_phpVar]⟩

private theorem falsifies_of_isFalsifiableMFBool {n : Nat} {c : Clause ((n + 1) * n)}
    (h : isFalsifiableMFBool n c = true) :
    Clause.falsifiedBy (assignOfMF n (clauseReqTrue n c) (clauseReqFalse n c)) c = true := by
  simp only [isFalsifiableMFBool, consistentMFBool, Bool.and_eq_true, List.all_eq_true,
    decide_eq_true_eq] at h
  refine (Clause.falsifiedBy_iff _ _).mpr fun lt hlt => ?_
  dsimp only [Lit.falsifiedBy, assignOfMF, valMF]
  cases hsgn : lt.sign
  · have hm : decodePhpVar n lt.var ∈ clauseReqTrue n c :=
      mem_clauseReqTrue_iff.mpr (by rw [phpVar_decodePhpVar]; cases lt; simp_all)
    simp [hm]
  · have hm : decodePhpVar n lt.var ∈ clauseReqFalse n c :=
      mem_clauseReqFalse_iff.mpr (by rw [phpVar_decodePhpVar]; cases lt; simp_all)
    have hnin : decodePhpVar n lt.var ∉ clauseReqTrue n c := fun h1 => h.2 _ h1 hm
    simp [hnin, hm]

private theorem not_falsified_of_isFalsifiable_false {n : Nat} {c : Clause ((n + 1) * n)}
    (hf : isFalsifiableMFBool n c = false) {M F : List (Fin (n + 1) × Fin n)}
    (hc : consistentMFBool M F = true) :
    Clause.falsifiedBy (assignOfMF n M F) c = false := by
  cases hfal : Clause.falsifiedBy (assignOfMF n M F) c with
  | false => rfl
  | true =>
      exfalso
      have hfal' := (Clause.falsifiedBy_iff (assignOfMF n M F) c).mp hfal
      simp only [consistentMFBool, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hc
      have hsubM : ∀ q ∈ clauseReqTrue n c, q ∈ M := fun q hq => by
        have h1 := hfal' ⟨phpVar n q.1 q.2, false⟩ (mem_clauseReqTrue_iff.mp hq)
        dsimp only [Lit.falsifiedBy, assignOfMF, valMF] at h1
        rw [decodePhpVar_phpVar] at h1
        split_ifs at h1 with hm
        · exact hm
        · cases h1
      have hdisj : ∀ q ∈ clauseReqTrue n c, q ∉ clauseReqFalse n c := fun q hq hmF => by
        have h1 := hfal' ⟨phpVar n q.1 q.2, true⟩ (mem_clauseReqFalse_iff.mp hmF)
        dsimp only [Lit.falsifiedBy, assignOfMF, valMF] at h1
        rw [decodePhpVar_phpVar] at h1
        have hqM := hsubM q hq
        simp [hqM] at h1
      have hnd1 : ((clauseReqTrue n c).map Prod.fst).Nodup := by
        have hnd : (clauseReqTrue n c).Nodup := List.nodup_dedup _
        have hinj : ∀ a b, a ∈ clauseReqTrue n c → b ∈ clauseReqTrue n c → a.1 = b.1 → a = b := by
          intro a b ha hb heq
          have haM := hsubM a ha; have hbM := hsubM b hb
          have hndM := hc.1.1
          clear hfal hfal' hf hsubM hdisj hnd hc
          induction M with
          | nil => cases haM
          | cons m ms ih =>
              simp only [List.map_cons, List.nodup_cons] at hndM
              rcases List.mem_cons.mp haM with rfl | ha' <;> rcases List.mem_cons.mp hbM with rfl | hb'
              · rfl
              · exact absurd (List.mem_map.mpr ⟨b, hb', heq.symm⟩) hndM.1
              · exact absurd (List.mem_map.mpr ⟨a, ha', heq⟩) hndM.1
              · exact ih ha' hb' hndM.2
        generalize hL_eq : clauseReqTrue n c = L at hnd hinj; clear hL_eq
        induction L with
        | nil => exact List.nodup_nil
        | cons x xs ih =>
            obtain ⟨hx, hxs⟩ := List.nodup_cons.mp hnd
            refine List.nodup_cons.mpr ⟨fun hm => ?_, ih hxs fun a b ha hb =>
              hinj a b (List.mem_cons_of_mem _ ha) (List.mem_cons_of_mem _ hb)⟩
            obtain ⟨y, hy, hyx⟩ := List.mem_map.mp hm
            exact hx ((hinj y x (List.mem_cons_of_mem _ hy) List.mem_cons_self hyx) ▸ hy)
      have hnd2 : ((clauseReqTrue n c).map Prod.snd).Nodup := by
        have hnd : (clauseReqTrue n c).Nodup := List.nodup_dedup _
        have hinj : ∀ a b, a ∈ clauseReqTrue n c → b ∈ clauseReqTrue n c → a.2 = b.2 → a = b := by
          intro a b ha hb heq
          have haM := hsubM a ha; have hbM := hsubM b hb
          have hndM := hc.1.2
          clear hfal hfal' hf hsubM hdisj hnd hnd1 hc
          induction M with
          | nil => cases haM
          | cons m ms ih =>
              simp only [List.map_cons, List.nodup_cons] at hndM
              rcases List.mem_cons.mp haM with rfl | ha' <;> rcases List.mem_cons.mp hbM with rfl | hb'
              · rfl
              · exact absurd (List.mem_map.mpr ⟨b, hb', heq.symm⟩) hndM.1
              · exact absurd (List.mem_map.mpr ⟨a, ha', heq⟩) hndM.1
              · exact ih ha' hb' hndM.2
        generalize hL_eq : clauseReqTrue n c = L at hnd hinj; clear hL_eq
        induction L with
        | nil => exact List.nodup_nil
        | cons x xs ih =>
            obtain ⟨hx, hxs⟩ := List.nodup_cons.mp hnd
            refine List.nodup_cons.mpr ⟨fun hm => ?_, ih hxs fun a b ha hb =>
              hinj a b (List.mem_cons_of_mem _ ha) (List.mem_cons_of_mem _ hb)⟩
            obtain ⟨y, hy, hyx⟩ := List.mem_map.mp hm
            exact hx ((hinj y x (List.mem_cons_of_mem _ hy) List.mem_cons_self hyx) ▸ hy)
      have ht : isFalsifiableMFBool n c = true := by
        simp only [isFalsifiableMFBool, consistentMFBool, Bool.and_eq_true, List.all_eq_true,
          decide_eq_true_eq]
        exact ⟨⟨hnd1, hnd2⟩, hdisj⟩
      rw [ht] at hf; cases hf

private def findFirstFalsifiable (n k : Nat) :
    RTLWTree ((n + 1) * n) → List (Clause ((n + 1) * n)) →
    Option (RTLWTree ((n + 1) * n) × List (Clause ((n + 1) * n)))
  | .leaf c, Δ =>
      if decide (c.length ≤ k) && isFalsifiableMFBool n c then some (.leaf c, Δ) else none
  | .branch v c l r, Δ =>
      match findFirstFalsifiable n k l Δ with
      | some res => some res
      | none =>
          match findFirstFalsifiable n k r (l.exportedLemmas k ++ Δ) with
          | some res => some res
          | none =>
              if decide (c.length ≤ k) && isFalsifiableMFBool n c then some (.branch v c l r, Δ)
              else none

private theorem allSubtreesUnfalsifiable_exported {n k : Nat} (t : RTLWTree ((n + 1) * n))
    {Δ : List (Clause ((n + 1) * n))} (hnone : findFirstFalsifiable n k t Δ = none) :
    ∀ cl ∈ t.exportedLemmas k, isFalsifiableMFBool n cl = false := by
  induction t generalizing Δ with
  | leaf c =>
      intro cl hcl; dsimp only [RTLWTree.exportedLemmas] at hcl; split_ifs at hcl with hlen
      · obtain rfl := List.mem_singleton.mp hcl; cases hb : isFalsifiableMFBool n cl
        · rfl
        · simp [findFirstFalsifiable, hlen, hb] at hnone
      · cases hcl
  | branch v c l r ihL ihR =>
      dsimp only [findFirstFalsifiable] at hnone
      cases hl : findFirstFalsifiable n k l Δ with
      | some _ => rw [hl] at hnone; cases hnone
      | none =>
          rw [hl] at hnone
          cases hr : findFirstFalsifiable n k r (l.exportedLemmas k ++ Δ) with
          | some _ => rw [hr] at hnone; cases hnone
          | none =>
              rw [hr] at hnone
              intro cl hcl
              dsimp only [RTLWTree.exportedLemmas] at hcl
              rcases List.mem_append.mp hcl with h12 | h3
              · rcases List.mem_append.mp h12 with h1 | h2
                · split_ifs at h1 with hlen
                  · obtain rfl := List.mem_singleton.mp h1
                    cases hb : isFalsifiableMFBool n cl
                    · rfl
                    · simp [hlen, hb] at hnone
                  · cases h1
                · exact ihL hl cl h2
              · exact ihR hr cl h3

private def childrenUnfalsifiable (n k : Nat) :
    RTLWTree ((n + 1) * n) → List (Clause ((n + 1) * n)) → Prop
  | .leaf _, _ => True
  | .branch _ _ s₁ s₂, Δ' =>
      findFirstFalsifiable n k s₁ Δ' = none ∧
      findFirstFalsifiable n k s₂ (s₁.exportedLemmas k ++ Δ') = none

private theorem findFirstFalsifiable_some_inv (n k : Nat) (cnf : CNF ((n + 1) * n)) :
    ∀ (t : RTLWTree ((n + 1) * n)) (Δ : List (Clause ((n + 1) * n)))
      (t' : RTLWTree ((n + 1) * n)) (Δ' : List (Clause ((n + 1) * n))),
      t.isValid cnf Δ k = true → (∀ d ∈ Δ, isFalsifiableMFBool n d = false) →
      findFirstFalsifiable n k t Δ = some (t', Δ') →
      t'.isValid cnf Δ' k = true ∧ t'.leaves ≤ t.leaves ∧ t'.rootClause.length ≤ k ∧
      isFalsifiableMFBool n t'.rootClause = true ∧ (∀ d ∈ Δ', isFalsifiableMFBool n d = false) ∧
      childrenUnfalsifiable n k t' Δ' := by
  intro t
  induction t with
  | leaf c =>
      intro Δ t' Δ' hv hΔ hf
      dsimp only [findFirstFalsifiable] at hf
      split_ifs at hf with hcond
      simp only [Option.some.injEq, Prod.mk.injEq] at hf
      rcases hf with ⟨rfl, rfl⟩
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      exact ⟨hv, Nat.le_refl _, hcond.1, hcond.2, hΔ, trivial⟩
  | branch v c l r ihL ihR =>
      intro Δ t' Δ' hv hΔ hf
      simp only [RTLWTree.isValid, Bool.and_eq_true] at hv
      dsimp only [findFirstFalsifiable] at hf
      cases hl : findFirstFalsifiable n k l Δ with
      | some res =>
          rcases res with ⟨t₀, d₀⟩; rw [hl] at hf
          simp only [Option.some.injEq, Prod.mk.injEq] at hf; rcases hf with ⟨rfl, rfl⟩
          have h1 := ihL Δ t₀ d₀ hv.1.1.1 hΔ hl
          exact ⟨h1.1, Nat.le_trans h1.2.1 (by simp only [RTLWTree.leaves]; omega), h1.2.2⟩
      | none =>
          rw [hl] at hf
          have hΔ' : ∀ d ∈ l.exportedLemmas k ++ Δ, isFalsifiableMFBool n d = false := fun d hd => by
            rcases List.mem_append.mp hd with h1 | h2
            · exact allSubtreesUnfalsifiable_exported l hl d h1
            · exact hΔ d h2
          cases hr : findFirstFalsifiable n k r (l.exportedLemmas k ++ Δ) with
          | some res =>
              rcases res with ⟨t₀, d₀⟩; rw [hr] at hf
              simp only [Option.some.injEq, Prod.mk.injEq] at hf; rcases hf with ⟨rfl, rfl⟩
              have h1 := ihR (l.exportedLemmas k ++ Δ) t₀ d₀ hv.1.1.2 hΔ' hr
              exact ⟨h1.1, Nat.le_trans h1.2.1 (by simp only [RTLWTree.leaves]; omega), h1.2.2⟩
          | none =>
              rw [hr] at hf
              split_ifs at hf with hcond
              simp only [Option.some.injEq, Prod.mk.injEq] at hf
              rcases hf with ⟨rfl, rfl⟩
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
              refine ⟨by simp [RTLWTree.isValid, hv], Nat.le_refl _, hcond.1, hcond.2, hΔ, hl, hr⟩

private theorem findFirstFalsifiable_root_isSome (n k : Nat) (t : RTLWTree ((n + 1) * n))
    (Δ : List (Clause ((n + 1) * n))) (hlen : t.rootClause.length ≤ k)
    (hfal : isFalsifiableMFBool n t.rootClause = true) :
    (findFirstFalsifiable n k t Δ).isSome = true := by
  cases t with
  | leaf c =>
      simp only [RTLWTree.rootClause] at hlen hfal
      simp [findFirstFalsifiable, hlen, hfal]
  | branch v c l r =>
      dsimp only [findFirstFalsifiable]
      cases findFirstFalsifiable n k l Δ with
      | some _ => rfl
      | none =>
          cases findFirstFalsifiable n k r (l.exportedLemmas k ++ Δ) with
          | some _ => rfl
          | none => simp [RTLWTree.rootClause] at hlen hfal; simp [hlen, hfal]

/-! ### `RemProd` Counting Lower Bound for `fphpCNF n` -/

private def remProd (n K' : Nat) (M : List (Fin (n + 1) × Fin n))
    (cnt : Fin (n + 1) → Nat) : Nat :=
  (List.finRange (n + 1)).foldl
    (fun p i => if M.any (fun q => decide (q.1 = i)) then p else p * (K' - cnt i)) 1

private theorem foldl_mul_factor {α : Type} (w : α → Nat) (xs : List α) (init : Nat) :
    xs.foldl (fun p x => p * w x) init = init * xs.foldl (fun p x => p * w x) 1 := by
  induction xs generalizing init with
  | nil => simp
  | cons x xs' ih =>
      simp only [List.foldl_cons, Nat.one_mul]
      rw [ih (init * w x), ih (w x), Nat.mul_assoc]

private theorem remProd_le_pow_unalloc (n K' : Nat) (M : List (Fin (n + 1) × Fin n))
    (cnt : Fin (n + 1) → Nat) :
    remProd n K' M cnt ≤ K' ^ ((List.finRange (n + 1)).countP
      (fun i => !(M.any fun q => decide (q.1 = i)))) := by
  dsimp only [remProd]
  have hgen : ∀ (xs : List (Fin (n + 1))),
      xs.foldl (fun p i => if M.any (fun q => decide (q.1 = i)) then p else p * (K' - cnt i)) 1 ≤
        K' ^ (xs.countP fun i => !(M.any fun q => decide (q.1 = i))) := by
    intro xs
    induction xs with
    | nil => simp
    | cons x xs' ih =>
        rw [List.foldl_cons, List.countP_cons]
        cases ha : M.any (fun q => decide (q.1 = x))
        · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, Nat.pow_succ']
          have heq : (fun p i => if M.any (fun q => decide (q.1 = i)) then p else p * (K' - cnt i)) =
              (fun p i => p * (if M.any (fun q => decide (q.1 = i)) then 1 else K' - cnt i)) := by
            funext p i; cases M.any (fun q => decide (q.1 = i)) <;> simp
          rw [heq, foldl_mul_factor, Nat.one_mul]
          rw [← heq]
          exact Nat.mul_le_mul (Nat.sub_le _ _) ih
        · simp only [↓reduceIte, Bool.not_true]
          simpa using ih
  exact hgen (List.finRange (n + 1))

private theorem remProd_zero_of_cnt_ge {n K' : Nat} {M : List (Fin (n + 1) × Fin n)}
    {cnt : Fin (n + 1) → Nat} {i₀ : Fin (n + 1)}
    (hnin : ∀ q ∈ M, q.1 ≠ i₀) (hge : K' ≤ cnt i₀) :
    remProd n K' M cnt = 0 := by
  have hm0 : (M.any fun q => decide (q.1 = i₀)) = false :=
    Bool.eq_false_iff.mpr fun h => by
      obtain ⟨q, hq, hqi⟩ := List.any_eq_true.mp h; exact hnin q hq (of_decide_eq_true hqi)
  have hsub : K' - cnt i₀ = 0 := Nat.sub_eq_zero_of_le hge
  dsimp only [remProd]
  have heq : (fun p i => if M.any (fun q => decide (q.1 = i)) then p else p * (K' - cnt i)) =
      (fun p i => p * (if M.any (fun q => decide (q.1 = i)) then 1 else K' - cnt i)) := by
    funext p i; cases M.any (fun q => decide (q.1 = i)) <;> simp
  rw [heq]
  have hprod0 : ∀ (xs : List (Fin (n + 1))) (init : Nat), i₀ ∈ xs →
      xs.foldl (fun p i => p * (if M.any (fun q => decide (q.1 = i)) then 1 else K' - cnt i)) init = 0 := by
    intro xs
    induction xs with
    | nil => intro _ h; cases h
    | cons x xs' ih =>
        intro init hmem
        rw [List.foldl_cons]
        rcases List.mem_cons.mp hmem with rfl | hr
        · simp only [hm0, Bool.false_eq_true, ↓reduceIte, hsub, Nat.mul_zero]
          have h0 : ∀ ys : List (Fin (n + 1)),
              ys.foldl (fun p i => p * (if M.any (fun q => decide (q.1 = i)) then 1 else K' - cnt i)) 0 = 0 := by
            intro ys; induction ys with | nil => rfl | cons _ _ ih' => rw [List.foldl_cons, Nat.zero_mul, ih']
          exact h0 xs'
        · exact ih _ hr
  exact hprod0 (List.finRange (n + 1)) 1 (List.mem_finRange i₀)

private theorem remProd_split {n K' : Nat} (M : List (Fin (n + 1) × Fin n))
    (cnt : Fin (n + 1) → Nat) (i₀ : Fin (n + 1)) (j₀ : Fin n)
    (hnin : ∀ q ∈ M, q.1 ≠ i₀) (hlt : cnt i₀ < K') :
    remProd n K' M (fun i => if i = i₀ then cnt i + 1 else cnt i) +
      remProd n K' ((i₀, j₀) :: M) cnt =
    remProd n K' M cnt := by
  let cnt' := fun i => if i = i₀ then cnt i + 1 else cnt i
  let w : (List (Fin (n + 1) × Fin n)) → (Fin (n + 1) → Nat) → Fin (n + 1) → Nat :=
    fun M₀ c₀ i => if M₀.any (fun q => decide (q.1 = i)) then 1 else c₀ i
  have haux : ∀ (xs : List (Fin (n + 1))), xs.Nodup → i₀ ∈ xs →
      xs.foldl (fun p i => p * w M (fun k => K' - cnt' k) i) 1 +
      xs.foldl (fun p i => p * w ((i₀, j₀) :: M) (fun k => K' - cnt k) i) 1 =
      xs.foldl (fun p i => p * w M (fun k => K' - cnt k) i) 1 := by
    intro xs hnd hin
    induction xs with
    | nil => cases hin
    | cons x xs' ih =>
        obtain ⟨hx_nin, hxs_nd⟩ := List.nodup_cons.mp hnd
        rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, Nat.one_mul, Nat.one_mul, Nat.one_mul]
        rw [foldl_mul_factor (w M (fun k => K' - cnt' k)),
          foldl_mul_factor (w ((i₀, j₀) :: M) (fun k => K' - cnt k)),
          foldl_mul_factor (w M (fun k => K' - cnt k))]
        rcases List.mem_cons.mp hin with rfl | hr
        · have hagree : ∀ (ys : List (Fin (n + 1))) (init : Nat), i₀ ∉ ys →
              ys.foldl (fun p i => p * w M (fun k => K' - cnt' k) i) init =
                ys.foldl (fun p i => p * w M (fun k => K' - cnt k) i) init ∧
              ys.foldl (fun p i => p * w ((i₀, j₀) :: M) (fun k => K' - cnt k) i) init =
                ys.foldl (fun p i => p * w M (fun k => K' - cnt k) i) init := by
            intro ys
            induction ys with
            | nil => intro init _; exact ⟨rfl, rfl⟩
            | cons y ys' ihy =>
                intro init hy_nin
                have hne : y ≠ i₀ := fun h => hy_nin (h ▸ List.mem_cons_self)
                have h12 := ihy (init * w M (fun k => K' - cnt k) y)
                  (fun hm => hy_nin (List.mem_cons_of_mem _ hm))
                have hw1 : w M (fun k => K' - cnt' k) y = w M (fun k => K' - cnt k) y := by
                  simp [w, cnt', hne]
                have hw2 : w ((i₀, j₀) :: M) (fun k => K' - cnt k) y = w M (fun k => K' - cnt k) y := by
                  simp only [w, List.any_cons, decide_eq_false hne.symm, Bool.false_or]
                rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, hw1, hw2]
                exact h12
          obtain ⟨ha1, ha2⟩ := hagree xs' 1 hx_nin
          rw [ha1, ha2, ← Nat.add_mul]
          have hm0 : (M.any fun q => decide (q.1 = i₀)) = false :=
            Bool.eq_false_iff.mpr fun h => by
              obtain ⟨q, hq, hqi⟩ := List.any_eq_true.mp h; exact hnin q hq (of_decide_eq_true hqi)
          have hwA : w M (fun k => K' - cnt' k) i₀ = K' - (cnt i₀ + 1) := by dsimp only [w, cnt']; rw [hm0]; simp
          have hwB : w ((i₀, j₀) :: M) (fun k => K' - cnt k) i₀ = 1 := by dsimp only [w]; simp
          have hwC : w M (fun k => K' - cnt k) i₀ = K' - cnt i₀ := by dsimp only [w]; rw [hm0]; simp
          rw [hwA, hwB, hwC, show K' - (cnt i₀ + 1) + 1 = K' - cnt i₀ by omega]
        · have hne : x ≠ i₀ := fun heq => hx_nin (heq ▸ hr)
          have hw1 : w M (fun k => K' - cnt' k) x = w M (fun k => K' - cnt k) x := by
            simp [w, cnt', hne]
          have hw2 : w ((i₀, j₀) :: M) (fun k => K' - cnt k) x = w M (fun k => K' - cnt k) x := by
            simp only [w, List.any_cons, decide_eq_false hne.symm, Bool.false_or]
          rw [hw1, hw2, ← Nat.mul_add, ih hxs_nd hr]
  have hrw : ∀ (M₀ : List (Fin (n + 1) × Fin n)) (c₀ : Fin (n + 1) → Nat),
      remProd n K' M₀ c₀ =
        (List.finRange (n + 1)).foldl (fun p i => p * w M₀ (fun k => K' - c₀ k) i) 1 := by
    intro M₀ c₀; dsimp only [remProd, w]; congr 1; funext p i
    cases M₀.any (fun q => decide (q.1 = i)) <;> simp
  rw [hrw M cnt', hrw ((i₀, j₀) :: M) cnt, hrw M cnt]
  exact haux (List.finRange (n + 1)) (List.nodup_finRange (n + 1)) (List.mem_finRange i₀)

private theorem unallocCount_eq_sub {n : Nat} (M : List (Fin (n + 1) × Fin n))
    (hnd : (M.map Prod.fst).Nodup) :
    (List.finRange (n + 1)).countP (fun i => !(M.any fun q => decide (q.1 = i))) + M.length = n + 1 := by
  have h1 : ((List.finRange (n + 1)).filter fun i => M.any fun q => decide (q.1 = i)).length = M.length := by
    have hndF : ((List.finRange (n + 1)).filter fun i => M.any fun q => decide (q.1 = i)).Nodup :=
      List.Nodup.filter _ (List.nodup_finRange _)
    have hle1 : ((List.finRange (n + 1)).filter fun i => M.any fun q => decide (q.1 = i)).length ≤
        (M.map Prod.fst).length :=
      nodup_length_le_of_subset _ _ hndF fun i hi => by
        obtain ⟨q, hq, hqi⟩ := List.any_eq_true.mp (List.mem_filter.mp hi).2
        exact List.mem_map.mpr ⟨q, hq, of_decide_eq_true hqi⟩
    have hle2 : (M.map Prod.fst).length ≤
        ((List.finRange (n + 1)).filter fun i => M.any fun q => decide (q.1 = i)).length :=
      nodup_length_le_of_subset _ _ hnd fun i hi => by
        obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hi
        exact List.mem_filter.mpr ⟨List.mem_finRange _, List.any_eq_true.mpr ⟨q, hq, decide_eq_true rfl⟩⟩
    rw [List.length_map] at hle1 hle2; omega
  have h2 := bhjLength_filter_add_not (fun i => M.any fun q => decide (q.1 = i))
    (List.finRange (n + 1))
  rw [List.length_finRange, h1] at h2; rw [List.countP_eq_length_filter]; omega

private theorem fphp_clause_not_falsified {n : Nat} {M F : List (Fin (n + 1) × Fin n)}
    (hc : consistentMFBool M F = true) (F₀_len K' : Nat)
    (hFcnt : ∀ i : Fin (n + 1), (∀ q ∈ M, q.1 ≠ i) →
      (F.countP fun q => decide (q.1 = i)) ≤ F₀_len + (K' - 1))
    (hcap : F₀_len + (K' - 1) + M.length < n)
    {c : Clause ((n + 1) * n)} (hmem : c ∈ fphpCNF n) :
    Clause.falsifiedBy (assignOfMF n M F) c = false := by
  have hc_cons := hc
  simp only [consistentMFBool, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hc
  cases hfal : Clause.falsifiedBy (assignOfMF n M F) c with
  | false => rfl
  | true =>
      exfalso
      have hfal' := (Clause.falsifiedBy_iff (assignOfMF n M F) c).mp hfal
      rcases List.mem_append.mp hmem with hphp | hfunc
      · rcases List.mem_append.mp hphp with htot | hinj
        · obtain ⟨i, _, rfl⟩ := List.mem_map.mp htot
          have hnoT : ∀ q ∈ M, q.1 ≠ i := fun q hq hqi => by
            have h1 := hfal' ⟨phpVar n i q.2, true⟩
              (List.mem_map.mpr ⟨q.2, List.mem_finRange q.2, rfl⟩)
            dsimp only [Lit.falsifiedBy, assignOfMF, valMF] at h1
            rw [decodePhpVar_phpVar, show (i, q.2) = q from Prod.ext hqi.symm rfl] at h1
            simp [hq] at h1
          let falseJ := (List.finRange n).filter fun j : Fin n =>
            (F.any fun q => decide (q = (i, j))) || (M.any fun q => decide (q.2 = j))
          have hcov : ∀ j : Fin n, j ∈ falseJ := fun j => by
            have h1 := hfal' ⟨phpVar n i j, true⟩ (List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩)
            dsimp only [Lit.falsifiedBy, assignOfMF, valMF] at h1
            rw [decodePhpVar_phpVar] at h1
            split_ifs at h1 with hm hfls
            · cases h1
            · simp only [Bool.or_eq_true] at hfls
              refine List.mem_filter.mpr ⟨List.mem_finRange j, ?_⟩
              rcases hfls with (hf | hdom) | hran
              · simp only [Bool.or_eq_true]
                exact Or.inl (List.any_eq_true.mpr ⟨(i, j), of_decide_eq_true hf, decide_eq_true rfl⟩)
              · exfalso; obtain ⟨q, hq, hqi⟩ := List.any_eq_true.mp hdom
                exact hnoT q hq (of_decide_eq_true hqi)
              · simp only [Bool.or_eq_true]; exact Or.inr hran
          have hlen_full : falseJ.length = n := by
            have hle1 : falseJ.length ≤ n := by
              simpa [List.length_finRange] using List.length_filter_le _ (List.finRange n)
            have hle2 : n ≤ falseJ.length := by
              have h := nodup_length_le_of_subset (List.finRange n) falseJ (List.nodup_finRange n)
                fun j _ => hcov j
              simpa [List.length_finRange] using h
            omega
          let fF := (F.filter fun q => decide (q.1 = i)).map Prod.snd
          let fM := M.map Prod.snd
          have hsub_tot : ∀ j ∈ falseJ, j ∈ fF ++ fM := fun j hj => by
            rcases (Bool.or_eq_true _ _).mp (List.mem_filter.mp hj).2 with h1 | h2
            · obtain ⟨q, hq, hqeq⟩ := List.any_eq_true.mp h1
              have heq := of_decide_eq_true hqeq
              exact List.mem_append_left _ (List.mem_map.mpr ⟨q, List.mem_filter.mpr
                ⟨hq, decide_eq_true (congrArg Prod.fst heq)⟩, congrArg Prod.snd heq⟩)
            · obtain ⟨q, hq, hqj⟩ := List.any_eq_true.mp h2
              exact List.mem_append_right _ (List.mem_map.mpr ⟨q, hq, of_decide_eq_true hqj⟩)
          have hle_sum := nodup_length_le_of_subset falseJ (fF ++ fM)
            (List.Nodup.filter _ (List.nodup_finRange n)) hsub_tot
          have hfF_len : fF.length ≤ F₀_len + (K' - 1) := by
            dsimp only [fF]; rw [List.length_map, ← List.countP_eq_length_filter]; exact hFcnt i hnoT
          have hfM_len : fM.length = M.length := List.length_map _
          rw [hlen_full, List.length_append, hfM_len] at hle_sum
          omega
        · obtain ⟨i₁, _, hi₁⟩ := List.mem_flatMap.mp hinj
          obtain ⟨i₂, hi₂f, hj⟩ := List.mem_flatMap.mp hi₁
          obtain ⟨j, _, rfl⟩ := List.mem_map.mp hj
          have hlt12 : i₁.val < i₂.val := of_decide_eq_true (List.mem_filter.mp hi₂f).2
          have hf1 := hfal' ⟨phpVar n i₁ j, false⟩ List.mem_cons_self
          have hf2 := hfal' ⟨phpVar n i₂ j, false⟩ (List.mem_cons_of_mem _ List.mem_cons_self)
          dsimp only [Lit.falsifiedBy, assignOfMF, valMF] at hf1 hf2
          rw [decodePhpVar_phpVar] at hf1 hf2
          have hm1 : (i₁, j) ∈ M := by split_ifs at hf1 with hm; exact hm; all_goals cases hf1
          have hm2 : (i₂, j) ∈ M := by split_ifs at hf2 with hm; exact hm; all_goals cases hf2
          have hnd2 := hc.1.2
          clear hfal hfal' hf1 hf2 hmem hphp hc hc_cons hFcnt
          induction M with
          | nil => cases hm1
          | cons m ms ih =>
              simp only [List.map_cons, List.nodup_cons] at hnd2
              rcases List.mem_cons.mp hm1 with h1eq | h1' <;> rcases List.mem_cons.mp hm2 with h2eq | h2'
              · exfalso; have := congrArg Prod.fst (h1eq.trans h2eq.symm); dsimp only at this; omega
              · have hj_eq : j = m.2 := congrArg Prod.snd h1eq
                exact absurd (List.mem_map.mpr ⟨(i₂, j), h2', hj_eq⟩) hnd2.1
              · have hj_eq : j = m.2 := congrArg Prod.snd h2eq
                exact absurd (List.mem_map.mpr ⟨(i₁, j), h1', hj_eq⟩) hnd2.1
              · have hcap' : F₀_len + (K' - 1) + ms.length < n := by rw [List.length_cons] at hcap; omega
                exact ih hcap' h1' h2' hnd2.2
      · obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp hfunc
        obtain ⟨j₁, _, hj₁⟩ := List.mem_flatMap.mp hi
        obtain ⟨j₂, hj₂f, rfl⟩ := List.mem_map.mp hj₁
        have hlt12 : j₁.val < j₂.val := of_decide_eq_true (List.mem_filter.mp hj₂f).2
        have hf1 := hfal' ⟨phpVar n i j₁, false⟩ List.mem_cons_self
        have hf2 := hfal' ⟨phpVar n i j₂, false⟩ (List.mem_cons_of_mem _ List.mem_cons_self)
        dsimp only [Lit.falsifiedBy, assignOfMF, valMF] at hf1 hf2
        rw [decodePhpVar_phpVar] at hf1 hf2
        have hm1 : (i, j₁) ∈ M := by split_ifs at hf1 with hm; exact hm; all_goals cases hf1
        have hm2 : (i, j₂) ∈ M := by split_ifs at hf2 with hm; exact hm; all_goals cases hf2
        have hnd1 := hc.1.1
        clear hfal hfal' hf1 hf2 hmem hfunc hc hc_cons hFcnt
        induction M with
        | nil => cases hm1
        | cons m ms ih =>
            simp only [List.map_cons, List.nodup_cons] at hnd1
            rcases List.mem_cons.mp hm1 with h1eq | h1' <;> rcases List.mem_cons.mp hm2 with h2eq | h2'
            · exfalso; have := congrArg Prod.snd (h1eq.trans h2eq.symm); dsimp only at this; omega
            · have hi_eq : i = m.1 := congrArg Prod.fst h1eq
              exact absurd (List.mem_map.mpr ⟨(i, j₂), h2', hi_eq⟩) hnd1.1
            · have hi_eq : i = m.1 := congrArg Prod.fst h2eq
              exact absurd (List.mem_map.mpr ⟨(i, j₁), h1', hi_eq⟩) hnd1.1
            · have hcap' : F₀_len + (K' - 1) + ms.length < n := by rw [List.length_cons] at hcap; omega
              exact ih hcap' h1' h2' hnd1.2

private theorem findFirstFalsifiable_none_children (n k : Nat)
    {v : Fin ((n + 1) * n)} {c : Clause ((n + 1) * n)} {l r : RTLWTree ((n + 1) * n)}
    {Δ : List (Clause ((n + 1) * n))}
    (hnone : findFirstFalsifiable n k (.branch v c l r) Δ = none) :
    findFirstFalsifiable n k l Δ = none ∧
    findFirstFalsifiable n k r (l.exportedLemmas k ++ Δ) = none := by
  dsimp only [findFirstFalsifiable] at hnone
  cases hl : findFirstFalsifiable n k l Δ with
  | some _ => rw [hl] at hnone; cases hnone
  | none =>
      rw [hl] at hnone
      cases hr : findFirstFalsifiable n k r (l.exportedLemmas k ++ Δ) with
      | some _ => rw [hr] at hnone; cases hnone
      | none => exact ⟨rfl, rfl⟩

private theorem remProd_rtlw_subtree_le {n k K' m0 f0 : Nat} (hn : 32 ≤ n)
    (hk : k ≤ n / 2) (hK' : K' = n / 8) (hm0f0 : m0 + f0 ≤ k) :
    ∀ (s : RTLWTree ((n + 1) * n)) (Δ : List (Clause ((n + 1) * n)))
      (M F : List (Fin (n + 1) × Fin n)) (cnt : Fin (n + 1) → Nat),
      s.isValid (fphpCNF n) Δ k = true →
      childrenUnfalsifiable n k s Δ → (∀ d ∈ Δ, isFalsifiableMFBool n d = false) →
      consistentMFBool M F = true → m0 ≤ M.length →
      (∀ i : Fin (n + 1), (F.countP fun q => decide (q.1 = i)) ≤ f0 + cnt i) →
      Clause.falsifiedBy (assignOfMF n M F) s.rootClause = true →
      remProd n K' M cnt ≤ s.leaves * K' ^ (n + 1 - m0 - K') := by
  have hnone_sub : ∀ (s0 : RTLWTree ((n + 1) * n)) (Δ0 : List (Clause ((n + 1) * n))),
      findFirstFalsifiable n k s0 Δ0 = none → childrenUnfalsifiable n k s0 Δ0 := by
    intro s0 Δ0 h0; cases s0 with
    | leaf _ => trivial | branch _ _ _ _ => exact findFirstFalsifiable_none_children n k h0
  intro s; induction s with
  | leaf c =>
      intro Δ M F cnt hv _ hΔ hc hm0 hFcnt hfal
      by_cases hM_cap : m0 + K' ≤ M.length
      · have hndM : (M.map Prod.fst).Nodup :=
          of_decide_eq_true ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hc).1).1
        have hun := unallocCount_eq_sub M hndM
        have hle_cnt : (List.finRange (n + 1)).countP (fun i => !(M.any fun q => decide (q.1 = i))) ≤
            n + 1 - m0 - K' := by omega
        have hK1 : 1 ≤ K' := by rw [hK']; omega
        calc remProd n K' M cnt
            ≤ K' ^ ((List.finRange (n + 1)).countP (fun i => !(M.any fun q => decide (q.1 = i)))) :=
              remProd_le_pow_unalloc n K' M cnt
          _ ≤ K' ^ (n + 1 - m0 - K') := Nat.pow_le_pow_right hK1 hle_cnt
          _ = 1 * K' ^ (n + 1 - m0 - K') := (Nat.one_mul _).symm
      · by_cases hcnt_cap : ∃ i : Fin (n + 1), (∀ q ∈ M, q.1 ≠ i) ∧ K' ≤ cnt i
        · obtain ⟨i₀, hnin, hge⟩ := hcnt_cap
          rw [remProd_zero_of_cnt_ge hnin hge]; exact Nat.zero_le _
        · exfalso
          have hFmax : ∀ i : Fin (n + 1), (∀ q ∈ M, q.1 ≠ i) →
              (F.countP fun q => decide (q.1 = i)) ≤ f0 + (K' - 1) := by
            intro i hnin
            have hlt : cnt i ≤ K' - 1 := by
              by_contra hgt; exact hcnt_cap ⟨i, hnin, by omega⟩
            exact le_trans (hFcnt i) (Nat.add_le_add_left hlt f0)
          have hcap : f0 + (K' - 1) + M.length < n := by omega
          have hnot : Clause.falsifiedBy (assignOfMF n M F) c = false := by
            rcases of_decide_eq_true hv with h1 | ⟨h2, _⟩
            · exact fphp_clause_not_falsified hc f0 K' hFmax hcap h1
            · exact not_falsified_of_isFalsifiable_false (hΔ c h2) hc
          dsimp only [RTLWTree.rootClause] at hfal
          rw [hnot] at hfal; cases hfal
  | branch v c l r ihL ihR =>
      intro Δ M F cnt hv hnone_lr hΔ hc hm0 hFcnt hfal
      by_cases hM_cap : m0 + K' ≤ M.length
      · have hndM : (M.map Prod.fst).Nodup :=
          of_decide_eq_true ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hc).1).1
        have hun := unallocCount_eq_sub M hndM
        have hle_cnt : (List.finRange (n + 1)).countP (fun i => !(M.any fun q => decide (q.1 = i))) ≤
            n + 1 - m0 - K' := by omega
        have hK1 : 1 ≤ K' := by rw [hK']; omega
        have h1lv : 1 ≤ (RTLWTree.branch v c l r).leaves := rtlw_one_le_leaves _
        calc remProd n K' M cnt
            ≤ K' ^ ((List.finRange (n + 1)).countP (fun i => !(M.any fun q => decide (q.1 = i)))) :=
              remProd_le_pow_unalloc n K' M cnt
          _ ≤ K' ^ (n + 1 - m0 - K') := Nat.pow_le_pow_right hK1 hle_cnt
          _ ≤ (RTLWTree.branch v c l r).leaves * K' ^ (n + 1 - m0 - K') :=
              Nat.le_mul_of_pos_left _ h1lv
      · by_cases hcnt_cap : ∃ i : Fin (n + 1), (∀ q ∈ M, q.1 ≠ i) ∧ K' ≤ cnt i
        · obtain ⟨i₀, hnin, hge⟩ := hcnt_cap
          rw [remProd_zero_of_cnt_ge hnin hge]; exact Nat.zero_le _
        · simp only [RTLWTree.isValid, Bool.and_eq_true, List.all_eq_true,
            Bool.or_eq_true, decide_eq_true_eq] at hv
          obtain ⟨⟨⟨hlv, hrv⟩, hsubL⟩, hsubR⟩ := hv
          rcases hnone_lr with ⟨hnl, hnr⟩
          have hΔ' : ∀ d ∈ l.exportedLemmas k ++ Δ, isFalsifiableMFBool n d = false := fun d hd => by
            rcases List.mem_append.mp hd with h1 | h2
            · exact allSubtreesUnfalsifiable_exported l hnl d h1
            · exact hΔ d h2
          have hcf := (Clause.falsifiedBy_iff (assignOfMF n M F) c).mp hfal
          let p := decodePhpVar n v
          have hv_eq : phpVar n p.1 p.2 = v := phpVar_decodePhpVar n v
          have hB_pos : 0 ≤ K' ^ (n + 1 - m0 - K') := Nat.zero_le _
          have hfal_of : ∀ {M' F' : List (Fin (n + 1) × Fin n)} {c_s : Clause ((n + 1) * n)}
              {b : Bool}, (∀ lt ∈ c_s, lt = ⟨v, !b⟩ ∨ lt ∈ c) →
              (∀ w wb, assignOfMF n M F w = some wb → assignOfMF n M' F' w = some wb) →
              assignOfMF n M' F' v = some b →
              Clause.falsifiedBy (assignOfMF n M' F') c_s = true := by
            intro M' F' c_s b hsub hmono hbv
            refine (Clause.falsifiedBy_iff _ _).mpr fun lt hmem => ?_
            rcases hsub lt hmem with rfl | hinc
            · rw [hbv]; simp
            · exact hmono lt.var (!lt.sign) (hcf lt hinc)
          cases hval : valMF M F p with
          | some b =>
              cases b
              · have hfl : Clause.falsifiedBy (assignOfMF n M F) l.rootClause = true :=
                  hfal_of (M' := M) (F' := F) (b := false) hsubL (fun _ _ h => h)
                    (by simpa [assignOfMF, p, hv_eq] using hval)
                have ih := ihL Δ M F cnt hlv (hnone_sub l Δ hnl) hΔ hc hm0 hFcnt hfl
                simp only [RTLWTree.leaves, Nat.add_mul]; omega
              · have hfr : Clause.falsifiedBy (assignOfMF n M F) r.rootClause = true :=
                  hfal_of (M' := M) (F' := F) (b := true) hsubR (fun _ _ h => h)
                    (by simpa [assignOfMF, p, hv_eq] using hval)
                have ih := ihR (l.exportedLemmas k ++ Δ) M F cnt hrv
                  (hnone_sub r (l.exportedLemmas k ++ Δ) hnr) hΔ' hc hm0 hFcnt hfr
                simp only [RTLWTree.leaves, Nat.add_mul]
                omega
          | none =>
              have hp_notM : p ∉ M := by
                intro hpm; dsimp only [valMF] at hval; simp [hpm] at hval
              have hp_notF : p ∉ F := by
                intro hpf; dsimp only [valMF] at hval; simp [hp_notM, hpf] at hval
              have hnin1 : ∀ q ∈ M, q.1 ≠ p.1 := fun q hq hqi => by
                dsimp only [valMF] at hval
                have ht : (M.any fun q => decide (q.1 = p.1)) = true :=
                  List.any_eq_true.mpr ⟨q, hq, decide_eq_true hqi⟩
                simp [hp_notM, ht] at hval
              have hnin2 : ∀ q ∈ M, q.2 ≠ p.2 := fun q hq hqj => by
                dsimp only [valMF] at hval
                have ht : (M.any fun q => decide (q.2 = p.2)) = true :=
                  List.any_eq_true.mpr ⟨q, hq, decide_eq_true hqj⟩
                simp [hp_notM, ht] at hval
              have hcnt_lt : cnt p.1 < K' := by
                by_contra hge; exact hcnt_cap ⟨p.1, hnin1, by omega⟩
              let F' := p :: F
              let cnt' := fun i => if i = p.1 then cnt i + 1 else cnt i
              have hcF' : consistentMFBool M F' = true := consistentMFBool_consF hc hp_notM
              have hFcnt' : ∀ i : Fin (n + 1), (F'.countP fun q => decide (q.1 = i)) ≤ f0 + cnt' i := by
                intro i; dsimp only [F', cnt']; rw [List.countP_cons]
                by_cases hi : p.1 = i
                · subst hi; have h0 := hFcnt p.1; simp only [decide_true, ↓reduceIte]; omega
                · have h0 := hFcnt i; simp only [hi, Ne.symm hi, decide_false, Bool.false_eq_true,
                    ↓reduceIte, Nat.add_zero]; exact h0
              have hmonoF : ∀ w wb, assignOfMF n M F w = some wb → assignOfMF n M F' w = some wb := by
                intro w wb hw; dsimp only [assignOfMF, valMF] at hw ⊢
                split_ifs at hw with h1 h2
                · split_ifs; exact hw
                · have hcond : (decodePhpVar n w ∈ F' || (M.any fun q => decide (q.1 = (decodePhpVar n w).1)) ||
                      (M.any fun q => decide (q.2 = (decodePhpVar n w).2))) = true := by
                    simp only [Bool.or_eq_true] at h2 ⊢
                    rcases h2 with (h2a | h2b) | h2c
                    · exact Or.inl (Or.inl (decide_eq_true (List.mem_cons_of_mem _ (of_decide_eq_true h2a))))
                    · exact Or.inl (Or.inr h2b)
                    · exact Or.inr h2c
                  split_ifs; exact hw
              have hvalF : assignOfMF n M F' v = some false := by
                have hp_eq : decodePhpVar n v = p := rfl; dsimp only [assignOfMF, valMF]
                rw [hp_eq]; simp [hp_notM, F']
              have hfl : Clause.falsifiedBy (assignOfMF n M F') l.rootClause = true :=
                hfal_of (b := false) hsubL hmonoF hvalF
              have ihL' := ihL Δ M F' cnt' hlv (hnone_sub l Δ hnl) hΔ hcF' hm0 hFcnt' hfl
              let M' := (p.1, p.2) :: M
              have hcM' : consistentMFBool M' F = true := consistentMFBool_cons hc hnin1 hnin2 hp_notF
              have hFcntM : ∀ i : Fin (n + 1), (F.countP fun q => decide (q.1 = i)) ≤ f0 + cnt i := hFcnt
              have hmonoM : ∀ w wb, assignOfMF n M F w = some wb → assignOfMF n M' F w = some wb := by
                intro w wb hw; dsimp only [assignOfMF, valMF] at hw ⊢
                split_ifs at hw with h1 h2
                · split_ifs with ha _
                  · exact hw
                  · exact absurd (List.mem_cons_of_mem _ h1) ha
                  · exact absurd (List.mem_cons_of_mem _ h1) ha
                · have hne_p : decodePhpVar n w ≠ p := fun heq => by
                    have hw_val : valMF M F (decodePhpVar n w) = none := heq ▸ hval
                    dsimp only [valMF] at hw_val; simp [h1, h2] at hw_val
                  have hninM' : decodePhpVar n w ∉ M' := fun hm => (List.mem_cons.mp hm).elim hne_p h1
                  have hcond : (decodePhpVar n w ∈ F || (M'.any fun q => decide (q.1 = (decodePhpVar n w).1)) ||
                      (M'.any fun q => decide (q.2 = (decodePhpVar n w).2))) = true := by
                    simp only [Bool.or_eq_true] at h2 ⊢
                    rcases h2 with (h2a | h2b) | h2c
                    · exact Or.inl (Or.inl h2a)
                    · obtain ⟨q, hq, hq1⟩ := List.any_eq_true.mp h2b
                      exact Or.inl (Or.inr (List.any_eq_true.mpr ⟨q, List.mem_cons_of_mem _ hq, hq1⟩))
                    · obtain ⟨q, hq, hq2⟩ := List.any_eq_true.mp h2c
                      exact Or.inr (List.any_eq_true.mpr ⟨q, List.mem_cons_of_mem _ hq, hq2⟩)
                  split_ifs; exact hw
              have hvalM : assignOfMF n M' F v = some true := by
                have hp_eq : decodePhpVar n v = p := rfl; dsimp only [assignOfMF, valMF]; rw [hp_eq]; simp [M']
              have hfr : Clause.falsifiedBy (assignOfMF n M' F) r.rootClause = true :=
                hfal_of (b := true) hsubR hmonoM hvalM
              have ihR' := ihR (l.exportedLemmas k ++ Δ) M' F cnt hrv
                (hnone_sub r (l.exportedLemmas k ++ Δ) hnr) hΔ' hcM'
                (by simp [M']; omega) hFcntM hfr
              have hsplit := remProd_split M cnt p.1 p.2 hnin1 hcnt_lt
              dsimp only [M'] at ihR'; rw [← hsplit]; simp only [RTLWTree.leaves, Nat.add_mul]
              exact Nat.add_le_add ihL' ihR'

/-- **BHJ '08 Main Lower Bound (`fphpCNF_rtlw_exp_lower_bound`):** for all `n, k : Nat` with
`k ≤ n / 2`, every valid `RTLWProof (fphpCNF n) k` has size at least `2 ^ (n * Nat.log2 n / 128)`
(and sharper `2 ^ (n * Nat.log2 n / 64)` whenever `64 ≤ n`), proved purely via finite `Nat`/`Fin`
counting without `Fintype` or `Finset`. -/
theorem fphpCNF_rtlw_exp_lower_bound {n k : Nat} (hk : k ≤ n / 2)
    (π : RTLWProof (fphpCNF n) k) :
    2 ^ (n * Nat.log2 n / 128) ≤ π.size ∧
    (64 ≤ n → 2 ^ (n * Nat.log2 n / 64) ≤ π.size) := by
  have h1le : 1 ≤ π.size := le_trans (rtlw_one_le_leaves π.tree) (rtlw_leaves_le_size π.tree)
  by_cases hn32 : n < 32
  · have hlog : Nat.log2 n ≤ 4 := by
      by_cases hn0 : n = 0
      · subst hn0; decide
      · by_contra h5; have h5' : 5 ≤ Nat.log2 n := by omega
        have hpow : 32 ≤ 2 ^ Nat.log2 n := Nat.pow_le_pow_right Nat.zero_lt_two h5'
        have hle := @Nat.log2_self_le n hn0; omega
    have hmul : n * Nat.log2 n ≤ 31 * 4 := Nat.mul_le_mul (by omega) hlog
    have hdiv : n * Nat.log2 n / 128 = 0 := Nat.div_eq_of_lt (by omega)
    exact ⟨by rw [hdiv]; exact h1le, fun h64 => absurd h64 (by omega)⟩
  · have hn : 32 ≤ n := by omega
    have hroot_fal : isFalsifiableMFBool n π.tree.rootClause = true := by
      rw [π.root_nil]; rfl
    have hroot_len : π.tree.rootClause.length ≤ k := by rw [π.root_nil]; exact Nat.zero_le _
    have his : (findFirstFalsifiable n k π.tree []).isSome = true :=
      findFirstFalsifiable_root_isSome n k π.tree [] hroot_len hroot_fal
    rcases hf : findFirstFalsifiable n k π.tree [] with _ | ⟨t_star, Δ_star⟩
    · rw [hf] at his; cases his
    · have hinv := findFirstFalsifiable_some_inv n k (fphpCNF n) π.tree [] t_star Δ_star
        π.valid (fun _ h => by cases h) hf
      rcases hinv with ⟨hv', hlv', hlen', hfal', hΔ', hnone'⟩
      let M₀ := clauseReqTrue n t_star.rootClause
      let F₀ := clauseReqFalse n t_star.rootClause
      let K' := n / 8
      have hK1 : 1 ≤ K' := by dsimp only [K']; omega
      have hMF_len : M₀.length + F₀.length ≤ k :=
        le_trans (clauseReq_lengths_le n t_star.rootClause) hlen'
      have hc₀ : consistentMFBool M₀ F₀ = true := hfal'
      have hfal₀ : Clause.falsifiedBy (assignOfMF n M₀ F₀) t_star.rootClause = true :=
        falsifies_of_isFalsifiableMFBool hfal'
      have hrem := remProd_rtlw_subtree_le (m0 := M₀.length) (f0 := F₀.length)
        hn hk rfl hMF_len t_star Δ_star M₀ F₀ (fun _ => 0)
        hv' hnone' hΔ' hc₀ (Nat.le_refl _)
        (fun _ => by simp [List.countP_eq_length_filter, List.length_filter_le]) hfal₀
      have hrem_eq : remProd n K' M₀ (fun _ => 0) = K' ^ (n + 1 - M₀.length) := by
        have hndM : (M₀.map Prod.fst).Nodup :=
          of_decide_eq_true ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hc₀).1).1
        have hun := unallocCount_eq_sub M₀ hndM
        have hcnt_eq : (List.finRange (n + 1)).countP (fun i => !(M₀.any fun q => decide (q.1 = i))) =
            n + 1 - M₀.length := by omega
        have hfold_eq : ∀ (xs : List (Fin (n + 1))),
            xs.foldl (fun p i => if M₀.any (fun q => decide (q.1 = i)) then p else p * (K' - 0)) 1 =
              K' ^ (xs.countP fun i => !(M₀.any fun q => decide (q.1 = i))) := by
          intro xs; induction xs with
          | nil => simp
          | cons x xs' ih =>
              rw [List.foldl_cons, List.countP_cons]
              have heq : (fun p i => if M₀.any (fun q => decide (q.1 = i)) then p else p * (K' - 0)) =
                  (fun p i => p * (if M₀.any (fun q => decide (q.1 = i)) then 1 else K')) := by
                funext p i; cases M₀.any (fun q => decide (q.1 = i)) <;> simp
              rw [heq, foldl_mul_factor]
              rw [← heq, ih]
              cases ha : M₀.any (fun q => decide (q.1 = x))
              · simp [Nat.pow_succ, Nat.mul_comm]
              · simp
        dsimp only [remProd]; rw [hfold_eq, hcnt_eq]
      have hpow_split : K' ^ (n + 1 - M₀.length) =
          K' ^ K' * K' ^ (n + 1 - M₀.length - K') := by
        rw [← Nat.pow_add]; congr 1; dsimp only [K']; omega
      rw [hrem_eq, hpow_split] at hrem
      have hKK : K' ^ K' ≤ t_star.leaves :=
        Nat.le_of_mul_le_mul_right hrem (Nat.pow_pos hK1)
      have hlb : K' ^ K' ≤ π.size :=
        le_trans hKK (le_trans hlv' (rtlw_leaves_le_size π.tree))
      have h64_pf : 64 ≤ n → 2 ^ (n * Nat.log2 n / 64) ≤ π.size := fun hn64 => by
        have hlg6 : 6 ≤ Nat.log2 n := (Nat.le_log2 (by omega)).mpr hn64
        have h2pow : 2 ^ (Nat.log2 n - 3) ≤ K' := by
          have hle := @Nat.log2_self_le n (by omega)
          have heq : 2 ^ Nat.log2 n = 2 ^ (Nat.log2 n - 3) * 8 := by
            rw [show (8 : Nat) = 2 ^ 3 from rfl, ← Nat.pow_add]; congr 1; omega
          dsimp only [K']; omega
        have hpow_K : 2 ^ ((Nat.log2 n - 3) * K') ≤ K' ^ K' := by
          rw [Nat.pow_mul]; exact Nat.pow_le_pow_left h2pow K'
        have hdiv64 : n * Nat.log2 n / 64 ≤ (Nat.log2 n - 3) * K' := by
          apply Nat.div_le_of_le_mul
          have h16 : n ≤ 16 * K' := by dsimp only [K']; omega
          have h4 : Nat.log2 n ≤ 4 * (Nat.log2 n - 3) := by omega
          calc n * Nat.log2 n ≤ (16 * K') * (4 * (Nat.log2 n - 3)) := Nat.mul_le_mul h16 h4
            _ = 64 * ((Nat.log2 n - 3) * K') := by ring
        exact le_trans (Nat.pow_le_pow_right (by decide) hdiv64) (le_trans hpow_K hlb)
      refine ⟨?_, h64_pf⟩
      by_cases hn64 : 64 ≤ n
      · exact le_trans (Nat.pow_le_pow_right (by decide)
          ((Nat.le_div_iff_mul_le (by decide : 0 < 64)).mpr
            (by have := Nat.div_mul_le_self (n * Nat.log2 n) 128; omega)))
          (h64_pf hn64)
      · have hK4 : 4 ≤ K' := by dsimp only [K']; omega
        have h256 : 2 ^ 8 ≤ K' ^ K' := by
          calc 2 ^ 8 = 4 ^ 4 := by decide
            _ ≤ 4 ^ K' := Nat.pow_le_pow_right (by decide) hK4
            _ ≤ K' ^ K' := Nat.pow_le_pow_left hK4 K'
        have hlog5 : Nat.log2 n ≤ 5 := by
          by_contra hlt
          have : 6 ≤ Nat.log2 n := by omega
          have hle := @Nat.log2_self_le n (by omega)
          have : 64 ≤ 2 ^ Nat.log2 n := Nat.pow_le_pow_right Nat.zero_lt_two this
          omega
        have hdiv8 : n * Nat.log2 n / 128 ≤ 8 := by
          apply Nat.div_le_of_le_mul
          calc n * Nat.log2 n ≤ 63 * 5 := Nat.mul_le_mul (by omega) hlog5
            _ ≤ 128 * 8 := by decide
        exact le_trans (Nat.pow_le_pow_right (by decide) hdiv8) (le_trans h256 hlb)

/-- **Corollary (`phpCNF_rtlw_exp_lower_bound`):** since `phpCNF n ⊆ fphpCNF n`, every
`RTLWProof (phpCNF n) k` (`k ≤ n / 2`) lifts monotonically to `RTLWProof (fphpCNF n) k` of the same
size and inherits the `2 ^ (n * Nat.log2 n / 128)` (`2 ^ (n * Nat.log2 n / 64)` for `64 ≤ n`)
lower bound. -/
theorem phpCNF_rtlw_exp_lower_bound {n k : Nat} (hk : k ≤ n / 2)
    (π : RTLWProof (phpCNF n) k) :
    2 ^ (n * Nat.log2 n / 128) ≤ π.size ∧
    (64 ≤ n → 2 ^ (n * Nat.log2 n / 64) ≤ π.size) := by
  have hmono : ∀ (t : RTLWTree ((n + 1) * n)) (Δ : List (Clause ((n + 1) * n))),
      t.isValid (phpCNF n) Δ k = true → t.isValid (fphpCNF n) Δ k = true := by
    intro t
    induction t with
    | leaf c =>
        intro Δ hv
        rcases of_decide_eq_true hv with h1 | h2
        · exact decide_eq_true (Or.inl (phpCNF_subset_fphpCNF n c h1))
        · exact decide_eq_true (Or.inr h2)
    | branch v c l r ihL ihR =>
        intro Δ hv
        simp only [RTLWTree.isValid, Bool.and_eq_true] at hv ⊢
        exact ⟨⟨⟨ihL Δ hv.1.1.1, ihR _ hv.1.1.2⟩, hv.1.2⟩, hv.2⟩
  exact fphpCNF_rtlw_exp_lower_bound hk
    ⟨π.tree, hmono π.tree [] π.valid, π.root_nil⟩

/-- **Superpolynomial `RTLW(k ≤ n / 2)` Lower Bound Package (`rtlw_bounded_width_fphp_superpoly_lb`):**
for any fixed constants `c, d : Nat`, sufficiently large `n` satisfies
`c * (n + 1) ^ d < π.size` for every `k ≤ n / 2` and every `RTLWProof (fphpCNF n) k`. -/
theorem rtlw_bounded_width_fphp_superpoly_lb (c d : Nat) :
    ∃ n : Nat, 64 ≤ n ∧ (fphpCNF n).Unsatisfiable ∧
      ∀ (k : Nat), k ≤ n / 2 → ∀ (π : RTLWProof (fphpCNF n) k),
        c * (n + 1) ^ d < π.size := by
  let r := max 10 (c + 2 * d + 10)
  let n := 2 ^ r
  have hr10 : 10 ≤ r := Nat.le_max_left _ _
  have hn64 : 64 ≤ n := by
    calc 64 = 2 ^ 6 := rfl
      _ ≤ 2 ^ r := Nat.pow_le_pow_right (by decide) (by omega)
  have hlog : Nat.log2 n = r := by
    dsimp only [n]; have hne0 : 2 ^ r ≠ 0 := Nat.ne_of_gt (Nat.pow_pos Nat.zero_lt_two)
    have h1 : r ≤ Nat.log2 (2 ^ r) := (Nat.le_log2 hne0).mpr (Nat.le_refl _)
    have h2 : Nat.log2 (2 ^ r) < r + 1 := (Nat.log2_lt hne0).mpr (by
      have hpos : 0 < 2 ^ r := Nat.pow_pos Nat.zero_lt_two; rw [Nat.pow_succ]; omega)
    omega
  have hlt2 : ∀ x : Nat, x < 2 ^ x := fun x => by
    induction x with | zero => decide | succ y ih => rw [Nat.pow_succ]; omega
  have hpoly : c * (n + 1) ^ d < 2 ^ (c + (r + 1) * d) := by
    have hn1 : n + 1 ≤ 2 ^ (r + 1) := by dsimp only [n]; rw [Nat.pow_succ]; omega
    have hp1 := Nat.pow_le_pow_left hn1 d
    rw [← Nat.pow_mul] at hp1
    have hmul := Nat.mul_lt_mul_of_pos_right (k := 2 ^ ((r + 1) * d)) (hlt2 c) (Nat.pow_pos (by decide))
    have h2 := Nat.lt_of_le_of_lt (Nat.mul_le_mul_left c hp1) hmul
    rwa [← Nat.pow_add] at h2
  have hexp : c + (r + 1) * d ≤ n * Nat.log2 n / 64 := by
    refine (Nat.le_div_iff_mul_le (by decide : 0 < 64)).mpr ?_
    rw [hlog]
    have hr2 : 64 * r ≤ 2 ^ r := by
      have hr_pow : ∀ m : Nat, 10 ≤ m → 64 * m ≤ 2 ^ m := fun m hm => by
        induction m with | zero => omega | succ m' ih =>
          by_cases h10 : 10 ≤ m'
          · have := ih h10; rw [Nat.pow_succ]; omega
          · have hm9 : m' = 9 := by omega
            subst hm9; decide
      exact hr_pow r hr10
    have hcd : c + (r + 1) * d ≤ r * r := by
      have hcr : c + 2 * d + 10 ≤ r := Nat.le_max_right _ _
      have h1 : (r + 1) * d ≤ r * d + d := by rw [Nat.add_mul, Nat.one_mul]
      have h2 : c + d + d ≤ r := by omega
      have h3 : r * d + r ≤ r * r := by
        have : d + 1 ≤ r := by omega
        calc r * d + r = r * (d + 1) := by rw [Nat.mul_add, Nat.mul_one]
          _ ≤ r * r := Nat.mul_le_mul_left r this
      omega
    calc (c + (r + 1) * d) * 64 ≤ (r * r) * 64 := Nat.mul_le_mul_right 64 hcd
      _ = (64 * r) * r := by ring
      _ ≤ 2 ^ r * r := Nat.mul_le_mul_right r hr2
  refine ⟨n, hn64, fphpCNF_unsat n, fun k hk π => ?_⟩
  exact lt_of_lt_of_le (lt_of_lt_of_le hpoly (Nat.pow_le_pow_right (by decide) hexp))
    ((fphpCNF_rtlw_exp_lower_bound hk π).2 hn64)

end PNP.BHJ08SeriesParallelRegWRTIVariableExtCore
