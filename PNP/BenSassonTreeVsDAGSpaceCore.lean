/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.EstebanToranStrahlerTreeSpace
import PNP.ResolutionBlackboardSpaceCore
import PNP.PebblingDAGAndBWCore
import PNP.TreeCPDensityCore

/-!
# Ben-Sasson (2009) Tree-Like vs. DAG Resolution Space & Pebbling Core

Foundations for the size–space trade-off theory of Resolution following Eli Ben-Sasson (2009),
*Size–Space Tradeoffs for Resolution*, SIAM J. Comput. 38(6), 2511–2525
(`doi:10.1137/080723880`, STOC 2002), connecting tree-like and general (DAG) blackboard clause
space with black, reversible, and black–white pebbling games on bounded-indegree DAGs:

1. **Tree-Like vs. General (DAG) Resolution Clause Space (`Section 1`):**
   - `resIsLeaf` and `resIsNode`: decidable binary Resolution-with-weakening rules matching
     `TreeResTree.isValid`.
   - `TreeResBBProof`: choice-free consumptive tree-like blackboard Resolution refutations
     (`TreeBBDeriv (resIsLeaf cnf) resIsNode []`) with `clauseSpace` and `distinctClauseSpace`.
   - `treeRes_clauseSpace_eq_strahler`: exact equivalence between `TreeResBBProof` clause space
     and `strahlerRank (treeResToBinTree t.tree)`, yielding `TreeResSpace ≤ Nat.log2 leaves + 1`
     and `2 ^ (TreeResSpace - 1) ≤ leaves ≤ size`.
   - `dagResSpace_le_treeResSpace`: every `TreeResBBProof` compiles to both `ResSpaceProof` and
     weakening-free `ResConfigProof` with clause space `≤ π.clauseSpace + 1`.
2. **Black Pebbling & Reversible Pebbling on `PebDAG` (`Section 2`):**
   - `BlackPebMoveDAG`, `BlackPebReachDAG`, `RevPebMoveDAG`, `RevPebReachDAG`: choice-free
     inductive pebbling games on arbitrary fan-in-2 `PebDAG`s.
   - `revPeb_implies_blackPeb` and `blackPeb_implies_bwPeb`: exact simulation hierarchy
     `BWPeb ≤ BlackPeb ≤ RevPeb` (`bwPebCost G ≤ s` whenever `BlackPebReachDAG G s ∅ {G.sink}`).
   - `pyrPebDAG_blackPeb_lb`: Cook's (1974) pyramid lower bound `h ≤ s` bridged cleanly from
     `TreeCPDensityCore.blackPebbling_pyramid_lower_bound` to `pyrPebDAG h`.
   - `treePebDAG_blackPeb_lb`: exact complete binary-tree black-pebbling lower bound `h ≤ s` on
     `treePebDAG h` (strengthening the `h / 2 + 2` black–white bound).
3. **2-OR Pebbling Contradictions (`pebORCNF`) & Line-XOR Contradictions (`lineXorCNF`)
   (`Section 3`):**
   - `pebORCNF G`: Ben-Sasson's 2-OR substituted pebbling `4`-CNF (`x_v ∨ y_v`) with width `≤ 4`,
     at most `4 * G.numVerts + 2` clauses, and choice-free unsatisfiability `pebORCNF_unsat`.
   - `lineXorCNF h`: `h`-step 2-XOR implication chain `4`-CNF over `2 * (h + 1)` variables with
     width `≤ 4`, `4 * h + 4` clauses, and choice-free unsatisfiability `lineXorCNF_unsat`.

## References

- Eli Ben-Sasson (2009), *Size–Space Tradeoffs for Resolution*, SIAM J. Comput. 38(6),
  2511–2525, `doi:10.1137/080723880`.
- Juan Luis Esteban and Jacobo Torán (2001), *Space bounds for resolution*,
  Inform. and Comput. 171(1), 84–97.
- Stephen A. Cook (1974), *An observation on time-storage trade off*,
  J. Comput. System Sci. 9(3), 308–316.
-/

set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

namespace PNP.BenSassonTreeVsDAGSpaceCore

open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution hiding Word nodup_length_le_of_subset
open PNP.DAGResolutionWidthSize
open PNP.BlackboardProofSpaceCore
open PNP.ResolutionBlackboardSpaceCore
open PNP.EstebanToranStrahlerTreeSpace
open PNP.TreeCPDensityCore

/-! ## Section 1: Tree-Like vs. General (DAG) Resolution Clause Space -/

/-- Decidable leaf-axiom predicate for tree-like Resolution over `cnf`. -/
def resIsLeaf {n : Nat} (cnf : CNF n) (c : Clause n) : Bool :=
  decide (c ∈ cnf)

/-- Decidable binary Resolution-with-weakening predicate between clauses `cL`, `cR`, and `c`:
there exists a pivot `v : Fin n` with `⟨v, true⟩ ∈ cL`, `⟨v, false⟩ ∈ cR`, and every non-pivot
literal of `cL` and `cR` present in `c`. -/
def resIsNode {n : Nat} (cL cR c : Clause n) : Bool :=
  (List.finRange n).any fun v =>
    decide (⟨v, true⟩ ∈ cL) && decide (⟨v, false⟩ ∈ cR) &&
    cL.all (fun lt => decide (lt = ⟨v, true⟩) || decide (lt ∈ c)) &&
    cR.all (fun lt => decide (lt = ⟨v, false⟩) || decide (lt ∈ c))

/-- Operational consumptive tree-like blackboard Resolution refutation of `cnf` deriving `[]`. -/
abbrev TreeResBBProof {n : Nat} (cnf : CNF n) :=
  TreeBBDeriv (resIsLeaf cnf) resIsNode ([] : Clause n)

/-- Peak slot-level clause space of a `TreeResBBProof`. -/
def TreeResBBProof.clauseSpace {n : Nat} {cnf : CNF n} (π : TreeResBBProof cnf) : Nat :=
  π.formulaSpace

/-- Peak distinct-clause space of a `TreeResBBProof`. -/
def TreeResBBProof.distinctClauseSpace {n : Nat} {cnf : CNF n} (π : TreeResBBProof cnf) : Nat :=
  π.distinctFormulaSpace

/-- Distinct tree-like clause space never exceeds slot-level tree-like clause space. -/
theorem TreeResBBProof.distinctClauseSpace_le {n : Nat} {cnf : CNF n} (π : TreeResBBProof cnf) :
    π.distinctClauseSpace ≤ π.clauseSpace :=
  TreeBBDeriv.distinct_le_formulaSpace π

/-- Every valid `TreeResTree cnf` converts via `treeResToBinTree` into a valid `BinDerivTree`
under `(resIsLeaf cnf, resIsNode)`. -/
theorem treeResToBinTree_valid {n : Nat} {cnf : CNF n} :
    ∀ t : TreeResTree n,
      t.isValid cnf = true →
      (treeResToBinTree t).isValid (resIsLeaf cnf) resIsNode = true
  | .leaf c, hv => hv
  | .resolve v c l r, hv => by
      simp only [TreeResTree.isValid, Bool.and_eq_true, decide_eq_true_eq] at hv
      obtain ⟨⟨⟨⟨⟨hlv, hrv⟩, hvL⟩, hvR⟩, hsubL⟩, hsubR⟩ := hv
      have ihl := treeResToBinTree_valid l hlv
      have ihr := treeResToBinTree_valid r hrv
      have hrootL : (treeResToBinTree l).root = l.rootClause := by cases l <;> rfl
      have hrootR : (treeResToBinTree r).root = r.rootClause := by cases r <;> rfl
      simp only [treeResToBinTree, BinDerivTree.isValid, Bool.and_eq_true, ihl, ihr, hrootL,
        hrootR, true_and]
      rw [resIsNode, List.any_eq_true]
      refine ⟨v, List.mem_finRange v, ?_⟩
      simp [hvL, hvR, hsubL, hsubR]

/-- Choice-free extraction of a `TreeResTree n` from a valid `BinDerivTree (Clause n)` under
`(resIsLeaf cnf, resIsNode)`. -/
def binTreeToTreeRes {n : Nat} : BinDerivTree (Clause n) → TreeResTree n
  | .leaf c => .leaf c
  | .node c l r =>
      let vOpt := (List.finRange n).find? fun v =>
        decide (⟨v, true⟩ ∈ l.root) && decide (⟨v, false⟩ ∈ r.root) &&
        l.root.all (fun lt => decide (lt = ⟨v, true⟩) || decide (lt ∈ c)) &&
        r.root.all (fun lt => decide (lt = ⟨v, false⟩) || decide (lt ∈ c))
      match vOpt with
      | some v => .resolve v c (binTreeToTreeRes l) (binTreeToTreeRes r)
      | none => .leaf c

private theorem binTreeToTreeRes_spec {n : Nat} {cnf : CNF n} :
    ∀ t : BinDerivTree (Clause n),
      t.isValid (resIsLeaf cnf) resIsNode = true →
      (binTreeToTreeRes t).isValid cnf = true ∧
      (binTreeToTreeRes t).rootClause = t.root ∧
      treeResToBinTree (binTreeToTreeRes t) = t
  | .leaf c, hv => ⟨hv, rfl, rfl⟩
  | .node c l r, hv => by
      simp only [BinDerivTree.isValid, Bool.and_eq_true] at hv
      obtain ⟨⟨hlv, hrv⟩, hnode⟩ := hv
      obtain ⟨hl_val, hl_root, hl_eq⟩ := binTreeToTreeRes_spec l hlv
      obtain ⟨hr_val, hr_root, hr_eq⟩ := binTreeToTreeRes_spec r hrv
      let p : Fin n → Bool := fun v =>
        decide (⟨v, true⟩ ∈ l.root) && decide (⟨v, false⟩ ∈ r.root) &&
        l.root.all (fun lt => decide (lt = ⟨v, true⟩) || decide (lt ∈ c)) &&
        r.root.all (fun lt => decide (lt = ⟨v, false⟩) || decide (lt ∈ c))
      have hEx : ∃ v ∈ List.finRange n, p v = true := List.any_eq_true.mp hnode
      cases hfind : (List.finRange n).find? p with
      | none =>
          exfalso
          obtain ⟨v, hvmem, hvp⟩ := hEx
          have hfalse := List.find?_eq_none.mp hfind v hvmem
          rw [hvp] at hfalse
          exact hfalse rfl
      | some v =>
          have hpv : p v = true := List.find?_some hfind
          simp only [binTreeToTreeRes]
          change (match (List.finRange n).find? p with
            | some v => TreeResTree.resolve v c (binTreeToTreeRes l) (binTreeToTreeRes r)
            | none => TreeResTree.leaf c).isValid cnf = true ∧ _ ∧ _
          rw [hfind]
          simp only [TreeResTree.isValid, treeResToBinTree,
            hl_val, hr_val, hl_root, hr_root, hl_eq, hr_eq, Bool.true_and, and_true]
          exact ⟨by simpa [p, Bool.and_assoc] using hpv, rfl⟩

/-- **Exact Tree-Like Resolution Clause-Space / Strahler Equivalence
(`treeRes_clauseSpace_eq_strahler`):**
1. Every `TreeResProof cnf` compiles to a `TreeResBBProof cnf` with exact clause space
   `strahlerRank (treeResToBinTree π.tree)` (at most `Nat.log2 π.tree.leaves + 1`) and step count
   `π.tree.size`.
2. Every `TreeResBBProof cnf` extracts a valid `TreeResProof cnf` whose Strahler rank is at most
   `π.clauseSpace`, and therefore satisfies `2 ^ (strahlerRank - 1) ≤ leaves ≤ size`. -/
theorem treeRes_clauseSpace_eq_strahler {n : Nat} (cnf : CNF n) :
    (∀ π : TreeResProof cnf,
      ∃ b : TreeResBBProof cnf,
        b.clauseSpace = strahlerRank (treeResToBinTree π.tree) ∧
        b.clauseSpace ≤ Nat.log2 π.tree.leaves + 1 ∧
        b.stepTime = π.tree.size) ∧
    (∀ b : TreeResBBProof cnf,
      ∃ π : TreeResProof cnf,
        strahlerRank (treeResToBinTree π.tree) ≤ b.clauseSpace ∧
        2 ^ (strahlerRank (treeResToBinTree π.tree) - 1) ≤ π.tree.leaves) := by
  constructor
  · intro π
    have hval := treeResToBinTree_valid π.tree π.valid
    have hroot : (treeResToBinTree π.tree).root = [] := by
      have hr : (treeResToBinTree π.tree).root = π.tree.rootClause := by cases π.tree <;> rfl
      rw [hr, π.root_nil]
    obtain ⟨b, hsp, htime⟩ :=
      (treeLike_formula_space_eq_strahler (resIsLeaf cnf) resIsNode).1 (treeResToBinTree π.tree) hval
    have hcnt := treeResToBinTree_counts π.tree
    have hlog : strahlerRank (treeResToBinTree π.tree) ≤ Nat.log2 π.tree.leaves + 1 := by
      rw [← hcnt.1]; exact strahlerRank_le_log2_leaves (treeResToBinTree π.tree)
    let b' : TreeResBBProof cnf := ⟨b.steps, b.valid, hroot ▸ b.derives_goal⟩
    refine ⟨b', hsp, ?_, htime.trans hcnt.2⟩
    change b.formulaSpace ≤ Nat.log2 π.tree.leaves + 1
    rw [hsp]; exact hlog
  · intro b
    obtain ⟨t, htval, htroot, hsp⟩ :=
      (treeLike_formula_space_eq_strahler (resIsLeaf cnf) resIsNode).2 [] b
    obtain ⟨hval, hroot, heq⟩ := binTreeToTreeRes_spec t htval
    let π : TreeResProof cnf := ⟨binTreeToTreeRes t, hval, hroot.trans htroot⟩
    have hcnt := treeResToBinTree_counts π.tree
    refine ⟨π, by rw [show treeResToBinTree π.tree = t from heq]; exact hsp, ?_⟩
    rw [← hcnt.1]
    exact two_pow_strahlerRank_sub_one_le_leaves (treeResToBinTree π.tree)

/-- **DAG Clause Space Is Dominated by Tree-Like Clause Space (`dagResSpace_le_treeResSpace`):**
every `TreeResBBProof cnf` compiles into both a `ResSpaceProof cnf` and a weakening-free
`ResConfigProof cnf` whose clause space is at most `b.clauseSpace + 1`. -/
theorem dagResSpace_le_treeResSpace {n : Nat} {cnf : CNF n} (b : TreeResBBProof cnf) :
    (∃ p : ResSpaceProof cnf, resClauseSpace p ≤ b.clauseSpace + 1) ∧
    (∃ p : ResConfigProof cnf, p.clauseSpace ≤ b.clauseSpace + 1) := by
  obtain ⟨π, hstr, _⟩ := (treeRes_clauseSpace_eq_strahler cnf).2 b
  let r := treeRes_space_le_log_size π
  have h1 : resClauseSpace r.1 ≤ b.clauseSpace + 1 := Nat.le_trans r.2.1 (Nat.add_le_add_right hstr 1)
  let c := resSpace_to_resConfig r.1
  have hc := resSpace_to_resConfig_preserves r.1
  exact ⟨⟨r.1, h1⟩, ⟨c, Nat.le_trans hc.2.1 h1⟩⟩

/-! ## Section 2: Black Pebbling & Reversible Pebbling on General `PebDAG`s -/

/-- Single pure black-pebbling move on a general fan-in-2 `PebDAG`: place a black pebble on a
source, place a black pebble on an internal vertex whose two parents are both pebbled, or remove
any black pebble. -/
inductive BlackPebMoveDAG (G : PebDAG) (P : Finset (Fin G.numVerts)) :
    Finset (Fin G.numVerts) → Prop where
  | place (v : Fin G.numVerts)
      (hp : ∀ u w, G.parents v = some (u, w) → u ∈ P ∧ w ∈ P) :
      BlackPebMoveDAG G P (insert v P)
  | remove (v : Fin G.numVerts) :
      BlackPebMoveDAG G P (P.erase v)

/-- Reachability by pure black pebbling on `G` with peak pebble count `≤ s`. -/
inductive BlackPebReachDAG (G : PebDAG) (s : Nat) :
    Finset (Fin G.numVerts) → Finset (Fin G.numVerts) → Prop where
  | refl {P} : P.card ≤ s → BlackPebReachDAG G s P P
  | step {P Q R} :
      P.card ≤ s →
      BlackPebMoveDAG G P Q →
      BlackPebReachDAG G s Q R →
      BlackPebReachDAG G s P R

/-- Transitivity of `BlackPebReachDAG`. -/
theorem BlackPebReachDAG.trans {G : PebDAG} {s : Nat}
    {P Q R : Finset (Fin G.numVerts)}
    (h1 : BlackPebReachDAG G s P Q) (h2 : BlackPebReachDAG G s Q R) :
    BlackPebReachDAG G s P R := by
  induction h1 with
  | refl _ => exact h2
  | step hc hm _ ih => exact .step hc hm (ih h2)

/-- Monotonicity of `BlackPebReachDAG` in the pebble budget `s`. -/
theorem BlackPebReachDAG.mono {G : PebDAG} {s₁ s₂ : Nat} (hle : s₁ ≤ s₂)
    {P Q : Finset (Fin G.numVerts)} (hr : BlackPebReachDAG G s₁ P Q) :
    BlackPebReachDAG G s₂ P Q := by
  induction hr with
  | refl hc => exact .refl (Nat.le_trans hc hle)
  | step hc hm _ ih => exact .step (Nat.le_trans hc hle) hm ih

/-- Endpoint cardinality bound: the target configuration of `BlackPebReachDAG G s P Q` has
cardinality `≤ s`. -/
theorem BlackPebReachDAG.end_card_le {G : PebDAG} {s : Nat}
    {P Q : Finset (Fin G.numVerts)} (hr : BlackPebReachDAG G s P Q) : Q.card ≤ s := by
  induction hr with
  | refl hc => exact hc
  | step _ _ _ ih => exact ih

/-- Single reversible (Bennett) pebbling move on `G`: both placing and removing a pebble on `v`
require both parents of `v` (if any) to be pebbled. -/
inductive RevPebMoveDAG (G : PebDAG) (P : Finset (Fin G.numVerts)) :
    Finset (Fin G.numVerts) → Prop where
  | place (v : Fin G.numVerts)
      (hp : ∀ u w, G.parents v = some (u, w) → u ∈ P ∧ w ∈ P) :
      RevPebMoveDAG G P (insert v P)
  | remove (v : Fin G.numVerts)
      (hp : ∀ u w, G.parents v = some (u, w) → u ∈ P ∧ w ∈ P) :
      RevPebMoveDAG G P (P.erase v)

/-- Reachability by reversible pebbling on `G` with peak pebble count `≤ s`. -/
inductive RevPebReachDAG (G : PebDAG) (s : Nat) :
    Finset (Fin G.numVerts) → Finset (Fin G.numVerts) → Prop where
  | refl {P} : P.card ≤ s → RevPebReachDAG G s P P
  | step {P Q R} :
      P.card ≤ s →
      RevPebMoveDAG G P Q →
      RevPebReachDAG G s Q R →
      RevPebReachDAG G s P R

/-- Every reversible pebbling sequence of space `s` is a valid black pebbling sequence of space `s`. -/
theorem revPeb_implies_blackPeb {G : PebDAG} {s : Nat}
    {P Q : Finset (Fin G.numVerts)} (hr : RevPebReachDAG G s P Q) :
    BlackPebReachDAG G s P Q := by
  induction hr with
  | refl hc => exact .refl hc
  | step hc hm _ ih =>
      cases hm with
      | place v hp => exact .step hc (.place v hp) ih
      | remove v _ => exact .step hc (.remove v) ih

private theorem blackPebMove_to_bwStep {G : PebDAG} {P Q : Finset (Fin G.numVerts)}
    (hm : BlackPebMoveDAG G P Q) :
    BWPebStep G ⟨P, ∅⟩ ⟨Q, ∅⟩ := by
  cases hm with
  | place v hp =>
      apply BWPebStep.placeBlack v
      intro u w hpar
      obtain ⟨hu, hw⟩ := hp u w hpar
      exact ⟨Finset.mem_union_left _ hu, Finset.mem_union_left _ hw⟩
  | remove v =>
      exact BWPebStep.removeBlack v

private theorem blackPebReach_to_bwSeq {G : PebDAG} {s : Nat}
    {P Q : Finset (Fin G.numVerts)} (hr : BlackPebReachDAG G s P Q) :
    ∃ (cfgs : List (BWPebConfig G)) (hlen : 0 < cfgs.length),
      cfgs[0]'hlen = ⟨P, ∅⟩ ∧
      cfgs[cfgs.length - 1]'(Nat.sub_lt hlen Nat.zero_lt_one) = ⟨Q, ∅⟩ ∧
      BWPebValidSeq G cfgs ∧
      ∀ c ∈ cfgs, c.card ≤ s := by
  induction hr with
  | @refl P hc =>
      refine ⟨[⟨P, ∅⟩], by simp, rfl, rfl, fun i hi => by simp at hi, fun c hmem => ?_⟩
      simp only [List.mem_singleton] at hmem; subst hmem
      simpa [BWPebConfig.card, BWPebConfig.pebbles] using hc
  | @step P Q R hc hm _ ih =>
      obtain ⟨cfgs, hlen, h0, hlast, hval, hcard⟩ := ih
      refine ⟨⟨P, ∅⟩ :: cfgs, by simp, rfl, ?_, ?_, ?_⟩
      · cases cfgs with
        | nil => simp at hlen
        | cons x xs => simpa using hlast
      · intro i hi
        cases i with
        | zero =>
            have hstep0 := blackPebMove_to_bwStep hm
            simpa [h0] using hstep0
        | succ i' =>
            exact hval i' (by simpa using hi)
      · intro c hmem
        rcases List.mem_cons.mp hmem with rfl | hrest
        · simpa [BWPebConfig.card, BWPebConfig.pebbles] using hc
        · exact hcard c hrest

/-- **Black Pebbling Simulates into Black–White Pebbling (`blackPeb_implies_bwPeb`):**
every pure black-pebbling sequence on `G` from `∅` to `{G.sink}` with peak space `≤ s` yields a
valid `BWPebTrace G` of peak `≤ s`, and hence `bwPebCost G ≤ s`. -/
theorem blackPeb_implies_bwPeb {G : PebDAG} {s : Nat}
    (hr : BlackPebReachDAG G s ∅ {G.sink}) :
    (∃ tr : BWPebTrace G, tr.peak ≤ s) ∧ bwPebCost G ≤ s := by
  obtain ⟨cfgs1, hlen1, h01, hlast1, hval1, hcard1⟩ := blackPebReach_to_bwSeq hr
  have hstepEnd : BWPebStep G ⟨{G.sink}, ∅⟩ ⟨∅, ∅⟩ := by
    simpa using (BWPebStep.removeBlack (G := G) (c := ⟨{G.sink}, ∅⟩) G.sink)
  let cfgs : List (BWPebConfig G) := cfgs1 ++ [⟨∅, ∅⟩]
  have hlen : 0 < cfgs.length := by simp [cfgs]
  have hstart : cfgs[0]'hlen = ⟨∅, ∅⟩ := by
    dsimp only [cfgs]; rw [List.getElem_append_left hlen1]; exact h01
  have hend : cfgs[cfgs.length - 1]'(Nat.sub_lt hlen Nat.zero_lt_one) = ⟨∅, ∅⟩ := by
    dsimp only [cfgs]
    rw [List.getElem_append_right (by simp)]
    simp
  have hsteps : BWPebValidSeq G cfgs := by
    intro i hi
    by_cases hlt : i + 1 < cfgs1.length
    · have hi0 : i < cfgs1.length := Nat.lt_of_succ_lt hlt
      dsimp only [cfgs]
      rw [List.getElem_append_left hi0, List.getElem_append_left hlt]
      exact hval1 i hlt
    · have heq : i + 1 = cfgs1.length := by
        simp only [cfgs, List.length_append, List.length_singleton] at hi; omega
      have hi0 : i < cfgs1.length := by omega
      dsimp only [cfgs]
      rw [List.getElem_append_left hi0, List.getElem_append_right (by omega)]
      have hidx : i = cfgs1.length - 1 := by omega
      have hsub0 : i + 1 - cfgs1.length = 0 := by omega
      simp only [hsub0, List.getElem_cons_zero]
      have hlast1' : cfgs1[i]'hi0 = ⟨{G.sink}, ∅⟩ := by
        simpa [hidx] using hlast1
      rw [hlast1']
      exact hstepEnd
  have hsink : ∃ i, ∃ hi : i < cfgs.length, G.sink ∈ (cfgs[i]'hi).pebbles := by
    refine ⟨cfgs1.length - 1, by simp [cfgs], ?_⟩
    dsimp only [cfgs]
    rw [List.getElem_append_left (Nat.sub_lt hlen1 Nat.zero_lt_one), hlast1]
    simp [BWPebConfig.pebbles]
  let tr : BWPebTrace G := ⟨cfgs, hlen, hstart, hend, hsteps, hsink⟩
  have hpeak : tr.peak ≤ s := by
    change cfgs.foldl (fun acc c => max acc c.card) 0 ≤ s
    have hfold : ∀ (xs : List (BWPebConfig G)) acc, acc ≤ s → (∀ c ∈ xs, c.card ≤ s) →
        xs.foldl (fun a c => max a c.card) acc ≤ s := by
      intro xs
      induction xs with
      | nil => intro acc ha _; exact ha
      | cons x xs ih =>
          intro acc ha hxs
          apply ih (max acc x.card) (Nat.max_le.mpr ⟨ha, hxs x List.mem_cons_self⟩)
            (fun c hc => hxs c (List.mem_cons_of_mem _ hc))
    apply hfold cfgs 0 (Nat.zero_le s)
    intro c hc
    rcases List.mem_append.mp hc with h1 | h2
    · exact hcard1 c h1
    · simp only [List.mem_singleton] at h2; subst h2
      simp [BWPebConfig.card, BWPebConfig.pebbles]
  exact ⟨⟨tr, hpeak⟩, Nat.sInf_le ⟨tr, hpeak⟩⟩

/-! ### Bridging `pyrPebDAG h` to Cook's Pyramid Lower Bound (`blackPebbling_pyramid_lower_bound`) -/

private def pyrFlip (h : Nat) (v : Fin (tri h)) : Fin (tri h) :=
  ⟨tri h - 1 - v.val, by have := v.isLt; omega⟩

private theorem pyrFlip_invol (h : Nat) (v : Fin (tri h)) : pyrFlip h (pyrFlip h v) = v := by
  ext; dsimp only [pyrFlip]; have := v.isLt; omega

private theorem pyrFlip_inj (h : Nat) {u v : Fin (tri h)} (heq : pyrFlip h u = pyrFlip h v) :
    u = v := by
  have := congrArg (pyrFlip h) heq
  simpa [pyrFlip_invol] using this

private def pyrSetToBset (h : Nat) (P : Finset (Fin (tri h))) : Fin (tri h) → Bool :=
  fun q => decide (pyrFlip h q ∈ P)

private theorem bsetCard_pyrSetToBset (h : Nat) (P : Finset (Fin (tri h))) :
    bsetCard (pyrSetToBset h P) = P.card := by
  unfold bsetCard
  have h1 : ((List.finRange (tri h)).filter (pyrSetToBset h P)).length =
      (Finset.univ.filter (fun q : Fin (tri h) => pyrSetToBset h P q = true)).card := by
    rw [← List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _)]
    congr 1
    ext q
    simp [List.mem_filter, List.mem_finRange]
  rw [h1]
  refine Finset.card_bij (fun q _ => pyrFlip h q)
    (fun q hq => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, pyrSetToBset,
        decide_eq_true_eq] at hq
      exact hq)
    (fun _ _ _ _ heq => pyrFlip_inj h heq)
    (fun v hv => ⟨pyrFlip h v, by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, pyrSetToBset, pyrFlip_invol,
        decide_eq_true_eq]
      exact hv, pyrFlip_invol h v⟩)

private theorem pyrSetToBset_insert (h : Nat) (P : Finset (Fin (tri h))) (v : Fin (tri h)) :
    pyrSetToBset h (insert v P) = insertBset (pyrSetToBset h P) (pyrFlip h v) := by
  funext q
  simp only [pyrSetToBset, insertBset]
  split_ifs with hq
  · subst hq; simp [pyrFlip_invol]
  · have hne : pyrFlip h q ≠ v := fun heq => hq (by rw [← heq, pyrFlip_invol])
    simp [Finset.mem_insert, hne]

private theorem pyrSetToBset_erase (h : Nat) (P : Finset (Fin (tri h))) (v : Fin (tri h)) :
    pyrSetToBset h (P.erase v) = eraseBset (pyrSetToBset h P) (pyrFlip h v) := by
  funext q
  simp only [pyrSetToBset, eraseBset]
  split_ifs with hq
  · subst hq; simp [pyrFlip_invol]
  · have hne : pyrFlip h q ≠ v := fun heq => hq (by rw [← heq, pyrFlip_invol])
    simp [Finset.mem_erase, hne]

private theorem pyrPebMove_to_cook {h : Nat} (hh : 1 ≤ h)
    {P Q : Finset (Fin (pyrPebDAG h hh).numVerts)}
    (hm : BlackPebMoveDAG (pyrPebDAG h hh) P Q) :
    BlackPebMove h hh (pyrSetToBset h P) (pyrSetToBset h Q) := by
  cases hm with
  | remove v =>
      let P' : Finset (Fin (tri h)) := P
      let v' : Fin (tri h) := v
      change BlackPebMove h hh (pyrSetToBset h P') (pyrSetToBset h (P'.erase v'))
      rw [pyrSetToBset_erase h P' v']
      exact BlackPebMove.remove (pyrFlip h v')
  | place v hp =>
      let P' : Finset (Fin (tri h)) := P
      let v' : Fin (tri h) := v
      change BlackPebMove h hh (pyrSetToBset h P') (pyrSetToBset h (insert v' P'))
      rw [pyrSetToBset_insert h P' v']
      have hpos : 1 ≤ tri h := tri_pos hh
      have hvlt := v'.isLt
      let p := tri h - 1 - v'.val
      have hp_lt : p < tri h := by omega
      let dec := pyrCoords h p hp_lt
      let r := dec.val.1
      let c := dec.val.2
      have hr_lt : r < h := dec.2.1
      have hc_le : c ≤ r := dec.2.2.1
      have hpeq : tri r + c = p := dec.2.2.2
      have hflip_eq : pyrFlip h v' = pyrIdx h r c hr_lt hc_le := by
        ext; simp [pyrFlip, pyrIdx, p, hpeq]
      rw [hflip_eq]
      by_cases hr1 : r + 1 < h
      · have hpar : (pyrPebDAG h hh).parents v =
            some (pyrFlip h (pyrIdx h (r + 1) c hr1 (by omega)),
                  pyrFlip h (pyrIdx h (r + 1) (c + 1) hr1 (by omega))) := by
          dsimp only [pyrPebDAG, pyrParents]
          change (if hr : r + 1 < h then _ else none) = _
          simp only [hr1, ↓reduceDIte]
          rfl
        obtain ⟨hu, hw⟩ := hp _ _ hpar
        exact BlackPebMove.placeProp r c hr1 hc_le (decide_eq_true hu) (decide_eq_true hw)
      · have hr_eq : r = h - 1 := by omega
        have hc_lt : c < h := by omega
        have hidx : pyrIdx h r c hr_lt hc_le = pyrIdx h (h - 1) c (by omega) (by omega) := by
          ext; simp [pyrIdx, hr_eq]
        rw [hidx]
        exact BlackPebMove.placeSource ⟨c, hc_lt⟩

private theorem pyrPebReach_to_cook {h : Nat} (hh : 1 ≤ h) {s : Nat}
    {P Q : Finset (Fin (pyrPebDAG h hh).numVerts)}
    (hr : BlackPebReachDAG (pyrPebDAG h hh) s P Q) :
    BlackPebReach h hh s (pyrSetToBset h P) (pyrSetToBset h Q) := by
  induction hr with
  | @refl P hc =>
      have hcard : bsetCard (pyrSetToBset h P) = P.card := bsetCard_pyrSetToBset h P
      exact .refl (hcard ▸ hc)
  | @step P Q R hc hm _ ih =>
      have hcard : bsetCard (pyrSetToBset h P) = P.card := bsetCard_pyrSetToBset h P
      exact .step (hcard ▸ hc) (pyrPebMove_to_cook hh hm) ih

/-- **Cook's Pyramid Black-Pebbling Lower Bound on `pyrPebDAG h` (`pyrPebDAG_blackPeb_lb`):**
every pure black-pebbling sequence on `pyrPebDAG h` from `∅` to `{(pyrPebDAG h hh).sink}` requires
peak pebble count at least `h`. -/
theorem pyrPebDAG_blackPeb_lb (h : Nat) (hh : 1 ≤ h) {s : Nat}
    (hr : BlackPebReachDAG (pyrPebDAG h hh) s ∅ {(pyrPebDAG h hh).sink}) :
    h ≤ s := by
  have hcook := pyrPebReach_to_cook hh hr
  have hemp : pyrSetToBset h (∅ : Finset (Fin (tri h))) = fun _ => false := by
    funext q; simp [pyrSetToBset]
  let sinkV : Fin (tri h) := (pyrPebDAG h hh).sink
  have hsink : pyrSetToBset h ({sinkV} : Finset (Fin (tri h))) =
      insertBset (fun _ => false) (pyrIdx h 0 0 hh (Nat.le_refl 0)) := by
    have hsing : ({sinkV} : Finset (Fin (tri h))) = insert sinkV ∅ := rfl
    rw [hsing, pyrSetToBset_insert h ∅ sinkV, hemp]
    congr 1
    ext; simp [pyrFlip, sinkV, pyrPebDAG, pyrIdx, tri]
  change BlackPebReach h hh s
    (pyrSetToBset h (∅ : Finset (Fin (tri h))))
    (pyrSetToBset h ({sinkV} : Finset (Fin (tri h)))) at hcook
  rw [hemp, hsink] at hcook
  have hstart : ∃ c : Fin h, HasOpenPathTo h (fun _ => false) c :=
    ⟨⟨0, by omega⟩, fun _ => 0, ⟨rfl, fun _ _ _ => Or.inl rfl,
      fun r _ _ => ⟨Nat.zero_le r, rfl⟩⟩, rfl⟩
  have hend : ∀ c : Fin h, ¬ HasOpenPathTo h
      (insertBset (fun _ => false) (pyrIdx h 0 0 hh (Nat.le_refl 0))) c := by
    intro c ⟨col, hopen, _⟩
    have h0 := (hopen.2.2 0 hh (Nat.le_refl 0)).2
    have hcol0 : col 0 = 0 := hopen.1
    have hidx : pyrIdx h 0 (col 0) hh (hopen.2.2 0 hh (Nat.le_refl 0)).1 =
        pyrIdx h 0 0 hh (Nat.le_refl 0) := by ext; simp [pyrIdx, hcol0]
    rw [hidx] at h0
    simp [insertBset] at h0
  exact blackPebbling_pyramid_lower_bound hh hcook hstart hend

/-! ### Exact Binary-Tree Black-Pebbling Lower Bound on `treePebDAG h` -/

private theorem blackPebReach_to_list {G : PebDAG} {s : Nat}
    {P Q : Finset (Fin G.numVerts)} (hr : BlackPebReachDAG G s P Q) :
    ∃ (cfgs : List (Finset (Fin G.numVerts))) (hlen : 0 < cfgs.length),
      cfgs[0]'hlen = P ∧
      cfgs[cfgs.length - 1]'(Nat.sub_lt hlen Nat.zero_lt_one) = Q ∧
      (∀ i (hi : i + 1 < cfgs.length),
        BlackPebMoveDAG G (cfgs[i]'(Nat.lt_of_succ_lt hi)) (cfgs[i + 1]'hi)) ∧
      (∀ i (hi : i < cfgs.length), (cfgs[i]'hi).card ≤ s) := by
  induction hr with
  | @refl P hc =>
      refine ⟨[P], by simp, rfl, rfl, fun i hi => by simp at hi, fun i hi => ?_⟩
      have hi0 : i = 0 := by simp at hi; omega
      subst hi0; simpa using hc
  | @step P Q R hc hm _ ih =>
      obtain ⟨cfgs, hlen, h0, hlast, hmv, hcard⟩ := ih
      refine ⟨P :: cfgs, by simp, rfl, ?_, ?_, ?_⟩
      · cases cfgs with
        | nil => simp at hlen
        | cons x xs => simpa using hlast
      · intro i hi
        cases i with
        | zero => simpa [h0] using hm
        | succ i' => exact hmv i' (by simpa using hi)
      · intro i hi
        cases i with
        | zero => simpa using hc
        | succ i' => exact hcard i' (by simpa using hi)

private theorem find_first_mem {α : Type} (cfgs : List α) (P : α → Prop) [DecidablePred P]
    {a b : Nat} (hab : a ≤ b) (hb : b < cfgs.length)
    (ha : ¬ P (cfgs[a]'(by omega))) (hpb : P (cfgs[b]'hb)) :
    ∃ (t : Nat) (ht : t < cfgs.length) (ht1 : t - 1 < cfgs.length),
      a < t ∧ t ≤ b ∧ P (cfgs[t]'ht) ∧ ¬ P (cfgs[t - 1]'ht1) := by
  induction b with
  | zero =>
      have ha0 : a = 0 := by omega
      subst ha0; exact absurd hpb ha
  | succ b' ih =>
      by_cases hprev : P (cfgs[b']'(by omega))
      · have hab' : a ≤ b' := by
          rcases Nat.eq_or_lt_of_le hab with rfl | hlt
          · exact absurd hpb ha
          · omega
        obtain ⟨t, ht, ht1, ha1, htb, hpt, hp1⟩ := ih hab' (by omega) ha hprev
        exact ⟨t, ht, ht1, ha1, by omega, hpt, hp1⟩
      · have halt : a < b' + 1 := by
          rcases Nat.eq_or_lt_of_le hab with rfl | hlt
          · exact absurd hpb ha
          · exact hlt
        exact ⟨b' + 1, hb, by omega, halt, le_rfl, hpb, hprev⟩

private theorem find_last_disj {α : Type} (cfgs : List (Finset α)) (S : Finset α)
    {a b : Nat} (hab : a ≤ b) (hb : b < cfgs.length)
    (ha : Disjoint S (cfgs[a]'(by omega))) :
    ∃ (t : Nat) (ht : t < cfgs.length), a ≤ t ∧ t ≤ b ∧ Disjoint S (cfgs[t]'ht) ∧
      ∀ j (hj : j < cfgs.length), t < j → j ≤ b → ¬ Disjoint S (cfgs[j]'hj) := by
  induction b with
  | zero =>
      have ha0 : a = 0 := by omega
      subst ha0
      exact ⟨0, hb, le_rfl, le_rfl, ha, fun j _ hj1 hj2 => by omega⟩
  | succ b' ih =>
      by_cases hdisj : Disjoint S (cfgs[b' + 1]'hb)
      · exact ⟨b' + 1, hb, hab, le_rfl, hdisj, fun j _ hj1 hj2 => by omega⟩
      · rcases Nat.eq_or_lt_of_le hab with rfl | hlt
        · exact absurd ha hdisj
        · obtain ⟨t, ht, ht1, ht2, ht3, ht4⟩ := ih (by omega) (by omega) ha
          refine ⟨t, ht, ht1, by omega, ht3, fun j hj htj hjb => ?_⟩
          rcases Nat.eq_or_lt_of_le hjb with rfl | hltj
          · exact hdisj
          · exact ht4 j hj htj (by omega)

private theorem treePeb_sub_lb {h : Nat} (hh : 1 ≤ h)
    (cfgs : List (Finset (Fin (treePebDAG h hh).numVerts)))
    (hmv : ∀ i (hi : i + 1 < cfgs.length),
      BlackPebMoveDAG (treePebDAG h hh) (cfgs[i]'(Nat.lt_of_succ_lt hi)) (cfgs[i + 1]'hi)) :
    ∀ (d : Nat), 1 ≤ d →
    ∀ (k : Nat) (hk1 : 1 ≤ k) (hkd : (k + 1) * 2 ^ (d - 1) ≤ 2 ^ h),
    ∀ (a b : Nat) (hab : a ≤ b) (hb : b < cfgs.length),
      Disjoint (treeSub h k) (cfgs[a]'(by omega)) →
      heapVert h k hk1 (by
        have h1 : 1 ≤ 2 ^ (d - 1) := Nat.one_le_two_pow
        have h2 : k + 1 ≤ (k + 1) * 2 ^ (d - 1) := Nat.le_mul_of_pos_right (k + 1) h1
        omega) ∈ cfgs[b]'hb →
      ∃ p, a ≤ p ∧ p ≤ b ∧ ∃ hp : p < cfgs.length, d ≤ (treeSub h k ∩ cfgs[p]'hp).card := by
  intro d
  induction d with
  | zero => intro hd; omega
  | succ d' ih =>
      intro _ k hk1 hkd a b hab hb ha_disj hv_mem
      simp only [Nat.add_sub_cancel] at hkd
      have hkle : k ≤ 2 ^ h - 1 := by
        have h1 : 1 ≤ 2 ^ d' := Nat.one_le_two_pow
        have h2 : k + 1 ≤ (k + 1) * 2 ^ d' := Nat.le_mul_of_pos_right (k + 1) h1
        omega
      cases d' with
      | zero =>
          refine ⟨b, hab, le_rfl, hb, ?_⟩
          exact Finset.one_le_card.mpr
            ⟨heapVert h k hk1 hkle, Finset.mem_inter.mpr ⟨heapVert_mem_treeSub hk1 hkle, hv_mem⟩⟩
      | succ d'' =>
          have hpow : 2 ^ (d'' + 1) = 2 * 2 ^ d'' := by rw [Nat.pow_succ, Nat.mul_comm]
          have hkdL : (2 * k + 1) * 2 ^ d'' ≤ 2 ^ h := by
            have hle : 2 * k + 1 ≤ 2 * (k + 1) := by omega
            calc (2 * k + 1) * 2 ^ d'' ≤ (2 * (k + 1)) * 2 ^ d'' := Nat.mul_le_mul_right _ hle
              _ = (k + 1) * (2 * 2 ^ d'') := by ring
              _ = (k + 1) * 2 ^ (d'' + 1) := by rw [← hpow]
              _ ≤ 2 ^ h := hkd
          have hkdR : (2 * k + 1 + 1) * 2 ^ d'' ≤ 2 ^ h := by
            have hle : 2 * k + 1 + 1 = 2 * (k + 1) := by omega
            calc (2 * k + 1 + 1) * 2 ^ d'' = (2 * (k + 1)) * 2 ^ d'' := by rw [hle]
              _ = (k + 1) * (2 * 2 ^ d'') := by ring
              _ = (k + 1) * 2 ^ (d'' + 1) := by rw [← hpow]
              _ ≤ 2 ^ h := hkd
          have h2k1_le : 2 * k + 1 ≤ 2 ^ h - 1 := by
            have h1 : 1 ≤ 2 ^ d'' := Nat.one_le_two_pow
            have h2 : 2 * k + 2 ≤ (2 * k + 1 + 1) * 2 ^ d'' :=
              Nat.le_mul_of_pos_right (2 * k + 2) h1
            omega
          have hv_na : heapVert h k hk1 hkle ∉ cfgs[a]'(by omega) :=
            Finset.disjoint_left.mp ha_disj (heapVert_mem_treeSub hk1 hkle)
          classical
          obtain ⟨tStar, htS_lt, htS1_lt, hatS, htSb, hv_tS, hv_prev⟩ :=
            find_first_mem cfgs (fun C => heapVert h k hk1 hkle ∈ C) hab hb hv_na hv_mem
          have htS_prev_lt : tStar - 1 + 1 < cfgs.length := by omega
          have hstep := hmv (tStar - 1) htS_prev_lt
          have hpar := treeParents_heap h hh k hk1 h2k1_le
          have hparents_in :
              heapVert h (2 * k) (by omega) (by omega) ∈ cfgs[tStar - 1]'htS1_lt ∧
              heapVert h (2 * k + 1) (by omega) h2k1_le ∈ cfgs[tStar - 1]'htS1_lt := by
            have heq_tS : tStar - 1 + 1 = tStar := by omega
            have hmemQ : heapVert h k hk1 hkle ∈ cfgs[tStar - 1 + 1]'htS_prev_lt := by
              simpa [heq_tS] using hv_tS
            generalize hQ : cfgs[tStar - 1 + 1]'htS_prev_lt = Q at hstep hmemQ
            cases hstep with
            | place v hp =>
                rcases Finset.mem_insert.mp hmemQ with hveq | hprev
                · subst hveq
                  exact hp _ _ hpar
                · exact absurd hprev hv_prev
            | remove v =>
                exact absurd (Finset.mem_of_mem_erase hmemQ) hv_prev
          have hsubL : treeSub h (2 * k) ⊆ treeSub h k := treeSub_childL_sub h k hk1
          have hsubR : treeSub h (2 * k + 1) ⊆ treeSub h k := treeSub_childR_sub h k hk1
          have hdisjLR : Disjoint (treeSub h (2 * k)) (treeSub h (2 * k + 1)) :=
            treeSub_disj_children h k hk1
          obtain ⟨aL, haL_lt, haaL, haLt, haL_disj, haL_last⟩ :=
            find_last_disj cfgs (treeSub h (2 * k)) (by omega : a ≤ tStar - 1) htS1_lt
              (Finset.disjoint_of_subset_left hsubL ha_disj)
          obtain ⟨aR, haR_lt, haaR, haRt, haR_disj, haR_last⟩ :=
            find_last_disj cfgs (treeSub h (2 * k + 1)) (by omega : a ≤ tStar - 1) htS1_lt
              (Finset.disjoint_of_subset_left hsubR ha_disj)
          by_cases hord : aL ≤ aR
          · obtain ⟨p, haRp, hpt, hp, hcardR⟩ :=
              ih (by omega) (2 * k + 1) (by omega) hkdR aR (tStar - 1) haRt (by omega)
                haR_disj hparents_in.2
            have haL_lt_p : aL < p := by
              by_contra hle
              have hp_eq : p = aR := by omega
              have hemp : (treeSub h (2 * k + 1) ∩ cfgs[p]'hp).card = 0 := by
                have hd : Disjoint (treeSub h (2 * k + 1)) (cfgs[p]'hp) := by
                  subst hp_eq; exact haR_disj
                rw [Finset.disjoint_iff_inter_eq_empty.mp hd, Finset.card_empty]
              omega
            have hnotL : ¬ Disjoint (treeSub h (2 * k)) (cfgs[p]'hp) :=
              haL_last p hp haL_lt_p hpt
            have hcardL : 1 ≤ (treeSub h (2 * k) ∩ cfgs[p]'hp).card :=
              Finset.one_le_card.mpr (Finset.not_disjoint_iff.mp hnotL |> fun ⟨x, hx1, hx2⟩ =>
                ⟨x, Finset.mem_inter.mpr ⟨hx1, hx2⟩⟩)
            have hunion :
                (treeSub h (2 * k) ∩ cfgs[p]'hp) ∪ (treeSub h (2 * k + 1) ∩ cfgs[p]'hp) ⊆
                  treeSub h k ∩ cfgs[p]'hp := by
              intro x hx
              rcases Finset.mem_union.mp hx with h1 | h2
              · exact Finset.mem_inter.mpr
                  ⟨hsubL (Finset.mem_inter.mp h1).1, (Finset.mem_inter.mp h1).2⟩
              · exact Finset.mem_inter.mpr
                  ⟨hsubR (Finset.mem_inter.mp h2).1, (Finset.mem_inter.mp h2).2⟩
            have hdisj_inter :
                Disjoint (treeSub h (2 * k) ∩ cfgs[p]'hp)
                  (treeSub h (2 * k + 1) ∩ cfgs[p]'hp) :=
              Disjoint.mono Finset.inter_subset_left Finset.inter_subset_left hdisjLR
            have htot := Finset.card_le_card hunion
            rw [Finset.card_union_of_disjoint hdisj_inter] at htot
            exact ⟨p, by omega, by omega, hp, by omega⟩
          · obtain ⟨p, haLp, hpt, hp, hcardL⟩ :=
              ih (by omega) (2 * k) (by omega) hkdL aL (tStar - 1) haLt (by omega)
                haL_disj hparents_in.1
            have haR_lt_p : aR < p := by
              by_contra hle
              have hp_eq : p = aL := by omega
              have hemp : (treeSub h (2 * k) ∩ cfgs[p]'hp).card = 0 := by
                have hd : Disjoint (treeSub h (2 * k)) (cfgs[p]'hp) := by
                  subst hp_eq; exact haL_disj
                rw [Finset.disjoint_iff_inter_eq_empty.mp hd, Finset.card_empty]
              omega
            have hnotR : ¬ Disjoint (treeSub h (2 * k + 1)) (cfgs[p]'hp) :=
              haR_last p hp haR_lt_p hpt
            have hcardR : 1 ≤ (treeSub h (2 * k + 1) ∩ cfgs[p]'hp).card :=
              Finset.one_le_card.mpr (Finset.not_disjoint_iff.mp hnotR |> fun ⟨x, hx1, hx2⟩ =>
                ⟨x, Finset.mem_inter.mpr ⟨hx1, hx2⟩⟩)
            have hunion :
                (treeSub h (2 * k) ∩ cfgs[p]'hp) ∪ (treeSub h (2 * k + 1) ∩ cfgs[p]'hp) ⊆
                  treeSub h k ∩ cfgs[p]'hp := by
              intro x hx
              rcases Finset.mem_union.mp hx with h1 | h2
              · exact Finset.mem_inter.mpr
                  ⟨hsubL (Finset.mem_inter.mp h1).1, (Finset.mem_inter.mp h1).2⟩
              · exact Finset.mem_inter.mpr
                  ⟨hsubR (Finset.mem_inter.mp h2).1, (Finset.mem_inter.mp h2).2⟩
            have hdisj_inter :
                Disjoint (treeSub h (2 * k) ∩ cfgs[p]'hp)
                  (treeSub h (2 * k + 1) ∩ cfgs[p]'hp) :=
              Disjoint.mono Finset.inter_subset_left Finset.inter_subset_left hdisjLR
            have htot := Finset.card_le_card hunion
            rw [Finset.card_union_of_disjoint hdisj_inter] at htot
            exact ⟨p, by omega, by omega, hp, by omega⟩

/-- **Exact Complete Binary-Tree Black-Pebbling Lower Bound (`treePebDAG_blackPeb_lb`):**
every pure black-pebbling sequence on `treePebDAG h` from `∅` to `{(treePebDAG h hh).sink}`
requires peak pebble count at least `h`. -/
theorem treePebDAG_blackPeb_lb (h : Nat) (hh : 1 ≤ h) {s : Nat}
    (hr : BlackPebReachDAG (treePebDAG h hh) s ∅ {(treePebDAG h hh).sink}) :
    h ≤ s := by
  obtain ⟨cfgs, hlen, h0, hlast, hmv, hcard⟩ := blackPebReach_to_list hr
  have hkd : (1 + 1) * 2 ^ (h - 1) ≤ 2 ^ h := by
    cases h with
    | zero => omega
    | succ h' => simp [Nat.pow_succ]; omega
  have hsink_eq : (treePebDAG h hh).sink = heapVert h 1 (by omega) (by
      have h2 : 2 ≤ 2 ^ h := calc
        2 = 2 ^ 1 := by simp
        _ ≤ 2 ^ h := Nat.pow_le_pow_right (by omega) hh
      omega) := by
    ext; simp [treePebDAG, heapVert]; omega
  have ha_disj : Disjoint (treeSub h 1) (cfgs[0]'hlen) := by
    rw [h0]; exact Finset.disjoint_empty_right _
  have hv_mem : heapVert h 1 (by omega) (by
      have h2 : 2 ≤ 2 ^ h := calc
        2 = 2 ^ 1 := by simp
        _ ≤ 2 ^ h := Nat.pow_le_pow_right (by omega) hh
      omega) ∈
      cfgs[cfgs.length - 1]'(Nat.sub_lt hlen Nat.zero_lt_one) := by
    rw [hlast, ← hsink_eq]; exact Finset.mem_singleton_self _
  obtain ⟨p, _, _, hp, hsub_card⟩ :=
    treePeb_sub_lb hh cfgs hmv h hh 1 le_rfl hkd 0 (cfgs.length - 1) (Nat.zero_le _)
      (Nat.sub_lt hlen Nat.zero_lt_one) ha_disj hv_mem
  have hle1 : (treeSub h 1 ∩ cfgs[p]'hp).card ≤ (cfgs[p]'hp).card :=
    Finset.card_le_card Finset.inter_subset_right
  exact Nat.le_trans hsub_card (Nat.le_trans hle1 (hcard p hp))

/-! ## Section 3: 2-OR Pebbling Contradictions (`pebORCNF`) & Line-XOR Contradictions (`lineXorCNF`) -/

/-- Semantic 2-OR value `z_v = x_v ∨ y_v` of vertex `v` under assignment `α`. -/
def orVal {G : PebDAG} (α : Assignment (2 * G.numVerts)) (v : Fin G.numVerts) : Bool :=
  α (xorVarX v) || α (xorVarY v)

/-- Single source clause `(x_v ∨ y_v)` for a source vertex `v` in `pebORCNF G`. -/
def pebORSourceClauses (G : PebDAG) (v : Fin G.numVerts) : List (Clause (2 * G.numVerts)) :=
  [ [⟨xorVarX v, true⟩, ⟨xorVarY v, true⟩] ]

/-- Two unit sink clauses `(¬x_v)` and `(¬y_v)` encoding `x_v ∨ y_v = false`. -/
def pebORSinkClauses (G : PebDAG) (v : Fin G.numVerts) : List (Clause (2 * G.numVerts)) :=
  [ [⟨xorVarX v, false⟩], [⟨xorVarY v, false⟩] ]

/-- Four width-4 propagation clauses encoding `((x_u ∨ y_u) ∧ (x_w ∨ y_w)) → (x_v ∨ y_v)`. -/
def pebORInternalClauses (G : PebDAG) (u w v : Fin G.numVerts) :
    List (Clause (2 * G.numVerts)) :=
  [ [⟨xorVarX u, false⟩, ⟨xorVarX w, false⟩, ⟨xorVarX v, true⟩, ⟨xorVarY v, true⟩],
    [⟨xorVarX u, false⟩, ⟨xorVarY w, false⟩, ⟨xorVarX v, true⟩, ⟨xorVarY v, true⟩],
    [⟨xorVarY u, false⟩, ⟨xorVarX w, false⟩, ⟨xorVarX v, true⟩, ⟨xorVarY v, true⟩],
    [⟨xorVarY u, false⟩, ⟨xorVarY w, false⟩, ⟨xorVarX v, true⟩, ⟨xorVarY v, true⟩] ]

/-- Clauses emitted for vertex `v` in `pebORCNF G`. -/
def pebORVertexClauses (G : PebDAG) (v : Fin G.numVerts) : List (Clause (2 * G.numVerts)) :=
  match G.parents v with
  | none => pebORSourceClauses G v
  | some (u, w) => pebORInternalClauses G u w v

/-- Ben-Sasson's 2-OR substituted pebbling `4`-CNF `pebORCNF G` over `2 * G.numVerts` variables. -/
def pebORCNF (G : PebDAG) : CNF (2 * G.numVerts) :=
  (List.finRange G.numVerts).flatMap (pebORVertexClauses G) ++ pebORSinkClauses G G.sink

/-- Every clause of `pebORCNF G` has width at most `4`. -/
theorem cnfWidth_pebORCNF_le_4 (G : PebDAG) : cnfWidth (pebORCNF G) ≤ 4 := by
  apply cnfWidth_le_of_all
  intro c hc
  have hlen : c.length ≤ 4 := by
    simp only [pebORCNF, List.mem_append, List.mem_flatMap] at hc
    rcases hc with ⟨v, _, hcv⟩ | hsink
    · unfold pebORVertexClauses at hcv
      cases hpar : G.parents v with
      | none =>
          rw [hpar] at hcv
          simp only [pebORSourceClauses, List.mem_singleton] at hcv
          subst hcv; simp
      | some uw =>
          rw [hpar] at hcv
          simp only [pebORInternalClauses, List.mem_cons, List.not_mem_nil, or_false] at hcv
          rcases hcv with rfl | rfl | rfl | rfl <;> simp
    · simp only [pebORSinkClauses, List.mem_cons, List.not_mem_nil, or_false] at hsink
      rcases hsink with rfl | rfl <;> simp
  exact Nat.le_trans (clauseWidth_le_length c) hlen

private theorem length_flatMap_le_const_or {α β : Type} (f : α → List β) (B : Nat)
    (hf : ∀ a, (f a).length ≤ B) : ∀ xs : List α, (xs.flatMap f).length ≤ xs.length * B
  | [] => by simp
  | x :: xs => by
      simp only [List.flatMap_cons, List.length_append, List.length_cons]
      have hx := hf x
      have hxs := length_flatMap_le_const_or f B hf xs
      calc
        (f x).length + (xs.flatMap f).length ≤ B + xs.length * B := Nat.add_le_add hx hxs
        _ = (xs.length + 1) * B := by rw [Nat.add_mul, Nat.one_mul, Nat.add_comm B]

/-- `pebORCNF G` contains at most `4 * G.numVerts + 2` clauses. -/
theorem pebORCNF_length_le (G : PebDAG) :
    (pebORCNF G).length ≤ 4 * G.numVerts + 2 := by
  have hbound : ∀ v : Fin G.numVerts, (pebORVertexClauses G v).length ≤ 4 := by
    intro v; unfold pebORVertexClauses
    cases G.parents v <;> simp [pebORSourceClauses, pebORInternalClauses]
  have hflat := length_flatMap_le_const_or (pebORVertexClauses G) 4 hbound (List.finRange G.numVerts)
  simp only [List.length_finRange] at hflat
  simp only [pebORCNF, List.length_append, pebORSinkClauses, List.length_cons, List.length_nil]
  omega

/-- Choice-free unsatisfiability of `pebORCNF G` for every `G : PebDAG`. -/
theorem pebORCNF_unsat (G : PebDAG) : CNF.Unsatisfiable (pebORCNF G) := by
  intro α
  cases hev : CNF.eval (pebORCNF G) α with
  | false => rfl
  | true =>
      exfalso
      have hall := (CNF.eval_eq_true_iff (pebORCNF G) α).mp hev
      have htrue : ∀ v : Fin G.numVerts, orVal α v = true := by
        intro v
        induction hv : v.val using Nat.strong_induction_on generalizing v with
        | h k ih =>
            cases hpar : G.parents v with
            | none =>
                have hc : [⟨xorVarX v, true⟩, ⟨xorVarY v, true⟩] ∈ pebORCNF G := by
                  simp only [pebORCNF, List.mem_append, List.mem_flatMap]
                  left; refine ⟨v, List.mem_finRange v, ?_⟩
                  simp [pebORVertexClauses, hpar, pebORSourceClauses]
                have hce := hall _ hc
                simp only [Clause.eval, Lit.eval, List.any_cons, List.any_nil, Bool.or_false,
                  Bool.bne_false] at hce
                simpa [orVal] using hce
            | some uw =>
                obtain ⟨u, w⟩ := uw
                obtain ⟨hu_lt, hw_lt⟩ := G.acyclic v u w hpar
                have hu : orVal α u = true := ih u.val (by omega) u rfl
                have hw : orVal α w = true := ih w.val (by omega) w rfl
                have hmem : ∀ c ∈ pebORInternalClauses G u w v, c ∈ pebORCNF G := by
                  intro c hc
                  simp only [pebORCNF, List.mem_append, List.mem_flatMap]
                  left; refine ⟨v, List.mem_finRange v, ?_⟩
                  simp [pebORVertexClauses, hpar, hc]
                simp only [orVal, Bool.or_eq_true] at hu hw
                rcases hu with hux | huy <;> rcases hw with hwx | hwy
                · have hce := hall
                    [⟨xorVarX u, false⟩, ⟨xorVarX w, false⟩, ⟨xorVarX v, true⟩, ⟨xorVarY v, true⟩]
                    (hmem _ (by simp [pebORInternalClauses]))
                  simp only [Clause.eval, Lit.eval, List.any_cons, List.any_nil, Bool.or_false,
                    hux, hwx] at hce
                  simpa [orVal] using hce
                · have hce := hall
                    [⟨xorVarX u, false⟩, ⟨xorVarY w, false⟩, ⟨xorVarX v, true⟩, ⟨xorVarY v, true⟩]
                    (hmem _ (by simp [pebORInternalClauses]))
                  simp only [Clause.eval, Lit.eval, List.any_cons, List.any_nil, Bool.or_false,
                    hux, hwy] at hce
                  simpa [orVal] using hce
                · have hce := hall
                    [⟨xorVarY u, false⟩, ⟨xorVarX w, false⟩, ⟨xorVarX v, true⟩, ⟨xorVarY v, true⟩]
                    (hmem _ (by simp [pebORInternalClauses]))
                  simp only [Clause.eval, Lit.eval, List.any_cons, List.any_nil, Bool.or_false,
                    huy, hwx] at hce
                  simpa [orVal] using hce
                · have hce := hall
                    [⟨xorVarY u, false⟩, ⟨xorVarY w, false⟩, ⟨xorVarX v, true⟩, ⟨xorVarY v, true⟩]
                    (hmem _ (by simp [pebORInternalClauses]))
                  simp only [Clause.eval, Lit.eval, List.any_cons, List.any_nil, Bool.or_false,
                    huy, hwy] at hce
                  simpa [orVal] using hce
      have hs := htrue G.sink
      have hx : Clause.eval [⟨xorVarX G.sink, false⟩] α = true :=
        hall [⟨xorVarX G.sink, false⟩] (by simp [pebORCNF, pebORSinkClauses])
      have hy : Clause.eval [⟨xorVarY G.sink, false⟩] α = true :=
        hall [⟨xorVarY G.sink, false⟩] (by simp [pebORCNF, pebORSinkClauses])
      simp only [Clause.eval, Lit.eval, List.any_cons, List.any_nil, Bool.or_false] at hx hy
      dsimp only [orVal] at hs
      cases hxv : α (xorVarX G.sink) <;> cases hyv : α (xorVarY G.sink) <;> simp_all

/-! ### Line-XOR Implication Chain `4`-CNF (`lineXorCNF h`) -/

/-- Even XOR variable `x_i` for vertex `i ≤ h` in `lineXorCNF h`. -/
def lineVarX (h : Nat) (i : Fin (h + 1)) : Fin (2 * (h + 1)) :=
  ⟨2 * i.val, by omega⟩

/-- Odd XOR variable `y_i` for vertex `i ≤ h` in `lineXorCNF h`. -/
def lineVarY (h : Nat) (i : Fin (h + 1)) : Fin (2 * (h + 1)) :=
  ⟨2 * i.val + 1, by omega⟩

/-- Semantic XOR value `x_i ⊕ y_i` of vertex `i` in `lineXorCNF h`. -/
def lineXorVal {h : Nat} (α : Assignment (2 * (h + 1))) (i : Fin (h + 1)) : Bool :=
  α (lineVarX h i) != α (lineVarY h i)

/-- Two width-2 source clauses encoding `x_0 ⊕ y_0 = true`. -/
def lineXorSourceClauses (h : Nat) : List (Clause (2 * (h + 1))) :=
  let v0 : Fin (h + 1) := ⟨0, Nat.succ_pos h⟩
  [ [⟨lineVarX h v0, true⟩, ⟨lineVarY h v0, true⟩],
    [⟨lineVarX h v0, false⟩, ⟨lineVarY h v0, false⟩] ]

/-- Two width-2 sink clauses encoding `x_h ⊕ y_h = false`. -/
def lineXorSinkClauses (h : Nat) : List (Clause (2 * (h + 1))) :=
  let vh : Fin (h + 1) := ⟨h, Nat.lt_succ_self h⟩
  [ [⟨lineVarX h vh, true⟩, ⟨lineVarY h vh, false⟩],
    [⟨lineVarX h vh, false⟩, ⟨lineVarY h vh, true⟩] ]

/-- Four width-4 propagation clauses encoding `(x_i ⊕ y_i = true) → (x_{i+1} ⊕ y_{i+1} = true)`. -/
def lineXorStepClauses (h : Nat) (i : Fin h) : List (Clause (2 * (h + 1))) :=
  let u : Fin (h + 1) := ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
  let v : Fin (h + 1) := ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩
  [ [⟨lineVarX h u, false⟩, ⟨lineVarY h u, true⟩, ⟨lineVarX h v, true⟩, ⟨lineVarY h v, true⟩],
    [⟨lineVarX h u, false⟩, ⟨lineVarY h u, true⟩, ⟨lineVarX h v, false⟩, ⟨lineVarY h v, false⟩],
    [⟨lineVarX h u, true⟩, ⟨lineVarY h u, false⟩, ⟨lineVarX h v, true⟩, ⟨lineVarY h v, true⟩],
    [⟨lineVarX h u, true⟩, ⟨lineVarY h u, false⟩, ⟨lineVarX h v, false⟩, ⟨lineVarY h v, false⟩] ]

/-- The `h`-step 2-XOR implication chain `4`-CNF over `2 * (h + 1)` variables. -/
def lineXorCNF (h : Nat) : CNF (2 * (h + 1)) :=
  lineXorSourceClauses h ++
    (List.finRange h).flatMap (lineXorStepClauses h) ++
    lineXorSinkClauses h

/-- Every clause of `lineXorCNF h` has width at most `4`. -/
theorem cnfWidth_lineXorCNF_le_4 (h : Nat) : cnfWidth (lineXorCNF h) ≤ 4 := by
  apply cnfWidth_le_of_all
  intro c hc
  have hlen : c.length ≤ 4 := by
    simp only [lineXorCNF, List.mem_append, List.mem_flatMap] at hc
    rcases hc with (hsrc | ⟨i, _, hst⟩) | hsink
    · simp only [lineXorSourceClauses, List.mem_cons, List.not_mem_nil, or_false] at hsrc
      rcases hsrc with rfl | rfl <;> simp
    · simp only [lineXorStepClauses, List.mem_cons, List.not_mem_nil, or_false] at hst
      rcases hst with rfl | rfl | rfl | rfl <;> simp
    · simp only [lineXorSinkClauses, List.mem_cons, List.not_mem_nil, or_false] at hsink
      rcases hsink with rfl | rfl <;> simp
  exact Nat.le_trans (clauseWidth_le_length c) hlen

/-- `lineXorCNF h` has exactly `4 * h + 4` clauses. -/
theorem lineXorCNF_length (h : Nat) : (lineXorCNF h).length = 4 * h + 4 := by
  have hflat : ∀ (xs : List (Fin h)),
      (xs.flatMap (lineXorStepClauses h)).length = 4 * xs.length := by
    intro xs
    induction xs with
    | nil => rfl
    | cons x xs ih =>
        simp only [List.flatMap_cons, List.length_append, List.length_cons, ih]
        have h4 : (lineXorStepClauses h x).length = 4 := rfl
        omega
  simp only [lineXorCNF, List.length_append, hflat, List.length_finRange]
  have hs1 : (lineXorSourceClauses h).length = 2 := rfl
  have hs2 : (lineXorSinkClauses h).length = 2 := rfl
  omega

/-- Choice-free unsatisfiability of `lineXorCNF h` for every `h : Nat`. -/
theorem lineXorCNF_unsat (h : Nat) : CNF.Unsatisfiable (lineXorCNF h) := by
  intro α
  cases hev : CNF.eval (lineXorCNF h) α with
  | false => rfl
  | true =>
      exfalso
      have hall := (CNF.eval_eq_true_iff (lineXorCNF h) α).mp hev
      have htrue : ∀ k (hk : k < h + 1), lineXorVal α ⟨k, hk⟩ = true := by
        intro k
        induction k with
        | zero =>
            intro hk
            let v0 : Fin (h + 1) := ⟨0, Nat.succ_pos h⟩
            have hc1 := hall [⟨lineVarX h v0, true⟩, ⟨lineVarY h v0, true⟩]
              (by simp [lineXorCNF, lineXorSourceClauses, v0])
            have hc2 := hall [⟨lineVarX h v0, false⟩, ⟨lineVarY h v0, false⟩]
              (by simp [lineXorCNF, lineXorSourceClauses, v0])
            simp only [Clause.eval, Lit.eval, List.any_cons, List.any_nil, Bool.or_false] at hc1 hc2
            dsimp only [lineXorVal]
            cases h1 : α (lineVarX h v0) <;> cases h2 : α (lineVarY h v0) <;> simp_all [v0]
        | succ k' ih =>
            intro hk
            have hprev := ih (by omega)
            let i : Fin h := ⟨k', by omega⟩
            let u : Fin (h + 1) := ⟨k', by omega⟩
            let v : Fin (h + 1) := ⟨k' + 1, hk⟩
            have hmem : ∀ c ∈ lineXorStepClauses h i, c ∈ lineXorCNF h := fun c hc => by
              simp only [lineXorCNF, List.mem_append, List.mem_flatMap]
              left; right; exact ⟨i, List.mem_finRange i, hc⟩
            have hc1 := hall
              [⟨lineVarX h u, false⟩, ⟨lineVarY h u, true⟩, ⟨lineVarX h v, true⟩, ⟨lineVarY h v, true⟩]
              (hmem _ (by simp [lineXorStepClauses, i, u, v]))
            have hc2 := hall
              [⟨lineVarX h u, false⟩, ⟨lineVarY h u, true⟩, ⟨lineVarX h v, false⟩, ⟨lineVarY h v, false⟩]
              (hmem _ (by simp [lineXorStepClauses, i, u, v]))
            have hc3 := hall
              [⟨lineVarX h u, true⟩, ⟨lineVarY h u, false⟩, ⟨lineVarX h v, true⟩, ⟨lineVarY h v, true⟩]
              (hmem _ (by simp [lineXorStepClauses, i, u, v]))
            have hc4 := hall
              [⟨lineVarX h u, true⟩, ⟨lineVarY h u, false⟩, ⟨lineVarX h v, false⟩, ⟨lineVarY h v, false⟩]
              (hmem _ (by simp [lineXorStepClauses, i, u, v]))
            simp only [Clause.eval, Lit.eval, List.any_cons, List.any_nil, Bool.or_false]
              at hc1 hc2 hc3 hc4
            dsimp only [lineXorVal] at hprev ⊢
            cases h1 : α (lineVarX h u) <;> cases h2 : α (lineVarY h u) <;>
              cases h3 : α (lineVarX h v) <;> cases h4 : α (lineVarY h v) <;> simp_all [u, v]
      let vh : Fin (h + 1) := ⟨h, Nat.lt_succ_self h⟩
      have hh := htrue h (Nat.lt_succ_self h)
      have hs1 := hall [⟨lineVarX h vh, true⟩, ⟨lineVarY h vh, false⟩]
        (by simp [lineXorCNF, lineXorSinkClauses, vh])
      have hs2 := hall [⟨lineVarX h vh, false⟩, ⟨lineVarY h vh, true⟩]
        (by simp [lineXorCNF, lineXorSinkClauses, vh])
      simp only [Clause.eval, Lit.eval, List.any_cons, List.any_nil, Bool.or_false] at hs1 hs2
      dsimp only [lineXorVal] at hh
      cases h1 : α (lineVarX h vh) <;> cases h2 : α (lineVarY h vh) <;> simp_all [vh]

end PNP.BenSassonTreeVsDAGSpaceCore

