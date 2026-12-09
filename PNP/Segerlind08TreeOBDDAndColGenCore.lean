/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Segerlind08ReorderingAndResKCore
import PNP.TreeCPVsDAGCP
import PNP.ParisWilkieWoodsHalvingCompiler
import PNP.KrajicekRLogWPHPUpperBounds

/-!
# Segerlind (2008) Arbitrary-Order `Tree-OBDD` vs. `DAGRes` & `ColGen_d` Core

Formalizes the arbitrary-order proof systems, Separation 1 (`Tree-OBDD ≰_p DAGRes`), and
`ColGen_d` (Theorem 21, Lemma 18, Corollary 23) of Nathan Segerlind,
*On the Relative Efficiency of Resolution-Like Proofs and Ordered Binary Decision Diagram Proofs*
(CCC 2008 / ECCC TR07-126):

1. **Section 1 — Arbitrary-Order `Tree-OBDD`, `OBDD(∧, ∃)`, & `Res(O(log n))` Proof Systems:**
   - Defines tree-like OBDD refutations (`TreeOBDDTree`, `TreeOBDDProof`, `TreeOBDDAnyOrderProof`),
     packages `treeOBDDAnyOrderCNFSystem`, `obddAnyOrderProjCNFSystem`, and
     `resLogNCNFSystem := rLogVarSystem 1` as `CNFProofSystem`s, proves soundness, and lifts
     Reordering Lemma 14 to `TreeOBDDProof` (`segerlind_reordering_lemma14_treeOBDD`).
2. **Section 2 — Separation 1 (`Tree-OBDD ≰_p DAGRes` over Arbitrary Variable Orderings):**
   - Compiles any `TreeOBDDProof (Equiv.refl _)` on `2 * N * m` variables into a two-party
     `RealProtocol` of depth `O((log S)^2)` via `topTarget_spec` binary search and `5/6`-centroid
     balancing (`Nat.log 2 (nodeCount ^ 4)` potential).
   - Combines `pebIndCNF_realProtocol_depth_lb`, a neg-width-5 polynomial `DAGResProof` of
     `pebIndCNF`, Corollary 9, Lemma 12, and Reordering Lemma 14 to prove
     `treeOBDDAnyOrder_cannot_p_simulate_dagRes : ¬ PSimulates treeOBDDAnyOrderCNFSystem dagResSystem`.
3. **Section 3 — Segerlind §6 `ColGen_d`, Theorem 21, Lemma 18, & Corollary 23:**
   - Formalizes `colGenCNF d` (`Gen_d ∪ Col_d`), proves the neg-width-4 polynomial `DAGResProof`
     of Appendix B (**Theorem 21**), satisfiability/pullback (**Lemma 18**), and polynomial
     `DAGResProof` of `permBlowupCNF (4 * N ^ 3) _ (colGenCNF d)` (**Corollary 23**).
-/

namespace PNP.Segerlind08TreeOBDDAndColGenCore

open PNP.FiniteSearch
open PNP.SATCertificate hiding Word
open PNP.PigeonholeTreeResolution hiding Word
open PNP.DAGResolutionWidthSize
open PNP.BoundedDepthFregeAndInterpolation hiding Word
open PNP.BussFregePHP (cnfSize cnfSize_le PSimulates)
open PNP.BussPudlakLiarGame (ceilLog2 le_two_pow_ceilLog2 two_pow_ceilLog2_le ceilLog2_mono
  ceilLog2_two_pow)
open PNP.MonotoneKWAndRazborovBarrier
open PNP.OptimalProofSystems
open PNP.OBDDProofSystemCore
open PNP.OBDDFeasibleInterpolation
open PNP.ResKCoreAndHierarchy
open PNP.WeakPigeonholeComposition
open PNP.KrajicekRLogAndWPHPCore
open PNP.KrajicekRLogWPHPUpperBounds
open PNP.TreeCPCommunicationCore
open PNP.TreeCPDensityCore
open PNP.TreeCPVsDAGCP
open PNP.ParisWilkieWoodsHalvingCore
open PNP.ParisWilkieWoodsHalvingCompiler
open PNP.Segerlind08ReorderingAndResKCore

/-! ## Section 1: Arbitrary-Order `Tree-OBDD`, `OBDD(∧, ∃)`, & `Res(O(log n))` Proof Systems -/

/-- Tree-like `OBDD(∧, ∃, weaken)` derivation tree over `n` Boolean variables. -/
inductive TreeOBDDTree (n : Nat) where
  | axiomNode (c : Clause n) (D : OBDD n)
  | weakenNode (D : OBDD n) (child : TreeOBDDTree n)
  | projNode (v : Fin n) (D : OBDD n) (child : TreeOBDDTree n)
  | conjNode (D : OBDD n) (left right : TreeOBDDTree n)

/-- Root OBDD derived at the top of a `TreeOBDDTree`. -/
def TreeOBDDTree.obdd {n : Nat} : TreeOBDDTree n → OBDD n
  | .axiomNode _ D => D
  | .weakenNode D _ => D
  | .projNode _ D _ => D
  | .conjNode D _ _ => D

/-- Total OBDD size (`∑ |D_u|`) summed over all nodes of a `TreeOBDDTree`. -/
def TreeOBDDTree.size {n : Nat} : TreeOBDDTree n → Nat
  | .axiomNode _ D => D.size
  | .weakenNode D ch => D.size + ch.size
  | .projNode _ D ch => D.size + ch.size
  | .conjNode D l r => D.size + l.size + r.size

/-- Number of tree nodes in a `TreeOBDDTree`. -/
def TreeOBDDTree.nodeCount {n : Nat} : TreeOBDDTree n → Nat
  | .axiomNode _ _ => 1
  | .weakenNode _ ch => 1 + ch.nodeCount
  | .projNode _ _ ch => 1 + ch.nodeCount
  | .conjNode _ l r => 1 + l.nodeCount + r.nodeCount

/-- Recursive validity verifier for a `π`-ordered `TreeOBDDTree` against `cnf`. -/
def TreeOBDDTree.isValid {n : Nat} (π : Equiv.Perm (Fin n)) (cnf : CNF n) :
    TreeOBDDTree n → Bool
  | .axiomNode c D =>
      decide (c ∈ cnf) && WellOrderedOBDD π D && obddImplies π (clauseOBDD π c) D
  | .weakenNode D ch =>
      WellOrderedOBDD π D && obddImplies π ch.obdd D && ch.isValid π cnf
  | .projNode v D ch =>
      WellOrderedOBDD π D && obddImplies π (obddExists π v ch.obdd) D && ch.isValid π cnf
  | .conjNode D l r =>
      WellOrderedOBDD π D && obddImpliesPair π l.obdd r.obdd D &&
      l.isValid π cnf && r.isValid π cnf

/-- Every valid `TreeOBDDTree` has a well-ordered root OBDD. -/
theorem TreeOBDDTree.wellOrdered_root {n : Nat} {π : Equiv.Perm (Fin n)} {cnf : CNF n}
    {t : TreeOBDDTree n} (hv : t.isValid π cnf = true) :
    WellOrderedOBDD π t.obdd = true := by
  cases t with
  | axiomNode c D =>
      simp only [TreeOBDDTree.isValid, Bool.and_eq_true] at hv; exact hv.1.2
  | weakenNode D ch =>
      simp only [TreeOBDDTree.isValid, Bool.and_eq_true] at hv; exact hv.1.1
  | projNode v D ch =>
      simp only [TreeOBDDTree.isValid, Bool.and_eq_true] at hv; exact hv.1.1
  | conjNode D l r =>
      simp only [TreeOBDDTree.isValid, Bool.and_eq_true] at hv; exact hv.1.1.1

/-- Every valid `TreeOBDDTree` has `1 ≤ t.nodeCount` and `t.nodeCount ≤ t.size`. -/
theorem TreeOBDDTree.nodeCount_le_size {n : Nat} {π : Equiv.Perm (Fin n)} {cnf : CNF n} :
    ∀ {t : TreeOBDDTree n}, t.isValid π cnf = true → 1 ≤ t.nodeCount ∧ t.nodeCount ≤ t.size
  | .axiomNode c D, hv => by
      have hord : WellOrderedOBDD π D = true := TreeOBDDTree.wellOrdered_root hv
      have hroot : D.root < D.nodes.length := (wellOrderedOBDD_iff.mp hord).1
      dsimp only [TreeOBDDTree.nodeCount, TreeOBDDTree.size, OBDD.size]
      omega
  | .weakenNode D ch, hv => by
      simp only [TreeOBDDTree.isValid, Bool.and_eq_true] at hv
      have hroot : D.root < D.nodes.length := (wellOrderedOBDD_iff.mp hv.1.1).1
      have ih := TreeOBDDTree.nodeCount_le_size hv.2
      dsimp only [TreeOBDDTree.nodeCount, TreeOBDDTree.size, OBDD.size]; omega
  | .projNode v D ch, hv => by
      simp only [TreeOBDDTree.isValid, Bool.and_eq_true] at hv
      have hroot : D.root < D.nodes.length := (wellOrderedOBDD_iff.mp hv.1.1).1
      have ih := TreeOBDDTree.nodeCount_le_size hv.2
      dsimp only [TreeOBDDTree.nodeCount, TreeOBDDTree.size, OBDD.size]; omega
  | .conjNode D l r, hv => by
      simp only [TreeOBDDTree.isValid, Bool.and_eq_true] at hv
      have hroot : D.root < D.nodes.length := (wellOrderedOBDD_iff.mp hv.1.1.1).1
      have ihl := TreeOBDDTree.nodeCount_le_size hv.1.2
      have ihr := TreeOBDDTree.nodeCount_le_size hv.2
      dsimp only [TreeOBDDTree.nodeCount, TreeOBDDTree.size, OBDD.size]; omega

/-- Soundness of a valid `TreeOBDDTree`: every satisfying assignment of `cnf` satisfies `t.obdd`. -/
theorem TreeOBDDTree.eval_of_sat {n : Nat} {π : Equiv.Perm (Fin n)} {cnf : CNF n} :
    ∀ {t : TreeOBDDTree n}, t.isValid π cnf = true →
      ∀ a : Assignment n, cnf.eval a = true → evalOBDD t.obdd a = true
  | .axiomNode c D, hv, a, hsat => by
      simp only [TreeOBDDTree.isValid, Bool.and_eq_true, decide_eq_true_eq] at hv
      have hc : c.eval a = true := List.all_eq_true.mp hsat c hv.1.1
      have hcl_ord := wellOrdered_clauseOBDD π c
      have hcl_ev : evalOBDD (clauseOBDD π c) a = true := by rw [evalOBDD_clauseOBDD]; exact hc
      exact (obddImplies_iff hcl_ord hv.1.2).2.mp hv.2 a hcl_ev
  | .weakenNode D ch, hv, a, hsat => by
      simp only [TreeOBDDTree.isValid, Bool.and_eq_true] at hv
      have hch_ev := TreeOBDDTree.eval_of_sat hv.2 a hsat
      exact (obddImplies_iff (TreeOBDDTree.wellOrdered_root hv.2) hv.1.1).2.mp hv.1.2 a hch_ev
  | .projNode v D ch, hv, a, hsat => by
      simp only [TreeOBDDTree.isValid, Bool.and_eq_true] at hv
      have hch_ord := TreeOBDDTree.wellOrdered_root hv.2
      have hch_ev := TreeOBDDTree.eval_of_sat hv.2 a hsat
      have hex_ord := (obddExists_spec hch_ord v).1
      have hex_ev := evalOBDD_imp_obddExists hch_ord v hch_ev
      exact (obddImplies_iff hex_ord hv.1.1).2.mp hv.1.2 a hex_ev
  | .conjNode D l r, hv, a, hsat => by
      simp only [TreeOBDDTree.isValid, Bool.and_eq_true] at hv
      have hl_ev := TreeOBDDTree.eval_of_sat hv.1.2 a hsat
      have hr_ev := TreeOBDDTree.eval_of_sat hv.2 a hsat
      exact (obddImpliesPair_iff (TreeOBDDTree.wellOrdered_root hv.1.2)
        (TreeOBDDTree.wellOrdered_root hv.2) hv.1.1.1).2.mp hv.1.1.2 a hl_ev hr_ev

/-- Fixed-order tree-like `OBDD(∧, ∃, weaken)` refutation of `cnf`. -/
structure TreeOBDDProof {n : Nat} (π : Equiv.Perm (Fin n)) (cnf : CNF n) where
  tree : TreeOBDDTree n
  valid : tree.isValid π cnf = true
  root_false : tree.obdd = OBDD.falseConst n

/-- Total OBDD size of a `TreeOBDDProof`. -/
def TreeOBDDProof.size {n : Nat} {π : Equiv.Perm (Fin n)} {cnf : CNF n}
    (P : TreeOBDDProof π cnf) : Nat :=
  P.tree.size

/-- Soundness of fixed-order `TreeOBDDProof`. -/
theorem treeOBDD_sound {n : Nat} {π : Equiv.Perm (Fin n)} {cnf : CNF n}
    (P : TreeOBDDProof π cnf) : cnf.Unsatisfiable := by
  intro a
  by_contra h
  have hsat : cnf.eval a = true := Bool.eq_true_of_not_eq_false h
  have hev := TreeOBDDTree.eval_of_sat P.valid a hsat
  rw [P.root_false, evalOBDD_falseConst] at hev
  cases hev

/-- Arbitrary-order tree-like OBDD refutation (`∃ π, TreeOBDDProof π cnf`). -/
structure TreeOBDDAnyOrderProof {n : Nat} (cnf : CNF n) where
  order : Equiv.Perm (Fin n)
  proof : TreeOBDDProof order cnf

/-- Arbitrary-order tree-like OBDD packaged as a `CNFProofSystem`. -/
def treeOBDDAnyOrderCNFSystem : CNFProofSystem where
  Proof := fun cnf => TreeOBDDAnyOrderProof cnf
  size := fun P => P.proof.size
  sound := fun P => treeOBDD_sound P.proof

/-- Arbitrary-order DAG `OBDD(∧, ∃)` refutation (`∃ π, OBDDProjProof π cnf`). -/
structure OBDDAnyOrderProjProof {n : Nat} (cnf : CNF n) where
  order : Equiv.Perm (Fin n)
  proof : OBDDProjProof order cnf

/-- Arbitrary-order DAG `OBDD(∧, ∃)` packaged as a `CNFProofSystem`. -/
def obddAnyOrderProjCNFSystem : CNFProofSystem where
  Proof := fun cnf => OBDDAnyOrderProjProof cnf
  size := fun P => P.proof.totalSize
  sound := fun P => obddProj_sound P.proof

/-- `Res(O(log n))` (`rLogVarSystem 1`) packaged as a `CNFProofSystem`. -/
def resLogNCNFSystem : CNFProofSystem := rLogVarSystem 1

/-- Pull back every node of a `TreeOBDDTree N` along `(emb, base, mapClause)`. -/
def pullbackTreeOBDDTree {m N : Nat} (emb : Fin m → Fin N) (base : Assignment N)
    (mapClause : Clause N → Clause m) : TreeOBDDTree N → TreeOBDDTree m
  | .axiomNode c D => .axiomNode (mapClause c) (pullbackOBDD emb base D)
  | .weakenNode D ch => .weakenNode (pullbackOBDD emb base D) (pullbackTreeOBDDTree emb base mapClause ch)
  | .projNode _ D ch => .weakenNode (pullbackOBDD emb base D) (pullbackTreeOBDDTree emb base mapClause ch)
  | .conjNode D l r =>
      .conjNode (pullbackOBDD emb base D)
        (pullbackTreeOBDDTree emb base mapClause l) (pullbackTreeOBDDTree emb base mapClause r)

private theorem pullbackTreeOBDDTree_obdd {m N : Nat} (emb : Fin m → Fin N) (base : Assignment N)
    (mapClause : Clause N → Clause m) (t : TreeOBDDTree N) :
    (pullbackTreeOBDDTree emb base mapClause t).obdd = pullbackOBDD emb base t.obdd := by
  cases t <;> rfl

/-- `pullbackTreeOBDDTree` preserves exact OBDD size. -/
theorem pullbackTreeOBDDTree_size {m N : Nat} (emb : Fin m → Fin N) (base : Assignment N)
    (mapClause : Clause N → Clause m) :
    ∀ t : TreeOBDDTree N, (pullbackTreeOBDDTree emb base mapClause t).size = t.size
  | .axiomNode _ D => pullbackOBDD_size emb base D
  | .weakenNode D ch => by
      simp [pullbackTreeOBDDTree, TreeOBDDTree.size, pullbackOBDD_size,
        pullbackTreeOBDDTree_size emb base mapClause ch]
  | .projNode _ D ch => by
      simp [pullbackTreeOBDDTree, TreeOBDDTree.size, pullbackOBDD_size,
        pullbackTreeOBDDTree_size emb base mapClause ch]
  | .conjNode D l r => by
      simp [pullbackTreeOBDDTree, TreeOBDDTree.size, pullbackOBDD_size,
        pullbackTreeOBDDTree_size emb base mapClause l,
        pullbackTreeOBDDTree_size emb base mapClause r]

/-- Size-preserving pullback of a `TreeOBDDProof` along an order-reflecting restriction. -/
def pullbackTreeOBDDProof {m N : Nat} {π_small : Equiv.Perm (Fin m)} {π_big : Equiv.Perm (Fin N)}
    {cnf_small : CNF m} {cnf_big : CNF N}
    (emb : Fin m → Fin N) (base : Assignment N) (mapClause : Clause N → Clause m)
    (hinj : Function.Injective emb)
    (hmono : ∀ u v : Fin m, (π_big.symm (emb u)).val < (π_big.symm (emb v)).val →
      (π_small.symm u).val < (π_small.symm v).val)
    (hclause : ∀ C ∈ cnf_big, mapClause C ∈ cnf_small ∧
      ∀ x : Assignment m, (mapClause C).eval x = true → C.eval (liftAssign emb base x) = true)
    (P : TreeOBDDProof π_big cnf_big) : TreeOBDDProof π_small cnf_small where
  tree := pullbackTreeOBDDTree emb base mapClause P.tree
  valid := by
    have hval : ∀ t : TreeOBDDTree N, t.isValid π_big cnf_big = true →
        (pullbackTreeOBDDTree emb base mapClause t).isValid π_small cnf_small = true := by
      intro t
      induction t with
      | axiomNode c D =>
          intro hv
          simp only [TreeOBDDTree.isValid, Bool.and_eq_true, decide_eq_true_eq] at hv
          obtain ⟨hmem, himp⟩ := hclause c hv.1.1
          obtain ⟨hD_sm, hD_ev⟩ := pullbackOBDD_spec emb base hinj hmono hv.1.2
          simp only [pullbackTreeOBDDTree, TreeOBDDTree.isValid, Bool.and_eq_true, decide_eq_true_eq]
          refine ⟨⟨hmem, hD_sm⟩,
            (obddImplies_iff (wellOrdered_clauseOBDD π_small _) hD_sm).2.mpr fun x hx => ?_⟩
          rw [evalOBDD_clauseOBDD] at hx
          rw [hD_ev x]
          have hcBig : evalOBDD (clauseOBDD π_big c) (liftAssign emb base x) = true := by
            rw [evalOBDD_clauseOBDD]; exact himp x hx
          exact (obddImplies_iff (wellOrdered_clauseOBDD π_big c) hv.1.2).2.mp hv.2 _ hcBig
      | weakenNode D ch ih =>
          intro hv
          simp only [TreeOBDDTree.isValid, Bool.and_eq_true] at hv
          have hch_ord := TreeOBDDTree.wellOrdered_root hv.2
          obtain ⟨hD_sm, hD_ev⟩ := pullbackOBDD_spec emb base hinj hmono hv.1.1
          obtain ⟨hch_sm, hch_ev⟩ := pullbackOBDD_spec emb base hinj hmono hch_ord
          simp only [pullbackTreeOBDDTree, TreeOBDDTree.isValid, Bool.and_eq_true,
            pullbackTreeOBDDTree_obdd]
          refine ⟨⟨hD_sm, (obddImplies_iff hch_sm hD_sm).2.mpr fun x hx => ?_⟩, ih hv.2⟩
          rw [hch_ev x] at hx; rw [hD_ev x]
          exact (obddImplies_iff hch_ord hv.1.1).2.mp hv.1.2 _ hx
      | projNode v D ch ih =>
          intro hv
          simp only [TreeOBDDTree.isValid, Bool.and_eq_true] at hv
          have hch_ord := TreeOBDDTree.wellOrdered_root hv.2
          obtain ⟨hD_sm, hD_ev⟩ := pullbackOBDD_spec emb base hinj hmono hv.1.1
          obtain ⟨hch_sm, hch_ev⟩ := pullbackOBDD_spec emb base hinj hmono hch_ord
          simp only [pullbackTreeOBDDTree, TreeOBDDTree.isValid, Bool.and_eq_true,
            pullbackTreeOBDDTree_obdd]
          refine ⟨⟨hD_sm, (obddImplies_iff hch_sm hD_sm).2.mpr fun x hx => ?_⟩, ih hv.2⟩
          rw [hch_ev x] at hx; rw [hD_ev x]
          have hex_ev := evalOBDD_imp_obddExists hch_ord v hx
          exact (obddImplies_iff (obddExists_spec hch_ord v).1 hv.1.1).2.mp hv.1.2 _ hex_ev
      | conjNode D l r ihl ihr =>
          intro hv
          simp only [TreeOBDDTree.isValid, Bool.and_eq_true] at hv
          have hl_ord := TreeOBDDTree.wellOrdered_root hv.1.2
          have hr_ord := TreeOBDDTree.wellOrdered_root hv.2
          obtain ⟨hD_sm, hD_ev⟩ := pullbackOBDD_spec emb base hinj hmono hv.1.1.1
          obtain ⟨hl_sm, hl_ev⟩ := pullbackOBDD_spec emb base hinj hmono hl_ord
          obtain ⟨hr_sm, hr_ev⟩ := pullbackOBDD_spec emb base hinj hmono hr_ord
          simp only [pullbackTreeOBDDTree, TreeOBDDTree.isValid, Bool.and_eq_true,
            pullbackTreeOBDDTree_obdd]
          refine ⟨⟨⟨hD_sm, (obddImpliesPair_iff hl_sm hr_sm hD_sm).2.mpr fun x hx1 hx2 => ?_⟩,
            ihl hv.1.2⟩, ihr hv.2⟩
          rw [hl_ev x] at hx1; rw [hr_ev x] at hx2; rw [hD_ev x]
          exact (obddImpliesPair_iff hl_ord hr_ord hv.1.1.1).2.mp hv.1.1.2 _ hx1 hx2
    exact hval P.tree P.valid
  root_false := by rw [pullbackTreeOBDDTree_obdd, P.root_false, pullbackOBDD_falseConst]

/-- **Segerlind Reordering Lemma 14 for `TreeOBDDProof`:**
Every `TreeOBDDProof τ (permBlowupCNF m _ cnf)` pulls back to a `TreeOBDDProof π_target cnf`
of identical size for any `m ≥ 4 * n ^ 2` and any target ordering `π_target`. -/
theorem segerlind_reordering_lemma14_treeOBDD {n m : Nat} (hn : 1 ≤ n) (hm : 4 * n ^ 2 ≤ m)
    (cnf : CNF n) (π_target : Equiv.Perm (Fin n)) (τ : Equiv.Perm (Fin (segNumVars n m)))
    (P : TreeOBDDProof τ (permBlowupCNF m (by have := Nat.pow_pos (n := 2) hn; omega) cnf)) :
    ∃ P' : TreeOBDDProof π_target cnf, P'.size = P.size := by
  have hm1 : 1 ≤ m := by have := Nat.pow_pos (n := 2) hn; omega
  by_cases hne : cnf = []
  · exfalso
    have hunsat := treeOBDD_sound P
    subst hne
    have hsat : (permBlowupCNF (n := n) m hm1 ([] : CNF n)).eval (fun _ => true) = true := by
      refine List.all_eq_true.mpr fun C hC => ?_
      rcases List.mem_cons.mp hC with rfl | hrest
      · have hp5 : 5 ≤ segerlindPrime n m :=
          le_trans (Nat.le_max_left 5 (n * m)) (segerlindPrime_ge n m)
        refine List.any_eq_true.mpr ⟨⟨segSelVar n m ⟨0, by omega⟩ ⟨0, by omega⟩, true⟩, ?_, rfl⟩
        exact List.mem_flatMap.mpr ⟨⟨0, by omega⟩, List.mem_finRange _,
          List.mem_map_of_mem (List.mem_finRange _)⟩
      · obtain ⟨_, _, h1⟩ := List.mem_flatMap.mp hrest
        obtain ⟨_, _, h2⟩ := List.mem_flatMap.mp h1
        obtain ⟨_, hco, _⟩ := List.mem_map.mp h2
        simp [orifyCNF] at hco
    exact absurd hsat (by rw [hunsat (fun _ => true)]; decide)
  · obtain ⟨emb, base, mapClause, hinj, hmono, hclause⟩ :=
      segerlind_reordering_lemma14_exists_emb hn hm hne π_target τ
    exact ⟨pullbackTreeOBDDProof emb base mapClause hinj hmono hclause P,
      pullbackTreeOBDDTree_size emb base mapClause P.tree⟩

/-! ## Section 2: Separation 1 — `Tree-OBDD ≰_p DAGRes` over Arbitrary Variable Orderings -/

/-- Sequence a Boolean `RealProtocol` with false/true continuation protocols. -/
def realProtocolBind {X Y Ans : Type} (p : RealProtocol X Y Bool)
    (kFalse kTrue : RealProtocol X Y Ans) : RealProtocol X Y Ans :=
  match p with
  | .leaf b => if b then kTrue else kFalse
  | .query f g θ tF tT =>
      .query f g θ (realProtocolBind tF kFalse kTrue) (realProtocolBind tT kFalse kTrue)

private theorem realProtocolBind_eval {X Y Ans : Type} (p : RealProtocol X Y Bool)
    (kF kT : RealProtocol X Y Ans) (x : X) (y : Y) :
    (realProtocolBind p kF kT).eval x y = if p.eval x y then kT.eval x y else kF.eval x y := by
  induction p with
  | leaf b => cases b <;> rfl
  | query f g θ tF tT ihF ihT =>
      dsimp only [realProtocolBind, RealProtocol.eval]
      by_cases h : f x + g y ≥ θ <;> simp [h, ihT, ihF]

private theorem realProtocolBind_depth {X Y Ans : Type} (p : RealProtocol X Y Bool)
    (kF kT : RealProtocol X Y Ans) :
    (realProtocolBind p kF kT).depth ≤ p.depth + max kF.depth kT.depth := by
  induction p with
  | leaf b =>
      dsimp only [realProtocolBind, RealProtocol.depth]
      cases b
      · simp
      · simp
  | query f g θ tF tT ihF ihT =>
      dsimp only [realProtocolBind, RealProtocol.depth]; omega

/-- Binary-search `RealProtocol` transmitting a `r`-bit Alice value `idx x < 2 ^ r` to Bob,
then letting Bob return `bobFn y (idx x)` in `r + 1` rounds. -/
private def aliceSendBitsProtocol {X Y : Type} (idx : X → Nat) (bobFn : Y → Nat → Bool) :
    Nat → Nat → RealProtocol X Y Bool
  | 0, acc =>
      .query (fun _ => 0) (fun y => if bobFn y acc then 1 else 0) 1 (.leaf false) (.leaf true)
  | r + 1, acc =>
      .query (fun x => if (idx x / 2 ^ r) % 2 = 1 then 1 else 0) (fun _ => 0) 1
        (aliceSendBitsProtocol idx bobFn r acc)
        (aliceSendBitsProtocol idx bobFn r (acc + 2 ^ r))

private theorem aliceSendBitsProtocol_depth {X Y : Type} (idx : X → Nat) (bobFn : Y → Nat → Bool) :
    ∀ (r acc : Nat), (aliceSendBitsProtocol idx bobFn r acc).depth = r + 1
  | 0, _ => rfl
  | r + 1, acc => by
      dsimp only [aliceSendBitsProtocol, RealProtocol.depth]
      rw [aliceSendBitsProtocol_depth idx bobFn r acc,
        aliceSendBitsProtocol_depth idx bobFn r (acc + 2 ^ r), Nat.max_self]

private theorem aliceSendBitsProtocol_eval {X Y : Type} (idx : X → Nat) (bobFn : Y → Nat → Bool) :
    ∀ (r acc : Nat) (x : X) (y : Y),
      (aliceSendBitsProtocol idx bobFn r acc).eval x y = bobFn y (acc + idx x % 2 ^ r)
  | 0, acc, x, y => by
      simp only [aliceSendBitsProtocol, RealProtocol.eval, Nat.pow_zero, Nat.mod_one, Nat.add_zero]
      cases h : bobFn y acc <;> simp
  | r + 1, acc, x, y => by
      dsimp only [aliceSendBitsProtocol, RealProtocol.eval]
      have hsplit : idx x % 2 ^ (r + 1) = (idx x / 2 ^ r % 2) * 2 ^ r + idx x % 2 ^ r := by
        have h1 := Nat.div_add_mod (idx x) (2 ^ r)
        have h2 := Nat.div_add_mod (idx x / 2 ^ r) 2
        have h3 : idx x = (idx x / 2 ^ r / 2) * 2 ^ (r + 1) +
            ((idx x / 2 ^ r % 2) * 2 ^ r + idx x % 2 ^ r) := by
          have h1' : idx x = (idx x / 2 ^ r) * 2 ^ r + idx x % 2 ^ r := by rw [Nat.mul_comm]; exact h1.symm
          have h2' : idx x / 2 ^ r = (idx x / 2 ^ r / 2) * 2 + idx x / 2 ^ r % 2 := by
            rw [Nat.mul_comm]; exact h2.symm
          rw [Nat.pow_succ]
          calc idx x = ((idx x / 2 ^ r / 2) * 2 + idx x / 2 ^ r % 2) * 2 ^ r + idx x % 2 ^ r := by
                rw [← h2', ← h1']
            _ = (idx x / 2 ^ r / 2) * (2 ^ r * 2) + ((idx x / 2 ^ r % 2) * 2 ^ r + idx x % 2 ^ r) := by
                ring
        have hlt : (idx x / 2 ^ r % 2) * 2 ^ r + idx x % 2 ^ r < 2 ^ (r + 1) := by
          have ha : idx x / 2 ^ r % 2 ≤ 1 := Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))
          have hb : idx x % 2 ^ r < 2 ^ r := Nat.mod_lt _ (Nat.pow_pos (by decide))
          have hmul : (idx x / 2 ^ r % 2) * 2 ^ r ≤ 1 * 2 ^ r := Nat.mul_le_mul_right _ ha
          rw [Nat.pow_succ]; omega
        conv_lhs => rw [h3]
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
      by_cases hb : idx x / 2 ^ r % 2 = 1
      · simp only [hb, ↓reduceIte, Int.add_zero, le_refl]
        rw [aliceSendBitsProtocol_eval idx bobFn r (acc + 2 ^ r) x y, hsplit, hb, Nat.one_mul,
          Nat.add_assoc]
      · have hb0 : idx x / 2 ^ r % 2 = 0 := by have := Nat.mod_lt (idx x / 2 ^ r) (by decide : 0 < 2); omega
        simp only [hb, ↓reduceIte, Int.add_zero]
        have hnot : ¬ ((1 : Int) ≤ 0) := by decide
        simp only [hnot, ↓reduceIte]
        rw [aliceSendBitsProtocol_eval idx bobFn r acc x y, hsplit, hb0, Nat.zero_mul, Nat.zero_add]

private theorem indCombXY_agree_alice {N m : Nat} (hm : 1 ≤ m) (x : XDom N m) (y : YDom N m)
    (v : Fin (2 * N * m)) (hv : v.val < N * m) :
    indCombXY N m hm x y v = indEncA N m hm x v := by
  dsimp only [indCombXY, indEncA, indIsAlice]
  simp only [hv, decide_true, ↓reduceIte]

private theorem indCombXY_agree_bob {N m : Nat} (hm : 1 ≤ m) (x : XDom N m) (y : YDom N m)
    (v : Fin (2 * N * m)) (hv : N * m ≤ v.val) :
    indCombXY N m hm x y v = indEncB N m hm y v := by
  dsimp only [indCombXY, indEncB, indIsAlice]
  have hnot : ¬ v.val < N * m := by omega
  simp only [hnot, decide_false, Bool.false_eq_true, ↓reduceIte]

/-- Single `Equiv.refl`-ordered OBDD evaluation protocol on `indCombXY N m hm x y` of depth
`ceilLog2 D.size + 1` via `topTarget_spec`. -/
def obddToRealProtocol {N m : Nat} (hm : 1 ≤ m) (D : OBDD (2 * N * m)) :
    RealProtocol (XDom N m) (YDom N m) Bool :=
  aliceSendBitsProtocol
    (fun x => topTarget (Equiv.refl _) (N * m) D (indEncA N m hm x))
    (fun y t => (evalOBDDNodes (indEncB N m hm y) D.nodes []).getD t false)
    (ceilLog2 D.size) 0

private theorem obddToRealProtocol_spec {N m : Nat} (hm : 1 ≤ m) {D : OBDD (2 * N * m)}
    (hord : WellOrderedOBDD (Equiv.refl _) D = true) :
    (obddToRealProtocol hm D).depth = ceilLog2 D.size + 1 ∧
    ∀ x y, (obddToRealProtocol hm D).eval x y = evalOBDD D (indCombXY N m hm x y) := by
  refine ⟨aliceSendBitsProtocol_depth _ _ _ _, fun x y => ?_⟩
  rw [obddToRealProtocol, aliceSendBitsProtocol_eval, Nat.zero_add]
  have hK : N * m ≤ 2 * N * m := by
    calc N * m = 1 * (N * m) := (Nat.one_mul _).symm
      _ ≤ 2 * (N * m) := Nat.mul_le_mul_right _ (by decide)
      _ = 2 * N * m := (Nat.mul_assoc 2 N m).symm
  obtain ⟨hlt, _, _, hev⟩ := topTarget_spec (π := Equiv.refl _) (N * m) hK hord (indEncA N m hm x)
  have hsz_pos : 1 ≤ D.size := by omega
  have hpow : D.size ≤ 2 ^ ceilLog2 D.size := le_two_pow_ceilLog2 D.size hsz_pos
  rw [Nat.mod_eq_of_lt (lt_of_lt_of_le hlt hpow)]
  exact (hev (indCombXY N m hm x y) (indEncB N m hm y)
    (fun v hv => indCombXY_agree_alice hm x y v hv)
    (fun v hv => indCombXY_agree_bob hm x y v hv)).symm

/-- Tree-like OBDD derivation extended with already-verified true hypothesis leaves (for centroid
pruning inside the communication protocol). -/
private inductive TreeOBDDHyp (n : Nat) where
  | hyp (D : OBDD n)
  | axiomNode (c : Clause n) (D : OBDD n)
  | weakenNode (D : OBDD n) (ch : TreeOBDDHyp n)
  | projNode (v : Fin n) (D : OBDD n) (ch : TreeOBDDHyp n)
  | conjNode (D : OBDD n) (l r : TreeOBDDHyp n)

private def TreeOBDDHyp.obdd {n : Nat} : TreeOBDDHyp n → OBDD n
  | .hyp D => D
  | .axiomNode _ D => D
  | .weakenNode D _ => D
  | .projNode _ D _ => D
  | .conjNode D _ _ => D

private def TreeOBDDHyp.nodeCount {n : Nat} : TreeOBDDHyp n → Nat
  | .hyp _ => 1
  | .axiomNode _ _ => 1
  | .weakenNode _ ch => 1 + ch.nodeCount
  | .projNode _ _ ch => 1 + ch.nodeCount
  | .conjNode _ l r => 1 + l.nodeCount + r.nodeCount

private def TreeOBDDHyp.ofTree {n : Nat} : TreeOBDDTree n → TreeOBDDHyp n
  | .axiomNode c D => .axiomNode c D
  | .weakenNode D ch => .weakenNode D (TreeOBDDHyp.ofTree ch)
  | .projNode v D ch => .projNode v D (TreeOBDDHyp.ofTree ch)
  | .conjNode D l r => .conjNode D (TreeOBDDHyp.ofTree l) (TreeOBDDHyp.ofTree r)

private def TreeOBDDHyp.valid {n : Nat} (π : Equiv.Perm (Fin n)) (cnf : CNF n) (S : Nat) :
    TreeOBDDHyp n → Prop
  | .hyp D => WellOrderedOBDD π D = true ∧ D.size ≤ S
  | .axiomNode c D =>
      c ∈ cnf ∧ WellOrderedOBDD π D = true ∧ D.size ≤ S ∧ obddImplies π (clauseOBDD π c) D = true
  | .weakenNode D ch =>
      WellOrderedOBDD π D = true ∧ D.size ≤ S ∧ obddImplies π ch.obdd D = true ∧ ch.valid π cnf S
  | .projNode v D ch =>
      WellOrderedOBDD π D = true ∧ D.size ≤ S ∧
      obddImplies π (obddExists π v ch.obdd) D = true ∧ ch.valid π cnf S
  | .conjNode D l r =>
      WellOrderedOBDD π D = true ∧ D.size ≤ S ∧
      obddImpliesPair π l.obdd r.obdd D = true ∧ l.valid π cnf S ∧ r.valid π cnf S

private def TreeOBDDHyp.hypsTrue {n : Nat} (a : Assignment n) : TreeOBDDHyp n → Prop
  | .hyp D => evalOBDD D a = true
  | .axiomNode _ _ => True
  | .weakenNode _ ch => ch.hypsTrue a
  | .projNode _ _ ch => ch.hypsTrue a
  | .conjNode _ l r => l.hypsTrue a ∧ r.hypsTrue a

private theorem TreeOBDDHyp.wellOrdered_root {n : Nat} {π : Equiv.Perm (Fin n)} {cnf : CNF n}
    {S : Nat} {t : TreeOBDDHyp n} (hv : t.valid π cnf S) :
    WellOrderedOBDD π t.obdd = true ∧ t.obdd.size ≤ S := by
  cases t with
  | hyp D => exact hv
  | axiomNode c D => exact ⟨hv.2.1, hv.2.2.1⟩
  | weakenNode D ch => exact ⟨hv.1, hv.2.1⟩
  | projNode v D ch => exact ⟨hv.1, hv.2.1⟩
  | conjNode D l r => exact ⟨hv.1, hv.2.1⟩

private theorem TreeOBDDHyp.nodeCount_pos {n : Nat} (t : TreeOBDDHyp n) : 1 ≤ t.nodeCount := by
  cases t <;> dsimp [TreeOBDDHyp.nodeCount] <;> omega

private theorem TreeOBDDHyp.ofTree_valid {n : Nat} {π : Equiv.Perm (Fin n)} {cnf : CNF n} :
    ∀ {t : TreeOBDDTree n} {S : Nat}, t.isValid π cnf = true → t.size ≤ S →
      (TreeOBDDHyp.ofTree t).valid π cnf S ∧
      (TreeOBDDHyp.ofTree t).obdd = t.obdd ∧
      (TreeOBDDHyp.ofTree t).nodeCount = t.nodeCount ∧
      (∀ a, (TreeOBDDHyp.ofTree t).hypsTrue a)
  | .axiomNode c D, S, hv, hS => by
      simp only [TreeOBDDTree.isValid, Bool.and_eq_true, decide_eq_true_eq] at hv
      exact ⟨⟨hv.1.1, hv.1.2, hS, hv.2⟩, rfl, rfl, fun _ => trivial⟩
  | .weakenNode D ch, S, hv, hS => by
      simp only [TreeOBDDTree.isValid, Bool.and_eq_true] at hv
      dsimp only [TreeOBDDTree.size] at hS
      obtain ⟨hch, hob, hnc, hht⟩ := TreeOBDDHyp.ofTree_valid (S := S) hv.2 (by omega)
      exact ⟨⟨hv.1.1, by omega, hob.symm ▸ hv.1.2, hch⟩, rfl, by simp [TreeOBDDHyp.ofTree,
        TreeOBDDHyp.nodeCount, TreeOBDDTree.nodeCount, hnc], hht⟩
  | .projNode v D ch, S, hv, hS => by
      simp only [TreeOBDDTree.isValid, Bool.and_eq_true] at hv
      dsimp only [TreeOBDDTree.size] at hS
      obtain ⟨hch, hob, hnc, hht⟩ := TreeOBDDHyp.ofTree_valid (S := S) hv.2 (by omega)
      exact ⟨⟨hv.1.1, by omega, hob.symm ▸ hv.1.2, hch⟩, rfl, by simp [TreeOBDDHyp.ofTree,
        TreeOBDDHyp.nodeCount, TreeOBDDTree.nodeCount, hnc], hht⟩
  | .conjNode D l r, S, hv, hS => by
      simp only [TreeOBDDTree.isValid, Bool.and_eq_true] at hv
      dsimp only [TreeOBDDTree.size] at hS
      obtain ⟨hl, hlob, hlnc, hlht⟩ := TreeOBDDHyp.ofTree_valid (S := S) hv.1.2 (by omega)
      obtain ⟨hr, hrob, hrnc, hrht⟩ := TreeOBDDHyp.ofTree_valid (S := S) hv.2 (by omega)
      exact ⟨⟨hv.1.1.1, by omega, hlob.symm ▸ hrob.symm ▸ hv.1.1.2, hl, hr⟩, rfl,
        by simp [TreeOBDDHyp.ofTree, TreeOBDDHyp.nodeCount, TreeOBDDTree.nodeCount, hlnc, hrnc],
        fun a => ⟨hlht a, hrht a⟩⟩

/-- Centroid split for any `TreeOBDDHyp` with `target ≤ t.nodeCount` (`target ≥ 1`): finds a
subtree `u` and pruned tree `t'` replacing `u` by `.hyp u.obdd` with `u.nodeCount ≤ 2 * target`
and `target ≤ u.nodeCount` (or `u = t` when `t.nodeCount ≤ 2 * target`). -/
private theorem treeOBDDHyp_centroid_aux {n : Nat} {π : Equiv.Perm (Fin n)} {cnf : CNF n} {S : Nat}
    (target : Nat) (htgt : 1 ≤ target) :
    ∀ (t : TreeOBDDHyp n), t.valid π cnf S → target ≤ t.nodeCount →
      ∃ (u t' : TreeOBDDHyp n),
        u.valid π cnf S ∧ t'.valid π cnf S ∧ t'.obdd = t.obdd ∧
        target ≤ u.nodeCount ∧ u.nodeCount ≤ 2 * target ∧
        t'.nodeCount + u.nodeCount = t.nodeCount + 1 ∧
        (∀ a, t.hypsTrue a → u.hypsTrue a ∧ (evalOBDD u.obdd a = true → t'.hypsTrue a)) := by
  intro t
  induction t with
  | hyp D =>
      intro hv hle
      exact ⟨.hyp D, .hyp D, hv, hv, rfl, hle, by dsimp [TreeOBDDHyp.nodeCount] at hle ⊢; omega,
        rfl, fun a h => ⟨h, fun _ => h⟩⟩
  | axiomNode c D =>
      intro hv hle
      exact ⟨.axiomNode c D, .hyp D, hv, ⟨hv.2.1, hv.2.2.1⟩, rfl, hle,
        by dsimp [TreeOBDDHyp.nodeCount] at hle ⊢; omega, rfl, fun _ _ => ⟨trivial, fun hu => hu⟩⟩
  | weakenNode D ch ih =>
      intro hv hle
      by_cases hch : target ≤ ch.nodeCount
      · obtain ⟨u, ch', huv, hch'v, hob, hlo, hhi, hsum, hht⟩ := ih hv.2.2.2 hch
        refine ⟨u, .weakenNode D ch', huv, ⟨hv.1, hv.2.1, hob.symm ▸ hv.2.2.1, hch'v⟩, rfl,
          hlo, hhi, by dsimp [TreeOBDDHyp.nodeCount]; omega, hht⟩
      · refine ⟨.weakenNode D ch, .hyp D, hv, ⟨hv.1, hv.2.1⟩, rfl, hle,
          by dsimp [TreeOBDDHyp.nodeCount] at hle hch ⊢; omega,
          by dsimp [TreeOBDDHyp.nodeCount]; omega, fun a h => ⟨h, fun hu => hu⟩⟩
  | projNode v D ch ih =>
      intro hv hle
      by_cases hch : target ≤ ch.nodeCount
      · obtain ⟨u, ch', huv, hch'v, hob, hlo, hhi, hsum, hht⟩ := ih hv.2.2.2 hch
        refine ⟨u, .projNode v D ch', huv, ⟨hv.1, hv.2.1, hob.symm ▸ hv.2.2.1, hch'v⟩, rfl,
          hlo, hhi, by dsimp [TreeOBDDHyp.nodeCount]; omega, hht⟩
      · refine ⟨.projNode v D ch, .hyp D, hv, ⟨hv.1, hv.2.1⟩, rfl, hle,
          by dsimp [TreeOBDDHyp.nodeCount] at hle hch ⊢; omega,
          by dsimp [TreeOBDDHyp.nodeCount]; omega, fun a h => ⟨h, fun hu => hu⟩⟩
  | conjNode D l r ihl ihr =>
      intro hv hle
      by_cases hl : target ≤ l.nodeCount
      · obtain ⟨u, l', huv, hl'v, hob, hlo, hhi, hsum, hht⟩ := ihl hv.2.2.2.1 hl
        refine ⟨u, .conjNode D l' r, huv, ⟨hv.1, hv.2.1, hob.symm ▸ hv.2.2.1, hl'v, hv.2.2.2.2⟩,
          rfl, hlo, hhi, by dsimp [TreeOBDDHyp.nodeCount]; omega,
          fun a ⟨h1, h2⟩ => ⟨(hht a h1).1, fun hu => ⟨(hht a h1).2 hu, h2⟩⟩⟩
      · by_cases hr : target ≤ r.nodeCount
        · obtain ⟨u, r', huv, hr'v, hob, hlo, hhi, hsum, hht⟩ := ihr hv.2.2.2.2 hr
          refine ⟨u, .conjNode D l r', huv, ⟨hv.1, hv.2.1, hob.symm ▸ hv.2.2.1, hv.2.2.2.1, hr'v⟩,
            rfl, hlo, hhi, by dsimp [TreeOBDDHyp.nodeCount]; omega,
            fun a ⟨h1, h2⟩ => ⟨(hht a h2).1, fun hu => ⟨h1, (hht a h2).2 hu⟩⟩⟩
        · refine ⟨.conjNode D l r, .hyp D, hv, ⟨hv.1, hv.2.1⟩, rfl, hle,
            by dsimp [TreeOBDDHyp.nodeCount] at hle hl hr ⊢; omega,
            by dsimp [TreeOBDDHyp.nodeCount]; omega, fun a h => ⟨h, fun hu => hu⟩⟩

/-- Direct traversal protocol finding a falsified axiom clause when `t.nodeCount` is small,
or recursively using the `5/6`-centroid split when `t.nodeCount ≥ 12`. -/
private theorem treeOBDDHyp_to_realProtocol_direct {N m S : Nat} (hm : 1 ≤ m)
    {cnf : CNF (2 * N * m)} (c0 : Clause (2 * N * m)) :
    ∀ (t : TreeOBDDHyp (2 * N * m)), t.valid (Equiv.refl _) cnf S →
      ∃ P : RealProtocol (XDom N m) (YDom N m) (Clause (2 * N * m)),
        P.depth ≤ t.nodeCount * (ceilLog2 S + 1) ∧
        ∀ x y, t.hypsTrue (indCombXY N m hm x y) →
          evalOBDD t.obdd (indCombXY N m hm x y) = false →
          P.eval x y ∈ cnf ∧ (P.eval x y).eval (indCombXY N m hm x y) = false := by
  intro t
  induction t with
  | hyp D =>
      intro _
      refine ⟨.leaf c0, Nat.zero_le _, fun x y ht hf => ?_⟩
      dsimp only [TreeOBDDHyp.hypsTrue, TreeOBDDHyp.obdd] at ht hf
      rw [ht] at hf; cases hf
  | axiomNode c D =>
      intro hv
      refine ⟨.leaf c, Nat.zero_le _, fun x y _ hf => ⟨hv.1, ?_⟩⟩
      by_contra h
      have hc : c.eval (indCombXY N m hm x y) = true := Bool.eq_true_of_not_eq_false h
      have hcl : evalOBDD (clauseOBDD (Equiv.refl _) c) (indCombXY N m hm x y) = true := by
        rw [evalOBDD_clauseOBDD]; exact hc
      have hD := (obddImplies_iff (wellOrdered_clauseOBDD _ c) hv.2.1).2.mp hv.2.2.2 _ hcl
      dsimp only [TreeOBDDHyp.obdd] at hf; rw [hD] at hf; cases hf
  | weakenNode D ch ih =>
      intro hv
      obtain ⟨P, hdep, hsol⟩ := ih hv.2.2.2
      refine ⟨P, le_trans hdep (Nat.mul_le_mul_right _ (by dsimp [TreeOBDDHyp.nodeCount]; omega)),
        fun x y ht hf => hsol x y ht ?_⟩
      by_contra hch
      have hchT : evalOBDD ch.obdd (indCombXY N m hm x y) = true := Bool.eq_true_of_not_eq_false hch
      have hD := (obddImplies_iff (TreeOBDDHyp.wellOrdered_root hv.2.2.2).1 hv.1).2.mp hv.2.2.1 _ hchT
      dsimp only [TreeOBDDHyp.obdd] at hf; rw [hD] at hf; cases hf
  | projNode v D ch ih =>
      intro hv
      obtain ⟨P, hdep, hsol⟩ := ih hv.2.2.2
      refine ⟨P, le_trans hdep (Nat.mul_le_mul_right _ (by dsimp [TreeOBDDHyp.nodeCount]; omega)),
        fun x y ht hf => hsol x y ht ?_⟩
      by_contra hch
      have hchT : evalOBDD ch.obdd (indCombXY N m hm x y) = true := Bool.eq_true_of_not_eq_false hch
      have hch_ord := (TreeOBDDHyp.wellOrdered_root hv.2.2.2).1
      have hexT := evalOBDD_imp_obddExists hch_ord v hchT
      have hD := (obddImplies_iff (obddExists_spec hch_ord v).1 hv.1).2.mp hv.2.2.1 _ hexT
      dsimp only [TreeOBDDHyp.obdd] at hf; rw [hD] at hf; cases hf
  | conjNode D l r ihl ihr =>
      intro hv
      obtain ⟨Pl, hdepl, hsoll⟩ := ihl hv.2.2.2.1
      obtain ⟨Pr, hdepr, hsolr⟩ := ihr hv.2.2.2.2
      obtain ⟨hqd, hqe⟩ := obddToRealProtocol_spec hm (TreeOBDDHyp.wellOrdered_root hv.2.2.2.1).1
      have hq_le : (obddToRealProtocol hm l.obdd).depth ≤ ceilLog2 S + 1 := by
        rw [hqd]
        exact Nat.add_le_add_right (ceilLog2_mono _ _ (TreeOBDDHyp.wellOrdered_root hv.2.2.2.1).2) 1
      refine ⟨realProtocolBind (obddToRealProtocol hm l.obdd) Pl Pr, ?_, fun x y ⟨hlT, hrT⟩ hf => ?_⟩
      · have hb := realProtocolBind_depth (obddToRealProtocol hm l.obdd) Pl Pr
        have hmax : max Pl.depth Pr.depth ≤ (l.nodeCount + r.nodeCount) * (ceilLog2 S + 1) := by
          have h1 : Pl.depth ≤ (l.nodeCount + r.nodeCount) * (ceilLog2 S + 1) :=
            le_trans hdepl (Nat.mul_le_mul_right _ (by omega))
          have h2 : Pr.depth ≤ (l.nodeCount + r.nodeCount) * (ceilLog2 S + 1) :=
            le_trans hdepr (Nat.mul_le_mul_right _ (by omega))
          exact Nat.max_le.mpr ⟨h1, h2⟩
        dsimp only [TreeOBDDHyp.nodeCount]
        have hmul : (1 + l.nodeCount + r.nodeCount) * (ceilLog2 S + 1) =
            (ceilLog2 S + 1) + (l.nodeCount + r.nodeCount) * (ceilLog2 S + 1) := by ring
        omega
      · rw [realProtocolBind_eval, hqe x y]
        cases hlev : evalOBDD l.obdd (indCombXY N m hm x y)
        · simp only [Bool.false_eq_true, ↓reduceIte]
          exact hsoll x y hlT hlev
        · simp only [↓reduceIte]
          have hrf : evalOBDD r.obdd (indCombXY N m hm x y) = false := by
            by_contra hr
            have hrT' : evalOBDD r.obdd (indCombXY N m hm x y) = true := Bool.eq_true_of_not_eq_false hr
            have hD := (obddImpliesPair_iff (TreeOBDDHyp.wellOrdered_root hv.2.2.2.1).1
              (TreeOBDDHyp.wellOrdered_root hv.2.2.2.2).1 hv.1).2.mp hv.2.2.1 _ hlev hrT'
            dsimp only [TreeOBDDHyp.obdd] at hf; rw [hD] at hf; cases hf
          exact hsolr x y hrT hrf

private theorem nat_log2_pow4_step {M K : Nat} (hM : 1 ≤ M) (hstep : 6 * M ≤ 5 * K) :
    Nat.log 2 (M ^ 4) + 1 ≤ Nat.log 2 (K ^ 4) := by
  have h1 : M ^ 4 * 2 ≤ K ^ 4 := by
    have hpow : (6 * M) ^ 4 ≤ (5 * K) ^ 4 := Nat.pow_le_pow_left hstep 4
    have hl : (6 * M) ^ 4 = 1296 * M ^ 4 := by ring
    have hr : (5 * K) ^ 4 = 625 * K ^ 4 := by ring
    omega
  have hpos : M ^ 4 ≠ 0 := Nat.ne_of_gt (Nat.pow_pos hM)
  have hmul : Nat.log 2 (M ^ 4 * 2) = Nat.log 2 (M ^ 4) + 1 :=
    Nat.log_mul_base (by decide : 1 < 2) hpos
  rw [← hmul]
  exact Nat.log_mono_right h1

/-- **Balanced Centroid Compilation (`TreeOBDDProof` -> `RealProtocol` of depth `O((log S)^2)`):**
Any `Equiv.refl`-ordered `TreeOBDDProof` of size `S` on `pebIndCNF h m` compiles into a
`RealProtocol` solving the falsified-clause search problem in depth
`≤ (Nat.log 2 (S ^ 4) + 12) * (ceilLog2 S + 1)`. -/
theorem treeOBDD_to_realProtocol {N m : Nat} (hm : 1 ≤ m) {cnf : CNF (2 * N * m)}
    (c0 : Clause (2 * N * m)) (P : TreeOBDDProof (Equiv.refl _) cnf) :
    ∃ R : RealProtocol (XDom N m) (YDom N m) (Clause (2 * N * m)),
      R.depth ≤ (Nat.log 2 (P.size ^ 4) + 12) * (ceilLog2 P.size + 1) ∧
      ∀ x y, R.eval x y ∈ cnf ∧ (R.eval x y).eval (indCombXY N m hm x y) = false := by
  let S := P.size
  have hrec : ∀ (K : Nat) (t : TreeOBDDHyp (2 * N * m)),
      t.nodeCount ≤ K → t.valid (Equiv.refl _) cnf S →
      ∃ R : RealProtocol (XDom N m) (YDom N m) (Clause (2 * N * m)),
        R.depth ≤ (Nat.log 2 (t.nodeCount ^ 4) + 12) * (ceilLog2 S + 1) ∧
        ∀ x y, t.hypsTrue (indCombXY N m hm x y) →
          evalOBDD t.obdd (indCombXY N m hm x y) = false →
          R.eval x y ∈ cnf ∧ (R.eval x y).eval (indCombXY N m hm x y) = false := by
    intro K
    induction K with
    | zero =>
        intro t hle _
        exact False.elim (by have := t.nodeCount_pos; omega)
    | succ K ih =>
        intro t hle hv
        by_cases hsmall : t.nodeCount < 12
        · obtain ⟨R, hdep, hsol⟩ := treeOBDDHyp_to_realProtocol_direct hm c0 t hv
          exact ⟨R, le_trans hdep (Nat.mul_le_mul_right _ (by omega)), hsol⟩
        · let target := t.nodeCount / 3
          have htgt : 1 ≤ target := by dsimp only [target]; omega
          have htgt_le : target ≤ t.nodeCount := Nat.div_le_self _ _
          obtain ⟨u, t', huv, ht'v, ht'ob, hlo, hhi, hsum, hht⟩ :=
            treeOBDDHyp_centroid_aux target htgt t hv htgt_le
          have hu_step : 6 * u.nodeCount ≤ 5 * t.nodeCount := by dsimp only [target] at hhi; omega
          have ht'_step : 6 * t'.nodeCount ≤ 5 * t.nodeCount := by dsimp only [target] at hlo; omega
          have hu_lt : u.nodeCount ≤ K := by omega
          have ht'_lt : t'.nodeCount ≤ K := by omega
          obtain ⟨Ru, hdu, hsu⟩ := ih u hu_lt huv
          obtain ⟨Rt', hdt', hst'⟩ := ih t' ht'_lt ht'v
          obtain ⟨hqd, hqe⟩ := obddToRealProtocol_spec hm (TreeOBDDHyp.wellOrdered_root huv).1
          have hq_le : (obddToRealProtocol hm u.obdd).depth ≤ ceilLog2 S + 1 := by
            rw [hqd]
            exact Nat.add_le_add_right (ceilLog2_mono _ _ (TreeOBDDHyp.wellOrdered_root huv).2) 1
          have hlog_u := nat_log2_pow4_step u.nodeCount_pos hu_step
          have hlog_t' := nat_log2_pow4_step t'.nodeCount_pos ht'_step
          refine ⟨realProtocolBind (obddToRealProtocol hm u.obdd) Ru Rt', ?_, fun x y ht hf => ?_⟩
          · have hb := realProtocolBind_depth (obddToRealProtocol hm u.obdd) Ru Rt'
            have h1 : Ru.depth ≤ (Nat.log 2 (t.nodeCount ^ 4) + 11) * (ceilLog2 S + 1) :=
              le_trans hdu (Nat.mul_le_mul_right _ (by omega))
            have h2 : Rt'.depth ≤ (Nat.log 2 (t.nodeCount ^ 4) + 11) * (ceilLog2 S + 1) :=
              le_trans hdt' (Nat.mul_le_mul_right _ (by omega))
            have hmax := Nat.max_le.mpr ⟨h1, h2⟩
            have hmul : (Nat.log 2 (t.nodeCount ^ 4) + 12) * (ceilLog2 S + 1) =
                (ceilLog2 S + 1) + (Nat.log 2 (t.nodeCount ^ 4) + 11) * (ceilLog2 S + 1) := by ring
            omega
          · rw [realProtocolBind_eval, hqe x y]
            obtain ⟨hu_ht, ht'_ht⟩ := hht (indCombXY N m hm x y) ht
            cases huev : evalOBDD u.obdd (indCombXY N m hm x y)
            · simp only [Bool.false_eq_true, ↓reduceIte]
              exact hsu x y hu_ht huev
            · simp only [↓reduceIte]
              exact hst' x y (ht'_ht huev) (ht'ob.symm ▸ hf)
  obtain ⟨hv0, hob0, hnc0, hht0⟩ := TreeOBDDHyp.ofTree_valid P.valid (Nat.le_refl P.size)
  obtain ⟨_, hnc_le⟩ := TreeOBDDTree.nodeCount_le_size P.valid
  obtain ⟨R, hdep, hsol⟩ := hrec (TreeOBDDHyp.ofTree P.tree).nodeCount (TreeOBDDHyp.ofTree P.tree)
    (Nat.le_refl _) hv0
  have hlog_le : Nat.log 2 ((TreeOBDDHyp.ofTree P.tree).nodeCount ^ 4) ≤ Nat.log 2 (P.size ^ 4) := by
    rw [hnc0]
    exact Nat.log_mono_right (Nat.pow_le_pow_left hnc_le 4)
  refine ⟨R, le_trans hdep (Nat.mul_le_mul_right _ (by omega)), fun x y => ?_⟩
  exact hsol x y (hht0 _) (by rw [hob0, P.root_false, evalOBDD_falseConst])

/-- **Subexponential Fixed-Order `Tree-OBDD` Lower Bound on `pebIndCNF`:**
For every `h ≥ 4` with `m := (128 * tri h) ^ 5`, every `TreeOBDDProof (Equiv.refl _)` of
`pebIndCNF h m` satisfies `h - 1 ≤ (4 * ceilLog2 P.size + 12) * (ceilLog2 P.size + 1)`. -/
theorem pebIndCNF_treeOBDD_subexp_lb (h : Nat) (hh : 4 ≤ h)
    (P : TreeOBDDProof (Equiv.refl _) (pebIndCNF h ((128 * tri h) ^ 5) (by omega))) :
    h - 1 ≤ (4 * ceilLog2 P.size + 12) * (ceilLog2 P.size + 1) := by
  let N := tri h
  let m := (128 * N) ^ 5
  have hm : 1 ≤ m := Nat.pow_pos (by have := tri_pos (show 1 ≤ h by omega); omega)
  obtain ⟨R, hdep, hsol⟩ := treeOBDD_to_realProtocol hm [] P
  have hlb := pebIndCNF_realProtocol_depth_lb h hh R hsol
  have hsz_pos : 1 ≤ P.size := by
    have h := TreeOBDDTree.nodeCount_le_size P.valid
    dsimp only [TreeOBDDProof.size]; omega
  have hpow : P.size ^ 4 ≤ 2 ^ (4 * ceilLog2 P.size) := by
    have h1 := le_two_pow_ceilLog2 P.size hsz_pos
    calc P.size ^ 4 ≤ (2 ^ ceilLog2 P.size) ^ 4 := Nat.pow_le_pow_left h1 4
      _ = 2 ^ (ceilLog2 P.size * 4) := (Nat.pow_mul 2 _ 4).symm
      _ = 2 ^ (4 * ceilLog2 P.size) := by rw [Nat.mul_comm]
  have hlog : Nat.log 2 (P.size ^ 4) ≤ 4 * ceilLog2 P.size := by
    calc Nat.log 2 (P.size ^ 4) ≤ Nat.log 2 (2 ^ (4 * ceilLog2 P.size)) := Nat.log_mono_right hpow
      _ = 4 * ceilLog2 P.size := Nat.log_pow (by decide) _
  have hdep' : R.depth ≤ (4 * ceilLog2 P.size + 12) * (ceilLog2 P.size + 1) :=
    le_trans hdep (Nat.mul_le_mul_right _ (by omega))
  exact le_trans hlb hdep'

/-! ### Neg-Width-Bounded `DAGRes` Builder (Shared by `pebIndCNF` & `ColGen_d`) -/

/-- Monotone `DAGRes` proof trace builder tracking step validity and `clauseNegWidth ≤ W`. -/
private structure DAGWBuilder {n : Nat} (cnf : CNF n) (W : Nat) where
  steps : List (DAGResStep n)
  valid : dagStepsValid cnf [] steps = true
  negW : ∀ s ∈ steps, clauseNegWidth s.clause ≤ W

private def DAGWBuilder.clauses {n W : Nat} {cnf : CNF n} (b : DAGWBuilder cnf W) : List (Clause n) :=
  b.steps.map DAGResStep.clause

private def DAGWBuilder.empty {n : Nat} (cnf : CNF n) (W : Nat) : DAGWBuilder cnf W :=
  ⟨[], rfl, fun _ h => by cases h⟩

private theorem dagStepsValid_append_one {n : Nat} {cnf : CNF n} {prev : List (Clause n)} :
    ∀ {ss : List (DAGResStep n)} {s : DAGResStep n},
      dagStepsValid cnf prev ss = true →
      s.isValid cnf (prev ++ ss.map DAGResStep.clause) = true →
      dagStepsValid cnf prev (ss ++ [s]) = true
  | [], s, _, hs => by
      simp only [List.map_nil, List.append_nil] at hs
      simp [dagStepsValid, hs]
  | x :: xs, s, hv, hs => by
      simp only [dagStepsValid, Bool.and_eq_true] at hv
      simp only [List.cons_append, dagStepsValid, Bool.and_eq_true]
      refine ⟨hv.1, dagStepsValid_append_one hv.2 ?_⟩
      simpa [List.append_assoc] using hs

private def DAGWBuilder.push {n W : Nat} {cnf : CNF n} (b : DAGWBuilder cnf W)
    (s : DAGResStep n) (hv : s.isValid cnf b.clauses = true)
    (hnw : clauseNegWidth s.clause ≤ W) :
    { p : DAGWBuilder cnf W × Nat //
      p.1.steps = b.steps ++ [s] ∧ p.2 = b.steps.length ∧
      (∀ (i : Nat) (c : Clause n), b.clauses[i]? = some c → p.1.clauses[i]? = some c) ∧
      p.1.clauses[p.2]? = some s.clause } :=
  let b' : DAGWBuilder cnf W :=
    ⟨b.steps ++ [s], dagStepsValid_append_one b.valid (by simpa [DAGWBuilder.clauses] using hv),
      fun x hx => by
        rcases List.mem_append.mp hx with h | h
        · exact b.negW x h
        · obtain rfl := List.mem_singleton.mp h; exact hnw⟩
  ⟨(b', b.steps.length), rfl, rfl, fun i c hi => by
    have hlt : i < b.clauses.length := (List.getElem?_eq_some_iff.mp hi).1
    dsimp only [b', DAGWBuilder.clauses] at hlt hi ⊢
    rw [List.map_append, List.getElem?_append_left hlt]; exact hi,
    by dsimp only [b', DAGWBuilder.clauses]
       rw [List.map_append, List.getElem?_append_right (by rw [List.length_map]),
         List.length_map, Nat.sub_self]; rfl⟩

private theorem DAGWBuilder.get_mono {n W : Nat} {cnf : CNF n} {b₁ b₂ : DAGWBuilder cnf W}
    {ext : List (DAGResStep n)} (heq : b₂.steps = b₁.steps ++ ext)
    {i : Nat} {c : Clause n} (hi : b₁.clauses[i]? = some c) :
    b₂.clauses[i]? = some c := by
  have hlt : i < b₁.clauses.length := (List.getElem?_eq_some_iff.mp hi).1
  dsimp only [DAGWBuilder.clauses] at hlt hi ⊢
  rw [heq, List.map_append, List.getElem?_append_left hlt]; exact hi

private theorem clauseNegWidth_le_of_count {n : Nat} (c : Clause n) :
    clauseNegWidth c ≤ (c.filter fun l => !l.sign).length := by
  dsimp only [clauseNegWidth, negWidthDNF, negVarsOfDNF, clauseToDNF]
  refine Nat.le_trans (List.Sublist.length_le (List.dedup_sublist _)) ?_
  induction c with
  | nil => simp
  | cons l ls ih =>
      rcases l with ⟨v, (_ | _)⟩
      · change (v :: (ls.map fun l => [l]).filterMap _).length ≤ _
        simp only [List.filter_cons, Bool.not_false, ↓reduceIte, List.length_cons] at ih ⊢
        omega
      · change ((ls.map fun l => [l]).filterMap _).length ≤ _
        simp only [List.filter_cons, Bool.not_true] at ih ⊢
        exact ih

private theorem clauseNegWidth_le_length {n : Nat} (c : Clause n) :
    clauseNegWidth c ≤ c.length :=
  le_trans (clauseNegWidth_le_of_count c) (List.length_filter_le _ _)

private theorem clauseNegWidth_append_pos {n : Nat} (pos rest : Clause n)
    (hpos : ∀ l ∈ pos, l.sign = true) :
    clauseNegWidth (pos ++ rest) ≤ (rest.filter fun l => !l.sign).length := by
  refine Nat.le_trans (clauseNegWidth_le_of_count (pos ++ rest)) ?_
  rw [List.filter_append, List.length_append]
  have h0 : (pos.filter fun l => !l.sign) = [] :=
    List.filter_eq_nil_iff.mpr fun l hl => by rw [hpos l hl]; decide
  rw [h0, List.length_nil, Nat.zero_add]

private theorem clauseNegWidth_all_pos {n W : Nat} (c : Clause n)
    (hpos : ∀ l ∈ c, l.sign = true) : clauseNegWidth c ≤ W := by
  have h := clauseNegWidth_append_pos c [] hpos
  simp only [List.append_nil, List.filter_nil, List.length_nil] at h
  exact le_trans h (Nat.zero_le W)

private theorem seg_tri_succ (n : Nat) : tri (n + 1) = tri n + (n + 1) := by
  dsimp only [tri]
  have hmul : (n + 1) * (n + 1 + 1) = n * (n + 1) + (n + 1) * 2 := by ring
  rw [hmul, Nat.add_mul_div_right _ _ (by decide)]

private theorem seg_two_mul_tri (n : Nat) : 2 * tri n = n * (n + 1) := by
  induction n with
  | zero => rfl
  | succ k ih => rw [seg_tri_succ]; nlinarith

/-- Resolve a positive-literal tail `pos` against unit/guarded negative clauses
`f a : ⟨var a, false⟩ :: tail` (`∀ a ∈ xs`), yielding `tail` in `xs.length` steps while
maintaining `clauseNegWidth ≤ W`. -/
private theorem dagW_resolve_pos_list {α : Type} {n W : Nat} {cnf : CNF n}
    (varOf : α → Fin n) (tail : Clause n)
    (htail_nw : (tail.filter fun l => !l.sign).length ≤ W) :
    ∀ (xs : List α) (b : DAGWBuilder cnf W) (iCur : Nat) (fNeg : α → Nat),
      b.clauses[iCur]? = some (xs.map (fun a => ⟨varOf a, true⟩) ++ tail) →
      (∀ a ∈ xs, b.clauses[fNeg a]? = some (⟨varOf a, false⟩ :: tail)) →
      ∃ (b' : DAGWBuilder cnf W) (ext : List (DAGResStep n)) (iOut : Nat),
        b'.steps = b.steps ++ ext ∧ ext.length = xs.length ∧ b'.clauses[iOut]? = some tail := by
  intro xs
  induction xs with
  | nil =>
      intro b iCur _ hcur _
      exact ⟨b, [], iCur, (List.append_nil _).symm, rfl, by simpa using hcur⟩
  | cons a rest ih =>
      intro b iCur fNeg hcur hf
      let nextC := rest.map (fun x => ⟨varOf x, true⟩) ++ tail
      let st : DAGResStep n := .resolve (varOf a) iCur (fNeg a) nextC
      have hsv : st.isValid cnf b.clauses = true := by
        dsimp only [st, DAGResStep.isValid]
        rw [hcur, hf a List.mem_cons_self]
        simp only [List.map_cons, List.cons_append, Bool.and_eq_true, decide_eq_true_eq,
          List.all_eq_true, Bool.or_eq_true]
        refine ⟨⟨⟨List.mem_cons_self, List.mem_cons_self⟩, fun lt hlt => ?_⟩, fun lt hlt => ?_⟩
        · rcases List.mem_cons.mp hlt with rfl | hrest
          · exact Or.inl rfl
          · exact Or.inr hrest
        · rcases List.mem_cons.mp hlt with rfl | htl
          · exact Or.inl rfl
          · exact Or.inr (List.mem_append_right _ htl)
      have hnw : clauseNegWidth st.clause ≤ W :=
        le_trans (clauseNegWidth_append_pos _ tail fun lt hlt => by
          obtain ⟨_, _, rfl⟩ := List.mem_map.mp hlt; rfl) htail_nw
      let p1 := b.push st hsv hnw
      obtain ⟨b2, ext2, iOut, hsteps2, hlen2, hout⟩ :=
        ih p1.1.1 p1.1.2 fNeg p1.2.2.2.2 fun x hx => p1.2.2.2.1 _ _ (hf x (List.mem_cons_of_mem a hx))
      exact ⟨b2, st :: ext2, iOut, by rw [hsteps2, p1.2.1, List.append_assoc]; rfl,
        by simp [hlen2], hout⟩

/-- Derive all `indTargetClause (tri h) m p e` (`e : Fin m`) for an internal pyramid vertex
`p = (r, c)` from its children `u = (r+1, c)` and `w = (r+1, c+1)`, keeping `clauseNegWidth ≤ 5`. -/
private theorem pebInd_build_internal_vert {h m r c : Nat} (hh : 1 ≤ h) (hr : r + 1 < h) (hc : c ≤ r) :
    let N := tri h
    let u := pyrIdx h (r + 1) c hr (by omega)
    let w := pyrIdx h (r + 1) (c + 1) hr (by omega)
    let p := pyrIdx h r c (by omega) hc
    ∀ (es : List (Fin m)) (b : DAGWBuilder (pebIndCNF h m hh) 5) (fU fW : Fin m → Nat),
      (∀ a, b.clauses[fU a]? = some (indTargetClause N m u a)) →
      (∀ a, b.clauses[fW a]? = some (indTargetClause N m w a)) →
      ∃ (b' : DAGWBuilder (pebIndCNF h m hh) 5) (ext : List (DAGResStep (2 * N * m))) (fP : Fin m → Nat),
        b'.steps = b.steps ++ ext ∧
        ext.length ≤ es.length * (m * (4 * m + 4) + m + 2) ∧
        (∀ e ∈ es, b'.clauses[fP e]? = some (indTargetClause N m p e)) := by
  intro N u w p es
  induction es with
  | nil =>
      intro b _ _ _ _
      exact ⟨b, [], fun _ => 0, (List.append_nil _).symm, Nat.zero_le _, fun _ h => by cases h⟩
  | cons e rest ih =>
      intro b fU fW hfU hfW
      -- For fixed `e` and each `a : Fin m`, first build `[¬x_{u,a}, ¬x_{p,e}, y_{p,e}]`.
      have hforA : ∀ (as : List (Fin m)) (cur : DAGWBuilder (pebIndCNF h m hh) 5),
          (∀ a, cur.clauses[fU a]? = some (indTargetClause N m u a)) →
          (∀ a, cur.clauses[fW a]? = some (indTargetClause N m w a)) →
          ∃ (fin : DAGWBuilder (pebIndCNF h m hh) 5) (ext : List (DAGResStep (2 * N * m)))
            (fA : Fin m → Nat),
            fin.steps = cur.steps ++ ext ∧
            ext.length ≤ as.length * (4 * m + 4) ∧
            (∀ a ∈ as, fin.clauses[fA a]? =
              some [⟨indXVar N m u a, false⟩, ⟨indXVar N m p e, false⟩, ⟨indYVar N m p e, true⟩]) := by
        intro as
        induction as with
        | nil =>
            intro cur _ _
            exact ⟨cur, [], fun _ => 0, (List.append_nil _).symm, Nat.zero_le _, fun _ h => by cases h⟩
        | cons a arest iha =>
            intro cur hcU hcW
            let tailA : Clause (2 * N * m) :=
              [⟨indXVar N m u a, false⟩, ⟨indYVar N m u a, false⟩,
               ⟨indXVar N m p e, false⟩, ⟨indYVar N m p e, true⟩]
            -- Step 1: for all `b : Fin m`, derive `⟨x_{w,b}, false⟩ :: tailA` in 2 steps each.
            have hforB : ∀ (bs : List (Fin m)) (c0 : DAGWBuilder (pebIndCNF h m hh) 5),
                (∀ k, c0.clauses[fW k]? = some (indTargetClause N m w k)) →
                ∃ (c1 : DAGWBuilder (pebIndCNF h m hh) 5) (extB : List (DAGResStep (2 * N * m)))
                  (fB : Fin m → Nat),
                  c1.steps = c0.steps ++ extB ∧
                  extB.length ≤ bs.length * 2 ∧
                  (∀ k ∈ bs, c1.clauses[fB k]? = some (⟨indXVar N m w k, false⟩ :: tailA)) := by
              intro bs
              induction bs with
              | nil =>
                  intro c0 _
                  exact ⟨c0, [], fun _ => 0, (List.append_nil _).symm, Nat.zero_le _, fun _ h => by cases h⟩
              | cons k ks ihb =>
                  intro c0 hc0W
                  let stAx : DAGResStep (2 * N * m) := .axiomClause (indPropClause h m r c hr hc a k e)
                  have hvAx : stAx.isValid (pebIndCNF h m hh) c0.clauses = true :=
                    decide_eq_true (indPropClause_mem h m r c hh hr hc a k e)
                  have hnwAx : clauseNegWidth stAx.clause ≤ 5 := by
                    have h := clauseNegWidth_le_of_count (indPropClause h m r c hr hc a k e)
                    dsimp only [indPropClause] at h; simp at h; exact h
                  let pAx := c0.push stAx hvAx hnwAx
                  let resC := ⟨indXVar N m w k, false⟩ :: tailA
                  let stRes : DAGResStep (2 * N * m) :=
                    .resolve (indYVar N m w k) (fW k) pAx.1.2 resC
                  have hvRes : stRes.isValid (pebIndCNF h m hh) pAx.1.1.clauses = true := by
                    dsimp only [stRes, DAGResStep.isValid]
                    rw [pAx.2.2.2.1 _ _ (hc0W k), pAx.2.2.2.2]
                    simp only [indTargetClause, stAx, DAGResStep.clause, indPropClause, resC, tailA,
                      u, w, p, N, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true]
                    refine ⟨⟨⟨by simp, by simp⟩, fun lt hlt => ?_⟩, fun lt hlt => ?_⟩
                    · rcases List.mem_cons.mp hlt with rfl | h1
                      · exact Or.inr (by simp)
                      · obtain rfl := List.mem_singleton.mp h1; exact Or.inl rfl
                    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hlt
                      rcases hlt with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
                  have hnwRes : clauseNegWidth stRes.clause ≤ 5 :=
                    le_trans (clauseNegWidth_le_length _) (by simp [stRes, DAGResStep.clause, resC, tailA])
                  let pRes := pAx.1.1.push stRes hvRes hnwRes
                  obtain ⟨c2, ext2, fB2, hst2, hl2, hfb2⟩ := ihb pRes.1.1 fun j =>
                    pRes.2.2.2.1 _ _ (pAx.2.2.2.1 _ _ (hc0W j))
                  refine ⟨c2, stAx :: stRes :: ext2, fun j => if j = k then pRes.1.2 else fB2 j,
                    by rw [hst2, pRes.2.1, pAx.2.1]; simp [List.append_assoc],
                    by simp only [List.length_cons, Nat.add_mul, Nat.one_mul]; omega, fun j hj => ?_⟩
                  by_cases hjk : j = k
                  · subst hjk; simp only [↓reduceIte]
                    exact DAGWBuilder.get_mono hst2 pRes.2.2.2.2
                  · simp only [hjk, ↓reduceIte]
                    exact hfb2 j ((List.mem_cons.mp hj).resolve_left hjk)
            obtain ⟨c1, extB, fB, hstB, hlB, hfB⟩ := hforB (List.finRange m) cur hcW
            -- Push `indPtrClause N m w` and weaken to `ptr_w ++ tailA`, then resolve all `b : Fin m`.
            let stPtrW : DAGResStep (2 * N * m) := .axiomClause (indPtrClause N m w)
            have hvPtrW : stPtrW.isValid (pebIndCNF h m hh) c1.clauses = true :=
              decide_eq_true (indPtrClause_mem h m hh w)
            have hnwPtrW : clauseNegWidth stPtrW.clause ≤ 5 :=
              clauseNegWidth_all_pos _ fun lt hlt => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hlt; rfl
            let pPtrW := c1.push stPtrW hvPtrW hnwPtrW
            let stWkW : DAGResStep (2 * N * m) := .weaken pPtrW.1.2 (indPtrClause N m w ++ tailA)
            have hvWkW : stWkW.isValid (pebIndCNF h m hh) pPtrW.1.1.clauses = true := by
              dsimp only [stWkW, DAGResStep.isValid]; rw [pPtrW.2.2.2.2]
              exact List.all_eq_true.mpr fun lt hlt => decide_eq_true (List.mem_append_left _ hlt)
            have hnwWkW : clauseNegWidth stWkW.clause ≤ 5 :=
              le_trans (clauseNegWidth_append_pos _ tailA fun lt hlt => by
                obtain ⟨_, _, rfl⟩ := List.mem_map.mp hlt; rfl) (by simp [tailA])
            let pWkW := pPtrW.1.1.push stWkW hvWkW hnwWkW
            obtain ⟨c2, extRW, iTailA, hstRW, hlRW, hiTailA⟩ :=
              dagW_resolve_pos_list (fun k : Fin m => indXVar N m w k) tailA (by simp [tailA])
                (List.finRange m) pWkW.1.1 pWkW.1.2 fB pWkW.2.2.2.2 fun k hk =>
                pWkW.2.2.2.1 _ _ (pPtrW.2.2.2.1 _ _ (hfB k hk))
            -- Resolve `y_{u, a}` with `fU a` to get `[¬x_{u,a}, ¬x_{p,e}, y_{p,e}]`.
            let cDone : Clause (2 * N * m) :=
              [⟨indXVar N m u a, false⟩, ⟨indXVar N m p e, false⟩, ⟨indYVar N m p e, true⟩]
            let stU : DAGResStep (2 * N * m) := .resolve (indYVar N m u a) (fU a) iTailA cDone
            have hfU_c2 : c2.clauses[fU a]? = some (indTargetClause N m u a) :=
              DAGWBuilder.get_mono hstRW (pWkW.2.2.2.1 _ _ (pPtrW.2.2.2.1 _ _
                (DAGWBuilder.get_mono hstB (hcU a))))
            have hvU : stU.isValid (pebIndCNF h m hh) c2.clauses = true := by
              dsimp only [stU, DAGResStep.isValid]; rw [hfU_c2, hiTailA]
              simp only [indTargetClause, tailA, cDone, Bool.and_eq_true, decide_eq_true_eq,
                List.all_eq_true, Bool.or_eq_true]
              refine ⟨⟨⟨by simp, by simp⟩, fun lt hlt => ?_⟩, fun lt hlt => ?_⟩
              · rcases List.mem_cons.mp hlt with rfl | h1
                · exact Or.inr (by simp)
                · obtain rfl := List.mem_singleton.mp h1; exact Or.inl rfl
              · simp only [List.mem_cons, List.not_mem_nil, or_false] at hlt
                rcases hlt with rfl | rfl | rfl | rfl <;> simp
            have hnwU : clauseNegWidth stU.clause ≤ 5 :=
              le_trans (clauseNegWidth_le_length _) (by simp [stU, DAGResStep.clause, cDone])
            let pU := c2.push stU hvU hnwU
            have hsteps_a : pU.1.1.steps = cur.steps ++ (extB ++ [stPtrW, stWkW] ++ extRW ++ [stU]) := by
              rw [pU.2.1, hstRW, pWkW.2.1, pPtrW.2.1, hstB]; simp [List.append_assoc]
            obtain ⟨fin, extRest, fA2, hstRest, hlRest, hfA2⟩ := iha pU.1.1
              (fun j => DAGWBuilder.get_mono hsteps_a (hcU j))
              (fun j => DAGWBuilder.get_mono hsteps_a (hcW j))
            refine ⟨fin, (extB ++ [stPtrW, stWkW] ++ extRW ++ [stU]) ++ extRest,
              fun j => if j = a then pU.1.2 else fA2 j,
              by rw [hstRest, hsteps_a, List.append_assoc], ?_, fun j hj => ?_⟩
            · simp only [List.length_append, List.length_cons, List.length_nil, List.length_finRange] at hlB hlRW ⊢
              rw [Nat.add_mul, Nat.one_mul]; omega
            · by_cases hja : j = a
              · subst hja; simp only [↓reduceIte]
                exact DAGWBuilder.get_mono hstRest pU.2.2.2.2
              · simp only [hja, ↓reduceIte]
                exact hfA2 j ((List.mem_cons.mp hj).resolve_left hja)
      obtain ⟨b1, extA, fA, hstA, hlA, hfA⟩ := hforA (List.finRange m) b hfU hfW
      let stPtrU : DAGResStep (2 * N * m) := .axiomClause (indPtrClause N m u)
      have hvPtrU : stPtrU.isValid (pebIndCNF h m hh) b1.clauses = true :=
        decide_eq_true (indPtrClause_mem h m hh u)
      have hnwPtrU : clauseNegWidth stPtrU.clause ≤ 5 :=
        clauseNegWidth_all_pos _ fun lt hlt => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hlt; rfl
      let pPtrU := b1.push stPtrU hvPtrU hnwPtrU
      let stWkU : DAGResStep (2 * N * m) :=
        .weaken pPtrU.1.2 (indPtrClause N m u ++ indTargetClause N m p e)
      have hvWkU : stWkU.isValid (pebIndCNF h m hh) pPtrU.1.1.clauses = true := by
        dsimp only [stWkU, DAGResStep.isValid]; rw [pPtrU.2.2.2.2]
        exact List.all_eq_true.mpr fun lt hlt => decide_eq_true (List.mem_append_left _ hlt)
      have hnwWkU : clauseNegWidth stWkU.clause ≤ 5 :=
        le_trans (clauseNegWidth_append_pos _ (indTargetClause N m p e) fun lt hlt => by
          obtain ⟨_, _, rfl⟩ := List.mem_map.mp hlt; rfl) (by simp [indTargetClause])
      let pWkU := pPtrU.1.1.push stWkU hvWkU hnwWkU
      obtain ⟨b2, extRU, iPe, hstRU, hlRU, hiPe⟩ :=
        dagW_resolve_pos_list (fun a : Fin m => indXVar N m u a) (indTargetClause N m p e)
          (by simp [indTargetClause]) (List.finRange m) pWkU.1.1 pWkU.1.2 fA pWkU.2.2.2.2 fun a ha =>
          pWkU.2.2.2.1 _ _ (pPtrU.2.2.2.1 _ _ (hfA a ha))
      have hst_e : b2.steps = b.steps ++ (extA ++ [stPtrU, stWkU] ++ extRU) := by
        rw [hstRU, pWkU.2.1, pPtrU.2.1, hstA]; simp [List.append_assoc]
      obtain ⟨bFin, extRest, fP2, hstRest, hlRest, hfP2⟩ := ih b2 fU fW
        (fun a => DAGWBuilder.get_mono hst_e (hfU a))
        (fun a => DAGWBuilder.get_mono hst_e (hfW a))
      refine ⟨bFin, (extA ++ [stPtrU, stWkU] ++ extRU) ++ extRest,
        fun j => if j = e then iPe else fP2 j,
        by rw [hstRest, hst_e, List.append_assoc], ?_, fun j hj => ?_⟩
      · simp only [List.length_append, List.length_cons, List.length_nil, List.length_finRange] at hlA hlRU ⊢
        rw [Nat.add_mul, Nat.one_mul]; omega
      · by_cases hje : j = e
        · subst hje; simp only [↓reduceIte]; exact DAGWBuilder.get_mono hstRest hiPe
        · simp only [hje, ↓reduceIte]; exact hfP2 j ((List.mem_cons.mp hj).resolve_left hje)

/-- **Neg-Width-5 Polynomial `DAGResProof` of `pebIndCNF h m`:**
Every `pebIndCNF h m` (`1 ≤ h`, `1 ≤ m`) has a `DAGResProof` of size
`≤ 25 * (tri h + 1) * m ^ 3` with `DAGNegWidthLe 5`. -/
theorem pebIndCNF_dagRes_poly_negWidth5 (h m : Nat) (hh : 1 ≤ h) (hm : 1 ≤ m) :
    ∃ δ : DAGResProof (pebIndCNF h m hh),
      DAGNegWidthLe 5 δ ∧ δ.size ≤ 25 * (tri h + 1) * m ^ 3 := by
  let N := tri h
  -- Bottom row `r = h - 1`: push source clauses `indSourceClause h m hh c a`.
  have hbot : ∀ (cs : List (Fin h)) (b : DAGWBuilder (pebIndCNF h m hh) 5),
      ∃ (b' : DAGWBuilder (pebIndCNF h m hh) 5) (ext : List (DAGResStep (2 * N * m)))
        (f : Fin h → Fin m → Nat),
        b'.steps = b.steps ++ ext ∧ ext.length ≤ cs.length * m ∧
        ∀ c ∈ cs, ∀ a : Fin m,
          b'.clauses[f c a]? = some (indTargetClause N m (pyrIdx h (h - 1) c.val (by omega) (by omega)) a) := by
    intro cs
    induction cs with
    | nil =>
        intro b
        exact ⟨b, [], fun _ _ => 0, (List.append_nil _).symm, Nat.zero_le _, fun _ h => by cases h⟩
    | cons c cs ih =>
        intro b
        have hcol : ∀ (as : List (Fin m)) (b0 : DAGWBuilder (pebIndCNF h m hh) 5),
            ∃ (b1 : DAGWBuilder (pebIndCNF h m hh) 5) (ext : List (DAGResStep (2 * N * m)))
              (fa : Fin m → Nat),
              b1.steps = b0.steps ++ ext ∧ ext.length = as.length ∧
              ∀ a ∈ as, b1.clauses[fa a]? = some (indSourceClause h m hh c a) := by
          intro as
          induction as with
          | nil =>
              intro b0
              exact ⟨b0, [], fun _ => 0, (List.append_nil _).symm, rfl, fun _ h => by cases h⟩
          | cons a as iha =>
              intro b0
              let st : DAGResStep (2 * N * m) := .axiomClause (indSourceClause h m hh c a)
              have hv : st.isValid (pebIndCNF h m hh) b0.clauses = true :=
                decide_eq_true (indSourceClause_mem h m hh c a)
              have hnw : clauseNegWidth st.clause ≤ 5 :=
                le_trans (clauseNegWidth_le_length _)
                  (by simp [st, DAGResStep.clause, indSourceClause, indTargetClause])
              let p1 := b0.push st hv hnw
              obtain ⟨b2, ext2, fa2, hst2, hl2, hfa2⟩ := iha p1.1.1
              refine ⟨b2, st :: ext2, fun j => if j = a then p1.1.2 else fa2 j,
                by rw [hst2, p1.2.1, List.append_assoc]; rfl, by simp [hl2], fun j hj => ?_⟩
              by_cases hja : j = a
              · subst hja; simp only [↓reduceIte]; exact DAGWBuilder.get_mono hst2 p1.2.2.2.2
              · simp only [hja, ↓reduceIte]; exact hfa2 j ((List.mem_cons.mp hj).resolve_left hja)
        obtain ⟨b1, ext1, fa, hst1, hl1, hfa⟩ := hcol (List.finRange m) b
        obtain ⟨b2, ext2, f2, hst2, hl2, hf2⟩ := ih b1
        refine ⟨b2, ext1 ++ ext2, fun c' a => if c' = c then fa a else f2 c' a,
          by rw [hst2, hst1, List.append_assoc], ?_, fun c' hc' a => ?_⟩
        · rw [List.length_append, hl1, List.length_finRange, List.length_cons, Nat.add_mul, Nat.one_mul]
          omega
        · by_cases hcc : c' = c
          · subst hcc; simp only [↓reduceIte]
            exact DAGWBuilder.get_mono hst2 (hfa a (List.mem_finRange a))
          · simp only [hcc, ↓reduceIte]; exact hf2 c' ((List.mem_cons.mp hc').resolve_left hcc) a
  -- Row-by-row upward induction from `k = 0` (row `h - 1`) to `k = h - 1` (row `0`).
  let rowBud := m * (m * (4 * m + 4) + m + 2)
  have hup : ∀ (k : Nat), k ≤ h - 1 →
      ∃ (b : DAGWBuilder (pebIndCNF h m hh) 5) (fRow : Fin (h - 1 - k + 1) → Fin m → Nat),
        b.steps.length ≤ (h + k * h) * rowBud ∧
        ∀ (c : Fin (h - 1 - k + 1)) (a : Fin m),
          b.clauses[fRow c a]? = some (indTargetClause N m (pyrIdx h (h - 1 - k) c.val (by omega) (by omega)) a) := by
    intro k
    induction k with
    | zero =>
        intro _
        obtain ⟨b, ext, f, hst, hl, hf⟩ := hbot (List.finRange h) (DAGWBuilder.empty _ 5)
        have hbh : b.steps.length ≤ h * m := by
          rw [hst, DAGWBuilder.empty, List.nil_append]; simpa using hl
        have hm_le : m ≤ rowBud := by
          dsimp only [rowBud]
          have : 1 ≤ m * (4 * m + 4) + m + 2 := by omega
          exact Nat.le_mul_of_pos_right m this
        refine ⟨b, fun c a => f ⟨c.val, by omega⟩ a, ?_, fun c a => ?_⟩
        · simp only [Nat.zero_mul, Nat.add_zero]
          exact le_trans hbh (Nat.mul_le_mul_left h hm_le)
        · exact hf ⟨c.val, by omega⟩ (List.mem_finRange _) a
    | succ k ih =>
        intro hk
        obtain ⟨b0, fPrev, hlen0, hfPrev⟩ := ih (by omega)
        let r := h - 1 - (k + 1)
        have hr_lt : r + 1 < h := by dsimp only [r]; omega
        have hr_eq : r + 1 = h - 1 - k := by dsimp only [r]; omega
        have hcols : ∀ (cs : List (Fin (r + 1))) (cur : DAGWBuilder (pebIndCNF h m hh) 5),
            (∀ (c : Fin (h - 1 - k + 1)) (a : Fin m),
              cur.clauses[fPrev c a]? =
                some (indTargetClause N m (pyrIdx h (h - 1 - k) c.val (by omega) (by omega)) a)) →
            ∃ (fin : DAGWBuilder (pebIndCNF h m hh) 5) (ext : List (DAGResStep (2 * N * m)))
              (fCur : Fin (r + 1) → Fin m → Nat),
              fin.steps = cur.steps ++ ext ∧ ext.length ≤ cs.length * rowBud ∧
              ∀ c ∈ cs, ∀ a : Fin m,
                fin.clauses[fCur c a]? =
                  some (indTargetClause N m (pyrIdx h r c.val (by omega) (by omega)) a) := by
          intro cs
          induction cs with
          | nil =>
              intro cur _
              exact ⟨cur, [], fun _ _ => 0, (List.append_nil _).symm, Nat.zero_le _,
                fun _ h => by cases h⟩
          | cons c cs ihc =>
              intro cur hcur
              have hc_le : c.val ≤ r := Nat.le_of_lt_succ c.isLt
              have hfU : ∀ a, cur.clauses[fPrev ⟨c.val, by omega⟩ a]? =
                  some (indTargetClause N m (pyrIdx h (r + 1) c.val hr_lt (by omega)) a) := fun a => by
                simpa [hr_eq] using hcur ⟨c.val, by omega⟩ a
              have hfW : ∀ a, cur.clauses[fPrev ⟨c.val + 1, by omega⟩ a]? =
                  some (indTargetClause N m (pyrIdx h (r + 1) (c.val + 1) hr_lt (by omega)) a) := fun a => by
                simpa [hr_eq] using hcur ⟨c.val + 1, by omega⟩ a
              obtain ⟨b1, ext1, fP, hst1, hl1, hfP⟩ :=
                pebInd_build_internal_vert hh hr_lt hc_le (List.finRange m) cur
                  (fPrev ⟨c.val, by omega⟩) (fPrev ⟨c.val + 1, by omega⟩) hfU hfW
              obtain ⟨b2, ext2, fC2, hst2, hl2, hfC2⟩ := ihc b1 fun j a =>
                DAGWBuilder.get_mono hst1 (hcur j a)
              refine ⟨b2, ext1 ++ ext2, fun c' a => if c' = c then fP a else fC2 c' a,
                by rw [hst2, hst1, List.append_assoc], ?_, fun c' hc' a => ?_⟩
              · rw [List.length_append, List.length_cons, Nat.add_mul, Nat.one_mul]
                rw [List.length_finRange] at hl1
                dsimp only [rowBud] at hl2 ⊢; omega
              · by_cases hcc : c' = c
                · subst hcc; simp only [↓reduceIte]
                  exact DAGWBuilder.get_mono hst2 (hfP a (List.mem_finRange a))
                · simp only [hcc, ↓reduceIte]; exact hfC2 c' ((List.mem_cons.mp hc').resolve_left hcc) a
        obtain ⟨bFin, extRow, fCur, hstRow, hlRow, hfCur⟩ := hcols (List.finRange (r + 1)) b0 hfPrev
        refine ⟨bFin, fCur, ?_, fun c a => hfCur c (List.mem_finRange c) a⟩
        rw [hstRow, List.length_append]
        rw [List.length_finRange] at hlRow
        have hr1_le : r + 1 ≤ h := by dsimp only [r]; omega
        have hmul : (r + 1) * rowBud ≤ h * rowBud := Nat.mul_le_mul_right rowBud hr1_le
        have hsum : (h + k * h) * rowBud + h * rowBud = (h + (k + 1) * h) * rowBud := by ring
        omega
  obtain ⟨bTop, fTop, hlenTop, hfTop⟩ := hup (h - 1) (Nat.le_refl _)
  let rt := pyrIdx h 0 0 hh (Nat.le_refl 0)
  have hRt : ∀ a : Fin m, bTop.clauses[fTop ⟨0, by omega⟩ a]? = some (indTargetClause N m rt a) := fun a => by
    have hz : h - 1 - (h - 1) = 0 := Nat.sub_self (h - 1)
    simpa [rt, hz] using hfTop ⟨0, by omega⟩ a
  -- Resolve each root target `[¬x_{rt,a}, y_{rt,a}]` with `indSinkClause [¬x_{rt,a}, ¬y_{rt,a}]`.
  have hsink : ∀ (as : List (Fin m)) (cur : DAGWBuilder (pebIndCNF h m hh) 5),
      (∀ a, cur.clauses[fTop ⟨0, by omega⟩ a]? = some (indTargetClause N m rt a)) →
      ∃ (fin : DAGWBuilder (pebIndCNF h m hh) 5) (ext : List (DAGResStep (2 * N * m))) (fNeg : Fin m → Nat),
        fin.steps = cur.steps ++ ext ∧ ext.length = 2 * as.length ∧
        ∀ a ∈ as, fin.clauses[fNeg a]? = some [⟨indXVar N m rt a, false⟩] := by
    intro as
    induction as with
    | nil =>
        intro cur _
        exact ⟨cur, [], fun _ => 0, (List.append_nil _).symm, rfl, fun _ h => by cases h⟩
    | cons a as iha =>
        intro cur hcur
        let stS : DAGResStep (2 * N * m) := .axiomClause (indSinkClause h m hh a)
        have hvS : stS.isValid (pebIndCNF h m hh) cur.clauses = true :=
          decide_eq_true (indSinkClause_mem h m hh a)
        have hnwS : clauseNegWidth stS.clause ≤ 5 :=
          le_trans (clauseNegWidth_le_length _) (by simp [stS, DAGResStep.clause, indSinkClause])
        let pS := cur.push stS hvS hnwS
        let stR : DAGResStep (2 * N * m) :=
          .resolve (indYVar N m rt a) (fTop ⟨0, by omega⟩ a) pS.1.2 [⟨indXVar N m rt a, false⟩]
        have hvR : stR.isValid (pebIndCNF h m hh) pS.1.1.clauses = true := by
          dsimp only [stR, DAGResStep.isValid]
          rw [pS.2.2.2.1 _ _ (hcur a), pS.2.2.2.2]
          simp only [indTargetClause, stS, DAGResStep.clause, indSinkClause, rt, N, Bool.and_eq_true,
            decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true]
          refine ⟨⟨⟨by simp, by simp⟩, fun lt hlt => ?_⟩, fun lt hlt => ?_⟩
          · rcases List.mem_cons.mp hlt with rfl | h1
            · exact Or.inr List.mem_cons_self
            · obtain rfl := List.mem_singleton.mp h1; exact Or.inl rfl
          · rcases List.mem_cons.mp hlt with rfl | h1
            · exact Or.inr List.mem_cons_self
            · obtain rfl := List.mem_singleton.mp h1; exact Or.inl rfl
        have hnwR : clauseNegWidth stR.clause ≤ 5 :=
          le_trans (clauseNegWidth_le_length _) (by simp [stR, DAGResStep.clause])
        let pR := pS.1.1.push stR hvR hnwR
        obtain ⟨fin, ext2, fN2, hst2, hl2, hfN2⟩ := iha pR.1.1 fun j =>
          pR.2.2.2.1 _ _ (pS.2.2.2.1 _ _ (hcur j))
        refine ⟨fin, stS :: stR :: ext2, fun j => if j = a then pR.1.2 else fN2 j,
          by rw [hst2, pR.2.1, pS.2.1]; simp [List.append_assoc],
          by simp only [List.length_cons]; omega, fun j hj => ?_⟩
        by_cases hja : j = a
        · subst hja; simp only [↓reduceIte]; exact DAGWBuilder.get_mono hst2 pR.2.2.2.2
        · simp only [hja, ↓reduceIte]; exact hfN2 j ((List.mem_cons.mp hj).resolve_left hja)
  obtain ⟨bNeg, extS, fNeg, hstS, hlS, hfNeg⟩ := hsink (List.finRange m) bTop hRt
  let stPtr : DAGResStep (2 * N * m) := .axiomClause (indPtrClause N m rt)
  have hvPtr : stPtr.isValid (pebIndCNF h m hh) bNeg.clauses = true :=
    decide_eq_true (indPtrClause_mem h m hh rt)
  have hnwPtr : clauseNegWidth stPtr.clause ≤ 5 :=
    clauseNegWidth_all_pos _ fun lt hlt => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hlt; rfl
  let pPtr := bNeg.push stPtr hvPtr hnwPtr
  obtain ⟨bFin, extPtr, iNil, hstPtr, hlPtr, hiNil⟩ :=
    dagW_resolve_pos_list (fun a : Fin m => indXVar N m rt a) [] (by simp)
      (List.finRange m) pPtr.1.1 pPtr.1.2 fNeg (by simpa [stPtr, DAGResStep.clause, indPtrClause] using pPtr.2.2.2.2)
      fun a ha => pPtr.2.2.2.1 _ _ (hfNeg a ha)
  let stEnd : DAGResStep (2 * N * m) := .weaken iNil []
  have hvEnd : stEnd.isValid (pebIndCNF h m hh) bFin.clauses = true := by
    dsimp only [stEnd, DAGResStep.isValid]; rw [hiNil]; rfl
  let pEnd := bFin.push stEnd hvEnd (Nat.zero_le 5)
  have hne : pEnd.1.1.steps ≠ [] := by
    rw [pEnd.2.1]; exact List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
  have hlast : (pEnd.1.1.steps.getLast hne).clause = [] := by
    rw [List.getLast_eq_getElem]
    simp only [pEnd.2.1, List.length_append, List.length_singleton, Nat.add_sub_cancel]
    rw [List.getElem_append_right (by omega)]; simp [stEnd, DAGResStep.clause]
  let δ : DAGResProof (pebIndCNF h m hh) := ⟨pEnd.1.1.steps, pEnd.1.1.valid, hne, hlast⟩
  refine ⟨δ, pEnd.1.1.negW, ?_⟩
  dsimp only [δ, DAGResProof.size]
  rw [pEnd.2.1, hstPtr, pPtr.2.1, hstS]
  simp only [List.length_append, List.length_singleton, hlS, hlPtr, List.length_finRange]
  have hrow_le : rowBud ≤ 11 * m ^ 3 := by
    dsimp only [rowBud]
    have hm2 : m ≤ m ^ 2 := by rw [Nat.pow_two]; exact Nat.le_mul_self m
    have hm3 : m ^ 2 ≤ m ^ 3 := by
      calc m ^ 2 = m ^ 2 * 1 := (Nat.mul_one _).symm
        _ ≤ m ^ 2 * m := Nat.mul_le_mul_left _ hm
        _ = m ^ 3 := by ring
    nlinarith
  have htri_ge : h * h ≤ 2 * tri h := by
    have h2 := seg_two_mul_tri h; nlinarith
  have hhh : h + (h - 1) * h = h * h := by
    have : 1 + (h - 1) = h := by omega
    calc h + (h - 1) * h = (1 + (h - 1)) * h := by ring
      _ = h * h := by rw [this]
  have h1 : (h + (h - 1) * h) * rowBud ≤ 22 * tri h * m ^ 3 := by
    rw [hhh]
    calc h * h * rowBud ≤ (2 * tri h) * (11 * m ^ 3) := Nat.mul_le_mul htri_ge hrow_le
      _ = 22 * tri h * m ^ 3 := by ring
  have hm3_ge : m ≤ m ^ 3 := by
    calc m = m ^ 1 := (Nat.pow_one _).symm
      _ ≤ m ^ 3 := Nat.pow_le_pow_right hm (by decide)
  have hm3_pos : 1 ≤ m ^ 3 := Nat.pow_pos hm
  nlinarith

/-- Parameterized hard CNF family `perm(pebIndCNF h m ^ (4 * V ^ 2))` separating `Tree-OBDD`
from `DAGRes` over arbitrary variable orderings. -/
def sep1PebIndPermCNF (h : Nat) (hh : 4 ≤ h) :
    CNF (segNumVars (2 * tri h * (128 * tri h) ^ 5)
      (4 * (2 * tri h * (128 * tri h) ^ 5) ^ 2)) :=
  let V := 2 * tri h * (128 * tri h) ^ 5
  have hV : 1 ≤ V := by
    have htri := tri_pos (show 1 ≤ h by omega)
    have hm := Nat.pow_pos (n := 5) (show 0 < 128 * tri h by omega)
    exact Nat.mul_pos (by omega) hm
  permBlowupCNF (4 * V ^ 2) (by have := Nat.pow_pos (n := 2) hV; omega)
    (pebIndCNF h ((128 * tri h) ^ 5) (by omega))

/-- **Separation 1 (`Tree-OBDD ≰_p DAGRes` over Arbitrary Variable Orderings):**
Arbitrary-order tree-like OBDD (`treeOBDDAnyOrderCNFSystem`) cannot polynomially simulate
general DAG Resolution (`dagResSystem`). -/
theorem treeOBDDAnyOrder_cannot_p_simulate_dagRes :
    ¬ PSimulates treeOBDDAnyOrderCNFSystem dagResSystem := by
  intro ⟨c, k, hsim⟩
  -- For every `h ≥ 4`, `sep1PebIndPermCNF h` has poly(`h`) `DAGResProof` + `cnfSize` + `numVars`,
  -- while every `TreeOBDDProof` under ANY variable order has `h - 1 ≤ (4 * ceilLog2 S + 12) * (ceilLog2 S + 1)`.
  have hpoly_all : ∃ E : Nat, ∀ (h : Nat) (hh : 128 ≤ h),
      ∃ δ : DAGResProof (sep1PebIndPermCNF h (by omega)),
        δ.size + cnfSize (sep1PebIndPermCNF h (by omega)) +
          segNumVars (2 * tri h * (128 * tri h) ^ 5)
            (4 * (2 * tri h * (128 * tri h) ^ 5) ^ 2) + 2 ≤ h ^ E := by
    refine ⟨460, fun h hh => ?_⟩
    let N := tri h
    let mInd := (128 * N) ^ 5
    let V := 2 * N * mInd
    let mB := 4 * V ^ 2
    have htri1 : 1 ≤ N := tri_pos (by omega)
    have htri_le : N ≤ h ^ 2 := by
      have h2 := seg_two_mul_tri h; dsimp only [N]; nlinarith
    have hmInd1 : 1 ≤ mInd := Nat.pow_pos (by omega)
    have hV1 : 1 ≤ V := Nat.mul_pos (by omega) hmInd1
    have hmB1 : 1 ≤ mB := by have := Nat.pow_pos (n := 2) hV1; omega
    have hpeb_nw : ∀ cl ∈ pebIndCNF h mInd (by omega), clauseNegWidth cl ≤ 5 := by
      intro cl hcl
      dsimp only [pebIndCNF] at hcl
      rcases List.mem_append.mp hcl with h123 | h4
      · rcases List.mem_append.mp h123 with h12 | h3
        · rcases List.mem_append.mp h12 with h1 | h2
          · obtain ⟨v, _, rfl⟩ := List.mem_map.mp h1
            exact clauseNegWidth_all_pos _ fun lt hlt => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hlt; rfl
          · obtain ⟨a, _, rfl⟩ := List.mem_map.mp h2
            exact le_trans (clauseNegWidth_le_length _) (by simp [indSinkClause])
        · obtain ⟨c', _, hc'⟩ := List.mem_flatMap.mp h3
          obtain ⟨a, _, rfl⟩ := List.mem_map.mp hc'
          exact le_trans (clauseNegWidth_le_length _) (by simp [indSourceClause, indTargetClause])
      · obtain ⟨r', _, hr'⟩ := List.mem_flatMap.mp h4
        obtain ⟨c', _, hc'⟩ := List.mem_flatMap.mp hr'
        obtain ⟨a, _, ha⟩ := List.mem_flatMap.mp hc'
        obtain ⟨b, _, hb⟩ := List.mem_flatMap.mp ha
        obtain ⟨e, _, rfl⟩ := List.mem_map.mp hb
        have hnw := clauseNegWidth_le_of_count (indPropClause h mInd r'.val c'.val (by omega) (by omega) a b e)
        dsimp only [indPropClause] at hnw; simp at hnw; exact hnw
    have hpeb_clen : ∀ cl ∈ pebIndCNF h mInd (by omega), cl.length ≤ mInd + 6 := by
      intro cl hcl
      dsimp only [pebIndCNF] at hcl
      rcases List.mem_append.mp hcl with h123 | h4
      · rcases List.mem_append.mp h123 with h12 | h3
        · rcases List.mem_append.mp h12 with h1 | h2
          · obtain ⟨v, _, rfl⟩ := List.mem_map.mp h1
            simp [indPtrClause]
          · obtain ⟨a, _, rfl⟩ := List.mem_map.mp h2
            simp [indSinkClause]
        · obtain ⟨c', _, hc'⟩ := List.mem_flatMap.mp h3
          obtain ⟨a, _, rfl⟩ := List.mem_map.mp hc'
          simp [indSourceClause, indTargetClause]
      · obtain ⟨r', _, hr'⟩ := List.mem_flatMap.mp h4
        obtain ⟨c', _, hc'⟩ := List.mem_flatMap.mp hr'
        obtain ⟨a, _, ha⟩ := List.mem_flatMap.mp hc'
        obtain ⟨b, _, hb⟩ := List.mem_flatMap.mp ha
        obtain ⟨e, _, rfl⟩ := List.mem_map.mp hb
        simp [indPropClause]
    have hpeb_len : (pebIndCNF h mInd (by omega)).length ≤ 4 * h ^ 2 * mInd ^ 3 := by
      dsimp only [pebIndCNF]
      simp only [List.length_append, List.length_map, List.length_finRange]
      have h3 : ((List.finRange h).flatMap fun c' =>
          (List.finRange mInd).map fun a => indSourceClause h mInd (by omega) c' a).length ≤ h * mInd := by
        refine le_trans (wphp_flatMap_length_le_of _ _ mInd fun _ _ => by simp) (by simp)
      have h4 : ((List.finRange (h - 1)).flatMap fun r' =>
          (List.finRange (r'.val + 1)).flatMap fun c' =>
            indPropVertexClauses h mInd r'.val c'.val (by omega) (by omega)).length ≤ h * (h * mInd ^ 3) := by
        refine le_trans (wphp_flatMap_length_le_of _ _ (h * mInd ^ 3) fun r' _ => ?_) (by
          rw [List.length_finRange]; exact Nat.mul_le_mul_right _ (by omega))
        refine le_trans (wphp_flatMap_length_le_of _ _ (mInd ^ 3) fun c' _ => ?_) (by
          rw [List.length_finRange]; exact Nat.mul_le_mul_right _ (by have := r'.isLt; omega))
        dsimp only [indPropVertexClauses]
        refine le_trans (wphp_flatMap_length_le_of _ _ (mInd * mInd) fun a _ => ?_) (by
          rw [List.length_finRange]; exact le_of_eq (by ring))
        exact le_trans (wphp_flatMap_length_le_of _ _ mInd fun b _ => by simp) (by simp)
      have hm1 : mInd ≤ mInd ^ 3 := by
        calc mInd = mInd ^ 1 := (Nat.pow_one _).symm
          _ ≤ mInd ^ 3 := Nat.pow_le_pow_right hmInd1 (by decide)
      have h1_le : 1 ≤ mInd ^ 3 := Nat.pow_pos hmInd1
      nlinarith
    obtain ⟨δ0, hnw0, hsz0⟩ := pebIndCNF_dagRes_poly_negWidth5 h mInd (by omega) hmInd1
    obtain ⟨δ1, hsz1⟩ := segerlind_cor9_orify_dagRes hmB1 hpeb_nw δ0 hnw0
    obtain ⟨δ2, hsz2⟩ := segerlind_lemma12_permBlowup_dagRes hmB1 δ1
    obtain ⟨hvars, _, hcnf_sz⟩ := segerlind_lemma11_permBlowup_size hmB1 hpeb_nw hpeb_clen
    refine ⟨δ2, ?_⟩
    -- Since `128 ≤ h`, every constant (`2, 4, 25, 128`) is `≤ h`, absorbing cleanly into `h ^ e`.
    have hpow_mul : ∀ {a b c d : Nat}, a ≤ h ^ b → c ≤ h ^ d → a * c ≤ h ^ (b + d) := by
      intro a b c d hab hcd; rw [Nat.pow_add]; exact Nat.mul_le_mul hab hcd
    have hpow_mono : ∀ {a b : Nat}, a ≤ b → h ^ a ≤ h ^ b := fun hab =>
      Nat.pow_le_pow_right (by omega) hab
    have hpow_sum2 : ∀ {a b e : Nat}, a ≤ h ^ e → b ≤ h ^ e → a + b ≤ h ^ (e + 1) := by
      intro a b e ha hb
      calc a + b ≤ h ^ e + h ^ e := Nat.add_le_add ha hb
        _ = 2 * h ^ e := by omega
        _ ≤ h * h ^ e := Nat.mul_le_mul_right _ (by omega)
        _ = h ^ (e + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
    have h1_h : ∀ e, 1 ≤ h ^ e := fun e => Nat.pow_pos (by omega)
    have h128N : 128 * N ≤ h ^ 3 := by
      have := hpow_mul (show 128 ≤ h ^ 1 by simp; omega) htri_le; exact this
    have hmInd_le : mInd ≤ h ^ 15 := by
      dsimp only [mInd]
      calc (128 * N) ^ 5 ≤ (h ^ 3) ^ 5 := Nat.pow_le_pow_left h128N 5
        _ = h ^ 15 := (Nat.pow_mul h 3 5).symm
    have hV_le : V ≤ h ^ 18 := by
      dsimp only [V]
      have h2N : 2 * N ≤ h ^ 3 := hpow_mul (show 2 ≤ h ^ 1 by simp; omega) htri_le
      exact hpow_mul h2N hmInd_le
    have hmB_le : mB ≤ h ^ 37 := by
      dsimp only [mB]
      have hV2 : V ^ 2 ≤ h ^ 36 := by
        calc V ^ 2 ≤ (h ^ 18) ^ 2 := Nat.pow_le_pow_left hV_le 2
          _ = h ^ 36 := (Nat.pow_mul h 18 2).symm
      exact hpow_mul (show 4 ≤ h ^ 1 by simp; omega) hV2
    let P := segerlindPrime V mB
    have hp_le : P ≤ h ^ 56 := by
      have hVmB : V * mB ≤ h ^ 55 := hpow_mul hV_le hmB_le
      have h5 : 5 ≤ h ^ 55 := le_trans (show 5 ≤ h ^ 1 by simp; omega) (hpow_mono (by decide))
      exact le_trans (segerlindPrime_le V mB)
        (hpow_mul (show 2 ≤ h ^ 1 by simp; omega) (Nat.max_le.mpr ⟨h5, hVmB⟩))
    have hP2 : P ^ 2 ≤ h ^ 112 := by
      calc P ^ 2 ≤ (h ^ 56) ^ 2 := Nat.pow_le_pow_left hp_le 2
        _ = h ^ 112 := (Nat.pow_mul h 56 2).symm
    have hP1P : (P - 1) * P ≤ h ^ 112 :=
      le_trans (by rw [Nat.pow_two]; exact Nat.mul_le_mul_right P (Nat.sub_le P 1)) hP2
    have hmB5 : mB ^ 5 ≤ h ^ 185 := by
      calc mB ^ 5 ≤ (h ^ 37) ^ 5 := Nat.pow_le_pow_left hmB_le 5
        _ = h ^ (37 * 5) := (Nat.pow_mul h 37 5).symm
    have hmB2 : mB ^ 2 ≤ h ^ 74 := by
      calc mB ^ 2 ≤ (h ^ 37) ^ 2 := Nat.pow_le_pow_left hmB_le 2
        _ = h ^ 74 := (Nat.pow_mul h 37 2).symm
    have hmB7 : mB ^ 7 ≤ h ^ (185 + 74) := by
      rw [show (7 : Nat) = 5 + 2 from rfl, Nat.pow_add]; exact hpow_mul hmB5 hmB2
    have hmInd3 : mInd ^ 3 ≤ h ^ 45 := by
      calc mInd ^ 3 ≤ (h ^ 15) ^ 3 := Nat.pow_le_pow_left hmInd_le 3
        _ = h ^ 45 := (Nat.pow_mul h 15 3).symm
    have hpeb_len' : (pebIndCNF h mInd (by omega)).length ≤ h ^ 48 :=
      le_trans hpeb_len (hpow_mul (hpow_mul (show 4 ≤ h ^ 1 by simp; omega) (Nat.le_refl (h ^ 2))) hmInd3)
    have hsz0' : δ0.size ≤ h ^ 49 := by
      have ht1 : tri h + 1 ≤ h ^ 3 := hpow_sum2 htri_le (h1_h 2)
      have h25 : 25 * (tri h + 1) ≤ h ^ 4 := hpow_mul (show 25 ≤ h ^ 1 by simp; omega) ht1
      exact le_trans hsz0 (hpow_mul h25 hmInd3)
    have hδ1_le : δ1.size ≤ h ^ 311 := by
      have hm2 : mB ^ 2 + mB + 2 ≤ 4 * mB ^ 2 := by
        have h1 : mB ≤ mB ^ 2 := by rw [Nat.pow_two]; exact Nat.le_mul_self mB
        have h2 : 1 ≤ mB ^ 2 := Nat.pow_pos hmB1
        omega
      have ht1 : (pebIndCNF h mInd (by omega)).length * mB ^ 5 ≤ h ^ 309 :=
        le_trans (hpow_mul hpeb_len' hmB5) (hpow_mono (by decide))
      have ht2 : δ0.size * (mB ^ 5 * (mB ^ 2 + mB + 2)) ≤ h ^ 309 := by
        have hfac : mB ^ 5 * (mB ^ 2 + mB + 2) ≤ 4 * mB ^ 7 := by
          calc mB ^ 5 * (mB ^ 2 + mB + 2) ≤ mB ^ 5 * (4 * mB ^ 2) := Nat.mul_le_mul_left _ hm2
            _ = 4 * (mB ^ 5 * mB ^ 2) := by ring
            _ = 4 * mB ^ 7 := by rw [← Nat.pow_add]
        have h4m : 4 * mB ^ 7 ≤ h ^ 260 := by
          have h1 := hpow_mul (show 4 ≤ h ^ 1 by simp; omega) hmB7
          rwa [show 1 + (185 + 74) = 260 from rfl] at h1
        have h2 := hpow_mul hsz0' (le_trans hfac h4m)
        rwa [show 49 + 260 = 309 from rfl] at h2
      have h3 := hpow_sum2 (hpow_sum2 ht1 ht2) (h1_h (309 + 1))
      rw [show 309 + 1 + 1 = 311 from rfl] at h3
      exact le_trans hsz1 h3
    have hδ2_le : δ2.size ≤ h ^ 425 := by
      have ht1 : (P - 1) * P * δ1.size ≤ h ^ 423 := by
        have h1 := hpow_mul hP1P hδ1_le
        rwa [show 112 + 311 = 423 from rfl] at h1
      have ht2 : (P - 1) * P ≤ h ^ 423 := le_trans hP1P (hpow_mono (by decide))
      have h2 : 2 ≤ h ^ (423 + 1) := le_trans (show 2 ≤ h ^ 1 by simp; omega) (hpow_mono (by decide))
      have h3 := hpow_sum2 (hpow_sum2 ht1 ht2) h2
      rw [show 423 + 1 + 1 = 425 from rfl] at h3
      exact le_trans hsz2 h3
    have hcnf_le : cnfSize (sep1PebIndPermCNF h (by omega)) ≤ h ^ 459 := by
      have hL1 : 1 + (P - 1) * P * ((pebIndCNF h mInd (by omega)).length * mB ^ 5) ≤ h ^ 346 := by
        have h1 := hpow_mul hP1P (hpow_mul hpeb_len' hmB5)
        rw [show 112 + (48 + 185) = 345 from rfl] at h1
        have h2 := hpow_sum2 (h1_h 345) h1
        rwa [show 345 + 1 = 346 from rfl] at h2
      have hW1 : max ((P - 1) * P) ((mInd + 6) * mB + 5 + 1) + 1 ≤ h ^ 113 := by
        have hm6 : mInd + 6 ≤ h ^ 16 :=
          hpow_sum2 hmInd_le (le_trans (show 6 ≤ h ^ 1 by simp; omega) (hpow_mono (by decide)))
        have hb : (mInd + 6) * mB + 5 + 1 ≤ h ^ 112 := by
          have hb1 : (mInd + 6) * mB ≤ h ^ 53 := hpow_mul hm6 hmB_le
          have hb2 : 5 ≤ h ^ 53 := le_trans (show 5 ≤ h ^ 1 by simp; omega) (hpow_mono (by decide))
          exact le_trans (hpow_sum2 (hpow_sum2 hb1 hb2) (h1_h 54)) (hpow_mono (by decide))
        exact hpow_sum2 (Nat.max_le.mpr ⟨hP1P, hb⟩) (h1_h 112)
      have hLW := hpow_mul hL1 hW1
      rw [show 346 + 113 = 459 from rfl] at hLW
      exact le_trans hcnf_sz hLW
    have hvars_le : segNumVars V mB ≤ h ^ 112 := by
      dsimp only [segNumVars]; rw [← Nat.pow_two]; exact hP2
    have hsum1 : δ2.size + cnfSize (sep1PebIndPermCNF h (by omega)) + segNumVars V mB + 2 ≤
        4 * h ^ 459 := by
      have ha : δ2.size ≤ h ^ 459 := le_trans hδ2_le (hpow_mono (by decide))
      have hb : segNumVars V mB ≤ h ^ 459 := le_trans hvars_le (hpow_mono (by decide))
      have hc : 2 ≤ h ^ 459 := le_trans (show 2 ≤ h ^ 1 by simp; omega) (hpow_mono (by decide))
      omega
    have hfin := hpow_mul (show 4 ≤ h ^ 1 by simp; omega) (Nat.le_refl (h ^ 459))
    rw [show 1 + 459 = 460 from rfl] at hfin
    exact le_trans hsum1 hfin
  -- Now derive contradiction from `hsim` and `pebIndCNF_treeOBDD_subexp_lb`.
  obtain ⟨E, hpoly⟩ := hpoly_all
  obtain ⟨Q₀, _, hQ⟩ :=
    PNP.KrajicekResKWPHPExpanderCore.kr_exists_poly_le_two_pow_forall
      (4 * (ceilLog2 (c + 1) + k * E + 20) ^ 2 + 20) 2
  let h := 2 ^ (Q₀ + 7)
  have hh128 : 128 ≤ h := by
    have : 2 ^ 7 ≤ 2 ^ (Q₀ + 7) := Nat.pow_le_pow_right (by decide) (by omega)
    dsimp only [h]; omega
  have hh4 : 4 ≤ h := by omega
  obtain ⟨δ, hδ_ub⟩ := hpoly h hh128
  obtain ⟨Pany, hP_sz⟩ := hsim δ
  let N := tri h
  let mInd := (128 * N) ^ 5
  let V := 2 * N * mInd
  have hV1 : 1 ≤ V := by
    have := tri_pos (show 1 ≤ h by omega)
    have := Nat.pow_pos (n := 5) (show 0 < 128 * tri h by omega)
    exact Nat.mul_pos (by omega) this
  obtain ⟨Peq, hPeq_sz⟩ := segerlind_reordering_lemma14_treeOBDD hV1 (Nat.le_refl (4 * V ^ 2))
    (pebIndCNF h mInd (by omega)) (Equiv.refl _) Pany.order Pany.proof
  have hlb := pebIndCNF_treeOBDD_subexp_lb h hh4 Peq
  have hP_le : Peq.size ≤ c * (h ^ E) ^ k := by
    rw [hPeq_sz]
    exact le_trans hP_sz (Nat.mul_le_mul_left c (Nat.pow_le_pow_left hδ_ub k))
  have hP_pow : Peq.size ≤ 2 ^ (ceilLog2 (c + 1) + k * E * (Q₀ + 7)) := by
    have hc1 : c ≤ 2 ^ ceilLog2 (c + 1) := le_trans (Nat.le_succ c) (le_two_pow_ceilLog2 (c + 1) (by omega))
    have hpow_h : (h ^ E) ^ k = 2 ^ (k * E * (Q₀ + 7)) := by
      dsimp only [h]
      rw [← Nat.pow_mul, ← Nat.pow_mul]; congr 1; ring
    calc Peq.size ≤ c * (h ^ E) ^ k := hP_le
      _ ≤ 2 ^ ceilLog2 (c + 1) * 2 ^ (k * E * (Q₀ + 7)) := by rw [hpow_h]; exact Nat.mul_le_mul_right _ hc1
      _ = 2 ^ (ceilLog2 (c + 1) + k * E * (Q₀ + 7)) := (Nat.pow_add 2 _ _).symm
  have hcl_P : ceilLog2 Peq.size ≤ ceilLog2 (c + 1) + k * E * (Q₀ + 7) := by
    calc ceilLog2 Peq.size ≤ ceilLog2 (2 ^ (ceilLog2 (c + 1) + k * E * (Q₀ + 7))) :=
          ceilLog2_mono _ _ hP_pow
      _ = ceilLog2 (c + 1) + k * E * (Q₀ + 7) := ceilLog2_two_pow _
  let B := ceilLog2 (c + 1) + k * E + 20
  have hcl_le_B : ceilLog2 Peq.size + 12 ≤ B * (Q₀ + 7) := by
    have hq1 : 1 ≤ Q₀ + 7 := by omega
    dsimp only [B]; nlinarith
  have hquad : (4 * ceilLog2 Peq.size + 12) * (ceilLog2 Peq.size + 1) ≤ (4 * B ^ 2 + 20) * (Q₀ + 7) ^ 2 := by
    have h1 : 4 * ceilLog2 Peq.size + 12 ≤ 4 * (B * (Q₀ + 7)) := by omega
    have h2 : ceilLog2 Peq.size + 1 ≤ B * (Q₀ + 7) := by omega
    calc (4 * ceilLog2 Peq.size + 12) * (ceilLog2 Peq.size + 1)
        ≤ (4 * (B * (Q₀ + 7))) * (B * (Q₀ + 7)) := Nat.mul_le_mul h1 h2
      _ = 4 * B ^ 2 * (Q₀ + 7) ^ 2 := by ring
      _ ≤ (4 * B ^ 2 + 20) * (Q₀ + 7) ^ 2 := Nat.mul_le_mul_right _ (by omega)
  have hstrict := hQ (Q₀ + 7) (by omega)
  have hlt_h : (4 * B ^ 2 + 20) * (Q₀ + 7) ^ 2 + 1 < 2 ^ (Q₀ + 7) := by
    let X := (4 * B ^ 2 + 20) * (Q₀ + 7) ^ 2
    have hX1 : 1 ≤ X := Nat.mul_pos (by omega) (Nat.pow_pos (by omega))
    have hXle : X + 1 < (800 * X) ^ 2 := by nlinarith
    have hpow2 : 2 ^ (Q₀ + 7 - 1) ≤ 2 ^ (Q₀ + 7) := Nat.pow_le_pow_right (by decide) (by omega)
    have hstr' : (800 * X) ^ 2 ≤ 2 ^ (Q₀ + 7 - 1) := by
      simpa [X, B, Nat.mul_assoc] using hstrict
    omega
  dsimp only [h] at hlb
  omega

/-! ## Section 3: Segerlind §6 `ColGen_d`, Theorem 21, Lemma 18, & Corollary 23 -/

/-- Universe size `U(d) = tri d + 2` for Segerlind's `ColGen_d` family (Def 6.3). -/
def colGenU (d : Nat) : Nat := tri d + 2

/-- Total Boolean variables of `ColGen_d`: `q_{v,a}`, `p_{a,b,c}`, and `r_a`. -/
def colGenVars (d : Nat) : Nat :=
  tri d * colGenU d + colGenU d * colGenU d * colGenU d + colGenU d

/-- Variable `q_{v, a}` (`v : Fin (tri d)`, `a : Fin (colGenU d)`). -/
def cgQVar (d : Nat) (v : Fin (tri d)) (a : Fin (colGenU d)) : Fin (colGenVars d) :=
  ⟨v.val * colGenU d + a.val, by
    have h1 : v.val * colGenU d + a.val < (v.val + 1) * colGenU d := by rw [Nat.add_mul, Nat.one_mul]; omega
    have h2 : (v.val + 1) * colGenU d ≤ tri d * colGenU d := Nat.mul_le_mul_right _ v.isLt
    dsimp only [colGenVars]; omega⟩

/-- Variable `p_{a, b, c}` (`a, b, c : Fin (colGenU d)`). -/
def cgPVar (d : Nat) (a b c : Fin (colGenU d)) : Fin (colGenVars d) :=
  let U := colGenU d
  ⟨tri d * U + (a.val * U * U + b.val * U + c.val), by
    have h1 : b.val * U + c.val < (b.val + 1) * U := by rw [Nat.add_mul, Nat.one_mul]; omega
    have h2 : (b.val + 1) * U ≤ U * U := Nat.mul_le_mul_right U b.isLt
    have h3 : a.val * U * U + (b.val * U + c.val) < (a.val + 1) * (U * U) := by
      have : a.val * U * U = a.val * (U * U) := Nat.mul_assoc _ _ _
      rw [this, Nat.add_mul, Nat.one_mul]; omega
    have h4 : (a.val + 1) * (U * U) ≤ U * (U * U) := Nat.mul_le_mul_right _ a.isLt
    have h5 : U * (U * U) = U * U * U := (Nat.mul_assoc U U U).symm
    have h6 : a.val * U * U + b.val * U + c.val = a.val * U * U + (b.val * U + c.val) := Nat.add_assoc _ _ _
    rw [h6]; dsimp only [colGenVars]; dsimp only [U] at h1 h2 h3 h4 h5 ⊢; omega⟩

/-- Variable `r_a` (`a : Fin (colGenU d)`). -/
def cgRVar (d : Nat) (a : Fin (colGenU d)) : Fin (colGenVars d) :=
  let U := colGenU d
  ⟨tri d * U + U * U * U + a.val, by have := a.isLt; dsimp only [colGenVars, U]; omega⟩

/-- Distinguished generator base element `u₀ = 0` in `Fin (colGenU d)`. -/
def cgU0 (d : Nat) : Fin (colGenU d) := ⟨0, by dsimp [colGenU]; omega⟩

/-- Distinguished target element `uTarget = tri d + 1` in `Fin (colGenU d)`. -/
def cgUTarget (d : Nat) : Fin (colGenU d) := ⟨tri d + 1, by dsimp [colGenU]; omega⟩

/-- Clause (1) of `ColGen_d`: totality `⋁_{a} q_{v, a}` for vertex `v : Fin (tri d)`. -/
def cgClause1 (d : Nat) (v : Fin (tri d)) : Clause (colGenVars d) :=
  (List.finRange (colGenU d)).map fun a => ⟨cgQVar d v a, true⟩

/-- Clause (2) of `ColGen_d`: bottom-row seed `¬q_{(d-1, j), a} ∨ p_{u₀, u₀, a}`. -/
def cgClause2 (d : Nat) (hd : 1 ≤ d) (j : Fin d) (a : Fin (colGenU d)) : Clause (colGenVars d) :=
  [⟨cgQVar d (pyrIdx d (d - 1) j.val (by omega) (by omega)) a, false⟩,
   ⟨cgPVar d (cgU0 d) (cgU0 d) a, true⟩]

/-- Clause (3) of `ColGen_d`: root generation `¬q_{(0, 0), a} ∨ p_{a, a, uTarget}`. -/
def cgClause3 (d : Nat) (hd : 1 ≤ d) (a : Fin (colGenU d)) : Clause (colGenVars d) :=
  [⟨cgQVar d (pyrIdx d 0 0 hd (Nat.le_refl 0)) a, false⟩,
   ⟨cgPVar d a a (cgUTarget d), true⟩]

/-- Clause (4) of `ColGen_d`: pyramid step `¬q_{(i+1,j),a} ∨ ¬q_{(i+1,j+1),b} ∨ ¬q_{(i,j),c} ∨ p_{a,b,c}`. -/
def cgClause4 (d i j : Nat) (hi : i + 1 < d) (hj : j ≤ i) (a b c : Fin (colGenU d)) :
    Clause (colGenVars d) :=
  [⟨cgQVar d (pyrIdx d (i + 1) j hi (by omega)) a, false⟩,
   ⟨cgQVar d (pyrIdx d (i + 1) (j + 1) hi (by omega)) b, false⟩,
   ⟨cgQVar d (pyrIdx d i j (by omega) hj) c, false⟩,
   ⟨cgPVar d a b c, true⟩]

/-- Clause (5) of `ColGen_d`: `¬p_{u₀, u₀, a} ∨ ¬r_a`. -/
def cgClause5 (d : Nat) (a : Fin (colGenU d)) : Clause (colGenVars d) :=
  [⟨cgPVar d (cgU0 d) (cgU0 d) a, false⟩, ⟨cgRVar d a, false⟩]

/-- Clause (6) of `ColGen_d`: `¬p_{a, a, uTarget} ∨ r_a`. -/
def cgClause6 (d : Nat) (a : Fin (colGenU d)) : Clause (colGenVars d) :=
  [⟨cgPVar d a a (cgUTarget d), false⟩, ⟨cgRVar d a, true⟩]

/-- Clause (7) of `ColGen_d`: `r_a ∨ r_b ∨ ¬p_{a, b, c} ∨ ¬r_c`. -/
def cgClause7 (d : Nat) (a b c : Fin (colGenU d)) : Clause (colGenVars d) :=
  [⟨cgRVar d a, true⟩, ⟨cgRVar d b, true⟩, ⟨cgPVar d a b c, false⟩, ⟨cgRVar d c, false⟩]

/-- Generator half `Gen_d(p, q)` (clauses (1)–(4) of Segerlind Def 6.3). -/
def genCNF (d : Nat) (hd : 1 ≤ d) : CNF (colGenVars d) :=
  ((List.finRange (tri d)).map (cgClause1 d)) ++
  ((List.finRange d).flatMap fun j => (List.finRange (colGenU d)).map (cgClause2 d hd j)) ++
  ((List.finRange (colGenU d)).map (cgClause3 d hd)) ++
  ((List.finRange (d - 1)).flatMap fun i =>
    (List.finRange (i.val + 1)).flatMap fun j =>
      (List.finRange (colGenU d)).flatMap fun a =>
        (List.finRange (colGenU d)).flatMap fun b =>
          (List.finRange (colGenU d)).map fun c => cgClause4 d i.val j.val (by omega) (by omega) a b c)

/-- Coloring half `Col_d(p, r)` (clauses (5)–(7) of Segerlind Def 6.3). -/
def colCNF (d : Nat) : CNF (colGenVars d) :=
  ((List.finRange (colGenU d)).map (cgClause5 d)) ++
  ((List.finRange (colGenU d)).map (cgClause6 d)) ++
  ((List.finRange (colGenU d)).flatMap fun a =>
    (List.finRange (colGenU d)).flatMap fun b =>
      (List.finRange (colGenU d)).map fun c => cgClause7 d a b c)

/-- Segerlind's `ColGen_d(p, q, r) := Gen_d(p, q) ∪ Col_d(p, r)` (Definition 6.3). -/
def colGenCNF (d : Nat) (hd : 1 ≤ d) : CNF (colGenVars d) :=
  genCNF d hd ++ colCNF d

/-- **Segerlind Lemma 17 (Negative Width of `ColGen_d`):**
Every clause of `colGenCNF d hd` has negative width at most `3`. -/
theorem colGenCNF_negWidth_le_three (d : Nat) (hd : 1 ≤ d) :
    ∀ cl ∈ colGenCNF d hd, clauseNegWidth cl ≤ 3 := by
  intro cl hcl
  rcases List.mem_append.mp hcl with hgen | hcol
  · dsimp only [genCNF] at hgen
    rcases List.mem_append.mp hgen with h123 | h4
    · rcases List.mem_append.mp h123 with h12 | h3
      · rcases List.mem_append.mp h12 with h1 | h2
        · obtain ⟨v, _, rfl⟩ := List.mem_map.mp h1
          exact clauseNegWidth_all_pos _ fun lt hlt => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hlt; rfl
        · obtain ⟨j, _, hj⟩ := List.mem_flatMap.mp h2
          obtain ⟨a, _, rfl⟩ := List.mem_map.mp hj
          exact le_trans (clauseNegWidth_le_length _) (by simp [cgClause2])
      · obtain ⟨a, _, rfl⟩ := List.mem_map.mp h3
        exact le_trans (clauseNegWidth_le_length _) (by simp [cgClause3])
    · obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp h4
      obtain ⟨j, _, hj⟩ := List.mem_flatMap.mp hi
      obtain ⟨a, _, ha⟩ := List.mem_flatMap.mp hj
      obtain ⟨b, _, hb⟩ := List.mem_flatMap.mp ha
      obtain ⟨c, _, rfl⟩ := List.mem_map.mp hb
      have h := clauseNegWidth_le_of_count (cgClause4 d i.val j.val (by omega) (by omega) a b c)
      dsimp only [cgClause4] at h; simp at h; exact h
  · dsimp only [colCNF] at hcol
    rcases List.mem_append.mp hcol with h56 | h7
    · rcases List.mem_append.mp h56 with h5 | h6
      · obtain ⟨a, _, rfl⟩ := List.mem_map.mp h5
        exact le_trans (clauseNegWidth_le_length _) (by simp [cgClause5])
      · obtain ⟨a, _, rfl⟩ := List.mem_map.mp h6
        exact le_trans (clauseNegWidth_le_length _) (by simp [cgClause6])
    · obtain ⟨a, _, ha⟩ := List.mem_flatMap.mp h7
      obtain ⟨b, _, hb⟩ := List.mem_flatMap.mp ha
      obtain ⟨c, _, rfl⟩ := List.mem_map.mp hb
      have h := clauseNegWidth_le_of_count (cgClause7 d a b c)
      dsimp only [cgClause7] at h; simp at h; exact le_trans h (by decide)

private theorem cgClause1_mem {d : Nat} (hd : 1 ≤ d) (v : Fin (tri d)) :
    cgClause1 d v ∈ colGenCNF d hd := by
  apply List.mem_append_left; dsimp only [genCNF]
  apply List.mem_append_left; apply List.mem_append_left; apply List.mem_append_left
  exact List.mem_map.mpr ⟨v, List.mem_finRange v, rfl⟩

private theorem cgClause2_mem {d : Nat} (hd : 1 ≤ d) (j : Fin d) (a : Fin (colGenU d)) :
    cgClause2 d hd j a ∈ colGenCNF d hd := by
  apply List.mem_append_left; dsimp only [genCNF]
  apply List.mem_append_left; apply List.mem_append_left; apply List.mem_append_right
  exact List.mem_flatMap.mpr ⟨j, List.mem_finRange j, List.mem_map.mpr ⟨a, List.mem_finRange a, rfl⟩⟩

private theorem cgClause3_mem {d : Nat} (hd : 1 ≤ d) (a : Fin (colGenU d)) :
    cgClause3 d hd a ∈ colGenCNF d hd := by
  apply List.mem_append_left; dsimp only [genCNF]
  apply List.mem_append_left; apply List.mem_append_right
  exact List.mem_map.mpr ⟨a, List.mem_finRange a, rfl⟩

private theorem cgClause4_mem {d i j : Nat} (hd : 1 ≤ d) (hi : i + 1 < d) (hj : j ≤ i)
    (a b c : Fin (colGenU d)) :
    cgClause4 d i j hi hj a b c ∈ colGenCNF d hd := by
  apply List.mem_append_left; dsimp only [genCNF]
  apply List.mem_append_right
  refine List.mem_flatMap.mpr ⟨⟨i, by omega⟩, List.mem_finRange _,
    List.mem_flatMap.mpr ⟨⟨j, by dsimp only; omega⟩, List.mem_finRange _,
      List.mem_flatMap.mpr ⟨a, List.mem_finRange a,
        List.mem_flatMap.mpr ⟨b, List.mem_finRange b,
          List.mem_map.mpr ⟨c, List.mem_finRange c, rfl⟩⟩⟩⟩⟩

private theorem cgClause5_mem {d : Nat} (hd : 1 ≤ d) (a : Fin (colGenU d)) :
    cgClause5 d a ∈ colGenCNF d hd := by
  apply List.mem_append_right; dsimp only [colCNF]
  apply List.mem_append_left; apply List.mem_append_left
  exact List.mem_map.mpr ⟨a, List.mem_finRange a, rfl⟩

private theorem cgClause6_mem {d : Nat} (hd : 1 ≤ d) (a : Fin (colGenU d)) :
    cgClause6 d a ∈ colGenCNF d hd := by
  apply List.mem_append_right; dsimp only [colCNF]
  apply List.mem_append_left; apply List.mem_append_right
  exact List.mem_map.mpr ⟨a, List.mem_finRange a, rfl⟩

private theorem cgClause7_mem {d : Nat} (hd : 1 ≤ d) (a b c : Fin (colGenU d)) :
    cgClause7 d a b c ∈ colGenCNF d hd := by
  apply List.mem_append_right; dsimp only [colCNF]
  apply List.mem_append_right
  exact List.mem_flatMap.mpr ⟨a, List.mem_finRange a,
    List.mem_flatMap.mpr ⟨b, List.mem_finRange b, List.mem_map.mpr ⟨c, List.mem_finRange c, rfl⟩⟩⟩

/-- **Segerlind Theorem 21 (Appendix B — Neg-Width-4 Polynomial `DAGRes` of `ColGen_d`):**
For every `d ≥ 1`, `colGenCNF d hd` has a `DAGResProof` of polynomial size
`≤ 20 * (tri d + 1) * (colGenU d) ^ 3` with `DAGNegWidthLe 4`. -/
theorem segerlind_thm21_colGen_dagRes_negWidth4 (d : Nat) (hd : 1 ≤ d) :
    ∃ δ : DAGResProof (colGenCNF d hd),
      DAGNegWidthLe 4 δ ∧ δ.size ≤ 20 * (tri d + 1) * (colGenU d) ^ 3 := by
  let U := colGenU d
  have hU1 : 1 ≤ U := by dsimp only [U, colGenU]; omega
  let tgt (v : Fin (tri d)) (a : Fin U) : Clause (colGenVars d) :=
    [⟨cgQVar d v a, false⟩, ⟨cgRVar d a, false⟩]
  -- Bottom row: resolve (2) `[¬q_{v,a}, p_{u0,u0,a}]` with (5) `[¬p_{u0,u0,a}, ¬r_a]` -> `tgt v a`.
  have hbot : ∀ (js : List (Fin d)) (b : DAGWBuilder (colGenCNF d hd) 4),
      ∃ (b' : DAGWBuilder (colGenCNF d hd) 4) (ext : List (DAGResStep (colGenVars d)))
        (f : Fin d → Fin U → Nat),
        b'.steps = b.steps ++ ext ∧ ext.length ≤ js.length * (3 * U) ∧
        ∀ j ∈ js, ∀ a : Fin U,
          b'.clauses[f j a]? = some (tgt (pyrIdx d (d - 1) j.val (by omega) (by omega)) a) := by
    intro js
    induction js with
    | nil =>
        intro b
        exact ⟨b, [], fun _ _ => 0, (List.append_nil _).symm, Nat.zero_le _, fun _ h => by cases h⟩
    | cons j js ih =>
        intro b
        have hcol : ∀ (as : List (Fin U)) (b0 : DAGWBuilder (colGenCNF d hd) 4),
            ∃ (b1 : DAGWBuilder (colGenCNF d hd) 4) (ext : List (DAGResStep (colGenVars d)))
              (fa : Fin U → Nat),
              b1.steps = b0.steps ++ ext ∧ ext.length = 3 * as.length ∧
              ∀ a ∈ as, b1.clauses[fa a]? =
                some (tgt (pyrIdx d (d - 1) j.val (by omega) (by omega)) a) := by
          intro as
          induction as with
          | nil =>
              intro b0; exact ⟨b0, [], fun _ => 0, (List.append_nil _).symm, rfl, fun _ h => by cases h⟩
          | cons a as iha =>
              intro b0
              let st2 : DAGResStep (colGenVars d) := .axiomClause (cgClause2 d hd j a)
              let p2 := b0.push st2 (decide_eq_true (cgClause2_mem hd j a))
                (le_trans (clauseNegWidth_le_length _) (by simp [st2, DAGResStep.clause, cgClause2]))
              let st5 : DAGResStep (colGenVars d) := .axiomClause (cgClause5 d a)
              let p5 := p2.1.1.push st5 (decide_eq_true (cgClause5_mem hd a))
                (le_trans (clauseNegWidth_le_length _) (by simp [st5, DAGResStep.clause, cgClause5]))
              let stR : DAGResStep (colGenVars d) :=
                .resolve (cgPVar d (cgU0 d) (cgU0 d) a) p2.1.2 p5.1.2
                  (tgt (pyrIdx d (d - 1) j.val (by omega) (by omega)) a)
              have hvR : stR.isValid (colGenCNF d hd) p5.1.1.clauses = true := by
                dsimp only [stR, DAGResStep.isValid]
                rw [p5.2.2.2.1 _ _ p2.2.2.2.2, p5.2.2.2.2]
                simp only [st2, st5, DAGResStep.clause, cgClause2, cgClause5, tgt, Bool.and_eq_true,
                  decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true]
                refine ⟨⟨⟨by simp, by simp⟩, fun lt hlt => ?_⟩, fun lt hlt => ?_⟩
                · rcases List.mem_cons.mp hlt with rfl | h1
                  · exact Or.inr (by simp)
                  · obtain rfl := List.mem_singleton.mp h1; exact Or.inl rfl
                · rcases List.mem_cons.mp hlt with rfl | h1
                  · exact Or.inl rfl
                  · obtain rfl := List.mem_singleton.mp h1; exact Or.inr (by simp)
              let pR := p5.1.1.push stR hvR
                (le_trans (clauseNegWidth_le_length _) (by simp [stR, DAGResStep.clause, tgt]))
              obtain ⟨b2, ext2, fa2, hst2, hl2, hfa2⟩ := iha pR.1.1
              refine ⟨b2, st2 :: st5 :: stR :: ext2, fun x => if x = a then pR.1.2 else fa2 x,
                by rw [hst2, pR.2.1, p5.2.1, p2.2.1]; simp [List.append_assoc],
                by simp only [List.length_cons]; omega, fun x hx => ?_⟩
              by_cases hxa : x = a
              · subst hxa; simp only [↓reduceIte]; exact DAGWBuilder.get_mono hst2 pR.2.2.2.2
              · simp only [hxa, ↓reduceIte]; exact hfa2 x ((List.mem_cons.mp hx).resolve_left hxa)
        obtain ⟨b1, ext1, fa, hst1, hl1, hfa⟩ := hcol (List.finRange U) b
        obtain ⟨b2, ext2, f2, hst2, hl2, hf2⟩ := ih b1
        refine ⟨b2, ext1 ++ ext2, fun j' a => if j' = j then fa a else f2 j' a,
          by rw [hst2, hst1, List.append_assoc], ?_, fun j' hj' a => ?_⟩
        · rw [List.length_append, hl1, List.length_finRange, List.length_cons, Nat.add_mul, Nat.one_mul]
          omega
        · by_cases hjj : j' = j
          · subst hjj; simp only [↓reduceIte]; exact DAGWBuilder.get_mono hst2 (hfa a (List.mem_finRange a))
          · simp only [hjj, ↓reduceIte]; exact hf2 j' ((List.mem_cons.mp hj').resolve_left hjj) a
  -- Internal vertex derivation: from `fU`, `fW` derive `tgt p c` for all `c : Fin U`.
  let vBud := U * (U * (5 * U + 4) + U + 2)
  have hvStep : ∀ (i j : Nat) (hi : i + 1 < d) (hj : j ≤ i)
      (b : DAGWBuilder (colGenCNF d hd) 4) (fU fW : Fin U → Nat),
      let u := pyrIdx d (i + 1) j hi (by omega)
      let w := pyrIdx d (i + 1) (j + 1) hi (by omega)
      let p := pyrIdx d i j (by omega) hj
      (∀ a, b.clauses[fU a]? = some (tgt u a)) →
      (∀ a, b.clauses[fW a]? = some (tgt w a)) →
      ∃ (b' : DAGWBuilder (colGenCNF d hd) 4) (ext : List (DAGResStep (colGenVars d))) (fP : Fin U → Nat),
        b'.steps = b.steps ++ ext ∧ ext.length ≤ vBud ∧
        ∀ c : Fin U, b'.clauses[fP c]? = some (tgt p c) := by
    intro i j hi hj b fU fW u w p hfU hfW
    have hcs : ∀ (cs : List (Fin U)) (cur : DAGWBuilder (colGenCNF d hd) 4),
        (∀ a, cur.clauses[fU a]? = some (tgt u a)) →
        (∀ a, cur.clauses[fW a]? = some (tgt w a)) →
        ∃ (fin : DAGWBuilder (colGenCNF d hd) 4) (ext : List (DAGResStep (colGenVars d))) (fP : Fin U → Nat),
          fin.steps = cur.steps ++ ext ∧ ext.length ≤ cs.length * (U * (5 * U + 4) + U + 2) ∧
          ∀ c ∈ cs, fin.clauses[fP c]? = some (tgt p c) := by
      intro cs
      induction cs with
      | nil =>
          intro cur _ _
          exact ⟨cur, [], fun _ => 0, (List.append_nil _).symm, Nat.zero_le _, fun _ h => by cases h⟩
      | cons c cs ihc =>
          intro cur hcU hcW
          -- For each `a : Fin U`, derive `⟨q_{u,a}, false⟩ :: tgt p c`.
          have has : ∀ (as : List (Fin U)) (c0 : DAGWBuilder (colGenCNF d hd) 4),
              (∀ a, c0.clauses[fU a]? = some (tgt u a)) →
              (∀ a, c0.clauses[fW a]? = some (tgt w a)) →
              ∃ (c1 : DAGWBuilder (colGenCNF d hd) 4) (extA : List (DAGResStep (colGenVars d)))
                (fA : Fin U → Nat),
                c1.steps = c0.steps ++ extA ∧ extA.length ≤ as.length * (5 * U + 4) ∧
                ∀ a ∈ as, c1.clauses[fA a]? = some (⟨cgQVar d u a, false⟩ :: tgt p c) := by
            intro as
            induction as with
            | nil =>
                intro c0 _ _
                exact ⟨c0, [], fun _ => 0, (List.append_nil _).symm, Nat.zero_le _, fun _ h => by cases h⟩
            | cons a as iha =>
                intro c0 hc0U hc0W
                let tailA : Clause (colGenVars d) :=
                  [⟨cgQVar d u a, false⟩, ⟨cgQVar d p c, false⟩, ⟨cgRVar d a, true⟩, ⟨cgRVar d c, false⟩]
                have hbs : ∀ (bs : List (Fin U)) (d0 : DAGWBuilder (colGenCNF d hd) 4),
                    (∀ k, d0.clauses[fW k]? = some (tgt w k)) →
                    ∃ (d1 : DAGWBuilder (colGenCNF d hd) 4) (extB : List (DAGResStep (colGenVars d)))
                      (fB : Fin U → Nat),
                      d1.steps = d0.steps ++ extB ∧ extB.length = 4 * bs.length ∧
                      ∀ k ∈ bs, d1.clauses[fB k]? = some (⟨cgQVar d w k, false⟩ :: tailA) := by
                  intro bs
                  induction bs with
                  | nil =>
                      intro d0 _
                      exact ⟨d0, [], fun _ => 0, (List.append_nil _).symm, rfl, fun _ h => by cases h⟩
                  | cons k ks ihb =>
                      intro d0 hd0W
                      let st4 : DAGResStep (colGenVars d) := .axiomClause (cgClause4 d i j hi hj a k c)
                      let p4 := d0.push st4 (decide_eq_true (cgClause4_mem hd hi hj a k c))
                        (le_trans (clauseNegWidth_le_length _) (by simp [st4, DAGResStep.clause, cgClause4]))
                      let st7 : DAGResStep (colGenVars d) := .axiomClause (cgClause7 d a k c)
                      let p7 := p4.1.1.push st7 (decide_eq_true (cgClause7_mem hd a k c))
                        (le_trans (clauseNegWidth_le_length _) (by simp [st7, DAGResStep.clause, cgClause7]))
                      let midC : Clause (colGenVars d) :=
                        [⟨cgQVar d u a, false⟩, ⟨cgQVar d w k, false⟩, ⟨cgQVar d p c, false⟩,
                         ⟨cgRVar d a, true⟩, ⟨cgRVar d k, true⟩, ⟨cgRVar d c, false⟩]
                      let stP : DAGResStep (colGenVars d) := .resolve (cgPVar d a k c) p4.1.2 p7.1.2 midC
                      have hvP : stP.isValid (colGenCNF d hd) p7.1.1.clauses = true := by
                        dsimp only [stP, DAGResStep.isValid]
                        rw [p7.2.2.2.1 _ _ p4.2.2.2.2, p7.2.2.2.2]
                        simp only [st4, st7, DAGResStep.clause, cgClause4, cgClause7, midC, u, w, p,
                          Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true]
                        refine ⟨⟨⟨by simp, by simp⟩, fun lt hlt => ?_⟩, fun lt hlt => ?_⟩
                        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hlt
                          rcases hlt with rfl | rfl | rfl | rfl <;> simp
                        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hlt
                          rcases hlt with rfl | rfl | rfl | rfl <;> simp
                      have hnwP : clauseNegWidth stP.clause ≤ 4 := by
                        have h := clauseNegWidth_le_of_count midC
                        dsimp only [midC] at h; simp at h; exact h
                      let pP := p7.1.1.push stP hvP hnwP
                      let stRk : DAGResStep (colGenVars d) :=
                        .resolve (cgRVar d k) pP.1.2 (fW k) (⟨cgQVar d w k, false⟩ :: tailA)
                      have hvRk : stRk.isValid (colGenCNF d hd) pP.1.1.clauses = true := by
                        dsimp only [stRk, DAGResStep.isValid]
                        rw [pP.2.2.2.2, pP.2.2.2.1 _ _ (p7.2.2.2.1 _ _ (p4.2.2.2.1 _ _ (hd0W k)))]
                        simp only [stP, DAGResStep.clause, midC, tgt, tailA, Bool.and_eq_true,
                          decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true]
                        refine ⟨⟨⟨by simp, by simp⟩, fun lt hlt => ?_⟩, fun lt hlt => ?_⟩
                        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hlt
                          rcases hlt with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
                        · rcases List.mem_cons.mp hlt with rfl | h1
                          · exact Or.inr (by simp)
                          · obtain rfl := List.mem_singleton.mp h1; exact Or.inl rfl
                      have hnwRk : clauseNegWidth stRk.clause ≤ 4 := by
                        have h := clauseNegWidth_le_of_count (⟨cgQVar d w k, false⟩ :: tailA)
                        dsimp only [tailA] at h; simp at h; exact h
                      let pRk := pP.1.1.push stRk hvRk hnwRk
                      obtain ⟨d2, ext2, fB2, hst2, hl2, hfB2⟩ := ihb pRk.1.1 fun x =>
                        pRk.2.2.2.1 _ _ (pP.2.2.2.1 _ _ (p7.2.2.2.1 _ _ (p4.2.2.2.1 _ _ (hd0W x))))
                      refine ⟨d2, st4 :: st7 :: stP :: stRk :: ext2, fun x => if x = k then pRk.1.2 else fB2 x,
                        by rw [hst2, pRk.2.1, pP.2.1, p7.2.1, p4.2.1]; simp [List.append_assoc],
                        by simp only [List.length_cons]; omega, fun x hx => ?_⟩
                      by_cases hxk : x = k
                      · subst hxk; simp only [↓reduceIte]; exact DAGWBuilder.get_mono hst2 pRk.2.2.2.2
                      · simp only [hxk, ↓reduceIte]; exact hfB2 x ((List.mem_cons.mp hx).resolve_left hxk)
                obtain ⟨d1, extB, fB, hstB, hlB, hfB⟩ := hbs (List.finRange U) c0 hc0W
                let stPtrW : DAGResStep (colGenVars d) := .axiomClause (cgClause1 d w)
                let pPtrW := d1.push stPtrW (decide_eq_true (cgClause1_mem hd w))
                  (clauseNegWidth_all_pos _ fun lt hlt => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hlt; rfl)
                let stWkW : DAGResStep (colGenVars d) := .weaken pPtrW.1.2 (cgClause1 d w ++ tailA)
                have hvWkW : stWkW.isValid (colGenCNF d hd) pPtrW.1.1.clauses = true := by
                  dsimp only [stWkW, DAGResStep.isValid]; rw [pPtrW.2.2.2.2]
                  exact List.all_eq_true.mpr fun lt hlt => decide_eq_true (List.mem_append_left _ hlt)
                let pWkW := pPtrW.1.1.push stWkW hvWkW
                  (le_trans (clauseNegWidth_append_pos _ tailA fun lt hlt => by
                    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hlt; rfl) (by simp [tailA]))
                obtain ⟨d2, extRW, iTailA, hstRW, hlRW, hiTailA⟩ :=
                  dagW_resolve_pos_list (fun k : Fin U => cgQVar d w k) tailA (by simp [tailA])
                    (List.finRange U) pWkW.1.1 pWkW.1.2 fB pWkW.2.2.2.2 fun k hk =>
                    pWkW.2.2.2.1 _ _ (pPtrW.2.2.2.1 _ _ (hfB k hk))
                let stRa : DAGResStep (colGenVars d) :=
                  .resolve (cgRVar d a) iTailA (fU a) (⟨cgQVar d u a, false⟩ :: tgt p c)
                have hfU_d2 : d2.clauses[fU a]? = some (tgt u a) :=
                  DAGWBuilder.get_mono hstRW (pWkW.2.2.2.1 _ _ (pPtrW.2.2.2.1 _ _
                    (DAGWBuilder.get_mono hstB (hc0U a))))
                have hvRa : stRa.isValid (colGenCNF d hd) d2.clauses = true := by
                  dsimp only [stRa, DAGResStep.isValid]; rw [hiTailA, hfU_d2]
                  simp only [tailA, tgt, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
                    Bool.or_eq_true]
                  refine ⟨⟨⟨by simp, by simp⟩, fun lt hlt => ?_⟩, fun lt hlt => ?_⟩
                  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hlt
                    rcases hlt with rfl | rfl | rfl | rfl <;> simp
                  · rcases List.mem_cons.mp hlt with rfl | h1
                    · exact Or.inr (by simp)
                    · obtain rfl := List.mem_singleton.mp h1; exact Or.inl rfl
                let pRa := d2.push stRa hvRa
                  (le_trans (clauseNegWidth_le_length _) (by simp [stRa, DAGResStep.clause, tgt]))
                have hst_a : pRa.1.1.steps = c0.steps ++ (extB ++ [stPtrW, stWkW] ++ extRW ++ [stRa]) := by
                  rw [pRa.2.1, hstRW, pWkW.2.1, pPtrW.2.1, hstB]; simp [List.append_assoc]
                obtain ⟨cFin, extRest, fA2, hstRest, hlRest, hfA2⟩ := iha pRa.1.1
                  (fun x => DAGWBuilder.get_mono hst_a (hc0U x))
                  (fun x => DAGWBuilder.get_mono hst_a (hc0W x))
                refine ⟨cFin, (extB ++ [stPtrW, stWkW] ++ extRW ++ [stRa]) ++ extRest,
                  fun x => if x = a then pRa.1.2 else fA2 x,
                  by rw [hstRest, hst_a, List.append_assoc], ?_, fun x hx => ?_⟩
                · simp only [List.length_append, List.length_cons, List.length_nil,
                    List.length_finRange] at hlB hlRW ⊢
                  rw [Nat.add_mul, Nat.one_mul]; omega
                · by_cases hxa : x = a
                  · subst hxa; simp only [↓reduceIte]; exact DAGWBuilder.get_mono hstRest pRa.2.2.2.2
                  · simp only [hxa, ↓reduceIte]; exact hfA2 x ((List.mem_cons.mp hx).resolve_left hxa)
          obtain ⟨c1, extA, fA, hstA, hlA, hfA⟩ := has (List.finRange U) cur hcU hcW
          let stPtrU : DAGResStep (colGenVars d) := .axiomClause (cgClause1 d u)
          let pPtrU := c1.push stPtrU (decide_eq_true (cgClause1_mem hd u))
            (clauseNegWidth_all_pos _ fun lt hlt => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hlt; rfl)
          let stWkU : DAGResStep (colGenVars d) := .weaken pPtrU.1.2 (cgClause1 d u ++ tgt p c)
          have hvWkU : stWkU.isValid (colGenCNF d hd) pPtrU.1.1.clauses = true := by
            dsimp only [stWkU, DAGResStep.isValid]; rw [pPtrU.2.2.2.2]
            exact List.all_eq_true.mpr fun lt hlt => decide_eq_true (List.mem_append_left _ hlt)
          let pWkU := pPtrU.1.1.push stWkU hvWkU
            (le_trans (clauseNegWidth_append_pos _ (tgt p c) fun lt hlt => by
              obtain ⟨_, _, rfl⟩ := List.mem_map.mp hlt; rfl) (by simp [tgt]))
          obtain ⟨c2, extRU, iPc, hstRU, hlRU, hiPc⟩ :=
            dagW_resolve_pos_list (fun a : Fin U => cgQVar d u a) (tgt p c) (by simp [tgt])
              (List.finRange U) pWkU.1.1 pWkU.1.2 fA pWkU.2.2.2.2 fun a ha =>
              pWkU.2.2.2.1 _ _ (pPtrU.2.2.2.1 _ _ (hfA a ha))
          have hst_c : c2.steps = cur.steps ++ (extA ++ [stPtrU, stWkU] ++ extRU) := by
            rw [hstRU, pWkU.2.1, pPtrU.2.1, hstA]; simp [List.append_assoc]
          obtain ⟨fin, extRest, fP2, hstRest, hlRest, hfP2⟩ := ihc c2
            (fun a => DAGWBuilder.get_mono hst_c (hcU a))
            (fun a => DAGWBuilder.get_mono hst_c (hcW a))
          refine ⟨fin, (extA ++ [stPtrU, stWkU] ++ extRU) ++ extRest,
            fun x => if x = c then iPc else fP2 x,
            by rw [hstRest, hst_c, List.append_assoc], ?_, fun x hx => ?_⟩
          · simp only [List.length_append, List.length_cons, List.length_nil,
              List.length_finRange] at hlA hlRU ⊢
            rw [Nat.add_mul, Nat.one_mul]; omega
          · by_cases hxc : x = c
            · subst hxc; simp only [↓reduceIte]; exact DAGWBuilder.get_mono hstRest hiPc
            · simp only [hxc, ↓reduceIte]; exact hfP2 x ((List.mem_cons.mp hx).resolve_left hxc)
    obtain ⟨b', ext, fP, hst, hl, hfP⟩ := hcs (List.finRange U) b hfU hfW
    rw [List.length_finRange] at hl
    exact ⟨b', ext, fP, hst, hl, fun c => hfP c (List.mem_finRange c)⟩
  -- Build rows upward from `d - 1` to `0`, tracking exact vertex count `tri d - tri (d - 1 - k)`.
  have htri_succ : ∀ n : Nat, tri (n + 1) = tri n + (n + 1) := by
    intro n; dsimp only [tri]
    have hmul : (n + 1) * (n + 1 + 1) = n * (n + 1) + (n + 1) * 2 := by ring
    rw [hmul, Nat.add_mul_div_right _ _ (by decide)]
  have hup : ∀ (k : Nat), k ≤ d - 1 →
      ∃ (b : DAGWBuilder (colGenCNF d hd) 4) (fRow : Fin (d - 1 - k + 1) → Fin U → Nat),
        b.steps.length ≤ (tri d - tri (d - 1 - k)) * vBud ∧
        ∀ (c : Fin (d - 1 - k + 1)) (a : Fin U),
          b.clauses[fRow c a]? = some (tgt (pyrIdx d (d - 1 - k) c.val (by omega) (by omega)) a) := by
    intro k
    induction k with
    | zero =>
        intro _
        obtain ⟨b, ext, f, hst, hl, hf⟩ := hbot (List.finRange d) (DAGWBuilder.empty _ 4)
        have htri_diff : tri d - tri (d - 1 - 0) = d := by
          have hd1 : d = (d - 1) + 1 := by omega
          have htd : tri d = tri (d - 1) + d := by
            conv_lhs => rw [hd1]
            rw [htri_succ, ← hd1]
          simp only [Nat.sub_zero]; omega
        have h3U : 3 * U ≤ vBud := by
          dsimp only [vBud]
          have h1 : 3 ≤ U * (5 * U + 4) + U + 2 := by omega
          exact Nat.mul_le_mul_right U h1 |>.trans (by rw [Nat.mul_comm])
        refine ⟨b, fun c a => f ⟨c.val, by omega⟩ a, ?_, fun c a => ?_⟩
        · rw [htri_diff, hst, DAGWBuilder.empty, List.nil_append]
          rw [List.length_finRange] at hl
          exact le_trans hl (Nat.mul_le_mul_left d h3U)
        · exact hf ⟨c.val, by omega⟩ (List.mem_finRange _) a
    | succ k ih =>
        intro hk
        obtain ⟨b0, fPrev, hlen0, hfPrev⟩ := ih (by omega)
        let r := d - 1 - (k + 1)
        have hr_lt : r + 1 < d := by dsimp only [r]; omega
        have hr_eq : r + 1 = d - 1 - k := by dsimp only [r]; omega
        have hcols : ∀ (cs : List (Fin (r + 1))) (cur : DAGWBuilder (colGenCNF d hd) 4),
            (∀ (c : Fin (d - 1 - k + 1)) (a : Fin U),
              cur.clauses[fPrev c a]? =
                some (tgt (pyrIdx d (d - 1 - k) c.val (by omega) (by omega)) a)) →
            ∃ (fin : DAGWBuilder (colGenCNF d hd) 4) (ext : List (DAGResStep (colGenVars d)))
              (fCur : Fin (r + 1) → Fin U → Nat),
              fin.steps = cur.steps ++ ext ∧ ext.length ≤ cs.length * vBud ∧
              ∀ c ∈ cs, ∀ a : Fin U,
                fin.clauses[fCur c a]? = some (tgt (pyrIdx d r c.val (by omega) (by omega)) a) := by
          intro cs
          induction cs with
          | nil =>
              intro cur _
              exact ⟨cur, [], fun _ _ => 0, (List.append_nil _).symm, Nat.zero_le _, fun _ h => by cases h⟩
          | cons c cs ihc =>
              intro cur hcur
              have hc_le : c.val ≤ r := Nat.le_of_lt_succ c.isLt
              obtain ⟨b1, ext1, fP, hst1, hl1, hfP⟩ :=
                hvStep r c.val hr_lt hc_le cur (fPrev ⟨c.val, by omega⟩) (fPrev ⟨c.val + 1, by omega⟩)
                  (fun a => by simpa [hr_eq] using hcur ⟨c.val, by omega⟩ a)
                  (fun a => by simpa [hr_eq] using hcur ⟨c.val + 1, by omega⟩ a)
              obtain ⟨b2, ext2, fC2, hst2, hl2, hfC2⟩ := ihc b1 fun j a =>
                DAGWBuilder.get_mono hst1 (hcur j a)
              refine ⟨b2, ext1 ++ ext2, fun c' a => if c' = c then fP a else fC2 c' a,
                by rw [hst2, hst1, List.append_assoc], ?_, fun c' hc' a => ?_⟩
              · rw [List.length_append, List.length_cons, Nat.add_mul, Nat.one_mul]; omega
              · by_cases hcc : c' = c
                · subst hcc; simp only [↓reduceIte]; exact DAGWBuilder.get_mono hst2 (hfP a)
                · simp only [hcc, ↓reduceIte]; exact hfC2 c' ((List.mem_cons.mp hc').resolve_left hcc) a
        obtain ⟨bFin, extRow, fCur, hstRow, hlRow, hfCur⟩ := hcols (List.finRange (r + 1)) b0 hfPrev
        have htri_step : tri (d - 1 - k) = tri r + (r + 1) := by
          rw [← hr_eq, htri_succ]
        have htri_le : tri (d - 1 - k) ≤ tri d := by
          have hmono : ∀ a b, a ≤ b → tri a ≤ tri b := by
            intro a b hab
            induction hab with
            | refl => exact Nat.le_refl _
            | step _ ih => rw [htri_succ]; omega
          exact hmono _ _ (by omega)
        refine ⟨bFin, fCur, ?_, fun c a => hfCur c (List.mem_finRange c) a⟩
        rw [hstRow, List.length_append]
        rw [List.length_finRange] at hlRow
        have hsum : (tri d - tri (d - 1 - k)) + (r + 1) = tri d - tri r := by omega
        calc b0.steps.length + extRow.length
            ≤ (tri d - tri (d - 1 - k)) * vBud + (r + 1) * vBud := Nat.add_le_add hlen0 hlRow
          _ = ((tri d - tri (d - 1 - k)) + (r + 1)) * vBud := (Nat.add_mul _ _ _).symm
          _ = (tri d - tri r) * vBud := by rw [hsum]
  obtain ⟨bTop, fTop, hlenTop, hfTop⟩ := hup (d - 1) (Nat.le_refl _)
  let rt := pyrIdx d 0 0 hd (Nat.le_refl 0)
  have hRt : ∀ a : Fin U, bTop.clauses[fTop ⟨0, by omega⟩ a]? = some (tgt rt a) := fun a => by
    have hz : d - 1 - (d - 1) = 0 := Nat.sub_self (d - 1)
    simpa [rt, hz] using hfTop ⟨0, by omega⟩ a
  -- Root finish: resolve (3) with (6) -> `[¬q_{rt,a}, r_a]`, resolve with `tgt rt a` -> `[¬q_{rt,a}]`.
  have hrootFin : ∀ (as : List (Fin U)) (cur : DAGWBuilder (colGenCNF d hd) 4),
      (∀ a, cur.clauses[fTop ⟨0, by omega⟩ a]? = some (tgt rt a)) →
      ∃ (fin : DAGWBuilder (colGenCNF d hd) 4) (ext : List (DAGResStep (colGenVars d))) (fNeg : Fin U → Nat),
        fin.steps = cur.steps ++ ext ∧ ext.length = 4 * as.length ∧
        ∀ a ∈ as, fin.clauses[fNeg a]? = some [⟨cgQVar d rt a, false⟩] := by
    intro as
    induction as with
    | nil =>
        intro cur _; exact ⟨cur, [], fun _ => 0, (List.append_nil _).symm, rfl, fun _ h => by cases h⟩
    | cons a as iha =>
        intro cur hcur
        let st3 : DAGResStep (colGenVars d) := .axiomClause (cgClause3 d hd a)
        let p3 := cur.push st3 (decide_eq_true (cgClause3_mem hd a))
          (le_trans (clauseNegWidth_le_length _) (by simp [st3, DAGResStep.clause, cgClause3]))
        let st6 : DAGResStep (colGenVars d) := .axiomClause (cgClause6 d a)
        let p6 := p3.1.1.push st6 (decide_eq_true (cgClause6_mem hd a))
          (le_trans (clauseNegWidth_le_length _) (by simp [st6, DAGResStep.clause, cgClause6]))
        let stP : DAGResStep (colGenVars d) :=
          .resolve (cgPVar d a a (cgUTarget d)) p3.1.2 p6.1.2 [⟨cgQVar d rt a, false⟩, ⟨cgRVar d a, true⟩]
        have hvP : stP.isValid (colGenCNF d hd) p6.1.1.clauses = true := by
          dsimp only [stP, DAGResStep.isValid]
          rw [p6.2.2.2.1 _ _ p3.2.2.2.2, p6.2.2.2.2]
          simp only [st3, st6, DAGResStep.clause, cgClause3, cgClause6, rt, Bool.and_eq_true,
            decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true]
          refine ⟨⟨⟨by simp, by simp⟩, fun lt hlt => ?_⟩, fun lt hlt => ?_⟩
          · rcases List.mem_cons.mp hlt with rfl | h1
            · exact Or.inr (by simp)
            · obtain rfl := List.mem_singleton.mp h1; exact Or.inl rfl
          · rcases List.mem_cons.mp hlt with rfl | h1
            · exact Or.inl rfl
            · obtain rfl := List.mem_singleton.mp h1; exact Or.inr (by simp)
        let pP := p6.1.1.push stP hvP
          (le_trans (clauseNegWidth_le_length _) (by simp [stP, DAGResStep.clause]))
        let stR : DAGResStep (colGenVars d) :=
          .resolve (cgRVar d a) pP.1.2 (fTop ⟨0, by omega⟩ a) [⟨cgQVar d rt a, false⟩]
        have hvR : stR.isValid (colGenCNF d hd) pP.1.1.clauses = true := by
          dsimp only [stR, DAGResStep.isValid]
          rw [pP.2.2.2.2, pP.2.2.2.1 _ _ (p6.2.2.2.1 _ _ (p3.2.2.2.1 _ _ (hcur a)))]
          simp only [stP, DAGResStep.clause, tgt, Bool.and_eq_true, decide_eq_true_eq,
            List.all_eq_true, Bool.or_eq_true]
          refine ⟨⟨⟨by simp, by simp⟩, fun lt hlt => ?_⟩, fun lt hlt => ?_⟩
          · rcases List.mem_cons.mp hlt with rfl | h1
            · exact Or.inr List.mem_cons_self
            · obtain rfl := List.mem_singleton.mp h1; exact Or.inl rfl
          · rcases List.mem_cons.mp hlt with rfl | h1
            · exact Or.inr List.mem_cons_self
            · obtain rfl := List.mem_singleton.mp h1; exact Or.inl rfl
        let pR := pP.1.1.push stR hvR
          (le_trans (clauseNegWidth_le_length _) (by simp [stR, DAGResStep.clause]))
        obtain ⟨fin, ext2, fN2, hst2, hl2, hfN2⟩ := iha pR.1.1 fun x =>
          pR.2.2.2.1 _ _ (pP.2.2.2.1 _ _ (p6.2.2.2.1 _ _ (p3.2.2.2.1 _ _ (hcur x))))
        refine ⟨fin, st3 :: st6 :: stP :: stR :: ext2, fun x => if x = a then pR.1.2 else fN2 x,
          by rw [hst2, pR.2.1, pP.2.1, p6.2.1, p3.2.1]; simp [List.append_assoc],
          by simp only [List.length_cons]; omega, fun x hx => ?_⟩
        by_cases hxa : x = a
        · subst hxa; simp only [↓reduceIte]; exact DAGWBuilder.get_mono hst2 pR.2.2.2.2
        · simp only [hxa, ↓reduceIte]; exact hfN2 x ((List.mem_cons.mp hx).resolve_left hxa)
  obtain ⟨bNeg, extR, fNeg, hstR, hlR, hfNeg⟩ := hrootFin (List.finRange U) bTop hRt
  let stPtr : DAGResStep (colGenVars d) := .axiomClause (cgClause1 d rt)
  let pPtr := bNeg.push stPtr (decide_eq_true (cgClause1_mem hd rt))
    (clauseNegWidth_all_pos _ fun lt hlt => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hlt; rfl)
  obtain ⟨bFin, extPtr, iNil, hstPtr, hlPtr, hiNil⟩ :=
    dagW_resolve_pos_list (fun a : Fin U => cgQVar d rt a) [] (by simp)
      (List.finRange U) pPtr.1.1 pPtr.1.2 fNeg
      (by simpa [stPtr, DAGResStep.clause, cgClause1] using pPtr.2.2.2.2)
      fun a ha => pPtr.2.2.2.1 _ _ (hfNeg a ha)
  let stEnd : DAGResStep (colGenVars d) := .weaken iNil []
  have hvEnd : stEnd.isValid (colGenCNF d hd) bFin.clauses = true := by
    dsimp only [stEnd, DAGResStep.isValid]; rw [hiNil]; rfl
  let pEnd := bFin.push stEnd hvEnd
    (le_trans (clauseNegWidth_le_length _) (by simp [stEnd, DAGResStep.clause]))
  have hne : pEnd.1.1.steps ≠ [] := by
    rw [pEnd.2.1]; exact List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
  have hlast : (pEnd.1.1.steps.getLast hne).clause = [] := by
    rw [List.getLast_eq_getElem]
    simp only [pEnd.2.1, List.length_append, List.length_singleton, Nat.add_sub_cancel]
    rw [List.getElem_append_right (by omega)]; simp [stEnd, DAGResStep.clause]
  refine ⟨⟨pEnd.1.1.steps, pEnd.1.1.valid, hne, hlast⟩, pEnd.1.1.negW, ?_⟩
  dsimp only [DAGResProof.size]
  rw [pEnd.2.1, hstPtr, pPtr.2.1, hstR]
  simp only [List.length_append, List.length_singleton, hlR, hlPtr, List.length_finRange]
  have hvBud_le : vBud ≤ 12 * U ^ 3 := by
    dsimp only [vBud]
    have hU2 : U ≤ U ^ 2 := by rw [Nat.pow_two]; exact Nat.le_mul_self U
    have hU3 : U ^ 2 ≤ U ^ 3 := by
      calc U ^ 2 = U ^ 2 * 1 := (Nat.mul_one _).symm
        _ ≤ U ^ 2 * U := Nat.mul_le_mul_left _ hU1
        _ = U ^ 3 := by ring
    nlinarith
  have htri_sub : tri d - tri (d - 1 - (d - 1)) = tri d := by simp [tri]
  rw [htri_sub] at hlenTop
  have htop_le : bTop.steps.length ≤ 12 * tri d * U ^ 3 :=
    le_trans hlenTop (by calc tri d * vBud ≤ tri d * (12 * U ^ 3) := Nat.mul_le_mul_left _ hvBud_le
      _ = 12 * tri d * U ^ 3 := by ring)
  have hU3_ge : U ≤ U ^ 3 := by
    calc U = U ^ 1 := (Nat.pow_one _).symm
      _ ≤ U ^ 3 := Nat.pow_le_pow_right hU1 (by decide)
  nlinarith

/-- **Segerlind Lemma 18 (`Gen_d`/`Col_d` Satisfiability & Arbitrary-Order `Tree-OBDD` Pullback):**
(1) Any depth-`d` pyramidal `GEN` witness `label : Fin (tri d) → Fin (colGenU d)` for `t` yields
a satisfying assignment of `genCNF d hd` extending `t`.
(2) Any closed set `closed : Fin (colGenU d) → Bool` with `closed u₀ = true`, `closed uTarget = false`,
and closure under `t` yields a satisfying assignment of `colCNF d` extending `t`.
(3) Every arbitrary-order `TreeOBDDProof τ (permBlowupCNF (4 * N ^ 3) _ (colGenCNF d hd))` pulls
back to a `TreeOBDDProof (Equiv.refl _) (colGenCNF d hd)` of identical size. -/
theorem segerlind_lemma18_colGen_satisfiability (d : Nat) (hd : 1 ≤ d) :
    (∀ (t : Fin (colGenU d) → Fin (colGenU d) → Fin (colGenU d) → Bool)
        (label : Fin (tri d) → Fin (colGenU d)),
        (∀ j : Fin d, t (cgU0 d) (cgU0 d) (label (pyrIdx d (d - 1) j.val (by omega) (by omega))) = true) →
        (t (label (pyrIdx d 0 0 hd (Nat.le_refl 0)))
          (label (pyrIdx d 0 0 hd (Nat.le_refl 0))) (cgUTarget d) = true) →
        (∀ (i j : Nat) (hi : i + 1 < d) (hj : j ≤ i),
          t (label (pyrIdx d (i + 1) j hi (by omega)))
            (label (pyrIdx d (i + 1) (j + 1) hi (by omega)))
            (label (pyrIdx d i j (by omega) hj)) = true) →
        ∃ a : Assignment (colGenVars d),
          (∀ x y z, a (cgPVar d x y z) = t x y z) ∧ (genCNF d hd).eval a = true) ∧
    (∀ (t : Fin (colGenU d) → Fin (colGenU d) → Fin (colGenU d) → Bool)
        (closed : Fin (colGenU d) → Bool),
        (∀ a, t (cgU0 d) (cgU0 d) a = true → closed a = true) →
        (∀ a, t a a (cgUTarget d) = true → closed a = false) →
        (∀ x y z, closed x = true → closed y = true → t x y z = true → closed z = true) →
        ∃ a : Assignment (colGenVars d),
          (∀ x y z, a (cgPVar d x y z) = t x y z) ∧ (colCNF d).eval a = true) ∧
    (∀ (τ : Equiv.Perm (Fin (segNumVars (colGenVars d) (4 * (colGenVars d) ^ 3))))
        (P : TreeOBDDProof τ (permBlowupCNF (4 * (colGenVars d) ^ 3)
          (by have : 1 ≤ colGenVars d := by dsimp [colGenVars, colGenU]; omega
              have := Nat.pow_pos (n := 3) this; omega) (colGenCNF d hd))),
        ∃ P' : TreeOBDDProof (Equiv.refl _) (colGenCNF d hd), P'.size = P.size) := by
  let U := colGenU d
  have hU_pos : 1 ≤ U := by dsimp only [U, colGenU]; omega
  -- Helper assignment matching `q`, `p`, `r` directly by coordinate range.
  let mkAssign (qFn : Fin (tri d) → Fin U → Bool) (t : Fin U → Fin U → Fin U → Bool)
      (rFn : Fin U → Bool) : Assignment (colGenVars d) := fun w =>
    if h1 : w.val < tri d * U then
      qFn ⟨w.val / U, (Nat.div_lt_iff_lt_mul hU_pos).mpr h1⟩ ⟨w.val % U, Nat.mod_lt _ hU_pos⟩
    else if h2 : w.val < tri d * U + U * U * U then
      let k := w.val - tri d * U
      t ⟨k / (U * U), (Nat.div_lt_iff_lt_mul (Nat.mul_pos hU_pos hU_pos)).mpr (by
          have : U * (U * U) = U * U * U := (Nat.mul_assoc U U U).symm; omega)⟩
        ⟨(k % (U * U)) / U, (Nat.div_lt_iff_lt_mul hU_pos).mpr (Nat.mod_lt _ (Nat.mul_pos hU_pos hU_pos))⟩
        ⟨k % U, Nat.mod_lt _ hU_pos⟩
    else
      rFn ⟨w.val - (tri d * U + U * U * U), by
        have := w.isLt; dsimp only [colGenVars] at this; dsimp only [U] at h1 h2 ⊢; omega⟩
  have hmkQ : ∀ qFn t rFn v a, mkAssign qFn t rFn (cgQVar d v a) = qFn v a := by
    intro qFn t rFn v a
    have hlt : (cgQVar d v a).val < tri d * U := by
      dsimp only [cgQVar, U]
      have h1 : v.val * colGenU d + a.val < (v.val + 1) * colGenU d := by rw [Nat.add_mul, Nat.one_mul]; omega
      exact lt_of_lt_of_le h1 (Nat.mul_le_mul_right _ v.isLt)
    dsimp only [mkAssign]; simp only [hlt, ↓reduceDIte]
    have hdiv : (v.val * U + a.val) / U = v.val := by
      rw [Nat.mul_comm, Nat.mul_add_div hU_pos, Nat.div_eq_of_lt a.isLt, Nat.add_zero]
    have hmod : (v.val * U + a.val) % U = a.val := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt a.isLt]
    congr 1 <;> exact Fin.ext (by dsimp [cgQVar, U]; first | exact hdiv | exact hmod)
  have hmkP : ∀ qFn t rFn x y z, mkAssign qFn t rFn (cgPVar d x y z) = t x y z := by
    intro qFn t rFn x y z
    have h1 : ¬ (cgPVar d x y z).val < tri d * U := by dsimp [cgPVar, U]; omega
    have h2 : (cgPVar d x y z).val < tri d * U + U * U * U := by
      dsimp only [cgPVar, U]
      have ha : y.val * colGenU d + z.val < (y.val + 1) * colGenU d := by rw [Nat.add_mul, Nat.one_mul]; omega
      have hb : (y.val + 1) * colGenU d ≤ colGenU d * colGenU d := Nat.mul_le_mul_right _ y.isLt
      have hc : x.val * colGenU d * colGenU d + (y.val * colGenU d + z.val) <
          (x.val + 1) * (colGenU d * colGenU d) := by
        rw [Nat.mul_assoc, Nat.add_mul, Nat.one_mul]; omega
      have hd' : (x.val + 1) * (colGenU d * colGenU d) ≤ colGenU d * colGenU d * colGenU d := by
        rw [Nat.mul_assoc]; exact Nat.mul_le_mul_right _ x.isLt
      omega
    dsimp only [mkAssign]; simp only [h1, h2, ↓reduceDIte]
    have hk : (cgPVar d x y z).val - tri d * U = x.val * (U * U) + (y.val * U + z.val) := by
      dsimp only [cgPVar, U]; rw [Nat.add_sub_cancel_left, Nat.mul_assoc, Nat.add_assoc]
    have hyz : y.val * U + z.val < U * U := by
      have ha : y.val * U + z.val < (y.val + 1) * U := by rw [Nat.add_mul, Nat.one_mul]; omega
      exact lt_of_lt_of_le ha (Nat.mul_le_mul_right U y.isLt)
    have hdx : (x.val * (U * U) + (y.val * U + z.val)) / (U * U) = x.val := by
      rw [Nat.mul_comm, Nat.mul_add_div (Nat.mul_pos hU_pos hU_pos), Nat.div_eq_of_lt hyz, Nat.add_zero]
    have hmyz : (x.val * (U * U) + (y.val * U + z.val)) % (U * U) = y.val * U + z.val := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hyz]
    have hdy : (y.val * U + z.val) / U = y.val := by
      rw [Nat.mul_comm, Nat.mul_add_div hU_pos, Nat.div_eq_of_lt z.isLt, Nat.add_zero]
    have hmz : (x.val * (U * U) + (y.val * U + z.val)) % U = z.val := by
      have hrew : x.val * (U * U) + (y.val * U + z.val) = (x.val * U + y.val) * U + z.val := by ring
      rw [hrew, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt z.isLt]
    have hfx : (⟨((cgPVar d x y z).val - tri d * U) / (U * U),
        (Nat.div_lt_iff_lt_mul (Nat.mul_pos hU_pos hU_pos)).mpr (by
          have : U * (U * U) = U * U * U := (Nat.mul_assoc U U U).symm; omega)⟩ : Fin U) = x :=
      Fin.ext (by dsimp only; rw [hk, hdx])
    have hfy : (⟨(((cgPVar d x y z).val - tri d * U) % (U * U)) / U,
        (Nat.div_lt_iff_lt_mul hU_pos).mpr (Nat.mod_lt _ (Nat.mul_pos hU_pos hU_pos))⟩ : Fin U) = y :=
      Fin.ext (by dsimp only; rw [hk, hmyz, hdy])
    have hfz : (⟨((cgPVar d x y z).val - tri d * U) % U, Nat.mod_lt _ hU_pos⟩ : Fin U) = z :=
      Fin.ext (by dsimp only; rw [hk, hmz])
    rw [hfx, hfy, hfz]
  have hmkR : ∀ qFn t rFn a, mkAssign qFn t rFn (cgRVar d a) = rFn a := by
    intro qFn t rFn a
    have h1 : ¬ (cgRVar d a).val < tri d * U := by dsimp [cgRVar, U]; omega
    have h2 : ¬ (cgRVar d a).val < tri d * U + U * U * U := by dsimp [cgRVar, U]; omega
    dsimp only [mkAssign]; simp only [h1, h2, ↓reduceDIte]
    congr 1; exact Fin.ext (by dsimp [cgRVar, U]; omega)
  refine ⟨?_, ?_, ?_⟩
  · intro t label hbot hrt hstep
    let a := mkAssign (fun v x => decide (label v = x)) t (fun _ => false)
    refine ⟨a, fun x y z => by simpa [a, U] using hmkP (fun v x => decide (label v = x)) t (fun _ => false) x y z,
      List.all_eq_true.mpr fun cl hcl => ?_⟩
    dsimp only [genCNF] at hcl
    rcases List.mem_append.mp hcl with h123 | h4
    · rcases List.mem_append.mp h123 with h12 | h3
      · rcases List.mem_append.mp h12 with h1 | h2
        · obtain ⟨v, _, rfl⟩ := List.mem_map.mp h1
          refine List.any_eq_true.mpr ⟨⟨cgQVar d v (label v), true⟩,
            List.mem_map.mpr ⟨label v, List.mem_finRange _, rfl⟩, ?_⟩
          simp [Lit.eval, a, hmkQ]
        · obtain ⟨j, _, hj⟩ := List.mem_flatMap.mp h2
          obtain ⟨x, _, rfl⟩ := List.mem_map.mp hj
          by_cases hEq : label (pyrIdx d (d - 1) j.val (by omega) (by omega)) = x
          · refine List.any_eq_true.mpr ⟨⟨cgPVar d (cgU0 d) (cgU0 d) x, true⟩, by simp [cgClause2], ?_⟩
            simp [Lit.eval, a, hmkP, ← hEq, hbot j]
          · refine List.any_eq_true.mpr ⟨⟨cgQVar d (pyrIdx d (d - 1) j.val (by omega) (by omega)) x, false⟩,
              by simp [cgClause2], ?_⟩
            simp [Lit.eval, a, hmkQ, hEq]
      · obtain ⟨x, _, rfl⟩ := List.mem_map.mp h3
        by_cases hEq : label (pyrIdx d 0 0 hd (Nat.le_refl 0)) = x
        · refine List.any_eq_true.mpr ⟨⟨cgPVar d x x (cgUTarget d), true⟩, by simp [cgClause3], ?_⟩
          simp [Lit.eval, a, hmkP, ← hEq, hrt]
        · refine List.any_eq_true.mpr ⟨⟨cgQVar d (pyrIdx d 0 0 hd (Nat.le_refl 0)) x, false⟩,
            by simp [cgClause3], ?_⟩
          simp [Lit.eval, a, hmkQ, hEq]
    · obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp h4
      obtain ⟨j, _, hj⟩ := List.mem_flatMap.mp hi
      obtain ⟨x, _, hx⟩ := List.mem_flatMap.mp hj
      obtain ⟨y, _, hy⟩ := List.mem_flatMap.mp hx
      obtain ⟨z, _, rfl⟩ := List.mem_map.mp hy
      by_cases h1 : label (pyrIdx d (i.val + 1) j.val (by omega) (by omega)) = x
      · by_cases h2 : label (pyrIdx d (i.val + 1) (j.val + 1) (by omega) (by omega)) = y
        · by_cases h3 : label (pyrIdx d i.val j.val (by omega) (by omega)) = z
          · refine List.any_eq_true.mpr ⟨⟨cgPVar d x y z, true⟩, by simp [cgClause4], ?_⟩
            simp [Lit.eval, a, hmkP, ← h1, ← h2, ← h3, hstep i.val j.val (by omega) (by omega)]
          · refine List.any_eq_true.mpr ⟨⟨cgQVar d (pyrIdx d i.val j.val (by omega) (by omega)) z, false⟩,
              by simp [cgClause4], ?_⟩
            simp [Lit.eval, a, hmkQ, h3]
        · refine List.any_eq_true.mpr
            ⟨⟨cgQVar d (pyrIdx d (i.val + 1) (j.val + 1) (by omega) (by omega)) y, false⟩,
              by simp [cgClause4], ?_⟩
          simp [Lit.eval, a, hmkQ, h2]
      · refine List.any_eq_true.mpr
          ⟨⟨cgQVar d (pyrIdx d (i.val + 1) j.val (by omega) (by omega)) x, false⟩,
            by simp [cgClause4], ?_⟩
        simp [Lit.eval, a, hmkQ, h1]
  · intro t closed hseed hnot hcl
    let a := mkAssign (fun _ _ => false) t (fun x => !closed x)
    refine ⟨a, fun x y z => by simpa [a, U] using hmkP (fun _ _ => false) t (fun x => !closed x) x y z,
      List.all_eq_true.mpr fun cl hcl' => ?_⟩
    dsimp only [colCNF] at hcl'
    rcases List.mem_append.mp hcl' with h56 | h7
    · rcases List.mem_append.mp h56 with h5 | h6
      · obtain ⟨x, _, rfl⟩ := List.mem_map.mp h5
        cases ht : t (cgU0 d) (cgU0 d) x
        · refine List.any_eq_true.mpr ⟨⟨cgPVar d (cgU0 d) (cgU0 d) x, false⟩, by simp [cgClause5], ?_⟩
          simp [Lit.eval, a, hmkP, ht]
        · refine List.any_eq_true.mpr ⟨⟨cgRVar d x, false⟩, by simp [cgClause5], ?_⟩
          simp [Lit.eval, a, hmkR, hseed x ht]
      · obtain ⟨x, _, rfl⟩ := List.mem_map.mp h6
        cases ht : t x x (cgUTarget d)
        · refine List.any_eq_true.mpr ⟨⟨cgPVar d x x (cgUTarget d), false⟩, by simp [cgClause6], ?_⟩
          simp [Lit.eval, a, hmkP, ht]
        · refine List.any_eq_true.mpr ⟨⟨cgRVar d x, true⟩, by simp [cgClause6], ?_⟩
          simp [Lit.eval, a, hmkR, hnot x ht]
    · obtain ⟨x, _, hx⟩ := List.mem_flatMap.mp h7
      obtain ⟨y, _, hy⟩ := List.mem_flatMap.mp hx
      obtain ⟨z, _, rfl⟩ := List.mem_map.mp hy
      cases hxC : closed x
      · refine List.any_eq_true.mpr ⟨⟨cgRVar d x, true⟩, by simp [cgClause7], ?_⟩
        simp [Lit.eval, a, hmkR, hxC]
      · cases hyC : closed y
        · refine List.any_eq_true.mpr ⟨⟨cgRVar d y, true⟩, by simp [cgClause7], ?_⟩
          simp [Lit.eval, a, hmkR, hyC]
        · cases ht : t x y z
          · refine List.any_eq_true.mpr ⟨⟨cgPVar d x y z, false⟩, by simp [cgClause7], ?_⟩
            simp [Lit.eval, a, hmkP, ht]
          · refine List.any_eq_true.mpr ⟨⟨cgRVar d z, false⟩, by simp [cgClause7], ?_⟩
            simp [Lit.eval, a, hmkR, hcl x y z hxC hyC ht]
  · intro τ P
    have hN1 : 1 ≤ colGenVars d := by dsimp [colGenVars, colGenU]; omega
    have hm_ge : 4 * (colGenVars d) ^ 2 ≤ 4 * (colGenVars d) ^ 3 := by
      have : (colGenVars d) ^ 2 ≤ (colGenVars d) ^ 3 := by
        calc (colGenVars d) ^ 2 = (colGenVars d) ^ 2 * 1 := (Nat.mul_one _).symm
          _ ≤ (colGenVars d) ^ 2 * colGenVars d := Nat.mul_le_mul_left _ hN1
          _ = (colGenVars d) ^ 3 := by ring
      exact Nat.mul_le_mul_left 4 this
    exact segerlind_reordering_lemma14_treeOBDD hN1 hm_ge (colGenCNF d hd) (Equiv.refl _) τ P

/-- **Segerlind Lemma 22 / Corollary 23 (Polynomial `DAGRes` of `perm(ColGen_d^{4N³})`):**
For every `d ≥ 1`, `permBlowupCNF (4 * N ^ 3) _ (colGenCNF d hd)` has an explicit polynomial-size
`DAGResProof`. -/
theorem segerlind_cor23_permColGen_dagRes_poly (d : Nat) (hd : 1 ≤ d) :
    let N := colGenVars d
    let m := 4 * N ^ 3
    have hm : 1 ≤ m := by
      have : 1 ≤ N := by dsimp [N, colGenVars, colGenU]; omega
      have := Nat.pow_pos (n := 3) this; omega
    let p := segerlindPrime N m
    ∃ δ : DAGResProof (permBlowupCNF m hm (colGenCNF d hd)),
      δ.size ≤ (p - 1) * p * ((colGenCNF d hd).length * m ^ 4 +
        (20 * (tri d + 1) * (colGenU d) ^ 3) * (m ^ 4 * (m ^ 2 + m + 2)) + 1) + (p - 1) * p + 2 := by
  intro N m hm p
  obtain ⟨δ0, hnw0, hsz0⟩ := segerlind_thm21_colGen_dagRes_negWidth4 d hd
  have hnw_cnf : ∀ cl ∈ colGenCNF d hd, clauseNegWidth cl ≤ 4 := fun cl hcl =>
    le_trans (colGenCNF_negWidth_le_three d hd cl hcl) (by decide)
  obtain ⟨δ1, hsz1⟩ := segerlind_cor9_orify_dagRes hm hnw_cnf δ0 hnw0
  obtain ⟨δ2, hsz2⟩ := segerlind_lemma12_permBlowup_dagRes hm δ1
  refine ⟨δ2, le_trans hsz2 ?_⟩
  have h1 : δ1.size ≤ (colGenCNF d hd).length * m ^ 4 +
      (20 * (tri d + 1) * (colGenU d) ^ 3) * (m ^ 4 * (m ^ 2 + m + 2)) + 1 :=
    le_trans hsz1 (by have := Nat.mul_le_mul_right (m ^ 4 * (m ^ 2 + m + 2)) hsz0; omega)
  have h2 := Nat.mul_le_mul_left ((p - 1) * p) h1
  dsimp only [p, m, N] at h2 ⊢
  omega

end PNP.Segerlind08TreeOBDDAndColGenCore
