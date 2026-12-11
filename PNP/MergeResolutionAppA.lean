/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.MergeResolutionCore

/-!
# `[And68]` Tree-Like Merge Resolution & Outer-Cleanup Simulation (`Appendix A`, `[VLFK23-E6]`)

This module formalizes Appendix A of Vinyals, Li, Fleming, Kolokolova, and Ganesh (*SAT 2023*,
`https://doi.org/10.4230/LIPIcs.SAT.2023.27`; preprint `arXiv:2304.09422v1`,
`https://doi.org/10.48550/arXiv.2304.09422`), reconstructing Andrews' `[And68]` tree-like merge
resolution theorem inline (`0` Mathlib):

1. **Root-Merge Tree Collapse (`lemma_3_2_tree_root_merge_to_input`, `[And68, Lemma 5]` /
   `Lemma A.1`):**
   Any `ResTree` whose proper subtrees are merge-free (`childrenNoMerge`) collapses into a valid
   non-tautological `InputDeriv` deriving a subclause of the root clause with size at most
   `T.size` and axiom multiplicities bounded by `T.leaves`.
2. **Outer Semantic Cleanup (`cleanPseudoSteps` & `[VLFK23-E6]`):**
   Includes `lemmaA1_outer_cleanup_essential_witness`, an explicit 4-variable 4-clause CNF
   proving that passing through tautological intermediate clauses in the structural induction and
   performing outer semantic cleanup (`cleanPseudoSteps`) is genuinely necessary (`InputDeriv`
   alone freezes).
3. **`TreeRes → TreeMerge` Simulation (`theorem_3_3_treeRes_to_treeMerge`, `Theorem A.2`):**
   Compiles any `TreeResRefutation cnf` of size `L` into a `TreeMergeRefutation cnf`
   (`RMLRefutation` where each derived lemma is reused at most once) of size `≤ L`, yielding
   `treeMerge_p_simulates_treeRes`.
-/

set_option autoImplicit false

namespace PNP.MergeResolutionAppA

open PNP.FiniteSearch
open PNP.SATCertificate hiding Word
open PNP.PigeonholeTreeResolution hiding Word
open PNP.DAGResolutionWidthSize
open PNP.BussFregePHP (PSimulates cnfSize cnfSize_le)
open PNP.BoundedDepthFregeAndInterpolation (CNFProofSystem)
open PNP.CDCLAssertingLearningCore
open PNP.CDCLRestartsEquivDAGRes
open PNP.MergeResolutionCore

private theorem memBool_eq_true_iff {α : Type} [DecidableEq α] {x : α} {xs : List α} :
    memBool x xs = true ↔ x ∈ xs := by
  simp only [memBool, List.any_eq_true, decide_eq_true_eq]
  exact ⟨fun ⟨y, hy, heq⟩ => heq ▸ hy, fun hx => ⟨x, hx, rfl⟩⟩

private theorem getLast?_map_getD_cons {α β : Type} (f : α → β) (s₁ s₂ : α) (ss : List α)
    (a b : β) :
    ((s₁ :: s₂ :: ss).getLast?.map f).getD a =
      ((s₂ :: ss).getLast?.map f).getD b := by
  have hne : s₂ :: ss ≠ [] := List.cons_ne_nil _ _
  have h1 : (s₁ :: s₂ :: ss).getLast? = some ((s₂ :: ss).getLast hne) := by
    rw [List.getLast?_cons_cons, List.getLast?_eq_some_getLast hne]
  have h2 : (s₂ :: ss).getLast? = some ((s₂ :: ss).getLast hne) :=
    List.getLast?_eq_some_getLast hne
  rw [h1, h2]
  rfl

private theorem getLast?_map_getD_cons_any {α β : Type} (f : α → β) (x : α) (xs : List α)
    (d : β) :
    ((x :: xs).getLast?.map f).getD d = (xs.getLast?.map f).getD (f x) := by
  cases xs with
  | nil => rfl
  | cons y ys => exact getLast?_map_getD_cons f x y ys d (f x)

private theorem appA_litNeg_var {n : Nat} (l : Lit n) : (litNeg l).var = l.var := by
  cases l; rfl

/-- Binary resolution tree deriving a clause from leaf axioms in `db`. -/
inductive ResTree (n : Nat) where
  | leaf (c : Clause n)
  | node (pivot : Fin n) (left right : ResTree n) (c : Clause n)
  deriving DecidableEq, Repr

/-- Conclusion clause at the root of a `ResTree`. -/
def ResTree.clause {n : Nat} : ResTree n → Clause n
  | .leaf c => c
  | .node _ _ _ c => c

/-- Number of resolution inferences in a `ResTree`. -/
def ResTree.size {n : Nat} : ResTree n → Nat
  | .leaf _ => 0
  | .node _ L R _ => L.size + R.size + 1

/-- List of all leaf clause occurrences in a `ResTree`. -/
def ResTree.leaves {n : Nat} : ResTree n → List (Clause n)
  | .leaf c => [c]
  | .node _ L R _ => L.leaves ++ R.leaves

/-- Number of merge inferences in a `ResTree`. -/
def ResTree.mergeCount {n : Nat} : ResTree n → Nat
  | .leaf _ => 0
  | .node v L R _ =>
      L.mergeCount + R.mergeCount + if isMergePremisesBool L.clause R.clause v then 1 else 0

/-- Condition that all proper subtrees of `T` contain `0` merges (at most the root is a merge). -/
def ResTree.childrenNoMerge {n : Nat} : ResTree n → Prop
  | .leaf _ => True
  | .node _ L R _ => L.mergeCount = 0 ∧ R.mergeCount = 0

/-- Validity of a `ResTree` against clause database `db` (`IsNonTaut` at every node). -/
def ResTree.ValidFrom {n : Nat} (db : List (Clause n)) : ResTree n → Prop
  | .leaf c => c ∈ db ∧ IsNonTaut c
  | .node v L R c =>
      L.ValidFrom db ∧ R.ValidFrom db ∧
      IsExactResolveEither L.clause R.clause v c ∧ IsNonTaut c

/-- Pseudo-validity of a `ResTree` (no `IsNonTaut` check at leaves/nodes). -/
def ResTree.PseudoValid {n : Nat} : ResTree n → Prop
  | .leaf _ => True
  | .node v L R c => L.PseudoValid ∧ R.PseudoValid ∧ IsExactResolveEither L.clause R.clause v c

/-- Root clause of a valid `ResTree` is non-tautological. -/
theorem resTree_valid_isNonTaut {n : Nat} {db : List (Clause n)} :
    ∀ {T : ResTree n}, T.ValidFrom db → IsNonTaut T.clause
  | .leaf _, h => h.2
  | .node _ _ _ _, h => h.2.2.2

/-- Any valid `ResTree` is pseudo-valid. -/
theorem resTree_valid_pseudo {n : Nat} {db : List (Clause n)} :
    ∀ {T : ResTree n}, T.ValidFrom db → T.PseudoValid
  | .leaf _, _ => trivial
  | .node _ _ _ _, h => ⟨resTree_valid_pseudo h.1, resTree_valid_pseudo h.2.1, h.2.2.1⟩

/-- Monotonicity of `ResTree.ValidFrom` under database inclusion. -/
theorem resTree_valid_mono {n : Nat} {db₁ db₂ : List (Clause n)}
    (hsub : ∀ c ∈ db₁, c ∈ db₂) :
    ∀ {T : ResTree n}, T.ValidFrom db₁ → T.ValidFrom db₂
  | .leaf _, h => ⟨hsub _ h.1, h.2⟩
  | .node _ _ _ _, h => ⟨resTree_valid_mono hsub h.1, resTree_valid_mono hsub h.2.1, h.2.2⟩

/-- Every leaf clause in a valid `ResTree` belongs to `db` and is non-tautological. -/
theorem resTree_valid_leaves_mem {n : Nat} {db : List (Clause n)} :
    ∀ {T : ResTree n}, T.ValidFrom db → ∀ c ∈ T.leaves, c ∈ db ∧ IsNonTaut c
  | .leaf _, h, _, hc => by rw [List.mem_singleton.mp hc]; exact h
  | .node _ L R _, h, c, hc => by
      rcases List.mem_append.mp hc with hm | hm
      · exact resTree_valid_leaves_mem h.1 c hm
      · exact resTree_valid_leaves_mem h.2.1 c hm

/-- Semantic soundness of `ResTree.ValidFrom`. -/
theorem resTree_sound {n : Nat} {db : List (Clause n)} {a : Assignment n}
    (hdb : ∀ c ∈ db, Clause.eval c a = true) :
    ∀ {T : ResTree n}, T.ValidFrom db → Clause.eval T.clause a = true
  | .leaf c, h => hdb c h.1
  | .node _ _ _ _, h =>
      isExactResolveEither_sound h.2.2.1 (resTree_sound hdb h.1) (resTree_sound hdb h.2.1)

/-- Tree-like resolution refutation (`TreeRes`). -/
structure TreeResRefutation {n : Nat} (cnf : CNF n) where
  tree : ResTree n
  valid : tree.ValidFrom cnf
  refuted : tree.clause = []

/-- Soundness of `TreeResRefutation`. -/
theorem treeRes_sound {n : Nat} {cnf : CNF n} (π : TreeResRefutation cnf) :
    CNF.Unsatisfiable cnf := by
  intro a
  cases ha : CNF.eval cnf a with
  | false => rfl
  | true =>
      exfalso
      have hfin := resTree_sound (fun c hc => (CNF.eval_eq_true_iff cnf a).mp ha c hc) π.valid
      rw [π.refuted] at hfin; cases hfin

/-- `TreeRes` packaged as a `CNFProofSystem`. -/
def treeResSystem : CNFProofSystem where
  Proof := TreeResRefutation
  size := fun π => π.tree.size
  sound := treeRes_sound

/-- Multiplicity count of clause `x` in clause list `cs`. -/
def clauseCount {n : Nat} (x : Clause n) (cs : List (Clause n)) : Nat :=
  cs.countP (fun y => decide (y = x))

private theorem clauseCount_append {n : Nat} (x : Clause n) (a b : List (Clause n)) :
    clauseCount x (a ++ b) = clauseCount x a + clauseCount x b := by
  simp only [clauseCount, List.countP_append]

private theorem clauseCount_cons {n : Nat} (x y : Clause n) (ys : List (Clause n)) :
    clauseCount x (y :: ys) = (if y = x then 1 else 0) + clauseCount x ys := by
  simp only [clauseCount, List.countP_cons]; by_cases h : y = x <;> simp [h]; omega

private theorem clauseCount_nil {n : Nat} (x : Clause n) : clauseCount x [] = 0 := rfl

private theorem clauseCount_sublist {n : Nat} (x : Clause n) :
    ∀ {a b : List (Clause n)}, List.Sublist a b → clauseCount x a ≤ clauseCount x b
  | _, _, .slnil => Nat.le_refl _
  | _, _, .cons _ h => by
      rw [clauseCount_cons]; exact Nat.le_trans (clauseCount_sublist x h) (Nat.le_add_left _ _)
  | _, _, .cons_cons _ h => by
      rw [clauseCount_cons, clauseCount_cons]
      exact Nat.add_le_add_left (clauseCount_sublist x h) _

/-- Single-leaf context (`LeafHole`) isolating one leaf occurrence `E` in a `ResTree`. -/
inductive LeafHole (n : Nat) where
  | hole
  | leftNode (pivot : Fin n) (L : LeafHole n) (R : ResTree n) (c : Clause n)
  | rightNode (pivot : Fin n) (L : ResTree n) (R : LeafHole n) (c : Clause n)
  deriving DecidableEq, Repr

/-- Plug clause `E` into `LeafHole H`. -/
def LeafHole.plug {n : Nat} : LeafHole n → Clause n → ResTree n
  | .hole, E => .leaf E
  | .leftNode v L R c, E => .node v (L.plug E) R c
  | .rightNode v L R c, E => .node v L (R.plug E) c

/-- All leaf occurrences in `H` other than the hole itself. -/
def LeafHole.otherLeaves {n : Nat} : LeafHole n → List (Clause n)
  | .hole => []
  | .leftNode _ L R _ => L.otherLeaves ++ R.leaves
  | .rightNode _ L R _ => L.leaves ++ R.otherLeaves

private theorem leafHole_leaves_count {n : Nat} (x E : Clause n) :
    ∀ (H : LeafHole n),
      clauseCount x (H.plug E).leaves = (if E = x then 1 else 0) + clauseCount x H.otherLeaves
  | .hole => by
      simp [LeafHole.plug, LeafHole.otherLeaves, ResTree.leaves, clauseCount_cons, clauseCount_nil]
  | .leftNode _ L R _ => by
      simp only [LeafHole.plug, LeafHole.otherLeaves, ResTree.leaves, clauseCount_append,
        leafHole_leaves_count x E L, Nat.add_assoc]
  | .rightNode _ L R _ => by
      simp only [LeafHole.plug, LeafHole.otherLeaves, ResTree.leaves, clauseCount_append,
        leafHole_leaves_count x E R]
      omega

private theorem leafHole_plug_mem {n : Nat} (E : Clause n) :
    ∀ (H : LeafHole n), E ∈ (H.plug E).leaves
  | .hole => List.mem_cons_self
  | .leftNode _ L _ _ => List.mem_append_left _ (leafHole_plug_mem E L)
  | .rightNode _ _ R _ => List.mem_append_right _ (leafHole_plug_mem E R)

private theorem leafHole_other_mem {n : Nat} (E : Clause n) :
    ∀ (H : LeafHole n) {x : Clause n}, x ∈ H.otherLeaves → x ∈ (H.plug E).leaves
  | .hole, _, hx => by cases hx
  | .leftNode _ L R _, _, hx => (List.mem_append.mp hx).elim
      (fun h => List.mem_append_left _ (leafHole_other_mem E L h))
      (fun h => List.mem_append_right _ h)
  | .rightNode _ L R _, _, hx => (List.mem_append.mp hx).elim
      (fun h => List.mem_append_left _ h)
      (fun h => List.mem_append_right _ (leafHole_other_mem E R h))

private theorem exists_leftmost_leafHole {n : Nat} :
    ∀ (T : ResTree n), ∃ (H : LeafHole n) (E : Clause n), T = H.plug E
  | .leaf c => ⟨.hole, c, rfl⟩
  | .node v L R c => by
      obtain ⟨HL, E, hL⟩ := exists_leftmost_leafHole L
      exact ⟨.leftNode v HL R c, E, by dsimp only [LeafHole.plug]; rw [← hL]⟩

/-- Predicate stating that every node and leaf of `T` is non-tautological (`IsNonTaut`). -/
def ResTree.IsAllNonTaut {n : Nat} : ResTree n → Prop
  | .leaf c => IsNonTaut c
  | .node _ L R c => L.IsAllNonTaut ∧ R.IsAllNonTaut ∧ IsNonTaut c

/-- Every node and leaf of a valid `ResTree` is non-tautological. -/
theorem resTree_valid_isAllNonTaut {n : Nat} {db : List (Clause n)} :
    ∀ {T : ResTree n}, T.ValidFrom db → T.IsAllNonTaut
  | .leaf _, h => h.2
  | .node _ _ _ _, h => ⟨resTree_valid_isAllNonTaut h.1, resTree_valid_isAllNonTaut h.2.1, h.2.2.2⟩

private theorem isNonTaut_subset {n : Nat} {c₁ c₂ : Clause n}
    (h2 : IsNonTaut c₂) (hsub : ClauseSubset c₁ c₂) : IsNonTaut c₁ :=
  fun ⟨l, hl1, hl2⟩ => h2 ⟨l, hsub l hl1, hsub (litNeg l) hl2⟩

/-- Pseudo-input steps allow intermediate tautologies while tracking exact resolution steps and
side premises drawn from `db`. -/
def pseudoInputStepsValid {n : Nat} (db : List (Clause n)) :
    Clause n → List (InputStep n) → Prop
  | _, [] => True
  | cur, s :: ss =>
      s.side ∈ db ∧ IsExactResolveEither cur s.side s.pivot s.conclusion ∧
      pseudoInputStepsValid db s.conclusion ss

private theorem pseudoInputStepsValid_mono {n : Nat} {db₁ db₂ : List (Clause n)}
    (hsub : ∀ c ∈ db₁, c ∈ db₂) :
    ∀ {cur : Clause n} {ss : List (InputStep n)},
      pseudoInputStepsValid db₁ cur ss → pseudoInputStepsValid db₂ cur ss
  | _, [], _ => trivial
  | _, _ :: _, h => ⟨hsub _ h.1, h.2.1, pseudoInputStepsValid_mono hsub h.2.2⟩

private theorem pseudoInputStepsValid_append {n : Nat} {db : List (Clause n)} :
    ∀ {cur : Clause n} {s₁ s₂ : List (InputStep n)},
      pseudoInputStepsValid db cur s₁ →
      pseudoInputStepsValid db ((s₁.getLast?.map InputStep.conclusion).getD cur) s₂ →
      pseudoInputStepsValid db cur (s₁ ++ s₂)
  | _, [], _, _, hv2 => hv2
  | cur, s :: s₁, s₂, hv1, hv2 => by
      refine ⟨hv1.1, hv1.2.1, pseudoInputStepsValid_append hv1.2.2 ?_⟩
      cases s₁ with
      | nil => exact hv2
      | cons a as =>
          rw [← getLast?_map_getD_cons InputStep.conclusion s a as cur s.conclusion]
          exact hv2

private theorem dropUniquePathLit_pivot_ne {n : Nat} {c1 c2 c : Clause n}
    {w : Fin n} (hnt1 : IsNonTaut c1) (hnt2 : IsNonTaut c2)
    (hr : IsExactResolveEither c1 c2 w c) (lt : Lit n) (hl : lt ∈ c) :
    w ≠ lt.var := by
  intro heq
  rcases lt with ⟨lv, ls⟩; dsimp only at heq; subst heq
  rcases hr with h | h
  · rcases (h.2.2 ⟨w, ls⟩).mp hl with ⟨hm, hne⟩ | ⟨hm, hne⟩
    · cases ls with
      | false => exact hnt1 ⟨⟨w, true⟩, h.1, hm⟩
      | true => exact absurd rfl hne
    · cases ls with
      | false => exact absurd rfl hne
      | true => exact hnt2 ⟨⟨w, false⟩, h.2.1, hm⟩
  · rcases (h.2.2 ⟨w, ls⟩).mp hl with ⟨hm, hne⟩ | ⟨hm, hne⟩
    · cases ls with
      | false => exact hnt2 ⟨⟨w, true⟩, h.1, hm⟩
      | true => exact absurd rfl hne
    · cases ls with
      | false => exact absurd rfl hne
      | true => exact hnt1 ⟨⟨w, false⟩, h.2.1, hm⟩

private def dropUniquePathLit {n : Nat} (lt : Lit n) : ResTree n → ResTree n
  | .leaf c => .leaf (c.filter (fun l => decide (l ≠ lt)))
  | .node w L R c =>
      let c' := c.filter (fun l => decide (l ≠ lt))
      if memBool lt L.clause then .node w (dropUniquePathLit lt L) R c'
      else .node w L (dropUniquePathLit lt R) c'

private theorem dropUniquePathLit_spec {n : Nat} {lt : Lit n} :
    ∀ (T : ResTree n),
      T.PseudoValid → T.IsAllNonTaut → T.mergeCount = 0 → lt ∈ T.clause →
      let T' := dropUniquePathLit lt T
      ∃ (leafD : Clause n) (HR HR' : LeafHole n),
        T = HR.plug leafD ∧
        T' = HR'.plug (leafD.filter (fun l => decide (l ≠ lt))) ∧
        lt ∈ leafD ∧ IsNonTaut leafD ∧
        HR'.otherLeaves = HR.otherLeaves ∧
        T'.PseudoValid ∧ T'.IsAllNonTaut ∧ T'.mergeCount = 0 ∧ T'.size ≤ T.size ∧
        (∀ l : Lit n, l ∈ T'.clause ↔ l ∈ T.clause ∧ l ≠ lt)
  | .leaf c, _, hnt, _, hl => by
      dsimp only [dropUniquePathLit, ResTree.clause, ResTree.size, ResTree.mergeCount,
        ResTree.IsAllNonTaut] at hnt hl ⊢
      exact ⟨c, .hole, .hole, rfl, rfl, hl, hnt, rfl, trivial,
        isNonTaut_subset hnt (fun _ h => (List.mem_filter.mp h).1), rfl, Nat.le_refl _,
        fun _ => by rw [List.mem_filter, decide_eq_true_eq]⟩
  | .node w L R c, hpv, hnt, hmc, hl => by
      dsimp only [ResTree.mergeCount] at hmc
      have hLmc : L.mergeCount = 0 := by omega
      have hRmc : R.mergeCount = 0 := by omega
      have hnom : ¬ IsMergePremises L.clause R.clause w := fun h => by
        rw [isMergePremisesBool_iff.mpr h] at hmc; simp at hmc
      have hntL := resTree_valid_isNonTaut_clause L hnt.1
      have hntR := resTree_valid_isNonTaut_clause R hnt.2.1
      have hne_w : w ≠ lt.var := dropUniquePathLit_pivot_ne hntL hntR hpv.2.2 lt hl
      have hlt_ne_t : lt ≠ ⟨w, true⟩ := fun h => hne_w (congrArg Lit.var h.symm)
      have hlt_ne_f : lt ≠ ⟨w, false⟩ := fun h => hne_w (congrArg Lit.var h.symm)
      have hfilter_exact : ∀ A B c' : Clause n,
          (∀ l, l ∈ c' ↔ l ∈ c ∧ l ≠ lt) →
          ((∀ l, l ∈ A ↔ l ∈ L.clause ∧ l ≠ lt) ∧ B = R.clause ∧ lt ∉ R.clause) ∨
          (A = L.clause ∧ (∀ l, l ∈ B ↔ l ∈ R.clause ∧ l ≠ lt) ∧ lt ∉ L.clause) →
          IsExactResolveEither A B w c' ∧ ¬ IsMergePremises A B w := by
        intro A B c' hc' hside
        refine ⟨?_, ?_⟩
        · have swap : ∀ (P1 P2 A' B' : Clause n), IsExactResolve P1 P2 w c →
              (∀ l, l ∈ A' ↔ l ∈ P1 ∧ l ≠ lt) →
              (∀ l, l ∈ B' ↔ l ∈ P2 ∧ l ≠ lt) →
              IsExactResolve A' B' w c' := fun P1 P2 A' B' h hA hB => by
            refine ⟨(hA _).mpr ⟨h.1, hlt_ne_t.symm⟩, (hB _).mpr ⟨h.2.1, hlt_ne_f.symm⟩, fun l => ?_⟩
            rw [hc', h.2.2, hA, hB]; tauto
          rcases hpv.2.2 with h | h <;> rcases hside with ⟨hA, rfl, hnin⟩ | ⟨rfl, hB, hnin⟩
          · exact Or.inl (swap _ _ _ _ h hA
              (fun l => ⟨fun hl' => ⟨hl', fun he => hnin (he ▸ hl')⟩, And.left⟩))
          · exact Or.inl (swap _ _ _ _ h
              (fun l => ⟨fun hl' => ⟨hl', fun he => hnin (he ▸ hl')⟩, And.left⟩) hB)
          · exact Or.inr (swap _ _ _ _ h
              (fun l => ⟨fun hl' => ⟨hl', fun he => hnin (he ▸ hl')⟩, And.left⟩) hA)
          · exact Or.inr (swap _ _ _ _ h hB
              (fun l => ⟨fun hl' => ⟨hl', fun he => hnin (he ▸ hl')⟩, And.left⟩))
        · rintro ⟨l, hlA, hlB, hlt, hlf⟩
          rcases hside with ⟨hA, rfl, _⟩ | ⟨rfl, hB, _⟩
          · exact hnom ⟨l, (hA l).mp hlA |>.1, hlB, hlt, hlf⟩
          · exact hnom ⟨l, hlA, (hB l).mp hlB |>.1, hlt, hlf⟩
      dsimp only [dropUniquePathLit]
      by_cases hmemL : lt ∈ L.clause
      · have hninR : lt ∉ R.clause := fun hR => hnom ⟨lt, hmemL, hR, hlt_ne_t, hlt_ne_f⟩
        obtain ⟨leafD, HL, HL', hL_p, hL'_p, hD_l, hD_nt, hoth,
            hL'_pv, hL'_nt, hL'_mc, hL'_sz, hL'_cl⟩ :=
          dropUniquePathLit_spec L hpv.1 hnt.1 hLmc hmemL
        have hmb : memBool lt L.clause = true := memBool_eq_true_iff.mpr hmemL
        simp only [hmb, ↓reduceIte]
        have hext := hfilter_exact _ _ (c.filter (fun l => decide (l ≠ lt)))
          (fun _ => by rw [List.mem_filter, decide_eq_true_eq]) (Or.inl ⟨hL'_cl, rfl, hninR⟩)
        refine ⟨leafD, .leftNode w HL R c, .leftNode w HL' R (c.filter (fun l => decide (l ≠ lt))),
          by dsimp [LeafHole.plug]; rw [← hL_p], by dsimp [LeafHole.plug]; rw [← hL'_p],
          hD_l, hD_nt, by simp [LeafHole.otherLeaves, hoth], ⟨hL'_pv, hpv.2.1, hext.1⟩,
          ⟨hL'_nt, hnt.2.1, isNonTaut_subset hnt.2.2 (fun _ h => (List.mem_filter.mp h).1)⟩,
          ?_, by dsimp [ResTree.size]; omega,
          fun _ => by dsimp [ResTree.clause]; rw [List.mem_filter, decide_eq_true_eq]⟩
        dsimp only [ResTree.mergeCount]
        have hmb_f : isMergePremisesBool (dropUniquePathLit lt L).clause R.clause w = false :=
          Bool.eq_false_iff.mpr fun h => hext.2 (isMergePremisesBool_iff.mp h)
        rw [hL'_mc, hRmc, hmb_f]; rfl
      · have hmemR : lt ∈ R.clause := by
          rcases hpv.2.2 with h | h <;> rcases (h.2.2 lt).mp hl with ⟨hm, _⟩ | ⟨hm, _⟩ <;>
            first | exact absurd hm hmemL | exact hm
        obtain ⟨leafD, HR, HR', hR_p, hR'_p, hD_l, hD_nt, hoth,
            hR'_pv, hR'_nt, hR'_mc, hR'_sz, hR'_cl⟩ :=
          dropUniquePathLit_spec R hpv.2.1 hnt.2.1 hRmc hmemR
        have hmb : memBool lt L.clause = false := Bool.eq_false_iff.mpr fun hm =>
          hmemL (memBool_eq_true_iff.mp hm)
        simp only [hmb, Bool.false_eq_true, ↓reduceIte]
        have hext := hfilter_exact _ _ (c.filter (fun l => decide (l ≠ lt)))
          (fun _ => by rw [List.mem_filter, decide_eq_true_eq]) (Or.inr ⟨rfl, hR'_cl, hmemL⟩)
        refine ⟨leafD, .rightNode w L HR c, .rightNode w L HR' (c.filter (fun l => decide (l ≠ lt))),
          by dsimp [LeafHole.plug]; rw [← hR_p], by dsimp [LeafHole.plug]; rw [← hR'_p],
          hD_l, hD_nt, by simp [LeafHole.otherLeaves, hoth], ⟨hpv.1, hR'_pv, hext.1⟩,
          ⟨hnt.1, hR'_nt, isNonTaut_subset hnt.2.2 (fun _ h => (List.mem_filter.mp h).1)⟩,
          ?_, by dsimp [ResTree.size]; omega,
          fun _ => by dsimp [ResTree.clause]; rw [List.mem_filter, decide_eq_true_eq]⟩
        dsimp only [ResTree.mergeCount]
        have hmb_f : isMergePremisesBool L.clause (dropUniquePathLit lt R).clause w = false :=
          Bool.eq_false_iff.mpr fun h => hext.2 (isMergePremisesBool_iff.mp h)
        rw [hLmc, hR'_mc, hmb_f]; rfl
where
  resTree_valid_isNonTaut_clause : ∀ (U : ResTree n), U.IsAllNonTaut → IsNonTaut U.clause
    | .leaf _, h => h
    | .node _ _ _ _, h => h.2.2

private def shiftTopSteps {n : Nat} (_A₀ : Clause n) :
    Clause n → List (InputStep n) → List (InputStep n)
  | _, [] => []
  | cur', s :: ss =>
      let nextC' := if memBool ⟨s.pivot, false⟩ s.side
        then exactResolve cur' s.side s.pivot
        else exactResolve s.side cur' s.pivot
      ⟨s.side, s.pivot, nextC'⟩ :: shiftTopSteps _A₀ nextC' ss

private theorem shiftTopSteps_spec {n : Nat} {db : List (Clause n)} (A₀ : Clause n)
    {cur cur' : Clause n} :
    ∀ (ss : List (InputStep n)),
      pseudoInputStepsValid db cur ss →
      (∀ s ∈ ss, IsNonTaut s.side) →
      ClauseSubset cur cur' →
      ClauseSubset cur' (cur ++ A₀) →
      let ss' := shiftTopSteps A₀ cur' ss
      pseudoInputStepsValid db cur' ss' ∧
      ss'.length = ss.length ∧
      ss'.map InputStep.side = ss.map InputStep.side ∧
      ClauseSubset ((ss.getLast?.map InputStep.conclusion).getD cur)
        ((ss'.getLast?.map InputStep.conclusion).getD cur') ∧
      ClauseSubset ((ss'.getLast?.map InputStep.conclusion).getD cur')
        (((ss.getLast?.map InputStep.conclusion).getD cur) ++ A₀)
  | [], _, _, hsub1, hsub2 => ⟨trivial, rfl, rfl, hsub1, hsub2⟩
  | s :: ss, hv, hnts, hsub1, hsub2 => by
      dsimp only [shiftTopSteps]
      have hnt_s : IsNonTaut s.side := hnts s List.mem_cons_self
      let nextC' := if memBool ⟨s.pivot, false⟩ s.side
        then exactResolve cur' s.side s.pivot
        else exactResolve s.side cur' s.pivot
      have hstep : IsExactResolveEither cur' s.side s.pivot nextC' ∧
          ClauseSubset s.conclusion nextC' ∧ ClauseSubset nextC' (s.conclusion ++ A₀) := by
        by_cases hsf : (⟨s.pivot, false⟩ : Lit n) ∈ s.side
        · have hmbf : memBool ⟨s.pivot, false⟩ s.side = true := memBool_eq_true_iff.mpr hsf
          have hL : IsExactResolve cur s.side s.pivot s.conclusion := by
            rcases hv.2.1 with h | h <;> [exact h; exact absurd ⟨⟨s.pivot, true⟩, h.1, hsf⟩ hnt_s]
          have hct' : (⟨s.pivot, true⟩ : Lit n) ∈ cur' := hsub1 _ hL.1
          have hnext : nextC' = exactResolve cur' s.side s.pivot := by
            dsimp only [nextC']; simp only [hmbf, ↓reduceIte]
          rw [hnext]
          refine ⟨Or.inl (exactResolve_spec hct' hsf), ?_, ?_⟩
          · intro l hl
            rw [mem_exactResolve]
            rcases (hL.2.2 l).mp hl with ⟨hc, hne⟩ | ⟨hs', hne⟩
            · exact Or.inl ⟨hsub1 l hc, hne⟩
            · exact Or.inr ⟨hs', hne⟩
          · intro l hl
            rw [mem_exactResolve] at hl
            rcases hl with ⟨hc', hne⟩ | ⟨hs', hne⟩
            · rcases List.mem_append.mp (hsub2 l hc') with hc | ha
              · exact List.mem_append_left _ ((hL.2.2 l).mpr (Or.inl ⟨hc, hne⟩))
              · exact List.mem_append_right _ ha
            · exact List.mem_append_left _ ((hL.2.2 l).mpr (Or.inr ⟨hs', hne⟩))
        · have hmbf : memBool ⟨s.pivot, false⟩ s.side = false :=
            Bool.eq_false_iff.mpr fun hm => hsf (memBool_eq_true_iff.mp hm)
          have hR : IsExactResolve s.side cur s.pivot s.conclusion := by
            rcases hv.2.1 with h | h <;> [exact absurd h.2.1 hsf; exact h]
          have hcf' : (⟨s.pivot, false⟩ : Lit n) ∈ cur' := hsub1 _ hR.2.1
          have hnext : nextC' = exactResolve s.side cur' s.pivot := by
            dsimp only [nextC']; simp only [hmbf, Bool.false_eq_true, ↓reduceIte]
          rw [hnext]
          refine ⟨Or.inr (exactResolve_spec hR.1 hcf'), ?_, ?_⟩
          · intro l hl
            rw [mem_exactResolve]
            rcases (hR.2.2 l).mp hl with ⟨hs', hne⟩ | ⟨hc, hne⟩
            · exact Or.inl ⟨hs', hne⟩
            · exact Or.inr ⟨hsub1 l hc, hne⟩
          · intro l hl
            rw [mem_exactResolve] at hl
            rcases hl with ⟨hs', hne⟩ | ⟨hc', hne⟩
            · exact List.mem_append_left _ ((hR.2.2 l).mpr (Or.inl ⟨hs', hne⟩))
            · rcases List.mem_append.mp (hsub2 l hc') with hc | ha
              · exact List.mem_append_left _ ((hR.2.2 l).mpr (Or.inr ⟨hc, hne⟩))
              · exact List.mem_append_right _ ha
      have hih := shiftTopSteps_spec A₀ ss hv.2.2 (fun q hq => hnts q (List.mem_cons_of_mem _ hq))
        hstep.2.1 hstep.2.2
      refine ⟨⟨hv.1, hstep.1, hih.1⟩, ?_, ?_, ?_, ?_⟩
      · rw [List.length_cons, List.length_cons, hih.2.1]
      · rw [List.map_cons, List.map_cons, hih.2.2.1]
      · cases hss : ss with
        | nil => exact hstep.2.1
        | cons a as =>
            have h4 := hih.2.2.2.1
            rw [hss] at h4
            dsimp only [shiftTopSteps] at h4 ⊢
            rw [getLast?_map_getD_cons InputStep.conclusion s a as cur s.conclusion]
            rw [getLast?_map_getD_cons InputStep.conclusion ⟨s.side, s.pivot, nextC'⟩
              ⟨a.side, a.pivot, _⟩ _ cur' nextC']
            exact h4
      · cases hss : ss with
        | nil => exact hstep.2.2
        | cons a as =>
            have h5 := hih.2.2.2.2
            rw [hss] at h5
            dsimp only [shiftTopSteps] at h5 ⊢
            rw [getLast?_map_getD_cons InputStep.conclusion s a as cur s.conclusion]
            rw [getLast?_map_getD_cons InputStep.conclusion ⟨s.side, s.pivot, nextC'⟩
              ⟨a.side, a.pivot, _⟩ _ cur' nextC']
            exact h5

private theorem lemmaA1_pseudo_ind :
    ∀ (k : Nat) {n : Nat} (T : ResTree n),
      T.size ≤ k → T.PseudoValid → T.IsAllNonTaut → T.childrenNoMerge →
      ∀ (H : LeafHole n) (E : Clause n), T = H.plug E →
        ∃ η : InputDeriv n,
          η.top = E ∧
          pseudoInputStepsValid H.otherLeaves E η.steps ∧
          (∀ s ∈ η.steps, IsNonTaut s.side) ∧
          ClauseSubset η.final T.clause ∧
          η.len ≤ T.size ∧
          ∀ x, clauseCount x (η.steps.map InputStep.side) ≤ clauseCount x H.otherLeaves
  | 0, n, T, hsz, _, _, _, H, E, hplug => by
      cases T with
      | leaf c =>
          cases H with
          | hole =>
              cases hplug
              exact ⟨⟨E, []⟩, rfl, trivial, (fun _ h => by cases h), clauseSubset_refl E,
                Nat.le_refl _, fun _ => Nat.le_refl _⟩
          | leftNode _ _ _ _ | rightNode _ _ _ _ => cases hplug
      | node _ _ _ _ => simp [ResTree.size] at hsz
  | k + 1, n, T, hsz, hpv, hnt, hcnm, H, E, hplug => by
      cases T with
      | leaf c =>
          cases H with
          | hole =>
              cases hplug
              exact ⟨⟨E, []⟩, rfl, trivial, (fun _ h => by cases h), clauseSubset_refl E,
                Nat.le_refl _, fun _ => Nat.le_refl _⟩
          | leftNode _ _ _ _ | rightNode _ _ _ _ => cases hplug
      | node v L R c =>
          dsimp only [ResTree.size] at hsz
          dsimp only [ResTree.childrenNoMerge] at hcnm
          have hL_cnm : L.childrenNoMerge := by
            cases L with
            | leaf _ => trivial
            | node _ LL LR _ => simp [ResTree.mergeCount] at hcnm; exact ⟨by omega, by omega⟩
          have hR_cnm : R.childrenNoMerge := by
            cases R with
            | leaf _ => trivial
            | node _ RL RR _ => simp [ResTree.mergeCount] at hcnm; exact ⟨by omega, by omega⟩
          have stitch : ∀ (TE TO : ResTree n) (HE : LeafHole n) (pivLt : Lit n)
              (hTE : TE = HE.plug E) (hTE_sz : TE.size ≤ k) (hTE_pv : TE.PseudoValid)
              (hTE_nt : TE.IsAllNonTaut) (hTE_cnm : TE.childrenNoMerge)
              (hTO_pv : TO.PseudoValid) (hTO_nt : TO.IsAllNonTaut) (hTO_mc : TO.mergeCount = 0)
              (hTO_sz : TO.size ≤ k) (hpE : pivLt ∈ TE.clause) (hnO : litNeg pivLt ∈ TO.clause)
              (hc_mem : ∀ l : Lit n, l ∈ c ↔ (l ∈ TE.clause ∧ l ≠ pivLt) ∨
                (l ∈ TO.clause ∧ l ≠ litNeg pivLt))
              (hoth_eq : ∀ x, clauseCount x H.otherLeaves =
                clauseCount x HE.otherLeaves + clauseCount x TO.leaves)
              (hoth_mem : ∀ x, (x ∈ HE.otherLeaves ∨ x ∈ TO.leaves) → x ∈ H.otherLeaves),
              ∃ η : InputDeriv n, η.top = E ∧
                pseudoInputStepsValid H.otherLeaves E η.steps ∧
                (∀ s ∈ η.steps, IsNonTaut s.side) ∧
                ClauseSubset η.final c ∧
                η.len ≤ TE.size + TO.size + 1 ∧
                ∀ x, clauseCount x (η.steps.map InputStep.side) ≤ clauseCount x H.otherLeaves := by
            intro TE TO HE pivLt hTE hTE_sz hTE_pv hTE_nt hTE_cnm hTO_pv hTO_nt hTO_mc hTO_sz
              hpE hnO hc_mem hoth_eq hoth_mem
            obtain ⟨η4, h4_top, h4_pv, h4_nt, h4_fin, h4_len, h4_cnt⟩ :=
              lemmaA1_pseudo_ind k TE hTE_sz hTE_pv hTE_nt hTE_cnm HE E hTE
            by_cases hp4 : pivLt ∈ η4.final
            · obtain ⟨leafD, HR, HR', hO_p, hO'_p, hD_l, hD_nt, hoth', hO'_pv, hO'_nt,
                hO'_mc, hO'_sz, hO'_cl⟩ :=
                dropUniquePathLit_spec (lt := litNeg pivLt) TO hTO_pv hTO_nt hTO_mc hnO
              let TO' := dropUniquePathLit (litNeg pivLt) TO
              let D := leafD.filter (fun l => decide (l ≠ litNeg pivLt))
              have hTO'_cnm : TO'.childrenNoMerge := by
                cases hTO' : TO' with
                | leaf _ => trivial
                | node _ L' R' _ =>
                    have hmc' : TO'.mergeCount = 0 := hO'_mc
                    rw [hTO'] at hmc'; simp [ResTree.mergeCount] at hmc'; exact ⟨by omega, by omega⟩
              obtain ⟨η5, h5_top, h5_pv, h5_nt, h5_fin, h5_len, h5_cnt⟩ :=
                lemmaA1_pseudo_ind k TO' (Nat.le_trans hO'_sz hTO_sz) hO'_pv hO'_nt hTO'_cnm
                  HR' D hO'_p
              let top6 := if pivLt.sign
                then exactResolve η4.final leafD pivLt.var
                else exactResolve leafD η4.final pivLt.var
              have hres6 : IsExactResolveEither η4.final leafD pivLt.var top6 := by
                rcases pivLt with ⟨pv, ps⟩
                cases ps
                · dsimp only [litNeg] at hD_l hp4
                  dsimp only [top6, Bool.false_eq_true, ↓reduceIte]
                  exact Or.inr (exactResolve_spec hD_l hp4)
                · dsimp only [litNeg] at hD_l hp4
                  dsimp only [top6, ↓reduceIte]
                  exact Or.inl (exactResolve_spec hp4 hD_l)
              have htop6_mem : ∀ l : Lit n, l ∈ top6 ↔
                  (l ∈ η4.final ∧ l ≠ pivLt) ∨ (l ∈ leafD ∧ l ≠ litNeg pivLt) := by
                intro l; rcases pivLt with ⟨pv, ps⟩
                cases ps <;> (simp [top6, litNeg, mem_exactResolve]; try tauto)
              let A₀ := η4.final.filter (fun l => decide (l ≠ pivLt))
              have hD_sub_top6 : ClauseSubset D top6 := fun l hl => by
                rw [List.mem_filter, decide_eq_true_eq] at hl; exact (htop6_mem l).mpr (Or.inr hl)
              have htop6_sub_DA : ClauseSubset top6 (D ++ A₀) := fun l hl => by
                rcases (htop6_mem l).mp hl with ⟨h4, hne⟩ | ⟨hd, hne⟩
                · exact List.mem_append_right _ (List.mem_filter.mpr ⟨h4, decide_eq_true hne⟩)
                · exact List.mem_append_left _ (List.mem_filter.mpr ⟨hd, decide_eq_true hne⟩)
              have hleafD_mem : leafD ∈ H.otherLeaves :=
                hoth_mem leafD (Or.inr (hO_p ▸ leafHole_plug_mem leafD HR))
              have h5_pv_H : pseudoInputStepsValid H.otherLeaves D η5.steps :=
                pseudoInputStepsValid_mono (fun x hx =>
                  hoth_mem x (Or.inr (hO_p ▸ leafHole_other_mem leafD HR (hoth' ▸ hx))))
                  (h5_top ▸ h5_pv)
              obtain ⟨h6_pv, h6_len, h6_sides, _, h6_fin_sup⟩ :=
                shiftTopSteps_spec A₀ η5.steps h5_pv_H h5_nt hD_sub_top6 htop6_sub_DA
              let sStitch : InputStep n := ⟨leafD, pivLt.var, top6⟩
              let η6steps := shiftTopSteps A₀ top6 η5.steps
              refine ⟨⟨E, η4.steps ++ sStitch :: η6steps⟩, rfl, ?_, ?_, ?_, ?_, ?_⟩
              · rw [show η4.steps ++ sStitch :: η6steps = η4.steps ++ [sStitch] ++ η6steps by simp]
                have h4_mono := pseudoInputStepsValid_mono (fun x hx => hoth_mem x (Or.inl hx)) h4_pv
                have h4_fin_eq : ((η4.steps.getLast?.map InputStep.conclusion).getD E) = η4.final := by
                  dsimp only [InputDeriv.final]; rw [h4_top]; cases η4.steps.getLast? <;> rfl
                have h4_st := pseudoInputStepsValid_append h4_mono
                  (show pseudoInputStepsValid H.otherLeaves
                    ((η4.steps.getLast?.map InputStep.conclusion).getD E) [sStitch] from
                    h4_fin_eq ▸ ⟨hleafD_mem, hres6, trivial⟩)
                refine pseudoInputStepsValid_append h4_st ?_
                cases hs4 : η4.steps with
                | nil => simpa [hs4, sStitch] using h6_pv
                | cons a as =>
                    have hlast_eq : (a :: as ++ [sStitch]).getLast? = some sStitch := by
                      rw [show a :: as ++ [sStitch] = (a :: as) ++ [sStitch] from rfl,
                        List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]; rfl
                    rw [hlast_eq, Option.map_some, Option.getD_some]
                    exact h6_pv
              · intro q hq
                rcases List.mem_append.mp hq with hq4 | hq6
                · exact h4_nt q hq4
                · rcases List.mem_cons.mp hq6 with rfl | hq6'
                  · exact hD_nt
                  · have hms : q.side ∈ η6steps.map InputStep.side := List.mem_map_of_mem hq6'
                    rw [h6_sides] at hms
                    obtain ⟨q', hq', heqs⟩ := List.mem_map.mp hms
                    rw [← heqs]; exact h5_nt q' hq'
              · intro l hl
                have hl' : l ∈ (η6steps.getLast?.map InputStep.conclusion).getD top6 := by
                  dsimp only [InputDeriv.final] at hl
                  cases h6 : η6steps with
                  | nil =>
                      have hgl : (η4.steps ++ [sStitch]).getLast? = some sStitch :=
                        List.getLast?_append_of_ne_nil η4.steps (List.cons_ne_nil sStitch [])
                      have heq_l : η4.steps ++ sStitch :: η6steps = η4.steps ++ [sStitch] := by
                        rw [h6]
                      rw [heq_l, hgl] at hl
                      dsimp only [Option.map_some, Option.getD_some, sStitch] at hl
                      exact hl
                  | cons a as =>
                      have hgl : (η4.steps ++ sStitch :: a :: as).getLast? = (a :: as).getLast? := by
                        rw [show η4.steps ++ sStitch :: a :: as =
                            (η4.steps ++ [sStitch]) ++ a :: as by simp,
                          List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
                      rw [h6, hgl] at hl
                      exact hl
                rcases List.mem_append.mp (h6_fin_sup l hl') with hm5 | hmA
                · have h5f_eq : ((η5.steps.getLast?.map InputStep.conclusion).getD D) = η5.final := by
                    dsimp only [InputDeriv.final]; rw [h5_top]; cases η5.steps.getLast? <;> rfl
                  have h5f : l ∈ η5.final := h5f_eq ▸ hm5
                  exact (hc_mem l).mpr (Or.inr ((hO'_cl l).mp (h5_fin l h5f)))
                · obtain ⟨hl4, hne⟩ := List.mem_filter.mp hmA
                  exact (hc_mem l).mpr (Or.inl ⟨h4_fin l hl4, of_decide_eq_true hne⟩)
              · dsimp only [η6steps, TO', InputDeriv.len] at h4_len h5_len h6_len ⊢
                simp only [List.length_append, List.length_cons]
                omega
              · intro x
                simp only [List.map_append, List.map_cons, clauseCount_append, clauseCount_cons]
                dsimp only [η6steps] at h6_sides ⊢
                rw [h6_sides]
                have hcTO := leafHole_leaves_count x leafD HR
                rw [← hO_p, ← hoth'] at hcTO
                rw [hoth_eq x, hcTO]
                have h5c := h5_cnt x; have h4c := h4_cnt x
                dsimp only [sStitch, TO'] at h5c h4c ⊢
                omega
            · refine ⟨η4, h4_top, pseudoInputStepsValid_mono (fun x hx => hoth_mem x (Or.inl hx)) h4_pv,
                h4_nt, fun l hl => (hc_mem l).mpr (Or.inl ⟨h4_fin l hl, fun he => hp4 (he ▸ hl)⟩),
                by omega, fun x => by rw [hoth_eq x]; exact Nat.le_add_right_of_le (h4_cnt x)⟩
          cases H with
          | hole => cases hplug
          | leftNode v' HL R' c' =>
              cases hplug
              have hoth_eq : ∀ x, clauseCount x (LeafHole.leftNode v HL R c).otherLeaves =
                  clauseCount x HL.otherLeaves + clauseCount x R.leaves := fun x => by
                simp [LeafHole.otherLeaves, clauseCount_append]
              have hoth_mem : ∀ x, x ∈ HL.otherLeaves ∨ x ∈ R.leaves →
                  x ∈ (LeafHole.leftNode v HL R c).otherLeaves := fun x hx =>
                hx.elim (fun h => List.mem_append_left _ h) (fun h => List.mem_append_right _ h)
              rcases hpv.2.2 with hRes | hRes
              · exact stitch (HL.plug E) R HL ⟨v, true⟩ rfl (by omega) hpv.1 hnt.1 hL_cnm
                  hpv.2.1 hnt.2.1 hcnm.2 (by omega) hRes.1 hRes.2.1
                  (fun _ => by simpa [litNeg] using hRes.2.2 _) hoth_eq hoth_mem
              · exact stitch (HL.plug E) R HL ⟨v, false⟩ rfl (by omega) hpv.1 hnt.1 hL_cnm
                  hpv.2.1 hnt.2.1 hcnm.2 (by omega) hRes.2.1 hRes.1
                  (fun _ => by rw [hRes.2.2 _]; simp [litNeg]; exact or_comm) hoth_eq hoth_mem
          | rightNode v' L' HR c' =>
              cases hplug
              have hoth_eq : ∀ x, clauseCount x (LeafHole.rightNode v L HR c).otherLeaves =
                  clauseCount x HR.otherLeaves + clauseCount x L.leaves := fun x => by
                simp [LeafHole.otherLeaves, clauseCount_append, Nat.add_comm]
              have hoth_mem : ∀ x, x ∈ HR.otherLeaves ∨ x ∈ L.leaves →
                  x ∈ (LeafHole.rightNode v L HR c).otherLeaves := fun x hx =>
                hx.elim (fun h => List.mem_append_right _ h) (fun h => List.mem_append_left _ h)
              rcases hpv.2.2 with hRes | hRes
              · obtain ⟨η, h1, h2, h3, h4, h5, h6⟩ := stitch (HR.plug E) L HR ⟨v, false⟩ rfl
                  (by omega) hpv.2.1 hnt.2.1 hR_cnm hpv.1 hnt.1 hcnm.1 (by omega) hRes.2.1 hRes.1
                  (fun _ => by rw [hRes.2.2 _]; simp [litNeg]; exact or_comm) hoth_eq hoth_mem
                exact ⟨η, h1, h2, h3, h4, by dsimp [ResTree.size] at h5 ⊢; omega, h6⟩
              · obtain ⟨η, h1, h2, h3, h4, h5, h6⟩ := stitch (HR.plug E) L HR ⟨v, true⟩ rfl
                  (by omega) hpv.2.1 hnt.2.1 hR_cnm hpv.1 hnt.1 hcnm.1 (by omega) hRes.1 hRes.2.1
                  (fun _ => by simpa [litNeg] using hRes.2.2 _) hoth_eq hoth_mem
                exact ⟨η, h1, h2, h3, h4, by dsimp [ResTree.size] at h5 ⊢; omega, h6⟩

private def findLastTautSplit? {n : Nat} :
    Clause n → List (InputStep n) → Option (Clause n × InputStep n × List (InputStep n))
  | _, [] => none
  | cur, s :: ss =>
      match findLastTautSplit? s.conclusion ss with
      | some res => some res
      | none => if isNonTautBool cur then none else some (cur, s, ss)

private theorem findLastTautSplit_none_spec {n : Nat} :
    ∀ {cur : Clause n} {ss : List (InputStep n)},
      findLastTautSplit? cur ss = none →
      IsNonTaut ((ss.getLast?.map InputStep.conclusion).getD cur) →
      IsNonTaut cur ∧ ∀ s ∈ ss, IsNonTaut s.conclusion
  | cur, [], _, hfin => ⟨hfin, fun _ h => by cases h⟩
  | cur, s :: ss, hf, hfin => by
      dsimp only [findLastTautSplit?] at hf
      cases hsub : findLastTautSplit? s.conclusion ss with
      | some _ => rw [hsub] at hf; cases hf
      | none =>
          rw [hsub] at hf
          have hfin' : IsNonTaut ((ss.getLast?.map InputStep.conclusion).getD s.conclusion) := by
            cases ss with
            | nil => simpa using hfin
            | cons a as =>
                rw [← getLast?_map_getD_cons InputStep.conclusion s a as cur s.conclusion]
                exact hfin
          have ih := findLastTautSplit_none_spec hsub hfin'
          cases hnt : isNonTautBool cur with
          | false => rw [hnt] at hf; simp at hf
          | true =>
              refine ⟨isNonTautBool_iff.mp hnt, fun q hq => ?_⟩
              rcases List.mem_cons.mp hq with rfl | htl
              · exact ih.1
              · exact ih.2 q htl

private theorem findLastTautSplit_some_spec {n : Nat} {db : List (Clause n)} :
    ∀ {cur : Clause n} {ss : List (InputStep n)} {cTaut : Clause n} {sNext : InputStep n}
      {tail : List (InputStep n)},
      findLastTautSplit? cur ss = some (cTaut, sNext, tail) →
      pseudoInputStepsValid db cur ss →
      IsNonTaut ((ss.getLast?.map InputStep.conclusion).getD cur) →
      ¬ IsNonTaut cTaut ∧ sNext.side ∈ db ∧
      IsExactResolveEither cTaut sNext.side sNext.pivot sNext.conclusion ∧
      pseudoInputStepsValid db sNext.conclusion tail ∧
      IsNonTaut sNext.conclusion ∧ (∀ q ∈ tail, IsNonTaut q.conclusion) ∧
      tail.length < ss.length ∧
      List.Sublist (sNext.side :: tail.map InputStep.side) (ss.map InputStep.side) ∧
      ((tail.getLast?.map InputStep.conclusion).getD sNext.conclusion) =
        ((ss.getLast?.map InputStep.conclusion).getD cur)
  | _, [], _, _, _, hf, _, _ => by simp [findLastTautSplit?] at hf
  | cur, s :: ss, cTaut, sNext, tail, hf, hv, hfin => by
      dsimp only [findLastTautSplit?] at hf
      have hfin' : IsNonTaut ((ss.getLast?.map InputStep.conclusion).getD s.conclusion) := by
        cases ss with
        | nil => simpa using hfin
        | cons a as =>
            rw [← getLast?_map_getD_cons InputStep.conclusion s a as cur s.conclusion]
            exact hfin
      cases hsub : findLastTautSplit? s.conclusion ss with
      | some res =>
          rw [hsub] at hf; injection hf with heq; subst heq
          obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ :=
            findLastTautSplit_some_spec hsub hv.2.2 hfin'
          refine ⟨h1, h2, h3, h4, h5, h6, by simp; omega, List.Sublist.cons _ h8, ?_⟩
          cases ss with
          | nil => simpa using h9
          | cons a as =>
              rw [getLast?_map_getD_cons InputStep.conclusion s a as cur s.conclusion]; exact h9
      | none =>
          rw [hsub] at hf
          cases hnt : isNonTautBool cur with
          | true => rw [hnt] at hf; simp at hf
          | false =>
              rw [hnt] at hf; simp at hf
              rcases hf with ⟨rfl, rfl, rfl⟩
              have hnone := findLastTautSplit_none_spec hsub hfin'
              refine ⟨(fun h => by rw [isNonTautBool_iff.mpr h] at hnt; cases hnt),
                hv.1, hv.2.1, hv.2.2, hnone.1, hnone.2, Nat.lt_succ_self _, List.Sublist.refl _, ?_⟩
              cases ss with
              | nil => rfl
              | cons a as =>
                  exact (getLast?_map_getD_cons InputStep.conclusion s a as cur
                    s.conclusion).symm

private theorem taut_resolve_side_subset {n : Nat} {cTaut side concl : Clause n} {v : Fin n}
    (htaut : ¬ IsNonTaut cTaut) (hnt : IsNonTaut concl)
    (hres : IsExactResolveEither cTaut side v concl) : ClauseSubset side concl := by
  have hcomp : ∃ q ∈ cTaut, litNeg q ∈ cTaut := by
    by_contra hno; apply htaut; intro ⟨l, hl1, hl2⟩; exact hno ⟨l, hl1, hl2⟩
  obtain ⟨q, hq1, hq2⟩ := hcomp
  have hqv : q.var = v := by
    by_contra hne
    rcases hres with h | h
    · exact hnt ⟨q, (h.2.2 q).mpr (Or.inl ⟨hq1, fun he => hne (by rw [he])⟩),
        (h.2.2 (litNeg q)).mpr (Or.inl ⟨hq2, fun he => hne (by rw [← appA_litNeg_var q, he])⟩)⟩
    · exact hnt ⟨q, (h.2.2 q).mpr (Or.inr ⟨hq1, fun he => hne (by rw [he])⟩),
        (h.2.2 (litNeg q)).mpr (Or.inr ⟨hq2, fun he => hne (by rw [← appA_litNeg_var q, he])⟩)⟩
  have hboth : (⟨v, true⟩ : Lit n) ∈ cTaut ∧ (⟨v, false⟩ : Lit n) ∈ cTaut := by
    rcases q with ⟨qv, qs⟩; dsimp only at hqv; subst hqv
    cases qs <;> [exact ⟨hq2, hq1⟩; exact ⟨hq1, hq2⟩]
  intro l hl
  rcases hres with h | h
  · by_cases he : l = ⟨v, false⟩
    · subst he; exact (h.2.2 ⟨v, false⟩).mpr (Or.inl ⟨hboth.2, by simp⟩)
    · exact (h.2.2 l).mpr (Or.inr ⟨hl, he⟩)
  · by_cases he : l = ⟨v, true⟩
    · subst he; exact (h.2.2 ⟨v, true⟩).mpr (Or.inr ⟨hboth.1, by simp⟩)
    · exact (h.2.2 l).mpr (Or.inl ⟨hl, he⟩)

private def shrinkInputSteps {n : Nat} :
    Clause n → Clause n → List (InputStep n) → List (InputStep n)
  | _, _, [] => []
  | cur', _, s :: ss =>
      if memBool ⟨s.pivot, false⟩ s.side then
        if memBool ⟨s.pivot, true⟩ cur' then
          let nextC' := exactResolve cur' s.side s.pivot
          ⟨s.side, s.pivot, nextC'⟩ :: shrinkInputSteps nextC' s.conclusion ss
        else shrinkInputSteps cur' s.conclusion ss
      else
        if memBool ⟨s.pivot, false⟩ cur' then
          let nextC' := exactResolve s.side cur' s.pivot
          ⟨s.side, s.pivot, nextC'⟩ :: shrinkInputSteps nextC' s.conclusion ss
        else shrinkInputSteps cur' s.conclusion ss

private theorem shrinkInputSteps_spec {n : Nat} {db : List (Clause n)} :
    ∀ (cur' cur : Clause n) (ss : List (InputStep n)),
      IsNonTaut cur → ClauseSubset cur' cur →
      pseudoInputStepsValid db cur ss →
      (∀ s ∈ ss, IsNonTaut s.side) → (∀ s ∈ ss, IsNonTaut s.conclusion) →
      let ss' := shrinkInputSteps cur' cur ss
      inputStepsValid db cur' ss' ∧
      ss'.length ≤ ss.length ∧
      List.Sublist (ss'.map InputStep.side) (ss.map InputStep.side) ∧
      ClauseSubset ((ss'.getLast?.map InputStep.conclusion).getD cur')
        ((ss.getLast?.map InputStep.conclusion).getD cur)
  | cur', _, [], _, hsub, _, _, _ => ⟨trivial, Nat.le_refl _, .slnil, hsub⟩
  | cur', cur, s :: ss, _, hsub, hv, hnts, hntc => by
      dsimp only [shrinkInputSteps]
      have hnt_s := hnts s List.mem_cons_self
      have hnt_c := hntc s List.mem_cons_self
      have hnts' := fun q hq => hnts q (List.mem_cons_of_mem _ hq)
      have hntc' := fun q hq => hntc q (List.mem_cons_of_mem _ hq)
      by_cases hsf : (⟨s.pivot, false⟩ : Lit n) ∈ s.side
      · have hmbf : memBool ⟨s.pivot, false⟩ s.side = true := memBool_eq_true_iff.mpr hsf
        have hL : IsExactResolve cur s.side s.pivot s.conclusion := by
          rcases hv.2.1 with h | h <;> [exact h; exact absurd ⟨⟨s.pivot, true⟩, h.1, hsf⟩ hnt_s]
        by_cases hct : (⟨s.pivot, true⟩ : Lit n) ∈ cur'
        · have hmbt : memBool ⟨s.pivot, true⟩ cur' = true := memBool_eq_true_iff.mpr hct
          let nextC' := exactResolve cur' s.side s.pivot
          have hsub_n : ClauseSubset nextC' s.conclusion := fun l hl => by
            rw [mem_exactResolve] at hl; rw [hL.2.2 l]
            exact hl.imp (fun ⟨h1, hne⟩ => ⟨hsub l h1, hne⟩) id
          have hih := shrinkInputSteps_spec nextC' s.conclusion ss hnt_c hsub_n hv.2.2 hnts' hntc'
          simp only [hmbf, ↓reduceIte, hmbt]
          dsimp only [nextC'] at hih
          refine ⟨⟨hv.1, hnt_s, Or.inl (exactResolve_spec hct hsf),
              isNonTaut_subset hnt_c hsub_n, hih.1⟩,
            by simp; omega, .cons_cons s.side hih.2.2.1, ?_⟩
          rw [getLast?_map_getD_cons_any InputStep.conclusion
            ⟨s.side, s.pivot, exactResolve cur' s.side s.pivot⟩ _ cur']
          cases ss with
          | nil => exact hih.2.2.2
          | cons a as =>
              rw [getLast?_map_getD_cons_any InputStep.conclusion s (a :: as) cur]
              exact hih.2.2.2
        · have hmbt : memBool ⟨s.pivot, true⟩ cur' = false := Bool.eq_false_iff.mpr fun hm =>
            hct (memBool_eq_true_iff.mp hm)
          have hsub_n : ClauseSubset cur' s.conclusion := fun l hl =>
            (hL.2.2 l).mpr (Or.inl ⟨hsub l hl, fun he => hct (he ▸ hl)⟩)
          have hih := shrinkInputSteps_spec cur' s.conclusion ss hnt_c hsub_n hv.2.2 hnts' hntc'
          simp only [hmbf, ↓reduceIte, hmbt, Bool.false_eq_true]
          refine ⟨hih.1, by simp; omega, .cons s.side hih.2.2.1, ?_⟩
          cases ss with
          | nil => exact hih.2.2.2
          | cons a as =>
              rw [getLast?_map_getD_cons InputStep.conclusion s a as cur s.conclusion]
              exact hih.2.2.2
      · have hmbf : memBool ⟨s.pivot, false⟩ s.side = false := Bool.eq_false_iff.mpr fun hm =>
          hsf (memBool_eq_true_iff.mp hm)
        have hR : IsExactResolve s.side cur s.pivot s.conclusion := by
          rcases hv.2.1 with h | h <;> [exact absurd h.2.1 hsf; exact h]
        by_cases hcf : (⟨s.pivot, false⟩ : Lit n) ∈ cur'
        · have hmbt : memBool ⟨s.pivot, false⟩ cur' = true := memBool_eq_true_iff.mpr hcf
          let nextC' := exactResolve s.side cur' s.pivot
          have hsub_n : ClauseSubset nextC' s.conclusion := fun l hl => by
            rw [mem_exactResolve] at hl; rw [hR.2.2 l]
            exact hl.imp id (fun ⟨h2, hne⟩ => ⟨hsub l h2, hne⟩)
          have hih := shrinkInputSteps_spec nextC' s.conclusion ss hnt_c hsub_n hv.2.2 hnts' hntc'
          simp only [hmbf, Bool.false_eq_true, ↓reduceIte, hmbt]
          dsimp only [nextC'] at hih
          refine ⟨⟨hv.1, hnt_s, Or.inr (exactResolve_spec hR.1 hcf),
              isNonTaut_subset hnt_c hsub_n, hih.1⟩,
            by simp; omega, .cons_cons s.side hih.2.2.1, ?_⟩
          rw [getLast?_map_getD_cons_any InputStep.conclusion
            ⟨s.side, s.pivot, exactResolve s.side cur' s.pivot⟩ _ cur']
          cases ss with
          | nil => exact hih.2.2.2
          | cons a as =>
              rw [getLast?_map_getD_cons_any InputStep.conclusion s (a :: as) cur]
              exact hih.2.2.2
        · have hmbt : memBool ⟨s.pivot, false⟩ cur' = false := Bool.eq_false_iff.mpr fun hm =>
            hcf (memBool_eq_true_iff.mp hm)
          have hsub_n : ClauseSubset cur' s.conclusion := fun l hl =>
            (hR.2.2 l).mpr (Or.inr ⟨hsub l hl, fun he => hcf (he ▸ hl)⟩)
          have hih := shrinkInputSteps_spec cur' s.conclusion ss hnt_c hsub_n hv.2.2 hnts' hntc'
          simp only [hmbf, Bool.false_eq_true, ↓reduceIte, hmbt]
          refine ⟨hih.1, by simp; omega, .cons s.side hih.2.2.1, ?_⟩
          cases ss with
          | nil => exact hih.2.2.2
          | cons a as =>
              rw [getLast?_map_getD_cons InputStep.conclusion s a as cur s.conclusion]
              exact hih.2.2.2

/-- Outer semantic cleanup (`η_8 ↦ s(η_8)` in `[And68]` / Appendix A): eliminates all tautologies
outside the induction by slicing past the last tautological intermediate clause. -/
def cleanPseudoSteps {n : Nat} (η : InputDeriv n) : InputDeriv n :=
  match findLastTautSplit? η.top η.steps with
  | none => η
  | some (_, sNext, tail) => ⟨sNext.side, shrinkInputSteps sNext.side sNext.conclusion tail⟩

/-- Soundness and size/multiplicity preservation of `cleanPseudoSteps` whenever `η.final` is
non-tautological. -/
theorem cleanPseudoSteps_spec {n : Nat} {db : List (Clause n)} {η : InputDeriv n}
    (htop : η.top ∈ db) (hpv : pseudoInputStepsValid db η.top η.steps)
    (hnts : ∀ s ∈ η.steps, IsNonTaut s.side) (hfin : IsNonTaut η.final) :
    let ι := cleanPseudoSteps η
    ι.ValidFrom db ∧ ClauseSubset ι.final η.final ∧ ι.len ≤ η.len ∧
    ∀ x, clauseCount x ι.axiomsUsed ≤ clauseCount x η.axiomsUsed := by
  have hfin_eq : ((η.steps.getLast?.map InputStep.conclusion).getD η.top) = η.final := by
    dsimp only [InputDeriv.final]; cases η.steps.getLast? <;> rfl
  have hfin' : IsNonTaut ((η.steps.getLast?.map InputStep.conclusion).getD η.top) :=
    hfin_eq ▸ hfin
  dsimp only [cleanPseudoSteps]
  cases hf : findLastTautSplit? η.top η.steps with
  | none =>
      have hno := findLastTautSplit_none_spec hf hfin'
      have hvalid : inputStepsValid db η.top η.steps := by
        have hstep_ok : ∀ (top : Clause n) (ss : List (InputStep n)),
            pseudoInputStepsValid db top ss → (∀ q ∈ ss, IsNonTaut q.side) →
            (∀ q ∈ ss, IsNonTaut q.conclusion) → inputStepsValid db top ss := by
          intro top ss
          induction ss generalizing top with
          | nil => intro _ _ _; trivial
          | cons s ss ih =>
              intro hpvs hnt_s hnt_c
              exact ⟨hpvs.1, hnt_s s List.mem_cons_self, hpvs.2.1, hnt_c s List.mem_cons_self,
                ih s.conclusion hpvs.2.2 (fun q hq => hnt_s q (List.mem_cons_of_mem _ hq))
                  (fun q hq => hnt_c q (List.mem_cons_of_mem _ hq))⟩
        exact hstep_ok η.top η.steps hpv hnts hno.2
      exact ⟨⟨htop, hno.1, hvalid⟩, clauseSubset_refl _, Nat.le_refl _, fun _ => Nat.le_refl _⟩
  | some res =>
      rcases res with ⟨cTaut, sNext, tail⟩
      obtain ⟨htaut, hmem, hres, hpv_t, hnt_sc, hnt_t, hlt, hsub_s, hfin_t⟩ :=
        findLastTautSplit_some_spec hf hpv hfin'
      have hsub_side := taut_resolve_side_subset htaut hnt_sc hres
      have hnt_side : IsNonTaut sNext.side := by
        have hms : sNext.side ∈ η.steps.map InputStep.side := hsub_s.subset List.mem_cons_self
        obtain ⟨q, hq, heqs⟩ := List.mem_map.mp hms
        rw [← heqs]; exact hnts q hq
      have hnts_t : ∀ q ∈ tail, IsNonTaut q.side := fun q hq => by
        have hms : q.side ∈ η.steps.map InputStep.side :=
          hsub_s.subset (List.mem_cons_of_mem _ (List.mem_map_of_mem hq))
        obtain ⟨q', hq', heqs⟩ := List.mem_map.mp hms
        rw [← heqs]; exact hnts q' hq'
      have hsh := shrinkInputSteps_spec sNext.side sNext.conclusion tail hnt_sc hsub_side hpv_t
        hnts_t hnt_t
      refine ⟨⟨hmem, hnt_side, hsh.1⟩, ?_, by dsimp [InputDeriv.len]; omega, ?_⟩
      · intro l hl
        have hl_eq : (⟨sNext.side, shrinkInputSteps sNext.side sNext.conclusion tail⟩ :
            InputDeriv n).final =
            ((shrinkInputSteps sNext.side sNext.conclusion tail).getLast?.map
              InputStep.conclusion).getD sNext.side := by
          dsimp only [InputDeriv.final]
          cases (shrinkInputSteps sNext.side sNext.conclusion tail).getLast? <;> rfl
        have hl' : l ∈ ((shrinkInputSteps sNext.side sNext.conclusion tail).getLast?.map
            InputStep.conclusion).getD sNext.side := hl_eq ▸ hl
        have hm := hsh.2.2.2 l hl'
        rw [hfin_t] at hm
        exact hfin_eq ▸ hm
      · intro x
        have hsl : List.Sublist
            (sNext.side :: (shrinkInputSteps sNext.side sNext.conclusion tail).map InputStep.side)
            (sNext.side :: tail.map InputStep.side) := .cons_cons _ hsh.2.2.1
        have hcomb := hsl.trans hsub_s
        have hsub2 := List.Sublist.cons η.top hcomb
        exact clauseCount_sublist x hsub2

/-- **`Lemma 3.2` (`[And68, Lemma 5]` / `Lemma A.1` inline):**
Any `ResTree` deriving `c` from `db` of size `L` with at most the root a merge
(`T.childrenNoMerge`) collapses into a valid non-tautological `InputDeriv` deriving `C' ⊆ c`
of length `≤ L`, using at most `T.leaves` as axioms (`clauseCount`). -/
theorem lemma_3_2_tree_root_merge_to_input {n : Nat} {db : List (Clause n)}
    (T : ResTree n) (hv : T.ValidFrom db) (hcnm : T.childrenNoMerge) :
    ∃ ι : InputDeriv n,
      ι.ValidFrom db ∧
      ClauseSubset ι.final T.clause ∧
      ι.len ≤ T.size ∧
      ∀ x, clauseCount x ι.axiomsUsed ≤ clauseCount x T.leaves := by
  obtain ⟨H, E, hplug⟩ := exists_leftmost_leafHole T
  have hE_db : E ∈ db := (resTree_valid_leaves_mem hv E (hplug ▸ leafHole_plug_mem E H)).1
  have hoth_db : ∀ x ∈ H.otherLeaves, x ∈ db := fun x hx =>
    (resTree_valid_leaves_mem hv x (hplug ▸ leafHole_other_mem E H hx)).1
  obtain ⟨η, htop, hpv, hnts, hfin, hlen, hcnt⟩ :=
    lemmaA1_pseudo_ind T.size T (Nat.le_refl _) (resTree_valid_pseudo hv)
      (resTree_valid_isAllNonTaut hv) hcnm H E hplug
  have hpv_db := pseudoInputStepsValid_mono hoth_db hpv
  have hfin_nt : IsNonTaut η.final := isNonTaut_subset (resTree_valid_isNonTaut hv) hfin
  have hclean := cleanPseudoSteps_spec (htop ▸ hE_db) (htop ▸ hpv_db) hnts hfin_nt
  refine ⟨cleanPseudoSteps η, hclean.1, clauseSubset_trans hclean.2.1 hfin,
    Nat.le_trans hclean.2.2.1 hlen, fun x => ?_⟩
  exact Nat.le_trans (hclean.2.2.2 x) (by
    dsimp only [InputDeriv.axiomsUsed]
    rw [clauseCount_cons, htop, hplug, leafHole_leaves_count]
    exact Nat.add_le_add_left (hcnt x) _)

private theorem fin4_exhaust {P : Fin 4 → Prop}
    (h0 : P ⟨0, by decide⟩) (h1 : P ⟨1, by decide⟩)
    (h2 : P ⟨2, by decide⟩) (h3 : P ⟨3, by decide⟩) : ∀ v : Fin 4, P v
  | ⟨0, _⟩ => h0
  | ⟨1, _⟩ => h1
  | ⟨2, _⟩ => h2
  | ⟨3, _⟩ => h3

/-- **`[VLFK23-E6]` Outer-Cleanup Necessity Witness (`n = 4`, 4 Clauses):**
On `F = { {z, x}, {b, ¬x}, {¬b, ¬z}, {z, c} }`:
1. A 3-step `ResTree` (`0` merges) derives `{z, c}` from `F` using leaf `E = {z, x}`.
2. **NO** valid non-tautological `InputDeriv` starting at topmost leaf `top = {z, x}` derives any
   `C' ⊆ {z, c}` (every non-tautological input path freezes at `{z, x}`, `{z, b}`, or `{x, ¬b}`).
3. Outer semantic cleanup (`cleanPseudoSteps` / `η_8 ↦ s(η_8)`) resolves the deadlock by passing
   through tautological `{z, ¬z}` and slicing to `⟨{z, c}, []⟩`. -/
theorem lemmaA1_outer_cleanup_essential_witness :
    let z : Fin 4 := ⟨2, by decide⟩
    let x : Fin 4 := ⟨0, by decide⟩
    let b : Fin 4 := ⟨1, by decide⟩
    let c : Fin 4 := ⟨3, by decide⟩
    let C0 : Clause 4 := [⟨z, true⟩, ⟨x, true⟩]
    let C1 : Clause 4 := [⟨b, true⟩, ⟨x, false⟩]
    let C2 : Clause 4 := [⟨b, false⟩, ⟨z, false⟩]
    let C3 : Clause 4 := [⟨z, true⟩, ⟨c, true⟩]
    let F : CNF 4 := [C0, C1, C2, C3]
    let T : ResTree 4 :=
      .node b (.node x (.leaf C0) (.leaf C1) [⟨z, true⟩, ⟨b, true⟩])
        (.node z (.leaf C2) (.leaf C3) [⟨b, false⟩, ⟨c, true⟩]) C3
    (T.ValidFrom F ∧ T.mergeCount = 0 ∧ T.clause = C3) ∧
    (¬ ∃ ι : InputDeriv 4, ι.ValidFrom F ∧ ι.top = C0 ∧ ClauseSubset ι.final C3) := by
  intro z x b c C0 C1 C2 C3 F T
  have hT_v : T.ValidFrom F := by
    refine ⟨⟨⟨by simp [F], isNonTautBool_iff.mp (by decide)⟩,
      ⟨by simp [F], isNonTautBool_iff.mp (by decide)⟩,
      Or.inl ⟨by decide, by decide, fun l => by
        rcases l with ⟨v, s⟩; revert v; refine fin4_exhaust ?_ ?_ ?_ ?_ <;> (cases s <;> decide)⟩,
      isNonTautBool_iff.mp (by decide)⟩,
      ⟨⟨by simp [F], isNonTautBool_iff.mp (by decide)⟩,
        ⟨by simp [F], isNonTautBool_iff.mp (by decide)⟩,
        Or.inr ⟨by decide, by decide, fun l => by
          rcases l with ⟨v, s⟩; revert v; refine fin4_exhaust ?_ ?_ ?_ ?_ <;> (cases s <;> decide)⟩,
        isNonTautBool_iff.mp (by decide)⟩,
      Or.inl ⟨by decide, by decide, fun l => by
        rcases l with ⟨v, s⟩; revert v; refine fin4_exhaust ?_ ?_ ?_ ?_ <;> (cases s <;> decide)⟩,
      isNonTautBool_iff.mp (by decide)⟩
  refine ⟨⟨hT_v, by decide, rfl⟩, fun ⟨ι, hiv, htop, hsub⟩ => ?_⟩
  let C_zb : Clause 4 := [⟨z, true⟩, ⟨b, true⟩]
  let C_xnb : Clause 4 := [⟨x, true⟩, ⟨b, false⟩]
  let inv : Clause 4 → Prop := fun cl =>
    (∀ l : Lit 4, l ∈ cl ↔ l ∈ C0) ∨ (∀ l : Lit 4, l ∈ cl ↔ l ∈ C_zb) ∨
    (∀ l : Lit 4, l ∈ cl ↔ l ∈ C_xnb)
  have hstep_can : ∀ (A : Clause 4), (A = C0 ∨ A = C_zb ∨ A = C_xnb) →
      ∀ (B : Clause 4), B ∈ F → ∀ (v : Fin 4) (concl : Clause 4),
        IsExactResolveEither A B v concl → IsNonTaut concl → inv concl := by
    intro A hA B hB v
    dsimp only [F, C0, C1, C2, C3, C_zb, C_xnb, z, x, b, c] at hA hB inv ⊢
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hB
    rcases hA with rfl | rfl | rfl <;>
      rcases hB with rfl | rfl | rfl | rfl <;>
      (revert v; refine fin4_exhaust ?_ ?_ ?_ ?_ <;>
       (intro concl hr hnt'; rcases hr with ⟨h1, h2, hiff⟩ | ⟨h1, h2, hiff⟩ <;>
        first
        | (exfalso; revert h1; decide)
        | (exfalso; revert h2; decide)
        | (refine Or.inr (Or.inl fun l => ?_)
           rw [hiff l]; rcases l with ⟨vi, si⟩; revert vi
           refine fin4_exhaust ?_ ?_ ?_ ?_ <;> (cases si <;> decide))
        | (refine Or.inr (Or.inr fun l => ?_)
           rw [hiff l]; rcases l with ⟨vi, si⟩; revert vi
           refine fin4_exhaust ?_ ?_ ?_ ?_ <;> (cases si <;> decide))
        | (exfalso; exact hnt' ⟨⟨0, true⟩, (hiff _).mpr (by decide), (hiff _).mpr (by decide)⟩)
        | (exfalso; exact hnt' ⟨⟨1, true⟩, (hiff _).mpr (by decide), (hiff _).mpr (by decide)⟩)
        | (exfalso; exact hnt' ⟨⟨2, true⟩, (hiff _).mpr (by decide), (hiff _).mpr (by decide)⟩)))
  have hrun : ∀ {cur : Clause 4} {ss : List (InputStep 4)},
      inputStepsValid F cur ss → inv cur → inv ((ss.getLast?.map InputStep.conclusion).getD cur) := by
    intro cur ss
    induction ss generalizing cur with
    | nil => intro _ hc; exact hc
    | cons s rest ih =>
        intro hvs hcur
        rw [getLast?_map_getD_cons_any InputStep.conclusion s rest cur]
        apply ih hvs.2.2.2.2
        have swap : ∀ {A : Clause 4}, (∀ l : Lit 4, l ∈ cur ↔ l ∈ A) →
            IsExactResolveEither cur s.side s.pivot s.conclusion →
            IsExactResolveEither A s.side s.pivot s.conclusion := fun {A} heq hr =>
          hr.imp (fun h => ⟨(heq _).mp h.1, h.2.1, fun l => by rw [h.2.2 l, heq]⟩)
            (fun h => ⟨h.1, (heq _).mp h.2.1, fun l => by rw [h.2.2 l, heq]⟩)
        rcases hcur with heq | heq | heq
        · exact hstep_can C0 (Or.inl rfl) s.side hvs.1 s.pivot s.conclusion
            (swap heq hvs.2.2.1) hvs.2.2.2.1
        · exact hstep_can C_zb (Or.inr (Or.inl rfl)) s.side hvs.1 s.pivot s.conclusion
            (swap heq hvs.2.2.1) hvs.2.2.2.1
        · exact hstep_can C_xnb (Or.inr (Or.inr rfl)) s.side hvs.1 s.pivot s.conclusion
            (swap heq hvs.2.2.1) hvs.2.2.2.1
  have hfin_inv := hrun hiv.2.2 (Or.inl (fun _ => by rw [htop]))
  have hfin_eq : ((ι.steps.getLast?.map InputStep.conclusion).getD ι.top) = ι.final := by
    dsimp only [InputDeriv.final]; cases ι.steps.getLast? <;> rfl
  rw [hfin_eq] at hfin_inv
  rcases hfin_inv with h | h | h
  · exact absurd (hsub ⟨x, true⟩ ((h _).mpr (by decide))) (by decide)
  · exact absurd (hsub ⟨b, true⟩ ((h _).mpr (by decide))) (by decide)
  · exact absurd (hsub ⟨x, true⟩ ((h _).mpr (by decide))) (by decide)

/-- Tree-like Merge Resolution (`[And68]`): an `RML` refutation in which every newly derived
lemma clause (`c ∉ cnf`) has leaf multiplicity at most the number of times it is proved as a
block lemma (each derived lemma used at most once, `[VLFK23-E6]`). -/
structure TreeMergeRefutation {n : Nat} (cnf : CNF n) where
  rml : RMLRefutation cnf
  treeLike : ∀ x : Clause n, x ∉ cnf →
    (rml.deriv.blocks.map (fun b => clauseCount x b.axiomsUsed)).sum ≤
      (rml.deriv.blocks.dropLast.map (fun b => if b.final = x then 1 else 0)).sum

/-- Every `TreeMergeRefutation` is an `RMLRefutation` with `0` overhead. -/
def treeMergeToRML {n : Nat} {cnf : CNF n} (π : TreeMergeRefutation cnf) : RMLRefutation cnf :=
  π.rml

/-- Soundness of `TreeMergeRefutation`. -/
theorem treeMerge_sound {n : Nat} {cnf : CNF n} (π : TreeMergeRefutation cnf) :
    CNF.Unsatisfiable cnf :=
  inputStructRefutation_sound π.rml

/-- Tree-like Merge Resolution packaged as a `CNFProofSystem`. -/
def treeMergeSystem : CNFProofSystem where
  Proof := TreeMergeRefutation
  size := fun π => π.rml.deriv.size
  sound := treeMerge_sound

private def inputStepsHasMergeBool {n : Nat} : Clause n → List (InputStep n) → Bool
  | _, [] => false
  | cur, s :: ss => isMergePremisesBool cur s.side s.pivot || inputStepsHasMergeBool s.conclusion ss

private theorem inputStepsHasMergeBool_iff {n : Nat} :
    ∀ (cur : Clause n) (ss : List (InputStep n)),
      inputStepsHasMergeBool cur ss = true ↔ inputStepsHasMerge cur ss
  | _, [] => ⟨(fun h => by cases h), (fun h => by cases h)⟩
  | cur, s :: ss => by
      dsimp only [inputStepsHasMergeBool, inputStepsHasMerge]
      rw [Bool.or_eq_true, isMergePremisesBool_iff, inputStepsHasMergeBool_iff]

private def splitStepsAtLastMerge {n : Nat} :
    Clause n → List (InputStep n) → List (InputStep n) × List (InputStep n)
  | _, [] => ([], [])
  | _cur, s :: ss =>
      if inputStepsHasMergeBool s.conclusion ss then
        let res := splitStepsAtLastMerge s.conclusion ss
        (s :: res.1, res.2)
      else ([s], ss)

private theorem splitStepsAtLastMerge_spec {n : Nat} {db : List (Clause n)} :
    ∀ (cur : Clause n) (ss : List (InputStep n)),
      inputStepsValid db cur ss → inputStepsHasMerge cur ss →
      let pre := (splitStepsAtLastMerge cur ss).1
      let post := (splitStepsAtLastMerge cur ss).2
      let mid := (pre.getLast?.map InputStep.conclusion).getD cur
      inputStepsValid db cur pre ∧
      inputStepsLastIsMerge cur pre ∧
      IsNonTaut mid ∧
      inputStepsValid db mid post ∧
      ¬ inputStepsHasMerge mid post ∧
      ((post.getLast?.map InputStep.conclusion).getD mid) =
        ((ss.getLast?.map InputStep.conclusion).getD cur) ∧
      pre.length + post.length = ss.length ∧
      pre.map InputStep.side ++ post.map InputStep.side = ss.map InputStep.side
  | _, [], _, hm => by cases hm
  | cur, s :: ss, hv, hm => by
      dsimp only [splitStepsAtLastMerge]
      by_cases htail : inputStepsHasMerge s.conclusion ss
      · have htb : inputStepsHasMergeBool s.conclusion ss = true :=
          (inputStepsHasMergeBool_iff _ _).mpr htail
        have ih := splitStepsAtLastMerge_spec s.conclusion ss hv.2.2.2.2 htail
        simp only [htb, ↓reduceIte]
        have hpre_ne : (splitStepsAtLastMerge s.conclusion ss).1 ≠ [] := by
          intro he
          have hlast := ih.2.1
          rw [he] at hlast; cases hlast
        have hmid_eq : ((s :: (splitStepsAtLastMerge s.conclusion ss).1).getLast?.map
            InputStep.conclusion).getD cur =
            (((splitStepsAtLastMerge s.conclusion ss).1).getLast?.map
              InputStep.conclusion).getD s.conclusion := by
          cases hpe : (splitStepsAtLastMerge s.conclusion ss).1 with
          | nil => exact absurd hpe hpre_ne
          | cons a as => exact getLast?_map_getD_cons InputStep.conclusion s a as cur s.conclusion
        refine ⟨⟨hv.1, hv.2.1, hv.2.2.1, hv.2.2.2.1, ih.1⟩, ?_, ?_, ?_, ?_, ?_,
          (by have h7 := ih.2.2.2.2.2.2.1; simp; omega), by simp [ih.2.2.2.2.2.2.2]⟩
        · cases hpe : (splitStepsAtLastMerge s.conclusion ss).1 with
          | nil => exact absurd hpe hpre_ne
          | cons a as =>
              have h21 := ih.2.1
              rw [hpe] at h21
              exact h21
        · rw [hmid_eq]; exact ih.2.2.1
        · rw [hmid_eq]; exact ih.2.2.2.1
        · rw [hmid_eq]; exact ih.2.2.2.2.1
        · rw [hmid_eq, ih.2.2.2.2.2.1]
          cases ss with
          | nil => cases htail
          | cons a as =>
              exact (getLast?_map_getD_cons InputStep.conclusion s a as cur s.conclusion).symm
      · have htb : inputStepsHasMergeBool s.conclusion ss = false := Bool.eq_false_iff.mpr fun h =>
          htail ((inputStepsHasMergeBool_iff _ _).mp h)
        have hmp : IsMergePremises cur s.side s.pivot := by
          rcases hm with h | h
          · exact h
          · exact absurd h htail
        simp only [htb, Bool.false_eq_true, ↓reduceIte]
        refine ⟨⟨hv.1, hv.2.1, hv.2.2.1, hv.2.2.2.1, trivial⟩, hmp, hv.2.2.2.1, hv.2.2.2.2,
          htail, ?_, by simp; omega, rfl⟩
        cases ss with
        | nil => rfl
        | cons a as =>
            exact (getLast?_map_getD_cons InputStep.conclusion s a as cur s.conclusion).symm

private def inputDerivToResTreeAux {n : Nat} : ResTree n → List (InputStep n) → ResTree n
  | curTree, [] => curTree
  | curTree, s :: ss =>
      inputDerivToResTreeAux (.node s.pivot curTree (.leaf s.side) s.conclusion) ss

private theorem inputDerivToResTreeAux_spec {n : Nat} {db : List (Clause n)} :
    ∀ (curTree : ResTree n) (ss : List (InputStep n)),
      curTree.ValidFrom db → curTree.mergeCount = 0 →
      inputStepsValid db curTree.clause ss → ¬ inputStepsHasMerge curTree.clause ss →
      let T := inputDerivToResTreeAux curTree ss
      T.ValidFrom db ∧ T.mergeCount = 0 ∧
      T.clause = (ss.getLast?.map InputStep.conclusion).getD curTree.clause ∧
      T.size = curTree.size + ss.length ∧
      ∀ x, clauseCount x T.leaves =
        clauseCount x curTree.leaves + clauseCount x (ss.map InputStep.side)
  | curTree, [], htv, hmc, _, _ =>
      ⟨htv, hmc, rfl, rfl, fun _ => by simp [inputDerivToResTreeAux, clauseCount_nil]⟩
  | curTree, s :: ss, htv, hmc, hv, hnom => by
      dsimp only [inputDerivToResTreeAux]
      have hnotm : ¬ IsMergePremises curTree.clause s.side s.pivot := fun h => hnom (Or.inl h)
      have hnom' : ¬ inputStepsHasMerge s.conclusion ss := fun h => hnom (Or.inr h)
      have hnxt_v : (ResTree.node s.pivot curTree (.leaf s.side) s.conclusion).ValidFrom db :=
        ⟨htv, ⟨hv.1, hv.2.1⟩, hv.2.2.1, hv.2.2.2.1⟩
      have hnxt_mc :
          (ResTree.node s.pivot curTree (.leaf s.side) s.conclusion).mergeCount = 0 := by
        dsimp only [ResTree.mergeCount]
        have hbf : isMergePremisesBool curTree.clause s.side s.pivot = false :=
          Bool.eq_false_iff.mpr fun h => hnotm (isMergePremisesBool_iff.mp h)
        change curTree.mergeCount + 0 +
          (if isMergePremisesBool curTree.clause s.side s.pivot then 1 else 0) = 0
        rw [hmc, hbf]; rfl
      have ih := inputDerivToResTreeAux_spec (.node s.pivot curTree (.leaf s.side) s.conclusion) ss
        hnxt_v hnxt_mc hv.2.2.2.2 hnom'
      refine ⟨ih.1, ih.2.1, ?_, by dsimp [ResTree.size] at ih; simp; omega, ?_⟩
      · cases ss with
        | nil => exact ih.2.2.1
        | cons a as =>
            rw [ih.2.2.1]
            exact (getLast?_map_getD_cons InputStep.conclusion s a as curTree.clause s.conclusion).symm
      · intro x; rw [ih.2.2.2.2 x]
        simp only [ResTree.leaves, List.map_cons, clauseCount_append, clauseCount_cons, clauseCount_nil]
        omega

private inductive ResHole (n : Nat) where
  | hole
  | left (pivot : Fin n) (L : ResHole n) (R : ResTree n) (c : Clause n)
  | right (pivot : Fin n) (L : ResTree n) (R : ResHole n) (c : Clause n)

private def ResHole.plug {n : Nat} : ResHole n → ResTree n → ResTree n
  | .hole, T => T
  | .left v L R c, T => .node v (L.plug T) R c
  | .right v L R c, T => .node v L (R.plug T) c

private def ResHole.otherLeaves {n : Nat} : ResHole n → List (Clause n)
  | .hole => []
  | .left _ L R _ => L.otherLeaves ++ R.leaves
  | .right _ L R _ => L.leaves ++ R.otherLeaves

private theorem resHole_leaves_count {n : Nat} (x : Clause n) (ψ : ResTree n) :
    ∀ (H : ResHole n),
      clauseCount x (H.plug ψ).leaves = clauseCount x ψ.leaves + clauseCount x H.otherLeaves
  | .hole => by simp [ResHole.plug, ResHole.otherLeaves, clauseCount_nil]
  | .left _ L R _ => by
      simp only [ResHole.plug, ResHole.otherLeaves, ResTree.leaves, clauseCount_append,
        resHole_leaves_count x ψ L, Nat.add_assoc]
  | .right _ L R _ => by
      simp only [ResHole.plug, ResHole.otherLeaves, ResTree.leaves, clauseCount_append,
        resHole_leaves_count x ψ R]
      omega

private theorem exists_min_merge_hole {n : Nat} :
    ∀ (T : ResTree n), 0 < T.mergeCount →
      ∃ (H : ResHole n) (ψ : ResTree n), T = H.plug ψ ∧ 0 < ψ.mergeCount ∧ ψ.childrenNoMerge
  | .leaf _, hm => by cases hm
  | .node v L R c, hm => by
      by_cases hL : 0 < L.mergeCount
      · obtain ⟨HL, ψ, hLp, hpos, hcnm⟩ := exists_min_merge_hole L hL
        exact ⟨.left v HL R c, ψ, by dsimp [ResHole.plug]; rw [← hLp], hpos, hcnm⟩
      · by_cases hR : 0 < R.mergeCount
        · obtain ⟨HR, ψ, hRp, hpos, hcnm⟩ := exists_min_merge_hole R hR
          exact ⟨.right v L HR c, ψ, by dsimp [ResHole.plug]; rw [← hRp], hpos, hcnm⟩
        · exact ⟨.hole, .node v L R c, rfl, hm, by omega, by omega⟩

private def ResHole.prunePlug {n : Nat} : ResHole n → ResTree n → ResTree n → ResTree n
  | .hole, _, Rnew => Rnew
  | .left v HL R _, ψ, Rnew =>
      let L' := HL.prunePlug ψ Rnew
      if memBool ⟨v, false⟩ R.clause then
        if memBool ⟨v, true⟩ L'.clause then .node v L' R (exactResolve L'.clause R.clause v) else L'
      else
        if memBool ⟨v, false⟩ L'.clause then .node v L' R (exactResolve R.clause L'.clause v) else L'
  | .right v L HR _, ψ, Rnew =>
      let R' := HR.prunePlug ψ Rnew
      if memBool ⟨v, false⟩ R'.clause then
        if memBool ⟨v, true⟩ L.clause then .node v L R' (exactResolve L.clause R'.clause v) else R'
      else
        if memBool ⟨v, true⟩ R'.clause then .node v L R' (exactResolve R'.clause L.clause v) else R'

private theorem mergeBool_mono_left {n : Nat} {A' A B : Clause n} {v : Fin n}
    (hsub : ClauseSubset A' A) (hm : isMergePremisesBool A' B v = true) :
    isMergePremisesBool A B v = true := by
  obtain ⟨l, h1, h2, ht, hf⟩ := isMergePremisesBool_iff.mp hm
  exact isMergePremisesBool_iff.mpr ⟨l, hsub l h1, h2, ht, hf⟩

private theorem pruneStep_spec {n : Nat} {db : List (Clause n)} {A B A' : ResTree n} {v : Fin n}
    {c : Clause n} (hBv : B.ValidFrom db) (hA'v : A'.ValidFrom db)
    (hres : IsExactResolveEither A.clause B.clause v c) (hntc : IsNonTaut c)
    (hsub : ClauseSubset A'.clause A.clause) (hmc_lt : A'.mergeCount < A.mergeCount)
    (T' : ResTree n)
    (hT'_eq : T' = if memBool ⟨v, false⟩ B.clause then
      if memBool ⟨v, true⟩ A'.clause then .node v A' B (exactResolve A'.clause B.clause v) else A'
    else
      if memBool ⟨v, false⟩ A'.clause then .node v A' B (exactResolve B.clause A'.clause v) else A') :
    T'.ValidFrom db ∧
    T'.mergeCount < A.mergeCount + B.mergeCount +
      (if isMergePremisesBool A.clause B.clause v then 1 else 0) ∧
    ClauseSubset T'.clause c ∧
    T'.size ≤ A'.size + B.size + 1 ∧
    ∀ x, clauseCount x T'.leaves ≤ clauseCount x A'.leaves + clauseCount x B.leaves := by
  have hntB := resTree_valid_isNonTaut hBv
  by_cases hBf : (⟨v, false⟩ : Lit n) ∈ B.clause
  · have hmBf : memBool ⟨v, false⟩ B.clause = true := memBool_eq_true_iff.mpr hBf
    have hL : IsExactResolve A.clause B.clause v c := by
      rcases hres with h | h <;> [exact h; exact absurd ⟨⟨v, true⟩, h.1, hBf⟩ hntB]
    by_cases hA't : (⟨v, true⟩ : Lit n) ∈ A'.clause
    · have hmA't : memBool ⟨v, true⟩ A'.clause = true := memBool_eq_true_iff.mpr hA't
      have hT : T' = .node v A' B (exactResolve A'.clause B.clause v) := by
        simpa [hmBf, hmA't] using hT'_eq
      rw [hT]
      have hsub_c : ClauseSubset (exactResolve A'.clause B.clause v) c := fun l hl => by
        rw [mem_exactResolve] at hl; rw [hL.2.2 l]
        exact hl.imp (fun ⟨h1, hne⟩ => ⟨hsub l h1, hne⟩) id
      have hmerge_le : (if isMergePremisesBool A'.clause B.clause v then 1 else 0) ≤
          if isMergePremisesBool A.clause B.clause v then 1 else 0 := by
        split_ifs with h1 h2
        · exact Nat.le_refl _
        · exact absurd (mergeBool_mono_left hsub h1) h2
        · exact Nat.zero_le _
        · exact Nat.le_refl _
      refine ⟨⟨hA'v, hBv, Or.inl (exactResolve_spec hA't hBf), isNonTaut_subset hntc hsub_c⟩,
        by dsimp [ResTree.mergeCount]; omega, hsub_c, by dsimp [ResTree.size]; omega,
        fun _ => by dsimp [ResTree.leaves]; rw [clauseCount_append]⟩
    · have hmA't : memBool ⟨v, true⟩ A'.clause = false := Bool.eq_false_iff.mpr fun hm =>
        hA't (memBool_eq_true_iff.mp hm)
      have hT : T' = A' := by simpa [hmBf, hmA't] using hT'_eq
      rw [hT]
      have hsub_c : ClauseSubset A'.clause c := fun l hl =>
        (hL.2.2 l).mpr (Or.inl ⟨hsub l hl, fun he => hA't (he ▸ hl)⟩)
      exact ⟨hA'v, by omega, hsub_c, by omega, fun _ => Nat.le_add_right _ _⟩
  · have hmBf : memBool ⟨v, false⟩ B.clause = false := Bool.eq_false_iff.mpr fun hm =>
      hBf (memBool_eq_true_iff.mp hm)
    have hR : IsExactResolve B.clause A.clause v c := by
      rcases hres with h | h <;> [exact absurd h.2.1 hBf; exact h]
    by_cases hA'f : (⟨v, false⟩ : Lit n) ∈ A'.clause
    · have hmA'f : memBool ⟨v, false⟩ A'.clause = true := memBool_eq_true_iff.mpr hA'f
      have hT : T' = .node v A' B (exactResolve B.clause A'.clause v) := by
        simpa [hmBf, hmA'f] using hT'_eq
      rw [hT]
      have hsub_c : ClauseSubset (exactResolve B.clause A'.clause v) c := fun l hl => by
        rw [mem_exactResolve] at hl; rw [hR.2.2 l]
        exact hl.imp id (fun ⟨h2, hne⟩ => ⟨hsub l h2, hne⟩)
      have hmerge_le : (if isMergePremisesBool A'.clause B.clause v then 1 else 0) ≤
          if isMergePremisesBool A.clause B.clause v then 1 else 0 := by
        split_ifs with h1 h2
        · exact Nat.le_refl _
        · exact absurd (mergeBool_mono_left hsub h1) h2
        · exact Nat.zero_le _
        · exact Nat.le_refl _
      refine ⟨⟨hA'v, hBv, Or.inr (exactResolve_spec hR.1 hA'f), isNonTaut_subset hntc hsub_c⟩,
        by dsimp [ResTree.mergeCount]; omega, hsub_c, by dsimp [ResTree.size]; omega,
        fun _ => by dsimp [ResTree.leaves]; rw [clauseCount_append]⟩
    · have hmA'f : memBool ⟨v, false⟩ A'.clause = false := Bool.eq_false_iff.mpr fun hm =>
        hA'f (memBool_eq_true_iff.mp hm)
      have hT : T' = A' := by simpa [hmBf, hmA'f] using hT'_eq
      rw [hT]
      have hsub_c : ClauseSubset A'.clause c := fun l hl =>
        (hR.2.2 l).mpr (Or.inr ⟨hsub l hl, fun he => hA'f (he ▸ hl)⟩)
      exact ⟨hA'v, by omega, hsub_c, by omega, fun _ => Nat.le_add_right _ _⟩

private theorem resHole_prunePlug_spec {n : Nat} {db : List (Clause n)} (ψ Rnew : ResTree n) :
    ∀ (H : ResHole n),
      (H.plug ψ).ValidFrom db → Rnew.ValidFrom db → Rnew.mergeCount = 0 →
      0 < ψ.mergeCount → ClauseSubset Rnew.clause ψ.clause →
      let T' := H.prunePlug ψ Rnew
      T'.ValidFrom db ∧
      T'.mergeCount < (H.plug ψ).mergeCount ∧
      ClauseSubset T'.clause (H.plug ψ).clause ∧
      T'.size + ψ.size ≤ (H.plug ψ).size + Rnew.size ∧
      ∀ x, clauseCount x T'.leaves ≤ clauseCount x Rnew.leaves + clauseCount x H.otherLeaves
  | .hole, _, hRv, hRmc, hψpos, hsub => by
      dsimp only [ResHole.prunePlug, ResHole.plug, ResHole.otherLeaves]
      exact ⟨hRv, hRmc ▸ hψpos, hsub, Nat.add_comm _ _ ▸ Nat.le_refl _,
        fun _ => by simp [clauseCount_nil]⟩
  | .left v HL R c, hpv, hRv, hRmc, hψpos, hsub => by
      have ih := resHole_prunePlug_spec ψ Rnew HL hpv.1 hRv hRmc hψpos hsub
      have hp := pruneStep_spec hpv.2.1 ih.1 hpv.2.2.1 hpv.2.2.2 ih.2.2.1 ih.2.1 _ rfl
      dsimp only [ResHole.prunePlug]
      refine ⟨hp.1, ?_, hp.2.2.1, ?_, fun x => ?_⟩
      · dsimp only [ResHole.plug, ResTree.mergeCount]; exact hp.2.1
      · dsimp only [ResHole.plug, ResTree.size] at *; omega
      · have hx := hp.2.2.2.2 x; have hihx := ih.2.2.2.2 x
        simp only [ResHole.otherLeaves, clauseCount_append]; omega
  | .right v L HR c, hpv, hRv, hRmc, hψpos, hsub => by
      have ih := resHole_prunePlug_spec ψ Rnew HR hpv.2.1 hRv hRmc hψpos hsub
      let A := HR.plug ψ
      let A' := HR.prunePlug ψ Rnew
      have hntL := resTree_valid_isNonTaut hpv.1
      have hspecR : ∀ (T' : ResTree n), T' = ResHole.prunePlug (.right v L HR c) ψ Rnew →
          T'.ValidFrom db ∧ T'.mergeCount < L.mergeCount + A.mergeCount +
            (if isMergePremisesBool L.clause A.clause v then 1 else 0) ∧
          ClauseSubset T'.clause c ∧ T'.size ≤ L.size + A'.size + 1 ∧
          ∀ x, clauseCount x T'.leaves ≤ clauseCount x L.leaves + clauseCount x A'.leaves := by
        intro T' hT'
        dsimp only [ResHole.prunePlug] at hT'
        by_cases hA'f : (⟨v, false⟩ : Lit n) ∈ A'.clause
        · have hAf : (⟨v, false⟩ : Lit n) ∈ A.clause := ih.2.2.1 _ hA'f
          have hL_ex : IsExactResolve L.clause A.clause v c := by
            rcases hpv.2.2.1 with h | h
            · exact h
            · exact absurd ⟨⟨v, true⟩, h.1, hAf⟩ (resTree_valid_isNonTaut hpv.2.1)
          have hm1 : memBool ⟨v, false⟩ (HR.prunePlug ψ Rnew).clause = true :=
            memBool_eq_true_iff.mpr hA'f
          have hm2 : memBool ⟨v, true⟩ L.clause = true := memBool_eq_true_iff.mpr hL_ex.1
          rw [hT']; simp only [hm1, hm2, ↓reduceIte]
          have hsub_c : ClauseSubset (exactResolve L.clause A'.clause v) c := fun l hl => by
            rw [mem_exactResolve] at hl; rw [hL_ex.2.2 l]
            exact hl.imp id (fun ⟨h2, hne⟩ => ⟨ih.2.2.1 l h2, hne⟩)
          have hmg : (if isMergePremisesBool L.clause A'.clause v then 1 else 0) ≤
              if isMergePremisesBool L.clause A.clause v then 1 else 0 := by
            split_ifs with h1 h2
            · exact Nat.le_refl _
            · obtain ⟨l, hl1, hl2, ht, hf⟩ := isMergePremisesBool_iff.mp h1
              exact absurd (isMergePremisesBool_iff.mpr ⟨l, hl1, ih.2.2.1 l hl2, ht, hf⟩) h2
            · exact Nat.zero_le _
            · exact Nat.le_refl _
          refine ⟨⟨hpv.1, ih.1, Or.inl (exactResolve_spec hL_ex.1 hA'f),
              isNonTaut_subset hpv.2.2.2 hsub_c⟩,
            by dsimp only [A, A', ResTree.mergeCount] at ih hmg ⊢; omega, hsub_c,
            by dsimp only [A, A', ResTree.size] at ih ⊢; omega,
            fun _ => by dsimp [A', ResTree.leaves]; rw [clauseCount_append]⟩
        · have hm1 : memBool ⟨v, false⟩ (HR.prunePlug ψ Rnew).clause = false :=
            Bool.eq_false_iff.mpr fun hm => hA'f (memBool_eq_true_iff.mp hm)
          by_cases hA't : (⟨v, true⟩ : Lit n) ∈ A'.clause
          · have hAt : (⟨v, true⟩ : Lit n) ∈ A.clause := ih.2.2.1 _ hA't
            have hR_ex : IsExactResolve A.clause L.clause v c := by
              rcases hpv.2.2.1 with h | h
              · exact absurd ⟨⟨v, true⟩, hAt, h.2.1⟩ (resTree_valid_isNonTaut hpv.2.1)
              · exact h
            have hm2 : memBool ⟨v, true⟩ (HR.prunePlug ψ Rnew).clause = true :=
              memBool_eq_true_iff.mpr hA't
            rw [hT']; simp only [hm1, Bool.false_eq_true, ↓reduceIte, hm2]
            have hsub_c : ClauseSubset (exactResolve A'.clause L.clause v) c := fun l hl => by
              rw [mem_exactResolve] at hl; rw [hR_ex.2.2 l]
              exact hl.imp (fun ⟨h1, hne⟩ => ⟨ih.2.2.1 l h1, hne⟩) id
            have hmg : (if isMergePremisesBool L.clause A'.clause v then 1 else 0) ≤
                if isMergePremisesBool L.clause A.clause v then 1 else 0 := by
              split_ifs with h1 h2
              · exact Nat.le_refl _
              · obtain ⟨l, hl1, hl2, ht, hf⟩ := isMergePremisesBool_iff.mp h1
                exact absurd (isMergePremisesBool_iff.mpr ⟨l, hl1, ih.2.2.1 l hl2, ht, hf⟩) h2
              · exact Nat.zero_le _
              · exact Nat.le_refl _
            refine ⟨⟨hpv.1, ih.1, Or.inr (exactResolve_spec hA't hR_ex.2.1),
                isNonTaut_subset hpv.2.2.2 hsub_c⟩,
              by dsimp only [A, A', ResTree.mergeCount] at ih hmg ⊢; omega, hsub_c,
              by dsimp only [A, A', ResTree.size] at ih ⊢; omega,
              fun _ => by dsimp [A', ResTree.leaves]; rw [clauseCount_append]⟩
          · have hm2 : memBool ⟨v, true⟩ (HR.prunePlug ψ Rnew).clause = false :=
              Bool.eq_false_iff.mpr fun hm => hA't (memBool_eq_true_iff.mp hm)
            rw [hT']; simp only [hm1, Bool.false_eq_true, ↓reduceIte, hm2]
            have hsub_c : ClauseSubset A'.clause c := fun l hl => by
              rcases hpv.2.2.1 with h | h
              · exact (h.2.2 l).mpr (Or.inr ⟨ih.2.2.1 l hl, fun he => hA'f (he ▸ hl)⟩)
              · exact (h.2.2 l).mpr (Or.inl ⟨ih.2.2.1 l hl, fun he => hA't (he ▸ hl)⟩)
            exact ⟨ih.1, by dsimp only [A, A', ResTree.mergeCount] at ih ⊢; omega, hsub_c,
              by dsimp only [A, A', ResTree.size] at ih ⊢; omega, fun _ => Nat.le_add_left _ _⟩
      obtain ⟨h1, h2, h3, h4, h5⟩ := hspecR _ rfl
      dsimp only [A, A'] at h2 h4
      refine ⟨h1, h2, h3, by dsimp [ResHole.plug, ResTree.size] at *; omega, fun x => ?_⟩
      have h5x := h5 x; have ihx := ih.2.2.2.2 x
      dsimp only [A, A'] at h5x
      simp only [ResHole.otherLeaves, clauseCount_append]; omega

private theorem theoremA2_aux :
    ∀ (m : Nat) {n : Nat} (db : List (Clause n)) (T : ResTree n),
      T.mergeCount ≤ m → T.ValidFrom db →
      ∃ bs : List (InputDeriv n), ∃ hne : bs ≠ [],
        inputStructBlocksValid RMLAdmissible db bs ∧
        ClauseSubset (bs.getLast hne).final T.clause ∧
        (bs.map InputDeriv.len).sum ≤ T.size ∧
        ∀ x : Clause n,
          (bs.map (fun b => clauseCount x b.axiomsUsed)).sum ≤
            clauseCount x T.leaves + (bs.dropLast.map (fun b => if b.final = x then 1 else 0)).sum
  | m, n, db, T, hmc, hv => by
      by_cases hpos : 0 < T.mergeCount
      · cases m with
        | zero => omega
        | succ m' =>
            obtain ⟨H, ψ, rfl, hψpos, hψcnm⟩ := exists_min_merge_hole T hpos
            have hψv : ψ.ValidFrom db := by
              clear hmc hpos hψpos hψcnm
              induction H with
              | hole => exact hv
              | left _ HL _ _ ih => exact ih hv.1
              | right _ _ HR _ ih => exact ih hv.2.1
            obtain ⟨ψ₀, hψ0_v, hψ0_fin, hψ0_len, hψ0_cnt⟩ :=
              lemma_3_2_tree_root_merge_to_input ψ hψv hψcnm
            by_cases hm_bool : inputStepsHasMergeBool ψ₀.top ψ₀.steps = true
            · have hψ0_hm := (inputStepsHasMergeBool_iff _ _).mp hm_bool
              have hsp := splitStepsAtLastMerge_spec ψ₀.top ψ₀.steps hψ0_v.2.2 hψ0_hm
              let pre := (splitStepsAtLastMerge ψ₀.top ψ₀.steps).1
              let post := (splitStepsAtLastMerge ψ₀.top ψ₀.steps).2
              let ω₀ : InputDeriv n := ⟨ψ₀.top, pre⟩
              let D := ω₀.final
              have hD_eq : ((pre.getLast?.map InputStep.conclusion).getD ψ₀.top) = D := by
                dsimp only [D, ω₀, InputDeriv.final]; cases pre.getLast? <;> rfl
              have hω0_v : ω₀.ValidFrom db := ⟨hψ0_v.1, hψ0_v.2.1, hsp.1⟩
              have hD_nt : IsNonTaut D := hD_eq ▸ hsp.2.2.1
              have hdb' : ∀ c ∈ db, c ∈ db ++ [D] := fun _ hc => List.mem_append_left _ hc
              let curT : ResTree n := .leaf D
              let Rnew := inputDerivToResTreeAux curT post
              have hRn := inputDerivToResTreeAux_spec curT post
                ⟨List.mem_append_right _ List.mem_cons_self, hD_nt⟩ rfl
                (inputStepsValid_mono hdb' (by
                  dsimp only [curT, ResTree.clause]; exact hD_eq ▸ hsp.2.2.2.1))
                (by dsimp only [curT, ResTree.clause]; exact hD_eq ▸ hsp.2.2.2.2.1)
              have hRn_fin : ClauseSubset Rnew.clause ψ.clause := by
                rw [hRn.2.2.1] at *
                intro l hl
                dsimp only [curT, ResTree.clause] at hl
                have heq_f : ((post.getLast?.map InputStep.conclusion).getD D) = ψ₀.final := by
                  have hsp_f := hsp.2.2.2.2.2.1
                  rw [hD_eq] at hsp_f
                  rw [hsp_f]
                  dsimp only [InputDeriv.final]; cases ψ₀.steps.getLast? <;> rfl
                rw [heq_f] at hl; exact hψ0_fin l hl
              have hH_v' : (H.plug ψ).ValidFrom (db ++ [D]) := resTree_valid_mono hdb' hv
              have hpr := resHole_prunePlug_spec ψ Rnew H hH_v' hRn.1 hRn.2.1 hψpos hRn_fin
              let η' := H.prunePlug ψ Rnew
              have hη'_mc : η'.mergeCount ≤ m' := by
                have := hpr.2.1; dsimp only [η']; omega
              obtain ⟨bs', hne', hbsv', hfin', hlen', hcnt'⟩ :=
                theoremA2_aux m' (db ++ [D]) η' hη'_mc hpr.1
              dsimp only [η'] at hlen' hcnt'
              cases bs' with
              | nil => exact absurd rfl hne'
              | cons ι' rest =>
                  refine ⟨ω₀ :: ι' :: rest, List.cons_ne_nil _ _, ⟨hω0_v, hsp.2.1, hbsv'⟩,
                    clauseSubset_trans hfin' hpr.2.2.1, ?_, ?_⟩
                  · have hRnew_sz : Rnew.size = post.length := by
                      rw [hRn.2.2.2.1]; dsimp only [curT, ResTree.size]; exact Nat.zero_add _
                    have hsp_len : pre.length + post.length = ψ₀.steps.length :=
                      hsp.2.2.2.2.2.2.1
                    have hsum_len : ω₀.len + Rnew.size ≤ ψ.size := by
                      dsimp only [ω₀, InputDeriv.len]
                      dsimp only [InputDeriv.len] at hψ0_len
                      omega
                    have hpr_sz := hpr.2.2.2.1
                    simp only [List.map_cons, List.sum_cons] at hlen' ⊢
                    omega
                  · intro x
                    have hsum_cnt :
                        clauseCount x ω₀.axiomsUsed + clauseCount x (post.map InputStep.side) =
                        clauseCount x ψ₀.axiomsUsed := by
                      dsimp only [ω₀, InputDeriv.axiomsUsed]
                      rw [clauseCount_cons, clauseCount_cons, Nat.add_assoc, ← clauseCount_append,
                        hsp.2.2.2.2.2.2.2]
                    have hRn_lv := hRn.2.2.2.2 x
                    have hpr_lv := hpr.2.2.2.2 x
                    have hH_lv := resHole_leaves_count x ψ H
                    have hψ_cx := hψ0_cnt x
                    have hx' := hcnt' x
                    dsimp only [curT, ResTree.leaves] at hRn_lv
                    rw [clauseCount_cons, clauseCount_nil] at hRn_lv
                    dsimp only [D] at hRn_lv
                    rw [hRn_lv] at hpr_lv
                    have hdrop : (ω₀ :: ι' :: rest).dropLast = ω₀ :: (ι' :: rest).dropLast := rfl
                    rw [hdrop]
                    simp only [List.map_cons, List.sum_cons] at hx' ⊢
                    omega
            · have hnom : ¬ inputStepsHasMerge ψ₀.top ψ₀.steps := fun h =>
                absurd ((inputStepsHasMergeBool_iff _ _).mpr h) hm_bool
              let Rnew := inputDerivToResTreeAux (.leaf ψ₀.top) ψ₀.steps
              have hRn := inputDerivToResTreeAux_spec (.leaf ψ₀.top) ψ₀.steps
                ⟨hψ0_v.1, hψ0_v.2.1⟩ rfl hψ0_v.2.2 hnom
              have hRn_fin : ClauseSubset Rnew.clause ψ.clause := by
                have heqf : Rnew.clause = ψ₀.final := by
                  rw [hRn.2.2.1]; dsimp [InputDeriv.final]; cases ψ₀.steps.getLast? <;> rfl
                rwa [heqf]
              have hpr := resHole_prunePlug_spec ψ Rnew H hv hRn.1 hRn.2.1 hψpos hRn_fin
              let η' := H.prunePlug ψ Rnew
              have hη'_mc : η'.mergeCount ≤ m' := by
                have := hpr.2.1; dsimp only [η']; omega
              obtain ⟨bs', hne', hbsv', hfin', hlen', hcnt'⟩ :=
                theoremA2_aux m' db η' hη'_mc hpr.1
              dsimp only [η'] at hlen' hcnt'
              refine ⟨bs', hne', hbsv', clauseSubset_trans hfin' hpr.2.2.1, ?_, fun x => ?_⟩
              · have hR_sz : Rnew.size ≤ ψ.size := by
                  rw [hRn.2.2.2.1]; dsimp only [ResTree.size, InputDeriv.len] at hψ0_len ⊢; omega
                have hpr_sz := hpr.2.2.2.1; omega
              · have hRn_lv := hRn.2.2.2.2 x
                have hpr_lv := hpr.2.2.2.2 x
                have hH_lv := resHole_leaves_count x ψ H
                have hψ_cx := hψ0_cnt x
                have hx' := hcnt' x
                dsimp only [ResTree.leaves, InputDeriv.axiomsUsed] at hRn_lv hψ_cx
                rw [clauseCount_cons, clauseCount_nil] at hRn_lv
                rw [clauseCount_cons] at hψ_cx
                rw [hRn_lv] at hpr_lv
                omega
      · have hmc0 : T.mergeCount = 0 := by omega
        have hcnm : T.childrenNoMerge := by
          cases T with
          | leaf _ => trivial
          | node _ L R _ => simp [ResTree.mergeCount] at hmc0; exact ⟨by omega, by omega⟩
        obtain ⟨ι, hiv, hfin, hlen, hcnt⟩ := lemma_3_2_tree_root_merge_to_input T hv hcnm
        exact ⟨[ι], List.cons_ne_nil _ _, hiv, hfin, by simpa using hlen,
          fun x => by simp [List.dropLast]; exact hcnt x⟩

/-- **`Theorem 3.3` (`[And68, Theorem 1]` / `Theorem A.2` inline):**
Every `TreeResRefutation cnf` of size `L` (`ResTree`) compiles constructively into a
`TreeMergeRefutation cnf` (`RMLRefutation` with leaf multiplicity `≤` block derivations) of total
length `≤ L`, including the `0`-merge base case. -/
theorem theorem_3_3_treeRes_to_treeMerge {n : Nat} {cnf : CNF n} (π : TreeResRefutation cnf) :
    ∃ π' : TreeMergeRefutation cnf, π'.rml.deriv.size ≤ π.tree.size := by
  obtain ⟨bs, hne, hbsv, hfin, hlen, hcnt⟩ :=
    theoremA2_aux π.tree.mergeCount cnf π.tree (Nat.le_refl _) π.valid
  have hnil : (bs.getLast hne).final = [] := by
    cases hcl : (bs.getLast hne).final with
    | nil => rfl
    | cons x _ =>
        have hx := hfin x (hcl ▸ List.mem_cons_self)
        rw [π.refuted] at hx; cases hx
  have htreeLike : ∀ x : Clause n, x ∉ cnf →
      (bs.map (fun b => clauseCount x b.axiomsUsed)).sum ≤
        (bs.dropLast.map (fun b => if b.final = x then 1 else 0)).sum := by
    intro x hx
    have hc0 : clauseCount x π.tree.leaves = 0 := by
      cases hnz : clauseCount x π.tree.leaves with
      | zero => rfl
      | succ k =>
          have hmem : 0 < clauseCount x π.tree.leaves := by omega
          obtain ⟨y, hy, he⟩ := List.countP_pos_iff.mp hmem
          have hxy : y = x := of_decide_eq_true he
          exact absurd (hxy ▸ (resTree_valid_leaves_mem π.valid y hy).1) hx
    have hcx := hcnt x
    rw [hc0, Nat.zero_add] at hcx
    exact hcx
  exact ⟨⟨⟨⟨bs⟩, hne, hbsv, hnil⟩, htreeLike⟩, hlen⟩

/-- Polynomial simulation of `treeResSystem` by `treeMergeSystem` (hence by `rmlSystem`). -/
theorem treeMerge_p_simulates_treeRes : PSimulates treeMergeSystem treeResSystem := by
  refine ⟨1, 1, fun {n cnf} π => ?_⟩
  obtain ⟨π', hsz⟩ := theorem_3_3_treeRes_to_treeMerge π
  refine ⟨π', Nat.le_trans hsz ?_⟩
  show π.tree.size ≤ 1 * (π.tree.size + cnfSize cnf + n + 2) ^ 1
  rw [Nat.pow_one, Nat.one_mul]; omega

end PNP.MergeResolutionAppA
