/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.ResKCoreAndHierarchy
import PNP.EstebanToranStrahlerTreeSpace

/-!
# Tree-Like `k`-DNF Resolution, Blackboard `Res(k)` Clause Space, & the `k`-DNF Prover–Delayer Game

This module sets up the tree-like fragment `Tree-Res(k)` of Krajíček's `k`-DNF Resolution and the
space measures studied by Juan Luis Esteban, Nicola Galesi, and Jochen Messner, *On the complexity
of resolution with bounded conjunctions*, *Theoretical Computer Science* 321(2–3):347–370 (2004),
`doi:10.1016/j.tcs.2004.04.004`.

## Main Components

1. **Section 1 (`Tree-Res(k)` Calculus):**
   - Proof trees are `BinDerivTree (TreeResKLabel n)` (the generic binary derivation trees of
     `EstebanToranStrahlerTreeSpace`), each label carrying a `k`-DNF line and the rule used to derive
     it. Leaves are (weakened) axiom clauses; internal nodes are the `Res(k)` `cut` and
     `∧`-introduction rules, checked by the very same `ResKStep.isValid` used by `ResKProof`.
   - `treeResK_sound`, symbol size `TreeResKProof.size`, the flattening `TreeResKProof.toResK`
     with `symbolSize` *equal* to the tree size (`Tree-Res(k) ≤_p Res(k)`), the embedding
     `Tree-Res(k) ≤_p Tree-Res(k')` for `k ≤ k'`, and the `CNFProofSystem` `treeResKSystem k`.
   - `treeRes_to_treeResK1` / `treeResK1_to_treeRes`: tree-like Resolution embeds into `Tree-Res(1)`
     node-for-node and back (`treeResK1_p_equiv_treeRes`, `Tree-Res(1) ≡_p TreeRes`).
2. **Section 2 (Blackboard `Res(k)` Clause Space & Strahler Scheduling):**
   - `DAGResKSpaceProof k cnf`: configurations are lists of `k`-DNF lines, transitions are any
     valid `ResKStep` (axiom download or inference) and erasure; `clauseSpace` is the maximum
     configuration length. Soundness `dagResKSpace_sound`.
   - `treeResK_space_le_strahler`: every `Tree-Res(k)` refutation is executed in clause space at
     most `strahlerRank + 1 ≤ Nat.log2 leaves + 2`, generalizing the Esteban–Torán (2001)
     tree-space upper bound from `k = 1` to every `k`.
   - `treeResK_space_eq_strahler`: the exact Esteban–Torán characterization (consumptive tree-like
     space equals the Strahler number), instantiated for `Tree-Res(k)` derivations.
3. **Section 3 (`k`-DNF Prover–Delayer Game):**
   - `KDNFMassDelayer` (mass-splitting form) and `KDNFDelayer` (points form): the Prover queries
     a term `t` with `|t| ≤ k`; the Delayer answers "`t` false", "`t` true", or splits.
   - `kdnfMassDelayer_leaves_ge`: every `Tree-Res(k)` refutation has at least as many leaves as the
     initial mass; `kdnfDelayer_leaves_ge`: a Delayer guaranteed `p` points forces `2 ^ p` leaves.
-/

set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.TreeResKAndSpaceCore

open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution hiding Word
open PNP.DAGResolutionWidthSize
open PNP.BoundedDepthFregeAndInterpolation hiding Word
open PNP.BussFregePHP
open PNP.ResKCoreAndHierarchy
open PNP.EstebanToranStrahlerTreeSpace
open PNP.TC0Frege

/-! ## Section 1: The Tree-Like `k`-DNF Resolution Calculus `Tree-Res(k)` -/

/-- Rule tag of a node in a tree-like `Res(k)` derivation: a (weakened) axiom leaf, a `cut` on a
term `t`, or an `∧`-introduction combining `t₁` and `t₂` into `t`. -/
inductive TreeResKRule (n : Nat) where
  | axiomLeaf (c : Clause n)
  | cut (t : ResKTerm n)
  | andIntro (t₁ t₂ t : ResKTerm n)
  deriving DecidableEq, Repr

/-- Node label of a tree-like `Res(k)` derivation: the derived `k`-DNF line and its rule. -/
structure TreeResKLabel (n : Nat) where
  dnf : ResKDNF n
  rule : TreeResKRule n
  deriving DecidableEq, Repr

/-- The `ResKStep` implementing a rule, reading its premises at indices `i₁` and `i₂`
(an axiom tag is mapped to a weakening of index `i₁`, which keeps `dnf` uniform). -/
def TreeResKRule.toStep {n : Nat} (i₁ i₂ : Nat) (F : ResKDNF n) : TreeResKRule n → ResKStep n
  | .axiomLeaf _ => .weaken i₁ F
  | .cut t => .cut i₁ i₂ t F
  | .andIntro t₁ t₂ t => .andIntro i₁ i₂ t₁ t₂ t F

/-- The line derived by `r.toStep i₁ i₂ F` is always `F`. -/
@[simp] theorem TreeResKRule.toStep_dnf {n : Nat} (i₁ i₂ : Nat) (F : ResKDNF n)
    (r : TreeResKRule n) : (r.toStep i₁ i₂ F).dnf = F := by
  cases r <;> rfl

/-- Whether a rule tag is an internal (binary) rule. -/
def TreeResKRule.isInternal {n : Nat} : TreeResKRule n → Bool
  | .axiomLeaf _ => false
  | _ => true

/-- The axiom clause named by a leaf label (the empty clause for non-leaf tags). -/
def TreeResKLabel.leafAxiom {n : Nat} (L : TreeResKLabel n) : Clause n :=
  match L.rule with
  | .axiomLeaf c => c
  | _ => []

/-- Leaf validity: the label names an axiom clause `c ∈ cnf` (with `1 ≤ k`) and its line is a
`k`-DNF weakening of `clauseToDNF c`. -/
def treeResKLeaf {n : Nat} (k : Nat) (cnf : CNF n) (L : TreeResKLabel n) : Bool :=
  (!L.rule.isInternal) && (ResKStep.axiomClause L.leafAxiom).isValid k cnf [] &&
    (ResKStep.weaken 0 L.dnf).isValid k cnf [clauseToDNF L.leafAxiom]

/-- Internal-node validity: the rule is `cut` or `∧`-introduction and the corresponding `ResKStep`
is valid with left premise `L₁` and right premise `L₂`. -/
def treeResKNode {n : Nat} (k : Nat) (cnf : CNF n) (L₁ L₂ L : TreeResKLabel n) : Bool :=
  L.rule.isInternal && (L.rule.toStep 0 1 L.dnf).isValid k cnf [L₁.dnf, L₂.dnf]

/-- Validity of `r.toStep` only depends on the two premises it reads. -/
theorem toStep_isValid_congr {n k : Nat} {cnf : CNF n} (r : TreeResKRule n) (F : ResKDNF n)
    {prev prev' : List (ResKDNF n)} {i₁ i₂ j₁ j₂ : Nat}
    (h₁ : prev'[j₁]? = prev[i₁]?) (h₂ : prev'[j₂]? = prev[i₂]?) :
    (r.toStep j₁ j₂ F).isValid k cnf prev' = (r.toStep i₁ i₂ F).isValid k cnf prev := by
  cases r <;> simp only [TreeResKRule.toStep, ResKStep.isValid, h₁, h₂]

/-- Validity of a weakening only depends on the premise it reads. -/
theorem weaken_isValid_congr {n k : Nat} {cnf : CNF n} (F : ResKDNF n)
    {prev prev' : List (ResKDNF n)} {i j : Nat} (h : prev'[j]? = prev[i]?) :
    (ResKStep.weaken j F).isValid k cnf prev' = (ResKStep.weaken i F).isValid k cnf prev := by
  simp only [ResKStep.isValid, h]

/-- Validity of an axiom download does not depend on previously derived lines. -/
theorem axiomClause_isValid_congr {n k : Nat} {cnf : CNF n} (c : Clause n)
    (prev prev' : List (ResKDNF n)) :
    (ResKStep.axiomClause c).isValid k cnf prev' = (ResKStep.axiomClause c).isValid k cnf prev := by
  simp only [ResKStep.isValid]

/-- Reading the element right after a prefix. -/
theorem getElem?_append_cons_length {α : Type} (a b : List α) (x : α) :
    GetElem?.getElem? (a ++ x :: b) a.length = some x := by
  simp

/-- Semantic soundness of valid `Tree-Res(k)` derivation trees: every line is true under every
assignment satisfying `cnf`. -/
theorem treeResK_root_eval {n k : Nat} {cnf : CNF n} {a : Assignment n} (ha : cnf.eval a = true) :
    ∀ T : BinDerivTree (TreeResKLabel n),
      T.isValid (treeResKLeaf k cnf) (treeResKNode k cnf) = true → T.root.dnf.eval a = true
  | .leaf v, hv => by
      simp only [BinDerivTree.isValid, treeResKLeaf, Bool.and_eq_true] at hv
      have hax := ResKStep.sound (prev := []) ha (fun _ h => by cases h) hv.1.2
      exact ResKStep.sound (prev := [clauseToDNF v.leafAxiom]) ha
        (fun F hF => by simp only [List.mem_singleton] at hF; subst hF; exact hax) hv.2
  | .node v l r, hv => by
      simp only [BinDerivTree.isValid, treeResKNode, Bool.and_eq_true] at hv
      have hl := treeResK_root_eval ha l hv.1.1
      have hr := treeResK_root_eval ha r hv.1.2
      have h := ResKStep.sound (prev := [l.root.dnf, r.root.dnf]) ha
        (fun F hF => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
          rcases hF with rfl | rfl
          · exact hl
          · exact hr) hv.2.2
      simpa only [TreeResKRule.toStep_dnf, BinDerivTree.root] using h

/-- A tree-like `Res(k)` refutation of `cnf`: a valid derivation tree whose root is the empty
DNF. -/
structure TreeResKProof (k : Nat) {n : Nat} (cnf : CNF n) where
  tree : BinDerivTree (TreeResKLabel n)
  valid : tree.isValid (treeResKLeaf k cnf) (treeResKNode k cnf) = true
  root_nil : tree.root.dnf = []

/-- **Soundness of `Tree-Res(k)`:** every `TreeResKProof k cnf` certifies unsatisfiability. -/
theorem treeResK_sound {k n : Nat} {cnf : CNF n} (π : TreeResKProof k cnf) :
    cnf.Unsatisfiable := by
  intro a
  cases ha : cnf.eval a with
  | false => rfl
  | true =>
      exfalso
      have h := treeResK_root_eval ha π.tree π.valid
      rw [π.root_nil] at h
      simp [ResKDNF.eval] at h

/-- Symbol size of a derivation tree: every axiom leaf counts its axiom line and its (weakened)
line; every internal node counts its line. -/
def treeSymbolSize {n : Nat} : BinDerivTree (TreeResKLabel n) → Nat
  | .leaf v => dnfSize (clauseToDNF v.leafAxiom) + dnfSize v.dnf
  | .node v l r => treeSymbolSize l + treeSymbolSize r + dnfSize v.dnf

/-- Symbol size of a `Tree-Res(k)` refutation (tree symbol size plus `1`). -/
def TreeResKProof.size {k n : Nat} {cnf : CNF n} (π : TreeResKProof k cnf) : Nat :=
  treeSymbolSize π.tree + 1

/-- Number of leaves of a `Tree-Res(k)` refutation. -/
def TreeResKProof.leaves {k n : Nat} {cnf : CNF n} (π : TreeResKProof k cnf) : Nat :=
  π.tree.leaves

/-- The node count of a derivation tree is at most its symbol size. -/
theorem nodeCount_le_treeSymbolSize {n : Nat} :
    ∀ T : BinDerivTree (TreeResKLabel n), T.nodeCount ≤ treeSymbolSize T
  | .leaf v => by
      have := one_le_dnfSize v.dnf
      simp only [BinDerivTree.nodeCount, treeSymbolSize]
      omega
  | .node v l r => by
      have hl := nodeCount_le_treeSymbolSize l
      have hr := nodeCount_le_treeSymbolSize r
      have := one_le_dnfSize v.dnf
      simp only [BinDerivTree.nodeCount, treeSymbolSize]
      omega

/-- The number of leaves of a `Tree-Res(k)` refutation is at most its size. -/
theorem TreeResKProof.leaves_le_size {k n : Nat} {cnf : CNF n} (π : TreeResKProof k cnf) :
    π.leaves ≤ π.size := by
  have h1 := π.tree.leaves_le_nodeCount
  have h2 := nodeCount_le_treeSymbolSize π.tree
  dsimp only [TreeResKProof.leaves, TreeResKProof.size]
  omega

/-- `Tree-Res(k)` packaged as a `CNFProofSystem` (sized by `TreeResKProof.size`). -/
def treeResKSystem (k : Nat) : CNFProofSystem where
  Proof := fun cnf => TreeResKProof k cnf
  size := fun π => π.size
  sound := fun π => treeResK_sound π

/-! ### Flattening `Tree-Res(k)` into (DAG-like) `Res(k)` -/

/-- Number of `ResKStep`s produced when flattening a derivation tree. -/
def flatLen {n : Nat} : BinDerivTree (TreeResKLabel n) → Nat
  | .leaf _ => 2
  | .node _ l r => flatLen l + flatLen r + 1

/-- Post-order flattening of a derivation tree into `ResKStep`s, where `off` is the number of
previously derived lines (each leaf becomes an axiom download followed by a weakening). -/
def flatSteps {n : Nat} (off : Nat) : BinDerivTree (TreeResKLabel n) → List (ResKStep n)
  | .leaf v => [.axiomClause v.leafAxiom, .weaken off v.dnf]
  | .node v l r =>
      flatSteps off l ++ flatSteps (off + flatLen l) r ++
        [v.rule.toStep (off + flatLen l - 1) (off + flatLen l + flatLen r - 1) v.dnf]

/-- Flattening produces exactly `flatLen T` steps. -/
theorem flatSteps_length {n : Nat} :
    ∀ (off : Nat) (T : BinDerivTree (TreeResKLabel n)), (flatSteps off T).length = flatLen T
  | _, .leaf _ => rfl
  | off, .node _ l r => by
      simp only [flatSteps, flatLen, List.length_append, List.length_singleton,
        flatSteps_length off l, flatSteps_length (off + flatLen l) r]

/-- Correctness of flattening: from any previously derived lines `prev` (with `off = prev.length`),
the flattened steps are valid and their last line is the root line. -/
theorem flatSteps_spec {k n : Nat} {cnf : CNF n} :
    ∀ (T : BinDerivTree (TreeResKLabel n)) (prev : List (ResKDNF n)) (off : Nat),
      off = prev.length → T.isValid (treeResKLeaf k cnf) (treeResKNode k cnf) = true →
      resKStepsValid k cnf prev (flatSteps off T) = true ∧
      ∃ pre : List (ResKDNF n), (flatSteps off T).map ResKStep.dnf = pre ++ [T.root.dnf] ∧
        pre.length + 1 = flatLen T
  | .leaf v, prev, off, hoff, hv => by
      subst hoff
      simp only [BinDerivTree.isValid, treeResKLeaf, Bool.and_eq_true] at hv
      refine ⟨?_, [clauseToDNF v.leafAxiom], rfl, rfl⟩
      have h1 : (ResKStep.axiomClause v.leafAxiom).isValid k cnf prev = true := by
        rw [axiomClause_isValid_congr v.leafAxiom [] prev]
        exact hv.1.2
      have h2 : (ResKStep.weaken prev.length v.dnf).isValid k cnf
          (prev ++ [(ResKStep.axiomClause v.leafAxiom).dnf]) = true := by
        change (ResKStep.weaken prev.length v.dnf).isValid k cnf (prev ++ [clauseToDNF v.leafAxiom]) = true
        rw [weaken_isValid_congr (prev := [clauseToDNF v.leafAxiom]) (i := 0) v.dnf
          (getElem?_append_cons_length prev [] _)]
        exact hv.2
      simp only [flatSteps, resKStepsValid, h1, h2, Bool.true_and]
  | .node v l r, prev, off, hoff, hv => by
      simp only [BinDerivTree.isValid, treeResKNode, Bool.and_eq_true] at hv
      obtain ⟨⟨hlv, hrv⟩, _, hnode⟩ := hv
      obtain ⟨hvl, preL, hmapL, hlenL⟩ := flatSteps_spec l prev off hoff hlv
      have hoff2 : off + flatLen l = (prev ++ (flatSteps off l).map ResKStep.dnf).length := by
        simp only [List.length_append, List.length_map, flatSteps_length, hoff]
      obtain ⟨hvr, preR, hmapR, hlenR⟩ :=
        flatSteps_spec r (prev ++ (flatSteps off l).map ResKStep.dnf) (off + flatLen l) hoff2 hrv
      refine ⟨?_, preL ++ [l.root.dnf] ++ preR ++ [r.root.dnf], ?_, ?_⟩
      · dsimp only [flatSteps]
        rw [resKStepsValid_append, resKStepsValid_append, hvl, hvr]
        simp only [Bool.true_and, resKStepsValid, Bool.and_true, List.map_append]
        rw [hmapL, hmapR]
        have e1 : off + flatLen l - 1 = (prev ++ preL).length := by
          simp only [List.length_append]; omega
        have e2 : off + flatLen l + flatLen r - 1 =
            (prev ++ preL ++ [l.root.dnf] ++ preR).length := by
          simp only [List.length_append, List.length_singleton]; omega
        have g1 : GetElem?.getElem? (prev ++ (preL ++ [l.root.dnf]) ++ (preR ++ [r.root.dnf]))
            (off + flatLen l - 1) = [l.root.dnf, r.root.dnf][0]? := by
          rw [e1]
          have : prev ++ (preL ++ [l.root.dnf]) ++ (preR ++ [r.root.dnf]) =
              (prev ++ preL) ++ l.root.dnf :: (preR ++ [r.root.dnf]) := by simp
          rw [this, getElem?_append_cons_length]
          rfl
        have g2 : GetElem?.getElem? (prev ++ (preL ++ [l.root.dnf]) ++ (preR ++ [r.root.dnf]))
            (off + flatLen l + flatLen r - 1) = [l.root.dnf, r.root.dnf][1]? := by
          rw [e2]
          have : prev ++ (preL ++ [l.root.dnf]) ++ (preR ++ [r.root.dnf]) =
              (prev ++ preL ++ [l.root.dnf] ++ preR) ++ r.root.dnf :: [] := by simp
          rw [this, getElem?_append_cons_length]
          rfl
        rw [show prev ++ (preL ++ [l.root.dnf] ++ (preR ++ [r.root.dnf])) =
            prev ++ (preL ++ [l.root.dnf]) ++ (preR ++ [r.root.dnf]) by simp]
        rw [toStep_isValid_congr v.rule v.dnf g1 g2]
        exact hnode
      · dsimp only [flatSteps]
        simp only [List.map_append, hmapL, hmapR, List.map_cons, List.map_nil,
          TreeResKRule.toStep_dnf, BinDerivTree.root, List.append_assoc]
      · simp only [List.length_append, List.length_singleton, flatLen]
        omega

/-- Symbol size of the flattened steps equals the tree symbol size. -/
theorem resKStepsSymbolSize_flatSteps {n : Nat} :
    ∀ (off : Nat) (T : BinDerivTree (TreeResKLabel n)),
      resKStepsSymbolSize (flatSteps off T) = treeSymbolSize T
  | _, .leaf v => by
      simp only [flatSteps, resKStepsSymbolSize, treeSymbolSize, ResKStep.dnf, Nat.add_zero]
  | off, .node v l r => by
      simp only [flatSteps, resKStepsSymbolSize_append, resKStepsSymbolSize_flatSteps off l,
        resKStepsSymbolSize_flatSteps (off + flatLen l) r, treeSymbolSize, resKStepsSymbolSize,
        TreeResKRule.toStep_dnf, Nat.add_zero]

/-- Flattening a `Tree-Res(k)` refutation into a (DAG-like) `Res(k)` refutation. -/
def TreeResKProof.toResK {k n : Nat} {cnf : CNF n} (π : TreeResKProof k cnf) :
    ResKProof k cnf where
  steps := flatSteps 0 π.tree
  valid := (flatSteps_spec π.tree [] 0 rfl π.valid).1
  nonempty := by
    intro h
    obtain ⟨pre, hmap, _⟩ := (flatSteps_spec π.tree [] 0 rfl π.valid).2
    rw [h] at hmap
    simp at hmap
  last_nil := by
    obtain ⟨pre, hmap, _⟩ := (flatSteps_spec π.tree [] 0 rfl π.valid).2
    have hne : (flatSteps 0 π.tree).map ResKStep.dnf ≠ [] := by rw [hmap]; simp
    rw [← List.getLast_map (f := ResKStep.dnf) hne]
    simp only [hmap, List.getLast_append_singleton]
    exact π.root_nil

/-- Flattening preserves symbol size exactly. -/
theorem TreeResKProof.toResK_symbolSize {k n : Nat} {cnf : CNF n} (π : TreeResKProof k cnf) :
    π.toResK.symbolSize = π.size := by
  simp only [ResKProof.symbolSize, TreeResKProof.toResK, TreeResKProof.size,
    resKStepsSymbolSize_flatSteps]

/-- **`Tree-Res(k) ≤_p Res(k)`** (with no size overhead). -/
theorem resK_p_simulates_treeResK (k : Nat) :
    PSimulates (resKSystem k) (treeResKSystem k) := by
  refine ⟨1, 1, fun {n cnf} π => ⟨π.toResK, ?_⟩⟩
  show π.toResK.symbolSize ≤ 1 * (π.size + cnfSize cnf + n + 2) ^ 1
  rw [π.toResK_symbolSize, Nat.pow_one, Nat.one_mul]
  omega

/-- Lower-bound transfer: every `Tree-Res(k)` refutation yields a `Res(k)` refutation of the same
symbol size, so every `Res(k)` size lower bound is a `Tree-Res(k)` size lower bound. -/
theorem treeResK_size_ge_of_resK_lb {k n : Nat} {cnf : CNF n} {B : Nat}
    (hlb : ∀ π : ResKProof k cnf, B ≤ π.symbolSize) (π : TreeResKProof k cnf) : B ≤ π.size :=
  π.toResK_symbolSize ▸ hlb π.toResK

/-! ### Monotonicity in `k` -/

/-- Validity of a `BinDerivTree` is monotone in its leaf and node predicates. -/
theorem binDerivTree_isValid_mono {α : Type} {isLeaf₁ isLeaf₂ : α → Bool}
    {isNode₁ isNode₂ : α → α → α → Bool} (hL : ∀ v, isLeaf₁ v = true → isLeaf₂ v = true)
    (hN : ∀ a b c, isNode₁ a b c = true → isNode₂ a b c = true) :
    ∀ T : BinDerivTree α, T.isValid isLeaf₁ isNode₁ = true → T.isValid isLeaf₂ isNode₂ = true
  | .leaf v, h => hL v h
  | .node v l r, h => by
      simp only [BinDerivTree.isValid, Bool.and_eq_true] at h ⊢
      exact ⟨⟨binDerivTree_isValid_mono hL hN l h.1.1, binDerivTree_isValid_mono hL hN r h.1.2⟩,
        hN _ _ _ h.2⟩

/-- Leaf validity is monotone in `k`. -/
theorem treeResKLeaf_mono {n k₁ k₂ : Nat} {cnf : CNF n} (hle : k₁ ≤ k₂) (L : TreeResKLabel n)
    (h : treeResKLeaf k₁ cnf L = true) : treeResKLeaf k₂ cnf L = true := by
  simp only [treeResKLeaf, Bool.and_eq_true] at h ⊢
  exact ⟨⟨h.1.1, ResKStep.isValid_mono hle h.1.2⟩, ResKStep.isValid_mono hle h.2⟩

/-- Node validity is monotone in `k`. -/
theorem treeResKNode_mono {n k₁ k₂ : Nat} {cnf : CNF n} (hle : k₁ ≤ k₂)
    (L₁ L₂ L : TreeResKLabel n) (h : treeResKNode k₁ cnf L₁ L₂ L = true) :
    treeResKNode k₂ cnf L₁ L₂ L = true := by
  simp only [treeResKNode, Bool.and_eq_true] at h ⊢
  exact ⟨h.1, ResKStep.isValid_mono hle h.2⟩

/-- Zero-overhead embedding of `Tree-Res(k₁)` into `Tree-Res(k₂)` for `k₁ ≤ k₂`. -/
def treeResK_embed_le {k₁ k₂ n : Nat} {cnf : CNF n} (hle : k₁ ≤ k₂) (π : TreeResKProof k₁ cnf) :
    TreeResKProof k₂ cnf where
  tree := π.tree
  valid := binDerivTree_isValid_mono (treeResKLeaf_mono hle) (treeResKNode_mono hle) π.tree π.valid
  root_nil := π.root_nil

/-- **`Tree-Res(k₁) ≤_p Tree-Res(k₂)` for `k₁ ≤ k₂`.** -/
theorem treeResK_p_simulates_le {k₁ k₂ : Nat} (hle : k₁ ≤ k₂) :
    PSimulates (treeResKSystem k₂) (treeResKSystem k₁) := by
  refine ⟨1, 1, fun {n cnf} π => ⟨treeResK_embed_le hle π, ?_⟩⟩
  show (treeResK_embed_le hle π).size ≤ 1 * (π.size + cnfSize cnf + n + 2) ^ 1
  rw [Nat.pow_one, Nat.one_mul]
  show π.size ≤ _
  omega

/-- **`Tree-Res(k) ≤_p Tree-Res(k + 1)`.** -/
theorem treeResK_p_simulates_in_succ (k : Nat) :
    PSimulates (treeResKSystem (k + 1)) (treeResKSystem k) :=
  treeResK_p_simulates_le (Nat.le_succ k)

/-! ### Tree-Like Resolution as `Tree-Res(1)` -/

/-- Deduplicated literal list of a clause (keeps membership, bounds length by `2 * n`). -/
def clauseDedup {n : Nat} (c : Clause n) : Clause n :=
  (List.finRange n).flatMap fun v =>
    (if decide (⟨v, true⟩ ∈ c) then [⟨v, true⟩] else []) ++
      (if decide (⟨v, false⟩ ∈ c) then [⟨v, false⟩] else [])

/-- Membership in `clauseDedup c` is membership in `c`. -/
theorem mem_clauseDedup {n : Nat} {c : Clause n} {l : Lit n} : l ∈ clauseDedup c ↔ l ∈ c := by
  constructor
  · intro h
    obtain ⟨v, _, hv⟩ := List.mem_flatMap.mp h
    rcases List.mem_append.mp hv with h1 | h1
    · by_cases hc : (⟨v, true⟩ : Lit n) ∈ c
      · simp only [hc, decide_true, ↓reduceIte, List.mem_singleton] at h1; subst h1; exact hc
      · simp [hc] at h1
    · by_cases hc : (⟨v, false⟩ : Lit n) ∈ c
      · simp only [hc, decide_true, ↓reduceIte, List.mem_singleton] at h1; subst h1; exact hc
      · simp [hc] at h1
  · intro h
    refine List.mem_flatMap.mpr ⟨l.var, List.mem_finRange _, ?_⟩
    rcases l with ⟨v, (_ | _)⟩
    · exact List.mem_append_right _ (by simp [h])
    · exact List.mem_append_left _ (by simp [h])

/-- `clauseDedup c` has at most `2 * n` literals. -/
theorem clauseDedup_length_le {n : Nat} (c : Clause n) : (clauseDedup c).length ≤ 2 * n := by
  dsimp only [clauseDedup]
  rw [List.length_flatMap]
  have hb : ∀ v ∈ List.finRange n,
      ((if decide ((⟨v, true⟩ : Lit n) ∈ c) then [(⟨v, true⟩ : Lit n)] else []) ++
        (if decide ((⟨v, false⟩ : Lit n) ∈ c) then [(⟨v, false⟩ : Lit n)] else [])).length ≤ 2 := by
    intro v _
    simp only [List.length_append]
    split <;> split <;> simp
  have := List.sum_le_length_nsmul ((List.finRange n).map fun v =>
      ((if decide ((⟨v, true⟩ : Lit n) ∈ c) then [(⟨v, true⟩ : Lit n)] else []) ++
        (if decide ((⟨v, false⟩ : Lit n) ∈ c) then [(⟨v, false⟩ : Lit n)] else [])).length) 2
    (by
      intro x hx
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hx
      exact hb v hv)
  simp only [List.length_map, List.length_finRange, smul_eq_mul] at this
  omega

/-- Translation of a tree-like Resolution derivation into a `Tree-Res(1)` derivation tree with the
same shape (each resolution step on `v` becomes a cut on the unit term `[⟨v, true⟩]`). -/
def treeResTreeToTreeResK {n : Nat} : TreeResTree n → BinDerivTree (TreeResKLabel n)
  | .leaf c => .leaf ⟨clauseToDNF c, .axiomLeaf c⟩
  | .resolve v c l r =>
      .node ⟨clauseToDNF (clauseDedup c), .cut [⟨v, true⟩]⟩ (treeResTreeToTreeResK l)
        (treeResTreeToTreeResK r)

/-- The root line of the translated tree. -/
theorem treeResTreeToTreeResK_root {n : Nat} (t : TreeResTree n) :
    ∀ l : Lit n, [l] ∈ (treeResTreeToTreeResK t).root.dnf ↔ l ∈ t.rootClause := by
  intro l
  cases t with
  | leaf c => simp [treeResTreeToTreeResK, clauseToDNF, TreeResTree.rootClause, BinDerivTree.root]
  | resolve v c tl tr =>
      simp [treeResTreeToTreeResK, clauseToDNF, TreeResTree.rootClause, mem_clauseDedup, BinDerivTree.root]

/-- Every root line of a translated tree consists of unit terms. -/
theorem treeResTreeToTreeResK_root_units {n : Nat} (t : TreeResTree n) :
    ∀ s ∈ (treeResTreeToTreeResK t).root.dnf, ∃ l : Lit n, s = [l] := by
  intro s hs
  cases t with
  | leaf c =>
      simp only [treeResTreeToTreeResK, BinDerivTree.root, clauseToDNF] at hs
      obtain ⟨l, _, rfl⟩ := List.mem_map.mp hs
      exact ⟨l, rfl⟩
  | resolve v c tl tr =>
      simp only [treeResTreeToTreeResK, BinDerivTree.root, clauseToDNF] at hs
      obtain ⟨l, _, rfl⟩ := List.mem_map.mp hs
      exact ⟨l, rfl⟩

/-- Validity of the translation. -/
theorem treeResTreeToTreeResK_valid {n : Nat} {cnf : CNF n} :
    ∀ t : TreeResTree n, t.isValid cnf = true →
      (treeResTreeToTreeResK t).isValid (treeResKLeaf 1 cnf) (treeResKNode 1 cnf) = true
  | .leaf c, hv => by
      have hc : c ∈ cnf := of_decide_eq_true hv
      simp only [treeResTreeToTreeResK, BinDerivTree.isValid, treeResKLeaf, TreeResKLabel.leafAxiom,
        TreeResKRule.isInternal, ResKStep.isValid, Bool.not_false, Bool.true_and,
        Bool.and_eq_true, decide_eq_true_eq, List.getElem?_cons_zero]
      refine ⟨⟨le_refl 1, decide_eq_true hc⟩, isKDNF_clauseToDNF (le_refl 1) c, ?_⟩
      rw [List.all_eq_true]
      intro t ht
      exact List.any_eq_true.mpr ⟨t, ht, (termSubBool_eq_true_iff).mpr fun _ h => h⟩
  | .resolve v c tl tr, hv => by
      simp only [TreeResTree.isValid, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
        Bool.or_eq_true] at hv
      obtain ⟨⟨⟨⟨⟨hlv, hrv⟩, _⟩, _⟩, hsubL⟩, hsubR⟩ := hv
      have ihl := treeResTreeToTreeResK_valid tl hlv
      have ihr := treeResTreeToTreeResK_valid tr hrv
      simp only [treeResTreeToTreeResK, BinDerivTree.isValid, ihl, ihr, Bool.true_and]
      simp only [treeResKNode, TreeResKRule.isInternal, TreeResKRule.toStep, ResKStep.isValid,
        List.getElem?_cons_zero, List.getElem?_cons_succ, Bool.true_and, Bool.and_eq_true,
        decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true, List.any_eq_true]
      refine ⟨⟨⟨isKDNF_clauseToDNF (le_refl 1) _, by simp⟩, ?_⟩, ?_⟩
      · intro s hs
        obtain ⟨l, rfl⟩ := treeResTreeToTreeResK_root_units tl s hs
        have hl := (treeResTreeToTreeResK_root tl l).mp hs
        rcases hsubL l hl with heq | hin
        · exact Or.inl (by rw [heq])
        · exact Or.inr (by simp [clauseToDNF, mem_clauseDedup, hin])
      · intro s hs
        obtain ⟨l, rfl⟩ := treeResTreeToTreeResK_root_units tr s hs
        have hl := (treeResTreeToTreeResK_root tr l).mp hs
        rcases hsubR l hl with heq | hin
        · exact Or.inl ⟨⟨v, true⟩, List.mem_singleton_self _, by rw [heq]; rfl⟩
        · exact Or.inr (by simp [clauseToDNF, mem_clauseDedup, hin])

/-- Symbol-size bound for the translation of a tree-like Resolution derivation. -/
theorem treeSymbolSize_treeResTreeToTreeResK_le {n : Nat} {cnf : CNF n} :
    ∀ t : TreeResTree n, t.isValid cnf = true →
      treeSymbolSize (treeResTreeToTreeResK t) ≤ t.size * (4 * cnfSize cnf + 4 * n + 2)
  | .leaf c, hv => by
      have hc : c ∈ cnf := of_decide_eq_true hv
      have hlen := length_lt_cnfSize hc
      simp only [treeResTreeToTreeResK, treeSymbolSize, TreeResKLabel.leafAxiom, dnfSize_clauseToDNF,
        TreeResTree.size, Nat.one_mul]
      omega
  | .resolve v c tl tr, hv => by
      simp only [TreeResTree.isValid, Bool.and_eq_true] at hv
      have ihl := treeSymbolSize_treeResTreeToTreeResK_le tl hv.1.1.1.1.1
      have ihr := treeSymbolSize_treeResTreeToTreeResK_le tr hv.1.1.1.1.2
      have hd := clauseDedup_length_le c
      simp only [treeResTreeToTreeResK, treeSymbolSize, dnfSize_clauseToDNF, TreeResTree.size,
        Nat.add_mul, Nat.one_mul]
      omega

/-- Tree-like Resolution refutations become `Tree-Res(1)` refutations of the same shape. -/
def treeRes_to_treeResK1 {n : Nat} {cnf : CNF n} (π : TreeResProof cnf) : TreeResKProof 1 cnf where
  tree := treeResTreeToTreeResK π.tree
  valid := treeResTreeToTreeResK_valid π.tree π.valid
  root_nil := by
    cases h : π.tree with
    | leaf c =>
        have := π.root_nil
        rw [h] at this
        simp only [TreeResTree.rootClause] at this
        subst this
        rfl
    | resolve v c tl tr =>
        have := π.root_nil
        rw [h] at this
        simp only [TreeResTree.rootClause] at this
        subst this
        simp [treeResTreeToTreeResK, BinDerivTree.root, clauseToDNF, clauseDedup]

/-- The translation preserves the number of leaves. -/
theorem treeResTreeToTreeResK_leaves {n : Nat} :
    ∀ t : TreeResTree n, (treeResTreeToTreeResK t).leaves = t.leaves
  | .leaf _ => rfl
  | .resolve _ _ l r => by
      simp only [treeResTreeToTreeResK, BinDerivTree.leaves, TreeResTree.leaves,
        treeResTreeToTreeResK_leaves l, treeResTreeToTreeResK_leaves r]

/-- **`TreeRes ≤_p Tree-Res(1)`** (tree-like Resolution embeds node-for-node). -/
theorem treeResK1_p_simulates_treeRes : PSimulates (treeResKSystem 1) treeResSystem := by
  refine ⟨4, 2, fun {n cnf} π => ⟨treeRes_to_treeResK1 π, ?_⟩⟩
  show treeSymbolSize (treeResTreeToTreeResK π.tree) + 1 ≤
    4 * (π.tree.size + cnfSize cnf + n + 2) ^ 2
  have h := treeSymbolSize_treeResTreeToTreeResK_le π.tree π.valid
  have h2 : π.tree.size * (4 * cnfSize cnf + 4 * n + 2) + 1 ≤
      4 * (π.tree.size + cnfSize cnf + n + 2) ^ 2 := by
    nlinarith
  omega

/-- **`TreeRes ≤_p Tree-Res(k)` for every `k ≥ 1`.** -/
theorem treeResK_p_simulates_treeRes {k : Nat} (hk : 1 ≤ k) :
    PSimulates (treeResKSystem k) treeResSystem :=
  PSimulates.trans (treeResK_p_simulates_le hk) treeResK1_p_simulates_treeRes

/-! ### `Tree-Res(1)` Back to Tree-Like Resolution -/

/-- The root line of a valid `Tree-Res(k)` derivation tree is a `k`-DNF. -/
theorem treeResK_root_isKDNF {n k : Nat} {cnf : CNF n} :
    ∀ T : BinDerivTree (TreeResKLabel n),
      T.isValid (treeResKLeaf k cnf) (treeResKNode k cnf) = true → isKDNF k T.root.dnf = true
  | .leaf v, hv => by
      simp only [BinDerivTree.isValid, treeResKLeaf, Bool.and_eq_true] at hv
      exact ResKStep.isKDNF_of_valid hv.2
  | .node v _ _, hv => by
      simp only [BinDerivTree.isValid, treeResKNode, Bool.and_eq_true] at hv
      have h := ResKStep.isKDNF_of_valid hv.2.2
      simpa only [TreeResKRule.toStep_dnf, BinDerivTree.root] using h

/-- Combine two tree-like Resolution derivations at a `Tree-Res(1)` cut on the unit term `[x]`:
reuse a premise derivation if it does not mention the cut literal, otherwise resolve on `x`. -/
def cutCombine {n : Nat} (x : Lit n) (tl tr : TreeResTree n) : TreeResTree n :=
  if x ∉ tl.rootClause then tl
  else if negLit x ∉ tr.rootClause then tr
  else
    let c := clauseDedup (tl.rootClause.filter (fun l => l ≠ x) ++
      tr.rootClause.filter (fun l => l ≠ negLit x))
    if x.sign then .resolve x.var c tl tr else .resolve x.var c tr tl

/-- One internal node of the `Tree-Res(1) → TreeRes` translation. -/
def treeResK1NodeCase {n : Nat} :
    TreeResKRule n → Option (TreeResTree n) → Option (TreeResTree n) → Option (TreeResTree n)
  | .cut [], _, or => or
  | .cut [x], some tl, some tr => some (cutCombine x tl tr)
  | .andIntro t₁ _ [y], ol, or => if y ∈ t₁ then ol else or
  | _, _, _ => none

/-- Translation of `Tree-Res(1)` derivation trees into tree-like Resolution (`none` only for lines
containing the empty, always-true term). -/
def treeResK1ToTreeRes {n : Nat} : BinDerivTree (TreeResKLabel n) → Option (TreeResTree n)
  | .leaf v => if ([] : ResKTerm n) ∈ v.dnf then none else some (.leaf v.leafAxiom)
  | .node v l r =>
      if ([] : ResKTerm n) ∈ v.dnf then none
      else treeResK1NodeCase v.rule (treeResK1ToTreeRes l) (treeResK1ToTreeRes r)

/-- A nonempty term of length at most `1` containing `y` is `[y]`. -/
theorem term_eq_singleton {n : Nat} {t : ResKTerm n} {y : Lit n} (hy : y ∈ t) (hlen : t.length ≤ 1) :
    t = [y] := by
  match t, hy, hlen with
  | [a], hy, _ =>
      rw [List.mem_singleton] at hy
      rw [hy]
  | _ :: _ :: _, _, hlen => simp at hlen

/-- Correctness of `cutCombine`. -/
theorem cutCombine_spec {n : Nat} {cnf : CNF n} (x : Lit n) (tl tr : TreeResTree n)
    (hl : tl.isValid cnf = true) (hr : tr.isValid cnf = true) :
    (cutCombine x tl tr).isValid cnf = true ∧
    (∀ l ∈ (cutCombine x tl tr).rootClause,
      (l ∈ tl.rootClause ∧ l ≠ x) ∨ (l ∈ tr.rootClause ∧ l ≠ negLit x)) ∧
    (cutCombine x tl tr).size ≤ 1 + tl.size + tr.size := by
  unfold cutCombine
  by_cases h1 : x ∈ tl.rootClause
  · by_cases h2 : negLit x ∈ tr.rootClause
    · simp only [h1, h2, not_true_eq_false, ↓reduceIte]
      have hmemc : ∀ l, l ∈ clauseDedup (tl.rootClause.filter (fun l => l ≠ x) ++
          tr.rootClause.filter (fun l => l ≠ negLit x)) ↔
          (l ∈ tl.rootClause ∧ l ≠ x) ∨ (l ∈ tr.rootClause ∧ l ≠ negLit x) := by
        intro l
        rw [mem_clauseDedup, List.mem_append, List.mem_filter, List.mem_filter]
        simp only [ne_eq, decide_not, Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not]
      obtain ⟨v, sg⟩ := x
      cases sg with
      | true =>
          simp only [↓reduceIte]
          have h2' : (⟨v, false⟩ : Lit n) ∈ tr.rootClause := by simpa [negLit] using h2
          refine ⟨?_, ?_, ?_⟩
          · simp only [TreeResTree.isValid, hl, hr, Bool.true_and, Bool.and_eq_true,
              decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true]
            refine ⟨⟨⟨h1, h2'⟩, ?_⟩, ?_⟩
            · intro lt hlt
              by_cases he : lt = ⟨v, true⟩
              · exact Or.inl he
              · exact Or.inr ((hmemc lt).mpr (Or.inl ⟨hlt, he⟩))
            · intro lt hlt
              by_cases he : lt = ⟨v, false⟩
              · exact Or.inl he
              · exact Or.inr ((hmemc lt).mpr (Or.inr ⟨hlt, by simpa [negLit] using he⟩))
          · intro l hl'
            exact (hmemc l).mp hl'
          · simp only [TreeResTree.size]
            omega
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          have h2' : (⟨v, true⟩ : Lit n) ∈ tr.rootClause := by simpa [negLit] using h2
          refine ⟨?_, ?_, ?_⟩
          · simp only [TreeResTree.isValid, hl, hr, Bool.true_and, Bool.and_eq_true,
              decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true]
            refine ⟨⟨⟨h2', h1⟩, ?_⟩, ?_⟩
            · intro lt hlt
              by_cases he : lt = ⟨v, true⟩
              · exact Or.inl he
              · exact Or.inr ((hmemc lt).mpr (Or.inr ⟨hlt, by simpa [negLit] using he⟩))
            · intro lt hlt
              by_cases he : lt = ⟨v, false⟩
              · exact Or.inl he
              · exact Or.inr ((hmemc lt).mpr (Or.inl ⟨hlt, he⟩))
          · intro l hl'
            exact (hmemc l).mp hl'
          · simp only [TreeResTree.size]
            omega
    · simp only [h1, h2, not_true_eq_false, not_false_eq_true, ↓reduceIte]
      refine ⟨hr, fun l hl' => Or.inr ⟨hl', fun he => h2 (he ▸ hl')⟩, by omega⟩
  · simp only [h1, not_false_eq_true, ↓reduceIte]
    refine ⟨hl, fun l hl' => Or.inl ⟨hl', fun he => h1 (he ▸ hl')⟩, by omega⟩

/-- Correctness of the `Tree-Res(1) → TreeRes` translation: a valid tree whose root line does not
contain the empty term translates to a valid tree-like Resolution derivation of a subclause of
the root line, with no more nodes. -/
theorem treeResK1ToTreeRes_spec {n : Nat} {cnf : CNF n} :
    ∀ T : BinDerivTree (TreeResKLabel n),
      T.isValid (treeResKLeaf 1 cnf) (treeResKNode 1 cnf) = true → [] ∉ T.root.dnf →
      ∃ t, treeResK1ToTreeRes T = some t ∧ t.isValid cnf = true ∧
        (∀ l ∈ t.rootClause, [l] ∈ T.root.dnf) ∧ t.size ≤ T.nodeCount
  | .leaf v, hv, hnil => by
      have hnil' : [] ∉ v.dnf := hnil
      simp only [BinDerivTree.isValid, treeResKLeaf, Bool.and_eq_true] at hv
      obtain ⟨⟨_, hax⟩, hw⟩ := hv
      have hk := ResKStep.isKDNF_of_valid hw
      simp only [ResKStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hax
      simp only [ResKStep.isValid, List.getElem?_cons_zero, Bool.and_eq_true, List.all_eq_true,
        List.any_eq_true] at hw
      refine ⟨.leaf v.leafAxiom, by simp only [treeResK1ToTreeRes, hnil', ↓reduceIte], ?_, ?_, ?_⟩
      · exact decide_eq_true hax.2
      · intro l hl
        obtain ⟨s, hs, hsub⟩ := hw.2 [l] (List.mem_map.mpr ⟨l, hl, rfl⟩)
        have hslen := isKDNF_eq_true_iff.mp hk s hs
        match s, hs, hsub, hslen with
        | [], hs, _, _ => exact absurd hs hnil'
        | [a], hs, hsub, _ =>
            have := (termSubBool_eq_true_iff.mp hsub) a (List.mem_singleton_self _)
            rw [List.mem_singleton] at this
            rw [← this]
            exact hs
        | _ :: _ :: _, _, _, hslen => simp at hslen
      · simp [TreeResTree.size, BinDerivTree.nodeCount]
  | .node v l r, hv, hnil => by
      have hnil' : [] ∉ v.dnf := hnil
      simp only [BinDerivTree.isValid, treeResKNode, Bool.and_eq_true] at hv
      obtain ⟨⟨hlv, hrv⟩, hint, hnode⟩ := hv
      have hkl := treeResK_root_isKDNF l hlv
      have hkr := treeResK_root_isKDNF r hrv
      have hunfold : treeResK1ToTreeRes (BinDerivTree.node v l r) =
          treeResK1NodeCase v.rule (treeResK1ToTreeRes l) (treeResK1ToTreeRes r) := by
        simp only [treeResK1ToTreeRes, hnil', ↓reduceIte]
      rw [hunfold]
      have hsz : ∀ a b : Nat, a ≤ l.nodeCount → b ≤ r.nodeCount →
          1 + a + b ≤ (BinDerivTree.node v l r).nodeCount := by
        intro a b ha hb
        simp only [BinDerivTree.nodeCount]
        omega
      cases hrule : v.rule with
      | axiomLeaf c =>
          rw [hrule] at hint
          simp [TreeResKRule.isInternal] at hint
      | cut t =>
          rw [hrule] at hnode
          simp only [TreeResKRule.toStep, ResKStep.isValid, List.getElem?_cons_zero,
            List.getElem?_cons_succ, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
            Bool.or_eq_true, List.any_eq_true] at hnode
          obtain ⟨⟨⟨_, htlen⟩, hG1⟩, hG2⟩ := hnode
          match t, htlen, hG1, hG2 with
          | [], _, _, hG2 =>
              have hsubR : ∀ s ∈ r.root.dnf, s ∈ v.dnf := by
                intro s hs
                rcases hG2 s hs with ⟨x, hx, _⟩ | hin
                · cases hx
                · exact hin
              obtain ⟨tr, htr, hvr, hur, hszr⟩ :=
                treeResK1ToTreeRes_spec r hrv (fun h => hnil' (hsubR _ h))
              refine ⟨tr, by simp only [treeResK1NodeCase, htr], hvr,
                fun l' hl' => hsubR _ (hur l' hl'), ?_⟩
              have := hsz 0 tr.size (Nat.zero_le _) hszr
              omega
          | [x], _, hG1, hG2 =>
              have hsubL : ∀ s ∈ l.root.dnf, s = [x] ∨ s ∈ v.dnf := hG1
              have hsubR : ∀ s ∈ r.root.dnf, s = [negLit x] ∨ s ∈ v.dnf := by
                intro s hs
                rcases hG2 s hs with ⟨x', hx', rfl⟩ | hin
                · rw [List.mem_singleton] at hx'
                  exact Or.inl (by rw [hx'])
                · exact Or.inr hin
              have hnl : [] ∉ l.root.dnf := fun h => by
                rcases hsubL _ h with h' | h'
                · cases h'
                · exact hnil' h'
              have hnr : [] ∉ r.root.dnf := fun h => by
                rcases hsubR _ h with h' | h'
                · cases h'
                · exact hnil' h'
              obtain ⟨tl, htl, hvl, hul, hszl⟩ := treeResK1ToTreeRes_spec l hlv hnl
              obtain ⟨tr, htr, hvr, hur, hszr⟩ := treeResK1ToTreeRes_spec r hrv hnr
              obtain ⟨hvc, huc, hszc⟩ := cutCombine_spec x tl tr hvl hvr
              refine ⟨cutCombine x tl tr, by simp only [treeResK1NodeCase, htl, htr], hvc, ?_, ?_⟩
              · intro l' hl'
                rcases huc l' hl' with ⟨h1, h2⟩ | ⟨h1, h2⟩
                · rcases hsubL _ (hul l' h1) with h | h
                  · exact absurd (List.singleton_inj.mp h) h2
                  · exact h
                · rcases hsubR _ (hur l' h1) with h | h
                  · exact absurd (List.singleton_inj.mp h) h2
                  · exact h
              · have := hsz tl.size tr.size hszl hszr
                omega
          | _ :: _ :: _, htlen, _, _ => simp at htlen
      | andIntro t₁ t₂ t =>
          rw [hrule] at hnode
          simp only [TreeResKRule.toStep, ResKStep.isValid, List.getElem?_cons_zero,
            List.getElem?_cons_succ, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
            Bool.or_eq_true] at hnode
          obtain ⟨⟨⟨⟨⟨⟨hkF, ht₁⟩, ht₂⟩, htF⟩, hcover⟩, hG1⟩, hG2⟩ := hnode
          have htlen := isKDNF_eq_true_iff.mp hkF t htF
          match t, htlen, htF, hcover with
          | [], _, htF, _ => exact absurd htF hnil'
          | [y], _, htF, hcover =>
              by_cases hy : y ∈ t₁
              · have h1 : t₁ = [y] := term_eq_singleton hy (isKDNF_eq_true_iff.mp hkl t₁ ht₁)
                have hsubL : ∀ s ∈ l.root.dnf, s ∈ v.dnf := by
                  intro s hs
                  rcases hG1 s hs with rfl | hin
                  · rw [h1]
                    exact htF
                  · exact hin
                obtain ⟨tl, htl, hvl, hul, hszl⟩ :=
                  treeResK1ToTreeRes_spec l hlv (fun h => hnil' (hsubL _ h))
                refine ⟨tl, by simp only [treeResK1NodeCase, hy, ↓reduceIte, htl], hvl,
                  fun l' hl' => hsubL _ (hul l' hl'), ?_⟩
                have := hsz tl.size 0 hszl (Nat.zero_le _)
                omega
              · have hy2 : y ∈ t₂ := by
                  rcases hcover y (List.mem_singleton_self _) with h | h
                  · exact absurd h hy
                  · exact h
                have h2 : t₂ = [y] := term_eq_singleton hy2 (isKDNF_eq_true_iff.mp hkr t₂ ht₂)
                have hsubR : ∀ s ∈ r.root.dnf, s ∈ v.dnf := by
                  intro s hs
                  rcases hG2 s hs with rfl | hin
                  · rw [h2]
                    exact htF
                  · exact hin
                obtain ⟨tr, htr, hvr, hur, hszr⟩ :=
                  treeResK1ToTreeRes_spec r hrv (fun h => hnil' (hsubR _ h))
                refine ⟨tr, by simp only [treeResK1NodeCase, hy, ↓reduceIte, htr], hvr,
                  fun l' hl' => hsubR _ (hur l' hl'), ?_⟩
                have := hsz 0 tr.size (Nat.zero_le _) hszr
                omega
          | _ :: _ :: _, htlen, _, _ => simp at htlen

/-- Every `Tree-Res(1)` refutation yields a tree-like Resolution refutation with at most as many
nodes. -/
theorem treeResK1_to_treeRes {n : Nat} {cnf : CNF n} (π : TreeResKProof 1 cnf) :
    ∃ τ : TreeResProof cnf, τ.tree.size ≤ π.tree.nodeCount := by
  have hnil : [] ∉ π.tree.root.dnf := by rw [π.root_nil]; exact List.not_mem_nil
  obtain ⟨t, _, hv, hu, hsz⟩ := treeResK1ToTreeRes_spec π.tree π.valid hnil
  refine ⟨⟨t, hv, ?_⟩, hsz⟩
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro l hl
  have := hu l hl
  rw [π.root_nil] at this
  exact List.not_mem_nil this

/-- **`Tree-Res(1) ≤_p TreeRes`.** -/
theorem treeRes_p_simulates_treeResK1 : PSimulates treeResSystem (treeResKSystem 1) := by
  refine ⟨1, 1, fun {n cnf} π => ?_⟩
  obtain ⟨τ, hτ⟩ := treeResK1_to_treeRes π
  refine ⟨τ, ?_⟩
  show τ.tree.size ≤ 1 * (π.size + cnfSize cnf + n + 2) ^ 1
  have := nodeCount_le_treeSymbolSize π.tree
  simp only [TreeResKProof.size, Nat.pow_one, Nat.one_mul]
  omega

/-- **`Tree-Res(1) ≡_p TreeRes`** (both directions). -/
theorem treeResK1_p_equiv_treeRes :
    PSimulates (treeResKSystem 1) treeResSystem ∧ PSimulates treeResSystem (treeResKSystem 1) :=
  ⟨treeResK1_p_simulates_treeRes, treeRes_p_simulates_treeResK1⟩

/-! ## Section 2: Blackboard `Res(k)` Clause Space & Strahler Scheduling of `Tree-Res(k)` -/

/-- One transition of a blackboard `Res(k)` derivation: write the conclusion of a valid `ResKStep`
(an axiom download or an inference from lines currently on the board), or erase a line. -/
inductive ResKSpaceStep (n : Nat) where
  | infer (s : ResKStep n)
  | erase (i : Nat)
  deriving DecidableEq, Repr

/-- Effect of a blackboard transition on a configuration. -/
def ResKSpaceStep.next {n : Nat} (cfg : List (ResKDNF n)) : ResKSpaceStep n → List (ResKDNF n)
  | .infer s => cfg ++ [s.dnf]
  | .erase i => listRemoveIdx i cfg

/-- Validity of a blackboard transition relative to the current configuration. -/
def ResKSpaceStep.isValid {n : Nat} (k : Nat) (cnf : CNF n) (cfg : List (ResKDNF n)) :
    ResKSpaceStep n → Bool
  | .infer s => s.isValid k cnf cfg
  | .erase i => decide (i < cfg.length)

/-- Final configuration after running a list of transitions. -/
def resKSpaceRun {n : Nat} (cfg : List (ResKDNF n)) : List (ResKSpaceStep n) → List (ResKDNF n)
  | [] => cfg
  | s :: ss => resKSpaceRun (s.next cfg) ss

/-- All configurations visited (including the initial and final ones). -/
def resKSpaceTrace {n : Nat} (cfg : List (ResKDNF n)) :
    List (ResKSpaceStep n) → List (List (ResKDNF n))
  | [] => [cfg]
  | s :: ss => cfg :: resKSpaceTrace (s.next cfg) ss

/-- Sequential validity of a list of transitions. -/
def resKSpaceValid {n : Nat} (k : Nat) (cnf : CNF n) (cfg : List (ResKDNF n)) :
    List (ResKSpaceStep n) → Bool
  | [] => true
  | s :: ss => s.isValid k cnf cfg && resKSpaceValid k cnf (s.next cfg) ss

/-- `resKSpaceRun` distributes over concatenation. -/
theorem resKSpaceRun_append {n : Nat} (cfg : List (ResKDNF n)) (s₁ s₂ : List (ResKSpaceStep n)) :
    resKSpaceRun cfg (s₁ ++ s₂) = resKSpaceRun (resKSpaceRun cfg s₁) s₂ := by
  induction s₁ generalizing cfg with
  | nil => rfl
  | cons _ _ ih => simp only [List.cons_append, resKSpaceRun, ih]

/-- `resKSpaceValid` splits across concatenation. -/
theorem resKSpaceValid_append {n k : Nat} {cnf : CNF n} (cfg : List (ResKDNF n))
    (s₁ s₂ : List (ResKSpaceStep n)) :
    resKSpaceValid k cnf cfg (s₁ ++ s₂) =
      (resKSpaceValid k cnf cfg s₁ && resKSpaceValid k cnf (resKSpaceRun cfg s₁) s₂) := by
  induction s₁ generalizing cfg with
  | nil => simp only [List.nil_append, resKSpaceValid, resKSpaceRun, Bool.true_and]
  | cons _ _ ih => simp only [List.cons_append, resKSpaceValid, resKSpaceRun, ih, Bool.and_assoc]

/-- Configurations visited by a concatenation come from one of the two parts. -/
theorem mem_resKSpaceTrace_append {n : Nat} (cfg : List (ResKDNF n)) (s₁ s₂ : List (ResKSpaceStep n))
    {m : List (ResKDNF n)} (hm : m ∈ resKSpaceTrace cfg (s₁ ++ s₂)) :
    m ∈ resKSpaceTrace cfg s₁ ∨ m ∈ resKSpaceTrace (resKSpaceRun cfg s₁) s₂ := by
  induction s₁ generalizing cfg with
  | nil => exact Or.inr hm
  | cons _ _ ih =>
      simp only [List.cons_append, resKSpaceTrace] at hm
      rcases List.mem_cons.mp hm with rfl | hrest
      · exact Or.inl List.mem_cons_self
      · rcases ih _ hrest with h1 | h2
        · exact Or.inl (List.mem_cons_of_mem _ h1)
        · exact Or.inr h2

/-- Maximum configuration length along a trace. -/
def maxCfgLen {n : Nat} (tr : List (List (ResKDNF n))) : Nat :=
  tr.foldr (fun m acc => max m.length acc) 0

/-- Every visited configuration is bounded by `maxCfgLen`. -/
theorem length_le_maxCfgLen {n : Nat} :
    ∀ {tr : List (List (ResKDNF n))} {m : List (ResKDNF n)}, m ∈ tr → m.length ≤ maxCfgLen tr
  | [], _, h => by cases h
  | x :: xs, m, h => by
      simp only [maxCfgLen, List.foldr_cons]
      rcases List.mem_cons.mp h with rfl | h'
      · exact Nat.le_max_left _ _
      · exact Nat.le_trans (length_le_maxCfgLen h') (Nat.le_max_right _ _)

/-- `maxCfgLen` is bounded by any uniform configuration bound. -/
theorem maxCfgLen_le {n : Nat} {B : Nat} :
    ∀ {tr : List (List (ResKDNF n))}, (∀ m ∈ tr, m.length ≤ B) → maxCfgLen tr ≤ B
  | [], _ => Nat.zero_le _
  | x :: xs, h => by
      simp only [maxCfgLen, List.foldr_cons]
      exact Nat.max_le.mpr ⟨h x List.mem_cons_self,
        maxCfgLen_le (fun m hm => h m (List.mem_cons_of_mem _ hm))⟩

/-- A blackboard (DAG-like) `Res(k)` refutation: a valid run from the empty board ending in a
configuration containing the empty DNF. -/
structure DAGResKSpaceProof (k : Nat) {n : Nat} (cnf : CNF n) where
  steps : List (ResKSpaceStep n)
  valid : resKSpaceValid k cnf [] steps = true
  derives : ([] : ResKDNF n) ∈ resKSpaceRun [] steps

/-- Clause (line) space: the maximum number of `k`-DNF lines simultaneously on the board. -/
def DAGResKSpaceProof.clauseSpace {k n : Nat} {cnf : CNF n} (π : DAGResKSpaceProof k cnf) : Nat :=
  maxCfgLen (resKSpaceTrace [] π.steps)

/-- Every configuration of a blackboard refutation fits in its clause space. -/
theorem DAGResKSpaceProof.length_le_clauseSpace {k n : Nat} {cnf : CNF n}
    (π : DAGResKSpaceProof k cnf) {m : List (ResKDNF n)} (hm : m ∈ resKSpaceTrace [] π.steps) :
    m.length ≤ π.clauseSpace :=
  length_le_maxCfgLen hm

/-- Semantic invariant: valid runs keep every line true under a satisfying assignment. -/
theorem resKSpaceRun_sound {n k : Nat} {cnf : CNF n} {a : Assignment n} (ha : cnf.eval a = true) :
    ∀ (ss : List (ResKSpaceStep n)) (cfg : List (ResKDNF n)), (∀ F ∈ cfg, F.eval a = true) →
      resKSpaceValid k cnf cfg ss = true → ∀ F ∈ resKSpaceRun cfg ss, F.eval a = true
  | [], _, h, _ => h
  | s :: ss, cfg, h, hv => by
      simp only [resKSpaceValid, Bool.and_eq_true] at hv
      refine resKSpaceRun_sound ha ss (s.next cfg) ?_ hv.2
      cases s with
      | infer st =>
          intro F hF
          simp only [ResKSpaceStep.next, List.mem_append, List.mem_singleton] at hF
          rcases hF with hF | rfl
          · exact h F hF
          · exact ResKStep.sound ha h hv.1
      | erase i =>
          intro F hF
          exact h F (mem_of_mem_listRemoveIdx _ _ hF)

/-- **Soundness of blackboard `Res(k)`.** -/
theorem dagResKSpace_sound {k n : Nat} {cnf : CNF n} (π : DAGResKSpaceProof k cnf) :
    cnf.Unsatisfiable := by
  intro a
  cases ha : cnf.eval a with
  | false => rfl
  | true =>
      exfalso
      have h := resKSpaceRun_sound ha π.steps [] (fun _ h => by cases h) π.valid [] π.derives
      simp [ResKDNF.eval] at h

/-- Strahler-order schedule of a derivation tree on the blackboard, starting with `off` lines
already present: the subtree of larger Strahler rank is evaluated first, its root is kept, the
other subtree is evaluated, the conclusion is inferred, and both premises are erased. -/
def schedTree {n : Nat} (off : Nat) : BinDerivTree (TreeResKLabel n) → List (ResKSpaceStep n)
  | .leaf v => [.infer (.axiomClause v.leafAxiom), .infer (.weaken off v.dnf), .erase off]
  | .node v l r =>
      if strahlerRank l < strahlerRank r then
        schedTree off r ++ schedTree (off + 1) l ++
          [.infer (v.rule.toStep (off + 1) off v.dnf), .erase (off + 1), .erase off]
      else
        schedTree off l ++ schedTree (off + 1) r ++
          [.infer (v.rule.toStep off (off + 1) v.dnf), .erase (off + 1), .erase off]

/-- The three closing transitions of an internal node: infer, then erase both premises. -/
theorem schedTail_spec {n k : Nat} {cnf : CNF n} (p : List (ResKDNF n)) (A B : ResKDNF n)
    (st : ResKStep n) (hst : st.isValid k cnf (p ++ [A] ++ [B]) = true) :
    resKSpaceValid k cnf (p ++ [A] ++ [B])
        [.infer st, .erase (p.length + 1), .erase p.length] = true ∧
    resKSpaceRun (p ++ [A] ++ [B]) [.infer st, .erase (p.length + 1), .erase p.length] =
        p ++ [st.dnf] ∧
    ∀ m ∈ resKSpaceTrace (p ++ [A] ++ [B]) [.infer st, .erase (p.length + 1), .erase p.length],
      m.length ≤ p.length + 3 := by
  have e2 : listRemoveIdx (p.length + 1) (p ++ [A] ++ [B] ++ [st.dnf]) = p ++ A :: [st.dnf] := by
    have h := listRemoveIdx_append_cons (p ++ [A]) B [st.dnf]
    simp only [List.length_append, List.length_singleton] at h
    rw [show p ++ [A] ++ [B] ++ [st.dnf] = p ++ [A] ++ B :: [st.dnf] by simp, h]
    simp
  have e3 : listRemoveIdx p.length (p ++ A :: [st.dnf]) = p ++ [st.dnf] :=
    listRemoveIdx_append_cons p A [st.dnf]
  refine ⟨?_, ?_, ?_⟩
  · simp only [resKSpaceValid, ResKSpaceStep.isValid, ResKSpaceStep.next, hst, e2, e3,
      Bool.true_and, Bool.and_true]
    simp
  · simp only [resKSpaceRun, ResKSpaceStep.next, e2, e3]
  · intro m hm
    simp only [resKSpaceTrace, ResKSpaceStep.next, e2, e3, List.mem_cons, List.mem_singleton,
      List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl <;> simp

/-- Correctness and space bound of the Strahler schedule. -/
theorem schedTree_spec {k n : Nat} {cnf : CNF n} :
    ∀ (T : BinDerivTree (TreeResKLabel n)) (p : List (ResKDNF n)) (off : Nat), off = p.length →
      T.isValid (treeResKLeaf k cnf) (treeResKNode k cnf) = true →
      resKSpaceValid k cnf p (schedTree off T) = true ∧
      resKSpaceRun p (schedTree off T) = p ++ [T.root.dnf] ∧
      ∀ m ∈ resKSpaceTrace p (schedTree off T), m.length ≤ p.length + strahlerRank T + 1
  | .leaf v, p, off, hoff, hv => by
      subst hoff
      simp only [BinDerivTree.isValid, treeResKLeaf, Bool.and_eq_true] at hv
      have h1 : (ResKStep.axiomClause v.leafAxiom).isValid k cnf p = true := by
        rw [axiomClause_isValid_congr v.leafAxiom [] p]
        exact hv.1.2
      have h2 : (ResKStep.weaken p.length v.dnf).isValid k cnf
          (p ++ [clauseToDNF v.leafAxiom]) = true := by
        rw [weaken_isValid_congr (prev := [clauseToDNF v.leafAxiom]) (i := 0) v.dnf
          (getElem?_append_cons_length p [] _)]
        exact hv.2
      have e3 : listRemoveIdx p.length (p ++ [clauseToDNF v.leafAxiom] ++ [v.dnf]) =
          p ++ [v.dnf] := by
        have h := listRemoveIdx_append_cons p (clauseToDNF v.leafAxiom) [v.dnf]
        simpa using h
      refine ⟨?_, ?_, ?_⟩
      · simp only [schedTree, resKSpaceValid, ResKSpaceStep.isValid, ResKSpaceStep.next,
          ResKStep.dnf, h1, h2, Bool.true_and, Bool.and_true]
        simp
      · simp only [schedTree, resKSpaceRun, ResKSpaceStep.next, ResKStep.dnf, e3, BinDerivTree.root]
      · intro m hm
        simp only [schedTree, resKSpaceTrace, ResKSpaceStep.next, ResKStep.dnf, e3, List.mem_cons,
          List.mem_singleton, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl | rfl | rfl
        all_goals (try simp only [strahlerRank, List.length_append, List.length_singleton])
        all_goals omega
  | .node v l r, p, off, hoff, hv => by
      subst hoff
      simp only [BinDerivTree.isValid, treeResKNode, Bool.and_eq_true] at hv
      obtain ⟨⟨hlv, hrv⟩, _, hnode⟩ := hv
      have hsl := strahlerRank_pos l
      have hsr := strahlerRank_pos r
      have hSdef : strahlerRank (BinDerivTree.node v l r) =
          if strahlerRank l = strahlerRank r then strahlerRank l + 1
          else max (strahlerRank l) (strahlerRank r) := rfl
      by_cases hlt : strahlerRank l < strahlerRank r
      · have hS : strahlerRank (BinDerivTree.node v l r) = strahlerRank r := by
          rw [hSdef]
          simp only [Nat.ne_of_lt hlt, ↓reduceIte, Nat.max_eq_right (Nat.le_of_lt hlt)]
        obtain ⟨vr, runr, trr⟩ := schedTree_spec r p p.length rfl hrv
        obtain ⟨vl, runl, trl⟩ := schedTree_spec l (p ++ [r.root.dnf]) (p.length + 1)
          (by simp) hlv
        have hst : (v.rule.toStep (p.length + 1) p.length v.dnf).isValid k cnf
            (p ++ [r.root.dnf] ++ [l.root.dnf]) = true := by
          have g1 : GetElem?.getElem? (p ++ [r.root.dnf] ++ [l.root.dnf]) (p.length + 1) =
              [l.root.dnf, r.root.dnf][0]? := by simp
          have g2 : GetElem?.getElem? (p ++ [r.root.dnf] ++ [l.root.dnf]) p.length =
              [l.root.dnf, r.root.dnf][1]? := by simp
          rw [toStep_isValid_congr v.rule v.dnf g1 g2]
          exact hnode
        obtain ⟨vt, runt, trt⟩ := schedTail_spec p r.root.dnf l.root.dnf _ hst
        simp only [schedTree, hlt, ↓reduceIte]
        refine ⟨?_, ?_, ?_⟩
        · rw [resKSpaceValid_append, resKSpaceValid_append, resKSpaceRun_append, vr, runr, vl,
            runl, vt]
          rfl
        · rw [resKSpaceRun_append, resKSpaceRun_append, runr, runl, runt]
          simp [BinDerivTree.root]
        · intro m hm
          rcases mem_resKSpaceTrace_append _ _ _ hm with hm1 | hm3
          · rcases mem_resKSpaceTrace_append _ _ _ hm1 with hm1 | hm2
            · have := trr m hm1
              omega
            · rw [runr] at hm2
              have := trl m hm2
              simp only [List.length_append, List.length_singleton] at this
              omega
          · rw [resKSpaceRun_append, runr, runl] at hm3
            have := trt m hm3
            omega
      · have hb : strahlerRank l ≤ strahlerRank (BinDerivTree.node v l r) ∧
            strahlerRank r + 1 ≤ strahlerRank (BinDerivTree.node v l r) ∧
            2 ≤ strahlerRank (BinDerivTree.node v l r) := by
          by_cases heq : strahlerRank l = strahlerRank r
          · rw [hSdef]
            simp only [heq, ↓reduceIte]
            omega
          · rw [hSdef]
            simp only [heq, ↓reduceIte, Nat.max_eq_left (show strahlerRank r ≤ strahlerRank l by omega)]
            omega
        obtain ⟨vl, runl, trl⟩ := schedTree_spec l p p.length rfl hlv
        obtain ⟨vr, runr, trr⟩ := schedTree_spec r (p ++ [l.root.dnf]) (p.length + 1)
          (by simp) hrv
        have hst : (v.rule.toStep p.length (p.length + 1) v.dnf).isValid k cnf
            (p ++ [l.root.dnf] ++ [r.root.dnf]) = true := by
          have g1 : GetElem?.getElem? (p ++ [l.root.dnf] ++ [r.root.dnf]) p.length =
              [l.root.dnf, r.root.dnf][0]? := by simp
          have g2 : GetElem?.getElem? (p ++ [l.root.dnf] ++ [r.root.dnf]) (p.length + 1) =
              [l.root.dnf, r.root.dnf][1]? := by simp
          rw [toStep_isValid_congr v.rule v.dnf g1 g2]
          exact hnode
        obtain ⟨vt, runt, trt⟩ := schedTail_spec p l.root.dnf r.root.dnf _ hst
        simp only [schedTree, hlt, ↓reduceIte]
        refine ⟨?_, ?_, ?_⟩
        · rw [resKSpaceValid_append, resKSpaceValid_append, resKSpaceRun_append, vl, runl, vr,
            runr, vt]
          rfl
        · rw [resKSpaceRun_append, resKSpaceRun_append, runl, runr, runt]
          simp [BinDerivTree.root]
        · intro m hm
          rcases mem_resKSpaceTrace_append _ _ _ hm with hm1 | hm3
          · rcases mem_resKSpaceTrace_append _ _ _ hm1 with hm1 | hm2
            · have := trl m hm1
              omega
            · rw [runl] at hm2
              have := trr m hm2
              simp only [List.length_append, List.length_singleton] at this
              omega
          · rw [resKSpaceRun_append, runl, runr] at hm3
            have := trt m hm3
            omega

/-- The blackboard `Res(k)` refutation obtained by Strahler-scheduling a `Tree-Res(k)`
refutation. -/
def TreeResKProof.toSpace {k n : Nat} {cnf : CNF n} (π : TreeResKProof k cnf) :
    DAGResKSpaceProof k cnf where
  steps := schedTree 0 π.tree
  valid := (schedTree_spec π.tree [] 0 rfl π.valid).1
  derives := by
    rw [(schedTree_spec π.tree [] 0 rfl π.valid).2.1, π.root_nil]
    simp

/-- **Tree-space upper bound:** every `Tree-Res(k)` refutation runs on the blackboard in clause
space at most `strahlerRank + 1`. -/
theorem treeResK_space_le_strahler {k n : Nat} {cnf : CNF n} (π : TreeResKProof k cnf) :
    π.toSpace.clauseSpace ≤ strahlerRank π.tree + 1 :=
  maxCfgLen_le fun m hm => by
    have := (schedTree_spec π.tree [] 0 rfl π.valid).2.2 m hm
    simpa using this

/-- **Logarithmic tree-space upper bound:** clause space at most `Nat.log2 leaves + 2`. -/
theorem treeResK_space_le_log_leaves {k n : Nat} {cnf : CNF n} (π : TreeResKProof k cnf) :
    π.toSpace.clauseSpace ≤ Nat.log2 π.leaves + 2 := by
  have h1 := treeResK_space_le_strahler π
  have h2 := strahlerRank_le_log2_leaves π.tree
  dsimp only [TreeResKProof.leaves]
  omega

/-- **Space-to-size transfer:** if every blackboard `Res(k)` refutation of `cnf` needs clause
space greater than `s`, then every `Tree-Res(k)` refutation of `cnf` has at least `2 ^ (s - 1)`
leaves. -/
theorem two_pow_le_leaves_of_space_lb {k n : Nat} {cnf : CNF n} {s : Nat}
    (hlb : ∀ σ : DAGResKSpaceProof k cnf, s < σ.clauseSpace) (π : TreeResKProof k cnf) :
    2 ^ (s - 1) ≤ π.leaves := by
  have h1 := hlb π.toSpace
  have h2 := treeResK_space_le_log_leaves π
  have hpos : π.leaves ≠ 0 := by
    have := π.tree.leaves_pos
    dsimp only [TreeResKProof.leaves]
    omega
  calc 2 ^ (s - 1) ≤ 2 ^ (Nat.log2 π.leaves) := Nat.pow_le_pow_right (by decide) (by omega)
    _ ≤ π.leaves := Nat.log2_self_le hpos

/-- **Exact Esteban–Torán characterization for `Tree-Res(k)`:** consumptive tree-like blackboard
space of `Tree-Res(k)` derivations equals the Strahler number (instance of
`treeLike_formula_space_eq_strahler` with the `Tree-Res(k)` rules). -/
theorem treeResK_space_eq_strahler (k : Nat) {n : Nat} (cnf : CNF n) :
    (∀ π : TreeResKProof k cnf,
      ∃ σ : TreeBBDeriv (treeResKLeaf k cnf) (treeResKNode k cnf) π.tree.root,
        σ.formulaSpace = strahlerRank π.tree ∧ σ.stepTime = π.tree.nodeCount) ∧
    (∀ (goal : TreeResKLabel n) (σ : TreeBBDeriv (treeResKLeaf k cnf) (treeResKNode k cnf) goal),
      ∃ T : BinDerivTree (TreeResKLabel n),
        T.isValid (treeResKLeaf k cnf) (treeResKNode k cnf) = true ∧ T.root = goal ∧
          strahlerRank T ≤ σ.formulaSpace) :=
  ⟨fun π => (treeLike_formula_space_eq_strahler _ _).1 π.tree π.valid,
    (treeLike_formula_space_eq_strahler _ _).2⟩

/-! ## Section 3: The `k`-DNF Prover–Delayer Game -/

/-- Extension order on partial assignments. -/
def PALe {n : Nat} (ρ ρ' : PartialAssign n) : Prop :=
  ∀ v b, ρ v = some b → ρ' v = some b

/-- `PALe` is reflexive. -/
theorem PALe.refl {n : Nat} (ρ : PartialAssign n) : PALe ρ ρ := fun _ _ h => h

/-- `PALe` is transitive. -/
theorem PALe.trans {n : Nat} {ρ₁ ρ₂ ρ₃ : PartialAssign n} (h₁ : PALe ρ₁ ρ₂) (h₂ : PALe ρ₂ ρ₃) :
    PALe ρ₁ ρ₃ := fun v b h => h₂ v b (h₁ v b h)

/-- A partial assignment falsifies a term if it falsifies one of its literals. -/
def TermFalsified {n : Nat} (ρ : PartialAssign n) (t : ResKTerm n) : Prop :=
  ∃ l ∈ t, ρ l.var = some (!l.sign)

/-- A partial assignment satisfies a term if it satisfies all of its literals. -/
def TermSatisfied {n : Nat} (ρ : PartialAssign n) (t : ResKTerm n) : Prop :=
  ∀ l ∈ t, ρ l.var = some l.sign

/-- A partial assignment falsifies a DNF if it falsifies each of its terms. -/
def DNFFalsified {n : Nat} (ρ : PartialAssign n) (F : ResKDNF n) : Prop :=
  ∀ t ∈ F, TermFalsified ρ t

/-- Falsification of terms is preserved by extension. -/
theorem TermFalsified.mono {n : Nat} {ρ ρ' : PartialAssign n} {t : ResKTerm n}
    (hle : PALe ρ ρ') (h : TermFalsified ρ t) : TermFalsified ρ' t := by
  obtain ⟨l, hl, hρ⟩ := h
  exact ⟨l, hl, hle _ _ hρ⟩

/-- Falsification of DNFs is preserved by extension. -/
theorem DNFFalsified.mono {n : Nat} {ρ ρ' : PartialAssign n} {F : ResKDNF n}
    (hle : PALe ρ ρ') (h : DNFFalsified ρ F) : DNFFalsified ρ' F :=
  fun t ht => (h t ht).mono hle

/-- **Mass-splitting `k`-DNF Delayer.** Positions are partial assignments carrying a mass `w`.
A position falsifying an axiom has mass at most `1`. When the Prover queries a term `t` with
`|t| ≤ k`, the Delayer either answers "`t` false" or "`t` true" (keeping at least its mass), or
lets the Prover choose, splitting its mass between a position falsifying `t` and one satisfying
`t`. -/
structure KDNFMassDelayer (k : Nat) {n : Nat} (cnf : CNF n) where
  Pos : PartialAssign n → Nat → Prop
  axiom_mass : ∀ ρ w c, Pos ρ w → c ∈ cnf → DNFFalsified ρ (clauseToDNF c) → w ≤ 1
  query : ∀ ρ w, Pos ρ w → ∀ t : ResKTerm n, t.length ≤ k →
    (∃ ρ' w', Pos ρ' w' ∧ w ≤ w' ∧ PALe ρ ρ' ∧ TermFalsified ρ' t) ∨
    (∃ ρ' w', Pos ρ' w' ∧ w ≤ w' ∧ PALe ρ ρ' ∧ TermSatisfied ρ' t) ∨
    (∃ ρ₀ w₀ ρ₁ w₁, Pos ρ₀ w₀ ∧ Pos ρ₁ w₁ ∧ w ≤ w₀ + w₁ ∧ PALe ρ ρ₀ ∧ PALe ρ ρ₁ ∧
      TermFalsified ρ₀ t ∧ TermSatisfied ρ₁ t)

/-- **Mass lower-bound engine:** in a valid `Tree-Res(k)` derivation tree, any Delayer position
falsifying the root line has mass at most the number of leaves. -/
theorem KDNFMassDelayer.mass_le_leaves {k n : Nat} {cnf : CNF n} (D : KDNFMassDelayer k cnf) :
    ∀ T : BinDerivTree (TreeResKLabel n),
      T.isValid (treeResKLeaf k cnf) (treeResKNode k cnf) = true →
      ∀ ρ w, D.Pos ρ w → DNFFalsified ρ T.root.dnf → w ≤ T.leaves
  | .leaf v, hv, ρ, w, hpos, hfals => by
      simp only [BinDerivTree.isValid, treeResKLeaf, Bool.and_eq_true] at hv
      obtain ⟨⟨_, hax⟩, hw⟩ := hv
      simp only [ResKStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hax
      simp only [ResKStep.isValid, List.getElem?_cons_zero, Bool.and_eq_true, List.all_eq_true,
        List.any_eq_true] at hw
      have hG : DNFFalsified ρ (clauseToDNF v.leafAxiom) := by
        intro t ht
        obtain ⟨s, hs, hsub⟩ := hw.2 t ht
        obtain ⟨l, hl, hρ⟩ := hfals s hs
        exact ⟨l, termSubBool_eq_true_iff.mp hsub l hl, hρ⟩
      exact D.axiom_mass ρ w _ hpos hax.2 hG
  | .node v l r, hv, ρ, w, hpos, hfals => by
      simp only [BinDerivTree.isValid, treeResKNode, Bool.and_eq_true] at hv
      obtain ⟨⟨hlv, hrv⟩, hint, hnode⟩ := hv
      have ihl := D.mass_le_leaves l hlv
      have ihr := D.mass_le_leaves r hrv
      have hF : DNFFalsified ρ v.dnf := hfals
      simp only [BinDerivTree.leaves]
      cases hrule : v.rule with
      | axiomLeaf c =>
          rw [hrule] at hint
          simp [TreeResKRule.isInternal] at hint
      | cut t =>
          rw [hrule] at hnode
          simp only [TreeResKRule.toStep, ResKStep.isValid, List.getElem?_cons_zero,
            List.getElem?_cons_succ, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
            Bool.or_eq_true, List.any_eq_true] at hnode
          obtain ⟨⟨⟨_, htlen⟩, hG1⟩, hG2⟩ := hnode
          have hleft : ∀ ρ', PALe ρ ρ' → TermFalsified ρ' t → DNFFalsified ρ' l.root.dnf := by
            intro ρ' hle hf s hs
            rcases hG1 s hs with rfl | hin
            · exact hf
            · exact (hF s hin).mono hle
          have hright : ∀ ρ', PALe ρ ρ' → TermSatisfied ρ' t → DNFFalsified ρ' r.root.dnf := by
            intro ρ' hle hsat s hs
            rcases hG2 s hs with ⟨x, hx, rfl⟩ | hin
            · refine ⟨negLit x, List.mem_singleton_self _, ?_⟩
              simp only [negLit, Bool.not_not]
              exact hsat x hx
            · exact (hF s hin).mono hle
          rcases D.query ρ w hpos t htlen with
            ⟨ρ', w', hp', hww, hle, hf⟩ | ⟨ρ', w', hp', hww, hle, hs⟩ |
            ⟨ρ₀, w₀, ρ₁, w₁, h0, h1, hsum, hle0, hle1, hf0, hs1⟩
          · have := ihl ρ' w' hp' (hleft ρ' hle hf)
            omega
          · have := ihr ρ' w' hp' (hright ρ' hle hs)
            omega
          · have a0 := ihl ρ₀ w₀ h0 (hleft ρ₀ hle0 hf0)
            have a1 := ihr ρ₁ w₁ h1 (hright ρ₁ hle1 hs1)
            omega
      | andIntro t₁ t₂ t =>
          rw [hrule] at hnode
          simp only [TreeResKRule.toStep, ResKStep.isValid, List.getElem?_cons_zero,
            List.getElem?_cons_succ, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
            Bool.or_eq_true] at hnode
          obtain ⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, htF⟩, hcover⟩, hG1⟩, hG2⟩ := hnode
          obtain ⟨x, hx, hρx⟩ := hF t htF
          rcases hcover x hx with hx1 | hx2
          · have hf : DNFFalsified ρ l.root.dnf := by
              intro s hs
              rcases hG1 s hs with rfl | hin
              · exact ⟨x, hx1, hρx⟩
              · exact hF s hin
            have := ihl ρ w hpos hf
            omega
          · have hf : DNFFalsified ρ r.root.dnf := by
              intro s hs
              rcases hG2 s hs with rfl | hin
              · exact ⟨x, hx2, hρx⟩
              · exact hF s hin
            have := ihr ρ w hpos hf
            omega

/-- **Points `k`-DNF Delayer.** Positions carry a score; a position falsifying an axiom has score
at least `p`. On a `k`-term query the Delayer answers (score unchanged) or lets the Prover choose
(both resulting positions earn one point). -/
structure KDNFDelayer (k : Nat) {n : Nat} (cnf : CNF n) (p : Nat) where
  Pos : PartialAssign n → Nat → Prop
  start : Pos (emptyAssign n) 0
  axiom_score : ∀ ρ s c, Pos ρ s → c ∈ cnf → DNFFalsified ρ (clauseToDNF c) → p ≤ s
  query : ∀ ρ s, Pos ρ s → ∀ t : ResKTerm n, t.length ≤ k →
    (∃ ρ', Pos ρ' s ∧ PALe ρ ρ' ∧ TermFalsified ρ' t) ∨
    (∃ ρ', Pos ρ' s ∧ PALe ρ ρ' ∧ TermSatisfied ρ' t) ∨
    (∃ ρ₀ ρ₁, Pos ρ₀ (s + 1) ∧ Pos ρ₁ (s + 1) ∧ PALe ρ ρ₀ ∧ PALe ρ ρ₁ ∧
      TermFalsified ρ₀ t ∧ TermSatisfied ρ₁ t)

/-- A points Delayer induces a mass Delayer with mass `2 ^ (p - score)`. -/
def KDNFDelayer.toMass {k n p : Nat} {cnf : CNF n} (D : KDNFDelayer k cnf p) :
    KDNFMassDelayer k cnf where
  Pos ρ w := ∃ s, D.Pos ρ s ∧ w = 2 ^ (p - s)
  axiom_mass := by
    rintro ρ w c ⟨s, hs, rfl⟩ hc hf
    have := D.axiom_score ρ s c hs hc hf
    rw [Nat.sub_eq_zero_of_le this]
    simp
  query := by
    rintro ρ w ⟨s, hs, rfl⟩ t ht
    rcases D.query ρ s hs t ht with ⟨ρ', h1, h2, h3⟩ | ⟨ρ', h1, h2, h3⟩ |
        ⟨ρ₀, ρ₁, h0, h1, hl0, hl1, hf, hs'⟩
    · exact Or.inl ⟨ρ', _, ⟨s, h1, rfl⟩, le_refl _, h2, h3⟩
    · exact Or.inr (Or.inl ⟨ρ', _, ⟨s, h1, rfl⟩, le_refl _, h2, h3⟩)
    · refine Or.inr (Or.inr ⟨ρ₀, _, ρ₁, _, ⟨s + 1, h0, rfl⟩, ⟨s + 1, h1, rfl⟩, ?_, hl0, hl1, hf, hs'⟩)
      by_cases hps : s < p
      · rw [show p - s = (p - (s + 1)) + 1 by omega, Nat.pow_succ]
        omega
      · rw [show p - s = 0 by omega]
        have := Nat.one_le_two_pow (n := p - (s + 1))
        simp only [Nat.pow_zero]
        omega

/-- **`k`-DNF Prover–Delayer lower bound:** a Delayer guaranteed `p` points forces every
`Tree-Res(k)` refutation to have at least `2 ^ p` leaves. -/
theorem kdnfDelayer_leaves_ge {k n p : Nat} {cnf : CNF n} (D : KDNFDelayer k cnf p)
    (π : TreeResKProof k cnf) : 2 ^ p ≤ π.leaves := by
  have h := D.toMass.mass_le_leaves π.tree π.valid (emptyAssign n) (2 ^ p) ⟨0, D.start, by simp⟩
    (by rw [π.root_nil]; intro t ht; cases ht)
  exact h

/-- **Mass lower bound for refutations:** a mass Delayer position of mass `w` at the empty
assignment forces at least `w` leaves. -/
theorem kdnfMassDelayer_leaves_ge {k n : Nat} {cnf : CNF n} (D : KDNFMassDelayer k cnf) {w : Nat}
    (hw : D.Pos (emptyAssign n) w) (π : TreeResKProof k cnf) : w ≤ π.leaves :=
  D.mass_le_leaves π.tree π.valid (emptyAssign n) w hw (by rw [π.root_nil]; intro t ht; cases ht)

end PNP.TreeResKAndSpaceCore
