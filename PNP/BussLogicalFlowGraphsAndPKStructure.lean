/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BussRenamingFregeEquivEF

/-!
# Buss (1995) Logical Flow Graphs, Propositional Sequent Calculus `PK`, and Cut-Structure Bounds

This module formalizes the propositional sequent calculus `PK` over binary propositional formulas
(`BForm`), Samuel R. Buss's **Logical Flow Graphs (`LFG`)** (Buss 1991, 1995), structural
acyclicity and cycle-characterization theorems, Carbone–Semmes / Buss contraction-branching
path-counting bounds, and the bidirectional polynomial equivalence `PK ≡_p Frege` placing `PK`
inside the full Buss (1995) simulation lattice:

1. **Propositional Sequent Calculus `PK` (`Section 1`):**
   - Context-splitting Gentzen sequent calculus `PKDeriv (allowCut : Bool) Γ Δ` over `BForm`
     (with `ax`, `botL`, `topR`, `weakL/R`, `contrL/R`, `exchL/R`, `negL/R`, `andL1/2`, `andR`,
     `orL`, `orR1/2`, `impL/R`, and `allowCut`-gated `cut`).
   - Exact structural metrics (`proofLines`, `proofLeaves`, `axLeaves`, `proofHeight`, `proofSize`,
     `cutCount`, `contrCount`, `maxCutSize`, `maxCutDepth`) and choice-free semantic soundness
     (`pkDeriv_sound`, `pkDeriv_tautology`).
2. **Buss's Logical Flow Graphs (`Section 2`):**
   - Occurrence vertices `OccNode` (`addr`, `side`, `idx`, `sub`), formula lookup `occForm`, signed
     polarity `occPolarity`, and computable adjacency `lfgNext` defining `LFGEdge d k u v` with
     edge kinds `EdgeKind` (`logical`, `structural`, `axiom`, `cut`).
   - Exact invariants: formula preservation (`lfgEdge_form_eq`), polarity & depth transition
     (`lfgEdge_spec`), out-degree `≤ 1` on every positive occurrence (`lfgNext_pos_len_le_one`),
     and global out-degree `≤ 2` (`lfgNext_len_le_two_and_contrFree`).
   - Strict potential function `lfgPotential` yielding unconditional **cut-free acyclicity**
     (`cutFreePK_lfg_acyclic`), **cut-free path-length bound** `≤ 2 * d.proofHeight + 1`
     (`cutFreePK_lfg_path_len_le`), **cut-free polarity monotonicity**, and **at-most-one-axiom**
     traversal (`cutFreePK_lfg_at_most_one_axiom`).
3. **Cut-Structure, Cycles, & Contraction-Branching Bounds (`Section 3`):**
   - **General `PK` cycle characterization (`pk_lfg_cycle_requires_cut_and_ax`):** every directed
     LFG cycle in any `PK` proof must traverse BOTH at least one `cut` edge AND at least one
     `axiom` edge.
   - **Non-vacuous witnesses:** a concrete 9-line `PK` derivation (`pkCycleWitness`) exhibiting a
     verified directed LFG cycle (`pkCycleWitness_has_cycle`), and a tight cut-free contraction
     witness (`contrBranchWitness`) realizing `2 = 2 ^ 1` distinct maximal LFG paths.
   - **Cut-formula & path-length bounds (`pk_cut_edge_bounded`, `pk_lfg_path_len_with_cuts_le`):**
     every cut edge carries a formula of size `≤ maxCutSize` and depth `≤ maxCutDepth`, and any
     path with `c` cut edges has length `≤ (c + 1) * (2 * d.proofHeight + 1) + c`.
   - **Contraction-free determinism (`contrFreePK_lfg_out_unique`)** and **Carbone–Semmes / Buss
     exponential contraction-branching bound (`cutFreePK_maxPaths_le_two_pow_contr`):** from any
     occurrence in a cut-free `PK` derivation, the number of maximal directed LFG paths is at most
     `2 ^ d.contrCount` (hence `Nat.log2 M ≤ d.contrCount` when `M` distinct paths exist).
4. **Polynomial Equivalence `PK ≡_p Frege` & Buss (1995) Simulation Lattice (`Section 4`):**
   - Constructive compilers `pkToTreeFrege`, `pkToDAGFrege` (`O(S^2)`), `treeFregeToPK` (`O(S)`),
     and `dagFregeToPK` (`O(S^3)`), proving `pk_p_equiv_treeFrege`, `pk_p_equiv_dagFrege`, and
     the unified simulation lattice theorem `buss95_pk_frege_ef_lattice`.

## References

- Samuel R. Buss, *Some remarks on lengths of propositional proofs*, Arch. Math. Logic
  34(6):377–394, 1995, `doi:10.1007/BF02391554`.
- Samuel R. Buss, *The undecidability of `k`-provability*, Ann. Pure Appl. Logic 53(1):75–102,
  1991.
- Alessandra Carbone and Stephen Semmes, *A Graphic Way of Looking at Proofs*, Springer
  Monographs in Mathematics, 2000.
-/

set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.BussLogicalFlowGraphsAndPKStructure

open PNP.FregeTreeAndDepth
open PNP.FregeTreeAndLogDepth
open PNP.ExtendedAndSubstitutionFrege
open PNP.RenamingAndTreeSubstitutionFregeCore
open PNP.BussRenamingFregeEquivEF

/-! ## Section 1: Propositional Sequent Calculus `PK` over `BForm` -/

/-- Conjunction evaluation of an antecedent list `Γ` under truth assignment `ρ`. -/
def listConjEval (ρ : Nat → Bool) : List BForm → Bool
  | [] => true
  | φ :: Γ => φ.bEval ρ && listConjEval ρ Γ

/-- Disjunction evaluation of a succedent list `Δ` under truth assignment `ρ`. -/
def listDisjEval (ρ : Nat → Bool) : List BForm → Bool
  | [] => false
  | φ :: Δ => φ.bEval ρ || listDisjEval ρ Δ

/-- Semantic truth value of a sequent `Γ ⊢ Δ` under assignment `ρ`. -/
def seqEval (ρ : Nat → Bool) (Γ Δ : List BForm) : Bool :=
  !(listConjEval ρ Γ) || listDisjEval ρ Δ

/-- Semantic validity of a propositional sequent `Γ ⊢ Δ`. -/
def SeqValid (Γ Δ : List BForm) : Prop :=
  ∀ ρ : Nat → Bool, seqEval ρ Γ Δ = true

private theorem listConjEval_append (ρ : Nat → Bool) (xs ys : List BForm) :
    listConjEval ρ (xs ++ ys) = (listConjEval ρ xs && listConjEval ρ ys) := by
  induction xs with
  | nil => simp [listConjEval]
  | cons x xs ih => simp [listConjEval, ih, Bool.and_assoc]

private theorem listDisjEval_append (ρ : Nat → Bool) (xs ys : List BForm) :
    listDisjEval ρ (xs ++ ys) = (listDisjEval ρ xs || listDisjEval ρ ys) := by
  induction xs with
  | nil => simp [listDisjEval]
  | cons x xs ih => simp [listDisjEval, ih, Bool.or_assoc]

/-- Sum of `BForm.bSize` across a formula list. -/
def listBSize (xs : List BForm) : Nat :=
  (xs.map BForm.bSize).sum

private theorem listBSize_append (xs ys : List BForm) :
    listBSize (xs ++ ys) = listBSize xs + listBSize ys := by
  simp [listBSize, List.map_append, List.sum_append]

private theorem listBSize_nil : listBSize [] = 0 := rfl
private theorem listBSize_cons (x : BForm) (xs : List BForm) :
    listBSize (x :: xs) = x.bSize + listBSize xs := rfl

private theorem list_length_le_listBSize (xs : List BForm) :
    xs.length ≤ listBSize xs := by
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons x xs ih =>
      have hx := x.bSize_pos
      simp only [List.length_cons, listBSize, List.map_cons, List.sum_cons] at ih ⊢
      omega

/-- Exact symbol size of a sequent `Γ ⊢ Δ` (`≥ 1`). -/
def seqSize (Γ Δ : List BForm) : Nat :=
  listBSize Γ + listBSize Δ + 1

/-- Context-splitting Gentzen propositional sequent calculus `PK` over `BForm`, parameterized by
`allowCut : Bool` (`false` = cut-free `PK`, `true` = full `PK` with cut). -/
inductive PKDeriv (allowCut : Bool) : List BForm → List BForm → Type where
  | ax (φ : BForm) : PKDeriv allowCut [φ] [φ]
  | botL : PKDeriv allowCut [.bot] []
  | topR : PKDeriv allowCut [] [.top]
  | weakL (φ : BForm) {Γ Δ : List BForm} (d : PKDeriv allowCut Γ Δ) :
      PKDeriv allowCut (φ :: Γ) Δ
  | weakR (φ : BForm) {Γ Δ : List BForm} (d : PKDeriv allowCut Γ Δ) :
      PKDeriv allowCut Γ (φ :: Δ)
  | contrL (φ : BForm) {Γ Δ : List BForm} (d : PKDeriv allowCut (φ :: φ :: Γ) Δ) :
      PKDeriv allowCut (φ :: Γ) Δ
  | contrR (φ : BForm) {Γ Δ : List BForm} (d : PKDeriv allowCut Γ (φ :: φ :: Δ)) :
      PKDeriv allowCut Γ (φ :: Δ)
  | exchL {Γ₁ Γ₂ Δ : List BForm} (φ ψ : BForm)
      (d : PKDeriv allowCut (Γ₁ ++ φ :: ψ :: Γ₂) Δ) :
      PKDeriv allowCut (Γ₁ ++ ψ :: φ :: Γ₂) Δ
  | exchR {Γ Δ₁ Δ₂ : List BForm} (φ ψ : BForm)
      (d : PKDeriv allowCut Γ (Δ₁ ++ φ :: ψ :: Δ₂)) :
      PKDeriv allowCut Γ (Δ₁ ++ ψ :: φ :: Δ₂)
  | negL {φ : BForm} {Γ Δ : List BForm} (d : PKDeriv allowCut Γ (φ :: Δ)) :
      PKDeriv allowCut (.neg φ :: Γ) Δ
  | negR {φ : BForm} {Γ Δ : List BForm} (d : PKDeriv allowCut (φ :: Γ) Δ) :
      PKDeriv allowCut Γ (.neg φ :: Δ)
  | andL1 {φ ψ : BForm} {Γ Δ : List BForm} (d : PKDeriv allowCut (φ :: Γ) Δ) :
      PKDeriv allowCut (.and φ ψ :: Γ) Δ
  | andL2 {φ ψ : BForm} {Γ Δ : List BForm} (d : PKDeriv allowCut (ψ :: Γ) Δ) :
      PKDeriv allowCut (.and φ ψ :: Γ) Δ
  | andR {φ ψ : BForm} {Γ₁ Γ₂ Δ₁ Δ₂ : List BForm}
      (d₁ : PKDeriv allowCut Γ₁ (φ :: Δ₁)) (d₂ : PKDeriv allowCut Γ₂ (ψ :: Δ₂)) :
      PKDeriv allowCut (Γ₁ ++ Γ₂) (.and φ ψ :: (Δ₁ ++ Δ₂))
  | orL {φ ψ : BForm} {Γ₁ Γ₂ Δ₁ Δ₂ : List BForm}
      (d₁ : PKDeriv allowCut (φ :: Γ₁) Δ₁) (d₂ : PKDeriv allowCut (ψ :: Γ₂) Δ₂) :
      PKDeriv allowCut (.or φ ψ :: (Γ₁ ++ Γ₂)) (Δ₁ ++ Δ₂)
  | orR1 {φ ψ : BForm} {Γ Δ : List BForm} (d : PKDeriv allowCut Γ (φ :: Δ)) :
      PKDeriv allowCut Γ (.or φ ψ :: Δ)
  | orR2 {φ ψ : BForm} {Γ Δ : List BForm} (d : PKDeriv allowCut Γ (ψ :: Δ)) :
      PKDeriv allowCut Γ (.or φ ψ :: Δ)
  | impL {φ ψ : BForm} {Γ₁ Γ₂ Δ₁ Δ₂ : List BForm}
      (d₁ : PKDeriv allowCut Γ₁ (φ :: Δ₁)) (d₂ : PKDeriv allowCut (ψ :: Γ₂) Δ₂) :
      PKDeriv allowCut (.imp φ ψ :: (Γ₁ ++ Γ₂)) (Δ₁ ++ Δ₂)
  | impR {φ ψ : BForm} {Γ Δ : List BForm} (d : PKDeriv allowCut (φ :: Γ) (ψ :: Δ)) :
      PKDeriv allowCut Γ (.imp φ ψ :: Δ)
  | cut {φ : BForm} {Γ₁ Γ₂ Δ₁ Δ₂ : List BForm} (h : allowCut = true)
      (d₁ : PKDeriv allowCut Γ₁ (φ :: Δ₁)) (d₂ : PKDeriv allowCut (φ :: Γ₂) Δ₂) :
      PKDeriv allowCut (Γ₁ ++ Γ₂) (Δ₁ ++ Δ₂)

/-- Total number of sequent inferences (nodes) in a `PKDeriv` tree (`≥ 1`). -/
def PKDeriv.proofLines {allowCut : Bool} : {Γ Δ : List BForm} → PKDeriv allowCut Γ Δ → Nat
  | _, _, .ax _ | _, _, .botL | _, _, .topR => 1
  | _, _, .weakL _ d | _, _, .weakR _ d | _, _, .contrL _ d | _, _, .contrR _ d
  | _, _, .exchL _ _ d | _, _, .exchR _ _ d | _, _, .negL d | _, _, .negR d
  | _, _, .andL1 d | _, _, .andL2 d | _, _, .orR1 d | _, _, .orR2 d | _, _, .impR d => d.proofLines + 1
  | _, _, .andR d₁ d₂ | _, _, .orL d₁ d₂ | _, _, .impL d₁ d₂ | _, _, .cut _ d₁ d₂ =>
      d₁.proofLines + d₂.proofLines + 1

/-- Number of leaves (`ax`, `botL`, `topR`) in a `PKDeriv` tree (`≥ 1`). -/
def PKDeriv.proofLeaves {allowCut : Bool} : {Γ Δ : List BForm} → PKDeriv allowCut Γ Δ → Nat
  | _, _, .ax _ | _, _, .botL | _, _, .topR => 1
  | _, _, .weakL _ d | _, _, .weakR _ d | _, _, .contrL _ d | _, _, .contrR _ d
  | _, _, .exchL _ _ d | _, _, .exchR _ _ d | _, _, .negL d | _, _, .negR d
  | _, _, .andL1 d | _, _, .andL2 d | _, _, .orR1 d | _, _, .orR2 d | _, _, .impR d => d.proofLeaves
  | _, _, .andR d₁ d₂ | _, _, .orL d₁ d₂ | _, _, .impL d₁ d₂ | _, _, .cut _ d₁ d₂ =>
      d₁.proofLeaves + d₂.proofLeaves

/-- Number of `ax` (identity axiom) leaves in a `PKDeriv` tree. -/
def PKDeriv.axLeaves {allowCut : Bool} : {Γ Δ : List BForm} → PKDeriv allowCut Γ Δ → Nat
  | _, _, .ax _ => 1
  | _, _, .botL | _, _, .topR => 0
  | _, _, .weakL _ d | _, _, .weakR _ d | _, _, .contrL _ d | _, _, .contrR _ d
  | _, _, .exchL _ _ d | _, _, .exchR _ _ d | _, _, .negL d | _, _, .negR d
  | _, _, .andL1 d | _, _, .andL2 d | _, _, .orR1 d | _, _, .orR2 d | _, _, .impR d => d.axLeaves
  | _, _, .andR d₁ d₂ | _, _, .orL d₁ d₂ | _, _, .impL d₁ d₂ | _, _, .cut _ d₁ d₂ =>
      d₁.axLeaves + d₂.axLeaves

/-- Proof-tree height (maximum number of edges from root to a leaf; `0` on leaves). -/
def PKDeriv.proofHeight {allowCut : Bool} : {Γ Δ : List BForm} → PKDeriv allowCut Γ Δ → Nat
  | _, _, .ax _ | _, _, .botL | _, _, .topR => 0
  | _, _, .weakL _ d | _, _, .weakR _ d | _, _, .contrL _ d | _, _, .contrR _ d
  | _, _, .exchL _ _ d | _, _, .exchR _ _ d | _, _, .negL d | _, _, .negR d
  | _, _, .andL1 d | _, _, .andL2 d | _, _, .orR1 d | _, _, .orR2 d | _, _, .impR d => d.proofHeight + 1
  | _, _, .andR d₁ d₂ | _, _, .orL d₁ d₂ | _, _, .impL d₁ d₂ | _, _, .cut _ d₁ d₂ =>
      max d₁.proofHeight d₂.proofHeight + 1

/-- Total symbol size of a `PKDeriv` tree: sum of `seqSize Γ Δ` over every node. -/
def PKDeriv.proofSize {allowCut : Bool} {Γ Δ : List BForm} : PKDeriv allowCut Γ Δ → Nat
  | .ax φ => seqSize [φ] [φ]
  | .botL => seqSize [.bot] []
  | .topR => seqSize [] [.top]
  | .weakL φ (Γ := G) (Δ := D) d => seqSize (φ :: G) D + d.proofSize
  | .weakR φ (Γ := G) (Δ := D) d => seqSize G (φ :: D) + d.proofSize
  | .contrL φ (Γ := G) (Δ := D) d => seqSize (φ :: G) D + d.proofSize
  | .contrR φ (Γ := G) (Δ := D) d => seqSize G (φ :: D) + d.proofSize
  | .exchL (Γ₁ := G1) (Γ₂ := G2) (Δ := D) φ ψ d => seqSize (G1 ++ ψ :: φ :: G2) D + d.proofSize
  | .exchR (Γ := G) (Δ₁ := D1) (Δ₂ := D2) φ ψ d => seqSize G (D1 ++ ψ :: φ :: D2) + d.proofSize
  | .negL (φ := φ) (Γ := G) (Δ := D) d => seqSize (.neg φ :: G) D + d.proofSize
  | .negR (φ := φ) (Γ := G) (Δ := D) d => seqSize G (.neg φ :: D) + d.proofSize
  | .andL1 (φ := φ) (ψ := ψ) (Γ := G) (Δ := D) d => seqSize (.and φ ψ :: G) D + d.proofSize
  | .andL2 (φ := φ) (ψ := ψ) (Γ := G) (Δ := D) d => seqSize (.and φ ψ :: G) D + d.proofSize
  | .andR (φ := φ) (ψ := ψ) (Γ₁ := G1) (Γ₂ := G2) (Δ₁ := D1) (Δ₂ := D2) d₁ d₂ =>
      seqSize (G1 ++ G2) (.and φ ψ :: (D1 ++ D2)) + d₁.proofSize + d₂.proofSize
  | .orL (φ := φ) (ψ := ψ) (Γ₁ := G1) (Γ₂ := G2) (Δ₁ := D1) (Δ₂ := D2) d₁ d₂ =>
      seqSize (.or φ ψ :: (G1 ++ G2)) (D1 ++ D2) + d₁.proofSize + d₂.proofSize
  | .orR1 (φ := φ) (ψ := ψ) (Γ := G) (Δ := D) d => seqSize G (.or φ ψ :: D) + d.proofSize
  | .orR2 (φ := φ) (ψ := ψ) (Γ := G) (Δ := D) d => seqSize G (.or φ ψ :: D) + d.proofSize
  | .impL (φ := φ) (ψ := ψ) (Γ₁ := G1) (Γ₂ := G2) (Δ₁ := D1) (Δ₂ := D2) d₁ d₂ =>
      seqSize (.imp φ ψ :: (G1 ++ G2)) (D1 ++ D2) + d₁.proofSize + d₂.proofSize
  | .impR (φ := φ) (ψ := ψ) (Γ := G) (Δ := D) d => seqSize G (.imp φ ψ :: D) + d.proofSize
  | .cut (Γ₁ := G1) (Γ₂ := G2) (Δ₁ := D1) (Δ₂ := D2) _ d₁ d₂ =>
      seqSize (G1 ++ G2) (D1 ++ D2) + d₁.proofSize + d₂.proofSize

/-- Total number of `cut` rules appearing in a `PKDeriv`. -/
def PKDeriv.cutCount {allowCut : Bool} : {Γ Δ : List BForm} → PKDeriv allowCut Γ Δ → Nat
  | _, _, .ax _ | _, _, .botL | _, _, .topR => 0
  | _, _, .weakL _ d | _, _, .weakR _ d | _, _, .contrL _ d | _, _, .contrR _ d
  | _, _, .exchL _ _ d | _, _, .exchR _ _ d | _, _, .negL d | _, _, .negR d
  | _, _, .andL1 d | _, _, .andL2 d | _, _, .orR1 d | _, _, .orR2 d | _, _, .impR d => d.cutCount
  | _, _, .andR d₁ d₂ | _, _, .orL d₁ d₂ | _, _, .impL d₁ d₂ => d₁.cutCount + d₂.cutCount
  | _, _, .cut _ d₁ d₂ => d₁.cutCount + d₂.cutCount + 1

/-- Total number of contraction rules (`contrL`, `contrR`) appearing in a `PKDeriv`. -/
def PKDeriv.contrCount {allowCut : Bool} : {Γ Δ : List BForm} → PKDeriv allowCut Γ Δ → Nat
  | _, _, .ax _ | _, _, .botL | _, _, .topR => 0
  | _, _, .contrL _ d | _, _, .contrR _ d => d.contrCount + 1
  | _, _, .weakL _ d | _, _, .weakR _ d | _, _, .exchL _ _ d | _, _, .exchR _ _ d
  | _, _, .negL d | _, _, .negR d | _, _, .andL1 d | _, _, .andL2 d
  | _, _, .orR1 d | _, _, .orR2 d | _, _, .impR d => d.contrCount
  | _, _, .andR d₁ d₂ | _, _, .orL d₁ d₂ | _, _, .impL d₁ d₂ | _, _, .cut _ d₁ d₂ =>
      d₁.contrCount + d₂.contrCount

/-- Maximum `bSize` among all cut formulas in a `PKDeriv` (`0` if cut-free). -/
def PKDeriv.maxCutSize {allowCut : Bool} : {Γ Δ : List BForm} → PKDeriv allowCut Γ Δ → Nat
  | _, _, .ax _ | _, _, .botL | _, _, .topR => 0
  | _, _, .weakL _ d | _, _, .weakR _ d | _, _, .contrL _ d | _, _, .contrR _ d
  | _, _, .exchL _ _ d | _, _, .exchR _ _ d | _, _, .negL d | _, _, .negR d
  | _, _, .andL1 d | _, _, .andL2 d | _, _, .orR1 d | _, _, .orR2 d | _, _, .impR d => d.maxCutSize
  | _, _, .andR d₁ d₂ | _, _, .orL d₁ d₂ | _, _, .impL d₁ d₂ => max d₁.maxCutSize d₂.maxCutSize
  | _, _, .cut (φ := φ) _ d₁ d₂ => max φ.bSize (max d₁.maxCutSize d₂.maxCutSize)

/-- Maximum `bDepth` among all cut formulas in a `PKDeriv` (`0` if cut-free). -/
def PKDeriv.maxCutDepth {allowCut : Bool} : {Γ Δ : List BForm} → PKDeriv allowCut Γ Δ → Nat
  | _, _, .ax _ | _, _, .botL | _, _, .topR => 0
  | _, _, .weakL _ d | _, _, .weakR _ d | _, _, .contrL _ d | _, _, .contrR _ d
  | _, _, .exchL _ _ d | _, _, .exchR _ _ d | _, _, .negL d | _, _, .negR d
  | _, _, .andL1 d | _, _, .andL2 d | _, _, .orR1 d | _, _, .orR2 d | _, _, .impR d => d.maxCutDepth
  | _, _, .andR d₁ d₂ | _, _, .orL d₁ d₂ | _, _, .impL d₁ d₂ => max d₁.maxCutDepth d₂.maxCutDepth
  | _, _, .cut (φ := φ) _ d₁ d₂ => max φ.bDepth (max d₁.maxCutDepth d₂.maxCutDepth)

/-- Embed any cut-free `PKDeriv false Γ Δ` into `PKDeriv true Γ Δ`. -/
def PKDeriv.weakenCut : {Γ Δ : List BForm} → PKDeriv false Γ Δ → PKDeriv true Γ Δ
  | _, _, .ax φ => .ax φ
  | _, _, .botL => .botL
  | _, _, .topR => .topR
  | _, _, .weakL φ d => .weakL φ d.weakenCut
  | _, _, .weakR φ d => .weakR φ d.weakenCut
  | _, _, .contrL φ d => .contrL φ d.weakenCut
  | _, _, .contrR φ d => .contrR φ d.weakenCut
  | _, _, .exchL φ ψ d => .exchL φ ψ d.weakenCut
  | _, _, .exchR φ ψ d => .exchR φ ψ d.weakenCut
  | _, _, .negL d => .negL d.weakenCut
  | _, _, .negR d => .negR d.weakenCut
  | _, _, .andL1 d => .andL1 d.weakenCut
  | _, _, .andL2 d => .andL2 d.weakenCut
  | _, _, .andR d₁ d₂ => .andR d₁.weakenCut d₂.weakenCut
  | _, _, .orL d₁ d₂ => .orL d₁.weakenCut d₂.weakenCut
  | _, _, .orR1 d => .orR1 d.weakenCut
  | _, _, .orR2 d => .orR2 d.weakenCut
  | _, _, .impL d₁ d₂ => .impL d₁.weakenCut d₂.weakenCut
  | _, _, .impR d => .impR d.weakenCut
  | _, _, .cut h _ _ => nomatch h

/-- `weakenCut` preserves `proofSize` identically. -/
theorem PKDeriv.weakenCut_proofSize {Γ Δ : List BForm} (d : PKDeriv false Γ Δ) :
    d.weakenCut.proofSize = d.proofSize := by
  induction d with
  | ax | botL | topR => rfl
  | weakL _ _ ih | weakR _ _ ih | contrL _ _ ih | contrR _ _ ih
  | exchL _ _ _ ih | exchR _ _ _ ih | negL _ ih | negR _ ih
  | andL1 _ ih | andL2 _ ih | orR1 _ ih | orR2 _ ih | impR _ ih => simp [weakenCut, proofSize, ih]
  | andR _ _ ih1 ih2 | orL _ _ ih1 ih2 | impL _ _ ih1 ih2 => simp [weakenCut, proofSize, ih1, ih2]
  | cut h => nomatch h

/-- Every cut-free `PKDeriv false Γ Δ` has `cutCount = 0`. -/
theorem PKDeriv.cutCount_eq_zero_of_cutFree {Γ Δ : List BForm} (d : PKDeriv false Γ Δ) :
    d.cutCount = 0 := by
  induction d with
  | ax | botL | topR => rfl
  | weakL _ _ ih | weakR _ _ ih | contrL _ _ ih | contrR _ _ ih
  | exchL _ _ _ ih | exchR _ _ _ ih | negL _ ih | negR _ ih
  | andL1 _ ih | andL2 _ ih | orR1 _ ih | orR2 _ ih | impR _ ih => exact ih
  | andR _ _ ih1 ih2 | orL _ _ ih1 ih2 | impL _ _ ih1 ih2 => simp [cutCount, ih1, ih2]
  | cut h => nomatch h

/-- Every `PKDeriv` satisfies `seqSize Γ Δ ≤ d.proofSize`. -/
theorem PKDeriv.seqSize_le_proofSize {allowCut : Bool} {Γ Δ : List BForm}
    (d : PKDeriv allowCut Γ Δ) : seqSize Γ Δ ≤ d.proofSize := by
  cases d <;> simp [proofSize] <;> omega

/-- Every `PKDeriv` has `1 ≤ d.proofSize`. -/
theorem PKDeriv.proofSize_pos {allowCut : Bool} {Γ Δ : List BForm}
    (d : PKDeriv allowCut Γ Δ) : 1 ≤ d.proofSize :=
  Nat.le_trans (by dsimp only [seqSize]; omega) d.seqSize_le_proofSize

/-- Every `PKDeriv` satisfies `d.proofLines ≤ d.proofSize`. -/
theorem PKDeriv.proofLines_le_proofSize {allowCut : Bool} {Γ Δ : List BForm}
    (d : PKDeriv allowCut Γ Δ) : d.proofLines ≤ d.proofSize := by
  induction d with
  | ax | botL | topR => simp [proofLines, proofSize, seqSize]
  | weakL _ _ ih | weakR _ _ ih | contrL _ _ ih | contrR _ _ ih
  | exchL _ _ _ ih | exchR _ _ _ ih | negL _ ih | negR _ ih
  | andL1 _ ih | andL2 _ ih | orR1 _ ih | orR2 _ ih | impR _ ih => simp only [proofLines, proofSize, seqSize]; omega
  | andR _ _ ih1 ih2 | orL _ _ ih1 ih2 | impL _ _ ih1 ih2 | cut _ _ _ ih1 ih2 =>
      simp only [proofLines, proofSize, seqSize]; omega

/-- Choice-free semantic soundness of `PKDeriv`: every derivable sequent is valid. -/
theorem pkDeriv_sound {allowCut : Bool} {Γ Δ : List BForm} (d : PKDeriv allowCut Γ Δ) :
    SeqValid Γ Δ := by
  intro ρ
  induction d with
  | ax φ =>
      simp only [seqEval, listConjEval, listDisjEval, Bool.and_true, Bool.or_false]
      cases φ.bEval ρ <;> rfl
  | botL | topR => rfl
  | @weakL φ G D _ ih | @weakR φ G D _ ih | @contrL φ G D _ ih | @contrR φ G D _ ih
  | @negL φ G D _ ih | @negR φ G D _ ih =>
      revert ih; simp only [seqEval, listConjEval, listDisjEval, BForm.bEval]
      cases φ.bEval ρ <;> cases listConjEval ρ G <;> cases listDisjEval ρ D <;> decide
  | @exchL G1 G2 D φ ψ _ ih =>
      revert ih; simp only [seqEval, listConjEval_append, listConjEval]
      cases listConjEval ρ G1 <;> cases listConjEval ρ G2 <;>
        cases φ.bEval ρ <;> cases ψ.bEval ρ <;> cases listDisjEval ρ D <;> decide
  | @exchR G D1 D2 φ ψ _ ih =>
      revert ih; simp only [seqEval, listDisjEval_append, listDisjEval]
      cases listConjEval ρ G <;> cases listDisjEval ρ D1 <;> cases listDisjEval ρ D2 <;>
        cases φ.bEval ρ <;> cases ψ.bEval ρ <;> decide
  | @andL1 φ ψ G D _ ih | @andL2 φ ψ G D _ ih | @orR1 φ ψ G D _ ih | @orR2 φ ψ G D _ ih | @impR φ ψ G D _ ih =>
      revert ih; simp only [seqEval, listConjEval, listDisjEval, BForm.bEval]
      cases φ.bEval ρ <;> cases ψ.bEval ρ <;> cases listConjEval ρ G <;> cases listDisjEval ρ D <;> decide
  | @andR φ ψ G1 G2 D1 D2 _ _ ih1 ih2 | @orL φ ψ G1 G2 D1 D2 _ _ ih1 ih2 | @impL φ ψ G1 G2 D1 D2 _ _ ih1 ih2 =>
      revert ih1 ih2; simp only [seqEval, listConjEval, listConjEval_append, listDisjEval,
        listDisjEval_append, BForm.bEval]
      cases listConjEval ρ G1 <;> cases listConjEval ρ G2 <;>
        cases listDisjEval ρ D1 <;> cases listDisjEval ρ D2 <;>
        cases φ.bEval ρ <;> cases ψ.bEval ρ <;> decide
  | @cut φ G1 G2 D1 D2 _ _ _ ih1 ih2 =>
      revert ih1 ih2; simp only [seqEval, listConjEval, listConjEval_append, listDisjEval, listDisjEval_append]
      cases listConjEval ρ G1 <;> cases listConjEval ρ G2 <;>
        cases listDisjEval ρ D1 <;> cases listDisjEval ρ D2 <;> cases φ.bEval ρ <;> decide

/-- Every `PK`-derivable formula `[] ⊢ [φ]` is a classical tautology. -/
theorem pkDeriv_tautology {allowCut : Bool} {φ : BForm} (d : PKDeriv allowCut [] [φ]) :
    φ.IsTautology := by
  intro ρ
  have h := pkDeriv_sound d ρ
  simpa [seqEval, listConjEval, listDisjEval] using h

/-! ## Section 2: Buss's Logical Flow Graphs (`LFG`) — Vertices, Polarity, Edges, & Acyclicity -/

/-- One step downward into a `BForm` syntax tree. -/
inductive SubStep where
  | neg
  | left
  | right
  deriving DecidableEq, Repr

/-- Path of subformula navigation steps from a formula root. -/
abbrev SubPath := List SubStep

/-- Subformula occurrence reached by following `p : SubPath` inside `φ : BForm`. -/
def subFormAt : BForm → SubPath → Option BForm
  | φ, [] => some φ
  | .neg φ, .neg :: p => subFormAt φ p
  | .and φ _, .left :: p => subFormAt φ p
  | .and _ ψ, .right :: p => subFormAt ψ p
  | .or φ _, .left :: p => subFormAt φ p
  | .or _ ψ, .right :: p => subFormAt ψ p
  | .imp φ _, .left :: p => subFormAt φ p
  | .imp _ ψ, .right :: p => subFormAt ψ p
  | _, _ => none

/-- Signed polarity (`true` = positive, `false` = negative) of the occurrence reached by `p` inside
`φ` starting from initial polarity `pol`. Negation and the antecedent of implication flip sign. -/
def subPathPolarity : BForm → SubPath → Bool → Bool
  | _, [], pol => pol
  | .neg φ, .neg :: p, pol => subPathPolarity φ p (!pol)
  | .and φ _, .left :: p, pol => subPathPolarity φ p pol
  | .and _ ψ, .right :: p, pol => subPathPolarity ψ p pol
  | .or φ _, .left :: p, pol => subPathPolarity φ p pol
  | .or _ ψ, .right :: p, pol => subPathPolarity ψ p pol
  | .imp φ _, .left :: p, pol => subPathPolarity φ p (!pol)
  | .imp _ ψ, .right :: p, pol => subPathPolarity ψ p pol
  | _, _, pol => pol

/-- Flipping the root polarity flips `subPathPolarity` everywhere. -/
theorem subPathPolarity_not (φ : BForm) (p : SubPath) (pol : Bool) :
    subPathPolarity φ p (!pol) = !(subPathPolarity φ p pol) := by
  induction φ generalizing p pol with
  | var _ | bot | top => cases p <;> simp [subPathPolarity]
  | neg φ ih =>
      cases p with
      | nil => rfl
      | cons s ps =>
          cases s with
          | neg => simpa [subPathPolarity] using ih ps (!pol)
          | left | right => rfl
  | and φ ψ ih1 ih2 | or φ ψ ih1 ih2 =>
      cases p with
      | nil => rfl
      | cons s ps =>
          cases s with
          | neg => rfl
          | left => exact ih1 ps pol
          | right => exact ih2 ps pol
  | imp φ ψ ih1 ih2 =>
      cases p with
      | nil => rfl
      | cons s ps =>
          cases s with
          | neg => rfl
          | left => simpa [subPathPolarity] using ih1 ps (!pol)
          | right => exact ih2 ps pol

/-- Any valid subformula reached by `subFormAt` has `bSize ≤ φ.bSize` and `bDepth ≤ φ.bDepth`. -/
theorem subFormAt_size_depth_le (φ : BForm) (p : SubPath) {ψ : BForm}
    (h : subFormAt φ p = some ψ) : ψ.bSize ≤ φ.bSize ∧ ψ.bDepth ≤ φ.bDepth := by
  induction φ generalizing p with
  | var _ | bot | top =>
      cases p with
      | nil => cases h; exact ⟨Nat.le_refl _, Nat.le_refl _⟩
      | cons s _ => cases s <;> cases h
  | neg φ ih =>
      cases p with
      | nil => cases h; exact ⟨Nat.le_refl _, Nat.le_refl _⟩
      | cons s ps =>
          cases s with
          | neg =>
              have ⟨h1, h2⟩ := ih ps h
              simp only [BForm.bSize, BForm.bDepth]; omega
          | left | right => cases h
  | and φ ψ' ih1 ih2 | or φ ψ' ih1 ih2 | imp φ ψ' ih1 ih2 =>
      cases p with
      | nil => cases h; exact ⟨Nat.le_refl _, Nat.le_refl _⟩
      | cons s ps =>
          cases s with
          | neg => cases h
          | left =>
              have ⟨h1, h2⟩ := ih1 ps h
              simp only [BForm.bSize, BForm.bDepth]; omega
          | right =>
              have ⟨h1, h2⟩ := ih2 ps h
              simp only [BForm.bSize, BForm.bDepth]; omega

/-- Address of a sequent node inside a `PKDeriv` tree (`[]` = root, `false` = first premise,
`true` = second premise). -/
abbrev ProofAddr := List Bool

/-- Sequent `(Γ, Δ)` located at address `a` in a `PKDeriv` tree, if valid. -/
def seqAt {allowCut : Bool} {Γ Δ : List BForm} (d : PKDeriv allowCut Γ Δ) :
    ProofAddr → Option (List BForm × List BForm)
  | [] => some (Γ, Δ)
  | false :: p =>
      match d with
      | .ax _ | .botL | .topR => none
      | .weakL _ d₁ | .weakR _ d₁ | .contrL _ d₁ | .contrR _ d₁
      | .exchL _ _ d₁ | .exchR _ _ d₁ | .negL d₁ | .negR d₁
      | .andL1 d₁ | .andL2 d₁ | .orR1 d₁ | .orR2 d₁ | .impR d₁
      | .andR d₁ _ | .orL d₁ _ | .impL d₁ _ | .cut _ d₁ _ => seqAt d₁ p
  | true :: p =>
      match d with
      | .andR _ d₂ | .orL _ d₂ | .impL _ d₂ | .cut _ _ d₂ => seqAt d₂ p
      | _ => none

/-- Every valid proof-tree address has length at most `d.proofHeight`. -/
theorem seqAt_addr_len_le {allowCut : Bool} {Γ Δ : List BForm} (d : PKDeriv allowCut Γ Δ) :
    ∀ {a : ProofAddr} {s : List BForm × List BForm}, seqAt d a = some s → a.length ≤ d.proofHeight := by
  induction d with
  | ax | botL | topR =>
      intro a s h; cases a with
      | nil => exact Nat.le_refl 0
      | cons b _ => cases b <;> cases h
  | weakL _ _ ih | weakR _ _ ih | contrL _ _ ih | contrR _ _ ih
  | exchL _ _ _ ih | exchR _ _ _ ih | negL _ ih | negR _ ih
  | andL1 _ ih | andL2 _ ih | orR1 _ ih | orR2 _ ih | impR _ ih =>
      intro a s h; cases a with
      | nil => exact Nat.zero_le _
      | cons b p =>
          cases b with
          | false =>
              have hle := ih h
              simp only [List.length_cons, PKDeriv.proofHeight]; omega
          | true => cases h
  | andR _ _ ih1 ih2 | orL _ _ ih1 ih2 | impL _ _ ih1 ih2 | cut _ _ _ ih1 ih2 =>
      intro a s h; cases a with
      | nil => exact Nat.zero_le _
      | cons b p =>
          cases b with
          | false =>
              have hle := ih1 h
              simp only [List.length_cons, PKDeriv.proofHeight]; omega
          | true =>
              have hle := ih2 h
              simp only [List.length_cons, PKDeriv.proofHeight]; omega

/-- Side of a sequent (`ant` = antecedent/left, `suc` = succedent/right). -/
inductive SeqSide where
  | ant
  | suc
  deriving DecidableEq, Repr

/-- Top-level polarity of a sequent side (`ant` = `false`/negative, `suc` = `true`/positive). -/
def SeqSide.pol : SeqSide → Bool
  | .ant => false
  | .suc => true

/-- Vertex of Buss's Logical Flow Graph: a subformula occurrence at address `addr`, side `side`,
list position `idx`, and subformula path `sub`. -/
structure OccNode where
  -- Proof-tree address of the sequent.
  addr : ProofAddr
  -- Antecedent (`ant`) or succedent (`suc`) side of the sequent.
  side : SeqSide
  -- Zero-based formula index on that side.
  idx : Nat
  -- Subformula path within that formula.
  sub : SubPath
  deriving DecidableEq, Repr

/-- Lift an occurrence node into the `b`-th premise subtree by prepending `b` to `addr`. -/
def OccNode.lift (b : Bool) (u : OccNode) : OccNode :=
  { u with addr := b :: u.addr }

/-- Formula located at occurrence `u` in `d`, if `u` is a valid occurrence in `d`. -/
def occForm {allowCut : Bool} {Γ Δ : List BForm} (d : PKDeriv allowCut Γ Δ) (u : OccNode) :
    Option BForm :=
  match seqAt d u.addr with
  | none => none
  | some (G, D) =>
      let L := match u.side with | .ant => G | .suc => D
      match L[u.idx]? with
      | none => none
      | some φ => subFormAt φ u.sub

/-- Signed polarity (`true` = positive, `false` = negative) of occurrence `u` in `d`. -/
def occPolarity {allowCut : Bool} {Γ Δ : List BForm} (d : PKDeriv allowCut Γ Δ) (u : OccNode) :
    Option Bool :=
  match seqAt d u.addr with
  | none => none
  | some (G, D) =>
      let L := match u.side with | .ant => G | .suc => D
      match L[u.idx]? with
      | none => none
      | some φ =>
          match subFormAt φ u.sub with
          | none => none
          | some _ => some (subPathPolarity φ u.sub u.side.pol)

/-- Every valid occurrence with `occPolarity d u = some pol` has `u.addr.length ≤ d.proofHeight`. -/
theorem occPolarity_addr_len_le {allowCut : Bool} {Γ Δ : List BForm} (d : PKDeriv allowCut Γ Δ)
    {u : OccNode} {pol : Bool} (h : occPolarity d u = some pol) :
    u.addr.length ≤ d.proofHeight := by
  dsimp only [occPolarity] at h
  cases hs : seqAt d u.addr with
  | none => rw [hs] at h; cases h
  | some s => exact seqAt_addr_len_le d hs

/-- Classification of directed edges in Buss's Logical Flow Graph. -/
inductive EdgeKind where
  -- Edge connecting a logical rule's principal subformula occurrence with its active premise.
  | logical
  -- Edge connecting a side formula or structural (`weak`/`contr`/`exch`) occurrence across a rule.
  | structural
  -- Edge crossing an `ax` leaf from its negative occurrence to its positive occurrence.
  | axiom
  -- Edge crossing a `cut` rule from the positive cut-formula occurrence to the negative one.
  | cut
  deriving DecidableEq, Repr

/-- Index transposition used by `exchL` and `exchR` at prefix length `k`. -/
def swapIdx (k i : Nat) : Nat :=
  if i = k then k + 1 else if i = k + 1 then k else i

private theorem swapIdx_involutive (k i : Nat) : swapIdx k (swapIdx k i) = i := by
  dsimp only [swapIdx]
  split
  · rename_i h1; subst h1; simp
  · rename_i h1; split
    · rename_i h2; subst h2; simp
    · rename_i h2; simp [h1, h2]

private theorem getElem?_exch_list (xs ys : List BForm) (φ ψ : BForm) (i : Nat) :
    getElem? (xs ++ ψ :: φ :: ys) i = getElem? (xs ++ φ :: ψ :: ys) (swapIdx xs.length i) := by
  dsimp only [swapIdx]
  by_cases hlt : i < xs.length
  · have h1 : i ≠ xs.length := by omega
    have h2 : i ≠ xs.length + 1 := by omega
    simp only [h1, h2, ↓reduceIte]
    rw [List.getElem?_append_left hlt, List.getElem?_append_left hlt]
  · by_cases heq1 : i = xs.length
    · subst heq1
      simp only [↓reduceIte]
      rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
      rw [List.getElem?_append_right (by omega)]
      simp
    · by_cases heq2 : i = xs.length + 1
      · subst heq2
        simp only [heq1, ↓reduceIte]
        rw [List.getElem?_append_right (by omega), List.getElem?_append_right (Nat.le_refl _)]
        simp
      · simp only [heq1, heq2, ↓reduceIte]
        have hge : xs.length + 2 ≤ i := by omega
        rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega)]
        obtain ⟨k, hk⟩ : ∃ k, i - xs.length = k + 2 := ⟨i - xs.length - 2, by omega⟩
        rw [hk]; rfl

private def guardPol (want : Bool) (φ : BForm) (sub : SubPath) (s : SeqSide)
    (out : List (EdgeKind × OccNode)) : List (EdgeKind × OccNode) :=
  match subFormAt φ sub with
  | some _ => if subPathPolarity φ sub s.pol = want then out else []
  | none => []

private def sidePol (want : Bool) (L : List BForm) (s : SeqSide) (idx : Nat) (sub : SubPath)
    (out : List (EdgeKind × OccNode)) : List (EdgeKind × OccNode) :=
  match L[idx]? with
  | some φ => guardPol want φ sub s out
  | none => []

private def rootNegLocal {allowCut : Bool} :
    {Γ Δ : List BForm} → PKDeriv allowCut Γ Δ → SeqSide → Nat → SubPath →
    List (EdgeKind × OccNode)
  | _, _, .ax φ, .ant, 0, sub => guardPol false φ sub .ant [(.axiom, ⟨[], .suc, 0, sub⟩)]
  | _, _, .ax φ, .suc, 0, sub => guardPol false φ sub .suc [(.axiom, ⟨[], .ant, 0, sub⟩)]
  | _, _, .ax _, _, _, _ | _, _, .botL, _, _, _ | _, _, .topR, _, _, _ => []
  | _, _, .weakL _ (Γ := Γ) _, .ant, i + 1, sub =>
      sidePol false Γ .ant i sub [(.structural, ⟨[false], .ant, i, sub⟩)]
  | _, _, .weakL _ (Δ := Δ) _, .suc, j, sub =>
      sidePol false Δ .suc j sub [(.structural, ⟨[false], .suc, j, sub⟩)]
  | _, _, .weakL _ _, .ant, 0, _ => []
  | _, _, .weakR _ (Γ := Γ) _, .ant, i, sub =>
      sidePol false Γ .ant i sub [(.structural, ⟨[false], .ant, i, sub⟩)]
  | _, _, .weakR _ (Δ := Δ) _, .suc, j + 1, sub =>
      sidePol false Δ .suc j sub [(.structural, ⟨[false], .suc, j, sub⟩)]
  | _, _, .weakR _ _, .suc, 0, _ => []
  | _, _, .contrL φ _, .ant, 0, sub =>
      guardPol false φ sub .ant
        [(.structural, ⟨[false], .ant, 0, sub⟩), (.structural, ⟨[false], .ant, 1, sub⟩)]
  | _, _, .contrL _ (Γ := Γ) _, .ant, i + 1, sub =>
      sidePol false Γ .ant i sub [(.structural, ⟨[false], .ant, i + 2, sub⟩)]
  | _, _, .contrL _ (Δ := Δ) _, .suc, j, sub =>
      sidePol false Δ .suc j sub [(.structural, ⟨[false], .suc, j, sub⟩)]
  | _, _, .contrR φ _, .suc, 0, sub =>
      guardPol false φ sub .suc
        [(.structural, ⟨[false], .suc, 0, sub⟩), (.structural, ⟨[false], .suc, 1, sub⟩)]
  | _, _, .contrR _ (Δ := Δ) _, .suc, j + 1, sub =>
      sidePol false Δ .suc j sub [(.structural, ⟨[false], .suc, j + 2, sub⟩)]
  | _, _, .contrR _ (Γ := Γ) _, .ant, i, sub =>
      sidePol false Γ .ant i sub [(.structural, ⟨[false], .ant, i, sub⟩)]
  | _, _, .exchL (Γ₁ := G1) (Γ₂ := G2) φ ψ _, .ant, i, sub =>
      sidePol false (G1 ++ ψ :: φ :: G2) .ant i sub
        [(.structural, ⟨[false], .ant, swapIdx G1.length i, sub⟩)]
  | _, _, .exchL (Δ := Δ) _ _ _, .suc, j, sub =>
      sidePol false Δ .suc j sub [(.structural, ⟨[false], .suc, j, sub⟩)]
  | _, _, .exchR (Γ := Γ) _ _ _, .ant, i, sub =>
      sidePol false Γ .ant i sub [(.structural, ⟨[false], .ant, i, sub⟩)]
  | _, _, .exchR (Δ₁ := D1) (Δ₂ := D2) φ ψ _, .suc, j, sub =>
      sidePol false (D1 ++ ψ :: φ :: D2) .suc j sub
        [(.structural, ⟨[false], .suc, swapIdx D1.length j, sub⟩)]
  | _, _, .negL (φ := φ) _, .ant, 0, .neg :: sub =>
      guardPol false φ sub .suc [(.logical, ⟨[false], .suc, 0, sub⟩)]
  | _, _, .negL _, .ant, 0, _ => []
  | _, _, .negL (Γ := Γ) _, .ant, i + 1, sub =>
      sidePol false Γ .ant i sub [(.structural, ⟨[false], .ant, i, sub⟩)]
  | _, _, .negL (Δ := Δ) _, .suc, j, sub =>
      sidePol false Δ .suc j sub [(.structural, ⟨[false], .suc, j + 1, sub⟩)]
  | _, _, .negR (φ := φ) _, .suc, 0, .neg :: sub =>
      guardPol false φ sub .ant [(.logical, ⟨[false], .ant, 0, sub⟩)]
  | _, _, .negR _, .suc, 0, _ => []
  | _, _, .negR (Γ := Γ) _, .ant, i, sub =>
      sidePol false Γ .ant i sub [(.structural, ⟨[false], .ant, i + 1, sub⟩)]
  | _, _, .negR (Δ := Δ) _, .suc, j + 1, sub =>
      sidePol false Δ .suc j sub [(.structural, ⟨[false], .suc, j, sub⟩)]
  | _, _, .andL1 (φ := φ) _, .ant, 0, .left :: sub =>
      guardPol false φ sub .ant [(.logical, ⟨[false], .ant, 0, sub⟩)]
  | _, _, .andL1 _, .ant, 0, _ => []
  | _, _, .andL1 (Γ := Γ) _, .ant, i + 1, sub =>
      sidePol false Γ .ant i sub [(.structural, ⟨[false], .ant, i + 1, sub⟩)]
  | _, _, .andL1 (Δ := Δ) _, .suc, j, sub =>
      sidePol false Δ .suc j sub [(.structural, ⟨[false], .suc, j, sub⟩)]
  | _, _, .andL2 (ψ := ψ) _, .ant, 0, .right :: sub =>
      guardPol false ψ sub .ant [(.logical, ⟨[false], .ant, 0, sub⟩)]
  | _, _, .andL2 _, .ant, 0, _ => []
  | _, _, .andL2 (Γ := Γ) _, .ant, i + 1, sub =>
      sidePol false Γ .ant i sub [(.structural, ⟨[false], .ant, i + 1, sub⟩)]
  | _, _, .andL2 (Δ := Δ) _, .suc, j, sub =>
      sidePol false Δ .suc j sub [(.structural, ⟨[false], .suc, j, sub⟩)]
  | _, _, .andR (φ := φ) _ _, .suc, 0, .left :: sub =>
      guardPol false φ sub .suc [(.logical, ⟨[false], .suc, 0, sub⟩)]
  | _, _, .andR (ψ := ψ) _ _, .suc, 0, .right :: sub =>
      guardPol false ψ sub .suc [(.logical, ⟨[true], .suc, 0, sub⟩)]
  | _, _, .andR _ _, .suc, 0, _ => []
  | _, _, .andR (Γ₁ := G1) (Γ₂ := G2) _ _, .ant, i, sub =>
      if i < G1.length then sidePol false G1 .ant i sub [(.structural, ⟨[false], .ant, i, sub⟩)]
      else sidePol false G2 .ant (i - G1.length) sub
        [(.structural, ⟨[true], .ant, i - G1.length, sub⟩)]
  | _, _, .andR (Δ₁ := D1) (Δ₂ := D2) _ _, .suc, j + 1, sub =>
      if j < D1.length then sidePol false D1 .suc j sub [(.structural, ⟨[false], .suc, j + 1, sub⟩)]
      else sidePol false D2 .suc (j - D1.length) sub
        [(.structural, ⟨[true], .suc, j - D1.length + 1, sub⟩)]
  | _, _, .orL (φ := φ) _ _, .ant, 0, .left :: sub =>
      guardPol false φ sub .ant [(.logical, ⟨[false], .ant, 0, sub⟩)]
  | _, _, .orL (ψ := ψ) _ _, .ant, 0, .right :: sub =>
      guardPol false ψ sub .ant [(.logical, ⟨[true], .ant, 0, sub⟩)]
  | _, _, .orL _ _, .ant, 0, _ => []
  | _, _, .orL (Γ₁ := G1) (Γ₂ := G2) _ _, .ant, i + 1, sub =>
      if i < G1.length then sidePol false G1 .ant i sub [(.structural, ⟨[false], .ant, i + 1, sub⟩)]
      else sidePol false G2 .ant (i - G1.length) sub
        [(.structural, ⟨[true], .ant, i - G1.length + 1, sub⟩)]
  | _, _, .orL (Δ₁ := D1) (Δ₂ := D2) _ _, .suc, j, sub =>
      if j < D1.length then sidePol false D1 .suc j sub [(.structural, ⟨[false], .suc, j, sub⟩)]
      else sidePol false D2 .suc (j - D1.length) sub
        [(.structural, ⟨[true], .suc, j - D1.length, sub⟩)]
  | _, _, .orR1 (φ := φ) _, .suc, 0, .left :: sub =>
      guardPol false φ sub .suc [(.logical, ⟨[false], .suc, 0, sub⟩)]
  | _, _, .orR1 _, .suc, 0, _ => []
  | _, _, .orR1 (Γ := Γ) _, .ant, i, sub =>
      sidePol false Γ .ant i sub [(.structural, ⟨[false], .ant, i, sub⟩)]
  | _, _, .orR1 (Δ := Δ) _, .suc, j + 1, sub =>
      sidePol false Δ .suc j sub [(.structural, ⟨[false], .suc, j + 1, sub⟩)]
  | _, _, .orR2 (ψ := ψ) _, .suc, 0, .right :: sub =>
      guardPol false ψ sub .suc [(.logical, ⟨[false], .suc, 0, sub⟩)]
  | _, _, .orR2 _, .suc, 0, _ => []
  | _, _, .orR2 (Γ := Γ) _, .ant, i, sub =>
      sidePol false Γ .ant i sub [(.structural, ⟨[false], .ant, i, sub⟩)]
  | _, _, .orR2 (Δ := Δ) _, .suc, j + 1, sub =>
      sidePol false Δ .suc j sub [(.structural, ⟨[false], .suc, j + 1, sub⟩)]
  | _, _, .impL (φ := φ) _ _, .ant, 0, .left :: sub =>
      guardPol false φ sub .suc [(.logical, ⟨[false], .suc, 0, sub⟩)]
  | _, _, .impL (ψ := ψ) _ _, .ant, 0, .right :: sub =>
      guardPol false ψ sub .ant [(.logical, ⟨[true], .ant, 0, sub⟩)]
  | _, _, .impL _ _, .ant, 0, _ => []
  | _, _, .impL (Γ₁ := G1) (Γ₂ := G2) _ _, .ant, i + 1, sub =>
      if i < G1.length then sidePol false G1 .ant i sub [(.structural, ⟨[false], .ant, i, sub⟩)]
      else sidePol false G2 .ant (i - G1.length) sub
        [(.structural, ⟨[true], .ant, i - G1.length + 1, sub⟩)]
  | _, _, .impL (Δ₁ := D1) (Δ₂ := D2) _ _, .suc, j, sub =>
      if j < D1.length then sidePol false D1 .suc j sub [(.structural, ⟨[false], .suc, j + 1, sub⟩)]
      else sidePol false D2 .suc (j - D1.length) sub
        [(.structural, ⟨[true], .suc, j - D1.length, sub⟩)]
  | _, _, .impR (φ := φ) _, .suc, 0, .left :: sub =>
      guardPol false φ sub .ant [(.logical, ⟨[false], .ant, 0, sub⟩)]
  | _, _, .impR (ψ := ψ) _, .suc, 0, .right :: sub =>
      guardPol false ψ sub .suc [(.logical, ⟨[false], .suc, 0, sub⟩)]
  | _, _, .impR _, .suc, 0, _ => []
  | _, _, .impR (Γ := Γ) _, .ant, i, sub =>
      sidePol false Γ .ant i sub [(.structural, ⟨[false], .ant, i + 1, sub⟩)]
  | _, _, .impR (Δ := Δ) _, .suc, j + 1, sub =>
      sidePol false Δ .suc j sub [(.structural, ⟨[false], .suc, j + 1, sub⟩)]
  | _, _, .cut (Γ₁ := G1) (Γ₂ := G2) _ _ _, .ant, i, sub =>
      if i < G1.length then sidePol false G1 .ant i sub [(.structural, ⟨[false], .ant, i, sub⟩)]
      else sidePol false G2 .ant (i - G1.length) sub
        [(.structural, ⟨[true], .ant, i - G1.length + 1, sub⟩)]
  | _, _, .cut (Δ₁ := D1) (Δ₂ := D2) _ _ _, .suc, j, sub =>
      if j < D1.length then sidePol false D1 .suc j sub [(.structural, ⟨[false], .suc, j + 1, sub⟩)]
      else sidePol false D2 .suc (j - D1.length) sub
        [(.structural, ⟨[true], .suc, j - D1.length, sub⟩)]

private def childPosLocal {allowCut : Bool} :
    {Γ Δ : List BForm} → PKDeriv allowCut Γ Δ → Bool → SeqSide → Nat → SubPath →
    List (EdgeKind × OccNode)
  | _, _, .ax _, _, _, _, _ | _, _, .botL, _, _, _, _ | _, _, .topR, _, _, _, _ => []
  | _, _, .weakL _ (Γ := Γ) _, false, .ant, i, sub =>
      sidePol true Γ .ant i sub [(.structural, ⟨[], .ant, i + 1, sub⟩)]
  | _, _, .weakL _ (Δ := Δ) _, false, .suc, j, sub =>
      sidePol true Δ .suc j sub [(.structural, ⟨[], .suc, j, sub⟩)]
  | _, _, .weakL _ _, true, _, _, _ => []
  | _, _, .weakR _ (Γ := Γ) _, false, .ant, i, sub =>
      sidePol true Γ .ant i sub [(.structural, ⟨[], .ant, i, sub⟩)]
  | _, _, .weakR _ (Δ := Δ) _, false, .suc, j, sub =>
      sidePol true Δ .suc j sub [(.structural, ⟨[], .suc, j + 1, sub⟩)]
  | _, _, .weakR _ _, true, _, _, _ => []
  | _, _, .contrL φ _, false, .ant, 0, sub =>
      guardPol true φ sub .ant [(.structural, ⟨[], .ant, 0, sub⟩)]
  | _, _, .contrL φ _, false, .ant, 1, sub =>
      guardPol true φ sub .ant [(.structural, ⟨[], .ant, 0, sub⟩)]
  | _, _, .contrL _ (Γ := Γ) _, false, .ant, i + 2, sub =>
      sidePol true Γ .ant i sub [(.structural, ⟨[], .ant, i + 1, sub⟩)]
  | _, _, .contrL _ (Δ := Δ) _, false, .suc, j, sub =>
      sidePol true Δ .suc j sub [(.structural, ⟨[], .suc, j, sub⟩)]
  | _, _, .contrL _ _, true, _, _, _ => []
  | _, _, .contrR φ _, false, .suc, 0, sub =>
      guardPol true φ sub .suc [(.structural, ⟨[], .suc, 0, sub⟩)]
  | _, _, .contrR φ _, false, .suc, 1, sub =>
      guardPol true φ sub .suc [(.structural, ⟨[], .suc, 0, sub⟩)]
  | _, _, .contrR _ (Δ := Δ) _, false, .suc, j + 2, sub =>
      sidePol true Δ .suc j sub [(.structural, ⟨[], .suc, j + 1, sub⟩)]
  | _, _, .contrR _ (Γ := Γ) _, false, .ant, i, sub =>
      sidePol true Γ .ant i sub [(.structural, ⟨[], .ant, i, sub⟩)]
  | _, _, .contrR _ _, true, _, _, _ => []
  | _, _, .exchL (Γ₁ := G1) (Γ₂ := G2) φ ψ _, false, .ant, i, sub =>
      sidePol true (G1 ++ φ :: ψ :: G2) .ant i sub
        [(.structural, ⟨[], .ant, swapIdx G1.length i, sub⟩)]
  | _, _, .exchL (Δ := Δ) _ _ _, false, .suc, j, sub =>
      sidePol true Δ .suc j sub [(.structural, ⟨[], .suc, j, sub⟩)]
  | _, _, .exchL _ _ _, true, _, _, _ => []
  | _, _, .exchR (Γ := Γ) _ _ _, false, .ant, i, sub =>
      sidePol true Γ .ant i sub [(.structural, ⟨[], .ant, i, sub⟩)]
  | _, _, .exchR (Δ₁ := D1) (Δ₂ := D2) φ ψ _, false, .suc, j, sub =>
      sidePol true (D1 ++ φ :: ψ :: D2) .suc j sub
        [(.structural, ⟨[], .suc, swapIdx D1.length j, sub⟩)]
  | _, _, .exchR _ _ _, true, _, _, _ => []
  | _, _, .negL (φ := φ) _, false, .suc, 0, sub =>
      guardPol true φ sub .suc [(.logical, ⟨[], .ant, 0, .neg :: sub⟩)]
  | _, _, .negL (Δ := Δ) _, false, .suc, j + 1, sub =>
      sidePol true Δ .suc j sub [(.structural, ⟨[], .suc, j, sub⟩)]
  | _, _, .negL (Γ := Γ) _, false, .ant, i, sub =>
      sidePol true Γ .ant i sub [(.structural, ⟨[], .ant, i + 1, sub⟩)]
  | _, _, .negL _, true, _, _, _ => []
  | _, _, .negR (φ := φ) _, false, .ant, 0, sub =>
      guardPol true φ sub .ant [(.logical, ⟨[], .suc, 0, .neg :: sub⟩)]
  | _, _, .negR (Γ := Γ) _, false, .ant, i + 1, sub =>
      sidePol true Γ .ant i sub [(.structural, ⟨[], .ant, i, sub⟩)]
  | _, _, .negR (Δ := Δ) _, false, .suc, j, sub =>
      sidePol true Δ .suc j sub [(.structural, ⟨[], .suc, j + 1, sub⟩)]
  | _, _, .negR _, true, _, _, _ => []
  | _, _, .andL1 (φ := φ) _, false, .ant, 0, sub =>
      guardPol true φ sub .ant [(.logical, ⟨[], .ant, 0, .left :: sub⟩)]
  | _, _, .andL1 (Γ := Γ) _, false, .ant, i + 1, sub =>
      sidePol true Γ .ant i sub [(.structural, ⟨[], .ant, i + 1, sub⟩)]
  | _, _, .andL1 (Δ := Δ) _, false, .suc, j, sub =>
      sidePol true Δ .suc j sub [(.structural, ⟨[], .suc, j, sub⟩)]
  | _, _, .andL1 _, true, _, _, _ => []
  | _, _, .andL2 (ψ := ψ) _, false, .ant, 0, sub =>
      guardPol true ψ sub .ant [(.logical, ⟨[], .ant, 0, .right :: sub⟩)]
  | _, _, .andL2 (Γ := Γ) _, false, .ant, i + 1, sub =>
      sidePol true Γ .ant i sub [(.structural, ⟨[], .ant, i + 1, sub⟩)]
  | _, _, .andL2 (Δ := Δ) _, false, .suc, j, sub =>
      sidePol true Δ .suc j sub [(.structural, ⟨[], .suc, j, sub⟩)]
  | _, _, .andL2 _, true, _, _, _ => []
  | _, _, .andR (φ := φ) _ _, false, .suc, 0, sub =>
      guardPol true φ sub .suc [(.logical, ⟨[], .suc, 0, .left :: sub⟩)]
  | _, _, .andR (Δ₁ := D1) _ _, false, .suc, j + 1, sub =>
      sidePol true D1 .suc j sub [(.structural, ⟨[], .suc, j + 1, sub⟩)]
  | _, _, .andR (Γ₁ := G1) _ _, false, .ant, i, sub =>
      sidePol true G1 .ant i sub [(.structural, ⟨[], .ant, i, sub⟩)]
  | _, _, .andR (ψ := ψ) _ _, true, .suc, 0, sub =>
      guardPol true ψ sub .suc [(.logical, ⟨[], .suc, 0, .right :: sub⟩)]
  | _, _, .andR (Δ₁ := D1) (Δ₂ := D2) _ _, true, .suc, j + 1, sub =>
      sidePol true D2 .suc j sub [(.structural, ⟨[], .suc, D1.length + j + 1, sub⟩)]
  | _, _, .andR (Γ₁ := G1) (Γ₂ := G2) _ _, true, .ant, i, sub =>
      sidePol true G2 .ant i sub [(.structural, ⟨[], .ant, G1.length + i, sub⟩)]
  | _, _, .orL (φ := φ) _ _, false, .ant, 0, sub =>
      guardPol true φ sub .ant [(.logical, ⟨[], .ant, 0, .left :: sub⟩)]
  | _, _, .orL (Γ₁ := G1) _ _, false, .ant, i + 1, sub =>
      sidePol true G1 .ant i sub [(.structural, ⟨[], .ant, i + 1, sub⟩)]
  | _, _, .orL (Δ₁ := D1) _ _, false, .suc, j, sub =>
      sidePol true D1 .suc j sub [(.structural, ⟨[], .suc, j, sub⟩)]
  | _, _, .orL (ψ := ψ) _ _, true, .ant, 0, sub =>
      guardPol true ψ sub .ant [(.logical, ⟨[], .ant, 0, .right :: sub⟩)]
  | _, _, .orL (Γ₁ := G1) (Γ₂ := G2) _ _, true, .ant, i + 1, sub =>
      sidePol true G2 .ant i sub [(.structural, ⟨[], .ant, G1.length + i + 1, sub⟩)]
  | _, _, .orL (Δ₁ := D1) (Δ₂ := D2) _ _, true, .suc, j, sub =>
      sidePol true D2 .suc j sub [(.structural, ⟨[], .suc, D1.length + j, sub⟩)]
  | _, _, .orR1 (φ := φ) _, false, .suc, 0, sub =>
      guardPol true φ sub .suc [(.logical, ⟨[], .suc, 0, .left :: sub⟩)]
  | _, _, .orR1 (Δ := Δ) _, false, .suc, j + 1, sub =>
      sidePol true Δ .suc j sub [(.structural, ⟨[], .suc, j + 1, sub⟩)]
  | _, _, .orR1 (Γ := Γ) _, false, .ant, i, sub =>
      sidePol true Γ .ant i sub [(.structural, ⟨[], .ant, i, sub⟩)]
  | _, _, .orR1 _, true, _, _, _ => []
  | _, _, .orR2 (ψ := ψ) _, false, .suc, 0, sub =>
      guardPol true ψ sub .suc [(.logical, ⟨[], .suc, 0, .right :: sub⟩)]
  | _, _, .orR2 (Δ := Δ) _, false, .suc, j + 1, sub =>
      sidePol true Δ .suc j sub [(.structural, ⟨[], .suc, j + 1, sub⟩)]
  | _, _, .orR2 (Γ := Γ) _, false, .ant, i, sub =>
      sidePol true Γ .ant i sub [(.structural, ⟨[], .ant, i, sub⟩)]
  | _, _, .orR2 _, true, _, _, _ => []
  | _, _, .impL (φ := φ) _ _, false, .suc, 0, sub =>
      guardPol true φ sub .suc [(.logical, ⟨[], .ant, 0, .left :: sub⟩)]
  | _, _, .impL (Δ₁ := D1) _ _, false, .suc, j + 1, sub =>
      sidePol true D1 .suc j sub [(.structural, ⟨[], .suc, j, sub⟩)]
  | _, _, .impL (Γ₁ := G1) _ _, false, .ant, i, sub =>
      sidePol true G1 .ant i sub [(.structural, ⟨[], .ant, i + 1, sub⟩)]
  | _, _, .impL (ψ := ψ) _ _, true, .ant, 0, sub =>
      guardPol true ψ sub .ant [(.logical, ⟨[], .ant, 0, .right :: sub⟩)]
  | _, _, .impL (Γ₁ := G1) (Γ₂ := G2) _ _, true, .ant, i + 1, sub =>
      sidePol true G2 .ant i sub [(.structural, ⟨[], .ant, G1.length + i + 1, sub⟩)]
  | _, _, .impL (Δ₁ := D1) (Δ₂ := D2) _ _, true, .suc, j, sub =>
      sidePol true D2 .suc j sub [(.structural, ⟨[], .suc, D1.length + j, sub⟩)]
  | _, _, .impR (φ := φ) _, false, .ant, 0, sub =>
      guardPol true φ sub .ant [(.logical, ⟨[], .suc, 0, .left :: sub⟩)]
  | _, _, .impR (ψ := ψ) _, false, .suc, 0, sub =>
      guardPol true ψ sub .suc [(.logical, ⟨[], .suc, 0, .right :: sub⟩)]
  | _, _, .impR (Γ := Γ) _, false, .ant, i + 1, sub =>
      sidePol true Γ .ant i sub [(.structural, ⟨[], .ant, i, sub⟩)]
  | _, _, .impR (Δ := Δ) _, false, .suc, j + 1, sub =>
      sidePol true Δ .suc j sub [(.structural, ⟨[], .suc, j + 1, sub⟩)]
  | _, _, .impR _, true, _, _, _ => []
  | _, _, .cut (φ := φ) _ _ _, false, .suc, 0, sub =>
      guardPol true φ sub .suc [(.cut, ⟨[true], .ant, 0, sub⟩)]
  | _, _, .cut (Δ₁ := D1) _ _ _, false, .suc, j + 1, sub =>
      sidePol true D1 .suc j sub [(.structural, ⟨[], .suc, j, sub⟩)]
  | _, _, .cut (Γ₁ := G1) _ _ _, false, .ant, i, sub =>
      sidePol true G1 .ant i sub [(.structural, ⟨[], .ant, i, sub⟩)]
  | _, _, .cut (φ := φ) _ _ _, true, .ant, 0, sub =>
      guardPol true φ sub .ant [(.cut, ⟨[false], .suc, 0, sub⟩)]
  | _, _, .cut (Γ₁ := G1) (Γ₂ := G2) _ _ _, true, .ant, i + 1, sub =>
      sidePol true G2 .ant i sub [(.structural, ⟨[], .ant, G1.length + i, sub⟩)]
  | _, _, .cut (Δ₁ := D1) (Δ₂ := D2) _ _ _, true, .suc, j, sub =>
      sidePol true D2 .suc j sub [(.structural, ⟨[], .suc, D1.length + j, sub⟩)]

/-- Computable outgoing adjacency list `lfgNext d u` of Buss's Logical Flow Graph for `d`.
Positive occurrences flow downward (`addr.length` decreases by 1); negative occurrences flow upward
(`addr.length` increases by 1); `ax` flips `Neg → Pos` at the same `addr`; `cut` flips `Pos → Neg`
between `[false]` and `[true]`. -/
def lfgNext {allowCut : Bool} :
    {Γ Δ : List BForm} → PKDeriv allowCut Γ Δ → OccNode → List (EdgeKind × OccNode)
  | _, _, d, ⟨[], side, idx, sub⟩ => rootNegLocal d side idx sub
  | _, _, .ax _, ⟨_ :: _, _, _, _⟩ | _, _, .botL, ⟨_ :: _, _, _, _⟩
  | _, _, .topR, ⟨_ :: _, _, _, _⟩ => []
  | _, _, d@(.weakL _ d₁), ⟨false :: p, side, idx, sub⟩
  | _, _, d@(.weakR _ d₁), ⟨false :: p, side, idx, sub⟩
  | _, _, d@(.contrL _ d₁), ⟨false :: p, side, idx, sub⟩
  | _, _, d@(.contrR _ d₁), ⟨false :: p, side, idx, sub⟩
  | _, _, d@(.exchL _ _ d₁), ⟨false :: p, side, idx, sub⟩
  | _, _, d@(.exchR _ _ d₁), ⟨false :: p, side, idx, sub⟩
  | _, _, d@(.negL d₁), ⟨false :: p, side, idx, sub⟩
  | _, _, d@(.negR d₁), ⟨false :: p, side, idx, sub⟩
  | _, _, d@(.andL1 d₁), ⟨false :: p, side, idx, sub⟩
  | _, _, d@(.andL2 d₁), ⟨false :: p, side, idx, sub⟩
  | _, _, d@(.orR1 d₁), ⟨false :: p, side, idx, sub⟩
  | _, _, d@(.orR2 d₁), ⟨false :: p, side, idx, sub⟩
  | _, _, d@(.impR d₁), ⟨false :: p, side, idx, sub⟩ =>
      (lfgNext d₁ ⟨p, side, idx, sub⟩).map (fun e => (e.1, e.2.lift false)) ++
      (if p = [] then childPosLocal d false side idx sub else [])
  | _, _, .weakL _ _, ⟨true :: _, _, _, _⟩ | _, _, .weakR _ _, ⟨true :: _, _, _, _⟩
  | _, _, .contrL _ _, ⟨true :: _, _, _, _⟩ | _, _, .contrR _ _, ⟨true :: _, _, _, _⟩
  | _, _, .exchL _ _ _, ⟨true :: _, _, _, _⟩ | _, _, .exchR _ _ _, ⟨true :: _, _, _, _⟩
  | _, _, .negL _, ⟨true :: _, _, _, _⟩ | _, _, .negR _, ⟨true :: _, _, _, _⟩
  | _, _, .andL1 _, ⟨true :: _, _, _, _⟩ | _, _, .andL2 _, ⟨true :: _, _, _, _⟩
  | _, _, .orR1 _, ⟨true :: _, _, _, _⟩ | _, _, .orR2 _, ⟨true :: _, _, _, _⟩
  | _, _, .impR _, ⟨true :: _, _, _, _⟩ => []
  | _, _, d@(.andR d₁ _), ⟨false :: p, side, idx, sub⟩
  | _, _, d@(.orL d₁ _), ⟨false :: p, side, idx, sub⟩
  | _, _, d@(.impL d₁ _), ⟨false :: p, side, idx, sub⟩
  | _, _, d@(.cut _ d₁ _), ⟨false :: p, side, idx, sub⟩ =>
      (lfgNext d₁ ⟨p, side, idx, sub⟩).map (fun e => (e.1, e.2.lift false)) ++
      (if p = [] then childPosLocal d false side idx sub else [])
  | _, _, d@(.andR _ d₂), ⟨true :: p, side, idx, sub⟩
  | _, _, d@(.orL _ d₂), ⟨true :: p, side, idx, sub⟩
  | _, _, d@(.impL _ d₂), ⟨true :: p, side, idx, sub⟩
  | _, _, d@(.cut _ _ d₂), ⟨true :: p, side, idx, sub⟩ =>
      (lfgNext d₂ ⟨p, side, idx, sub⟩).map (fun e => (e.1, e.2.lift true)) ++
      (if p = [] then childPosLocal d true side idx sub else [])

/-- Directed Logical Flow Graph edge `u → v` of kind `k` in derivation `d`. -/
def LFGEdge {allowCut : Bool} {Γ Δ : List BForm} (d : PKDeriv allowCut Γ Δ)
    (k : EdgeKind) (u v : OccNode) : Prop :=
  (k, v) ∈ lfgNext d u

private theorem lfgNext_root {allowCut : Bool} {Γ Δ : List BForm} (d : PKDeriv allowCut Γ Δ)
    (side : SeqSide) (idx : Nat) (sub : SubPath) :
    lfgNext d ⟨[], side, idx, sub⟩ = rootNegLocal d side idx sub := by
  cases d <;> rfl

/-- Computable decidability of Logical Flow Graph edges. -/
instance instDecidableLFGEdge {allowCut : Bool} {Γ Δ : List BForm} (d : PKDeriv allowCut Γ Δ)
    (k : EdgeKind) (u v : OccNode) : Decidable (LFGEdge d k u v) :=
  inferInstanceAs (Decidable ((k, v) ∈ lfgNext d u))

/-- Directed LFG path (possibly empty) from `u` to `v` in `d`. -/
inductive LFGPath {allowCut : Bool} {Γ Δ : List BForm} (d : PKDeriv allowCut Γ Δ) :
    OccNode → OccNode → Type where
  | nil (u : OccNode) : LFGPath d u u
  | cons {k : EdgeKind} {u w v : OccNode} (h : LFGEdge d k u w) (p : LFGPath d w v) :
      LFGPath d u v

/-- Number of edges in an `LFGPath`. -/
def LFGPath.len {allowCut : Bool} {Γ Δ : List BForm} {d : PKDeriv allowCut Γ Δ} :
    {u v : OccNode} → LFGPath d u v → Nat
  | _, _, .nil _ => 0
  | _, _, .cons _ p => p.len + 1

/-- Number of `EdgeKind.cut` edges traversed by an `LFGPath`. -/
def LFGPath.cutEdges {allowCut : Bool} {Γ Δ : List BForm} {d : PKDeriv allowCut Γ Δ} :
    {u v : OccNode} → LFGPath d u v → Nat
  | _, _, .nil _ => 0
  | _, _, .cons (k := k) _ p => (if k = .cut then 1 else 0) + p.cutEdges

/-- Number of `EdgeKind.axiom` edges traversed by an `LFGPath`. -/
def LFGPath.axEdges {allowCut : Bool} {Γ Δ : List BForm} {d : PKDeriv allowCut Γ Δ} :
    {u v : OccNode} → LFGPath d u v → Nat
  | _, _, .nil _ => 0
  | _, _, .cons (k := k) _ p => (if k = .axiom then 1 else 0) + p.axEdges

/-- Concatenation of directed LFG paths. -/
def LFGPath.append {allowCut : Bool} {Γ Δ : List BForm} {d : PKDeriv allowCut Γ Δ} :
    {u v w : OccNode} → LFGPath d u v → LFGPath d v w → LFGPath d u w
  | _, _, _, .nil _, q => q
  | _, _, _, .cons h p, q => .cons h (p.append q)

private theorem LFGPath.append_axEdges {allowCut : Bool} {Γ Δ : List BForm}
    {d : PKDeriv allowCut Γ Δ} {u v w : OccNode} (p : LFGPath d u v) (q : LFGPath d v w) :
    (p.append q).axEdges = p.axEdges + q.axEdges := by
  induction p with
  | nil => simp [append, axEdges]
  | cons _ _ ih => simp [append, axEdges, ih]; omega

/-- Non-empty directed LFG path from `u` to `v` (at least one edge). -/
structure LFGPathPlus {allowCut : Bool} {Γ Δ : List BForm} (d : PKDeriv allowCut Γ Δ)
    (u v : OccNode) where
  -- First edge kind.
  kind : EdgeKind
  -- Intermediate vertex after the first edge.
  mid : OccNode
  -- Witness for the first edge `u → mid`.
  first : LFGEdge d kind u mid
  -- Remaining path `mid →* v`.
  rest : LFGPath d mid v

/-- Convert an `LFGPathPlus` to an `LFGPath`. -/
def LFGPathPlus.toPath {allowCut : Bool} {Γ Δ : List BForm} {d : PKDeriv allowCut Γ Δ}
    {u v : OccNode} (p : LFGPathPlus d u v) : LFGPath d u v :=
  .cons p.first p.rest

/-! ### Compact Invariant Verification for `rootNegLocal`, `childPosLocal`, and `lfgNext` -/

private theorem mem_guardPol {want : Bool} {φ : BForm} {sub : SubPath} {s : SeqSide}
    {out : List (EdgeKind × OccNode)} {e : EdgeKind × OccNode}
    (h : e ∈ guardPol want φ sub s out) :
    (∃ ψ, subFormAt φ sub = some ψ) ∧ subPathPolarity φ sub s.pol = want ∧ e ∈ out := by
  dsimp only [guardPol] at h
  cases hf : subFormAt φ sub with
  | none => rw [hf] at h; cases h
  | some ψ =>
      rw [hf] at h
      by_cases hp : subPathPolarity φ sub s.pol = want
      · simp only [hp, ↓reduceIte] at h; exact ⟨⟨ψ, rfl⟩, hp, h⟩
      · simp only [hp, ↓reduceIte] at h; cases h

private theorem mem_sidePol {want : Bool} {L : List BForm} {s : SeqSide} {idx : Nat} {sub : SubPath}
    {out : List (EdgeKind × OccNode)} {e : EdgeKind × OccNode}
    (h : e ∈ sidePol want L s idx sub out) :
    ∃ φ ψ, L[idx]? = some φ ∧ subFormAt φ sub = some ψ ∧
      subPathPolarity φ sub s.pol = want ∧ e ∈ out := by
  dsimp only [sidePol] at h
  cases hg : L[idx]? with
  | none => rw [hg] at h; cases h
  | some φ =>
      rw [hg] at h
      obtain ⟨⟨ψ, hsf⟩, hp, ho⟩ := mem_guardPol h
      exact ⟨φ, ψ, rfl, hsf, hp, ho⟩

private theorem guardPol_len_le {want : Bool} {φ : BForm} {sub : SubPath} {s : SeqSide}
    {out : List (EdgeKind × OccNode)} : (guardPol want φ sub s out).length ≤ out.length := by
  dsimp only [guardPol]; cases subFormAt φ sub with
  | none => exact Nat.zero_le _
  | some _ => by_cases hp : subPathPolarity φ sub s.pol = want <;> simp [hp]

private theorem sidePol_len_le {want : Bool} {L : List BForm} {s : SeqSide} {idx : Nat}
    {sub : SubPath} {out : List (EdgeKind × OccNode)} :
    (sidePol want L s idx sub out).length ≤ out.length := by
  dsimp only [sidePol]; cases L[idx]? with
  | none => exact Nat.zero_le _
  | some _ => exact guardPol_len_le

/-- Exact core invariant of every edge `u → v` of kind `k` in Buss's Logical Flow Graph:
1. **Formula preservation:** `occForm d u = occForm d v = some ψ`.
2. **Polarity & depth transition:**
   - `logical` / `structural`: `occPolarity d u = occPolarity d v = some pol`, and if `pol = true`
     then `v.addr.length + 1 = u.addr.length` else `u.addr.length + 1 = v.addr.length`.
   - `axiom`: `occPolarity d u = some false`, `occPolarity d v = some true`, and `u.addr = v.addr`.
   - `cut`: `allowCut = true`, `occPolarity d u = some true`, `occPolarity d v = some false`,
     `u.addr.length = v.addr.length`, `ψ.bSize ≤ d.maxCutSize`, and `ψ.bDepth ≤ d.maxCutDepth`. -/
def LFGEdgeSpec {allowCut : Bool} {Γ Δ : List BForm} (d : PKDeriv allowCut Γ Δ)
    (k : EdgeKind) (u v : OccNode) : Prop :=
  (∃ ψ, occForm d u = some ψ ∧ occForm d v = some ψ ∧
    match k with
    | .logical | .structural =>
        ∃ pol, occPolarity d u = some pol ∧ occPolarity d v = some pol ∧
          (if pol then v.addr.length + 1 = u.addr.length else u.addr.length + 1 = v.addr.length)
    | .axiom =>
        occPolarity d u = some false ∧ occPolarity d v = some true ∧ u.addr = v.addr
    | .cut =>
        allowCut = true ∧ occPolarity d u = some true ∧ occPolarity d v = some false ∧
        1 ≤ u.addr.length ∧ u.addr.length = v.addr.length ∧
        ψ.bSize ≤ d.maxCutSize ∧ ψ.bDepth ≤ d.maxCutDepth)

private theorem lfgEdgeSpec_lift {allowCut : Bool} {Γ Δ Γ' Δ' : List BForm}
    {d : PKDeriv allowCut Γ Δ} {d' : PKDeriv allowCut Γ' Δ'} (b : Bool)
    (hseq : ∀ p, seqAt d' (b :: p) = seqAt d p)
    (hcs : d.maxCutSize ≤ d'.maxCutSize) (hcd : d.maxCutDepth ≤ d'.maxCutDepth)
    {k : EdgeKind} {u v : OccNode} (h : LFGEdgeSpec d k u v) :
    LFGEdgeSpec d' k (u.lift b) (v.lift b) := by
  have hForm : ∀ x : OccNode, occForm d' (x.lift b) = occForm d x := fun x => by
    simp only [occForm, OccNode.lift, hseq]
  have hPol : ∀ x : OccNode, occPolarity d' (x.lift b) = occPolarity d x := fun x => by
    simp only [occPolarity, OccNode.lift, hseq]
  rcases h with ⟨ψ, hfu, hfv, hrest⟩
  refine ⟨ψ, by rw [hForm]; exact hfu, by rw [hForm]; exact hfv, ?_⟩
  cases k with
  | logical | structural =>
      rcases hrest with ⟨pol, hpu, hpv, hlen⟩
      refine ⟨pol, by rw [hPol]; exact hpu, by rw [hPol]; exact hpv, ?_⟩
      simp only [OccNode.lift, List.length_cons]
      cases pol <;> simp at hlen ⊢ <;> omega
  | «axiom» =>
      rcases hrest with ⟨hpu, hpv, ha⟩
      exact ⟨by rw [hPol]; exact hpu, by rw [hPol]; exact hpv,
        by simp only [OccNode.lift, ha]⟩
  | cut =>
      rcases hrest with ⟨hac, hpu, hpv, _, hlen, hs, hd⟩
      exact ⟨hac, by rw [hPol]; exact hpu, by rw [hPol]; exact hpv,
        by simp only [OccNode.lift, List.length_cons]; omega,
        by simp only [OccNode.lift, List.length_cons, hlen],
        Nat.le_trans hs hcs, Nat.le_trans hd hcd⟩

private theorem mk_struct_spec {allowCut : Bool} {Γ Δ : List BForm} (d : PKDeriv allowCut Γ Δ)
    (pol : Bool) (ψ : BForm) {u v : OccNode}
    (hfu : occForm d u = some ψ) (hfv : occForm d v = some ψ)
    (hpu : occPolarity d u = some pol) (hpv : occPolarity d v = some pol)
    (hlen : if pol then v.addr.length + 1 = u.addr.length else u.addr.length + 1 = v.addr.length) :
    LFGEdgeSpec d .structural u v :=
  ⟨ψ, hfu, hfv, pol, hpu, hpv, hlen⟩

private theorem mk_log_spec {allowCut : Bool} {Γ Δ : List BForm} (d : PKDeriv allowCut Γ Δ)
    (pol : Bool) (ψ : BForm) {u v : OccNode}
    (hfu : occForm d u = some ψ) (hfv : occForm d v = some ψ)
    (hpu : occPolarity d u = some pol) (hpv : occPolarity d v = some pol)
    (hlen : if pol then v.addr.length + 1 = u.addr.length else u.addr.length + 1 = v.addr.length) :
    LFGEdgeSpec d .logical u v :=
  ⟨ψ, hfu, hfv, pol, hpu, hpv, hlen⟩

private theorem mk_sideStruct {allowCut : Bool} {Γ Δ : List BForm} (d : PKDeriv allowCut Γ Δ)
    {L : List BForm} {i : Nat} {sub : SubPath} {side : SeqSide} {pol : Bool}
    {u v0 : OccNode} {k : EdgeKind} {v : OccNode}
    (h : (k, v) ∈ sidePol pol L side i sub [(.structural, v0)])
    (hu : ∀ φ ψ, L[i]? = some φ → subFormAt φ sub = some ψ → subPathPolarity φ sub side.pol = pol →
      occForm d u = some ψ ∧ occPolarity d u = some pol)
    (hv : ∀ φ ψ, L[i]? = some φ → subFormAt φ sub = some ψ → subPathPolarity φ sub side.pol = pol →
      occForm d v0 = some ψ ∧ occPolarity d v0 = some pol)
    (hlen : if pol then v0.addr.length + 1 = u.addr.length else u.addr.length + 1 = v0.addr.length) :
    LFGEdgeSpec d k u v := by
  obtain ⟨φ, ψ, hg, hsf, hp, ho⟩ := mem_sidePol h
  simp only [List.mem_singleton, Prod.mk.injEq] at ho; rcases ho with ⟨rfl, rfl⟩
  have ⟨hfu, hpu⟩ := hu φ ψ hg hsf hp; have ⟨hfv, hpv⟩ := hv φ ψ hg hsf hp
  exact mk_struct_spec d pol ψ hfu hfv hpu hpv hlen

private theorem mk_guardLog {allowCut : Bool} {Γ Δ : List BForm} (d : PKDeriv allowCut Γ Δ)
    {φ : BForm} {sub : SubPath} {side : SeqSide} {pol : Bool}
    {u v0 : OccNode} {k : EdgeKind} {v : OccNode}
    (h : (k, v) ∈ guardPol pol φ sub side [(.logical, v0)])
    (hu : ∀ ψ, subFormAt φ sub = some ψ → subPathPolarity φ sub side.pol = pol →
      occForm d u = some ψ ∧ occPolarity d u = some pol)
    (hv : ∀ ψ, subFormAt φ sub = some ψ → subPathPolarity φ sub side.pol = pol →
      occForm d v0 = some ψ ∧ occPolarity d v0 = some pol)
    (hlen : if pol then v0.addr.length + 1 = u.addr.length else u.addr.length + 1 = v0.addr.length) :
    LFGEdgeSpec d k u v := by
  obtain ⟨⟨ψ, hsf⟩, hp, ho⟩ := mem_guardPol h
  simp only [List.mem_singleton, Prod.mk.injEq] at ho; rcases ho with ⟨rfl, rfl⟩
  have ⟨hfu, hpu⟩ := hu ψ hsf hp; have ⟨hfv, hpv⟩ := hv ψ hsf hp
  exact mk_log_spec d pol ψ hfu hfv hpu hpv hlen

local macro "side_same" h:ident : tactic =>
  `(tactic| exact mk_sideStruct _ $h
    (fun _ _ hg hsf hp => ⟨by simp [occForm, seqAt, hg, hsf], by simp [occPolarity, seqAt, hg, hsf, hp]⟩)
    (fun _ _ hg hsf hp => ⟨by simp [occForm, seqAt, hg, hsf], by simp [occPolarity, seqAt, hg, hsf, hp]⟩) rfl)

private theorem mk_sideAppNeg {allowCut : Bool} {Γ Δ : List BForm} (d : PKDeriv allowCut Γ Δ)
    {L₁ L₂ : List BForm} {i : Nat} {sub : SubPath} {side : SeqSide}
    {u v1 v2 : OccNode} {k : EdgeKind} {v : OccNode}
    (h : (k, v) ∈ (if i < L₁.length then sidePol false L₁ side i sub [(.structural, v1)]
      else sidePol false L₂ side (i - L₁.length) sub [(.structural, v2)]))
    (hu1 : i < L₁.length → ∀ φ ψ, L₁[i]? = some φ → subFormAt φ sub = some ψ →
      subPathPolarity φ sub side.pol = false → occForm d u = some ψ ∧ occPolarity d u = some false)
    (hv1 : i < L₁.length → ∀ φ ψ, L₁[i]? = some φ → subFormAt φ sub = some ψ →
      subPathPolarity φ sub side.pol = false → occForm d v1 = some ψ ∧ occPolarity d v1 = some false)
    (hu2 : L₁.length ≤ i → ∀ φ ψ, L₂[i - L₁.length]? = some φ → subFormAt φ sub = some ψ →
      subPathPolarity φ sub side.pol = false → occForm d u = some ψ ∧ occPolarity d u = some false)
    (hv2 : L₁.length ≤ i → ∀ φ ψ, L₂[i - L₁.length]? = some φ → subFormAt φ sub = some ψ →
      subPathPolarity φ sub side.pol = false → occForm d v2 = some ψ ∧ occPolarity d v2 = some false)
    (hl1 : u.addr.length + 1 = v1.addr.length) (hl2 : u.addr.length + 1 = v2.addr.length) :
    LFGEdgeSpec d k u v := by
  split at h
  · rename_i hlt; exact mk_sideStruct d h (hu1 hlt) (hv1 hlt) hl1
  · rename_i hge; exact mk_sideStruct d h (hu2 (Nat.le_of_not_lt hge)) (hv2 (Nat.le_of_not_lt hge)) hl2

local macro "side_app_neg" h:ident : tactic =>
  `(tactic| exact mk_sideAppNeg _ $h
    (fun hlt _ _ hg hsf hp => ⟨by simp [occForm, seqAt, List.getElem?_append_left hlt, hg, hsf],
      by simp [occPolarity, seqAt, List.getElem?_append_left hlt, hg, hsf, hp]⟩)
    (fun _ _ _ hg hsf hp => ⟨by simp [occForm, seqAt, hg, hsf], by simp [occPolarity, seqAt, hg, hsf, hp]⟩)
    (fun hge _ _ hg hsf hp => ⟨by simp [occForm, seqAt, List.getElem?_append_right hge, hg, hsf],
      by simp [occPolarity, seqAt, List.getElem?_append_right hge, hg, hsf, hp]⟩)
    (fun _ _ _ hg hsf hp => ⟨by simp [occForm, seqAt, hg, hsf], by simp [occPolarity, seqAt, hg, hsf, hp]⟩)
    rfl rfl)

local macro "side_app_pos_l" h:ident : tactic =>
  `(tactic| exact mk_sideStruct _ $h
    (fun _ _ hg hsf hp => ⟨by simp [occForm, seqAt, hg, hsf], by simp [occPolarity, seqAt, hg, hsf, hp]⟩)
    (fun _ _ hg hsf hp =>
      have hlt := (List.getElem?_eq_some_iff.mp hg).1
      ⟨by simp [occForm, seqAt, List.getElem?_append_left hlt, hg, hsf],
       by simp [occPolarity, seqAt, List.getElem?_append_left hlt, hg, hsf, hp]⟩) rfl)

local macro "side_app_pos_r" h:ident : tactic =>
  `(tactic| exact mk_sideStruct _ $h
    (fun _ _ hg hsf hp => ⟨by simp [occForm, seqAt, hg, hsf], by simp [occPolarity, seqAt, hg, hsf, hp]⟩)
    (fun _ _ hg hsf hp =>
      ⟨by simp [occForm, seqAt, List.getElem?_append_right (Nat.le_add_right _ _), hg, hsf],
       by simp [occPolarity, seqAt, List.getElem?_append_right (Nat.le_add_right _ _), hg, hsf, hp]⟩) rfl)

local macro "log_neg_same" h:ident : tactic =>
  `(tactic| exact mk_guardLog _ $h
    (fun _ hsf hp => ⟨by simp [occForm, seqAt, subFormAt, hsf],
      by simp [occPolarity, seqAt, subFormAt, hsf, subPathPolarity, hp]⟩)
    (fun _ hsf hp => ⟨by simp [occForm, seqAt, hsf], by simp [occPolarity, seqAt, hsf, hp]⟩) rfl)

local macro "log_neg_flip" h:ident : tactic =>
  `(tactic| exact mk_guardLog _ $h
    (fun _ hsf hp => ⟨by simp [occForm, seqAt, subFormAt, hsf],
      by simp [occPolarity, seqAt, subFormAt, hsf, subPathPolarity, SeqSide.pol] at hp ⊢; exact hp⟩)
    (fun _ hsf hp => ⟨by simp [occForm, seqAt, hsf],
      by simp [occPolarity, seqAt, hsf, SeqSide.pol] at hp ⊢; exact hp⟩) rfl)

local macro "log_pos_same" h:ident : tactic =>
  `(tactic| exact mk_guardLog _ $h
    (fun _ hsf hp => ⟨by simp [occForm, seqAt, hsf], by simp [occPolarity, seqAt, hsf, hp]⟩)
    (fun _ hsf hp => ⟨by simp [occForm, seqAt, subFormAt, hsf],
      by simp [occPolarity, seqAt, subFormAt, hsf, subPathPolarity, hp]⟩) rfl)

local macro "log_pos_flip" h:ident : tactic =>
  `(tactic| exact mk_guardLog _ $h
    (fun _ hsf hp => ⟨by simp [occForm, seqAt, hsf],
      by simp [occPolarity, seqAt, hsf, SeqSide.pol] at hp ⊢; exact hp⟩)
    (fun _ hsf hp => ⟨by simp [occForm, seqAt, subFormAt, hsf],
      by simp [occPolarity, seqAt, subFormAt, hsf, subPathPolarity, SeqSide.pol] at hp ⊢; exact hp⟩) rfl)

private theorem rootNegLocal_spec {allowCut : Bool} {Γ Δ : List BForm} (d : PKDeriv allowCut Γ Δ)
    {side : SeqSide} {idx : Nat} {sub : SubPath} {k : EdgeKind} {v : OccNode}
    (h : (k, v) ∈ rootNegLocal d side idx sub) :
    LFGEdgeSpec d k ⟨[], side, idx, sub⟩ v := by
  cases d with
  | ax φ =>
      cases side <;> cases idx <;> simp only [rootNegLocal] at h
      · obtain ⟨⟨ψ, hsf⟩, hp, ho⟩ := mem_guardPol h
        simp only [List.mem_singleton, Prod.mk.injEq] at ho; rcases ho with ⟨rfl, rfl⟩
        have hp' : subPathPolarity φ sub true = true := by
          have := subPathPolarity_not φ sub false; simp [SeqSide.pol] at hp this; simpa [hp] using this
        exact ⟨ψ, by simp [occForm, seqAt, hsf], by simp [occForm, seqAt, hsf],
          by simp [occPolarity, seqAt, hsf, SeqSide.pol] at hp ⊢; exact hp,
          by simp [occPolarity, seqAt, hsf, SeqSide.pol, hp'], rfl⟩
      · cases h
      · obtain ⟨⟨ψ, hsf⟩, hp, ho⟩ := mem_guardPol h
        simp only [List.mem_singleton, Prod.mk.injEq] at ho; rcases ho with ⟨rfl, rfl⟩
        have hp' : subPathPolarity φ sub false = true := by
          have := subPathPolarity_not φ sub true; simp [SeqSide.pol] at hp this; simpa [hp] using this
        exact ⟨ψ, by simp [occForm, seqAt, hsf], by simp [occForm, seqAt, hsf],
          by simp [occPolarity, seqAt, hsf, SeqSide.pol] at hp ⊢; exact hp,
          by simp [occPolarity, seqAt, hsf, SeqSide.pol, hp'], rfl⟩
      · cases h
  | botL | topR => cases h
  | weakL _ _ =>
      cases side <;> [cases idx; skip] <;> simp only [rootNegLocal] at h
      · cases h
      · side_same h
      · side_same h
  | weakR _ _ =>
      cases side <;> [skip; cases idx] <;> simp only [rootNegLocal] at h
      · side_same h
      · cases h
      · side_same h
  | contrL _ _ =>
      cases side <;> [cases idx; skip] <;> simp only [rootNegLocal] at h
      · obtain ⟨⟨ψ, hsf⟩, hp, ho⟩ := mem_guardPol h
        simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at ho
        rcases ho with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          exact mk_struct_spec _ false ψ (by simp [occForm, seqAt, hsf]) (by simp [occForm, seqAt, hsf])
            (by simp [occPolarity, seqAt, hsf, hp]) (by simp [occPolarity, seqAt, hsf, hp]) rfl
      · side_same h
      · side_same h
  | contrR _ _ =>
      cases side <;> [skip; cases idx] <;> simp only [rootNegLocal] at h
      · side_same h
      · obtain ⟨⟨ψ, hsf⟩, hp, ho⟩ := mem_guardPol h
        simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at ho
        rcases ho with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          exact mk_struct_spec _ false ψ (by simp [occForm, seqAt, hsf]) (by simp [occForm, seqAt, hsf])
            (by simp [occPolarity, seqAt, hsf, hp]) (by simp [occPolarity, seqAt, hsf, hp]) rfl
      · side_same h
  | @exchL G1 G2 _ φ ψ _ =>
      cases side <;> simp only [rootNegLocal] at h
      · exact mk_sideStruct _ h
          (fun _ _ hg hsf hp => ⟨by simp [occForm, seqAt, hg, hsf], by simp [occPolarity, seqAt, hg, hsf, hp]⟩)
          (fun _ _ hg hsf hp =>
            have hg' := getElem?_exch_list G1 G2 φ ψ idx
            ⟨by rw [hg] at hg'; simp [occForm, seqAt, ← hg', hsf],
             by rw [hg] at hg'; simp [occPolarity, seqAt, ← hg', hsf, hp]⟩) rfl
      · side_same h
  | @exchR _ D1 D2 φ ψ _ =>
      cases side <;> simp only [rootNegLocal] at h
      · side_same h
      · exact mk_sideStruct _ h
          (fun _ _ hg hsf hp => ⟨by simp [occForm, seqAt, hg, hsf], by simp [occPolarity, seqAt, hg, hsf, hp]⟩)
          (fun _ _ hg hsf hp =>
            have hg' := getElem?_exch_list D1 D2 φ ψ idx
            ⟨by rw [hg] at hg'; simp [occForm, seqAt, ← hg', hsf],
             by rw [hg] at hg'; simp [occPolarity, seqAt, ← hg', hsf, hp]⟩) rfl
  | negL _ =>
      cases side <;> [cases idx; skip] <;> simp only [rootNegLocal] at h
      · cases sub with
        | nil => cases h
        | cons s ps => cases s with | neg => log_neg_flip h | left | right => cases h
      · side_same h
      · side_same h
  | negR _ =>
      cases side <;> [skip; cases idx] <;> simp only [rootNegLocal] at h
      · side_same h
      · cases sub with
        | nil => cases h
        | cons s ps => cases s with | neg => log_neg_flip h | left | right => cases h
      · side_same h
  | andL1 _ =>
      cases side <;> [cases idx; skip] <;> simp only [rootNegLocal] at h
      · cases sub with
        | nil => cases h
        | cons s ps => cases s with | left => log_neg_same h | neg | right => cases h
      · side_same h
      · side_same h
  | andL2 _ =>
      cases side <;> [cases idx; skip] <;> simp only [rootNegLocal] at h
      · cases sub with
        | nil => cases h
        | cons s ps => cases s with | right => log_neg_same h | neg | left => cases h
      · side_same h
      · side_same h
  | andR _ _ =>
      cases side <;> [skip; cases idx] <;> simp only [rootNegLocal] at h
      · side_app_neg h
      · cases sub with
        | nil => cases h
        | cons s ps => cases s with | neg => cases h | left | right => log_neg_same h
      · side_app_neg h
  | orL _ _ =>
      cases side <;> [cases idx; skip] <;> simp only [rootNegLocal] at h
      · cases sub with
        | nil => cases h
        | cons s ps => cases s with | neg => cases h | left | right => log_neg_same h
      · side_app_neg h
      · side_app_neg h
  | orR1 _ =>
      cases side <;> [skip; cases idx] <;> simp only [rootNegLocal] at h
      · side_same h
      · cases sub with
        | nil => cases h
        | cons s ps => cases s with | left => log_neg_same h | neg | right => cases h
      · side_same h
  | orR2 _ =>
      cases side <;> [skip; cases idx] <;> simp only [rootNegLocal] at h
      · side_same h
      · cases sub with
        | nil => cases h
        | cons s ps => cases s with | right => log_neg_same h | neg | left => cases h
      · side_same h
  | impL _ _ =>
      cases side <;> [cases idx; skip] <;> simp only [rootNegLocal] at h
      · cases sub with
        | nil => cases h
        | cons s ps => cases s with | neg => cases h | left => log_neg_flip h | right => log_neg_same h
      · side_app_neg h
      · side_app_neg h
  | impR _ =>
      cases side <;> [skip; cases idx] <;> simp only [rootNegLocal] at h
      · side_same h
      · cases sub with
        | nil => cases h
        | cons s ps => cases s with | neg => cases h | left => log_neg_flip h | right => log_neg_same h
      · side_same h
  | cut _ _ _ =>
      cases side <;> simp only [rootNegLocal] at h <;> side_app_neg h

private theorem childPosLocal_spec {allowCut : Bool} {Γ Δ : List BForm} (d : PKDeriv allowCut Γ Δ)
    {b : Bool} {side : SeqSide} {idx : Nat} {sub : SubPath} {k : EdgeKind} {v : OccNode}
    (h : (k, v) ∈ childPosLocal d b side idx sub) :
    LFGEdgeSpec d k ⟨[b], side, idx, sub⟩ v := by
  cases d with
  | ax | botL | topR => cases h
  | weakL _ _ | weakR _ _ =>
      cases b; swap; cases h
      cases side <;> simp only [childPosLocal] at h <;> side_same h
  | contrL _ _ =>
      cases b; swap; cases h
      cases side with
      | ant =>
          match idx with
          | 0 | 1 =>
              obtain ⟨⟨ψ, hsf⟩, hp, ho⟩ := mem_guardPol h
              simp only [List.mem_singleton, Prod.mk.injEq] at ho; rcases ho with ⟨rfl, rfl⟩
              exact mk_struct_spec _ true ψ (by simp [occForm, seqAt, hsf]) (by simp [occForm, seqAt, hsf])
                (by simp [occPolarity, seqAt, hsf, hp]) (by simp [occPolarity, seqAt, hsf, hp]) rfl
          | i + 2 => side_same h
      | suc => side_same h
  | contrR _ _ =>
      cases b; swap; cases h
      cases side with
      | ant => side_same h
      | suc =>
          match idx with
          | 0 | 1 =>
              obtain ⟨⟨ψ, hsf⟩, hp, ho⟩ := mem_guardPol h
              simp only [List.mem_singleton, Prod.mk.injEq] at ho; rcases ho with ⟨rfl, rfl⟩
              exact mk_struct_spec _ true ψ (by simp [occForm, seqAt, hsf]) (by simp [occForm, seqAt, hsf])
                (by simp [occPolarity, seqAt, hsf, hp]) (by simp [occPolarity, seqAt, hsf, hp]) rfl
          | j + 2 => side_same h
  | @exchL G1 G2 _ φ ψ _ =>
      cases b; swap; cases h
      cases side <;> simp only [childPosLocal] at h
      · exact mk_sideStruct _ h
          (fun _ _ hg hsf hp => ⟨by simp [occForm, seqAt, hg, hsf], by simp [occPolarity, seqAt, hg, hsf, hp]⟩)
          (fun _ _ hg hsf hp =>
            have hg' := getElem?_exch_list G1 G2 φ ψ (swapIdx G1.length idx)
            ⟨by rw [swapIdx_involutive, hg] at hg'; simp [occForm, seqAt, hg', hsf],
             by rw [swapIdx_involutive, hg] at hg'; simp [occPolarity, seqAt, hg', hsf, hp]⟩) rfl
      · side_same h
  | @exchR _ D1 D2 φ ψ _ =>
      cases b; swap; cases h
      cases side <;> simp only [childPosLocal] at h
      · side_same h
      · exact mk_sideStruct _ h
          (fun _ _ hg hsf hp => ⟨by simp [occForm, seqAt, hg, hsf], by simp [occPolarity, seqAt, hg, hsf, hp]⟩)
          (fun _ _ hg hsf hp =>
            have hg' := getElem?_exch_list D1 D2 φ ψ (swapIdx D1.length idx)
            ⟨by rw [swapIdx_involutive, hg] at hg'; simp [occForm, seqAt, hg', hsf],
             by rw [swapIdx_involutive, hg] at hg'; simp [occPolarity, seqAt, hg', hsf, hp]⟩) rfl
  | negL _ =>
      cases b; swap; cases h
      cases side <;> [skip; cases idx] <;> simp only [childPosLocal] at h
      · side_same h
      · log_pos_flip h
      · side_same h
  | negR _ =>
      cases b; swap; cases h
      cases side <;> [cases idx; skip] <;> simp only [childPosLocal] at h
      · log_pos_flip h
      · side_same h
      · side_same h
  | andL1 _ | andL2 _ =>
      cases b; swap; cases h
      cases side <;> [cases idx; skip] <;> simp only [childPosLocal] at h
      · log_pos_same h
      · side_same h
      · side_same h
  | orR1 _ | orR2 _ =>
      cases b; swap; cases h
      cases side <;> [skip; cases idx] <;> simp only [childPosLocal] at h
      · side_same h
      · log_pos_same h
      · side_same h
  | andR _ _ =>
      cases b <;> cases side <;> [skip; cases idx; skip; cases idx] <;> simp only [childPosLocal] at h
      · side_app_pos_l h
      · log_pos_same h
      · side_app_pos_l h
      · side_app_pos_r h
      · log_pos_same h
      · side_app_pos_r h
  | orL _ _ =>
      cases b <;> cases side <;> [cases idx; skip; cases idx; skip] <;> simp only [childPosLocal] at h
      · log_pos_same h
      · side_app_pos_l h
      · side_app_pos_l h
      · log_pos_same h
      · side_app_pos_r h
      · side_app_pos_r h
  | impL _ _ =>
      cases b <;> cases side <;> [skip; cases idx; cases idx; skip] <;> simp only [childPosLocal] at h
      · side_app_pos_l h
      · log_pos_flip h
      · side_app_pos_l h
      · log_pos_same h
      · side_app_pos_r h
      · side_app_pos_r h
  | impR _ =>
      cases b; swap; cases h
      cases side <;> cases idx <;> simp only [childPosLocal] at h
      · log_pos_flip h
      · side_same h
      · log_pos_same h
      · side_same h
  | @cut φ _ _ _ _ hc _ _ =>
      cases b <;> cases side <;> [skip; cases idx; cases idx; skip] <;> simp only [childPosLocal] at h
      · side_app_pos_l h
      · obtain ⟨⟨ψ, hsf⟩, hp, ho⟩ := mem_guardPol h
        simp only [List.mem_singleton, Prod.mk.injEq] at ho; rcases ho with ⟨rfl, rfl⟩
        have ⟨hsz, hdp⟩ := subFormAt_size_depth_le φ sub hsf
        have hp' : subPathPolarity φ sub false = false := by
          have := subPathPolarity_not φ sub true; simp [SeqSide.pol] at hp this; simpa [hp] using this
        exact ⟨ψ, by simp [occForm, seqAt, hsf], by simp [occForm, seqAt, hsf], hc,
          by simp [occPolarity, seqAt, hsf, SeqSide.pol] at hp ⊢; exact hp,
          by simp [occPolarity, seqAt, hsf, SeqSide.pol, hp'], Nat.le_refl 1, rfl,
          Nat.le_trans hsz (Nat.le_max_left _ _), Nat.le_trans hdp (Nat.le_max_left _ _)⟩
      · side_app_pos_l h
      · obtain ⟨⟨ψ, hsf⟩, hp, ho⟩ := mem_guardPol h
        simp only [List.mem_singleton, Prod.mk.injEq] at ho; rcases ho with ⟨rfl, rfl⟩
        have ⟨hsz, hdp⟩ := subFormAt_size_depth_le φ sub hsf
        have hp' : subPathPolarity φ sub true = false := by
          have := subPathPolarity_not φ sub false; simp [SeqSide.pol] at hp this; simpa [hp] using this
        exact ⟨ψ, by simp [occForm, seqAt, hsf], by simp [occForm, seqAt, hsf], hc,
          by simp [occPolarity, seqAt, hsf, SeqSide.pol] at hp ⊢; exact hp,
          by simp [occPolarity, seqAt, hsf, SeqSide.pol, hp'], Nat.le_refl 1, rfl,
          Nat.le_trans hsz (Nat.le_max_left _ _), Nat.le_trans hdp (Nat.le_max_left _ _)⟩
      · side_app_pos_r h
      · side_app_pos_r h

/-- Every edge of Buss's Logical Flow Graph satisfies `LFGEdgeSpec` (exact formula preservation,
polarity invariance/flipping, depth monotonicity, and cut-formula size/depth bounds). -/
theorem lfgEdge_spec {allowCut : Bool} {Γ Δ : List BForm} (d : PKDeriv allowCut Γ Δ)
    {k : EdgeKind} {u v : OccNode} (h : LFGEdge d k u v) :
    LFGEdgeSpec d k u v := by
  dsimp only [LFGEdge] at h
  induction d generalizing u k v with
  | ax | botL | topR =>
      rcases u with ⟨addr, side, idx, sub⟩
      cases addr with
      | nil => exact rootNegLocal_spec _ h
      | cons _ _ => cases h
  | weakL _ d ih | weakR _ d ih | contrL _ d ih | contrR _ d ih
  | exchL _ _ d ih | exchR _ _ d ih | negL d ih | negR d ih
  | andL1 d ih | andL2 d ih | orR1 d ih | orR2 d ih | impR d ih =>
      rcases u with ⟨addr, side, idx, sub⟩
      cases addr with
      | nil => exact rootNegLocal_spec _ h
      | cons b p =>
          cases b with
          | true => cases h
          | false =>
              dsimp only [lfgNext] at h
              rcases List.mem_append.mp h with h1 | h2
              · rcases List.mem_map.mp h1 with ⟨⟨k', v'⟩, hm, heq⟩; cases heq
                exact lfgEdgeSpec_lift false (fun _ => rfl)
                  (by simp only [PKDeriv.maxCutSize]; omega)
                  (by simp only [PKDeriv.maxCutDepth]; omega) (ih hm)
              · split at h2
                · rename_i hp; subst hp; exact childPosLocal_spec _ h2
                · cases h2
  | andR d₁ d₂ ih1 ih2 | orL d₁ d₂ ih1 ih2 | impL d₁ d₂ ih1 ih2 | cut _ d₁ d₂ ih1 ih2 =>
      rcases u with ⟨addr, side, idx, sub⟩
      cases addr with
      | nil => exact rootNegLocal_spec _ h
      | cons b p =>
          cases b with
          | false =>
              dsimp only [lfgNext] at h
              rcases List.mem_append.mp h with h1 | h2
              · rcases List.mem_map.mp h1 with ⟨⟨k', v'⟩, hm, heq⟩; cases heq
                exact lfgEdgeSpec_lift false (fun _ => rfl)
                  (by simp only [PKDeriv.maxCutSize]; omega)
                  (by simp only [PKDeriv.maxCutDepth]; omega) (ih1 hm)
              · split at h2
                · rename_i hp; subst hp; exact childPosLocal_spec _ h2
                · cases h2
          | true =>
              dsimp only [lfgNext] at h
              rcases List.mem_append.mp h with h1 | h2
              · rcases List.mem_map.mp h1 with ⟨⟨k', v'⟩, hm, heq⟩; cases heq
                exact lfgEdgeSpec_lift true (fun _ => rfl)
                  (by simp only [PKDeriv.maxCutSize]; omega)
                  (by simp only [PKDeriv.maxCutDepth]; omega) (ih2 hm)
              · split at h2
                · rename_i hp; subst hp; exact childPosLocal_spec _ h2
                · cases h2

/-- **Formula Preservation Invariant:** every LFG edge connects two occurrences of the exact same
formula `ψ`. -/
theorem lfgEdge_form_eq {allowCut : Bool} {Γ Δ : List BForm} (d : PKDeriv allowCut Γ Δ)
    {k : EdgeKind} {u v : OccNode} (h : LFGEdge d k u v) :
    ∃ ψ, occForm d u = some ψ ∧ occForm d v = some ψ :=
  let ⟨ψ, hu, hv, _⟩ := lfgEdge_spec d h; ⟨ψ, hu, hv⟩

/-- **Cut-Formula Size & Depth Bound:** every `cut` edge carries a subformula of size
`≤ d.maxCutSize` and depth `≤ d.maxCutDepth`. -/
theorem pk_cut_edge_bounded {allowCut : Bool} {Γ Δ : List BForm} (d : PKDeriv allowCut Γ Δ)
    {u v : OccNode} (h : LFGEdge d .cut u v) :
    ∃ ψ, occForm d u = some ψ ∧ occForm d v = some ψ ∧
      ψ.bSize ≤ d.maxCutSize ∧ ψ.bDepth ≤ d.maxCutDepth :=
  let ⟨ψ, hu, hv, _, _, _, _, _, hs, hd⟩ := lfgEdge_spec d h; ⟨ψ, hu, hv, hs, hd⟩

/-- **No Cut Edges in Cut-Free `PK`:** a cut-free derivation has zero `EdgeKind.cut` edges. -/
theorem cutFreePK_lfg_no_cut_edges {Γ Δ : List BForm} (d : PKDeriv false Γ Δ)
    {u v : OccNode} (h : LFGEdge d .cut u v) : False := by
  obtain ⟨_, _, _, hc, _⟩ := lfgEdge_spec d h; cases hc

/-- **Strict Potential Function on Logical Flow Graphs:** maps every positive occurrence at depth
`a` to `a`, and every negative occurrence at depth `a` to `2 * d.proofHeight + 1 - a`. Every
non-cut LFG edge strictly decreases `lfgPotential`. -/
def lfgPotential {allowCut : Bool} {Γ Δ : List BForm} (d : PKDeriv allowCut Γ Δ) (u : OccNode) :
    Nat :=
  match occPolarity d u with
  | some true => u.addr.length
  | some false => 2 * d.proofHeight + 1 - u.addr.length
  | none => 0

/-- Every occurrence in `d` has `lfgPotential d u ≤ 2 * d.proofHeight + 1`. -/
theorem lfgPotential_le {allowCut : Bool} {Γ Δ : List BForm} (d : PKDeriv allowCut Γ Δ)
    (u : OccNode) : lfgPotential d u ≤ 2 * d.proofHeight + 1 := by
  dsimp only [lfgPotential]
  cases hp : occPolarity d u with
  | none => exact Nat.zero_le _
  | some pol =>
      have hlen := occPolarity_addr_len_le d hp
      cases pol <;> dsimp only <;> omega

/-- Every non-cut LFG edge (`logical`, `structural`, or `axiom`) strictly decreases `lfgPotential`. -/
theorem lfgEdge_potential_strict_dec {allowCut : Bool} {Γ Δ : List BForm}
    (d : PKDeriv allowCut Γ Δ) {k : EdgeKind} {u v : OccNode}
    (h : LFGEdge d k u v) (hnc : k ≠ .cut) :
    lfgPotential d v < lfgPotential d u := by
  obtain ⟨_, _, _, hspec⟩ := lfgEdge_spec d h
  cases k with
  | cut => exact absurd rfl hnc
  | logical | structural =>
      rcases hspec with ⟨pol, hpu, hpv, hlen⟩
      have hu := occPolarity_addr_len_le d hpu
      have hv := occPolarity_addr_len_le d hpv
      dsimp only [lfgPotential]; rw [hpu, hpv]
      cases pol <;> simp at hlen ⊢ <;> omega
  | «axiom» =>
      rcases hspec with ⟨hpu, hpv, ha⟩
      have hu := occPolarity_addr_len_le d hpu
      dsimp only [lfgPotential]; rw [hpu, hpv, ha]; rw [ha] at hu; dsimp only
      omega

/-- Any LFG path with zero `cut` edges decreases `lfgPotential` by at least `p.len`. -/
theorem lfgPath_noCut_potential_le {allowCut : Bool} {Γ Δ : List BForm}
    (d : PKDeriv allowCut Γ Δ) {u v : OccNode} (p : LFGPath d u v) (hnc : p.cutEdges = 0) :
    lfgPotential d v + p.len ≤ lfgPotential d u := by
  induction p with
  | nil => simp [LFGPath.len]
  | @cons k _ _ _ h rest ih =>
      simp only [LFGPath.cutEdges] at hnc
      have hk : k ≠ .cut := by intro he; subst he; simp at hnc
      have hrc : rest.cutEdges = 0 := by simp [hk] at hnc; exact hnc
      have hdec := lfgEdge_potential_strict_dec d h hk
      have hih := ih hrc
      simp only [LFGPath.len]; omega

/-- **Buss (1995) Cut-Free LFG Acyclicity (`cutFreePK_lfg_acyclic`):**
the Logical Flow Graph of any cut-free `PK` derivation is strictly acyclic (contains no non-empty
directed cycle). -/
theorem cutFreePK_lfg_acyclic {Γ Δ : List BForm} (d : PKDeriv false Γ Δ) (u : OccNode) :
    IsEmpty (LFGPathPlus d u u) := by
  refine ⟨fun p => ?_⟩
  have hnc : ∀ {x y} (q : LFGPath d x y), q.cutEdges = 0 := by
    intro x y q
    induction q with
    | nil => rfl
    | @cons k _ _ _ h _ ih =>
        cases k with
        | cut => exact False.elim (cutFreePK_lfg_no_cut_edges d h)
        | logical | structural | «axiom» => simpa [LFGPath.cutEdges] using ih
  have hle := lfgPath_noCut_potential_le d p.toPath (hnc p.toPath)
  simp only [LFGPathPlus.toPath, LFGPath.len] at hle
  omega

/-- **Buss (1995) Cut-Free LFG Path-Length Bound:**
every directed LFG path in a cut-free `PK` derivation has length at most `2 * d.proofHeight + 1`. -/
theorem cutFreePK_lfg_path_len_le {Γ Δ : List BForm} (d : PKDeriv false Γ Δ)
    {u v : OccNode} (p : LFGPath d u v) : p.len ≤ 2 * d.proofHeight + 1 := by
  have hnc : p.cutEdges = 0 := by
    induction p with
    | nil => rfl
    | @cons k _ _ _ h _ ih =>
        cases k with
        | cut => exact False.elim (cutFreePK_lfg_no_cut_edges d h)
        | logical | structural | «axiom» => simpa [LFGPath.cutEdges] using ih
  have h1 := lfgPath_noCut_potential_le d p hnc
  have h2 := lfgPotential_le d u
  omega

/-- **Cut-Free Polarity Monotonicity:** once an LFG path without `cut` edges reaches a positive
occurrence (`true`), every subsequent vertex stays positive and traverses zero `axiom` edges. -/
theorem lfgPath_noCut_pos_stays_pos {allowCut : Bool} {Γ Δ : List BForm}
    (d : PKDeriv allowCut Γ Δ) {u v : OccNode} (p : LFGPath d u v)
    (hnc : p.cutEdges = 0) (hpos : occPolarity d u = some true) :
    occPolarity d v = some true ∧ p.axEdges = 0 := by
  induction p with
  | nil => exact ⟨hpos, rfl⟩
  | @cons k _ _ _ h rest ih =>
      simp only [LFGPath.cutEdges] at hnc
      have hk : k ≠ .cut := by intro he; subst he; simp at hnc
      have hrc : rest.cutEdges = 0 := by simp [hk] at hnc; exact hnc
      obtain ⟨_, _, _, hspec⟩ := lfgEdge_spec d h
      cases k with
      | cut => exact absurd rfl hk
      | «axiom» => rw [hpos] at hspec; cases hspec.1
      | logical | structural =>
          rcases hspec with ⟨pol, hpu, hpv, _⟩
          rw [hpos] at hpu; cases hpu
          have ⟨hvp, hax⟩ := ih hrc hpv
          exact ⟨hvp, by simp [LFGPath.axEdges, hax]⟩

/-- **Cut-Free At-Most-One-Axiom Invariant:** every directed LFG path in cut-free `PK` crosses at
most one `axiom` edge. -/
theorem cutFreePK_lfg_at_most_one_axiom {Γ Δ : List BForm} (d : PKDeriv false Γ Δ)
    {u v : OccNode} (p : LFGPath d u v) : p.axEdges ≤ 1 := by
  have hnc : ∀ {x y} (q : LFGPath d x y), q.cutEdges = 0 := by
    intro x y q
    induction q with
    | nil => rfl
    | @cons k _ _ _ h _ ih =>
        cases k with
        | cut => exact False.elim (cutFreePK_lfg_no_cut_edges d h)
        | logical | structural | «axiom» => simpa [LFGPath.cutEdges] using ih
  induction p with
  | nil => exact Nat.zero_le 1
  | @cons k _ _ _ h rest ih =>
      cases k with
      | cut => exact False.elim (cutFreePK_lfg_no_cut_edges d h)
      | logical | structural => simpa [LFGPath.axEdges] using ih
      | «axiom» =>
          obtain ⟨_, _, _, _, hpv, _⟩ := lfgEdge_spec d h
          have hax := (lfgPath_noCut_pos_stays_pos d rest (hnc rest) hpv).2
          simp [LFGPath.axEdges, hax]

/-! ## Section 3: Cut Cycles, Cut-Path Bounds, & Contraction-Branching Path Counts -/

/-- Along any LFG path with zero `axiom` edges, a negative occurrence stays negative forever. -/
theorem lfgPath_noAx_neg_stays_neg {allowCut : Bool} {Γ Δ : List BForm}
    (d : PKDeriv allowCut Γ Δ) {u v : OccNode} (p : LFGPath d u v)
    (hna : p.axEdges = 0) (hneg : occPolarity d u = some false) :
    occPolarity d v = some false := by
  induction p with
  | nil => exact hneg
  | @cons k _ _ _ h rest ih =>
      simp only [LFGPath.axEdges] at hna
      have hk : k ≠ .axiom := by intro he; subst he; simp at hna
      have hra : rest.axEdges = 0 := by simp [hk] at hna; exact hna
      obtain ⟨_, _, _, hspec⟩ := lfgEdge_spec d h
      cases k with
      | «axiom» => exact absurd rfl hk
      | cut => rw [hneg] at hspec; cases hspec.2.1
      | logical | structural =>
          rcases hspec with ⟨pol, hpu, hpv, _⟩
          rw [hneg] at hpu; cases hpu
          exact ih hra hpv

private theorem lfgPath_split_at_cut {allowCut : Bool} {Γ Δ : List BForm}
    (d : PKDeriv allowCut Γ Δ) {u v : OccNode} (p : LFGPath d u v) (hc : 0 < p.cutEdges) :
    ∃ (x y : OccNode) (p₁ : LFGPath d u x) (_ : LFGEdge d .cut x y) (p₂ : LFGPath d y v),
      p₁.axEdges + p₂.axEdges = p.axEdges := by
  induction p with
  | nil => cases hc
  | @cons k _ _ _ h rest ih =>
      cases k with
      | cut => exact ⟨_, _, .nil _, h, rest, by simp [LFGPath.axEdges]⟩
      | logical | structural | «axiom» =>
          simp only [LFGPath.cutEdges, reduceCtorEq, ↓reduceIte, Nat.zero_add] at hc
          obtain ⟨x, y, p₁, he, p₂, hax⟩ := ih hc
          refine ⟨x, y, .cons h p₁, he, p₂, ?_⟩
          simp only [LFGPath.axEdges]; omega

/-- **Buss (1995) General `PK` Cycle Characterization (`pk_lfg_cycle_requires_cut_and_ax`):**
every non-empty directed LFG cycle in any `PK` proof MUST traverse BOTH at least one `cut` edge
AND at least one `axiom` edge! -/
theorem pk_lfg_cycle_requires_cut_and_ax {allowCut : Bool} {Γ Δ : List BForm}
    (d : PKDeriv allowCut Γ Δ) {u : OccNode} (c : LFGPathPlus d u u) :
    1 ≤ c.toPath.cutEdges ∧ 1 ≤ c.toPath.axEdges := by
  have hcut : 1 ≤ c.toPath.cutEdges := by
    by_contra hlt
    have h0 : c.toPath.cutEdges = 0 := by omega
    have hle := lfgPath_noCut_potential_le d c.toPath h0
    simp only [LFGPathPlus.toPath, LFGPath.len] at hle
    omega
  have hax : 1 ≤ c.toPath.axEdges := by
    by_contra hlt
    have h0 : c.toPath.axEdges = 0 := by omega
    obtain ⟨x, y, p₁, he, p₂, hsum⟩ := lfgPath_split_at_cut d c.toPath (by omega)
    let hloop : LFGPath d y x := p₂.append p₁
    have hloopAx : hloop.axEdges = 0 := by
      dsimp only [hloop]; rw [LFGPath.append_axEdges]; omega
    obtain ⟨_, _, _, _, hpx, hpy, _⟩ := lfgEdge_spec d he
    have hfalse := lfgPath_noAx_neg_stays_neg d hloop hloopAx hpy
    rw [hpx] at hfalse; cases hfalse
  exact ⟨hcut, hax⟩

/-- **General `PK` Path-Length Bound Parameterized by Cut-Edge Count:**
any directed LFG path in `d` traversing `c = p.cutEdges` cut edges has length at most
`(c + 1) * (2 * d.proofHeight + 1) + c`. -/
theorem pk_lfg_path_len_with_cuts_le {allowCut : Bool} {Γ Δ : List BForm}
    (d : PKDeriv allowCut Γ Δ) {u v : OccNode} (p : LFGPath d u v) :
    p.len ≤ (p.cutEdges + 1) * (2 * d.proofHeight + 1) + p.cutEdges := by
  suffices h : ∀ {x y : OccNode} (q : LFGPath d x y),
      lfgPotential d y + q.len ≤
        lfgPotential d x + q.cutEdges * (2 * d.proofHeight + 2) by
    have h1 := h p
    have h2 := lfgPotential_le d u
    have h3 : (p.cutEdges + 1) * (2 * d.proofHeight + 1) + p.cutEdges =
        (2 * d.proofHeight + 1) + p.cutEdges * (2 * d.proofHeight + 2) := by
      have h2eq : p.cutEdges * (2 * d.proofHeight + 2) =
          p.cutEdges * (2 * d.proofHeight + 1) + p.cutEdges := by
        rw [show 2 * d.proofHeight + 2 = (2 * d.proofHeight + 1) + 1 from rfl,
          Nat.mul_add, Nat.mul_one]
      rw [Nat.add_mul, Nat.one_mul, h2eq]; omega
    omega
  intro x y q
  induction q with
  | nil => simp [LFGPath.len, LFGPath.cutEdges]
  | @cons k _ w _ he rest ih =>
      cases k with
      | cut =>
          have hp := lfgPotential_le d w
          simp only [LFGPath.len, LFGPath.cutEdges, ↓reduceIte, Nat.add_mul, Nat.one_mul] at ih ⊢
          omega
      | logical | structural | «axiom» =>
          have hdec := lfgEdge_potential_strict_dec d he (by intro h; cases h)
          simp only [LFGPath.len, LFGPath.cutEdges, reduceCtorEq, ↓reduceIte, Nat.zero_add] at ih ⊢
          omega

/-! ### Non-Vacuous LFG Cycle Witness in Full `PK` (`cut` + `contrL` + `impL`) -/

/-- Concrete 9-line `PK` derivation of `[p] ⊢ [p]` using one cut on `p → p` and one contraction,
exhibiting a genuine directed cycle in its Logical Flow Graph. -/
def pkCycleWitness : PKDeriv true [.var 0] [.var 0] :=
  let p := BForm.var 0
  let impP := BForm.imp p p
  let d1 : PKDeriv true [] [impP] := .impR (.ax p)
  let dStep1 : PKDeriv true [impP, p] [p] := .impL (.ax p) (.ax p)
  let dStep2 : PKDeriv true [p, impP] [p] := .exchL (Γ₁ := []) impP p dStep1
  let dStep3 : PKDeriv true [impP, p, impP] [p] := .impL (.ax p) dStep2
  let dStep4 : PKDeriv true [impP, impP, p] [p] := .exchL (Γ₁ := [impP]) p impP dStep3
  let d2 : PKDeriv true [impP, p] [p] := .contrL impP dStep4
  .cut rfl d1 d2

/-- **Non-Vacuity of `pk_lfg_cycle_requires_cut_and_ax`:**
`pkCycleWitness` contains a verified directed LFG cycle through `[false], suc, 0, [.left]`,
demonstrating that `cutFreePK_lfg_acyclic` fails sharply once `cut` is permitted. -/
theorem pkCycleWitness_has_cycle :
    Nonempty (LFGPathPlus pkCycleWitness
      ⟨[false], .suc, 0, [.left]⟩ ⟨[false], .suc, 0, [.left]⟩) := by
  refine ⟨⟨.logical, ⟨[false, false], .ant, 0, []⟩, by decide,
    .cons (k := .axiom) (w := ⟨[false, false], .suc, 0, []⟩) (by decide)
    (.cons (k := .logical) (w := ⟨[false], .suc, 0, [.right]⟩) (by decide)
    (.cons (k := .cut) (w := ⟨[true], .ant, 0, [.right]⟩) (by decide)
    (.cons (k := .structural) (w := ⟨[true, false], .ant, 0, [.right]⟩) (by decide)
    (.cons (k := .structural) (w := ⟨[true, false, false], .ant, 0, [.right]⟩) (by decide)
    (.cons (k := .logical) (w := ⟨[true, false, false, true], .ant, 0, []⟩) (by decide)
    (.cons (k := .structural) (w := ⟨[true, false, false, true, false], .ant, 1, []⟩) (by decide)
    (.cons (k := .structural) (w := ⟨[true, false, false, true, false, false], .ant, 0, []⟩)
      (by decide)
    (.cons (k := .axiom) (w := ⟨[true, false, false, true, false, false], .suc, 0, []⟩) (by decide)
    (.cons (k := .logical) (w := ⟨[true, false, false, true, false], .ant, 0, [.left]⟩) (by decide)
    (.cons (k := .structural) (w := ⟨[true, false, false, true], .ant, 1, [.left]⟩) (by decide)
    (.cons (k := .structural) (w := ⟨[true, false, false], .ant, 2, [.left]⟩) (by decide)
    (.cons (k := .structural) (w := ⟨[true, false], .ant, 1, [.left]⟩) (by decide)
    (.cons (k := .structural) (w := ⟨[true], .ant, 0, [.left]⟩) (by decide)
    (.cons (k := .cut) (w := ⟨[false], .suc, 0, [.left]⟩) (by decide)
      (.nil _)))))))))))))))⟩⟩

/-! ### Degree Bounds, Contraction-Free Determinism, & Carbone–Semmes / Buss `2 ^ contrCount` Bound -/

private theorem rootNegLocal_not_pos {allowCut : Bool} {Γ Δ : List BForm}
    (d : PKDeriv allowCut Γ Δ) {side : SeqSide} {idx : Nat} {sub : SubPath}
    {e : EdgeKind × OccNode} (h : e ∈ rootNegLocal d side idx sub) :
    occPolarity d ⟨[], side, idx, sub⟩ = some false := by
  have hs := rootNegLocal_spec d h
  rcases hs with ⟨_, _, _, hrest⟩
  cases hk : e.1 with
  | logical | structural =>
      rw [hk] at hrest; rcases hrest with ⟨pol, hpu, _, hlen⟩
      cases pol with
      | true => simp at hlen
      | false => exact hpu
  | «axiom» => rw [hk] at hrest; exact hrest.1
  | cut => rw [hk] at hrest; exact False.elim (by have := hrest.2.2.2.1; simp at this)

/-- Every root-level positive occurrence in `d` has ZERO outgoing edges inside `d`. -/
theorem lfgNext_root_pos_nil {allowCut : Bool} {Γ Δ : List BForm} (d : PKDeriv allowCut Γ Δ)
    {side : SeqSide} {idx : Nat} {sub : SubPath}
    (hpos : occPolarity d ⟨[], side, idx, sub⟩ = some true) :
    lfgNext d ⟨[], side, idx, sub⟩ = [] := by
  cases hm : lfgNext d ⟨[], side, idx, sub⟩ with
  | nil => rfl
  | cons e es =>
      have hmem : e ∈ rootNegLocal d side idx sub := by
        rw [← lfgNext_root, hm]; exact List.mem_cons_self
      have hneg := rootNegLocal_not_pos d hmem
      rw [hpos] at hneg; cases hneg

private theorem childPosLocal_len_le_one {allowCut : Bool} {Γ Δ : List BForm}
    (d : PKDeriv allowCut Γ Δ) (b : Bool) (side : SeqSide) (idx : Nat) (sub : SubPath) :
    (childPosLocal d b side idx sub).length ≤ 1 := by
  unfold childPosLocal
  split <;> first | exact Nat.zero_le 1 | exact sidePol_len_le | exact guardPol_len_le

private theorem childPosLocal_is_pos {allowCut : Bool} {Γ Δ : List BForm}
    (d : PKDeriv allowCut Γ Δ) {b : Bool} {side : SeqSide} {idx : Nat} {sub : SubPath}
    {e : EdgeKind × OccNode} (h : e ∈ childPosLocal d b side idx sub) :
    occPolarity d ⟨[b], side, idx, sub⟩ = some true := by
  rcases e with ⟨ek, ev⟩
  have hs := childPosLocal_spec d h
  have h1 : (ev.addr = [] ∨ ek = .cut) → occPolarity d ⟨[b], side, idx, sub⟩ = some true := by
    intro hdisj
    rcases hs with ⟨_, _, _, hrest⟩
    cases ek with
    | cut => exact hrest.2.1
    | «axiom» =>
        rcases hdisj with ha | hc
        · have := hrest.2.2; rw [ha] at this; cases this
        · cases hc
    | logical | structural =>
        rcases hrest with ⟨pol, hpu, _, hlen⟩
        cases pol with
        | true => exact hpu
        | false =>
            rcases hdisj with ha | hc
            · simp [ha] at hlen
            · cases hc
  unfold childPosLocal at h
  split at h <;>
    first
    | cases h
    | (obtain ⟨_, _, ho⟩ := mem_guardPol h; simp only [List.mem_singleton, Prod.mk.injEq] at ho
       rcases ho with ⟨rfl, rfl⟩; exact h1 (by simp))
    | (obtain ⟨_, _, _, _, _, ho⟩ := mem_sidePol h; simp only [List.mem_singleton, Prod.mk.injEq] at ho
       rcases ho with ⟨rfl, rfl⟩; exact h1 (Or.inl rfl))

private theorem rootNegLocal_len_le {allowCut : Bool} {Γ Δ : List BForm}
    (d : PKDeriv allowCut Γ Δ) (side : SeqSide) (idx : Nat) (sub : SubPath) :
    (rootNegLocal d side idx sub).length ≤ (if d.contrCount = 0 then 1 else 2) := by
  have h1 : ∀ n, 1 ≤ (if n = 0 then 1 else 2) := fun n => by split <;> omega
  unfold rootNegLocal
  split
  all_goals
    first
    | exact Nat.zero_le _
    | exact Nat.le_trans sidePol_len_le (h1 _)
    | exact Nat.le_trans guardPol_len_le (h1 _)
    | (simp only [PKDeriv.contrCount, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte];
       exact guardPol_len_le)
    | (split <;> exact Nat.le_trans sidePol_len_le (h1 _))

/-- **Positive Out-Degree `≤ 1`:** every positive occurrence in ANY `PK` derivation (even with
arbitrary cuts and contractions) has out-degree at most `1` in Buss's Logical Flow Graph. -/
theorem lfgNext_pos_len_le_one {allowCut : Bool} {Γ Δ : List BForm} (d : PKDeriv allowCut Γ Δ)
    {u : OccNode} (h : occPolarity d u = some true) : (lfgNext d u).length ≤ 1 := by
  induction d generalizing u with
  | ax | botL | topR =>
      rcases u with ⟨addr, side, idx, sub⟩
      cases addr with
      | nil => rw [lfgNext_root_pos_nil _ h]; exact Nat.zero_le 1
      | cons _ _ => simp [lfgNext]
  | weakL _ d ih | weakR _ d ih | contrL _ d ih | contrR _ d ih
  | exchL _ _ d ih | exchR _ _ d ih | negL d ih | negR d ih
  | andL1 d ih | andL2 d ih | orR1 d ih | orR2 d ih | impR d ih =>
      rcases u with ⟨addr, side, idx, sub⟩
      cases addr with
      | nil => rw [lfgNext_root_pos_nil _ h]; exact Nat.zero_le 1
      | cons b p =>
          cases b with
          | true => simp [lfgNext]
          | false =>
              cases p with
              | nil =>
                  have hnil := lfgNext_root_pos_nil d (by simpa [occPolarity, seqAt] using h)
                  simp only [lfgNext, hnil, List.map_nil, List.nil_append, ↓reduceIte]
                  exact childPosLocal_len_le_one _ false side idx sub
              | cons a ps =>
                  simp only [lfgNext, reduceCtorEq, ↓reduceIte, List.append_nil, List.length_map]
                  exact ih (by simpa [occPolarity, seqAt] using h)
  | andR d₁ d₂ ih1 ih2 | orL d₁ d₂ ih1 ih2 | impL d₁ d₂ ih1 ih2 | cut _ d₁ d₂ ih1 ih2 =>
      rcases u with ⟨addr, side, idx, sub⟩
      cases addr with
      | nil => rw [lfgNext_root_pos_nil _ h]; exact Nat.zero_le 1
      | cons b p =>
          cases b with
          | false =>
              cases p with
              | nil =>
                  have hnil := lfgNext_root_pos_nil d₁ (by simpa [occPolarity, seqAt] using h)
                  simp only [lfgNext, hnil, List.map_nil, List.nil_append, ↓reduceIte]
                  exact childPosLocal_len_le_one _ false side idx sub
              | cons a ps =>
                  simp only [lfgNext, reduceCtorEq, ↓reduceIte, List.append_nil, List.length_map]
                  exact ih1 (by simpa [occPolarity, seqAt] using h)
          | true =>
              cases p with
              | nil =>
                  have hnil := lfgNext_root_pos_nil d₂ (by simpa [occPolarity, seqAt] using h)
                  simp only [lfgNext, hnil, List.map_nil, List.nil_append, ↓reduceIte]
                  exact childPosLocal_len_le_one _ true side idx sub
              | cons a ps =>
                  simp only [lfgNext, reduceCtorEq, ↓reduceIte, List.append_nil, List.length_map]
                  exact ih2 (by simpa [occPolarity, seqAt] using h)

private theorem append_child_len_le {allowCut : Bool} {Γ Δ Γ' Δ' : List BForm}
    {d : PKDeriv allowCut Γ Δ} {d' : PKDeriv allowCut Γ' Δ'} (b : Bool)
    (hseq : seqAt d' [b] = seqAt d []) {side : SeqSide} {idx : Nat} {sub : SubPath} {M : Nat}
    (hchild : (lfgNext d ⟨[], side, idx, sub⟩).length ≤ M) (hM : 1 ≤ M) :
    ((lfgNext d ⟨[], side, idx, sub⟩).map (fun e => (e.1, e.2.lift b)) ++
      childPosLocal d' b side idx sub).length ≤ M := by
  cases he : childPosLocal d' b side idx sub with
  | nil => rw [List.append_nil, List.length_map]; exact hchild
  | cons e es =>
      have hp' := childPosLocal_is_pos d' (by rw [he]; exact List.mem_cons_self)
      have hp : occPolarity d ⟨[], side, idx, sub⟩ = some true := by
        simpa [occPolarity, hseq] using hp'
      rw [lfgNext_root_pos_nil d hp, List.map_nil, List.nil_append, ← he]
      exact Nat.le_trans (childPosLocal_len_le_one d' b side idx sub) hM

private theorem ite_contr_mono {n m : Nat} (h : n ≤ m) :
    (if n = 0 then 1 else 2) ≤ (if m = 0 then 1 else 2) := by
  split <;> split <;> omega

/-- **Global Out-Degree `≤ 2` and Contraction-Free Out-Degree `≤ 1`:**
every vertex in Buss's Logical Flow Graph has out-degree `≤ 2`, and when `d.contrCount = 0` every
vertex has out-degree `≤ 1`. -/
theorem lfgNext_len_le_two_and_contrFree {allowCut : Bool} {Γ Δ : List BForm}
    (d : PKDeriv allowCut Γ Δ) (u : OccNode) :
    (lfgNext d u).length ≤ (if d.contrCount = 0 then 1 else 2) := by
  have h1 : ∀ n, 1 ≤ (if n = 0 then 1 else 2) := fun n => by split <;> omega
  induction d generalizing u with
  | ax | botL | topR =>
      rcases u with ⟨addr, side, idx, sub⟩
      cases addr with
      | nil => exact rootNegLocal_len_le _ side idx sub
      | cons _ _ => simp [lfgNext]
  | weakL _ d ih | weakR _ d ih | contrL _ d ih | contrR _ d ih
  | exchL _ _ d ih | exchR _ _ d ih | negL d ih | negR d ih
  | andL1 d ih | andL2 d ih | orR1 d ih | orR2 d ih | impR d ih =>
      rcases u with ⟨addr, side, idx, sub⟩
      cases addr with
      | nil => exact rootNegLocal_len_le _ side idx sub
      | cons b p =>
          cases b with
          | true => simp [lfgNext]
          | false =>
              cases p with
              | nil =>
                  simp only [lfgNext, ↓reduceIte]; rw [← lfgNext_root]
                  apply append_child_len_le (b := false)
                  · rfl
                  · exact Nat.le_trans (ih _) (ite_contr_mono (by simp only [PKDeriv.contrCount]; omega))
                  · exact h1 _
              | cons a ps =>
                  simp only [lfgNext, reduceCtorEq, ↓reduceIte, List.append_nil, List.length_map]
                  exact Nat.le_trans (ih _)
                    (ite_contr_mono (by simp only [PKDeriv.contrCount]; omega))
  | andR d₁ d₂ ih1 ih2 | orL d₁ d₂ ih1 ih2 | impL d₁ d₂ ih1 ih2 | cut _ d₁ d₂ ih1 ih2 =>
      rcases u with ⟨addr, side, idx, sub⟩
      cases addr with
      | nil => exact rootNegLocal_len_le _ side idx sub
      | cons b p =>
          cases b with
          | false =>
              cases p with
              | nil =>
                  simp only [lfgNext, ↓reduceIte]; rw [← lfgNext_root]
                  apply append_child_len_le (b := false)
                  · rfl
                  · exact Nat.le_trans (ih1 _) (ite_contr_mono (by simp only [PKDeriv.contrCount]; omega))
                  · exact h1 _
              | cons a ps =>
                  simp only [lfgNext, reduceCtorEq, ↓reduceIte, List.append_nil, List.length_map]
                  exact Nat.le_trans (ih1 _)
                    (ite_contr_mono (by simp only [PKDeriv.contrCount]; omega))
          | true =>
              cases p with
              | nil =>
                  simp only [lfgNext, ↓reduceIte]; rw [← lfgNext_root]
                  apply append_child_len_le (b := true)
                  · rfl
                  · exact Nat.le_trans (ih2 _) (ite_contr_mono (by simp only [PKDeriv.contrCount]; omega))
                  · exact h1 _
              | cons a ps =>
                  simp only [lfgNext, reduceCtorEq, ↓reduceIte, List.append_nil, List.length_map]
                  exact Nat.le_trans (ih2 _)
                    (ite_contr_mono (by simp only [PKDeriv.contrCount]; omega))

/-- **Contraction-Free Determinism (`contrFreePK_lfg_out_unique`):**
in any contraction-free `PK` derivation (with or without cuts), every vertex has at most one
outgoing LFG edge: `LFGEdge d k₁ u v₁ → LFGEdge d k₂ u v₂ → k₁ = k₂ ∧ v₁ = v₂`. -/
theorem contrFreePK_lfg_out_unique {allowCut : Bool} {Γ Δ : List BForm}
    (d : PKDeriv allowCut Γ Δ) (hcf : d.contrCount = 0)
    {k₁ k₂ : EdgeKind} {u v₁ v₂ : OccNode}
    (h1 : LFGEdge d k₁ u v₁) (h2 : LFGEdge d k₂ u v₂) :
    k₁ = k₂ ∧ v₁ = v₂ := by
  have hlen := lfgNext_len_le_two_and_contrFree d u
  simp only [hcf, ↓reduceIte] at hlen
  dsimp only [LFGEdge] at h1 h2
  cases hl : lfgNext d u with
  | nil => rw [hl] at h1; cases h1
  | cons e es =>
      cases es with
      | nil =>
          rw [hl, List.mem_singleton] at h1 h2
          have heq : (k₁, v₁) = (k₂, v₂) := h1.trans h2.symm
          exact Prod.mk.inj heq
      | cons _ _ => rw [hl] at hlen; simp at hlen

/-- Enumerate all maximal directed LFG paths starting from `u` in a cut-free `PK` derivation `d`,
bounded by `fuel` steps (exact when `fuel = 2 * d.proofHeight + 2`). -/
def lfgMaxPathsAux {Γ Δ : List BForm} (d : PKDeriv false Γ Δ) :
    Nat → OccNode → List (List OccNode)
  | 0, u => [[u]]
  | fuel + 1, u =>
      match lfgNext d u with
      | [] => [[u]]
      | es => (es.map (fun e => (lfgMaxPathsAux d fuel e.2).map (u :: ·))).flatten

/-- Complete list of maximal directed LFG paths starting at `u` in a cut-free `PK` derivation `d`. -/
def lfgMaxPaths {Γ Δ : List BForm} (d : PKDeriv false Γ Δ) (u : OccNode) : List (List OccNode) :=
  lfgMaxPathsAux d (2 * d.proofHeight + 2) u

private theorem lfgMaxPathsAux_pos_len {Γ Δ : List BForm} (d : PKDeriv false Γ Δ)
    (fuel : Nat) (u : OccNode) : 1 ≤ (lfgMaxPathsAux d fuel u).length := by
  induction fuel generalizing u with
  | zero => exact Nat.le_refl 1
  | succ f ih =>
      dsimp only [lfgMaxPathsAux]
      cases lfgNext d u with
      | nil => exact Nat.le_refl 1
      | cons e es =>
          simp only [List.map_cons, List.flatten_cons, List.length_append, List.length_map]
          have := ih e.2; omega

private theorem lfgMaxPathsAux_of_pos_eq_one {Γ Δ : List BForm} (d : PKDeriv false Γ Δ) :
    ∀ (fuel : Nat) (u : OccNode), occPolarity d u = some true →
      (lfgMaxPathsAux d fuel u).length = 1
  | 0, _, _ => rfl
  | fuel + 1, u, hp => by
      dsimp only [lfgMaxPathsAux]
      have hlen := lfgNext_pos_len_le_one d hp
      cases hl : lfgNext d u with
      | nil => rfl
      | cons e es =>
          cases es with
          | nil =>
              have hedge : LFGEdge d e.1 u e.2 := by
                dsimp only [LFGEdge]; rw [hl]; exact List.mem_cons_self
              have hvpos : occPolarity d e.2 = some true := by
                obtain ⟨_, _, _, hspec⟩ := lfgEdge_spec d hedge
                cases hk : e.1 with
                | cut => exact False.elim (cutFreePK_lfg_no_cut_edges d (hk ▸ hedge))
                | «axiom» => rw [hk] at hspec; rw [hp] at hspec; cases hspec.1
                | logical | structural =>
                    rw [hk] at hspec; rcases hspec with ⟨pol, hpu, hpv, _⟩
                    rw [hp] at hpu; cases hpu; exact hpv
              simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
                List.append_nil, List.length_map]
              exact lfgMaxPathsAux_of_pos_eq_one d fuel e.2 hvpos
          | cons _ _ => rw [hl] at hlen; simp at hlen

private theorem length_flatten_map_le {α β : Type*} (f : α → List β) (xs : List α) (B : Nat)
    (h : ∀ x ∈ xs, (f x).length ≤ B) : (xs.map f).flatten.length ≤ xs.length * B := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
      simp only [List.map_cons, List.flatten_cons, List.length_append, List.length_cons,
        Nat.add_mul, Nat.one_mul]
      have h1 := h x List.mem_cons_self
      have h2 := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
      omega

private theorem lfgMaxPathsAux_lift_le {Γ Δ Γ' Δ' : List BForm}
    {d : PKDeriv false Γ Δ} {d' : PKDeriv false Γ' Δ'} (b : Bool)
    (hseq : ∀ p, seqAt d' (b :: p) = seqAt d p)
    (hlift : ∀ x : OccNode, occPolarity d x ≠ some true →
      lfgNext d' (x.lift b) = (lfgNext d x).map (fun e => (e.1, e.2.lift b))) :
    ∀ (fuel : Nat) (x : OccNode),
      (lfgMaxPathsAux d' fuel (x.lift b)).length ≤ (lfgMaxPathsAux d fuel x).length
  | 0, _ => Nat.le_refl 1
  | fuel + 1, x => by
      by_cases hpos : occPolarity d x = some true
      · have hpos' : occPolarity d' (x.lift b) = some true := by
          simpa [occPolarity, OccNode.lift, hseq] using hpos
        rw [lfgMaxPathsAux_of_pos_eq_one d' (fuel + 1) _ hpos']
        exact lfgMaxPathsAux_pos_len d (fuel + 1) x
      · dsimp only [lfgMaxPathsAux]
        rw [hlift x hpos]
        cases hl : lfgNext d x with
        | nil => exact Nat.le_refl 1
        | cons e es =>
            simp only [List.map_cons, List.flatten_cons, List.length_append, List.length_map]
            have h1 := lfgMaxPathsAux_lift_le b hseq hlift fuel e.2
            suffices hrest : ∀ ls : List (EdgeKind × OccNode),
                ((ls.map (fun e => (e.1, e.2.lift b))).map
                  (fun e => (lfgMaxPathsAux d' fuel e.2).map (x.lift b :: ·))).flatten.length ≤
                (ls.map (fun e => (lfgMaxPathsAux d fuel e.2).map (x :: ·))).flatten.length by
              have h2 := hrest es; omega
            intro ls
            induction ls with
            | nil => simp
            | cons e' es' ihs =>
                simp only [List.map_cons, List.flatten_cons, List.length_append, List.length_map]
                have ha := lfgMaxPathsAux_lift_le b hseq hlift fuel e'.2
                omega

private theorem lfgNext_child_eq_of_not_pos {Γ Δ Γ' Δ' : List BForm}
    {d : PKDeriv false Γ Δ} {d' : PKDeriv false Γ' Δ'} (b : Bool)
    (hseq : seqAt d' [b] = seqAt d [])
    (heq : ∀ x : OccNode, lfgNext d' (x.lift b) =
      (lfgNext d x).map (fun e => (e.1, e.2.lift b)) ++
        (if x.addr = [] then childPosLocal d' b x.side x.idx x.sub else []))
    (x : OccNode) (hnp : occPolarity d x ≠ some true) :
    lfgNext d' (x.lift b) = (lfgNext d x).map (fun e => (e.1, e.2.lift b)) := by
  rw [heq x]
  split
  · rename_i hnil
    cases hc : childPosLocal d' b x.side x.idx x.sub with
    | nil => rw [List.append_nil]
    | cons e es =>
        exfalso; apply hnp
        have hp' := childPosLocal_is_pos d' (by rw [hc]; exact List.mem_cons_self)
        rcases x with ⟨addr, side, idx, sub⟩
        dsimp only at hnil; subst hnil
        simpa [occPolarity, hseq] using hp'
  · rw [List.append_nil]

private theorem rootNegLocal_target_addr {Γ Δ : List BForm} (d : PKDeriv false Γ Δ)
    {side : SeqSide} {idx : Nat} {sub : SubPath} {e : EdgeKind × OccNode}
    (h : e ∈ rootNegLocal d side idx sub) :
    (e.2.addr = [] ∧ e.1 = .axiom) ∨ (∃ b, e.2.addr = [b]) := by
  rcases e with ⟨ek, ev⟩
  have hs := rootNegLocal_spec d h
  rcases hs with ⟨_, _, _, hrest⟩
  cases ek with
  | cut =>
      have hedge : LFGEdge d .cut ⟨[], side, idx, sub⟩ ev := by
        dsimp only [LFGEdge]; rw [lfgNext_root]; exact h
      exact False.elim (cutFreePK_lfg_no_cut_edges d hedge)
  | «axiom» => exact Or.inl ⟨hrest.2.2.symm, rfl⟩
  | logical | structural =>
      rcases hrest with ⟨pol, _, _, hlen⟩
      cases pol with
      | true => simp at hlen
      | false =>
          cases ha : ev.addr with
          | nil => simp [ha] at hlen
          | cons b ps =>
              cases ps with
              | nil => exact Or.inr ⟨b, rfl⟩
              | cons _ _ => simp [ha] at hlen

private theorem maxPaths_of_contrFree {Γ Δ : List BForm} (d : PKDeriv false Γ Δ)
    (hcf : d.contrCount = 0) :
    ∀ (f : Nat) (v : OccNode), (lfgMaxPathsAux d f v).length ≤ 1
  | 0, _ => Nat.le_refl 1
  | f + 1, v => by
      dsimp only [lfgMaxPathsAux]
      have hle := lfgNext_len_le_two_and_contrFree d v
      simp only [hcf, ↓reduceIte] at hle
      cases hl : lfgNext d v with
      | nil => exact Nat.le_refl 1
      | cons e es =>
          cases es with
          | nil =>
              simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
                List.append_nil, List.length_map]
              exact maxPaths_of_contrFree d hcf f e.2
          | cons _ _ => rw [hl] at hle; simp at hle

private theorem maxPaths_of_step {Γ' Δ' : List BForm} (d' : PKDeriv false Γ' Δ')
    (k m : Nat) (hk : 1 ≤ k) (hm : 1 ≤ m)
    (hroot : ∀ side idx sub, (rootNegLocal d' side idx sub).length ≤ k)
    (hchild : ∀ f b (x : OccNode), (lfgMaxPathsAux d' f (x.lift b)).length ≤ m) :
    ∀ f u, (lfgMaxPathsAux d' f u).length ≤ k * m := by
  have h1km : 1 ≤ k * m := by
    calc 1 = 1 * 1 := rfl
      _ ≤ k * m := Nat.mul_le_mul hk hm
  intro fuel u
  rcases u with ⟨addr, side, idx, sub⟩
  cases addr with
  | cons b p =>
      exact Nat.le_trans (hchild fuel b ⟨p, side, idx, sub⟩)
        (Nat.le_mul_of_pos_left m (by omega))
  | nil =>
      cases fuel with
      | zero => exact h1km
      | succ f =>
          dsimp only [lfgMaxPathsAux]; rw [lfgNext_root]
          cases hl : rootNegLocal d' side idx sub with
          | nil => exact h1km
          | cons e es =>
              have hbound : ∀ x ∈ e :: es,
                  ((lfgMaxPathsAux d' f x.2).map (⟨[], side, idx, sub⟩ :: ·)).length ≤ m := by
                intro x hx; rcases x with ⟨xk, xv⟩; rw [List.length_map]
                have hm' : (xk, xv) ∈ rootNegLocal d' side idx sub := by rw [hl]; exact hx
                rcases rootNegLocal_target_addr d' hm' with ⟨_, hax⟩ | ⟨b, hb⟩
                · dsimp only at hax; subst hax
                  obtain ⟨_, _, _, _, hpv, _⟩ := rootNegLocal_spec d' hm'
                  rw [lfgMaxPathsAux_of_pos_eq_one d' f xv hpv]; exact hm
                · have heq : xv = OccNode.lift b ⟨[], xv.side, xv.idx, xv.sub⟩ := by
                    cases xv; dsimp only at hb; subst hb; rfl
                  rw [heq]; exact hchild f b _
              have hfl := length_flatten_map_le _ (e :: es) m hbound
              have hlen := hroot side idx sub; rw [hl] at hlen
              exact Nat.le_trans hfl (Nat.mul_le_mul_right m hlen)

private theorem unary_child_bound {Γ Δ Γ' Δ' : List BForm}
    (d' : PKDeriv false Γ' Δ') (d : PKDeriv false Γ Δ)
    (hseq : ∀ p, seqAt d' (false :: p) = seqAt d p)
    (hnextF : ∀ x : OccNode, lfgNext d' (x.lift false) =
      (lfgNext d x).map (fun e => (e.1, e.2.lift false)) ++
        (if x.addr = [] then childPosLocal d' false x.side x.idx x.sub else []))
    (hnextT : ∀ x : OccNode, lfgNext d' (x.lift true) = [])
    (ih : ∀ f x, (lfgMaxPathsAux d f x).length ≤ 2 ^ d.contrCount) :
    ∀ f b (x : OccNode), (lfgMaxPathsAux d' f (x.lift b)).length ≤ 2 ^ d.contrCount := by
  intro f b x
  cases b with
  | false =>
      exact Nat.le_trans (lfgMaxPathsAux_lift_le false hseq
        (lfgNext_child_eq_of_not_pos false (hseq []) hnextF) f x) (ih f x)
  | true =>
      cases f with
      | zero => exact Nat.one_le_two_pow
      | succ f' => simp only [lfgMaxPathsAux, hnextT]; exact Nat.one_le_two_pow

/-- **Carbone–Semmes / Buss Exponential Contraction-Branching Theorem
(`cutFreePK_maxPaths_le_two_pow_contr`):**
in ANY cut-free `PK` derivation `d`, from EVERY occurrence `u`, the number of maximal directed
Logical Flow Graph paths starting at `u` is at most `2 ^ d.contrCount`! -/
theorem cutFreePK_maxPaths_le_two_pow_contr {Γ Δ : List BForm} (d : PKDeriv false Γ Δ) :
    ∀ (fuel : Nat) (u : OccNode), (lfgMaxPathsAux d fuel u).length ≤ 2 ^ d.contrCount := by
  induction d with
  | ax φ => exact fun f u => maxPaths_of_contrFree (.ax φ) rfl f u
  | botL => exact fun f u => maxPaths_of_contrFree .botL rfl f u
  | topR => exact fun f u => maxPaths_of_contrFree .topR rfl f u
  | weakL φ d ih =>
      simpa only [PKDeriv.contrCount, Nat.one_mul] using maxPaths_of_step (.weakL φ d) 1 (2 ^ d.contrCount)
        (Nat.le_refl 1) Nat.one_le_two_pow
        (fun side idx sub => by cases side <;> (try cases idx) <;> first | exact Nat.zero_le 1 | exact sidePol_len_le)
        (unary_child_bound (.weakL φ d) d (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) ih)
  | weakR φ d ih =>
      simpa only [PKDeriv.contrCount, Nat.one_mul] using maxPaths_of_step (.weakR φ d) 1 (2 ^ d.contrCount)
        (Nat.le_refl 1) Nat.one_le_two_pow
        (fun side idx sub => by cases side <;> (try cases idx) <;> first | exact Nat.zero_le 1 | exact sidePol_len_le)
        (unary_child_bound (.weakR φ d) d (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) ih)
  | contrL φ d ih =>
      have h := maxPaths_of_step (.contrL φ d) 2 (2 ^ d.contrCount) (by decide) Nat.one_le_two_pow
        (fun side idx sub => by have := rootNegLocal_len_le (.contrL φ d) side idx sub; split at this <;> omega)
        (unary_child_bound (.contrL φ d) d (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) ih)
      simpa only [PKDeriv.contrCount, Nat.pow_succ, Nat.mul_comm 2] using h
  | contrR φ d ih =>
      have h := maxPaths_of_step (.contrR φ d) 2 (2 ^ d.contrCount) (by decide) Nat.one_le_two_pow
        (fun side idx sub => by have := rootNegLocal_len_le (.contrR φ d) side idx sub; split at this <;> omega)
        (unary_child_bound (.contrR φ d) d (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) ih)
      simpa only [PKDeriv.contrCount, Nat.pow_succ, Nat.mul_comm 2] using h
  | exchL φ ψ d ih =>
      simpa only [PKDeriv.contrCount, Nat.one_mul] using maxPaths_of_step (.exchL φ ψ d) 1 (2 ^ d.contrCount)
        (Nat.le_refl 1) Nat.one_le_two_pow (fun side idx sub => by cases side <;> exact sidePol_len_le)
        (unary_child_bound (.exchL φ ψ d) d (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) ih)
  | exchR φ ψ d ih =>
      simpa only [PKDeriv.contrCount, Nat.one_mul] using maxPaths_of_step (.exchR φ ψ d) 1 (2 ^ d.contrCount)
        (Nat.le_refl 1) Nat.one_le_two_pow (fun side idx sub => by cases side <;> exact sidePol_len_le)
        (unary_child_bound (.exchR φ ψ d) d (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) ih)
  | negL d ih | andL1 d ih | andL2 d ih =>
      simpa only [PKDeriv.contrCount, Nat.one_mul] using maxPaths_of_step _ 1 (2 ^ d.contrCount)
        (Nat.le_refl 1) Nat.one_le_two_pow (fun side idx sub => by
          cases side <;> [cases idx; skip] <;> (try cases sub) <;> (try rename_i s _; cases s) <;>
            first | exact Nat.zero_le 1 | exact sidePol_len_le | exact guardPol_len_le)
        (unary_child_bound _ d (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) ih)
  | negR d ih | orR1 d ih | orR2 d ih | impR d ih =>
      simpa only [PKDeriv.contrCount, Nat.one_mul] using maxPaths_of_step _ 1 (2 ^ d.contrCount)
        (Nat.le_refl 1) Nat.one_le_two_pow (fun side idx sub => by
          cases side <;> [skip; cases idx] <;> (try cases sub) <;> (try rename_i s _; cases s) <;>
            first | exact Nat.zero_le 1 | exact sidePol_len_le | exact guardPol_len_le)
        (unary_child_bound _ d (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) ih)
  | andR d₁ d₂ ih1 ih2 =>
      simpa only [PKDeriv.contrCount, Nat.one_mul] using
        maxPaths_of_step (.andR d₁ d₂) 1 (2 ^ (d₁.contrCount + d₂.contrCount)) (Nat.le_refl 1) Nat.one_le_two_pow
          (fun side idx sub => by
            cases side <;> [skip; cases idx] <;> (try cases sub) <;> (try rename_i s _; cases s) <;>
              dsimp only [rootNegLocal] <;> (try split) <;>
              first | exact Nat.zero_le 1 | exact sidePol_len_le | exact guardPol_len_le)
          (fun f b x => match b with
            | false => Nat.le_trans (lfgMaxPathsAux_lift_le false (fun _ => rfl)
                (lfgNext_child_eq_of_not_pos false rfl (fun _ => rfl)) f x)
                (Nat.le_trans (ih1 f x) (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _)))
            | true => Nat.le_trans (lfgMaxPathsAux_lift_le true (fun _ => rfl)
                (lfgNext_child_eq_of_not_pos true rfl (fun _ => rfl)) f x)
                (Nat.le_trans (ih2 f x) (Nat.pow_le_pow_right (by decide) (Nat.le_add_left _ _))))
  | orL d₁ d₂ ih1 ih2 | impL d₁ d₂ ih1 ih2 =>
      simpa only [PKDeriv.contrCount, Nat.one_mul] using
        maxPaths_of_step _ 1 (2 ^ (d₁.contrCount + d₂.contrCount)) (Nat.le_refl 1) Nat.one_le_two_pow
          (fun side idx sub => by
            cases side <;> [cases idx; skip] <;> (try cases sub) <;> (try rename_i s _; cases s) <;>
              dsimp only [rootNegLocal] <;> (try split) <;>
              first | exact Nat.zero_le 1 | exact sidePol_len_le | exact guardPol_len_le)
          (fun f b x => match b with
            | false => Nat.le_trans (lfgMaxPathsAux_lift_le false (fun _ => rfl)
                (lfgNext_child_eq_of_not_pos false rfl (fun _ => rfl)) f x)
                (Nat.le_trans (ih1 f x) (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _)))
            | true => Nat.le_trans (lfgMaxPathsAux_lift_le true (fun _ => rfl)
                (lfgNext_child_eq_of_not_pos true rfl (fun _ => rfl)) f x)
                (Nat.le_trans (ih2 f x) (Nat.pow_le_pow_right (by decide) (Nat.le_add_left _ _))))
  | cut h _ _ => nomatch h

/-- **Carbone–Semmes / Buss Contraction Lower Bound (`cutFreePK_contrCount_lower_bound`):**
if a cut-free `PK` derivation `d` realizes at least `M` maximal directed LFG paths from some
occurrence `u`, then `M ≤ 2 ^ d.contrCount` and `Nat.log2 M ≤ d.contrCount`. -/
theorem cutFreePK_contrCount_lower_bound {Γ Δ : List BForm} (d : PKDeriv false Γ Δ)
    (u : OccNode) {M : Nat} (hM : M ≤ (lfgMaxPaths d u).length) :
    M ≤ 2 ^ d.contrCount ∧ Nat.log2 M ≤ d.contrCount := by
  have h1 : M ≤ 2 ^ d.contrCount :=
    Nat.le_trans hM (cutFreePK_maxPaths_le_two_pow_contr d (2 * d.proofHeight + 2) u)
  refine ⟨h1, ?_⟩
  by_cases h0 : M = 0
  · subst h0; exact Nat.zero_le _
  · have hlt : M < 2 ^ (d.contrCount + 1) := by
      rw [Nat.pow_succ]; have := @Nat.one_le_two_pow d.contrCount; omega
    by_contra hgt
    have hge : d.contrCount + 1 ≤ Nat.log2 M := by omega
    have hpow := Nat.le_trans (Nat.pow_le_pow_right (by decide) hge)
      (Nat.log2_self_le h0)
    omega

/-- Tight cut-free contraction witness: derives `[p → (p → q), p] ⊢ [q]` with `contrCount = 1`,
realizing `2 = 2 ^ 1` distinct maximal directed LFG paths from the contracted occurrence of `p`. -/
def contrBranchWitness :
    PKDeriv false [.imp (.var 0) (.imp (.var 0) (.var 1)), .var 0] [.var 1] :=
  let p := BForm.var 0
  let q := BForm.var 1
  let d1 : PKDeriv false [.imp p q, p] [q] := .impL (.ax p) (.ax q)
  let d2 : PKDeriv false [.imp p (.imp p q), p, p] [q] := .impL (.ax p) d1
  let d3 : PKDeriv false [p, .imp p (.imp p q), p] [q] :=
    .exchL (Γ₁ := []) (.imp p (.imp p q)) p d2
  let d4 : PKDeriv false [p, p, .imp p (.imp p q)] [q] :=
    .exchL (Γ₁ := [p]) (.imp p (.imp p q)) p d3
  let d5 : PKDeriv false [p, .imp p (.imp p q)] [q] := .contrL p d4
  .exchL (Γ₁ := []) p (.imp p (.imp p q)) d5

/-- Exact tightness verification: `contrBranchWitness` has `contrCount = 1` and realizes exactly
`2 = 2 ^ 1` maximal directed LFG paths from `⟨[], .ant, 1, []⟩`. -/
theorem contrBranchWitness_tight :
    contrBranchWitness.contrCount = 1 ∧
    (lfgMaxPaths contrBranchWitness ⟨[], .ant, 1, []⟩).length = 2 :=
  ⟨rfl, by decide⟩

/-! ## Section 4: Polynomial Equivalence `PK ≡_p Frege` & Buss (1995) Simulation Lattice -/

/-- Conjunction formula `φ₁ ∧ (φ₂ ∧ ... ∧ ⊤)` representing an antecedent list `Γ`. -/
def listAnd : List BForm → BForm
  | [] => .top
  | φ :: Γ => .and φ (listAnd Γ)

/-- Disjunction formula `ψ₁ ∨ (ψ₂ ∨ ... ∨ ⊥)` representing a succedent list `Δ`. -/
def listOr : List BForm → BForm
  | [] => .bot
  | ψ :: Δ => .or ψ (listOr Δ)

/-- Implicational formula `(listAnd Γ) → (listOr Δ)` representing a sequent `Γ ⊢ Δ`. -/
def seqForm (Γ Δ : List BForm) : BForm :=
  .imp (listAnd Γ) (listOr Δ)

private theorem listAnd_bSize_le (Γ : List BForm) : (listAnd Γ).bSize ≤ 2 * listBSize Γ + 1 := by
  induction Γ with
  | nil => simp [listAnd, listBSize, BForm.bSize]
  | cons φ Γ ih =>
      have := φ.bSize_pos
      simp only [listAnd, listBSize, List.map_cons, List.sum_cons, BForm.bSize] at ih ⊢; omega

private theorem listOr_bSize_le (Δ : List BForm) : (listOr Δ).bSize ≤ 2 * listBSize Δ + 1 := by
  induction Δ with
  | nil => simp [listOr, listBSize, BForm.bSize]
  | cons ψ Δ ih =>
      have := ψ.bSize_pos
      simp only [listOr, listBSize, List.map_cons, List.sum_cons, BForm.bSize] at ih ⊢; omega

private def tfAndMono {A A' B B' : BForm} (d₁ : TreeFregeProof (.imp A A'))
    (d₂ : TreeFregeProof (.imp B B')) : TreeFregeProof (.imp (.and A B) (.and A' B')) :=
  tfAndI_under (tfSyl (.ax (.axAndEL A B)) d₁) (tfSyl (.ax (.axAndER A B)) d₂)

private theorem tfAndMono_size {A A' B B' : BForm} (d₁ : TreeFregeProof (.imp A A'))
    (d₂ : TreeFregeProof (.imp B B')) :
    (tfAndMono d₁ d₂).treeSize ≤
      d₁.treeSize + d₂.treeSize + 60 * (A.bSize + A'.bSize + B.bSize + B'.bSize) + 150 := by
  dsimp only [tfAndMono]
  have h0 := tfAndI_under_size (tfSyl (.ax (.axAndEL A B)) d₁) (tfSyl (.ax (.axAndER A B)) d₂)
  have h1 := tfSyl_size (.ax (.axAndEL A B)) d₁
  have h2 := tfSyl_size (.ax (.axAndER A B)) d₂
  simp only [TreeFregeProof.treeSize, FregeAxiom.formula, BForm.bSize] at h0 h1 h2; omega

private def tfOrMono {A A' B B' : BForm} (d₁ : TreeFregeProof (.imp A A'))
    (d₂ : TreeFregeProof (.imp B B')) : TreeFregeProof (.imp (.or A B) (.or A' B')) :=
  tfOrE (tfSyl d₁ (.ax (.axOrIL A' B'))) (tfSyl d₂ (.ax (.axOrIR A' B')))

private theorem tfOrMono_size {A A' B B' : BForm} (d₁ : TreeFregeProof (.imp A A'))
    (d₂ : TreeFregeProof (.imp B B')) :
    (tfOrMono d₁ d₂).treeSize ≤
      d₁.treeSize + d₂.treeSize + 60 * (A.bSize + A'.bSize + B.bSize + B'.bSize) + 150 := by
  dsimp only [tfOrMono]
  have h0 := tfOrE_size (tfSyl d₁ (.ax (.axOrIL A' B'))) (tfSyl d₂ (.ax (.axOrIR A' B')))
  have h1 := tfSyl_size d₁ (.ax (.axOrIL A' B'))
  have h2 := tfSyl_size d₂ (.ax (.axOrIR A' B'))
  simp only [TreeFregeProof.treeSize, FregeAxiom.formula, BForm.bSize] at h0 h1 h2; omega

private def tfAndAssocL (A B C : BForm) : TreeFregeProof (.imp (.and (.and A B) C) (.and A (.and B C))) :=
  tfAndI_under (tfSyl (.ax (.axAndEL (.and A B) C)) (.ax (.axAndEL A B)))
    (tfAndI_under (tfSyl (.ax (.axAndEL (.and A B) C)) (.ax (.axAndER A B))) (.ax (.axAndER (.and A B) C)))

private theorem tfAndAssocL_size (A B C : BForm) :
    (tfAndAssocL A B C).treeSize ≤ 250 * (A.bSize + B.bSize + C.bSize) + 400 := by
  dsimp only [tfAndAssocL]; refine Nat.le_trans (tfAndI_under_size _ _) ?_
  have h1 := tfSyl_size (.ax (.axAndEL (.and A B) C)) (.ax (.axAndEL A B))
  have h2 := tfAndI_under_size (tfSyl (.ax (.axAndEL (.and A B) C)) (.ax (.axAndER A B))) (.ax (.axAndER (.and A B) C))
  have h3 := tfSyl_size (.ax (.axAndEL (.and A B) C)) (.ax (.axAndER A B))
  simp only [TreeFregeProof.treeSize, FregeAxiom.formula, BForm.bSize] at h1 h2 h3 ⊢; omega

private def tfAndAssocR (A B C : BForm) : TreeFregeProof (.imp (.and A (.and B C)) (.and (.and A B) C)) :=
  tfAndI_under (tfAndI_under (.ax (.axAndEL A (.and B C)))
      (tfSyl (.ax (.axAndER A (.and B C))) (.ax (.axAndEL B C))))
    (tfSyl (.ax (.axAndER A (.and B C))) (.ax (.axAndER B C)))

private theorem tfAndAssocR_size (A B C : BForm) :
    (tfAndAssocR A B C).treeSize ≤ 250 * (A.bSize + B.bSize + C.bSize) + 400 := by
  dsimp only [tfAndAssocR]; refine Nat.le_trans (tfAndI_under_size _ _) ?_
  have h1 := tfAndI_under_size (.ax (.axAndEL A (.and B C))) (tfSyl (.ax (.axAndER A (.and B C))) (.ax (.axAndEL B C)))
  have h2 := tfSyl_size (.ax (.axAndER A (.and B C))) (.ax (.axAndEL B C))
  have h3 := tfSyl_size (.ax (.axAndER A (.and B C))) (.ax (.axAndER B C))
  simp only [TreeFregeProof.treeSize, FregeAxiom.formula, BForm.bSize] at h1 h2 h3 ⊢; omega

private def tfOrAssocL (A B C : BForm) : TreeFregeProof (.imp (.or (.or A B) C) (.or A (.or B C))) :=
  tfOrE (tfOrE (.ax (.axOrIL A (.or B C))) (tfSyl (.ax (.axOrIL B C)) (.ax (.axOrIR A (.or B C)))))
    (tfSyl (.ax (.axOrIR B C)) (.ax (.axOrIR A (.or B C))))

private theorem tfOrAssocL_size (A B C : BForm) :
    (tfOrAssocL A B C).treeSize ≤ 200 * (A.bSize + B.bSize + C.bSize) + 300 := by
  dsimp only [tfOrAssocL]; refine Nat.le_trans (tfOrE_size _ _) ?_
  have h1 := tfOrE_size (.ax (.axOrIL A (.or B C))) (tfSyl (.ax (.axOrIL B C)) (.ax (.axOrIR A (.or B C))))
  have h2 := tfSyl_size (.ax (.axOrIL B C)) (.ax (.axOrIR A (.or B C)))
  have h3 := tfSyl_size (.ax (.axOrIR B C)) (.ax (.axOrIR A (.or B C)))
  simp only [TreeFregeProof.treeSize, FregeAxiom.formula, BForm.bSize] at h1 h2 h3 ⊢; omega

private def tfOrAssocR (A B C : BForm) : TreeFregeProof (.imp (.or A (.or B C)) (.or (.or A B) C)) :=
  tfOrE (tfSyl (.ax (.axOrIL A B)) (.ax (.axOrIL (.or A B) C)))
    (tfOrE (tfSyl (.ax (.axOrIR A B)) (.ax (.axOrIL (.or A B) C))) (.ax (.axOrIR (.or A B) C)))

private theorem tfOrAssocR_size (A B C : BForm) :
    (tfOrAssocR A B C).treeSize ≤ 200 * (A.bSize + B.bSize + C.bSize) + 300 := by
  dsimp only [tfOrAssocR]; refine Nat.le_trans (tfOrE_size _ _) ?_
  have h1 := tfSyl_size (.ax (.axOrIL A B)) (.ax (.axOrIL (.or A B) C))
  have h2 := tfOrE_size (tfSyl (.ax (.axOrIR A B)) (.ax (.axOrIL (.or A B) C))) (.ax (.axOrIR (.or A B) C))
  have h3 := tfSyl_size (.ax (.axOrIR A B)) (.ax (.axOrIL (.or A B) C))
  simp only [TreeFregeProof.treeSize, FregeAxiom.formula, BForm.bSize] at h1 h2 h3 ⊢; omega

private def tfOrComm (A B : BForm) : TreeFregeProof (.imp (.or A B) (.or B A)) :=
  tfOrE (.ax (.axOrIR B A)) (.ax (.axOrIL B A))

private theorem tfOrComm_size (A B : BForm) :
    (tfOrComm A B).treeSize ≤ 40 * (A.bSize + B.bSize) + 50 := by
  dsimp only [tfOrComm]
  have h := tfOrE_size (.ax (.axOrIR B A)) (.ax (.axOrIL B A))
  simp only [TreeFregeProof.treeSize, FregeAxiom.formula, BForm.bSize] at h; omega

private def tfListAndSplit : (Γ₁ Γ₂ : List BForm) →
    TreeFregeProof (.imp (listAnd (Γ₁ ++ Γ₂)) (.and (listAnd Γ₁) (listAnd Γ₂)))
  | [], Γ₂ => tfAndI_under (tfWeaken (listAnd Γ₂) (.ax .axTop)) (tfId (listAnd Γ₂))
  | φ :: Γ₁, Γ₂ =>
      tfSyl (tfAndMono (tfId φ) (tfListAndSplit Γ₁ Γ₂)) (tfAndAssocR φ (listAnd Γ₁) (listAnd Γ₂))

private theorem tfListAndSplit_size (Γ₁ Γ₂ : List BForm) :
    (tfListAndSplit Γ₁ Γ₂).treeSize ≤
      1500 * (Γ₁.length + 1) * (listBSize Γ₁ + listBSize Γ₂ + 1) := by
  induction Γ₁ with
  | nil =>
      dsimp only [tfListAndSplit, listAnd, List.length_nil]; rw [listBSize_nil]
      refine Nat.le_trans (tfAndI_under_size _ _) ?_
      have h1 := tfWeaken_size (listAnd Γ₂) (.ax .axTop)
      have h2 := tfId_size (listAnd Γ₂); have h3 := listAnd_bSize_le Γ₂
      simp only [List.nil_append, TreeFregeProof.treeSize, FregeAxiom.formula, BForm.bSize] at h1 h2 ⊢; omega
  | cons φ Γ₁ ih =>
      dsimp only [tfListAndSplit]
      let m := tfAndMono (tfId φ) (tfListAndSplit Γ₁ Γ₂)
      change (tfSyl m (tfAndAssocR φ (listAnd Γ₁) (listAnd Γ₂))).treeSize ≤ _
      refine Nat.le_trans (tfSyl_size _ _) ?_
      have h1 : m.treeSize ≤ (tfListAndSplit Γ₁ Γ₂).treeSize +
          200 * (φ.bSize + (listAnd (Γ₁ ++ Γ₂)).bSize + (listAnd Γ₁).bSize + (listAnd Γ₂).bSize) + 300 := by
        dsimp only [m]; refine Nat.le_trans (tfAndMono_size _ _) ?_
        have h2 := tfId_size φ; simp only [BForm.bSize] at h2 ⊢; omega
      have h3 := tfAndAssocR_size φ (listAnd Γ₁) (listAnd Γ₂)
      have hA1 := listAnd_bSize_le Γ₁; have hA2 := listAnd_bSize_le Γ₂
      have hA12 := listAnd_bSize_le (Γ₁ ++ Γ₂); rw [listBSize_append] at hA12
      simp only [List.cons_append, listAnd, List.length_cons, listBSize_cons, BForm.bSize] at ih h3 ⊢
      have hmono : 1500 * (Γ₁.length + 1) * (listBSize Γ₁ + listBSize Γ₂ + 1) ≤
          1500 * (Γ₁.length + 1) * (φ.bSize + listBSize Γ₁ + listBSize Γ₂ + 1) :=
        Nat.mul_le_mul_left _ (by omega)
      have hmul : 1500 * (Γ₁.length + 1 + 1) * (φ.bSize + listBSize Γ₁ + listBSize Γ₂ + 1) =
          1500 * (Γ₁.length + 1) * (φ.bSize + listBSize Γ₁ + listBSize Γ₂ + 1) +
            1500 * (φ.bSize + listBSize Γ₁ + listBSize Γ₂ + 1) := by
        rw [Nat.mul_add 1500, Nat.mul_one, Nat.add_mul]
      have := φ.bSize_pos; omega

private def tfListOrMerge : (Δ₁ Δ₂ : List BForm) →
    TreeFregeProof (.imp (.or (listOr Δ₁) (listOr Δ₂)) (listOr (Δ₁ ++ Δ₂)))
  | [], Δ₂ => tfOrE (.ax (.axBotE (listOr Δ₂))) (tfId (listOr Δ₂))
  | φ :: Δ₁, Δ₂ =>
      tfSyl (tfOrAssocL φ (listOr Δ₁) (listOr Δ₂)) (tfOrMono (tfId φ) (tfListOrMerge Δ₁ Δ₂))

private theorem tfListOrMerge_size (Δ₁ Δ₂ : List BForm) :
    (tfListOrMerge Δ₁ Δ₂).treeSize ≤
      1500 * (Δ₁.length + 1) * (listBSize Δ₁ + listBSize Δ₂ + 1) := by
  induction Δ₁ with
  | nil =>
      dsimp only [tfListOrMerge, listOr, List.length_nil]; rw [listBSize_nil]
      refine Nat.le_trans (tfOrE_size _ _) ?_
      have h1 := tfId_size (listOr Δ₂); have h2 := listOr_bSize_le Δ₂
      simp only [List.nil_append, TreeFregeProof.treeSize, FregeAxiom.formula, BForm.bSize] at h1 ⊢; omega
  | cons φ Δ₁ ih =>
      dsimp only [tfListOrMerge]
      let m := tfOrMono (tfId φ) (tfListOrMerge Δ₁ Δ₂)
      change (tfSyl (tfOrAssocL φ (listOr Δ₁) (listOr Δ₂)) m).treeSize ≤ _
      refine Nat.le_trans (tfSyl_size _ _) ?_
      have h1 := tfOrAssocL_size φ (listOr Δ₁) (listOr Δ₂)
      have h2 : m.treeSize ≤ (tfListOrMerge Δ₁ Δ₂).treeSize +
          200 * (φ.bSize + (listOr Δ₁).bSize + (listOr Δ₂).bSize + (listOr (Δ₁ ++ Δ₂)).bSize) + 300 := by
        dsimp only [m]; refine Nat.le_trans (tfOrMono_size _ _) ?_
        have h3 := tfId_size φ; simp only [BForm.bSize] at h3 ⊢; omega
      have hO1 := listOr_bSize_le Δ₁; have hO2 := listOr_bSize_le Δ₂
      have hO12 := listOr_bSize_le (Δ₁ ++ Δ₂); rw [listBSize_append] at hO12
      simp only [List.cons_append, listOr, List.length_cons, listBSize_cons, BForm.bSize] at ih h1 ⊢
      have hmono : 1500 * (Δ₁.length + 1) * (listBSize Δ₁ + listBSize Δ₂ + 1) ≤
          1500 * (Δ₁.length + 1) * (φ.bSize + listBSize Δ₁ + listBSize Δ₂ + 1) :=
        Nat.mul_le_mul_left _ (by omega)
      have hmul : 1500 * (Δ₁.length + 1 + 1) * (φ.bSize + listBSize Δ₁ + listBSize Δ₂ + 1) =
          1500 * (Δ₁.length + 1) * (φ.bSize + listBSize Δ₁ + listBSize Δ₂ + 1) +
            1500 * (φ.bSize + listBSize Δ₁ + listBSize Δ₂ + 1) := by
        rw [Nat.mul_add 1500, Nat.mul_one, Nat.add_mul]
      have := φ.bSize_pos; omega

private def tfListAndExch (φ ψ : BForm) (Γ₂ : List BForm) : (Γ₁ : List BForm) →
    TreeFregeProof (.imp (listAnd (Γ₁ ++ ψ :: φ :: Γ₂)) (listAnd (Γ₁ ++ φ :: ψ :: Γ₂)))
  | [] =>
      tfSyl (tfAndAssocR ψ φ (listAnd Γ₂))
        (tfSyl (tfAndMono (tfAndComm ψ φ) (tfId (listAnd Γ₂))) (tfAndAssocL φ ψ (listAnd Γ₂)))
  | χ :: Γ₁ => tfAndMono (tfId χ) (tfListAndExch φ ψ Γ₂ Γ₁)

private theorem tfListAndExch_size (φ ψ : BForm) (Γ₂ Γ₁ : List BForm) :
    (tfListAndExch φ ψ Γ₂ Γ₁).treeSize ≤
      3000 * (Γ₁.length + 1) * (listBSize Γ₁ + φ.bSize + ψ.bSize + listBSize Γ₂ + 1) := by
  induction Γ₁ with
  | nil =>
      dsimp only [tfListAndExch, List.length_nil]; rw [listBSize_nil]
      refine Nat.le_trans (tfSyl_size _ _) ?_
      have h1 := tfAndAssocR_size ψ φ (listAnd Γ₂)
      have h2 := tfSyl_size (tfAndMono (tfAndComm ψ φ) (tfId (listAnd Γ₂))) (tfAndAssocL φ ψ (listAnd Γ₂))
      have h3 := tfAndMono_size (tfAndComm ψ φ) (tfId (listAnd Γ₂))
      have h4 := tfAndComm_size ψ φ; have h5 := tfId_size (listAnd Γ₂)
      have h6 := tfAndAssocL_size φ ψ (listAnd Γ₂); have hG := listAnd_bSize_le Γ₂
      simp only [List.nil_append, listAnd, BForm.bSize] at h1 h2 h3 h4 h5 h6 ⊢; omega
  | cons χ Γ₁ ih =>
      dsimp only [tfListAndExch]; refine Nat.le_trans (tfAndMono_size _ _) ?_
      have h1 := tfId_size χ
      have hA1 := listAnd_bSize_le (Γ₁ ++ ψ :: φ :: Γ₂); rw [listBSize_append] at hA1
      have hA2 := listAnd_bSize_le (Γ₁ ++ φ :: ψ :: Γ₂); rw [listBSize_append] at hA2
      simp only [List.cons_append, List.append_eq, listAnd, List.length_cons, listBSize_cons,
        BForm.bSize] at ih h1 hA1 hA2 ⊢
      have hmono : 3000 * (Γ₁.length + 1) * (listBSize Γ₁ + φ.bSize + ψ.bSize + listBSize Γ₂ + 1) ≤
          3000 * (Γ₁.length + 1) * (χ.bSize + listBSize Γ₁ + φ.bSize + ψ.bSize + listBSize Γ₂ + 1) :=
        Nat.mul_le_mul_left _ (by omega)
      have hmul : 3000 * (Γ₁.length + 1 + 1) *
            (χ.bSize + listBSize Γ₁ + φ.bSize + ψ.bSize + listBSize Γ₂ + 1) =
          3000 * (Γ₁.length + 1) * (χ.bSize + listBSize Γ₁ + φ.bSize + ψ.bSize + listBSize Γ₂ + 1) +
            3000 * (χ.bSize + listBSize Γ₁ + φ.bSize + ψ.bSize + listBSize Γ₂ + 1) := by
        rw [Nat.mul_add 3000, Nat.mul_one, Nat.add_mul]
      have := χ.bSize_pos; omega

private def tfListOrExch (φ ψ : BForm) (Δ₂ : List BForm) : (Δ₁ : List BForm) →
    TreeFregeProof (.imp (listOr (Δ₁ ++ φ :: ψ :: Δ₂)) (listOr (Δ₁ ++ ψ :: φ :: Δ₂)))
  | [] =>
      tfSyl (tfOrAssocR φ ψ (listOr Δ₂))
        (tfSyl (tfOrMono (tfOrComm φ ψ) (tfId (listOr Δ₂))) (tfOrAssocL ψ φ (listOr Δ₂)))
  | χ :: Δ₁ => tfOrMono (tfId χ) (tfListOrExch φ ψ Δ₂ Δ₁)

private theorem tfListOrExch_size (φ ψ : BForm) (Δ₂ Δ₁ : List BForm) :
    (tfListOrExch φ ψ Δ₂ Δ₁).treeSize ≤
      3000 * (Δ₁.length + 1) * (listBSize Δ₁ + φ.bSize + ψ.bSize + listBSize Δ₂ + 1) := by
  induction Δ₁ with
  | nil =>
      dsimp only [tfListOrExch, List.length_nil]; rw [listBSize_nil]
      refine Nat.le_trans (tfSyl_size _ _) ?_
      have h1 := tfOrAssocR_size φ ψ (listOr Δ₂)
      have h2 := tfSyl_size (tfOrMono (tfOrComm φ ψ) (tfId (listOr Δ₂))) (tfOrAssocL ψ φ (listOr Δ₂))
      have h3 := tfOrMono_size (tfOrComm φ ψ) (tfId (listOr Δ₂))
      have h4 := tfOrComm_size φ ψ; have h5 := tfId_size (listOr Δ₂)
      have h6 := tfOrAssocL_size ψ φ (listOr Δ₂); have hD := listOr_bSize_le Δ₂
      simp only [List.nil_append, listOr, BForm.bSize] at h1 h2 h3 h4 h5 h6 ⊢; omega
  | cons χ Δ₁ ih =>
      dsimp only [tfListOrExch]; refine Nat.le_trans (tfOrMono_size _ _) ?_
      have h1 := tfId_size χ
      have hO1 := listOr_bSize_le (Δ₁ ++ φ :: ψ :: Δ₂); rw [listBSize_append] at hO1
      have hO2 := listOr_bSize_le (Δ₁ ++ ψ :: φ :: Δ₂); rw [listBSize_append] at hO2
      simp only [List.cons_append, List.append_eq, listOr, List.length_cons, listBSize_cons,
        BForm.bSize] at ih h1 hO1 hO2 ⊢
      have hmono : 3000 * (Δ₁.length + 1) * (listBSize Δ₁ + φ.bSize + ψ.bSize + listBSize Δ₂ + 1) ≤
          3000 * (Δ₁.length + 1) * (χ.bSize + listBSize Δ₁ + φ.bSize + ψ.bSize + listBSize Δ₂ + 1) :=
        Nat.mul_le_mul_left _ (by omega)
      have hmul : 3000 * (Δ₁.length + 1 + 1) *
            (χ.bSize + listBSize Δ₁ + φ.bSize + ψ.bSize + listBSize Δ₂ + 1) =
          3000 * (Δ₁.length + 1) * (χ.bSize + listBSize Δ₁ + φ.bSize + ψ.bSize + listBSize Δ₂ + 1) +
            3000 * (χ.bSize + listBSize Δ₁ + φ.bSize + ψ.bSize + listBSize Δ₂ + 1) := by
        rw [Nat.mul_add 3000, Nat.mul_one, Nat.add_mul]
      have := χ.bSize_pos; omega

private def tfOrToImp (A B : BForm) : TreeFregeProof (.imp (.or A B) (.imp (.neg A) B)) :=
  tfOrE (tfFlip (tfNegExFalso A B)) (.ax (.axK B (.neg A)))

private theorem tfOrToImp_size (A B : BForm) :
    (tfOrToImp A B).treeSize ≤ 800 * (A.bSize + B.bSize) + 1200 := by
  dsimp only [tfOrToImp]
  have h0 := tfOrE_size (tfFlip (tfNegExFalso A B)) (.ax (.axK B (.neg A)))
  have h1 := tfFlip_size (tfNegExFalso A B); have h2 := tfNegExFalso_size A B
  simp only [TreeFregeProof.treeSize, FregeAxiom.formula, BForm.bSize] at h0 h1 h2; omega

private def tfNegImpOr (A B : BForm) : TreeFregeProof (.imp (.imp A B) (.or (.neg A) B)) :=
  let hPos : TreeFregeProof (.imp A (.imp (.imp A B) (.or (.neg A) B))) :=
    tfCurry (tfSyl (tfUncurry (tfFlip (tfId (.imp A B)))) (.ax (.axOrIR (.neg A) B)))
  let hNeg : TreeFregeProof (.imp (.neg A) (.imp (.imp A B) (.or (.neg A) B))) :=
    tfSyl (.ax (.axOrIL (.neg A) B)) (.ax (.axK (.or (.neg A) B) (.imp A B)))
  tfCaseSplit hPos hNeg

private theorem tfNegImpOr_size (A B : BForm) :
    (tfNegImpOr A B).treeSize ≤ 6000 * (A.bSize + B.bSize) + 9000 := by
  dsimp only [tfNegImpOr]
  refine Nat.le_trans (tfCaseSplit_size _ _) ?_
  have h1 : (tfCurry (tfSyl (tfUncurry (tfFlip (tfId (.imp A B))))
      (.ax (.axOrIR (.neg A) B)))).treeSize ≤ 1500 * (A.bSize + B.bSize) + 2500 := by
    refine Nat.le_trans (tfCurry_size _) ?_
    have a := tfSyl_size (tfUncurry (tfFlip (tfId (.imp A B)))) (.ax (.axOrIR (.neg A) B))
    have b := tfUncurry_size (tfFlip (tfId (.imp A B)))
    have c := tfFlip_size (tfId (.imp A B)); have d := tfId_size (.imp A B)
    simp only [TreeFregeProof.treeSize, FregeAxiom.formula, BForm.bSize] at a b c d ⊢; omega
  have h2 : (tfSyl (.ax (.axOrIL (.neg A) B))
      (.ax (.axK (.or (.neg A) B) (.imp A B)))).treeSize ≤ 100 * (A.bSize + B.bSize) + 150 := by
    refine Nat.le_trans (tfSyl_size _ _) ?_
    simp only [TreeFregeProof.treeSize, FregeAxiom.formula, BForm.bSize]; omega
  simp only [BForm.bSize]; omega

private def tfImpOrDist (A B D : BForm) :
    TreeFregeProof (.imp (.imp A (.or B D)) (.or (.imp A B) D)) :=
  let hD : TreeFregeProof (.imp D (.imp (.imp A (.or B D)) (.or (.imp A B) D))) :=
    tfSyl (.ax (.axOrIR (.imp A B) D)) (.ax (.axK (.or (.imp A B) D) (.imp A (.or B D))))
  let hStep : TreeFregeProof (.imp (.neg D) (.imp (.or B D) B)) :=
    tfFlip (tfSyl (tfOrComm B D) (tfOrToImp D B))
  let hLift : TreeFregeProof (.imp (.imp (.or B D) B) (.imp (.imp A (.or B D)) (.imp A B))) :=
    tfSyl (.ax (.axK (.imp (.or B D) B) A)) (.ax (.axS A (.or B D) B))
  let hND : TreeFregeProof (.imp (.neg D) (.imp (.imp A (.or B D)) (.or (.imp A B) D))) :=
    tfCurry (tfSyl (tfUncurry (tfSyl hStep hLift)) (.ax (.axOrIL (.imp A B) D)))
  tfCaseSplit hD hND

private theorem tfImpOrDist_size (A B D : BForm) :
    (tfImpOrDist A B D).treeSize ≤ 9000 * (A.bSize + B.bSize + D.bSize) + 15000 := by
  dsimp only [tfImpOrDist]
  refine Nat.le_trans (tfCaseSplit_size _ _) ?_
  have h1 : (tfSyl (.ax (.axOrIR (.imp A B) D))
      (.ax (.axK (.or (.imp A B) D) (.imp A (.or B D))))).treeSize ≤
      100 * (A.bSize + B.bSize + D.bSize) + 150 := by
    refine Nat.le_trans (tfSyl_size _ _) ?_
    simp only [TreeFregeProof.treeSize, FregeAxiom.formula, BForm.bSize]; omega
  have hStep : (tfFlip (tfSyl (tfOrComm B D) (tfOrToImp D B))).treeSize ≤
      1600 * (B.bSize + D.bSize) + 2500 := by
    refine Nat.le_trans (tfFlip_size _) ?_
    have a := tfSyl_size (tfOrComm B D) (tfOrToImp D B)
    have b := tfOrComm_size B D; have c := tfOrToImp_size D B
    simp only [BForm.bSize] at a b c ⊢; omega
  have hLift : (tfSyl (.ax (.axK (.imp (.or B D) B) A)) (.ax (.axS A (.or B D) B))).treeSize ≤
      100 * (A.bSize + B.bSize + D.bSize) + 150 := by
    refine Nat.le_trans (tfSyl_size _ _) ?_
    simp only [TreeFregeProof.treeSize, FregeAxiom.formula, BForm.bSize]; omega
  have hND : (tfCurry (tfSyl (tfUncurry (tfSyl (tfFlip (tfSyl (tfOrComm B D) (tfOrToImp D B)))
      (tfSyl (.ax (.axK (.imp (.or B D) B) A)) (.ax (.axS A (.or B D) B)))))
      (.ax (.axOrIL (.imp A B) D)))).treeSize ≤ 2500 * (A.bSize + B.bSize + D.bSize) + 4500 := by
    refine Nat.le_trans (tfCurry_size _) ?_
    have a := tfSyl_size (tfUncurry (tfSyl (tfFlip (tfSyl (tfOrComm B D) (tfOrToImp D B)))
      (tfSyl (.ax (.axK (.imp (.or B D) B) A)) (.ax (.axS A (.or B D) B))))) (.ax (.axOrIL (.imp A B) D))
    have b := tfUncurry_size (tfSyl (tfFlip (tfSyl (tfOrComm B D) (tfOrToImp D B)))
      (tfSyl (.ax (.axK (.imp (.or B D) B) A)) (.ax (.axS A (.or B D) B))))
    have c := tfSyl_size (tfFlip (tfSyl (tfOrComm B D) (tfOrToImp D B)))
      (tfSyl (.ax (.axK (.imp (.or B D) B) A)) (.ax (.axS A (.or B D) B)))
    simp only [TreeFregeProof.treeSize, FregeAxiom.formula, BForm.bSize] at a b c ⊢; omega
  simp only [BForm.bSize]; omega

private def tfAndRCombine (A B D₁ D₂ : BForm) :
    TreeFregeProof (.imp (.and (.or A D₁) (.or B D₂)) (.or (.and A B) (.or D₁ D₂))) :=
  let R := BForm.or (.and A B) (.or D₁ D₂)
  let hAB : TreeFregeProof (.imp A (.imp B R)) :=
    tfCurry (tfSyl (tfUncurry (.ax (.axAndI A B))) (.ax (.axOrIL (.and A B) (.or D₁ D₂))))
  let hAD2 : TreeFregeProof (.imp A (.imp D₂ R)) :=
    tfWeaken A (tfSyl (.ax (.axOrIR D₁ D₂)) (.ax (.axOrIR (.and A B) (.or D₁ D₂))))
  let hA : TreeFregeProof (.imp A (.imp (.or B D₂) R)) :=
    tfFlip (tfOrE (tfFlip hAB) (tfFlip hAD2))
  let hD1 : TreeFregeProof (.imp D₁ (.imp (.or B D₂) R)) :=
    tfSyl (tfSyl (.ax (.axOrIL D₁ D₂)) (.ax (.axOrIR (.and A B) (.or D₁ D₂))))
      (.ax (.axK R (.or B D₂)))
  tfUncurry (tfOrE hA hD1)

private theorem tfAndRCombine_size (A B D₁ D₂ : BForm) :
    (tfAndRCombine A B D₁ D₂).treeSize ≤ 4000 * (A.bSize + B.bSize + D₁.bSize + D₂.bSize) + 8000 := by
  dsimp only [tfAndRCombine]
  refine Nat.le_trans (tfUncurry_size _) ?_
  have h1 := tfOrE_size (tfFlip (tfOrE
    (tfFlip (tfCurry (tfSyl (tfUncurry (.ax (.axAndI A B))) (.ax (.axOrIL (.and A B) (.or D₁ D₂))))))
    (tfFlip (tfWeaken A (tfSyl (.ax (.axOrIR D₁ D₂)) (.ax (.axOrIR (.and A B) (.or D₁ D₂))))))))
    (tfSyl (tfSyl (.ax (.axOrIL D₁ D₂)) (.ax (.axOrIR (.and A B) (.or D₁ D₂))))
      (.ax (.axK (.or (.and A B) (.or D₁ D₂)) (.or B D₂))))
  have hAB : (tfCurry (tfSyl (tfUncurry (.ax (.axAndI A B)))
      (.ax (.axOrIL (.and A B) (.or D₁ D₂))))).treeSize ≤
      400 * (A.bSize + B.bSize + D₁.bSize + D₂.bSize) + 600 := by
    refine Nat.le_trans (tfCurry_size _) ?_
    have a := tfSyl_size (tfUncurry (.ax (.axAndI A B))) (.ax (.axOrIL (.and A B) (.or D₁ D₂)))
    have b := tfUncurry_size (.ax (.axAndI A B))
    simp only [TreeFregeProof.treeSize, FregeAxiom.formula, BForm.bSize] at a b ⊢; omega
  have hAD2 : (tfWeaken A (tfSyl (.ax (.axOrIR D₁ D₂))
      (.ax (.axOrIR (.and A B) (.or D₁ D₂))))).treeSize ≤
      300 * (A.bSize + B.bSize + D₁.bSize + D₂.bSize) + 500 := by
    refine Nat.le_trans (tfWeaken_size _ _) ?_
    have a := tfSyl_size (.ax (.axOrIR D₁ D₂)) (.ax (.axOrIR (.and A B) (.or D₁ D₂)))
    simp only [TreeFregeProof.treeSize, FregeAxiom.formula, BForm.bSize] at a ⊢; omega
  have hA : (tfFlip (tfOrE
      (tfFlip (tfCurry (tfSyl (tfUncurry (.ax (.axAndI A B))) (.ax (.axOrIL (.and A B) (.or D₁ D₂))))))
      (tfFlip (tfWeaken A (tfSyl (.ax (.axOrIR D₁ D₂)) (.ax (.axOrIR (.and A B) (.or D₁ D₂)))))))).treeSize ≤
      3000 * (A.bSize + B.bSize + D₁.bSize + D₂.bSize) + 6000 := by
    refine Nat.le_trans (tfFlip_size _) ?_
    have a := tfOrE_size
      (tfFlip (tfCurry (tfSyl (tfUncurry (.ax (.axAndI A B))) (.ax (.axOrIL (.and A B) (.or D₁ D₂))))))
      (tfFlip (tfWeaken A (tfSyl (.ax (.axOrIR D₁ D₂)) (.ax (.axOrIR (.and A B) (.or D₁ D₂))))))
    have b := tfFlip_size (tfCurry (tfSyl (tfUncurry (.ax (.axAndI A B))) (.ax (.axOrIL (.and A B) (.or D₁ D₂)))))
    have c := tfFlip_size (tfWeaken A (tfSyl (.ax (.axOrIR D₁ D₂)) (.ax (.axOrIR (.and A B) (.or D₁ D₂)))))
    simp only [BForm.bSize] at a b c ⊢; omega
  have hD1 : (tfSyl (tfSyl (.ax (.axOrIL D₁ D₂)) (.ax (.axOrIR (.and A B) (.or D₁ D₂))))
      (.ax (.axK (.or (.and A B) (.or D₁ D₂)) (.or B D₂)))).treeSize ≤
      400 * (A.bSize + B.bSize + D₁.bSize + D₂.bSize) + 600 := by
    refine Nat.le_trans (tfSyl_size _ _) ?_
    have a := tfSyl_size (.ax (.axOrIL D₁ D₂)) (.ax (.axOrIR (.and A B) (.or D₁ D₂)))
    simp only [TreeFregeProof.treeSize, FregeAxiom.formula, BForm.bSize] at a ⊢; omega
  simp only [BForm.bSize] at h1 ⊢; omega

/-- Constructive compiler from any `PKDeriv allowCut Γ Δ` to a tree-like Frege proof of `seqForm Γ Δ`. -/
def pkToTreeFregeSeq {allowCut : Bool} :
    {Γ Δ : List BForm} → PKDeriv allowCut Γ Δ → TreeFregeProof (seqForm Γ Δ)
  | _, _, .ax φ => tfSyl (.ax (.axAndEL φ .top)) (.ax (.axOrIL φ .bot))
  | _, _, .botL => .ax (.axAndEL .bot .top)
  | _, _, .topR => .ax (.axOrIL .top .bot)
  | _, _, .weakL φ (Γ := G) d => tfSyl (.ax (.axAndER φ (listAnd G))) (pkToTreeFregeSeq d)
  | _, _, .weakR φ (Δ := D) d => tfSyl (pkToTreeFregeSeq d) (.ax (.axOrIR φ (listOr D)))
  | _, _, .contrL φ (Γ := G) d =>
      tfSyl (tfAndI_under (.ax (.axAndEL φ (listAnd G))) (tfId (.and φ (listAnd G))))
        (pkToTreeFregeSeq d)
  | _, _, .contrR φ (Δ := D) d =>
      tfSyl (pkToTreeFregeSeq d)
        (tfSyl (tfOrAssocR φ φ (listOr D)) (tfOrMono (tfOrE (tfId φ) (tfId φ)) (tfId (listOr D))))
  | _, _, .exchL (Γ₁ := G1) (Γ₂ := G2) φ ψ d =>
      tfSyl (tfListAndExch φ ψ G2 G1) (pkToTreeFregeSeq d)
  | _, _, .exchR (Δ₁ := D1) (Δ₂ := D2) φ ψ d =>
      tfSyl (pkToTreeFregeSeq d) (tfListOrExch φ ψ D2 D1)
  | _, _, .negL (φ := φ) (Δ := D) d =>
      tfUncurry (tfFlip (tfSyl (pkToTreeFregeSeq d) (tfOrToImp φ (listOr D))))
  | _, _, .negR (φ := φ) (Δ := D) d =>
      tfSyl (tfFlip (tfCurry (pkToTreeFregeSeq d))) (tfNegImpOr φ (listOr D))
  | _, _, .andL1 (φ := φ) (ψ := ψ) (Γ := G) d =>
      tfSyl (tfAndMono (.ax (.axAndEL φ ψ)) (tfId (listAnd G))) (pkToTreeFregeSeq d)
  | _, _, .andL2 (φ := φ) (ψ := ψ) (Γ := G) d =>
      tfSyl (tfAndMono (.ax (.axAndER φ ψ)) (tfId (listAnd G))) (pkToTreeFregeSeq d)
  | _, _, .andR (φ := φ) (ψ := ψ) (Γ₁ := G1) (Γ₂ := G2) (Δ₁ := D1) (Δ₂ := D2) d₁ d₂ =>
      let h1 := tfSyl (.ax (.axAndEL (listAnd G1) (listAnd G2))) (pkToTreeFregeSeq d₁)
      let h2 := tfSyl (.ax (.axAndER (listAnd G1) (listAnd G2))) (pkToTreeFregeSeq d₂)
      tfSyl (tfListAndSplit G1 G2)
        (tfSyl (tfSyl (tfAndI_under h1 h2) (tfAndRCombine φ ψ (listOr D1) (listOr D2)))
          (tfOrMono (tfId (.and φ ψ)) (tfListOrMerge D1 D2)))
  | _, _, .orL (φ := φ) (ψ := ψ) (Γ₁ := G1) (Γ₂ := G2) (Δ₁ := D1) (Δ₂ := D2) d₁ d₂ =>
      let G := BForm.and (listAnd G1) (listAnd G2)
      let D := BForm.or (listOr D1) (listOr D2)
      let h1 : TreeFregeProof (.imp φ (.imp G D)) :=
        tfFlip (tfSyl (.ax (.axAndEL (listAnd G1) (listAnd G2)))
          (tfFlip (tfCurry (tfSyl (pkToTreeFregeSeq d₁) (.ax (.axOrIL (listOr D1) (listOr D2)))))))
      let h2 : TreeFregeProof (.imp ψ (.imp G D)) :=
        tfFlip (tfSyl (.ax (.axAndER (listAnd G1) (listAnd G2)))
          (tfFlip (tfCurry (tfSyl (pkToTreeFregeSeq d₂) (.ax (.axOrIR (listOr D1) (listOr D2)))))))
      tfSyl (tfAndMono (tfId (.or φ ψ)) (tfListAndSplit G1 G2))
        (tfSyl (tfUncurry (tfOrE h1 h2)) (tfListOrMerge D1 D2))
  | _, _, .orR1 (φ := φ) (ψ := ψ) (Δ := D) d =>
      tfSyl (pkToTreeFregeSeq d) (tfOrMono (.ax (.axOrIL φ ψ)) (tfId (listOr D)))
  | _, _, .orR2 (φ := φ) (ψ := ψ) (Δ := D) d =>
      tfSyl (pkToTreeFregeSeq d) (tfOrMono (.ax (.axOrIR φ ψ)) (tfId (listOr D)))
  | _, _, .impL (φ := φ) (ψ := ψ) (Γ₁ := G1) (Γ₂ := G2) (Δ₁ := D1) (Δ₂ := D2) d₁ d₂ =>
      let K := BForm.and (.imp φ ψ) (.and (listAnd G1) (listAnd G2))
      let D := BForm.or (listOr D1) (listOr D2)
      let h1 : TreeFregeProof (.imp K (.or φ (listOr D1))) :=
        tfSyl (tfSyl (.ax (.axAndER (.imp φ ψ) (.and (listAnd G1) (listAnd G2))))
          (.ax (.axAndEL (listAnd G1) (listAnd G2)))) (pkToTreeFregeSeq d₁)
      let hG2 : TreeFregeProof (.imp K (listAnd G2)) :=
        tfSyl (.ax (.axAndER (.imp φ ψ) (.and (listAnd G1) (listAnd G2))))
          (.ax (.axAndER (listAnd G1) (listAnd G2)))
      let hφ : TreeFregeProof (.imp φ (.imp K D)) :=
        tfCurry (tfSyl (tfAndI_under
            (tfMP_under (tfSyl (.ax (.axAndER φ K))
              (.ax (.axAndEL (.imp φ ψ) (.and (listAnd G1) (listAnd G2)))))
              (.ax (.axAndEL φ K)))
            (tfSyl (.ax (.axAndER φ K)) hG2))
          (tfSyl (pkToTreeFregeSeq d₂) (.ax (.axOrIR (listOr D1) (listOr D2)))))
      let hD1 : TreeFregeProof (.imp (listOr D1) (.imp K D)) :=
        tfSyl (.ax (.axOrIL (listOr D1) (listOr D2))) (.ax (.axK D K))
      tfSyl (tfAndMono (tfId (.imp φ ψ)) (tfListAndSplit G1 G2))
        (tfSyl (tfMP_under (tfSyl h1 (tfOrE hφ hD1)) (tfId K)) (tfListOrMerge D1 D2))
  | _, _, .impR (φ := φ) (ψ := ψ) (Δ := D) d =>
      tfSyl (tfFlip (tfCurry (pkToTreeFregeSeq d))) (tfImpOrDist φ ψ (listOr D))
  | _, _, .cut (φ := φ) (Γ₁ := G1) (Γ₂ := G2) (Δ₁ := D1) (Δ₂ := D2) _ d₁ d₂ =>
      let G := BForm.and (listAnd G1) (listAnd G2)
      let D := BForm.or (listOr D1) (listOr D2)
      let h1 : TreeFregeProof (.imp G (.or φ (listOr D1))) :=
        tfSyl (.ax (.axAndEL (listAnd G1) (listAnd G2))) (pkToTreeFregeSeq d₁)
      let hφ : TreeFregeProof (.imp φ (.imp G D)) :=
        tfFlip (tfSyl (.ax (.axAndER (listAnd G1) (listAnd G2)))
          (tfFlip (tfCurry (tfSyl (pkToTreeFregeSeq d₂) (.ax (.axOrIR (listOr D1) (listOr D2)))))))
      let hD1 : TreeFregeProof (.imp (listOr D1) (.imp G D)) :=
        tfSyl (.ax (.axOrIL (listOr D1) (listOr D2))) (.ax (.axK D G))
      tfSyl (tfListAndSplit G1 G2)
        (tfSyl (tfMP_under (tfSyl h1 (tfOrE hφ hD1)) (tfId G)) (tfListOrMerge D1 D2))

/-- Explicit quadratic constant for compiling `PK` derivations into `TreeFregeProof` / `DAGFregeProof`. -/
def pkToTreeFregeConst : Nat := 60000

private theorem le_sq_self {n : Nat} (h : 1 ≤ n) : n ≤ n ^ 2 := by
  rw [Nat.pow_two]; exact Nat.le_mul_of_pos_right _ h

private theorem mul_prod_le_sq {K a b s : Nat} (ha : a ≤ s) (hb : b ≤ s) :
    K * a * b ≤ K * s ^ 2 := by
  rw [Nat.mul_assoc, Nat.pow_two]; exact Nat.mul_le_mul_left K (Nat.mul_le_mul ha hb)

private theorem quad_unary_step {C s d t : Nat} (ht : t ≤ C * d ^ 2 + C * s ^ 2 + 2 * C * s * d) :
    t ≤ C * (s + d) ^ 2 := by
  have heq : (s + d) ^ 2 = s ^ 2 + d ^ 2 + 2 * s * d := by
    rw [Nat.pow_two, Nat.add_mul, Nat.mul_add, Nat.mul_add, ← Nat.pow_two, ← Nat.pow_two]
    have : s * d + d * s = 2 * s * d := by rw [Nat.mul_comm d s, Nat.two_mul, Nat.add_mul]
    omega
  have hm : C * (2 * s * d) = 2 * C * s * d := by
    rw [← Nat.mul_assoc C (2 * s) d, Nat.mul_left_comm C 2 s, ← Nat.mul_assoc 2 C s]
  rw [heq, Nat.mul_add, Nat.mul_add, hm]; omega

private theorem quad_unary_lin {C s d t : Nat} (hs : 1 ≤ s) (ht : t ≤ C * d ^ 2 + C * s) :
    t ≤ C * (s + d) ^ 2 :=
  quad_unary_step (Nat.le_trans ht (by have := Nat.mul_le_mul_left C (le_sq_self hs); omega))

private theorem quad_binary_step {C s d₁ d₂ t : Nat}
    (ht : t ≤ C * d₁ ^ 2 + C * d₂ ^ 2 + C * s ^ 2 + 2 * C * s * d₁ + 2 * C * s * d₂) :
    t ≤ C * (s + d₁ + d₂) ^ 2 := by
  have heq : (s + d₁ + d₂) ^ 2 =
      s ^ 2 + d₁ ^ 2 + d₂ ^ 2 + 2 * s * d₁ + 2 * s * d₂ + 2 * d₁ * d₂ := by
    rw [Nat.pow_two, Nat.add_mul, Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add,
      Nat.mul_add, Nat.mul_add, ← Nat.pow_two, ← Nat.pow_two, ← Nat.pow_two]
    have h1 : s * d₁ + d₁ * s = 2 * s * d₁ := by rw [Nat.mul_comm d₁ s, Nat.two_mul, Nat.add_mul]
    have h2 : s * d₂ + d₂ * s = 2 * s * d₂ := by rw [Nat.mul_comm d₂ s, Nat.two_mul, Nat.add_mul]
    have h3 : d₁ * d₂ + d₂ * d₁ = 2 * d₁ * d₂ := by rw [Nat.mul_comm d₂ d₁, Nat.two_mul, Nat.add_mul]
    omega
  have m1 : C * (2 * s * d₁) = 2 * C * s * d₁ := by
    rw [← Nat.mul_assoc C (2 * s) d₁, Nat.mul_left_comm C 2 s, ← Nat.mul_assoc 2 C s]
  have m2 : C * (2 * s * d₂) = 2 * C * s * d₂ := by
    rw [← Nat.mul_assoc C (2 * s) d₂, Nat.mul_left_comm C 2 s, ← Nat.mul_assoc 2 C s]
  rw [heq]; simp only [Nat.mul_add]; rw [m1, m2]; omega

/-- **Quadratic Size Bound for `PK → TreeFrege` (`pkToTreeFregeSeq_treeSize_le`):**
every `PKDeriv allowCut Γ Δ` compiles into `TreeFregeProof (seqForm Γ Δ)` of size
`≤ pkToTreeFregeConst * d.proofSize ^ 2`. -/
theorem pkToTreeFregeSeq_treeSize_le {allowCut : Bool} {Γ Δ : List BForm}
    (d : PKDeriv allowCut Γ Δ) :
    (pkToTreeFregeSeq d).treeSize ≤ pkToTreeFregeConst * d.proofSize ^ 2 := by
  induction d with
  | ax φ =>
      dsimp only [pkToTreeFregeSeq, PKDeriv.proofSize, seqSize, pkToTreeFregeConst]
      refine Nat.le_trans (tfSyl_size _ _) ?_
      simp only [TreeFregeProof.treeSize, FregeAxiom.formula, listAnd, listOr, BForm.bSize,
        listBSize_cons, listBSize_nil]
      have hsq := le_sq_self (n := φ.bSize + 0 + (φ.bSize + 0) + 1) (by omega); omega
  | botL | topR =>
      dsimp only [pkToTreeFregeSeq, PKDeriv.proofSize, seqSize, listBSize, pkToTreeFregeConst,
        TreeFregeProof.treeSize, FregeAxiom.formula, BForm.bSize]; decide
  | @weakL φ G D d ih | @weakR φ G D d ih =>
      dsimp only [pkToTreeFregeSeq, PKDeriv.proofSize]
      refine Nat.le_trans (tfSyl_size _ _) (quad_unary_lin (by dsimp [seqSize]; omega) ?_)
      have hG := listAnd_bSize_le G; have hD := listOr_bSize_le D
      simp only [seqForm, listAnd, listOr, TreeFregeProof.treeSize, FregeAxiom.formula,
        BForm.bSize, seqSize, listBSize_cons, pkToTreeFregeConst] at ih ⊢; omega
  | @contrL φ G D d ih =>
      dsimp only [pkToTreeFregeSeq, PKDeriv.proofSize]
      refine Nat.le_trans (tfSyl_size _ _) (quad_unary_lin (by dsimp [seqSize]; omega) ?_)
      have h1 := tfAndI_under_size (.ax (.axAndEL φ (listAnd G))) (tfId (.and φ (listAnd G)))
      have h2 := tfId_size (.and φ (listAnd G)); have hG := listAnd_bSize_le G; have hD := listOr_bSize_le D
      simp only [seqForm, listAnd, listOr, TreeFregeProof.treeSize, FregeAxiom.formula,
        BForm.bSize, seqSize, listBSize_cons, pkToTreeFregeConst] at h1 h2 ih ⊢; omega
  | @contrR φ G D d ih =>
      dsimp only [pkToTreeFregeSeq, PKDeriv.proofSize]
      refine Nat.le_trans (tfSyl_size _ _) (quad_unary_lin (by dsimp [seqSize]; omega) ?_)
      have h1 := tfSyl_size (tfOrAssocR φ φ (listOr D))
        (tfOrMono (tfOrE (tfId φ) (tfId φ)) (tfId (listOr D)))
      have h2 := tfOrAssocR_size φ φ (listOr D)
      have h3 := tfOrMono_size (tfOrE (tfId φ) (tfId φ)) (tfId (listOr D))
      have h4 := tfOrE_size (tfId φ) (tfId φ); have h5 := tfId_size φ; have h6 := tfId_size (listOr D)
      have hG := listAnd_bSize_le G; have hD := listOr_bSize_le D
      simp only [seqForm, listAnd, listOr, BForm.bSize, seqSize, listBSize_cons,
        pkToTreeFregeConst] at h1 h2 h3 h4 h5 h6 ih ⊢; omega
  | @exchL G1 G2 D φ ψ d ih =>
      dsimp only [pkToTreeFregeSeq, PKDeriv.proofSize]
      set s := seqSize (G1 ++ ψ :: φ :: G2) D
      refine Nat.le_trans (tfSyl_size _ _) (quad_unary_step ?_)
      have h1 := tfListAndExch_size φ ψ G2 G1
      have hA1 := listAnd_bSize_le (G1 ++ ψ :: φ :: G2); rw [listBSize_append] at hA1
      have hA2 := listAnd_bSize_le (G1 ++ φ :: ψ :: G2); rw [listBSize_append] at hA2
      have hD := listOr_bSize_le D; have hL1 := list_length_le_listBSize G1
      have hseq : s = listBSize G1 + ψ.bSize + φ.bSize + listBSize G2 + listBSize D + 1 := by
        dsimp only [s, seqSize]; rw [listBSize_append, listBSize_cons, listBSize_cons]; omega
      simp only [listBSize_cons] at hA1 hA2
      have hsq := le_sq_self (n := s) (by omega)
      have hmul := mul_prod_le_sq (K := 3000) (s := s)
        (a := G1.length + 1) (b := listBSize G1 + φ.bSize + ψ.bSize + listBSize G2 + 1) (by omega) (by omega)
      dsimp only [seqForm, pkToTreeFregeConst] at ih ⊢; omega
  | @exchR G D1 D2 φ ψ d ih =>
      dsimp only [pkToTreeFregeSeq, PKDeriv.proofSize]
      set s := seqSize G (D1 ++ ψ :: φ :: D2)
      refine Nat.le_trans (tfSyl_size _ _) (quad_unary_step ?_)
      have h1 := tfListOrExch_size φ ψ D2 D1
      have hO1 := listOr_bSize_le (D1 ++ φ :: ψ :: D2); rw [listBSize_append] at hO1
      have hO2 := listOr_bSize_le (D1 ++ ψ :: φ :: D2); rw [listBSize_append] at hO2
      have hG := listAnd_bSize_le G; have hL1 := list_length_le_listBSize D1
      have hseq : s = listBSize G + listBSize D1 + ψ.bSize + φ.bSize + listBSize D2 + 1 := by
        dsimp only [s, seqSize]; rw [listBSize_append, listBSize_cons, listBSize_cons]; omega
      simp only [listBSize_cons] at hO1 hO2
      have hsq := le_sq_self (n := s) (by omega)
      have hmul := mul_prod_le_sq (K := 3000) (s := s)
        (a := D1.length + 1) (b := listBSize D1 + φ.bSize + ψ.bSize + listBSize D2 + 1) (by omega) (by omega)
      dsimp only [seqForm, pkToTreeFregeConst] at ih ⊢; omega
  | @negL φ G D d ih =>
      dsimp only [pkToTreeFregeSeq, PKDeriv.proofSize]
      refine Nat.le_trans (tfUncurry_size _) (quad_unary_lin (by dsimp [seqSize]; omega) ?_)
      have h1 := tfFlip_size (tfSyl (pkToTreeFregeSeq d) (tfOrToImp φ (listOr D)))
      have h2 := tfSyl_size (pkToTreeFregeSeq d) (tfOrToImp φ (listOr D))
      have h3 := tfOrToImp_size φ (listOr D); have hG := listAnd_bSize_le G; have hD := listOr_bSize_le D
      simp only [seqForm, listAnd, listOr, BForm.bSize, seqSize, listBSize_cons,
        pkToTreeFregeConst] at h1 h2 h3 ih ⊢; omega
  | @negR φ G D d ih =>
      dsimp only [pkToTreeFregeSeq, PKDeriv.proofSize]
      refine Nat.le_trans (tfSyl_size _ _) (quad_unary_lin (by dsimp [seqSize]; omega) ?_)
      have h1 := tfFlip_size (tfCurry (pkToTreeFregeSeq d))
      have h2 := tfCurry_size (pkToTreeFregeSeq d); have h3 := tfNegImpOr_size φ (listOr D)
      have hG := listAnd_bSize_le G; have hD := listOr_bSize_le D
      simp only [seqForm, listAnd, listOr, BForm.bSize, seqSize, listBSize_cons,
        pkToTreeFregeConst] at h1 h2 h3 ih ⊢; omega
  | @andL1 φ ψ G D d ih =>
      dsimp only [pkToTreeFregeSeq, PKDeriv.proofSize]
      refine Nat.le_trans (tfSyl_size _ _) (quad_unary_lin (by dsimp [seqSize]; omega) ?_)
      have h1 := tfAndMono_size (.ax (.axAndEL φ ψ)) (tfId (listAnd G)); have h2 := tfId_size (listAnd G)
      have hG := listAnd_bSize_le G; have hD := listOr_bSize_le D
      simp only [seqForm, listAnd, listOr, TreeFregeProof.treeSize, FregeAxiom.formula,
        BForm.bSize, seqSize, listBSize_cons, pkToTreeFregeConst] at h1 h2 ih ⊢; omega
  | @andL2 φ ψ G D d ih =>
      dsimp only [pkToTreeFregeSeq, PKDeriv.proofSize]
      refine Nat.le_trans (tfSyl_size _ _) (quad_unary_lin (by dsimp [seqSize]; omega) ?_)
      have h1 := tfAndMono_size (.ax (.axAndER φ ψ)) (tfId (listAnd G)); have h2 := tfId_size (listAnd G)
      have hG := listAnd_bSize_le G; have hD := listOr_bSize_le D
      simp only [seqForm, listAnd, listOr, TreeFregeProof.treeSize, FregeAxiom.formula,
        BForm.bSize, seqSize, listBSize_cons, pkToTreeFregeConst] at h1 h2 ih ⊢; omega
  | @orR1 φ ψ G D d ih =>
      dsimp only [pkToTreeFregeSeq, PKDeriv.proofSize]
      refine Nat.le_trans (tfSyl_size _ _) (quad_unary_lin (by dsimp [seqSize]; omega) ?_)
      have h1 := tfOrMono_size (.ax (.axOrIL φ ψ)) (tfId (listOr D)); have h2 := tfId_size (listOr D)
      have hG := listAnd_bSize_le G; have hD := listOr_bSize_le D
      simp only [seqForm, listAnd, listOr, TreeFregeProof.treeSize, FregeAxiom.formula,
        BForm.bSize, seqSize, listBSize_cons, pkToTreeFregeConst] at h1 h2 ih ⊢; omega
  | @orR2 φ ψ G D d ih =>
      dsimp only [pkToTreeFregeSeq, PKDeriv.proofSize]
      refine Nat.le_trans (tfSyl_size _ _) (quad_unary_lin (by dsimp [seqSize]; omega) ?_)
      have h1 := tfOrMono_size (.ax (.axOrIR φ ψ)) (tfId (listOr D)); have h2 := tfId_size (listOr D)
      have hG := listAnd_bSize_le G; have hD := listOr_bSize_le D
      simp only [seqForm, listAnd, listOr, TreeFregeProof.treeSize, FregeAxiom.formula,
        BForm.bSize, seqSize, listBSize_cons, pkToTreeFregeConst] at h1 h2 ih ⊢; omega
  | @impR φ ψ G D d ih =>
      dsimp only [pkToTreeFregeSeq, PKDeriv.proofSize]
      refine Nat.le_trans (tfSyl_size _ _) (quad_unary_lin (by dsimp [seqSize]; omega) ?_)
      have h1 := tfFlip_size (tfCurry (pkToTreeFregeSeq d))
      have h2 := tfCurry_size (pkToTreeFregeSeq d); have h3 := tfImpOrDist_size φ ψ (listOr D)
      have hG := listAnd_bSize_le G; have hD := listOr_bSize_le D
      simp only [seqForm, listAnd, listOr, BForm.bSize, seqSize, listBSize_cons,
        pkToTreeFregeConst] at h1 h2 h3 ih ⊢; omega
  | @andR φ ψ G1 G2 D1 D2 d₁ d₂ ih1 ih2 =>
      dsimp only [pkToTreeFregeSeq, PKDeriv.proofSize]
      set s := seqSize (G1 ++ G2) (.and φ ψ :: (D1 ++ D2))
      refine Nat.le_trans (tfSyl_size _ _) (quad_binary_step ?_)
      let q1 := tfSyl (.ax (.axAndEL (listAnd G1) (listAnd G2))) (pkToTreeFregeSeq d₁)
      let q2 := tfSyl (.ax (.axAndER (listAnd G1) (listAnd G2))) (pkToTreeFregeSeq d₂)
      have h1 := tfListAndSplit_size G1 G2
      have h2 := tfSyl_size (tfSyl (tfAndI_under q1 q2) (tfAndRCombine φ ψ (listOr D1) (listOr D2)))
        (tfOrMono (tfId (.and φ ψ)) (tfListOrMerge D1 D2))
      have h3 := tfSyl_size (tfAndI_under q1 q2) (tfAndRCombine φ ψ (listOr D1) (listOr D2))
      have h4 := tfAndI_under_size q1 q2
      have h5 := tfSyl_size (.ax (.axAndEL (listAnd G1) (listAnd G2))) (pkToTreeFregeSeq d₁)
      have h6 := tfSyl_size (.ax (.axAndER (listAnd G1) (listAnd G2))) (pkToTreeFregeSeq d₂)
      have h7 := tfAndRCombine_size φ ψ (listOr D1) (listOr D2)
      have h8 := tfOrMono_size (tfId (.and φ ψ)) (tfListOrMerge D1 D2)
      have h9 := tfId_size (.and φ ψ); have h10 := tfListOrMerge_size D1 D2
      have hA1 := listAnd_bSize_le G1; have hA2 := listAnd_bSize_le G2
      have hA12 := listAnd_bSize_le (G1 ++ G2); rw [listBSize_append] at hA12
      have hO1 := listOr_bSize_le D1; have hO2 := listOr_bSize_le D2
      have hO12 := listOr_bSize_le (D1 ++ D2); rw [listBSize_append] at hO12
      have hL1 := list_length_le_listBSize G1; have hL2 := list_length_le_listBSize D1
      have hseq : s = listBSize G1 + listBSize G2 + φ.bSize + ψ.bSize + 1 + listBSize D1 + listBSize D2 + 1 := by
        dsimp only [s, seqSize]; rw [listBSize_append, listBSize_cons, listBSize_append]; simp [BForm.bSize]; omega
      have hm1 := mul_prod_le_sq (K := 1500) (s := s) (a := G1.length + 1)
        (b := listBSize G1 + listBSize G2 + 1) (by omega) (by omega)
      have hm2 := mul_prod_le_sq (K := 1500) (s := s) (a := D1.length + 1)
        (b := listBSize D1 + listBSize D2 + 1) (by omega) (by omega)
      have hsq := le_sq_self (n := s) (by omega)
      dsimp only [q1, q2] at h2 h3 h4
      simp only [seqForm, listAnd, listOr, TreeFregeProof.treeSize, FregeAxiom.formula, BForm.bSize,
        pkToTreeFregeConst] at h2 h3 h4 h5 h6 h7 h8 h9 ih1 ih2 ⊢
      omega
  | @orL φ ψ G1 G2 D1 D2 d₁ d₂ ih1 ih2 =>
      dsimp only [pkToTreeFregeSeq, PKDeriv.proofSize]
      set s := seqSize (.or φ ψ :: (G1 ++ G2)) (D1 ++ D2)
      let p1 := tfFlip (tfSyl (.ax (.axAndEL (listAnd G1) (listAnd G2)))
        (tfFlip (tfCurry (tfSyl (pkToTreeFregeSeq d₁) (.ax (.axOrIL (listOr D1) (listOr D2)))))))
      let p2 := tfFlip (tfSyl (.ax (.axAndER (listAnd G1) (listAnd G2)))
        (tfFlip (tfCurry (tfSyl (pkToTreeFregeSeq d₂) (.ax (.axOrIR (listOr D1) (listOr D2)))))))
      change (tfSyl (tfAndMono (tfId (.or φ ψ)) (tfListAndSplit G1 G2))
        (tfSyl (tfUncurry (tfOrE p1 p2)) (tfListOrMerge D1 D2))).treeSize ≤ _
      refine Nat.le_trans (tfSyl_size _ _) (quad_binary_step ?_)
      have h1 := tfAndMono_size (tfId (.or φ ψ)) (tfListAndSplit G1 G2)
      have h2 := tfId_size (.or φ ψ); have h3 := tfListAndSplit_size G1 G2
      have h4 := tfSyl_size (tfUncurry (tfOrE p1 p2)) (tfListOrMerge D1 D2)
      have h5 := tfUncurry_size (tfOrE p1 p2); have h6 := tfOrE_size p1 p2; have h7 := tfListOrMerge_size D1 D2
      have hp1sz : p1.treeSize ≤ (pkToTreeFregeSeq d₁).treeSize + 1000 *
          (φ.bSize + (listAnd G1).bSize + (listAnd G2).bSize + (listOr D1).bSize + (listOr D2).bSize) + 2000 := by
        dsimp only [p1]; refine Nat.le_trans (tfFlip_size _) ?_
        have a2 := tfSyl_size (.ax (.axAndEL (listAnd G1) (listAnd G2)))
          (tfFlip (tfCurry (tfSyl (pkToTreeFregeSeq d₁) (.ax (.axOrIL (listOr D1) (listOr D2))))))
        have a3 := tfFlip_size (tfCurry (tfSyl (pkToTreeFregeSeq d₁) (.ax (.axOrIL (listOr D1) (listOr D2)))))
        have a4 := tfCurry_size (tfSyl (pkToTreeFregeSeq d₁) (.ax (.axOrIL (listOr D1) (listOr D2))))
        have a5 := tfSyl_size (pkToTreeFregeSeq d₁) (.ax (.axOrIL (listOr D1) (listOr D2)))
        simp only [seqForm, listAnd, listOr, TreeFregeProof.treeSize, FregeAxiom.formula, BForm.bSize] at a2 a3 a4 a5 ⊢
        omega
      have hp2sz : p2.treeSize ≤ (pkToTreeFregeSeq d₂).treeSize + 1000 *
          (ψ.bSize + (listAnd G1).bSize + (listAnd G2).bSize + (listOr D1).bSize + (listOr D2).bSize) + 2000 := by
        dsimp only [p2]; refine Nat.le_trans (tfFlip_size _) ?_
        have a2 := tfSyl_size (.ax (.axAndER (listAnd G1) (listAnd G2)))
          (tfFlip (tfCurry (tfSyl (pkToTreeFregeSeq d₂) (.ax (.axOrIR (listOr D1) (listOr D2))))))
        have a3 := tfFlip_size (tfCurry (tfSyl (pkToTreeFregeSeq d₂) (.ax (.axOrIR (listOr D1) (listOr D2)))))
        have a4 := tfCurry_size (tfSyl (pkToTreeFregeSeq d₂) (.ax (.axOrIR (listOr D1) (listOr D2))))
        have a5 := tfSyl_size (pkToTreeFregeSeq d₂) (.ax (.axOrIR (listOr D1) (listOr D2)))
        simp only [seqForm, listAnd, listOr, TreeFregeProof.treeSize, FregeAxiom.formula, BForm.bSize] at a2 a3 a4 a5 ⊢
        omega
      have hA1 := listAnd_bSize_le G1; have hA2 := listAnd_bSize_le G2
      have hA12 := listAnd_bSize_le (G1 ++ G2); rw [listBSize_append] at hA12
      have hO1 := listOr_bSize_le D1; have hO2 := listOr_bSize_le D2
      have hO12 := listOr_bSize_le (D1 ++ D2); rw [listBSize_append] at hO12
      have hL1 := list_length_le_listBSize G1; have hL2 := list_length_le_listBSize D1
      have hseq : s = φ.bSize + ψ.bSize + 1 + listBSize G1 + listBSize G2 + listBSize D1 + listBSize D2 + 1 := by
        dsimp only [s, seqSize]; rw [listBSize_cons, listBSize_append, listBSize_append]; simp [BForm.bSize]; omega
      have hm1 := mul_prod_le_sq (K := 1500) (s := s) (a := G1.length + 1)
        (b := listBSize G1 + listBSize G2 + 1) (by omega) (by omega)
      have hm2 := mul_prod_le_sq (K := 1500) (s := s) (a := D1.length + 1)
        (b := listBSize D1 + listBSize D2 + 1) (by omega) (by omega)
      have hsq := le_sq_self (n := s) (by omega)
      simp only [seqForm, listAnd, listOr, BForm.bSize, pkToTreeFregeConst] at h1 h2 h4 h5 h6 hp1sz hp2sz ih1 ih2 ⊢
      omega
  | @impL φ ψ G1 G2 D1 D2 d₁ d₂ ih1 ih2 =>
      dsimp only [pkToTreeFregeSeq, PKDeriv.proofSize]
      set s := seqSize (.imp φ ψ :: (G1 ++ G2)) (D1 ++ D2)
      let K := BForm.and (.imp φ ψ) (.and (listAnd G1) (listAnd G2)); let D := BForm.or (listOr D1) (listOr D2)
      let h1 := tfSyl (tfSyl (.ax (.axAndER (.imp φ ψ) (.and (listAnd G1) (listAnd G2))))
        (.ax (.axAndEL (listAnd G1) (listAnd G2)))) (pkToTreeFregeSeq d₁)
      let hG2 := tfSyl (.ax (.axAndER (.imp φ ψ) (.and (listAnd G1) (listAnd G2))))
        (.ax (.axAndER (listAnd G1) (listAnd G2)))
      let s2 := tfSyl (pkToTreeFregeSeq d₂) (.ax (.axOrIR (listOr D1) (listOr D2)))
      let hφ := tfCurry (tfSyl (tfAndI_under
          (tfMP_under (tfSyl (.ax (.axAndER φ K))
            (.ax (.axAndEL (.imp φ ψ) (.and (listAnd G1) (listAnd G2))))) (.ax (.axAndEL φ K)))
          (tfSyl (.ax (.axAndER φ K)) hG2)) s2)
      let hD1 := tfSyl (.ax (.axOrIL (listOr D1) (listOr D2))) (.ax (.axK D K))
      let orP := tfOrE hφ hD1; let sylP := tfSyl h1 orP; let mpP := tfMP_under sylP (tfId K)
      let tailP := tfSyl mpP (tfListOrMerge D1 D2)
      change (tfSyl (tfAndMono (tfId (.imp φ ψ)) (tfListAndSplit G1 G2)) tailP).treeSize ≤ _
      refine Nat.le_trans (tfSyl_size _ _) (quad_binary_step ?_)
      have hK : K.bSize = φ.bSize + ψ.bSize + 1 + ((listAnd G1).bSize + (listAnd G2).bSize + 1) + 1 := rfl
      have hD : D.bSize = (listOr D1).bSize + (listOr D2).bSize + 1 := rfl
      have ha1 := tfAndMono_size (tfId (.imp φ ψ)) (tfListAndSplit G1 G2)
      have ha2 := tfId_size (.imp φ ψ); have ha3 := tfListAndSplit_size G1 G2; have ha9 := tfListOrMerge_size D1 D2
      have hS2 : s2.treeSize ≤ (pkToTreeFregeSeq d₂).treeSize +
          30 * (ψ.bSize + (listAnd G2).bSize + (listOr D1).bSize + (listOr D2).bSize) + 50 := by
        dsimp only [s2]; refine Nat.le_trans (tfSyl_size _ _) ?_
        simp only [seqForm, listAnd, listOr, TreeFregeProof.treeSize, FregeAxiom.formula, BForm.bSize]; omega
      have hh1 : h1.treeSize ≤ (pkToTreeFregeSeq d₁).treeSize +
          120 * (φ.bSize + ψ.bSize + (listAnd G1).bSize + (listAnd G2).bSize + (listOr D1).bSize) + 250 := by
        dsimp only [h1]; refine Nat.le_trans (tfSyl_size _ _) ?_
        have b2 := tfSyl_size (.ax (.axAndER (.imp φ ψ) (.and (listAnd G1) (listAnd G2))))
          (.ax (.axAndEL (listAnd G1) (listAnd G2)))
        simp only [seqForm, listAnd, listOr, TreeFregeProof.treeSize, FregeAxiom.formula, BForm.bSize] at b2 ⊢; omega
      have hhφ : hφ.treeSize ≤ (pkToTreeFregeSeq d₂).treeSize + 800 *
          (φ.bSize + ψ.bSize + (listAnd G1).bSize + (listAnd G2).bSize + (listOr D1).bSize + (listOr D2).bSize) +
          1500 := by
        let u1 := tfSyl (.ax (.axAndER φ K)) (.ax (.axAndEL (.imp φ ψ) (.and (listAnd G1) (listAnd G2))))
        let u2 := tfMP_under u1 (.ax (.axAndEL φ K)); let u3 := tfSyl (.ax (.axAndER φ K)) hG2
        let u4 := tfAndI_under u2 u3
        have hb0 : hφ.treeSize ≤ (tfSyl u4 s2).treeSize + 80 * (φ.bSize + K.bSize + D.bSize) + 120 := by
          dsimp only [hφ, u4, u3, u2, u1]; refine Nat.le_trans (tfCurry_size _) ?_; simp only [BForm.bSize]; omega
        have hb2 : (tfSyl u4 s2).treeSize ≤ u4.treeSize + s2.treeSize +
            30 * (φ.bSize + ψ.bSize + (listAnd G1).bSize + (listAnd G2).bSize + (listOr D1).bSize +
              (listOr D2).bSize) + 80 := by
          refine Nat.le_trans (tfSyl_size _ _) ?_; simp only [listAnd, BForm.bSize]; omega
        have hb3 : u4.treeSize ≤ u2.treeSize + u3.treeSize +
            60 * (φ.bSize + ψ.bSize + (listAnd G1).bSize + (listAnd G2).bSize) + 160 := by
          dsimp only [u4]; refine Nat.le_trans (tfAndI_under_size _ _) ?_; simp only [BForm.bSize]; omega
        have hb4 : u2.treeSize ≤ u1.treeSize +
            60 * (φ.bSize + ψ.bSize + (listAnd G1).bSize + (listAnd G2).bSize) + 160 := by
          dsimp only [u2]; refine Nat.le_trans (tfMP_under_size _ _) ?_
          dsimp only [K]; simp only [TreeFregeProof.treeSize, FregeAxiom.formula, BForm.bSize]; omega
        have hb5 : u1.treeSize ≤ 50 * (φ.bSize + ψ.bSize + (listAnd G1).bSize + (listAnd G2).bSize) + 100 := by
          dsimp only [u1]; refine Nat.le_trans (tfSyl_size _ _) ?_
          dsimp only [K]; simp only [TreeFregeProof.treeSize, FregeAxiom.formula, BForm.bSize]; omega
        have hb6 : u3.treeSize ≤ 90 * (φ.bSize + ψ.bSize + (listAnd G1).bSize + (listAnd G2).bSize) + 200 := by
          dsimp only [u3]; refine Nat.le_trans (tfSyl_size _ _) ?_
          have b7 : hG2.treeSize ≤ 50 * (φ.bSize + ψ.bSize + (listAnd G1).bSize + (listAnd G2).bSize) + 100 := by
            dsimp only [hG2]; refine Nat.le_trans (tfSyl_size _ _) ?_
            simp only [TreeFregeProof.treeSize, FregeAxiom.formula, BForm.bSize]; omega
          dsimp only [K]; simp only [TreeFregeProof.treeSize, FregeAxiom.formula, BForm.bSize]; omega
        omega
      have hhD1 : hD1.treeSize ≤ 100 * (φ.bSize + ψ.bSize + (listAnd G1).bSize + (listAnd G2).bSize +
          (listOr D1).bSize + (listOr D2).bSize) + 200 := by
        dsimp only [hD1]; refine Nat.le_trans (tfSyl_size _ _) ?_
        dsimp only [D, K]; simp only [TreeFregeProof.treeSize, FregeAxiom.formula, BForm.bSize]; omega
      have hOr : orP.treeSize ≤ hφ.treeSize + hD1.treeSize + 30 * (φ.bSize + ψ.bSize + (listAnd G1).bSize +
          (listAnd G2).bSize + (listOr D1).bSize + (listOr D2).bSize) + 80 := by
        dsimp only [orP]; refine Nat.le_trans (tfOrE_size _ _) ?_; simp only [BForm.bSize]; omega
      have hSyl : sylP.treeSize ≤ h1.treeSize + orP.treeSize + 40 * (φ.bSize + ψ.bSize + (listAnd G1).bSize +
          (listAnd G2).bSize + (listOr D1).bSize + (listOr D2).bSize) + 100 := by
        dsimp only [sylP]; refine Nat.le_trans (tfSyl_size _ _) ?_; simp only [listOr, BForm.bSize]; omega
      have hMP : mpP.treeSize ≤ sylP.treeSize + 60 * (φ.bSize + ψ.bSize + (listAnd G1).bSize +
          (listAnd G2).bSize + (listOr D1).bSize + (listOr D2).bSize) + 160 := by
        dsimp only [mpP]; refine Nat.le_trans (tfMP_under_size _ _) ?_; have := tfId_size K
        simp only [BForm.bSize]; omega
      have hTail : tailP.treeSize ≤ mpP.treeSize + (tfListOrMerge D1 D2).treeSize + 30 * (φ.bSize + ψ.bSize +
          (listAnd G1).bSize + (listAnd G2).bSize + (listOr D1).bSize + (listOr D2).bSize +
          (listOr (D1 ++ D2)).bSize) + 80 := by
        dsimp only [tailP]; refine Nat.le_trans (tfSyl_size _ _) ?_; simp only [BForm.bSize]; omega
      have hA1 := listAnd_bSize_le G1; have hA2 := listAnd_bSize_le G2; have hA12 := listAnd_bSize_le (G1 ++ G2)
      rw [listBSize_append] at hA12
      have hO1 := listOr_bSize_le D1; have hO2 := listOr_bSize_le D2; have hO12 := listOr_bSize_le (D1 ++ D2)
      rw [listBSize_append] at hO12
      have hL1 := list_length_le_listBSize G1; have hL2 := list_length_le_listBSize D1
      have hseq : s = φ.bSize + ψ.bSize + 1 + listBSize G1 + listBSize G2 + listBSize D1 + listBSize D2 + 1 := by
        dsimp only [s, seqSize]; rw [listBSize_cons, listBSize_append, listBSize_append]; simp [BForm.bSize]; omega
      have hm1 := mul_prod_le_sq (K := 1500) (s := s) (a := G1.length + 1)
        (b := listBSize G1 + listBSize G2 + 1) (by omega) (by omega)
      have hm2 := mul_prod_le_sq (K := 1500) (s := s) (a := D1.length + 1)
        (b := listBSize D1 + listBSize D2 + 1) (by omega) (by omega)
      have hsq := le_sq_self (n := s) (by omega)
      simp only [listAnd, BForm.bSize, pkToTreeFregeConst] at ha1 ha2 ih1 ih2 ⊢; omega
  | @cut φ G1 G2 D1 D2 _ d₁ d₂ ih1 ih2 =>
      dsimp only [pkToTreeFregeSeq, PKDeriv.proofSize]; set s := seqSize (G1 ++ G2) (D1 ++ D2)
      let G := BForm.and (listAnd G1) (listAnd G2); let D := BForm.or (listOr D1) (listOr D2)
      let h1 := tfSyl (.ax (.axAndEL (listAnd G1) (listAnd G2))) (pkToTreeFregeSeq d₁)
      let s2 := tfSyl (pkToTreeFregeSeq d₂) (.ax (.axOrIR (listOr D1) (listOr D2)))
      let hφ := tfFlip (tfSyl (.ax (.axAndER (listAnd G1) (listAnd G2))) (tfFlip (tfCurry s2)))
      let hD1 := tfSyl (.ax (.axOrIL (listOr D1) (listOr D2))) (.ax (.axK D G))
      let orP := tfOrE hφ hD1; let sylP := tfSyl h1 orP; let mpP := tfMP_under sylP (tfId G)
      let tailP := tfSyl mpP (tfListOrMerge D1 D2)
      change (tfSyl (tfListAndSplit G1 G2) tailP).treeSize ≤ _
      refine Nat.le_trans (tfSyl_size _ _) (quad_binary_step ?_)
      have hs : 1 ≤ s := by dsimp only [s, seqSize]; omega
      have hG : G.bSize = (listAnd G1).bSize + (listAnd G2).bSize + 1 := rfl
      have hD : D.bSize = (listOr D1).bSize + (listOr D2).bSize + 1 := rfl
      have hφ_le_d1 : φ.bSize ≤ d₁.proofSize := by
        have := d₁.seqSize_le_proofSize; simp only [seqSize, listBSize_cons] at this; omega
      have hφ_le_2C : 120000 * φ.bSize ≤ 2 * 60000 * s * d₁.proofSize := by
        rw [show 2 * 60000 * s * d₁.proofSize = 120000 * (s * d₁.proofSize) by rw [Nat.mul_assoc]]
        exact Nat.mul_le_mul_left 120000 (Nat.le_trans hφ_le_d1 (Nat.le_mul_of_pos_left _ hs))
      have ha1 := tfListAndSplit_size G1 G2; have ha7 := tfListOrMerge_size D1 D2
      have hS2 : s2.treeSize ≤ (pkToTreeFregeSeq d₂).treeSize +
          30 * (φ.bSize + (listAnd G2).bSize + (listOr D1).bSize + (listOr D2).bSize) + 50 := by
        dsimp only [s2]; refine Nat.le_trans (tfSyl_size _ _) ?_
        simp only [seqForm, listAnd, listOr, TreeFregeProof.treeSize, FregeAxiom.formula, BForm.bSize]; omega
      have hh1 : h1.treeSize ≤ (pkToTreeFregeSeq d₁).treeSize +
          80 * (φ.bSize + (listAnd G1).bSize + (listAnd G2).bSize + (listOr D1).bSize) + 150 := by
        dsimp only [h1]; refine Nat.le_trans (tfSyl_size _ _) ?_
        simp only [seqForm, listAnd, listOr, TreeFregeProof.treeSize, FregeAxiom.formula, BForm.bSize]; omega
      have hhφ : hφ.treeSize ≤ (pkToTreeFregeSeq d₂).treeSize + 1000 *
          (φ.bSize + (listAnd G1).bSize + (listAnd G2).bSize + (listOr D1).bSize + (listOr D2).bSize) + 2000 := by
        let c1 := tfCurry s2; let f1 := tfFlip c1; let a1 := tfSyl (.ax (.axAndER (listAnd G1) (listAnd G2))) f1
        have hfa : hφ.treeSize ≤ a1.treeSize +
            240 * ((listAnd G1).bSize + (listAnd G2).bSize + φ.bSize + D.bSize) + 640 := by
          dsimp only [hφ, a1, f1, c1]; refine Nat.le_trans (tfFlip_size _) ?_; simp only [BForm.bSize]; omega
        have hc1 : c1.treeSize ≤ s2.treeSize + 80 * (φ.bSize + (listAnd G2).bSize + D.bSize) + 120 := by
          dsimp only [c1]; refine Nat.le_trans (tfCurry_size _) ?_; simp only [listAnd, BForm.bSize]; omega
        have hf1 : f1.treeSize ≤ c1.treeSize + 240 * (φ.bSize + (listAnd G2).bSize + D.bSize) + 360 := by
          dsimp only [f1]; refine Nat.le_trans (tfFlip_size _) ?_; dsimp only [D]; simp only [BForm.bSize]; omega
        have hs1 : a1.treeSize ≤ f1.treeSize +
            50 * (φ.bSize + (listAnd G1).bSize + (listAnd G2).bSize + D.bSize) + 80 := by
          dsimp only [a1]; refine Nat.le_trans (tfSyl_size _ _) ?_
          dsimp only [G, D]; simp only [TreeFregeProof.treeSize, FregeAxiom.formula, BForm.bSize]; omega
        omega
      have hhD1 : hD1.treeSize ≤ 100 * ((listAnd G1).bSize + (listAnd G2).bSize +
          (listOr D1).bSize + (listOr D2).bSize) + 200 := by
        dsimp only [hD1]; refine Nat.le_trans (tfSyl_size _ _) ?_
        dsimp only [D, G]; simp only [TreeFregeProof.treeSize, FregeAxiom.formula, BForm.bSize]; omega
      have hOr : orP.treeSize ≤ hφ.treeSize + hD1.treeSize +
          30 * (φ.bSize + (listAnd G1).bSize + (listAnd G2).bSize + (listOr D1).bSize + (listOr D2).bSize) + 80 := by
        dsimp only [orP]; refine Nat.le_trans (tfOrE_size _ _) ?_; simp only [BForm.bSize]; omega
      have hSyl : sylP.treeSize ≤ h1.treeSize + orP.treeSize +
          40 * (φ.bSize + (listAnd G1).bSize + (listAnd G2).bSize + (listOr D1).bSize + (listOr D2).bSize) + 100 := by
        dsimp only [sylP]; refine Nat.le_trans (tfSyl_size _ _) ?_; simp only [listOr, BForm.bSize]; omega
      have hMP : mpP.treeSize ≤ sylP.treeSize +
          60 * ((listAnd G1).bSize + (listAnd G2).bSize + (listOr D1).bSize + (listOr D2).bSize) + 160 := by
        dsimp only [mpP]; refine Nat.le_trans (tfMP_under_size _ _) ?_; have := tfId_size G
        simp only [BForm.bSize]; omega
      have hTail : tailP.treeSize ≤ mpP.treeSize + (tfListOrMerge D1 D2).treeSize + 30 * ((listAnd G1).bSize +
          (listAnd G2).bSize + (listOr D1).bSize + (listOr D2).bSize + (listOr (D1 ++ D2)).bSize) + 80 := by
        dsimp only [tailP]; refine Nat.le_trans (tfSyl_size _ _) ?_; simp only [BForm.bSize]; omega
      have hA1 := listAnd_bSize_le G1; have hA2 := listAnd_bSize_le G2; have hA12 := listAnd_bSize_le (G1 ++ G2)
      rw [listBSize_append] at hA12
      have hO1 := listOr_bSize_le D1; have hO2 := listOr_bSize_le D2; have hO12 := listOr_bSize_le (D1 ++ D2)
      rw [listBSize_append] at hO12
      have hL1 := list_length_le_listBSize G1; have hL2 := list_length_le_listBSize D1
      have hseq : s = listBSize G1 + listBSize G2 + listBSize D1 + listBSize D2 + 1 := by
        dsimp only [s, seqSize]; rw [listBSize_append, listBSize_append]; omega
      have hm1 := mul_prod_le_sq (K := 1500) (s := s) (a := G1.length + 1)
        (b := listBSize G1 + listBSize G2 + 1) (by omega) (by omega)
      have hm2 := mul_prod_le_sq (K := 1500) (s := s) (a := D1.length + 1)
        (b := listBSize D1 + listBSize D2 + 1) (by omega) (by omega)
      have hsq := le_sq_self (n := s) (by omega)
      simp only [BForm.bSize, pkToTreeFregeConst] at ih1 ih2 ⊢; omega

/-- Compile a `PK` proof of `[] ⊢ [φ]` into a `TreeFregeProof φ`. -/
def pkToTreeFrege {allowCut : Bool} {φ : BForm} (d : PKDeriv allowCut [] [φ]) : TreeFregeProof φ :=
  .mp (tfSyl (pkToTreeFregeSeq d) (tfOrE (tfId φ) (.ax (.axBotE φ)))) (.ax .axTop)

/-- Quadratic tree-size bound for `pkToTreeFrege`. -/
theorem treeFrege_p_simulates_pk {allowCut : Bool} {φ : BForm} (d : PKDeriv allowCut [] [φ]) :
    (pkToTreeFrege d).treeSize ≤ (pkToTreeFregeConst + 200) * d.proofSize ^ 2 := by
  dsimp only [pkToTreeFrege, TreeFregeProof.treeSize]
  have h0 := tfSyl_size (pkToTreeFregeSeq d) (tfOrE (tfId φ) (.ax (.axBotE φ)))
  have h1 := tfOrE_size (tfId φ) (.ax (.axBotE φ)); have h2 := tfId_size φ
  have h3 := pkToTreeFregeSeq_treeSize_le d
  have hφ : φ.bSize ≤ d.proofSize := by
    have := d.seqSize_le_proofSize; simp only [seqSize, listBSize_nil, listBSize_cons] at this; omega
  have hsq : d.proofSize ≤ d.proofSize ^ 2 := le_sq_self d.proofSize_pos
  have hpos := d.proofSize_pos
  simp only [seqForm, listAnd, listOr, TreeFregeProof.treeSize, FregeAxiom.formula, BForm.bSize] at h0 h1 h2 h3 ⊢
  rw [Nat.add_mul]; omega

/-- Compile a `PK` proof of `[] ⊢ [φ]` into a `DAGFregeProof φ`. -/
def pkToDAGFrege {allowCut : Bool} {φ : BForm} (d : PKDeriv allowCut [] [φ]) : DAGFregeProof φ :=
  treeToDAGFrege (pkToTreeFrege d)

/-- Quadratic DAG-size bound for `pkToDAGFrege`. -/
theorem dagFrege_p_simulates_pk {allowCut : Bool} {φ : BForm} (d : PKDeriv allowCut [] [φ]) :
    (pkToDAGFrege d).dagSize ≤ (pkToTreeFregeConst + 200) * d.proofSize ^ 2 := by
  rw [pkToDAGFrege, treeToDAGFrege_size]; exact treeFrege_p_simulates_pk d

/-- Cut-free `PK` derivation of every Hilbert `FregeAxiom`. -/
def axToPK : (a : FregeAxiom) → PKDeriv false [] [a.formula]
  | .axK φ ψ => .impR (.impR (.weakL ψ (.ax φ)))
  | .axS φ ψ χ =>
      let d1 : PKDeriv false [.imp φ ψ, φ] [ψ] := .impL (.ax φ) (.ax ψ)
      let d2 : PKDeriv false [.imp ψ χ, .imp φ ψ, φ] [χ] := .impL d1 (.ax χ)
      let d3 : PKDeriv false [.imp φ (.imp ψ χ), φ, .imp φ ψ, φ] [χ] := .impL (.ax φ) d2
      let e1 := .exchL (Γ₁ := []) (.imp φ (.imp ψ χ)) φ d3
      let e2 := .exchL (Γ₁ := [φ, .imp φ (.imp ψ χ)]) (.imp φ ψ) φ e1
      let e3 := .exchL (Γ₁ := [φ]) (.imp φ (.imp ψ χ)) φ e2
      let e4 := .contrL φ e3
      let e5 := .exchL (Γ₁ := [φ]) (.imp φ (.imp ψ χ)) (.imp φ ψ) e4
      .impR (.impR (.impR e5))
  | .axTop => .topR
  | .axBotE φ => .impR (.weakR φ .botL)
  | .axNegI φ => .impR (.negR (.exchL (Γ₁ := []) (.imp φ .bot) φ (.impL (.ax φ) .botL)))
  | .axNegE φ => .impR (.impR (.weakR .bot (.exchL (Γ₁ := []) (.neg φ) φ (.negL (.ax φ)))))
  | .axDNE φ => .impR (.negL (.negR (.ax φ)))
  | .axAndI φ ψ => .impR (.impR (.exchL (Γ₁ := []) φ ψ (.andR (.ax φ) (.ax ψ))))
  | .axAndEL φ _ => .impR (.andL1 (.ax φ))
  | .axAndER _ ψ => .impR (.andL2 (.ax ψ))
  | .axOrIL φ _ => .impR (.orR1 (.ax φ))
  | .axOrIR _ ψ => .impR (.orR2 (.ax ψ))
  | .axOrE φ ψ χ =>
      let dL : PKDeriv false [φ, .imp φ χ] [χ] := .exchL (Γ₁ := []) (.imp φ χ) φ (.impL (.ax φ) (.ax χ))
      let dR : PKDeriv false [ψ, .imp ψ χ] [χ] := .exchL (Γ₁ := []) (.imp ψ χ) ψ (.impL (.ax ψ) (.ax χ))
      let d1 : PKDeriv false [.or φ ψ, .imp φ χ, .imp ψ χ] [χ] := .contrR χ (.orL dL dR)
      .impR (.impR (.impR (.exchL (Γ₁ := [.or φ ψ]) (.imp φ χ) (.imp ψ χ) d1)))

private theorem axToPK_proofSize_le (a : FregeAxiom) : (axToPK a).proofSize ≤ 250 * a.formula.bSize := by
  cases a <;>
    simp only [axToPK, PKDeriv.proofSize, seqSize, listBSize_append, listBSize_cons, listBSize_nil,
      FregeAxiom.formula, BForm.bSize, List.append_eq, List.nil_append, List.cons_append] <;>
    omega

/-- Quadratic-size compiler from `TreeFregeProof φ` to `PKDeriv true [] [φ]`. -/
def treeFregeToPK : {φ : BForm} → TreeFregeProof φ → PKDeriv true [] [φ]
  | _, .ax a => (axToPK a).weakenCut
  | _, .mp p₁ p₂ =>
      .cut rfl (treeFregeToPK p₂) (.cut rfl (treeFregeToPK p₁) (.impL (.ax _) (.ax _)))

/-- Quadratic size bound for `PK` simulating `TreeFregeProof` (`O(S^2)`). -/
theorem pk_p_simulates_treeFrege {φ : BForm} (π : TreeFregeProof φ) :
    (treeFregeToPK π).proofSize ≤ 250 * π.treeSize ^ 2 := by
  induction π with
  | ax a =>
      dsimp only [treeFregeToPK, TreeFregeProof.treeSize]; rw [PKDeriv.weakenCut_proofSize]
      exact Nat.le_trans (axToPK_proofSize_le a) (Nat.mul_le_mul_left 250 (le_sq_self a.formula.bSize_pos))
  | @mp φ ψ p₁ p₂ ih1 ih2 =>
      dsimp only [treeFregeToPK, PKDeriv.proofSize, TreeFregeProof.treeSize]; refine quad_binary_step ?_
      have h1 := p₁.bSize_le_treeSize; have hsq := le_sq_self ψ.bSize_pos
      have hm : 500 * p₁.treeSize ≤ 2 * 250 * ψ.bSize * p₁.treeSize := by
        rw [show 2 * 250 * ψ.bSize * p₁.treeSize = 500 * (ψ.bSize * p₁.treeSize) by rw [Nat.mul_assoc]]
        exact Nat.mul_le_mul_left 500 (Nat.le_mul_of_pos_left _ ψ.bSize_pos)
      simp only [seqSize, listBSize_append, listBSize_cons, listBSize_nil, BForm.bSize] at h1 ⊢; omega

/-- Polynomial-size compiler from `DAGFregeProof φ` to `PKDeriv true [] [φ]` via `dagToTreeFrege`. -/
def dagFregeToPK {φ : BForm} (π : DAGFregeProof φ) : PKDeriv true [] [φ] :=
  treeFregeToPK (dagToTreeFrege π)

/-- Degree-6 polynomial size bound for `PK` simulating `DAGFregeProof` (`O(S^6)`). -/
theorem pk_p_simulates_dagFrege {φ : BForm} (π : DAGFregeProof φ) :
    (dagFregeToPK π).proofSize ≤ 250 * (3500 * (π.dagSize + 1) ^ 3) ^ 2 :=
  Nat.le_trans (pk_p_simulates_treeFrege (dagToTreeFrege π))
    (Nat.mul_le_mul_left 250 (Nat.pow_le_pow_left (treeFrege_p_simulates_dagFrege π) 2))

/-- **Polynomial Equivalence `PK ≡_p TreeFrege ≡_p DAGFrege` (`pk_p_equiv_dagFrege`):**
Gentzen propositional sequent calculus `PK` and DAG/Tree Frege over `BForm` mutually `p`-simulate
each other (`O(S^2)` forward, `O(S^6)` backward). -/
theorem pk_p_equiv_dagFrege :
    (∀ {φ : BForm} (d : PKDeriv true [] [φ]),
      ∃ π : DAGFregeProof φ, π.dagSize ≤ (pkToTreeFregeConst + 200) * d.proofSize ^ 2) ∧
    (∀ {φ : BForm} (π : DAGFregeProof φ),
      ∃ d : PKDeriv true [] [φ], d.proofSize ≤ 250 * (3500 * (π.dagSize + 1) ^ 3) ^ 2) :=
  ⟨fun d => ⟨pkToDAGFrege d, dagFrege_p_simulates_pk d⟩,
   fun π => ⟨dagFregeToPK π, pk_p_simulates_dagFrege π⟩⟩

/-- **Unified Buss (1995) `PK` / Frege / `EF` Simulation Lattice & LFG Structural Theorem:**
packages cut-free LFG acyclicity and `2H + 1` path bound, general `PK` cycle characterization and
witness, Carbone–Semmes / Buss `2 ^ contrCount` bound and tightness witness, and the full two-tier
simulation lattice (Frege tier `PK ≡_p tF ≡_p F ≡_p trF ≡_p SerialF` vs Extended/Substitution
Frege tier `PureLit-rF ≡_p rF ≡_p tSF ≡_p SF ≡_p SF₀₁ ≡_p EF`). -/
theorem buss95_pk_frege_ef_lattice :
    (∀ {Γ Δ : List BForm} (d : PKDeriv false Γ Δ) (u : OccNode), IsEmpty (LFGPathPlus d u u)) ∧
    (∀ {Γ Δ : List BForm} (d : PKDeriv false Γ Δ) {u v : OccNode} (p : LFGPath d u v),
      p.len ≤ 2 * d.proofHeight + 1 ∧ p.axEdges ≤ 1) ∧
    (∀ {allowCut : Bool} {Γ Δ : List BForm} (d : PKDeriv allowCut Γ Δ) {u : OccNode} (c : LFGPathPlus d u u),
      1 ≤ c.toPath.cutEdges ∧ 1 ≤ c.toPath.axEdges) ∧
    Nonempty (LFGPathPlus pkCycleWitness ⟨[false], .suc, 0, [.left]⟩ ⟨[false], .suc, 0, [.left]⟩) ∧
    (∀ {Γ Δ : List BForm} (d : PKDeriv false Γ Δ) (u : OccNode) {M : Nat},
      M ≤ (lfgMaxPaths d u).length → M ≤ 2 ^ d.contrCount ∧ Nat.log2 M ≤ d.contrCount) ∧
    (contrBranchWitness.contrCount = 1 ∧ (lfgMaxPaths contrBranchWitness ⟨[], .ant, 1, []⟩).length = 2) ∧
    ((∀ {φ : BForm} (d : PKDeriv true [] [φ]),
        ∃ π : DAGFregeProof φ, π.dagSize ≤ (pkToTreeFregeConst + 200) * d.proofSize ^ 2) ∧
      (∀ {φ : BForm} (π : DAGFregeProof φ),
        ∃ d : PKDeriv true [] [φ], d.proofSize ≤ 250 * (3500 * (π.dagSize + 1) ^ 3) ^ 2)) ∧
    ((∀ {goal : PForm} (π : PEFDeriv [] goal),
        ∃ π' : RFDeriv goal, π'.IsPureLit ∧
          π'.proofSize ≤ pureRFSimEFConst * (π.proofSize + 1) ^ 3) ∧
      (∀ {goal : PForm} (π : SFDeriv goal),
        ∃ π' : TSFDeriv goal,
          π'.treeSize ≤ efToTSFConst * (sfToEFConst * (π.proofSize + 1) ^ 4 + 1) ^ 9)) :=
  ⟨fun d u => cutFreePK_lfg_acyclic d u,
   fun {_ _} d {_ _} p => ⟨cutFreePK_lfg_path_len_le d p, cutFreePK_lfg_at_most_one_axiom d p⟩,
   fun {_ _ _} d {_} c => pk_lfg_cycle_requires_cut_and_ax d c,
   pkCycleWitness_has_cycle,
   fun {_ _} d u {_} hM => cutFreePK_contrCount_lower_bound d u hM,
   contrBranchWitness_tight,
   pk_p_equiv_dagFrege,
   ⟨fun π => ⟨efToPureRF π, efToPureRF_isPureLit π, pureRF_p_simulates_ef π⟩,
    fun π => ⟨sfToTSF π, tsf_p_simulates_sf π⟩⟩⟩

end PNP.BussLogicalFlowGraphsAndPKStructure
