/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Perm
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.IPZSparsificationCore

/-!
# Transversal Trees, `TreeSearch`, and Survival Bounds for `Enum(k, t)` (`GPPST '24`)

This module formalizes the foundational data structures, algorithmic pruning correctness, and
randomized survival-probability machinery of Gurumukhani, Paturi, Pudlák, Saks, and Talebanfard,
*"Local Enumeration and Majority Lower Bounds"*, *39th Computational Complexity Conference
(CCC 2024)*, LIPIcs Vol. 300, Art. 17 (`doi:10.4230/LIPIcs.CCC.2024.17`,
`arXiv:2403.09134`), covering Sections 2, 3, 4.1, and 5.1–5.3:

1. **Transversals and XOR Shift Reduction (`Section 1`):**
   - `assignOfSet`, `setOfAssign`, `IsTransversal`, `IsMinimalTransversal`, `tau`,
     `minTransversals`, and `minTransversalsLe` over `PNP.IPZSparsificationCore.CNF n`.
   - `shiftCNF α F` reducing `Enum(k, t)` from an arbitrary initial assignment `α` to minimum-size
     transversal enumeration from `0^n` while preserving clause widths (`shiftCNF_kcnf`).

2. **Transversal Trees, Clause Selection, and `TreeSearch` (`Section 2`):**
   - Concrete inductive `(k, X)`-trees `PTree n` (`leaf Q isBot` and `node Q r labels children`),
     structural well-formedness `IsKTree k`, and minimal-transversal coverage
     `CoversMinTransversals F tMax`.
   - Independent child orderings `TreeOrder T`, the non-redundant pruning traversal
     `treeSearch F T π leftSet`, and exact unique enumeration (`Fact 14`, `Proposition 15`,
     `Fact 16`): `treeSearch F T π ∅` has no duplicates and outputs every minimal transversal of
     size at most `tMax` (in particular every minimum-size transversal in `minTransversals F`).
   - Constructive transversal-tree builder `buildTree` and the canonical `Section 5.1`
     clause-selection strategy with maximal pairwise-disjoint monotone width-3 clauses (`Fact 37`).

3. **Survival Probability, Global Shoot Invariant, and Double Markings (`Section 3`):**
   - Exact finite probability `sigmaPath T p` and `sigmaTree T`, proving `Fact 20`
     (`(minTransversalsLe F tMax).card ≤ sigmaTree T`) and `Fact 25` via exact permutation
     counting (`card_perm_leftmost_eq`).
   - Repaired global shoot invariant (`3 * hist.length = shootWPlus + (seenVars hist).card`,
     hence `3 * ℓ ≤ n + W^+(S_{ru})` at every node `u` of depth `ℓ`, covering early `⊥`-leaves),
     `Lemma 39` (`σ(P) ≤ λ^{W(P) + W_{≥2}(P)}`), and `Lemma 38` (fullness vs. double marking).
-/

set_option autoImplicit false

namespace PNP.GPPST24TransversalTreeCore

open Finset
open PNP.IPZSparsificationCore

/-! ## Section 1: Transversals, `tau`, `minTransversals`, and XOR Shift Reduction -/

/-- Decidable clause satisfaction over `Fin n`. -/
instance instDecidableClauseHolds {n : ℕ} (σ : Assignment n) (C : Clause n) :
    Decidable (clauseHolds σ C) := by
  unfold clauseHolds
  infer_instance

/-- Decidable CNF satisfaction over `Fin n`. -/
instance instDecidableCnfHolds {n : ℕ} (σ : Assignment n) (F : CNF n) :
    Decidable (cnfHolds σ F) := by
  unfold cnfHolds
  infer_instance

/-- Boolean assignment assigning `true` precisely to coordinates in `S`. -/
def assignOfSet {n : ℕ} (S : Finset (Fin n)) : Assignment n :=
  fun v => decide (v ∈ S)

/-- Support set of coordinates assigned `true` by `σ`. -/
def setOfAssign {n : ℕ} (σ : Assignment n) : Finset (Fin n) :=
  Finset.univ.filter fun v => σ v = true

/-- `setOfAssign` inverts `assignOfSet`. -/
@[simp] theorem setOfAssign_assignOfSet {n : ℕ} (S : Finset (Fin n)) :
    setOfAssign (assignOfSet S) = S := by
  ext v
  simp [setOfAssign, assignOfSet]

/-- `assignOfSet` inverts `setOfAssign`. -/
@[simp] theorem assignOfSet_setOfAssign {n : ℕ} (σ : Assignment n) :
    assignOfSet (setOfAssign σ) = σ := by
  funext v
  cases h : σ v <;> simp [assignOfSet, setOfAssign, h]

/-- `assignOfSet` is injective. -/
theorem assignOfSet_injective {n : ℕ} : Function.Injective (assignOfSet (n := n)) := by
  intro S T h
  have := congrArg setOfAssign h
  simpa using this

/-- `setOfAssign` is injective. -/
theorem setOfAssign_injective {n : ℕ} : Function.Injective (setOfAssign (n := n)) := by
  intro σ τ h
  have := congrArg assignOfSet h
  simpa using this

/-- `S` is a transversal of `F` iff `assignOfSet S` satisfies every clause of `F`. -/
def IsTransversal {n : ℕ} (F : CNF n) (S : Finset (Fin n)) : Prop :=
  cnfHolds (assignOfSet S) F

/-- Decidable transversal predicate. -/
instance instDecidableIsTransversal {n : ℕ} (F : CNF n) (S : Finset (Fin n)) :
    Decidable (IsTransversal F S) := by
  unfold IsTransversal
  infer_instance

/-- `S` is a minimal transversal of `F` if `S` is a transversal and no proper subset is. -/
def IsMinimalTransversal {n : ℕ} (F : CNF n) (S : Finset (Fin n)) : Prop :=
  IsTransversal F S ∧ ∀ T ⊂ S, ¬ IsTransversal F T

/-- Decidable minimal-transversal predicate. -/
instance instDecidableIsMinimalTransversal {n : ℕ} (F : CNF n) (S : Finset (Fin n)) :
    Decidable (IsMinimalTransversal F S) := by
  unfold IsMinimalTransversal
  exact instDecidableAnd

/-- Transversal number `τ(F)`: minimum cardinality of a transversal of `F` (`0` if unsat). -/
noncomputable def tau {n : ℕ} (F : CNF n) : ℕ :=
  sInf { k : ℕ | ∃ S : Finset (Fin n), IsTransversal F S ∧ S.card = k }

/-- Every transversal has size at least `tau F`. -/
theorem tau_le_card {n : ℕ} {F : CNF n} {S : Finset (Fin n)} (hS : IsTransversal F S) :
    tau F ≤ S.card :=
  Nat.sInf_le ⟨S, hS, rfl⟩

/-- If `F` is satisfiable, some transversal of `F` has size `tau F`. -/
theorem exists_transversal_card_tau {n : ℕ} {F : CNF n} (hsat : Satisfiable F) :
    ∃ S : Finset (Fin n), IsTransversal F S ∧ S.card = tau F := by
  obtain ⟨σ, hσ⟩ := hsat
  have hne : { k : ℕ | ∃ S : Finset (Fin n), IsTransversal F S ∧ S.card = k }.Nonempty := by
    refine ⟨(setOfAssign σ).card, setOfAssign σ, ?_, rfl⟩
    unfold IsTransversal
    rwa [assignOfSet_setOfAssign]
  exact Nat.sInf_mem hne

/-- Collection `Γ(F)` of all minimum-size transversals of `F` (empty if `F` is unsat). -/
noncomputable def minTransversals {n : ℕ} (F : CNF n) : Finset (Finset (Fin n)) :=
  open Classical in
  if Satisfiable F then Finset.univ.filter fun S => IsTransversal F S ∧ S.card = tau F else ∅

/-- Membership in `minTransversals F` when `F` is satisfiable. -/
theorem mem_minTransversals_iff {n : ℕ} {F : CNF n} (hsat : Satisfiable F)
    {S : Finset (Fin n)} :
    S ∈ minTransversals F ↔ IsTransversal F S ∧ S.card = tau F := by
  classical
  simp [minTransversals, hsat]

/-- Every minimum-size transversal of `F` is a minimal transversal. -/
theorem isMinimalTransversal_of_mem_minTransversals {n : ℕ} {F : CNF n} {S : Finset (Fin n)}
    (hS : S ∈ minTransversals F) : IsMinimalTransversal F S := by
  classical
  by_cases hsat : Satisfiable F
  · rw [mem_minTransversals_iff hsat] at hS
    refine ⟨hS.1, fun T hTS hT => ?_⟩
    have h1 := tau_le_card hT
    have h2 := Finset.card_lt_card hTS
    omega
  · simp [minTransversals, hsat] at hS

/-- Collection of all minimal transversals of `F` of cardinality at most `tMax`. -/
noncomputable def minTransversalsLe {n : ℕ} (F : CNF n) (tMax : ℕ) :
    Finset (Finset (Fin n)) :=
  Finset.univ.filter fun S => IsMinimalTransversal F S ∧ S.card ≤ tMax

/-- Membership in `minTransversalsLe F tMax`. -/
theorem mem_minTransversalsLe {n : ℕ} {F : CNF n} {tMax : ℕ} {S : Finset (Fin n)} :
    S ∈ minTransversalsLe F tMax ↔ IsMinimalTransversal F S ∧ S.card ≤ tMax := by
  simp [minTransversalsLe]

/-- Every minimum-size transversal of `F` belongs to `minTransversalsLe F (tau F)`. -/
theorem minTransversals_subset_le {n : ℕ} (F : CNF n) :
    minTransversals F ⊆ minTransversalsLe F (tau F) := by
  intro S hS
  classical
  by_cases hsat : Satisfiable F
  · rw [mem_minTransversals_iff hsat] at hS
    rw [mem_minTransversalsLe]
    refine ⟨isMinimalTransversal_of_mem_minTransversals ((mem_minTransversals_iff hsat).mpr hS),
      hS.2.le⟩
  · simp [minTransversals, hsat] at hS

/-- Positive variable indices appearing in a clause `C`. -/
def posVars {n : ℕ} (C : Clause n) : Finset (Fin n) :=
  (C.filter fun l => l.val = true).image Lit.var

/-- `posVars C` has cardinality at most `C.card`. -/
theorem card_posVars_le {n : ℕ} (C : Clause n) : (posVars C).card ≤ C.card := by
  unfold posVars
  exact (Finset.card_image_le).trans (Finset.card_filter_le _ _)

/-- If `C` is unsatisfied by `assignOfSet Q`, then `posVars C` is disjoint from `Q`. -/
theorem posVars_disjoint_of_not_clauseHolds {n : ℕ} {Q : Finset (Fin n)} {C : Clause n}
    (hC : ¬ clauseHolds (assignOfSet Q) C) : Disjoint (posVars C) Q := by
  rw [Finset.disjoint_left]
  intro v hv hvQ
  unfold posVars at hv
  obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hv
  rw [Finset.mem_filter] at hl
  exact hC ⟨l, hl.1, by simp [assignOfSet, hvQ, hl.2]⟩

/-- Any transversal `Y` extending `Q` meets `posVars C` for every clause `C` unsatisfied by `Q`. -/
theorem exists_mem_posVars_of_transversal {n : ℕ} {F : CNF n} {Q Y : Finset (Fin n)}
    {C : Clause n} (hCF : C ∈ F) (hQ : ¬ clauseHolds (assignOfSet Q) C)
    (hQY : Q ⊆ Y) (hY : IsTransversal F Y) : ∃ v ∈ posVars C, v ∈ Y := by
  obtain ⟨l, hlC, hlY⟩ := hY C hCF
  cases hval : l.val with
  | true =>
      refine ⟨l.var, Finset.mem_image.mpr ⟨l, Finset.mem_filter.mpr ⟨hlC, hval⟩, rfl⟩, ?_⟩
      simpa [assignOfSet, hval] using hlY
  | false =>
      exfalso
      have hlnotY : l.var ∉ Y := by simpa [assignOfSet, hval] using hlY
      have hlnotQ : l.var ∉ Q := fun h => hlnotY (hQY h)
      exact hQ ⟨l, hlC, by simp [assignOfSet, hlnotQ, hval]⟩

/-- A formula `F` creates an empty clause `⊥` under `Q = 1` if some unsatisfied clause has no
positive literals. -/
def hasBotClause {n : ℕ} (F : CNF n) (Q : Finset (Fin n)) : Prop :=
  ∃ C ∈ F, ¬ clauseHolds (assignOfSet Q) C ∧ posVars C = ∅

/-- Decidable `hasBotClause` predicate. -/
instance instDecidableHasBotClause {n : ℕ} (F : CNF n) (Q : Finset (Fin n)) :
    Decidable (hasBotClause F Q) := by
  unfold hasBotClause
  infer_instance

/-- If `hasBotClause F Q`, no transversal of `F` can extend `Q`. -/
theorem not_transversal_of_hasBotClause {n : ℕ} {F : CNF n} {Q : Finset (Fin n)}
    (hb : hasBotClause F Q) (Y : Finset (Fin n)) (hY : IsTransversal F Y) : ¬ (Q ⊆ Y) := by
  intro hQY
  obtain ⟨C, hCF, hQ, hpos⟩ := hb
  obtain ⟨v, hv, _⟩ := exists_mem_posVars_of_transversal hCF hQ hQY hY
  rw [hpos] at hv
  exact Finset.notMem_empty v hv

/-- Negate a literal's polarity with respect to an initial assignment `α` (`y ⊕ α`). -/
def shiftLit {n : ℕ} (α : Assignment n) (l : Lit n) : Lit n :=
  ⟨l.var, xor l.val (α l.var)⟩

/-- Shifting a clause by `α`. -/
def shiftClause {n : ℕ} (α : Assignment n) (C : Clause n) : Clause n :=
  C.image (shiftLit α)

/-- Shifting a CNF formula by `α` (`G(y) = F(y ⊕ α)`). -/
def shiftCNF {n : ℕ} (α : Assignment n) (F : CNF n) : CNF n :=
  F.image (shiftClause α)

/-- `shiftLit α` preserves evaluation under XOR translation `y ↦ (fun i => xor (y i) (α i))`. -/
theorem shiftLit_eval_iff {n : ℕ} (α y : Assignment n) (l : Lit n) :
    xor (y l.var) (α l.var) = l.val ↔ y (shiftLit α l).var = (shiftLit α l).val := by
  simp only [shiftLit]
  cases y l.var <;> cases α l.var <;> cases l.val <;> decide

/-- `shiftCNF α F` preserves the `k`-CNF width bound. -/
theorem shiftCNF_kcnf {n k : ℕ} (α : Assignment n) {F : CNF n} (hF : IsKCNF k F) :
    IsKCNF k (shiftCNF α F) := by
  intro D hD
  obtain ⟨C, hCF, rfl⟩ := Finset.mem_image.mp hD
  exact (Finset.card_image_le).trans (hF C hCF)

/-- `y` satisfies `shiftCNF α F` iff `y ⊕ α` satisfies `F`. -/
theorem cnfHolds_shiftCNF_iff {n : ℕ} (α y : Assignment n) (F : CNF n) :
    cnfHolds y (shiftCNF α F) ↔ cnfHolds (fun i => xor (y i) (α i)) F := by
  constructor
  · intro hy C hCF
    have hmem : shiftClause α C ∈ shiftCNF α F := Finset.mem_image_of_mem _ hCF
    obtain ⟨l', hl', hl'eq⟩ := hy _ hmem
    obtain ⟨l, hlC, rfl⟩ := Finset.mem_image.mp hl'
    exact ⟨l, hlC, (shiftLit_eval_iff α y l).mpr hl'eq⟩
  · intro hF D hDF
    obtain ⟨C, hCF, rfl⟩ := Finset.mem_image.mp hDF
    obtain ⟨l, hlC, hleq⟩ := hF C hCF
    exact ⟨shiftLit α l, Finset.mem_image_of_mem _ hlC, (shiftLit_eval_iff α y l).mp hleq⟩

/-- Hamming distance between two Boolean assignments on `Fin n`. -/
def hammingDist {n : ℕ} (α β : Assignment n) : ℕ :=
  (Finset.univ.filter fun i => α i ≠ β i).card

/-- Hamming distance between `assignOfSet S ⊕ α` and `α` equals `S.card`. -/
theorem hammingDist_xor_assignOfSet {n : ℕ} (α : Assignment n) (S : Finset (Fin n)) :
    hammingDist (fun i => xor (assignOfSet S i) (α i)) α = S.card := by
  unfold hammingDist
  have heq : (Finset.univ.filter fun i : Fin n => xor (assignOfSet S i) (α i) ≠ α i) = S := by
    ext i
    rw [Finset.mem_filter]
    simp only [Finset.mem_univ, true_and, assignOfSet]
    by_cases hi : i ∈ S
    · cases α i <;> simp [hi]
    · cases α i <;> simp [hi]
  rw [heq]

/-- Every assignment `β` corresponds to a coordinate-flip set `S` of cardinality
`hammingDist β α`. -/
theorem exists_set_of_hammingDist {n : ℕ} (α β : Assignment n) :
    ∃ S : Finset (Fin n),
      S.card = hammingDist β α ∧ (fun i => xor (assignOfSet S i) (α i)) = β := by
  refine ⟨Finset.univ.filter fun i => β i ≠ α i, rfl, ?_⟩
  funext i
  simp only [assignOfSet, Finset.mem_filter, Finset.mem_univ, true_and]
  cases β i <;> cases α i <;> simp

/-! ## Section 2: Transversal Trees, Clause Selection, and `TreeSearch` -/

/-- Inductive `(k, X)`-tree over variables `Fin n` with `⊥`-leaves (`isBot = true`) and
valid/terminal leaves (`isBot = false`), storing node label set `Q`, degree `r`, child edge
labels `labels : Fin r → Fin n`, and child subtrees `children : Fin r → PTree n`. -/
inductive PTree (n : ℕ) where
  -- Leaf node labeled by variable set `Q` and `isBot` flag (`true` iff `⊥ ∈ Q`).
  | leaf (Q : Finset (Fin n)) (isBot : Bool) : PTree n
  -- Internal node labeled by `Q` with `r` ordered child edges `(labels i, children i)`.
  | node (Q : Finset (Fin n)) (r : ℕ) (labels : Fin r → Fin n) (children : Fin r → PTree n) :
      PTree n

/-- Label set `Q_v` at the root of a `PTree n`. -/
def PTree.rootLabel {n : ℕ} : PTree n → Finset (Fin n)
  | .leaf Q _ => Q
  | .node Q _ _ _ => Q

/-- Structural `(k, X)`-tree invariants (`Definition 10` of GPPST '24): every internal node has
`1..k` children with distinct edge labels outside `Q`, and each child adds its label to `Q`. -/
def PTree.IsKTree {n : ℕ} (k : ℕ) : PTree n → Prop
  | .leaf _ _ => True
  | .node Q r labels children =>
      1 ≤ r ∧ r ≤ k ∧
      Function.Injective labels ∧
      (∀ i : Fin r, labels i ∉ Q) ∧
      (∀ i : Fin r, (children i).rootLabel = insert (labels i) Q) ∧
      (∀ i : Fin r, PTree.IsKTree k (children i))

/-- Transversal-tree coverage invariant (`Definition 12` with depth bound `tMax`):
every minimal transversal `Y` of `F` with `|Y| ≤ tMax` extending `Q` is routed through some child,
and `⊥`-leaves admit no transversal extension. -/
def PTree.CoversMinTransversals {n : ℕ} (F : CNF n) (tMax : ℕ) : PTree n → Prop
  | .leaf Q true => ∀ Y : Finset (Fin n), IsTransversal F Y → ¬ (Q ⊆ Y)
  | .leaf Q false => Q.card ≤ tMax ∧ (Q.card = tMax ∨ IsTransversal F Q)
  | .node Q r labels children =>
      Q.card < tMax ∧ ¬ IsTransversal F Q ∧
      (∀ Y : Finset (Fin n), IsMinimalTransversal F Y → Y.card ≤ tMax → Q ⊆ Y →
        ∃ i : Fin r, labels i ∈ Y) ∧
      (∀ i : Fin r, PTree.CoversMinTransversals F tMax (children i))

/-- Independent left-to-right permutations of child nodes at every internal node of `T`. -/
inductive TreeOrder {n : ℕ} : PTree n → Type
  -- Unique trivial ordering at a leaf.
  | leaf {Q : Finset (Fin n)} {isBot : Bool} : TreeOrder (.leaf Q isBot)
  -- Permutation `perm` of `Fin r` together with recursive orderings of each child subtree.
  | node {Q : Finset (Fin n)} {r : ℕ} {labels : Fin r → Fin n} {children : Fin r → PTree n}
      (perm : Equiv.Perm (Fin r))
      (sub : ∀ i : Fin r, TreeOrder (children i)) : TreeOrder (.node Q r labels children)

private def treeOrderEquiv {n : ℕ} (Q : Finset (Fin n)) (r : ℕ) (labels : Fin r → Fin n)
    (children : Fin r → PTree n) :
    TreeOrder (.node Q r labels children) ≃
      Equiv.Perm (Fin r) × (∀ i : Fin r, TreeOrder (children i)) where
  toFun
    | .node perm sub => (perm, sub)
  invFun p := .node p.1 p.2
  left_inv | .node _ _ => rfl
  right_inv _ := rfl

private def treeOrderLeafEquiv {n : ℕ} (Q : Finset (Fin n)) (isBot : Bool) :
    TreeOrder (.leaf Q isBot) ≃ Unit where
  toFun _ := ()
  invFun _ := .leaf
  left_inv | .leaf => rfl
  right_inv _ := rfl

/-- Finite type instance for `TreeOrder T`. -/
instance instFintypeTreeOrder {n : ℕ} : ∀ (T : PTree n), Fintype (TreeOrder T)
  | .leaf Q isBot => Fintype.ofEquiv Unit (treeOrderLeafEquiv Q isBot).symm
  | .node Q r labels children =>
      let _ : ∀ i : Fin r, Fintype (TreeOrder (children i)) :=
        fun i => instFintypeTreeOrder (children i)
      Fintype.ofEquiv
        (Equiv.Perm (Fin r) × (∀ i : Fin r, TreeOrder (children i)))
        (treeOrderEquiv Q r labels children).symm

/-- `TreeOrder T` is always nonempty (`0 < Fintype.card (TreeOrder T)`). -/
theorem card_treeOrder_pos {n : ℕ} : ∀ (T : PTree n), 0 < Fintype.card (TreeOrder T)
  | .leaf Q isBot => by
      rw [Fintype.card_congr (treeOrderLeafEquiv Q isBot)]
      simp
  | .node Q r labels children => by
      let _ : ∀ i : Fin r, Fintype (TreeOrder (children i)) :=
        fun i => instFintypeTreeOrder (children i)
      rw [Fintype.card_congr (treeOrderEquiv Q r labels children), Fintype.card_prod,
        Fintype.card_pi]
      refine mul_pos Fintype.card_pos (Finset.prod_pos fun i _ => card_treeOrder_pos (children i))

/-- Variables appearing to the left of child position `pos` under permutation `perm`. -/
def leftSiblingSet {n r : ℕ} (labels : Fin r → Fin n)
    (perm : Equiv.Perm (Fin r)) (pos : Fin r) : Finset (Fin n) :=
  (Finset.univ.filter fun k : Fin r => k < pos).image fun k => labels (perm k)

/-- Membership in `leftSiblingSet`. -/
theorem mem_leftSiblingSet {n r : ℕ} {labels : Fin r → Fin n}
    {perm : Equiv.Perm (Fin r)} {pos : Fin r} {a : Fin n} :
    a ∈ leftSiblingSet labels perm pos ↔ ∃ k : Fin r, k < pos ∧ labels (perm k) = a := by
  simp [leftSiblingSet]

private theorem disjoint_leftSibling_childRoot {n k : ℕ} {Q : Finset (Fin n)} {r : ℕ}
    {labels : Fin r → Fin n} {children : Fin r → PTree n}
    (hK : PTree.IsKTree k (.node Q r labels children))
    (perm : Equiv.Perm (Fin r)) (pos : Fin r)
    (leftSet : Finset (Fin n)) (hdisj : Disjoint leftSet Q)
    (ha : labels (perm pos) ∉ leftSet) :
    Disjoint (leftSet ∪ leftSiblingSet labels perm pos) (children (perm pos)).rootLabel := by
  rcases hK with ⟨_, _, hinj, hnotQ, hroot, _⟩
  rw [hroot (perm pos), Finset.disjoint_union_left, Finset.disjoint_insert_right,
    Finset.disjoint_insert_right]
  refine ⟨⟨ha, hdisj⟩, ⟨?_, ?_⟩⟩
  · rw [mem_leftSiblingSet]
    rintro ⟨j, hjlt, hjeq⟩
    exact (ne_of_lt hjlt) (perm.injective (hinj hjeq))
  · rw [Finset.disjoint_left]
    intro x hx hxQ
    rw [mem_leftSiblingSet] at hx
    obtain ⟨j, _, rfl⟩ := hx
    exact hnotQ (perm j) hxQ

/-- `TreeSearch` traversal (`Section 3.2` of GPPST '24): prunes any child whose edge label
already appeared to the left of the path from the root (`leftSet`), outputting `Q` at valid
transversal leaves. -/
noncomputable def treeSearch {n : ℕ} (F : CNF n) :
    (T : PTree n) → TreeOrder T → Finset (Fin n) → List (Finset (Fin n))
  | .leaf Q isBot, .leaf, _ =>
      if !isBot && decide (IsTransversal F Q) then [Q] else []
  | .node _ r labels children, .node perm sub, leftSet =>
      (List.finRange r).flatMap fun pos =>
        let idx := perm pos
        let a := labels idx
        if a ∈ leftSet then []
        else treeSearch F (children idx) (sub idx) (leftSet ∪ leftSiblingSet labels perm pos)

/-- Any output `Y` of `treeSearch F T π leftSet` is a transversal of `F` disjoint from
`leftSet`, extending `T.rootLabel`, and of size at most `tMax`. -/
theorem mem_treeSearch_spec {n : ℕ} {F : CNF n} {k tMax : ℕ} :
    ∀ {T : PTree n} (_ : T.IsKTree k) (_ : T.CoversMinTransversals F tMax)
      (π : TreeOrder T) (leftSet : Finset (Fin n)),
      Disjoint leftSet T.rootLabel →
      ∀ {Y : Finset (Fin n)}, Y ∈ treeSearch F T π leftSet →
        IsTransversal F Y ∧ T.rootLabel ⊆ Y ∧ Y.card ≤ tMax ∧ Disjoint leftSet Y := by
  intro T
  induction T with
  | leaf Q isBot =>
      intro _ hC π leftSet hdisj Y hmem
      cases π
      simp only [treeSearch] at hmem
      split_ifs at hmem with hcond
      · simp only [List.mem_singleton] at hmem
        subst hmem
        simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hcond
        rcases hcond with ⟨hbot, htr⟩
        subst hbot
        exact ⟨htr, Finset.Subset.rfl, hC.1, hdisj⟩
      · simp at hmem
  | node Q r labels children ih =>
      intro hK hC π leftSet hdisj Y hmem
      cases π with
      | node perm sub =>
          have hK' := hK
          rcases hK with ⟨_, _, _, _, hroot, hKsub⟩
          rcases hC with ⟨_, _, _, hCsub⟩
          simp only [treeSearch, List.mem_flatMap, List.mem_finRange, true_and] at hmem
          obtain ⟨pos, hpos⟩ := hmem
          split_ifs at hpos with ha
          · simp at hpos
          · have hdisj_sub := disjoint_leftSibling_childRoot hK' perm pos leftSet hdisj ha
            obtain ⟨htr, hsubY, hcard, hdisjY⟩ :=
              ih (perm pos) (hKsub _) (hCsub _) (sub (perm pos)) _ hdisj_sub hpos
            refine ⟨htr, ?_, hcard, ?_⟩
            · exact Finset.Subset.trans (hroot (perm pos) ▸ Finset.subset_insert _ _) hsubY
            · exact Disjoint.mono_left Finset.subset_union_left hdisjY

/-- `treeSearch` never outputs duplicates (`List.Nodup`) on any valid `(k, X)`-tree. -/
theorem treeSearch_nodup {n : ℕ} {F : CNF n} {k tMax : ℕ} :
    ∀ {T : PTree n} (_ : T.IsKTree k) (_ : T.CoversMinTransversals F tMax)
      (π : TreeOrder T) (leftSet : Finset (Fin n)),
      Disjoint leftSet T.rootLabel →
      (treeSearch F T π leftSet).Nodup := by
  intro T
  induction T with
  | leaf Q isBot =>
      intro _ _ π leftSet _
      cases π
      simp only [treeSearch]
      split_ifs <;> simp
  | node Q r labels children ih =>
      intro hK hC π leftSet hdisj
      cases π with
      | node perm sub =>
          have hK' := hK
          rcases hK with ⟨_, _, _, _, hroot, hKsub⟩
          rcases hC with ⟨_, _, _, hCsub⟩
          simp only [treeSearch]
          rw [List.nodup_flatMap]
          refine ⟨fun pos _ => ?_, ?_⟩
          · split_ifs with ha
            · exact List.nodup_nil
            · exact ih (perm pos) (hKsub _) (hCsub _) (sub (perm pos)) _
                (disjoint_leftSibling_childRoot hK' perm pos leftSet hdisj ha)
          · refine List.Pairwise.imp ?_ (List.nodup_finRange r)
            intro pos₁ pos₂ hne Y hY₁ hY₂
            suffices haux : ∀ p₁ p₂ : Fin r, p₁ < p₂ →
                Y ∈ (if labels (perm p₁) ∈ leftSet then []
                  else treeSearch F (children (perm p₁)) (sub (perm p₁))
                    (leftSet ∪ leftSiblingSet labels perm p₁)) →
                Y ∈ (if labels (perm p₂) ∈ leftSet then []
                  else treeSearch F (children (perm p₂)) (sub (perm p₂))
                    (leftSet ∪ leftSiblingSet labels perm p₂)) →
                False by
              rcases lt_or_gt_of_ne hne with hlt | hlt
              · exact haux pos₁ pos₂ hlt hY₁ hY₂
              · exact haux pos₂ pos₁ hlt hY₂ hY₁
            intro p₁ p₂ hlt h₁ h₂
            split_ifs at h₁ with ha₁
            · simp at h₁
            · split_ifs at h₂ with ha₂
              · simp at h₂
              · have hspec₁ := mem_treeSearch_spec (hKsub (perm p₁)) (hCsub (perm p₁))
                  (sub (perm p₁)) _ (disjoint_leftSibling_childRoot hK' perm p₁ leftSet hdisj ha₁) h₁
                have hspec₂ := mem_treeSearch_spec (hKsub (perm p₂)) (hCsub (perm p₂))
                  (sub (perm p₂)) _ (disjoint_leftSibling_childRoot hK' perm p₂ leftSet hdisj ha₂) h₂
                have hinY : labels (perm p₁) ∈ Y := by
                  have hsub := hspec₁.2.1
                  rw [hroot (perm p₁)] at hsub
                  exact hsub (Finset.mem_insert_self _ _)
                have hnotY : labels (perm p₁) ∉ Y := by
                  have hd := hspec₂.2.2.2
                  rw [Finset.disjoint_left] at hd
                  exact hd (Finset.subset_union_right (mem_leftSiblingSet.mpr ⟨p₁, hlt, rfl⟩))
                exact hnotY hinY

/-- Completeness of `treeSearch` (`Fact 16` of GPPST '24): every minimal transversal `Y` of
cardinality at most `tMax` extending `T.rootLabel` and disjoint from `leftSet` is output by
`treeSearch F T π leftSet`. -/
theorem mem_treeSearch_of_isMinimalTransversal {n : ℕ} {F : CNF n} {k tMax : ℕ} :
    ∀ {T : PTree n} (_ : T.IsKTree k) (_ : T.CoversMinTransversals F tMax)
      (π : TreeOrder T) (leftSet : Finset (Fin n)),
      ∀ {Y : Finset (Fin n)}, IsMinimalTransversal F Y → Y.card ≤ tMax →
        T.rootLabel ⊆ Y → Disjoint leftSet Y →
        Y ∈ treeSearch F T π leftSet := by
  intro T
  induction T with
  | leaf Q isBot =>
      intro _ hC π leftSet Y hY hYcard hQY _
      cases π
      simp only [treeSearch]
      cases isBot with
      | true => exact absurd hQY (hC Y hY.1)
      | false =>
          have hQeqY : Q = Y := by
            rcases hC.2 with hcard | htr
            · exact Finset.eq_of_subset_of_card_le hQY (by omega)
            · by_contra hne
              exact hY.2 Q (Finset.ssubset_iff_subset_ne.mpr ⟨hQY, hne⟩) htr
          subst hQeqY
          simp [hY.1]
  | node Q r labels children ih =>
      intro hK hC π leftSet Y hY hYcard hQY hdisj
      cases π with
      | node perm sub =>
          rcases hK with ⟨_, _, _, _, hroot, hKsub⟩
          rcases hC with ⟨_, _, hcov, hCsub⟩
          obtain ⟨i₀, hi₀_Y⟩ := hcov Y hY hYcard hQY
          let S : Finset (Fin r) := Finset.univ.filter fun pos => labels (perm pos) ∈ Y
          have hS : S.Nonempty := by
            refine ⟨perm.symm i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
            simpa using hi₀_Y
          let pos := S.min' hS
          have hpos_Y : labels (perm pos) ∈ Y := (Finset.mem_filter.mp (Finset.min'_mem S hS)).2
          have hnot_left : labels (perm pos) ∉ leftSet :=
            Finset.disjoint_right.mp hdisj hpos_Y
          have hdisj_sub : Disjoint (leftSet ∪ leftSiblingSet labels perm pos) Y := by
            rw [Finset.disjoint_union_left]
            refine ⟨hdisj, ?_⟩
            rw [Finset.disjoint_left]
            intro x hx hxY
            rw [mem_leftSiblingSet] at hx
            obtain ⟨j, hjlt, rfl⟩ := hx
            have hjS : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxY⟩
            exact absurd (Finset.min'_le S j hjS) (not_le_of_gt hjlt)
          have hsub_QY : (children (perm pos)).rootLabel ⊆ Y := by
            rw [hroot (perm pos)]
            exact Finset.insert_subset_iff.mpr ⟨hpos_Y, hQY⟩
          simp only [treeSearch, List.mem_flatMap, List.mem_finRange, true_and]
          refine ⟨pos, ?_⟩
          simp only [hnot_left, ↓reduceIte]
          exact ih (perm pos) (hKsub _) (hCsub _) (sub (perm pos)) _ hY hYcard hsub_QY hdisj_sub

/-- Every minimal transversal of cardinality `≤ tMax` appears in `treeSearch F T π ∅` when
`T.rootLabel = ∅`, bounding `(minTransversalsLe F tMax).card` by `(treeSearch F T π ∅).length`. -/
theorem card_minTransversalsLe_le_treeSearch_length {n k tMax : ℕ} {F : CNF n} {T : PTree n}
    (hK : T.IsKTree k) (hC : T.CoversMinTransversals F tMax) (hroot : T.rootLabel = ∅)
    (π : TreeOrder T) :
    (minTransversalsLe F tMax).card ≤ (treeSearch F T π ∅).length := by
  have hsub : minTransversalsLe F tMax ⊆ (treeSearch F T π ∅).toFinset := by
    intro Y hY
    rw [mem_minTransversalsLe] at hY
    rw [List.mem_toFinset]
    exact mem_treeSearch_of_isMinimalTransversal hK hC π ∅ hY.1 hY.2
      (hroot ▸ Finset.empty_subset Y) (Finset.disjoint_empty_left Y)
  exact (Finset.card_le_card hsub).trans (List.toFinset_card_le _)

/-- A valid clause selector for `F` with fan-in bound `k` always returns `posVars C` for an
unsatisfied clause `C ∈ F` whenever `Q` is neither a transversal nor `hasBotClause`. -/
def ValidSelector {n : ℕ} (F : CNF n) (k : ℕ)
    (sel : Finset (Fin n) → List (Finset (Fin n)) → Finset (Fin n)) : Prop :=
  ∀ (Q : Finset (Fin n)) (hist : List (Finset (Fin n))),
    ¬ IsTransversal F Q → ¬ hasBotClause F Q →
    ∃ C ∈ F, ¬ clauseHolds (assignOfSet Q) C ∧ sel Q hist = posVars C ∧ (posVars C).card ≤ k

/-- Deterministic list enumeration of a `Finset (Fin n)` ordered by `Fin n`. -/
def finsetToSortedList {n : ℕ} (S : Finset (Fin n)) : List (Fin n) :=
  (List.finRange n).filter fun v => decide (v ∈ S)

private theorem finsetToSortedList_nodup {n : ℕ} (S : Finset (Fin n)) :
    (finsetToSortedList S).Nodup :=
  (List.nodup_finRange n).filter _

private theorem mem_finsetToSortedList {n : ℕ} (S : Finset (Fin n)) (v : Fin n) :
    v ∈ finsetToSortedList S ↔ v ∈ S := by
  simp [finsetToSortedList]

private theorem length_finsetToSortedList {n : ℕ} (S : Finset (Fin n)) :
    (finsetToSortedList S).length = S.card := by
  rw [← List.toFinset_card_of_nodup (finsetToSortedList_nodup S)]
  congr 1
  ext v
  rw [List.mem_toFinset, mem_finsetToSortedList]

/-- Helper constructing a `(k, X)`-tree recursively from `(Q, hist)` using selector `sel`. -/
noncomputable def buildTreeAux {n : ℕ} (F : CNF n) (tMax : ℕ)
    (sel : Finset (Fin n) → List (Finset (Fin n)) → Finset (Fin n)) :
    ℕ → Finset (Fin n) → List (Finset (Fin n)) → PTree n
  | 0, Q, _ => .leaf Q false
  | fuel + 1, Q, hist =>
      if _ : IsTransversal F Q then .leaf Q false
      else if _ : hasBotClause F Q then .leaf Q true
      else if _ : Q.card < tMax then
        let S := sel Q hist
        let labs := finsetToSortedList S
        let hist' := hist ++ [S]
        .node Q labs.length (fun i => labs[i]) fun i =>
          let Q' := insert labs[i] Q
          if hasBotClause F Q' then .leaf Q' true else buildTreeAux F tMax sel fuel Q' hist'
      else .leaf Q false

/-- Constructive transversal tree rooted at `∅` up to depth `tMax`. -/
noncomputable def buildTree {n : ℕ} (F : CNF n) (tMax : ℕ)
    (sel : Finset (Fin n) → List (Finset (Fin n)) → Finset (Fin n)) : PTree n :=
  if hasBotClause F ∅ then .leaf ∅ true else buildTreeAux F tMax sel tMax ∅ []

private theorem buildTreeAux_rootLabel {n : ℕ} (F : CNF n) (tMax : ℕ)
    (sel : Finset (Fin n) → List (Finset (Fin n)) → Finset (Fin n)) :
    ∀ (fuel : ℕ) (Q : Finset (Fin n)) (hist : List (Finset (Fin n))),
      (buildTreeAux F tMax sel fuel Q hist).rootLabel = Q := by
  intro fuel
  cases fuel with
  | zero => intro Q hist; rfl
  | succ fuel =>
      intro Q hist
      unfold buildTreeAux
      split_ifs <;> rfl

private theorem buildTreeAux_succ {n : ℕ} (F : CNF n) (tMax : ℕ)
    (sel : Finset (Fin n) → List (Finset (Fin n)) → Finset (Fin n))
    (fuel : ℕ) (Q : Finset (Fin n)) (hist : List (Finset (Fin n))) :
    buildTreeAux F tMax sel (fuel + 1) Q hist =
      if _ : IsTransversal F Q then .leaf Q false
      else if _ : hasBotClause F Q then .leaf Q true
      else if _ : Q.card < tMax then
        let S := sel Q hist
        let labs := finsetToSortedList S
        let hist' := hist ++ [S]
        .node Q labs.length (fun i => labs[i]) fun i =>
          let Q' := insert labs[i] Q
          if hasBotClause F Q' then .leaf Q' true else buildTreeAux F tMax sel fuel Q' hist'
      else .leaf Q false := rfl

/-- `buildTreeAux` satisfies `IsKTree k` whenever `sel` is a `ValidSelector F k`. -/
theorem buildTreeAux_isKTree {n k : ℕ} {F : CNF n} (tMax : ℕ)
    {sel : Finset (Fin n) → List (Finset (Fin n)) → Finset (Fin n)}
    (hsel : ValidSelector F k sel) :
    ∀ (fuel : ℕ) (Q : Finset (Fin n)) (hist : List (Finset (Fin n))),
      (buildTreeAux F tMax sel fuel Q hist).IsKTree k := by
  intro fuel
  induction fuel with
  | zero => intro Q hist; simp [buildTreeAux, PTree.IsKTree]
  | succ fuel ih =>
      intro Q hist
      unfold buildTreeAux
      split_ifs with hT hB hlt
      · simp [PTree.IsKTree]
      · simp [PTree.IsKTree]
      · obtain ⟨C, hCF, hQ, hS, hcard⟩ := hsel Q hist hT hB
        have hSpos : (sel Q hist).Nonempty := by
          by_contra hne
          rw [Finset.not_nonempty_iff_eq_empty] at hne
          exact hB ⟨C, hCF, hQ, hS ▸ hne⟩
        have hdisj : Disjoint (sel Q hist) Q := hS ▸ posVars_disjoint_of_not_clauseHolds hQ
        simp only [PTree.IsKTree]
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
        · simpa [length_finsetToSortedList] using hSpos.card_pos
        · simpa [length_finsetToSortedList, hS] using hcard
        · intro i j heq
          have hnod := finsetToSortedList_nodup (sel Q hist)
          rw [List.nodup_iff_injective_getElem] at hnod
          exact hnod heq
        · intro i
          have hmem : (finsetToSortedList (sel Q hist))[i] ∈ sel Q hist :=
            (mem_finsetToSortedList _ _).mp (List.getElem_mem i.isLt)
          exact Finset.disjoint_left.mp hdisj hmem
        · intro i
          split_ifs
          · rfl
          · exact buildTreeAux_rootLabel F tMax sel fuel _ _
        · intro i
          split_ifs
          · simp [PTree.IsKTree]
          · exact ih _ _
      · simp [PTree.IsKTree]

/-- `buildTreeAux` covers all minimal transversals of size `≤ tMax` when `Q.card + fuel = tMax`
and `¬ hasBotClause F Q`. -/
theorem buildTreeAux_covers {n k : ℕ} {F : CNF n} (tMax : ℕ)
    {sel : Finset (Fin n) → List (Finset (Fin n)) → Finset (Fin n)}
    (hsel : ValidSelector F k sel) :
    ∀ (fuel : ℕ) (Q : Finset (Fin n)) (hist : List (Finset (Fin n))),
      Q.card + fuel = tMax → ¬ hasBotClause F Q →
      (buildTreeAux F tMax sel fuel Q hist).CoversMinTransversals F tMax := by
  intro fuel
  induction fuel with
  | zero =>
      intro Q hist hsum _
      simp only [buildTreeAux, PTree.CoversMinTransversals]
      exact ⟨by omega, Or.inl (by omega)⟩
  | succ fuel ih =>
      intro Q hist hsum hnbot
      by_cases hT : IsTransversal F Q
      · rw [show buildTreeAux F tMax sel (fuel + 1) Q hist = .leaf Q false by
          rw [buildTreeAux_succ]; simp [hT]]
        simp only [PTree.CoversMinTransversals]
        exact ⟨by omega, Or.inr hT⟩
      · by_cases hB : hasBotClause F Q
        · exact absurd hB hnbot
        · by_cases hlt : Q.card < tMax
          · rw [show buildTreeAux F tMax sel (fuel + 1) Q hist =
                .node Q (finsetToSortedList (sel Q hist)).length
                  (fun i => (finsetToSortedList (sel Q hist))[i]) (fun i =>
                    let Q' := insert (finsetToSortedList (sel Q hist))[i] Q
                    if hasBotClause F Q' then .leaf Q' true
                    else buildTreeAux F tMax sel fuel Q' (hist ++ [sel Q hist])) by
              rw [buildTreeAux_succ]; simp [hT, hB, hlt]]
            simp only [PTree.CoversMinTransversals]
            obtain ⟨C, hCF, hQ, hS, _⟩ := hsel Q hist hT hB
            have hdisj : Disjoint (sel Q hist) Q := hS ▸ posVars_disjoint_of_not_clauseHolds hQ
            refine ⟨hlt, hT, ?_, ?_⟩
            · intro Y hY _ hQY
              obtain ⟨v, hv, hvY⟩ := exists_mem_posVars_of_transversal hCF hQ hQY hY.1
              rw [← hS] at hv
              have hv_mem := (mem_finsetToSortedList (sel Q hist) v).mpr hv
              obtain ⟨idx, hidx, hveq⟩ := List.mem_iff_getElem.mp hv_mem
              exact ⟨⟨idx, hidx⟩, hveq ▸ hvY⟩
            · intro i
              have hmem : (finsetToSortedList (sel Q hist))[i] ∈ sel Q hist :=
                (mem_finsetToSortedList _ _).mp (List.getElem_mem i.isLt)
              have haQ : (finsetToSortedList (sel Q hist))[i] ∉ Q :=
                Finset.disjoint_left.mp hdisj hmem
              split_ifs with hb'
              · exact not_transversal_of_hasBotClause hb'
              · refine ih _ _ ?_ hb'
                rw [Finset.card_insert_of_notMem haQ]
                omega
          · rw [show buildTreeAux F tMax sel (fuel + 1) Q hist = .leaf Q false by
              rw [buildTreeAux_succ]; simp [hT, hB, hlt]]
            simp only [PTree.CoversMinTransversals]
            exact ⟨by omega, Or.inl (by omega)⟩

/-- `buildTree` produces a valid `(k, X)`-tree covering all minimal transversals of size
`≤ tMax` with `rootLabel = ∅`. -/
theorem buildTree_spec {n k : ℕ} {F : CNF n} (tMax : ℕ)
    {sel : Finset (Fin n) → List (Finset (Fin n)) → Finset (Fin n)}
    (hsel : ValidSelector F k sel) :
    let T := buildTree F tMax sel
    T.IsKTree k ∧ T.CoversMinTransversals F tMax ∧ T.rootLabel = ∅ := by
  dsimp only
  unfold buildTree
  split_ifs with hb
  · refine ⟨by simp [PTree.IsKTree], not_transversal_of_hasBotClause hb, rfl⟩
  · refine ⟨buildTreeAux_isKTree tMax hsel tMax ∅ [],
      buildTreeAux_covers tMax hsel tMax ∅ [] (by simp) hb,
      buildTreeAux_rootLabel F tMax sel tMax ∅ []⟩

/-- Positive monotone width-3 variable subsets appearing as clauses in `F`. -/
def mono3Sets {n : ℕ} (F : CNF n) : Finset (Finset (Fin n)) :=
  (F.filter fun C => decide (C.card = 3 ∧ ∀ l ∈ C, l.val = true)).image (fun C => C.image Lit.var)

/-- Every `S ∈ mono3Sets F` has cardinality `3` and its positive clause belongs to `F`. -/
theorem mem_mono3Sets_spec {n : ℕ} {F : CNF n} {S : Finset (Fin n)} (hS : S ∈ mono3Sets F) :
    S.card = 3 ∧ S.image (fun v => (⟨v, true⟩ : Lit n)) ∈ F := by
  unfold mono3Sets at hS
  obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hS
  rw [Finset.mem_filter, decide_eq_true_eq] at hC
  rcases hC with ⟨hCF, hcard, hpos⟩
  have hinj : Set.InjOn Lit.var (C : Set (Lit n)) := by
    intro l₁ hl₁ l₂ hl₂ heq
    cases l₁; cases l₂
    simp only at heq
    have hv₁ := hpos _ hl₁
    have hv₂ := hpos _ hl₂
    subst heq hv₁ hv₂
    rfl
  have himg : (C.image Lit.var).image (fun v => (⟨v, true⟩ : Lit n)) = C := by
    ext l
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨v, ⟨l', hl', rfl⟩, rfl⟩
      have hv := hpos l' hl'
      rcases l' with ⟨var, val⟩
      simp only at hv
      subst hv
      exact hl'
    · intro hl
      refine ⟨l.var, ⟨l, hl, rfl⟩, ?_⟩
      have hv := hpos l hl
      rcases l with ⟨var, val⟩
      simp only at hv
      subst hv
      rfl
  rw [Finset.card_image_of_injOn hinj, hcard, himg]
  exact ⟨rfl, hCF⟩

/-- Any monotone width-3 clause `C ∈ F` gives `C.image Lit.var ∈ mono3Sets F`. -/
theorem mem_mono3Sets_of_clause {n : ℕ} {F : CNF n} {C : Clause n}
    (hCF : C ∈ F) (hcard : C.card = 3) (hpos : ∀ l ∈ C, l.val = true) :
    C.image Lit.var ∈ mono3Sets F :=
  Finset.mem_image.mpr ⟨C, Finset.mem_filter.mpr ⟨hCF, decide_eq_true ⟨hcard, hpos⟩⟩, rfl⟩

/-- Maximal pairwise-disjoint collection of monotone width-3 clauses (`Fact 37` of GPPST '24). -/
noncomputable def maximalMono3Disjoint {n : ℕ} (F : CNF n) : List (Finset (Fin n)) :=
  open Classical in
  let valid := (mono3Sets F).powerset.filter fun P =>
    ∀ A ∈ P, ∀ B ∈ P, A ≠ B → Disjoint A B
  have hne : valid.Nonempty :=
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), by simp⟩⟩
  (valid.exists_max_image Finset.card hne).choose.toList

/-- Specification of `maximalMono3Disjoint F` (`Fact 37`): pairwise disjoint 3-element clauses of
`F` such that every `S ∈ mono3Sets F` meets their union `XD`. -/
theorem maximalMono3Disjoint_spec {n : ℕ} (F : CNF n) :
    let D := maximalMono3Disjoint F
    let XD := D.foldl (· ∪ ·) ∅
    (∀ S ∈ D, S.card = 3 ∧ S.image (fun v => (⟨v, true⟩ : Lit n)) ∈ F) ∧
    D.Pairwise Disjoint ∧
    (∀ S ∈ mono3Sets F, (S ∩ XD).Nonempty) ∧
    3 * D.length ≤ n := by
  classical
  dsimp only [maximalMono3Disjoint]
  set valid := (mono3Sets F).powerset.filter fun P =>
    ∀ A ∈ P, ∀ B ∈ P, A ≠ B → Disjoint A B
  have hne : valid.Nonempty :=
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), by simp⟩⟩
  set P := (valid.exists_max_image Finset.card hne).choose
  have hPspec := (valid.exists_max_image Finset.card hne).choose_spec
  have hPmem := Finset.mem_filter.mp hPspec.1
  have hPsub : P ⊆ mono3Sets F := Finset.mem_powerset.mp hPmem.1
  have hPdisj : ∀ A ∈ P, ∀ B ∈ P, A ≠ B → Disjoint A B := hPmem.2
  have hPmax : ∀ Q ∈ valid, Q.card ≤ P.card := hPspec.2
  set D := P.toList
  have hD_nodup : D.Nodup := Finset.nodup_toList P
  have hD_mem : ∀ S, S ∈ D ↔ S ∈ P := fun S => Finset.mem_toList
  have hD_card : D.length = P.card := Finset.length_toList P
  have hXD_eq : D.foldl (· ∪ ·) ∅ = P.biUnion id := by
    have hfold : ∀ (L : List (Finset (Fin n))) (acc : Finset (Fin n)),
        L.foldl (· ∪ ·) acc = acc ∪ L.toFinset.biUnion id := by
      intro L
      induction L with
      | nil => intro acc; simp
      | cons a t ih =>
          intro acc
          simp only [List.foldl_cons, ih, List.toFinset_cons, Finset.biUnion_insert, id_eq]
          ext x
          simp only [Finset.mem_union]
          tauto
    have hto : D.toFinset = P := by
      ext S
      simp [D]
    rw [hfold, Finset.empty_union, hto]
  have h1 : ∀ S ∈ D, S.card = 3 ∧ S.image (fun v => (⟨v, true⟩ : Lit n)) ∈ F := by
    intro S hS
    exact mem_mono3Sets_spec (hPsub ((hD_mem S).mp hS))
  have h2 : D.Pairwise Disjoint := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    have hne_el : D[i] ≠ D[j] := hD_nodup.getElem_inj_iff.ne.mpr (Nat.ne_of_lt hij)
    exact hPdisj D[i] ((hD_mem _).mp (List.getElem_mem hi))
      D[j] ((hD_mem _).mp (List.getElem_mem hj)) hne_el
  have h3 : ∀ S ∈ mono3Sets F, (S ∩ D.foldl (· ∪ ·) ∅).Nonempty := by
    intro S hS
    rw [hXD_eq]
    by_contra hdisj
    rw [Finset.not_nonempty_iff_eq_empty, ← Finset.disjoint_iff_inter_eq_empty] at hdisj
    have hS3 := (mem_mono3Sets_spec hS).1
    have hS_not_P : S ∉ P := by
      intro hSP
      have hinter := Finset.disjoint_left.mp hdisj
      obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
      exact hinter hv (Finset.mem_biUnion.mpr ⟨S, hSP, hv⟩)
    have hins_valid : insert S P ∈ valid := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.insert_subset_iff.mpr ⟨hS, hPsub⟩),
        fun A hA B hB hAB => ?_⟩
      rcases Finset.mem_insert.mp hA with rfl | hAP <;> rcases Finset.mem_insert.mp hB with rfl | hBP
      · exact absurd rfl hAB
      · exact Disjoint.mono_right (Finset.subset_biUnion_of_mem id hBP) hdisj
      · exact (Disjoint.mono_right (Finset.subset_biUnion_of_mem id hAP) hdisj).symm
      · exact hPdisj A hAP B hBP hAB
    have hcard_le := hPmax (insert S P) hins_valid
    rw [Finset.card_insert_of_notMem hS_not_P] at hcard_le
    omega
  have h4 : 3 * D.length ≤ n := by
    have hbi : (P.biUnion id).card = ∑ S ∈ P, S.card := by
      apply Finset.card_biUnion
      intro A hA B hB hAB
      exact hPdisj A hA B hB hAB
    have hsum : ∑ S ∈ P, S.card = 3 * P.card := by
      have hconst : ∀ S ∈ P, S.card = 3 := fun S hS => (mem_mono3Sets_spec (hPsub hS)).1
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, mul_comm]
    have hle : (P.biUnion id).card ≤ n := (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
    rw [hD_card]
    omega
  exact ⟨h1, h2, h3, h4⟩

/-! ## Section 3: Survival Probability, Global Shoot Invariant, and Double Markings -/

/-- Root-to-leaf path in `T : PTree n`, recording the child index taken at each internal node. -/
inductive LeafPath {n : ℕ} : PTree n → Type
  -- Terminal path at a leaf.
  | leaf {Q : Finset (Fin n)} {isBot : Bool} : LeafPath (.leaf Q isBot)
  -- Step along child `i` followed by `rest` in `children i`.
  | step {Q : Finset (Fin n)} {r : ℕ} {labels : Fin r → Fin n} {children : Fin r → PTree n}
      (i : Fin r) (rest : LeafPath (children i)) : LeafPath (.node Q r labels children)

private def leafPathLeafEquiv {n : ℕ} (Q : Finset (Fin n)) (isBot : Bool) :
    LeafPath (.leaf Q isBot) ≃ Unit where
  toFun _ := ()
  invFun _ := .leaf
  left_inv | .leaf => rfl
  right_inv _ := rfl

private def leafPathNodeEquiv {n : ℕ} (Q : Finset (Fin n)) (r : ℕ) (labels : Fin r → Fin n)
    (children : Fin r → PTree n) :
    LeafPath (.node Q r labels children) ≃ Σ i : Fin r, LeafPath (children i) where
  toFun
    | .step i rest => ⟨i, rest⟩
  invFun p := .step p.1 p.2
  left_inv | .step _ _ => rfl
  right_inv _ := rfl

/-- Finite type instance for `LeafPath T`. -/
instance instFintypeLeafPath {n : ℕ} : ∀ (T : PTree n), Fintype (LeafPath T)
  | .leaf Q isBot => Fintype.ofEquiv Unit (leafPathLeafEquiv Q isBot).symm
  | .node Q r labels children =>
      let _ : ∀ i : Fin r, Fintype (LeafPath (children i)) :=
        fun i => instFintypeLeafPath (children i)
      Fintype.ofEquiv (Σ i : Fin r, LeafPath (children i))
        (leafPathNodeEquiv Q r labels children).symm

/-- Set of edge labels appearing along a `LeafPath`. -/
def LeafPath.labels {n : ℕ} : ∀ {T : PTree n}, LeafPath T → Finset (Fin n)
  | .leaf _ _, .leaf => ∅
  | .node _ _ labels _, .step i rest => insert (labels i) rest.labels

/-- Every label on a path in an `IsKTree` avoids the root label `T.rootLabel`. -/
theorem LeafPath.labels_disjoint_root {n k : ℕ} :
    ∀ {T : PTree n} (_ : T.IsKTree k) (p : LeafPath T), Disjoint p.labels T.rootLabel
  | .leaf _ _, _, .leaf => Finset.disjoint_empty_left _
  | .node _ _ labels _, hK, .step i rest => by
      rcases hK with ⟨_, _, _, hnotQ, hroot, hKsub⟩
      have hrest := LeafPath.labels_disjoint_root (hKsub i) rest
      rw [hroot i, Finset.disjoint_insert_right] at hrest
      rw [LeafPath.labels, Finset.disjoint_insert_left]
      exact ⟨hnotQ i, hrest.2⟩

/-- In an `IsKTree`, the edge label `labels i` never recurs in `rest.labels`. -/
theorem LeafPath.notMem_rest_labels {n k r : ℕ} {Q : Finset (Fin n)}
    {labels : Fin r → Fin n} {children : Fin r → PTree n}
    (hK : PTree.IsKTree k (.node Q r labels children)) (i : Fin r) (rest : LeafPath (children i)) :
    labels i ∉ rest.labels := by
  rcases hK with ⟨_, _, _, _, hroot, hKsub⟩
  have hdisj := LeafPath.labels_disjoint_root (hKsub i) rest
  rw [hroot i, Finset.disjoint_insert_right] at hdisj
  exact hdisj.1

/-- Boolean test whether `LeafPath p` survives `treeSearch` pruning under ordering `π` starting
with `leftSet`. -/
def survivesAux {n : ℕ} :
    ∀ {T : PTree n}, TreeOrder T → Finset (Fin n) → LeafPath T → Bool
  | .leaf _ _, .leaf, _, .leaf => true
  | .node _ _ labels _, .node perm sub, leftSet, .step i rest =>
      let a := labels i
      let pos := perm.symm i
      if a ∈ leftSet then false
      else survivesAux (sub i) (leftSet ∪ leftSiblingSet labels perm pos) rest

private theorem sum_map_finRange {r : ℕ} (f : Fin r → ℕ) :
    (List.map f (List.finRange r)).sum = ∑ i : Fin r, f i := by
  induction r with
  | zero => simp
  | succ r ih =>
      rw [List.finRange_succ, List.map_cons, List.sum_cons, Fin.sum_univ_succ]
      simp only [List.map_map, Function.comp_def] at *
      rw [ih]

/-- Number of elements returned by `treeSearch F T π leftSet` is at most the number of
surviving `LeafPath`s. -/
theorem treeSearch_length_le_survives {n : ℕ} (F : CNF n) :
    ∀ {T : PTree n} (π : TreeOrder T) (leftSet : Finset (Fin n)),
      (treeSearch F T π leftSet).length ≤
        (Finset.univ.filter fun p : LeafPath T => survivesAux π leftSet p = true).card := by
  intro T
  induction T with
  | leaf Q isBot =>
      intro π leftSet
      cases π
      simp only [treeSearch]
      have hcard1 : (Finset.univ.filter fun p : LeafPath (.leaf Q isBot) =>
          survivesAux TreeOrder.leaf leftSet p = true).card = 1 := by
        have huniv : (Finset.univ.filter fun p : LeafPath (.leaf Q isBot) =>
            survivesAux TreeOrder.leaf leftSet p = true) = Finset.univ := by
          ext p; cases p; simp [survivesAux]
        rw [huniv, Finset.card_univ, Fintype.card_congr (leafPathLeafEquiv Q isBot)]
        simp
      rw [hcard1]
      split_ifs <;> simp
  | node Q r labels children ih =>
      intro π leftSet
      cases π with
      | node perm sub =>
          simp only [treeSearch, List.length_flatMap]
          have hsum_eq : (List.map (fun pos : Fin r =>
              (if labels (perm pos) ∈ leftSet then []
               else treeSearch F (children (perm pos)) (sub (perm pos))
                 (leftSet ∪ leftSiblingSet labels perm pos)).length) (List.finRange r)).sum =
              ∑ i : Fin r,
                (if labels i ∈ leftSet then 0
                 else (treeSearch F (children i) (sub i)
                   (leftSet ∪ leftSiblingSet labels perm (perm.symm i))).length) := by
            rw [sum_map_finRange]
            refine Eq.trans ?_ (Equiv.sum_comp perm (fun i : Fin r =>
              if labels i ∈ leftSet then 0
              else (treeSearch F (children i) (sub i)
                (leftSet ∪ leftSiblingSet labels perm (perm.symm i))).length))
            refine Finset.sum_congr rfl fun pos _ => ?_
            simp only [Equiv.symm_apply_apply]
            split_ifs <;> simp
          let _ : ∀ i : Fin r, Fintype (LeafPath (children i)) :=
            fun i => instFintypeLeafPath (children i)
          have hcard_eq : (Finset.univ.filter fun p : LeafPath (.node Q r labels children) =>
              survivesAux (.node perm sub) leftSet p = true).card =
              ∑ i : Fin r, if labels i ∈ leftSet then 0
                else (Finset.univ.filter fun rest : LeafPath (children i) =>
                  survivesAux (sub i)
                    (leftSet ∪ leftSiblingSet labels perm (perm.symm i)) rest = true).card := by
            rw [Finset.card_filter, Fintype.sum_equiv (leafPathNodeEquiv Q r labels children)
              (fun p => if survivesAux (.node perm sub) leftSet p = true then 1 else 0)
              (fun p => if (if labels p.1 ∈ leftSet then false
                else survivesAux (sub p.1)
                  (leftSet ∪ leftSiblingSet labels perm (perm.symm p.1)) p.2) = true then 1 else 0)
              (fun p => by cases p; rfl)]
            rw [Fintype.sum_sigma]
            refine Finset.sum_congr rfl fun i _ => ?_
            by_cases ha : labels i ∈ leftSet
            · simp [ha]
            · rw [Finset.card_filter]
              simp only [ha, ↓reduceIte]
          rw [hsum_eq, hcard_eq]
          refine Finset.sum_le_sum fun i _ => ?_
          split_ifs with ha
          · simp
          · exact ih i (sub i) (leftSet ∪ leftSiblingSet labels perm (perm.symm i))

/-- Equivalence characterizing `survivesAux π leftSet p = true` in terms of `leftSet`
disjointness and `survivesAux π ∅ p = true`. -/
theorem survivesAux_iff {n : ℕ} :
    ∀ {T : PTree n} (π : TreeOrder T) (leftSet : Finset (Fin n)) (p : LeafPath T),
      survivesAux π leftSet p = true ↔
        Disjoint leftSet p.labels ∧ survivesAux π ∅ p = true := by
  intro T
  induction T with
  | leaf Q isBot =>
      intro π leftSet p
      cases π; cases p
      simp [survivesAux, LeafPath.labels]
  | node Q r labels children ih =>
      intro π leftSet p
      cases π with
      | node perm sub =>
          cases p with
          | step i rest =>
              simp only [survivesAux, LeafPath.labels]
              by_cases ha : labels i ∈ leftSet
              · have hnot : ¬ Disjoint leftSet (insert (labels i) rest.labels) := by
                  rw [Finset.disjoint_insert_right]
                  exact fun h => h.1 ha
                simp [ha, hnot]
              · have hnot0 : labels i ∉ (∅ : Finset (Fin n)) := Finset.notMem_empty _
                simp only [ha, ↓reduceIte, hnot0, Finset.empty_union]
                rw [ih i (sub i) (leftSet ∪ leftSiblingSet labels perm (perm.symm i)) rest,
                  ih i (sub i) (leftSiblingSet labels perm (perm.symm i)) rest]
                rw [Finset.disjoint_union_left, Finset.disjoint_insert_right]
                tauto

/-- Child indices of `labels` whose label appears later along `rest.labels` (i.e., `N_u(v)`). -/
def markedChildIdxs {n r : ℕ} (labels : Fin r → Fin n) (restLabels : Finset (Fin n)) :
    Finset (Fin r) :=
  Finset.univ.filter fun j : Fin r => labels j ∈ restLabels

/-- Survival probability of `LeafPath p` under independent uniform child orderings. -/
noncomputable def sigmaPath {n : ℕ} (T : PTree n) (p : LeafPath T) : ℝ :=
  ((Finset.univ.filter fun π : TreeOrder T => survivesAux π ∅ p = true).card : ℝ) /
    (Fintype.card (TreeOrder T) : ℝ)

/-- Survival value `σ(T) = ∑_{p : LeafPath T} σ(p)`. -/
noncomputable def sigmaTree {n : ℕ} (T : PTree n) : ℝ :=
  ∑ p : LeafPath T, sigmaPath T p

/-- **`Fact 20` of GPPST '24:** `(minTransversalsLe F tMax).card ≤ sigmaTree T`. -/
theorem card_minTransversalsLe_le_sigmaTree {n k tMax : ℕ} {F : CNF n} {T : PTree n}
    (hK : T.IsKTree k) (hC : T.CoversMinTransversals F tMax) (hroot : T.rootLabel = ∅) :
    ((minTransversalsLe F tMax).card : ℝ) ≤ sigmaTree T := by
  have hcard_pos : (0 : ℝ) < (Fintype.card (TreeOrder T) : ℝ) :=
    Nat.cast_pos.mpr (card_treeOrder_pos T)
  have hsum_le : ∑ _π : TreeOrder T, ((minTransversalsLe F tMax).card : ℝ) ≤
      ∑ π : TreeOrder T,
        ((Finset.univ.filter fun p : LeafPath T => survivesAux π ∅ p = true).card : ℝ) := by
    refine Finset.sum_le_sum fun π _ => ?_
    exact_mod_cast (card_minTransversalsLe_le_treeSearch_length hK hC hroot π).trans
      (treeSearch_length_le_survives F π ∅)
  have hswap : (∑ π : TreeOrder T,
      ((Finset.univ.filter fun p : LeafPath T => survivesAux π ∅ p = true).card : ℝ)) =
      ∑ p : LeafPath T,
        ((Finset.univ.filter fun π : TreeOrder T => survivesAux π ∅ p = true).card : ℝ) := by
    simp_rw [Finset.card_filter, Nat.cast_sum]
    exact Finset.sum_comm
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hswap] at hsum_le
  unfold sigmaTree sigmaPath
  simp_rw [div_eq_mul_inv]
  rw [← Finset.sum_mul, ← div_eq_mul_inv]
  exact (le_div_iff₀ hcard_pos).mpr (by simpa [mul_comm] using hsum_le)

/-- Exact permutation symmetry lemma (`Fact 25` helper): for any `S : Finset (Fin r)` containing
`i₀`, `S.card` times the number of permutations placing `i₀` leftmost among `S` equals
`Fintype.card (Equiv.Perm (Fin r))`. -/
theorem card_perm_leftmost_eq {r : ℕ} (S : Finset (Fin r)) (i₀ : Fin r) (hi₀ : i₀ ∈ S) :
    S.card * (Finset.univ.filter fun σ : Equiv.Perm (Fin r) =>
      ∀ j ∈ S, σ.symm i₀ ≤ σ.symm j).card =
    Fintype.card (Equiv.Perm (Fin r)) := by
  classical
  let fiber := fun x : Fin r =>
    Finset.univ.filter fun σ : Equiv.Perm (Fin r) => ∀ j ∈ S, σ.symm x ≤ σ.symm j
  have hpart : (Finset.univ : Finset (Equiv.Perm (Fin r))) = S.biUnion fiber := by
    ext σ
    simp only [Finset.mem_univ, Finset.mem_biUnion, true_iff]
    obtain ⟨m, hmS, hmMin⟩ := S.exists_min_image σ.symm ⟨i₀, hi₀⟩
    exact ⟨m, hmS, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmMin⟩⟩
  have hdisj : Set.PairwiseDisjoint (S : Set (Fin r)) fiber := by
    intro x hx y hy hxy
    rw [Function.onFun, Finset.disjoint_left]
    intro σ hσx hσy
    rw [Finset.mem_filter] at hσx hσy
    exact hxy (σ.symm.injective (le_antisymm (hσx.2 y hy) (hσy.2 x hx)))
  have hcard_eq : ∀ x ∈ S, (fiber x).card = (fiber i₀).card := by
    intro x hxS
    refine Finset.card_bij (fun σ _ => Equiv.swap x i₀ * σ) ?_ ?_ ?_
    · intro σ hσ
      rw [Finset.mem_filter] at hσ ⊢
      refine ⟨Finset.mem_univ _, fun j hj => ?_⟩
      change σ.symm (Equiv.swap x i₀ i₀) ≤ σ.symm (Equiv.swap x i₀ j)
      rw [Equiv.swap_apply_right]
      by_cases hjx : j = x
      · rw [hjx, Equiv.swap_apply_left]; exact hσ.2 i₀ hi₀
      · by_cases hji : j = i₀
        · rw [hji, Equiv.swap_apply_right]
        · rw [Equiv.swap_apply_of_ne_of_ne hjx hji]; exact hσ.2 j hj
    · intro _ _ _ _ heq
      exact mul_left_cancel heq
    · intro τ hτ
      refine ⟨Equiv.swap x i₀ * τ, ?_, ?_⟩
      · rw [Finset.mem_filter] at hτ ⊢
        refine ⟨Finset.mem_univ _, fun j hj => ?_⟩
        change τ.symm (Equiv.swap x i₀ x) ≤ τ.symm (Equiv.swap x i₀ j)
        rw [Equiv.swap_apply_left]
        by_cases hjx : j = x
        · rw [hjx, Equiv.swap_apply_left]
        · by_cases hji : j = i₀
          · rw [hji, Equiv.swap_apply_right]; exact hτ.2 x hxS
          · rw [Equiv.swap_apply_of_ne_of_ne hjx hji]; exact hτ.2 j hj
      · rw [← mul_assoc, Equiv.swap_mul_self, one_mul]
  calc S.card * (fiber i₀).card
      = ∑ _x ∈ S, (fiber i₀).card := by rw [Finset.sum_const, smul_eq_mul]
    _ = ∑ x ∈ S, (fiber x).card := Finset.sum_congr rfl fun x hx => (hcard_eq x hx).symm
    _ = (S.biUnion fiber).card := (Finset.card_biUnion hdisj).symm
    _ = Fintype.card (Equiv.Perm (Fin r)) := by rw [← hpart, Finset.card_univ]

/-- **`Fact 25` recursive step:** On an internal node `.node Q r labels children` of an `IsKTree k`,
the survival probability of `.step i rest` equals `(1 / (|N_u(v)| + 1)) * sigmaPath (children i) rest`. -/
theorem sigmaPath_step {n k r : ℕ} {Q : Finset (Fin n)} {labels : Fin r → Fin n}
    {children : Fin r → PTree n} (hK : PTree.IsKTree k (.node Q r labels children))
    (i : Fin r) (rest : LeafPath (children i)) :
    sigmaPath (.node Q r labels children) (.step i rest) =
      (1 / (((markedChildIdxs labels rest.labels).card : ℝ) + 1)) * sigmaPath (children i) rest := by
  classical
  let N := markedChildIdxs labels rest.labels
  have hi_not_N : i ∉ N := by
    simp only [N, markedChildIdxs, Finset.mem_filter, Finset.mem_univ, true_and]
    exact LeafPath.notMem_rest_labels hK i rest
  let S := insert i N
  have hS_card : S.card = N.card + 1 := Finset.card_insert_of_notMem hi_not_N
  let _ : ∀ j : Fin r, Fintype (TreeOrder (children j)) :=
    fun j => instFintypeTreeOrder (children j)
  have hleft_iff : ∀ (perm : Equiv.Perm (Fin r)),
      Disjoint (leftSiblingSet labels perm (perm.symm i)) rest.labels ↔
        ∀ j ∈ S, perm.symm i ≤ perm.symm j := by
    intro perm
    rw [Finset.disjoint_left]
    constructor
    · intro h j hj
      rcases Finset.mem_insert.mp hj with rfl | hjN
      · exact le_rfl
      · have hjlab : labels j ∈ rest.labels := (Finset.mem_filter.mp hjN).2
        by_contra hlt
        rw [not_le] at hlt
        exact h (mem_leftSiblingSet.mpr ⟨perm.symm j, hlt, by simp⟩) hjlab
    · intro h x hx hxlab
      rw [mem_leftSiblingSet] at hx
      obtain ⟨k', hk'lt, rfl⟩ := hx
      have hk'N : perm k' ∈ N := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxlab⟩
      have hle := h (perm k') (Finset.mem_insert_of_mem hk'N)
      simp only [Equiv.symm_apply_apply] at hle
      exact absurd (lt_of_le_of_lt hle hk'lt) (lt_irrefl _)
  let goodPerm := Finset.univ.filter fun perm : Equiv.Perm (Fin r) =>
    ∀ j ∈ S, perm.symm i ≤ perm.symm j
  let goodSub := Finset.univ.filter fun s : TreeOrder (children i) => survivesAux s ∅ rest = true
  have hcount : (Finset.univ.filter fun π : TreeOrder (.node Q r labels children) =>
      survivesAux π ∅ (.step i rest) = true).card =
      goodPerm.card * goodSub.card *
        ∏ j ∈ Finset.univ.erase i, Fintype.card (TreeOrder (children j)) := by
    have hbij : (Finset.univ.filter fun π : TreeOrder (.node Q r labels children) =>
        survivesAux π ∅ (.step i rest) = true).card =
        (goodPerm ×ˢ (goodSub ×ˢ
          (Finset.univ : Finset (∀ j : {j : Fin r // j ≠ i},
            TreeOrder (children j.1))))).card := by
      refine Finset.card_bij
        (fun π _ => match π with
          | .node perm sub => (perm, (sub i, fun j => sub j.1)))
        ?_ ?_ ?_
      · intro π hπ
        rw [Finset.mem_filter] at hπ
        cases π with
        | node perm sub =>
            have hsurv := hπ.2
            simp only [survivesAux, Finset.notMem_empty, ↓reduceIte, Finset.empty_union] at hsurv
            rw [survivesAux_iff] at hsurv
            rw [Finset.mem_product, Finset.mem_product]
            refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hleft_iff perm).mp hsurv.1⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsurv.2⟩, Finset.mem_univ _⟩
      · intro π₁ _ π₂ _ heq
        cases π₁ with
        | node perm₁ sub₁ =>
            cases π₂ with
            | node perm₂ sub₂ =>
                simp only [Prod.mk.injEq] at heq
                rcases heq with ⟨rfl, hsub_i, hrest⟩
                congr 1
                funext j
                by_cases hj : j = i
                · subst hj; exact hsub_i
                · exact congrFun hrest ⟨j, hj⟩
      · intro x hx
        rcases x with ⟨perm, s, restFun⟩
        rw [Finset.mem_product, Finset.mem_product] at hx
        rcases hx with ⟨hp, hs, _⟩
        rw [Finset.mem_filter] at hp hs
        let sub' : ∀ j : Fin r, TreeOrder (children j) := fun j =>
          if hj : j = i then hj ▸ s else restFun ⟨j, hj⟩
        refine ⟨.node perm sub', ?_, ?_⟩
        · rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_⟩
          simp only [survivesAux, Finset.notMem_empty, ↓reduceIte, Finset.empty_union]
          rw [survivesAux_iff]
          refine ⟨(hleft_iff perm).mpr hp.2, ?_⟩
          simpa [sub'] using hs.2
        · refine Prod.ext rfl (Prod.ext ?_ ?_)
          · simp [sub']
          · funext j
            simp [sub', j.2]
    rw [hbij, Finset.card_product, Finset.card_product, Finset.card_univ, Fintype.card_pi]
    have hprod_rest : (∏ j : {j : Fin r // j ≠ i}, Fintype.card (TreeOrder (children j.1))) =
        ∏ j ∈ Finset.univ.erase i, Fintype.card (TreeOrder (children j)) := by
      refine Finset.prod_bij (fun j _ => j.1) ?_ ?_ ?_ ?_
      · intro j _; exact Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ _⟩
      · intro j₁ _ j₂ _ h; exact Subtype.ext h
      · intro j hj; exact ⟨⟨j, (Finset.mem_erase.mp hj).1⟩, Finset.mem_univ _, rfl⟩
      · intro _ _; rfl
    rw [hprod_rest, mul_assoc]
  have htot : Fintype.card (TreeOrder (.node Q r labels children)) =
      Fintype.card (Equiv.Perm (Fin r)) *
      Fintype.card (TreeOrder (children i)) *
      ∏ j ∈ Finset.univ.erase i, Fintype.card (TreeOrder (children j)) := by
    rw [Fintype.card_congr (treeOrderEquiv Q r labels children), Fintype.card_prod,
      Fintype.card_pi, mul_assoc]
    congr 1
    rw [← Finset.mul_prod_erase Finset.univ (fun j => Fintype.card (TreeOrder (children j)))
      (Finset.mem_univ i)]
  have hperm_rel := card_perm_leftmost_eq S i (Finset.mem_insert_self i N)
  rw [hS_card] at hperm_rel
  have hden1 : (Fintype.card (Equiv.Perm (Fin r)) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hden2 : (Fintype.card (TreeOrder (children i)) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (card_treeOrder_pos (children i)).ne'
  have hden3 : (∏ j ∈ Finset.univ.erase i, (Fintype.card (TreeOrder (children j)) : ℝ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ =>
      Nat.cast_ne_zero.mpr (card_treeOrder_pos (children j)).ne'
  have hSpos : ((N.card : ℝ) + 1) ≠ 0 := by positivity
  unfold sigmaPath
  rw [hcount, htot]
  push_cast
  have hperm_r : ((N.card : ℝ) + 1) * (goodPerm.card : ℝ) =
      (Fintype.card (Equiv.Perm (Fin r)) : ℝ) := by
    exact_mod_cast hperm_rel
  field_simp [hden1, hden2, hden3, hSpos]
  rw [← hperm_r]
  ring

/-- `|markedChildIdxs labels restLabels|` is at most `r - 1` whenever `i` avoids `restLabels`. -/
theorem card_markedChildIdxs_le_pred {n r : ℕ} {labels : Fin r → Fin n}
    {restLabels : Finset (Fin n)} (i : Fin r) (hi : labels i ∉ restLabels) :
    (markedChildIdxs labels restLabels).card ≤ r - 1 := by
  have hsub : markedChildIdxs labels restLabels ⊆ Finset.univ.erase i := by
    intro j hj
    rw [Finset.mem_erase]
    refine ⟨?_, Finset.mem_univ j⟩
    rintro rfl
    exact hi (Finset.mem_filter.mp hj).2
  have hle := Finset.card_le_card hsub
  rwa [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin] at hle

/-- Branching parameter `λ = 1 / √3`. -/
noncomputable def lam : ℝ := 1 / Real.sqrt 3

/-- Number of strict ancestors on `hist` whose child labels include `x`. -/
def occCount {n : ℕ} (hist : List (Finset (Fin n))) (x : Fin n) : ℕ :=
  hist.countP fun S => decide (x ∈ S)

/-- `occCount` after appending a child-label set `S`. -/
@[simp] theorem occCount_append_singleton {n : ℕ} (hist : List (Finset (Fin n)))
    (S : Finset (Fin n)) (x : Fin n) :
    occCount (hist ++ [S]) x = occCount hist x + (if x ∈ S then 1 else 0) := by
  unfold occCount
  rw [List.countP_append]
  simp only [List.countP_cons, List.countP_nil, decide_eq_true_eq]
  split_ifs <;> simp

/-- `occCount` is monotone under appending. -/
theorem occCount_le_append {n : ℕ} (hist tail : List (Finset (Fin n))) (x : Fin n) :
    occCount hist x ≤ occCount (hist ++ tail) x := by
  unfold occCount
  rw [List.countP_append]
  omega

/-- Set of all variables seen as child-edge labels along `hist`. -/
def seenVars {n : ℕ} (hist : List (Finset (Fin n))) : Finset (Fin n) :=
  hist.foldl (· ∪ ·) ∅

/-- `seenVars` after appending `[S]`. -/
@[simp] theorem seenVars_append_singleton {n : ℕ} (hist : List (Finset (Fin n)))
    (S : Finset (Fin n)) :
    seenVars (hist ++ [S]) = seenVars hist ∪ S := by
  simp [seenVars, List.foldl_append]

/-- `x ∈ seenVars hist` iff `1 ≤ occCount hist x`. -/
theorem mem_seenVars_iff_one_le_occCount {n : ℕ} :
    ∀ (hist : List (Finset (Fin n))) (x : Fin n), x ∈ seenVars hist ↔ 1 ≤ occCount hist x := by
  intro hist
  induction hist using List.reverseRecOn with
  | nil =>
      intro x
      simp [seenVars, occCount]
  | append_singleton hist S ih =>
      intro x
      rw [seenVars_append_singleton, Finset.mem_union, occCount_append_singleton, ih x]
      by_cases hx : x ∈ S <;> simp [hx]

private def shootCountersStep {n : ℕ}
    (acc : List (Finset (Fin n)) × ℕ × ℕ × ℕ) (S : Finset (Fin n)) :
    List (Finset (Fin n)) × ℕ × ℕ × ℕ :=
  let prev := acc.1
  let m := (S.filter fun x => decide (1 ≤ occCount prev x)).card
  (prev ++ [S], acc.2.1 + m, acc.2.2.1 + S.card, acc.2.2.2 + m + (3 - S.card))

/-- Iterative shoot counters `(marked, edges, wPlus)` computed top-down along `hist`. -/
def shootCounters {n : ℕ} (hist : List (Finset (Fin n))) : ℕ × ℕ × ℕ :=
  (hist.foldl shootCountersStep ([], 0, 0, 0)).2

private theorem shootCountersStep_fst {n : ℕ} (L : List (Finset (Fin n))) :
    (L.foldl shootCountersStep ([], 0, 0, 0)).1 = L := by
  induction L using List.reverseRecOn with
  | nil => rfl
  | append_singleton L T ih =>
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
      dsimp only [shootCountersStep]
      rw [ih]

/-- Stepping `shootCounters` upon appending `[S]`. -/
theorem shootCounters_append_singleton {n : ℕ} (hist : List (Finset (Fin n)))
    (S : Finset (Fin n)) :
    let c := shootCounters hist
    shootCounters (hist ++ [S]) =
      let m := (S.filter fun x => decide (1 ≤ occCount hist x)).card
      (c.1 + m, c.2.1 + S.card, c.2.2 + m + (3 - S.card)) := by
  simp only [shootCounters, List.foldl_append, List.foldl_cons, List.foldl_nil]
  dsimp only [shootCountersStep]
  rw [shootCountersStep_fst]

/-- **`Fact 34` Repaired Global Shoot Identity (`[P2-GPPST24-BOT-LEAVES]`):**
At EVERY depth `ℓ = hist.length` (including `⊥`-leaves with `ℓ < t`),
`3 * hist.length = shootWPlus + (seenVars hist).card`, hence `3 * hist.length ≤ shootWPlus + n`. -/
theorem shootCounters_global_invariant {n : ℕ} (hist : List (Finset (Fin n)))
    (hle : ∀ S ∈ hist, S.card ≤ 3) :
    let c := shootCounters hist
    c.2.1 = c.1 + (seenVars hist).card ∧
    3 * hist.length = c.2.2 + (seenVars hist).card ∧
    3 * hist.length ≤ c.2.2 + n := by
  induction hist using List.reverseRecOn with
  | nil =>
      simp [shootCounters, seenVars]
  | append_singleton hist S ih =>
      have hle_hist : ∀ T ∈ hist, T.card ≤ 3 := fun T hT => hle T (List.mem_append_left _ hT)
      have hS3 : S.card ≤ 3 := hle S (List.mem_append_right _ (List.mem_singleton_self S))
      obtain ⟨ih_e, ih_w, _⟩ := ih hle_hist
      have happ := shootCounters_append_singleton hist S
      dsimp only at happ ⊢
      rw [happ]
      set c := shootCounters hist
      set m := (S.filter fun x => decide (1 ≤ occCount hist x)).card
      have hpart : S.card = m + (S.filter fun x => ¬ (1 ≤ occCount hist x)).card := by
        simpa [m] using (Finset.card_filter_add_card_filter_not
          (fun x => 1 ≤ occCount hist x) (s := S)).symm
      have hcup := Finset.card_union_add_card_inter (seenVars hist) S
      have hinter : (seenVars hist ∩ S).card = m := by
        congr 1
        ext x
        rw [Finset.mem_inter, Finset.mem_filter, decide_eq_true_eq,
          mem_seenVars_iff_one_le_occCount, and_comm]
      have hseen : (seenVars (hist ++ [S])).card =
          (seenVars hist).card + (S.filter fun x => ¬ (1 ≤ occCount hist x)).card := by
        rw [seenVars_append_singleton]
        omega
      have he1 : c.2.1 + S.card = c.1 + m + (seenVars (hist ++ [S])).card := by
        rw [hseen, hpart]; omega
      have he2 : 3 * (hist ++ [S]).length = c.2.2 + m + (3 - S.card) +
          (seenVars (hist ++ [S])).card := by
        rw [List.length_append, List.length_singleton, hseen, hpart]
        omega
      have hbound : (seenVars (hist ++ [S])).card ≤ n :=
        (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
      exact ⟨he1, he2, by dsimp only; omega⟩

/-- Edge-survival penalty factor: `1` (unmarked), `λ` (singly marked), or `λ^2` (doubly marked). -/
noncomputable def edgePenalty (occ : ℕ) : ℝ :=
  if 2 ≤ occ then lam ^ 2 else if 1 ≤ occ then lam else 1

/-- `0 < lam`, `lam < 1`, `1 / 2 ≤ lam`, and `lam ^ 2 = 1 / 3`. -/
theorem lam_props : 0 < lam ∧ lam < 1 ∧ (1 / 2 : ℝ) ≤ lam ∧ lam ^ 2 = 1 / 3 := by
  have h3pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsq3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hlt2 : Real.sqrt 3 < 2 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hgt1 : (1 : ℝ) < Real.sqrt 3 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  refine ⟨div_pos one_pos h3pos, ?_, ?_, ?_⟩
  · unfold lam; exact (div_lt_one h3pos).mpr hgt1
  · unfold lam; exact one_div_le_one_div_of_le h3pos hlt2.le
  · unfold lam
    rw [div_pow, one_pow, sq, hsq3]

/-- Inductive local survival upper bound along `T` relative to ancestor history `hist` (`Lemma 39`
applied recursively along every path from the root). -/
noncomputable def sigmaUpperBound {n : ℕ} : PTree n → List (Finset (Fin n)) → ℝ
  | .leaf _ _, _ => 1
  | .node _ r labels children, hist =>
      let S := (Finset.univ : Finset (Fin r)).image labels
      ∑ i : Fin r, edgePenalty (occCount hist (labels i)) *
        sigmaUpperBound (children i) (hist ++ [S])

/-- `sigmaUpperBound` is non-negative. -/
theorem sigmaUpperBound_nonneg {n : ℕ} :
    ∀ (T : PTree n) (hist : List (Finset (Fin n))), 0 ≤ sigmaUpperBound T hist
  | .leaf _ _, _ => by simp [sigmaUpperBound]
  | .node _ _ _ children, hist => by
      simp only [sigmaUpperBound]
      refine Finset.sum_nonneg fun i _ => mul_nonneg ?_ (sigmaUpperBound_nonneg (children i) _)
      unfold edgePenalty
      have hlam := lam_props.1
      split_ifs <;> positivity

/-- Recursive product of `edgePenalty (occCount hist label)` along a `LeafPath`. -/
noncomputable def pathPenalty {n : ℕ} :
    ∀ {T : PTree n}, LeafPath T → List (Finset (Fin n)) → ℝ
  | .leaf _ _, .leaf, _ => 1
  | .node _ r labels _, .step i rest, hist =>
      let S := (Finset.univ : Finset (Fin r)).image labels
      edgePenalty (occCount hist (labels i)) * pathPenalty rest (hist ++ [S])

/-- Sum of `pathPenalty` over all `LeafPath`s equals `sigmaUpperBound`. -/
theorem sum_pathPenalty_eq_sigmaUpperBound {n : ℕ} :
    ∀ (T : PTree n) (hist : List (Finset (Fin n))),
      (∑ p : LeafPath T, pathPenalty p hist) = sigmaUpperBound T hist := by
  intro T
  induction T with
  | leaf Q isBot =>
      intro hist
      rw [Fintype.sum_equiv (leafPathLeafEquiv Q isBot) _ (fun _ => 1)
        (fun p => by cases p; rfl)]
      simp [sigmaUpperBound]
  | node Q r labels children ih =>
      intro hist
      let _ : ∀ i : Fin r, Fintype (LeafPath (children i)) :=
        fun i => instFintypeLeafPath (children i)
      rw [Fintype.sum_equiv (leafPathNodeEquiv Q r labels children)
        (fun p => pathPenalty p hist)
        (fun p => edgePenalty (occCount hist (labels p.1)) *
          pathPenalty p.2 (hist ++ [(Finset.univ : Finset (Fin r)).image labels]))
        (fun p => by cases p; rfl)]
      rw [Fintype.sum_sigma]
      simp only [sigmaUpperBound]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.mul_sum, ih i _]

/-- Total ancestor-marking count `∑_{v ∈ anc(p)} |N_u(v)|` along a `LeafPath`. -/
def sumAncMarked {n : ℕ} : ∀ {T : PTree n}, LeafPath T → ℕ
  | .leaf _ _, .leaf => 0
  | .node _ _ labels _, .step _ rest => (markedChildIdxs labels rest.labels).card + sumAncMarked rest

/-- Total edge-marking count `∑_{e ∈ p} |M(e)|` along a `LeafPath` relative to `hist`. -/
def sumPathOcc {n : ℕ} : ∀ {T : PTree n}, LeafPath T → List (Finset (Fin n)) → ℕ
  | .leaf _ _, .leaf, _ => 0
  | .node _ r labels _, .step i rest, hist =>
      let S := (Finset.univ : Finset (Fin r)).image labels
      occCount hist (labels i) + sumPathOcc rest (hist ++ [S])

/-- Counting identity: `sumAncMarked p + ∑_{x ∈ p.labels} occCount hist x = sumPathOcc p hist`. -/
theorem sumAncMarked_add_eq_sumPathOcc {n k : ℕ} :
    ∀ {T : PTree n} (_ : T.IsKTree k) (p : LeafPath T) (hist : List (Finset (Fin n))),
      sumAncMarked p + (∑ x ∈ p.labels, occCount hist x) = sumPathOcc p hist := by
  intro T hK p
  induction p with
  | leaf =>
      intro hist
      simp [sumAncMarked, sumPathOcc, LeafPath.labels]
  | step i rest ih =>
      intro hist
      rename_i Q r labels children
      have hK' := hK
      rcases hK with ⟨_, _, hinj, _, _, hKsub⟩
      have hnot_mem := LeafPath.notMem_rest_labels hK' i rest
      let S := (Finset.univ : Finset (Fin r)).image labels
      have hmarked : (markedChildIdxs labels rest.labels).card =
          ∑ x ∈ rest.labels, (if x ∈ S then 1 else 0) := by
        have hbij : (markedChildIdxs labels rest.labels).card = (rest.labels ∩ S).card := by
          refine Finset.card_bij (fun j _ => labels j) ?_ ?_ ?_
          · intro j hj
            rw [markedChildIdxs, Finset.mem_filter] at hj
            exact Finset.mem_inter.mpr ⟨hj.2, Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩
          · intro j₁ _ j₂ _ heq
            exact hinj heq
          · intro x hx
            rw [Finset.mem_inter] at hx
            obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx.2
            exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx.1⟩, rfl⟩
        rw [hbij, ← Finset.filter_mem_eq_inter, Finset.card_filter]
      have hSdef : S = (Finset.univ : Finset (Fin r)).image labels := rfl
      have ih_rec := ih (hKsub i) (hist ++ [S])
      have hsum_split : (∑ x ∈ insert (labels i) rest.labels, occCount hist x) =
          occCount hist (labels i) + ∑ x ∈ rest.labels, occCount hist x :=
        Finset.sum_insert hnot_mem
      have hsum_app : (∑ x ∈ rest.labels, occCount (hist ++ [S]) x) =
          (∑ x ∈ rest.labels, occCount hist x) +
            ∑ x ∈ rest.labels, (if x ∈ S then 1 else 0) := by
        simp_rw [occCount_append_singleton, Finset.sum_add_distrib]
      simp only [sumAncMarked, sumPathOcc, LeafPath.labels]
      rw [← hSdef, hsum_split, hmarked]
      omega

/-- Pointwise `Lemma 39` step: `1 / (k + 1) ≤ lam ^ k` for `k ≤ 2`. -/
theorem one_div_succ_le_lam_pow {k : ℕ} (hk : k ≤ 2) :
    (1 / ((k : ℝ) + 1)) ≤ lam ^ k := by
  have hlam := lam_props
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl
  · norm_num
  · calc (1 / (((1 : ℕ) : ℝ) + 1)) = 1 / 2 := by norm_num
      _ ≤ lam := hlam.2.2.1
      _ = lam ^ 1 := (pow_one _).symm
  · rw [hlam.2.2.2]; norm_num

/-- `lam ^ occ ≤ edgePenalty occ` for all `occ : ℕ`. -/
theorem lam_pow_le_edgePenalty (occ : ℕ) : lam ^ occ ≤ edgePenalty occ := by
  unfold edgePenalty
  have hlam := lam_props
  split_ifs with h2 h1
  · exact pow_le_pow_of_le_one hlam.1.le hlam.2.1.le h2
  · have hocc : occ = 1 := by omega
    subst hocc; simp
  · have hocc : occ = 0 := by omega
    subst hocc; simp

/-- **`Lemma 39` (Path Survival Bound):** For any `T` with `T.IsKTree 3` and any `p : LeafPath T`,
`sigmaPath T p ≤ lam ^ (sumAncMarked p) ≤ pathPenalty p []`. -/
theorem sigmaPath_le_pathPenalty {n : ℕ} :
    ∀ {T : PTree n} (_ : T.IsKTree 3) (p : LeafPath T),
      sigmaPath T p ≤ lam ^ sumAncMarked p ∧
      ∀ hist : List (Finset (Fin n)), lam ^ sumPathOcc p hist ≤ pathPenalty p hist := by
  intro T hK p
  induction p with
  | leaf =>
      rename_i Q isBot
      refine ⟨?_, fun hist => by simp [sumPathOcc, pathPenalty]⟩
      unfold sigmaPath sumAncMarked
      have hcard_eq : (Finset.univ.filter fun π : TreeOrder (.leaf Q isBot) =>
          survivesAux π ∅ LeafPath.leaf = true).card = Fintype.card (TreeOrder (.leaf Q isBot)) := by
        have huniv : (Finset.univ.filter fun π : TreeOrder (.leaf Q isBot) =>
            survivesAux π ∅ LeafPath.leaf = true) = Finset.univ := by
          ext π; cases π; simp [survivesAux]
        rw [huniv, Finset.card_univ]
      rw [hcard_eq, div_self (Nat.cast_ne_zero.mpr (card_treeOrder_pos _).ne')]
      simp
  | step i rest ih =>
      rename_i Q r labels children
      have hK' := hK
      rcases hK with ⟨_, hr3, _, _, _, hKsub⟩
      obtain ⟨ih_sig, ih_pen⟩ := ih (hKsub i)
      have hN_le : (markedChildIdxs labels rest.labels).card ≤ 2 := by
        have h1 := card_markedChildIdxs_le_pred i (LeafPath.notMem_rest_labels hK' i rest)
        omega
      have hstep := one_div_succ_le_lam_pow hN_le
      have hsig_nn : 0 ≤ sigmaPath (children i) rest := by
        unfold sigmaPath; positivity
      have hlam_nn : 0 ≤ lam ^ (markedChildIdxs labels rest.labels).card := by
        have := lam_props.1; positivity
      refine ⟨?_, ?_⟩
      · rw [sigmaPath_step hK' i rest, sumAncMarked, pow_add]
        exact mul_le_mul hstep ih_sig hsig_nn hlam_nn
      · intro hist
        simp only [sumPathOcc, pathPenalty, pow_add]
        have hpen1 := lam_pow_le_edgePenalty (occCount hist (labels i))
        have hpen2 := ih_pen (hist ++ [(Finset.univ : Finset (Fin r)).image labels])
        have hlam1 : 0 ≤ lam ^ occCount hist (labels i) := by have := lam_props.1; positivity
        have hlam2 : 0 ≤ lam ^ sumPathOcc rest
            (hist ++ [(Finset.univ : Finset (Fin r)).image labels]) := by
          have := lam_props.1; positivity
        exact mul_le_mul hpen1 hpen2 hlam2 (le_trans hlam1 hpen1)

/-- Total survival bound (`Lemma 39` summed over all leaves):
`sigmaTree T ≤ sigmaUpperBound T []` for any `IsKTree 3` tree `T`. -/
theorem sigmaTree_le_sigmaUpperBound {n : ℕ} {T : PTree n} (hK : T.IsKTree 3) :
    sigmaTree T ≤ sigmaUpperBound T [] := by
  unfold sigmaTree
  rw [← sum_pathPenalty_eq_sigmaUpperBound T []]
  refine Finset.sum_le_sum fun p _ => ?_
  have ⟨h1, h2⟩ := sigmaPath_le_pathPenalty hK p
  have hid := sumAncMarked_add_eq_sumPathOcc hK p []
  simp only [occCount, List.countP_nil, Finset.sum_const_zero, add_zero] at hid
  rw [hid] at h1
  exact h1.trans (h2 [])

/-! ### Canonical `Section 5.1` Selector and `Lemma 38` -/

/-- Canonical `Section 5.1` clause selector for a 3-CNF `F` given maximal disjoint
monotone width-3 sets `D`:
1. If `Q.card < D.length`, pick `D[Q.card]`.
2. Otherwise, if an unsatisfied monotone width-3 clause `C` has NO `x ∈ C ∩ XD` with
   `occCount hist x ≥ 2`, pick it (`posVars C`).
3. Otherwise, if ANY unsatisfied monotone width-3 clause `C` exists, pick it.
4. Otherwise, pick any unsatisfied clause `C ∈ F` (`posVars C` has width `≤ 2`). -/
noncomputable def canonicalSel {n : ℕ} (F : CNF n) (D : List (Finset (Fin n))) :
    Finset (Fin n) → List (Finset (Fin n)) → Finset (Fin n) :=
  open Classical in
  fun Q hist =>
    let XD := D.foldl (· ∪ ·) ∅
    if hlen : Q.card < D.length then D[Q.card]'hlen
    else if hcase1 : ∃ S ∈ mono3Sets F, Disjoint S Q ∧
        (∀ x ∈ S ∩ XD, occCount hist x < 2) then
      hcase1.choose
    else if hmono : ∃ S ∈ mono3Sets F, Disjoint S Q then
      hmono.choose
    else if hother : ∃ C ∈ F, ¬ clauseHolds (assignOfSet Q) C then
      posVars hother.choose
    else ∅

/-- `canonicalSel` is a valid selector for any `F` with `IsKCNF 3 F`, whenever `Q` at depth
`< D.length` is disjoint from `D[Q.card]`. -/
theorem canonicalSel_step_spec {n : ℕ} {F : CNF n} (hF : IsKCNF 3 F) :
    let D := maximalMono3Disjoint F
    ∀ (Q : Finset (Fin n)) (hist : List (Finset (Fin n))),
      ¬ IsTransversal F Q → ¬ hasBotClause F Q →
      (∀ hlen : Q.card < D.length, Disjoint (D[Q.card]'hlen) Q) →
      ∃ C ∈ F, ¬ clauseHolds (assignOfSet Q) C ∧
        canonicalSel F D Q hist = posVars C ∧ (posVars C).card ≤ 3 := by
  classical
  intro D Q hist hT _ hdisjD
  unfold canonicalSel
  dsimp only
  split_ifs with hlen hcase1 hmono hother
  · have hmemD : D[Q.card]'hlen ∈ D := List.getElem_mem hlen
    have hDspec := (maximalMono3Disjoint_spec F).1 (D[Q.card]'hlen) hmemD
    let C := (D[Q.card]'hlen).image (fun v => (⟨v, true⟩ : Lit n))
    refine ⟨C, hDspec.2, ?_, ?_, ?_⟩
    · intro hholds
      obtain ⟨l, hlC, hleq⟩ := hholds
      obtain ⟨v, hvD, rfl⟩ := Finset.mem_image.mp hlC
      have hvQ : v ∈ Q := by simpa [assignOfSet] using hleq
      exact Finset.disjoint_left.mp (hdisjD hlen) hvD hvQ
    · ext v
      simp [C, posVars]
    · exact (card_posVars_le C).trans (hF C hDspec.2)
  · obtain ⟨hSmono, hSdisj, _⟩ := hcase1.choose_spec
    have hSspec := mem_mono3Sets_spec hSmono
    let C := hcase1.choose.image (fun v => (⟨v, true⟩ : Lit n))
    refine ⟨C, hSspec.2, ?_, ?_, ?_⟩
    · intro hholds
      obtain ⟨l, hlC, hleq⟩ := hholds
      obtain ⟨v, hvS, rfl⟩ := Finset.mem_image.mp hlC
      have hvQ : v ∈ Q := by simpa [assignOfSet] using hleq
      exact Finset.disjoint_left.mp hSdisj hvS hvQ
    · ext v; simp [C, posVars]
    · exact (card_posVars_le C).trans (hF C hSspec.2)
  · obtain ⟨hSmono, hSdisj⟩ := hmono.choose_spec
    have hSspec := mem_mono3Sets_spec hSmono
    let C := hmono.choose.image (fun v => (⟨v, true⟩ : Lit n))
    refine ⟨C, hSspec.2, ?_, ?_, ?_⟩
    · intro hholds
      obtain ⟨l, hlC, hleq⟩ := hholds
      obtain ⟨v, hvS, rfl⟩ := Finset.mem_image.mp hlC
      have hvQ : v ∈ Q := by simpa [assignOfSet] using hleq
      exact Finset.disjoint_left.mp hSdisj hvS hvQ
    · ext v; simp [C, posVars]
    · exact (card_posVars_le C).trans (hF C hSspec.2)
  · obtain ⟨hCF, hQ⟩ := hother.choose_spec
    exact ⟨hother.choose, hCF, hQ, rfl, (card_posVars_le _).trans (hF _ hCF)⟩
  · exfalso
    apply hT
    intro C hCF
    by_contra hQ
    exact hother ⟨C, hCF, hQ⟩

/-- Any non-monotone-width-3 unsatisfied clause in a 3-CNF has at most 2 positive literals
(`Lemma 38` case 1 helper). -/
theorem card_posVars_le_two_of_no_mono3 {n : ℕ} {F : CNF n} (hF : IsKCNF 3 F)
    {Q : Finset (Fin n)} (hno : ¬ ∃ S ∈ mono3Sets F, Disjoint S Q)
    {C : Clause n} (hCF : C ∈ F) (hQ : ¬ clauseHolds (assignOfSet Q) C) :
    (posVars C).card ≤ 2 := by
  by_contra hgt
  rw [not_le] at hgt
  have hle3 : (posVars C).card ≤ 3 := (card_posVars_le C).trans (hF C hCF)
  have hpos3 : (posVars C).card = 3 := by omega
  have hfilt3 : (C.filter fun l => l.val = true).card = 3 := by
    have h1 : (posVars C).card ≤ (C.filter fun l => l.val = true).card := Finset.card_image_le
    have h2 : (C.filter fun l => l.val = true).card ≤ C.card := Finset.card_filter_le C _
    have h3 := hF C hCF
    omega
  have hC3 : C.card = 3 := by
    have h2 := Finset.card_filter_le C (fun l : Lit n => l.val = true)
    have h3 := hF C hCF
    omega
  have hC_eq : C.filter (fun l => l.val = true) = C :=
    Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by omega)
  have hpos_all : ∀ l ∈ C, l.val = true := fun l hl => by
    rw [← hC_eq, Finset.mem_filter] at hl
    exact hl.2
  have hmono : posVars C ∈ mono3Sets F := by
    unfold posVars
    rw [hC_eq]
    exact mem_mono3Sets_of_clause hCF hC3 hpos_all
  exact hno ⟨posVars C, hmono, posVars_disjoint_of_not_clauseHolds hQ⟩

end PNP.GPPST24TransversalTreeCore
