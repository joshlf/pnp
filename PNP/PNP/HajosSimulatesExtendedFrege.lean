/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.HajosCalculusCore
import PNP.ExtendedFregeSimulatesHajos
import PNP.ExtendedResAndPRCore
import PNP.ExtendedResEquivEF

/-!
# Pitassi–Urquhart (1995) Polynomial Simulation: Hajós Calculus `p`-Simulates `ER` and `EF`

This module formalizes the landmark Pitassi–Urquhart (*SIAM J. Discrete Math.* 8(3):464–483, 1995)
polynomial-size simulation of Extended Resolution (`ER`) and Extended Frege (`EF`) by Hajós's 1961
graph-theoretic calculus (`HajosDAGProof`), together with the canonical `3`-colorability reduction
`satTo3ColorGraph` and bidirectional `CNFProofSystem` equivalence `Hajós ≡_p ER ≡_p EF`.

## Main Components

1. **Levin/Karp `SAT → 3-Coloring` Gadget Reduction (`Section 1`):**
   - `baseSatGraph n` (`3 + 2 * n` vertices: palette triangle `{vT, vF, vB}` and complementary
     literal triangles `{vB, posV i, negV i}`), `addEmptyClauseGadget`, `addTopOrGadget`,
     `addMidOrGadget`, `addClauseGadget`, and `satTo3ColorGraph cnf`.
   - Exact semantic equivalence (`satTo3ColorGraph_sat_iff`, `satTo3ColorGraph_unsat_iff`) and
     linear vertex bound (`satTo3ColorGraph_numV_le`).
2. **Choice-Free Hajós Simulation of DAG Resolution (`Section 2`):**
   - `pushJoinRemoveEdgePair` (handling already-present edges in `0` steps and missing pairs via
     `pushJoinMerge`), `pushTopOrPeel`, `pushMidOrPeel`, `pushOrChainPeel`, `pushAxiomClauseForbid`,
     `pushResolveForbid`, and `dagResToHajos`: every `DAGResProof` over any `SatGraphLayout`
     compiles choice-free into a polynomial-size `HajosDAGProof`.
3. **Extended Resolution Extension Elimination & `Hajós ≥_p ER, EF` (`Section 3`):**
   - `addExtBlock` appends `11` suffix vertices per Tseitin extension `z_j ↔ ℓ₁ ∧ ℓ₂` (`2` literal
     vertices + `3` Tseitin clause gadgets), with `extGraphAux ... [] G = G`.
   - `pushElimExtBlock` eliminates each `11`-vertex extension block via `4` explicit suffix
     homomorphisms (`pushContractSuffixHom`) and `3` `pushJoinRemoveEdgePair` merges, yielding
     `erToHajos`, `hajosCNFSystem`, `hajos_p_simulates_er`, `hajos_p_simulates_ef`, and the
     canonical bidirectional Pitassi–Urquhart equivalences `hajos_p_equiv_er_canonical` and
     `hajos_p_equiv_ef_canonical` (combining `satTo3ColorGraph` and `threeColorCNF`).
-/

set_option autoImplicit false
set_option maxHeartbeats 200000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.constructorNameAsVariable false

namespace PNP.HajosEF

open PNP.FiniteSearch (Assignment)
open PNP.PigeonholeTreeResolution hiding Word
open PNP.DAGResolutionWidthSize
open PNP.BoundedDepthFregeAndInterpolation hiding Word
open PNP.ExtendedFregeTFNPWitnessing hiding Word
open PNP.BussFregePHP (PSimulates cnfSize length_lt_cnfSize cnfSize_append)
open PNP.ExtendedResAndPR
open PNP.HajosCalculus

/-! ## Section 1: Levin/Karp `SAT → 3-Coloring` Gadget Reduction (`satTo3ColorGraph`) -/

/-- Symmetric undirected edge-match predicate on `Nat` vertex indices. -/
private def edgeMatch (x y u v : Nat) : Bool :=
  (decide (x = u) && decide (y = v)) || (decide (x = v) && decide (y = u))

private theorem ite_pos_eq {α : Type} {p : Prop} [inst : Decidable p] {a b : α} (hp : p) :
    (if p then a else b) = a := by
  cases inst with
  | isTrue _ => rfl
  | isFalse hnp => exact False.elim (hnp hp)

private theorem ite_neg_eq {α : Type} {p : Prop} [inst : Decidable p] {a b : α} (hp : ¬p) :
    (if p then a else b) = b := by
  cases inst with
  | isTrue hp' => exact False.elim (hp hp')
  | isFalse _ => rfl

private theorem dite_pos_eq {α : Type} {p : Prop} [inst : Decidable p] {a : p → α} {b : ¬p → α}
    (hp : p) : (if h : p then a h else b h) = a hp := by
  cases inst with
  | isTrue _ => rfl
  | isFalse hnp => exact False.elim (hnp hp)

private theorem dite_neg_eq {α : Type} {p : Prop} [inst : Decidable p] {a : p → α} {b : ¬p → α}
    (hp : ¬p) : (if h : p then a h else b h) = b hp := by
  cases inst with
  | isTrue hp' => exact False.elim (hp hp')
  | isFalse _ => rfl

private theorem edgeMatch_symm (x y u v : Nat) : edgeMatch x y u v = edgeMatch y x u v := by
  dsimp only [edgeMatch]
  by_cases hxu : x = u <;> by_cases hyv : y = v <;> by_cases hxv : x = v <;> by_cases hyu : y = u <;>
    simp [hxu, hyv, hxv, hyu]

private theorem edgeMatch_self_false {x u v : Nat} (huv : u ≠ v) : edgeMatch x x u v = false := by
  dsimp only [edgeMatch]
  by_cases hxu : x = u
  · subst hxu; simp [huv]
  · simp [hxu]

private theorem edgeMatch_true_iff (x y u v : Nat) :
    edgeMatch x y u v = true ↔ (x = u ∧ y = v) ∨ (x = v ∧ y = u) := by
  simp only [edgeMatch, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]

private theorem edgeMatch_eq_self (u v : Nat) : edgeMatch u v u v = true := by
  rw [edgeMatch_true_iff]; exact Or.inl ⟨rfl, rfl⟩

private theorem edgeMatch_eq_swap (u v : Nat) : edgeMatch v u u v = true := by
  rw [edgeMatch_true_iff]; exact Or.inr ⟨rfl, rfl⟩

private theorem edgeMatch_false_of_lt {x y u v m : Nat} (hx : x < m) (hy : y < m)
    (huv : m ≤ u ∨ m ≤ v) : edgeMatch x y u v = false := by
  cases h : edgeMatch x y u v with
  | false => rfl
  | true =>
      rcases (edgeMatch_true_iff x y u v).mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega

/-- Palette index `vT = 0` (`True`). -/
def palT (N : Nat) (h3 : 3 ≤ N) : Fin N := ⟨0, by omega⟩

/-- Palette index `vF = 1` (`False`). -/
def palF (N : Nat) (h3 : 3 ≤ N) : Fin N := ⟨1, by omega⟩

/-- Palette index `vB = 2` (`Base / Neutral`). -/
def palB (N : Nat) (h3 : 3 ≤ N) : Fin N := ⟨2, by omega⟩

/-- Vertex index of positive literal `x_i` in `baseSatGraph n` (`3 + 2 * i`). -/
def basePosV {n : Nat} (i : Fin n) : Nat := 3 + 2 * i.val

/-- Vertex index of negative literal `¬x_i` in `baseSatGraph n` (`3 + 2 * i + 1`). -/
def baseNegV {n : Nat} (i : Fin n) : Nat := 3 + 2 * i.val + 1

/-- Vertex index of literal `l : Lit n` in `baseSatGraph n`. -/
def baseLitV {n : Nat} (l : Lit n) : Nat :=
  if l.sign then basePosV l.var else baseNegV l.var

/-- Every base literal vertex index is at least `3` (disjoint from palette `{0, 1, 2}`). -/
theorem baseLitV_ge_three {n : Nat} (l : Lit n) : 3 ≤ baseLitV l := by
  dsimp only [baseLitV, basePosV, baseNegV]; split <;> omega

/-- Every base literal vertex index lies within `3 + 2 * n`. -/
theorem baseLitV_lt {n : Nat} (l : Lit n) : baseLitV l < 3 + 2 * n := by
  have hi := l.var.isLt
  dsimp only [baseLitV, basePosV, baseNegV]; split <;> omega

/-- Base graph for `n`-variable `SAT → 3-Coloring`: palette triangle `{0, 1, 2}` plus literal
triangles `{2, 3 + 2*i, 3 + 2*i + 1}` for each `i < n`. -/
def baseSatGraph (n : Nat) : HajosGraph where
  numV := 3 + 2 * n
  adj := fun u v =>
    edgeMatch u.val v.val 0 1 ||
    edgeMatch u.val v.val 0 2 ||
    edgeMatch u.val v.val 1 2 ||
    (decide (3 ≤ u.val) && decide (v.val = 2)) ||
    (decide (u.val = 2) && decide (3 ≤ v.val)) ||
    (decide (3 ≤ u.val) && decide (3 ≤ v.val) &&
      decide ((u.val - 3) / 2 = (v.val - 3) / 2) && decide (u.val ≠ v.val))
  symm := fun u v => by
    rw [edgeMatch_symm u.val v.val 0 1, edgeMatch_symm u.val v.val 0 2,
      edgeMatch_symm u.val v.val 1 2]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    constructor <;> intro h <;>
      rcases h with (((((h1 | h2) | h3) | h4) | h5) | h6)
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h1))))
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h2))))
    · exact Or.inl (Or.inl (Or.inl (Or.inr h3)))
    · exact Or.inl (Or.inr ⟨h4.2, h4.1⟩)
    · exact Or.inl (Or.inl (Or.inr ⟨h5.2, h5.1⟩))
    · exact Or.inr ⟨⟨⟨h6.1.1.2, h6.1.1.1⟩, h6.1.2.symm⟩, h6.2.symm⟩
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h1))))
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h2))))
    · exact Or.inl (Or.inl (Or.inl (Or.inr h3)))
    · exact Or.inl (Or.inr ⟨h4.2, h4.1⟩)
    · exact Or.inl (Or.inl (Or.inr ⟨h5.2, h5.1⟩))
    · exact Or.inr ⟨⟨⟨h6.1.1.2, h6.1.1.1⟩, h6.1.2.symm⟩, h6.2.symm⟩
  loopless := fun u => by
    rw [edgeMatch_self_false (by omega), edgeMatch_self_false (by omega),
      edgeMatch_self_false (by omega)]
    by_cases hu : 3 ≤ u.val <;> by_cases hu2 : u.val = 2 <;> simp [hu, hu2]

/-- Palette triangle edges hold in `baseSatGraph n`. -/
theorem baseSatGraph_pal_adj (n : Nat) :
    (baseSatGraph n).adj (palT _ (by dsimp [baseSatGraph]; omega))
      (palF _ (by dsimp [baseSatGraph]; omega)) = true ∧
    (baseSatGraph n).adj (palT _ (by dsimp [baseSatGraph]; omega))
      (palB _ (by dsimp [baseSatGraph]; omega)) = true ∧
    (baseSatGraph n).adj (palF _ (by dsimp [baseSatGraph]; omega))
      (palB _ (by dsimp [baseSatGraph]; omega)) = true := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [baseSatGraph, palT, palF, palB, edgeMatch_eq_self]

/-- Every base literal vertex is adjacent to `vB = 2` in `baseSatGraph n`. -/
theorem baseSatGraph_lit_adj_B {n : Nat} (l : Lit n) :
    (baseSatGraph n).adj ⟨baseLitV l, baseLitV_lt l⟩
      (palB _ (by dsimp [baseSatGraph]; omega)) = true := by
  have h3 := baseLitV_ge_three l
  simp [baseSatGraph, palB, h3]

/-- Complementary base literal vertices `posV i` and `negV i` are adjacent in `baseSatGraph n`. -/
theorem baseSatGraph_pair_adj {n : Nat} (i : Fin n) :
    (baseSatGraph n).adj ⟨basePosV i, by dsimp [baseSatGraph, basePosV]; omega⟩
      ⟨baseNegV i, by dsimp [baseSatGraph, baseNegV]; omega⟩ = true := by
  have h1 : 3 ≤ basePosV i := by dsimp [basePosV]; omega
  have h2 : 3 ≤ baseNegV i := by dsimp [baseNegV]; omega
  have h3 : (basePosV i - 3) / 2 = (baseNegV i - 3) / 2 := by dsimp [basePosV, baseNegV]; omega
  have h4 : basePosV i ≠ baseNegV i := by dsimp [basePosV, baseNegV]; omega
  simp [baseSatGraph, h1, h2, h3, h4]

/-- Empty-clause gadget: appends 1 vertex `w = G.numV` adjacent to `{0, 1, 2}` (forming `K₄`). -/
def addEmptyClauseGadget (G : HajosGraph) (h3 : 3 ≤ G.numV) : HajosGraph where
  numV := G.numV + 1
  adj := fun u v =>
    (if hu : u.val < G.numV then
      if hv : v.val < G.numV then G.adj ⟨u.val, hu⟩ ⟨v.val, hv⟩ else false
     else false) ||
    edgeMatch u.val v.val G.numV 0 ||
    edgeMatch u.val v.val G.numV 1 ||
    edgeMatch u.val v.val G.numV 2
  symm := fun u v => by
    rw [edgeMatch_symm u.val v.val G.numV 0, edgeMatch_symm u.val v.val G.numV 1,
      edgeMatch_symm u.val v.val G.numV 2]
    by_cases hu : u.val < G.numV <;> by_cases hv : v.val < G.numV
    · simp only [hu, hv, ↓reduceDIte]; rw [G.symm]
    · simp [hu, hv]
    · simp [hu, hv]
    · simp [hu, hv]
  loopless := fun u => by
    rw [edgeMatch_self_false (by omega), edgeMatch_self_false (by omega),
      edgeMatch_self_false (by omega)]
    by_cases hu : u.val < G.numV
    · simp only [hu, ↓reduceDIte, G.loopless, Bool.or_false]
    · simp [hu]

/-- Top OR-gadget: appends `p = G.numV`, `q = G.numV + 1` with edges
`{p, q}, {p, 0}, {q, 0}, {a, p}, {b, q}` (forcing `a = vT ∨ b = vT`). -/
def addTopOrGadget (G : HajosGraph) (a b : Fin G.numV) (h3 : 3 ≤ G.numV) : HajosGraph where
  numV := G.numV + 2
  adj := fun u v =>
    (if hu : u.val < G.numV then
      if hv : v.val < G.numV then G.adj ⟨u.val, hu⟩ ⟨v.val, hv⟩ else false
     else false) ||
    edgeMatch u.val v.val G.numV (G.numV + 1) ||
    edgeMatch u.val v.val G.numV 0 ||
    edgeMatch u.val v.val (G.numV + 1) 0 ||
    edgeMatch u.val v.val a.val G.numV ||
    edgeMatch u.val v.val b.val (G.numV + 1)
  symm := fun u v => by
    rw [edgeMatch_symm u.val v.val G.numV (G.numV + 1),
      edgeMatch_symm u.val v.val G.numV 0,
      edgeMatch_symm u.val v.val (G.numV + 1) 0,
      edgeMatch_symm u.val v.val a.val G.numV,
      edgeMatch_symm u.val v.val b.val (G.numV + 1)]
    by_cases hu : u.val < G.numV <;> by_cases hv : v.val < G.numV
    · simp only [hu, hv, ↓reduceDIte]; rw [G.symm]
    · simp [hu, hv]
    · simp [hu, hv]
    · simp [hu, hv]
  loopless := fun u => by
    have ha := a.isLt; have hb := b.isLt
    rw [edgeMatch_self_false (by omega), edgeMatch_self_false (by omega),
      edgeMatch_self_false (by omega), edgeMatch_self_false (by omega),
      edgeMatch_self_false (by omega)]
    by_cases hu : u.val < G.numV
    · simp only [hu, ↓reduceDIte, G.loopless, Bool.or_false]
    · simp [hu]

/-- Intermediate OR-gadget: appends `p = G.numV`, `q = G.numV + 1`, `o = G.numV + 2` with edges
`{p, q}, {p, o}, {q, o}, {a, p}, {b, q}, {o, 2}` (computing `o = a ∨ b` over `{vT, vF}`). -/
def addMidOrGadget (G : HajosGraph) (a b : Fin G.numV) (h3 : 3 ≤ G.numV) : HajosGraph where
  numV := G.numV + 3
  adj := fun u v =>
    (if hu : u.val < G.numV then
      if hv : v.val < G.numV then G.adj ⟨u.val, hu⟩ ⟨v.val, hv⟩ else false
     else false) ||
    edgeMatch u.val v.val G.numV (G.numV + 1) ||
    edgeMatch u.val v.val G.numV (G.numV + 2) ||
    edgeMatch u.val v.val (G.numV + 1) (G.numV + 2) ||
    edgeMatch u.val v.val a.val G.numV ||
    edgeMatch u.val v.val b.val (G.numV + 1) ||
    edgeMatch u.val v.val (G.numV + 2) 2
  symm := fun u v => by
    rw [edgeMatch_symm u.val v.val G.numV (G.numV + 1),
      edgeMatch_symm u.val v.val G.numV (G.numV + 2),
      edgeMatch_symm u.val v.val (G.numV + 1) (G.numV + 2),
      edgeMatch_symm u.val v.val a.val G.numV,
      edgeMatch_symm u.val v.val b.val (G.numV + 1),
      edgeMatch_symm u.val v.val (G.numV + 2) 2]
    by_cases hu : u.val < G.numV <;> by_cases hv : v.val < G.numV
    · simp only [hu, hv, ↓reduceDIte]; rw [G.symm]
    · simp [hu, hv]
    · simp [hu, hv]
    · simp [hu, hv]
  loopless := fun u => by
    have ha := a.isLt; have hb := b.isLt
    rw [edgeMatch_self_false (by omega), edgeMatch_self_false (by omega),
      edgeMatch_self_false (by omega), edgeMatch_self_false (by omega),
      edgeMatch_self_false (by omega), edgeMatch_self_false (by omega)]
    by_cases hu : u.val < G.numV
    · simp only [hu, ↓reduceDIte, G.loopless, Bool.or_false]
    · simp [hu]

/-- Monotonicity relation `ExtendsGraph G G'`: `G.numV ≤ G'.numV` and every edge of `G` is
preserved in `G'`. -/
structure ExtendsGraph (G G' : HajosGraph) : Prop where
  le : G.numV ≤ G'.numV
  edge : ∀ u v : Fin G.numV, G.adj u v = true →
    G'.adj ⟨u.val, Nat.lt_of_lt_of_le u.isLt le⟩ ⟨v.val, Nat.lt_of_lt_of_le v.isLt le⟩ = true

/-- `ExtendsGraph` is reflexive. -/
theorem extendsGraph_refl (G : HajosGraph) : ExtendsGraph G G :=
  ⟨Nat.le_refl _, fun _ _ h => h⟩

/-- `ExtendsGraph` is transitive. -/
theorem extendsGraph_trans {G₁ G₂ G₃ : HajosGraph}
    (h₁₂ : ExtendsGraph G₁ G₂) (h₂₃ : ExtendsGraph G₂ G₃) : ExtendsGraph G₁ G₃ :=
  ⟨Nat.le_trans h₁₂.le h₂₃.le, fun u v huv => h₂₃.edge _ _ (h₁₂.edge u v huv)⟩

/-- Adding an edge extends the underlying graph. -/
theorem extendsGraph_addEdge (G : HajosGraph) (u v : Fin G.numV) (huv : u ≠ v) :
    ExtendsGraph G (addEdge G u v huv) :=
  ⟨Nat.le_refl _, fun x y hxy => by simp [addEdge, hxy]⟩

/-- Appending an empty-clause gadget extends the underlying graph. -/
theorem extendsGraph_addEmptyClause (G : HajosGraph) (h3 : 3 ≤ G.numV) :
    ExtendsGraph G (addEmptyClauseGadget G h3) :=
  ⟨Nat.le_succ _, fun x y hxy => by simp [addEmptyClauseGadget, x.isLt, y.isLt, hxy]⟩

/-- Appending a top OR-gadget extends the underlying graph. -/
theorem extendsGraph_addTopOr (G : HajosGraph) (a b : Fin G.numV) (h3 : 3 ≤ G.numV) :
    ExtendsGraph G (addTopOrGadget G a b h3) :=
  ⟨by dsimp [addTopOrGadget]; omega, fun x y hxy => by
    simp [addTopOrGadget, x.isLt, y.isLt, hxy]⟩

/-- Appending an intermediate OR-gadget extends the underlying graph. -/
theorem extendsGraph_addMidOr (G : HajosGraph) (a b : Fin G.numV) (h3 : 3 ≤ G.numV) :
    ExtendsGraph G (addMidOrGadget G a b h3) :=
  ⟨by dsimp [addMidOrGadget]; omega, fun x y hxy => by
    simp [addMidOrGadget, x.isLt, y.isLt, hxy]⟩

/-- Chain OR-gadgets onto `G` starting from accumulator vertex `acc` for a non-empty tail of
literals `ls` (using `litV : Lit N → Nat` with all literal indices `< G.numV`). -/
def addOrChain {N : Nat} (litV : Lit N → Nat) :
    (G : HajosGraph) → (3 ≤ G.numV) → (∀ l, litV l < G.numV) → (acc : Fin G.numV) →
    List (Lit N) → HajosGraph
  | G, _, _, _, [] => G
  | G, h3, hlit, acc, [l] =>
      addTopOrGadget G acc ⟨litV l, hlit l⟩ h3
  | G, h3, hlit, acc, l :: l' :: rest =>
      let G₁ := addMidOrGadget G acc ⟨litV l, hlit l⟩ h3
      have h3' : 3 ≤ G₁.numV := by dsimp [G₁, addMidOrGadget]; omega
      have hlit' : ∀ l₀, litV l₀ < G₁.numV := fun l₀ => by
        have := hlit l₀; dsimp [G₁, addMidOrGadget]; omega
      let o : Fin G₁.numV := ⟨G.numV + 2, by dsimp [G₁, addMidOrGadget]; omega⟩
      addOrChain litV G₁ h3' hlit' o (l' :: rest)

/-- Appending an OR-gadget chain extends the underlying graph. -/
theorem extendsGraph_addOrChain {N : Nat} (litV : Lit N → Nat) :
    ∀ (ls : List (Lit N)) (G : HajosGraph) (h3 : 3 ≤ G.numV) (hlit : ∀ l, litV l < G.numV)
      (acc : Fin G.numV),
      ExtendsGraph G (addOrChain litV G h3 hlit acc ls)
  | [], G, _, _, _ => extendsGraph_refl G
  | [l], G, h3, hlit, acc => extendsGraph_addTopOr G acc ⟨litV l, hlit l⟩ h3
  | l :: l' :: rest, G, h3, hlit, acc =>
      let G₁ := addMidOrGadget G acc ⟨litV l, hlit l⟩ h3
      have h1 := extendsGraph_addMidOr G acc ⟨litV l, hlit l⟩ h3
      have h2 := extendsGraph_addOrChain litV (l' :: rest) G₁
        (by dsimp [G₁, addMidOrGadget]; omega)
        (fun l₀ => by have := hlit l₀; dsimp [G₁, addMidOrGadget]; omega)
        ⟨G.numV + 2, by dsimp [G₁, addMidOrGadget]; omega⟩
      extendsGraph_trans h1 h2

/-- Vertex count bound for `addOrChain`: at most `3 * ls.length` fresh vertices. -/
theorem addOrChain_numV_le {N : Nat} (litV : Lit N → Nat) :
    ∀ (ls : List (Lit N)) (G : HajosGraph) (h3 : 3 ≤ G.numV) (hlit : ∀ l, litV l < G.numV)
      (acc : Fin G.numV),
      (addOrChain litV G h3 hlit acc ls).numV ≤ G.numV + 3 * ls.length
  | [], G, _, _, _ => by simp [addOrChain]
  | [l], G, h3, hlit, acc => by dsimp [addOrChain, addTopOrGadget]; omega
  | l :: l' :: rest, G, h3, hlit, acc => by
      dsimp only [addOrChain]
      have h := addOrChain_numV_le litV (l' :: rest)
        (addMidOrGadget G acc ⟨litV l, hlit l⟩ h3)
        (by dsimp [addMidOrGadget]; omega)
        (fun l₀ => by have := hlit l₀; dsimp [addMidOrGadget]; omega)
        ⟨G.numV + 2, by dsimp [addMidOrGadget]; omega⟩
      have hnv : (addMidOrGadget G acc ⟨litV l, hlit l⟩ h3).numV = G.numV + 3 := rfl
      exact Nat.le_trans h (by rw [hnv]; simp only [List.length_cons]; omega)

/-- Append the clause gadget for `c : Clause N` onto `G` (using literal indices `litV`). -/
def addClauseGadget {N : Nat} (litV : Lit N → Nat) (hge : ∀ l, 3 ≤ litV l)
    (G : HajosGraph) (h3 : 3 ≤ G.numV) (hlit : ∀ l, litV l < G.numV) :
    Clause N → HajosGraph
  | [] => addEmptyClauseGadget G h3
  | [l] =>
      addEdge G ⟨litV l, hlit l⟩ (palF G.numV h3) (fun heq => by
        have h1 := hge l; have h2 := congrArg Fin.val heq; dsimp [palF] at h2; omega)
  | l₁ :: l₂ :: rest =>
      addOrChain litV G h3 hlit ⟨litV l₁, hlit l₁⟩ (l₂ :: rest)

/-- Appending a single clause gadget extends the underlying graph. -/
theorem extendsGraph_addClauseGadget {N : Nat} (litV : Lit N → Nat) (hge : ∀ l, 3 ≤ litV l)
    (G : HajosGraph) (h3 : 3 ≤ G.numV) (hlit : ∀ l, litV l < G.numV) (c : Clause N) :
    ExtendsGraph G (addClauseGadget litV hge G h3 hlit c) := by
  cases c with
  | nil => exact extendsGraph_addEmptyClause G h3
  | cons l₁ rest =>
      cases rest with
      | nil =>
          exact extendsGraph_addEdge G ⟨litV l₁, hlit l₁⟩ (palF G.numV h3) (fun heq => by
            have h1 := hge l₁; have h2 := congrArg Fin.val heq; dsimp [palF] at h2; omega)
      | cons l₂ tail => exact extendsGraph_addOrChain litV (l₂ :: tail) G h3 hlit _

/-- Vertex count bound for `addClauseGadget`: at most `3 * c.length + 1` fresh vertices. -/
theorem addClauseGadget_numV_le {N : Nat} (litV : Lit N → Nat) (hge : ∀ l, 3 ≤ litV l)
    (G : HajosGraph) (h3 : 3 ≤ G.numV) (hlit : ∀ l, litV l < G.numV) (c : Clause N) :
    (addClauseGadget litV hge G h3 hlit c).numV ≤ G.numV + 3 * c.length + 1 := by
  cases c with
  | nil => dsimp [addClauseGadget, addEmptyClauseGadget]; omega
  | cons l₁ rest =>
      cases rest with
      | nil => dsimp [addClauseGadget, addEdge]; omega
      | cons l₂ tail =>
          have h := addOrChain_numV_le litV (l₂ :: tail) G h3 hlit ⟨litV l₁, hlit l₁⟩
          dsimp only [addClauseGadget]
          simp only [List.length_cons] at h ⊢
          omega

/-- Sequentially append gadgets for every clause in `cs : CNF N` onto `G`. -/
def addClauseList {N : Nat} (litV : Lit N → Nat) (hge : ∀ l, 3 ≤ litV l) :
    (G : HajosGraph) → (3 ≤ G.numV) → (∀ l, litV l < G.numV) → CNF N → HajosGraph
  | G, _, _, [] => G
  | G, h3, hlit, c :: cs =>
      let G₁ := addClauseGadget litV hge G h3 hlit c
      have hext := extendsGraph_addClauseGadget litV hge G h3 hlit c
      addClauseList litV hge G₁ (Nat.le_trans h3 hext.le)
        (fun l => Nat.lt_of_lt_of_le (hlit l) hext.le) cs

/-- Appending a list of clause gadgets extends the underlying graph. -/
theorem extendsGraph_addClauseList {N : Nat} (litV : Lit N → Nat) (hge : ∀ l, 3 ≤ litV l) :
    ∀ (cs : CNF N) (G : HajosGraph) (h3 : 3 ≤ G.numV) (hlit : ∀ l, litV l < G.numV),
      ExtendsGraph G (addClauseList litV hge G h3 hlit cs)
  | [], G, _, _ => extendsGraph_refl G
  | c :: cs, G, h3, hlit =>
      have h1 := extendsGraph_addClauseGadget litV hge G h3 hlit c
      have h2 := extendsGraph_addClauseList litV hge cs
        (addClauseGadget litV hge G h3 hlit c) (Nat.le_trans h3 h1.le)
        (fun l => Nat.lt_of_lt_of_le (hlit l) h1.le)
      extendsGraph_trans h1 h2

/-- Vertex count bound for `addClauseList`: at most `3 * cnfSize cs` fresh vertices. -/
theorem addClauseList_numV_le {N : Nat} (litV : Lit N → Nat) (hge : ∀ l, 3 ≤ litV l) :
    ∀ (cs : CNF N) (G : HajosGraph) (h3 : 3 ≤ G.numV) (hlit : ∀ l, litV l < G.numV),
      (addClauseList litV hge G h3 hlit cs).numV ≤ G.numV + 3 * cnfSize cs
  | [], G, _, _ => by simp [addClauseList, cnfSize]
  | c :: cs, G, h3, hlit => by
      dsimp only [addClauseList]
      have h1 := addClauseGadget_numV_le litV hge G h3 hlit c
      have hext := extendsGraph_addClauseGadget litV hge G h3 hlit c
      have h2 := addClauseList_numV_le litV hge cs
        (addClauseGadget litV hge G h3 hlit c) (Nat.le_trans h3 hext.le)
        (fun l => Nat.lt_of_lt_of_le (hlit l) hext.le)
      have hsz : cnfSize (c :: cs) = c.length + 1 + cnfSize cs := rfl
      omega

/-- **Levin/Karp `SAT → 3-Coloring` Reduction (`satTo3ColorGraph`):** maps any `n`-variable CNF
`cnf` to a finite simple graph whose `3`-colorability is equivalent to satisfiability of `cnf`. -/
def satTo3ColorGraph {n : Nat} (cnf : CNF n) : HajosGraph :=
  addClauseList baseLitV baseLitV_ge_three (baseSatGraph n) (by dsimp [baseSatGraph]; omega)
    baseLitV_lt cnf

/-- Linear vertex bound for `satTo3ColorGraph cnf`: `numV ≤ 3 + 2 * n + 3 * cnfSize cnf`. -/
theorem satTo3ColorGraph_numV_le {n : Nat} (cnf : CNF n) :
    (satTo3ColorGraph cnf).numV ≤ 3 + 2 * n + 3 * cnfSize cnf :=
  addClauseList_numV_le baseLitV baseLitV_ge_three cnf (baseSatGraph n)
    (by dsimp [baseSatGraph]; omega) baseLitV_lt

/-- `satTo3ColorGraph cnf` extends `baseSatGraph n`. -/
theorem extendsGraph_base_satTo3Color {n : Nat} (cnf : CNF n) :
    ExtendsGraph (baseSatGraph n) (satTo3ColorGraph cnf) :=
  extendsGraph_addClauseList baseLitV baseLitV_ge_three cnf (baseSatGraph n)
    (by dsimp [baseSatGraph]; omega) baseLitV_lt

/-! ### Exact 3-Coloring Semantics of `satTo3ColorGraph` -/

/-- Canonical palette color for a Boolean truth value (`true ↦ 0`, `false ↦ 1`). -/
private def boolToPalColor (b : Bool) : Fin 3 :=
  if b then ⟨0, by omega⟩ else ⟨1, by omega⟩

/-- Three distinct colors in `Fin 3` cover all of `Fin 3`. -/
private theorem fin3_eq_of_ne {a b c x : Fin 3}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : x = a ∨ x = b ∨ x = c := by
  omega

/-- Proper `3`-coloring of `addTopOrGadget G a b h3` implies `c a = c 0 ∨ c b = c 0` whenever
`c 0, c 1, c 2` are distinct and `c a, c b ≠ c 2`. -/
private theorem topOrGadget_sound {G : HajosGraph} {a b : Fin G.numV} {h3 : 3 ≤ G.numV}
    {col : Fin (addTopOrGadget G a b h3).numV → Fin 3}
    (hcol : IsProper3Coloring (addTopOrGadget G a b h3) col)
    (h01 : col ⟨0, by dsimp [addTopOrGadget]; omega⟩ ≠ col ⟨1, by dsimp [addTopOrGadget]; omega⟩)
    (h02 : col ⟨0, by dsimp [addTopOrGadget]; omega⟩ ≠ col ⟨2, by dsimp [addTopOrGadget]; omega⟩)
    (h12 : col ⟨1, by dsimp [addTopOrGadget]; omega⟩ ≠ col ⟨2, by dsimp [addTopOrGadget]; omega⟩)
    (ha2 : col ⟨a.val, by dsimp [addTopOrGadget]; omega⟩ ≠ col ⟨2, by dsimp [addTopOrGadget]; omega⟩)
    (hb2 : col ⟨b.val, by dsimp [addTopOrGadget]; omega⟩ ≠ col ⟨2, by dsimp [addTopOrGadget]; omega⟩) :
    col ⟨a.val, by dsimp [addTopOrGadget]; omega⟩ = col ⟨0, by dsimp [addTopOrGadget]; omega⟩ ∨
    col ⟨b.val, by dsimp [addTopOrGadget]; omega⟩ = col ⟨0, by dsimp [addTopOrGadget]; omega⟩ := by
  let p : Fin (addTopOrGadget G a b h3).numV := ⟨G.numV, by dsimp [addTopOrGadget]; omega⟩
  let q : Fin (addTopOrGadget G a b h3).numV := ⟨G.numV + 1, by dsimp [addTopOrGadget]; omega⟩
  let vT : Fin (addTopOrGadget G a b h3).numV := ⟨0, by dsimp [addTopOrGadget]; omega⟩
  let vF : Fin (addTopOrGadget G a b h3).numV := ⟨1, by dsimp [addTopOrGadget]; omega⟩
  let vB : Fin (addTopOrGadget G a b h3).numV := ⟨2, by dsimp [addTopOrGadget]; omega⟩
  let va : Fin (addTopOrGadget G a b h3).numV := ⟨a.val, by dsimp [addTopOrGadget]; omega⟩
  let vb : Fin (addTopOrGadget G a b h3).numV := ⟨b.val, by dsimp [addTopOrGadget]; omega⟩
  have hpq : col p ≠ col q := hcol p q (by simp [addTopOrGadget, p, q, edgeMatch_eq_self])
  have hpT : col p ≠ col vT := hcol p vT (by simp [addTopOrGadget, p, vT, edgeMatch_eq_self])
  have hqT : col q ≠ col vT := hcol q vT (by simp [addTopOrGadget, q, vT, edgeMatch_eq_self])
  have hap : col va ≠ col p := hcol va p (by simp [addTopOrGadget, va, p, edgeMatch_eq_self])
  have hbq : col vb ≠ col q := hcol vb q (by simp [addTopOrGadget, vb, q, edgeMatch_eq_self])
  rcases fin3_eq_of_ne h01 h02 h12 (x := col va) with haT | haF | haB
  · exact Or.inl haT
  · rcases fin3_eq_of_ne h01 h02 h12 (x := col vb) with hbT | hbF | hbB
    · exact Or.inr hbT
    · rcases fin3_eq_of_ne h01 h02 h12 (x := col p) with hp0 | hp1 | hp2
      · exact False.elim (hpT hp0)
      · exact False.elim (hap (haF.trans hp1.symm))
      · rcases fin3_eq_of_ne h01 h02 h12 (x := col q) with hq0 | hq1 | hq2
        · exact False.elim (hqT hq0)
        · exact False.elim (hbq (hbF.trans hq1.symm))
        · exact False.elim (hpq (hp2.trans hq2.symm))
    · exact False.elim (hb2 hbB)
  · exact False.elim (ha2 haB)

/-- Proper `3`-coloring of `addMidOrGadget G a b h3` satisfies `c o = c 0 → c a = c 0 ∨ c b = c 0`. -/
private theorem midOrGadget_sound {G : HajosGraph} {a b : Fin G.numV} {h3 : 3 ≤ G.numV}
    {col : Fin (addMidOrGadget G a b h3).numV → Fin 3}
    (hcol : IsProper3Coloring (addMidOrGadget G a b h3) col)
    (h01 : col ⟨0, by dsimp [addMidOrGadget]; omega⟩ ≠ col ⟨1, by dsimp [addMidOrGadget]; omega⟩)
    (h02 : col ⟨0, by dsimp [addMidOrGadget]; omega⟩ ≠ col ⟨2, by dsimp [addMidOrGadget]; omega⟩)
    (h12 : col ⟨1, by dsimp [addMidOrGadget]; omega⟩ ≠ col ⟨2, by dsimp [addMidOrGadget]; omega⟩)
    (ha2 : col ⟨a.val, by dsimp [addMidOrGadget]; omega⟩ ≠ col ⟨2, by dsimp [addMidOrGadget]; omega⟩)
    (hb2 : col ⟨b.val, by dsimp [addMidOrGadget]; omega⟩ ≠ col ⟨2, by dsimp [addMidOrGadget]; omega⟩)
    (hoT : col ⟨G.numV + 2, by dsimp [addMidOrGadget]; omega⟩ =
      col ⟨0, by dsimp [addMidOrGadget]; omega⟩) :
    col ⟨a.val, by dsimp [addMidOrGadget]; omega⟩ = col ⟨0, by dsimp [addMidOrGadget]; omega⟩ ∨
    col ⟨b.val, by dsimp [addMidOrGadget]; omega⟩ = col ⟨0, by dsimp [addMidOrGadget]; omega⟩ := by
  let p : Fin (addMidOrGadget G a b h3).numV := ⟨G.numV, by dsimp [addMidOrGadget]; omega⟩
  let q : Fin (addMidOrGadget G a b h3).numV := ⟨G.numV + 1, by dsimp [addMidOrGadget]; omega⟩
  let o : Fin (addMidOrGadget G a b h3).numV := ⟨G.numV + 2, by dsimp [addMidOrGadget]; omega⟩
  let va : Fin (addMidOrGadget G a b h3).numV := ⟨a.val, by dsimp [addMidOrGadget]; omega⟩
  let vb : Fin (addMidOrGadget G a b h3).numV := ⟨b.val, by dsimp [addMidOrGadget]; omega⟩
  have hpq : col p ≠ col q := hcol p q (by simp [addMidOrGadget, p, q, edgeMatch_eq_self])
  have hpo : col p ≠ col o := hcol p o (by simp [addMidOrGadget, p, o, edgeMatch_eq_self])
  have hqo : col q ≠ col o := hcol q o (by simp [addMidOrGadget, q, o, edgeMatch_eq_self])
  have hap : col va ≠ col p := hcol va p (by simp [addMidOrGadget, va, p, edgeMatch_eq_self])
  have hbq : col vb ≠ col q := hcol vb q (by simp [addMidOrGadget, vb, q, edgeMatch_eq_self])
  rcases fin3_eq_of_ne h01 h02 h12 (x := col va) with haT | haF | haB
  · exact Or.inl haT
  · rcases fin3_eq_of_ne h01 h02 h12 (x := col vb) with hbT | hbF | hbB
    · exact Or.inr hbT
    · rcases fin3_eq_of_ne h01 h02 h12 (x := col p) with hp0 | hp1 | hp2
      · exact False.elim (hpo (hp0.trans hoT.symm))
      · exact False.elim (hap (haF.trans hp1.symm))
      · rcases fin3_eq_of_ne h01 h02 h12 (x := col q) with hq0 | hq1 | hq2
        · exact False.elim (hqo (hq0.trans hoT.symm))
        · exact False.elim (hbq (hbF.trans hq1.symm))
        · exact False.elim (hpq (hp2.trans hq2.symm))
    · exact False.elim (hb2 hbB)
  · exact False.elim (ha2 haB)

/-- Soundness of `addOrChain`: any proper `3`-coloring of `addOrChain` forces either `acc` or some
literal in `ls` to carry the `vT` color `col 0`. -/
private theorem addOrChain_sound {N : Nat} (litV : Lit N → Nat) :
    ∀ (ls : List (Lit N)), ls ≠ [] → ∀ (G : HajosGraph) (h3 : 3 ≤ G.numV)
      (hlit : ∀ l, litV l < G.numV) (acc : Fin G.numV)
      (col : Fin (addOrChain litV G h3 hlit acc ls).numV → Fin 3),
      let G' := addOrChain litV G h3 hlit acc ls
      let hext := extendsGraph_addOrChain litV ls G h3 hlit acc
      IsProper3Coloring G' col →
      col ⟨0, by have := hext.le; omega⟩ ≠ col ⟨1, by have := hext.le; omega⟩ →
      col ⟨0, by have := hext.le; omega⟩ ≠ col ⟨2, by have := hext.le; omega⟩ →
      col ⟨1, by have := hext.le; omega⟩ ≠ col ⟨2, by have := hext.le; omega⟩ →
      col ⟨acc.val, Nat.lt_of_lt_of_le acc.isLt hext.le⟩ ≠ col ⟨2, by have := hext.le; omega⟩ →
      (∀ l, col ⟨litV l, Nat.lt_of_lt_of_le (hlit l) hext.le⟩ ≠ col ⟨2, by have := hext.le; omega⟩) →
      col ⟨acc.val, Nat.lt_of_lt_of_le acc.isLt hext.le⟩ = col ⟨0, by have := hext.le; omega⟩ ∨
      ∃ l ∈ ls, col ⟨litV l, Nat.lt_of_lt_of_le (hlit l) hext.le⟩ = col ⟨0, by have := hext.le; omega⟩
  | [], hne, _, _, _, _, _, _, _, _, _, _, _ => False.elim (hne rfl)
  | [l], _, G, h3, hlit, acc, col, hcol, h01, h02, h12, hacc2, hlit2 => by
      rcases topOrGadget_sound hcol h01 h02 h12 hacc2 (hlit2 l) with hA | hB
      · exact Or.inl hA
      · exact Or.inr ⟨l, List.mem_cons_self, hB⟩
  | l :: l' :: rest, _, G, h3, hlit, acc, col, hcol, h01, h02, h12, hacc2, hlit2 => by
      dsimp only [addOrChain] at col hcol h01 h02 h12 hacc2 hlit2 ⊢
      let G₁ := addMidOrGadget G acc ⟨litV l, hlit l⟩ h3
      have h3₁ : 3 ≤ G₁.numV := by dsimp [G₁, addMidOrGadget]; omega
      have hlit₁ : ∀ l₀, litV l₀ < G₁.numV := fun l₀ => by
        have := hlit l₀; dsimp [G₁, addMidOrGadget]; omega
      let o : Fin G₁.numV := ⟨G.numV + 2, by dsimp [G₁, addMidOrGadget]; omega⟩
      have hext2 := extendsGraph_addOrChain litV (l' :: rest) G₁ h3₁ hlit₁ o
      have hoB : col ⟨o.val, Nat.lt_of_lt_of_le o.isLt hext2.le⟩ ≠
          col ⟨2, Nat.lt_of_lt_of_le (by omega : 2 < G₁.numV) hext2.le⟩ := by
        apply hcol
        exact hext2.edge o ⟨2, by omega⟩ (by simp [G₁, addMidOrGadget, o, edgeMatch_eq_self])
      have hrec := addOrChain_sound litV (l' :: rest) (List.cons_ne_nil _ _) G₁ h3₁ hlit₁ o col
        hcol h01 h02 h12 hoB (fun l₀ => hlit2 l₀)
      rcases hrec with hoT | ⟨l₀, hl₀, hl₀T⟩
      · let col₁ : Fin G₁.numV → Fin 3 := fun x => col ⟨x.val, Nat.lt_of_lt_of_le x.isLt hext2.le⟩
        have hcol₁ : IsProper3Coloring G₁ col₁ := fun u v huv => hcol _ _ (hext2.edge u v huv)
        rcases midOrGadget_sound hcol₁ h01 h02 h12 hacc2 (hlit2 l) hoT with hA | hB
        · exact Or.inl hA
        · exact Or.inr ⟨l, List.mem_cons_self, hB⟩
      · exact Or.inr ⟨l₀, List.mem_cons_of_mem _ hl₀, hl₀T⟩

/-- Canonical closed `Fin 3` color constants (free of context variables for fast `decide`). -/
private def colC0 : Fin 3 := ⟨0, by decide⟩
private def colC1 : Fin 3 := ⟨1, by decide⟩
private def colC2 : Fin 3 := ⟨2, by decide⟩

/-- Extend a proper `3`-coloring `col` of `G` across `addTopOrGadget G a b h3` when `col` uses
palette `(0, 1, 2)` on `(vT, vF, vB)` and `col a = 0 ∨ col b = 0`. -/
private def extendColTopOr {G : HajosGraph} {a b : Fin G.numV} {h3 : 3 ≤ G.numV}
    (col : Fin G.numV → Fin 3) (x : Fin (addTopOrGadget G a b h3).numV) : Fin 3 :=
  if hx : x.val < G.numV then col ⟨x.val, hx⟩
  else if x.val = G.numV then
    if col a = colC0 then colC1 else colC2
  else
    if col a = colC0 then colC2 else colC1

private theorem extendColTopOr_proper {G : HajosGraph} {a b : Fin G.numV} {h3 : 3 ≤ G.numV}
    {col : Fin G.numV → Fin 3} (hcol : IsProper3Coloring G col)
    (hT : col ⟨0, by omega⟩ = colC0)
    (ha : col a = colC0 ∨ col a = colC1)
    (hb : col b = colC0 ∨ col b = colC1)
    (hOr : col a = colC0 ∨ col b = colC0) :
    IsProper3Coloring (addTopOrGadget G a b h3) (extendColTopOr col) := by
  intro u v huv
  dsimp only [addTopOrGadget] at huv
  simp only [Bool.or_eq_true] at huv
  have hAux : ∀ {x y : Fin (addTopOrGadget G a b h3).numV},
      (x.val = G.numV ∧ y.val = G.numV + 1) ∨
      (x.val = G.numV ∧ y.val = 0) ∨
      (x.val = G.numV + 1 ∧ y.val = 0) ∨
      (x.val = a.val ∧ y.val = G.numV) ∨
      (x.val = b.val ∧ y.val = G.numV + 1) →
      extendColTopOr col x ≠ extendColTopOr col y := by
    intro x y hcase
    rcases hcase with ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩
    · dsimp only [extendColTopOr]
      rw [dite_neg_eq (by omega : ¬ x.val < G.numV), dite_neg_eq (by omega : ¬ y.val < G.numV),
        ite_pos_eq hx, ite_neg_eq (by omega : ¬ y.val = G.numV)]
      rcases ha with ha | ha <;> rw [ha] <;> decide
    · dsimp only [extendColTopOr]
      rw [dite_neg_eq (by omega), dite_pos_eq (by omega), ite_pos_eq hx]
      have hy0 : (⟨y.val, by omega⟩ : Fin G.numV) = ⟨0, by omega⟩ := Fin.ext hy
      rw [hy0, hT]; rcases ha with ha | ha <;> rw [ha] <;> decide
    · dsimp only [extendColTopOr]
      rw [dite_neg_eq (by omega), dite_pos_eq (by omega), ite_neg_eq (by omega)]
      have hy0 : (⟨y.val, by omega⟩ : Fin G.numV) = ⟨0, by omega⟩ := Fin.ext hy
      rw [hy0, hT]; rcases ha with ha | ha <;> rw [ha] <;> decide
    · dsimp only [extendColTopOr]
      rw [dite_pos_eq (by have := a.isLt; omega), dite_neg_eq (by omega), ite_pos_eq hy]
      have hxa : (⟨x.val, by have := a.isLt; omega⟩ : Fin G.numV) = a := Fin.ext hx
      rw [hxa]
      rcases ha with ha | ha <;> rw [ha] <;> decide
    · dsimp only [extendColTopOr]
      rw [dite_pos_eq (by have := b.isLt; omega), dite_neg_eq (by omega), ite_neg_eq (by omega)]
      have hxb : (⟨x.val, by have := b.isLt; omega⟩ : Fin G.numV) = b := Fin.ext hx
      rw [hxb]
      rcases ha with ha | ha
      · rcases hb with hb | hb <;> rw [ha, hb] <;> decide
      · rcases hOr with ha0 | hb0
        · rw [ha] at ha0; cases ha0
        · rw [ha, hb0]; decide
  rcases huv with ((((hOld | h1) | h2) | h3') | h4) | h5
  · split_ifs at hOld with hu hv
    · dsimp only [extendColTopOr]; rw [dite_pos_eq hu, dite_pos_eq hv]; exact hcol _ _ hOld
  · rcases (edgeMatch_true_iff _ _ _ _).mp h1 with h | ⟨h1', h2'⟩
    · exact hAux (Or.inl h)
    · exact Ne.symm (hAux (Or.inl ⟨h2', h1'⟩))
  · rcases (edgeMatch_true_iff _ _ _ _).mp h2 with h | ⟨h1', h2'⟩
    · exact hAux (Or.inr (Or.inl h))
    · exact Ne.symm (hAux (Or.inr (Or.inl ⟨h2', h1'⟩)))
  · rcases (edgeMatch_true_iff _ _ _ _).mp h3' with h | ⟨h1', h2'⟩
    · exact hAux (Or.inr (Or.inr (Or.inl h)))
    · exact Ne.symm (hAux (Or.inr (Or.inr (Or.inl ⟨h2', h1'⟩))))
  · rcases (edgeMatch_true_iff _ _ _ _).mp h4 with h | ⟨h1', h2'⟩
    · exact hAux (Or.inr (Or.inr (Or.inr (Or.inl h))))
    · exact Ne.symm (hAux (Or.inr (Or.inr (Or.inr (Or.inl ⟨h2', h1'⟩)))))
  · rcases (edgeMatch_true_iff _ _ _ _).mp h5 with h | ⟨h1', h2'⟩
    · exact hAux (Or.inr (Or.inr (Or.inr (Or.inr h))))
    · exact Ne.symm (hAux (Or.inr (Or.inr (Or.inr (Or.inr ⟨h2', h1'⟩)))))

/-- Extend a proper `3`-coloring `col` of `G` across `addMidOrGadget G a b h3` so that the output
vertex `o = G.numV + 2` receives color `0` iff `col a = 0 ∨ col b = 0` (else `1`). -/
private def extendColMidOr {G : HajosGraph} {a b : Fin G.numV} {h3 : 3 ≤ G.numV}
    (col : Fin G.numV → Fin 3) (x : Fin (addMidOrGadget G a b h3).numV) : Fin 3 :=
  if hx : x.val < G.numV then col ⟨x.val, hx⟩
  else if x.val = G.numV then
    if col a = colC0 then colC1
    else if col b = colC0 then colC2
    else colC0
  else if x.val = G.numV + 1 then
    if col a ≠ colC0 ∧ col b = colC0 then colC1 else colC2
  else
    if col a = colC0 ∨ col b = colC0 then colC0 else colC1

private theorem extendColMidOr_proper {G : HajosGraph} {a b : Fin G.numV} {h3 : 3 ≤ G.numV}
    {col : Fin G.numV → Fin 3} (hcol : IsProper3Coloring G col)
    (hB : col ⟨2, by omega⟩ = colC2)
    (ha : col a = colC0 ∨ col a = colC1)
    (hb : col b = colC0 ∨ col b = colC1) :
    IsProper3Coloring (addMidOrGadget G a b h3) (extendColMidOr col) := by
  intro u v huv
  dsimp only [addMidOrGadget] at huv
  simp only [Bool.or_eq_true] at huv
  have hAux : ∀ {x y : Fin (addMidOrGadget G a b h3).numV},
      (x.val = G.numV ∧ y.val = G.numV + 1) ∨
      (x.val = G.numV ∧ y.val = G.numV + 2) ∨
      (x.val = G.numV + 1 ∧ y.val = G.numV + 2) ∨
      (x.val = a.val ∧ y.val = G.numV) ∨
      (x.val = b.val ∧ y.val = G.numV + 1) ∨
      (x.val = G.numV + 2 ∧ y.val = 2) →
      extendColMidOr col x ≠ extendColMidOr col y := by
    intro x y hcase
    rcases hcase with ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩
    · dsimp only [extendColMidOr]
      rw [dite_neg_eq (by omega : ¬ x.val < G.numV), dite_neg_eq (by omega : ¬ y.val < G.numV),
        ite_pos_eq hx, ite_neg_eq (by omega : ¬ y.val = G.numV), ite_pos_eq hy]
      rcases ha with ha | ha <;> rcases hb with hb | hb <;> rw [ha, hb] <;> decide
    · dsimp only [extendColMidOr]
      rw [dite_neg_eq (by omega : ¬ x.val < G.numV), dite_neg_eq (by omega : ¬ y.val < G.numV),
        ite_pos_eq hx, ite_neg_eq (by omega : ¬ y.val = G.numV),
        ite_neg_eq (by omega : ¬ y.val = G.numV + 1)]
      rcases ha with ha | ha <;> rcases hb with hb | hb <;> rw [ha, hb] <;> decide
    · dsimp only [extendColMidOr]
      rw [dite_neg_eq (by omega : ¬ x.val < G.numV), dite_neg_eq (by omega : ¬ y.val < G.numV),
        ite_neg_eq (by omega : ¬ x.val = G.numV), ite_pos_eq hx,
        ite_neg_eq (by omega : ¬ y.val = G.numV), ite_neg_eq (by omega : ¬ y.val = G.numV + 1)]
      rcases ha with ha | ha <;> rcases hb with hb | hb <;> rw [ha, hb] <;> decide
    · dsimp only [extendColMidOr]
      rw [dite_pos_eq (by have := a.isLt; omega), dite_neg_eq (by omega), ite_pos_eq hy]
      have hxa : (⟨x.val, by have := a.isLt; omega⟩ : Fin G.numV) = a := Fin.ext hx
      rw [hxa]
      rcases ha with ha | ha <;> rcases hb with hb | hb <;> rw [ha, hb] <;> decide
    · dsimp only [extendColMidOr]
      rw [dite_pos_eq (by have := b.isLt; omega), dite_neg_eq (by omega),
        ite_neg_eq (by omega), ite_pos_eq hy]
      have hxb : (⟨x.val, by have := b.isLt; omega⟩ : Fin G.numV) = b := Fin.ext hx
      rw [hxb]
      rcases ha with ha | ha <;> rcases hb with hb | hb <;> rw [ha, hb] <;> decide
    · dsimp only [extendColMidOr]
      rw [dite_neg_eq (by omega), dite_pos_eq (by omega), ite_neg_eq (by omega), ite_neg_eq (by omega)]
      have hy2 : (⟨y.val, by omega⟩ : Fin G.numV) = ⟨2, by omega⟩ := Fin.ext hy
      rw [hy2, hB]
      rcases ha with ha | ha <;> rcases hb with hb | hb <;> rw [ha, hb] <;> decide
  rcases huv with (((((hOld | h1) | h2) | h3') | h4) | h5) | h6
  · split_ifs at hOld with hu hv
    · dsimp only [extendColMidOr]; rw [dite_pos_eq hu, dite_pos_eq hv]; exact hcol _ _ hOld
  · rcases (edgeMatch_true_iff _ _ _ _).mp h1 with h | ⟨h1', h2'⟩
    · exact hAux (Or.inl h)
    · exact Ne.symm (hAux (Or.inl ⟨h2', h1'⟩))
  · rcases (edgeMatch_true_iff _ _ _ _).mp h2 with h | ⟨h1', h2'⟩
    · exact hAux (Or.inr (Or.inl h))
    · exact Ne.symm (hAux (Or.inr (Or.inl ⟨h2', h1'⟩)))
  · rcases (edgeMatch_true_iff _ _ _ _).mp h3' with h | ⟨h1', h2'⟩
    · exact hAux (Or.inr (Or.inr (Or.inl h)))
    · exact Ne.symm (hAux (Or.inr (Or.inr (Or.inl ⟨h2', h1'⟩))))
  · rcases (edgeMatch_true_iff _ _ _ _).mp h4 with h | ⟨h1', h2'⟩
    · exact hAux (Or.inr (Or.inr (Or.inr (Or.inl h))))
    · exact Ne.symm (hAux (Or.inr (Or.inr (Or.inr (Or.inl ⟨h2', h1'⟩)))))
  · rcases (edgeMatch_true_iff _ _ _ _).mp h5 with h | ⟨h1', h2'⟩
    · exact hAux (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
    · exact Ne.symm (hAux (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h2', h1'⟩))))))
  · rcases (edgeMatch_true_iff _ _ _ _).mp h6 with h | ⟨h1', h2'⟩
    · exact hAux (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))
    · exact Ne.symm (hAux (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h2', h1'⟩))))))

private theorem addOrChain_extend_col {N : Nat} (litV : Lit N → Nat) :
    ∀ (ls : List (Lit N)) (G : HajosGraph) (h3 : 3 ≤ G.numV) (hlit : ∀ l, litV l < G.numV)
      (acc : Fin G.numV) (col : Fin G.numV → Fin 3),
      IsProper3Coloring G col →
      col ⟨0, by omega⟩ = ⟨0, by omega⟩ →
      col ⟨1, by omega⟩ = ⟨1, by omega⟩ →
      col ⟨2, by omega⟩ = ⟨2, by omega⟩ →
      (col acc = ⟨0, by omega⟩ ∨ col acc = ⟨1, by omega⟩) →
      (∀ l, col ⟨litV l, hlit l⟩ = ⟨0, by omega⟩ ∨ col ⟨litV l, hlit l⟩ = ⟨1, by omega⟩) →
      (col acc = ⟨0, by omega⟩ ∨ ∃ l ∈ ls, col ⟨litV l, hlit l⟩ = ⟨0, by omega⟩) →
      let G' := addOrChain litV G h3 hlit acc ls
      let hext := extendsGraph_addOrChain litV ls G h3 hlit acc
      ∃ col' : Fin G'.numV → Fin 3,
        IsProper3Coloring G' col' ∧
        ∀ x : Fin G.numV, col' ⟨x.val, Nat.lt_of_lt_of_le x.isLt hext.le⟩ = col x
  | [], G, _, _, _, col, hcol, _, _, _, _, _, _ => ⟨col, hcol, fun _ => rfl⟩
  | [l], G, h3, hlit, acc, col, hcol, hT, _, _, hacc, hlitC, hSat => by
      have hOr : col acc = ⟨0, by omega⟩ ∨ col ⟨litV l, hlit l⟩ = ⟨0, by omega⟩ := by
        rcases hSat with h | ⟨l', hl', hl'0⟩
        · exact Or.inl h
        · rw [List.mem_singleton.mp hl'] at hl'0; exact Or.inr hl'0
      exact ⟨extendColTopOr col, extendColTopOr_proper hcol hT hacc (hlitC l) hOr,
        fun x => dite_pos_eq x.isLt⟩
  | l :: l' :: rest, G, h3, hlit, acc, col, hcol, hT, hF, hB, hacc, hlitC, hSat => by
      let G₁ := addMidOrGadget G acc ⟨litV l, hlit l⟩ h3
      have h3₁ : 3 ≤ G₁.numV := by dsimp [G₁, addMidOrGadget]; omega
      have hlit₁ : ∀ l₀, litV l₀ < G₁.numV := fun l₀ => by
        have := hlit l₀; dsimp [G₁, addMidOrGadget]; omega
      let o : Fin G₁.numV := ⟨G.numV + 2, by dsimp [G₁, addMidOrGadget]; omega⟩
      let col₁ : Fin G₁.numV → Fin 3 := extendColMidOr col
      have hcol₁ : IsProper3Coloring G₁ col₁ := extendColMidOr_proper hcol hB hacc (hlitC l)
      have hOld₁ : ∀ x : Fin G.numV, col₁ ⟨x.val, by dsimp [G₁, addMidOrGadget]; omega⟩ = col x :=
        fun x => dite_pos_eq x.isLt
      have hoVal : col₁ o =
          if col acc = ⟨0, by omega⟩ ∨ col ⟨litV l, hlit l⟩ = ⟨0, by omega⟩
          then ⟨0, by omega⟩ else ⟨1, by omega⟩ := by
        dsimp only [col₁, extendColMidOr, o]
        rw [dite_neg_eq (by omega : ¬ G.numV + 2 < G.numV),
          ite_neg_eq (by omega : ¬ G.numV + 2 = G.numV),
          ite_neg_eq (by omega : ¬ G.numV + 2 = G.numV + 1)]
        rfl
      have ho01 : col₁ o = ⟨0, by omega⟩ ∨ col₁ o = ⟨1, by omega⟩ := by
        rw [hoVal]; split <;> simp
      have hSat₁ : col₁ o = ⟨0, by omega⟩ ∨
          ∃ l₀ ∈ l' :: rest, col₁ ⟨litV l₀, hlit₁ l₀⟩ = ⟨0, by omega⟩ := by
        rcases hSat with hA | ⟨l₀, hl₀, hl₀0⟩
        · left; rw [hoVal, ite_pos_eq (Or.inl hA)]
        · rcases List.mem_cons.mp hl₀ with rfl | htail
          · left; rw [hoVal, ite_pos_eq (Or.inr hl₀0)]
          · right; refine ⟨l₀, htail, ?_⟩
            rw [hOld₁ ⟨litV l₀, hlit l₀⟩]; exact hl₀0
      obtain ⟨col', hcol', hAgree⟩ := addOrChain_extend_col litV (l' :: rest) G₁ h3₁ hlit₁ o col₁
        hcol₁ (by rw [hOld₁ ⟨0, by omega⟩]; exact hT) (by rw [hOld₁ ⟨1, by omega⟩]; exact hF)
        (by rw [hOld₁ ⟨2, by omega⟩]; exact hB) ho01
        (fun l₀ => by rw [hOld₁ ⟨litV l₀, hlit l₀⟩]; exact hlitC l₀) hSat₁
      refine ⟨col', hcol', fun x => ?_⟩
      have h1 := hAgree ⟨x.val, by dsimp [G₁, addMidOrGadget]; omega⟩
      rw [hOld₁ x] at h1
      exact h1

private theorem addClauseList_extend_col {N : Nat} (litV : Lit N → Nat) (hge : ∀ l, 3 ≤ litV l)
    (α : Assignment N) :
    ∀ (cs : CNF N) (G : HajosGraph) (h3 : 3 ≤ G.numV) (hlit : ∀ l, litV l < G.numV)
      (col : Fin G.numV → Fin 3),
      IsProper3Coloring G col →
      col ⟨0, by omega⟩ = ⟨0, by omega⟩ →
      col ⟨1, by omega⟩ = ⟨1, by omega⟩ →
      col ⟨2, by omega⟩ = ⟨2, by omega⟩ →
      (∀ l, col ⟨litV l, hlit l⟩ = boolToPalColor (l.eval α)) →
      cs.eval α = true →
      let G' := addClauseList litV hge G h3 hlit cs
      let hext := extendsGraph_addClauseList litV hge cs G h3 hlit
      ∃ col' : Fin G'.numV → Fin 3,
        IsProper3Coloring G' col' ∧
        ∀ x : Fin G.numV, col' ⟨x.val, Nat.lt_of_lt_of_le x.isLt hext.le⟩ = col x
  | [], G, _, _, col, hcol, _, _, _, _, _ => ⟨col, hcol, fun _ => rfl⟩
  | c :: cs, G, h3, hlit, col, hcol, hT, hF, hB, hLitCol, hEval => by
      simp only [CNF.eval, List.all_cons, Bool.and_eq_true] at hEval
      have hC := hEval.1; have hCs := hEval.2
      let G₁ := addClauseGadget litV hge G h3 hlit c
      have hext1 := extendsGraph_addClauseGadget litV hge G h3 hlit c
      have hStep : ∃ col₁ : Fin G₁.numV → Fin 3,
          IsProper3Coloring G₁ col₁ ∧
          ∀ x : Fin G.numV, col₁ ⟨x.val, Nat.lt_of_lt_of_le x.isLt hext1.le⟩ = col x := by
        cases c with
        | nil => simp [Clause.eval] at hC
        | cons l₁ rest =>
            cases rest with
            | nil =>
                simp only [Clause.eval, List.any_cons, List.any_nil, Bool.or_false] at hC
                refine ⟨col, ?_, fun _ => rfl⟩
                intro u v huv
                dsimp only [G₁, addClauseGadget, addEdge] at huv
                simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at huv
                rcases huv with (hOld | ⟨hu, hv⟩) | ⟨hu, hv⟩
                · exact hcol u v hOld
                · rw [hu, hv, hLitCol l₁, hC]; dsimp [boolToPalColor, palF]; rw [hF]; intro h; cases h
                · rw [hu, hv, hLitCol l₁, hC]; dsimp [boolToPalColor, palF]; rw [hF]; intro h; cases h
            | cons l₂ tail =>
                have hlit01 : ∀ l, col ⟨litV l, hlit l⟩ = ⟨0, by omega⟩ ∨
                    col ⟨litV l, hlit l⟩ = ⟨1, by omega⟩ := fun l => by
                  rw [hLitCol l]; dsimp [boolToPalColor]; cases l.eval α <;> simp
                have hSat : col ⟨litV l₁, hlit l₁⟩ = ⟨0, by omega⟩ ∨
                    ∃ l ∈ l₂ :: tail, col ⟨litV l, hlit l⟩ = ⟨0, by omega⟩ := by
                  change (l₁.eval α || (l₂ :: tail).any (fun l => l.eval α)) = true at hC
                  rw [Bool.or_eq_true] at hC
                  rcases hC with h1 | hRest
                  · left; rw [hLitCol l₁, h1]; rfl
                  · right
                    obtain ⟨l, hl, hlT⟩ := List.any_eq_true.mp hRest
                    exact ⟨l, hl, by rw [hLitCol l, hlT]; rfl⟩
                exact addOrChain_extend_col litV (l₂ :: tail) G h3 hlit ⟨litV l₁, hlit l₁⟩ col
                  hcol hT hF hB (hlit01 l₁) hlit01 hSat
      obtain ⟨col₁, hcol₁, hAg1⟩ := hStep
      obtain ⟨col₂, hcol₂, hAg2⟩ := addClauseList_extend_col litV hge α cs G₁
        (Nat.le_trans h3 hext1.le) (fun l => Nat.lt_of_lt_of_le (hlit l) hext1.le) col₁
        hcol₁ (by rw [hAg1 ⟨0, by omega⟩]; exact hT) (by rw [hAg1 ⟨1, by omega⟩]; exact hF)
        (by rw [hAg1 ⟨2, by omega⟩]; exact hB)
        (fun l => by rw [hAg1 ⟨litV l, hlit l⟩]; exact hLitCol l) hCs
      refine ⟨col₂, hcol₂, fun x => ?_⟩
      have h1 := hAg2 ⟨x.val, Nat.lt_of_lt_of_le x.isLt hext1.le⟩
      rw [hAg1 x] at h1
      exact h1

private theorem addClauseList_sound_aux {N : Nat} (litV : Lit N → Nat) (hge : ∀ l, 3 ≤ litV l) :
    ∀ (cs : CNF N) (G : HajosGraph) (h3 : 3 ≤ G.numV) (hlit : ∀ l, litV l < G.numV)
      (col : Fin (addClauseList litV hge G h3 hlit cs).numV → Fin 3),
      let G' := addClauseList litV hge G h3 hlit cs
      let hext := extendsGraph_addClauseList litV hge cs G h3 hlit
      IsProper3Coloring G' col →
      col ⟨0, by have := hext.le; omega⟩ ≠ col ⟨1, by have := hext.le; omega⟩ →
      col ⟨0, by have := hext.le; omega⟩ ≠ col ⟨2, by have := hext.le; omega⟩ →
      col ⟨1, by have := hext.le; omega⟩ ≠ col ⟨2, by have := hext.le; omega⟩ →
      (∀ l, col ⟨litV l, Nat.lt_of_lt_of_le (hlit l) hext.le⟩ ≠ col ⟨2, by have := hext.le; omega⟩) →
      ∀ c ∈ cs, ∃ l ∈ c,
        col ⟨litV l, Nat.lt_of_lt_of_le (hlit l) hext.le⟩ = col ⟨0, by have := hext.le; omega⟩
  | [], _, _, _, _, _, _, _, _, _, _, hc => nomatch hc
  | c :: cs, G, h3, hlit, col, hcol, h01, h02, h12, hlit2, d, hd => by
      let G₁ := addClauseGadget litV hge G h3 hlit c
      have hext1 := extendsGraph_addClauseGadget litV hge G h3 hlit c
      have hext2 := extendsGraph_addClauseList litV hge cs G₁
        (Nat.le_trans h3 hext1.le) (fun l => Nat.lt_of_lt_of_le (hlit l) hext1.le)
      rcases List.mem_cons.mp hd with rfl | htail
      · let col₁ : Fin G₁.numV → Fin 3 := fun x => col ⟨x.val, Nat.lt_of_lt_of_le x.isLt hext2.le⟩
        have hcol₁ : IsProper3Coloring G₁ col₁ := fun u v huv => hcol _ _ (hext2.edge u v huv)
        cases d with
        | nil =>
            have hG13 : 3 ≤ G₁.numV := Nat.le_trans h3 hext1.le
            let w : Fin G₁.numV := ⟨G.numV, by dsimp [G₁, addClauseGadget, addEmptyClauseGadget]; omega⟩
            have hw0 : col₁ w ≠ col₁ ⟨0, by omega⟩ :=
              hcol₁ w ⟨0, by omega⟩ (by simp [G₁, addClauseGadget, addEmptyClauseGadget, w, edgeMatch_eq_self])
            have hw1 : col₁ w ≠ col₁ ⟨1, by omega⟩ :=
              hcol₁ w ⟨1, by omega⟩ (by simp [G₁, addClauseGadget, addEmptyClauseGadget, w, edgeMatch_eq_self])
            have hw2 : col₁ w ≠ col₁ ⟨2, by omega⟩ :=
              hcol₁ w ⟨2, by omega⟩ (by simp [G₁, addClauseGadget, addEmptyClauseGadget, w, edgeMatch_eq_self])
            rcases fin3_eq_of_ne h01 h02 h12 (x := col₁ w) with h | h | h
            · exact False.elim (hw0 h)
            · exact False.elim (hw1 h)
            · exact False.elim (hw2 h)
        | cons l₁ rest =>
            cases rest with
            | nil =>
                have hG13 : 3 ≤ G₁.numV := Nat.le_trans h3 hext1.le
                have hne1 : col₁ ⟨litV l₁, hlit l₁⟩ ≠ col₁ ⟨1, by omega⟩ :=
                  hcol₁ _ _ (by simp [G₁, addClauseGadget, addEdge, palF])
                rcases fin3_eq_of_ne h01 h02 h12 (x := col₁ ⟨litV l₁, hlit l₁⟩) with h0 | h1 | h2
                · exact ⟨l₁, List.mem_cons_self, h0⟩
                · exact False.elim (hne1 h1)
                · exact False.elim (hlit2 l₁ h2)
            | cons l₂ tail =>
                rcases addOrChain_sound litV (l₂ :: tail) (List.cons_ne_nil _ _) G h3 hlit
                  ⟨litV l₁, hlit l₁⟩ col₁ hcol₁ h01 h02 h12 (hlit2 l₁) (fun l => hlit2 l) with
                  hA | ⟨l, hl, hl0⟩
                · exact ⟨l₁, List.mem_cons_self, hA⟩
                · exact ⟨l, List.mem_cons_of_mem _ hl, hl0⟩
      · exact addClauseList_sound_aux litV hge cs G₁ (Nat.le_trans h3 hext1.le)
          (fun l => Nat.lt_of_lt_of_le (hlit l) hext1.le) col hcol h01 h02 h12 hlit2 d htail

/-- **Exact Semantic Equivalence (`satTo3ColorGraph_sat_iff`):** `cnf` is satisfiable iff
`satTo3ColorGraph cnf` is properly `3`-colorable. -/
theorem satTo3ColorGraph_sat_iff {n : Nat} (cnf : CNF n) :
    (∃ α : Assignment n, cnf.eval α = true) ↔ Is3Colorable (satTo3ColorGraph cnf) := by
  constructor
  · rintro ⟨α, hα⟩
    let col0 : Fin (baseSatGraph n).numV → Fin 3 := fun x =>
      if x.val = 0 then ⟨0, by omega⟩
      else if x.val = 1 then ⟨1, by omega⟩
      else if x.val = 2 then ⟨2, by omega⟩
      else
        let idx := (x.val - 3) / 2
        let isPos := decide ((x.val - 3) % 2 = 0)
        if hi : idx < n then
          boolToPalColor (if isPos then α ⟨idx, hi⟩ else !(α ⟨idx, hi⟩))
        else ⟨0, by omega⟩
    have hcol0 : IsProper3Coloring (baseSatGraph n) col0 := by
      intro u v huv
      dsimp only [baseSatGraph] at huv
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at huv
      rcases huv with ((((h01 | h02) | h12) | ⟨hu3, hv2⟩) | ⟨hu2, hv3⟩) | ⟨⟨⟨hu3, hv3⟩, hdiv⟩, hne⟩
      · rcases (edgeMatch_true_iff _ _ _ _).mp h01 with ⟨hu, hv⟩ | ⟨hu, hv⟩ <;>
          simp [col0, hu, hv]
      · rcases (edgeMatch_true_iff _ _ _ _).mp h02 with ⟨hu, hv⟩ | ⟨hu, hv⟩ <;>
          simp [col0, hu, hv]
      · rcases (edgeMatch_true_iff _ _ _ _).mp h12 with ⟨hu, hv⟩ | ⟨hu, hv⟩ <;>
          simp [col0, hu, hv]
      · dsimp only [col0]
        rw [ite_neg_eq (by omega), ite_neg_eq (by omega), ite_neg_eq (by omega),
          ite_neg_eq (by omega), ite_neg_eq (by omega), ite_pos_eq hv2]
        have hi : (u.val - 3) / 2 < n := by have := u.isLt; dsimp [baseSatGraph] at this; omega
        rw [dite_pos_eq hi]; dsimp [boolToPalColor]
        cases (if decide ((u.val - 3) % 2 = 0) = true then α ⟨(u.val - 3) / 2, hi⟩
               else !α ⟨(u.val - 3) / 2, hi⟩) <;> intro h <;> cases h
      · dsimp only [col0]
        rw [ite_neg_eq (by omega), ite_neg_eq (by omega), ite_pos_eq hu2,
          ite_neg_eq (by omega), ite_neg_eq (by omega), ite_neg_eq (by omega)]
        have hi : (v.val - 3) / 2 < n := by have := v.isLt; dsimp [baseSatGraph] at this; omega
        rw [dite_pos_eq hi]; dsimp [boolToPalColor]
        cases (if decide ((v.val - 3) % 2 = 0) = true then α ⟨(v.val - 3) / 2, hi⟩
               else !α ⟨(v.val - 3) / 2, hi⟩) <;> intro h <;> cases h
      · dsimp only [col0]
        rw [ite_neg_eq (by omega), ite_neg_eq (by omega), ite_neg_eq (by omega),
          ite_neg_eq (by omega), ite_neg_eq (by omega), ite_neg_eq (by omega)]
        have hiU : (u.val - 3) / 2 < n := by have := u.isLt; dsimp [baseSatGraph] at this; omega
        have hiV : (v.val - 3) / 2 < n := by have := v.isLt; dsimp [baseSatGraph] at this; omega
        rw [dite_pos_eq hiU, dite_pos_eq hiV]
        have hfin : (⟨(u.val - 3) / 2, hiU⟩ : Fin n) = ⟨(v.val - 3) / 2, hiV⟩ := Fin.ext hdiv
        rw [hfin]
        have hpar : (u.val - 3) % 2 ≠ (v.val - 3) % 2 := by omega
        have hmodU : (u.val - 3) % 2 = 0 ∨ (u.val - 3) % 2 = 1 := by omega
        have hmodV : (v.val - 3) % 2 = 0 ∨ (v.val - 3) % 2 = 1 := by omega
        rcases hmodU with hU0 | hU1 <;> rcases hmodV with hV0 | hV1
        · exact False.elim (hpar (hU0.trans hV0.symm))
        · simp only [hU0, hV1, decide_true, decide_false, ↓reduceIte, Bool.false_eq_true]
          cases α ⟨(v.val - 3) / 2, hiV⟩ <;> intro h <;> cases h
        · simp only [hU1, hV0, decide_true, decide_false, ↓reduceIte, Bool.false_eq_true]
          cases α ⟨(v.val - 3) / 2, hiV⟩ <;> intro h <;> cases h
        · exact False.elim (hpar (hU1.trans hV1.symm))
    have hLitCol : ∀ l : Lit n, col0 ⟨baseLitV l, baseLitV_lt l⟩ = boolToPalColor (l.eval α) := by
      intro l
      rcases l with ⟨v, (_ | _)⟩
      · have hvEq : (⟨baseLitV { var := v, sign := false }, baseLitV_lt _⟩ :
            Fin (baseSatGraph n).numV) =
            ⟨3 + 2 * v.val + 1, by dsimp [baseSatGraph]; omega⟩ := by
          apply Fin.ext; rfl
        rw [hvEq]; dsimp only [col0, Lit.eval]
        rw [ite_neg_eq (by omega), ite_neg_eq (by omega), ite_neg_eq (by omega)]
        have hd : (3 + 2 * v.val + 1 - 3) / 2 = v.val := by omega
        have hm : (3 + 2 * v.val + 1 - 3) % 2 = 1 := by omega
        have hi : (3 + 2 * v.val + 1 - 3) / 2 < n := by rw [hd]; exact v.isLt
        rw [dite_pos_eq hi, hm]
        have hfv : (⟨(3 + 2 * v.val + 1 - 3) / 2, hi⟩ : Fin n) = v := Fin.ext hd
        rw [hfv]; simp only [Nat.one_ne_zero, decide_false, Bool.false_eq_true, ↓reduceIte]
        cases α v <;> rfl
      · have hvEq : (⟨baseLitV { var := v, sign := true }, baseLitV_lt _⟩ :
            Fin (baseSatGraph n).numV) =
            ⟨3 + 2 * v.val, by dsimp [baseSatGraph]; omega⟩ := by
          apply Fin.ext; rfl
        rw [hvEq]; dsimp only [col0, Lit.eval]
        rw [ite_neg_eq (by omega), ite_neg_eq (by omega), ite_neg_eq (by omega)]
        have hd : (3 + 2 * v.val - 3) / 2 = v.val := by omega
        have hm : (3 + 2 * v.val - 3) % 2 = 0 := by omega
        have hi : (3 + 2 * v.val - 3) / 2 < n := by rw [hd]; exact v.isLt
        rw [dite_pos_eq hi, hm]
        have hfv : (⟨(3 + 2 * v.val - 3) / 2, hi⟩ : Fin n) = v := Fin.ext hd
        rw [hfv]; simp only [decide_true, ↓reduceIte]
        cases α v <;> rfl
    obtain ⟨col', hcol', _⟩ := addClauseList_extend_col baseLitV baseLitV_ge_three α cnf
      (baseSatGraph n) (by dsimp [baseSatGraph]; omega) baseLitV_lt col0 hcol0 rfl rfl rfl
      hLitCol hα
    exact ⟨col', hcol'⟩
  · rintro ⟨col, hcol⟩
    have hext := extendsGraph_base_satTo3Color cnf
    have hpal := baseSatGraph_pal_adj n
    have h01 : col ⟨0, by have := hext.le; dsimp [baseSatGraph] at this; omega⟩ ≠
        col ⟨1, by have := hext.le; dsimp [baseSatGraph] at this; omega⟩ :=
      hcol _ _ (hext.edge _ _ hpal.1)
    have h02 : col ⟨0, by have := hext.le; dsimp [baseSatGraph] at this; omega⟩ ≠
        col ⟨2, by have := hext.le; dsimp [baseSatGraph] at this; omega⟩ :=
      hcol _ _ (hext.edge _ _ hpal.2.1)
    have h12 : col ⟨1, by have := hext.le; dsimp [baseSatGraph] at this; omega⟩ ≠
        col ⟨2, by have := hext.le; dsimp [baseSatGraph] at this; omega⟩ :=
      hcol _ _ (hext.edge _ _ hpal.2.2)
    have hlit2 : ∀ l : Lit n,
        col ⟨baseLitV l, Nat.lt_of_lt_of_le (baseLitV_lt l) hext.le⟩ ≠
        col ⟨2, by have := hext.le; dsimp [baseSatGraph] at this; omega⟩ := fun l =>
      hcol _ _ (hext.edge _ _ (baseSatGraph_lit_adj_B l))
    let α : Assignment n := fun i =>
      decide (col ⟨basePosV i, Nat.lt_of_lt_of_le (by dsimp [baseSatGraph, basePosV]; omega) hext.le⟩ =
        col ⟨0, by have := hext.le; dsimp [baseSatGraph] at this; omega⟩)
    refine ⟨α, (CNF.eval_eq_true_iff cnf α).mpr fun c hc => ?_⟩
    obtain ⟨l, hl, hl0⟩ := addClauseList_sound_aux baseLitV baseLitV_ge_three cnf
      (baseSatGraph n) (by dsimp [baseSatGraph]; omega) baseLitV_lt col hcol h01 h02 h12 hlit2 c hc
    apply (Clause.eval_eq_true_iff c α).mpr
    refine ⟨l, hl, ?_⟩
    rcases l with ⟨v, (_ | _)⟩
    · dsimp only [Lit.eval, α]
      have hpair : col ⟨basePosV v, Nat.lt_of_lt_of_le (by dsimp [baseSatGraph, basePosV]; omega) hext.le⟩ ≠
          col ⟨baseNegV v, Nat.lt_of_lt_of_le (by dsimp [baseSatGraph, baseNegV]; omega) hext.le⟩ :=
        hcol _ _ (hext.edge _ _ (baseSatGraph_pair_adj v))
      have hposNe : col ⟨basePosV v, Nat.lt_of_lt_of_le (by dsimp [baseSatGraph, basePosV]; omega) hext.le⟩ ≠
          col ⟨0, by have := hext.le; dsimp [baseSatGraph] at this; omega⟩ := by
        intro hEq; exact hpair (hEq.trans hl0.symm)
      simp [hposNe]
    · dsimp only [Lit.eval, α]
      have hl0' : col ⟨basePosV v, Nat.lt_of_lt_of_le (by dsimp [baseSatGraph, basePosV]; omega) hext.le⟩ =
          col ⟨0, by have := hext.le; dsimp [baseSatGraph] at this; omega⟩ := hl0
      simp only [hl0', decide_true, beq_self_eq_true]

/-- **Unsatisfiability Equivalence (`satTo3ColorGraph_unsat_iff`):** `cnf` is unsatisfiable iff
`satTo3ColorGraph cnf` is non-`3`-colorable. -/
theorem satTo3ColorGraph_unsat_iff {n : Nat} (cnf : CNF n) :
    cnf.Unsatisfiable ↔ ¬ Is3Colorable (satTo3ColorGraph cnf) := by
  rw [← satTo3ColorGraph_sat_iff cnf]
  constructor
  · rintro hU ⟨α, hα⟩; have hF := hU α; rw [hF] at hα; cases hα
  · intro hNS α
    cases h : cnf.eval α with
    | false => rfl
    | true => exact False.elim (hNS ⟨α, h⟩)

/-! ## Section 2: Choice-Free Hajós Simulation of DAG Resolution (`dagResToHajos`) -/

/-- Palette invariant `HasPalette G`: `3 ≤ G.numV` and `{0, 1, 2}` forms a triangle in `G`. -/
structure HasPalette (G : HajosGraph) : Prop where
  h3 : 3 ≤ G.numV
  h01 : G.adj (palT G.numV h3) (palF G.numV h3) = true
  h02 : G.adj (palT G.numV h3) (palB G.numV h3) = true
  h12 : G.adj (palF G.numV h3) (palB G.numV h3) = true

/-- Monotonicity: a palette triangle lifts along any `ExtendsGraph` inclusion. -/
theorem HasPalette.lift {G G' : HajosGraph} (hp : HasPalette G) (hext : ExtendsGraph G G') :
    HasPalette G' where
  h3 := Nat.le_trans hp.h3 hext.le
  h01 := hext.edge _ _ hp.h01
  h02 := hext.edge _ _ hp.h02
  h12 := hext.edge _ _ hp.h12

/-- Abstract layout of `N` propositional variables inside a Hajós graph `G`: palette triangle plus
complementary literal vertices `litV l ≥ 3` adjacent to `vB` and to each other. -/
structure SatGraphLayout (N : Nat) (G : HajosGraph) where
  pal : HasPalette G
  litV : Lit N → Fin G.numV
  litGe : ∀ l, 3 ≤ (litV l).val
  litAdjB : ∀ l, G.adj (litV l) (palB G.numV pal.h3) = true
  litPair : ∀ v : Fin N, G.adj (litV ⟨v, true⟩) (litV ⟨v, false⟩) = true

/-- Lift a `SatGraphLayout N G` along `ExtendsGraph G G'`. -/
def SatGraphLayout.lift {N : Nat} {G G' : HajosGraph}
    (L : SatGraphLayout N G) (hext : ExtendsGraph G G') : SatGraphLayout N G' where
  pal := L.pal.lift hext
  litV := fun l => ⟨(L.litV l).val, Nat.lt_of_lt_of_le (L.litV l).isLt hext.le⟩
  litGe := L.litGe
  litAdjB := fun l => hext.edge _ _ (L.litAdjB l)
  litPair := fun v => hext.edge _ _ (L.litPair v)

/-- Witness of an OR-gadget chain inside `G` from accumulator vertex `acc` over tail `ls`. -/
inductive HasOrChain {N : Nat} (G : HajosGraph) (L : SatGraphLayout N G) :
    Fin G.numV → List (Lit N) → Type where
  | last (acc : Fin G.numV) (l : Lit N) (p q : Fin G.numV)
      (hp : 3 ≤ p.val) (hq : 3 ≤ q.val)
      (hpq : G.adj p q = true)
      (hpT : G.adj p (palT G.numV L.pal.h3) = true)
      (hqT : G.adj q (palT G.numV L.pal.h3) = true)
      (hap : G.adj acc p = true)
      (hbq : G.adj (L.litV l) q = true) :
      HasOrChain G L acc [l]
  | step (acc : Fin G.numV) (l : Lit N) (rest : List (Lit N)) (p q o : Fin G.numV)
      (hp : 3 ≤ p.val) (hq : 3 ≤ q.val) (ho : 3 ≤ o.val)
      (hpq : G.adj p q = true)
      (hpo : G.adj p o = true)
      (hqo : G.adj q o = true)
      (hap : G.adj acc p = true)
      (hbq : G.adj (L.litV l) q = true)
      (hoB : G.adj o (palB G.numV L.pal.h3) = true)
      (next : HasOrChain G L o rest) :
      HasOrChain G L acc (l :: rest)

/-- Lift a `HasOrChain` witness along `ExtendsGraph G G'`. -/
def HasOrChain.lift {N : Nat} {G G' : HajosGraph} {L : SatGraphLayout N G}
    (hext : ExtendsGraph G G') :
    {acc : Fin G.numV} → {ls : List (Lit N)} → HasOrChain G L acc ls →
    HasOrChain G' (L.lift hext) ⟨acc.val, Nat.lt_of_lt_of_le acc.isLt hext.le⟩ ls
  | _, _, .last _ l p q hp hq hpq hpT hqT hap hbq =>
      .last _ l ⟨p.val, Nat.lt_of_lt_of_le p.isLt hext.le⟩
        ⟨q.val, Nat.lt_of_lt_of_le q.isLt hext.le⟩ hp hq
        (hext.edge _ _ hpq) (hext.edge _ _ hpT) (hext.edge _ _ hqT)
        (hext.edge _ _ hap) (hext.edge _ _ hbq)
  | _, _, .step _ l rest p q o hp hq ho hpq hpo hqo hap hbq hoB next =>
      .step _ l rest ⟨p.val, Nat.lt_of_lt_of_le p.isLt hext.le⟩
        ⟨q.val, Nat.lt_of_lt_of_le q.isLt hext.le⟩
        ⟨o.val, Nat.lt_of_lt_of_le o.isLt hext.le⟩ hp hq ho
        (hext.edge _ _ hpq) (hext.edge _ _ hpo) (hext.edge _ _ hqo)
        (hext.edge _ _ hap) (hext.edge _ _ hbq) (hext.edge _ _ hoB)
        (next.lift hext)

/-- Witness that clause `C` has its complete `3`-coloring gadget embedded in `G`. -/
inductive HasClauseGadget {N : Nat} (G : HajosGraph) (L : SatGraphLayout N G) :
    Clause N → Type where
  | empty (w : Fin G.numV)
      (hwT : G.adj w (palT G.numV L.pal.h3) = true)
      (hwF : G.adj w (palF G.numV L.pal.h3) = true)
      (hwB : G.adj w (palB G.numV L.pal.h3) = true) :
      HasClauseGadget G L []
  | unit (l : Lit N)
      (hlF : G.adj (L.litV l) (palF G.numV L.pal.h3) = true) :
      HasClauseGadget G L [l]
  | chain (l₁ l₂ : Lit N) (rest : List (Lit N))
      (ch : HasOrChain G L (L.litV l₁) (l₂ :: rest)) :
      HasClauseGadget G L (l₁ :: l₂ :: rest)

/-- Lift a `HasClauseGadget` witness along `ExtendsGraph G G'`. -/
def HasClauseGadget.lift {N : Nat} {G G' : HajosGraph} {L : SatGraphLayout N G}
    (hext : ExtendsGraph G G') {C : Clause N} :
    HasClauseGadget G L C → HasClauseGadget G' (L.lift hext) C
  | .empty w hwT hwF hwB =>
      .empty ⟨w.val, Nat.lt_of_lt_of_le w.isLt hext.le⟩
        (hext.edge _ _ hwT) (hext.edge _ _ hwF) (hext.edge _ _ hwB)
  | .unit l hlF => .unit l (hext.edge _ _ hlF)
  | .chain l₁ l₂ rest ch => .chain l₁ l₂ rest (ch.lift hext)

/-- **Safe Edge-Pair Removal via Hajós Join (`pushJoinRemoveEdgePair`):**
given `addEdge H y x` and `addEdge H y z` in `b` where `H.adj x z = true`, derive `H` in
`≤ (H.numV + 1) * (2 * H.numV)` size (handling already-present `{y, x}` or `{y, z}` in `0` steps). -/
def pushJoinRemoveEdgePair (b : HajosDAGBuilder) (i₁ i₂ : Nat) (H : HajosGraph)
    (y x z : Fin H.numV) (hyx : y ≠ x) (hyz : y ≠ z) (hxz : H.adj x z = true)
    (h₁ : b.HasGraph i₁ (addEdge H y x hyx))
    (h₂ : b.HasGraph i₂ (addEdge H y z hyz)) :
    { r : HajosDAGBuilder × Nat //
      r.1.size ≤ b.size + (H.numV + 1) * (2 * H.numV) ∧
      r.1.HasGraph r.2 H ∧
      (∀ j K, b.HasGraph j K → r.1.HasGraph j K) } := by
  by_cases h1in : H.adj y x = true
  · have hEq : addEdge H y x hyx = H := by
      refine HajosGraph.ext_same rfl fun u v => ?_
      let u' : Fin H.numV := ⟨u.val, u.isLt⟩
      let v' : Fin H.numV := ⟨v.val, v.isLt⟩
      change (H.adj u' v' || decide (u' = y ∧ v' = x) || decide (u' = x ∧ v' = y)) = H.adj u' v'
      by_cases h1 : u' = y ∧ v' = x
      · rw [h1.1, h1.2, h1in]; rfl
      · by_cases h2 : u' = x ∧ v' = y
        · rw [h2.1, h2.2, H.symm, h1in]; rfl
        · rw [decide_eq_false h1, decide_eq_false h2, Bool.or_false, Bool.or_false]
    exact ⟨(b, i₁), by dsimp only; omega, h₁.cast hEq, fun _ _ h => h⟩
  · by_cases h2in : H.adj y z = true
    · have hEq : addEdge H y z hyz = H := by
        refine HajosGraph.ext_same rfl fun u v => ?_
        let u' : Fin H.numV := ⟨u.val, u.isLt⟩
        let v' : Fin H.numV := ⟨v.val, v.isLt⟩
        change (H.adj u' v' || decide (u' = y ∧ v' = z) || decide (u' = z ∧ v' = y)) = H.adj u' v'
        by_cases h1 : u' = y ∧ v' = z
        · rw [h1.1, h1.2, h2in]; rfl
        · by_cases h2 : u' = z ∧ v' = y
          · rw [h2.1, h2.2, H.symm, h2in]; rfl
          · rw [decide_eq_false h1, decide_eq_false h2, Bool.or_false, Bool.or_false]
      exact ⟨(b, i₂), by dsimp only; omega, h₂.cast hEq, fun _ _ h => h⟩
    · have hneXZ : x ≠ z := fun heq => by subst heq; rw [H.loopless] at hxz; cases hxz
      exact pushJoinMerge b i₁ i₂ h₁ h₂ rfl rfl y x z hneXZ
        (by simp [addEdge]) (by simp [addEdge])
        (fun u v huv hnyx hnxy => by
          dsimp only [addEdge] at huv
          simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at huv
          rcases huv with (hH | hEq1) | hEq2
          · exact hH
          · exact False.elim (hnyx hEq1)
          · exact False.elim (hnxy hEq2))
        (fun u v huv hnyz hnzy => by
          dsimp only [addEdge] at huv
          simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at huv
          rcases huv with (hH | hEq1) | hEq2
          · exact hH
          · exact False.elim (hnyz hEq1)
          · exact False.elim (hnzy hEq2))
        hxz
        (fun u v huv => by
          left
          refine ⟨by simp [addEdge, huv], ?_, ?_⟩
          · rintro ⟨rfl, rfl⟩; exact h1in huv
          · rintro ⟨rfl, rfl⟩; rw [H.symm] at huv; exact h1in huv)

/-- Symmetry helper for `addEdge`: `addEdge H u v huv = addEdge H v u huv.symm`. -/
private theorem addEdge_comm (H : HajosGraph) (u v : Fin H.numV) (huv : u ≠ v) :
    addEdge H u v huv = addEdge H v u huv.symm := by
  refine HajosGraph.ext_same rfl fun x y => ?_
  let x' : Fin H.numV := ⟨x.val, x.isLt⟩
  let y' : Fin H.numV := ⟨y.val, y.isLt⟩
  change (H.adj x' y' || decide (x' = u ∧ y' = v) || decide (x' = v ∧ y' = u)) =
    (H.adj x' y' || decide (x' = v ∧ y' = u) || decide (x' = u ∧ y' = v))
  rw [Bool.or_assoc, Bool.or_assoc, Bool.or_comm (decide (x' = u ∧ y' = v))]

/-- Direct `addEdge` adjacency lemmas avoiding exponential nested `simp` unfolding. -/
private theorem addEdge_adj_self (H : HajosGraph) (u v : Fin H.numV) (huv : u ≠ v) :
    (addEdge H u v huv).adj u v = true := by
  dsimp only [addEdge]; simp

private theorem addEdge_adj_swap (H : HajosGraph) (u v : Fin H.numV) (huv : u ≠ v) :
    (addEdge H u v huv).adj v u = true := by
  dsimp only [addEdge]; simp

private theorem addEdge_adj_old (H : HajosGraph) (u v : Fin H.numV) (huv : u ≠ v)
    {x y : Fin H.numV} (h : H.adj x y = true) :
    (addEdge H u v huv).adj x y = true := by
  dsimp only [addEdge]; rw [h]; rfl

/-- Convenience helper: derive `H` via `pushOfK4Clique` when `{0, 1, 2, w}` is a `K₄` in `H`. -/
private def pushPalK4 (b : HajosDAGBuilder) (H : HajosGraph) (hp : HasPalette H)
    (w : Fin H.numV)
    (hwT : H.adj w (palT H.numV hp.h3) = true)
    (hwF : H.adj w (palF H.numV hp.h3) = true)
    (hwB : H.adj w (palB H.numV hp.h3) = true) :
    { r : HajosDAGBuilder × Nat //
      r.1.size ≤ b.size + 6 * (H.numV + 1) ^ 3 + 5 ∧
      r.1.HasGraph r.2 H ∧
      (∀ j K, b.HasGraph j K → r.1.HasGraph j K) } :=
  pushOfK4Clique b H (palT H.numV hp.h3) (palF H.numV hp.h3) (palB H.numV hp.h3) w
    hp.h01 hp.h02 (by rw [H.symm]; exact hwT)
    hp.h12 (by rw [H.symm]; exact hwF) (by rw [H.symm]; exact hwB)

/-- **Choice-Free Top OR-Gadget Peel (`pushTopOrPeel`):**
given `H` containing palette `{T, F, B}`, `{a, T}, {a, B}, {b, T}, {b, B}`, and top OR-gadget
edges `{p, q}, {p, T}, {q, T}, {a, p}, {b, q}` (`a, b, p, q ≥ 3`), derives `H` in `4` `K₄` + `3`
join-merges (`≤ 30 * (H.numV + 1)^3 + 20`). -/
def pushTopOrPeel (b : HajosDAGBuilder) (H : HajosGraph) (hp : HasPalette H)
    (a b' p q : Fin H.numV)
    (ha3 : 3 ≤ a.val) (hb3 : 3 ≤ b'.val) (hp3 : 3 ≤ p.val) (hq3 : 3 ≤ q.val)
    (haT : H.adj a (palT H.numV hp.h3) = true) (haB : H.adj a (palB H.numV hp.h3) = true)
    (hbT : H.adj b' (palT H.numV hp.h3) = true) (hbB : H.adj b' (palB H.numV hp.h3) = true)
    (hpq : H.adj p q = true)
    (hpT : H.adj p (palT H.numV hp.h3) = true) (hqT : H.adj q (palT H.numV hp.h3) = true)
    (hap : H.adj a p = true) (hbq : H.adj b' q = true) :
    { r : HajosDAGBuilder × Nat //
      r.1.size ≤ b.size + 30 * (H.numV + 1) ^ 3 + 20 ∧
      r.1.HasGraph r.2 H ∧
      (∀ j K, b.HasGraph j K → r.1.HasGraph j K) } := by
  let vT := palT H.numV hp.h3
  let vF := palF H.numV hp.h3
  let vB := palB H.numV hp.h3
  have hBp : vB ≠ p := fun h => by have := congrArg Fin.val h; dsimp [vB, palB] at this; omega
  have hBq : vB ≠ q := fun h => by have := congrArg Fin.val h; dsimp [vB, palB] at this; omega
  have hFp : vF ≠ p := fun h => by have := congrArg Fin.val h; dsimp [vF, palF] at this; omega
  have hFa : vF ≠ a := fun h => by have := congrArg Fin.val h; dsimp [vF, palF] at this; omega
  have hFq : vF ≠ q := fun h => by have := congrArg Fin.val h; dsimp [vF, palF] at this; omega
  have hFb : vF ≠ b' := fun h => by have := congrArg Fin.val h; dsimp [vF, palF] at this; omega
  let HpB := addEdge H vB p hBp
  let HpBF := addEdge HpB vF p hFp
  let HpBaF := addEdge HpB vF a hFa
  have hpHpBF : HasPalette HpBF := (hp.lift (extendsGraph_addEdge H vB p hBp)).lift
    (extendsGraph_addEdge HpB vF p hFp)
  have hpHpBaF : HasPalette HpBaF := (hp.lift (extendsGraph_addEdge H vB p hBp)).lift
    (extendsGraph_addEdge HpB vF a hFa)
  obtain ⟨⟨b1, i1⟩, hs1, hg1, hm1⟩ := pushPalK4 b HpBF hpHpBF p
    (addEdge_adj_old _ _ _ _ (addEdge_adj_old _ _ _ _ hpT))
    (addEdge_adj_swap _ _ _ _)
    (addEdge_adj_old _ _ _ _ (addEdge_adj_swap _ _ _ _))
  obtain ⟨⟨b2, i2⟩, hs2, hg2, hm2⟩ := pushPalK4 b1 HpBaF hpHpBaF a
    (addEdge_adj_old _ _ _ _ (addEdge_adj_old _ _ _ _ haT))
    (addEdge_adj_swap _ _ _ _)
    (addEdge_adj_old _ _ _ _ (addEdge_adj_old _ _ _ _ haB))
  obtain ⟨⟨b3, i3⟩, hs3, hg3, hm3⟩ := pushJoinRemoveEdgePair b2 i1 i2 HpB vF p a hFp hFa
    (addEdge_adj_old _ _ _ _ (by rw [H.symm]; exact hap)) (hm2 _ _ hg1) hg2
  let HqB := addEdge H vB q hBq
  let HqBF := addEdge HqB vF q hFq
  let HqBbF := addEdge HqB vF b' hFb
  have hpHqBF : HasPalette HqBF := (hp.lift (extendsGraph_addEdge H vB q hBq)).lift
    (extendsGraph_addEdge HqB vF q hFq)
  have hpHqBbF : HasPalette HqBbF := (hp.lift (extendsGraph_addEdge H vB q hBq)).lift
    (extendsGraph_addEdge HqB vF b' hFb)
  obtain ⟨⟨b4, i4⟩, hs4, hg4, hm4⟩ := pushPalK4 b3 HqBF hpHqBF q
    (addEdge_adj_old _ _ _ _ (addEdge_adj_old _ _ _ _ hqT))
    (addEdge_adj_swap _ _ _ _)
    (addEdge_adj_old _ _ _ _ (addEdge_adj_swap _ _ _ _))
  obtain ⟨⟨b5, i5⟩, hs5, hg5, hm5⟩ := pushPalK4 b4 HqBbF hpHqBbF b'
    (addEdge_adj_old _ _ _ _ (addEdge_adj_old _ _ _ _ hbT))
    (addEdge_adj_swap _ _ _ _)
    (addEdge_adj_old _ _ _ _ (addEdge_adj_old _ _ _ _ hbB))
  obtain ⟨⟨b6, i6⟩, hs6, hg6, hm6⟩ := pushJoinRemoveEdgePair b5 i4 i5 HqB vF q b' hFq hFb
    (addEdge_adj_old _ _ _ _ (by rw [H.symm]; exact hbq)) (hm5 _ _ hg4) hg5
  obtain ⟨⟨b7, i7⟩, hs7, hg7, hm7⟩ := pushJoinRemoveEdgePair b6 i3 i6 H vB p q hBp hBq hpq
    (hm6 _ _ (hm5 _ _ (hm4 _ _ hg3))) hg6
  refine ⟨(b7, i7), ?_, hg7, fun j K hj =>
    hm7 _ _ (hm6 _ _ (hm5 _ _ (hm4 _ _ (hm3 _ _ (hm2 _ _ (hm1 _ _ hj))))))⟩
  have hnv : (H.numV + 1) * (2 * H.numV) ≤ 2 * (H.numV + 1) ^ 3 := by
    have h1 : 2 * H.numV ≤ 2 * (H.numV + 1) := by omega
    have h2 : (H.numV + 1) * (2 * H.numV) ≤ (H.numV + 1) * (2 * (H.numV + 1)) :=
      Nat.mul_le_mul_left _ h1
    have h3' : (H.numV + 1) * (2 * (H.numV + 1)) ≤ 2 * (H.numV + 1) ^ 3 := by
      have hpos : 1 ≤ H.numV + 1 := Nat.succ_pos _
      rw [Nat.pow_succ, Nat.pow_two]
      have hmul : (H.numV + 1) * (2 * (H.numV + 1)) = 2 * ((H.numV + 1) * (H.numV + 1)) := by
        rw [Nat.mul_left_comm]
      rw [hmul, Nat.mul_assoc]
      exact Nat.mul_le_mul_left 2 (Nat.le_mul_of_pos_left _ hpos)
    exact Nat.le_trans h2 h3'
  have hs1' : b1.size ≤ b.size + 6 * (H.numV + 1) ^ 3 + 5 := hs1
  have hs2' : b2.size ≤ b1.size + 6 * (H.numV + 1) ^ 3 + 5 := hs2
  have hs3' : b3.size ≤ b2.size + (H.numV + 1) * (2 * H.numV) := hs3
  have hs4' : b4.size ≤ b3.size + 6 * (H.numV + 1) ^ 3 + 5 := hs4
  have hs5' : b5.size ≤ b4.size + 6 * (H.numV + 1) ^ 3 + 5 := hs5
  have hs6' : b6.size ≤ b5.size + (H.numV + 1) * (2 * H.numV) := hs6
  have hs7' : b7.size ≤ b6.size + (H.numV + 1) * (2 * H.numV) := hs7
  omega

/-- **Choice-Free Intermediate OR-Gadget Peel (`pushMidOrPeel`):**
given `H` containing palette `{T, F, B}`, `{a, T}, {a, B}, {b, T}, {b, B}, {o, B}`, intermediate
OR-gadget edges `{p, q}, {p, o}, {q, o}, {a, p}, {b, q}` (`a, b, p, q, o ≥ 3`), and an already
derived `addEdge H o vT` in `b`, derives `H` in `6` `K₄` + `6` join-merges
(`≤ 48 * (H.numV + 1)^3 + 30`). -/
def pushMidOrPeel (b : HajosDAGBuilder) (iOutT : Nat) (H : HajosGraph) (hp : HasPalette H)
    (a b' p q o : Fin H.numV)
    (ha3 : 3 ≤ a.val) (hb3 : 3 ≤ b'.val) (hp3 : 3 ≤ p.val) (hq3 : 3 ≤ q.val) (ho3 : 3 ≤ o.val)
    (haT : H.adj a (palT H.numV hp.h3) = true) (haB : H.adj a (palB H.numV hp.h3) = true)
    (hbT : H.adj b' (palT H.numV hp.h3) = true) (hbB : H.adj b' (palB H.numV hp.h3) = true)
    (hoB : H.adj o (palB H.numV hp.h3) = true)
    (hpq : H.adj p q = true) (hpo : H.adj p o = true) (hqo : H.adj q o = true)
    (hap : H.adj a p = true) (hbq : H.adj b' q = true)
    (hoT_ne : o ≠ palT H.numV hp.h3)
    (hOutT : b.HasGraph iOutT (addEdge H o (palT H.numV hp.h3) hoT_ne)) :
    { r : HajosDAGBuilder × Nat //
      r.1.size ≤ b.size + 48 * (H.numV + 1) ^ 3 + 30 ∧
      r.1.HasGraph r.2 H ∧
      (∀ j K, b.HasGraph j K → r.1.HasGraph j K) } := by
  let vT := palT H.numV hp.h3
  let vF := palF H.numV hp.h3
  let vB := palB H.numV hp.h3
  have hoF : o ≠ vF := fun h => by have := congrArg Fin.val h; dsimp [vF, palF] at this; omega
  have hBp : vB ≠ p := fun h => by have := congrArg Fin.val h; dsimp [vB, palB] at this; omega
  have hBq : vB ≠ q := fun h => by have := congrArg Fin.val h; dsimp [vB, palB] at this; omega
  have hFp : vF ≠ p := fun h => by have := congrArg Fin.val h; dsimp [vF, palF] at this; omega
  have hFa : vF ≠ a := fun h => by have := congrArg Fin.val h; dsimp [vF, palF] at this; omega
  have hFq : vF ≠ q := fun h => by have := congrArg Fin.val h; dsimp [vF, palF] at this; omega
  have hFb : vF ≠ b' := fun h => by have := congrArg Fin.val h; dsimp [vF, palF] at this; omega
  have hTp : vT ≠ p := fun h => by have := congrArg Fin.val h; dsimp [vT, palT] at this; omega
  have hTq : vT ≠ q := fun h => by have := congrArg Fin.val h; dsimp [vT, palT] at this; omega
  have hTo : vT ≠ o := fun h => by have := congrArg Fin.val h; dsimp [vT, palT] at this; omega
  let H1 := addEdge H o vF hoF
  have hpH1 : HasPalette H1 := hp.lift (extendsGraph_addEdge H o vF hoF)
  -- Left half: derive H1 ∪ {vB, p}
  let HpB := addEdge H1 vB p hBp
  let HpBF := addEdge HpB vF p hFp
  let HpBFT := addEdge HpBF vT p hTp
  let HpBFoT := addEdge HpBF vT o hTo
  let HpBaF := addEdge HpB vF a hFa
  have hp1 : HasPalette HpBFT := ((hpH1.lift (extendsGraph_addEdge _ _ _ _)).lift
    (extendsGraph_addEdge _ _ _ _)).lift (extendsGraph_addEdge _ _ _ _)
  have hp2 : HasPalette HpBFoT := ((hpH1.lift (extendsGraph_addEdge _ _ _ _)).lift
    (extendsGraph_addEdge _ _ _ _)).lift (extendsGraph_addEdge _ _ _ _)
  have hp3' : HasPalette HpBaF := (hpH1.lift (extendsGraph_addEdge _ _ _ _)).lift
    (extendsGraph_addEdge _ _ _ _)
  obtain ⟨⟨b1, i1⟩, hs1, hg1, hm1⟩ := pushPalK4 b HpBFT hp1 p
    (addEdge_adj_swap _ _ _ _)
    (addEdge_adj_old _ _ _ _ (addEdge_adj_swap _ _ _ _))
    (addEdge_adj_old _ _ _ _ (addEdge_adj_old _ _ _ _ (addEdge_adj_swap _ _ _ _)))
  obtain ⟨⟨b2, i2⟩, hs2, hg2, hm2⟩ := pushPalK4 b1 HpBFoT hp2 o
    (addEdge_adj_swap _ _ _ _)
    (addEdge_adj_old _ _ _ _ (addEdge_adj_old _ _ _ _ (addEdge_adj_old _ _ _ _ (addEdge_adj_self _ _ _ _))))
    (addEdge_adj_old _ _ _ _ (addEdge_adj_old _ _ _ _ (addEdge_adj_old _ _ _ _ (addEdge_adj_old _ _ _ _ hoB))))
  obtain ⟨⟨b3, i3⟩, hs3, hg3, hm3⟩ := pushJoinRemoveEdgePair b2 i1 i2 HpBF vT p o hTp hTo
    (addEdge_adj_old _ _ _ _ (addEdge_adj_old _ _ _ _ (addEdge_adj_old _ _ _ _ hpo))) (hm2 _ _ hg1) hg2
  obtain ⟨⟨b4, i4⟩, hs4, hg4, hm4⟩ := pushPalK4 b3 HpBaF hp3' a
    (addEdge_adj_old _ _ _ _ (addEdge_adj_old _ _ _ _ (addEdge_adj_old _ _ _ _ haT)))
    (addEdge_adj_swap _ _ _ _)
    (addEdge_adj_old _ _ _ _ (addEdge_adj_old _ _ _ _ (addEdge_adj_old _ _ _ _ haB)))
  obtain ⟨⟨b5, i5⟩, hs5, hg5, hm5⟩ := pushJoinRemoveEdgePair b4 i3 i4 HpB vF p a hFp hFa
    (addEdge_adj_old _ _ _ _ (addEdge_adj_old _ _ _ _ (by rw [H.symm]; exact hap))) (hm4 _ _ hg3) hg4
  -- Right half: derive H1 ∪ {vB, q}
  let HqB := addEdge H1 vB q hBq
  let HqBF := addEdge HqB vF q hFq
  let HqBFT := addEdge HqBF vT q hTq
  let HqBFoT := addEdge HqBF vT o hTo
  let HqBbF := addEdge HqB vF b' hFb
  have hq1 : HasPalette HqBFT := ((hpH1.lift (extendsGraph_addEdge _ _ _ _)).lift
    (extendsGraph_addEdge _ _ _ _)).lift (extendsGraph_addEdge _ _ _ _)
  have hq2 : HasPalette HqBFoT := ((hpH1.lift (extendsGraph_addEdge _ _ _ _)).lift
    (extendsGraph_addEdge _ _ _ _)).lift (extendsGraph_addEdge _ _ _ _)
  have hq3' : HasPalette HqBbF := (hpH1.lift (extendsGraph_addEdge _ _ _ _)).lift
    (extendsGraph_addEdge _ _ _ _)
  obtain ⟨⟨b6, i6⟩, hs6, hg6, hm6⟩ := pushPalK4 b5 HqBFT hq1 q
    (addEdge_adj_swap _ _ _ _)
    (addEdge_adj_old _ _ _ _ (addEdge_adj_swap _ _ _ _))
    (addEdge_adj_old _ _ _ _ (addEdge_adj_old _ _ _ _ (addEdge_adj_swap _ _ _ _)))
  obtain ⟨⟨b7, i7⟩, hs7, hg7, hm7⟩ := pushPalK4 b6 HqBFoT hq2 o
    (addEdge_adj_swap _ _ _ _)
    (addEdge_adj_old _ _ _ _ (addEdge_adj_old _ _ _ _ (addEdge_adj_old _ _ _ _ (addEdge_adj_self _ _ _ _))))
    (addEdge_adj_old _ _ _ _ (addEdge_adj_old _ _ _ _ (addEdge_adj_old _ _ _ _ (addEdge_adj_old _ _ _ _ hoB))))
  obtain ⟨⟨b8, i8⟩, hs8, hg8, hm8⟩ := pushJoinRemoveEdgePair b7 i6 i7 HqBF vT q o hTq hTo
    (addEdge_adj_old _ _ _ _ (addEdge_adj_old _ _ _ _ (addEdge_adj_old _ _ _ _ hqo))) (hm7 _ _ hg6) hg7
  obtain ⟨⟨b9, i9⟩, hs9, hg9, hm9⟩ := pushPalK4 b8 HqBbF hq3' b'
    (addEdge_adj_old _ _ _ _ (addEdge_adj_old _ _ _ _ (addEdge_adj_old _ _ _ _ hbT)))
    (addEdge_adj_swap _ _ _ _)
    (addEdge_adj_old _ _ _ _ (addEdge_adj_old _ _ _ _ (addEdge_adj_old _ _ _ _ hbB)))
  obtain ⟨⟨b10, i10⟩, hs10, hg10, hm10⟩ := pushJoinRemoveEdgePair b9 i8 i9 HqB vF q b' hFq hFb
    (addEdge_adj_old _ _ _ _ (addEdge_adj_old _ _ _ _ (by rw [H.symm]; exact hbq))) (hm9 _ _ hg8) hg9
  -- Join H1 ∪ {vB, p} and H1 ∪ {vB, q} at vB -> H1 = H ∪ {o, vF}
  obtain ⟨⟨b11, i11⟩, hs11, hg11, hm11⟩ := pushJoinRemoveEdgePair b10 i5 i10 H1 vB p q hBp hBq
    (addEdge_adj_old _ _ _ _ hpq)
    (hm10 _ _ (hm9 _ _ (hm8 _ _ (hm7 _ _ (hm6 _ _ hg5))))) hg10
  -- Join H ∪ {o, vT} and H ∪ {o, vF} at o -> H
  have hOutT11 : b11.HasGraph iOutT (addEdge H o vT hoT_ne) :=
    hm11 _ _ (hm10 _ _ (hm9 _ _ (hm8 _ _ (hm7 _ _ (hm6 _ _
      (hm5 _ _ (hm4 _ _ (hm3 _ _ (hm2 _ _ (hm1 _ _ hOutT))))))))))
  obtain ⟨⟨b12, i12⟩, hs12, hg12, hm12⟩ := pushJoinRemoveEdgePair b11 iOutT i11 H o vT vF
    hoT_ne hoF hp.h01 hOutT11 hg11
  refine ⟨(b12, i12), ?_, hg12, fun j K hj =>
    hm12 _ _ (hm11 _ _ (hm10 _ _ (hm9 _ _ (hm8 _ _ (hm7 _ _ (hm6 _ _
      (hm5 _ _ (hm4 _ _ (hm3 _ _ (hm2 _ _ (hm1 _ _ hj)))))))))))⟩
  have hnv : (H.numV + 1) * (2 * H.numV) ≤ 2 * (H.numV + 1) ^ 3 := by
    have h1 : (H.numV + 1) * (2 * H.numV) ≤ (H.numV + 1) * (2 * (H.numV + 1)) :=
      Nat.mul_le_mul_left _ (by omega)
    have h2 : (H.numV + 1) * (2 * (H.numV + 1)) ≤ 2 * (H.numV + 1) ^ 3 := by
      have hpos : 1 ≤ H.numV + 1 := Nat.succ_pos _
      rw [Nat.pow_succ, Nat.pow_two]
      have hmul : (H.numV + 1) * (2 * (H.numV + 1)) = 2 * ((H.numV + 1) * (H.numV + 1)) := by
        rw [Nat.mul_left_comm]
      rw [hmul, Nat.mul_assoc]
      exact Nat.mul_le_mul_left 2 (Nat.le_mul_of_pos_left _ hpos)
    exact Nat.le_trans h1 h2
  have hs1' : b1.size ≤ b.size + 6 * (H.numV + 1) ^ 3 + 5 := hs1
  have hs2' : b2.size ≤ b1.size + 6 * (H.numV + 1) ^ 3 + 5 := hs2
  have hs3' : b3.size ≤ b2.size + (H.numV + 1) * (2 * H.numV) := hs3
  have hs4' : b4.size ≤ b3.size + 6 * (H.numV + 1) ^ 3 + 5 := hs4
  have hs5' : b5.size ≤ b4.size + (H.numV + 1) * (2 * H.numV) := hs5
  have hs6' : b6.size ≤ b5.size + 6 * (H.numV + 1) ^ 3 + 5 := hs6
  have hs7' : b7.size ≤ b6.size + 6 * (H.numV + 1) ^ 3 + 5 := hs7
  have hs8' : b8.size ≤ b7.size + (H.numV + 1) * (2 * H.numV) := hs8
  have hs9' : b9.size ≤ b8.size + 6 * (H.numV + 1) ^ 3 + 5 := hs9
  have hs10' : b10.size ≤ b9.size + (H.numV + 1) * (2 * H.numV) := hs10
  have hs11' : b11.size ≤ b10.size + (H.numV + 1) * (2 * H.numV) := hs11
  have hs12' : b12.size ≤ b11.size + (H.numV + 1) * (2 * H.numV) := hs12
  omega

/-- Output of `pushOrChainPeel`: builder extended by `≤ ls.length * (48 * (H.numV + 1)^3 + 30)`. -/
private structure OrChainPeelOut (b : HajosDAGBuilder) (H : HajosGraph) (len : Nat) where
  out : HajosDAGBuilder
  idx : Nat
  size_le : out.size ≤ b.size + len * (48 * (H.numV + 1) ^ 3 + 30)
  hasGraph : out.HasGraph idx H
  mono : ∀ j K, b.HasGraph j K → out.HasGraph j K

/-- Lift `HasOrChain` across `addEdge` (which keeps `numV` identical). -/
private def HasOrChain.liftAddEdge {N : Nat} {H : HajosGraph} {L : SatGraphLayout N H}
    (u v : Fin H.numV) (huv : u ≠ v) {acc : Fin H.numV} {ls : List (Lit N)}
    (ch : HasOrChain H L acc ls) :
    HasOrChain (addEdge H u v huv) (L.lift (extendsGraph_addEdge H u v huv)) acc ls :=
  ch.lift (extendsGraph_addEdge H u v huv)

/-- Peel an entire `HasOrChain` witness by structural recursion on `ls` to derive `H` choice-free. -/
private def pushOrChainPeel {N : Nat} :
    (ls : List (Lit N)) → {H : HajosGraph} → {L : SatGraphLayout N H} → {acc : Fin H.numV} →
    (ch : HasOrChain H L acc ls) → (b : HajosDAGBuilder) →
    (3 ≤ acc.val) →
    (H.adj acc (palT H.numV L.pal.h3) = true) →
    (H.adj acc (palB H.numV L.pal.h3) = true) →
    (∀ l ∈ ls, H.adj (L.litV l) (palT H.numV L.pal.h3) = true) →
    OrChainPeelOut b H ls.length
  | [], _, _, _, ch, _, _, _, _, _ => nomatch ch
  | [l], H, L, acc, ch, b, hacc3, haccT, haccB, hlsT =>
      match ch with
      | .last _ _ p q hp hq hpq hpT hqT hap hbq =>
          let r := pushTopOrPeel b H L.pal acc (L.litV l) p q hacc3 (L.litGe l) hp hq
            haccT haccB (hlsT l List.mem_cons_self) (L.litAdjB l) hpq hpT hqT hap hbq
          { out := r.1.1, idx := r.1.2
            size_le := by have h := r.2.1; simp only [List.length_singleton, Nat.one_mul]; omega
            hasGraph := r.2.2.1
            mono := r.2.2.2 }
  | l :: l' :: rest, H, L, acc, ch, b, hacc3, haccT, haccB, hlsT =>
      match ch with
      | .step _ _ _ p q o hp hq ho hpq hpo hqo hap hbq hoB next =>
          have hoT_ne : o ≠ palT H.numV L.pal.h3 := fun h => by
            have := congrArg Fin.val h; dsimp [palT] at this; omega
          let next' := next.liftAddEdge o (palT H.numV L.pal.h3) hoT_ne
          let r1 := pushOrChainPeel (l' :: rest) next' b ho
            (addEdge_adj_self H o (palT H.numV L.pal.h3) hoT_ne)
            (addEdge_adj_old H o (palT H.numV L.pal.h3) hoT_ne hoB)
            (fun l₀ hl₀ => addEdge_adj_old H o (palT H.numV L.pal.h3) hoT_ne
              (hlsT l₀ (List.mem_cons_of_mem _ hl₀)))
          let r2 := pushMidOrPeel r1.out r1.idx H L.pal acc (L.litV l) p q o
            hacc3 (L.litGe l) hp hq ho haccT haccB (hlsT l List.mem_cons_self) (L.litAdjB l)
            hoB hpq hpo hqo hap hbq hoT_ne r1.hasGraph
          { out := r2.1.1, idx := r2.1.2
            size_le := by
              have h1 : r1.out.size ≤ b.size + (l' :: rest).length * (48 * (H.numV + 1) ^ 3 + 30) :=
                r1.size_le
              have h2 : r2.1.1.size ≤ r1.out.size + 48 * (H.numV + 1) ^ 3 + 30 := r2.2.1
              simp only [List.length_cons, Nat.add_mul, Nat.one_mul] at h1 ⊢; omega
            hasGraph := r2.2.2.1
            mono := fun j K hj => r2.2.2.2 j K (r1.mono j K hj) }

/-- Supergraph `forbidClauseGraph G L C` adding edges `{litV l, vT}` for every `l ∈ C`
(encoding `¬C` on the exact same vertex set `Fin G.numV`). -/
def forbidClauseGraph {N : Nat} (G : HajosGraph) (L : SatGraphLayout N G) (C : Clause N) :
    HajosGraph where
  numV := G.numV
  adj := fun u v =>
    G.adj u v ||
    C.any (fun l => edgeMatch u.val v.val (L.litV l).val 0)
  symm := fun u v => by
    rw [G.symm]
    congr 1
    induction C with
    | nil => rfl
    | cons l ls ih =>
        simp only [List.any_cons, edgeMatch_symm u.val v.val (L.litV l).val 0, ih]
  loopless := fun u => by
    rw [G.loopless, Bool.false_or]
    induction C with
    | nil => rfl
    | cons l ls ih =>
        have hge := L.litGe l
        simp only [List.any_cons, edgeMatch_self_false (by omega : (L.litV l).val ≠ 0),
          Bool.false_or, ih]

/-- Forbidding the empty clause leaves the graph unchanged. -/
@[simp] theorem forbidClauseGraph_nil {N : Nat} (G : HajosGraph) (L : SatGraphLayout N G) :
    forbidClauseGraph G L [] = G := by
  refine HajosGraph.ext_same rfl fun u v => ?_
  change (G.adj u v || false) = G.adj u v
  exact Bool.or_false _

/-- `forbidClauseGraph G L C` extends `G` (adding only edges incident to `vT`). -/
theorem extendsGraph_forbidClauseGraph {N : Nat} (G : HajosGraph) (L : SatGraphLayout N G)
    (C : Clause N) : ExtendsGraph G (forbidClauseGraph G L C) :=
  ⟨Nat.le_refl _, fun u v huv => by simp [forbidClauseGraph, huv]⟩

/-- Every literal in `C` is adjacent to `vT` in `forbidClauseGraph G L C`. -/
theorem forbidClauseGraph_lit_adj_T {N : Nat} (G : HajosGraph) (L : SatGraphLayout N G)
    (C : Clause N) {l : Lit N} (hl : l ∈ C) :
    (forbidClauseGraph G L C).adj (L.litV l) (palT G.numV L.pal.h3) = true := by
  dsimp only [forbidClauseGraph, palT]
  rw [Bool.or_eq_true]; right
  exact List.any_eq_true.mpr ⟨l, hl, edgeMatch_eq_self _ _⟩

/-- **Axiom-Clause Derivation (`pushAxiomClauseForbid`):** given a `HasClauseGadget G L C` witness,
derives `forbidClauseGraph G L C` in `≤ (C.length + 1) * (48 * (G.numV + 1)^3 + 30)`. -/
def pushAxiomClauseForbid {N : Nat} (b : HajosDAGBuilder) (G : HajosGraph) (L : SatGraphLayout N G)
    (C : Clause N) (hg : HasClauseGadget G L C) :
    { r : HajosDAGBuilder × Nat //
      r.1.size ≤ b.size + (C.length + 1) * (48 * (G.numV + 1) ^ 3 + 30) ∧
      r.1.HasGraph r.2 (forbidClauseGraph G L C) ∧
      (∀ j K, b.HasGraph j K → r.1.HasGraph j K) } := by
  cases hg with
  | empty w hwT hwF hwB =>
      obtain ⟨⟨b1, i1⟩, hsz, hg1, hm1⟩ := pushPalK4 b G L.pal w hwT hwF hwB
      refine ⟨(b1, i1), ?_, hg1.cast (forbidClauseGraph_nil G L).symm, hm1⟩
      dsimp only at hsz; simp only [List.length_nil]; omega
  | unit l hlF =>
      let H := forbidClauseGraph G L [l]
      have hext := extendsGraph_forbidClauseGraph G L [l]
      obtain ⟨⟨b1, i1⟩, hsz, hg1, hm1⟩ := pushPalK4 b H (L.pal.lift hext) (L.litV l)
        (forbidClauseGraph_lit_adj_T G L [l] List.mem_cons_self)
        (hext.edge _ _ hlF) (hext.edge _ _ (L.litAdjB l))
      refine ⟨(b1, i1), ?_, hg1, hm1⟩
      have hsz' : b1.size ≤ b.size + 6 * (G.numV + 1) ^ 3 + 5 := hsz
      simp only [List.length_singleton]; omega
  | chain l₁ l₂ rest ch =>
      let H := forbidClauseGraph G L (l₁ :: l₂ :: rest)
      have hext := extendsGraph_forbidClauseGraph G L (l₁ :: l₂ :: rest)
      obtain ⟨out, idx, hsz, hg1, hm1⟩ := pushOrChainPeel (l₂ :: rest) (ch.lift hext) b (L.litGe l₁)
        (forbidClauseGraph_lit_adj_T G L (l₁ :: l₂ :: rest) List.mem_cons_self)
        (hext.edge _ _ (L.litAdjB l₁))
        (fun l hl => forbidClauseGraph_lit_adj_T G L (l₁ :: l₂ :: rest) (List.mem_cons_of_mem _ hl))
      refine ⟨(out, idx), ?_, hg1, hm1⟩
      have h : out.size ≤ b.size + (l₂ :: rest).length * (48 * (G.numV + 1) ^ 3 + 30) := hsz
      simp only [List.length_cons] at h ⊢
      have hm : (rest.length + 1) * (48 * (G.numV + 1) ^ 3 + 30) ≤
          (rest.length + 1 + 1 + 1) * (48 * (G.numV + 1) ^ 3 + 30) :=
        Nat.mul_le_mul_right _ (by omega)
      exact Nat.le_trans h (Nat.add_le_add_left hm b.size)

/-- **Resolution-Step Derivation (`pushResolveForbid`):** from `forbidClauseGraph G L C₁` and
`forbidClauseGraph G L C₂` with valid resolution pivot `v` and resolvent `R`, derives
`forbidClauseGraph G L R` in `≤ 4 * (G.numV + 1)^3` size. -/
def pushResolveForbid {N : Nat} (b : HajosDAGBuilder) (G : HajosGraph) (L : SatGraphLayout N G)
    (v : Fin N) (i₁ i₂ : Nat) (C₁ C₂ R : Clause N)
    (h₁ : b.HasGraph i₁ (forbidClauseGraph G L C₁))
    (h₂ : b.HasGraph i₂ (forbidClauseGraph G L C₂))
    (hSub1 : ∀ l ∈ C₁, l = ⟨v, true⟩ ∨ l ∈ R)
    (hSub2 : ∀ l ∈ C₂, l = ⟨v, false⟩ ∨ l ∈ R) :
    { r : HajosDAGBuilder × Nat //
      r.1.size ≤ b.size + 4 * (G.numV + 1) ^ 3 ∧
      r.1.HasGraph r.2 (forbidClauseGraph G L R) ∧
      (∀ j K, b.HasGraph j K → r.1.HasGraph j K) } := by
  let H := forbidClauseGraph G L R
  let vT := palT G.numV L.pal.h3
  let vp := L.litV ⟨v, true⟩
  let vn := L.litV ⟨v, false⟩
  have hTp : vT ≠ vp := fun h => by
    have h1 := L.litGe ⟨v, true⟩; have h2 := congrArg Fin.val h; dsimp [vT, palT] at h2; omega
  have hTn : vT ≠ vn := fun h => by
    have h1 := L.litGe ⟨v, false⟩; have h2 := congrArg Fin.val h; dsimp [vT, palT] at h2; omega
  let H1 := addEdge H vT vp hTp
  let H2 := addEdge H vT vn hTn
  have hSubEdge1 : ∀ x y : Fin (forbidClauseGraph G L C₁).numV,
      (forbidClauseGraph G L C₁).adj x y = true → H1.adj x y = true := by
    intro x y hxy
    dsimp only [forbidClauseGraph] at hxy
    rcases Bool.or_eq_true_iff.mp hxy with hG | hAny
    · simp [H1, H, addEdge, forbidClauseGraph, hG]
    · obtain ⟨l, hl, hm⟩ := List.any_eq_true.mp hAny
      rcases hSub1 l hl with rfl | hlR
      · rcases (edgeMatch_true_iff _ _ _ _).mp hm with ⟨hx, hy⟩ | ⟨hx, hy⟩
        · have h1 : x = vp := Fin.ext hx
          have h2 : y = vT := Fin.ext hy
          rw [h1, h2]; exact addEdge_adj_swap H vT vp hTp
        · have h1 : x = vT := Fin.ext hx
          have h2 : y = vp := Fin.ext hy
          rw [h1, h2]; exact addEdge_adj_self H vT vp hTp
      · apply addEdge_adj_old
        dsimp only [H, forbidClauseGraph]
        rw [Bool.or_eq_true]; right
        exact List.any_eq_true.mpr ⟨l, hlR, hm⟩
  have hSubEdge2 : ∀ x y : Fin (forbidClauseGraph G L C₂).numV,
      (forbidClauseGraph G L C₂).adj x y = true → H2.adj x y = true := by
    intro x y hxy
    dsimp only [forbidClauseGraph] at hxy
    rcases Bool.or_eq_true_iff.mp hxy with hG | hAny
    · simp [H2, H, addEdge, forbidClauseGraph, hG]
    · obtain ⟨l, hl, hm⟩ := List.any_eq_true.mp hAny
      rcases hSub2 l hl with rfl | hlR
      · rcases (edgeMatch_true_iff _ _ _ _).mp hm with ⟨hx, hy⟩ | ⟨hx, hy⟩
        · have h1 : x = vn := Fin.ext hx
          have h2 : y = vT := Fin.ext hy
          rw [h1, h2]; exact addEdge_adj_swap H vT vn hTn
        · have h1 : x = vT := Fin.ext hx
          have h2 : y = vn := Fin.ext hy
          rw [h1, h2]; exact addEdge_adj_self H vT vn hTn
      · apply addEdge_adj_old
        dsimp only [H, forbidClauseGraph]
        rw [Bool.or_eq_true]; right
        exact List.any_eq_true.mpr ⟨l, hlR, hm⟩
  obtain ⟨⟨b1, j1⟩, hs1, hg1, hm1⟩ := pushAddEdges b i₁ h₁ (H := H1) rfl hSubEdge1
  obtain ⟨⟨b2, j2⟩, hs2, hg2, hm2⟩ := pushAddEdges b1 i₂ (hm1 _ _ h₂) (H := H2) rfl hSubEdge2
  obtain ⟨⟨b3, j3⟩, hs3, hg3, hm3⟩ := pushJoinRemoveEdgePair b2 j1 j2 H vT vp vn hTp hTn
    (by dsimp [H, forbidClauseGraph]; rw [L.litPair v]; rfl) (hm2 _ _ hg1) hg2
  refine ⟨(b3, j3), ?_, hg3, fun j K hj => hm3 _ _ (hm2 _ _ (hm1 _ _ hj))⟩
  have hcb1 : G.numV * G.numV * (G.numV + 1) ≤ (G.numV + 1) ^ 3 := by
    have hsq : G.numV * G.numV ≤ (G.numV + 1) * (G.numV + 1) :=
      Nat.mul_le_mul (Nat.le_succ _) (Nat.le_succ _)
    rw [Nat.pow_succ, Nat.pow_two]
    exact Nat.mul_le_mul_right _ hsq
  have hcb2 : (G.numV + 1) * (2 * G.numV) ≤ 2 * (G.numV + 1) ^ 3 := by
    have h1 : (G.numV + 1) * (2 * G.numV) ≤ (G.numV + 1) * (2 * (G.numV + 1)) :=
      Nat.mul_le_mul_left _ (by omega)
    have h2 : (G.numV + 1) * (2 * (G.numV + 1)) ≤ 2 * (G.numV + 1) ^ 3 := by
      have hpos : 1 ≤ G.numV + 1 := Nat.succ_pos _
      rw [Nat.pow_succ, Nat.pow_two]
      have hmul : (G.numV + 1) * (2 * (G.numV + 1)) = 2 * ((G.numV + 1) * (G.numV + 1)) := by
        rw [Nat.mul_left_comm]
      rw [hmul, Nat.mul_assoc]
      exact Nat.mul_le_mul_left 2 (Nat.le_mul_of_pos_left _ hpos)
    exact Nat.le_trans h1 h2
  have hnv1 : (forbidClauseGraph G L C₁).numV = G.numV := rfl
  have hnv2 : (forbidClauseGraph G L C₂).numV = G.numV := rfl
  have hnvH : H.numV = G.numV := rfl
  rw [hnv1] at hs1; rw [hnv2] at hs2; rw [hnvH] at hs3
  dsimp only at hs1 hs2 hs3 ⊢
  omega

/-- Output of replaying a prefix of `DAGResStep`s into a `HajosDAGBuilder`. -/
private structure DAGResReplayOut {N : Nat} (G : HajosGraph) (L : SatGraphLayout N G)
    (b : HajosDAGBuilder) (done : List (Clause N)) (rem : List (DAGResStep N)) (maxC : Nat) where
  out : HajosDAGBuilder
  idxMap : Nat → Nat
  size_le : out.size ≤ b.size + rem.length * ((maxC + 1) * (48 * (G.numV + 1) ^ 3 + 30))
  hasAll : ∀ k < (done ++ rem.map DAGResStep.clause).length,
    out.HasGraph (idxMap k) (forbidClauseGraph G L ((done ++ rem.map DAGResStep.clause).getD k []))
  mono : ∀ j K, b.HasGraph j K → out.HasGraph j K

/-- Execute a single valid `DAGResStep` into a `HajosDAGBuilder`. -/
private def replayOneDAGResStep {N : Nat} {F : CNF N} (G : HajosGraph) (L : SatGraphLayout N G)
    (maxC : Nat) (hMaxC : ∀ c ∈ F, c.length ≤ maxC)
    (hGad : (c : Clause N) → c ∈ F → HasClauseGadget G L c)
    (done : List (Clause N)) (s : DAGResStep N) (hStepVal : s.isValid F done = true)
    (b : HajosDAGBuilder) (idxMap : Nat → Nat)
    (hDone : ∀ k < done.length, b.HasGraph (idxMap k) (forbidClauseGraph G L (done.getD k []))) :
    { r : HajosDAGBuilder × Nat //
      r.1.size ≤ b.size + (maxC + 1) * (48 * (G.numV + 1) ^ 3 + 30) ∧
      r.1.HasGraph r.2 (forbidClauseGraph G L s.clause) ∧
      (∀ j K, b.HasGraph j K → r.1.HasGraph j K) } := by
  cases s with
  | axiomClause c =>
      dsimp only [DAGResStep.isValid, DAGResStep.clause] at hStepVal ⊢
      have hcF : c ∈ F := of_decide_eq_true hStepVal
      have hcl : c.length ≤ maxC := hMaxC c hcF
      obtain ⟨⟨ba, ia⟩, h1, hg, hm⟩ := pushAxiomClauseForbid b G L c (hGad c hcF)
      refine ⟨(ba, ia), ?_, hg, hm⟩
      have h1' : ba.size ≤ b.size + (c.length + 1) * (48 * (G.numV + 1) ^ 3 + 30) := h1
      have h2 : (c.length + 1) * (48 * (G.numV + 1) ^ 3 + 30) ≤
          (maxC + 1) * (48 * (G.numV + 1) ^ 3 + 30) :=
        Nat.mul_le_mul_right _ (by omega)
      change ba.size ≤ _; omega
  | weaken idx c =>
      dsimp only [DAGResStep.isValid, DAGResStep.clause] at hStepVal ⊢
      cases hget : done[idx]? with
      | none => rw [hget] at hStepVal; cases hStepVal
      | some c₀ =>
          rw [hget] at hStepVal
          have hlt : idx < done.length := by
            rcases Nat.lt_or_ge idx done.length with h | h
            · exact h
            · rw [List.getElem?_eq_none h] at hget; cases hget
          have hgetD : done.getD idx [] = c₀ := by
            rw [List.getD_eq_getElem?_getD, hget]; rfl
          have hSub : ∀ l ∈ c₀, l ∈ c := fun l hl =>
            of_decide_eq_true (List.all_eq_true.mp hStepVal l hl)
          have hSubEdge : ∀ x y : Fin (forbidClauseGraph G L c₀).numV,
              (forbidClauseGraph G L c₀).adj x y = true →
              (forbidClauseGraph G L c).adj x y = true := fun x y hxy => by
            dsimp only [forbidClauseGraph] at hxy ⊢
            rcases Bool.or_eq_true_iff.mp hxy with hG | hAny
            · rw [hG]; rfl
            · obtain ⟨l, hl, hm⟩ := List.any_eq_true.mp hAny
              rw [Bool.or_eq_true]; right
              exact List.any_eq_true.mpr ⟨l, hSub l hl, hm⟩
          have hHasC0 : b.HasGraph (idxMap idx) (forbidClauseGraph G L c₀) :=
            hgetD ▸ hDone idx hlt
          obtain ⟨⟨bw, jw⟩, h1, hgw, hmw⟩ := pushAddEdges b (idxMap idx) hHasC0
            (H := forbidClauseGraph G L c) rfl hSubEdge
          refine ⟨(bw, jw), ?_, hgw, hmw⟩
          have h1' : bw.size ≤ b.size + G.numV * G.numV * (G.numV + 1) := h1
          have hcb : G.numV * G.numV * (G.numV + 1) ≤ (G.numV + 1) ^ 3 := by
            have hsq : G.numV * G.numV ≤ (G.numV + 1) * (G.numV + 1) :=
              Nat.mul_le_mul (Nat.le_succ _) (Nat.le_succ _)
            rw [Nat.pow_succ, Nat.pow_two]; exact Nat.mul_le_mul_right _ hsq
          have h2 : (G.numV + 1) ^ 3 ≤ (maxC + 1) * (48 * (G.numV + 1) ^ 3 + 30) := by
            have hle : 1 ≤ maxC + 1 := Nat.succ_pos _
            calc (G.numV + 1) ^ 3 ≤ 1 * (48 * (G.numV + 1) ^ 3 + 30) := by omega
              _ ≤ (maxC + 1) * (48 * (G.numV + 1) ^ 3 + 30) := Nat.mul_le_mul_right _ hle
          change bw.size ≤ _; omega
  | resolve pivot i₁ i₂ res =>
      dsimp only [DAGResStep.isValid, DAGResStep.clause] at hStepVal ⊢
      cases h1 : done[i₁]? with
      | none => rw [h1] at hStepVal; cases hStepVal
      | some c₁ =>
          cases h2 : done[i₂]? with
          | none => rw [h1, h2] at hStepVal; cases hStepVal
          | some c₂ =>
              rw [h1, h2] at hStepVal
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hStepVal
              obtain ⟨⟨⟨_, _⟩, hsub1⟩, hsub2⟩ := hStepVal
              have hi₁ : i₁ < done.length := by
                rcases Nat.lt_or_ge i₁ done.length with h | h
                · exact h
                · rw [List.getElem?_eq_none h] at h1; cases h1
              have hi₂ : i₂ < done.length := by
                rcases Nat.lt_or_ge i₂ done.length with h | h
                · exact h
                · rw [List.getElem?_eq_none h] at h2; cases h2
              have hgd1 : done.getD i₁ [] = c₁ := by rw [List.getD_eq_getElem?_getD, h1]; rfl
              have hgd2 : done.getD i₂ [] = c₂ := by rw [List.getD_eq_getElem?_getD, h2]; rfl
              have hS1 : ∀ l ∈ c₁, l = ⟨pivot, true⟩ ∨ l ∈ res := fun l hl => by
                have h := List.all_eq_true.mp hsub1 l hl
                simp only [Bool.or_eq_true, decide_eq_true_eq] at h
                exact h
              have hS2 : ∀ l ∈ c₂, l = ⟨pivot, false⟩ ∨ l ∈ res := fun l hl => by
                have h := List.all_eq_true.mp hsub2 l hl
                simp only [Bool.or_eq_true, decide_eq_true_eq] at h
                exact h
              obtain ⟨⟨br, ir⟩, h1', hgr, hmr⟩ := pushResolveForbid b G L pivot (idxMap i₁) (idxMap i₂)
                c₁ c₂ res (hgd1 ▸ hDone i₁ hi₁) (hgd2 ▸ hDone i₂ hi₂) hS1 hS2
              refine ⟨(br, ir), ?_, hgr, hmr⟩
              have h1'' : br.size ≤ b.size + 4 * (G.numV + 1) ^ 3 := h1'
              have h2' : 4 * (G.numV + 1) ^ 3 ≤
                  (maxC + 1) * (48 * (G.numV + 1) ^ 3 + 30) := by
                have hle : 1 ≤ maxC + 1 := Nat.succ_pos _
                calc 4 * (G.numV + 1) ^ 3 ≤ 1 * (48 * (G.numV + 1) ^ 3 + 30) := by omega
                  _ ≤ (maxC + 1) * (48 * (G.numV + 1) ^ 3 + 30) := Nat.mul_le_mul_right _ hle
              change br.size ≤ _; omega

/-- Replay any valid `DAGResStep` list into `HajosDAGBuilder` given a `HasClauseGadget` provider
for every axiom clause in `F`. -/
private def replayDAGResSteps {N : Nat} {F : CNF N} (G : HajosGraph) (L : SatGraphLayout N G)
    (maxC : Nat) (hMaxC : ∀ c ∈ F, c.length ≤ maxC)
    (hGad : (c : Clause N) → c ∈ F → HasClauseGadget G L c) :
    (steps : List (DAGResStep N)) → (done : List (Clause N)) →
    dagStepsValid F done steps = true →
    (b : HajosDAGBuilder) → (idxMap : Nat → Nat) →
    (∀ k < done.length, b.HasGraph (idxMap k) (forbidClauseGraph G L (done.getD k []))) →
    DAGResReplayOut G L b done steps maxC
  | [], done, _, b, idxMap, hDone =>
      { out := b, idxMap := idxMap
        size_le := by simp
        hasAll := by simpa only [List.map_nil, List.append_nil] using hDone
        mono := fun _ _ h => h }
  | s :: rest, done, hVal, b, idxMap, hDone =>
      have hAnd := Bool.and_eq_true_iff.mp hVal
      match replayOneDAGResStep G L maxC hMaxC hGad done s hAnd.1 b idxMap hDone with
      | ⟨(b1, idxNew), hStepSz, hStepG, hStepMono⟩ =>
        let idxMap1 : Nat → Nat := fun k => if k = done.length then idxNew else idxMap k
        have hDone1 : ∀ k < (done ++ [s.clause]).length,
            b1.HasGraph (idxMap1 k) (forbidClauseGraph G L ((done ++ [s.clause]).getD k [])) := by
          intro k hk
          rw [List.length_append, List.length_singleton] at hk
          by_cases hkeq : k = done.length
          · subst hkeq
            dsimp only [idxMap1]; rw [ite_pos_eq rfl]
            have hget : (done ++ [s.clause]).getD done.length [] = s.clause := by
              simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _),
                Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
            rw [hget]; exact hStepG
          · dsimp only [idxMap1]; rw [ite_neg_eq hkeq]
            have hklt : k < done.length := by omega
            have hget : (done ++ [s.clause]).getD k [] = done.getD k [] := by
              simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hklt]
            rw [hget]; exact hStepMono _ _ (hDone k hklt)
        match replayDAGResSteps G L maxC hMaxC hGad rest (done ++ [s.clause]) hAnd.2
            b1 idxMap1 hDone1 with
        | ⟨subOut, subIdxMap, subSz, subAll, subMono⟩ =>
          have hAssoc : done ++ (s :: rest).map DAGResStep.clause =
              (done ++ [s.clause]) ++ rest.map DAGResStep.clause := by
            simp [List.append_assoc]
          { out := subOut
            idxMap := subIdxMap
            size_le := by
              have h1 : b1.size ≤ b.size + (maxC + 1) * (48 * (G.numV + 1) ^ 3 + 30) := hStepSz
              have h2 : subOut.size ≤
                  b1.size + rest.length * ((maxC + 1) * (48 * (G.numV + 1) ^ 3 + 30)) := subSz
              rw [List.length_cons, Nat.add_mul, Nat.one_mul]; omega
            hasAll := by rw [hAssoc]; exact subAll
            mono := fun j K hj => subMono j K (hStepMono j K hj) }

/-- **DAG Resolution to Hajós Compiler (`dagResToHajosBuilder`):** given a `DAGResProof F`,
a `SatGraphLayout N G`, and a `HasClauseGadget` witness for every clause in `F`, derives `G`
in a `HajosDAGBuilder` of size `≤ π.size * ((maxC + 1) * (48 * (G.numV + 1)^3 + 30))`. -/
def dagResToHajosBuilder {N : Nat} {F : CNF N} (G : HajosGraph) (L : SatGraphLayout N G)
    (maxC : Nat) (hMaxC : ∀ c ∈ F, c.length ≤ maxC)
    (hGad : (c : Clause N) → c ∈ F → HasClauseGadget G L c)
    (π : DAGResProof F) :
    { r : HajosDAGBuilder × Nat //
      r.1.size ≤ π.size * ((maxC + 1) * (48 * (G.numV + 1) ^ 3 + 30)) ∧
      r.1.HasGraph r.2 G } := by
  let rep := replayDAGResSteps G L maxC hMaxC hGad π.steps [] π.valid
    HajosDAGBuilder.empty (fun _ => 0) (fun _ h => False.elim (Nat.not_lt_zero _ h))
  have hPos : 0 < π.steps.length := List.length_pos_of_ne_nil π.nonempty
  have hLastLt : π.steps.length - 1 < ([] ++ π.steps.map DAGResStep.clause).length := by
    simp only [List.nil_append, List.length_map]; omega
  have hLastEq : ([] ++ π.steps.map DAGResStep.clause).getD (π.steps.length - 1) [] = [] := by
    simp only [List.nil_append, List.getD_eq_getElem?_getD]
    have hlt : π.steps.length - 1 < (π.steps.map DAGResStep.clause).length := by
      simp only [List.length_map]; omega
    rw [List.getElem?_eq_getElem hlt, Option.getD_some, List.getElem_map]
    have hget : π.steps[π.steps.length - 1] = π.steps.getLast π.nonempty :=
      (List.getLast_eq_getElem π.nonempty).symm
    rw [hget, π.last_nil]
  have hHasG : rep.out.HasGraph (rep.idxMap (π.steps.length - 1)) G := by
    have h := rep.hasAll (π.steps.length - 1) hLastLt
    rw [hLastEq, forbidClauseGraph_nil] at h
    exact h
  refine ⟨(rep.out, rep.idxMap (π.steps.length - 1)), ?_, hHasG⟩
  have h := rep.size_le
  have hempty : HajosDAGBuilder.empty.size = 0 := rfl
  rw [hempty, Nat.zero_add] at h
  exact h

/-! ## Section 3: ER Extension Elimination and `Hajós` `p`-Simulates `ER` & `EF` -/

/-- Boolean adjacency predicate for an explicit list of undirected `Nat` edges. -/
private def edgesAdj (es : List (Nat × Nat)) (x y : Nat) : Bool :=
  es.any (fun p => edgeMatch x y p.1 p.2)

private theorem edgesAdj_symm (es : List (Nat × Nat)) (x y : Nat) :
    edgesAdj es x y = edgesAdj es y x := by
  induction es with
  | nil => rfl
  | cons p ps ih =>
      simp only [edgesAdj, List.any_cons, edgeMatch_symm x y p.1 p.2]
      exact congrArg _ ih

private theorem edgesAdj_loopless (es : List (Nat × Nat)) (h : ∀ p ∈ es, p.1 ≠ p.2) (x : Nat) :
    edgesAdj es x x = false := by
  induction es with
  | nil => rfl
  | cons p ps ih =>
      simp only [edgesAdj, List.any_cons]
      rw [edgeMatch_self_false (h p List.mem_cons_self), Bool.false_or]
      exact ih (fun q hq => h q (List.mem_cons_of_mem _ hq))

private theorem edgesAdj_of_mem {es : List (Nat × Nat)} {u v : Nat} (h : (u, v) ∈ es) :
    edgesAdj es u v = true :=
  List.any_eq_true.mpr ⟨(u, v), h, edgeMatch_eq_self u v⟩

private theorem edgesAdj_true_iff (es : List (Nat × Nat)) (x y : Nat) :
    edgesAdj es x y = true ↔ ∃ p ∈ es, (x = p.1 ∧ y = p.2) ∨ (x = p.2 ∧ y = p.1) := by
  dsimp only [edgesAdj]
  rw [List.any_eq_true]
  constructor
  · rintro ⟨p, hp, hm⟩; exact ⟨p, hp, (edgeMatch_true_iff _ _ _ _).mp hm⟩
  · rintro ⟨p, hp, hm⟩; exact ⟨p, hp, (edgeMatch_true_iff _ _ _ _).mpr hm⟩

/-- The `24` undirected edges of a single `11`-vertex Tseitin extension block `z ↔ (a ∧ b)`
appended at suffix offset `m` (`m .. m + 10`):
- `m, m + 1`: `posZ, negZ` (triangle with `vB = 2`)
- `m + 2, m + 3`: top OR-gadget for `[¬z, ℓ₁]` (`negZ ∨ a`)
- `m + 4, m + 5`: top OR-gadget for `[¬z, ℓ₂]` (`negZ ∨ b`)
- `m + 6, m + 7, m + 8`: mid OR-gadget for `o₃ = posZ ∨ a'`
- `m + 9, m + 10`: top OR-gadget for `o₃ ∨ b'` (completing `[z, ¬ℓ₁, ¬ℓ₂]`). -/
private def extBlockEdges (m a a' b b' : Nat) : List (Nat × Nat) :=
  [ (m, m + 1), (m, 2), (m + 1, 2),
    (m + 2, m + 3), (m + 2, 0), (m + 3, 0), (m + 1, m + 2), (a, m + 3),
    (m + 4, m + 5), (m + 4, 0), (m + 5, 0), (m + 1, m + 4), (b, m + 5),
    (m + 6, m + 7), (m + 6, m + 8), (m + 7, m + 8), (m, m + 6), (a', m + 7), (m + 8, 2),
    (m + 9, m + 10), (m + 9, 0), (m + 10, 0), (m + 8, m + 9), (b', m + 10) ]

/-- Append one `11`-vertex Tseitin extension block `z ↔ (a ∧ b)` to `G`. -/
def addExtBlock (G : HajosGraph) (h3 : 3 ≤ G.numV) (a a' b b' : Fin G.numV) : HajosGraph where
  numV := G.numV + 11
  adj := fun u v =>
    (if hu : u.val < G.numV then
      if hv : v.val < G.numV then G.adj ⟨u.val, hu⟩ ⟨v.val, hv⟩ else false
     else false) ||
    edgesAdj (extBlockEdges G.numV a.val a'.val b.val b'.val) u.val v.val
  symm := fun u v => by
    rw [edgesAdj_symm]
    congr 1
    by_cases hu : u.val < G.numV <;> by_cases hv : v.val < G.numV
    · simp only [hu, hv, ↓reduceDIte]; exact G.symm _ _
    · simp [hu, hv]
    · simp [hu, hv]
    · simp [hu, hv]
  loopless := fun u => by
    have ha := a.isLt; have ha' := a'.isLt; have hb := b.isLt; have hb' := b'.isLt
    have hne : ∀ p ∈ extBlockEdges G.numV a.val a'.val b.val b'.val, p.1 ≠ p.2 := by
      intro p hp
      simp only [extBlockEdges, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    rw [edgesAdj_loopless _ hne u.val, Bool.or_false]
    by_cases hu : u.val < G.numV
    · simp only [hu, ↓reduceDIte]; exact G.loopless _
    · simp [hu]

/-- Appending an `11`-vertex extension block extends the underlying graph. -/
theorem extendsGraph_addExtBlock (G : HajosGraph) (h3 : 3 ≤ G.numV) (a a' b b' : Fin G.numV) :
    ExtendsGraph G (addExtBlock G h3 a a' b b') :=
  ⟨by dsimp [addExtBlock]; omega, fun u v huv => by
    simp [addExtBlock, u.isLt, v.isLt, huv]⟩

private theorem addExtBlock_edge_mem {G : HajosGraph} {h3 : 3 ≤ G.numV} {a a' b b' : Fin G.numV}
    {u v : Fin (addExtBlock G h3 a a' b b').numV}
    (hmem : (u.val, v.val) ∈ extBlockEdges G.numV a.val a'.val b.val b'.val) :
    (addExtBlock G h3 a a' b b').adj u v = true := by
  dsimp only [addExtBlock]
  rw [Bool.or_eq_true]; right
  exact edgesAdj_of_mem hmem

/-- Palette-index assignment `extSuffixPalIdx b₁ b₂ k ∈ {0, 1, 2}` for suffix offset `k < 11`. -/
private def extSuffixPalIdx (b₁ b₂ : Bool) (k : Nat) : Fin 3 :=
  let z := b₁ && b₂
  let o3 := z || !b₁
  match k with
  | 0 => if z then colC0 else colC1
  | 1 => if z then colC1 else colC0
  | 2 => if !z then colC1 else colC2
  | 3 => if !z then colC2 else colC1
  | 4 => if !z then colC1 else colC2
  | 5 => if !z then colC2 else colC1
  | 6 => if z then colC1 else if !b₁ then colC2 else colC0
  | 7 => if !z && !b₁ then colC1 else colC2
  | 8 => if o3 then colC0 else colC1
  | 9 => if o3 then colC1 else colC2
  | _ => if o3 then colC2 else colC1

/-- Embeds a palette index `c : Fin 3` as a palette vertex in `Fin m` (`3 ≤ m`). -/
private def palOfIdx (m : Nat) (h3 : 3 ≤ m) (c : Fin 3) : Fin m := ⟨c.val, by omega⟩

/-- Suffix homomorphism `φ_{b₁, b₂} : addExtBlock G h3 a a' b b' → G ∪ {vF, u₁} ∪ {vF, u₂}`
mapping the `11` suffix vertices into the palette `{0, 1, 2}` according to truth values `(b₁, b₂)`. -/
private def extSuffixHomMap (m : Nat) (h3 : 3 ≤ m) (b₁ b₂ : Bool) (x : Fin (m + 11)) : Fin m :=
  if hx : x.val < m then ⟨x.val, hx⟩
  else palOfIdx m h3 (extSuffixPalIdx b₁ b₂ (x.val - m))

private theorem extSuffixHomMap_id (m : Nat) (h3 : 3 ≤ m) (b₁ b₂ : Bool)
    (x : Fin (m + 11)) (hx : x.val < m) :
    (extSuffixHomMap m h3 b₁ b₂ x).val = x.val := by
  dsimp only [extSuffixHomMap]; rw [dite_pos_eq hx]

private theorem extSuffixHomMap_offset (m : Nat) (h3 : 3 ≤ m) (b₁ b₂ : Bool) (k : Nat) (hk : k < 11) :
    extSuffixHomMap m h3 b₁ b₂ ⟨m + k, by omega⟩ = palOfIdx m h3 (extSuffixPalIdx b₁ b₂ k) := by
  dsimp only [extSuffixHomMap]
  rw [dite_neg_eq (by omega : ¬ m + k < m), Nat.add_sub_cancel_left]

/-- All `20` internal/palette edges of `extBlockEdges` map to distinct palette indices under every
`(b₁, b₂) : Bool × Bool`. -/
private theorem extSuffixPalIdx_edges_ne :
    ∀ b₁ b₂ : Bool,
      extSuffixPalIdx b₁ b₂ 0 ≠ extSuffixPalIdx b₁ b₂ 1 ∧
      extSuffixPalIdx b₁ b₂ 0 ≠ colC2 ∧
      extSuffixPalIdx b₁ b₂ 1 ≠ colC2 ∧
      extSuffixPalIdx b₁ b₂ 2 ≠ extSuffixPalIdx b₁ b₂ 3 ∧
      extSuffixPalIdx b₁ b₂ 2 ≠ colC0 ∧
      extSuffixPalIdx b₁ b₂ 3 ≠ colC0 ∧
      extSuffixPalIdx b₁ b₂ 1 ≠ extSuffixPalIdx b₁ b₂ 2 ∧
      extSuffixPalIdx b₁ b₂ 4 ≠ extSuffixPalIdx b₁ b₂ 5 ∧
      extSuffixPalIdx b₁ b₂ 4 ≠ colC0 ∧
      extSuffixPalIdx b₁ b₂ 5 ≠ colC0 ∧
      extSuffixPalIdx b₁ b₂ 1 ≠ extSuffixPalIdx b₁ b₂ 4 ∧
      extSuffixPalIdx b₁ b₂ 6 ≠ extSuffixPalIdx b₁ b₂ 7 ∧
      extSuffixPalIdx b₁ b₂ 6 ≠ extSuffixPalIdx b₁ b₂ 8 ∧
      extSuffixPalIdx b₁ b₂ 7 ≠ extSuffixPalIdx b₁ b₂ 8 ∧
      extSuffixPalIdx b₁ b₂ 0 ≠ extSuffixPalIdx b₁ b₂ 6 ∧
      extSuffixPalIdx b₁ b₂ 8 ≠ colC2 ∧
      extSuffixPalIdx b₁ b₂ 9 ≠ extSuffixPalIdx b₁ b₂ 10 ∧
      extSuffixPalIdx b₁ b₂ 9 ≠ colC0 ∧
      extSuffixPalIdx b₁ b₂ 10 ≠ colC0 ∧
      extSuffixPalIdx b₁ b₂ 8 ≠ extSuffixPalIdx b₁ b₂ 9 := by
  decide

private theorem extSuffixHom_valid (G : HajosGraph) (hp : HasPalette G)
    (a a' b b' : Fin G.numV)
    (ha3 : 3 ≤ a.val) (ha'3 : 3 ≤ a'.val) (hb3 : 3 ≤ b.val) (hb'3 : 3 ≤ b'.val)
    (haB : G.adj a (palB G.numV hp.h3) = true) (ha'B : G.adj a' (palB G.numV hp.h3) = true)
    (hbB : G.adj b (palB G.numV hp.h3) = true) (hb'B : G.adj b' (palB G.numV hp.h3) = true)
    (b₁ b₂ : Bool) :
    let u₁ := if b₁ then a else a'
    let u₂ := if b₂ then b else b'
    have hu₁ : palF G.numV hp.h3 ≠ u₁ := fun h => by
      have hv := congrArg Fin.val h; dsimp [palF, u₁] at hv; cases b₁ <;> simp at hv <;> omega
    have hu₂ : palF G.numV hp.h3 ≠ u₂ := fun h => by
      have hv := congrArg Fin.val h; dsimp [palF, u₂] at hv; cases b₂ <;> simp at hv <;> omega
    let H₁ := addEdge G (palF G.numV hp.h3) u₁ hu₁
    let H₁₂ := addEdge H₁ (palF G.numV hp.h3) u₂ hu₂
    IsHomomorphism (addExtBlock G hp.h3 a a' b b') H₁₂ (extSuffixHomMap G.numV hp.h3 b₁ b₂) := by
  intro u₁ u₂ hu₁ hu₂ H₁ H₁₂ x y hxy
  have hpH : HasPalette H₁₂ := (hp.lift (extendsGraph_addEdge G _ _ hu₁)).lift
    (extendsGraph_addEdge H₁ _ _ hu₂)
  have hOldEdge : ∀ p q : Fin G.numV, G.adj p q = true → H₁₂.adj p q = true := fun p q h =>
    addEdge_adj_old _ _ _ _ (addEdge_adj_old _ _ _ _ h)
  have hPalNe : ∀ c₁ c₂ : Fin 3, c₁ ≠ c₂ →
      H₁₂.adj (palOfIdx G.numV hp.h3 c₁) (palOfIdx G.numV hp.h3 c₂) = true := by
    intro c₁ c₂ hne
    rcases c₁ with ⟨v1, hv1⟩; rcases c₂ with ⟨v2, hv2⟩
    rcases (by omega : v1 = 0 ∨ v1 = 1 ∨ v1 = 2) with rfl | rfl | rfl <;>
    rcases (by omega : v2 = 0 ∨ v2 = 1 ∨ v2 = 2) with rfl | rfl | rfl
    · exact False.elim (hne rfl)
    · exact hpH.h01
    · exact hpH.h02
    · exact (H₁₂.symm _ _).trans hpH.h01
    · exact False.elim (hne rfl)
    · exact hpH.h12
    · exact (H₁₂.symm _ _).trans hpH.h02
    · exact (H₁₂.symm _ _).trans hpH.h12
    · exact False.elim (hne rfl)
  have hCheckPair : ∀ p ∈ extBlockEdges G.numV a.val a'.val b.val b'.val,
      ∀ (x y : Fin (G.numV + 11)), x.val = p.1 → y.val = p.2 →
        H₁₂.adj (extSuffixHomMap G.numV hp.h3 b₁ b₂ x)
          (extSuffixHomMap G.numV hp.h3 b₁ b₂ y) = true := by
    intro p hmem x y hx hy
    have hVal : ∀ (k : Nat) (hk : k < 11) (w : Fin (G.numV + 11)), w.val = G.numV + k →
        extSuffixHomMap G.numV hp.h3 b₁ b₂ w = palOfIdx G.numV hp.h3 (extSuffixPalIdx b₁ b₂ k) :=
      fun k hk w hw => by
        rw [show w = ⟨G.numV + k, by omega⟩ from Fin.ext hw]
        exact extSuffixHomMap_offset _ _ _ _ k hk
    have hOldV : ∀ (v : Fin G.numV) (w : Fin (G.numV + 11)), w.val = v.val →
        extSuffixHomMap G.numV hp.h3 b₁ b₂ w = v := fun v w hw => by
      dsimp only [extSuffixHomMap]; rw [dite_pos_eq (by have := v.isLt; omega)]; exact Fin.ext hw
    have haF : b₁ = true → H₁₂.adj a (palF G.numV hp.h3) = true := fun hb1 => by
      have heq : u₁ = a := by dsimp [u₁]; rw [hb1]; rfl
      rw [← heq]; exact addEdge_adj_old _ _ _ _ (addEdge_adj_swap G _ _ hu₁)
    have ha'F : b₁ = false → H₁₂.adj a' (palF G.numV hp.h3) = true := fun hb1 => by
      have heq : u₁ = a' := by dsimp [u₁]; rw [hb1]; rfl
      rw [← heq]; exact addEdge_adj_old _ _ _ _ (addEdge_adj_swap G _ _ hu₁)
    have hbF : b₂ = true → H₁₂.adj b (palF G.numV hp.h3) = true := fun hb2 => by
      have heq : u₂ = b := by dsimp [u₂]; rw [hb2]; rfl
      rw [← heq]; exact addEdge_adj_swap H₁ _ _ hu₂
    have hb'F : b₂ = false → H₁₂.adj b' (palF G.numV hp.h3) = true := fun hb2 => by
      have heq : u₂ = b' := by dsimp [u₂]; rw [hb2]; rfl
      rw [← heq]; exact addEdge_adj_swap H₁ _ _ hu₂
    obtain ⟨he1, he2, he3, he4, he5, he6, he7, he8, he9, he10,
      he11, he12, he13, he14, he15, he16, he17, he18, he19, he20⟩ := extSuffixPalIdx_edges_ne b₁ b₂
    simp only [extBlockEdges, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [hVal 0 (by omega) x hx, hVal 1 (by omega) y hy]; exact hPalNe _ _ he1
    · rw [hVal 0 (by omega) x hx, hOldV (palOfIdx G.numV hp.h3 colC2) y hy]; exact hPalNe _ _ he2
    · rw [hVal 1 (by omega) x hx, hOldV (palOfIdx G.numV hp.h3 colC2) y hy]; exact hPalNe _ _ he3
    · rw [hVal 2 (by omega) x hx, hVal 3 (by omega) y hy]; exact hPalNe _ _ he4
    · rw [hVal 2 (by omega) x hx, hOldV (palOfIdx G.numV hp.h3 colC0) y hy]; exact hPalNe _ _ he5
    · rw [hVal 3 (by omega) x hx, hOldV (palOfIdx G.numV hp.h3 colC0) y hy]; exact hPalNe _ _ he6
    · rw [hVal 1 (by omega) x hx, hVal 2 (by omega) y hy]; exact hPalNe _ _ he7
    · rw [hOldV a x hx, hVal 3 (by omega) y hy]
      cases b₁ <;> cases b₂
      · exact hOldEdge _ _ haB
      · exact hOldEdge _ _ haB
      · exact hOldEdge _ _ haB
      · exact haF rfl
    · rw [hVal 4 (by omega) x hx, hVal 5 (by omega) y hy]; exact hPalNe _ _ he8
    · rw [hVal 4 (by omega) x hx, hOldV (palOfIdx G.numV hp.h3 colC0) y hy]; exact hPalNe _ _ he9
    · rw [hVal 5 (by omega) x hx, hOldV (palOfIdx G.numV hp.h3 colC0) y hy]; exact hPalNe _ _ he10
    · rw [hVal 1 (by omega) x hx, hVal 4 (by omega) y hy]; exact hPalNe _ _ he11
    · rw [hOldV b x hx, hVal 5 (by omega) y hy]
      cases b₁ <;> cases b₂
      · exact hOldEdge _ _ hbB
      · exact hOldEdge _ _ hbB
      · exact hOldEdge _ _ hbB
      · exact hbF rfl
    · rw [hVal 6 (by omega) x hx, hVal 7 (by omega) y hy]; exact hPalNe _ _ he12
    · rw [hVal 6 (by omega) x hx, hVal 8 (by omega) y hy]; exact hPalNe _ _ he13
    · rw [hVal 7 (by omega) x hx, hVal 8 (by omega) y hy]; exact hPalNe _ _ he14
    · rw [hVal 0 (by omega) x hx, hVal 6 (by omega) y hy]; exact hPalNe _ _ he15
    · rw [hOldV a' x hx, hVal 7 (by omega) y hy]
      cases b₁ <;> cases b₂
      · exact ha'F rfl
      · exact ha'F rfl
      · exact hOldEdge _ _ ha'B
      · exact hOldEdge _ _ ha'B
    · rw [hVal 8 (by omega) x hx, hOldV (palOfIdx G.numV hp.h3 colC2) y hy]; exact hPalNe _ _ he16
    · rw [hVal 9 (by omega) x hx, hVal 10 (by omega) y hy]; exact hPalNe _ _ he17
    · rw [hVal 9 (by omega) x hx, hOldV (palOfIdx G.numV hp.h3 colC0) y hy]; exact hPalNe _ _ he18
    · rw [hVal 10 (by omega) x hx, hOldV (palOfIdx G.numV hp.h3 colC0) y hy]; exact hPalNe _ _ he19
    · rw [hVal 8 (by omega) x hx, hVal 9 (by omega) y hy]; exact hPalNe _ _ he20
    · rw [hOldV b' x hx, hVal 10 (by omega) y hy]
      cases b₁ <;> cases b₂
      · exact hOldEdge _ _ hb'B
      · exact hOldEdge _ _ hb'B
      · exact hb'F rfl
      · exact hOldEdge _ _ hb'B
  dsimp only [addExtBlock] at hxy
  rcases Bool.or_eq_true_iff.mp hxy with hOld | hNew
  · by_cases hx : x.val < G.numV
    · by_cases hy : y.val < G.numV
      · rw [dite_pos_eq hx, dite_pos_eq hy] at hOld
        dsimp only [extSuffixHomMap]; rw [dite_pos_eq hx, dite_pos_eq hy]
        exact hOldEdge _ _ hOld
      · rw [dite_pos_eq hx, dite_neg_eq hy] at hOld; cases hOld
    · rw [dite_neg_eq hx] at hOld; cases hOld
  · obtain ⟨p, hpMem, hmatch⟩ := (edgesAdj_true_iff _ _ _).mp hNew
    rcases hmatch with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · exact hCheckPair p hpMem x y hx hy
    · exact (H₁₂.symm _ _).trans (hCheckPair p hpMem y x hy hx)

/-- **Extension-Block Elimination (`pushElimExtBlock`):**
given `addExtBlock G hp.h3 a a' b b'` already derived in `b`, derives `G` in `4` suffix
homomorphism contractions + `3` join-merges (`≤ 10 * (G.numV + 12)^3`). -/
def pushElimExtBlock (b : HajosDAGBuilder) (i : Nat) (G : HajosGraph) (hp : HasPalette G)
    (a a' b' b'' : Fin G.numV)
    (ha3 : 3 ≤ a.val) (ha'3 : 3 ≤ a'.val) (hb3 : 3 ≤ b'.val) (hb'3 : 3 ≤ b''.val)
    (haB : G.adj a (palB G.numV hp.h3) = true) (ha'B : G.adj a' (palB G.numV hp.h3) = true)
    (hbB : G.adj b' (palB G.numV hp.h3) = true) (hb'B : G.adj b'' (palB G.numV hp.h3) = true)
    (haPair : G.adj a a' = true) (hbPair : G.adj b' b'' = true)
    (hExt : b.HasGraph i (addExtBlock G hp.h3 a a' b' b'')) :
    { r : HajosDAGBuilder × Nat //
      r.1.size ≤ b.size + 10 * (G.numV + 12) ^ 3 ∧
      r.1.HasGraph r.2 G ∧
      (∀ j K, b.HasGraph j K → r.1.HasGraph j K) } := by
  let vF := palF G.numV hp.h3
  have hFa : vF ≠ a := fun h => by have := congrArg Fin.val h; dsimp [vF, palF] at this; omega
  have hFa' : vF ≠ a' := fun h => by have := congrArg Fin.val h; dsimp [vF, palF] at this; omega
  have hFb : vF ≠ b' := fun h => by have := congrArg Fin.val h; dsimp [vF, palF] at this; omega
  have hFb' : vF ≠ b'' := fun h => by have := congrArg Fin.val h; dsimp [vF, palF] at this; omega
  let Ga := addEdge G vF a hFa
  let Ga' := addEdge G vF a' hFa'
  let Ga_b := addEdge Ga vF b' hFb
  let Ga_b' := addEdge Ga vF b'' hFb'
  let Ga'_b := addEdge Ga' vF b' hFb
  let Ga'_b' := addEdge Ga' vF b'' hFb'
  obtain ⟨⟨b1, j1⟩, hs1, hg1, hm1⟩ := pushContractSuffixHom b i hExt 11 rfl
    (H := Ga_b) (extSuffixHomMap G.numV hp.h3 true true)
    (extSuffixHomMap_id G.numV hp.h3 true true)
    (extSuffixHom_valid G hp a a' b' b'' ha3 ha'3 hb3 hb'3 haB ha'B hbB hb'B true true)
  obtain ⟨⟨b2, j2⟩, hs2, hg2, hm2⟩ := pushContractSuffixHom b1 i (hm1 _ _ hExt) 11 rfl
    (H := Ga_b') (extSuffixHomMap G.numV hp.h3 true false)
    (extSuffixHomMap_id G.numV hp.h3 true false)
    (extSuffixHom_valid G hp a a' b' b'' ha3 ha'3 hb3 hb'3 haB ha'B hbB hb'B true false)
  obtain ⟨⟨b3, j3⟩, hs3, hg3, hm3⟩ := pushJoinRemoveEdgePair b2 j1 j2 Ga vF b' b'' hFb hFb'
    (addEdge_adj_old G vF a hFa hbPair) (hm2 _ _ hg1) hg2
  obtain ⟨⟨b4, j4⟩, hs4, hg4, hm4⟩ := pushContractSuffixHom b3 i
    (hm3 _ _ (hm2 _ _ (hm1 _ _ hExt))) 11 rfl
    (H := Ga'_b) (extSuffixHomMap G.numV hp.h3 false true)
    (extSuffixHomMap_id G.numV hp.h3 false true)
    (extSuffixHom_valid G hp a a' b' b'' ha3 ha'3 hb3 hb'3 haB ha'B hbB hb'B false true)
  obtain ⟨⟨b5, j5⟩, hs5, hg5, hm5⟩ := pushContractSuffixHom b4 i
    (hm4 _ _ (hm3 _ _ (hm2 _ _ (hm1 _ _ hExt)))) 11 rfl
    (H := Ga'_b') (extSuffixHomMap G.numV hp.h3 false false)
    (extSuffixHomMap_id G.numV hp.h3 false false)
    (extSuffixHom_valid G hp a a' b' b'' ha3 ha'3 hb3 hb'3 haB ha'B hbB hb'B false false)
  obtain ⟨⟨b6, j6⟩, hs6, hg6, hm6⟩ := pushJoinRemoveEdgePair b5 j4 j5 Ga' vF b' b'' hFb hFb'
    (addEdge_adj_old G vF a' hFa' hbPair) (hm5 _ _ hg4) hg5
  obtain ⟨⟨b7, j7⟩, hs7, hg7, hm7⟩ := pushJoinRemoveEdgePair b6 j3 j6 G vF a a' hFa hFa'
    haPair (hm6 _ _ (hm5 _ _ (hm4 _ _ hg3))) hg6
  refine ⟨(b7, j7), ?_, hg7, fun j K hj =>
    hm7 _ _ (hm6 _ _ (hm5 _ _ (hm4 _ _ (hm3 _ _ (hm2 _ _ (hm1 _ _ hj))))))⟩
  have hC1 : 11 * (G.numV + 11) + G.numV * G.numV * (G.numV + 1) ≤ (G.numV + 12) ^ 3 := by
    have h1 : (G.numV + 12) ^ 3 = G.numV * G.numV * G.numV + 36 * (G.numV * G.numV) + 432 * G.numV + 1728 := by
      ring
    have h2 : G.numV * G.numV * (G.numV + 1) = G.numV * G.numV * G.numV + G.numV * G.numV := by
      ring
    omega
  have hC2 : (G.numV + 1) * (2 * G.numV) ≤ (G.numV + 12) ^ 3 := by
    have h1 : (G.numV + 1) * (2 * G.numV) ≤ (G.numV + 12) * (2 * (G.numV + 12)) :=
      Nat.mul_le_mul (by omega) (by omega)
    have h2 : (G.numV + 12) * (2 * (G.numV + 12)) ≤ (G.numV + 12) ^ 3 := by
      rw [Nat.pow_succ, Nat.pow_two]
      have hmul : (G.numV + 12) * (2 * (G.numV + 12)) =
          ((G.numV + 12) * (G.numV + 12)) * 2 := by
        rw [Nat.mul_left_comm, Nat.mul_comm 2]
      rw [hmul]
      exact Nat.mul_le_mul_left _ (by omega)
    exact Nat.le_trans h1 h2
  have hs1' : b1.size ≤ b.size + 11 * (G.numV + 11) + G.numV * G.numV * (G.numV + 1) := hs1
  have hs2' : b2.size ≤ b1.size + 11 * (G.numV + 11) + G.numV * G.numV * (G.numV + 1) := hs2
  have hs3' : b3.size ≤ b2.size + (G.numV + 1) * (2 * G.numV) := hs3
  have hs4' : b4.size ≤ b3.size + 11 * (G.numV + 11) + G.numV * G.numV * (G.numV + 1) := hs4
  have hs5' : b5.size ≤ b4.size + 11 * (G.numV + 11) + G.numV * G.numV * (G.numV + 1) := hs5
  have hs6' : b6.size ≤ b5.size + (G.numV + 1) * (2 * G.numV) := hs6
  have hs7' : b7.size ≤ b6.size + (G.numV + 1) * (2 * G.numV) := hs7
  change b7.size ≤ b.size + 10 * (G.numV + 12) ^ 3
  omega

/-- Vertex index of literal `l : Lit (n + k)` inside `extGraph` (base literals live in
`baseSatGraph n`, extension variable `n + j` lives at `baseV + 11 * j` / `baseV + 11 * j + 1`). -/
def extLitV (baseV n k : Nat) (l : Lit (n + k)) : Nat :=
  if l.var.val < n then
    if l.sign then 3 + 2 * l.var.val else 3 + 2 * l.var.val + 1
  else
    let j := l.var.val - n
    if l.sign then baseV + 11 * j else baseV + 11 * j + 1

/-- Every extended literal vertex index is at least `3` (disjoint from palette `{0, 1, 2}`). -/
theorem extLitV_ge_three (baseV n k : Nat) (h3 : 3 ≤ baseV) (l : Lit (n + k)) :
    3 ≤ extLitV baseV n k l := by
  dsimp only [extLitV]
  by_cases h : l.var.val < n
  · rw [ite_pos_eq h]; cases l.sign <;> (simp only [Bool.false_eq_true, ↓reduceIte]; omega)
  · rw [ite_neg_eq h]; cases l.sign <;> (simp only [Bool.false_eq_true, ↓reduceIte]; omega)

/-- Any literal over variables `< n + idx` maps below `baseV + 11 * idx`. -/
theorem extLitV_lt_of_var_lt (baseV n k idx : Nat) (hBase : 3 + 2 * n ≤ baseV)
    (l : Lit (n + k)) (hl : l.var.val < n + idx) :
    extLitV baseV n k l < baseV + 11 * idx := by
  dsimp only [extLitV]
  by_cases h : l.var.val < n
  · rw [ite_pos_eq h]; cases l.sign <;> (simp only [Bool.false_eq_true, ↓reduceIte]; omega)
  · rw [ite_neg_eq h]; cases l.sign <;> (simp only [Bool.false_eq_true, ↓reduceIte]; omega)

/-- Build the `HasOrChain` witness for `addOrChain` over `G`. -/
private def hasOrChain_addOrChain {N : Nat} (litV : Lit N → Nat) :
    ∀ (ls : List (Lit N)), ls ≠ [] → ∀ (G : HajosGraph) (h3 : 3 ≤ G.numV)
      (hlit : ∀ l, litV l < G.numV) (acc : Fin G.numV)
      (L : SatGraphLayout N (addOrChain litV G h3 hlit acc ls)),
      (∀ l, (L.litV l).val = litV l) →
      HasOrChain (addOrChain litV G h3 hlit acc ls) L
        ⟨acc.val, Nat.lt_of_lt_of_le acc.isLt (extendsGraph_addOrChain litV ls G h3 hlit acc).le⟩ ls
  | [], hne, _, _, _, _, _, _ => False.elim (hne rfl)
  | [l], _, G, h3, hlit, acc, L, hL =>
      let G' := addTopOrGadget G acc ⟨litV l, hlit l⟩ h3
      let p : Fin G'.numV := ⟨G.numV, by dsimp [G', addTopOrGadget]; omega⟩
      let q : Fin G'.numV := ⟨G.numV + 1, by dsimp [G', addTopOrGadget]; omega⟩
      have hLitEq : L.litV l = ⟨litV l, by dsimp [addOrChain, addTopOrGadget]; have := hlit l; omega⟩ :=
        Fin.ext (hL l)
      .last _ l p q (by dsimp [p]; omega) (by dsimp [q]; omega)
        (by simp [addOrChain, addTopOrGadget, p, q, edgeMatch_eq_self])
        (by simp [addOrChain, addTopOrGadget, p, palT, edgeMatch_eq_self])
        (by simp [addOrChain, addTopOrGadget, q, palT, edgeMatch_eq_self])
        (by simp [addOrChain, addTopOrGadget, p, edgeMatch_eq_self])
        (by rw [hLitEq]; simp [addOrChain, addTopOrGadget, q, edgeMatch_eq_self])
  | l :: l' :: rest, _, G, h3, hlit, acc, L, hL =>
      let G₁ := addMidOrGadget G acc ⟨litV l, hlit l⟩ h3
      have h3₁ : 3 ≤ G₁.numV := by dsimp [G₁, addMidOrGadget]; omega
      have hlit₁ : ∀ l₀, litV l₀ < G₁.numV := fun l₀ => by
        have := hlit l₀; dsimp [G₁, addMidOrGadget]; omega
      let o : Fin G₁.numV := ⟨G.numV + 2, by dsimp [G₁, addMidOrGadget]; omega⟩
      have hext2 := extendsGraph_addOrChain litV (l' :: rest) G₁ h3₁ hlit₁ o
      let G' := addOrChain litV G₁ h3₁ hlit₁ o (l' :: rest)
      let p : Fin G'.numV := ⟨G.numV, Nat.lt_of_lt_of_le (by dsimp [G₁, addMidOrGadget]; omega) hext2.le⟩
      let q : Fin G'.numV := ⟨G.numV + 1, Nat.lt_of_lt_of_le (by dsimp [G₁, addMidOrGadget]; omega) hext2.le⟩
      let o' : Fin G'.numV := ⟨G.numV + 2, Nat.lt_of_lt_of_le o.isLt hext2.le⟩
      have hLitEq : L.litV l = ⟨litV l, Nat.lt_of_lt_of_le (hlit₁ l) hext2.le⟩ := Fin.ext (hL l)
      .step _ l (l' :: rest) p q o' (by dsimp [p]; omega) (by dsimp [q]; omega) (by dsimp [o']; omega)
        (hext2.edge ⟨G.numV, by dsimp [G₁, addMidOrGadget]; omega⟩
          ⟨G.numV + 1, by dsimp [G₁, addMidOrGadget]; omega⟩
          (by simp [G₁, addMidOrGadget, edgeMatch_eq_self]))
        (hext2.edge ⟨G.numV, by dsimp [G₁, addMidOrGadget]; omega⟩ o
          (by simp [G₁, addMidOrGadget, o, edgeMatch_eq_self]))
        (hext2.edge ⟨G.numV + 1, by dsimp [G₁, addMidOrGadget]; omega⟩ o
          (by simp [G₁, addMidOrGadget, o, edgeMatch_eq_self]))
        (hext2.edge ⟨acc.val, by dsimp [G₁, addMidOrGadget]; have := acc.isLt; omega⟩
          ⟨G.numV, by dsimp [G₁, addMidOrGadget]; omega⟩
          (by simp [G₁, addMidOrGadget, edgeMatch_eq_self]))
        (by
          rw [hLitEq]
          exact hext2.edge ⟨litV l, hlit₁ l⟩ ⟨G.numV + 1, by dsimp [G₁, addMidOrGadget]; omega⟩
            (by simp [G₁, addMidOrGadget, edgeMatch_eq_self]))
        (hext2.edge o (palB G₁.numV h3₁) (by simp [G₁, addMidOrGadget, o, palB, edgeMatch_eq_self]))
        (hasOrChain_addOrChain litV (l' :: rest) (List.cons_ne_nil _ _) G₁ h3₁ hlit₁ o L hL)

/-- Build the `HasClauseGadget` witness for a single `addClauseGadget` step. -/
private def hasClauseGadget_addClauseGadget {N : Nat} (litV : Lit N → Nat) (hge : ∀ l, 3 ≤ litV l)
    (G : HajosGraph) (h3 : 3 ≤ G.numV) (hlit : ∀ l, litV l < G.numV) (c : Clause N)
    (L : SatGraphLayout N (addClauseGadget litV hge G h3 hlit c))
    (hL : ∀ l, (L.litV l).val = litV l) :
    HasClauseGadget (addClauseGadget litV hge G h3 hlit c) L c := by
  cases c with
  | nil =>
      let G' := addEmptyClauseGadget G h3
      let w : Fin G'.numV := ⟨G.numV, by dsimp [G', addEmptyClauseGadget]; omega⟩
      exact .empty w
        (by simp [addClauseGadget, addEmptyClauseGadget, w, palT, edgeMatch_eq_self])
        (by simp [addClauseGadget, addEmptyClauseGadget, w, palF, edgeMatch_eq_self])
        (by simp [addClauseGadget, addEmptyClauseGadget, w, palB, edgeMatch_eq_self])
  | cons l₁ rest =>
      cases rest with
      | nil =>
          have hEq : L.litV l₁ = ⟨litV l₁, hlit l₁⟩ := Fin.ext (hL l₁)
          refine .unit l₁ ?_
          rw [hEq]
          exact addEdge_adj_self G ⟨litV l₁, hlit l₁⟩ (palF G.numV h3)
            (fun heq => by have h1 := hge l₁; have h2 := congrArg Fin.val heq; dsimp [palF] at h2; omega)
      | cons l₂ tail =>
          have hEq : L.litV l₁ = ⟨litV l₁, Nat.lt_of_lt_of_le (hlit l₁)
              (extendsGraph_addOrChain litV (l₂ :: tail) G h3 hlit ⟨litV l₁, hlit l₁⟩).le⟩ :=
            Fin.ext (hL l₁)
          refine .chain l₁ l₂ tail ?_
          rw [hEq]
          exact hasOrChain_addOrChain litV (l₂ :: tail) (List.cons_ne_nil _ _) G h3 hlit
            ⟨litV l₁, hlit l₁⟩ L hL

/-- Build `HasClauseGadget` for any clause `c ∈ cs` inside `addClauseList`. -/
private def hasClauseGadget_addClauseList {N : Nat} (litV : Lit N → Nat) (hge : ∀ l, 3 ≤ litV l) :
    ∀ (cs : CNF N) (G : HajosGraph) (h3 : 3 ≤ G.numV) (hlit : ∀ l, litV l < G.numV)
      (L₀ : SatGraphLayout N G), (∀ l, (L₀.litV l).val = litV l) →
      ∀ (c : Clause N), c ∈ cs →
      HasClauseGadget (addClauseList litV hge G h3 hlit cs)
        (L₀.lift (extendsGraph_addClauseList litV hge cs G h3 hlit)) c
  | [], _, _, _, _, _, _, hc => False.elim (List.not_mem_nil hc)
  | d :: ds, G, h3, hlit, L₀, hL₀, c, hc =>
      if hcd : c = d then
        hcd.symm ▸
          let G₁ := addClauseGadget litV hge G h3 hlit d
          let hext1 := extendsGraph_addClauseGadget litV hge G h3 hlit d
          let hext2 := extendsGraph_addClauseList litV hge ds G₁
            (Nat.le_trans h3 hext1.le) (fun l => Nat.lt_of_lt_of_le (hlit l) hext1.le)
          (hasClauseGadget_addClauseGadget litV hge G h3 hlit d (L₀.lift hext1) hL₀).lift hext2
      else
        let G₁ := addClauseGadget litV hge G h3 hlit d
        let hext1 := extendsGraph_addClauseGadget litV hge G h3 hlit d
        have hmem : c ∈ ds := by
          rcases List.mem_cons.mp hc with h | h
          · exact False.elim (hcd h)
          · exact h
        hasClauseGadget_addClauseList litV hge ds G₁
          (Nat.le_trans h3 hext1.le) (fun l => Nat.lt_of_lt_of_le (hlit l) hext1.le)
          (L₀.lift hext1) hL₀ c hmem

/-- `SatGraphLayout n (baseSatGraph n)` using `baseLitV`. -/
def baseSatLayout (n : Nat) : SatGraphLayout n (baseSatGraph n) where
  pal :=
    let h := baseSatGraph_pal_adj n
    ⟨by dsimp [baseSatGraph]; omega, h.1, h.2.1, h.2.2⟩
  litV := fun l => ⟨baseLitV l, baseLitV_lt l⟩
  litGe := baseLitV_ge_three
  litAdjB := baseSatGraph_lit_adj_B
  litPair := baseSatGraph_pair_adj

/-- Append a list of `ERExtDef`s sequentially onto a graph `G` starting at extension offset `idx`,
producing `extGraphAux baseV n k idx defs G`. -/
def extGraphAux (baseV n k : Nat) (hBase : 3 + 2 * n ≤ baseV) :
    (idx : Nat) → (defs : List (ERExtDef (n + k))) →
    (erExtDefsValid n k idx defs = true) →
    (G : HajosGraph) → (G.numV = baseV + 11 * idx) → HajosGraph
  | _, [], _, G, _ => G
  | idx, d :: rest, hVal, G, hV =>
      have hAnd := Bool.and_eq_true_iff.mp hVal
      have h12 := Bool.and_eq_true_iff.mp hAnd.1
      have hL1 : d.lit1.var.val < n + idx := of_decide_eq_true h12.1
      have hL2 : d.lit2.var.val < n + idx := of_decide_eq_true h12.2
      have h3 : 3 ≤ G.numV := by omega
      let a : Fin G.numV := ⟨extLitV baseV n k d.lit1, by
        have := extLitV_lt_of_var_lt baseV n k idx hBase d.lit1 hL1; omega⟩
      let a' : Fin G.numV := ⟨extLitV baseV n k d.lit1.neg, by
        have := extLitV_lt_of_var_lt baseV n k idx hBase d.lit1.neg hL1; omega⟩
      let b : Fin G.numV := ⟨extLitV baseV n k d.lit2, by
        have := extLitV_lt_of_var_lt baseV n k idx hBase d.lit2 hL2; omega⟩
      let b' : Fin G.numV := ⟨extLitV baseV n k d.lit2.neg, by
        have := extLitV_lt_of_var_lt baseV n k idx hBase d.lit2.neg hL2; omega⟩
      let G₁ := addExtBlock G h3 a a' b b'
      extGraphAux baseV n k hBase (idx + 1) rest hAnd.2 G₁ (by dsimp [G₁, addExtBlock]; omega)

/-- Exact vertex count of `extGraphAux`: `baseV + 11 * (idx + defs.length)`. -/
theorem extGraphAux_numV (baseV n k : Nat) (hBase : 3 + 2 * n ≤ baseV) :
    ∀ (idx : Nat) (defs : List (ERExtDef (n + k))) (hVal : erExtDefsValid n k idx defs = true)
      (G : HajosGraph) (hV : G.numV = baseV + 11 * idx),
      (extGraphAux baseV n k hBase idx defs hVal G hV).numV = baseV + 11 * (idx + defs.length)
  | idx, [], _, G, hV => by simp [extGraphAux, hV]
  | idx, d :: rest, hVal, G, hV => by
      dsimp only [extGraphAux]
      exact (extGraphAux_numV baseV n k hBase (idx + 1) rest
        (Bool.and_eq_true_iff.mp hVal).2 _ (by change G.numV + 11 = baseV + 11 * (idx + 1); omega)).trans
        (by simp only [List.length_cons]; omega)

/-- `extGraphAux` extends its starting graph `G`. -/
theorem extendsGraph_extGraphAux (baseV n k : Nat) (hBase : 3 + 2 * n ≤ baseV) :
    ∀ (idx : Nat) (defs : List (ERExtDef (n + k))) (hVal : erExtDefsValid n k idx defs = true)
      (G : HajosGraph) (hV : G.numV = baseV + 11 * idx),
      ExtendsGraph G (extGraphAux baseV n k hBase idx defs hVal G hV)
  | _, [], _, G, _ => extendsGraph_refl G
  | idx, d :: rest, hVal, G, hV =>
      have hAnd := Bool.and_eq_true_iff.mp hVal
      have h12 := Bool.and_eq_true_iff.mp hAnd.1
      have hL1 : d.lit1.var.val < n + idx := of_decide_eq_true h12.1
      have hL2 : d.lit2.var.val < n + idx := of_decide_eq_true h12.2
      have h3 : 3 ≤ G.numV := by omega
      let a : Fin G.numV := ⟨extLitV baseV n k d.lit1, by
        have := extLitV_lt_of_var_lt baseV n k idx hBase d.lit1 hL1; omega⟩
      let a' : Fin G.numV := ⟨extLitV baseV n k d.lit1.neg, by
        have := extLitV_lt_of_var_lt baseV n k idx hBase d.lit1.neg hL1; omega⟩
      let b : Fin G.numV := ⟨extLitV baseV n k d.lit2, by
        have := extLitV_lt_of_var_lt baseV n k idx hBase d.lit2 hL2; omega⟩
      let b' : Fin G.numV := ⟨extLitV baseV n k d.lit2.neg, by
        have := extLitV_lt_of_var_lt baseV n k idx hBase d.lit2.neg hL2; omega⟩
      let G₁ := addExtBlock G h3 a a' b b'
      let h1 := extendsGraph_addExtBlock G h3 a a' b b'
      let h2 := extendsGraph_extGraphAux baseV n k hBase (idx + 1) rest
        hAnd.2 G₁ (by change G.numV + 11 = baseV + 11 * (idx + 1); omega)
      extendsGraph_trans h1 h2

/-- Partial `SatGraphLayout` for variables `< n + idx` inside a graph `G` with `G.numV = baseV + 11 * idx`. -/
private structure PartialExtInv (baseV n k : Nat) (G : HajosGraph) (idx : Nat) : Prop where
  pal : HasPalette G
  litAdjB : ∀ (l : Lit (n + k)) (hl : extLitV baseV n k l < G.numV),
    l.var.val < n + idx → G.adj ⟨extLitV baseV n k l, hl⟩ (palB G.numV pal.h3) = true
  litPair : ∀ (v : Fin (n + k)) (hp : extLitV baseV n k ⟨v, true⟩ < G.numV)
    (hn : extLitV baseV n k ⟨v, false⟩ < G.numV),
    v.val < n + idx →
    G.adj ⟨extLitV baseV n k ⟨v, true⟩, hp⟩ ⟨extLitV baseV n k ⟨v, false⟩, hn⟩ = true

private theorem partialExtInv_step (baseV n k idx : Nat) (hBase : 3 + 2 * n ≤ baseV)
    (G : HajosGraph) (hV : G.numV = baseV + 11 * idx)
    (inv : PartialExtInv baseV n k G idx) (a a' b b' : Fin G.numV) :
    PartialExtInv baseV n k (addExtBlock G inv.pal.h3 a a' b b') (idx + 1) := by
  let G₁ := addExtBlock G inv.pal.h3 a a' b b'
  have hext := extendsGraph_addExtBlock G inv.pal.h3 a a' b b'
  refine ⟨inv.pal.lift hext, fun l hl hlt => ?_, fun v hp hn hlt => ?_⟩
  · by_cases hprev : l.var.val < n + idx
    · have hl0 : extLitV baseV n k l < G.numV := by
        have := extLitV_lt_of_var_lt baseV n k idx hBase l hprev; omega
      exact hext.edge ⟨extLitV baseV n k l, hl0⟩ (palB G.numV inv.pal.h3)
        (inv.litAdjB l hl0 hprev)
    · have heq : l.var.val = n + idx := by omega
      have hge : ¬ l.var.val < n := by omega
      have hsub : l.var.val - n = idx := by omega
      apply addExtBlock_edge_mem
      dsimp only [extLitV, palB]
      rw [ite_neg_eq hge, hsub]
      cases l.sign <;> simp [extBlockEdges, hV]
  · by_cases hprev : v.val < n + idx
    · have hp0 : extLitV baseV n k ⟨v, true⟩ < G.numV := by
        have := extLitV_lt_of_var_lt baseV n k idx hBase ⟨v, true⟩ hprev; omega
      have hn0 : extLitV baseV n k ⟨v, false⟩ < G.numV := by
        have := extLitV_lt_of_var_lt baseV n k idx hBase ⟨v, false⟩ hprev; omega
      exact hext.edge ⟨extLitV baseV n k ⟨v, true⟩, hp0⟩ ⟨extLitV baseV n k ⟨v, false⟩, hn0⟩
        (inv.litPair v hp0 hn0 hprev)
    · have heq : v.val = n + idx := by omega
      have hge : ¬ v.val < n := by omega
      have hsub : v.val - n = idx := by omega
      apply addExtBlock_edge_mem
      dsimp only [extLitV]
      rw [ite_neg_eq hge, ite_neg_eq hge, hsub]
      simp [extBlockEdges, hV]

private theorem partialExtInv_aux (baseV n k : Nat) (hBase : 3 + 2 * n ≤ baseV) :
    ∀ (idx : Nat) (defs : List (ERExtDef (n + k))) (hVal : erExtDefsValid n k idx defs = true)
      (G : HajosGraph) (hV : G.numV = baseV + 11 * idx),
      PartialExtInv baseV n k G idx →
      PartialExtInv baseV n k (extGraphAux baseV n k hBase idx defs hVal G hV) (idx + defs.length)
  | idx, [], _, G, _, inv => by simpa [extGraphAux] using inv
  | idx, d :: rest, hVal, G, hV, inv => by
      dsimp only [extGraphAux]
      have hAnd := Bool.and_eq_true_iff.mp hVal
      have h12 := Bool.and_eq_true_iff.mp hAnd.1
      have hL1 : d.lit1.var.val < n + idx := of_decide_eq_true h12.1
      have hL2 : d.lit2.var.val < n + idx := of_decide_eq_true h12.2
      let a : Fin G.numV := ⟨extLitV baseV n k d.lit1, by
        have := extLitV_lt_of_var_lt baseV n k idx hBase d.lit1 hL1; omega⟩
      let a' : Fin G.numV := ⟨extLitV baseV n k d.lit1.neg, by
        have := extLitV_lt_of_var_lt baseV n k idx hBase d.lit1.neg hL1; omega⟩
      let b : Fin G.numV := ⟨extLitV baseV n k d.lit2, by
        have := extLitV_lt_of_var_lt baseV n k idx hBase d.lit2 hL2; omega⟩
      let b' : Fin G.numV := ⟨extLitV baseV n k d.lit2.neg, by
        have := extLitV_lt_of_var_lt baseV n k idx hBase d.lit2.neg hL2; omega⟩
      have h1 := partialExtInv_step baseV n k idx hBase G hV inv a a' b b'
      have h2 := partialExtInv_aux baseV n k hBase (idx + 1) rest
        hAnd.2 (addExtBlock G inv.pal.h3 a a' b b')
        (by change G.numV + 11 = baseV + 11 * (idx + 1); omega) h1
      have heq : idx + 1 + rest.length = idx + (d :: rest).length := by
        simp only [List.length_cons]; omega
      exact heq ▸ h2

/-- Build `HasClauseGadget` for all extension clauses generated by `erAllExtClauses n k idx defs`. -/
private def hasClauseGadget_extClauses (baseV n k : Nat) (hBase : 3 + 2 * n ≤ baseV) :
    ∀ (idx : Nat) (defs : List (ERExtDef (n + k))) (hVal : erExtDefsValid n k idx defs = true)
      (G : HajosGraph) (hV : G.numV = baseV + 11 * idx)
      (L : SatGraphLayout (n + k) (extGraphAux baseV n k hBase idx defs hVal G hV)),
      (∀ l, (L.litV l).val = extLitV baseV n k l) →
      ∀ (c : Clause (n + k)),
      c ∈ erAllExtClauses n k idx defs →
      HasClauseGadget (extGraphAux baseV n k hBase idx defs hVal G hV) L c
  | _, [], _, _, _, _, _, _, hc => False.elim (List.not_mem_nil hc)
  | idx, d :: rest, hVal, G, hV, L, hL, c, hc => by
      dsimp only [erAllExtClauses] at hc
      by_cases hlt : n + idx < n + k
      · rw [dite_pos_eq hlt] at hc
        dsimp only [extGraphAux] at L hL ⊢
        have hAnd := Bool.and_eq_true_iff.mp hVal
        have h12 := Bool.and_eq_true_iff.mp hAnd.1
        have hL1 : d.lit1.var.val < n + idx := of_decide_eq_true h12.1
        have hL2 : d.lit2.var.val < n + idx := of_decide_eq_true h12.2
        let a : Fin G.numV := ⟨extLitV baseV n k d.lit1, by
          have := extLitV_lt_of_var_lt baseV n k idx hBase d.lit1 hL1; omega⟩
        let a' : Fin G.numV := ⟨extLitV baseV n k d.lit1.neg, by
          have := extLitV_lt_of_var_lt baseV n k idx hBase d.lit1.neg hL1; omega⟩
        let b : Fin G.numV := ⟨extLitV baseV n k d.lit2, by
          have := extLitV_lt_of_var_lt baseV n k idx hBase d.lit2 hL2; omega⟩
        let b' : Fin G.numV := ⟨extLitV baseV n k d.lit2.neg, by
          have := extLitV_lt_of_var_lt baseV n k idx hBase d.lit2.neg hL2; omega⟩
        let G₁ := addExtBlock G (by omega) a a' b b'
        have hG1v : G₁.numV = G.numV + 11 := rfl
        have hV₁ : G₁.numV = baseV + 11 * (idx + 1) := by omega
        have hextR := extendsGraph_extGraphAux baseV n k hBase (idx + 1) rest hAnd.2 G₁ hV₁
        let GF := extGraphAux baseV n k hBase (idx + 1) rest hAnd.2 G₁ hV₁
        let z : Fin (n + k) := ⟨n + idx, hlt⟩
        have hzPos : (L.litV ⟨z, true⟩).val = G.numV := by
          rw [hL]; dsimp only [extLitV, z]
          rw [ite_neg_eq (by omega : ¬ n + idx < n), Nat.add_sub_cancel_left]; simp [hV]
        have hzNeg : (L.litV ⟨z, false⟩).val = G.numV + 1 := by
          rw [hL]; dsimp only [extLitV, z]
          rw [ite_neg_eq (by omega : ¬ n + idx < n), Nat.add_sub_cancel_left]; simp [hV]
        have hE : ∀ u v : Fin GF.numV,
            (u.val, v.val) ∈ extBlockEdges G.numV a.val a'.val b.val b'.val →
            u.val < G₁.numV → v.val < G₁.numV → GF.adj u v = true := fun u v hm hu hv =>
          hextR.edge ⟨u.val, hu⟩ ⟨v.val, hv⟩ (addExtBlock_edge_mem hm)
        if h1 : c = [⟨z, false⟩, d.lit1] then
          rw [h1]
          let p : Fin GF.numV := ⟨G.numV + 2, Nat.lt_of_lt_of_le (by omega) hextR.le⟩
          let q : Fin GF.numV := ⟨G.numV + 3, Nat.lt_of_lt_of_le (by omega) hextR.le⟩
          exact .chain ⟨z, false⟩ d.lit1 [] (.last _ _ p q
            (by dsimp only [p]; omega) (by dsimp only [q]; omega)
            (hE p q (by dsimp only [p, q, extBlockEdges]; simp only [List.mem_cons, true_or, or_true])
              (by dsimp only [p]; omega) (by dsimp only [q]; omega))
            (hE p _ (by dsimp only [p, palT, extBlockEdges]; simp only [List.mem_cons, true_or, or_true])
              (by dsimp only [p]; omega) (by dsimp only [palT]; omega))
            (hE q _ (by dsimp only [q, palT, extBlockEdges]; simp only [List.mem_cons, true_or, or_true])
              (by dsimp only [q]; omega) (by dsimp only [palT]; omega))
            (hE _ p (by rw [hzNeg]; dsimp only [p, extBlockEdges]; simp only [List.mem_cons, true_or, or_true])
              (by rw [hzNeg]; omega) (by dsimp only [p]; omega))
            (hE _ q (by rw [hL]; dsimp only [q, a, extBlockEdges]; simp only [List.mem_cons, true_or, or_true])
              (by rw [hL]; have := a.isLt; dsimp only [a] at this ⊢; omega) (by dsimp only [q]; omega)))
        else if h2 : c = [⟨z, false⟩, d.lit2] then
          rw [h2]
          let p : Fin GF.numV := ⟨G.numV + 4, Nat.lt_of_lt_of_le (by omega) hextR.le⟩
          let q : Fin GF.numV := ⟨G.numV + 5, Nat.lt_of_lt_of_le (by omega) hextR.le⟩
          exact .chain ⟨z, false⟩ d.lit2 [] (.last _ _ p q
            (by dsimp only [p]; omega) (by dsimp only [q]; omega)
            (hE p q (by dsimp only [p, q, extBlockEdges]; simp only [List.mem_cons, true_or, or_true])
              (by dsimp only [p]; omega) (by dsimp only [q]; omega))
            (hE p _ (by dsimp only [p, palT, extBlockEdges]; simp only [List.mem_cons, true_or, or_true])
              (by dsimp only [p]; omega) (by dsimp only [palT]; omega))
            (hE q _ (by dsimp only [q, palT, extBlockEdges]; simp only [List.mem_cons, true_or, or_true])
              (by dsimp only [q]; omega) (by dsimp only [palT]; omega))
            (hE _ p (by rw [hzNeg]; dsimp only [p, extBlockEdges]; simp only [List.mem_cons, true_or, or_true])
              (by rw [hzNeg]; omega) (by dsimp only [p]; omega))
            (hE _ q (by rw [hL]; dsimp only [q, b, extBlockEdges]; simp only [List.mem_cons, true_or, or_true])
              (by rw [hL]; have := b.isLt; dsimp only [b] at this ⊢; omega) (by dsimp only [q]; omega)))
        else if h3' : c = [⟨z, true⟩, d.lit1.neg, d.lit2.neg] then
          rw [h3']
          let p3 : Fin GF.numV := ⟨G.numV + 6, Nat.lt_of_lt_of_le (by omega) hextR.le⟩
          let q3 : Fin GF.numV := ⟨G.numV + 7, Nat.lt_of_lt_of_le (by omega) hextR.le⟩
          let o3 : Fin GF.numV := ⟨G.numV + 8, Nat.lt_of_lt_of_le (by omega) hextR.le⟩
          let p4 : Fin GF.numV := ⟨G.numV + 9, Nat.lt_of_lt_of_le (by omega) hextR.le⟩
          let q4 : Fin GF.numV := ⟨G.numV + 10, Nat.lt_of_lt_of_le (by omega) hextR.le⟩
          exact .chain ⟨z, true⟩ d.lit1.neg [d.lit2.neg]
            (.step _ _ _ p3 q3 o3 (by dsimp only [p3]; omega) (by dsimp only [q3]; omega) (by dsimp only [o3]; omega)
              (hE p3 q3 (by dsimp only [p3, q3, extBlockEdges]; simp only [List.mem_cons, true_or, or_true])
                (by dsimp only [p3]; omega) (by dsimp only [q3]; omega))
              (hE p3 o3 (by dsimp only [p3, o3, extBlockEdges]; simp only [List.mem_cons, true_or, or_true])
                (by dsimp only [p3]; omega) (by dsimp only [o3]; omega))
              (hE q3 o3 (by dsimp only [q3, o3, extBlockEdges]; simp only [List.mem_cons, true_or, or_true])
                (by dsimp only [q3]; omega) (by dsimp only [o3]; omega))
              (hE _ p3 (by rw [hzPos]; dsimp only [p3, extBlockEdges]; simp only [List.mem_cons, true_or, or_true])
                (by rw [hzPos]; omega) (by dsimp only [p3]; omega))
              (hE _ q3 (by rw [hL]; dsimp only [q3, a', extBlockEdges]; simp only [List.mem_cons, true_or, or_true])
                (by rw [hL]; have := a'.isLt; dsimp only [a'] at this ⊢; omega) (by dsimp only [q3]; omega))
              (hE o3 _ (by dsimp only [o3, palB, extBlockEdges]; simp only [List.mem_cons, true_or, or_true])
                (by dsimp only [o3]; omega) (by dsimp only [palB]; omega))
              (.last _ _ p4 q4 (by dsimp only [p4]; omega) (by dsimp only [q4]; omega)
                (hE p4 q4 (by dsimp only [p4, q4, extBlockEdges]; simp only [List.mem_cons, true_or, or_true])
                  (by dsimp only [p4]; omega) (by dsimp only [q4]; omega))
                (hE p4 _ (by dsimp only [p4, palT, extBlockEdges]; simp only [List.mem_cons, true_or, or_true])
                  (by dsimp only [p4]; omega) (by dsimp only [palT]; omega))
                (hE q4 _ (by dsimp only [q4, palT, extBlockEdges]; simp only [List.mem_cons, true_or, or_true])
                  (by dsimp only [q4]; omega) (by dsimp only [palT]; omega))
                (hE o3 p4 (by dsimp only [o3, p4, extBlockEdges]; simp only [List.mem_cons, true_or, or_true])
                  (by dsimp only [o3]; omega) (by dsimp only [p4]; omega))
                (hE _ q4 (by rw [hL]; dsimp only [q4, b', extBlockEdges]; simp only [List.mem_cons, true_or, or_true])
                  (by rw [hL]; have := b'.isLt; dsimp only [b'] at this ⊢; omega) (by dsimp only [q4]; omega))))
        else
          have hmemRest : c ∈ erAllExtClauses n k (idx + 1) rest := by
            rcases List.mem_append.mp hc with hT | hR
            · dsimp only [tseitinAndClauses] at hT
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hT
              rcases hT with h | h | h
              · exact False.elim (h1 h)
              · exact False.elim (h2 h)
              · exact False.elim (h3' h)
            · exact hR
          exact hasClauseGadget_extClauses baseV n k hBase (idx + 1) rest hAnd.2 G₁ hV₁ L hL c hmemRest
      · rw [dite_neg_eq hlt] at hc; exact False.elim (List.not_mem_nil hc)

private theorem partialExtInv_litPair_of_lit {baseV n k idx : Nat} {G : HajosGraph}
    (hBase : 3 + 2 * n ≤ baseV) (hV : G.numV = baseV + 11 * idx)
    (inv : PartialExtInv baseV n k G idx) (l : Lit (n + k)) (hL : l.var.val < n + idx) :
    G.adj ⟨extLitV baseV n k l, by have := extLitV_lt_of_var_lt baseV n k idx hBase l hL; omega⟩
      ⟨extLitV baseV n k l.neg, by have := extLitV_lt_of_var_lt baseV n k idx hBase l.neg hL; omega⟩ = true := by
  have h1 := inv.litPair l.var
    (by have := extLitV_lt_of_var_lt baseV n k idx hBase ⟨l.var, true⟩ hL; omega)
    (by have := extLitV_lt_of_var_lt baseV n k idx hBase ⟨l.var, false⟩ hL; omega) hL
  rcases l with ⟨v, s⟩
  cases s
  · rw [G.symm]; exact h1
  · exact h1

/-- Recursively eliminate all `defs.length` appended extension blocks from
`extGraphAux baseV n k hBase idx defs hVal G hV` back down to `G`. -/
private def pushElimExtDefs (baseV n k : Nat) (hBase : 3 + 2 * n ≤ baseV) :
    (idx : Nat) → (defs : List (ERExtDef (n + k))) →
    (hVal : erExtDefsValid n k idx defs = true) →
    (G : HajosGraph) → (hV : G.numV = baseV + 11 * idx) →
    PartialExtInv baseV n k G idx →
    (b : HajosDAGBuilder) → (i : Nat) →
    b.HasGraph i (extGraphAux baseV n k hBase idx defs hVal G hV) →
    { r : HajosDAGBuilder × Nat //
      r.1.size ≤ b.size + defs.length * (10 * (baseV + 11 * (idx + defs.length) + 12) ^ 3) ∧
      r.1.HasGraph r.2 G ∧
      (∀ j K, b.HasGraph j K → r.1.HasGraph j K) }
  | _, [], _, G, _, _, b, i, h =>
      ⟨(b, i), by simp, h, fun _ _ hx => hx⟩
  | idx, d :: rest, hVal, G, hV, inv, b, i, h => by
      have hAnd := Bool.and_eq_true_iff.mp hVal
      have h12 := Bool.and_eq_true_iff.mp hAnd.1
      have hL1 : d.lit1.var.val < n + idx := of_decide_eq_true h12.1
      have hL2 : d.lit2.var.val < n + idx := of_decide_eq_true h12.2
      let a : Fin G.numV := ⟨extLitV baseV n k d.lit1, by
        have := extLitV_lt_of_var_lt baseV n k idx hBase d.lit1 hL1; omega⟩
      let a' : Fin G.numV := ⟨extLitV baseV n k d.lit1.neg, by
        have := extLitV_lt_of_var_lt baseV n k idx hBase d.lit1.neg hL1; omega⟩
      let b' : Fin G.numV := ⟨extLitV baseV n k d.lit2, by
        have := extLitV_lt_of_var_lt baseV n k idx hBase d.lit2 hL2; omega⟩
      let b'' : Fin G.numV := ⟨extLitV baseV n k d.lit2.neg, by
        have := extLitV_lt_of_var_lt baseV n k idx hBase d.lit2.neg hL2; omega⟩
      let G₁ := addExtBlock G inv.pal.h3 a a' b' b''
      have hV₁ : G₁.numV = baseV + 11 * (idx + 1) := by change G.numV + 11 = _; omega
      have inv₁ := partialExtInv_step baseV n k idx hBase G hV inv a a' b' b''
      obtain ⟨⟨b1, i1⟩, hs1, hg1, hm1⟩ := pushElimExtDefs baseV n k hBase (idx + 1) rest hAnd.2
        G₁ hV₁ inv₁ b i h
      have hPair1 : G.adj a a' = true := partialExtInv_litPair_of_lit hBase hV inv d.lit1 hL1
      have hPair2 : G.adj b' b'' = true := partialExtInv_litPair_of_lit hBase hV inv d.lit2 hL2
      obtain ⟨⟨b2, i2⟩, hs2, hg2, hm2⟩ := pushElimExtBlock b1 i1 G inv.pal a a' b' b''
        (extLitV_ge_three baseV n k (by omega) d.lit1)
        (extLitV_ge_three baseV n k (by omega) d.lit1.neg)
        (extLitV_ge_three baseV n k (by omega) d.lit2)
        (extLitV_ge_three baseV n k (by omega) d.lit2.neg)
        (inv.litAdjB d.lit1 _ hL1) (inv.litAdjB d.lit1.neg _ hL1)
        (inv.litAdjB d.lit2 _ hL2) (inv.litAdjB d.lit2.neg _ hL2)
        hPair1 hPair2 hg1
      refine ⟨(b2, i2), ?_, hg2, fun j K hj => hm2 _ _ (hm1 _ _ hj)⟩
      have hidxEq : idx + 1 + rest.length = idx + (d :: rest).length := by
        simp only [List.length_cons]; omega
      rw [hidxEq] at hs1
      have hGmono : G.numV + 12 ≤ baseV + 11 * (idx + (d :: rest).length) + 12 := by
        simp only [List.length_cons]; omega
      have hpow : (G.numV + 12) ^ 3 ≤ (baseV + 11 * (idx + (d :: rest).length) + 12) ^ 3 :=
        Nat.pow_le_pow_left hGmono 3
      have hMulSplit : (d :: rest).length * (10 * (baseV + 11 * (idx + (d :: rest).length) + 12) ^ 3) =
          rest.length * (10 * (baseV + 11 * (idx + (d :: rest).length) + 12) ^ 3) +
          10 * (baseV + 11 * (idx + (d :: rest).length) + 12) ^ 3 := by
        rw [List.length_cons, Nat.add_mul, Nat.one_mul]
      change b2.size ≤ _
      rw [hMulSplit]
      have hs1' : b1.size ≤
          b.size + rest.length * (10 * (baseV + 11 * (idx + (d :: rest).length) + 12) ^ 3) := hs1
      have hs2' : b2.size ≤ b1.size + 10 * (G.numV + 12) ^ 3 := hs2
      omega

/-- Helper: every clause `c ∈ cnf` has `c.length ≤ cnfSize cnf`. -/
private theorem clause_length_le_cnfSize {n : Nat} :
    ∀ (cnf : CNF n) (c : Clause n), c ∈ cnf → c.length ≤ cnfSize cnf :=
  fun _ _ hc => Nat.le_of_succ_le (length_lt_cnfSize hc)

/-- Helper: every clause in `erAllExtClauses n k idx defs` has length `≤ 3`. -/
private theorem extClause_length_le_three (n k : Nat) :
    ∀ (idx : Nat) (defs : List (ERExtDef (n + k))) (c : Clause (n + k)),
      c ∈ erAllExtClauses n k idx defs → c.length ≤ 3
  | _, [], _, hc => False.elim (List.not_mem_nil hc)
  | idx, d :: rest, c, hc => by
      dsimp only [erAllExtClauses] at hc
      by_cases hlt : n + idx < n + k
      · rw [dite_pos_eq hlt] at hc
        rcases List.mem_append.mp hc with hT | hR
        · dsimp only [tseitinAndClauses] at hT
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hT
          rcases hT with rfl | rfl | rfl <;> simp
        · exact extClause_length_le_three n k (idx + 1) rest c hR
      · rw [dite_neg_eq hlt] at hc; exact False.elim (List.not_mem_nil hc)

/-- Lift a `HasOrChain` over `Fin n` to `Fin (n + k)` via `liftLit k` when `L'` agrees with `L`
on lifted literals. -/
private def hasOrChain_liftLit {n k : Nat} {G : HajosGraph}
    {L : SatGraphLayout n G} {L' : SatGraphLayout (n + k) G}
    (hAgree : ∀ l : Lit n, L'.litV (liftLit k l) = L.litV l) :
    {acc : Fin G.numV} → {ls : List (Lit n)} → HasOrChain G L acc ls →
    HasOrChain G L' acc (ls.map (liftLit k))
  | _, _, .last acc l p q hp hq hpq hpT hqT hap hbq =>
      .last acc (liftLit k l) p q hp hq hpq hpT hqT hap (by rw [hAgree]; exact hbq)
  | _, _, .step acc l rest p q o hp hq ho hpq hpo hqo hap hbq hoB next =>
      .step acc (liftLit k l) (rest.map (liftLit k)) p q o hp hq ho hpq hpo hqo hap
        (by rw [hAgree]; exact hbq) hoB (hasOrChain_liftLit hAgree next)

/-- Lift a `HasClauseGadget` over `Fin n` to `Fin (n + k)` via `liftClause k`. -/
private def hasClauseGadget_liftClause {n k : Nat} {G : HajosGraph}
    {L : SatGraphLayout n G} {L' : SatGraphLayout (n + k) G}
    (hAgree : ∀ l : Lit n, L'.litV (liftLit k l) = L.litV l) {C : Clause n} :
    HasClauseGadget G L C → HasClauseGadget G L' (liftClause k C)
  | .empty w hwT hwF hwB => .empty w hwT hwF hwB
  | .unit l hlF => .unit (liftLit k l) (by rw [hAgree]; exact hlF)
  | .chain l₁ l₂ rest ch =>
      .chain (liftLit k l₁) (liftLit k l₂) (rest.map (liftLit k))
        (by rw [hAgree]; exact hasOrChain_liftLit hAgree ch)

/-- Helper: retrieve original base clause `c₀ ∈ cnf` from `c ∈ liftCNF k cnf`. -/
private def findPreimageClause {n k : Nat} :
    (cnf : CNF n) → (c : Clause (n + k)) → c ∈ liftCNF k cnf → { c₀ : Clause n // c₀ ∈ cnf ∧ liftClause k c₀ = c }
  | [], _, h => False.elim (List.not_mem_nil h)
  | d :: ds, c, h =>
      if heq : liftClause k d = c then
        ⟨d, List.mem_cons_self, heq⟩
      else
        have htail : c ∈ liftCNF k ds := by
          dsimp only [liftCNF] at h
          rcases List.mem_cons.mp h with h1 | h2
          · exact False.elim (heq h1.symm)
          · exact h2
        let r := findPreimageClause ds c htail
        ⟨r.1, List.mem_cons_of_mem _ r.2.1, r.2.2⟩

/-- **Pitassi–Urquhart (1995) Constructive `ER → Hajós` Compiler (`erToHajosWithBounds`):**
compiles any Extended Resolution refutation `π : ERProof cnf` into a Hajós DAG proof
`HajosDAGProof (satTo3ColorGraph cnf)` of size `≤ 200000 * (π.size + cnfSize cnf + n + 2) ^ 5`. -/
def erToHajosWithBounds {n : Nat} {cnf : CNF n} (π : ERProof cnf) :
    { π' : HajosDAGProof (satTo3ColorGraph cnf) //
      π'.size ≤ 200000 * (π.size + cnfSize cnf + n + 2) ^ 5 } := by
  let G₀ := satTo3ColorGraph cnf
  let baseV := G₀.numV
  have hextBase := extendsGraph_base_satTo3Color cnf
  have hBase : 3 + 2 * n ≤ baseV := hextBase.le
  let k := π.extCount
  have hkEq : π.extDefs.length = k := π.extLen
  let GF := extGraphAux baseV n k hBase 0 π.extDefs π.extValid G₀ (by simp [baseV])
  have hextF := extendsGraph_extGraphAux baseV n k hBase 0 π.extDefs π.extValid G₀ (by simp [baseV])
  have hGFnumV : GF.numV = baseV + 11 * k := by
    have h := extGraphAux_numV baseV n k hBase 0 π.extDefs π.extValid G₀ (by simp [baseV])
    rw [Nat.zero_add, hkEq] at h; exact h
  have hInv0 : PartialExtInv baseV n k G₀ 0 := by
    refine ⟨(baseSatLayout n).pal.lift hextBase, fun l hl hlt => ?_, fun v hp hn hlt => ?_⟩
    · have hlt' : l.var.val < n := by omega
      let l₀ : Lit n := ⟨⟨l.var.val, hlt'⟩, l.sign⟩
      have hEq : extLitV baseV n k l = baseLitV l₀ := by
        dsimp only [extLitV, baseLitV, basePosV, baseNegV, l₀]; rw [ite_pos_eq hlt']
      have hFinEq : (⟨extLitV baseV n k l, hl⟩ : Fin G₀.numV) =
          ⟨baseLitV l₀, Nat.lt_of_lt_of_le (baseLitV_lt l₀) hextBase.le⟩ := Fin.ext hEq
      rw [hFinEq]
      exact hextBase.edge ⟨baseLitV l₀, baseLitV_lt l₀⟩ (palB (baseSatGraph n).numV (by dsimp [baseSatGraph]; omega))
        (baseSatGraph_lit_adj_B l₀)
    · have hlt' : v.val < n := by omega
      let v₀ : Fin n := ⟨v.val, hlt'⟩
      have hEp : extLitV baseV n k ⟨v, true⟩ = basePosV v₀ := by
        dsimp only [extLitV, basePosV, v₀]; rw [ite_pos_eq hlt']; rfl
      have hEn : extLitV baseV n k ⟨v, false⟩ = baseNegV v₀ := by
        dsimp only [extLitV, baseNegV, v₀]; rw [ite_pos_eq hlt']; rfl
      have hFp : (⟨extLitV baseV n k ⟨v, true⟩, hp⟩ : Fin G₀.numV) =
          ⟨basePosV v₀, Nat.lt_of_lt_of_le (by dsimp [baseSatGraph, basePosV]; omega) hextBase.le⟩ :=
        Fin.ext hEp
      have hFn : (⟨extLitV baseV n k ⟨v, false⟩, hn⟩ : Fin G₀.numV) =
          ⟨baseNegV v₀, Nat.lt_of_lt_of_le (by dsimp [baseSatGraph, baseNegV]; omega) hextBase.le⟩ :=
        Fin.ext hEn
      rw [hFp, hFn]
      exact hextBase.edge _ _ (baseSatGraph_pair_adj v₀)
  have hInvF : PartialExtInv baseV n k GF k := by
    have h := partialExtInv_aux baseV n k hBase 0 π.extDefs π.extValid G₀ (by simp [baseV]) hInv0
    rw [Nat.zero_add, hkEq] at h; exact h
  let LF : SatGraphLayout (n + k) GF :=
    { pal := hInvF.pal
      litV := fun l => ⟨extLitV baseV n k l, by
        have := extLitV_lt_of_var_lt baseV n k k hBase l l.var.isLt; omega⟩
      litGe := extLitV_ge_three baseV n k (by omega)
      litAdjB := fun l => hInvF.litAdjB l _ l.var.isLt
      litPair := fun v => hInvF.litPair v _ _ v.isLt }
  have hLFval : ∀ l, (LF.litV l).val = extLitV baseV n k l := fun _ => rfl
  let L0base : SatGraphLayout n GF := ((baseSatLayout n).lift hextBase).lift hextF
  have hAgree : ∀ l : Lit n, LF.litV (liftLit k l) = L0base.litV l := fun l => by
    apply Fin.ext
    dsimp only [LF, L0base, SatGraphLayout.lift, baseSatLayout, liftLit, extLitV, baseLitV,
      basePosV, baseNegV]
    rw [Fin.val_castAdd, ite_pos_eq l.var.isLt]
  let maxC := max 3 (cnfSize cnf)
  have hMaxC : ∀ c ∈ erExtendedCNF cnf π.extDefs, c.length ≤ maxC := fun c hc => by
    dsimp only [erExtendedCNF] at hc
    rcases List.mem_append.mp hc with hL | hR
    · obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hL
      dsimp only [ExtendedResAndPR.liftClause]; rw [List.length_map]
      exact Nat.le_trans (clause_length_le_cnfSize cnf c₀ hc₀) (Nat.le_max_right _ _)
    · exact Nat.le_trans (extClause_length_le_three n k 0 π.extDefs c hR) (Nat.le_max_left _ _)
  let hGad : (c : Clause (n + k)) → c ∈ erExtendedCNF cnf π.extDefs → HasClauseGadget GF LF c :=
    fun c hc =>
      if hInL : c ∈ liftCNF k cnf then
        let pre := findPreimageClause cnf c hInL
        have hg0 : HasClauseGadget G₀ ((baseSatLayout n).lift hextBase) pre.1 :=
          hasClauseGadget_addClauseList baseLitV baseLitV_ge_three cnf (baseSatGraph n)
            (by dsimp [baseSatGraph]; omega) baseLitV_lt (baseSatLayout n) (fun _ => rfl)
            pre.1 pre.2.1
        pre.2.2 ▸ hasClauseGadget_liftClause hAgree (hg0.lift hextF)
      else
        have hInR : c ∈ erAllExtClauses n k 0 π.extDefs := by
          dsimp only [erExtendedCNF] at hc
          rcases List.mem_append.mp hc with hL | hR
          · exact False.elim (hInL hL)
          · exact hR
        hasClauseGadget_extClauses baseV n k hBase 0 π.extDefs π.extValid G₀ (by simp [baseV])
          LF hLFval c hInR
  obtain ⟨⟨b1, i1⟩, hs1, hg1⟩ := dagResToHajosBuilder GF LF maxC hMaxC hGad π.resProof
  obtain ⟨⟨b2, i2⟩, hs2, hg2, _⟩ := pushElimExtDefs baseV n k hBase 0 π.extDefs π.extValid
    G₀ (by simp [baseV]) hInv0 b1 i1 hg1
  have h01Ne : palT G₀.numV hInv0.pal.h3 ≠ palF G₀.numV hInv0.pal.h3 := fun h => by
    have := congrArg Fin.val h; dsimp [palT, palF] at this; omega
  have hIdG0 : addEdge G₀ (palT G₀.numV hInv0.pal.h3) (palF G₀.numV hInv0.pal.h3) h01Ne = G₀ := by
    refine HajosGraph.ext_same rfl fun u v => ?_
    let u' : Fin G₀.numV := ⟨u.val, u.isLt⟩
    let v' : Fin G₀.numV := ⟨v.val, v.isLt⟩
    change (G₀.adj u' v' || decide (u' = palT G₀.numV hInv0.pal.h3 ∧ v' = palF G₀.numV hInv0.pal.h3) ||
      decide (u' = palF G₀.numV hInv0.pal.h3 ∧ v' = palT G₀.numV hInv0.pal.h3)) = G₀.adj u' v'
    by_cases h1 : u' = palT G₀.numV hInv0.pal.h3 ∧ v' = palF G₀.numV hInv0.pal.h3
    · rw [h1.1, h1.2, hInv0.pal.h01]; rfl
    · by_cases h2 : u' = palF G₀.numV hInv0.pal.h3 ∧ v' = palT G₀.numV hInv0.pal.h3
      · rw [h2.1, h2.2, G₀.symm, hInv0.pal.h01]; rfl
      · rw [decide_eq_false h1, decide_eq_false h2, Bool.or_false, Bool.or_false]
  let pFin := b2.push (.addEdge i2 hg2 (palT G₀.numV hInv0.pal.h3) (palF G₀.numV hInv0.pal.h3) h01Ne)
  have hFinNe : pFin.1.1.graphs ≠ [] := pFin.2.2.2.2.2.1
  have hFinLast : pFin.1.1.graphs.getLast hFinNe = G₀ := pFin.2.2.2.2.2.2.trans hIdG0
  let π' : HajosDAGProof G₀ := pFin.1.1.toProof hFinNe hFinLast
  refine ⟨π', ?_⟩
  let Z := π.size + cnfSize cnf + n + 2
  have hZ1 : 1 ≤ Z := by dsimp only [Z]; omega
  have hBaseLe : baseV ≤ 3 + 2 * n + 3 * cnfSize cnf := satTo3ColorGraph_numV_le cnf
  have hkLe : k ≤ π.size := by dsimp only [k, ERProof.size]; omega
  have hResLe : π.resProof.size ≤ π.size := by dsimp only [ERProof.size]; omega
  have hGFle : GF.numV + 1 ≤ 12 * Z := by dsimp only [Z]; omega
  have hMaxCle : maxC + 1 ≤ 2 * Z := by dsimp only [maxC, Z]; omega
  have hExtBaseLe : baseV + 11 * (0 + π.extDefs.length) + 12 ≤ 15 * Z := by
    rw [Nat.zero_add, hkEq]; dsimp only [Z]; omega
  have hCube1 : (GF.numV + 1) ^ 3 ≤ (12 * Z) ^ 3 := Nat.pow_le_pow_left hGFle 3
  have hCube2 : (baseV + 11 * (0 + π.extDefs.length) + 12) ^ 3 ≤ (15 * Z) ^ 3 :=
    Nat.pow_le_pow_left hExtBaseLe 3
  have hTerm1' : 48 * (GF.numV + 1) ^ 3 + 30 ≤ 83000 * Z ^ 3 := by
    have hpow : (12 * Z) ^ 3 = 1728 * Z ^ 3 := by rw [Nat.mul_pow]
    have hZ3 : 1 ≤ Z ^ 3 := Nat.pow_pos hZ1
    rw [hpow] at hCube1; omega
  have hPart1' : π.resProof.size * ((maxC + 1) * (48 * (GF.numV + 1) ^ 3 + 30)) ≤
      166000 * Z ^ 5 := by
    have h1 : (maxC + 1) * (48 * (GF.numV + 1) ^ 3 + 30) ≤ (2 * Z) * (83000 * Z ^ 3) :=
      Nat.mul_le_mul hMaxCle hTerm1'
    have h2 : π.resProof.size * ((maxC + 1) * (48 * (GF.numV + 1) ^ 3 + 30)) ≤
        Z * ((2 * Z) * (83000 * Z ^ 3)) :=
      Nat.mul_le_mul (by dsimp only [Z]; omega) h1
    have h3 : Z * ((2 * Z) * (83000 * Z ^ 3)) = 166000 * Z ^ 5 := by ring
    omega
  have hPart2' : π.extDefs.length * (10 * (baseV + 11 * (0 + π.extDefs.length) + 12) ^ 3) ≤
      33750 * Z ^ 5 := by
    have hpow : (15 * Z) ^ 3 = 3375 * Z ^ 3 := by rw [Nat.mul_pow]
    rw [hpow] at hCube2
    have h1 : π.extDefs.length * (10 * (baseV + 11 * (0 + π.extDefs.length) + 12) ^ 3) ≤
        Z * (10 * (3375 * Z ^ 3)) :=
      Nat.mul_le_mul (by rw [hkEq]; dsimp only [Z]; omega) (Nat.mul_le_mul_left 10 hCube2)
    have h2 : Z * (10 * (3375 * Z ^ 3)) = 33750 * Z ^ 4 := by ring
    have h45 : Z ^ 4 ≤ Z ^ 5 := Nat.pow_le_pow_right hZ1 (by decide)
    omega
  have hZ5 : Z ≤ Z ^ 5 := Nat.le_self_pow (by decide : 5 ≠ 0) Z
  have hBaseZ5 : baseV + 1 ≤ 12 * Z ^ 5 := by
    have : baseV + 1 ≤ 12 * Z := by dsimp only [Z]; omega
    omega
  have hszPi : π'.size = b2.size + baseV + 1 := pFin.2.1
  have hs1' : b1.size ≤ π.resProof.size * ((maxC + 1) * (48 * (GF.numV + 1) ^ 3 + 30)) := hs1
  have hs2' : b2.size ≤
      b1.size + π.extDefs.length * (10 * (baseV + 11 * (0 + π.extDefs.length) + 12) ^ 3) := hs2
  change π'.size ≤ 200000 * Z ^ 5
  omega

/-- Constructive `ER → Hajós` compiler (`erToHajos`). -/
def erToHajos {n : Nat} {cnf : CNF n} (π : ERProof cnf) :
    HajosDAGProof (satTo3ColorGraph cnf) :=
  (erToHajosWithBounds π).1

/-- Hajós's 1961 graph-theoretic calculus packaged as a `CNFProofSystem` via the canonical
Levin/Karp `3`-colorability reduction `satTo3ColorGraph`. -/
def hajosCNFSystem : CNFProofSystem where
  Proof cnf := HajosDAGProof (satTo3ColorGraph cnf)
  size π := π.size
  sound π := (satTo3ColorGraph_unsat_iff _).mpr (hajosDAGProof_sound π)

/-- Transitivity of `PSimulates` on `CNFProofSystem`. -/
theorem psimulates_trans {S T U : CNFProofSystem}
    (hST : PSimulates S T) (hTU : PSimulates T U) : PSimulates S U := by
  obtain ⟨c2, k2, h2⟩ := hST
  obtain ⟨c1, k1, h1⟩ := hTU
  let k := (k1 + 1) * k2
  refine ⟨c2 * (c1 + 2) ^ k2, k, fun {n cnf} π => ?_⟩
  obtain ⟨π_mid, hmid⟩ := h1 π
  obtain ⟨π_fin, hfin⟩ := h2 π_mid
  refine ⟨π_fin, ?_⟩
  let Z := U.size π + cnfSize cnf + n + 2
  have hZ1 : 1 ≤ Z := by dsimp only [Z]; omega
  have hk1 : Z ≤ Z ^ (k1 + 1) := Nat.le_self_pow (Nat.succ_ne_zero _) Z
  have hk1_le : Z ^ k1 ≤ Z ^ (k1 + 1) := Nat.pow_le_pow_right hZ1 (Nat.le_succ _)
  have hA : T.size π_mid + cnfSize cnf + n + 2 ≤ (c1 + 2) * Z ^ (k1 + 1) := by
    have hrest : cnfSize cnf + n + 2 ≤ Z := by dsimp only [Z]; omega
    calc T.size π_mid + cnfSize cnf + n + 2
        = T.size π_mid + (cnfSize cnf + n + 2) := by omega
      _ ≤ c1 * Z ^ k1 + Z := Nat.add_le_add hmid hrest
      _ ≤ c1 * Z ^ (k1 + 1) + Z ^ (k1 + 1) := Nat.add_le_add (Nat.mul_le_mul_left c1 hk1_le) hk1
      _ ≤ c1 * Z ^ (k1 + 1) + 2 * Z ^ (k1 + 1) :=
            Nat.add_le_add_left (Nat.le_mul_of_pos_left _ (by decide)) _
      _ = (c1 + 2) * Z ^ (k1 + 1) := by ring
  have hAk2 : (T.size π_mid + cnfSize cnf + n + 2) ^ k2 ≤ ((c1 + 2) * Z ^ (k1 + 1)) ^ k2 :=
    Nat.pow_le_pow_left hA k2
  have hmul_pow : ((c1 + 2) * Z ^ (k1 + 1)) ^ k2 = (c1 + 2) ^ k2 * Z ^ k := by
    rw [Nat.mul_pow, ← Nat.pow_mul]
  calc S.size π_fin
      ≤ c2 * (T.size π_mid + cnfSize cnf + n + 2) ^ k2 := hfin
    _ ≤ c2 * ((c1 + 2) ^ k2 * Z ^ k) := Nat.mul_le_mul_left c2 (hmul_pow ▸ hAk2)
    _ = (c2 * (c1 + 2) ^ k2) * Z ^ k := (Nat.mul_assoc _ _ _).symm

/-- **Pitassi–Urquhart (1995) Theorem (`hajos_p_simulates_er`):**
Hajós's calculus polynomially simulates Tseitin Extended Resolution (`≤ 200000 * Z^5`). -/
theorem hajos_p_simulates_er : PSimulates hajosCNFSystem erSystem :=
  ⟨200000, 5, fun π => ⟨erToHajos π, (erToHajosWithBounds π).2⟩⟩

/-- **Pitassi–Urquhart (1995) Theorem (`hajos_p_simulates_ef`):**
Hajós's calculus polynomially simulates Cook–Reckhow Extended Frege (`efSymbolSystem`). -/
theorem hajos_p_simulates_ef : PSimulates hajosCNFSystem efSymbolSystem :=
  psimulates_trans hajos_p_simulates_er er_p_simulates_ef

/-- **Pitassi–Urquhart (1995) Canonical Equivalence with `ER` (`hajos_p_equiv_er_canonical`):**
Hajós's calculus polynomially simulates `ER` under the Levin/Karp reduction `satTo3ColorGraph`,
and `ER` polynomially simulates Hajós's calculus under `threeColorCNF`. -/
theorem hajos_p_equiv_er_canonical :
    PSimulates hajosCNFSystem erSystem ∧
    (∀ {G : HajosGraph} (π : HajosDAGProof G),
      (hajosToER π).size ≤ 550 * (π.size + 1) ^ 3) :=
  ⟨hajos_p_simulates_er, fun π => er_p_simulates_hajos π⟩

/-- **Pitassi–Urquhart (1995) Canonical Equivalence with `EF` (`hajos_p_equiv_ef_canonical`):**
Hajós's calculus polynomially simulates Cook–Reckhow `EF` (`efSymbolSystem`) under
`satTo3ColorGraph`, and `EF` polynomially simulates Hajós's calculus under `threeColorCNF`. -/
theorem hajos_p_equiv_ef_canonical :
    PSimulates hajosCNFSystem efSymbolSystem ∧
    (∃ C d : Nat, ∀ {G : HajosGraph} (π : HajosDAGProof G),
      ∃ π' : EFProof (threeColorCNF G), π'.symbolSize ≤ C * (π.size + 1) ^ d) :=
  ⟨hajos_p_simulates_ef, ef_p_simulates_hajos⟩

end PNP.HajosEF
