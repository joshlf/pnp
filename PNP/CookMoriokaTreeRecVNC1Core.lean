/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.SecondOrderBoundedArithHierarchy
import PNP.SecondOrderBoundedArithCounting
import PNP.ModularBoundedArithSeparations
import PNP.BFVPNC1Completeness

/-!
# Cook–Morioka (2005): Balanced Binary Tree Recursion (`TreeRec`) and the Second-Order Theory `VNC¹`

This module formalizes Stephen Cook and Tsuyoshi Morioka's second-order bounded-arithmetic theory
`VNC¹ := V⁰ + TreeRec` (*Quantified Propositional Calculus and a Second-Order Theory for `NC¹`*,
*Archive for Mathematical Logic* 44(6):711–749, 2005; Cook–Nguyen, *Logical Foundations of Proof
Complexity*, Ch. IX) directly atop our published second-order bounded-arithmetic stack
(`PNP.SecondOrderBoundedArithCore`, `PNP.SecondOrderBoundedArithCalculi`,
`PNP.SecondOrderBoundedArithInclusions`, `PNP.SecondOrderBoundedArithCarrySave`,
`PNP.SecondOrderBoundedArithCounting`, and `PNP.SecondOrderBoundedArithHierarchy`):

1. **Complete Binary Trees & Choice-Free `TreeRec` / `MFV` Evaluation Certificates (`Section 1`):**
   - Models complete binary trees on `2a - 1` nodes (`1 ≤ i < 2a`), with internal nodes `1 ≤ i < a`
     having children `2i` and `2i + 1` and leaves `a ≤ i < 2a`.
   - Defines the local tree-evaluation certificate `IsTreeEvalTrace a leafVal gate Z` for arbitrary
     node gates `gate : Fin a → Bool → Bool → Bool` and proves **choice-free existence and
     uniqueness** (`treeEvalTrace_exists_unique` and word-level `treeEvalWord_exists_unique`), plus
     monotonicity of the monotone formula-value specialization (`MFV`, `evalTreeRecTrace_monotone`)
     and exact bit-for-bit agreement with `applyTreeOp` (`PNP.BFVPNC1Completeness`).
2. **Syntactic `Σ^B_0` `TreeRec` Formula & `V⁰`-Provable Uniqueness (`Section 2`):**
   - Defines `TreeRecSpec` and the pure `Σ^B_0` formula `treeRecForm spec Z`, proves exact
     agreement with `IsTreeEvalTrace` (`treeRecForm_matches_isTreeEvalTrace`) and standard-model
     satisfaction (`sat_treeRecForm_evalTreeRecSpec`), and constructs an explicit syntactic `V⁰`
     (`V0ExtProof`) proof of **witness uniqueness** (`v0_proves_treeRec_unique`) by downward
     `Σ^B_0`-induction over the tree nodes `1 ≤ i < 2a`.
3. **Cook–Morioka `VNC¹` Sequent Calculus (`VNC1TreeRecProof`) & Embedding into `VNC1Proof`
   (`Section 3`):**
   - Formalizes `VNC1TreeRecProof L Γ Δ` (`V⁰ + TreeRec`) with standard-model soundness
     (`vnc1TreeRecProof_sound`) and constructs the explicit syntactic embedding
     `vnc1TreeRec_to_vnc1 : VNC1TreeRecProof L Γ Δ → VNC1Proof L Γ Δ` by compiling every
     `TreeRecSpec` into a width-`1` `BFVSpec` (`treeRecToBFVSpec`) and deriving `treeRecForm`
     syntactically inside `VNC1Proof` (`vnc1_derives_treeRec`).
4. **Totality of `BFVP` / `MFV`, Integer Addition, Parity, Majority, & `AC⁰`/`NC¹` Closure
   (`Section 4`):**
   - Proves syntactic totality in `VNC1TreeRecProof` and `VNC1Proof` for monotone balanced formula
     evaluation (`MFV`), general balanced Boolean formula evaluation (`BFVP`, matching `applyTreeOp`
     of `PNP.BFVPNC1Completeness`), fixed-width binary integer addition (`binSumBV`), running parity,
     majority, `NUMONES`, and `PHP`, together with `AC⁰`/`NC¹` function composition closure
     (`ac0Witnessable_to_nc1Witnessable`, `nc1Witnessable_comp`) and `V⁰ ⊆ V⁰(2) ⊆ VTC⁰ ⊆ VNC¹`.

All definitions and proofs in this module are constructive and rely only on Lean's standard axioms.
-/

namespace PNP.CookMoriokaVNC1

open PNP.OracleCircuit (Word lookup)
open PNP.ParisWilkieAC0FregeIndependence hiding Word
open PNP.SecondOrderBoundedArith
open PNP.ModularBoundedArith
open PNP.AlogtimeAndBFVP
open PNP.BussFormulaPebbling (nat_log2_poly_le)

/-! ## Section 1: Complete Binary Trees & Choice-Free `TreeRec` / `MFV` Evaluation Certificates -/

/-- Exact local tree-evaluation certificate `IsTreeEvalTrace a leafVal gate Z` on a complete binary
tree of `2 * a - 1` nodes (`1 ≤ i < 2 * a`): leaves `a ≤ i < 2 * a` match `leafVal i`, and internal
nodes `1 ≤ i < a` satisfy `Z i = gate ⟨i, h⟩ (Z (2 * i)) (Z (2 * i + 1))`. -/
def IsTreeEvalTrace (a : Nat) (leafVal : Nat → Bool)
    (gate : Fin a → Bool → Bool → Bool) (Z : Nat → Bool) : Prop :=
  (∀ i : Nat, a ≤ i → i < 2 * a → Z i = leafVal i) ∧
  (∀ (i : Nat) (h : i < a), 1 ≤ i → Z i = gate ⟨i, h⟩ (Z (2 * i)) (Z (2 * i + 1)))

/-- Constructive fuel-bounded bottom-up evaluator for node `i` in a complete binary tree of `a`
leaves (`1 ≤ i < 2 * a`). -/
def evalTreeRecNode (a : Nat) (leafVal : Nat → Bool)
    (gate : Fin a → Bool → Bool → Bool) : Nat → Nat → Bool
  | 0, _ => false
  | fuel + 1, i =>
      if h : i < a then
        if 1 ≤ i then
          gate ⟨i, h⟩
            (evalTreeRecNode a leafVal gate fuel (2 * i))
            (evalTreeRecNode a leafVal gate fuel (2 * i + 1))
        else false
      else if i < 2 * a then
        leafVal i
      else false

/-- Fuel independence of `evalTreeRecNode`: once `2 * a - i ≤ fuel`, the evaluated Boolean value
does not depend on the remaining fuel budget. -/
theorem evalTreeRecNode_fuel_irrel (a : Nat) (leafVal : Nat → Bool)
    (gate : Fin a → Bool → Bool → Bool) :
    ∀ fuel₁ fuel₂ i : Nat, 2 * a - i ≤ fuel₁ → 2 * a - i ≤ fuel₂ → i < 2 * a →
      evalTreeRecNode a leafVal gate fuel₁ i = evalTreeRecNode a leafVal gate fuel₂ i := by
  intro fuel₁
  induction fuel₁ with
  | zero => intro _ i h1 _ hlt; omega
  | succ f₁ ih =>
      intro fuel₂ i h1 h2 hlt
      cases fuel₂ with
      | zero => omega
      | succ f₂ =>
          dsimp only [evalTreeRecNode]
          split_ifs with ha hpos
          · rw [ih f₂ (2 * i) (by omega) (by omega) (by omega),
                ih f₂ (2 * i + 1) (by omega) (by omega) (by omega)]
          · rfl
          · rfl

/-- Canonical trace function `evalTreeRecTrace a leafVal gate : Nat → Bool` evaluating every node
`1 ≤ i < 2 * a` and returning `false` outside `[1, 2 * a)`. -/
def evalTreeRecTrace (a : Nat) (leafVal : Nat → Bool)
    (gate : Fin a → Bool → Bool → Bool) (i : Nat) : Bool :=
  evalTreeRecNode a leafVal gate (2 * a - i) i

/-- `evalTreeRecTrace` returns `false` at index `0`. -/
@[simp] theorem evalTreeRecTrace_zero (a : Nat) (leafVal : Nat → Bool)
    (gate : Fin a → Bool → Bool → Bool) :
    evalTreeRecTrace a leafVal gate 0 = false := by
  dsimp only [evalTreeRecTrace]
  cases a with
  | zero => rfl
  | succ a' =>
      have hsub : 2 * (a' + 1) - 0 = (2 * a' + 1) + 1 := by omega
      rw [hsub]
      dsimp only [evalTreeRecNode]
      have hpos : (0 : Nat) < a' + 1 := Nat.succ_pos a'
      simp only [hpos, ↓reduceDIte, show ¬ (1 ≤ (0 : Nat)) by omega, ↓reduceIte]

/-- Choice-free existence: `evalTreeRecTrace a leafVal gate` satisfies `IsTreeEvalTrace`. -/
theorem treeEvalTrace_exists (a : Nat) (leafVal : Nat → Bool)
    (gate : Fin a → Bool → Bool → Bool) :
    IsTreeEvalTrace a leafVal gate (evalTreeRecTrace a leafVal gate) := by
  constructor
  · intro i hai hlt
    have hpos : 0 < 2 * a - i := by omega
    obtain ⟨f, hf⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
    dsimp only [evalTreeRecTrace]
    rw [hf]
    dsimp only [evalTreeRecNode]
    have hna : ¬ i < a := Nat.not_lt.mpr hai
    simp only [hna, ↓reduceDIte, hlt, ↓reduceIte]
  · intro i hi hpos
    have hfpos : 0 < 2 * a - i := by omega
    obtain ⟨f, hf⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hfpos)
    dsimp only [evalTreeRecTrace]
    rw [hf]
    dsimp only [evalTreeRecNode]
    simp only [hi, hpos, ↓reduceDIte, ↓reduceIte]
    rw [evalTreeRecNode_fuel_irrel a leafVal gate f (2 * a - 2 * i) (2 * i)
          (by omega) (Nat.le_refl _) (by omega),
        evalTreeRecNode_fuel_irrel a leafVal gate f (2 * a - (2 * i + 1)) (2 * i + 1)
          (by omega) (Nat.le_refl _) (by omega)]

/-- Choice-free uniqueness on tree nodes `1 ≤ i < 2 * a`: any two traces satisfying
`IsTreeEvalTrace a leafVal gate` agree at every node `1 ≤ i < 2 * a`. -/
theorem treeEvalTrace_unique (a : Nat) (leafVal : Nat → Bool)
    (gate : Fin a → Bool → Bool → Bool) {Z₁ Z₂ : Nat → Bool}
    (h₁ : IsTreeEvalTrace a leafVal gate Z₁) (h₂ : IsTreeEvalTrace a leafVal gate Z₂) :
    ∀ i : Nat, 1 ≤ i → i < 2 * a → Z₁ i = Z₂ i := by
  have haux : ∀ k i : Nat, 2 * a - i ≤ k → 1 ≤ i → i < 2 * a → Z₁ i = Z₂ i := by
    intro k
    induction k with
    | zero => intro i hk _ hlt; omega
    | succ k ih =>
        intro i hk hpos hlt
        by_cases ha : i < a
        · rw [h₁.2 i ha hpos, h₂.2 i ha hpos,
              ih (2 * i) (by omega) (by omega) (by omega),
              ih (2 * i + 1) (by omega) (by omega) (by omega)]
        · have hge : a ≤ i := Nat.le_of_not_lt ha
          rw [h₁.1 i hge hlt, h₂.1 i hge hlt]
  intro i hpos hlt
  exact haux (2 * a - i) i (Nat.le_refl _) hpos hlt

/-- **Choice-Free Existence & Uniqueness of Balanced Tree Evaluation Traces
(`treeEvalTrace_exists_unique`):** for every complete binary tree `(a, leafVal, gate)`, there is a
canonical trace `Z` satisfying `IsTreeEvalTrace a leafVal gate Z`, and every other trace `Z'`
satisfying `IsTreeEvalTrace a leafVal gate Z'` agrees with `Z` on every tree node `1 ≤ i < 2 * a`. -/
theorem treeEvalTrace_exists_unique (a : Nat) (leafVal : Nat → Bool)
    (gate : Fin a → Bool → Bool → Bool) :
    ∃ Z : Nat → Bool,
      IsTreeEvalTrace a leafVal gate Z ∧
      ∀ Z' : Nat → Bool, IsTreeEvalTrace a leafVal gate Z' →
        ∀ i : Nat, 1 ≤ i → i < 2 * a → Z' i = Z i :=
  ⟨evalTreeRecTrace a leafVal gate, treeEvalTrace_exists a leafVal gate,
   fun _ hZ' i hpos hlt =>
     treeEvalTrace_unique a leafVal gate hZ' (treeEvalTrace_exists a leafVal gate) i hpos hlt⟩

/-- Canonical `Word` of exact length `2 * a` encoding `evalTreeRecTrace a leafVal gate` (with bit
`0` set to `false` and bits `1 ≤ i < 2 * a` holding the node values). -/
def evalTreeRecWord (a : Nat) (leafVal : Nat → Bool)
    (gate : Fin a → Bool → Bool → Bool) : Word :=
  (List.range (2 * a)).map (evalTreeRecTrace a leafVal gate)

/-- Exact length of `evalTreeRecWord` is `2 * a`. -/
@[simp] theorem evalTreeRecWord_length (a : Nat) (leafVal : Nat → Bool)
    (gate : Fin a → Bool → Bool → Bool) :
    (evalTreeRecWord a leafVal gate).length = 2 * a := by
  simp [evalTreeRecWord]

/-- Bit lookup in `evalTreeRecWord` agrees with `evalTreeRecTrace` for all `i < 2 * a`. -/
theorem evalTreeRecWord_lookup (a : Nat) (leafVal : Nat → Bool)
    (gate : Fin a → Bool → Bool → Bool) {i : Nat} (hi : i < 2 * a) :
    lookup (evalTreeRecWord a leafVal gate) i = evalTreeRecTrace a leafVal gate i := by
  dsimp only [evalTreeRecWord, lookup]
  rw [List.getElem?_map, List.getElem?_range hi, Option.map_some, Option.getD_some]

/-- Word-level choice-free existence and uniqueness for complete binary tree evaluation traces:
there is a unique `Word` of length `2 * a` with `lookup Z 0 = false` satisfying
`IsTreeEvalTrace a leafVal gate (lookup Z)`. -/
theorem treeEvalWord_exists_unique (a : Nat) (leafVal : Nat → Bool)
    (gate : Fin a → Bool → Bool → Bool) :
    ∃! Z : Word,
      Z.length = 2 * a ∧ lookup Z 0 = false ∧ IsTreeEvalTrace a leafVal gate (lookup Z) := by
  refine ⟨evalTreeRecWord a leafVal gate, ⟨evalTreeRecWord_length a leafVal gate, ?_, ?_⟩, ?_⟩
  · cases a with
    | zero => rfl
    | succ a' =>
        rw [evalTreeRecWord_lookup (a' + 1) leafVal gate (by omega), evalTreeRecTrace_zero]
  · have hex := treeEvalTrace_exists a leafVal gate
    refine ⟨fun i hai hlt => ?_, fun i hi hpos => ?_⟩
    · rw [evalTreeRecWord_lookup a leafVal gate hlt, hex.1 i hai hlt]
    · rw [evalTreeRecWord_lookup a leafVal gate (by omega),
          evalTreeRecWord_lookup a leafVal gate (by omega),
          evalTreeRecWord_lookup a leafVal gate (by omega),
          hex.2 i hi hpos]
  · intro Z' ⟨hlen, hz0, htr⟩
    apply List.ext_getElem (by rw [hlen, evalTreeRecWord_length])
    intro i hi1 hi2
    have hi : i < 2 * a := by rwa [hlen] at hi1
    let w := evalTreeRecWord a leafVal gate
    have hlk : lookup Z' i = Z'[i]'hi1 := by
      dsimp only [lookup]; rw [List.getElem?_eq_getElem hi1, Option.getD_some]
    have hlk2 : lookup w i = w[i]'hi2 := by
      dsimp only [lookup]; rw [List.getElem?_eq_getElem hi2, Option.getD_some]
    change Z'[i]'hi1 = w[i]'hi2
    rw [← hlk, ← hlk2]
    dsimp only [w]
    rw [evalTreeRecWord_lookup a leafVal gate hi]
    cases i with
    | zero => rw [hz0, evalTreeRecTrace_zero]
    | succ i' =>
        exact treeEvalTrace_unique a leafVal gate htr (treeEvalTrace_exists a leafVal gate)
          (i' + 1) (Nat.succ_pos _) hi

/-- Monotonicity predicate for a binary Boolean gate (`a₁ ≤ a₂ → b₁ ≤ b₂ → g a₁ b₁ ≤ g a₂ b₂`). -/
def IsMonotoneGate (g : Bool → Bool → Bool) : Prop :=
  ∀ a₁ a₂ b₁ b₂ : Bool, (a₁ = true → a₂ = true) → (b₁ = true → b₂ = true) →
    g a₁ b₁ = true → g a₂ b₂ = true

/-- Monotone Formula Value (`MFV`) gate selector: `false ↦ AND`, `true ↦ OR`. -/
def mfvGate (isOr : Bool) (l r : Bool) : Bool :=
  if isOr then l || r else l && r

/-- Every `mfvGate` (`AND` or `OR`) is monotone. -/
theorem mfvGate_monotone (isOr : Bool) : IsMonotoneGate (mfvGate isOr) := by
  intro a₁ a₂ b₁ b₂ ha hb h
  cases isOr <;> cases a₁ <;> cases a₂ <;> cases b₁ <;> cases b₂ <;> simp [mfvGate] at ha hb h ⊢

/-- Monotonicity of balanced binary tree evaluation when every internal gate is monotone:
raising leaf values pointwise can only raise every node value `1 ≤ i < 2 * a`. -/
theorem evalTreeRecTrace_monotone (a : Nat) (leaf₁ leaf₂ : Nat → Bool)
    (gate : Fin a → Bool → Bool → Bool)
    (hmono : ∀ j : Fin a, IsMonotoneGate (gate j))
    (hle : ∀ i : Nat, a ≤ i → i < 2 * a → leaf₁ i = true → leaf₂ i = true) :
    ∀ i : Nat, 1 ≤ i → i < 2 * a →
      evalTreeRecTrace a leaf₁ gate i = true → evalTreeRecTrace a leaf₂ gate i = true := by
  have h1 := treeEvalTrace_exists a leaf₁ gate
  have h2 := treeEvalTrace_exists a leaf₂ gate
  have haux : ∀ k i : Nat, 2 * a - i ≤ k → 1 ≤ i → i < 2 * a →
      evalTreeRecTrace a leaf₁ gate i = true → evalTreeRecTrace a leaf₂ gate i = true := by
    intro k
    induction k with
    | zero => intro i hk _ hlt; omega
    | succ k ih =>
        intro i hk hpos hlt hv
        by_cases ha : i < a
        · rw [h1.2 i ha hpos] at hv
          rw [h2.2 i ha hpos]
          exact hmono ⟨i, ha⟩ _ _ _ _
            (ih (2 * i) (by omega) (by omega) (by omega))
            (ih (2 * i + 1) (by omega) (by omega) (by omega)) hv
        · have hge : a ≤ i := Nat.le_of_not_lt ha
          rw [h1.1 i hge hlt] at hv
          rw [h2.1 i hge hlt]
          exact hle i hge hlt hv
  intro i hpos hlt
  exact haux (2 * a - i) i (Nat.le_refl _) hpos hlt

/-- Exact bit-for-bit agreement between `applyTreeOp` (`PNP.BFVPNC1Completeness`, 2-bit opcode
`00 ↦ AND`, `01 ↦ OR`, `10 ↦ NOT l`, `11 ↦ ID l`) and the 3-bit opcode evaluator `bfvGateEval`
with `(g0, g1, g2) = (!o0 && o1, o0, o0 && o1)` and unused taps set to `false`. -/
theorem applyTreeOp_eq_bfvGateEval (o0 o1 l r : Bool) :
    applyTreeOp o0 o1 l r =
      bfvGateEval (!o0 && o1) o0 (o0 && o1) l r false false false false false := by
  cases o0 <;> cases o1 <;> cases l <;> cases r <;> rfl

/-- Exact agreement between `mfvGate` (`AND`/`OR`) and `bfvGateEval` with opcode `(isOr, false, false)`. -/
theorem mfvGate_eq_bfvGateEval (isOr l r : Bool) :
    mfvGate isOr l r = bfvGateEval isOr false false l r false false false false false := by
  cases isOr <;> cases l <;> cases r <;> rfl

/-! ## Section 2: Syntactic `Σ^B_0` `TreeRec` Specification, Semantics, & `V⁰`-Provable Uniqueness -/

/-- Syntactic `Σ^B_0` specification of a Cook–Morioka (2005) balanced binary tree recursion
instance (`TreeRec`): leaf-count term `aTerm`, node variable `iVar` fresh for `aTerm`, leaf
predicate `leaf`, and 3-bit internal gate opcode formulas `(g0, g1, g2)` supporting `{AND, OR,
NOT_L, XOR, ID_L, FALSE}` via `bfvGateForm`. -/
structure TreeRecSpec where
  -- Numeric variable indexing tree nodes `1 ≤ i < 2 * a`.
  iVar : Nat
  -- Leaf-count term `a`.
  aTerm : NumTerm
  -- Freshness of `iVar` relative to `aTerm`.
  aTerm_fresh : aTerm.maxVar < iVar
  -- `Σ^B_0` leaf predicate specifying `Z[i]` for leaves `a ≤ i < 2 * a`.
  leaf : SigmaB0Form
  -- `Σ^B_0` opcode bit `0` at node `iVar`.
  g0 : SigmaB0Form
  -- `Σ^B_0` opcode bit `1` at node `iVar`.
  g1 : SigmaB0Form
  -- `Σ^B_0` opcode bit `2` at node `iVar`.
  g2 : SigmaB0Form

/-- Checks whether string variable `Z` occurs anywhere in a `TreeRecSpec`. -/
def TreeRecSpec.hasStrVar (spec : TreeRecSpec) (Z : Nat) : Bool :=
  spec.aTerm.hasStrVar Z || spec.leaf.hasStrVar Z ||
  spec.g0.hasStrVar Z || spec.g1.hasStrVar Z || spec.g2.hasStrVar Z

/-- Upper bound on all numeric variables occurring anywhere in a `TreeRecSpec`. -/
def TreeRecSpec.maxNumVar (spec : TreeRecSpec) : Nat :=
  max (max spec.iVar spec.aTerm.maxVar)
    (max (max spec.leaf.maxVar spec.g0.maxVar) (max spec.g1.maxVar spec.g2.maxVar))

/-- Upper bound on all string variables occurring anywhere in a `TreeRecSpec`. -/
def TreeRecSpec.maxStrVar (spec : TreeRecSpec) : Nat :=
  max (max (numTermMaxStrVar spec.aTerm) (sigmaB0MaxStrVar spec.leaf))
    (max (sigmaB0MaxStrVar spec.g0) (max (sigmaB0MaxStrVar spec.g1) (sigmaB0MaxStrVar spec.g2)))

/-- Total evaluation-trace length term `2 * aTerm` (`aTerm + aTerm`) of a `TreeRecSpec`. -/
def TreeRecSpec.lenTerm (spec : TreeRecSpec) : NumTerm :=
  .add spec.aTerm spec.aTerm

/-- Any string variable strictly above `spec.maxStrVar` does not occur in `spec`. -/
theorem TreeRecSpec.hasStrVar_of_gt (spec : TreeRecSpec) {Z : Nat} (hZ : spec.maxStrVar < Z) :
    spec.hasStrVar Z = false := by
  dsimp only [TreeRecSpec.maxStrVar] at hZ
  simp only [Nat.max_lt] at hZ
  dsimp only [TreeRecSpec.hasStrVar]
  simp only [Bool.or_eq_false_iff]
  exact ⟨⟨⟨⟨numTerm_hasStrVar_of_gt spec.aTerm hZ.1.1,
    sigmaB0_hasStrVar_of_gt spec.leaf hZ.1.2⟩,
    sigmaB0_hasStrVar_of_gt spec.g0 hZ.2.1⟩,
    sigmaB0_hasStrVar_of_gt spec.g1 hZ.2.2.1⟩,
    sigmaB0_hasStrVar_of_gt spec.g2 hZ.2.2.2⟩

/-- Pure `Σ^B_0` internal-node gate formula combining children `Z[2 * i]` and `Z[2 * i + 1]`. -/
def treeRecNodeForm (spec : TreeRecSpec) (Z : Nat) : SigmaB0Form :=
  let twoI := NumTerm.add (.var spec.iVar) (.var spec.iVar)
  bfvGateForm spec.g0 spec.g1 spec.g2
    (.mem twoI Z) (.mem (.add twoI .one) Z)
    (.const false) (.const false) (.const false) (.const false) (.const false)

/-- Pure `Σ^B_0` Cook–Morioka `TreeRec` local evaluation certificate `treeRecForm spec Z`:
for every `i < 2 * a`, leaves `a ≤ i` satisfy `Z[i] ↔ leaf(i)` and internal nodes `0 < i < a`
satisfy `Z[i] ↔ treeRecNodeForm spec Z`. -/
def treeRecForm (spec : TreeRecSpec) (Z : Nat) : SigmaB0Form :=
  let twoA := spec.lenTerm
  .bAll spec.iVar twoA
    (.and
      (.imp (.le spec.aTerm (.var spec.iVar)) (.iff (.mem (.var spec.iVar) Z) spec.leaf))
      (.imp (.and (.lt .zero (.var spec.iVar)) (.lt (.var spec.iVar) spec.aTerm))
        (.iff (.mem (.var spec.iVar) Z) (treeRecNodeForm spec Z))))

/-- Semantic leaf function induced by a `TreeRecSpec` under `(ρ, σ)`. -/
def TreeRecSpec.leafVal (spec : TreeRecSpec) (ρ : Nat → Nat) (σ : Nat → Word) (i : Nat) : Bool :=
  satSigmaB0 (updateEnv ρ spec.iVar i) σ spec.leaf

/-- Semantic internal-node gate function induced by a `TreeRecSpec` under `(ρ, σ)`. -/
def TreeRecSpec.gateFn (spec : TreeRecSpec) (ρ : Nat → Nat) (σ : Nat → Word)
    (i : Fin (spec.aTerm.eval ρ σ)) (l r : Bool) : Bool :=
  let ρ' := updateEnv ρ spec.iVar i.val
  bfvGateEval (satSigmaB0 ρ' σ spec.g0) (satSigmaB0 ρ' σ spec.g1) (satSigmaB0 ρ' σ spec.g2)
    l r false false false false false

/-- Constructive standard-model witness `Word` of length `2 * a` for `treeRecForm spec Z`. -/
def evalTreeRecSpec (spec : TreeRecSpec) (ρ : Nat → Nat) (σ : Nat → Word) : Word :=
  evalTreeRecWord (spec.aTerm.eval ρ σ) (spec.leafVal ρ σ) (spec.gateFn ρ σ)

/-- Exact length of `evalTreeRecSpec spec ρ σ` equals `spec.lenTerm.eval ρ σ`. -/
@[simp] theorem evalTreeRecSpec_length (spec : TreeRecSpec) (ρ : Nat → Nat) (σ : Nat → Word) :
    (evalTreeRecSpec spec ρ σ).length = spec.lenTerm.eval ρ σ := by
  dsimp only [evalTreeRecSpec]
  rw [evalTreeRecWord_length]
  dsimp only [TreeRecSpec.lenTerm, NumTerm.eval, NumTerm.evalLen]
  omega

private theorem numTerm_eval_upd_unused (Z : Nat) (w : Word) (ρ : Nat → Nat) (σ : Nat → Word) :
    ∀ t : NumTerm, t.hasStrVar Z = false → t.eval ρ (updateEnv σ Z w) = t.eval ρ σ
  | .zero, _ | .one, _ | .var _, _ => rfl
  | .len U, h => by
      simp only [NumTerm.hasStrVar, decide_eq_false_iff_not] at h
      simp only [NumTerm.eval, NumTerm.evalLen, updateEnv_ne _ _ h]
  | .add t₁ t₂, h => by
      simp only [NumTerm.hasStrVar, Bool.or_eq_false_iff] at h
      change t₁.eval ρ (updateEnv σ Z w) + t₂.eval ρ (updateEnv σ Z w) =
        t₁.eval ρ σ + t₂.eval ρ σ
      rw [numTerm_eval_upd_unused Z w ρ σ t₁ h.1, numTerm_eval_upd_unused Z w ρ σ t₂ h.2]
  | .mul t₁ t₂, h => by
      simp only [NumTerm.hasStrVar, Bool.or_eq_false_iff] at h
      change t₁.eval ρ (updateEnv σ Z w) * t₂.eval ρ (updateEnv σ Z w) =
        t₁.eval ρ σ * t₂.eval ρ σ
      rw [numTerm_eval_upd_unused Z w ρ σ t₁ h.1, numTerm_eval_upd_unused Z w ρ σ t₂ h.2]

private theorem satSigmaB0_upd_unused (Z : Nat) (w : Word) (σ : Nat → Word) :
    ∀ (φ : SigmaB0Form) (ρ : Nat → Nat), φ.hasStrVar Z = false →
      satSigmaB0 ρ (updateEnv σ Z w) φ = satSigmaB0 ρ σ φ
  | .const _, _, _ => rfl
  | .eq t₁ t₂, ρ, h => by
      simp only [SigmaB0Form.hasStrVar, Bool.or_eq_false_iff] at h
      dsimp only [satSigmaB0]
      rw [numTerm_eval_upd_unused Z w ρ σ t₁ h.1, numTerm_eval_upd_unused Z w ρ σ t₂ h.2]
  | .le t₁ t₂, ρ, h => by
      simp only [SigmaB0Form.hasStrVar, Bool.or_eq_false_iff] at h
      dsimp only [satSigmaB0]
      rw [numTerm_eval_upd_unused Z w ρ σ t₁ h.1, numTerm_eval_upd_unused Z w ρ σ t₂ h.2]
  | .lt t₁ t₂, ρ, h => by
      simp only [SigmaB0Form.hasStrVar, Bool.or_eq_false_iff] at h
      dsimp only [satSigmaB0]
      rw [numTerm_eval_upd_unused Z w ρ σ t₁ h.1, numTerm_eval_upd_unused Z w ρ σ t₂ h.2]
  | .mem t U, ρ, h => by
      simp only [SigmaB0Form.hasStrVar, Bool.or_eq_false_iff, decide_eq_false_iff_not] at h
      dsimp only [satSigmaB0]
      rw [numTerm_eval_upd_unused Z w ρ σ t h.1, updateEnv_ne _ _ h.2]
  | .neg φ, ρ, h => congrArg (!·) (satSigmaB0_upd_unused Z w σ φ ρ h)
  | .and φ ψ, ρ, h => by
      simp only [SigmaB0Form.hasStrVar, Bool.or_eq_false_iff] at h
      dsimp only [satSigmaB0]
      rw [satSigmaB0_upd_unused Z w σ φ ρ h.1, satSigmaB0_upd_unused Z w σ ψ ρ h.2]
  | .or φ ψ, ρ, h => by
      simp only [SigmaB0Form.hasStrVar, Bool.or_eq_false_iff] at h
      dsimp only [satSigmaB0]
      rw [satSigmaB0_upd_unused Z w σ φ ρ h.1, satSigmaB0_upd_unused Z w σ ψ ρ h.2]
  | .bAll x b φ, ρ, h => by
      simp only [SigmaB0Form.hasStrVar, Bool.or_eq_false_iff] at h
      dsimp only [satSigmaB0]
      rw [numTerm_eval_upd_unused Z w ρ σ b h.1]
      congr 1; funext v
      exact satSigmaB0_upd_unused Z w σ φ (updateEnv ρ x v) h.2
  | .bEx x b φ, ρ, h => by
      simp only [SigmaB0Form.hasStrVar, Bool.or_eq_false_iff] at h
      dsimp only [satSigmaB0]
      rw [numTerm_eval_upd_unused Z w ρ σ b h.1]
      congr 1; funext v
      exact satSigmaB0_upd_unused Z w σ φ (updateEnv ρ x v) h.2

private theorem treeRecSpec_parts (spec : TreeRecSpec) (Z : Nat) (hZ : spec.hasStrVar Z = false) :
    spec.aTerm.hasStrVar Z = false ∧ spec.leaf.hasStrVar Z = false ∧
    spec.g0.hasStrVar Z = false ∧ spec.g1.hasStrVar Z = false ∧ spec.g2.hasStrVar Z = false := by
  dsimp only [TreeRecSpec.hasStrVar] at hZ
  simp only [Bool.or_eq_false_iff] at hZ
  exact ⟨hZ.1.1.1.1, hZ.1.1.1.2, hZ.1.1.2, hZ.1.2, hZ.2⟩

private theorem cm_numTerm_evalLen_congr (ρ₁ ρ₂ L : Nat → Nat) :
    ∀ t : NumTerm, (∀ y ≤ t.maxVar, ρ₁ y = ρ₂ y) → t.evalLen ρ₁ L = t.evalLen ρ₂ L
  | .zero, _ | .one, _ | .len _, _ => rfl
  | .var x, h => h x (Nat.le_refl x)
  | .add a b, h => congrArg₂ (· + ·)
      (cm_numTerm_evalLen_congr ρ₁ ρ₂ L a fun y hy => h y (Nat.le_trans hy (Nat.le_max_left _ _)))
      (cm_numTerm_evalLen_congr ρ₁ ρ₂ L b fun y hy => h y (Nat.le_trans hy (Nat.le_max_right _ _)))
  | .mul a b, h => congrArg₂ (· * ·)
      (cm_numTerm_evalLen_congr ρ₁ ρ₂ L a fun y hy => h y (Nat.le_trans hy (Nat.le_max_left _ _)))
      (cm_numTerm_evalLen_congr ρ₁ ρ₂ L b fun y hy => h y (Nat.le_trans hy (Nat.le_max_right _ _)))

/-- Exact equivalence between the syntactic `Σ^B_0` certificate `satSigmaB0 ρ (updateEnv σ Z w)
(treeRecForm spec Z) = true` and the semantic certificate
`IsTreeEvalTrace (spec.aTerm.eval ρ σ) (spec.leafVal ρ σ) (spec.gateFn ρ σ) (lookup w)`. -/
theorem treeRecForm_matches_isTreeEvalTrace (spec : TreeRecSpec) (Z : Nat)
    (hZ : spec.hasStrVar Z = false) (ρ : Nat → Nat) (σ : Nat → Word) (w : Word) :
    satSigmaB0 ρ (updateEnv σ Z w) (treeRecForm spec Z) = true ↔
      IsTreeEvalTrace (spec.aTerm.eval ρ σ) (spec.leafVal ρ σ) (spec.gateFn ρ σ) (lookup w) := by
  obtain ⟨haZ, hlZ, hg0Z, hg1Z, hg2Z⟩ := treeRecSpec_parts spec Z hZ
  let a := spec.aTerm.eval ρ σ
  let σ' := updateEnv σ Z w
  have ha_upd : ∀ i, spec.aTerm.eval (updateEnv ρ spec.iVar i) σ' = a := fun i => by
    change spec.aTerm.eval (updateEnv ρ spec.iVar i) (updateEnv σ Z w) = spec.aTerm.eval ρ σ
    rw [numTerm_eval_upd_unused Z w (updateEnv ρ spec.iVar i) σ spec.aTerm haZ]
    exact cm_numTerm_evalLen_congr (updateEnv ρ spec.iVar i) ρ _ spec.aTerm
      fun y hy => updateEnv_ne _ _ (by have := spec.aTerm_fresh; omega)
  have htwoA : spec.lenTerm.eval ρ σ' = 2 * a := by
    change spec.aTerm.eval ρ (updateEnv σ Z w) + spec.aTerm.eval ρ (updateEnv σ Z w) =
      2 * spec.aTerm.eval ρ σ
    rw [numTerm_eval_upd_unused Z w ρ σ spec.aTerm haZ]; omega
  have hvar_i : ∀ i, (NumTerm.var spec.iVar).eval (updateEnv ρ spec.iVar i) σ' = i :=
    fun _ => updateEnv_same _ _ _
  have hnode_eval : ∀ (i : Nat) (hi : i < a),
      satSigmaB0 (updateEnv ρ spec.iVar i) σ' (treeRecNodeForm spec Z) =
        spec.gateFn ρ σ ⟨i, hi⟩ (lookup w (2 * i)) (lookup w (2 * i + 1)) := fun i hi => by
    dsimp only [treeRecNodeForm, TreeRecSpec.gateFn]
    rw [satSigmaB0_bfvGateForm]
    simp only [satSigmaB0, NumTerm.eval, NumTerm.evalLen, updateEnv_same, σ']
    rw [satSigmaB0_upd_unused Z w σ spec.g0 _ hg0Z,
        satSigmaB0_upd_unused Z w σ spec.g1 _ hg1Z,
        satSigmaB0_upd_unused Z w σ spec.g2 _ hg2Z,
        show i + i = 2 * i by omega]
  change (List.range (spec.lenTerm.eval ρ σ')).all (fun i =>
    let ρi := updateEnv ρ spec.iVar i
    satSigmaB0 ρi σ'
      (.and
        (.imp (.le spec.aTerm (.var spec.iVar)) (.iff (.mem (.var spec.iVar) Z) spec.leaf))
        (.imp (.and (.lt .zero (.var spec.iVar)) (.lt (.var spec.iVar) spec.aTerm))
          (.iff (.mem (.var spec.iVar) Z) (treeRecNodeForm spec Z))))) = true ↔ _
  rw [htwoA, List.all_eq_true]
  constructor
  · intro hall
    refine ⟨fun i hai hlt => ?_, fun i hi hpos => ?_⟩
    · have hi_m := hall i (List.mem_range.mpr hlt)
      simp only [satSigmaB0, satSigmaB0_imp, satSigmaB0_iff, Bool.and_eq_true,
        hvar_i i, ha_upd i, σ', updateEnv_same] at hi_m
      have h1_raw := hi_m.1
      rw [decide_eq_true hai] at h1_raw
      have h1 := beq_iff_eq.mp h1_raw
      exact h1.trans (satSigmaB0_upd_unused Z w σ spec.leaf _ hlZ)
    · have hi_m := hall i (List.mem_range.mpr (by omega))
      simp only [satSigmaB0, satSigmaB0_imp, satSigmaB0_iff, Bool.and_eq_true,
        hvar_i i, ha_upd i] at hi_m
      have h2 := hi_m.2
      simp only [show NumTerm.eval (updateEnv ρ spec.iVar i) σ' .zero = 0 from rfl,
        hnode_eval i hi] at h2
      rw [decide_eq_true (show 0 < i by omega), decide_eq_true hi] at h2
      have h2' : lookup w i == spec.gateFn ρ σ ⟨i, hi⟩ (lookup w (2 * i)) (lookup w (2 * i + 1)) := by
        simpa only [σ', updateEnv_same, Bool.and_self, Bool.not_true, Bool.false_or] using h2
      exact beq_iff_eq.mp h2'
  · intro ⟨hleaf, hnode⟩ i hi
    have hlt : i < 2 * a := List.mem_range.mp hi
    simp only [satSigmaB0, satSigmaB0_imp, satSigmaB0_iff, Bool.and_eq_true,
      hvar_i i, ha_upd i, show NumTerm.eval (updateEnv ρ spec.iVar i) σ' .zero = 0 from rfl]
    constructor
    · by_cases hai : a ≤ i
      · rw [decide_eq_true hai]
        simp only [Bool.not_true, Bool.false_or, σ', updateEnv_same,
          satSigmaB0_upd_unused Z w σ spec.leaf _ hlZ]
        exact beq_iff_eq.mpr (hleaf i hai hlt)
      · rw [decide_eq_false hai]; rfl
    · by_cases hc : 0 < i ∧ i < a
      · have hpos : 0 < i := hc.1
        have ha : i < a := hc.2
        rw [decide_eq_true hpos, decide_eq_true ha]
        simp only [Bool.and_self, Bool.not_true, Bool.false_or, hnode_eval i ha]
        simpa only [σ', updateEnv_same] using beq_iff_eq.mpr (hnode i ha hpos)
      · have hcf : (decide (0 < i) && decide (i < a)) = false := by
          by_cases h1 : 0 < i
          · simp [decide_eq_true h1, decide_eq_false (fun h => hc ⟨h1, h⟩)]
          · simp [decide_eq_false h1]
        rw [hcf]; rfl

/-- Standard-model soundness of `evalTreeRecSpec`: whenever `spec.hasStrVar Z = false`,
`evalTreeRecSpec spec ρ σ` satisfies `treeRecForm spec Z`. -/
theorem sat_treeRecForm_evalTreeRecSpec (spec : TreeRecSpec) (Z : Nat)
    (hZ : spec.hasStrVar Z = false) (ρ : Nat → Nat) (σ : Nat → Word) :
    satSigmaB0 ρ (updateEnv σ Z (evalTreeRecSpec spec ρ σ)) (treeRecForm spec Z) = true := by
  rw [treeRecForm_matches_isTreeEvalTrace spec Z hZ]
  have hex := treeEvalTrace_exists (spec.aTerm.eval ρ σ) (spec.leafVal ρ σ) (spec.gateFn ρ σ)
  refine ⟨fun i hai hlt => ?_, fun i hi hpos => ?_⟩
  · rw [evalTreeRecSpec, evalTreeRecWord_lookup _ _ _ hlt, hex.1 i hai hlt]
  · rw [evalTreeRecSpec, evalTreeRecWord_lookup _ _ _ (by omega),
        evalTreeRecWord_lookup _ _ _ (by omega),
        evalTreeRecWord_lookup _ _ _ (by omega),
        hex.2 i hi hpos]

private theorem treeRecNodeForm_hasStrVar (spec : TreeRecSpec) (W Z : Nat)
    (hZ : spec.hasStrVar Z = false) (hne : W ≠ Z) :
    (treeRecNodeForm spec W).hasStrVar Z = false := by
  obtain ⟨_, _, hg0, hg1, hg2⟩ := treeRecSpec_parts spec Z hZ
  refine bfvGateForm_hasStrVar Z _ _ _ _ _ _ _ _ _ _ ⟨hg0, hg1, hg2, ?_, ?_, rfl, rfl, rfl, rfl, rfl⟩
  · simp [SigmaB0Form.hasStrVar, NumTerm.hasStrVar, hne]
  · simp [SigmaB0Form.hasStrVar, NumTerm.hasStrVar, hne]

/-- String-variable freshness preservation for `treeRecForm`. -/
theorem treeRecForm_hasStrVar (spec : TreeRecSpec) (W Z : Nat)
    (hZ : spec.hasStrVar Z = false) (hne : W ≠ Z) :
    (treeRecForm spec W).hasStrVar Z = false := by
  obtain ⟨ha, hl, _, _, _⟩ := treeRecSpec_parts spec Z hZ
  have hnd := treeRecNodeForm_hasStrVar spec W Z hZ hne
  dsimp only [treeRecForm, TreeRecSpec.lenTerm, SigmaB0Form.iff, SigmaB0Form.imp,
    SigmaB0Form.hasStrVar, NumTerm.hasStrVar]
  simp [ha, hl, hnd, hne]

private theorem sigmaB0RenameStr_propSchema_cm (Y Z : Nat) (env : Nat → SigmaB0Form) :
    ∀ p : PropSchema, sigmaB0RenameStr Y Z (p.toSigmaB0 env) =
      p.toSigmaB0 (fun i => sigmaB0RenameStr Y Z (env i))
  | .const _ => rfl
  | .atom _ => rfl
  | .neg a => congrArg SigmaB0Form.neg (sigmaB0RenameStr_propSchema_cm Y Z env a)
  | .and a b =>
      congrArg₂ SigmaB0Form.and
        (sigmaB0RenameStr_propSchema_cm Y Z env a) (sigmaB0RenameStr_propSchema_cm Y Z env b)
  | .or a b =>
      congrArg₂ SigmaB0Form.or
        (sigmaB0RenameStr_propSchema_cm Y Z env a) (sigmaB0RenameStr_propSchema_cm Y Z env b)
  | .imp a b =>
      congrArg₂ (fun x y => SigmaB0Form.or (.neg x) y)
        (sigmaB0RenameStr_propSchema_cm Y Z env a) (sigmaB0RenameStr_propSchema_cm Y Z env b)
  | .iff a b => by
      dsimp only [PropSchema.toSigmaB0, SigmaB0Form.iff, SigmaB0Form.imp, sigmaB0RenameStr]
      rw [sigmaB0RenameStr_propSchema_cm Y Z env a, sigmaB0RenameStr_propSchema_cm Y Z env b]
  | .xorS a b => by
      dsimp only [PropSchema.toSigmaB0, SigmaB0Form.xorForm, sigmaB0RenameStr]
      rw [sigmaB0RenameStr_propSchema_cm Y Z env a, sigmaB0RenameStr_propSchema_cm Y Z env b]
  | .majS a b c => by
      dsimp only [PropSchema.toSigmaB0, majForm, SigmaB0Form.xorForm, sigmaB0RenameStr]
      rw [sigmaB0RenameStr_propSchema_cm Y Z env a, sigmaB0RenameStr_propSchema_cm Y Z env b,
        sigmaB0RenameStr_propSchema_cm Y Z env c]

/-- String-variable renaming of `treeRecForm spec Y` to `Z` yields `treeRecForm spec Z` whenever
`spec.hasStrVar Y = false`. -/
theorem sigmaB0RenameStr_treeRecForm (spec : TreeRecSpec) (Y Z : Nat)
    (hY : spec.hasStrVar Y = false) :
    sigmaB0RenameStr Y Z (treeRecForm spec Y) = treeRecForm spec Z := by
  obtain ⟨ha, hl, hg0, hg1, hg2⟩ := treeRecSpec_parts spec Y hY
  have hnode : sigmaB0RenameStr Y Z (treeRecNodeForm spec Y) = treeRecNodeForm spec Z := by
    dsimp only [treeRecNodeForm, bfvGateForm]
    rw [sigmaB0RenameStr_propSchema_cm]
    congr 1; funext k
    match k with
    | 0 => exact sigmaB0RenameStr_unused Y Z spec.g0 hg0
    | 1 => exact sigmaB0RenameStr_unused Y Z spec.g1 hg1
    | 2 => exact sigmaB0RenameStr_unused Y Z spec.g2 hg2
    | 3 => simp [v0EnvOf, sigmaB0RenameStr, numTermRenameStr]
    | 4 => simp [v0EnvOf, sigmaB0RenameStr, numTermRenameStr]
    | 5 => rfl | 6 => rfl | 7 => rfl | 8 => rfl | 9 => rfl
    | _ + 10 => rfl
  dsimp only [treeRecForm, TreeRecSpec.lenTerm, SigmaB0Form.iff, SigmaB0Form.imp,
    sigmaB0RenameStr, numTermRenameStr]
  rw [numTermRenameStr_unused Y Z spec.aTerm ha, sigmaB0RenameStr_unused Y Z spec.leaf hl, hnode]
  simp

/-! ### `V⁰`-Provable Uniqueness of `TreeRec` Witnesses (`v0_proves_treeRec_unique`) -/

private theorem cmMemNil {P : SigmaB0Form → Prop} : ∀ φ ∈ ([] : List SigmaB0Form), P φ :=
  fun _ h => nomatch h
private theorem cmMemCons {a : SigmaB0Form} {l : List SigmaB0Form} {P : SigmaB0Form → Prop}
    (ha : P a) (hl : ∀ φ ∈ l, P φ) : ∀ φ ∈ a :: l, P φ :=
  fun _ h => match h with | .head _ => ha | .tail _ h' => hl _ h'
private theorem cmInHead {a : SigmaB0Form} {l : List SigmaB0Form} : a ∈ a :: l := .head l
private theorem cmInTail {x b : SigmaB0Form} {l : List SigmaB0Form} (h : x ∈ l) : x ∈ b :: l :=
  .tail b h

local macro "cmstep" : tactic => `(tactic| (first
  | exact cmInHead
  | assumption
  | refine cmInTail ?_))

local macro "cmm" : tactic => `(tactic| (
  dsimp (config := { zetaDelta := true, failIfUnchanged := false }) only [
    List.map, List.cons_append, List.nil_append,
    PropSchema.toSigmaB0, PropSchema.iff, PropSchema.imp, PropSchema.xorS,
    PropSchema.majS, v0EnvOf, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
    List.getElem?_nil, Option.getD_some, Option.getD_none, SigmaB0Form.isArithAtom,
    SigmaB0Form.iff, SigmaB0Form.imp, SigmaB0Form.xorForm, majForm]
  repeat (refine cmMemCons ?_ ?_; swap)
  try exact cmMemNil
  all_goals (repeat cmstep)
  done))

private def treeRecClause (spec : TreeRecSpec) (Z : Nat) : SigmaB0Form :=
  .and
    (.imp (.le spec.aTerm (.var spec.iVar)) (.iff (.mem (.var spec.iVar) Z) spec.leaf))
    (.imp (.and (.lt .zero (.var spec.iVar)) (.lt (.var spec.iVar) spec.aTerm))
      (.iff (.mem (.var spec.iVar) Z) (treeRecNodeForm spec Z)))

private def treeRecNodeAt (spec : TreeRecSpec) (Z : Nat) (t : NumTerm) : SigmaB0Form :=
  let twoT := NumTerm.add t t
  bfvGateForm (spec.g0.substNum spec.iVar t) (spec.g1.substNum spec.iVar t)
    (spec.g2.substNum spec.iVar t)
    (.mem twoT Z) (.mem (.add twoT .one) Z)
    (.const false) (.const false) (.const false) (.const false) (.const false)

private def treeRecClauseAt (spec : TreeRecSpec) (Z : Nat) (t : NumTerm) : SigmaB0Form :=
  .and
    (.imp (.le spec.aTerm t) (.iff (.mem t Z) (spec.leaf.substNum spec.iVar t)))
    (.imp (.and (.lt .zero t) (.lt t spec.aTerm))
      (.iff (.mem t Z) (treeRecNodeAt spec Z t)))

private theorem sameShape_propSchema_cm {A : List SigmaB0Form} {s₁ s₂ : Nat → NumTerm}
    {env₁ env₂ : Nat → SigmaB0Form} (p : PropSchema)
    (h : ∀ k, SameArithShapeEnv A s₁ s₂ (env₁ k) (env₂ k)) :
    SameArithShapeEnv A s₁ s₂ (p.toSigmaB0 env₁) (p.toSigmaB0 env₂) := by
  induction p with
  | const _ => rfl
  | atom k => exact h k
  | neg a ih => exact ih
  | and a b iha ihb | or a b iha ihb => exact ⟨iha, ihb⟩
  | imp a b iha ihb => exact ⟨iha, ihb⟩
  | iff a b iha ihb => exact ⟨⟨iha, ihb⟩, ⟨ihb, iha⟩⟩
  | xorS a b iha ihb => exact ⟨⟨iha, ihb⟩, ⟨iha, ihb⟩⟩
  | majS a b c iha ihb ihc => exact ⟨⟨iha, ihb⟩, ⟨⟨⟨iha, ihb⟩, ⟨iha, ihb⟩⟩, ihc⟩⟩

private theorem cm_sameShape_symm {A : List SigmaB0Form} {s₁ s₂ : Nat → NumTerm}
    {φ₁ φ₂ : SigmaB0Form} (h : SameArithShapeEnv A s₁ s₂ φ₁ φ₂) :
    SameArithShapeEnv A s₂ s₁ φ₂ φ₁ := by
  induction φ₁ generalizing s₁ s₂ φ₂ with
  | eq _ _ => cases φ₂ <;> first | exact False.elim h | exact fun ρ L hA => (h ρ L hA).symm
  | le _ _ => cases φ₂ <;> first | exact False.elim h | exact fun ρ L hA => (h ρ L hA).symm
  | lt _ _ => cases φ₂ <;> first | exact False.elim h | exact fun ρ L hA => (h ρ L hA).symm
  | mem _ _ => cases φ₂ <;> first | exact False.elim h | exact ⟨h.1.symm, fun ρ L hA => (h.2 ρ L hA).symm⟩
  | const _ => cases φ₂ <;> first | exact False.elim h | exact h.symm
  | neg _ ih => cases φ₂ <;> first | exact False.elim h | exact ih h
  | and _ _ ih1 ih2 => cases φ₂ <;> first | exact False.elim h | exact ⟨ih1 h.1, ih2 h.2⟩
  | or _ _ ih1 ih2 => cases φ₂ <;> first | exact False.elim h | exact ⟨ih1 h.1, ih2 h.2⟩
  | bAll _ _ _ ih =>
      cases φ₂ <;> first
        | exact False.elim h
        | exact ⟨fun ρ L hA => (h.1 ρ L hA).symm, fun u => ih (h.2 u)⟩
  | bEx _ _ _ ih =>
      cases φ₂ <;> first
        | exact False.elim h
        | exact ⟨fun ρ L hA => (h.1 ρ L hA).symm, fun u => ih (h.2 u)⟩

private def cmNumTermHasVar (x : Nat) : NumTerm → Bool
  | .var y => decide (y = x)
  | .zero | .one | .len _ => false
  | .add a b | .mul a b => cmNumTermHasVar x a || cmNumTermHasVar x b

private def cmHasFreeNumVar (x : Nat) : SigmaB0Form → Bool
  | .eq a b | .le a b | .lt a b => cmNumTermHasVar x a || cmNumTermHasVar x b
  | .mem t _ => cmNumTermHasVar x t
  | .const _ => false
  | .neg φ => cmHasFreeNumVar x φ
  | .and φ ψ | .or φ ψ => cmHasFreeNumVar x φ || cmHasFreeNumVar x ψ
  | .bAll y b φ | .bEx y b φ => cmNumTermHasVar x b || (if y == x then false else cmHasFreeNumVar x φ)

private theorem cm_freshen_le : ∀ (φ : SigmaB0Form) (ren : Nat → Nat) (next : Nat),
    next ≤ (φ.freshen ren next).2
  | .eq _ _, _, _ | .le _ _, _, _ | .lt _ _, _, _ | .mem _ _, _, _ | .const _, _, _ => Nat.le_refl _
  | .neg φ, ren, next => cm_freshen_le φ ren next
  | .and φ ψ, ren, next | .or φ ψ, ren, next =>
      Nat.le_trans (cm_freshen_le φ ren next) (cm_freshen_le ψ ren _)
  | .bAll x _ φ, ren, next | .bEx x _ φ, ren, next =>
      Nat.le_trans (Nat.le_succ next) (cm_freshen_le φ (updateEnv ren x next) (next + 1))

private theorem cm_numTermHasVar_false_of_gt (x : Nat) :
    ∀ t : NumTerm, t.maxVar < x → cmNumTermHasVar x t = false
  | .var y, h => by simp only [NumTerm.maxVar] at h; simp [cmNumTermHasVar, show y ≠ x by omega]
  | .zero, _ | .one, _ | .len _, _ => rfl
  | .add a b, h | .mul a b, h => by
      simp only [NumTerm.maxVar] at h
      simp [cmNumTermHasVar, cm_numTermHasVar_false_of_gt x a (by omega),
        cm_numTermHasVar_false_of_gt x b (by omega)]

private theorem cm_hasFreeNumVar_false_of_gt (x : Nat) :
    ∀ φ : SigmaB0Form, φ.maxVar < x → cmHasFreeNumVar x φ = false
  | .eq a b, h | .le a b, h | .lt a b, h => by
      simp only [SigmaB0Form.maxVar] at h
      simp [cmHasFreeNumVar, cm_numTermHasVar_false_of_gt x a (by omega),
        cm_numTermHasVar_false_of_gt x b (by omega)]
  | .mem t _, h => by
      simp only [SigmaB0Form.maxVar] at h
      exact cm_numTermHasVar_false_of_gt x t h
  | .const _, _ => rfl
  | .neg φ, h => cm_hasFreeNumVar_false_of_gt x φ h
  | .and φ ψ, h | .or φ ψ, h => by
      simp only [SigmaB0Form.maxVar] at h
      simp [cmHasFreeNumVar, cm_hasFreeNumVar_false_of_gt x φ (by omega),
        cm_hasFreeNumVar_false_of_gt x ψ (by omega)]
  | .bAll y b φ, h | .bEx y b φ, h => by
      simp only [SigmaB0Form.maxVar] at h
      simp only [cmHasFreeNumVar, cm_numTermHasVar_false_of_gt x b (by omega), Bool.false_or]
      split
      · rfl
      · exact cm_hasFreeNumVar_false_of_gt x φ (by omega)

private theorem cm_numTermHasVar_substNum (x y : Nat) (s : NumTerm) (hs : cmNumTermHasVar x s = false) :
    ∀ t : NumTerm, cmNumTermHasVar x t = false → cmNumTermHasVar x (t.substNum y s) = false
  | .var z, h => by
      dsimp only [NumTerm.substNum]
      split
      · exact hs
      · exact h
  | .zero, _ | .one, _ | .len _, _ => rfl
  | .add a b, h | .mul a b, h => by
      simp only [cmNumTermHasVar, Bool.or_eq_false_iff] at h
      simp [NumTerm.substNum, cmNumTermHasVar,
        cm_numTermHasVar_substNum x y s hs a h.1, cm_numTermHasVar_substNum x y s hs b h.2]

private theorem cm_numTermHasVar_mapVar (x : Nat) (ren : Nat → Nat)
    (hren : ∀ z, ren z = x → z = x) :
    ∀ t : NumTerm, cmNumTermHasVar x t = false → cmNumTermHasVar x (t.mapVar ren) = false
  | .var z, h => by
      simp only [cmNumTermHasVar, NumTerm.mapVar, decide_eq_false_iff_not] at h ⊢
      intro heq; exact h (hren z heq)
  | .zero, _ | .one, _ | .len _, _ => rfl
  | .add a b, h | .mul a b, h => by
      simp only [cmNumTermHasVar, Bool.or_eq_false_iff] at h
      simp [NumTerm.mapVar, cmNumTermHasVar,
        cm_numTermHasVar_mapVar x ren hren a h.1, cm_numTermHasVar_mapVar x ren hren b h.2]

private theorem cm_numTermHasVar_mapVar_avoid (x : Nat) (ren : Nat → Nat)
    (hren : ∀ z, ren z ≠ x) :
    ∀ t : NumTerm, cmNumTermHasVar x (t.mapVar ren) = false
  | .var z => by simp [NumTerm.mapVar, cmNumTermHasVar, hren z]
  | .zero | .one | .len _ => rfl
  | .add a b | .mul a b => by
      simp [NumTerm.mapVar, cmNumTermHasVar,
        cm_numTermHasVar_mapVar_avoid x ren hren a, cm_numTermHasVar_mapVar_avoid x ren hren b]

private theorem cm_hasFreeNumVar_freshen_avoid (x : Nat) :
    ∀ (φ : SigmaB0Form) (ren : Nat → Nat) (next : Nat),
      x < next → (∀ z, ren z ≠ x) → cmHasFreeNumVar x (φ.freshen ren next).1 = false
  | .eq a b, ren, _, _, hr | .le a b, ren, _, _, hr | .lt a b, ren, _, _, hr => by
      simp [SigmaB0Form.freshen, cmHasFreeNumVar, cm_numTermHasVar_mapVar_avoid x ren hr]
  | .mem t _, ren, _, _, hr => cm_numTermHasVar_mapVar_avoid x ren hr t
  | .const _, _, _, _, _ => rfl
  | .neg φ, ren, next, hn, hr => cm_hasFreeNumVar_freshen_avoid x φ ren next hn hr
  | .and φ ψ, ren, next, hn, hr | .or φ ψ, ren, next, hn, hr => by
      have hge := cm_freshen_le φ ren next
      simp [SigmaB0Form.freshen, cmHasFreeNumVar,
        cm_hasFreeNumVar_freshen_avoid x φ ren next hn hr,
        cm_hasFreeNumVar_freshen_avoid x ψ ren (φ.freshen ren next).2 (by omega) hr]
  | .bAll w bw φ, ren, next, hn, hr | .bEx w bw φ, ren, next, hn, hr => by
      have hne : (next == x) = false := beq_false_of_ne (by omega)
      simp only [SigmaB0Form.freshen, cmHasFreeNumVar, cm_numTermHasVar_mapVar_avoid x ren hr bw,
        hne, Bool.false_or]
      exact cm_hasFreeNumVar_freshen_avoid x φ (updateEnv ren w next) (next + 1) (by omega) fun z => by
        by_cases hzw : z = w
        · subst hzw; simp [updateEnv]; omega
        · rw [updateEnv_ne _ _ hzw]; exact hr z

private theorem cm_hasFreeNumVar_freshen (x : Nat) :
    ∀ (φ : SigmaB0Form) (ren : Nat → Nat) (next : Nat),
      x < next → (∀ z, ren z = x → z = x) →
      cmHasFreeNumVar x φ = false → cmHasFreeNumVar x (φ.freshen ren next).1 = false
  | .eq a b, ren, _, _, hren, h | .le a b, ren, _, _, hren, h
  | .lt a b, ren, _, _, hren, h => by
      simp only [cmHasFreeNumVar, Bool.or_eq_false_iff] at h
      simp [SigmaB0Form.freshen, cmHasFreeNumVar,
        cm_numTermHasVar_mapVar x ren hren a h.1, cm_numTermHasVar_mapVar x ren hren b h.2]
  | .mem t _, ren, _, _, hren, h =>
      cm_numTermHasVar_mapVar x ren hren t h
  | .const _, _, _, _, _, _ => rfl
  | .neg φ, ren, next, hnext, hren, h =>
      cm_hasFreeNumVar_freshen x φ ren next hnext hren h
  | .and φ ψ, ren, next, hnext, hren, h | .or φ ψ, ren, next, hnext, hren, h => by
      simp only [cmHasFreeNumVar, Bool.or_eq_false_iff] at h
      have hge : next ≤ (φ.freshen ren next).2 := cm_freshen_le φ ren next
      simp [SigmaB0Form.freshen, cmHasFreeNumVar,
        cm_hasFreeNumVar_freshen x φ ren next hnext hren h.1,
        cm_hasFreeNumVar_freshen x ψ ren (φ.freshen ren next).2 (by omega) hren h.2]
  | .bAll y b φ, ren, next, hnext, hren, h | .bEx y b φ, ren, next, hnext, hren, h => by
      simp only [cmHasFreeNumVar, Bool.or_eq_false_iff] at h
      have hne_nx : (next == x) = false := beq_false_of_ne (by omega)
      simp only [SigmaB0Form.freshen, cmHasFreeNumVar,
        cm_numTermHasVar_mapVar x ren hren b h.1, hne_nx, Bool.false_or]
      by_cases hyx : y = x
      · subst hyx
        have hren' : ∀ z, updateEnv ren y next z ≠ y := by
          intro z heq
          by_cases hzy : z = y
          · subst hzy; simp [updateEnv] at heq; omega
          · rw [updateEnv_ne _ _ hzy] at heq; exact hzy (hren z heq)
        exact cm_hasFreeNumVar_freshen_avoid y φ (updateEnv ren y next) (next + 1) (by omega) hren'
      · have hyx_b : (y == x) = false := beq_false_of_ne hyx
        rw [hyx_b] at h
        exact cm_hasFreeNumVar_freshen x φ (updateEnv ren y next) (next + 1) (by omega)
          (fun z hz => by
            by_cases hzy : z = y
            · subst hzy; simp [updateEnv] at hz; omega
            · rw [updateEnv_ne _ _ hzy] at hz; exact hren z hz)
          h.2

private theorem cm_hasFreeNumVar_substNumRaw (x y : Nat) (s : NumTerm) (hs : cmNumTermHasVar x s = false) :
    ∀ φ : SigmaB0Form, cmHasFreeNumVar x φ = false → cmHasFreeNumVar x (φ.substNumRaw y s) = false
  | .eq a b, h | .le a b, h | .lt a b, h => by
      simp only [cmHasFreeNumVar, Bool.or_eq_false_iff] at h
      simp [SigmaB0Form.substNumRaw, cmHasFreeNumVar,
        cm_numTermHasVar_substNum x y s hs a h.1, cm_numTermHasVar_substNum x y s hs b h.2]
  | .mem t _, h => cm_numTermHasVar_substNum x y s hs t h
  | .const _, _ => rfl
  | .neg φ, h => cm_hasFreeNumVar_substNumRaw x y s hs φ h
  | .and φ ψ, h | .or φ ψ, h => by
      simp only [cmHasFreeNumVar, Bool.or_eq_false_iff] at h
      simp [SigmaB0Form.substNumRaw, cmHasFreeNumVar,
        cm_hasFreeNumVar_substNumRaw x y s hs φ h.1, cm_hasFreeNumVar_substNumRaw x y s hs ψ h.2]
  | .bAll w b φ, h | .bEx w b φ, h => by
      simp only [cmHasFreeNumVar, Bool.or_eq_false_iff] at h
      dsimp only [SigmaB0Form.substNumRaw]
      split
      · simp only [cmHasFreeNumVar, cm_numTermHasVar_substNum x y s hs b h.1, Bool.false_or]
        exact h.2
      · simp only [cmHasFreeNumVar, cm_numTermHasVar_substNum x y s hs b h.1, Bool.false_or]
        split
        · rfl
        · rename_i hwx; simp only [hwx] at h
          exact cm_hasFreeNumVar_substNumRaw x y s hs φ h.2

private theorem cm_evalSub_avoid_var (x : Nat) {s₁ s₂ : Nat → NumTerm}
    (h : ∀ y, y ≠ x → ∀ ρ L, evalSub s₁ ρ L (.var y) = evalSub s₂ ρ L (.var y)) :
    ∀ (t : NumTerm) (ρ L : Nat → Nat), cmNumTermHasVar x t = false →
      evalSub s₁ ρ L t = evalSub s₂ ρ L t
  | .var y, ρ, L, ht => by
      simp only [cmNumTermHasVar, decide_eq_false_iff_not] at ht
      exact h y ht ρ L
  | .zero, _, _, _ | .one, _, _, _ | .len _, _, _, _ => rfl
  | .add a b, ρ, L, ht => by
      simp only [cmNumTermHasVar, Bool.or_eq_false_iff] at ht
      change evalSub s₁ ρ L a + evalSub s₁ ρ L b = evalSub s₂ ρ L a + evalSub s₂ ρ L b
      rw [cm_evalSub_avoid_var x h a ρ L ht.1, cm_evalSub_avoid_var x h b ρ L ht.2]
  | .mul a b, ρ, L, ht => by
      simp only [cmNumTermHasVar, Bool.or_eq_false_iff] at ht
      change evalSub s₁ ρ L a * evalSub s₁ ρ L b = evalSub s₂ ρ L a * evalSub s₂ ρ L b
      rw [cm_evalSub_avoid_var x h a ρ L ht.1, cm_evalSub_avoid_var x h b ρ L ht.2]

private theorem cm_sameShape_of_noFreeVar (x : Nat) :
    ∀ (φ : SigmaB0Form) (s₁ s₂ : Nat → NumTerm),
      (∀ y, y ≠ x → ∀ ρ L, evalSub s₁ ρ L (.var y) = evalSub s₂ ρ L (.var y)) →
      cmHasFreeNumVar x φ = false →
      SameArithShapeEnv [] s₁ s₂ φ φ
  | .eq a b, s₁, s₂, h, hf => by
      simp only [cmHasFreeNumVar, Bool.or_eq_false_iff] at hf
      intro ρ L _
      rw [cm_evalSub_avoid_var x h a ρ L hf.1, cm_evalSub_avoid_var x h b ρ L hf.2]
  | .le a b, s₁, s₂, h, hf => by
      simp only [cmHasFreeNumVar, Bool.or_eq_false_iff] at hf
      intro ρ L _
      rw [cm_evalSub_avoid_var x h a ρ L hf.1, cm_evalSub_avoid_var x h b ρ L hf.2]
  | .lt a b, s₁, s₂, h, hf => by
      simp only [cmHasFreeNumVar, Bool.or_eq_false_iff] at hf
      intro ρ L _
      rw [cm_evalSub_avoid_var x h a ρ L hf.1, cm_evalSub_avoid_var x h b ρ L hf.2]
  | .mem t _, s₁, s₂, h, hf => ⟨rfl, fun ρ L _ => cm_evalSub_avoid_var x h t ρ L hf⟩
  | .const _, _, _, _, _ => rfl
  | .neg φ, s₁, s₂, h, hf => cm_sameShape_of_noFreeVar x φ s₁ s₂ h hf
  | .and φ ψ, s₁, s₂, h, hf | .or φ ψ, s₁, s₂, h, hf => by
      simp only [cmHasFreeNumVar, Bool.or_eq_false_iff] at hf
      exact ⟨cm_sameShape_of_noFreeVar x φ s₁ s₂ h hf.1, cm_sameShape_of_noFreeVar x ψ s₁ s₂ h hf.2⟩
  | .bAll y b φ, s₁, s₂, h, hf | .bEx y b φ, s₁, s₂, h, hf => by
      simp only [cmHasFreeNumVar, Bool.or_eq_false_iff] at hf
      refine ⟨fun ρ L _ => cm_evalSub_avoid_var x h b ρ L hf.1, fun u => ?_⟩
      by_cases hyx : y = x
      · subst hyx
        exact sameArithShapeEnv_self [] φ (updateEnv s₁ y u) (updateEnv s₂ y u) fun z _ ρ L _ => by
          by_cases hzy : z = y
          · subst hzy; simp [updateEnv_same]
          · simp only [updateEnv_ne _ _ hzy]
            exact h z hzy ρ L
      · have hyx_b : (y == x) = false := beq_false_of_ne hyx
        rw [hyx_b] at hf
        exact cm_sameShape_of_noFreeVar x φ (updateEnv s₁ y u) (updateEnv s₂ y u)
          (fun z hz ρ L => by
            by_cases hzy : z = y
            · subst hzy; simp [evalSub, updateEnv_same]
            · simp only [evalSub, NumTerm.evalLen, updateEnv_ne _ _ hzy]
              exact h z hz ρ L)
          hf.2

private theorem treeRecClause_shape (spec : TreeRecSpec) (Z : Nat) (t : NumTerm) :
    SameArithShapeEnv [] (updateEnv NumTerm.var spec.iVar t) NumTerm.var
      (treeRecClause spec Z) (treeRecClauseAt spec Z t) := by
  have ha : ∀ ρ L, evalSub (updateEnv NumTerm.var spec.iVar t) ρ L spec.aTerm =
      spec.aTerm.evalLen ρ L := fun ρ L => evalSub_upd1_fresh spec.iVar spec.aTerm_fresh t ρ L
  have hsub : ∀ φ : SigmaB0Form,
      SameArithShapeEnv [] (updateEnv NumTerm.var spec.iVar t) NumTerm.var φ
        (φ.substNum spec.iVar t) := fun φ =>
    cm_sameShape_symm (sameArithShapeEnv_substNum_left spec.iVar t φ φ
      (updateEnv NumTerm.var spec.iVar t)
      (sameArithShapeEnv_self [] φ _ _ (fun _ _ _ _ _ => rfl)))
  have hnd : SameArithShapeEnv [] (updateEnv NumTerm.var spec.iVar t) NumTerm.var
      (treeRecNodeForm spec Z) (treeRecNodeAt spec Z t) := by
    dsimp only [treeRecNodeForm, treeRecNodeAt, bfvGateForm]
    apply sameShape_propSchema_cm
    intro k
    match k with
    | 0 => exact hsub spec.g0
    | 1 => exact hsub spec.g1
    | 2 => exact hsub spec.g2
    | 3 =>
        dsimp only [v0EnvOf]
        refine ⟨rfl, fun ρ L _ => ?_⟩
        simp [evalSub, NumTerm.evalLen, updateEnv_same]
    | 4 =>
        dsimp only [v0EnvOf]
        refine ⟨rfl, fun ρ L _ => ?_⟩
        simp [evalSub, NumTerm.evalLen, updateEnv_same]
    | 5 => rfl | 6 => rfl | 7 => rfl | 8 => rfl | 9 => rfl
    | _ + 10 => rfl
  refine ⟨⟨fun ρ L _ => by
        change evalSub (updateEnv NumTerm.var spec.iVar t) ρ L spec.aTerm ≤
          evalSub (updateEnv NumTerm.var spec.iVar t) ρ L (.var spec.iVar) ↔
          spec.aTerm.evalLen ρ L ≤ t.evalLen ρ L
        rw [ha ρ L]; simp [evalSub, NumTerm.evalLen, updateEnv_same],
      ⟨⟨⟨rfl, fun ρ L _ => by simp [evalSub, NumTerm.evalLen, updateEnv_same]⟩, hsub spec.leaf⟩,
       ⟨hsub spec.leaf, ⟨rfl, fun ρ L _ => by simp [evalSub, NumTerm.evalLen, updateEnv_same]⟩⟩⟩⟩,
    ⟨⟨fun ρ L _ => by simp [evalSub, NumTerm.evalLen, updateEnv_same],
      fun ρ L _ => by
        change evalSub (updateEnv NumTerm.var spec.iVar t) ρ L (.var spec.iVar) <
          evalSub (updateEnv NumTerm.var spec.iVar t) ρ L spec.aTerm ↔
          t.evalLen ρ L < spec.aTerm.evalLen ρ L
        rw [ha ρ L]; simp [evalSub, NumTerm.evalLen, updateEnv_same]⟩,
      ⟨⟨⟨rfl, fun ρ L _ => by simp [evalSub, NumTerm.evalLen, updateEnv_same]⟩, hnd⟩,
       ⟨hnd, ⟨rfl, fun ρ L _ => by simp [evalSub, NumTerm.evalLen, updateEnv_same]⟩⟩⟩⟩⟩

/-- Instantiate `treeRecForm spec Z` at any term `t < 2 * a` inside `V0ExtProof`. -/
def v0_treeRec_use (spec : TreeRecSpec) (Z : Nat) (t : NumTerm) :
    V0ExtProof [treeRecForm spec Z, .lt t spec.lenTerm] [treeRecClauseAt spec Z t] :=
  v0BAllUse spec.iVar spec.lenTerm t (treeRecClause spec Z) (treeRecClauseAt spec Z t)
    (treeRecClause_shape spec Z t)
    (v0W (.ax (.lt t spec.lenTerm)) (by cmm) (by cmm))
    (v0W (.ax (treeRecClauseAt spec Z t)) (by cmm) (by cmm))

private def treeRecNode_congr_tt (g0 g1 g2 l₁ l₂ r₁ r₂ : SigmaB0Form) :
    V0ExtProof [l₁.iff l₂, r₁.iff r₂]
      [(bfvGateForm g0 g1 g2 l₁ r₁ (.const false) (.const false) (.const false) (.const false)
          (.const false)).iff
       (bfvGateForm g0 g1 g2 l₂ r₂ (.const false) (.const false) (.const false) (.const false)
          (.const false))] := by
  let env := v0EnvOf [g0, g1, g2, l₁, l₂, r₁, r₂]
  let mkGate (lA rA : PropSchema) : PropSchema :=
    let iteS (b t f : PropSchema) : PropSchema := .or (.and b t) (.and (.neg b) f)
    let lo0 := iteS (.atom 0) (.or lA rA) (.and lA rA)
    let lo1 := iteS (.atom 0) (.xorS lA rA) (.neg lA)
    let lo := iteS (.atom 1) lo1 lo0
    let s1 := .xorS (.xorS lA rA) (.const false)
    let m1 := .majS (.const false) (.const false) (.const false)
    let hi0 := iteS (.atom 0) (.majS s1 m1 (.const false)) (.xorS (.xorS s1 m1) (.const false))
    let hi1 := iteS (.atom 0) (.const false) lA
    let hi := iteS (.atom 1) hi1 hi0
    iteS (.atom 2) hi lo
  have h1 : (mkGate (.atom 3) (.atom 5)).toSigmaB0 env =
      bfvGateForm g0 g1 g2 l₁ r₁ (.const false) (.const false) (.const false) (.const false)
        (.const false) := rfl
  have h2 : (mkGate (.atom 4) (.atom 6)).toSigmaB0 env =
      bfvGateForm g0 g1 g2 l₂ r₂ (.const false) (.const false) (.const false) (.const false)
        (.const false) := rfl
  have htt := buildV0ExtTT env 7
    [.iff (.atom 3) (.atom 4), .iff (.atom 5) (.atom 6)]
    [.iff (mkGate (.atom 3) (.atom 5)) (mkGate (.atom 4) (.atom 6))] (by decide)
  simpa only [List.map, PropSchema.toSigmaB0, h1, h2, env, v0EnvOf] using htt

private theorem evalSub_num_avoid (v : Nat) (u : NumTerm) (s : Nat → NumTerm) (ρ L : Nat → Nat) :
    ∀ t : NumTerm, (∀ y ≤ t.maxVar, y ≠ v) → evalSub (updateEnv s v u) ρ L t = evalSub s ρ L t
  | .zero, _ | .one, _ | .len _, _ => rfl
  | .var y, h => by
      have hne : y ≠ v := h y (Nat.le_refl y)
      simp [evalSub, updateEnv, hne]
  | .add a b, h => congrArg₂ (· + ·)
      (evalSub_num_avoid v u s ρ L a fun y hy => h y (Nat.le_trans hy (Nat.le_max_left _ _)))
      (evalSub_num_avoid v u s ρ L b fun y hy => h y (Nat.le_trans hy (Nat.le_max_right _ _)))
  | .mul a b, h => congrArg₂ (· * ·)
      (evalSub_num_avoid v u s ρ L a fun y hy => h y (Nat.le_trans hy (Nat.le_max_left _ _)))
      (evalSub_num_avoid v u s ρ L b fun y hy => h y (Nat.le_trans hy (Nat.le_max_right _ _)))

/-- **Syntactic `V⁰`-Provable Uniqueness of `TreeRec` Witnesses (`v0_proves_treeRec_unique`,
Cook–Morioka 2005, Lemma 3.7):**
From `treeRecForm spec Z₁` and `treeRecForm spec Z₂`, `V⁰` (`V0ExtProof`) proves syntactically by
downward `Σ^B_0`-induction over `0 ≤ k ≤ 2 * a` that `Z₁` and `Z₂` agree at every tree node
`1 ≤ i < 2 * a`. -/
def v0_proves_treeRec_unique (spec : TreeRecSpec) (Z₁ Z₂ : Nat) :
    let v := spec.maxNumVar + 1
    V0ExtProof [treeRecForm spec Z₁, treeRecForm spec Z₂]
      [.bAll v spec.lenTerm
        (.imp (.lt .zero (.var v)) (.iff (.mem (.var v) Z₁) (.mem (.var v) Z₂)))] := by
  let v := spec.maxNumVar + 1
  let x := v + 1
  let twoA := spec.lenTerm
  have hvA : spec.aTerm.maxVar < v := by dsimp only [v, TreeRecSpec.maxNumVar]; omega
  have htwoA_v : twoA.maxVar < v := by dsimp only [twoA, TreeRecSpec.lenTerm, NumTerm.maxVar]; omega
  let mkBody (kT : NumTerm) (t : NumTerm) : SigmaB0Form :=
    .imp (.and (.lt .zero t) (.le twoA (.add t kT)))
      (.iff (.mem t Z₁) (.mem t Z₂))
  let mkPhi (kT : NumTerm) : SigmaB0Form := .bAll v twoA (mkBody kT (.var v))
  let Γ0 : List SigmaB0Form := [treeRecForm spec Z₁, treeRecForm spec Z₂]
  let z := max (mkPhi (.var x)).maxVar (max x (listMaxVar Γ0)) + 1
  have hshape_x : ∀ (kT : NumTerm),
      (∀ u ρ L, evalSub (updateEnv NumTerm.var v u) ρ L kT = kT.evalLen ρ L) →
      V0ExtProof [(mkPhi (.var x)).substNum x kT] [mkPhi kT] ×
      V0ExtProof [mkPhi kT] [(mkPhi (.var x)).substNum x kT] := fun kT hkT =>
    v0SubstShape x kT (mkPhi (.var x)) (mkPhi kT)
      ⟨fun ρ L _ => evalSub_upd1_fresh x (by omega) kT ρ L,
       fun u =>
        ⟨⟨fun _ _ _ => by simp [evalSub, NumTerm.evalLen, updateEnv_same],
          fun ρ L _ => by
            have h1 : evalSub (updateEnv (updateEnv NumTerm.var x kT) v u) ρ L twoA =
                evalSub (updateEnv NumTerm.var v u) ρ L twoA := by
              rw [evalSub_num_avoid v u _ ρ L twoA (fun y hy => by omega),
                  evalSub_upd1_fresh x (by omega) kT ρ L,
                  evalSub_num_avoid v u _ ρ L twoA (fun y hy => by omega)]
              rfl
            have h2 : evalSub (updateEnv (updateEnv NumTerm.var x kT) v u) ρ L (.var x) =
                evalSub (updateEnv NumTerm.var v u) ρ L kT := by
              have hxv : x ≠ v := by dsimp only [x]; omega
              rw [hkT u ρ L]
              simp [evalSub, updateEnv, hxv]
            change evalSub (updateEnv (updateEnv NumTerm.var x kT) v u) ρ L twoA ≤
              evalSub (updateEnv (updateEnv NumTerm.var x kT) v u) ρ L (.var v) +
                evalSub (updateEnv (updateEnv NumTerm.var x kT) v u) ρ L (.var x) ↔
              evalSub (updateEnv NumTerm.var v u) ρ L twoA ≤
                evalSub (updateEnv NumTerm.var v u) ρ L (.var v) +
                  evalSub (updateEnv NumTerm.var v u) ρ L kT
            rw [h1, h2]
            simp only [evalSub, NumTerm.evalLen, updateEnv_same]⟩,
         ⟨⟨⟨rfl, fun _ _ _ => by simp [evalSub, updateEnv_same]⟩,
           ⟨rfl, fun _ _ _ => by simp [evalSub, updateEnv_same]⟩⟩,
          ⟨⟨rfl, fun _ _ _ => by simp [evalSub, updateEnv_same]⟩,
           ⟨rfl, fun _ _ _ => by simp [evalSub, updateEnv_same]⟩⟩⟩⟩⟩
  have hbody_shape : ∀ (kT t : NumTerm),
      (∀ u ρ L, evalSub (updateEnv NumTerm.var v u) ρ L kT = kT.evalLen ρ L) →
      SameArithShapeEnv [] (updateEnv NumTerm.var v t) NumTerm.var
        (mkBody kT (.var v)) (mkBody kT t) := fun kT t hkT =>
    ⟨⟨fun _ _ _ => by simp [evalSub, updateEnv_same],
      fun ρ L _ => by
        have h1 := evalSub_upd1_fresh v htwoA_v t ρ L
        have h2 := hkT t ρ L
        change evalSub (updateEnv NumTerm.var v t) ρ L twoA ≤
          evalSub (updateEnv NumTerm.var v t) ρ L (.var v) +
            evalSub (updateEnv NumTerm.var v t) ρ L kT ↔
          twoA.evalLen ρ L ≤ t.evalLen ρ L + kT.evalLen ρ L
        rw [h1, h2]; simp only [evalSub, NumTerm.evalLen, updateEnv_same]⟩,
     ⟨⟨⟨rfl, fun _ _ _ => by simp [evalSub, updateEnv_same]⟩,
       ⟨rfl, fun _ _ _ => by simp [evalSub, updateEnv_same]⟩⟩,
      ⟨⟨rfl, fun _ _ _ => by simp [evalSub, updateEnv_same]⟩,
       ⟨rfl, fun _ _ _ => by simp [evalSub, updateEnv_same]⟩⟩⟩⟩
  have hzero_v : ∀ u ρ L, evalSub (updateEnv NumTerm.var v u) ρ L .zero = NumTerm.zero.evalLen ρ L :=
    fun _ _ _ => rfl
  have hBase0 : V0ExtProof Γ0 [mkPhi .zero] :=
    v0BAllIntro v twoA (mkBody .zero (.var v)) (fun i => mkBody .zero (.var i))
      (fun i _ => hbody_shape .zero (.var i) hzero_v)
      fun i _ =>
        v0ImpR _ _
          (v0AndL _ _
            (v0ArithBot2 (.lt (.var i) twoA) (.le twoA (.add (.var i) .zero)) rfl rfl
              (fun ρ L h1 h2 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2; omega)
              (by cmm) (by cmm)))
  have hBase : V0ExtProof Γ0 [(mkPhi (.var x)).substNum x .zero] :=
    v0Cut1 (mkPhi .zero) hBase0
      (v0W (hshape_x .zero hzero_v).2 (by cmm) (by cmm))
  have hzv_ne : z ≠ v := by dsimp only [z, x]; omega
  have hz_v : ∀ u ρ L, evalSub (updateEnv NumTerm.var v u) ρ L (.var z) = (NumTerm.var z).evalLen ρ L :=
    fun _ _ _ => by simp [evalSub, NumTerm.evalLen, updateEnv, hzv_ne]
  have hz1_v : ∀ u ρ L, evalSub (updateEnv NumTerm.var v u) ρ L (.add (.var z) .one) =
      (NumTerm.add (.var z) .one).evalLen ρ L :=
    fun _ _ _ => by simp [evalSub, NumTerm.evalLen, updateEnv, hzv_ne]
  have hStep0 : V0ExtProof (mkPhi (.var z) :: Γ0) [mkPhi (.add (.var z) .one)] := by
    refine v0BAllIntro v twoA (mkBody (.add (.var z) .one) (.var v))
      (fun i => mkBody (.add (.var z) .one) (.var i))
      (fun i _ => hbody_shape (.add (.var z) .one) (.var i) hz1_v) fun i _ => ?_
    refine v0ImpR _ _ (v0AndL _ _ ?_)
    refine v0ArithOr (.le spec.aTerm (.var i)) (.lt (.var i) spec.aTerm) rfl rfl
      (fun ρ L => by
        by_cases h : spec.aTerm.evalLen ρ L ≤ ρ i
        · exact Or.inl (decide_eq_true h)
        · exact Or.inr (decide_eq_true (show ρ i < spec.aTerm.evalLen ρ L by omega))) ?_ ?_
    · refine v0Cut1 (treeRecClauseAt spec Z₁ (.var i))
        (v0W (v0_treeRec_use spec Z₁ (.var i)) (by cmm) (by cmm))
        (v0Cut1 (treeRecClauseAt spec Z₂ (.var i))
          (v0W (v0_treeRec_use spec Z₂ (.var i)) (by cmm) (by cmm)) ?_)
      have htt := buildV0ExtTT
        (v0EnvOf [.le spec.aTerm (.var i), .mem (.var i) Z₁, .mem (.var i) Z₂,
          spec.leaf.substNum spec.iVar (.var i),
          .imp (.and (.lt .zero (.var i)) (.lt (.var i) spec.aTerm))
            (.iff (.mem (.var i) Z₁) (treeRecNodeAt spec Z₁ (.var i))),
          .imp (.and (.lt .zero (.var i)) (.lt (.var i) spec.aTerm))
            (.iff (.mem (.var i) Z₂) (treeRecNodeAt spec Z₂ (.var i)))]) 6
        [.atom 0,
         .and (.imp (.atom 0) (.iff (.atom 1) (.atom 3))) (.atom 4),
         .and (.imp (.atom 0) (.iff (.atom 2) (.atom 3))) (.atom 5)]
        [.iff (.atom 1) (.atom 2)] (by decide)
      exact v0W htt (by cmm) (by cmm)
    · let tL : NumTerm := .add (.var i) (.var i)
      let tR : NumTerm := .add tL .one
      have hIH_use : ∀ (t : NumTerm)
          (hlt : V0ExtProof [.lt (.var i) spec.aTerm] [.lt t twoA])
          (hpos : V0ExtProof [.lt .zero (.var i)] [.lt .zero t])
          (hge : V0ExtProof [.lt .zero (.var i), .le twoA (.add (.var i) (.add (.var z) .one))]
            [.le twoA (.add t (.var z))]),
          V0ExtProof (.lt (.var i) spec.aTerm :: .lt .zero (.var i) ::
            .le twoA (.add (.var i) (.add (.var z) .one)) :: .lt (.var i) twoA ::
            mkPhi (.var z) :: Γ0) [.iff (.mem t Z₁) (.mem t Z₂)] := fun t hlt hpos hge =>
        v0Cut1 (mkBody (.var z) t)
          (v0W (v0BAllUse (Γ := [.lt (.var i) spec.aTerm]) (Δ := [mkBody (.var z) t])
            v twoA t (mkBody (.var z) (.var v)) (mkBody (.var z) t)
            (hbody_shape (.var z) t hz_v)
            (v0W hlt (by cmm) (by cmm))
            (v0W (.ax (mkBody (.var z) t)) (by cmm) (by cmm))) (by cmm) (by cmm))
          (v0ImpElim (.and (.lt .zero t) (.le twoA (.add t (.var z))))
            (.iff (.mem t Z₁) (.mem t Z₂))
            (v0W (.ax (mkBody (.var z) t)) (by cmm) (by cmm))
            (.andR _ _ (v0W hpos (by cmm) (by cmm)) (v0W hge (by cmm) (by cmm))))
      have hL_iff := hIH_use tL
        (v0Arith1 (.lt (.var i) spec.aTerm) (.lt tL twoA) rfl rfl
          (fun ρ L h => by
            dsimp only [satArithAtomP, tL, twoA, TreeRecSpec.lenTerm, NumTerm.evalLen] at h ⊢; omega)
          (by cmm) (by cmm))
        (v0Arith1 (.lt .zero (.var i)) (.lt .zero tL) rfl rfl
          (fun ρ L h => by dsimp only [satArithAtomP, tL, NumTerm.evalLen] at h ⊢; omega)
          (by cmm) (by cmm))
        (v0Arith2 (.lt .zero (.var i)) (.le twoA (.add (.var i) (.add (.var z) .one)))
          (.le twoA (.add tL (.var z))) rfl rfl rfl
          (fun ρ L h1 h2 => by dsimp only [satArithAtomP, tL, NumTerm.evalLen] at h1 h2 ⊢; omega)
          (by cmm) (by cmm) (by cmm))
      have hR_iff := hIH_use tR
        (v0Arith1 (.lt (.var i) spec.aTerm) (.lt tR twoA) rfl rfl
          (fun ρ L h => by
            dsimp only [satArithAtomP, tR, tL, twoA, TreeRecSpec.lenTerm, NumTerm.evalLen] at h ⊢
            omega)
          (by cmm) (by cmm))
        (v0Arith1 (.lt .zero (.var i)) (.lt .zero tR) rfl rfl
          (fun ρ L h => by dsimp only [satArithAtomP, tR, tL, NumTerm.evalLen] at h ⊢; omega)
          (by cmm) (by cmm))
        (v0Arith2 (.lt .zero (.var i)) (.le twoA (.add (.var i) (.add (.var z) .one)))
          (.le twoA (.add tR (.var z))) rfl rfl rfl
          (fun ρ L h1 h2 => by dsimp only [satArithAtomP, tR, tL, NumTerm.evalLen] at h1 h2 ⊢; omega)
          (by cmm) (by cmm) (by cmm))
      refine v0Cut1 (.iff (.mem tL Z₁) (.mem tL Z₂)) hL_iff
        (v0Cut1 (.iff (.mem tR Z₁) (.mem tR Z₂)) (v0WeakL _ hR_iff)
          (v0Cut1 ((treeRecNodeAt spec Z₁ (.var i)).iff (treeRecNodeAt spec Z₂ (.var i)))
            (v0W (treeRecNode_congr_tt (spec.g0.substNum spec.iVar (.var i))
              (spec.g1.substNum spec.iVar (.var i)) (spec.g2.substNum spec.iVar (.var i))
              (.mem tL Z₁) (.mem tL Z₂) (.mem tR Z₁) (.mem tR Z₂)) (by cmm) (by cmm))
            (v0Cut1 (treeRecClauseAt spec Z₁ (.var i))
              (v0W (v0_treeRec_use spec Z₁ (.var i)) (by cmm) (by cmm))
              (v0Cut1 (treeRecClauseAt spec Z₂ (.var i))
                (v0W (v0_treeRec_use spec Z₂ (.var i)) (by cmm) (by cmm)) ?_))))
      have htt := buildV0ExtTT
        (v0EnvOf [.lt .zero (.var i), .lt (.var i) spec.aTerm,
          .mem (.var i) Z₁, .mem (.var i) Z₂,
          treeRecNodeAt spec Z₁ (.var i), treeRecNodeAt spec Z₂ (.var i),
          .imp (.le spec.aTerm (.var i)) (.iff (.mem (.var i) Z₁) (spec.leaf.substNum spec.iVar (.var i))),
          .imp (.le spec.aTerm (.var i)) (.iff (.mem (.var i) Z₂) (spec.leaf.substNum spec.iVar (.var i)))]) 8
        [.atom 0, .atom 1, .iff (.atom 4) (.atom 5),
         .and (.atom 6) (.imp (.and (.atom 0) (.atom 1)) (.iff (.atom 2) (.atom 4))),
         .and (.atom 7) (.imp (.and (.atom 0) (.atom 1)) (.iff (.atom 3) (.atom 5)))]
        [.iff (.atom 2) (.atom 3)] (by decide)
      exact v0W htt (by cmm) (by cmm)
  have hStep : V0ExtProof ((mkPhi (.var x)).substNum x (.var z) :: Γ0)
      [(mkPhi (.var x)).substNum x (.add (.var z) .one)] :=
    v0Cut1 (mkPhi (.var z)) (v0W (hshape_x (.var z) hz_v).1 (by cmm) (by cmm))
      (v0Cut1 (mkPhi (.add (.var z) .one)) (v0W hStep0 (by cmm) (by cmm))
        (v0W (hshape_x (.add (.var z) .one) hz1_v).2 (by cmm) (by cmm)))
  have hInd : V0ExtProof Γ0 [(mkPhi (.var x)).substNum x twoA] :=
    V0ExtProof.ind x z twoA (mkPhi (.var x))
      ⟨by dsimp only [z]; omega,
       fun γ hγ => Nat.lt_of_le_of_lt (mem_maxVar_le_listMaxVar hγ) (by dsimp only [z]; omega),
       fun _ h => nomatch h⟩
      hBase hStep
  have hTwoA_v : ∀ u ρ L, evalSub (updateEnv NumTerm.var v u) ρ L twoA = twoA.evalLen ρ L :=
    fun u ρ L => evalSub_upd1_fresh v htwoA_v u ρ L
  have hPhiTwoA : V0ExtProof Γ0 [mkPhi twoA] :=
    v0Cut1 ((mkPhi (.var x)).substNum x twoA) hInd
      (v0W (hshape_x twoA hTwoA_v).1 (by cmm) (by cmm))
  refine v0Cut1 (mkPhi twoA) hPhiTwoA ?_
  refine v0BAllIntro v twoA (.imp (.lt .zero (.var v)) (.iff (.mem (.var v) Z₁) (.mem (.var v) Z₂)))
    (fun i => .imp (.lt .zero (.var i)) (.iff (.mem (.var i) Z₁) (.mem (.var i) Z₂)))
    (fun i _ =>
      ⟨fun _ _ _ => by simp [evalSub, updateEnv_same],
       ⟨⟨⟨rfl, fun _ _ _ => by simp [evalSub, updateEnv_same]⟩,
         ⟨rfl, fun _ _ _ => by simp [evalSub, updateEnv_same]⟩⟩,
        ⟨⟨rfl, fun _ _ _ => by simp [evalSub, updateEnv_same]⟩,
         ⟨rfl, fun _ _ _ => by simp [evalSub, updateEnv_same]⟩⟩⟩⟩)
    fun i _ =>
      v0ImpR _ _
        (v0Cut1 (mkBody twoA (.var i))
          (v0W (v0BAllUse (Γ := [.lt (.var i) twoA]) (Δ := [mkBody twoA (.var i)])
            v twoA (.var i) (mkBody twoA (.var v)) (mkBody twoA (.var i))
            (hbody_shape twoA (.var i) hTwoA_v)
            (v0W (.ax (.lt (.var i) twoA)) (by cmm) (by cmm))
            (v0W (.ax (mkBody twoA (.var i))) (by cmm) (by cmm))) (by cmm) (by cmm))
          (v0ImpElim (.and (.lt .zero (.var i)) (.le twoA (.add (.var i) twoA)))
            (.iff (.mem (.var i) Z₁) (.mem (.var i) Z₂))
            (v0W (.ax (mkBody twoA (.var i))) (by cmm) (by cmm))
            (.andR _ _ (v0W (.ax (.lt .zero (.var i))) (by cmm) (by cmm))
              (v0W (v0ArithTrue (.le twoA (.add (.var i) twoA)) rfl fun ρ L => by
                dsimp only [satArithAtom, NumTerm.evalLen]; exact decide_eq_true (by omega))
                (by cmm) (by cmm)))))

/-! ## Section 3: Cook–Morioka `VNC¹` Sequent Calculus (`VNC1TreeRecProof`) & `VNC1Proof` Bridge -/

/-- Explicit Cook–Morioka (2005) `VNC¹ := V⁰ + TreeRec` two-sorted `Σ^B_1` sequent calculus
`VNC1TreeRecProof L Γ Δ`, extending `V⁰` (`V0Proof`, `V0ExtProof`, `Σ^B_0`-Comprehension `comp`,
and `Σ^B_1`-cut) with the balanced binary tree recursion axiom `treeRecAx`. -/
inductive VNC1TreeRecProof :
    List (Nat × NumTerm) → List SigmaB0Form → List SigmaB1Form → Type where
  | ofV0 {L : List (Nat × NumTerm)} {Γ Δ : List SigmaB0Form} :
      V0Proof Γ Δ → VNC1TreeRecProof L Γ (Δ.map .s0)
  | ofV0Ext {L : List (Nat × NumTerm)} {Γ Δ : List SigmaB0Form} :
      V0ExtProof Γ Δ → VNC1TreeRecProof L Γ (Δ.map .s0)
  | lenAx {L : List (Nat × NumTerm)} {Γ : List SigmaB0Form} {Δ : List SigmaB1Form}
      (X : Nat) (t : NumTerm) (hL : (X, t) ∈ L) :
      VNC1TreeRecProof L Γ (.s0 (.eq (.len X) t) :: Δ)
  | weakLen {L : List (Nat × NumTerm)} {Γ : List SigmaB0Form} {Δ : List SigmaB1Form}
      (p : Nat × NumTerm) :
      VNC1TreeRecProof L Γ Δ → VNC1TreeRecProof (p :: L) Γ Δ
  | weakL {L Γ Δ} (φ : SigmaB0Form) :
      VNC1TreeRecProof L Γ Δ → VNC1TreeRecProof L (φ :: Γ) Δ
  | weakR {L Γ Δ} (δ : SigmaB1Form) :
      VNC1TreeRecProof L Γ Δ → VNC1TreeRecProof L Γ (δ :: Δ)
  | contrL {L Γ Δ} (φ : SigmaB0Form) :
      VNC1TreeRecProof L (φ :: φ :: Γ) Δ → VNC1TreeRecProof L (φ :: Γ) Δ
  | contrR {L Γ Δ} (δ : SigmaB1Form) :
      VNC1TreeRecProof L Γ (δ :: δ :: Δ) → VNC1TreeRecProof L Γ (δ :: Δ)
  | exchL {L Γ₁ Γ₂ Δ} (φ ψ : SigmaB0Form) :
      VNC1TreeRecProof L (Γ₁ ++ φ :: ψ :: Γ₂) Δ → VNC1TreeRecProof L (Γ₁ ++ ψ :: φ :: Γ₂) Δ
  | exchR {L Γ Δ₁ Δ₂} (δ₁ δ₂ : SigmaB1Form) :
      VNC1TreeRecProof L Γ (Δ₁ ++ δ₁ :: δ₂ :: Δ₂) → VNC1TreeRecProof L Γ (Δ₁ ++ δ₂ :: δ₁ :: Δ₂)
  | exStrR {L Γ Δ} (Y : Nat) (t : NumTerm) (φ : SigmaB0Form)
      (F : SigmaB0StrDef) (hlen : F.lenTerm = t) :
      VNC1TreeRecProof L Γ (.s0 (φ.substStr Y F) :: Δ) →
      VNC1TreeRecProof L Γ (.bExStr Y t φ :: Δ)
  | exStrRename {L Γ Δ} (Y Z : Nat) (t : NumTerm) (φ : SigmaB0Form) (hL : (Z, t) ∈ L) :
      VNC1TreeRecProof L Γ (.s0 (sigmaB0RenameStr Y Z φ) :: Δ) →
      VNC1TreeRecProof L Γ (.bExStr Y t φ :: Δ)
  | comp {L Γ Δ} (Y : Nat) (t : NumTerm) (ψ : SigmaB0Form) (x : Nat)
      (hx : t.maxVar < x) (hY_t : t.hasStrVar Y = false) (hY_ψ : ψ.hasStrVar Y = false) :
      VNC1TreeRecProof L Γ (.bExStr Y t (.bAll x t (.iff (.mem (.var x) Y) ψ)) :: Δ)
  | cutSigmaB0 {L Γ Δ} (φ : SigmaB0Form) :
      VNC1TreeRecProof L Γ (.s0 φ :: Δ) →
      VNC1TreeRecProof L (φ :: Γ) Δ →
      VNC1TreeRecProof L Γ Δ
  | cutSigmaB1 {L Γ Δ} (Y Z : Nat) (t : NumTerm) (φ : SigmaB0Form)
      (hZ_L : ∀ p ∈ L, p.1 ≠ Z ∧ p.2.hasStrVar Z = false)
      (hZ_t : t.hasStrVar Z = false)
      (hZ_Γ : ∀ γ ∈ Γ, γ.hasStrVar Z = false)
      (hZ_Δ : ∀ δ ∈ Δ, δ.hasStrVar Z = false)
      (hZ_φ : Z = Y ∨ φ.hasStrVar Z = false) :
      VNC1TreeRecProof L Γ (.bExStr Y t φ :: Δ) →
      VNC1TreeRecProof ((Z, t) :: L) (sigmaB0RenameStr Y Z φ :: Γ) Δ →
      VNC1TreeRecProof L Γ Δ
  | treeRecAx {L Γ Δ} (spec : TreeRecSpec) (Z : Nat) (hZ : spec.hasStrVar Z = false) :
      VNC1TreeRecProof L Γ (.bExStr Z spec.lenTerm (treeRecForm spec Z) :: Δ)

/-- Canonical alias for Cook–Morioka's `VNC¹ := V⁰ + TreeRec` theory calculus. -/
abbrev VNC1Theory := VNC1TreeRecProof

/-- Syntactic inclusion of `V⁰` (`V0CalcProof`) into Cook–Morioka's `VNC1TreeRecProof`. -/
def v0Calc_to_vnc1TreeRec {L : List (Nat × NumTerm)} {Γ : List SigmaB0Form}
    {Δ : List SigmaB1Form} : V0CalcProof L Γ Δ → VNC1TreeRecProof L Γ Δ
  | .ofV0 p => .ofV0 p
  | .ofV0Ext p => .ofV0Ext p
  | .lenAx X t h => .lenAx X t h
  | .weakLen p π => .weakLen p (v0Calc_to_vnc1TreeRec π)
  | .weakL φ π => .weakL φ (v0Calc_to_vnc1TreeRec π)
  | .weakR δ π => .weakR δ (v0Calc_to_vnc1TreeRec π)
  | .contrL φ π => .contrL φ (v0Calc_to_vnc1TreeRec π)
  | .contrR δ π => .contrR δ (v0Calc_to_vnc1TreeRec π)
  | .exchL φ ψ π => .exchL φ ψ (v0Calc_to_vnc1TreeRec π)
  | .exchR δ₁ δ₂ π => .exchR δ₁ δ₂ (v0Calc_to_vnc1TreeRec π)
  | .exStrR Y t φ F hlen π => .exStrR Y t φ F hlen (v0Calc_to_vnc1TreeRec π)
  | .exStrRename Y Z t φ h π => .exStrRename Y Z t φ h (v0Calc_to_vnc1TreeRec π)
  | .comp Y t ψ x hx hYt hYψ => .comp Y t ψ x hx hYt hYψ
  | .cutSigmaB0 φ p1 p2 => .cutSigmaB0 φ (v0Calc_to_vnc1TreeRec p1) (v0Calc_to_vnc1TreeRec p2)
  | .cutSigmaB1 Y Z t φ hZL hZt hZΓ hZΔ hZφ p1 p2 =>
      .cutSigmaB1 Y Z t φ hZL hZt hZΓ hZΔ hZφ
        (v0Calc_to_vnc1TreeRec p1) (v0Calc_to_vnc1TreeRec p2)
  | .numOnesAx hT .. => by cases hT
  | .bfvAx hT .. => by cases hT
  | .indSigmaB1 hT .. => by cases hT

/-- Compiles any `TreeRecSpec` into an equivalent width-`1` `BFVSpec` (`treeRecToBFVSpec`) with
`sel 0 := (d = 0)` (left child `2 * i`), `sel 1 := (d = 1)` (right child `2 * i + 1`), and
`sel 2..6 := false`. -/
def treeRecToBFVSpec (spec : TreeRecSpec) : BFVSpec where
  mVar := spec.iVar
  jVar := spec.maxNumVar + 1
  dVar := spec.maxNumVar + 2
  vars_distinct := by
    have hi : spec.iVar ≤ spec.maxNumVar :=
      Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)
    omega
  aTerm := spec.aTerm
  wTerm := .one
  aTerm_fresh := by
    have ha : spec.aTerm.maxVar < spec.iVar := spec.aTerm_fresh
    have hi : spec.iVar ≤ spec.maxNumVar :=
      Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)
    omega
  wTerm_fresh := by
    have ha : spec.aTerm.maxVar < spec.iVar := spec.aTerm_fresh
    have hi : spec.iVar ≤ spec.maxNumVar :=
      Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)
    dsimp only [NumTerm.maxVar]; omega
  leaf := spec.leaf
  g0 := spec.g0
  g1 := spec.g1
  g2 := spec.g2
  sel := fun r =>
    if r.val = 0 then .eq (.var (spec.maxNumVar + 2)) .zero
    else if r.val = 1 then .eq (.var (spec.maxNumVar + 2)) .one
    else .const false
  sel_arith := fun r => by
    rcases r with ⟨rv, hrv⟩
    match rv, hrv with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ => rfl
    | _ + 7, hrv => exact (by omega : False).elim

/-- `treeRecToBFVSpec` preserves string-variable freshness. -/
theorem treeRecToBFVSpec_hasStrVar (spec : TreeRecSpec) (Z : Nat)
    (hZ : spec.hasStrVar Z = false) :
    (treeRecToBFVSpec spec).hasStrVar Z = false := by
  obtain ⟨ha, hl, hg0, hg1, hg2⟩ := treeRecSpec_parts spec Z hZ
  dsimp only [BFVSpec.hasStrVar, treeRecToBFVSpec]
  simp only [ha, hl, hg0, hg1, hg2, NumTerm.hasStrVar, Bool.false_or, Bool.or_false]
  rw [List.any_eq_false]
  intro r _
  rcases r with ⟨rv, hrv⟩
  match rv, hrv with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ =>
      simp [SigmaB0Form.hasStrVar, NumTerm.hasStrVar]
  | _ + 7, hrv => exact (by omega : False).elim

private def v0_tap0_flat_iff (spec : TreeRecSpec) (Y i j : Nat)
    (hi : bfvBMax (treeRecToBFVSpec spec) < i) (_hj : bfvBMax (treeRecToBFVSpec spec) < j) :
    V0ExtProof []
      [(bfvTapMJ (treeRecToBFVSpec spec) Y i j 0).iff (.mem (.add (.var i) (.var i)) Y)] := by
  let bSpec := treeRecToBFVSpec spec
  let d := bSpec.dVar
  let d' := bfvDTap bSpec 0
  let twoW : NumTerm := bfvTwoW bSpec
  let childIdx (t : NumTerm) : NumTerm := .add (.mul (.add (.var i) (.var i)) .one) t
  let body (t : NumTerm) : SigmaB0Form :=
    .and (.eq t .zero)
      (.and (.bAll d' t (.neg (.eq (.var d') .zero)))
        (.mem (childIdx t) Y))
  have hbp := bfvBMax_props bSpec
  have hmd : bSpec.mVar ≠ d := bSpec.vars_distinct.2.1
  have hjd : bSpec.jVar ≠ d := bSpec.vars_distinct.2.2
  have hd'm : d' ≠ bSpec.mVar := by dsimp only [d', bfvDTap]; omega
  have hd'j : d' ≠ bSpec.jVar := by dsimp only [d', bfvDTap]; omega
  have hid : d < i := Nat.lt_of_le_of_lt hbp.2.2.1 hi
  have hsel0_raw : bSpec.sel 0 = .eq (.var d) .zero := rfl
  have hsel0 : bfvSubMJ bSpec i j (bSpec.sel 0) = .eq (.var d) .zero := by
    rw [hsel0_raw]
    simp [bfvSubMJ, SigmaB0Form.substNum, SigmaB0Form.freshen, SigmaB0Form.substNumRaw,
      NumTerm.mapVar, NumTerm.substNum, hmd.symm, hjd.symm]
  have hsel0' : bfvSubMJ bSpec i j ((bSpec.sel 0).substNum d (.var d')) = .eq (.var d') .zero := by
    rw [hsel0_raw]
    simp [bfvSubMJ, SigmaB0Form.substNum, SigmaB0Form.freshen, SigmaB0Form.substNumRaw,
      NumTerm.mapVar, NumTerm.substNum, hd'm, hd'j]
  have htap_eq : bfvTapMJ (treeRecToBFVSpec spec) Y i j 0 = .bEx d twoW (body (.var d)) := by
    change bfvTapMJ bSpec Y i j 0 = .bEx d twoW (body (.var d))
    dsimp only [bfvTapMJ, body, twoW, childIdx, d, d']
    rw [hsel0, hsel0']; rfl
  rw [htap_eq]
  have hbody_sh : ∀ t : NumTerm,
      SameArithShapeEnv [] (updateEnv NumTerm.var d t) NumTerm.var (body (.var d)) (body t) := fun t =>
    ⟨fun _ _ _ => by simp [evalSub, updateEnv_same],
     ⟨⟨fun _ _ _ => by simp [evalSub, updateEnv_same],
       fun _ => fun _ _ _ => by simp [evalSub, updateEnv_same]⟩,
      ⟨rfl, fun _ _ _ => by simp [evalSub, childIdx, NumTerm.evalLen, updateEnv, Nat.ne_of_gt hid]⟩⟩⟩
  refine v0IffR (.bEx d twoW (body (.var d))) (.mem (.add (.var i) (.var i)) Y) ?_ ?_
  · refine v0BExElim d twoW (body (.var d)) (fun z => body (.var z))
      (fun z _ => hbody_sh (.var z)) fun z _ => ?_
    refine v0W (Γ := [body (.var z)]) (Δ := [.mem (.add (.var i) (.var i)) Y])
      (v0AndL (.eq (.var z) .zero) _
        (v0W (Γ := [.and (.bAll d' (.var z) (.neg (.eq (.var d') .zero))) (.mem (childIdx (.var z)) Y),
            .eq (.var z) .zero]) (Δ := [.mem (.add (.var i) (.var i)) Y])
          (v0AndL _ _ ?_) (by cmm) (by cmm))) (by cmm) (by cmm)
    exact v0Cut1 (.eq (childIdx (.var z)) (.add (.var i) (.var i)))
      (v0Arith1 (.eq (.var z) .zero) (.eq (childIdx (.var z)) (.add (.var i) (.var i)))
        rfl rfl (fun ρ L h => by
          dsimp only [satArithAtomP, childIdx, NumTerm.evalLen] at h ⊢; omega)
        (by cmm) (by cmm))
      (v0W (.basicMemCong (childIdx (.var z)) (.add (.var i) (.var i)) Y) (by cmm) (by cmm))
  · refine v0BExWit d twoW .zero (body (.var d)) (body .zero) (hbody_sh .zero)
      (v0W (v0ArithTrue (.lt .zero twoW) rfl fun _ _ => rfl) (by cmm) (by cmm)) ?_
    refine .andR _ _
      (v0W (v0ArithTrue (.eq .zero .zero) rfl fun _ _ => rfl) (by cmm) (by cmm))
      (.andR _ _ ?_ ?_)
    · exact v0BAllIntro d' .zero (.neg (.eq (.var d') .zero)) (fun u => .neg (.eq (.var u) .zero))
        (fun u _ => fun _ _ _ => by simp [evalSub, updateEnv_same])
        fun u _ => v0W (v0ArithFalse (.lt (.var u) .zero) rfl fun _ _ => rfl) (by cmm) (by cmm)
    · exact v0Cut1 (.eq (.add (.var i) (.var i)) (childIdx .zero))
        (v0W (v0ArithTrue (.eq (.add (.var i) (.var i)) (childIdx .zero)) rfl fun ρ L => by
          dsimp only [satArithAtom, childIdx, NumTerm.evalLen]; exact decide_eq_true (by omega))
          (by cmm) (by cmm))
        (v0W (.basicMemCong (.add (.var i) (.var i)) (childIdx .zero) Y) (by cmm) (by cmm))

private def v0_tap1_flat_iff (spec : TreeRecSpec) (Y i j : Nat)
    (hi : bfvBMax (treeRecToBFVSpec spec) < i) (_hj : bfvBMax (treeRecToBFVSpec spec) < j) :
    V0ExtProof []
      [(bfvTapMJ (treeRecToBFVSpec spec) Y i j 1).iff (.mem (.add (.add (.var i) (.var i)) .one) Y)] := by
  let bSpec := treeRecToBFVSpec spec
  let d := bSpec.dVar
  let d' := bfvDTap bSpec 1
  let twoW : NumTerm := bfvTwoW bSpec
  let childIdx (t : NumTerm) : NumTerm := .add (.mul (.add (.var i) (.var i)) .one) t
  let body (t : NumTerm) : SigmaB0Form :=
    .and (.eq t .one)
      (.and (.bAll d' t (.neg (.eq (.var d') .one)))
        (.mem (childIdx t) Y))
  have hbp := bfvBMax_props bSpec
  have hmd : bSpec.mVar ≠ d := bSpec.vars_distinct.2.1
  have hjd : bSpec.jVar ≠ d := bSpec.vars_distinct.2.2
  have hd'm : d' ≠ bSpec.mVar := by dsimp only [d', bfvDTap]; omega
  have hd'j : d' ≠ bSpec.jVar := by dsimp only [d', bfvDTap]; omega
  have hid : d < i := Nat.lt_of_le_of_lt hbp.2.2.1 hi
  have hsel1_raw : bSpec.sel 1 = .eq (.var d) .one := rfl
  have hsel1 : bfvSubMJ bSpec i j (bSpec.sel 1) = .eq (.var d) .one := by
    rw [hsel1_raw]
    simp [bfvSubMJ, SigmaB0Form.substNum, SigmaB0Form.freshen, SigmaB0Form.substNumRaw,
      NumTerm.mapVar, NumTerm.substNum, hmd.symm, hjd.symm]
  have hsel1' : bfvSubMJ bSpec i j ((bSpec.sel 1).substNum d (.var d')) = .eq (.var d') .one := by
    rw [hsel1_raw]
    simp [bfvSubMJ, SigmaB0Form.substNum, SigmaB0Form.freshen, SigmaB0Form.substNumRaw,
      NumTerm.mapVar, NumTerm.substNum, hd'm, hd'j]
  have htap_eq : bfvTapMJ (treeRecToBFVSpec spec) Y i j 1 = .bEx d twoW (body (.var d)) := by
    change bfvTapMJ bSpec Y i j 1 = .bEx d twoW (body (.var d))
    dsimp only [bfvTapMJ, body, twoW, childIdx, d, d']
    rw [hsel1, hsel1']; rfl
  rw [htap_eq]
  have hbody_sh : ∀ t : NumTerm,
      SameArithShapeEnv [] (updateEnv NumTerm.var d t) NumTerm.var (body (.var d)) (body t) := fun t =>
    ⟨fun _ _ _ => by simp [evalSub, updateEnv_same],
     ⟨⟨fun _ _ _ => by simp [evalSub, updateEnv_same],
       fun _ => fun _ _ _ => by simp [evalSub, updateEnv_same]⟩,
      ⟨rfl, fun _ _ _ => by simp [evalSub, childIdx, NumTerm.evalLen, updateEnv, Nat.ne_of_gt hid]⟩⟩⟩
  refine v0IffR (.bEx d twoW (body (.var d))) (.mem (.add (.add (.var i) (.var i)) .one) Y) ?_ ?_
  · refine v0BExElim d twoW (body (.var d)) (fun z => body (.var z))
      (fun z _ => hbody_sh (.var z)) fun z _ => ?_
    refine v0W (Γ := [body (.var z)]) (Δ := [.mem (.add (.add (.var i) (.var i)) .one) Y])
      (v0AndL (.eq (.var z) .one) _
        (v0W (Γ := [.and (.bAll d' (.var z) (.neg (.eq (.var d') .one))) (.mem (childIdx (.var z)) Y),
            .eq (.var z) .one]) (Δ := [.mem (.add (.add (.var i) (.var i)) .one) Y])
          (v0AndL _ _ ?_) (by cmm) (by cmm))) (by cmm) (by cmm)
    exact v0Cut1 (.eq (childIdx (.var z)) (.add (.add (.var i) (.var i)) .one))
      (v0Arith1 (.eq (.var z) .one) (.eq (childIdx (.var z)) (.add (.add (.var i) (.var i)) .one))
        rfl rfl (fun ρ L h => by
          dsimp only [satArithAtomP, childIdx, NumTerm.evalLen] at h ⊢; omega)
        (by cmm) (by cmm))
      (v0W (.basicMemCong (childIdx (.var z)) (.add (.add (.var i) (.var i)) .one) Y)
        (by cmm) (by cmm))
  · refine v0BExWit d twoW .one (body (.var d)) (body .one) (hbody_sh .one)
      (v0W (v0ArithTrue (.lt .one twoW) rfl fun _ _ => rfl) (by cmm) (by cmm)) ?_
    refine .andR _ _
      (v0W (v0ArithTrue (.eq .one .one) rfl fun _ _ => rfl) (by cmm) (by cmm))
      (.andR _ _ ?_ ?_)
    · exact v0BAllIntro d' .one (.neg (.eq (.var d') .one)) (fun u => .neg (.eq (.var u) .one))
        (fun u _ => fun _ _ _ => by simp [evalSub, updateEnv_same])
        fun u _ => .negR _ (v0ArithBot2 (.lt (.var u) .one) (.eq (.var u) .one) rfl rfl
          (fun ρ L h1 h2 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2; omega)
          (by cmm) (by cmm))
    · exact v0Cut1 (.eq (.add (.add (.var i) (.var i)) .one) (childIdx .one))
        (v0W (v0ArithTrue (.eq (.add (.add (.var i) (.var i)) .one) (childIdx .one)) rfl fun ρ L => by
          dsimp only [satArithAtom, childIdx, NumTerm.evalLen]; exact decide_eq_true (by omega))
          (by cmm) (by cmm))
        (v0W (.basicMemCong (.add (.add (.var i) (.var i)) .one) (childIdx .one) Y)
          (by cmm) (by cmm))

private def v0_tapFalse_neg (spec : TreeRecSpec) (Y i j : Nat) (r : Fin 7) (hr : 2 ≤ r.val)
    (hi : bfvBMax (treeRecToBFVSpec spec) < i) (_hj : bfvBMax (treeRecToBFVSpec spec) < j) :
    V0ExtProof [bfvTapMJ (treeRecToBFVSpec spec) Y i j r] [] := by
  let bSpec := treeRecToBFVSpec spec
  let d := bSpec.dVar
  let d' := bfvDTap bSpec r
  let twoW : NumTerm := bfvTwoW bSpec
  let childIdx (t : NumTerm) : NumTerm := .add (.mul (.add (.var i) (.var i)) .one) t
  have hbp := bfvBMax_props bSpec
  have hid : d < i := Nat.lt_of_le_of_lt hbp.2.2.1 hi
  have hselF : bSpec.sel r = .const false := by
    dsimp only [bSpec, treeRecToBFVSpec]
    have h0 : r.val ≠ 0 := by omega
    have h1 : r.val ≠ 1 := by omega
    simp [h0, h1]
  have htap_eq : bfvTapMJ (treeRecToBFVSpec spec) Y i j r =
      .bEx d twoW (.and (.const false) (.and (.bAll d' (.var d) (.neg (.const false)))
        (.mem (childIdx (.var d)) Y))) := by
    change bfvTapMJ bSpec Y i j r = _
    dsimp only [bfvTapMJ, twoW, childIdx, d, d']
    rw [hselF]; rfl
  rw [htap_eq]
  let body (t : NumTerm) : SigmaB0Form :=
    .and (.const false)
      (.and (.bAll d' t (.neg (.const false)))
        (.mem (childIdx t) Y))
  exact v0BExElim d twoW (body (.var d)) (fun z => body (.var z))
    (fun z _ =>
      ⟨rfl, ⟨⟨fun _ _ _ => by simp [evalSub, updateEnv_same], fun _ => rfl⟩,
        ⟨rfl, fun _ _ _ => by simp [evalSub, childIdx, NumTerm.evalLen, updateEnv, Nat.ne_of_gt hid]⟩⟩⟩)
    fun z _ => v0W (Γ := [body (.var z)]) (Δ := [])
      (v0AndL _ _ (v0W (.ofV0 .constFalseL) (by cmm) (by cmm))) (by cmm) (by cmm)

private def v0_bfvGate_zeroTail_congr (g0 g1 g2 l r t0 t1 t2 t3 t4 t5 t6 : SigmaB0Form) :
    V0ExtProof [t0.iff l, t1.iff r]
      [t2, t3, t4, t5, t6,
        (bfvGateForm g0 g1 g2 t0 t1 t2 t3 t4 t5 t6).iff
        (bfvGateForm g0 g1 g2 l r (.const false) (.const false) (.const false) (.const false)
          (.const false))] := by
  let s1 := (t0.xorForm t1).xorForm t2
  let m1 := majForm t4 t5 t6
  let s1' := (l.xorForm r).xorForm (.const false)
  let m1' := majForm (.const false) (.const false) (.const false)
  have hm1_iff : V0ExtProof [] [t4, t5, t6, m1.iff m1'] := by
    have htt := buildV0ExtTT (v0EnvOf [t4, t5, t6]) 3 []
      [.atom 0, .atom 1, .atom 2,
       .iff (.majS (.atom 0) (.atom 1) (.atom 2)) (.majS (.const false) (.const false) (.const false))]
      (by decide)
    simpa only [List.map, PropSchema.toSigmaB0, v0EnvOf, m1, m1'] using htt
  have hs1_iff : V0ExtProof [t0.iff l, t1.iff r] [t2, s1.iff s1'] := by
    have htt := buildV0ExtTT (v0EnvOf [t0, t1, t2, l, r]) 5
      [.iff (.atom 0) (.atom 3), .iff (.atom 1) (.atom 4)]
      [.atom 2,
       .iff (.xorS (.xorS (.atom 0) (.atom 1)) (.atom 2))
            (.xorS (.xorS (.atom 3) (.atom 4)) (.const false))] (by decide)
    simpa only [List.map, PropSchema.toSigmaB0, v0EnvOf, s1, s1'] using htt
  have hmain : V0ExtProof [t0.iff l, t1.iff r, s1.iff s1', m1.iff m1']
      [t3,
        (bfvGateForm g0 g1 g2 t0 t1 t2 t3 t4 t5 t6).iff
        (bfvGateForm g0 g1 g2 l r (.const false) (.const false) (.const false) (.const false)
          (.const false))] := by
    -- Split on `g2` (`hi` vs `lo`), keeping each truth table tiny (`≤ 7` atoms).
    refine v0CaseSplit g2 ?_ ?_
    · -- `g2 = true`: `bfvGateForm` reduces to `hi` via clean 3-atom ITE reductions
      let loA := bfvGateForm g0 g1 g2 t0 t1 t2 t3 t4 t5 t6
      let loB := bfvGateForm g0 g1 g2 l r (.const false) (.const false) (.const false)
        (.const false) (.const false)
      let iteS (b t f : PropSchema) : PropSchema := .or (.and b t) (.and (.neg b) f)
      let hi1_t := (iteS (.atom 0) (.const false) (.atom 1)).toSigmaB0 (v0EnvOf [g0, t0])
      let hi1_f := (iteS (.atom 0) (.const false) (.atom 1)).toSigmaB0 (v0EnvOf [g0, l])
      let hi0t := (iteS (.atom 0) (.majS (.atom 1) (.atom 2) (.atom 3))
        (.xorS (.xorS (.atom 1) (.atom 2)) (.atom 3))).toSigmaB0 (v0EnvOf [g0, s1, m1, t3])
      let hi0f := (iteS (.atom 0) (.majS (.atom 1) (.atom 2) (.const false))
        (.xorS (.xorS (.atom 1) (.atom 2)) (.const false))).toSigmaB0 (v0EnvOf [g0, s1', m1'])
      let hiA := (iteS (.atom 0) (.atom 1) (.atom 2)).toSigmaB0 (v0EnvOf [g1, hi1_t, hi0t])
      let hiB := (iteS (.atom 0) (.atom 1) (.atom 2)).toSigmaB0 (v0EnvOf [g1, hi1_f, hi0f])
      let lo_t := (iteS (.atom 1) (iteS (.atom 0) (.xorS (.atom 2) (.atom 3)) (.neg (.atom 2)))
        (iteS (.atom 0) (.or (.atom 2) (.atom 3)) (.and (.atom 2) (.atom 3)))).toSigmaB0
        (v0EnvOf [g0, g1, t0, t1])
      let lo_f := (iteS (.atom 1) (iteS (.atom 0) (.xorS (.atom 2) (.atom 3)) (.neg (.atom 2)))
        (iteS (.atom 0) (.or (.atom 2) (.atom 3)) (.and (.atom 2) (.atom 3)))).toSigmaB0
        (v0EnvOf [g0, g1, l, r])
      have hloA_eq : loA = .or (.and g2 hiA) (.and (.neg g2) lo_t) := rfl
      have hloB_eq : loB = .or (.and g2 hiB) (.and (.neg g2) lo_f) := rfl
      have hredA1 : V0ExtProof [g2] [loA.iff hiA] := by
        rw [hloA_eq]
        have htt := buildV0ExtTT (v0EnvOf [g2, hiA, lo_t]) 3 [.atom 0]
          [.iff (.or (.and (.atom 0) (.atom 1)) (.and (.neg (.atom 0)) (.atom 2))) (.atom 1)]
          (by decide)
        exact v0W htt (by cmm) (by cmm)
      have hredB1 : V0ExtProof [g2] [loB.iff hiB] := by
        rw [hloB_eq]
        have htt := buildV0ExtTT (v0EnvOf [g2, hiB, lo_f]) 3 [.atom 0]
          [.iff (.or (.and (.atom 0) (.atom 1)) (.and (.neg (.atom 0)) (.atom 2))) (.atom 1)]
          (by decide)
        exact v0W htt (by cmm) (by cmm)
      refine v0CaseSplit g1 ?_ ?_
      · have hredA2 : V0ExtProof [g1] [hiA.iff hi1_t] :=
          v0W (buildV0ExtTT (v0EnvOf [g1, hi1_t, hi0t]) 3 [.atom 0]
            [.iff (.or (.and (.atom 0) (.atom 1)) (.and (.neg (.atom 0)) (.atom 2))) (.atom 1)]
            (by decide)) (by cmm) (by cmm)
        have hredB2 : V0ExtProof [g1] [hiB.iff hi1_f] :=
          v0W (buildV0ExtTT (v0EnvOf [g1, hi1_f, hi0f]) 3 [.atom 0]
            [.iff (.or (.and (.atom 0) (.atom 1)) (.and (.neg (.atom 0)) (.atom 2))) (.atom 1)]
            (by decide)) (by cmm) (by cmm)
        have hhi1_eq : V0ExtProof [t0.iff l] [hi1_t.iff hi1_f] :=
          v0W (buildV0ExtTT (v0EnvOf [g0, t0, l]) 3 [.iff (.atom 1) (.atom 2)]
            [.iff (iteS (.atom 0) (.const false) (.atom 1))
                  (iteS (.atom 0) (.const false) (.atom 2))] (by decide)) (by cmm) (by cmm)
        exact v0Cut1 (loA.iff hiA) (v0W hredA1 (by cmm) (by cmm))
          (v0Cut1 (loB.iff hiB) (v0W hredB1 (by cmm) (by cmm))
            (v0Cut1 (hiA.iff hi1_t) (v0W hredA2 (by cmm) (by cmm))
              (v0Cut1 (hiB.iff hi1_f) (v0W hredB2 (by cmm) (by cmm))
                (v0Cut1 (hi1_t.iff hi1_f) (v0W hhi1_eq (by cmm) (by cmm))
                  (v0W (buildV0ExtTT (v0EnvOf [loA, hiA, hi1_t, hi1_f, hiB, loB]) 6
                    [.iff (.atom 0) (.atom 1), .iff (.atom 1) (.atom 2),
                     .iff (.atom 2) (.atom 3), .iff (.atom 4) (.atom 3),
                     .iff (.atom 5) (.atom 4)] [.iff (.atom 0) (.atom 5)] (by decide))
                    (by cmm) (by cmm))))))
      · have hredA2 : V0ExtProof [.neg g1] [hiA.iff hi0t] :=
          v0W (buildV0ExtTT (v0EnvOf [g1, hi1_t, hi0t]) 3 [.neg (.atom 0)]
            [.iff (.or (.and (.atom 0) (.atom 1)) (.and (.neg (.atom 0)) (.atom 2))) (.atom 2)]
            (by decide)) (by cmm) (by cmm)
        have hredB2 : V0ExtProof [.neg g1] [hiB.iff hi0f] :=
          v0W (buildV0ExtTT (v0EnvOf [g1, hi1_f, hi0f]) 3 [.neg (.atom 0)]
            [.iff (.or (.and (.atom 0) (.atom 1)) (.and (.neg (.atom 0)) (.atom 2))) (.atom 2)]
            (by decide)) (by cmm) (by cmm)
        have hhi0_eq : V0ExtProof [s1.iff s1', m1.iff m1'] [t3, hi0t.iff hi0f] :=
          v0W (buildV0ExtTT (v0EnvOf [g0, s1, s1', m1, m1', t3]) 6
            [.iff (.atom 1) (.atom 2), .iff (.atom 3) (.atom 4)]
            [.atom 5, .iff
              (iteS (.atom 0) (.majS (.atom 1) (.atom 3) (.atom 5))
                (.xorS (.xorS (.atom 1) (.atom 3)) (.atom 5)))
              (iteS (.atom 0) (.majS (.atom 2) (.atom 4) (.const false))
                (.xorS (.xorS (.atom 2) (.atom 4)) (.const false)))] (by decide)) (by cmm) (by cmm)
        exact v0Cut1 (loA.iff hiA) (v0W hredA1 (by cmm) (by cmm))
          (v0Cut1 (loB.iff hiB) (v0W hredB1 (by cmm) (by cmm))
            (v0Cut1 (hiA.iff hi0t) (v0W hredA2 (by cmm) (by cmm))
              (v0Cut1 (hiB.iff hi0f) (v0W hredB2 (by cmm) (by cmm))
                (.cut (hi0t.iff hi0f) (v0W hhi0_eq (by cmm) (by cmm))
                  (v0W (buildV0ExtTT (v0EnvOf [loA, hiA, hi0t, hi0f, hiB, loB]) 6
                    [.iff (.atom 0) (.atom 1), .iff (.atom 1) (.atom 2),
                     .iff (.atom 2) (.atom 3), .iff (.atom 4) (.atom 3),
                     .iff (.atom 5) (.atom 4)] [.iff (.atom 0) (.atom 5)] (by decide))
                    (by cmm) (by cmm))))))
    · -- `g2 = false`: reduces to `lo`, depending only on `(g0, g1, t0, t1, l, r)` (6 atoms!)
      let loA := bfvGateForm g0 g1 g2 t0 t1 t2 t3 t4 t5 t6
      let loB := bfvGateForm g0 g1 g2 l r (.const false) (.const false) (.const false)
        (.const false) (.const false)
      let iteS (b t f : PropSchema) : PropSchema := .or (.and b t) (.and (.neg b) f)
      let lo_t := (iteS (.atom 1) (iteS (.atom 0) (.xorS (.atom 2) (.atom 3)) (.neg (.atom 2)))
        (iteS (.atom 0) (.or (.atom 2) (.atom 3)) (.and (.atom 2) (.atom 3)))).toSigmaB0
        (v0EnvOf [g0, g1, t0, t1])
      let lo_f := (iteS (.atom 1) (iteS (.atom 0) (.xorS (.atom 2) (.atom 3)) (.neg (.atom 2)))
        (iteS (.atom 0) (.or (.atom 2) (.atom 3)) (.and (.atom 2) (.atom 3)))).toSigmaB0
        (v0EnvOf [g0, g1, l, r])
      let hiA := (iteS (.atom 1) (iteS (.atom 0) (.const false) (.atom 2))
        (iteS (.atom 0) (.majS (.atom 3) (.atom 4) (.atom 5))
          (.xorS (.xorS (.atom 3) (.atom 4)) (.atom 5)))).toSigmaB0 (v0EnvOf [g0, g1, t0, s1, m1, t3])
      let hiB := (iteS (.atom 1) (iteS (.atom 0) (.const false) (.atom 2))
        (iteS (.atom 0) (.majS (.atom 3) (.atom 4) (.const false))
          (.xorS (.xorS (.atom 3) (.atom 4)) (.const false)))).toSigmaB0 (v0EnvOf [g0, g1, l, s1', m1'])
      have hloA_eq : loA = .or (.and g2 hiA) (.and (.neg g2) lo_t) := rfl
      have hloB_eq : loB = .or (.and g2 hiB) (.and (.neg g2) lo_f) := rfl
      have hredA : V0ExtProof [.neg g2] [loA.iff lo_t] := by
        rw [hloA_eq]
        exact v0W (buildV0ExtTT (v0EnvOf [g2, hiA, lo_t]) 3 [.neg (.atom 0)]
          [.iff (.or (.and (.atom 0) (.atom 1)) (.and (.neg (.atom 0)) (.atom 2))) (.atom 2)]
          (by decide)) (by cmm) (by cmm)
      have hredB : V0ExtProof [.neg g2] [loB.iff lo_f] := by
        rw [hloB_eq]
        exact v0W (buildV0ExtTT (v0EnvOf [g2, hiB, lo_f]) 3 [.neg (.atom 0)]
          [.iff (.or (.and (.atom 0) (.atom 1)) (.and (.neg (.atom 0)) (.atom 2))) (.atom 2)]
          (by decide)) (by cmm) (by cmm)
      have hlo_eq : V0ExtProof [t0.iff l, t1.iff r] [lo_t.iff lo_f] :=
        v0W (buildV0ExtTT (v0EnvOf [g0, g1, t0, t1, l, r]) 6
          [.iff (.atom 2) (.atom 4), .iff (.atom 3) (.atom 5)]
          [.iff
            (iteS (.atom 1) (iteS (.atom 0) (.xorS (.atom 2) (.atom 3)) (.neg (.atom 2)))
              (iteS (.atom 0) (.or (.atom 2) (.atom 3)) (.and (.atom 2) (.atom 3))))
            (iteS (.atom 1) (iteS (.atom 0) (.xorS (.atom 4) (.atom 5)) (.neg (.atom 4)))
              (iteS (.atom 0) (.or (.atom 4) (.atom 5)) (.and (.atom 4) (.atom 5))))] (by decide))
          (by cmm) (by cmm)
      exact v0Cut1 (loA.iff lo_t) (v0W hredA (by cmm) (by cmm))
        (v0Cut1 (loB.iff lo_f) (v0W hredB (by cmm) (by cmm))
          (v0Cut1 (lo_t.iff lo_f) (v0W hlo_eq (by cmm) (by cmm))
            (v0W (buildV0ExtTT (v0EnvOf [loA, lo_t, lo_f, loB]) 4
              [.iff (.atom 0) (.atom 1), .iff (.atom 1) (.atom 2), .iff (.atom 3) (.atom 2)]
              [.iff (.atom 0) (.atom 3)] (by decide)) (by cmm) (by cmm))))
  exact .cut (s1.iff s1') (v0W hs1_iff (by cmm) (by cmm))
    (.cut (m1.iff m1') (v0W hm1_iff (by cmm) (by cmm)) (v0W hmain (by cmm) (by cmm)))

/-- Syntactic `V⁰` derivation: any witness `Y` satisfying `bfvForm (treeRecToBFVSpec spec) Y`
satisfies Cook–Morioka's `treeRecForm spec Y`. -/
def v0_treeRecForm_of_bfvForm (spec : TreeRecSpec) (Y : Nat) :
    V0ExtProof [bfvForm (treeRecToBFVSpec spec) Y] [treeRecForm spec Y] := by
  let bSpec := treeRecToBFVSpec spec
  let guardB : SigmaB0Form := .eq (.var (bfvBMax bSpec + 1)) (.var (bfvBMax bSpec + 1))
  refine v0Cut1 guardB
    (v0W (v0ArithTrue guardB rfl fun _ _ => by simp [satArithAtom, guardB]) (by cmm) (by cmm)) ?_
  refine v0BAllIntro spec.iVar spec.lenTerm (treeRecClause spec Y)
    (fun i => treeRecClauseAt spec Y (.var i))
    (fun i _ => treeRecClause_shape spec Y (.var i)) fun i hi => ?_
  have hi_b : bfvBMax bSpec < i := by
    have h1 := lt_of_bQuant_fresh hi
    dsimp only [listMaxVar, guardB, SigmaB0Form.maxVar, NumTerm.maxVar] at h1
    omega
  refine v0LetVar .zero (max (bfvBMax bSpec) i) fun j hj => ?_
  have hj_b : bfvBMax bSpec < j := by omega
  have hj_lt : V0ExtProof [.eq (.var j) .zero] [.lt (.var j) bSpec.wTerm] :=
    v0Arith1 (.eq (.var j) .zero) (.lt (.var j) .one) rfl rfl
      (fun ρ L h => by dsimp only [satArithAtomP, NumTerm.evalLen] at h ⊢; omega) (by cmm) (by cmm)
  have hbfv := bfvUseForm bSpec Y i j hi_b hj_b
  have hcell_eq : V0ExtProof [.eq (.var j) .zero]
      [.eq (.add (.mul (.var i) .one) (.var j)) (.var i)] :=
    v0Arith1 (.eq (.var j) .zero) (.eq (.add (.mul (.var i) .one) (.var j)) (.var i)) rfl rfl
      (fun ρ L h => by dsimp only [satArithAtomP, NumTerm.evalLen] at h ⊢; omega) (by cmm) (by cmm)
  have hcell_iff : V0ExtProof [.eq (.var j) .zero]
      [(SigmaB0Form.mem (.add (.mul (.var i) .one) (.var j)) Y).iff (.mem (.var i) Y)] :=
    v0Cut1 (.eq (.add (.mul (.var i) .one) (.var j)) (.var i)) hcell_eq
      (v0W (v0_memCong_iff _ _ Y) (by cmm) (by cmm))
  have hnoJ : ∀ (φ : SigmaB0Form), φ.maxVar < bSpec.jVar →
      V0ExtProof [(φ.substNum bSpec.mVar (.var i)).substNum bSpec.jVar (.var j)]
        [φ.substNum spec.iVar (.var i)] ×
      V0ExtProof [φ.substNum spec.iVar (.var i)]
        [(φ.substNum bSpec.mVar (.var i)).substNum bSpec.jVar (.var j)] := by
    intro φ hφ
    have hji : bSpec.jVar < i := Nat.lt_of_le_of_lt (bfvBMax_props bSpec).2.1 hi_b
    have hfree : cmHasFreeNumVar bSpec.jVar (φ.substNum spec.iVar (.var i)) = false := by
      dsimp only [SigmaB0Form.substNum]
      have hs : cmNumTermHasVar bSpec.jVar (.var i) = false := by
        simp [cmNumTermHasVar, show i ≠ bSpec.jVar by omega]
      exact cm_hasFreeNumVar_substNumRaw bSpec.jVar spec.iVar (.var i) hs _
        (cm_hasFreeNumVar_freshen bSpec.jVar φ id (max φ.maxVar (NumTerm.var i).maxVar + 1)
          (by dsimp only [NumTerm.maxVar]; omega) (fun _ hz => hz)
          (cm_hasFreeNumVar_false_of_gt bSpec.jVar φ hφ))
    exact v0SubstShape bSpec.jVar (.var j) (φ.substNum spec.iVar (.var i))
      (φ.substNum spec.iVar (.var i))
      (cm_sameShape_of_noFreeVar bSpec.jVar (φ.substNum spec.iVar (.var i))
        (updateEnv NumTerm.var bSpec.jVar (.var j)) NumTerm.var
        (fun y hy _ _ => by simp [evalSub, NumTerm.evalLen, updateEnv_ne _ _ hy]) hfree)
  have hleaf_lt : spec.leaf.maxVar < bSpec.jVar := by
    dsimp only [bSpec, treeRecToBFVSpec, TreeRecSpec.maxNumVar]; omega
  have hg0_lt : spec.g0.maxVar < bSpec.jVar := by
    dsimp only [bSpec, treeRecToBFVSpec, TreeRecSpec.maxNumVar]; omega
  have hg1_lt : spec.g1.maxVar < bSpec.jVar := by
    dsimp only [bSpec, treeRecToBFVSpec, TreeRecSpec.maxNumVar]; omega
  have hg2_lt : spec.g2.maxVar < bSpec.jVar := by
    dsimp only [bSpec, treeRecToBFVSpec, TreeRecSpec.maxNumVar]; omega
  have hleaf_iff : V0ExtProof []
      [(bfvSubMJ bSpec i j spec.leaf).iff (spec.leaf.substNum spec.iVar (.var i))] :=
    v0IffR _ _ (hnoJ spec.leaf hleaf_lt).1 (hnoJ spec.leaf hleaf_lt).2
  have hg0_iff : V0ExtProof []
      [(bfvSubMJ bSpec i j spec.g0).iff (spec.g0.substNum spec.iVar (.var i))] :=
    v0IffR _ _ (hnoJ spec.g0 hg0_lt).1 (hnoJ spec.g0 hg0_lt).2
  have hg1_iff : V0ExtProof []
      [(bfvSubMJ bSpec i j spec.g1).iff (spec.g1.substNum spec.iVar (.var i))] :=
    v0IffR _ _ (hnoJ spec.g1 hg1_lt).1 (hnoJ spec.g1 hg1_lt).2
  have hg2_iff : V0ExtProof []
      [(bfvSubMJ bSpec i j spec.g2).iff (spec.g2.substNum spec.iVar (.var i))] :=
    v0IffR _ _ (hnoJ spec.g2 hg2_lt).1 (hnoJ spec.g2 hg2_lt).2
  let tap (r : Fin 7) := bfvTapMJ bSpec Y i j r
  let g0' := bfvSubMJ bSpec i j spec.g0
  let g1' := bfvSubMJ bSpec i j spec.g1
  let g2' := bfvSubMJ bSpec i j spec.g2
  let g0i := spec.g0.substNum spec.iVar (.var i)
  let g1i := spec.g1.substNum spec.iVar (.var i)
  let g2i := spec.g2.substNum spec.iVar (.var i)
  let midGate := bfvGateForm g0i g1i g2i (tap 0) (tap 1) (tap 2) (tap 3) (tap 4) (tap 5) (tap 6)
  have hbfvNode_eq : bfvNodeMJ bSpec Y i j =
      bfvGateForm g0' g1' g2' (tap 0) (tap 1) (tap 2) (tap 3) (tap 4) (tap 5) (tap 6) := rfl
  have hg_congr : V0ExtProof [] [(bfvNodeMJ bSpec Y i j).iff midGate] := by
    rw [hbfvNode_eq]
    have hgate_op_congr : ∀ (a0 a1 a2 b0 b1 b2 : SigmaB0Form),
        V0ExtProof [a0.iff b0, a1.iff b1, a2.iff b2]
          [(bfvGateForm a0 a1 a2 (tap 0) (tap 1) (tap 2) (tap 3) (tap 4) (tap 5) (tap 6)).iff
           (bfvGateForm b0 b1 b2 (tap 0) (tap 1) (tap 2) (tap 3) (tap 4) (tap 5) (tap 6))] := by
      intro a0 a1 a2 b0 b1 b2
      let s1 := ((tap 0).xorForm (tap 1)).xorForm (tap 2)
      let m1 := majForm (tap 4) (tap 5) (tap 6)
      let c_and := (tap 0).and (tap 1)
      let c_or := (tap 0).or (tap 1)
      let c_neg := (tap 0).neg
      let c_xor := (tap 0).xorForm (tap 1)
      let c_hi0t := majForm s1 m1 (tap 3)
      let c_hi0f := (s1.xorForm m1).xorForm (tap 3)
      let iteS (b t f : PropSchema) : PropSchema := .or (.and b t) (.and (.neg b) f)
      -- Split on `a2`, `a1`, `a0` (3 splits -> 8 tiny 3-atom proofs!)
      refine v0CaseSplit a2 ?_ ?_
      · have hb2 : V0ExtProof [a2, a2.iff b2] [b2] :=
          v0W (buildV0ExtTT (v0EnvOf [a2, b2]) 2 [.atom 0, .iff (.atom 0) (.atom 1)] [.atom 1]
            (by decide)) (by cmm) (by cmm)
        refine v0CaseSplit a1 ?_ ?_
        · have hb1 : V0ExtProof [a1, a1.iff b1] [b1] :=
            v0W (buildV0ExtTT (v0EnvOf [a1, b1]) 2 [.atom 0, .iff (.atom 0) (.atom 1)] [.atom 1]
              (by decide)) (by cmm) (by cmm)
          -- `a2 = b2 = true, a1 = b1 = true`: reduces to `ite a0 false (tap 0)` vs `ite b0 false (tap 0)`
          let fA := bfvGateForm a0 a1 a2 (tap 0) (tap 1) (tap 2) (tap 3) (tap 4) (tap 5) (tap 6)
          let fB := bfvGateForm b0 b1 b2 (tap 0) (tap 1) (tap 2) (tap 3) (tap 4) (tap 5) (tap 6)
          let hi1A := (iteS (.atom 0) (.const false) (.atom 1)).toSigmaB0 (v0EnvOf [a0, tap 0])
          let hi1B := (iteS (.atom 0) (.const false) (.atom 1)).toSigmaB0 (v0EnvOf [b0, tap 0])
          let hi0A := (iteS (.atom 0) (.atom 1) (.atom 2)).toSigmaB0 (v0EnvOf [a0, c_hi0t, c_hi0f])
          let hi0B := (iteS (.atom 0) (.atom 1) (.atom 2)).toSigmaB0 (v0EnvOf [b0, c_hi0t, c_hi0f])
          let loA := (iteS (.atom 1) (iteS (.atom 0) (.atom 2) (.atom 3))
            (iteS (.atom 0) (.atom 4) (.atom 5))).toSigmaB0 (v0EnvOf [a0, a1, c_xor, c_neg, c_or, c_and])
          let loB := (iteS (.atom 1) (iteS (.atom 0) (.atom 2) (.atom 3))
            (iteS (.atom 0) (.atom 4) (.atom 5))).toSigmaB0 (v0EnvOf [b0, b1, c_xor, c_neg, c_or, c_and])
          have h1 : V0ExtProof [a2, a1] [fA.iff hi1A] :=
            v0W (buildV0ExtTT (v0EnvOf [a2, a1, hi1A, hi0A, loA]) 5 [.atom 0, .atom 1]
              [.iff (iteS (.atom 0) (iteS (.atom 1) (.atom 2) (.atom 3)) (.atom 4)) (.atom 2)]
              (by decide)) (by cmm) (by cmm)
          have h2 : V0ExtProof [b2, b1] [fB.iff hi1B] :=
            v0W (buildV0ExtTT (v0EnvOf [b2, b1, hi1B, hi0B, loB]) 5 [.atom 0, .atom 1]
              [.iff (iteS (.atom 0) (iteS (.atom 1) (.atom 2) (.atom 3)) (.atom 4)) (.atom 2)]
              (by decide)) (by cmm) (by cmm)
          have h3 : V0ExtProof [a0.iff b0] [hi1A.iff hi1B] :=
            v0W (buildV0ExtTT (v0EnvOf [a0, b0, tap 0]) 3 [.iff (.atom 0) (.atom 1)]
              [.iff (iteS (.atom 0) (.const false) (.atom 2)) (iteS (.atom 1) (.const false) (.atom 2))]
              (by decide)) (by cmm) (by cmm)
          exact v0Cut1 b2 (v0W hb2 (by cmm) (by cmm)) (v0Cut1 b1 (v0W hb1 (by cmm) (by cmm))
            (v0Cut1 (fA.iff hi1A) (v0W h1 (by cmm) (by cmm))
              (v0Cut1 (fB.iff hi1B) (v0W h2 (by cmm) (by cmm))
                (v0Cut1 (hi1A.iff hi1B) (v0W h3 (by cmm) (by cmm))
                  (v0W (buildV0ExtTT (v0EnvOf [fA, hi1A, hi1B, fB]) 4
                    [.iff (.atom 0) (.atom 1), .iff (.atom 1) (.atom 2), .iff (.atom 3) (.atom 2)]
                    [.iff (.atom 0) (.atom 3)] (by decide)) (by cmm) (by cmm))))))
        · have hb1 : V0ExtProof [.neg a1, a1.iff b1] [.neg b1] :=
            v0W (buildV0ExtTT (v0EnvOf [a1, b1]) 2 [.neg (.atom 0), .iff (.atom 0) (.atom 1)]
              [.neg (.atom 1)] (by decide)) (by cmm) (by cmm)
          let fA := bfvGateForm a0 a1 a2 (tap 0) (tap 1) (tap 2) (tap 3) (tap 4) (tap 5) (tap 6)
          let fB := bfvGateForm b0 b1 b2 (tap 0) (tap 1) (tap 2) (tap 3) (tap 4) (tap 5) (tap 6)
          let hi1A := (iteS (.atom 0) (.const false) (.atom 1)).toSigmaB0 (v0EnvOf [a0, tap 0])
          let hi1B := (iteS (.atom 0) (.const false) (.atom 1)).toSigmaB0 (v0EnvOf [b0, tap 0])
          let hi0A := (iteS (.atom 0) (.atom 1) (.atom 2)).toSigmaB0 (v0EnvOf [a0, c_hi0t, c_hi0f])
          let hi0B := (iteS (.atom 0) (.atom 1) (.atom 2)).toSigmaB0 (v0EnvOf [b0, c_hi0t, c_hi0f])
          let loA := (iteS (.atom 1) (iteS (.atom 0) (.atom 2) (.atom 3))
            (iteS (.atom 0) (.atom 4) (.atom 5))).toSigmaB0 (v0EnvOf [a0, a1, c_xor, c_neg, c_or, c_and])
          let loB := (iteS (.atom 1) (iteS (.atom 0) (.atom 2) (.atom 3))
            (iteS (.atom 0) (.atom 4) (.atom 5))).toSigmaB0 (v0EnvOf [b0, b1, c_xor, c_neg, c_or, c_and])
          have h1 : V0ExtProof [a2, .neg a1] [fA.iff hi0A] :=
            v0W (buildV0ExtTT (v0EnvOf [a2, a1, hi1A, hi0A, loA]) 5 [.atom 0, .neg (.atom 1)]
              [.iff (iteS (.atom 0) (iteS (.atom 1) (.atom 2) (.atom 3)) (.atom 4)) (.atom 3)]
              (by decide)) (by cmm) (by cmm)
          have h2 : V0ExtProof [b2, .neg b1] [fB.iff hi0B] :=
            v0W (buildV0ExtTT (v0EnvOf [b2, b1, hi1B, hi0B, loB]) 5 [.atom 0, .neg (.atom 1)]
              [.iff (iteS (.atom 0) (iteS (.atom 1) (.atom 2) (.atom 3)) (.atom 4)) (.atom 3)]
              (by decide)) (by cmm) (by cmm)
          have h3 : V0ExtProof [a0.iff b0] [hi0A.iff hi0B] :=
            v0W (buildV0ExtTT (v0EnvOf [a0, b0, c_hi0t, c_hi0f]) 4 [.iff (.atom 0) (.atom 1)]
              [.iff (iteS (.atom 0) (.atom 2) (.atom 3)) (iteS (.atom 1) (.atom 2) (.atom 3))]
              (by decide)) (by cmm) (by cmm)
          exact v0Cut1 b2 (v0W hb2 (by cmm) (by cmm)) (v0Cut1 (.neg b1) (v0W hb1 (by cmm) (by cmm))
            (v0Cut1 (fA.iff hi0A) (v0W h1 (by cmm) (by cmm))
              (v0Cut1 (fB.iff hi0B) (v0W h2 (by cmm) (by cmm))
                (v0Cut1 (hi0A.iff hi0B) (v0W h3 (by cmm) (by cmm))
                  (v0W (buildV0ExtTT (v0EnvOf [fA, hi0A, hi0B, fB]) 4
                    [.iff (.atom 0) (.atom 1), .iff (.atom 1) (.atom 2), .iff (.atom 3) (.atom 2)]
                    [.iff (.atom 0) (.atom 3)] (by decide)) (by cmm) (by cmm))))))
      · have hb2 : V0ExtProof [.neg a2, a2.iff b2] [.neg b2] :=
          v0W (buildV0ExtTT (v0EnvOf [a2, b2]) 2 [.neg (.atom 0), .iff (.atom 0) (.atom 1)]
            [.neg (.atom 1)] (by decide)) (by cmm) (by cmm)
        let fA := bfvGateForm a0 a1 a2 (tap 0) (tap 1) (tap 2) (tap 3) (tap 4) (tap 5) (tap 6)
        let fB := bfvGateForm b0 b1 b2 (tap 0) (tap 1) (tap 2) (tap 3) (tap 4) (tap 5) (tap 6)
        let hiA := (iteS (.atom 1) (iteS (.atom 0) (.const false) (.atom 2))
          (iteS (.atom 0) (.atom 3) (.atom 4))).toSigmaB0 (v0EnvOf [a0, a1, tap 0, c_hi0t, c_hi0f])
        let hiB := (iteS (.atom 1) (iteS (.atom 0) (.const false) (.atom 2))
          (iteS (.atom 0) (.atom 3) (.atom 4))).toSigmaB0 (v0EnvOf [b0, b1, tap 0, c_hi0t, c_hi0f])
        let loA := (iteS (.atom 1) (iteS (.atom 0) (.atom 2) (.atom 3))
          (iteS (.atom 0) (.atom 4) (.atom 5))).toSigmaB0 (v0EnvOf [a0, a1, c_xor, c_neg, c_or, c_and])
        let loB := (iteS (.atom 1) (iteS (.atom 0) (.atom 2) (.atom 3))
          (iteS (.atom 0) (.atom 4) (.atom 5))).toSigmaB0 (v0EnvOf [b0, b1, c_xor, c_neg, c_or, c_and])
        have h1 : V0ExtProof [.neg a2] [fA.iff loA] :=
          v0W (buildV0ExtTT (v0EnvOf [a2, hiA, loA]) 3 [.neg (.atom 0)]
            [.iff (iteS (.atom 0) (.atom 1) (.atom 2)) (.atom 2)] (by decide)) (by cmm) (by cmm)
        have h2 : V0ExtProof [.neg b2] [fB.iff loB] :=
          v0W (buildV0ExtTT (v0EnvOf [b2, hiB, loB]) 3 [.neg (.atom 0)]
            [.iff (iteS (.atom 0) (.atom 1) (.atom 2)) (.atom 2)] (by decide)) (by cmm) (by cmm)
        have h3 : V0ExtProof [a0.iff b0, a1.iff b1] [loA.iff loB] :=
          v0W (buildV0ExtTT (v0EnvOf [a0, a1, b0, b1, tap 0, tap 1]) 6
            [.iff (.atom 0) (.atom 2), .iff (.atom 1) (.atom 3)]
            [.iff
              (iteS (.atom 1) (iteS (.atom 0) (.xorS (.atom 4) (.atom 5)) (.neg (.atom 4)))
                (iteS (.atom 0) (.or (.atom 4) (.atom 5)) (.and (.atom 4) (.atom 5))))
              (iteS (.atom 3) (iteS (.atom 2) (.xorS (.atom 4) (.atom 5)) (.neg (.atom 4)))
                (iteS (.atom 2) (.or (.atom 4) (.atom 5)) (.and (.atom 4) (.atom 5))))] (by decide))
            (by cmm) (by cmm)
        exact v0Cut1 (.neg b2) (v0W hb2 (by cmm) (by cmm))
          (v0Cut1 (fA.iff loA) (v0W h1 (by cmm) (by cmm))
            (v0Cut1 (fB.iff loB) (v0W h2 (by cmm) (by cmm))
              (v0Cut1 (loA.iff loB) (v0W h3 (by cmm) (by cmm))
                (v0W (buildV0ExtTT (v0EnvOf [fA, loA, loB, fB]) 4
                  [.iff (.atom 0) (.atom 1), .iff (.atom 1) (.atom 2), .iff (.atom 3) (.atom 2)]
                  [.iff (.atom 0) (.atom 3)] (by decide)) (by cmm) (by cmm)))))
    exact v0Cut1 (g0'.iff g0i) hg0_iff
      (v0Cut1 (g1'.iff g1i) (v0WeakL _ hg1_iff)
        (v0Cut1 (g2'.iff g2i) (v0WeakL _ (v0WeakL _ hg2_iff))
          (v0W (hgate_op_congr g0' g1' g2' g0i g1i g2i) (by cmm) (by cmm))))
  have hmid_iff : V0ExtProof [] [midGate.iff (treeRecNodeAt spec Y (.var i))] := by
    have ht0 := v0_tap0_flat_iff spec Y i j hi_b hj_b
    have ht1 := v0_tap1_flat_iff spec Y i j hi_b hj_b
    have ht2 := v0_tapFalse_neg spec Y i j 2 (by decide) hi_b hj_b
    have ht3 := v0_tapFalse_neg spec Y i j 3 (by decide) hi_b hj_b
    have ht4 := v0_tapFalse_neg spec Y i j 4 (by decide) hi_b hj_b
    have ht5 := v0_tapFalse_neg spec Y i j 5 (by decide) hi_b hj_b
    have ht6 := v0_tapFalse_neg spec Y i j 6 (by decide) hi_b hj_b
    have hcore := v0_bfvGate_zeroTail_congr g0i g1i g2i
      (.mem (.add (.var i) (.var i)) Y) (.mem (.add (.add (.var i) (.var i)) .one) Y)
      (tap 0) (tap 1) (tap 2) (tap 3) (tap 4) (tap 5) (tap 6)
    have h1 : V0ExtProof []
        [tap 2, tap 3, tap 4, tap 5, tap 6, midGate.iff (treeRecNodeAt spec Y (.var i))] :=
      v0Cut1 ((tap 0).iff (.mem (.add (.var i) (.var i)) Y)) ht0
        (v0Cut1 ((tap 1).iff (.mem (.add (.add (.var i) (.var i)) .one) Y)) (v0WeakL _ ht1)
          (v0W hcore (by cmm) (by cmm)))
    exact v0CutR (tap 6) ht6 (v0CutR (tap 5) ht5 (v0CutR (tap 4) ht4
      (v0CutR (tap 3) ht3 (v0CutR (tap 2) ht2 h1))))
  have hnode_iff : V0ExtProof [] [(bfvNodeMJ bSpec Y i j).iff (treeRecNodeAt spec Y (.var i))] :=
    v0Cut1 ((bfvNodeMJ bSpec Y i j).iff midGate) hg_congr
      (v0Cut1 (midGate.iff (treeRecNodeAt spec Y (.var i))) (v0WeakL _ hmid_iff)
        (v0W (v0IffTrans (bfvNodeMJ bSpec Y i j) midGate (treeRecNodeAt spec Y (.var i)))
          (by cmm) (by cmm)))
  refine v0Cut1 (.lt (.var j) bSpec.wTerm) (v0W hj_lt (by cmm) (by cmm))
    (v0Cut1 (bfvClauseMJ bSpec Y i j) (v0W hbfv (by cmm) (by cmm))
      (v0Cut1 ((SigmaB0Form.mem (.add (.mul (.var i) .one) (.var j)) Y).iff (.mem (.var i) Y))
        (v0W hcell_iff (by cmm) (by cmm))
        (v0Cut1 _ (v0W hleaf_iff (by cmm) (by cmm))
          (v0Cut1 _ (v0W hnode_iff (by cmm) (by cmm)) ?_))))
  have htt := buildV0ExtTT
    (v0EnvOf [.le spec.aTerm (.var i), .and (.lt .zero (.var i)) (.lt (.var i) spec.aTerm),
      .mem (.add (.mul (.var i) .one) (.var j)) Y, .mem (.var i) Y,
      (spec.leaf.substNum bSpec.mVar (.var i)).substNum bSpec.jVar (.var j),
      spec.leaf.substNum spec.iVar (.var i),
      bfvNodeMJ bSpec Y i j, treeRecNodeAt spec Y (.var i)]) 8
    [.and (.imp (.atom 0) (.iff (.atom 2) (.atom 4)))
          (.imp (.atom 1) (.iff (.atom 2) (.atom 6))),
     .iff (.atom 2) (.atom 3), .iff (.atom 4) (.atom 5), .iff (.atom 6) (.atom 7)]
    [.and (.imp (.atom 0) (.iff (.atom 3) (.atom 5)))
          (.imp (.atom 1) (.iff (.atom 3) (.atom 7)))] (by decide)
  exact v0W htt (by cmm) (by cmm)

/-- Syntactic `V⁰` transfer of `treeRecForm spec Y` to `treeRecForm spec W` when `W` agrees with
`Y` on all indices `< 2 * a`. -/
private def v0_treeRecForm_transfer (spec : TreeRecSpec) (Y W x : Nat) :
    V0ExtProof [treeRecForm spec Y,
      .bAll x spec.lenTerm (.iff (.mem (.var x) W) (.mem (.var x) Y))]
      [treeRecForm spec W] := by
  let twoA := spec.lenTerm
  have hcopy_use : ∀ (t : NumTerm),
      V0ExtProof [.bAll x twoA (.iff (.mem (.var x) W) (.mem (.var x) Y)), .lt t twoA]
        [(SigmaB0Form.mem t W).iff (.mem t Y)] := fun t =>
    v0BAllUse x twoA t (.iff (.mem (.var x) W) (.mem (.var x) Y))
      ((SigmaB0Form.mem t W).iff (.mem t Y))
      ⟨⟨⟨rfl, fun _ _ _ => by simp [evalSub, updateEnv_same]⟩,
        ⟨rfl, fun _ _ _ => by simp [evalSub, updateEnv_same]⟩⟩,
       ⟨⟨rfl, fun _ _ _ => by simp [evalSub, updateEnv_same]⟩,
        ⟨rfl, fun _ _ _ => by simp [evalSub, updateEnv_same]⟩⟩⟩
      (v0W (.ax (.lt t twoA)) (by cmm) (by cmm))
      (v0W (.ax _) (by cmm) (by cmm))
  refine v0BAllIntro spec.iVar twoA (treeRecClause spec W)
    (fun i => treeRecClauseAt spec W (.var i))
    (fun i _ => treeRecClause_shape spec W (.var i)) fun i _ => ?_
  refine v0Cut1 (treeRecClauseAt spec Y (.var i))
    (v0W (v0_treeRec_use spec Y (.var i)) (by cmm) (by cmm))
    (v0Cut1 ((SigmaB0Form.mem (.var i) W).iff (.mem (.var i) Y))
      (v0W (hcopy_use (.var i)) (by cmm) (by cmm)) ?_)
  refine .andR _ _ ?_ ?_
  · exact v0W (buildV0ExtTT
      (v0EnvOf [.le spec.aTerm (.var i), .mem (.var i) Y, .mem (.var i) W,
        spec.leaf.substNum spec.iVar (.var i),
        .imp (.and (.lt .zero (.var i)) (.lt (.var i) spec.aTerm))
          (.iff (.mem (.var i) Y) (treeRecNodeAt spec Y (.var i)))]) 5
      [.and (.imp (.atom 0) (.iff (.atom 1) (.atom 3))) (.atom 4), .iff (.atom 2) (.atom 1)]
      [.imp (.atom 0) (.iff (.atom 2) (.atom 3))] (by decide)) (by cmm) (by cmm)
  · refine v0ImpR _ _ (v0AndL _ _ ?_)
    let tL : NumTerm := .add (.var i) (.var i)
    let tR : NumTerm := .add tL .one
    have hLlt : V0ExtProof [.lt (.var i) spec.aTerm] [.lt tL twoA] :=
      v0Arith1 (.lt (.var i) spec.aTerm) (.lt tL twoA) rfl rfl
        (fun ρ L h => by
          dsimp only [satArithAtomP, tL, twoA, TreeRecSpec.lenTerm, NumTerm.evalLen] at h ⊢; omega)
        (by cmm) (by cmm)
    have hRlt : V0ExtProof [.lt (.var i) spec.aTerm] [.lt tR twoA] :=
      v0Arith1 (.lt (.var i) spec.aTerm) (.lt tR twoA) rfl rfl
        (fun ρ L h => by
          dsimp only [satArithAtomP, tR, tL, twoA, TreeRecSpec.lenTerm, NumTerm.evalLen] at h ⊢
          omega)
        (by cmm) (by cmm)
    refine v0Cut1 ((SigmaB0Form.mem tL W).iff (.mem tL Y))
      (v0Cut1 (.lt tL twoA) (v0W hLlt (by cmm) (by cmm)) (v0W (hcopy_use tL) (by cmm) (by cmm)))
      (v0Cut1 ((SigmaB0Form.mem tR W).iff (.mem tR Y))
        (v0Cut1 (.lt tR twoA) (v0W hRlt (by cmm) (by cmm)) (v0W (hcopy_use tR) (by cmm) (by cmm)))
        (v0Cut1 ((treeRecNodeAt spec W (.var i)).iff (treeRecNodeAt spec Y (.var i)))
          (v0W (treeRecNode_congr_tt (spec.g0.substNum spec.iVar (.var i))
            (spec.g1.substNum spec.iVar (.var i)) (spec.g2.substNum spec.iVar (.var i))
            (.mem tL W) (.mem tL Y) (.mem tR W) (.mem tR Y)) (by cmm) (by cmm)) ?_))
    exact v0W (buildV0ExtTT
      (v0EnvOf [.lt .zero (.var i), .lt (.var i) spec.aTerm,
        .mem (.var i) Y, .mem (.var i) W,
        treeRecNodeAt spec Y (.var i), treeRecNodeAt spec W (.var i),
        .imp (.le spec.aTerm (.var i)) (.iff (.mem (.var i) Y) (spec.leaf.substNum spec.iVar (.var i)))]) 7
      [.atom 0, .atom 1,
       .and (.atom 6) (.imp (.and (.atom 0) (.atom 1)) (.iff (.atom 2) (.atom 4))),
       .iff (.atom 3) (.atom 2), .iff (.atom 5) (.atom 4)]
      [.iff (.atom 3) (.atom 5)] (by decide)) (by cmm) (by cmm)

/-- **Syntactic Derivation of `TreeRec` in `VNC1Proof` (`vnc1_derives_treeRec`):**
For every `TreeRecSpec` and fresh string variable `Z`, `VNC1Proof` (`V⁰ + BFV`) syntactically
proves `∃ Z ≤ 2 * a, treeRecForm spec Z`. -/
def vnc1_derives_treeRec (spec : TreeRecSpec) (Z : Nat) (hZ : spec.hasStrVar Z = false) :
    VNC1Proof [] [] [.bExStr Z spec.lenTerm (treeRecForm spec Z)] := by
  let bSpec := treeRecToBFVSpec spec
  let Y := max Z spec.maxStrVar + 1
  let W := Y + 1
  let x := spec.lenTerm.maxVar + 1
  have hY_spec : spec.hasStrVar Y = false := spec.hasStrVar_of_gt (by dsimp only [Y]; omega)
  have hW_spec : spec.hasStrVar W = false := spec.hasStrVar_of_gt (by dsimp only [W, Y]; omega)
  have hY_bSpec : bSpec.hasStrVar Y = false := treeRecToBFVSpec_hasStrVar spec Y hY_spec
  have hY_len : bSpec.lenTerm.hasStrVar Y = false := by
    have ha := (treeRecSpec_parts spec Y hY_spec).1
    dsimp only [bSpec, treeRecToBFVSpec, BFVSpec.lenTerm, NumTerm.hasStrVar]
    simp [ha]
  have hY_Z : Y ≠ Z := by dsimp only [Y]; omega
  have hW_Y : W ≠ Y := by dsimp only [W]; omega
  have hW_len : spec.lenTerm.hasStrVar W = false := by
    have ha := (treeRecSpec_parts spec W hW_spec).1
    dsimp only [TreeRecSpec.lenTerm, NumTerm.hasStrVar]; simp [ha]
  have hY_trZ : (treeRecForm spec Z).hasStrVar Y = false :=
    treeRecForm_hasStrVar spec Z Y hY_spec hY_Z.symm
  have hW_trZ : (treeRecForm spec Z).hasStrVar W = false :=
    treeRecForm_hasStrVar spec Z W hW_spec (by dsimp only [W, Y]; omega)
  refine .cutSigmaB1 Y Y bSpec.lenTerm (bfvForm bSpec Y)
    (fun _ h => nomatch h) hY_len (fun _ h => nomatch h)
    (fun δ hδ => by
      rcases List.mem_singleton.mp hδ with rfl
      have hlenY : spec.lenTerm.hasStrVar Y = false := by
        have ha := (treeRecSpec_parts spec Y hY_spec).1
        dsimp only [TreeRecSpec.lenTerm, NumTerm.hasStrVar]; simp [ha]
      simp [SigmaB1Form.hasStrVar, hY_Z.symm, hlenY, hY_trZ])
    (Or.inl rfl)
    (.bfvAx rfl bSpec Y hY_bSpec) ?_
  rw [sigmaB0RenameStr_self Y (bfvForm bSpec Y)]
  refine .cutSigmaB1 W W spec.lenTerm (.bAll x spec.lenTerm (.iff (.mem (.var x) W) (.mem (.var x) Y)))
    (fun p hp => by
      rcases List.mem_singleton.mp hp with rfl
      have haW := (treeRecSpec_parts spec W hW_spec).1
      exact ⟨hW_Y.symm, by dsimp only [bSpec, treeRecToBFVSpec, BFVSpec.lenTerm, NumTerm.hasStrVar]; simp [haW]⟩)
    hW_len
    (fun γ hγ => by
      rcases List.mem_singleton.mp hγ with rfl
      have hW_bSpec : bSpec.hasStrVar W = false := treeRecToBFVSpec_hasStrVar spec W hW_spec
      have hbfv_has : (bfvForm bSpec Y).hasStrVar W = false := by
        -- Prove directly from `bSpec.hasStrVar W = false` and `Y ≠ W`
        have hY_ne_W : Y ≠ W := hW_Y.symm
        dsimp only [BFVSpec.hasStrVar] at hW_bSpec
        simp only [Bool.or_eq_false_iff, List.any_eq_false] at hW_bSpec
        have htap : ∀ r : Fin 7, (bfvTapForm bSpec Y r).hasStrVar W = false := fun r => by
          have hs := Bool.eq_false_iff.mpr (hW_bSpec.2 r (List.mem_finRange r))
          have hsub := sigmaB0_hasStrVar_substNum W bSpec.dVar
            (.var (max bSpec.mVar (max bSpec.jVar (max bSpec.dVar
              (max bSpec.wTerm.maxVar (bSpec.sel r).maxVar))) + 1)) rfl (bSpec.sel r) hs
          dsimp only [bfvTapForm, SigmaB0Form.hasStrVar, NumTerm.hasStrVar]
          simp [hW_bSpec.1.1.1.1.1.2, hs, hsub, hY_ne_W]
        have hnd : (bfvNodeForm bSpec Y).hasStrVar W = false := bfvGateForm_hasStrVar W _ _ _ _ _ _ _ _ _ _
          ⟨hW_bSpec.1.1.1.2, hW_bSpec.1.1.2, hW_bSpec.1.2,
           htap 0, htap 1, htap 2, htap 3, htap 4, htap 5, htap 6⟩
        dsimp only [bfvForm, SigmaB0Form.iff, SigmaB0Form.imp, SigmaB0Form.hasStrVar, NumTerm.hasStrVar]
        simp [hW_bSpec.1.1.1.1.1.1, hW_bSpec.1.1.1.1.1.2, hW_bSpec.1.1.1.1.2, hnd, hY_ne_W]
      exact hbfv_has)
    (fun δ hδ => by
      rcases List.mem_singleton.mp hδ with rfl
      have hWZ : Z ≠ W := by dsimp only [W, Y]; omega
      simp [SigmaB1Form.hasStrVar, hWZ, hW_len, hW_trZ])
    (Or.inl rfl)
    (.comp W spec.lenTerm (.mem (.var x) Y) x (by dsimp only [x]; omega) hW_len
      (by simp [SigmaB0Form.hasStrVar, NumTerm.hasStrVar, hW_Y.symm])) ?_
  rw [sigmaB0RenameStr_self W]
  refine .exStrRename Z W spec.lenTerm (treeRecForm spec Z) List.mem_cons_self ?_
  rw [sigmaB0RenameStr_treeRecForm spec Z W hZ]
  exact soV0ExtSingle (v0Cut1 (treeRecForm spec Y)
    (v0W (v0_treeRecForm_of_bfvForm spec Y) (by cmm) (by cmm))
    (v0W (v0_treeRecForm_transfer spec Y W x) (by cmm) (by cmm)))

/-- **Syntactic Embedding `VNC1TreeRecProof → VNC1Proof` (`vnc1TreeRec_to_vnc1`):**
Every Cook–Morioka `V⁰ + TreeRec` derivation compiles constructively into a `VNC1Proof` (`V⁰ + BFV`)
derivation of the identical sequent. -/
def vnc1TreeRec_to_vnc1 {L : List (Nat × NumTerm)} {Γ : List SigmaB0Form} {Δ : List SigmaB1Form} :
    VNC1TreeRecProof L Γ Δ → VNC1Proof L Γ Δ
  | .ofV0 p => .ofV0 p
  | .ofV0Ext p => .ofV0Ext p
  | .lenAx X t h => .lenAx X t h
  | .weakLen p π => .weakLen p (vnc1TreeRec_to_vnc1 π)
  | .weakL φ π => .weakL φ (vnc1TreeRec_to_vnc1 π)
  | .weakR δ π => .weakR δ (vnc1TreeRec_to_vnc1 π)
  | .contrL φ π => .contrL φ (vnc1TreeRec_to_vnc1 π)
  | .contrR δ π => .contrR δ (vnc1TreeRec_to_vnc1 π)
  | .exchL φ ψ π => .exchL φ ψ (vnc1TreeRec_to_vnc1 π)
  | .exchR δ₁ δ₂ π => .exchR δ₁ δ₂ (vnc1TreeRec_to_vnc1 π)
  | .exStrR Y t φ F hlen π => .exStrR Y t φ F hlen (vnc1TreeRec_to_vnc1 π)
  | .exStrRename Y Z t φ h π => .exStrRename Y Z t φ h (vnc1TreeRec_to_vnc1 π)
  | .comp Y t ψ x hx hYt hYψ => .comp Y t ψ x hx hYt hYψ
  | .cutSigmaB0 φ p1 p2 => .cutSigmaB0 φ (vnc1TreeRec_to_vnc1 p1) (vnc1TreeRec_to_vnc1 p2)
  | .cutSigmaB1 Y Z t φ hZL hZt hZΓ hZΔ hZφ p1 p2 =>
      .cutSigmaB1 Y Z t φ hZL hZt hZΓ hZΔ hZφ
        (vnc1TreeRec_to_vnc1 p1) (vnc1TreeRec_to_vnc1 p2)
  | @VNC1TreeRecProof.treeRecAx L' Γ' Δ' spec Z hZ =>
      soLiftSingleton L' Γ' Δ' (vnc1_derives_treeRec spec Z hZ)

/-- Standard-model soundness of Cook–Morioka's `VNC1TreeRecProof` (`V⁰ + TreeRec`), deduced
directly from `vnc1TreeRec_to_vnc1` and `vnc1_sound`. -/
theorem vnc1TreeRecProof_sound {L : List (Nat × NumTerm)} {Γ : List SigmaB0Form}
    {Δ : List SigmaB1Form} (π : VNC1TreeRecProof L Γ Δ) :
    ∀ (ρ : Nat → Nat) (σ : Nat → Word), satSigmaB1Sequent ρ σ L Γ Δ :=
  vnc1_sound (vnc1TreeRec_to_vnc1 π)

/-! ## Section 4: `VNC¹` Provability of `MFV`, `BFVP`, Integer Addition, Parity, Majority, & Closure -/

/-- Cook–Morioka Monotone Formula Value (`MFV`) `TreeRecSpec`: leaves read string `X` (`X[i]`),
internal node `i` selects `OR` when `G[i] = true` and `AND` when `G[i] = false`. -/
def mfvTreeRecSpec (X G : Nat) (aTerm : NumTerm) : TreeRecSpec where
  iVar := aTerm.maxVar + 1
  aTerm := aTerm
  aTerm_fresh := Nat.lt_succ_self _
  leaf := .mem (.var (aTerm.maxVar + 1)) X
  g0 := .mem (.var (aTerm.maxVar + 1)) G
  g1 := .const false
  g2 := .const false

/-- Balanced Boolean Formula Value (`BFVP`) `TreeRecSpec` matching `applyTreeOp` from
`PNP.BFVPNC1Completeness` bit-for-bit: leaves read `L[i]`, internal 2-bit opcode `(O0[i], O1[i])`
encodes `00 ↦ AND`, `01 ↦ OR`, `10 ↦ NOT l`, `11 ↦ ID l`. -/
def bfvpTreeRecSpec (L O0 O1 : Nat) (aTerm : NumTerm) : TreeRecSpec where
  iVar := aTerm.maxVar + 1
  aTerm := aTerm
  aTerm_fresh := Nat.lt_succ_self _
  leaf := .mem (.var (aTerm.maxVar + 1)) L
  g0 := .and (.neg (.mem (.var (aTerm.maxVar + 1)) O0)) (.mem (.var (aTerm.maxVar + 1)) O1)
  g1 := .mem (.var (aTerm.maxVar + 1)) O0
  g2 := .and (.mem (.var (aTerm.maxVar + 1)) O0) (.mem (.var (aTerm.maxVar + 1)) O1)

/-- Semantic gate of `mfvTreeRecSpec` equals `mfvGate`. -/
theorem mfvTreeRecSpec_gateFn (X G : Nat) (aTerm : NumTerm) (ρ : Nat → Nat) (σ : Nat → Word)
    (i : Fin (aTerm.eval ρ σ)) (l r : Bool) :
    (mfvTreeRecSpec X G aTerm).gateFn ρ σ i l r = mfvGate (lookup (σ G) i.val) l r := by
  dsimp only [TreeRecSpec.gateFn, mfvTreeRecSpec, satSigmaB0, NumTerm.eval, NumTerm.evalLen]
  simp only [updateEnv_same]
  exact (mfvGate_eq_bfvGateEval (lookup (σ G) i.val) l r).symm

/-- Semantic gate of `bfvpTreeRecSpec` matches `applyTreeOp` bit-for-bit. -/
theorem bfvpTreeRecSpec_gateFn (L O0 O1 : Nat) (aTerm : NumTerm) (ρ : Nat → Nat) (σ : Nat → Word)
    (i : Fin (aTerm.eval ρ σ)) (l r : Bool) :
    (bfvpTreeRecSpec L O0 O1 aTerm).gateFn ρ σ i l r =
      applyTreeOp (lookup (σ O0) i.val) (lookup (σ O1) i.val) l r := by
  dsimp only [TreeRecSpec.gateFn, bfvpTreeRecSpec, satSigmaB0, NumTerm.eval, NumTerm.evalLen]
  simp only [updateEnv_same]
  exact (applyTreeOp_eq_bfvGateEval (lookup (σ O0) i.val) (lookup (σ O1) i.val) l r).symm

/-- `VNC1TreeRecProof` proves totality of monotone balanced formula evaluation (`MFV`). -/
def vnc1TreeRec_proves_mfv (X G Z : Nat) (aTerm : NumTerm)
    (hZX : Z ≠ X) (hZG : Z ≠ G) (hZa : aTerm.hasStrVar Z = false) :
    VNC1TreeRecProof [] []
      [.bExStr Z (.add aTerm aTerm) (treeRecForm (mfvTreeRecSpec X G aTerm) Z)] :=
  .treeRecAx (mfvTreeRecSpec X G aTerm) Z (by
    simp [TreeRecSpec.hasStrVar, mfvTreeRecSpec, hZa, SigmaB0Form.hasStrVar, NumTerm.hasStrVar,
      hZX.symm, hZG.symm])

/-- `VNC1TreeRecProof` proves totality of balanced Boolean formula evaluation (`BFVP`). -/
def vnc1TreeRec_proves_bfvp (L O0 O1 Z : Nat) (aTerm : NumTerm)
    (hZL : Z ≠ L) (hZ0 : Z ≠ O0) (hZ1 : Z ≠ O1) (hZa : aTerm.hasStrVar Z = false) :
    VNC1TreeRecProof [] []
      [.bExStr Z (.add aTerm aTerm) (treeRecForm (bfvpTreeRecSpec L O0 O1 aTerm) Z)] :=
  .treeRecAx (bfvpTreeRecSpec L O0 O1 aTerm) Z (by
    simp [TreeRecSpec.hasStrVar, bfvpTreeRecSpec, hZa, SigmaB0Form.hasStrVar, NumTerm.hasStrVar,
      hZL.symm, hZ0.symm, hZ1.symm])

/-- `VNC1Proof` proves totality of balanced Boolean formula evaluation (`BFVP`). -/
def vnc1_proves_bfvp (L O0 O1 Z : Nat) (aTerm : NumTerm)
    (hZL : Z ≠ L) (hZ0 : Z ≠ O0) (hZ1 : Z ≠ O1) (hZa : aTerm.hasStrVar Z = false) :
    VNC1Proof [] []
      [.bExStr Z (.add aTerm aTerm) (treeRecForm (bfvpTreeRecSpec L O0 O1 aTerm) Z)] :=
  vnc1TreeRec_to_vnc1 (vnc1TreeRec_proves_bfvp L O0 O1 Z aTerm hZL hZ0 hZ1 hZa)

/-- `VNC1TreeRecProof` proves totality of `w`-bit binary integer addition `Z = A + B` (mod `2^w`)
via `Σ^B_0`-comprehension over carry-lookahead `binSumBV`. -/
def vnc1TreeRec_proves_binAdd (A B : BitVecForm) (Z : Nat) (wTerm : NumTerm)
    (hZw : wTerm.hasStrVar Z = false)
    (hZsum : ((binSumBV A B).bitAt (.var (wTerm.maxVar + 1))).hasStrVar Z = false) :
    VNC1TreeRecProof [] []
      [.bExStr Z wTerm
        (.bAll (wTerm.maxVar + 1) wTerm
          (.iff (.mem (.var (wTerm.maxVar + 1)) Z)
            ((binSumBV A B).bitAt (.var (wTerm.maxVar + 1)))))] :=
  .comp Z wTerm ((binSumBV A B).bitAt (.var (wTerm.maxVar + 1))) (wTerm.maxVar + 1)
    (Nat.lt_succ_self _) hZw hZsum

/-- `VNC1Proof` proves totality of `w`-bit binary integer addition `Z = A + B` (mod `2^w`). -/
def vnc1_proves_binAdd (A B : BitVecForm) (Z : Nat) (wTerm : NumTerm)
    (hZw : wTerm.hasStrVar Z = false)
    (hZsum : ((binSumBV A B).bitAt (.var (wTerm.maxVar + 1))).hasStrVar Z = false) :
    VNC1Proof [] []
      [.bExStr Z wTerm
        (.bAll (wTerm.maxVar + 1) wTerm
          (.iff (.mem (.var (wTerm.maxVar + 1)) Z)
            ((binSumBV A B).bitAt (.var (wTerm.maxVar + 1)))))] :=
  vnc1TreeRec_to_vnc1 (vnc1TreeRec_proves_binAdd A B Z wTerm hZw hZsum)

/-- `VNC¹` (`VNC1Proof`) syntactically proves running-parity comprehension (`vtc0_to_vnc1`). -/
def vnc1_proves_parity_comprehension :
    VNC1Proof [] [] [.bExStr 1 (.len 0) isParityPrefixForm] :=
  vtc0_to_vnc1 vtc0_proves_parity_comprehension

/-- `VNC¹` (`VNC1Proof`) syntactically proves majority witness comprehension (`vtc0_to_vnc1`). -/
def vnc1_proves_majority :
    VNC1Proof [] [] [.bExStr 1 majLenTerm isMajorityWitnessForm] :=
  vtc0_to_vnc1 vtc0_proves_majority

/-- `VNC¹` (`VNC1Proof`) syntactically proves the relational Pigeonhole Principle `PHP_n^{n+1}`. -/
def vnc1_proves_php :
    VNC1Proof [] [] [.s0 (.neg phpSigmaB0Form)] :=
  vtc0_to_vnc1 vtc0_proves_php

/-- `VNC¹` (`VNC1Proof`) syntactically refutes the relational Pigeonhole Principle `PHP_n^{n+1}`. -/
def vnc1_refutes_php :
    VNC1Proof [] [phpSigmaB0Form] [] :=
  vtc0_to_vnc1 vtc0_refutes_php

/-- `VNC¹` (`VNC1Proof`) syntactically derives every `NUMONES` counting instance. -/
def vnc1_proves_numOnes (X Y : Nat) (nTerm wTerm : NumTerm)
    (hYX : Y ≠ X) (hYn : nTerm.hasStrVar Y = false) (hYw : wTerm.hasStrVar Y = false) :
    VNC1Proof [] [] [.bExStr Y (.mul (.add nTerm .one) wTerm) (numOnesForm X Y nTerm wTerm)] :=
  vtc0_to_vnc1 (.numOnesAx rfl X Y nTerm wTerm hYX hYn hYw)

/-- Syntactic & semantic lower chain `V⁰ ⊆ V⁰(2) ⊆ VTC⁰ ⊆ VNC¹` combining the modular embedding
`v0SigmaB1_to_v0ModPSigmaB1 2`, `modPToTC0 2`, `v0_to_vtc0`, and `vtc0_to_vnc1`. -/
theorem v0_sub_v0Mod2_sub_vtc0_sub_vnc1 :
    (∀ L Γ Δ, Nonempty (V0SigmaB1Proof L Γ Δ) →
      Nonempty (V0ModPSigmaB1Proof 2 L (Γ.map (toModP 2)) (Δ.map (sigmaB1ToModP 2)))) ∧
    (∀ (φ : SigmaB0ModPForm 2) (ρ : Nat → Nat) (σ : Nat → Word),
      satSigmaB0TC0 ρ σ (modPToTC0 2 φ) = satSigmaB0ModP ρ σ φ) ∧
    (∀ L Γ Δ, Nonempty (V0SigmaB1Proof L Γ Δ) → Nonempty (VTC0Proof L Γ Δ)) ∧
    (∀ L Γ Δ, Nonempty (VTC0Proof L Γ Δ) → Nonempty (VNC1Proof L Γ Δ)) ∧
    (∀ L Γ Δ, Nonempty (VNC1TreeRecProof L Γ Δ) → Nonempty (VNC1Proof L Γ Δ)) :=
  ⟨fun _ _ _ => Nonempty.map (v0SigmaB1_to_v0ModPSigmaB1 2),
   fun φ ρ σ => satSigmaB0TC0_modPToTC0 (by decide) σ φ ρ,
   fun _ _ _ => Nonempty.map v0_to_vtc0,
   fun _ _ _ => Nonempty.map vtc0_to_vnc1,
   fun _ _ _ => Nonempty.map vnc1TreeRec_to_vnc1⟩

/-! ### `AC⁰` / `NC¹` Function Composition Closure -/

private theorem nat_log2_mono_cm {a b : Nat} (h : a ≤ b) : Nat.log2 a ≤ Nat.log2 b := by
  by_cases ha : a = 0
  · subst ha; exact Nat.zero_le _
  · have hb : b ≠ 0 := by omega
    exact (Nat.le_log2 hb).mpr (Nat.le_trans ((Nat.le_log2 ha).mp (Nat.le_refl _)) h)

private def nc1BalOp (op : NC1Formula → NC1Formula → NC1Formula) (unit : NC1Formula) :
    Nat → List NC1Formula → NC1Formula
  | _, [] => unit
  | _, [f] => f
  | 0, _ => unit
  | fuel + 1, fs =>
      let m := fs.length / 2
      op (nc1BalOp op unit fuel (fs.take m)) (nc1BalOp op unit fuel (fs.drop m))

private theorem nc1BalOp_eval (op : NC1Formula → NC1Formula → NC1Formula) (unit : NC1Formula)
    (bop : Bool → Bool → Bool) (bunit : Bool) (x : Word)
    (hop : ∀ a b, (op a b).eval x = bop (a.eval x) (b.eval x))
    (hunit : unit.eval x = bunit)
    (hassoc : ∀ a b c, bop (bop a b) c = bop a (bop b c))
    (hl : ∀ a, bop bunit a = a) (hr : ∀ a, bop a bunit = a) :
    ∀ (fuel : Nat) (fs : List NC1Formula), fs.length ≤ 2 ^ fuel →
      (nc1BalOp op unit fuel fs).eval x = fs.foldr (fun f acc => bop (f.eval x) acc) bunit
  | _, [], _ => by simp [nc1BalOp, hunit]
  | _, [f], _ => by simp [nc1BalOp, hr]
  | 0, _ :: _ :: _, h => by simp at h
  | fuel + 1, a :: b :: rest, h => by
      let fs := a :: b :: rest
      have hlen : 2 ≤ fs.length := by simp [fs]
      have hm1 : (fs.take (fs.length / 2)).length ≤ 2 ^ fuel := by
        rw [List.length_take]; rw [Nat.pow_succ] at h; dsimp only [fs] at *; omega
      have hm2 : (fs.drop (fs.length / 2)).length ≤ 2 ^ fuel := by
        rw [List.length_drop]; rw [Nat.pow_succ] at h; dsimp only [fs] at *; omega
      have hfold : ∀ l₁ l₂ : List NC1Formula,
          (l₁ ++ l₂).foldr (fun f acc => bop (f.eval x) acc) bunit =
            bop (l₁.foldr (fun f acc => bop (f.eval x) acc) bunit)
                (l₂.foldr (fun f acc => bop (f.eval x) acc) bunit) := by
        intro l₁ l₂
        induction l₁ with
        | nil => simp [hl]
        | cons u us ih => simp [ih, hassoc]
      dsimp only [nc1BalOp]
      rw [hop, nc1BalOp_eval op unit bop bunit x hop hunit hassoc hl hr fuel _ hm1,
          nc1BalOp_eval op unit bop bunit x hop hunit hassoc hl hr fuel _ hm2,
          ← hfold, List.take_append_drop]

private theorem nc1BalOp_valid (op : NC1Formula → NC1Formula → NC1Formula) (unit : NC1Formula)
    (n : Nat) (hop : ∀ a b, a.valid n = true → b.valid n = true → (op a b).valid n = true)
    (hunit : unit.valid n = true) :
    ∀ (fuel : Nat) (fs : List NC1Formula), (∀ f ∈ fs, f.valid n = true) →
      (nc1BalOp op unit fuel fs).valid n = true
  | _, [], _ => by simp [nc1BalOp, hunit]
  | _, [f], h => by simp [nc1BalOp, h f List.mem_cons_self]
  | 0, _ :: _ :: _, _ => by simp [nc1BalOp, hunit]
  | fuel + 1, a :: b :: rest, h => by
      dsimp only [nc1BalOp]
      exact hop _ _
        (nc1BalOp_valid op unit n hop hunit fuel _ fun f hf => h f (List.mem_of_mem_take hf))
        (nc1BalOp_valid op unit n hop hunit fuel _ fun f hf => h f (List.mem_of_mem_drop hf))

private theorem nc1BalOp_depth (op : NC1Formula → NC1Formula → NC1Formula) (unit : NC1Formula)
    (hop : ∀ a b, (op a b).depth ≤ max a.depth b.depth + 1) (hunit : unit.depth = 0) :
    ∀ (fuel : Nat) (fs : List NC1Formula) (D : Nat), (∀ f ∈ fs, f.depth ≤ D) →
      (nc1BalOp op unit fuel fs).depth ≤ D + fuel
  | _, [], _, _ => by simp [nc1BalOp, hunit]
  | _, [f], D, h => by simp only [nc1BalOp]; exact Nat.le_trans (h f List.mem_cons_self) (Nat.le_add_right D _)
  | 0, _ :: _ :: _, _, _ => by simp [nc1BalOp, hunit]
  | fuel + 1, a :: b :: rest, D, h => by
      dsimp only [nc1BalOp]
      have h1 := nc1BalOp_depth op unit hop hunit fuel ((a :: b :: rest).take ((a :: b :: rest).length / 2)) D
        fun f hf => h f (List.mem_of_mem_take hf)
      have h2 := nc1BalOp_depth op unit hop hunit fuel ((a :: b :: rest).drop ((a :: b :: rest).length / 2)) D
        fun f hf => h f (List.mem_of_mem_drop hf)
      have h3 := hop (nc1BalOp op unit fuel ((a :: b :: rest).take ((a :: b :: rest).length / 2)))
        (nc1BalOp op unit fuel ((a :: b :: rest).drop ((a :: b :: rest).length / 2)))
      omega

private theorem nc1BalOp_size_nonempty (op : NC1Formula → NC1Formula → NC1Formula) (unit : NC1Formula)
    (hop : ∀ a b, (op a b).size ≤ a.size + b.size + 1) (hunit : unit.size = 1) :
    ∀ (fuel : Nat) (fs : List NC1Formula), fs.length ≤ 2 ^ fuel →
      (nc1BalOp op unit fuel fs).size + (if fs = [] then 0 else 1) ≤
        2 * fs.foldr (fun f acc => f.size + acc) 0 + (if fs = [] then 1 else 0)
  | _, [], _ => by simp [nc1BalOp, hunit]
  | _, [f], _ => by
      have hf := f.size_pos
      simp only [nc1BalOp, List.cons_ne_nil, ↓reduceIte, List.foldr_cons, List.foldr_nil, Nat.add_zero]
      omega
  | 0, _ :: _ :: _, h => by simp at h
  | fuel + 1, a :: b :: rest, h => by
      let fs := a :: b :: rest
      have hlen : 2 ≤ fs.length := by simp [fs]
      have hm1 : (fs.take (fs.length / 2)).length ≤ 2 ^ fuel := by
        rw [List.length_take]; rw [Nat.pow_succ] at h; dsimp only [fs] at *; omega
      have hm2 : (fs.drop (fs.length / 2)).length ≤ 2 ^ fuel := by
        rw [List.length_drop]; rw [Nat.pow_succ] at h; dsimp only [fs] at *; omega
      have hne1 : fs.take (fs.length / 2) ≠ [] := by
        intro hemp
        have hL := congrArg List.length hemp
        rw [List.length_take] at hL; simp only [List.length_nil] at hL
        dsimp only [fs] at hL hlen; omega
      have hne2 : fs.drop (fs.length / 2) ≠ [] := by
        intro hemp
        have hL := congrArg List.length hemp
        rw [List.length_drop] at hL; simp only [List.length_nil] at hL
        dsimp only [fs] at hL hlen; omega
      have h1 := nc1BalOp_size_nonempty op unit hop hunit fuel (fs.take (fs.length / 2)) hm1
      have h2 := nc1BalOp_size_nonempty op unit hop hunit fuel (fs.drop (fs.length / 2)) hm2
      simp only [hne1, ↓reduceIte] at h1
      simp only [hne2, ↓reduceIte] at h2
      have h3 := hop (nc1BalOp op unit fuel (fs.take (fs.length / 2)))
        (nc1BalOp op unit fuel (fs.drop (fs.length / 2)))
      have hsum : ∀ l₁ l₂ : List NC1Formula,
          (l₁ ++ l₂).foldr (fun f acc => f.size + acc) 0 =
            l₁.foldr (fun f acc => f.size + acc) 0 + l₂.foldr (fun f acc => f.size + acc) 0 := by
        intro l₁ l₂; induction l₁ with
        | nil => simp
        | cons u us ih => simp [ih, Nat.add_assoc]
      have hfs_sum := hsum (fs.take (fs.length / 2)) (fs.drop (fs.length / 2))
      rw [List.take_append_drop] at hfs_sum
      simp only [List.cons_ne_nil, ↓reduceIte]
      dsimp only [nc1BalOp]
      dsimp only [fs] at h1 h2 h3 hfs_sum
      omega

/-- Compiles any XOR-free `AC02Formula n` into an equivalent `NC1Formula` by balancing unbounded
fan-in `AND`/`OR` gates into logarithmic-depth binary trees. -/
def ac02NoXorToNC1 {n : Nat} : AC02FregeWRPBarrier.AC02Formula n → NC1Formula
  | .var v => .input v.val
  | .const b => .const b
  | .neg φ => .neg (ac02NoXorToNC1 φ)
  | .andList fs => nc1BalOp .and (.const true) (Nat.log2 fs.length + 1) (fs.map ac02NoXorToNC1)
  | .orList fs => nc1BalOp .or (.const false) (Nat.log2 fs.length + 1) (fs.map ac02NoXorToNC1)
  | .xorList _ => .const false

private theorem ac02_size_pos {n : Nat} : ∀ φ : AC02FregeWRPBarrier.AC02Formula n, 1 ≤ φ.size
  | .var _ | .const _ => Nat.le_refl 1
  | .neg _ | .andList _ | .orList _ | .xorList _ => Nat.le_add_right 1 _

private theorem ac02_mem_sumSize {n : Nat} :
    ∀ (fs : List (AC02FregeWRPBarrier.AC02Formula n)) (ψ : AC02FregeWRPBarrier.AC02Formula n),
      ψ ∈ fs → ψ.size ≤ AC02FregeWRPBarrier.AC02Formula.size.sumSize fs
  | [], _, h => nomatch h
  | f :: rest, ψ, h => by
      dsimp only [AC02FregeWRPBarrier.AC02Formula.size.sumSize]
      rcases List.mem_cons.mp h with rfl | h'
      · exact Nat.le_add_right _ _
      · exact Nat.le_trans (ac02_mem_sumSize rest ψ h') (Nat.le_add_left _ _)

private theorem ac02_length_le_sumSize {n : Nat} :
    ∀ fs : List (AC02FregeWRPBarrier.AC02Formula n),
      fs.length ≤ AC02FregeWRPBarrier.AC02Formula.size.sumSize fs
  | [] => Nat.le_refl 0
  | f :: rest => by
      have hf := ac02_size_pos f
      have ih := ac02_length_le_sumSize rest
      dsimp only [AC02FregeWRPBarrier.AC02Formula.size.sumSize, List.length_cons]
      omega

private theorem ac02_mem_maxDepth {n : Nat} :
    ∀ (fs : List (AC02FregeWRPBarrier.AC02Formula n)) (ψ : AC02FregeWRPBarrier.AC02Formula n),
      ψ ∈ fs → ψ.depth ≤ AC02FregeWRPBarrier.AC02Formula.depth.maxDepth fs
  | [], _, h => nomatch h
  | f :: rest, ψ, h => by
      dsimp only [AC02FregeWRPBarrier.AC02Formula.depth.maxDepth]
      rcases List.mem_cons.mp h with rfl | h'
      · exact Nat.le_max_left _ _
      · exact Nat.le_trans (ac02_mem_maxDepth rest ψ h') (Nat.le_max_right _ _)

private theorem ac02_allNoXor_mem {n : Nat} :
    ∀ (fs : List (AC02FregeWRPBarrier.AC02Formula n)),
      AC02FregeWRPBarrier.AC02Formula.hasNoXor.allNoXor fs = true →
      ∀ ψ ∈ fs, ψ.hasNoXor = true
  | [], _, _, h => nomatch h
  | f :: rest, h, ψ, hm => by
      simp only [AC02FregeWRPBarrier.AC02Formula.hasNoXor.allNoXor, Bool.and_eq_true] at h
      rcases List.mem_cons.mp hm with rfl | hm'
      · exact h.1
      · exact ac02_allNoXor_mem rest h.2 ψ hm'

private theorem ac02_len_le_two_pow_log2_succ (m : Nat) : m ≤ 2 ^ (Nat.log2 m + 1) := by
  by_cases hm : m = 0
  · subst hm; exact Nat.zero_le _
  · exact Nat.le_of_lt ((Nat.log2_lt hm).mp (Nat.lt_succ_self _))

private theorem ac02NoXorToNC1_spec_aux {n : Nat} :
    ∀ (S : Nat) (φ : AC02FregeWRPBarrier.AC02Formula n), φ.size ≤ S → φ.hasNoXor = true →
      (ac02NoXorToNC1 φ).valid n = true ∧
      (ac02NoXorToNC1 φ).depth ≤ φ.depth * (Nat.log2 φ.size + 1) ∧
      (ac02NoXorToNC1 φ).size ≤ 3 ^ φ.depth * φ.size ∧
      ∀ x : Word, x.length = n →
        (ac02NoXorToNC1 φ).eval x = φ.eval (ConstructiveKarpLipton.wordAssignment x) := by
  intro S
  induction S with
  | zero =>
      intro φ hS; have := ac02_size_pos φ; omega
  | succ S ih =>
      intro φ hS hnx
      cases φ with
      | var v =>
          refine ⟨by simp only [ac02NoXorToNC1, NC1Formula.valid]; exact decide_eq_true v.isLt,
            by simp [ac02NoXorToNC1, NC1Formula.depth],
            by simp [ac02NoXorToNC1, NC1Formula.size, AC02FregeWRPBarrier.AC02Formula.depth,
              AC02FregeWRPBarrier.AC02Formula.size],
            fun x hx => ?_⟩
          have hvx : v.val < x.length := by omega
          simp [ac02NoXorToNC1, NC1Formula.eval, AC02FregeWRPBarrier.AC02Formula.eval,
            ConstructiveKarpLipton.wordAssignment, lookup, List.getElem?_eq_getElem hvx]
      | const b =>
          refine ⟨by simp [ac02NoXorToNC1, NC1Formula.valid],
            by simp [ac02NoXorToNC1, NC1Formula.depth],
            by simp [ac02NoXorToNC1, NC1Formula.size, AC02FregeWRPBarrier.AC02Formula.depth,
              AC02FregeWRPBarrier.AC02Formula.size],
            fun _ _ => by simp [ac02NoXorToNC1, NC1Formula.eval, AC02FregeWRPBarrier.AC02Formula.eval]⟩
      | neg ψ =>
          have hψS : ψ.size ≤ S := by dsimp only [AC02FregeWRPBarrier.AC02Formula.size] at hS; omega
          obtain ⟨hv, hd, hs, hev⟩ := ih ψ hψS hnx
          have hlog := nat_log2_mono_cm (show ψ.size ≤ (AC02FregeWRPBarrier.AC02Formula.neg ψ).size by
            dsimp only [AC02FregeWRPBarrier.AC02Formula.size]; omega)
          have hdp_eq : (AC02FregeWRPBarrier.AC02Formula.neg ψ).depth = ψ.depth := rfl
          refine ⟨by simp [ac02NoXorToNC1, NC1Formula.valid, hv], ?_, ?_, fun x hx => by
            simp [ac02NoXorToNC1, NC1Formula.eval, AC02FregeWRPBarrier.AC02Formula.eval, hev x hx]⟩
          · simp only [ac02NoXorToNC1, NC1Formula.depth, hdp_eq]
            exact Nat.le_trans hd (Nat.mul_le_mul_left _ (Nat.add_le_add_right hlog 1))
          · simp only [ac02NoXorToNC1, NC1Formula.size, hdp_eq, AC02FregeWRPBarrier.AC02Formula.size]
            have hpos : 1 ≤ 3 ^ ψ.depth := Nat.pow_pos (by decide)
            rw [Nat.mul_add, Nat.mul_one]; omega
      | xorList _ => cases hnx
      | andList fs =>
          have hmem_ih : ∀ ψ ∈ fs,
              (ac02NoXorToNC1 ψ).valid n = true ∧
              (ac02NoXorToNC1 ψ).depth ≤ ψ.depth * (Nat.log2 ψ.size + 1) ∧
              (ac02NoXorToNC1 ψ).size ≤ 3 ^ ψ.depth * ψ.size ∧
              ∀ x : Word, x.length = n →
                (ac02NoXorToNC1 ψ).eval x = ψ.eval (ConstructiveKarpLipton.wordAssignment x) := by
            intro ψ hψ
            have hlt := ac02_mem_sumSize fs ψ hψ
            dsimp only [AC02FregeWRPBarrier.AC02Formula.size] at hS
            exact ih ψ (by omega) (ac02_allNoXor_mem fs hnx ψ hψ)
          let D := AC02FregeWRPBarrier.AC02Formula.depth.maxDepth fs
          let sz := 1 + AC02FregeWRPBarrier.AC02Formula.size.sumSize fs
          have hlen_sz : fs.length ≤ sz := Nat.le_trans (ac02_length_le_sumSize fs) (Nat.le_add_left _ 1)
          have hlog_len : Nat.log2 fs.length ≤ Nat.log2 sz := nat_log2_mono_cm hlen_sz
          have hpow_len : (fs.map ac02NoXorToNC1).length ≤ 2 ^ (Nat.log2 fs.length + 1) := by
            rw [List.length_map]; exact ac02_len_le_two_pow_log2_succ fs.length
          refine ⟨?_, ?_, ?_, ?_⟩
          · simp only [ac02NoXorToNC1]
            exact nc1BalOp_valid .and (.const true) n
              (fun a b ha hb => by simp [NC1Formula.valid, ha, hb]) rfl _ _
              fun g hg => by
                obtain ⟨ψ, hψ, rfl⟩ := List.mem_map.mp hg
                exact (hmem_ih ψ hψ).1
          · have hbd := nc1BalOp_depth .and (.const true)
              (fun _ _ => by simp [NC1Formula.depth]; omega) rfl (Nat.log2 fs.length + 1)
              (fs.map ac02NoXorToNC1) (D * (Nat.log2 sz + 1)) fun g hg => by
                obtain ⟨ψ, hψ, rfl⟩ := List.mem_map.mp hg
                have h1 := (hmem_ih ψ hψ).2.1
                have h2 := ac02_mem_maxDepth fs ψ hψ
                have h3 := nat_log2_mono_cm (Nat.le_trans (ac02_mem_sumSize fs ψ hψ) (Nat.le_add_left _ 1))
                exact Nat.le_trans h1 (Nat.mul_le_mul h2 (Nat.add_le_add_right h3 1))
            simp only [ac02NoXorToNC1, AC02FregeWRPBarrier.AC02Formula.depth,
              AC02FregeWRPBarrier.AC02Formula.size]
            change (nc1BalOp .and (.const true) (Nat.log2 fs.length + 1) (fs.map ac02NoXorToNC1)).depth ≤
              (1 + D) * (Nat.log2 sz + 1)
            rw [Nat.add_mul, Nat.one_mul]; omega
          · have hbd := nc1BalOp_size_nonempty .and (.const true)
              (fun _ _ => by simp [NC1Formula.size]; omega) rfl (Nat.log2 fs.length + 1)
              (fs.map ac02NoXorToNC1) hpow_len
            have hfold_le : ∀ l : List (AC02FregeWRPBarrier.AC02Formula n),
                (∀ ψ ∈ l, (ac02NoXorToNC1 ψ).size ≤ 3 ^ D * ψ.size) →
                (l.map ac02NoXorToNC1).foldr (fun f acc => f.size + acc) 0 ≤
                  3 ^ D * AC02FregeWRPBarrier.AC02Formula.size.sumSize l := by
              intro l hl
              induction l with
              | nil => simp [AC02FregeWRPBarrier.AC02Formula.size.sumSize]
              | cons u us ihL =>
                  have hu := hl u List.mem_cons_self
                  have hus := ihL fun ψ hψ => hl ψ (List.mem_cons_of_mem _ hψ)
                  simp only [List.map_cons, List.foldr_cons,
                    AC02FregeWRPBarrier.AC02Formula.size.sumSize, Nat.mul_add]
                  omega
            have hsum_bd := hfold_le fs fun ψ hψ =>
              Nat.le_trans (hmem_ih ψ hψ).2.2.1
                (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (ac02_mem_maxDepth fs ψ hψ)))
            simp only [ac02NoXorToNC1, AC02FregeWRPBarrier.AC02Formula.depth,
              AC02FregeWRPBarrier.AC02Formula.size]
            change (nc1BalOp .and (.const true) (Nat.log2 fs.length + 1) (fs.map ac02NoXorToNC1)).size ≤
              3 ^ (1 + D) * (1 + AC02FregeWRPBarrier.AC02Formula.size.sumSize fs)
            have hpow3 : 3 ^ (1 + D) = 3 * 3 ^ D := by rw [Nat.add_comm, Nat.pow_succ, Nat.mul_comm]
            have hpos3 : 1 ≤ 3 ^ D := Nat.pow_pos (by decide)
            have hif : (if fs.map ac02NoXorToNC1 = [] then 1 else 0) ≤ 1 := by split <;> omega
            rw [hpow3, Nat.mul_add, Nat.mul_one, Nat.mul_assoc]
            omega
          · intro x hx
            simp only [ac02NoXorToNC1, AC02FregeWRPBarrier.AC02Formula.eval]
            rw [nc1BalOp_eval .and (.const true) (· && ·) true x
              (fun _ _ => rfl) rfl Bool.and_assoc Bool.true_and Bool.and_true _ _ hpow_len]
            have hev_list : ∀ l : List (AC02FregeWRPBarrier.AC02Formula n),
                (∀ ψ ∈ l, (ac02NoXorToNC1 ψ).eval x = ψ.eval (ConstructiveKarpLipton.wordAssignment x)) →
                (l.map ac02NoXorToNC1).foldr (fun f acc => f.eval x && acc) true =
                  AC02FregeWRPBarrier.AC02Formula.eval.evalAnd
                    (ConstructiveKarpLipton.wordAssignment x) l := by
              intro l hl
              induction l with
              | nil => rfl
              | cons u us ihL =>
                  simp only [List.map_cons, List.foldr_cons,
                    AC02FregeWRPBarrier.AC02Formula.eval.evalAnd,
                    hl u List.mem_cons_self, ihL fun ψ hψ => hl ψ (List.mem_cons_of_mem _ hψ)]
            exact hev_list fs fun ψ hψ => (hmem_ih ψ hψ).2.2.2 x hx
      | orList fs =>
          have hmem_ih : ∀ ψ ∈ fs,
              (ac02NoXorToNC1 ψ).valid n = true ∧
              (ac02NoXorToNC1 ψ).depth ≤ ψ.depth * (Nat.log2 ψ.size + 1) ∧
              (ac02NoXorToNC1 ψ).size ≤ 3 ^ ψ.depth * ψ.size ∧
              ∀ x : Word, x.length = n →
                (ac02NoXorToNC1 ψ).eval x = ψ.eval (ConstructiveKarpLipton.wordAssignment x) := by
            intro ψ hψ
            have hlt := ac02_mem_sumSize fs ψ hψ
            dsimp only [AC02FregeWRPBarrier.AC02Formula.size] at hS
            exact ih ψ (by omega) (ac02_allNoXor_mem fs hnx ψ hψ)
          let D := AC02FregeWRPBarrier.AC02Formula.depth.maxDepth fs
          let sz := 1 + AC02FregeWRPBarrier.AC02Formula.size.sumSize fs
          have hlen_sz : fs.length ≤ sz := Nat.le_trans (ac02_length_le_sumSize fs) (Nat.le_add_left _ 1)
          have hlog_len : Nat.log2 fs.length ≤ Nat.log2 sz := nat_log2_mono_cm hlen_sz
          have hpow_len : (fs.map ac02NoXorToNC1).length ≤ 2 ^ (Nat.log2 fs.length + 1) := by
            rw [List.length_map]; exact ac02_len_le_two_pow_log2_succ fs.length
          refine ⟨?_, ?_, ?_, ?_⟩
          · simp only [ac02NoXorToNC1]
            exact nc1BalOp_valid .or (.const false) n
              (fun a b ha hb => by simp [NC1Formula.valid, ha, hb]) rfl _ _
              fun g hg => by
                obtain ⟨ψ, hψ, rfl⟩ := List.mem_map.mp hg
                exact (hmem_ih ψ hψ).1
          · have hbd := nc1BalOp_depth .or (.const false)
              (fun _ _ => by simp [NC1Formula.depth]; omega) rfl (Nat.log2 fs.length + 1)
              (fs.map ac02NoXorToNC1) (D * (Nat.log2 sz + 1)) fun g hg => by
                obtain ⟨ψ, hψ, rfl⟩ := List.mem_map.mp hg
                have h1 := (hmem_ih ψ hψ).2.1
                have h2 := ac02_mem_maxDepth fs ψ hψ
                have h3 := nat_log2_mono_cm (Nat.le_trans (ac02_mem_sumSize fs ψ hψ) (Nat.le_add_left _ 1))
                exact Nat.le_trans h1 (Nat.mul_le_mul h2 (Nat.add_le_add_right h3 1))
            simp only [ac02NoXorToNC1, AC02FregeWRPBarrier.AC02Formula.depth,
              AC02FregeWRPBarrier.AC02Formula.size]
            change (nc1BalOp .or (.const false) (Nat.log2 fs.length + 1) (fs.map ac02NoXorToNC1)).depth ≤
              (1 + D) * (Nat.log2 sz + 1)
            rw [Nat.add_mul, Nat.one_mul]; omega
          · have hbd := nc1BalOp_size_nonempty .or (.const false)
              (fun _ _ => by simp [NC1Formula.size]; omega) rfl (Nat.log2 fs.length + 1)
              (fs.map ac02NoXorToNC1) hpow_len
            have hfold_le : ∀ l : List (AC02FregeWRPBarrier.AC02Formula n),
                (∀ ψ ∈ l, (ac02NoXorToNC1 ψ).size ≤ 3 ^ D * ψ.size) →
                (l.map ac02NoXorToNC1).foldr (fun f acc => f.size + acc) 0 ≤
                  3 ^ D * AC02FregeWRPBarrier.AC02Formula.size.sumSize l := by
              intro l hl
              induction l with
              | nil => simp [AC02FregeWRPBarrier.AC02Formula.size.sumSize]
              | cons u us ihL =>
                  have hu := hl u List.mem_cons_self
                  have hus := ihL fun ψ hψ => hl ψ (List.mem_cons_of_mem _ hψ)
                  simp only [List.map_cons, List.foldr_cons,
                    AC02FregeWRPBarrier.AC02Formula.size.sumSize, Nat.mul_add]
                  omega
            have hsum_bd := hfold_le fs fun ψ hψ =>
              Nat.le_trans (hmem_ih ψ hψ).2.2.1
                (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (ac02_mem_maxDepth fs ψ hψ)))
            simp only [ac02NoXorToNC1, AC02FregeWRPBarrier.AC02Formula.depth,
              AC02FregeWRPBarrier.AC02Formula.size]
            change (nc1BalOp .or (.const false) (Nat.log2 fs.length + 1) (fs.map ac02NoXorToNC1)).size ≤
              3 ^ (1 + D) * (1 + AC02FregeWRPBarrier.AC02Formula.size.sumSize fs)
            have hpow3 : 3 ^ (1 + D) = 3 * 3 ^ D := by rw [Nat.add_comm, Nat.pow_succ, Nat.mul_comm]
            have hpos3 : 1 ≤ 3 ^ D := Nat.pow_pos (by decide)
            have hif : (if fs.map ac02NoXorToNC1 = [] then 1 else 0) ≤ 1 := by split <;> omega
            rw [hpow3, Nat.mul_add, Nat.mul_one, Nat.mul_assoc]
            omega
          · intro x hx
            simp only [ac02NoXorToNC1, AC02FregeWRPBarrier.AC02Formula.eval]
            rw [nc1BalOp_eval .or (.const false) (· || ·) false x
              (fun _ _ => rfl) rfl Bool.or_assoc Bool.false_or Bool.or_false _ _ hpow_len]
            have hev_list : ∀ l : List (AC02FregeWRPBarrier.AC02Formula n),
                (∀ ψ ∈ l, (ac02NoXorToNC1 ψ).eval x = ψ.eval (ConstructiveKarpLipton.wordAssignment x)) →
                (l.map ac02NoXorToNC1).foldr (fun f acc => f.eval x || acc) false =
                  AC02FregeWRPBarrier.AC02Formula.eval.evalOr
                    (ConstructiveKarpLipton.wordAssignment x) l := by
              intro l hl
              induction l with
              | nil => rfl
              | cons u us ihL =>
                  simp only [List.map_cons, List.foldr_cons,
                    AC02FregeWRPBarrier.AC02Formula.eval.evalOr,
                    hl u List.mem_cons_self, ihL fun ψ hψ => hl ψ (List.mem_cons_of_mem _ hψ)]
            exact hev_list fs fun ψ hψ => (hmem_ih ψ hψ).2.2.2 x hx

/-- Every `AC0Witnessable` function is constructively `NC1Witnessable` (`AC⁰ ⊆ NC¹` for string
functions). -/
theorem ac0Witnessable_to_nc1Witnessable {G : Word → Word} {lenFn : Nat → Nat}
    (hG : AC0Witnessable G lenFn) : NC1Witnessable G lenFn := by
  obtain ⟨hlenG, d, k, F, hF⟩ := hG
  refine ⟨hlenG, d * k, d * (k + 1), 3 ^ d, k, fun n i => ac02NoXorToNC1 (F n i), fun n i hi => ?_⟩
  obtain ⟨hnx, hdep, hsz, hev⟩ := hF n i hi
  obtain ⟨hv, hd, hs, hev'⟩ := ac02NoXorToNC1_spec_aux (F n i).size (F n i) (Nat.le_refl _) hnx
  refine ⟨hv, ?_, ?_, fun x hx => (hev' x hx).trans (hev x hx)⟩
  · have hlog : Nat.log2 (F n i).size ≤ k * Nat.log2 (n + 2) + k := by
      have h1 := nat_log2_mono_cm hsz
      have hpow_all : ∀ m, Nat.log2 ((n + 2) ^ m) ≤ m * (Nat.log2 (n + 2) + 1) := by
        intro m
        induction m with
        | zero => simp only [Nat.pow_zero, Nat.zero_mul]; decide
        | succ m' ihm =>
            have hpos : (n + 2) ^ (m' + 1) ≠ 0 := Nat.ne_of_gt (Nat.pow_pos (by omega))
            have hlt1 : (n + 2) ^ m' < 2 ^ (Nat.log2 ((n + 2) ^ m') + 1) :=
              (Nat.log2_lt (Nat.ne_of_gt (Nat.pow_pos (by omega)))).mp (Nat.lt_succ_self _)
            have hlt2 : n + 2 < 2 ^ (Nat.log2 (n + 2) + 1) :=
              (Nat.log2_lt (by omega)).mp (Nat.lt_succ_self _)
            have hmul : (n + 2) ^ (m' + 1) <
                2 ^ ((Nat.log2 ((n + 2) ^ m') + 1) + (Nat.log2 (n + 2) + 1)) := by
              rw [Nat.pow_succ, Nat.pow_add]
              exact Nat.mul_lt_mul_of_lt_of_lt hlt1 hlt2
            have hlt3 := (Nat.log2_lt hpos).mpr hmul
            rw [Nat.add_mul, Nat.one_mul]
            clear * - ihm hlt3; omega
      have h3 := Nat.le_trans h1 (hpow_all k)
      rw [Nat.mul_add, Nat.mul_one] at h3; exact h3
    calc (ac02NoXorToNC1 (F n i)).depth
        ≤ (F n i).depth * (Nat.log2 (F n i).size + 1) := hd
      _ ≤ d * (k * Nat.log2 (n + 2) + (k + 1)) :=
          Nat.mul_le_mul hdep (by omega)
      _ = d * k * Nat.log2 (n + 2) + d * (k + 1) := by
          rw [Nat.mul_add, Nat.mul_assoc]
  · calc (ac02NoXorToNC1 (F n i)).size
        ≤ 3 ^ (F n i).depth * (F n i).size := hs
      _ ≤ 3 ^ d * (n + 2) ^ k :=
          Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hdep) hsz

/-- **Closure of `NC1Witnessable` Under Function Composition (`nc1Witnessable_comp`):**
If `G₁` (`len₁`) and `G₂` (`len₂`) are `NC1Witnessable` and `len₁` is polynomially bounded, then
`G₂ ∘ G₁` is `NC1Witnessable` with output length `fun n => len₂ (len₁ n)`. -/
theorem nc1Witnessable_comp {G₁ G₂ : Word → Word} {len₁ len₂ : Nat → Nat}
    (hG₁ : NC1Witnessable G₁ len₁) (hG₂ : NC1Witnessable G₂ len₂)
    {A₁ k₁ : Nat} (hlen₁ : ∀ n, len₁ n ≤ A₁ * (n + 2) ^ k₁) :
    NC1Witnessable (fun x => G₂ (G₁ x)) (fun n => len₂ (len₁ n)) := by
  obtain ⟨hl₁, c₁, d₁, B₁, r₁, F₁, hF₁⟩ := hG₁
  obtain ⟨hl₂, c₂, d₂, B₂, r₂, F₂, hF₂⟩ := hG₂
  refine ⟨fun x => by rw [hl₂, hl₁],
    c₂ * k₁ + c₁, c₂ * (Nat.log2 (A₁ + 2) + k₁ + 1) + d₂ + d₁,
    B₂ * (A₁ + 2) ^ r₂ * (B₁ + 1), k₁ * r₂ + r₁,
    fun n i => nc1Subst (F₁ n) (F₂ (len₁ n) i),
    fun n i hi => ?_⟩
  obtain ⟨hwf₂, hdep₂, hsz₂, hev₂⟩ := hF₂ (len₁ n) i hi
  refine ⟨nc1Subst_valid (F₁ n) n (len₁ n) (fun j hj => (hF₁ n j hj).1) _ hwf₂, ?_, ?_, ?_⟩
  · have hsub := nc1Subst_depth_le (F₁ n) (len₁ n) (c₁ * Nat.log2 (n + 2) + d₁)
      (fun j hj => (hF₁ n j hj).2.1) _ hwf₂
    have h1 : 1 ≤ (n + 2) ^ k₁ := Nat.pow_pos (by omega)
    have hle : len₁ n + 2 ≤ (A₁ + 2) * (n + 2) ^ k₁ := by
      have := hlen₁ n; rw [Nat.add_mul]; omega
    have hlog := Nat.le_trans (nat_log2_mono_cm hle) (nat_log2_poly_le (A₁ + 2) k₁ n)
    have hmul : c₂ * Nat.log2 (len₁ n + 2) ≤
        c₂ * k₁ * Nat.log2 (n + 2) + c₂ * (Nat.log2 (A₁ + 2) + k₁ + 1) := by
      calc c₂ * Nat.log2 (len₁ n + 2)
          ≤ c₂ * (k₁ * Nat.log2 (n + 2) + (Nat.log2 (A₁ + 2) + k₁ + 1)) :=
            Nat.mul_le_mul_left c₂ hlog
        _ = c₂ * k₁ * Nat.log2 (n + 2) + c₂ * (Nat.log2 (A₁ + 2) + k₁ + 1) := by
            rw [Nat.mul_add, Nat.mul_assoc]
    dsimp only
    rw [Nat.add_mul]; omega
  · have hSpos : 1 ≤ (B₁ + 1) * (n + 2) ^ r₁ :=
      Nat.mul_pos (Nat.succ_pos _) (Nat.pow_pos (by omega))
    have hsub := nc1Subst_size_le (F₁ n) (len₁ n) ((B₁ + 1) * (n + 2) ^ r₁) hSpos
      (fun j hj => Nat.le_trans (hF₁ n j hj).2.2.1 (Nat.mul_le_mul_right _ (Nat.le_succ B₁))) _ hwf₂
    have h1 : 1 ≤ (n + 2) ^ k₁ := Nat.pow_pos (by omega)
    have hle : len₁ n + 2 ≤ (A₁ + 2) * (n + 2) ^ k₁ := by
      have := hlen₁ n; rw [Nat.add_mul]; omega
    have hpow : (len₁ n + 2) ^ r₂ ≤ (A₁ + 2) ^ r₂ * (n + 2) ^ (k₁ * r₂) := by
      calc (len₁ n + 2) ^ r₂ ≤ ((A₁ + 2) * (n + 2) ^ k₁) ^ r₂ := Nat.pow_le_pow_left hle r₂
        _ = (A₁ + 2) ^ r₂ * ((n + 2) ^ k₁) ^ r₂ := Nat.mul_pow _ _ _
        _ = (A₁ + 2) ^ r₂ * (n + 2) ^ (k₁ * r₂) := by rw [← Nat.pow_mul]
    calc (nc1Subst (F₁ n) (F₂ (len₁ n) i)).size
        ≤ (F₂ (len₁ n) i).size * ((B₁ + 1) * (n + 2) ^ r₁) := hsub
      _ ≤ (B₂ * (len₁ n + 2) ^ r₂) * ((B₁ + 1) * (n + 2) ^ r₁) :=
          Nat.mul_le_mul_right _ hsz₂
      _ ≤ (B₂ * ((A₁ + 2) ^ r₂ * (n + 2) ^ (k₁ * r₂))) * ((B₁ + 1) * (n + 2) ^ r₁) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hpow)
      _ = B₂ * (A₁ + 2) ^ r₂ * (B₁ + 1) * (n + 2) ^ (k₁ * r₂ + r₁) := by
          rw [Nat.pow_add]; ring
  · intro x hx
    rw [nc1Subst_eval (F₁ n) x (G₁ x) (len₁ n) (fun j hj => (hF₁ n j hj).2.2.2 x hx) _ hwf₂]
    exact hev₂ (G₁ x) (by rw [hl₁, hx])

/-- **Closure of `AC⁰`/`NC¹` Function Composition (`nc1_closed_under_ac0_comp`):**
Composing any `AC0Witnessable` function with any `NC1Witnessable` function in either order yields
an `NC1Witnessable` function whenever the first output length is polynomially bounded. -/
theorem nc1_closed_under_ac0_comp :
    (∀ {G₁ G₂ : Word → Word} {len₁ len₂ : Nat → Nat} {A₁ k₁ : Nat},
      AC0Witnessable G₁ len₁ → NC1Witnessable G₂ len₂ →
      (∀ n, len₁ n ≤ A₁ * (n + 2) ^ k₁) →
      NC1Witnessable (fun x => G₂ (G₁ x)) (fun n => len₂ (len₁ n))) ∧
    (∀ {G₁ G₂ : Word → Word} {len₁ len₂ : Nat → Nat} {A₁ k₁ : Nat},
      NC1Witnessable G₁ len₁ → AC0Witnessable G₂ len₂ →
      (∀ n, len₁ n ≤ A₁ * (n + 2) ^ k₁) →
      NC1Witnessable (fun x => G₂ (G₁ x)) (fun n => len₂ (len₁ n))) :=
  ⟨fun h1 h2 hlen => nc1Witnessable_comp (ac0Witnessable_to_nc1Witnessable h1) h2 hlen,
   fun h1 h2 hlen => nc1Witnessable_comp h1 (ac0Witnessable_to_nc1Witnessable h2) hlen⟩

end PNP.CookMoriokaVNC1
