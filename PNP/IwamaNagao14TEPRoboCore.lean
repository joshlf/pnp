/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import PNP.TreeEvalCatalyticSpace

/-!
# Binary Tree Evaluation, Constrained Matrix Families, and DAG Read-Once BPs (`Iwama–Nagao '14`)

Core data structures, cyclic-shift permutation algebra, DAG branching programs, and the
second-leaf elimination reduction for Kazuo Iwama and Atsuki Nagao, *Read-Once Branching
Programs for Tree Evaluation Problems*, STACS 2014 (`LIPIcs` Vol. 25, pp. 409–420,
`https://doi.org/10.4230/LIPIcs.STACS.2014.409`):

1. **Binary Tree Evaluation (`FT_H(k)` with `H = h + 1`) and `TreeEvalCatalyticSpace` Bridge:**
   - Defines `LeafNode h` (`Fin h → Bool`, `2^h` leaves) and `InternalNode h` (`2^h - 1`
     internal nodes), where `h` is the internal depth and `paperHeight h = h + 1` matches
     the paper's `FT_H(k)` height convention (`H = 2` has `1` internal node and `2` leaves;
     `H = 3` has `3` internal nodes and `4` leaves).
   - Evaluates `FTInstance h k` (`evalFT`) and compiles cleanly to both
     `TreeEvalCatalyticSpace.TreeEvalTree 2 (Fin k) h` and `TreeEvalCatalyticSpace.TreeEvalBits 2 h b`.

2. **Constrained Matrix Family `\mathcal{F}_k` (`ConstrainedMatrix k`) & Cyclic Shift Symmetry:**
   - Formalizes Iwama–Nagao's `k × k` Latin-square family (`row0` bijective, `col0` bijective,
     and every row a cyclic shift of `row0`), proves exact cardinality `k! * (k - 1)!`, and
     establishes **both** row-cyclic and column-cyclic shift laws (`slicePerm`) across left and
     right descent paths.
   - Proves the prime cyclic-conjugacy bound (`card_perm_conj_addPerm_le`, `≤ k` solutions)
     and its `\mathcal{F}_k` extension (`card_constrainedMatrix_slicePerm_eq`, `≤ (k - 1)! * k`),
     plus explicit composite-`k` counterexamples (`k = 4` and `k = 6`).

3. **DAG Branching Programs (`TEPDBP`), Read-Once Invariants, and Lemmas 1–3:**
   - Defines rank-acyclic deterministic `k`-way DAG branching programs (`TEPDBP h k`), full
     syntactic read-once (`IsReadOnceTEPDBP`), leaf-only read-once (`IsLeafReadOnceTEPDBP`),
     and a shared rank-preserving `bypassBP` compiler.
   - Proves `Lemma 1` (`single_leaf_flip_ne` for `k ≥ 2`), `Lemma 2` (`mandatory_internal_label`
     and `legal_execTrace_visits_all_leaves` for `k ≥ 2`), and closed all-input `Lemma 3`
     (`reduceSecondLeaf` with arbitrary bypass constant `c₀ : Fin k`, `k^2 * leaf ≤ secondLeaf`,
     preserving `IsReadOnceTEPDBP` across non-oblivious read orders).
-/

set_option autoImplicit false

namespace PNP.IwamaNagao14TEPRoboCore

open scoped BigOperators
open PNP.TreeEvalCatalyticSpace

/-! ## Section 1: Binary Tree Evaluation `FT_H(k)` and `TreeEvalCatalyticSpace` Bridge -/

/-- Iwama–Nagao height parameter `H = h + 1` corresponding to a binary tree of internal depth `h`.
For example, `h = 0` gives `FT_1(k)` (single leaf), `h = 1` gives `FT_2(k)` (`1` internal node,
`2` leaves), and `h = 2` gives `FT_3(k)` (`3` internal nodes, `4` leaves). -/
def paperHeight (h : Nat) : Nat := h + 1

/-- Leaf node address at internal depth `h`: a length-`h` sequence of left (`false`) / right
(`true`) turns from the root (`2^h` leaves). -/
abbrev LeafNode (h : Nat) : Type := Fin h → Bool

/-- Internal node address at internal depth `h`: a depth `d < h` together with its length-`d`
path prefix from the root (`2^h - 1` internal nodes). -/
abbrev InternalNode (h : Nat) : Type := Σ d : Fin h, (Fin d.val → Bool)

/-- Second-leaf node address at internal depth `h` (`1 ≤ h`, i.e., `paperHeight h ≥ 2`):
an internal node at depth `h - 1` whose two children are leaves (`2^(h - 1)` second-leaves). -/
abbrev SecondLeaf (h : Nat) : Type := Fin (h - 1) → Bool

/-- Lift a `SecondLeaf (h + 1)` address (`Fin h → Bool`) to an `InternalNode (h + 1)` at
depth `h`. -/
def InternalNode.ofSecondLeaf {h : Nat} (i : Fin h → Bool) : InternalNode (h + 1) :=
  ⟨Fin.last h, i⟩

/-- Embed an internal node of depth `h` into the upper `h` levels of depth `h + 1`. -/
def InternalNode.lift {h : Nat} (u : InternalNode h) : InternalNode (h + 1) :=
  ⟨u.1.castSucc, u.2⟩

/-- Left leaf child of a second-leaf `i : Fin h → Bool` in a depth-`(h + 1)` tree. -/
def leftLeafOf {h : Nat} (i : Fin h → Bool) : LeafNode (h + 1) :=
  Fin.snoc i false

/-- Right leaf child of a second-leaf `i : Fin h → Bool` in a depth-`(h + 1)` tree. -/
def rightLeafOf {h : Nat} (i : Fin h → Bool) : LeafNode (h + 1) :=
  Fin.snoc i true

/-- `InternalNode.ofSecondLeaf` is injective. -/
theorem InternalNode.ofSecondLeaf_injective {h : Nat} :
    Function.Injective (InternalNode.ofSecondLeaf (h := h)) := by
  intro i₁ i₂ heq
  cases heq
  rfl

/-- `InternalNode.lift` is injective. -/
theorem InternalNode.lift_injective {h : Nat} :
    Function.Injective (InternalNode.lift (h := h)) := by
  intro ⟨d₁, p₁⟩ ⟨d₂, p₂⟩ heq
  have hd : d₁ = d₂ := Fin.castSucc_injective h (congrArg Sigma.fst heq)
  subst hd
  have hp : p₁ = p₂ := by simpa [InternalNode.lift] using heq
  subst hp
  rfl

/-- Lifted internal nodes are disjoint from second-leaf internal nodes. -/
theorem InternalNode.lift_ne_ofSecondLeaf {h : Nat} (u : InternalNode h) (i : Fin h → Bool) :
    InternalNode.lift u ≠ InternalNode.ofSecondLeaf i := by
  intro heq
  have hd := congrArg (fun x => x.1.val) heq
  simp [InternalNode.lift, InternalNode.ofSecondLeaf] at hd
  omega

/-- Left and right leaf children of second-leaves are always distinct. -/
theorem leftLeafOf_ne_rightLeafOf {h : Nat} (i₁ i₂ : Fin h → Bool) :
    leftLeafOf i₁ ≠ rightLeafOf i₂ := by
  intro heq
  have hlast := congrArg (fun f => f (Fin.last h)) heq
  simp [leftLeafOf, rightLeafOf] at hlast

/-- `leftLeafOf` is injective. -/
theorem leftLeafOf_injective {h : Nat} : Function.Injective (leftLeafOf (h := h)) := by
  intro i₁ i₂ heq
  funext t
  have h := congrArg (fun f => f t.castSucc) heq
  simpa [leftLeafOf] using h

/-- `rightLeafOf` is injective. -/
theorem rightLeafOf_injective {h : Nat} : Function.Injective (rightLeafOf (h := h)) := by
  intro i₁ i₂ heq
  funext t
  have h := congrArg (fun f => f t.castSucc) heq
  simpa [rightLeafOf] using h

/-- Classify a depth-`(h + 1)` leaf `j` by its parent `Fin.init j` and last direction bit. -/
theorem leaf_succ_cases {h : Nat} (j : LeafNode (h + 1)) :
    (j (Fin.last h) = false ∧ j = leftLeafOf (Fin.init j)) ∨
      (j (Fin.last h) = true ∧ j = rightLeafOf (Fin.init j)) := by
  cases hb : j (Fin.last h)
  · left
    refine ⟨rfl, funext fun t => ?_⟩
    induction t using Fin.lastCases with
    | last => simp [leftLeafOf, hb]
    | cast u => simp [leftLeafOf, Fin.init]
  · right
    refine ⟨rfl, funext fun t => ?_⟩
    induction t using Fin.lastCases with
    | last => simp [rightLeafOf, hb]
    | cast u => simp [rightLeafOf, Fin.init]

/-- Classify an internal node `u : InternalNode (h + 1)` as lifted or a second-leaf. -/
theorem internalNode_succ_cases {h : Nat} (u : InternalNode (h + 1)) :
    (∃ u' : InternalNode h, u = InternalNode.lift u') ∨
      (∃ i : Fin h → Bool, u = InternalNode.ofSecondLeaf i) := by
  rcases u with ⟨d, p⟩
  induction d using Fin.lastCases with
  | last =>
      exact Or.inr ⟨p, rfl⟩
  | cast d' =>
      exact Or.inl ⟨⟨d', p⟩, rfl⟩

/-- Exact leaf count `2 ^ h` of `LeafNode h`. -/
theorem card_leafNode (h : Nat) : Fintype.card (LeafNode h) = 2 ^ h := by
  simp [Fintype.card_bool, Fintype.card_fin]

/-- Exact internal-node count `2 ^ h - 1` of `InternalNode h`. -/
theorem card_internalNode (h : Nat) : Fintype.card (InternalNode h) = 2 ^ h - 1 := by
  induction h with
  | zero =>
      simp [InternalNode]
  | succ h ih =>
      let e : InternalNode (h + 1) ≃ InternalNode h ⊕ (Fin h → Bool) :=
        { toFun := fun ⟨d, p⟩ =>
            if hd : d.val < h then Sum.inl ⟨⟨d.val, hd⟩, p⟩
            else Sum.inr (fun t => p ⟨t.1, by have := d.isLt; omega⟩)
          invFun := fun
            | Sum.inl u => InternalNode.lift u
            | Sum.inr i => InternalNode.ofSecondLeaf i
          left_inv := fun ⟨d, p⟩ => by
            by_cases hd : d.val < h
            · simp only [hd, ↓reduceDIte, InternalNode.lift]
              rfl
            · have hdeq : d.val = h := by have := d.isLt; omega
              have hfin : d = Fin.last h := Fin.ext hdeq
              subst hfin
              simp only [Fin.val_last, lt_self_iff_false, ↓reduceDIte, InternalNode.ofSecondLeaf]
              rfl
          right_inv := fun
            | Sum.inl ⟨d, p⟩ => by
                simp only [InternalNode.lift, Fin.val_castSucc, d.isLt, ↓reduceDIte]
            | Sum.inr i => by
                simp only [InternalNode.ofSecondLeaf, Fin.val_last, lt_self_iff_false, ↓reduceDIte] }
      rw [Fintype.card_congr e, Fintype.card_sum, ih, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_fin]
      have hpow : 1 ≤ 2 ^ h := Nat.one_le_pow h 2 (by decide)
      rw [Nat.pow_succ']
      omega

/-- Concrete `FT_{h+1}(k)` instance: an explicit `Fin k × Fin k → Fin k` table at every internal
node and an explicit `Fin k` value at every leaf. -/
structure FTInstance (h k : Nat) where
  -- Truth table `f_i : Fin k → Fin k → Fin k` attached to each internal node `i`.
  gate : InternalNode h → (Fin k → Fin k → Fin k)
  -- Leaf value `a_j : Fin k` attached to each leaf `j`.
  leaf : LeafNode h → Fin k

/-- Bottom-up evaluation of `I : FTInstance h k` at depth `d` with `r` remaining levels (`d + r = h`),
defined by structural recursion on `r`. -/
def evalAux {h k : Nat} (I : FTInstance h k) :
    (r d : Nat) → d + r = h → (Fin d → Bool) → Fin k
  | 0, _, hdr, p =>
      I.leaf (fun t => p ⟨t.1, by omega⟩)
  | r + 1, d, hdr, p =>
      let leftV := evalAux I r (d + 1) (by omega) (Fin.snoc p false)
      let rightV := evalAux I r (d + 1) (by omega) (Fin.snoc p true)
      I.gate ⟨⟨d, by omega⟩, p⟩ leftV rightV

/-- Root output value `evalFT I : Fin k` of an `FT_{h+1}(k)` instance `I`. -/
def evalFT {h k : Nat} (I : FTInstance h k) : Fin k :=
  evalAux I h 0 (Nat.zero_add h) Fin.elim0

/-- Compile a subtree of `I : FTInstance h k` at depth `d` (`d + r = h`) into a
`TreeEvalCatalyticSpace.TreeEvalTree 2 (Fin k) r`. -/
def toTreeEvalTreeAux {h k : Nat} (I : FTInstance h k) :
    (r d : Nat) → d + r = h → (Fin d → Bool) → TreeEvalTree 2 (Fin k) r
  | 0, _, hdr, p =>
      .leaf (I.leaf (fun t => p ⟨t.1, by omega⟩))
  | r + 1, d, hdr, p =>
      .node
        (fun args => I.gate ⟨⟨d, by omega⟩, p⟩ (args 0) (args 1))
        (fun b =>
          toTreeEvalTreeAux I r (d + 1) (by omega) (Fin.snoc p (decide (b.1 = 1))))

/-- Compile `I : FTInstance h k` directly into `TreeEvalCatalyticSpace.TreeEvalTree 2 (Fin k) h`. -/
def FTInstance.toTreeEvalTree {h k : Nat} (I : FTInstance h k) : TreeEvalTree 2 (Fin k) h :=
  toTreeEvalTreeAux I h 0 (Nat.zero_add h) Fin.elim0

private theorem evalTree_toTreeEvalTreeAux {h k : Nat} (I : FTInstance h k) :
    ∀ (r d : Nat) (hdr : d + r = h) (p : Fin d → Bool),
      evalTree (toTreeEvalTreeAux I r d hdr p) = evalAux I r d hdr p
  | 0, _, _, _ => rfl
  | r + 1, d, hdr, p => by
      simp only [toTreeEvalTreeAux, evalTree, evalAux]
      have hl := evalTree_toTreeEvalTreeAux I r (d + 1) (by omega) (Fin.snoc p false)
      have hr := evalTree_toTreeEvalTreeAux I r (d + 1) (by omega) (Fin.snoc p true)
      have h0 : decide ((0 : Fin 2).1 = 1) = false := rfl
      have h1 : decide ((1 : Fin 2).1 = 1) = true := rfl
      congr 1

/-- Exact semantic preservation: `evalTree I.toTreeEvalTree = I.evalFT`. -/
theorem evalTree_toTreeEvalTree {h k : Nat} (I : FTInstance h k) :
    evalTree I.toTreeEvalTree = evalFT I :=
  evalTree_toTreeEvalTreeAux I h 0 (Nat.zero_add h) Fin.elim0

/-- Embed `Fin k` into `Fin (2 ^ b)` when `k ≤ 2 ^ b`. -/
def liftFinPow2 {k b : Nat} (hb : k ≤ 2 ^ b) (x : Fin k) : Fin (2 ^ b) :=
  ⟨x.val, Nat.lt_of_lt_of_le x.isLt hb⟩

/-- Compile a subtree of `I : FTInstance h k` at depth `d` (`d + r = h`) into
`TreeEvalBits 2 r b` whenever `1 ≤ k` and `k ≤ 2 ^ b`. -/
def toTreeEvalBitsAux {h k b : Nat} (I : FTInstance h k) (hk : 1 ≤ k) (hb : k ≤ 2 ^ b) :
    (r d : Nat) → d + r = h → (Fin d → Bool) → TreeEvalBits 2 r b
  | 0, _, _, p =>
      .leaf (liftFinPow2 hb (I.leaf (fun t => p ⟨t.1, by omega⟩)))
  | r + 1, d, hdr, p =>
      .node
        (fun args =>
          let a0 : Fin k := if h0 : (args 0).val < k then ⟨(args 0).val, h0⟩ else ⟨0, hk⟩
          let a1 : Fin k := if h1 : (args 1).val < k then ⟨(args 1).val, h1⟩ else ⟨0, hk⟩
          liftFinPow2 hb (I.gate ⟨⟨d, by omega⟩, p⟩ a0 a1))
        (fun c => toTreeEvalBitsAux I hk hb r (d + 1) (by omega) (Fin.snoc p (decide (c.1 = 1))))

/-- Compile `I : FTInstance h k` cleanly into `TreeEvalCatalyticSpace.TreeEvalBits 2 h b`
whenever `1 ≤ k` and `k ≤ 2 ^ b`, preserving `evalTree` values coordinate-wise. -/
def FTInstance.toTreeEvalBits {h k b : Nat} (I : FTInstance h k)
    (hk : 1 ≤ k) (hb : k ≤ 2 ^ b) : TreeEvalBits 2 h b :=
  toTreeEvalBitsAux I hk hb h 0 (Nat.zero_add h) Fin.elim0

private theorem evalTree_toTreeEvalBitsAux {h k b : Nat} (I : FTInstance h k)
    (hk : 1 ≤ k) (hb : k ≤ 2 ^ b) :
    ∀ (r d : Nat) (hdr : d + r = h) (p : Fin d → Bool),
      evalTree (toTreeEvalBitsAux I hk hb r d hdr p) =
        liftFinPow2 hb (evalAux I r d hdr p)
  | 0, _, _, _ => rfl
  | r + 1, d, hdr, p => by
      simp only [toTreeEvalBitsAux, evalTree, evalAux]
      have hl := evalTree_toTreeEvalBitsAux I hk hb r (d + 1) (by omega) (Fin.snoc p false)
      have hr := evalTree_toTreeEvalBitsAux I hk hb r (d + 1) (by omega) (Fin.snoc p true)
      have h0 : decide ((0 : Fin 2).1 = 1) = false := rfl
      have h1 : decide ((1 : Fin 2).1 = 1) = true := rfl
      have hev0 : evalTree (toTreeEvalBitsAux I hk hb r (d + 1) (by omega)
          (Fin.snoc p (decide ((0 : Fin 2).1 = 1)))) =
          liftFinPow2 hb (evalAux I r (d + 1) (by omega) (Fin.snoc p false)) := by
        simpa only [h0] using hl
      have hev1 : evalTree (toTreeEvalBitsAux I hk hb r (d + 1) (by omega)
          (Fin.snoc p (decide ((1 : Fin 2).1 = 1)))) =
          liftFinPow2 hb (evalAux I r (d + 1) (by omega) (Fin.snoc p true)) := by
        simpa only [h1] using hr
      have ha0 : (if h0' : (evalTree (toTreeEvalBitsAux I hk hb r (d + 1) (by omega)
          (Fin.snoc p (decide ((0 : Fin 2).1 = 1))))).val < k
          then (⟨_, h0'⟩ : Fin k) else ⟨0, hk⟩) =
          evalAux I r (d + 1) (by omega) (Fin.snoc p false) := by
        simp only [hev0, liftFinPow2, Fin.isLt, ↓reduceDIte, Fin.eta]
      have ha1 : (if h1' : (evalTree (toTreeEvalBitsAux I hk hb r (d + 1) (by omega)
          (Fin.snoc p (decide ((1 : Fin 2).1 = 1))))).val < k
          then (⟨_, h1'⟩ : Fin k) else ⟨0, hk⟩) =
          evalAux I r (d + 1) (by omega) (Fin.snoc p true) := by
        simp only [hev1, liftFinPow2, Fin.isLt, ↓reduceDIte, Fin.eta]
      rw [ha0, ha1]

/-- Exact semantic preservation for `FTInstance.toTreeEvalBits`: evaluating the compiled
`TreeEvalBits 2 h b` tree equals `liftFinPow2 hb (evalFT I)`. -/
theorem evalTree_toTreeEvalBits {h k b : Nat} (I : FTInstance h k)
    (hk : 1 ≤ k) (hb : k ≤ 2 ^ b) :
    evalTree (I.toTreeEvalBits hk hb) = liftFinPow2 hb (evalFT I) :=
  evalTree_toTreeEvalBitsAux I hk hb h 0 (Nat.zero_add h) Fin.elim0

/-! ## Section 2: Constrained Matrix Family `\mathcal{F}_k` & Cyclic-Shift Algebra -/

/-- Addition modulo `k` on `Fin k` (without needing `[NeZero k]`). -/
def addFin {k : Nat} (a b : Fin k) : Fin k :=
  ⟨(a.val + b.val) % k, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) a.isLt)⟩

/-- Subtraction modulo `k` on `Fin k` (without needing `[NeZero k]`). -/
def subFin {k : Nat} (a b : Fin k) : Fin k :=
  ⟨(a.val + (k - b.val)) % k, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) a.isLt)⟩

/-- Natural multiple modulo `k` on `Fin k`. -/
def nsmulFin {k : Nat} (n : Nat) (a : Fin k) : Fin k :=
  ⟨(n * a.val) % k, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) a.isLt)⟩

/-- Commutativity of `addFin`. -/
theorem addFin_comm {k : Nat} (a b : Fin k) : addFin a b = addFin b a := by
  apply Fin.ext
  change (a.val + b.val) % k = (b.val + a.val) % k
  rw [Nat.add_comm]

/-- Associativity of `addFin`. -/
theorem addFin_assoc {k : Nat} (a b c : Fin k) :
    addFin (addFin a b) c = addFin a (addFin b c) := by
  apply Fin.ext
  change ((a.val + b.val) % k + c.val) % k = (a.val + (b.val + c.val) % k) % k
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
  conv_rhs => rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]

/-- Zero-right identity of `addFin`. -/
theorem addFin_zero {k : Nat} (hk : 1 ≤ k) (a : Fin k) :
    addFin a ⟨0, hk⟩ = a := by
  apply Fin.ext
  change (a.val + 0) % k = a.val
  rw [Nat.add_zero, Nat.mod_eq_of_lt a.isLt]

/-- Zero-left identity of `addFin`. -/
theorem zero_addFin {k : Nat} (hk : 1 ≤ k) (a : Fin k) :
    addFin ⟨0, hk⟩ a = a := by
  rw [addFin_comm, addFin_zero hk]

/-- Cancellation `addFin (subFin a b) b = a`. -/
theorem subFin_addFin_cancel {k : Nat} (a b : Fin k) :
    addFin (subFin a b) b = a := by
  apply Fin.ext
  change ((a.val + (k - b.val)) % k + b.val) % k = a.val
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc,
    Nat.sub_add_cancel (Nat.le_of_lt b.isLt), Nat.add_mod_right, Nat.mod_eq_of_lt a.isLt]

/-- Cancellation `subFin (addFin a b) b = a`. -/
theorem addFin_subFin_cancel {k : Nat} (a b : Fin k) :
    subFin (addFin a b) b = a := by
  apply Fin.ext
  change ((a.val + b.val) % k + (k - b.val)) % k = a.val
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc,
    Nat.add_sub_cancel' (Nat.le_of_lt b.isLt), Nat.add_mod_right, Nat.mod_eq_of_lt a.isLt]

/-- Identity `subFin a a = 0`. -/
theorem subFin_self {k : Nat} (hk : 1 ≤ k) (a : Fin k) :
    subFin a a = ⟨0, hk⟩ := by
  apply Fin.ext
  change (a.val + (k - a.val)) % k = 0
  rw [Nat.add_sub_cancel' (Nat.le_of_lt a.isLt), Nat.mod_self]

/-- Zero characterization `subFin a b = 0 ↔ a = b`. -/
theorem subFin_eq_zero_iff {k : Nat} (hk : 1 ≤ k) (a b : Fin k) :
    subFin a b = ⟨0, hk⟩ ↔ a = b := by
  constructor
  · intro h
    have := congrArg (fun x => addFin x b) h
    rw [subFin_addFin_cancel, zero_addFin hk] at this
    exact this
  · intro h; subst h; exact subFin_self hk a

/-- Rearrangement `subFin (addFin a b) c = addFin a (subFin b c)`. -/
theorem subFin_addFin_assoc {k : Nat} (a b c : Fin k) :
    subFin (addFin a b) c = addFin a (subFin b c) := by
  apply Fin.ext
  change ((a.val + b.val) % k + (k - c.val)) % k = (a.val + (b.val + (k - c.val)) % k) % k
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
  conv_rhs => rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]

/-- Left cancellation for `addFin`. -/
theorem addFin_left_cancel {k : Nat} (a b₁ b₂ : Fin k) :
    addFin a b₁ = addFin a b₂ → b₁ = b₂ := by
  intro h
  have h1 := congrArg (fun x => subFin x a) h
  rw [addFin_comm a b₁, addFin_comm a b₂, addFin_subFin_cancel, addFin_subFin_cancel] at h1
  exact h1

/-- Left cancellation `subFin (addFin a b) a = b`. -/
theorem addFin_subFin_left_cancel {k : Nat} (a b : Fin k) :
    subFin (addFin a b) a = b := by
  rw [addFin_comm, addFin_subFin_cancel]

/-- Cancellation `addFin a (subFin b a) = b`. -/
theorem addFin_subFin_add_cancel {k : Nat} (a b : Fin k) :
    addFin a (subFin b a) = b := by
  rw [addFin_comm, subFin_addFin_cancel]

/-- Difference telescoping `addFin (subFin b a) (subFin a c) = subFin b c`. -/
theorem subFin_add_subFin {k : Nat} (a b c : Fin k) :
    addFin (subFin b a) (subFin a c) = subFin b c := by
  have h1 : addFin (addFin (subFin b a) (subFin a c)) c = addFin (subFin b c) c := by
    rw [addFin_assoc, subFin_addFin_cancel, subFin_addFin_cancel, subFin_addFin_cancel]
  exact addFin_left_cancel c _ _ (by rw [addFin_comm c, h1, addFin_comm])

/-- Difference cancellation `subFin (addFin a c) (addFin b c) = subFin a b`. -/
theorem subFin_addFin_right {k : Nat} (a b c : Fin k) :
    subFin (addFin a c) (addFin b c) = subFin a b := by
  have h1 : addFin (subFin (addFin a c) (addFin b c)) (addFin b c) =
      addFin (subFin a b) (addFin b c) := by
    rw [subFin_addFin_cancel, ← addFin_assoc, subFin_addFin_cancel]
  exact addFin_left_cancel (addFin b c) _ _ (by rw [addFin_comm, h1, addFin_comm])

/-- Recurrence `addFin (nsmulFin n c) c = nsmulFin (n + 1) c`. -/
theorem addFin_nsmulFin {k : Nat} (n : Nat) (c : Fin k) :
    addFin (nsmulFin n c) c = nsmulFin (n + 1) c := by
  apply Fin.ext
  change ((n * c.val) % k + c.val) % k = ((n + 1) * c.val) % k
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_one_mul]

/-- Zero multiple `nsmulFin 0 c = ⟨0, hk⟩`. -/
theorem nsmulFin_zero {k : Nat} (hk : 1 ≤ k) (c : Fin k) :
    nsmulFin 0 c = ⟨0, hk⟩ := by
  apply Fin.ext
  change (0 * c.val) % k = 0
  rw [Nat.zero_mul, Nat.zero_mod]

/-- Cyclic shift permutation `δ^c : x ↦ addFin x c` on `Fin k`. -/
def addPerm {k : Nat} (c : Fin k) : Equiv.Perm (Fin k) where
  toFun x := addFin x c
  invFun x := subFin x c
  left_inv x := addFin_subFin_cancel x c
  right_inv x := subFin_addFin_cancel x c

/-- Evaluation of `addPerm`. -/
@[simp] theorem addPerm_apply {k : Nat} (c x : Fin k) :
    addPerm c x = addFin x c := rfl

/-- Composition of cyclic shift permutations. -/
theorem addPerm_mul {k : Nat} (c₁ c₂ : Fin k) :
    addPerm c₁ * addPerm c₂ = addPerm (addFin c₁ c₂) := by
  ext x
  simp only [Equiv.Perm.mul_apply, addPerm_apply, addFin_assoc, addFin_comm c₂ c₁]

/-- Cyclic shift by `0` is the identity permutation. -/
theorem addPerm_zero {k : Nat} (hk : 1 ≤ k) : addPerm ⟨0, hk⟩ = 1 := by
  ext x
  simp only [addPerm_apply, addFin_zero hk, Equiv.Perm.one_apply]

/-- A function `g : Fin k → Fin k → Fin k` lies in Iwama–Nagao's constrained Latin-square
family `\mathcal{F}_k` (`1 ≤ k`) when row `0` is a permutation, column `0` is a permutation,
and every row is a cyclic shift of row `0`. -/
structure ConstrainedMatrix (k : Nat) where
  -- Matrix entries `mat r c`.
  mat : Fin k → Fin k → Fin k
  -- Positivity `1 ≤ k`.
  hk : 1 ≤ k
  -- First row is a bijection on `Fin k`.
  row0_bij : Function.Bijective (fun c => mat ⟨0, hk⟩ c)
  -- First column is a bijection on `Fin k`.
  col0_bij : Function.Bijective (fun r => mat r ⟨0, hk⟩)
  -- Every row is a cyclic shift of the first row.
  row_cyclic : ∀ r : Fin k, ∃ l : Fin k, ∀ c : Fin k, mat r c = addFin (mat ⟨0, hk⟩ c) l

instance {k : Nat} : DecidableEq (ConstrainedMatrix k) := fun a b =>
  if h : a.mat = b.mat then
    isTrue (by
      rcases a with ⟨ma, hka, r0a, c0a, rca⟩
      rcases b with ⟨mb, hkb, r0b, c0b, rcb⟩
      subst h
      rfl)
  else
    isFalse (fun hEq => h (congrArg ConstrainedMatrix.mat hEq))

/-- Closed-form matrix entry formula: `X r c = X 0 c + X r 0 - X 0 0 (mod k)`. -/
theorem ConstrainedMatrix.mat_eq_row0_add_col0 {k : Nat} (X : ConstrainedMatrix k)
    (r c : Fin k) :
    X.mat r c = addFin (X.mat ⟨0, X.hk⟩ c) (subFin (X.mat r ⟨0, X.hk⟩) (X.mat ⟨0, X.hk⟩ ⟨0, X.hk⟩)) := by
  obtain ⟨l, hl⟩ := X.row_cyclic r
  have hl0 := hl ⟨0, X.hk⟩
  have hl_eq : l = subFin (X.mat r ⟨0, X.hk⟩) (X.mat ⟨0, X.hk⟩ ⟨0, X.hk⟩) := by
    rw [hl0, addFin_subFin_left_cancel]
  rw [← hl_eq]
  exact hl c

/-- Extensionality for `ConstrainedMatrix k`: equality of matrices implies equality. -/
theorem ConstrainedMatrix.ext {k : Nat} {X Y : ConstrainedMatrix k}
    (h : X.mat = Y.mat) : X = Y := by
  rcases X with ⟨mx, hkx, _⟩
  rcases Y with ⟨my, hky, _⟩
  subst h
  rfl

/-- Bijectivity of shifting a bijection by a constant. -/
private theorem addFin_comp_bijective {k : Nat} (f : Fin k → Fin k) (hf : Function.Bijective f)
    (d : Fin k) : Function.Bijective (fun x => addFin (f x) d) := by
  refine ⟨fun x₁ x₂ h => hf.injective ?_, fun y => ?_⟩
  · have := congrArg (fun z => subFin z d) h
    simpa only [addFin_subFin_cancel] using this
  · obtain ⟨x, hx⟩ := hf.surjective (subFin y d)
    exact ⟨x, by dsimp only; rw [hx, subFin_addFin_cancel]⟩

/-- Every row `r` of `X : ConstrainedMatrix k` is a permutation in `Equiv.Perm (Fin k)`. -/
noncomputable def ConstrainedMatrix.rowPerm {k : Nat} (X : ConstrainedMatrix k) (r : Fin k) :
    Equiv.Perm (Fin k) :=
  Equiv.ofBijective (fun c => X.mat r c) (by
    obtain ⟨l, hl⟩ := X.row_cyclic r
    have hfun : (fun c => X.mat r c) = fun c => addFin (X.mat ⟨0, X.hk⟩ c) l := funext hl
    rw [hfun]
    exact addFin_comp_bijective _ X.row0_bij l)

/-- Evaluation of `ConstrainedMatrix.rowPerm`. -/
@[simp] theorem ConstrainedMatrix.rowPerm_apply {k : Nat} (X : ConstrainedMatrix k) (r c : Fin k) :
    X.rowPerm r c = X.mat r c := rfl

/-- Every column `c` of `X : ConstrainedMatrix k` is ALSO a cyclic shift of column `0`, hence
a permutation in `Equiv.Perm (Fin k)` (`[E-IN14-1]`). -/
theorem ConstrainedMatrix.col_cyclic {k : Nat} (X : ConstrainedMatrix k) (c : Fin k) :
    ∀ r : Fin k,
      X.mat r c = addFin (X.mat r ⟨0, X.hk⟩) (subFin (X.mat ⟨0, X.hk⟩ c) (X.mat ⟨0, X.hk⟩ ⟨0, X.hk⟩)) := by
  intro r
  rw [X.mat_eq_row0_add_col0 r c]
  rw [addFin_comm (X.mat ⟨0, X.hk⟩ c), ← subFin_addFin_assoc, addFin_comm (X.mat r ⟨0, X.hk⟩),
    subFin_addFin_assoc, addFin_comm (subFin _ _)]

/-- Every column `c` of `X : ConstrainedMatrix k` is a permutation in `Equiv.Perm (Fin k)`. -/
noncomputable def ConstrainedMatrix.colPerm {k : Nat} (X : ConstrainedMatrix k) (c : Fin k) :
    Equiv.Perm (Fin k) :=
  Equiv.ofBijective (fun r => X.mat r c) (by
    have hfun : (fun r => X.mat r c) = fun r =>
        addFin (X.mat r ⟨0, X.hk⟩) (subFin (X.mat ⟨0, X.hk⟩ c) (X.mat ⟨0, X.hk⟩ ⟨0, X.hk⟩)) :=
      funext (X.col_cyclic c)
    rw [hfun]
    exact addFin_comp_bijective _ X.col0_bij _)

/-- Evaluation of `ConstrainedMatrix.colPerm`. -/
@[simp] theorem ConstrainedMatrix.colPerm_apply {k : Nat} (X : ConstrainedMatrix k) (c r : Fin k) :
    X.colPerm c r = X.mat r c := rfl

/-- Unified directional slice permutation: `dir = true` yields row `a` (`fun x => X.mat a x`,
used when descending to a right child with left sibling value `a`); `dir = false` yields
column `a` (`fun x => X.mat x a`, used when descending to a left child with right sibling `a`). -/
noncomputable def ConstrainedMatrix.slicePerm {k : Nat} (X : ConstrainedMatrix k)
    (dir : Bool) (a : Fin k) : Equiv.Perm (Fin k) :=
  if dir then X.rowPerm a else X.colPerm a

/-- Evaluation of `ConstrainedMatrix.slicePerm`. -/
theorem ConstrainedMatrix.slicePerm_apply {k : Nat} (X : ConstrainedMatrix k)
    (dir : Bool) (a x : Fin k) :
    X.slicePerm dir a x = if dir then X.mat a x else X.mat x a := by
  cases dir <;> simp [ConstrainedMatrix.slicePerm]

/-- Both row slices (`dir = true`) and column slices (`dir = false`) obey the cyclic-shift law
`slicePerm X dir b = addPerm d * slicePerm X dir a`, with `d ≠ 0` whenever `a ≠ b`. -/
theorem ConstrainedMatrix.slicePerm_cyclic {k : Nat} (X : ConstrainedMatrix k)
    (dir : Bool) (a b : Fin k) :
    let d := if dir then subFin (X.mat b ⟨0, X.hk⟩) (X.mat a ⟨0, X.hk⟩)
             else subFin (X.mat ⟨0, X.hk⟩ b) (X.mat ⟨0, X.hk⟩ a)
    X.slicePerm dir b = addPerm d * X.slicePerm dir a ∧ (a ≠ b → d ≠ ⟨0, X.hk⟩) := by
  cases dir with
  | true =>
      dsimp only
      refine ⟨?_, fun hab hd => hab ?_⟩
      · ext x
        simp only [Equiv.Perm.mul_apply, addPerm_apply, ConstrainedMatrix.slicePerm_apply, ↓reduceIte]
        rw [X.mat_eq_row0_add_col0 a x, addFin_assoc,
          addFin_comm (subFin (X.mat a ⟨0, X.hk⟩) _), subFin_add_subFin,
          ← X.mat_eq_row0_add_col0 b x]
      · exact X.col0_bij.injective ((subFin_eq_zero_iff X.hk _ _).mp hd).symm
  | false =>
      dsimp only
      refine ⟨?_, fun hab hd => hab ?_⟩
      · ext x
        simp only [Equiv.Perm.mul_apply, addPerm_apply, ConstrainedMatrix.slicePerm_apply,
          Bool.false_eq_true, ↓reduceIte]
        rw [X.col_cyclic a x, addFin_assoc,
          addFin_comm (subFin (X.mat ⟨0, X.hk⟩ a) _), subFin_add_subFin,
          ← X.col_cyclic b x]
      · exact X.row0_bij.injective ((subFin_eq_zero_iff X.hk _ _).mp hd).symm

/-- Construct a `ConstrainedMatrix k` from an arbitrary `slicePerm` (`π`) at `(dir, a)` and
an offset permutation `diffs : Equiv.Perm (Fin k)` satisfying `diffs a = 0`. -/
def ConstrainedMatrix.ofSliceDecomp {k : Nat} (hk : 1 ≤ k) (dir : Bool) (a : Fin k)
    (π : Equiv.Perm (Fin k)) (diffs : { d : Equiv.Perm (Fin k) // d a = ⟨0, hk⟩ }) :
    ConstrainedMatrix k where
  mat r c := if dir then addFin (π c) (diffs.1 r) else addFin (π r) (diffs.1 c)
  hk := hk
  row0_bij := by
    cases dir
    · have hfun : (fun c => addFin (π ⟨0, hk⟩) (diffs.1 c)) =
          fun c => addFin (diffs.1 c) (π ⟨0, hk⟩) := funext fun c => addFin_comm _ _
      simpa [hfun] using addFin_comp_bijective _ diffs.1.bijective (π ⟨0, hk⟩)
    · simpa using addFin_comp_bijective _ π.bijective (diffs.1 ⟨0, hk⟩)
  col0_bij := by
    cases dir
    · simpa using addFin_comp_bijective _ π.bijective (diffs.1 ⟨0, hk⟩)
    · have hfun : (fun r => addFin (π ⟨0, hk⟩) (diffs.1 r)) =
          fun r => addFin (diffs.1 r) (π ⟨0, hk⟩) := funext fun r => addFin_comm _ _
      simpa [hfun] using addFin_comp_bijective _ diffs.1.bijective (π ⟨0, hk⟩)
  row_cyclic r := by
    cases dir
    · refine ⟨subFin (π r) (π ⟨0, hk⟩), fun c => ?_⟩
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [addFin_comm (π ⟨0, hk⟩) (diffs.1 c), addFin_assoc, addFin_comm (diffs.1 c),
        addFin_subFin_add_cancel]
    · refine ⟨subFin (diffs.1 r) (diffs.1 ⟨0, hk⟩), fun c => ?_⟩
      simp only [↓reduceIte]
      rw [addFin_assoc, addFin_subFin_add_cancel]

/-- Canonical equivalence decomposing `ConstrainedMatrix k` into `(slicePerm X dir a, diffs)`
where `diffs : Equiv.Perm (Fin k)` fixes `diffs a = 0`. -/
noncomputable def ConstrainedMatrix.sliceDecomp {k : Nat} (hk : 1 ≤ k) (dir : Bool) (a : Fin k) :
    ConstrainedMatrix k ≃
      Equiv.Perm (Fin k) × { d : Equiv.Perm (Fin k) // d a = ⟨0, hk⟩ } where
  toFun X :=
    let π := X.slicePerm dir a
    let dFun : Fin k → Fin k := fun b =>
      if dir then subFin (X.mat b ⟨0, X.hk⟩) (X.mat a ⟨0, X.hk⟩)
      else subFin (X.mat ⟨0, X.hk⟩ b) (X.mat ⟨0, X.hk⟩ a)
    let hdBij : Function.Bijective dFun := by
      cases dir
      · refine ⟨fun b₁ b₂ h => X.row0_bij.injective ?_, fun y => ?_⟩
        · have := congrArg (fun z => addFin z (X.mat ⟨0, X.hk⟩ a)) h
          simpa [dFun, subFin_addFin_cancel] using this
        · obtain ⟨b, hb⟩ := X.row0_bij.surjective (addFin y (X.mat ⟨0, X.hk⟩ a))
          exact ⟨b, by simp [dFun, hb, addFin_subFin_cancel]⟩
      · refine ⟨fun b₁ b₂ h => X.col0_bij.injective ?_, fun y => ?_⟩
        · have := congrArg (fun z => addFin z (X.mat a ⟨0, X.hk⟩)) h
          simpa [dFun, subFin_addFin_cancel] using this
        · obtain ⟨b, hb⟩ := X.col0_bij.surjective (addFin y (X.mat a ⟨0, X.hk⟩))
          exact ⟨b, by simp [dFun, hb, addFin_subFin_cancel]⟩
    ⟨π, ⟨Equiv.ofBijective dFun hdBij, by cases dir <;> simp [dFun, subFin_self hk]⟩⟩
  invFun pr := ConstrainedMatrix.ofSliceDecomp hk dir a pr.1 pr.2
  left_inv X := by
    apply ConstrainedMatrix.ext
    funext r c
    cases dir with
    | true =>
        simp only [ConstrainedMatrix.ofSliceDecomp, ↓reduceIte,
          ConstrainedMatrix.slicePerm_apply, Equiv.ofBijective_apply]
        rw [X.mat_eq_row0_add_col0 a c, addFin_assoc,
          addFin_comm (subFin (X.mat a ⟨0, X.hk⟩) _), subFin_add_subFin,
          ← X.mat_eq_row0_add_col0 r c]
    | false =>
        simp only [ConstrainedMatrix.ofSliceDecomp, Bool.false_eq_true, ↓reduceIte,
          ConstrainedMatrix.slicePerm_apply, Equiv.ofBijective_apply]
        rw [X.col_cyclic a r, addFin_assoc,
          addFin_comm (subFin (X.mat ⟨0, X.hk⟩ a) _), subFin_add_subFin,
          ← X.col_cyclic c r]
  right_inv pr := by
    rcases pr with ⟨π, ⟨d, hd⟩⟩
    ext x
    · simp only [ConstrainedMatrix.ofSliceDecomp, ConstrainedMatrix.slicePerm_apply]
      cases dir <;> simp [hd, addFin_zero hk]
    · simp only [ConstrainedMatrix.ofSliceDecomp]
      cases dir with
      | false =>
          rw [Equiv.ofBijective_apply]
          simp only [Bool.false_eq_true, ↓reduceIte]
          rw [addFin_comm (π ⟨0, hk⟩) (d x), addFin_comm (π ⟨0, hk⟩) (d a),
            subFin_addFin_right, hd]
          have h0 : subFin (d x) ⟨0, hk⟩ = d x := by
            have h1 := addFin_subFin_cancel (d x) ⟨0, hk⟩
            rwa [addFin_zero hk] at h1
          exact congrArg Fin.val h0
      | true =>
          rw [Equiv.ofBijective_apply]
          simp only [↓reduceIte]
          rw [addFin_comm (π ⟨0, hk⟩) (d x), addFin_comm (π ⟨0, hk⟩) (d a),
            subFin_addFin_right, hd]
          have h0 : subFin (d x) ⟨0, hk⟩ = d x := by
            have h1 := addFin_subFin_cancel (d x) ⟨0, hk⟩
            rwa [addFin_zero hk] at h1
          exact congrArg Fin.val h0

/-- Key slice-permutation formula under `sliceDecomp`. -/
theorem ConstrainedMatrix.slicePerm_of_sliceDecomp {k : Nat} (hk : 1 ≤ k) (dir : Bool) (a b : Fin k)
    (X : ConstrainedMatrix k) :
    let pr := ConstrainedMatrix.sliceDecomp hk dir a X
    X.slicePerm dir b = addPerm (pr.2.1 b) * pr.1 := by
  ext x
  have hinv := ((ConstrainedMatrix.sliceDecomp hk dir a).left_inv X).symm
  have hm : X.mat = (ConstrainedMatrix.ofSliceDecomp hk dir a
      (ConstrainedMatrix.sliceDecomp hk dir a X).1
      (ConstrainedMatrix.sliceDecomp hk dir a X).2).mat := congrArg ConstrainedMatrix.mat hinv
  cases dir with
  | true =>
      simp only [ConstrainedMatrix.slicePerm_apply, ↓reduceIte, Equiv.Perm.mul_apply, addPerm_apply]
      have hrc := congrFun (congrFun hm b) x
      exact congrArg Fin.val (by simpa [ConstrainedMatrix.ofSliceDecomp] using hrc)
  | false =>
      simp only [ConstrainedMatrix.slicePerm_apply, Bool.false_eq_true, ↓reduceIte,
        Equiv.Perm.mul_apply, addPerm_apply]
      have hrc := congrFun (congrFun hm x) b
      exact congrArg Fin.val (by simpa [ConstrainedMatrix.ofSliceDecomp] using hrc)

private theorem finsetPermZeroCard {k : Nat} (hk : 1 ≤ k) (a : Fin k) :
    Fintype.card { d : Equiv.Perm (Fin k) // d a = ⟨0, hk⟩ } = Nat.factorial (k - 1) := by
  have hk_mul : k * Fintype.card { d : Equiv.Perm (Fin k) // d a = ⟨0, hk⟩ } =
      Nat.factorial k := by
    let e : Equiv.Perm (Fin k) ≃ Fin k × { d : Equiv.Perm (Fin k) // d a = ⟨0, hk⟩ } :=
      { toFun := fun p =>
          ⟨p a, ⟨addPerm (subFin ⟨0, hk⟩ (p a)) * p, by
            simp only [Equiv.Perm.mul_apply, addPerm_apply]
            exact addFin_subFin_add_cancel (p a) ⟨0, hk⟩⟩⟩
        invFun := fun ⟨y, ⟨d, _⟩⟩ => addPerm y * d
        left_inv := fun p => by
          dsimp only
          rw [← mul_assoc, addPerm_mul, addFin_subFin_add_cancel, addPerm_zero hk, one_mul]
        right_inv := fun ⟨y, ⟨d, hd⟩⟩ => by
          apply Prod.ext
          · dsimp only
            rw [Equiv.Perm.mul_apply, addPerm_apply, hd, zero_addFin hk]
          · apply Subtype.ext
            dsimp only
            rw [Equiv.Perm.mul_apply, addPerm_apply, hd, zero_addFin hk, ← mul_assoc,
              addPerm_mul, subFin_addFin_cancel, addPerm_zero hk, one_mul] }
    have hcard_e : Fintype.card (Equiv.Perm (Fin k)) =
        k * Fintype.card { d : Equiv.Perm (Fin k) // d a = ⟨0, hk⟩ } := by
      rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_fin]
    rw [Fintype.card_perm, Fintype.card_fin] at hcard_e
    exact hcard_e.symm
  have hfact : Nat.factorial k = k * Nat.factorial (k - 1) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
    simp [Nat.factorial_succ]
  rw [hfact] at hk_mul
  exact Nat.eq_of_mul_eq_mul_left hk hk_mul

noncomputable instance {k : Nat} : Fintype (ConstrainedMatrix k) :=
  if hk : 1 ≤ k then
    Fintype.ofEquiv _ (ConstrainedMatrix.sliceDecomp hk true ⟨0, hk⟩).symm
  else
    ⟨∅, fun X => absurd X.hk hk⟩

/-- Exact cardinality `|\mathcal{F}_k| = k! * (k - 1)!` of `ConstrainedMatrix k`. -/
theorem card_constrainedMatrix {k : Nat} (hk : 1 ≤ k) :
    Fintype.card (ConstrainedMatrix k) = Nat.factorial k * Nat.factorial (k - 1) := by
  rw [Fintype.card_congr (ConstrainedMatrix.sliceDecomp hk true ⟨0, hk⟩),
    Fintype.card_prod, Fintype.card_perm, Fintype.card_fin, finsetPermZeroCard hk]

/-- Modular addition table `(r, c) ↦ r + c mod k`, witnessing `ConstrainedMatrix k` for `1 ≤ k`. -/
def addMatrix {k : Nat} (hk : 1 ≤ k) : ConstrainedMatrix k where
  mat r c := addFin r c
  hk := hk
  row0_bij := by
    have hfun : (fun c => addFin ⟨0, hk⟩ c) = id := funext (zero_addFin hk)
    rw [hfun]
    exact Function.bijective_id
  col0_bij := by
    have hfun : (fun r => addFin r ⟨0, hk⟩) = id := funext (addFin_zero hk)
    rw [hfun]
    exact Function.bijective_id
  row_cyclic r := ⟨r, fun c => by rw [zero_addFin hk, addFin_comm]⟩

/-- Prime cyclic-conjugacy bound (`Lemma 5` algebraic core): when `k` is prime and `c ≠ 0`,
at most `k` permutations `π : Equiv.Perm (Fin k)` satisfy `π * δ_star = addPerm c * π`. -/
theorem card_perm_conj_addPerm_le {k : Nat} (hp : Nat.Prime k) (c : Fin k)
    (hc : c ≠ ⟨0, hp.pos⟩) (δ_star : Equiv.Perm (Fin k)) :
    (Finset.univ.filter fun π : Equiv.Perm (Fin k) => π * δ_star = addPerm c * π).card ≤ k := by
  let S := Finset.univ.filter fun π : Equiv.Perm (Fin k) => π * δ_star = addPerm c * π
  have hiter : ∀ (π : Equiv.Perm (Fin k)) (hπ : π ∈ S) (n : Nat),
      π ((δ_star ^ n) ⟨0, hp.pos⟩) = addFin (π ⟨0, hp.pos⟩) (nsmulFin n c) := by
    intro π hπ n
    have heq : π * δ_star = addPerm c * π := (Finset.mem_filter.mp hπ).2
    induction n with
    | zero =>
        simp [nsmulFin_zero hp.pos, addFin_zero hp.pos]
    | succ n ih =>
        have hstep : (π * δ_star) ((δ_star ^ n) ⟨0, hp.pos⟩) =
            (addPerm c * π) ((δ_star ^ n) ⟨0, hp.pos⟩) := congrFun (congrArg DFunLike.coe heq) _
        have hpow : (δ_star ^ (n + 1)) ⟨0, hp.pos⟩ = δ_star ((δ_star ^ n) ⟨0, hp.pos⟩) := by
          rw [pow_succ', Equiv.Perm.mul_apply]
        rw [hpow]
        change (π * δ_star) ((δ_star ^ n) ⟨0, hp.pos⟩) = _
        rw [hstep, Equiv.Perm.mul_apply, addPerm_apply, ih, addFin_assoc, addFin_nsmulFin]
  change S.card ≤ k
  by_cases hne : S = ∅
  · simp [hne]
  · obtain ⟨π₀, hπ₀⟩ := Finset.nonempty_iff_ne_empty.mpr hne
    have hinj_pow : Function.Injective (fun m : Fin k => (δ_star ^ m.val) ⟨0, hp.pos⟩) := by
      intro m₁ m₂ hm
      have h1 := congrArg π₀ hm
      rw [hiter π₀ hπ₀ m₁.val, hiter π₀ hπ₀ m₂.val] at h1
      have hmul := addFin_left_cancel (π₀ ⟨0, hp.pos⟩) _ _ h1
      have hm_eq : (m₁.val * c.val) % k = (m₂.val * c.val) % k := congrArg Fin.val hmul
      have hcancel : ∀ a b : Nat, a < k → b < k → b ≤ a →
          (a * c.val) % k = (b * c.val) % k → a = b := by
        intro a b ha hb hle heq
        have hdvd_diff : k ∣ (a - b) * c.val := by
          have hsub : a * c.val = (a - b) * c.val + b * c.val := by
            rw [← Nat.add_mul, Nat.sub_add_cancel hle]
          apply Nat.dvd_of_mod_eq_zero
          have hmod_add : (((a - b) * c.val) % k + (b * c.val) % k) % k = (b * c.val) % k := by
            rw [← Nat.add_mod, ← hsub, heq]
          have hlt : (b * c.val) % k < k := Nat.mod_lt _ hp.pos
          have hmod0 : ((a - b) * c.val) % k < k := Nat.mod_lt _ hp.pos
          by_cases hsum : ((a - b) * c.val) % k + (b * c.val) % k < k
          · rw [Nat.mod_eq_of_lt hsum] at hmod_add
            omega
          · have hsub_lt : ((a - b) * c.val) % k + (b * c.val) % k - k < k := by omega
            rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt hsub_lt] at hmod_add
            omega
        rcases hp.dvd_mul.mp hdvd_diff with h1 | h2
        · have h0 : a - b = 0 := Nat.eq_zero_of_dvd_of_lt h1 (by omega)
          omega
        · have hc0 : c.val = 0 := Nat.eq_zero_of_dvd_of_lt h2 c.isLt
          exact absurd (Fin.ext hc0) hc
      rcases le_total m₂.val m₁.val with hle | hle
      · exact Fin.ext (hcancel m₁.val m₂.val m₁.isLt m₂.isLt hle hm_eq)
      · exact Fin.ext (hcancel m₂.val m₁.val m₂.isLt m₁.isLt hle hm_eq.symm).symm
    have hsurj_pow : Function.Surjective (fun m : Fin k => (δ_star ^ m.val) ⟨0, hp.pos⟩) :=
      Finite.injective_iff_surjective.mp hinj_pow
    have hinj_eval : Set.InjOn (fun π : Equiv.Perm (Fin k) => π ⟨0, hp.pos⟩)
        (S : Set (Equiv.Perm (Fin k))) :=
      show ∀ p₁ ∈ (S : Set (Equiv.Perm (Fin k))), ∀ p₂ ∈ (S : Set (Equiv.Perm (Fin k))),
          p₁ ⟨0, hp.pos⟩ = p₂ ⟨0, hp.pos⟩ → p₁ = p₂ by
        intro p₁ h₁ p₂ h₂ hev
        ext x
        obtain ⟨m, rfl⟩ := hsurj_pow x
        rw [hiter p₁ h₁ m.val, hiter p₂ h₂ m.val, hev]
    have hle : S.card ≤ (Finset.univ : Finset (Fin k)).card :=
      Finset.card_le_card_of_injOn (fun π : Equiv.Perm (Fin k) => π ⟨0, hp.pos⟩)
        (fun π _ => Finset.mem_univ (π ⟨0, hp.pos⟩)) hinj_eval
    simpa [Finset.card_univ, Fintype.card_fin] using hle

/-- Prime `\mathcal{F}_k` slice-conjugacy counting bound (uniform across both rows `dir = true`
and columns `dir = false`): at most `(k - 1)! * k` matrices `X : ConstrainedMatrix k` satisfy
`X.slicePerm dir a * δ_star = X.slicePerm dir b` when `k` is prime and `a ≠ b`. -/
theorem card_constrainedMatrix_slicePerm_eq_le {k : Nat} (hp : Nat.Prime k)
    (dir : Bool) (a b : Fin k) (hab : a ≠ b) (δ_star : Equiv.Perm (Fin k)) :
    (Finset.univ.filter fun X : ConstrainedMatrix k =>
      X.slicePerm dir a * δ_star = X.slicePerm dir b).card ≤
      Nat.factorial (k - 1) * k := by
  let S := Finset.univ.filter fun X : ConstrainedMatrix k =>
    X.slicePerm dir a * δ_star = X.slicePerm dir b
  let e := ConstrainedMatrix.sliceDecomp hp.pos dir a
  let T := Finset.univ.filter fun pr :
      Equiv.Perm (Fin k) × { d : Equiv.Perm (Fin k) // d a = ⟨0, hp.pos⟩ } =>
    pr.1 * δ_star = addPerm (pr.2.1 b) * pr.1
  change S.card ≤ Nat.factorial (k - 1) * k
  have hS_le_T : S.card ≤ T.card := by
    refine Finset.card_le_card_of_injOn e (fun X hX => ?_) (e.injective.injOn)
    have hEq := (Finset.mem_filter.mp hX).2
    have hsl := ConstrainedMatrix.slicePerm_of_sliceDecomp hp.pos dir a b X
    have ha0 : (e X).1 = X.slicePerm dir a := rfl
    rw [hsl, ← ha0] at hEq
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hEq⟩
  have hT_le : T.card ≤ Nat.factorial (k - 1) * k := by
    let T_sig := Finset.univ.sigma fun d : { d : Equiv.Perm (Fin k) // d a = ⟨0, hp.pos⟩ } =>
      Finset.univ.filter fun π : Equiv.Perm (Fin k) => π * δ_star = addPerm (d.1 b) * π
    let swapFn : Equiv.Perm (Fin k) × { d : Equiv.Perm (Fin k) // d a = ⟨0, hp.pos⟩ } →
        Σ d : { d : Equiv.Perm (Fin k) // d a = ⟨0, hp.pos⟩ }, Equiv.Perm (Fin k) :=
      fun pr => ⟨pr.2, pr.1⟩
    have hswap_inj : Function.Injective swapFn := by
      rintro ⟨p₁, d₁⟩ ⟨p₂, d₂⟩ h
      have h' : (⟨d₁, p₁⟩ : Σ d : { d : Equiv.Perm (Fin k) // d a = ⟨0, hp.pos⟩ },
          Equiv.Perm (Fin k)) = ⟨d₂, p₂⟩ := h
      injection h' with hd hp_eq
      subst hd
      subst hp_eq
      rfl
    have hT_le_sig : T.card ≤ T_sig.card := by
      refine Finset.card_le_card_of_injOn swapFn (fun pr hpr => ?_) (hswap_inj.injOn)
      have hpr' := (Finset.mem_filter.mp (Finset.mem_coe.mp hpr)).2
      simp [T_sig, swapFn, hpr']
    rw [Finset.card_sigma] at hT_le_sig
    have hterm : ∀ d : { d : Equiv.Perm (Fin k) // d a = ⟨0, hp.pos⟩ },
        (Finset.univ.filter fun π : Equiv.Perm (Fin k) =>
          π * δ_star = addPerm (d.1 b) * π).card ≤ k := by
      intro ⟨d, hd⟩
      have hne : d b ≠ ⟨0, hp.pos⟩ := by
        intro hdb
        exact hab (d.injective (hdb.trans hd.symm)).symm
      exact card_perm_conj_addPerm_le hp (d b) hne δ_star
    calc T.card ≤ ∑ d : { d : Equiv.Perm (Fin k) // d a = ⟨0, hp.pos⟩ },
          (Finset.univ.filter fun π : Equiv.Perm (Fin k) =>
            π * δ_star = addPerm (d.1 b) * π).card := hT_le_sig
      _ ≤ ∑ _ : { d : Equiv.Perm (Fin k) // d a = ⟨0, hp.pos⟩ }, k :=
          Finset.sum_le_sum fun d _ => hterm d
      _ = Fintype.card { d : Equiv.Perm (Fin k) // d a = ⟨0, hp.pos⟩ } * k := by
          simp [Finset.sum_const]
      _ = Nat.factorial (k - 1) * k := by
          rw [finsetPermZeroCard hp.pos a]
  exact le_trans hS_le_T hT_le

/-- Concrete composite counterexample (`[E-IN14-2]`): at composite `k = 4`, the cyclic shift
`c = 2` commutes with `8 > 4` permutations (e.g. `δ_star = addPerm 2`), and at `k = 6`,
`c = 3` yields `48 * 24 = 1152 > 720 = 6 * 5!` constrained matrices violating `Lemma 5`. -/
theorem composite_lemma5_counterexamples :
    (4 < (Finset.univ.filter fun π : Equiv.Perm (Fin 4) =>
      π * addPerm ⟨2, by decide⟩ = addPerm ⟨2, by decide⟩ * π).card) ∧
    (6 * Nat.factorial 5 < 48 * Nat.factorial 4) := by
  constructor
  · let sw : Equiv.Perm (Fin 4) := Equiv.swap ⟨1, by decide⟩ ⟨3, by decide⟩
    let wit : Fin 4 × Bool → Equiv.Perm (Fin 4) := fun ⟨r, flip⟩ =>
      Bool.rec (addPerm r) (addPerm r * sw) flip
    have hadd : ∀ r : Fin 4, addPerm r * addPerm ⟨2, by decide⟩ =
        addPerm ⟨2, by decide⟩ * addPerm r := fun r => by
      rw [addPerm_mul, addPerm_mul, addFin_comm]
    have hsw : sw * addPerm ⟨2, by decide⟩ = addPerm ⟨2, by decide⟩ * sw := by
      refine Equiv.ext ?_
      change ∀ z : Fin 4,
        ((sw * addPerm ⟨2, by decide⟩ : Equiv.Perm (Fin 4)) z) =
          ((addPerm ⟨2, by decide⟩ * sw : Equiv.Perm (Fin 4)) z)
      decide
    have hmem : ∀ x : Fin 4 × Bool, wit x ∈ Finset.univ.filter fun π : Equiv.Perm (Fin 4) =>
        π * addPerm ⟨2, by decide⟩ = addPerm ⟨2, by decide⟩ * π := by
      rintro ⟨r, flip⟩
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      cases flip
      · exact hadd r
      · change (addPerm r * sw) * addPerm ⟨2, by decide⟩ =
            addPerm ⟨2, by decide⟩ * (addPerm r * sw)
        rw [mul_assoc, hsw, ← mul_assoc, hadd r, mul_assoc]
    have hinj : Function.Injective wit := by
      rintro ⟨r₁, f₁⟩ ⟨r₂, f₂⟩ h
      have h0 : wit ⟨r₁, f₁⟩ ⟨0, by decide⟩ = wit ⟨r₂, f₂⟩ ⟨0, by decide⟩ :=
        congrFun (congrArg DFunLike.coe h) _
      have hsw0 : sw ⟨0, by decide⟩ = ⟨0, by decide⟩ := by decide
      have hsw1 : sw ⟨1, by decide⟩ = ⟨3, by decide⟩ := by decide
      have hr : r₁ = r₂ := by
        cases f₁ <;> cases f₂
        · change addPerm r₁ ⟨0, by decide⟩ = addPerm r₂ ⟨0, by decide⟩ at h0
          rw [addPerm_apply, addPerm_apply, zero_addFin (by decide : 1 ≤ 4),
            zero_addFin (by decide : 1 ≤ 4)] at h0
          exact h0
        · change (addPerm r₁) ⟨0, by decide⟩ = (addPerm r₂ * sw) ⟨0, by decide⟩ at h0
          rw [Equiv.Perm.mul_apply, hsw0, addPerm_apply, addPerm_apply,
            zero_addFin (by decide : 1 ≤ 4), zero_addFin (by decide : 1 ≤ 4)] at h0
          exact h0
        · change (addPerm r₁ * sw) ⟨0, by decide⟩ = (addPerm r₂) ⟨0, by decide⟩ at h0
          rw [Equiv.Perm.mul_apply, hsw0, addPerm_apply, addPerm_apply,
            zero_addFin (by decide : 1 ≤ 4), zero_addFin (by decide : 1 ≤ 4)] at h0
          exact h0
        · change (addPerm r₁ * sw) ⟨0, by decide⟩ = (addPerm r₂ * sw) ⟨0, by decide⟩ at h0
          rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hsw0, addPerm_apply, addPerm_apply,
            zero_addFin (by decide : 1 ≤ 4), zero_addFin (by decide : 1 ≤ 4)] at h0
          exact h0
      subst hr
      have h1 : wit ⟨r₁, f₁⟩ ⟨1, by decide⟩ = wit ⟨r₁, f₂⟩ ⟨1, by decide⟩ :=
        congrFun (congrArg DFunLike.coe h) _
      cases f₁ <;> cases f₂
      · rfl
      · exfalso
        change addPerm r₁ ⟨1, by decide⟩ = (addPerm r₁ * sw) ⟨1, by decide⟩ at h1
        rw [Equiv.Perm.mul_apply, hsw1, addPerm_apply, addPerm_apply,
          addFin_comm ⟨1, by decide⟩ r₁, addFin_comm ⟨3, by decide⟩ r₁] at h1
        exact absurd (addFin_left_cancel r₁ ⟨1, by decide⟩ ⟨3, by decide⟩ h1) (by decide)
      · exfalso
        change (addPerm r₁ * sw) ⟨1, by decide⟩ = addPerm r₁ ⟨1, by decide⟩ at h1
        rw [Equiv.Perm.mul_apply, hsw1, addPerm_apply, addPerm_apply,
          addFin_comm ⟨3, by decide⟩ r₁, addFin_comm ⟨1, by decide⟩ r₁] at h1
        exact absurd (addFin_left_cancel r₁ ⟨3, by decide⟩ ⟨1, by decide⟩ h1) (by decide)
      · rfl
    have hle : (Finset.univ : Finset (Fin 4 × Bool)).card ≤
        (Finset.univ.filter fun π : Equiv.Perm (Fin 4) =>
          π * addPerm ⟨2, by decide⟩ = addPerm ⟨2, by decide⟩ * π).card :=
      Finset.card_le_card_of_injOn wit (fun x _ => hmem x) (hinj.injOn)
    have hcard8 : (Finset.univ : Finset (Fin 4 × Bool)).card = 8 := by decide
    rw [hcard8] at hle
    omega
  · norm_num [Nat.factorial_succ]

/-! ## Section 3: DAG Branching Programs, Read-Once Invariants, and Lemmas 1–3 -/

/-- Query label of a non-sink state in a branching program for `FT_{h+1}(k)`:
either `(i, a, b)` reading entry `f_i(a, b)` of an internal node table, or `j` reading leaf `j`. -/
inductive NodeLabel (h k : Nat) where
  -- Query `f_node(leftVal, rightVal)` at an internal node.
  | internal (node : InternalNode h) (leftVal rightVal : Fin k)
  -- Query `a_node` at a leaf node.
  | leaf (node : LeafNode h)
  deriving DecidableEq

/-- Value read from instance `I : FTInstance h k` at a query label `lbl : NodeLabel h k`. -/
def queryVal {h k : Nat} (I : FTInstance h k) : NodeLabel h k → Fin k
  | .internal node a b => I.gate node a b
  | .leaf j => I.leaf j

/-- Extract the leaf node if a `NodeLabel h k` is a `.leaf` query, or `none` if internal. -/
def leafLabelOpt {h k : Nat} : NodeLabel h k → Option (LeafNode h)
  | .leaf j => some j
  | .internal .. => none

/-- Deterministic `k`-way acyclic branching program (`TEPDBP`) for `FT_{h+1}(k)`,
where `rank` strictly decreases along every outgoing edge from non-sink states. -/
structure TEPDBP (h k : Nat) where
  -- Total number of states (non-sink + sink).
  numStates : Nat
  -- Unique initial state.
  start : Fin numStates
  -- Indicator distinguishing sink states (`true`) from non-sink query states (`false`).
  isSink : Fin numStates → Bool
  -- Query label at each non-sink state.
  label : Fin numStates → NodeLabel h k
  -- Output value in `Fin k` at each sink state.
  sinkOut : Fin numStates → Fin k
  -- `k`-way transition function out of each non-sink state.
  next : Fin numStates → Fin k → Fin numStates
  -- Topological rank certifying DAG acyclicity.
  rank : Fin numStates → Nat
  -- Every transition out of a non-sink state strictly decreases `rank`.
  rank_lt : ∀ s, isSink s = false → ∀ v : Fin k, rank (next s v) < rank s

/-- Execute `B : TEPDBP h k` on `I : FTInstance h k` starting at `s` until reaching a sink state. -/
def runToSinkFrom {h k : Nat} (B : TEPDBP h k) (I : FTInstance h k)
    (s : Fin B.numStates) : Fin B.numStates :=
  if hs : B.isSink s = true then s
  else
    have _hr : B.rank (B.next s (queryVal I (B.label s))) < B.rank s :=
      B.rank_lt s (Bool.eq_false_iff.mpr hs) _
    runToSinkFrom B I (B.next s (queryVal I (B.label s)))
termination_by B.rank s

/-- Single-step unfolding of `runToSinkFrom` at a sink state. -/
theorem runToSinkFrom_of_sink {h k : Nat} (B : TEPDBP h k) (I : FTInstance h k)
    {s : Fin B.numStates} (hs : B.isSink s = true) :
    runToSinkFrom B I s = s := by
  conv_lhs => unfold runToSinkFrom
  simp [hs]

/-- Single-step unfolding of `runToSinkFrom` at a non-sink state. -/
theorem runToSinkFrom_of_not_sink {h k : Nat} (B : TEPDBP h k) (I : FTInstance h k)
    {s : Fin B.numStates} (hs : B.isSink s = false) :
    runToSinkFrom B I s = runToSinkFrom B I (B.next s (queryVal I (B.label s))) := by
  conv_lhs => unfold runToSinkFrom
  simp [hs]

/-- Output value computed by `B : TEPDBP h k` on instance `I : FTInstance h k`. -/
def TEPDBP.eval {h k : Nat} (B : TEPDBP h k) (I : FTInstance h k) : Fin k :=
  B.sinkOut (runToSinkFrom B I B.start)

/-- `B : TEPDBP h k` solves `FT_{h+1}(k)` correctly on ALL unrestricted instances `FTInstance h k`. -/
def TEPDBP.SolvesAll {h k : Nat} (B : TEPDBP h k) : Prop :=
  ∀ I : FTInstance h k, B.eval I = evalFT I

/-- Sequence of non-sink states traversed from `s` along an edge sequence `vs : List (Fin k)`,
stopping whenever a sink state is reached. -/
def TEPDBP.traceStatesFrom {h k : Nat} (B : TEPDBP h k) (s : Fin B.numStates) :
    List (Fin k) → List (Fin B.numStates)
  | [] => if B.isSink s then [] else [s]
  | v :: vs => if B.isSink s then [] else s :: B.traceStatesFrom (B.next s v) vs

/-- Final state reached from `s` by following `vs : List (Fin k)` (halting once a sink is hit). -/
def TEPDBP.stepTrace {h k : Nat} (B : TEPDBP h k) (s : Fin B.numStates) :
    List (Fin k) → Fin B.numStates
  | [] => s
  | v :: vs => if B.isSink s then s else B.stepTrace (B.next s v) vs

/-- Non-sink states visited along the actual execution path of `B` on `I` starting at `s`. -/
def TEPDBP.execTraceFrom {h k : Nat} (B : TEPDBP h k) (I : FTInstance h k)
    (s : Fin B.numStates) : List (Fin B.numStates) :=
  if hs : B.isSink s = true then []
  else
    have _hr : B.rank (B.next s (queryVal I (B.label s))) < B.rank s :=
      B.rank_lt s (Bool.eq_false_iff.mpr hs) _
    s :: B.execTraceFrom I (B.next s (queryVal I (B.label s)))
termination_by B.rank s

/-- Unfold `TEPDBP.execTraceFrom` at a sink state. -/
theorem TEPDBP.execTraceFrom_of_sink {h k : Nat} (B : TEPDBP h k) (I : FTInstance h k)
    {s : Fin B.numStates} (hs : B.isSink s = true) :
    B.execTraceFrom I s = [] := by
  conv_lhs => unfold TEPDBP.execTraceFrom
  simp [hs]

/-- Unfold `TEPDBP.execTraceFrom` at a non-sink state. -/
theorem TEPDBP.execTraceFrom_of_not_sink {h k : Nat} (B : TEPDBP h k) (I : FTInstance h k)
    {s : Fin B.numStates} (hs : B.isSink s = false) :
    B.execTraceFrom I s = s :: B.execTraceFrom I (B.next s (queryVal I (B.label s))) := by
  conv_lhs => unfold TEPDBP.execTraceFrom
  simp [hs]

/-- Edge-label choices along the actual execution path of `B` on `I` starting at `s`. -/
def TEPDBP.execChoicesFrom {h k : Nat} (B : TEPDBP h k) (I : FTInstance h k)
    (s : Fin B.numStates) : List (Fin k) :=
  if hs : B.isSink s = true then []
  else
    have _hr : B.rank (B.next s (queryVal I (B.label s))) < B.rank s :=
      B.rank_lt s (Bool.eq_false_iff.mpr hs) _
    queryVal I (B.label s) :: B.execChoicesFrom I (B.next s (queryVal I (B.label s)))
termination_by B.rank s

/-- `B.execTraceFrom I s` coincides with `B.traceStatesFrom s (B.execChoicesFrom I s)`. -/
theorem TEPDBP.traceStatesFrom_execChoicesFrom {h k : Nat} (B : TEPDBP h k) (I : FTInstance h k)
    (s : Fin B.numStates) :
    B.traceStatesFrom s (B.execChoicesFrom I s) = B.execTraceFrom I s := by
  unfold TEPDBP.execChoicesFrom TEPDBP.execTraceFrom
  split_ifs with hs
  · simp [TEPDBP.traceStatesFrom, hs]
  · have hsf : B.isSink s = false := Bool.eq_false_iff.mpr hs
    simp only [TEPDBP.traceStatesFrom, hsf, Bool.false_eq_true, ↓reduceIte]
    have _hr : B.rank (B.next s (queryVal I (B.label s))) < B.rank s := B.rank_lt s hsf _
    exact congrArg (s :: ·) (B.traceStatesFrom_execChoicesFrom I (B.next s (queryVal I (B.label s))))
termination_by B.rank s

/-- Reaching a sink state along `execChoicesFrom`. -/
theorem TEPDBP.stepTrace_execChoicesFrom {h k : Nat} (B : TEPDBP h k) (I : FTInstance h k)
    (s : Fin B.numStates) :
    B.stepTrace s (B.execChoicesFrom I s) = runToSinkFrom B I s := by
  unfold TEPDBP.execChoicesFrom runToSinkFrom
  split_ifs with hs
  · rfl
  · have hsf : B.isSink s = false := Bool.eq_false_iff.mpr hs
    simp only [TEPDBP.stepTrace, hsf, Bool.false_eq_true, ↓reduceIte]
    have _hr : B.rank (B.next s (queryVal I (B.label s))) < B.rank s := B.rank_lt s hsf _
    exact B.stepTrace_execChoicesFrom I (B.next s (queryVal I (B.label s)))
termination_by B.rank s

/-- Every state in `B.traceStatesFrom s vs` is non-sink. -/
theorem TEPDBP.not_isSink_of_mem_traceStatesFrom {h k : Nat} (B : TEPDBP h k) :
    ∀ (vs : List (Fin k)) (s q : Fin B.numStates),
      q ∈ B.traceStatesFrom s vs → B.isSink q = false
  | [], s, q, hq => by
      simp only [TEPDBP.traceStatesFrom] at hq
      cases hs : B.isSink s
      · simp only [hs, Bool.false_eq_true, ↓reduceIte, List.mem_singleton] at hq
        subst hq; exact hs
      · simp [hs] at hq
  | v :: vs, s, q, hq => by
      simp only [TEPDBP.traceStatesFrom] at hq
      cases hs : B.isSink s
      · simp only [hs, Bool.false_eq_true, ↓reduceIte, List.mem_cons] at hq
        rcases hq with rfl | hq'
        · exact hs
        · exact B.not_isSink_of_mem_traceStatesFrom vs (B.next s v) q hq'
      · simp [hs] at hq

/-- Every state in `B.execTraceFrom I s` is non-sink. -/
theorem TEPDBP.not_isSink_of_mem_execTraceFrom {h k : Nat} (B : TEPDBP h k) (I : FTInstance h k)
    {s q : Fin B.numStates} (hq : q ∈ B.execTraceFrom I s) : B.isSink q = false := by
  rw [← B.traceStatesFrom_execChoicesFrom] at hq
  exact B.not_isSink_of_mem_traceStatesFrom _ s q hq

/-- Sublist monotonicity for `traceStatesFrom` over concatenated transition sequences. -/
theorem TEPDBP.traceStatesFrom_append_sublist {h k : Nat} (B : TEPDBP h k) :
    ∀ (vs₁ vs₂ : List (Fin k)) (s : Fin B.numStates),
      List.Sublist (B.traceStatesFrom (B.stepTrace s vs₁) vs₂) (B.traceStatesFrom s (vs₁ ++ vs₂))
  | [], vs₂, s => by
      simp [TEPDBP.stepTrace]
  | v :: vs₁, vs₂, s => by
      cases hs : B.isSink s
      · simp only [TEPDBP.stepTrace, hs, Bool.false_eq_true, ↓reduceIte, List.cons_append,
          TEPDBP.traceStatesFrom]
        exact List.Sublist.cons _ (B.traceStatesFrom_append_sublist vs₁ vs₂ (B.next s v))
      · simp only [TEPDBP.stepTrace, hs, ↓reduceIte, List.cons_append]
        cases vs₂ <;> simp [TEPDBP.traceStatesFrom, hs]

/-- Concatenating `traceStatesFrom` when `vs₁` hits no sink prematurely: if `q` is non-sink
and reachable along `vs₁` (`B.isSink (B.stepTrace s vs₁) = false`), then
`traceStatesFrom s (vs₁ ++ vs₂) = traceNoLast ++ traceStatesFrom (stepTrace s vs₁) vs₂`. -/
theorem TEPDBP.traceStatesFrom_append_of_not_sink {h k : Nat} (B : TEPDBP h k) :
    ∀ (vs₁ vs₂ : List (Fin k)) (s : Fin B.numStates),
      B.isSink (B.stepTrace s vs₁) = false →
      B.traceStatesFrom s (vs₁ ++ vs₂) =
        (B.traceStatesFrom s vs₁).dropLast ++ B.traceStatesFrom (B.stepTrace s vs₁) vs₂
  | [], vs₂, s, hns => by
      simp only [TEPDBP.stepTrace] at hns
      simp [TEPDBP.stepTrace, TEPDBP.traceStatesFrom, hns]
  | v :: vs₁, vs₂, s, hns => by
      have hs : B.isSink s = false := by
        cases hs0 : B.isSink s
        · rfl
        · simp [TEPDBP.stepTrace, hs0] at hns
      simp only [TEPDBP.stepTrace, hs, Bool.false_eq_true, ↓reduceIte] at hns
      simp only [List.cons_append, TEPDBP.traceStatesFrom, hs, Bool.false_eq_true, ↓reduceIte,
        TEPDBP.stepTrace]
      have hne : B.traceStatesFrom (B.next s v) vs₁ ≠ [] := by
        cases vs₁ with
        | nil =>
            simp only [TEPDBP.stepTrace] at hns
            simp [TEPDBP.traceStatesFrom, hns]
        | cons v' vs' =>
            cases hs2 : B.isSink (B.next s v)
            · simp [TEPDBP.traceStatesFrom, hs2]
            · simp [TEPDBP.stepTrace, hs2] at hns
      rw [List.dropLast_cons_of_ne_nil hne, List.cons_append,
        B.traceStatesFrom_append_of_not_sink vs₁ vs₂ (B.next s v) hns]

/-- Full syntactic read-once invariant (`IsReadOnceTEPDBP`): along every path from `B.start`,
no `NodeLabel h k` (neither internal `(i, a, b)` nor leaf `j`) appears more than once. -/
def IsReadOnceTEPDBP {h k : Nat} (B : TEPDBP h k) : Prop :=
  ∀ vs : List (Fin k), ((B.traceStatesFrom B.start vs).map B.label).Nodup

/-- Weaker leaf-only read-once invariant: along every path from `B.start`, no leaf label `j`
appears more than once (internal labels `(i, a, b)` are unconstrained). -/
def IsLeafReadOnceTEPDBP {h k : Nat} (B : TEPDBP h k) : Prop :=
  ∀ vs : List (Fin k),
    ((B.traceStatesFrom B.start vs).filterMap (fun s => leafLabelOpt (B.label s))).Nodup

private theorem filterMap_map_leafLabelOpt {h k N : Nat} (label : Fin N → NodeLabel h k) :
    ∀ l : List (Fin N),
      l.filterMap (fun s => leafLabelOpt (label s)) = (l.map label).filterMap leafLabelOpt
  | [] => rfl
  | s :: tl => by
      simp only [List.map_cons, List.filterMap_cons]
      cases leafLabelOpt (label s) with
      | none => exact filterMap_map_leafLabelOpt label tl
      | some j => exact congrArg (j :: ·) (filterMap_map_leafLabelOpt label tl)

/-- Full syntactic `IsReadOnceTEPDBP` implies `IsLeafReadOnceTEPDBP`. -/
theorem IsReadOnceTEPDBP.isLeafReadOnce {h k : Nat} {B : TEPDBP h k}
    (hro : IsReadOnceTEPDBP B) : IsLeafReadOnceTEPDBP B := by
  intro vs
  rw [filterMap_map_leafLabelOpt B.label]
  exact (hro vs).filterMap fun a b j ha hb => by
    cases a <;> cases b <;> simp [leafLabelOpt] at ha hb
    subst ha hb; rfl

/-- Predicate selecting non-sink states of `B : TEPDBP h k` that query a leaf. -/
def TEPDBP.isLeafState {h k : Nat} (B : TEPDBP h k) (s : Fin B.numStates) : Bool :=
  !B.isSink s && match B.label s with | .leaf _ => true | .internal .. => false

/-- Number of non-sink leaf-reading states in `B : TEPDBP h k`. -/
def TEPDBP.leafStateCount {h k : Nat} (B : TEPDBP h k) : Nat :=
  (Finset.univ.filter fun s => B.isLeafState s = true).card

/-- Predicate selecting non-sink states of `B : TEPDBP (h + 1) k` that query a second-leaf
internal node (`d = Fin.last h`). -/
def TEPDBP.isSecondLeafState {h k : Nat} (B : TEPDBP (h + 1) k) (s : Fin B.numStates) : Bool :=
  !B.isSink s &&
    match B.label s with
    | .internal u _ _ => decide (u.1 = Fin.last h)
    | .leaf _ => false

/-- Number of non-sink second-leaf-reading states in `B : TEPDBP (h + 1) k`. -/
def TEPDBP.secondLeafStateCount {h k : Nat} (B : TEPDBP (h + 1) k) : Nat :=
  (Finset.univ.filter fun s => B.isSecondLeafState s = true).card

/-- Total number of non-sink states in `B : TEPDBP h k`. -/
def TEPDBP.nonSinkCount {h k : Nat} (B : TEPDBP h k) : Nat :=
  (Finset.univ.filter fun s => (!B.isSink s) = true).card

/-- Leaf-reading states are bounded by `nonSinkCount` and `numStates`. -/
theorem TEPDBP.leafStateCount_le_nonSink {h k : Nat} (B : TEPDBP h k) :
    B.leafStateCount ≤ B.nonSinkCount ∧ B.nonSinkCount ≤ B.numStates := by
  refine ⟨Finset.card_le_card ?_, ?_⟩
  · intro s hs
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, TEPDBP.isLeafState,
      Bool.and_eq_true] at hs ⊢
    exact hs.1
  · have hle := Finset.card_filter_le (Finset.univ : Finset (Fin B.numStates))
      (fun s => (!B.isSink s) = true)
    simpa [TEPDBP.nonSinkCount, Fintype.card_fin] using hle

/-- Second-leaf-reading states are bounded by `nonSinkCount` and `numStates`. -/
theorem TEPDBP.secondLeafStateCount_le_nonSink {h k : Nat} (B : TEPDBP (h + 1) k) :
    B.secondLeafStateCount ≤ B.nonSinkCount ∧ B.nonSinkCount ≤ B.numStates := by
  refine ⟨Finset.card_le_card ?_, (B.leafStateCount_le_nonSink).2⟩
  intro s hs
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, TEPDBP.isSecondLeafState,
    Bool.and_eq_true] at hs ⊢
  exact hs.1

/-- Two instances `I₁, I₂` agreeing outside the execution trace `B.execTraceFrom I₁ s` produce
the exact same sink state and evaluation output. -/
theorem TEPDBP.runToSink_congr_execTrace {h k : Nat} (B : TEPDBP h k) (I₁ I₂ : FTInstance h k)
    (s : Fin B.numStates)
    (hagree : ∀ q ∈ B.execTraceFrom I₁ s, queryVal I₁ (B.label q) = queryVal I₂ (B.label q)) :
    runToSinkFrom B I₁ s = runToSinkFrom B I₂ s := by
  by_cases hs : B.isSink s = true
  · rw [runToSinkFrom_of_sink B I₁ hs, runToSinkFrom_of_sink B I₂ hs]
  · have hsf : B.isSink s = false := Bool.eq_false_iff.mpr hs
    have hmem : s ∈ B.execTraceFrom I₁ s := by
      rw [B.execTraceFrom_of_not_sink I₁ hsf]
      exact List.mem_cons_self
    have hqeq : queryVal I₁ (B.label s) = queryVal I₂ (B.label s) := hagree s hmem
    have _hr : B.rank (B.next s (queryVal I₁ (B.label s))) < B.rank s := B.rank_lt s hsf _
    rw [runToSinkFrom_of_not_sink B I₁ hsf, runToSinkFrom_of_not_sink B I₂ hsf, ← hqeq]
    exact B.runToSink_congr_execTrace I₁ I₂ (B.next s (queryVal I₁ (B.label s))) fun q hq =>
      hagree q (by rw [B.execTraceFrom_of_not_sink I₁ hsf]; exact List.mem_cons_of_mem _ hq)
termination_by B.rank s

/-! ### General `bypassBP` Compiler (Shared by `Lemma 3` & `Theorem 9`) -/

/-- Follow bypassed (`kill s = true`) non-sink states along `choice s` until reaching a sink or
surviving (`kill s = false`) state. -/
def bypassFollow {h k : Nat} (B : TEPDBP h k) (kill : Fin B.numStates → Bool)
    (choice : Fin B.numStates → Fin k) (s : Fin B.numStates) : Fin B.numStates :=
  if hs : B.isSink s = true then s
  else if kill s = true then
    have _hr : B.rank (B.next s (choice s)) < B.rank s :=
      B.rank_lt s (Bool.eq_false_iff.mpr hs) _
    bypassFollow B kill choice (B.next s (choice s))
  else s
termination_by B.rank s

/-- Edge choices traversed by `bypassFollow` on `s`. -/
def bypassFollowChoices {h k : Nat} (B : TEPDBP h k) (kill : Fin B.numStates → Bool)
    (choice : Fin B.numStates → Fin k) (s : Fin B.numStates) : List (Fin k) :=
  if hs : B.isSink s = true then []
  else if kill s = true then
    have _hr : B.rank (B.next s (choice s)) < B.rank s :=
      B.rank_lt s (Bool.eq_false_iff.mpr hs) _
    choice s :: bypassFollowChoices B kill choice (B.next s (choice s))
  else []
termination_by B.rank s

/-- `bypassFollow` never terminates at a killed state (provided sinks are never killed). -/
theorem bypassFollow_not_kill {h k : Nat} (B : TEPDBP h k) (kill : Fin B.numStates → Bool)
    (hkill : ∀ s, B.isSink s = true → kill s = false)
    (choice : Fin B.numStates → Fin k) (s : Fin B.numStates) :
    kill (bypassFollow B kill choice s) = false := by
  unfold bypassFollow
  split_ifs with hs hk
  · exact hkill s hs
  · have _hr : B.rank (B.next s (choice s)) < B.rank s :=
      B.rank_lt s (Bool.eq_false_iff.mpr hs) _
    exact bypassFollow_not_kill B kill hkill choice (B.next s (choice s))
  · exact Bool.eq_false_iff.mpr hk
termination_by B.rank s

/-- `bypassFollow` never increases `rank`. -/
theorem bypassFollow_rank_le {h k : Nat} (B : TEPDBP h k) (kill : Fin B.numStates → Bool)
    (choice : Fin B.numStates → Fin k) (s : Fin B.numStates) :
    B.rank (bypassFollow B kill choice s) ≤ B.rank s := by
  unfold bypassFollow
  split_ifs with hs hk
  · exact le_rfl
  · have hlt : B.rank (B.next s (choice s)) < B.rank s :=
      B.rank_lt s (Bool.eq_false_iff.mpr hs) _
    exact le_trans (bypassFollow_rank_le B kill choice (B.next s (choice s))) (Nat.le_of_lt hlt)
  · exact le_rfl
termination_by B.rank s

/-- `bypassFollow` fixes non-killed states. -/
theorem bypassFollow_of_not_kill {h k : Nat} (B : TEPDBP h k) (kill : Fin B.numStates → Bool)
    (choice : Fin B.numStates → Fin k) {s : Fin B.numStates} (hk : kill s = false) :
    bypassFollow B kill choice s = s := by
  unfold bypassFollow
  split_ifs with hs hk'
  · rfl
  · rw [hk] at hk'; contradiction
  · rfl

/-- `stepTrace` along `bypassFollowChoices` reaches `bypassFollow`. -/
theorem stepTrace_bypassFollowChoices {h k : Nat} (B : TEPDBP h k) (kill : Fin B.numStates → Bool)
    (choice : Fin B.numStates → Fin k) (s : Fin B.numStates) :
    B.stepTrace s (bypassFollowChoices B kill choice s) = bypassFollow B kill choice s := by
  unfold bypassFollowChoices bypassFollow
  split_ifs with hs hk
  · rfl
  · have hsf : B.isSink s = false := Bool.eq_false_iff.mpr hs
    simp only [TEPDBP.stepTrace, hsf, Bool.false_eq_true, ↓reduceIte]
    have _hr : B.rank (B.next s (choice s)) < B.rank s := B.rank_lt s hsf _
    exact stepTrace_bypassFollowChoices B kill choice (B.next s (choice s))
  · rfl
termination_by B.rank s

/-- Construct a reduced `TEPDBP h' k` by bypassing all `kill`ed states along `choice` and
relabeling surviving states via `relabel`. Killed states become unreachable dummy sinks. -/
def bypassBP {h h' k : Nat} (B : TEPDBP h k) (kill : Fin B.numStates → Bool)
    (choice : Fin B.numStates → Fin k) (relabel : NodeLabel h k → NodeLabel h' k) :
    TEPDBP h' k where
  numStates := B.numStates
  start := bypassFollow B kill choice B.start
  isSink s := B.isSink s || kill s
  label s := relabel (B.label s)
  sinkOut := B.sinkOut
  next s v := bypassFollow B kill choice (B.next s v)
  rank := B.rank
  rank_lt s hs v := by
    simp only [Bool.or_eq_false_iff] at hs
    exact Nat.lt_of_le_of_lt (bypassFollow_rank_le B kill choice (B.next s v))
      (B.rank_lt s hs.1 v)

/-- `bypassFollow` fixes sink states. -/
theorem bypassFollow_of_sink {h k : Nat} (B : TEPDBP h k) (kill : Fin B.numStates → Bool)
    (choice : Fin B.numStates → Fin k) {s : Fin B.numStates} (hs : B.isSink s = true) :
    bypassFollow B kill choice s = s := by
  conv_lhs => unfold bypassFollow
  simp [hs]

/-- `bypassFollow` steps past non-sink killed states along `choice`. -/
theorem bypassFollow_of_not_sink_kill {h k : Nat} (B : TEPDBP h k) (kill : Fin B.numStates → Bool)
    (choice : Fin B.numStates → Fin k) {s : Fin B.numStates}
    (hs : B.isSink s = false) (hk : kill s = true) :
    bypassFollow B kill choice s = bypassFollow B kill choice (B.next s (choice s)) := by
  conv_lhs => unfold bypassFollow
  simp [hs, hk]

/-- Exact sink equivalence between `bypassBP` on `I'` and `B` on `I`, whenever `choice` agrees
with `I` on killed states and `relabel` agrees with `I` on surviving states. -/
theorem bypassBP_runToSink {h h' k : Nat} (B : TEPDBP h k) (kill : Fin B.numStates → Bool)
    (hkill : ∀ s, B.isSink s = true → kill s = false)
    (choice : Fin B.numStates → Fin k) (relabel : NodeLabel h k → NodeLabel h' k)
    (I : FTInstance h k) (I' : FTInstance h' k)
    (hkill_val : ∀ s, B.isSink s = false → kill s = true → queryVal I (B.label s) = choice s)
    (hsurv_val : ∀ s, B.isSink s = false → kill s = false →
      queryVal I' (relabel (B.label s)) = queryVal I (B.label s))
    (s : Fin B.numStates) :
    runToSinkFrom (bypassBP B kill choice relabel) I' (bypassFollow B kill choice s) =
      runToSinkFrom B I s := by
  let B' := bypassBP B kill choice relabel
  by_cases hsq : B.isSink s = true
  · rw [bypassFollow_of_sink B kill choice hsq]
    have hs'_sink : B'.isSink s = true := by simp [B', bypassBP, hsq]
    rw [runToSinkFrom_of_sink B' I' hs'_sink, runToSinkFrom_of_sink B I hsq]
  · have hsf : B.isSink s = false := Bool.eq_false_iff.mpr hsq
    by_cases hkq : kill s = true
    · have hch : queryVal I (B.label s) = choice s := hkill_val s hsf hkq
      have _hr : B.rank (B.next s (choice s)) < B.rank s := B.rank_lt s hsf (choice s)
      rw [bypassFollow_of_not_sink_kill B kill choice hsf hkq]
      rw [runToSinkFrom_of_not_sink B I hsf, hch]
      exact bypassBP_runToSink B kill hkill choice relabel I I' hkill_val hsurv_val
        (B.next s (choice s))
    · have hkf : kill s = false := Bool.eq_false_iff.mpr hkq
      rw [bypassFollow_of_not_kill B kill choice hkf]
      have hs'_ns : B'.isSink s = false := by simp [B', bypassBP, hsf, hkf]
      have hqeq : queryVal I' (relabel (B.label s)) = queryVal I (B.label s) :=
        hsurv_val s hsf hkf
      have _hr : B.rank (B.next s (queryVal I (B.label s))) < B.rank s :=
        B.rank_lt s hsf _
      rw [runToSinkFrom_of_not_sink B' I' hs'_ns, runToSinkFrom_of_not_sink B I hsf]
      change runToSinkFrom B' I'
          (bypassFollow B kill choice (B.next s (queryVal I' (relabel (B.label s))))) =
        runToSinkFrom B I (B.next s (queryVal I (B.label s)))
      rw [hqeq]
      exact bypassBP_runToSink B kill hkill choice relabel I I' hkill_val hsurv_val
        (B.next s (queryVal I (B.label s)))
termination_by B.rank s

/-- Lift a transition sequence in `bypassBP` back to a transition sequence in `B`. -/
def bypassLiftChoices {h k : Nat} (B : TEPDBP h k) (kill : Fin B.numStates → Bool)
    (choice : Fin B.numStates → Fin k) :
    Fin B.numStates → List (Fin k) → List (Fin k)
  | _, [] => []
  | s, v :: vs =>
      if B.isSink s then []
      else
        v :: (bypassFollowChoices B kill choice (B.next s v) ++
          bypassLiftChoices B kill choice (bypassFollow B kill choice (B.next s v)) vs)

/-- Every state in `bypassBP` from a non-killed state `s` is a sublist of a lifted
transition trace in `B` from `s`. -/
theorem bypassBP_traceStates_sublist {h h' k : Nat} (B : TEPDBP h k)
    (kill : Fin B.numStates → Bool) (hkill : ∀ s, B.isSink s = true → kill s = false)
    (choice : Fin B.numStates → Fin k) (relabel : NodeLabel h k → NodeLabel h' k) :
    ∀ (vs : List (Fin k)) (s : Fin B.numStates), kill s = false →
      List.Sublist ((bypassBP B kill choice relabel).traceStatesFrom s vs)
        (B.traceStatesFrom s (bypassLiftChoices B kill choice s vs))
  | [], s, hks => by
      cases hs : B.isSink s <;>
        simp [bypassLiftChoices, bypassBP, TEPDBP.traceStatesFrom, hs, hks]
  | v :: vs, s, hks => by
      cases hs : B.isSink s
      · simp only [bypassBP, TEPDBP.traceStatesFrom, hs, hks, Bool.or_self, Bool.false_eq_true,
          ↓reduceIte, bypassLiftChoices]
        have hstep := stepTrace_bypassFollowChoices B kill choice (B.next s v)
        have hsub1 := B.traceStatesFrom_append_sublist
          (bypassFollowChoices B kill choice (B.next s v))
          (bypassLiftChoices B kill choice (bypassFollow B kill choice (B.next s v)) vs)
          (B.next s v)
        rw [hstep] at hsub1
        have hsub2 := bypassBP_traceStates_sublist B kill hkill choice relabel vs
          (bypassFollow B kill choice (B.next s v)) (bypassFollow_not_kill B kill hkill choice _)
        exact List.Sublist.cons_cons s (List.Sublist.trans hsub2 hsub1)
      · simp [bypassBP, TEPDBP.traceStatesFrom, hs, bypassLiftChoices]

private theorem nodup_map_of_injOn {α β : Type*} (f : α → β) (P : α → Prop)
    (hinj : ∀ a b, P a → P b → f a = f b → a = b) :
    ∀ l : List α, l.Nodup → (∀ a ∈ l, P a) → (l.map f).Nodup
  | [], _, _ => by simp
  | a :: tl, hnd, hP => by
      simp only [List.nodup_cons] at hnd
      simp only [List.map_cons, List.nodup_cons]
      refine ⟨fun hmem => hnd.1 ?_, nodup_map_of_injOn f P hinj tl hnd.2
        (fun b hb => hP b (List.mem_cons_of_mem a hb))⟩
      obtain ⟨b, hb_mem, hfeq⟩ := List.mem_map.mp hmem
      have hbeq : b = a := hinj b a (hP b (List.mem_cons_of_mem a hb_mem)) (hP a List.mem_cons_self) hfeq
      subst hbeq
      exact hb_mem

/-- `bypassBP` preserves full syntactic read-once `IsReadOnceTEPDBP` whenever `relabel` is
injective on surviving non-sink labels. -/
theorem bypassBP_isReadOnce {h h' k : Nat} (B : TEPDBP h k)
    (kill : Fin B.numStates → Bool) (hkill : ∀ s, B.isSink s = true → kill s = false)
    (choice : Fin B.numStates → Fin k) (relabel : NodeLabel h k → NodeLabel h' k)
    (hro : IsReadOnceTEPDBP B)
    (hinj : ∀ s₁ s₂, B.isSink s₁ = false → kill s₁ = false →
      B.isSink s₂ = false → kill s₂ = false →
      relabel (B.label s₁) = relabel (B.label s₂) → B.label s₁ = B.label s₂) :
    IsReadOnceTEPDBP (bypassBP B kill choice relabel) := by
  intro vs
  let B' := bypassBP B kill choice relabel
  have hsub1 := bypassBP_traceStates_sublist B kill hkill choice relabel vs
    (bypassFollow B kill choice B.start) (bypassFollow_not_kill B kill hkill choice B.start)
  have hsub2 := B.traceStatesFrom_append_sublist
    (bypassFollowChoices B kill choice B.start)
    (bypassLiftChoices B kill choice (bypassFollow B kill choice B.start) vs)
    B.start
  rw [stepTrace_bypassFollowChoices] at hsub2
  have hsub : List.Sublist (B'.traceStatesFrom B'.start vs)
      (B.traceStatesFrom B.start (bypassFollowChoices B kill choice B.start ++
        bypassLiftChoices B kill choice (bypassFollow B kill choice B.start) vs)) :=
    List.Sublist.trans hsub1 hsub2
  have hnd_big := hro (bypassFollowChoices B kill choice B.start ++
    bypassLiftChoices B kill choice (bypassFollow B kill choice B.start) vs)
  have hnd_sub : ((B'.traceStatesFrom B'.start vs).map B.label).Nodup :=
    hnd_big.sublist (hsub.map B.label)
  have hsurv : ∀ q ∈ B'.traceStatesFrom B'.start vs, B.isSink q = false ∧ kill q = false := by
    intro q hq
    have hns := B'.not_isSink_of_mem_traceStatesFrom vs B'.start q hq
    simp only [B', bypassBP, Bool.or_eq_false_iff] at hns
    exact hns
  have hmap : (B'.traceStatesFrom B'.start vs).map B'.label =
      ((B'.traceStatesFrom B'.start vs).map B.label).map relabel := by
    have hgen : ∀ l : List (Fin B.numStates),
        List.map (fun q => relabel (B.label q)) l = (l.map B.label).map relabel := fun l => by
      induction l with
      | nil => rfl
      | cons a tl ih => rw [List.map_cons, List.map_cons, List.map_cons, ih]
    exact hgen (B'.traceStatesFrom B'.start vs)
  rw [hmap]
  refine nodup_map_of_injOn relabel (fun lbl => ∃ q ∈ B'.traceStatesFrom B'.start vs, B.label q = lbl)
    ?_ ((B'.traceStatesFrom B'.start vs).map B.label) hnd_sub ?_
  · rintro l₁ l₂ ⟨q₁, hq₁, rfl⟩ ⟨q₂, hq₂, rfl⟩ hrel
    have hs₁ := hsurv q₁ hq₁
    have hs₂ := hsurv q₂ hq₂
    exact hinj q₁ q₂ hs₁.1 hs₁.2 hs₂.1 hs₂.2 hrel
  · intro lbl hlbl
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hlbl
    exact ⟨q, hq, rfl⟩

/-! ### `Lemma 1`, `Lemma 2`, and `Lemma 3` -/

/-- Prefix agreement predicate: `p : Fin d → Bool` agrees with leaf `j₀ : Fin h → Bool`
on the first `d` coordinates (`d ≤ h`). -/
private def prefixMatch {h d : Nat} (hd : d ≤ h) (j₀ : LeafNode h) (p : Fin d → Bool) : Prop :=
  ∀ t : Fin d, p t = j₀ ⟨t.1, Nat.lt_of_lt_of_le t.isLt hd⟩

/-- Subtree sensitivity for `evalAux`: if `I₁` and `I₂` agree on all constrained gates
and all leaves except `j₀` (where `I₁.leaf j₀ ≠ I₂.leaf j₀`), then `evalAux I₁` and
`evalAux I₂` differ on prefixes of `j₀` and agree off `j₀`. -/
private theorem evalAux_single_leaf_flip {h k : Nat}
    (f : InternalNode h → ConstrainedMatrix k)
    (I₁ I₂ : FTInstance h k)
    (hg₁ : I₁.gate = fun u => (f u).mat)
    (hg₂ : I₂.gate = fun u => (f u).mat)
    (j₀ : LeafNode h)
    (hother : ∀ j : LeafNode h, j ≠ j₀ → I₁.leaf j = I₂.leaf j)
    (hdiff : I₁.leaf j₀ ≠ I₂.leaf j₀) :
    ∀ (r d : Nat) (hdr : d + r = h) (p : Fin d → Bool),
      (prefixMatch (by omega) j₀ p → evalAux I₁ r d hdr p ≠ evalAux I₂ r d hdr p) ∧
      (¬ prefixMatch (by omega) j₀ p → evalAux I₁ r d hdr p = evalAux I₂ r d hdr p)
  | 0, d, hdr, p => by
      subst hdr
      simp only [evalAux]
      constructor
      · intro hp
        have hpj : p = j₀ := funext fun t => by simpa using hp t
        simpa [hpj] using hdiff
      · intro hnp
        apply hother
        intro heq
        apply hnp
        intro t
        simpa using congrFun heq t
  | r + 1, d, hdr, p => by
      have ihL := evalAux_single_leaf_flip f I₁ I₂ hg₁ hg₂ j₀ hother hdiff r (d + 1) (by omega)
        (Fin.snoc p false)
      have ihR := evalAux_single_leaf_flip f I₁ I₂ hg₁ hg₂ j₀ hother hdiff r (d + 1) (by omega)
        (Fin.snoc p true)
      simp only [evalAux, hg₁, hg₂]
      let u : InternalNode h := ⟨⟨d, by omega⟩, p⟩
      constructor
      · intro hp
        cases hdir : j₀ ⟨d, by omega⟩
        · have hpL : prefixMatch (by omega) j₀ (Fin.snoc p false) := by
            intro t
            induction t using Fin.lastCases with
            | last => simp [Fin.snoc, hdir]
            | cast t' => simpa [Fin.snoc] using hp t'
          have hnpR : ¬ prefixMatch (by omega) j₀ (Fin.snoc p true) := by
            intro hpR
            have hlast := hpR (Fin.last d)
            simp [Fin.snoc, hdir] at hlast
          rw [ihR.2 hnpR]
          intro heq
          change (f u).colPerm _ _ = (f u).colPerm _ _ at heq
          exact ihL.1 hpL (((f u).colPerm _).injective heq)
        · have hpR : prefixMatch (by omega) j₀ (Fin.snoc p true) := by
            intro t
            induction t using Fin.lastCases with
            | last => simp [Fin.snoc, hdir]
            | cast t' => simpa [Fin.snoc] using hp t'
          have hnpL : ¬ prefixMatch (by omega) j₀ (Fin.snoc p false) := by
            intro hpL
            have hlast := hpL (Fin.last d)
            simp [Fin.snoc, hdir] at hlast
          rw [ihL.2 hnpL]
          intro heq
          exact ihR.1 hpR ((f u).rowPerm _ |>.injective heq)
      · intro hnp
        have hnpL : ¬ prefixMatch (by omega) j₀ (Fin.snoc p false) := fun h =>
          hnp fun t => by simpa [Fin.snoc] using h t.castSucc
        have hnpR : ¬ prefixMatch (by omega) j₀ (Fin.snoc p true) := fun h =>
          hnp fun t => by simpa [Fin.snoc] using h t.castSucc
        rw [ihL.2 hnpL, ihR.2 hnpR]

/-- **`Lemma 1` (Single-Leaf Flip Sensitivity, `k ≥ 2`):**
If `I₁` and `I₂` have constrained gates `f u ∈ \mathcal{F}_k` and differ ONLY at a single leaf
`j₀`, then their root evaluations differ (`evalFT I₁ ≠ evalFT I₂`). -/
theorem in14_lemma1_single_leaf_flip_ne {h k : Nat}
    (f : InternalNode h → ConstrainedMatrix k)
    (I₁ I₂ : FTInstance h k)
    (hg₁ : I₁.gate = fun u => (f u).mat)
    (hg₂ : I₂.gate = fun u => (f u).mat)
    (j₀ : LeafNode h)
    (hother : ∀ j : LeafNode h, j ≠ j₀ → I₁.leaf j = I₂.leaf j)
    (hdiff : I₁.leaf j₀ ≠ I₂.leaf j₀) :
    evalFT I₁ ≠ evalFT I₂ := by
  apply (evalAux_single_leaf_flip f I₁ I₂ hg₁ hg₂ j₀ hother hdiff h 0 (Nat.zero_add h) Fin.elim0).1
  intro t
  exact Fin.elim0 t

/-- Choose a different element in `Fin k` when `2 ≤ k`. -/
def otherFin {k : Nat} (hk : 2 ≤ k) (v : Fin k) : Fin k :=
  if v.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩

/-- `otherFin hk v ≠ v` for all `2 ≤ k` and `v : Fin k`. -/
theorem otherFin_ne {k : Nat} (hk : 2 ≤ k) (v : Fin k) : otherFin hk v ≠ v := by
  unfold otherFin
  split_ifs with hv
  · intro h
    simp only [Fin.ext_iff] at h
    omega
  · intro h
    simp only [Fin.ext_iff] at h
    omega

/-- Helper: pad a prefix `p : Fin d → Bool` (`d ≤ h`) with `false` to a full leaf `LeafNode h`. -/
private def padFalseLeaf {h d : Nat} (_hd : d ≤ h) (p : Fin d → Bool) : LeafNode h :=
  fun t => if ht : t.1 < d then p ⟨t.1, ht⟩ else false

private theorem evalAux_addMatrix_zero_of_disjoint {h k : Nat} (hk : 1 ≤ k)
    (I : FTInstance h k) (hg : ∀ u, I.gate u = (addMatrix hk).mat) :
    ∀ (r d : Nat) (hdr : d + r = h) (p : Fin d → Bool),
      (∀ j : LeafNode h, prefixMatch (by omega) j p → I.leaf j = ⟨0, hk⟩) →
      evalAux I r d hdr p = ⟨0, hk⟩
  | 0, d, hdr, p, hz => by
      subst hdr
      simp only [evalAux]
      apply hz
      intro t; rfl
  | r + 1, d, hdr, p, hz => by
      simp only [evalAux, hg, addMatrix]
      have hL := evalAux_addMatrix_zero_of_disjoint hk I hg r (d + 1) (by omega) (Fin.snoc p false)
        fun j hj => hz j fun t => by simpa [Fin.snoc] using hj t.castSucc
      have hR := evalAux_addMatrix_zero_of_disjoint hk I hg r (d + 1) (by omega) (Fin.snoc p true)
        fun j hj => hz j fun t => by simpa [Fin.snoc] using hj t.castSucc
      rw [hL, hR, addFin_zero hk]

private theorem evalAux_addMatrix_unique_leaf {h k : Nat} (hk : 1 ≤ k)
    (I : FTInstance h k) (hg : ∀ u, I.gate u = (addMatrix hk).mat)
    (j₀ : LeafNode h) (val : Fin k)
    (hval : I.leaf j₀ = val) :
    ∀ (r d : Nat) (hdr : d + r = h) (p : Fin d → Bool),
      prefixMatch (by omega) j₀ p →
      (∀ j : LeafNode h, j ≠ j₀ → prefixMatch (by omega) j p → I.leaf j = ⟨0, hk⟩) →
      evalAux I r d hdr p = val
  | 0, d, hdr, p, hp, _ => by
      subst hdr
      simp only [evalAux]
      have hpj : p = j₀ := funext fun t => by simpa using hp t
      simpa [hpj] using hval
  | r + 1, d, hdr, p, hp, hrest => by
      simp only [evalAux, hg, addMatrix]
      cases hdir : j₀ ⟨d, by omega⟩
      · have hpL : prefixMatch (by omega) j₀ (Fin.snoc p false) := fun t => by
          induction t using Fin.lastCases with
          | last => simp [Fin.snoc, hdir]
          | cast t' => simpa [Fin.snoc] using hp t'
        have hL := evalAux_addMatrix_unique_leaf hk I hg j₀ val hval r (d + 1) (by omega)
          (Fin.snoc p false) hpL fun j hj hjp =>
            hrest j hj fun t => by simpa [Fin.snoc] using hjp t.castSucc
        have hR : evalAux I r (d + 1) (by omega) (Fin.snoc p true) = ⟨0, hk⟩ := by
          apply evalAux_addMatrix_zero_of_disjoint hk I hg
          intro j hjp
          have hjne : j ≠ j₀ := by
            intro heq; subst heq
            have hl := hjp (Fin.last d)
            simp [Fin.snoc, hdir] at hl
          exact hrest j hjne fun t => by simpa [Fin.snoc] using hjp t.castSucc
        rw [hL, hR, addFin_zero hk]
      · have hpR : prefixMatch (by omega) j₀ (Fin.snoc p true) := fun t => by
          induction t using Fin.lastCases with
          | last => simp [Fin.snoc, hdir]
          | cast t' => simpa [Fin.snoc] using hp t'
        have hR := evalAux_addMatrix_unique_leaf hk I hg j₀ val hval r (d + 1) (by omega)
          (Fin.snoc p true) hpR fun j hj hjp =>
            hrest j hj fun t => by simpa [Fin.snoc] using hjp t.castSucc
        have hL : evalAux I r (d + 1) (by omega) (Fin.snoc p false) = ⟨0, hk⟩ := by
          apply evalAux_addMatrix_zero_of_disjoint hk I hg
          intro j hjp
          have hjne : j ≠ j₀ := by
            intro heq; subst heq
            have hl := hjp (Fin.last d)
            simp [Fin.snoc, hdir] at hl
          exact hrest j hjne fun t => by simpa [Fin.snoc] using hjp t.castSucc
        rw [hL, hR, zero_addFin hk]

private theorem evalAux_single_gate_flip {h k : Nat}
    (f : InternalNode h → ConstrainedMatrix k)
    (u₀ : InternalNode h)
    (I₁ I₂ : FTInstance h k)
    (hg₁ : ∀ u, I₁.gate u = (f u).mat)
    (hg₂ : ∀ u ≠ u₀, I₂.gate u = (f u).mat)
    (hl : I₁.leaf = I₂.leaf)
    (hdiff_u : ∀ r d (hdr : d + r = h), d = u₀.1.val → ∀ (hp : d < h) (p : Fin d → Bool),
      ⟨⟨d, hp⟩, p⟩ = u₀ → evalAux I₁ r d hdr p ≠ evalAux I₂ r d hdr p) :
    ∀ (r d : Nat) (hdr : d + r = h) (p : Fin d → Bool),
      (d ≤ u₀.1.val → prefixMatch (by omega) (padFalseLeaf (le_of_lt u₀.1.isLt) u₀.2) p →
        evalAux I₁ r d hdr p ≠ evalAux I₂ r d hdr p) ∧
      ((¬ prefixMatch (by omega) (padFalseLeaf (le_of_lt u₀.1.isLt) u₀.2) p ∨ u₀.1.val < d) →
        evalAux I₁ r d hdr p = evalAux I₂ r d hdr p)
  | 0, d, hdr, p => by
      subst hdr
      simp only [evalAux]
      constructor
      · intro hle _; exact absurd hle (by have := u₀.1.isLt; omega)
      · intro _; rw [hl]
  | r + 1, d, hdr, p => by
      have ihL := evalAux_single_gate_flip f u₀ I₁ I₂ hg₁ hg₂ hl hdiff_u r (d + 1) (by omega)
        (Fin.snoc p false)
      have ihR := evalAux_single_gate_flip f u₀ I₁ I₂ hg₁ hg₂ hl hdiff_u r (d + 1) (by omega)
        (Fin.snoc p true)
      let jU := padFalseLeaf (le_of_lt u₀.1.isLt) u₀.2
      constructor
      · intro hle hp
        by_cases heq_d : d = u₀.1.val
        · have hp_eq : p = heq_d ▸ u₀.2 := by
            funext t
            have hpt := hp t
            simp only [padFalseLeaf] at hpt
            have ht : t.1 < u₀.1.val := by omega
            simp only [ht, ↓reduceDIte] at hpt
            subst heq_d
            exact hpt
          have hu_eq : (⟨⟨d, by omega⟩, p⟩ : InternalNode h) = u₀ := by
            rcases u₀ with ⟨⟨du, hdu⟩, pu⟩
            dsimp only at heq_d
            subst heq_d
            simpa using hp_eq
          exact hdiff_u (r + 1) d hdr heq_d (by omega) p hu_eq
        · have hlt : d < u₀.1.val := by omega
          have hne_u : (⟨⟨d, by omega⟩, p⟩ : InternalNode h) ≠ u₀ := by
            intro h
            have hval := congrArg (fun x => x.1.val) h
            dsimp only at hval
            omega
          simp only [evalAux, hg₁, hg₂ _ hne_u]
          cases hdir : u₀.2 ⟨d, hlt⟩
          · have hjL : jU ⟨d, by omega⟩ = false := by simp [jU, padFalseLeaf, hlt, hdir]
            have hpL : prefixMatch (by omega) jU (Fin.snoc p false) := fun t => by
              induction t using Fin.lastCases with
              | last => simp [Fin.snoc, hjL]
              | cast t' => simpa [Fin.snoc] using hp t'
            have hnpR : ¬ prefixMatch (by omega) jU (Fin.snoc p true) := fun h => by
              have hl := h (Fin.last d); simp [Fin.snoc, hjL] at hl
            rw [ihR.2 (Or.inl hnpR)]
            intro heq
            change (f ⟨⟨d, by omega⟩, p⟩).colPerm _ _ = (f ⟨⟨d, by omega⟩, p⟩).colPerm _ _ at heq
            exact ihL.1 (by omega) hpL (((f ⟨⟨d, by omega⟩, p⟩).colPerm _).injective heq)
          · have hjR : jU ⟨d, by omega⟩ = true := by simp [jU, padFalseLeaf, hlt, hdir]
            have hpR : prefixMatch (by omega) jU (Fin.snoc p true) := fun t => by
              induction t using Fin.lastCases with
              | last => simp [Fin.snoc, hjR]
              | cast t' => simpa [Fin.snoc] using hp t'
            have hnpL : ¬ prefixMatch (by omega) jU (Fin.snoc p false) := fun h => by
              have hl := h (Fin.last d); simp [Fin.snoc, hjR] at hl
            rw [ihL.2 (Or.inl hnpL)]
            intro heq
            exact ihR.1 (by omega) hpR ((f ⟨⟨d, by omega⟩, p⟩).rowPerm _ |>.injective heq)
      · intro hor
        have hne_u : (⟨⟨d, by omega⟩, p⟩ : InternalNode h) ≠ u₀ := by
          intro heq
          rcases hor with hnp | hgt
          · apply hnp
            intro t
            have ht : t.1 < u₀.1.val := by
              have hval := congrArg (fun x => x.1.val) heq
              dsimp only at hval
              omega
            simp only [padFalseLeaf, ht, ↓reduceDIte]
            rcases u₀ with ⟨⟨du, hdu⟩, pu⟩
            cases heq
            rfl
          · have hval := congrArg (fun x => x.1.val) heq
            dsimp only at hval
            omega
        simp only [evalAux, hg₁, hg₂ _ hne_u]
        rcases hor with hnp | hgt
        · have hnpL : ¬ prefixMatch (by omega) jU (Fin.snoc p false) := fun h =>
            hnp fun t => by simpa [Fin.snoc] using h t.castSucc
          have hnpR : ¬ prefixMatch (by omega) jU (Fin.snoc p true) := fun h =>
            hnp fun t => by simpa [Fin.snoc] using h t.castSucc
          rw [ihL.2 (Or.inl hnpL), ihR.2 (Or.inl hnpR)]
        · rw [ihL.2 (Or.inr (by omega)), ihR.2 (Or.inr (by omega))]

/-- **`Lemma 2` (Mandatory States & Leaf Reads, `k ≥ 2`, `[P2-IN14-K1]`):**
For any `2 ≤ k` and any `B : TEPDBP h k` solving `FT_{h+1}(k)`:
1. For every internal node `u : InternalNode h` and values `a, b : Fin k`, `B` has at least one
   non-sink state labeled `.internal u a b`.
2. For every legal instance `I` (gates in `\mathcal{F}_k`) and every leaf `j₀ : LeafNode h`,
   the execution trace `B.execTraceFrom I B.start` contains a state querying `.leaf j₀`. -/
theorem in14_lemma2_mandatory_labels {h k : Nat} (hk : 2 ≤ k) (B : TEPDBP h k)
    (hsol : B.SolvesAll) :
    (∀ (u : InternalNode h) (a b : Fin k),
      ∃ s : Fin B.numStates, B.isSink s = false ∧ B.label s = .internal u a b) ∧
    (∀ (f : InternalNode h → ConstrainedMatrix k) (l : LeafNode h → Fin k) (j₀ : LeafNode h),
      let I : FTInstance h k := { gate := fun u => (f u).mat, leaf := l }
      ∃ s ∈ B.execTraceFrom I B.start, B.label s = .leaf j₀) := by
  constructor
  · intro ⟨⟨d₀v, hd₀v⟩, p₀⟩ a b
    by_contra hmiss
    have hk1 : 1 ≤ k := by omega
    let jL := padFalseLeaf (by omega : d₀v + 1 ≤ h) (Fin.snoc p₀ false)
    let jR := padFalseLeaf (by omega : d₀v + 1 ≤ h) (Fin.snoc p₀ true)
    let l₀ : LeafNode h → Fin k := fun j =>
      if j = jL then a else if j = jR then b else ⟨0, hk1⟩
    let I₁ : FTInstance h k := { gate := fun _ => (addMatrix hk1).mat, leaf := l₀ }
    let g₂ : InternalNode h → Fin k → Fin k → Fin k := fun u x y =>
      if u = ⟨⟨d₀v, hd₀v⟩, p₀⟩ ∧ x = a ∧ y = b then otherFin hk ((addMatrix hk1).mat a b)
      else (addMatrix hk1).mat x y
    let I₂ : FTInstance h k := { gate := g₂, leaf := l₀ }
    have hjLR : jL ≠ jR := by
      intro heq
      have hval := congrFun heq ⟨d₀v, hd₀v⟩
      simp [jL, jR, padFalseLeaf, Fin.snoc] at hval
    have hL_eval : ∀ r (hr : (d₀v + 1) + r = h),
        evalAux I₁ r (d₀v + 1) hr (Fin.snoc p₀ false) = a := by
      intro r hr
      apply evalAux_addMatrix_unique_leaf hk1 I₁ (fun _ => rfl) jL a
      · simp [I₁, l₀]
      · intro t
        simp only [jL, padFalseLeaf, t.isLt, ↓reduceDIte]
      · intro j hj hjp
        have hjneR : j ≠ jR := by
          intro heq; subst heq
          have hl := hjp (Fin.last d₀v)
          simp [jR, padFalseLeaf, Fin.snoc] at hl
        simp [I₁, l₀, hj, hjneR]
    have hR_eval : ∀ r (hr : (d₀v + 1) + r = h),
        evalAux I₁ r (d₀v + 1) hr (Fin.snoc p₀ true) = b := by
      intro r hr
      apply evalAux_addMatrix_unique_leaf hk1 I₁ (fun _ => rfl) jR b
      · simp [I₁, l₀, hjLR.symm]
      · intro t
        simp only [jR, padFalseLeaf, t.isLt, ↓reduceDIte]
      · intro j hj hjp
        have hjneL : j ≠ jL := by
          intro heq; subst heq
          have hl := hjp (Fin.last d₀v)
          simp [jL, padFalseLeaf, Fin.snoc] at hl
        simp [I₁, l₀, hj, hjneL]
    have heq_sub : ∀ (r d : Nat) (hdr : d + r = h) (p : Fin d → Bool),
        d₀v < d → evalAux I₁ r d hdr p = evalAux I₂ r d hdr p := by
      intro r
      induction r with
      | zero =>
          intro d hdr p _
          subst hdr; rfl
      | succ r ih =>
          intro d hdr p hd
          have hne : (⟨⟨d, by omega⟩, p⟩ : InternalNode h) ≠ ⟨⟨d₀v, hd₀v⟩, p₀⟩ := by
            intro h
            have hval := congrArg (fun x => x.1.val) h
            dsimp only at hval
            omega
          simp only [evalAux, I₁, I₂, g₂, hne, false_and, ↓reduceIte]
          rw [ih (d + 1) (by omega) (Fin.snoc p false) (by omega),
            ih (d + 1) (by omega) (Fin.snoc p true) (by omega)]
    have heval_ne : evalFT I₁ ≠ evalFT I₂ := by
      apply (evalAux_single_gate_flip (fun _ => addMatrix hk1) ⟨⟨d₀v, hd₀v⟩, p₀⟩ I₁ I₂
        (fun _ => rfl) (fun u hu => by simp [I₂, g₂, hu]) rfl
        (fun r d hdr _ hp p hu => by
          cases hu
          rcases r with _ | r
          · omega
          · have hL1 := hL_eval r (by omega)
            have hR1 := hR_eval r (by omega)
            have hL2 : evalAux I₂ r (d₀v + 1) (by omega) (Fin.snoc p₀ false) = a := by
              rw [← heq_sub r (d₀v + 1) (by omega) (Fin.snoc p₀ false) (by omega)]
              exact hL1
            have hR2 : evalAux I₂ r (d₀v + 1) (by omega) (Fin.snoc p₀ true) = b := by
              rw [← heq_sub r (d₀v + 1) (by omega) (Fin.snoc p₀ true) (by omega)]
              exact hR1
            simp only [evalAux, I₁, I₂, g₂, true_and, hL1, hR1, hL2, hR2, ↓reduceIte]
            exact (otherFin_ne hk _).symm)
        h 0 (Nat.zero_add h) Fin.elim0).1 (Nat.zero_le _)
      intro t; exact Fin.elim0 t
    have hrun_eq : runToSinkFrom B I₁ B.start = runToSinkFrom B I₂ B.start := by
      refine B.runToSink_congr_execTrace I₁ I₂ B.start fun q hq => ?_
      cases hlbl : B.label q with
      | leaf j => rfl
      | internal u x y =>
          have hns : B.isSink q = false := B.not_isSink_of_mem_execTraceFrom I₁ hq
          have hne : u ≠ ⟨⟨d₀v, hd₀v⟩, p₀⟩ ∨ x ≠ a ∨ y ≠ b := by
            by_contra hall
            push Not at hall
            rcases hall with ⟨rfl, rfl, rfl⟩
            exact hmiss ⟨q, hns, hlbl⟩
          simp only [queryVal, I₁, I₂, g₂]
          split_ifs with hcond
          · exfalso
            rcases hne with h | h | h
            · exact h hcond.1
            · exact h hcond.2.1
            · exact h hcond.2.2
          · rfl
    have hbeval : B.eval I₁ = B.eval I₂ := congrArg B.sinkOut hrun_eq
    rw [hsol I₁, hsol I₂] at hbeval
    exact heval_ne hbeval
  · intro f l j₀ I
    by_contra hmiss
    let l' : LeafNode h → Fin k := Function.update l j₀ (otherFin hk (l j₀))
    let I' : FTInstance h k := { gate := fun u => (f u).mat, leaf := l' }
    have heq_run : runToSinkFrom B I B.start = runToSinkFrom B I' B.start := by
      refine B.runToSink_congr_execTrace I I' B.start fun q hq => ?_
      cases hlbl : B.label q with
      | internal u x y => rfl
      | leaf j =>
          have hne : j ≠ j₀ := by
            intro hjj; subst hjj
            exact hmiss ⟨q, hq, hlbl⟩
          simp [queryVal, I, I', l', hne]
    have hbeval : B.eval I = B.eval I' := congrArg B.sinkOut heq_run
    rw [hsol I, hsol I'] at hbeval
    exact in14_lemma1_single_leaf_flip_ne f I I' rfl rfl j₀
      (fun j hj => by simp [I, I', l', hj])
      (by simp [I, I', l', (otherFin_ne hk (l j₀)).symm]) hbeval

/-- Second-leaf elimination reduction (`Lemma 3`, closed all-input proof with arbitrary
bypass constant `c₀ : Fin k`, `[E-IN14-3]`, `[P2-IN14-INDEX]`, `[P2-IN14-RO-SCOPE]`):
given any `h ≥ 0`, `1 ≤ k`, `c₀ : Fin k`, and `B : TEPDBP (h + 1) k` solving `FT_{h+2}(k)`,
there exists `B' : TEPDBP h k` solving `FT_{h+1}(k)` such that
`k ^ 2 * B'.leafStateCount ≤ B.secondLeafStateCount` and `IsReadOnceTEPDBP B → IsReadOnceTEPDBP B'`. -/
theorem in14_lemma3_secondLeaf_reduction {h k : Nat} (hk : 1 ≤ k) (c₀ : Fin k)
    (B : TEPDBP (h + 1) k) (hsol : B.SolvesAll) :
    ∃ B' : TEPDBP h k,
      B'.SolvesAll ∧
      k ^ 2 * B'.leafStateCount ≤ B.secondLeafStateCount ∧
      (IsReadOnceTEPDBP B → IsReadOnceTEPDBP B') := by
  let projSL' (u : InternalNode (h + 1)) : Option (Fin h → Bool) :=
    if hu : u.1.val = h then some (fun t => u.2 ⟨t.1, by rw [hu]; exact t.isLt⟩) else none
  let pairFib (i : Fin h → Bool) (p : Fin k × Fin k) : Finset (Fin B.numStates) :=
    Finset.univ.filter fun s =>
      !B.isSink s &&
        match B.label s with
        | .internal u x y => decide (projSL' u = some i) && decide ((x, y) = p)
        | .leaf _ => false
  have hne_pair : (Finset.univ : Finset (Fin k × Fin k)).Nonempty :=
    ⟨(⟨0, hk⟩, ⟨0, hk⟩), Finset.mem_univ _⟩
  let minPair : (Fin h → Bool) → Fin k × Fin k := fun i =>
    (Finset.exists_min_image (Finset.univ : Finset (Fin k × Fin k))
      (fun p => (pairFib i p).card) hne_pair).choose
  have hmin_spec : ∀ i (p : Fin k × Fin k),
      (pairFib i (minPair i)).card ≤ (pairFib i p).card := fun i p =>
    (Finset.exists_min_image (Finset.univ : Finset (Fin k × Fin k))
      (fun p => (pairFib i p).card) hne_pair).choose_spec.2 p (Finset.mem_univ p)
  let kill : Fin B.numStates → Bool := fun s =>
    if B.isSink s then false
    else match B.label s with
    | .leaf _ => true
    | .internal u x y =>
        match projSL' u with
        | some i => decide ((x, y) ≠ minPair i)
        | none => false
  have hkill_sink : ∀ s, B.isSink s = true → kill s = false := fun s hs => by
    simp [kill, hs]
  let choice : Fin B.numStates → Fin k := fun s =>
    match B.label s with
    | .leaf j =>
        if j (Fin.last h) = false then (minPair (Fin.init j)).1 else (minPair (Fin.init j)).2
    | .internal .. => c₀
  let relabel : NodeLabel (h + 1) k → NodeLabel h k := fun
    | .internal u x y =>
        if hd : u.1.val < h then .internal ⟨⟨u.1.val, hd⟩, u.2⟩ x y
        else .leaf (fun t => u.2 ⟨t.1, by have := u.1.isLt; omega⟩)
    | .leaf j => .leaf (Fin.init j)
  let B' := bypassBP B kill choice relabel
  refine ⟨B', ?_, ?_, ?_⟩
  · intro I'
    let liftInst : FTInstance (h + 1) k :=
      { gate := fun u x y =>
          if hd : u.1.val < h then I'.gate ⟨⟨u.1.val, hd⟩, u.2⟩ x y
          else
            if (x, y) = minPair (fun t => u.2 ⟨t.1, by have := u.1.isLt; omega⟩) then
              I'.leaf (fun t => u.2 ⟨t.1, by have := u.1.isLt; omega⟩)
            else c₀
        leaf := fun j =>
          if j (Fin.last h) = false then (minPair (Fin.init j)).1 else (minPair (Fin.init j)).2 }
    have heval_lift : ∀ (r d : Nat) (hdr : d + r = h) (p : Fin d → Bool),
        evalAux liftInst (r + 1) d (by omega) p = evalAux I' r d hdr p := by
      intro r
      induction r with
      | zero =>
          intro d hdr p
          subst hdr
          conv_lhs => rw [evalAux]
          conv_rhs => rw [evalAux]
          have hgate :
              liftInst.gate ⟨⟨d, by omega⟩, p⟩ = fun x y =>
                if (x, y) = minPair (fun t : Fin (d + 0) => p ⟨t.1, by omega⟩) then
                  I'.leaf (fun t : Fin (d + 0) => p ⟨t.1, by omega⟩)
                else c₀ := by
            dsimp only [liftInst]
            simp only [Nat.add_zero, Nat.lt_irrefl, ↓reduceDIte]
          have hevL : evalAux liftInst 0 (d + 1) (by omega) (Fin.snoc p false) =
              (minPair (fun t : Fin (d + 0) => p ⟨t.1, by omega⟩)).1 := by
            rw [evalAux]
            dsimp only [liftInst]
            have hlast : (fun t : Fin (d + 0 + 1) =>
                (Fin.snoc (α := fun _ => Bool) p false) ⟨t.1, by have := t.isLt; omega⟩)
                  (Fin.last (d + 0)) = false := by
              have hfin : (⟨(Fin.last (d + 0)).1, by have := (Fin.last (d + 0)).isLt; omega⟩ :
                  Fin (d + 1)) = Fin.last d := by
                ext; simp
              dsimp only
              rw [hfin, Fin.snoc_last]
            have hinit : Fin.init (fun t : Fin (d + 0 + 1) =>
                (Fin.snoc (α := fun _ => Bool) p false) ⟨t.1, by have := t.isLt; omega⟩) =
                fun t : Fin (d + 0) => p ⟨t.1, by have := t.isLt; omega⟩ := by
              ext t
              simp [Fin.init, Fin.snoc, show t.1 < d from by have := t.isLt; omega]
            simp only [hlast, hinit, ↓reduceIte]
          have hevR : evalAux liftInst 0 (d + 1) (by omega) (Fin.snoc p true) =
              (minPair (fun t : Fin (d + 0) => p ⟨t.1, by omega⟩)).2 := by
            rw [evalAux]
            dsimp only [liftInst]
            have hlast : (fun t : Fin (d + 0 + 1) =>
                (Fin.snoc (α := fun _ => Bool) p true) ⟨t.1, by have := t.isLt; omega⟩)
                  (Fin.last (d + 0)) = true := by
              have hfin : (⟨(Fin.last (d + 0)).1, by have := (Fin.last (d + 0)).isLt; omega⟩ :
                  Fin (d + 1)) = Fin.last d := by
                ext; simp
              dsimp only
              rw [hfin, Fin.snoc_last]
            have hinit : Fin.init (fun t : Fin (d + 0 + 1) =>
                (Fin.snoc (α := fun _ => Bool) p true) ⟨t.1, by have := t.isLt; omega⟩) =
                fun t : Fin (d + 0) => p ⟨t.1, by have := t.isLt; omega⟩ := by
              ext t
              simp [Fin.init, Fin.snoc, show t.1 < d from by have := t.isLt; omega]
            simp only [hlast, hinit, Bool.true_eq_false, ↓reduceIte]
          rw [hgate, hevL, hevR]
          dsimp only
          rw [Prod.mk.eta]
          simp only [↓reduceIte]
      | succ r ih =>
          intro d hdr p
          conv_lhs => rw [evalAux]
          conv_rhs => rw [evalAux]
          dsimp only [liftInst]
          have hlt : d < h := by omega
          simp only [hlt, ↓reduceDIte]
          rw [ih (d + 1) (by omega) (Fin.snoc p false), ih (d + 1) (by omega) (Fin.snoc p true)]
    have heval_root : evalFT liftInst = evalFT I' :=
      heval_lift h 0 (Nat.zero_add h) Fin.elim0
    have hkill_val : ∀ s, B.isSink s = false → kill s = true →
        queryVal liftInst (B.label s) = choice s := by
      intro s hns hk_t
      cases hlbl : B.label s with
      | leaf j =>
          simp [queryVal, liftInst, choice, hlbl]
      | internal u x y =>
          simp only [kill, hns, Bool.false_eq_true, ↓reduceIte, hlbl] at hk_t
          cases hpj : projSL' u with
          | none => simp [hpj] at hk_t
          | some i =>
              simp only [hpj, decide_eq_true_eq] at hk_t
              have hu_eq : u.1.val = h := by
                unfold projSL' at hpj
                split_ifs at hpj with hu; exact hu
              have hnot : ¬ u.1.val < h := by omega
              have hiu : (fun t : Fin h => u.2 ⟨t.1, by have := u.1.isLt; omega⟩) = i := by
                unfold projSL' at hpj
                simp only [hu_eq, ↓reduceDIte, Option.some.injEq] at hpj
                exact hpj
              dsimp only [queryVal, liftInst, choice]
              simp only [hlbl, hnot, ↓reduceDIte]
              rw [hiu]
              simp [hk_t]
    have hsurv_val : ∀ s, B.isSink s = false → kill s = false →
        queryVal I' (relabel (B.label s)) = queryVal liftInst (B.label s) := by
      intro s hns hk_f
      cases hlbl : B.label s with
      | leaf j =>
          simp [kill, hns, hlbl] at hk_f
      | internal u x y =>
          simp only [kill, hns, Bool.false_eq_true, ↓reduceIte, hlbl] at hk_f
          cases hpj : projSL' u with
          | none =>
              have hlt : u.1.val < h := by
                unfold projSL' at hpj
                split_ifs at hpj with hu
                have := u.1.isLt; omega
              simp [queryVal, relabel, liftInst, hlt]
          | some i =>
              simp only [hpj, decide_eq_false_iff_not, ne_eq, not_not] at hk_f
              have hu_eq : u.1.val = h := by
                unfold projSL' at hpj
                split_ifs at hpj with hu; exact hu
              have hnot : ¬ u.1.val < h := by omega
              have hiu : (fun t : Fin h => u.2 ⟨t.1, by have := u.1.isLt; omega⟩) = i := by
                unfold projSL' at hpj
                simp only [hu_eq, ↓reduceDIte, Option.some.injEq] at hpj
                exact hpj
              dsimp only [queryVal, relabel, liftInst]
              simp only [hnot, ↓reduceDIte]
              rw [hiu]
              simp [hk_f]
    have hrun := bypassBP_runToSink B kill hkill_sink choice relabel liftInst I' hkill_val hsurv_val B.start
    change B'.sinkOut (runToSinkFrom B' I' B'.start) = evalFT I'
    simp only [B', bypassBP] at hrun ⊢
    rw [hrun]
    exact (hsol liftInst).trans heval_root
  · let S_leaf := Finset.univ.filter fun s => B'.isLeafState s = true
    let S_min := (Finset.univ : Finset (Fin h → Bool)).sigma fun i => pairFib i (minPair i)
    let S_all := ((Finset.univ : Finset (Fin h → Bool)).product
      (Finset.univ : Finset (Fin k × Fin k))).sigma fun ip => pairFib ip.1 ip.2
    let S_sec := Finset.univ.filter fun s => B.isSecondLeafState s = true
    have hleaf_le_min : S_leaf.card ≤ S_min.card := by
      let iOf (s : Fin B.numStates) : Fin h → Bool :=
        match B.label s with
        | .internal u _ _ =>
            if hu : u.1.val = h then fun t => u.2 ⟨t.1, by rw [hu]; exact t.isLt⟩
            else fun _ => false
        | .leaf j => Fin.init j
      let fMap : Fin B.numStates → Σ _ : Fin h → Bool, Fin B.numStates := fun s => ⟨iOf s, s⟩
      refine Finset.card_le_card_of_injOn fMap (fun s hs => ?_) (fun s₁ _ s₂ _ h => congrArg Sigma.snd h)
      have hs' := (Finset.mem_filter.mp (Finset.mem_coe.mp hs)).2
      simp only [B', bypassBP, TEPDBP.isLeafState, Bool.and_eq_true, Bool.not_eq_true',
        Bool.or_eq_false_iff] at hs'
      rcases hs' with ⟨⟨hns, hnk⟩, hrel⟩
      cases hlbl : B.label s with
      | leaf j => simp [kill, hns, hlbl] at hnk
      | internal u x y =>
          simp only [kill, hns, Bool.false_eq_true, ↓reduceIte, hlbl] at hnk
          simp only [relabel, hlbl] at hrel
          by_cases hlt : u.1.val < h
          · simp [hlt] at hrel
          · have hu_eq : u.1.val = h := by have := u.1.isLt; omega
            have hpj : projSL' u = some (fun t : Fin h => u.2 ⟨t.1, by rw [hu_eq]; exact t.isLt⟩) := by
              unfold projSL'
              simp [hu_eq]
            simp only [hpj, decide_eq_false_iff_not, ne_eq, not_not] at hnk
            let s₀ : Fin B.numStates := s
            have hs_fib : s₀ ∈ pairFib (fun t : Fin h => u.2 ⟨t.1, by rw [hu_eq]; exact t.isLt⟩)
                (minPair (fun t : Fin h => u.2 ⟨t.1, by rw [hu_eq]; exact t.isLt⟩)) := by
              dsimp only [pairFib]
              rw [Finset.mem_filter]
              refine ⟨Finset.mem_univ _, ?_⟩
              simp [s₀, hns, hlbl, hpj, hnk]
            have hi_eq : iOf s₀ = fun t : Fin h => u.2 ⟨t.1, by rw [hu_eq]; exact t.isLt⟩ := by
              simp [iOf, s₀, hlbl, hu_eq]
            rw [Finset.mem_coe]
            simp only [S_min, Finset.mem_sigma, fMap]
            refine ⟨Finset.mem_univ _, ?_⟩
            change s₀ ∈ pairFib (iOf s₀) (minPair (iOf s₀))
            rw [hi_eq]
            exact hs_fib
    have hk2_min_le_all : k ^ 2 * S_min.card ≤ S_all.card := by
      rw [Finset.card_sigma, Finset.card_sigma, Finset.mul_sum]
      calc ∑ i : Fin h → Bool, k ^ 2 * (pairFib i (minPair i)).card
          = ∑ i : Fin h → Bool, ∑ _ : Fin k × Fin k, (pairFib i (minPair i)).card := by
              congr 1; funext i
              simp [Finset.sum_const, Fintype.card_prod, Fintype.card_fin, sq]
        _ ≤ ∑ i : Fin h → Bool, ∑ p : Fin k × Fin k, (pairFib i p).card := by
              refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun p _ => hmin_spec i p
        _ = ∑ ip : (Fin h → Bool) × (Fin k × Fin k), (pairFib ip.1 ip.2).card := by
              rw [← Fintype.sum_prod_type']
    have hall_le_sec : S_all.card ≤ S_sec.card := by
      refine Finset.card_le_card_of_injOn (fun x => x.2) (fun x hx => ?_) ?_
      · rw [Finset.mem_coe] at hx
        simp only [S_all, Finset.mem_sigma] at hx
        have hxf := hx.2
        simp only [pairFib, Finset.mem_filter, Finset.mem_univ, true_and,
          Bool.and_eq_true] at hxf
        rcases hxf with ⟨hns, hmatch⟩
        cases hlbl : B.label x.2 with
        | leaf j => simp [hlbl] at hmatch
        | internal u x' y' =>
            simp only [hlbl, Bool.and_eq_true, decide_eq_true_eq] at hmatch
            have hu_eq : u.1.val = h := by
              have hpj := hmatch.1
              unfold projSL' at hpj
              split_ifs at hpj with hu; exact hu
            have hlast : u.1 = Fin.last h := Fin.ext hu_eq
            rw [Finset.mem_coe]
            simp only [S_sec, Finset.mem_filter, Finset.mem_univ, true_and,
              TEPDBP.isSecondLeafState, Bool.and_eq_true, hlbl, hlast, decide_true, and_true]
            exact hns
      · intro x₁ hx₁ x₂ hx₂ heq
        dsimp only at heq
        rcases x₁ with ⟨⟨i₁, p₁⟩, s₁⟩
        rcases x₂ with ⟨⟨i₂, p₂⟩, s₂⟩
        dsimp only at heq
        subst heq
        simp only [Finset.mem_coe, S_all, Finset.mem_sigma] at hx₁ hx₂
        have hx₁_f := hx₁.2
        have hx₂_f := hx₂.2
        cases hlbl : B.label s₁ with
        | leaf j =>
            simp [pairFib, Finset.mem_filter, hlbl] at hx₁_f
        | internal u x y =>
            simp only [pairFib, Finset.mem_filter, Finset.mem_univ, true_and,
              Bool.and_eq_true, hlbl, decide_eq_true_eq] at hx₁_f hx₂_f
            rcases hx₁_f with ⟨_, hi₁, hp₁⟩
            rcases hx₂_f with ⟨_, hi₂, hp₂⟩
            have hi : i₁ = i₂ := Option.some.inj (hi₁.symm.trans hi₂)
            have hp : p₁ = p₂ := hp₁.symm.trans hp₂
            subst hi hp
            rfl
    calc k ^ 2 * B'.leafStateCount
        = k ^ 2 * S_leaf.card := rfl
      _ ≤ k ^ 2 * S_min.card := Nat.mul_le_mul_left _ hleaf_le_min
      _ ≤ S_all.card := hk2_min_le_all
      _ ≤ S_sec.card := hall_le_sec
      _ = B.secondLeafStateCount := rfl
  · intro hro
    apply bypassBP_isReadOnce B kill hkill_sink choice relabel hro
    intro s₁ s₂ hs₁ hk₁ hs₂ hk₂ hrel
    cases h1 : B.label s₁ with
    | leaf j => simp [kill, hs₁, h1] at hk₁
    | internal u₁ x₁ y₁ =>
        cases h2 : B.label s₂ with
        | leaf j => simp [kill, hs₂, h2] at hk₂
        | internal u₂ x₂ y₂ =>
            simp only [kill, hs₁, hs₂, Bool.false_eq_true, ↓reduceIte, h1, h2] at hk₁ hk₂
            simp only [relabel, h1, h2] at hrel
            by_cases hd₁ : u₁.1.val < h <;> by_cases hd₂ : u₂.1.val < h <;>
              simp only [hd₁, hd₂, ↓reduceDIte] at hrel
            · injection hrel with hu hx hy
              have hu_eq : u₁ = u₂ := by
                rcases u₁ with ⟨⟨d₁, _⟩, p₁⟩
                rcases u₂ with ⟨⟨d₂, _⟩, p₂⟩
                dsimp only at hd₁ hd₂ hu
                injection hu with hd_eq hp_eq
                have hd_val : d₁ = d₂ := congrArg Fin.val hd_eq
                subst hd_val
                cases eq_of_heq hp_eq
                rfl
              subst hu_eq hx hy
              rfl
            · cases hrel
            · cases hrel
            · have hu₁ : u₁.1.val = h := by have := u₁.1.isLt; omega
              have hu₂ : u₂.1.val = h := by have := u₂.1.isLt; omega
              have hpj₁ : projSL' u₁ = some (fun t => u₁.2 ⟨t.1, by rw [hu₁]; exact t.isLt⟩) := by
                unfold projSL'; simp [hu₁]
              have hpj₂ : projSL' u₂ = some (fun t => u₂.2 ⟨t.1, by rw [hu₂]; exact t.isLt⟩) := by
                unfold projSL'; simp [hu₂]
              simp only [hpj₁, decide_eq_false_iff_not, ne_eq, not_not] at hk₁
              simp only [hpj₂, decide_eq_false_iff_not, ne_eq, not_not] at hk₂
              injection hrel with hp_eq
              have hu_eq : u₁ = u₂ := by
                rcases u₁ with ⟨⟨d₁, _⟩, p₁⟩
                rcases u₂ with ⟨⟨d₂, _⟩, p₂⟩
                dsimp only at hu₁ hu₂
                subst hu₁ hu₂
                exact congrArg (Sigma.mk _) (funext fun t => congrFun hp_eq t)
              subst hu_eq
              have hxy : (x₁, y₁) = (x₂, y₂) := hk₁.trans hk₂.symm
              injection hxy with hx hy
              subst hx hy
              rfl

/-! ## Section 4: `Theorem 9` General BP Lower Bound & Scope Witnesses -/

/-- Final non-sink state and outgoing edge value along `runToSinkFrom B I s`,
starting from a non-sink state `s`. -/
def lastStepOfNotSink {h k : Nat} (B : TEPDBP h k) (I : FTInstance h k)
    (s : Fin B.numStates) (hs : B.isSink s = false) :
    Fin B.numStates × Fin k :=
  let v := queryVal I (B.label s)
  let nxt := B.next s v
  if hnxt : B.isSink nxt = true then (s, v)
  else
    have _hr : B.rank nxt < B.rank s := B.rank_lt s hs v
    lastStepOfNotSink B I nxt (Bool.eq_false_iff.mpr hnxt)
termination_by B.rank s

/-- Unfold `lastStepOfNotSink` when the next state is a sink. -/
theorem lastStepOfNotSink_of_sink_next {h k : Nat} (B : TEPDBP h k) (I : FTInstance h k)
    (s : Fin B.numStates) (hs : B.isSink s = false)
    (hnxt : B.isSink (B.next s (queryVal I (B.label s))) = true) :
    lastStepOfNotSink B I s hs = (s, queryVal I (B.label s)) := by
  conv_lhs => unfold lastStepOfNotSink
  simp [hnxt]

/-- Unfold `lastStepOfNotSink` when the next state is non-sink. -/
theorem lastStepOfNotSink_of_not_sink_next {h k : Nat} (B : TEPDBP h k) (I : FTInstance h k)
    (s : Fin B.numStates) (hs : B.isSink s = false)
    (hnxt : B.isSink (B.next s (queryVal I (B.label s))) = false) :
    lastStepOfNotSink B I s hs =
      lastStepOfNotSink B I (B.next s (queryVal I (B.label s))) hnxt := by
  conv_lhs => unfold lastStepOfNotSink
  simp [hnxt]

/-- Specification of `lastStepOfNotSink`: the returned pair `(q, v)` consists of a
non-sink state `q` and edge `v = queryVal I (B.label q)` stepping directly into the
sink `runToSinkFrom B I s`. -/
theorem lastStepOfNotSink_spec {h k : Nat} (B : TEPDBP h k) (I : FTInstance h k)
    (s : Fin B.numStates) (hs : B.isSink s = false) :
    let q := (lastStepOfNotSink B I s hs).1
    let v := (lastStepOfNotSink B I s hs).2
    B.isSink q = false ∧
    v = queryVal I (B.label q) ∧
    B.isSink (B.next q v) = true ∧
    runToSinkFrom B I s = B.next q v := by
  dsimp only
  by_cases hnxt : B.isSink (B.next s (queryVal I (B.label s))) = true
  · rw [lastStepOfNotSink_of_sink_next B I s hs hnxt]
    refine ⟨hs, rfl, hnxt, ?_⟩
    rw [runToSinkFrom_of_not_sink B I hs, runToSinkFrom_of_sink B I hnxt]
  · have hnsf : B.isSink (B.next s (queryVal I (B.label s))) = false := Bool.eq_false_iff.mpr hnxt
    have _hr : B.rank (B.next s (queryVal I (B.label s))) < B.rank s := B.rank_lt s hs _
    have ih := lastStepOfNotSink_spec B I (B.next s (queryVal I (B.label s))) hnsf
    dsimp only at ih
    rw [lastStepOfNotSink_of_not_sink_next B I s hs hnsf]
    refine ⟨ih.1, ih.2.1, ih.2.2.1, ?_⟩
    rw [runToSinkFrom_of_not_sink B I hs, ih.2.2.2]
termination_by B.rank s

/-- **`FT_2(k)` General BP Leaf-State Lower Bound (`k ≥ 2`):**
Any deterministic (non-read-once) branching program `B : TEPDBP 1 k` solving `FT_2(k)`
requires at least `k + 1` leaf-reading states (`Theorem 9` base case). -/
theorem ft2_general_bp_lb {k : Nat} (hk : 2 ≤ k) (B : TEPDBP 1 k) (hsol : B.SolvesAll) :
    k + 1 ≤ B.leafStateCount := by
  have hk1 : 1 ≤ k := by omega
  let I₀ : Fin k → Fin k → FTInstance 1 k := fun a b =>
    { gate := fun _ => (addMatrix hk1).mat
      leaf := fun j => if j ⟨0, Nat.zero_lt_one⟩ = false then a else b }
  have heval_I₀ : ∀ a b : Fin k, evalFT (I₀ a b) = addFin a b := by
    intro a b
    dsimp only [evalFT]
    rw [evalAux, evalAux, evalAux]
    simp only [I₀, addMatrix]
    have hf : (fun t : Fin 1 => (Fin.snoc (α := fun _ => Bool) Fin.elim0 false)
        ⟨t.1, Nat.lt_of_lt_of_le t.isLt (by omega)⟩) ⟨0, Nat.zero_lt_one⟩ = false := by
      simp [Fin.snoc]
    have ht : (fun t : Fin 1 => (Fin.snoc (α := fun _ => Bool) Fin.elim0 true)
        ⟨t.1, Nat.lt_of_lt_of_le t.isLt (by omega)⟩) ⟨0, Nat.zero_lt_one⟩ = true := by
      simp [Fin.snoc]
    simp only [hf, ht, Bool.true_eq_false, ↓reduceIte]
  let kill : Fin B.numStates → Bool := fun s =>
    !B.isSink s && match B.label s with | .internal .. => true | .leaf _ => false
  let choice : Fin B.numStates → Fin k := fun s =>
    match B.label s with
    | .internal _ x y => (addMatrix hk1).mat x y
    | .leaf _ => ⟨0, hk1⟩
  let B₁ : TEPDBP 1 k := bypassBP B kill choice id
  have hkill_sink : ∀ s, B.isSink s = true → kill s = false := fun s hs => by
    simp [kill, hs]
  have hB₁_leaf_only : ∀ s : Fin B₁.numStates, B₁.isSink s = false →
      ∃ j : LeafNode 1, B₁.label s = .leaf j := by
    intro s hs
    simp only [B₁, bypassBP, Bool.or_eq_false_iff] at hs
    cases hlbl : B.label s with
    | leaf j =>
        exact ⟨j, by simp [B₁, bypassBP, hlbl]⟩
    | internal u x y =>
        simp [kill, hs.1, hlbl] at hs
  have hB₁_leaf_eq : B₁.leafStateCount = B.leafStateCount := by
    have hpred : ∀ s : Fin B.numStates, B₁.isLeafState s = B.isLeafState s := fun s => by
      cases hs : B.isSink s <;> cases hlbl : B.label s <;>
        simp [B₁, bypassBP, TEPDBP.isLeafState, kill, hs, hlbl]
    refine Nat.le_antisymm ?_ ?_
    · refine Finset.card_le_card_of_injOn id (fun s hs => ?_) (fun _ _ _ _ h => h)
      have hs' := (Finset.mem_filter.mp (Finset.mem_coe.mp hs)).2
      exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        dsimp only [id_eq]
        rw [← hpred s]
        exact hs'⟩)
    · refine Finset.card_le_card_of_injOn id (fun s hs => ?_) (fun _ _ _ _ h => h)
      have hs' := (Finset.mem_filter.mp (Finset.mem_coe.mp hs)).2
      exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        dsimp only [id_eq]
        rw [hpred s]
        exact hs'⟩)
  have hB₁_eval : ∀ a b : Fin k, B₁.eval (I₀ a b) = addFin a b := by
    intro a b
    have hkill_val : ∀ s, B.isSink s = false → kill s = true →
        queryVal (I₀ a b) (B.label s) = choice s := by
      intro s hns hks
      cases hlbl : B.label s with
      | leaf _ => simp [kill, hns, hlbl] at hks
      | internal _ x y => simp [queryVal, I₀, choice, hlbl]
    have hsurv_val : ∀ s, B.isSink s = false → kill s = false →
        queryVal (I₀ a b) (id (B.label s)) = queryVal (I₀ a b) (B.label s) :=
      fun _ _ _ => rfl
    have hrun := bypassBP_runToSink B kill hkill_sink choice id (I₀ a b) (I₀ a b)
      hkill_val hsurv_val B.start
    change B₁.sinkOut (runToSinkFrom B₁ (I₀ a b) B₁.start) = addFin a b
    simp only [B₁, bypassBP] at hrun ⊢
    rw [hrun]
    exact (hsol (I₀ a b)).trans (heval_I₀ a b)
  have h01_ne : addFin (⟨0, hk1⟩ : Fin k) ⟨0, hk1⟩ ≠ addFin ⟨1, hk⟩ ⟨0, hk1⟩ := by
    intro heq
    rw [addFin_zero hk1, addFin_zero hk1] at heq
    simp only [Fin.ext_iff] at heq
    omega
  have h10_ne : addFin (⟨0, hk1⟩ : Fin k) ⟨0, hk1⟩ ≠ addFin ⟨0, hk1⟩ ⟨1, hk⟩ := by
    rw [addFin_comm (⟨0, hk1⟩ : Fin k) ⟨1, hk⟩]
    exact h01_ne
  have hstart_ns : B₁.isSink B₁.start = false := by
    by_contra hsink
    have hst : B₁.isSink B₁.start = true := Bool.eq_true_of_not_eq_false hsink
    have e0 := hB₁_eval ⟨0, hk1⟩ ⟨0, hk1⟩
    have e1 := hB₁_eval ⟨1, hk⟩ ⟨0, hk1⟩
    simp only [TEPDBP.eval, runToSinkFrom_of_sink B₁ _ hst] at e0 e1
    exact h01_ne (e0.symm.trans e1)
  let φ : Fin k × Fin k → Fin B₁.numStates × Fin k := fun p =>
    lastStepOfNotSink B₁ (I₀ p.1 p.2) B₁.start hstart_ns
  have hφ_inj : Function.Injective φ := by
    rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ hφ
    have hsp₁ := lastStepOfNotSink_spec B₁ (I₀ a₁ b₁) B₁.start hstart_ns
    have hsp₂ := lastStepOfNotSink_spec B₁ (I₀ a₂ b₂) B₁.start hstart_ns
    dsimp only [φ] at hφ
    have hq_ns : B₁.isSink (φ (a₁, b₁)).1 = false := hsp₁.1
    obtain ⟨j, hj⟩ := hB₁_leaf_only (φ (a₁, b₁)).1 hq_ns
    have hev_eq : addFin a₁ b₁ = addFin a₂ b₂ := by
      have he1 : B₁.eval (I₀ a₁ b₁) = addFin a₁ b₁ := hB₁_eval a₁ b₁
      have he2 : B₁.eval (I₀ a₂ b₂) = addFin a₂ b₂ := hB₁_eval a₂ b₂
      simp only [TEPDBP.eval] at he1 he2
      rw [hsp₁.2.2.2] at he1
      rw [hsp₂.2.2.2, ← hφ] at he2
      exact he1.symm.trans he2
    have hv_eq : queryVal (I₀ a₁ b₁) (.leaf j) = queryVal (I₀ a₂ b₂) (.leaf j) := by
      have hv1 := hsp₁.2.1
      have hv2 := hsp₂.2.1
      rw [← hφ] at hv2
      rw [← hj, ← hv1, hv2]
    cases hj0 : j ⟨0, Nat.zero_lt_one⟩
    · have ha : a₁ = a₂ := by
        simp only [queryVal, I₀, hj0, ↓reduceIte] at hv_eq
        exact hv_eq
      subst ha
      exact congrArg (a₁, ·) (addFin_left_cancel a₁ b₁ b₂ hev_eq)
    · have hb : b₁ = b₂ := by
        simp only [queryVal, I₀, hj0, Bool.true_eq_false, ↓reduceIte] at hv_eq
        exact hv_eq
      subst hb
      have ha : a₁ = a₂ := by
        rw [addFin_comm a₁ b₁, addFin_comm a₂ b₁] at hev_eq
        exact addFin_left_cancel b₁ a₁ a₂ hev_eq
      exact congrArg (·, b₁) ha
  have hnon_sink_edge : ∃ v₀ : Fin k, B₁.isSink (B₁.next B₁.start v₀) = false := by
    refine ⟨⟨0, hk1⟩, ?_⟩
    by_contra hnk
    have hst : B₁.isSink (B₁.next B₁.start ⟨0, hk1⟩) = true := Bool.eq_true_of_not_eq_false hnk
    obtain ⟨j₀, hj₀⟩ := hB₁_leaf_only B₁.start hstart_ns
    cases hjdir : j₀ ⟨0, Nat.zero_lt_one⟩
    · have hrun : ∀ b : Fin k, runToSinkFrom B₁ (I₀ ⟨0, hk1⟩ b) B₁.start =
          B₁.next B₁.start ⟨0, hk1⟩ := fun b => by
        rw [runToSinkFrom_of_not_sink B₁ _ hstart_ns]
        have hq0 : queryVal (I₀ ⟨0, hk1⟩ b) (B₁.label B₁.start) = ⟨0, hk1⟩ := by
          rw [hj₀]
          dsimp only [queryVal, I₀]
          rw [hjdir]
          rfl
        rw [hq0, runToSinkFrom_of_sink B₁ _ hst]
      have e0 := hB₁_eval ⟨0, hk1⟩ ⟨0, hk1⟩
      have e1 := hB₁_eval ⟨0, hk1⟩ ⟨1, hk⟩
      simp only [TEPDBP.eval, hrun] at e0 e1
      exact h10_ne (e0.symm.trans e1)
    · have hrun : ∀ a : Fin k, runToSinkFrom B₁ (I₀ a ⟨0, hk1⟩) B₁.start =
          B₁.next B₁.start ⟨0, hk1⟩ := fun a => by
        rw [runToSinkFrom_of_not_sink B₁ _ hstart_ns]
        have hq0 : queryVal (I₀ a ⟨0, hk1⟩) (B₁.label B₁.start) = ⟨0, hk1⟩ := by
          rw [hj₀]
          dsimp only [queryVal, I₀]
          rw [hjdir]
          rfl
        rw [hq0, runToSinkFrom_of_sink B₁ _ hst]
      have e0 := hB₁_eval ⟨0, hk1⟩ ⟨0, hk1⟩
      have e1 := hB₁_eval ⟨1, hk⟩ ⟨0, hk1⟩
      simp only [TEPDBP.eval, hrun] at e0 e1
      exact h01_ne (e0.symm.trans e1)
  obtain ⟨v₀, hv₀_ns⟩ := hnon_sink_edge
  let S_leaf := Finset.univ.filter fun s : Fin B₁.numStates => B₁.isLeafState s = true
  let S_all := S_leaf ×ˢ (Finset.univ : Finset (Fin k))
  let S_sink := S_all.filter fun e => B₁.isSink (B₁.next e.1 e.2) = true
  have hmem_sink : ∀ p : Fin k × Fin k, φ p ∈ S_sink := by
    intro ⟨a, b⟩
    have hsp := lastStepOfNotSink_spec B₁ (I₀ a b) B₁.start hstart_ns
    obtain ⟨j, hj⟩ := hB₁_leaf_only (φ (a, b)).1 hsp.1
    dsimp only [φ] at hj
    dsimp only [S_sink, S_all, S_leaf, φ]
    rw [Finset.mem_filter, Finset.mem_product, Finset.mem_filter]
    refine ⟨⟨⟨Finset.mem_univ _, ?_⟩, Finset.mem_univ _⟩, hsp.2.2.1⟩
    simp [TEPDBP.isLeafState, hsp.1, hj]
  have hcard_im : k * k ≤ S_sink.card := by
    have him : (Finset.univ : Finset (Fin k × Fin k)).image φ ⊆ S_sink := by
      intro e he
      obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp he
      exact hmem_sink p
    have hinj_on : Set.InjOn φ (Finset.univ : Finset (Fin k × Fin k)) := fun _ _ _ _ h => hφ_inj h
    calc k * k
        = (Finset.univ : Finset (Fin k × Fin k)).card := by simp
      _ = ((Finset.univ : Finset (Fin k × Fin k)).image φ).card :=
          (Finset.card_image_of_injOn hinj_on).symm
      _ ≤ S_sink.card := Finset.card_le_card him
  have hlt_all : S_sink.card < S_all.card := by
    refine Finset.card_lt_card ⟨Finset.filter_subset _ _, ?_⟩
    intro hsub
    have hmem_all : (B₁.start, v₀) ∈ S_all := by
      obtain ⟨j₀, hj₀⟩ := hB₁_leaf_only B₁.start hstart_ns
      dsimp only [S_all, S_leaf]
      rw [Finset.mem_product, Finset.mem_filter]
      refine ⟨⟨Finset.mem_univ _, ?_⟩, Finset.mem_univ _⟩
      simp [TEPDBP.isLeafState, hstart_ns, hj₀]
    have hmem_s := hsub hmem_all
    simp only [S_sink, Finset.mem_filter] at hmem_s
    rw [hv₀_ns] at hmem_s
    cases hmem_s.2
  have hall_card : S_all.card = B.leafStateCount * k := by
    have hSL : S_leaf.card = B₁.leafStateCount := rfl
    calc S_all.card
        = S_leaf.card * (Finset.univ : Finset (Fin k)).card := Finset.card_product _ _
      _ = B₁.leafStateCount * k := by rw [hSL, Finset.card_fin]
      _ = B.leafStateCount * k := by rw [hB₁_leaf_eq]
  have hmul_lt : k * k < B.leafStateCount * k := lt_of_le_of_lt hcard_im (hall_card ▸ hlt_all)
  exact Nat.lt_of_mul_lt_mul_right hmul_lt

/-- **`Theorem 9` (General Unrestricted BP Lower Bound for `FT_3(k)`, `[P2-IN14-K1]`):**
For every `2 ≤ k` and EVERY general (non-read-once) deterministic branching program
`B : TEPDBP 2 k` solving `FT_3(k)`:
- `B` requires at least `k ^ 2 * (k + 1)` second-leaf-reading states;
- consequently `B` requires at least `k ^ 3 + k ^ 2` (and hence `> k ^ 3`) non-sink states.
Since `IsReadOnceTEPDBP B` is a special case, the bound holds for both general and read-once BPs. -/
theorem in14_theorem9_ft3_general_bp_lb {k : Nat} (hk : 2 ≤ k) (B : TEPDBP 2 k)
    (hsol : B.SolvesAll) :
    k ^ 2 * (k + 1) ≤ B.secondLeafStateCount ∧
    k ^ 3 + k ^ 2 ≤ B.nonSinkCount := by
  obtain ⟨B', hsol', hred, _⟩ :=
    in14_lemma3_secondLeaf_reduction (by omega : 1 ≤ k) ⟨0, by omega⟩ B hsol
  have hft2 : k + 1 ≤ B'.leafStateCount := ft2_general_bp_lb hk B' hsol'
  have hsec : k ^ 2 * (k + 1) ≤ B.secondLeafStateCount :=
    le_trans (Nat.mul_le_mul_left (k ^ 2) hft2) hred
  have hns : k ^ 3 + k ^ 2 ≤ B.nonSinkCount := by
    have hexp : k ^ 3 + k ^ 2 = k ^ 2 * (k + 1) := by ring
    rw [hexp]
    exact le_trans hsec B.secondLeafStateCount_le_nonSink.1
  exact ⟨hsec, hns⟩

/-- **`[P2-IN14-K1]` Tightness Witness (`k = 1`):**
For every `h : Nat`, `FT_{h+1}(1)` evaluates constantly to `0 : Fin 1` and is solved by a
trivial `1`-state sink branching program with `0` non-sink (and `0` leaf/second-leaf) states,
refuting lower bounds `≥ k ^ h` or `≥ k ^ 3 + k ^ 2` at `k = 1`. -/
theorem in14_k1_trivial_bp (h : Nat) :
    ∃ B : TEPDBP h 1,
      B.SolvesAll ∧ B.numStates = 1 ∧ B.nonSinkCount = 0 ∧ B.leafStateCount = 0 := by
  let B : TEPDBP h 1 :=
    { numStates := 1
      start := 0
      isSink _ := true
      label _ := .leaf (fun _ => false)
      sinkOut _ := 0
      next s _ := s
      rank _ := 0
      rank_lt s hs _ := by simp at hs }
  refine ⟨B, ?_, rfl, ?_, ?_⟩
  · intro I
    change (0 : Fin 1) = evalFT I
    exact Subsingleton.elim _ _
  · simp [TEPDBP.nonSinkCount, B]
  · simp [TEPDBP.leafStateCount, TEPDBP.isLeafState, B]

/-- **`[P2-IN14-RO-SCOPE]` Witness (`IsLeafReadOnceTEPDBP` vs `IsReadOnceTEPDBP` under `Lemma 3`):**
There exists a branching program `B : TEPDBP 2 2` satisfying `IsLeafReadOnceTEPDBP B` (every path
reads each leaf at most once) whose internal second-leaf node `(Fin.last 1, fun _ => false)` is
read twice along a path (`¬ IsReadOnceTEPDBP B`), so the `Lemma 3` second-leaf collapse map
`relabel` turns a legal leaf-read-once path into a non-leaf-read-once path repeating the
collapsed node `fun _ => false`. -/
theorem leafReadOnce_not_preserved_by_lemma3 :
    ∃ B : TEPDBP 2 2,
      IsLeafReadOnceTEPDBP B ∧
      ¬ IsReadOnceTEPDBP B ∧
      let relabel : NodeLabel 2 2 → NodeLabel 1 2 := fun
        | .internal u x y =>
            if hd : u.1.val < 1 then .internal ⟨⟨u.1.val, hd⟩, u.2⟩ x y
            else .leaf (fun t => u.2 ⟨t.1, by have := u.1.isLt; omega⟩)
        | .leaf j => .leaf (Fin.init j)
      ∃ vs : List (Fin 2),
        ¬ (((B.traceStatesFrom B.start vs).map (relabel ∘ B.label)).filterMap leafLabelOpt).Nodup := by
  let uSL : InternalNode 2 := ⟨Fin.last 1, fun _ => false⟩
  let B : TEPDBP 2 2 :=
    { numStates := 3
      start := 0
      isSink s := s == 2
      label _ := .internal uSL 0 0
      sinkOut _ := 0
      next s _ := if _ : s.val < 2 then ⟨s.val + 1, by omega⟩ else 2
      rank s := 2 - s.val
      rank_lt s hs _ := by
        fin_cases s <;> simp at hs ⊢ }
  refine ⟨B, ?_, ?_, ?_⟩
  · intro vs
    have hnil : (B.traceStatesFrom B.start vs).filterMap (fun s => leafLabelOpt (B.label s)) = [] := by
      rw [filterMap_map_leafLabelOpt B.label]
      have hall : ∀ l : List (Fin B.numStates),
          (l.map B.label).filterMap leafLabelOpt = [] := fun l => by
        induction l with
        | nil => rfl
        | cons _ _ _ => simp [B, leafLabelOpt]
      exact hall _
    rw [hnil]
    exact List.nodup_nil
  · intro hro
    have hnd := hro [0]
    have htr : B.traceStatesFrom B.start [0] = [0, 1] := by
      simp [B, TEPDBP.traceStatesFrom]
    rw [htr] at hnd
    simp [B] at hnd
  · refine ⟨[0], ?_⟩
    have htr : B.traceStatesFrom B.start [0] = [0, 1] := by
      simp [B, TEPDBP.traceStatesFrom]
    rw [htr]
    simp [B, uSL, leafLabelOpt]

/-- Finset pigeonhole helper exported for Module 2 (`0` direct Mathlib imports). -/
theorem exists_not_mem_finset_of_card_lt {α : Type*} [Fintype α] [DecidableEq α]
    (S : Finset α) (hlt : S.card < Fintype.card α) : ∃ x : α, x ∉ S := by
  by_contra hall
  push Not at hall
  have hsub : Finset.univ ⊆ S := fun x _ => hall x
  have hle := Finset.card_le_card hsub
  rw [Finset.card_univ] at hle
  omega

end PNP.IwamaNagao14TEPRoboCore
