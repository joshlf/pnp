/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.Ring.Defs
import PNP.GHJL15TreeGrammarCore
import PNP.GHJL15BUShrinkAndMonadicCore

/-!
# Monadic TSLP Reduction and Sublinear Noncommutative Arithmetic Circuits (`GHJL 2015`, Section 7)

This module formalizes Section 7 of Ganardi, Hucke, Jeż, Lohrey, and Noeth (*FSTTCS 2014* /
*JCSS* 2017, `arXiv:1407.4286v3`) over arbitrary (not necessarily commutative) semirings
`[Semiring S]`, strictly in the `0`-BB combinatorial setting:

1. **Monadic TSLP Reduction (`Lemma 21`, full inlined `[38]` construction):**
   - Binary expression and one-hole context algebra (`BinSym`, `BinExpr`, `BinCtx`) and exact
     eight-form monadic TSLPs (`MonadicRule`, `MonadicTSLP`).
   - Explicit five-shape skeleton decomposition (`s0`, `s1`, `s2`, `s3L`, `s3R`) across all `16`
     `(rank B, rank C, slot)` composition triples (`23` concrete skeleton branches including both
     `L`/`R` rank-3 shapes), repairing the printed `A_3(x_1)` typo to `A_3(x_2)` in the
     left-leaning rank-3 skeleton `A_0(f_1(A_1(f_2(A_2(x_1), A_3(x_2))), A_4(x_3)))`.
   - Linear blowup (`≤ 4 * |G|` rules, `≤ 4 * depth(G)` depth) composed with `Corollary 14`.
2. **Bilinear Circuit Compilation (`Lemma 22`):**
   - Compiles any well-formed `MonadicTSLP (ArithLeaf m) ArithOp` into a universal arithmetic
     circuit `NCArithCircuit m` (independent of the target semiring `S` and variable assignment)
     using the affine-bilinear invariant `p_A(x) = A_0 + A_1 * x * A_2` (`≤ 5` gates and `≤ 3`
     depth per monadic rule; `5`-gate composition `B_0 + (B_1 * C_0) * B_2`, `B_1 * C_1`,
     `C_2 * B_2` requiring only associativity and distributivity, never commutativity).
3. **Sublinear Noncommutative Formula Balancing (`Theorem 23`):**
   - For any noncommutative arithmetic formula `F` of size `n` in `m` variables, constructs a
     universal `NCArithCircuit m` of logarithmic depth `≤ 144 * (Nat.log 2 n + 1) + 12` and
     sublinear size `O(n * log m / log n)` (with explicit `n ≥ 2, m ≥ 2` division bound and
     strict asymptotic sublinearity beating linear `O(n)` circuit size).
4. **Concrete `Mat2Int` Witnesses & Noncommutative Negative Control:**
   - Computable `Semiring Mat2Int` instance with kernel-checked `decide` witnesses verifying
     `s3L` (`A_3(x_2)`), `s3R`, exact compiled circuit evaluation on noncommuting `2 × 2`
     integer matrices, and a factor-swap negative control proving genuine noncommutativity.
-/

set_option autoImplicit false

namespace PNP.GHJL15NoncommCircuitTheorem

open PNP.GHJL15TreeGrammarCore
open PNP.GHJL15BUShrinkAndMonadicCore

/-! ## Section 1: Binary Expressions, Monadic TSLPs, and `Lemma 21` -/

/-- Ranked binary alphabet separating `0`-ary leaf symbols from `2`-ary binary operators. -/
inductive BinSym (Leaf Op : Type) where
  | leaf (a : Leaf)
  | op (f : Op)
  deriving DecidableEq, Repr

/-- Ranked arity for `BinSym Leaf Op`: leaves have arity `0`, binary operators have arity `2`. -/
def binArity {Leaf Op : Type} : BinSym Leaf Op → Nat
  | .leaf _ => 0
  | .op _ => 2

/-- Closed binary expression tree over `Leaf` and `Op`. -/
inductive BinExpr (Leaf Op : Type) where
  | leaf (a : Leaf)
  | bin (f : Op) (l r : BinExpr Leaf Op)
  deriving DecidableEq, Repr

/-- Number of nodes `|e|` in a `BinExpr`. -/
def BinExpr.size {Leaf Op : Type} : BinExpr Leaf Op → Nat
  | .leaf _ => 1
  | .bin _ l r => 1 + l.size + r.size

/-- Every `BinExpr` has size `≥ 1`. -/
theorem BinExpr.size_pos {Leaf Op : Type} : ∀ e : BinExpr Leaf Op, 1 ≤ e.size
  | .leaf _ => Nat.le_refl 1
  | .bin _ l r => by simp [BinExpr.size]; omega

/-- One-hole linear binary tree context (`rank = 1` pattern with a unique hole `x`). -/
inductive BinCtx (Leaf Op : Type) where
  | hole
  | binL (f : Op) (l : BinCtx Leaf Op) (r : BinExpr Leaf Op)
  | binR (f : Op) (l : BinExpr Leaf Op) (r : BinCtx Leaf Op)
  deriving DecidableEq, Repr

/-- Plug a closed expression `e` into the unique hole of `c`. -/
def BinCtx.fill {Leaf Op : Type} : BinCtx Leaf Op → BinExpr Leaf Op → BinExpr Leaf Op
  | .hole, e => e
  | .binL f l r, e => .bin f (l.fill e) r
  | .binR f l r, e => .bin f l (r.fill e)

/-- Compose two one-hole contexts (`(c₁.comp c₂).fill e = c₁.fill (c₂.fill e)`). -/
def BinCtx.comp {Leaf Op : Type} : BinCtx Leaf Op → BinCtx Leaf Op → BinCtx Leaf Op
  | .hole, c₂ => c₂
  | .binL f l r, c₂ => .binL f (l.comp c₂) r
  | .binR f l r, c₂ => .binR f l (r.comp c₂)

/-- `BinCtx.fill` respects `BinCtx.comp`. -/
theorem BinCtx.fill_comp {Leaf Op : Type} (c₁ c₂ : BinCtx Leaf Op) (e : BinExpr Leaf Op) :
    (c₁.comp c₂).fill e = c₁.fill (c₂.fill e) := by
  induction c₁ with
  | hole => rfl
  | binL f l r ih => simp [BinCtx.comp, BinCtx.fill, ih]
  | binR f l r ih => simp [BinCtx.comp, BinCtx.fill, ih]

/-- `BinCtx.comp` is associative. -/
theorem BinCtx.comp_assoc {Leaf Op : Type} (c₁ c₂ c₃ : BinCtx Leaf Op) :
    (c₁.comp c₂).comp c₃ = c₁.comp (c₂.comp c₃) := by
  induction c₁ with
  | hole => rfl
  | binL f l r ih => simp [BinCtx.comp, ih]
  | binR f l r ih => simp [BinCtx.comp, ih]

/-- Embed a `BinExpr Leaf Op` into parameter-free `RTree (BinSym Leaf Op)`. -/
def BinExpr.toRTree {Leaf Op : Type} : BinExpr Leaf Op → RTree (BinSym Leaf Op)
  | .leaf a => .node (.leaf a) []
  | .bin f l r => .node (.op f) [l.toRTree, r.toRTree]

/-- Embed a `BinCtx Leaf Op` into a rank-`1` `RTree (BinSym Leaf Op)` with `.hole ↦ .param 0`. -/
def BinCtx.toRTree {Leaf Op : Type} : BinCtx Leaf Op → RTree (BinSym Leaf Op)
  | .hole => .param 0
  | .binL f l r => .node (.op f) [l.toRTree, r.toRTree]
  | .binR f l r => .node (.op f) [l.toRTree, r.toRTree]

/-- `BinExpr.toRTree` is injective. -/
theorem BinExpr.toRTree_injective {Leaf Op : Type} :
    Function.Injective (@BinExpr.toRTree Leaf Op) := by
  intro e₁
  induction e₁ with
  | leaf a =>
    intro e₂ h; cases e₂ with
    | leaf a' => simp [BinExpr.toRTree] at h; subst h; rfl
    | bin _ _ _ => simp [BinExpr.toRTree] at h
  | bin f l r ihl ihr =>
    intro e₂ h; cases e₂ with
    | leaf _ => simp [BinExpr.toRTree] at h
    | bin f' l' r' =>
      simp [BinExpr.toRTree] at h
      rcases h with ⟨rfl, hl, hr⟩
      rw [ihl hl, ihr hr]

/-- Basic invariants of `BinExpr.toRTree`: parameter-free, exact size, `maxArity ≤ 2`,
and `IsRanked binArity`. -/
theorem BinExpr.toRTree_spec {Leaf Op : Type} :
    ∀ e : BinExpr Leaf Op,
      e.toRTree.paramList = [] ∧
      e.toRTree.size = e.size ∧
      e.toRTree.maxArity ≤ 2 ∧
      e.toRTree.IsRanked binArity
  | .leaf a =>
    ⟨by simp [BinExpr.toRTree, RTree.paramList, RTree.paramList.paramListList],
     by simp [BinExpr.toRTree, RTree.size, RTree.size.sizeList, BinExpr.size],
     by simp [BinExpr.toRTree, RTree.maxArity, RTree.maxArity.maxArityList],
     ⟨rfl, trivial⟩⟩
  | .bin f l r => by
    rcases l.toRTree_spec with ⟨hpl, hszl, hmal, hrl⟩
    rcases r.toRTree_spec with ⟨hpr, hszr, hmar, hrr⟩
    exact ⟨by simp [BinExpr.toRTree, RTree.paramList, RTree.paramList.paramListList, hpl, hpr],
      by simp [BinExpr.toRTree, RTree.size, RTree.size.sizeList, BinExpr.size, hszl, hszr]; omega,
      by simp [BinExpr.toRTree, RTree.maxArity, RTree.maxArity.maxArityList, hmal, hmar],
      ⟨rfl, hrl, hrr, trivial⟩⟩

/-- `BinExpr.toRTree` is invariant under `shiftParams`, `subst`, and `composeAtGo`. -/
theorem BinExpr.toRTree_ops {Leaf Op : Type} (e : BinExpr Leaf Op) :
    (∀ δ, e.toRTree.shiftParams δ = e.toRTree) ∧
    (∀ args, e.toRTree.subst args = e.toRTree) ∧
    (∀ q qRank slot, RTree.composeAt.composeAtGo q qRank slot e.toRTree = e.toRTree) := by
  induction e with
  | leaf a =>
    exact ⟨fun _ => rfl, fun _ => rfl, fun _ _ _ => rfl⟩
  | bin f l r ihl ihr =>
    exact ⟨fun δ => by simp [BinExpr.toRTree, RTree.shiftParams, RTree.shiftParams.shiftParamsList,
        ihl.1 δ, ihr.1 δ],
      fun args => by simp [BinExpr.toRTree, RTree.subst, RTree.subst.substList, ihl.2.1 args,
        ihr.2.1 args],
      fun q qr s => by simp [BinExpr.toRTree, RTree.composeAt.composeAtGo,
        RTree.composeAt.composeAtGoList, ihl.2.2 q qr s, ihr.2.2 q qr s]⟩

/-- Plugging a tree `t` into a `BinCtx` via `subst [t]` commutes with `shiftParams`,
`composeAtGo`, `BinCtx.fill`, and `BinCtx.comp`. -/
theorem BinCtx.toRTree_subst_ops {Leaf Op : Type} (c : BinCtx Leaf Op) :
    (c.toRTree.paramList = [0]) ∧
    (∀ e : BinExpr Leaf Op, c.toRTree.subst [e.toRTree] = (c.fill e).toRTree) ∧
    (∀ (c₂ : BinCtx Leaf Op) (t : RTree (BinSym Leaf Op)),
      c.toRTree.subst [c₂.toRTree.subst [t]] = (c.comp c₂).toRTree.subst [t]) ∧
    (∀ (t : RTree (BinSym Leaf Op)) (δ : Nat),
      (c.toRTree.subst [t]).shiftParams δ = c.toRTree.subst [t.shiftParams δ]) ∧
    (∀ (t q : RTree (BinSym Leaf Op)) (qRank slot : Nat),
      RTree.composeAt.composeAtGo q qRank slot (c.toRTree.subst [t]) =
        c.toRTree.subst [RTree.composeAt.composeAtGo q qRank slot t]) := by
  induction c with
  | hole =>
    exact ⟨rfl, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ _ => rfl⟩
  | binL f l r ih =>
    refine ⟨by simp [BinCtx.toRTree, RTree.paramList, RTree.paramList.paramListList,
        ih.1, r.toRTree_spec.1],
      fun e => by simp [BinCtx.toRTree, BinCtx.fill, BinExpr.toRTree, RTree.subst,
        RTree.subst.substList, ih.2.1 e, r.toRTree_ops.2.1],
      fun c₂ t => by simp [BinCtx.toRTree, BinCtx.comp, RTree.subst, RTree.subst.substList,
        ih.2.2.1 c₂ t, r.toRTree_ops.2.1],
      fun t δ => by simp [BinCtx.toRTree, RTree.subst, RTree.subst.substList, RTree.shiftParams,
        RTree.shiftParams.shiftParamsList, ih.2.2.2.1 t δ, r.toRTree_ops.2.1, r.toRTree_ops.1],
      fun t q qr s => by simp [BinCtx.toRTree, RTree.subst, RTree.subst.substList,
        RTree.composeAt.composeAtGo, RTree.composeAt.composeAtGoList, ih.2.2.2.2 t q qr s,
        r.toRTree_ops.2.1, r.toRTree_ops.2.2]⟩
  | binR f l r ih =>
    refine ⟨by simp [BinCtx.toRTree, RTree.paramList, RTree.paramList.paramListList,
        l.toRTree_spec.1, ih.1],
      fun e => by simp [BinCtx.toRTree, BinCtx.fill, BinExpr.toRTree, RTree.subst,
        RTree.subst.substList, l.toRTree_ops.2.1, ih.2.1 e],
      fun c₂ t => by simp [BinCtx.toRTree, BinCtx.comp, RTree.subst, RTree.subst.substList,
        l.toRTree_ops.2.1, ih.2.2.1 c₂ t],
      fun t δ => by simp [BinCtx.toRTree, RTree.subst, RTree.subst.substList, RTree.shiftParams,
        RTree.shiftParams.shiftParamsList, l.toRTree_ops.2.1, l.toRTree_ops.1, ih.2.2.2.1 t δ],
      fun t q qr s => by simp [BinCtx.toRTree, RTree.subst, RTree.subst.substList,
        RTree.composeAt.composeAtGo, RTree.composeAt.composeAtGoList, l.toRTree_ops.2.1,
        l.toRTree_ops.2.2, ih.2.2.2.2 t q qr s]⟩

/-- Helper: `c.toRTree.subst [.param k] = c.toRTree.shiftParams k`. -/
theorem BinCtx.toRTree_subst_param {Leaf Op : Type} (c : BinCtx Leaf Op) (k : Nat) :
    c.toRTree.subst [.param k] = c.toRTree.shiftParams k := by
  have h1 : c.toRTree.subst [.param 0] = c.toRTree := by
    have := RTree.subst_range_params 1 c.toRTree (by intro j hj; rw [c.toRTree_subst_ops.1] at hj; simp at hj; omega)
    simpa using this
  have h2 := c.toRTree_subst_ops.2.2.2.1 (.param 0) k
  rw [h1] at h2
  simpa [RTree.shiftParams] using h2.symm

/-- Named projection: `BinExpr.toRTree` is invariant under `shiftParams`. -/
theorem BinExpr.toRTree_shiftParams {Leaf Op : Type} (e : BinExpr Leaf Op) (δ : Nat) :
    e.toRTree.shiftParams δ = e.toRTree := e.toRTree_ops.1 δ

/-- Named projection: substituting `e.toRTree` into `c.toRTree` equals `(c.fill e).toRTree`. -/
theorem BinCtx.toRTree_subst_fill {Leaf Op : Type} (c : BinCtx Leaf Op) (e : BinExpr Leaf Op) :
    c.toRTree.subst [e.toRTree] = (c.fill e).toRTree := c.toRTree_subst_ops.2.1 e

/-- Named projection: nested `BinCtx` substitution equals `BinCtx.comp` substitution. -/
theorem BinCtx.toRTree_subst_comp {Leaf Op : Type} (c₁ c₂ : BinCtx Leaf Op)
    (t : RTree (BinSym Leaf Op)) :
    c₁.toRTree.subst [c₂.toRTree.subst [t]] = (c₁.comp c₂).toRTree.subst [t] :=
  c₁.toRTree_subst_ops.2.2.1 c₂ t

/-- Named projection: `shiftParams` distributes into `BinCtx` substitution. -/
theorem BinCtx.toRTree_subst_shift {Leaf Op : Type} (c : BinCtx Leaf Op)
    (t : RTree (BinSym Leaf Op)) (δ : Nat) :
    (c.toRTree.subst [t]).shiftParams δ = c.toRTree.subst [t.shiftParams δ] :=
  c.toRTree_subst_ops.2.2.2.1 t δ

/-- Named projection: `composeAtGo` distributes into `BinCtx` substitution. -/
theorem BinCtx.toRTree_subst_composeAtGo {Leaf Op : Type} (c : BinCtx Leaf Op)
    (t q : RTree (BinSym Leaf Op)) (qRank slot : Nat) :
    RTree.composeAt.composeAtGo q qRank slot (c.toRTree.subst [t]) =
      c.toRTree.subst [RTree.composeAt.composeAtGo q qRank slot t] :=
  c.toRTree_subst_ops.2.2.2.2 t q qRank slot

/-- Exact eight rule forms of a monadic TSLP over `BinSym Leaf Op` (GHJL15 Lemma 21). -/
inductive MonadicRule (Leaf Op : Type) where
  | leaf (a : Leaf)
  | apply0 (b c : Nat)
  | bin0 (f : Op) (b c : Nat)
  | id1
  | copy1 (b : Nat)
  | comp1 (b c : Nat)
  | binL1 (f : Op) (c : Nat)
  | binR1 (f : Op) (b : Nat)
  deriving DecidableEq, Repr

/-- Rank (`0` or `1`) of a `MonadicRule`. -/
def MonadicRule.rank {Leaf Op : Type} : MonadicRule Leaf Op → Nat
  | .leaf _ | .apply0 _ _ | .bin0 _ _ _ => 0
  | .id1 | .copy1 _ | .comp1 _ _ | .binL1 _ _ | .binR1 _ _ => 1

/-- Acyclic rank-typed well-formedness of a `MonadicRule` at index `i` in `rules`. -/
def MonadicRule.WellFormedAt {Leaf Op : Type} (rules : List (MonadicRule Leaf Op)) (i : Nat) :
    MonadicRule Leaf Op → Prop
  | .leaf _ => True
  | .apply0 b c =>
    b < i ∧ c < i ∧
    (∃ rb, rules[b]? = some rb ∧ rb.rank = 1) ∧ (∃ rc, rules[c]? = some rc ∧ rc.rank = 0)
  | .bin0 _ b c =>
    b < i ∧ c < i ∧
    (∃ rb, rules[b]? = some rb ∧ rb.rank = 0) ∧ (∃ rc, rules[c]? = some rc ∧ rc.rank = 0)
  | .id1 => True
  | .copy1 b => b < i ∧ ∃ rb, rules[b]? = some rb ∧ rb.rank = 1
  | .comp1 b c =>
    b < i ∧ c < i ∧
    (∃ rb, rules[b]? = some rb ∧ rb.rank = 1) ∧ (∃ rc, rules[c]? = some rc ∧ rc.rank = 1)
  | .binL1 _ c => c < i ∧ ∃ rc, rules[c]? = some rc ∧ rc.rank = 0
  | .binR1 _ b => b < i ∧ ∃ rb, rules[b]? = some rb ∧ rb.rank = 0

/-- Whole-list well-formedness of a monadic rule table. -/
def MonadicRulesWF {Leaf Op : Type} (rules : List (MonadicRule Leaf Op)) : Prop :=
  ∀ {i : Nat} {r : MonadicRule Leaf Op}, rules[i]? = some r → r.WellFormedAt rules i

/-- Fuel-bounded structural evaluation of a rank-`0` monadic nonterminal (defaulting to `dflt`). -/
def monEval0Fuel {Leaf Op : Type} (dflt : Leaf) (rules : List (MonadicRule Leaf Op)) :
    Nat → Nat → BinExpr Leaf Op
  | 0, _ => .leaf dflt
  | fuel + 1, i =>
    match rules[i]? with
    | some (.leaf a) => .leaf a
    | some (.apply0 b c) => (monEval1Fuel dflt rules fuel b).fill (monEval0Fuel dflt rules fuel c)
    | some (.bin0 f b c) => .bin f (monEval0Fuel dflt rules fuel b) (monEval0Fuel dflt rules fuel c)
    | _ => .leaf dflt
where
  -- Fuel-bounded structural evaluation of a rank-`1` monadic nonterminal.
  monEval1Fuel (dflt : Leaf) (rules : List (MonadicRule Leaf Op)) : Nat → Nat → BinCtx Leaf Op
    | 0, _ => .hole
    | fuel + 1, i =>
      match rules[i]? with
      | some .id1 => .hole
      | some (.copy1 b) => monEval1Fuel dflt rules fuel b
      | some (.comp1 b c) => (monEval1Fuel dflt rules fuel b).comp (monEval1Fuel dflt rules fuel c)
      | some (.binL1 f c) => .binL f .hole (monEval0Fuel dflt rules fuel c)
      | some (.binR1 f b) => .binR f (monEval0Fuel dflt rules fuel b) .hole
      | _ => .hole

/-- Fuel-bounded structural derivation depth of a monadic nonterminal. -/
def monDepthFuel {Leaf Op : Type} (rules : List (MonadicRule Leaf Op)) : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, i =>
    match rules[i]? with
    | some (.leaf _) => 0
    | some .id1 => 0
    | some (.copy1 b) => monDepthFuel rules fuel b + 1
    | some (.binL1 _ c) => monDepthFuel rules fuel c + 1
    | some (.binR1 _ b) => monDepthFuel rules fuel b + 1
    | some (.apply0 b c) => max (monDepthFuel rules fuel b) (monDepthFuel rules fuel c) + 1
    | some (.bin0 _ b c) => max (monDepthFuel rules fuel b) (monDepthFuel rules fuel c) + 1
    | some (.comp1 b c) => max (monDepthFuel rules fuel b) (monDepthFuel rules fuel c) + 1
    | none => 0

/-- Exact rank-`0` evaluation at index `i` (using `fuel = i + 1`). -/
def monEval0 {Leaf Op : Type} (dflt : Leaf) (rules : List (MonadicRule Leaf Op)) (i : Nat) :
    BinExpr Leaf Op :=
  monEval0Fuel dflt rules (i + 1) i

/-- Exact rank-`1` evaluation at index `i` (using `fuel = i + 1`). -/
def monEval1 {Leaf Op : Type} (dflt : Leaf) (rules : List (MonadicRule Leaf Op)) (i : Nat) :
    BinCtx Leaf Op :=
  monEval0Fuel.monEval1Fuel dflt rules (i + 1) i

/-- Exact derivation depth at index `i` (using `fuel = i + 1`). -/
def monDepth {Leaf Op : Type} (rules : List (MonadicRule Leaf Op)) (i : Nat) : Nat :=
  monDepthFuel rules (i + 1) i

/-- Monadic TSLP structure (GHJL15 Lemma 21). -/
structure MonadicTSLP (Leaf Op : Type) where
  -- Topologically ordered table of monadic rules.
  rules : List (MonadicRule Leaf Op)
  -- Index of the rank-`0` start nonterminal.
  start : Nat
  deriving DecidableEq, Repr

/-- Well-formedness of a `MonadicTSLP`: acyclic rank-typed rules and a rank-`0` start symbol. -/
def MonadicTSLP.WellFormed {Leaf Op : Type} (M : MonadicTSLP Leaf Op) : Prop :=
  MonadicRulesWF M.rules ∧ M.start < M.rules.length ∧
    ∃ r, M.rules[M.start]? = some r ∧ r.rank = 0

/-- Evaluate a `MonadicTSLP` to a `BinExpr Leaf Op`. -/
def MonadicTSLP.eval {Leaf Op : Type} (dflt : Leaf) (M : MonadicTSLP Leaf Op) : BinExpr Leaf Op :=
  monEval0 dflt M.rules M.start

/-- Derivation depth of a `MonadicTSLP`. -/
def MonadicTSLP.depth {Leaf Op : Type} (M : MonadicTSLP Leaf Op) : Nat :=
  monDepth M.rules M.start

/-- Fuel-sufficiency and append-stability of `monEval0Fuel`, `monEval1Fuel`, and `monDepthFuel`. -/
theorem monFuel_stable {Leaf Op : Type} (dflt : Leaf) (rules ext : List (MonadicRule Leaf Op))
    (hwf : MonadicRulesWF rules) :
    ∀ i f₁ f₂, i < rules.length → i < f₁ → i < f₂ →
      monEval0Fuel dflt (rules ++ ext) f₁ i = monEval0Fuel dflt rules f₂ i ∧
      monEval0Fuel.monEval1Fuel dflt (rules ++ ext) f₁ i =
        monEval0Fuel.monEval1Fuel dflt rules f₂ i ∧
      monDepthFuel (rules ++ ext) f₁ i = monDepthFuel rules f₂ i := by
  intro i
  induction i using Nat.strong_induction_on with
  | h k ih =>
    intro f₁ f₂ hk hf₁ hf₂
    cases f₁ with
    | zero => omega
    | succ m₁ =>
      cases f₂ with
      | zero => omega
      | succ m₂ =>
        have hget : (rules ++ ext)[k]? = rules[k]? := List.getElem?_append_left hk
        simp only [monEval0Fuel, monEval0Fuel.monEval1Fuel, monDepthFuel, hget]
        cases hr : rules[k]? with
        | none => exact ⟨rfl, rfl, rfl⟩
        | some rule =>
          have hwf_k := hwf hr
          cases rule with
          | leaf _ => exact ⟨rfl, rfl, rfl⟩
          | id1 => exact ⟨rfl, rfl, rfl⟩
          | copy1 b =>
            have hb := hwf_k.1
            rcases ih b hb m₁ m₂ (by omega) (by omega) (by omega) with ⟨_, h2, h3⟩
            dsimp only; exact ⟨rfl, h2, by rw [h3]⟩
          | binL1 _ c =>
            have hc := hwf_k.1
            rcases ih c hc m₁ m₂ (by omega) (by omega) (by omega) with ⟨h1, _, h3⟩
            dsimp only; exact ⟨rfl, by rw [h1], by rw [h3]⟩
          | binR1 _ b =>
            have hb := hwf_k.1
            rcases ih b hb m₁ m₂ (by omega) (by omega) (by omega) with ⟨h1, _, h3⟩
            dsimp only; exact ⟨rfl, by rw [h1], by rw [h3]⟩
          | apply0 b c =>
            rcases hwf_k with ⟨hb, hc, _, _⟩
            rcases ih b hb m₁ m₂ (by omega) (by omega) (by omega) with ⟨_, h2b, h3b⟩
            rcases ih c hc m₁ m₂ (by omega) (by omega) (by omega) with ⟨h1c, _, h3c⟩
            dsimp only; exact ⟨by rw [h2b, h1c], rfl, by rw [h3b, h3c]⟩
          | bin0 _ b c =>
            rcases hwf_k with ⟨hb, hc, _, _⟩
            rcases ih b hb m₁ m₂ (by omega) (by omega) (by omega) with ⟨h1b, _, h3b⟩
            rcases ih c hc m₁ m₂ (by omega) (by omega) (by omega) with ⟨h1c, _, h3c⟩
            dsimp only; exact ⟨by rw [h1b, h1c], rfl, by rw [h3b, h3c]⟩
          | comp1 b c =>
            rcases hwf_k with ⟨hb, hc, _, _⟩
            rcases ih b hb m₁ m₂ (by omega) (by omega) (by omega) with ⟨_, h2b, h3b⟩
            rcases ih c hc m₁ m₂ (by omega) (by omega) (by omega) with ⟨_, h2c, h3c⟩
            dsimp only; exact ⟨rfl, by rw [h2b, h2c], by rw [h3b, h3c]⟩

/-- Specialization of `monFuel_stable`: appending rules preserves `monEval0`, `monEval1`, and
`monDepth` on every existing index `< rules.length`. -/
theorem monEval_append {Leaf Op : Type} (dflt : Leaf) (rules ext : List (MonadicRule Leaf Op))
    (hwf : MonadicRulesWF rules) {i : Nat} (hi : i < rules.length) :
    monEval0 dflt (rules ++ ext) i = monEval0 dflt rules i ∧
    monEval1 dflt (rules ++ ext) i = monEval1 dflt rules i ∧
    monDepth (rules ++ ext) i = monDepth rules i :=
  monFuel_stable dflt rules ext hwf i (i + 1) (i + 1) hi (by omega) (by omega)

/-- Helper: appending one valid rule preserves `MonadicRulesWF`. -/
theorem monadicRulesWF_append_one {Leaf Op : Type} {rules : List (MonadicRule Leaf Op)}
    {rule : MonadicRule Leaf Op} (hwf : MonadicRulesWF rules)
    (hnew : rule.WellFormedAt rules rules.length) :
    MonadicRulesWF (rules ++ [rule]) := by
  have hlift : ∀ {k : Nat} {r₀ : MonadicRule Leaf Op},
      r₀.WellFormedAt rules k → r₀.WellFormedAt (rules ++ [rule]) k := by
    intro k r₀ hr₀
    have hl : ∀ {j : Nat} {rj : MonadicRule Leaf Op},
        rules[j]? = some rj → (rules ++ [rule])[j]? = some rj := by
      intro j rj hj
      have hjlt : j < rules.length := by
        have := List.getElem?_eq_some_iff.mp hj; rcases this with ⟨h, _⟩; exact h
      rw [List.getElem?_append_left hjlt]; exact hj
    cases r₀ with
    | leaf _ => trivial
    | id1 => trivial
    | copy1 b =>
      rcases hr₀ with ⟨hb, rb, hrb, hrk⟩; exact ⟨hb, rb, hl hrb, hrk⟩
    | binL1 _ c =>
      rcases hr₀ with ⟨hc, rc, hrc, hrk⟩; exact ⟨hc, rc, hl hrc, hrk⟩
    | binR1 _ b =>
      rcases hr₀ with ⟨hb, rb, hrb, hrk⟩; exact ⟨hb, rb, hl hrb, hrk⟩
    | apply0 b c =>
      rcases hr₀ with ⟨hb, hc, ⟨rb, hrb, hrkb⟩, ⟨rc, hrc, hrkc⟩⟩
      exact ⟨hb, hc, ⟨rb, hl hrb, hrkb⟩, ⟨rc, hl hrc, hrkc⟩⟩
    | bin0 _ b c =>
      rcases hr₀ with ⟨hb, hc, ⟨rb, hrb, hrkb⟩, ⟨rc, hrc, hrkc⟩⟩
      exact ⟨hb, hc, ⟨rb, hl hrb, hrkb⟩, ⟨rc, hl hrc, hrkc⟩⟩
    | comp1 b c =>
      rcases hr₀ with ⟨hb, hc, ⟨rb, hrb, hrkb⟩, ⟨rc, hrc, hrkc⟩⟩
      exact ⟨hb, hc, ⟨rb, hl hrb, hrkb⟩, ⟨rc, hl hrc, hrkc⟩⟩
  intro i r hr
  by_cases hlt : i < rules.length
  · rw [List.getElem?_append_left hlt] at hr
    exact hlift (hwf hr)
  · rw [List.getElem?_append_right (by omega)] at hr
    have hi0 : i - rules.length = 0 := by
      rcases List.getElem?_eq_some_iff.mp hr with ⟨h, _⟩; simp at h; omega
    have hieq : i = rules.length := by omega
    subst hieq
    simp at hr; subst hr
    exact hlift hnew

/-- Five skeleton shapes for rank-`≤ 3` patterns over a binary alphabet (GHJL15 Lemma 21,
inlining `[38]` Lohrey–Maneth–Schmidt-Schauß and repairing `A_3(x_1) ↦ A_3(x_2)` in `s3L`). -/
inductive Skel (Op : Type) where
  | s0 (a0 : Nat)
  | s1 (a0 : Nat)
  | s2 (f : Op) (a0 a1 a2 : Nat)
  | s3L (f1 f2 : Op) (a0 a1 a2 a3 a4 : Nat)
  | s3R (f1 f2 : Op) (a0 a1 a2 a3 a4 : Nat)
  deriving DecidableEq, Repr

/-- Rank (`0..3`) of a `Skel`. -/
def Skel.rank {Op : Type} : Skel Op → Nat
  | .s0 _ => 0
  | .s1 _ => 1
  | .s2 _ _ _ _ => 2
  | .s3L _ _ _ _ _ _ _ => 3
  | .s3R _ _ _ _ _ _ _ => 3

/-- Helper predicate: index `a` points to a valid rule of rank `rk` and depth `≤ D` in `rules`. -/
def MonIdxOK {Leaf Op : Type} (rules : List (MonadicRule Leaf Op)) (rk D a : Nat) : Prop :=
  a < rules.length ∧ (∃ r, rules[a]? = some r ∧ r.rank = rk) ∧ monDepth rules a ≤ D

/-- Depth-only append stability (requires no default `Leaf` witness). -/
theorem monDepth_append {Leaf Op : Type} (rules ext : List (MonadicRule Leaf Op))
    (hwf : MonadicRulesWF rules) :
    ∀ i f₁ f₂, i < rules.length → i < f₁ → i < f₂ →
      monDepthFuel (rules ++ ext) f₁ i = monDepthFuel rules f₂ i := by
  intro i
  induction i using Nat.strong_induction_on with
  | h k ih =>
    intro f₁ f₂ hk hf₁ hf₂
    cases f₁ with
    | zero => omega
    | succ m₁ =>
      cases f₂ with
      | zero => omega
      | succ m₂ =>
        have hget : (rules ++ ext)[k]? = rules[k]? := List.getElem?_append_left hk
        simp only [monDepthFuel, hget]
        cases hr : rules[k]? with
        | none => rfl
        | some rule =>
          have hwf_k := hwf hr
          cases rule with
          | leaf _ => rfl
          | id1 => rfl
          | copy1 b =>
            have hb := hwf_k.1
            dsimp only; rw [ih b hb m₁ m₂ (by omega) (by omega) (by omega)]
          | binL1 _ c =>
            have hc := hwf_k.1
            dsimp only; rw [ih c hc m₁ m₂ (by omega) (by omega) (by omega)]
          | binR1 _ b =>
            have hb := hwf_k.1
            dsimp only; rw [ih b hb m₁ m₂ (by omega) (by omega) (by omega)]
          | apply0 b c =>
            rcases hwf_k with ⟨hb, hc, _, _⟩
            dsimp only
            rw [ih b hb m₁ m₂ (by omega) (by omega) (by omega),
              ih c hc m₁ m₂ (by omega) (by omega) (by omega)]
          | bin0 _ b c =>
            rcases hwf_k with ⟨hb, hc, _, _⟩
            dsimp only
            rw [ih b hb m₁ m₂ (by omega) (by omega) (by omega),
              ih c hc m₁ m₂ (by omega) (by omega) (by omega)]
          | comp1 b c =>
            rcases hwf_k with ⟨hb, hc, _, _⟩
            dsimp only
            rw [ih b hb m₁ m₂ (by omega) (by omega) (by omega),
              ih c hc m₁ m₂ (by omega) (by omega) (by omega)]

/-- Well-formedness and depth bound `≤ D` of every nonterminal slot in a `Skel`. -/
def Skel.OK {Leaf Op : Type} (rules : List (MonadicRule Leaf Op)) (D : Nat) : Skel Op → Prop
  | .s0 a0 => MonIdxOK rules 0 D a0
  | .s1 a0 => MonIdxOK rules 1 D a0
  | .s2 _ a0 a1 a2 => MonIdxOK rules 1 D a0 ∧ MonIdxOK rules 1 D a1 ∧ MonIdxOK rules 1 D a2
  | .s3L _ _ a0 a1 a2 a3 a4 =>
    MonIdxOK rules 1 D a0 ∧ MonIdxOK rules 1 D a1 ∧ MonIdxOK rules 1 D a2 ∧
    MonIdxOK rules 1 D a3 ∧ MonIdxOK rules 1 D a4
  | .s3R _ _ a0 a1 a2 a3 a4 =>
    MonIdxOK rules 1 D a0 ∧ MonIdxOK rules 1 D a1 ∧ MonIdxOK rules 1 D a2 ∧
    MonIdxOK rules 1 D a3 ∧ MonIdxOK rules 1 D a4

/-- Evaluate a `Skel` in a monadic rule table to its represented `RTree (BinSym Leaf Op)` pattern
(explicitly repairing `A_3(x_2)` via `shiftParams 1` in `s3L`). -/
def Skel.eval {Leaf Op : Type} (dflt : Leaf) (rules : List (MonadicRule Leaf Op)) :
    Skel Op → RTree (BinSym Leaf Op)
  | .s0 a0 => (monEval0 dflt rules a0).toRTree
  | .s1 a0 => (monEval1 dflt rules a0).toRTree
  | .s2 f a0 a1 a2 =>
    (monEval1 dflt rules a0).toRTree.subst
      [.node (.op f) [(monEval1 dflt rules a1).toRTree,
        (monEval1 dflt rules a2).toRTree.shiftParams 1]]
  | .s3L f1 f2 a0 a1 a2 a3 a4 =>
    (monEval1 dflt rules a0).toRTree.subst
      [.node (.op f1)
        [(monEval1 dflt rules a1).toRTree.subst
          [.node (.op f2) [(monEval1 dflt rules a2).toRTree,
            (monEval1 dflt rules a3).toRTree.shiftParams 1]],
         (monEval1 dflt rules a4).toRTree.shiftParams 2]]
  | .s3R f1 f2 a0 a1 a2 a3 a4 =>
    (monEval1 dflt rules a0).toRTree.subst
      [.node (.op f1)
        [(monEval1 dflt rules a1).toRTree,
         (monEval1 dflt rules a2).toRTree.subst
           [.node (.op f2) [(monEval1 dflt rules a3).toRTree.shiftParams 1,
             (monEval1 dflt rules a4).toRTree.shiftParams 2]]]]

/-- `Skel.OK` and `Skel.eval` are invariant under appending rules to `rules`. -/
theorem Skel.ok_eval_append {Leaf Op : Type} (dflt : Leaf)
    {rules ext : List (MonadicRule Leaf Op)} {D₁ D₂ : Nat} {sk : Skel Op}
    (hwf : MonadicRulesWF rules) (hD : D₁ ≤ D₂) (hok : sk.OK rules D₁) :
    sk.OK (rules ++ ext) D₂ ∧ sk.eval dflt (rules ++ ext) = sk.eval dflt rules := by
  have hext : ∀ {rk a}, MonIdxOK rules rk D₁ a → MonIdxOK (rules ++ ext) rk D₂ a := by
    intro rk a ⟨hlt, ⟨r, hr, hrk⟩, hdep⟩
    refine ⟨by simp; omega, ⟨r, by rw [List.getElem?_append_left hlt]; exact hr, hrk⟩, ?_⟩
    have := monDepth_append rules ext hwf a (a + 1) (a + 1) hlt (by omega) (by omega)
    dsimp only [monDepth] at hdep ⊢; omega
  cases sk with
  | s0 a0 =>
    exact ⟨hext hok, by simp [Skel.eval, (monEval_append dflt rules ext hwf hok.1).1]⟩
  | s1 a0 =>
    exact ⟨hext hok, by simp [Skel.eval, (monEval_append dflt rules ext hwf hok.1).2.1]⟩
  | s2 f a0 a1 a2 =>
    rcases hok with ⟨h0, h1, h2⟩
    exact ⟨⟨hext h0, hext h1, hext h2⟩, by
      simp [Skel.eval, (monEval_append dflt rules ext hwf h0.1).2.1,
        (monEval_append dflt rules ext hwf h1.1).2.1,
        (monEval_append dflt rules ext hwf h2.1).2.1]⟩
  | s3L f1 f2 a0 a1 a2 a3 a4 =>
    rcases hok with ⟨h0, h1, h2, h3, h4⟩
    exact ⟨⟨hext h0, hext h1, hext h2, hext h3, hext h4⟩, by
      simp [Skel.eval, (monEval_append dflt rules ext hwf h0.1).2.1,
        (monEval_append dflt rules ext hwf h1.1).2.1,
        (monEval_append dflt rules ext hwf h2.1).2.1,
        (monEval_append dflt rules ext hwf h3.1).2.1,
        (monEval_append dflt rules ext hwf h4.1).2.1]⟩
  | s3R f1 f2 a0 a1 a2 a3 a4 =>
    rcases hok with ⟨h0, h1, h2, h3, h4⟩
    exact ⟨⟨hext h0, hext h1, hext h2, hext h3, hext h4⟩, by
      simp [Skel.eval, (monEval_append dflt rules ext hwf h0.1).2.1,
        (monEval_append dflt rules ext hwf h1.1).2.1,
        (monEval_append dflt rules ext hwf h2.1).2.1,
        (monEval_append dflt rules ext hwf h3.1).2.1,
        (monEval_append dflt rules ext hwf h4.1).2.1]⟩

/-- Helper: `(Skel.eval dflt rules sk).rank = sk.rank`. -/
theorem Skel.eval_rank {Leaf Op : Type} (dflt : Leaf) (rules : List (MonadicRule Leaf Op))
    (sk : Skel Op) : (sk.eval dflt rules).rank = sk.rank := by
  have hsubst_pl : ∀ (c : BinCtx Leaf Op) (t : RTree (BinSym Leaf Op)),
      (c.toRTree.subst [t]).paramList = t.paramList := by
    intro c t
    induction c with
    | hole => rfl
    | binL f l r ih =>
      simp [BinCtx.toRTree, RTree.subst, RTree.subst.substList, RTree.paramList,
        RTree.paramList.paramListList, ih, r.toRTree_ops.2.1, r.toRTree_spec.1]
    | binR f l r ih =>
      simp [BinCtx.toRTree, RTree.subst, RTree.subst.substList, RTree.paramList,
        RTree.paramList.paramListList, l.toRTree_ops.2.1, l.toRTree_spec.1, ih]
  have hshift_pl : ∀ (c : BinCtx Leaf Op) (δ : Nat),
      (c.toRTree.shiftParams δ).paramList = [δ] := by
    intro c δ
    rw [← c.toRTree_subst_param δ, hsubst_pl]; rfl
  cases sk with
  | s0 a0 => simp [Skel.eval, Skel.rank, RTree.rank, BinExpr.toRTree_spec]
  | s1 a0 => simp [Skel.eval, Skel.rank, RTree.rank, BinCtx.toRTree_subst_ops]
  | s2 f a0 a1 a2 =>
    simp [Skel.eval, Skel.rank, RTree.rank, hsubst_pl, RTree.paramList,
      RTree.paramList.paramListList, BinCtx.toRTree_subst_ops, hshift_pl]
  | s3L f1 f2 a0 a1 a2 a3 a4 =>
    simp [Skel.eval, Skel.rank, RTree.rank, hsubst_pl, RTree.paramList,
      RTree.paramList.paramListList, BinCtx.toRTree_subst_ops, hshift_pl]
  | s3R f1 f2 a0 a1 a2 a3 a4 =>
    simp [Skel.eval, Skel.rank, RTree.rank, hsubst_pl, RTree.paramList,
      RTree.paramList.paramListList, BinCtx.toRTree_subst_ops, hshift_pl]

/-- Emit a single monadic rule at the end of `acc`. -/
def emitMon1 {Leaf Op : Type} (acc : List (MonadicRule Leaf Op)) (r : MonadicRule Leaf Op) :
    List (MonadicRule Leaf Op) × Nat :=
  (acc ++ [r], acc.length)

/-- Emit `4` monadic rules forming the rank-`1` context `B_0(f(B_1(C_0), B_2(x)))`. -/
def emitPlugLeft {Leaf Op : Type} (acc : List (MonadicRule Leaf Op))
    (b0 : Nat) (f : Op) (b1 b2 c0 : Nat) : List (MonadicRule Leaf Op) × Nat :=
  let h1 := acc.length
  let h2 := acc.length + 1
  let h3 := acc.length + 2
  let res := acc.length + 3
  (acc ++ [.apply0 b1 c0, .binR1 f h1, .comp1 h2 b2, .comp1 b0 h3], res)

/-- Emit `4` monadic rules forming the rank-`1` context `B_0(f(B_1(x), B_2(C_0)))`. -/
def emitPlugRight {Leaf Op : Type} (acc : List (MonadicRule Leaf Op))
    (b0 : Nat) (f : Op) (b1 b2 c0 : Nat) : List (MonadicRule Leaf Op) × Nat :=
  let h1 := acc.length
  let h2 := acc.length + 1
  let h3 := acc.length + 2
  let res := acc.length + 3
  (acc ++ [.apply0 b2 c0, .binL1 f h1, .comp1 h2 b1, .comp1 b0 h3], res)

/-- Specification of `emitMon1` for `.apply0 b c`. -/
theorem emitMon1_apply0_spec {Leaf Op : Type} (dflt : Leaf)
    {acc : List (MonadicRule Leaf Op)} {D b c : Nat}
    (hwf : MonadicRulesWF acc) (hb : MonIdxOK acc 1 D b) (hc : MonIdxOK acc 0 D c) :
    let acc' := acc ++ [.apply0 b c]
    let idx := acc.length
    MonadicRulesWF acc' ∧ MonIdxOK acc' 0 (D + 1) idx ∧
    monEval0 dflt acc' idx = (monEval1 dflt acc b).fill (monEval0 dflt acc c) := by
  dsimp only
  have hwf' : MonadicRulesWF (acc ++ [.apply0 b c]) :=
    monadicRulesWF_append_one hwf (show (MonadicRule.apply0 b c).WellFormedAt acc acc.length from
      ⟨hb.1, hc.1, hb.2.1, hc.2.1⟩)
  have hget : (acc ++ [.apply0 b c])[acc.length]? = some (.apply0 b c) := by simp
  have hsb := monFuel_stable dflt acc [.apply0 b c] hwf b acc.length (b + 1)
    hb.1 hb.1 (by omega)
  have hsc := monFuel_stable dflt acc [.apply0 b c] hwf c acc.length (c + 1)
    hc.1 hc.1 (by omega)
  have hdep : monDepth (acc ++ [.apply0 b c]) acc.length ≤ D + 1 := by
    simp only [monDepth, monDepthFuel, hget]
    rw [hsb.2.2, hsc.2.2]; have := hb.2.2; have := hc.2.2; dsimp only [monDepth] at *; omega
  have hev : monEval0 dflt (acc ++ [.apply0 b c]) acc.length =
      (monEval1 dflt acc b).fill (monEval0 dflt acc c) := by
    simp only [monEval0, monEval0Fuel, hget]
    rw [hsb.2.1, hsc.1]; rfl
  exact ⟨hwf', ⟨by simp, ⟨.apply0 b c, hget, rfl⟩, hdep⟩, hev⟩

/-- Specification of `emitMon1` for `.comp1 b c`. -/
theorem emitMon1_comp1_spec {Leaf Op : Type} (dflt : Leaf)
    {acc : List (MonadicRule Leaf Op)} {D b c : Nat}
    (hwf : MonadicRulesWF acc) (hb : MonIdxOK acc 1 D b) (hc : MonIdxOK acc 1 D c) :
    let acc' := acc ++ [.comp1 b c]
    let idx := acc.length
    MonadicRulesWF acc' ∧ MonIdxOK acc' 1 (D + 1) idx ∧
    monEval1 dflt acc' idx = (monEval1 dflt acc b).comp (monEval1 dflt acc c) := by
  dsimp only
  have hwf' : MonadicRulesWF (acc ++ [.comp1 b c]) :=
    monadicRulesWF_append_one hwf (show (MonadicRule.comp1 b c).WellFormedAt acc acc.length from
      ⟨hb.1, hc.1, hb.2.1, hc.2.1⟩)
  have hget : (acc ++ [.comp1 b c])[acc.length]? = some (.comp1 b c) := by simp
  have hsb := monFuel_stable dflt acc [.comp1 b c] hwf b acc.length (b + 1)
    hb.1 hb.1 (by omega)
  have hsc := monFuel_stable dflt acc [.comp1 b c] hwf c acc.length (c + 1)
    hc.1 hc.1 (by omega)
  have hdep : monDepth (acc ++ [.comp1 b c]) acc.length ≤ D + 1 := by
    simp only [monDepth, monDepthFuel, hget]
    rw [hsb.2.2, hsc.2.2]; have := hb.2.2; have := hc.2.2; dsimp only [monDepth] at *; omega
  have hev : monEval1 dflt (acc ++ [.comp1 b c]) acc.length =
      (monEval1 dflt acc b).comp (monEval1 dflt acc c) := by
    simp only [monEval1, monEval0Fuel.monEval1Fuel, hget]
    rw [hsb.2.1, hsc.2.1]; rfl
  exact ⟨hwf', ⟨by simp, ⟨.comp1 b c, hget, rfl⟩, hdep⟩, hev⟩

/-- Specification of `emitPlugLeft`: preserves WF, adds `4` rules with depth `≤ D + 4`, and
evaluates to `B_0 ∘ (f(B_1(C_0), □) ∘ B_2)`. -/
theorem emitPlugLeft_spec {Leaf Op : Type} (dflt : Leaf)
    {acc : List (MonadicRule Leaf Op)} {D b0 b1 b2 c0 : Nat} (f : Op)
    (hwf : MonadicRulesWF acc)
    (hb0 : MonIdxOK acc 1 D b0) (hb1 : MonIdxOK acc 1 D b1)
    (hb2 : MonIdxOK acc 1 D b2) (hc0 : MonIdxOK acc 0 D c0) :
    let res := emitPlugLeft acc b0 f b1 b2 c0
    (∃ ext, res.1 = acc ++ ext ∧ ext.length = 4) ∧
    MonadicRulesWF res.1 ∧
    MonIdxOK res.1 1 (D + 4) res.2 ∧
    monEval1 dflt res.1 res.2 =
      (monEval1 dflt acc b0).comp
        ((BinCtx.binR f ((monEval1 dflt acc b1).fill (monEval0 dflt acc c0)) .hole).comp
          (monEval1 dflt acc b2)) := by
  set a1 := acc ++ [.apply0 b1 c0]
  set h1 := acc.length
  rcases emitMon1_apply0_spec dflt hwf hb1 hc0 with ⟨hwf1, hok1, hev1⟩
  have hlen1 : a1.length = h1 + 1 := by simp [a1, h1]
  set a2 := a1 ++ [.binR1 f h1]
  set h2 := h1 + 1
  have hwf2 : MonadicRulesWF a2 :=
    monadicRulesWF_append_one hwf1
      (show (MonadicRule.binR1 f h1).WellFormedAt a1 a1.length from ⟨by omega, hok1.2.1⟩)
  have hget2 : a2[h2]? = some (.binR1 f h1) := by simp [a2, h2, hlen1]
  have hs12 := monFuel_stable dflt a1 [.binR1 f h1] hwf1 h1 h2 (h1 + 1) (by omega) (by omega) (by omega)
  have hok2 : MonIdxOK a2 1 (D + 2) h2 := by
    refine ⟨by simp [a2, h2, hlen1], ⟨.binR1 f h1, hget2, rfl⟩, ?_⟩
    simp only [monDepth, monDepthFuel, hget2]
    change monDepthFuel (a1 ++ [.binR1 f h1]) h2 h1 + 1 ≤ D + 2
    rw [hs12.2.2]
    have h1d : monDepthFuel a1 (h1 + 1) h1 ≤ D + 1 := hok1.2.2
    omega
  have hev2 : monEval1 dflt a2 h2 = .binR f ((monEval1 dflt acc b1).fill (monEval0 dflt acc c0)) .hole := by
    simp only [monEval1, monEval0Fuel.monEval1Fuel, hget2]
    change BinCtx.binR f (monEval0Fuel dflt (a1 ++ [.binR1 f h1]) h2 h1) .hole = _
    rw [hs12.1]
    exact congrArg (fun e => BinCtx.binR f e .hole) hev1
  have hext_b2 : MonIdxOK a2 1 (D + 2) b2 := by
    have ha2_eq : a2 = acc ++ [.apply0 b1 c0, .binR1 f h1] := by simp [a2, a1]
    rw [ha2_eq]
    have hd := monDepth_append acc [.apply0 b1 c0, .binR1 f h1] hwf b2 (b2 + 1) (b2 + 1)
      hb2.1 (by omega) (by omega)
    rcases hb2 with ⟨hlt, ⟨r, hr, hrk⟩, hdep⟩
    exact ⟨by simp; omega, ⟨r, by rw [List.getElem?_append_left hlt]; exact hr, hrk⟩,
      by dsimp only [monDepth] at hdep ⊢; rw [hd]; omega⟩
  have hev_b2 : monEval1 dflt a2 b2 = monEval1 dflt acc b2 := by
    have ha2_eq : a2 = acc ++ [.apply0 b1 c0, .binR1 f h1] := by simp [a2, a1]
    rw [ha2_eq]; exact (monEval_append dflt acc _ hwf hb2.1).2.1
  set a3 := a2 ++ [.comp1 h2 b2]
  set h3 := h1 + 2
  have hlen2 : a2.length = h3 := by simp [a2, a1, h1, h3]
  have hcomp3 := emitMon1_comp1_spec dflt hwf2 hok2 hext_b2
  rw [hlen2] at hcomp3
  rcases hcomp3 with ⟨hwf3, hok3, hev3⟩
  have hext_b0 : MonIdxOK a3 1 (D + 3) b0 := by
    have ha3_eq : a3 = acc ++ [.apply0 b1 c0, .binR1 f h1, .comp1 h2 b2] := by simp [a3, a2, a1]
    rw [ha3_eq]
    have hd := monDepth_append acc [.apply0 b1 c0, .binR1 f h1, .comp1 h2 b2] hwf b0 (b0 + 1)
      (b0 + 1) hb0.1 (by omega) (by omega)
    rcases hb0 with ⟨hlt, ⟨r, hr, hrk⟩, hdep⟩
    exact ⟨by simp; omega, ⟨r, by rw [List.getElem?_append_left hlt]; exact hr, hrk⟩,
      by dsimp only [monDepth] at hdep ⊢; rw [hd]; omega⟩
  have hev_b0 : monEval1 dflt a3 b0 = monEval1 dflt acc b0 := by
    have ha3_eq : a3 = acc ++ [.apply0 b1 c0, .binR1 f h1, .comp1 h2 b2] := by simp [a3, a2, a1]
    rw [ha3_eq]; exact (monEval_append dflt acc _ hwf hb0.1).2.1
  set a4 := a3 ++ [.comp1 b0 h3]
  have hlen3 : a3.length = h1 + 3 := by simp [a3, a2, a1, h1]
  have hcomp4 := emitMon1_comp1_spec dflt hwf3 hext_b0 hok3
  rw [hlen3] at hcomp4
  rcases hcomp4 with ⟨hwf4, hok4, hev4⟩
  have ha4_eq : a4 = (emitPlugLeft acc b0 f b1 b2 c0).1 := by
    simp [emitPlugLeft, a4, a3, a2, a1, h1, h2, h3, List.append_assoc]
  have hres2 : (emitPlugLeft acc b0 f b1 b2 c0).2 = h1 + 3 := rfl
  change MonadicRulesWF a4 at hwf4
  change MonIdxOK a4 1 (D + 4) (h1 + 3) at hok4
  change monEval1 dflt a4 (h1 + 3) = _ at hev4
  rw [ha4_eq] at hwf4 hok4 hev4
  refine ⟨⟨[.apply0 b1 c0, .binR1 f h1, .comp1 h2 b2, .comp1 b0 h3], rfl, rfl⟩,
    hwf4, by rw [hres2]; exact hok4, ?_⟩
  rw [hres2, hev4, hev_b0, hev3, hev2, hev_b2]

/-- Specification of `emitPlugRight`: preserves WF, adds `4` rules with depth `≤ D + 4`, and
evaluates to `B_0 ∘ (f(□, B_2(C_0)) ∘ B_1)`. -/
theorem emitPlugRight_spec {Leaf Op : Type} (dflt : Leaf)
    {acc : List (MonadicRule Leaf Op)} {D b0 b1 b2 c0 : Nat} (f : Op)
    (hwf : MonadicRulesWF acc)
    (hb0 : MonIdxOK acc 1 D b0) (hb1 : MonIdxOK acc 1 D b1)
    (hb2 : MonIdxOK acc 1 D b2) (hc0 : MonIdxOK acc 0 D c0) :
    let res := emitPlugRight acc b0 f b1 b2 c0
    (∃ ext, res.1 = acc ++ ext ∧ ext.length = 4) ∧
    MonadicRulesWF res.1 ∧
    MonIdxOK res.1 1 (D + 4) res.2 ∧
    monEval1 dflt res.1 res.2 =
      (monEval1 dflt acc b0).comp
        ((BinCtx.binL f .hole ((monEval1 dflt acc b2).fill (monEval0 dflt acc c0))).comp
          (monEval1 dflt acc b1)) := by
  set a1 := acc ++ [.apply0 b2 c0]
  set h1 := acc.length
  rcases emitMon1_apply0_spec dflt hwf hb2 hc0 with ⟨hwf1, hok1, hev1⟩
  have hlen1 : a1.length = h1 + 1 := by simp [a1, h1]
  set a2 := a1 ++ [.binL1 f h1]
  set h2 := h1 + 1
  have hwf2 : MonadicRulesWF a2 :=
    monadicRulesWF_append_one hwf1
      (show (MonadicRule.binL1 f h1).WellFormedAt a1 a1.length from ⟨by omega, hok1.2.1⟩)
  have hget2 : a2[h2]? = some (.binL1 f h1) := by simp [a2, h2, hlen1]
  have hs12 := monFuel_stable dflt a1 [.binL1 f h1] hwf1 h1 h2 (h1 + 1) (by omega) (by omega) (by omega)
  have hok2 : MonIdxOK a2 1 (D + 2) h2 := by
    refine ⟨by simp [a2, h2, hlen1], ⟨.binL1 f h1, hget2, rfl⟩, ?_⟩
    simp only [monDepth, monDepthFuel, hget2]
    change monDepthFuel (a1 ++ [.binL1 f h1]) h2 h1 + 1 ≤ D + 2
    rw [hs12.2.2]
    have h1d : monDepthFuel a1 (h1 + 1) h1 ≤ D + 1 := hok1.2.2
    omega
  have hev2 : monEval1 dflt a2 h2 = .binL f .hole ((monEval1 dflt acc b2).fill (monEval0 dflt acc c0)) := by
    simp only [monEval1, monEval0Fuel.monEval1Fuel, hget2]
    change BinCtx.binL f .hole (monEval0Fuel dflt (a1 ++ [.binL1 f h1]) h2 h1) = _
    rw [hs12.1]
    exact congrArg (fun e => BinCtx.binL f .hole e) hev1
  have hext_b1 : MonIdxOK a2 1 (D + 2) b1 := by
    have ha2_eq : a2 = acc ++ [.apply0 b2 c0, .binL1 f h1] := by simp [a2, a1]
    rw [ha2_eq]
    have hd := monDepth_append acc [.apply0 b2 c0, .binL1 f h1] hwf b1 (b1 + 1) (b1 + 1)
      hb1.1 (by omega) (by omega)
    rcases hb1 with ⟨hlt, ⟨r, hr, hrk⟩, hdep⟩
    exact ⟨by simp; omega, ⟨r, by rw [List.getElem?_append_left hlt]; exact hr, hrk⟩,
      by dsimp only [monDepth] at hdep ⊢; rw [hd]; omega⟩
  have hev_b1 : monEval1 dflt a2 b1 = monEval1 dflt acc b1 := by
    have ha2_eq : a2 = acc ++ [.apply0 b2 c0, .binL1 f h1] := by simp [a2, a1]
    rw [ha2_eq]; exact (monEval_append dflt acc _ hwf hb1.1).2.1
  set a3 := a2 ++ [.comp1 h2 b1]
  set h3 := h1 + 2
  have hlen2 : a2.length = h3 := by simp [a2, a1, h1, h3]
  have hcomp3 := emitMon1_comp1_spec dflt hwf2 hok2 hext_b1
  rw [hlen2] at hcomp3
  rcases hcomp3 with ⟨hwf3, hok3, hev3⟩
  have hext_b0 : MonIdxOK a3 1 (D + 3) b0 := by
    have ha3_eq : a3 = acc ++ [.apply0 b2 c0, .binL1 f h1, .comp1 h2 b1] := by simp [a3, a2, a1]
    rw [ha3_eq]
    have hd := monDepth_append acc [.apply0 b2 c0, .binL1 f h1, .comp1 h2 b1] hwf b0 (b0 + 1)
      (b0 + 1) hb0.1 (by omega) (by omega)
    rcases hb0 with ⟨hlt, ⟨r, hr, hrk⟩, hdep⟩
    exact ⟨by simp; omega, ⟨r, by rw [List.getElem?_append_left hlt]; exact hr, hrk⟩,
      by dsimp only [monDepth] at hdep ⊢; rw [hd]; omega⟩
  have hev_b0 : monEval1 dflt a3 b0 = monEval1 dflt acc b0 := by
    have ha3_eq : a3 = acc ++ [.apply0 b2 c0, .binL1 f h1, .comp1 h2 b1] := by simp [a3, a2, a1]
    rw [ha3_eq]; exact (monEval_append dflt acc _ hwf hb0.1).2.1
  set a4 := a3 ++ [.comp1 b0 h3]
  have hlen3 : a3.length = h1 + 3 := by simp [a3, a2, a1, h1]
  have hcomp4 := emitMon1_comp1_spec dflt hwf3 hext_b0 hok3
  rw [hlen3] at hcomp4
  rcases hcomp4 with ⟨hwf4, hok4, hev4⟩
  have ha4_eq : a4 = (emitPlugRight acc b0 f b1 b2 c0).1 := by
    simp [emitPlugRight, a4, a3, a2, a1, h1, h2, h3, List.append_assoc]
  have hres2 : (emitPlugRight acc b0 f b1 b2 c0).2 = h1 + 3 := rfl
  change MonadicRulesWF a4 at hwf4
  change MonIdxOK a4 1 (D + 4) (h1 + 3) at hok4
  change monEval1 dflt a4 (h1 + 3) = _ at hev4
  rw [ha4_eq] at hwf4 hok4 hev4
  refine ⟨⟨[.apply0 b2 c0, .binL1 f h1, .comp1 h2 b1, .comp1 b0 h3], rfl, rfl⟩,
    hwf4, by rw [hres2]; exact hok4, ?_⟩
  rw [hres2, hev4, hev_b0, hev3, hev2, hev_b1]

/-- Exhaustive `23`-branch skeleton composition step covering all `16` valid `(rank B, rank C, slot)`
triples with `1 ≤ rank B ≤ 3`, `0 ≤ rank C ≤ 3`, `rank B + rank C - 1 ≤ 3`, and `slot < rank B`. -/
def emitCompStep {Leaf Op : Type} (acc : List (MonadicRule Leaf Op))
    (sB sC : Skel Op) (slot : Nat) : List (MonadicRule Leaf Op) × Skel Op :=
  match sB, sC, slot with
  -- `rank B = 1`, `slot = 0` (`5` subcases)
  | .s1 b0, .s0 c0, 0 =>
    let p := emitMon1 acc (.apply0 b0 c0); (p.1, .s0 p.2)
  | .s1 b0, .s1 c0, 0 =>
    let p := emitMon1 acc (.comp1 b0 c0); (p.1, .s1 p.2)
  | .s1 b0, .s2 f c0 c1 c2, 0 =>
    let p := emitMon1 acc (.comp1 b0 c0); (p.1, .s2 f p.2 c1 c2)
  | .s1 b0, .s3L f1 f2 c0 c1 c2 c3 c4, 0 =>
    let p := emitMon1 acc (.comp1 b0 c0); (p.1, .s3L f1 f2 p.2 c1 c2 c3 c4)
  | .s1 b0, .s3R f1 f2 c0 c1 c2 c3 c4, 0 =>
    let p := emitMon1 acc (.comp1 b0 c0); (p.1, .s3R f1 f2 p.2 c1 c2 c3 c4)
  -- `rank B = 2`, `slot ∈ {0, 1}` (`6` subcases)
  | .s2 f b0 b1 b2, .s0 c0, 0 =>
    let p := emitPlugLeft acc b0 f b1 b2 c0; (p.1, .s1 p.2)
  | .s2 f b0 b1 b2, .s0 c0, 1 =>
    let p := emitPlugRight acc b0 f b1 b2 c0; (p.1, .s1 p.2)
  | .s2 f b0 b1 b2, .s1 c0, 0 =>
    let p := emitMon1 acc (.comp1 b1 c0); (p.1, .s2 f b0 p.2 b2)
  | .s2 f b0 b1 b2, .s1 c0, 1 =>
    let p := emitMon1 acc (.comp1 b2 c0); (p.1, .s2 f b0 b1 p.2)
  | .s2 fB b0 b1 b2, .s2 fC c0 c1 c2, 0 =>
    let p := emitMon1 acc (.comp1 b1 c0); (p.1, .s3L fB fC b0 p.2 c1 c2 b2)
  | .s2 fB b0 b1 b2, .s2 fC c0 c1 c2, 1 =>
    let p := emitMon1 acc (.comp1 b2 c0); (p.1, .s3R fB fC b0 b1 p.2 c1 c2)
  -- `rank B = 3` (`s3L`), `slot ∈ {0, 1, 2}` (`6` subcases)
  | .s3L f1 f2 b0 b1 b2 b3 b4, .s0 c0, 0 =>
    let p := emitPlugLeft acc b1 f2 b2 b3 c0; (p.1, .s2 f1 b0 p.2 b4)
  | .s3L f1 f2 b0 b1 b2 b3 b4, .s0 c0, 1 =>
    let p := emitPlugRight acc b1 f2 b2 b3 c0; (p.1, .s2 f1 b0 p.2 b4)
  | .s3L f1 f2 b0 b1 b2 b3 b4, .s0 c0, 2 =>
    let p := emitPlugRight acc b0 f1 b1 b4 c0; (p.1, .s2 f2 p.2 b2 b3)
  | .s3L f1 f2 b0 b1 b2 b3 b4, .s1 c0, 0 =>
    let p := emitMon1 acc (.comp1 b2 c0); (p.1, .s3L f1 f2 b0 b1 p.2 b3 b4)
  | .s3L f1 f2 b0 b1 b2 b3 b4, .s1 c0, 1 =>
    let p := emitMon1 acc (.comp1 b3 c0); (p.1, .s3L f1 f2 b0 b1 b2 p.2 b4)
  | .s3L f1 f2 b0 b1 b2 b3 b4, .s1 c0, 2 =>
    let p := emitMon1 acc (.comp1 b4 c0); (p.1, .s3L f1 f2 b0 b1 b2 b3 p.2)
  -- `rank B = 3` (`s3R`), `slot ∈ {0, 1, 2}` (`6` subcases)
  | .s3R f1 f2 b0 b1 b2 b3 b4, .s0 c0, 0 =>
    let p := emitPlugLeft acc b0 f1 b1 b2 c0; (p.1, .s2 f2 p.2 b3 b4)
  | .s3R f1 f2 b0 b1 b2 b3 b4, .s0 c0, 1 =>
    let p := emitPlugLeft acc b2 f2 b3 b4 c0; (p.1, .s2 f1 b0 b1 p.2)
  | .s3R f1 f2 b0 b1 b2 b3 b4, .s0 c0, 2 =>
    let p := emitPlugRight acc b2 f2 b3 b4 c0; (p.1, .s2 f1 b0 b1 p.2)
  | .s3R f1 f2 b0 b1 b2 b3 b4, .s1 c0, 0 =>
    let p := emitMon1 acc (.comp1 b1 c0); (p.1, .s3R f1 f2 b0 p.2 b2 b3 b4)
  | .s3R f1 f2 b0 b1 b2 b3 b4, .s1 c0, 1 =>
    let p := emitMon1 acc (.comp1 b3 c0); (p.1, .s3R f1 f2 b0 b1 b2 p.2 b4)
  | .s3R f1 f2 b0 b1 b2 b3 b4, .s1 c0, 2 =>
    let p := emitMon1 acc (.comp1 b4 c0); (p.1, .s3R f1 f2 b0 b1 b2 b3 p.2)
  -- Unreachable for valid rank-`≤ 3` compositions
  | _, _, _ => (acc, sB)

/-- Soundness of `emitCompStep` across all `23` valid skeleton composition branches: appends `≤ 4`
monadic rules, preserves `MonadicRulesWF`, keeps depth `≤ D + 4`, and satisfies
`(res.2).eval dflt res.1 = (sB.eval dflt acc).composeAt (sC.eval dflt acc) slot`. -/
theorem emitCompStep_spec {Leaf Op : Type} (dflt : Leaf)
    {acc : List (MonadicRule Leaf Op)} {D slot : Nat} {sB sC : Skel Op}
    (hwf : MonadicRulesWF acc) (hB : sB.OK acc D) (hC : sC.OK acc D)
    (hslot : slot < sB.rank) (hrk : sB.rank + sC.rank - 1 ≤ 3) :
    let res := emitCompStep acc sB sC slot
    (∃ ext, res.1 = acc ++ ext ∧ ext.length ≤ 4) ∧
    MonadicRulesWF res.1 ∧
    res.2.OK res.1 (D + 4) ∧
    res.2.eval dflt res.1 = (sB.eval dflt acc).composeAt (sC.eval dflt acc) slot := by
  have hext_idx : ∀ (ext : List (MonadicRule Leaf Op)) {rk d₁ d₂ a}, d₁ ≤ d₂ →
      MonIdxOK acc rk d₁ a → MonIdxOK (acc ++ ext) rk d₂ a := by
    intro ext rk d₁ d₂ a hd ⟨hlt, ⟨r, hr, hrk'⟩, hdep⟩
    refine ⟨by simp; omega, ⟨r, by rw [List.getElem?_append_left hlt]; exact hr, hrk'⟩, ?_⟩
    have := monDepth_append acc ext hwf a (a + 1) (a + 1) hlt (by omega) (by omega)
    dsimp only [monDepth] at hdep ⊢; omega
  have hgo_shift : ∀ (c : BinCtx Leaf Op) (q : RTree (BinSym Leaf Op)) (qRank s k : Nat),
      RTree.composeAt.composeAtGo q qRank s (c.toRTree.shiftParams k) =
        if k < s then c.toRTree.shiftParams k
        else if k = s then c.toRTree.subst [q.shiftParams s]
        else c.toRTree.shiftParams (k + qRank - 1) := by
    intro c q qRank s k
    rw [← c.toRTree_subst_param k, c.toRTree_subst_ops.2.2.2.2]
    simp only [RTree.composeAt.composeAtGo]
    split_ifs with h1 h2
    · simp [BinCtx.toRTree_subst_param]
    · rfl
    · rw [BinCtx.toRTree_subst_param]; congr 1; omega
  have hgo_zero : ∀ (c : BinCtx Leaf Op) (q : RTree (BinSym Leaf Op)) (qRank s : Nat),
      RTree.composeAt.composeAtGo q qRank s c.toRTree =
        if 0 < s then c.toRTree else c.toRTree.subst [q] := by
    intro c q qRank s
    have h := hgo_shift c q qRank s 0
    rw [RTree.shiftParams_zero] at h
    rw [h]
    split_ifs with h1 h2
    · rfl
    · subst h2; simp [RTree.shiftParams_zero]
    · omega
  have hplugL_rt : ∀ (b0 b1 b2 : BinCtx Leaf Op) (c0 : BinExpr Leaf Op) (f : Op)
      (t : RTree (BinSym Leaf Op)),
      (b0.comp ((BinCtx.binR f (b1.fill c0) .hole).comp b2)).toRTree.subst [t] =
        b0.toRTree.subst [.node (.op f) [b1.toRTree.subst [c0.toRTree], b2.toRTree.subst [t]]] := by
    intro b0 b1 b2 c0 f t
    rw [← b0.toRTree_subst_ops.2.2.1, ← (BinCtx.binR f (b1.fill c0) .hole).toRTree_subst_ops.2.2.1]
    simp [BinCtx.toRTree, RTree.subst, RTree.subst.substList, BinExpr.toRTree_ops,
      b1.toRTree_subst_ops.2.1]
  have hplugR_rt : ∀ (b0 b1 b2 : BinCtx Leaf Op) (c0 : BinExpr Leaf Op) (f : Op)
      (t : RTree (BinSym Leaf Op)),
      (b0.comp ((BinCtx.binL f .hole (b2.fill c0)).comp b1)).toRTree.subst [t] =
        b0.toRTree.subst [.node (.op f) [b1.toRTree.subst [t], b2.toRTree.subst [c0.toRTree]]] := by
    intro b0 b1 b2 c0 f t
    rw [← b0.toRTree_subst_ops.2.2.1, ← (BinCtx.binL f .hole (b2.fill c0)).toRTree_subst_ops.2.2.1]
    simp [BinCtx.toRTree, RTree.subst, RTree.subst.substList, BinExpr.toRTree_ops,
      b2.toRTree_subst_ops.2.1]
  cases sB with
  | s0 _ => simp [Skel.rank] at hslot
  | s1 b0 =>
    have hs0 : slot = 0 := by simp [Skel.rank] at hslot; omega
    subst hs0
    cases sC with
    | s0 c0 =>
      rcases emitMon1_apply0_spec dflt hwf hB hC with ⟨hwf', hok', hev'⟩
      refine ⟨⟨[.apply0 b0 c0], rfl, by simp⟩, hwf',
        ⟨hok'.1, hok'.2.1, le_trans hok'.2.2 (by omega)⟩, ?_⟩
      simp only [emitCompStep, emitMon1, Skel.eval, RTree.composeAt, hgo_zero, hev',
        BinCtx.toRTree_subst_fill]
      simp
    | s1 c0 =>
      rcases emitMon1_comp1_spec dflt hwf hB hC with ⟨hwf', hok', hev'⟩
      refine ⟨⟨[.comp1 b0 c0], rfl, by simp⟩, hwf',
        ⟨hok'.1, hok'.2.1, le_trans hok'.2.2 (by omega)⟩, ?_⟩
      simp only [emitCompStep, emitMon1, Skel.eval, RTree.composeAt, hgo_zero, hev']
      have hc := (monEval1 dflt acc b0).toRTree_subst_ops.2.2.1 (monEval1 dflt acc c0) (.param 0)
      simpa [BinCtx.toRTree_subst_param, RTree.shiftParams_zero] using hc.symm
    | s2 f c0 c1 c2 =>
      rcases hC with ⟨hc0, hc1, hc2⟩
      rcases emitMon1_comp1_spec dflt hwf hB hc0 with ⟨hwf', hok', hev'⟩
      refine ⟨⟨[.comp1 b0 c0], rfl, by simp⟩, hwf',
        ⟨⟨hok'.1, hok'.2.1, le_trans hok'.2.2 (by omega)⟩,
         hext_idx _ (by omega) hc1, hext_idx _ (by omega) hc2⟩, ?_⟩
      simp only [emitCompStep, emitMon1, Skel.eval, RTree.composeAt, hgo_zero, hev',
        (monEval_append dflt acc [.comp1 b0 c0] hwf hc1.1).2.1,
        (monEval_append dflt acc [.comp1 b0 c0] hwf hc2.1).2.1]
      simp [BinCtx.toRTree_subst_comp]
    | s3L f1 f2 c0 c1 c2 c3 c4 =>
      rcases hC with ⟨hc0, hc1, hc2, hc3, hc4⟩
      rcases emitMon1_comp1_spec dflt hwf hB hc0 with ⟨hwf', hok', hev'⟩
      refine ⟨⟨[.comp1 b0 c0], rfl, by simp⟩, hwf',
        ⟨⟨hok'.1, hok'.2.1, le_trans hok'.2.2 (by omega)⟩,
         hext_idx _ (by omega) hc1, hext_idx _ (by omega) hc2,
         hext_idx _ (by omega) hc3, hext_idx _ (by omega) hc4⟩, ?_⟩
      simp only [emitCompStep, emitMon1, Skel.eval, RTree.composeAt, hgo_zero, hev',
        (monEval_append dflt acc [.comp1 b0 c0] hwf hc1.1).2.1,
        (monEval_append dflt acc [.comp1 b0 c0] hwf hc2.1).2.1,
        (monEval_append dflt acc [.comp1 b0 c0] hwf hc3.1).2.1,
        (monEval_append dflt acc [.comp1 b0 c0] hwf hc4.1).2.1]
      simp [BinCtx.toRTree_subst_comp]
    | s3R f1 f2 c0 c1 c2 c3 c4 =>
      rcases hC with ⟨hc0, hc1, hc2, hc3, hc4⟩
      rcases emitMon1_comp1_spec dflt hwf hB hc0 with ⟨hwf', hok', hev'⟩
      refine ⟨⟨[.comp1 b0 c0], rfl, by simp⟩, hwf',
        ⟨⟨hok'.1, hok'.2.1, le_trans hok'.2.2 (by omega)⟩,
         hext_idx _ (by omega) hc1, hext_idx _ (by omega) hc2,
         hext_idx _ (by omega) hc3, hext_idx _ (by omega) hc4⟩, ?_⟩
      simp only [emitCompStep, emitMon1, Skel.eval, RTree.composeAt, hgo_zero, hev',
        (monEval_append dflt acc [.comp1 b0 c0] hwf hc1.1).2.1,
        (monEval_append dflt acc [.comp1 b0 c0] hwf hc2.1).2.1,
        (monEval_append dflt acc [.comp1 b0 c0] hwf hc3.1).2.1,
        (monEval_append dflt acc [.comp1 b0 c0] hwf hc4.1).2.1]
      simp [BinCtx.toRTree_subst_comp]
  | s2 f b0 b1 b2 =>
    rcases hB with ⟨hb0, hb1, hb2⟩
    have hs01 : slot = 0 ∨ slot = 1 := by simp [Skel.rank] at hslot; omega
    cases sC with
    | s0 c0 =>
      have hrkC : ((Skel.s0 c0 : Skel Op).eval dflt acc).rank = 0 := Skel.eval_rank dflt acc _
      simp only [Skel.eval] at hrkC
      rcases hs01 with rfl | rfl
      · rcases emitPlugLeft_spec dflt f hwf hb0 hb1 hb2 hC with ⟨⟨ext, heq, hlen⟩, hwf', hok', hev'⟩
        refine ⟨⟨ext, heq, by omega⟩, hwf', hok', ?_⟩
        simp only [emitCompStep, Skel.eval, RTree.composeAt, hrkC, hev']
        rw [BinCtx.toRTree_subst_composeAtGo]
        simp only [RTree.composeAt.composeAtGo, RTree.composeAt.composeAtGoList, hgo_zero, hgo_shift]
        simpa [BinCtx.toRTree_subst_param, RTree.shiftParams_zero] using
          hplugL_rt (monEval1 dflt acc b0) (monEval1 dflt acc b1) (monEval1 dflt acc b2)
            (monEval0 dflt acc c0) f (.param 0)
      · rcases emitPlugRight_spec dflt f hwf hb0 hb1 hb2 hC with ⟨⟨ext, heq, hlen⟩, hwf', hok', hev'⟩
        refine ⟨⟨ext, heq, by omega⟩, hwf', hok', ?_⟩
        simp only [emitCompStep, Skel.eval, RTree.composeAt, hrkC, hev']
        rw [BinCtx.toRTree_subst_composeAtGo]
        simp only [RTree.composeAt.composeAtGo, RTree.composeAt.composeAtGoList, hgo_zero, hgo_shift,
          BinExpr.toRTree_shiftParams]
        simpa [BinCtx.toRTree_subst_param, RTree.shiftParams_zero] using
          hplugR_rt (monEval1 dflt acc b0) (monEval1 dflt acc b1) (monEval1 dflt acc b2)
            (monEval0 dflt acc c0) f (.param 0)
    | s1 c0 =>
      have hrkC : ((Skel.s1 c0 : Skel Op).eval dflt acc).rank = 1 := Skel.eval_rank dflt acc _
      simp only [Skel.eval] at hrkC
      rcases hs01 with rfl | rfl
      · rcases emitMon1_comp1_spec dflt hwf hb1 hC with ⟨hwf', hok', hev'⟩
        refine ⟨⟨[.comp1 b1 c0], rfl, by simp⟩, hwf',
          ⟨hext_idx _ (by omega) hb0, ⟨hok'.1, hok'.2.1, le_trans hok'.2.2 (by omega)⟩,
           hext_idx _ (by omega) hb2⟩, ?_⟩
        simp only [emitCompStep, emitMon1, Skel.eval, RTree.composeAt, hrkC, hev',
          (monEval_append dflt acc [.comp1 b1 c0] hwf hb0.1).2.1,
          (monEval_append dflt acc [.comp1 b1 c0] hwf hb2.1).2.1]
        rw [BinCtx.toRTree_subst_composeAtGo]
        simp only [RTree.composeAt.composeAtGo, RTree.composeAt.composeAtGoList, hgo_zero, hgo_shift]
        have hc := (monEval1 dflt acc b1).toRTree_subst_ops.2.2.1 (monEval1 dflt acc c0) (.param 0)
        simpa [BinCtx.toRTree_subst_param, RTree.shiftParams_zero] using
          congrArg (fun x => (monEval1 dflt acc b0).toRTree.subst
            [.node (.op f) [x, (monEval1 dflt acc b2).toRTree.shiftParams 1]]) hc.symm
      · rcases emitMon1_comp1_spec dflt hwf hb2 hC with ⟨hwf', hok', hev'⟩
        refine ⟨⟨[.comp1 b2 c0], rfl, by simp⟩, hwf',
          ⟨hext_idx _ (by omega) hb0, hext_idx _ (by omega) hb1,
           ⟨hok'.1, hok'.2.1, le_trans hok'.2.2 (by omega)⟩⟩, ?_⟩
        simp only [emitCompStep, emitMon1, Skel.eval, RTree.composeAt, hrkC, hev',
          (monEval_append dflt acc [.comp1 b2 c0] hwf hb0.1).2.1,
          (monEval_append dflt acc [.comp1 b2 c0] hwf hb1.1).2.1]
        rw [BinCtx.toRTree_subst_composeAtGo]
        simp only [RTree.composeAt.composeAtGo, RTree.composeAt.composeAtGoList, hgo_zero, hgo_shift]
        have hc := (monEval1 dflt acc b2).toRTree_subst_ops.2.2.1 (monEval1 dflt acc c0) (.param 1)
        simpa [BinCtx.toRTree_subst_param] using
          congrArg (fun x => (monEval1 dflt acc b0).toRTree.subst
            [.node (.op f) [(monEval1 dflt acc b1).toRTree, x]]) hc.symm
    | s2 fC c0 c1 c2 =>
      rcases hC with ⟨hc0, hc1, hc2⟩
      have hrkC : ((Skel.s2 fC c0 c1 c2 : Skel Op).eval dflt acc).rank = 2 := Skel.eval_rank dflt acc _
      simp only [Skel.eval] at hrkC
      rcases hs01 with rfl | rfl
      · rcases emitMon1_comp1_spec dflt hwf hb1 hc0 with ⟨hwf', hok', hev'⟩
        refine ⟨⟨[.comp1 b1 c0], rfl, by simp⟩, hwf',
          ⟨hext_idx _ (by omega) hb0, ⟨hok'.1, hok'.2.1, le_trans hok'.2.2 (by omega)⟩,
           hext_idx _ (by omega) hc1, hext_idx _ (by omega) hc2, hext_idx _ (by omega) hb2⟩, ?_⟩
        simp only [emitCompStep, emitMon1, Skel.eval, RTree.composeAt, hrkC, hev',
          (monEval_append dflt acc [.comp1 b1 c0] hwf hb0.1).2.1,
          (monEval_append dflt acc [.comp1 b1 c0] hwf hc1.1).2.1,
          (monEval_append dflt acc [.comp1 b1 c0] hwf hc2.1).2.1,
          (monEval_append dflt acc [.comp1 b1 c0] hwf hb2.1).2.1]
        rw [BinCtx.toRTree_subst_composeAtGo]
        simp only [RTree.composeAt.composeAtGo, RTree.composeAt.composeAtGoList, hgo_zero, hgo_shift]
        simp [BinCtx.toRTree_subst_comp]
      · rcases emitMon1_comp1_spec dflt hwf hb2 hc0 with ⟨hwf', hok', hev'⟩
        refine ⟨⟨[.comp1 b2 c0], rfl, by simp⟩, hwf',
          ⟨hext_idx _ (by omega) hb0, hext_idx _ (by omega) hb1,
           ⟨hok'.1, hok'.2.1, le_trans hok'.2.2 (by omega)⟩,
           hext_idx _ (by omega) hc1, hext_idx _ (by omega) hc2⟩, ?_⟩
        simp only [emitCompStep, emitMon1, Skel.eval, RTree.composeAt, hrkC, hev',
          (monEval_append dflt acc [.comp1 b2 c0] hwf hb0.1).2.1,
          (monEval_append dflt acc [.comp1 b2 c0] hwf hb1.1).2.1,
          (monEval_append dflt acc [.comp1 b2 c0] hwf hc1.1).2.1,
          (monEval_append dflt acc [.comp1 b2 c0] hwf hc2.1).2.1]
        rw [BinCtx.toRTree_subst_composeAtGo]
        simp only [RTree.composeAt.composeAtGo, RTree.composeAt.composeAtGoList, hgo_zero, hgo_shift]
        simp [BinCtx.toRTree_subst_shift, RTree.shiftParams, RTree.shiftParams.shiftParamsList,
          RTree.shiftParams_shiftParams, BinCtx.toRTree_subst_comp]
    | s3L _ _ _ _ _ _ _ => simp [Skel.rank] at hrk
    | s3R _ _ _ _ _ _ _ => simp [Skel.rank] at hrk
  | s3L f1 f2 b0 b1 b2 b3 b4 =>
    rcases hB with ⟨hb0, hb1, hb2, hb3, hb4⟩
    have hs012 : slot = 0 ∨ slot = 1 ∨ slot = 2 := by simp [Skel.rank] at hslot; omega
    cases sC with
    | s0 c0 =>
      have hrkC : ((Skel.s0 c0 : Skel Op).eval dflt acc).rank = 0 := Skel.eval_rank dflt acc _
      simp only [Skel.eval] at hrkC
      rcases hs012 with rfl | rfl | rfl
      · rcases emitPlugLeft_spec dflt f2 hwf hb1 hb2 hb3 hC with ⟨⟨ext, heq, hlen⟩, hwf', hok', hev'⟩
        refine ⟨⟨ext, heq, by omega⟩, hwf',
          ⟨by simp only [emitCompStep]; rw [heq]; exact hext_idx ext (by omega) hb0, hok',
           by simp only [emitCompStep]; rw [heq]; exact hext_idx ext (by omega) hb4⟩, ?_⟩
        simp only [emitCompStep, Skel.eval, RTree.composeAt, hrkC, hev']
        rw [heq, (monEval_append dflt acc ext hwf hb0.1).2.1,
          (monEval_append dflt acc ext hwf hb4.1).2.1]
        rw [BinCtx.toRTree_subst_composeAtGo]
        simp only [RTree.composeAt.composeAtGo, RTree.composeAt.composeAtGoList,
          BinCtx.toRTree_subst_composeAtGo, hgo_zero, hgo_shift]
        simpa [BinCtx.toRTree_subst_param, RTree.shiftParams_zero] using
          congrArg (fun x => (monEval1 dflt acc b0).toRTree.subst
            [.node (.op f1) [x, (monEval1 dflt acc b4).toRTree.shiftParams 1]])
            (hplugL_rt (monEval1 dflt acc b1) (monEval1 dflt acc b2) (monEval1 dflt acc b3)
              (monEval0 dflt acc c0) f2 (.param 0))
      · rcases emitPlugRight_spec dflt f2 hwf hb1 hb2 hb3 hC with ⟨⟨ext, heq, hlen⟩, hwf', hok', hev'⟩
        refine ⟨⟨ext, heq, by omega⟩, hwf',
          ⟨by simp only [emitCompStep]; rw [heq]; exact hext_idx ext (by omega) hb0, hok',
           by simp only [emitCompStep]; rw [heq]; exact hext_idx ext (by omega) hb4⟩, ?_⟩
        simp only [emitCompStep, Skel.eval, RTree.composeAt, hrkC, hev']
        rw [heq, (monEval_append dflt acc ext hwf hb0.1).2.1,
          (monEval_append dflt acc ext hwf hb4.1).2.1]
        rw [BinCtx.toRTree_subst_composeAtGo]
        simp only [RTree.composeAt.composeAtGo, RTree.composeAt.composeAtGoList,
          BinCtx.toRTree_subst_composeAtGo, hgo_zero, hgo_shift, BinExpr.toRTree_shiftParams]
        simpa [BinCtx.toRTree_subst_param, RTree.shiftParams_zero] using
          congrArg (fun x => (monEval1 dflt acc b0).toRTree.subst
            [.node (.op f1) [x, (monEval1 dflt acc b4).toRTree.shiftParams 1]])
            (hplugR_rt (monEval1 dflt acc b1) (monEval1 dflt acc b2) (monEval1 dflt acc b3)
              (monEval0 dflt acc c0) f2 (.param 0))
      · rcases emitPlugRight_spec dflt f1 hwf hb0 hb1 hb4 hC with ⟨⟨ext, heq, hlen⟩, hwf', hok', hev'⟩
        refine ⟨⟨ext, heq, by omega⟩, hwf',
          ⟨hok', by simp only [emitCompStep]; rw [heq]; exact hext_idx ext (by omega) hb2,
           by simp only [emitCompStep]; rw [heq]; exact hext_idx ext (by omega) hb3⟩, ?_⟩
        simp only [emitCompStep, Skel.eval, RTree.composeAt, hrkC, hev']
        rw [heq, (monEval_append dflt acc ext hwf hb2.1).2.1,
          (monEval_append dflt acc ext hwf hb3.1).2.1]
        rw [BinCtx.toRTree_subst_composeAtGo]
        simp only [RTree.composeAt.composeAtGo, RTree.composeAt.composeAtGoList,
          BinCtx.toRTree_subst_composeAtGo, hgo_zero, hgo_shift, BinExpr.toRTree_shiftParams]
        simpa using hplugR_rt (monEval1 dflt acc b0) (monEval1 dflt acc b1) (monEval1 dflt acc b4)
          (monEval0 dflt acc c0) f1
          (.node (.op f2) [(monEval1 dflt acc b2).toRTree,
            (monEval1 dflt acc b3).toRTree.shiftParams 1])
    | s1 c0 =>
      have hrkC : ((Skel.s1 c0 : Skel Op).eval dflt acc).rank = 1 := Skel.eval_rank dflt acc _
      simp only [Skel.eval] at hrkC
      rcases hs012 with rfl | rfl | rfl
      · rcases emitMon1_comp1_spec dflt hwf hb2 hC with ⟨hwf', hok', hev'⟩
        refine ⟨⟨[.comp1 b2 c0], rfl, by simp⟩, hwf',
          ⟨hext_idx _ (by omega) hb0, hext_idx _ (by omega) hb1,
           ⟨hok'.1, hok'.2.1, le_trans hok'.2.2 (by omega)⟩,
           hext_idx _ (by omega) hb3, hext_idx _ (by omega) hb4⟩, ?_⟩
        simp only [emitCompStep, emitMon1, Skel.eval, RTree.composeAt, hrkC, hev',
          (monEval_append dflt acc [.comp1 b2 c0] hwf hb0.1).2.1,
          (monEval_append dflt acc [.comp1 b2 c0] hwf hb1.1).2.1,
          (monEval_append dflt acc [.comp1 b2 c0] hwf hb3.1).2.1,
          (monEval_append dflt acc [.comp1 b2 c0] hwf hb4.1).2.1]
        rw [BinCtx.toRTree_subst_composeAtGo]
        simp only [RTree.composeAt.composeAtGo, RTree.composeAt.composeAtGoList,
          BinCtx.toRTree_subst_composeAtGo, hgo_zero, hgo_shift]
        have hc := (monEval1 dflt acc b2).toRTree_subst_ops.2.2.1 (monEval1 dflt acc c0) (.param 0)
        simp only [BinCtx.toRTree_subst_param, RTree.shiftParams_zero] at hc
        simp [hc]
      · rcases emitMon1_comp1_spec dflt hwf hb3 hC with ⟨hwf', hok', hev'⟩
        refine ⟨⟨[.comp1 b3 c0], rfl, by simp⟩, hwf',
          ⟨hext_idx _ (by omega) hb0, hext_idx _ (by omega) hb1, hext_idx _ (by omega) hb2,
           ⟨hok'.1, hok'.2.1, le_trans hok'.2.2 (by omega)⟩, hext_idx _ (by omega) hb4⟩, ?_⟩
        simp only [emitCompStep, emitMon1, Skel.eval, RTree.composeAt, hrkC, hev',
          (monEval_append dflt acc [.comp1 b3 c0] hwf hb0.1).2.1,
          (monEval_append dflt acc [.comp1 b3 c0] hwf hb1.1).2.1,
          (monEval_append dflt acc [.comp1 b3 c0] hwf hb2.1).2.1,
          (monEval_append dflt acc [.comp1 b3 c0] hwf hb4.1).2.1]
        rw [BinCtx.toRTree_subst_composeAtGo]
        simp only [RTree.composeAt.composeAtGo, RTree.composeAt.composeAtGoList,
          BinCtx.toRTree_subst_composeAtGo, hgo_zero, hgo_shift]
        have hc := (monEval1 dflt acc b3).toRTree_subst_ops.2.2.1 (monEval1 dflt acc c0) (.param 1)
        simp only [BinCtx.toRTree_subst_param] at hc
        simp [hc]
      · rcases emitMon1_comp1_spec dflt hwf hb4 hC with ⟨hwf', hok', hev'⟩
        refine ⟨⟨[.comp1 b4 c0], rfl, by simp⟩, hwf',
          ⟨hext_idx _ (by omega) hb0, hext_idx _ (by omega) hb1, hext_idx _ (by omega) hb2,
           hext_idx _ (by omega) hb3, ⟨hok'.1, hok'.2.1, le_trans hok'.2.2 (by omega)⟩⟩, ?_⟩
        simp only [emitCompStep, emitMon1, Skel.eval, RTree.composeAt, hrkC, hev',
          (monEval_append dflt acc [.comp1 b4 c0] hwf hb0.1).2.1,
          (monEval_append dflt acc [.comp1 b4 c0] hwf hb1.1).2.1,
          (monEval_append dflt acc [.comp1 b4 c0] hwf hb2.1).2.1,
          (monEval_append dflt acc [.comp1 b4 c0] hwf hb3.1).2.1]
        rw [BinCtx.toRTree_subst_composeAtGo]
        simp only [RTree.composeAt.composeAtGo, RTree.composeAt.composeAtGoList,
          BinCtx.toRTree_subst_composeAtGo, hgo_zero, hgo_shift]
        have hc := (monEval1 dflt acc b4).toRTree_subst_ops.2.2.1 (monEval1 dflt acc c0) (.param 2)
        simp only [BinCtx.toRTree_subst_param] at hc
        simp [hc]
    | s2 _ _ _ _ => simp [Skel.rank] at hrk
    | s3L _ _ _ _ _ _ _ => simp [Skel.rank] at hrk
    | s3R _ _ _ _ _ _ _ => simp [Skel.rank] at hrk
  | s3R f1 f2 b0 b1 b2 b3 b4 =>
    rcases hB with ⟨hb0, hb1, hb2, hb3, hb4⟩
    have hs012 : slot = 0 ∨ slot = 1 ∨ slot = 2 := by simp [Skel.rank] at hslot; omega
    cases sC with
    | s0 c0 =>
      have hrkC : ((Skel.s0 c0 : Skel Op).eval dflt acc).rank = 0 := Skel.eval_rank dflt acc _
      simp only [Skel.eval] at hrkC
      rcases hs012 with rfl | rfl | rfl
      · rcases emitPlugLeft_spec dflt f1 hwf hb0 hb1 hb2 hC with ⟨⟨ext, heq, hlen⟩, hwf', hok', hev'⟩
        refine ⟨⟨ext, heq, by omega⟩, hwf',
          ⟨hok', by simp only [emitCompStep]; rw [heq]; exact hext_idx ext (by omega) hb3,
           by simp only [emitCompStep]; rw [heq]; exact hext_idx ext (by omega) hb4⟩, ?_⟩
        simp only [emitCompStep, Skel.eval, RTree.composeAt, hrkC, hev']
        rw [heq, (monEval_append dflt acc ext hwf hb3.1).2.1,
          (monEval_append dflt acc ext hwf hb4.1).2.1]
        rw [BinCtx.toRTree_subst_composeAtGo]
        simp only [RTree.composeAt.composeAtGo, RTree.composeAt.composeAtGoList,
          BinCtx.toRTree_subst_composeAtGo, hgo_zero, hgo_shift, RTree.shiftParams_zero]
        simpa [RTree.shiftParams_zero] using
          hplugL_rt (monEval1 dflt acc b0) (monEval1 dflt acc b1) (monEval1 dflt acc b2)
            (monEval0 dflt acc c0) f1
            (.node (.op f2) [(monEval1 dflt acc b3).toRTree,
              (monEval1 dflt acc b4).toRTree.shiftParams 1])
      · rcases emitPlugLeft_spec dflt f2 hwf hb2 hb3 hb4 hC with ⟨⟨ext, heq, hlen⟩, hwf', hok', hev'⟩
        refine ⟨⟨ext, heq, by omega⟩, hwf',
          ⟨by simp only [emitCompStep]; rw [heq]; exact hext_idx ext (by omega) hb0,
           by simp only [emitCompStep]; rw [heq]; exact hext_idx ext (by omega) hb1, hok'⟩, ?_⟩
        simp only [emitCompStep, Skel.eval, RTree.composeAt, hrkC, hev']
        rw [heq, (monEval_append dflt acc ext hwf hb0.1).2.1,
          (monEval_append dflt acc ext hwf hb1.1).2.1]
        rw [BinCtx.toRTree_subst_composeAtGo]
        simp only [RTree.composeAt.composeAtGo, RTree.composeAt.composeAtGoList,
          BinCtx.toRTree_subst_composeAtGo, hgo_zero, hgo_shift, BinExpr.toRTree_shiftParams]
        simpa [BinCtx.toRTree_subst_param] using
          congrArg (fun x => (monEval1 dflt acc b0).toRTree.subst
            [.node (.op f1) [(monEval1 dflt acc b1).toRTree, x]])
            (hplugL_rt (monEval1 dflt acc b2) (monEval1 dflt acc b3) (monEval1 dflt acc b4)
              (monEval0 dflt acc c0) f2 (.param 1))
      · rcases emitPlugRight_spec dflt f2 hwf hb2 hb3 hb4 hC with ⟨⟨ext, heq, hlen⟩, hwf', hok', hev'⟩
        refine ⟨⟨ext, heq, by omega⟩, hwf',
          ⟨by simp only [emitCompStep]; rw [heq]; exact hext_idx ext (by omega) hb0,
           by simp only [emitCompStep]; rw [heq]; exact hext_idx ext (by omega) hb1, hok'⟩, ?_⟩
        simp only [emitCompStep, Skel.eval, RTree.composeAt, hrkC, hev']
        rw [heq, (monEval_append dflt acc ext hwf hb0.1).2.1,
          (monEval_append dflt acc ext hwf hb1.1).2.1]
        rw [BinCtx.toRTree_subst_composeAtGo]
        simp only [RTree.composeAt.composeAtGo, RTree.composeAt.composeAtGoList,
          BinCtx.toRTree_subst_composeAtGo, hgo_zero, hgo_shift, BinExpr.toRTree_shiftParams]
        simpa [BinCtx.toRTree_subst_param] using
          congrArg (fun x => (monEval1 dflt acc b0).toRTree.subst
            [.node (.op f1) [(monEval1 dflt acc b1).toRTree, x]])
            (hplugR_rt (monEval1 dflt acc b2) (monEval1 dflt acc b3) (monEval1 dflt acc b4)
              (monEval0 dflt acc c0) f2 (.param 1))
    | s1 c0 =>
      have hrkC : ((Skel.s1 c0 : Skel Op).eval dflt acc).rank = 1 := Skel.eval_rank dflt acc _
      simp only [Skel.eval] at hrkC
      rcases hs012 with rfl | rfl | rfl
      · rcases emitMon1_comp1_spec dflt hwf hb1 hC with ⟨hwf', hok', hev'⟩
        refine ⟨⟨[.comp1 b1 c0], rfl, by simp⟩, hwf',
          ⟨hext_idx _ (by omega) hb0, ⟨hok'.1, hok'.2.1, le_trans hok'.2.2 (by omega)⟩,
           hext_idx _ (by omega) hb2, hext_idx _ (by omega) hb3, hext_idx _ (by omega) hb4⟩, ?_⟩
        simp only [emitCompStep, emitMon1, Skel.eval, RTree.composeAt, hrkC, hev',
          (monEval_append dflt acc [.comp1 b1 c0] hwf hb0.1).2.1,
          (monEval_append dflt acc [.comp1 b1 c0] hwf hb2.1).2.1,
          (monEval_append dflt acc [.comp1 b1 c0] hwf hb3.1).2.1,
          (monEval_append dflt acc [.comp1 b1 c0] hwf hb4.1).2.1]
        rw [BinCtx.toRTree_subst_composeAtGo]
        simp only [RTree.composeAt.composeAtGo, RTree.composeAt.composeAtGoList,
          BinCtx.toRTree_subst_composeAtGo, hgo_zero, hgo_shift]
        have hc := (monEval1 dflt acc b1).toRTree_subst_ops.2.2.1 (monEval1 dflt acc c0) (.param 0)
        simp only [BinCtx.toRTree_subst_param, RTree.shiftParams_zero] at hc
        simp [hc]
      · rcases emitMon1_comp1_spec dflt hwf hb3 hC with ⟨hwf', hok', hev'⟩
        refine ⟨⟨[.comp1 b3 c0], rfl, by simp⟩, hwf',
          ⟨hext_idx _ (by omega) hb0, hext_idx _ (by omega) hb1, hext_idx _ (by omega) hb2,
           ⟨hok'.1, hok'.2.1, le_trans hok'.2.2 (by omega)⟩, hext_idx _ (by omega) hb4⟩, ?_⟩
        simp only [emitCompStep, emitMon1, Skel.eval, RTree.composeAt, hrkC, hev',
          (monEval_append dflt acc [.comp1 b3 c0] hwf hb0.1).2.1,
          (monEval_append dflt acc [.comp1 b3 c0] hwf hb1.1).2.1,
          (monEval_append dflt acc [.comp1 b3 c0] hwf hb2.1).2.1,
          (monEval_append dflt acc [.comp1 b3 c0] hwf hb4.1).2.1]
        rw [BinCtx.toRTree_subst_composeAtGo]
        simp only [RTree.composeAt.composeAtGo, RTree.composeAt.composeAtGoList,
          BinCtx.toRTree_subst_composeAtGo, hgo_zero, hgo_shift]
        have hc := (monEval1 dflt acc b3).toRTree_subst_ops.2.2.1 (monEval1 dflt acc c0) (.param 1)
        simp only [BinCtx.toRTree_subst_param] at hc
        simp [hc]
      · rcases emitMon1_comp1_spec dflt hwf hb4 hC with ⟨hwf', hok', hev'⟩
        refine ⟨⟨[.comp1 b4 c0], rfl, by simp⟩, hwf',
          ⟨hext_idx _ (by omega) hb0, hext_idx _ (by omega) hb1, hext_idx _ (by omega) hb2,
           hext_idx _ (by omega) hb3, ⟨hok'.1, hok'.2.1, le_trans hok'.2.2 (by omega)⟩⟩, ?_⟩
        simp only [emitCompStep, emitMon1, Skel.eval, RTree.composeAt, hrkC, hev',
          (monEval_append dflt acc [.comp1 b4 c0] hwf hb0.1).2.1,
          (monEval_append dflt acc [.comp1 b4 c0] hwf hb1.1).2.1,
          (monEval_append dflt acc [.comp1 b4 c0] hwf hb2.1).2.1,
          (monEval_append dflt acc [.comp1 b4 c0] hwf hb3.1).2.1]
        rw [BinCtx.toRTree_subst_composeAtGo]
        simp only [RTree.composeAt.composeAtGo, RTree.composeAt.composeAtGoList,
          BinCtx.toRTree_subst_composeAtGo, hgo_zero, hgo_shift]
        have hc := (monEval1 dflt acc b4).toRTree_subst_ops.2.2.1 (monEval1 dflt acc c0) (.param 2)
        simp only [BinCtx.toRTree_subst_param] at hc
        simp [hc]
    | s2 _ _ _ _ => simp [Skel.rank] at hrk
    | s3L _ _ _ _ _ _ _ => simp [Skel.rank] at hrk
    | s3R _ _ _ _ _ _ _ => simp [Skel.rank] at hrk

/-- Fold a rank-`≤ 3` `CNFTSLP (BinSym Leaf Op)` rule list into a monadic rule table and
per-nonterminal skeleton table. -/
def cnfToMonadicGo {Leaf Op : Type} :
    List (CNFRule (BinSym Leaf Op)) → List (MonadicRule Leaf Op) → List (Skel Op) →
    List (MonadicRule Leaf Op) × List (Skel Op)
  | [], acc, skels => (acc, skels)
  | .term (.leaf a) _ :: rest, acc, skels =>
    let p := emitMon1 acc (.leaf a)
    cnfToMonadicGo rest p.1 (skels ++ [.s0 p.2])
  | .term (.op f) _ :: rest, acc, skels =>
    let p := emitMon1 acc .id1
    cnfToMonadicGo rest p.1 (skels ++ [.s2 f p.2 p.2 p.2])
  | .comp l r slot :: rest, acc, skels =>
    let sB := skels.getD l (.s0 0)
    let sC := skels.getD r (.s0 0)
    let p := emitCompStep acc sB sC slot
    cnfToMonadicGo rest p.1 (skels ++ [p.2])

/-- Executable monadic TSLP compiler converting any rank-`≤ 3` binary `CNFTSLP` to a
`MonadicTSLP`. -/
def cnfToMonadic {Leaf Op : Type} (G : CNFTSLP (BinSym Leaf Op)) : MonadicTSLP Leaf Op :=
  let res := cnfToMonadicGo G.rules [] []
  let startIdx :=
    match res.2.getD G.start (.s0 0) with
    | .s0 a0 => a0
    | _ => 0
  { rules := res.1, start := startIdx }

/-- Helper: every `.term` rule in a `CNFTSLP` derived from a `binArity`-ranked tree matches
`binArity`. -/
def BinaryTyped {Leaf Op : Type} (G : CNFTSLP (BinSym Leaf Op)) : Prop :=
  ∀ {i : Nat} {sym : BinSym Leaf Op} {a : Nat}, G.rules[i]? = some (.term sym a) → a = binArity sym

/-- Correctness, size (`≤ 4 * |G|`), and depth (`≤ 4 * G.depth`) of `cnfToMonadic`. -/
theorem cnfToMonadic_spec {Leaf Op : Type} (dflt : Leaf) (G : CNFTSLP (BinSym Leaf Op))
    (hslot : G.SlotValid) (hbin : BinaryTyped G)
    (hrk3 : ∀ i < G.rules.length, G.ruleRank i ≤ 3)
    (hstart0 : G.ruleRank G.start = 0) :
    let M := cnfToMonadic G
    M.WellFormed ∧
    (M.eval dflt).toRTree = G.eval ∧
    M.rules.length ≤ 4 * G.rules.length ∧
    M.depth ≤ 4 * G.depth := by
  have hgo_inv : ∀ (pref suf : List (CNFRule (BinSym Leaf Op))),
      pref ++ suf = G.rules →
      ∀ (acc : List (MonadicRule Leaf Op)) (skels : List (Skel Op)),
      skels.length = pref.length →
      MonadicRulesWF acc →
      (∀ i < pref.length,
        (skels.getD i (.s0 0)).OK acc (4 * G.ruleDepth i) ∧
        (skels.getD i (.s0 0)).eval dflt acc = G.evalRule i ∧
        (skels.getD i (.s0 0)).rank = G.ruleRank i) →
      let res := cnfToMonadicGo suf acc skels
      res.2.length = G.rules.length ∧
      res.1.length ≤ acc.length + 4 * suf.length ∧
      MonadicRulesWF res.1 ∧
      (∀ i < G.rules.length,
        (res.2.getD i (.s0 0)).OK res.1 (4 * G.ruleDepth i) ∧
        (res.2.getD i (.s0 0)).eval dflt res.1 = G.evalRule i ∧
        (res.2.getD i (.s0 0)).rank = G.ruleRank i) := by
    intro pref suf
    induction suf generalizing pref with
    | nil =>
      intro hcat acc skels hlen hwf hmap
      rw [List.append_nil] at hcat; subst hcat
      exact ⟨hlen, by simp [cnfToMonadicGo], hwf, hmap⟩
    | cons rule rest ih =>
      intro hcat acc skels hlen hwf hmap
      have hpos : pref.length < G.rules.length := by rw [← hcat]; simp
      have hget : G.rules[pref.length]? = some rule := by
        rw [← hcat, List.getElem?_append_right (Nat.le_refl _)]; simp
      have hcat' : (pref ++ [rule]) ++ rest = G.rules := by simpa [List.append_assoc] using hcat
      have lift_map : ∀ {acc' : List (MonadicRule Leaf Op)} {ext : List (MonadicRule Leaf Op)}
          {skNew : Skel Op},
          acc' = acc ++ ext → MonadicRulesWF acc' →
          skNew.OK acc' (4 * G.ruleDepth pref.length) →
          skNew.eval dflt acc' = G.evalRule pref.length →
          skNew.rank = G.ruleRank pref.length →
          ∀ i < (pref ++ [rule]).length,
            ((skels ++ [skNew]).getD i (.s0 0)).OK acc' (4 * G.ruleDepth i) ∧
            ((skels ++ [skNew]).getD i (.s0 0)).eval dflt acc' = G.evalRule i ∧
            ((skels ++ [skNew]).getD i (.s0 0)).rank = G.ruleRank i := by
        intro acc' ext skNew heq _ hokN hevN hrkN i hi
        simp only [List.length_append, List.length_singleton] at hi
        by_cases hlt : i < pref.length
        · have hgd : (skels ++ [skNew]).getD i (.s0 0) = skels.getD i (.s0 0) := by
            simp [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega : i < skels.length)]
          rw [hgd, heq]
          rcases hmap i hlt with ⟨h1, h2, h3⟩
          rcases Skel.ok_eval_append dflt hwf (Nat.le_refl _) h1 with ⟨h1', h2'⟩
          exact ⟨h1', by rw [h2', h2], h3⟩
        · have hieq : i = pref.length := by omega
          subst hieq
          have hgd : (skels ++ [skNew]).getD pref.length (.s0 0) = skNew := by
            simp [List.getD_eq_getElem?_getD, hlen]
          rw [hgd]
          exact ⟨hokN, hevN, hrkN⟩
      cases rule with
      | term sym a =>
        have har : a = binArity sym := hbin hget
        rcases G.evalRule_term hget with ⟨hev_t, hrk_t, _⟩
        cases sym with
        | leaf lval =>
          have ha0 : a = 0 := har
          set acc' := acc ++ [.leaf lval]
          have hwf' : MonadicRulesWF acc' := monadicRulesWF_append_one (rule := .leaf lval) hwf trivial
          have hgetN : acc'[acc.length]? = some (.leaf lval) := by simp [acc']
          have hokN : (Skel.s0 acc.length : Skel Op).OK acc' (4 * G.ruleDepth pref.length) :=
            ⟨by simp [acc'], ⟨.leaf lval, hgetN, rfl⟩,
             by simp [monDepth, monDepthFuel, hgetN]⟩
          have hevN : (Skel.s0 acc.length : Skel Op).eval dflt acc' = G.evalRule pref.length := by
            rw [hev_t, ha0]
            simp [Skel.eval, monEval0, monEval0Fuel, hgetN, BinExpr.toRTree]
          have hrec := ih (pref ++ [.term (.leaf lval) a]) hcat' acc' (skels ++ [.s0 acc.length])
            (by simp [hlen]) hwf' (lift_map rfl hwf' hokN hevN (by rw [hrk_t, ha0]; rfl))
          simp only [cnfToMonadicGo, emitMon1, List.length_cons] at hrec ⊢
          refine ⟨hrec.1, ?_, hrec.2.2.1, hrec.2.2.2⟩
          have hlen1 : acc'.length = acc.length + 1 := by simp [acc']
          have hle := hrec.2.1
          dsimp only [acc'] at hle hlen1
          omega
        | op f =>
          have ha2 : a = 2 := har
          set acc' := acc ++ [.id1]
          have hwf' : MonadicRulesWF acc' := monadicRulesWF_append_one (rule := .id1) hwf trivial
          have hgetN : acc'[acc.length]? = some .id1 := by simp [acc']
          have hidxOK : MonIdxOK acc' 1 (4 * G.ruleDepth pref.length) acc.length :=
            ⟨by simp [acc'], ⟨.id1, hgetN, rfl⟩, by simp [monDepth, monDepthFuel, hgetN]⟩
          have hokN : (Skel.s2 f acc.length acc.length acc.length).OK acc'
              (4 * G.ruleDepth pref.length) := ⟨hidxOK, hidxOK, hidxOK⟩
          have hevN : (Skel.s2 f acc.length acc.length acc.length).eval dflt acc' =
              G.evalRule pref.length := by
            rw [hev_t, ha2]
            have hid : monEval1 dflt acc' acc.length = .hole := by
              simp [monEval1, monEval0Fuel.monEval1Fuel, hgetN]
            simp [Skel.eval, hid, BinCtx.toRTree, RTree.subst, RTree.shiftParams, List.range_succ]
          have hrec := ih (pref ++ [.term (.op f) a]) hcat' acc'
            (skels ++ [.s2 f acc.length acc.length acc.length]) (by simp [hlen]) hwf'
            (lift_map rfl hwf' hokN hevN (by rw [hrk_t, ha2]; rfl))
          simp only [cnfToMonadicGo, emitMon1, List.length_cons] at hrec ⊢
          refine ⟨hrec.1, ?_, hrec.2.2.1, hrec.2.2.2⟩
          have hlen1 : acc'.length = acc.length + 1 := by simp [acc']
          have hle := hrec.2.1
          dsimp only [acc'] at hle hlen1
          omega
      | comp l r slot =>
        rcases G.wf hget with ⟨hl, hr⟩
        have hsl_lt : slot < G.ruleRank l := hslot hget
        rcases hmap l hl with ⟨hBl_ok, hBl_ev, hBl_rk⟩
        rcases hmap r hr with ⟨hCr_ok, hCr_ev, hCr_rk⟩
        rcases G.evalRule_comp hget with ⟨hev_cur, hrk_cur, hdep_cur⟩
        set Dmax := max (4 * G.ruleDepth l) (4 * G.ruleDepth r)
        have hB_ok : (skels.getD l (.s0 0)).OK acc Dmax := by
          simpa using (Skel.ok_eval_append dflt (ext := []) hwf (le_max_left _ _) hBl_ok).1
        have hC_ok : (skels.getD r (.s0 0)).OK acc Dmax := by
          simpa using (Skel.ok_eval_append dflt (ext := []) hwf (le_max_right _ _) hCr_ok).1
        have hrk_le3 : (skels.getD l (.s0 0)).rank + (skels.getD r (.s0 0)).rank - 1 ≤ 3 := by
          rw [hBl_rk, hCr_rk, ← hrk_cur]; exact hrk3 pref.length hpos
        rcases emitCompStep_spec dflt hwf hB_ok hC_ok (by rw [hBl_rk]; exact hsl_lt) hrk_le3 with
          ⟨⟨ext, heq, hex_le⟩, hwf', hok', hev'⟩
        set p := emitCompStep acc (skels.getD l (.s0 0)) (skels.getD r (.s0 0)) slot
        have hD_le : Dmax + 4 ≤ 4 * G.ruleDepth pref.length := by
          rw [hdep_cur]; dsimp only [Dmax]; omega
        have hokN : p.2.OK p.1 (4 * G.ruleDepth pref.length) := by
          have := (Skel.ok_eval_append dflt (ext := []) hwf' hD_le hok').1
          simpa using this
        have hevN : p.2.eval dflt p.1 = G.evalRule pref.length := by
          rw [hev', hBl_ev, hCr_ev, hev_cur]
        have hrkN : p.2.rank = G.ruleRank pref.length := by
          rw [hrk_cur, ← hBl_rk, ← hCr_rk]
          have hslot_sk : slot < (skels.getD l (.s0 0)).rank := by rw [hBl_rk]; exact hsl_lt
          dsimp only [p]
          generalize skels.getD l (.s0 0) = sB at hslot_sk hrk_le3 ⊢
          generalize skels.getD r (.s0 0) = sC at hrk_le3 ⊢
          cases sB <;> cases sC <;>
            simp only [Skel.rank, emitCompStep] at hslot_sk hrk_le3 ⊢ <;>
            try omega
          all_goals (rcases (by omega : slot = 0 ∨ slot = 1 ∨ slot = 2) with rfl | rfl | rfl <;>
            first | omega | simp)
        have hrec := ih (pref ++ [.comp l r slot]) hcat' p.1 (skels ++ [p.2])
          (by simp [hlen]) hwf' (lift_map heq hwf' hokN hevN hrkN)
        simp only [cnfToMonadicGo, List.length_cons] at hrec ⊢
        refine ⟨hrec.1, ?_, hrec.2.2.1, hrec.2.2.2⟩
        have hlen1 : (emitCompStep acc (skels.getD l (.s0 0)) (skels.getD r (.s0 0)) slot).1.length =
            acc.length + ext.length := by rw [heq]; simp
        have hle := hrec.2.1
        dsimp only [p] at hle
        omega
  have hfin := hgo_inv [] G.rules rfl [] [] rfl (fun h => by simp at h) (fun _ h => by simp at h)
  rcases hfin with ⟨hsk_len, hlen_le, hwf_fin, hmap_fin⟩
  rcases hmap_fin G.start G.start_lt with ⟨hst_ok, hst_ev, hst_rk⟩
  set res := cnfToMonadicGo G.rules [] []
  cases hsk : res.2.getD G.start (.s0 0) with
  | s0 a0 =>
    rw [hsk] at hst_ok hst_ev hst_rk
    have hstart : (cnfToMonadic G).start = a0 := by
      dsimp only [cnfToMonadic]
      change (match res.2.getD G.start (.s0 0) with | .s0 a => a | _ => 0) = a0
      rw [hsk]
    have hrules : (cnfToMonadic G).rules = res.1 := rfl
    simp only [MonadicTSLP.WellFormed, MonadicTSLP.eval, MonadicTSLP.depth, hstart, hrules]
    simp only [Skel.OK, Skel.eval] at hst_ok hst_ev
    refine ⟨⟨hwf_fin, hst_ok.1, hst_ok.2.1⟩, hst_ev, by simpa using hlen_le, hst_ok.2.2⟩
  | s1 _ => rw [hsk] at hst_rk; simp [Skel.rank, hstart0] at hst_rk
  | s2 _ _ _ _ => rw [hsk] at hst_rk; simp [Skel.rank, hstart0] at hst_rk
  | s3L _ _ _ _ _ _ _ => rw [hsk] at hst_rk; simp [Skel.rank, hstart0] at hst_rk
  | s3R _ _ _ _ _ _ _ => rw [hsk] at hst_rk; simp [Skel.rank, hstart0] at hst_rk

/-- **GHJL15 Lemma 21** (`lemma-monadic-logspace`, combinatorial size/depth/equivalence):
for any closed binary expression tree `e : BinExpr Leaf Op` of size `n = e.size ≥ 1` with
`σ = e.toRTree.labels.card` distinct labels, composing `TreeBiSection` (`Corollary 14`) with the
inlined rank-`≤ 3` skeleton reduction `cnfToMonadic` produces a well-formed `MonadicTSLP Leaf Op`
with exact semantics `M.eval dflt = e`, depth `≤ 48 * (Nat.log 2 n + 1) + 4`, and size
`M.rules.length * Nat.log 2 n ≤ 1032 * (2 * Nat.log 2 (σ + 3) + 6) * n`. -/
theorem ghjl15_lemma21_monadic_reduction {Leaf Op : Type} [DecidableEq Leaf] [DecidableEq Op]
    (dflt : Leaf) (e : BinExpr Leaf Op) :
    ∃ M : MonadicTSLP Leaf Op,
      M.WellFormed ∧
      M.eval dflt = e ∧
      M.depth ≤ 48 * (Nat.log 2 e.size + 1) + 4 ∧
      M.rules.length * Nat.log 2 e.size ≤
        1032 * (2 * Nat.log 2 (e.toRTree.labels.card + 3) + 6) * e.size := by
  rcases e.toRTree_spec with ⟨hp0, hsz, hma, hran⟩
  have hpos : 1 ≤ e.toRTree.size := by rw [hsz]; exact e.size_pos
  have hv : e.toRTree.IsValid := by simp [RTree.IsValid, RTree.rank, hp0]
  have hrk : e.toRTree.rank ≤ 2 + 1 := by simp [RTree.rank, hp0]
  rcases treeBiSectionDeriv_spec 2 (by omega) binArity e.toRTree hv hpos hma hrk hran with
    ⟨hval, hev, hlc, hwb, _, hsub_rk, hlab, hdep⟩
  set D := treeBiSectionDeriv 2 e.toRTree
  set G := compactDerivToCNFTSLP D hval
  rcases compactDerivToCNFTSLP_spec D hval with ⟨hGev, hGlen, _, hGdep, hGslot, hGrk⟩
  have hGrk3 : ∀ i < G.rules.length, G.ruleRank i ≤ 3 := by
    intro i hi
    rcases hGrk i hi with ⟨s, hs, hrks, _⟩
    rw [hrks]; exact hsub_rk s hs
  have hGbin : BinaryTyped G := by
    intro i sym a hrule
    have hi : i < G.rules.length := (List.getElem?_eq_some_iff.mp hrule).1
    rcases hGrk i hi with ⟨s, hs, _, hevs⟩
    have hev_t := (G.evalRule_term hrule).1
    -- `s` must be `.leaf (.term sym a)` since `G.ruleDepth i = 0`, and `s.labels ⊆ D.labels`!
    have hs_lab : ∀ u : FullBinTree (DerivLabel (BinSym Leaf Op)), IsValidDeriv u →
        u.labels ⊆ e.toRTree.labels.image (fun f => DerivLabel.term f (binArity f)) ∪
          (Finset.range 3).image DerivLabel.slot →
        (evalDeriv u).IsRanked binArity := by
      intro u; induction u with
      | leaf lbl =>
        intro hvu hlu
        cases lbl with
        | slot _ => exact hvu.elim
        | term f k =>
          have hm := hlu (show DerivLabel.term f k ∈ (FullBinTree.leaf (.term f k)).labels by
            simp [FullBinTree.labels])
          simp only [Finset.mem_union, Finset.mem_image] at hm
          rcases hm with ⟨f', _, heq⟩ | ⟨_, _, heq⟩
          · injection heq with h1 h2; subst h1; subst h2
            have hrl : ∀ m : Nat, RTree.IsRanked.IsRankedList binArity
                ((List.range m).map RTree.param : List (RTree (BinSym Leaf Op))) := by
              intro m; induction m with
              | zero => trivial
              | succ j ihj =>
                have happ : ∀ xs ys : List (RTree (BinSym Leaf Op)),
                    RTree.IsRanked.IsRankedList binArity (xs ++ ys) ↔
                      RTree.IsRanked.IsRankedList binArity xs ∧
                      RTree.IsRanked.IsRankedList binArity ys := by
                  intro xs ys; induction xs with
                  | nil => simp [RTree.IsRanked.IsRankedList]
                  | cons x xs ihx => simp [RTree.IsRanked.IsRankedList, ihx, and_assoc]
                simp [List.range_succ, happ, ihj, RTree.IsRanked.IsRankedList, RTree.IsRanked]
            exact ⟨by simp, hrl (binArity f')⟩
          · cases heq
      | branch lbl l r' ihl ihr =>
        intro hvu hlu
        cases lbl with
        | term _ _ => exact hvu.elim
        | slot sl =>
          have hl := ihl hvu.1 (Finset.Subset.trans (by intro x hx; simp [FullBinTree.labels, hx]) hlu)
          have hr' := ihr hvu.2.1 (Finset.Subset.trans (by intro x hx; simp [FullBinTree.labels, hx]) hlu)
          exact RTree.isRanked_composeAt binArity hl hr'
    have hvs : IsValidDeriv s := by
      have hgo : ∀ u : FullBinTree (DerivLabel (BinSym Leaf Op)), IsValidDeriv u →
          ∀ v ∈ u.subtrees, IsValidDeriv v := by
        intro u; induction u with
        | leaf _ => intro h v hv; simp [FullBinTree.subtrees] at hv; subst hv; exact h
        | branch lbl l r' ihl ihr =>
          intro h v hv
          simp only [FullBinTree.subtrees, Finset.mem_insert, Finset.mem_union] at hv
          rcases hv with rfl | h1 | h2
          · exact h
          · exact ihl (by cases lbl <;> [exact h.elim; exact h.1]) v h1
          · exact ihr (by cases lbl <;> [exact h.elim; exact h.2.1]) v h2
      exact hgo D hval s hs
    have hran_s := hs_lab s hvs (Finset.Subset.trans (FullBinTree.labels_subset_of_mem_subtrees hs) hlab)
    rw [← hevs, hev_t] at hran_s
    simpa [RTree.IsRanked] using hran_s.1
  have hGstart0 : G.ruleRank G.start = 0 := by
    rcases hGrk G.start G.start_lt with ⟨s, _, hrks, hevs⟩
    have : evalDeriv s = e.toRTree := by rw [← hevs]; exact hGev.trans hev
    rw [hrks, this]; simp [RTree.rank, hp0]
  set M := cnfToMonadic G
  rcases cnfToMonadic_spec dflt G hGslot hGbin hGrk3 hGstart0 with
    ⟨hMwf, hMev, hMlen, hMdep⟩
  have hGdep_le : G.depth ≤ 12 * (Nat.log 2 e.size + 1) + 1 := by
    have hle2 : e.toRTree.rank ≤ 2 := by simp [RTree.rank, hp0]
    simp only [hle2, ↓reduceIte] at hdep
    rw [hGdep, ← hsz]
    exact depth_le_of_geom_shrink (M := 7) (s := 6) (by omega) hpos two_mul_seven_pow_six
      (geom_shrink_half_of_succ_half (M := 7) (by omega) hdep)
  have hGlen_prod : G.rules.length * Nat.log 2 e.size ≤
      258 * (2 * Nat.log 2 (e.toRTree.labels.card + 3) + 6) * e.size := by
    set alph := e.toRTree.labels.image (fun f => DerivLabel.term f (binArity f)) ∪
        (Finset.range 3).image DerivLabel.slot
    have hcard_alph : alph.card ≤ e.toRTree.labels.card + 3 := by
      calc
        alph.card ≤ (e.toRTree.labels.image (fun f => DerivLabel.term f (binArity f))).card +
            ((Finset.range 3).image DerivLabel.slot).card := Finset.card_union_le _ _
        _ ≤ e.toRTree.labels.card + (Finset.range 3).card :=
            Nat.add_le_add Finset.card_image_le Finset.card_image_le
        _ = e.toRTree.labels.card + 3 := by simp
    have hthm10 := (ghjl15_theorem10_beta_one_seventh alph D hlab hwb).2
    rw [hlc, hsz] at hthm10
    rw [hGlen]
    have hlog_mono : Nat.log 2 alph.card ≤ Nat.log 2 (e.toRTree.labels.card + 3) :=
      Nat.log_mono_right hcard_alph
    exact le_trans hthm10 (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 258 (by omega)))
  have hMdep' : M.depth ≤ 4 * G.depth := hMdep
  refine ⟨M, hMwf, BinExpr.toRTree_injective (by rw [hMev, hGev, hev]), by omega, ?_⟩
  calc
    M.rules.length * Nat.log 2 e.size
        ≤ (4 * G.rules.length) * Nat.log 2 e.size := Nat.mul_le_mul_right _ hMlen
    _ = 4 * (G.rules.length * Nat.log 2 e.size) := by ring
    _ ≤ 4 * (258 * (2 * Nat.log 2 (e.toRTree.labels.card + 3) + 6) * e.size) :=
        Nat.mul_le_mul_left 4 hGlen_prod
    _ = 1032 * (2 * Nat.log 2 (e.toRTree.labels.card + 3) + 6) * e.size := by ring

/-! ## Section 2: Noncommutative Arithmetic Circuits and `Lemma 22` -/

/-- Binary arithmetic semiring operations `{+, ·}`. -/
inductive ArithOp where
  | add
  | mul
  deriving DecidableEq, Repr

/-- Leaf symbols `{0, 1, y_0, ..., y_{m - 1}}` for noncommutative arithmetic formulas in `m`
variables. -/
inductive ArithLeaf (m : Nat) where
  | zero
  | one
  | var (i : Fin m)
  deriving DecidableEq, Repr

/-- Noncommutative arithmetic formula over `m` variables. -/
abbrev NCArithFormula (m : Nat) := BinExpr (ArithLeaf m) ArithOp

/-- Evaluate a `BinExpr (ArithLeaf m) ArithOp` (i.e. `NCArithFormula m`) in any (not necessarily
commutative) semiring `[Semiring S]`. -/
def BinExpr.evalSemiring {m : Nat} {S : Type} [Semiring S] (env : Fin m → S) :
    BinExpr (ArithLeaf m) ArithOp → S
  | .leaf .zero => 0
  | .leaf .one => 1
  | .leaf (.var i) => env i
  | .bin .add l r => l.evalSemiring env + r.evalSemiring env
  | .bin .mul l r => l.evalSemiring env * r.evalSemiring env

/-- Evaluate a `NCArithFormula m` in any (not necessarily commutative) semiring `[Semiring S]`. -/
abbrev NCArithFormula.eval {m : Nat} {S : Type} [Semiring S] (env : Fin m → S)
    (F : NCArithFormula m) : S :=
  F.evalSemiring env

/-- Evaluate a one-hole arithmetic context `BinCtx (ArithLeaf m) ArithOp` at hole value `x : S`. -/
def BinCtx.evalSemiring {m : Nat} {S : Type} [Semiring S] (env : Fin m → S) :
    BinCtx (ArithLeaf m) ArithOp → S → S
  | .hole, x => x
  | .binL .add l r, x => l.evalSemiring env x + r.evalSemiring env
  | .binL .mul l r, x => l.evalSemiring env x * r.evalSemiring env
  | .binR .add l r, x => l.evalSemiring env + r.evalSemiring env x
  | .binR .mul l r, x => l.evalSemiring env * r.evalSemiring env x

/-- `BinCtx.evalSemiring` commutes with `BinCtx.fill` and `BinCtx.comp`. -/
theorem BinCtx.evalSemiring_fill {m : Nat} {S : Type} [Semiring S] (env : Fin m → S)
    (c : BinCtx (ArithLeaf m) ArithOp) (e : NCArithFormula m) :
    c.evalSemiring env (e.evalSemiring env) = (c.fill e).evalSemiring env := by
  induction c with
  | hole => rfl
  | binL f l r ih => cases f <;> simp [BinCtx.evalSemiring, BinCtx.fill, BinExpr.evalSemiring, ih]
  | binR f l r ih => cases f <;> simp [BinCtx.evalSemiring, BinCtx.fill, BinExpr.evalSemiring, ih]

/-- `BinCtx.evalSemiring` commutes with `BinCtx.comp`. -/
theorem BinCtx.evalSemiring_comp {m : Nat} {S : Type} [Semiring S] (env : Fin m → S)
    (c₁ c₂ : BinCtx (ArithLeaf m) ArithOp) (x : S) :
    (c₁.comp c₂).evalSemiring env x = c₁.evalSemiring env (c₂.evalSemiring env x) := by
  induction c₁ with
  | hole => rfl
  | binL f l r ih => cases f <;> simp [BinCtx.evalSemiring, BinCtx.comp, ih]
  | binR f l r ih => cases f <;> simp [BinCtx.evalSemiring, BinCtx.comp, ih]

/-- Gate of a noncommutative arithmetic circuit (DAG) over `m` variables. -/
inductive CircuitGate (m : Nat) where
  | zero
  | one
  | var (i : Fin m)
  | add (l r : Nat)
  | mul (l r : Nat)
  deriving DecidableEq, Repr

/-- Acyclicity predicate for gate `g` at index `i`. -/
def CircuitGate.ValidBelow {m : Nat} (i : Nat) : CircuitGate m → Prop
  | .zero | .one | .var _ => True
  | .add l r | .mul l r => l < i ∧ r < i

/-- Fuel-bounded structural gate evaluation over any `[Semiring S]`. -/
def circuitEvalFuel {m : Nat} {S : Type} [Semiring S] (env : Fin m → S)
    (gates : List (CircuitGate m)) : Nat → Nat → S
  | 0, _ => 0
  | fuel + 1, i =>
    match gates[i]? with
    | some .zero => 0
    | some .one => 1
    | some (.var v) => env v
    | some (.add l r) => circuitEvalFuel env gates fuel l + circuitEvalFuel env gates fuel r
    | some (.mul l r) => circuitEvalFuel env gates fuel l * circuitEvalFuel env gates fuel r
    | none => 0

/-- Fuel-bounded structural gate depth. -/
def circuitDepthFuel {m : Nat} (gates : List (CircuitGate m)) : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, i =>
    match gates[i]? with
    | some .zero | some .one | some (.var _) | none => 0
    | some (.add l r) | some (.mul l r) =>
      max (circuitDepthFuel gates fuel l) (circuitDepthFuel gates fuel r) + 1

/-- Noncommutative arithmetic circuit (topologically ordered acyclic DAG) over `m` variables. -/
structure NCArithCircuit (m : Nat) where
  -- Topologically ordered gate list (`gates[i]` only references indices `< i`).
  gates : List (CircuitGate m)
  -- Index of the output gate.
  out : Nat
  -- Output gate lies in bounds.
  out_lt : out < gates.length
  -- Every gate references strictly earlier gates.
  wf : ∀ {i : Nat} {g : CircuitGate m}, gates[i]? = some g → g.ValidBelow i

/-- Circuit size (number of gates). -/
def NCArithCircuit.size {m : Nat} (C : NCArithCircuit m) : Nat := C.gates.length

/-- Circuit depth (longest root-to-leaf path). -/
def NCArithCircuit.depth {m : Nat} (C : NCArithCircuit m) : Nat :=
  circuitDepthFuel C.gates (C.out + 1) C.out

/-- Evaluate `C` over any `[Semiring S]` and variable assignment `env : Fin m → S`. -/
def NCArithCircuit.eval {m : Nat} {S : Type} [Semiring S] (env : Fin m → S)
    (C : NCArithCircuit m) : S :=
  circuitEvalFuel env C.gates (C.out + 1) C.out

/-- Fuel-sufficiency and append-stability of `circuitEvalFuel` and `circuitDepthFuel`. -/
theorem circuitFuel_stable {m : Nat} {S : Type} [Semiring S] (env : Fin m → S)
    (gates ext : List (CircuitGate m))
    (hwf : ∀ {i : Nat} {g : CircuitGate m}, gates[i]? = some g → g.ValidBelow i) :
    ∀ i f₁ f₂, i < gates.length → i < f₁ → i < f₂ →
      circuitEvalFuel env (gates ++ ext) f₁ i = circuitEvalFuel env gates f₂ i ∧
      circuitDepthFuel (gates ++ ext) f₁ i = circuitDepthFuel gates f₂ i := by
  intro i
  induction i using Nat.strong_induction_on with
  | h k ih =>
    intro f₁ f₂ hk hf₁ hf₂
    cases f₁ with
    | zero => omega
    | succ m₁ =>
      cases f₂ with
      | zero => omega
      | succ m₂ =>
        have hget : (gates ++ ext)[k]? = gates[k]? := List.getElem?_append_left hk
        simp only [circuitEvalFuel, circuitDepthFuel, hget]
        cases hg : gates[k]? with
        | none => exact ⟨rfl, rfl⟩
        | some gate =>
          cases gate with
          | zero => exact ⟨rfl, rfl⟩
          | one => exact ⟨rfl, rfl⟩
          | var _ => exact ⟨rfl, rfl⟩
          | add l r =>
            rcases hwf hg with ⟨hl, hr⟩
            rcases ih l hl m₁ m₂ (by omega) (by omega) (by omega) with ⟨h1l, h2l⟩
            rcases ih r hr m₁ m₂ (by omega) (by omega) (by omega) with ⟨h1r, h2r⟩
            dsimp only
            exact ⟨by rw [h1l, h1r], by rw [h2l, h2r]⟩
          | mul l r =>
            rcases hwf hg with ⟨hl, hr⟩
            rcases ih l hl m₁ m₂ (by omega) (by omega) (by omega) with ⟨h1l, h2l⟩
            rcases ih r hr m₁ m₂ (by omega) (by omega) (by omega) with ⟨h1r, h2r⟩
            dsimp only
            exact ⟨by rw [h1l, h1r], by rw [h2l, h2r]⟩

/-- Circuit wiring summary per monadic nonterminal: either one gate `g0` (rank `0`) or three
affine-bilinear coefficient gates `(g0, g1, g2)` (rank `1`, representing `g0 + g1 * x * g2`). -/
inductive WireInfo where
  | w0 (g0 : Nat)
  | w1 (g0 g1 g2 : Nat)
  deriving DecidableEq, Repr

/-- Compile a `MonadicRule (ArithLeaf m) ArithOp` list into a topologically ordered `CircuitGate m`
table plus `WireInfo` per nonterminal (GHJL15 Lemma 22). -/
def monadicToCircuitGo {m : Nat} :
    List (MonadicRule (ArithLeaf m) ArithOp) → List (CircuitGate m) → List WireInfo →
    List (CircuitGate m) × List WireInfo
  | [], gates, wires => (gates, wires)
  | .leaf .zero :: rest, gates, wires =>
    monadicToCircuitGo rest (gates ++ [.zero]) (wires ++ [.w0 gates.length])
  | .leaf .one :: rest, gates, wires =>
    monadicToCircuitGo rest (gates ++ [.one]) (wires ++ [.w0 gates.length])
  | .leaf (.var v) :: rest, gates, wires =>
    monadicToCircuitGo rest (gates ++ [.var v]) (wires ++ [.w0 gates.length])
  | .bin0 .add b c :: rest, gates, wires =>
    let gb := match wires.getD b (.w0 0) with | .w0 g => g | .w1 g _ _ => g
    let gc := match wires.getD c (.w0 0) with | .w0 g => g | .w1 g _ _ => g
    monadicToCircuitGo rest (gates ++ [.add gb gc]) (wires ++ [.w0 gates.length])
  | .bin0 .mul b c :: rest, gates, wires =>
    let gb := match wires.getD b (.w0 0) with | .w0 g => g | .w1 g _ _ => g
    let gc := match wires.getD c (.w0 0) with | .w0 g => g | .w1 g _ _ => g
    monadicToCircuitGo rest (gates ++ [.mul gb gc]) (wires ++ [.w0 gates.length])
  | .apply0 b c :: rest, gates, wires =>
    let (b0, b1, b2) := match wires.getD b (.w1 0 0 0) with
      | .w1 x0 x1 x2 => (x0, x1, x2) | .w0 x0 => (x0, x0, x0)
    let gc := match wires.getD c (.w0 0) with | .w0 g => g | .w1 g _ _ => g
    let h1 := gates.length
    let h2 := gates.length + 1
    let a0 := gates.length + 2
    monadicToCircuitGo rest (gates ++ [.mul b1 gc, .mul h1 b2, .add b0 h2]) (wires ++ [.w0 a0])
  | .id1 :: rest, gates, wires =>
    let gz := gates.length
    let go := gates.length + 1
    monadicToCircuitGo rest (gates ++ [.zero, .one]) (wires ++ [.w1 gz go go])
  | .copy1 b :: rest, gates, wires =>
    monadicToCircuitGo rest gates (wires ++ [wires.getD b (.w1 0 0 0)])
  | .binL1 .add c :: rest, gates, wires =>
    let gc := match wires.getD c (.w0 0) with | .w0 g => g | .w1 g _ _ => g
    let go := gates.length
    monadicToCircuitGo rest (gates ++ [.one]) (wires ++ [.w1 gc go go])
  | .binR1 .add b :: rest, gates, wires =>
    let gb := match wires.getD b (.w0 0) with | .w0 g => g | .w1 g _ _ => g
    let go := gates.length
    monadicToCircuitGo rest (gates ++ [.one]) (wires ++ [.w1 gb go go])
  | .binL1 .mul c :: rest, gates, wires =>
    let gc := match wires.getD c (.w0 0) with | .w0 g => g | .w1 g _ _ => g
    let gz := gates.length
    let go := gates.length + 1
    monadicToCircuitGo rest (gates ++ [.zero, .one]) (wires ++ [.w1 gz go gc])
  | .binR1 .mul b :: rest, gates, wires =>
    let gb := match wires.getD b (.w0 0) with | .w0 g => g | .w1 g _ _ => g
    let gz := gates.length
    let go := gates.length + 1
    monadicToCircuitGo rest (gates ++ [.zero, .one]) (wires ++ [.w1 gz gb go])
  | .comp1 b c :: rest, gates, wires =>
    let (b0, b1, b2) := match wires.getD b (.w1 0 0 0) with
      | .w1 x0 x1 x2 => (x0, x1, x2) | .w0 x0 => (x0, x0, x0)
    let (c0, c1, c2) := match wires.getD c (.w1 0 0 0) with
      | .w1 x0 x1 x2 => (x0, x1, x2) | .w0 x0 => (x0, x0, x0)
    let h1 := gates.length
    let h2 := gates.length + 1
    let a0 := gates.length + 2
    let a1 := gates.length + 3
    let a2 := gates.length + 4
    monadicToCircuitGo rest
      (gates ++ [.mul b1 c0, .mul h1 b2, .add b0 h2, .mul b1 c1, .mul c2 b2])
      (wires ++ [.w1 a0 a1 a2])

/-- Executable raw circuit builder from a `MonadicTSLP (ArithLeaf m) ArithOp`: returns `(gates, out)`. -/
def monadicToCircuitRaw {m : Nat} (M : MonadicTSLP (ArithLeaf m) ArithOp) :
    List (CircuitGate m) × Nat :=
  let res := monadicToCircuitGo M.rules [] []
  let out := match res.2.getD M.start (.w0 0) with | .w0 g => g | .w1 g _ _ => g
  (res.1, out)

/-- Helper: gate acyclicity when appending a short batch `ext` whose gates are valid at their
positions. -/
theorem gatesWF_append {m : Nat} {gates ext : List (CircuitGate m)}
    (hwf : ∀ {i : Nat} {g : CircuitGate m}, gates[i]? = some g → g.ValidBelow i)
    (hext : ∀ {j : Nat} {g : CircuitGate m}, ext[j]? = some g → g.ValidBelow (gates.length + j)) :
    ∀ {i : Nat} {g : CircuitGate m}, (gates ++ ext)[i]? = some g → g.ValidBelow i := by
  intro i g hg
  by_cases hlt : i < gates.length
  · rw [List.getElem?_append_left hlt] at hg; exact hwf hg
  · rw [List.getElem?_append_right (by omega)] at hg
    have := hext hg
    rwa [show gates.length + (i - gates.length) = i by omega] at this

/-- **GHJL15 Lemma 22** (`lemma-TSLP-circuit`): from any well-formed monadic TSLP `M` over
`{+, ·, 0, 1, y_0, ..., y_{m - 1}}`, `monadicToCircuitRaw M` yields a universal arithmetic circuit
`C : NCArithCircuit m` (independent of the target semiring `S` and assignment `env`) with
`C.size ≤ 5 * M.rules.length`, `C.depth ≤ 3 * M.depth`, and exact equivalence
`C.eval env = (M.eval .zero).eval env` over EVERY `[Semiring S]` and EVERY `env : Fin m → S`. -/
theorem ghjl15_lemma22_monadic_tslp_to_circuit {m : Nat}
    (M : MonadicTSLP (ArithLeaf m) ArithOp) (hM : M.WellFormed) :
    ∃ C : NCArithCircuit m,
      C.gates = (monadicToCircuitRaw M).1 ∧
      C.out = (monadicToCircuitRaw M).2 ∧
      C.size ≤ 5 * M.rules.length ∧
      C.depth ≤ 3 * M.depth ∧
      (∀ (S : Type) [Semiring S] (env : Fin m → S), C.eval env = (M.eval .zero).evalSemiring env) := by
  rcases hM with ⟨hMwf, hMst_lt, rStart, hrStart, hStart0⟩
  -- Semantic invariant relating `wires[i]` to `monEval0`/`monEval1` over EVERY semiring `S`.
  let WireOK (gates : List (CircuitGate m)) (i : Nat) (w : WireInfo) : Prop :=
    (∀ r, M.rules[i]? = some r → r.rank = 0 →
      ∃ g0, w = .w0 g0 ∧ g0 < gates.length ∧
        circuitDepthFuel gates (g0 + 1) g0 ≤ 3 * monDepth M.rules i ∧
        ∀ (S : Type) [Semiring S] (env : Fin m → S),
          circuitEvalFuel env gates (g0 + 1) g0 = (monEval0 .zero M.rules i).evalSemiring env) ∧
    (∀ r, M.rules[i]? = some r → r.rank = 1 →
      ∃ g0 g1 g2, w = .w1 g0 g1 g2 ∧
        g0 < gates.length ∧ g1 < gates.length ∧ g2 < gates.length ∧
        circuitDepthFuel gates (g0 + 1) g0 ≤ 3 * monDepth M.rules i ∧
        circuitDepthFuel gates (g1 + 1) g1 ≤ 3 * monDepth M.rules i ∧
        circuitDepthFuel gates (g2 + 1) g2 ≤ 3 * monDepth M.rules i ∧
        ∀ (S : Type) [Semiring S] (env : Fin m → S) (x : S),
          (monEval1 .zero M.rules i).evalSemiring env x =
            circuitEvalFuel env gates (g0 + 1) g0 +
            circuitEvalFuel env gates (g1 + 1) g1 * x * circuitEvalFuel env gates (g2 + 1) g2)
  have hlift_wire : ∀ {gates ext : List (CircuitGate m)} {i : Nat} {w : WireInfo},
      (∀ {k : Nat} {g : CircuitGate m}, gates[k]? = some g → g.ValidBelow k) →
      WireOK gates i w → WireOK (gates ++ ext) i w := by
    intro gates ext i w hwf ⟨h0, h1⟩
    refine ⟨fun r hr hrk => ?_, fun r hr hrk => ?_⟩
    · rcases h0 r hr hrk with ⟨g0, rfl, hlt, hdep, hev⟩
      refine ⟨g0, rfl, by simp; omega, ?_, fun S inst env => ?_⟩
      · have hs := (circuitFuel_stable (S := Nat) (fun _ => 0) gates ext hwf g0 (g0 + 1) (g0 + 1)
          hlt (by omega) (by omega)).2
        rw [hs]; exact hdep
      · rw [(circuitFuel_stable env gates ext hwf g0 (g0 + 1) (g0 + 1) hlt (by omega) (by omega)).1]
        exact hev S env
    · rcases h1 r hr hrk with ⟨g0, g1, g2, rfl, hlt0, hlt1, hlt2, hd0, hd1, hd2, hev⟩
      have hs0 := (circuitFuel_stable (S := Nat) (fun _ => 0) gates ext hwf g0 (g0 + 1) (g0 + 1)
        hlt0 (by omega) (by omega)).2
      have hs1 := (circuitFuel_stable (S := Nat) (fun _ => 0) gates ext hwf g1 (g1 + 1) (g1 + 1)
        hlt1 (by omega) (by omega)).2
      have hs2 := (circuitFuel_stable (S := Nat) (fun _ => 0) gates ext hwf g2 (g2 + 1) (g2 + 1)
        hlt2 (by omega) (by omega)).2
      refine ⟨g0, g1, g2, rfl, by simp; omega, by simp; omega, by simp; omega,
        by rw [hs0]; exact hd0, by rw [hs1]; exact hd1, by rw [hs2]; exact hd2,
        fun S inst env x => ?_⟩
      rw [(circuitFuel_stable env gates ext hwf g0 (g0 + 1) (g0 + 1) hlt0 (by omega) (by omega)).1,
        (circuitFuel_stable env gates ext hwf g1 (g1 + 1) (g1 + 1) hlt1 (by omega) (by omega)).1,
        (circuitFuel_stable env gates ext hwf g2 (g2 + 1) (g2 + 1) hlt2 (by omega) (by omega)).1]
      exact hev S env x
  have hgo_inv : ∀ (pref suf : List (MonadicRule (ArithLeaf m) ArithOp)),
      pref ++ suf = M.rules →
      ∀ (gates : List (CircuitGate m)) (wires : List WireInfo),
      wires.length = pref.length →
      (∀ {k : Nat} {g : CircuitGate m}, gates[k]? = some g → g.ValidBelow k) →
      (∀ i < pref.length, WireOK gates i (wires.getD i (.w0 0))) →
      let res := monadicToCircuitGo suf gates wires
      res.2.length = M.rules.length ∧
      res.1.length ≤ gates.length + 5 * suf.length ∧
      (∀ {k : Nat} {g : CircuitGate m}, res.1[k]? = some g → g.ValidBelow k) ∧
      (∀ i < M.rules.length, WireOK res.1 i (res.2.getD i (.w0 0))) := by
    intro pref suf
    induction suf generalizing pref with
    | nil =>
      intro hcat gates wires hwlen hwf hmap
      rw [List.append_nil] at hcat; subst hcat
      exact ⟨hwlen, by simp [monadicToCircuitGo], hwf, hmap⟩
    | cons rule rest ih =>
      intro hcat gates wires hwlen hwf hmap
      have hpos : pref.length < M.rules.length := by rw [← hcat]; simp
      have hget : M.rules[pref.length]? = some rule := by
        rw [← hcat, List.getElem?_append_right (Nat.le_refl _)]; simp
      have hcat' : (pref ++ [rule]) ++ rest = M.rules := by simpa [List.append_assoc] using hcat
      have hwf_rule := hMwf hget
      have step_rec : ∀ (ext : List (CircuitGate m)) (wNew : WireInfo),
          ext.length ≤ 5 →
          (∀ {j : Nat} {g : CircuitGate m}, ext[j]? = some g → g.ValidBelow (gates.length + j)) →
          WireOK (gates ++ ext) pref.length wNew →
          let res := monadicToCircuitGo rest (gates ++ ext) (wires ++ [wNew])
          res.2.length = M.rules.length ∧
          res.1.length ≤ gates.length + 5 * (rule :: rest).length ∧
          (∀ {k : Nat} {g : CircuitGate m}, res.1[k]? = some g → g.ValidBelow k) ∧
          (∀ i < M.rules.length, WireOK res.1 i (res.2.getD i (.w0 0))) := by
        intro ext wNew hex_le hext_wf hwNew
        have hwf' : ∀ {k : Nat} {g : CircuitGate m}, (gates ++ ext)[k]? = some g → g.ValidBelow k :=
          gatesWF_append hwf hext_wf
        have hmap' : ∀ i < (pref ++ [rule]).length,
            WireOK (gates ++ ext) i ((wires ++ [wNew]).getD i (.w0 0)) := by
          intro i hi
          simp only [List.length_append, List.length_singleton] at hi
          by_cases hlt : i < pref.length
          · have hgd : (wires ++ [wNew]).getD i (.w0 0) = wires.getD i (.w0 0) := by
              simp [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega : i < wires.length)]
            rw [hgd]; exact hlift_wire hwf (hmap i hlt)
          · have hieq : i = pref.length := by omega
            subst hieq
            have hgd : (wires ++ [wNew]).getD pref.length (.w0 0) = wNew := by
              simp [List.getD_eq_getElem?_getD, hwlen]
            rw [hgd]; exact hwNew
        have hrec := ih (pref ++ [rule]) hcat' (gates ++ ext) (wires ++ [wNew]) (by simp [hwlen])
          hwf' hmap'
        refine ⟨hrec.1, ?_, hrec.2.2.1, hrec.2.2.2⟩
        have hlen' : (gates ++ ext).length = gates.length + ext.length := by simp
        simp only [List.length_cons]
        have := hrec.2.1; omega
      -- Helper to extract rank-0 wire from `hmap`
      have getW0 : ∀ {idx : Nat}, idx < pref.length →
          (∃ r, M.rules[idx]? = some r ∧ r.rank = 0) →
          ∃ g0, wires.getD idx (.w0 0) = .w0 g0 ∧ g0 < gates.length ∧
            circuitDepthFuel gates (g0 + 1) g0 ≤ 3 * monDepth M.rules idx ∧
            ∀ (S : Type) [Semiring S] (env : Fin m → S),
              circuitEvalFuel env gates (g0 + 1) g0 = (monEval0 .zero M.rules idx).evalSemiring env := by
        intro idx hlt ⟨r, hr, hrk⟩; exact (hmap idx hlt).1 r hr hrk
      -- Helper to extract rank-1 wire from `hmap`
      have getW1 : ∀ {idx : Nat}, idx < pref.length →
          (∃ r, M.rules[idx]? = some r ∧ r.rank = 1) →
          ∃ g0 g1 g2, wires.getD idx (.w0 0) = .w1 g0 g1 g2 ∧
            g0 < gates.length ∧ g1 < gates.length ∧ g2 < gates.length ∧
            circuitDepthFuel gates (g0 + 1) g0 ≤ 3 * monDepth M.rules idx ∧
            circuitDepthFuel gates (g1 + 1) g1 ≤ 3 * monDepth M.rules idx ∧
            circuitDepthFuel gates (g2 + 1) g2 ≤ 3 * monDepth M.rules idx ∧
            ∀ (S : Type) [Semiring S] (env : Fin m → S) (x : S),
              (monEval1 .zero M.rules idx).evalSemiring env x =
                circuitEvalFuel env gates (g0 + 1) g0 +
                circuitEvalFuel env gates (g1 + 1) g1 * x * circuitEvalFuel env gates (g2 + 1) g2 := by
        intro idx hlt ⟨r, hr, hrk⟩; exact (hmap idx hlt).2 r hr hrk
      cases rule with
      | leaf lf =>
        cases lf with
        | zero =>
          simp only [monadicToCircuitGo]
          apply step_rec [.zero] (.w0 gates.length) (by simp)
            (fun {j} {g} hg => by
              have hj0 : j = 0 := by rcases List.getElem?_eq_some_iff.mp hg with ⟨h, _⟩; simp at h; omega
              subst hj0; simp at hg; subst hg; trivial)
          have hg0 : (gates ++ [.zero])[gates.length]? = some .zero := by simp
          refine ⟨fun r hr _ => ⟨gates.length, rfl, by simp,
              by rw [circuitDepthFuel, hg0]; dsimp only; omega, fun S _ env => by
                rw [circuitEvalFuel, hg0]; dsimp only
                simp [monEval0, monEval0Fuel, hget, BinExpr.evalSemiring]⟩,
            fun r hr hrk => by rw [hget] at hr; injection hr with hr; subst hr; simp [MonadicRule.rank] at hrk⟩
        | one =>
          simp only [monadicToCircuitGo]
          apply step_rec [.one] (.w0 gates.length) (by simp)
            (fun {j} {g} hg => by
              have hj0 : j = 0 := by rcases List.getElem?_eq_some_iff.mp hg with ⟨h, _⟩; simp at h; omega
              subst hj0; simp at hg; subst hg; trivial)
          have hg0 : (gates ++ [.one])[gates.length]? = some .one := by simp
          refine ⟨fun r hr _ => ⟨gates.length, rfl, by simp,
              by rw [circuitDepthFuel, hg0]; dsimp only; omega, fun S _ env => by
                rw [circuitEvalFuel, hg0]; dsimp only
                simp [monEval0, monEval0Fuel, hget, BinExpr.evalSemiring]⟩,
            fun r hr hrk => by rw [hget] at hr; injection hr with hr; subst hr; simp [MonadicRule.rank] at hrk⟩
        | var v =>
          simp only [monadicToCircuitGo]
          apply step_rec [.var v] (.w0 gates.length) (by simp)
            (fun {j} {g} hg => by
              have hj0 : j = 0 := by rcases List.getElem?_eq_some_iff.mp hg with ⟨h, _⟩; simp at h; omega
              subst hj0; simp at hg; subst hg; trivial)
          have hg0 : (gates ++ [.var v])[gates.length]? = some (.var v) := by simp
          refine ⟨fun r hr _ => ⟨gates.length, rfl, by simp,
              by rw [circuitDepthFuel, hg0]; dsimp only; omega, fun S _ env => by
                rw [circuitEvalFuel, hg0]; dsimp only
                simp [monEval0, monEval0Fuel, hget, BinExpr.evalSemiring]⟩,
            fun r hr hrk => by rw [hget] at hr; injection hr with hr; subst hr; simp [MonadicRule.rank] at hrk⟩
      | bin0 op b c =>
        rcases hwf_rule with ⟨hb, hc, hrb, hrc⟩
        rcases getW0 hb hrb with ⟨gb, hwb, hgb_lt, hdb, hevb⟩
        rcases getW0 hc hrc with ⟨gc, hwc, hgc_lt, hdc, hevc⟩
        have hst_b := monFuel_stable (dflt := .zero) M.rules [] hMwf b pref.length (b + 1)
          (lt_trans hb hpos) (by omega) (by omega)
        have hst_c := monFuel_stable (dflt := .zero) M.rules [] hMwf c pref.length (c + 1)
          (lt_trans hc hpos) (by omega) (by omega)
        simp only [List.append_nil] at hst_b hst_c
        have hdep_cur : monDepth M.rules pref.length = max (monDepth M.rules b) (monDepth M.rules c) + 1 := by
          simp only [monDepth, monDepthFuel, hget, hst_b.2.2, hst_c.2.2]
        cases op with
        | add =>
          simp only [monadicToCircuitGo, hwb, hwc]
          apply step_rec [.add gb gc] (.w0 gates.length) (by simp)
            (fun {j} {g} hg => by
              have hj0 : j = 0 := by rcases List.getElem?_eq_some_iff.mp hg with ⟨h, _⟩; simp at h; omega
              subst hj0; simp at hg; subst hg; exact ⟨by omega, by omega⟩)
          have hg0 : (gates ++ [.add gb gc])[gates.length]? = some (.add gb gc) := by simp
          refine ⟨fun r hr _ => ⟨gates.length, rfl, by simp, ?_, fun S _ env => ?_⟩,
            fun r hr hrk => by rw [hget] at hr; injection hr with hr; subst hr; simp [MonadicRule.rank] at hrk⟩
          · have hsb := (circuitFuel_stable (S := Nat) (fun _ => 0) gates [.add gb gc] hwf gb
              gates.length (gb + 1) hgb_lt (by omega) (by omega)).2
            have hsc := (circuitFuel_stable (S := Nat) (fun _ => 0) gates [.add gb gc] hwf gc
              gates.length (gc + 1) hgc_lt (by omega) (by omega)).2
            rw [circuitDepthFuel, hg0]; dsimp only
            rw [hsb, hsc, hdep_cur]; omega
          · have hsb := (circuitFuel_stable env gates [.add gb gc] hwf gb gates.length (gb + 1)
              hgb_lt (by omega) (by omega)).1
            have hsc := (circuitFuel_stable env gates [.add gb gc] hwf gc gates.length (gc + 1)
              hgc_lt (by omega) (by omega)).1
            rw [circuitEvalFuel, hg0]; dsimp only
            rw [hsb, hsc, hevb S env, hevc S env]
            have hev_cur : monEval0 .zero M.rules pref.length =
                .bin .add (monEval0 .zero M.rules b) (monEval0 .zero M.rules c) := by
              rw [monEval0, monEval0Fuel, hget]; dsimp only; rw [hst_b.1, hst_c.1]; rfl
            rw [hev_cur]; rfl
        | mul =>
          simp only [monadicToCircuitGo, hwb, hwc]
          apply step_rec [.mul gb gc] (.w0 gates.length) (by simp)
            (fun {j} {g} hg => by
              have hj0 : j = 0 := by rcases List.getElem?_eq_some_iff.mp hg with ⟨h, _⟩; simp at h; omega
              subst hj0; simp at hg; subst hg; exact ⟨by omega, by omega⟩)
          have hg0 : (gates ++ [.mul gb gc])[gates.length]? = some (.mul gb gc) := by simp
          refine ⟨fun r hr _ => ⟨gates.length, rfl, by simp, ?_, fun S _ env => ?_⟩,
            fun r hr hrk => by rw [hget] at hr; injection hr with hr; subst hr; simp [MonadicRule.rank] at hrk⟩
          · have hsb := (circuitFuel_stable (S := Nat) (fun _ => 0) gates [.mul gb gc] hwf gb
              gates.length (gb + 1) hgb_lt (by omega) (by omega)).2
            have hsc := (circuitFuel_stable (S := Nat) (fun _ => 0) gates [.mul gb gc] hwf gc
              gates.length (gc + 1) hgc_lt (by omega) (by omega)).2
            rw [circuitDepthFuel, hg0]; dsimp only
            rw [hsb, hsc, hdep_cur]; omega
          · have hsb := (circuitFuel_stable env gates [.mul gb gc] hwf gb gates.length (gb + 1)
              hgb_lt (by omega) (by omega)).1
            have hsc := (circuitFuel_stable env gates [.mul gb gc] hwf gc gates.length (gc + 1)
              hgc_lt (by omega) (by omega)).1
            rw [circuitEvalFuel, hg0]; dsimp only
            rw [hsb, hsc, hevb S env, hevc S env]
            have hev_cur : monEval0 .zero M.rules pref.length =
                .bin .mul (monEval0 .zero M.rules b) (monEval0 .zero M.rules c) := by
              rw [monEval0, monEval0Fuel, hget]; dsimp only; rw [hst_b.1, hst_c.1]; rfl
            rw [hev_cur]; rfl
      | apply0 b c =>
        rcases hwf_rule with ⟨hb, hc, hrb, hrc⟩
        rcases getW1 hb hrb with ⟨b0, b1, b2, hwb, hb0, hb1, hb2, hdb0, hdb1, hdb2, hevb⟩
        rcases getW0 hc hrc with ⟨gc, hwc, hgc, hdc, hevc⟩
        have hwb' : wires.getD b (.w1 0 0 0) = .w1 b0 b1 b2 := by
          have hblt : b < wires.length := by omega
          simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hblt] using hwb
        have hst_b := monFuel_stable (dflt := .zero) M.rules [] hMwf b pref.length (b + 1)
          (lt_trans hb hpos) (by omega) (by omega)
        have hst_c := monFuel_stable (dflt := .zero) M.rules [] hMwf c pref.length (c + 1)
          (lt_trans hc hpos) (by omega) (by omega)
        simp only [List.append_nil] at hst_b hst_c
        have hdep_cur : monDepth M.rules pref.length = max (monDepth M.rules b) (monDepth M.rules c) + 1 := by
          simp only [monDepth, monDepthFuel, hget, hst_b.2.2, hst_c.2.2]
        set h1 := gates.length
        set h2 := gates.length + 1
        set a0 := gates.length + 2
        set ext : List (CircuitGate m) := [.mul b1 gc, .mul h1 b2, .add b0 h2]
        simp only [monadicToCircuitGo, hwb', hwc]
        apply step_rec ext (.w0 a0) (by simp [ext])
          (fun {j} {g} hg => by
            have hj3 : j < 3 := by rcases List.getElem?_eq_some_iff.mp hg with ⟨h, _⟩; simp [ext] at h; exact h
            have hcases : j = 0 ∨ j = 1 ∨ j = 2 := by omega
            rcases hcases with rfl | rfl | rfl <;> (simp [ext] at hg; subst hg; exact ⟨by omega, by omega⟩))
        have hg2 : (gates ++ ext)[a0]? = some (.add b0 h2) := by
          rw [List.getElem?_append_right (by omega : gates.length ≤ a0)]; simp [a0, ext]
        have hg1 : (gates ++ ext)[h2]? = some (.mul h1 b2) := by
          rw [List.getElem?_append_right (by omega : gates.length ≤ h2)]; simp [h2, ext]
        have hg0 : (gates ++ ext)[h1]? = some (.mul b1 gc) := by
          rw [List.getElem?_append_right (by omega : gates.length ≤ h1)]; simp [h1, ext]
        refine ⟨fun r hr _ => ⟨a0, rfl, by simp [ext, a0], ?_, fun S _ env => ?_⟩,
          fun r hr hrk => by rw [hget] at hr; injection hr with hr; subst hr; simp [MonadicRule.rank] at hrk⟩
        · have hb0s := (circuitFuel_stable (S := Nat) (fun _ => 0) gates ext hwf b0
            a0 (b0 + 1) hb0 (by omega) (by omega)).2
          have hb1s := (circuitFuel_stable (S := Nat) (fun _ => 0) gates ext hwf b1
            h1 (b1 + 1) hb1 (by omega) (by omega)).2
          have hb2s := (circuitFuel_stable (S := Nat) (fun _ => 0) gates ext hwf b2
            h2 (b2 + 1) hb2 (by omega) (by omega)).2
          have hgcs := (circuitFuel_stable (S := Nat) (fun _ => 0) gates ext hwf gc
            h1 (gc + 1) hgc (by omega) (by omega)).2
          have dh1 : circuitDepthFuel (gates ++ ext) h2 h1 =
              max (circuitDepthFuel gates (b1 + 1) b1) (circuitDepthFuel gates (gc + 1) gc) + 1 := by
            rw [show h2 = h1 + 1 from rfl, circuitDepthFuel, hg0]; dsimp only; rw [hb1s, hgcs]
          have dh2 : circuitDepthFuel (gates ++ ext) a0 h2 =
              max (circuitDepthFuel (gates ++ ext) h2 h1) (circuitDepthFuel gates (b2 + 1) b2) + 1 := by
            rw [show a0 = h2 + 1 from rfl, circuitDepthFuel, hg1]; dsimp only; rw [hb2s]
          rw [circuitDepthFuel, hg2]; dsimp only; rw [hb0s, dh2, dh1, hdep_cur]
          omega
        · have hb0s := (circuitFuel_stable env gates ext hwf b0 a0 (b0 + 1) hb0 (by omega) (by omega)).1
          have hb1s := (circuitFuel_stable env gates ext hwf b1 h1 (b1 + 1) hb1 (by omega) (by omega)).1
          have hb2s := (circuitFuel_stable env gates ext hwf b2 h2 (b2 + 1) hb2 (by omega) (by omega)).1
          have hgcs := (circuitFuel_stable env gates ext hwf gc h1 (gc + 1) hgc (by omega) (by omega)).1
          have eh1 : circuitEvalFuel env (gates ++ ext) h2 h1 =
              circuitEvalFuel env gates (b1 + 1) b1 * circuitEvalFuel env gates (gc + 1) gc := by
            rw [show h2 = h1 + 1 from rfl, circuitEvalFuel, hg0]; dsimp only; rw [hb1s, hgcs]
          have eh2 : circuitEvalFuel env (gates ++ ext) a0 h2 =
              circuitEvalFuel env (gates ++ ext) h2 h1 * circuitEvalFuel env gates (b2 + 1) b2 := by
            rw [show a0 = h2 + 1 from rfl, circuitEvalFuel, hg1]; dsimp only; rw [hb2s]
          rw [circuitEvalFuel, hg2]; dsimp only; rw [hb0s, eh2, eh1, hevc S env]
          have hev_cur : monEval0 .zero M.rules pref.length =
              (monEval1 .zero M.rules b).fill (monEval0 .zero M.rules c) := by
            rw [monEval0, monEval0Fuel, hget]; dsimp only; rw [hst_b.2.1, hst_c.1]; rfl
          rw [hev_cur, ← BinCtx.evalSemiring_fill, hevb S env]
      | id1 =>
        set gz := gates.length
        set go := gates.length + 1
        set ext : List (CircuitGate m) := [.zero, .one]
        simp only [monadicToCircuitGo]
        apply step_rec ext (.w1 gz go go) (by simp [ext])
          (fun {j} {g} hg => by
            have hj2 : j < 2 := by rcases List.getElem?_eq_some_iff.mp hg with ⟨h, _⟩; simp [ext] at h; exact h
            have h01 : j = 0 ∨ j = 1 := by omega
            rcases h01 with rfl | rfl <;> (simp [ext] at hg; subst hg; trivial))
        refine ⟨fun r hr hrk => by rw [hget] at hr; injection hr with hr; subst hr; simp [MonadicRule.rank] at hrk,
          fun r hr _ => ⟨gz, go, go, rfl, by simp [ext, gz], by simp [ext, go], by simp [ext, go],
            ?_, ?_, ?_, fun S _ env x => ?_⟩⟩
        · have hz : (gates ++ ext)[gz]? = some .zero := by
            rw [List.getElem?_append_right (by omega : gates.length ≤ gz)]; simp [gz, ext]
          simp [circuitDepthFuel, hz]
        · have ho : (gates ++ ext)[go]? = some .one := by
            rw [List.getElem?_append_right (by omega : gates.length ≤ go)]; simp [go, ext]
          simp [circuitDepthFuel, ho]
        · have ho : (gates ++ ext)[go]? = some .one := by
            rw [List.getElem?_append_right (by omega : gates.length ≤ go)]; simp [go, ext]
          simp [circuitDepthFuel, ho]
        · have hz : (gates ++ ext)[gz]? = some .zero := by
            rw [List.getElem?_append_right (by omega : gates.length ≤ gz)]; simp [gz, ext]
          have ho : (gates ++ ext)[go]? = some .one := by
            rw [List.getElem?_append_right (by omega : gates.length ≤ go)]; simp [go, ext]
          simp [monEval1, monEval0Fuel.monEval1Fuel, hget, BinCtx.evalSemiring,
            circuitEvalFuel, hz, ho]
      | copy1 b =>
        rcases hwf_rule with ⟨hb, hrb⟩
        rcases getW1 hb hrb with ⟨b0, b1, b2, hwb, hb0, hb1, hb2, hdb0, hdb1, hdb2, hevb⟩
        have hwb' : wires.getD b (.w1 0 0 0) = .w1 b0 b1 b2 := by
          have hblt : b < wires.length := by omega
          simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hblt] using hwb
        have hst_b := monFuel_stable (dflt := .zero) M.rules [] hMwf b pref.length (b + 1)
          (lt_trans hb hpos) (by omega) (by omega)
        simp only [List.append_nil] at hst_b
        have hdep_cur : monDepth M.rules pref.length = monDepth M.rules b + 1 := by
          simp only [monDepth, monDepthFuel, hget, hst_b.2.2]
        simp only [monadicToCircuitGo, hwb']
        have hrec := step_rec [] (.w1 b0 b1 b2) (by simp) (fun hg => by simp at hg)
          ⟨fun r hr hrk => by rw [hget] at hr; injection hr with hr; subst hr; simp [MonadicRule.rank] at hrk,
           fun r hr _ => ⟨b0, b1, b2, rfl, by simp [hb0], by simp [hb1], by simp [hb2],
             by simp only [List.append_nil]; rw [hdep_cur]; omega,
             by simp only [List.append_nil]; rw [hdep_cur]; omega,
             by simp only [List.append_nil]; rw [hdep_cur]; omega,
             fun S _ env x => by
               simp only [List.append_nil, monEval1, monEval0Fuel.monEval1Fuel, hget, hst_b.2.1]
               exact hevb S env x⟩⟩
        simpa using hrec
      | binL1 op c =>
        rcases hwf_rule with ⟨hc, hrc⟩
        rcases getW0 hc hrc with ⟨gc, hwc, hgc, hdc, hevc⟩
        have hst_c := monFuel_stable (dflt := .zero) M.rules [] hMwf c pref.length (c + 1)
          (lt_trans hc hpos) (by omega) (by omega)
        simp only [List.append_nil] at hst_c
        have hdep_cur : monDepth M.rules pref.length = monDepth M.rules c + 1 := by
          simp only [monDepth, monDepthFuel, hget, hst_c.2.2]
        cases op with
        | add =>
          set go := gates.length
          set ext : List (CircuitGate m) := [.one]
          simp only [monadicToCircuitGo, hwc]
          apply step_rec ext (.w1 gc go go) (by simp [ext])
            (fun {j} {g} hg => by
              have hj0 : j = 0 := by rcases List.getElem?_eq_some_iff.mp hg with ⟨h, _⟩; simp [ext] at h; omega
              subst hj0; simp [ext] at hg; subst hg; trivial)
          have hgcs := (circuitFuel_stable (S := Nat) (fun _ => 0) gates ext hwf gc
            (gc + 1) (gc + 1) hgc (by omega) (by omega)).2
          have ho : (gates ++ ext)[go]? = some .one := by
            rw [List.getElem?_append_right (by omega : gates.length ≤ go)]; simp [go, ext]
          refine ⟨fun r hr hrk => by rw [hget] at hr; injection hr with hr; subst hr; simp [MonadicRule.rank] at hrk,
            fun r hr _ => ⟨gc, go, go, rfl, by simp [ext]; omega, by simp [ext, go], by simp [ext, go],
              by rw [hgcs, hdep_cur]; omega, by simp [circuitDepthFuel, ho],
              by simp [circuitDepthFuel, ho], fun S _ env x => ?_⟩⟩
          rw [(circuitFuel_stable env gates ext hwf gc (gc + 1) (gc + 1) hgc (by omega) (by omega)).1,
            hevc S env]
          simp only [monEval1, monEval0Fuel.monEval1Fuel, hget, hst_c.1, BinCtx.evalSemiring,
            circuitEvalFuel, ho, one_mul, mul_one]
          exact add_comm x _
        | mul =>
          set gz := gates.length
          set go := gates.length + 1
          set ext : List (CircuitGate m) := [.zero, .one]
          simp only [monadicToCircuitGo, hwc]
          apply step_rec ext (.w1 gz go gc) (by simp [ext])
            (fun {j} {g} hg => by
              have hj2 : j < 2 := by rcases List.getElem?_eq_some_iff.mp hg with ⟨h, _⟩; simp [ext] at h; exact h
              have h01 : j = 0 ∨ j = 1 := by omega
              rcases h01 with rfl | rfl <;> (simp [ext] at hg; subst hg; trivial))
          have hgcs := (circuitFuel_stable (S := Nat) (fun _ => 0) gates ext hwf gc
            (gc + 1) (gc + 1) hgc (by omega) (by omega)).2
          have hz : (gates ++ ext)[gz]? = some .zero := by
            rw [List.getElem?_append_right (by omega : gates.length ≤ gz)]; simp [gz, ext]
          have ho : (gates ++ ext)[go]? = some .one := by
            rw [List.getElem?_append_right (by omega : gates.length ≤ go)]; simp [go, ext]
          refine ⟨fun r hr hrk => by rw [hget] at hr; injection hr with hr; subst hr; simp [MonadicRule.rank] at hrk,
            fun r hr _ => ⟨gz, go, gc, rfl, by simp [ext, gz], by simp [ext, go], by simp [ext]; omega,
              by simp [circuitDepthFuel, hz], by simp [circuitDepthFuel, ho],
              by rw [hgcs, hdep_cur]; omega, fun S _ env x => ?_⟩⟩
          rw [(circuitFuel_stable env gates ext hwf gc (gc + 1) (gc + 1) hgc (by omega) (by omega)).1,
            hevc S env]
          rw [monEval1, monEval0Fuel.monEval1Fuel, hget]; dsimp only; rw [hst_c.1]
          rw [circuitEvalFuel, hz]; dsimp only; rw [circuitEvalFuel, ho]; dsimp only
          simp [BinCtx.evalSemiring, monEval0]
      | binR1 op b =>
        rcases hwf_rule with ⟨hb, hrb⟩
        rcases getW0 hb hrb with ⟨gb, hwb, hgb, hdb, hevb⟩
        have hst_b := monFuel_stable (dflt := .zero) M.rules [] hMwf b pref.length (b + 1)
          (lt_trans hb hpos) (by omega) (by omega)
        simp only [List.append_nil] at hst_b
        have hdep_cur : monDepth M.rules pref.length = monDepth M.rules b + 1 := by
          simp only [monDepth, monDepthFuel, hget, hst_b.2.2]
        cases op with
        | add =>
          set go := gates.length
          set ext : List (CircuitGate m) := [.one]
          simp only [monadicToCircuitGo, hwb]
          apply step_rec ext (.w1 gb go go) (by simp [ext])
            (fun {j} {g} hg => by
              have hj0 : j = 0 := by rcases List.getElem?_eq_some_iff.mp hg with ⟨h, _⟩; simp [ext] at h; omega
              subst hj0; simp [ext] at hg; subst hg; trivial)
          have hgbs := (circuitFuel_stable (S := Nat) (fun _ => 0) gates ext hwf gb
            (gb + 1) (gb + 1) hgb (by omega) (by omega)).2
          have ho : (gates ++ ext)[go]? = some .one := by
            rw [List.getElem?_append_right (by omega : gates.length ≤ go)]; simp [go, ext]
          refine ⟨fun r hr hrk => by rw [hget] at hr; injection hr with hr; subst hr; simp [MonadicRule.rank] at hrk,
            fun r hr _ => ⟨gb, go, go, rfl, by simp [ext]; omega, by simp [ext, go], by simp [ext, go],
              by rw [hgbs, hdep_cur]; omega, by simp [circuitDepthFuel, ho],
              by simp [circuitDepthFuel, ho], fun S _ env x => ?_⟩⟩
          rw [(circuitFuel_stable env gates ext hwf gb (gb + 1) (gb + 1) hgb (by omega) (by omega)).1,
            hevb S env]
          rw [monEval1, monEval0Fuel.monEval1Fuel, hget]; dsimp only; rw [hst_b.1]
          rw [circuitEvalFuel, ho]; dsimp only
          simp [BinCtx.evalSemiring, monEval0]
        | mul =>
          set gz := gates.length
          set go := gates.length + 1
          set ext : List (CircuitGate m) := [.zero, .one]
          simp only [monadicToCircuitGo, hwb]
          apply step_rec ext (.w1 gz gb go) (by simp [ext])
            (fun {j} {g} hg => by
              have hj2 : j < 2 := by rcases List.getElem?_eq_some_iff.mp hg with ⟨h, _⟩; simp [ext] at h; exact h
              have h01 : j = 0 ∨ j = 1 := by omega
              rcases h01 with rfl | rfl <;> (simp [ext] at hg; subst hg; trivial))
          have hgbs := (circuitFuel_stable (S := Nat) (fun _ => 0) gates ext hwf gb
            (gb + 1) (gb + 1) hgb (by omega) (by omega)).2
          have hz : (gates ++ ext)[gz]? = some .zero := by
            rw [List.getElem?_append_right (by omega : gates.length ≤ gz)]; simp [gz, ext]
          have ho : (gates ++ ext)[go]? = some .one := by
            rw [List.getElem?_append_right (by omega : gates.length ≤ go)]; simp [go, ext]
          refine ⟨fun r hr hrk => by rw [hget] at hr; injection hr with hr; subst hr; simp [MonadicRule.rank] at hrk,
            fun r hr _ => ⟨gz, gb, go, rfl, by simp [ext, gz], by simp [ext]; omega, by simp [ext, go],
              by simp [circuitDepthFuel, hz], by rw [hgbs, hdep_cur]; omega,
              by simp [circuitDepthFuel, ho], fun S _ env x => ?_⟩⟩
          rw [(circuitFuel_stable env gates ext hwf gb (gb + 1) (gb + 1) hgb (by omega) (by omega)).1,
            hevb S env]
          rw [monEval1, monEval0Fuel.monEval1Fuel, hget]; dsimp only; rw [hst_b.1]
          rw [circuitEvalFuel, hz]; dsimp only; rw [circuitEvalFuel, ho]; dsimp only
          simp [BinCtx.evalSemiring, monEval0]
      | comp1 b c =>
        rcases hwf_rule with ⟨hb, hc, hrb, hrc⟩
        rcases getW1 hb hrb with ⟨b0, b1, b2, hwb, hb0, hb1, hb2, hdb0, hdb1, hdb2, hevb⟩
        rcases getW1 hc hrc with ⟨c0, c1, c2, hwc, hc0, hc1, hc2, hdc0, hdc1, hdc2, hevc⟩
        have hwb' : wires.getD b (.w1 0 0 0) = .w1 b0 b1 b2 := by
          have hblt : b < wires.length := by omega
          simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hblt] using hwb
        have hwc' : wires.getD c (.w1 0 0 0) = .w1 c0 c1 c2 := by
          have hclt : c < wires.length := by omega
          simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hclt] using hwc
        have hst_b := monFuel_stable (dflt := .zero) M.rules [] hMwf b pref.length (b + 1)
          (lt_trans hb hpos) (by omega) (by omega)
        have hst_c := monFuel_stable (dflt := .zero) M.rules [] hMwf c pref.length (c + 1)
          (lt_trans hc hpos) (by omega) (by omega)
        simp only [List.append_nil] at hst_b hst_c
        have hdep_cur : monDepth M.rules pref.length = max (monDepth M.rules b) (monDepth M.rules c) + 1 := by
          simp only [monDepth, monDepthFuel, hget, hst_b.2.2, hst_c.2.2]
        set h1 := gates.length
        set h2 := gates.length + 1
        set a0 := gates.length + 2
        set a1 := gates.length + 3
        set a2 := gates.length + 4
        set ext : List (CircuitGate m) := [.mul b1 c0, .mul h1 b2, .add b0 h2, .mul b1 c1, .mul c2 b2]
        simp only [monadicToCircuitGo, hwb', hwc']
        apply step_rec ext (.w1 a0 a1 a2) (by simp [ext])
          (fun {j} {g} hg => by
            have hj5 : j < 5 := by rcases List.getElem?_eq_some_iff.mp hg with ⟨h, _⟩; simp [ext] at h; exact h
            have hcases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
            rcases hcases with rfl | rfl | rfl | rfl | rfl <;>
              (simp [ext] at hg; subst hg; exact ⟨by omega, by omega⟩))
        have hg0 : (gates ++ ext)[h1]? = some (.mul b1 c0) := by
          rw [List.getElem?_append_right (by omega : gates.length ≤ h1)]; simp [h1, ext]
        have hg1 : (gates ++ ext)[h2]? = some (.mul h1 b2) := by
          rw [List.getElem?_append_right (by omega : gates.length ≤ h2)]; simp [h2, ext]
        have hg2 : (gates ++ ext)[a0]? = some (.add b0 h2) := by
          rw [List.getElem?_append_right (by omega : gates.length ≤ a0)]; simp [a0, ext]
        have hg3 : (gates ++ ext)[a1]? = some (.mul b1 c1) := by
          rw [List.getElem?_append_right (by omega : gates.length ≤ a1)]; simp [a1, ext]
        have hg4 : (gates ++ ext)[a2]? = some (.mul c2 b2) := by
          rw [List.getElem?_append_right (by omega : gates.length ≤ a2)]; simp [a2, ext]
        refine ⟨fun r hr hrk => by rw [hget] at hr; injection hr with hr; subst hr; simp [MonadicRule.rank] at hrk,
          fun r hr _ => ⟨a0, a1, a2, rfl, by simp [ext, a0], by simp [ext, a1], by simp [ext, a2],
            ?_, ?_, ?_, fun S _ env x => ?_⟩⟩
        · have hb0d := (circuitFuel_stable (S := Nat) (fun _ => 0) gates ext hwf b0
            a0 (b0 + 1) hb0 (by omega) (by omega)).2
          have hb1d := (circuitFuel_stable (S := Nat) (fun _ => 0) gates ext hwf b1
            h1 (b1 + 1) hb1 (by omega) (by omega)).2
          have hb2d := (circuitFuel_stable (S := Nat) (fun _ => 0) gates ext hwf b2
            h2 (b2 + 1) hb2 (by omega) (by omega)).2
          have hc0d := (circuitFuel_stable (S := Nat) (fun _ => 0) gates ext hwf c0
            h1 (c0 + 1) hc0 (by omega) (by omega)).2
          have dh1 : circuitDepthFuel (gates ++ ext) h2 h1 =
              max (circuitDepthFuel gates (b1 + 1) b1) (circuitDepthFuel gates (c0 + 1) c0) + 1 := by
            rw [show h2 = h1 + 1 from rfl, circuitDepthFuel, hg0]; dsimp only; rw [hb1d, hc0d]
          have dh2 : circuitDepthFuel (gates ++ ext) a0 h2 =
              max (circuitDepthFuel (gates ++ ext) h2 h1) (circuitDepthFuel gates (b2 + 1) b2) + 1 := by
            rw [show a0 = h2 + 1 from rfl, circuitDepthFuel, hg1]; dsimp only; rw [hb2d]
          rw [circuitDepthFuel, hg2]; dsimp only; rw [hb0d, dh2, dh1, hdep_cur]
          omega
        · have hb1d := (circuitFuel_stable (S := Nat) (fun _ => 0) gates ext hwf b1
            a1 (b1 + 1) hb1 (by omega) (by omega)).2
          have hc1d := (circuitFuel_stable (S := Nat) (fun _ => 0) gates ext hwf c1
            a1 (c1 + 1) hc1 (by omega) (by omega)).2
          rw [circuitDepthFuel, hg3]; dsimp only; rw [hb1d, hc1d, hdep_cur]
          omega
        · have hc2d := (circuitFuel_stable (S := Nat) (fun _ => 0) gates ext hwf c2
            a2 (c2 + 1) hc2 (by omega) (by omega)).2
          have hb2d := (circuitFuel_stable (S := Nat) (fun _ => 0) gates ext hwf b2
            a2 (b2 + 1) hb2 (by omega) (by omega)).2
          rw [circuitDepthFuel, hg4]; dsimp only; rw [hc2d, hb2d, hdep_cur]
          omega
        · have hb0e := (circuitFuel_stable env gates ext hwf b0
            a0 (b0 + 1) hb0 (by omega) (by omega)).1
          have hb1e0 := (circuitFuel_stable env gates ext hwf b1
            h1 (b1 + 1) hb1 (by omega) (by omega)).1
          have hb1e3 := (circuitFuel_stable env gates ext hwf b1
            a1 (b1 + 1) hb1 (by omega) (by omega)).1
          have hb2e1 := (circuitFuel_stable env gates ext hwf b2
            h2 (b2 + 1) hb2 (by omega) (by omega)).1
          have hb2e4 := (circuitFuel_stable env gates ext hwf b2
            a2 (b2 + 1) hb2 (by omega) (by omega)).1
          have hc0e := (circuitFuel_stable env gates ext hwf c0
            h1 (c0 + 1) hc0 (by omega) (by omega)).1
          have hc1e := (circuitFuel_stable env gates ext hwf c1
            a1 (c1 + 1) hc1 (by omega) (by omega)).1
          have hc2e := (circuitFuel_stable env gates ext hwf c2
            a2 (c2 + 1) hc2 (by omega) (by omega)).1
          have eh1 : circuitEvalFuel env (gates ++ ext) h2 h1 =
              circuitEvalFuel env gates (b1 + 1) b1 * circuitEvalFuel env gates (c0 + 1) c0 := by
            rw [show h2 = h1 + 1 from rfl, circuitEvalFuel, hg0]; dsimp only; rw [hb1e0, hc0e]
          have eh2 : circuitEvalFuel env (gates ++ ext) a0 h2 =
              circuitEvalFuel env (gates ++ ext) h2 h1 * circuitEvalFuel env gates (b2 + 1) b2 := by
            rw [show a0 = h2 + 1 from rfl, circuitEvalFuel, hg1]; dsimp only; rw [hb2e1]
          have ea0 : circuitEvalFuel env (gates ++ ext) (a0 + 1) a0 =
              circuitEvalFuel env gates (b0 + 1) b0 +
              circuitEvalFuel env gates (b1 + 1) b1 * circuitEvalFuel env gates (c0 + 1) c0 *
              circuitEvalFuel env gates (b2 + 1) b2 := by
            rw [circuitEvalFuel, hg2]; dsimp only; rw [hb0e, eh2, eh1]
          have ea1 : circuitEvalFuel env (gates ++ ext) (a1 + 1) a1 =
              circuitEvalFuel env gates (b1 + 1) b1 * circuitEvalFuel env gates (c1 + 1) c1 := by
            rw [circuitEvalFuel, hg3]; dsimp only; rw [hb1e3, hc1e]
          have ea2 : circuitEvalFuel env (gates ++ ext) (a2 + 1) a2 =
              circuitEvalFuel env gates (c2 + 1) c2 * circuitEvalFuel env gates (b2 + 1) b2 := by
            rw [circuitEvalFuel, hg4]; dsimp only; rw [hc2e, hb2e4]
          rw [ea0, ea1, ea2]
          have hev_cur : monEval1 .zero M.rules pref.length =
              (monEval1 .zero M.rules b).comp (monEval1 .zero M.rules c) := by
            rw [monEval1, monEval0Fuel.monEval1Fuel, hget]; dsimp only; rw [hst_b.2.1, hst_c.2.1]; rfl
          rw [hev_cur, BinCtx.evalSemiring_comp, hevb S env, hevc S env]
          -- Pure noncommutative semiring algebra: associativity + left/right distributivity ONLY.
          set B0 := circuitEvalFuel env gates (b0 + 1) b0
          set B1 := circuitEvalFuel env gates (b1 + 1) b1
          set B2 := circuitEvalFuel env gates (b2 + 1) b2
          set C0 := circuitEvalFuel env gates (c0 + 1) c0
          set C1 := circuitEvalFuel env gates (c1 + 1) c1
          set C2 := circuitEvalFuel env gates (c2 + 1) c2
          rw [mul_add, add_mul, ← add_assoc]
          congr 1
          simp only [mul_assoc]
  have hfin := hgo_inv [] M.rules rfl [] [] rfl (fun h => by simp at h) (fun _ h => by simp at h)
  rcases hfin with ⟨_, hlen_le, hwf_fin, hmap_fin⟩
  rcases (hmap_fin M.start hMst_lt).1 rStart hrStart hStart0 with ⟨gOut, hwOut, hgOut_lt, hdepOut, hevOut⟩
  set res := monadicToCircuitGo M.rules [] []
  have hraw : monadicToCircuitRaw M = (res.1, gOut) := by
    dsimp only [monadicToCircuitRaw]
    change (res.1, match res.2.getD M.start (.w0 0) with | .w0 g => g | .w1 g _ _ => g) = (res.1, gOut)
    rw [hwOut]
  refine ⟨⟨res.1, gOut, hgOut_lt, hwf_fin⟩, by rw [hraw], by rw [hraw],
    by simpa [NCArithCircuit.size] using hlen_le, hdepOut, hevOut⟩

/-! ## Section 3: Main Noncommutative Formula-to-Circuit Balancing Theorem (`Theorem 23`) -/

/-- Upper bound on the number of distinct symbols in `F.toRTree` for `F : NCArithFormula m`:
at most `m + 4` symbols (`zero`, `one`, `add`, `mul`, plus `≤ m` variables `Fin m`). -/
theorem formula_labels_card_le {m : Nat} (F : NCArithFormula m) :
    F.toRTree.labels.card ≤ m + 4 := by
  set full : Finset (BinSym (ArithLeaf m) ArithOp) :=
    {.leaf .zero, .leaf .one, .op .add, .op .mul} ∪
      Finset.univ.image (fun v : Fin m => BinSym.leaf (.var v))
  have hsub : F.toRTree.labels ⊆ full := by
    intro sym _
    cases sym with
    | op f => cases f <;> simp [full]
    | leaf a =>
      cases a with
      | zero => simp [full]
      | one => simp [full]
      | var v =>
        apply Finset.mem_union_right
        exact Finset.mem_image.mpr ⟨v, Finset.mem_univ v, rfl⟩
  have hcard : full.card ≤ m + 4 := by
    have h1 : ({.leaf .zero, .leaf .one, .op .add, .op .mul} :
        Finset (BinSym (ArithLeaf m) ArithOp)).card ≤ 4 := by
      have := Finset.card_insert_le (BinSym.leaf (.zero : ArithLeaf m))
        ({.leaf .one, .op .add, .op .mul} : Finset (BinSym (ArithLeaf m) ArithOp))
      have := Finset.card_insert_le (BinSym.leaf (.one : ArithLeaf m))
        ({.op .add, .op .mul} : Finset (BinSym (ArithLeaf m) ArithOp))
      have := Finset.card_insert_le (BinSym.op (.add : ArithOp))
        ({.op .mul} : Finset (BinSym (ArithLeaf m) ArithOp))
      simp at *
    have h2 : (Finset.univ.image (fun v : Fin m => BinSym.leaf (.var v) :
        Fin m → BinSym (ArithLeaf m) ArithOp)).card ≤ m := by
      calc
        (Finset.univ.image (fun v : Fin m => BinSym.leaf (.var v) :
            Fin m → BinSym (ArithLeaf m) ArithOp)).card ≤ (Finset.univ : Finset (Fin m)).card :=
          Finset.card_image_le
        _ = m := by simp
    have hu : full.card ≤ ({.leaf .zero, .leaf .one, .op .add, .op .mul} :
        Finset (BinSym (ArithLeaf m) ArithOp)).card +
        (Finset.univ.image (fun v : Fin m => BinSym.leaf (ArithLeaf.var v))).card :=
      Finset.card_union_le _ _
    omega
  exact le_trans (Finset.card_le_card hsub) hcard

/-- **GHJL15 Theorem 23** (`thm-circuit`): every noncommutative arithmetic formula `F` of size
`n = F.size` in `m` variables compiles to a single universal arithmetic circuit `C : NCArithCircuit m`
(independent of the semiring `S` and assignment `env`) such that:
1. Over EVERY semiring `[Semiring S]` and EVERY `env : Fin m → S`, `C.eval env = F.eval env`;
2. `C.depth ≤ 144 * (Nat.log 2 n + 1) + 12` (`O(log n)`);
3. Unconditionally, `C.size * Nat.log 2 n ≤ 5160 * (2 * Nat.log 2 (m + 7) + 6) * n`;
4. Under the explicit guard `n ≥ 2` and `m ≥ 2`,
   `C.size ≤ (72240 * n * Nat.log 2 m) / Nat.log 2 n` (`O(n log m / log n)`). -/
theorem ghjl15_theorem23_noncomm_formula_to_circuit {m : Nat} (F : NCArithFormula m) :
    ∃ C : NCArithCircuit m,
      (∀ (S : Type) [Semiring S] (env : Fin m → S), C.eval env = F.eval env) ∧
      C.depth ≤ 144 * (Nat.log 2 F.size + 1) + 12 ∧
      C.size * Nat.log 2 F.size ≤ 5160 * (2 * Nat.log 2 (m + 7) + 6) * F.size ∧
      (2 ≤ F.size → 2 ≤ m →
        C.size ≤ (72240 * F.size * Nat.log 2 m) / Nat.log 2 F.size) := by
  rcases ghjl15_lemma21_monadic_reduction (dflt := .zero) F with
    ⟨M, hMwf, hMev, hMdep, hMprod⟩
  rcases ghjl15_lemma22_monadic_tslp_to_circuit M hMwf with
    ⟨C, _, _, hCsz, hCdep, hCev⟩
  have hlab := formula_labels_card_le F
  have hlogm : Nat.log 2 (F.toRTree.labels.card + 3) ≤ Nat.log 2 (m + 7) :=
    Nat.log_mono_right (by omega)
  have hprod : C.size * Nat.log 2 F.size ≤ 5160 * (2 * Nat.log 2 (m + 7) + 6) * F.size := by
    calc
      C.size * Nat.log 2 F.size
          ≤ (5 * M.rules.length) * Nat.log 2 F.size := Nat.mul_le_mul_right _ hCsz
      _ = 5 * (M.rules.length * Nat.log 2 F.size) := by ring
      _ ≤ 5 * (1032 * (2 * Nat.log 2 (F.toRTree.labels.card + 3) + 6) * F.size) :=
          Nat.mul_le_mul_left 5 hMprod
      _ = 5160 * (2 * Nat.log 2 (F.toRTree.labels.card + 3) + 6) * F.size := by ring
      _ ≤ 5160 * (2 * Nat.log 2 (m + 7) + 6) * F.size :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 5160 (by omega))
  refine ⟨C, fun S inst env => by rw [hCev S env, hMev], by omega, hprod, fun hn2 hm2 => ?_⟩
  have hlogn_pos : 1 ≤ Nat.log 2 F.size := Nat.le_log_of_pow_le (by omega) (by simpa using hn2)
  have hlogm_pos : 1 ≤ Nat.log 2 m := Nat.le_log_of_pow_le (by omega) (by simpa using hm2)
  have hlogm7 : Nat.log 2 (m + 7) ≤ Nat.log 2 m + 3 := by
    have hlt : m < 2 ^ (Nat.log 2 m + 1) := Nat.lt_pow_succ_log_self (by omega) m
    have h8 : m + 7 < 2 ^ (Nat.log 2 m + 4) := by
      have hp : 2 ^ (Nat.log 2 m + 4) = 8 * 2 ^ (Nat.log 2 m + 1) := by
        rw [show Nat.log 2 m + 4 = 3 + (Nat.log 2 m + 1) by omega, Nat.pow_add]
      omega
    exact Nat.le_of_lt_succ (Nat.log_lt_of_lt_pow (by omega) h8)
  have h14 : 2 * Nat.log 2 (m + 7) + 6 ≤ 14 * Nat.log 2 m := by omega
  have hnum : C.size * Nat.log 2 F.size ≤ 72240 * F.size * Nat.log 2 m := by
    calc
      C.size * Nat.log 2 F.size
          ≤ 5160 * (2 * Nat.log 2 (m + 7) + 6) * F.size := hprod
      _ ≤ 5160 * (14 * Nat.log 2 m) * F.size :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 5160 h14)
      _ = 72240 * F.size * Nat.log 2 m := by ring
  exact (Nat.le_div_iff_mul_le (by omega)).mpr hnum

/-- Strict asymptotic sublinearity corollary of **GHJL15 Theorem 23**: for every fixed variable
count `m ≥ 2` and every compression ratio `K`, every sufficiently large noncommutative arithmetic
formula `F` compiles to an equivalent `O(log |F|)`-depth circuit strictly smaller than `|F| / K`
(strictly beating linear-size `O(n)` formula balancing such as Brent 1974 / Spira 1971). -/
theorem ghjl15_theorem23_strictly_sublinear {m : Nat} (hm : 2 ≤ m) (K : Nat) :
    ∃ N : Nat, ∀ F : NCArithFormula m, N ≤ F.size →
      ∃ C : NCArithCircuit m,
        (∀ (S : Type) [Semiring S] (env : Fin m → S), C.eval env = F.eval env) ∧
        C.depth ≤ 144 * (Nat.log 2 F.size + 1) + 12 ∧
        K * C.size ≤ F.size := by
  refine ⟨max 2 (2 ^ (K * (72240 * Nat.log 2 m) + 1)), fun F hN => ?_⟩
  rcases ghjl15_theorem23_noncomm_formula_to_circuit F with ⟨C, hev, hdep, _, hdiv⟩
  have hn2 : 2 ≤ F.size := le_trans (le_max_left _ _) hN
  have hpow : 2 ^ (K * (72240 * Nat.log 2 m) + 1) ≤ F.size := le_trans (le_max_right _ _) hN
  have hlog : K * (72240 * Nat.log 2 m) + 1 ≤ Nat.log 2 F.size :=
    Nat.le_log_of_pow_le (by omega) hpow
  have hc := hdiv hn2 hm
  have hmul : C.size * Nat.log 2 F.size ≤ 72240 * F.size * Nat.log 2 m := by
    have h1 := Nat.mul_le_mul_right (Nat.log 2 F.size) hc
    have h2 := Nat.div_mul_le_self (72240 * F.size * Nat.log 2 m) (Nat.log 2 F.size)
    exact le_trans h1 h2
  have hsub : (K * C.size) * (72240 * Nat.log 2 m) ≤ F.size * (72240 * Nat.log 2 m) := by
    calc
      (K * C.size) * (72240 * Nat.log 2 m)
          = C.size * (K * (72240 * Nat.log 2 m)) := by ring
      _ ≤ C.size * Nat.log 2 F.size := Nat.mul_le_mul_left _ (by omega)
      _ ≤ 72240 * F.size * Nat.log 2 m := hmul
      _ = F.size * (72240 * Nat.log 2 m) := by ring
  have hlogm_pos : 1 ≤ Nat.log 2 m := Nat.le_log_of_pow_le (by omega) (by simpa using hm)
  exact ⟨C, hev, hdep, Nat.le_of_mul_le_mul_right hsub (by omega)⟩

/-! ## Section 4: Concrete `Mat2Int` Witnesses & Noncommutative Negative Control -/

/-- Concrete `2 × 2` integer matrices providing a computable noncommutative `Semiring` witness. -/
structure Mat2Int where
  -- Top-left entry.
  a00 : Int
  -- Top-right entry.
  a01 : Int
  -- Bottom-left entry.
  a10 : Int
  -- Bottom-right entry.
  a11 : Int
  deriving DecidableEq, Repr

/-- Zero `2 × 2` integer matrix. -/
instance : Zero Mat2Int := ⟨⟨0, 0, 0, 0⟩⟩

/-- Identity `2 × 2` integer matrix. -/
instance : One Mat2Int := ⟨⟨1, 0, 0, 1⟩⟩

/-- Entrywise addition of `2 × 2` integer matrices. -/
def Mat2Int.add (A B : Mat2Int) : Mat2Int :=
  ⟨A.a00 + B.a00, A.a01 + B.a01, A.a10 + B.a10, A.a11 + B.a11⟩

/-- Matrix multiplication of `2 × 2` integer matrices. -/
def Mat2Int.mul (A B : Mat2Int) : Mat2Int :=
  ⟨A.a00 * B.a00 + A.a01 * B.a10, A.a00 * B.a01 + A.a01 * B.a11,
   A.a10 * B.a00 + A.a11 * B.a10, A.a10 * B.a01 + A.a11 * B.a11⟩

/-- `Add` instance on `Mat2Int`. -/
instance : Add Mat2Int := ⟨Mat2Int.add⟩

/-- `Mul` instance on `Mat2Int`. -/
instance : Mul Mat2Int := ⟨Mat2Int.mul⟩

/-- Computable `Semiring` instance on `2 × 2` integer matrices. -/
instance : Semiring Mat2Int where
  nsmul := nsmulRec
  npow := npowRec
  natCast n := ⟨n, 0, 0, n⟩
  natCast_zero := rfl
  natCast_succ n := by
    change Mat2Int.mk (↑(n + 1)) 0 0 (↑(n + 1)) =
      Mat2Int.mk ((↑n : Int) + 1) (0 + 0) (0 + 0) ((↑n : Int) + 1)
    simp
  add_assoc A B C := by
    rcases A with ⟨a0, a1, a2, a3⟩; rcases B with ⟨b0, b1, b2, b3⟩; rcases C with ⟨c0, c1, c2, c3⟩
    change Mat2Int.mk ((a0 + b0) + c0) ((a1 + b1) + c1) ((a2 + b2) + c2) ((a3 + b3) + c3) =
      Mat2Int.mk (a0 + (b0 + c0)) (a1 + (b1 + c1)) (a2 + (b2 + c2)) (a3 + (b3 + c3))
    simp [Int.add_assoc]
  zero_add A := by
    rcases A with ⟨a0, a1, a2, a3⟩
    change Mat2Int.mk (0 + a0) (0 + a1) (0 + a2) (0 + a3) = Mat2Int.mk a0 a1 a2 a3; simp
  add_zero A := by
    rcases A with ⟨a0, a1, a2, a3⟩
    change Mat2Int.mk (a0 + 0) (a1 + 0) (a2 + 0) (a3 + 0) = Mat2Int.mk a0 a1 a2 a3; simp
  add_comm A B := by
    rcases A with ⟨a0, a1, a2, a3⟩; rcases B with ⟨b0, b1, b2, b3⟩
    change Mat2Int.mk (a0 + b0) (a1 + b1) (a2 + b2) (a3 + b3) =
      Mat2Int.mk (b0 + a0) (b1 + a1) (b2 + a2) (b3 + a3)
    simp [Int.add_comm]
  mul_assoc A B C := by
    rcases A with ⟨a0, a1, a2, a3⟩; rcases B with ⟨b0, b1, b2, b3⟩; rcases C with ⟨c0, c1, c2, c3⟩
    show Mat2Int.mul (Mat2Int.mul ⟨a0, a1, a2, a3⟩ ⟨b0, b1, b2, b3⟩) ⟨c0, c1, c2, c3⟩ =
      Mat2Int.mul ⟨a0, a1, a2, a3⟩ (Mat2Int.mul ⟨b0, b1, b2, b3⟩ ⟨c0, c1, c2, c3⟩)
    simp only [Mat2Int.mul, Mat2Int.mk.injEq]
    exact ⟨by ring, by ring, by ring, by ring⟩
  zero_mul A := by
    rcases A with ⟨a0, a1, a2, a3⟩
    change Mat2Int.mk (0 * a0 + 0 * a2) (0 * a1 + 0 * a3)
      (0 * a0 + 0 * a2) (0 * a1 + 0 * a3) = Mat2Int.mk 0 0 0 0; simp
  mul_zero A := by
    rcases A with ⟨a0, a1, a2, a3⟩
    change Mat2Int.mk (a0 * 0 + a1 * 0) (a0 * 0 + a1 * 0)
      (a2 * 0 + a3 * 0) (a2 * 0 + a3 * 0) = Mat2Int.mk 0 0 0 0; simp
  one_mul A := by
    rcases A with ⟨a0, a1, a2, a3⟩
    change Mat2Int.mk (1 * a0 + 0 * a2) (1 * a1 + 0 * a3)
      (0 * a0 + 1 * a2) (0 * a1 + 1 * a3) = Mat2Int.mk a0 a1 a2 a3; simp
  mul_one A := by
    rcases A with ⟨a0, a1, a2, a3⟩
    change Mat2Int.mk (a0 * 1 + a1 * 0) (a0 * 0 + a1 * 1)
      (a2 * 1 + a3 * 0) (a2 * 0 + a3 * 1) = Mat2Int.mk a0 a1 a2 a3; simp
  left_distrib A B C := by
    rcases A with ⟨a0, a1, a2, a3⟩; rcases B with ⟨b0, b1, b2, b3⟩; rcases C with ⟨c0, c1, c2, c3⟩
    show Mat2Int.mul ⟨a0, a1, a2, a3⟩ (Mat2Int.add ⟨b0, b1, b2, b3⟩ ⟨c0, c1, c2, c3⟩) =
      Mat2Int.add (Mat2Int.mul ⟨a0, a1, a2, a3⟩ ⟨b0, b1, b2, b3⟩)
        (Mat2Int.mul ⟨a0, a1, a2, a3⟩ ⟨c0, c1, c2, c3⟩)
    simp only [Mat2Int.mul, Mat2Int.add, Mat2Int.mk.injEq]
    exact ⟨by ring, by ring, by ring, by ring⟩
  right_distrib A B C := by
    rcases A with ⟨a0, a1, a2, a3⟩; rcases B with ⟨b0, b1, b2, b3⟩; rcases C with ⟨c0, c1, c2, c3⟩
    show Mat2Int.mul (Mat2Int.add ⟨a0, a1, a2, a3⟩ ⟨b0, b1, b2, b3⟩) ⟨c0, c1, c2, c3⟩ =
      Mat2Int.add (Mat2Int.mul ⟨a0, a1, a2, a3⟩ ⟨c0, c1, c2, c3⟩)
        (Mat2Int.mul ⟨b0, b1, b2, b3⟩ ⟨c0, c1, c2, c3⟩)
    simp only [Mat2Int.mul, Mat2Int.add, Mat2Int.mk.injEq]
    exact ⟨by ring, by ring, by ring, by ring⟩

/-- Concrete noncommuting upper/lower-triangular `2 × 2` shear matrices `X` and `Y`. -/
def matX : Mat2Int := ⟨1, 1, 0, 1⟩

/-- Second concrete noncommuting `2 × 2` shear matrix `Y`. -/
def matY : Mat2Int := ⟨1, 0, 1, 1⟩

/-- Witness that `Mat2Int` multiplication is genuinely noncommutative (`X * Y ≠ Y * X`). -/
theorem mat2Int_noncomm_witness : matX * matY ≠ matY * matX := by decide

/-- Concrete `decide` witness verifying both `s3L` (explicitly exercising the repaired `A_3(x_2)`
parameter slot `1`) and `s3R` skeleton compositions in `emitCompStep`. -/
theorem ghjl15_lemma21_s3L_s3R_witness :
    let rules0 : List (MonadicRule (ArithLeaf 2) ArithOp) :=
      [.id1, .leaf (.var ⟨0, by decide⟩), .leaf (.var ⟨1, by decide⟩), .leaf .one]
    -- `sB = +(x_0, x_1)`, `sC = *(x_0, x_1)`
    let sAdd : Skel ArithOp := .s2 .add 0 0 0
    let sMul : Skel ArithOp := .s2 .mul 0 0 0
    -- Left-branching rank-3 skeleton `s3L`: `+(*(x_0, x_1), x_2)`
    let stepL := emitCompStep rules0 sAdd sMul 0
    -- Plug `x_1 := var 1` (slot 1, exercising repaired `A_3(x_2)`!) then `x_0 := var 0`, `x_2 := 1`
    let stepL1 := emitCompStep stepL.1 stepL.2 (.s0 2) 1
    let stepL2 := emitCompStep stepL1.1 stepL1.2 (.s0 1) 0
    let stepL3 := emitCompStep stepL2.1 stepL2.2 (.s0 3) 0
    -- Right-branching rank-3 skeleton `s3R`: `+(x_0, *(x_1, x_2))`
    let stepR := emitCompStep rules0 sAdd sMul 1
    let stepR1 := emitCompStep stepR.1 stepR.2 (.s0 2) 1
    let stepR2 := emitCompStep stepR1.1 stepR1.2 (.s0 1) 0
    let stepR3 := emitCompStep stepR2.1 stepR2.2 (.s0 3) 0
    let mL : MonadicTSLP (ArithLeaf 2) ArithOp :=
      { rules := stepL3.1, start := match stepL3.2 with | .s0 a => a | _ => 0 }
    let mR : MonadicTSLP (ArithLeaf 2) ArithOp :=
      { rules := stepR3.1, start := match stepR3.2 with | .s0 a => a | _ => 0 }
    mL.eval .zero = .bin .add (.bin .mul (.leaf (.var ⟨0, by decide⟩)) (.leaf (.var ⟨1, by decide⟩)))
      (.leaf .one) ∧
    mR.eval .zero = .bin .add (.leaf (.var ⟨0, by decide⟩))
      (.bin .mul (.leaf (.var ⟨1, by decide⟩)) (.leaf .one)) := by
  decide

/-- End-to-end concrete `Mat2Int` `decide` witness for **Lemma 22 / Theorem 23** plus a
noncommutative factor-swap negative control: compiles `F = (y_0 * y_1) + 1` from a rank-`3`
`CNFTSLP` through `cnfToMonadic` and `monadicToCircuitRaw`, verifying exact matrix agreement on
`(matX, matY)` and strict separation under swapping `(matX, matY) ↦ (matY, matX)`. -/
theorem ghjl15_theorem23_mat2Int_witness :
    let F : NCArithFormula 2 :=
      .bin .add (.bin .mul (.leaf (.var ⟨0, by decide⟩)) (.leaf (.var ⟨1, by decide⟩))) (.leaf .one)
    let G : CNFTSLP (BinSym (ArithLeaf 2) ArithOp) :=
      { rules :=
          [ .term (.op .add) 2
          , .term (.op .mul) 2
          , .comp 0 1 0
          , .term (.leaf (.var ⟨0, by decide⟩)) 0
          , .term (.leaf (.var ⟨1, by decide⟩)) 0
          , .term (.leaf .one) 0
          , .comp 2 4 1
          , .comp 6 3 0
          , .comp 7 5 0 ]
        start := 8
        start_lt := by decide
        wf := by
          intro i r hr
          have hi : i < 9 := (List.getElem?_eq_some_iff.mp hr).1
          have hcases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 := by
            omega
          rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            (simp at hr; subst hr; simp [CNFRule.ValidBelow]) }
    let M := cnfToMonadic G
    let raw := monadicToCircuitRaw M
    let envXY : Fin 2 → Mat2Int := fun i => if i.val = 0 then matX else matY
    let envYX : Fin 2 → Mat2Int := fun i => if i.val = 0 then matY else matX
    M.eval .zero = F ∧
    circuitEvalFuel envXY raw.1 (raw.2 + 1) raw.2 = F.eval envXY ∧
    circuitEvalFuel envXY raw.1 (raw.2 + 1) raw.2 = ⟨3, 1, 1, 2⟩ ∧
    circuitEvalFuel envYX raw.1 (raw.2 + 1) raw.2 = F.eval envYX ∧
    circuitEvalFuel envXY raw.1 (raw.2 + 1) raw.2 ≠
      circuitEvalFuel envYX raw.1 (raw.2 + 1) raw.2 := by
  decide

end PNP.GHJL15NoncommCircuitTheorem
