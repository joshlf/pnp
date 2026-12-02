/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.AlogtimeAndBFVPCore

/-!
# Finite Binary Expression Trees and Parallel Rake-and-Compress Tree Contraction

This module formalizes Miller–Reif (1985/1989) and Buss's (1993) deterministic parallel
`RAKE`-and-`COMPRESS` tree contraction engine on finite binary expression trees:

1. **2-Bit Unary Partial-Evaluation Summaries (`LinearSummary`) & Binary Operators (`BinOp`):**
   - `LinearSummary` represents every unary Boolean function `Bool → Bool` by its 2-bit truth
     table `(onFalse, onTrue) = (f false, f true)`, forming an exact finite monoid under
     `LinearSummary.comp` and `LinearSummary.id` (`comp_assoc`, `id_comp`, `comp_id`), with an
     explicit isomorphism to `PNP.AlogtimeAndBFVP.UnaryBoolFn`.
   - `BinOp` (`andOp`, `orOp`, `impOp`) supports exact partial evaluation into `LinearSummary`
     from either side (`partialLeft`, `partialRight`).
2. **Polymorphic Expression Trees (`BinTree α β`), Contexts (`BinTreeCtx`), & Contraction Algebras:**
   - `BinTree α β` represents finite binary expression trees with leaf payloads `α`, degree-1
     edge-summary nodes labeled by `β`, and binary internal nodes labeled by `BinOp`, equipped with
     exact `size`, `leaves`, `internalCount`, `depth`, shape erasure `shape`, and one-hole tree
     contexts `BinTreeCtx α β` whose semantics factor through `LinearSummary`.
   - `ContractionAlg α β` abstracts the local algebraic operations required by parallel `COMPRESS`
     and `RAKE`, supporting ground Boolean evaluation (`boolAlg`), shape-only analysis (`unitAlg`),
     and sound homomorphic interpretations (`SoundContractionAlg`) reused in circuit compilation
     and symbolic formula balancing.
3. **Parallel `COMPRESS` + `RAKE` Rounds, Exact Semantic Preservation, & Geometric Contraction:**
   - `compressStep` simultaneously contracts maximal disjoint adjacent pairs along every degree-1
     `unary` chain by composing adjacent `β` labels; `rakeStep` simultaneously absorbs every leaf
     child into its parent (collapsing `unary (leaf)` and `node (leaf) (leaf)` into leaves, and
     `node (leaf) r` / `node l (leaf)` into `unary` summary nodes).
   - `rakeCompressStep alg T := rakeStep alg (compressStep alg T)` preserves evaluation exactly
     and constructively (`rakeCompress_eval_eq`, choice-free).
   - **Exact Geometric Size Shrinking (`rakeCompress_size_shrink`):** for every tree `T`,
     `4 * ((rakeCompressStep alg T).size - 1) ≤ 3 * (T.size - 1)` (with strict `4 * r + 3 ≤ 3 * s`
     on binary nodes and `4 * r + 2 ≤ 3 * s` on unary nodes), implying termination in at most
     `rakeCompressRounds T.size = 3 * Nat.log2 T.size + 3` parallel rounds
     (`rakeCompress_terminates_log`) and linear total work across all rounds
     (`rakeCompressActiveWork_le`, `rakeCompressTotalWork_le`).

## Primary References

- G. L. Miller and J. H. Reif, *Parallel tree contraction and its application*, FOCS 1985,
  pp. 478–489; *Parallel tree contraction part 1: Fundamentals*, Adv. Comput. Res. 5 (1989),
  pp. 47–72.
- S. R. Buss, *Algorithms for Boolean formula evaluation and for tree contraction*, in
  *Arithmetic, Proof Theory, and Computational Complexity* (P. Clote & J. Krajíček, eds.),
  Oxford University Press, 1993, pp. 96–115.

All definitions are computable and all proofs rely solely on Lean's standard axioms
(`[propext, Quot.sound, Classical.choice]`), with semantic preservation (`rakeCompress_eval_eq`,
`rakeCompressIter_eval_eq`) and the `3/4` size-shrinking theorem (`rakeCompress_size_shrink`)
entirely choice-free.
-/

namespace PNP.TreeContraction

open PNP.AlogtimeAndBFVP (BoolFormula UnaryBoolFn bfvpEval bfvpEvalWord)
open PNP.OracleCircuit (Word lookup)

/-! ## Section 1: Binary Operators (`BinOp`) & 2-Bit `LinearSummary` Monoid Algebra -/

/-- Binary Boolean connectives supported at internal nodes of a `BinTree`. -/
inductive BinOp : Type where
  | andOp
  | orOp
  | impOp
  deriving DecidableEq, Repr

/-- Exact Boolean semantics of a `BinOp`. -/
def BinOp.apply : BinOp → Bool → Bool → Bool
  | .andOp, a, b => a && b
  | .orOp, a, b => a || b
  | .impOp, a, b => (!a) || b

/-- Exact 2-bit table representing a unary Boolean partial-evaluation summary `f : Bool → Bool`
as `(onFalse, onTrue) = (f false, f true)`. -/
structure LinearSummary : Type where
  -- Value returned when the single unknown child evaluates to `false`.
  onFalse : Bool
  -- Value returned when the single unknown child evaluates to `true`.
  onTrue : Bool
  deriving DecidableEq, Repr

/-- Evaluate a `LinearSummary` on a Boolean argument. -/
def LinearSummary.apply (s : LinearSummary) (b : Bool) : Bool :=
  if b then s.onTrue else s.onFalse

/-- Identity summary `fun b => b`. -/
def LinearSummary.id : LinearSummary := ⟨false, true⟩

/-- Negation summary `fun b => !b`. -/
def LinearSummary.neg : LinearSummary := ⟨true, false⟩

/-- Constant summary `fun _ => c`. -/
def LinearSummary.const (c : Bool) : LinearSummary := ⟨c, c⟩

/-- Composition `s₁ ∘ s₂` of two unary Boolean summaries (`(s₁.comp s₂).apply b = s₁.apply (s₂.apply b)`). -/
def LinearSummary.comp (s₁ s₂ : LinearSummary) : LinearSummary :=
  ⟨s₁.apply s₂.onFalse, s₁.apply s₂.onTrue⟩

/-- Partial evaluation `fun x => op.apply a x` with a fixed left operand `a`. -/
def BinOp.partialLeft : BinOp → Bool → LinearSummary
  | .andOp, a => ⟨false, a⟩
  | .orOp, a => ⟨a, true⟩
  | .impOp, a => ⟨!a, true⟩

/-- Partial evaluation `fun x => op.apply x b` with a fixed right operand `b`. -/
def BinOp.partialRight : BinOp → Bool → LinearSummary
  | .andOp, b => ⟨false, b⟩
  | .orOp, b => ⟨b, true⟩
  | .impOp, b => ⟨true, b⟩

/-- Extensionality for `LinearSummary`: two summaries with identical truth tables are equal. -/
theorem LinearSummary.ext {s₁ s₂ : LinearSummary} (h : ∀ b : Bool, s₁.apply b = s₂.apply b) :
    s₁ = s₂ := by
  cases s₁; cases s₂
  have hf := h false
  have ht := h true
  simp only [LinearSummary.apply, Bool.false_eq_true, ↓reduceIte] at hf ht
  subst hf; subst ht; rfl

/-- Applying `LinearSummary.id` returns its argument unchanged. -/
@[simp] theorem LinearSummary.apply_id (b : Bool) : LinearSummary.id.apply b = b := by
  cases b <;> rfl

/-- Applying `LinearSummary.neg` negates its argument. -/
@[simp] theorem LinearSummary.apply_neg (b : Bool) : LinearSummary.neg.apply b = !b := by
  cases b <;> rfl

/-- Applying `LinearSummary.const c` always returns `c`. -/
@[simp] theorem LinearSummary.apply_const (c b : Bool) : (LinearSummary.const c).apply b = c := by
  cases b <;> rfl

/-- Composition of `LinearSummary` agrees with function composition. -/
@[simp] theorem LinearSummary.apply_comp (s₁ s₂ : LinearSummary) (b : Bool) :
    (s₁.comp s₂).apply b = s₁.apply (s₂.apply b) := by
  cases b <;> rfl

/-- `LinearSummary.comp` is strictly associative. -/
theorem LinearSummary.comp_assoc (s₁ s₂ s₃ : LinearSummary) :
    (s₁.comp s₂).comp s₃ = s₁.comp (s₂.comp s₃) :=
  LinearSummary.ext fun b => by simp only [LinearSummary.apply_comp]

/-- Left identity law for `LinearSummary.comp`. -/
@[simp] theorem LinearSummary.id_comp (s : LinearSummary) :
    LinearSummary.id.comp s = s :=
  LinearSummary.ext fun b => by simp only [LinearSummary.apply_comp, LinearSummary.apply_id]

/-- Right identity law for `LinearSummary.comp`. -/
@[simp] theorem LinearSummary.comp_id (s : LinearSummary) :
    s.comp LinearSummary.id = s :=
  LinearSummary.ext fun b => by simp only [LinearSummary.apply_comp, LinearSummary.apply_id]

/-- Absorbing law: composing on the left with a constant summary yields a constant summary. -/
@[simp] theorem LinearSummary.const_comp (c : Bool) (s : LinearSummary) :
    (LinearSummary.const c).comp s = LinearSummary.const c :=
  LinearSummary.ext fun b => by simp only [LinearSummary.apply_comp, LinearSummary.apply_const]

/-- Evaluating a summary on a constant summary yields a constant summary. -/
@[simp] theorem LinearSummary.comp_const (s : LinearSummary) (c : Bool) :
    s.comp (LinearSummary.const c) = LinearSummary.const (s.apply c) :=
  LinearSummary.ext fun b => by simp only [LinearSummary.apply_comp, LinearSummary.apply_const]

/-- `BinOp.partialLeft` faithfully represents `fun x => op.apply a x`. -/
@[simp] theorem BinOp.apply_partialLeft (op : BinOp) (a b : Bool) :
    (op.partialLeft a).apply b = op.apply a b := by
  cases op <;> cases a <;> cases b <;> rfl

/-- `BinOp.partialRight` faithfully represents `fun x => op.apply x b`. -/
@[simp] theorem BinOp.apply_partialRight (op : BinOp) (a b : Bool) :
    (op.partialRight b).apply a = op.apply a b := by
  cases op <;> cases a <;> cases b <;> rfl

/-- Convert a `LinearSummary` to `PNP.AlogtimeAndBFVP.UnaryBoolFn`. -/
def LinearSummary.toUnaryBoolFn (s : LinearSummary) : UnaryBoolFn :=
  ⟨s.onFalse, s.onTrue⟩

/-- Convert a `PNP.AlogtimeAndBFVP.UnaryBoolFn` to a `LinearSummary`. -/
def LinearSummary.ofUnaryBoolFn (f : UnaryBoolFn) : LinearSummary :=
  ⟨f.onFalse, f.onTrue⟩

/-- Left inverse between `LinearSummary` and `UnaryBoolFn`. -/
@[simp] theorem LinearSummary.ofUnaryBoolFn_toUnaryBoolFn (s : LinearSummary) :
    LinearSummary.ofUnaryBoolFn s.toUnaryBoolFn = s := by
  cases s; rfl

/-- Right inverse between `LinearSummary` and `UnaryBoolFn`. -/
@[simp] theorem LinearSummary.toUnaryBoolFn_ofUnaryBoolFn (f : UnaryBoolFn) :
    (LinearSummary.ofUnaryBoolFn f).toUnaryBoolFn = f := by
  cases f; rfl

/-- `toUnaryBoolFn` preserves Boolean evaluation. -/
@[simp] theorem LinearSummary.toUnaryBoolFn_apply (s : LinearSummary) (b : Bool) :
    s.toUnaryBoolFn.apply b = s.apply b := by
  cases b <;> rfl

/-- `toUnaryBoolFn` is a monoid homomorphism onto `UnaryBoolFn.comp`. -/
@[simp] theorem LinearSummary.toUnaryBoolFn_comp (s₁ s₂ : LinearSummary) :
    (s₁.comp s₂).toUnaryBoolFn = s₁.toUnaryBoolFn.comp s₂.toUnaryBoolFn := by
  cases s₁; cases s₂; rfl

/-! ## Section 2: Binary Expression Trees (`BinTree α β`), Contexts, & Contraction Algebras -/

/-- Finite binary expression tree with leaf payloads `α`, unary edge-summary labels `β`,
and binary internal connectives `BinOp`. -/
inductive BinTree (α β : Type) : Type where
  | leaf (val : α)
  | unary (lbl : β) (child : BinTree α β)
  | node (op : BinOp) (left right : BinTree α β)
  deriving DecidableEq, Repr

/-- Total node count `|T|` of a `BinTree` (`≥ 1`). -/
def BinTree.size {α β : Type} : BinTree α β → Nat
  | .leaf _ => 1
  | .unary _ t => t.size + 1
  | .node _ l r => l.size + r.size + 1

/-- Leaf count `leaves(T)` of a `BinTree` (`≥ 1`). -/
def BinTree.leaves {α β : Type} : BinTree α β → Nat
  | .leaf _ => 1
  | .unary _ t => t.leaves
  | .node _ l r => l.leaves + r.leaves

/-- Internal-node count (`unary` + `node`) of a `BinTree`. -/
def BinTree.internalCount {α β : Type} : BinTree α β → Nat
  | .leaf _ => 0
  | .unary _ t => t.internalCount + 1
  | .node _ l r => l.internalCount + r.internalCount + 1

/-- Height / edge depth of a `BinTree` (`0` on leaves). -/
def BinTree.depth {α β : Type} : BinTree α β → Nat
  | .leaf _ => 0
  | .unary _ t => t.depth + 1
  | .node _ l r => max l.depth r.depth + 1

/-- Boolean predicate recognizing leaf trees. -/
def BinTree.isLeaf {α β : Type} : BinTree α β → Bool
  | .leaf _ => true
  | .unary _ _ | .node _ _ _ => false

/-- Extract the value of a leaf, returning `default` on non-leaves. -/
def BinTree.rootVal {α β : Type} (default : α) : BinTree α β → α
  | .leaf v => v
  | .unary _ _ | .node _ _ _ => default

/-- Functorial label map preserving exact tree topology. -/
def BinTree.mapLabels {α β α' β' : Type} (f : α → α') (g : β → β') :
    BinTree α β → BinTree α' β'
  | .leaf v => .leaf (f v)
  | .unary lbl t => .unary (g lbl) (t.mapLabels f g)
  | .node op l r => .node op (l.mapLabels f g) (r.mapLabels f g)

/-- Erase all leaf and unary labels, retaining only the underlying tree topology. -/
def BinTree.shape {α β : Type} (T : BinTree α β) : BinTree Unit Unit :=
  T.mapLabels (fun _ => ()) (fun _ => ())

/-- Every `BinTree` has positive node count (`1 ≤ T.size`). -/
theorem BinTree.size_pos {α β : Type} : ∀ T : BinTree α β, 1 ≤ T.size
  | .leaf _ => Nat.le_refl 1
  | .unary _ _ | .node _ _ _ => by dsimp only [BinTree.size]; omega

/-- Every `BinTree` has positive leaf count (`1 ≤ T.leaves`). -/
theorem BinTree.leaves_pos {α β : Type} : ∀ T : BinTree α β, 1 ≤ T.leaves
  | .leaf _ => Nat.le_refl 1
  | .unary _ t => t.leaves_pos
  | .node _ l r => by
      have hl := l.leaves_pos; have hr := r.leaves_pos
      dsimp only [BinTree.leaves]; omega

/-- Exact decomposition `|T| = leaves(T) + internalCount(T)`. -/
theorem BinTree.size_eq_leaves_add_internal {α β : Type} :
    ∀ T : BinTree α β, T.size = T.leaves + T.internalCount
  | .leaf _ => rfl
  | .unary _ t => by
      have ht := t.size_eq_leaves_add_internal
      dsimp only [BinTree.size, BinTree.leaves, BinTree.internalCount]; omega
  | .node _ l r => by
      have hl := l.size_eq_leaves_add_internal
      have hr := r.size_eq_leaves_add_internal
      dsimp only [BinTree.size, BinTree.leaves, BinTree.internalCount]; omega

/-- Leaf count never exceeds total node count. -/
theorem BinTree.leaves_le_size {α β : Type} (T : BinTree α β) : T.leaves ≤ T.size := by
  rw [T.size_eq_leaves_add_internal]; omega

/-- Depth is strictly less than total node count. -/
theorem BinTree.depth_lt_size {α β : Type} : ∀ T : BinTree α β, T.depth < T.size
  | .leaf _ => Nat.zero_lt_one
  | .unary _ t => by
      have ht := t.depth_lt_size
      dsimp only [BinTree.depth, BinTree.size]; omega
  | .node _ l r => by
      have hl := l.depth_lt_size; have hr := r.depth_lt_size
      dsimp only [BinTree.depth, BinTree.size]; omega

/-- A `BinTree` has `size = 1` if and only if it is a `.leaf`. -/
theorem BinTree.isLeaf_iff_size_eq_one {α β : Type} :
    ∀ T : BinTree α β, T.isLeaf = true ↔ T.size = 1
  | .leaf _ => ⟨fun _ => rfl, fun _ => rfl⟩
  | .unary _ t => by
      have ht := t.size_pos
      simp only [BinTree.isLeaf, BinTree.size, Bool.false_eq_true, false_iff]; omega
  | .node _ l r => by
      have hl := l.size_pos; have hr := r.size_pos
      simp only [BinTree.isLeaf, BinTree.size, Bool.false_eq_true, false_iff]; omega

/-- Every size-1 `BinTree` is a `.leaf`. -/
theorem BinTree.eq_leaf_of_size_eq_one {α β : Type} :
    ∀ {T : BinTree α β}, T.size = 1 → ∃ v, T = .leaf v
  | .leaf v, _ => ⟨v, rfl⟩
  | .unary _ t, h => by have := t.size_pos; dsimp only [BinTree.size] at h; omega
  | .node _ l r, h => by have := l.size_pos; have := r.size_pos; dsimp only [BinTree.size] at h; omega

/-- `mapLabels` preserves exact node count `size`. -/
@[simp] theorem BinTree.size_mapLabels {α β α' β' : Type} (f : α → α') (g : β → β') :
    ∀ T : BinTree α β, (T.mapLabels f g).size = T.size
  | .leaf _ => rfl
  | .unary _ t => congrArg Nat.succ (t.size_mapLabels f g)
  | .node _ l r => by
      dsimp only [BinTree.mapLabels, BinTree.size]
      rw [l.size_mapLabels f g, r.size_mapLabels f g]

/-- `mapLabels` preserves exact leaf count. -/
@[simp] theorem BinTree.leaves_mapLabels {α β α' β' : Type} (f : α → α') (g : β → β') :
    ∀ T : BinTree α β, (T.mapLabels f g).leaves = T.leaves
  | .leaf _ => rfl
  | .unary _ t => t.leaves_mapLabels f g
  | .node _ l r => by
      dsimp only [BinTree.mapLabels, BinTree.leaves]
      rw [l.leaves_mapLabels f g, r.leaves_mapLabels f g]

/-- `mapLabels` preserves `isLeaf`. -/
@[simp] theorem BinTree.isLeaf_mapLabels {α β α' β' : Type} (f : α → α') (g : β → β') :
    ∀ T : BinTree α β, (T.mapLabels f g).isLeaf = T.isLeaf
  | .leaf _ | .unary _ _ | .node _ _ _ => rfl

/-- Shape erasure preserves exact node count `size`. -/
@[simp] theorem BinTree.size_shape {α β : Type} (T : BinTree α β) : T.shape.size = T.size :=
  T.size_mapLabels _ _

/-- Algebraic signature needed to execute parallel `COMPRESS` and `RAKE` on `BinTree α β`. -/
structure ContractionAlg (α β : Type) : Type where
  -- Apply a unary edge summary to a leaf value.
  applyUnary : β → α → α
  -- Compose two adjacent unary edge summaries (outer first, inner second).
  compUnary : β → β → β
  -- Evaluate a binary internal node on two leaf values.
  evalBin : BinOp → α → α → α
  -- Absorb a left leaf value into its binary parent, yielding a unary summary.
  partialLeft : BinOp → α → β
  -- Absorb a right leaf value into its binary parent, yielding a unary summary.
  partialRight : BinOp → α → β

/-- Trivial shape-only contraction algebra on `Unit`. -/
def unitAlg : ContractionAlg Unit Unit where
  applyUnary _ _ := ()
  compUnary _ _ := ()
  evalBin _ _ _ := ()
  partialLeft _ _ := ()
  partialRight _ _ := ()

/-- Ground Boolean contraction algebra over `(Bool, LinearSummary)`. -/
def boolAlg : ContractionAlg Bool LinearSummary where
  applyUnary s b := s.apply b
  compUnary s₁ s₂ := s₁.comp s₂
  evalBin op a b := op.apply a b
  partialLeft op a := op.partialLeft a
  partialRight op b := op.partialRight b

/-- Bottom-up evaluation of a `BinTree α β` in any `ContractionAlg α β`. -/
def BinTree.evalAlg {α β : Type} (alg : ContractionAlg α β) : BinTree α β → α
  | .leaf v => v
  | .unary lbl t => alg.applyUnary lbl (t.evalAlg alg)
  | .node op l r => alg.evalBin op (l.evalAlg alg) (r.evalAlg alg)

/-- Ground Boolean evaluation of a `BinTree Bool LinearSummary`. -/
def BinTree.eval (T : BinTree Bool LinearSummary) : Bool :=
  T.evalAlg boolAlg

/-- A contraction algebra `alg` is sound with respect to semantic projections
`(valA : α → Bool, valB : β → LinearSummary)` when all five operations commute with `boolAlg`. -/
structure SoundContractionAlg {α β : Type} (alg : ContractionAlg α β)
    (valA : α → Bool) (valB : β → LinearSummary) : Prop where
  -- `applyUnary` commutes with `LinearSummary.apply`.
  applyUnary_sound : ∀ f x, valA (alg.applyUnary f x) = (valB f).apply (valA x)
  -- `compUnary` commutes with `LinearSummary.comp`.
  compUnary_sound : ∀ f g, valB (alg.compUnary f g) = (valB f).comp (valB g)
  -- `evalBin` commutes with `BinOp.apply`.
  evalBin_sound : ∀ op x y, valA (alg.evalBin op x y) = op.apply (valA x) (valA y)
  -- `partialLeft` commutes with `BinOp.partialLeft`.
  partialLeft_sound : ∀ op x, valB (alg.partialLeft op x) = op.partialLeft (valA x)
  -- `partialRight` commutes with `BinOp.partialRight`.
  partialRight_sound : ∀ op y, valB (alg.partialRight op y) = op.partialRight (valA y)

/-- `boolAlg` is trivially sound with respect to the identity projections. -/
theorem boolAlg_sound : SoundContractionAlg boolAlg (fun b => b) (fun s => s) where
  applyUnary_sound _ _ := rfl
  compUnary_sound _ _ := rfl
  evalBin_sound _ _ _ := rfl
  partialLeft_sound _ _ := rfl
  partialRight_sound _ _ := rfl

/-- Evaluation under any sound `ContractionAlg` agrees with mapped ground Boolean evaluation. -/
theorem BinTree.evalAlg_sound {α β : Type} {alg : ContractionAlg α β}
    {valA : α → Bool} {valB : β → LinearSummary}
    (hs : SoundContractionAlg alg valA valB) :
    ∀ T : BinTree α β, valA (T.evalAlg alg) = (T.mapLabels valA valB).eval
  | .leaf _ => rfl
  | .unary lbl t => by
      dsimp only [BinTree.evalAlg, BinTree.mapLabels, BinTree.eval]
      rw [hs.applyUnary_sound, t.evalAlg_sound hs]; rfl
  | .node op l r => by
      dsimp only [BinTree.evalAlg, BinTree.mapLabels, BinTree.eval]
      rw [hs.evalBin_sound, l.evalAlg_sound hs, r.evalAlg_sound hs]; rfl

/-- One-hole tree context for `BinTree α β`. -/
inductive BinTreeCtx (α β : Type) : Type where
  | hole
  | unary (lbl : β) (ctx : BinTreeCtx α β)
  | nodeL (op : BinOp) (ctx : BinTreeCtx α β) (right : BinTree α β)
  | nodeR (op : BinOp) (left : BinTree α β) (ctx : BinTreeCtx α β)
  deriving DecidableEq, Repr

/-- Plug a subtree `t` into the single hole of a `BinTreeCtx`. -/
def BinTreeCtx.plug {α β : Type} : BinTreeCtx α β → BinTree α β → BinTree α β
  | .hole, t => t
  | .unary lbl c, t => .unary lbl (c.plug t)
  | .nodeL op c r, t => .node op (c.plug t) r
  | .nodeR op l c, t => .node op l (c.plug t)

/-- Compose two one-hole tree contexts (`(c₁.comp c₂).plug t = c₁.plug (c₂.plug t)`). -/
def BinTreeCtx.comp {α β : Type} : BinTreeCtx α β → BinTreeCtx α β → BinTreeCtx α β
  | .hole, d => d
  | .unary lbl c, d => .unary lbl (c.comp d)
  | .nodeL op c r, d => .nodeL op (c.comp d) r
  | .nodeR op l c, d => .nodeR op l (c.comp d)

/-- Node weight contributed by a tree context outside its hole (`0` for `.hole`). -/
def BinTreeCtx.weight {α β : Type} : BinTreeCtx α β → Nat
  | .hole => 0
  | .unary _ c => c.weight + 1
  | .nodeL _ c r => c.weight + r.size + 1
  | .nodeR _ l c => l.size + c.weight + 1

/-- Composition law for `BinTreeCtx.plug`. -/
theorem BinTreeCtx.plug_comp {α β : Type} :
    ∀ (c₁ c₂ : BinTreeCtx α β) (t : BinTree α β), (c₁.comp c₂).plug t = c₁.plug (c₂.plug t)
  | .hole, _, _ => rfl
  | .unary lbl c, d, t => congrArg (BinTree.unary lbl) (c.plug_comp d t)
  | .nodeL op c r, d, t => congrArg (fun x => BinTree.node op x r) (c.plug_comp d t)
  | .nodeR op l c, d, t => congrArg (BinTree.node op l) (c.plug_comp d t)

/-- Exact additive size identity `(c.plug t).size = c.weight + t.size`. -/
theorem BinTreeCtx.size_plug {α β : Type} :
    ∀ (c : BinTreeCtx α β) (t : BinTree α β), (c.plug t).size = c.weight + t.size
  | .hole, t => (Nat.zero_add t.size).symm
  | .unary _ c, t => by dsimp only [BinTreeCtx.plug, BinTreeCtx.weight, BinTree.size]; rw [c.size_plug t]; omega
  | .nodeL _ c r, t => by dsimp only [BinTreeCtx.plug, BinTreeCtx.weight, BinTree.size]; rw [c.size_plug t]; omega
  | .nodeR _ l c, t => by dsimp only [BinTreeCtx.plug, BinTreeCtx.weight, BinTree.size]; rw [c.size_plug t]; omega

/-- Collapse any ground `BinTreeCtx Bool LinearSummary` into its exact 2-bit `LinearSummary`. -/
def BinTreeCtx.summary : BinTreeCtx Bool LinearSummary → LinearSummary
  | .hole => LinearSummary.id
  | .unary s c => s.comp c.summary
  | .nodeL op c r => (op.partialRight r.eval).comp c.summary
  | .nodeR op l c => (op.partialLeft l.eval).comp c.summary

/-- Exact compositional evaluation of a ground tree context via its `LinearSummary`. -/
theorem BinTreeCtx.eval_plug :
    ∀ (c : BinTreeCtx Bool LinearSummary) (t : BinTree Bool LinearSummary),
      (c.plug t).eval = c.summary.apply t.eval
  | .hole, t => by simp [BinTreeCtx.plug, BinTreeCtx.summary]
  | .unary s c, t => by
      dsimp only [BinTreeCtx.plug, BinTreeCtx.summary, BinTree.eval, BinTree.evalAlg, boolAlg]
      rw [LinearSummary.apply_comp]
      exact congrArg s.apply (c.eval_plug t)
  | .nodeL op c r, t => by
      dsimp only [BinTreeCtx.plug, BinTreeCtx.summary, BinTree.eval, BinTree.evalAlg, boolAlg]
      rw [LinearSummary.apply_comp, BinOp.apply_partialRight]
      exact congrArg (fun b => op.apply b r.eval) (c.eval_plug t)
  | .nodeR op l c, t => by
      dsimp only [BinTreeCtx.plug, BinTreeCtx.summary, BinTree.eval, BinTree.evalAlg, boolAlg]
      rw [LinearSummary.apply_comp, BinOp.apply_partialLeft]
      exact congrArg (fun b => op.apply l.eval b) (c.eval_plug t)

/-- Context composition corresponds exactly to `LinearSummary.comp`. -/
theorem BinTreeCtx.summary_comp :
    ∀ (c₁ c₂ : BinTreeCtx Bool LinearSummary),
      (c₁.comp c₂).summary = c₁.summary.comp c₂.summary
  | .hole, c₂ => by simp [BinTreeCtx.comp, BinTreeCtx.summary]
  | .unary s c, c₂ => by
      dsimp only [BinTreeCtx.comp, BinTreeCtx.summary]
      rw [c.summary_comp c₂, LinearSummary.comp_assoc]
  | .nodeL op c r, c₂ => by
      dsimp only [BinTreeCtx.comp, BinTreeCtx.summary]
      rw [c.summary_comp c₂, LinearSummary.comp_assoc]
  | .nodeR op l c, c₂ => by
      dsimp only [BinTreeCtx.comp, BinTreeCtx.summary]
      rw [c.summary_comp c₂, LinearSummary.comp_assoc]

/-! ## Section 3: Parallel `COMPRESS` and `RAKE` Operations & Exact Semantic Preservation -/

/-- Parallel `COMPRESS` step: simultaneously contracts maximal disjoint adjacent pairs of `unary`
nodes along every degree-1 chain by composing their summary labels via `alg.compUnary`. -/
def compressStep {α β : Type} (alg : ContractionAlg α β) : BinTree α β → BinTree α β
  | .leaf v => .leaf v
  | .unary f (.unary g t) => .unary (alg.compUnary f g) (compressStep alg t)
  | .unary f t => .unary f (compressStep alg t)
  | .node op l r => .node op (compressStep alg l) (compressStep alg r)

/-- Parallel `RAKE` step: simultaneously absorbs every leaf child into its parent, collapsing
`unary (leaf)` and `node (leaf) (leaf)` into leaves and collapsing `node (leaf) r` /
`node l (leaf)` into `unary` partial-evaluation summary nodes. -/
def rakeStep {α β : Type} (alg : ContractionAlg α β) : BinTree α β → BinTree α β
  | .leaf v => .leaf v
  | .unary f (.leaf v) => .leaf (alg.applyUnary f v)
  | .unary f t => .unary f (rakeStep alg t)
  | .node op (.leaf a) (.leaf b) => .leaf (alg.evalBin op a b)
  | .node op (.leaf a) r => .unary (alg.partialLeft op a) (rakeStep alg r)
  | .node op l (.leaf b) => .unary (alg.partialRight op b) (rakeStep alg l)
  | .node op l r => .node op (rakeStep alg l) (rakeStep alg r)

/-- One full parallel tree-contraction round: `COMPRESS` maximal unary chains, then `RAKE` leaves. -/
def rakeCompressStep {α β : Type} (alg : ContractionAlg α β) (T : BinTree α β) : BinTree α β :=
  rakeStep alg (compressStep alg T)

/-- Iterate `k` parallel `rakeCompressStep` rounds starting from `T`. -/
def rakeCompressIter {α β : Type} (alg : ContractionAlg α β) : Nat → BinTree α β → BinTree α β
  | 0, T => T
  | k + 1, T => rakeCompressIter alg k (rakeCompressStep alg T)

/-- `compressStep` depends only on tree shape (`shape` commutes with `compressStep`). -/
theorem shape_compressStep {α β : Type} (alg : ContractionAlg α β) :
    ∀ T : BinTree α β, (compressStep alg T).shape = compressStep unitAlg T.shape
  | .leaf _ => rfl
  | .unary _ (.leaf _) => rfl
  | .unary _ (.unary _ t) =>
      congrArg (BinTree.unary ()) (shape_compressStep alg t)
  | .unary _ (.node op l r) =>
      congrArg (BinTree.unary ())
        (congrArg₂ (BinTree.node op) (shape_compressStep alg l) (shape_compressStep alg r))
  | .node op l r =>
      congrArg₂ (BinTree.node op) (shape_compressStep alg l) (shape_compressStep alg r)

/-- `rakeStep` depends only on tree shape (`shape` commutes with `rakeStep`). -/
theorem shape_rakeStep {α β : Type} (alg : ContractionAlg α β) :
    ∀ T : BinTree α β, (rakeStep alg T).shape = rakeStep unitAlg T.shape
  | .leaf _ => rfl
  | .unary _ (.leaf _) => rfl
  | .unary _ (.unary f t) =>
      congrArg (BinTree.unary ()) (shape_rakeStep alg (.unary f t))
  | .unary _ (.node op l r) =>
      congrArg (BinTree.unary ()) (shape_rakeStep alg (.node op l r))
  | .node _ (.leaf _) (.leaf _) => rfl
  | .node _ (.leaf _) (.unary f t) =>
      congrArg (BinTree.unary ()) (shape_rakeStep alg (.unary f t))
  | .node _ (.leaf _) (.node op l r) =>
      congrArg (BinTree.unary ()) (shape_rakeStep alg (.node op l r))
  | .node _ (.unary f t) (.leaf _) =>
      congrArg (BinTree.unary ()) (shape_rakeStep alg (.unary f t))
  | .node _ (.node op l r) (.leaf _) =>
      congrArg (BinTree.unary ()) (shape_rakeStep alg (.node op l r))
  | .node op (.unary f₁ t₁) (.unary f₂ t₂) =>
      congrArg₂ (BinTree.node op)
        (shape_rakeStep alg (.unary f₁ t₁)) (shape_rakeStep alg (.unary f₂ t₂))
  | .node op (.unary f₁ t₁) (.node op₂ l₂ r₂) =>
      congrArg₂ (BinTree.node op)
        (shape_rakeStep alg (.unary f₁ t₁)) (shape_rakeStep alg (.node op₂ l₂ r₂))
  | .node op (.node op₁ l₁ r₁) (.unary f₂ t₂) =>
      congrArg₂ (BinTree.node op)
        (shape_rakeStep alg (.node op₁ l₁ r₁)) (shape_rakeStep alg (.unary f₂ t₂))
  | .node op (.node op₁ l₁ r₁) (.node op₂ l₂ r₂) =>
      congrArg₂ (BinTree.node op)
        (shape_rakeStep alg (.node op₁ l₁ r₁)) (shape_rakeStep alg (.node op₂ l₂ r₂))

/-- `rakeCompressStep` commutes with shape erasure. -/
theorem shape_rakeCompressStep {α β : Type} (alg : ContractionAlg α β) (T : BinTree α β) :
    (rakeCompressStep alg T).shape = rakeCompressStep unitAlg T.shape := by
  dsimp only [rakeCompressStep]
  rw [shape_rakeStep, shape_compressStep]

/-- Iterated `rakeCompressIter` commutes with shape erasure. -/
theorem shape_rakeCompressIter {α β : Type} (alg : ContractionAlg α β) :
    ∀ (k : Nat) (T : BinTree α β),
      (rakeCompressIter alg k T).shape = rakeCompressIter unitAlg k T.shape
  | 0, _ => rfl
  | k + 1, T => by
      dsimp only [rakeCompressIter]
      rw [shape_rakeCompressIter alg k, shape_rakeCompressStep]

/-- `compressStep` preserves ground Boolean evaluation exactly (choice-free). -/
theorem compressStep_eval_eq :
    ∀ T : BinTree Bool LinearSummary, (compressStep boolAlg T).eval = T.eval
  | .leaf _ => rfl
  | .unary _ (.leaf _) => rfl
  | .unary f (.unary g t) => by
      dsimp only [compressStep, BinTree.eval, BinTree.evalAlg, boolAlg]
      rw [LinearSummary.apply_comp]
      exact congrArg (fun b => f.apply (g.apply b)) (compressStep_eval_eq t)
  | .unary f (.node op l r) => by
      dsimp only [compressStep, BinTree.eval, BinTree.evalAlg, boolAlg]
      exact congrArg f.apply
        (congrArg₂ op.apply (compressStep_eval_eq l) (compressStep_eval_eq r))
  | .node op l r => by
      dsimp only [compressStep, BinTree.eval, BinTree.evalAlg, boolAlg]
      exact congrArg₂ op.apply (compressStep_eval_eq l) (compressStep_eval_eq r)

/-- `rakeStep` preserves ground Boolean evaluation exactly (choice-free). -/
theorem rakeStep_eval_eq :
    ∀ T : BinTree Bool LinearSummary, (rakeStep boolAlg T).eval = T.eval
  | .leaf _ => rfl
  | .unary _ (.leaf _) => rfl
  | .unary f (.unary g t) =>
      congrArg f.apply (rakeStep_eval_eq (.unary g t))
  | .unary f (.node op l r) =>
      congrArg f.apply (rakeStep_eval_eq (.node op l r))
  | .node _ (.leaf _) (.leaf _) => rfl
  | .node op (.leaf a) (.unary g t) => by
      dsimp only [rakeStep, BinTree.eval, BinTree.evalAlg, boolAlg]
      rw [BinOp.apply_partialLeft]
      exact congrArg (op.apply a) (rakeStep_eval_eq (.unary g t))
  | .node op (.leaf a) (.node op₂ l₂ r₂) => by
      dsimp only [rakeStep, BinTree.eval, BinTree.evalAlg, boolAlg]
      rw [BinOp.apply_partialLeft]
      exact congrArg (op.apply a) (rakeStep_eval_eq (.node op₂ l₂ r₂))
  | .node op (.unary g t) (.leaf b) => by
      dsimp only [rakeStep, BinTree.eval, BinTree.evalAlg, boolAlg]
      rw [BinOp.apply_partialRight]
      exact congrArg (fun x => op.apply x b) (rakeStep_eval_eq (.unary g t))
  | .node op (.node op₁ l₁ r₁) (.leaf b) => by
      dsimp only [rakeStep, BinTree.eval, BinTree.evalAlg, boolAlg]
      rw [BinOp.apply_partialRight]
      exact congrArg (fun x => op.apply x b) (rakeStep_eval_eq (.node op₁ l₁ r₁))
  | .node op (.unary f₁ t₁) (.unary f₂ t₂) =>
      congrArg₂ op.apply (rakeStep_eval_eq (.unary f₁ t₁)) (rakeStep_eval_eq (.unary f₂ t₂))
  | .node op (.unary f₁ t₁) (.node op₂ l₂ r₂) =>
      congrArg₂ op.apply (rakeStep_eval_eq (.unary f₁ t₁)) (rakeStep_eval_eq (.node op₂ l₂ r₂))
  | .node op (.node op₁ l₁ r₁) (.unary f₂ t₂) =>
      congrArg₂ op.apply (rakeStep_eval_eq (.node op₁ l₁ r₁)) (rakeStep_eval_eq (.unary f₂ t₂))
  | .node op (.node op₁ l₁ r₁) (.node op₂ l₂ r₂) =>
      congrArg₂ op.apply (rakeStep_eval_eq (.node op₁ l₁ r₁)) (rakeStep_eval_eq (.node op₂ l₂ r₂))

/-- **Exact Semantic Preservation of Parallel `RAKE` + `COMPRESS` (`rakeCompress_eval_eq`):**
Every parallel contraction round preserves ground Boolean evaluation identically (choice-free). -/
theorem rakeCompress_eval_eq (T : BinTree Bool LinearSummary) :
    (rakeCompressStep boolAlg T).eval = T.eval := by
  dsimp only [rakeCompressStep]
  rw [rakeStep_eval_eq, compressStep_eval_eq]

/-- Iterated parallel `RAKE` + `COMPRESS` preserves ground Boolean evaluation for all rounds `k`. -/
theorem rakeCompressIter_eval_eq :
    ∀ (k : Nat) (T : BinTree Bool LinearSummary),
      (rakeCompressIter boolAlg k T).eval = T.eval
  | 0, _ => rfl
  | k + 1, T => by
      dsimp only [rakeCompressIter]
      rw [rakeCompressIter_eval_eq k, rakeCompress_eval_eq]

/-- Mapping a sound contraction algebra commutes with `compressStep`. -/
theorem mapLabels_compressStep_sound {α β : Type} {alg : ContractionAlg α β}
    {valA : α → Bool} {valB : β → LinearSummary}
    (hs : SoundContractionAlg alg valA valB) :
    ∀ T : BinTree α β,
      (compressStep alg T).mapLabels valA valB = compressStep boolAlg (T.mapLabels valA valB)
  | .leaf _ => rfl
  | .unary _ (.leaf _) => rfl
  | .unary f (.unary g t) => by
      dsimp only [compressStep, BinTree.mapLabels]
      rw [hs.compUnary_sound, mapLabels_compressStep_sound hs t]; rfl
  | .unary f (.node op l r) => by
      dsimp only [compressStep, BinTree.mapLabels]
      rw [mapLabels_compressStep_sound hs l, mapLabels_compressStep_sound hs r]
  | .node op l r => by
      dsimp only [compressStep, BinTree.mapLabels]
      rw [mapLabels_compressStep_sound hs l, mapLabels_compressStep_sound hs r]

/-- Mapping a sound contraction algebra commutes with `rakeStep`. -/
theorem mapLabels_rakeStep_sound {α β : Type} {alg : ContractionAlg α β}
    {valA : α → Bool} {valB : β → LinearSummary}
    (hs : SoundContractionAlg alg valA valB) :
    ∀ T : BinTree α β,
      (rakeStep alg T).mapLabels valA valB = rakeStep boolAlg (T.mapLabels valA valB)
  | .leaf _ => rfl
  | .unary f (.leaf v) => by
      dsimp only [rakeStep, BinTree.mapLabels]
      rw [hs.applyUnary_sound]; rfl
  | .unary f (.unary g t) =>
      congrArg (BinTree.unary (valB f)) (mapLabels_rakeStep_sound hs (.unary g t))
  | .unary f (.node op l r) =>
      congrArg (BinTree.unary (valB f)) (mapLabels_rakeStep_sound hs (.node op l r))
  | .node op (.leaf a) (.leaf b) => by
      dsimp only [rakeStep, BinTree.mapLabels]
      rw [hs.evalBin_sound]; rfl
  | .node op (.leaf a) (.unary g t) => by
      dsimp only [rakeStep, BinTree.mapLabels]
      rw [hs.partialLeft_sound, mapLabels_rakeStep_sound hs (.unary g t)]; rfl
  | .node op (.leaf a) (.node op₂ l₂ r₂) => by
      dsimp only [rakeStep, BinTree.mapLabels]
      rw [hs.partialLeft_sound, mapLabels_rakeStep_sound hs (.node op₂ l₂ r₂)]; rfl
  | .node op (.unary g t) (.leaf b) => by
      dsimp only [rakeStep, BinTree.mapLabels]
      rw [hs.partialRight_sound, mapLabels_rakeStep_sound hs (.unary g t)]; rfl
  | .node op (.node op₁ l₁ r₁) (.leaf b) => by
      dsimp only [rakeStep, BinTree.mapLabels]
      rw [hs.partialRight_sound, mapLabels_rakeStep_sound hs (.node op₁ l₁ r₁)]; rfl
  | .node op (.unary f₁ t₁) (.unary f₂ t₂) =>
      congrArg₂ (BinTree.node op)
        (mapLabels_rakeStep_sound hs (.unary f₁ t₁)) (mapLabels_rakeStep_sound hs (.unary f₂ t₂))
  | .node op (.unary f₁ t₁) (.node op₂ l₂ r₂) =>
      congrArg₂ (BinTree.node op)
        (mapLabels_rakeStep_sound hs (.unary f₁ t₁)) (mapLabels_rakeStep_sound hs (.node op₂ l₂ r₂))
  | .node op (.node op₁ l₁ r₁) (.unary f₂ t₂) =>
      congrArg₂ (BinTree.node op)
        (mapLabels_rakeStep_sound hs (.node op₁ l₁ r₁)) (mapLabels_rakeStep_sound hs (.unary f₂ t₂))
  | .node op (.node op₁ l₁ r₁) (.node op₂ l₂ r₂) =>
      congrArg₂ (BinTree.node op)
        (mapLabels_rakeStep_sound hs (.node op₁ l₁ r₁)) (mapLabels_rakeStep_sound hs (.node op₂ l₂ r₂))

/-- Any sound `ContractionAlg` commutes with `rakeCompressIter` under semantic projection. -/
theorem mapLabels_rakeCompressIter_sound {α β : Type} {alg : ContractionAlg α β}
    {valA : α → Bool} {valB : β → LinearSummary}
    (hs : SoundContractionAlg alg valA valB) :
    ∀ (k : Nat) (T : BinTree α β),
      (rakeCompressIter alg k T).mapLabels valA valB =
        rakeCompressIter boolAlg k (T.mapLabels valA valB)
  | 0, _ => rfl
  | k + 1, T => by
      dsimp only [rakeCompressIter, rakeCompressStep]
      rw [mapLabels_rakeCompressIter_sound hs k, mapLabels_rakeStep_sound hs,
        mapLabels_compressStep_sound hs]

/-! ## Section 4: Exact Geometric Size Shrinking (`≤ 3/4`), `O(log |T|)` Rounds, & `O(|T|)` Work -/

/-- `compressStep` preserves the leaf/non-leaf root classification. -/
theorem compressStep_isLeaf {α β : Type} (alg : ContractionAlg α β) :
    ∀ T : BinTree α β, (compressStep alg T).isLeaf = T.isLeaf
  | .leaf _ => rfl
  | .unary _ (.leaf _) => rfl
  | .unary _ (.unary _ _) => rfl
  | .unary _ (.node _ _ _) => rfl
  | .node _ _ _ => rfl

/-- `compressStep` never increases tree size. -/
theorem compressStep_size_le {α β : Type} (alg : ContractionAlg α β) :
    ∀ T : BinTree α β, (compressStep alg T).size ≤ T.size
  | .leaf _ => Nat.le_refl 1
  | .unary _ (.leaf _) => Nat.le_refl 2
  | .unary _ (.unary _ t) => by
      have ht := compressStep_size_le alg t
      dsimp only [compressStep, BinTree.size]; omega
  | .unary _ (.node op l r) => by
      have hl := compressStep_size_le alg l
      have hr := compressStep_size_le alg r
      dsimp only [compressStep, BinTree.size]; omega
  | .node _ l r => by
      have hl := compressStep_size_le alg l
      have hr := compressStep_size_le alg r
      dsimp only [compressStep, BinTree.size]; omega

/-- `rakeStep` never increases tree size. -/
theorem rakeStep_size_le {α β : Type} (alg : ContractionAlg α β) :
    ∀ T : BinTree α β, (rakeStep alg T).size ≤ T.size
  | .leaf _ => Nat.le_refl 1
  | .unary _ (.leaf _) => by dsimp only [rakeStep, BinTree.size]; omega
  | .unary _ (.unary g t) => by
      have h := rakeStep_size_le alg (.unary g t)
      dsimp only [rakeStep, BinTree.size] at h ⊢; omega
  | .unary _ (.node op l r) => by
      have h := rakeStep_size_le alg (.node op l r)
      dsimp only [rakeStep, BinTree.size] at h ⊢; omega
  | .node _ (.leaf _) (.leaf _) => by dsimp only [rakeStep, BinTree.size]; omega
  | .node _ (.leaf _) (.unary g t) => by
      have h := rakeStep_size_le alg (.unary g t)
      dsimp only [rakeStep, BinTree.size] at h ⊢; omega
  | .node _ (.leaf _) (.node op l r) => by
      have h := rakeStep_size_le alg (.node op l r)
      dsimp only [rakeStep, BinTree.size] at h ⊢; omega
  | .node _ (.unary g t) (.leaf _) => by
      have h := rakeStep_size_le alg (.unary g t)
      dsimp only [rakeStep, BinTree.size] at h ⊢; omega
  | .node _ (.node op l r) (.leaf _) => by
      have h := rakeStep_size_le alg (.node op l r)
      dsimp only [rakeStep, BinTree.size] at h ⊢; omega
  | .node _ (.unary f₁ t₁) (.unary f₂ t₂) => by
      have h1 := rakeStep_size_le alg (.unary f₁ t₁)
      have h2 := rakeStep_size_le alg (.unary f₂ t₂)
      dsimp only [rakeStep, BinTree.size] at h1 h2 ⊢; omega
  | .node _ (.unary f₁ t₁) (.node op₂ l₂ r₂) => by
      have h1 := rakeStep_size_le alg (.unary f₁ t₁)
      have h2 := rakeStep_size_le alg (.node op₂ l₂ r₂)
      dsimp only [rakeStep, BinTree.size] at h1 h2 ⊢; omega
  | .node _ (.node op₁ l₁ r₁) (.unary f₂ t₂) => by
      have h1 := rakeStep_size_le alg (.node op₁ l₁ r₁)
      have h2 := rakeStep_size_le alg (.unary f₂ t₂)
      dsimp only [rakeStep, BinTree.size] at h1 h2 ⊢; omega
  | .node _ (.node op₁ l₁ r₁) (.node op₂ l₂ r₂) => by
      have h1 := rakeStep_size_le alg (.node op₁ l₁ r₁)
      have h2 := rakeStep_size_le alg (.node op₂ l₂ r₂)
      dsimp only [rakeStep, BinTree.size] at h1 h2 ⊢; omega

/-- Helper: `rakeStep` on a `unary` whose child is a non-leaf keeps the outer `unary`. -/
private theorem rakeStep_unary_nonLeaf {α β : Type} (alg : ContractionAlg α β)
    (f : β) {t : BinTree α β} (h : t.isLeaf = false) :
    (rakeStep alg (.unary f t)).size = (rakeStep alg t).size + 1 := by
  cases t with
  | leaf _ => simp [BinTree.isLeaf] at h
  | unary _ _ => rfl
  | node _ _ _ => rfl

/-- Helper: `rakeStep` on a `node` with left leaf and right non-leaf yields size `1 + (rakeStep r).size`. -/
private theorem rakeStep_node_leaf_nonLeaf {α β : Type} (alg : ContractionAlg α β)
    (op : BinOp) (a : α) {r : BinTree α β} (h : r.isLeaf = false) :
    (rakeStep alg (.node op (.leaf a) r)).size = (rakeStep alg r).size + 1 := by
  cases r with
  | leaf _ => simp [BinTree.isLeaf] at h
  | unary _ _ => rfl
  | node _ _ _ => rfl

/-- Helper: `rakeStep` on a `node` with left non-leaf and right leaf yields size `1 + (rakeStep l).size`. -/
private theorem rakeStep_node_nonLeaf_leaf {α β : Type} (alg : ContractionAlg α β)
    (op : BinOp) {l : BinTree α β} (b : α) (h : l.isLeaf = false) :
    (rakeStep alg (.node op l (.leaf b))).size = (rakeStep alg l).size + 1 := by
  cases l with
  | leaf _ => simp [BinTree.isLeaf] at h
  | unary _ _ => rfl
  | node _ _ _ => rfl

/-- Helper: `rakeStep` on a `node` with two non-leaf children has size
`1 + (rakeStep l).size + (rakeStep r).size`. -/
private theorem rakeStep_node_nonLeaf_nonLeaf {α β : Type} (alg : ContractionAlg α β)
    (op : BinOp) {l r : BinTree α β} (hl : l.isLeaf = false) (hr : r.isLeaf = false) :
    (rakeStep alg (.node op l r)).size = (rakeStep alg l).size + (rakeStep alg r).size + 1 := by
  cases l with
  | leaf _ => simp [BinTree.isLeaf] at hl
  | unary _ _ =>
      cases r with
      | leaf _ => simp [BinTree.isLeaf] at hr
      | unary _ _ => rfl
      | node _ _ _ => rfl
  | node _ _ _ =>
      cases r with
      | leaf _ => simp [BinTree.isLeaf] at hr
      | unary _ _ => rfl
      | node _ _ _ => rfl

/-- Exact structural potential invariant for one `rakeCompressStep` round:
- Every binary node satisfies `4 * (rakeCompressStep alg T).size + 3 ≤ 3 * T.size`;
- Every unary node satisfies `4 * (rakeCompressStep alg T).size + 2 ≤ 3 * T.size`. -/
theorem rakeCompress_size_invariant {α β : Type} (alg : ContractionAlg α β) :
    ∀ (n : Nat) (T : BinTree α β), T.size = n →
      (match T with
       | .leaf _ => True
       | .unary _ _ => 4 * (rakeCompressStep alg T).size + 2 ≤ 3 * T.size
       | .node _ _ _ => 4 * (rakeCompressStep alg T).size + 3 ≤ 3 * T.size) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
      intro T hTn
      have hNonLeaf : ∀ {U : BinTree α β}, U.size < n → U.isLeaf = false →
          4 * (rakeCompressStep alg U).size + 2 ≤ 3 * U.size := by
        intro U hU hnl
        have h := ih U.size hU U rfl
        cases U with
        | leaf _ => simp [BinTree.isLeaf] at hnl
        | unary _ _ => exact h
        | node _ _ _ => dsimp only at h; omega
      cases T with
      | leaf _ => trivial
      | unary f t =>
          cases t with
          | leaf v =>
              dsimp only [rakeCompressStep, compressStep, rakeStep, BinTree.size]; omega
          | node op l r =>
              have hnode := ih (BinTree.node op l r).size
                (by dsimp only [BinTree.size] at hTn ⊢; omega)
                (.node op l r) rfl
              dsimp only at hnode
              have hsz : (rakeCompressStep alg (.unary f (.node op l r))).size =
                  (rakeCompressStep alg (.node op l r)).size + 1 := by
                dsimp only [rakeCompressStep, compressStep]
                exact rakeStep_unary_nonLeaf alg f rfl
              rw [hsz]
              dsimp only [BinTree.size] at hnode ⊢
              omega
          | unary g u =>
              cases u with
              | leaf v =>
                  dsimp only [rakeCompressStep, compressStep, rakeStep, BinTree.size]; omega
              | unary h w =>
                  have hu := hNonLeaf (U := .unary h w)
                    (by dsimp only [BinTree.size] at hTn ⊢; omega) rfl
                  have hsz : (rakeCompressStep alg (.unary f (.unary g (.unary h w)))).size =
                      (rakeCompressStep alg (.unary h w)).size + 1 := by
                    dsimp only [rakeCompressStep, compressStep]
                    exact rakeStep_unary_nonLeaf alg (alg.compUnary f g)
                      (by rw [compressStep_isLeaf]; rfl)
                  rw [hsz]
                  dsimp only [BinTree.size] at hu ⊢
                  omega
              | node op l r =>
                  have hu := hNonLeaf (U := .node op l r)
                    (by dsimp only [BinTree.size] at hTn ⊢; omega) rfl
                  have hsz : (rakeCompressStep alg (.unary f (.unary g (.node op l r)))).size =
                      (rakeCompressStep alg (.node op l r)).size + 1 := by
                    dsimp only [rakeCompressStep, compressStep]
                    exact rakeStep_unary_nonLeaf alg (alg.compUnary f g) rfl
                  rw [hsz]
                  dsimp only [BinTree.size] at hu ⊢
                  omega
      | node op l r =>
          cases hll : l.isLeaf with
          | true =>
              cases l with
              | unary _ _ | node _ _ _ => simp [BinTree.isLeaf] at hll
              | leaf a =>
                  cases hrr : r.isLeaf with
                  | true =>
                      cases r with
                      | unary _ _ | node _ _ _ => simp [BinTree.isLeaf] at hrr
                      | leaf b =>
                          dsimp only [rakeCompressStep, compressStep, rakeStep, BinTree.size]; omega
                  | false =>
                      have hr := hNonLeaf (U := r)
                        (by dsimp only [BinTree.size] at hTn; omega) hrr
                      have hsz : (rakeCompressStep alg (.node op (.leaf a) r)).size =
                          (rakeCompressStep alg r).size + 1 := by
                        dsimp only [rakeCompressStep, compressStep]
                        exact rakeStep_node_leaf_nonLeaf alg op a
                          (by rw [compressStep_isLeaf]; exact hrr)
                      rw [hsz]
                      dsimp only [BinTree.size] at hr ⊢
                      omega
          | false =>
              cases hrr : r.isLeaf with
              | true =>
                  cases r with
                  | unary _ _ | node _ _ _ => simp [BinTree.isLeaf] at hrr
                  | leaf b =>
                      have hl := hNonLeaf (U := l)
                        (by dsimp only [BinTree.size] at hTn; omega) hll
                      have hsz : (rakeCompressStep alg (.node op l (.leaf b))).size =
                          (rakeCompressStep alg l).size + 1 := by
                        dsimp only [rakeCompressStep, compressStep]
                        exact rakeStep_node_nonLeaf_leaf alg op b
                          (by rw [compressStep_isLeaf]; exact hll)
                      rw [hsz]
                      dsimp only [BinTree.size] at hl ⊢
                      omega
              | false =>
                  have hl := hNonLeaf (U := l)
                    (by have := r.size_pos; dsimp only [BinTree.size] at hTn; omega) hll
                  have hr := hNonLeaf (U := r)
                    (by have := l.size_pos; dsimp only [BinTree.size] at hTn; omega) hrr
                  have hsz : (rakeCompressStep alg (.node op l r)).size =
                      (rakeCompressStep alg l).size + (rakeCompressStep alg r).size + 1 := by
                    dsimp only [rakeCompressStep, compressStep]
                    exact rakeStep_node_nonLeaf_nonLeaf alg op
                      (by rw [compressStep_isLeaf]; exact hll)
                      (by rw [compressStep_isLeaf]; exact hrr)
                  rw [hsz]
                  dsimp only [BinTree.size] at hl hr ⊢
                  omega

/-- **Exact `3/4` Geometric Size-Shrinking Theorem (`rakeCompress_size_shrink`):**
For every finite binary expression tree `T`, one parallel `RAKE` + `COMPRESS` round contracts
`T.size - 1` by at least a factor of `3/4`:
`4 * ((rakeCompressStep alg T).size - 1) ≤ 3 * (T.size - 1)`. -/
theorem rakeCompress_size_shrink {α β : Type} (alg : ContractionAlg α β) (T : BinTree α β) :
    4 * ((rakeCompressStep alg T).size - 1) ≤ 3 * (T.size - 1) := by
  have hinv := rakeCompress_size_invariant alg T.size T rfl
  have hpos := (rakeCompressStep alg T).size_pos
  cases T with
  | leaf _ => dsimp only [rakeCompressStep, compressStep, rakeStep, BinTree.size]; omega
  | unary _ _ => dsimp only at hinv; omega
  | node _ _ _ => dsimp only at hinv; omega

/-- For every non-leaf tree (`2 ≤ T.size`), `(rakeCompressStep alg T).size ≤ 3 * T.size / 4`. -/
theorem rakeCompress_size_le_three_quarters {α β : Type} (alg : ContractionAlg α β)
    (T : BinTree α β) (h2 : 2 ≤ T.size) :
    4 * (rakeCompressStep alg T).size ≤ 3 * T.size := by
  have hinv := rakeCompress_size_invariant alg T.size T rfl
  cases T with
  | leaf _ => dsimp only [BinTree.size] at h2; omega
  | unary _ _ => dsimp only at hinv; omega
  | node _ _ _ => dsimp only at hinv; omega

/-- One parallel round never increases tree size. -/
theorem rakeCompressStep_size_le {α β : Type} (alg : ContractionAlg α β) (T : BinTree α β) :
    (rakeCompressStep alg T).size ≤ T.size :=
  Nat.le_trans (rakeStep_size_le alg _) (compressStep_size_le alg T)

/-- Iterated geometric shrinking: after `k` rounds, `4^k * (|T_k| - 1) ≤ 3^k * (|T| - 1)`. -/
theorem rakeCompressIter_size_shrink {α β : Type} (alg : ContractionAlg α β) :
    ∀ (k : Nat) (T : BinTree α β),
      4 ^ k * ((rakeCompressIter alg k T).size - 1) ≤ 3 ^ k * (T.size - 1)
  | 0, T => by simp [rakeCompressIter]
  | k + 1, T => by
      dsimp only [rakeCompressIter]
      have hk := rakeCompressIter_size_shrink alg k (rakeCompressStep alg T)
      have h1 := rakeCompress_size_shrink alg T
      calc 4 ^ (k + 1) * ((rakeCompressIter alg k (rakeCompressStep alg T)).size - 1)
          = 4 * (4 ^ k * ((rakeCompressIter alg k (rakeCompressStep alg T)).size - 1)) := by
              rw [Nat.pow_succ, Nat.mul_comm (4 ^ k) 4, Nat.mul_assoc]
        _ ≤ 4 * (3 ^ k * ((rakeCompressStep alg T).size - 1)) :=
              Nat.mul_le_mul_left 4 hk
        _ = 3 ^ k * (4 * ((rakeCompressStep alg T).size - 1)) := by
              rw [← Nat.mul_assoc, Nat.mul_comm 4 (3 ^ k), Nat.mul_assoc]
        _ ≤ 3 ^ k * (3 * (T.size - 1)) :=
              Nat.mul_le_mul_left (3 ^ k) h1
        _ = 3 ^ (k + 1) * (T.size - 1) := by
              rw [Nat.pow_succ, Nat.mul_assoc]

/-- Canonical `O(log N)` parallel round count sufficient to contract any size-`N` tree to a leaf. -/
def rakeCompressRounds (n : Nat) : Nat :=
  3 * Nat.log2 n + 3

/-- Helper power inequality: `2 ^ m * 3 ^ (3 * m) ≤ 4 ^ (3 * m)` since `2 * 27 = 54 ≤ 64`. -/
theorem two_mul_three_cube_le_four_cube (m : Nat) :
    2 ^ m * 3 ^ (3 * m) ≤ 4 ^ (3 * m) := by
  have h1 : 3 ^ (3 * m) = 27 ^ m := by rw [Nat.pow_mul]
  have h2 : 4 ^ (3 * m) = 64 ^ m := by rw [Nat.pow_mul]
  rw [h1, h2, ← Nat.mul_pow]
  exact Nat.pow_le_pow_left (by decide : 2 * 27 ≤ 64) m

/-- **Logarithmic Round Termination (`rakeCompress_terminates_log`):**
For every `BinTree α β` and every round budget `k ≥ 3 * Nat.log2 T.size + 3`,
`rakeCompressIter alg k T` has contracted to a single leaf (`size = 1`). -/
theorem rakeCompress_terminates_log {α β : Type} (alg : ContractionAlg α β)
    (T : BinTree α β) {k : Nat} (hk : rakeCompressRounds T.size ≤ k) :
    (rakeCompressIter alg k T).size = 1 := by
  have hstep : (rakeCompressIter alg (rakeCompressRounds T.size) T).size = 1 := by
    have hsh := rakeCompressIter_size_shrink alg (rakeCompressRounds T.size) T
    have hlt : T.size < 2 ^ (Nat.log2 T.size + 1) := Nat.lt_log2_self
    have hpow := two_mul_three_cube_le_four_cube (Nat.log2 T.size + 1)
    have h3 : rakeCompressRounds T.size = 3 * (Nat.log2 T.size + 1) := by
      dsimp only [rakeCompressRounds]; omega
    rw [h3] at hsh
    have hpos3 : 0 < 3 ^ (3 * (Nat.log2 T.size + 1)) := Nat.pow_pos (by omega)
    have hlt' : 3 ^ (3 * (Nat.log2 T.size + 1)) * (T.size - 1) <
        4 ^ (3 * (Nat.log2 T.size + 1)) := by
      have hsub : T.size - 1 < 2 ^ (Nat.log2 T.size + 1) := by have := T.size_pos; omega
      calc 3 ^ (3 * (Nat.log2 T.size + 1)) * (T.size - 1)
          < 3 ^ (3 * (Nat.log2 T.size + 1)) * 2 ^ (Nat.log2 T.size + 1) :=
            Nat.mul_lt_mul_of_pos_left hsub hpos3
        _ = 2 ^ (Nat.log2 T.size + 1) * 3 ^ (3 * (Nat.log2 T.size + 1)) := Nat.mul_comm _ _
        _ ≤ 4 ^ (3 * (Nat.log2 T.size + 1)) := hpow
    have h4 : 4 ^ (3 * (Nat.log2 T.size + 1)) *
        ((rakeCompressIter alg (3 * (Nat.log2 T.size + 1)) T).size - 1) <
        4 ^ (3 * (Nat.log2 T.size + 1)) := Nat.lt_of_le_of_lt hsh hlt'
    have hzero : (rakeCompressIter alg (3 * (Nat.log2 T.size + 1)) T).size - 1 = 0 := by
      cases hval : (rakeCompressIter alg (3 * (Nat.log2 T.size + 1)) T).size - 1 with
      | zero => rfl
      | succ d =>
          rw [hval, Nat.mul_succ] at h4
          have : 0 < 4 ^ (3 * (Nat.log2 T.size + 1)) := Nat.pow_pos (by omega)
          omega
    have hpos := (rakeCompressIter alg (rakeCompressRounds T.size) T).size_pos
    rw [← h3] at hzero
    omega
  have hmono : ∀ (d : Nat) (U : BinTree α β), U.size = 1 → (rakeCompressIter alg d U).size = 1 := by
    intro d
    induction d with
    | zero => intro U hU; exact hU
    | succ d ih =>
        intro U hU
        dsimp only [rakeCompressIter]
        apply ih
        have h1 := rakeCompressStep_size_le alg U
        have hpos := (rakeCompressStep alg U).size_pos
        omega
  have hsplit : ∀ (a b : Nat) (U : BinTree α β),
      rakeCompressIter alg (a + b) U = rakeCompressIter alg b (rakeCompressIter alg a U) := by
    intro a
    induction a with
    | zero => intro b U; simp [rakeCompressIter]
    | succ a ih =>
        intro b U
        rw [Nat.succ_add]
        dsimp only [rakeCompressIter]
        exact ih b (rakeCompressStep alg U)
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [hsplit]
  exact hmono d _ hstep

/-- For ground Boolean trees, `rakeCompressRounds T.size` rounds produce `.leaf T.eval` exactly. -/
theorem rakeCompress_bool_terminates_leaf (T : BinTree Bool LinearSummary) {k : Nat}
    (hk : rakeCompressRounds T.size ≤ k) :
    rakeCompressIter boolAlg k T = .leaf T.eval := by
  have h1 := rakeCompress_terminates_log boolAlg T hk
  obtain ⟨b, hb⟩ := BinTree.eq_leaf_of_size_eq_one h1
  have hev := rakeCompressIter_eval_eq k T
  rw [hb] at hev
  dsimp only [BinTree.eval, BinTree.evalAlg] at hev
  rw [hb, hev]; rfl

/-- Additive splitting of `rakeCompressIter`: `a + b` rounds equal `a` rounds followed by `b` rounds. -/
theorem rakeCompressIter_add {α β : Type} (alg : ContractionAlg α β) :
    ∀ (a b : Nat) (T : BinTree α β),
      rakeCompressIter alg (a + b) T = rakeCompressIter alg b (rakeCompressIter alg a T)
  | 0, _, _ => by simp [rakeCompressIter]
  | a + 1, b, T => by
      rw [Nat.succ_add]
      dsimp only [rakeCompressIter]
      exact rakeCompressIter_add alg a b (rakeCompressStep alg T)

/-- A single leaf is a fixed point of `rakeCompressIter` for any round count `k`. -/
@[simp] theorem rakeCompressIter_leaf {α β : Type} (alg : ContractionAlg α β) :
    ∀ (k : Nat) (v : α), rakeCompressIter alg k (.leaf v) = .leaf v
  | 0, _ => rfl
  | k + 1, v => rakeCompressIter_leaf alg k v

/-- Iterated `rakeCompressIter` never increases tree size. -/
theorem rakeCompressIter_size_le {α β : Type} (alg : ContractionAlg α β) :
    ∀ (k : Nat) (T : BinTree α β), (rakeCompressIter alg k T).size ≤ T.size
  | 0, _ => Nat.le_refl _
  | k + 1, T => Nat.le_trans (rakeCompressIter_size_le alg k _) (rakeCompressStep_size_le alg T)

/-- Semantic soundness of `rootVal` after `k ≥ rakeCompressRounds T.size` rounds under any sound
`ContractionAlg`: the final leaf value projects to `(T.mapLabels valA valB).eval`. -/
theorem rakeCompressIter_rootVal_sound {α β : Type} {alg : ContractionAlg α β}
    {valA : α → Bool} {valB : β → LinearSummary}
    (hs : SoundContractionAlg alg valA valB) (d : α) (T : BinTree α β) {k : Nat}
    (hk : rakeCompressRounds T.size ≤ k) :
    valA ((rakeCompressIter alg k T).rootVal d) = (T.mapLabels valA valB).eval := by
  have h1 := rakeCompress_terminates_log alg T hk
  obtain ⟨v, hv⟩ := BinTree.eq_leaf_of_size_eq_one h1
  have hmap := mapLabels_rakeCompressIter_sound hs k T
  rw [hv] at hmap
  have hbool := rakeCompress_bool_terminates_leaf (T.mapLabels valA valB)
    (by simpa [BinTree.size_mapLabels] using hk)
  rw [hbool] at hmap
  dsimp only [BinTree.mapLabels] at hmap
  rw [hv]
  exact BinTree.leaf.inj hmap

/-- Sum of active non-leaf excess `|T_r| - 1` across `k` parallel rounds. -/
def rakeCompressActiveWork {α β : Type} (alg : ContractionAlg α β) :
    Nat → BinTree α β → Nat
  | 0, _ => 0
  | k + 1, T => (T.size - 1) + rakeCompressActiveWork alg k (rakeCompressStep alg T)

/-- Total node visits `∑_{r < k} |T_r|` across `k` parallel rounds. -/
def rakeCompressTotalWork {α β : Type} (alg : ContractionAlg α β) :
    Nat → BinTree α β → Nat
  | 0, _ => 0
  | k + 1, T => T.size + rakeCompressTotalWork alg k (rakeCompressStep alg T)

/-- Exact telescoping invariant: `activeWork(k, T) + 4 * (|T_k| - 1) ≤ 4 * (|T| - 1)`. -/
theorem rakeCompressActiveWork_telescoping {α β : Type} (alg : ContractionAlg α β) :
    ∀ (k : Nat) (T : BinTree α β),
      rakeCompressActiveWork alg k T + 4 * ((rakeCompressIter alg k T).size - 1) ≤
        4 * (T.size - 1)
  | 0, T => by simp [rakeCompressActiveWork, rakeCompressIter]
  | k + 1, T => by
      dsimp only [rakeCompressActiveWork, rakeCompressIter]
      have hk := rakeCompressActiveWork_telescoping alg k (rakeCompressStep alg T)
      have h1 := rakeCompress_size_shrink alg T
      omega

/-- **Linear Active Work Bound:** across ANY number of rounds `k`, total non-trivial work is `≤ 4 * (|T| - 1)`. -/
theorem rakeCompressActiveWork_le {α β : Type} (alg : ContractionAlg α β)
    (k : Nat) (T : BinTree α β) :
    rakeCompressActiveWork alg k T ≤ 4 * (T.size - 1) := by
  have h := rakeCompressActiveWork_telescoping alg k T
  omega

/-- Exact relation between total node visits and active work: `totalWork(k, T) = activeWork(k, T) + k`. -/
theorem rakeCompressTotalWork_eq_activeWork_add {α β : Type} (alg : ContractionAlg α β) :
    ∀ (k : Nat) (T : BinTree α β),
      rakeCompressTotalWork alg k T = rakeCompressActiveWork alg k T + k
  | 0, _ => rfl
  | k + 1, T => by
      dsimp only [rakeCompressTotalWork, rakeCompressActiveWork]
      rw [rakeCompressTotalWork_eq_activeWork_add alg k]
      have hpos := T.size_pos
      omega

/-- `Nat.log2 n ≤ n` for every natural number `n`. -/
theorem nat_log2_le_self (n : Nat) : Nat.log2 n ≤ n := by
  by_cases h0 : n = 0
  · subst h0; decide
  · have hpow : 2 ^ Nat.log2 n ≤ n := Nat.log2_self_le h0
    have hlin : ∀ m : Nat, m ≤ 2 ^ m := by
      intro m
      induction m with
      | zero => omega
      | succ m ih =>
          have hpos : 0 < 2 ^ m := Nat.pow_pos (by omega)
          rw [Nat.pow_succ]; omega
    exact Nat.le_trans (hlin (Nat.log2 n)) hpow

/-- **Linear Total Work Bound (`rakeCompressTotalWork_le`):**
Over all `rakeCompressRounds T.size = 3 * Nat.log2 T.size + 3` parallel rounds, total node work
is strictly linear: `≤ 7 * T.size + 3`. -/
theorem rakeCompressTotalWork_le {α β : Type} (alg : ContractionAlg α β) (T : BinTree α β) :
    rakeCompressTotalWork alg (rakeCompressRounds T.size) T ≤ 7 * T.size + 3 := by
  rw [rakeCompressTotalWork_eq_activeWork_add]
  have ha := rakeCompressActiveWork_le alg (rakeCompressRounds T.size) T
  have hlog := nat_log2_le_self T.size
  dsimp only [rakeCompressRounds] at ha ⊢
  omega

/-! ## Section 5: Ground Translation from `BoolFormula` to `BinTree Bool LinearSummary` -/

/-- Translate a `BoolFormula` under assignment `ρ` into a ground `BinTree Bool LinearSummary`. -/
def ofBoolFormula (ρ : Nat → Bool) : BoolFormula → BinTree Bool LinearSummary
  | .const b => .leaf b
  | .var idx => .leaf (ρ idx)
  | .not f => .unary LinearSummary.neg (ofBoolFormula ρ f)
  | .and l r => .node .andOp (ofBoolFormula ρ l) (ofBoolFormula ρ r)
  | .or l r => .node .orOp (ofBoolFormula ρ l) (ofBoolFormula ρ r)

/-- `ofBoolFormula` preserves exact AST size (`(ofBoolFormula ρ F).size = F.size`). -/
@[simp] theorem size_ofBoolFormula (ρ : Nat → Bool) :
    ∀ F : BoolFormula, (ofBoolFormula ρ F).size = F.size
  | .const _ | .var _ => rfl
  | .not f => congrArg Nat.succ (size_ofBoolFormula ρ f)
  | .and l r | .or l r => by
      dsimp only [ofBoolFormula, BinTree.size, BoolFormula.size]
      rw [size_ofBoolFormula ρ l, size_ofBoolFormula ρ r]

/-- `ofBoolFormula` preserves exact leaf count. -/
@[simp] theorem leaves_ofBoolFormula (ρ : Nat → Bool) :
    ∀ F : BoolFormula, (ofBoolFormula ρ F).leaves = F.leafCount
  | .const _ | .var _ => rfl
  | .not f => leaves_ofBoolFormula ρ f
  | .and l r | .or l r => by
      dsimp only [ofBoolFormula, BinTree.leaves, BoolFormula.leafCount]
      rw [leaves_ofBoolFormula ρ l, leaves_ofBoolFormula ρ r]

/-- `ofBoolFormula` preserves exact Boolean evaluation (`(ofBoolFormula ρ F).eval = bfvpEval ρ F`). -/
@[simp] theorem eval_ofBoolFormula (ρ : Nat → Bool) :
    ∀ F : BoolFormula, (ofBoolFormula ρ F).eval = bfvpEval ρ F
  | .const _ | .var _ => rfl
  | .not f => by
      change LinearSummary.neg.apply (ofBoolFormula ρ f).eval = !(bfvpEval ρ f)
      rw [LinearSummary.apply_neg, eval_ofBoolFormula ρ f]
  | .and l r => by
      change ((ofBoolFormula ρ l).eval && (ofBoolFormula ρ r).eval) = (bfvpEval ρ l && bfvpEval ρ r)
      rw [eval_ofBoolFormula ρ l, eval_ofBoolFormula ρ r]
  | .or l r => by
      change ((ofBoolFormula ρ l).eval || (ofBoolFormula ρ r).eval) = (bfvpEval ρ l || bfvpEval ρ r)
      rw [eval_ofBoolFormula ρ l, eval_ofBoolFormula ρ r]

/-- Shape of `ofBoolFormula ρ F` is completely independent of the variable assignment `ρ`. -/
theorem shape_ofBoolFormula_indep (ρ₁ ρ₂ : Nat → Bool) :
    ∀ F : BoolFormula, (ofBoolFormula ρ₁ F).shape = (ofBoolFormula ρ₂ F).shape
  | .const _ | .var _ => rfl
  | .not f => congrArg (BinTree.unary ()) (shape_ofBoolFormula_indep ρ₁ ρ₂ f)
  | .and l r => congrArg₂ (BinTree.node .andOp)
      (shape_ofBoolFormula_indep ρ₁ ρ₂ l) (shape_ofBoolFormula_indep ρ₁ ρ₂ r)
  | .or l r => congrArg₂ (BinTree.node .orOp)
      (shape_ofBoolFormula_indep ρ₁ ρ₂ l) (shape_ofBoolFormula_indep ρ₁ ρ₂ r)

end PNP.TreeContraction
