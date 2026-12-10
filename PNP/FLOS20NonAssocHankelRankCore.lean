/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Perm
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Matrix.Rank
import PNP.RestrictedParseTreeNCCircuitPITCore

/-!
# FLOS '20 Non-Associative Hankel Matrix Rank Characterization & UPT / Unambiguous Lower Bounds

This module formalizes the foundational non-associative Hankel-matrix framework and early
applications of:

- Nathanaël Fijalkow, Guillaume Lagarde, Pierre Ohlmann, and Olivier Serre,
  *Lower Bounds for Arithmetic Circuits via the Hankel Matrix*,
  *37th International Symposium on Theoretical Aspects of Computer Science (STACS 2020)*,
  LIPIcs Vol. 154, pp. 24:1–24:16, `https://doi.org/10.4230/LIPIcs.STACS.2020.24`
  (journal version: *Computational Complexity* 30(1), 2021,
  `https://doi.org/10.1007/s00037-021-00214-1`; full technical appendices: HAL `hal-02440692`).

## Main Results

1. **Labeled Binary Trees, Contexts, & Circuits (`Sections 1–2`):**
   Defines ordered labeled binary trees `LabelTree X`, top-down one-hole contexts `LabelCtxt X`
   (bridged directly to `PNP.RestrictedParseTreeNCCircuitPITCore.ParseShape` and `ShapeCtxt`),
   finite degree-bounded enumerations, acyclic non-associative circuits `NonAssocCircuit F X`,
   circuit runs `Run C t` (Definition 2), the run-sum identity (Lemma 4), and reusable
   block-diagonal / submatrix rank lemmas.
2. **Exact Non-Commutative Hankel Characterization (`Section 3`, Theorem 5):**
   Proves both directions of Theorem 5 over every `[Field F]`:
   - Lower bound `flos20_thm5_noncomm_lb`: `(hankelMat d C.evalOut).rank ≤ C.size`.
   - Constructive degree-graded acyclic synthesis `flos20_thm5_noncomm_ub`: every homogeneous
     degree-`d` non-associative polynomial `f` is computed by an acyclic circuit of exact size
     `(hankelMat d f).rank`.
3. **Commutative Theorem 5 Counterexample & Set-Multilinear Repair (`Section 4`):**
   - Refutes the published commutative Theorem 5 lower bound over **every** `[Field F]` using
     `(x + y + z + w)^2` (`quadFourCircuit F`, `C.size = 2 < 4 ≤ rank(H_f)`, avoiding the
     characteristic-3 degeneracy of `(x + y)^2` where `det [[1,2],[2,1]] = -3 ≡ 0 (mod 3)`).
   - Proves the automorphism-rigidity fiber bijection and unconditional set-multilinear
     commutative Hankel lower bound `flos20_setMultilinear_hankel_lb` (valid even for circuits
     with squaring gates `v₁ × v₁` and non-set-multilinear intermediate cancellations).
4. **Exact UPT Size, Permanent Formula, & Unambiguous LBs (`Section 5`, Thm 10, Cors 11 & 27):**
   - Exact minimum UPT circuit size `∑_{s₀} rank(M_{s₀})` (Theorem 10).
   - Exact UPT Permanent size `∑_{v ∈ s} C(d, |I_v|) > C(d, d/3)` (Corollary 11), with the
     repaired left-comb formula `2^d + d^2 - d - 1` (`5` at `d = 2`, `13` at `d = 3`).
   - Unambiguous circuit lower bound `C(d, d/3) ≤ |C|` for both Permanent and Determinant in both
     non-commutative and commutative settings over every `[Field F]` (Corollary 27).
-/

set_option autoImplicit false

namespace PNP.FLOS20NonAssocHankelRankCore

open scoped BigOperators
open Matrix
open PNP.RestrictedParseTreeNCCircuitPITCore

/-! ## Section 1: Labeled Binary Trees, Top-Down Contexts, & Finite Degree Enumerations -/

/-- Ordered binary tree with leaves labeled by elements of `X`, representing a non-commutative
non-associative monomial. -/
inductive LabelTree (X : Type) : Type where
  | leaf (x : X) : LabelTree X
  | node (l r : LabelTree X) : LabelTree X
  deriving DecidableEq, Repr

/-- Number of leaves (degree) of a labeled binary tree. -/
def LabelTree.deg {X : Type} : LabelTree X → Nat
  | .leaf _ => 1
  | .node l r => l.deg + r.deg

/-- Every labeled binary tree has degree at least `1`. -/
theorem LabelTree.one_le_deg {X : Type} : ∀ t : LabelTree X, 1 ≤ t.deg
  | .leaf _ => Nat.le_refl 1
  | .node l _ => Nat.le_trans l.one_le_deg (Nat.le_add_right _ _)

/-- Underlying unlabeled binary parse shape of a `LabelTree`. -/
def LabelTree.shape {X : Type} : LabelTree X → ParseShape
  | .leaf _ => .leaf
  | .node l r => .node l.shape r.shape

/-- The degree of `t.shape` equals `t.deg`. -/
@[simp] theorem LabelTree.shape_deg {X : Type} : ∀ t : LabelTree X, t.shape.deg = t.deg
  | .leaf _ => rfl
  | .node l r => by simp [LabelTree.shape, ParseShape.deg, LabelTree.deg, l.shape_deg, r.shape_deg]

/-- Left-to-right list of leaf labels of a `LabelTree`. -/
def LabelTree.yield {X : Type} : LabelTree X → List X
  | .leaf x => [x]
  | .node l r => l.yield ++ r.yield

/-- The length of `t.yield` equals `t.deg`. -/
@[simp] theorem LabelTree.yield_length {X : Type} : ∀ t : LabelTree X, t.yield.length = t.deg
  | .leaf _ => rfl
  | .node l r => by
      simp [LabelTree.yield, LabelTree.deg, l.yield_length, r.yield_length]

/-- Fill a `ParseShape` `s` from left to right using a word `w : Fin s.deg → X`. -/
def fillShape {X : Type} : (s : ParseShape) → (Fin s.deg → X) → LabelTree X
  | .leaf, w => .leaf (w ⟨0, by decide⟩)
  | .node l r, w =>
      .node
        (fillShape l fun i => w ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right _ _)⟩)
        (fillShape r fun j => w ⟨l.deg + j.val, Nat.add_lt_add_left j.isLt l.deg⟩)

/-- The shape of `fillShape s w` is `s`. -/
@[simp] theorem fillShape_shape {X : Type} :
    ∀ (s : ParseShape) (w : Fin s.deg → X), (fillShape s w).shape = s
  | .leaf, _ => rfl
  | .node l r, w => by simp [fillShape, LabelTree.shape, fillShape_shape l, fillShape_shape r]

/-- The degree of `fillShape s w` is `s.deg`. -/
@[simp] theorem fillShape_deg {X : Type} (s : ParseShape) (w : Fin s.deg → X) :
    (fillShape s w).deg = s.deg := by
  rw [← LabelTree.shape_deg, fillShape_shape]

/-- The yield of `fillShape s w` is `List.ofFn w`. -/
theorem fillShape_yield {X : Type} :
    ∀ (s : ParseShape) (w : Fin s.deg → X), (fillShape s w).yield = List.ofFn w
  | .leaf, w => by
      apply List.ext_getElem (by rw [List.length_ofFn]; rfl)
      intro i hi1 _; have hi0 : i = 0 := by simp [fillShape, LabelTree.yield] at hi1; omega
      subst hi0; simp [fillShape, LabelTree.yield]
  | .node l r, w => by
      dsimp only [fillShape, LabelTree.yield]; rw [fillShape_yield l, fillShape_yield r]
      apply List.ext_getElem (by rw [List.length_append, List.length_ofFn, List.length_ofFn, List.length_ofFn]; rfl)
      intro i hi1 _; rw [List.length_append, List.length_ofFn, List.length_ofFn] at hi1
      rw [List.getElem_append, List.getElem_ofFn]
      split_ifs with hlt
      · rw [List.length_ofFn] at hlt; rw [List.getElem_ofFn]
      · rw [List.length_ofFn] at hlt; rw [List.getElem_ofFn]
        congr 1; apply Fin.ext; simp only [List.length_ofFn]; exact Nat.add_sub_of_le (Nat.le_of_not_lt hlt)

/-- Read off the `i`-th leaf of a `LabelTree` as a function `Fin t.deg → X`. -/
def LabelTree.word {X : Type} (t : LabelTree X) : Fin t.deg → X :=
  fun i => t.yield[i.val]'(t.yield_length.symm ▸ i.isLt)

/-- `List.ofFn t.word = t.yield`. -/
@[simp] theorem LabelTree.ofFn_word {X : Type} (t : LabelTree X) : List.ofFn t.word = t.yield :=
  List.ext_getElem (by simp [LabelTree.yield_length]) fun _ _ _ => by simp [LabelTree.word]

/-- Reconstructing a `LabelTree` from its shape and word recovers the original tree. -/
theorem fillShape_word {X : Type} :
    ∀ (t : LabelTree X), fillShape t.shape (fun i => t.word ⟨i.val, t.shape_deg ▸ i.isLt⟩) = t
  | .leaf x => rfl
  | .node l r => by
      dsimp only [LabelTree.shape, fillShape]; congr 1
      · convert fillShape_word l using 2; funext i; simp only [LabelTree.word, LabelTree.yield]
        exact List.getElem_append_left (by rw [l.yield_length, ← l.shape_deg]; exact i.isLt)
      · convert fillShape_word r using 2; funext j; simp only [LabelTree.word, LabelTree.yield]
        have hlen : l.yield.length = l.shape.deg := by rw [l.yield_length, l.shape_deg]
        rw [List.getElem_append_right (by omega)]; congr 1; omega

/-- `fillShape s` is injective on `Fin s.deg → X`. -/
theorem fillShape_inj {X : Type} {s : ParseShape} {w₁ w₂ : Fin s.deg → X}
    (h : fillShape s w₁ = fillShape s w₂) : w₁ = w₂ := by
  have hy := congrArg LabelTree.yield h; rw [fillShape_yield, fillShape_yield] at hy
  exact List.ofFn_injective hy

/-- Two `LabelTree`s with the same shape and the same yield are equal. -/
theorem LabelTree.eq_of_shape_yield {X : Type} {t₁ t₂ : LabelTree X}
    (hs : t₁.shape = t₂.shape) (hy : t₁.yield = t₂.yield) : t₁ = t₂ := by
  rw [← fillShape_word t₁, ← fillShape_word t₂]
  have hd : t₁.deg = t₂.deg := by rw [← t₁.yield_length, ← t₂.yield_length, hy]
  have heq : ∀ (s₁ s₂ : ParseShape) (hss : s₁ = s₂) (w₁ : Fin s₁.deg → X) (w₂ : Fin s₂.deg → X),
      (∀ i : Fin s₁.deg, w₁ i = w₂ ⟨i.val, hss ▸ i.isLt⟩) → fillShape s₁ w₁ = fillShape s₂ w₂ := by
    rintro s _ rfl w₁ w₂ hw; congr 1; exact funext hw
  exact heq _ _ hs _ _ fun i => by simp only [LabelTree.word]; grind

/-- Top-down one-hole unlabeled shape context matching the structure of `LabelCtxt`. -/
inductive TopShapeCtxt : Type where
  | hole : TopShapeCtxt
  | left (c : TopShapeCtxt) (r : ParseShape) : TopShapeCtxt
  | right (l : ParseShape) (c : TopShapeCtxt) : TopShapeCtxt
  deriving DecidableEq, Repr

/-- Number of leaves (including the hole) of a `TopShapeCtxt`. -/
def TopShapeCtxt.deg : TopShapeCtxt → Nat
  | .hole => 1
  | .left c r => c.deg + r.deg
  | .right l c => l.deg + c.deg

/-- Every `TopShapeCtxt` has degree at least `1`. -/
theorem TopShapeCtxt.one_le_deg : ∀ c : TopShapeCtxt, 1 ≤ c.deg
  | .hole => Nat.le_refl 1
  | .left c _ => Nat.le_trans c.one_le_deg (Nat.le_add_right _ _)
  | .right _ c => Nat.le_trans c.one_le_deg (Nat.le_add_left _ _)

/-- Number of leaves strictly to the left of the hole in a `TopShapeCtxt`. -/
def TopShapeCtxt.leftDeg : TopShapeCtxt → Nat
  | .hole => 0
  | .left c _ => c.leftDeg
  | .right l c => l.deg + c.leftDeg

/-- Number of leaves strictly to the right of the hole in a `TopShapeCtxt`. -/
def TopShapeCtxt.rightDeg : TopShapeCtxt → Nat
  | .hole => 0
  | .left c r => c.rightDeg + r.deg
  | .right _ c => c.rightDeg

/-- `c.deg = c.leftDeg + 1 + c.rightDeg` for every `TopShapeCtxt`. -/
theorem TopShapeCtxt.deg_eq (c : TopShapeCtxt) : c.deg = c.leftDeg + 1 + c.rightDeg := by
  induction c with
  | hole => rfl
  | left c r ih => simp [TopShapeCtxt.deg, TopShapeCtxt.leftDeg, TopShapeCtxt.rightDeg, ih]; omega
  | right l c ih => simp [TopShapeCtxt.deg, TopShapeCtxt.leftDeg, TopShapeCtxt.rightDeg, ih]; omega

/-- Plug a `ParseShape` into the hole of a `TopShapeCtxt`. -/
def TopShapeCtxt.plug : TopShapeCtxt → ParseShape → ParseShape
  | .hole, s => s
  | .left c r, s => .node (c.plug s) r
  | .right l c, s => .node l (c.plug s)

/-- Degree of `c.plug s` equals `c.leftDeg + s.deg + c.rightDeg`. -/
theorem TopShapeCtxt.plug_deg (c : TopShapeCtxt) (s : ParseShape) :
    (c.plug s).deg = c.leftDeg + s.deg + c.rightDeg := by
  induction c with
  | hole => simp [TopShapeCtxt.plug, TopShapeCtxt.leftDeg, TopShapeCtxt.rightDeg]
  | left c r ih =>
      simp [TopShapeCtxt.plug, TopShapeCtxt.leftDeg, TopShapeCtxt.rightDeg, ParseShape.deg, ih]
      omega
  | right l c ih =>
      simp [TopShapeCtxt.plug, TopShapeCtxt.leftDeg, TopShapeCtxt.rightDeg, ParseShape.deg, ih]
      omega

/-- Plugging into a fixed `TopShapeCtxt` is injective on the plugged shape. -/
theorem TopShapeCtxt.plug_inj_right (c : TopShapeCtxt) {s₁ s₂ : ParseShape}
    (h : c.plug s₁ = c.plug s₂) : s₁ = s₂ := by
  induction c with
  | hole => exact h
  | left c _ ih => exact ih (ParseShape.node.inj h).1
  | right _ c ih => exact ih (ParseShape.node.inj h).2

/-- Inverse conversion from zipper `ShapeCtxt` to top-down `TopShapeCtxt`. -/
def shapeCtxtToTopAux (acc : TopShapeCtxt) : ShapeCtxt → TopShapeCtxt
  | .hole => acc
  | .inLeft c r => shapeCtxtToTopAux (.left acc r) c
  | .inRight l c => shapeCtxtToTopAux (.right l acc) c

/-- Convert a zipper `ShapeCtxt` to top-down `TopShapeCtxt`. -/
def shapeCtxtToTop (c : ShapeCtxt) : TopShapeCtxt := shapeCtxtToTopAux .hole c

private theorem shapeCtxtToTopAux_plug (c : ShapeCtxt) (acc : TopShapeCtxt) (s : ParseShape) :
    (shapeCtxtToTopAux acc c).plug s = c.plug (acc.plug s) := by
  induction c generalizing acc with
  | hole => rfl
  | inLeft c r ih => exact ih (.left acc r)
  | inRight l c ih => exact ih (.right l acc)

/-- `shapeCtxtToTop` preserves plugging. -/
theorem shapeCtxtToTop_plug (c : ShapeCtxt) (s : ParseShape) :
    (shapeCtxtToTop c).plug s = c.plug s := shapeCtxtToTopAux_plug c .hole s

/-- Top-down one-hole context inside a labeled binary tree `LabelTree X`. -/
inductive LabelCtxt (X : Type) : Type where
  | hole : LabelCtxt X
  | left (c : LabelCtxt X) (r : LabelTree X) : LabelCtxt X
  | right (l : LabelTree X) (c : LabelCtxt X) : LabelCtxt X
  deriving DecidableEq, Repr

/-- Number of leaves (including the hole) of a `LabelCtxt`. -/
def LabelCtxt.deg {X : Type} : LabelCtxt X → Nat
  | .hole => 1
  | .left c r => c.deg + r.deg
  | .right l c => l.deg + c.deg

/-- Every `LabelCtxt` has degree at least `1`. -/
theorem LabelCtxt.one_le_deg {X : Type} : ∀ c : LabelCtxt X, 1 ≤ c.deg
  | .hole => Nat.le_refl 1
  | .left c _ => Nat.le_trans c.one_le_deg (Nat.le_add_right _ _)
  | .right _ c => Nat.le_trans c.one_le_deg (Nat.le_add_left _ _)

/-- Underlying unlabeled `TopShapeCtxt` of a `LabelCtxt`. -/
def LabelCtxt.shape {X : Type} : LabelCtxt X → TopShapeCtxt
  | .hole => .hole
  | .left c r => .left c.shape r.shape
  | .right l c => .right l.shape c.shape

/-- The degree of `c.shape` equals `c.deg`. -/
@[simp] theorem LabelCtxt.shape_deg {X : Type} : ∀ c : LabelCtxt X, c.shape.deg = c.deg
  | .hole => rfl
  | .left c r => by simp [LabelCtxt.shape, TopShapeCtxt.deg, LabelCtxt.deg, c.shape_deg, r.shape_deg]
  | .right l c => by simp [LabelCtxt.shape, TopShapeCtxt.deg, LabelCtxt.deg, l.shape_deg, c.shape_deg]

/-- Plug a labeled tree `t` into the hole of a context `c`. -/
def LabelCtxt.plug {X : Type} : LabelCtxt X → LabelTree X → LabelTree X
  | .hole, t => t
  | .left c r, t => .node (c.plug t) r
  | .right l c, t => .node l (c.plug t)

/-- Compose two contexts by plugging `c₂` into the hole of `c₁`. -/
def LabelCtxt.comp {X : Type} : LabelCtxt X → LabelCtxt X → LabelCtxt X
  | .hole, c₂ => c₂
  | .left c₁ r, c₂ => .left (c₁.comp c₂) r
  | .right l c₁, c₂ => .right l (c₁.comp c₂)

/-- Plugging into a composed context equals nested plugging. -/
theorem LabelCtxt.comp_plug {X : Type} (c₁ c₂ : LabelCtxt X) (t : LabelTree X) :
    (c₁.comp c₂).plug t = c₁.plug (c₂.plug t) := by
  induction c₁ with
  | hole => rfl
  | left c₁ r ih => simp [LabelCtxt.comp, LabelCtxt.plug, ih]
  | right l c₁ ih => simp [LabelCtxt.comp, LabelCtxt.plug, ih]

/-- Degree of a composed context satisfies `(c₁.comp c₂).deg + 1 = c₁.deg + c₂.deg`. -/
theorem LabelCtxt.comp_deg {X : Type} (c₁ c₂ : LabelCtxt X) :
    (c₁.comp c₂).deg + 1 = c₁.deg + c₂.deg := by
  induction c₁ with
  | hole => simp [LabelCtxt.comp, LabelCtxt.deg]; omega
  | left c₁ r ih => simp [LabelCtxt.comp, LabelCtxt.deg]; omega
  | right l c₁ ih => simp [LabelCtxt.comp, LabelCtxt.deg]; omega

/-- Plugging commutes with taking shapes. -/
@[simp] theorem LabelCtxt.plug_shape {X : Type} (c : LabelCtxt X) (t : LabelTree X) :
    (c.plug t).shape = c.shape.plug t.shape := by
  induction c with
  | hole => rfl
  | left c r ih => simp [LabelCtxt.plug, LabelTree.shape, LabelCtxt.shape, TopShapeCtxt.plug, ih]
  | right l c ih => simp [LabelCtxt.plug, LabelTree.shape, LabelCtxt.shape, TopShapeCtxt.plug, ih]

/-- Degree of `c.plug t` satisfies `(c.plug t).deg + 1 = c.deg + t.deg`. -/
theorem LabelCtxt.plug_deg {X : Type} (c : LabelCtxt X) (t : LabelTree X) :
    (c.plug t).deg + 1 = c.deg + t.deg := by
  induction c with
  | hole => simp [LabelCtxt.plug, LabelCtxt.deg]; omega
  | left c r ih => simp [LabelCtxt.plug, LabelTree.deg, LabelCtxt.deg]; omega
  | right l c ih => simp [LabelCtxt.plug, LabelTree.deg, LabelCtxt.deg]; omega

/-- Leaf labels strictly to the left of the hole in `c`. -/
def LabelCtxt.leftYield {X : Type} : LabelCtxt X → List X
  | .hole => []
  | .left c _ => c.leftYield
  | .right l c => l.yield ++ c.leftYield

/-- Leaf labels strictly to the right of the hole in `c`. -/
def LabelCtxt.rightYield {X : Type} : LabelCtxt X → List X
  | .hole => []
  | .left c r => c.rightYield ++ r.yield
  | .right _ c => c.rightYield

/-- Length of `c.leftYield` equals `c.shape.leftDeg`. -/
@[simp] theorem LabelCtxt.leftYield_length {X : Type} :
    ∀ c : LabelCtxt X, c.leftYield.length = c.shape.leftDeg
  | .hole => rfl
  | .left c _ => c.leftYield_length
  | .right l c => by
      simp [LabelCtxt.leftYield, LabelCtxt.shape, TopShapeCtxt.leftDeg,
        l.yield_length, l.shape_deg, c.leftYield_length]

/-- Length of `c.rightYield` equals `c.shape.rightDeg`. -/
@[simp] theorem LabelCtxt.rightYield_length {X : Type} :
    ∀ c : LabelCtxt X, c.rightYield.length = c.shape.rightDeg
  | .hole => rfl
  | .left c r => by
      simp [LabelCtxt.rightYield, LabelCtxt.shape, TopShapeCtxt.rightDeg,
        r.yield_length, r.shape_deg, c.rightYield_length]
  | .right _ c => c.rightYield_length

/-- The yield of `c.plug t` is `c.leftYield ++ t.yield ++ c.rightYield`. -/
theorem LabelCtxt.plug_yield {X : Type} (c : LabelCtxt X) (t : LabelTree X) :
    (c.plug t).yield = c.leftYield ++ t.yield ++ c.rightYield := by
  induction c with
  | hole => simp [LabelCtxt.plug, LabelCtxt.leftYield, LabelCtxt.rightYield]
  | left c r ih =>
      simp [LabelCtxt.plug, LabelTree.yield, LabelCtxt.leftYield, LabelCtxt.rightYield,
        ih, List.append_assoc]
  | right l c ih =>
      simp [LabelCtxt.plug, LabelTree.yield, LabelCtxt.leftYield, LabelCtxt.rightYield,
        ih, List.append_assoc]

/-- Fill a `TopShapeCtxt` `r` with left-word `wL : Fin r.leftDeg → X` and right-word
`wR : Fin r.rightDeg → X`. -/
def fillCtxt {X : Type} :
    (r : TopShapeCtxt) → (Fin r.leftDeg → X) → (Fin r.rightDeg → X) → LabelCtxt X
  | .hole, _, _ => .hole
  | .left c s, wL, wR =>
      .left
        (fillCtxt c wL fun i => wR ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right _ _)⟩)
        (fillShape s fun j => wR ⟨c.rightDeg + j.val, Nat.add_lt_add_left j.isLt c.rightDeg⟩)
  | .right s c, wL, wR =>
      .right
        (fillShape s fun i => wL ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right _ _)⟩)
        (fillCtxt c (fun j => wL ⟨s.deg + j.val, Nat.add_lt_add_left j.isLt s.deg⟩) wR)

/-- Shape of `fillCtxt r wL wR` equals `r`. -/
@[simp] theorem fillCtxt_shape {X : Type} :
    ∀ (r : TopShapeCtxt) (wL : Fin r.leftDeg → X) (wR : Fin r.rightDeg → X),
      (fillCtxt r wL wR).shape = r
  | .hole, _, _ => rfl
  | .left c s, wL, wR => by
      dsimp only [fillCtxt, LabelCtxt.shape]
      exact congrArg₂ TopShapeCtxt.left (fillCtxt_shape c _ _) (fillShape_shape s _)
  | .right s c, wL, wR => by
      dsimp only [fillCtxt, LabelCtxt.shape]
      exact congrArg₂ TopShapeCtxt.right (fillShape_shape s _) (fillCtxt_shape c _ _)

/-- Left yield of `fillCtxt r wL wR` equals `List.ofFn wL`. -/
theorem fillCtxt_leftYield {X : Type} :
    ∀ (r : TopShapeCtxt) (wL : Fin r.leftDeg → X) (wR : Fin r.rightDeg → X),
      (fillCtxt r wL wR).leftYield = List.ofFn wL
  | .hole, wL, _ => List.ext_getElem (by rw [List.length_ofFn]; rfl) fun i hi _ => by
      simp [fillCtxt, LabelCtxt.leftYield] at hi
  | .left c _, wL, _ => fillCtxt_leftYield c wL _
  | .right s c, wL, wR => by
      dsimp only [fillCtxt, LabelCtxt.leftYield]
      rw [fillShape_yield s, fillCtxt_leftYield c _ wR]
      apply List.ext_getElem (by rw [List.length_append, List.length_ofFn, List.length_ofFn, List.length_ofFn]; rfl)
      intro i hi1 _; rw [List.length_append, List.length_ofFn, List.length_ofFn] at hi1
      rw [List.getElem_append, List.getElem_ofFn]; split_ifs with hlt
      · rw [List.length_ofFn] at hlt; rw [List.getElem_ofFn]
      · rw [List.length_ofFn] at hlt; rw [List.getElem_ofFn]
        congr 1; apply Fin.ext; simp only [List.length_ofFn]; exact Nat.add_sub_of_le (Nat.le_of_not_lt hlt)

/-- Right yield of `fillCtxt r wL wR` equals `List.ofFn wR`. -/
theorem fillCtxt_rightYield {X : Type} :
    ∀ (r : TopShapeCtxt) (wL : Fin r.leftDeg → X) (wR : Fin r.rightDeg → X),
      (fillCtxt r wL wR).rightYield = List.ofFn wR
  | .hole, _, wR => List.ext_getElem (by rw [List.length_ofFn]; rfl) fun i hi _ => by
      simp [fillCtxt, LabelCtxt.rightYield] at hi
  | .right _ c, _, wR => fillCtxt_rightYield c _ wR
  | .left c s, wL, wR => by
      dsimp only [fillCtxt, LabelCtxt.rightYield]
      rw [fillCtxt_rightYield c wL _, fillShape_yield s]
      apply List.ext_getElem (by rw [List.length_append, List.length_ofFn, List.length_ofFn, List.length_ofFn]; rfl)
      intro i hi1 _; rw [List.length_append, List.length_ofFn, List.length_ofFn] at hi1
      rw [List.getElem_append, List.getElem_ofFn]; split_ifs with hlt
      · rw [List.length_ofFn] at hlt; rw [List.getElem_ofFn]
      · rw [List.length_ofFn] at hlt; rw [List.getElem_ofFn]
        congr 1; apply Fin.ext; simp only [List.length_ofFn]; exact Nat.add_sub_of_le (Nat.le_of_not_lt hlt)

/-- `fillCtxt r` is injective in `(wL, wR)`. -/
theorem fillCtxt_inj {X : Type} {r : TopShapeCtxt}
    {wL₁ wL₂ : Fin r.leftDeg → X} {wR₁ wR₂ : Fin r.rightDeg → X}
    (h : fillCtxt r wL₁ wR₁ = fillCtxt r wL₂ wR₂) : wL₁ = wL₂ ∧ wR₁ = wR₂ := by
  have hL := congrArg LabelCtxt.leftYield h; have hR := congrArg LabelCtxt.rightYield h
  rw [fillCtxt_leftYield, fillCtxt_leftYield] at hL; rw [fillCtxt_rightYield, fillCtxt_rightYield] at hR
  exact ⟨List.ofFn_injective hL, List.ofFn_injective hR⟩

/-- Reconstruct a `LabelCtxt` from its shape and its left/right yields. -/
theorem fillCtxt_of_ctxt {X : Type} :
    ∀ (c : LabelCtxt X),
      fillCtxt c.shape
        (fun i => c.leftYield[i.val]'(c.leftYield_length.symm ▸ i.isLt))
        (fun j => c.rightYield[j.val]'(c.rightYield_length.symm ▸ j.isLt)) = c
  | .hole => rfl
  | .left c r => by
      dsimp only [LabelCtxt.shape, fillCtxt]; congr 1
      · refine Eq.trans ?_ (fillCtxt_of_ctxt c); congr 1; funext j; simp only [LabelCtxt.rightYield]
        exact List.getElem_append_left (by rw [c.rightYield_length]; exact j.isLt)
      · refine Eq.trans ?_ (fillShape_word r); congr 1; funext j
        simp only [LabelCtxt.rightYield, LabelTree.word]
        rw [List.getElem_append_right (by rw [c.rightYield_length]; omega)]
        congr 1; rw [c.rightYield_length]; omega
  | .right l c => by
      dsimp only [LabelCtxt.shape, fillCtxt]; congr 1
      · refine Eq.trans ?_ (fillShape_word l); congr 1; funext i
        simp only [LabelCtxt.leftYield, LabelTree.word]
        exact List.getElem_append_left (by rw [l.yield_length, ← l.shape_deg]; exact i.isLt)
      · refine Eq.trans ?_ (fillCtxt_of_ctxt c); congr 1; funext j; simp only [LabelCtxt.leftYield]
        rw [List.getElem_append_right (by rw [l.yield_length, l.shape_deg]; omega)]
        congr 1; rw [l.yield_length, l.shape_deg]; omega

/-- Exhaustive finite list of all `ParseShape`s of exact degree `d`. -/
def allShapesList : Nat → List ParseShape
  | 0 => []
  | 1 => [.leaf]
  | d + 2 =>
      (List.finRange (d + 1)).flatMap fun k =>
        (allShapesList (k.val + 1)).flatMap fun l =>
          (allShapesList (d + 1 - k.val)).map fun r => .node l r
termination_by d => d
decreasing_by all_goals omega

/-- Every shape in `allShapesList d` has exact degree `d`. -/
theorem mem_allShapesList_deg : ∀ {d : Nat} {s : ParseShape}, s ∈ allShapesList d → s.deg = d
  | 0, _, h => by simp [allShapesList] at h
  | 1, s, h => by simp only [allShapesList, List.mem_singleton] at h; subst h; rfl
  | d + 2, s, h => by
      rw [allShapesList] at h
      simp only [List.mem_flatMap, List.mem_finRange, true_and, List.mem_map] at h
      rcases h with ⟨k, l, hl, r, hr, rfl⟩
      have hld := mem_allShapesList_deg hl; have hrd := mem_allShapesList_deg hr
      simp [ParseShape.deg, hld, hrd]; omega
termination_by d _ _ => d
decreasing_by all_goals omega

/-- Every `ParseShape` of degree `d` belongs to `allShapesList d`. -/
theorem mem_allShapesList_of_deg : ∀ (s : ParseShape), s ∈ allShapesList s.deg
  | .leaf => by rw [ParseShape.deg, allShapesList]; exact List.mem_singleton_self _
  | .node l r => by
      have hl1 := l.one_le_deg; have hr1 := r.one_le_deg
      have hdeg : (ParseShape.node l r).deg = (l.deg + r.deg - 2) + 2 := by simp [ParseShape.deg]; omega
      rw [hdeg, allShapesList]; simp only [List.mem_flatMap, List.mem_finRange, true_and, List.mem_map]
      refine ⟨⟨l.deg - 1, by omega⟩, l, ?_, r, ?_, rfl⟩
      · rw [show l.deg - 1 + 1 = l.deg by omega]; exact mem_allShapesList_of_deg l
      · rw [show l.deg + r.deg - 2 + 1 - (l.deg - 1) = r.deg by omega]; exact mem_allShapesList_of_deg r

/-- Subtype of unlabeled parse shapes of exact degree `d`. -/
abbrev ParseShapeDeg (d : Nat) : Type := { s : ParseShape // s.deg = d }

-- `Fintype` instance for `ParseShapeDeg d`.
noncomputable instance fintypeParseShapeDeg (d : Nat) : Fintype (ParseShapeDeg d) :=
  Fintype.ofFinset (allShapesList d).toFinset fun s => by
    simp only [List.mem_toFinset]
    exact ⟨mem_allShapesList_deg, fun h => h ▸ mem_allShapesList_of_deg s⟩

/-- Exhaustive finite list of all `TopShapeCtxt`s of exact degree `d`. -/
def allShapeCtxtsList : Nat → List TopShapeCtxt
  | 0 => []
  | 1 => [.hole]
  | d + 2 =>
      (List.finRange (d + 1)).flatMap fun k =>
        ((allShapeCtxtsList (k.val + 1)).flatMap fun c =>
          (allShapesList (d + 1 - k.val)).map fun r => .left c r) ++
        ((allShapesList (k.val + 1)).flatMap fun l =>
          (allShapeCtxtsList (d + 1 - k.val)).map fun c => .right l c)
termination_by d => d
decreasing_by all_goals omega

/-- Every context in `allShapeCtxtsList d` has exact degree `d`. -/
theorem mem_allShapeCtxtsList_deg :
    ∀ {d : Nat} {c : TopShapeCtxt}, c ∈ allShapeCtxtsList d → c.deg = d
  | 0, _, h => by simp [allShapeCtxtsList] at h
  | 1, c, h => by simp only [allShapeCtxtsList, List.mem_singleton] at h; subst h; rfl
  | d + 2, c, h => by
      rw [allShapeCtxtsList] at h
      simp only [List.mem_flatMap, List.mem_finRange, true_and, List.mem_append, List.mem_map] at h
      rcases h with ⟨k, ⟨c', hc', r, hr, rfl⟩ | ⟨l, hl, c', hc', rfl⟩⟩
      · have hcd := mem_allShapeCtxtsList_deg hc'; have hrd := mem_allShapesList_deg hr
        simp [TopShapeCtxt.deg, hcd, hrd]; omega
      · have hld := mem_allShapesList_deg hl; have hcd := mem_allShapeCtxtsList_deg hc'
        simp [TopShapeCtxt.deg, hld, hcd]; omega
termination_by d _ _ => d
decreasing_by all_goals omega

/-- Every `TopShapeCtxt` of degree `d` belongs to `allShapeCtxtsList d`. -/
theorem mem_allShapeCtxtsList_of_deg : ∀ (c : TopShapeCtxt), c ∈ allShapeCtxtsList c.deg
  | .hole => by rw [TopShapeCtxt.deg, allShapeCtxtsList]; exact List.mem_singleton_self _
  | .left c r => by
      have hc1 := c.one_le_deg; have hr1 := r.one_le_deg
      have hdeg : (TopShapeCtxt.left c r).deg = (c.deg + r.deg - 2) + 2 := by simp [TopShapeCtxt.deg]; omega
      rw [hdeg, allShapeCtxtsList]
      simp only [List.mem_flatMap, List.mem_finRange, true_and, List.mem_append, List.mem_map]
      refine ⟨⟨c.deg - 1, by omega⟩, Or.inl ⟨c, ?_, r, ?_, rfl⟩⟩
      · rw [show c.deg - 1 + 1 = c.deg by omega]; exact mem_allShapeCtxtsList_of_deg c
      · rw [show c.deg + r.deg - 2 + 1 - (c.deg - 1) = r.deg by omega]; exact mem_allShapesList_of_deg r
  | .right l c => by
      have hl1 := l.one_le_deg; have hc1 := c.one_le_deg
      have hdeg : (TopShapeCtxt.right l c).deg = (l.deg + c.deg - 2) + 2 := by simp [TopShapeCtxt.deg]; omega
      rw [hdeg, allShapeCtxtsList]
      simp only [List.mem_flatMap, List.mem_finRange, true_and, List.mem_append, List.mem_map]
      refine ⟨⟨l.deg - 1, by omega⟩, Or.inr ⟨l, ?_, c, ?_, rfl⟩⟩
      · rw [show l.deg - 1 + 1 = l.deg by omega]; exact mem_allShapesList_of_deg l
      · rw [show l.deg + c.deg - 2 + 1 - (l.deg - 1) = c.deg by omega]; exact mem_allShapeCtxtsList_of_deg c

/-- Subtype of unlabeled top-down shape contexts of exact degree `d`. -/
abbrev TopShapeCtxtDeg (d : Nat) : Type := { c : TopShapeCtxt // c.deg = d }

-- `Fintype` instance for `TopShapeCtxtDeg d`.
noncomputable instance fintypeTopShapeCtxtDeg (d : Nat) : Fintype (TopShapeCtxtDeg d) :=
  Fintype.ofFinset (allShapeCtxtsList d).toFinset fun c => by
    simp only [List.mem_toFinset]
    exact ⟨mem_allShapeCtxtsList_deg, fun h => h ▸ mem_allShapeCtxtsList_of_deg c⟩

/-- Subtype of labeled binary trees of exact degree `d`. -/
abbrev LabelTreeDeg (X : Type) (d : Nat) : Type := { t : LabelTree X // t.deg = d }

/-- Subtype of labeled binary trees of degree at most `d`. -/
abbrev LabelTreeLe (X : Type) (d : Nat) : Type := { t : LabelTree X // t.deg ≤ d }

/-- Subtype of labeled contexts of exact degree `d`. -/
abbrev LabelCtxtDeg (X : Type) (d : Nat) : Type := { c : LabelCtxt X // c.deg = d }

/-- Subtype of labeled contexts of degree at most `d`. -/
abbrev LabelCtxtLe (X : Type) (d : Nat) : Type := { c : LabelCtxt X // c.deg ≤ d }

/-- Equivalence between `LabelTreeDeg X d` and `(ParseShapeDeg d) × (Fin d → X)`. -/
def labelTreeDegEquiv (X : Type) (d : Nat) : LabelTreeDeg X d ≃ ParseShapeDeg d × (Fin d → X) where
  toFun t := (⟨t.1.shape, t.1.shape_deg.trans t.2⟩,
    fun i => t.1.word ⟨i.val, Nat.lt_of_lt_of_eq i.isLt t.2.symm⟩)
  invFun p := ⟨fillShape p.1.1 (fun i => p.2 ⟨i.val, Nat.lt_of_lt_of_eq i.isLt p.1.2⟩),
    (fillShape_deg _ _).trans p.1.2⟩
  left_inv t := Subtype.ext (by simpa only [] using fillShape_word t.1)
  right_inv := fun ⟨⟨s, hs⟩, w⟩ => by
    ext
    · simp [fillShape_shape]
    · simp only [LabelTree.word]
      have hy := fillShape_yield s (fun i : Fin s.deg => w ⟨i.val, Nat.lt_of_lt_of_eq i.isLt hs⟩); grind

-- `Fintype` instance for `LabelTreeDeg X d` when `X` is finite.
noncomputable instance fintypeLabelTreeDeg (X : Type) [Fintype X] (d : Nat) :
    Fintype (LabelTreeDeg X d) := Fintype.ofEquiv _ (labelTreeDegEquiv X d).symm

/-- Equivalence splitting `LabelTreeLe X d` by exact degree `k ∈ Fin (d + 1)`. -/
def labelTreeLeEquiv (X : Type) (d : Nat) :
    LabelTreeLe X d ≃ Σ k : Fin (d + 1), LabelTreeDeg X k.val where
  toFun t := ⟨⟨t.1.deg, Nat.lt_succ_of_le t.2⟩, ⟨t.1, rfl⟩⟩
  invFun p := ⟨p.2.1, p.2.2.le.trans (Nat.le_of_lt_succ p.1.isLt)⟩
  left_inv _ := rfl
  right_inv := fun ⟨⟨_, _⟩, ⟨_, ht⟩⟩ => by cases ht; rfl

-- `Fintype` instance for `LabelTreeLe X d` when `X` is finite.
noncomputable instance fintypeLabelTreeLe (X : Type) [Fintype X] (d : Nat) :
    Fintype (LabelTreeLe X d) := Fintype.ofEquiv _ (labelTreeLeEquiv X d).symm

/-- Equivalence between `LabelCtxtDeg X d` and sigma of shapes with left/right leaf words. -/
def labelCtxtDegEquiv (X : Type) (d : Nat) :
    LabelCtxtDeg X d ≃
      Σ r : TopShapeCtxtDeg d, (Fin r.1.leftDeg → X) × (Fin r.1.rightDeg → X) where
  toFun c :=
    ⟨⟨c.1.shape, c.1.shape_deg.trans c.2⟩,
      (fun i => c.1.leftYield[i.val]'(c.1.leftYield_length.symm ▸ i.isLt),
       fun j => c.1.rightYield[j.val]'(c.1.rightYield_length.symm ▸ j.isLt))⟩
  invFun p := ⟨fillCtxt p.1.1 p.2.1 p.2.2, by rw [← LabelCtxt.shape_deg, fillCtxt_shape]; exact p.1.2⟩
  left_inv c := Subtype.ext (fillCtxt_of_ctxt c.1)
  right_inv := fun ⟨⟨r, _⟩, ⟨wL, wR⟩⟩ => by
    refine Sigma.ext (Subtype.ext (fillCtxt_shape r wL wR)) ?_
    have hpair : ∀ (s : TopShapeCtxt) (_ : s = r) (lL lR : List X)
        (hlL : lL.length = s.leftDeg) (hlR : lR.length = s.rightDeg)
        (_ : lL = List.ofFn wL) (_ : lR = List.ofFn wR),
        ((fun i : Fin s.leftDeg => lL[i.val]'(hlL.symm ▸ i.isLt)),
         (fun j : Fin s.rightDeg => lR[j.val]'(hlR.symm ▸ j.isLt))) ≍ (wL, wR) := by
      rintro s rfl lL lR hlL hlR rfl rfl
      exact heq_of_eq (Prod.ext (funext fun i => by simp) (funext fun j => by simp))
    exact hpair _ (fillCtxt_shape r wL wR) _ _ (fillCtxt r wL wR).leftYield_length
      (fillCtxt r wL wR).rightYield_length (fillCtxt_leftYield r wL wR) (fillCtxt_rightYield r wL wR)

-- `Fintype` instance for `LabelCtxtDeg X d` when `X` is finite.
noncomputable instance fintypeLabelCtxtDeg (X : Type) [Fintype X] (d : Nat) :
    Fintype (LabelCtxtDeg X d) := Fintype.ofEquiv _ (labelCtxtDegEquiv X d).symm

/-- Equivalence splitting `LabelCtxtLe X d` by exact degree `k ∈ Fin (d + 1)`. -/
def labelCtxtLeEquiv (X : Type) (d : Nat) :
    LabelCtxtLe X d ≃ Σ k : Fin (d + 1), LabelCtxtDeg X k.val where
  toFun c := ⟨⟨c.1.deg, Nat.lt_succ_of_le c.2⟩, ⟨c.1, rfl⟩⟩
  invFun p := ⟨p.2.1, p.2.2.le.trans (Nat.le_of_lt_succ p.1.isLt)⟩
  left_inv _ := rfl
  right_inv := fun ⟨⟨_, _⟩, ⟨_, hc⟩⟩ => by cases hc; rfl

-- `Fintype` instance for `LabelCtxtLe X d` when `X` is finite.
noncomputable instance fintypeLabelCtxtLe (X : Type) [Fintype X] (d : Nat) :
    Fintype (LabelCtxtLe X d) := Fintype.ofEquiv _ (labelCtxtLeEquiv X d).symm

/-! ## Section 2: Non-Associative Circuits, Runs (Def. 2 & Lemma 4), & Matrix-Rank Utilities -/

/-- Acyclic arithmetic circuit in FLOS '20 normal form (Section 2.1): `size` addition gates
indexed by `Fin size`, input-to-addition weights `inWeight`, multiplication weights
`mulWeight v u w` (combining arcs from multiplication gate `u × w` into addition gate `v`),
output weights `outWeight`, and topological acyclicity `u < v ∧ w < v`. -/
structure NonAssocCircuit (F : Type*) (X : Type) [Semiring F] : Type _ where
  -- Number of addition gates `|C| = |V_⊕|`.
  size : Nat
  -- Weight of arc from input variable `x` into addition gate `v`.
  inWeight : Fin size → X → F
  -- Weight of multiplication `u × w` feeding into addition gate `v`.
  mulWeight : Fin size → Fin size → Fin size → F
  -- Output weight of addition gate `v`.
  outWeight : Fin size → F
  -- Topological acyclicity: nonzero multiplication edges strictly increase gate index.
  acyclic : ∀ v u w : Fin size, mulWeight v u w ≠ 0 → u.val < v.val ∧ w.val < v.val

/-- Non-associative polynomial coefficient `f^v(t)` computed at addition gate `v` of `C`. -/
def NonAssocCircuit.evalGate {F : Type*} [Semiring F] {X : Type}
    (C : NonAssocCircuit F X) (v : Fin C.size) : LabelTree X → F
  | .leaf x => C.inWeight v x
  | .node t₁ t₂ =>
      ∑ u : Fin C.size, ∑ w : Fin C.size,
        C.mulWeight v u w * C.evalGate u t₁ * C.evalGate w t₂

/-- Non-associative polynomial `f(t)` computed by the circuit `C`. -/
def NonAssocCircuit.evalOut {F : Type*} [Semiring F] {X : Type}
    (C : NonAssocCircuit F X) (t : LabelTree X) : F :=
  ∑ v : Fin C.size, C.outWeight v * C.evalGate v t

/-- Context evaluation from outer gate `u` down to hole gate `v` on a context `c`: the sum of
weights of all partial runs of `c` rooted at `u` with hole mapped to `v`. -/
def NonAssocCircuit.evalCtxtGate {F : Type*} [Semiring F] {X : Type}
    (C : NonAssocCircuit F X) (v : Fin C.size) : Fin C.size → LabelCtxt X → F
  | u, .hole => if u = v then 1 else 0
  | u, .left c r =>
      ∑ a : Fin C.size, ∑ b : Fin C.size,
        C.mulWeight u a b * C.evalCtxtGate v a c * C.evalGate b r
  | u, .right l c =>
      ∑ a : Fin C.size, ∑ b : Fin C.size,
        C.mulWeight u a b * C.evalGate a l * C.evalCtxtGate v b c

/-- Context polynomial `g^v(c)` computed by the auxiliary circuit `C_2^v` in Theorem 5. -/
def NonAssocCircuit.ctxtWeight {F : Type*} [Semiring F] {X : Type}
    (C : NonAssocCircuit F X) (v : Fin C.size) (c : LabelCtxt X) : F :=
  ∑ u : Fin C.size, C.outWeight u * C.evalCtxtGate v u c

/-- **Gate-Level Context Splitting Identity (`evalGate_plug`):**
Evaluating gate `u` on `c.plug t` splits over the gate `v` assigned to the hole of `c`. -/
theorem NonAssocCircuit.evalGate_plug {F : Type*} [CommSemiring F] {X : Type}
    (C : NonAssocCircuit F X) (u : Fin C.size) (c : LabelCtxt X) (t : LabelTree X) :
    C.evalGate u (c.plug t) = ∑ v : Fin C.size, C.evalCtxtGate v u c * C.evalGate v t := by
  induction c generalizing u with
  | hole =>
      simp [LabelCtxt.plug, NonAssocCircuit.evalCtxtGate]
  | left c r ih =>
      simp only [LabelCtxt.plug, NonAssocCircuit.evalGate, NonAssocCircuit.evalCtxtGate, ih]
      simp_rw [Finset.mul_sum, Finset.sum_mul, mul_assoc]
      conv_lhs =>
        arg 2; ext a
        rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      congr 1; funext v
      congr 1; funext a
      congr 1; funext b
      ring
  | right l c ih =>
      simp only [LabelCtxt.plug, NonAssocCircuit.evalGate, NonAssocCircuit.evalCtxtGate, ih]
      simp_rw [Finset.mul_sum, Finset.sum_mul, mul_assoc]
      conv_lhs =>
        arg 2; ext a
        rw [Finset.sum_comm]
      rw [Finset.sum_comm]

/-- **Circuit-Level Hankel Run-Splitting Identity (`evalOut_plug`, FLOS '20 Theorem 5 core):**
For every `c : LabelCtxt X` and `t : LabelTree X`,
`C.evalOut (c.plug t) = ∑ v : Fin C.size, C.ctxtWeight v c * C.evalGate v t`. -/
theorem NonAssocCircuit.evalOut_plug {F : Type*} [CommSemiring F] {X : Type}
    (C : NonAssocCircuit F X) (c : LabelCtxt X) (t : LabelTree X) :
    C.evalOut (c.plug t) = ∑ v : Fin C.size, C.ctxtWeight v c * C.evalGate v t := by
  simp only [NonAssocCircuit.evalOut, NonAssocCircuit.ctxtWeight, NonAssocCircuit.evalGate_plug]
  simp_rw [Finset.mul_sum, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]

/-- **Definition 2 (Run of a Non-Associative Circuit):**
A gate assignment tree `ρ` mapping every node of `t : LabelTree X` to an addition gate
`Fin C.size`. -/
inductive Run {F : Type*} [Semiring F] {X : Type} (C : NonAssocCircuit F X) :
    LabelTree X → Type where
  | leaf (v : Fin C.size) (x : X) : Run C (.leaf x)
  | node {t₁ t₂ : LabelTree X} (v : Fin C.size) (ρ₁ : Run C t₁) (ρ₂ : Run C t₂) :
      Run C (.node t₁ t₂)
  deriving DecidableEq

/-- Root addition gate assigned by a run `ρ`. -/
def Run.root {F : Type*} [Semiring F] {X : Type} {C : NonAssocCircuit F X} :
    {t : LabelTree X} → Run C t → Fin C.size
  | _, .leaf v _ => v
  | _, .node v _ _ => v

/-- Internal weight product of a run `ρ` (without the root output weight). -/
def Run.innerVal {F : Type*} [Semiring F] {X : Type} {C : NonAssocCircuit F X} :
    {t : LabelTree X} → Run C t → F
  | _, .leaf v x => C.inWeight v x
  | _, .node v ρ₁ ρ₂ => C.mulWeight v ρ₁.root ρ₂.root * ρ₁.innerVal * ρ₂.innerVal

/-- Total value `val(ρ)` of a run `ρ` (including `C.outWeight ρ.root`). -/
def Run.val {F : Type*} [Semiring F] {X : Type} {C : NonAssocCircuit F X}
    {t : LabelTree X} (ρ : Run C t) : F :=
  C.outWeight ρ.root * ρ.innerVal

/-- Equivalence splitting `Run C (.leaf x)` as `Fin C.size`. -/
def runLeafEquiv {F : Type*} [Semiring F] {X : Type} (C : NonAssocCircuit F X) (x : X) :
    Run C (.leaf x) ≃ Fin C.size where
  toFun | .leaf v _ => v
  invFun v := .leaf v x
  left_inv | .leaf _ _ => rfl
  right_inv _ := rfl

/-- Equivalence splitting `Run C (.node t₁ t₂)` as `Fin C.size × Run C t₁ × Run C t₂`. -/
def runNodeEquiv {F : Type*} [Semiring F] {X : Type} (C : NonAssocCircuit F X)
    (t₁ t₂ : LabelTree X) :
    Run C (.node t₁ t₂) ≃ Fin C.size × Run C t₁ × Run C t₂ where
  toFun | .node v ρ₁ ρ₂ => (v, ρ₁, ρ₂)
  invFun p := .node p.1 p.2.1 p.2.2
  left_inv | .node _ _ _ => rfl
  right_inv _ := rfl

-- `Fintype` instance for `Run C t`.
noncomputable instance fintypeRun {F : Type*} [Semiring F] {X : Type} (C : NonAssocCircuit F X) :
    (t : LabelTree X) → Fintype (Run C t)
  | .leaf x => Fintype.ofEquiv _ (runLeafEquiv C x).symm
  | .node t₁ t₂ =>
      letI := fintypeRun C t₁
      letI := fintypeRun C t₂
      Fintype.ofEquiv _ (runNodeEquiv C t₁ t₂).symm

/-- Gate evaluation equals the sum of `innerVal` over all runs rooted at `v`. -/
theorem NonAssocCircuit.evalGate_eq_sum_runs {F : Type*} [CommSemiring F] {X : Type}
    (C : NonAssocCircuit F X) :
    ∀ (t : LabelTree X) (v : Fin C.size),
      C.evalGate v t = ∑ ρ : Run C t, if ρ.root = v then ρ.innerVal else 0
  | .leaf x, v => by
      rw [Fintype.sum_equiv (runLeafEquiv C x) _ (fun u => if u = v then C.inWeight u x else 0)
        (fun ρ => by cases ρ; rfl)]; simp [NonAssocCircuit.evalGate]
  | .node t₁ t₂, v => by
      rw [Fintype.sum_equiv (runNodeEquiv C t₁ t₂) _
        (fun p => if p.1 = v then
          C.mulWeight p.1 p.2.1.root p.2.2.root * p.2.1.innerVal * p.2.2.innerVal else 0)
        (fun ρ => by cases ρ; rfl), Fintype.sum_prod_type]
      rw [Finset.sum_eq_single v]
      · simp only [↓reduceIte, Fintype.sum_prod_type, NonAssocCircuit.evalGate,
          evalGate_eq_sum_runs C t₁, evalGate_eq_sum_runs C t₂]
        trans ∑ ρ₁ : Run C t₁, ∑ ρ₂ : Run C t₂, ∑ u : Fin C.size, ∑ w : Fin C.size,
            if ρ₁.root = u ∧ ρ₂.root = w then C.mulWeight v u w * ρ₁.innerVal * ρ₂.innerVal else 0
        · simp_rw [Finset.mul_sum, Finset.sum_mul]
          conv_lhs => arg 2; ext u; arg 2; ext w; rw [Finset.sum_comm]
          conv_lhs => arg 2; ext u; rw [Finset.sum_comm]; arg 2; ext ρ₁; rw [Finset.sum_comm]
          rw [Finset.sum_comm]
          conv_lhs => arg 2; ext ρ₁; rw [Finset.sum_comm]
          congr 1; funext ρ₁; congr 1; funext ρ₂; congr 1; funext u; congr 1; funext w
          split_ifs <;> simp_all [mul_assoc]
        · congr 1; funext ρ₁; congr 1; funext ρ₂
          rw [Finset.sum_eq_single ρ₁.root]
          · rw [Finset.sum_eq_single ρ₂.root]
            · simp
            · intro w _ hw; simp [hw.symm]
            · intro h; exact absurd (Finset.mem_univ _) h
          · intro u _ hu; exact Finset.sum_eq_zero fun w _ => by simp [hu.symm]
          · intro h; exact absurd (Finset.mem_univ _) h
      · intro b _ hb; exact Finset.sum_eq_zero fun p _ => by simp [hb]
      · intro h; exact absurd (Finset.mem_univ _) h

/-- **FLOS '20 Lemma 4 (`flos20_lemma4_evalOut_eq_sum_runs`):**
The coefficient `C.evalOut t` of monomial `t` equals the sum of `ρ.val` over all runs `ρ` of `C`
over `t`. -/
theorem flos20_lemma4_evalOut_eq_sum_runs {F : Type*} [CommSemiring F] {X : Type}
    (C : NonAssocCircuit F X) (t : LabelTree X) :
    C.evalOut t = ∑ ρ : Run C t, ρ.val := by
  simp only [NonAssocCircuit.evalOut, NonAssocCircuit.evalGate_eq_sum_runs, Finset.mul_sum]
  rw [Finset.sum_comm]
  congr 1; funext ρ
  simp [Run.val]

/-! ### Reusable Matrix-Rank Utilities -/

/-- If a matrix `M` has at least one nonzero entry, then `1 ≤ M.rank`. -/
theorem matrix_rank_pos_of_ne_zero {α β F : Type*} [Fintype α] [Fintype β] [Field F]
    {M : Matrix α β F} {u : α} {v : β} (h : M u v ≠ 0) : 1 ≤ M.rank := by
  classical
  have hnz : (⟨M.mulVecLin (Pi.single v 1), ⟨Pi.single v 1, rfl⟩⟩ :
      LinearMap.range M.mulVecLin) ≠ 0 := by
    intro h0
    have hu := congrFun (congrArg Subtype.val h0) u
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct] at hu
    rw [Finset.sum_eq_single v] at hu
    · simp at hu; exact h hu
    · intro x _ hx; simp [Pi.single_eq_of_ne hx]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have hind : LinearIndependent F (fun _ : Fin 1 =>
      (⟨M.mulVecLin (Pi.single v 1), ⟨Pi.single v 1, rfl⟩⟩ : LinearMap.range M.mulVecLin)) := by
    rw [Fintype.linearIndependent_iff]; intro g hg i
    have h1 : g 0 • (⟨M.mulVecLin (Pi.single v 1), ⟨Pi.single v 1, rfl⟩⟩ :
        LinearMap.range M.mulVecLin) = 0 := by simpa using hg
    have h0 := (smul_eq_zero.mp h1).resolve_right hnz
    fin_cases i; exact h0
  simpa [Matrix.rank] using LinearIndependent.fintype_card_le_finrank hind

/-- Rank of a sum of two matrices is at most the sum of their ranks. -/
theorem matrix_rank_add_le {α β F : Type*} [Fintype α] [Fintype β] [Field F]
    (A B : Matrix α β F) : (A + B).rank ≤ A.rank + B.rank := by
  unfold Matrix.rank
  rw [Matrix.mulVecLin_add]
  exact le_trans (Submodule.finrank_mono (LinearMap.range_add_le _ _))
    (Submodule.finrank_add_le_finrank_add_finrank _ _)

/-- Rank of a finite sum of matrices is at most the sum of their ranks. -/
theorem matrix_rank_finset_sum_le {ι α β F : Type*} [Fintype α] [Fintype β] [Field F]
    (s : Finset ι) (M : ι → Matrix α β F) :
    (∑ i ∈ s, M i).rank ≤ ∑ i ∈ s, (M i).rank := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi]
      exact (matrix_rank_add_le _ _).trans (Nat.add_le_add_left ih _)

/-- An outer-product matrix `fun i j => u i * v j` has rank at most `1`. -/
theorem matrix_rank_outer_le_one {α β F : Type*} [Fintype α] [Fintype β] [Field F]
    (u : α → F) (v : β → F) : (Matrix.of fun i j => u i * v j).rank ≤ 1 := by
  let A : Matrix α Unit F := Matrix.of fun i _ => u i
  let B : Matrix Unit β F := Matrix.of fun _ j => v j
  have hAB : (Matrix.of fun i j => u i * v j) = A * B := by
    ext i j; simp [A, B, Matrix.mul_apply]
  rw [hAB]
  exact (Matrix.rank_mul_le_left A B).trans (by simpa using Matrix.rank_le_card_width A)

/-- Reindexing rows and columns by equivalences preserves matrix rank. -/
theorem matrix_rank_submatrix_equiv {α α' β β' F : Type*}
    [Fintype α] [Fintype α'] [Fintype β] [Fintype β'] [Field F]
    (M : Matrix α β F) (e₁ : α' ≃ α) (e₂ : β' ≃ β) :
    (M.submatrix e₁ e₂).rank = M.rank := by
  classical
  let P : Matrix α' α F := Matrix.of fun i j => if e₁ i = j then 1 else 0
  let Q : Matrix β β' F := Matrix.of fun i j => if i = e₂ j then 1 else 0
  let Pinv : Matrix α α' F := Matrix.of fun i j => if i = e₁ j then 1 else 0
  let Qinv : Matrix β' β F := Matrix.of fun i j => if e₂ i = j then 1 else 0
  have h1 : M.submatrix e₁ e₂ = P * M * Q := by
    ext i j
    simp only [Matrix.submatrix_apply, Matrix.mul_apply, P, Q, Matrix.of_apply]
    trans ∑ k : β, (∑ r : α, (if e₁ i = r then (1 : F) else 0) * M r k) *
        (if k = e₂ j then 1 else 0)
    · simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
        mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ]
    · rfl
  have h2 : M = Pinv * (M.submatrix e₁ e₂) * Qinv := by
    ext i j
    simp only [Matrix.mul_apply, Pinv, Qinv, Matrix.of_apply, Matrix.submatrix_apply]
    trans ∑ k : β', (∑ r : α', (if i = e₁ r then (1 : F) else 0) * M (e₁ r) (e₂ k)) *
        (if e₂ k = j then 1 else 0)
    · rw [Finset.sum_eq_single (e₂.symm j)]
      · rw [Finset.sum_eq_single (e₁.symm i)]
        · simp
        · intro r _ hr
          have hne : i ≠ e₁ r := fun h => hr (e₁.symm_apply_eq.mpr h).symm
          simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro k _ hk
        have hne : e₂ k ≠ j := fun h => hk (e₂.eq_symm_apply.mpr h)
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rfl
  apply le_antisymm
  · conv_lhs => rw [h1]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
  · conv_lhs => rw [h2]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)

/-- Any submatrix `M.submatrix f g` (not even requiring injectivity of `f, g`) has rank at most
`M.rank`. -/
theorem matrix_rank_submatrix_le {α α' β β' F : Type*}
    [Fintype α] [Fintype α'] [Fintype β] [Fintype β'] [Field F]
    (M : Matrix α β F) (f : α' → α) (g : β' → β) :
    (M.submatrix f g).rank ≤ M.rank := by
  classical
  let P : Matrix α' α F := Matrix.of fun i j => if f i = j then 1 else 0
  let Q : Matrix β β' F := Matrix.of fun i j => if i = g j then 1 else 0
  have h : M.submatrix f g = P * M * Q := by
    ext i j
    simp only [Matrix.submatrix_apply, Matrix.mul_apply, P, Q, Matrix.of_apply]
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq']
  rw [h]
  exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)

/-- Restricting columns of a matrix `M` to a subset `P` containing every nonzero column preserves
its rank. -/
theorem matrix_rank_restrict_nonzero_cols {α β F : Type*} [Fintype α] [Fintype β] [Field F]
    (M : Matrix α β F) (P : β → Prop) [DecidablePred P]
    (hzero : ∀ i j, ¬ P j → M i j = 0) :
    (M.submatrix id (fun j : { j : β // P j } => j.1)).rank = M.rank := by
  classical
  apply le_antisymm
  · exact matrix_rank_submatrix_le M id _
  · let Q : Matrix { j : β // P j } β F := Matrix.of fun j' j => if j'.1 = j then 1 else 0
    have hfac : M = (M.submatrix id (fun j : { j : β // P j } => j.1)) * Q := by
      ext i j
      simp only [Matrix.mul_apply, Matrix.submatrix_apply, id_eq, Q, Matrix.of_apply]
      by_cases hj : P j
      · rw [Finset.sum_eq_single ⟨j, hj⟩]
        · simp
        · intro k _ hk; simp [show k.1 ≠ j from fun h => hk (Subtype.ext h)]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · rw [hzero i j hj]
        exact (Finset.sum_eq_zero fun k _ => by
          simp [show k.1 ≠ j from fun h => hj (h ▸ k.2)]).symm
    conv_lhs => rw [hfac]
    exact Matrix.rank_mul_le_left _ _

/-- A matrix whose entries vanish whenever `blockR i ≠ blockC j` has rank equal to the sum of the
ranks of its diagonal blocks. -/
theorem matrix_rank_block_diag {α β ι F : Type*} [Fintype α] [Fintype β] [Fintype ι]
    [DecidableEq ι] [Field F] (M : Matrix α β F) (bR : α → ι) (bC : β → ι)
    (hdiag : ∀ i j, bR i ≠ bC j → M i j = 0) :
    M.rank = ∑ k : ι,
      (M.submatrix (fun i : { a : α // bR a = k } => i.1)
        (fun j : { b : β // bC b = k } => j.1)).rank := by
  classical
  let Mblk (k : ι) : Matrix α β F := Matrix.of fun i j => if bR i = k ∧ bC j = k then M i j else 0
  have hsum : M = ∑ k : ι, Mblk k := by
    ext i j; rw [Matrix.sum_apply, Finset.sum_eq_single (bR i)]
    · by_cases hbc : bR i = bC j <;> simp [Mblk, hbc, hdiag i j]
    · intro k _ hk; simp [Mblk, hk.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hblk_rank : ∀ k : ι,
      (Mblk k).rank = (M.submatrix (fun i : { a : α // bR a = k } => i.1)
        (fun j : { b : β // bC b = k } => j.1)).rank := by
    intro k
    let S := M.submatrix (fun i : { a : α // bR a = k } => i.1) (fun j : { b : β // bC b = k } => j.1)
    apply le_antisymm
    · let E : Matrix α { a : α // bR a = k } F := Matrix.of fun i a => if i = a.1 then 1 else 0
      let R : Matrix { b : β // bC b = k } β F := Matrix.of fun b j => if b.1 = j then 1 else 0
      have hfac : Mblk k = E * S * R := by
        ext i j; simp only [Mblk, Matrix.of_apply, Matrix.mul_apply, E, R, S, Matrix.submatrix_apply]
        by_cases hri : bR i = k
        · by_cases hcj : bC j = k
          · simp only [hri, hcj, and_self, ↓reduceIte]
            rw [Finset.sum_eq_single ⟨j, hcj⟩]
            · rw [Finset.sum_eq_single ⟨i, hri⟩]
              · simp
              · intro a _ ha; simp [show i ≠ a.1 from fun h => ha (Subtype.ext h.symm)]
              · intro h; exact absurd (Finset.mem_univ _) h
            · intro b _ hb; simp [show b.1 ≠ j from fun h => hb (Subtype.ext h)]
            · intro h; exact absurd (Finset.mem_univ _) h
          · simp only [hri, hcj, and_false, ↓reduceIte]
            exact (Finset.sum_eq_zero fun b _ => by simp [show b.1 ≠ j from fun h => hcj (h ▸ b.2)]).symm
        · simp only [hri, false_and, ↓reduceIte]
          exact (Finset.sum_eq_zero fun b _ => by
            have h0 : (∑ a : { a : α // bR a = k }, (if i = a.1 then (1 : F) else 0) * M a.1 b.1) = 0 :=
              Finset.sum_eq_zero fun a _ => by simp [show i ≠ a.1 from fun h => hri (h ▸ a.2)]
            rw [h0, zero_mul]).symm
      rw [hfac]; exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
    · change S.rank ≤ (Mblk k).rank
      rw [show S = (Mblk k).submatrix (fun i : { a : α // bR a = k } => i.1)
        (fun j : { b : β // bC b = k } => j.1) from by ext i j; simp [S, Mblk, i.2, j.2]]
      exact matrix_rank_submatrix_le _ _ _
  apply le_antisymm
  · conv_lhs => rw [hsum]
    exact (matrix_rank_finset_sum_le Finset.univ Mblk).trans
      (le_of_eq (Finset.sum_congr rfl fun k _ => hblk_rank k))
  · let rangeK (k : ι) : Submodule F (α → F) := LinearMap.range (Mblk k).mulVecLin
    have hle_range : ∀ k : ι, rangeK k ≤ LinearMap.range M.mulVecLin := by
      rintro k _ ⟨x, rfl⟩; refine ⟨fun j => if bC j = k then x j else 0, funext fun i => ?_⟩
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Mblk, Matrix.of_apply]
      congr 1; funext j; by_cases hcj : bC j = k
      · by_cases hri : bR i = k
        · simp [hri, hcj]
        · simp [hri, hcj, hdiag i j fun h => hri (h.trans hcj)]
      · simp [hcj]
    have hsupp_k : ∀ (k : ι) (y : α → F), y ∈ rangeK k → ∀ i, bR i ≠ k → y i = 0 := by
      rintro k _ ⟨x, rfl⟩ i hi; simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Mblk, Matrix.of_apply]
      exact Finset.sum_eq_zero fun j _ => by simp [hi]
    have hfin_set : ∀ s : Finset ι,
        (∀ y ∈ (⨆ k ∈ s, rangeK k), ∀ i, bR i ∉ s → y i = 0) ∧
        Module.finrank F (⨆ k ∈ s, rangeK k : Submodule F (α → F)) = ∑ k ∈ s, Module.finrank F (rangeK k) := by
      intro s; induction s using Finset.induction_on with
      | empty =>
          exact ⟨fun y hy i _ => by simp only [Finset.notMem_empty, iSup_false, iSup_bot,
            Submodule.mem_bot] at hy; simp [hy], by simp⟩
      | insert k s hks ih =>
          have hsup_eq : (⨆ j ∈ insert k s, rangeK j) = rangeK k ⊔ (⨆ j ∈ s, rangeK j) := by
            simp only [Finset.mem_insert, iSup_or, iSup_sup_eq, iSup_iSup_eq_left]
          have hdisj : Disjoint (rangeK k) (⨆ j ∈ s, rangeK j) := by
            rw [Submodule.disjoint_def]; intro y hyk hys; funext i
            by_cases hri : bR i = k
            · exact ih.1 y hys i (hri ▸ hks)
            · exact hsupp_k k y hyk i hri
          refine ⟨fun y hy i hi => ?_, ?_⟩
          · rw [hsup_eq, Submodule.mem_sup] at hy; rcases hy with ⟨y₁, hy₁, y₂, hy₂, rfl⟩
            simp [hsupp_k k y₁ hy₁ i fun h => hi (h ▸ Finset.mem_insert_self k s),
              ih.1 y₂ hy₂ i fun h => hi (Finset.mem_insert_of_mem h)]
          · rw [hsup_eq, Finset.sum_insert hks]
            have hmod := Submodule.finrank_sup_add_finrank_inf_eq (rangeK k) (⨆ j ∈ s, rangeK j)
            rw [hdisj.eq_bot, finrank_bot, add_zero] at hmod; rw [hmod, ih.2]
    have hfin := Submodule.finrank_mono (iSup₂_le fun k (_ : k ∈ (Finset.univ : Finset ι)) => hle_range k)
    rw [(hfin_set Finset.univ).2] at hfin
    exact (le_of_eq (Finset.sum_congr rfl fun k _ => (hblk_rank k).symm)).trans hfin

/-- A permutation matrix `P u v = if u = σ v then 1 else 0` has full rank `Fintype.card β` over
every field `F`. -/
theorem matrix_rank_perm_eq {α β F : Type*} [Fintype α] [Fintype β] [DecidableEq α] [Field F]
    (σ : β ≃ α) : (Matrix.of fun u v => if u = σ v then (1 : F) else 0).rank = Fintype.card β := by
  classical
  let P : Matrix α β F := Matrix.of fun u v => if u = σ v then 1 else 0
  have h1 : P.submatrix σ id = (1 : Matrix β β F) := by
    ext i j
    simp [P, Matrix.one_apply, σ.injective.eq_iff]
  have hr := matrix_rank_submatrix_equiv P σ (Equiv.refl β)
  rw [show P.submatrix σ (Equiv.refl β) = (1 : Matrix β β F) from h1, Matrix.rank_one] at hr
  exact hr.symm

/-! ## Section 3: Non-Commutative Hankel Matrix & Theorem 5 (Both Directions) -/

/-- Degree-`d` truncated non-commutative Hankel matrix `H_f(c, t) = f(c[t])` with rows indexed by
contexts of degree `≤ d` and columns indexed by labeled trees of degree `≤ d`. -/
def hankelMat {F : Type*} [Semiring F] {X : Type} (d : Nat) (f : LabelTree X → F) :
    Matrix (LabelCtxtLe X d) (LabelTreeLe X d) F :=
  Matrix.of fun c t => f (c.1.plug t.1)

/-- Degree-`k` block `H_{k, d+1-k}` of the Hankel matrix for a homogeneous degree-`d` polynomial. -/
def hankelBlock {F : Type*} [Semiring F] {X : Type} (d k : Nat) (f : LabelTree X → F) :
    Matrix (LabelCtxtDeg X (d + 1 - k)) (LabelTreeDeg X k) F :=
  Matrix.of fun c t => f (c.1.plug t.1)

/-- A non-associative polynomial `f : LabelTree X → F` is homogeneous of degree `d` if `f t = 0`
whenever `t.deg ≠ d`. -/
def IsHomogTreePoly {F : Type*} [Zero F] {X : Type} (d : Nat) (f : LabelTree X → F) : Prop :=
  ∀ t : LabelTree X, t.deg ≠ d → f t = 0

/-- **FLOS '20 Theorem 5 (Non-Commutative Lower Bound, `flos20_thm5_noncomm_lb`):**
Over every field `F` and for every degree bound `d`, any non-associative circuit `C` satisfies
`(hankelMat d C.evalOut).rank ≤ C.size`. -/
theorem flos20_thm5_noncomm_lb {F : Type*} [Field F] {X : Type} [Fintype X]
    (d : Nat) (C : NonAssocCircuit F X) :
    (hankelMat d C.evalOut).rank ≤ C.size := by
  have hdecomp : hankelMat d C.evalOut =
      ∑ v : Fin C.size, Matrix.of (fun (c : LabelCtxtLe X d) (t : LabelTreeLe X d) =>
        C.ctxtWeight v c.1 * C.evalGate v t.1) := by
    ext c t
    rw [Matrix.sum_apply]
    exact C.evalOut_plug c.1 t.1
  rw [hdecomp]
  calc
    (∑ v : Fin C.size, Matrix.of (fun (c : LabelCtxtLe X d) (t : LabelTreeLe X d) =>
        C.ctxtWeight v c.1 * C.evalGate v t.1)).rank
      ≤ ∑ v : Fin C.size, (Matrix.of (fun (c : LabelCtxtLe X d) (t : LabelTreeLe X d) =>
          C.ctxtWeight v c.1 * C.evalGate v t.1)).rank :=
        matrix_rank_finset_sum_le Finset.univ _
    _ ≤ ∑ _v : Fin C.size, 1 := Finset.sum_le_sum fun v _ => matrix_rank_outer_le_one _ _
    _ = C.size := by simp

/-- For a homogeneous degree-`d` polynomial `f`, the Hankel matrix `hankelMat d f` is
block-diagonal across column degrees `k = 1, ..., d`, so its rank equals the sum of the ranks of
`hankelBlock d (k + 1) f` for `k : Fin d`. -/
theorem hankelMat_rank_eq_sum_blocks {F : Type*} [Field F] {X : Type} [Fintype X]
    {d : Nat} {f : LabelTree X → F} (hf : IsHomogTreePoly d f) :
    (hankelMat d f).rank = ∑ k : Fin d, (hankelBlock d (k.val + 1) f).rank := by
  let bR : LabelCtxtLe X d → Fin (d + 1) := fun c => ⟨d + 1 - c.1.deg, by
    have := c.1.one_le_deg; omega⟩
  let bC : LabelTreeLe X d → Fin (d + 1) := fun t => ⟨t.1.deg, Nat.lt_succ_of_le t.2⟩
  have hdiag : ∀ (c : LabelCtxtLe X d) (t : LabelTreeLe X d),
      bR c ≠ bC t → hankelMat d f c t = 0 := by
    intro c t hne
    apply hf
    intro hdeg
    have hp := c.1.plug_deg t.1
    have hc1 := c.1.one_le_deg
    have hcle := c.2
    apply hne
    apply Fin.ext
    dsimp only [bR, bC]
    omega
  rw [matrix_rank_block_diag (hankelMat d f) bR bC hdiag]
  rw [Fin.sum_univ_succ]
  have h0 :
      ((hankelMat d f).submatrix (fun c : { a : LabelCtxtLe X d // bR a = 0 } => c.1)
        (fun t : { b : LabelTreeLe X d // bC b = 0 } => t.1)).rank = 0 := by
    have hempty : IsEmpty { b : LabelTreeLe X d // bC b = 0 } :=
      ⟨fun t => by
        have ht1 := t.1.1.one_le_deg
        have h0' : t.1.1.deg = 0 := congrArg Fin.val t.2
        omega⟩
    have hle := Matrix.rank_le_card_width
      ((hankelMat d f).submatrix (fun c : { a : LabelCtxtLe X d // bR a = 0 } => c.1)
        (fun t : { b : LabelTreeLe X d // bC b = 0 } => t.1))
    rw [Fintype.card_eq_zero] at hle
    exact Nat.eq_zero_of_le_zero hle
  rw [h0, zero_add]
  congr 1; funext k
  let eR : LabelCtxtDeg X (d + 1 - (k.val + 1)) ≃
      { a : LabelCtxtLe X d // bR a = k.succ } :=
    { toFun := fun c => ⟨⟨c.1, by rw [c.2]; omega⟩, Fin.ext (by
        dsimp only [bR]; rw [c.2, Fin.val_succ]; have := k.isLt; omega)⟩
      invFun := fun c => ⟨c.1.1, by
        have hval : d + 1 - c.1.1.deg = k.val + 1 := congrArg Fin.val c.2
        have hc1 := c.1.1.one_le_deg
        have hcle := c.1.2
        omega⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let eC : LabelTreeDeg X (k.val + 1) ≃
      { b : LabelTreeLe X d // bC b = k.succ } :=
    { toFun := fun t => ⟨⟨t.1, by rw [t.2]; exact k.isLt⟩, Fin.ext (by
        dsimp only [bC]; rw [t.2, Fin.val_succ])⟩
      invFun := fun t => ⟨t.1.1, congrArg Fin.val t.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hsub : hankelBlock d (k.val + 1) f =
      ((hankelMat d f).submatrix (fun c : { a : LabelCtxtLe X d // bR a = k.succ } => c.1)
        (fun t : { b : LabelTreeLe X d // bC b = k.succ } => t.1)).submatrix eR eC := by
    ext c t; rfl
  rw [hsub]
  exact (matrix_rank_submatrix_equiv _ eR eC).symm

/-- For any finite matrix `M : Matrix α β F`, there exists a family of `M.rank` column indices
`cols : Fin M.rank → β` whose columns form a basis of the column space `LinearMap.range M.mulVecLin`. -/
theorem matrix_exists_col_basis {α β F : Type*} [Fintype α] [Fintype β] [Field F]
    (M : Matrix α β F) :
    ∃ (cols : Fin M.rank → β) (B : Module.Basis (Fin M.rank) F (LinearMap.range M.mulVecLin)),
      ∀ i : Fin M.rank, (B i : α → F) = M.col (cols i) := by
  classical
  have hcol_mem : ∀ j : β, M.col j ∈ LinearMap.range M.mulVecLin := fun j =>
    ⟨Pi.single j 1, funext fun i => by
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.col]
      rw [Finset.sum_eq_single j]
      · simp
      · intro k _ hk; simp [Pi.single_eq_of_ne hk]
      · intro h; exact absurd (Finset.mem_univ _) h⟩
  have hspan : Submodule.span F (Set.range (fun j : β => M.col j)) = LinearMap.range M.mulVecLin := by
    apply le_antisymm
    · rw [Submodule.span_le]; rintro _ ⟨j, rfl⟩; exact hcol_mem j
    · rintro _ ⟨x, rfl⟩
      rw [show M.mulVecLin x = ∑ j : β, x j • M.col j from funext fun i => by
        simp [Matrix.mulVec, dotProduct, Matrix.col, mul_comm]]
      exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  obtain ⟨s, hs_sub, hspan_s, hind_s⟩ := exists_linearIndependent F (Set.range (fun j : β => M.col j))
  let _ : Fintype s := ((Set.finite_range (fun j : β => M.col j)).subset hs_sub).fintype
  let v : s → LinearMap.range M.mulVecLin := fun x =>
    ⟨x.1, by rw [← hspan]; exact Submodule.subset_span (hs_sub x.2)⟩
  let B0 : Module.Basis s F (LinearMap.range M.mulVecLin) :=
    Module.Basis.mk (v := v)
      (by
        rw [linearIndependent_iff'] at hind_s ⊢
        intro t g hg i hi; exact hind_s t g (by simpa [v] using congrArg Subtype.val hg) i hi)
      (by
        intro y _
        have hy : (y : α → F) ∈ Submodule.span F s := by rw [hspan_s, hspan]; exact y.2
        have hlift : ∀ z : α → F, z ∈ Submodule.span F s → ∀ hz : z ∈ LinearMap.range M.mulVecLin,
            (⟨z, hz⟩ : LinearMap.range M.mulVecLin) ∈ Submodule.span F (Set.range v) := fun z hz => by
          refine Submodule.span_induction ?_ (fun _ => Submodule.zero_mem _) ?_ ?_ hz
          · intro w hw _; exact Submodule.subset_span ⟨⟨w, hw⟩, Subtype.ext rfl⟩
          · intro a b ha hb iha ihb _
            rw [hspan_s, hspan] at ha hb
            exact Submodule.add_mem _ (iha ha) (ihb hb)
          · intro c a ha iha _
            rw [hspan_s, hspan] at ha
            exact Submodule.smul_mem _ c (iha ha)
        exact hlift y.1 hy y.2)
  have hcard : Fintype.card s = M.rank := by rw [Matrix.rank, ← Module.finrank_eq_card_basis B0]
  let e : Fin M.rank ≃ s := (Fintype.equivFinOfCardEq hcard).symm
  let B : Module.Basis (Fin M.rank) F (LinearMap.range M.mulVecLin) := B0.reindex e.symm
  have hmem : ∀ i : Fin M.rank, ∃ j : β, M.col j = (e i).1 := fun i => hs_sub (e i).2
  refine ⟨fun i => Classical.choose (hmem i), B, fun i => ?_⟩
  rw [show (B i : α → F) = (e i).1 by simp [B, B0, v]]
  exact (Classical.choose_spec (hmem i)).symm

/-- Strictly block-monotone equivalence `Σ k : Fin d, Fin (r k) ≃ Fin (∑ k : Fin d, r k)` ordering
elements by increasing block index `k`. -/
def blockSigmaEquiv : {d : Nat} → (r : Fin d → Nat) →
    (Σ k : Fin d, Fin (r k)) ≃ Fin (∑ k : Fin d, r k)
  | 0, _ =>
      { toFun := fun p => Fin.elim0 p.1
        invFun := fun i => Fin.elim0 (Fin.cast (by simp) i)
        left_inv := fun p => Fin.elim0 p.1
        right_inv := fun i => Fin.elim0 (Fin.cast (by simp) i) }
  | d + 1, r =>
      let recEquiv := blockSigmaEquiv (fun j : Fin d => r j.succ)
      let eCast : Fin (r 0 + ∑ j : Fin d, r j.succ) ≃ Fin (∑ k : Fin (d + 1), r k) :=
        finCongr (Fin.sum_univ_succ r).symm
      let toF : (Σ k : Fin (d + 1), Fin (r k)) → Fin (r 0 + ∑ j : Fin d, r j.succ) := fun ⟨k, i⟩ =>
        Fin.cases (fun i0 => Fin.castAdd (∑ j : Fin d, r j.succ) i0)
          (fun k' ik => Fin.natAdd (r 0) (recEquiv ⟨k', ik⟩)) k i
      let invF : Fin (r 0 + ∑ j : Fin d, r j.succ) → (Σ k : Fin (d + 1), Fin (r k)) := fun idx =>
        if h : idx.val < r 0 then ⟨0, ⟨idx.val, h⟩⟩
        else let p' := recEquiv.symm ⟨idx.val - r 0, by omega⟩; ⟨p'.1.succ, p'.2⟩
      { toFun := fun p => eCast (toF p)
        invFun := fun idx => invF (eCast.symm idx)
        left_inv := fun ⟨k, i⟩ => by
          dsimp only; rw [Equiv.symm_apply_apply]
          cases k using Fin.cases with
          | zero =>
              have h0 : toF ⟨0, i⟩ = Fin.castAdd (∑ j : Fin d, r j.succ) i := rfl
              rw [h0]; dsimp only [invF]
              have hlt : (Fin.castAdd (∑ j : Fin d, r j.succ) i).val < r 0 := by
                simp only [Fin.val_castAdd]; exact i.isLt
              simp only [hlt, ↓reduceDIte]; rfl
          | succ k' =>
              have hs : toF ⟨k'.succ, i⟩ = Fin.natAdd (r 0) (recEquiv ⟨k', i⟩) := rfl
              rw [hs]; dsimp only [invF]
              have hnot : ¬ ((Fin.natAdd (r 0) (recEquiv ⟨k', i⟩)).val < r 0) := by
                simp only [Fin.val_natAdd]; omega
              simp only [hnot, ↓reduceDIte]
              have hsub : (⟨(Fin.natAdd (r 0) (recEquiv ⟨k', i⟩)).val - r 0, by
                  have := (recEquiv ⟨k', i⟩).isLt; simp only [Fin.val_natAdd]; omega⟩ :
                  Fin (∑ j : Fin d, r j.succ)) = recEquiv ⟨k', i⟩ := Fin.ext (by simp [Fin.val_natAdd])
              rw [hsub, Equiv.symm_apply_apply]
        right_inv := fun idx => by
          apply eCast.symm.injective; dsimp only; rw [Equiv.symm_apply_apply]
          generalize eCast.symm idx = idx'; dsimp only [invF]; split_ifs with h
          · exact Fin.ext rfl
          · have hs : toF ⟨(recEquiv.symm ⟨idx'.val - r 0, by omega⟩).1.succ,
                (recEquiv.symm ⟨idx'.val - r 0, by omega⟩).2⟩ =
                Fin.natAdd (r 0) (recEquiv (recEquiv.symm ⟨idx'.val - r 0, by omega⟩)) := rfl
            rw [hs, Equiv.apply_symm_apply]; exact Fin.ext (by simp only [Fin.val_natAdd]; omega) }

private theorem blockSigmaEquiv_val_lt : ∀ {d : Nat} (r : Fin d → Nat)
    {k₁ k₂ : Fin d} (_hk : k₁.val < k₂.val) (i₁ : Fin (r k₁)) (i₂ : Fin (r k₂)),
    (blockSigmaEquiv r ⟨k₁, i₁⟩).val < (blockSigmaEquiv r ⟨k₂, i₂⟩).val
  | 0, _, k₁, _, _, _, _ => Fin.elim0 k₁
  | d + 1, r, k₁, k₂, hk, i₁, i₂ => by
      cases k₁ using Fin.cases with
      | zero =>
          cases k₂ using Fin.cases with
          | zero => omega
          | succ k₂' =>
              change (Fin.castAdd (∑ j : Fin d, r j.succ) i₁).val <
                (Fin.natAdd (r 0) (blockSigmaEquiv (fun j : Fin d => r j.succ) ⟨k₂', i₂⟩)).val
              simp only [Fin.val_castAdd, Fin.val_natAdd]; omega
      | succ k₁' =>
          cases k₂ using Fin.cases with
          | zero => simp at hk
          | succ k₂' =>
              have hrec := blockSigmaEquiv_val_lt (fun j : Fin d => r j.succ) (by simpa using hk) i₁ i₂
              change (Fin.natAdd (r 0) (blockSigmaEquiv (fun j : Fin d => r j.succ) ⟨k₁', i₁⟩)).val <
                (Fin.natAdd (r 0) (blockSigmaEquiv (fun j : Fin d => r j.succ) ⟨k₂', i₂⟩)).val
              simp only [Fin.val_natAdd]; exact Nat.add_lt_add_left hrec (r 0)

/-- **FLOS '20 Theorem 5 (Non-Commutative Constructive Upper Bound, Appendix A,
`flos20_thm5_noncomm_ub`):**
Over every field `F`, for every homogeneous degree-`d` non-associative polynomial
`f : LabelTree X → F`, there exists an acyclic `NonAssocCircuit F X` of exact size
`(hankelMat d f).rank` computing `f` on every labeled binary tree `t : LabelTree X`. -/
theorem flos20_thm5_noncomm_ub {F : Type*} [Field F] {X : Type} [Fintype X]
    {d : Nat} {f : LabelTree X → F} (hf : IsHomogTreePoly d f) :
    ∃ C : NonAssocCircuit F X, C.size = (hankelMat d f).rank ∧ ∀ t : LabelTree X, C.evalOut t = f t := by
  classical
  let r : Fin d → Nat := fun k => (hankelBlock d (k.val + 1) f).rank
  let blk (k : Fin d) := hankelBlock d (k.val + 1) f
  have hbas : ∀ k : Fin d, ∃ (T : Fin (r k) → LabelTreeDeg X (k.val + 1))
      (B : Module.Basis (Fin (r k)) F (LinearMap.range (blk k).mulVecLin)),
      ∀ i : Fin (r k), (B i : LabelCtxtDeg X (d + 1 - (k.val + 1)) → F) = (blk k).col (T i) :=
    fun k => matrix_exists_col_basis (blk k)
  let T : (k : Fin d) → Fin (r k) → LabelTreeDeg X (k.val + 1) := fun k => Classical.choose (hbas k)
  let B : (k : Fin d) → Module.Basis (Fin (r k)) F (LinearMap.range (blk k).mulVecLin) :=
    fun k => Classical.choose (Classical.choose_spec (hbas k))
  have hBT : ∀ (k : Fin d) (i : Fin (r k)),
      ((B k i : LabelCtxtDeg X (d + 1 - (k.val + 1)) → F)) = (blk k).col (T k i) :=
    fun k => Classical.choose_spec (Classical.choose_spec (hbas k))
  have hcol_mem : ∀ (k : Fin d) (t : LabelTreeDeg X (k.val + 1)),
      (blk k).col t ∈ LinearMap.range (blk k).mulVecLin := fun k t =>
    ⟨Pi.single t 1, funext fun c => by
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.col]
      rw [Finset.sum_eq_single t]
      · simp
      · intro u _ hu; simp [Pi.single_eq_of_ne hu]
      · intro h; exact absurd (Finset.mem_univ _) h⟩
  let α (k : Fin d) (t : LabelTreeDeg X (k.val + 1)) (i : Fin (r k)) : F :=
    (B k).repr ⟨(blk k).col t, hcol_mem k t⟩ i
  have hα_repr : ∀ (k : Fin d) (t : LabelTreeDeg X (k.val + 1))
      (c : LabelCtxtDeg X (d + 1 - (k.val + 1))),
      ∑ i : Fin (r k), α k t i * f (c.1.plug (T k i).1) = f (c.1.plug t.1) := by
    intro k t c
    have hval := congrFun (congrArg Subtype.val ((B k).sum_repr ⟨(blk k).col t, hcol_mem k t⟩)) c
    rw [AddSubmonoidClass.coe_finsetSum] at hval
    simp only [Finset.sum_apply, SetLike.val_smul, Pi.smul_apply, smul_eq_mul, hBT] at hval
    exact hval
  have hα_uniq : ∀ (k : Fin d) (t : LabelTreeDeg X (k.val + 1)) (g : Fin (r k) → F),
      (∀ c : LabelCtxtDeg X (d + 1 - (k.val + 1)),
        ∑ i : Fin (r k), g i * f (c.1.plug (T k i).1) = f (c.1.plug t.1)) →
      ∀ i : Fin (r k), g i = α k t i := by
    intro k t g hg i
    have hlin : ∑ j : Fin (r k), g j • B k j = ⟨(blk k).col t, hcol_mem k t⟩ :=
      Subtype.ext (funext fun c => by
        rw [AddSubmonoidClass.coe_finsetSum]
        simp only [Finset.sum_apply, SetLike.val_smul, Pi.smul_apply, smul_eq_mul, hBT]
        exact hg c)
    have hri := congrFun (congrArg DFunLike.coe (congrArg (B k).repr hlin)) i
    simpa only [map_sum, map_smul, Finsupp.coe_finsetSum, Finsupp.coe_smul, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, Module.Basis.repr_self, Finsupp.single_apply, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] using hri
  let e := blockSigmaEquiv r
  let C : NonAssocCircuit F X :=
    { size := ∑ k : Fin d, r k
      inWeight := fun v x => let p := e.symm v
        if h0 : p.1.val = 0 then α p.1 ⟨.leaf x, by simp [LabelTree.deg, h0]⟩ p.2 else 0
      mulWeight := fun v u w => let pv := e.symm v; let pu := e.symm u; let pw := e.symm w
        if hdeg : (pu.1.val + 1) + (pw.1.val + 1) = pv.1.val + 1 then
          α pv.1 ⟨.node (T pu.1 pu.2).1 (T pw.1 pw.2).1, by
            simp [LabelTree.deg, (T pu.1 pu.2).2, (T pw.1 pw.2).2, hdeg]⟩ pv.2
        else 0
      outWeight := fun v => let p := e.symm v
        if p.1.val + 1 = d then f (T p.1 p.2).1 else 0
      acyclic := fun v u w hne => by
        dsimp only at hne; split_ifs at hne with hdeg
        · simpa [e] using And.intro
            (blockSigmaEquiv_val_lt r (by omega : (e.symm u).1.val < (e.symm v).1.val) (e.symm u).2 (e.symm v).2)
            (blockSigmaEquiv_val_lt r (by omega : (e.symm w).1.val < (e.symm v).1.val) (e.symm w).2 (e.symm v).2)
        · exact absurd rfl hne }
  have hC_in : ∀ (k : Fin d) (i : Fin (r k)) (x : X), C.inWeight (e ⟨k, i⟩) x =
      if h0 : k.val = 0 then α k ⟨.leaf x, by simp [LabelTree.deg, h0]⟩ i else 0 := fun k i x => by
    dsimp only [C]; rw [Equiv.symm_apply_apply]
  have hC_mul : ∀ (kv : Fin d) (iv : Fin (r kv)) (ku : Fin d) (iu : Fin (r ku))
      (kw : Fin d) (iw : Fin (r kw)),
      C.mulWeight (e ⟨kv, iv⟩) (e ⟨ku, iu⟩) (e ⟨kw, iw⟩) =
        if hdeg : (ku.val + 1) + (kw.val + 1) = kv.val + 1 then
          α kv ⟨.node (T ku iu).1 (T kw iw).1, by
            simp [LabelTree.deg, (T ku iu).2, (T kw iw).2, hdeg]⟩ iv else 0 :=
    fun kv iv ku iu kw iw => by
      dsimp only [C]; rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  have hC_out : ∀ (k : Fin d) (i : Fin (r k)),
      C.outWeight (e ⟨k, i⟩) = if k.val + 1 = d then f (T k i).1 else 0 := fun k i => by
    dsimp only [C]; rw [Equiv.symm_apply_apply]
  have hinv : ∀ (t' : LabelTree X) (k : Fin d) (i : Fin (r k)),
      C.evalGate (e ⟨k, i⟩) t' = if ht : t'.deg = k.val + 1 then α k ⟨t', ht⟩ i else 0 := by
    intro t'; induction t' with
    | leaf x =>
        intro k i; change C.inWeight (e ⟨k, i⟩) x = _; rw [hC_in]
        by_cases h0 : k.val = 0
        · simp only [h0, show (LabelTree.leaf x).deg = k.val + 1 by simp [LabelTree.deg, h0], ↓reduceDIte]
        · simp only [h0, show (LabelTree.leaf x).deg ≠ k.val + 1 by simp [LabelTree.deg]; omega, ↓reduceDIte]
    | node t₁ t₂ ih₁ ih₂ =>
        intro k i; by_cases ht : (LabelTree.node t₁ t₂).deg = k.val + 1
        · simp only [ht, ↓reduceDIte]
          have ht1_pos := t₁.one_le_deg; have ht2_pos := t₂.one_le_deg
          have hsum_deg : t₁.deg + t₂.deg = k.val + 1 := ht
          let k₁ : Fin d := ⟨t₁.deg - 1, by have := k.isLt; omega⟩
          let k₂ : Fin d := ⟨t₂.deg - 1, by have := k.isLt; omega⟩
          have ht1_eq : t₁.deg = k₁.val + 1 := by dsimp only [k₁]; omega
          have ht2_eq : t₂.deg = k₂.val + 1 := by dsimp only [k₂]; omega
          have hkk : (k₁.val + 1) + (k₂.val + 1) = k.val + 1 := by omega
          have heval_formula : ∀ j : Fin (r k), C.evalGate (e ⟨k, j⟩) (.node t₁ t₂) =
              ∑ i₁ : Fin (r k₁), ∑ i₂ : Fin (r k₂),
                α k ⟨.node (T k₁ i₁).1 (T k₂ i₂).1, by
                  simp [LabelTree.deg, (T k₁ i₁).2, (T k₂ i₂).2, hkk]⟩ j *
                α k₁ ⟨t₁, ht1_eq⟩ i₁ * α k₂ ⟨t₂, ht2_eq⟩ i₂ := by
            intro j; simp only [NonAssocCircuit.evalGate]
            rw [Fintype.sum_equiv e.symm _ (fun pu => ∑ w : Fin C.size,
              C.mulWeight (e ⟨k, j⟩) (e pu) w * C.evalGate (e pu) t₁ * C.evalGate w t₂)
              (fun u => by simp), Fintype.sum_sigma, Finset.sum_eq_single k₁]
            · congr 1; funext i₁
              rw [Fintype.sum_equiv e.symm _ (fun pw => C.mulWeight (e ⟨k, j⟩) (e ⟨k₁, i₁⟩) (e pw) *
                C.evalGate (e ⟨k₁, i₁⟩) t₁ * C.evalGate (e pw) t₂) (fun w => by simp),
                Fintype.sum_sigma, Finset.sum_eq_single k₂]
              · congr 1; funext i₂; rw [ih₁ k₁ i₁, ih₂ k₂ i₂, hC_mul]
                simp only [ht1_eq, ht2_eq, hkk, ↓reduceDIte]
              · intro k₂' _ hk₂'; exact Finset.sum_eq_zero fun i₂ _ => by
                  rw [ih₂ k₂' i₂]; simp [show t₂.deg ≠ k₂'.val + 1 from fun h => hk₂' (Fin.ext (by omega))]
              · intro h; exact absurd (Finset.mem_univ _) h
            · intro k₁' _ hk₁'; exact Finset.sum_eq_zero fun i₁ _ => Finset.sum_eq_zero fun w _ => by
                rw [ih₁ k₁' i₁]; simp [show t₁.deg ≠ k₁'.val + 1 from fun h => hk₁' (Fin.ext (by omega))]
            · intro h; exact absurd (Finset.mem_univ _) h
          apply hα_uniq k ⟨.node t₁ t₂, ht⟩ (fun j => C.evalGate (e ⟨k, j⟩) (.node t₁ t₂))
          intro c; simp_rw [heval_formula]
          trans ∑ i₁ : Fin (r k₁), ∑ i₂ : Fin (r k₂),
              α k₁ ⟨t₁, ht1_eq⟩ i₁ * α k₂ ⟨t₂, ht2_eq⟩ i₂ * f (c.1.plug (.node (T k₁ i₁).1 (T k₂ i₂).1))
          · simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]; congr 1; funext i₁
            rw [Finset.sum_comm]; congr 1; funext i₂
            have hmul : (∑ j : Fin (r k), α k ⟨.node (T k₁ i₁).1 (T k₂ i₂).1, by
                  simp [LabelTree.deg, (T k₁ i₁).2, (T k₂ i₂).2, hkk]⟩ j *
                α k₁ ⟨t₁, ht1_eq⟩ i₁ * α k₂ ⟨t₂, ht2_eq⟩ i₂ * f (c.1.plug (T k j).1)) =
                α k₁ ⟨t₁, ht1_eq⟩ i₁ * α k₂ ⟨t₂, ht2_eq⟩ i₂ *
                ∑ j : Fin (r k), α k ⟨.node (T k₁ i₁).1 (T k₂ i₂).1, by
                  simp [LabelTree.deg, (T k₁ i₁).2, (T k₂ i₂).2, hkk]⟩ j * f (c.1.plug (T k j).1) := by
              rw [Finset.mul_sum]; congr 1; funext j; ring
            rw [hmul, hα_repr k _ c]
          · rw [Finset.sum_comm]
            trans ∑ i₂ : Fin (r k₂), α k₂ ⟨t₂, ht2_eq⟩ i₂ * f (c.1.plug (.node t₁ (T k₂ i₂).1))
            · congr 1; funext i₂
              let c₁ : LabelCtxtDeg X (d + 1 - (k₁.val + 1)) :=
                ⟨c.1.comp (.left .hole (T k₂ i₂).1), by
                  have hcd := c.1.comp_deg (.left .hole (T k₂ i₂).1); have hc2 := c.2
                  have hT2 := (T k₂ i₂).2; simp only [LabelCtxt.deg] at hcd; have := k.isLt; omega⟩
              have h1 := hα_repr k₁ ⟨t₁, ht1_eq⟩ c₁
              have hplug1 : ∀ u : LabelTree X, c₁.1.plug u = c.1.plug (.node u (T k₂ i₂).1) :=
                fun u => c.1.comp_plug (.left .hole (T k₂ i₂).1) u
              simp_rw [hplug1] at h1
              calc ∑ i₁ : Fin (r k₁), α k₁ ⟨t₁, ht1_eq⟩ i₁ * α k₂ ⟨t₂, ht2_eq⟩ i₂ *
                      f (c.1.plug (.node (T k₁ i₁).1 (T k₂ i₂).1))
                  = α k₂ ⟨t₂, ht2_eq⟩ i₂ * ∑ i₁ : Fin (r k₁),
                      α k₁ ⟨t₁, ht1_eq⟩ i₁ * f (c.1.plug (.node (T k₁ i₁).1 (T k₂ i₂).1)) := by
                    rw [Finset.mul_sum]; congr 1; funext i₁; ring
                _ = α k₂ ⟨t₂, ht2_eq⟩ i₂ * f (c.1.plug (.node t₁ (T k₂ i₂).1)) := by rw [h1]
            · let c₂ : LabelCtxtDeg X (d + 1 - (k₂.val + 1)) :=
                ⟨c.1.comp (.right t₁ .hole), by
                  have hcd := c.1.comp_deg (.right t₁ .hole); have hc2 := c.2
                  simp only [LabelCtxt.deg] at hcd; have := k.isLt; omega⟩
              have hplug2 : ∀ u : LabelTree X, c₂.1.plug u = c.1.plug (.node t₁ u) :=
                fun u => c.1.comp_plug (.right t₁ .hole) u
              simpa [hplug2] using hα_repr k₂ ⟨t₂, ht2_eq⟩ c₂
        · simp only [ht, ↓reduceDIte, NonAssocCircuit.evalGate]
          rw [Fintype.sum_equiv e.symm _ (fun pu => ∑ w : Fin C.size,
            C.mulWeight (e ⟨k, i⟩) (e pu) w * C.evalGate (e pu) t₁ * C.evalGate w t₂) (fun u => by simp)]
          refine Finset.sum_eq_zero fun pu _ => ?_
          rw [Fintype.sum_equiv e.symm _ (fun pw => C.mulWeight (e ⟨k, i⟩) (e pu) (e pw) *
            C.evalGate (e pu) t₁ * C.evalGate (e pw) t₂) (fun w => by simp)]
          refine Finset.sum_eq_zero fun pw _ => ?_
          rw [ih₁ pu.1 pu.2, ih₂ pw.1 pw.2, hC_mul]
          by_cases h1 : t₁.deg = pu.1.val + 1
          · by_cases h2 : t₂.deg = pw.1.val + 1
            · have hne : (pu.1.val + 1) + (pw.1.val + 1) ≠ k.val + 1 := fun hsum =>
                ht (by simp [LabelTree.deg, h1, h2, hsum])
              simp only [hne, ↓reduceDIte, zero_mul]
            · simp only [h2, ↓reduceDIte, mul_zero]
          · simp only [h1, ↓reduceDIte, mul_zero, zero_mul]
  refine ⟨C, (hankelMat_rank_eq_sum_blocks hf).symm, fun t' => ?_⟩
  simp only [NonAssocCircuit.evalOut]
  rw [Fintype.sum_equiv e.symm _ (fun p => C.outWeight (e p) * C.evalGate (e p) t') (fun v => by simp),
    Fintype.sum_sigma]
  by_cases hd0 : d = 0
  · subst hd0; simp only [Finset.univ_eq_empty, Finset.sum_empty]
    exact (hf t' (Nat.ne_of_gt t'.one_le_deg)).symm
  · have hd_pos : 0 < d := Nat.pos_of_ne_zero hd0
    let kd : Fin d := ⟨d - 1, Nat.sub_lt hd_pos Nat.zero_lt_one⟩
    have hkd : kd.val + 1 = d := Nat.sub_add_cancel hd_pos
    rw [Finset.sum_eq_single kd]
    · by_cases ht : t'.deg = d
      · have ht' : t'.deg = kd.val + 1 := ht.trans hkd.symm
        let cHole : LabelCtxtDeg X (d + 1 - (kd.val + 1)) := ⟨.hole, by simp [LabelCtxt.deg, hkd]⟩
        calc ∑ i : Fin (r kd), C.outWeight (e ⟨kd, i⟩) * C.evalGate (e ⟨kd, i⟩) t'
            = ∑ i : Fin (r kd), α kd ⟨t', ht'⟩ i * f (T kd i).1 := by
              congr 1; funext i; rw [hC_out, hinv t' kd i]
              simp only [hkd, ht', ↓reduceIte, ↓reduceDIte]; rw [mul_comm]
          _ = f t' := by simpa [cHole, LabelCtxt.plug] using hα_repr kd ⟨t', ht'⟩ cHole
      · rw [hf t' ht]; exact Finset.sum_eq_zero fun i _ => by
          rw [hinv t' kd i]; simp only [show t'.deg ≠ kd.val + 1 from hkd.symm ▸ ht, ↓reduceDIte, mul_zero]
    · intro k _ hk; exact Finset.sum_eq_zero fun i _ => by
        rw [hC_out]; simp only [show k.val + 1 ≠ d from fun h => hk (Fin.ext (by omega)), ↓reduceIte, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h

/-- Minimum size of an acyclic `NonAssocCircuit F X` computing `f : LabelTree X → F`. -/
noncomputable def minNonAssocCircuitSize (F : Type*) [Field F] {X : Type}
    (f : LabelTree X → F) : Nat :=
  sInf { s : Nat | ∃ C : NonAssocCircuit F X, C.size = s ∧ ∀ t : LabelTree X, C.evalOut t = f t }

/-- **FLOS '20 Theorem 5 (Exact Non-Commutative Characterization, `flos20_thm5_noncomm_exact`):**
Over every field `F`, for every homogeneous degree-`d` non-associative polynomial
`f : LabelTree X → F`, `minNonAssocCircuitSize F f = (hankelMat d f).rank`. -/
theorem flos20_thm5_noncomm_exact (F : Type*) [Field F] {X : Type} [Fintype X]
    {d : Nat} {f : LabelTree X → F} (hf : IsHomogTreePoly d f) :
    minNonAssocCircuitSize F f = (hankelMat d f).rank := by
  unfold minNonAssocCircuitSize
  obtain ⟨C₀, hC₀size, hC₀eval⟩ := flos20_thm5_noncomm_ub hf
  have hmem : (hankelMat d f).rank ∈
      { s : Nat | ∃ C : NonAssocCircuit F X, C.size = s ∧ ∀ t, C.evalOut t = f t } :=
    ⟨C₀, hC₀size, hC₀eval⟩
  apply le_antisymm
  · exact Nat.sInf_le hmem
  · refine le_csInf ⟨_, hmem⟩ ?_
    rintro s ⟨C, rfl, hC⟩
    have hfun : C.evalOut = f := funext hC
    rw [← hfun]
    exact flos20_thm5_noncomm_lb d C

/-! ## Section 4: Commutative Setting — Field-Universal Counterexample & Set-Multilinear Repair -/

/-- Commutative (unordered-tree) equivalence relation on labeled binary trees: two trees are
equivalent iff one can be obtained from the other by swapping left and right children at internal
nodes. -/
inductive CommTreeRel {X : Type} : LabelTree X → LabelTree X → Prop where
  | leaf (x : X) : CommTreeRel (.leaf x) (.leaf x)
  | node {l₁ r₁ l₂ r₂ : LabelTree X} :
      CommTreeRel l₁ l₂ → CommTreeRel r₁ r₂ → CommTreeRel (.node l₁ r₁) (.node l₂ r₂)
  | swap {l₁ r₁ l₂ r₂ : LabelTree X} :
      CommTreeRel l₁ r₂ → CommTreeRel r₁ l₂ → CommTreeRel (.node l₁ r₁) (.node l₂ r₂)

/-- `CommTreeRel` is reflexive. -/
theorem CommTreeRel.refl {X : Type} : ∀ t : LabelTree X, CommTreeRel t t
  | .leaf x => .leaf x
  | .node l r => .node (refl l) (refl r)

/-- `CommTreeRel` is symmetric. -/
theorem CommTreeRel.symm {X : Type} {t₁ t₂ : LabelTree X} (h : CommTreeRel t₁ t₂) :
    CommTreeRel t₂ t₁ := by
  induction h with
  | leaf x => exact .leaf x
  | node _ _ ihl ihr => exact .node ihl ihr
  | swap _ _ ih1 ih2 => exact .swap ih2 ih1

/-- `CommTreeRel` is transitive. -/
theorem CommTreeRel.trans {X : Type} {t₁ t₂ t₃ : LabelTree X}
    (h₁ : CommTreeRel t₁ t₂) (h₂ : CommTreeRel t₂ t₃) : CommTreeRel t₁ t₃ := by
  induction h₁ generalizing t₃ with
  | leaf x => exact h₂
  | node _ _ ihl ihr =>
      cases h₂ with
      | node h2l h2r => exact .node (ihl h2l) (ihr h2r)
      | swap h2l h2r => exact .swap (ihl h2l) (ihr h2r)
  | swap _ _ ih1 ih2 =>
      cases h₂ with
      | node h2l h2r => exact .swap (ih1 h2r) (ih2 h2l)
      | swap h2l h2r => exact .node (ih1 h2r) (ih2 h2l)

/-- `CommTreeRel` preserves tree degree. -/
theorem CommTreeRel.deg_eq {X : Type} {t₁ t₂ : LabelTree X} (h : CommTreeRel t₁ t₂) :
    t₁.deg = t₂.deg := by
  induction h with
  | leaf _ => rfl
  | node _ _ ihl ihr => simp [LabelTree.deg, ihl, ihr]
  | swap _ _ ih1 ih2 => simp [LabelTree.deg, ih1, ih2, Nat.add_comm]

/-- Boolean decision procedure for `CommTreeRel`. -/
def commTreeRelBool {X : Type} [DecidableEq X] : LabelTree X → LabelTree X → Bool
  | .leaf x, .leaf y => decide (x = y)
  | .node l₁ r₁, .node l₂ r₂ =>
      (commTreeRelBool l₁ l₂ && commTreeRelBool r₁ r₂) ||
      (commTreeRelBool l₁ r₂ && commTreeRelBool r₁ l₂)
  | _, _ => false

/-- Correctness of `commTreeRelBool`. -/
theorem commTreeRelBool_iff {X : Type} [DecidableEq X] :
    ∀ t₁ t₂ : LabelTree X, commTreeRelBool t₁ t₂ = true ↔ CommTreeRel t₁ t₂
  | .leaf x, .leaf y => by
      simp only [commTreeRelBool, decide_eq_true_eq]
      exact ⟨fun h => h ▸ .leaf x, fun h => by cases h; rfl⟩
  | .leaf _, .node _ _ => ⟨fun h => by simp [commTreeRelBool] at h, fun h => by cases h⟩
  | .node _ _, .leaf _ => ⟨fun h => by simp [commTreeRelBool] at h, fun h => by cases h⟩
  | .node l₁ r₁, .node l₂ r₂ => by
      simp only [commTreeRelBool, Bool.or_eq_true, Bool.and_eq_true,
        commTreeRelBool_iff l₁ l₂, commTreeRelBool_iff r₁ r₂,
        commTreeRelBool_iff l₁ r₂, commTreeRelBool_iff r₁ l₂]
      constructor
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact .node h1 h2
        · exact .swap h1 h2
      · intro h; cases h with
        | node h1 h2 => exact Or.inl ⟨h1, h2⟩
        | swap h1 h2 => exact Or.inr ⟨h1, h2⟩

/-- Decidability of `CommTreeRel`. -/
instance decidableCommTreeRel {X : Type} [DecidableEq X] :
    DecidableRel (CommTreeRel (X := X)) :=
  fun t₁ t₂ => decidable_of_iff (commTreeRelBool t₁ t₂ = true) (commTreeRelBool_iff t₁ t₂)

/-- Setoid on `LabelTree X` induced by unordered-tree equivalence `CommTreeRel`. -/
def commTreeSetoid (X : Type) : Setoid (LabelTree X) where
  r := CommTreeRel
  iseqv := ⟨CommTreeRel.refl, CommTreeRel.symm, CommTreeRel.trans⟩

/-- Unordered labeled binary tree (commutative non-associative monomial). -/
abbrev CommTree (X : Type) : Type := Quotient (commTreeSetoid X)

/-- Decidable equality on `CommTree X`. -/
instance decidableEqCommTree {X : Type} [DecidableEq X] : DecidableEq (CommTree X) :=
  fun a b => Quotient.recOnSubsingleton₂ a b fun t₁ t₂ =>
    decidable_of_iff (CommTreeRel t₁ t₂) (by rw [Quotient.eq]; rfl)

/-- Degree (number of leaves) of a commutative tree `CommTree X`. -/
def CommTree.deg {X : Type} : CommTree X → Nat :=
  Quotient.lift LabelTree.deg fun _ _ h => h.deg_eq

/-- Subtype of commutative trees of degree at most `d`. -/
abbrev CommTreeLe (X : Type) (d : Nat) : Type := { u : CommTree X // u.deg ≤ d }

-- `Fintype` instance for `CommTreeLe X d`.
noncomputable instance fintypeCommTreeLe (X : Type) [Fintype X] [DecidableEq X] (d : Nat) :
    Fintype (CommTreeLe X d) := by
  classical
  refine Fintype.ofFinset
    (Finset.univ.image fun t : LabelTreeLe X d => (Quotient.mk (commTreeSetoid X) t.1 : CommTree X))
    fun u => by
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨fun ⟨t, ht⟩ => ht ▸ t.2, fun hu => Quotient.inductionOn u (fun t ht => ⟨⟨t, ht⟩, rfl⟩) hu⟩

/-- Commutative equivalence relation on one-hole contexts `LabelCtxt X`. -/
inductive CommCtxtRel {X : Type} : LabelCtxt X → LabelCtxt X → Prop where
  | hole : CommCtxtRel .hole .hole
  | ll {c₁ c₂ : LabelCtxt X} {r₁ r₂ : LabelTree X} :
      CommCtxtRel c₁ c₂ → CommTreeRel r₁ r₂ → CommCtxtRel (.left c₁ r₁) (.left c₂ r₂)
  | lr {c₁ c₂ : LabelCtxt X} {r₁ l₂ : LabelTree X} :
      CommCtxtRel c₁ c₂ → CommTreeRel r₁ l₂ → CommCtxtRel (.left c₁ r₁) (.right l₂ c₂)
  | rl {l₁ r₂ : LabelTree X} {c₁ c₂ : LabelCtxt X} :
      CommTreeRel l₁ r₂ → CommCtxtRel c₁ c₂ → CommCtxtRel (.right l₁ c₁) (.left c₂ r₂)
  | rr {l₁ l₂ : LabelTree X} {c₁ c₂ : LabelCtxt X} :
      CommTreeRel l₁ l₂ → CommCtxtRel c₁ c₂ → CommCtxtRel (.right l₁ c₁) (.right l₂ c₂)

/-- `CommCtxtRel` is reflexive. -/
theorem CommCtxtRel.refl {X : Type} : ∀ c : LabelCtxt X, CommCtxtRel c c
  | .hole => .hole
  | .left c r => .ll (refl c) (CommTreeRel.refl r)
  | .right l c => .rr (CommTreeRel.refl l) (refl c)

/-- `CommCtxtRel` is symmetric. -/
theorem CommCtxtRel.symm {X : Type} {c₁ c₂ : LabelCtxt X} (h : CommCtxtRel c₁ c₂) :
    CommCtxtRel c₂ c₁ := by
  induction h with
  | hole => exact .hole
  | ll _ hr ih => exact .ll ih hr.symm
  | lr _ hr ih => exact .rl hr.symm ih
  | rl hl _ ih => exact .lr ih hl.symm
  | rr hl _ ih => exact .rr hl.symm ih

/-- `CommCtxtRel` is transitive. -/
theorem CommCtxtRel.trans {X : Type} {c₁ c₂ c₃ : LabelCtxt X}
    (h₁ : CommCtxtRel c₁ c₂) (h₂ : CommCtxtRel c₂ c₃) : CommCtxtRel c₁ c₃ := by
  induction h₁ generalizing c₃ with
  | hole => exact h₂
  | ll _ hr ih =>
      cases h₂ with
      | ll h2c h2r => exact .ll (ih h2c) (hr.trans h2r)
      | lr h2c h2l => exact .lr (ih h2c) (hr.trans h2l)
  | lr _ hr ih =>
      cases h₂ with
      | rl h2l h2c => exact .ll (ih h2c) (hr.trans h2l)
      | rr h2l h2c => exact .lr (ih h2c) (hr.trans h2l)
  | rl hl _ ih =>
      cases h₂ with
      | ll h2c h2r => exact .rl (hl.trans h2r) (ih h2c)
      | lr h2c h2l => exact .rr (hl.trans h2l) (ih h2c)
  | rr hl _ ih =>
      cases h₂ with
      | rl h2l h2c => exact .rl (hl.trans h2l) (ih h2c)
      | rr h2l h2c => exact .rr (hl.trans h2l) (ih h2c)

/-- `CommCtxtRel` preserves context degree. -/
theorem CommCtxtRel.deg_eq {X : Type} {c₁ c₂ : LabelCtxt X} (h : CommCtxtRel c₁ c₂) :
    c₁.deg = c₂.deg := by
  induction h with
  | hole => rfl
  | ll _ hr ih => simp [LabelCtxt.deg, ih, hr.deg_eq]
  | lr _ hr ih => simp [LabelCtxt.deg, ih, hr.deg_eq, Nat.add_comm]
  | rl hl _ ih => simp [LabelCtxt.deg, ih, hl.deg_eq, Nat.add_comm]
  | rr hl _ ih => simp [LabelCtxt.deg, ih, hl.deg_eq]

/-- Plugging respects commutative equivalence. -/
theorem CommCtxtRel.plug {X : Type} {c₁ c₂ : LabelCtxt X} {t₁ t₂ : LabelTree X}
    (hc : CommCtxtRel c₁ c₂) (ht : CommTreeRel t₁ t₂) :
    CommTreeRel (c₁.plug t₁) (c₂.plug t₂) := by
  induction hc with
  | hole => exact ht
  | ll _ hr ih => exact .node ih hr
  | lr _ hr ih => exact .swap ih hr
  | rl hl _ ih => exact .swap hl ih
  | rr hl _ ih => exact .node hl ih

/-- Setoid on `LabelCtxt X` induced by `CommCtxtRel`. -/
def commCtxtSetoid (X : Type) : Setoid (LabelCtxt X) where
  r := CommCtxtRel
  iseqv := ⟨CommCtxtRel.refl, CommCtxtRel.symm, CommCtxtRel.trans⟩

/-- Unordered one-hole binary tree context. -/
abbrev CommCtxt (X : Type) : Type := Quotient (commCtxtSetoid X)

/-- Degree (including the hole) of a `CommCtxt X`. -/
def CommCtxt.deg {X : Type} : CommCtxt X → Nat :=
  Quotient.lift LabelCtxt.deg fun _ _ h => h.deg_eq

/-- Plug a `CommTree X` into a `CommCtxt X`. -/
def CommCtxt.plug {X : Type} : CommCtxt X → CommTree X → CommTree X :=
  Quotient.lift₂ (fun c t => Quotient.mk (commTreeSetoid X) (c.plug t))
    fun _ _ _ _ hc ht => Quotient.sound (hc.plug ht)

/-- Subtype of commutative contexts of degree at most `d`. -/
abbrev CommCtxtLe (X : Type) (d : Nat) : Type := { γ : CommCtxt X // γ.deg ≤ d }

-- `Fintype` instance for `CommCtxtLe X d`.
noncomputable instance fintypeCommCtxtLe (X : Type) [Fintype X] (d : Nat) :
    Fintype (CommCtxtLe X d) := by
  classical
  refine Fintype.ofFinset
    (Finset.univ.image fun c : LabelCtxtLe X d => (Quotient.mk (commCtxtSetoid X) c.1 : CommCtxt X))
    fun γ => by
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨fun ⟨c, hc⟩ => hc ▸ c.2, fun hγ => Quotient.inductionOn γ (fun c hc => ⟨⟨c, hc⟩, rfl⟩) hγ⟩

/-- Finite fiber of ordered trees in `LabelTreeDeg X u.deg` representing `u : CommTree X`. -/
noncomputable def commTreeFiber {X : Type} [Fintype X] (u : CommTree X) :
    Finset (LabelTreeDeg X u.deg) := by
  classical
  exact Finset.univ.filter fun t => Quotient.mk (commTreeSetoid X) t.1 = u

/-- Finite fiber of ordered contexts in `LabelCtxtDeg X γ.deg` representing `γ : CommCtxt X`. -/
noncomputable def commCtxtFiber {X : Type} [Fintype X] (γ : CommCtxt X) :
    Finset (LabelCtxtDeg X γ.deg) := by
  classical
  exact Finset.univ.filter fun c => Quotient.mk (commCtxtSetoid X) c.1 = γ

/-- Project a non-commutative non-associative polynomial `f : LabelTree X → F` to the commutative
non-associative polynomial summing over ordered-tree fibers. -/
noncomputable def commProject {F : Type*} [CommSemiring F] {X : Type} [Fintype X]
    (f : LabelTree X → F) (u : CommTree X) : F :=
  ∑ t ∈ commTreeFiber u, f t.1

/-- Commutative non-associative polynomial computed by a circuit `C`. -/
noncomputable def NonAssocCircuit.evalCommOut {F : Type*} [CommSemiring F] {X : Type} [Fintype X]
    (C : NonAssocCircuit F X) : CommTree X → F :=
  commProject C.evalOut

/-- Degree-`d` commutative Hankel matrix `H_f(γ, u) = f(γ[u])`. -/
def commHankelMat {F : Type*} [Semiring F] {X : Type} (d : Nat) (f : CommTree X → F) :
    Matrix (CommCtxtLe X d) (CommTreeLe X d) F :=
  Matrix.of fun γ u => f (γ.1.plug u.1)

/-! ### Field-Universal Counterexample to Published Commutative Theorem 5 (`(x + y + z + w)^2`) -/

/-- Two-addition-gate circuit computing `(x₀ + x₁ + x₂ + x₃)^2` over `Fin 4`: gate `0` computes
`x₀ + x₁ + x₂ + x₃`, and gate `1` computes `v₀ × v₀`. -/
def quadFourCircuit (F : Type*) [Semiring F] : NonAssocCircuit F (Fin 4) where
  size := 2
  inWeight v _ := if v.val = 0 then 1 else 0
  mulWeight v u w := if v.val = 1 ∧ u.val = 0 ∧ w.val = 0 then 1 else 0
  outWeight v := if v.val = 1 then 1 else 0
  acyclic v u w h := by
    split_ifs at h with h1
    · omega
    · exact absurd rfl h

private theorem quadFourCircuit_evalOut {F : Type*} [CommSemiring F] (t : LabelTree (Fin 4)) :
    (quadFourCircuit F).evalOut t = match t with | .node (.leaf _) (.leaf _) => 1 | _ => 0 := by
  let g0 : Fin (quadFourCircuit F).size := ⟨0, Nat.zero_lt_two⟩
  let g1 : Fin (quadFourCircuit F).size := ⟨1, Nat.one_lt_two⟩
  have hg0 : ∀ s : LabelTree (Fin 4),
      (quadFourCircuit F).evalGate g0 s = match s with | .leaf _ => 1 | _ => 0 := fun s => by
    cases s with
    | leaf _ => simp [NonAssocCircuit.evalGate, quadFourCircuit, g0]
    | node _ _ =>
        simp only [NonAssocCircuit.evalGate, quadFourCircuit, g0]
        exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp
  have hg1 : ∀ s : LabelTree (Fin 4), (quadFourCircuit F).evalGate g1 s =
      match s with | .node (.leaf _) (.leaf _) => 1 | _ => 0 := fun s => by
    cases s with
    | leaf _ => simp [NonAssocCircuit.evalGate, quadFourCircuit, g1]
    | node l r =>
        simp only [NonAssocCircuit.evalGate]; rw [Finset.sum_eq_single g0]
        · rw [Finset.sum_eq_single g0]
          · change (if (1 : Nat) = 1 ∧ (0 : Nat) = 0 ∧ (0 : Nat) = 0 then (1 : F) else 0) *
                (quadFourCircuit F).evalGate g0 l * (quadFourCircuit F).evalGate g0 r = _
            rw [hg0 l, hg0 r]; cases l <;> cases r <;> simp
          · intro w _ hw
            change (if (1 : Nat) = 1 ∧ (0 : Nat) = 0 ∧ w.val = 0 then (1 : F) else 0) * _ * _ = 0
            simp [show w.val ≠ 0 from fun h => hw (Fin.ext h)]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro u _ hu; exact Finset.sum_eq_zero fun w _ => by
            change (if (1 : Nat) = 1 ∧ u.val = 0 ∧ w.val = 0 then (1 : F) else 0) * _ * _ = 0
            simp [show u.val ≠ 0 from fun h => hu (Fin.ext h)]
        · intro h; exact absurd (Finset.mem_univ _) h
  simp only [NonAssocCircuit.evalOut]
  change ∑ v : Fin 2, (quadFourCircuit F).outWeight v * (quadFourCircuit F).evalGate v t = _
  rw [Fin.sum_univ_two]
  change (quadFourCircuit F).outWeight g0 * (quadFourCircuit F).evalGate g0 t +
      (quadFourCircuit F).outWeight g1 * (quadFourCircuit F).evalGate g1 t = _
  rw [show (quadFourCircuit F).outWeight g0 = 0 by simp [quadFourCircuit, g0],
      show (quadFourCircuit F).outWeight g1 = 1 by simp [quadFourCircuit, g1],
      zero_mul, zero_add, one_mul, hg1 t]

private theorem commTreeFiber_pair_card {X : Type} [Fintype X] [DecidableEq X] (x y : X) :
    commTreeFiber (Quotient.mk (commTreeSetoid X) (.node (.leaf x) (.leaf y))) =
      if x = y then {⟨.node (.leaf x) (.leaf x), rfl⟩}
      else {⟨.node (.leaf x) (.leaf y), rfl⟩, ⟨.node (.leaf y) (.leaf x), rfl⟩} := by
  classical
  ext ⟨t, ht⟩
  simp only [commTreeFiber, Finset.mem_filter, Finset.mem_univ, true_and, Quotient.eq]
  split_ifs with hxy
  · subst hxy; simp only [Finset.mem_singleton]; constructor
    · intro (h : CommTreeRel t (.node (.leaf x) (.leaf x)))
      cases h with
      | node hl hr => cases hl; cases hr; rfl
      | swap hl hr => cases hl; cases hr; rfl
    · intro h; have hval : t = .node (.leaf x) (.leaf x) := congrArg Subtype.val h
      subst hval; exact CommTreeRel.refl _
  · simp only [Finset.mem_insert, Finset.mem_singleton]; constructor
    · intro (h : CommTreeRel t (.node (.leaf x) (.leaf y)))
      cases h with
      | node hl hr => cases hl; cases hr; exact Or.inl rfl
      | swap hl hr => cases hl; cases hr; exact Or.inr rfl
    · rintro (h | h)
      · have hval : t = .node (.leaf x) (.leaf y) := congrArg Subtype.val h
        subst hval; exact CommTreeRel.refl _
      · have hval : t = .node (.leaf y) (.leaf x) := congrArg Subtype.val h
        subst hval; exact .swap (.leaf y) (.leaf x)

private theorem quadFourCircuit_evalCommOut_pair {F : Type*} [CommSemiring F] (i j : Fin 4) :
    (quadFourCircuit F).evalCommOut (Quotient.mk (commTreeSetoid (Fin 4))
      (.node (.leaf i) (.leaf j))) = if i = j then 1 else 2 := by
  unfold NonAssocCircuit.evalCommOut commProject; rw [commTreeFiber_pair_card i j]
  split_ifs with hij
  · simp [quadFourCircuit_evalOut]
  · have hne : (⟨.node (.leaf i) (.leaf j), rfl⟩ : LabelTreeDeg (Fin 4) (CommTree.deg
        (Quotient.mk (commTreeSetoid (Fin 4)) (.node (.leaf i) (.leaf j))))) ≠
        ⟨.node (.leaf j) (.leaf i), rfl⟩ := fun h =>
      hij (LabelTree.leaf.inj (LabelTree.node.inj (congrArg Subtype.val h)).1)
    rw [Finset.sum_pair hne]; simp only [quadFourCircuit_evalOut]; ring

private theorem quadFourCircuit_evalCommOut_of_deg_ne_two {F : Type*} [CommSemiring F]
    (u : CommTree (Fin 4)) (hu : u.deg ≠ 2) : (quadFourCircuit F).evalCommOut u = 0 := by
  unfold NonAssocCircuit.evalCommOut commProject
  refine Finset.sum_eq_zero fun t _ => ?_; rw [quadFourCircuit_evalOut (F := F) t.1]
  cases ht1 : t.1 with
  | leaf _ => rfl
  | node l r =>
      cases l with
      | leaf _ =>
          cases r with
          | leaf _ => exact absurd (t.2.symm.trans (by rw [ht1]; rfl)) hu
          | node _ _ => rfl
      | node _ _ => rfl

/-- **Field-Universal Counterexample to Published Commutative Theorem 5
(`flos20_comm_thm5_counterexample`):**
Over **every** field `F` (arbitrary characteristic, including `𝔽₂`, `𝔽₃`, `𝔽₅`, `𝔽₇`, and `ℚ`),
the two-addition-gate circuit `quadFourCircuit F` computing `(x₀ + x₁ + x₂ + x₃)^2` satisfies
`(quadFourCircuit F).size = 2 < 4 ≤ (commHankelMat 2 (quadFourCircuit F).evalCommOut).rank`.
Unlike `(x + y)^2` (whose degree-1 block `[[1,2],[2,1]]` has determinant `-3 ≡ 0` in char `3`),
the difference columns `col(x_k) - col(x_3)` (`k = 0, 1, 2`) together with `col(x_0^2)` are
linearly independent in every characteristic via `1 - 2 = -1 ≠ 0`. -/
theorem flos20_comm_thm5_counterexample (F : Type*) [Field F] :
    (quadFourCircuit F).size = 2 ∧
    4 ≤ (commHankelMat 2 (quadFourCircuit F).evalCommOut).rank ∧
    (quadFourCircuit F).size < (commHankelMat 2 (quadFourCircuit F).evalCommOut).rank := by
  classical
  let H := commHankelMat 2 (quadFourCircuit F).evalCommOut
  let γ (i : Fin 4) : CommCtxtLe (Fin 4) 2 :=
    ⟨Quotient.mk (commCtxtSetoid (Fin 4)) (.left .hole (.leaf i)), Nat.le_refl 2⟩
  let γ₄ : CommCtxtLe (Fin 4) 2 := ⟨Quotient.mk (commCtxtSetoid (Fin 4)) .hole, Nat.le_succ 1⟩
  let u (j : Fin 4) : CommTreeLe (Fin 4) 2 := ⟨Quotient.mk (commTreeSetoid (Fin 4)) (.leaf j), Nat.le_succ 1⟩
  let u₄ : CommTreeLe (Fin 4) 2 := ⟨Quotient.mk (commTreeSetoid (Fin 4)) (.node (.leaf 0) (.leaf 0)), Nat.le_refl 2⟩
  let v : Fin 4 → CommCtxtLe (Fin 4) 2 → F := fun k =>
    if hk : k.val < 3 then H.mulVecLin (Pi.single (u ⟨k.val, by omega⟩) 1 - Pi.single (u 3) 1)
    else H.mulVecLin (Pi.single u₄ 1)
  have hv_mem : ∀ k : Fin 4, v k ∈ LinearMap.range H.mulVecLin := fun k => by
    dsimp only [v]; split_ifs <;> exact ⟨_, rfl⟩
  have hcol_eval : ∀ (c : CommCtxtLe (Fin 4) 2) (t : CommTreeLe (Fin 4) 2),
      H.mulVecLin (Pi.single t 1) c = H c t := fun c t => by
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct]; rw [Finset.sum_eq_single t]
    · simp
    · intro x _ hx; simp [Pi.single_eq_of_ne hx]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hH_ij : ∀ i j : Fin 4, H (γ i) (u j) = if j = i then 1 else 2 := fun i j =>
    quadFourCircuit_evalCommOut_pair j i
  have hH_i4 : ∀ i : Fin 4, H (γ i) u₄ = 0 := fun _ =>
    quadFourCircuit_evalCommOut_of_deg_ne_two _ (show (3 : Nat) ≠ 2 by decide)
  have hH_4j : ∀ j : Fin 4, H γ₄ (u j) = 0 := fun _ =>
    quadFourCircuit_evalCommOut_of_deg_ne_two _ (show (1 : Nat) ≠ 2 by decide)
  have hH_44 : H γ₄ u₄ = 1 := by
    simpa [H, commHankelMat, γ₄, u₄, CommCtxt.plug, LabelCtxt.plug] using
      quadFourCircuit_evalCommOut_pair (F := F) 0 0
  have hind : LinearIndependent F (fun k : Fin 4 => (⟨v k, hv_mem k⟩ : LinearMap.range H.mulVecLin)) := by
    rw [Fintype.linearIndependent_iff]; intro g hg
    have hfun : ∀ c : CommCtxtLe (Fin 4) 2, ∑ k : Fin 4, g k * v k c = 0 := fun c => by
      have h1 := congrFun (congrArg Subtype.val hg) c; rw [AddSubmonoidClass.coe_finsetSum] at h1
      simp only [Finset.sum_apply, SetLike.val_smul, Pi.smul_apply, smul_eq_mul] at h1; exact h1
    have hv_at_i : ∀ (i : Fin 4) (_ : i.val < 3) (k : Fin 4), v k (γ i) = if k = i then (-1 : F) else 0 := by
      intro i hi k; dsimp only [v]; by_cases hk : k.val < 3
      · simp only [hk, ↓reduceDIte]; rw [map_sub, Pi.sub_apply, hcol_eval, hcol_eval, hH_ij, hH_ij]
        have hne3 : (3 : Fin 4) ≠ i := fun h => by rw [← h] at hi; simp at hi
        by_cases hki : k = i
        · subst hki; simp only [↓reduceIte, hne3]; ring
        · simp [hki, hne3]
      · simp only [hk, ↓reduceDIte]; rw [hcol_eval, hH_i4]
        simp only [show k ≠ i from fun h => hk (h ▸ hi), ↓reduceIte]
    have hv_at_4 : ∀ k : Fin 4, v k γ₄ = if k = 3 then (1 : F) else 0 := fun k => by
      dsimp only [v]; by_cases hk : k.val < 3
      · simp only [hk, ↓reduceDIte]; rw [map_sub, Pi.sub_apply, hcol_eval, hcol_eval, hH_4j, hH_4j, sub_self]
        simp only [show k ≠ 3 from fun h => by rw [h] at hk; simp at hk, ↓reduceIte]
      · simp only [hk, ↓reduceDIte]; rw [hcol_eval, hH_44]
        simp only [show k = 3 from Fin.ext (by omega), ↓reduceIte]
    intro k; by_cases hk : k.val < 3
    · have hci := hfun (γ k); simp_rw [hv_at_i k hk] at hci
      simpa only [mul_ite, mul_neg, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
        ↓reduceIte, neg_eq_zero] using hci
    · have hk3 : k = 3 := Fin.ext (by omega); subst hk3
      have hc4 := hfun γ₄; simp_rw [hv_at_4] at hc4
      simpa only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] using hc4
  have hrank : 4 ≤ H.rank := by simpa [Matrix.rank] using LinearIndependent.fintype_card_le_finrank hind
  exact ⟨rfl, hrank, by change 2 < H.rank; omega⟩

/-! ### Set-Multilinear Automorphism-Rigidity Bijection & Unconditional Commutative Hankel LB -/

/-- Set of partition indices appearing at the leaves of a `LabelTree (Fin d × Fin n)`. -/
def LabelTree.partSet {d n : Nat} : LabelTree (Fin d × Fin n) → Finset (Fin d)
  | .leaf p => {p.1}
  | .node l r => l.partSet ∪ r.partSet

/-- `LabelTree.partSet` is always nonempty. -/
theorem LabelTree.partSet_nonempty {d n : Nat} :
    ∀ t : LabelTree (Fin d × Fin n), t.partSet.Nonempty
  | .leaf p => ⟨p.1, Finset.mem_singleton_self _⟩
  | .node l _ => (partSet_nonempty l).mono Finset.subset_union_left

/-- `LabelTree.partSet` is invariant under `CommTreeRel`. -/
theorem CommTreeRel.partSet_eq {d n : Nat} {t₁ t₂ : LabelTree (Fin d × Fin n)}
    (h : CommTreeRel t₁ t₂) : t₁.partSet = t₂.partSet := by
  induction h with
  | leaf _ => rfl
  | node _ _ ihl ihr => simp [LabelTree.partSet, ihl, ihr]
  | swap _ _ ih1 ih2 => simp [LabelTree.partSet, ih1, ih2, Finset.union_comm]

/-- Partition-index set of a commutative tree `CommTree (Fin d × Fin n)`. -/
def CommTree.partSet {d n : Nat} : CommTree (Fin d × Fin n) → Finset (Fin d) :=
  Quotient.lift LabelTree.partSet fun _ _ h => h.partSet_eq

/-- Set of partition indices appearing at non-hole leaves of a `LabelCtxt (Fin d × Fin n)`. -/
def LabelCtxt.partSet {d n : Nat} : LabelCtxt (Fin d × Fin n) → Finset (Fin d)
  | .hole => ∅
  | .left c r => c.partSet ∪ r.partSet
  | .right l c => l.partSet ∪ c.partSet

/-- `LabelCtxt.partSet` is invariant under `CommCtxtRel`. -/
theorem CommCtxtRel.partSet_eq {d n : Nat} {c₁ c₂ : LabelCtxt (Fin d × Fin n)}
    (h : CommCtxtRel c₁ c₂) : c₁.partSet = c₂.partSet := by
  induction h with
  | hole => rfl
  | ll _ hr ih => simp [LabelCtxt.partSet, ih, hr.partSet_eq]
  | lr _ hr ih => simp [LabelCtxt.partSet, ih, hr.partSet_eq, Finset.union_comm]
  | rl hl _ ih => simp [LabelCtxt.partSet, ih, hl.partSet_eq, Finset.union_comm]
  | rr hl _ ih => simp [LabelCtxt.partSet, ih, hl.partSet_eq]

/-- Partition-index set of a commutative context `CommCtxt (Fin d × Fin n)`. -/
def CommCtxt.partSet {d n : Nat} : CommCtxt (Fin d × Fin n) → Finset (Fin d) :=
  Quotient.lift LabelCtxt.partSet fun _ _ h => h.partSet_eq

/-- Plugging unions the partition sets: `(c.plug t).partSet = c.partSet ∪ t.partSet`. -/
theorem LabelCtxt.plug_partSet {d n : Nat} (c : LabelCtxt (Fin d × Fin n))
    (t : LabelTree (Fin d × Fin n)) : (c.plug t).partSet = c.partSet ∪ t.partSet := by
  induction c with
  | hole => simp [LabelCtxt.plug, LabelCtxt.partSet]
  | left c r ih => simp [LabelCtxt.plug, LabelTree.partSet, LabelCtxt.partSet, ih,
      Finset.union_assoc, Finset.union_left_comm, Finset.union_comm]
  | right l c ih => simp [LabelCtxt.plug, LabelTree.partSet, LabelCtxt.partSet, ih,
      Finset.union_assoc]

/-- Surjectivity of fiber plugging: every ordered tree `T` commutative-equivalent to `c.plug t`
splits as `T = c'.plug t'` with `CommCtxtRel c' c` and `CommTreeRel t' t`. -/
theorem comm_plug_fiber_surj {X : Type} :
    ∀ {c : LabelCtxt X} {t T : LabelTree X},
      CommTreeRel T (c.plug t) →
      ∃ (c' : LabelCtxt X) (t' : LabelTree X),
        CommCtxtRel c' c ∧ CommTreeRel t' t ∧ c'.plug t' = T
  | .hole, t, T, h => ⟨.hole, T, .hole, h, rfl⟩
  | .left c r, t, T, h => by
      cases h with
      | node hl hr =>
          obtain ⟨c', t', hc', ht', heq⟩ := comm_plug_fiber_surj hl
          exact ⟨.left c' _, t', .ll hc' hr, ht', by simp [LabelCtxt.plug, heq]⟩
      | swap h1 h2 =>
          obtain ⟨c', t', hc', ht', heq⟩ := comm_plug_fiber_surj h2
          exact ⟨.right _ c', t', .rl h1 hc', ht', by simp [LabelCtxt.plug, heq]⟩
  | .right l c, t, T, h => by
      cases h with
      | node hl hr =>
          obtain ⟨c', t', hc', ht', heq⟩ := comm_plug_fiber_surj hr
          exact ⟨.right _ c', t', .rr hl hc', ht', by simp [LabelCtxt.plug, heq]⟩
      | swap h1 h2 =>
          obtain ⟨c', t', hc', ht', heq⟩ := comm_plug_fiber_surj h1
          exact ⟨.left c' _, t', .lr hc' h2, ht', by simp [LabelCtxt.plug, heq]⟩

/-- Injectivity of fiber plugging under disjoint partition sets (automorphism rigidity `|Aut| = 1`):
if `c₁ ~ c₂`, `t₁ ~ t₂`, `Disjoint c₁.partSet t₁.partSet`, and `c₁.plug t₁ = c₂.plug t₂`, then
`c₁ = c₂` and `t₁ = t₂`. -/
theorem comm_plug_fiber_inj {d n : Nat} :
    ∀ {c₁ c₂ : LabelCtxt (Fin d × Fin n)} {t₁ t₂ : LabelTree (Fin d × Fin n)},
      CommCtxtRel c₁ c₂ → CommTreeRel t₁ t₂ →
      Disjoint c₁.partSet t₁.partSet →
      c₁.plug t₁ = c₂.plug t₂ → c₁ = c₂ ∧ t₁ = t₂
  | .hole, .hole, t₁, t₂, _, _, _, h => ⟨rfl, h⟩
  | .left c₁ r₁, .left c₂ r₂, t₁, t₂, hc, ht, hdisj, hplug => by
      cases hc with
      | ll hc' _ =>
          have hpair := LabelTree.node.inj hplug
          have hdisj' : Disjoint c₁.partSet t₁.partSet :=
            Disjoint.mono_left Finset.subset_union_left hdisj
          obtain ⟨hce, hte⟩ := comm_plug_fiber_inj hc' ht hdisj' hpair.1
          exact ⟨congrArg₂ LabelCtxt.left hce hpair.2, hte⟩
  | .left c₁ r₁, .right l₂ c₂, t₁, t₂, hc, _, hdisj, hplug => by
      exfalso
      have hpair := LabelTree.node.inj hplug
      obtain ⟨p, hp⟩ := t₁.partSet_nonempty
      have hpc1 : p ∈ (c₁.plug t₁).partSet := by
        rw [c₁.plug_partSet]; exact Finset.mem_union_right _ hp
      have hpl2 : p ∈ l₂.partSet := hpair.1 ▸ hpc1
      have hpc2 : p ∈ (LabelCtxt.right l₂ c₂).partSet :=
        Finset.mem_union_left _ hpl2
      rw [← hc.partSet_eq] at hpc2
      exact Finset.disjoint_left.mp hdisj hpc2 hp
  | .right l₁ c₁, .left c₂ r₂, t₁, t₂, hc, _, hdisj, hplug => by
      exfalso
      have hpair := LabelTree.node.inj hplug
      obtain ⟨p, hp⟩ := t₁.partSet_nonempty
      have hpc1 : p ∈ (c₁.plug t₁).partSet := by
        rw [c₁.plug_partSet]; exact Finset.mem_union_right _ hp
      have hpr2 : p ∈ r₂.partSet := hpair.2 ▸ hpc1
      have hpc2 : p ∈ (LabelCtxt.left c₂ r₂).partSet :=
        Finset.mem_union_right _ hpr2
      rw [← hc.partSet_eq] at hpc2
      exact Finset.disjoint_left.mp hdisj hpc2 hp
  | .right l₁ c₁, .right l₂ c₂, t₁, t₂, hc, ht, hdisj, hplug => by
      cases hc with
      | rr _ hc' =>
          have hpair := LabelTree.node.inj hplug
          have hdisj' : Disjoint c₁.partSet t₁.partSet :=
            Disjoint.mono_left Finset.subset_union_right hdisj
          obtain ⟨hce, hte⟩ := comm_plug_fiber_inj hc' ht hdisj' hpair.2
          exact ⟨congrArg₂ LabelCtxt.right hpair.1 hce, hte⟩

/-- **Set-Multilinear Fiber Plugging Summation Identity (`evalCommOut_plug_of_disjoint`):**
For ANY `NonAssocCircuit F (Fin d × Fin n)` `C` (even with squaring gates `v₁ × v₁` and
non-set-multilinear intermediate cancellations) and any disjoint `(γ, u)`, the commutative output
on `γ.plug u` factors as a rank-`≤ C.size` sum over addition gates `v : Fin C.size`. -/
theorem evalCommOut_plug_of_disjoint {F : Type*} [CommSemiring F] {d n : Nat}
    (C : NonAssocCircuit F (Fin d × Fin n))
    (γ : CommCtxt (Fin d × Fin n)) (u : CommTree (Fin d × Fin n))
    (hdisj : Disjoint γ.partSet u.partSet) :
    C.evalCommOut (γ.plug u) =
      ∑ v : Fin C.size,
        (∑ c ∈ commCtxtFiber γ, C.ctxtWeight v c.1) *
        (∑ t ∈ commTreeFiber u, C.evalGate v t.1) := by
  classical
  have hdeg : (γ.plug u).deg + 1 = γ.deg + u.deg := by
    induction γ using Quotient.inductionOn with
    | h c =>
      induction u using Quotient.inductionOn with
      | h t => exact c.plug_deg t
  let fMap : LabelCtxtDeg (Fin d × Fin n) γ.deg × LabelTreeDeg (Fin d × Fin n) u.deg →
      LabelTreeDeg (Fin d × Fin n) (γ.plug u).deg := fun p =>
    ⟨p.1.1.plug p.2.1, by have := p.1.1.plug_deg p.2.1; have := p.1.2; have := p.2.2; omega⟩
  have hbij :
      ∑ T ∈ commTreeFiber (γ.plug u), C.evalOut T.1 =
        ∑ p ∈ commCtxtFiber γ ×ˢ commTreeFiber u, C.evalOut (fMap p).1 := by
    symm
    refine Finset.sum_nbij fMap ?_ ?_ ?_ (fun _ _ => rfl)
    · intro p hp
      simp only [Finset.mem_product, commCtxtFiber, commTreeFiber, Finset.mem_filter,
        Finset.mem_univ, true_and] at hp ⊢
      change CommCtxt.plug (Quotient.mk (commCtxtSetoid _) p.1.1)
        (Quotient.mk (commTreeSetoid _) p.2.1) = γ.plug u
      exact congrArg₂ CommCtxt.plug hp.1 hp.2
    · intro p₁ hp₁ p₂ hp₂ heq
      simp only [Finset.mem_coe, Finset.mem_product, commCtxtFiber, commTreeFiber, Finset.mem_filter,
        Finset.mem_univ, true_and] at hp₁ hp₂
      have hc12 : CommCtxtRel p₁.1.1 p₂.1.1 := Quotient.exact (hp₁.1.trans hp₂.1.symm)
      have ht12 : CommTreeRel p₁.2.1 p₂.2.1 := Quotient.exact (hp₁.2.trans hp₂.2.symm)
      have hd1 : Disjoint p₁.1.1.partSet p₁.2.1.partSet := by
        have h1 : p₁.1.1.partSet = γ.partSet := congrArg CommCtxt.partSet hp₁.1
        have h2 : p₁.2.1.partSet = u.partSet := congrArg CommTree.partSet hp₁.2
        rw [h1, h2]; exact hdisj
      have hplug : p₁.1.1.plug p₁.2.1 = p₂.1.1.plug p₂.2.1 := congrArg Subtype.val heq
      obtain ⟨hce, hte⟩ := comm_plug_fiber_inj hc12 ht12 hd1 hplug
      exact Prod.ext (Subtype.ext hce) (Subtype.ext hte)
    · intro T hT
      simp only [Finset.mem_coe, commTreeFiber, Finset.mem_filter, Finset.mem_univ, true_and] at hT
      obtain ⟨c, rfl⟩ := Quotient.exists_rep γ
      obtain ⟨t, rfl⟩ := Quotient.exists_rep u
      have hT' : Quotient.mk (commTreeSetoid _) T.1 = Quotient.mk (commTreeSetoid _) (c.plug t) := hT
      obtain ⟨c', t', hc', ht', heq⟩ := comm_plug_fiber_surj (Quotient.exact hT')
      refine ⟨(⟨c', hc'.deg_eq⟩, ⟨t', ht'.deg_eq⟩), ?_, Subtype.ext heq⟩
      simp only [Finset.mem_coe, Finset.mem_product, commCtxtFiber, commTreeFiber, Finset.mem_filter,
        Finset.mem_univ, true_and]
      exact ⟨Quotient.sound hc', Quotient.sound ht'⟩
  calc
    C.evalCommOut (γ.plug u)
      = ∑ T ∈ commTreeFiber (γ.plug u), C.evalOut T.1 := rfl
    _ = ∑ p ∈ commCtxtFiber γ ×ˢ commTreeFiber u, C.evalOut (p.1.1.plug p.2.1) := hbij
    _ = ∑ c ∈ commCtxtFiber γ, ∑ t ∈ commTreeFiber u,
          ∑ v : Fin C.size, C.ctxtWeight v c.1 * C.evalGate v t.1 := by
        rw [Finset.sum_product]
        congr 1; funext c; congr 1; funext t
        exact C.evalOut_plug c.1 t.1
    _ = ∑ v : Fin C.size,
          (∑ c ∈ commCtxtFiber γ, C.ctxtWeight v c.1) *
          (∑ t ∈ commTreeFiber u, C.evalGate v t.1) := by
        simp_rw [Finset.sum_mul, Finset.mul_sum]
        conv_lhs =>
          arg 2; ext c; rw [Finset.sum_comm]
        rw [Finset.sum_comm]

/-- Set-multilinear commutative Hankel block `H_A(f)` for a fixed partition subset `A ⊆ Fin d`:
rows are commutative contexts on `Aᶜ` of exact degree `Aᶜ.card + 1`, and columns are commutative
trees on `A` of exact degree `A.card`. -/
def commHankelBlock {F : Type*} [Semiring F] {d n : Nat}
    (A : Finset (Fin d)) (f : CommTree (Fin d × Fin n) → F) :
    Matrix { γ : CommCtxtLe (Fin d × Fin n) d // γ.1.partSet = Aᶜ ∧ γ.1.deg = Aᶜ.card + 1 }
           { u : CommTreeLe (Fin d × Fin n) d // u.1.partSet = A ∧ u.1.deg = A.card } F :=
  Matrix.of fun γ u => f (γ.1.1.plug u.1.1)

/-- **Unconditional Single-Block Commutative Set-Multilinear Hankel Lower Bound
(`flos20_comm_hankelBlock_lb`):**
For **every** `NonAssocCircuit F (Fin d × Fin n)` `C` (even with squaring gates `v₁ × v₁` and
arbitrary non-set-multilinear intermediate terms) and **every** `A : Finset (Fin d)`,
`(commHankelBlock A C.evalCommOut).rank ≤ C.size`. -/
theorem flos20_comm_hankelBlock_lb {F : Type*} [Field F] {d n : Nat}
    (C : NonAssocCircuit F (Fin d × Fin n)) (A : Finset (Fin d)) :
    (commHankelBlock A C.evalCommOut).rank ≤ C.size := by
  have hdecomp : commHankelBlock A C.evalCommOut =
      ∑ v : Fin C.size, Matrix.of fun
        (γ : { γ : CommCtxtLe (Fin d × Fin n) d // γ.1.partSet = Aᶜ ∧ γ.1.deg = Aᶜ.card + 1 })
        (u : { u : CommTreeLe (Fin d × Fin n) d // u.1.partSet = A ∧ u.1.deg = A.card }) =>
        (∑ c ∈ commCtxtFiber γ.1.1, C.ctxtWeight v c.1) *
        (∑ t ∈ commTreeFiber u.1.1, C.evalGate v t.1) := by
    ext γ u
    rw [Matrix.sum_apply]
    have hdisj : Disjoint γ.1.1.partSet u.1.1.partSet := by
      rw [γ.2.1, u.2.1]; exact disjoint_compl_left
    exact evalCommOut_plug_of_disjoint C γ.1.1 u.1.1 hdisj
  rw [hdecomp]
  calc
    (∑ v : Fin C.size, Matrix.of fun
        (γ : { γ : CommCtxtLe (Fin d × Fin n) d // γ.1.partSet = Aᶜ ∧ γ.1.deg = Aᶜ.card + 1 })
        (u : { u : CommTreeLe (Fin d × Fin n) d // u.1.partSet = A ∧ u.1.deg = A.card }) =>
        (∑ c ∈ commCtxtFiber γ.1.1, C.ctxtWeight v c.1) *
        (∑ t ∈ commTreeFiber u.1.1, C.evalGate v t.1)).rank
      ≤ ∑ v : Fin C.size, (Matrix.of fun
        (γ : { γ : CommCtxtLe (Fin d × Fin n) d // γ.1.partSet = Aᶜ ∧ γ.1.deg = Aᶜ.card + 1 })
        (u : { u : CommTreeLe (Fin d × Fin n) d // u.1.partSet = A ∧ u.1.deg = A.card }) =>
        (∑ c ∈ commCtxtFiber γ.1.1, C.ctxtWeight v c.1) *
        (∑ t ∈ commTreeFiber u.1.1, C.evalGate v t.1)).rank :=
        matrix_rank_finset_sum_le Finset.univ _
    _ ≤ ∑ _v : Fin C.size, 1 := Finset.sum_le_sum fun v _ => matrix_rank_outer_le_one _ _
    _ = C.size := by simp

/-- Predicate asserting that a non-associative polynomial `f : LabelTree (Fin d × Fin n) → F` is
supported exclusively on set-multilinear trees (degree `d` covering all `d` partition parts). -/
def IsSetMultilinearTreePoly {F : Type*} [Zero F] {d n : Nat}
    (f : LabelTree (Fin d × Fin n) → F) : Prop :=
  ∀ t : LabelTree (Fin d × Fin n), f t ≠ 0 → t.deg = d ∧ t.partSet = Finset.univ

/-- Full set-multilinear commutative Hankel matrix `H_f|_{T_d}` on part-injective contexts
(`γ.deg = γ.partSet.card + 1`) and part-injective trees (`u.deg = u.partSet.card`). -/
def smCommHankelMat {F : Type*} [Semiring F] (d n : Nat)
    (f : CommTree (Fin d × Fin n) → F) :
    Matrix { γ : CommCtxtLe (Fin d × Fin n) d // γ.1.deg = γ.1.partSet.card + 1 }
           { u : CommTreeLe (Fin d × Fin n) d // u.1.deg = u.1.partSet.card } F :=
  Matrix.of fun γ u => f (γ.1.1.plug u.1.1)

/-- **FLOS '20 Repaired Commutative Set-Multilinear Hankel Lower Bound
(`flos20_setMultilinear_hankel_lb`):**
For every circuit `C` whose non-associative polynomial is supported on set-multilinear trees
(`|Aut(c[t])| = 1`, including circuits with squaring gates whose non-set-multilinear terms vanish),
`(smCommHankelMat d n C.evalCommOut).rank ≤ C.size`. -/
theorem flos20_setMultilinear_hankel_lb {F : Type*} [Field F] {d n : Nat}
    (C : NonAssocCircuit F (Fin d × Fin n)) (hsm : IsSetMultilinearTreePoly C.evalOut) :
    (smCommHankelMat d n C.evalCommOut).rank ≤ C.size := by
  have hdecomp : smCommHankelMat d n C.evalCommOut =
      ∑ v : Fin C.size, Matrix.of fun
        (γ : { γ : CommCtxtLe (Fin d × Fin n) d // γ.1.deg = γ.1.partSet.card + 1 })
        (u : { u : CommTreeLe (Fin d × Fin n) d // u.1.deg = u.1.partSet.card }) =>
        (∑ c ∈ commCtxtFiber γ.1.1, C.ctxtWeight v c.1) *
        (∑ t ∈ commTreeFiber u.1.1, C.evalGate v t.1) := by
    ext γ u
    rw [Matrix.sum_apply]
    by_cases hdisj : Disjoint γ.1.1.partSet u.1.1.partSet
    · exact evalCommOut_plug_of_disjoint C γ.1.1 u.1.1 hdisj
    · -- Non-disjoint `(γ, u)` produces a non-set-multilinear tree (`partSet.card < deg`), so both
      -- sides vanish by `hsm`!
      have hbad : ∀ (c : LabelCtxtDeg (Fin d × Fin n) γ.1.1.deg)
          (t : LabelTreeDeg (Fin d × Fin n) u.1.1.deg),
          c ∈ commCtxtFiber γ.1.1 → t ∈ commTreeFiber u.1.1 → C.evalOut (c.1.plug t.1) = 0 := by
        intro c t hc ht
        by_contra hnz
        obtain ⟨hdeg, hpart⟩ := hsm (c.1.plug t.1) hnz
        simp only [commCtxtFiber, commTreeFiber, Finset.mem_filter, Finset.mem_univ,
          true_and] at hc ht
        have hc_part : c.1.partSet = γ.1.1.partSet := congrArg CommCtxt.partSet hc
        have ht_part : t.1.partSet = u.1.1.partSet := congrArg CommTree.partSet ht
        have hpdeg := c.1.plug_deg t.1
        have hcard_union : (c.1.partSet ∪ t.1.partSet).card < c.1.partSet.card + t.1.partSet.card := by
          have hne : (c.1.partSet ∩ t.1.partSet).Nonempty := by
            rw [Finset.nonempty_iff_ne_empty]
            intro hemp
            exact hdisj (hc_part ▸ ht_part ▸ Finset.disjoint_iff_inter_eq_empty.mpr hemp)
          have hpos : 0 < (c.1.partSet ∩ t.1.partSet).card := Finset.card_pos.mpr hne
          have hinc := Finset.card_union_add_card_inter c.1.partSet t.1.partSet
          omega
        have htotal : (c.1.partSet ∪ t.1.partSet).card = d := by
          rw [← c.1.plug_partSet, hpart, Finset.card_univ, Fintype.card_fin]
        have hcd := c.2; have htd := t.2
        have hγd := γ.2; have hud := u.2
        rw [← hc_part] at hγd; rw [← ht_part] at hud
        omega
      have hlhs : C.evalCommOut (γ.1.1.plug u.1.1) = 0 := by
        unfold NonAssocCircuit.evalCommOut commProject
        apply Finset.sum_eq_zero
        intro T hT
        simp only [commTreeFiber, Finset.mem_filter, Finset.mem_univ, true_and] at hT
        obtain ⟨c₀, hc₀⟩ := Quotient.exists_rep γ.1.1
        obtain ⟨t₀, ht₀⟩ := Quotient.exists_rep u.1.1
        have hT' : Quotient.mk (commTreeSetoid _) T.1 =
            Quotient.mk (commTreeSetoid _) (c₀.plug t₀) := by
          rw [hT, ← hc₀, ← ht₀]; rfl
        obtain ⟨c', t', hc', ht', heq⟩ := comm_plug_fiber_surj (Quotient.exact hT')
        have hc_mem : (⟨c', by rw [← hc₀]; exact hc'.deg_eq⟩ :
            LabelCtxtDeg (Fin d × Fin n) γ.1.1.deg) ∈ commCtxtFiber γ.1.1 := by
          simp only [commCtxtFiber, Finset.mem_filter, Finset.mem_univ, true_and]
          rw [← hc₀]; exact Quotient.sound hc'
        have ht_mem : (⟨t', by rw [← ht₀]; exact ht'.deg_eq⟩ :
            LabelTreeDeg (Fin d × Fin n) u.1.1.deg) ∈ commTreeFiber u.1.1 := by
          simp only [commTreeFiber, Finset.mem_filter, Finset.mem_univ, true_and]
          rw [← ht₀]; exact Quotient.sound ht'
        rw [← heq]
        exact hbad _ _ hc_mem ht_mem
      have hrhs :
          (∑ v : Fin C.size,
            (∑ c ∈ commCtxtFiber γ.1.1, C.ctxtWeight v c.1) *
            (∑ t ∈ commTreeFiber u.1.1, C.evalGate v t.1)) = 0 := by
        simp_rw [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_eq_zero
        intro c hc
        rw [Finset.sum_comm]
        apply Finset.sum_eq_zero
        intro t ht
        rw [← C.evalOut_plug c.1 t.1]
        exact hbad c t hc ht
      exact hlhs.trans hrhs.symm
  rw [hdecomp]
  calc
    (∑ v : Fin C.size, Matrix.of fun
        (γ : { γ : CommCtxtLe (Fin d × Fin n) d // γ.1.deg = γ.1.partSet.card + 1 })
        (u : { u : CommTreeLe (Fin d × Fin n) d // u.1.deg = u.1.partSet.card }) =>
        (∑ c ∈ commCtxtFiber γ.1.1, C.ctxtWeight v c.1) *
        (∑ t ∈ commTreeFiber u.1.1, C.evalGate v t.1)).rank
      ≤ ∑ v : Fin C.size, (Matrix.of fun
        (γ : { γ : CommCtxtLe (Fin d × Fin n) d // γ.1.deg = γ.1.partSet.card + 1 })
        (u : { u : CommTreeLe (Fin d × Fin n) d // u.1.deg = u.1.partSet.card }) =>
        (∑ c ∈ commCtxtFiber γ.1.1, C.ctxtWeight v c.1) *
        (∑ t ∈ commTreeFiber u.1.1, C.evalGate v t.1)).rank :=
        matrix_rank_finset_sum_le Finset.univ _
    _ ≤ ∑ _v : Fin C.size, 1 := Finset.sum_le_sum fun v _ => matrix_rank_outer_le_one _ _
    _ = C.size := by simp

/-! ## Section 5: Partial Derivative Matrix, Theorem 10, Corollary 11, & Corollary 27 -/

/-- Interleave `u : { i : Fin d // i ∉ A } → X` and `v : { i : Fin d // i ∈ A } → X` into a full
length-`d` word `u ⊗_A v : Fin d → X`. -/
def interleave {d : Nat} {X : Type} (A : Finset (Fin d))
    (u : { i : Fin d // i ∉ A } → X) (v : { i : Fin d // i ∈ A } → X) : Fin d → X :=
  fun i => if hi : i ∈ A then v ⟨i, hi⟩ else u ⟨i, hi⟩

/-- General partial derivative matrix `M_A(f)` (FLOS '20 Definitions 7 & 14): rows indexed by
`u : { i : Fin d // i ∉ A } → X`, columns indexed by `v : { i : Fin d // i ∈ A } → X`, with entry
`f (interleave A u v)`. Serves uniformly for both homogeneous non-commutative polynomials and
commutative set-multilinear polynomials. -/
def partDerivMat {F : Type*} [Semiring F] {d : Nat} {X : Type}
    (f : (Fin d → X) → F) (A : Finset (Fin d)) :
    Matrix ({ i : Fin d // i ∉ A } → X) ({ i : Fin d // i ∈ A } → X) F :=
  Matrix.of fun u v => f (interleave A u v)

/-- Finite set of all node decompositions `(r, s₀)` of a `ParseShape` `s` satisfying
`r.plug s₀ = s`. -/
def shapeNodeSet : ParseShape → Finset (TopShapeCtxt × ParseShape)
  | .leaf => {(.hole, .leaf)}
  | .node l r =>
      insert (.hole, .node l r)
        ((shapeNodeSet l).image (fun p => (.left p.1 r, p.2)) ∪
         (shapeNodeSet r).image (fun p => (.right l p.1, p.2)))

/-- Exact membership characterization of `shapeNodeSet`: `(r, s₀) ∈ shapeNodeSet s ↔ r.plug s₀ = s`. -/
theorem mem_shapeNodeSet_iff :
    ∀ {s : ParseShape} {r : TopShapeCtxt} {s₀ : ParseShape},
      (r, s₀) ∈ shapeNodeSet s ↔ r.plug s₀ = s
  | .leaf, r, s₀ => by
      simp only [shapeNodeSet, Finset.mem_singleton, Prod.mk.injEq]
      cases r with
      | hole => simp [TopShapeCtxt.plug]
      | left c r' => simp [TopShapeCtxt.plug]
      | right l' c => simp [TopShapeCtxt.plug]
  | .node l r', c, s₀ => by
      simp only [shapeNodeSet, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
        Prod.mk.injEq]
      constructor
      · rintro (⟨rfl, rfl⟩ | ⟨⟨c', s'⟩, hmem, rfl, rfl⟩ | ⟨⟨c', s'⟩, hmem, rfl, rfl⟩)
        · rfl
        · simp [TopShapeCtxt.plug, (mem_shapeNodeSet_iff.mp hmem)]
        · simp [TopShapeCtxt.plug, (mem_shapeNodeSet_iff.mp hmem)]
      · intro hplug
        cases c with
        | hole => exact Or.inl ⟨rfl, hplug⟩
        | left c' r₂ =>
            obtain ⟨h1, h2⟩ := ParseShape.node.inj hplug
            subst h2
            exact Or.inr (Or.inl ⟨(c', s₀), mem_shapeNodeSet_iff.mpr h1, rfl, rfl⟩)
        | right l₂ c' =>
            obtain ⟨h1, h2⟩ := ParseShape.node.inj hplug
            subst h1
            exact Or.inr (Or.inr ⟨(c', s₀), mem_shapeNodeSet_iff.mpr h2, rfl, rfl⟩)

/-- Finite set of all distinct subshapes of `s : ParseShape`. -/
def subshapes (s : ParseShape) : Finset ParseShape :=
  (shapeNodeSet s).image Prod.snd

/-- Leaf-position interval `[r.leftDeg, r.leftDeg + s₀.deg)` in `Fin d` covered by `s₀` inside
context `r`. -/
def nodeInterval (d : Nat) (r : TopShapeCtxt) (s₀ : ParseShape) : Finset (Fin d) :=
  Finset.univ.filter fun i : Fin d => r.leftDeg ≤ i.val ∧ i.val < r.leftDeg + s₀.deg

/-- Exact cardinality of `nodeInterval (r.plug s₀).deg r s₀` is `s₀.deg`. -/
theorem nodeInterval_card (r : TopShapeCtxt) (s₀ : ParseShape) :
    (nodeInterval (r.plug s₀).deg r s₀).card = s₀.deg := by
  have hdeg := r.plug_deg s₀
  let f : Fin s₀.deg → Fin (r.plug s₀).deg := fun i => ⟨r.leftDeg + i.val, by have := i.isLt; omega⟩
  have hImg : nodeInterval (r.plug s₀).deg r s₀ = Finset.univ.image f := by
    ext x
    simp only [nodeInterval, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, f]
    constructor
    · intro ⟨h1, h2⟩
      exact ⟨⟨x.val - r.leftDeg, by omega⟩, Fin.ext (by dsimp only; omega)⟩
    · rintro ⟨i, rfl⟩; exact ⟨Nat.le_add_right _ _, Nat.add_lt_add_left i.isLt _⟩
  rw [hImg, Finset.card_image_of_injective _ (fun a b h => Fin.ext (by
    have := congrArg Fin.val h; dsimp only [f] at this; omega)), Finset.card_univ, Fintype.card_fin]

/-- Unique non-associative polynomial supported on parse shape `s` lifting `f : (Fin s.deg → X) → F`. -/
def liftToShape {F : Type*} [Zero F] {X : Type} (s : ParseShape)
    (f : (Fin s.deg → X) → F) (t : LabelTree X) : F :=
  if h : t.shape = s then
    f (fun i => t.word ⟨i.val, by rw [← t.shape_deg, h]; exact i.isLt⟩)
  else 0

/-- `liftToShape s f` is homogeneous of degree `s.deg`. -/
theorem liftToShape_isHomog {F : Type*} [Zero F] {X : Type} (s : ParseShape)
    (f : (Fin s.deg → X) → F) : IsHomogTreePoly s.deg (liftToShape s f) := by
  intro t ht
  unfold liftToShape
  have hne : t.shape ≠ s := fun h => ht (by rw [← t.shape_deg, h])
  simp only [hne, ↓reduceDIte]

/-- Evaluate `liftToShape s f` on `fillShape s' w` when `s' = s`. -/
theorem liftToShape_fillShape_of_eq {F : Type*} [Zero F] {X : Type} {s s' : ParseShape}
    (hs : s' = s) (f : (Fin s.deg → X) → F) (w : Fin s'.deg → X) :
    liftToShape s f (fillShape s' w) = f (fun i => w ⟨i.val, by rw [hs]; exact i.isLt⟩) := by
  subst hs
  unfold liftToShape
  have hsh : (fillShape s' w).shape = s' := fillShape_shape s' w
  simp only [hsh, ↓reduceDIte]
  congr 1; funext i
  simp only [LabelTree.word]
  have hy := fillShape_yield s' w
  grind

/-- Helper combining left, middle, and right words into `Fin (r.plug s₀).deg → X`. -/
def concat3Word {X : Type} (r : TopShapeCtxt) (s₀ : ParseShape)
    (wL : Fin r.leftDeg → X) (wM : Fin s₀.deg → X) (wR : Fin r.rightDeg → X) :
    Fin (r.plug s₀).deg → X :=
  fun i =>
    if h1 : i.val < r.leftDeg then wL ⟨i.val, h1⟩
    else if h2 : i.val < r.leftDeg + s₀.deg then wM ⟨i.val - r.leftDeg, by omega⟩
    else wR ⟨i.val - (r.leftDeg + s₀.deg), by have := r.plug_deg s₀; omega⟩

/-- Plugging `fillCtxt r wL wR` with `fillShape s₀ wM` yields `fillShape (r.plug s₀) (concat3Word ...)`. -/
theorem fillCtxt_plug_fillShape {X : Type} (r : TopShapeCtxt) (s₀ : ParseShape)
    (wL : Fin r.leftDeg → X) (wM : Fin s₀.deg → X) (wR : Fin r.rightDeg → X) :
    (fillCtxt r wL wR).plug (fillShape s₀ wM) =
      fillShape (r.plug s₀) (concat3Word r s₀ wL wM wR) := by
  apply LabelTree.eq_of_shape_yield
  · simp [LabelCtxt.plug_shape, fillCtxt_shape, fillShape_shape]
  · rw [LabelCtxt.plug_yield, fillCtxt_leftYield, fillShape_yield, fillCtxt_rightYield,
      fillShape_yield]
    apply List.ext_getElem
    · simp only [List.length_append, List.length_ofFn, r.plug_deg s₀]
    · intro i hi1 hi2
      rw [List.length_ofFn] at hi2
      rw [List.getElem_ofFn, concat3Word]
      simp only [List.getElem_append, List.length_append, List.length_ofFn, List.getElem_ofFn]
      split_ifs <;> first | rfl | omega

/-- Clean definition of `M_{s₀}` stacking all occurrences of subshape `s₀` in `s`. -/
def subshapeStackMat {F : Type*} [Semiring F] {X : Type} (s s₀ : ParseShape)
    (f : (Fin s.deg → X) → F) :
    Matrix (Σ r : { r : TopShapeCtxt // r.plug s₀ = s },
              (Fin r.1.leftDeg → X) × (Fin r.1.rightDeg → X))
           (Fin s₀.deg → X) F :=
  Matrix.of fun row wM =>
    f (fun i => concat3Word row.1.1 s₀ row.2.1 wM row.2.2
      ⟨i.val, by rw [row.1.2]; exact i.isLt⟩)

-- `Fintype` instance for occurrences `{ r : TopShapeCtxt // r.plug s₀ = s }`.
noncomputable instance fintypeShapeOcc (s s₀ : ParseShape) :
    Fintype { r : TopShapeCtxt // r.plug s₀ = s } :=
  Fintype.ofFinset (((shapeNodeSet s).filter fun p => p.2 = s₀).image Prod.fst) fun r => by
    simp only [Finset.mem_image, Finset.mem_filter]
    exact ⟨fun ⟨⟨r', s'⟩, ⟨hp, hs⟩, hr⟩ => by
        dsimp only at hs hr; subst hs; subst hr; exact mem_shapeNodeSet_iff.mp hp,
      fun h => ⟨(r, s₀), ⟨mem_shapeNodeSet_iff.mpr h, rfl⟩, rfl⟩⟩

/-- **FLOS '20 Theorem 10 (`flos20_thm10_upt_exact`):**
Over every field `F`, for any homogeneous degree-`s.deg` polynomial `f : (Fin s.deg → X) → F`,
the exact minimum UPT circuit size with parse shape `s` computing `f` equals
`∑ s₀ ∈ subshapes s, (subshapeStackMat s s₀ f).rank`. -/
theorem flos20_thm10_upt_exact (F : Type*) [Field F] {X : Type} [Fintype X]
    (s : ParseShape) (f : (Fin s.deg → X) → F) :
    minNonAssocCircuitSize F (liftToShape s f) =
      ∑ s₀ ∈ subshapes s, (subshapeStackMat s s₀ f).rank := by
  classical
  rw [flos20_thm5_noncomm_exact F (liftToShape_isHomog s f)]
  let bR : LabelCtxtLe X s.deg → Option (subshapes s) := fun c =>
    if h : ∃ s₀ : ParseShape, c.1.shape.plug s₀ = s then
      some ⟨Classical.choose h, Finset.mem_image.mpr
        ⟨(c.1.shape, Classical.choose h), mem_shapeNodeSet_iff.mpr (Classical.choose_spec h), rfl⟩⟩
    else none
  let bC : LabelTreeLe X s.deg → Option (subshapes s) := fun t =>
    if h : t.1.shape ∈ subshapes s then some ⟨t.1.shape, h⟩ else none
  have hdiag : ∀ (c : LabelCtxtLe X s.deg) (t : LabelTreeLe X s.deg),
      bR c ≠ bC t → hankelMat s.deg (liftToShape s f) c t = 0 := by
    intro c t hne; dsimp only [hankelMat, Matrix.of_apply, liftToShape]
    by_cases hsh : (c.1.plug t.1).shape = s
    · exfalso; rw [LabelCtxt.plug_shape] at hsh
      have hex : ∃ s₀, c.1.shape.plug s₀ = s := ⟨t.1.shape, hsh⟩
      have huniq : Classical.choose hex = t.1.shape :=
        c.1.shape.plug_inj_right ((Classical.choose_spec hex).trans hsh.symm)
      have hmem : t.1.shape ∈ subshapes s :=
        Finset.mem_image.mpr ⟨(c.1.shape, t.1.shape), mem_shapeNodeSet_iff.mpr hsh, rfl⟩
      apply hne; simp only [bR, bC, hex, hmem, ↓reduceDIte]; exact congrArg some (Subtype.ext huniq)
    · simp only [hsh, ↓reduceDIte]
  rw [matrix_rank_block_diag (hankelMat s.deg (liftToShape s f)) bR bC hdiag, Fintype.sum_option]
  have hnone : ((hankelMat s.deg (liftToShape s f)).submatrix
      (fun c : { a : LabelCtxtLe X s.deg // bR a = none } => c.1)
      (fun t : { b : LabelTreeLe X s.deg // bC b = none } => t.1)).rank = 0 := by
    have hz : ((hankelMat s.deg (liftToShape s f)).submatrix
        (fun c : { a : LabelCtxtLe X s.deg // bR a = none } => c.1)
        (fun t : { b : LabelTreeLe X s.deg // bC b = none } => t.1)) = 0 := by
      ext c t; simp only [Matrix.submatrix_apply, hankelMat, Matrix.of_apply, liftToShape, Matrix.zero_apply]
      have hne : (c.1.1.plug t.1.1).shape ≠ s := fun hsh => by
        rw [LabelCtxt.plug_shape] at hsh; have hc2 := c.2
        have hex : ∃ s₀, c.1.1.shape.plug s₀ = s := ⟨t.1.1.shape, hsh⟩
        simp only [bR, hex, ↓reduceDIte] at hc2; exact Option.some_ne_none _ hc2
      simp only [hne, ↓reduceDIte]
    rw [hz, Matrix.rank_zero]
  rw [hnone, zero_add, ← Finset.sum_attach (subshapes s)]
  change ∑ s₀ : subshapes s, _ = ∑ s₀ : subshapes s, (subshapeStackMat s s₀.1 f).rank
  congr 1; funext s₀
  have hC_sh : ∀ t : { b : LabelTreeLe X s.deg // bC b = some s₀ }, t.1.1.shape = s₀.1 := fun t => by
    have ht2 := t.2; by_cases hm : t.1.1.shape ∈ subshapes s
    · simp only [bC, hm, ↓reduceDIte, Option.some.injEq] at ht2; exact congrArg Subtype.val ht2
    · simp only [bC, hm, ↓reduceDIte] at ht2; exact absurd ht2 (Option.some_ne_none _).symm
  let eR : (Σ r : { r : TopShapeCtxt // r.plug s₀.1 = s },
        (Fin r.1.leftDeg → X) × (Fin r.1.rightDeg → X)) ≃ { a : LabelCtxtLe X s.deg // bR a = some s₀ } :=
    { toFun := fun p =>
        ⟨⟨fillCtxt p.1.1 p.2.1 p.2.2, by
            rw [← LabelCtxt.shape_deg, fillCtxt_shape]
            have := p.1.1.deg_eq; have := p.1.1.plug_deg s₀.1; have := s₀.1.one_le_deg; rw [p.1.2] at *; omega⟩, by
          simp only [bR, fillCtxt_shape]; have hex : ∃ s', p.1.1.plug s' = s := ⟨s₀.1, p.1.2⟩
          simp only [hex, ↓reduceDIte]
          exact congrArg some (Subtype.ext (p.1.1.plug_inj_right ((Classical.choose_spec hex).trans p.1.2.symm)))⟩
      invFun := fun c =>
        have hplug : c.1.1.shape.plug s₀.1 = s := by
          have hc2 := c.2; by_cases hex : ∃ s', c.1.1.shape.plug s' = s
          · simp only [bR, hex, ↓reduceDIte, Option.some.injEq] at hc2
            exact (congrArg Subtype.val hc2) ▸ Classical.choose_spec hex
          · simp only [bR, hex, ↓reduceDIte] at hc2; exact absurd hc2 (Option.some_ne_none _).symm
        ⟨⟨c.1.1.shape, hplug⟩,
          (fun i => c.1.1.leftYield[i.val]'(c.1.1.leftYield_length.symm ▸ i.isLt),
           fun j => c.1.1.rightYield[j.val]'(c.1.1.rightYield_length.symm ▸ j.isLt))⟩
      left_inv := fun ⟨⟨r, _⟩, ⟨wL, wR⟩⟩ => by
        refine Sigma.ext (Subtype.ext (fillCtxt_shape r wL wR)) ?_
        have hpair : ∀ (r' : TopShapeCtxt) (_ : r' = r) (lL lR : List X)
            (hlL : lL.length = r'.leftDeg) (hlR : lR.length = r'.rightDeg)
            (_ : lL = List.ofFn wL) (_ : lR = List.ofFn wR),
            ((fun i : Fin r'.leftDeg => lL[i.val]'(hlL.symm ▸ i.isLt)),
             (fun j : Fin r'.rightDeg => lR[j.val]'(hlR.symm ▸ j.isLt))) ≍ (wL, wR) := by
          rintro r' rfl lL lR hlL hlR rfl rfl
          exact heq_of_eq (Prod.ext (funext fun i => by simp) (funext fun j => by simp))
        exact hpair _ (fillCtxt_shape r wL wR) _ _ (fillCtxt r wL wR).leftYield_length
          (fillCtxt r wL wR).rightYield_length (fillCtxt_leftYield r wL wR) (fillCtxt_rightYield r wL wR)
      right_inv := fun c => Subtype.ext (Subtype.ext (fillCtxt_of_ctxt c.1.1)) }
  let eC : (Fin s₀.1.deg → X) ≃ { b : LabelTreeLe X s.deg // bC b = some s₀ } :=
    { toFun := fun wM =>
        ⟨⟨fillShape s₀.1 wM, by
            rw [fillShape_deg]; obtain ⟨⟨r, _⟩, hmem, hs₀⟩ := Finset.mem_image.mp s₀.2
            dsimp only at hs₀; subst hs₀; have := r.plug_deg s₀.1; rw [mem_shapeNodeSet_iff.mp hmem] at this; omega⟩,
          by simp only [bC, fillShape_shape, s₀.2, ↓reduceDIte]⟩
      invFun := fun t i => t.1.1.word ⟨i.val, by rw [← t.1.1.shape_deg, hC_sh t]; exact i.isLt⟩
      left_inv := fun wM => funext fun i => by
        have hy := fillShape_yield s₀.1 wM; simp only [LabelTree.word]; grind
      right_inv := fun t => by
        apply Subtype.ext; apply Subtype.ext
        have hfill : ∀ (s₁ s₂ : ParseShape) (heq : s₁ = s₂) (w₁ : Fin s₁.deg → X) (w₂ : Fin s₂.deg → X),
            (∀ i : Fin s₁.deg, w₁ i = w₂ ⟨i.val, by rw [← heq]; exact i.isLt⟩) →
            fillShape s₁ w₁ = fillShape s₂ w₂ := by rintro s₁ _ rfl w₁ w₂ h; congr 1; exact funext h
        exact (hfill _ _ (hC_sh t).symm _ _ fun _ => rfl).trans (fillShape_word t.1.1) }
  have hsub : subshapeStackMat s s₀.1 f = ((hankelMat s.deg (liftToShape s f)).submatrix
      (fun c : { a : LabelCtxtLe X s.deg // bR a = some s₀ } => c.1)
      (fun t : { b : LabelTreeLe X s.deg // bC b = some s₀ } => t.1)).submatrix eR eC := by
    ext ⟨⟨r, hr⟩, ⟨wL, wR⟩⟩ wM
    simp only [subshapeStackMat, Matrix.submatrix_apply, hankelMat, Matrix.of_apply, eR, eC,
      Equiv.coe_fn_mk, fillCtxt_plug_fillShape]
    exact (liftToShape_fillShape_of_eq hr f _).symm
  rw [hsub]; exact (matrix_rank_submatrix_equiv _ eR eC).symm

/-! ### Permanent / Determinant Partial-Derivative Rank, Corollary 11, & Corollary 27 -/

/-- Weighted permanent polynomial `Per_ε(d)` over `Fin d × Fin d` (`ε = 1` gives `Perm_d`,
`ε = -1` gives `Det_d`). -/
noncomputable def weightPermPoly (F : Type*) [CommRing F] (d : Nat) (ε : F)
    (w : Fin d → Fin d × Fin d) : F :=
  if h : ∃ σ : Equiv.Perm (Fin d), w = fun i => (i, σ i) then
    if Equiv.Perm.sign (Classical.choose h) = 1 then 1 else ε
  else 0

/-- Permanent polynomial `Perm_d` over `Fin d × Fin d` (`ε = 1`). -/
noncomputable def permPoly (F : Type*) [CommRing F] (d : Nat) :
    (Fin d → Fin d × Fin d) → F :=
  weightPermPoly F d 1

/-- Determinant polynomial `Det_d` over `Fin d × Fin d` (`ε = -1`). -/
noncomputable def detPoly (F : Type*) [CommRing F] (d : Nat) :
    (Fin d → Fin d × Fin d) → F :=
  weightPermPoly F d (-1)

private def epsSign {F : Type*} [CommRing F] (ε : F) (u : ℤˣ) : F :=
  if u = 1 then 1 else ε

private theorem epsSign_mul {F : Type*} [CommRing F] {ε : F} (hε : ε * ε = 1) (u v : ℤˣ) :
    epsSign ε (u * v) = epsSign ε u * epsSign ε v := by
  rcases Int.units_eq_one_or u with rfl | rfl <;>
    rcases Int.units_eq_one_or v with rfl | rfl <;>
    simp [epsSign, hε]

/-- **Exact Partial-Derivative Matrix Rank of `weightPermPoly` (`partDerivMat_weightPerm_rank_eq`):**
Over every field `F`, whenever `ε * ε = 1`, for every subset `I : Finset (Fin d)`,
`(partDerivMat (weightPermPoly F d ε) I).rank = Nat.choose d I.card`. -/
theorem partDerivMat_weightPerm_rank_eq (F : Type*) [Field F] {d : Nat}
    {ε : F} (hε : ε * ε = 1) (I : Finset (Fin d)) :
    (partDerivMat (weightPermPoly F d ε) I).rank = Nat.choose d I.card := by
  classical
  let validRow (u : { i : Fin d // i ∉ I } → Fin d × Fin d) : Prop :=
    (∀ i, (u i).1 = i.1) ∧ Function.Injective (fun i => (u i).2)
  let validCol (v : { i : Fin d // i ∈ I } → Fin d × Fin d) : Prop :=
    (∀ i, (v i).1 = i.1) ∧ Function.Injective (fun i => (v i).2)
  let bR : ({ i : Fin d // i ∉ I } → Fin d × Fin d) → Option (Finset (Fin d)) := fun u =>
    if validRow u then some (Finset.univ.image fun i => (u i).2)ᶜ else none
  let bC : ({ i : Fin d // i ∈ I } → Fin d × Fin d) → Option (Finset (Fin d)) := fun v =>
    if validCol v then some (Finset.univ.image fun i => (v i).2) else none
  have hvalid_of_perm : ∀ {u v} {σ : Equiv.Perm (Fin d)},
      interleave I u v = (fun i => (i, σ i)) → validRow u ∧ validCol v := by
    intro u v σ hσ
    exact ⟨⟨fun i => by have := congrFun hσ i.1; simp [interleave, i.2] at this; exact congrArg Prod.fst this,
      fun i j hij => by
        have hi := congrFun hσ i.1; have hj := congrFun hσ j.1; simp [interleave, i.2, j.2] at hi hj
        exact Subtype.ext (σ.injective ((congrArg Prod.snd hi).symm.trans (hij.trans (congrArg Prod.snd hj))))⟩,
      ⟨fun i => by have := congrFun hσ i.1; simp [interleave, i.2] at this; exact congrArg Prod.fst this,
      fun i j hij => by
        have hi := congrFun hσ i.1; have hj := congrFun hσ j.1; simp [interleave, i.2, j.2] at hi hj
        exact Subtype.ext (σ.injective ((congrArg Prod.snd hi).symm.trans (hij.trans (congrArg Prod.snd hj))))⟩⟩
  have hdiag : ∀ u v, bR u ≠ bC v → partDerivMat (weightPermPoly F d ε) I u v = 0 := by
    intro u v hne; dsimp only [partDerivMat, Matrix.of_apply, weightPermPoly]
    by_cases hσ : ∃ σ : Equiv.Perm (Fin d), interleave I u v = fun i => (i, σ i)
    · exfalso; obtain ⟨σ, hσ⟩ := hσ; obtain ⟨hu1, hv1⟩ := hvalid_of_perm hσ
      have hset : (Finset.univ.image fun i => (u i).2)ᶜ = Finset.univ.image fun i => (v i).2 := by
        ext y; simp only [Finset.mem_compl, Finset.mem_image, Finset.mem_univ, true_and]; constructor
        · intro hnu; by_cases hm : σ.symm y ∈ I
          · refine ⟨⟨σ.symm y, hm⟩, ?_⟩; have h := congrFun hσ (σ.symm y); simp [interleave, hm] at h
            exact congrArg Prod.snd h
          · exfalso; apply hnu; refine ⟨⟨σ.symm y, hm⟩, ?_⟩
            have h := congrFun hσ (σ.symm y); simp [interleave, hm] at h; exact congrArg Prod.snd h
        · rintro ⟨i, hi⟩ ⟨j, hj⟩
          have h1 := congrFun hσ i.1; have h2 := congrFun hσ j.1; simp [interleave, i.2, j.2] at h1 h2
          exact j.2 (σ.injective ((congrArg Prod.snd h1).symm.trans
            (hi.trans (hj.symm.trans (congrArg Prod.snd h2)))) ▸ i.2)
      apply hne; simp only [bR, bC, hu1, hv1, ↓reduceIte, hset]
    · simp only [hσ, ↓reduceDIte]
  rw [matrix_rank_block_diag _ bR bC hdiag, Fintype.sum_option]
  have hnone : ((partDerivMat (weightPermPoly F d ε) I).submatrix
      (fun u : { u // bR u = none } => u.1) (fun v : { v // bC v = none } => v.1)).rank = 0 := by
    have hz : (partDerivMat (weightPermPoly F d ε) I).submatrix
        (fun u : { u // bR u = none } => u.1) (fun v : { v // bC v = none } => v.1) = 0 := by
      ext u v; simp only [Matrix.submatrix_apply, partDerivMat, Matrix.of_apply, weightPermPoly, Matrix.zero_apply]
      by_cases hσ : ∃ σ : Equiv.Perm (Fin d), interleave I u.1 v.1 = fun i => (i, σ i)
      · exfalso; obtain ⟨σ, hσ⟩ := hσ; have hv2 := v.2
        simp only [bC, (hvalid_of_perm hσ).2, ↓reduceIte] at hv2; exact Option.some_ne_none _ hv2
      · simp only [hσ, ↓reduceDIte]
    rw [hz, Matrix.rank_zero]
  rw [hnone, zero_add]
  have hblk : ∀ S : Finset (Fin d), ((partDerivMat (weightPermPoly F d ε) I).submatrix
      (fun u : { u // bR u = some S } => u.1) (fun v : { v // bC v = some S } => v.1)).rank =
      if S.card = I.card then 1 else 0 := by
    intro S; by_cases hcard : S.card = I.card
    · simp only [hcard, ↓reduceIte]
      have hu_spec : ∀ u : { u // bR u = some S }, validRow u.1 ∧ (Finset.univ.image fun i => (u.1 i).2)ᶜ = S := by
        intro u; have h := u.2; by_cases hv : validRow u.1
        · simp only [bR, hv, ↓reduceIte, Option.some.injEq] at h; exact ⟨hv, h⟩
        · simp only [bR, hv, ↓reduceIte] at h; exact absurd h (Option.some_ne_none _).symm
      have hv_spec : ∀ v : { v // bC v = some S }, validCol v.1 ∧ (Finset.univ.image fun i => (v.1 i).2) = S := by
        intro v; have h := v.2; by_cases hv : validCol v.1
        · simp only [bC, hv, ↓reduceIte, Option.some.injEq] at h; exact ⟨hv, h⟩
        · simp only [bC, hv, ↓reduceIte] at h; exact absurd h (Option.some_ne_none _).symm
      let eI : { i : Fin d // i ∈ I } ≃ { y : Fin d // y ∈ S } := Fintype.equivOfCardEq (by simp [hcard])
      let eIc : { i : Fin d // i ∉ I } ≃ { y : Fin d // y ∉ S } := Fintype.equivOfCardEq (by
        simp only [Fintype.card_subtype_compl, Fintype.card_coe, hcard])
      let σ₀ : Equiv.Perm (Fin d) :=
        { toFun := fun i => if hi : i ∈ I then (eI ⟨i, hi⟩).1 else (eIc ⟨i, hi⟩).1
          invFun := fun y => if hy : y ∈ S then (eI.symm ⟨y, hy⟩).1 else (eIc.symm ⟨y, hy⟩).1
          left_inv := fun i => by
            by_cases hi : i ∈ I
            · simp only [hi, ↓reduceDIte, (eI ⟨i, hi⟩).2, Subtype.coe_eta, Equiv.symm_apply_apply]
            · simp only [hi, ↓reduceDIte, (eIc ⟨i, hi⟩).2, Subtype.coe_eta, Equiv.symm_apply_apply]
          right_inv := fun y => by
            by_cases hy : y ∈ S
            · simp only [hy, ↓reduceDIte, (eI.symm ⟨y, hy⟩).2, Subtype.coe_eta, Equiv.apply_symm_apply]
            · simp only [hy, ↓reduceDIte, (eIc.symm ⟨y, hy⟩).2, Subtype.coe_eta, Equiv.apply_symm_apply] }
      let toPermU (u : { u // bR u = some S }) : Equiv.Perm (Fin d) :=
        let f : { y : Fin d // y ∉ S } → { y : Fin d // y ∉ S } := fun y =>
          ⟨(u.1 (eIc.symm y)).2, fun hmem =>
            (Finset.mem_compl.mp ((Finset.ext_iff.mp (hu_spec u).2 _).mpr hmem))
              (Finset.mem_image.mpr ⟨eIc.symm y, Finset.mem_univ _, rfl⟩)⟩
        Equiv.Perm.ofSubtype (Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr
          ⟨fun _ _ h => eIc.symm.injective ((hu_spec u).1.2 (congrArg Subtype.val h)), rfl⟩))
      let toPermV (v : { v // bC v = some S }) : Equiv.Perm (Fin d) :=
        let f : { y : Fin d // y ∈ S } → { y : Fin d // y ∈ S } := fun y =>
          ⟨(v.1 (eI.symm y)).2, (Finset.ext_iff.mp (hv_spec v).2 _).mp
            (Finset.mem_image.mpr ⟨eI.symm y, Finset.mem_univ _, rfl⟩)⟩
        Equiv.Perm.ofSubtype (Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr
          ⟨fun _ _ h => eI.symm.injective ((hv_spec v).1.2 (congrArg Subtype.val h)), rfl⟩))
      have hentry : ∀ (u : { u // bR u = some S }) (v : { v // bC v = some S }),
          partDerivMat (weightPermPoly F d ε) I u.1 v.1 =
            (epsSign ε (Equiv.Perm.sign (toPermU u)) * epsSign ε (Equiv.Perm.sign σ₀)) *
              epsSign ε (Equiv.Perm.sign (toPermV v)) := by
        intro u v; let σ : Equiv.Perm (Fin d) := toPermU u * toPermV v * σ₀
        have hσ_eq : interleave I u.1 v.1 = fun i => (i, σ i) := funext fun i => by
          by_cases hi : i ∈ I
          · simp only [interleave, hi, ↓reduceDIte, σ, Equiv.Perm.mul_apply]
            have hU : toPermU u (v.1 ⟨i, hi⟩).2 = (v.1 ⟨i, hi⟩).2 :=
              Equiv.Perm.ofSubtype_apply_of_not_mem _ (not_not.mpr ((Finset.ext_iff.mp (hv_spec v).2 _).mp
                (Finset.mem_image.mpr ⟨⟨i, hi⟩, Finset.mem_univ _, rfl⟩)))
            rw [show σ₀ i = (eI ⟨i, hi⟩).1 by simp [σ₀, hi],
              show toPermV v (eI ⟨i, hi⟩).1 = (v.1 ⟨i, hi⟩).2 by
                simp [toPermV, Equiv.Perm.ofSubtype_apply_of_mem, (eI ⟨i, hi⟩).2], hU]
            exact Prod.ext ((hv_spec v).1.1 ⟨i, hi⟩) rfl
          · simp only [interleave, hi, ↓reduceDIte, σ, Equiv.Perm.mul_apply]
            have hV : toPermV v (eIc ⟨i, hi⟩).1 = (eIc ⟨i, hi⟩).1 :=
              Equiv.Perm.ofSubtype_apply_of_not_mem _ (eIc ⟨i, hi⟩).2
            rw [show σ₀ i = (eIc ⟨i, hi⟩).1 by simp [σ₀, hi], hV,
              show toPermU u (eIc ⟨i, hi⟩).1 = (u.1 ⟨i, hi⟩).2 by
                simp [toPermU, Equiv.Perm.ofSubtype_apply_of_mem, (eIc ⟨i, hi⟩).2]]
            exact Prod.ext ((hu_spec u).1.1 ⟨i, hi⟩) rfl
        have hex : ∃ τ : Equiv.Perm (Fin d), interleave I u.1 v.1 = fun i => (i, τ i) := ⟨σ, hσ_eq⟩
        have huniq : Classical.choose hex = σ := Equiv.ext fun i =>
          congrArg Prod.snd ((congrFun (Classical.choose_spec hex) i).symm.trans (congrFun hσ_eq i))
        dsimp only [partDerivMat, Matrix.of_apply, weightPermPoly]; simp only [hex, ↓reduceDIte, huniq]
        change epsSign ε (Equiv.Perm.sign (toPermU u * toPermV v * σ₀)) = _
        rw [map_mul, map_mul, epsSign_mul hε, epsSign_mul hε]; ring
      apply le_antisymm
      · rw [show (partDerivMat (weightPermPoly F d ε) I).submatrix
            (fun u : { u // bR u = some S } => u.1) (fun v : { v // bC v = some S } => v.1) =
            Matrix.of fun u v => (epsSign ε (Equiv.Perm.sign (toPermU u)) * epsSign ε (Equiv.Perm.sign σ₀)) *
              epsSign ε (Equiv.Perm.sign (toPermV v)) from by ext u v; exact hentry u v]
        exact matrix_rank_outer_le_one _ _
      · let u₀ : { u // bR u = some S } := ⟨fun i => (i.1, (eIc i).1), by
          have hv : validRow (fun i => (i.1, (eIc i).1)) := ⟨fun _ => rfl, fun _ _ h => eIc.injective (Subtype.ext h)⟩
          simp only [bR, hv, ↓reduceIte, Option.some.injEq]; ext y
          simp only [Finset.mem_compl, Finset.mem_image, Finset.mem_univ, true_and]
          exact ⟨fun h => by by_contra hy; exact h ⟨eIc.symm ⟨y, hy⟩, by simp⟩,
            fun hy ⟨i, hi⟩ => (eIc i).2 (hi ▸ hy)⟩⟩
        let v₀ : { v // bC v = some S } := ⟨fun i => (i.1, (eI i).1), by
          have hv : validCol (fun i => (i.1, (eI i).1)) := ⟨fun _ => rfl, fun _ _ h => eI.injective (Subtype.ext h)⟩
          simp only [bC, hv, ↓reduceIte, Option.some.injEq]; ext y
          simp only [Finset.mem_image, Finset.mem_univ, true_and]
          exact ⟨fun ⟨i, hi⟩ => hi ▸ (eI i).2, fun hy => ⟨eI.symm ⟨y, hy⟩, by simp⟩⟩⟩
        refine matrix_rank_pos_of_ne_zero (u := u₀) (v := v₀) ?_
        rw [Matrix.submatrix_apply, hentry u₀ v₀]
        have hε_nz : ∀ x : ℤˣ, epsSign ε x ≠ 0 := fun x => by
          unfold epsSign; split_ifs
          · exact one_ne_zero
          · intro h0; rw [h0, mul_zero] at hε; exact zero_ne_one hε
        exact mul_ne_zero (mul_ne_zero (hε_nz _) (hε_nz _)) (hε_nz _)
    · simp only [hcard, ↓reduceIte]
      have _ : IsEmpty { v // bC v = some S } := ⟨fun v => by
        have hv2 := v.2; by_cases hv : validCol v.1
        · simp only [bC, hv, ↓reduceIte, Option.some.injEq] at hv2
          have hc := congrArg Finset.card hv2
          rw [Finset.card_image_of_injective _ hv.2, Finset.card_univ, Fintype.card_coe] at hc
          exact hcard hc.symm
        · simp only [bC, hv, ↓reduceIte] at hv2; exact Option.some_ne_none _ hv2.symm⟩
      have hle := Matrix.rank_le_card_width ((partDerivMat (weightPermPoly F d ε) I).submatrix
        (fun u : { u // bR u = some S } => u.1) (fun v : { v // bC v = some S } => v.1))
      rw [Fintype.card_eq_zero] at hle; exact Nat.eq_zero_of_le_zero hle
  simp_rw [hblk]; rw [Finset.sum_boole, Nat.cast_id]
  rw [show Finset.univ.filter (fun S : Finset (Fin d) => S.card = I.card) =
      Finset.powersetCard I.card (Finset.univ : Finset (Fin d)) by ext S; simp [Finset.mem_powersetCard],
    Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- Left-comb parse shape with `d + 1` leaves (ABP evaluation order). -/
def leftComb : Nat → ParseShape
  | 0 => .leaf
  | d + 1 => .node (leftComb d) .leaf

/-- Degree of `leftComb d` is `d + 1`. -/
@[simp] theorem leftComb_deg : ∀ d : Nat, (leftComb d).deg = d + 1
  | 0 => rfl
  | d + 1 => by simp [leftComb, ParseShape.deg, leftComb_deg d]

private theorem shapeOcc_leftDeg_inj :
    ∀ {s s₀ : ParseShape} {r₁ r₂ : TopShapeCtxt},
      r₁.plug s₀ = s → r₂.plug s₀ = s → r₁.leftDeg = r₂.leftDeg → r₁ = r₂
  | .leaf, _, r₁, r₂, h1, h2, _ => by cases r₁ <;> cases r₂ <;> simp [TopShapeCtxt.plug] at h1 h2 ⊢
  | .node _ _, s₀, r₁, r₂, h1, h2, hld => by
      cases r₁ with
      | hole =>
          cases r₂ with
          | hole => rfl
          | left c₂ r' =>
              have h2d := congrArg ParseShape.deg h2; have := c₂.plug_deg s₀; have := r'.one_le_deg
              dsimp only [TopShapeCtxt.plug] at h1; rw [← h1] at h2d
              simp [TopShapeCtxt.plug, ParseShape.deg] at h2d; omega
          | right l' c₂ =>
              have h2d := congrArg ParseShape.deg h2; have := c₂.plug_deg s₀; have := l'.one_le_deg
              dsimp only [TopShapeCtxt.plug] at h1; rw [← h1] at h2d
              simp [TopShapeCtxt.plug, ParseShape.deg] at h2d; omega
      | left c₁ r₁' =>
          cases r₂ with
          | hole =>
              have h1d := congrArg ParseShape.deg h1; have := c₁.plug_deg s₀; have := r₁'.one_le_deg
              dsimp only [TopShapeCtxt.plug] at h2; rw [← h2] at h1d
              simp [TopShapeCtxt.plug, ParseShape.deg] at h1d; omega
          | left c₂ r₂' =>
              have hp1 := ParseShape.node.inj h1; have hp2 := ParseShape.node.inj h2
              rw [shapeOcc_leftDeg_inj hp1.1 hp2.1 hld, hp1.2, hp2.2]
          | right l₂' c₂ =>
              have hp1 := ParseShape.node.inj h1; have hp2 := ParseShape.node.inj h2
              have := c₁.plug_deg s₀; rw [hp1.1] at this; have := s₀.one_le_deg
              simp only [TopShapeCtxt.leftDeg] at hld; rw [hp2.1] at hld; omega
      | right l₁' c₁ =>
          cases r₂ with
          | hole =>
              have h1d := congrArg ParseShape.deg h1; have := c₁.plug_deg s₀; have := l₁'.one_le_deg
              dsimp only [TopShapeCtxt.plug] at h2; rw [← h2] at h1d
              simp [TopShapeCtxt.plug, ParseShape.deg] at h1d; omega
          | left c₂ r₂' =>
              have hp1 := ParseShape.node.inj h1; have hp2 := ParseShape.node.inj h2
              have := c₂.plug_deg s₀; rw [hp2.1] at this; have := s₀.one_le_deg
              simp only [TopShapeCtxt.leftDeg] at hld; rw [hp1.1] at hld; omega
          | right l₂' c₂ =>
              have hp1 := ParseShape.node.inj h1; have hp2 := ParseShape.node.inj h2
              simp only [TopShapeCtxt.leftDeg] at hld; rw [hp1.1, hp2.1] at hld
              rw [hp1.1, hp2.1, shapeOcc_leftDeg_inj hp1.2 hp2.2 (by omega)]

/-- Binomial unimodality: for `d / 3 ≤ k ≤ 2 * d / 3`, `Nat.choose d (d / 3) ≤ Nat.choose d k`. -/
theorem choose_div3_le {d k : Nat} (hlo : d / 3 ≤ k) (hhi : k ≤ 2 * d / 3) :
    Nat.choose d (d / 3) ≤ Nat.choose d k := by
  have hmono : ∀ a b : Nat, a ≤ b → b ≤ d / 2 → Nat.choose d a ≤ Nat.choose d b := fun a b hab hbd => by
    induction b with
    | zero => rw [Nat.le_zero.mp hab]
    | succ b ih =>
        by_cases h : a = b + 1
        · rw [h]
        · have hle : Nat.choose d b * (b + 1) ≤ Nat.choose d b * (d - b) := Nat.mul_le_mul_left _ (by omega)
          rw [← Nat.choose_succ_right_eq d b] at hle
          exact (ih (by omega) (by omega)).trans (Nat.le_of_mul_le_mul_right hle (Nat.succ_pos b))
  by_cases hhalf : k ≤ d / 2
  · exact hmono (d / 3) k hlo hhalf
  · rw [← Nat.choose_symm (by omega : k ≤ d)]; exact hmono (d / 3) (d - k) (by omega) (by omega)

/-- **FLOS '20 Corollary 11 (`flos20_cor11_upt_perm_exact`):**
Over every field `F`, for any parse shape `s`, the exact smallest UPT circuit with shape `s`
computing `permPoly F s.deg` has size `∑ p ∈ shapeNodeSet s, Nat.choose s.deg p.2.deg`. -/
theorem flos20_cor11_upt_perm_exact (F : Type*) [Field F] (s : ParseShape) :
    minNonAssocCircuitSize F (liftToShape s (permPoly F s.deg)) =
      ∑ p ∈ shapeNodeSet s, Nat.choose s.deg p.2.deg := by
  classical
  rw [flos20_thm10_upt_exact F s (permPoly F s.deg)]
  have hstack : ∀ s₀ ∈ subshapes s, (subshapeStackMat s s₀ (permPoly F s.deg)).rank =
      ((shapeNodeSet s).filter fun p => p.2 = s₀).card * Nat.choose s.deg s₀.deg := by
    intro s₀ _
    let X := Fin s.deg × Fin s.deg
    let bR : (Σ r : { r : TopShapeCtxt // r.plug s₀ = s },
        (Fin r.1.leftDeg → X) × (Fin r.1.rightDeg → X)) →
        Option { r : TopShapeCtxt // r.plug s₀ = s } := fun p => some p.1
    let bC : (Fin s₀.deg → X) → Option { r : TopShapeCtxt // r.plug s₀ = s } := fun wM =>
      if h : ∃ r : { r : TopShapeCtxt // r.plug s₀ = s },
          (wM ⟨0, s₀.one_le_deg⟩).1.val = r.1.leftDeg then some (Classical.choose h) else none
    have hdiag : ∀ row wM, bR row ≠ bC wM → subshapeStackMat s s₀ (permPoly F s.deg) row wM = 0 := by
      intro row wM hne; dsimp only [subshapeStackMat, Matrix.of_apply, permPoly, weightPermPoly]
      by_cases hσ : ∃ σ : Equiv.Perm (Fin s.deg),
          (fun i => concat3Word row.1.1 s₀ row.2.1 wM row.2.2 ⟨i.val, by rw [row.1.2]; exact i.isLt⟩) =
            fun i => (i, σ i)
      · exfalso; obtain ⟨σ, hσ⟩ := hσ
        have hlt : row.1.1.leftDeg < s.deg := by
          have := row.1.1.plug_deg s₀; rw [row.1.2] at this; have := s₀.one_le_deg; omega
        have hfst := congrArg Prod.fst (congrFun hσ ⟨row.1.1.leftDeg, hlt⟩)
        simp only [concat3Word, Nat.lt_irrefl, ↓reduceDIte,
          show row.1.1.leftDeg < row.1.1.leftDeg + s₀.deg from by have := s₀.one_le_deg; omega, Nat.sub_self] at hfst
        have hex : ∃ r : { r : TopShapeCtxt // r.plug s₀ = s },
            (wM ⟨0, s₀.one_le_deg⟩).1.val = r.1.leftDeg := ⟨row.1, congrArg Fin.val hfst⟩
        have huniq : Classical.choose hex = row.1 := Subtype.ext (shapeOcc_leftDeg_inj (Classical.choose hex).2
          row.1.2 ((Classical.choose_spec hex).symm.trans (congrArg Fin.val hfst)))
        apply hne; simp only [bR, bC, hex, ↓reduceDIte, huniq]
      · simp only [hσ, ↓reduceDIte]
    rw [matrix_rank_block_diag _ bR bC hdiag, Fintype.sum_option]
    have hnone : ((subshapeStackMat s s₀ (permPoly F s.deg)).submatrix
        (fun x : { p // bR p = none } => x.1) (fun y : { w // bC w = none } => y.1)).rank = 0 := by
      have _ : IsEmpty { p // bR p = none } := ⟨fun p => Option.some_ne_none _ p.2⟩
      have hle := Matrix.rank_le_card_height ((subshapeStackMat s s₀ (permPoly F s.deg)).submatrix
        (fun x : { p // bR p = none } => x.1) (fun y : { w // bC w = none } => y.1))
      rw [Fintype.card_eq_zero] at hle; exact Nat.eq_zero_of_le_zero hle
    rw [hnone, zero_add]
    have hocc : ∀ r : { r : TopShapeCtxt // r.plug s₀ = s }, ((subshapeStackMat s s₀ (permPoly F s.deg)).submatrix
        (fun x : { p // bR p = some r } => x.1) (fun y : { w // bC w = some r } => y.1)).rank =
        Nat.choose s.deg s₀.deg := by
      intro r; let I := nodeInterval s.deg r.1 s₀
      have hIcard : I.card = s₀.deg := by have := nodeInterval_card r.1 s₀; rwa [r.2] at this
      let M_r : Matrix ((Fin r.1.leftDeg → X) × (Fin r.1.rightDeg → X)) (Fin s₀.deg → X) F :=
        Matrix.of fun p wM => permPoly F s.deg (fun i =>
          concat3Word r.1 s₀ p.1 wM p.2 ⟨i.val, by rw [r.2]; exact i.isLt⟩)
      let eRow : ((Fin r.1.leftDeg → X) × (Fin r.1.rightDeg → X)) ≃
          { p : (Σ r' : { r' : TopShapeCtxt // r'.plug s₀ = s },
              (Fin r'.1.leftDeg → X) × (Fin r'.1.rightDeg → X)) // bR p = some r } :=
        { toFun := fun p => ⟨⟨r, p⟩, rfl⟩
          invFun := fun p => (Option.some.inj p.2) ▸ p.1.2
          left_inv := fun _ => rfl
          right_inv := fun ⟨⟨r', _⟩, hp⟩ => by have hr' : r' = r := Option.some.inj hp; subst hr'; rfl }
      rw [← matrix_rank_submatrix_equiv _ eRow (Equiv.refl _),
        show ((subshapeStackMat s s₀ (permPoly F s.deg)).submatrix
            (fun x : { p // bR p = some r } => x.1) (fun y : { w // bC w = some r } => y.1)).submatrix
              eRow (Equiv.refl _) = M_r.submatrix id (fun y : { w // bC w = some r } => y.1) from rfl,
        matrix_rank_restrict_nonzero_cols M_r (fun w => bC w = some r)
          (fun p w hw => hdiag ⟨r, p⟩ w fun heq => hw heq.symm)]
      let eL : { i : Fin s.deg // i ∉ I } ≃ Fin r.1.leftDeg ⊕ Fin r.1.rightDeg :=
        { toFun := fun i => if h1 : i.1.val < r.1.leftDeg then Sum.inl ⟨i.1.val, h1⟩
            else Sum.inr ⟨i.1.val - (r.1.leftDeg + s₀.deg), by
              have hi2 := i.2; simp only [I, nodeInterval, Finset.mem_filter, Finset.mem_univ, true_and,
                not_and, not_lt] at hi2
              have := hi2 (Nat.le_of_not_lt h1); have := r.1.plug_deg s₀; rw [r.2] at this; omega⟩
          invFun := fun s' => match s' with
            | Sum.inl j => ⟨⟨j.val, by have := r.1.plug_deg s₀; rw [r.2] at this; omega⟩, by
                simp only [I, nodeInterval, Finset.mem_filter, Finset.mem_univ, true_and, not_and]; omega⟩
            | Sum.inr j => ⟨⟨r.1.leftDeg + s₀.deg + j.val, by have := r.1.plug_deg s₀; rw [r.2] at this; omega⟩,
                by simp only [I, nodeInterval, Finset.mem_filter, Finset.mem_univ, true_and, not_and]; omega⟩
          left_inv := fun ⟨i, hi⟩ => by
            dsimp only; split_ifs with h1
            · rfl
            · apply Subtype.ext; apply Fin.ext
              simp only [I, nodeInterval, Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_lt] at hi
              have := hi (Nat.le_of_not_lt h1); dsimp only; omega
          right_inv := fun s' => by cases s' with
            | inl j => simp [j.isLt]
            | inr j => simp [show ¬ (r.1.leftDeg + s₀.deg + j.val < r.1.leftDeg) by omega] }
      let eM : { i : Fin s.deg // i ∈ I } ≃ Fin s₀.deg :=
        { toFun := fun i => ⟨i.1.val - r.1.leftDeg, by
            have hi := i.2; simp only [I, nodeInterval, Finset.mem_filter, Finset.mem_univ, true_and] at hi; omega⟩
          invFun := fun j => ⟨⟨r.1.leftDeg + j.val, by have := r.1.plug_deg s₀; rw [r.2] at this; omega⟩, by
            simp only [I, nodeInterval, Finset.mem_filter, Finset.mem_univ, true_and]; omega⟩
          left_inv := fun ⟨i, hi⟩ => by
            apply Subtype.ext; apply Fin.ext
            simp only [I, nodeInterval, Finset.mem_filter, Finset.mem_univ, true_and] at hi; dsimp only; omega
          right_inv := fun _ => Fin.ext (by simp) }
      let eRows : ((Fin r.1.leftDeg → X) × (Fin r.1.rightDeg → X)) ≃ ({ i : Fin s.deg // i ∉ I } → X) :=
        { toFun := fun p i => match eL i with | Sum.inl j => p.1 j | Sum.inr j => p.2 j
          invFun := fun u => (fun j => u (eL.symm (Sum.inl j)), fun j => u (eL.symm (Sum.inr j)))
          left_inv := fun _ => Prod.ext (funext fun _ => by simp) (funext fun _ => by simp)
          right_inv := fun u => funext fun i => by
            dsimp only; cases h : eL i with
            | inl j => exact congrArg u (by rw [← h, Equiv.symm_apply_apply])
            | inr j => exact congrArg u (by rw [← h, Equiv.symm_apply_apply]) }
      let eCols : (Fin s₀.deg → X) ≃ ({ i : Fin s.deg // i ∈ I } → X) := Equiv.arrowCongr eM.symm (Equiv.refl X)
      have hMr : M_r = (partDerivMat (permPoly F s.deg) I).submatrix eRows eCols := by
        ext p wM; simp only [M_r, Matrix.submatrix_apply, partDerivMat, Matrix.of_apply]
        congr 1; funext i; by_cases hi : i ∈ I
        · have hi' : r.1.leftDeg ≤ i.val ∧ i.val < r.1.leftDeg + s₀.deg := by simpa [I, nodeInterval] using hi
          simp [interleave, hi, concat3Word, show ¬ (i.val < r.1.leftDeg) by omega, hi'.2, eCols, eM]
        · simp only [interleave, hi, ↓reduceDIte, eRows, eL, concat3Word]
          by_cases h1 : i.val < r.1.leftDeg
          · simp [h1]
          · simp only [I, nodeInterval, Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_lt] at hi
            have := hi (Nat.le_of_not_lt h1); simp [h1, show ¬ (i.val < r.1.leftDeg + s₀.deg) by omega]
      rw [hMr, matrix_rank_submatrix_equiv _ eRows eCols, permPoly,
        partDerivMat_weightPerm_rank_eq F (one_mul 1) I, hIcard]
    simp_rw [hocc]; rw [Finset.sum_const, smul_eq_mul, Finset.card_univ]; congr 1
    have hinj : Function.Injective (fun r : { r : TopShapeCtxt // r.plug s₀ = s } => (r.1, s₀)) :=
      fun _ _ h => Subtype.ext (Prod.mk.inj h).1
    rw [← Finset.card_univ, ← Finset.card_image_of_injective Finset.univ hinj]; congr 1; ext ⟨r, s'⟩
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter, mem_shapeNodeSet_iff, Prod.mk.injEq]
    exact ⟨fun ⟨a, hr, hs⟩ => ⟨hr ▸ hs ▸ a.2, hs.symm⟩, fun ⟨hp, hs⟩ => ⟨⟨r, hs ▸ hp⟩, rfl, hs.symm⟩⟩
  rw [Finset.sum_congr rfl hstack, ← Finset.sum_fiberwise_of_maps_to (s := shapeNodeSet s) (t := subshapes s)
    (g := Prod.snd) (fun p hp => Finset.mem_image.mpr ⟨p, hp, rfl⟩) (f := fun p => Nat.choose s.deg p.2.deg)]
  congr 1; funext s₀
  rw [Finset.sum_congr rfl (fun p hp => by rw [(Finset.mem_filter.mp hp).2]), Finset.sum_const, smul_eq_mul]

/-- **Corollary 11 Strict Lower Bound (`flos20_cor11_upt_perm_gt_choose_div3`):**
For every parse shape `s` with `2 ≤ s.deg`, the exact UPT Permanent size strictly exceeds
`Nat.choose s.deg (s.deg / 3)`. -/
theorem flos20_cor11_upt_perm_gt_choose_div3 (F : Type*) [Field F] (s : ParseShape)
    (hs : 2 ≤ s.deg) :
    Nat.choose s.deg (s.deg / 3) < minNonAssocCircuitSize F (liftToShape s (permPoly F s.deg)) := by
  rw [flos20_cor11_upt_perm_exact F s]
  obtain ⟨c, S, hplug, hlo, hhi⟩ := parseShape_balanced_subtree s hs
  let r := shapeCtxtToTop c
  have hrplug : r.plug S = s := (shapeCtxtToTop_plug c S).trans hplug
  have hmem_S : (r, S) ∈ shapeNodeSet s := mem_shapeNodeSet_iff.mpr hrplug
  have hmem_root : (.hole, s) ∈ shapeNodeSet s := mem_shapeNodeSet_iff.mpr rfl
  have hne : (r, S) ≠ (.hole, s) := by
    intro h
    have hSs : S = s := (Prod.mk.inj h).2
    rw [hSs] at hhi; omega
  have hsub : ({(r, S), (.hole, s)} : Finset _) ⊆ shapeNodeSet s := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have hle := Finset.sum_le_sum_of_subset (f := fun p : TopShapeCtxt × ParseShape =>
    Nat.choose s.deg p.2.deg) hsub
  rw [Finset.sum_pair hne] at hle
  dsimp only at hle
  rw [Nat.choose_self] at hle
  have hch : Nat.choose s.deg (s.deg / 3) ≤ Nat.choose s.deg S.deg :=
    choose_div3_le (Nat.le_of_lt hlo) hhi
  omega

/-- Auxiliary node-binomial sum over `shapeNodeSet s` for arbitrary ambient degree `N`. -/
private theorem shapeNodeSet_node_sum (N : Nat) (l r : ParseShape) :
    (∑ p ∈ shapeNodeSet (.node l r), Nat.choose N p.2.deg) =
      Nat.choose N (l.deg + r.deg) +
      (∑ p ∈ shapeNodeSet l, Nat.choose N p.2.deg) +
      (∑ p ∈ shapeNodeSet r, Nat.choose N p.2.deg) := by
  conv_lhs => unfold shapeNodeSet
  have hnot : (TopShapeCtxt.hole, ParseShape.node l r) ∉
      ((shapeNodeSet l).image (fun p => (TopShapeCtxt.left p.1 r, p.2)) ∪
       (shapeNodeSet r).image (fun p => (TopShapeCtxt.right l p.1, p.2))) := by
    simp
  have hdisj : Disjoint
      ((shapeNodeSet l).image (fun p => (TopShapeCtxt.left p.1 r, p.2)))
      ((shapeNodeSet r).image (fun p => (TopShapeCtxt.right l p.1, p.2))) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_image] at hx1 hx2
    rcases hx1 with ⟨_, _, rfl⟩; rcases hx2 with ⟨_, _, h⟩
    cases (Prod.mk.inj h).1
  rw [Finset.sum_insert hnot, Finset.sum_union hdisj,
    Finset.sum_image (fun a _ b _ h => Prod.ext (TopShapeCtxt.left.inj (Prod.mk.inj h).1).1 (Prod.mk.inj h).2),
    Finset.sum_image (fun a _ b _ h => Prod.ext (TopShapeCtxt.right.inj (Prod.mk.inj h).1).2 (Prod.mk.inj h).2)]
  simp [ParseShape.deg, Nat.add_assoc]

/-- **Repaired Corollary 11 Left-Comb Exact Formula (`flos20_cor11_leftComb_exact`):**
Over every field `F` and every `d ≥ 1`, the exact smallest UPT circuit with left-comb shape
`leftComb (d - 1)` computing `permPoly F d` has size `2 ^ d + d ^ 2 - d - 1`
(verifying `5` at `d = 2` and `13` at `d = 3`, correcting the paper's `2^d + d` typo). -/
theorem flos20_cor11_leftComb_exact (F : Type*) [Field F] (k : Nat) :
    minNonAssocCircuitSize F (liftToShape (leftComb k) (permPoly F (leftComb k).deg)) =
      2 ^ (k + 1) + (k + 1) ^ 2 - (k + 1) - 1 := by
  rw [flos20_cor11_upt_perm_exact F (leftComb k), leftComb_deg]
  have hgen : ∀ (N m : Nat),
      (∑ p ∈ shapeNodeSet (leftComb m), Nat.choose N p.2.deg) =
        (∑ j ∈ Finset.range (m + 1), Nat.choose N (j + 1)) + m * Nat.choose N 1 := by
    intro N m
    induction m with
    | zero => simp [leftComb, shapeNodeSet, ParseShape.deg]
    | succ m ih =>
        rw [leftComb, shapeNodeSet_node_sum, leftComb_deg, ih]
        simp only [shapeNodeSet, Finset.sum_singleton, ParseShape.deg, Finset.sum_range_succ]
        ring
  rw [hgen (k + 1) k]
  have hbinom : (∑ j ∈ Finset.range (k + 1), Nat.choose (k + 1) (j + 1)) + 1 = 2 ^ (k + 1) := by
    have hsum := Nat.sum_range_choose (k + 1)
    rw [Finset.sum_range_succ'] at hsum
    simpa [Nat.choose_zero_right] using hsum
  have h1 : Nat.choose (k + 1) 1 = k + 1 := Nat.choose_one_right (k + 1)
  have hpow : 1 ≤ 2 ^ (k + 1) := Nat.one_le_pow _ _ (by decide)
  have hsq : k + 1 ≤ (k + 1) ^ 2 := by nlinarith
  rw [h1]
  have hmul : k * (k + 1) + (k + 1) = (k + 1) ^ 2 := by ring
  omega

/-- Set of column (second) indices appearing at the leaves of a `LabelTree (Fin d × Fin d)`. -/
def LabelTree.colSet {d : Nat} : LabelTree (Fin d × Fin d) → Finset (Fin d)
  | .leaf p => {p.2}
  | .node l r => l.colSet ∪ r.colSet

/-- `LabelTree.colSet` is invariant under `CommTreeRel`. -/
theorem CommTreeRel.colSet_eq {d : Nat} {t₁ t₂ : LabelTree (Fin d × Fin d)}
    (h : CommTreeRel t₁ t₂) : t₁.colSet = t₂.colSet := by
  induction h with
  | leaf _ => rfl
  | node _ _ ihl ihr => simp [LabelTree.colSet, ihl, ihr]
  | swap _ _ ih1 ih2 => simp [LabelTree.colSet, ih1, ih2, Finset.union_comm]

/-- Column-index set of a commutative tree `CommTree (Fin d × Fin d)`. -/
def CommTree.colSet {d : Nat} : CommTree (Fin d × Fin d) → Finset (Fin d) :=
  Quotient.lift LabelTree.colSet fun _ _ h => h.colSet_eq

/-- Column-index set of non-hole leaves of a `LabelCtxt (Fin d × Fin d)`. -/
def LabelCtxt.colSet {d : Nat} : LabelCtxt (Fin d × Fin d) → Finset (Fin d)
  | .hole => ∅
  | .left c r => c.colSet ∪ r.colSet
  | .right l c => l.colSet ∪ c.colSet

/-- `LabelCtxt.colSet` is invariant under `CommCtxtRel`. -/
theorem CommCtxtRel.colSet_eq {d : Nat} {c₁ c₂ : LabelCtxt (Fin d × Fin d)}
    (h : CommCtxtRel c₁ c₂) : c₁.colSet = c₂.colSet := by
  induction h with
  | hole => rfl
  | ll _ hr ih => simp [LabelCtxt.colSet, ih, hr.colSet_eq]
  | lr _ hr ih => simp [LabelCtxt.colSet, ih, hr.colSet_eq, Finset.union_comm]
  | rl hl _ ih => simp [LabelCtxt.colSet, ih, hl.colSet_eq, Finset.union_comm]
  | rr hl _ ih => simp [LabelCtxt.colSet, ih, hl.colSet_eq]

/-- Column-index set of a commutative context `CommCtxt (Fin d × Fin d)`. -/
def CommCtxt.colSet {d : Nat} : CommCtxt (Fin d × Fin d) → Finset (Fin d) :=
  Quotient.lift LabelCtxt.colSet fun _ _ h => h.colSet_eq

/-- Plugging unions `colSet`. -/
theorem LabelCtxt.plug_colSet {d : Nat} (c : LabelCtxt (Fin d × Fin d))
    (t : LabelTree (Fin d × Fin d)) : (c.plug t).colSet = c.colSet ∪ t.colSet := by
  induction c with
  | hole => simp [LabelCtxt.plug, LabelCtxt.colSet]
  | left c r ih => simp [LabelCtxt.plug, LabelTree.colSet, LabelCtxt.colSet, ih,
      Finset.union_assoc, Finset.union_left_comm, Finset.union_comm]
  | right l c ih => simp [LabelCtxt.plug, LabelTree.colSet, LabelCtxt.colSet, ih,
      Finset.union_assoc]

/-- Predicate that a tree `t : LabelTree (Fin d × Fin d)` is a permutation tree for `σ`: degree `d`,
all `d` rows distinct, and every leaf `(i, j)` satisfies `j = σ i`. -/
def IsPermTreeFor {d : Nat} (σ : Equiv.Perm (Fin d)) (t : LabelTree (Fin d × Fin d)) : Prop :=
  t.deg = d ∧ t.partSet = Finset.univ ∧ ∀ p ∈ t.yield, p.2 = σ p.1

/-- Every subtree of a `σ`-permutation tree satisfies `t'.colSet = t'.partSet.image σ` and
`t'.partSet.card = t'.deg`. -/
private theorem isPermTreeFor_subtree {d : Nat} {σ : Equiv.Perm (Fin d)}
    {c : LabelCtxt (Fin d × Fin d)} {t : LabelTree (Fin d × Fin d)} (h : IsPermTreeFor σ (c.plug t)) :
    t.partSet.card = t.deg ∧ c.partSet = t.partSetᶜ ∧ c.colSet = t.colSetᶜ ∧ t.colSet = t.partSet.image σ := by
  have hle_t : ∀ s : LabelTree (Fin d × Fin d), s.partSet.card ≤ s.deg := fun s => by
    induction s with
    | leaf _ => simp [LabelTree.partSet, LabelTree.deg]
    | node _ _ ihl ihr => exact (Finset.card_union_le _ _).trans (Nat.add_le_add ihl ihr)
  have hle_c : ∀ c' : LabelCtxt (Fin d × Fin d), c'.partSet.card + 1 ≤ c'.deg := fun c' => by
    induction c' with
    | hole => simp [LabelCtxt.partSet, LabelCtxt.deg]
    | left c' r ih =>
        simp only [LabelCtxt.partSet, LabelCtxt.deg]
        have := Finset.card_union_le c'.partSet r.partSet; have := hle_t r; omega
    | right l c' ih =>
        simp only [LabelCtxt.partSet, LabelCtxt.deg]
        have := Finset.card_union_le l.partSet c'.partSet; have := hle_t l; omega
  have hcol_img : ∀ (s : LabelTree (Fin d × Fin d)),
      (∀ p ∈ s.yield, p.2 = σ p.1) → s.colSet = s.partSet.image σ := fun s hs => by
    induction s with
    | leaf p => simp [LabelTree.colSet, LabelTree.partSet, hs p (by simp [LabelTree.yield])]
    | node l r ihl ihr =>
        simp only [LabelTree.colSet, LabelTree.partSet, Finset.image_union]
        rw [ihl (fun p hp => hs p (by simp [LabelTree.yield, hp])),
            ihr (fun p hp => hs p (by simp [LabelTree.yield, hp]))]
  have hcol_c : ∀ (c' : LabelCtxt (Fin d × Fin d)), (∀ p ∈ c'.leftYield, p.2 = σ p.1) →
      (∀ p ∈ c'.rightYield, p.2 = σ p.1) → c'.colSet = c'.partSet.image σ := fun c' => by
    induction c' with
    | hole => intro _ _; simp [LabelCtxt.colSet, LabelCtxt.partSet]
    | left c' r ih =>
        intro hL hR; simp only [LabelCtxt.colSet, LabelCtxt.partSet, Finset.image_union]
        rw [ih hL (fun p hp => hR p (by simp [LabelCtxt.rightYield, hp])),
            hcol_img r (fun p hp => hR p (by simp [LabelCtxt.rightYield, hp]))]
    | right l c' ih =>
        intro hL hR; simp only [LabelCtxt.colSet, LabelCtxt.partSet, Finset.image_union]
        rw [hcol_img l (fun p hp => hL p (by simp [LabelCtxt.leftYield, hp])),
            ih (fun p hp => hL p (by simp [LabelCtxt.leftYield, hp])) hR]
  have hpd := c.plug_deg t; have hct_union : c.partSet ∪ t.partSet = Finset.univ := by rw [← c.plug_partSet, h.2.1]
  have hcard_sum : (c.partSet ∪ t.partSet).card = d := by rw [hct_union, Finset.card_univ, Fintype.card_fin]
  have := hle_t t; have := hle_c c; have := Finset.card_union_add_card_inter c.partSet t.partSet; have := h.1
  have hdisj : Disjoint c.partSet t.partSet := by rw [Finset.disjoint_iff_inter_eq_empty, ← Finset.card_eq_zero]; omega
  have hcpart : c.partSet = t.partSetᶜ := by
    ext x; simp only [Finset.mem_compl]
    exact ⟨fun hxc hxt => Finset.disjoint_left.mp hdisj hxc hxt,
      fun hnt => (Finset.mem_union.mp (hct_union ▸ Finset.mem_univ x)).resolve_right hnt⟩
  have htc : t.colSet = t.partSet.image σ := hcol_img t fun p hp => h.2.2 p (by rw [c.plug_yield]; simp [hp])
  have hcc : c.colSet = c.partSet.image σ := hcol_c c (fun p hp => h.2.2 p (by rw [c.plug_yield]; simp [hp]))
    (fun p hp => h.2.2 p (by rw [c.plug_yield]; simp [hp]))
  refine ⟨by omega, hcpart, ?_, htc⟩
  rw [hcc, hcpart, htc]; ext y; simp only [Finset.mem_image, Finset.mem_compl]
  exact ⟨fun ⟨x, hx, hxy⟩ ⟨x', hx', hxx'⟩ => hx (σ.injective (hxy.trans hxx'.symm) ▸ hx'),
    fun hy => ⟨σ.symm y, fun hm => hy ⟨σ.symm y, hm, σ.apply_symm_apply y⟩, σ.apply_symm_apply y⟩⟩

/-- Extract a balanced subtree decomposition `(c, t')` of `t` with `t.deg / 3 < t'.deg ≤ 2 * t.deg / 3`. -/
private theorem labelTree_balanced_subtree {X : Type} (t : LabelTree X) (ht : 2 ≤ t.deg) :
    ∃ (c : LabelCtxt X) (t' : LabelTree X),
      c.plug t' = t ∧ t.deg / 3 < t'.deg ∧ t'.deg ≤ 2 * t.deg / 3 := by
  obtain ⟨sc, S, hplug, hlo, hhi⟩ := parseShape_balanced_subtree t.shape (by rw [t.shape_deg]; exact ht)
  let r := shapeCtxtToTop sc
  have hrplug : r.plug S = t.shape := (shapeCtxtToTop_plug sc S).trans hplug
  have hdeg_r := r.plug_deg S; rw [hrplug, t.shape_deg] at hdeg_r
  let c : LabelCtxt X := fillCtxt r
    (fun i => t.word ⟨i.val, by omega⟩)
    (fun j => t.word ⟨r.leftDeg + S.deg + j.val, by omega⟩)
  let t' : LabelTree X := fillShape S (fun i => t.word ⟨r.leftDeg + i.val, by omega⟩)
  refine ⟨c, t', ?_, ?_, ?_⟩
  · apply LabelTree.eq_of_shape_yield
    · simp [c, t', LabelCtxt.plug_shape, fillCtxt_shape, fillShape_shape, hrplug]
    · rw [LabelCtxt.plug_yield, fillCtxt_leftYield, fillShape_yield, fillCtxt_rightYield,
        ← t.ofFn_word]
      apply List.ext_getElem
      · simp only [List.length_append, List.length_ofFn, hdeg_r]
      · intro i hi1 hi2
        rw [List.length_ofFn] at hi2
        simp only [List.getElem_append, List.length_append, List.length_ofFn, List.getElem_ofFn]
        split_ifs
        · rfl
        · congr 1; apply Fin.ext; dsimp only; omega
        · congr 1; apply Fin.ext; dsimp only; omega
  · simpa [t', fillShape_deg, t.shape_deg] using hlo
  · simpa [t', fillShape_deg, t.shape_deg] using hhi

/-- Counting permutations mapping `A` onto `S`: if `A.card = S.card`, at most `A.card! * (d - A.card)!`
permutations satisfy `A.image σ = S`. -/
private theorem card_perm_image_eq {d : Nat} (A S : Finset (Fin d)) (hAS : A.card = S.card) :
    (Finset.univ.filter fun σ : Equiv.Perm (Fin d) => A.image σ = S).card ≤
      A.card.factorial * (d - A.card).factorial := by
  classical
  let f : { σ : Equiv.Perm (Fin d) // A.image σ = S } →
      ({ i : Fin d // i ∈ A } ≃ { j : Fin d // j ∈ S }) ×
      ({ i : Fin d // i ∉ A } ≃ { j : Fin d // j ∉ S }) := fun σ =>
    ({ toFun := fun i => ⟨σ.1 i.1, (Finset.ext_iff.mp σ.2 _).mp (Finset.mem_image_of_mem _ i.2)⟩
       invFun := fun j => ⟨σ.1.symm j.1, by
         have hj : j.1 ∈ A.image σ.1 := (Finset.ext_iff.mp σ.2 _).mpr j.2
         obtain ⟨x, hx, hxj⟩ := Finset.mem_image.mp hj
         exact (σ.1.symm_apply_eq.mpr hxj.symm) ▸ hx⟩
       left_inv := fun i => Subtype.ext (σ.1.symm_apply_apply i.1)
       right_inv := fun j => Subtype.ext (σ.1.apply_symm_apply j.1) },
     { toFun := fun i => ⟨σ.1 i.1, fun hm => by
         have hj : σ.1 i.1 ∈ A.image σ.1 := (Finset.ext_iff.mp σ.2 _).mpr hm
         obtain ⟨x, hx, hxe⟩ := Finset.mem_image.mp hj
         exact i.2 (σ.1.injective hxe ▸ hx)⟩
       invFun := fun j => ⟨σ.1.symm j.1, fun hm =>
         j.2 ((Finset.ext_iff.mp σ.2 _).mp
           (Finset.mem_image.mpr ⟨σ.1.symm j.1, hm, σ.1.apply_symm_apply j.1⟩))⟩
       left_inv := fun i => Subtype.ext (σ.1.symm_apply_apply i.1)
       right_inv := fun j => Subtype.ext (σ.1.apply_symm_apply j.1) })
  have hinj : Function.Injective f := by
    intro a b hab
    apply Subtype.ext; apply Equiv.ext; intro i
    by_cases hi : i ∈ A
    · exact congrArg Subtype.val (Equiv.congr_fun (Prod.mk.inj hab).1 ⟨i, hi⟩)
    · exact congrArg Subtype.val (Equiv.congr_fun (Prod.mk.inj hab).2 ⟨i, hi⟩)
  have hle := Fintype.card_le_of_injective f hinj
  rw [Fintype.card_prod] at hle
  have h1 : Fintype.card ({ i : Fin d // i ∈ A } ≃ { j : Fin d // j ∈ S }) = A.card.factorial := by
    have e : { j : Fin d // j ∈ S } ≃ { i : Fin d // i ∈ A } :=
      Fintype.equivOfCardEq (by simp [hAS])
    rw [Fintype.card_congr (Equiv.equivCongr (Equiv.refl _) e), Fintype.card_perm, Fintype.card_coe]
  have h2 : Fintype.card ({ i : Fin d // i ∉ A } ≃ { j : Fin d // j ∉ S }) = (d - A.card).factorial := by
    have hc1 : Fintype.card { i : Fin d // i ∉ A } = d - A.card := by
      rw [Fintype.card_subtype_compl, Fintype.card_coe, Fintype.card_fin]
    have hc2 : Fintype.card { j : Fin d // j ∉ S } = d - A.card := by
      rw [Fintype.card_subtype_compl, Fintype.card_coe, Fintype.card_fin, ← hAS]
    have e : { j : Fin d // j ∉ S } ≃ { i : Fin d // i ∉ A } :=
      Fintype.equivOfCardEq (hc2.trans hc1.symm)
    rw [Fintype.card_congr (Equiv.equivCongr (Equiv.refl _) e), Fintype.card_perm, hc1]
  rw [h1, h2] at hle
  simpa [Fintype.card_subtype] using hle

/-- **FLOS '20 Corollary 27 (Unambiguous Circuit Lower Bound for Permanent & Determinant,
Non-Commutative and Commutative, `flos20_cor27_unambiguous_perm_det_lb`):**
Over every field `F` and every `d ≥ 1`, if a circuit `C : NonAssocCircuit F (Fin d × Fin d)` is
supported exclusively on permutation trees (every nonzero tree `t` satisfies `IsPermTreeFor σ t`
for some `σ`) and covers every permutation `σ : Equiv.Perm (Fin d)` (either non-commutatively
`C.evalOut t ≠ 0` or commutatively `C.evalCommOut ⟦t⟧ ≠ 0`), then `Nat.choose d (d / 3) ≤ C.size`. -/
theorem flos20_cor27_unambiguous_perm_det_lb {F : Type*} [Field F] {d : Nat} (hd : 1 ≤ d)
    (C : NonAssocCircuit F (Fin d × Fin d))
    (hsupp : ∀ t : LabelTree (Fin d × Fin d), C.evalOut t ≠ 0 → ∃ σ, IsPermTreeFor σ t)
    (hcov : ∀ σ : Equiv.Perm (Fin d), ∃ t : LabelTree (Fin d × Fin d),
      IsPermTreeFor σ t ∧ C.evalOut t ≠ 0) :
    Nat.choose d (d / 3) ≤ C.size := by
  classical
  by_cases hd1 : d = 1
  · subst hd1
    obtain ⟨t, _, hnz⟩ := hcov 1
    have hpos : 1 ≤ (hankelMat 1 C.evalOut).rank := by
      have htdeg : t.deg = 1 := (hsupp t hnz).choose_spec.1
      exact matrix_rank_pos_of_ne_zero (u := ⟨.hole, Nat.le_refl 1⟩) (v := ⟨t, htdeg.le⟩) hnz
    exact (by simpa using hpos : Nat.choose 1 (1 / 3) ≤ (hankelMat 1 C.evalOut).rank).trans
      (flos20_thm5_noncomm_lb 1 C)
  have hd2 : 2 ≤ d := by omega
  let bR : LabelCtxtLe (Fin d × Fin d) d → Finset (Fin d) × Finset (Fin d) :=
    fun c => (c.1.partSetᶜ, c.1.colSetᶜ)
  let bC : LabelTreeLe (Fin d × Fin d) d → Finset (Fin d) × Finset (Fin d) :=
    fun t => (t.1.partSet, t.1.colSet)
  have hdiag : ∀ c t, bR c ≠ bC t → hankelMat d C.evalOut c t = 0 := by
    intro c t hne
    by_contra hnz
    obtain ⟨σ, hσ⟩ := hsupp (c.1.plug t.1) hnz
    have hsub := isPermTreeFor_subtree hσ
    apply hne
    exact Prod.ext (by simp [bR, bC, hsub.2.1]) (by simp [bR, bC, hsub.2.2.1])
  have hrank_eq := matrix_rank_block_diag (hankelMat d C.evalOut) bR bC hdiag
  -- For each `σ`, pick a balanced subtree giving a nonzero block `(A_σ, S_σ)`
  have hpick : ∀ σ : Equiv.Perm (Fin d),
      ∃ (p : Finset (Fin d) × Finset (Fin d)),
        d / 3 < p.1.card ∧ p.1.card ≤ 2 * d / 3 ∧ p.2 = p.1.image σ ∧
        1 ≤ ((hankelMat d C.evalOut).submatrix
          (fun c : { a : LabelCtxtLe (Fin d × Fin d) d // bR a = p } => c.1)
          (fun t : { b : LabelTreeLe (Fin d × Fin d) d // bC b = p } => t.1)).rank := by
    intro σ
    obtain ⟨t, hσ, hnz⟩ := hcov σ
    obtain ⟨c, t', hplug, hlo, hhi⟩ := labelTree_balanced_subtree t (by rw [hσ.1]; exact hd2)
    have hσ' : IsPermTreeFor σ (c.plug t') := hplug ▸ hσ
    have hsub := isPermTreeFor_subtree hσ'
    have hpd := c.plug_deg t'; rw [hplug, hσ.1] at hpd
    have ht1 := t'.one_le_deg; have hc1 := c.one_le_deg
    have hlo' : d / 3 < t'.partSet.card := by rw [hsub.1]; have := hσ.1; omega
    have hhi' : t'.partSet.card ≤ 2 * d / 3 := by rw [hsub.1]; have := hσ.1; omega
    refine ⟨(t'.partSet, t'.colSet), hlo', hhi', hsub.2.2.2, ?_⟩
    exact matrix_rank_pos_of_ne_zero
      (u := ⟨⟨c, by omega⟩, Prod.ext (by simp [bR, hsub.2.1]) (by simp [bR, hsub.2.2.1])⟩)
      (v := ⟨⟨t', by omega⟩, rfl⟩) (by simpa [hankelMat, hplug] using hnz)
  let Φ : Equiv.Perm (Fin d) → Finset (Fin d) × Finset (Fin d) := fun σ => Classical.choose (hpick σ)
  let NZ : Finset (Finset (Fin d) × Finset (Fin d)) := Finset.univ.image Φ
  have hNZ_le_rank : NZ.card ≤ (hankelMat d C.evalOut).rank := by
    rw [hrank_eq]
    calc
      NZ.card = ∑ _p ∈ NZ, 1 := by simp
      _ ≤ ∑ p ∈ NZ, ((hankelMat d C.evalOut).submatrix
            (fun c : { a : LabelCtxtLe (Fin d × Fin d) d // bR a = p } => c.1)
            (fun t : { b : LabelTreeLe (Fin d × Fin d) d // bC b = p } => t.1)).rank := by
          refine Finset.sum_le_sum fun p hp => ?_
          obtain ⟨σ, _, rfl⟩ := Finset.mem_image.mp hp
          exact (Classical.choose_spec (hpick σ)).2.2.2
      _ ≤ ∑ p : Finset (Fin d) × Finset (Fin d),
            ((hankelMat d C.evalOut).submatrix
              (fun c : { a : LabelCtxtLe (Fin d × Fin d) d // bR a = p } => c.1)
              (fun t : { b : LabelTreeLe (Fin d × Fin d) d // bC b = p } => t.1)).rank :=
          Finset.sum_le_sum_of_subset (Finset.subset_univ NZ)
  have hdouble : d.factorial * Nat.choose d (d / 3) ≤ NZ.card * d.factorial := by
    have hcard_perm : d.factorial = ∑ p ∈ NZ, (Finset.univ.filter fun σ => Φ σ = p).card := by
      have h1 := Finset.card_eq_sum_card_fiberwise (f := Φ) (s := Finset.univ) (t := NZ)
        (fun σ _ => Finset.mem_image_of_mem _ (Finset.mem_univ σ))
      simpa [Fintype.card_perm] using h1
    conv_lhs => rw [hcard_perm, Finset.sum_mul]
    calc
      ∑ p ∈ NZ, (Finset.univ.filter fun σ => Φ σ = p).card * Nat.choose d (d / 3)
        ≤ ∑ _p ∈ NZ, d.factorial := by
          refine Finset.sum_le_sum fun p hp => ?_
          obtain ⟨σ₀, _, rfl⟩ := Finset.mem_image.mp hp
          have hspec := Classical.choose_spec (hpick σ₀)
          have hsub_f : (Finset.univ.filter fun σ => Φ σ = Φ σ₀) ⊆
              Finset.univ.filter fun σ : Equiv.Perm (Fin d) => (Φ σ₀).1.image σ = (Φ σ₀).2 := by
            intro σ hσ
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
            have hEq : (Φ σ).2 = (Φ σ).1.image σ := (Classical.choose_spec (hpick σ)).2.2.1
            rw [hσ] at hEq
            exact hEq.symm
          have hcard_eq : (Φ σ₀).1.card = (Φ σ₀).2.card := by
            rw [hspec.2.2.1, Finset.card_image_of_injective _ σ₀.injective]
          have h1 := (Finset.card_le_card hsub_f).trans (card_perm_image_eq (Φ σ₀).1 (Φ σ₀).2 hcard_eq)
          have h2 : Nat.choose d (d / 3) ≤ Nat.choose d (Φ σ₀).1.card :=
            choose_div3_le (Nat.le_of_lt hspec.1) hspec.2.1
          have hle_d : (Φ σ₀).1.card ≤ d := by simpa using Finset.card_le_univ (Φ σ₀).1
          have hfac := Nat.choose_mul_factorial_mul_factorial hle_d
          calc
            (Finset.univ.filter fun σ => Φ σ = Φ σ₀).card * Nat.choose d (d / 3)
              ≤ (Φ σ₀).1.card.factorial * (d - (Φ σ₀).1.card).factorial *
                  Nat.choose d (Φ σ₀).1.card := Nat.mul_le_mul h1 h2
            _ = d.factorial := by rw [Nat.mul_comm, ← Nat.mul_assoc]; exact hfac
      _ = NZ.card * d.factorial := by simp
  have hchoose_le : Nat.choose d (d / 3) ≤ NZ.card :=
    Nat.le_of_mul_le_mul_left (by simpa [Nat.mul_comm] using hdouble) (Nat.factorial_pos d)
  exact hchoose_le.trans (hNZ_le_rank.trans (flos20_thm5_noncomm_lb d C))

private theorem CommTreeRel.mem_yield {X : Type} {t₁ t₂ : LabelTree X}
    (h : CommTreeRel t₁ t₂) : ∀ p ∈ t₁.yield, p ∈ t₂.yield := by
  induction h with
  | leaf _ => intro p hp; exact hp
  | node _ _ ihl ihr =>
      intro p hp; simp only [LabelTree.yield, List.mem_append] at hp ⊢
      exact hp.imp (ihl p) (ihr p)
  | swap _ _ ih1 ih2 =>
      intro p hp; simp only [LabelTree.yield, List.mem_append] at hp ⊢
      exact (hp.imp (ih1 p) (ih2 p)).symm

/-- **Commutative Unambiguous Circuit Lower Bound (`flos20_cor27_comm_unambiguous_perm_det_lb`):**
Over every field `F`, any circuit `C` whose commutative output `evalCommOut` computes `Perm_d` or
`Det_d` unambiguously (supported on set-multilinear permutation trees and covering every `σ`)
satisfies `Nat.choose d (d / 3) ≤ C.size`. -/
theorem flos20_cor27_comm_unambiguous_perm_det_lb {F : Type*} [Field F] {d : Nat} (hd : 1 ≤ d)
    (C : NonAssocCircuit F (Fin d × Fin d))
    (hsupp : ∀ t : LabelTree (Fin d × Fin d), C.evalOut t ≠ 0 → ∃ σ, IsPermTreeFor σ t)
    (hcov : ∀ σ : Equiv.Perm (Fin d), ∃ t : LabelTree (Fin d × Fin d),
      IsPermTreeFor σ t ∧ C.evalCommOut (Quotient.mk (commTreeSetoid _) t) ≠ 0) :
    Nat.choose d (d / 3) ≤ C.size := by
  apply flos20_cor27_unambiguous_perm_det_lb hd C hsupp
  intro σ
  obtain ⟨t, hσ, hnz⟩ := hcov σ
  unfold NonAssocCircuit.evalCommOut commProject at hnz
  obtain ⟨t', ht'mem, ht'nz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hnz
  simp only [commTreeFiber, Finset.mem_filter, Finset.mem_univ, true_and, Quotient.eq] at ht'mem
  have hrel : CommTreeRel t'.1 t := ht'mem
  exact ⟨t'.1, ⟨hrel.deg_eq.trans hσ.1, hrel.partSet_eq.trans hσ.2.1,
    fun p hp => hσ.2.2 p (hrel.mem_yield p hp)⟩, ht'nz⟩

end PNP.FLOS20NonAssocHankelRankCore
