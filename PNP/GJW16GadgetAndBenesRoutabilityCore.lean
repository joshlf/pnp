/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Valiant76BenesSwitchNetworkCore
import PNP.Urquhart87ExpanderTseitinCore
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.SymmDiff
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# GJW16 Gadget, Eulerian Tour Walk Marginals, Tseitin Cycle Space, and Beneš `k`-Routability

This module establishes the combinatorial, algebraic, and graph-theoretic core for Mika Göös,
Rahul Jain, and Thomas Watson, *"Extension Complexity of Independent Set Polytopes"*,
*FOCS 2016* (`https://doi.org/10.1109/FOCS.2016.67`) and *SIAM Journal on Computing*
47(1):241–269 (2018, `https://doi.org/10.1137/16M109884X`; `arXiv:1604.07062`,
`https://doi.org/10.48550/arXiv.1604.07062`).

## Main Components

1. **The `8 × 8` Gadget `g` (`Section 1`):**
   - Computable gadget `gjwGadget (x y : Fin 8) : Bool := x₁ ⊕ y₁ ⊕ (x₂ ∧ y₂) ⊕ (x₃ ∧ y₃)`,
     with involutive Alice/Bob output-flipping permutations (`aliceFlip`, `bobFlip`), balanced
     rows and columns (`32` zeros and `32` ones), and an explicit transitive symmetry group
     (`gjwGadget_transitive_symmetry`) splitting `Fin 8 × Fin 8` into `g⁻¹(false)` and `g⁻¹(true)`.
2. **`192` Windows, Unique Stretched AND/NAND Bijections, and `4 × 4` Refutation (`Section 2`):**
   - Complete enumeration of all `96` `false`-windows and `96` `true`-windows (`windowsOf`),
     closed-form directed flips `directedLeft` (`w←`), `directedDiag` (`w↖`), and `directedUp`
     (`w↑`), uniqueness of every stretched AND/NAND embedding (`stretched_embedding_unique`),
     bijectivity of all three directed flips, cut-and-paste rectangle identities, exact `6`-window
     membership counts per input, and a formal refutation showing the smaller `4 × 4` gadget
     `x₁ ⊕ y₁ ⊕ (x₂ ∧ y₂)` admits zero stretched AND/NAND embeddings.
3. **Explicit `L = 192` Hierholzer Eulerian Tours and `Claim 12` Walk Marginals (`Section 3`):**
   - Verified `L = 192` Eulerian tours on `G⁰` and `G¹` (`eulerTour`) visiting each of the `32`
     vertices exactly `6` times and traversing each of the `192` non-self-loop edges once, plus
     the exact length-`384` walk family (`gadgetWalk`) with independent uniform endpoints and
     exact `E^b` edge marginals (`1/64` per self-loop, `1/384` per non-self-loop edge).
4. **Tseitin Violation Calculus and Explicit `k`-Routable Degree-`4` Beneš Graph (`Section 4`):**
   - Violation sets (`violSet`), odd-cardinality invariant (`violSet_odd_card`), Eulerian cycle
     space (`cycleSpace`), coset cardinality invariance (`card_assignsWithViol`), and the
     explicit connected `4`-regular wrapped Beneš butterfly graph `benesButterflyGraph d hd`
     (`(2d - 1) · 2^d` vertices, `2 · (2d - 1) · 2^d` edges) proven `(2^(d - 1) - 1)`-routable
     (`benesButterflyGraph_kRoutable`) directly atop `Valiant76BenesSwitchNetworkCore`.
-/

set_option autoImplicit false

namespace PNP.GJW16GadgetAndBenesRoutabilityCore

open scoped BigOperators
open PNP.Valiant76BenesSwitchNetworkCore
open PNP.Urquhart87ExpanderTseitinCore

/-! ## Section 1: The `8 × 8` Gadget `g`, Alice/Bob Flips, and Transitive Symmetry -/

/-- Bit `0` (`x₁`) of an index `x : Fin 8`. -/
@[inline] def bit0 (x : Fin 8) : Bool := x.val % 2 == 1

/-- Bit `1` (`x₂`) of an index `x : Fin 8`. -/
@[inline] def bit1 (x : Fin 8) : Bool := (x.val / 2) % 2 == 1

/-- Bit `2` (`x₃`) of an index `x : Fin 8`. -/
@[inline] def bit2 (x : Fin 8) : Bool := (x.val / 4) % 2 == 1

/-- The `8 × 8` GJW16 two-party gadget `g(x, y) = x₁ ⊕ y₁ ⊕ (x₂ ∧ y₂) ⊕ (x₃ ∧ y₃)`. -/
def gjwGadget (x y : Fin 8) : Bool :=
  xor (xor (bit0 x) (bit0 y)) (xor (bit1 x && bit1 y) (bit2 x && bit2 y))

/-- Symmetry of `gjwGadget`: `g(x, y) = g(y, x)`. -/
theorem gjwGadget_symm (x y : Fin 8) : gjwGadget x y = gjwGadget y x := by
  revert x y; decide

/-- Flipping bit `0` of `x : Fin 8` (Alice's output-flipping row permutation `π_A`). -/
def aliceFlip (x : Fin 8) : Fin 8 :=
  ⟨if x.val % 2 = 0 then x.val + 1 else x.val - 1, by
    have := x.isLt; split_ifs <;> omega⟩

/-- Flipping bit `0` of `y : Fin 8` (Bob's output-flipping column permutation `π_B`). -/
abbrev bobFlip (y : Fin 8) : Fin 8 := aliceFlip y

/-- `aliceFlip` is an involution on `Fin 8`. -/
@[simp] theorem aliceFlip_invol (x : Fin 8) : aliceFlip (aliceFlip x) = x := by
  revert x; decide

/-- `aliceFlip` is injective. -/
theorem aliceFlip_injective : Function.Injective aliceFlip :=
  Function.Involutive.injective aliceFlip_invol

/-- `aliceFlip` is bijective. -/
theorem aliceFlip_bijective : Function.Bijective aliceFlip :=
  Function.Involutive.bijective aliceFlip_invol

/-- `aliceFlip` as an explicit computable permutation `Equiv.Perm (Fin 8)`. -/
def aliceFlipPerm : Equiv.Perm (Fin 8) where
  toFun := aliceFlip
  invFun := aliceFlip
  left_inv := aliceFlip_invol
  right_inv := aliceFlip_invol

/-- Applying `aliceFlip` negates the output of `gjwGadget`. -/
@[simp] theorem gjwGadget_aliceFlip (x y : Fin 8) :
    gjwGadget (aliceFlip x) y = !gjwGadget x y := by
  revert x y; decide

/-- Applying `bobFlip` negates the output of `gjwGadget`. -/
@[simp] theorem gjwGadget_bobFlip (x y : Fin 8) :
    gjwGadget x (bobFlip y) = !gjwGadget x y := by
  revert x y; decide

/-- Generator flipping bit `1` (`x₂`) on one coordinate of `Fin 8`. -/
def flipBit1 (x : Fin 8) : Fin 8 :=
  ⟨if (x.val / 2) % 2 = 0 then x.val + 2 else x.val - 2, by
    have := x.isLt; split_ifs <;> omega⟩

/-- Generator flipping bit `2` (`x₃`) on one coordinate of `Fin 8`. -/
def flipBit2 (x : Fin 8) : Fin 8 :=
  ⟨if (x.val / 4) % 2 = 0 then x.val + 4 else x.val - 4, by
    have := x.isLt; split_ifs <;> omega⟩

/-- Conditional `aliceFlip` controlled by bit `1` of the coordinate. -/
def condFlip0By1 (x : Fin 8) : Fin 8 :=
  if bit1 x then aliceFlip x else x

/-- Conditional `aliceFlip` controlled by bit `2` of the coordinate. -/
def condFlip0By2 (x : Fin 8) : Fin 8 :=
  if bit2 x then aliceFlip x else x

/-- Explicit symmetry map on Alice's coordinate mapping `(x, y)` to canonical orbit representative
`(0, 0)` (for `g(x, y) = false`) or `(1, 0)` (for `g(x, y) = true`). -/
def canonSymA (x y : Fin 8) (a : Fin 8) : Fin 8 :=
  let a1 := if bit1 x then flipBit1 a else a
  let a2 := if bit1 y then condFlip0By1 a1 else a1
  let a3 := if bit2 x then flipBit2 a2 else a2
  let a4 := if bit2 y then condFlip0By2 a3 else a3
  let y4 :=
    let y1 := if bit1 x then condFlip0By1 y else y
    let y2 := if bit1 y then flipBit1 y1 else y1
    let y3 := if bit2 x then condFlip0By2 y2 else y2
    if bit2 y then flipBit2 y3 else y3
  if bit0 y4 then aliceFlip a4 else a4

/-- Explicit symmetry map on Bob's coordinate paired with `canonSymA`. -/
def canonSymB (x y : Fin 8) (b : Fin 8) : Fin 8 :=
  let b1 := if bit1 x then condFlip0By1 b else b
  let b2 := if bit1 y then flipBit1 b1 else b1
  let b3 := if bit2 x then condFlip0By2 b2 else b2
  let b4 := if bit2 y then flipBit2 b3 else b3
  let y4 :=
    let y1 := if bit1 x then condFlip0By1 y else y
    let y2 := if bit1 y then flipBit1 y1 else y1
    let y3 := if bit2 x then condFlip0By2 y2 else y2
    if bit2 y then flipBit2 y3 else y3
  if bit0 y4 then bobFlip b4 else b4

private theorem canonSym_props :
    ∀ x y : Fin 8,
      (∀ a b : Fin 8, gjwGadget (canonSymA x y a) (canonSymB x y b) = gjwGadget a b) ∧
      (∀ a₁ a₂ : Fin 8, canonSymA x y a₁ = canonSymA x y a₂ → a₁ = a₂) ∧
      (∀ b₁ b₂ : Fin 8, canonSymB x y b₁ = canonSymB x y b₂ → b₁ = b₂) ∧
      canonSymA x y x = (if gjwGadget x y then ⟨1, by decide⟩ else ⟨0, by decide⟩) ∧
      canonSymB x y y = ⟨0, by decide⟩ := by
  decide

/-- **GJW16 Section 5.2 (3) (Transitive Symmetry Group):** for any two inputs `(x, y)` and
`(x', y')` with `g(x, y) = g(x', y')`, there exists a pair of permutations
`(π₁, π₂) ∈ S₈ × S₈` preserving `gjwGadget` everywhere and mapping `(x, y)` to `(x', y')`. -/
theorem gjwGadget_transitive_symmetry (x y x' y' : Fin 8)
    (hval : gjwGadget x y = gjwGadget x' y') :
    ∃ (π₁ π₂ : Equiv.Perm (Fin 8)),
      (∀ a b : Fin 8, gjwGadget (π₁ a) (π₂ b) = gjwGadget a b) ∧
      π₁ x = x' ∧ π₂ y = y' := by
  have h1 := canonSym_props x y
  have h2 := canonSym_props x' y'
  let σA : Equiv.Perm (Fin 8) :=
    Equiv.ofBijective (canonSymA x y) (Finite.injective_iff_bijective.mp fun a b hab => h1.2.1 a b hab)
  let σB : Equiv.Perm (Fin 8) :=
    Equiv.ofBijective (canonSymB x y) (Finite.injective_iff_bijective.mp fun a b hab => h1.2.2.1 a b hab)
  let τA : Equiv.Perm (Fin 8) :=
    Equiv.ofBijective (canonSymA x' y') (Finite.injective_iff_bijective.mp fun a b hab => h2.2.1 a b hab)
  let τB : Equiv.Perm (Fin 8) :=
    Equiv.ofBijective (canonSymB x' y') (Finite.injective_iff_bijective.mp fun a b hab => h2.2.2.1 a b hab)
  refine ⟨σA.trans τA.symm, σB.trans τB.symm, ?_, ?_, ?_⟩
  · intro a b
    have hτ := h2.1 (τA.symm (σA a)) (τB.symm (σB b))
    have ha : canonSymA x' y' (τA.symm (σA a)) = σA a := τA.apply_symm_apply (σA a)
    have hb : canonSymB x' y' (τB.symm (σB b)) = σB b := τB.apply_symm_apply (σB b)
    rw [Equiv.trans_apply, Equiv.trans_apply, ← hτ, ha, hb]
    exact h1.1 a b
  · rw [Equiv.trans_apply]
    apply τA.injective
    rw [τA.apply_symm_apply]
    change canonSymA x y x = canonSymA x' y' x'
    rw [h1.2.2.2.1, h2.2.2.2.1, hval]
  · rw [Equiv.trans_apply]
    apply τB.injective
    rw [τB.apply_symm_apply]
    change canonSymB x y y = canonSymB x' y' y'
    rw [h1.2.2.2.2, h2.2.2.2.2]

/-- The set `g⁻¹(b) ⊆ Fin 8 × Fin 8` of `b`-inputs of `gjwGadget`. -/
def preimageFinset (b : Bool) : Finset (Fin 8 × Fin 8) :=
  Finset.univ.filter fun xy => gjwGadget xy.1 xy.2 = b

/-- Membership characterization for `preimageFinset`. -/
@[simp] theorem mem_preimageFinset (b : Bool) (xy : Fin 8 × Fin 8) :
    xy ∈ preimageFinset b ↔ gjwGadget xy.1 xy.2 = b := by
  simp [preimageFinset]

/-- Regularity / balancedness of `gjwGadget`: every row and column has `4` zeros and `4` ones,
and `|g⁻¹(b)| = 32` for both `b ∈ {false, true}`. -/
theorem gjwGadget_balanced :
    (∀ b : Bool, (preimageFinset b).card = 32) ∧
    (∀ (b : Bool) (x : Fin 8), (Finset.univ.filter fun y : Fin 8 => gjwGadget x y = b).card = 4) ∧
    (∀ (b : Bool) (y : Fin 8), (Finset.univ.filter fun x : Fin 8 => gjwGadget x y = b).card = 4) := by
  decide

/-! ## Section 2: `192` Windows, Stretched AND/NAND Bijections, and `4 × 4` Refutation -/

/-- Orientation of a size-`2` rectangle (window) inside `Fin 8 × Fin 8`:
`horiz` is a `1 × 2` rectangle `{a} × {p, q}` and `vert` is a `2 × 1` rectangle `{p, q} × {a}`. -/
inductive WindowShape where
  -- Horizontal `1 × 2` window `{a} × {p, q}` with `p < q`.
  | horiz
  -- Vertical `2 × 1` window `{p, q} × {a}` with `p < q`.
  | vert
  deriving DecidableEq, Repr

instance : Fintype WindowShape where
  elems := {.horiz, .vert}
  complete := fun s => by cases s <;> simp

/-- A size-`2` axis-aligned rectangle (window) in `Fin 8 × Fin 8`. -/
@[ext] structure GadgetWindow where
  -- Horizontal (`1 × 2`) or vertical (`2 × 1`) shape.
  shape : WindowShape
  -- Shared row (if `horiz`) or shared column (if `vert`).
  a : Fin 8
  -- Smaller varying coordinate.
  p : Fin 8
  -- Larger varying coordinate.
  q : Fin 8
  -- Strict ordering `p < q` ensuring canonical uniqueness and size `2`.
  hlt : p < q
  deriving DecidableEq

/-- Canonical equivalence embedding `GadgetWindow` into a finite subtype of
`WindowShape × Fin 8 × Fin 8 × Fin 8`. -/
def gadgetWindowEquiv :
    GadgetWindow ≃ {t : WindowShape × Fin 8 × Fin 8 × Fin 8 // t.2.2.1 < t.2.2.2} where
  toFun w := ⟨(w.shape, w.a, w.p, w.q), w.hlt⟩
  invFun t := ⟨t.1.1, t.1.2.1, t.1.2.2.1, t.1.2.2.2, t.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : Fintype GadgetWindow := Fintype.ofEquiv _ gadgetWindowEquiv.symm

/-- The two elements of a `GadgetWindow` indexed by `bit : Bool`. -/
def GadgetWindow.elem (w : GadgetWindow) (bit : Bool) : Fin 8 × Fin 8 :=
  match w.shape with
  | .horiz => (w.a, if bit then w.q else w.p)
  | .vert => (if bit then w.q else w.p, w.a)

/-- The two elements `w.elem false` and `w.elem true` of any window are distinct. -/
theorem GadgetWindow.elem_false_ne_true (w : GadgetWindow) : w.elem false ≠ w.elem true := by
  cases hs : w.shape with
  | horiz =>
      intro h
      simp only [GadgetWindow.elem, hs, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at h
      exact (ne_of_lt w.hlt) h.2
  | vert =>
      intro h
      simp only [GadgetWindow.elem, hs, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at h
      exact (ne_of_lt w.hlt) h.1

/-- `w.elem` is injective on `Bool`. -/
theorem GadgetWindow.elem_injective (w : GadgetWindow) : Function.Injective w.elem := by
  intro b₁ b₂ h
  cases b₁ <;> cases b₂
  · rfl
  · exact absurd h w.elem_false_ne_true
  · exact absurd h.symm w.elem_false_ne_true
  · rfl

/-- Alice's side (`Finset (Fin 8)`) of rectangle `w`. -/
def GadgetWindow.aliceSet (w : GadgetWindow) : Finset (Fin 8) :=
  match w.shape with
  | .horiz => {w.a}
  | .vert => {w.p, w.q}

/-- Bob's side (`Finset (Fin 8)`) of rectangle `w`. -/
def GadgetWindow.bobSet (w : GadgetWindow) : Finset (Fin 8) :=
  match w.shape with
  | .horiz => {w.p, w.q}
  | .vert => {w.a}

/-- Containment predicate `xy ∈ w.aliceSet ×ˢ w.bobSet` as a `Bool`. -/
def GadgetWindow.contains (w : GadgetWindow) (xy : Fin 8 × Fin 8) : Bool :=
  match w.shape with
  | .horiz => xy.1 == w.a && (xy.2 == w.p || xy.2 == w.q)
  | .vert => xy.2 == w.a && (xy.1 == w.p || xy.1 == w.q)

/-- Exact characterization of `w.contains xy = true` via `w.aliceSet` and `w.bobSet`. -/
theorem GadgetWindow.contains_iff_mem_prod (w : GadgetWindow) (xy : Fin 8 × Fin 8) :
    w.contains xy = true ↔ xy.1 ∈ w.aliceSet ∧ xy.2 ∈ w.bobSet := by
  cases hs : w.shape <;>
    simp [GadgetWindow.contains, GadgetWindow.aliceSet, GadgetWindow.bobSet, hs]
  tauto

/-- Exact characterization of `w.contains xy = true` via `w.elem`. -/
theorem GadgetWindow.contains_iff_exists_bit (w : GadgetWindow) (xy : Fin 8 × Fin 8) :
    w.contains xy = true ↔ ∃ bit : Bool, w.elem bit = xy := by
  cases hs : w.shape with
  | horiz =>
      simp only [GadgetWindow.contains, GadgetWindow.elem, hs, Bool.and_eq_true, Bool.or_eq_true,
        beq_iff_eq, Bool.exists_bool, Bool.false_eq_true, ↓reduceIte, Prod.ext_iff]
      tauto
  | vert =>
      simp only [GadgetWindow.contains, GadgetWindow.elem, hs, Bool.and_eq_true, Bool.or_eq_true,
        beq_iff_eq, Bool.exists_bool, Bool.false_eq_true, ↓reduceIte, Prod.ext_iff]
      tauto

/-- Every window rectangle `w.aliceSet ×ˢ w.bobSet` has cardinality `2`. -/
theorem GadgetWindow.card_alice_mul_bob (w : GadgetWindow) :
    w.aliceSet.card * w.bobSet.card = 2 := by
  have hne : w.p ≠ w.q := ne_of_lt w.hlt
  cases hs : w.shape <;> simp [GadgetWindow.aliceSet, GadgetWindow.bobSet, hs, Finset.card_pair hne]

/-- Boolean predicate asserting that `w` is a `b`-monochromatic window of `gjwGadget`. -/
def GadgetWindow.isWindowOf (b : Bool) (w : GadgetWindow) : Bool :=
  gjwGadget (w.elem false).1 (w.elem false).2 == b &&
    gjwGadget (w.elem true).1 (w.elem true).2 == b

/-- By symmetry of `gjwGadget`, `w.isWindowOf b` depends only on `(w.a, w.p, w.q)`. -/
theorem GadgetWindow.isWindowOf_iff (b : Bool) (w : GadgetWindow) :
    w.isWindowOf b = true ↔ gjwGadget w.a w.p = b ∧ gjwGadget w.a w.q = b := by
  cases hs : w.shape
  · simp [GadgetWindow.isWindowOf, GadgetWindow.elem, hs]
  · simp [GadgetWindow.isWindowOf, GadgetWindow.elem, hs, gjwGadget_symm]

/-- If `w.isWindowOf b = true`, then every element of `w` evaluates to `b` under `gjwGadget`. -/
theorem GadgetWindow.gadget_eq_of_isWindowOf {b : Bool} {w : GadgetWindow}
    (hw : w.isWindowOf b = true) (bit : Bool) :
    gjwGadget (w.elem bit).1 (w.elem bit).2 = b := by
  simp only [GadgetWindow.isWindowOf, Bool.and_eq_true, beq_iff_eq] at hw
  cases bit
  · exact hw.1
  · exact hw.2

/-- The finite set of all `b`-windows of `gjwGadget`. -/
def windowsOf (b : Bool) : Finset GadgetWindow :=
  Finset.univ.filter fun w => w.isWindowOf b = true

/-- Membership characterization for `windowsOf b`. -/
@[simp] theorem mem_windowsOf (b : Bool) (w : GadgetWindow) :
    w ∈ windowsOf b ↔ w.isWindowOf b = true := by
  simp [windowsOf]

private theorem row_mono_pairs_card :
    ∀ (b : Bool) (a : Fin 8),
      (Finset.univ.filter fun pq : Fin 8 × Fin 8 =>
        pq.1 < pq.2 ∧ gjwGadget a pq.1 = b ∧ gjwGadget a pq.2 = b).card = 6 := by
  decide

/-- Exact cardinality: `gjwGadget` has `96` `false`-windows and `96` `true`-windows (`192` total). -/
theorem windowsOf_card (b : Bool) : (windowsOf b).card = 96 := by
  let S : Finset (WindowShape × Fin 8 × Fin 8 × Fin 8) :=
    Finset.univ.filter fun t => t.2.2.1 < t.2.2.2 ∧ gjwGadget t.2.1 t.2.2.1 = b ∧
      gjwGadget t.2.1 t.2.2.2 = b
  have hbij : (windowsOf b).card = S.card := by
    refine Finset.card_bij (fun w _ => (w.shape, w.a, w.p, w.q)) ?_ ?_ ?_
    · intro w hw
      have hwb := (GadgetWindow.isWindowOf_iff b w).mp ((mem_windowsOf b w).mp hw)
      simp [S, w.hlt, hwb]
    · intro w₁ _ w₂ _ h
      rcases Prod.mk.inj h with ⟨h1, h⟩
      rcases Prod.mk.inj h with ⟨h2, h⟩
      rcases Prod.mk.inj h with ⟨h3, h4⟩
      exact GadgetWindow.ext h1 h2 h3 h4
    · intro ⟨sh, a, p, q⟩ ht
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at ht
      refine ⟨⟨sh, a, p, q, ht.1⟩, ?_, rfl⟩
      rw [mem_windowsOf, GadgetWindow.isWindowOf_iff]
      exact ht.2
  rw [hbij]
  have hS : S.card = ∑ _sh : WindowShape, ∑ a : Fin 8,
      (Finset.univ.filter fun pq : Fin 8 × Fin 8 =>
        pq.1 < pq.2 ∧ gjwGadget a pq.1 = b ∧ gjwGadget a pq.2 = b).card := by
    simp only [S, Finset.card_filter, Fintype.sum_prod_type]
  rw [hS]
  simp_rw [row_mono_pairs_card b]
  simp [Fintype.card_fin]
  decide

/-- Alice-flipping a single-gadget window: applies `aliceFlip` to every Alice coordinate in `w`. -/
def GadgetWindow.aliceFlipW (w : GadgetWindow) : GadgetWindow :=
  match w.shape with
  | .horiz => ⟨.horiz, aliceFlip w.a, w.p, w.q, w.hlt⟩
  | .vert =>
      let fp := aliceFlip w.p
      let fq := aliceFlip w.q
      if h : fp < fq then
        ⟨.vert, w.a, fp, fq, h⟩
      else
        ⟨.vert, w.a, fq, fp, lt_of_le_of_ne (not_lt.mp h) (fun heq =>
          (ne_of_lt w.hlt) (aliceFlip_injective heq.symm))⟩

private theorem aliceFlipW_vert_aux :
    ∀ (p q : Fin 8), p < q →
      (let fp := aliceFlip p; let fq := aliceFlip q;
       let p' := if fp < fq then fp else fq;
       let q' := if fp < fq then fq else fp;
       let fp' := aliceFlip p'; let fq' := aliceFlip q';
       (if fp' < fq' then fp' else fq') = p ∧ (if fp' < fq' then fq' else fp') = q) := by
  decide

/-- `GadgetWindow.aliceFlipW` is an involution. -/
@[simp] theorem GadgetWindow.aliceFlipW_invol (w : GadgetWindow) :
    w.aliceFlipW.aliceFlipW = w := by
  rcases w with ⟨s, a, p, q, hlt⟩
  cases s
  · exact GadgetWindow.ext rfl (aliceFlip_invol a) rfl rfl
  · dsimp only [GadgetWindow.aliceFlipW]
    split_ifs with h1
    · dsimp only [GadgetWindow.aliceFlipW]
      simp only [aliceFlip_invol, hlt, ↓reduceDIte]
    · dsimp only [GadgetWindow.aliceFlipW]
      simp only [aliceFlip_invol]
      have hnot : ¬ (q < p) := not_lt.mpr (le_of_lt hlt)
      simp only [hnot, ↓reduceDIte]

/-- `GadgetWindow.aliceFlipW` preserves `shape`. -/
theorem GadgetWindow.aliceFlipW_shape (w : GadgetWindow) :
    w.aliceFlipW.shape = w.shape := by
  rcases w with ⟨s, a, p, q, hlt⟩
  cases s
  · rfl
  · dsimp only [GadgetWindow.aliceFlipW]; split_ifs <;> rfl

/-- `GadgetWindow.aliceFlipW` maps `b`-windows to `(!b)`-windows. -/
theorem GadgetWindow.aliceFlipW_isWindowOf (b : Bool) (w : GadgetWindow)
    (hw : w.isWindowOf b = true) :
    w.aliceFlipW.isWindowOf (!b) = true := by
  rw [GadgetWindow.isWindowOf_iff] at hw ⊢
  rcases w with ⟨s, a, p, q, hlt⟩
  cases s
  · simp only [GadgetWindow.aliceFlipW, gjwGadget_aliceFlip, hw.1, hw.2, and_self]
  · dsimp only [GadgetWindow.aliceFlipW]
    split_ifs <;> simp [gjwGadget_bobFlip, hw.1, hw.2]

/-- Containment invariance under `aliceFlipW`: `(aliceFlip x, y) ∈ w.aliceFlipW ↔ (x, y) ∈ w`. -/
theorem GadgetWindow.aliceFlipW_contains (w : GadgetWindow) (x y : Fin 8) :
    w.aliceFlipW.contains (aliceFlip x, y) = w.contains (x, y) := by
  have hbeq : ∀ u v : Fin 8, (aliceFlip u == aliceFlip v) = (u == v) := by decide
  rcases w with ⟨s, a, p, q, hlt⟩
  cases s
  · simp only [GadgetWindow.aliceFlipW, GadgetWindow.contains, hbeq]
  · dsimp only [GadgetWindow.aliceFlipW, GadgetWindow.contains]
    split_ifs
    · simp only [hbeq]
    · simp only [hbeq, Bool.or_comm]

/-- `aliceFlipW` maps `w.aliceSet` by `aliceFlip` and preserves `w.bobSet`. -/
theorem GadgetWindow.aliceFlipW_sets (w : GadgetWindow) :
    w.aliceFlipW.aliceSet = w.aliceSet.image aliceFlip ∧ w.aliceFlipW.bobSet = w.bobSet := by
  constructor
  · ext x
    simp only [Finset.mem_image]
    constructor
    · intro hx
      refine ⟨aliceFlip x, ?_, aliceFlip_invol x⟩
      obtain ⟨y, hy⟩ : ∃ y, y ∈ w.bobSet := by
        cases hs : w.shape <;> simp [GadgetWindow.bobSet, hs]
      have h1 : w.aliceFlipW.contains (x, y) = true :=
        (w.aliceFlipW.contains_iff_mem_prod (x, y)).mpr ⟨hx, by
          cases hs : w.shape with
          | horiz => simpa [GadgetWindow.aliceFlipW, GadgetWindow.bobSet, hs] using hy
          | vert =>
              dsimp only [GadgetWindow.aliceFlipW, hs]
              split_ifs <;> simpa [GadgetWindow.bobSet, hs] using hy⟩
      have h2 := w.aliceFlipW_contains (aliceFlip x) y
      rw [aliceFlip_invol] at h2
      rw [h2, w.contains_iff_mem_prod] at h1
      exact h1.1
    · rintro ⟨x', hx', rfl⟩
      obtain ⟨y, hy⟩ : ∃ y, y ∈ w.bobSet := by
        cases hs : w.shape <;> simp [GadgetWindow.bobSet, hs]
      have h1 : w.contains (x', y) = true := (w.contains_iff_mem_prod (x', y)).mpr ⟨hx', hy⟩
      rw [← w.aliceFlipW_contains, w.aliceFlipW.contains_iff_mem_prod] at h1
      exact h1.1
  · cases hs : w.shape with
    | horiz => simp [GadgetWindow.aliceFlipW, GadgetWindow.bobSet, hs]
    | vert =>
        dsimp only [GadgetWindow.aliceFlipW, hs]
        split_ifs <;> simp [GadgetWindow.bobSet, hs]

/-- Explicit closed-form computation of the unique stretched AND/NAND partner triple `(a₀, p₀, q₀)`
for any monochromatic triple `(a₁, p₁, q₁)` (`p₁ < q₁`, `g(a₁, p₁) = g(a₁, q₁)`). -/
def partnerTriple (a1 p1 q1 : Fin 8) : Fin 8 × Fin 8 × Fin 8 :=
  let d := ((p1.val ^^^ q1.val) / 2) % 4
  let delta := if d == 1 then 2 else if d == 2 then 1 else 3
  let a0Hi : Fin 8 := ⟨(a1.val ^^^ (delta * 2)) % 8, Nat.mod_lt _ (by decide)⟩
  let b := gjwGadget a1 p1
  let a0 := if gjwGadget a0Hi p1 == !b then a0Hi else aliceFlip a0Hi
  let cs := (List.finRange 8).filter fun c => gjwGadget a1 c == !b && gjwGadget a0 c == !b
  match cs with
  | c0 :: c1 :: _ => (a0, c0, c1)
  | _ => (a0, ⟨0, by decide⟩, ⟨1, by decide⟩)

/-- Safe partner triple extractor returning `p₀ < q₀` for every `GadgetWindow`
(falling back to `(0, 1)` outside valid monochromatic windows). -/
def safePartner (w : GadgetWindow) : Fin 8 × {pq : Fin 8 × Fin 8 // pq.1 < pq.2} :=
  let t := partnerTriple w.a w.p w.q
  if h : t.2.1 < t.2.2 then
    (t.1, ⟨(t.2.1, t.2.2), h⟩)
  else
    (t.1, ⟨(⟨0, by decide⟩, ⟨1, by decide⟩), by decide⟩)

/-- Directed flip `w ↦ w←` (the stretched `(1, 0)`-input of the unique stretched AND/NAND
containing `w` at `(1, 1)`). -/
def directedLeft (w : GadgetWindow) : GadgetWindow :=
  let sp := safePartner w
  match w.shape with
  | .horiz => ⟨.horiz, w.a, sp.2.1.1, sp.2.1.2, sp.2.2⟩
  | .vert => ⟨.vert, sp.1, w.p, w.q, w.hlt⟩

/-- Directed flip `w ↦ w↖` (the stretched `(0, 0)`-input of the unique stretched AND/NAND
containing `w` at `(1, 1)`). -/
def directedDiag (w : GadgetWindow) : GadgetWindow :=
  let sp := safePartner w
  match w.shape with
  | .horiz => ⟨.horiz, sp.1, sp.2.1.1, sp.2.1.2, sp.2.2⟩
  | .vert => ⟨.vert, sp.1, sp.2.1.1, sp.2.1.2, sp.2.2⟩

/-- Directed flip `w ↦ w↑` (the stretched `(0, 1)`-input of the unique stretched AND/NAND
containing `w` at `(1, 1)`). -/
def directedUp (w : GadgetWindow) : GadgetWindow :=
  let sp := safePartner w
  match w.shape with
  | .horiz => ⟨.horiz, sp.1, w.p, w.q, w.hlt⟩
  | .vert => ⟨.vert, w.a, sp.2.1.1, sp.2.1.2, sp.2.2⟩

/-- Predicate stating that `(w₀₀, w₀₁, w₁₀, w₁₁)` form a valid stretched AND (when `b = true`) or
stretched NAND (when `b = false`) embedding inside `gjwGadget` with `w₁₁` at position `(1, 1)`. -/
def IsStretchedAndNand (b : Bool) (w00 w01 w10 w11 : GadgetWindow) : Prop :=
  w00.shape = w11.shape ∧ w01.shape = w11.shape ∧ w10.shape = w11.shape ∧
  w11.isWindowOf b = true ∧
  w00.isWindowOf (!b) = true ∧ w01.isWindowOf (!b) = true ∧ w10.isWindowOf (!b) = true ∧
  w00.aliceSet = w01.aliceSet ∧ w10.aliceSet = w11.aliceSet ∧
  w00.bobSet = w10.bobSet ∧ w01.bobSet = w11.bobSet ∧
  Disjoint w00.aliceSet w11.aliceSet ∧ Disjoint w00.bobSet w11.bobSet

/-- Decidable check characterizing stretched AND/NAND parameters `(a₀, p₀, q₀)` for a triple
`(a, p, q)`. -/
def isStretchedParamsRaw (b : Bool) (a p q a0 p0 q0 : Fin 8) : Bool :=
  p0 < q0 &&
  a0 != a && p0 != p && p0 != q && q0 != p && q0 != q &&
  gjwGadget a0 p == !b && gjwGadget a0 q == !b &&
  gjwGadget a p0 == !b && gjwGadget a q0 == !b &&
  gjwGadget a0 p0 == !b && gjwGadget a0 q0 == !b

private theorem partnerTriple_valid_decide :
    ∀ (b : Bool) (a p q : Fin 8),
      p < q → gjwGadget a p = b → gjwGadget a q = b →
      let t := partnerTriple a p q
      isStretchedParamsRaw b a p q t.1 t.2.1 t.2.2 = true := by
  decide

private theorem partnerTriple_a0_unique_decide :
    ∀ (a p q a0 : Fin 8),
      (if p < q && (gjwGadget a p == gjwGadget a q) && (a0 != a) &&
          (gjwGadget a0 p == !gjwGadget a p) && (gjwGadget a0 q == !gjwGadget a p) &&
          (2 ≤ ((List.finRange 8).filter fun c =>
            gjwGadget a c == !gjwGadget a p && gjwGadget a0 c == !gjwGadget a p).length)
       then
         (a0 == (partnerTriple a p q).1) &&
         (((List.finRange 8).filter fun c =>
            gjwGadget a c == !gjwGadget a p && gjwGadget a0 c == !gjwGadget a p) ==
          [(partnerTriple a p q).2.1, (partnerTriple a p q).2.2])
       else true) = true := by
  decide

private theorem partnerTriple_unique_fast (b : Bool) (a p q a0 p0 q0 : Fin 8)
    (hlt : p < q) (hap : gjwGadget a p = b) (haq : gjwGadget a q = b)
    (hpar : isStretchedParamsRaw b a p q a0 p0 q0 = true) :
    (a0, p0, q0) = partnerTriple a p q := by
  simp only [isStretchedParamsRaw, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, beq_iff_eq] at hpar
  rcases hpar with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hp0q0, ha0⟩, _⟩, _⟩, _⟩, _⟩, ha0p⟩, ha0q⟩, hap0⟩, haq0⟩, ha0p0⟩, ha0q0⟩
  let pred : Fin 8 → Bool := fun c =>
    gjwGadget a c == !gjwGadget a p && gjwGadget a0 c == !gjwGadget a p
  have hp0_mem : p0 ∈ (List.finRange 8).filter pred := by
    simp [pred, hap, hap0, ha0p0]
  have hq0_mem : q0 ∈ (List.finRange 8).filter pred := by
    simp [pred, hap, haq0, ha0q0]
  have hlen : 2 ≤ ((List.finRange 8).filter pred).length := by
    have hnd : ((List.finRange 8).filter pred).Nodup := (List.nodup_finRange 8).filter pred
    have hsub : ({p0, q0} : Finset (Fin 8)) ⊆ ((List.finRange 8).filter pred).toFinset := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton, List.mem_toFinset] at hx ⊢
      rcases hx with rfl | rfl <;> assumption
    have hc := Finset.card_le_card hsub
    rw [Finset.card_pair (ne_of_lt hp0q0), List.toFinset_card_of_nodup hnd] at hc
    exact hc
  have huniq_raw := partnerTriple_a0_unique_decide a p q a0
  have hcond : (p < q && (gjwGadget a p == gjwGadget a q) && (a0 != a) &&
      (gjwGadget a0 p == !gjwGadget a p) && (gjwGadget a0 q == !gjwGadget a p) &&
      (2 ≤ ((List.finRange 8).filter pred).length)) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne]
    exact ⟨⟨⟨⟨⟨hlt, hap.trans haq.symm⟩, ha0⟩, hap ▸ ha0p⟩, hap ▸ ha0q⟩, hlen⟩
  change (if (p < q && (gjwGadget a p == gjwGadget a q) && (a0 != a) &&
      (gjwGadget a0 p == !gjwGadget a p) && (gjwGadget a0 q == !gjwGadget a p) &&
      (2 ≤ ((List.finRange 8).filter pred).length)) then _ else true) = true at huniq_raw
  rw [hcond] at huniq_raw
  simp only [↓reduceIte] at huniq_raw
  simp only [Bool.and_eq_true, beq_iff_eq] at huniq_raw
  rw [huniq_raw.2] at hp0_mem hq0_mem
  have hlt_t : (partnerTriple a p q).2.1 < (partnerTriple a p q).2.2 := by
    have hv := partnerTriple_valid_decide b a p q hlt hap haq
    simp only [isStretchedParamsRaw, Bool.and_eq_true, decide_eq_true_eq] at hv
    exact hv.1.1.1.1.1.1.1.1.1.1.1
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp0_mem hq0_mem
  rcases hp0_mem with hp1 | hp1 <;> rcases hq0_mem with hq1 | hq1
  · exfalso; exact ne_of_lt hp0q0 (hp1.trans hq1.symm)
  · exact Prod.ext huniq_raw.1 (Prod.ext hp1 hq1)
  · exfalso; rw [hp1, hq1] at hp0q0; omega
  · exfalso; exact ne_of_lt hp0q0 (hp1.trans hq1.symm)

private def partnerTripleDiagInv (a0 p0 q0 : Fin 8) : Fin 8 × Fin 8 × Fin 8 :=
  let d := ((p0.val ^^^ q0.val) / 2) % 4
  let delta := if d == 1 then 2 else if d == 2 then 1 else 3
  let aHi : Fin 8 := ⟨(a0.val ^^^ (delta * 2)) % 8, Nat.mod_lt _ (by decide)⟩
  let b0 := gjwGadget a0 p0
  let a := if gjwGadget aHi p0 == b0 then aHi else aliceFlip aHi
  let cs := (List.finRange 8).filter fun c => gjwGadget a0 c == b0 && gjwGadget a c == !b0
  match cs with
  | c0 :: c1 :: _ => (a, c0, c1)
  | _ => (a, ⟨0, by decide⟩, ⟨1, by decide⟩)

private theorem partnerTriple_invs_decide :
    ∀ (a p q : Fin 8),
      p < q → gjwGadget a p = gjwGadget a q →
      let t := partnerTriple a p q
      (partnerTriple a t.2.1 t.2.2).2 = (p, q) ∧
      (partnerTriple t.1 p q).1 = a ∧
      partnerTripleDiagInv t.1 t.2.1 t.2.2 = (a, p, q) := by
  decide

private theorem partnerTriple_inj_fast (b : Bool) (a₁ p₁ q₁ a₂ p₂ q₂ : Fin 8)
    (hlt₁ : p₁ < q₁) (hlt₂ : p₂ < q₂)
    (h1p : gjwGadget a₁ p₁ = b) (h1q : gjwGadget a₁ q₁ = b)
    (h2p : gjwGadget a₂ p₂ = b) (h2q : gjwGadget a₂ q₂ = b) :
    let t₁ := partnerTriple a₁ p₁ q₁
    let t₂ := partnerTriple a₂ p₂ q₂
    ((a₁, t₁.2.1, t₁.2.2) = (a₂, t₂.2.1, t₂.2.2) → (a₁, p₁, q₁) = (a₂, p₂, q₂)) ∧
    ((t₁.1, p₁, q₁) = (t₂.1, p₂, q₂) → (a₁, p₁, q₁) = (a₂, p₂, q₂)) ∧
    (t₁ = t₂ → (a₁, p₁, q₁) = (a₂, p₂, q₂)) := by
  have hi1 := partnerTriple_invs_decide a₁ p₁ q₁ hlt₁ (h1p.trans h1q.symm)
  have hi2 := partnerTriple_invs_decide a₂ p₂ q₂ hlt₂ (h2p.trans h2q.symm)
  refine ⟨?_, ?_, ?_⟩
  · intro heq
    rcases Prod.mk.inj heq with ⟨ha, hpq⟩
    rcases Prod.mk.inj hpq with ⟨hp, hq⟩
    have hback : (p₁, q₁) = (p₂, q₂) := by
      rw [← hi1.1, ← hi2.1, hp, hq, ha]
    exact Prod.ext ha hback
  · intro heq
    rcases Prod.mk.inj heq with ⟨ha0, hpq⟩
    rcases Prod.mk.inj hpq with ⟨hp, hq⟩
    have hback : a₁ = a₂ := by
      rw [← hi1.2.1, ← hi2.2.1, ha0, hp, hq]
    exact Prod.ext hback (Prod.ext hp hq)
  · intro heq
    rw [← hi1.2.2, ← hi2.2.2, heq]

private theorem safePartner_eq_partnerTriple {b : Bool} {w : GadgetWindow}
    (hw : w.isWindowOf b = true) :
    (safePartner w).1 = (partnerTriple w.a w.p w.q).1 ∧
    (safePartner w).2.1.1 = (partnerTriple w.a w.p w.q).2.1 ∧
    (safePartner w).2.1.2 = (partnerTriple w.a w.p w.q).2.2 := by
  have hwb := (GadgetWindow.isWindowOf_iff b w).mp hw
  have hv := partnerTriple_valid_decide b w.a w.p w.q w.hlt hwb.1 hwb.2
  simp only [isStretchedParamsRaw, Bool.and_eq_true, decide_eq_true_eq] at hv
  have hlt : (partnerTriple w.a w.p w.q).2.1 < (partnerTriple w.a w.p w.q).2.2 :=
    hv.1.1.1.1.1.1.1.1.1.1.1
  simp [safePartner, hlt]

/-- Every `b`-window `w` satisfies the full stretched AND/NAND rectangle-grid specification with
`(w↖, w↑, w←, w)`. -/
theorem directed_isStretchedAndNand (b : Bool) (w : GadgetWindow) (hw : w.isWindowOf b = true) :
    IsStretchedAndNand b (directedDiag w) (directedUp w) (directedLeft w) w := by
  have hwb := (GadgetWindow.isWindowOf_iff b w).mp hw
  have hsp_eq := safePartner_eq_partnerTriple hw
  have hv := partnerTriple_valid_decide b w.a w.p w.q w.hlt hwb.1 hwb.2
  simp only [isStretchedParamsRaw, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, beq_iff_eq] at hv
  rcases hv with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, ha0⟩, hp0p⟩, hp0q⟩, hq0p⟩, hq0q⟩, ha0p⟩, ha0q⟩, hap0⟩, haq0⟩, ha0p0⟩, ha0q0⟩
  rw [← hsp_eq.1] at ha0 ha0p ha0q ha0p0 ha0q0
  rw [← hsp_eq.2.1] at hp0p hp0q hap0 ha0p0
  rw [← hsp_eq.2.2] at hq0p hq0q haq0 ha0q0
  have hshL : (directedLeft w).shape = w.shape := by cases hs : w.shape <;> simp [directedLeft, hs]
  have hshD : (directedDiag w).shape = w.shape := by cases hs : w.shape <;> simp [directedDiag, hs]
  have hshU : (directedUp w).shape = w.shape := by cases hs : w.shape <;> simp [directedUp, hs]
  have hwD : (directedDiag w).isWindowOf (!b) = true := by
    rw [GadgetWindow.isWindowOf_iff]
    cases hs : w.shape <;> simp [directedDiag, hs, ha0p0, ha0q0]
  have hwU : (directedUp w).isWindowOf (!b) = true := by
    rw [GadgetWindow.isWindowOf_iff]
    cases hs : w.shape <;> simp [directedUp, hs, ha0p, ha0q, hap0, haq0]
  have hwL : (directedLeft w).isWindowOf (!b) = true := by
    rw [GadgetWindow.isWindowOf_iff]
    cases hs : w.shape <;> simp [directedLeft, hs, ha0p, ha0q, hap0, haq0]
  refine ⟨hshD, hshU, hshL, hw, hwD, hwU, hwL, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · cases hs : w.shape <;> simp [directedDiag, directedUp, GadgetWindow.aliceSet, hs]
  · cases hs : w.shape <;> simp [directedLeft, GadgetWindow.aliceSet, hs]
  · cases hs : w.shape <;> simp [directedDiag, directedLeft, GadgetWindow.bobSet, hs]
  · cases hs : w.shape <;> simp [directedUp, GadgetWindow.bobSet, hs]
  · cases hs : w.shape
    · simp [directedDiag, GadgetWindow.aliceSet, hs, ha0]
    · simp only [directedDiag, GadgetWindow.aliceSet, hs, Finset.disjoint_left, Finset.mem_insert,
        Finset.mem_singleton]
      intro x hx1 hx2
      rcases hx1 with rfl | rfl <;> rcases hx2 with h | h
      · exact hp0p h
      · exact hp0q h
      · exact hq0p h
      · exact hq0q h
  · cases hs : w.shape
    · simp only [directedDiag, GadgetWindow.bobSet, hs, Finset.disjoint_left, Finset.mem_insert,
        Finset.mem_singleton]
      intro x hx1 hx2
      rcases hx1 with rfl | rfl <;> rcases hx2 with h | h
      · exact hp0p h
      · exact hp0q h
      · exact hq0p h
      · exact hq0q h
    · simp [directedDiag, GadgetWindow.bobSet, hs, ha0]

/-- **GJW16 Section 5.1–5.2 (Uniqueness of Stretched AND/NAND Embeddings):**
every `b`-window `w` is the `(1, 1)`-corner of a **unique** stretched AND/NAND embedding inside
`gjwGadget`, namely `(directedDiag w, directedUp w, directedLeft w, w)`. -/
theorem stretched_embedding_unique (b : Bool) (w w00 w01 w10 : GadgetWindow)
    (h : IsStretchedAndNand b w00 w01 w10 w) :
    w00 = directedDiag w ∧ w01 = directedUp w ∧ w10 = directedLeft w := by
  rcases h with ⟨hs00, hs01, hs10, hw, hw00, hw01, hw10, ha0, ha1, hb0, hb1, hda, hdb⟩
  have hwb := (GadgetWindow.isWindowOf_iff b w).mp hw
  have hsp_eq := safePartner_eq_partnerTriple hw
  have heqPair : ∀ {x₁ y₁ x₂ y₂ : Fin 8}, x₁ < y₁ → x₂ < y₂ →
      ({x₁, y₁} : Finset (Fin 8)) = {x₂, y₂} → x₁ = x₂ ∧ y₁ = y₂ := by
    intro x₁ y₁ x₂ y₂ hlt1 hlt2 hset
    have hx1 : x₁ ∈ ({x₂, y₂} : Finset (Fin 8)) := hset ▸ Finset.mem_insert_self x₁ {y₁}
    have hy1 : y₁ ∈ ({x₂, y₂} : Finset (Fin 8)) :=
      hset ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y₁)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx1 hy1
    rcases hx1 with rfl | rfl <;> rcases hy1 with rfl | rfl <;> first | exact ⟨rfl, rfl⟩ | omega
  cases hs : w.shape with
  | horiz =>
      have hs00' : w00.shape = .horiz := hs00.trans hs
      have hs01' : w01.shape = .horiz := hs01.trans hs
      have hs10' : w10.shape = .horiz := hs10.trans hs
      have ha0_eq : w00.a = w01.a := by
        simpa [GadgetWindow.aliceSet, hs00', hs01'] using ha0
      have ha1_eq : w10.a = w.a := by
        simpa [GadgetWindow.aliceSet, hs10', hs] using ha1
      have hbp0 : w00.p = w10.p ∧ w00.q = w10.q :=
        heqPair w00.hlt w10.hlt (by simpa [GadgetWindow.bobSet, hs00', hs10'] using hb0)
      have hbp1 : w01.p = w.p ∧ w01.q = w.q :=
        heqPair w01.hlt w.hlt (by simpa [GadgetWindow.bobSet, hs01', hs] using hb1)
      have hane : w00.a ≠ w.a := by
        simpa [GadgetWindow.aliceSet, hs00', hs] using hda
      have hbpne : w00.p ≠ w.p ∧ w00.p ≠ w.q ∧ w00.q ≠ w.p ∧ w00.q ≠ w.q := by
        simp only [GadgetWindow.bobSet, hs00', hs, Finset.disjoint_left, Finset.mem_insert,
          Finset.mem_singleton] at hdb
        exact ⟨fun h => hdb (Or.inl rfl) (Or.inl h), fun h => hdb (Or.inl rfl) (Or.inr h),
          fun h => hdb (Or.inr rfl) (Or.inl h), fun h => hdb (Or.inr rfl) (Or.inr h)⟩
      have hw00' := (GadgetWindow.isWindowOf_iff (!b) w00).mp hw00
      have hw01' := (GadgetWindow.isWindowOf_iff (!b) w01).mp hw01
      have hw10' := (GadgetWindow.isWindowOf_iff (!b) w10).mp hw10
      rw [← ha0_eq, hbp1.1, hbp1.2] at hw01'
      rw [ha1_eq, ← hbp0.1, ← hbp0.2] at hw10'
      have hpar : isStretchedParamsRaw b w.a w.p w.q w00.a w00.p w00.q = true := by
        simp [isStretchedParamsRaw, w00.hlt, hane, hbpne.1, hbpne.2.1, hbpne.2.2.1, hbpne.2.2.2,
          hw00'.1, hw00'.2, hw01'.1, hw01'.2, hw10'.1, hw10'.2]
      have hu := partnerTriple_unique_fast b w.a w.p w.q w00.a w00.p w00.q w.hlt hwb.1 hwb.2 hpar
      have ha : w00.a = (safePartner w).1 := (congrArg Prod.fst hu).trans hsp_eq.1.symm
      have hp : w00.p = (safePartner w).2.1.1 :=
        (congrArg (fun t => t.2.1) hu).trans hsp_eq.2.1.symm
      have hq : w00.q = (safePartner w).2.1.2 :=
        (congrArg (fun t => t.2.2) hu).trans hsp_eq.2.2.symm
      refine ⟨?_, ?_, ?_⟩
      · ext <;> simp [directedDiag, hs, hs00', ha, hp, hq]
      · ext <;> simp [directedUp, hs, hs01', ← ha0_eq, ha, hbp1.1, hbp1.2]
      · ext <;> simp [directedLeft, hs, hs10', ha1_eq, ← hbp0.1, ← hbp0.2, hp, hq]
  | vert =>
      have hs00' : w00.shape = .vert := hs00.trans hs
      have hs01' : w01.shape = .vert := hs01.trans hs
      have hs10' : w10.shape = .vert := hs10.trans hs
      have hb0_eq : w00.a = w10.a := by
        simpa [GadgetWindow.bobSet, hs00', hs10'] using hb0
      have hb1_eq : w01.a = w.a := by
        simpa [GadgetWindow.bobSet, hs01', hs] using hb1
      have hap0 : w00.p = w01.p ∧ w00.q = w01.q :=
        heqPair w00.hlt w01.hlt (by simpa [GadgetWindow.aliceSet, hs00', hs01'] using ha0)
      have hap1 : w10.p = w.p ∧ w10.q = w.q :=
        heqPair w10.hlt w.hlt (by simpa [GadgetWindow.aliceSet, hs10', hs] using ha1)
      have hbne : w00.a ≠ w.a := by
        simpa [GadgetWindow.bobSet, hs00', hs] using hdb
      have hapne : w00.p ≠ w.p ∧ w00.p ≠ w.q ∧ w00.q ≠ w.p ∧ w00.q ≠ w.q := by
        simp only [GadgetWindow.aliceSet, hs00', hs, Finset.disjoint_left, Finset.mem_insert,
          Finset.mem_singleton] at hda
        exact ⟨fun h => hda (Or.inl rfl) (Or.inl h), fun h => hda (Or.inl rfl) (Or.inr h),
          fun h => hda (Or.inr rfl) (Or.inl h), fun h => hda (Or.inr rfl) (Or.inr h)⟩
      have hw00' := (GadgetWindow.isWindowOf_iff (!b) w00).mp hw00
      have hw01' := (GadgetWindow.isWindowOf_iff (!b) w01).mp hw01
      have hw10' := (GadgetWindow.isWindowOf_iff (!b) w10).mp hw10
      rw [hb1_eq, ← hap0.1, ← hap0.2] at hw01'
      rw [← hb0_eq, hap1.1, hap1.2] at hw10'
      have hpar : isStretchedParamsRaw b w.a w.p w.q w00.a w00.p w00.q = true := by
        simp [isStretchedParamsRaw, w00.hlt, hbne, hapne.1, hapne.2.1, hapne.2.2.1, hapne.2.2.2,
          hw00'.1, hw00'.2, hw01'.1, hw01'.2, hw10'.1, hw10'.2]
      have hu := partnerTriple_unique_fast b w.a w.p w.q w00.a w00.p w00.q w.hlt hwb.1 hwb.2 hpar
      have ha : w00.a = (safePartner w).1 := (congrArg Prod.fst hu).trans hsp_eq.1.symm
      have hp : w00.p = (safePartner w).2.1.1 :=
        (congrArg (fun t => t.2.1) hu).trans hsp_eq.2.1.symm
      have hq : w00.q = (safePartner w).2.1.2 :=
        (congrArg (fun t => t.2.2) hu).trans hsp_eq.2.2.symm
      refine ⟨?_, ?_, ?_⟩
      · ext <;> simp [directedDiag, hs, hs00', ha, hp, hq]
      · ext <;> simp [directedUp, hs, hs01', hb1_eq, ← hap0.1, ← hap0.2, hp, hq]
      · ext <;> simp [directedLeft, hs, hs10', ← hb0_eq, ha, hap1.1, hap1.2]

/-- **GJW16 Fact 6 (Single-Gadget Bijectivity):** all three directed flips `directedLeft`,
`directedDiag`, and `directedUp` (as well as `aliceFlipW`) are bijections between `windowsOf b`
and `windowsOf (!b)`. -/
theorem directed_flips_bijective (b : Bool) :
    Set.BijOn directedLeft (windowsOf b : Set GadgetWindow) (windowsOf (!b) : Set GadgetWindow) ∧
    Set.BijOn directedDiag (windowsOf b : Set GadgetWindow) (windowsOf (!b) : Set GadgetWindow) ∧
    Set.BijOn directedUp (windowsOf b : Set GadgetWindow) (windowsOf (!b) : Set GadgetWindow) ∧
    Set.BijOn GadgetWindow.aliceFlipW (windowsOf b : Set GadgetWindow) (windowsOf (!b) : Set GadgetWindow) := by
  have mkBij : ∀ f : GadgetWindow → GadgetWindow,
      (∀ w ∈ windowsOf b, f w ∈ windowsOf (!b)) →
      (∀ w₁ ∈ windowsOf b, ∀ w₂ ∈ windowsOf b, f w₁ = f w₂ → w₁ = w₂) →
      Set.BijOn f (windowsOf b : Set GadgetWindow) (windowsOf (!b) : Set GadgetWindow) := by
    intro f hmaps hinj
    have hcard : (windowsOf b).card = (windowsOf (!b)).card := by
      rw [windowsOf_card, windowsOf_card]
    have himg : (windowsOf b).image f = windowsOf (!b) :=
      Finset.eq_of_subset_of_card_le
        (Finset.image_subset_iff.mpr hmaps)
        (by rw [Finset.card_image_of_injOn (fun x hx y hy h => hinj x hx y hy h), hcard])
    refine ⟨fun w hw => hmaps w hw, fun w₁ hw₁ w₂ hw₂ h => hinj w₁ hw₁ w₂ hw₂ h, fun w' hw' => ?_⟩
    have hm : w' ∈ (windowsOf b).image f := himg ▸ hw'
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hm
    exact ⟨w, hw, rfl⟩
  refine ⟨mkBij directedLeft ?_ ?_, mkBij directedDiag ?_ ?_, mkBij directedUp ?_ ?_,
    mkBij GadgetWindow.aliceFlipW ?_ ?_⟩
  · intro w hw
    exact (mem_windowsOf (!b) _).mpr (directed_isStretchedAndNand b w ((mem_windowsOf b _).mp hw)).2.2.2.2.2.2.1
  · intro w₁ hw₁ w₂ hw₂ h
    have h1 := (mem_windowsOf b _).mp hw₁
    have h2 := (mem_windowsOf b _).mp hw₂
    have hwb1 := (GadgetWindow.isWindowOf_iff b w₁).mp h1
    have hwb2 := (GadgetWindow.isWindowOf_iff b w₂).mp h2
    have hsp1 := safePartner_eq_partnerTriple h1
    have hsp2 := safePartner_eq_partnerTriple h2
    have hsh : w₁.shape = w₂.shape := by
      have hsh1 := (directed_isStretchedAndNand b w₁ h1).2.2.1
      have hsh2 := (directed_isStretchedAndNand b w₂ h2).2.2.1
      rw [← hsh1, h, hsh2]
    have hinj := partnerTriple_inj_fast b w₁.a w₁.p w₁.q w₂.a w₂.p w₂.q
      w₁.hlt w₂.hlt hwb1.1 hwb1.2 hwb2.1 hwb2.2
    cases hs1 : w₁.shape with
    | horiz =>
        have hs2 : w₂.shape = .horiz := hsh.symm.trans hs1
        have ha : w₁.a = w₂.a := by simpa [directedLeft, hs1, hs2] using congrArg GadgetWindow.a h
        have hp : (partnerTriple w₁.a w₁.p w₁.q).2.1 = (partnerTriple w₂.a w₂.p w₂.q).2.1 := by
          rw [← hsp1.2.1, ← hsp2.2.1]; simpa [directedLeft, hs1, hs2] using congrArg GadgetWindow.p h
        have hq : (partnerTriple w₁.a w₁.p w₁.q).2.2 = (partnerTriple w₂.a w₂.p w₂.q).2.2 := by
          rw [← hsp1.2.2, ← hsp2.2.2]; simpa [directedLeft, hs1, hs2] using congrArg GadgetWindow.q h
        have htr := hinj.1 (Prod.ext ha (Prod.ext hp hq))
        rcases Prod.mk.inj htr with ⟨ha', hpq⟩
        rcases Prod.mk.inj hpq with ⟨hp', hq'⟩
        exact GadgetWindow.ext hsh ha' hp' hq'
    | vert =>
        have hs2 : w₂.shape = .vert := hsh.symm.trans hs1
        have ha : (partnerTriple w₁.a w₁.p w₁.q).1 = (partnerTriple w₂.a w₂.p w₂.q).1 := by
          rw [← hsp1.1, ← hsp2.1]; simpa [directedLeft, hs1, hs2] using congrArg GadgetWindow.a h
        have hp : w₁.p = w₂.p := by simpa [directedLeft, hs1, hs2] using congrArg GadgetWindow.p h
        have hq : w₁.q = w₂.q := by simpa [directedLeft, hs1, hs2] using congrArg GadgetWindow.q h
        have htr := hinj.2.1 (Prod.ext ha (Prod.ext hp hq))
        rcases Prod.mk.inj htr with ⟨ha', hpq⟩
        rcases Prod.mk.inj hpq with ⟨hp', hq'⟩
        exact GadgetWindow.ext hsh ha' hp' hq'
  · intro w hw
    exact (mem_windowsOf (!b) _).mpr (directed_isStretchedAndNand b w ((mem_windowsOf b _).mp hw)).2.2.2.2.1
  · intro w₁ hw₁ w₂ hw₂ h
    have h1 := (mem_windowsOf b _).mp hw₁
    have h2 := (mem_windowsOf b _).mp hw₂
    have hwb1 := (GadgetWindow.isWindowOf_iff b w₁).mp h1
    have hwb2 := (GadgetWindow.isWindowOf_iff b w₂).mp h2
    have hsp1 := safePartner_eq_partnerTriple h1
    have hsp2 := safePartner_eq_partnerTriple h2
    have hsh : w₁.shape = w₂.shape := by
      have hsh1 := (directed_isStretchedAndNand b w₁ h1).1
      have hsh2 := (directed_isStretchedAndNand b w₂ h2).1
      rw [← hsh1, h, hsh2]
    have hinj := partnerTriple_inj_fast b w₁.a w₁.p w₁.q w₂.a w₂.p w₂.q
      w₁.hlt w₂.hlt hwb1.1 hwb1.2 hwb2.1 hwb2.2
    have ha : (partnerTriple w₁.a w₁.p w₁.q).1 = (partnerTriple w₂.a w₂.p w₂.q).1 := by
      rw [← hsp1.1, ← hsp2.1]
      have := congrArg GadgetWindow.a h
      cases hs1 : w₁.shape <;> cases hs2 : w₂.shape <;> simp [directedDiag, hs1, hs2] at this ⊢ <;> exact this
    have hp : (partnerTriple w₁.a w₁.p w₁.q).2.1 = (partnerTriple w₂.a w₂.p w₂.q).2.1 := by
      rw [← hsp1.2.1, ← hsp2.2.1]
      have := congrArg GadgetWindow.p h
      cases hs1 : w₁.shape <;> cases hs2 : w₂.shape <;> simp [directedDiag, hs1, hs2] at this ⊢ <;> exact this
    have hq : (partnerTriple w₁.a w₁.p w₁.q).2.2 = (partnerTriple w₂.a w₂.p w₂.q).2.2 := by
      rw [← hsp1.2.2, ← hsp2.2.2]
      have := congrArg GadgetWindow.q h
      cases hs1 : w₁.shape <;> cases hs2 : w₂.shape <;> simp [directedDiag, hs1, hs2] at this ⊢ <;> exact this
    have htr := hinj.2.2 (Prod.ext ha (Prod.ext hp hq))
    rcases Prod.mk.inj htr with ⟨ha', hpq⟩
    rcases Prod.mk.inj hpq with ⟨hp', hq'⟩
    exact GadgetWindow.ext hsh ha' hp' hq'
  · intro w hw
    exact (mem_windowsOf (!b) _).mpr (directed_isStretchedAndNand b w ((mem_windowsOf b _).mp hw)).2.2.2.2.2.1
  · intro w₁ hw₁ w₂ hw₂ h
    have h1 := (mem_windowsOf b _).mp hw₁
    have h2 := (mem_windowsOf b _).mp hw₂
    have hwb1 := (GadgetWindow.isWindowOf_iff b w₁).mp h1
    have hwb2 := (GadgetWindow.isWindowOf_iff b w₂).mp h2
    have hsp1 := safePartner_eq_partnerTriple h1
    have hsp2 := safePartner_eq_partnerTriple h2
    have hsh : w₁.shape = w₂.shape := by
      have hsh1 := (directed_isStretchedAndNand b w₁ h1).2.1
      have hsh2 := (directed_isStretchedAndNand b w₂ h2).2.1
      rw [← hsh1, h, hsh2]
    have hinj := partnerTriple_inj_fast b w₁.a w₁.p w₁.q w₂.a w₂.p w₂.q
      w₁.hlt w₂.hlt hwb1.1 hwb1.2 hwb2.1 hwb2.2
    cases hs1 : w₁.shape with
    | horiz =>
        have hs2 : w₂.shape = .horiz := hsh.symm.trans hs1
        have ha : (partnerTriple w₁.a w₁.p w₁.q).1 = (partnerTriple w₂.a w₂.p w₂.q).1 := by
          rw [← hsp1.1, ← hsp2.1]; simpa [directedUp, hs1, hs2] using congrArg GadgetWindow.a h
        have hp : w₁.p = w₂.p := by simpa [directedUp, hs1, hs2] using congrArg GadgetWindow.p h
        have hq : w₁.q = w₂.q := by simpa [directedUp, hs1, hs2] using congrArg GadgetWindow.q h
        have htr := hinj.2.1 (Prod.ext ha (Prod.ext hp hq))
        rcases Prod.mk.inj htr with ⟨ha', hpq⟩
        rcases Prod.mk.inj hpq with ⟨hp', hq'⟩
        exact GadgetWindow.ext hsh ha' hp' hq'
    | vert =>
        have hs2 : w₂.shape = .vert := hsh.symm.trans hs1
        have ha : w₁.a = w₂.a := by simpa [directedUp, hs1, hs2] using congrArg GadgetWindow.a h
        have hp : (partnerTriple w₁.a w₁.p w₁.q).2.1 = (partnerTriple w₂.a w₂.p w₂.q).2.1 := by
          rw [← hsp1.2.1, ← hsp2.2.1]; simpa [directedUp, hs1, hs2] using congrArg GadgetWindow.p h
        have hq : (partnerTriple w₁.a w₁.p w₁.q).2.2 = (partnerTriple w₂.a w₂.p w₂.q).2.2 := by
          rw [← hsp1.2.2, ← hsp2.2.2]; simpa [directedUp, hs1, hs2] using congrArg GadgetWindow.q h
        have htr := hinj.1 (Prod.ext ha (Prod.ext hp hq))
        rcases Prod.mk.inj htr with ⟨ha', hpq⟩
        rcases Prod.mk.inj hpq with ⟨hp', hq'⟩
        exact GadgetWindow.ext hsh ha' hp' hq'
  · intro w hw
    exact (mem_windowsOf (!b) _).mpr (GadgetWindow.aliceFlipW_isWindowOf b w ((mem_windowsOf b _).mp hw))
  · intro w₁ _ w₂ _ h
    have h' := congrArg GadgetWindow.aliceFlipW h
    simpa using h'

/-- Cut-and-paste output guarantee for the `1-vs-3` Lemma: if `w` is a `b`-window,
`(x, y) ∈ directedDiag w`, and `(x', y') ∈ w`, then both crossed pairs `(x, y')` and `(x', y)`
evaluate to `!b` under `gjwGadget`. -/
theorem directedDiag_cut_and_paste {b : Bool} {w : GadgetWindow} (hw : w.isWindowOf b = true)
    {x y x' y' : Fin 8}
    (h1 : (directedDiag w).contains (x, y) = true)
    (h2 : w.contains (x', y') = true) :
    gjwGadget x y' = !b ∧ gjwGadget x' y = !b := by
  have hst := directed_isStretchedAndNand b w hw
  rcases hst with ⟨_, _, _, _, _, hw01, hw10, ha0, ha1, hb0, hb1, _, _⟩
  rw [GadgetWindow.contains_iff_mem_prod] at h1 h2
  have hxy' : (directedUp w).contains (x, y') = true :=
    ((directedUp w).contains_iff_mem_prod (x, y')).mpr ⟨ha0 ▸ h1.1, hb1 ▸ h2.2⟩
  have hx'y : (directedLeft w).contains (x', y) = true :=
    ((directedLeft w).contains_iff_mem_prod (x', y)).mpr ⟨ha1.symm ▸ h2.1, hb0.symm ▸ h1.2⟩
  obtain ⟨bit1, hbit1⟩ := ((directedUp w).contains_iff_exists_bit (x, y')).mp hxy'
  obtain ⟨bit2, hbit2⟩ := ((directedLeft w).contains_iff_exists_bit (x', y)).mp hx'y
  have g1 := GadgetWindow.gadget_eq_of_isWindowOf hw01 bit1
  have g2 := GadgetWindow.gadget_eq_of_isWindowOf hw10 bit2
  rw [hbit1] at g1
  rw [hbit2] at g2
  exact ⟨g1, g2⟩

/-- Every `b`-input `xy ∈ g⁻¹(b)` lies in exactly `6` windows of `windowsOf b`, and every distinct
pair `(u, v)` sharing a row or column in `g⁻¹(b)` lies in exactly `1` window of `windowsOf b`. -/
theorem window_membership_counts :
    (∀ (b : Bool) (u : Fin 8 × Fin 8), gjwGadget u.1 u.2 = b →
      ((windowsOf b).filter fun w => w.contains u = true).card = 6) ∧
    (∀ (b : Bool) (u v : Fin 8 × Fin 8), gjwGadget u.1 u.2 = b → gjwGadget v.1 v.2 = b →
      u ≠ v → (u.1 = v.1 ∨ u.2 = v.2) →
      ((windowsOf b).filter fun w => w.contains u = true ∧ w.contains v = true).card = 1) ∧
    (∀ (b : Bool) (u v : Fin 8 × Fin 8),
      u ≠ v → ¬ (u.1 = v.1 ∨ u.2 = v.2) →
      ((windowsOf b).filter fun w => w.contains u = true ∧ w.contains v = true).card = 0) := by
  refine ⟨?_, ?_, ?_⟩
  · intro b u hu
    let H := (windowsOf b).filter fun w => w.shape = .horiz ∧ w.contains u = true
    let V := (windowsOf b).filter fun w => w.shape = .vert ∧ w.contains u = true
    have hunion : ((windowsOf b).filter fun w => w.contains u = true) = H ∪ V := by
      ext w
      simp only [H, V, Finset.mem_filter, Finset.mem_union]
      cases w.shape <;> simp
    have hdisj : Disjoint H V := by
      rw [Finset.disjoint_left]
      intro w h1 h2
      simp only [H, V, Finset.mem_filter] at h1 h2
      exact absurd (h1.2.1.symm.trans h2.2.1) (by decide)
    have hH : H.card = 3 := by
      let rowOther := (Finset.univ.filter fun y : Fin 8 => gjwGadget u.1 y = b).erase u.2
      have hcardR : rowOther.card = 3 := by
        rw [Finset.card_erase_of_mem (by simp [hu]), gjwGadget_balanced.2.1 b u.1]
      rw [← hcardR]
      refine Finset.card_bij (fun w _ => if w.p = u.2 then w.q else w.p) ?_ ?_ ?_
      · intro w hw
        simp only [H, Finset.mem_filter, mem_windowsOf] at hw
        have hwb := (GadgetWindow.isWindowOf_iff b w).mp hw.1
        have hcont := (w.contains_iff_mem_prod u).mp hw.2.2
        simp only [GadgetWindow.aliceSet, GadgetWindow.bobSet, hw.2.1, Finset.mem_singleton,
          Finset.mem_insert] at hcont
        rw [← hcont.1] at hwb
        simp only [rowOther, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
        split_ifs with hp
        · exact ⟨(ne_of_lt w.hlt).symm.trans_eq hp |>.symm |> fun h => h.symm, hwb.2⟩
        · rcases hcont.2 with h | h
          · exact absurd h.symm hp
          · exact ⟨ne_of_lt (h ▸ w.hlt), hwb.1⟩
      · intro w₁ hw₁ w₂ hw₂ h
        simp only [H, Finset.mem_filter] at hw₁ hw₂
        have hc1 := (w₁.contains_iff_mem_prod u).mp hw₁.2.2
        have hc2 := (w₂.contains_iff_mem_prod u).mp hw₂.2.2
        simp only [GadgetWindow.aliceSet, GadgetWindow.bobSet, hw₁.2.1, hw₂.2.1,
          Finset.mem_singleton, Finset.mem_insert] at hc1 hc2
        have hsh : w₁.shape = w₂.shape := hw₁.2.1.trans hw₂.2.1.symm
        have ha : w₁.a = w₂.a := hc1.1.symm.trans hc2.1
        split_ifs at h with hp1 hp2 hp2
        · exact GadgetWindow.ext hsh ha (hp1.trans hp2.symm) h
        · have hq2 : u.2 = w₂.q := hc2.2.resolve_left (Ne.symm hp2)
          have hlt1 := w₁.hlt; have hlt2 := w₂.hlt; omega
        · have hq1 : u.2 = w₁.q := hc1.2.resolve_left (Ne.symm hp1)
          have hlt1 := w₁.hlt; have hlt2 := w₂.hlt; omega
        · have hq1 : u.2 = w₁.q := hc1.2.resolve_left (Ne.symm hp1)
          have hq2 : u.2 = w₂.q := hc2.2.resolve_left (Ne.symm hp2)
          exact GadgetWindow.ext hsh ha h (hq1.symm.trans hq2)
      · intro y hy
        simp only [rowOther, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and] at hy
        by_cases hlt : u.2 < y
        · refine ⟨⟨.horiz, u.1, u.2, y, hlt⟩, ?_, by simp⟩
          dsimp only [H]
          rw [Finset.mem_filter, mem_windowsOf, GadgetWindow.isWindowOf_iff]
          exact ⟨⟨hu, hy.2⟩, rfl, by simp [GadgetWindow.contains]⟩
        · have hlt' : y < u.2 := lt_of_le_of_ne (not_lt.mp hlt) hy.1
          refine ⟨⟨.horiz, u.1, y, u.2, hlt'⟩, ?_, by simp [hy.1]⟩
          dsimp only [H]
          rw [Finset.mem_filter, mem_windowsOf, GadgetWindow.isWindowOf_iff]
          exact ⟨⟨hy.2, hu⟩, rfl, by simp [GadgetWindow.contains]⟩
    have hV : V.card = 3 := by
      let colOther := (Finset.univ.filter fun x : Fin 8 => gjwGadget x u.2 = b).erase u.1
      have hcardC : colOther.card = 3 := by
        rw [Finset.card_erase_of_mem (by simp [hu]), gjwGadget_balanced.2.2 b u.2]
      rw [← hcardC]
      refine Finset.card_bij (fun w _ => if w.p = u.1 then w.q else w.p) ?_ ?_ ?_
      · intro w hw
        simp only [V, Finset.mem_filter, mem_windowsOf] at hw
        have hwb := (GadgetWindow.isWindowOf_iff b w).mp hw.1
        have hcont := (w.contains_iff_mem_prod u).mp hw.2.2
        simp only [GadgetWindow.aliceSet, GadgetWindow.bobSet, hw.2.1, Finset.mem_singleton,
          Finset.mem_insert] at hcont
        rw [← hcont.2, gjwGadget_symm, gjwGadget_symm u.2] at hwb
        simp only [colOther, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
        split_ifs with hp
        · exact ⟨(ne_of_lt (hp ▸ w.hlt)).symm, hwb.2⟩
        · rcases hcont.1 with h | h
          · exact absurd h.symm hp
          · exact ⟨ne_of_lt (h ▸ w.hlt), hwb.1⟩
      · intro w₁ hw₁ w₂ hw₂ h
        simp only [V, Finset.mem_filter] at hw₁ hw₂
        have hc1 := (w₁.contains_iff_mem_prod u).mp hw₁.2.2
        have hc2 := (w₂.contains_iff_mem_prod u).mp hw₂.2.2
        simp only [GadgetWindow.aliceSet, GadgetWindow.bobSet, hw₁.2.1, hw₂.2.1,
          Finset.mem_singleton, Finset.mem_insert] at hc1 hc2
        have hsh : w₁.shape = w₂.shape := hw₁.2.1.trans hw₂.2.1.symm
        have ha : w₁.a = w₂.a := hc1.2.symm.trans hc2.2
        split_ifs at h with hp1 hp2 hp2
        · exact GadgetWindow.ext hsh ha (hp1.trans hp2.symm) h
        · have hq2 : u.1 = w₂.q := hc2.1.resolve_left (Ne.symm hp2)
          have hlt1 := w₁.hlt; have hlt2 := w₂.hlt; omega
        · have hq1 : u.1 = w₁.q := hc1.1.resolve_left (Ne.symm hp1)
          have hlt1 := w₁.hlt; have hlt2 := w₂.hlt; omega
        · have hq1 : u.1 = w₁.q := hc1.1.resolve_left (Ne.symm hp1)
          have hq2 : u.1 = w₂.q := hc2.1.resolve_left (Ne.symm hp2)
          exact GadgetWindow.ext hsh ha h (hq1.symm.trans hq2)
      · intro x hx
        simp only [colOther, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and] at hx
        by_cases hlt : u.1 < x
        · refine ⟨⟨.vert, u.2, u.1, x, hlt⟩, ?_, by simp⟩
          dsimp only [V]
          rw [Finset.mem_filter, mem_windowsOf, GadgetWindow.isWindowOf_iff]
          exact ⟨⟨by rw [gjwGadget_symm]; exact hu, by rw [gjwGadget_symm]; exact hx.2⟩,
            rfl, by simp [GadgetWindow.contains]⟩
        · have hlt' : x < u.1 := lt_of_le_of_ne (not_lt.mp hlt) hx.1
          refine ⟨⟨.vert, u.2, x, u.1, hlt'⟩, ?_, by simp [hx.1]⟩
          dsimp only [V]
          rw [Finset.mem_filter, mem_windowsOf, GadgetWindow.isWindowOf_iff]
          exact ⟨⟨by rw [gjwGadget_symm]; exact hx.2, by rw [gjwGadget_symm]; exact hu⟩,
            rfl, by simp [GadgetWindow.contains]⟩
    rw [hunion, Finset.card_union_of_disjoint hdisj, hH, hV]
  · intro b u v hu hv hne hrc
    rcases hrc with hrow | hcol
    · have hyne : u.2 ≠ v.2 := fun hy => hne (Prod.ext hrow hy)
      let p0 := if u.2 < v.2 then u.2 else v.2
      let q0 := if u.2 < v.2 then v.2 else u.2
      have hlt0 : p0 < q0 := by
        dsimp only [p0, q0]; split_ifs with h
        · exact h
        · exact lt_of_le_of_ne (not_lt.mp h) hyne.symm
      let w0 : GadgetWindow := ⟨.horiz, u.1, p0, q0, hlt0⟩
      have hset : ((windowsOf b).filter fun w => w.contains u = true ∧ w.contains v = true) = {w0} := by
        ext w
        simp only [Finset.mem_filter, mem_windowsOf, Finset.mem_singleton]
        constructor
        · rintro ⟨_, hcu, hcv⟩
          rw [GadgetWindow.contains_iff_mem_prod] at hcu hcv
          cases hs : w.shape with
          | vert =>
              simp only [GadgetWindow.bobSet, hs, Finset.mem_singleton] at hcu hcv
              exact absurd (hcu.2.trans hcv.2.symm) hyne
          | horiz =>
              simp only [GadgetWindow.aliceSet, GadgetWindow.bobSet, hs, Finset.mem_singleton,
                Finset.mem_insert] at hcu hcv
              have hltw := w.hlt
              exact GadgetWindow.ext hs hcu.1.symm
                (by apply Fin.ext; dsimp only [w0, p0]
                    rcases hcu.2 with h1 | h1 <;> rcases hcv.2 with h2 | h2 <;> split_ifs <;> omega)
                (by apply Fin.ext; dsimp only [w0, q0]
                    rcases hcu.2 with h1 | h1 <;> rcases hcv.2 with h2 | h2 <;> split_ifs <;> omega)
        · rintro rfl
          refine ⟨?_, ?_, ?_⟩
          · rw [GadgetWindow.isWindowOf_iff]
            dsimp only [w0, p0, q0]
            split_ifs
            · exact ⟨hu, by rw [hrow]; exact hv⟩
            · exact ⟨by rw [hrow]; exact hv, hu⟩
          · dsimp only [w0, p0, q0, GadgetWindow.contains]; split_ifs <;> simp
          · dsimp only [w0, p0, q0, GadgetWindow.contains]; split_ifs <;> simp [hrow]
      rw [hset, Finset.card_singleton]
    · have hxne : u.1 ≠ v.1 := fun hx => hne (Prod.ext hx hcol)
      let p0 := if u.1 < v.1 then u.1 else v.1
      let q0 := if u.1 < v.1 then v.1 else u.1
      have hlt0 : p0 < q0 := by
        dsimp only [p0, q0]; split_ifs with h
        · exact h
        · exact lt_of_le_of_ne (not_lt.mp h) hxne.symm
      let w0 : GadgetWindow := ⟨.vert, u.2, p0, q0, hlt0⟩
      have hset : ((windowsOf b).filter fun w => w.contains u = true ∧ w.contains v = true) = {w0} := by
        ext w
        simp only [Finset.mem_filter, mem_windowsOf, Finset.mem_singleton]
        constructor
        · rintro ⟨_, hcu, hcv⟩
          rw [GadgetWindow.contains_iff_mem_prod] at hcu hcv
          cases hs : w.shape with
          | horiz =>
              simp only [GadgetWindow.aliceSet, hs, Finset.mem_singleton] at hcu hcv
              exact absurd (hcu.1.trans hcv.1.symm) hxne
          | vert =>
              simp only [GadgetWindow.aliceSet, GadgetWindow.bobSet, hs, Finset.mem_singleton,
                Finset.mem_insert] at hcu hcv
              have hltw := w.hlt
              exact GadgetWindow.ext hs hcu.2.symm
                (by apply Fin.ext; dsimp only [w0, p0]
                    rcases hcu.1 with h1 | h1 <;> rcases hcv.1 with h2 | h2 <;> split_ifs <;> omega)
                (by apply Fin.ext; dsimp only [w0, q0]
                    rcases hcu.1 with h1 | h1 <;> rcases hcv.1 with h2 | h2 <;> split_ifs <;> omega)
        · rintro rfl
          refine ⟨?_, ?_, ?_⟩
          · rw [GadgetWindow.isWindowOf_iff]
            dsimp only [w0, p0, q0]
            split_ifs
            · exact ⟨by rw [gjwGadget_symm]; exact hu, by rw [gjwGadget_symm, hcol]; exact hv⟩
            · exact ⟨by rw [gjwGadget_symm, hcol]; exact hv, by rw [gjwGadget_symm]; exact hu⟩
          · dsimp only [w0, p0, q0, GadgetWindow.contains]; split_ifs <;> simp
          · dsimp only [w0, p0, q0, GadgetWindow.contains]; split_ifs <;> simp [hcol]
      rw [hset, Finset.card_singleton]
  · intro b u v _ hnot
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro w _ ⟨hcu, hcv⟩
    rw [GadgetWindow.contains_iff_mem_prod] at hcu hcv
    cases hs : w.shape with
    | horiz =>
        simp only [GadgetWindow.aliceSet, hs, Finset.mem_singleton] at hcu hcv
        exact hnot (Or.inl (hcu.1.trans hcv.1.symm))
    | vert =>
        simp only [GadgetWindow.bobSet, hs, Finset.mem_singleton] at hcu hcv
        exact hnot (Or.inr (hcu.2.trans hcv.2.symm))

/-- The smaller `4 × 4` gadget `g₄(x, y) = x₁ ⊕ y₁ ⊕ (x₂ ∧ y₂)` from `[She11, GP14]`. -/
def gadget4 (x y : Fin 4) : Bool :=
  xor (xor (x.val % 2 == 1) (y.val % 2 == 1)) ((x.val / 2 == 1) && (y.val / 2 == 1))

/-- **Negative Control (`4 × 4` Gadget Refutation):** the smaller `4 × 4` gadget `x₁ ⊕ y₁ ⊕ x₂y₂`
admits ZERO horizontal `2 × 4` stretched AND or NAND embeddings (each row has only `2` zeros and
`2` ones, whereas a stretched AND/NAND requires a monochromatic row of length `4`). -/
theorem gadget4_no_stretched_and_nand :
    ∀ (b : Bool) (r0 r1 c0 c1 c2 c3 : Fin 4),
      r0 ≠ r1 → c0 ≠ c1 → c0 ≠ c2 → c0 ≠ c3 → c1 ≠ c2 → c1 ≠ c3 → c2 ≠ c3 →
      ¬ (gadget4 r1 c2 = b ∧ gadget4 r1 c3 = b ∧
         gadget4 r1 c0 = !b ∧ gadget4 r1 c1 = !b ∧
         gadget4 r0 c0 = !b ∧ gadget4 r0 c1 = !b ∧
         gadget4 r0 c2 = !b ∧ gadget4 r0 c3 = !b) := by
  decide

/-! ## Section 3: Digraphs `G⁰`/`G¹`, Explicit `L = 192` Eulerian Tours, and `Claim 12` -/

/-- Non-self-loop directed edge predicate in `G^b` (`GJW16 Definition 10`). -/
def isGadgetEdge (b : Bool) (u v : Fin 8 × Fin 8) : Bool :=
  (u != v) && (gjwGadget u.1 u.2 == b) && (gjwGadget v.1 v.2 == b) &&
    ((u.1 == v.1) || (u.2 == v.2))

private def eulerTour0Code (n : Nat) : Nat :=
  match n / 16 with
  | 0 => match n % 16 with
    | 0 => 0 | 1 => 48 | 2 => 54 | 3 => 53 | 4 => 54 | 5 => 51 | 6 => 54 | 7 => 48
    | 8 => 53 | 9 => 51 | 10 => 53 | 11 => 48 | 12 => 51 | 13 => 48 | 14 => 32 | 15 => 48 | _ => 0
  | 1 => match n % 16 with
    | 0 => 16 | 1 => 48 | 2 => 0 | 3 => 32 | 4 => 39 | 5 => 63 | 6 => 60 | 7 => 63
    | 8 => 58 | 9 => 63 | 10 => 57 | 11 => 63 | 12 => 39 | 13 => 37 | 14 => 53 | 15 => 37 | _ => 0
  | 2 => match n % 16 with
    | 0 => 39 | 1 => 34 | 2 => 58 | 3 => 60 | 4 => 58 | 5 => 57 | 6 => 60 | 7 => 57
    | 8 => 58 | 9 => 34 | 10 => 39 | 11 => 32 | 12 => 37 | 13 => 34 | 14 => 37 | 15 => 32 | _ => 0
  | 3 => match n % 16 with
    | 0 => 34 | 1 => 32 | 2 => 16 | 3 => 32 | 4 => 0 | 5 => 16 | 6 => 23 | 7 => 63
    | 8 => 23 | 9 => 39 | 10 => 23 | 11 => 20 | 12 => 60 | 13 => 44 | 14 => 60 | 15 => 20 | _ => 0
  | 4 => match n % 16 with
    | 0 => 44 | 1 => 46 | 2 => 54 | 3 => 46 | 4 => 44 | 5 => 43 | 6 => 51 | 7 => 43
    | 8 => 46 | 9 => 43 | 10 => 44 | 11 => 41 | 12 => 57 | 13 => 41 | 14 => 46 | 15 => 41 | _ => 0
  | 5 => match n % 16 with
    | 0 => 44 | 1 => 20 | 2 => 23 | 3 => 19 | 4 => 51 | 5 => 19 | 6 => 43 | 7 => 41
    | 8 => 43 | 9 => 19 | 10 => 23 | 11 => 16 | 12 => 20 | 13 => 19 | 14 => 20 | 15 => 16 | _ => 0
  | 6 => match n % 16 with
    | 0 => 19 | 1 => 16 | 2 => 0 | 3 => 6 | 4 => 54 | 5 => 30 | 6 => 54 | 7 => 6
    | 8 => 46 | 9 => 30 | 10 => 46 | 11 => 6 | 12 => 30 | 13 => 29 | 14 => 53 | 15 => 29 | _ => 0
  | 7 => match n % 16 with
    | 0 => 37 | 1 => 29 | 2 => 30 | 3 => 26 | 4 => 58 | 5 => 26 | 6 => 34 | 7 => 26
    | 8 => 30 | 9 => 25 | 10 => 57 | 11 => 25 | 12 => 41 | 13 => 25 | 14 => 30 | 15 => 6 | _ => 0
  | 8 => match n % 16 with
    | 0 => 4 | 1 => 60 | 2 => 4 | 3 => 44 | 4 => 4 | 5 => 20 | 6 => 4 | 7 => 6
    | 8 => 2 | 9 => 58 | 10 => 2 | 11 => 34 | 12 => 2 | 13 => 26 | 14 => 29 | 15 => 26 | _ => 0
  | 9 => match n % 16 with
    | 0 => 25 | 1 => 29 | 2 => 25 | 3 => 9 | 4 => 57 | 5 => 9 | 6 => 41 | 7 => 9
    | 8 => 15 | 9 => 63 | 10 => 15 | 11 => 39 | 12 => 15 | 13 => 23 | 14 => 15 | 15 => 13 | _ => 0
  | 10 => match n % 16 with
    | 0 => 53 | 1 => 13 | 2 => 37 | 3 => 13 | 4 => 29 | 5 => 13 | 6 => 15 | 7 => 11
    | 8 => 51 | 9 => 11 | 10 => 43 | 11 => 11 | 12 => 19 | 13 => 11 | 14 => 15 | 15 => 9 | _ => 0
  | 11 => match n % 16 with
    | 0 => 13 | 1 => 11 | 2 => 13 | 3 => 9 | 4 => 11 | 5 => 9 | 6 => 25 | 7 => 26
    | 8 => 2 | 9 => 6 | 10 => 0 | 11 => 4 | 12 => 2 | 13 => 4 | 14 => 0 | 15 => 2 | _ => 0
  | _ => 0

private def eulerVisitSlotNat (n : Nat) : Nat :=
  match n / 16 with
  | 0 => match n % 16 with
    | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 0 | 4 => 1 | 5 => 0 | 6 => 2 | 7 => 1
    | 8 => 1 | 9 => 1 | 10 => 2 | 11 => 2 | 12 => 2 | 13 => 3 | 14 => 0 | 15 => 4 | _ => 0
  | 1 => match n % 16 with
    | 0 => 0 | 1 => 5 | 2 => 1 | 3 => 1 | 4 => 0 | 5 => 0 | 6 => 0 | 7 => 1
    | 8 => 0 | 9 => 2 | 10 => 0 | 11 => 3 | 12 => 1 | 13 => 0 | 14 => 3 | 15 => 1 | _ => 0
  | 2 => match n % 16 with
    | 0 => 2 | 1 => 0 | 2 => 1 | 3 => 1 | 4 => 2 | 5 => 1 | 6 => 2 | 7 => 2
    | 8 => 3 | 9 => 1 | 10 => 3 | 11 => 2 | 12 => 2 | 13 => 2 | 14 => 3 | 15 => 3 | _ => 0
  | 3 => match n % 16 with
    | 0 => 3 | 1 => 4 | 2 => 1 | 3 => 5 | 4 => 2 | 5 => 2 | 6 => 0 | 7 => 4
    | 8 => 1 | 9 => 4 | 10 => 2 | 11 => 0 | 12 => 3 | 13 => 0 | 14 => 4 | 15 => 1 | _ => 0
  | 4 => match n % 16 with
    | 0 => 1 | 1 => 0 | 2 => 3 | 3 => 1 | 4 => 2 | 5 => 0 | 6 => 3 | 7 => 1
    | 8 => 2 | 9 => 2 | 10 => 3 | 11 => 0 | 12 => 3 | 13 => 1 | 14 => 3 | 15 => 2 | _ => 0
  | 5 => match n % 16 with
    | 0 => 4 | 1 => 2 | 2 => 3 | 3 => 0 | 4 => 4 | 5 => 1 | 6 => 3 | 7 => 3
    | 8 => 4 | 9 => 2 | 10 => 4 | 11 => 3 | 12 => 3 | 13 => 3 | 14 => 4 | 15 => 4 | _ => 0
  | 6 => match n % 16 with
    | 0 => 4 | 1 => 5 | 2 => 3 | 3 => 0 | 4 => 4 | 5 => 0 | 6 => 5 | 7 => 1
    | 8 => 4 | 9 => 1 | 10 => 5 | 11 => 2 | 12 => 2 | 13 => 0 | 14 => 4 | 15 => 1 | _ => 0
  | 7 => match n % 16 with
    | 0 => 4 | 1 => 2 | 2 => 3 | 3 => 0 | 4 => 4 | 5 => 1 | 6 => 4 | 7 => 2
    | 8 => 4 | 9 => 0 | 10 => 4 | 11 => 1 | 12 => 4 | 13 => 2 | 14 => 5 | 15 => 3 | _ => 0
  | 8 => match n % 16 with
    | 0 => 0 | 1 => 5 | 2 => 1 | 3 => 5 | 4 => 2 | 5 => 5 | 6 => 3 | 7 => 4
    | 8 => 0 | 9 => 5 | 10 => 1 | 11 => 5 | 12 => 2 | 13 => 3 | 14 => 3 | 15 => 4 | _ => 0
  | 9 => match n % 16 with
    | 0 => 3 | 1 => 4 | 2 => 4 | 3 => 0 | 4 => 5 | 5 => 1 | 6 => 5 | 7 => 2
    | 8 => 0 | 9 => 5 | 10 => 1 | 11 => 5 | 12 => 2 | 13 => 5 | 14 => 3 | 15 => 0 | _ => 0
  | 10 => match n % 16 with
    | 0 => 5 | 1 => 1 | 2 => 5 | 3 => 2 | 4 => 5 | 5 => 3 | 6 => 4 | 7 => 0
    | 8 => 5 | 9 => 1 | 10 => 5 | 11 => 2 | 12 => 5 | 13 => 3 | 14 => 5 | 15 => 3 | _ => 0
  | 11 => match n % 16 with
    | 0 => 4 | 1 => 4 | 2 => 5 | 3 => 4 | 4 => 5 | 5 => 5 | 6 => 5 | 7 => 5
    | 8 => 3 | 9 => 5 | 10 => 4 | 11 => 4 | 12 => 4 | 13 => 5 | 14 => 5 | 15 => 5 | _ => 0
  | _ => 0

private def eulerVisitIdxNat (code k : Nat) : Nat :=
  match code / 8 with
  | 0 => match code % 8 with
    | 0 => match k with | 0 => 0 | 1 => 18 | 2 => 52 | 3 => 98 | 4 => 186 | 5 => 190 | _ => 0
    | 2 => match k with | 0 => 136 | 1 => 138 | 2 => 140 | 3 => 184 | 4 => 188 | 5 => 191 | _ => 0
    | 4 => match k with | 0 => 128 | 1 => 130 | 2 => 132 | 3 => 134 | 4 => 187 | 5 => 189 | _ => 0
    | 6 => match k with | 0 => 99 | 1 => 103 | 2 => 107 | 3 => 127 | 4 => 135 | 5 => 185 | _ => 0
    | _ => 0
  | 1 => match code % 8 with
    | 1 => match k with | 0 => 147 | 1 => 149 | 2 => 151 | 3 => 175 | 4 => 179 | 5 => 181 | _ => 0
    | 3 => match k with | 0 => 167 | 1 => 169 | 2 => 171 | 3 => 173 | 4 => 177 | 5 => 180 | _ => 0
    | 5 => match k with | 0 => 159 | 1 => 161 | 2 => 163 | 3 => 165 | 4 => 176 | 5 => 178 | _ => 0
    | 7 => match k with | 0 => 152 | 1 => 154 | 2 => 156 | 3 => 158 | 4 => 166 | 5 => 174 | _ => 0
    | _ => 0
  | 2 => match code % 8 with
    | 0 => match k with | 0 => 16 | 1 => 50 | 2 => 53 | 3 => 91 | 4 => 95 | 5 => 97 | _ => 0
    | 3 => match k with | 0 => 83 | 1 => 85 | 2 => 89 | 3 => 93 | 4 => 96 | 5 => 172 | _ => 0
    | 4 => match k with | 0 => 59 | 1 => 63 | 2 => 81 | 3 => 92 | 4 => 94 | 5 => 133 | _ => 0
    | 7 => match k with | 0 => 54 | 1 => 56 | 2 => 58 | 3 => 82 | 4 => 90 | 5 => 157 | _ => 0
    | _ => 0
  | 3 => match code % 8 with
    | 1 => match k with | 0 => 121 | 1 => 123 | 2 => 125 | 3 => 144 | 4 => 146 | 5 => 182 | _ => 0
    | 2 => match k with | 0 => 115 | 1 => 117 | 2 => 119 | 3 => 141 | 4 => 143 | 5 => 183 | _ => 0
    | 5 => match k with | 0 => 109 | 1 => 111 | 2 => 113 | 3 => 142 | 4 => 145 | 5 => 164 | _ => 0
    | 6 => match k with | 0 => 101 | 1 => 105 | 2 => 108 | 3 => 114 | 4 => 120 | 5 => 126 | _ => 0
    | _ => 0
  | 4 => match code % 8 with
    | 0 => match k with | 0 => 14 | 1 => 19 | 2 => 43 | 3 => 47 | 4 => 49 | 5 => 51 | _ => 0
    | 2 => match k with | 0 => 33 | 1 => 41 | 2 => 45 | 3 => 48 | 4 => 118 | 5 => 139 | _ => 0
    | 5 => match k with | 0 => 29 | 1 => 31 | 2 => 44 | 3 => 46 | 4 => 112 | 5 => 162 | _ => 0
    | 7 => match k with | 0 => 20 | 1 => 28 | 2 => 32 | 3 => 42 | 4 => 57 | 5 => 155 | _ => 0
    | _ => 0
  | 5 => match code % 8 with
    | 1 => match k with | 0 => 75 | 1 => 77 | 2 => 79 | 3 => 87 | 4 => 124 | 5 => 150 | _ => 0
    | 3 => match k with | 0 => 69 | 1 => 71 | 2 => 73 | 3 => 86 | 4 => 88 | 5 => 170 | _ => 0
    | 4 => match k with | 0 => 61 | 1 => 64 | 2 => 68 | 3 => 74 | 4 => 80 | 5 => 131 | _ => 0
    | 6 => match k with | 0 => 65 | 1 => 67 | 2 => 72 | 3 => 78 | 4 => 104 | 5 => 106 | _ => 0
    | _ => 0
  | 6 => match code % 8 with
    | 0 => match k with | 0 => 1 | 1 => 7 | 2 => 11 | 3 => 13 | 4 => 15 | 5 => 17 | _ => 0
    | 3 => match k with | 0 => 5 | 1 => 9 | 2 => 12 | 3 => 70 | 4 => 84 | 5 => 168 | _ => 0
    | 5 => match k with | 0 => 3 | 1 => 8 | 2 => 10 | 3 => 30 | 4 => 110 | 5 => 160 | _ => 0
    | 6 => match k with | 0 => 2 | 1 => 4 | 2 => 6 | 3 => 66 | 4 => 100 | 5 => 102 | _ => 0
    | _ => 0
  | 7 => match code % 8 with
    | 1 => match k with | 0 => 26 | 1 => 37 | 2 => 39 | 3 => 76 | 4 => 122 | 5 => 148 | _ => 0
    | 2 => match k with | 0 => 24 | 1 => 34 | 2 => 36 | 3 => 40 | 4 => 116 | 5 => 137 | _ => 0
    | 4 => match k with | 0 => 22 | 1 => 35 | 2 => 38 | 3 => 60 | 4 => 62 | 5 => 129 | _ => 0
    | 7 => match k with | 0 => 21 | 1 => 23 | 2 => 25 | 3 => 27 | 4 => 55 | 5 => 153 | _ => 0
    | _ => 0
  | _ => 0

/-- Explicit `L = 192` Eulerian tour `v₀, ..., v₁₉₁` on `G^b` (`G¹` obtained from `G⁰` via the
digraph isomorphism `(x, y) ↦ (aliceFlip x, y)`). -/
def eulerTour (b : Bool) (i : Fin 192) : Fin 8 × Fin 8 :=
  let code := eulerTour0Code i.val
  let x0 : Fin 8 := ⟨(code / 8) % 8, Nat.mod_lt _ (by decide)⟩
  let y0 : Fin 8 := ⟨code % 8, Nat.mod_lt _ (by decide)⟩
  if b then (aliceFlip x0, y0) else (x0, y0)

/-- Cyclic successor `i + 1 (mod 192)` on `Fin 192`. -/
def next192 (i : Fin 192) : Fin 192 :=
  ⟨(i.val + 1) % 192, Nat.mod_lt _ (by decide)⟩

/-- Cyclic addition `i + j (mod 192)` on `Fin 192`. -/
def add192 (i j : Fin 192) : Fin 192 :=
  ⟨(i.val + j.val) % 192, Nat.mod_lt _ (by decide)⟩

/-- Cyclic addition on `Fin 192` is bijective in its first argument. -/
theorem add192_right_bijective (j : Fin 192) : Function.Bijective (fun i : Fin 192 => add192 i j) := by
  refine Finite.injective_iff_bijective.mp fun i₁ i₂ h => ?_
  have hv : (i₁.val + j.val) % 192 = (i₂.val + j.val) % 192 := congrArg Fin.val h
  exact Fin.ext (by omega)

/-- Cyclic addition on `Fin 192` is bijective in its second argument. -/
theorem add192_left_bijective (i : Fin 192) : Function.Bijective (fun j : Fin 192 => add192 i j) := by
  refine Finite.injective_iff_bijective.mp fun j₁ j₂ h => ?_
  have hv : (i.val + j₁.val) % 192 = (i.val + j₂.val) % 192 := congrArg Fin.val h
  exact Fin.ext (by omega)

private def eulerVisitSlot (i : Fin 192) : Fin 6 :=
  ⟨eulerVisitSlotNat i.val % 6, Nat.mod_lt _ (by decide)⟩

private def eulerVisitIdx (b : Bool) (u : Fin 8 × Fin 8) (k : Fin 6) : Fin 192 :=
  let u0x := if b then aliceFlip u.1 else u.1
  let code := u0x.val * 8 + u.2.val
  ⟨eulerVisitIdxNat code k.val % 192, Nat.mod_lt _ (by decide)⟩

private def eulerFindEdge (b : Bool) (u v : Fin 8 × Fin 8) : Fin 192 :=
  if eulerTour b (next192 (eulerVisitIdx b u ⟨0, by decide⟩)) == v then
    eulerVisitIdx b u ⟨0, by decide⟩
  else if eulerTour b (next192 (eulerVisitIdx b u ⟨1, by decide⟩)) == v then
    eulerVisitIdx b u ⟨1, by decide⟩
  else if eulerTour b (next192 (eulerVisitIdx b u ⟨2, by decide⟩)) == v then
    eulerVisitIdx b u ⟨2, by decide⟩
  else if eulerTour b (next192 (eulerVisitIdx b u ⟨3, by decide⟩)) == v then
    eulerVisitIdx b u ⟨3, by decide⟩
  else if eulerTour b (next192 (eulerVisitIdx b u ⟨4, by decide⟩)) == v then
    eulerVisitIdx b u ⟨4, by decide⟩
  else eulerVisitIdx b u ⟨5, by decide⟩

private def idx192 (hi : Fin 12) (lo : Fin 16) : Fin 192 :=
  ⟨hi.val * 16 + lo.val, by have := hi.isLt; have := lo.isLt; omega⟩

private theorem idx192_surj (i : Fin 192) :
    idx192 ⟨i.val / 16, by have := i.isLt; omega⟩ ⟨i.val % 16, Nat.mod_lt _ (by decide)⟩ = i :=
  Fin.ext (by dsimp only [idx192]; omega)

private theorem eulerTour0_hi_lo_decide :
    ∀ (hi : Fin 12) (lo : Fin 16),
      let i := idx192 hi lo
      gjwGadget (eulerTour false i).1 (eulerTour false i).2 = false ∧
      isGadgetEdge false (eulerTour false i) (eulerTour false (next192 i)) = true ∧
      eulerVisitIdx false (eulerTour false i) (eulerVisitSlot i) = i ∧
      eulerFindEdge false (eulerTour false i) (eulerTour false (next192 i)) = i := by
  decide

private theorem eulerTour0_visit_decide :
    ∀ (ux uy : Fin 8) (k : Fin 6),
      gjwGadget ux uy = false →
      eulerTour false (eulerVisitIdx false (ux, uy) k) = (ux, uy) ∧
      eulerVisitSlot (eulerVisitIdx false (ux, uy) k) = k := by
  decide

private theorem eulerTour0_edge_decide :
    ∀ (ux uy vx vy : Fin 8),
      gjwGadget ux uy = false →
      isGadgetEdge false (ux, uy) (vx, vy) = true →
      eulerTour false (eulerFindEdge false (ux, uy) (vx, vy)) = (ux, uy) ∧
      eulerTour false (next192 (eulerFindEdge false (ux, uy) (vx, vy))) = (vx, vy) := by
  decide

private theorem eulerTour0_fast_decide :
    (∀ i : Fin 192, gjwGadget (eulerTour false i).1 (eulerTour false i).2 = false) ∧
    (∀ i : Fin 192, isGadgetEdge false (eulerTour false i) (eulerTour false (next192 i)) = true) ∧
    (∀ i : Fin 192, eulerVisitIdx false (eulerTour false i) (eulerVisitSlot i) = i) ∧
    (∀ (u : Fin 8 × Fin 8), gjwGadget u.1 u.2 = false → ∀ k : Fin 6,
      eulerTour false (eulerVisitIdx false u k) = u ∧
      eulerVisitSlot (eulerVisitIdx false u k) = k) ∧
    (∀ i : Fin 192, eulerFindEdge false (eulerTour false i) (eulerTour false (next192 i)) = i) ∧
    (∀ (u : Fin 8 × Fin 8), gjwGadget u.1 u.2 = false →
      ∀ (v : Fin 8 × Fin 8), isGadgetEdge false u v = true →
        eulerTour false (eulerFindEdge false u v) = u ∧
        eulerTour false (next192 (eulerFindEdge false u v)) = v) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; rw [← idx192_surj i]; exact (eulerTour0_hi_lo_decide _ _).1
  · intro i; rw [← idx192_surj i]; exact (eulerTour0_hi_lo_decide _ _).2.1
  · intro i; rw [← idx192_surj i]; exact (eulerTour0_hi_lo_decide _ _).2.2.1
  · rintro ⟨ux, uy⟩ hu k; exact eulerTour0_visit_decide ux uy k hu
  · intro i; rw [← idx192_surj i]; exact (eulerTour0_hi_lo_decide _ _).2.2.2
  · rintro ⟨ux, uy⟩ hu ⟨vx, vy⟩ he; exact eulerTour0_edge_decide ux uy vx vy hu he

private theorem eulerTour_true_eq (i : Fin 192) :
    eulerTour true i = (aliceFlip (eulerTour false i).1, (eulerTour false i).2) := rfl

private theorem isGadgetEdge_aliceFlip (u v : Fin 8 × Fin 8) :
    isGadgetEdge true (aliceFlip u.1, u.2) (aliceFlip v.1, v.2) = isGadgetEdge false u v := by
  have h1 : ((aliceFlip u.1, u.2) != (aliceFlip v.1, v.2)) = (u != v) := by
    by_cases h : u = v
    · subst h; simp
    · have h' : (aliceFlip u.1, u.2) ≠ (aliceFlip v.1, v.2) := by
        intro heq; rcases Prod.mk.inj heq with ⟨hx, hy⟩
        exact h (Prod.ext (aliceFlip_injective hx) hy)
      exact (bne_iff_ne.mpr h').trans (bne_iff_ne.mpr h).symm
  have h2 : (aliceFlip u.1 == aliceFlip v.1) = (u.1 == v.1) := by
    by_cases h : u.1 = v.1
    · rw [h]; simp
    · have h' : aliceFlip u.1 ≠ aliceFlip v.1 := fun heq => h (aliceFlip_injective heq)
      exact (beq_eq_false_iff_ne.mpr h').trans (beq_eq_false_iff_ne.mpr h).symm
  simp only [isGadgetEdge, h1, h2, gjwGadget_aliceFlip]
  cases gjwGadget u.1 u.2 <;> cases gjwGadget v.1 v.2 <;> rfl

/-- Kernel-checked verification of the explicit `L = 192` Eulerian tours on `G⁰` and `G¹`:
every vertex lies in `g⁻¹(b)`, every step is a non-self-loop edge of `G^b`, all `192` edges are
distinct (covering all `192` non-self-loop edges of `G^b`), and every vertex of `G^b` is visited
exactly `6` times. -/
theorem eulerTour_verified :
    (∀ (b : Bool) (i : Fin 192), gjwGadget (eulerTour b i).1 (eulerTour b i).2 = b) ∧
    (∀ (b : Bool) (i : Fin 192), isGadgetEdge b (eulerTour b i) (eulerTour b (next192 i)) = true) ∧
    (∀ (b : Bool) (i j : Fin 192),
      eulerTour b i = eulerTour b j → eulerTour b (next192 i) = eulerTour b (next192 j) → i = j) ∧
    (∀ (b : Bool) (u : Fin 8 × Fin 8), gjwGadget u.1 u.2 = b →
      (Finset.univ.filter fun i : Fin 192 => eulerTour b i = u).card = 6) ∧
    (∀ (b : Bool) (u v : Fin 8 × Fin 8),
      (Finset.univ.filter fun i : Fin 192 =>
        eulerTour b i = u ∧ eulerTour b (next192 i) = v).card =
        if isGadgetEdge b u v then 1 else 0) := by
  have h1 : ∀ (b : Bool) (i : Fin 192), gjwGadget (eulerTour b i).1 (eulerTour b i).2 = b := by
    intro b i; cases b
    · exact eulerTour0_fast_decide.1 i
    · rw [eulerTour_true_eq, gjwGadget_aliceFlip, eulerTour0_fast_decide.1 i]; rfl
  have h2 : ∀ (b : Bool) (i : Fin 192),
      isGadgetEdge b (eulerTour b i) (eulerTour b (next192 i)) = true := by
    intro b i; cases b
    · exact eulerTour0_fast_decide.2.1 i
    · rw [eulerTour_true_eq, eulerTour_true_eq, isGadgetEdge_aliceFlip]
      exact eulerTour0_fast_decide.2.1 i
  have h3 : ∀ (b : Bool) (i j : Fin 192),
      eulerTour b i = eulerTour b j → eulerTour b (next192 i) = eulerTour b (next192 j) → i = j := by
    intro b i j h_ij h_nij
    cases b
    · have hi := eulerTour0_fast_decide.2.2.2.2.1 i
      have hj := eulerTour0_fast_decide.2.2.2.2.1 j
      rw [← hi, ← hj, h_ij, h_nij]
    · rw [eulerTour_true_eq, eulerTour_true_eq] at h_ij h_nij
      have h0 : eulerTour false i = eulerTour false j :=
        Prod.ext (aliceFlip_injective (Prod.mk.inj h_ij).1) (Prod.mk.inj h_ij).2
      have h0n : eulerTour false (next192 i) = eulerTour false (next192 j) :=
        Prod.ext (aliceFlip_injective (Prod.mk.inj h_nij).1) (Prod.mk.inj h_nij).2
      have hi := eulerTour0_fast_decide.2.2.2.2.1 i
      have hj := eulerTour0_fast_decide.2.2.2.2.1 j
      rw [← hi, ← hj, h0, h0n]
  have h4 : ∀ (b : Bool) (u : Fin 8 × Fin 8), gjwGadget u.1 u.2 = b →
      (Finset.univ.filter fun i : Fin 192 => eulerTour b i = u).card = 6 := by
    intro b u hu
    let u0 : Fin 8 × Fin 8 := if b then (aliceFlip u.1, u.2) else u
    have hu0 : gjwGadget u0.1 u0.2 = false := by
      cases b <;> simp [u0, hu]
    have hfilt : (Finset.univ.filter fun i : Fin 192 => eulerTour b i = u) =
        (Finset.univ.filter fun i : Fin 192 => eulerTour false i = u0) := by
      ext i
      cases b
      · simp [u0]
      · rw [Finset.mem_filter, Finset.mem_filter]
        simp only [Finset.mem_univ, true_and, eulerTour_true_eq, u0, ↓reduceIte]
        constructor
        · intro heq
          have hx := congrArg Prod.fst heq
          have hy := congrArg Prod.snd heq
          exact Prod.ext (by rw [← hx, aliceFlip_invol]) hy
        · intro heq
          have hx := congrArg Prod.fst heq
          have hy := congrArg Prod.snd heq
          exact Prod.ext (by rw [hx, aliceFlip_invol]) hy
    rw [hfilt]
    have hcard : (Finset.univ.filter fun i : Fin 192 => eulerTour false i = u0).card =
        (Finset.univ : Finset (Fin 6)).card := by
      refine Finset.card_bij (fun i _ => eulerVisitSlot i) (fun _ _ => Finset.mem_univ _) ?_ ?_
      · intro i₁ hi₁ i₂ hi₂ heq
        have h1' : eulerTour false i₁ = u0 := (Finset.mem_filter.mp hi₁).2
        have h2' : eulerTour false i₂ = u0 := (Finset.mem_filter.mp hi₂).2
        have hb1 := eulerTour0_fast_decide.2.2.1 i₁
        have hb2 := eulerTour0_fast_decide.2.2.1 i₂
        rw [h1'] at hb1; rw [h2'] at hb2
        rw [← hb1, ← hb2, heq]
      · intro k _
        refine ⟨eulerVisitIdx false u0 k, ?_, (eulerTour0_fast_decide.2.2.2.1 u0 hu0 k).2⟩
        simp [(eulerTour0_fast_decide.2.2.2.1 u0 hu0 k).1]
    rw [hcard, Finset.card_univ, Fintype.card_fin]
  have h5 : ∀ (b : Bool) (u v : Fin 8 × Fin 8),
      (Finset.univ.filter fun i : Fin 192 =>
        eulerTour b i = u ∧ eulerTour b (next192 i) = v).card =
        if isGadgetEdge b u v then 1 else 0 := by
    intro b u v
    by_cases he : isGadgetEdge b u v = true
    · simp only [he, ↓reduceIte]
      let u0 : Fin 8 × Fin 8 := if b then (aliceFlip u.1, u.2) else u
      let v0 : Fin 8 × Fin 8 := if b then (aliceFlip v.1, v.2) else v
      have he0 : isGadgetEdge false u0 v0 = true := by
        cases b
        · exact he
        · have h' := isGadgetEdge_aliceFlip (aliceFlip u.1, u.2) (aliceFlip v.1, v.2)
          simpa [u0, v0, aliceFlip_invol, he] using h'.symm
      have hu0 : gjwGadget u0.1 u0.2 = false := by
        simp only [isGadgetEdge, Bool.and_eq_true, beq_iff_eq] at he0
        exact he0.1.1.2
      let i0 := eulerFindEdge false u0 v0
      have hi0_0 := eulerTour0_fast_decide.2.2.2.2.2 u0 hu0 v0 he0
      have hi0 : eulerTour b i0 = u ∧ eulerTour b (next192 i0) = v := by
        cases b
        · exact hi0_0
        · rw [eulerTour_true_eq, eulerTour_true_eq, hi0_0.1, hi0_0.2]
          simp [u0, v0]
      have hsing : (Finset.univ.filter fun i : Fin 192 =>
          eulerTour b i = u ∧ eulerTour b (next192 i) = v) = {i0} := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨fun h => h3 b i i0 (h.1.trans hi0.1.symm) (h.2.trans hi0.2.symm),
          fun h => h ▸ hi0⟩
      rw [hsing, Finset.card_singleton]
    · have hef : isGadgetEdge b u v = false := Bool.eq_false_iff.mpr he
      simp only [hef, Bool.false_eq_true, ↓reduceIte]
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro i _ ⟨hu', hv'⟩
      have := h2 b i
      rw [hu', hv'] at this
      exact he this
  exact ⟨h1, h2, h3, h4, h5⟩

/-- Reversed edge coverage of `eulerTour`: since `G^b` is symmetric (`isGadgetEdge b u v =
isGadgetEdge b v u`), the reversed step `(v_{i+1}, v_i)` also covers every non-self-loop edge
of `G^b` exactly once. -/
theorem eulerTour_rev_step_count (b : Bool) (u v : Fin 8 × Fin 8) :
    (Finset.univ.filter fun i : Fin 192 =>
      eulerTour b (next192 i) = u ∧ eulerTour b i = v).card =
      if isGadgetEdge b u v then 1 else 0 := by
  have hsym : isGadgetEdge b u v = isGadgetEdge b v u := by
    have hne : (u != v) = (v != u) := by
      by_cases h : u = v
      · subst h; simp
      · exact (bne_iff_ne.mpr h).trans (bne_iff_ne.mpr (Ne.symm h)).symm
    have h1 : (u.1 == v.1) = (v.1 == u.1) := by
      by_cases h : u.1 = v.1
      · rw [h]
      · exact (beq_eq_false_iff_ne.mpr h).trans (beq_eq_false_iff_ne.mpr (Ne.symm h)).symm
    have h2 : (u.2 == v.2) = (v.2 == u.2) := by
      by_cases h : u.2 = v.2
      · rw [h]
      · exact (beq_eq_false_iff_ne.mpr h).trans (beq_eq_false_iff_ne.mpr (Ne.symm h)).symm
    simp only [isGadgetEdge, hne, h1, h2]
    cases (v != u) <;> cases (gjwGadget u.1 u.2 == b) <;> cases (gjwGadget v.1 v.2 == b) <;>
      cases ((v.1 == u.1) || (v.2 == u.2)) <;> rfl
  rw [hsym]
  have hcongr : (Finset.univ.filter fun i : Fin 192 =>
      eulerTour b (next192 i) = u ∧ eulerTour b i = v) =
    (Finset.univ.filter fun i : Fin 192 =>
      eulerTour b i = v ∧ eulerTour b (next192 i) = u) := by
    ext i; simp [and_comm]
  rw [hcongr]
  exact eulerTour_verified.2.2.2.2 b v u

/-- **Single-Coin `Claim 12` Walk Index (`walkIdx`):**
given `(i₀, ℓ, c) ∈ Fin 192 × Fin 192 × Bool`, defines a length-`384` walk (`385` vertices)
along the cyclic Eulerian tour `0..191`:
- Even step `2j` (`0 ≤ j ≤ 192`): sits at `i₀ + min j ℓ (mod 192)`.
- Odd step `2j + 1` (`0 ≤ j < 192`): takes a self-loop or forward step controlled by `c` so that
  phases `j < ℓ` advance by `+1` and phases `j ≥ ℓ` return to `i₀ + ℓ`. -/
def walkIdx (i0 ℓ : Fin 192) (c : Bool) (s : Fin 385) : Fin 192 :=
  let j := s.val / 2
  let base : Fin 192 := ⟨(i0.val + min j ℓ.val) % 192, Nat.mod_lt _ (by decide)⟩
  if s.val % 2 = 0 then base
  else if c then next192 base else base

/-- Single-coordinate `Claim 12` walk in `G^b` of length `2L = 384`. -/
def gadgetWalk (b : Bool) (ω : Fin 192 × Fin 192 × Bool) (s : Fin 385) : Fin 8 × Fin 8 :=
  eulerTour b (walkIdx ω.1 ω.2.1 ω.2.2 s)

/-- Start step index `0 : Fin 385` for `gadgetWalk`. -/
def walkStartIdx : Fin 385 := ⟨0, by omega⟩

/-- End step index `384 : Fin 385` for `gadgetWalk`. -/
def walkEndIdx : Fin 385 := ⟨384, by omega⟩

/-- Start vertex of `gadgetWalk b (i₀, ℓ, c)` is `eulerTour b i₀`. -/
theorem gadgetWalk_start (b : Bool) (i0 ℓ : Fin 192) (c : Bool) :
    gadgetWalk b (i0, ℓ, c) walkStartIdx = eulerTour b i0 := by
  simp [gadgetWalk, walkIdx, walkStartIdx, Nat.mod_eq_of_lt i0.isLt]

/-- End vertex of `gadgetWalk b (i₀, ℓ, c)` is `eulerTour b (add192 i₀ ℓ)`. -/
theorem gadgetWalk_end (b : Bool) (i0 ℓ : Fin 192) (c : Bool) :
    gadgetWalk b (i0, ℓ, c) walkEndIdx = eulerTour b (add192 i0 ℓ) := by
  simp [gadgetWalk, walkIdx, walkEndIdx, add192]

/-- **GJW16 Claim 12 (i) (Independent Uniform Endpoints):**
over all `73728 = 192 × 192 × 2` walk seeds `ω`, every pair `(u, v) ∈ g⁻¹(b) × g⁻¹(b)` occurs as
`(walk 0, walk 384)` exactly `72` times (`72 / 73728 = 1 / 1024 = 1 / 32²`). -/
theorem gadgetWalk_endpoints_count (b : Bool) (u v : Fin 8 × Fin 8) :
    (Finset.univ.filter fun ω : Fin 192 × Fin 192 × Bool =>
      gadgetWalk b ω walkStartIdx = u ∧ gadgetWalk b ω walkEndIdx = v).card =
      if gjwGadget u.1 u.2 = b ∧ gjwGadget v.1 v.2 = b then 72 else 0 := by
  rw [Finset.card_filter, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type, Fintype.sum_bool, gadgetWalk_start, gadgetWalk_end]
  have hinner : ∀ i0 : Fin 192,
      (∑ ℓ : Fin 192,
        ((if eulerTour b i0 = u ∧ eulerTour b (add192 i0 ℓ) = v then 1 else 0) +
         (if eulerTour b i0 = u ∧ eulerTour b (add192 i0 ℓ) = v then 1 else 0))) =
      if eulerTour b i0 = u then
        2 * (Finset.univ.filter fun j : Fin 192 => eulerTour b j = v).card
      else 0 := by
    intro i0
    by_cases hu : eulerTour b i0 = u
    · simp only [hu, true_and, ↓reduceIte]
      rw [Finset.sum_add_distrib, ← two_mul]
      refine congrArg (2 * ·) ?_
      rw [Finset.card_filter]
      exact Fintype.sum_bijective (fun ℓ => add192 i0 ℓ) (add192_left_bijective i0) _ _ (fun _ => rfl)
    · simp [hu]
  simp_rw [hinner, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
  by_cases huv : gjwGadget u.1 u.2 = b ∧ gjwGadget v.1 v.2 = b
  · simp only [huv, and_self, ↓reduceIte, eulerTour_verified.2.2.2.1 b u huv.1,
      eulerTour_verified.2.2.2.1 b v huv.2]
  · simp only [huv, ↓reduceIte]
    by_cases hu : gjwGadget u.1 u.2 = b
    · have hv : gjwGadget v.1 v.2 ≠ b := fun h => huv ⟨hu, h⟩
      have h0 : (Finset.univ.filter fun j : Fin 192 => eulerTour b j = v).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro j _ h; exact hv (h ▸ eulerTour_verified.1 b j)
      rw [h0]; simp
    · have h0 : (Finset.univ.filter fun i : Fin 192 => eulerTour b i = u).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro i _ h; exact hu (h ▸ eulerTour_verified.1 b i)
      rw [h0]; simp

/-- **GJW16 Claim 12 (ii) (Exact `E^b` Edge Marginals at Every Step):**
for every step `s : Fin 384`, over all `73728` walk seeds `ω`:
- every self-loop `(u, u)` with `u ∈ g⁻¹(b)` occurs exactly `1152` times (`1152 / 73728 = 1/64`);
- every non-self-loop edge `(u, v)` of `G^b` occurs exactly `192` times (`192 / 73728 = 1/384`);
- every other pair occurs `0` times. -/
theorem gadgetWalk_step_count (b : Bool) (s : Fin 384) (u v : Fin 8 × Fin 8) :
    (Finset.univ.filter fun ω : Fin 192 × Fin 192 × Bool =>
      gadgetWalk b ω ⟨s.val, by omega⟩ = u ∧ gadgetWalk b ω ⟨s.val + 1, by omega⟩ = v).card =
      if u = v ∧ gjwGadget u.1 u.2 = b then 1152
      else if isGadgetEdge b u v then 192 else 0 := by
  let S (ℓ : Fin 192) : Finset (Fin 192 × Bool) :=
    Finset.univ.filter fun p : Fin 192 × Bool =>
      gadgetWalk b (p.1, ℓ, p.2) ⟨s.val, by omega⟩ = u ∧
      gadgetWalk b (p.1, ℓ, p.2) ⟨s.val + 1, by omega⟩ = v
  have hfib :
      (Finset.univ.filter fun ω : Fin 192 × Fin 192 × Bool =>
        gadgetWalk b ω ⟨s.val, by omega⟩ = u ∧ gadgetWalk b ω ⟨s.val + 1, by omega⟩ = v).card =
      ∑ ℓ : Fin 192, (S ℓ).card := by
    rw [Finset.card_filter]
    have hsplit :
        (∑ ω : Fin 192 × Fin 192 × Bool,
          if gadgetWalk b ω ⟨s.val, by omega⟩ = u ∧ gadgetWalk b ω ⟨s.val + 1, by omega⟩ = v
          then 1 else 0) =
        ∑ ℓ : Fin 192, ∑ p : Fin 192 × Bool,
          if gadgetWalk b (p.1, ℓ, p.2) ⟨s.val, by omega⟩ = u ∧
             gadgetWalk b (p.1, ℓ, p.2) ⟨s.val + 1, by omega⟩ = v then 1 else 0 := by
      rw [Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type]
      rw [Finset.sum_comm]
    rw [hsplit]
    refine Finset.sum_congr rfl fun ℓ _ => by rw [Finset.card_filter]
  have hper : ∀ ℓ : Fin 192, (S ℓ).card =
      if u = v ∧ gjwGadget u.1 u.2 = b then 6
      else if isGadgetEdge b u v then 1 else 0 := by
    intro ℓ
    have hsplitC : (S ℓ).card =
        (Finset.univ.filter fun i0 : Fin 192 =>
          gadgetWalk b (i0, ℓ, false) ⟨s.val, by omega⟩ = u ∧
          gadgetWalk b (i0, ℓ, false) ⟨s.val + 1, by omega⟩ = v).card +
        (Finset.univ.filter fun i0 : Fin 192 =>
          gadgetWalk b (i0, ℓ, true) ⟨s.val, by omega⟩ = u ∧
          gadgetWalk b (i0, ℓ, true) ⟨s.val + 1, by omega⟩ = v).card := by
      simp only [S, Finset.card_filter, Fintype.sum_prod_type, Fintype.sum_bool,
        Finset.sum_add_distrib]
      rw [add_comm]
    rw [hsplitC]
    have hshiftLoop : ∀ (off : Fin 192),
        (Finset.univ.filter fun i0 : Fin 192 =>
          eulerTour b (add192 i0 off) = u ∧ eulerTour b (add192 i0 off) = v).card =
        if u = v ∧ gjwGadget u.1 u.2 = b then 6 else 0 := by
      intro off
      have hbij :
          (Finset.univ.filter fun i0 : Fin 192 =>
            eulerTour b (add192 i0 off) = u ∧ eulerTour b (add192 i0 off) = v).card =
          (Finset.univ.filter fun t : Fin 192 => eulerTour b t = u ∧ eulerTour b t = v).card := by
        refine Finset.card_bij (fun i0 _ => add192 i0 off) ?_ ?_ ?_
        · intro i0 hi0; simpa using hi0
        · intro i₁ _ i₂ _ h; exact (add192_right_bijective off).1 h
        · intro t ht
          obtain ⟨i0, rfl⟩ := (add192_right_bijective off).2 t
          exact ⟨i0, by simpa using ht, rfl⟩
      rw [hbij]
      by_cases huv : u = v ∧ gjwGadget u.1 u.2 = b
      · rcases huv with ⟨rfl, hu⟩
        simp only [and_self, hu, ↓reduceIte]
        exact eulerTour_verified.2.2.2.1 b u hu
      · simp only [huv, ↓reduceIte]
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro t _ ⟨h1, h2⟩
        exact huv ⟨h1.symm.trans h2, h1 ▸ eulerTour_verified.1 b t⟩
    have hshiftFwd : ∀ (off : Fin 192),
        (Finset.univ.filter fun i0 : Fin 192 =>
          eulerTour b (add192 i0 off) = u ∧ eulerTour b (next192 (add192 i0 off)) = v).card =
        if isGadgetEdge b u v then 1 else 0 := by
      intro off
      have hbij :
          (Finset.univ.filter fun i0 : Fin 192 =>
            eulerTour b (add192 i0 off) = u ∧ eulerTour b (next192 (add192 i0 off)) = v).card =
          (Finset.univ.filter fun t : Fin 192 =>
            eulerTour b t = u ∧ eulerTour b (next192 t) = v).card := by
        refine Finset.card_bij (fun i0 _ => add192 i0 off) ?_ ?_ ?_
        · intro i0 hi0; simpa using hi0
        · intro i₁ _ i₂ _ h; exact (add192_right_bijective off).1 h
        · intro t ht
          obtain ⟨i0, rfl⟩ := (add192_right_bijective off).2 t
          exact ⟨i0, by simpa using ht, rfl⟩
      rw [hbij]
      exact eulerTour_verified.2.2.2.2 b u v
    have hshiftRev : ∀ (off : Fin 192),
        (Finset.univ.filter fun i0 : Fin 192 =>
          eulerTour b (next192 (add192 i0 off)) = u ∧ eulerTour b (add192 i0 off) = v).card =
        if isGadgetEdge b u v then 1 else 0 := by
      intro off
      have hbij :
          (Finset.univ.filter fun i0 : Fin 192 =>
            eulerTour b (next192 (add192 i0 off)) = u ∧ eulerTour b (add192 i0 off) = v).card =
          (Finset.univ.filter fun t : Fin 192 =>
            eulerTour b (next192 t) = u ∧ eulerTour b t = v).card := by
        refine Finset.card_bij (fun i0 _ => add192 i0 off) ?_ ?_ ?_
        · intro i0 hi0; simpa using hi0
        · intro i₁ _ i₂ _ h; exact (add192_right_bijective off).1 h
        · intro t ht
          obtain ⟨i0, rfl⟩ := (add192_right_bijective off).2 t
          exact ⟨i0, by simpa using ht, rfl⟩
      rw [hbij]
      exact eulerTour_rev_step_count b u v
    have hcombine :
        (if u = v ∧ gjwGadget u.1 u.2 = b then 6 else 0) +
          (if isGadgetEdge b u v then 1 else 0) =
        if u = v ∧ gjwGadget u.1 u.2 = b then 6
        else if isGadgetEdge b u v then 1 else 0 := by
      by_cases h1 : u = v ∧ gjwGadget u.1 u.2 = b
      · rcases h1 with ⟨rfl, hu⟩
        simp [hu, isGadgetEdge]
      · simp [h1]
    have hdiv_even : s.val % 2 = 0 → (s.val + 1) / 2 = s.val / 2 ∧ (s.val + 1) % 2 = 1 := by omega
    have hdiv_odd : s.val % 2 ≠ 0 → (s.val + 1) / 2 = s.val / 2 + 1 ∧ (s.val + 1) % 2 = 0 := by omega
    by_cases heven : s.val % 2 = 0
    · obtain ⟨hd, hm⟩ := hdiv_even heven
      let off : Fin 192 := ⟨min (s.val / 2) ℓ.val, by have := ℓ.isLt; omega⟩
      have hbase : ∀ i0 : Fin 192,
          (⟨(i0.val + min (s.val / 2) ℓ.val) % 192, Nat.mod_lt _ (by decide)⟩ : Fin 192) =
          add192 i0 off := fun _ => rfl
      have hF : ∀ i0 : Fin 192,
          gadgetWalk b (i0, ℓ, false) ⟨s.val, by omega⟩ = eulerTour b (add192 i0 off) ∧
          gadgetWalk b (i0, ℓ, false) ⟨s.val + 1, by omega⟩ = eulerTour b (add192 i0 off) := by
        intro i0
        dsimp only [gadgetWalk, walkIdx]
        simp only [heven, hd, hm, Nat.one_ne_zero, ↓reduceIte, Bool.false_eq_true, hbase, and_self]
      have hT : ∀ i0 : Fin 192,
          gadgetWalk b (i0, ℓ, true) ⟨s.val, by omega⟩ = eulerTour b (add192 i0 off) ∧
          gadgetWalk b (i0, ℓ, true) ⟨s.val + 1, by omega⟩ = eulerTour b (next192 (add192 i0 off)) := by
        intro i0
        dsimp only [gadgetWalk, walkIdx]
        simp only [heven, hd, hm, Nat.one_ne_zero, ↓reduceIte, hbase, and_self]
      simp_rw [hF, hT]
      rw [hshiftLoop off, hshiftFwd off, hcombine]
    · obtain ⟨hd, hm⟩ := hdiv_odd heven
      by_cases hlt : s.val / 2 < ℓ.val
      · let off : Fin 192 := ⟨s.val / 2, by omega⟩
        have hmin1 : min (s.val / 2) ℓ.val = s.val / 2 := Nat.min_eq_left (Nat.le_of_lt hlt)
        have hmin2 : min (s.val / 2 + 1) ℓ.val = s.val / 2 + 1 := Nat.min_eq_left hlt
        have hbase1 : ∀ i0 : Fin 192,
            (⟨(i0.val + min (s.val / 2) ℓ.val) % 192, Nat.mod_lt _ (by decide)⟩ : Fin 192) =
            add192 i0 off := fun _ => by simp [add192, off, hmin1]
        have hbase2 : ∀ i0 : Fin 192,
            (⟨(i0.val + min (s.val / 2 + 1) ℓ.val) % 192, Nat.mod_lt _ (by decide)⟩ : Fin 192) =
            next192 (add192 i0 off) := fun i0 => by
          apply Fin.ext
          simp only [next192, add192, off, hmin2]
          omega
        have hF : ∀ i0 : Fin 192,
            gadgetWalk b (i0, ℓ, false) ⟨s.val, by omega⟩ = eulerTour b (add192 i0 off) ∧
            gadgetWalk b (i0, ℓ, false) ⟨s.val + 1, by omega⟩ =
              eulerTour b (next192 (add192 i0 off)) := by
          intro i0
          dsimp only [gadgetWalk, walkIdx]
          simp only [heven, hd, hm, ↓reduceIte, Bool.false_eq_true, hbase1, hbase2, and_self]
        let off' : Fin 192 := next192 off
        have hnext_eq : ∀ i0 : Fin 192, next192 (add192 i0 off) = add192 i0 off' := by
          intro i0; apply Fin.ext; simp only [next192, add192, off']; omega
        have hT : ∀ i0 : Fin 192,
            gadgetWalk b (i0, ℓ, true) ⟨s.val, by omega⟩ = eulerTour b (add192 i0 off') ∧
            gadgetWalk b (i0, ℓ, true) ⟨s.val + 1, by omega⟩ = eulerTour b (add192 i0 off') := by
          intro i0
          dsimp only [gadgetWalk, walkIdx]
          simp only [heven, hd, hm, ↓reduceIte, hbase1, hbase2, hnext_eq, and_self]
        simp_rw [hF, hT]
        rw [hshiftFwd off, hshiftLoop off', add_comm, hcombine]
      · have hmin1 : min (s.val / 2) ℓ.val = ℓ.val := Nat.min_eq_right (not_lt.mp hlt)
        have hmin2 : min (s.val / 2 + 1) ℓ.val = ℓ.val := Nat.min_eq_right (by omega)
        have hbase1 : ∀ i0 : Fin 192,
            (⟨(i0.val + min (s.val / 2) ℓ.val) % 192, Nat.mod_lt _ (by decide)⟩ : Fin 192) =
            add192 i0 ℓ := fun _ => by simp [add192, hmin1]
        have hbase2 : ∀ i0 : Fin 192,
            (⟨(i0.val + min (s.val / 2 + 1) ℓ.val) % 192, Nat.mod_lt _ (by decide)⟩ : Fin 192) =
            add192 i0 ℓ := fun _ => by simp [add192, hmin2]
        have hF : ∀ i0 : Fin 192,
            gadgetWalk b (i0, ℓ, false) ⟨s.val, by omega⟩ = eulerTour b (add192 i0 ℓ) ∧
            gadgetWalk b (i0, ℓ, false) ⟨s.val + 1, by omega⟩ = eulerTour b (add192 i0 ℓ) := by
          intro i0
          dsimp only [gadgetWalk, walkIdx]
          simp only [heven, hd, hm, ↓reduceIte, Bool.false_eq_true, hbase1, hbase2, and_self]
        have hT : ∀ i0 : Fin 192,
            gadgetWalk b (i0, ℓ, true) ⟨s.val, by omega⟩ = eulerTour b (next192 (add192 i0 ℓ)) ∧
            gadgetWalk b (i0, ℓ, true) ⟨s.val + 1, by omega⟩ = eulerTour b (add192 i0 ℓ) := by
          intro i0
          dsimp only [gadgetWalk, walkIdx]
          simp only [heven, hd, hm, ↓reduceIte, hbase1, hbase2, and_self]
        simp_rw [hF, hT]
        rw [hshiftLoop ℓ, hshiftRev ℓ, hcombine]
  rw [hfib]
  simp_rw [hper]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  split_ifs <;> norm_num

/-! ## Section 4: Tseitin Violations, Cycle Space, and Explicit `k`-Routable Degree-`4` Beneš Graph -/

/-- Set of parity-violated vertices `viol(z) = {v ∈ V : z(v) ≠ σ(v)}` of edge assignment `z`. -/
def violSet (G : UrqGraph) (σ : VertexCharge G.numV) (z : EdgeAssign G.numE) :
    Finset (Fin G.numV) :=
  Finset.univ.filter fun v => vertexParity G z v ≠ σ v

/-- Membership characterization for `violSet`. -/
@[simp] theorem mem_violSet (G : UrqGraph) (σ : VertexCharge G.numV) (z : EdgeAssign G.numE)
    (v : Fin G.numV) :
    v ∈ violSet G σ z ↔ vertexParity G z v ≠ σ v := by
  simp [violSet]

/-- Parity indicator of an edge subset `S ⊆ Fin m` in `EdgeAssign m`. -/
def edgeIndicator {m : ℕ} (S : Finset (Fin m)) : EdgeAssign m :=
  fun e => if e ∈ S then 1 else 0

/-- Symmetric difference of edge subsets corresponds to `ZMod 2` addition of edge indicators. -/
theorem edgeIndicator_symmDiff {m : ℕ} (S T : Finset (Fin m)) :
    edgeIndicator (symmDiff S T) = edgeIndicator S + edgeIndicator T := by
  ext e
  simp only [edgeIndicator, Pi.add_apply, Finset.mem_symmDiff]
  by_cases hS : e ∈ S <;> by_cases hT : e ∈ T
  · simp [hS, hT]; decide
  · simp [hS, hT]
  · simp [hS, hT]
  · simp [hS, hT]

/-- Adding `edgeIndicator S` to `edgeIndicator S` cancels to `0` over `ZMod 2`. -/
@[simp] theorem edgeAssign_add_self {m : ℕ} (z : EdgeAssign m) : z + z = 0 := by
  ext e
  change z e + z e = 0
  exact zmod2_add_self (z e)

/-- Predicate asserting that `q : EdgeAssign G.numE` is an Eulerian subgraph (in the cycle space
of `G`): every vertex has even incident parity `vertexParity G q v = 0`. -/
def IsEulerian (G : UrqGraph) (q : EdgeAssign G.numE) : Prop :=
  ∀ v : Fin G.numV, vertexParity G q v = 0

instance (G : UrqGraph) : DecidablePred (IsEulerian G) := by
  intro q; unfold IsEulerian; infer_instance

/-- The finite cycle space `{q : EdgeAssign G.numE | IsEulerian G q}` of `G`. -/
def cycleSpace (G : UrqGraph) : Finset (EdgeAssign G.numE) :=
  Finset.univ.filter (IsEulerian G)

/-- `0` is always in `cycleSpace G`, so `cycleSpace G` is nonempty. -/
theorem cycleSpace_nonempty (G : UrqGraph) : (cycleSpace G).Nonempty :=
  ⟨0, by simp [cycleSpace, IsEulerian]⟩

/-- The cycle space is closed under `ZMod 2` addition. -/
theorem isEulerian_add {G : UrqGraph} {q₁ q₂ : EdgeAssign G.numE}
    (h1 : IsEulerian G q₁) (h2 : IsEulerian G q₂) : IsEulerian G (q₁ + q₂) := by
  intro v; rw [vertexParity_add, h1 v, h2 v, add_zero]

/-- Two edge assignments have identical violation sets if and only if their sum is Eulerian. -/
theorem violSet_eq_iff_isEulerian (G : UrqGraph) (σ : VertexCharge G.numV)
    (z₁ z₂ : EdgeAssign G.numE) :
    violSet G σ z₁ = violSet G σ z₂ ↔ IsEulerian G (z₁ + z₂) := by
  constructor
  · intro heq v
    rw [vertexParity_add]
    have hiff : vertexParity G z₁ v ≠ σ v ↔ vertexParity G z₂ v ≠ σ v := by
      simpa [violSet] using Finset.ext_iff.mp heq v
    rcases zmod2_eq_zero_or_one (vertexParity G z₁ v) with h1 | h1 <;>
    rcases zmod2_eq_zero_or_one (vertexParity G z₂ v) with h2 | h2 <;>
    rcases zmod2_eq_zero_or_one (σ v) with hs | hs <;>
    simp [h1, h2, hs] at hiff ⊢ <;> decide
  · intro heul
    ext v
    simp only [mem_violSet]
    have hv : vertexParity G z₁ v + vertexParity G z₂ v = 0 := by
      simpa [vertexParity_add] using heul v
    have hEq : vertexParity G z₁ v = vertexParity G z₂ v := by
      rcases zmod2_eq_zero_or_one (vertexParity G z₁ v) with h1 | h1 <;>
      rcases zmod2_eq_zero_or_one (vertexParity G z₂ v) with h2 | h2 <;>
      simp [h1, h2] at hv ⊢
    rw [hEq]

/-- Adding an Eulerian assignment preserves `violSet`. -/
theorem violSet_add_eulerian (G : UrqGraph) (σ : VertexCharge G.numV) (z q : EdgeAssign G.numE)
    (hq : IsEulerian G q) :
    violSet G σ (z + q) = violSet G σ z := by
  rw [violSet_eq_iff_isEulerian]
  have hsum : z + q + z = q := by
    ext e
    change (z e + q e) + z e = q e
    rw [add_right_comm, zmod2_add_self, zero_add]
  rw [hsum]
  exact hq

/-- Flipping an edge set whose parity vector equals the indicator of `P ⊆ V` toggles violations
precisely on `P` (`violSet(z + b) = symmDiff (violSet z) P`). -/
theorem violSet_add_parity_set (G : UrqGraph) (σ : VertexCharge G.numV)
    (z b : EdgeAssign G.numE) (P : Finset (Fin G.numV))
    (hb : ∀ v : Fin G.numV, vertexParity G b v = if v ∈ P then 1 else 0) :
    violSet G σ (z + b) = symmDiff (violSet G σ z) P := by
  ext v
  simp only [mem_violSet, Finset.mem_symmDiff, vertexParity_add, hb v]
  by_cases hv : v ∈ P
  · simp only [hv, ↓reduceIte, not_true_eq_false, and_false]
    rcases zmod2_eq_zero_or_one (vertexParity G z v) with h1 | h1 <;>
    rcases zmod2_eq_zero_or_one (σ v) with h2 | h2 <;>
    (simp [h1, h2]; try decide)
  · simp only [hv, ↓reduceIte, add_zero, not_false_eq_true, and_true, false_and, or_false]

/-- For every odd charge `σ`, every edge assignment `z` has odd violation cardinality
(`|viol(z)|` is odd, in particular `≥ 1`). -/
theorem violSet_odd_card (G : UrqGraph) (σ : VertexCharge G.numV) (hodd : IsOddCharge G σ)
    (z : EdgeAssign G.numE) :
    Odd (violSet G σ z).card := by
  have hdiff : ∑ v : Fin G.numV, (vertexParity G z v + σ v) = 1 := by
    rw [Finset.sum_add_distrib, sum_vertexParity_univ G z, zero_add]
    exact hodd
  have hterm : ∀ v : Fin G.numV,
      vertexParity G z v + σ v = if v ∈ violSet G σ z then 1 else 0 := by
    intro v
    simp only [mem_violSet]
    rcases zmod2_eq_zero_or_one (vertexParity G z v) with h1 | h1 <;>
    rcases zmod2_eq_zero_or_one (σ v) with h2 | h2 <;>
    (simp [h1, h2]; try decide)
  simp_rw [hterm] at hdiff
  rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one] at hdiff
  have hmod : (violSet G σ z).card % 2 = 1 := by
    have h2 := congrArg ZMod.val hdiff
    have h1 : (1 : ZMod 2).val = 1 := rfl
    rw [ZMod.val_natCast, h1] at h2
    exact h2
  exact Nat.odd_iff.mpr hmod

/-- On any connected odd-charge graph, every odd-cardinality vertex set `S ⊆ V` is realized as
`violSet G σ z` for some edge assignment `z`. -/
theorem exists_edgeAssign_with_violSet (G : UrqGraph) (hconn : G.IsConnected)
    (σ : VertexCharge G.numV) (hodd : IsOddCharge G σ)
    (S : Finset (Fin G.numV)) (hS : Odd S.card) :
    ∃ z : EdgeAssign G.numE, violSet G σ z = S := by
  let τ : VertexCharge G.numV := fun v => σ v + if v ∈ S then 1 else 0
  have hScast : (S.card : ZMod 2) = 1 := by
    obtain ⟨m, hm⟩ := hS
    rw [hm]; push_cast
    change ((2 : ZMod 2) * (m : ZMod 2)) + 1 = 1
    have h2 : (2 : ZMod 2) = 0 := by decide
    rw [h2, zero_mul, zero_add]
  have heven : totalCharge G τ = 0 := by
    unfold totalCharge
    simp only [τ, Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter,
      Finset.sum_const, nsmul_eq_mul, mul_one]
    have hσ : ∑ v : Fin G.numV, σ v = 1 := hodd
    rw [hσ, hScast]
    decide
  obtain ⟨z, hz⟩ := tseitin_sat_of_connected_even_charge G hconn τ heven
  have hpar := (tseitinCNF_eval_iff G τ z).mp hz
  refine ⟨z, ?_⟩
  ext v
  simp only [mem_violSet, hpar v, τ]
  by_cases hv : v ∈ S <;> simp [hv]

/-- The set of all edge assignments having violation set `S`. -/
def assignsWithViol (G : UrqGraph) (σ : VertexCharge G.numV) (S : Finset (Fin G.numV)) :
    Finset (EdgeAssign G.numE) :=
  Finset.univ.filter fun z => violSet G σ z = S

/-- For every odd-cardinality `S ⊆ V` in a connected odd-charge graph, `assignsWithViol G σ S` is
a coset of `cycleSpace G` and therefore has exact cardinality `(cycleSpace G).card`. -/
theorem card_assignsWithViol (G : UrqGraph) (hconn : G.IsConnected)
    (σ : VertexCharge G.numV) (hodd : IsOddCharge G σ)
    (S : Finset (Fin G.numV)) (hS : Odd S.card) :
    (assignsWithViol G σ S).card = (cycleSpace G).card := by
  obtain ⟨z0, hz0⟩ := exists_edgeAssign_with_violSet G hconn σ hodd S hS
  refine Finset.card_bij (fun z _ => z + z0) ?_ ?_ ?_
  · intro z hz
    simp only [assignsWithViol, Finset.mem_filter, Finset.mem_univ, true_and] at hz
    simp only [cycleSpace, Finset.mem_filter, Finset.mem_univ, true_and]
    exact (violSet_eq_iff_isEulerian G σ z z0).mp (hz.trans hz0.symm)
  · intro z₁ _ z₂ _ h
    have h' := congrArg (fun a => a + z0) h
    simpa [add_assoc, edgeAssign_add_self] using h'
  · intro q hq
    simp only [cycleSpace, Finset.mem_filter, Finset.mem_univ, true_and] at hq
    refine ⟨z0 + q, ?_, ?_⟩
    · simp only [assignsWithViol, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [violSet_add_eulerian G σ z0 q hq, hz0]
    · ext e
      change (z0 e + q e) + z0 e = q e
      rw [add_right_comm, zmod2_add_self, zero_add]

/-- A pairing of terminals in `T ⊆ V`: a finite set of pairwise disjoint `2`-element subsets of `T`. -/
@[ext] structure TerminalPairing (G : UrqGraph) (T : Finset (Fin G.numV)) where
  -- Collection of disjoint terminal pairs.
  pairs : Finset (Finset (Fin G.numV))
  -- Every pair has cardinality `2`.
  card_two : ∀ p ∈ pairs, p.card = 2
  -- Every pair is a subset of the terminal set `T`.
  subset_T : ∀ p ∈ pairs, p ⊆ T
  -- Distinct pairs are pairwise disjoint.
  pairwise_disj : ∀ p₁ ∈ pairs, ∀ p₂ ∈ pairs, p₁ ≠ p₂ → Disjoint p₁ p₂

/-- **GJW16 Section 3.3 (`k`-Routability):**
a graph `G` is `k`-routable if it admits a set `T` of `2k + 1` terminals such that every
`TerminalPairing G T` is assigned a canonical collection of pairwise edge-disjoint edge sets
whose vertex parities are supported precisely on the paired endpoints. -/
structure KRoutable (G : UrqGraph) (k : ℕ) where
  -- Terminal set `T ⊆ V` of size `2k + 1`.
  terminals : Finset (Fin G.numV)
  -- Exact terminal cardinality `|T| = 2k + 1`.
  terminals_card : terminals.card = 2 * k + 1
  -- Canonical routing map depending solely on the unordered pairing `P` and pair `p ∈ P.pairs`.
  route : (P : TerminalPairing G terminals) → ∀ p ∈ P.pairs, Finset (Fin G.numE)
  -- Each routed edge set flips parity at precisely the two endpoints of `p`.
  route_parity : ∀ (P : TerminalPairing G terminals) (p : Finset (Fin G.numV))
    (hp : p ∈ P.pairs) (v : Fin G.numV),
    vertexParity G (edgeIndicator (route P p hp)) v = if v ∈ p then 1 else 0
  -- Distinct pairs in `P` are routed by edge-disjoint edge sets.
  route_disjoint : ∀ (P : TerminalPairing G terminals) (p₁ : Finset (Fin G.numV))
    (hp₁ : p₁ ∈ P.pairs) (p₂ : Finset (Fin G.numV)) (hp₂ : p₂ ∈ P.pairs),
    p₁ ≠ p₂ → Disjoint (route P p₁ hp₁) (route P p₂ hp₂)

/-! ### Explicit `4`-Regular Connected Wrapped Beneš Butterfly Graph `G_d` -/

/-- Bit index flipped at stage `s ∈ {0, ..., 2d - 2}` of the `(2d - 1)`-stage Beneš network on
`2^d` wires (`d ≥ 1`): descends `d - 1, d - 2, ..., 0`, then ascends `1, ..., d - 1`. -/
def benesBit (d s : ℕ) : ℕ :=
  if s < d then d - 1 - s else s - (d - 1)

/-- For `1 ≤ d` and `s < 2 * d - 1`, `benesBit d s < d`. -/
theorem benesBit_lt {d s : ℕ} (hd : 1 ≤ d) (hs : s < 2 * d - 1) : benesBit d s < d := by
  unfold benesBit; split_ifs <;> omega

/-- Arithmetic bit-flip of bit `b < d` on a wire index `w : Fin (2 ^ d)`. -/
def flipWireBit {d : ℕ} (b : ℕ) (hb : b < d) (w : Fin (2 ^ d)) : Fin (2 ^ d) :=
  ⟨if (w.val / 2 ^ b) % 2 = 0 then w.val + 2 ^ b else w.val - 2 ^ b, by
    have hpow : 2 ^ b * 2 ∣ 2 ^ d := by
      have hd' : b + 1 ≤ d := hb
      obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hd'
      rw [Nat.pow_add, Nat.pow_succ]
      exact ⟨2 ^ r, by ring⟩
    have hpos : 0 < 2 ^ b := Nat.pow_pos (by decide)
    split_ifs with h0
    · obtain ⟨q, hq⟩ := hpow
      have hwlt : w.val < 2 ^ b * (2 * q) := by
        have hw := w.isLt
        linarith
      have hdiv_lt : w.val / 2 ^ b < 2 * q := Nat.div_lt_of_lt_mul hwlt
      have hle : w.val / 2 ^ b + 1 < 2 * q := by omega
      have hmod := Nat.div_add_mod w.val (2 ^ b)
      have hrm : w.val % 2 ^ b < 2 ^ b := Nat.mod_lt _ hpos
      have hstep : w.val + 2 ^ b < 2 ^ b * (2 * q) := by nlinarith
      linarith
    · exact lt_of_le_of_lt (Nat.sub_le _ _) w.isLt⟩

/-- `flipWireBit` is an involution on `Fin (2 ^ d)`. -/
theorem flipWireBit_invol {d : ℕ} (b : ℕ) (hb : b < d) (w : Fin (2 ^ d)) :
    flipWireBit b hb (flipWireBit b hb w) = w := by
  apply Fin.ext
  dsimp only [flipWireBit]
  have hpos : 0 < 2 ^ b := Nat.pow_pos (by decide)
  split_ifs with h1 h2 h2
  · have hadd : (w.val + 2 ^ b) / 2 ^ b = w.val / 2 ^ b + 1 := by
      rw [Nat.add_div_right _ hpos]
    rw [hadd] at h2; omega
  · omega
  · have hge : 2 ^ b ≤ w.val := by
      by_contra hlt
      have : w.val / 2 ^ b = 0 := Nat.div_eq_of_lt (not_le.mp hlt)
      omega
    omega
  · have hge : 2 ^ b ≤ w.val := by
      by_contra hlt
      have : w.val / 2 ^ b = 0 := Nat.div_eq_of_lt (not_le.mp hlt)
      omega
    have hsub : (w.val - 2 ^ b) / 2 ^ b + 1 = w.val / 2 ^ b := by
      have := Nat.add_div_right (w.val - 2 ^ b) hpos
      rw [Nat.sub_add_cancel hge] at this
      exact this.symm
    omega

/-- `flipWireBit` flips the top bit of `splitPow2 k`. -/
theorem flipWireBit_top (k : ℕ) (side : Bool) (p : Fin (2 ^ k)) :
    flipWireBit k (Nat.lt_succ_self k) (splitPow2 k (side, p)) = splitPow2 k (!side, p) := by
  apply Fin.ext
  have hpos : 0 < 2 ^ k := Nat.pow_pos (by decide)
  have hp := p.isLt
  cases side
  · have hdiv : p.val / 2 ^ k = 0 := Nat.div_eq_of_lt hp
    simp [flipWireBit, splitPow2, hdiv]
  · have hdiv : (p.val + 2 ^ k) / 2 ^ k = 1 := by
      rw [Nat.add_div_right _ hpos, Nat.div_eq_of_lt hp]
    simp [flipWireBit, splitPow2, hdiv]

/-- `flipWireBit` on a lower bit `b < k` commutes with `splitPow2 k`. -/
theorem flipWireBit_lower {k b : ℕ} (hb : b < k) (side : Bool) (p : Fin (2 ^ k)) :
    flipWireBit b (Nat.lt_trans hb (Nat.lt_succ_self k)) (splitPow2 k (side, p)) =
      splitPow2 k (side, flipWireBit b hb p) := by
  apply Fin.ext
  have hpos : 0 < 2 ^ b := Nat.pow_pos (by decide)
  cases side
  · rfl
  · have hdiv2 : 2 ^ b * 2 ∣ 2 ^ k := by
      obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hb)
      rw [Nat.pow_add, Nat.pow_succ]
      exact ⟨2 ^ r, by ring⟩
    obtain ⟨q, hq⟩ := hdiv2
    have hadd_div : (p.val + 2 ^ k) / 2 ^ b = p.val / 2 ^ b + 2 * q := by
      rw [← Nat.add_mul_div_left p.val (2 * q) hpos]
      congr 1
      linarith
    have hmod : (p.val + 2 ^ k) / 2 ^ b % 2 = p.val / 2 ^ b % 2 := by
      rw [hadd_div]; omega
    have hsp_true : ∀ x : Fin (2 ^ k), (splitPow2 k (true, x)).val = x.val + 2 ^ k := fun _ => rfl
    dsimp only [flipWireBit]
    rw [hsp_true, hsp_true, hmod]
    split_ifs with h0
    · change p.val + 2 ^ k + 2 ^ b = p.val + 2 ^ b + 2 ^ k; omega
    · have hge : 2 ^ b ≤ p.val := by
        by_contra hlt
        have : p.val / 2 ^ b = 0 := Nat.div_eq_of_lt (not_le.mp hlt)
        omega
      change p.val + 2 ^ k - 2 ^ b = p.val - 2 ^ b + 2 ^ k; omega

/-- Extract the per-stage wire-control table `Fin (2 * d - 1) → Fin (2 ^ d) → Bool` from a
`Valiant76BenesSwitchNetworkCore.BenesCfg d` (`d ≥ 1`). -/
def benesStageCtrl : (d : ℕ) → 1 ≤ d → BenesCfg d → Fin (2 * d - 1) → Fin (2 ^ d) → Bool
  | 0, h, _, _, _ => absurd h (by decide)
  | 1, _, c, _, _ => c
  | k + 2, _, (inCfg, sub0, sub1, outCfg), s, w =>
      if s.val = 0 then
        inCfg ((splitPow2 (k + 1)).symm w).2
      else if h : s.val < 2 * (k + 1) then
        let sp := (splitPow2 (k + 1)).symm w
        let s' : Fin (2 * (k + 1) - 1) := ⟨s.val - 1, by omega⟩
        if sp.1 then benesStageCtrl (k + 1) (by omega) sub1 s' sp.2
        else benesStageCtrl (k + 1) (by omega) sub0 s' sp.2
      else
        outCfg ((splitPow2 (k + 1)).symm w).2

/-- Single-stage wire transition `w ↦ if ctrl w then flipWireBit (benesBit d s) w else w`. -/
def stageStep {d : ℕ} (hd : 1 ≤ d) (s : Fin (2 * d - 1)) (ctrl : Fin (2 ^ d) → Bool)
    (w : Fin (2 ^ d)) : Fin (2 ^ d) :=
  if ctrl w then flipWireBit (benesBit d s.val) (benesBit_lt hd s.isLt) w else w

private theorem flipWireBit_congr {d : ℕ} {b₁ b₂ : ℕ} (h : b₁ = b₂) (hb₁ : b₁ < d)
    (hb₂ : b₂ < d) (w : Fin (2 ^ d)) :
    flipWireBit b₁ hb₁ w = flipWireBit b₂ hb₂ w := by
  subst h; rfl

/-- `benesStageCtrl` gives identical control bits to both wires paired by a switch at stage `s`. -/
theorem benesStageCtrl_flip_eq :
    ∀ (d : ℕ) (hd : 1 ≤ d) (cfg : BenesCfg d) (s : Fin (2 * d - 1)) (w : Fin (2 ^ d)),
      benesStageCtrl d hd cfg s (flipWireBit (benesBit d s.val) (benesBit_lt hd s.isLt) w) =
        benesStageCtrl d hd cfg s w
  | 0, h, _, _, _ => absurd h (by decide)
  | 1, _, _, _, _ => rfl
  | k + 2, _, (inCfg, sub0, sub1, outCfg), s, w => by
      rcases hsp : (splitPow2 (k + 1)).symm w with ⟨side, p⟩
      have hw : w = splitPow2 (k + 1) (side, p) := by rw [← hsp, Equiv.apply_symm_apply]
      subst hw
      dsimp only [benesStageCtrl]
      by_cases hs0 : s.val = 0
      · have hbit : benesBit (k + 2) s.val = k + 1 := by simp [benesBit, hs0]
        have hfl : flipWireBit (benesBit (k + 2) s.val) (benesBit_lt (by omega) s.isLt)
            (splitPow2 (k + 1) (side, p)) = splitPow2 (k + 1) (!side, p) :=
          (flipWireBit_congr hbit _ (Nat.lt_succ_self (k + 1)) _).trans (flipWireBit_top (k + 1) side p)
        rw [hfl]
        simp [hs0]
      · by_cases hsmid : s.val < 2 * (k + 1)
        · have hbit : benesBit (k + 2) s.val = benesBit (k + 1) (s.val - 1) := by
            unfold benesBit; split_ifs <;> omega
          have hblt : benesBit (k + 1) (s.val - 1) < k + 1 := benesBit_lt (by omega) (by omega)
          have hfl : flipWireBit (benesBit (k + 2) s.val) (benesBit_lt (by omega) s.isLt)
              (splitPow2 (k + 1) (side, p)) =
              splitPow2 (k + 1) (side, flipWireBit (benesBit (k + 1) (s.val - 1)) hblt p) :=
            (flipWireBit_congr hbit _ (Nat.lt_trans hblt (Nat.lt_succ_self (k + 1))) _).trans
              (flipWireBit_lower hblt side p)
          rw [hfl]
          simp only [hs0, ↓reduceIte, hsmid, ↓reduceDIte, Equiv.symm_apply_apply]
          cases side
          · exact benesStageCtrl_flip_eq (k + 1) (by omega) sub0 ⟨s.val - 1, by omega⟩ p
          · exact benesStageCtrl_flip_eq (k + 1) (by omega) sub1 ⟨s.val - 1, by omega⟩ p
        · have hlast : s.val = 2 * (k + 1) := by have := s.isLt; omega
          have hbit : benesBit (k + 2) s.val = k + 1 := by
            unfold benesBit; rw [hlast]; split_ifs <;> omega
          have hfl : flipWireBit (benesBit (k + 2) s.val) (benesBit_lt (by omega) s.isLt)
              (splitPow2 (k + 1) (side, p)) = splitPow2 (k + 1) (!side, p) :=
            (flipWireBit_congr hbit _ (Nat.lt_succ_self (k + 1)) _).trans (flipWireBit_top (k + 1) side p)
          rw [hfl]
          simp [hs0, hsmid]

/-- Every stage step of a valid Beneš configuration is an involution (hence bijective). -/
theorem stageStep_invol {d : ℕ} (hd : 1 ≤ d) (cfg : BenesCfg d) (s : Fin (2 * d - 1))
    (w : Fin (2 ^ d)) :
    stageStep hd s (benesStageCtrl d hd cfg s) (stageStep hd s (benesStageCtrl d hd cfg s) w) = w := by
  unfold stageStep
  by_cases hc : benesStageCtrl d hd cfg s w = true
  · simp only [hc, ↓reduceIte, benesStageCtrl_flip_eq, flipWireBit_invol]
  · simp only [hc, Bool.false_eq_true, ↓reduceIte]

/-- Wire position after traversing the first `t` stages (`0 ≤ t ≤ 2d - 1`) of `cfg`. -/
def benesTraj {d : ℕ} (hd : 1 ≤ d) (cfg : BenesCfg d) :
    (t : ℕ) → t ≤ 2 * d - 1 → Fin (2 ^ d) → Fin (2 ^ d)
  | 0, _, w => w
  | t + 1, ht, w =>
      stageStep hd ⟨t, by omega⟩ (benesStageCtrl d hd cfg ⟨t, by omega⟩)
        (benesTraj hd cfg t (by omega) w)

/-- For every `t ≤ 2d - 1`, `benesTraj hd cfg t ht` is injective on wires. -/
theorem benesTraj_injective {d : ℕ} (hd : 1 ≤ d) (cfg : BenesCfg d) :
    ∀ (t : ℕ) (ht : t ≤ 2 * d - 1), Function.Injective (benesTraj hd cfg t ht)
  | 0, _ => Function.injective_id
  | t + 1, ht =>
      (Function.Involutive.injective (stageStep_invol hd cfg ⟨t, by omega⟩)).comp
        (benesTraj_injective hd cfg t (by omega))

private theorem stageStep_inLayer {k : ℕ} (cfg : BenesCfg (k + 2)) (w : Fin (2 ^ (k + 2))) :
    stageStep (by omega : 1 ≤ k + 2) ⟨0, by omega⟩
      (benesStageCtrl (k + 2) (by omega) cfg ⟨0, by omega⟩) w =
      switchLayerPerm (k + 1) cfg.1 w := by
  rcases cfg with ⟨inCfg, sub0, sub1, outCfg⟩
  rcases hsp : (splitPow2 (k + 1)).symm w with ⟨side, p⟩
  have hw : w = splitPow2 (k + 1) (side, p) := by rw [← hsp, Equiv.apply_symm_apply]
  subst hw
  have hbit : benesBit (k + 2) 0 = k + 1 := by simp [benesBit]
  simp only [stageStep, benesStageCtrl, ↓reduceIte, Equiv.symm_apply_apply, switchLayerPerm,
    Equiv.trans_apply, Equiv.coe_fn_mk]
  cases h : inCfg p
  · simp
  · have hfl : flipWireBit (benesBit (k + 2) 0) (benesBit_lt (by omega) (by omega))
        (splitPow2 (k + 1) (side, p)) = splitPow2 (k + 1) (!side, p) :=
      (flipWireBit_congr hbit _ (Nat.lt_succ_self (k + 1)) _).trans (flipWireBit_top (k + 1) side p)
    simp only [↓reduceIte, hfl]
    cases side <;> rfl

private theorem stageStep_outLayer {k : ℕ} (cfg : BenesCfg (k + 2)) (w : Fin (2 ^ (k + 2))) :
    stageStep (by omega : 1 ≤ k + 2) ⟨2 * (k + 1), by omega⟩
      (benesStageCtrl (k + 2) (by omega) cfg ⟨2 * (k + 1), by omega⟩) w =
      switchLayerPerm (k + 1) cfg.2.2.2 w := by
  rcases cfg with ⟨inCfg, sub0, sub1, outCfg⟩
  rcases hsp : (splitPow2 (k + 1)).symm w with ⟨side, p⟩
  have hw : w = splitPow2 (k + 1) (side, p) := by rw [← hsp, Equiv.apply_symm_apply]
  subst hw
  have hne0 : ¬ (2 * (k + 1) = 0) := by omega
  have hnlt : ¬ (2 * (k + 1) < 2 * (k + 1)) := by omega
  have hbit : benesBit (k + 2) (2 * (k + 1)) = k + 1 := by
    unfold benesBit; split_ifs <;> omega
  simp only [stageStep, benesStageCtrl, hne0, ↓reduceIte, hnlt, ↓reduceDIte,
    Equiv.symm_apply_apply, switchLayerPerm, Equiv.trans_apply, Equiv.coe_fn_mk]
  cases h : outCfg p
  · simp
  · have hfl : flipWireBit (benesBit (k + 2) (2 * (k + 1))) (benesBit_lt (by omega) (by omega))
        (splitPow2 (k + 1) (side, p)) = splitPow2 (k + 1) (!side, p) :=
      (flipWireBit_congr hbit _ (Nat.lt_succ_self (k + 1)) _).trans (flipWireBit_top (k + 1) side p)
    simp only [↓reduceIte, hfl]
    cases side <;> rfl

private theorem benesTraj_mid_eq {k : ℕ} (cfg : BenesCfg (k + 2)) :
    ∀ (t : ℕ) (ht : t ≤ 2 * (k + 1) - 1) (side : Bool) (p : Fin (2 ^ (k + 1))),
      benesTraj (by omega : 1 ≤ k + 2) cfg (t + 1) (by omega)
        ((switchLayerPerm (k + 1) cfg.1)⁻¹ (splitPow2 (k + 1) (side, p))) =
      splitPow2 (k + 1) (side,
        if side then benesTraj (by omega : 1 ≤ k + 1) cfg.2.2.1 t ht p
        else benesTraj (by omega : 1 ≤ k + 1) cfg.2.1 t ht p)
  | 0, _, side, p => by
      dsimp only [benesTraj]
      rw [stageStep_inLayer]
      simp
  | t + 1, ht, side, p => by
      have ih := benesTraj_mid_eq cfg t (by omega) side p
      have hrec :
          benesTraj (by omega : 1 ≤ k + 2) cfg (t + 2) (by omega)
            ((switchLayerPerm (k + 1) cfg.1)⁻¹ (splitPow2 (k + 1) (side, p))) =
          stageStep (by omega : 1 ≤ k + 2) ⟨t + 1, by omega⟩
            (benesStageCtrl (k + 2) (by omega) cfg ⟨t + 1, by omega⟩)
            (benesTraj (by omega : 1 ≤ k + 2) cfg (t + 1) (by omega)
              ((switchLayerPerm (k + 1) cfg.1)⁻¹ (splitPow2 (k + 1) (side, p)))) := rfl
      rw [hrec, ih]
      rcases cfg with ⟨inCfg, sub0, sub1, outCfg⟩
      have hne0 : ¬ (t + 1 = 0) := by omega
      have hlt : t + 1 < 2 * (k + 1) := by omega
      have hbit : benesBit (k + 2) (t + 1) = benesBit (k + 1) t := by
        unfold benesBit; split_ifs <;> omega
      have hblt : benesBit (k + 1) t < k + 1 := benesBit_lt (by omega) (by omega)
      simp only [stageStep, benesStageCtrl, benesTraj, hne0, ↓reduceIte, hlt, ↓reduceDIte,
        Equiv.symm_apply_apply, Nat.add_sub_cancel]
      cases side
      · simp only [Bool.false_eq_true, ↓reduceIte]
        split_ifs with hc
        · exact (flipWireBit_congr hbit _ (Nat.lt_trans hblt (Nat.lt_succ_self (k + 1))) _).trans
            (flipWireBit_lower hblt false _)
        · rfl
      · simp only [↓reduceIte]
        split_ifs with hc
        · exact (flipWireBit_congr hbit _ (Nat.lt_trans hblt (Nat.lt_succ_self (k + 1))) _).trans
            (flipWireBit_lower hblt true _)
        · rfl

/-- **Exact Trajectory-Permutation Agreement:**
traversing all `2 * d - 1` stages of `benesTraj` realizes `Valiant76BenesSwitchNetworkCore.benesPerm`. -/
theorem benesTraj_full_eq_benesPerm :
    ∀ (d : ℕ) (hd : 1 ≤ d) (cfg : BenesCfg d) (w : Fin (2 ^ d)),
      benesTraj hd cfg (2 * d - 1) le_rfl w = benesPerm d cfg w
  | 0, h, _, _ => absurd h (by decide)
  | 1, _, c, w => by
      apply Fin.ext
      fin_cases w <;> cases c <;>
        simp [benesTraj, stageStep, benesStageCtrl, benesPerm, switchLayerPerm,
          splitPow2, flipWireBit, benesBit]
  | k + 2, _, cfg, w => by
      have hstep :
          benesTraj (by omega : 1 ≤ k + 2) cfg (2 * (k + 2) - 1) le_rfl w =
          stageStep (by omega : 1 ≤ k + 2) ⟨2 * (k + 1), by omega⟩
            (benesStageCtrl (k + 2) (by omega) cfg ⟨2 * (k + 1), by omega⟩)
            (benesTraj (by omega : 1 ≤ k + 2) cfg (2 * (k + 1)) (by omega) w) :=
        rfl
      rw [hstep, stageStep_outLayer]
      let u := switchLayerPerm (k + 1) cfg.1 w
      have hw : w = (switchLayerPerm (k + 1) cfg.1)⁻¹ u := by simp [u]
      rcases hsp : (splitPow2 (k + 1)).symm u with ⟨side, p⟩
      have hu : u = splitPow2 (k + 1) (side, p) := by rw [← hsp, Equiv.apply_symm_apply]
      have hmid := benesTraj_mid_eq cfg (2 * (k + 1) - 1) le_rfl side p
      have hw' : w = (switchLayerPerm (k + 1) cfg.1)⁻¹ (splitPow2 (k + 1) (side, p)) := by
        rw [← hu]; exact hw
      have hmid' : benesTraj (by omega : 1 ≤ k + 2) cfg (2 * (k + 1)) (by omega) w =
          splitPow2 (k + 1) (side,
            if side then benesPerm (k + 1) cfg.2.2.1 p else benesPerm (k + 1) cfg.2.1 p) := by
        rw [hw']
        have h1 := hmid
        rw [benesTraj_full_eq_benesPerm (k + 1) (by omega) cfg.2.2.1 p,
            benesTraj_full_eq_benesPerm (k + 1) (by omega) cfg.2.1 p] at h1
        exact h1
      rw [hmid']
      rcases cfg with ⟨inCfg, sub0, sub1, outCfg⟩
      simp only [benesPerm, Equiv.Perm.mul_apply, Equiv.trans_apply, Equiv.coe_fn_mk]
      change switchLayerPerm (k + 1) outCfg (splitPow2 (k + 1) (side,
          if side then benesPerm (k + 1) sub1 p else benesPerm (k + 1) sub0 p)) =
        switchLayerPerm (k + 1) outCfg (splitPow2 (k + 1)
          (let x := (splitPow2 (k + 1)).symm u; (x.1, if x.1 then benesPerm (k + 1) sub1 x.2
            else benesPerm (k + 1) sub0 x.2)))
      rw [hsp]

/-- Packing a wrapped butterfly vertex `(stage, wire)` into `Fin ((2 * d - 1) * 2 ^ d)`. -/
def packBenesV (d : ℕ) (s : Fin (2 * d - 1)) (w : Fin (2 ^ d)) : Fin ((2 * d - 1) * 2 ^ d) :=
  ⟨s.val * 2 ^ d + w.val, by
    have hs := s.isLt; have hw := w.isLt
    have hpos : 0 < 2 ^ d := Nat.pow_pos (by decide)
    nlinarith⟩

/-- Unpacking `Fin ((2 * d - 1) * 2 ^ d)` into `(stage, wire)`. -/
def unpackBenesV (d : ℕ) (v : Fin ((2 * d - 1) * 2 ^ d)) : Fin (2 * d - 1) × Fin (2 ^ d) :=
  (⟨v.val / 2 ^ d, Nat.div_lt_of_lt_mul (by linarith [v.isLt, mul_comm (2 * d - 1) (2 ^ d)])⟩,
   ⟨v.val % 2 ^ d, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩)

/-- `packBenesV` and `unpackBenesV` form an explicit equivalence. -/
def benesVEquiv (d : ℕ) : Fin (2 * d - 1) × Fin (2 ^ d) ≃ Fin ((2 * d - 1) * 2 ^ d) where
  toFun p := packBenesV d p.1 p.2
  invFun := unpackBenesV d
  left_inv p := by
    rcases p with ⟨s, w⟩
    have hpos : 0 < 2 ^ d := Nat.pow_pos (by decide)
    ext
    · simp only [unpackBenesV, packBenesV]
      rw [mul_comm s.val, Nat.mul_add_div hpos, Nat.div_eq_of_lt w.isLt, add_zero]
    · simp only [unpackBenesV, packBenesV]
      rw [mul_comm s.val, Nat.mul_add_mod, Nat.mod_eq_of_lt w.isLt]
  right_inv v := by
    apply Fin.ext
    simp only [packBenesV, unpackBenesV]
    rw [mul_comm, Nat.div_add_mod]

/-- Injectivity of `packBenesV`. -/
theorem packBenesV_inj {d : ℕ} {s₁ s₂ : Fin (2 * d - 1)} {w₁ w₂ : Fin (2 ^ d)}
    (h : packBenesV d s₁ w₁ = packBenesV d s₂ w₂) : s₁ = s₂ ∧ w₁ = w₂ :=
  Prod.mk.inj ((benesVEquiv d).injective h)

/-- Packing a wrapped butterfly edge `(stage, wire, cross)` into `Fin (2 * ((2 * d - 1) * 2 ^ d))`. -/
def packBenesE (d : ℕ) (s : Fin (2 * d - 1)) (w : Fin (2 ^ d)) (cross : Bool) :
    Fin (2 * ((2 * d - 1) * 2 ^ d)) :=
  ⟨2 * (packBenesV d s w).val + (if cross then 1 else 0), by
    have hv := (packBenesV d s w).isLt; split_ifs <;> omega⟩

/-- Unpacking `Fin (2 * ((2 * d - 1) * 2 ^ d))` into `(stage, wire, cross)`. -/
def unpackBenesE (d : ℕ) (e : Fin (2 * ((2 * d - 1) * 2 ^ d))) :
    Fin (2 * d - 1) × Fin (2 ^ d) × Bool :=
  let v : Fin ((2 * d - 1) * 2 ^ d) := ⟨e.val / 2, by omega⟩
  let sw := unpackBenesV d v
  (sw.1, sw.2, e.val % 2 == 1)

/-- `packBenesE` and `unpackBenesE` form an explicit equivalence. -/
def benesEEquiv (d : ℕ) :
    Fin (2 * d - 1) × Fin (2 ^ d) × Bool ≃ Fin (2 * ((2 * d - 1) * 2 ^ d)) where
  toFun t := packBenesE d t.1 t.2.1 t.2.2
  invFun := unpackBenesE d
  left_inv t := by
    rcases t with ⟨s, w, c⟩
    have hinv : unpackBenesV d ⟨(2 * (packBenesV d s w).val + if c then 1 else 0) / 2, by
        have := (packBenesV d s w).isLt; split_ifs <;> omega⟩ = (s, w) := by
      have hdiv : (2 * (packBenesV d s w).val + if c then 1 else 0) / 2 = (packBenesV d s w).val := by
        split_ifs <;> omega
      have hfeq : (⟨(2 * (packBenesV d s w).val + if c then 1 else 0) / 2, by
          have := (packBenesV d s w).isLt; split_ifs <;> omega⟩ :
            Fin ((2 * d - 1) * 2 ^ d)) = packBenesV d s w := Fin.ext hdiv
      rw [hfeq]
      exact (benesVEquiv d).left_inv (s, w)
    ext
    · exact congrArg (fun p => p.1.val) hinv
    · exact congrArg (fun p => p.2.val) hinv
    · simp only [unpackBenesE, packBenesE]; cases c <;> simp
  right_inv e := by
    apply Fin.ext
    dsimp only [packBenesE, unpackBenesE]
    have hback := (benesVEquiv d).right_inv ⟨e.val / 2, by omega⟩
    change packBenesV d (unpackBenesV d ⟨e.val / 2, by omega⟩).1
      (unpackBenesV d ⟨e.val / 2, by omega⟩).2 = ⟨e.val / 2, by omega⟩ at hback
    rw [hback]
    dsimp only
    by_cases h : e.val % 2 = 1 <;> (simp [h]; omega)

/-- Injectivity of `packBenesE`. -/
theorem packBenesE_inj {d : ℕ} {s₁ s₂ : Fin (2 * d - 1)} {w₁ w₂ : Fin (2 ^ d)} {c₁ c₂ : Bool}
    (h : packBenesE d s₁ w₁ c₁ = packBenesE d s₂ w₂ c₂) : s₁ = s₂ ∧ w₁ = w₂ ∧ c₁ = c₂ := by
  have h' := (benesEEquiv d).injective (show benesEEquiv d (s₁, w₁, c₁) = benesEEquiv d (s₂, w₂, c₂) from h)
  rcases Prod.mk.inj h' with ⟨h1, h2⟩
  rcases Prod.mk.inj h2 with ⟨h3, h4⟩
  exact ⟨h1, h3, h4⟩

/-- Cyclic successor stage `(s + 1) mod (2 * d - 1)`. -/
def nextStage {d : ℕ} (hd : 2 ≤ d) (s : Fin (2 * d - 1)) : Fin (2 * d - 1) :=
  ⟨(s.val + 1) % (2 * d - 1), Nat.mod_lt _ (by omega)⟩

/-- Cyclic predecessor stage `(s + 2 * d - 2) mod (2 * d - 1)`. -/
def prevStage {d : ℕ} (hd : 2 ≤ d) (s : Fin (2 * d - 1)) : Fin (2 * d - 1) :=
  ⟨(s.val + (2 * d - 2)) % (2 * d - 1), Nat.mod_lt _ (by omega)⟩

/-- `nextStage` never equals `s` when `d ≥ 2`. -/
theorem nextStage_ne {d : ℕ} (hd : 2 ≤ d) (s : Fin (2 * d - 1)) : nextStage hd s ≠ s := by
  intro h
  have hv := congrArg Fin.val h
  dsimp only [nextStage] at hv
  have hs := s.isLt
  by_cases hlt : s.val + 1 < 2 * d - 1
  · rw [Nat.mod_eq_of_lt hlt] at hv; omega
  · have heq : s.val + 1 = 2 * d - 1 := by omega
    rw [heq, Nat.mod_self] at hv; omega

/-- `nextStage` and `prevStage` are inverses. -/
theorem nextStage_prevStage {d : ℕ} (hd : 2 ≤ d) (s : Fin (2 * d - 1)) :
    nextStage hd (prevStage hd s) = s := by
  apply Fin.ext
  dsimp only [nextStage, prevStage]
  have hs := s.isLt
  rw [Nat.mod_add_mod]
  have hrew : s.val + (2 * d - 2) + 1 = s.val + (2 * d - 1) := by omega
  rw [hrew, Nat.add_mod_right, Nat.mod_eq_of_lt hs]

/-- `prevStage` and `nextStage` are inverses. -/
theorem prevStage_nextStage {d : ℕ} (hd : 2 ≤ d) (s : Fin (2 * d - 1)) :
    prevStage hd (nextStage hd s) = s := by
  apply Fin.ext
  dsimp only [nextStage, prevStage]
  have hs := s.isLt
  rw [Nat.mod_add_mod]
  have hrew : s.val + 1 + (2 * d - 2) = s.val + (2 * d - 1) := by omega
  rw [hrew, Nat.add_mod_right, Nat.mod_eq_of_lt hs]

/-- **Explicit Wrapped Beneš Butterfly Graph `G_d` (`d ≥ 2`):**
has `(2d - 1) · 2^d` vertices, `2 · (2d - 1) · 2^d` edges, is `4`-regular and connected, and is
`(2^(d - 1) - 1)`-routable via `Valiant76BenesSwitchNetworkCore.benesRoute`. -/
def benesButterflyGraph (d : ℕ) (hd : 2 ≤ d) : UrqGraph where
  numV := (2 * d - 1) * 2 ^ d
  numE := 2 * ((2 * d - 1) * 2 ^ d)
  endpoints e :=
    let (s, w, cross) := unpackBenesE d e
    let w' := if cross then flipWireBit (benesBit d s.val) (benesBit_lt (by omega) s.isLt) w else w
    (packBenesV d s w, packBenesV d (nextStage hd s) w')
  no_loop e := by
    intro h
    rcases he : unpackBenesE d e with ⟨s, w, cross⟩
    simp only [he] at h
    exact nextStage_ne hd s (packBenesV_inj h).1.symm

/-- `benesButterflyGraph d hd` is `4`-regular (every vertex has `2` outgoing and `2` incoming
butterfly edges). -/
theorem benesButterflyGraph_isRegular_four (d : ℕ) (hd : 2 ≤ d) :
    (benesButterflyGraph d hd).IsRegular 4 := by
  intro v
  rcases hv : unpackBenesV d v with ⟨s, w⟩
  have hv_eq : v = packBenesV d s w := by
    have := (benesVEquiv d).right_inv v
    change packBenesV d (unpackBenesV d v).1 (unpackBenesV d v).2 = v at this
    rw [hv] at this; exact this.symm
  let sp := prevStage hd s
  let wFlip := flipWireBit (benesBit d sp.val) (benesBit_lt (by omega) sp.isLt) w
  let e1 : Fin (benesButterflyGraph d hd).numE := packBenesE d s w false
  let e2 : Fin (benesButterflyGraph d hd).numE := packBenesE d s w true
  let e3 : Fin (benesButterflyGraph d hd).numE := packBenesE d sp w false
  let e4 : Fin (benesButterflyGraph d hd).numE := packBenesE d sp wFlip true
  have hinc : (benesButterflyGraph d hd).incEdges v = ({e1, e2, e3, e4} : Finset _) := by
    ext e
    rw [UrqGraph.mem_incEdges, Finset.mem_insert, Finset.mem_insert, Finset.mem_insert,
      Finset.mem_singleton]
    rcases he : unpackBenesE d e with ⟨se, we, ce⟩
    have he_eq : e = packBenesE d se we ce := by
      have := (benesEEquiv d).right_inv e
      change packBenesE d (unpackBenesE d e).1 (unpackBenesE d e).2.1 (unpackBenesE d e).2.2 = e at this
      rw [he] at this; exact this.symm
    have hend : (benesButterflyGraph d hd).endpoints e =
        (packBenesV d se we,
         packBenesV d (nextStage hd se)
           (if ce then flipWireBit (benesBit d se.val) (benesBit_lt (by omega) se.isLt) we else we)) := by
      simp [benesButterflyGraph, he]
    rw [hend, hv_eq]
    constructor
    · rintro (hleft | hright)
      · obtain ⟨hs', hw'⟩ := packBenesV_inj hleft
        subst hs' hw'
        cases ce
        · exact Or.inl he_eq
        · exact Or.inr (Or.inl he_eq)
      · obtain ⟨hs', hw'⟩ := packBenesV_inj hright
        have hse : se = sp := by rw [← prevStage_nextStage hd se, hs']
        subst hse
        cases ce
        · simp only [Bool.false_eq_true, ↓reduceIte] at hw'
          subst hw'
          exact Or.inr (Or.inr (Or.inl he_eq))
        · simp only [↓reduceIte] at hw'
          have hwe : we = wFlip := by
            have := congrArg (flipWireBit (benesBit d sp.val) (benesBit_lt (by omega) sp.isLt)) hw'
            simpa [flipWireBit_invol, wFlip] using this
          subst hwe
          exact Or.inr (Or.inr (Or.inr he_eq))
    · rintro (rfl | rfl | rfl | rfl)
      · obtain ⟨rfl, rfl, rfl⟩ := packBenesE_inj he_eq
        exact Or.inl rfl
      · obtain ⟨rfl, rfl, rfl⟩ := packBenesE_inj he_eq
        exact Or.inl rfl
      · obtain ⟨rfl, rfl, rfl⟩ := packBenesE_inj he_eq
        exact Or.inr (congrArg (fun x => packBenesV d x w) (nextStage_prevStage hd s))
      · obtain ⟨rfl, rfl, rfl⟩ := packBenesE_inj he_eq
        refine Or.inr ?_
        simp only [↓reduceIte]
        have h1 : flipWireBit (benesBit d sp.val) (benesBit_lt (by omega) sp.isLt) wFlip = w :=
          flipWireBit_invol _ _ w
        have h2 : nextStage hd sp = s := nextStage_prevStage hd s
        rw [h1, h2]
  have hsp_ne : s ≠ sp := fun h =>
    nextStage_ne hd sp (by rw [nextStage_prevStage, h])
  have h12 : e1 ≠ e2 := fun h => by obtain ⟨_, _, hc⟩ := packBenesE_inj h; exact absurd hc (by decide)
  have h13 : e1 ≠ e3 := fun h => hsp_ne (packBenesE_inj h).1
  have h14 : e1 ≠ e4 := fun h => hsp_ne (packBenesE_inj h).1
  have h23 : e2 ≠ e3 := fun h => hsp_ne (packBenesE_inj h).1
  have h24 : e2 ≠ e4 := fun h => hsp_ne (packBenesE_inj h).1
  have h34 : e3 ≠ e4 := fun h => by obtain ⟨_, _, hc⟩ := packBenesE_inj h; exact absurd hc (by decide)
  unfold UrqGraph.degree
  rw [hinc, Finset.card_insert_of_notMem (by simp [h12, h13, h14]),
    Finset.card_insert_of_notMem (by simp [h23, h24]), Finset.card_pair h34]

private theorem benes_step_walk (d : ℕ) (hd : 2 ≤ d) (s : Fin (2 * d - 1)) (w : Fin (2 ^ d))
    (cross : Bool) :
    Nonempty (EdgeWalk (benesButterflyGraph d hd) (packBenesV d s w)
      (packBenesV d (nextStage hd s)
        (if cross then flipWireBit (benesBit d s.val) (benesBit_lt (by omega) s.isLt) w else w))) := by
  let e := packBenesE d s w cross
  have hend : (benesButterflyGraph d hd).endpoints e =
      (packBenesV d s w, packBenesV d (nextStage hd s)
        (if cross then flipWireBit (benesBit d s.val) (benesBit_lt (by omega) s.isLt) w else w)) := by
    have hu : unpackBenesE d e = (s, w, cross) := (benesEEquiv d).left_inv (s, w, cross)
    simp [benesButterflyGraph, hu]
  exact ⟨.cons e (Or.inl ⟨congrArg Prod.fst hend, congrArg Prod.snd hend⟩) (.nil _)⟩

private theorem benes_reach_same_wire (d : ℕ) (hd : 2 ≤ d) (w : Fin (2 ^ d)) :
    ∀ (t : ℕ) (ht : t < 2 * d - 1),
      Nonempty (EdgeWalk (benesButterflyGraph d hd)
        (packBenesV d ⟨0, by omega⟩ w) (packBenesV d ⟨t, ht⟩ w))
  | 0, _ => ⟨.nil _⟩
  | t + 1, ht => by
      obtain ⟨p⟩ := benes_reach_same_wire d hd w t (by omega)
      obtain ⟨step⟩ := benes_step_walk d hd ⟨t, by omega⟩ w false
      have hnext : nextStage hd ⟨t, by omega⟩ = ⟨t + 1, ht⟩ := by
        apply Fin.ext; simp only [nextStage]; exact Nat.mod_eq_of_lt ht
      simp only [Bool.false_eq_true, ↓reduceIte, hnext] at step
      exact ⟨p.append step⟩

private theorem benes_walk_rev {G : UrqGraph} {u v : Fin G.numV} (p : EdgeWalk G u v) :
    Nonempty (EdgeWalk G v u) := by
  induction p with
  | nil x => exact ⟨.nil x⟩
  | cons e he rest ih =>
      obtain ⟨q⟩ := ih
      exact ⟨q.append (.cons e he.symm (.nil _))⟩

private theorem benes_reach_layer0 (d : ℕ) (hd : 2 ≤ d) (w : Fin (2 ^ d)) :
    Nonempty (EdgeWalk (benesButterflyGraph d hd)
      (packBenesV d ⟨0, by omega⟩ ⟨0, Nat.pow_pos (by decide)⟩)
      (packBenesV d ⟨0, by omega⟩ w)) := by
  let π : Equiv.Perm (Fin (2 ^ d)) := Equiv.swap ⟨0, Nat.pow_pos (by decide)⟩ w
  let cfg := benesRoute d π
  have hwalk : ∀ (t : ℕ) (ht : t ≤ 2 * d - 1),
      Nonempty (EdgeWalk (benesButterflyGraph d hd)
        (packBenesV d ⟨0, by omega⟩ ⟨0, Nat.pow_pos (by decide)⟩)
        (packBenesV d ⟨t % (2 * d - 1), Nat.mod_lt _ (by omega)⟩
          (benesTraj (by omega) cfg t ht ⟨0, Nat.pow_pos (by decide)⟩))) := by
    intro t
    induction t with
    | zero => intro _; exact ⟨.nil _⟩
    | succ t ih =>
        intro ht
        obtain ⟨p⟩ := ih (by omega)
        have hlt : t < 2 * d - 1 := by omega
        have htmod : (⟨t % (2 * d - 1), Nat.mod_lt _ (by omega)⟩ : Fin (2 * d - 1)) = ⟨t, hlt⟩ :=
          Fin.ext (Nat.mod_eq_of_lt hlt)
        rw [htmod] at p
        let wt := benesTraj (by omega) cfg t (by omega) ⟨0, Nat.pow_pos (by decide)⟩
        let cross := benesStageCtrl d (by omega) cfg ⟨t, hlt⟩ wt
        obtain ⟨step⟩ := benes_step_walk d hd ⟨t, hlt⟩ wt cross
        exact ⟨p.append step⟩
  obtain ⟨p⟩ := hwalk (2 * d - 1) le_rfl
  have hmod0 : (⟨(2 * d - 1) % (2 * d - 1), Nat.mod_lt _ (by omega)⟩ : Fin (2 * d - 1)) =
      ⟨0, by omega⟩ := Fin.ext (Nat.mod_self _)
  have hend : benesTraj (by omega) cfg (2 * d - 1) le_rfl ⟨0, Nat.pow_pos (by decide)⟩ = w := by
    rw [benesTraj_full_eq_benesPerm, benesPerm_benesRoute]
    simp [π]
  rw [hmod0, hend] at p
  exact ⟨p⟩

/-- `benesButterflyGraph d hd` is connected for every `d ≥ 2`. -/
theorem benesButterflyGraph_isConnected (d : ℕ) (hd : 2 ≤ d) :
    (benesButterflyGraph d hd).IsConnected := by
  intro u v
  let z0 := packBenesV d ⟨0, by omega⟩ ⟨0, Nat.pow_pos (by decide)⟩
  have hfrom0 : ∀ x : Fin ((2 * d - 1) * 2 ^ d),
      Nonempty (EdgeWalk (benesButterflyGraph d hd) z0 x) := by
    intro x
    rcases hx : unpackBenesV d x with ⟨sx, wx⟩
    have hx_eq : x = packBenesV d sx wx := by
      have := (benesVEquiv d).right_inv x
      change packBenesV d (unpackBenesV d x).1 (unpackBenesV d x).2 = x at this
      rw [hx] at this; exact this.symm
    obtain ⟨p1⟩ := benes_reach_layer0 d hd wx
    obtain ⟨p2⟩ := benes_reach_same_wire d hd wx sx.val sx.isLt
    rw [hx_eq]
    exact ⟨p1.append p2⟩
  obtain ⟨pu⟩ := hfrom0 u
  obtain ⟨pv⟩ := hfrom0 v
  obtain ⟨pu_rev⟩ := benes_walk_rev pu
  exact ⟨pu_rev.append pv⟩

/-- Vertex packing typed directly in `Fin (benesButterflyGraph d hd).numV`. -/
def benesNode (d : ℕ) (hd : 2 ≤ d) (s : Fin (2 * d - 1)) (w : Fin (2 ^ d)) :
    Fin (benesButterflyGraph d hd).numV :=
  packBenesV d s w

/-- Vertex unpacking typed directly from `Fin (benesButterflyGraph d hd).numV`. -/
def unbenesNode (d : ℕ) (hd : 2 ≤ d) (v : Fin (benesButterflyGraph d hd).numV) :
    Fin (2 * d - 1) × Fin (2 ^ d) :=
  unpackBenesV d v

/-- Edge packing typed directly in `Fin (benesButterflyGraph d hd).numE`. -/
def benesEdge (d : ℕ) (hd : 2 ≤ d) (s : Fin (2 * d - 1)) (w : Fin (2 ^ d)) (cross : Bool) :
    Fin (benesButterflyGraph d hd).numE :=
  packBenesE d s w cross

/-- Injectivity of `benesNode`. -/
theorem benesNode_inj {d : ℕ} {hd : 2 ≤ d} {s₁ s₂ : Fin (2 * d - 1)} {w₁ w₂ : Fin (2 ^ d)}
    (h : benesNode d hd s₁ w₁ = benesNode d hd s₂ w₂) : s₁ = s₂ ∧ w₁ = w₂ :=
  packBenesV_inj h

/-- Left inverse of `benesNode` / `unbenesNode`. -/
theorem unbenesNode_benesNode {d : ℕ} {hd : 2 ≤ d} (s : Fin (2 * d - 1)) (w : Fin (2 ^ d)) :
    unbenesNode d hd (benesNode d hd s w) = (s, w) :=
  (benesVEquiv d).left_inv (s, w)

/-- Injectivity of `benesEdge`. -/
theorem benesEdge_inj {d : ℕ} {hd : 2 ≤ d} {s₁ s₂ : Fin (2 * d - 1)} {w₁ w₂ : Fin (2 ^ d)}
    {c₁ c₂ : Bool} (h : benesEdge d hd s₁ w₁ c₁ = benesEdge d hd s₂ w₂ c₂) :
    s₁ = s₂ ∧ w₁ = w₂ ∧ c₁ = c₂ :=
  packBenesE_inj h

/-- Endpoints of `benesEdge d hd s w cross` in `benesButterflyGraph d hd`. -/
theorem benesButterflyGraph_endpoints_benesEdge (d : ℕ) (hd : 2 ≤ d)
    (s : Fin (2 * d - 1)) (w : Fin (2 ^ d)) (cross : Bool) :
    (benesButterflyGraph d hd).endpoints (benesEdge d hd s w cross) =
      (benesNode d hd s w,
       benesNode d hd (nextStage hd s)
         (if cross then flipWireBit (benesBit d s.val) (benesBit_lt (by omega) s.isLt) w else w)) := by
  have hu : unpackBenesE d (packBenesE d s w cross) = (s, w, cross) :=
    (benesEEquiv d).left_inv (s, w, cross)
  change (let (s', w', c') := unpackBenesE d (packBenesE d s w cross);
    let w'' := if c' then flipWireBit (benesBit d s'.val) (benesBit_lt (by omega) s'.isLt) w' else w';
    (packBenesV d s' w', packBenesV d (nextStage hd s') w'')) = _
  rw [hu]
  rfl

/-- The `2^d - 1 = 2*(2^(d-1) - 1) + 1` terminals of `benesButterflyGraph d hd`: wires
`0, ..., 2^d - 2` at stage `0`. -/
def benesTerminals (d : ℕ) (hd : 2 ≤ d) : Finset (Fin (benesButterflyGraph d hd).numV) :=
  (Finset.univ.filter fun w : Fin (2 ^ d) => w.val < 2 ^ d - 1).image
    (fun w => benesNode d hd ⟨0, by omega⟩ w)

/-- Membership characterization for `benesTerminals`. -/
theorem mem_benesTerminals {d : ℕ} {hd : 2 ≤ d} {v : Fin (benesButterflyGraph d hd).numV} :
    v ∈ benesTerminals d hd ↔
      ∃ w : Fin (2 ^ d), w.val < 2 ^ d - 1 ∧ benesNode d hd ⟨0, by omega⟩ w = v := by
  unfold benesTerminals
  simp [Finset.mem_image]

/-- Exact terminal cardinality `|benesTerminals d hd| = 2 * (2^(d - 1) - 1) + 1`. -/
theorem benesTerminals_card (d : ℕ) (hd : 2 ≤ d) :
    (benesTerminals d hd).card = 2 * (2 ^ (d - 1) - 1) + 1 := by
  unfold benesTerminals
  rw [Finset.card_image_of_injective _ (fun w₁ w₂ h => (benesNode_inj h).2)]
  have hfilt : (Finset.univ.filter fun w : Fin (2 ^ d) => w.val < 2 ^ d - 1) =
      Finset.univ.erase ⟨2 ^ d - 1, Nat.sub_lt (Nat.pow_pos (by decide)) (by decide)⟩ := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
    rw [ne_eq, Fin.ext_iff]
    change w.val < 2 ^ d - 1 ↔ w.val ≠ 2 ^ d - 1
    have hw := w.isLt
    omega
  rw [hfilt, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  have hpow : 2 ^ d = 2 * 2 ^ (d - 1) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hd
    rw [show 2 + m - 1 = m + 1 by omega, show 2 + m = (m + 1) + 1 by omega, Nat.pow_succ]
    ring
  have hpos : 1 ≤ 2 ^ (d - 1) := Nat.one_le_pow _ _ (by decide)
  omega

/-- Edge set traversed by starting wire `a` through all `2d - 1` stages of configuration `cfg`. -/
def benesWireEdgeSet (d : ℕ) (hd : 2 ≤ d) (cfg : BenesCfg d) (a : Fin (2 ^ d)) :
    Finset (Fin (benesButterflyGraph d hd).numE) :=
  Finset.univ.image fun s : Fin (2 * d - 1) =>
    let w := benesTraj (by omega) cfg s.val (Nat.le_of_lt s.isLt) a
    benesEdge d hd s w (benesStageCtrl d (by omega) cfg s w)

/-- For distinct starting wires `a₁ ≠ a₂`, `benesWireEdgeSet` produces completely edge-disjoint
edge sets. -/
theorem benesWireEdgeSet_disjoint (d : ℕ) (hd : 2 ≤ d) (cfg : BenesCfg d)
    {a₁ a₂ : Fin (2 ^ d)} (hne : a₁ ≠ a₂) :
    Disjoint (benesWireEdgeSet d hd cfg a₁) (benesWireEdgeSet d hd cfg a₂) := by
  rw [Finset.disjoint_left]
  intro e he1 he2
  simp only [benesWireEdgeSet, Finset.mem_image, Finset.mem_univ, true_and] at he1 he2
  obtain ⟨s1, rfl⟩ := he1
  obtain ⟨s2, h2⟩ := he2
  obtain ⟨hs, hw, _⟩ := benesEdge_inj h2
  subst hs
  exact hne (benesTraj_injective (by omega) cfg s2.val (Nat.le_of_lt s2.isLt) hw).symm

/-- The vertex parity of `benesWireEdgeSet d hd cfg a` is `1` at `(0, a)` and `(0, benesPerm d cfg a)`
(when `a ≠ benesPerm d cfg a`) and `0` everywhere else. -/
theorem benesWireEdgeSet_parity (d : ℕ) (hd : 2 ≤ d) (cfg : BenesCfg d) (a : Fin (2 ^ d))
    (v : Fin (benesButterflyGraph d hd).numV) :
    vertexParity (benesButterflyGraph d hd) (edgeIndicator (benesWireEdgeSet d hd cfg a)) v =
      (if v = benesNode d hd ⟨0, by omega⟩ a then 1 else 0) +
      (if v = benesNode d hd ⟨0, by omega⟩ (benesPerm d cfg a) then 1 else 0) := by
  have hbuild : ∀ (t : ℕ) (ht : t ≤ 2 * d - 1),
      ∃ p : EdgeWalk (benesButterflyGraph d hd)
        (benesNode d hd ⟨0, by omega⟩ a)
        (benesNode d hd ⟨t % (2 * d - 1), Nat.mod_lt _ (by omega)⟩
          (benesTraj (by omega) cfg t ht a)),
        p.indicator = edgeIndicator ((Finset.univ.filter fun s : Fin (2 * d - 1) => s.val < t).image
          fun s : Fin (2 * d - 1) =>
            let w := benesTraj (by omega) cfg s.val (Nat.le_of_lt s.isLt) a
            benesEdge d hd s w (benesStageCtrl d (by omega) cfg s w)) := by
    intro t
    induction t with
    | zero =>
        intro _
        refine ⟨.nil _, ?_⟩
        ext e; simp [EdgeWalk.indicator, edgeIndicator]
    | succ t ih =>
        intro ht
        obtain ⟨p, hp⟩ := ih (by omega)
        have hlt : t < 2 * d - 1 := by omega
        have htmod : (⟨t % (2 * d - 1), Nat.mod_lt _ (by omega)⟩ : Fin (2 * d - 1)) = ⟨t, hlt⟩ :=
          Fin.ext (Nat.mod_eq_of_lt hlt)
        let wt := benesTraj (by omega) cfg t (by omega) a
        let ctrl := benesStageCtrl d (by omega) cfg ⟨t, hlt⟩ wt
        let et := benesEdge d hd ⟨t, hlt⟩ wt ctrl
        have hend : (benesButterflyGraph d hd).endpoints et =
            (benesNode d hd ⟨t, hlt⟩ wt,
             benesNode d hd (nextStage hd ⟨t, hlt⟩)
               (stageStep (by omega) ⟨t, hlt⟩ (benesStageCtrl d (by omega) cfg ⟨t, hlt⟩) wt)) := by
          simpa [stageStep, ctrl] using benesButterflyGraph_endpoints_benesEdge d hd ⟨t, hlt⟩ wt ctrl
        let hstep_base : EdgeWalk (benesButterflyGraph d hd)
            (benesNode d hd ⟨t, hlt⟩ wt)
            (benesNode d hd ⟨(t + 1) % (2 * d - 1), Nat.mod_lt _ (by omega)⟩
              (benesTraj (by omega) cfg (t + 1) ht a)) :=
          .cons et (Or.inl ⟨congrArg Prod.fst hend, congrArg Prod.snd hend⟩) (.nil _)
        have hstep_base_ind : hstep_base.indicator = singleEdgeAssign et := by
          change singleEdgeAssign et + 0 = singleEdgeAssign et
          exact add_zero _
        have hcast : ∀ {u₁ u₂ w : Fin (benesButterflyGraph d hd).numV} (hu : u₁ = u₂)
            (q : EdgeWalk (benesButterflyGraph d hd) u₂ w),
            ∃ q' : EdgeWalk (benesButterflyGraph d hd) u₁ w, q'.indicator = q.indicator := by
          rintro u₁ u₂ w rfl q; exact ⟨q, rfl⟩
        obtain ⟨hstep, hstep_ind0⟩ := hcast (congrArg (fun s => benesNode d hd s wt) htmod) hstep_base
        have hstep_ind : hstep.indicator = singleEdgeAssign et := hstep_ind0.trans hstep_base_ind
        refine ⟨p.append hstep, ?_⟩
        have happ : ∀ {G : UrqGraph} {x y z : Fin G.numV} (q₁ : EdgeWalk G x y) (q₂ : EdgeWalk G y z),
            (q₁.append q₂).indicator = q₁.indicator + q₂.indicator := by
          intro G x y z q₁ q₂
          induction q₁ with
          | nil _ => simp [EdgeWalk.append, EdgeWalk.indicator]
          | cons e he r ihq =>
              simp only [EdgeWalk.append, EdgeWalk.indicator, ihq, add_assoc]
        rw [happ, hp, hstep_ind]
        ext e
        simp only [Pi.add_apply, edgeIndicator, singleEdgeAssign, Finset.mem_image,
          Finset.mem_filter, Finset.mem_univ, true_and]
        have hnot : ¬ (∃ s : Fin (2 * d - 1), s.val < t ∧
            (let w := benesTraj (by omega) cfg s.val (Nat.le_of_lt s.isLt) a;
             benesEdge d hd s w (benesStageCtrl d (by omega) cfg s w)) = et) := by
          rintro ⟨s, hs, heq⟩
          have hs_eq := (benesEdge_inj heq).1
          have := congrArg Fin.val hs_eq
          dsimp only at this
          omega
        by_cases he : e = et
        · subst he
          simp only [↓reduceIte, hnot, zero_add]
          have hex : ∃ s : Fin (2 * d - 1), s.val < t + 1 ∧
              benesEdge d hd s (benesTraj (by omega) cfg s.val (Nat.le_of_lt s.isLt) a)
                (benesStageCtrl d (by omega) cfg s
                  (benesTraj (by omega) cfg s.val (Nat.le_of_lt s.isLt) a)) = et :=
            ⟨⟨t, hlt⟩, Nat.lt_succ_self t, rfl⟩
          simp only [hex, ↓reduceIte]
        · simp only [he, ↓reduceIte, add_zero]
          have hiff : (∃ s : Fin (2 * d - 1), s.val < t + 1 ∧
              benesEdge d hd s (benesTraj (by omega) cfg s.val (Nat.le_of_lt s.isLt) a)
                (benesStageCtrl d (by omega) cfg s
                  (benesTraj (by omega) cfg s.val (Nat.le_of_lt s.isLt) a)) = e) ↔
              (∃ s : Fin (2 * d - 1), s.val < t ∧
              benesEdge d hd s (benesTraj (by omega) cfg s.val (Nat.le_of_lt s.isLt) a)
                (benesStageCtrl d (by omega) cfg s
                  (benesTraj (by omega) cfg s.val (Nat.le_of_lt s.isLt) a)) = e) := by
            constructor
            · rintro ⟨s, hs, hse⟩
              by_cases hst : s.val = t
              · have hs_eq : s = ⟨t, hlt⟩ := Fin.ext hst
                subst hs_eq
                exact absurd hse.symm he
              · exact ⟨s, by omega, hse⟩
            · rintro ⟨s, hs, hse⟩
              exact ⟨s, by omega, hse⟩
          simp only [hiff]
  obtain ⟨p, hp⟩ := hbuild (2 * d - 1) le_rfl
  have hfull : (Finset.univ.filter fun s : Fin (2 * d - 1) => s.val < 2 * d - 1) = Finset.univ := by
    ext s; simp
  rw [hfull] at hp
  have hpar := tseitin_flip_path_satisfies_except_endpoints p 0 v
  simp only [zero_add, vertexParity_zero] at hpar
  rw [hp] at hpar
  have hmod0 : (⟨(2 * d - 1) % (2 * d - 1), Nat.mod_lt _ (by omega)⟩ : Fin (2 * d - 1)) =
      ⟨0, by omega⟩ := Fin.ext (Nat.mod_self _)
  have hend : benesTraj (by omega) cfg (2 * d - 1) le_rfl a = benesPerm d cfg a :=
    benesTraj_full_eq_benesPerm d (by omega) cfg a
  rw [hmod0, hend] at hpar
  exact hpar

/-- **Zero-Black-Box Explicit `k`-Routable Degree-`4` Graph (`benesButterflyGraph_kRoutable`):**
for every `d ≥ 2`, `benesButterflyGraph d hd` (`(2d - 1) · 2^d` vertices, `2 · (2d - 1) · 2^d`
edges, `4`-regular, connected) is `(2^(d - 1) - 1)`-routable, constructed directly from
`Valiant76BenesSwitchNetworkCore.{benesRoute, benesPerm_benesRoute, extendPartialInj}` with
zero probabilistic routing black boxes. -/
noncomputable def benesButterflyGraph_kRoutable (d : ℕ) (hd : 2 ≤ d) :
    KRoutable (benesButterflyGraph d hd) (2 ^ (d - 1) - 1) := by
  classical
  let T := benesTerminals d hd
  let pairWires : (P : TerminalPairing (benesButterflyGraph d hd) T) →
      ∀ p ∈ P.pairs, Fin (2 ^ d) × Fin (2 ^ d) := fun P p hp =>
    let ws : Finset (Fin (2 ^ d)) := p.image fun v => (unbenesNode d hd v).2
    have hws_card : ws.card = 2 := by
      have hinj : Set.InjOn (fun v => (unbenesNode d hd v).2) (p : Set _) := by
        intro v₁ hv₁ v₂ hv₂ heq
        obtain ⟨w₁, _, rfl⟩ := mem_benesTerminals.mp (P.subset_T p hp hv₁)
        obtain ⟨w₂, _, rfl⟩ := mem_benesTerminals.mp (P.subset_T p hp hv₂)
        have h1 : (unbenesNode d hd (benesNode d hd ⟨0, by omega⟩ w₁)).2 = w₁ :=
          congrArg Prod.snd (unbenesNode_benesNode ⟨0, by omega⟩ w₁)
        have h2 : (unbenesNode d hd (benesNode d hd ⟨0, by omega⟩ w₂)).2 = w₂ :=
          congrArg Prod.snd (unbenesNode_benesNode ⟨0, by omega⟩ w₂)
        dsimp only at heq
        rw [h1, h2] at heq
        rw [heq]
      rw [Finset.card_image_of_injOn hinj, P.card_two p hp]
    have hne : ws.Nonempty := Finset.card_pos.mp (by omega)
    (ws.min' hne, ws.max' hne)
  have hpair_spec : ∀ (P : TerminalPairing (benesButterflyGraph d hd) T)
      (p : Finset _) (hp : p ∈ P.pairs),
      let (a, b) := pairWires P p hp
      a < b ∧ p = ({benesNode d hd ⟨0, by omega⟩ a, benesNode d hd ⟨0, by omega⟩ b} : Finset _) := by
    intro P p hp
    dsimp only [pairWires]
    set ws : Finset (Fin (2 ^ d)) := p.image fun v => (unbenesNode d hd v).2
    have hws_card : ws.card = 2 := by
      have hinj : Set.InjOn (fun v => (unbenesNode d hd v).2) (p : Set _) := by
        intro v₁ hv₁ v₂ hv₂ heq
        obtain ⟨w₁, _, rfl⟩ := mem_benesTerminals.mp (P.subset_T p hp hv₁)
        obtain ⟨w₂, _, rfl⟩ := mem_benesTerminals.mp (P.subset_T p hp hv₂)
        have h1 : (unbenesNode d hd (benesNode d hd ⟨0, by omega⟩ w₁)).2 = w₁ :=
          congrArg Prod.snd (unbenesNode_benesNode ⟨0, by omega⟩ w₁)
        have h2 : (unbenesNode d hd (benesNode d hd ⟨0, by omega⟩ w₂)).2 = w₂ :=
          congrArg Prod.snd (unbenesNode_benesNode ⟨0, by omega⟩ w₂)
        dsimp only at heq
        rw [h1, h2] at heq; rw [heq]
      rw [Finset.card_image_of_injOn hinj, P.card_two p hp]
    have hne : ws.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨x, y, hxy, hws_eq⟩ := Finset.card_eq_two.mp hws_card
    have hmin_lt_max : ws.min' hne < ws.max' hne := by
      have hle := Finset.min'_le ws (ws.max' hne) (Finset.max'_mem ws hne)
      refine lt_of_le_of_ne hle fun heq => ?_
      have hx_le : x ≤ ws.max' hne := Finset.le_max' ws x (hws_eq ▸ Finset.mem_insert_self x {y})
      have hx_ge : ws.min' hne ≤ x := Finset.min'_le ws x (hws_eq ▸ Finset.mem_insert_self x {y})
      have hy_le : y ≤ ws.max' hne :=
        Finset.le_max' ws y (hws_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y))
      have hy_ge : ws.min' hne ≤ y :=
        Finset.min'_le ws y (hws_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y))
      have hx_eq : x = ws.max' hne := le_antisymm hx_le (heq ▸ hx_ge)
      have hy_eq : y = ws.max' hne := le_antisymm hy_le (heq ▸ hy_ge)
      exact hxy (hx_eq.trans hy_eq.symm)
    have hws_pair : ws = {ws.min' hne, ws.max' hne} := by
      refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
      · intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact Finset.min'_mem ws hne
        · exact Finset.max'_mem ws hne
      · rw [hws_card, Finset.card_pair (ne_of_lt hmin_lt_max)]
    refine ⟨hmin_lt_max, ?_⟩
    ext v
    rw [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hv
      obtain ⟨w, _, rfl⟩ := mem_benesTerminals.mp (P.subset_T p hp hv)
      have hw : w ∈ ws := by
        refine Finset.mem_image.mpr ⟨benesNode d hd ⟨0, by omega⟩ w, hv, ?_⟩
        exact congrArg Prod.snd (unbenesNode_benesNode ⟨0, by omega⟩ w)
      rw [hws_pair] at hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl <;> [exact Or.inl rfl; exact Or.inr rfl]
    · intro hv
      have hmem : ∀ w ∈ ws, benesNode d hd ⟨0, by omega⟩ w ∈ p := by
        intro w hw
        obtain ⟨u, hu, huw⟩ := Finset.mem_image.mp hw
        obtain ⟨w', _, rfl⟩ := mem_benesTerminals.mp (P.subset_T p hp hu)
        have h1 : (unbenesNode d hd (benesNode d hd ⟨0, by omega⟩ w')).2 = w' :=
          congrArg Prod.snd (unbenesNode_benesNode ⟨0, by omega⟩ w')
        rw [h1] at huw; subst huw; exact hu
      rcases hv with rfl | rfl
      · exact hmem _ (Finset.min'_mem ws hne)
      · exact hmem _ (Finset.max'_mem ws hne)
  have hpair_mem1 : ∀ (P : TerminalPairing (benesButterflyGraph d hd) T)
      (p : Finset _) (hp : p ∈ P.pairs),
      benesNode d hd ⟨0, by omega⟩ (pairWires P p hp).1 ∈ p := by
    intro P p hp
    have h := (hpair_spec P p hp).2
    exact (Finset.ext_iff.mp h _).mpr (Finset.mem_insert_self _ _)
  have hpair_mem2 : ∀ (P : TerminalPairing (benesButterflyGraph d hd) T)
      (p : Finset _) (hp : p ∈ P.pairs),
      benesNode d hd ⟨0, by omega⟩ (pairWires P p hp).2 ∈ p := by
    intro P p hp
    have h := (hpair_spec P p hp).2
    exact (Finset.ext_iff.mp h _).mpr (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  let pairingCfg (P : TerminalPairing (benesButterflyGraph d hd) T) : BenesCfg d :=
    let S : Finset (Fin (2 ^ d)) := P.pairs.attach.image fun p => (pairWires P p.1 p.2).1
    let f : Fin (2 ^ d) → Fin (2 ^ d) := fun a =>
      if h : ∃ p : {x // x ∈ P.pairs}, (pairWires P p.1 p.2).1 = a then
        (pairWires P (Classical.choose h).1 (Classical.choose h).2).2
      else a
    have hfinj : ∀ a₁ ∈ S, ∀ a₂ ∈ S, f a₁ = f a₂ → a₁ = a₂ := by
      intro a₁ ha₁ a₂ ha₂ heq
      simp only [S, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists] at ha₁ ha₂
      obtain ⟨p₁, hp₁, rfl⟩ := ha₁
      obtain ⟨p₂, hp₂, rfl⟩ := ha₂
      have hex1 : ∃ p : {x // x ∈ P.pairs}, (pairWires P p.1 p.2).1 = (pairWires P p₁ hp₁).1 :=
        ⟨⟨p₁, hp₁⟩, rfl⟩
      have hex2 : ∃ p : {x // x ∈ P.pairs}, (pairWires P p.1 p.2).1 = (pairWires P p₂ hp₂).1 :=
        ⟨⟨p₂, hp₂⟩, rfl⟩
      simp only [f, hex1, hex2, ↓reduceDIte] at heq
      set q₁ := Classical.choose hex1
      set q₂ := Classical.choose hex2
      have hq1_eq : (pairWires P q₁.1 q₁.2).1 = (pairWires P p₁ hp₁).1 := Classical.choose_spec hex1
      have hq2_eq : (pairWires P q₂.1 q₂.2).1 = (pairWires P p₂ hp₂).1 := Classical.choose_spec hex2
      have hq12 : q₁.1 = q₂.1 := by
        by_contra hne
        have hdisj := P.pairwise_disj q₁.1 q₁.2 q₂.1 q₂.2 hne
        have hm1 : benesNode d hd ⟨0, by omega⟩ (pairWires P q₁.1 q₁.2).2 ∈ q₁.1 :=
          hpair_mem2 P q₁.1 q₁.2
        have hm2 : benesNode d hd ⟨0, by omega⟩ (pairWires P q₂.1 q₂.2).2 ∈ q₂.1 :=
          hpair_mem2 P q₂.1 q₂.2
        rw [heq] at hm1
        exact Finset.disjoint_left.mp hdisj hm1 hm2
      have hqsub : q₁ = q₂ := Subtype.ext hq12
      rw [← hq1_eq, ← hq2_eq, hqsub]
    benesRoute d (extendPartialInj S f hfinj)
  have hcfg_routes : ∀ (P : TerminalPairing (benesButterflyGraph d hd) T)
      (p : Finset _) (hp : p ∈ P.pairs),
      benesPerm d (pairingCfg P) (pairWires P p hp).1 = (pairWires P p hp).2 := by
    intro P p hp
    dsimp only [pairingCfg]
    rw [benesPerm_benesRoute]
    have hmemS : (pairWires P p hp).1 ∈
        P.pairs.attach.image fun q => (pairWires P q.1 q.2).1 :=
      Finset.mem_image.mpr ⟨⟨p, hp⟩, Finset.mem_attach _ _, rfl⟩
    rw [extendPartialInj_apply _ _ _ hmemS]
    have hex : ∃ q : {x // x ∈ P.pairs}, (pairWires P q.1 q.2).1 = (pairWires P p hp).1 :=
      ⟨⟨p, hp⟩, rfl⟩
    simp only [hex, ↓reduceDIte]
    set q := Classical.choose hex
    have hq_spec : (pairWires P q.1 q.2).1 = (pairWires P p hp).1 := Classical.choose_spec hex
    have hqp : q.1 = p := by
      by_contra hne
      have hdisj := P.pairwise_disj q.1 q.2 p hp hne
      have hm1 : benesNode d hd ⟨0, by omega⟩ (pairWires P q.1 q.2).1 ∈ q.1 :=
        hpair_mem1 P q.1 q.2
      have hm2 : benesNode d hd ⟨0, by omega⟩ (pairWires P p hp).1 ∈ p :=
        hpair_mem1 P p hp
      rw [hq_spec] at hm1
      exact Finset.disjoint_left.mp hdisj hm1 hm2
    have hsub : q = ⟨p, hp⟩ := Subtype.ext hqp
    rw [hsub]
  refine
    { terminals := T
      terminals_card := benesTerminals_card d hd
      route := fun P p hp => benesWireEdgeSet d hd (pairingCfg P) (pairWires P p hp).1
      route_parity := fun P p hp v => ?_
      route_disjoint := fun P p₁ hp₁ p₂ hp₂ hne => ?_ }
  · rw [benesWireEdgeSet_parity, hcfg_routes P p hp]
    obtain ⟨hlt, hpeq⟩ := hpair_spec P p hp
    have hvne : benesNode d hd ⟨0, by omega⟩ (pairWires P p hp).1 ≠
        benesNode d hd ⟨0, by omega⟩ (pairWires P p hp).2 :=
      fun h => (ne_of_lt hlt) (benesNode_inj h).2
    have hmem_p : v ∈ p ↔
        v = benesNode d hd ⟨0, by omega⟩ (pairWires P p hp).1 ∨
        v = benesNode d hd ⟨0, by omega⟩ (pairWires P p hp).2 := by
      constructor
      · intro hv
        have hv' : v ∈ ({benesNode d hd ⟨0, by omega⟩ (pairWires P p hp).1,
            benesNode d hd ⟨0, by omega⟩ (pairWires P p hp).2} : Finset _) := hpeq ▸ hv
        simpa [Finset.mem_insert, Finset.mem_singleton] using hv'
      · rintro (rfl | rfl)
        · exact hpair_mem1 P p hp
        · exact hpair_mem2 P p hp
    by_cases h1 : v = benesNode d hd ⟨0, by omega⟩ (pairWires P p hp).1
    · subst h1; simp [hvne, hmem_p]
    · by_cases h2 : v = benesNode d hd ⟨0, by omega⟩ (pairWires P p hp).2
      · subst h2; simp [h1, hmem_p]
      · simp [h1, h2, hmem_p]
  · apply benesWireEdgeSet_disjoint
    intro heq
    have hdisj := P.pairwise_disj p₁ hp₁ p₂ hp₂ hne
    have hm1 : benesNode d hd ⟨0, by omega⟩ (pairWires P p₁ hp₁).1 ∈ p₁ :=
      hpair_mem1 P p₁ hp₁
    have hm2 : benesNode d hd ⟨0, by omega⟩ (pairWires P p₂ hp₂).1 ∈ p₂ :=
      hpair_mem1 P p₂ hp₂
    rw [heq] at hm1
    exact Finset.disjoint_left.mp hdisj hm1 hm2

end PNP.GJW16GadgetAndBenesRoutabilityCore
