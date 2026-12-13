/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Ring

/-!
# Deterministic Communication Protocols, Truncation, and the AUY83 Collapse

This module provides a self-contained formalization of binary deterministic communication
protocols, protocol truncation, monochromatic rectangle covers, and the quadratic collapse of
Aho, Ullman, and Yannakakis (*STOC 1983*) relating monochromatic cover size to deterministic
communication complexity:

1. **Deterministic Communication Protocols (`DetCommProtocol`):**
   - Binary protocol trees where Alice or Bob sends one bit at each internal node, together with
     `eval`, `pathCost`, worst-case depth `ccCost`, and `truncate` (emitting `Option α` when a path
     exceeds a depth budget).
   - Multi-bit natural-number transmission helpers (`aliceSendNat`, `bobSendNat`) over `k` bits.
2. **Monochromatic Rectangles and Protocol Extraction (`MonoRect`, `MonoRectCover`):**
   - Leaf rectangle extraction `monoRectsOn` from a truncated `Option Bool` protocol restricted to
     a subrectangle `A × B`, giving at most `2 ^ P.ccCost` monochromatic rectangles covering every
     non-aborting pair in `A × B`.
3. **AUY83 Quadratic Collapse (`auyProtocol`, `aho_ullman_yannakakis_collapse`):**
   - Explicit two-party halving protocol on disjoint `0`- and `1`-monochromatic rectangle lists
     `L₀`, `L₁`, achieving worst-case communication cost `(c₀ + 1) * (c₁ + 2)` when `|L₀| ≤ 2 ^ c₀`
     and `|L₁| ≤ 2 ^ c₁`, and `(c + 1) * (c + 2)` for any `MonoRectCover` of size `≤ 2 ^ c`.

## References

- Alfred V. Aho, Jeffrey D. Ullman, and Mihalis Yannakakis (1983), *On notions of information
  transfer in VLSI circuits*, STOC '83, pp. 133–139.
- Eyal Kushilevitz and Noam Nisan (1997), *Communication Complexity*, Cambridge University Press.
-/

set_option autoImplicit false

namespace PNP.DHP22DetCommAndAUY83Core

/-! ## Section 1: Deterministic Binary Communication Protocols -/

/-- Binary deterministic communication protocol tree computing a function `X → Y → α`.
At each internal node, either Alice sends one bit depending on `x : X` or Bob sends one bit
depending on `y : Y`. -/
inductive DetCommProtocol (X Y α : Type) : Type where
  -- Leaf node returning a constant output value `out : α`.
  | leaf (out : α) : DetCommProtocol X Y α
  -- Alice sends one bit `send x` and continues with `next (send x)`.
  | alice (send : X → Bool) (next : Bool → DetCommProtocol X Y α) : DetCommProtocol X Y α
  -- Bob sends one bit `send y` and continues with `next (send y)`.
  | bob (send : Y → Bool) (next : Bool → DetCommProtocol X Y α) : DetCommProtocol X Y α

/-- Evaluate a deterministic protocol on input pair `(x, y)`. -/
def DetCommProtocol.eval {X Y α : Type} : DetCommProtocol X Y α → X → Y → α
  | .leaf out, _, _ => out
  | .alice send next, x, y => (next (send x)).eval x y
  | .bob send next, x, y => (next (send y)).eval x y

/-- Predicate asserting that `P` computes `f : X → Y → α` on every input pair `(x, y)`. -/
def DetCommProtocol.ComputesFn {X Y α : Type} (P : DetCommProtocol X Y α) (f : X → Y → α) :
    Prop :=
  ∀ x y, P.eval x y = f x y

/-- Number of bits exchanged by `P` on the specific input pair `(x, y)`. -/
def DetCommProtocol.pathCost {X Y α : Type} : DetCommProtocol X Y α → X → Y → Nat
  | .leaf _, _, _ => 0
  | .alice send next, x, y => 1 + (next (send x)).pathCost x y
  | .bob send next, x, y => 1 + (next (send y)).pathCost x y

/-- Worst-case communication depth (tree height) of `P`. -/
def DetCommProtocol.ccCost {X Y α : Type} : DetCommProtocol X Y α → Nat
  | .leaf _ => 0
  | .alice _ next => 1 + max (next false).ccCost (next true).ccCost
  | .bob _ next => 1 + max (next false).ccCost (next true).ccCost

/-- Every input path cost is bounded by the worst-case tree depth `ccCost`. -/
theorem DetCommProtocol.pathCost_le_ccCost {X Y α : Type}
    (P : DetCommProtocol X Y α) (x : X) (y : Y) :
    P.pathCost x y ≤ P.ccCost := by
  induction P with
  | leaf _ => exact Nat.le_refl 0
  | alice send next ih =>
      dsimp only [pathCost, ccCost]
      have h := ih (send x)
      cases hb : send x <;> rw [hb] at h
      · exact Nat.add_le_add_left (le_trans h (le_max_left _ _)) 1
      · exact Nat.add_le_add_left (le_trans h (le_max_right _ _)) 1
  | bob send next ih =>
      dsimp only [pathCost, ccCost]
      have h := ih (send y)
      cases hb : send y <;> rw [hb] at h
      · exact Nat.add_le_add_left (le_trans h (le_max_left _ _)) 1
      · exact Nat.add_le_add_left (le_trans h (le_max_right _ _)) 1

/-- Precompose Alice's input by `g : X' → X` and Bob's input by `h : Y' → Y`. -/
def DetCommProtocol.mapInputs {X X' Y Y' α : Type} (g : X' → X) (h : Y' → Y) :
    DetCommProtocol X Y α → DetCommProtocol X' Y' α
  | .leaf out => .leaf out
  | .alice send next => .alice (fun x' => send (g x')) (fun b => (next b).mapInputs g h)
  | .bob send next => .bob (fun y' => send (h y')) (fun b => (next b).mapInputs g h)

/-- Precomposing inputs preserves protocol evaluation at `(g x', h y')`. -/
@[simp]
theorem DetCommProtocol.mapInputs_eval {X X' Y Y' α : Type} (g : X' → X) (h : Y' → Y)
    (P : DetCommProtocol X Y α) (x' : X') (y' : Y') :
    (P.mapInputs g h).eval x' y' = P.eval (g x') (h y') := by
  induction P with
  | leaf _ => rfl
  | alice send next ih => exact ih (send (g x'))
  | bob send next ih => exact ih (send (h y'))

/-- Precomposing inputs preserves worst-case depth `ccCost`. -/
@[simp]
theorem DetCommProtocol.mapInputs_ccCost {X X' Y Y' α : Type} (g : X' → X) (h : Y' → Y)
    (P : DetCommProtocol X Y α) :
    (P.mapInputs g h).ccCost = P.ccCost := by
  induction P with
  | leaf _ => rfl
  | alice _ next ih =>
      dsimp only [mapInputs, ccCost]
      rw [ih false, ih true]
  | bob _ next ih =>
      dsimp only [mapInputs, ccCost]
      rw [ih false, ih true]

/-- Postcompose protocol outputs with `h : α → β`. -/
def DetCommProtocol.mapOut {X Y α β : Type} (h : α → β) :
    DetCommProtocol X Y α → DetCommProtocol X Y β
  | .leaf out => .leaf (h out)
  | .alice send next => .alice send (fun b => (next b).mapOut h)
  | .bob send next => .bob send (fun b => (next b).mapOut h)

/-- Postcomposing outputs transforms evaluation pointwise. -/
@[simp]
theorem DetCommProtocol.mapOut_eval {X Y α β : Type} (h : α → β)
    (P : DetCommProtocol X Y α) (x : X) (y : Y) :
    (P.mapOut h).eval x y = h (P.eval x y) := by
  induction P with
  | leaf _ => rfl
  | alice send next ih => exact ih (send x)
  | bob send next ih => exact ih (send y)

/-- Postcomposing outputs preserves worst-case depth `ccCost`. -/
@[simp]
theorem DetCommProtocol.mapOut_ccCost {X Y α β : Type} (h : α → β)
    (P : DetCommProtocol X Y α) :
    (P.mapOut h).ccCost = P.ccCost := by
  induction P with
  | leaf _ => rfl
  | alice _ next ih =>
      dsimp only [mapOut, ccCost]
      rw [ih false, ih true]
  | bob _ next ih =>
      dsimp only [mapOut, ccCost]
      rw [ih false, ih true]

/-- Truncate a deterministic protocol at depth `k`, emitting `none` on paths that attempt to
exchange more than `k` bits and `some (P.eval x y)` on paths of length at most `k`. -/
def DetCommProtocol.truncate {X Y α : Type} :
    Nat → DetCommProtocol X Y α → DetCommProtocol X Y (Option α)
  | _, .leaf out => .leaf (some out)
  | 0, .alice _ _ => .leaf none
  | 0, .bob _ _ => .leaf none
  | k + 1, .alice send next => .alice send (fun b => (next b).truncate k)
  | k + 1, .bob send next => .bob send (fun b => (next b).truncate k)

/-- Truncating at budget `k` guarantees worst-case depth at most `k`. -/
theorem DetCommProtocol.truncate_ccCost_le {X Y α : Type} :
    ∀ (k : Nat) (P : DetCommProtocol X Y α), (P.truncate k).ccCost ≤ k
  | k, .leaf _ => by simp [truncate, ccCost]
  | 0, .alice _ _ => Nat.le_refl 0
  | 0, .bob _ _ => Nat.le_refl 0
  | k + 1, .alice _ next => by
      dsimp only [truncate, ccCost]
      have hF := truncate_ccCost_le k (next false)
      have hT := truncate_ccCost_le k (next true)
      omega
  | k + 1, .bob _ next => by
      dsimp only [truncate, ccCost]
      have hF := truncate_ccCost_le k (next false)
      have hT := truncate_ccCost_le k (next true)
      omega

/-- Any path of length at most `k` evaluates to `some (P.eval x y)` under `truncate k`. -/
theorem DetCommProtocol.truncate_eval_eq_some_of_le {X Y α : Type} :
    ∀ (k : Nat) (P : DetCommProtocol X Y α) (x : X) (y : Y),
      P.pathCost x y ≤ k → (P.truncate k).eval x y = some (P.eval x y)
  | _, .leaf _, _, _, _ => by simp [truncate, eval]
  | 0, .alice send next, x, y, h => by
      dsimp only [pathCost] at h
      omega
  | 0, .bob send next, x, y, h => by
      dsimp only [pathCost] at h
      omega
  | k + 1, .alice send next, x, y, h => by
      dsimp only [pathCost] at h
      dsimp only [truncate, eval]
      exact truncate_eval_eq_some_of_le k (next (send x)) x y (by omega)
  | k + 1, .bob send next, x, y, h => by
      dsimp only [pathCost] at h
      dsimp only [truncate, eval]
      exact truncate_eval_eq_some_of_le k (next (send y)) x y (by omega)

/-- Any path of length strictly exceeding `k` aborts (`none`) under `truncate k`. -/
theorem DetCommProtocol.truncate_eval_eq_none_of_gt {X Y α : Type} :
    ∀ (k : Nat) (P : DetCommProtocol X Y α) (x : X) (y : Y),
      k < P.pathCost x y → (P.truncate k).eval x y = none
  | _, .leaf _, _, _, h => by
      dsimp only [pathCost] at h
      omega
  | 0, .alice _ _, _, _, _ => rfl
  | 0, .bob _ _, _, _, _ => rfl
  | k + 1, .alice send next, x, y, h => by
      dsimp only [pathCost] at h
      dsimp only [truncate, eval]
      exact truncate_eval_eq_none_of_gt k (next (send x)) x y (by omega)
  | k + 1, .bob send next, x, y, h => by
      dsimp only [pathCost] at h
      dsimp only [truncate, eval]
      exact truncate_eval_eq_none_of_gt k (next (send y)) x y (by omega)

/-- A truncated execution succeeds (`≠ none`) if and only if `P.pathCost x y ≤ k`. -/
theorem DetCommProtocol.truncate_eval_ne_none_iff {X Y α : Type}
    (k : Nat) (P : DetCommProtocol X Y α) (x : X) (y : Y) :
    (P.truncate k).eval x y ≠ none ↔ P.pathCost x y ≤ k := by
  constructor
  · intro hne
    by_contra hgt
    exact hne (truncate_eval_eq_none_of_gt k P x y (Nat.lt_of_not_ge hgt))
  · intro hle
    rw [truncate_eval_eq_some_of_le k P x y hle]
    intro h
    cases h

/-! ## Section 2: Multi-Bit Natural-Number Transmission Helpers -/

/-- Alice transmits a `k`-bit natural number `msg x` (least-significant bit first) and continues
with `next (msg x % 2 ^ k)`. -/
def DetCommProtocol.aliceSendNat {X Y α : Type} :
    Nat → (X → Nat) → (Nat → DetCommProtocol X Y α) → DetCommProtocol X Y α
  | 0, _, next => next 0
  | k + 1, msg, next =>
      .alice (fun x => decide (msg x % 2 = 1)) fun bit =>
        aliceSendNat k (fun x => msg x / 2)
          (fun q => next (2 * q + if bit then 1 else 0))

/-- If `msg x < 2 ^ k`, `aliceSendNat k msg next` passes `msg x` faithfully to `next`. -/
theorem DetCommProtocol.aliceSendNat_eval {X Y α : Type} :
    ∀ (k : Nat) (msg : X → Nat) (next : Nat → DetCommProtocol X Y α) (x : X) (y : Y),
      msg x < 2 ^ k → (aliceSendNat k msg next).eval x y = (next (msg x)).eval x y
  | 0, msg, next, x, y, hlt => by
      have h0 : msg x = 0 := by
        have : 2 ^ 0 = 1 := rfl
        omega
      rw [h0]
      rfl
  | k + 1, msg, next, x, y, hlt => by
      dsimp only [aliceSendNat, eval]
      have hdiv : msg x / 2 < 2 ^ k := by
        rw [Nat.pow_succ] at hlt
        omega
      rw [aliceSendNat_eval k _ _ x y hdiv]
      congr 1
      apply congrArg next
      have hmod : msg x % 2 = 0 ∨ msg x % 2 = 1 := by omega
      rcases hmod with h0 | h1
      · simp [h0]; omega
      · simp [h1]; omega

/-- Worst-case depth bound for `aliceSendNat k msg next`. -/
theorem DetCommProtocol.aliceSendNat_ccCost_le {X Y α : Type} :
    ∀ (k : Nat) (msg : X → Nat) (next : Nat → DetCommProtocol X Y α) (B : Nat),
      (∀ v, v < 2 ^ k → (next v).ccCost ≤ B) → (aliceSendNat k msg next).ccCost ≤ k + B
  | 0, _, next, B, hB => by
      dsimp only [aliceSendNat]
      simpa using hB 0 (by decide)
  | k + 1, msg, next, B, hB => by
      dsimp only [aliceSendNat, ccCost]
      have hF : (aliceSendNat k (fun x => msg x / 2)
          (fun q => next (2 * q + 0))).ccCost ≤ k + B := by
        refine aliceSendNat_ccCost_le k _ _ B (fun v hv => ?_)
        apply hB
        rw [Nat.pow_succ]
        omega
      have hT : (aliceSendNat k (fun x => msg x / 2)
          (fun q => next (2 * q + 1))).ccCost ≤ k + B := by
        refine aliceSendNat_ccCost_le k _ _ B (fun v hv => ?_)
        apply hB
        rw [Nat.pow_succ]
        omega
      have hmax : max (aliceSendNat k (fun x => msg x / 2)
            (fun q => next (2 * q + if false then 1 else 0))).ccCost
          (aliceSendNat k (fun x => msg x / 2)
            (fun q => next (2 * q + if true then 1 else 0))).ccCost ≤ k + B := by
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact max_le hF hT
      omega

/-- Bob transmits a `k`-bit natural number `msg y` (least-significant bit first) and continues
with `next (msg y % 2 ^ k)`. -/
def DetCommProtocol.bobSendNat {X Y α : Type} :
    Nat → (Y → Nat) → (Nat → DetCommProtocol X Y α) → DetCommProtocol X Y α
  | 0, _, next => next 0
  | k + 1, msg, next =>
      .bob (fun y => decide (msg y % 2 = 1)) fun bit =>
        bobSendNat k (fun y => msg y / 2)
          (fun q => next (2 * q + if bit then 1 else 0))

/-- If `msg y < 2 ^ k`, `bobSendNat k msg next` passes `msg y` faithfully to `next`. -/
theorem DetCommProtocol.bobSendNat_eval {X Y α : Type} :
    ∀ (k : Nat) (msg : Y → Nat) (next : Nat → DetCommProtocol X Y α) (x : X) (y : Y),
      msg y < 2 ^ k → (bobSendNat k msg next).eval x y = (next (msg y)).eval x y
  | 0, msg, next, x, y, hlt => by
      have h0 : msg y = 0 := by
        have : 2 ^ 0 = 1 := rfl
        omega
      rw [h0]
      rfl
  | k + 1, msg, next, x, y, hlt => by
      dsimp only [bobSendNat, eval]
      have hdiv : msg y / 2 < 2 ^ k := by
        rw [Nat.pow_succ] at hlt
        omega
      rw [bobSendNat_eval k _ _ x y hdiv]
      congr 1
      apply congrArg next
      have hmod : msg y % 2 = 0 ∨ msg y % 2 = 1 := by omega
      rcases hmod with h0 | h1
      · simp [h0]; omega
      · simp [h1]; omega

/-- Worst-case depth bound for `bobSendNat k msg next`. -/
theorem DetCommProtocol.bobSendNat_ccCost_le {X Y α : Type} :
    ∀ (k : Nat) (msg : Y → Nat) (next : Nat → DetCommProtocol X Y α) (B : Nat),
      (∀ v, v < 2 ^ k → (next v).ccCost ≤ B) → (bobSendNat k msg next).ccCost ≤ k + B
  | 0, _, next, B, hB => by
      dsimp only [bobSendNat]
      simpa using hB 0 (by decide)
  | k + 1, msg, next, B, hB => by
      dsimp only [bobSendNat, ccCost]
      have hF : (bobSendNat k (fun y => msg y / 2)
          (fun q => next (2 * q + 0))).ccCost ≤ k + B := by
        refine bobSendNat_ccCost_le k _ _ B (fun v hv => ?_)
        apply hB
        rw [Nat.pow_succ]
        omega
      have hT : (bobSendNat k (fun y => msg y / 2)
          (fun q => next (2 * q + 1))).ccCost ≤ k + B := by
        refine bobSendNat_ccCost_le k _ _ B (fun v hv => ?_)
        apply hB
        rw [Nat.pow_succ]
        omega
      have hmax : max (bobSendNat k (fun y => msg y / 2)
            (fun q => next (2 * q + if false then 1 else 0))).ccCost
          (bobSendNat k (fun y => msg y / 2)
            (fun q => next (2 * q + if true then 1 else 0))).ccCost ≤ k + B := by
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact max_le hF hT
      omega

/-! ## Section 3: Monochromatic Rectangles & Leaf Extraction -/

/-- A combinatorial rectangle `rows × cols` on which `f` takes the constant Boolean value `color`.
-/
structure MonoRect (X Y : Type) (f : X → Y → Bool) where
  -- Row set of the rectangle.
  rows : Finset X
  -- Column set of the rectangle.
  cols : Finset Y
  -- Constant value of `f` on `rows × cols`.
  color : Bool
  -- Monochromaticity proof on every pair `(x, y) ∈ rows × cols`.
  isMono : ∀ x ∈ rows, ∀ y ∈ cols, f x y = color

/-- A finite cover of `X × Y` by monochromatic rectangles of `f`. -/
structure MonoRectCover (X Y : Type) [Fintype X] [Fintype Y] (f : X → Y → Bool) where
  -- List of monochromatic rectangles forming the cover.
  rects : List (MonoRect X Y f)
  -- Coverage property: every `(x, y) ∈ X × Y` lies in at least one rectangle of `rects`.
  covers : ∀ (x : X) (y : Y), ∃ R ∈ rects, x ∈ R.rows ∧ y ∈ R.cols

/-- Predicate asserting that an `Option Bool` protocol agrees with `f` on `A × B` wherever it does
not return `none`. -/
def DetCommProtocol.AgreesOnSome {X Y : Type} (P : DetCommProtocol X Y (Option Bool))
    (f : X → Y → Bool) (A : Finset X) (B : Finset Y) : Prop :=
  ∀ x ∈ A, ∀ y ∈ B, ∀ b : Bool, P.eval x y = some b → f x y = b

/-- Extract the list of monochromatic `some b`-leaf rectangles of `P` restricted to `A × B`. -/
def DetCommProtocol.monoRectsOn {X Y : Type} [DecidableEq X] [DecidableEq Y]
    {f : X → Y → Bool} :
    ∀ (P : DetCommProtocol X Y (Option Bool)) (A : Finset X) (B : Finset Y),
      P.AgreesOnSome f A B → List (MonoRect X Y f)
  | .leaf none, _, _, _ => []
  | .leaf (some b), A, B, h =>
      [⟨A, B, b, fun x hx y hy => h x hx y hy b rfl⟩]
  | .alice send next, A, B, h =>
      let A0 := A.filter fun x => !send x
      let A1 := A.filter fun x => send x
      (next false).monoRectsOn A0 B (fun x hx y hy b hev => by
        have hx' := Finset.mem_filter.mp hx
        have hfx : send x = false := by
          cases hs : send x <;> simp_all
        apply h x hx'.1 y hy b
        dsimp only [eval]
        rw [hfx]
        exact hev) ++
      (next true).monoRectsOn A1 B (fun x hx y hy b hev => by
        have hx' := Finset.mem_filter.mp hx
        apply h x hx'.1 y hy b
        dsimp only [eval]
        rw [hx'.2]
        exact hev)
  | .bob send next, A, B, h =>
      let B0 := B.filter fun y => !send y
      let B1 := B.filter fun y => send y
      (next false).monoRectsOn A B0 (fun x hx y hy b hev => by
        have hy' := Finset.mem_filter.mp hy
        have hfy : send y = false := by
          cases hs : send y <;> simp_all
        apply h x hx y hy'.1 b
        dsimp only [eval]
        rw [hfy]
        exact hev) ++
      (next true).monoRectsOn A B1 (fun x hx y hy b hev => by
        have hy' := Finset.mem_filter.mp hy
        apply h x hx y hy'.1 b
        dsimp only [eval]
        rw [hy'.2]
        exact hev)

/-- Every extracted leaf rectangle on `A × B` stays inside `A × B`. -/
theorem DetCommProtocol.monoRectsOn_sub {X Y : Type} [DecidableEq X] [DecidableEq Y]
    {f : X → Y → Bool} :
    ∀ (P : DetCommProtocol X Y (Option Bool)) (A : Finset X) (B : Finset Y)
      (h : P.AgreesOnSome f A B) (R : MonoRect X Y f),
      R ∈ P.monoRectsOn A B h → R.rows ⊆ A ∧ R.cols ⊆ B
  | .leaf none, _, _, _, R, hR => by
      simp [monoRectsOn] at hR
  | .leaf (some _), A, B, _, R, hR => by
      simp only [monoRectsOn, List.mem_singleton] at hR
      subst hR
      exact ⟨Finset.Subset.refl _, Finset.Subset.refl _⟩
  | .alice send next, A, B, h, R, hR => by
      dsimp only [monoRectsOn] at hR
      rcases List.mem_append.mp hR with hF | hT
      · obtain ⟨hr, hc⟩ := monoRectsOn_sub (next false) _ B _ R hF
        exact ⟨Finset.Subset.trans hr (Finset.filter_subset _ _), hc⟩
      · obtain ⟨hr, hc⟩ := monoRectsOn_sub (next true) _ B _ R hT
        exact ⟨Finset.Subset.trans hr (Finset.filter_subset _ _), hc⟩
  | .bob send next, A, B, h, R, hR => by
      dsimp only [monoRectsOn] at hR
      rcases List.mem_append.mp hR with hF | hT
      · obtain ⟨hr, hc⟩ := monoRectsOn_sub (next false) A _ _ R hF
        exact ⟨hr, Finset.Subset.trans hc (Finset.filter_subset _ _)⟩
      · obtain ⟨hr, hc⟩ := monoRectsOn_sub (next true) A _ _ R hT
        exact ⟨hr, Finset.Subset.trans hc (Finset.filter_subset _ _)⟩

/-- The number of extracted leaf rectangles is at most `2 ^ P.ccCost`. -/
theorem DetCommProtocol.monoRectsOn_length_le {X Y : Type} [DecidableEq X] [DecidableEq Y]
    {f : X → Y → Bool} :
    ∀ (P : DetCommProtocol X Y (Option Bool)) (A : Finset X) (B : Finset Y)
      (h : P.AgreesOnSome f A B),
      (P.monoRectsOn A B h).length ≤ 2 ^ P.ccCost
  | .leaf none, _, _, _ => by
      simp [monoRectsOn]
  | .leaf (some _), _, _, _ => by
      simp [monoRectsOn, ccCost]
  | .alice send next, A, B, h => by
      dsimp only [monoRectsOn, ccCost]
      rw [List.length_append]
      refine Nat.le_trans (Nat.add_le_add
        (monoRectsOn_length_le (next false) _ B _)
        (monoRectsOn_length_le (next true) _ B _)) ?_
      have hF2 : 2 ^ (next false).ccCost ≤
          2 ^ max (next false).ccCost (next true).ccCost :=
        Nat.pow_le_pow_right (by decide) (le_max_left _ _)
      have hT2 : 2 ^ (next true).ccCost ≤
          2 ^ max (next false).ccCost (next true).ccCost :=
        Nat.pow_le_pow_right (by decide) (le_max_right _ _)
      rw [Nat.add_comm 1, Nat.pow_succ, Nat.mul_two]
      omega
  | .bob send next, A, B, h => by
      dsimp only [monoRectsOn, ccCost]
      rw [List.length_append]
      refine Nat.le_trans (Nat.add_le_add
        (monoRectsOn_length_le (next false) A _ _)
        (monoRectsOn_length_le (next true) A _ _)) ?_
      have hF2 : 2 ^ (next false).ccCost ≤
          2 ^ max (next false).ccCost (next true).ccCost :=
        Nat.pow_le_pow_right (by decide) (le_max_left _ _)
      have hT2 : 2 ^ (next true).ccCost ≤
          2 ^ max (next false).ccCost (next true).ccCost :=
        Nat.pow_le_pow_right (by decide) (le_max_right _ _)
      rw [Nat.add_comm 1, Nat.pow_succ, Nat.mul_two]
      omega

/-- Every `(x, y) ∈ A × B` where `P` outputs `some b` is covered by a rectangle in
`P.monoRectsOn A B h`. -/
theorem DetCommProtocol.monoRectsOn_covers {X Y : Type} [DecidableEq X] [DecidableEq Y]
    {f : X → Y → Bool} :
    ∀ (P : DetCommProtocol X Y (Option Bool)) (A : Finset X) (B : Finset Y)
      (h : P.AgreesOnSome f A B) (x : X) (y : Y) (b : Bool),
      x ∈ A → y ∈ B → P.eval x y = some b →
      ∃ R ∈ P.monoRectsOn A B h, x ∈ R.rows ∧ y ∈ R.cols
  | .leaf none, _, _, _, _, _, b, _, _, hev => by
      simp [eval] at hev
  | .leaf (some out), A, B, _, x, y, b, hx, hy, _ =>
      ⟨_, List.mem_singleton_self _, hx, hy⟩
  | .alice send next, A, B, h, x, y, b, hx, hy, hev => by
      dsimp only [monoRectsOn]
      dsimp only [eval] at hev
      cases hs : send x with
      | false =>
          rw [hs] at hev
          have hx' : x ∈ A.filter fun x' => !send x' :=
            Finset.mem_filter.mpr ⟨hx, by simp [hs]⟩
          obtain ⟨R, hR, hxR, hyR⟩ :=
            monoRectsOn_covers (next false) _ B _ x y b hx' hy hev
          exact ⟨R, List.mem_append_left _ hR, hxR, hyR⟩
      | true =>
          rw [hs] at hev
          have hx' : x ∈ A.filter fun x' => send x' :=
            Finset.mem_filter.mpr ⟨hx, hs⟩
          obtain ⟨R, hR, hxR, hyR⟩ :=
            monoRectsOn_covers (next true) _ B _ x y b hx' hy hev
          exact ⟨R, List.mem_append_right _ hR, hxR, hyR⟩
  | .bob send next, A, B, h, x, y, b, hx, hy, hev => by
      dsimp only [monoRectsOn]
      dsimp only [eval] at hev
      cases hs : send y with
      | false =>
          rw [hs] at hev
          have hy' : y ∈ B.filter fun y' => !send y' :=
            Finset.mem_filter.mpr ⟨hy, by simp [hs]⟩
          obtain ⟨R, hR, hxR, hyR⟩ :=
            monoRectsOn_covers (next false) A _ _ x y b hx hy' hev
          exact ⟨R, List.mem_append_left _ hR, hxR, hyR⟩
      | true =>
          rw [hs] at hev
          have hy' : y ∈ B.filter fun y' => send y' :=
            Finset.mem_filter.mpr ⟨hy, hs⟩
          obtain ⟨R, hR, hxR, hyR⟩ :=
            monoRectsOn_covers (next true) A _ _ x y b hx hy' hev
          exact ⟨R, List.mem_append_right _ hR, hxR, hyR⟩

/-! ## Section 4: AUY83 Collapse of Monochromatic Covers -/

/-- Find the first index in `L₁` satisfying predicate `p`. -/
private def findFirstIdxAux {α : Type} (p : α → Bool) :
    List α → Nat → Option Nat
  | [], _ => none
  | a :: as, i => if p a then some i else findFirstIdxAux p as (i + 1)

private theorem findFirstIdxAux_spec {α : Type} (p : α → Bool) :
    ∀ (L : List α) (base i : Nat),
      findFirstIdxAux p L base = some i →
      ∃ j : Nat, i = base + j ∧ ∃ hj : j < L.length, p L[j] = true ∧
        ∀ k (hk : k < j), p (L[k]'(Nat.lt_trans hk hj)) = false
  | [], _, _, h => by simp [findFirstIdxAux] at h
  | a :: as, base, i, h => by
      dsimp only [findFirstIdxAux] at h
      split at h
      · rename_i hp
        injection h with hi
        refine ⟨0, hi.symm, Nat.zero_lt_succ _, hp, fun k hk => by omega⟩
      · rename_i hp
        obtain ⟨j, hij, hjlt, hpt, hpf⟩ := findFirstIdxAux_spec p as (base + 1) i h
        refine ⟨j + 1, by omega, Nat.succ_lt_succ hjlt, hpt, fun k hk => ?_⟩
        cases k with
        | zero =>
            cases hp0 : p a with
            | false => simpa using hp0
            | true => exact False.elim (hp hp0)
        | succ k' => exact hpf k' (by omega)

private theorem findFirstIdxAux_none {α : Type} (p : α → Bool) :
    ∀ (L : List α) (base : Nat),
      findFirstIdxAux p L base = none →
      ∀ j (hj : j < L.length), p L[j] = false
  | [], _, _, j, hj => by simp at hj
  | a :: as, base, h, j, hj => by
      dsimp only [findFirstIdxAux] at h
      split at h
      · simp at h
      · rename_i hp
        cases j with
        | zero =>
            cases hp0 : p a with
            | false => simpa using hp0
            | true => exact False.elim (hp hp0)
        | succ j' => exact findFirstIdxAux_none p as (base + 1) h j' (by simpa using hj)

private def aliceShrink {X Y : Type} [DecidableEq X] {f : X → Y → Bool}
    (L₀ : List (MonoRect X Y f)) (R₁ : MonoRect X Y f) : List (MonoRect X Y f) :=
  L₀.filter fun R₀ => !decide (Disjoint R₀.rows R₁.rows)

private def bobShrink {X Y : Type} [DecidableEq Y] {f : X → Y → Bool}
    (L₀ : List (MonoRect X Y f)) (R₁ : MonoRect X Y f) : List (MonoRect X Y f) :=
  L₀.filter fun R₀ => !decide (Disjoint R₀.cols R₁.cols)

private def findAliceHalving {X Y : Type} [DecidableEq X] {f : X → Y → Bool}
    (L₀ L₁ : List (MonoRect X Y f)) (x : X) : Option Nat :=
  findFirstIdxAux (fun R₁ =>
    decide (x ∈ R₁.rows) && decide (2 * (aliceShrink L₀ R₁).length ≤ L₀.length)) L₁ 0

private def findBobHalving {X Y : Type} [DecidableEq Y] {f : X → Y → Bool}
    (L₀ L₁ : List (MonoRect X Y f)) (y : Y) : Option Nat :=
  findFirstIdxAux (fun R₁ =>
    decide (y ∈ R₁.cols) && decide (2 * (bobShrink L₀ R₁).length < L₀.length)) L₁ 0

private theorem findAliceHalving_lt {X Y : Type} [DecidableEq X] {f : X → Y → Bool}
    (L₀ L₁ : List (MonoRect X Y f)) (x : X) {i : Nat}
    (hi : findAliceHalving L₀ L₁ x = some i) :
    ∃ hlt : i < L₁.length, x ∈ L₁[i].rows ∧
      2 * (aliceShrink L₀ L₁[i]).length ≤ L₀.length := by
  obtain ⟨j, rfl, hj, hp, _⟩ := findFirstIdxAux_spec _ L₁ 0 i hi
  simp only [Nat.zero_add, Bool.and_eq_true, decide_eq_true_eq] at hp ⊢
  exact ⟨hj, hp.1, hp.2⟩

private theorem findBobHalving_lt {X Y : Type} [DecidableEq Y] {f : X → Y → Bool}
    (L₀ L₁ : List (MonoRect X Y f)) (y : Y) {i : Nat}
    (hi : findBobHalving L₀ L₁ y = some i) :
    ∃ hlt : i < L₁.length, y ∈ L₁[i].cols ∧
      2 * (bobShrink L₀ L₁[i]).length < L₀.length := by
  obtain ⟨j, rfl, hj, hp, _⟩ := findFirstIdxAux_spec _ L₁ 0 i hi
  simp only [Nat.zero_add, Bool.and_eq_true, decide_eq_true_eq] at hp ⊢
  exact ⟨hj, hp.1, hp.2⟩

private theorem aliceShrink_lt_of_ge_two {X Y : Type} [DecidableEq X] {f : X → Y → Bool}
    {L₀ : List (MonoRect X Y f)} {R₁ : MonoRect X Y f}
    (_hge : 2 ≤ L₀.length) (h : 2 * (aliceShrink L₀ R₁).length ≤ L₀.length) :
    (aliceShrink L₀ R₁).length < L₀.length := by
  omega

private theorem bobShrink_lt_of_ge_two {X Y : Type} [DecidableEq Y] {f : X → Y → Bool}
    {L₀ : List (MonoRect X Y f)} {R₁ : MonoRect X Y f}
    (_hge : 2 ≤ L₀.length) (h : 2 * (bobShrink L₀ R₁).length < L₀.length) :
    (bobShrink L₀ R₁).length < L₀.length := by
  omega

private theorem mem_eraseIdx_of_ne {α : Type} :
    ∀ (L : List α) (i j : Nat) (_hi : i < L.length) (hj : j < L.length),
      j ≠ i → L[j] ∈ L.eraseIdx i
  | [], i, _, hi, _, _ => by simp at hi
  | a :: as, 0, 0, _, _, hne => False.elim (hne rfl)
  | a :: as, 0, j + 1, _, hj, _ => by
      simp only [List.eraseIdx_zero, List.tail_cons, List.getElem_cons_succ]
      exact List.getElem_mem (by simpa using hj)
  | a :: as, i + 1, 0, _, _, _ => by
      simp [List.eraseIdx_cons_succ]
  | a :: as, i + 1, j + 1, hi, hj, hne => by
      simp only [List.eraseIdx_cons_succ, List.getElem_cons_succ, List.mem_cons]
      right
      exact mem_eraseIdx_of_ne as i j (by simpa using hi) (by simpa using hj) (by omega)

private theorem length_eraseIdx_lt {α : Type} (L : List α) (i : Nat) (hi : i < L.length) :
    (L.eraseIdx i).length = L.length - 1 :=
  List.length_eraseIdx_of_lt hi

private theorem disjoint_cols_of_not_disjoint_rows {X Y : Type} {f : X → Y → Bool}
    {R₀ R₁ : MonoRect X Y f} (hc₀ : R₀.color = false) (hc₁ : R₁.color = true)
    (hrow : ¬ Disjoint R₀.rows R₁.rows) :
    Disjoint R₀.cols R₁.cols := by
  rw [Finset.disjoint_left]
  intro y hy0 hy1
  rw [Finset.not_disjoint_iff] at hrow
  obtain ⟨x, hx0, hx1⟩ := hrow
  have h0 : f x y = false := hc₀ ▸ R₀.isMono x hx0 y hy0
  have h1 : f x y = true := hc₁ ▸ R₁.isMono x hx1 y hy1
  rw [h0] at h1
  exact Bool.false_ne_true h1

private theorem bobShrink_lt_of_alice_none {X Y : Type} [DecidableEq X] [DecidableEq Y]
    {f : X → Y → Bool} {L₀ L₁ : List (MonoRect X Y f)}
    (h₀ : ∀ R ∈ L₀, R.color = false) (h₁ : ∀ R ∈ L₁, R.color = true)
    {x : X} (halice : findAliceHalving L₀ L₁ x = none)
    {j : Nat} (hj : j < L₁.length) (hxj : x ∈ L₁[j].rows) :
    2 * (bobShrink L₀ L₁[j]).length < L₀.length := by
  have hspec := findFirstIdxAux_none _ L₁ 0 halice j hj
  simp only [Bool.and_eq_false_imp, decide_eq_true_eq, decide_eq_false_iff_not] at hspec
  have hgt : L₀.length < 2 * (aliceShrink L₀ L₁[j]).length := by
    have := hspec hxj
    omega
  have hle_sum : (aliceShrink L₀ L₁[j]).length + (bobShrink L₀ L₁[j]).length ≤ L₀.length := by
    have hdisj : ∀ R₀ ∈ L₀,
        (!decide (Disjoint R₀.rows L₁[j].rows) &&
         !decide (Disjoint R₀.cols L₁[j].cols)) = false := by
      intro R₀ hR₀
      cases hdr : decide (Disjoint R₀.rows L₁[j].rows) with
      | true => simp
      | false =>
          have hnd : ¬ Disjoint R₀.rows L₁[j].rows := by simpa using hdr
          have hdc := disjoint_cols_of_not_disjoint_rows (h₀ R₀ hR₀)
            (h₁ L₁[j] (List.getElem_mem hj)) hnd
          simp [hdc]
    have hfilter_sum : ∀ (M : List (MonoRect X Y f)) (p q : MonoRect X Y f → Bool),
        (∀ R ∈ M, (p R && q R) = false) →
        (M.filter p).length + (M.filter q).length ≤ M.length := by
      intro M p q hpq
      induction M with
      | nil => simp
      | cons a as ih =>
          have hpqa := hpq a List.mem_cons_self
          have ih' := ih fun R hR => hpq R (List.mem_cons_of_mem a hR)
          dsimp only [List.filter_cons, List.length_cons]
          cases hpa : p a <;> cases hqa : q a <;> simp_all <;> omega
    exact hfilter_sum L₀ _ _ hdisj
  omega

/-- Explicit AUY83 recursive halving protocol on disjoint `0`-monochromatic (`L₀`) and
`1`-monochromatic (`L₁`) rectangle lists. -/
def auyLoop {X Y : Type} [DecidableEq X] [DecidableEq Y] {f : X → Y → Bool}
    (L₀ L₁ : List (MonoRect X Y f)) : DetCommProtocol X Y Bool :=
  if h0 : L₀.length = 0 then .leaf true
  else if h1 : L₁.length = 0 then .leaf false
  else if h01 : L₀.length = 1 then
    let R₀ := L₀[0]'(by omega)
    .alice (fun x => decide (x ∈ R₀.rows)) fun bx =>
      if bx then .bob (fun y => decide (y ∈ R₀.cols)) fun by_ => .leaf (!by_)
      else .leaf true
  else if h11 : L₁.length = 1 then
    let R₁ := L₁[0]'(by omega)
    .alice (fun x => decide (x ∈ R₁.rows)) fun bx =>
      if bx then .bob (fun y => decide (y ∈ R₁.cols)) fun by_ => .leaf by_
      else .leaf false
  else
    let b₁ := Nat.clog 2 L₁.length
    let b₁' := Nat.clog 2 (L₁.length + 1)
    .alice (fun x => (findAliceHalving L₀ L₁ x).isSome) fun hasA =>
      if hasA then
        DetCommProtocol.aliceSendNat b₁
          (fun x => match findAliceHalving L₀ L₁ x with
            | some i => i
            | none => 0)
          fun idx =>
            if hidx : idx < L₁.length then
              let R₁ := L₁[idx]
              let L₀' := aliceShrink L₀ R₁
              if hsub : 2 * L₀'.length ≤ L₀.length then
                .bob (fun y => decide (y ∈ R₁.cols)) fun inCols =>
                  if inCols then .leaf true
                  else
                    have _hdec : L₀'.length < L₀.length :=
                      aliceShrink_lt_of_ge_two (by omega) hsub
                    auyLoop L₀' (L₁.eraseIdx idx)
              else .leaf true
            else .leaf true
      else
        DetCommProtocol.bobSendNat b₁'
          (fun y => match findBobHalving L₀ L₁ y with
            | some i => i
            | none => L₁.length)
          fun idx =>
            if hidx : idx < L₁.length then
              let R₁ := L₁[idx]
              let L₀'' := bobShrink L₀ R₁
              if hsub : 2 * L₀''.length < L₀.length then
                .alice (fun x => decide (x ∈ R₁.rows)) fun inRows =>
                  if inRows then .leaf true
                  else
                    have _hdec : L₀''.length < L₀.length :=
                      bobShrink_lt_of_ge_two (by omega) hsub
                    auyLoop L₀'' (L₁.eraseIdx idx)
              else .leaf false
            else .leaf false
termination_by L₀.length

/-- Pointwise correctness of `auyLoop` on any input `(x, y)` covered by `L₀ ++ L₁`. -/
theorem auyLoop_eval {X Y : Type} [DecidableEq X] [DecidableEq Y] {f : X → Y → Bool} :
    ∀ (L₀ L₁ : List (MonoRect X Y f)),
      (∀ R ∈ L₀, R.color = false) →
      (∀ R ∈ L₁, R.color = true) →
      ∀ (x : X) (y : Y),
      (∃ R ∈ L₀ ++ L₁, x ∈ R.rows ∧ y ∈ R.cols) →
      (auyLoop L₀ L₁).eval x y = f x y := by
  intro L₀
  induction hlen : L₀.length using Nat.strong_induction_on generalizing L₀ with
  | h n ih =>
    intro L₁ h₀ h₁ x y hcov
    rw [auyLoop]
    split_ifs with h0 h1 h01 h11
    · obtain ⟨R, hR, hxR, hyR⟩ := hcov
      have hL0 : L₀ = [] := List.eq_nil_of_length_eq_zero h0
      rw [hL0, List.nil_append] at hR
      rw [R.isMono x hxR y hyR, h₁ R hR]
      rfl
    · obtain ⟨R, hR, hxR, hyR⟩ := hcov
      have hL1 : L₁ = [] := List.eq_nil_of_length_eq_zero h1
      rw [hL1, List.append_nil] at hR
      rw [R.isMono x hxR y hyR, h₀ R hR]
      rfl
    · have hL0_eq : L₀ = [L₀[0]'(by omega)] := by
        cases L₀ with
        | nil => simp at h01
        | cons r rs =>
            have hrs : rs = [] := List.eq_nil_of_length_eq_zero (by simpa using h01)
            subst hrs; rfl
      dsimp only [DetCommProtocol.eval]
      by_cases hx : x ∈ L₀[0].rows
      · have hdx : decide (x ∈ L₀[0].rows) = true := decide_eq_true hx
        rw [hdx]
        simp only [↓reduceIte, DetCommProtocol.eval]
        by_cases hy : y ∈ L₀[0].cols
        · have hdy : decide (y ∈ L₀[0].cols) = true := decide_eq_true hy
          rw [hdy]
          have hmem : L₀[0] ∈ L₀ := List.getElem_mem (by omega)
          rw [L₀[0].isMono x hx y hy, h₀ L₀[0] hmem]
          rfl
        · have hdy : decide (y ∈ L₀[0].cols) = false := decide_eq_false hy
          rw [hdy]
          simp only [Bool.not_false]
          obtain ⟨R, hR, hxR, hyR⟩ := hcov
          rcases List.mem_append.mp hR with hR0 | hR1
          · rw [hL0_eq, List.mem_singleton] at hR0
            subst hR0
            exact False.elim (hy hyR)
          · rw [R.isMono x hxR y hyR, h₁ R hR1]
      · have hdx : decide (x ∈ L₀[0].rows) = false := decide_eq_false hx
        rw [hdx]
        simp only [Bool.false_eq_true, ↓reduceIte, DetCommProtocol.eval]
        obtain ⟨R, hR, hxR, hyR⟩ := hcov
        rcases List.mem_append.mp hR with hR0 | hR1
        · rw [hL0_eq, List.mem_singleton] at hR0
          subst hR0
          exact False.elim (hx hxR)
        · rw [R.isMono x hxR y hyR, h₁ R hR1]
    · have hL1_eq : L₁ = [L₁[0]'(by omega)] := by
        cases L₁ with
        | nil => simp at h11
        | cons r rs =>
            have hrs : rs = [] := List.eq_nil_of_length_eq_zero (by simpa using h11)
            subst hrs; rfl
      dsimp only [DetCommProtocol.eval]
      by_cases hx : x ∈ L₁[0].rows
      · have hdx : decide (x ∈ L₁[0].rows) = true := decide_eq_true hx
        rw [hdx]
        simp only [↓reduceIte, DetCommProtocol.eval]
        by_cases hy : y ∈ L₁[0].cols
        · have hdy : decide (y ∈ L₁[0].cols) = true := decide_eq_true hy
          rw [hdy]
          have hmem : L₁[0] ∈ L₁ := List.getElem_mem (by omega)
          rw [L₁[0].isMono x hx y hy, h₁ L₁[0] hmem]
        · have hdy : decide (y ∈ L₁[0].cols) = false := decide_eq_false hy
          rw [hdy]
          obtain ⟨R, hR, hxR, hyR⟩ := hcov
          rcases List.mem_append.mp hR with hR0 | hR1
          · rw [R.isMono x hxR y hyR, h₀ R hR0]
          · rw [hL1_eq, List.mem_singleton] at hR1
            subst hR1
            exact False.elim (hy hyR)
      · have hdx : decide (x ∈ L₁[0].rows) = false := decide_eq_false hx
        rw [hdx]
        simp only [Bool.false_eq_true, ↓reduceIte, DetCommProtocol.eval]
        obtain ⟨R, hR, hxR, hyR⟩ := hcov
        rcases List.mem_append.mp hR with hR0 | hR1
        · rw [R.isMono x hxR y hyR, h₀ R hR0]
        · rw [hL1_eq, List.mem_singleton] at hR1
          subst hR1
          exact False.elim (hx hxR)
    · dsimp only [DetCommProtocol.eval]
      cases hfa : findAliceHalving L₀ L₁ x with
      | some idx =>
          simp only [Option.isSome_some, ↓reduceIte]
          have hpow : idx < 2 ^ Nat.clog 2 L₁.length := by
            obtain ⟨hidx, _⟩ := findAliceHalving_lt L₀ L₁ x hfa
            exact Nat.lt_of_lt_of_le hidx (Nat.le_pow_clog (by decide) _)
          rw [DetCommProtocol.aliceSendNat_eval _ _ _ x y (by simpa [hfa] using hpow)]
          simp only [hfa]
          obtain ⟨hidx, hxidx, hshr⟩ := findAliceHalving_lt L₀ L₁ x hfa
          simp only [hidx, ↓reduceDIte, hshr, DetCommProtocol.eval]
          by_cases hy : y ∈ L₁[idx].cols
          · simp only [hy, decide_true, ↓reduceIte, DetCommProtocol.eval]
            rw [L₁[idx].isMono x hxidx y hy, h₁ L₁[idx] (List.getElem_mem hidx)]
          · simp only [hy, decide_false, Bool.false_eq_true, ↓reduceIte]
            have hdec : (aliceShrink L₀ L₁[idx]).length < n := by
              rw [← hlen]
              exact aliceShrink_lt_of_ge_two (by omega) hshr
            refine ih _ hdec _ rfl (L₁.eraseIdx idx) ?_ ?_ x y ?_
            · intro R hR
              exact h₀ R (List.mem_of_mem_filter hR)
            · intro R hR
              exact h₁ R (List.mem_of_mem_eraseIdx hR)
            · obtain ⟨R, hR, hxR, hyR⟩ := hcov
              rcases List.mem_append.mp hR with hR0 | hR1
              · refine ⟨R, List.mem_append_left _ (List.mem_filter.mpr ⟨hR0, ?_⟩), hxR, hyR⟩
                simp only [Bool.not_eq_true', decide_eq_false_iff_not]
                rw [Finset.not_disjoint_iff]
                exact ⟨x, hxR, hxidx⟩
              · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hR1
                have hjne : j ≠ idx := by
                  intro heq
                  subst heq
                  exact hy hyR
                exact ⟨L₁[j], List.mem_append_right _
                  (mem_eraseIdx_of_ne L₁ idx j hidx hj hjne), hxR, hyR⟩
      | none =>
          simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
          have hpow : (match findBobHalving L₀ L₁ y with
              | some i => i | none => L₁.length) < 2 ^ Nat.clog 2 (L₁.length + 1) := by
            have hle_pow := Nat.le_pow_clog (by decide : 1 < 2) (L₁.length + 1)
            cases hfb : findBobHalving L₀ L₁ y with
            | none => simp only; omega
            | some idx =>
                obtain ⟨hidx, _⟩ := findBobHalving_lt L₀ L₁ y hfb
                simp only
                omega
          rw [DetCommProtocol.bobSendNat_eval _ _ _ x y hpow]
          cases hfb : findBobHalving L₀ L₁ y with
          | none =>
              simp only [Nat.lt_irrefl, ↓reduceDIte, DetCommProtocol.eval]
              obtain ⟨R, hR, hxR, hyR⟩ := hcov
              rcases List.mem_append.mp hR with hR0 | hR1
              · rw [R.isMono x hxR y hyR, h₀ R hR0]
              · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hR1
                have hbob_lt := bobShrink_lt_of_alice_none h₀ h₁ hfa hj hxR
                have hspec := findFirstIdxAux_none _ L₁ 0 hfb j hj
                simp only [Bool.and_eq_false_imp, decide_eq_true_eq,
                  decide_eq_false_iff_not] at hspec
                exact False.elim (hspec hyR hbob_lt)
          | some idx =>
              obtain ⟨hidx, hyidx, hshr⟩ := findBobHalving_lt L₀ L₁ y hfb
              simp only [hidx, ↓reduceDIte, hshr, DetCommProtocol.eval]
              by_cases hx : x ∈ L₁[idx].rows
              · simp only [hx, decide_true, ↓reduceIte, DetCommProtocol.eval]
                rw [L₁[idx].isMono x hx y hyidx, h₁ L₁[idx] (List.getElem_mem hidx)]
              · simp only [hx, decide_false, Bool.false_eq_true, ↓reduceIte]
                have hdec : (bobShrink L₀ L₁[idx]).length < n := by
                  rw [← hlen]
                  exact bobShrink_lt_of_ge_two (by omega) hshr
                refine ih _ hdec _ rfl (L₁.eraseIdx idx) ?_ ?_ x y ?_
                · intro R hR
                  exact h₀ R (List.mem_of_mem_filter hR)
                · intro R hR
                  exact h₁ R (List.mem_of_mem_eraseIdx hR)
                · obtain ⟨R, hR, hxR, hyR⟩ := hcov
                  rcases List.mem_append.mp hR with hR0 | hR1
                  · refine ⟨R, List.mem_append_left _ (List.mem_filter.mpr ⟨hR0, ?_⟩), hxR, hyR⟩
                    simp only [Bool.not_eq_true', decide_eq_false_iff_not]
                    rw [Finset.not_disjoint_iff]
                    exact ⟨y, hyR, hyidx⟩
                  · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hR1
                    have hjne : j ≠ idx := by
                      intro heq
                      subst heq
                      exact hx hxR
                    exact ⟨L₁[j], List.mem_append_right _
                      (mem_eraseIdx_of_ne L₁ idx j hidx hj hjne), hxR, hyR⟩

private theorem auyLoop_ccCost_lt {X Y : Type} [DecidableEq X] [DecidableEq Y] {f : X → Y → Bool} :
    ∀ (c₀ c₁ : Nat) (L₀ L₁ : List (MonoRect X Y f)),
      L₀.length ≤ 2 ^ c₀ → L₁.length < 2 ^ c₁ →
      (auyLoop L₀ L₁).ccCost ≤ c₀ * (c₁ + 2) + 2 := by
  intro c₀
  induction c₀ with
  | zero =>
      intro c₁ L₀ L₁ h0 _
      rw [auyLoop]
      split_ifs
      · simp [DetCommProtocol.ccCost]
      · simp [DetCommProtocol.ccCost]
      · simp [DetCommProtocol.ccCost]
      · simp [DetCommProtocol.ccCost]
      · have : 2 ^ 0 = 1 := rfl
        omega
  | succ c₀ ih =>
      intro c₁ L₀ L₁ h0 h1
      rw [auyLoop]
      split_ifs with hz0 hz1 h01 h11
      · simp [DetCommProtocol.ccCost]
      · simp [DetCommProtocol.ccCost]
      · simp [DetCommProtocol.ccCost]
      · simp [DetCommProtocol.ccCost]
      · dsimp only [DetCommProtocol.ccCost]
        have hc1 : 1 ≤ c₁ := by
          cases c₁ with
          | zero => have : 2 ^ 0 = 1 := rfl; omega
          | succ _ => omega
        have hb1 : Nat.clog 2 L₁.length ≤ c₁ := Nat.clog_le_of_le_pow (Nat.le_of_lt h1)
        have hb1' : Nat.clog 2 (L₁.length + 1) ≤ c₁ := Nat.clog_le_of_le_pow h1
        have hrec_max : (max
          (DetCommProtocol.aliceSendNat (Nat.clog 2 L₁.length)
            (fun x => match findAliceHalving L₀ L₁ x with | some i => i | none => 0)
            (fun idx =>
              if hidx : idx < L₁.length then
                if hsub : 2 * (aliceShrink L₀ L₁[idx]).length ≤ L₀.length then
                  DetCommProtocol.bob (fun y => decide (y ∈ L₁[idx].cols)) fun inCols =>
                    if inCols then DetCommProtocol.leaf true
                    else auyLoop (aliceShrink L₀ L₁[idx]) (L₁.eraseIdx idx)
                else DetCommProtocol.leaf true
              else DetCommProtocol.leaf true)).ccCost
          (DetCommProtocol.bobSendNat (Nat.clog 2 (L₁.length + 1))
            (fun y => match findBobHalving L₀ L₁ y with | some i => i | none => L₁.length)
            (fun idx =>
              if hidx : idx < L₁.length then
                if hsub : 2 * (bobShrink L₀ L₁[idx]).length < L₀.length then
                  DetCommProtocol.alice (fun x => decide (x ∈ L₁[idx].rows)) fun inRows =>
                    if inRows then DetCommProtocol.leaf true
                    else auyLoop (bobShrink L₀ L₁[idx]) (L₁.eraseIdx idx)
                else DetCommProtocol.leaf false
              else DetCommProtocol.leaf false)).ccCost) ≤ c₁ + 1 + (c₀ * (c₁ + 2) + 2) := by
          apply max_le
          · refine Nat.le_trans (DetCommProtocol.aliceSendNat_ccCost_le _ _ _
              (1 + (c₀ * (c₁ + 2) + 2)) ?_) (by omega)
            intro v _
            split_ifs with hv hsub
            · dsimp only [DetCommProtocol.ccCost]
              have h0' : (aliceShrink L₀ L₁[v]).length ≤ 2 ^ c₀ := by
                rw [Nat.pow_succ] at h0
                omega
              have h1' : (L₁.eraseIdx v).length < 2 ^ c₁ := by
                rw [length_eraseIdx_lt L₁ v hv]
                omega
              have hih := ih c₁ (aliceShrink L₀ L₁[v]) (L₁.eraseIdx v) h0' h1'
              have hmax0 : max (DetCommProtocol.leaf true : DetCommProtocol X Y Bool).ccCost
                  (auyLoop (aliceShrink L₀ L₁[v]) (L₁.eraseIdx v)).ccCost ≤
                  c₀ * (c₁ + 2) + 2 := by
                apply max_le
                · simp [DetCommProtocol.ccCost]
                · exact hih
              simp only [Bool.false_eq_true, ↓reduceIte]
              omega
            · simp [DetCommProtocol.ccCost]
            · simp [DetCommProtocol.ccCost]
          · refine Nat.le_trans (DetCommProtocol.bobSendNat_ccCost_le _ _ _
              (1 + (c₀ * (c₁ + 2) + 2)) ?_) (by omega)
            intro v _
            split_ifs with hv hsub
            · dsimp only [DetCommProtocol.ccCost]
              have h0' : (bobShrink L₀ L₁[v]).length ≤ 2 ^ c₀ := by
                rw [Nat.pow_succ] at h0
                omega
              have h1' : (L₁.eraseIdx v).length < 2 ^ c₁ := by
                rw [length_eraseIdx_lt L₁ v hv]
                omega
              have hih := ih c₁ (bobShrink L₀ L₁[v]) (L₁.eraseIdx v) h0' h1'
              have hmax0 : max (DetCommProtocol.leaf true : DetCommProtocol X Y Bool).ccCost
                  (auyLoop (bobShrink L₀ L₁[v]) (L₁.eraseIdx v)).ccCost ≤
                  c₀ * (c₁ + 2) + 2 := by
                apply max_le
                · simp [DetCommProtocol.ccCost]
                · exact hih
              simp only [Bool.false_eq_true, ↓reduceIte]
              omega
            · simp [DetCommProtocol.ccCost]
            · simp [DetCommProtocol.ccCost]
        have harith : 1 + (c₁ + 1 + (c₀ * (c₁ + 2) + 2)) = (c₀ + 1) * (c₁ + 2) + 2 := by ring
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [max_comm]
        omega

/-- Worst-case communication cost bound `(c₀ + 1) * (c₁ + 2)` for `auyLoop L₀ L₁` whenever
`L₀.length ≤ 2 ^ c₀` and `L₁.length ≤ 2 ^ c₁`. -/
theorem auyLoop_ccCost_le {X Y : Type} [DecidableEq X] [DecidableEq Y] {f : X → Y → Bool}
    {c₀ c₁ : Nat} (L₀ L₁ : List (MonoRect X Y f))
    (h0 : L₀.length ≤ 2 ^ c₀) (h1 : L₁.length ≤ 2 ^ c₁) :
    (auyLoop L₀ L₁).ccCost ≤ (c₀ + 1) * (c₁ + 2) := by
  rw [auyLoop]
  split_ifs with hz0 hz1 h01 h11
  · simp [DetCommProtocol.ccCost]
  · simp [DetCommProtocol.ccCost]
  · simp [DetCommProtocol.ccCost]
    have hmul : 2 ≤ 1 * (c₁ + 2) := by omega
    exact Nat.le_trans hmul (Nat.mul_le_mul_right _ (Nat.le_add_left 1 c₀))
  · simp [DetCommProtocol.ccCost]
    have hmul : 2 ≤ 1 * (c₁ + 2) := by omega
    exact Nat.le_trans hmul (Nat.mul_le_mul_right _ (Nat.le_add_left 1 c₀))
  · dsimp only [DetCommProtocol.ccCost]
    have hc0 : 1 ≤ c₀ := by
      cases c₀ with
      | zero => have : 2 ^ 0 = 1 := rfl; omega
      | succ _ => omega
    have hc1 : 1 ≤ c₁ := by
      cases c₁ with
      | zero => have : 2 ^ 0 = 1 := rfl; omega
      | succ _ => omega
    have hb1 : Nat.clog 2 L₁.length ≤ c₁ := Nat.clog_le_of_le_pow h1
    have hb1' : Nat.clog 2 (L₁.length + 1) ≤ c₁ + 1 := by
      refine Nat.clog_le_of_le_pow ?_
      rw [Nat.pow_succ, Nat.mul_two]
      have : 1 ≤ 2 ^ c₁ := Nat.one_le_two_pow
      omega
    have hrec_max : (max
      (DetCommProtocol.aliceSendNat (Nat.clog 2 L₁.length)
        (fun x => match findAliceHalving L₀ L₁ x with | some i => i | none => 0)
        (fun idx =>
          if hidx : idx < L₁.length then
            if hsub : 2 * (aliceShrink L₀ L₁[idx]).length ≤ L₀.length then
              DetCommProtocol.bob (fun y => decide (y ∈ L₁[idx].cols)) fun inCols =>
                if inCols then DetCommProtocol.leaf true
                else auyLoop (aliceShrink L₀ L₁[idx]) (L₁.eraseIdx idx)
            else DetCommProtocol.leaf true
          else DetCommProtocol.leaf true)).ccCost
      (DetCommProtocol.bobSendNat (Nat.clog 2 (L₁.length + 1))
        (fun y => match findBobHalving L₀ L₁ y with | some i => i | none => L₁.length)
        (fun idx =>
          if hidx : idx < L₁.length then
            if hsub : 2 * (bobShrink L₀ L₁[idx]).length < L₀.length then
              DetCommProtocol.alice (fun x => decide (x ∈ L₁[idx].rows)) fun inRows =>
                if inRows then DetCommProtocol.leaf true
                else auyLoop (bobShrink L₀ L₁[idx]) (L₁.eraseIdx idx)
            else DetCommProtocol.leaf false
          else DetCommProtocol.leaf false)).ccCost) ≤
        c₁ + 2 + ((c₀ - 1) * (c₁ + 2) + 2) := by
      apply max_le
      · refine Nat.le_trans (DetCommProtocol.aliceSendNat_ccCost_le _ _ _
          (1 + ((c₀ - 1) * (c₁ + 2) + 2)) ?_) (by omega)
        intro v _
        split_ifs with hv hsub
        · dsimp only [DetCommProtocol.ccCost]
          have h0' : (aliceShrink L₀ L₁[v]).length ≤ 2 ^ (c₀ - 1) := by
            have heq : 2 ^ c₀ = 2 * 2 ^ (c₀ - 1) := by
              calc 2 ^ c₀ = 2 ^ ((c₀ - 1) + 1) := by congr 1; omega
                _ = 2 * 2 ^ (c₀ - 1) := by rw [Nat.pow_succ]; ring
            omega
          have h1' : (L₁.eraseIdx v).length < 2 ^ c₁ := by
            rw [length_eraseIdx_lt L₁ v hv]
            omega
          have hlt := auyLoop_ccCost_lt (c₀ - 1) c₁ (aliceShrink L₀ L₁[v]) (L₁.eraseIdx v) h0' h1'
          have hmax0 : max (DetCommProtocol.leaf true : DetCommProtocol X Y Bool).ccCost
              (auyLoop (aliceShrink L₀ L₁[v]) (L₁.eraseIdx v)).ccCost ≤
              (c₀ - 1) * (c₁ + 2) + 2 := by
            apply max_le
            · simp [DetCommProtocol.ccCost]
            · exact hlt
          simp only [Bool.false_eq_true, ↓reduceIte]
          omega
        · simp [DetCommProtocol.ccCost]
        · simp [DetCommProtocol.ccCost]
      · refine Nat.le_trans (DetCommProtocol.bobSendNat_ccCost_le _ _ _
          (1 + ((c₀ - 1) * (c₁ + 2) + 2)) ?_) (by omega)
        intro v _
        split_ifs with hv hsub
        · dsimp only [DetCommProtocol.ccCost]
          have h0' : (bobShrink L₀ L₁[v]).length ≤ 2 ^ (c₀ - 1) := by
            have heq : 2 ^ c₀ = 2 * 2 ^ (c₀ - 1) := by
              calc 2 ^ c₀ = 2 ^ ((c₀ - 1) + 1) := by congr 1; omega
                _ = 2 * 2 ^ (c₀ - 1) := by rw [Nat.pow_succ]; ring
            omega
          have h1' : (L₁.eraseIdx v).length < 2 ^ c₁ := by
            rw [length_eraseIdx_lt L₁ v hv]
            omega
          have hlt := auyLoop_ccCost_lt (c₀ - 1) c₁ (bobShrink L₀ L₁[v]) (L₁.eraseIdx v) h0' h1'
          have hmax0 : max (DetCommProtocol.leaf true : DetCommProtocol X Y Bool).ccCost
              (auyLoop (bobShrink L₀ L₁[v]) (L₁.eraseIdx v)).ccCost ≤
              (c₀ - 1) * (c₁ + 2) + 2 := by
            apply max_le
            · simp [DetCommProtocol.ccCost]
            · exact hlt
          simp only [Bool.false_eq_true, ↓reduceIte]
          omega
        · simp [DetCommProtocol.ccCost]
        · simp [DetCommProtocol.ccCost]
    have hstep1 : 1 + (c₁ + 2 + ((c₀ - 1) * (c₁ + 2) + 2)) ≤ (c₀ + 1) * (c₁ + 2) := by
      have hc0_eq : c₀ + 1 = (c₀ - 1) + 2 := by omega
      have hmul : (c₀ + 1) * (c₁ + 2) = (c₀ - 1) * (c₁ + 2) + 2 * (c₁ + 2) := by
        rw [hc0_eq, Nat.add_mul]
      omega
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [max_comm]
    omega

/-- Compile a `MonoRectCover` of `f` into an explicit deterministic protocol via `auyLoop`. -/
def auyProtocol {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    {f : X → Y → Bool} (C : MonoRectCover X Y f) : DetCommProtocol X Y Bool :=
  auyLoop (C.rects.filter fun R => !R.color) (C.rects.filter fun R => R.color)

/-- **AUY83 Quadratic Collapse:** Any monochromatic rectangle cover `C` of `f` of size at most
`2 ^ c` compiles to a deterministic protocol computing `f` with communication cost at most
`(c + 1) * (c + 2)`. -/
theorem aho_ullman_yannakakis_collapse {X Y : Type} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] {f : X → Y → Bool}
    (C : MonoRectCover X Y f) {c : Nat} (hC : C.rects.length ≤ 2 ^ c) :
    (auyProtocol C).ComputesFn f ∧ (auyProtocol C).ccCost ≤ (c + 1) * (c + 2) := by
  let L₀ := C.rects.filter fun R => !R.color
  let L₁ := C.rects.filter fun R => R.color
  have h0 : ∀ R ∈ L₀, R.color = false := by
    intro R hR
    exact Bool.eq_false_of_not_eq_true (by simpa [L₀, List.mem_filter] using (by
      have := (List.mem_filter.mp hR).2; simpa using this))
  have h1 : ∀ R ∈ L₁, R.color = true := by
    intro R hR
    exact (List.mem_filter.mp hR).2
  constructor
  · intro x y
    apply auyLoop_eval L₀ L₁ h0 h1 x y
    obtain ⟨R, hR, hxR, hyR⟩ := C.covers x y
    cases hcol : R.color with
    | false =>
        exact ⟨R, List.mem_append_left _ (List.mem_filter.mpr ⟨hR, by simp [hcol]⟩), hxR, hyR⟩
    | true =>
        exact ⟨R, List.mem_append_right _ (List.mem_filter.mpr ⟨hR, hcol⟩), hxR, hyR⟩
  · have hlen0 : L₀.length ≤ 2 ^ c := Nat.le_trans (List.length_filter_le _ _) hC
    have hlen1 : L₁.length ≤ 2 ^ c := Nat.le_trans (List.length_filter_le _ _) hC
    exact auyLoop_ccCost_le L₀ L₁ hlen0 hlen1

end PNP.DHP22DetCommAndAUY83Core
