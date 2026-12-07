/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Tarui93ProbIntPolyCore
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Option

/-!
# Depth-`d` `AC⁰` Probabilistic Integer Polynomials and Exact-Zero Representations

This module develops Flagship Theorems 1 and 2 of Jun Tarui, *Probabilistic polynomials, `AC⁰`
functions, and the polynomial-time hierarchy*, *Theoretical Computer Science* 113(1), pp. 167–183,
1993 (`doi:10.1016/0304-3975(93)90214-e`):

1. **Layered Unbounded-Fan-In `AC⁰` DAGs (`AC0Gate`, `AC0Layers`, `AC0Circuit`)**: concrete
   depth-`d`, arbitrary-fan-out Boolean circuits with unbounded-fan-in `OR` and `AND` gates and
   input-wire negation masks, with explicit `gateCount` (size `s`) and `maxWidth`.
2. **Flagship Theorem 1 (`tarui93_ac0_prob_int_poly`)**: inductive composition of Tarui's
   `taruiOrPoly` and `taruiAndPoly` across all `d` layers of an `AC⁰` circuit of size `s`,
   achieving syntactic degree `(6 * (Nat.log 2 (max n s) + 2) * (Nat.log 2 (s * E) + 1)) ^ d`
   (`O((log(s + n) · log(s / ε)) ^ d)`) and exact `{0, 1}` agreement over `ℤ` with probability at
   least `1 - 1 / E` on every Boolean input `x ∈ {0, 1}^n` via a union bound over all `s` gates.
3. **Flagship Theorem 2 (`tarui93_sum_of_squares_exact_zero`,
   `tarui93_onesided_sumSq_characterization`)**: Tarui's nonnegative sum-of-squares exact-zero
   representation `∑_w Q(w, x)^2`, proving `x ∉ L ↔ ∑_w Q(w, x)^2 = 0` and strict positive
   separation `E * ∑_w Q(w, x)^2 ≥ (E - 1) * 2 ^ coins` on `x ∈ L`, instantiated directly on
   Tarui's one-sided `OR_m` polynomial (`tarui93_or_sumSq_exact_zero`).
4. **Multilinear Monomial Expansion & Möbius Inversion (`multilinCoeff`,
   `tarui93_poly_monomial_expansion`, `mobius_top_coeff`)**: every degree-`D` `IntPolyExpr n`
   reduces on `{0, 1}^n` to a unique multilinear combination of at most `(n + 1) ^ D` monomials
   supported on subsets of size `≤ D`, with exact alternating-sum recovery of the top coefficient.
-/

set_option autoImplicit false

namespace PNP.Tarui93AC0CompositionAndExactZeroCore

open PNP.Tarui93ProbIntPolyCore

/-! ## Section 1: Concrete Layered Unbounded-Fan-In `AC⁰` Circuits -/

/-- Unbounded-fan-in gate kind in an `AC⁰` circuit. -/
inductive GateKind : Type
  | orGate
  | andGate
  deriving DecidableEq, Repr

/-- An unbounded-fan-in gate reading wires from a previous layer of width `prevW`, with wire
selection mask `inMask` and per-wire negation mask `negMask`. -/
structure AC0Gate (prevW : ℕ) where
  -- Whether this gate computes `OR` or `AND`.
  kind : GateKind
  -- Which wires from the previous layer feed into this gate.
  inMask : Fin prevW → Bool
  -- Whether each selected wire is negated before entering the gate.
  negMask : Fin prevW → Bool

/-- Integer `{0, 1}` embedding of a Boolean value. -/
def boolToInt (b : Bool) : ℤ := if b then 1 else 0

/-- Signed Boolean literal contributed by wire `i` into gate `g` (padded by the identity element of
`g.kind` when `inMask i = false`). -/
def gateLitVal {prevW : ℕ} (g : AC0Gate prevW) (v : Fin prevW → Bool) (i : Fin prevW) : Bool :=
  match g.kind with
  | .orGate => g.inMask i && xor (g.negMask i) (v i)
  | .andGate => !g.inMask i || xor (g.negMask i) (v i)

/-- Evaluate a single unbounded-fan-in `AC0Gate` on wire values `v`. -/
def evalGate {prevW : ℕ} (g : AC0Gate prevW) (v : Fin prevW → Bool) : Bool :=
  match g.kind with
  | .orGate => (List.finRange prevW).any fun i => gateLitVal g v i
  | .andGate => (List.finRange prevW).all fun i => gateLitVal g v i

/-- Semantic characterization of `evalGate` for `orGate`. -/
theorem evalGate_or_iff {prevW : ℕ} (g : AC0Gate prevW) (hk : g.kind = .orGate)
    (v : Fin prevW → Bool) :
    evalGate g v = true ↔ ∃ i : Fin prevW, gateLitVal g v i = true := by
  simp [evalGate, hk, List.mem_finRange]

/-- Semantic characterization of `evalGate` for `andGate`. -/
theorem evalGate_and_iff {prevW : ℕ} (g : AC0Gate prevW) (hk : g.kind = .andGate)
    (v : Fin prevW → Bool) :
    evalGate g v = true ↔ ∀ i : Fin prevW, gateLitVal g v i = true := by
  simp [evalGate, hk, List.mem_finRange]

/-- Layered unbounded-fan-in `AC⁰` DAG with `n` input variables, `d` gate layers, and `w` output
wires (allowing arbitrary fan-out between consecutive layers). -/
inductive AC0Layers (n : ℕ) : ℕ → ℕ → Type
  | base : AC0Layers n 0 n
  | step {d w w' : ℕ} (prev : AC0Layers n d w) (gates : Fin w' → AC0Gate w) :
      AC0Layers n (d + 1) w'

namespace AC0Layers

variable {n : ℕ}

/-- Evaluate all `w` output wires of a layered `AC⁰` DAG on input `x`. -/
def eval : ∀ {d w : ℕ}, AC0Layers n d w → (Fin n → Bool) → (Fin w → Bool)
  | _, _, .base, x => x
  | _, _, .step prev gates, x => fun j => evalGate (gates j) (prev.eval x)

/-- Total number of gates across all layers (`0` at input layer `base`). -/
def gateCount : ∀ {d w : ℕ}, AC0Layers n d w → ℕ
  | _, _, .base => 0
  | _, w', .step prev _ => prev.gateCount + w'

/-- Maximum width across all layers (including input layer `n`). -/
def maxWidth : ∀ {d w : ℕ}, AC0Layers n d w → ℕ
  | _, _, .base => n
  | _, w', .step prev _ => max prev.maxWidth w'

/-- The output width `w` is always at most `maxWidth`. -/
theorem width_le_maxWidth : ∀ {d w : ℕ} (L : AC0Layers n d w), w ≤ L.maxWidth
  | _, _, .base => le_rfl
  | _, _, .step _ _ => le_max_right _ _

/-- `maxWidth` is always bounded above by `max n L.gateCount`. -/
theorem maxWidth_le_max_n_gateCount :
    ∀ {d w : ℕ} (L : AC0Layers n d w), L.maxWidth ≤ max n L.gateCount
  | _, _, .base => le_max_left _ _
  | _, w', .step prev _ => by
    simp only [maxWidth, gateCount]
    have ih := prev.maxWidth_le_max_n_gateCount
    omega

end AC0Layers

/-- A single-output depth-`d` `AC⁰` Boolean circuit on `n` input variables. -/
structure AC0Circuit (n : ℕ) where
  -- Number of gate layers.
  depth : ℕ
  -- The underlying `depth`-layer DAG terminating in `1` output wire.
  layers : AC0Layers n depth 1

/-- Evaluate a single-output `AC0Circuit n` on Boolean input `x`. -/
def AC0Circuit.eval {n : ℕ} (C : AC0Circuit n) (x : Fin n → Bool) : Bool :=
  C.layers.eval x ⟨0, Nat.zero_lt_one⟩

/-- Total number of gates (circuit size `s`) in `C`. -/
def AC0Circuit.size {n : ℕ} (C : AC0Circuit n) : ℕ :=
  C.layers.gateCount

/-! ## Section 2: Flagship Theorem 1 — Inductive `AC⁰` Composition Over `ℤ` -/

/-- Polynomial expression for wire `i`'s literal contribution to gate `g`. -/
def gateLitPoly {n prevW : ℕ} (g : AC0Gate prevW) (prev : Fin prevW → IntPolyExpr n)
    (i : Fin prevW) : IntPolyExpr n :=
  if g.inMask i then
    if g.negMask i then (prev i).oneMinus else prev i
  else
    match g.kind with
    | .orGate => .const 0
    | .andGate => .const 1

/-- `gateLitPoly` preserves any degree upper bound `D` on the previous layer. -/
theorem totalDeg_gateLitPoly_le {n prevW D : ℕ} (g : AC0Gate prevW)
    (prev : Fin prevW → IntPolyExpr n) (hprev : ∀ i, (prev i).totalDeg ≤ D) (i : Fin prevW) :
    (gateLitPoly g prev i).totalDeg ≤ D := by
  unfold gateLitPoly
  split_ifs
  · simpa [IntPolyExpr.totalDeg_oneMinus] using hprev i
  · exact hprev i
  · cases g.kind <;> simp [IntPolyExpr.totalDeg]

/-- When the previous layer's polynomials match `v` exactly, `gateLitPoly` matches `gateLitVal`. -/
theorem eval_gateLitPoly_of_exact {n prevW : ℕ} (g : AC0Gate prevW)
    (prev : Fin prevW → IntPolyExpr n) (x : Fin n → Bool) (v : Fin prevW → Bool)
    (hexact : ∀ i, (prev i).eval (boolPt x) = boolToInt (v i)) (i : Fin prevW) :
    (gateLitPoly g prev i).eval (boolPt x) = boolToInt (gateLitVal g v i) := by
  unfold gateLitPoly gateLitVal
  by_cases hm : g.inMask i = true
  · simp only [hm, ↓reduceIte, Bool.true_and, Bool.not_true, Bool.false_or]
    by_cases hn : g.negMask i = true
    · simp only [hn, ↓reduceIte, IntPolyExpr.eval_oneMinus, hexact i, boolToInt]
      cases g.kind <;> cases v i <;> simp
    · have hnf : g.negMask i = false := Bool.eq_false_iff.mpr hn
      simp only [hnf, Bool.false_eq_true, ↓reduceIte, hexact i, boolToInt]
      cases g.kind <;> cases v i <;> simp
  · have hmf : g.inMask i = false := Bool.eq_false_iff.mpr hm
    simp only [hmf, Bool.false_eq_true, ↓reduceIte, Bool.false_and, Bool.not_false, Bool.true_or]
    cases g.kind <;> rfl

/-- Pad `prevW` literal values to width `W ≥ prevW` using the neutral Boolean value for `g.kind`. -/
def padLitVal {prevW W : ℕ} (g : AC0Gate prevW) (v : Fin prevW → Bool) (j : Fin W) : Bool :=
  if h : j.val < prevW then gateLitVal g v ⟨j.val, h⟩
  else match g.kind with | .orGate => false | .andGate => true

/-- Pad `prevW` literal polynomials to width `W ≥ prevW` using constant `0` (`orGate`) or `1`
(`andGate`). -/
def padLitPoly {n prevW W : ℕ} (g : AC0Gate prevW) (prev : Fin prevW → IntPolyExpr n)
    (j : Fin W) : IntPolyExpr n :=
  if h : j.val < prevW then gateLitPoly g prev ⟨j.val, h⟩
  else match g.kind with | .orGate => .const 0 | .andGate => .const 1

/-- Compile a single gate `g` using a shared width-`W`, `t`-trial coin word `w`. -/
def compileGate {n prevW : ℕ} (W t : ℕ) (g : AC0Gate prevW) (prev : Fin prevW → IntPolyExpr n)
    (w : List Bool) : IntPolyExpr n :=
  match g.kind with
  | .orGate => ((taruiOrPoly W t).poly w).subst (padLitPoly g prev)
  | .andGate => ((taruiAndPoly W t).poly w).subst (padLitPoly g prev)

/-- Degree bound for `compileGate`: multiplies previous degree bound `D` by `t * (log₂ W + 1)`. -/
theorem totalDeg_compileGate_le {n prevW D : ℕ} (W t : ℕ) (g : AC0Gate prevW)
    (prev : Fin prevW → IntPolyExpr n) (hprev : ∀ i, (prev i).totalDeg ≤ D) (w : List Bool) :
    (compileGate W t g prev w).totalDeg ≤ t * (Nat.log 2 W + 1) * D := by
  have hpad : ∀ j : Fin W, (padLitPoly g prev j).totalDeg ≤ D := by
    intro j
    unfold padLitPoly
    split_ifs with h
    · exact totalDeg_gateLitPoly_le g prev hprev ⟨j.val, h⟩
    · cases g.kind <;> simp [IntPolyExpr.totalDeg]
  unfold compileGate
  cases g.kind
  · exact (IntPolyExpr.totalDeg_subst_le _ _ hpad).trans
      (Nat.mul_le_mul_right D ((taruiOrPoly W t).deg_le w))
  · exact (IntPolyExpr.totalDeg_subst_le _ _ hpad).trans
      (Nat.mul_le_mul_right D ((taruiAndPoly W t).deg_le w))

/-- Padding preserves exact gate semantics when `prevW ≤ W`. -/
theorem evalGate_eq_padded {prevW W : ℕ} (hW : prevW ≤ W) (g : AC0Gate prevW)
    (v : Fin prevW → Bool) :
    (g.kind = .orGate →
      ((evalGate g v = true) ↔ ∃ j : Fin W, padLitVal g v j = true)) ∧
    (g.kind = .andGate →
      ((evalGate g v = true) ↔ ∀ j : Fin W, padLitVal g v j = true)) := by
  constructor
  · intro hk
    rw [evalGate_or_iff g hk v]
    constructor
    · rintro ⟨i, hi⟩
      refine ⟨⟨i.val, lt_of_lt_of_le i.isLt hW⟩, ?_⟩
      simp [padLitVal, i.isLt, hi]
    · rintro ⟨j, hj⟩
      unfold padLitVal at hj
      split_ifs at hj with h
      · exact ⟨⟨j.val, h⟩, hj⟩
      · simp [hk] at hj
  · intro hk
    rw [evalGate_and_iff g hk v]
    constructor
    · intro hall j
      unfold padLitVal
      split_ifs with h
      · exact hall ⟨j.val, h⟩
      · simp [hk]
    · intro hall i
      have hj := hall ⟨i.val, lt_of_lt_of_le i.isLt hW⟩
      simpa [padLitVal, i.isLt] using hj

/-- Single-gate error probability bound: on fixed Boolean inputs `v`, `compileGate` disagrees with
`evalGate g v` on at most a `(7 / 8) ^ t` fraction of all `t * trialCoins W` seeds. -/
theorem compileGate_single_err_bound {prevW : ℕ} (W t : ℕ) (hW : prevW ≤ W)
    (g : AC0Gate prevW) (v : Fin prevW → Bool) :
    8 ^ t * wcount (t * trialCoins W)
      (fun w => decide (
        (match g.kind with
         | .orGate => ((taruiOrPoly W t).poly w).eval (boolPt (padLitVal g v))
         | .andGate => ((taruiAndPoly W t).poly w).eval (boolPt (padLitVal g v))) ≠
        boolToInt (evalGate g v))) ≤
      7 ^ t * 2 ^ (t * trialCoins W) := by
  have hpad := evalGate_eq_padded hW g v
  cases hk : g.kind
  · have hiff := hpad.1 hk
    have hval : boolToInt (evalGate g v) =
        if ∃ j : Fin W, padLitVal g v j = true then (1 : ℤ) else 0 := by
      unfold boolToInt
      by_cases h : evalGate g v = true
      · simp [h, hiff.mp h]
      · have hne : ¬ ∃ j : Fin W, padLitVal g v j = true := fun hex => h (hiff.mpr hex)
        simp [h, hne]
    simpa [taruiOrPoly, hval] using (tarui93_or_poly W t).2.2.2 (padLitVal g v)
  · have hiff := hpad.2 hk
    have hval : boolToInt (evalGate g v) =
        if ∀ j : Fin W, padLitVal g v j = true then (1 : ℤ) else 0 := by
      unfold boolToInt
      by_cases h : evalGate g v = true
      · simp [h, hiff.mp h]
      · have hne : ¬ ∀ j : Fin W, padLitVal g v j = true := fun hall => h (hiff.mpr hall)
        simp [h, hne]
    simpa [taruiAndPoly, hval] using (tarui93_and_poly W t).2.2.2 (padLitVal g v)

/-- Inductively compile every wire of an `AC0Layers n d w` DAG into a probabilistic integer
polynomial sharing the `t * trialCoins W`-bit seed `w`. -/
def compileLayers {n : ℕ} (W t : ℕ) :
    ∀ {d w : ℕ}, AC0Layers n d w → List Bool → Fin w → IntPolyExpr n
  | _, _, .base, _, i => .var i
  | _, _, .step prev gates, w, j =>
      compileGate W t (gates j) (compileLayers W t prev w) w

/-- Inductive degree bound: every wire of a depth-`d` compiled `AC⁰` DAG has total degree at most
`(t * (Nat.log 2 W + 1)) ^ d`. -/
theorem totalDeg_compileLayers_le {n : ℕ} (W t : ℕ) :
    ∀ {d w : ℕ} (L : AC0Layers n d w) (wseed : List Bool) (j : Fin w),
      (compileLayers W t L wseed j).totalDeg ≤ (t * (Nat.log 2 W + 1)) ^ d
  | _, _, .base, _, _ => by simp [compileLayers, IntPolyExpr.totalDeg]
  | d + 1, _, .step prev gates, wseed, j => by
    simp only [compileLayers]
    have h := totalDeg_compileGate_le W t (gates j) (compileLayers W t prev wseed)
      (fun i => totalDeg_compileLayers_le W t prev wseed i) wseed
    simpa [pow_succ'] using h

/-- Layer-wide error event: returns `true` on coin word `wseed` iff at least one output wire of `L`
disagrees with `boolToInt (L.eval x j)`. -/
def layerBad {n d w : ℕ} (W t : ℕ) (L : AC0Layers n d w) (x : Fin n → Bool)
    (wseed : List Bool) : Bool :=
  (List.finRange w).any fun j =>
    decide ((compileLayers W t L wseed j).eval (boolPt x) ≠ boolToInt (L.eval x j))

/-- Finite-list union bound for `wcount`. -/
theorem wcount_any_le_sum {α : Type} (coins : ℕ) (l : List α) (P : α → List Bool → Bool) :
    wcount coins (fun w => l.any fun a => P a w) ≤
      (l.map fun a => wcount coins (P a)).sum := by
  induction l with
  | nil => simp [wcount]
  | cons a l ih =>
    simp only [List.any_cons, List.map_cons, List.sum_cons]
    exact (wcount_or_le coins _ _).trans (Nat.add_le_add_left ih _)

/-- Inductive union-bound error theorem over all `L.gateCount` gates of a layered `AC⁰` DAG. -/
theorem layerBad_bound {n : ℕ} (W t : ℕ) :
    ∀ {d w : ℕ} (L : AC0Layers n d w) (_hW : L.maxWidth ≤ W) (x : Fin n → Bool),
      8 ^ t * wcount (t * trialCoins W) (layerBad W t L x) ≤
        L.gateCount * 7 ^ t * 2 ^ (t * trialCoins W)
  | _, _, .base, _, x => by
    have hzero : wcount (t * trialCoins W) (layerBad W t .base x) = 0 := by
      have hc : wcount (t * trialCoins W) (layerBad W t .base x) =
          wcount (t * trialCoins W) (fun _ => false) :=
        wcount_congr fun w _ => by
          unfold layerBad
          rw [List.any_eq_false]
          intro i _
          have heq : (compileLayers W t AC0Layers.base w i).eval (boolPt x) =
              boolToInt (AC0Layers.base.eval x i) := rfl
          simp [heq]
      rw [hc]; simp [wcount]
    rw [hzero]; simp [AC0Layers.gateCount]
  | _, w', .step (w := w0) prev gates, hW, x => by
    have hWprev : prev.maxWidth ≤ W := le_trans (le_max_left _ _) hW
    have hw_le : _ ≤ W := le_trans prev.width_le_maxWidth hWprev
    let gateErr : Fin w' → List Bool → Bool := fun j wseed =>
      decide (
        (match (gates j).kind with
         | .orGate => ((taruiOrPoly W t).poly wseed).eval (boolPt (padLitVal (gates j) (prev.eval x)))
         | .andGate => ((taruiAndPoly W t).poly wseed).eval (boolPt (padLitVal (gates j) (prev.eval x)))) ≠
        boolToInt (evalGate (gates j) (prev.eval x)))
    have hsub : wcount (t * trialCoins W) (layerBad W t (.step prev gates) x) ≤
        wcount (t * trialCoins W)
          (fun wseed => layerBad W t prev x wseed || (List.finRange w').any fun j => gateErr j wseed) := by
      refine wcount_mono fun wseed _ hbad => ?_
      by_cases hp : layerBad W t prev x wseed = true
      · simp [hp]
      · have hpf : layerBad W t prev x wseed = false := Bool.eq_false_iff.mpr hp
        simp only [hpf, Bool.false_or, List.any_eq_true]
        unfold layerBad at hbad
        rw [List.any_eq_true] at hbad
        rcases hbad with ⟨j, hj, hne⟩
        refine ⟨j, hj, ?_⟩
        rw [decide_eq_true_eq] at hne
        have hexact : ∀ i, (compileLayers W t prev wseed i).eval (boolPt x) =
            boolToInt (prev.eval x i) := by
          intro i
          unfold layerBad at hpf
          rw [List.any_eq_false] at hpf
          have hi := hpf i (List.mem_finRange i)
          simpa using hi
        have hpad_eval : ∀ k : Fin W,
            (padLitPoly (gates j) (compileLayers W t prev wseed) k).eval (boolPt x) =
              boolPt (padLitVal (gates j) (prev.eval x)) k := by
          intro k
          change (padLitPoly (gates j) (compileLayers W t prev wseed) k).eval (boolPt x) =
            boolToInt (padLitVal (gates j) (prev.eval x) k)
          unfold padLitPoly padLitVal
          by_cases hk : k.val < w0
          · simp only [hk, ↓reduceDIte]
            exact eval_gateLitPoly_of_exact (gates j) _ x (prev.eval x) hexact ⟨k.val, hk⟩
          · simp only [hk, ↓reduceDIte]
            cases (gates j).kind <;> rfl
        have hcomp_eq : (compileLayers W t (.step prev gates) wseed j).eval (boolPt x) =
            match (gates j).kind with
            | .orGate => ((taruiOrPoly W t).poly wseed).eval (boolPt (padLitVal (gates j) (prev.eval x)))
            | .andGate => ((taruiAndPoly W t).poly wseed).eval (boolPt (padLitVal (gates j) (prev.eval x))) := by
          simp only [compileLayers, compileGate]
          cases (gates j).kind <;>
            simp [IntPolyExpr.eval_subst, funext hpad_eval]
        rw [decide_eq_true_eq]
        simpa [hcomp_eq, AC0Layers.eval] using hne
    have hunion : wcount (t * trialCoins W)
        (fun wseed => layerBad W t prev x wseed || (List.finRange w').any fun j => gateErr j wseed) ≤
        wcount (t * trialCoins W) (layerBad W t prev x) +
          ((List.finRange w').map fun j => wcount (t * trialCoins W) (gateErr j)).sum :=
      (wcount_or_le _ _ _).trans (Nat.add_le_add_left (wcount_any_le_sum _ _ _) _)
    have hsum_mul : 8 ^ t * ((List.finRange w').map fun j => wcount (t * trialCoins W) (gateErr j)).sum ≤
        w' * (7 ^ t * 2 ^ (t * trialCoins W)) := by
      have hdist : ∀ (l : List (Fin w')),
          8 ^ t * (l.map fun j => wcount (t * trialCoins W) (gateErr j)).sum ≤
            l.length * (7 ^ t * 2 ^ (t * trialCoins W)) := by
        intro l
        induction l with
        | nil => simp
        | cons j l ih =>
          simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_add]
          have hj := compileGate_single_err_bound W t hw_le (gates j) (prev.eval x)
          calc 8 ^ t * wcount (t * trialCoins W) (gateErr j) +
                8 ^ t * (l.map fun j => wcount (t * trialCoins W) (gateErr j)).sum
              ≤ 7 ^ t * 2 ^ (t * trialCoins W) + l.length * (7 ^ t * 2 ^ (t * trialCoins W)) :=
                Nat.add_le_add hj ih
            _ = (l.length + 1) * (7 ^ t * 2 ^ (t * trialCoins W)) := by ring
      simpa [List.length_finRange] using hdist (List.finRange w')
    have hih := layerBad_bound W t prev hWprev x
    calc 8 ^ t * wcount (t * trialCoins W) (layerBad W t (.step prev gates) x)
        ≤ 8 ^ t * (wcount (t * trialCoins W) (layerBad W t prev x) +
            ((List.finRange w').map fun j => wcount (t * trialCoins W) (gateErr j)).sum) :=
          Nat.mul_le_mul_left _ (hsub.trans hunion)
      _ = 8 ^ t * wcount (t * trialCoins W) (layerBad W t prev x) +
          8 ^ t * ((List.finRange w').map fun j => wcount (t * trialCoins W) (gateErr j)).sum :=
          Nat.mul_add _ _ _
      _ ≤ prev.gateCount * 7 ^ t * 2 ^ (t * trialCoins W) +
          w' * (7 ^ t * 2 ^ (t * trialCoins W)) := Nat.add_le_add hih hsum_mul
      _ = (prev.gateCount + w') * 7 ^ t * 2 ^ (t * trialCoins W) := by ring

/-- Exact integer amplification inequality: `(8 / 7) ^ 6 = 262144 / 117649 > 2`, hence
`2 ^ k * 7 ^ (6 * k) ≤ 8 ^ (6 * k)` for every `k : ℕ`. -/
theorem two_pow_mul_seven_pow_le_eight_pow (k : ℕ) :
    2 ^ k * 7 ^ (6 * k) ≤ 8 ^ (6 * k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hbase : 2 * 7 ^ 6 ≤ 8 ^ 6 := by decide
    have h1 : 6 * (k + 1) = 6 * k + 6 := by ring
    rw [h1, pow_succ', pow_add, pow_add]
    calc 2 * 2 ^ k * (7 ^ (6 * k) * 7 ^ 6)
        = (2 * 7 ^ 6) * (2 ^ k * 7 ^ (6 * k)) := by ring
      _ ≤ 8 ^ 6 * 8 ^ (6 * k) := Nat.mul_le_mul hbase ih
      _ = 8 ^ (6 * k) * 8 ^ 6 := by ring

/-- Trial count `6 * (Nat.log 2 (s * E) + 1)` guaranteeing error at most `1 / E` across `s` gates. -/
def ac0TrialCount (s E : ℕ) : ℕ := 6 * (Nat.log 2 (s * E) + 1)

/-- Compiled probabilistic integer polynomial for an `AC0Circuit n` at error denominator `E`. -/
def ac0ProbPoly {n : ℕ} (C : AC0Circuit n) (E : ℕ) : ProbIntPoly n where
  coinLen := ac0TrialCount C.size E * trialCoins C.layers.maxWidth
  poly w := compileLayers C.layers.maxWidth (ac0TrialCount C.size E) C.layers w ⟨0, Nat.zero_lt_one⟩
  degBound := (ac0TrialCount C.size E * (Nat.log 2 C.layers.maxWidth + 1)) ^ C.depth
  deg_le w := totalDeg_compileLayers_le C.layers.maxWidth (ac0TrialCount C.size E) C.layers w _

/-- **Flagship Theorem 1 (`tarui93_ac0_prob_int_poly`):**
Every depth-`d`, size-`s` `AC⁰` circuit `C` on `n` Boolean inputs admits an explicit probabilistic
integer polynomial `P := ac0ProbPoly C E` over `ℤ` (zero modular arithmetic!) such that:
1. **Polylogarithmic degree bound:** every realization has syntactic total degree at most
   `(6 * (Nat.log 2 (max n s) + 2) * (Nat.log 2 (s * E) + 1)) ^ d` (`O((log(s + n) · log(s · E))^d)`).
2. **Exact `{0, 1}` error bound (`≤ 1 / E`):** for every `x : Fin n → Bool`, `P(w, x)` disagrees
   with `if C.eval x then 1 else 0` on at most `2 ^ P.coinLen / E` seeds.
3. **High-probability exact `{0, 1}` agreement (`≥ 1 - 1 / E`):** for every `x : Fin n → Bool`,
   `E * wcount P.coinLen (fun w => decide ((P.poly w).eval (boolPt x) = boolToInt (C.eval x))) ≥
    (E - 1) * 2 ^ P.coinLen`. -/
theorem tarui93_ac0_prob_int_poly {n : ℕ} (C : AC0Circuit n) (E : ℕ) (hE : 1 ≤ E) :
    let P := ac0ProbPoly C E
    let s := C.size
    (∀ w, (P.poly w).totalDeg ≤
      (6 * (Nat.log 2 (max n s) + 2) * (Nat.log 2 (s * E) + 1)) ^ C.depth) ∧
    (∀ x : Fin n → Bool,
      E * wcount P.coinLen
        (fun w => decide ((P.poly w).eval (boolPt x) ≠ boolToInt (C.eval x))) ≤
        2 ^ P.coinLen) ∧
    (∀ x : Fin n → Bool,
      (E - 1) * 2 ^ P.coinLen ≤
        E * wcount P.coinLen
          (fun w => decide ((P.poly w).eval (boolPt x) = boolToInt (C.eval x)))) := by
  intro P s
  set W := C.layers.maxWidth
  set t := ac0TrialCount s E
  have hWle : W ≤ max n s := C.layers.maxWidth_le_max_n_gateCount
  have hdeg : ∀ w, (P.poly w).totalDeg ≤
      (6 * (Nat.log 2 (max n s) + 2) * (Nat.log 2 (s * E) + 1)) ^ C.depth := by
    intro w
    refine (P.deg_le w).trans (Nat.pow_le_pow_left ?_ C.depth)
    have hlog : Nat.log 2 C.layers.maxWidth ≤ Nat.log 2 (max n C.size) :=
      Nat.log_mono_right hWle
    dsimp only [ac0ProbPoly, ac0TrialCount, s, W]
    have h1 : 6 * (Nat.log 2 (C.size * E) + 1) * (Nat.log 2 C.layers.maxWidth + 1) ≤
        6 * (Nat.log 2 (C.size * E) + 1) * (Nat.log 2 (max n C.size) + 2) :=
      Nat.mul_le_mul_left _ (by omega)
    calc 6 * (Nat.log 2 (C.size * E) + 1) * (Nat.log 2 C.layers.maxWidth + 1)
        ≤ 6 * (Nat.log 2 (C.size * E) + 1) * (Nat.log 2 (max n C.size) + 2) := h1
      _ = 6 * (Nat.log 2 (max n C.size) + 2) * (Nat.log 2 (C.size * E) + 1) := by ring
  have herr : ∀ x : Fin n → Bool,
      E * wcount P.coinLen
        (fun w => decide ((P.poly w).eval (boolPt x) ≠ boolToInt (C.eval x))) ≤
        2 ^ P.coinLen := by
    intro x
    have hmono : wcount P.coinLen
        (fun w => decide ((P.poly w).eval (boolPt x) ≠ boolToInt (C.eval x))) ≤
        wcount P.coinLen (layerBad W t C.layers x) := by
      refine wcount_mono fun w _ hw => ?_
      unfold layerBad
      rw [List.any_eq_true]
      exact ⟨⟨0, Nat.zero_lt_one⟩, List.mem_finRange _, hw⟩
    have hbd := layerBad_bound W t C.layers le_rfl x
    have hamp : s * E * 7 ^ t ≤ 8 ^ t := by
      have hlt : s * E < 2 ^ (Nat.log 2 (s * E) + 1) := Nat.lt_pow_succ_log_self (by decide) (s * E)
      calc s * E * 7 ^ t
          ≤ 2 ^ (Nat.log 2 (s * E) + 1) * 7 ^ (6 * (Nat.log 2 (s * E) + 1)) :=
            Nat.mul_le_mul_right _ (le_of_lt hlt)
        _ ≤ 8 ^ (6 * (Nat.log 2 (s * E) + 1)) :=
            two_pow_mul_seven_pow_le_eight_pow (Nat.log 2 (s * E) + 1)
    have h8pos : 0 < 8 ^ t := by positivity
    have hmul : 8 ^ t * (E * wcount P.coinLen
        (fun w => decide ((P.poly w).eval (boolPt x) ≠ boolToInt (C.eval x)))) ≤
        8 ^ t * 2 ^ P.coinLen := by
      calc 8 ^ t * (E * wcount P.coinLen
              (fun w => decide ((P.poly w).eval (boolPt x) ≠ boolToInt (C.eval x))))
          = E * (8 ^ t * wcount P.coinLen
              (fun w => decide ((P.poly w).eval (boolPt x) ≠ boolToInt (C.eval x)))) := by ring
        _ ≤ E * (8 ^ t * wcount P.coinLen (layerBad W t C.layers x)) :=
            Nat.mul_le_mul_left E (Nat.mul_le_mul_left _ hmono)
        _ ≤ E * (s * 7 ^ t * 2 ^ P.coinLen) := Nat.mul_le_mul_left E hbd
        _ = (s * E * 7 ^ t) * 2 ^ P.coinLen := by ring
        _ ≤ 8 ^ t * 2 ^ P.coinLen := Nat.mul_le_mul_right _ hamp
    exact Nat.le_of_mul_le_mul_left hmul h8pos
  refine ⟨hdeg, herr, fun x => ?_⟩
  have hcomp := wcount_add_not P.coinLen
    (fun w => decide ((P.poly w).eval (boolPt x) = boolToInt (C.eval x)))
  have hnot : wcount P.coinLen
      (fun w => !decide ((P.poly w).eval (boolPt x) = boolToInt (C.eval x))) =
      wcount P.coinLen
        (fun w => decide ((P.poly w).eval (boolPt x) ≠ boolToInt (C.eval x))) :=
    wcount_congr fun w _ => by
      by_cases h : (P.poly w).eval (boolPt x) = boolToInt (C.eval x) <;> simp [h]
  rw [hnot] at hcomp
  have hx := herr x
  have hEmul : E * wcount P.coinLen
        (fun w => decide ((P.poly w).eval (boolPt x) = boolToInt (C.eval x))) +
      E * wcount P.coinLen
        (fun w => decide ((P.poly w).eval (boolPt x) ≠ boolToInt (C.eval x))) =
      E * 2 ^ P.coinLen := by
    rw [← Nat.mul_add, hcomp]
  have hsub : (E - 1) * 2 ^ P.coinLen + 2 ^ P.coinLen = E * 2 ^ P.coinLen := by
    calc (E - 1) * 2 ^ P.coinLen + 2 ^ P.coinLen
        = (E - 1 + 1) * 2 ^ P.coinLen := by ring
      _ = E * 2 ^ P.coinLen := by rw [Nat.sub_add_cancel hE]
  omega

/-! ## Section 3: Flagship Theorem 2 — Sum-of-Squares Exact-Zero Representation -/

/-- Sum of squares `∑_{w ∈ {0, 1}^coins} Q(w)^2` over all `2 ^ coins` seed words. -/
def sumSq (coins : ℕ) (Q : List Bool → ℤ) : ℤ :=
  ((allWords coins).map fun w => (Q w) ^ 2).sum

/-- Every term `(Q w) ^ 2` is nonnegative, hence `sumSq coins Q ≥ 0`. -/
theorem sumSq_nonneg (coins : ℕ) (Q : List Bool → ℤ) : 0 ≤ sumSq coins Q := by
  unfold sumSq
  induction allWords coins with
  | nil => simp
  | cons w l ih =>
    simp only [List.map_cons, List.sum_cons]
    have hsq : 0 ≤ (Q w) ^ 2 := sq_nonneg (Q w)
    linarith

/-- Helper: a list sum of squares vanishes iff every element's value is `0`. -/
theorem list_sum_sq_eq_zero_iff {α : Type} (l : List α) (f : α → ℤ) :
    (l.map fun a => (f a) ^ 2).sum = 0 ↔ ∀ a ∈ l, f a = 0 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, List.mem_cons, forall_eq_or_imp]
    have hsq : 0 ≤ (f a) ^ 2 := sq_nonneg (f a)
    have htail : 0 ≤ (l.map fun b => (f b) ^ 2).sum := by
      clear ih hsq
      induction l with
      | nil => simp
      | cons b l' ih' =>
        simp only [List.map_cons, List.sum_cons]
        have hb : 0 ≤ (f b) ^ 2 := sq_nonneg (f b)
        linarith
    constructor
    · intro hsum
      have h1 : (f a) ^ 2 = 0 := by linarith
      have h2 : (l.map fun b => (f b) ^ 2).sum = 0 := by linarith
      exact ⟨sq_eq_zero_iff.mp h1, ih.mp h2⟩
    · rintro ⟨ha, hl⟩
      rw [ha, ih.mpr hl]
      norm_num

/-- Helper: a sum of integer squares is at least the count of nonzero terms. -/
theorem list_sum_sq_ge_countP {α : Type} (l : List α) (f : α → ℤ) :
    (l.countP (fun a => decide (f a ≠ 0)) : ℤ) ≤ (l.map fun a => (f a) ^ 2).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.countP_cons, List.map_cons, List.sum_cons]
    by_cases h : f a = 0
    · have hd : decide (f a ≠ 0) = false := by simp [h]
      rw [hd, h]
      simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
      linarith
    · have hsq : (1 : ℤ) ≤ (f a) ^ 2 := by
        have hne : f a ≠ 0 := h
        rcases lt_or_gt_of_ne hne with hlt | hgt <;> nlinarith
      have hd : decide (f a ≠ 0) = true := by simp [h]
      rw [hd]
      simp only [↓reduceIte, Nat.cast_add, Nat.cast_one]
      linarith

/-- **Flagship Theorem 2a (`tarui93_sum_of_squares_exact_zero`):**
For any integer-valued function `Q : List Bool → ℤ` over `coins`-bit seeds:
1. `0 ≤ (Q w) ^ 2` for every seed `w`, and `0 ≤ sumSq coins Q`.
2. **Exact zero-test:** `sumSq coins Q = 0 ↔ ∀ w, w.length = coins → Q w = 0`.
3. **Count lower bound:** `sumSq coins Q ≥ wcount coins (fun w => decide (Q w ≠ 0))`. -/
theorem tarui93_sum_of_squares_exact_zero (coins : ℕ) (Q : List Bool → ℤ) :
    (∀ w, 0 ≤ (Q w) ^ 2) ∧
    0 ≤ sumSq coins Q ∧
    (sumSq coins Q = 0 ↔ ∀ w, w.length = coins → Q w = 0) ∧
    (wcount coins (fun w => decide (Q w ≠ 0)) : ℤ) ≤ sumSq coins Q := by
  refine ⟨fun w => sq_nonneg (Q w), sumSq_nonneg coins Q, ?_, ?_⟩
  · unfold sumSq
    rw [list_sum_sq_eq_zero_iff]
    constructor
    · intro h w hw; exact h w (mem_allWords.mpr hw)
    · intro h w hw; exact h w (mem_allWords.mp hw)
  · exact list_sum_sq_ge_countP (allWords coins) Q

/-- **Flagship Theorem 2b (`tarui93_onesided_sumSq_characterization`):**
For any language `L : α → Bool` and one-sided probabilistic integer polynomial family
`Q : List Bool → α → ℤ` with zero false positives (`L x = false → ∀ w, Q w x = 0`) and false
negative rate at most `1 / E` (`E ≥ 2`):
1. **Exact `co-C=P` zero-testing:** `L x = false ↔ sumSq coins (fun w => Q w x) = 0`.
2. **Strict positive separation:** `L x = true → (E - 1) * 2 ^ coins ≤ E * sumSq coins (fun w => Q w x)`. -/
theorem tarui93_onesided_sumSq_characterization {α : Type} (L : α → Bool) (coins E : ℕ)
    (hE : 2 ≤ E) (Q : List Bool → α → ℤ)
    (hfp : ∀ x, L x = false → ∀ w, w.length = coins → Q w x = 0)
    (hfn : ∀ x, L x = true →
      E * wcount coins (fun w => decide (Q w x = 0)) ≤ 2 ^ coins) :
    (∀ x, L x = false ↔ sumSq coins (fun w => Q w x) = 0) ∧
    (∀ x, L x = true →
      ((E - 1 : ℕ) : ℤ) * (2 ^ coins : ℤ) ≤ (E : ℤ) * sumSq coins (fun w => Q w x)) := by
  have hsep : ∀ x, L x = true →
      ((E - 1 : ℕ) : ℤ) * (2 ^ coins : ℤ) ≤ (E : ℤ) * sumSq coins (fun w => Q w x) := by
    intro x hx
    have hcomp := wcount_add_not coins (fun w => decide (Q w x ≠ 0))
    have hnot : wcount coins (fun w => !decide (Q w x ≠ 0)) =
        wcount coins (fun w => decide (Q w x = 0)) :=
      wcount_congr fun w _ => by by_cases h : Q w x = 0 <;> simp [h]
    rw [hnot] at hcomp
    have hfnx := hfn x hx
    have hnz : (E - 1) * 2 ^ coins ≤ E * wcount coins (fun w => decide (Q w x ≠ 0)) := by
      have hEmul : E * wcount coins (fun w => decide (Q w x ≠ 0)) +
          E * wcount coins (fun w => decide (Q w x = 0)) = E * 2 ^ coins := by
        rw [← Nat.mul_add, hcomp]
      have hsub : (E - 1) * 2 ^ coins + 2 ^ coins = E * 2 ^ coins := by
        calc (E - 1) * 2 ^ coins + 2 ^ coins = (E - 1 + 1) * 2 ^ coins := by ring
          _ = E * 2 ^ coins := by rw [Nat.sub_add_cancel (by omega)]
      omega
    have hnzZ : ((E - 1 : ℕ) : ℤ) * (2 ^ coins : ℤ) ≤
        (E : ℤ) * (wcount coins (fun w => decide (Q w x ≠ 0)) : ℤ) := by
      exact_mod_cast hnz
    have hlb := (tarui93_sum_of_squares_exact_zero coins (fun w => Q w x)).2.2.2
    have hEnn : (0 : ℤ) ≤ E := Nat.cast_nonneg E
    nlinarith
  refine ⟨fun x => ?_, hsep⟩
  constructor
  · intro hfalse
    exact (tarui93_sum_of_squares_exact_zero coins (fun w => Q w x)).2.2.1.mpr (hfp x hfalse)
  · intro hzero
    cases hx : L x
    · rfl
    · exfalso
      have hpos := hsep x hx
      rw [hzero, mul_zero] at hpos
      have hE1 : (1 : ℤ) ≤ ((E - 1 : ℕ) : ℤ) := by
        have : 1 ≤ E - 1 := by omega
        exact_mod_cast this
      have hpow : (1 : ℤ) ≤ (2 ^ coins : ℤ) := by
        have : 1 ≤ 2 ^ coins := Nat.one_le_two_pow
        exact_mod_cast this
      nlinarith

/-- Direct instantiation of Flagship Theorem 2 on Tarui's `OR_m` polynomial (`t = 6`, `E = 2`):
`OR_m(x) = false ↔ sumSq (taruiOrPoly m 6).coinLen (fun w => ((taruiOrPoly m 6).poly w).eval (boolPt x)) = 0`. -/
theorem tarui93_or_sumSq_exact_zero (m : ℕ) (x : Fin m → Bool) :
    ((∀ i, x i = false) ↔
      sumSq (taruiOrPoly m 6).coinLen
        (fun w => ((taruiOrPoly m 6).poly w).eval (boolPt x)) = 0) ∧
    ((∃ i, x i = true) →
      (2 ^ (taruiOrPoly m 6).coinLen : ℤ) ≤
        2 * sumSq (taruiOrPoly m 6).coinLen
          (fun w => ((taruiOrPoly m 6).poly w).eval (boolPt x))) := by
  have hor := tarui93_or_poly m 6
  let L : (Fin m → Bool) → Bool := fun y => (List.finRange m).any y
  have hres := tarui93_onesided_sumSq_characterization L (taruiOrPoly m 6).coinLen 2 (le_rfl)
    (fun w y => ((taruiOrPoly m 6).poly w).eval (boolPt y))
    (fun y hy w _ => by
      have hall : ∀ i, y i = false := fun i => by
        have h := List.any_eq_false.mp hy i (List.mem_finRange i)
        exact Bool.eq_false_iff.mpr h
      exact hor.2.1 y hall w)
    (fun y hy => by
      have hex : ∃ i, y i = true := by
        rcases List.any_eq_true.mp hy with ⟨i, _, hi⟩
        exact ⟨i, hi⟩
      have hbd := hor.2.2.1 y hex
      have hmono : wcount (taruiOrPoly m 6).coinLen
          (fun w => decide (((taruiOrPoly m 6).poly w).eval (boolPt y) = 0)) ≤
          wcount (taruiOrPoly m 6).coinLen
            (fun w => decide (((taruiOrPoly m 6).poly w).eval (boolPt y) ≠ 1)) :=
        wcount_mono fun w _ hw => by
          rw [decide_eq_true_eq] at hw ⊢; omega
      have h86 : 2 * 7 ^ 6 ≤ 8 ^ 6 := by decide
      have hmul : 8 ^ 6 * (2 * wcount (taruiOrPoly m 6).coinLen
          (fun w => decide (((taruiOrPoly m 6).poly w).eval (boolPt y) = 0))) ≤
          8 ^ 6 * 2 ^ (taruiOrPoly m 6).coinLen := by
        calc 8 ^ 6 * (2 * wcount (taruiOrPoly m 6).coinLen
                (fun w => decide (((taruiOrPoly m 6).poly w).eval (boolPt y) = 0)))
            = 2 * (8 ^ 6 * wcount (taruiOrPoly m 6).coinLen
                (fun w => decide (((taruiOrPoly m 6).poly w).eval (boolPt y) = 0))) := by ring
          _ ≤ 2 * (8 ^ 6 * wcount (taruiOrPoly m 6).coinLen
                (fun w => decide (((taruiOrPoly m 6).poly w).eval (boolPt y) ≠ 1))) :=
              Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left _ hmono)
          _ ≤ 2 * (7 ^ 6 * 2 ^ (taruiOrPoly m 6).coinLen) := Nat.mul_le_mul_left 2 hbd
          _ = (2 * 7 ^ 6) * 2 ^ (taruiOrPoly m 6).coinLen := by ring
          _ ≤ 8 ^ 6 * 2 ^ (taruiOrPoly m 6).coinLen := Nat.mul_le_mul_right _ h86
      exact Nat.le_of_mul_le_mul_left hmul (by decide))
  constructor
  · have hiff : (∀ i, x i = false) ↔ L x = false := by
      simp only [L, List.any_eq_false, List.mem_finRange, true_implies]
      exact ⟨fun h i => by simp [h i], fun h i => Bool.eq_false_iff.mpr (h i)⟩
    exact hiff.trans (hres.1 x)
  · intro hex
    have hL : L x = true := by
      rcases hex with ⟨i, hi⟩
      exact List.any_eq_true.mpr ⟨i, List.mem_finRange i, hi⟩
    simpa using hres.2 x hL

/-! ## Section 4: Multilinear Monomial Expansion (`≤ (n + 1) ^ D`) & Möbius Inversion -/

/-- Boolean monomial indicator `∏_{i ∈ S} x_i` on `{0, 1}^n` (`1` iff every `i ∈ S` has `x i = true`). -/
def monoVal {n : ℕ} (S : Finset (Fin n)) (x : Fin n → Bool) : ℤ :=
  if ∀ i ∈ S, x i = true then 1 else 0

/-- Product of two Boolean monomial indicators is the indicator of their union (`x_i ^ 2 = x_i`). -/
theorem monoVal_mul {n : ℕ} (A B : Finset (Fin n)) (x : Fin n → Bool) :
    monoVal A x * monoVal B x = monoVal (A ∪ B) x := by
  simp only [monoVal, Finset.mem_union, or_imp, forall_and]
  have h : ∀ (P Q : Prop) [Decidable P] [Decidable Q],
      (if P then (1 : ℤ) else 0) * (if Q then 1 else 0) = if P ∧ Q then 1 else 0 := by
    intro P Q _ _
    by_cases hP : P <;> by_cases hQ : Q <;> simp [hP, hQ]
  exact h _ _

/-- Multilinear coefficient of monomial `S ⊆ Fin n` in the reduction of `p : IntPolyExpr n` modulo
`x_i ^ 2 - x_i`. -/
def multilinCoeff {n : ℕ} : IntPolyExpr n → Finset (Fin n) → ℤ
  | .const c, S => if S = ∅ then c else 0
  | .var i, S => if S = {i} then 1 else 0
  | .add p q, S => multilinCoeff p S + multilinCoeff q S
  | .mul p q, S =>
      ∑ A ∈ S.powerset, ∑ B ∈ S.powerset,
        if A ∪ B = S then multilinCoeff p A * multilinCoeff q B else 0

/-- Every monomial `S` of cardinality strictly exceeding `p.totalDeg` has multilinear coefficient
`0`. -/
theorem multilinCoeff_eq_zero_of_deg_lt {n : ℕ} (p : IntPolyExpr n) :
    ∀ S : Finset (Fin n), p.totalDeg < S.card → multilinCoeff p S = 0 := by
  induction p with
  | const c =>
    intro S hS
    simp only [IntPolyExpr.totalDeg] at hS
    have hne : S ≠ ∅ := Finset.card_pos.mp hS |>.ne_empty
    simp [multilinCoeff, hne]
  | var i =>
    intro S hS
    simp only [IntPolyExpr.totalDeg] at hS
    have hne : S ≠ {i} := by intro heq; rw [heq] at hS; simp at hS
    simp [multilinCoeff, hne]
  | add p q ihp ihq =>
    intro S hS
    simp only [IntPolyExpr.totalDeg, max_lt_iff] at hS
    simp [multilinCoeff, ihp S hS.1, ihq S hS.2]
  | mul p q ihp ihq =>
    intro S hS
    simp only [IntPolyExpr.totalDeg] at hS
    simp only [multilinCoeff]
    refine Finset.sum_eq_zero fun A _ => Finset.sum_eq_zero fun B _ => ?_
    split_ifs with hAB
    · have hcard : S.card ≤ A.card + B.card := by
        rw [← hAB]; exact Finset.card_union_le A B
      by_cases hA : p.totalDeg < A.card
      · rw [ihp A hA, zero_mul]
      · have hB : q.totalDeg < B.card := by omega
        rw [ihq B hB, mul_zero]
    · rfl

/-- Exact evaluation identity on `{0, 1}^n`: `p.eval (boolPt x)` equals the full multilinear sum
over all `S : Finset (Fin n)`. -/
theorem eval_eq_sum_univ_multilinCoeff {n : ℕ} (p : IntPolyExpr n) (x : Fin n → Bool) :
    p.eval (boolPt x) = ∑ S : Finset (Fin n), multilinCoeff p S * monoVal S x := by
  induction p with
  | const c =>
    simp only [IntPolyExpr.eval, multilinCoeff]
    rw [Finset.sum_eq_single (∅ : Finset (Fin n))]
    · simp [monoVal]
    · intro S _ hne; simp [hne]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  | var i =>
    have hsum : (∑ S : Finset (Fin n), (if S = {i} then (1 : ℤ) else 0) * monoVal S x) =
        monoVal {i} x := by
      rw [Finset.sum_eq_single ({i} : Finset (Fin n))]
      · simp
      · intro S _ hne; simp [hne]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    simp only [IntPolyExpr.eval, multilinCoeff]
    rw [hsum]
    simp [boolPt, monoVal]
  | add p q ihp ihq =>
    simp only [IntPolyExpr.eval, multilinCoeff, add_mul, Finset.sum_add_distrib, ihp, ihq]
  | mul p q ihp ihq =>
    simp only [IntPolyExpr.eval, ihp, ihq, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hlhs :
        (∑ A : Finset (Fin n), ∑ B : Finset (Fin n),
          multilinCoeff p A * monoVal A x * (multilinCoeff q B * monoVal B x)) =
        ∑ A : Finset (Fin n), ∑ B : Finset (Fin n),
          (multilinCoeff p A * multilinCoeff q B) * monoVal (A ∪ B) x := by
      refine Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun B _ => ?_
      rw [← monoVal_mul A B x]; ring
    rw [hlhs]
    have hterm : ∀ S : Finset (Fin n),
        multilinCoeff (IntPolyExpr.mul p q) S * monoVal S x =
        ∑ A : Finset (Fin n), ∑ B : Finset (Fin n),
          if A ∪ B = S then (multilinCoeff p A * multilinCoeff q B) * monoVal S x else 0 := by
      intro S
      simp only [multilinCoeff, Finset.sum_mul]
      have h1 : ∀ A ∈ S.powerset,
          (∑ B ∈ S.powerset,
            (if A ∪ B = S then multilinCoeff p A * multilinCoeff q B else 0) * monoVal S x) =
          ∑ B : Finset (Fin n),
            if A ∪ B = S then (multilinCoeff p A * multilinCoeff q B) * monoVal S x else 0 := by
        intro A _
        rw [← Finset.sum_subset (Finset.subset_univ S.powerset)]
        · refine Finset.sum_congr rfl fun B _ => ?_
          split_ifs <;> simp
        · intro B _ hB
          split_ifs with hAB
          · exfalso
            apply hB
            rw [Finset.mem_powerset, ← hAB]
            exact Finset.subset_union_right
          · rfl
      rw [Finset.sum_congr rfl h1]
      rw [← Finset.sum_subset (Finset.subset_univ S.powerset)]
      intro A _ hA
      refine Finset.sum_eq_zero fun B _ => ?_
      split_ifs with hAB
      · exfalso
        apply hA
        rw [Finset.mem_powerset, ← hAB]
        exact Finset.subset_union_left
      · rfl
    simp_rw [hterm]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun A _ => ?_
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun B _ => ?_
    symm
    rw [Finset.sum_eq_single (A ∪ B)]
    · simp
    · intro S _ hne
      split_ifs with h
      · exact False.elim (hne h.symm)
      · rfl
    · intro h; exact False.elim (h (Finset.mem_univ _))

/-- **Monomial Count Bound (`card_subsets_le_deg`):**
The number of subsets `S ⊆ Fin n` of size at most `D` is at most `(n + 1) ^ D`. -/
theorem card_subsets_le_deg (n D : ℕ) :
    ((Finset.univ : Finset (Finset (Fin n))).filter fun S => S.card ≤ D).card ≤ (n + 1) ^ D := by
  induction D with
  | zero =>
    have hset : ((Finset.univ : Finset (Finset (Fin n))).filter fun S => S.card ≤ 0) = {∅} := by
      ext S; simp [Finset.card_eq_zero]
    rw [hset]; simp
  | succ D ih =>
    let prev := (Finset.univ : Finset (Finset (Fin n))).filter fun S => S.card ≤ D
    let cur := (Finset.univ : Finset (Finset (Fin n))).filter fun S => S.card ≤ D + 1
    let step : Option (Fin n) × Finset (Fin n) → Finset (Fin n) := fun p =>
      match p.1 with
      | none => p.2
      | some i => insert i p.2
    have hsurj : cur ⊆ ((Finset.univ : Finset (Option (Fin n))) ×ˢ prev).image step := by
      intro S hS
      simp only [cur, Finset.mem_filter, Finset.mem_univ, true_and] at hS
      rw [Finset.mem_image]
      by_cases hemp : S = ∅
      · refine ⟨(none, ∅), ?_, by simp [step, hemp]⟩
        simp [prev]
      · obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
        refine ⟨(some i, S.erase i), ?_, by simp [step, Finset.insert_erase hi]⟩
        simp only [prev, Finset.mem_product, Finset.mem_univ, Finset.mem_filter, true_and]
        have hcard := Finset.card_erase_of_mem hi
        omega
    calc cur.card
        ≤ (((Finset.univ : Finset (Option (Fin n))) ×ˢ prev).image step).card :=
          Finset.card_le_card hsurj
      _ ≤ ((Finset.univ : Finset (Option (Fin n))) ×ˢ prev).card := Finset.card_image_le
      _ = (Finset.univ : Finset (Option (Fin n))).card * prev.card := Finset.card_product _ _
      _ = (n + 1) * prev.card := by simp [Fintype.card_option]
      _ ≤ (n + 1) * (n + 1) ^ D := Nat.mul_le_mul_left _ ih
      _ = (n + 1) ^ (D + 1) := by rw [pow_succ']

/-- **Sign-Degree / Polynomial-Expansion Bridge (`tarui93_poly_monomial_expansion`):**
Every `IntPolyExpr n` of syntactic degree at most `D` evaluates on `{0, 1}^n` as an exact signed
sum over the `≤ (n + 1) ^ D` multilinear monomials of degree `≤ D`. -/
theorem tarui93_poly_monomial_expansion {n D : ℕ} (p : IntPolyExpr n) (hp : p.totalDeg ≤ D) :
    ((Finset.univ : Finset (Finset (Fin n))).filter fun S => S.card ≤ D).card ≤ (n + 1) ^ D ∧
    ∀ x : Fin n → Bool,
      p.eval (boolPt x) =
        ∑ S ∈ (Finset.univ : Finset (Finset (Fin n))).filter fun S => S.card ≤ D,
          multilinCoeff p S * monoVal S x := by
  refine ⟨card_subsets_le_deg n D, fun x => ?_⟩
  rw [eval_eq_sum_univ_multilinCoeff]
  symm
  refine Finset.sum_subset (Finset.filter_subset _ _) fun S _ hS => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hS
  rw [multilinCoeff_eq_zero_of_deg_lt p S (lt_of_le_of_lt hp hS), zero_mul]

/-- Exact alternating sum over all subsets containing a proper subset `S ⊂ Finset.univ` is `0`. -/
theorem sum_neg_one_pow_supersets_eq_zero {n : ℕ} (S : Finset (Fin n)) (hS : S ≠ Finset.univ) :
    ∑ T ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun T => S ⊆ T),
      (-1 : ℤ) ^ (n - T.card) = 0 := by
  have hne : (Finset.univ \ S).Nonempty := by
    rw [Finset.sdiff_nonempty]
    intro hsub
    exact hS (Finset.eq_univ_iff_forall.mpr fun i => hsub (Finset.mem_univ i))
  obtain ⟨a, ha⟩ := hne
  have haS : a ∉ S := (Finset.mem_sdiff.mp ha).2
  let sup := (Finset.univ : Finset (Finset (Fin n))).filter (fun T => S ⊆ T)
  let withA := sup.filter (fun T => a ∈ T)
  let withoutA := sup.filter (fun T => a ∉ T)
  have hpart : ∑ T ∈ sup, (-1 : ℤ) ^ (n - T.card) =
      (∑ T ∈ withA, (-1 : ℤ) ^ (n - T.card)) + (∑ T ∈ withoutA, (-1 : ℤ) ^ (n - T.card)) := by
    rw [← Finset.sum_filter_add_sum_filter_not sup (fun T => a ∈ T)]
  rw [hpart]
  have hbij : ∑ T ∈ withA, (-1 : ℤ) ^ (n - T.card) =
      ∑ T ∈ withoutA, -((-1 : ℤ) ^ (n - T.card)) := by
    refine Finset.sum_bij (fun T _ => T.erase a) ?_ ?_ ?_ ?_
    · intro T hT
      simp only [withA, withoutA, sup, Finset.mem_filter, Finset.mem_univ, true_and] at hT ⊢
      refine ⟨?_, Finset.notMem_erase a T⟩
      intro x hx
      exact Finset.mem_erase.mpr ⟨fun hxa => haS (hxa ▸ hx), hT.1 hx⟩
    · intro T₁ hT₁ T₂ hT₂ heq
      simp only [withA, Finset.mem_filter] at hT₁ hT₂
      have := congrArg (insert a) heq
      simpa [Finset.insert_erase hT₁.2, Finset.insert_erase hT₂.2] using this
    · intro T hT
      simp only [withA, withoutA, sup, Finset.mem_filter, Finset.mem_univ, true_and] at hT ⊢
      refine ⟨insert a T, ⟨hT.1.trans (Finset.subset_insert a T), Finset.mem_insert_self a T⟩, ?_⟩
      exact Finset.erase_insert hT.2
    · intro T hT
      simp only [withA, Finset.mem_filter] at hT
      have hcard_le : T.card ≤ n := by
        simpa [Fintype.card_fin] using Finset.card_le_univ T
      have hcard_pos : 1 ≤ T.card := Finset.card_pos.mpr ⟨a, hT.2⟩
      have herase : (T.erase a).card = T.card - 1 := Finset.card_erase_of_mem hT.2
      have hexp : n - (T.erase a).card = (n - T.card) + 1 := by omega
      rw [hexp, pow_succ]
      ring
  rw [hbij, Finset.sum_neg_distrib, neg_add_cancel]

/-- **Exact Möbius Inversion for the Top Multilinear Coefficient (`mobius_top_coeff`):**
For any `p : IntPolyExpr n`, the alternating sum of `p` over the hypercube `{0, 1}^n` recovers
`multilinCoeff p Finset.univ` exactly. -/
theorem mobius_top_coeff {n : ℕ} (p : IntPolyExpr n) :
    ∑ T : Finset (Fin n), (-1 : ℤ) ^ (n - T.card) *
        p.eval (boolPt fun i => decide (i ∈ T)) =
      multilinCoeff p Finset.univ := by
  have hev : ∀ T : Finset (Fin n),
      p.eval (boolPt fun i => decide (i ∈ T)) =
        ∑ S : Finset (Fin n), if S ⊆ T then multilinCoeff p S else 0 := by
    intro T
    rw [eval_eq_sum_univ_multilinCoeff]
    refine Finset.sum_congr rfl fun S _ => ?_
    unfold monoVal
    split_ifs with h1 h2 h3
    · ring
    · exact False.elim (h2 fun i hi => of_decide_eq_true (h1 i hi))
    · exact False.elim (h1 fun i hi => decide_eq_true (h3 hi))
    · ring
  simp_rw [hev, Finset.mul_sum]
  rw [Finset.sum_comm]
  rw [Finset.sum_eq_single (Finset.univ : Finset (Fin n))]
  · rw [Finset.sum_eq_single (Finset.univ : Finset (Fin n))]
    · simp
    · intro T _ hne
      have hnsub : ¬ (Finset.univ : Finset (Fin n)) ⊆ T := fun hsub =>
        hne (Finset.eq_univ_iff_forall.mpr fun i => hsub (Finset.mem_univ i))
      simp [hnsub]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  · intro S _ hne
    have hfactor : (∑ T : Finset (Fin n),
        (-1 : ℤ) ^ (n - T.card) * if S ⊆ T then multilinCoeff p S else 0) =
        (∑ T ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun T => S ⊆ T),
          (-1 : ℤ) ^ (n - T.card)) * multilinCoeff p S := by
      rw [Finset.sum_mul, Finset.sum_filter]
      refine Finset.sum_congr rfl fun T _ => ?_
      split_ifs <;> simp
    rw [hfactor, sum_neg_one_pow_supersets_eq_zero S hne, zero_mul]
  · intro h; exact False.elim (h (Finset.mem_univ _))

end PNP.Tarui93AC0CompositionAndExactZeroCore
