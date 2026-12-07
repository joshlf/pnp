/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.PY86Succinct3SATAndGraphNExpCompleteCore

/-!
# Cook–Levin Exponential Tableau Compilation (`PYNTM → Succinct3SAT`)

This module formalizes the Cook–Levin exponential tableau compilation for
Christos H. Papadimitriou and Mihalis Yannakakis (1986),
*"A note on succinct representations of graphs"*, *Information and Control* **71**(3):181–185
(`doi:10.1016/s0019-9958(86)80009-2`):

- Concrete `O_M((m + |x| + 1)^2)`-gate succinct circuit `cookLevinSuccinct3SAT M x m` compiling a
  `2^m × 2^m` 1-tape `PYNTM` computation tableau directly into the `sat3Lang` truth table
  `T[l₀, l₁, l₂]`,
- Well-formedness and polynomial size bound `cookLevinSuccinct3SAT_wf_size`,
- Exact semantic soundness and completeness `cookLevinSuccinct3SAT_iff`:
  `sat3Lang (expandTable (cookLevinSuccinct3SAT M x m)) = true ↔ M.acceptsIn x (2^m - 1)`.

Deterministic tableau compilation (`SuccinctCVP`), the concrete `py86Basis`, and the flagship
completeness and separation theorems follow in `PNP.PY86DetCVPAndCompletenessCore`.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace PNP.PY86CookLevinAndCVPCompletenessCore

open PNP.PY86SuccinctCircuitAndNExpModelCore
open PNP.PY86Succinct3SATAndGraphNExpCompleteCore

/-! ## Section 1: Cook–Levin Exponential Tableau Compilation (`PYNTM → Succinct3SAT`) -/

/-- Number of control states `M.numStates + 1` of a `PYNTM`. -/
def clStates (M : PYNTM) : Nat := M.numStates + 1

/-- Number of primary cell tags (`3` plain tape symbols + `3 * clStates M` head-present tags). -/
def clNumCell (M : PYNTM) : Nat := 3 + 3 * clStates M

/-- Tag code for a plain tape symbol (`a ∈ {0, 1, 2}`). -/
def clTagSym (a : Nat) : Nat := a

/-- Tag code for a head-present cell (`q < clStates M`, `a < 3`). -/
def clTagHead (q a : Nat) : Nat := 3 + 3 * q + a

/-- Tag code for the prefix-OR auxiliary variable `r < clNumCell M`. -/
def clTagPrefOr (M : PYNTM) (r : Nat) : Nat := clNumCell M + r

/-- Tag code for the nondeterministic step-choice variable `(q, a, b)`. -/
def clTagStep (M : PYNTM) (q a : Nat) (b : Bool) : Nat :=
  2 * clNumCell M + 6 * q + 2 * a + if b then 1 else 0

/-- Tag code for `hasHead(t, p)`. -/
def clTagHasHead (M : PYNTM) : Nat := 2 * clNumCell M + 6 * clStates M

/-- Tag code for `nearHead(t, p) = hasHead(t, p - 1) ∨ hasHead(t, p)`. -/
def clTagNearHead (M : PYNTM) : Nat := clTagHasHead M + 1

/-- Tag code for `accHere01(p)` (head at `p` in accept state `1` reading `.blank` or `.b0`). -/
def clTagAcc01 (M : PYNTM) : Nat := clTagHasHead M + 2

/-- Tag code for `accHere(p)` (head at `p` in accept state `1`). -/
def clTagAccHere (M : PYNTM) : Nat := clTagHasHead M + 3

/-- Tag code for `accPrefix(p)` (accepting head occurs at some cell `≤ p` on the final row). -/
def clTagAccPref (M : PYNTM) : Nat := clTagHasHead M + 4

/-- Total number of distinct per-cell tags for `M`. -/
def clNumAll (M : PYNTM) : Nat := clTagHasHead M + 5

/-- Tag bit-width `K` satisfying `clNumAll M < 2 ^ K`. -/
def clTagBits (M : PYNTM) : Nat := Nat.log2 (clNumAll M) + 1

/-- Every valid tag `< clNumAll M` lies strictly below `2 ^ clTagBits M`. -/
theorem clNumAll_lt_pow (M : PYNTM) : clNumAll M < 2 ^ clTagBits M := by
  unfold clTagBits
  exact (Nat.log2_lt (by unfold clNumAll; omega)).mp (Nat.lt_succ_self _)

/-- Positive `(K + 1)`-bit tag-polarity code `2 * g`. -/
def clPos (g : Nat) : Nat := 2 * g

/-- Negated `(K + 1)`-bit tag-polarity code `2 * g + 1`. -/
def clNeg (g : Nat) : Nat := 2 * g + 1

/-- Literal bit-width `w = 2 * m + clTagBits M + 1` for a `2^m × 2^m` tableau. -/
def clLitWidth (M : PYNTM) (m : Nat) : Nat := clTagBits M + 1 + m + m

/-- Flat variable index for `(t, p, g)`. -/
def clVar (M : PYNTM) (m t p g : Nat) : Nat :=
  g + 2 ^ clTagBits M * (p + 2 ^ m * t)

/-- Flat literal index for `(t, p, g, neg)`. -/
def clLit (M : PYNTM) (m t p g : Nat) (neg : Bool) : Nat :=
  (if neg then clNeg g else clPos g) + 2 ^ (clTagBits M + 1) * (p + 2 ^ m * t)

/-- `clLit` lies strictly below `2 ^ clLitWidth M m` whenever `t, p < 2^m` and `g < 2^K`. -/
theorem clLit_lt (M : PYNTM) {m t p g : Nat} (ht : t < 2 ^ m) (hp : p < 2 ^ m)
    (hg : g < 2 ^ clTagBits M) (neg : Bool) :
    clLit M m t p g neg < 2 ^ clLitWidth M m := by
  unfold clLit clLitWidth clPos clNeg
  have hpow : 2 ^ (clTagBits M + 1 + m + m) =
      2 ^ (clTagBits M + 1) * (2 ^ m * 2 ^ m) := by
    rw [Nat.pow_add, Nat.pow_add, Nat.mul_assoc]
  rw [hpow]
  have hgp : (if neg then 2 * g + 1 else 2 * g) < 2 ^ (clTagBits M + 1) := by
    rw [Nat.pow_succ]; cases neg <;> simp <;> omega
  have hpt : p + 2 ^ m * t < 2 ^ m * 2 ^ m := by nlinarith
  have hmul : 2 ^ (clTagBits M + 1) * (p + 2 ^ m * t + 1) ≤
      2 ^ (clTagBits M + 1) * (2 ^ m * 2 ^ m) := Nat.mul_le_mul_left _ hpt
  rw [Nat.mul_add, Nat.mul_one] at hmul
  omega

/-- `evalLitIdx α (clLit M m t p g neg)` evaluates `α (clVar M m t p g)` with polarity `neg`. -/
theorem evalLitIdx_clLit (α : Nat → Bool) (M : PYNTM) (m t p g : Nat) (neg : Bool) :
    evalLitIdx α (clLit M m t p g neg) =
      if neg then !(α (clVar M m t p g)) else α (clVar M m t p g) := by
  unfold evalLitIdx clLit clVar clPos clNeg
  have h2 : 2 ^ (clTagBits M + 1) = 2 * 2 ^ clTagBits M := by rw [Nat.pow_succ, Nat.mul_comm]
  rw [h2, Nat.mul_assoc]
  cases neg
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hm : (2 * g + 2 * (2 ^ clTagBits M * (p + 2 ^ m * t))) % 2 = 0 := by omega
    have hd : (2 * g + 2 * (2 ^ clTagBits M * (p + 2 ^ m * t))) / 2 =
        g + 2 ^ clTagBits M * (p + 2 ^ m * t) := by omega
    simp [hm, hd]
  · simp only [↓reduceIte]
    have hm : (2 * g + 1 + 2 * (2 ^ clTagBits M * (p + 2 ^ m * t))) % 2 = 1 := by omega
    have hd : (2 * g + 1 + 2 * (2 ^ clTagBits M * (p + 2 ^ m * t))) / 2 =
        g + 2 ^ clTagBits M * (p + 2 ^ m * t) := by omega
    simp [hm, hd]

/-- Convert numeric tape symbol `0, 1, 2` back to `TapeSym`. -/
def tapeSymOfNat : Nat → TapeSym
  | 0 => .blank
  | 1 => .b0
  | _ => .b1

/-- Round-trip law `tapeSymOfNat a.toNat = a`. -/
@[simp] theorem tapeSymOfNat_toNat (a : TapeSym) : tapeSymOfNat a.toNat = a := by
  cases a <;> rfl

/-- Numeric range of `TapeSym.toNat`. -/
theorem tapeSym_toNat_lt (a : TapeSym) : a.toNat < 3 := by cases a <;> decide

/-- Round-trip law `(tapeSymOfNat a).toNat = a` for `a < 3`. -/
theorem toNat_tapeSymOfNat {a : Nat} (ha : a < 3) : (tapeSymOfNat a).toNat = a := by
  rcases (show a = 0 ∨ a = 1 ∨ a = 2 by omega) with rfl | rfl | rfl <;> rfl

/-- List of all valid transitions `(q, a, b)` for `q < clStates M`, `a < 3`, `b ∈ [false, true]`. -/
def clAllSteps (M : PYNTM) : List (Nat × Nat × Bool) :=
  (List.range (clStates M)).flatMap fun q =>
    (List.range 3).flatMap fun a => [(q, a, false), (q, a, true)]

/-- Membership characterization for `clAllSteps M`. -/
theorem mem_clAllSteps (M : PYNTM) (q a : Nat) (b : Bool) :
    (q, a, b) ∈ clAllSteps M ↔ q < clStates M ∧ a < 3 := by
  unfold clAllSteps
  simp only [List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
  constructor
  · rintro ⟨q', hq', a', ha', (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)⟩ <;> exact ⟨hq', ha'⟩
  · rintro ⟨hq, ha⟩; exact ⟨q, hq, a, ha, by cases b <;> simp⟩

/-- Same-cell `(gp0, gp1, gp2)` clause triples for `M`: at-most-one cell tag, prefix-OR
at-least-one chain, `hasHead` links, nondeterministic step branching, and `accHere` links. -/
def clSameCellTriples (M : PYNTM) : List (Nat × Nat × Nat) :=
  let nC := clNumCell M
  let atMostOne := (List.range nC).flatMap fun g1 =>
    ((List.range nC).filter fun g2 => decide (g1 < g2)).map fun g2 =>
      (clNeg g1, clNeg g2, clNeg g2)
  let prefBase := [(clNeg (clTagPrefOr M 0), clPos 0, clPos 0)]
  let prefStep := (List.range (nC - 1)).map fun r =>
    (clNeg (clTagPrefOr M (r + 1)), clPos (clTagPrefOr M r), clPos (r + 1))
  let prefTop := [(clPos (clTagPrefOr M (nC - 1)),
    clPos (clTagPrefOr M (nC - 1)), clPos (clTagPrefOr M (nC - 1)))]
  let symNoHead := (List.range 3).map fun a =>
    (clNeg (clTagSym a), clNeg (clTagHasHead M), clNeg (clTagHasHead M))
  let headHasHead := (List.range (clStates M)).flatMap fun q =>
    (List.range 3).map fun a => (clNeg (clTagHead q a), clPos (clTagHasHead M), clPos (clTagHasHead M))
  let headBranch := (List.range (clStates M)).flatMap fun q =>
    (List.range 3).map fun a =>
      (clNeg (clTagHead q a), clPos (clTagStep M q a false), clPos (clTagStep M q a true))
  let accClauses :=
    if 1 < clStates M then
      [(clNeg (clTagAcc01 M), clPos (clTagHead 1 0), clPos (clTagHead 1 1)),
       (clNeg (clTagAccHere M), clPos (clTagAcc01 M), clPos (clTagHead 1 2))]
    else
      [(clNeg (clTagAccHere M), clNeg (clTagAccHere M), clNeg (clTagAccHere M))]
  atMostOne ++ prefBase ++ prefStep ++ prefTop ++ symNoHead ++ headHasHead ++ headBranch ++ accClauses

/-- Vertical same-position `(t, p) → (t + 1, p)` triples (frame rule + stay/right transitions). -/
def clVertSameTriples (M : PYNTM) : List (Nat × Nat × Nat) :=
  let frame := (List.range 3).map fun a =>
    (clNeg (clTagSym a), clPos (clTagHasHead M), clPos (clTagSym a))
  let steps := (clAllSteps M).filterMap fun (q, a, b) =>
    let (q', a', d) := M.trans q (tapeSymOfNat a) b
    match d with
    | .stay => some (clNeg (clTagStep M q a b), clPos (clTagHead q' a'.toNat), clPos (clTagHead q' a'.toNat))
    | .right => some (clNeg (clTagStep M q a b), clPos (clTagSym a'.toNat), clPos (clTagSym a'.toNat))
    | .left => none
  frame ++ steps

/-- Vertical same-position triples for left-moving transitions clamped at `p = 0`. -/
def clVertLeftP0Triples (M : PYNTM) : List (Nat × Nat × Nat) :=
  (clAllSteps M).filterMap fun (q, a, b) =>
    let (q', a', d) := M.trans q (tapeSymOfNat a) b
    match d with
    | .left => some (clNeg (clTagStep M q a b), clPos (clTagHead q' a'.toNat), clPos (clTagHead q' a'.toNat))
    | _ => none

/-- Vertical same-position triples for left-moving transitions leaving `p > 0`. -/
def clVertLeftPosTriples (M : PYNTM) : List (Nat × Nat × Nat) :=
  (clAllSteps M).filterMap fun (q, a, b) =>
    let (_, a', d) := M.trans q (tapeSymOfNat a) b
    match d with
    | .left => some (clNeg (clTagStep M q a b), clPos (clTagSym a'.toNat), clPos (clTagSym a'.toNat))
    | _ => none

/-- Diagonal right-move triples `(t, p) ∧ (t, p + 1) → (t + 1, p + 1)`. -/
def clRightMoveTriples (M : PYNTM) : List (Nat × Nat × Nat) :=
  (clAllSteps M).flatMap fun (q, a, b) =>
    let (q', _, d) := M.trans q (tapeSymOfNat a) b
    match d with
    | .right => (List.range 3).map fun aR =>
        (clNeg (clTagStep M q a b), clNeg (clTagSym aR), clPos (clTagHead q' aR))
    | _ => []

/-- Diagonal non-right triples forbidding spurious head at `(t + 1, p + 1)`. -/
def clRightNoMoveTriples (M : PYNTM) : List (Nat × Nat × Nat) :=
  (clAllSteps M).filterMap fun (q, a, b) =>
    match (M.trans q (tapeSymOfNat a) b).2.2 with
    | .right => none
    | _ => some (clNeg (clTagStep M q a b), clNeg (clTagHasHead M), clNeg (clTagHasHead M))

/-- Diagonal left-move triples `(t, p) ∧ (t, p - 1) → (t + 1, p - 1)`. -/
def clLeftMoveTriples (M : PYNTM) : List (Nat × Nat × Nat) :=
  (clAllSteps M).flatMap fun (q, a, b) =>
    let (q', _, d) := M.trans q (tapeSymOfNat a) b
    match d with
    | .left => (List.range 3).map fun aL =>
        (clNeg (clTagStep M q a b), clNeg (clTagSym aL), clPos (clTagHead q' aL))
    | _ => []

/-- Diagonal non-left triples forbidding spurious head at `(t + 1, p - 1)`. -/
def clLeftNoMoveTriples (M : PYNTM) : List (Nat × Nat × Nat) :=
  (clAllSteps M).filterMap fun (q, a, b) =>
    match (M.trans q (tapeSymOfNat a) b).2.2 with
    | .left => none
    | _ => some (clNeg (clTagStep M q a b), clNeg (clTagHasHead M), clNeg (clTagHasHead M))

/-- Initial non-zero input positions `(p, clPos (clTagSym sym))` for `1 ≤ p < min x.length (2^m)`. -/
def clInitPairs (x : Word) (m : Nat) : List (Nat × Nat) :=
  ((List.range x.length).filter fun p => decide (1 ≤ p ∧ p < 2 ^ m)).map fun p =>
    (p, clPos (clTagSym (TapeSym.ofBool (x.getD p false)).toNat))

/-- Every `(gp0, gp1, gp2)` triple built from tags `< clNumAll M` has all entries `< 2 ^ (K + 1)`. -/
private theorem clPos_lt (M : PYNTM) {g : Nat} (hg : g < clNumAll M) :
    clPos g < 2 ^ (clTagBits M + 1) := by
  have := clNumAll_lt_pow M; unfold clPos; rw [Nat.pow_succ]; omega

/-- Negated tag-polarity code bound `< 2 ^ (clTagBits M + 1)`. -/
private theorem clNeg_lt (M : PYNTM) {g : Nat} (hg : g < clNumAll M) :
    clNeg g < 2 ^ (clTagBits M + 1) := by
  have := clNumAll_lt_pow M; unfold clNeg; rw [Nat.pow_succ]; omega

/-- Helper: `M.trans q a b` returns next state `< clStates M`. -/
private theorem pyntm_trans_state_lt (M : PYNTM) (q : Nat) (a : TapeSym) (b : Bool) :
    (M.trans q a b).1 < clStates M := by
  unfold PYNTM.trans clStates; exact Nat.mod_lt _ (Nat.succ_pos _)

/-- All triples in the 8 Cook–Levin triple tables have coordinates strictly below `2 ^ (K + 1)`. -/
private theorem clTriples_lt (M : PYNTM) :
    let lim := 2 ^ (clTagBits M + 1)
    (∀ t ∈ clSameCellTriples M, t.1 < lim ∧ t.2.1 < lim ∧ t.2.2 < lim) ∧
    (∀ t ∈ clVertSameTriples M, t.1 < lim ∧ t.2.1 < lim ∧ t.2.2 < lim) ∧
    (∀ t ∈ clVertLeftP0Triples M, t.1 < lim ∧ t.2.1 < lim ∧ t.2.2 < lim) ∧
    (∀ t ∈ clVertLeftPosTriples M, t.1 < lim ∧ t.2.1 < lim ∧ t.2.2 < lim) ∧
    (∀ t ∈ clRightMoveTriples M, t.1 < lim ∧ t.2.1 < lim ∧ t.2.2 < lim) ∧
    (∀ t ∈ clRightNoMoveTriples M, t.1 < lim ∧ t.2.1 < lim ∧ t.2.2 < lim) ∧
    (∀ t ∈ clLeftMoveTriples M, t.1 < lim ∧ t.2.1 < lim ∧ t.2.2 < lim) ∧
    (∀ t ∈ clLeftNoMoveTriples M, t.1 < lim ∧ t.2.1 < lim ∧ t.2.2 < lim) := by
  have hS : 1 ≤ clStates M := Nat.succ_pos _
  have hP (g : Nat) (hg : g < clNumAll M) : clPos g < 2 ^ (clTagBits M + 1) := clPos_lt M hg
  have hN (g : Nat) (hg : g < clNumAll M) : clNeg g < 2 ^ (clTagBits M + 1) := clNeg_lt M hg
  have hSym (a : Nat) (ha : a < 3) : clTagSym a < clNumAll M := by
    unfold clTagSym clNumAll clTagHasHead clNumCell; omega
  have hHead (q a : Nat) (hq : q < clStates M) (ha : a < 3) : clTagHead q a < clNumAll M := by
    unfold clTagHead clNumAll clTagHasHead clNumCell; omega
  have hStep (q a : Nat) (b : Bool) (hq : q < clStates M) (ha : a < 3) :
      clTagStep M q a b < clNumAll M := by
    unfold clTagStep clNumAll clTagHasHead clNumCell; cases b <;> simp <;> omega
  have hHH : clTagHasHead M < clNumAll M := by unfold clNumAll; omega
  have hA01 : clTagAcc01 M < clNumAll M := by unfold clTagAcc01 clNumAll; omega
  have hAH : clTagAccHere M < clNumAll M := by unfold clTagAccHere clNumAll; omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t ht; unfold clSameCellTriples at ht
    simp only [List.mem_append, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
      List.mem_cons, List.not_mem_nil, or_false, decide_eq_true_eq] at ht
    rcases ht with (((((((⟨g1, hg1, g2, ⟨hg2, _⟩, rfl⟩ | rfl) | ⟨r, hr, rfl⟩) | rfl) |
      ⟨a, ha, rfl⟩) | ⟨q, hq, a, ha, rfl⟩) | ⟨q, hq, a, ha, rfl⟩) | hacc)
    · exact ⟨hN _ (by unfold clNumAll clTagHasHead clNumCell at *; omega),
        hN _ (by unfold clNumAll clTagHasHead clNumCell at *; omega),
        hN _ (by unfold clNumAll clTagHasHead clNumCell at *; omega)⟩
    · exact ⟨hN _ (by unfold clTagPrefOr clNumAll clTagHasHead clNumCell; omega),
        hP _ (by unfold clNumAll clTagHasHead clNumCell; omega),
        hP _ (by unfold clNumAll clTagHasHead clNumCell; omega)⟩
    · exact ⟨hN _ (by unfold clTagPrefOr clNumAll clTagHasHead clNumCell at *; omega),
        hP _ (by unfold clTagPrefOr clNumAll clTagHasHead clNumCell at *; omega),
        hP _ (by unfold clNumAll clTagHasHead clNumCell at *; omega)⟩
    · exact ⟨hP _ (by unfold clTagPrefOr clNumAll clTagHasHead clNumCell; omega),
        hP _ (by unfold clTagPrefOr clNumAll clTagHasHead clNumCell; omega),
        hP _ (by unfold clTagPrefOr clNumAll clTagHasHead clNumCell; omega)⟩
    · exact ⟨hN _ (hSym a ha), hN _ hHH, hN _ hHH⟩
    · exact ⟨hN _ (hHead q a hq ha), hP _ hHH, hP _ hHH⟩
    · exact ⟨hN _ (hHead q a hq ha), hP _ (hStep q a false hq ha), hP _ (hStep q a true hq ha)⟩
    · split_ifs at hacc with h1
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hacc
        rcases hacc with rfl | rfl
        · exact ⟨hN _ hA01, hP _ (hHead 1 0 h1 (by decide)), hP _ (hHead 1 1 h1 (by decide))⟩
        · exact ⟨hN _ hAH, hP _ hA01, hP _ (hHead 1 2 h1 (by decide))⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hacc
        subst hacc; exact ⟨hN _ hAH, hN _ hAH, hN _ hAH⟩
  · intro t ht; unfold clVertSameTriples at ht
    simp only [List.mem_append, List.mem_map, List.mem_range, List.mem_filterMap] at ht
    rcases ht with ⟨a, ha, rfl⟩ | ⟨⟨q, a, b⟩, hmem, heq⟩
    · exact ⟨hN _ (hSym a ha), hP _ hHH, hP _ (hSym a ha)⟩
    · obtain ⟨hq, ha⟩ := (mem_clAllSteps M q a b).mp hmem
      have hqs := pyntm_trans_state_lt M q (tapeSymOfNat a) b
      cases hd : (M.trans q (tapeSymOfNat a) b).2.2 <;> simp [hd] at heq
      · subst heq
        exact ⟨hN _ (hStep q a b hq ha), hP _ (hHead _ _ hqs (tapeSym_toNat_lt _)),
          hP _ (hHead _ _ hqs (tapeSym_toNat_lt _))⟩
      · subst heq
        exact ⟨hN _ (hStep q a b hq ha), hP _ (hSym _ (tapeSym_toNat_lt _)),
          hP _ (hSym _ (tapeSym_toNat_lt _))⟩
  · intro t ht; unfold clVertLeftP0Triples at ht
    simp only [List.mem_filterMap] at ht; rcases ht with ⟨⟨q, a, b⟩, hmem, heq⟩
    obtain ⟨hq, ha⟩ := (mem_clAllSteps M q a b).mp hmem
    have hqs := pyntm_trans_state_lt M q (tapeSymOfNat a) b
    cases hd : (M.trans q (tapeSymOfNat a) b).2.2 <;> simp [hd] at heq
    subst heq
    exact ⟨hN _ (hStep q a b hq ha), hP _ (hHead _ _ hqs (tapeSym_toNat_lt _)),
      hP _ (hHead _ _ hqs (tapeSym_toNat_lt _))⟩
  · intro t ht; unfold clVertLeftPosTriples at ht
    simp only [List.mem_filterMap] at ht; rcases ht with ⟨⟨q, a, b⟩, hmem, heq⟩
    obtain ⟨hq, ha⟩ := (mem_clAllSteps M q a b).mp hmem
    cases hd : (M.trans q (tapeSymOfNat a) b).2.2 <;> simp [hd] at heq
    subst heq
    exact ⟨hN _ (hStep q a b hq ha), hP _ (hSym _ (tapeSym_toNat_lt _)),
      hP _ (hSym _ (tapeSym_toNat_lt _))⟩
  · intro t ht; unfold clRightMoveTriples at ht
    simp only [List.mem_flatMap] at ht; rcases ht with ⟨⟨q, a, b⟩, hmem, hsub⟩
    obtain ⟨hq, ha⟩ := (mem_clAllSteps M q a b).mp hmem
    have hqs := pyntm_trans_state_lt M q (tapeSymOfNat a) b
    cases hd : (M.trans q (tapeSymOfNat a) b).2.2 <;> simp [hd] at hsub
    rcases hsub with ⟨aR, haR, rfl⟩
    exact ⟨hN _ (hStep q a b hq ha), hN _ (hSym aR haR), hP _ (hHead _ aR hqs haR)⟩
  · intro t ht; unfold clRightNoMoveTriples at ht
    simp only [List.mem_filterMap] at ht; rcases ht with ⟨⟨q, a, b⟩, hmem, heq⟩
    obtain ⟨hq, ha⟩ := (mem_clAllSteps M q a b).mp hmem
    cases hd : (M.trans q (tapeSymOfNat a) b).2.2 <;> simp [hd] at heq
    · subst heq; exact ⟨hN _ (hStep q a b hq ha), hN _ hHH, hN _ hHH⟩
    · subst heq; exact ⟨hN _ (hStep q a b hq ha), hN _ hHH, hN _ hHH⟩
  · intro t ht; unfold clLeftMoveTriples at ht
    simp only [List.mem_flatMap] at ht; rcases ht with ⟨⟨q, a, b⟩, hmem, hsub⟩
    obtain ⟨hq, ha⟩ := (mem_clAllSteps M q a b).mp hmem
    have hqs := pyntm_trans_state_lt M q (tapeSymOfNat a) b
    cases hd : (M.trans q (tapeSymOfNat a) b).2.2 <;> simp [hd] at hsub
    rcases hsub with ⟨aL, haL, rfl⟩
    exact ⟨hN _ (hStep q a b hq ha), hN _ (hSym aL haL), hP _ (hHead _ aL hqs haL)⟩
  · intro t ht; unfold clLeftNoMoveTriples at ht
    simp only [List.mem_filterMap] at ht; rcases ht with ⟨⟨q, a, b⟩, hmem, heq⟩
    obtain ⟨hq, ha⟩ := (mem_clAllSteps M q a b).mp hmem
    cases hd : (M.trans q (tapeSymOfNat a) b).2.2 <;> simp [hd] at heq
    · subst heq; exact ⟨hN _ (hStep q a b hq ha), hN _ hHH, hN _ hHH⟩
    · subst heq; exact ⟨hN _ (hStep q a b hq ha), hN _ hHH, hN _ hHH⟩

/-- Wire slice `((List.range (3 * clLitWidth M m)).drop (base + off)).take len`. -/
def clSlice (M : PYNTM) (m base off len : Nat) : List Nat :=
  ((List.range (3 * clLitWidth M m)).drop (base + off)).take len

private theorem clSlice_length (M : PYNTM) (m base off len : Nat)
    (h : base + off + len ≤ 3 * clLitWidth M m) :
    (clSlice M m base off len).length = len := by
  unfold clSlice; simp; omega

private theorem clSlice_lt (M : PYNTM) (m base off len z : Nat)
    (hz : z ∈ clSlice M m base off len) : z < 3 * clLitWidth M m :=
  List.mem_range.mp (List.mem_of_mem_drop (List.mem_of_mem_take hz))

/-- Helper: `List.replicate m true = bitsOfNat m (2 ^ m - 1)`. -/
theorem replicate_true_eq_bitsOfNat (m : Nat) :
    List.replicate m true = bitsOfNat m (2 ^ m - 1) := by
  induction m with
  | zero => rfl
  | succ m ih =>
      have hpos : 1 ≤ 2 ^ m := Nat.one_le_two_pow
      have hpow : 2 ^ (m + 1) - 1 = 2 * (2 ^ m - 1) + 1 := by rw [Nat.pow_succ]; omega
      rw [List.replicate_succ, bitsOfNat, hpow,
        show (2 * (2 ^ m - 1) + 1) % 2 = 1 by omega,
        show (2 * (2 ^ m - 1) + 1) / 2 = 2 ^ m - 1 by omega, ih]
      rfl

/-- Helper: `List.replicate m false = bitsOfNat m 0`. -/
theorem replicate_false_eq_bitsOfNat (m : Nat) :
    List.replicate m false = bitsOfNat m 0 := by
  induction m with
  | zero => rfl
  | succ m ih => simp [List.replicate_succ, bitsOfNat, ih]

private def clBr1 (M : PYNTM) (m : Nat) : BExpr :=
  let K1 := clTagBits M + 1; let w := clLitWidth M m
  let gp0 := clSlice M m 0 0 K1; let p0 := clSlice M m 0 K1 m; let t0 := clSlice M m 0 (K1 + m) m
  let gp1 := clSlice M m w 0 K1; let p1 := clSlice M m w K1 m; let t1 := clSlice M m w (K1 + m) m
  let gp2 := clSlice M m (2 * w) 0 K1; let p2 := clSlice M m (2 * w) K1 m
  let t2 := clSlice M m (2 * w) (K1 + m) m
  BExpr.andAll [.eqBits t0 t1, .eqBits t1 t2, .eqBits p0 p1, .eqBits p1 p2,
    .tagTriples gp0 gp1 gp2 K1 (clSameCellTriples M)]

private def clBr2a (M : PYNTM) (m : Nat) : BExpr :=
  let K1 := clTagBits M + 1; let w := clLitWidth M m
  let gp0 := clSlice M m 0 0 K1; let p0 := clSlice M m 0 K1 m; let t0 := clSlice M m 0 (K1 + m) m
  let gp1 := clSlice M m w 0 K1; let p1 := clSlice M m w K1 m; let t1 := clSlice M m w (K1 + m) m
  let gp2 := clSlice M m (2 * w) 0 K1; let p2 := clSlice M m (2 * w) K1 m
  let t2 := clSlice M m (2 * w) (K1 + m) m
  BExpr.andAll [.eqBits t0 t1, .eqBits t1 t2, .eqBits p0 p1, .eqBits p1 p2,
    .eqConst p0 (List.replicate m false),
    .tagTriples gp0 gp1 gp2 K1 [(clNeg (clTagNearHead M), clPos (clTagHasHead M),
      clPos (clTagHasHead M))]]

private def clBr2b (M : PYNTM) (m : Nat) : BExpr :=
  let K1 := clTagBits M + 1; let w := clLitWidth M m
  let gp0 := clSlice M m 0 0 K1; let p0 := clSlice M m 0 K1 m; let t0 := clSlice M m 0 (K1 + m) m
  let gp1 := clSlice M m w 0 K1; let p1 := clSlice M m w K1 m; let t1 := clSlice M m w (K1 + m) m
  let gp2 := clSlice M m (2 * w) 0 K1; let p2 := clSlice M m (2 * w) K1 m
  let t2 := clSlice M m (2 * w) (K1 + m) m
  BExpr.andAll [.eqBits t0 t1, .eqBits t1 t2, .eqBits p0 p2, .incEq p1 p0,
    .tagTriples gp0 gp1 gp2 K1 [(clNeg (clTagNearHead M), clPos (clTagHasHead M),
      clPos (clTagHasHead M))]]

private def clBr3a (M : PYNTM) (m : Nat) : BExpr :=
  let K1 := clTagBits M + 1; let w := clLitWidth M m
  let gp0 := clSlice M m 0 0 K1; let p0 := clSlice M m 0 K1 m; let t0 := clSlice M m 0 (K1 + m) m
  let gp1 := clSlice M m w 0 K1; let p1 := clSlice M m w K1 m; let t1 := clSlice M m w (K1 + m) m
  let gp2 := clSlice M m (2 * w) 0 K1; let p2 := clSlice M m (2 * w) K1 m
  let t2 := clSlice M m (2 * w) (K1 + m) m
  BExpr.andAll [.eqBits t1 t2, .incEq t1 t0, .eqBits p0 p1, .incEq p1 p2,
    .tagTriples gp0 gp1 gp2 K1 [(clNeg (clTagHasHead M), clPos (clTagNearHead M),
      clPos (clTagHasHead M))]]

private def clBr3b (M : PYNTM) (m : Nat) : BExpr :=
  let K1 := clTagBits M + 1; let w := clLitWidth M m
  let gp0 := clSlice M m 0 0 K1; let p0 := clSlice M m 0 K1 m; let t0 := clSlice M m 0 (K1 + m) m
  let gp1 := clSlice M m w 0 K1; let p1 := clSlice M m w K1 m; let t1 := clSlice M m w (K1 + m) m
  let gp2 := clSlice M m (2 * w) 0 K1; let p2 := clSlice M m (2 * w) K1 m
  let t2 := clSlice M m (2 * w) (K1 + m) m
  BExpr.andAll [.eqBits t1 t2, .incEq t1 t0, .eqBits p0 p1, .eqBits p1 p2,
    .eqConst p0 (List.replicate m true),
    .tagTriples gp0 gp1 gp2 K1 [(clNeg (clTagHasHead M), clPos (clTagNearHead M),
      clPos (clTagNearHead M))]]

private def clBr4a (M : PYNTM) (m : Nat) : BExpr :=
  let K1 := clTagBits M + 1; let w := clLitWidth M m
  let gp0 := clSlice M m 0 0 K1; let p0 := clSlice M m 0 K1 m; let t0 := clSlice M m 0 (K1 + m) m
  let gp1 := clSlice M m w 0 K1; let p1 := clSlice M m w K1 m; let t1 := clSlice M m w (K1 + m) m
  let gp2 := clSlice M m (2 * w) 0 K1; let p2 := clSlice M m (2 * w) K1 m
  let t2 := clSlice M m (2 * w) (K1 + m) m
  BExpr.andAll [.eqBits t1 t2, .incEq t0 t1, .eqBits p0 p1, .eqBits p1 p2,
    .tagTriples gp0 gp1 gp2 K1 (clVertSameTriples M)]

private def clBr4b (M : PYNTM) (m : Nat) : BExpr :=
  let K1 := clTagBits M + 1; let w := clLitWidth M m
  let gp0 := clSlice M m 0 0 K1; let p0 := clSlice M m 0 K1 m; let t0 := clSlice M m 0 (K1 + m) m
  let gp1 := clSlice M m w 0 K1; let p1 := clSlice M m w K1 m; let t1 := clSlice M m w (K1 + m) m
  let gp2 := clSlice M m (2 * w) 0 K1; let p2 := clSlice M m (2 * w) K1 m
  let t2 := clSlice M m (2 * w) (K1 + m) m
  BExpr.andAll [.eqBits t1 t2, .incEq t0 t1, .eqBits p0 p1, .eqBits p1 p2,
    .eqConst p0 (List.replicate m false), .tagTriples gp0 gp1 gp2 K1 (clVertLeftP0Triples M)]

private def clBr4c (M : PYNTM) (m : Nat) : BExpr :=
  let K1 := clTagBits M + 1; let w := clLitWidth M m
  let gp0 := clSlice M m 0 0 K1; let p0 := clSlice M m 0 K1 m; let t0 := clSlice M m 0 (K1 + m) m
  let gp1 := clSlice M m w 0 K1; let p1 := clSlice M m w K1 m; let t1 := clSlice M m w (K1 + m) m
  let gp2 := clSlice M m (2 * w) 0 K1; let p2 := clSlice M m (2 * w) K1 m
  let t2 := clSlice M m (2 * w) (K1 + m) m
  BExpr.andAll [.eqBits t1 t2, .incEq t0 t1, .eqBits p0 p1, .eqBits p1 p2,
    .not (.eqConst p0 (List.replicate m false)),
    .tagTriples gp0 gp1 gp2 K1 (clVertLeftPosTriples M)]

private def clBr5a (M : PYNTM) (m : Nat) : BExpr :=
  let K1 := clTagBits M + 1; let w := clLitWidth M m
  let gp0 := clSlice M m 0 0 K1; let p0 := clSlice M m 0 K1 m; let t0 := clSlice M m 0 (K1 + m) m
  let gp1 := clSlice M m w 0 K1; let p1 := clSlice M m w K1 m; let t1 := clSlice M m w (K1 + m) m
  let gp2 := clSlice M m (2 * w) 0 K1; let p2 := clSlice M m (2 * w) K1 m
  let t2 := clSlice M m (2 * w) (K1 + m) m
  BExpr.andAll [.eqBits t0 t1, .incEq t0 t2, .eqBits p1 p2, .incEq p0 p1,
    .tagTriples gp0 gp1 gp2 K1 (clRightMoveTriples M)]

private def clBr5b (M : PYNTM) (m : Nat) : BExpr :=
  let K1 := clTagBits M + 1; let w := clLitWidth M m
  let gp0 := clSlice M m 0 0 K1; let p0 := clSlice M m 0 K1 m; let t0 := clSlice M m 0 (K1 + m) m
  let gp1 := clSlice M m w 0 K1; let p1 := clSlice M m w K1 m; let t1 := clSlice M m w (K1 + m) m
  let gp2 := clSlice M m (2 * w) 0 K1; let p2 := clSlice M m (2 * w) K1 m
  let t2 := clSlice M m (2 * w) (K1 + m) m
  BExpr.andAll [.eqBits t1 t2, .incEq t0 t1, .eqBits p1 p2, .incEq p0 p1,
    .tagTriples gp0 gp1 gp2 K1 (clRightNoMoveTriples M)]

private def clBr5c (M : PYNTM) (m : Nat) : BExpr :=
  let K1 := clTagBits M + 1; let w := clLitWidth M m
  let gp0 := clSlice M m 0 0 K1; let p0 := clSlice M m 0 K1 m; let t0 := clSlice M m 0 (K1 + m) m
  let gp1 := clSlice M m w 0 K1; let p1 := clSlice M m w K1 m; let t1 := clSlice M m w (K1 + m) m
  let gp2 := clSlice M m (2 * w) 0 K1; let p2 := clSlice M m (2 * w) K1 m
  let t2 := clSlice M m (2 * w) (K1 + m) m
  BExpr.andAll [.eqBits t0 t1, .incEq t0 t2, .eqBits p1 p2, .incEq p1 p0,
    .tagTriples gp0 gp1 gp2 K1 (clLeftMoveTriples M)]

private def clBr5d (M : PYNTM) (m : Nat) : BExpr :=
  let K1 := clTagBits M + 1; let w := clLitWidth M m
  let gp0 := clSlice M m 0 0 K1; let p0 := clSlice M m 0 K1 m; let t0 := clSlice M m 0 (K1 + m) m
  let gp1 := clSlice M m w 0 K1; let p1 := clSlice M m w K1 m; let t1 := clSlice M m w (K1 + m) m
  let gp2 := clSlice M m (2 * w) 0 K1; let p2 := clSlice M m (2 * w) K1 m
  let t2 := clSlice M m (2 * w) (K1 + m) m
  BExpr.andAll [.eqBits t1 t2, .incEq t0 t1, .eqBits p1 p2, .incEq p1 p0,
    .tagTriples gp0 gp1 gp2 K1 (clLeftNoMoveTriples M)]

private def clBr6a (M : PYNTM) (x : Word) (m : Nat) : BExpr :=
  let K1 := clTagBits M + 1; let w := clLitWidth M m
  let gp0 := clSlice M m 0 0 K1; let p0 := clSlice M m 0 K1 m; let t0 := clSlice M m 0 (K1 + m) m
  let gp1 := clSlice M m w 0 K1; let p1 := clSlice M m w K1 m; let t1 := clSlice M m w (K1 + m) m
  let gp2 := clSlice M m (2 * w) 0 K1; let p2 := clSlice M m (2 * w) K1 m
  let t2 := clSlice M m (2 * w) (K1 + m) m
  let a0 := if 0 < x.length then (TapeSym.ofBool (x.getD 0 false)).toNat else 0
  BExpr.andAll [.eqBits t0 t1, .eqBits t1 t2, .eqConst t0 (List.replicate m false),
    .eqBits p0 p1, .eqBits p1 p2, .eqConst p0 (List.replicate m false),
    .eqBits gp0 gp1, .eqBits gp1 gp2, .eqNat gp0 K1 (clPos (clTagHead 0 a0))]

private def clBr6b (M : PYNTM) (x : Word) (m : Nat) : BExpr :=
  let K1 := clTagBits M + 1; let w := clLitWidth M m
  let gp0 := clSlice M m 0 0 K1; let p0 := clSlice M m 0 K1 m; let t0 := clSlice M m 0 (K1 + m) m
  let gp1 := clSlice M m w 0 K1; let p1 := clSlice M m w K1 m; let t1 := clSlice M m w (K1 + m) m
  let gp2 := clSlice M m (2 * w) 0 K1; let p2 := clSlice M m (2 * w) K1 m
  let t2 := clSlice M m (2 * w) (K1 + m) m
  BExpr.andAll [.eqBits t0 t1, .eqBits t1 t2, .eqConst t0 (List.replicate m false),
    .eqBits p0 p1, .eqBits p1 p2, .eqBits gp0 gp1, .eqBits gp1 gp2,
    .initMatches p0 gp0 m K1 (clInitPairs x m)]

private def clBr6c (M : PYNTM) (x : Word) (m : Nat) : BExpr :=
  let K1 := clTagBits M + 1; let w := clLitWidth M m
  let gp0 := clSlice M m 0 0 K1; let p0 := clSlice M m 0 K1 m; let t0 := clSlice M m 0 (K1 + m) m
  let gp1 := clSlice M m w 0 K1; let p1 := clSlice M m w K1 m; let t1 := clSlice M m w (K1 + m) m
  let gp2 := clSlice M m (2 * w) 0 K1; let p2 := clSlice M m (2 * w) K1 m
  let t2 := clSlice M m (2 * w) (K1 + m) m
  BExpr.andAll [.eqBits t0 t1, .eqBits t1 t2, .eqConst t0 (List.replicate m false),
    .eqBits p0 p1, .eqBits p1 p2, .not (.eqConst p0 (List.replicate m false)),
    .not (.ltConst p0 x.length), .eqBits gp0 gp1, .eqBits gp1 gp2,
    .eqNat gp0 K1 (clPos (clTagSym 0))]

private def clBr7a (M : PYNTM) (m : Nat) : BExpr :=
  let K1 := clTagBits M + 1; let w := clLitWidth M m
  let gp0 := clSlice M m 0 0 K1; let p0 := clSlice M m 0 K1 m; let t0 := clSlice M m 0 (K1 + m) m
  let gp1 := clSlice M m w 0 K1; let p1 := clSlice M m w K1 m; let t1 := clSlice M m w (K1 + m) m
  let gp2 := clSlice M m (2 * w) 0 K1; let p2 := clSlice M m (2 * w) K1 m
  let t2 := clSlice M m (2 * w) (K1 + m) m
  BExpr.andAll [.eqBits t0 t1, .eqBits t1 t2, .eqConst t0 (List.replicate m true),
    .eqBits p0 p1, .eqBits p1 p2, .eqConst p0 (List.replicate m false),
    .tagTriples gp0 gp1 gp2 K1 [(clNeg (clTagAccPref M), clPos (clTagAccHere M),
      clPos (clTagAccHere M))]]

private def clBr7b (M : PYNTM) (m : Nat) : BExpr :=
  let K1 := clTagBits M + 1; let w := clLitWidth M m
  let gp0 := clSlice M m 0 0 K1; let p0 := clSlice M m 0 K1 m; let t0 := clSlice M m 0 (K1 + m) m
  let gp1 := clSlice M m w 0 K1; let p1 := clSlice M m w K1 m; let t1 := clSlice M m w (K1 + m) m
  let gp2 := clSlice M m (2 * w) 0 K1; let p2 := clSlice M m (2 * w) K1 m
  let t2 := clSlice M m (2 * w) (K1 + m) m
  BExpr.andAll [.eqBits t0 t1, .eqBits t1 t2, .eqConst t0 (List.replicate m true),
    .eqBits p0 p2, .incEq p1 p0,
    .tagTriples gp0 gp1 gp2 K1 [(clNeg (clTagAccPref M), clPos (clTagAccPref M),
      clPos (clTagAccHere M))]]

private def clBr7c (M : PYNTM) (m : Nat) : BExpr :=
  let K1 := clTagBits M + 1; let w := clLitWidth M m
  let gp0 := clSlice M m 0 0 K1; let p0 := clSlice M m 0 K1 m; let t0 := clSlice M m 0 (K1 + m) m
  let gp1 := clSlice M m w 0 K1; let p1 := clSlice M m w K1 m; let t1 := clSlice M m w (K1 + m) m
  let gp2 := clSlice M m (2 * w) 0 K1; let p2 := clSlice M m (2 * w) K1 m
  let t2 := clSlice M m (2 * w) (K1 + m) m
  BExpr.andAll [.eqBits t0 t1, .eqBits t1 t2, .eqConst t0 (List.replicate m true),
    .eqBits p0 p1, .eqBits p1 p2, .eqConst p0 (List.replicate m true),
    .tagTriples gp0 gp1 gp2 K1 [(clPos (clTagAccPref M), clPos (clTagAccPref M),
      clPos (clTagAccPref M))]]

/-- The `BExpr` defining the Cook–Levin succinct 3-CNF circuit for `(M, x, m)`. -/
def cookLevinExpr (M : PYNTM) (x : Word) (m : Nat) : BExpr :=
  BExpr.orAll [clBr1 M m, clBr2a M m, clBr2b M m, clBr3a M m, clBr3b M m,
    clBr4a M m, clBr4b M m, clBr4c M m, clBr5a M m, clBr5b M m, clBr5c M m, clBr5d M m,
    clBr6a M x m, clBr6b M x m, clBr6c M x m, clBr7a M m, clBr7b M m, clBr7c M m]

/-- Concrete Cook–Levin succinct 3-SAT circuit compiling `(M, x, m)` into `sat3Lang`. -/
def cookLevinSuccinct3SAT (M : PYNTM) (x : Word) (m : Nat) : SuccCircuit :=
  mkSuccBExpr (3 * clLitWidth M m) (cookLevinExpr M x m)

/-- Machine-dependent constant upper bound factor for the gate count of `cookLevinSuccinct3SAT`. -/
def clSizeConst (M : PYNTM) : Nat :=
  let K1 := clTagBits M + 1
  let tot := (clSameCellTriples M).length + (clVertSameTriples M).length +
    (clVertLeftP0Triples M).length + (clVertLeftPosTriples M).length +
    (clRightMoveTriples M).length + (clRightNoMoveTriples M).length +
    (clLeftMoveTriples M).length + (clLeftNoMoveTriples M).length + 30
  tot * (6 * K1 + 10) + 500 * K1 + 2000

/-- Expected primary cell tag at `(cfg, p)` for a `PYNTM` configuration `cfg`. -/
def clExpectedTag (cfg : TMConfig) (p : Nat) : Nat :=
  if p = cfg.head then clTagHead cfg.state (cfg.tape p).toNat
  else clTagSym (cfg.tape p).toNat

/-- Helper: `M.run x choices t` always maintains `(M.run x choices t).state < clStates M`. -/
theorem pyntm_run_state_lt (M : PYNTM) (x : Word) (choices : Nat → Bool) :
    ∀ t : Nat, (M.run x choices t).state < clStates M
  | 0 => Nat.succ_pos _
  | t + 1 => by
      unfold PYNTM.run PYNTM.runFrom PYNTM.step
      exact pyntm_trans_state_lt M _ _ _

/-- Pure arithmetic specification of the 18 Cook–Levin 3-CNF clause families over decoded
`(t, p, tagPol)` literal fields. -/
def clClauseActive (M : PYNTM) (x : Word) (m t0 p0 g0 t1 p1 g1 t2 p2 g2 : Nat) : Prop :=
  let a0 := if 0 < x.length then (TapeSym.ofBool (x.getD 0 false)).toNat else 0
  let T := 2 ^ m - 1
  (t0 = t1 ∧ t1 = t2 ∧ p0 = p1 ∧ p1 = p2 ∧ (g0, g1, g2) ∈ clSameCellTriples M) ∨
  (t0 = t1 ∧ t1 = t2 ∧ p0 = 0 ∧ p1 = 0 ∧ p2 = 0 ∧
    g0 = clNeg (clTagNearHead M) ∧ g1 = clPos (clTagHasHead M) ∧ g2 = clPos (clTagHasHead M)) ∨
  (t0 = t1 ∧ t1 = t2 ∧ p0 = p2 ∧ p0 = p1 + 1 ∧
    g0 = clNeg (clTagNearHead M) ∧ g1 = clPos (clTagHasHead M) ∧ g2 = clPos (clTagHasHead M)) ∨
  (t1 = t2 ∧ t0 = t1 + 1 ∧ p0 = p1 ∧ p2 = p1 + 1 ∧
    g0 = clNeg (clTagHasHead M) ∧ g1 = clPos (clTagNearHead M) ∧ g2 = clPos (clTagHasHead M)) ∨
  (t1 = t2 ∧ t0 = t1 + 1 ∧ p0 = T ∧ p1 = T ∧ p2 = T ∧
    g0 = clNeg (clTagHasHead M) ∧ g1 = clPos (clTagNearHead M) ∧ g2 = clPos (clTagNearHead M)) ∨
  (t1 = t2 ∧ t1 = t0 + 1 ∧ p0 = p1 ∧ p1 = p2 ∧ (g0, g1, g2) ∈ clVertSameTriples M) ∨
  (t1 = t2 ∧ t1 = t0 + 1 ∧ p0 = 0 ∧ p1 = 0 ∧ p2 = 0 ∧ (g0, g1, g2) ∈ clVertLeftP0Triples M) ∨
  (t1 = t2 ∧ t1 = t0 + 1 ∧ p0 = p1 ∧ p1 = p2 ∧ p0 ≠ 0 ∧ (g0, g1, g2) ∈ clVertLeftPosTriples M) ∨
  (t0 = t1 ∧ t2 = t0 + 1 ∧ p1 = p2 ∧ p1 = p0 + 1 ∧ (g0, g1, g2) ∈ clRightMoveTriples M) ∨
  (t1 = t2 ∧ t1 = t0 + 1 ∧ p1 = p2 ∧ p1 = p0 + 1 ∧ (g0, g1, g2) ∈ clRightNoMoveTriples M) ∨
  (t0 = t1 ∧ t2 = t0 + 1 ∧ p1 = p2 ∧ p0 = p1 + 1 ∧ (g0, g1, g2) ∈ clLeftMoveTriples M) ∨
  (t1 = t2 ∧ t1 = t0 + 1 ∧ p1 = p2 ∧ p0 = p1 + 1 ∧ (g0, g1, g2) ∈ clLeftNoMoveTriples M) ∨
  (t0 = 0 ∧ t1 = 0 ∧ t2 = 0 ∧ p0 = 0 ∧ p1 = 0 ∧ p2 = 0 ∧
    g0 = clPos (clTagHead 0 a0) ∧ g1 = g0 ∧ g2 = g0) ∨
  (t0 = 0 ∧ t1 = 0 ∧ t2 = 0 ∧ p0 = p1 ∧ p1 = p2 ∧ g0 = g1 ∧ g1 = g2 ∧
    (p0, g0) ∈ clInitPairs x m) ∨
  (t0 = 0 ∧ t1 = 0 ∧ t2 = 0 ∧ p0 = p1 ∧ p1 = p2 ∧ p0 ≠ 0 ∧ ¬ (p0 < x.length) ∧
    g0 = clPos (clTagSym 0) ∧ g1 = g0 ∧ g2 = g0) ∨
  (t0 = T ∧ t1 = T ∧ t2 = T ∧ p0 = 0 ∧ p1 = 0 ∧ p2 = 0 ∧
    g0 = clNeg (clTagAccPref M) ∧ g1 = clPos (clTagAccHere M) ∧ g2 = clPos (clTagAccHere M)) ∨
  (t0 = T ∧ t1 = T ∧ t2 = T ∧ p0 = p2 ∧ p0 = p1 + 1 ∧
    g0 = clNeg (clTagAccPref M) ∧ g1 = clPos (clTagAccPref M) ∧ g2 = clPos (clTagAccHere M)) ∨
  (t0 = T ∧ t1 = T ∧ t2 = T ∧ p0 = T ∧ p1 = T ∧ p2 = T ∧
    g0 = clPos (clTagAccPref M) ∧ g1 = clPos (clTagAccPref M) ∧ g2 = clPos (clTagAccPref M))

private theorem clSlice_lens_all (M : PYNTM) (m : Nat) :
    (clSlice M m 0 0 (clTagBits M + 1)).length = clTagBits M + 1 ∧
    (clSlice M m 0 (clTagBits M + 1) m).length = m ∧
    (clSlice M m 0 (clTagBits M + 1 + m) m).length = m ∧
    (clSlice M m (clLitWidth M m) 0 (clTagBits M + 1)).length = clTagBits M + 1 ∧
    (clSlice M m (clLitWidth M m) (clTagBits M + 1) m).length = m ∧
    (clSlice M m (clLitWidth M m) (clTagBits M + 1 + m) m).length = m ∧
    (clSlice M m (2 * clLitWidth M m) 0 (clTagBits M + 1)).length = clTagBits M + 1 ∧
    (clSlice M m (2 * clLitWidth M m) (clTagBits M + 1) m).length = m ∧
    (clSlice M m (2 * clLitWidth M m) (clTagBits M + 1 + m) m).length = m := by
  have hw : clLitWidth M m = clTagBits M + 1 + m + m := rfl
  refine ⟨clSlice_length M m _ _ _ (by omega), clSlice_length M m _ _ _ (by omega),
    clSlice_length M m _ _ _ (by omega), clSlice_length M m _ _ _ (by omega),
    clSlice_length M m _ _ _ (by omega), clSlice_length M m _ _ _ (by omega),
    clSlice_length M m _ _ _ (by omega), clSlice_length M m _ _ _ (by omega),
    clSlice_length M m _ _ _ (by omega)⟩

/-- Validity of `cookLevinExpr M x m` over `3 * clLitWidth M m` input wires. -/
theorem cookLevinExpr_valid (M : PYNTM) (x : Word) (m : Nat) :
    (cookLevinExpr M x m).Valid (3 * clLitWidth M m) := by
  obtain ⟨l0g, l0p, l0t, l1g, l1p, l1t, l2g, l2p, l2t⟩ := clSlice_lens_all M m
  obtain ⟨ht1, ht2, ht3, ht4, ht5, ht6, ht7, ht8⟩ := clTriples_lt M
  have hHH : clTagHasHead M < clNumAll M := by unfold clNumAll; omega
  have hNH : clTagNearHead M < clNumAll M := by unfold clTagNearHead clNumAll; omega
  have hAH : clTagAccHere M < clNumAll M := by unfold clTagAccHere clNumAll; omega
  have hAP : clTagAccPref M < clNumAll M := by unfold clTagAccPref clNumAll; omega
  have hInit : ∀ p ∈ clInitPairs x m, p.1 < 2 ^ m ∧ p.2 < 2 ^ (clTagBits M + 1) := by
    intro p hp; unfold clInitPairs at hp
    simp only [List.mem_map, List.mem_filter, List.mem_range, decide_eq_true_eq] at hp
    rcases hp with ⟨i, ⟨_, _, him⟩, rfl⟩
    refine ⟨him, clPos_lt M ?_⟩
    have := tapeSym_toNat_lt (TapeSym.ofBool (x.getD i false))
    unfold clTagSym clNumAll clTagHasHead clNumCell; omega
  have hlt := clSlice_lt M m
  unfold cookLevinExpr
  simp only [BExpr.valid_orAll_iff, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals (
    simp only [clBr1, clBr2a, clBr2b, clBr3a, clBr3b, clBr4a, clBr4b, clBr4c, clBr5a, clBr5b,
      clBr5c, clBr5d, clBr6a, clBr6b, clBr6c, clBr7a, clBr7b, clBr7c,
      BExpr.valid_andAll_iff, BExpr.valid_eqNat_iff, BExpr.Valid, List.mem_cons,
      List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, List.length_replicate,
      l0g, l0p, l0t, l1g, l1p, l1t, l2g, l2p, l2t, true_and, and_true, and_self]
    repeat (first
      | constructor
      | exact hlt _ _ _
      | exact ht1 | exact ht2 | exact ht3 | exact ht4
      | exact ht5 | exact ht6 | exact ht7 | exact ht8
      | exact hInit
      | exact clPos_lt M hHH | exact clNeg_lt M hHH
      | exact clPos_lt M hNH | exact clNeg_lt M hNH
      | exact clPos_lt M hAH | exact clNeg_lt M hAH
      | exact clPos_lt M hAP | exact clNeg_lt M hAP))

private theorem py86_clGb_andAll : ∀ es : List BExpr,
    (BExpr.andAll es).gateBound = (es.map BExpr.gateBound).sum + es.length + 1
  | [] => rfl
  | e :: es => by simp [BExpr.andAll, BExpr.gateBound, py86_clGb_andAll es]; omega

private theorem py86_clGb_orAll : ∀ es : List BExpr,
    (BExpr.orAll es).gateBound = (es.map BExpr.gateBound).sum + es.length + 1
  | [] => rfl
  | e :: es => by simp [BExpr.orAll, BExpr.gateBound, py86_clGb_orAll es]; omega

/-- Well-formedness and polynomial size bound of `cookLevinSuccinct3SAT M x m`. -/
theorem cookLevinSuccinct3SAT_wf_size (M : PYNTM) (x : Word) (m : Nat) :
    (cookLevinSuccinct3SAT M x m).WellFormed ∧
    (cookLevinSuccinct3SAT M x m).numInputs = 3 * clLitWidth M m ∧
    (cookLevinSuccinct3SAT M x m).size ≤ clSizeConst M * (m + x.length + 1) ^ 2 := by
  obtain ⟨l0g, l0p, l0t, l1g, l1p, l1t, l2g, l2p, l2t⟩ := clSlice_lens_all M m
  obtain ⟨hwf, hni, hsz, _⟩ :=
    mkSuccBExpr_spec (3 * clLitWidth M m) (cookLevinExpr M x m) (cookLevinExpr_valid M x m)
  refine ⟨hwf, hni, ?_⟩
  have hinit_len : (clInitPairs x m).length ≤ x.length := by
    unfold clInitPairs; rw [List.length_map]
    exact Nat.le_trans (List.length_filter_le _ _) (by simp)
  have hbr1 : (clBr1 M m).gateBound ≤
      (clSameCellTriples M).length * (6 * (clTagBits M + 1) + 6) + 24 * m + 30 := by
    unfold clBr1; simp [py86_clGb_andAll, BExpr.gateBound, l0t, l1t, l0p, l1p]; omega
  have hbr2a : (clBr2a M m).gateBound ≤ 6 * (clTagBits M + 1) + 26 * m + 30 := by
    unfold clBr2a; simp [py86_clGb_andAll, BExpr.gateBound, l0t, l1t, l0p, l1p]; omega
  have hbr2b : (clBr2b M m).gateBound ≤ 6 * (clTagBits M + 1) + 30 * m + 30 := by
    unfold clBr2b; simp [py86_clGb_andAll, BExpr.gateBound, l0t, l1t, l0p, l1p]; omega
  have hbr3a : (clBr3a M m).gateBound ≤ 6 * (clTagBits M + 1) + 36 * m + 30 := by
    unfold clBr3a; simp [py86_clGb_andAll, BExpr.gateBound, l0t, l1t, l0p, l1p]; omega
  have hbr3b : (clBr3b M m).gateBound ≤ 6 * (clTagBits M + 1) + 32 * m + 30 := by
    unfold clBr3b; simp [py86_clGb_andAll, BExpr.gateBound, l0t, l1t, l0p, l1p]; omega
  have hbr4a : (clBr4a M m).gateBound ≤
      (clVertSameTriples M).length * (6 * (clTagBits M + 1) + 6) + 30 * m + 30 := by
    unfold clBr4a; simp [py86_clGb_andAll, BExpr.gateBound, l0t, l1t, l0p, l1p]; omega
  have hbr4b : (clBr4b M m).gateBound ≤
      (clVertLeftP0Triples M).length * (6 * (clTagBits M + 1) + 6) + 32 * m + 30 := by
    unfold clBr4b; simp [py86_clGb_andAll, BExpr.gateBound, l0t, l1t, l0p, l1p]; omega
  have hbr4c : (clBr4c M m).gateBound ≤
      (clVertLeftPosTriples M).length * (6 * (clTagBits M + 1) + 6) + 32 * m + 30 := by
    unfold clBr4c; simp [py86_clGb_andAll, BExpr.gateBound, l0t, l1t, l0p, l1p]; omega
  have hbr5a : (clBr5a M m).gateBound ≤
      (clRightMoveTriples M).length * (6 * (clTagBits M + 1) + 6) + 36 * m + 30 := by
    unfold clBr5a; simp [py86_clGb_andAll, BExpr.gateBound, l0t, l1t, l0p, l1p]; omega
  have hbr5b : (clBr5b M m).gateBound ≤
      (clRightNoMoveTriples M).length * (6 * (clTagBits M + 1) + 6) + 36 * m + 30 := by
    unfold clBr5b; simp [py86_clGb_andAll, BExpr.gateBound, l0t, l1t, l0p, l1p]; omega
  have hbr5c : (clBr5c M m).gateBound ≤
      (clLeftMoveTriples M).length * (6 * (clTagBits M + 1) + 6) + 36 * m + 30 := by
    unfold clBr5c; simp [py86_clGb_andAll, BExpr.gateBound, l0t, l1t, l0p, l1p]; omega
  have hbr5d : (clBr5d M m).gateBound ≤
      (clLeftNoMoveTriples M).length * (6 * (clTagBits M + 1) + 6) + 36 * m + 30 := by
    unfold clBr5d; simp [py86_clGb_andAll, BExpr.gateBound, l0t, l1t, l0p, l1p]; omega
  have hbr6a : (clBr6a M x m).gateBound ≤ 14 * (clTagBits M + 1) + 28 * m + 40 := by
    unfold clBr6a
    simp [py86_clGb_andAll, BExpr.gateBound, BExpr.eqNat, l0g, l1g, l0t, l1t, l0p, l1p]; omega
  have hbr6b : (clBr6b M x m).gateBound ≤
      (clInitPairs x m).length * (2 * m + 2 * (clTagBits M + 1) + 4) +
      12 * (clTagBits M + 1) + 26 * m + 40 := by
    unfold clBr6b; simp [py86_clGb_andAll, BExpr.gateBound, l0g, l1g, l0t, l1t, l0p, l1p]; omega
  have hbr6c : (clBr6c M x m).gateBound ≤ 14 * (clTagBits M + 1) + 30 * m + 40 := by
    unfold clBr6c
    simp [py86_clGb_andAll, BExpr.gateBound, BExpr.eqNat, l0g, l1g, l0t, l1t, l0p, l1p]; omega
  have hbr7a : (clBr7a M m).gateBound ≤ 6 * (clTagBits M + 1) + 28 * m + 40 := by
    unfold clBr7a; simp [py86_clGb_andAll, BExpr.gateBound, l0t, l1t, l0p, l1p]; omega
  have hbr7b : (clBr7b M m).gateBound ≤ 6 * (clTagBits M + 1) + 32 * m + 40 := by
    unfold clBr7b; simp [py86_clGb_andAll, BExpr.gateBound, l0t, l1t, l0p, l1p]; omega
  have hbr7c : (clBr7c M m).gateBound ≤ 6 * (clTagBits M + 1) + 28 * m + 40 := by
    unfold clBr7c; simp [py86_clGb_andAll, BExpr.gateBound, l0t, l1t, l0p, l1p]; omega
  set K1 := clTagBits M + 1
  have hmulInit : (clInitPairs x m).length * (2 * m + 2 * K1 + 4) ≤
      x.length * (2 * m + 2 * K1 + 4) := Nat.mul_le_mul_right _ hinit_len
  set L := (clSameCellTriples M).length + (clVertSameTriples M).length +
    (clVertLeftP0Triples M).length + (clVertLeftPosTriples M).length +
    (clRightMoveTriples M).length + (clRightNoMoveTriples M).length +
    (clLeftMoveTriples M).length + (clLeftNoMoveTriples M).length
  have hsumL : L * (6 * K1 + 6) =
      (clSameCellTriples M).length * (6 * K1 + 6) +
      (clVertSameTriples M).length * (6 * K1 + 6) +
      (clVertLeftP0Triples M).length * (6 * K1 + 6) +
      (clVertLeftPosTriples M).length * (6 * K1 + 6) +
      (clRightMoveTriples M).length * (6 * K1 + 6) +
      (clRightNoMoveTriples M).length * (6 * K1 + 6) +
      (clLeftMoveTriples M).length * (6 * K1 + 6) +
      (clLeftNoMoveTriples M).length * (6 * K1 + 6) := by dsimp only [L]; ring
  have hgb : (cookLevinExpr M x m).gateBound ≤
      L * (6 * K1 + 6) + x.length * (2 * m + 2 * K1 + 4) + 560 * m + 90 * K1 + 700 := by
    unfold cookLevinExpr
    rw [py86_clGb_orAll]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.length_cons,
      List.length_nil]
    omega
  set S := (m + x.length + 1) ^ 2
  have hS_sq : S = (m + x.length + 1) * (m + x.length + 1) := Nat.pow_two _
  have h1le : 1 ≤ m + x.length + 1 := by omega
  have hmle : m ≤ m + x.length + 1 := by omega
  have hxle : x.length ≤ m + x.length + 1 := by omega
  have hS1 : 1 ≤ S := by rw [hS_sq]; exact Nat.mul_le_mul h1le h1le
  have hSm : m ≤ S := by rw [hS_sq]; simpa using Nat.mul_le_mul hmle h1le
  have hSx : x.length ≤ S := by rw [hS_sq]; simpa using Nat.mul_le_mul hxle h1le
  have hSxm : x.length * m ≤ S := by rw [hS_sq]; exact Nat.mul_le_mul hxle hmle
  have hL : L * (6 * K1 + 6) ≤ (L + 30) * (6 * K1 + 10) * S := by
    calc L * (6 * K1 + 6) ≤ (L + 30) * (6 * K1 + 10) := Nat.mul_le_mul (by omega) (by omega)
      _ ≤ (L + 30) * (6 * K1 + 10) * S := Nat.le_mul_of_pos_right _ hS1
  have hX : x.length * (2 * m + 2 * K1 + 4) ≤ (2 * K1 + 6) * S := by
    have hx1 : x.length * (2 * m + 2 * K1 + 4) =
        2 * (x.length * m) + (2 * K1 + 4) * x.length := by ring
    rw [hx1]
    have h1 : 2 * (x.length * m) ≤ 2 * S := Nat.mul_le_mul_left 2 hSxm
    have h2 : (2 * K1 + 4) * x.length ≤ (2 * K1 + 4) * S := Nat.mul_le_mul_left _ hSx
    have h3 : 2 * S + (2 * K1 + 4) * S = (2 * K1 + 6) * S := by ring
    omega
  have hRem : 3 * clLitWidth M m + 560 * m + 90 * K1 + 700 ≤ (498 * K1 + 1994) * S := by
    have hw : clLitWidth M m = K1 + m + m := rfl
    rw [hw]
    have h1 : 566 * m ≤ 566 * S := Nat.mul_le_mul_left 566 hSm
    have h2 : (93 * K1 + 700) ≤ (93 * K1 + 700) * S := Nat.le_mul_of_pos_right _ hS1
    have h3 : (93 * K1 + 700 + 566) * S ≤ (498 * K1 + 1994) * S :=
      Nat.mul_le_mul_right S (by omega)
    have h4 : 566 * S + (93 * K1 + 700) * S = (93 * K1 + 700 + 566) * S := by ring
    omega
  have hFinal : 3 * clLitWidth M m + (cookLevinExpr M x m).gateBound ≤ clSizeConst M * S := by
    have hconst : clSizeConst M = (L + 30) * (6 * K1 + 10) + 500 * K1 + 2000 := rfl
    have hdist : ((L + 30) * (6 * K1 + 10) + 500 * K1 + 2000) * S =
        (L + 30) * (6 * K1 + 10) * S + (2 * K1 + 6) * S + (498 * K1 + 1994) * S := by ring
    rw [hconst, hdist]; omega
  exact Nat.le_trans hsz hFinal

private theorem py86_clSlice_eval (M : PYNTM) (m l0 l1 l2 : Nat)
    (h0 : l0 < 2 ^ clLitWidth M m) (h1 : l1 < 2 ^ clLitWidth M m)
    (h2 : l2 < 2 ^ clLitWidth M m) :
    let K1 := clTagBits M + 1; let w := clLitWidth M m
    let val : Nat → Bool := fun z =>
      (bitsOfNat (3 * w) (encodeClauseTriple w l0 l1 l2)).getD z false
    (clSlice M m 0 0 K1).map val = bitsOfNat K1 (l0 % 2 ^ K1) ∧
    (clSlice M m 0 K1 m).map val = bitsOfNat m ((l0 / 2 ^ K1) % 2 ^ m) ∧
    (clSlice M m 0 (K1 + m) m).map val = bitsOfNat m (l0 / 2 ^ (K1 + m)) ∧
    (clSlice M m w 0 K1).map val = bitsOfNat K1 (l1 % 2 ^ K1) ∧
    (clSlice M m w K1 m).map val = bitsOfNat m ((l1 / 2 ^ K1) % 2 ^ m) ∧
    (clSlice M m w (K1 + m) m).map val = bitsOfNat m (l1 / 2 ^ (K1 + m)) ∧
    (clSlice M m (2 * w) 0 K1).map val = bitsOfNat K1 (l2 % 2 ^ K1) ∧
    (clSlice M m (2 * w) K1 m).map val = bitsOfNat m ((l2 / 2 ^ K1) % 2 ^ m) ∧
    (clSlice M m (2 * w) (K1 + m) m).map val = bitsOfNat m (l2 / 2 ^ (K1 + m)) := by
  intro K1 w val
  have hw : w = K1 + m + m := rfl
  have henc := bitsOfNat_encodeClauseTriple h0 h1 h2
  have hsub (slot l : Nat) (hslot : slot < 3)
      (hpart : ((bitsOfNat (3 * w) (encodeClauseTriple w l0 l1 l2)).drop (slot * w)).take w =
        bitsOfNat w l) :
      (clSlice M m (slot * w) 0 K1).map val = bitsOfNat K1 (l % 2 ^ K1) ∧
      (clSlice M m (slot * w) K1 m).map val = bitsOfNat m ((l / 2 ^ K1) % 2 ^ m) ∧
      (clSlice M m (slot * w) (K1 + m) m).map val = bitsOfNat m (l / 2 ^ (K1 + m)) := by
    have hgen (o len : Nat) (hbd : o + len ≤ w) :
        (clSlice M m (slot * w) o len).map val = bitsOfNat len (l / 2 ^ o) := by
      have htot : slot * w + o + len ≤ 3 * w := by
        have hsw : (slot + 1) * w ≤ 3 * w := Nat.mul_le_mul_right w hslot
        rw [Nat.add_mul, Nat.one_mul] at hsw; omega
      have h1' : (clSlice M m (slot * w) o len).map val =
          bitsOfNat len (encodeClauseTriple w l0 l1 l2 / 2 ^ (slot * w + o)) :=
        range_slice_map_bitsOfNat (3 * w) (slot * w + o) len _ htot
      have h2' : ((bitsOfNat (3 * w) (encodeClauseTriple w l0 l1 l2)).drop
          (slot * w + o)).take len =
          bitsOfNat len (encodeClauseTriple w l0 l1 l2 / 2 ^ (slot * w + o)) := by
        rw [bitsOfNat_drop (3 * w) (slot * w + o) _ (by omega),
          bitsOfNat_take (3 * w - (slot * w + o)) len _ (by omega)]
      have h3' : ((bitsOfNat (3 * w) (encodeClauseTriple w l0 l1 l2)).drop
          (slot * w + o)).take len = ((bitsOfNat w l).drop o).take len := by
        rw [← hpart, List.drop_take, List.drop_drop, List.take_take, Nat.min_eq_left (by omega)]
      rw [h1', ← h2', h3', bitsOfNat_drop w o l (by omega),
        bitsOfNat_take (w - o) len _ (by omega)]
    refine ⟨by simpa [bitsOfNat_mod] using hgen 0 K1 (by omega),
      by simpa [bitsOfNat_mod] using hgen K1 m (by omega), hgen (K1 + m) m (by omega)⟩
  have hp0 : ((bitsOfNat (3 * w) (encodeClauseTriple w l0 l1 l2)).drop (0 * w)).take w =
      bitsOfNat w l0 := by
    rw [Nat.zero_mul, List.drop_zero, henc, List.append_assoc, List.take_left' (by simp [w])]
  have hp1 : ((bitsOfNat (3 * w) (encodeClauseTriple w l0 l1 l2)).drop (1 * w)).take w =
      bitsOfNat w l1 := by
    rw [Nat.one_mul, henc, List.append_assoc, List.drop_left' (by simp [w]),
      List.take_left' (by simp [w])]
  have hp2 : ((bitsOfNat (3 * w) (encodeClauseTriple w l0 l1 l2)).drop (2 * w)).take w =
      bitsOfNat w l2 := by
    rw [henc, List.drop_left' (by simp [w]; omega), List.take_of_length_le (by simp [w])]
  obtain ⟨a0, b0, c0⟩ := hsub 0 l0 (by decide) hp0
  obtain ⟨a1, b1, c1⟩ := hsub 1 l1 (by decide) hp1
  obtain ⟨a2, b2, c2⟩ := hsub 2 l2 (by decide) hp2
  simp only [Nat.zero_mul, Nat.one_mul] at a0 b0 c0 a1 b1 c1
  exact ⟨a0, b0, c0, a1, b1, c1, a2, b2, c2⟩

private theorem py86_bitsOfNat_eq_iff {L a b : Nat} (ha : a < 2 ^ L) (hb : b < 2 ^ L) :
    bitsOfNat L a = bitsOfNat L b ↔ a = b :=
  ⟨fun h => by
    have := congrArg natOfBits h
    rwa [natOfBits_bitsOfNat_of_lt ha, natOfBits_bitsOfNat_of_lt hb] at this,
   fun h => h ▸ rfl⟩

/-- Exact arithmetic bridge: `(cookLevinExpr M x m).eval` on the encoded triple `(l0, l1, l2)`
equals `true` iff `clClauseActive` holds on the decoded `(t, p, tagPol)` fields. -/
theorem cookLevinExpr_eval_iff (M : PYNTM) (x : Word) (m l0 l1 l2 : Nat)
    (h0 : l0 < 2 ^ clLitWidth M m) (h1 : l1 < 2 ^ clLitWidth M m)
    (h2 : l2 < 2 ^ clLitWidth M m) :
    let K1 := clTagBits M + 1; let w := clLitWidth M m
    (cookLevinExpr M x m).eval (fun z =>
      (bitsOfNat (3 * w) (encodeClauseTriple w l0 l1 l2)).getD z false) = true ↔
    clClauseActive M x m
      (l0 / 2 ^ (K1 + m)) ((l0 / 2 ^ K1) % 2 ^ m) (l0 % 2 ^ K1)
      (l1 / 2 ^ (K1 + m)) ((l1 / 2 ^ K1) % 2 ^ m) (l1 % 2 ^ K1)
      (l2 / 2 ^ (K1 + m)) ((l2 / 2 ^ K1) % 2 ^ m) (l2 % 2 ^ K1) := by
  intro K1 w
  obtain ⟨s0g, s0p, s0t, s1g, s1p, s1t, s2g, s2p, s2t⟩ := py86_clSlice_eval M m l0 l1 l2 h0 h1 h2
  set g0 := l0 % 2 ^ K1; set p0 := (l0 / 2 ^ K1) % 2 ^ m; set t0 := l0 / 2 ^ (K1 + m)
  set g1 := l1 % 2 ^ K1; set p1 := (l1 / 2 ^ K1) % 2 ^ m; set t1 := l1 / 2 ^ (K1 + m)
  set g2 := l2 % 2 ^ K1; set p2 := (l2 / 2 ^ K1) % 2 ^ m; set t2 := l2 / 2 ^ (K1 + m)
  have hg0 : g0 < 2 ^ (clTagBits M + 1) := Nat.mod_lt _ (Nat.two_pow_pos _)
  have hg1 : g1 < 2 ^ (clTagBits M + 1) := Nat.mod_lt _ (Nat.two_pow_pos _)
  have hg2 : g2 < 2 ^ (clTagBits M + 1) := Nat.mod_lt _ (Nat.two_pow_pos _)
  have hp0 : p0 < 2 ^ m := Nat.mod_lt _ (Nat.two_pow_pos m)
  have hp1 : p1 < 2 ^ m := Nat.mod_lt _ (Nat.two_pow_pos m)
  have hp2 : p2 < 2 ^ m := Nat.mod_lt _ (Nat.two_pow_pos m)
  have hpowW : m + (K1 + m) = clLitWidth M m := by dsimp only [K1, clLitWidth]; omega
  have ht0 : t0 < 2 ^ m := by
    dsimp only [t0]; rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add, hpowW]; exact h0
  have ht1 : t1 < 2 ^ m := by
    dsimp only [t1]; rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add, hpowW]; exact h1
  have ht2 : t2 < 2 ^ m := by
    dsimp only [t2]; rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add, hpowW]; exact h2
  have h2m0 : 0 < 2 ^ m := Nat.two_pow_pos m
  have h2mT : 2 ^ m - 1 < 2 ^ m := by omega
  have ha0Lt : clPos (clTagHead 0
      (if 0 < x.length then (TapeSym.ofBool (x.getD 0 false)).toNat else 0)) <
      2 ^ (clTagBits M + 1) := by
    apply clPos_lt M; unfold clTagHead clNumAll clTagHasHead clNumCell
    split_ifs
    · have := tapeSym_toNat_lt (TapeSym.ofBool (x.getD 0 false)); omega
    · omega
  have hsym0Lt : clPos (clTagSym 0) < 2 ^ (clTagBits M + 1) := by
    apply clPos_lt M; unfold clTagSym clNumAll clTagHasHead clNumCell; omega
  set val : Nat → Bool := fun z =>
    (bitsOfNat (3 * w) (encodeClauseTriple w l0 l1 l2)).getD z false
  have hEqT01 : (bitsOfNat m t0 = bitsOfNat m t1) ↔ t0 = t1 := py86_bitsOfNat_eq_iff ht0 ht1
  have hEqT12 : (bitsOfNat m t1 = bitsOfNat m t2) ↔ t1 = t2 := py86_bitsOfNat_eq_iff ht1 ht2
  have hEqP01 : (bitsOfNat m p0 = bitsOfNat m p1) ↔ p0 = p1 := py86_bitsOfNat_eq_iff hp0 hp1
  have hEqP12 : (bitsOfNat m p1 = bitsOfNat m p2) ↔ p1 = p2 := py86_bitsOfNat_eq_iff hp1 hp2
  have hEqP02 : (bitsOfNat m p0 = bitsOfNat m p2) ↔ p0 = p2 := py86_bitsOfNat_eq_iff hp0 hp2
  have hEqG01 : (bitsOfNat (clTagBits M + 1) g0 = bitsOfNat (clTagBits M + 1) g1) ↔ g0 = g1 :=
    py86_bitsOfNat_eq_iff hg0 hg1
  have hEqG12 : (bitsOfNat (clTagBits M + 1) g1 = bitsOfNat (clTagBits M + 1) g2) ↔ g1 = g2 :=
    py86_bitsOfNat_eq_iff hg1 hg2
  have hEqP0z : (bitsOfNat m p0 = bitsOfNat m 0) ↔ p0 = 0 := py86_bitsOfNat_eq_iff hp0 h2m0
  have hEqT0z : (bitsOfNat m t0 = bitsOfNat m 0) ↔ t0 = 0 := py86_bitsOfNat_eq_iff ht0 h2m0
  have hEqP0T : (bitsOfNat m p0 = bitsOfNat m (2 ^ m - 1)) ↔ p0 = 2 ^ m - 1 :=
    py86_bitsOfNat_eq_iff hp0 h2mT
  have hEqT0T : (bitsOfNat m t0 = bitsOfNat m (2 ^ m - 1)) ↔ t0 = 2 ^ m - 1 :=
    py86_bitsOfNat_eq_iff ht0 h2mT
  have hEqG0a0 : (bitsOfNat (clTagBits M + 1) g0 = bitsOfNat (clTagBits M + 1) (clPos (clTagHead 0
      (if 0 < x.length then (TapeSym.ofBool (x.getD 0 false)).toNat else 0)))) ↔
      g0 = clPos (clTagHead 0
        (if 0 < x.length then (TapeSym.ofBool (x.getD 0 false)).toNat else 0)) :=
    py86_bitsOfNat_eq_iff hg0 ha0Lt
  have hEqG0s0 : (bitsOfNat (clTagBits M + 1) g0 = bitsOfNat (clTagBits M + 1) (clPos (clTagSym 0))) ↔
      g0 = clPos (clTagSym 0) := py86_bitsOfNat_eq_iff hg0 hsym0Lt
  have hTrip (ts : List (Nat × Nat × Nat)) :
      (ts.any fun t => (g0 == t.1) && (g1 == t.2.1) && (g2 == t.2.2)) = true ↔
        (g0, g1, g2) ∈ ts := by
    simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq]
    exact ⟨fun ⟨⟨a, b, c⟩, hm, ⟨h1, h2⟩, h3⟩ => by subst h1; subst h2; subst h3; exact hm,
      fun hm => ⟨(g0, g1, g2), hm, ⟨rfl, rfl⟩, rfl⟩⟩
  have hPairs (ps : List (Nat × Nat)) :
      (ps.any fun p => (p0 == p.1) && (g0 == p.2)) = true ↔ (p0, g0) ∈ ps := by
    simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq]
    exact ⟨fun ⟨⟨a, b⟩, hm, h1, h2⟩ => by subst h1; subst h2; exact hm,
      fun hm => ⟨(p0, g0), hm, rfl, rfl⟩⟩
  have hb1 : (clBr1 M m).eval val = true ↔
      t0 = t1 ∧ t1 = t2 ∧ p0 = p1 ∧ p1 = p2 ∧ (g0, g1, g2) ∈ clSameCellTriples M := by
    unfold clBr1
    simp only [BExpr.eval_andAll, List.all_cons, List.all_nil, Bool.and_true, BExpr.eval,
      s0g, s0p, s0t, s1g, s1p, s1t, s2g, s2p, s2t, Bool.and_eq_true, decide_eq_true_eq,
      hEqT01, hEqT12, hEqP01, hEqP12, natOfBits_bitsOfNat_of_lt hg0,
      natOfBits_bitsOfNat_of_lt hg1, natOfBits_bitsOfNat_of_lt hg2, hTrip]
  have hb2a : (clBr2a M m).eval val = true ↔
      t0 = t1 ∧ t1 = t2 ∧ p0 = 0 ∧ p1 = 0 ∧ p2 = 0 ∧
      g0 = clNeg (clTagNearHead M) ∧ g1 = clPos (clTagHasHead M) ∧ g2 = clPos (clTagHasHead M) := by
    unfold clBr2a
    simp only [BExpr.eval_andAll, List.all_cons, List.all_nil, Bool.and_true, BExpr.eval,
      s0g, s0p, s0t, s1g, s1p, s1t, s2g, s2p, s2t, replicate_false_eq_bitsOfNat,
      Bool.and_eq_true, decide_eq_true_eq, hEqT01, hEqT12, hEqP01, hEqP12, hEqP0z,
      natOfBits_bitsOfNat_of_lt hg0, natOfBits_bitsOfNat_of_lt hg1, natOfBits_bitsOfNat_of_lt hg2,
      List.any_cons, List.any_nil, Bool.or_false, beq_iff_eq]
    constructor
    · rintro ⟨h1, h2, h3, h4, h5, ⟨h6, h7⟩, h8⟩; exact ⟨h1, h2, h5, by omega, by omega, h6, h7, h8⟩
    · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩; exact ⟨h1, h2, by omega, by omega, h3, ⟨h6, h7⟩, h8⟩
  have hb2b : (clBr2b M m).eval val = true ↔
      t0 = t1 ∧ t1 = t2 ∧ p0 = p2 ∧ p0 = p1 + 1 ∧
      g0 = clNeg (clTagNearHead M) ∧ g1 = clPos (clTagHasHead M) ∧ g2 = clPos (clTagHasHead M) := by
    unfold clBr2b
    simp only [BExpr.eval_andAll, List.all_cons, List.all_nil, Bool.and_true, BExpr.eval,
      s0g, s0p, s0t, s1g, s1p, s1t, s2g, s2p, s2t, Bool.and_eq_true, decide_eq_true_eq,
      hEqT01, hEqT12, hEqP02, natOfBits_bitsOfNat_of_lt hp0, natOfBits_bitsOfNat_of_lt hp1,
      natOfBits_bitsOfNat_of_lt hg0, natOfBits_bitsOfNat_of_lt hg1, natOfBits_bitsOfNat_of_lt hg2,
      List.any_cons, List.any_nil, Bool.or_false, beq_iff_eq]
    constructor
    · rintro ⟨h1, h2, h3, h4, ⟨h5, h6⟩, h7⟩; exact ⟨h1, h2, h3, h4, h5, h6, h7⟩
    · rintro ⟨h1, h2, h3, h4, h5, h6, h7⟩; exact ⟨h1, h2, h3, h4, ⟨h5, h6⟩, h7⟩
  have hb3a : (clBr3a M m).eval val = true ↔
      t1 = t2 ∧ t0 = t1 + 1 ∧ p0 = p1 ∧ p2 = p1 + 1 ∧
      g0 = clNeg (clTagHasHead M) ∧ g1 = clPos (clTagNearHead M) ∧ g2 = clPos (clTagHasHead M) := by
    unfold clBr3a
    simp only [BExpr.eval_andAll, List.all_cons, List.all_nil, Bool.and_true, BExpr.eval,
      s0g, s0p, s0t, s1g, s1p, s1t, s2g, s2p, s2t, Bool.and_eq_true, decide_eq_true_eq,
      hEqT12, hEqP01, natOfBits_bitsOfNat_of_lt ht0, natOfBits_bitsOfNat_of_lt ht1,
      natOfBits_bitsOfNat_of_lt hp1, natOfBits_bitsOfNat_of_lt hp2,
      natOfBits_bitsOfNat_of_lt hg0, natOfBits_bitsOfNat_of_lt hg1, natOfBits_bitsOfNat_of_lt hg2,
      List.any_cons, List.any_nil, Bool.or_false, beq_iff_eq]
    constructor
    · rintro ⟨h1, h2, h3, h4, ⟨h5, h6⟩, h7⟩; exact ⟨h1, h2, h3, h4, h5, h6, h7⟩
    · rintro ⟨h1, h2, h3, h4, h5, h6, h7⟩; exact ⟨h1, h2, h3, h4, ⟨h5, h6⟩, h7⟩
  have hb3b : (clBr3b M m).eval val = true ↔
      t1 = t2 ∧ t0 = t1 + 1 ∧ p0 = 2 ^ m - 1 ∧ p1 = 2 ^ m - 1 ∧ p2 = 2 ^ m - 1 ∧
      g0 = clNeg (clTagHasHead M) ∧ g1 = clPos (clTagNearHead M) ∧
      g2 = clPos (clTagNearHead M) := by
    unfold clBr3b
    simp only [BExpr.eval_andAll, List.all_cons, List.all_nil, Bool.and_true, BExpr.eval,
      s0g, s0p, s0t, s1g, s1p, s1t, s2g, s2p, s2t, replicate_true_eq_bitsOfNat,
      Bool.and_eq_true, decide_eq_true_eq, hEqT12, hEqP01, hEqP12, hEqP0T,
      natOfBits_bitsOfNat_of_lt ht0, natOfBits_bitsOfNat_of_lt ht1,
      natOfBits_bitsOfNat_of_lt hg0, natOfBits_bitsOfNat_of_lt hg1, natOfBits_bitsOfNat_of_lt hg2,
      List.any_cons, List.any_nil, Bool.or_false, beq_iff_eq]
    constructor
    · rintro ⟨h1, h2, h3, h4, h5, ⟨h6, h7⟩, h8⟩; exact ⟨h1, h2, h5, by omega, by omega, h6, h7, h8⟩
    · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩; exact ⟨h1, h2, by omega, by omega, h3, ⟨h6, h7⟩, h8⟩
  have hb4a : (clBr4a M m).eval val = true ↔
      t1 = t2 ∧ t1 = t0 + 1 ∧ p0 = p1 ∧ p1 = p2 ∧ (g0, g1, g2) ∈ clVertSameTriples M := by
    unfold clBr4a
    simp only [BExpr.eval_andAll, List.all_cons, List.all_nil, Bool.and_true, BExpr.eval,
      s0g, s0p, s0t, s1g, s1p, s1t, s2g, s2p, s2t, Bool.and_eq_true, decide_eq_true_eq,
      hEqT12, hEqP01, hEqP12, natOfBits_bitsOfNat_of_lt ht0, natOfBits_bitsOfNat_of_lt ht1,
      natOfBits_bitsOfNat_of_lt hg0, natOfBits_bitsOfNat_of_lt hg1, natOfBits_bitsOfNat_of_lt hg2,
      hTrip]
  have hb4b : (clBr4b M m).eval val = true ↔
      t1 = t2 ∧ t1 = t0 + 1 ∧ p0 = 0 ∧ p1 = 0 ∧ p2 = 0 ∧
      (g0, g1, g2) ∈ clVertLeftP0Triples M := by
    unfold clBr4b
    simp only [BExpr.eval_andAll, List.all_cons, List.all_nil, Bool.and_true, BExpr.eval,
      s0g, s0p, s0t, s1g, s1p, s1t, s2g, s2p, s2t, replicate_false_eq_bitsOfNat,
      Bool.and_eq_true, decide_eq_true_eq, hEqT12, hEqP01, hEqP12, hEqP0z,
      natOfBits_bitsOfNat_of_lt ht0, natOfBits_bitsOfNat_of_lt ht1,
      natOfBits_bitsOfNat_of_lt hg0, natOfBits_bitsOfNat_of_lt hg1, natOfBits_bitsOfNat_of_lt hg2,
      hTrip]
    constructor <;> (rintro ⟨a, b, c, d, e, f⟩; refine ⟨a, b, ?_, ?_, ?_, f⟩ <;> omega)
  have hb4c : (clBr4c M m).eval val = true ↔
      t1 = t2 ∧ t1 = t0 + 1 ∧ p0 = p1 ∧ p1 = p2 ∧ p0 ≠ 0 ∧
      (g0, g1, g2) ∈ clVertLeftPosTriples M := by
    unfold clBr4c
    simp only [BExpr.eval_andAll, List.all_cons, List.all_nil, Bool.and_true, BExpr.eval,
      s0g, s0p, s0t, s1g, s1p, s1t, s2g, s2p, s2t, replicate_false_eq_bitsOfNat,
      Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not,
      hEqT12, hEqP01, hEqP12, hEqP0z, natOfBits_bitsOfNat_of_lt ht0, natOfBits_bitsOfNat_of_lt ht1,
      natOfBits_bitsOfNat_of_lt hg0, natOfBits_bitsOfNat_of_lt hg1, natOfBits_bitsOfNat_of_lt hg2,
      hTrip]
  have hb5a : (clBr5a M m).eval val = true ↔
      t0 = t1 ∧ t2 = t0 + 1 ∧ p1 = p2 ∧ p1 = p0 + 1 ∧ (g0, g1, g2) ∈ clRightMoveTriples M := by
    unfold clBr5a
    simp only [BExpr.eval_andAll, List.all_cons, List.all_nil, Bool.and_true, BExpr.eval,
      s0g, s0p, s0t, s1g, s1p, s1t, s2g, s2p, s2t, Bool.and_eq_true, decide_eq_true_eq,
      hEqT01, hEqP12, natOfBits_bitsOfNat_of_lt ht0, natOfBits_bitsOfNat_of_lt ht2,
      natOfBits_bitsOfNat_of_lt hp0, natOfBits_bitsOfNat_of_lt hp1,
      natOfBits_bitsOfNat_of_lt hg0, natOfBits_bitsOfNat_of_lt hg1, natOfBits_bitsOfNat_of_lt hg2,
      hTrip]
  have hb5b : (clBr5b M m).eval val = true ↔
      t1 = t2 ∧ t1 = t0 + 1 ∧ p1 = p2 ∧ p1 = p0 + 1 ∧ (g0, g1, g2) ∈ clRightNoMoveTriples M := by
    unfold clBr5b
    simp only [BExpr.eval_andAll, List.all_cons, List.all_nil, Bool.and_true, BExpr.eval,
      s0g, s0p, s0t, s1g, s1p, s1t, s2g, s2p, s2t, Bool.and_eq_true, decide_eq_true_eq,
      hEqT12, hEqP12, natOfBits_bitsOfNat_of_lt ht0, natOfBits_bitsOfNat_of_lt ht1,
      natOfBits_bitsOfNat_of_lt hp0, natOfBits_bitsOfNat_of_lt hp1,
      natOfBits_bitsOfNat_of_lt hg0, natOfBits_bitsOfNat_of_lt hg1, natOfBits_bitsOfNat_of_lt hg2,
      hTrip]
  have hb5c : (clBr5c M m).eval val = true ↔
      t0 = t1 ∧ t2 = t0 + 1 ∧ p1 = p2 ∧ p0 = p1 + 1 ∧ (g0, g1, g2) ∈ clLeftMoveTriples M := by
    unfold clBr5c
    simp only [BExpr.eval_andAll, List.all_cons, List.all_nil, Bool.and_true, BExpr.eval,
      s0g, s0p, s0t, s1g, s1p, s1t, s2g, s2p, s2t, Bool.and_eq_true, decide_eq_true_eq,
      hEqT01, hEqP12, natOfBits_bitsOfNat_of_lt ht0, natOfBits_bitsOfNat_of_lt ht2,
      natOfBits_bitsOfNat_of_lt hp0, natOfBits_bitsOfNat_of_lt hp1,
      natOfBits_bitsOfNat_of_lt hg0, natOfBits_bitsOfNat_of_lt hg1, natOfBits_bitsOfNat_of_lt hg2,
      hTrip]
  have hb5d : (clBr5d M m).eval val = true ↔
      t1 = t2 ∧ t1 = t0 + 1 ∧ p1 = p2 ∧ p0 = p1 + 1 ∧ (g0, g1, g2) ∈ clLeftNoMoveTriples M := by
    unfold clBr5d
    simp only [BExpr.eval_andAll, List.all_cons, List.all_nil, Bool.and_true, BExpr.eval,
      s0g, s0p, s0t, s1g, s1p, s1t, s2g, s2p, s2t, Bool.and_eq_true, decide_eq_true_eq,
      hEqT12, hEqP12, natOfBits_bitsOfNat_of_lt ht0, natOfBits_bitsOfNat_of_lt ht1,
      natOfBits_bitsOfNat_of_lt hp0, natOfBits_bitsOfNat_of_lt hp1,
      natOfBits_bitsOfNat_of_lt hg0, natOfBits_bitsOfNat_of_lt hg1, natOfBits_bitsOfNat_of_lt hg2,
      hTrip]
  have hb6a : (clBr6a M x m).eval val = true ↔
      t0 = 0 ∧ t1 = 0 ∧ t2 = 0 ∧ p0 = 0 ∧ p1 = 0 ∧ p2 = 0 ∧
      g0 = clPos (clTagHead 0
        (if 0 < x.length then (TapeSym.ofBool (x.getD 0 false)).toNat else 0)) ∧
      g1 = g0 ∧ g2 = g0 := by
    unfold clBr6a
    simp only [BExpr.eval_andAll, List.all_cons, List.all_nil, Bool.and_true, BExpr.eval,
      BExpr.eqNat, s0g, s0p, s0t, s1g, s1p, s1t, s2g, s2p, s2t, replicate_false_eq_bitsOfNat,
      Bool.and_eq_true, decide_eq_true_eq, hEqT01, hEqT12, hEqT0z, hEqP01, hEqP12, hEqP0z,
      hEqG01, hEqG12, hEqG0a0]
    constructor
    · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
      exact ⟨h3, by omega, by omega, h6, by omega, by omega, h9, by omega, by omega⟩
    · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
      exact ⟨by omega, by omega, h1, by omega, by omega, h4, by omega, by omega, h7⟩
  have hb6b : (clBr6b M x m).eval val = true ↔
      t0 = 0 ∧ t1 = 0 ∧ t2 = 0 ∧ p0 = p1 ∧ p1 = p2 ∧ g0 = g1 ∧ g1 = g2 ∧
      (p0, g0) ∈ clInitPairs x m := by
    unfold clBr6b
    simp only [BExpr.eval_andAll, List.all_cons, List.all_nil, Bool.and_true, BExpr.eval,
      s0g, s0p, s0t, s1g, s1p, s1t, s2g, s2p, s2t, replicate_false_eq_bitsOfNat,
      Bool.and_eq_true, decide_eq_true_eq, hEqT01, hEqT12, hEqT0z, hEqP01, hEqP12, hEqG01, hEqG12,
      natOfBits_bitsOfNat_of_lt hp0, natOfBits_bitsOfNat_of_lt hg0, hPairs]
    constructor <;> (rintro ⟨a, b, c, d, e, f, g, h⟩; refine ⟨?_, ?_, ?_, d, e, f, g, h⟩ <;> omega)
  have hb6c : (clBr6c M x m).eval val = true ↔
      t0 = 0 ∧ t1 = 0 ∧ t2 = 0 ∧ p0 = p1 ∧ p1 = p2 ∧ p0 ≠ 0 ∧ ¬ (p0 < x.length) ∧
      g0 = clPos (clTagSym 0) ∧ g1 = g0 ∧ g2 = g0 := by
    unfold clBr6c
    simp only [BExpr.eval_andAll, List.all_cons, List.all_nil, Bool.and_true, BExpr.eval,
      BExpr.eqNat, s0g, s0p, s0t, s1g, s1p, s1t, s2g, s2p, s2t, replicate_false_eq_bitsOfNat,
      Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not,
      hEqT01, hEqT12, hEqT0z, hEqP01, hEqP12, hEqP0z, hEqG01, hEqG12, hEqG0s0,
      natOfBits_bitsOfNat_of_lt hp0]
    constructor
    · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
      exact ⟨h3, by omega, by omega, h4, h5, h6, h7, h10, by omega, by omega⟩
    · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
      exact ⟨by omega, by omega, h1, h4, h5, h6, h7, by omega, by omega, h8⟩
  have hb7a : (clBr7a M m).eval val = true ↔
      t0 = 2 ^ m - 1 ∧ t1 = 2 ^ m - 1 ∧ t2 = 2 ^ m - 1 ∧ p0 = 0 ∧ p1 = 0 ∧ p2 = 0 ∧
      g0 = clNeg (clTagAccPref M) ∧ g1 = clPos (clTagAccHere M) ∧ g2 = clPos (clTagAccHere M) := by
    unfold clBr7a
    simp only [BExpr.eval_andAll, List.all_cons, List.all_nil, Bool.and_true, BExpr.eval,
      s0g, s0p, s0t, s1g, s1p, s1t, s2g, s2p, s2t, replicate_true_eq_bitsOfNat,
      replicate_false_eq_bitsOfNat, Bool.and_eq_true, decide_eq_true_eq, hEqT01, hEqT12, hEqT0T,
      hEqP01, hEqP12, hEqP0z, natOfBits_bitsOfNat_of_lt hg0, natOfBits_bitsOfNat_of_lt hg1,
      natOfBits_bitsOfNat_of_lt hg2, List.any_cons, List.any_nil, Bool.or_false, beq_iff_eq]
    constructor
    · rintro ⟨h1, h2, h3, h4, h5, h6, ⟨h7, h8⟩, h9⟩
      exact ⟨h3, by omega, by omega, h6, by omega, by omega, h7, h8, h9⟩
    · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
      exact ⟨by omega, by omega, h1, by omega, by omega, h4, ⟨h7, h8⟩, h9⟩
  have hb7b : (clBr7b M m).eval val = true ↔
      t0 = 2 ^ m - 1 ∧ t1 = 2 ^ m - 1 ∧ t2 = 2 ^ m - 1 ∧ p0 = p2 ∧ p0 = p1 + 1 ∧
      g0 = clNeg (clTagAccPref M) ∧ g1 = clPos (clTagAccPref M) ∧ g2 = clPos (clTagAccHere M) := by
    unfold clBr7b
    simp only [BExpr.eval_andAll, List.all_cons, List.all_nil, Bool.and_true, BExpr.eval,
      s0g, s0p, s0t, s1g, s1p, s1t, s2g, s2p, s2t, replicate_true_eq_bitsOfNat,
      Bool.and_eq_true, decide_eq_true_eq, hEqT01, hEqT12, hEqT0T, hEqP02,
      natOfBits_bitsOfNat_of_lt hp0, natOfBits_bitsOfNat_of_lt hp1,
      natOfBits_bitsOfNat_of_lt hg0, natOfBits_bitsOfNat_of_lt hg1, natOfBits_bitsOfNat_of_lt hg2,
      List.any_cons, List.any_nil, Bool.or_false, beq_iff_eq]
    constructor
    · rintro ⟨h1, h2, h3, h4, h5, ⟨h6, h7⟩, h8⟩
      exact ⟨h3, by omega, by omega, h4, h5, h6, h7, h8⟩
    · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
      exact ⟨by omega, by omega, h1, h4, h5, ⟨h6, h7⟩, h8⟩
  have hb7c : (clBr7c M m).eval val = true ↔
      t0 = 2 ^ m - 1 ∧ t1 = 2 ^ m - 1 ∧ t2 = 2 ^ m - 1 ∧
      p0 = 2 ^ m - 1 ∧ p1 = 2 ^ m - 1 ∧ p2 = 2 ^ m - 1 ∧
      g0 = clPos (clTagAccPref M) ∧ g1 = clPos (clTagAccPref M) ∧ g2 = clPos (clTagAccPref M) := by
    unfold clBr7c
    simp only [BExpr.eval_andAll, List.all_cons, List.all_nil, Bool.and_true, BExpr.eval,
      s0g, s0p, s0t, s1g, s1p, s1t, s2g, s2p, s2t, replicate_true_eq_bitsOfNat,
      Bool.and_eq_true, decide_eq_true_eq, hEqT01, hEqT12, hEqT0T, hEqP01, hEqP12, hEqP0T,
      natOfBits_bitsOfNat_of_lt hg0, natOfBits_bitsOfNat_of_lt hg1, natOfBits_bitsOfNat_of_lt hg2,
      List.any_cons, List.any_nil, Bool.or_false, beq_iff_eq]
    constructor
    · rintro ⟨h1, h2, h3, h4, h5, h6, ⟨h7, h8⟩, h9⟩
      exact ⟨h3, by omega, by omega, h6, by omega, by omega, h7, h8, h9⟩
    · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
      exact ⟨by omega, by omega, h1, by omega, by omega, h4, ⟨h7, h8⟩, h9⟩
  unfold cookLevinExpr clClauseActive
  simp only [BExpr.eval_orAll, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true,
    hb1, hb2a, hb2b, hb3a, hb3b, hb4a, hb4b, hb4c, hb5a, hb5b, hb5c, hb5d, hb6a, hb6b, hb6c,
    hb7a, hb7b, hb7c]

private theorem py86_clDecLit (M : PYNTM) {m t p g : Nat} (neg : Bool)
    (ht : t < 2 ^ m) (hp : p < 2 ^ m) (hg : g < clNumAll M) :
    let K1 := clTagBits M + 1; let l := clLit M m t p g neg
    let gp := if neg then clNeg g else clPos g
    l < 2 ^ clLitWidth M m ∧ l % 2 ^ K1 = gp ∧
    (l / 2 ^ K1) % 2 ^ m = p ∧ l / 2 ^ (K1 + m) = t := by
  intro K1 l gp
  have hgp : gp < 2 ^ K1 := by cases neg; exact clPos_lt M hg; exact clNeg_lt M hg
  refine ⟨clLit_lt M ht hp (Nat.lt_trans hg (clNumAll_lt_pow M)) neg, ?_, ?_, ?_⟩
  · dsimp only [l, clLit]; rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hgp]
  · dsimp only [l, clLit]
    rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos K1), Nat.div_eq_of_lt hgp, Nat.zero_add,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hp]
  · dsimp only [l, clLit]
    rw [Nat.pow_add 2 K1 m, ← Nat.div_div_eq_div_mul,
      Nat.add_mul_div_left _ _ (Nat.two_pow_pos K1), Nat.div_eq_of_lt hgp, Nat.zero_add,
      Nat.add_mul_div_left _ _ (Nat.two_pow_pos m), Nat.div_eq_of_lt hp, Nat.zero_add]

private theorem py86_cookLevin_sound (M : PYNTM) (x : Word) (m : Nat) (α : Nat → Bool)
    (hα : ∀ l0 l1 l2 : Nat, l0 < 2 ^ clLitWidth M m → l1 < 2 ^ clLitWidth M m →
      l2 < 2 ^ clLitWidth M m →
      (expandTable (cookLevinSuccinct3SAT M x m)).getD
        (encodeClauseTriple (clLitWidth M m) l0 l1 l2) false = true →
      (evalLitIdx α l0 || evalLitIdx α l1 || evalLitIdx α l2) = true) :
    M.acceptsIn x (2 ^ m - 1) := by
  set w := clLitWidth M m; set K1 := clTagBits M + 1
  obtain ⟨_, hni, _⟩ := cookLevinSuccinct3SAT_wf_size M x m
  have hEv := (mkSuccBExpr_spec (3 * w) (cookLevinExpr M x m) (cookLevinExpr_valid M x m)).2.2.2
  let V (t p g : Nat) : Bool := α (clVar M m t p g)
  have hFire (t0 p0 g0 : Nat) (n0 : Bool) (t1 p1 g1 : Nat) (n1 : Bool)
      (t2 p2 g2 : Nat) (n2 : Bool)
      (ht0 : t0 < 2 ^ m) (hp0 : p0 < 2 ^ m) (hg0 : g0 < clNumAll M)
      (ht1 : t1 < 2 ^ m) (hp1 : p1 < 2 ^ m) (hg1 : g1 < clNumAll M)
      (ht2 : t2 < 2 ^ m) (hp2 : p2 < 2 ^ m) (hg2 : g2 < clNumAll M)
      (hact : clClauseActive M x m t0 p0 (if n0 then clNeg g0 else clPos g0)
        t1 p1 (if n1 then clNeg g1 else clPos g1) t2 p2 (if n2 then clNeg g2 else clPos g2)) :
      ((if n0 then !V t0 p0 g0 else V t0 p0 g0) ||
       (if n1 then !V t1 p1 g1 else V t1 p1 g1) ||
       (if n2 then !V t2 p2 g2 else V t2 p2 g2)) = true := by
    obtain ⟨hl0, eg0, ep0, et0⟩ := py86_clDecLit M n0 ht0 hp0 hg0
    obtain ⟨hl1, eg1, ep1, et1⟩ := py86_clDecLit M n1 ht1 hp1 hg1
    obtain ⟨hl2, eg2, ep2, et2⟩ := py86_clDecLit M n2 ht2 hp2 hg2
    have htab : (expandTable (cookLevinSuccinct3SAT M x m)).getD
        (encodeClauseTriple w (clLit M m t0 p0 g0 n0) (clLit M m t1 p1 g1 n1)
          (clLit M m t2 p2 g2 n2)) false = true := by
      rw [expandTable_getD _ (by rw [hni]; exact encodeClauseTriple_lt hl0 hl1 hl2), hni]
      change evalSuccCircuit (mkSuccBExpr (3 * w) (cookLevinExpr M x m)) _ = true
      rw [hEv]
      exact (cookLevinExpr_eval_iff M x m _ _ _ hl0 hl1 hl2).mpr
        (by rwa [eg0, ep0, et0, eg1, ep1, et1, eg2, ep2, et2])
    have hc := hα _ _ _ hl0 hl1 hl2 htab
    rwa [evalLitIdx_clLit, evalLitIdx_clLit, evalLitIdx_clLit] at hc
  have hHH : clTagHasHead M < clNumAll M := by unfold clNumAll; omega
  have hNH : clTagNearHead M < clNumAll M := by unfold clTagNearHead clNumAll; omega
  have hA01 : clTagAcc01 M < clNumAll M := by unfold clTagAcc01 clNumAll; omega
  have hAH : clTagAccHere M < clNumAll M := by unfold clTagAccHere clNumAll; omega
  have hAP : clTagAccPref M < clNumAll M := by unfold clTagAccPref clNumAll; omega
  have hSameCell (t p g0 : Nat) (n0 : Bool) (g1 : Nat) (n1 : Bool) (g2 : Nat) (n2 : Bool)
      (ht : t < 2 ^ m) (hp : p < 2 ^ m) (hg0 : g0 < clNumAll M) (hg1 : g1 < clNumAll M)
      (hg2 : g2 < clNumAll M)
      (hmem : (if n0 then clNeg g0 else clPos g0, if n1 then clNeg g1 else clPos g1,
        if n2 then clNeg g2 else clPos g2) ∈ clSameCellTriples M) :
      ((if n0 then !V t p g0 else V t p g0) || (if n1 then !V t p g1 else V t p g1) ||
       (if n2 then !V t p g2 else V t p g2)) = true :=
    hFire t p g0 n0 t p g1 n1 t p g2 n2 ht hp hg0 ht hp hg1 ht hp hg2
      (Or.inl ⟨rfl, rfl, rfl, rfl, hmem⟩)
  have hAMO (t p g1 g2 : Nat) (ht : t < 2 ^ m) (hp : p < 2 ^ m)
      (hg1 : g1 < clNumCell M) (hg2 : g2 < clNumCell M) (hne : g1 ≠ g2)
      (hv1 : V t p g1 = true) (hv2 : V t p g2 = true) : False := by
    have hlt_all (g : Nat) (hg : g < clNumCell M) : g < clNumAll M := by
      unfold clNumAll clTagHasHead clNumCell at *; omega
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · have hcl := hSameCell t p g1 true g2 true g2 true ht hp (hlt_all _ hg1) (hlt_all _ hg2)
        (hlt_all _ hg2) (by
          unfold clSameCellTriples; simp only [List.mem_append, List.mem_flatMap, List.mem_map,
            List.mem_filter, List.mem_range, decide_eq_true_eq]
          left; left; left; left; left; left; left; exact ⟨g1, hg1, g2, ⟨hg2, hlt⟩, rfl⟩)
      simp [hv1, hv2] at hcl
    · have hcl := hSameCell t p g2 true g1 true g1 true ht hp (hlt_all _ hg2) (hlt_all _ hg1)
        (hlt_all _ hg1) (by
          unfold clSameCellTriples; simp only [List.mem_append, List.mem_flatMap, List.mem_map,
            List.mem_filter, List.mem_range, decide_eq_true_eq]
          left; left; left; left; left; left; left; exact ⟨g2, hg2, g1, ⟨hg1, hlt⟩, rfl⟩)
      simp [hv1, hv2] at hcl
  let RowMatch (t : Nat) (cfg : TMConfig) : Prop :=
    ∀ p < 2 ^ m,
      (∀ g < clNumCell M, V t p g = decide (g = clExpectedTag cfg p)) ∧
      V t p (clTagHasHead M) = decide (p = cfg.head)
  have hTagLt (cfg : TMConfig) (hq : cfg.state < clStates M) (p : Nat) :
      clExpectedTag cfg p < clNumCell M := by
    unfold clExpectedTag clTagHead clTagSym clNumCell
    have := tapeSym_toNat_lt (cfg.tape p); split_ifs <;> omega
  have hRowOfTrue (t : Nat) (cfg : TMConfig) (hq : cfg.state < clStates M)
      (hTrue : ∀ p < 2 ^ m, V t p (clExpectedTag cfg p) = true) (ht : t < 2 ^ m) :
      RowMatch t cfg := by
    intro p hp
    have hexpLt : clExpectedTag cfg p < clNumCell M := hTagLt cfg hq p
    have huniq : ∀ g < clNumCell M, V t p g = decide (g = clExpectedTag cfg p) := fun g hg => by
      by_cases heq : g = clExpectedTag cfg p
      · subst heq; simp [hTrue p hp]
      · simp only [heq, decide_false]
        cases hvg : V t p g with
        | false => rfl
        | true => exact False.elim (hAMO t p g _ ht hp hg hexpLt heq hvg (hTrue p hp))
    refine ⟨huniq, ?_⟩
    by_cases hph : p = cfg.head
    · simp only [hph, decide_true]
      have hv := hTrue cfg.head (by omega)
      unfold clExpectedTag at hv; simp only [↓reduceIte] at hv
      have ha := tapeSym_toNat_lt (cfg.tape cfg.head)
      have hcl := hSameCell t cfg.head (clTagHead cfg.state (cfg.tape cfg.head).toNat) true
        (clTagHasHead M) false (clTagHasHead M) false ht (by omega)
        (by unfold clTagHead clNumAll clTagHasHead clNumCell; omega) hHH hHH (by
          unfold clSameCellTriples
          simp only [List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range]
          left; left; right; exact ⟨cfg.state, hq, (cfg.tape cfg.head).toNat, ha, rfl⟩)
      simpa [hv, hph] using hcl
    · simp only [hph, decide_false]
      have hv := hTrue p hp
      unfold clExpectedTag at hv; simp only [hph, ↓reduceIte] at hv
      have ha := tapeSym_toNat_lt (cfg.tape p)
      have hcl := hSameCell t p (clTagSym (cfg.tape p).toNat) true
        (clTagHasHead M) true (clTagHasHead M) true ht hp
        (by unfold clTagSym clNumAll clTagHasHead clNumCell; omega) hHH hHH (by
          unfold clSameCellTriples; simp only [List.mem_append, List.mem_map, List.mem_range]
          left; left; left; right; exact ⟨(cfg.tape p).toNat, ha, rfl⟩)
      simpa [hv] using hcl
  have hRow0 : RowMatch 0 (PYNTM.initConfig x) := by
    apply hRowOfTrue 0 (PYNTM.initConfig x) (Nat.succ_pos _) _ (Nat.two_pow_pos m)
    intro p hp
    by_cases hp0 : p = 0
    · subst hp0
      have hta0 : ((PYNTM.initConfig x).tape 0).toNat =
          if 0 < x.length then (TapeSym.ofBool (x.getD 0 false)).toNat else 0 := by
        unfold PYNTM.initConfig; dsimp only; split_ifs with hlt
        · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]; rfl
        · rfl
      set g0 := clTagHead 0 ((PYNTM.initConfig x).tape 0).toNat
      have hg0 : g0 < clNumAll M := by
        have := tapeSym_toNat_lt ((PYNTM.initConfig x).tape 0)
        unfold g0 clTagHead clNumAll clTagHasHead clNumCell; omega
      have hcl := hFire 0 0 g0 false 0 0 g0 false 0 0 g0 false
        (Nat.two_pow_pos m) (Nat.two_pow_pos m) hg0 (Nat.two_pow_pos m) (Nat.two_pow_pos m) hg0
        (Nat.two_pow_pos m) (Nat.two_pow_pos m) hg0 (by
          unfold clClauseActive
          right; right; right; right; right; right; right; right; right; right; right; right; left
          exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, by simp [g0, hta0], rfl, rfl⟩)
      simpa [clExpectedTag, PYNTM.initConfig, g0] using hcl
    · by_cases hpx : p < x.length
      · have htape : (PYNTM.initConfig x).tape p = TapeSym.ofBool (x.getD p false) := by
          unfold PYNTM.initConfig; dsimp only; simp only [hpx, ↓reduceDIte]
          congr 1; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hpx]; rfl
        set g0 := clTagSym (TapeSym.ofBool (x.getD p false)).toNat
        have hg0 : g0 < clNumAll M := by
          have := tapeSym_toNat_lt (TapeSym.ofBool (x.getD p false))
          unfold g0 clTagSym clNumAll clTagHasHead clNumCell; omega
        have hcl := hFire 0 p g0 false 0 p g0 false 0 p g0 false
          (Nat.two_pow_pos m) hp hg0 (Nat.two_pow_pos m) hp hg0 (Nat.two_pow_pos m) hp hg0 (by
            unfold clClauseActive
            right; right; right; right; right; right; right; right; right; right; right; right
            right; left
            refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
            unfold clInitPairs; simp only [List.mem_map, List.mem_filter, List.mem_range,
              decide_eq_true_eq]
            exact ⟨p, ⟨hpx, by omega, hp⟩, rfl⟩)
        rw [clExpectedTag, show (PYNTM.initConfig x).head = 0 from rfl]
        simp only [hp0, ↓reduceIte]; rw [htape]; simpa [g0] using hcl
      · have htape : (PYNTM.initConfig x).tape p = .blank := by
          unfold PYNTM.initConfig; dsimp only; simp [hpx]
        have hg0 : clTagSym 0 < clNumAll M := by
          unfold clTagSym clNumAll clTagHasHead clNumCell; omega
        have hcl := hFire 0 p (clTagSym 0) false 0 p (clTagSym 0) false 0 p (clTagSym 0) false
          (Nat.two_pow_pos m) hp hg0 (Nat.two_pow_pos m) hp hg0 (Nat.two_pow_pos m) hp hg0 (by
            unfold clClauseActive
            right; right; right; right; right; right; right; right; right; right; right; right
            right; right; left
            exact ⟨rfl, rfl, rfl, rfl, rfl, hp0, hpx, rfl, rfl, rfl⟩)
        rw [clExpectedTag, show (PYNTM.initConfig x).head = 0 from rfl]
        simp only [hp0, ↓reduceIte]; rw [htape]; simpa [TapeSym.toNat] using hcl
  have hStepRow (t : Nat) (ht : t + 1 < 2 ^ m) (cfg : TMConfig)
      (hq : cfg.state < clStates M) (hh : cfg.head < 2 ^ m) (hR : RowMatch t cfg) :
      ∃ b : Bool, RowMatch (t + 1) (M.step b cfg) := by
    set h := cfg.head; set q := cfg.state; set a := (cfg.tape h).toNat
    have ha : a < 3 := tapeSym_toNat_lt _
    have ht' : t < 2 ^ m := by omega
    have hHeadTrue : V t h (clTagHead q a) = true := by
      have := (hR h hh).1 (clTagHead q a) (by unfold clTagHead clNumCell; omega)
      simpa [clExpectedTag, h, q, a] using this
    have hBranch := hSameCell t h (clTagHead q a) true (clTagStep M q a false) false
      (clTagStep M q a true) false ht' hh
      (by unfold clTagHead clNumAll clTagHasHead clNumCell; omega)
      (by unfold clTagStep clNumAll clTagHasHead clNumCell; simp; omega)
      (by unfold clTagStep clNumAll clTagHasHead clNumCell; simp; omega) (by
        unfold clSameCellTriples
        simp only [List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range]
        left; right; exact ⟨q, hq, a, ha, rfl⟩)
    simp only [hHeadTrue, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.false_or,
      Bool.or_eq_true] at hBranch
    obtain ⟨b, hb⟩ : ∃ b : Bool, V t h (clTagStep M q a b) = true := by
      rcases hBranch with hF | hT; exact ⟨false, hF⟩; exact ⟨true, hT⟩
    refine ⟨b, ?_⟩
    set tr := M.trans q (cfg.tape h) b
    have htr_eq : M.trans q (tapeSymOfNat a) b = tr := by simp [tr, a]
    have hq' : tr.1 < clStates M := pyntm_trans_state_lt M q (cfg.tape h) b
    have hStepCfg : M.step b cfg =
        { state := tr.1
          head := match tr.2.2 with | .stay => h | .left => h - 1 | .right => h + 1
          tape := fun p => if p = h then tr.2.1 else cfg.tape p } := rfl
    have hStepTag : clTagStep M q a b < clNumAll M := by
      unfold clTagStep clNumAll clTagHasHead clNumCell; cases b <;> simp <;> omega
    apply hRowOfTrue (t + 1) (M.step b cfg) (by rw [hStepCfg]; exact hq') _ ht
    have hFrame (p : Nat) (hp : p < 2 ^ m) (hpne : p ≠ h)
        (hnoH : V (t + 1) p (clTagHasHead M) = false) :
        V (t + 1) p (clTagSym (cfg.tape p).toNat) = true := by
      have hap := tapeSym_toNat_lt (cfg.tape p)
      have hsymT : V t p (clTagSym (cfg.tape p).toNat) = true := by
        have := (hR p hp).1 (clTagSym (cfg.tape p).toNat) (by unfold clTagSym clNumCell; omega)
        simpa [clExpectedTag, h, hpne] using this
      have hsg : clTagSym (cfg.tape p).toNat < clNumAll M := by
        unfold clTagSym clNumAll clTagHasHead clNumCell; omega
      have hcl := hFire t p (clTagSym (cfg.tape p).toNat) true (t + 1) p (clTagHasHead M) false
        (t + 1) p (clTagSym (cfg.tape p).toNat) false ht' hp hsg ht hp hHH ht hp hsg (by
          unfold clClauseActive; right; right; right; right; right; left
          refine ⟨rfl, rfl, rfl, rfl, ?_⟩
          unfold clVertSameTriples; simp only [List.mem_append, List.mem_map, List.mem_range]
          left; exact ⟨_, hap, rfl⟩)
      simpa [hsymT, hnoH] using hcl
    have hFarNoHead (p : Nat) (hp : p < 2 ^ m) (h1 : p ≠ h) (h2 : p ≠ h + 1) (h3 : p + 1 ≠ h) :
        V (t + 1) p (clTagHasHead M) = false := by
      have hNearFalse : V t p (clTagNearHead M) = false := by
        cases hnp : V t p (clTagNearHead M) with
        | false => rfl
        | true =>
            exfalso
            by_cases hp0 : p = 0
            · subst hp0
              have hcl := hFire t 0 (clTagNearHead M) true t 0 (clTagHasHead M) false
                t 0 (clTagHasHead M) false ht' hp hNH ht' hp hHH ht' hp hHH (by
                  unfold clClauseActive; right; left
                  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
              have hh0 := (hR 0 hp).2; simp [h, h1] at hh0; simp [hnp, hh0] at hcl
            · have hp1 : p - 1 < 2 ^ m := by omega
              have hcl := hFire t p (clTagNearHead M) true t (p - 1) (clTagHasHead M) false
                t p (clTagHasHead M) false ht' hp hNH ht' hp1 hHH ht' hp hHH (by
                  unfold clClauseActive; right; right; left
                  exact ⟨rfl, rfl, rfl, by omega, rfl, rfl, rfl⟩)
              have hh0 := (hR p hp).2; have hh1 := (hR (p - 1) hp1).2
              simp [h, h1, show p - 1 ≠ h by omega] at hh0 hh1; simp [hnp, hh0, hh1] at hcl
      cases hhh : V (t + 1) p (clTagHasHead M) with
      | false => rfl
      | true =>
          exfalso
          by_cases hplast : p + 1 < 2 ^ m
          · have hcl := hFire (t + 1) p (clTagHasHead M) true t p (clTagNearHead M) false
              t (p + 1) (clTagHasHead M) false ht hp hHH ht' hp hNH ht' hplast hHH (by
                unfold clClauseActive; right; right; right; left
                exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
            have hhR := (hR (p + 1) hplast).2; simp [h, h3] at hhR; simp [hhh, hNearFalse, hhR] at hcl
          · have hpmax : p = 2 ^ m - 1 := by omega
            have hcl := hFire (t + 1) p (clTagHasHead M) true t p (clTagNearHead M) false
              t p (clTagNearHead M) false ht hp hHH ht' hp hNH ht' hp hNH (by
                unfold clClauseActive; right; right; right; right; left
                exact ⟨rfl, rfl, hpmax, hpmax, hpmax, rfl, rfl, rfl⟩)
            simp [hhh, hNearFalse] at hcl
    have hNoRight (hd : tr.2.2 ≠ .right) (hh1 : h + 1 < 2 ^ m) :
        V (t + 1) (h + 1) (clTagHasHead M) = false := by
      have hcl := hFire t h (clTagStep M q a b) true (t + 1) (h + 1) (clTagHasHead M) true
        (t + 1) (h + 1) (clTagHasHead M) true ht' hh hStepTag ht hh1 hHH ht hh1 hHH (by
          unfold clClauseActive; right; right; right; right; right; right; right; right; right; left
          refine ⟨rfl, rfl, rfl, rfl, ?_⟩
          unfold clRightNoMoveTriples; simp only [List.mem_filterMap]
          refine ⟨(q, a, b), (mem_clAllSteps M q a b).mpr ⟨hq, ha⟩, ?_⟩
          rw [htr_eq]; cases hdd : tr.2.2 with
          | stay => simp
          | left => simp
          | right => exact False.elim (hd hdd))
      simpa [hb] using hcl
    have hNoLeft (hd : tr.2.2 ≠ .left) (hh0 : 0 < h) :
        V (t + 1) (h - 1) (clTagHasHead M) = false := by
      have hhm : h - 1 < 2 ^ m := by omega
      have hcl := hFire t h (clTagStep M q a b) true (t + 1) (h - 1) (clTagHasHead M) true
        (t + 1) (h - 1) (clTagHasHead M) true ht' hh hStepTag ht hhm hHH ht hhm hHH (by
          unfold clClauseActive
          right; right; right; right; right; right; right; right; right; right; right; left
          refine ⟨rfl, rfl, rfl, by omega, ?_⟩
          unfold clLeftNoMoveTriples; simp only [List.mem_filterMap]
          refine ⟨(q, a, b), (mem_clAllSteps M q a b).mpr ⟨hq, ha⟩, ?_⟩
          rw [htr_eq]; cases hdd : tr.2.2 with
          | stay => simp
          | left => exact False.elim (hd hdd)
          | right => simp)
      simpa [hb] using hcl
    intro p hp
    rw [hStepCfg]
    have ha'Lt : tr.2.1.toNat < 3 := tapeSym_toNat_lt _
    have hHead'Lt : clTagHead tr.1 tr.2.1.toNat < clNumAll M := by
      unfold clTagHead clNumAll clTagHasHead clNumCell; omega
    have hSym'Lt : clTagSym tr.2.1.toNat < clNumAll M := by
      unfold clTagSym clNumAll clTagHasHead clNumCell; omega
    cases hd : tr.2.2 with
    | stay =>
        by_cases hph : p = h
        · subst hph; simp only [clExpectedTag, ↓reduceIte]
          have hcl := hFire t h (clTagStep M q a b) true (t + 1) h (clTagHead tr.1 tr.2.1.toNat)
            false (t + 1) h (clTagHead tr.1 tr.2.1.toNat) false
            ht' hh hStepTag ht hh hHead'Lt ht hh hHead'Lt (by
              unfold clClauseActive; right; right; right; right; right; left
              refine ⟨rfl, rfl, rfl, rfl, ?_⟩
              unfold clVertSameTriples; simp only [List.mem_append, List.mem_filterMap]
              right; refine ⟨(q, a, b), (mem_clAllSteps M q a b).mpr ⟨hq, ha⟩, ?_⟩
              rw [htr_eq]; simp [hd])
          simpa [hb] using hcl
        · simp only [clExpectedTag, hph, ↓reduceIte]
          by_cases hpR : p = h + 1
          · subst hpR; exact hFrame _ hp hph (hNoRight (by simp [hd]) hp)
          · by_cases hpL : p + 1 = h
            · have hpeq : p = h - 1 := by omega
              subst hpeq; exact hFrame _ hp hph (hNoLeft (by simp [hd]) (by omega))
            · exact hFrame _ hp hph (hFarNoHead p hp hph hpR hpL)
    | right =>
        by_cases hph : p = h
        · subst hph; simp only [clExpectedTag, show h ≠ h + 1 by omega, ↓reduceIte]
          have hcl := hFire t h (clTagStep M q a b) true (t + 1) h (clTagSym tr.2.1.toNat) false
            (t + 1) h (clTagSym tr.2.1.toNat) false ht' hh hStepTag ht hh hSym'Lt ht hh hSym'Lt (by
              unfold clClauseActive; right; right; right; right; right; left
              refine ⟨rfl, rfl, rfl, rfl, ?_⟩
              unfold clVertSameTriples; simp only [List.mem_append, List.mem_filterMap]
              right; refine ⟨(q, a, b), (mem_clAllSteps M q a b).mpr ⟨hq, ha⟩, ?_⟩
              rw [htr_eq]; simp [hd])
          simpa [hb] using hcl
        · by_cases hpR : p = h + 1
          · subst hpR; simp only [clExpectedTag, ↓reduceIte, hph]
            set aR := (cfg.tape (h + 1)).toNat; have haR : aR < 3 := tapeSym_toNat_lt _
            have hSymR : V t (h + 1) (clTagSym aR) = true := by
              have := (hR (h + 1) hp).1 (clTagSym aR) (by unfold clTagSym clNumCell; omega)
              simpa [clExpectedTag, h, hph, aR] using this
            have hSRlt : clTagSym aR < clNumAll M := by
              unfold clTagSym clNumAll clTagHasHead clNumCell; omega
            have hHRlt : clTagHead tr.1 aR < clNumAll M := by
              unfold clTagHead clNumAll clTagHasHead clNumCell; omega
            have hcl := hFire t h (clTagStep M q a b) true t (h + 1) (clTagSym aR) true
              (t + 1) (h + 1) (clTagHead tr.1 aR) false ht' hh hStepTag ht' hp hSRlt ht hp hHRlt (by
                unfold clClauseActive; right; right; right; right; right; right; right; right; left
                refine ⟨rfl, rfl, rfl, rfl, ?_⟩
                unfold clRightMoveTriples; simp only [List.mem_flatMap]
                refine ⟨(q, a, b), (mem_clAllSteps M q a b).mpr ⟨hq, ha⟩, ?_⟩
                rw [htr_eq]; simp [hd]; exact ⟨aR, haR, rfl, rfl⟩)
            simpa [hb, hSymR] using hcl
          · simp only [clExpectedTag, hpR, hph, ↓reduceIte]
            by_cases hpL : p + 1 = h
            · have hpeq : p = h - 1 := by omega
              subst hpeq; exact hFrame _ hp hph (hNoLeft (by simp [hd]) (by omega))
            · exact hFrame _ hp hph (hFarNoHead p hp hph hpR hpL)
    | left =>
        by_cases hh0 : h = 0
        · by_cases hph : p = 0
          · subst hph; simp only [clExpectedTag, hh0, Nat.zero_sub, ↓reduceIte]
            have hcl := hFire t 0 (clTagStep M q a b) true (t + 1) 0
              (clTagHead tr.1 tr.2.1.toNat) false (t + 1) 0 (clTagHead tr.1 tr.2.1.toNat) false
              ht' hp hStepTag ht hp hHead'Lt ht hp hHead'Lt (by
                unfold clClauseActive; right; right; right; right; right; right; left
                refine ⟨rfl, rfl, rfl, rfl, rfl, ?_⟩
                unfold clVertLeftP0Triples; simp only [List.mem_filterMap]
                refine ⟨(q, a, b), (mem_clAllSteps M q a b).mpr ⟨hq, ha⟩, ?_⟩
                rw [htr_eq]; simp [hd])
            rw [hh0] at hb; simpa [hb] using hcl
          · simp only [clExpectedTag, hh0, Nat.zero_sub, hph, ↓reduceIte]
            by_cases hpR : p = 1
            · subst hpR
              exact hFrame 1 hp (by omega) (by simpa [hh0] using hNoRight (by simp [hd]) (by omega))
            · exact hFrame p hp (by omega) (hFarNoHead p hp (by omega) (by omega) (by omega))
        · by_cases hph : p = h
          · subst hph; simp only [clExpectedTag, show h ≠ h - 1 by omega, ↓reduceIte]
            have hcl := hFire t h (clTagStep M q a b) true (t + 1) h (clTagSym tr.2.1.toNat) false
              (t + 1) h (clTagSym tr.2.1.toNat) false ht' hh hStepTag ht hh hSym'Lt ht hh hSym'Lt (by
                unfold clClauseActive; right; right; right; right; right; right; right; left
                refine ⟨rfl, rfl, rfl, rfl, hh0, ?_⟩
                unfold clVertLeftPosTriples; simp only [List.mem_filterMap]
                refine ⟨(q, a, b), (mem_clAllSteps M q a b).mpr ⟨hq, ha⟩, ?_⟩
                rw [htr_eq]; simp [hd])
            simpa [hb] using hcl
          · by_cases hpL : p = h - 1
            · subst hpL; simp only [clExpectedTag, ↓reduceIte, hph]
              set aL := (cfg.tape (h - 1)).toNat; have haL : aL < 3 := tapeSym_toNat_lt _
              have hSymL : V t (h - 1) (clTagSym aL) = true := by
                have := (hR (h - 1) hp).1 (clTagSym aL) (by unfold clTagSym clNumCell; omega)
                simpa [clExpectedTag, h, hph, aL] using this
              have hSLlt : clTagSym aL < clNumAll M := by
                unfold clTagSym clNumAll clTagHasHead clNumCell; omega
              have hHLlt : clTagHead tr.1 aL < clNumAll M := by
                unfold clTagHead clNumAll clTagHasHead clNumCell; omega
              have hcl := hFire t h (clTagStep M q a b) true t (h - 1) (clTagSym aL) true
                (t + 1) (h - 1) (clTagHead tr.1 aL) false ht' hh hStepTag ht' hp hSLlt ht hp hHLlt
                (by
                  unfold clClauseActive
                  right; right; right; right; right; right; right; right; right; right; left
                  refine ⟨rfl, rfl, rfl, by omega, ?_⟩
                  unfold clLeftMoveTriples; simp only [List.mem_flatMap]
                  refine ⟨(q, a, b), (mem_clAllSteps M q a b).mpr ⟨hq, ha⟩, ?_⟩
                  rw [htr_eq]; simp [hd]; exact ⟨aL, haL, rfl, rfl⟩)
              simpa [hb, hSymL] using hcl
            · simp only [clExpectedTag, hpL, hph, ↓reduceIte]
              by_cases hpR : p = h + 1
              · subst hpR; exact hFrame _ hp hph (hNoRight (by simp [hd]) hp)
              · exact hFrame _ hp hph (hFarNoHead p hp hph hpR (by omega))
  have hBuild : ∀ t < 2 ^ m, ∃ ch : Nat → Bool, RowMatch t (M.run x ch t) := by
    intro t
    induction t with
    | zero => intro _; exact ⟨fun _ => false, hRow0⟩
    | succ t ih =>
        intro ht
        obtain ⟨ch, hR⟩ := ih (by omega)
        have hh : (M.run x ch t).head < 2 ^ m := Nat.lt_of_le_of_lt (M.run_head_le x ch t) (by omega)
        obtain ⟨b, hR'⟩ := hStepRow t ht (M.run x ch t) (pyntm_run_state_lt M x ch t) hh hR
        let ch' : Nat → Bool := fun s => if s = t then b else ch s
        have hrunEq : ∀ s ≤ t, M.run x ch' s = M.run x ch s := by
          intro s; induction s with
          | zero => intro _; rfl
          | succ s ihs =>
              intro hs; unfold PYNTM.run PYNTM.runFrom
              rw [show M.runFrom ch' s (PYNTM.initConfig x) = M.run x ch' s from rfl,
                show M.runFrom ch s (PYNTM.initConfig x) = M.run x ch s from rfl, ihs (by omega)]
              simp [ch', show s ≠ t by omega]
        refine ⟨ch', ?_⟩
        have hstep' : M.run x ch' (t + 1) = M.step b (M.run x ch t) := by
          change M.step (ch' t) (M.run x ch' t) = M.step b (M.run x ch t)
          rw [hrunEq t (le_refl _)]; simp [ch']
        rwa [hstep']
  set T := 2 ^ m - 1
  have hTlt : T < 2 ^ m := by have := @Nat.one_le_two_pow m; omega
  obtain ⟨ch, hRT⟩ := hBuild T hTlt
  have hAccTop : V T T (clTagAccPref M) = true := by
    have hcl := hFire T T (clTagAccPref M) false T T (clTagAccPref M) false
      T T (clTagAccPref M) false hTlt hTlt hAP hTlt hTlt hAP hTlt hTlt hAP (by
        unfold clClauseActive
        right; right; right; right; right; right; right; right; right; right; right; right
        right; right; right; right; right
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
    simpa using hcl
  have hAccFind : ∀ p < 2 ^ m, V T p (clTagAccPref M) = true →
      ∃ p' ≤ p, V T p' (clTagAccHere M) = true := by
    intro p
    induction p with
    | zero =>
        intro hp hP
        have hcl := hFire T 0 (clTagAccPref M) true T 0 (clTagAccHere M) false
          T 0 (clTagAccHere M) false hTlt hp hAP hTlt hp hAH hTlt hp hAH (by
            unfold clClauseActive
            right; right; right; right; right; right; right; right; right; right; right; right
            right; right; right; left
            exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
        exact ⟨0, le_refl 0, by simpa [hP] using hcl⟩
    | succ p ih =>
        intro hp hP
        have hcl := hFire T (p + 1) (clTagAccPref M) true T p (clTagAccPref M) false
          T (p + 1) (clTagAccHere M) false hTlt hp hAP hTlt (by omega) hAP hTlt hp hAH (by
            unfold clClauseActive
            right; right; right; right; right; right; right; right; right; right; right; right
            right; right; right; right; left
            exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
        simp only [hP, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.false_or,
          Bool.or_eq_true] at hcl
        rcases hcl with hPrev | hHere
        · obtain ⟨p', hp', hH⟩ := ih (by omega) hPrev; exact ⟨p', by omega, hH⟩
        · exact ⟨p + 1, le_refl _, hHere⟩
  obtain ⟨pAcc, hpAccLe, hpAcc⟩ := hAccFind T hTlt hAccTop
  have hpAccLt : pAcc < 2 ^ m := by omega
  by_cases h1S : 1 < clStates M
  · have hH12 := hSameCell T pAcc (clTagAccHere M) true (clTagAcc01 M) false (clTagHead 1 2) false
      hTlt hpAccLt hAH hA01 (by unfold clTagHead clNumAll clTagHasHead clNumCell; omega) (by
        unfold clSameCellTriples; simp [h1S])
    simp only [hpAcc, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.false_or,
      Bool.or_eq_true] at hH12
    obtain ⟨aAcc, haAcc, hHead1⟩ : ∃ aAcc < 3, V T pAcc (clTagHead 1 aAcc) = true := by
      rcases hH12 with h01 | h2
      · have hH01 := hSameCell T pAcc (clTagAcc01 M) true (clTagHead 1 0) false
          (clTagHead 1 1) false hTlt hpAccLt hA01
          (by unfold clTagHead clNumAll clTagHasHead clNumCell; omega)
          (by unfold clTagHead clNumAll clTagHasHead clNumCell; omega) (by
            unfold clSameCellTriples; simp [h1S])
        simp only [h01, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.false_or,
          Bool.or_eq_true] at hH01
        rcases hH01 with h0 | h1
        · exact ⟨0, by decide, h0⟩
        · exact ⟨1, by decide, h1⟩
      · exact ⟨2, by decide, h2⟩
    have hEqTag := (hRT pAcc hpAccLt).1 (clTagHead 1 aAcc) (by unfold clTagHead clNumCell; omega)
    rw [hHead1] at hEqTag
    have hExp : clTagHead 1 aAcc = clExpectedTag (M.run x ch T) pAcc := by
      simpa [decide_eq_true_eq] using hEqTag.symm
    unfold clExpectedTag at hExp
    split_ifs at hExp with hph
    · unfold clTagHead at hExp
      have := tapeSym_toNat_lt ((M.run x ch T).tape pAcc); exact ⟨ch, by omega⟩
    · unfold clTagHead clTagSym at hExp
      have := tapeSym_toNat_lt ((M.run x ch T).tape pAcc); omega
  · have hNoAcc := hSameCell T pAcc (clTagAccHere M) true (clTagAccHere M) true
      (clTagAccHere M) true hTlt hpAccLt hAH hAH hAH (by unfold clSameCellTriples; simp [h1S])
    simp [hpAcc] at hNoAcc

private theorem py86_cookLevin_complete (M : PYNTM) (x : Word) (m : Nat)
    (hAccM : M.acceptsIn x (2 ^ m - 1)) :
    ∃ α : Nat → Bool, ∀ l0 l1 l2 : Nat, l0 < 2 ^ clLitWidth M m → l1 < 2 ^ clLitWidth M m →
      l2 < 2 ^ clLitWidth M m →
      (expandTable (cookLevinSuccinct3SAT M x m)).getD
        (encodeClauseTriple (clLitWidth M m) l0 l1 l2) false = true →
      (evalLitIdx α l0 || evalLitIdx α l1 || evalLitIdx α l2) = true := by
  rcases hAccM with ⟨ch, hAcc⟩
  set K := clTagBits M; set K1 := K + 1; set w := clLitWidth M m; set T := 2 ^ m - 1
  obtain ⟨_, hni, _⟩ := cookLevinSuccinct3SAT_wf_size M x m
  have hEv := (mkSuccBExpr_spec (3 * w) (cookLevinExpr M x m) (cookLevinExpr_valid M x m)).2.2.2
  let cfg (t : Nat) : TMConfig := M.run x ch t
  let tabVal (t p g : Nat) : Bool :=
    let c := cfg t
    let expG := clExpectedTag c p
    if g < clNumCell M then g == expG
    else if g < 2 * clNumCell M then decide (expG ≤ g - clNumCell M)
    else if g < clTagHasHead M then
      let off := g - 2 * clNumCell M
      let q := off / 6; let a := (off % 6) / 2; let b := off % 2 == 1
      (p == c.head) && (q == c.state) && (a == (c.tape p).toNat) && (b == ch t)
    else if g == clTagHasHead M then p == c.head
    else if g == clTagNearHead M then (p == c.head) || (0 < p && p - 1 == c.head)
    else if g == clTagAcc01 M then (p == c.head) && (c.state == 1) && ((c.tape p).toNat < 2)
    else if g == clTagAccHere M then (p == c.head) && (c.state == 1)
    else if g == clTagAccPref M then decide (c.head ≤ p) && (c.state == 1)
    else false
  let α : Nat → Bool := fun v =>
    let g := v % 2 ^ K; let r := v / 2 ^ K; let p := r % 2 ^ m; let t := (r / 2 ^ m) % 2 ^ m
    tabVal t p g
  have hα_var (t p g : Nat) (ht : t < 2 ^ m) (hp : p < 2 ^ m) (hg : g < 2 ^ K) :
      α (clVar M m t p g) = tabVal t p g := by
    unfold α clVar; dsimp only
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hg,
      Nat.add_mul_div_left _ _ (Nat.two_pow_pos K), Nat.div_eq_of_lt hg, Nat.zero_add,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hp,
      Nat.add_mul_div_left _ _ (Nat.two_pow_pos m), Nat.div_eq_of_lt hp, Nat.zero_add,
      Nat.mod_eq_of_lt ht]
  have hEvalL (l : Nat) (hl : l < 2 ^ w) :
      let gp := l % 2 ^ K1; let p := (l / 2 ^ K1) % 2 ^ m; let t := l / 2 ^ (K1 + m)
      evalLitIdx α l = if gp % 2 == 1 then !(tabVal t p (gp / 2)) else tabVal t p (gp / 2) := by
    intro gp p t
    have h2K : 2 ^ K1 = 2 * 2 ^ K := by dsimp only [K1]; rw [Nat.pow_succ, Nat.mul_comm]
    have hpowW : m + (K1 + m) = w := by dsimp only [w, clLitWidth, K1]; omega
    have ht : t < 2 ^ m := by
      dsimp only [t]; rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add, hpowW]; exact hl
    have hp : p < 2 ^ m := Nat.mod_lt _ (Nat.two_pow_pos m)
    have hg : gp / 2 < 2 ^ K := by
      have : gp < 2 ^ K1 := Nat.mod_lt _ (Nat.two_pow_pos K1); omega
    have hvar : l / 2 = clVar M m t p (gp / 2) := by
      have h1 : l = gp + 2 ^ K1 * (l / 2 ^ K1) := (Nat.mod_add_div l (2 ^ K1)).symm
      have h2 : l / 2 ^ K1 = p + 2 ^ m * t := by
        dsimp only [p, t]; rw [Nat.pow_add 2 K1 m, ← Nat.div_div_eq_div_mul]
        exact (Nat.mod_add_div _ _).symm
      rw [h1, h2, h2K, Nat.mul_assoc, Nat.add_mul_div_left _ _ (by decide : 0 < 2)]; rfl
    have hpol : l % 2 = gp % 2 := by
      dsimp only [gp]; exact (Nat.mod_mod_of_dvd l ⟨2 ^ K, by rw [h2K, Nat.mul_comm]⟩).symm
    unfold evalLitIdx; rw [hpol, hvar, hα_var t p (gp / 2) ht hp hg]
  have hTagLt (c : TMConfig) (hq : c.state < clStates M) (p : Nat) :
      clExpectedTag c p < clNumCell M := by
    unfold clExpectedTag clTagHead clTagSym clNumCell
    have := tapeSym_toNat_lt (c.tape p); split_ifs <;> omega
  have hTabCell (t p g : Nat) (hg : g < clNumCell M) :
      tabVal t p g = (g == clExpectedTag (cfg t) p) := by unfold tabVal; simp [hg]
  have hTabPref (t p r : Nat) (hr : r < clNumCell M) :
      tabVal t p (clTagPrefOr M r) = decide (clExpectedTag (cfg t) p ≤ r) := by
    unfold tabVal clTagPrefOr
    simp [show ¬ (clNumCell M + r < clNumCell M) by omega,
      show clNumCell M + r < 2 * clNumCell M by omega]
  have hTabStep (t p q a : Nat) (b : Bool) (hq : q < clStates M) (ha : a < 3) :
      tabVal t p (clTagStep M q a b) =
        ((p == (cfg t).head) && (q == (cfg t).state) &&
         (a == ((cfg t).tape p).toNat) && (b == ch t)) := by
    unfold tabVal clTagStep
    have hge : ¬ (2 * clNumCell M + 6 * q + 2 * a + (if b then 1 else 0) < clNumCell M) := by omega
    have hge2 : ¬ (2 * clNumCell M + 6 * q + 2 * a + (if b then 1 else 0) < 2 * clNumCell M) := by
      omega
    have hlt : 2 * clNumCell M + 6 * q + 2 * a + (if b then 1 else 0) < clTagHasHead M := by
      unfold clTagHasHead; cases b <;> simp <;> omega
    simp only [hge, hge2, hlt, ↓reduceIte]
    have hoff : 2 * clNumCell M + 6 * q + 2 * a + (if b then 1 else 0) - 2 * clNumCell M =
        6 * q + 2 * a + if b then 1 else 0 := by omega
    rw [hoff]
    have hq' : (6 * q + 2 * a + if b then 1 else 0) / 6 = q := by cases b <;> simp <;> omega
    have ha' : (6 * q + 2 * a + if b then 1 else 0) % 6 / 2 = a := by cases b <;> simp <;> omega
    have hb' : ((6 * q + 2 * a + if b then 1 else 0) % 2 == 1) = b := by cases b <;> simp <;> omega
    rw [hq', ha', hb']
  have hTabHH (t p : Nat) : tabVal t p (clTagHasHead M) = (p == (cfg t).head) := by
    unfold tabVal
    simp [show ¬ clTagHasHead M < clNumCell M by unfold clTagHasHead clNumCell; omega,
      show ¬ clTagHasHead M < 2 * clNumCell M by unfold clTagHasHead clNumCell; omega]
  have hTabNH (t p : Nat) :
      tabVal t p (clTagNearHead M) = ((p == (cfg t).head) || (0 < p && p - 1 == (cfg t).head)) := by
    unfold tabVal clTagNearHead
    simp [show ¬ clTagHasHead M + 1 < clNumCell M by unfold clTagHasHead clNumCell; omega,
      show ¬ clTagHasHead M + 1 < 2 * clNumCell M by unfold clTagHasHead clNumCell; omega,
      show ¬ clTagHasHead M + 1 < clTagHasHead M by omega]
  have hTabA01 (t p : Nat) :
      tabVal t p (clTagAcc01 M) =
        ((p == (cfg t).head) && ((cfg t).state == 1) && (((cfg t).tape p).toNat < 2)) := by
    unfold tabVal clTagAcc01
    simp [show ¬ clTagHasHead M + 2 < clNumCell M by unfold clTagHasHead clNumCell; omega,
      show ¬ clTagHasHead M + 2 < 2 * clNumCell M by unfold clTagHasHead clNumCell; omega,
      show ¬ clTagHasHead M + 2 < clTagHasHead M by omega, clTagNearHead]
  have hTabAH (t p : Nat) :
      tabVal t p (clTagAccHere M) = ((p == (cfg t).head) && ((cfg t).state == 1)) := by
    unfold tabVal clTagAccHere
    simp [show ¬ clTagHasHead M + 3 < clNumCell M by unfold clTagHasHead clNumCell; omega,
      show ¬ clTagHasHead M + 3 < 2 * clNumCell M by unfold clTagHasHead clNumCell; omega,
      show ¬ clTagHasHead M + 3 < clTagHasHead M by omega, clTagNearHead, clTagAcc01]
  have hTabAP (t p : Nat) :
      tabVal t p (clTagAccPref M) = (decide ((cfg t).head ≤ p) && ((cfg t).state == 1)) := by
    unfold tabVal clTagAccPref
    simp [show ¬ clTagHasHead M + 4 < clNumCell M by unfold clTagHasHead clNumCell; omega,
      show ¬ clTagHasHead M + 4 < 2 * clNumCell M by unfold clTagHasHead clNumCell; omega,
      show ¬ clTagHasHead M + 4 < clTagHasHead M by omega, clTagNearHead, clTagAcc01, clTagAccHere]
  have hPM (g : Nat) :
      (clPos g % 2 == 1) = false ∧ clPos g / 2 = g ∧
      (clNeg g % 2 == 1) = true ∧ clNeg g / 2 = g := by
    refine ⟨?_, by unfold clPos; omega, ?_, by unfold clNeg; omega⟩
    · unfold clPos; simp [Nat.mul_mod_right]
    · unfold clNeg; simp [show (2 * g + 1) % 2 = 1 by omega]
  have hS : 1 ≤ clStates M := Nat.succ_pos _
  have hCfgSucc (t : Nat) : cfg (t + 1) = M.step (ch t) (cfg t) := rfl
  refine ⟨α, fun l0 l1 l2 h0 h1 h2 htab => ?_⟩
  rw [expandTable_getD _ (by rw [hni]; exact encodeClauseTriple_lt h0 h1 h2), hni] at htab
  change evalSuccCircuit (mkSuccBExpr (3 * w) (cookLevinExpr M x m)) _ = true at htab
  rw [hEv] at htab
  have hact := (cookLevinExpr_eval_iff M x m l0 l1 l2 h0 h1 h2).mp htab
  rw [hEvalL l0 h0, hEvalL l1 h1, hEvalL l2 h2]
  generalize hg0 : l0 % 2 ^ K1 = g0 at hact ⊢
  generalize hp0 : (l0 / 2 ^ K1) % 2 ^ m = p0 at hact ⊢
  generalize ht0 : l0 / 2 ^ (K1 + m) = t0 at hact ⊢
  generalize hg1 : l1 % 2 ^ K1 = g1 at hact ⊢
  generalize hp1 : (l1 / 2 ^ K1) % 2 ^ m = p1 at hact ⊢
  generalize ht1 : l1 / 2 ^ (K1 + m) = t1 at hact ⊢
  generalize hg2 : l2 % 2 ^ K1 = g2 at hact ⊢
  generalize hp2 : (l2 / 2 ^ K1) % 2 ^ m = p2 at hact ⊢
  generalize ht2 : l2 / 2 ^ (K1 + m) = t2 at hact ⊢
  unfold clClauseActive at hact
  rcases hact with hf1 | hf2a | hf2b | hf3a | hf3b | hf4a | hf4b | hf4c |
    hf5a | hf5b | hf5c | hf5d | hf6a | hf6b | hf6c | hf7a | hf7b | hf7c
  · obtain ⟨rfl, rfl, rfl, rfl, hmem⟩ := hf1
    unfold clSameCellTriples at hmem
    simp only [List.mem_append, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
      List.mem_cons, List.not_mem_nil, or_false, decide_eq_true_eq] at hmem
    rcases hmem with (((((((⟨x1, hx1, x2, ⟨hx2, hlt⟩, heq⟩ | heq) | ⟨r, hr, heq⟩) | heq) |
      ⟨a, ha, heq⟩) | ⟨q, hq, a, ha, heq⟩) | ⟨q, hq, a, ha, heq⟩) | hacc)
    · simp only [Prod.mk.injEq] at heq; rcases heq with ⟨rfl, rfl, rfl⟩
      simp only [hPM, Bool.false_eq_true, ↓reduceIte, hTabCell _ _ _ hx1, hTabCell _ _ _ hx2]
      by_cases h1 : x1 = clExpectedTag (cfg t0) p0
      · rw [← h1]; simp [show x2 ≠ x1 by omega]
      · simp [h1]
    · simp only [Prod.mk.injEq] at heq; rcases heq with ⟨rfl, rfl, rfl⟩
      simp only [hPM, Bool.false_eq_true, ↓reduceIte, hTabPref _ _ 0 (by unfold clNumCell; omega),
        hTabCell _ _ 0 (by unfold clNumCell; omega)]
      cases h0' : clExpectedTag (cfg t0) p0 <;> simp
    · simp only [Prod.mk.injEq] at heq; rcases heq with ⟨rfl, rfl, rfl⟩
      simp only [hPM, Bool.false_eq_true, ↓reduceIte,
        hTabPref _ _ (r + 1) (by omega), hTabPref _ _ r (by omega), hTabCell _ _ (r + 1) (by omega)]
      by_cases hle : clExpectedTag (cfg t0) p0 ≤ r <;>
        by_cases heq' : r + 1 = clExpectedTag (cfg t0) p0 <;>
        (simp [hle, heq', show ¬ (clExpectedTag (cfg t0) p0 ≤ r + 1) ↔
          r + 1 < clExpectedTag (cfg t0) p0 by omega]; try omega)
    · simp only [Prod.mk.injEq] at heq; rcases heq with ⟨rfl, rfl, rfl⟩
      have hlt := hTagLt (cfg t0) (pyntm_run_state_lt M x ch t0) p0
      simp [hPM, hTabPref _ _ (clNumCell M - 1) (by unfold clNumCell; omega),
        show clExpectedTag (cfg t0) p0 ≤ clNumCell M - 1 by omega]
    · simp only [Prod.mk.injEq] at heq; rcases heq with ⟨rfl, rfl, rfl⟩
      simp only [hPM, Bool.false_eq_true, ↓reduceIte,
        hTabCell _ _ (clTagSym a) (by unfold clTagSym clNumCell; omega), hTabHH]
      by_cases hp : p0 = (cfg t0).head
      · simp [hp, clExpectedTag, clTagHead, clTagSym, show a ≠ 3 + 3 * (cfg t0).state +
          ((cfg t0).tape (cfg t0).head).toNat by omega]
      · simp [hp]
    · simp only [Prod.mk.injEq] at heq; rcases heq with ⟨rfl, rfl, rfl⟩
      simp only [hPM, Bool.false_eq_true, ↓reduceIte,
        hTabCell _ _ (clTagHead q a) (by unfold clTagHead clNumCell; omega), hTabHH]
      by_cases hp : p0 = (cfg t0).head
      · simp [hp]
      · have := tapeSym_toNat_lt ((cfg t0).tape p0)
        simp [hp, clExpectedTag, clTagHead, clTagSym,
          show 3 + 3 * q + a ≠ ((cfg t0).tape p0).toNat by omega]
    · simp only [Prod.mk.injEq] at heq; rcases heq with ⟨rfl, rfl, rfl⟩
      simp only [hPM, Bool.false_eq_true, ↓reduceIte,
        hTabCell _ _ (clTagHead q a) (by unfold clTagHead clNumCell; omega),
        hTabStep _ _ q a false hq ha, hTabStep _ _ q a true hq ha]
      by_cases hp : p0 = (cfg t0).head
      · by_cases hqs : q = (cfg t0).state
        · by_cases has : a = ((cfg t0).tape p0).toNat
          · cases ch t0 <;> simp [hp, hqs, has]
          · rw [hp] at has; simp [hp, clExpectedTag, clTagHead, hqs, has]
        · have := tapeSym_toNat_lt ((cfg t0).tape (cfg t0).head)
          simp [hp, clExpectedTag, clTagHead, show 3 + 3 * q + a ≠
            3 + 3 * (cfg t0).state + ((cfg t0).tape (cfg t0).head).toNat by omega]
      · have := tapeSym_toNat_lt ((cfg t0).tape p0)
        simp [hp, clExpectedTag, clTagHead, clTagSym,
          show 3 + 3 * q + a ≠ ((cfg t0).tape p0).toNat by omega]
    · split_ifs at hacc with h1S
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hacc
        rcases hacc with heq | heq <;>
          (simp only [Prod.mk.injEq] at heq; rcases heq with ⟨rfl, rfl, rfl⟩)
        · simp only [hPM, Bool.false_eq_true, ↓reduceIte, hTabA01,
            hTabCell _ _ (clTagHead 1 0) (by unfold clTagHead clNumCell; omega),
            hTabCell _ _ (clTagHead 1 1) (by unfold clTagHead clNumCell; omega)]
          by_cases hp : p0 = (cfg t0).head
          · subst hp; by_cases hs : (cfg t0).state = 1
            · cases ht : (cfg t0).tape (cfg t0).head <;>
                simp [hs, ht, clExpectedTag, clTagHead, TapeSym.toNat]
            · simp [hs]
          · simp [hp]
        · simp only [hPM, Bool.false_eq_true, ↓reduceIte, hTabAH, hTabA01,
            hTabCell _ _ (clTagHead 1 2) (by unfold clTagHead clNumCell; omega)]
          by_cases hp : p0 = (cfg t0).head
          · subst hp; by_cases hs : (cfg t0).state = 1
            · cases ht : (cfg t0).tape (cfg t0).head <;>
                simp [hs, ht, clExpectedTag, clTagHead, TapeSym.toNat]
            · simp [hs]
          · simp [hp]
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hacc
        simp only [Prod.mk.injEq] at hacc; rcases hacc with ⟨rfl, rfl, rfl⟩
        have hne1 : (cfg t0).state ≠ 1 := by
          have := pyntm_run_state_lt M x ch t0; dsimp only [cfg]; omega
        simp [hPM, hTabAH, hne1]
  · obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hf2a
    simp [hPM, hTabNH, hTabHH]
  · obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hf2b
    by_cases h1 : p1 + 1 = (cfg t0).head <;> by_cases h2 : p1 = (cfg t0).head <;>
      simp [hPM, hTabNH, hTabHH, h1, h2]
  · obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hf3a
    simp only [hPM, Bool.false_eq_true, ↓reduceIte, hTabHH, hTabNH, hCfgSucc]
    unfold PYNTM.step; dsimp only
    cases (M.trans (cfg t1).state ((cfg t1).tape (cfg t1).head) (ch t1)).2.2
    · by_cases h : p0 = (cfg t1).head <;> simp [h]
    · by_cases h : p0 = (cfg t1).head - 1
      · by_cases hz : (cfg t1).head = 0
        · simp [h, hz]
        · simp [h, show (cfg t1).head - 1 + 1 = (cfg t1).head by omega]
      · simp [h]
    · by_cases h : p0 = (cfg t1).head + 1
      · simp [h, show 0 < p0 by omega, show p0 - 1 = (cfg t1).head by omega]
      · simp [h]
  · obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hf3b
    have hheadLe : (cfg t1).head ≤ t1 := M.run_head_le x ch t1
    have ht1Lt : t1 + 1 < 2 ^ m := by
      have hpowW : m + (K1 + m) = clLitWidth M m := by dsimp only [K1, clLitWidth]; omega
      rw [← ht0, Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add, hpowW]; exact h0
    simp only [hPM, Bool.false_eq_true, ↓reduceIte, hTabHH, hTabNH, hCfgSucc]
    unfold PYNTM.step; dsimp only
    have hne1 : 2 ^ m - 1 ≠ (cfg t1).head := by omega
    have hne2 : 2 ^ m - 1 ≠ (cfg t1).head - 1 := by omega
    cases (M.trans (cfg t1).state ((cfg t1).tape (cfg t1).head) (ch t1)).2.2
    · simp [hne1]
    · simp [hne2]
    · by_cases h3 : 2 ^ m - 1 = (cfg t1).head + 1
      · simp [h3, show 0 < 2 ^ m - 1 by omega, show 2 ^ m - 1 - 1 = (cfg t1).head by omega]
      · simp [h3]
  · obtain ⟨rfl, rfl, rfl, rfl, hmem⟩ := hf4a
    unfold clVertSameTriples at hmem
    simp only [List.mem_append, List.mem_map, List.mem_range, List.mem_filterMap] at hmem
    rcases hmem with ⟨a, ha, heq⟩ | ⟨⟨q, a, b⟩, hms, heq⟩
    · simp only [Prod.mk.injEq] at heq; rcases heq with ⟨rfl, rfl, rfl⟩
      simp only [hPM, Bool.false_eq_true, ↓reduceIte,
        hTabCell _ _ (clTagSym a) (by unfold clTagSym clNumCell; omega), hTabHH, hCfgSucc]
      by_cases hp : p0 = (cfg t0).head
      · simp [hp, clExpectedTag, clTagHead, clTagSym, show a ≠ 3 + 3 * (cfg t0).state +
          ((cfg t0).tape (cfg t0).head).toNat by omega]
      · by_cases hp' : p0 = (M.step (ch t0) (cfg t0)).head
        · simp [hp']
        · have htape' : (M.step (ch t0) (cfg t0)).tape p0 = (cfg t0).tape p0 := by
            simp [PYNTM.step, hp]
          by_cases ha' : a = ((cfg t0).tape p0).toNat <;>
            simp [hp, hp', clExpectedTag, htape', clTagSym, ha']
    · obtain ⟨hq, ha⟩ := (mem_clAllSteps M q a b).mp hms
      cases hd : (M.trans q (tapeSymOfNat a) b).2.2 <;> simp [hd] at heq
      · rcases heq with ⟨rfl, rfl, rfl⟩
        have hlt : clTagHead (M.trans q (tapeSymOfNat a) b).1
            (M.trans q (tapeSymOfNat a) b).2.1.toNat < clNumCell M := by
          unfold clTagHead clNumCell
          have := pyntm_trans_state_lt M q (tapeSymOfNat a) b
          have := tapeSym_toNat_lt (M.trans q (tapeSymOfNat a) b).2.1; omega
        simp only [hPM, Bool.false_eq_true, ↓reduceIte, hTabStep _ _ q a b hq ha,
          hTabCell _ _ _ hlt, hCfgSucc]
        by_cases h1 : p0 = (cfg t0).head <;> by_cases h2 : q = (cfg t0).state <;>
          by_cases h3 : a = ((cfg t0).tape p0).toNat <;> by_cases h4 : b = ch t0
        · subst h1; subst h2; subst h3; subst h4
          simp only [tapeSymOfNat_toNat] at hd ⊢; simp [PYNTM.step, clExpectedTag, hd]
        all_goals ((try rw [h1] at h3); simp [h1, h2, h3, h4])
      · rcases heq with ⟨rfl, rfl, rfl⟩
        have hlt : clTagSym (M.trans q (tapeSymOfNat a) b).2.1.toNat < clNumCell M := by
          unfold clTagSym clNumCell
          have := tapeSym_toNat_lt (M.trans q (tapeSymOfNat a) b).2.1; omega
        simp only [hPM, Bool.false_eq_true, ↓reduceIte, hTabStep _ _ q a b hq ha,
          hTabCell _ _ _ hlt, hCfgSucc]
        by_cases h1 : p0 = (cfg t0).head <;> by_cases h2 : q = (cfg t0).state <;>
          by_cases h3 : a = ((cfg t0).tape p0).toNat <;> by_cases h4 : b = ch t0
        · subst h1; subst h2; subst h3; subst h4
          simp only [tapeSymOfNat_toNat] at hd ⊢; simp [PYNTM.step, clExpectedTag, hd]
        all_goals ((try rw [h1] at h3); simp [h1, h2, h3, h4])
  · obtain ⟨rfl, rfl, rfl, rfl, rfl, hmem⟩ := hf4b
    unfold clVertLeftP0Triples at hmem; simp only [List.mem_filterMap] at hmem
    rcases hmem with ⟨⟨q, a, b⟩, hms, heq⟩; obtain ⟨hq, ha⟩ := (mem_clAllSteps M q a b).mp hms
    cases hd : (M.trans q (tapeSymOfNat a) b).2.2 <;> simp [hd] at heq
    rcases heq with ⟨rfl, rfl, rfl⟩
    have hlt : clTagHead (M.trans q (tapeSymOfNat a) b).1
        (M.trans q (tapeSymOfNat a) b).2.1.toNat < clNumCell M := by
      unfold clTagHead clNumCell
      have := pyntm_trans_state_lt M q (tapeSymOfNat a) b
      have := tapeSym_toNat_lt (M.trans q (tapeSymOfNat a) b).2.1; omega
    simp only [hPM, Bool.false_eq_true, ↓reduceIte, hTabStep _ _ q a b hq ha,
      hTabCell _ _ _ hlt, hCfgSucc]
    by_cases h1 : 0 = (cfg t0).head <;> by_cases h2 : q = (cfg t0).state <;>
      by_cases h3 : a = ((cfg t0).tape 0).toNat <;> by_cases h4 : b = ch t0
    · subst h2; subst h3; subst h4
      rw [h1] at hd ⊢; simp only [tapeSymOfNat_toNat] at hd ⊢
      simp only [PYNTM.step, clExpectedTag, hd]; simp [← h1]
    all_goals ((try rw [h1] at h3); simp [h1, h2, h3, h4])
  · obtain ⟨rfl, rfl, rfl, rfl, hppos, hmem⟩ := hf4c
    unfold clVertLeftPosTriples at hmem; simp only [List.mem_filterMap] at hmem
    rcases hmem with ⟨⟨q, a, b⟩, hms, heq⟩; obtain ⟨hq, ha⟩ := (mem_clAllSteps M q a b).mp hms
    cases hd : (M.trans q (tapeSymOfNat a) b).2.2 <;> simp [hd] at heq
    rcases heq with ⟨rfl, rfl, rfl⟩
    have hlt : clTagSym (M.trans q (tapeSymOfNat a) b).2.1.toNat < clNumCell M := by
      unfold clTagSym clNumCell
      have := tapeSym_toNat_lt (M.trans q (tapeSymOfNat a) b).2.1; omega
    simp only [hPM, Bool.false_eq_true, ↓reduceIte, hTabStep _ _ q a b hq ha,
      hTabCell _ _ _ hlt, hCfgSucc]
    by_cases h1 : p0 = (cfg t0).head <;> by_cases h2 : q = (cfg t0).state <;>
      by_cases h3 : a = ((cfg t0).tape p0).toNat <;> by_cases h4 : b = ch t0
    · subst h1; subst h2; subst h3; subst h4
      simp only [tapeSymOfNat_toNat] at hd ⊢
      simp [PYNTM.step, clExpectedTag, hd, show (cfg t0).head ≠ (cfg t0).head - 1 by omega]
    all_goals ((try rw [h1] at h3); simp [h1, h2, h3, h4])
  · obtain ⟨rfl, rfl, rfl, rfl, hmem⟩ := hf5a
    unfold clRightMoveTriples at hmem; simp only [List.mem_flatMap] at hmem
    rcases hmem with ⟨⟨q, a, b⟩, hms, hsub⟩; obtain ⟨hq, ha⟩ := (mem_clAllSteps M q a b).mp hms
    cases hd : (M.trans q (tapeSymOfNat a) b).2.2 <;> simp [hd] at hsub
    rcases hsub with ⟨aR, haR, heq⟩; rcases heq with ⟨rfl, rfl, rfl⟩
    have hltH : clTagHead (M.trans q (tapeSymOfNat a) b).1 aR < clNumCell M := by
      unfold clTagHead clNumCell; have := pyntm_trans_state_lt M q (tapeSymOfNat a) b; omega
    simp only [hPM, Bool.false_eq_true, ↓reduceIte, hTabStep _ _ q a b hq ha,
      hTabCell _ _ (clTagSym aR) (by unfold clTagSym clNumCell; omega), hTabCell _ _ _ hltH,
      hCfgSucc]
    by_cases h1 : p0 = (cfg t0).head <;> by_cases h2 : q = (cfg t0).state <;>
      by_cases h3 : a = ((cfg t0).tape p0).toNat <;> by_cases h4 : b = ch t0
    · subst h1; subst h2; subst h3; subst h4
      simp only [tapeSymOfNat_toNat] at hd ⊢
      by_cases har : aR = ((cfg t0).tape ((cfg t0).head + 1)).toNat
      · subst har; simp [PYNTM.step, clExpectedTag, hd]
      · simp [clExpectedTag, clTagSym, har]
    all_goals ((try rw [h1] at h3); simp [h1, h2, h3, h4])
  · obtain ⟨rfl, rfl, rfl, rfl, hmem⟩ := hf5b
    unfold clRightNoMoveTriples at hmem; simp only [List.mem_filterMap] at hmem
    rcases hmem with ⟨⟨q, a, b⟩, hms, heq⟩; obtain ⟨hq, ha⟩ := (mem_clAllSteps M q a b).mp hms
    cases hd : (M.trans q (tapeSymOfNat a) b).2.2 <;> simp [hd] at heq <;>
    (rcases heq with ⟨rfl, rfl, rfl⟩;
     simp only [hPM, Bool.false_eq_true, ↓reduceIte, hTabStep _ _ q a b hq ha, hTabHH, hCfgSucc];
     by_cases h1 : p0 = (cfg t0).head <;> by_cases h2 : q = (cfg t0).state <;>
       by_cases h3 : a = ((cfg t0).tape p0).toNat <;> by_cases h4 : b = ch t0
     · subst h1; subst h2; subst h3; subst h4
       simp only [tapeSymOfNat_toNat] at hd ⊢; simp [PYNTM.step, hd]; try omega
     all_goals ((try rw [h1] at h3); simp [h1, h2, h3, h4]))
  · obtain ⟨rfl, rfl, rfl, rfl, hmem⟩ := hf5c
    unfold clLeftMoveTriples at hmem; simp only [List.mem_flatMap] at hmem
    rcases hmem with ⟨⟨q, a, b⟩, hms, hsub⟩; obtain ⟨hq, ha⟩ := (mem_clAllSteps M q a b).mp hms
    cases hd : (M.trans q (tapeSymOfNat a) b).2.2 <;> simp [hd] at hsub
    rcases hsub with ⟨aL, haL, heq⟩; rcases heq with ⟨rfl, rfl, rfl⟩
    have hltH : clTagHead (M.trans q (tapeSymOfNat a) b).1 aL < clNumCell M := by
      unfold clTagHead clNumCell; have := pyntm_trans_state_lt M q (tapeSymOfNat a) b; omega
    simp only [hPM, Bool.false_eq_true, ↓reduceIte, hTabStep _ _ q a b hq ha,
      hTabCell _ _ (clTagSym aL) (by unfold clTagSym clNumCell; omega), hTabCell _ _ _ hltH,
      hCfgSucc]
    by_cases h1 : p1 + 1 = (cfg t0).head <;> by_cases h2 : q = (cfg t0).state <;>
      by_cases h3 : a = ((cfg t0).tape (p1 + 1)).toNat <;> by_cases h4 : b = ch t0
    · subst h2; subst h3; subst h4
      rw [h1] at hd ⊢; simp only [tapeSymOfNat_toNat] at hd ⊢
      by_cases hal : aL = ((cfg t0).tape p1).toNat
      · subst hal; simp only [PYNTM.step, clExpectedTag, hd]; simp [← h1]
      · simp [clExpectedTag, clTagSym, ← h1, hal]
    all_goals ((try rw [h1] at h3); simp [h1, h2, h3, h4])
  · obtain ⟨rfl, rfl, rfl, rfl, hmem⟩ := hf5d
    unfold clLeftNoMoveTriples at hmem; simp only [List.mem_filterMap] at hmem
    rcases hmem with ⟨⟨q, a, b⟩, hms, heq⟩; obtain ⟨hq, ha⟩ := (mem_clAllSteps M q a b).mp hms
    cases hd : (M.trans q (tapeSymOfNat a) b).2.2 <;> simp [hd] at heq <;>
    (rcases heq with ⟨rfl, rfl, rfl⟩;
     simp only [hPM, Bool.false_eq_true, ↓reduceIte, hTabStep _ _ q a b hq ha, hTabHH, hCfgSucc];
     by_cases h1 : p1 + 1 = (cfg t0).head <;> by_cases h2 : q = (cfg t0).state <;>
       by_cases h3 : a = ((cfg t0).tape (p1 + 1)).toNat <;> by_cases h4 : b = ch t0
     · subst h2; subst h3; subst h4
       rw [h1] at hd ⊢; simp only [tapeSymOfNat_toNat] at hd ⊢
       simp only [PYNTM.step, hd]; simp [← h1]; try omega
     all_goals ((try rw [h1] at h3); simp [h1, h2, h3, h4]))
  · obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hf6a
    have hheadLt : clTagHead 0
        (if 0 < x.length then (TapeSym.ofBool (x.getD 0 false)).toNat else 0) < clNumCell M := by
      unfold clTagHead clNumCell; split_ifs
      · have := tapeSym_toNat_lt (TapeSym.ofBool (x.getD 0 false)); omega
      · omega
    simp only [hPM, Bool.false_eq_true, ↓reduceIte, hTabCell _ _ _ hheadLt, clExpectedTag, cfg,
      PYNTM.run, PYNTM.runFrom, PYNTM.initConfig]
    split_ifs with hlt
    · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
    · simp [TapeSym.toNat]
  · obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, hmem⟩ := hf6b
    unfold clInitPairs at hmem
    simp only [List.mem_map, List.mem_filter, List.mem_range, decide_eq_true_eq] at hmem
    rcases hmem with ⟨i, ⟨hiL, hi1, _⟩, heq⟩; injection heq with e1 e2; subst e1; subst e2
    have hsymLt : clTagSym (TapeSym.ofBool (x.getD i false)).toNat < clNumCell M := by
      have := tapeSym_toNat_lt (TapeSym.ofBool (x.getD i false)); unfold clTagSym clNumCell; omega
    simp only [hPM, Bool.false_eq_true, ↓reduceIte, hTabCell 0 i _ hsymLt, clExpectedTag, cfg,
      PYNTM.run, PYNTM.runFrom, PYNTM.initConfig]
    simp [show i ≠ 0 by omega, hiL, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hiL]
  · obtain ⟨rfl, rfl, rfl, rfl, rfl, hppos, hnotlt, rfl, rfl, rfl⟩ := hf6c
    simp [hPM, hTabCell 0 p0 (clTagSym 0) (by unfold clTagSym clNumCell; omega), clExpectedTag, cfg,
      PYNTM.run, PYNTM.runFrom, PYNTM.initConfig, hppos, hnotlt, TapeSym.toNat]
  · obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hf7a
    simp only [hPM, Bool.false_eq_true, ↓reduceIte, hTabAP, hTabAH]
    cases (cfg (2 ^ m - 1)).head <;> simp
  · obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hf7b
    simp only [hPM, Bool.false_eq_true, ↓reduceIte, hTabAP, hTabAH]
    by_cases h1 : (cfg (2 ^ m - 1)).head ≤ p1 <;>
      by_cases h2 : p1 + 1 = (cfg (2 ^ m - 1)).head <;>
      by_cases h3 : (cfg (2 ^ m - 1)).state = 1 <;> (simp [h1, h2, h3]; try omega)
  · obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hf7c
    have hheadLe : (cfg (2 ^ m - 1)).head ≤ 2 ^ m - 1 := M.run_head_le x ch (2 ^ m - 1)
    simp only [hPM, Bool.false_eq_true, ↓reduceIte, hTabAP, hheadLe, decide_true, Bool.true_and,
      Bool.or_self, beq_iff_eq]
    exact hAcc

/-- Exact Cook–Levin semantic equivalence for `cookLevinSuccinct3SAT M x m`:
the expanded `2 ^ (3 * clLitWidth M m)`-bit 3-CNF table is satisfiable iff `M` accepts `x` in
exact step horizon `2 ^ m - 1`. -/
theorem cookLevinSuccinct3SAT_iff (M : PYNTM) (x : Word) (m : Nat) :
    sat3Lang (expandTable (cookLevinSuccinct3SAT M x m)) = true ↔ M.acceptsIn x (2 ^ m - 1) := by
  have hw1 : 1 ≤ clLitWidth M m := by unfold clLitWidth; omega
  obtain ⟨_, hni, _⟩ := cookLevinSuccinct3SAT_wf_size M x m
  have hTlen : (expandTable (cookLevinSuccinct3SAT M x m)).length = 2 ^ (3 * clLitWidth M m) := by
    rw [expandTable_length, hni]
  rw [sat3Lang_iff hw1 hTlen]
  exact ⟨fun ⟨α, hα⟩ => py86_cookLevin_sound M x m α hα, py86_cookLevin_complete M x m⟩

end PNP.PY86CookLevinAndCVPCompletenessCore
