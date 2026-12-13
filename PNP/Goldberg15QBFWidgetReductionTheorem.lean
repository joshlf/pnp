/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Goldberg15WireGridCore
import PNP.SelfReduciblePSPACE

/-!
# Goldberg (2015) `QBF` Widget Reduction (`Theorem 1.1`: `2D-Discrete-Brouwer` `PSPACE`-Hardness)

This module formalizes the recursive planar wire-gadget reduction `S(Φ_x)` (`Fig. 3–6`) from prenex
quantified Boolean formulas (`PNP.SelfReduciblePSPACE.evalQBF`) to natural path-following in
`2D-Discrete-Brouwer` (`Theorem 1.1` of Paul W. Goldberg, *"The Complexity of the Path-following
Solutions of Two-dimensional Sperner/Brouwer Functions"*, `https://arxiv.org/abs/1506.04882v1`,
`https://doi.org/10.48550/arXiv.1506.04882`):

1. **Explicit Recursive Wire Lattice `S(Φ_x)` (`subWireSpec`, `qbfWireSpec`, `qbfBrouwer`):**
   Constructs the exact integer lattice wire network on `{0 .. 2^{n+6} - 1}^2` for any prenex QBF
   `(qs, f)`, implementing `Fig. 3` (leaf satisfaction switch), `Fig. 4` (universal quantifier `∀`
   with upper arches), `Fig. 5` (existential quantifier `∃` with lower arches), and `Fig. 6`
   (origin wire `(0, 0) ↦ IN_L(Φ)` and root terminals `NO`, `IN_M`, `YES`).
2. **Consistency, Collar, Checkerboard-Freedom, & Exact Solution Classification:**
   Proves `WireVertexConsistent (qbfWireSpec qs f)`, the uniform boundary collar invariants,
   `NoCheckerboard (qbfBrouwer qs f)`, and that the **only** trichromatic squares on the entire
   `2^{n+6} × 2^{n+6}` grid are the three explicit terminals `yesSquare n`, `noSquare n`, and
   `inmSquare n` (zero spurious solutions).
3. **Backward Induction on `|x|`, Open Paths, & Disjoint Internal Loops (`Property 1`, `Thm 1.1`):**
   - Proves `subWireSpec_paths_exact`: starting at `IN_L` terminates at `YES` iff `evalQBF qs f`
     is `true` (and at `NO` otherwise), while starting at `IN_M` terminates at the complementary
     output (`NO` iff `evalQBF qs f = true`, `YES` otherwise), with strictly disjoint traces.
   - Proves `forall_FF_internal_loop` and `exists_TT_internal_loop`: the closed internal wire
     loops occurring inside `∀(F, F)` and `∃(T, T)` subformulas return to their starting port in
     positive steps while remaining strictly disjoint from both open paths.
   - Concludes `goldberg15_theorem1_1_brouwer_qbf_reduction`: natural `Def 1.6` path-following from
     `(0, 0)` on `qbfBrouwer qs f` halts at `yesSquare qs.length` iff `evalQBF qs f = true` and
     at `noSquare qs.length` otherwise, while `inmSquare qs.length` is always an independent valid
     `2D-Discrete-Brouwer` solution.
-/

set_option autoImplicit false

namespace PNP.Goldberg15QBFWidgetReductionTheorem

open PNP.FiniteSearch
open PNP.SelfReduciblePSPACE
open PNP.Goldberg15WireGridCore

/-! ## Section 1: Explicit `Fig. 3–6` Wire Specifications (`leaf`, `gap`, `arch`, `right`, `root`) -/

/-- Local wire specification inside a leaf box `[xL, xL + 12)` (`|x| = n`, `Fig. 3`). -/
def leafWireSpec (xL ym : Nat) (sat : Bool) (sx sy : Nat) : Option (Dir × Dir) :=
  if sx < xL ∨ xL + 12 ≤ sx then none
  else
    let dx := sx - xL
    if sat then
      if dx < 4 ∧ sy = ym then some (.E, .E)
      else if dx = 4 ∧ sy = ym then some (.E, .S)
      else if dx = 4 ∧ ym - 4 < sy ∧ sy < ym then some (.S, .S)
      else if dx = 4 ∧ sy = ym - 4 then some (.S, .E)
      else if 5 ≤ dx ∧ sy = ym - 4 then some (.E, .E)
      else if 9 ≤ dx ∧ sy = ym then some (.W, .W)
      else if dx = 8 ∧ sy = ym then some (.W, .N)
      else if dx = 8 ∧ ym < sy ∧ sy < ym + 4 then some (.N, .N)
      else if dx = 8 ∧ sy = ym + 4 then some (.N, .E)
      else if 9 ≤ dx ∧ sy = ym + 4 then some (.E, .E)
      else none
    else
      if dx < 4 ∧ sy = ym then some (.E, .E)
      else if dx = 4 ∧ sy = ym then some (.E, .N)
      else if dx = 4 ∧ ym < sy ∧ sy < ym + 4 then some (.N, .N)
      else if dx = 4 ∧ sy = ym + 4 then some (.N, .E)
      else if 5 ≤ dx ∧ sy = ym + 4 then some (.E, .E)
      else if 9 ≤ dx ∧ sy = ym then some (.W, .W)
      else if dx = 8 ∧ sy = ym then some (.W, .S)
      else if dx = 8 ∧ ym - 4 < sy ∧ sy < ym then some (.S, .S)
      else if dx = 8 ∧ sy = ym - 4 then some (.S, .E)
      else if 9 ≤ dx ∧ sy = ym - 4 then some (.E, .E)
      else none

/-- Gap connector (`[xR0, xR0 + 16)`) wiring `S(Φ_{x0})` and `S(Φ_{x1})` (`Fig. 4`/`Fig. 5`). -/
def gapWireSpec (xR0 ym hSub : Nat) (q : Bool) (sx sy : Nat) : Option (Dir × Dir) :=
  if sx < xR0 ∨ xR0 + 16 ≤ sx then none
  else
    let dx := sx - xR0
    if !q then
      let y1 := ym + hSub + 4
      let y2 := ym + hSub + 8
      if dx < 4 ∧ sy = ym + 4 then some (.E, .E)
      else if dx = 4 ∧ sy = ym + 4 then some (.E, .N)
      else if dx = 4 ∧ ym + 4 < sy ∧ sy < y2 then some (.N, .N)
      else if dx = 4 ∧ sy = y2 then some (.N, .E)
      else if 5 ≤ dx ∧ sy = y2 then some (.E, .E)
      else if 9 ≤ dx ∧ sy = y1 then some (.W, .W)
      else if dx = 8 ∧ sy = y1 then some (.W, .S)
      else if dx = 8 ∧ ym < sy ∧ sy < y1 then some (.S, .S)
      else if dx = 8 ∧ sy = ym then some (.S, .W)
      else if dx < 8 ∧ sy = ym then some (.W, .W)
      else if dx < 12 ∧ sy = ym - 4 then some (.E, .E)
      else if dx = 12 ∧ sy = ym - 4 then some (.E, .N)
      else if dx = 12 ∧ ym - 4 < sy ∧ sy < ym then some (.N, .N)
      else if dx = 12 ∧ sy = ym then some (.N, .E)
      else if 13 ≤ dx ∧ sy = ym then some (.E, .E)
      else none
    else
      let y1 := ym - hSub - 4
      let y2 := ym - hSub - 8
      if dx < 4 ∧ sy = ym - 4 then some (.E, .E)
      else if dx = 4 ∧ sy = ym - 4 then some (.E, .S)
      else if dx = 4 ∧ y2 < sy ∧ sy < ym - 4 then some (.S, .S)
      else if dx = 4 ∧ sy = y2 then some (.S, .E)
      else if 5 ≤ dx ∧ sy = y2 then some (.E, .E)
      else if 9 ≤ dx ∧ sy = y1 then some (.W, .W)
      else if dx = 8 ∧ sy = y1 then some (.W, .N)
      else if dx = 8 ∧ y1 < sy ∧ sy < ym then some (.N, .N)
      else if dx = 8 ∧ sy = ym then some (.N, .W)
      else if dx < 8 ∧ sy = ym then some (.W, .W)
      else if dx < 12 ∧ sy = ym + 4 then some (.E, .E)
      else if dx = 12 ∧ sy = ym + 4 then some (.E, .S)
      else if dx = 12 ∧ ym < sy ∧ sy < ym + 4 then some (.S, .S)
      else if dx = 12 ∧ sy = ym then some (.S, .E)
      else if 13 ≤ dx ∧ sy = ym then some (.E, .E)
      else none

/-- Arch wires above (`∀`) or below (`∃`) `S(Φ_{x1})` across `[xL1, xR1)`. -/
def archWireSpec (xL1 xR1 ym hSub : Nat) (q : Bool) (sx sy : Nat) : Option (Dir × Dir) :=
  if sx < xL1 ∨ xR1 ≤ sx then none
  else if !q then
    if sy = ym + hSub + 8 then some (.E, .E)
    else if sy = ym + hSub + 4 then some (.W, .W)
    else none
  else
    if sy = ym - hSub - 8 then some (.E, .E)
    else if sy = ym - hSub - 4 then some (.W, .W)
    else none

/-- Right connector (`[xR1, xR1 + 12)`) wiring `S(Φ_{x1})` and arches to `S(Φ_x)`'s right ports. -/
def rightWireSpec (xR1 ym hSub : Nat) (q : Bool) (sx sy : Nat) : Option (Dir × Dir) :=
  if sx < xR1 ∨ xR1 + 12 ≤ sx then none
  else
    let dx := sx - xR1
    if !q then
      let y1 := ym + hSub + 4
      let y2 := ym + hSub + 8
      if dx < 4 ∧ sy = ym + 4 then some (.E, .E)
      else if dx = 4 ∧ sy = ym + 4 then some (.E, .N)
      else if dx = 4 ∧ ym + 4 < sy ∧ sy < y1 then some (.N, .N)
      else if dx = 4 ∧ sy = y1 then some (.N, .W)
      else if dx < 4 ∧ sy = y1 then some (.W, .W)
      else if dx < 8 ∧ sy = y2 then some (.E, .E)
      else if dx = 8 ∧ sy = y2 then some (.E, .S)
      else if dx = 8 ∧ ym + 4 < sy ∧ sy < y2 then some (.S, .S)
      else if dx = 8 ∧ sy = ym + 4 then some (.S, .E)
      else if 9 ≤ dx ∧ sy = ym + 4 then some (.E, .E)
      else if sy = ym then some (.W, .W)
      else if sy = ym - 4 then some (.E, .E)
      else none
    else
      let y1 := ym - hSub - 4
      let y2 := ym - hSub - 8
      if dx < 4 ∧ sy = ym - 4 then some (.E, .E)
      else if dx = 4 ∧ sy = ym - 4 then some (.E, .S)
      else if dx = 4 ∧ y1 < sy ∧ sy < ym - 4 then some (.S, .S)
      else if dx = 4 ∧ sy = y1 then some (.S, .W)
      else if dx < 4 ∧ sy = y1 then some (.W, .W)
      else if dx < 8 ∧ sy = y2 then some (.E, .E)
      else if dx = 8 ∧ sy = y2 then some (.E, .N)
      else if dx = 8 ∧ y2 < sy ∧ sy < ym - 4 then some (.N, .N)
      else if dx = 8 ∧ sy = ym - 4 then some (.N, .E)
      else if 9 ≤ dx ∧ sy = ym - 4 then some (.E, .E)
      else if sy = ym then some (.W, .W)
      else if sy = ym + 4 then some (.E, .E)
      else none

/-- Recursive planar wire specification `S(Φ_x)` for subformula `(qs, f)` placed at `(xL, ym)`. -/
def subWireSpec (xL ym : Nat) : (qs : List Bool) → Formula qs.length → WireSpec
  | [], f, sx, sy => leafWireSpec xL ym (f.eval Fin.elim0) sx sy
  | q :: qs, f, sx, sy =>
      let wSub := boxW qs.length
      let hSub := boxH qs.length
      let xL0 := xL + 4
      let xR0 := xL0 + wSub
      let xL1 := xR0 + 16
      let xR1 := xL1 + wSub
      let xR := xR1 + 12
      if sx < xL ∨ xR ≤ sx then none
      else if sx < xL0 then
        if sy = ym then some (.E, .E) else none
      else if sx < xR0 then
        subWireSpec xL0 ym qs (f.restrict false) sx sy
      else if sx < xL1 then
        gapWireSpec xR0 ym hSub q sx sy
      else if sx < xR1 then
        match archWireSpec xL1 xR1 ym hSub q sx sy with
        | some p => some p
        | none =>
            if ym - hSub ≤ sy ∧ sy ≤ ym + hSub then
              subWireSpec xL1 ym qs (f.restrict true) sx sy
            else none
      else
        rightWireSpec xR1 ym hSub q sx sy

/-- Full `Fig. 6` wire specification for prenex QBF `(qs, f)` on `{0 .. gridPow qs.length - 1}^2`:
origin wire `(0, 0) -> (4, ym)` + `subWireSpec 4 ym qs f` + root right extensions `[xR, xR+2]`. -/
def qbfWireSpec (qs : List Bool) (f : Formula qs.length) (sx sy : Nat) : Option (Dir × Dir) :=
  let n := qs.length
  let ym := yMid n
  let xR := 4 + boxW n
  if sx < 4 then
    if sx = 0 then
      if sy < ym then some (.N, .N)
      else if sy = ym then some (.N, .E)
      else none
    else if sy = ym then some (.E, .E)
    else none
  else if sx < xR then
    subWireSpec 4 ym qs f sx sy
  else if sx ≤ xR + 2 then
    if sy = ym + 4 then some (.E, .E)
    else if sy = ym then some (.W, .W)
    else if sy = ym - 4 then some (.E, .E)
    else none
  else none

/-- Explicit `YES` Brouwer solution square at the bottom outgoing terminal of `S(Φ)`. -/
def yesSquare (n : Nat) : Nat × Nat :=
  (4 + boxW n + 3, yMid n - 4)

/-- Explicit `NO` Brouwer solution square at the top outgoing terminal of `S(Φ)`. -/
def noSquare (n : Nat) : Nat × Nat :=
  (4 + boxW n + 3, yMid n + 4)

/-- Explicit `IN_M` Brouwer solution square at the middle incoming source terminal of `S(Φ)`. -/
def inmSquare (n : Nat) : Nat × Nat :=
  (4 + boxW n + 3, yMid n)

/-- The three solution terminals `yesSquare n`, `noSquare n`, and `inmSquare n` are pairwise distinct. -/
theorem terminals_pairwise_ne (n : Nat) :
    yesSquare n ≠ noSquare n ∧ yesSquare n ≠ inmSquare n ∧ inmSquare n ≠ noSquare n := by
  simp [yesSquare, noSquare, inmSquare, yMid]

/-! ## Section 2: Support, Collar, Consistency, and Zero-Spurious-Solutions Invariants -/

-- Helper to split `if P then some a else b = some v` without exponential `simp` steps.
private theorem if_some_eq_some {α : Type} {P : Prop} [Decidable P] {a : α} {b : Option α} {v : α}
    (h : (if P then some a else b) = some v) : (P ∧ a = v) ∨ b = some v := by
  by_cases hp : P
  · simp only [hp, ↓reduceIte, Option.some.injEq] at h; exact Or.inl ⟨hp, h⟩
  · simp only [hp, ↓reduceIte] at h; exact Or.inr h

/-- Support bounds for `leafWireSpec`. -/
theorem leafWireSpec_support {xL ym : Nat} (_hy : 4 ≤ ym) {sat : Bool} {sx sy : Nat}
    {dI dO : Dir} (h : leafWireSpec xL ym sat sx sy = some (dI, dO)) :
    xL ≤ sx ∧ sx < xL + 12 ∧ ym - 4 ≤ sy ∧ sy ≤ ym + 4 ∧ dO ≠ dI.opp := by
  by_cases hbx : sx < xL ∨ xL + 12 ≤ sx
  · simp only [leafWireSpec, hbx, ↓reduceIte] at h; cases h
  · simp only [leafWireSpec, hbx, ↓reduceIte] at h
    cases sat <;> simp only [↓reduceIte, Bool.false_eq_true] at h
    all_goals
      repeat (rcases if_some_eq_some h with ⟨hp, hEq⟩ | h; {
        cases hEq; exact ⟨by omega, by omega, by omega, by omega, by decide⟩ })
      cases h

/-- Support bounds for `gapWireSpec`. -/
theorem gapWireSpec_support {xR0 ym hSub : Nat} (hy : hSub + 8 ≤ ym) {q : Bool} {sx sy : Nat}
    {dI dO : Dir} (h : gapWireSpec xR0 ym hSub q sx sy = some (dI, dO)) :
    xR0 ≤ sx ∧ sx < xR0 + 16 ∧ ym - (hSub + 8) ≤ sy ∧ sy ≤ ym + (hSub + 8) ∧ dO ≠ dI.opp := by
  by_cases hbx : sx < xR0 ∨ xR0 + 16 ≤ sx
  · simp only [gapWireSpec, hbx, ↓reduceIte] at h; cases h
  · simp only [gapWireSpec, hbx, ↓reduceIte] at h
    cases q <;> simp only [Bool.not_false, Bool.not_true, ↓reduceIte, Bool.false_eq_true] at h
    all_goals
      repeat (rcases if_some_eq_some h with ⟨hp, hEq⟩ | h; {
        cases hEq; exact ⟨by omega, by omega, by omega, by omega, by decide⟩ })
      cases h

/-- Support bounds for `archWireSpec`. -/
theorem archWireSpec_support {xL1 xR1 ym hSub : Nat} (hy : hSub + 8 ≤ ym) {q : Bool} {sx sy : Nat}
    {dI dO : Dir} (h : archWireSpec xL1 xR1 ym hSub q sx sy = some (dI, dO)) :
    xL1 ≤ sx ∧ sx < xR1 ∧ ym - (hSub + 8) ≤ sy ∧ sy ≤ ym + (hSub + 8) ∧
    (sy ≤ ym - hSub - 4 ∨ ym + hSub + 4 ≤ sy) ∧ dO ≠ dI.opp := by
  by_cases hbx : sx < xL1 ∨ xR1 ≤ sx
  · simp only [archWireSpec, hbx, ↓reduceIte] at h; cases h
  · simp only [archWireSpec, hbx, ↓reduceIte] at h
    cases q <;> simp only [Bool.not_false, Bool.not_true, ↓reduceIte, Bool.false_eq_true] at h
    · rcases if_some_eq_some h with ⟨hp, hEq⟩ | h
      · cases hEq; exact ⟨by omega, by omega, by omega, by omega, by omega, by decide⟩
      · rcases if_some_eq_some h with ⟨hp, hEq⟩ | h
        · cases hEq; exact ⟨by omega, by omega, by omega, by omega, by omega, by decide⟩
        · cases h
    · rcases if_some_eq_some h with ⟨hp, hEq⟩ | h
      · cases hEq; exact ⟨by omega, by omega, by omega, by omega, by omega, by decide⟩
      · rcases if_some_eq_some h with ⟨hp, hEq⟩ | h
        · cases hEq; exact ⟨by omega, by omega, by omega, by omega, by omega, by decide⟩
        · cases h

/-- Support bounds for `rightWireSpec`. -/
theorem rightWireSpec_support {xR1 ym hSub : Nat} (hy : hSub + 8 ≤ ym) {q : Bool} {sx sy : Nat}
    {dI dO : Dir} (h : rightWireSpec xR1 ym hSub q sx sy = some (dI, dO)) :
    xR1 ≤ sx ∧ sx < xR1 + 12 ∧ ym - (hSub + 8) ≤ sy ∧ sy ≤ ym + (hSub + 8) ∧ dO ≠ dI.opp := by
  by_cases hbx : sx < xR1 ∨ xR1 + 12 ≤ sx
  · simp only [rightWireSpec, hbx, ↓reduceIte] at h; cases h
  · simp only [rightWireSpec, hbx, ↓reduceIte] at h
    cases q <;> simp only [Bool.not_false, Bool.not_true, ↓reduceIte, Bool.false_eq_true] at h
    all_goals
      repeat (rcases if_some_eq_some h with ⟨hp, hEq⟩ | h; {
        cases hEq; exact ⟨by omega, by omega, by omega, by omega, by decide⟩ })
      cases h

/-- Support bounds for `subWireSpec`: every active wire square lies inside
`[xL, xL + boxW qs.length) × [ym - boxH qs.length, ym + boxH qs.length]` with `dO ≠ dI.opp`. -/
theorem subWireSpec_support {xL ym : Nat} :
    ∀ (qs : List Bool) (f : Formula qs.length) (_hy : boxH qs.length + 4 ≤ ym)
      {sx sy : Nat} {dI dO : Dir},
      subWireSpec xL ym qs f sx sy = some (dI, dO) →
      xL ≤ sx ∧ sx < xL + boxW qs.length ∧
      ym - boxH qs.length ≤ sy ∧ sy ≤ ym + boxH qs.length ∧ dO ≠ dI.opp
  | [], f, hy, sx, sy, dI, dO, h => by
      have h' := leafWireSpec_support (by unfold boxH at hy; omega) h
      simpa [boxW_zero, boxH] using h'
  | q :: qs, f, hy, sx, sy, dI, dO, h => by
      unfold subWireSpec at h
      dsimp only at h
      have hbw := boxW_succ qs.length
      have hbh := boxH_succ qs.length
      simp only [List.length_cons] at hy ⊢
      have hy_sub : boxH qs.length + 4 ≤ ym := by omega
      have h12 : 12 ≤ boxW qs.length := twelve_le_boxW qs.length
      by_cases hbx : sx < xL ∨ xL + 4 + boxW qs.length + 16 + boxW qs.length + 12 ≤ sx
      · simp only [hbx, ↓reduceIte] at h; cases h
      · simp only [hbx, ↓reduceIte] at h
        by_cases hc1 : sx < xL + 4
        · simp only [hc1, ↓reduceIte] at h
          rcases if_some_eq_some h with ⟨hsy, hEq⟩ | hnone
          · cases hEq; exact ⟨by omega, by omega, by omega, by omega, by decide⟩
          · cases hnone
        · simp only [hc1, ↓reduceIte] at h
          by_cases hc2 : sx < xL + 4 + boxW qs.length
          · simp only [hc2, ↓reduceIte] at h
            have ih := subWireSpec_support (xL := xL + 4) qs (f.restrict false) hy_sub h
            exact ⟨by omega, by omega, by omega, by omega, ih.2.2.2.2⟩
          · simp only [hc2, ↓reduceIte] at h
            by_cases hc3 : sx < xL + 4 + boxW qs.length + 16
            · simp only [hc3, ↓reduceIte] at h
              have hg := gapWireSpec_support (by omega) h
              exact ⟨by omega, by omega, by omega, by omega, hg.2.2.2.2⟩
            · simp only [hc3, ↓reduceIte] at h
              by_cases hc4 : sx < xL + 4 + boxW qs.length + 16 + boxW qs.length
              · simp only [hc4, ↓reduceIte] at h
                cases ha : archWireSpec (xL + 4 + boxW qs.length + 16)
                    (xL + 4 + boxW qs.length + 16 + boxW qs.length) ym (boxH qs.length) q sx sy with
                | some p =>
                    simp only [ha] at h; cases h
                    have has := archWireSpec_support (by omega) ha
                    exact ⟨by omega, by omega, by omega, by omega, has.2.2.2.2.2⟩
                | none =>
                    simp only [ha] at h
                    by_cases hys : ym - boxH qs.length ≤ sy ∧ sy ≤ ym + boxH qs.length
                    · simp only [hys] at h
                      have ih := subWireSpec_support
                        (xL := xL + 4 + boxW qs.length + 16) qs (f.restrict true) hy_sub h
                      exact ⟨by omega, by omega, by omega, by omega, ih.2.2.2.2⟩
                    · simp only [hys, ↓reduceIte] at h; cases h
              · simp only [hc4, ↓reduceIte] at h
                have hr := rightWireSpec_support (by omega) h
                exact ⟨by omega, by omega, by omega, by omega, hr.2.2.2.2⟩

-- Left collar of `leafWireSpec`.
private theorem leafWireSpec_left_collar {xL ym : Nat} (hy : 4 ≤ ym) {sat : Bool} {sx sy : Nat}
    (hx0 : xL ≤ sx) (hx1 : sx < xL + 4) :
    leafWireSpec xL ym sat sx sy = if sy = ym then some (.E, .E) else none := by
  have hnot : ¬ (sx < xL ∨ xL + 12 ≤ sx) := by omega
  have hdx : sx - xL < 4 := by omega
  simp only [leafWireSpec, hnot, ↓reduceIte]
  cases sat <;> simp only [↓reduceIte, Bool.false_eq_true]
  all_goals
    by_cases hsy : sy = ym
    · subst hsy; simp only [hdx, true_and, ↓reduceIte]
    · simp only [hsy, and_false, ↓reduceIte]
      repeat (split; · omega)
      rfl

-- Right collar of `leafWireSpec`.
private theorem leafWireSpec_right_collar {xL ym : Nat} (hy : 4 ≤ ym) {sat : Bool} {sx sy : Nat}
    (hx0 : xL + 9 ≤ sx) (hx1 : sx < xL + 12) :
    leafWireSpec xL ym sat sx sy =
      if sy = ym + 4 then some (.E, .E)
      else if sy = ym then some (.W, .W)
      else if sy = ym - 4 then some (.E, .E)
      else none := by
  have hnot : ¬ (sx < xL ∨ xL + 12 ≤ sx) := by omega
  have hdx9 : 9 ≤ sx - xL := by omega
  have hdx5 : 5 ≤ sx - xL := by omega
  have hdx_nlt4 : ¬ (sx - xL < 4) := by omega
  have hdx_ne4 : sx - xL ≠ 4 := by omega
  have hdx_ne8 : sx - xL ≠ 8 := by omega
  simp only [leafWireSpec, hnot, ↓reduceIte]
  cases sat <;> simp only [↓reduceIte, Bool.false_eq_true]
  · simp only [hdx_nlt4, hdx_ne4, hdx_ne8, hdx5, hdx9, false_and, true_and, ↓reduceIte]
  · simp only [hdx_nlt4, hdx_ne4, hdx_ne8, hdx5, hdx9, false_and, true_and, ↓reduceIte]
    by_cases hp : sy = ym + 4
    · have h1 : ym + 4 ≠ ym - 4 := by omega
      have h2 : ym + 4 ≠ ym := by omega
      simp only [hp, h1, h2, ↓reduceIte]
    · by_cases hm : sy = ym
      · have h1 : ym ≠ ym - 4 := by omega
        have h2 : ym ≠ ym + 4 := by omega
        simp only [hm, h1, h2, ↓reduceIte]
      · simp only [hp, hm, ↓reduceIte]

-- Right collar of `rightWireSpec`.
private theorem rightWireSpec_right_collar {xR1 ym hSub : Nat} (_hy : hSub + 8 ≤ ym)
    (_hh4 : 4 ≤ hSub) {q : Bool} {sx sy : Nat}
    (hx0 : xR1 + 9 ≤ sx) (hx1 : sx < xR1 + 12) :
    rightWireSpec xR1 ym hSub q sx sy =
      if sy = ym + 4 then some (.E, .E)
      else if sy = ym then some (.W, .W)
      else if sy = ym - 4 then some (.E, .E)
      else none := by
  have hnot : ¬ (sx < xR1 ∨ xR1 + 12 ≤ sx) := by omega
  have hdx9 : 9 ≤ sx - xR1 := by omega
  have hdx_nlt4 : ¬ (sx - xR1 < 4) := by omega
  have hdx_ne4 : sx - xR1 ≠ 4 := by omega
  have hdx_nlt8 : ¬ (sx - xR1 < 8) := by omega
  have hdx_ne8 : sx - xR1 ≠ 8 := by omega
  simp only [rightWireSpec, hnot, ↓reduceIte]
  cases q <;> simp only [Bool.not_false, Bool.not_true, ↓reduceIte, Bool.false_eq_true]
  · simp only [hdx_nlt4, hdx_ne4, hdx_nlt8, hdx_ne8, hdx9, false_and, true_and, ↓reduceIte]
  · simp only [hdx_nlt4, hdx_ne4, hdx_nlt8, hdx_ne8, hdx9, false_and, true_and, ↓reduceIte]
    by_cases hp : sy = ym + 4
    · have h1 : ym + 4 ≠ ym - 4 := by omega
      have h2 : ym + 4 ≠ ym := by omega
      simp only [hp, h1, h2, ↓reduceIte]
    · by_cases hm : sy = ym
      · have h1 : ym ≠ ym - 4 := by omega
        have h2 : ym ≠ ym + 4 := by omega
        simp only [hm, h1, h2, ↓reduceIte]
      · simp only [hp, hm, ↓reduceIte]

/-- Left and right `3`-column interface collar lemma for `subWireSpec`:
- Left collar `xL ≤ sx < xL + 4`: only `(sx, ym)` is active (`some (.E, .E)`).
- Right collar `xL + boxW qs.length - 3 ≤ sx < xL + boxW qs.length`: only `ym + 4` (`(.E, .E)`),
  `ym` (`(.W, .W)`), and `ym - 4` (`(.E, .E)`) are active. -/
theorem subWireSpec_collar :
    ∀ (qs : List Bool) (f : Formula qs.length) (xL ym : Nat) (_hy : boxH qs.length + 4 ≤ ym),
      (∀ sx sy, xL ≤ sx → sx < xL + 4 →
        subWireSpec xL ym qs f sx sy = (if sy = ym then some (.E, .E) else none)) ∧
      (∀ sx sy, xL + boxW qs.length - 3 ≤ sx → sx < xL + boxW qs.length →
        subWireSpec xL ym qs f sx sy =
          if sy = ym + 4 then some (.E, .E)
          else if sy = ym then some (.W, .W)
          else if sy = ym - 4 then some (.E, .E)
          else none)
  | [], f, xL, ym, hy => by
      have hy4 : 4 ≤ ym := by unfold boxH at hy; omega
      refine ⟨fun sx sy hx0 hx1 => leafWireSpec_left_collar hy4 hx0 hx1,
        fun sx sy hx0 hx1 => ?_⟩
      have hbw : boxW ([] : List Bool).length = 12 := rfl
      rw [hbw] at hx0 hx1
      exact leafWireSpec_right_collar hy4 (by omega) hx1
  | q :: qs, f, xL, ym, hy => by
      have hbw := boxW_succ qs.length
      have hbh := boxH_succ qs.length
      simp only [List.length_cons] at hy
      have hy_sub : boxH qs.length + 8 ≤ ym := by omega
      have h12 : 12 ≤ boxW qs.length := twelve_le_boxW qs.length
      have hh4 : 4 ≤ boxH qs.length := by unfold boxH; omega
      refine ⟨fun sx sy hx0 hx1 => ?_, fun sx sy hx0 hx1 => ?_⟩
      · unfold subWireSpec
        dsimp only
        have h1 : ¬ (sx < xL ∨ xL + 4 + boxW qs.length + 16 + boxW qs.length + 12 ≤ sx) := by
          omega
        have h2 : sx < xL + 4 := hx1
        simp only [h1, h2, ↓reduceIte]
      · unfold subWireSpec
        dsimp only
        simp only [List.length_cons, hbw] at hx0 hx1
        have h1 : ¬ (sx < xL ∨ xL + 4 + boxW qs.length + 16 + boxW qs.length + 12 ≤ sx) := by
          omega
        have h2 : ¬ (sx < xL + 4) := by omega
        have h3 : ¬ (sx < xL + 4 + boxW qs.length) := by omega
        have h4 : ¬ (sx < xL + 4 + boxW qs.length + 16) := by omega
        have h5 : ¬ (sx < xL + 4 + boxW qs.length + 16 + boxW qs.length) := by omega
        simp only [h1, h2, h3, h4, h5, ↓reduceIte]
        exact rightWireSpec_right_collar hy_sub hh4 (by omega) (by omega)

/-! ### Finite-Slice Verification of Local Wire Consistency & Non-Trichromaticity -/

private def optColorPairOK (a b : Option Color) : Bool :=
  match a, b with
  | some x, some y => x == y
  | _, _ => true

private theorem optColorPairOK_spec {a b : Option Color} {x y : Color}
    (h : optColorPairOK a b = true) (ha : a = some x) (hb : b = some y) : x = y := by
  rw [ha, hb] at h; simpa [optColorPairOK] using h

-- Local `3 × 3` wire consistency and non-mixed exterior square checks.
private def winCellOK (W : WireSpec) (checkExt : Bool) (qx qy : Nat) : Bool :=
  let vcons :=
    match W qx qy with
    | none => true
    | some p1 =>
        (List.finRange 2).all fun ox =>
          (List.finRange 2).all fun oy =>
            let vx := qx + ox.val; let vy := qy + oy.val
            (List.finRange 2).all fun ox2 =>
              (List.finRange 2).all fun oy2 =>
                if ox2.val ≤ vx && oy2.val ≤ vy then
                  match W (vx - ox2.val) (vy - oy2.val) with
                  | none => true
                  | some p2 =>
                      localCornerColor p1.1 p1.2 ox oy == localCornerColor p2.1 p2.2 ox2 oy2
                else true
  let ext :=
    if !checkExt then true
    else match W qx qy with
      | some _ => true
      | none =>
          let v00 := wireOverlayOpt W qx qy
          let v10 := wireOverlayOpt W (qx + 1) qy
          let v01 := wireOverlayOpt W qx (qy + 1)
          let v11 := wireOverlayOpt W (qx + 1) (qy + 1)
          optColorPairOK v00 v10 && optColorPairOK v00 v01 && optColorPairOK v00 v11 &&
            optColorPairOK v10 v01 && optColorPairOK v10 v11 && optColorPairOK v01 v11
  vcons && ext

private def sqConsistent (W : WireSpec) (qx qy : Nat) : Prop :=
  ∀ (ox oy ox2 oy2 : Fin 2) (dI1 dO1 dI2 dO2 : Dir),
    W qx qy = some (dI1, dO1) →
    ox2.val ≤ qx + ox.val → oy2.val ≤ qy + oy.val →
    W (qx + ox.val - ox2.val) (qy + oy.val - oy2.val) = some (dI2, dO2) →
    localCornerColor dI1 dO1 ox oy = localCornerColor dI2 dO2 ox2 oy2

private def sqNonMixed (W : WireSpec) (qx qy : Nat) : Prop :=
  W qx qy = none →
  ∀ (oxA oyA oxB oyB : Fin 2) (cA cB : Color),
    wireOverlayOpt W (qx + oxA.val) (qy + oyA.val) = some cA →
    wireOverlayOpt W (qx + oxB.val) (qy + oyB.val) = some cB →
    cA = cB

private theorem sqConsistent_of_winCellOK {W : WireSpec} {b : Bool} {qx qy : Nat}
    (h : winCellOK W b qx qy = true) : sqConsistent W qx qy := by
  intro ox oy ox2 oy2 dI1 dO1 dI2 dO2 h1 hx hy h2
  unfold winCellOK at h
  simp only [Bool.and_eq_true] at h
  have hv := h.1
  rw [h1] at hv
  have h1' := List.all_eq_true.mp hv ox (List.mem_finRange _)
  have h2' := List.all_eq_true.mp h1' oy (List.mem_finRange _)
  have h3' := List.all_eq_true.mp h2' ox2 (List.mem_finRange _)
  have h4' := List.all_eq_true.mp h3' oy2 (List.mem_finRange _)
  dsimp only at h4'
  have hcond : decide (ox2.val ≤ qx + ox.val) = true ∧ decide (oy2.val ≤ qy + oy.val) = true :=
    ⟨decide_eq_true hx, decide_eq_true hy⟩
  simp only [hcond] at h4'
  rw [h2] at h4'
  simpa using h4'

private def get4 {α : Type} (v00 v10 v01 v11 : α) (ox oy : Fin 2) : α :=
  match ox.val, oy.val with
  | 0, 0 => v00
  | 1, 0 => v10
  | 0, 1 => v01
  | _, _ => v11

private theorem all4_opt_eq {v00 v10 v01 v11 : Option Color}
    (h : (optColorPairOK v00 v10 && optColorPairOK v00 v01 && optColorPairOK v00 v11 &&
      optColorPairOK v10 v01 && optColorPairOK v10 v11 && optColorPairOK v01 v11) = true)
    {oxA oyA oxB oyB : Fin 2} {cA cB : Color}
    (hA : get4 v00 v10 v01 v11 oxA oyA = some cA)
    (hB : get4 v00 v10 v01 v11 oxB oyB = some cB) : cA = cB := by
  simp only [Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨h01, h02⟩, h03⟩, h12⟩, h13⟩, h23⟩
  rcases (by omega : oxA.val = 0 ∨ oxA.val = 1) with ha | ha <;>
  rcases (by omega : oyA.val = 0 ∨ oyA.val = 1) with hb | hb <;>
  rcases (by omega : oxB.val = 0 ∨ oxB.val = 1) with hc | hc <;>
  rcases (by omega : oyB.val = 0 ∨ oyB.val = 1) with hd | hd <;>
  · simp only [get4, ha, hb, hc, hd] at hA hB
    first
      | (rw [hA] at hB; cases hB; rfl)
      | exact optColorPairOK_spec h01 hA hB
      | exact optColorPairOK_spec h02 hA hB
      | exact optColorPairOK_spec h03 hA hB
      | exact optColorPairOK_spec h12 hA hB
      | exact optColorPairOK_spec h13 hA hB
      | exact optColorPairOK_spec h23 hA hB
      | exact (optColorPairOK_spec h01 hB hA).symm
      | exact (optColorPairOK_spec h02 hB hA).symm
      | exact (optColorPairOK_spec h03 hB hA).symm
      | exact (optColorPairOK_spec h12 hB hA).symm
      | exact (optColorPairOK_spec h13 hB hA).symm
      | exact (optColorPairOK_spec h23 hB hA).symm

private theorem get4_wireOverlayOpt (W : WireSpec) (qx qy : Nat) (ox oy : Fin 2) :
    get4 (wireOverlayOpt W qx qy) (wireOverlayOpt W (qx + 1) qy)
      (wireOverlayOpt W qx (qy + 1)) (wireOverlayOpt W (qx + 1) (qy + 1)) ox oy =
    wireOverlayOpt W (qx + ox.val) (qy + oy.val) := by
  rcases ox with ⟨_ | _ | _, _⟩ <;> rcases oy with ⟨_ | _ | _, _⟩ <;> simp [get4] <;> omega

private theorem sqNonMixed_of_winCellOK {W : WireSpec} {qx qy : Nat}
    (h : winCellOK W true qx qy = true) : sqNonMixed W qx qy := by
  intro hnone oxA oyA oxB oyB cA cB hA hB
  unfold winCellOK at h
  simp only [Bool.and_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
  have he := h.2
  rw [hnone] at he
  dsimp only at he
  rw [← get4_wireOverlayOpt W qx qy oxA oyA] at hA
  rw [← get4_wireOverlayOpt W qx qy oxB oyB] at hB
  exact all4_opt_eq he hA hB

private theorem wireVertexConsistent_of_sqConsistent (W : WireSpec)
    (h : ∀ qx qy, sqConsistent W qx qy) : WireVertexConsistent W := by
  intro sx1 sy1 sx2 sy2 vx vy dI1 dO1 dI2 dO2 h1 h2 hx1 hy1 hx2 hy2
  let ox : Fin 2 := ⟨vx - sx1, by omega⟩
  let oy : Fin 2 := ⟨vy - sy1, by omega⟩
  let ox2 : Fin 2 := ⟨vx - sx2, by omega⟩
  let oy2 : Fin 2 := ⟨vy - sy2, by omega⟩
  have hpx : sx1 + ox.val - ox2.val = sx2 := by simp [ox, ox2]; omega
  have hpy : sy1 + oy.val - oy2.val = sy2 := by simp [oy, oy2]; omega
  have hleX : ox2.val ≤ sx1 + ox.val := by simp [ox, ox2]; omega
  have hleY : oy2.val ≤ sy1 + oy.val := by simp [oy, oy2]; omega
  have hc := h sx1 sy1 ox oy ox2 oy2 dI1 dO1 dI2 dO2 h1 hleX hleY (by rw [hpx, hpy]; exact h2)
  simpa [ox, oy, ox2, oy2] using hc

private theorem wireOverlayOpt_local_eq {W1 W2 : WireSpec} {qx qy rx ry : Nat}
    (hqx : 1 ≤ qx) (hqy : 1 ≤ qy) (hrx : 1 ≤ rx) (hry : 1 ≤ ry)
    (hloc : ∀ dx dy : Nat, dx ≤ 2 → dy ≤ 2 →
      W1 (qx - 1 + dx) (qy - 1 + dy) = W2 (rx - 1 + dx) (ry - 1 + dy)) :
    ∀ ox oy : Fin 2,
      wireOverlayOpt W1 (qx + ox.val) (qy + oy.val) =
      wireOverlayOpt W2 (rx + ox.val) (ry + oy.val) := by
  intro ox oy
  have hvx1 : 1 ≤ qx + ox.val := by omega
  have hvy1 : 1 ≤ qy + oy.val := by omega
  have hvx2 : 1 ≤ rx + ox.val := by omega
  have hvy2 : 1 ≤ ry + oy.val := by omega
  have e00 : W1 (qx + ox.val) (qy + oy.val) = W2 (rx + ox.val) (ry + oy.val) := by
    have a1 : qx - 1 + (1 + ox.val) = qx + ox.val := by omega
    have a2 : rx - 1 + (1 + ox.val) = rx + ox.val := by omega
    have b1 : qy - 1 + (1 + oy.val) = qy + oy.val := by omega
    have b2 : ry - 1 + (1 + oy.val) = ry + oy.val := by omega
    simpa [a1, a2, b1, b2] using hloc (1 + ox.val) (1 + oy.val) (by omega) (by omega)
  have e10 : W1 (qx + ox.val - 1) (qy + oy.val) = W2 (rx + ox.val - 1) (ry + oy.val) := by
    have hdx : ox.val ≤ 2 := by omega
    have hdy : 1 + oy.val ≤ 2 := by omega
    have a1 : qx - 1 + ox.val = qx + ox.val - 1 := by omega
    have a2 : rx - 1 + ox.val = rx + ox.val - 1 := by omega
    have b1 : qy - 1 + (1 + oy.val) = qy + oy.val := by omega
    have b2 : ry - 1 + (1 + oy.val) = ry + oy.val := by omega
    simpa [a1, a2, b1, b2] using hloc ox.val (1 + oy.val) hdx hdy
  have e01 : W1 (qx + ox.val) (qy + oy.val - 1) = W2 (rx + ox.val) (ry + oy.val - 1) := by
    have hdx : 1 + ox.val ≤ 2 := by omega
    have hdy : oy.val ≤ 2 := by omega
    have a1 : qx - 1 + (1 + ox.val) = qx + ox.val := by omega
    have a2 : rx - 1 + (1 + ox.val) = rx + ox.val := by omega
    have b1 : qy - 1 + oy.val = qy + oy.val - 1 := by omega
    have b2 : ry - 1 + oy.val = ry + oy.val - 1 := by omega
    simpa [a1, a2, b1, b2] using hloc (1 + ox.val) oy.val hdx hdy
  have e11 : W1 (qx + ox.val - 1) (qy + oy.val - 1) =
      W2 (rx + ox.val - 1) (ry + oy.val - 1) := by
    have a1 : qx - 1 + ox.val = qx + ox.val - 1 := by omega
    have a2 : rx - 1 + ox.val = rx + ox.val - 1 := by omega
    have b1 : qy - 1 + oy.val = qy + oy.val - 1 := by omega
    have b2 : ry - 1 + oy.val = ry + oy.val - 1 := by omega
    simpa [a1, a2, b1, b2] using hloc ox.val oy.val (by omega) (by omega)
  simp [wireOverlayOpt, hvx1, hvy1, hvx2, hvy2, e00, e10, e01, e11]

private theorem local3x3_transport {W1 W2 : WireSpec} {qx qy rx ry : Nat}
    (hqx : 1 ≤ qx) (hqy : 1 ≤ qy) (hrx : 1 ≤ rx) (hry : 1 ≤ ry)
    (hloc : ∀ dx dy : Nat, dx ≤ 2 → dy ≤ 2 →
      W1 (qx - 1 + dx) (qy - 1 + dy) = W2 (rx - 1 + dx) (ry - 1 + dy)) :
    (sqConsistent W2 rx ry → sqConsistent W1 qx qy) ∧
    (sqNonMixed W2 rx ry → sqNonMixed W1 qx qy) := by
  have hc0 : W1 qx qy = W2 rx ry := by
    have := hloc 1 1 (by omega) (by omega)
    simpa [Nat.sub_add_cancel hqx, Nat.sub_add_cancel hqy,
      Nat.sub_add_cancel hrx, Nat.sub_add_cancel hry] using this
  refine ⟨fun hcon ox oy ox2 oy2 dI1 dO1 dI2 dO2 h1 _ _ h2 => ?_,
    fun hnm hnone oxA oyA oxB oyB cA cB hA hB => ?_⟩
  · have dxle : 1 + ox.val - ox2.val ≤ 2 := by omega
    have dyle : 1 + oy.val - oy2.val ≤ 2 := by omega
    have a1 : qx - 1 + (1 + ox.val - ox2.val) = qx + ox.val - ox2.val := by omega
    have a2 : rx - 1 + (1 + ox.val - ox2.val) = rx + ox.val - ox2.val := by omega
    have b1 : qy - 1 + (1 + oy.val - oy2.val) = qy + oy.val - oy2.val := by omega
    have b2 : ry - 1 + (1 + oy.val - oy2.val) = ry + oy.val - oy2.val := by omega
    have heq := hloc (1 + ox.val - ox2.val) (1 + oy.val - oy2.val) dxle dyle
    rw [a1, a2, b1, b2] at heq
    exact hcon ox oy ox2 oy2 dI1 dO1 dI2 dO2 (hc0 ▸ h1) (by omega) (by omega) (heq ▸ h2)
  · have eA := wireOverlayOpt_local_eq hqx hqy hrx hry hloc oxA oyA
    have eB := wireOverlayOpt_local_eq hqx hqy hrx hry hloc oxB oyB
    exact hnm (hc0 ▸ hnone) oxA oyA oxB oyB cA cB (eA ▸ hA) (eB ▸ hB)

private theorem sqConsistent_and_nonMixed_of_none3x3 {W : WireSpec} {qx qy : Nat}
    (hnone : ∀ dx dy : Nat, dx ≤ 2 → dy ≤ 2 → W (qx - 1 + dx) (qy - 1 + dy) = none) :
    sqConsistent W qx qy ∧ sqNonMixed W qx qy := by
  refine ⟨fun _ _ _ _ _ _ _ _ h1 _ _ _ => ?_, fun _ oxA oyA _ _ cA _ hA _ => ?_⟩
  · have hxy := hnone (if qx = 0 then 0 else 1) (if qy = 0 then 0 else 1)
      (by split_ifs <;> omega) (by split_ifs <;> omega)
    have ax : qx - 1 + (if qx = 0 then 0 else 1) = qx := by split_ifs <;> omega
    have ay : qy - 1 + (if qy = 0 then 0 else 1) = qy := by split_ifs <;> omega
    rw [ax, ay, h1] at hxy; cases hxy
  · obtain ⟨sx, sy, _, _, hw, hbd, _⟩ := wireOverlayOpt_eq_some_iff _ _ _ _ hA
    have hxy := hnone (if qx = 0 then sx else sx + 1 - qx) (if qy = 0 then sy else sy + 1 - qy)
      (by split_ifs <;> omega) (by split_ifs <;> omega)
    have ax : qx - 1 + (if qx = 0 then sx else sx + 1 - qx) = sx := by split_ifs <;> omega
    have ay : qy - 1 + (if qy = 0 then sy else sy + 1 - qy) = sy := by split_ifs <;> omega
    rw [ax, ay, hw] at hxy; cases hxy

-- Finite check on the leaf window (`20 × 17`) excluding `(3,16), (16,12), (16,16), (16,20)`.
private theorem leaf_window_ok :
    (List.finRange 2).all (fun sat =>
      (List.range 20).all fun qx =>
        (List.range 17).all fun iy =>
          winCellOK (leafWireSpec 4 16 (sat.val == 1))
            (!((qx, 8 + iy) == (3, 16) || (qx, 8 + iy) == (16, 12) ||
              (qx, 8 + iy) == (16, 16) || (qx, 8 + iy) == (16, 20)))
            qx (8 + iy)) = true := by
  decide

-- Relative combined `q :: qs` outer-frame specification (`Left + Gap + Arch + Right`) where
-- child `0` and child `1` are represented by collar stubs at `ym = 24, h = 4`.
private def frameWireSpec (q : Bool) (sx sy : Nat) : Option (Dir × Dir) :=
  let xL := 8; let ym := 24; let wSub := 12; let h := 4
  let xL0 := xL + 4; let xR0 := xL0 + wSub; let xL1 := xR0 + 16; let xR1 := xL1 + wSub; let xR := xR1 + 12
  if sx < xL ∨ xR ≤ sx then none
  else if sx < xL0 then (if sy = ym then some (.E, .E) else none)
  else if sx < xR0 then
    if sx < xL0 + 4 then (if sy = ym then some (.E, .E) else none)
    else if xR0 - 3 ≤ sx then
      if sy = ym + 4 then some (.E, .E)
      else if sy = ym then some (.W, .W)
      else if sy = ym - 4 then some (.E, .E)
      else none
    else none
  else if sx < xL1 then gapWireSpec xR0 ym h q sx sy
  else if sx < xR1 then
    match archWireSpec xL1 xR1 ym h q sx sy with
    | some p => some p
    | none =>
        if sx < xL1 + 4 then (if sy = ym then some (.E, .E) else none)
        else if xR1 - 3 ≤ sx then
          if sy = ym + 4 then some (.E, .E)
          else if sy = ym then some (.W, .W)
          else if sy = ym - 4 then some (.E, .E)
          else none
        else none
  else rightWireSpec xR1 ym h q sx sy

private theorem frame_left_ok :
    (List.range 8).all (fun ix =>
      let qx := 7 + ix
      (List.range 11).all fun iy =>
        winCellOK (frameWireSpec false) (!((qx, 19 + iy) == (7, 24))) qx (19 + iy)) = true := by
  decide

private theorem frame_gap_ok :
    (List.finRange 2).all (fun q =>
      let W := frameWireSpec (q.val == 1)
      (List.range 21).all fun ix =>
        let qx := 22 + ix
        (List.range 29).all fun iy =>
          winCellOK W true qx (10 + iy)) = true := by
  decide

private theorem frame_right_ok :
    (List.finRange 2).all (fun q =>
      (List.range 15).all fun ix =>
        (List.range 29).all fun iy =>
          winCellOK (frameWireSpec (q.val == 1))
            (!((50 + ix) == 64 && ((10 + iy) == 28 || (10 + iy) == 24 || (10 + iy) == 20)))
            (50 + ix) (10 + iy)) = true := by
  decide

-- Finite check on pure interior arch strip (`ym = 16, h = 4`).
private def archStubSpec (q : Bool) (sx sy : Nat) : Option (Dir × Dir) :=
  if sx < 6 then archWireSpec 0 6 16 4 q sx sy else none

private theorem arch_strip_ok :
    (List.finRange 2).all (fun q =>
      let W := archStubSpec (q.val == 1)
      (List.range 30).all fun qy =>
        winCellOK W true 3 qy) = true := by
  decide

-- Finite check on root origin wire `[0, 7) × [0, 23)` (`ym = 16`).
private def rootOriginStub (sx sy : Nat) : Option (Dir × Dir) :=
  if sx < 4 then
    if sx = 0 then
      if sy < 16 then some (.N, .N)
      else if sy = 16 then some (.N, .E)
      else none
    else if sy = 16 then some (.E, .E) else none
  else if sx < 8 then (if sy = 16 then some (.E, .E) else none)
  else none

private theorem root_origin_ok :
    (List.range 7).all (fun qx =>
      (List.range 23).all fun qy =>
        winCellOK rootOriginStub true qx qy) = true := by
  decide

-- Finite check on root right extension `[1, 8) × [8, 25)` (`ym = 16`, `xR = 3`).
private def rootRightStub (sx sy : Nat) : Option (Dir × Dir) :=
  if sx ≤ 5 then
    if sy = 20 then some (.E, .E)
    else if sy = 16 then some (.W, .W)
    else if sy = 12 then some (.E, .E)
    else none
  else none

private theorem root_right_ok :
    (List.range 7).all (fun ix =>
      (List.range 17).all fun iy =>
        winCellOK rootRightStub
          (!((1 + ix) == 6 && ((8 + iy) == 20 || (8 + iy) == 16 || (8 + iy) == 12)))
          (1 + ix) (8 + iy)) = true := by
  decide

/-! ### Translation & Vertical Height-Collapse Invariance Lifting to Arbitrary `S(Φ)` -/

private theorem leafWireSpec_shift {xL ym xL' ym' : Nat} (hy : 4 ≤ ym) (hy' : 4 ≤ ym')
    {sat : Bool} {sx sy sx' sy' : Nat}
    (hx : sx + xL' = sx' + xL) (hsy : sy + ym' = sy' + ym) :
    leafWireSpec xL ym sat sx sy = leafWireSpec xL' ym' sat sx' sy' := by
  by_cases hbx : sx < xL ∨ xL + 12 ≤ sx
  · have hbx' : sx' < xL' ∨ xL' + 12 ≤ sx' := by omega
    simp only [leafWireSpec, hbx, hbx', ↓reduceIte]
  · have hbx' : ¬ (sx' < xL' ∨ xL' + 12 ≤ sx') := by omega
    have hdx : sx - xL = sx' - xL' := by omega
    have e1 : (sy = ym) = (sy' = ym') := propext (by omega)
    have e2 : (ym - 4 < sy) = (ym' - 4 < sy') := propext (by omega)
    have e3 : (sy < ym) = (sy' < ym') := propext (by omega)
    have e4 : (sy = ym - 4) = (sy' = ym' - 4) := propext (by omega)
    have e5 : (ym < sy) = (ym' < sy') := propext (by omega)
    have e6 : (sy < ym + 4) = (sy' < ym' + 4) := propext (by omega)
    have e7 : (sy = ym + 4) = (sy' = ym' + 4) := propext (by omega)
    simp only [leafWireSpec, hbx, hbx', ↓reduceIte, hdx, e1, e2, e3, e4, e5, e6, e7]

private def collapseFrameY (ym hSub qy : Nat) : Nat :=
  if ym + hSub + 3 ≤ qy then qy + 28 - (ym + hSub)
  else if ym + 6 ≤ qy then 30
  else if ym - 5 ≤ qy then qy + 24 - ym
  else if ym - hSub - 2 ≤ qy then 18
  else qy + 20 - (ym - hSub)

private theorem collapseFrameY_bounds {ym hSub qy : Nat} (hy : hSub + 12 ≤ ym)
    (hh : 4 ≤ hSub) (hm0 : ym - (hSub + 9) ≤ qy) (hm1 : qy ≤ ym + hSub + 9) :
    11 ≤ collapseFrameY ym hSub qy ∧ collapseFrameY ym hSub qy ≤ 37 := by
  unfold collapseFrameY
  split_ifs <;> omega

private theorem collapseFrameY_ports {ym hSub qy : Nat} (hy : hSub + 12 ≤ ym) (hh : 4 ≤ hSub) :
    (collapseFrameY ym hSub qy = 28 ↔ qy = ym + 4) ∧
    (collapseFrameY ym hSub qy = 24 ↔ qy = ym) ∧
    (collapseFrameY ym hSub qy = 20 ↔ qy = ym - 4) := by
  unfold collapseFrameY
  split_ifs <;> omega

private theorem collapseFrameY_local_iff {ym hSub qy dy : Nat} (hy : hSub + 12 ≤ ym)
    (hh : 4 ≤ hSub) (hdy : dy ≤ 2) (_hm0 : ym - (hSub + 9) ≤ qy) (_hm1 : qy ≤ ym + hSub + 9) :
    let sy := qy - 1 + dy
    let ry := collapseFrameY ym hSub qy - 1 + dy
    (sy = ym + 4 ↔ ry = 28) ∧ (sy = ym ↔ ry = 24) ∧ (sy = ym - 4 ↔ ry = 20) ∧
    (sy = ym + hSub + 4 ↔ ry = 32) ∧ (sy = ym + hSub + 8 ↔ ry = 36) ∧
    (sy = ym - hSub - 4 ↔ ry = 16) ∧ (sy = ym - hSub - 8 ↔ ry = 12) ∧
    (ym + 4 < sy ∧ sy < ym + hSub + 8 ↔ 28 < ry ∧ ry < 36) ∧
    (ym < sy ∧ sy < ym + hSub + 4 ↔ 24 < ry ∧ ry < 32) ∧
    (ym - 4 < sy ∧ sy < ym ↔ 20 < ry ∧ ry < 24) ∧
    (ym - hSub - 8 < sy ∧ sy < ym - 4 ↔ 12 < ry ∧ ry < 20) ∧
    (ym - hSub - 4 < sy ∧ sy < ym ↔ 16 < ry ∧ ry < 24) ∧
    (ym < sy ∧ sy < ym + 4 ↔ 24 < ry ∧ ry < 28) ∧
    (ym + 4 < sy ∧ sy < ym + hSub + 4 ↔ 28 < ry ∧ ry < 32) ∧
    (ym - hSub - 8 < sy ∧ sy < ym - 4 ↔ 12 < ry ∧ ry < 20) ∧
    (ym - hSub - 4 < sy ∧ sy < ym - 4 ↔ 16 < ry ∧ ry < 20) := by
  dsimp only [collapseFrameY]
  split_ifs <;> refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega,
    by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩

private theorem gapWireSpec_collapse {xR0 ym hSub : Nat} (hy : hSub + 12 ≤ ym)
    (hh : 4 ≤ hSub) {q : Bool} {sx qy dy : Nat} (hdy : dy ≤ 2)
    (hm0 : ym - (hSub + 9) ≤ qy) (hm1 : qy ≤ ym + hSub + 9) (hx0 : xR0 ≤ sx) (hx1 : sx < xR0 + 16) :
    gapWireSpec xR0 ym hSub q sx (qy - 1 + dy) =
      gapWireSpec 24 24 4 q (sx - xR0 + 24) (collapseFrameY ym hSub qy - 1 + dy) := by
  have hb := collapseFrameY_local_iff hy hh hdy hm0 hm1
  have h1 : ¬ (sx < xR0 ∨ xR0 + 16 ≤ sx) := by omega
  have h2 : ¬ (sx - xR0 + 24 < 24 ∨ 24 + 16 ≤ sx - xR0 + 24) := by omega
  have hdx : (sx - xR0 + 24) - 24 = sx - xR0 := by omega
  have e1 := propext hb.1; have e2 := propext hb.2.1; have e3 := propext hb.2.2.1
  have e4 := propext hb.2.2.2.1; have e5 := propext hb.2.2.2.2.1
  have e6 := propext hb.2.2.2.2.2.1; have e7 := propext hb.2.2.2.2.2.2.1
  have e8 := propext hb.2.2.2.2.2.2.2.1; have e9 := propext hb.2.2.2.2.2.2.2.2.1
  have e10 := propext hb.2.2.2.2.2.2.2.2.2.1; have e11 := propext hb.2.2.2.2.2.2.2.2.2.2.1
  have e12 := propext hb.2.2.2.2.2.2.2.2.2.2.2.1; have e13 := propext hb.2.2.2.2.2.2.2.2.2.2.2.2.1
  simp only [gapWireSpec, h1, h2, ↓reduceIte, hdx, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11,
    e12, e13]

private theorem rightWireSpec_collapse {xR1 ym hSub : Nat} (hy : hSub + 12 ≤ ym)
    (hh : 4 ≤ hSub) {q : Bool} {sx qy dy : Nat} (hdy : dy ≤ 2)
    (hm0 : ym - (hSub + 9) ≤ qy) (hm1 : qy ≤ ym + hSub + 9) (hx0 : xR1 ≤ sx) (hx1 : sx < xR1 + 12) :
    rightWireSpec xR1 ym hSub q sx (qy - 1 + dy) =
      rightWireSpec 52 24 4 q (sx - xR1 + 52) (collapseFrameY ym hSub qy - 1 + dy) := by
  have hb := collapseFrameY_local_iff hy hh hdy hm0 hm1
  have h1 : ¬ (sx < xR1 ∨ xR1 + 12 ≤ sx) := by omega
  have h2 : ¬ (sx - xR1 + 52 < 52 ∨ 52 + 12 ≤ sx - xR1 + 52) := by omega
  have hdx : (sx - xR1 + 52) - 52 = sx - xR1 := by omega
  have e1 := propext hb.1; have e2 := propext hb.2.1; have e3 := propext hb.2.2.1
  have e4 := propext hb.2.2.2.1; have e5 := propext hb.2.2.2.2.1
  have e6 := propext hb.2.2.2.2.2.1; have e7 := propext hb.2.2.2.2.2.2.1
  have e14 := propext hb.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hb4 := hb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have e_mid1 : (ym + 4 < qy - 1 + dy ∧ qy - 1 + dy < ym + hSub + 8) =
      (28 < collapseFrameY ym hSub qy - 1 + dy ∧ collapseFrameY ym hSub qy - 1 + dy < 36) :=
    propext hb.2.2.2.2.2.2.2.1
  have e_mid2 : (ym - hSub - 4 < qy - 1 + dy ∧ qy - 1 + dy < ym - 4) =
      (16 < collapseFrameY ym hSub qy - 1 + dy ∧ collapseFrameY ym hSub qy - 1 + dy < 20) :=
    propext hb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have e_mid3 : (ym - hSub - 8 < qy - 1 + dy ∧ qy - 1 + dy < ym - 4) =
      (12 < collapseFrameY ym hSub qy - 1 + dy ∧ collapseFrameY ym hSub qy - 1 + dy < 20) :=
    propext hb4
  simp only [rightWireSpec, h1, h2, ↓reduceIte, hdx, e1, e2, e3, e4, e5, e6, e7, e14, e_mid1,
    e_mid2, e_mid3]

private theorem archWireSpec_collapse {xL1 xR1 ym hSub : Nat} (hy : hSub + 12 ≤ ym)
    (hh : 4 ≤ hSub) {q : Bool} {sx rx qy dy : Nat} (hdy : dy ≤ 2)
    (hm0 : ym - (hSub + 9) ≤ qy) (hm1 : qy ≤ ym + hSub + 9)
    (hsx : xL1 ≤ sx ∧ sx < xR1) (hrx : 40 ≤ rx ∧ rx < 52) :
    archWireSpec xL1 xR1 ym hSub q sx (qy - 1 + dy) =
      archWireSpec 40 52 24 4 q rx (collapseFrameY ym hSub qy - 1 + dy) := by
  have hb := collapseFrameY_local_iff hy hh hdy hm0 hm1
  have h1 : ¬ (sx < xL1 ∨ xR1 ≤ sx) := by omega
  have h2 : ¬ (rx < 40 ∨ 52 ≤ rx) := by omega
  have e4 := propext hb.2.2.2.1; have e5 := propext hb.2.2.2.2.1
  have e6 := propext hb.2.2.2.2.2.1; have e7 := propext hb.2.2.2.2.2.2.1
  simp only [archWireSpec, h1, h2, ↓reduceIte, e4, e5, e6, e7]

private def IsExtPort (xL ym n sx sy : Nat) : Prop :=
  (sx = xL - 1 ∧ sy = ym) ∨
  (sx = xL + boxW n ∧ (sy = ym + 4 ∨ sy = ym ∨ sy = ym - 4))

private def boolFin2 (b : Bool) : Fin 2 := if b then 1 else 0

private theorem boolFin2_eq (b : Bool) : ((boolFin2 b).val == 1) = b := by
  cases b <;> simp [boolFin2]

private theorem subWireSpec_step_out {xL ym : Nat} (q : Bool) (qs : List Bool)
    (f : Formula (q :: qs).length) {sx sy : Nat}
    (h : sx < xL ∨ xL + 4 + boxW qs.length + 16 + boxW qs.length + 12 ≤ sx) :
    subWireSpec xL ym (q :: qs) f sx sy = none := by
  simp only [subWireSpec, h, ↓reduceIte]

private theorem subWireSpec_step_left {xL ym : Nat} (q : Bool) (qs : List Bool)
    (f : Formula (q :: qs).length) {sx sy : Nat} (h0 : xL ≤ sx) (h1 : sx < xL + 4) :
    subWireSpec xL ym (q :: qs) f sx sy = if sy = ym then some (.E, .E) else none := by
  have hno : ¬ (sx < xL ∨ xL + 4 + boxW qs.length + 16 + boxW qs.length + 12 ≤ sx) := by omega
  simp only [subWireSpec, hno, h1, ↓reduceIte]

private theorem subWireSpec_step_child0 {xL ym : Nat} (q : Bool) (qs : List Bool)
    (f : Formula (q :: qs).length) {sx sy : Nat}
    (h0 : xL + 4 ≤ sx) (h1 : sx < xL + 4 + boxW qs.length) :
    subWireSpec xL ym (q :: qs) f sx sy = subWireSpec (xL + 4) ym qs (f.restrict false) sx sy := by
  have hno : ¬ (sx < xL ∨ xL + 4 + boxW qs.length + 16 + boxW qs.length + 12 ≤ sx) := by omega
  have hn1 : ¬ (sx < xL + 4) := by omega
  simp only [subWireSpec, hno, hn1, h1, ↓reduceIte]

private theorem subWireSpec_step_gap {xL ym : Nat} (q : Bool) (qs : List Bool)
    (f : Formula (q :: qs).length) {sx sy : Nat}
    (h0 : xL + 4 + boxW qs.length ≤ sx) (h1 : sx < xL + 4 + boxW qs.length + 16) :
    subWireSpec xL ym (q :: qs) f sx sy =
      gapWireSpec (xL + 4 + boxW qs.length) ym (boxH qs.length) q sx sy := by
  have hno : ¬ (sx < xL ∨ xL + 4 + boxW qs.length + 16 + boxW qs.length + 12 ≤ sx) := by omega
  have hn1 : ¬ (sx < xL + 4) := by omega
  have hn2 : ¬ (sx < xL + 4 + boxW qs.length) := by omega
  simp only [subWireSpec, hno, hn1, hn2, h1, ↓reduceIte]

private theorem subWireSpec_step_child1 {xL ym : Nat} (q : Bool) (qs : List Bool)
    (f : Formula (q :: qs).length) {sx sy : Nat}
    (h0 : xL + 4 + boxW qs.length + 16 ≤ sx)
    (h1 : sx < xL + 4 + boxW qs.length + 16 + boxW qs.length) :
    subWireSpec xL ym (q :: qs) f sx sy =
      match archWireSpec (xL + 4 + boxW qs.length + 16)
          (xL + 4 + boxW qs.length + 16 + boxW qs.length) ym (boxH qs.length) q sx sy with
      | some p => some p
      | none =>
          if ym - boxH qs.length ≤ sy ∧ sy ≤ ym + boxH qs.length then
            subWireSpec (xL + 4 + boxW qs.length + 16) ym qs (f.restrict true) sx sy
          else none := by
  have hno : ¬ (sx < xL ∨ xL + 4 + boxW qs.length + 16 + boxW qs.length + 12 ≤ sx) := by omega
  have hn1 : ¬ (sx < xL + 4) := by omega
  have hn2 : ¬ (sx < xL + 4 + boxW qs.length) := by omega
  have hn3 : ¬ (sx < xL + 4 + boxW qs.length + 16) := by omega
  simp only [subWireSpec, hno, hn1, hn2, hn3, h1, ↓reduceIte]

private theorem subWireSpec_step_right {xL ym : Nat} (q : Bool) (qs : List Bool)
    (f : Formula (q :: qs).length) {sx sy : Nat}
    (h0 : xL + 4 + boxW qs.length + 16 + boxW qs.length ≤ sx)
    (h1 : sx < xL + 4 + boxW qs.length + 16 + boxW qs.length + 12) :
    subWireSpec xL ym (q :: qs) f sx sy =
      rightWireSpec (xL + 4 + boxW qs.length + 16 + boxW qs.length) ym (boxH qs.length) q sx sy := by
  have hno : ¬ (sx < xL ∨ xL + 4 + boxW qs.length + 16 + boxW qs.length + 12 ≤ sx) := by omega
  have hn1 : ¬ (sx < xL + 4) := by omega
  have hn2 : ¬ (sx < xL + 4 + boxW qs.length) := by omega
  have hn3 : ¬ (sx < xL + 4 + boxW qs.length + 16) := by omega
  have hn4 : ¬ (sx < xL + 4 + boxW qs.length + 16 + boxW qs.length) := by omega
  simp only [subWireSpec, hno, hn1, hn2, hn3, hn4, ↓reduceIte]

private theorem frameWireSpec_lt8 (q : Bool) {sx sy : Nat} (h : sx < 8) :
    frameWireSpec q sx sy = none := by
  simp only [frameWireSpec, show sx < 8 ∨ 64 ≤ sx by omega, ↓reduceIte]

private theorem frameWireSpec_ge64 (q : Bool) {sx sy : Nat} (h : 64 ≤ sx) :
    frameWireSpec q sx sy = none := by
  simp only [frameWireSpec, show sx < 8 ∨ 64 ≤ sx by omega, ↓reduceIte]

private theorem frameWireSpec_left (q : Bool) {sx sy : Nat} (h0 : 8 ≤ sx) (h1 : sx < 16) :
    frameWireSpec q sx sy = if sy = 24 then some (.E, .E) else none := by
  have hno : ¬ (sx < 8 ∨ 64 ≤ sx) := by omega
  by_cases h12 : sx < 12
  · simp only [frameWireSpec, hno, h12, ↓reduceIte]
  · have h24 : sx < 24 := by omega
    simp only [frameWireSpec, hno, h12, h24, h1, ↓reduceIte]

private theorem frameWireSpec_collar0 (q : Bool) {sx sy : Nat} (h0 : 21 ≤ sx) (h1 : sx < 24) :
    frameWireSpec q sx sy =
      if sy = 28 then some (.E, .E)
      else if sy = 24 then some (.W, .W)
      else if sy = 20 then some (.E, .E)
      else none := by
  have hno : ¬ (sx < 8 ∨ 64 ≤ sx) := by omega
  have hn1 : ¬ (sx < 12) := by omega
  have hn2 : ¬ (sx < 16) := by omega
  have h3 : 24 - 3 ≤ sx := by omega
  simp only [frameWireSpec, hno, hn1, hn2, h1, h3, ↓reduceIte]

private theorem frameWireSpec_gap (q : Bool) {sx sy : Nat} (h0 : 24 ≤ sx) (h1 : sx < 40) :
    frameWireSpec q sx sy = gapWireSpec 24 24 4 q sx sy := by
  have hno : ¬ (sx < 8 ∨ 64 ≤ sx) := by omega
  have hn1 : ¬ (sx < 12) := by omega
  have hn2 : ¬ (sx < 24) := by omega
  simp only [frameWireSpec, hno, hn1, hn2, h1, ↓reduceIte]

private theorem frameWireSpec_arch_left (q : Bool) {sx sy : Nat} (h0 : 40 ≤ sx) (h1 : sx < 44) :
    frameWireSpec q sx sy =
      match archWireSpec 40 52 24 4 q sx sy with
      | some p => some p
      | none => if sy = 24 then some (.E, .E) else none := by
  have hno : ¬ (sx < 8 ∨ 64 ≤ sx) := by omega
  have hn1 : ¬ (sx < 12) := by omega
  have hn2 : ¬ (sx < 24) := by omega
  have hn3 : ¬ (sx < 40) := by omega
  have h52 : sx < 52 := by omega
  simp only [frameWireSpec, hno, hn1, hn2, hn3, h52, h1, ↓reduceIte]

private theorem frameWireSpec_arch_right (q : Bool) {sx sy : Nat} (h0 : 49 ≤ sx) (h1 : sx < 52) :
    frameWireSpec q sx sy =
      match archWireSpec 40 52 24 4 q sx sy with
      | some p => some p
      | none =>
          if sy = 28 then some (.E, .E)
          else if sy = 24 then some (.W, .W)
          else if sy = 20 then some (.E, .E)
          else none := by
  have hno : ¬ (sx < 8 ∨ 64 ≤ sx) := by omega
  have hn1 : ¬ (sx < 12) := by omega
  have hn2 : ¬ (sx < 24) := by omega
  have hn3 : ¬ (sx < 40) := by omega
  have hn4 : ¬ (sx < 44) := by omega
  have h3 : 52 - 3 ≤ sx := by omega
  simp only [frameWireSpec, hno, hn1, hn2, hn3, hn4, h1, h3, ↓reduceIte]

private theorem frameWireSpec_right (q : Bool) {sx sy : Nat} (h0 : 52 ≤ sx) (h1 : sx < 64) :
    frameWireSpec q sx sy = rightWireSpec 52 24 4 q sx sy := by
  have hno : ¬ (sx < 8 ∨ 64 ≤ sx) := by omega
  have hn1 : ¬ (sx < 12) := by omega
  have hn2 : ¬ (sx < 24) := by omega
  have hn3 : ¬ (sx < 40) := by omega
  have hn4 : ¬ (sx < 52) := by omega
  simp only [frameWireSpec, hno, hn1, hn2, hn3, hn4, ↓reduceIte]

private theorem subWireSpec_cons_left_strip (q : Bool) (qs : List Bool) (f : Formula (q :: qs).length)
    (xL ym : Nat) (hx : 4 ≤ xL) (hy_sub : boxH qs.length + 4 ≤ ym) :
    ∀ qx qy, xL - 1 ≤ qx → qx ≤ xL + 4 + 2 → ym - 5 ≤ qy → qy ≤ ym + 5 →
      sqConsistent (subWireSpec xL ym (q :: qs) f) qx qy ∧
      (¬ (qx = xL - 1 ∧ qy = ym) → sqNonMixed (subWireSpec xL ym (q :: qs) f) qx qy) := by
  intro qx qy hq0 hq1 hy0 hy1
  have hh4 : 4 ≤ boxH qs.length := by unfold boxH; omega
  have h12 : 12 ≤ boxW qs.length := twelve_le_boxW qs.length
  have hcol0 := subWireSpec_collar qs (f.restrict false) (xL + 4) ym hy_sub
  let rx := qx + 8 - xL; let ry := qy + 24 - ym
  have hix : rx - 7 < 8 := by omega
  have hiy : ry - 19 < 11 := by omega
  have hc := List.all_eq_true.mp
    (List.all_eq_true.mp frame_left_ok (rx - 7) (List.mem_range.mpr hix))
    (ry - 19) (List.mem_range.mpr hiy)
  have hrx' : 7 + (rx - 7) = rx := by omega
  have hry' : 19 + (ry - 19) = ry := by omega
  rw [hrx', hry'] at hc
  have hloc : ∀ dx dy : Nat, dx ≤ 2 → dy ≤ 2 →
      subWireSpec xL ym (q :: qs) f (qx - 1 + dx) (qy - 1 + dy) =
        frameWireSpec false (rx - 1 + dx) (ry - 1 + dy) := by
    intro dx dy hdx hdy
    have esy : (qy - 1 + dy = ym) = (ry - 1 + dy = 24) := propext (by omega)
    by_cases hlt : qx - 1 + dx < xL
    · rw [subWireSpec_step_out q qs f (Or.inl hlt), frameWireSpec_lt8 false (by omega)]
    · by_cases hxL0 : qx - 1 + dx < xL + 4
      · have hs0 : xL ≤ qx - 1 + dx := by omega
        rw [subWireSpec_step_left q qs f hs0 hxL0,
          frameWireSpec_left false (by omega) (by omega)]
        simp only [esy]
      · have hs0 : xL + 4 ≤ qx - 1 + dx := by omega
        have hs1 : qx - 1 + dx < xL + 4 + boxW qs.length := by omega
        have hc0 : xL + 4 ≤ qx - 1 + dx := by omega
        have hc1 : qx - 1 + dx < (xL + 4) + 4 := by omega
        rw [subWireSpec_step_child0 q qs f hs0 hs1,
          hcol0.1 (qx - 1 + dx) (qy - 1 + dy) hc0 hc1,
          frameWireSpec_left false (by omega) (by omega)]
        simp only [esy]
  refine ⟨(local3x3_transport (by omega) (by omega) (by omega) (by omega) hloc).1
    (sqConsistent_of_winCellOK hc), fun hne => ?_⟩
  have hchk : (!((rx, ry) == (7, 24))) = true := by
    cases h1 : (rx, ry) == (7, 24)
    · rfl
    · rw [beq_iff_eq, Prod.ext_iff] at h1; exfalso; exact hne ⟨by omega, by omega⟩
  have hc' : winCellOK (frameWireSpec false) true rx ry = true := by
    rw [hchk] at hc
    exact hc
  exact (local3x3_transport (by omega) (by omega) (by omega) (by omega) hloc).2
    (sqNonMixed_of_winCellOK hc')

private theorem subWireSpec_gap_loc (q : Bool) (qs : List Bool) (f : Formula (q :: qs).length)
    (xL ym qx qy rx ry : Nat) (hy12 : boxH qs.length + 12 ≤ ym)
    (hq0 : xL + 4 + boxW qs.length - 2 ≤ qx) (hq1 : qx ≤ xL + 4 + boxW qs.length + 16 + 2)
    (hy0 : ym - (boxH qs.length + 9) ≤ qy) (hy1 : qy ≤ ym + boxH qs.length + 9)
    (hrx_def : rx = qx + 24 - (xL + 4 + boxW qs.length))
    (hry_def : ry = collapseFrameY ym (boxH qs.length) qy) :
    ∀ dx dy : Nat, dx ≤ 2 → dy ≤ 2 →
      subWireSpec xL ym (q :: qs) f (qx - 1 + dx) (qy - 1 + dy) =
        frameWireSpec q (rx - 1 + dx) (ry - 1 + dy) := by
  intro dx dy hdx hdy
  have hy_sub : boxH qs.length + 4 ≤ ym := by omega
  have hh4 : 4 ≤ boxH qs.length := by unfold boxH; omega
  have h12 : 12 ≤ boxW qs.length := twelve_le_boxW qs.length
  have hcol0 := subWireSpec_collar qs (f.restrict false) (xL + 4) ym hy_sub
  have hcol1 := subWireSpec_collar qs (f.restrict true) (xL + 4 + boxW qs.length + 16) ym hy_sub
  have hb := collapseFrameY_local_iff hy12 hh4 hdy hy0 hy1
  have e1 : (qy - 1 + dy = ym + 4) = (ry - 1 + dy = 28) := by rw [hry_def]; exact propext hb.1
  have e2 : (qy - 1 + dy = ym) = (ry - 1 + dy = 24) := by rw [hry_def]; exact propext hb.2.1
  have e3 : (qy - 1 + dy = ym - 4) = (ry - 1 + dy = 20) := by rw [hry_def]; exact propext hb.2.2.1
  clear hb
  by_cases hx0 : qx - 1 + dx < xL + 4 + boxW qs.length
  · rw [subWireSpec_step_child0 q qs f (by omega) hx0,
      hcol0.2 (qx - 1 + dx) (qy - 1 + dy) (by omega) (by omega),
      frameWireSpec_collar0 q (by omega) (by omega)]
    simp only [e1, e2, e3]
  · by_cases hx1 : qx - 1 + dx < xL + 4 + boxW qs.length + 16
    · rw [subWireSpec_step_gap q qs f (by omega) hx1, frameWireSpec_gap q (by omega) (by omega)]
      have hg := gapWireSpec_collapse hy12 hh4 (q := q) hdy hy0 hy1
        (xR0 := xL + 4 + boxW qs.length) (sx := qx - 1 + dx) (by omega) hx1
      have hdx_eq : qx - 1 + dx - (xL + 4 + boxW qs.length) + 24 = rx - 1 + dx := by omega
      have hry' : collapseFrameY ym (boxH qs.length) qy - 1 + dy = ry - 1 + dy := by rw [hry_def]
      rw [hdx_eq, hry'] at hg
      exact hg
    · have hLtR1 : qx - 1 + dx < xL + 4 + boxW qs.length + 16 + boxW qs.length := by omega
      rw [subWireSpec_step_child1 q qs f (by omega) hLtR1,
        frameWireSpec_arch_left q (by omega) (by omega)]
      have ha := archWireSpec_collapse hy12 hh4 (q := q) hdy hy0 hy1
        (xL1 := xL + 4 + boxW qs.length + 16)
        (xR1 := xL + 4 + boxW qs.length + 16 + boxW qs.length)
        (sx := qx - 1 + dx) (rx := rx - 1 + dx) ⟨by omega, hLtR1⟩ ⟨by omega, by omega⟩
      have hry' : collapseFrameY ym (boxH qs.length) qy - 1 + dy = ry - 1 + dy := by rw [hry_def]
      rw [hry'] at ha
      rw [ha]
      cases archWireSpec 40 52 24 4 q (rx - 1 + dx) (ry - 1 + dy) with
      | some _ => rfl
      | none =>
          by_cases hys : ym - boxH qs.length ≤ qy - 1 + dy ∧ qy - 1 + dy ≤ ym + boxH qs.length
          · simp only [hys, and_self, ↓reduceIte,
              hcol1.1 (qx - 1 + dx) (qy - 1 + dy) (by omega) (by omega), e2]
          · have hne : ry - 1 + dy ≠ 24 := by
              intro h
              rw [← e2] at h
              omega
            simp only [hys, hne, ↓reduceIte]

private theorem subWireSpec_right_loc (q : Bool) (qs : List Bool) (f : Formula (q :: qs).length)
    (xL ym qx qy rx ry : Nat) (hy12 : boxH qs.length + 12 ≤ ym)
    (hq0 : xL + 4 + boxW qs.length + 16 + boxW qs.length - 2 ≤ qx)
    (hq1 : qx ≤ xL + 4 + boxW qs.length + 16 + boxW qs.length + 12)
    (hy0 : ym - (boxH qs.length + 9) ≤ qy) (hy1 : qy ≤ ym + boxH qs.length + 9)
    (hrx_def : rx = qx + 52 - (xL + 4 + boxW qs.length + 16 + boxW qs.length))
    (hry_def : ry = collapseFrameY ym (boxH qs.length) qy) :
    ∀ dx dy : Nat, dx ≤ 2 → dy ≤ 2 →
      subWireSpec xL ym (q :: qs) f (qx - 1 + dx) (qy - 1 + dy) =
        frameWireSpec q (rx - 1 + dx) (ry - 1 + dy) := by
  intro dx dy hdx hdy
  have hy_sub : boxH qs.length + 4 ≤ ym := by omega
  have hh4 : 4 ≤ boxH qs.length := by unfold boxH; omega
  have h12 : 12 ≤ boxW qs.length := twelve_le_boxW qs.length
  have hcol1 := subWireSpec_collar qs (f.restrict true) (xL + 4 + boxW qs.length + 16) ym hy_sub
  have hb := collapseFrameY_local_iff hy12 hh4 hdy hy0 hy1
  have e1 : (qy - 1 + dy = ym + 4) = (ry - 1 + dy = 28) := by rw [hry_def]; exact propext hb.1
  have e2 : (qy - 1 + dy = ym) = (ry - 1 + dy = 24) := by rw [hry_def]; exact propext hb.2.1
  have e3 : (qy - 1 + dy = ym - 4) = (ry - 1 + dy = 20) := by rw [hry_def]; exact propext hb.2.2.1
  clear hb
  by_cases hx1 : qx - 1 + dx < xL + 4 + boxW qs.length + 16 + boxW qs.length
  · rw [subWireSpec_step_child1 q qs f (by omega) hx1, frameWireSpec_arch_right q (by omega) (by omega)]
    have ha := archWireSpec_collapse hy12 hh4 (q := q) hdy hy0 hy1
      (xL1 := xL + 4 + boxW qs.length + 16)
      (xR1 := xL + 4 + boxW qs.length + 16 + boxW qs.length)
      (sx := qx - 1 + dx) (rx := rx - 1 + dx) ⟨by omega, hx1⟩ ⟨by omega, by omega⟩
    have hry' : collapseFrameY ym (boxH qs.length) qy - 1 + dy = ry - 1 + dy := by rw [hry_def]
    rw [hry'] at ha
    rw [ha]
    cases archWireSpec 40 52 24 4 q (rx - 1 + dx) (ry - 1 + dy) with
    | some _ => rfl
    | none =>
        by_cases hys : ym - boxH qs.length ≤ qy - 1 + dy ∧ qy - 1 + dy ≤ ym + boxH qs.length
        · simp only [hys, and_self, ↓reduceIte,
            hcol1.2 (qx - 1 + dx) (qy - 1 + dy) (by omega) hx1, e1, e2, e3]
        · have hn1 : ry - 1 + dy ≠ 28 := by intro h; rw [← e1] at h; omega
          have hn2 : ry - 1 + dy ≠ 24 := by intro h; rw [← e2] at h; omega
          have hn3 : ry - 1 + dy ≠ 20 := by intro h; rw [← e3] at h; omega
          simp only [hys, hn1, hn2, hn3, ↓reduceIte]
  · by_cases hxR : qx - 1 + dx < xL + 4 + boxW qs.length + 16 + boxW qs.length + 12
    · rw [subWireSpec_step_right q qs f (by omega) hxR, frameWireSpec_right q (by omega) (by omega)]
      have hr := rightWireSpec_collapse hy12 hh4 (q := q) hdy hy0 hy1
        (xR1 := xL + 4 + boxW qs.length + 16 + boxW qs.length)
        (sx := qx - 1 + dx) (by omega) hxR
      have hdx_eq : qx - 1 + dx - (xL + 4 + boxW qs.length + 16 + boxW qs.length) + 52 =
          rx - 1 + dx := by omega
      have hry' : collapseFrameY ym (boxH qs.length) qy - 1 + dy = ry - 1 + dy := by rw [hry_def]
      rw [hdx_eq, hry'] at hr
      exact hr
    · rw [subWireSpec_step_out q qs f (Or.inr (by omega)), frameWireSpec_ge64 q (by omega)]

private theorem subWireSpec_cons_gap_strip (q : Bool) (qs : List Bool) (f : Formula (q :: qs).length)
    (xL ym : Nat) (hy12 : boxH qs.length + 12 ≤ ym) :
    ∀ qx qy, xL + 4 + boxW qs.length - 2 ≤ qx → qx ≤ xL + 4 + boxW qs.length + 16 + 2 →
      ym - (boxH qs.length + 9) ≤ qy → qy ≤ ym + boxH qs.length + 9 →
      sqConsistent (subWireSpec xL ym (q :: qs) f) qx qy ∧
      sqNonMixed (subWireSpec xL ym (q :: qs) f) qx qy := by
  intro qx qy hq0 hq1 hy0 hy1
  have hh4 : 4 ≤ boxH qs.length := by unfold boxH; omega
  have h12 : 12 ≤ boxW qs.length := twelve_le_boxW qs.length
  let rx := qx + 24 - (xL + 4 + boxW qs.length)
  let ry := collapseFrameY ym (boxH qs.length) qy
  have hryb := collapseFrameY_bounds hy12 hh4 hy0 hy1
  have hry1 : 11 ≤ ry := hryb.1
  have hry2 : ry ≤ 37 := hryb.2
  have hix : rx - 22 < 21 := by omega
  have hiy : ry - 10 < 29 := by omega
  have hf := List.all_eq_true.mp frame_gap_ok (boolFin2 q) (List.mem_finRange _)
  rw [boolFin2_eq q] at hf
  have hc := List.all_eq_true.mp
    (List.all_eq_true.mp hf (rx - 22) (List.mem_range.mpr hix))
    (ry - 10) (List.mem_range.mpr hiy)
  have hrx' : 22 + (rx - 22) = rx := by omega
  have hry' : 10 + (ry - 10) = ry := by omega
  rw [hrx', hry'] at hc
  have hloc := subWireSpec_gap_loc q qs f xL ym qx qy rx ry hy12 hq0 hq1 hy0 hy1 rfl rfl
  refine ⟨(local3x3_transport (by omega) (by omega) (by omega) (by omega) hloc).1
    (sqConsistent_of_winCellOK hc),
    (local3x3_transport (by omega) (by omega) (by omega) (by omega) hloc).2
    (sqNonMixed_of_winCellOK hc)⟩

private theorem subWireSpec_cons_right_strip (q : Bool) (qs : List Bool) (f : Formula (q :: qs).length)
    (xL ym : Nat) (hy12 : boxH qs.length + 12 ≤ ym) :
    ∀ qx qy, xL + 4 + boxW qs.length + 16 + boxW qs.length - 2 ≤ qx →
      qx ≤ xL + 4 + boxW qs.length + 16 + boxW qs.length + 12 →
      ym - (boxH qs.length + 9) ≤ qy → qy ≤ ym + boxH qs.length + 9 →
      sqConsistent (subWireSpec xL ym (q :: qs) f) qx qy ∧
      (¬ (qx = xL + 4 + boxW qs.length + 16 + boxW qs.length + 12 ∧
          (qy = ym + 4 ∨ qy = ym ∨ qy = ym - 4)) →
        sqNonMixed (subWireSpec xL ym (q :: qs) f) qx qy) := by
  intro qx qy hq0 hq1 hy0 hy1
  have hh4 : 4 ≤ boxH qs.length := by unfold boxH; omega
  have h12 : 12 ≤ boxW qs.length := twelve_le_boxW qs.length
  let rx := qx + 52 - (xL + 4 + boxW qs.length + 16 + boxW qs.length)
  let ry := collapseFrameY ym (boxH qs.length) qy
  have hryb := collapseFrameY_bounds hy12 hh4 hy0 hy1
  have hry1 : 11 ≤ ry := hryb.1
  have hry2 : ry ≤ 37 := hryb.2
  have hix : rx - 50 < 15 := by omega
  have hiy : ry - 10 < 29 := by omega
  have hf := List.all_eq_true.mp frame_right_ok (boolFin2 q) (List.mem_finRange _)
  rw [boolFin2_eq q] at hf
  have hc := List.all_eq_true.mp
    (List.all_eq_true.mp hf (rx - 50) (List.mem_range.mpr hix))
    (ry - 10) (List.mem_range.mpr hiy)
  have hrx' : 50 + (rx - 50) = rx := by omega
  have hry' : 10 + (ry - 10) = ry := by omega
  rw [hrx', hry'] at hc
  have hloc := subWireSpec_right_loc q qs f xL ym qx qy rx ry hy12 hq0 hq1 hy0 hy1 rfl rfl
  refine ⟨(local3x3_transport (by omega) (by omega) (by omega) (by omega) hloc).1
    (sqConsistent_of_winCellOK hc), fun hne => ?_⟩
  have hprts := collapseFrameY_ports hy12 hh4 (qy := qy)
  have hchk : (!(rx == 64 && (ry == 28 || ry == 24 || ry == 20))) = true := by
    cases h64 : rx == 64 <;> cases h28 : ry == 28 <;> cases h24 : ry == 24 <;>
    cases h20 : ry == 20 <;> simp
    · rw [beq_iff_eq] at h64 h20; exact hne ⟨by omega, Or.inr (Or.inr (hprts.2.2.mp h20))⟩
    · rw [beq_iff_eq] at h64 h24; exact hne ⟨by omega, Or.inr (Or.inl (hprts.2.1.mp h24))⟩
    · rw [beq_iff_eq] at h64 h24; exact hne ⟨by omega, Or.inr (Or.inl (hprts.2.1.mp h24))⟩
    all_goals (rw [beq_iff_eq] at h64 h28; exact hne ⟨by omega, Or.inl (hprts.1.mp h28)⟩)
  have hc' : winCellOK (frameWireSpec q) true rx ry = true := by
    rw [hchk] at hc
    exact hc
  exact (local3x3_transport (by omega) (by omega) (by omega) (by omega) hloc).2
    (sqNonMixed_of_winCellOK hc')

private theorem subWireSpec_consistent_and_nonMixed :
    ∀ (qs : List Bool) (f : Formula qs.length) (xL ym : Nat),
      4 ≤ xL → boxH qs.length + 4 ≤ ym →
      (∀ qx qy, sqConsistent (subWireSpec xL ym qs f) qx qy) ∧
      (∀ qx qy, ¬ IsExtPort xL ym qs.length qx qy →
        sqNonMixed (subWireSpec xL ym qs f) qx qy)
  | [], f, xL, ym, hx, hy => by
      have hy4 : 4 ≤ ym := by unfold boxH at hy; omega
      have hy8 : 8 ≤ ym := by unfold boxH at hy; omega
      let sat := f.eval Fin.elim0
      have hsub : subWireSpec xL ym [] f = leafWireSpec xL ym sat := rfl
      rw [hsub]
      have hwin := leaf_window_ok
      have hW := List.all_eq_true.mp hwin (boolFin2 sat) (List.mem_finRange _)
      rw [boolFin2_eq sat] at hW
      refine ⟨fun qx qy => ?_, fun qx qy hnp => ?_⟩
      · by_cases hin : xL ≤ qx ∧ qx < xL + 12 ∧ ym - 4 ≤ qy ∧ qy ≤ ym + 4
        · let rx := qx + 4 - xL; let ry := qy + 16 - ym; let iy := ry - 8
          have hrx : rx < 20 := by omega
          have hiy : iy < 17 := by omega
          have hcell := List.all_eq_true.mp (List.all_eq_true.mp hW rx (List.mem_range.mpr hrx))
            iy (List.mem_range.mpr hiy)
          have hry : 8 + iy = ry := by omega
          rw [hry] at hcell
          have hc := sqConsistent_of_winCellOK hcell
          refine (local3x3_transport (by omega) (by omega) (by omega) (by omega) ?_).1 hc
          intro dx dy _ _
          exact leafWireSpec_shift hy4 (by omega) (by omega) (by omega)
        · intro _ _ _ _ _ _ _ _ h1
          have hsp := leafWireSpec_support hy4 h1
          exact absurd ⟨hsp.1, hsp.2.1, hsp.2.2.1, hsp.2.2.2.1⟩ hin
      · by_cases hin : xL - 1 ≤ qx ∧ qx ≤ xL + 12 ∧ ym - 5 ≤ qy ∧ qy ≤ ym + 5
        · let rx := qx + 4 - xL; let ry := qy + 16 - ym; let iy := ry - 8
          have hrx : rx < 20 := by omega
          have hiy : iy < 17 := by omega
          have hcell := List.all_eq_true.mp (List.all_eq_true.mp hW rx (List.mem_range.mpr hrx))
            iy (List.mem_range.mpr hiy)
          have hry : 8 + iy = ry := by omega
          rw [hry] at hcell
          have hbw0 : boxW ([] : List Bool).length = 12 := rfl
          have hchk : (!((rx, ry) == (3, 16) || (rx, ry) == (16, 12) ||
              (rx, ry) == (16, 16) || (rx, ry) == (16, 20))) = true := by
            cases h1 : (rx, ry) == (3, 16) <;> cases h2 : (rx, ry) == (16, 12) <;>
            cases h3 : (rx, ry) == (16, 16) <;> cases h4 : (rx, ry) == (16, 20) <;> simp
            · rw [beq_iff_eq, Prod.ext_iff] at h4
              exact absurd (Or.inr ⟨by rw [hbw0]; omega, Or.inl (by omega)⟩) hnp
            · rw [beq_iff_eq, Prod.ext_iff] at h3
              exact absurd (Or.inr ⟨by rw [hbw0]; omega, Or.inr (Or.inl (by omega))⟩) hnp
            · rw [beq_iff_eq, Prod.ext_iff] at h3
              exact absurd (Or.inr ⟨by rw [hbw0]; omega, Or.inr (Or.inl (by omega))⟩) hnp
            · rw [beq_iff_eq, Prod.ext_iff] at h2
              exact absurd (Or.inr ⟨by rw [hbw0]; omega, Or.inr (Or.inr (by omega))⟩) hnp
            · rw [beq_iff_eq, Prod.ext_iff] at h2
              exact absurd (Or.inr ⟨by rw [hbw0]; omega, Or.inr (Or.inr (by omega))⟩) hnp
            · rw [beq_iff_eq, Prod.ext_iff] at h2
              exact absurd (Or.inr ⟨by rw [hbw0]; omega, Or.inr (Or.inr (by omega))⟩) hnp
            · rw [beq_iff_eq, Prod.ext_iff] at h2
              exact absurd (Or.inr ⟨by rw [hbw0]; omega, Or.inr (Or.inr (by omega))⟩) hnp
            all_goals (rw [beq_iff_eq, Prod.ext_iff] at h1; exact absurd (Or.inl ⟨by omega, by omega⟩) hnp)
          have hcell' : winCellOK (leafWireSpec 4 16 sat) true rx ry = true := by
            rw [hchk] at hcell
            exact hcell
          refine (local3x3_transport (by omega) (by omega) (by omega) (by omega) ?_).2
            (sqNonMixed_of_winCellOK hcell')
          intro dx dy _ _
          exact leafWireSpec_shift hy4 (by omega) (by omega) (by omega)
        · intro _ oxA oyA _ _ cA _ hA _
          obtain ⟨sx, sy, _, _, hw, hbd, _⟩ := wireOverlayOpt_eq_some_iff _ _ _ _ hA
          have hsp := leafWireSpec_support hy4 hw
          omega
  | q :: qs, f, xL, ym, hx, hy => by
      have hbw := boxW_succ qs.length
      have hbh := boxH_succ qs.length
      simp only [List.length_cons] at hy
      have hy_sub : boxH qs.length + 4 ≤ ym := by omega
      have hy12 : boxH qs.length + 12 ≤ ym := by omega
      have h12 : 12 ≤ boxW qs.length := twelve_le_boxW qs.length
      have hh4 : 4 ≤ boxH qs.length := by unfold boxH; omega
      have ih0 := subWireSpec_consistent_and_nonMixed qs (f.restrict false) (xL + 4) ym
        (by omega) hy_sub
      have ih1 := subWireSpec_consistent_and_nonMixed qs (f.restrict true)
        (xL + 4 + boxW qs.length + 16) ym (by omega) hy_sub
      let wSub := boxW qs.length
      let hSub := boxH qs.length
      let xL0 := xL + 4; let xR0 := xL0 + wSub; let xL1 := xR0 + 16
      let xR1 := xL1 + wSub; let xR := xR1 + 12
      have hxR_eq : xL + boxW (q :: qs).length = xR := by
        simp [List.length_cons, hbw, xR, xR1, xL1, xR0, xL0, wSub]; omega
      have hcol0 := subWireSpec_collar qs (f.restrict false) xL0 ym hy_sub
      have hLeft := subWireSpec_cons_left_strip q qs f xL ym hx hy_sub
      have hGap := subWireSpec_cons_gap_strip q qs f xL ym hy12
      have hRight := subWireSpec_cons_right_strip q qs f xL ym hy12
      -- Main dispatch across all `(qx, qy)`
      have hBoth : ∀ qx qy, sqConsistent (subWireSpec xL ym (q :: qs) f) qx qy ∧
          (¬ IsExtPort xL ym (q :: qs).length qx qy →
            sqNonMixed (subWireSpec xL ym (q :: qs) f) qx qy) := by
        intro qx qy
        by_cases hOut : qx < xL - 1 ∨ xR < qx ∨ qy < ym - (hSub + 9) ∨ ym + hSub + 9 < qy
        · refine ⟨fun _ _ _ _ _ _ _ _ h1 => ?_, fun _ _ oxA _ _ _ cA _ hA _ => ?_⟩
          · have hsp := subWireSpec_support (q :: qs) f (by simp [List.length_cons]; omega) h1
            simp only [List.length_cons, hbw, hbh] at hsp; omega
          · obtain ⟨sx, sy, _, _, hw, hbd, _⟩ := wireOverlayOpt_eq_some_iff _ _ _ _ hA
            have hsp := subWireSpec_support (q :: qs) f (by simp [List.length_cons]; omega) hw
            simp only [List.length_cons, hbw, hbh] at hsp; omega
        · by_cases hz1 : qx ≤ xL0 + 2
          · by_cases hy5 : ym - 5 ≤ qy ∧ qy ≤ ym + 5
            · have hL := hLeft qx qy (by omega) hz1 hy5.1 hy5.2
              refine ⟨hL.1, fun hnp => hL.2 ?_⟩
              intro ⟨ha, hb⟩; exact hnp (Or.inl ⟨ha, hb⟩)
            · have hnone : ∀ dx dy : Nat, dx ≤ 2 → dy ≤ 2 →
                  subWireSpec xL ym (q :: qs) f (qx - 1 + dx) (qy - 1 + dy) = none := by
                intro dx dy hdx hdy
                let sx := qx - 1 + dx; let sy := qy - 1 + dy
                have hne : sy ≠ ym := by omega
                by_cases hlt : sx < xL
                · exact subWireSpec_step_out q qs f (Or.inl hlt)
                · by_cases hxL0 : sx < xL0
                  · have hs0 : xL ≤ qx - 1 + dx := by omega
                    have hne' : qy - 1 + dy ≠ ym := by omega
                    rw [subWireSpec_step_left q qs f hs0 hxL0]
                    simp only [hne', ↓reduceIte]
                  · rw [subWireSpec_step_child0 q qs f (by omega) (by omega),
                      hcol0.1 sx sy (by omega) (by omega)]
                    simp only [hne, ↓reduceIte]
              have hn := sqConsistent_and_nonMixed_of_none3x3 hnone
              exact ⟨hn.1, fun _ => hn.2⟩
          · by_cases hz2 : qx ≤ xR0 - 3
            · have hloc : ∀ dx dy : Nat, dx ≤ 2 → dy ≤ 2 →
                  subWireSpec xL ym (q :: qs) f (qx - 1 + dx) (qy - 1 + dy) =
                    subWireSpec xL0 ym qs (f.restrict false) (qx - 1 + dx) (qy - 1 + dy) := by
                intro dx dy hdx hdy
                exact subWireSpec_step_child0 q qs f (by omega) (by omega)
              have ht := local3x3_transport (by omega) (by omega) (by omega) (by omega) hloc
              have hnp0 : ¬ IsExtPort xL0 ym qs.length qx qy := by
                simp only [IsExtPort]; omega
              exact ⟨ht.1 (ih0.1 qx qy), fun _ => ht.2 (ih0.2 qx qy hnp0)⟩
            · by_cases hz3 : qx ≤ xL1 + 2
              · have hG := hGap qx qy (by omega) hz3 (by omega) (by omega)
                exact ⟨hG.1, fun _ => hG.2⟩
              · by_cases hz4 : qx ≤ xR1 - 3
                · by_cases hyMid : ym - hSub - 1 ≤ qy ∧ qy ≤ ym + hSub + 1
                  · have hloc : ∀ dx dy : Nat, dx ≤ 2 → dy ≤ 2 →
                        subWireSpec xL ym (q :: qs) f (qx - 1 + dx) (qy - 1 + dy) =
                          subWireSpec xL1 ym qs (f.restrict true) (qx - 1 + dx) (qy - 1 + dy) := by
                      intro dx dy hdx hdy
                      rw [subWireSpec_step_child1 q qs f (by omega) (by omega)]
                      cases ha : archWireSpec (xL + 4 + boxW qs.length + 16)
                          (xL + 4 + boxW qs.length + 16 + boxW qs.length) ym (boxH qs.length) q
                          (qx - 1 + dx) (qy - 1 + dy) with
                      | some _ =>
                          have has := archWireSpec_support (by omega) ha
                          omega
                      | none =>
                          by_cases hys : ym - boxH qs.length ≤ qy - 1 + dy ∧
                              qy - 1 + dy ≤ ym + boxH qs.length
                          · simp only [hys, and_self, ↓reduceIte]
                            rfl
                          · simp only [hys, ↓reduceIte]
                            symm
                            cases hw : subWireSpec (xL + 4 + boxW qs.length + 16) ym qs
                                (f.restrict true) (qx - 1 + dx) (qy - 1 + dy) with
                            | none => rfl
                            | some p =>
                                have hsp := subWireSpec_support qs (f.restrict true) hy_sub hw
                                omega
                    have ht := local3x3_transport (by omega) (by omega) (by omega) (by omega) hloc
                    have hnp1 : ¬ IsExtPort xL1 ym qs.length qx qy := by
                      simp only [IsExtPort]; omega
                    exact ⟨ht.1 (ih1.1 qx qy), fun _ => ht.2 (ih1.2 qx qy hnp1)⟩
                  · by_cases hyGapRow : qy = ym + hSub + 2 ∨ qy = ym - (hSub + 2)
                    · have hnone : ∀ dx dy : Nat, dx ≤ 2 → dy ≤ 2 →
                          subWireSpec xL ym (q :: qs) f (qx - 1 + dx) (qy - 1 + dy) = none := by
                        intro dx dy hdx hdy
                        rw [subWireSpec_step_child1 q qs f (by omega) (by omega)]
                        cases ha : archWireSpec (xL + 4 + boxW qs.length + 16)
                            (xL + 4 + boxW qs.length + 16 + boxW qs.length) ym (boxH qs.length) q
                            (qx - 1 + dx) (qy - 1 + dy) with
                        | some _ =>
                            have has := archWireSpec_support (by omega) ha
                            omega
                        | none =>
                            have hns : ¬ (ym - boxH qs.length ≤ qy - 1 + dy ∧
                                qy - 1 + dy ≤ ym + boxH qs.length) := by omega
                            simp only [hns, ↓reduceIte]
                      have hn := sqConsistent_and_nonMixed_of_none3x3 hnone
                      exact ⟨hn.1, fun _ => hn.2⟩
                    · -- Pure arch band (`qy ≥ ym + hSub + 3` or `qy ≤ ym - hSub - 3`)
                      let ry := if ym ≤ qy then 20 + qy - (ym + hSub) else 12 - (ym - hSub - qy)
                      have hryb : ry < 30 := by unfold ry; split_ifs <;> omega
                      have hry_ge1 : 1 ≤ ry := by unfold ry; split_ifs <;> omega
                      have hf := List.all_eq_true.mp arch_strip_ok (boolFin2 q) (List.mem_finRange _)
                      rw [boolFin2_eq q] at hf
                      have hc := List.all_eq_true.mp hf ry (List.mem_range.mpr hryb)
                      have hloc : ∀ dx dy : Nat, dx ≤ 2 → dy ≤ 2 →
                          subWireSpec xL ym (q :: qs) f (qx - 1 + dx) (qy - 1 + dy) =
                            archStubSpec q (3 - 1 + dx) (ry - 1 + dy) := by
                        intro dx dy hdx hdy
                        have hrx6 : 3 - 1 + dx < 6 := by omega
                        have hns : ¬ (ym - boxH qs.length ≤ qy - 1 + dy ∧
                            qy - 1 + dy ≤ ym + boxH qs.length) := by omega
                        have ha1 : ¬ (qx - 1 + dx < xL + 4 + boxW qs.length + 16 ∨
                            xL + 4 + boxW qs.length + 16 + boxW qs.length ≤ qx - 1 + dx) := by
                          dsimp only [xR0, xL0, xL1, xR1, wSub] at hz3 hz4; omega
                        have ha2 : ¬ (3 - 1 + dx < 0 ∨ 6 ≤ 3 - 1 + dx) := by omega
                        have e1 : (qy - 1 + dy = ym + boxH qs.length + 8) =
                            (ry - 1 + dy = 16 + 4 + 8) := by
                          unfold ry hSub; split_ifs <;> exact propext (by omega)
                        have e2 : (qy - 1 + dy = ym + boxH qs.length + 4) =
                            (ry - 1 + dy = 16 + 4 + 4) := by
                          unfold ry hSub; split_ifs <;> exact propext (by omega)
                        have e3 : (qy - 1 + dy = ym - boxH qs.length - 8) =
                            (ry - 1 + dy = 16 - 4 - 8) := by
                          unfold ry hSub; split_ifs <;> exact propext (by omega)
                        have e4 : (qy - 1 + dy = ym - boxH qs.length - 4) =
                            (ry - 1 + dy = 16 - 4 - 4) := by
                          unfold ry hSub; split_ifs <;> exact propext (by omega)
                        have harch_eq : archWireSpec (xL + 4 + boxW qs.length + 16)
                            (xL + 4 + boxW qs.length + 16 + boxW qs.length) ym (boxH qs.length) q
                            (qx - 1 + dx) (qy - 1 + dy) =
                            archWireSpec 0 6 16 4 q (3 - 1 + dx) (ry - 1 + dy) := by
                          simp only [archWireSpec, ha1, ha2, ↓reduceIte, e1, e2, e3, e4]
                        rw [subWireSpec_step_child1 q qs f (by omega) (by omega), harch_eq]
                        simp only [archStubSpec, hrx6, ↓reduceIte]
                        cases archWireSpec 0 6 16 4 q (3 - 1 + dx) (ry - 1 + dy) with
                        | some _ => rfl
                        | none => simp only [hns, ↓reduceIte]
                      have ht := local3x3_transport (by omega) (by omega) (by omega) hry_ge1 hloc
                      exact ⟨ht.1 (sqConsistent_of_winCellOK hc),
                        fun _ => ht.2 (sqNonMixed_of_winCellOK hc)⟩
                · have hR := hRight qx qy (by omega) (by omega) (by omega) (by omega)
                  refine ⟨hR.1, fun hnp => hR.2 ?_⟩
                  intro ⟨ha, hb⟩; exact hnp (Or.inr ⟨by rw [hxR_eq]; exact ha, hb⟩)
      exact ⟨fun qx qy => (hBoth qx qy).1, fun qx qy hnp => (hBoth qx qy).2 hnp⟩

private theorem qbfWireSpec_step_origin {qs : List Bool} (f : Formula qs.length) {sy : Nat} :
    qbfWireSpec qs f 0 sy =
      if sy < yMid qs.length then some (.N, .N)
      else if sy = yMid qs.length then some (.N, .E)
      else none := by
  simp only [qbfWireSpec, show (0 : Nat) < 4 by omega, ↓reduceIte]

private theorem qbfWireSpec_step_left {qs : List Bool} (f : Formula qs.length) {sx sy : Nat}
    (h0 : 1 ≤ sx) (h1 : sx < 4) :
    qbfWireSpec qs f sx sy = if sy = yMid qs.length then some (.E, .E) else none := by
  have hs0 : sx ≠ 0 := by omega
  simp only [qbfWireSpec, h1, hs0, ↓reduceIte]

private theorem qbfWireSpec_step_sub {qs : List Bool} (f : Formula qs.length) {sx sy : Nat}
    (h0 : 4 ≤ sx) (h1 : sx < 4 + boxW qs.length) :
    qbfWireSpec qs f sx sy = subWireSpec 4 (yMid qs.length) qs f sx sy := by
  have hn4 : ¬ (sx < 4) := by omega
  simp only [qbfWireSpec, hn4, h1, ↓reduceIte]

private theorem qbfWireSpec_step_ext {qs : List Bool} (f : Formula qs.length) {sx sy : Nat}
    (h0 : 4 + boxW qs.length ≤ sx) (h1 : sx ≤ 4 + boxW qs.length + 2) :
    qbfWireSpec qs f sx sy =
      if sy = yMid qs.length + 4 then some (.E, .E)
      else if sy = yMid qs.length then some (.W, .W)
      else if sy = yMid qs.length - 4 then some (.E, .E)
      else none := by
  have hn4 : ¬ (sx < 4) := by omega
  have hnR : ¬ (sx < 4 + boxW qs.length) := by omega
  simp only [qbfWireSpec, hn4, hnR, h1, ↓reduceIte]

private theorem qbfWireSpec_step_out {qs : List Bool} (f : Formula qs.length) {sx sy : Nat}
    (h0 : 4 + boxW qs.length + 3 ≤ sx) :
    qbfWireSpec qs f sx sy = none := by
  have hn4 : ¬ (sx < 4) := by omega
  have hnR : ¬ (sx < 4 + boxW qs.length) := by omega
  have hn2 : ¬ (sx ≤ 4 + boxW qs.length + 2) := by omega
  simp only [qbfWireSpec, hn4, hnR, hn2, ↓reduceIte]

private theorem qbfWireSpec_consistent_and_nonMixed (qs : List Bool) (f : Formula qs.length) :
    (∀ qx qy, sqConsistent (qbfWireSpec qs f) qx qy) ∧
    (∀ qx qy, (qx, qy) ≠ yesSquare qs.length → (qx, qy) ≠ noSquare qs.length →
      (qx, qy) ≠ inmSquare qs.length → sqNonMixed (qbfWireSpec qs f) qx qy) := by
  have hy_sub : boxH qs.length + 4 ≤ yMid qs.length := by unfold boxH yMid; omega
  have hy8 : 8 ≤ yMid qs.length := by unfold yMid; omega
  have hsub := subWireSpec_consistent_and_nonMixed qs f 4 (yMid qs.length) (by omega) hy_sub
  have hcol := subWireSpec_collar qs f 4 (yMid qs.length) hy_sub
  have h12 : 12 ≤ boxW qs.length := twelve_le_boxW qs.length
  have hBoth : ∀ qx qy, sqConsistent (qbfWireSpec qs f) qx qy ∧
      ((qx, qy) ≠ yesSquare qs.length → (qx, qy) ≠ noSquare qs.length →
        (qx, qy) ≠ inmSquare qs.length → sqNonMixed (qbfWireSpec qs f) qx qy) := by
    intro qx qy
    by_cases hLeft : qx ≤ 6
    · by_cases hyLow : qy ≤ 1
      · have hc := List.all_eq_true.mp (List.all_eq_true.mp root_origin_ok qx
            (List.mem_range.mpr (by omega))) qy (List.mem_range.mpr (by omega))
        have hloc : ∀ sx sy, sx ≤ 7 → sy ≤ 2 → qbfWireSpec qs f sx sy = rootOriginStub sx sy := by
          intro sx sy hsx hsy
          by_cases hs0 : sx = 0
          · rw [hs0, qbfWireSpec_step_origin f]
            have h1 : sy < yMid qs.length := by unfold yMid; omega
            have h2 : sy < 16 := by omega
            have h04 : (0 : Nat) < 4 := by decide
            simp only [rootOriginStub, h04, h1, h2, ↓reduceIte]
          · by_cases h4 : sx < 4
            · have hne1 : sy ≠ yMid qs.length := by unfold yMid; omega
              have hne2 : sy ≠ 16 := by omega
              rw [qbfWireSpec_step_left f (by omega) h4]
              simp only [rootOriginStub, h4, hs0, hne1, hne2, ↓reduceIte]
            · have h8 : sx < 8 := by omega
              rw [qbfWireSpec_step_sub f (by omega) (by omega), hcol.1 sx sy (by omega) h8]
              have hne1 : sy ≠ yMid qs.length := by unfold yMid; omega
              have hne2 : sy ≠ 16 := by omega
              simp only [rootOriginStub, h4, h8, hne1, hne2, ↓reduceIte]
        refine ⟨fun ox oy ox2 oy2 dI1 dO1 dI2 dO2 h1 hx hy h2 => ?_,
          fun _ _ _ hnone oxA oyA oxB oyB cA cB hA hB => ?_⟩
        · rw [hloc qx qy (by omega) (by omega)] at h1
          rw [hloc (qx + ox.val - ox2.val) (qy + oy.val - oy2.val) (by omega) (by omega)] at h2
          exact sqConsistent_of_winCellOK hc ox oy ox2 oy2 dI1 dO1 dI2 dO2 h1 hx hy h2
        · have hopt : ∀ ox oy : Fin 2, wireOverlayOpt (qbfWireSpec qs f) (qx + ox.val) (qy + oy.val) =
              wireOverlayOpt rootOriginStub (qx + ox.val) (qy + oy.val) := fun ox oy => by
            simp [wireOverlayOpt,
              hloc (qx + ox.val) (qy + oy.val) (by omega) (by omega),
              hloc (qx + ox.val - 1) (qy + oy.val) (by omega) (by omega),
              hloc (qx + ox.val) (qy + oy.val - 1) (by omega) (by omega),
              hloc (qx + ox.val - 1) (qy + oy.val - 1) (by omega) (by omega)]
          have hnone' : rootOriginStub qx qy = none := by
            rw [← hloc qx qy (by omega) (by omega)]; exact hnone
          exact sqNonMixed_of_winCellOK hc hnone' oxA oyA oxB oyB cA cB
            (hopt oxA oyA ▸ hA) (hopt oxB oyB ▸ hB)
      · by_cases hyMid1 : qy ≤ yMid qs.length - 5
        · have hc := List.all_eq_true.mp (List.all_eq_true.mp root_origin_ok qx
              (List.mem_range.mpr (by omega))) 2 (List.mem_range.mpr (by omega))
          have hloc : ∀ sx sy, sx ≤ 7 → 1 ≤ sy → sy ≤ yMid qs.length - 4 →
              qbfWireSpec qs f sx sy = rootOriginStub sx 2 := by
            intro sx sy hsx _ hsy1
            by_cases hs0 : sx = 0
            · rw [hs0, qbfWireSpec_step_origin f]
              have hlt : sy < yMid qs.length := by omega
              have h04 : (0 : Nat) < 4 := by decide
              have h216 : (2 : Nat) < 16 := by decide
              simp only [rootOriginStub, h04, h216, hlt, ↓reduceIte]
            · by_cases h4 : sx < 4
              · have hne : sy ≠ yMid qs.length := by omega
                have h2ne16 : (2 : Nat) ≠ 16 := by decide
                rw [qbfWireSpec_step_left f (by omega) h4]
                simp only [rootOriginStub, h4, hs0, hne, h2ne16, ↓reduceIte]
              · have h8 : sx < 8 := by omega
                rw [qbfWireSpec_step_sub f (by omega) (by omega), hcol.1 sx sy (by omega) h8]
                have hne : sy ≠ yMid qs.length := by omega
                have h2ne16 : (2 : Nat) ≠ 16 := by decide
                simp only [rootOriginStub, h4, h8, hne, h2ne16, ↓reduceIte]
          have hloc2 : ∀ sx ry', sx ≤ 7 → 1 ≤ ry' → ry' ≤ 3 →
              rootOriginStub sx ry' = rootOriginStub sx 2 := by
            intro sx ry' hsx hr0 hr1
            by_cases hs0 : sx = 0
            · subst hs0; simp [rootOriginStub, show ry' < 16 by omega]
            · simp only [rootOriginStub, hs0, ↓reduceIte]; split_ifs <;> first | rfl | omega
          refine ⟨fun ox oy ox2 oy2 dI1 dO1 dI2 dO2 h1 hx hy h2 => ?_,
            fun _ _ _ hnone oxA oyA oxB oyB cA cB hA hB => ?_⟩
          · rw [hloc qx qy (by omega) (by omega) (by omega)] at h1
            rw [hloc (qx + ox.val - ox2.val) (qy + oy.val - oy2.val)
              (by omega) (by omega) (by omega)] at h2
            rw [← hloc2 (qx + ox.val - ox2.val) (2 + oy.val - oy2.val)
              (by omega) (by omega) (by omega)] at h2
            exact sqConsistent_of_winCellOK hc ox oy ox2 oy2 dI1 dO1 dI2 dO2 h1 hx (by omega) h2
          · have hopt : ∀ ox oy : Fin 2, wireOverlayOpt (qbfWireSpec qs f) (qx + ox.val) (qy + oy.val) =
                wireOverlayOpt rootOriginStub (qx + ox.val) (2 + oy.val) := by
              intro ox oy
              have hvx : 1 ≤ qy + oy.val := by omega
              have hvr : 1 ≤ 2 + oy.val := by omega
              have a00 : qbfWireSpec qs f (qx + ox.val) (qy + oy.val) =
                  rootOriginStub (qx + ox.val) (2 + oy.val) :=
                (hloc _ _ (by omega) (by omega) (by omega)).trans
                  (hloc2 _ _ (by omega) (by omega) (by omega)).symm
              have a10 : qbfWireSpec qs f (qx + ox.val - 1) (qy + oy.val) =
                  rootOriginStub (qx + ox.val - 1) (2 + oy.val) :=
                (hloc _ _ (by omega) (by omega) (by omega)).trans
                  (hloc2 _ _ (by omega) (by omega) (by omega)).symm
              have a01 : qbfWireSpec qs f (qx + ox.val) (qy + oy.val - 1) =
                  rootOriginStub (qx + ox.val) (2 + oy.val - 1) :=
                (hloc _ _ (by omega) (by omega) (by omega)).trans
                  (hloc2 _ _ (by omega) (by omega) (by omega)).symm
              have a11 : qbfWireSpec qs f (qx + ox.val - 1) (qy + oy.val - 1) =
                  rootOriginStub (qx + ox.val - 1) (2 + oy.val - 1) :=
                (hloc _ _ (by omega) (by omega) (by omega)).trans
                  (hloc2 _ _ (by omega) (by omega) (by omega)).symm
              simp only [wireOverlayOpt, hvx, hvr, ↓reduceIte, a00, a10, a01, a11]
            have hnone' : rootOriginStub qx 2 = none := by
              rw [← hloc qx qy (by omega) (by omega) (by omega)]; exact hnone
            exact sqNonMixed_of_winCellOK hc hnone' oxA oyA oxB oyB cA cB
              (hopt oxA oyA ▸ hA) (hopt oxB oyB ▸ hB)
        · by_cases hyMid2 : qy ≤ yMid qs.length + 5
          · let ry := qy + 16 - yMid qs.length
            have hc := List.all_eq_true.mp (List.all_eq_true.mp root_origin_ok qx
                (List.mem_range.mpr (by omega))) ry (List.mem_range.mpr (by omega))
            have hloc_0 : ∀ sx sy, sx ≤ 7 → yMid qs.length - 6 ≤ sy → sy ≤ yMid qs.length + 6 →
                qbfWireSpec qs f sx sy = rootOriginStub sx (sy + 16 - yMid qs.length) := by
              intro sx sy hsx hsy0 hsy1
              by_cases hs0 : sx = 0
              · have e1 : (sy < yMid qs.length) = (sy + 16 - yMid qs.length < 16) := propext (by omega)
                have e2 : (sy = yMid qs.length) = (sy + 16 - yMid qs.length = 16) := propext (by omega)
                have h04 : (0 : Nat) < 4 := by decide
                rw [hs0, qbfWireSpec_step_origin f]
                simp only [e1, e2, rootOriginStub, h04, ↓reduceIte]
              · by_cases h4 : sx < 4
                · have e2 : (sy = yMid qs.length) = (sy + 16 - yMid qs.length = 16) := propext (by omega)
                  rw [qbfWireSpec_step_left f (by omega) h4]
                  simp only [e2, rootOriginStub, h4, hs0, ↓reduceIte]
                · have h8 : sx < 8 := by omega
                  have e2 : (sy = yMid qs.length) = (sy + 16 - yMid qs.length = 16) := propext (by omega)
                  rw [qbfWireSpec_step_sub f (by omega) (by omega), hcol.1 sx sy (by omega) h8]
                  simp only [e2, rootOriginStub, h4, h8, ↓reduceIte]
            refine ⟨fun ox oy ox2 oy2 dI1 dO1 dI2 dO2 h1 hx hy h2 => ?_,
              fun _ _ _ hnone oxA oyA oxB oyB cA cB hA hB => ?_⟩
            · have hsx1 : qx + ox.val - ox2.val ≤ 7 := by omega
              have hsy1 : yMid qs.length - 6 ≤ qy + oy.val - oy2.val ∧
                  qy + oy.val - oy2.val ≤ yMid qs.length + 6 := by omega
              rw [hloc_0 qx qy (by omega) (by omega) (by omega)] at h1
              rw [hloc_0 (qx + ox.val - ox2.val) (qy + oy.val - oy2.val) hsx1 hsy1.1 hsy1.2] at h2
              have hryeq : qy + oy.val - oy2.val + 16 - yMid qs.length = ry + oy.val - oy2.val := by omega
              rw [hryeq] at h2
              exact sqConsistent_of_winCellOK hc ox oy ox2 oy2 dI1 dO1 dI2 dO2 h1 hx (by omega) h2
            · have hopt : ∀ ox oy : Fin 2, wireOverlayOpt (qbfWireSpec qs f) (qx + ox.val) (qy + oy.val) =
                  wireOverlayOpt rootOriginStub (qx + ox.val) (ry + oy.val) := fun ox oy => by
                have hvy1 : 1 ≤ qy + oy.val := by omega
                have hvy2 : 1 ≤ ry + oy.val := by omega
                have s1 : qy + oy.val + 16 - yMid qs.length = ry + oy.val := by omega
                have s2 : qy + oy.val - 1 + 16 - yMid qs.length = ry + oy.val - 1 := by omega
                simp only [wireOverlayOpt, hvy1, hvy2, ↓reduceIte,
                  hloc_0 (qx + ox.val) (qy + oy.val) (by omega) (by omega) (by omega),
                  hloc_0 (qx + ox.val - 1) (qy + oy.val) (by omega) (by omega) (by omega),
                  hloc_0 (qx + ox.val) (qy + oy.val - 1) (by omega) (by omega) (by omega),
                  hloc_0 (qx + ox.val - 1) (qy + oy.val - 1) (by omega) (by omega) (by omega), s1, s2]
              have hnone' : rootOriginStub qx ry = none := by
                rw [← hloc_0 qx qy (by omega) (by omega) (by omega)]; exact hnone
              exact sqNonMixed_of_winCellOK hc hnone' oxA oyA oxB oyB cA cB
                (hopt oxA oyA ▸ hA) (hopt oxB oyB ▸ hB)
          · have hnone : ∀ dx dy : Nat, dx ≤ 2 → dy ≤ 2 →
                qbfWireSpec qs f (qx - 1 + dx) (qy - 1 + dy) = none := by
              intro dx dy _ _
              by_cases hs0 : qx - 1 + dx = 0
              · rw [hs0, qbfWireSpec_step_origin f]; split_ifs <;> first | rfl | omega
              · by_cases h4 : qx - 1 + dx < 4
                · rw [qbfWireSpec_step_left f (by omega) h4]; split_ifs <;> first | rfl | omega
                · rw [qbfWireSpec_step_sub f (by omega) (by omega),
                    hcol.1 (qx - 1 + dx) (qy - 1 + dy) (by omega) (by omega)]
                  split_ifs <;> first | rfl | omega
            exact ⟨(sqConsistent_and_nonMixed_of_none3x3 hnone).1,
              fun _ _ _ => (sqConsistent_and_nonMixed_of_none3x3 hnone).2⟩
    · by_cases hMid : qx ≤ 4 + boxW qs.length - 3
      · by_cases hqy0 : qy = 0
        · subst hqy0
          refine ⟨fun _ _ _ _ _ _ _ _ h1 => ?_, fun _ _ _ _ oxA _ _ _ cA _ hA _ => ?_⟩
          · rw [qbfWireSpec_step_sub f (by omega) (by omega)] at h1
            have hsp := subWireSpec_support qs f hy_sub h1
            have h4m := four_le_yMid_sub_boxH qs.length
            omega
          · obtain ⟨sx, sy, _, _, hw, _, _⟩ := wireOverlayOpt_eq_some_iff _ _ _ _ hA
            rw [qbfWireSpec_step_sub f (by omega) (by omega)] at hw
            have hsp := subWireSpec_support qs f hy_sub hw
            have h4m := four_le_yMid_sub_boxH qs.length
            omega
        · have hloc : ∀ dx dy : Nat, dx ≤ 2 → dy ≤ 2 →
              qbfWireSpec qs f (qx - 1 + dx) (qy - 1 + dy) =
                subWireSpec 4 (yMid qs.length) qs f (qx - 1 + dx) (qy - 1 + dy) := fun dx _ _ _ =>
            qbfWireSpec_step_sub f (by omega) (by omega)
          have ht := local3x3_transport (by omega) (by omega) (by omega) (by omega) hloc
          have hnp : ¬ IsExtPort 4 (yMid qs.length) qs.length qx qy := by simp [IsExtPort]; omega
          exact ⟨ht.1 (hsub.1 qx qy), fun _ _ _ => ht.2 (hsub.2 qx qy hnp)⟩
      · by_cases hRight : qx ≤ 4 + boxW qs.length + 4 ∧ yMid qs.length - 5 ≤ qy ∧ qy ≤ yMid qs.length + 5
        · let rx := qx + 3 - (4 + boxW qs.length); let ry := qy + 16 - yMid qs.length
          have hc := List.all_eq_true.mp (List.all_eq_true.mp root_right_ok (rx - 1)
              (List.mem_range.mpr (by omega))) (ry - 8) (List.mem_range.mpr (by omega))
          have hrx' : 1 + (rx - 1) = rx := by omega
          have hry' : 8 + (ry - 8) = ry := by omega
          rw [hrx', hry'] at hc
          have hloc : ∀ dx dy : Nat, dx ≤ 2 → dy ≤ 2 →
              qbfWireSpec qs f (qx - 1 + dx) (qy - 1 + dy) =
                rootRightStub (rx - 1 + dx) (ry - 1 + dy) := by
            intro dx dy _ _
            have e1 : (qy - 1 + dy = yMid qs.length + 4) = (ry - 1 + dy = 20) := propext (by omega)
            have e2 : (qy - 1 + dy = yMid qs.length) = (ry - 1 + dy = 16) := propext (by omega)
            have e3 : (qy - 1 + dy = yMid qs.length - 4) = (ry - 1 + dy = 12) := propext (by omega)
            by_cases hsx : qx - 1 + dx < 4 + boxW qs.length
            · have hs0 : 4 ≤ qx - 1 + dx := by omega
              have hc0 : 4 + boxW qs.length - 3 ≤ qx - 1 + dx := by omega
              have hle5 : rx - 1 + dx ≤ 5 := by omega
              rw [qbfWireSpec_step_sub f hs0 hsx, hcol.2 (qx - 1 + dx) (qy - 1 + dy) hc0 hsx]
              simp only [rootRightStub, hle5, ↓reduceIte, e1, e2, e3]
            · by_cases hsx2 : qx - 1 + dx ≤ 4 + boxW qs.length + 2
              · have hs0 : 4 + boxW qs.length ≤ qx - 1 + dx := by omega
                have hle5 : rx - 1 + dx ≤ 5 := by omega
                rw [qbfWireSpec_step_ext f hs0 hsx2]
                simp only [rootRightStub, hle5, ↓reduceIte, e1, e2, e3]
              · have hs0 : 4 + boxW qs.length + 3 ≤ qx - 1 + dx := by omega
                have hgt5 : ¬ (rx - 1 + dx ≤ 5) := by omega
                rw [qbfWireSpec_step_out f hs0]
                simp only [rootRightStub, hgt5, ↓reduceIte]
          have ht := local3x3_transport (by omega) (by omega) (by omega) (by omega) hloc
          refine ⟨ht.1 (sqConsistent_of_winCellOK hc), fun hyes hno hinm => ?_⟩
          have hchk : (!(rx == 6 && (ry == 20 || ry == 16 || ry == 12))) = true := by
            cases h6 : rx == 6 <;> cases h20 : ry == 20 <;> cases h16 : ry == 16 <;>
            cases h12 : ry == 12 <;> simp
            · rw [beq_iff_eq] at h6 h12
              exact hyes (by unfold yesSquare; exact Prod.ext (by omega) (by omega))
            · rw [beq_iff_eq] at h6 h16
              exact hinm (by unfold inmSquare; exact Prod.ext (by omega) (by omega))
            · rw [beq_iff_eq] at h6 h16
              exact hinm (by unfold inmSquare; exact Prod.ext (by omega) (by omega))
            all_goals (rw [beq_iff_eq] at h6 h20
                       exact hno (by unfold noSquare; exact Prod.ext (by omega) (by omega)))
          have hc' : winCellOK rootRightStub true rx ry = true := by
            rw [hchk] at hc
            exact hc
          exact ht.2 (sqNonMixed_of_winCellOK hc')
        · have hnone : ∀ dx dy : Nat, dx ≤ 2 → dy ≤ 2 →
              qbfWireSpec qs f (qx - 1 + dx) (qy - 1 + dy) = none := by
            intro dx dy _ _
            by_cases hsx : qx - 1 + dx < 4 + boxW qs.length
            · rw [qbfWireSpec_step_sub f (by omega) (by omega),
                hcol.2 (qx - 1 + dx) (qy - 1 + dy) (by omega) (by omega)]
              split_ifs <;> first | rfl | omega
            · by_cases hsx2 : qx - 1 + dx ≤ 4 + boxW qs.length + 2
              · rw [qbfWireSpec_step_ext f (by omega) (by omega)]; split_ifs <;> first | rfl | omega
              · exact qbfWireSpec_step_out f (by omega)
          exact ⟨(sqConsistent_and_nonMixed_of_none3x3 hnone).1,
            fun _ _ _ => (sqConsistent_and_nonMixed_of_none3x3 hnone).2⟩
  exact ⟨fun qx qy => (hBoth qx qy).1, fun qx qy h1 h2 h3 => (hBoth qx qy).2 h1 h2 h3⟩

/-- `WireVertexConsistent` holds for the entire `qbfWireSpec qs f` planar network. -/
theorem qbfWireSpec_vertex_consistent (qs : List Bool) (f : Formula qs.length) :
    WireVertexConsistent (qbfWireSpec qs f) :=
  wireVertexConsistent_of_sqConsistent _ (qbfWireSpec_consistent_and_nonMixed qs f).1

/-- Non-wire exterior safety for `qbfWireSpec qs f`: every non-wire square on
`{0 .. gridPow n - 2}^2` other than `{yesSquare n, noSquare n, inmSquare n}` sees at most one
non-zero color from `{1, 2}` on its 4 vertices. -/
theorem qbfWireSpec_no_mixed_nonwire (qs : List Bool) (f : Formula qs.length) :
    ∀ sx sy : Nat,
      qbfWireSpec qs f sx sy = none →
      (sx, sy) ≠ yesSquare qs.length →
      (sx, sy) ≠ noSquare qs.length →
      (sx, sy) ≠ inmSquare qs.length →
      ∀ oxA oyA oxB oyB : Fin 2, ∀ cA cB : Color,
        wireOverlayOpt (qbfWireSpec qs f) (sx + oxA.val) (sy + oyA.val) = some cA →
        wireOverlayOpt (qbfWireSpec qs f) (sx + oxB.val) (sy + oyB.val) = some cB →
        cA = cB := fun sx sy hn h1 h2 h3 =>
  (qbfWireSpec_consistent_and_nonMixed qs f).2 sx sy h1 h2 h3 hn

private theorem qbfWireSpec_support {qs : List Bool} {f : Formula qs.length} {sx sy : Nat}
    {dI dO : Dir} (h : qbfWireSpec qs f sx sy = some (dI, dO)) :
    sx ≤ 4 + boxW qs.length + 2 ∧ sy ≤ yMid qs.length + boxH qs.length ∧ dO ≠ dI.opp := by
  have hy_sub : boxH qs.length + 4 ≤ yMid qs.length := by unfold boxH yMid; omega
  by_cases hs0 : sx = 0
  · subst hs0
    rw [qbfWireSpec_step_origin f] at h
    split_ifs at h <;> cases h <;> exact ⟨by omega, by unfold yMid boxH at *; omega, by decide⟩
  · by_cases h4 : sx < 4
    · rw [qbfWireSpec_step_left f (by omega) h4] at h
      by_cases hsy : sy = yMid qs.length
      · simp only [hsy, ↓reduceIte] at h
        cases h
        exact ⟨by omega, by unfold yMid boxH at *; omega, by decide⟩
      · simp only [hsy, ↓reduceIte] at h
        cases h
    · by_cases hxR : sx < 4 + boxW qs.length
      · rw [qbfWireSpec_step_sub f (by omega) hxR] at h
        have hsp := subWireSpec_support qs f hy_sub h
        exact ⟨by omega, hsp.2.2.2.1, hsp.2.2.2.2⟩
      · by_cases hxR2 : sx ≤ 4 + boxW qs.length + 2
        · rw [qbfWireSpec_step_ext f (by omega) hxR2] at h
          split_ifs at h <;> cases h <;> exact ⟨by omega, by unfold yMid boxH at *; omega, by decide⟩
        · rw [qbfWireSpec_step_out f (by omega)] at h; cases h

/-- Explicit vertex coloring for `qbfBrouwer qs f`: unit-wire overlay inside `{1 .. N-1}^2`,
with `1` along `x = 0` (`left_bdy`) and `2` along `y = 0, x ≥ 1` (`bottom_bdy`). -/
def qbfBrouwerColor (qs : List Bool) (f : Formula qs.length) (x y : Nat) : Color :=
  if x = 0 then 1
  else if y = 0 then 2
  else wireOverlayColor (qbfWireSpec qs f) x y

/-- Explicit `2D-Discrete-Brouwer` (`Def 1.3`) instance on `{0 .. 2^{n+6} - 1}^2` constructed
from a prenex QBF `(qs, f)`. -/
def qbfBrouwer (qs : List Bool) (f : Formula qs.length) : BrouwerInst (gridPow qs.length) where
  hn := two_le_gridPow qs.length
  color := qbfBrouwerColor qs f
  left_bdy := fun _ _ => rfl
  bottom_bdy := fun x hx _ => by simp [qbfBrouwerColor, show x ≠ 0 by omega]
  top_right_bdy := by
    intro x y _ _ hb hx0 hy0
    simp only [qbfBrouwerColor, hx0, hy0, ↓reduceIte]
    by_cases hzero : wireOverlayColor (qbfWireSpec qs f) x y = 0
    · exact hzero
    · exfalso
      have hopt := wireOverlayOpt_of_color_ne_zero hzero
      obtain ⟨sx, sy, _, _, hw, hbd, _⟩ := wireOverlayOpt_eq_some_iff _ _ _ _ hopt
      have hsp := qbfWireSpec_support hw
      have hxlt := root_right_lt_gridPow qs.length
      have hylt := yMid_add_boxH_lt_gridPow qs.length
      rcases hb with rfl | rfl <;> omega

private theorem local_NN_left (oy : Fin 2) : localCornerColor .N .N 0 oy = 1 := by
  revert oy; decide

private theorem local_NE_left (oy : Fin 2) : localCornerColor .N .E 0 oy = 1 := by
  revert oy; decide

private theorem local_NN_right_all (oy : Fin 2) : localCornerColor .N .N 1 oy = 2 := by
  revert oy; decide

private theorem local_NE_1_1 : localCornerColor .N .E 1 1 = 1 := by decide

private theorem local_EE_0_1 : localCornerColor .E .E 0 1 = 1 := by decide

/-- On any active wire square `(sx, sy)` of `qbfWireSpec qs f`, `qbfBrouwer qs f` assigns the exact
`localSquareVerts dI dO` corner colors matching `Def 2.1`. -/
theorem qbfBrouwer_squareVerts_of_active (qs : List Bool) (f : Formula qs.length)
    {sx sy : Nat} {dI dO : Dir} (hw : qbfWireSpec qs f sx sy = some (dI, dO)) :
    squareVerts (qbfBrouwer qs f).color sx sy = localSquareVerts dI dO := by
  have hcon := qbfWireSpec_vertex_consistent qs f
  apply squareVerts_eq_localSquareVerts_of_mem hcon (qbfBrouwer qs f).color hw
  intro ox oy
  let vx := sx + ox.val; let vy := sy + oy.val
  by_cases hx0 : vx = 0
  · have hsx0 : sx = 0 := by omega
    subst hsx0
    have hox0 : ox = 0 := by ext; omega
    have hmem := wireOverlayColor_eq_of_mem hcon hw (vx := 0) (vy := sy + oy.val)
      (by omega) (by omega) (by omega) (by omega)
    have hloc : localCornerColor dI dO 0 oy = 1 := by
      simp only [qbfWireSpec_step_origin] at hw
      split_ifs at hw <;> cases hw
      · exact local_NN_left oy
      · exact local_NE_left oy
    have hvx0 : 0 + ox.val = 0 := by rw [hox0]; rfl
    have hidx0 : (⟨0 - 0, by omega⟩ : Fin 2) = 0 := rfl
    have hidxy : (⟨sy + oy.val - sy, by omega⟩ : Fin 2) = oy := Fin.ext (by simp)
    rw [hidx0, hidxy, hloc] at hmem
    simp only [qbfBrouwer, qbfBrouwerColor, hvx0, ↓reduceIte]
    exact hmem.symm
  · by_cases hy0 : vy = 0
    · have hsy0 : sy = 0 := by omega
      have hoy0 : oy = 0 := by ext; omega
      subst hsy0
      have hsx0 : sx = 0 := by
        by_cases h0 : sx = 0
        · exact h0
        · exfalso
          by_cases h4 : sx < 4
          · rw [qbfWireSpec_step_left f (by omega) h4] at hw
            have hne : (0 : Nat) ≠ yMid qs.length := by unfold yMid; omega
            simp only [hne, ↓reduceIte] at hw
            cases hw
          · by_cases hxR : sx < 4 + boxW qs.length
            · rw [qbfWireSpec_step_sub f (by omega) hxR] at hw
              have hy_sub : boxH qs.length + 4 ≤ yMid qs.length := by unfold yMid boxH; omega
              have hsp := subWireSpec_support qs f hy_sub hw
              have h4m := four_le_yMid_sub_boxH qs.length
              omega
            · by_cases hxR2 : sx ≤ 4 + boxW qs.length + 2
              · rw [qbfWireSpec_step_ext f (by omega) hxR2] at hw
                have : 8 ≤ yMid qs.length := by unfold yMid; omega
                split_ifs at hw <;> omega
              · rw [qbfWireSpec_step_out f (by omega)] at hw; cases hw
      subst hsx0
      have hox1 : ox = 1 := by ext; omega
      have hmem := wireOverlayColor_eq_of_mem hcon hw (vx := 0 + ox.val) (vy := 0 + oy.val)
        (by omega) (by omega) (by omega) (by omega)
      have hloc : localCornerColor dI dO 1 0 = 2 := by
        have hlt : 0 < yMid qs.length := by unfold yMid; omega
        simp only [qbfWireSpec_step_origin, hlt, ↓reduceIte] at hw
        cases hw
        exact local_NN_right_all 0
      have hvx1 : 0 + ox.val ≠ 0 := by rw [hox1]; decide
      have hvy0 : 0 + oy.val = 0 := by rw [hoy0]; rfl
      have hidx : (⟨0 + ox.val - 0, by omega⟩ : Fin 2) = 1 := Fin.ext (by simp [hox1])
      have hidy : (⟨0 + oy.val - 0, by omega⟩ : Fin 2) = 0 := Fin.ext (by simp [hoy0])
      rw [hidx, hidy, hloc] at hmem
      simp only [qbfBrouwer, qbfBrouwerColor, hvx1, hvy0, ↓reduceIte]
      simpa [hvy0] using hmem.symm
    · simp only [qbfBrouwer, qbfBrouwerColor, show sx + ox.val ≠ 0 by exact hx0,
        show sy + oy.val ≠ 0 by exact hy0, ↓reduceIte]

private theorem qbfBrouwer_bdy_verts_zero_x (qs : List Bool) (f : Formula qs.length)
    {sy : Nat} (hgt : yMid qs.length < sy) :
    let v := squareVerts (qbfBrouwer qs f).color 0 sy
    v.1 = 1 ∧ v.2.2.2 = 1 ∧ v.2.2.1 = 0 ∧ (v.2.1 = 0 ∨ v.2.1 = 1) := by
  have hcon := qbfWireSpec_vertex_consistent qs f
  have h00 : (qbfBrouwer qs f).color 0 sy = 1 := rfl
  have h01 : (qbfBrouwer qs f).color 0 (sy + 1) = 1 := rfl
  have h11 : (qbfBrouwer qs f).color 1 (sy + 1) = 0 := by
    simp only [qbfBrouwer, qbfBrouwerColor, show (1 : Nat) ≠ 0 by omega,
      show sy + 1 ≠ 0 by omega, ↓reduceIte]
    cases hopt : wireOverlayOpt (qbfWireSpec qs f) 1 (sy + 1) with
    | none => simp [wireOverlayColor, hopt]
    | some c =>
        exfalso
        obtain ⟨sx, sy', _, _, hw, hbd, _⟩ := wireOverlayOpt_eq_some_iff _ _ _ _ hopt
        by_cases hs0 : sx = 0
        · subst hs0; rw [qbfWireSpec_step_origin f] at hw; split_ifs at hw <;> omega
        · rw [qbfWireSpec_step_left f (by omega) (by omega)] at hw
          by_cases hsy' : sy' = yMid qs.length
          · simp only [hsy', ↓reduceIte] at hw; omega
          · simp only [hsy', ↓reduceIte] at hw; cases hw
  have h10 : (qbfBrouwer qs f).color 1 sy = 0 ∨ (qbfBrouwer qs f).color 1 sy = 1 := by
    simp only [qbfBrouwer, qbfBrouwerColor, show (1 : Nat) ≠ 0 by omega,
      show sy ≠ 0 by omega, ↓reduceIte]
    cases hopt : wireOverlayOpt (qbfWireSpec qs f) 1 sy with
    | none => left; simp [wireOverlayColor, hopt]
    | some c =>
        obtain ⟨sx, sy', dI, dO, hw, hbd, _⟩ := wireOverlayOpt_eq_some_iff _ _ _ _ hopt
        right
        by_cases hs0 : sx = 0
        · subst hs0
          have hmem := wireOverlayColor_eq_of_mem hcon hw (vx := 1) (vy := sy)
            (by omega) (by omega) (by omega) (by omega)
          rw [qbfWireSpec_step_origin f] at hw
          have he : sy' = yMid qs.length := by split_ifs at hw <;> omega
          rw [he] at hw
          have hnot : ¬ yMid qs.length < yMid qs.length := Nat.lt_irrefl _
          simp only [hnot, ↓reduceIte] at hw
          cases hw
          have hox : (⟨1 - 0, by omega⟩ : Fin 2) = 1 := rfl
          have hoy' : sy - sy' = 1 := by omega
          have hoy : (⟨sy - sy', by omega⟩ : Fin 2) = 1 := Fin.ext (by simp [hoy'])
          rw [hmem, hox, hoy]
          exact local_NE_1_1
        · have hs1 : sx = 1 := by omega
          subst hs1
          have hmem := wireOverlayColor_eq_of_mem hcon hw (vx := 1) (vy := sy)
            (by omega) (by omega) (by omega) (by omega)
          rw [qbfWireSpec_step_left f (by omega) (by omega)] at hw
          by_cases hsy' : sy' = yMid qs.length
          · simp only [hsy', ↓reduceIte] at hw
            cases hw
            have hox : (⟨1 - 1, by omega⟩ : Fin 2) = 0 := rfl
            have hoy' : sy - sy' = 1 := by omega
            have hoy : (⟨sy - sy', by omega⟩ : Fin 2) = 1 := Fin.ext (by simp [hoy'])
            rw [hmem, hox, hoy]
            exact local_EE_0_1
          · simp only [hsy', ↓reduceIte] at hw
            cases hw
  exact ⟨h00, h01, h11, h10⟩

private theorem qbfBrouwer_bdy_verts_zero_y (qs : List Bool) (f : Formula qs.length)
    {sx : Nat} (hx1 : 1 ≤ sx) :
    let v := squareVerts (qbfBrouwer qs f).color sx 0
    v.1 = 2 ∧ v.2.1 = 2 ∧ v.2.2.1 = 0 ∧ (v.2.2.2 = 0 ∨ v.2.2.2 = 2) := by
  have hcon := qbfWireSpec_vertex_consistent qs f
  have h00 : (qbfBrouwer qs f).color sx 0 = 2 := by simp [qbfBrouwer, qbfBrouwerColor, show sx ≠ 0 by omega]
  have h10 : (qbfBrouwer qs f).color (sx + 1) 0 = 2 := by simp [qbfBrouwer, qbfBrouwerColor]
  have h11 : (qbfBrouwer qs f).color (sx + 1) 1 = 0 := by
    simp only [qbfBrouwer, qbfBrouwerColor, show sx + 1 ≠ 0 by omega, show (1 : Nat) ≠ 0 by omega,
      ↓reduceIte]
    cases hopt : wireOverlayOpt (qbfWireSpec qs f) (sx + 1) 1 with
    | none => simp [wireOverlayColor, hopt]
    | some c =>
        exfalso
        obtain ⟨sx', sy', _, _, hw, hbd, _⟩ := wireOverlayOpt_eq_some_iff _ _ _ _ hopt
        by_cases h4 : sx' < 4
        · have hs0 : sx' ≠ 0 := by omega
          rw [qbfWireSpec_step_left f (by omega) h4] at hw
          have : 8 ≤ yMid qs.length := by unfold yMid; omega
          by_cases hsy' : sy' = yMid qs.length
          · simp only [hsy', ↓reduceIte] at hw; omega
          · simp only [hsy', ↓reduceIte] at hw; cases hw
        · by_cases hxR : sx' < 4 + boxW qs.length
          · rw [qbfWireSpec_step_sub f (by omega) hxR] at hw
            have hy_sub : boxH qs.length + 4 ≤ yMid qs.length := by unfold yMid boxH; omega
            have hsp := subWireSpec_support qs f hy_sub hw
            have h4m := four_le_yMid_sub_boxH qs.length
            omega
          · by_cases hxR2 : sx' ≤ 4 + boxW qs.length + 2
            · rw [qbfWireSpec_step_ext f (by omega) hxR2] at hw
              have : 8 ≤ yMid qs.length := by unfold yMid; omega
              split_ifs at hw <;> omega
            · rw [qbfWireSpec_step_out f (by omega)] at hw; cases hw
  have h01 : (qbfBrouwer qs f).color sx 1 = 0 ∨ (qbfBrouwer qs f).color sx 1 = 2 := by
    simp only [qbfBrouwer, qbfBrouwerColor, show sx ≠ 0 by omega, show (1 : Nat) ≠ 0 by omega,
      ↓reduceIte]
    cases hopt : wireOverlayOpt (qbfWireSpec qs f) sx 1 with
    | none => left; simp [wireOverlayColor, hopt]
    | some c =>
        obtain ⟨sx', sy', dI, dO, hw, hbd, _⟩ := wireOverlayOpt_eq_some_iff _ _ _ _ hopt
        by_cases hs0 : sx' = 0
        · subst hs0
          have hmem := wireOverlayColor_eq_of_mem hcon hw (vx := sx) (vy := 1)
            (by omega) (by omega) (by omega) (by omega)
          right; rw [hmem]
          have hlt : sy' < yMid qs.length := by unfold yMid; omega
          simp only [qbfWireSpec_step_origin, hlt, ↓reduceIte] at hw
          cases hw
          have hox' : sx - 0 = 1 := by omega
          have hox : (⟨sx - 0, by omega⟩ : Fin 2) = 1 := Fin.ext (by simp [hox'])
          rw [hox]
          exact local_NN_right_all _
        · exfalso
          by_cases h4 : sx' < 4
          · rw [qbfWireSpec_step_left f (by omega) h4] at hw
            have : 8 ≤ yMid qs.length := by unfold yMid; omega
            by_cases hsy' : sy' = yMid qs.length
            · simp only [hsy', ↓reduceIte] at hw; omega
            · simp only [hsy', ↓reduceIte] at hw; cases hw
          · by_cases hxR : sx' < 4 + boxW qs.length
            · rw [qbfWireSpec_step_sub f (by omega) hxR] at hw
              have hy_sub : boxH qs.length + 4 ≤ yMid qs.length := by unfold yMid boxH; omega
              have hsp := subWireSpec_support qs f hy_sub hw
              have h4m := four_le_yMid_sub_boxH qs.length
              omega
            · by_cases hxR2 : sx' ≤ 4 + boxW qs.length + 2
              · rw [qbfWireSpec_step_ext f (by omega) hxR2] at hw
                have : 8 ≤ yMid qs.length := by unfold yMid; omega
                split_ifs at hw <;> omega
              · rw [qbfWireSpec_step_out f (by omega)] at hw; cases hw
  exact ⟨h00, h10, h11, h01⟩

/-- Exact boundary square vertex colors for the three canonical terminals `yesSquare`,
`noSquare`, and `inmSquare` of `qbfBrouwer`. -/
theorem qbfBrouwer_terminal_verts (qs : List Bool) (f : Formula qs.length) :
    let I := qbfBrouwer qs f
    let n := qs.length
    squareVerts I.color (yesSquare n).1 (yesSquare n).2 = (2, 0, 0, 1) ∧
    squareVerts I.color (noSquare n).1 (noSquare n).2 = (2, 0, 0, 1) ∧
    squareVerts I.color (inmSquare n).1 (inmSquare n).2 = (1, 0, 0, 2) := by
  have hcon := qbfWireSpec_vertex_consistent qs f
  have hym : 8 ≤ yMid qs.length := by unfold yMid; omega
  have hwY : qbfWireSpec qs f (4 + boxW qs.length + 2) (yMid qs.length - 4) = some (.E, .E) := by
    rw [qbfWireSpec_step_ext f (by omega) (by omega)]
    have h1 : yMid qs.length - 4 ≠ yMid qs.length + 4 := by omega
    have h2 : yMid qs.length - 4 ≠ yMid qs.length := by omega
    simp only [h1, h2, ↓reduceIte]
  have hwN : qbfWireSpec qs f (4 + boxW qs.length + 2) (yMid qs.length + 4) = some (.E, .E) := by
    rw [qbfWireSpec_step_ext f (by omega) (by omega)]
    simp only [↓reduceIte]
  have hwM : qbfWireSpec qs f (4 + boxW qs.length + 2) (yMid qs.length) = some (.W, .W) := by
    rw [qbfWireSpec_step_ext f (by omega) (by omega)]
    have h1 : yMid qs.length ≠ yMid qs.length + 4 := by omega
    simp only [h1, ↓reduceIte]
  have hnone : ∀ vx vy, 4 + boxW qs.length + 3 ≤ vx → (4 + boxW qs.length + 3 < vx ∨
      (vy ≠ yMid qs.length - 4 ∧ vy ≠ yMid qs.length - 3 ∧ vy ≠ yMid qs.length ∧
        vy ≠ yMid qs.length + 1 ∧ vy ≠ yMid qs.length + 4 ∧ vy ≠ yMid qs.length + 5)) →
      wireOverlayColor (qbfWireSpec qs f) vx vy = 0 := by
    intro vx vy hvx hcond
    cases hopt : wireOverlayOpt (qbfWireSpec qs f) vx vy with
    | none => simp [wireOverlayColor, hopt]
    | some _ =>
        exfalso
        obtain ⟨sx, sy, _, _, hw, hbd, _⟩ := wireOverlayOpt_eq_some_iff _ _ _ _ hopt
        have hsp := qbfWireSpec_support hw
        rcases hcond with hgt | hvy
        · omega
        · have hsx : sx = 4 + boxW qs.length + 2 := by omega
          subst hsx
          rw [qbfWireSpec_step_ext f (by omega) (by omega)] at hw
          split_ifs at hw <;> cases hw <;> omega
  have cY00 : (qbfBrouwer qs f).color (4 + boxW qs.length + 3) (yMid qs.length - 4) = 2 := by
    have h := wireOverlayColor_eq_of_mem hcon hwY (vx := 4 + boxW qs.length + 3) (vy := yMid qs.length - 4)
      (by omega) (by omega) (by omega) (by omega)
    simpa [qbfBrouwer, qbfBrouwerColor, localCornerColor, isLeftOfDir,
      show 4 + boxW qs.length + 3 ≠ 0 by omega, show yMid qs.length - 4 ≠ 0 by omega] using h
  have cY01 : (qbfBrouwer qs f).color (4 + boxW qs.length + 3) (yMid qs.length - 4 + 1) = 1 := by
    have h := wireOverlayColor_eq_of_mem hcon hwY (vx := 4 + boxW qs.length + 3) (vy := yMid qs.length - 4 + 1)
      (by omega) (by omega) (by omega) (by omega)
    simpa [qbfBrouwer, qbfBrouwerColor, localCornerColor, isLeftOfDir] using h
  have cN00 : (qbfBrouwer qs f).color (4 + boxW qs.length + 3) (yMid qs.length + 4) = 2 := by
    have h := wireOverlayColor_eq_of_mem hcon hwN (vx := 4 + boxW qs.length + 3) (vy := yMid qs.length + 4)
      (by omega) (by omega) (by omega) (by omega)
    simpa [qbfBrouwer, qbfBrouwerColor, localCornerColor, isLeftOfDir] using h
  have cN01 : (qbfBrouwer qs f).color (4 + boxW qs.length + 3) (yMid qs.length + 4 + 1) = 1 := by
    have h := wireOverlayColor_eq_of_mem hcon hwN (vx := 4 + boxW qs.length + 3) (vy := yMid qs.length + 4 + 1)
      (by omega) (by omega) (by omega) (by omega)
    simpa [qbfBrouwer, qbfBrouwerColor, localCornerColor, isLeftOfDir] using h
  have cM00 : (qbfBrouwer qs f).color (4 + boxW qs.length + 3) (yMid qs.length) = 1 := by
    have h := wireOverlayColor_eq_of_mem hcon hwM (vx := 4 + boxW qs.length + 3) (vy := yMid qs.length)
      (by omega) (by omega) (by omega) (by omega)
    simpa [qbfBrouwer, qbfBrouwerColor, localCornerColor, isLeftOfDir,
      show yMid qs.length ≠ 0 by omega] using h
  have cM01 : (qbfBrouwer qs f).color (4 + boxW qs.length + 3) (yMid qs.length + 1) = 2 := by
    have h := wireOverlayColor_eq_of_mem hcon hwM (vx := 4 + boxW qs.length + 3) (vy := yMid qs.length + 1)
      (by omega) (by omega) (by omega) (by omega)
    simpa [qbfBrouwer, qbfBrouwerColor, localCornerColor, isLeftOfDir] using h
  have cY10 : (qbfBrouwer qs f).color (4 + boxW qs.length + 4) (yMid qs.length - 4) = 0 := by
    simpa [qbfBrouwer, qbfBrouwerColor, show 4 + boxW qs.length + 4 ≠ 0 by omega,
      show yMid qs.length - 4 ≠ 0 by omega] using
      hnone (4 + boxW qs.length + 4) (yMid qs.length - 4) (by omega) (Or.inl (by omega))
  have cY11 : (qbfBrouwer qs f).color (4 + boxW qs.length + 4) (yMid qs.length - 4 + 1) = 0 := by
    simpa [qbfBrouwer, qbfBrouwerColor] using
      hnone (4 + boxW qs.length + 4) (yMid qs.length - 4 + 1) (by omega) (Or.inl (by omega))
  have cN10 : (qbfBrouwer qs f).color (4 + boxW qs.length + 4) (yMid qs.length + 4) = 0 := by
    simpa [qbfBrouwer, qbfBrouwerColor] using
      hnone (4 + boxW qs.length + 4) (yMid qs.length + 4) (by omega) (Or.inl (by omega))
  have cN11 : (qbfBrouwer qs f).color (4 + boxW qs.length + 4) (yMid qs.length + 4 + 1) = 0 := by
    simpa [qbfBrouwer, qbfBrouwerColor] using
      hnone (4 + boxW qs.length + 4) (yMid qs.length + 4 + 1) (by omega) (Or.inl (by omega))
  have cM10 : (qbfBrouwer qs f).color (4 + boxW qs.length + 4) (yMid qs.length) = 0 := by
    simpa [qbfBrouwer, qbfBrouwerColor, show yMid qs.length ≠ 0 by omega] using
      hnone (4 + boxW qs.length + 4) (yMid qs.length) (by omega) (Or.inl (by omega))
  have cM11 : (qbfBrouwer qs f).color (4 + boxW qs.length + 4) (yMid qs.length + 1) = 0 := by
    simpa [qbfBrouwer, qbfBrouwerColor] using
      hnone (4 + boxW qs.length + 4) (yMid qs.length + 1) (by omega) (Or.inl (by omega))
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [squareVerts, yesSquare, noSquare, inmSquare,
      cY00, cY01, cY10, cY11, cN00, cN01, cN10, cN11, cM00, cM01, cM10, cM11]

private theorem non_chk_bdy_x (c10 : Color) (h : c10 = 0 ∨ c10 = 1) :
    isCheckerboard4 1 c10 0 1 = false := by
  rcases h with rfl | rfl <;> decide

private theorem non_chk_bdy_y (c01 : Color) (h : c01 = 0 ∨ c01 = 2) :
    isCheckerboard4 2 2 0 c01 = false := by
  rcases h with rfl | rfl <;> decide

private theorem isCheckerboard4_false_of_pairwise {a b c d : Color}
    (e01 : a ≠ 0 → b ≠ 0 → a = b) (e02 : a ≠ 0 → c ≠ 0 → a = c)
    (e03 : a ≠ 0 → d ≠ 0 → a = d) (e12 : b ≠ 0 → c ≠ 0 → b = c)
    (e13 : b ≠ 0 → d ≠ 0 → b = d) (e23 : c ≠ 0 → d ≠ 0 → c = d) :
    isCheckerboard4 a b c d = false := by
  revert a b c d e01 e02 e03 e12 e13 e23
  decide

private theorem isTrichromatic4_false_of_pairwise {a b c d : Color}
    (e01 : a ≠ 0 → b ≠ 0 → a = b) (e02 : a ≠ 0 → c ≠ 0 → a = c)
    (e03 : a ≠ 0 → d ≠ 0 → a = d) (e12 : b ≠ 0 → c ≠ 0 → b = c)
    (e13 : b ≠ 0 → d ≠ 0 → b = d) (e23 : c ≠ 0 → d ≠ 0 → c = d) :
    isTrichromatic4 a b c d = false := by
  revert a b c d e01 e02 e03 e12 e13 e23
  decide

/-- Checkerboard freedom of `qbfBrouwer qs f`: no unit square is colored `{1, 2, 1, 2}`. -/
theorem qbfBrouwer_noCheckerboard (qs : List Bool) (f : Formula qs.length) :
    NoCheckerboard (qbfBrouwer qs f) := by
  intro sx sy _ _
  cases hw : qbfWireSpec qs f sx sy with
  | some p =>
      have hsp := qbfWireSpec_support hw
      rw [qbfBrouwer_squareVerts_of_active qs f hw]
      exact (localCornerColor_valid_wire_spec p.1 p.2 hsp.2.2).2.2.1
  | none =>
      by_cases ht : (sx, sy) = yesSquare qs.length ∨ (sx, sy) = noSquare qs.length ∨
          (sx, sy) = inmSquare qs.length
      · have htv := qbfBrouwer_terminal_verts qs f
        rcases ht with h | h | h <;>
          · rcases Prod.ext_iff.mp h with ⟨rfl, rfl⟩
            first | (rw [htv.1]; decide) | (rw [htv.2.1]; decide) | (rw [htv.2.2]; decide)
      · simp only [not_or] at ht
        by_cases hx0 : sx = 0
        · subst hx0
          have hgt : yMid qs.length < sy := by
            by_cases hle : sy ≤ yMid qs.length
            · exfalso
              rw [qbfWireSpec_step_origin f] at hw
              by_cases hlt : sy < yMid qs.length
              · simp only [hlt, ↓reduceIte] at hw; cases hw
              · have heq : sy = yMid qs.length := by omega
                rw [heq] at hw
                have hnot : ¬ yMid qs.length < yMid qs.length := Nat.lt_irrefl _
                simp only [hnot, ↓reduceIte] at hw; cases hw
            · omega
          have hb := qbfBrouwer_bdy_verts_zero_x qs f hgt
          have hsq : squareVerts (qbfBrouwer qs f).color 0 sy =
              (1, (qbfBrouwer qs f).color 1 sy, 0, 1) :=
            Prod.ext hb.1 (Prod.ext rfl (Prod.ext hb.2.2.1 hb.2.1))
          dsimp only
          rw [hsq]
          exact non_chk_bdy_x _ hb.2.2.2
        · by_cases hy0 : sy = 0
          · subst hy0
            have hb := qbfBrouwer_bdy_verts_zero_y qs f (sx := sx) (by omega)
            have hsq : squareVerts (qbfBrouwer qs f).color sx 0 =
                (2, 2, 0, (qbfBrouwer qs f).color sx 1) :=
              Prod.ext hb.1 (Prod.ext hb.2.1 (Prod.ext hb.2.2.1 rfl))
            dsimp only
            rw [hsq]
            exact non_chk_bdy_y _ hb.2.2.2
          · have hnm := qbfWireSpec_no_mixed_nonwire qs f sx sy hw ht.1 ht.2.1 ht.2.2
            have hnz : ∀ oxA oyA oxB oyB : Fin 2,
                (qbfBrouwer qs f).color (sx + oxA.val) (sy + oyA.val) ≠ 0 →
                (qbfBrouwer qs f).color (sx + oxB.val) (sy + oyB.val) ≠ 0 →
                (qbfBrouwer qs f).color (sx + oxA.val) (sy + oyA.val) =
                  (qbfBrouwer qs f).color (sx + oxB.val) (sy + oyB.val) := by
              intro oxA oyA oxB oyB ha hb
              have hxA : sx + oxA.val ≠ 0 := by omega
              have hyA : sy + oyA.val ≠ 0 := by omega
              have hxB : sx + oxB.val ≠ 0 := by omega
              have hyB : sy + oyB.val ≠ 0 := by omega
              have ea : (qbfBrouwer qs f).color (sx + oxA.val) (sy + oyA.val) =
                  wireOverlayColor (qbfWireSpec qs f) (sx + oxA.val) (sy + oyA.val) := by
                simp only [qbfBrouwer, qbfBrouwerColor, hxA, hyA, ↓reduceIte]
              have eb : (qbfBrouwer qs f).color (sx + oxB.val) (sy + oyB.val) =
                  wireOverlayColor (qbfWireSpec qs f) (sx + oxB.val) (sy + oyB.val) := by
                simp only [qbfBrouwer, qbfBrouwerColor, hxB, hyB, ↓reduceIte]
              rw [ea] at ha
              rw [eb] at hb
              rw [ea, eb]
              exact hnm oxA oyA oxB oyB _ _
                (wireOverlayOpt_of_color_ne_zero ha) (wireOverlayOpt_of_color_ne_zero hb)
            exact isCheckerboard4_false_of_pairwise (hnz 0 0 1 0) (hnz 0 0 1 1) (hnz 0 0 0 1)
              (hnz 1 0 1 1) (hnz 1 0 0 1) (hnz 1 1 0 1)

private theorem non_tri_bdy_x (c10 : Color) (h : c10 = 0 ∨ c10 = 1) :
    isTrichromatic4 1 c10 0 1 = false := by
  rcases h with rfl | rfl <;> decide

private theorem non_tri_bdy_y (c01 : Color) (h : c01 = 0 ∨ c01 = 2) :
    isTrichromatic4 2 2 0 c01 = false := by
  rcases h with rfl | rfl <;> decide

/-- Exact solution classification (`0` spurious solutions): `(sx, sy)` is a trichromatic Brouwer
solution of `qbfBrouwer qs f` iff `(sx, sy) ∈ {yesSquare, noSquare, inmSquare}`. -/
theorem qbfBrouwer_sol_iff (qs : List Bool) (f : Formula qs.length) (sx sy : Nat) :
    IsBrouwerSol (qbfBrouwer qs f) sx sy = true ↔
      (sx, sy) = yesSquare qs.length ∨
      (sx, sy) = noSquare qs.length ∨
      (sx, sy) = inmSquare qs.length := by
  have htv := qbfBrouwer_terminal_verts qs f
  have hxlt := root_right_lt_gridPow qs.length
  have hylt := yMid_add_boxH_lt_gridPow qs.length
  constructor
  · intro hsol
    by_cases ht : (sx, sy) = yesSquare qs.length ∨ (sx, sy) = noSquare qs.length ∨
        (sx, sy) = inmSquare qs.length
    · exact ht
    · exfalso
      simp only [not_or] at ht
      cases hw : qbfWireSpec qs f sx sy with
      | some p =>
          have hsp := qbfWireSpec_support hw
          unfold IsBrouwerSol at hsol
          simp only [Bool.and_eq_true] at hsol
          rw [qbfBrouwer_squareVerts_of_active qs f hw] at hsol
          exact absurd hsol.2 (by rw [(localCornerColor_valid_wire_spec p.1 p.2 hsp.2.2).2.1]; decide)
      | none =>
          by_cases hx0 : sx = 0
          · subst hx0
            have hgt : yMid qs.length < sy := by
              by_cases hle : sy ≤ yMid qs.length
              · exfalso
                rw [qbfWireSpec_step_origin f] at hw
                by_cases hlt : sy < yMid qs.length
                · simp only [hlt, ↓reduceIte] at hw; cases hw
                · have heq : sy = yMid qs.length := by omega
                  rw [heq] at hw
                  have hnot : ¬ yMid qs.length < yMid qs.length := Nat.lt_irrefl _
                  simp only [hnot, ↓reduceIte] at hw; cases hw
              · omega
            have hb := qbfBrouwer_bdy_verts_zero_x qs f hgt
            unfold IsBrouwerSol at hsol
            simp only [Bool.and_eq_true] at hsol
            have hsq : squareVerts (qbfBrouwer qs f).color 0 sy =
                (1, (qbfBrouwer qs f).color 1 sy, 0, 1) :=
              Prod.ext hb.1 (Prod.ext rfl (Prod.ext hb.2.2.1 hb.2.1))
            have hnt := hsol.2
            rw [hsq] at hnt
            dsimp only at hnt
            have h10 : (qbfBrouwer qs f).color 1 sy = 0 ∨ (qbfBrouwer qs f).color 1 sy = 1 := hb.2.2.2
            rw [non_tri_bdy_x _ h10] at hnt
            cases hnt
          · by_cases hy0 : sy = 0
            · subst hy0
              have hb := qbfBrouwer_bdy_verts_zero_y qs f (sx := sx) (by omega)
              unfold IsBrouwerSol at hsol
              simp only [Bool.and_eq_true] at hsol
              have hsq : squareVerts (qbfBrouwer qs f).color sx 0 =
                  (2, 2, 0, (qbfBrouwer qs f).color sx 1) :=
                Prod.ext hb.1 (Prod.ext hb.2.1 (Prod.ext hb.2.2.1 rfl))
              have hnt := hsol.2
              rw [hsq] at hnt
              dsimp only at hnt
              have h01 : (qbfBrouwer qs f).color sx 1 = 0 ∨ (qbfBrouwer qs f).color sx 1 = 2 := hb.2.2.2
              rw [non_tri_bdy_y _ h01] at hnt
              cases hnt
            · have hnm := qbfWireSpec_no_mixed_nonwire qs f sx sy hw ht.1 ht.2.1 ht.2.2
              unfold IsBrouwerSol at hsol
              simp only [Bool.and_eq_true] at hsol
              have htri := hsol.2
              have hnz : ∀ oxA oyA oxB oyB : Fin 2,
                  (qbfBrouwer qs f).color (sx + oxA.val) (sy + oyA.val) ≠ 0 →
                  (qbfBrouwer qs f).color (sx + oxB.val) (sy + oyB.val) ≠ 0 →
                  (qbfBrouwer qs f).color (sx + oxA.val) (sy + oyA.val) =
                    (qbfBrouwer qs f).color (sx + oxB.val) (sy + oyB.val) := by
                intro oxA oyA oxB oyB ha hb
                have hxA : sx + oxA.val ≠ 0 := by omega
                have hyA : sy + oyA.val ≠ 0 := by omega
                have hxB : sx + oxB.val ≠ 0 := by omega
                have hyB : sy + oyB.val ≠ 0 := by omega
                have ea : (qbfBrouwer qs f).color (sx + oxA.val) (sy + oyA.val) =
                    wireOverlayColor (qbfWireSpec qs f) (sx + oxA.val) (sy + oyA.val) := by
                  simp only [qbfBrouwer, qbfBrouwerColor, hxA, hyA, ↓reduceIte]
                have eb : (qbfBrouwer qs f).color (sx + oxB.val) (sy + oyB.val) =
                    wireOverlayColor (qbfWireSpec qs f) (sx + oxB.val) (sy + oyB.val) := by
                  simp only [qbfBrouwer, qbfBrouwerColor, hxB, hyB, ↓reduceIte]
                rw [ea] at ha
                rw [eb] at hb
                rw [ea, eb]
                exact hnm oxA oyA oxB oyB _ _
                  (wireOverlayOpt_of_color_ne_zero ha) (wireOverlayOpt_of_color_ne_zero hb)
              have hfalse := isTrichromatic4_false_of_pairwise (hnz 0 0 1 0) (hnz 0 0 1 1)
                (hnz 0 0 0 1) (hnz 1 0 1 1) (hnz 1 0 0 1) (hnz 1 1 0 1)
              dsimp only [Fin.val_zero, Fin.val_one, Nat.add_zero] at hfalse
              unfold squareVerts at htri
              dsimp only at htri
              rw [hfalse] at htri
              cases htri
  · intro ht
    rcases ht with h | h | h
    · have hp : sx = (yesSquare qs.length).1 ∧ sy = (yesSquare qs.length).2 := by
        simpa [Prod.ext_iff] using h
      rw [hp.1, hp.2]
      unfold IsBrouwerSol
      rw [htv.1]
      dsimp only
      rw [Bool.and_eq_true, decide_eq_true_eq]
      simp only [yesSquare]
      exact ⟨⟨by omega, by unfold yMid boxH at *; omega⟩, by decide⟩
    · have hp : sx = (noSquare qs.length).1 ∧ sy = (noSquare qs.length).2 := by
        simpa [Prod.ext_iff] using h
      rw [hp.1, hp.2]
      unfold IsBrouwerSol
      rw [htv.2.1]
      dsimp only
      rw [Bool.and_eq_true, decide_eq_true_eq]
      simp only [noSquare]
      exact ⟨⟨by omega, by unfold yMid boxH at *; omega⟩, by decide⟩
    · have hp : sx = (inmSquare qs.length).1 ∧ sy = (inmSquare qs.length).2 := by
        simpa [Prod.ext_iff] using h
      rw [hp.1, hp.2]
      unfold IsBrouwerSol
      rw [htv.2.2]
      dsimp only
      rw [Bool.and_eq_true, decide_eq_true_eq]
      simp only [inmSquare]
      exact ⟨⟨by omega, by unfold yMid boxH at *; omega⟩, by decide⟩

/-! ## Section 3: Exact Open-Path Execution, Disjoint Internal Loops, & `Theorem 1.1` -/

private theorem qbfBrouwer_wireStep_eq {qs : List Bool} {f : Formula qs.length}
    {s s' : Nat × Nat} (hst : wireStep (qbfWireSpec qs f) s = some s') (prev : Option Dir) :
    ∃ dO, brouwerStep (qbfBrouwer qs f) (s.1, s.2, prev) = some (s'.1, s'.2, some dO) := by
  cases hw : qbfWireSpec qs f s.1 s.2 with
  | none => simp [wireStep, hw] at hst
  | some p =>
      simp only [wireStep, hw, Option.map_some, Option.some.injEq] at hst
      have hsp := qbfWireSpec_support hw
      have hbs := localSquareVerts_brouwerStep (qbfBrouwer qs f) s.1 s.2 p.1 p.2 hsp.2.2
        (qbfBrouwer_squareVerts_of_active qs f hw) prev
      refine ⟨p.2, ?_⟩; rw [← hst]; exact hbs.2

private theorem wirePath_implies_brouwerFollowFrom_aux (qs : List Bool) (f : Formula qs.length) :
    ∀ (k : Nat) (s t : Nat × Nat) (prev : Option Dir) (tr : List (Nat × Nat)),
      wireFollow (qbfWireSpec qs f) k s = t → wireTrace (qbfWireSpec qs f) k s = tr →
      (∀ p ∈ tr, qbfWireSpec qs f p.1 p.2 ≠ none) →
      ∃ prev', brouwerFollowFrom (qbfBrouwer qs f) k (s.1, s.2, prev) = (t.1, t.2, prev') := by
  intro k
  induction k with
  | zero => intro s t prev tr hft _ _; simp only [wireFollow] at hft; subst hft; exact ⟨prev, rfl⟩
  | succ k ih =>
      intro s t prev tr hft htt hact
      cases hst : wireStep (qbfWireSpec qs f) s with
      | none =>
          have hs : s ∈ tr := by rw [← htt]; simp only [wireTrace, hst, List.mem_cons, true_or]
          have hne := hact s hs
          simp only [wireStep, Option.map_eq_none_iff] at hst; exact absurd hst hne
      | some s' =>
          simp only [wireFollow, hst] at hft; simp only [wireTrace, hst] at htt
          obtain ⟨dO, hbs⟩ := qbfBrouwer_wireStep_eq hst prev
          have hact' : ∀ p ∈ wireTrace (qbfWireSpec qs f) k s',
              qbfWireSpec qs f p.1 p.2 ≠ none := fun p hp =>
            hact p (by rw [← htt]; exact List.mem_cons_of_mem _ hp)
          obtain ⟨prev', ihf⟩ := ih s' t (some dO) (wireTrace (qbfWireSpec qs f) k s') hft rfl hact'
          exact ⟨prev', by simp only [brouwerFollowFrom, hbs]; exact ihf⟩

private theorem brouwerStep_none_of_isSol {N : Nat} (I : BrouwerInst N) {sx sy : Nat}
    (prev : Option Dir) (hsol : IsBrouwerSol I sx sy = true) : brouwerStep I (sx, sy, prev) = none := by
  unfold IsBrouwerSol at hsol; simp only [Bool.and_eq_true] at hsol; simp [brouwerStep, brouwerNextDir, hsol.2]

private theorem brouwerFollowFrom_of_isSol {N : Nat} (I : BrouwerInst N) {sx sy : Nat}
    (prev : Option Dir) (hsol : IsBrouwerSol I sx sy = true) :
    ∀ extra : Nat, brouwerFollowFrom I extra (sx, sy, prev) = (sx, sy, prev)
  | 0 => rfl
  | extra + 1 => by simp only [brouwerFollowFrom, brouwerStep_none_of_isSol I prev hsol]

/-- Correspondence linking active `qbfWireSpec` paths from `(0, 0)` to natural `Def 1.6`
path-following `brouwerFollow (qbfBrouwer qs f) fuel` for all `fuel ≥ k`. -/
theorem wirePath_implies_brouwerFollow (qs : List Bool) (f : Formula qs.length)
    {t : Nat × Nat} {k fuel : Nat} {tr : List (Nat × Nat)}
    (hp : WirePath (qbfWireSpec qs f) (0, 0) t k tr)
    (hsol : IsBrouwerSol (qbfBrouwer qs f) t.1 t.2 = true) (hfuel : k ≤ fuel) :
    brouwerFollow (qbfBrouwer qs f) fuel = t := by
  obtain ⟨prev', hfin⟩ := wirePath_implies_brouwerFollowFrom_aux qs f k (0, 0) t none tr
    hp.follow_eq hp.trace_eq hp.all_active
  have hadd : fuel = k + (fuel - k) := by omega
  unfold brouwerFollow; rw [hadd, brouwerFollowFrom_add, hfin, brouwerFollowFrom_of_isSol _ prev' hsol (fuel - k)]

/-- Outgoing port y-coordinate of a `subWireSpec` box (`res = true` exits at `YES = ym - 4`,
`res = false` exits at `NO = ym + 4`). -/
def boxOutY (ym : Nat) (res : Bool) : Nat := if res then ym - 4 else ym + 4

/-- Exact worst-case step bound `256 * 4^k` inside a depth-`k` subformula box `S(Φ_x)`. -/
def maxSubSteps (k : Nat) : Nat := 256 * 4 ^ k

/-- Canonical polynomial-grid `Def 1.6` path-following fuel `4 ^ (n + 6) = (gridPow n)^2`. -/
def totalFuel (n : Nat) : Nat := 4 ^ (n + 6)

private theorem arch_linear_le_maxSubSteps : ∀ k : Nat, 32 * k + 88 * 2 ^ k + 41 ≤ maxSubSteps k
  | 0 => by decide
  | k + 1 => by
      have ih := arch_linear_le_maxSubSteps k
      unfold maxSubSteps at ih ⊢; rw [Nat.pow_succ 4, Nat.pow_succ 2]; omega

private theorem ymid_max_le_totalFuel : ∀ n : Nat, 8 * n + 15 + 256 * 4 ^ n ≤ 4 ^ (n + 6)
  | 0 => by decide
  | m + 1 => by
      have ih := ymid_max_le_totalFuel m
      rw [Nat.add_right_comm m 1 6, Nat.pow_succ 4 (m + 6), Nat.pow_succ 4 m]; omega

private theorem totalFuel_ge_root (n k : Nat) (hk : k ≤ maxSubSteps n) : yMid n + 4 + k + 3 ≤ totalFuel n := by
  have hlt := ymid_max_le_totalFuel n; unfold yMid maxSubSteps totalFuel at *; omega

/-! ### Disjoint Segment Partition (`SubSeg`) & Leaf / Gap / Right / Arch Paths -/

private def leafPathCheck (sat : Bool) : Bool :=
  let W := leafWireSpec 0 4 sat
  let trL := wireTrace W 16 (0, 4); let trM := wireTrace W 11 (11, 4)
  let okPt (p : Nat × Nat) :=
    match W p.1 p.2 with
    | none => false
    | some (_, dO) => decide (p.1 < 12 ∧ p.2 ≤ 8) &&
        (if dO == .W then decide (1 ≤ p.1) else true) &&
        (if dO == .S then decide (1 ≤ p.2) else true)
  (wireFollow W 16 (0, 4) == (12, if sat then 0 else 8)) &&
  (wireFollow W 11 (11, 4) == (12, if sat then 8 else 0)) &&
  (trL.length == 16) && (trM.length == 11) &&
  trL.all okPt && trM.all okPt && trL.all (fun p => !trM.contains p)

private theorem leaf_fixed_ok : ∀ sat : Bool, leafPathCheck sat = true := by decide

private theorem leafTrace_props {W : WireSpec} {tr : List (Nat × Nat)}
    (ha : ∀ p ∈ tr, (match W p.1 p.2 with
      | none => false
      | some (_, dO) => decide (p.1 < 12 ∧ p.2 ≤ 8) &&
          (if dO == .W then decide (1 ≤ p.1) else true) &&
          (if dO == .S then decide (1 ≤ p.2) else true)) = true) :
    (∀ p ∈ tr, W p.1 p.2 ≠ none) ∧
    (∀ p ∈ tr, ∀ dI dO, W p.1 p.2 = some (dI, dO) → (dO = .W → 1 ≤ p.1) ∧ (dO = .S → 1 ≤ p.2)) ∧
    (∀ p ∈ tr, p.1 < 12 ∧ p.2 ≤ 8) := by
  refine ⟨fun p hp => ?_, fun p hp dI dO hw => ?_, fun p hp => ?_⟩
  · have := ha p hp; cases hw : W p.1 p.2 <;> simp [hw] at this ⊢
  · have hm := ha p hp; simp only [hw, Bool.and_eq_true] at hm
    exact ⟨fun h => by have h1 := hm.1.2; rw [h] at h1; simpa using h1,
      fun h => by have h2 := hm.2; rw [h] at h2; simpa using h2⟩
  · have hm := ha p hp
    cases hw : W p.1 p.2 with
    | none => simp [hw] at hm
    | some _ => simp only [hw, Bool.and_eq_true, decide_eq_true_eq] at hm; exact hm.1.1

private theorem leaf_paths (xL ym : Nat) (hy : 4 ≤ ym) (sat : Bool) :
    ∃ trL trM,
      WirePath (leafWireSpec xL ym sat) (xL, ym) (xL + 12, boxOutY ym sat) 16 trL ∧
      WirePath (leafWireSpec xL ym sat) (xL + 11, ym) (xL + 12, boxOutY ym (!sat)) 11 trM ∧
      (∀ p ∈ trL, xL ≤ p.1 ∧ p.1 < xL + 12 ∧ ym - 4 ≤ p.2 ∧ p.2 ≤ ym + 4) ∧
      (∀ p ∈ trM, xL ≤ p.1 ∧ p.1 < xL + 12 ∧ ym - 4 ≤ p.2 ∧ p.2 ≤ ym + 4) ∧
      (∀ p ∈ trL, p ∉ trM) := by
  have hok := leaf_fixed_ok sat
  unfold leafPathCheck at hok
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, Bool.not_eq_true',
    List.contains_eq_mem] at hok
  obtain ⟨⟨⟨⟨⟨⟨hfL, hfM⟩, hlL⟩, hlM⟩, haL⟩, haM⟩, hdj⟩ := hok
  let W0 := leafWireSpec 0 4 sat
  have hL := leafTrace_props (W := W0) fun p hp => by simpa [decide_eq_true_eq, beq_iff_eq] using haL p hp
  have hM := leafTrace_props (W := W0) fun p hp => by simpa [decide_eq_true_eq, beq_iff_eq] using haM p hp
  have hshift : ∀ p : Nat × Nat, leafWireSpec xL ym sat (p.1 + xL) (p.2 + (ym - 4)) = W0 p.1 p.2 :=
    fun p => leafWireSpec_shift hy (by decide) (by omega) (by omega)
  let trL := (wireTrace W0 16 (0, 4)).map fun p => (p.1 + xL, p.2 + (ym - 4))
  let trM := (wireTrace W0 11 (11, 4)).map fun p => (p.1 + xL, p.2 + (ym - 4))
  have hpL := wirePath_shift xL (ym - 4)
    (⟨hfL, rfl, hlL, hL.1⟩ : WirePath W0 (0, 4) (12, if sat then 0 else 8) 16 _) hL.2.1 fun p _ => hshift p
  have hpM := wirePath_shift xL (ym - 4)
    (⟨hfM, rfl, hlM, hM.1⟩ : WirePath W0 (11, 4) (12, if sat then 8 else 0) 11 _) hM.2.1 fun p _ => hshift p
  refine ⟨trL, trM, ?_, ?_, fun p hp => ?_, fun p hp => ?_, fun p hpL' hpM' => ?_⟩
  · cases sat <;> simpa [trL, W0, boxOutY, Nat.add_comm 12 xL, show 4 + (ym - 4) = ym by omega,
      show 8 + (ym - 4) = ym + 4 by omega, show 0 + (ym - 4) = ym - 4 by omega] using hpL
  · cases sat <;> simpa [trM, W0, boxOutY, Nat.add_comm 11 xL, Nat.add_comm 12 xL,
      show 4 + (ym - 4) = ym by omega, show 8 + (ym - 4) = ym + 4 by omega,
      show 0 + (ym - 4) = ym - 4 by omega] using hpM
  · simp only [trL, List.mem_map] at hp; rcases hp with ⟨q, hq, rfl⟩; have := hL.2.2 q hq; omega
  · simp only [trM, List.mem_map] at hp; rcases hp with ⟨q, hq, rfl⟩; have := hM.2.2 q hq; omega
  · simp only [trL, trM, List.mem_map] at hpL' hpM'
    rcases hpL' with ⟨q1, hq1, hEq1⟩; rcases hpM' with ⟨q2, hq2, hEq2⟩
    have hqeq : q1 = q2 := Prod.ext (by have := congrArg Prod.fst (hEq1.trans hEq2.symm); omega)
      (by have := congrArg Prod.snd (hEq1.trans hEq2.symm); omega)
    subst hqeq; exact absurd hq2 (by simpa [W0] using hdj q1 hq1)

private inductive SubSeg
  | leftIn | c0L | c0M | gapArch | gapBack | gapCross | c1L | c1M | archE | archW | rOut | rW | rInm | rPass
  deriving DecidableEq

private inductive SubZone | z0 | z1 | z2 | z3 | z4 deriving DecidableEq

private def SubSeg.zone : SubSeg → SubZone
  | .leftIn => .z0 | .c0L | .c0M => .z1 | .gapArch | .gapBack | .gapCross => .z2
  | .c1L | .c1M | .archE | .archW => .z3 | .rOut | .rW | .rInm | .rPass => .z4

private def subGeoMem (xL w ym h : Nat) (q : Bool) (c0L c0M c1L c1M : (Nat × Nat) → Prop)
    (p : Nat × Nat) : SubSeg → Prop
  | .leftIn => p.2 = ym ∧ xL ≤ p.1 ∧ p.1 < xL + 4
  | .c0L => c0L p ∧ xL + 4 ≤ p.1 ∧ p.1 < xL + 4 + w ∧ ym - h ≤ p.2 ∧ p.2 ≤ ym + h
  | .c0M => c0M p ∧ xL + 4 ≤ p.1 ∧ p.1 < xL + 4 + w ∧ ym - h ≤ p.2 ∧ p.2 ≤ ym + h
  | .gapArch =>
      let xR0 := xL + 4 + w
      if !q then (p.2 = ym + 4 ∧ xR0 ≤ p.1 ∧ p.1 ≤ xR0 + 4) ∨
        (p.1 = xR0 + 4 ∧ ym + 4 < p.2 ∧ p.2 ≤ ym + h + 8) ∨
        (p.2 = ym + h + 8 ∧ xR0 + 5 ≤ p.1 ∧ p.1 < xR0 + 16)
      else (p.2 = ym - 4 ∧ xR0 ≤ p.1 ∧ p.1 ≤ xR0 + 4) ∨
        (p.1 = xR0 + 4 ∧ ym - h - 8 ≤ p.2 ∧ p.2 < ym - 4) ∨
        (p.2 = ym - h - 8 ∧ xR0 + 5 ≤ p.1 ∧ p.1 < xR0 + 16)
  | .gapBack =>
      let xR0 := xL + 4 + w
      if !q then (p.2 = ym + h + 4 ∧ xR0 + 8 ≤ p.1 ∧ p.1 < xR0 + 16) ∨
        (p.1 = xR0 + 8 ∧ ym ≤ p.2 ∧ p.2 < ym + h + 4) ∨ (p.2 = ym ∧ xR0 ≤ p.1 ∧ p.1 ≤ xR0 + 7)
      else (p.2 = ym - h - 4 ∧ xR0 + 8 ≤ p.1 ∧ p.1 < xR0 + 16) ∨
        (p.1 = xR0 + 8 ∧ ym - h - 4 < p.2 ∧ p.2 ≤ ym) ∨ (p.2 = ym ∧ xR0 ≤ p.1 ∧ p.1 ≤ xR0 + 7)
  | .gapCross =>
      let xR0 := xL + 4 + w
      if !q then (p.2 = ym - 4 ∧ xR0 ≤ p.1 ∧ p.1 ≤ xR0 + 12) ∨
        (p.1 = xR0 + 12 ∧ ym - 4 < p.2 ∧ p.2 ≤ ym) ∨ (p.2 = ym ∧ xR0 + 13 ≤ p.1 ∧ p.1 < xR0 + 16)
      else (p.2 = ym + 4 ∧ xR0 ≤ p.1 ∧ p.1 ≤ xR0 + 12) ∨
        (p.1 = xR0 + 12 ∧ ym ≤ p.2 ∧ p.2 < ym + 4) ∨ (p.2 = ym ∧ xR0 + 13 ≤ p.1 ∧ p.1 < xR0 + 16)
  | .c1L => c1L p ∧ xL + 4 + w + 16 ≤ p.1 ∧ p.1 < xL + 4 + w + 16 + w ∧ ym - h ≤ p.2 ∧ p.2 ≤ ym + h
  | .c1M => c1M p ∧ xL + 4 + w + 16 ≤ p.1 ∧ p.1 < xL + 4 + w + 16 + w ∧ ym - h ≤ p.2 ∧ p.2 ≤ ym + h
  | .archE => p.2 = (if !q then ym + h + 8 else ym - h - 8) ∧
      xL + 4 + w + 16 ≤ p.1 ∧ p.1 < xL + 4 + w + 16 + w
  | .archW => p.2 = (if !q then ym + h + 4 else ym - h - 4) ∧
      xL + 4 + w + 16 ≤ p.1 ∧ p.1 < xL + 4 + w + 16 + w
  | .rOut =>
      let xR1 := xL + 4 + w + 16 + w
      if !q then (p.2 = ym + h + 8 ∧ xR1 ≤ p.1 ∧ p.1 ≤ xR1 + 8) ∨
        (p.1 = xR1 + 8 ∧ ym + 4 ≤ p.2 ∧ p.2 < ym + h + 8) ∨
        (p.2 = ym + 4 ∧ xR1 + 9 ≤ p.1 ∧ p.1 < xR1 + 12)
      else (p.2 = ym - h - 8 ∧ xR1 ≤ p.1 ∧ p.1 ≤ xR1 + 8) ∨
        (p.1 = xR1 + 8 ∧ ym - h - 8 < p.2 ∧ p.2 ≤ ym - 4) ∨
        (p.2 = ym - 4 ∧ xR1 + 9 ≤ p.1 ∧ p.1 < xR1 + 12)
  | .rW =>
      let xR1 := xL + 4 + w + 16 + w
      if !q then (p.2 = ym + 4 ∧ xR1 ≤ p.1 ∧ p.1 ≤ xR1 + 4) ∨
        (p.1 = xR1 + 4 ∧ ym + 4 < p.2 ∧ p.2 ≤ ym + h + 4) ∨
        (p.2 = ym + h + 4 ∧ xR1 ≤ p.1 ∧ p.1 ≤ xR1 + 3)
      else (p.2 = ym - 4 ∧ xR1 ≤ p.1 ∧ p.1 ≤ xR1 + 4) ∨
        (p.1 = xR1 + 4 ∧ ym - h - 4 ≤ p.2 ∧ p.2 < ym - 4) ∨
        (p.2 = ym - h - 4 ∧ xR1 ≤ p.1 ∧ p.1 ≤ xR1 + 3)
  | .rInm => p.2 = ym ∧ xL + 4 + w + 16 + w ≤ p.1 ∧ p.1 < xL + 4 + w + 16 + w + 12
  | .rPass => p.2 = (if !q then ym - 4 else ym + 4) ∧
      xL + 4 + w + 16 + w ≤ p.1 ∧ p.1 < xL + 4 + w + 16 + w + 12

private def xInZone (xL w : Nat) (z : SubZone) (x : Nat) : Prop :=
  match z with
  | .z0 => xL ≤ x ∧ x < xL + 4 | .z1 => xL + 4 ≤ x ∧ x < xL + 4 + w
  | .z2 => xL + 4 + w ≤ x ∧ x < xL + 4 + w + 16
  | .z3 => xL + 4 + w + 16 ≤ x ∧ x < xL + 4 + w + 16 + w
  | .z4 => xL + 4 + w + 16 + w ≤ x ∧ x < xL + 4 + w + 16 + w + 12

private theorem subGeoMem_xZone {xL w ym h : Nat} {q : Bool} {c0L c0M c1L c1M : (Nat × Nat) → Prop}
    {p : Nat × Nat} {s : SubSeg} (hm : subGeoMem xL w ym h q c0L c0M c1L c1M p s) :
    xInZone xL w s.zone p.1 := by
  cases s <;> simp only [subGeoMem, SubSeg.zone, xInZone] at hm ⊢
  all_goals try (cases q <;> simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hm)
  all_goals omega

private theorem subGeoMem_box {xL w ym h : Nat} {q : Bool} {c0L c0M c1L c1M : (Nat × Nat) → Prop}
    {p : Nat × Nat} {s : SubSeg} (hy : h + 8 ≤ ym)
    (hm : subGeoMem xL w ym h q c0L c0M c1L c1M p s) :
    xL ≤ p.1 ∧ p.1 < xL + 4 + w + 16 + w + 12 ∧ ym - (h + 8) ≤ p.2 ∧ p.2 ≤ ym + (h + 8) := by
  cases s <;> simp only [subGeoMem] at hm
  all_goals try (cases q <;> simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hm)
  all_goals omega

private theorem subGeoMem_disjoint {xL w ym h : Nat} {q : Bool} {c0L c0M c1L c1M : (Nat × Nat) → Prop}
    (hh : 4 ≤ h) (hy : h + 12 ≤ ym) (hc0 : ∀ p, c0L p → ¬ c0M p) (hc1 : ∀ p, c1L p → ¬ c1M p)
    {s1 s2 : SubSeg} (hne : s1 ≠ s2) {p : Nat × Nat}
    (h1 : subGeoMem xL w ym h q c0L c0M c1L c1M p s1)
    (h2 : subGeoMem xL w ym h q c0L c0M c1L c1M p s2) : False := by
  by_cases hz : s1.zone = s2.zone
  · cases s1 <;> cases s2 <;> simp only [SubSeg.zone] at hz <;> try exact absurd hz (by decide)
    all_goals try exact hne rfl
    all_goals try exact hc0 p h1.1 h2.1
    all_goals try exact hc0 p h2.1 h1.1
    all_goals try exact hc1 p h1.1 h2.1
    all_goals try exact hc1 p h2.1 h1.1
    all_goals (cases q <;>
      simp only [subGeoMem, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h1 h2 <;> omega)
  · have hx1 := subGeoMem_xZone h1; have hx2 := subGeoMem_xZone h2
    revert hz hx1 hx2; generalize s1.zone = za; generalize s2.zone = zb
    cases za <;> cases zb <;> simp [xInZone] <;> omega

private theorem optMap_ite {α β : Type} (f : α → β) (P : Prop) [Decidable P] (a b : Option α) :
    (if P then a else b).map f = if P then a.map f else b.map f := by split_ifs <;> rfl

private theorem gapWireSpec_vflip (xR0 ym hSub sx sy : Nat) (hy : hSub + 8 ≤ ym)
    (_hlo : ym - hSub - 8 ≤ sy) (hhi : sy ≤ ym + hSub + 8) :
    gapWireSpec xR0 ym hSub true sx (2 * ym - sy) =
      (gapWireSpec xR0 ym hSub false sx sy).map fun p => (p.1.vflip, p.2.vflip) := by
  by_cases hbx : sx < xR0 ∨ xR0 + 16 ≤ sx
  · simp [gapWireSpec, hbx]
  · simp only [gapWireSpec, hbx, ↓reduceIte, Bool.not_true, Bool.not_false, Bool.false_eq_true]
    have e1 : (2 * ym - sy = ym - 4) = (sy = ym + 4) := propext (by omega)
    have e6 : (2 * ym - sy = ym) = (sy = ym) := propext (by omega)
    have e7 : (2 * ym - sy = ym + 4) = (sy = ym - 4) := propext (by omega)
    have e3 : (2 * ym - sy = ym - hSub - 8) = (sy = ym + hSub + 8) := propext (by omega)
    have e4 : (2 * ym - sy = ym - hSub - 4) = (sy = ym + hSub + 4) := propext (by omega)
    have e2 : (ym - hSub - 8 < 2 * ym - sy ∧ 2 * ym - sy < ym - 4) =
        (ym + 4 < sy ∧ sy < ym + hSub + 8) := propext (by omega)
    have e5 : (ym - hSub - 4 < 2 * ym - sy ∧ 2 * ym - sy < ym) =
        (ym < sy ∧ sy < ym + hSub + 4) := propext (by omega)
    have e8 : (ym < 2 * ym - sy ∧ 2 * ym - sy < ym + 4) = (ym - 4 < sy ∧ sy < ym) := propext (by omega)
    simp only [e1, e2, e3, e4, e5, e6, e7, e8, optMap_ite, Option.map_some, Option.map_none, Dir.vflip]

private theorem rightWireSpec_vflip (xR1 ym hSub sx sy : Nat) (hy : hSub + 8 ≤ ym)
    (_hlo : ym - hSub - 8 ≤ sy) (hhi : sy ≤ ym + hSub + 8) :
    rightWireSpec xR1 ym hSub true sx (2 * ym - sy) =
      (rightWireSpec xR1 ym hSub false sx sy).map fun p => (p.1.vflip, p.2.vflip) := by
  by_cases hbx : sx < xR1 ∨ xR1 + 12 ≤ sx
  · simp [rightWireSpec, hbx]
  · simp only [rightWireSpec, hbx, ↓reduceIte, Bool.not_true, Bool.not_false, Bool.false_eq_true]
    have e1 : (2 * ym - sy = ym - 4) = (sy = ym + 4) := propext (by omega)
    have e2 : (ym - hSub - 4 < 2 * ym - sy ∧ 2 * ym - sy < ym - 4) =
        (ym + 4 < sy ∧ sy < ym + hSub + 4) := propext (by omega)
    have e3 : (2 * ym - sy = ym - hSub - 4) = (sy = ym + hSub + 4) := propext (by omega)
    have e4 : (2 * ym - sy = ym - hSub - 8) = (sy = ym + hSub + 8) := propext (by omega)
    have e5 : (ym - hSub - 8 < 2 * ym - sy ∧ 2 * ym - sy < ym - 4) =
        (ym + 4 < sy ∧ sy < ym + hSub + 8) := propext (by omega)
    have e6 : (2 * ym - sy = ym) = (sy = ym) := propext (by omega)
    have e7 : (2 * ym - sy = ym + 4) = (sy = ym - 4) := propext (by omega)
    simp only [e1, e2, e3, e4, e5, e6, e7, optMap_ite, Option.map_some, Option.map_none, Dir.vflip]

private theorem subGeoMem_vflip_seg {xL w ym h : Nat} {c0L c0M c1L c1M : (Nat × Nat) → Prop}
    {s : SubSeg} (hs : s = .gapArch ∨ s = .gapBack ∨ s = .gapCross ∨ s = .rOut ∨ s = .rW)
    (hy : h + 12 ≤ ym) {p : Nat × Nat} (hm : subGeoMem xL w ym h false c0L c0M c1L c1M p s) :
    (1 ≤ p.2 ∧ p.2 + 1 ≤ 2 * ym) ∧ subGeoMem xL w ym h true c0L c0M c1L c1M (p.1, 2 * ym - p.2) s := by
  rcases hs with rfl | rfl | rfl | rfl | rfl
  all_goals
    simp only [subGeoMem, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hm ⊢
    rcases hm with hA | hB | hC
    · exact ⟨⟨by omega, by omega⟩, Or.inl ⟨by omega, by omega, by omega⟩⟩
    · exact ⟨⟨by omega, by omega⟩, Or.inr (Or.inl ⟨by omega, by omega, by omega⟩)⟩
    · exact ⟨⟨by omega, by omega⟩, Or.inr (Or.inr ⟨by omega, by omega, by omega⟩)⟩

private theorem vflip_seg {W : Bool → WireSpec} {s t : Nat × Nat} {ym k xL w h : Nat}
    {c0L c0M c1L c1M : (Nat × Nat) → Prop} {seg : SubSeg}
    (hs : seg = .gapArch ∨ seg = .gapBack ∨ seg = .gapCross ∨ seg = .rOut ∨ seg = .rW) (hy : h + 12 ≤ ym)
    (hfalse : ∃ tr, WirePath (W false) s t k tr ∧ ∀ p ∈ tr, subGeoMem xL w ym h false c0L c0M c1L c1M p seg)
    (hvflip : ∀ p, subGeoMem xL w ym h false c0L c0M c1L c1M p seg →
      W true p.1 (2 * ym - p.2) = (W false p.1 p.2).map fun d => (d.1.vflip, d.2.vflip)) :
    ∃ tr, WirePath (W true) (s.1, 2 * ym - s.2) (t.1, 2 * ym - t.2) k tr ∧
      ∀ p ∈ tr, subGeoMem xL w ym h true c0L c0M c1L c1M p seg := by
  obtain ⟨tr, hp, hm⟩ := hfalse
  refine ⟨_, wirePath_vflip ym hp (fun p h => (subGeoMem_vflip_seg hs hy (hm p h)).1)
    (fun p h => hvflip p (hm p h)), fun p hp' => ?_⟩
  simp only [List.mem_map] at hp'; rcases hp' with ⟨r, hr, rfl⟩; exact (subGeoMem_vflip_seg hs hy (hm r hr)).2

private theorem gap_connector_paths {xL w ym h : Nat} (hy : h + 12 ≤ ym) (hh : 4 ≤ h)
    (hx : 1 ≤ xL + 4 + w) {c0L c0M c1L c1M : (Nat × Nat) → Prop} (q : Bool) :
    let xR0 := xL + 4 + w
    let M := subGeoMem xL w ym h q c0L c0M c1L c1M
    (∃ tr, WirePath (gapWireSpec xR0 ym h q) (xR0, if !q then ym + 4 else ym - 4)
        (xR0 + 16, if !q then ym + h + 8 else ym - h - 8) (h + 20) tr ∧ ∀ p ∈ tr, M p .gapArch) ∧
    (∃ tr, WirePath (gapWireSpec xR0 ym h q) (xR0 + 15, if !q then ym + h + 4 else ym - h - 4)
        (xR0 - 1, ym) (h + 20) tr ∧ ∀ p ∈ tr, M p .gapBack) ∧
    (∃ tr, WirePath (gapWireSpec xR0 ym h q) (xR0, if !q then ym - 4 else ym + 4)
        (xR0 + 16, ym) 20 tr ∧ ∀ p ∈ tr, M p .gapCross) := by
  intro xR0 M
  have hArchF : ∃ tr, WirePath (gapWireSpec xR0 ym h false) (xR0, ym + 4) (xR0 + 16, ym + h + 8)
      (h + 20) tr ∧ ∀ p ∈ tr, subGeoMem xL w ym h false c0L c0M c1L c1M p .gapArch := by
    obtain ⟨t1, p1, m1⟩ := walkDir_path (W := gapWireSpec xR0 ym h false) .E xR0 (ym + 4) 4 (by simp) fun i hi => by
      simp only [stepDirN]; rw [gapWireSpec, ite_eq_right (by omega)]; simp only [Bool.not_false, ↓reduceIte, and_true]
      rw [ite_eq_left (by omega)]
    have h2 : gapWireSpec xR0 ym h false (xR0 + 4) (ym + 4) = some (.E, .N) := by
      rw [gapWireSpec, ite_eq_right (by omega)]; simp only [Bool.not_false, ↓reduceIte, and_true]
      (repeat rw [ite_eq_right (by omega)]); rw [ite_eq_left (by omega)]
    obtain ⟨t3, p3, m3⟩ := walkDir_path (W := gapWireSpec xR0 ym h false) .N (xR0 + 4) (ym + 5) (h + 3)
      (by simp) fun i hi => by
      simp only [stepDirN]; rw [gapWireSpec, ite_eq_right (by omega)]; simp only [Bool.not_false, ↓reduceIte]
      (repeat rw [ite_eq_right (by omega)]); rw [ite_eq_left]; exact ⟨by omega, by omega, by omega⟩
    have h4 : gapWireSpec xR0 ym h false (xR0 + 4) (ym + h + 8) = some (.N, .E) := by
      rw [gapWireSpec, ite_eq_right (by omega)]; simp only [Bool.not_false, ↓reduceIte, and_true]
      (repeat rw [ite_eq_right (by omega)]); rw [ite_eq_left (by omega)]
    obtain ⟨t5, p5, m5⟩ := walkDir_path (W := gapWireSpec xR0 ym h false) .E (xR0 + 5) (ym + h + 8) 11
      (by simp) fun i hi => by
      simp only [stepDirN]; rw [gapWireSpec, ite_eq_right (by omega)]; simp only [Bool.not_false, ↓reduceIte, and_true]
      (repeat rw [ite_eq_right (by omega)]); rw [ite_eq_left (by omega)]
    refine ⟨(t1 ++ [(xR0 + 4, ym + 4)]) ++ (t3 ++ ([(xR0 + 4, ym + h + 8)] ++ t5)), ?_, ?_⟩
    · simpa [stepDirN, Dir.stepSq, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using
        wirePath_trans (wirePath_trans p1 (wirePath_step1 h2))
          (wirePath_trans ((show stepDirN .N (h + 3) (xR0 + 4) (ym + 5) = (xR0 + 4, ym + h + 8) by
            simp [stepDirN]; omega) ▸ p3) (wirePath_trans (wirePath_step1 h4) p5))
    · intro p hp; simp only [List.mem_append, List.mem_singleton] at hp
      simp only [subGeoMem, inWalkBox, Bool.not_false, ↓reduceIte] at m1 m3 m5 ⊢
      rcases hp with ((h | rfl) | h | rfl | h)
      · have := m1 p h; exact Or.inl ⟨by omega, by omega, by omega⟩
      · exact Or.inl ⟨rfl, by omega, by omega⟩
      · have := m3 p h; exact Or.inr (Or.inl ⟨by omega, by omega, by omega⟩)
      · exact Or.inr (Or.inl ⟨rfl, by omega, by omega⟩)
      · have := m5 p h; exact Or.inr (Or.inr ⟨by omega, by omega, by omega⟩)
  have hBackF : ∃ tr, WirePath (gapWireSpec xR0 ym h false) (xR0 + 15, ym + h + 4) (xR0 - 1, ym)
      (h + 20) tr ∧ ∀ p ∈ tr, subGeoMem xL w ym h false c0L c0M c1L c1M p .gapBack := by
    obtain ⟨t1, p1, m1⟩ := walkDir_path (W := gapWireSpec xR0 ym h false) .W (xR0 + 15) (ym + h + 4) 7
      ⟨fun _ => by omega, fun h_ => by cases h_⟩ fun i hi => by
        simp only [stepDirN]; rw [gapWireSpec, ite_eq_right (by omega)]
        simp only [Bool.not_false, ↓reduceIte, and_true]
        (repeat rw [ite_eq_right (by omega)]); rw [ite_eq_left (by omega)]
    have h2 : gapWireSpec xR0 ym h false (xR0 + 8) (ym + h + 4) = some (.W, .S) := by
      rw [gapWireSpec, ite_eq_right (by omega)]; simp only [Bool.not_false, ↓reduceIte, and_true]
      (repeat rw [ite_eq_right (by omega)]); rw [ite_eq_left (by omega)]
    obtain ⟨t3, p3, m3⟩ := walkDir_path (W := gapWireSpec xR0 ym h false) .S (xR0 + 8) (ym + h + 3) (h + 3)
      ⟨fun h_ => (by cases h_), fun _ => by omega⟩ fun i hi => by
        simp only [stepDirN]; rw [gapWireSpec, ite_eq_right (by omega)]; simp only [Bool.not_false, ↓reduceIte]
        (repeat rw [ite_eq_right (by omega)]); rw [ite_eq_left]; exact ⟨by omega, by omega, by omega⟩
    have h4 : gapWireSpec xR0 ym h false (xR0 + 8) ym = some (.S, .W) := by
      rw [gapWireSpec, ite_eq_right (by omega)]; simp only [Bool.not_false, ↓reduceIte, and_true]
      (repeat rw [ite_eq_right (by omega)]); rw [ite_eq_left (by omega)]
    obtain ⟨t5, p5, m5⟩ := walkDir_path (W := gapWireSpec xR0 ym h false) .W (xR0 + 7) ym 8
      ⟨fun _ => by omega, fun h_ => by cases h_⟩ fun i hi => by
        simp only [stepDirN]; rw [gapWireSpec, ite_eq_right (by omega)]
        simp only [Bool.not_false, ↓reduceIte, and_true]
        (repeat rw [ite_eq_right (by omega)]); rw [ite_eq_left (by omega)]
    have p1' : WirePath (gapWireSpec xR0 ym h false) (xR0 + 15, ym + h + 4) (xR0 + 8, ym + h + 4) 7 t1 := by
      simpa [stepDirN, show xR0 + 15 - 7 = xR0 + 8 by omega] using p1
    have p3' : WirePath (gapWireSpec xR0 ym h false) (xR0 + 8, ym + h + 3) (xR0 + 8, ym) (h + 3) t3 := by
      simpa [stepDirN, show ym + h + 3 - (h + 3) = ym by omega] using p3
    have hq := wirePath_trans (wirePath_trans p1' (wirePath_step1 h2))
      (wirePath_trans p3' (wirePath_trans (wirePath_step1 h4) p5)); simp only [stepDirN] at hq
    rw [show xR0 + 7 - 8 = xR0 - 1 by omega, show (7 + 1) + (h + 3 + (1 + 8)) = h + 20 by omega] at hq
    refine ⟨_, hq, ?_⟩
    · intro p hp; simp only [List.mem_append, List.mem_singleton] at hp
      simp only [subGeoMem, inWalkBox, Bool.not_false, ↓reduceIte] at m1 m3 m5 ⊢
      rcases hp with ((h | rfl) | h | rfl | h)
      · have := m1 p h; exact Or.inl ⟨by omega, by omega, by omega⟩
      · exact Or.inl ⟨rfl, by omega, by omega⟩
      · have := m3 p h; exact Or.inr (Or.inl ⟨by omega, by omega, by omega⟩)
      · exact Or.inr (Or.inl ⟨rfl, by omega, by omega⟩)
      · have := m5 p h; exact Or.inr (Or.inr ⟨by omega, by omega, by omega⟩)
  have hCrossF : ∃ tr, WirePath (gapWireSpec xR0 ym h false) (xR0, ym - 4) (xR0 + 16, ym) 20 tr ∧
      ∀ p ∈ tr, subGeoMem xL w ym h false c0L c0M c1L c1M p .gapCross := by
    obtain ⟨t1, p1, m1⟩ := walkDir_path (W := gapWireSpec xR0 ym h false) .E xR0 (ym - 4) 12 (by simp) fun i hi => by
      simp only [stepDirN]; rw [gapWireSpec, ite_eq_right (by omega)]; simp only [Bool.not_false, ↓reduceIte, and_true]
      (repeat rw [ite_eq_right (by omega)]); rw [ite_eq_left (by omega)]
    have h2 : gapWireSpec xR0 ym h false (xR0 + 12) (ym - 4) = some (.E, .N) := by
      rw [gapWireSpec, ite_eq_right (by omega)]; simp only [Bool.not_false, ↓reduceIte, and_true]
      (repeat rw [ite_eq_right (by omega)]); rw [ite_eq_left (by omega)]
    obtain ⟨t3, p3, m3⟩ := walkDir_path (W := gapWireSpec xR0 ym h false) .N (xR0 + 12) (ym - 3) 3
      (by simp) fun i hi => by
      simp only [stepDirN]; rw [gapWireSpec, ite_eq_right (by omega)]; simp only [Bool.not_false, ↓reduceIte]
      (repeat rw [ite_eq_right (by omega)]); rw [ite_eq_left]; exact ⟨by omega, by omega, by omega⟩
    have h4 : gapWireSpec xR0 ym h false (xR0 + 12) ym = some (.N, .E) := by
      rw [gapWireSpec, ite_eq_right (by omega)]; simp only [Bool.not_false, ↓reduceIte, and_true]
      (repeat rw [ite_eq_right (by omega)]); rw [ite_eq_left (by omega)]
    obtain ⟨t5, p5, m5⟩ := walkDir_path (W := gapWireSpec xR0 ym h false) .E (xR0 + 13) ym 3 (by simp) fun i hi => by
      simp only [stepDirN]; rw [gapWireSpec, ite_eq_right (by omega)]; simp only [Bool.not_false, ↓reduceIte, and_true]
      (repeat rw [ite_eq_right (by omega)]); rw [ite_eq_left (by omega)]
    have p3' : WirePath (gapWireSpec xR0 ym h false) (xR0 + 12, ym - 4 + 1) (xR0 + 12, ym) 3 t3 := by
      simpa [stepDirN, show ym - 3 = ym - 4 + 1 by omega, show ym - 4 + 1 + 3 = ym by omega] using p3
    have hq := wirePath_trans (wirePath_trans p1 (wirePath_step1 h2))
      (wirePath_trans p3' (wirePath_trans (wirePath_step1 h4) p5)); simp only [stepDirN] at hq
    rw [show xR0 + 13 + 3 = xR0 + 16 by omega, show (12 + 1) + (3 + (1 + 3)) = 20 by omega] at hq
    refine ⟨_, hq, ?_⟩
    · intro p hp; simp only [List.mem_append, List.mem_singleton] at hp
      simp only [subGeoMem, inWalkBox, Bool.not_false, ↓reduceIte] at m1 m3 m5 ⊢
      rcases hp with ((h | rfl) | h | rfl | h)
      · have := m1 p h; exact Or.inl ⟨by omega, by omega, by omega⟩
      · exact Or.inl ⟨rfl, by omega, by omega⟩
      · have := m3 p h; exact Or.inr (Or.inl ⟨by omega, by omega, by omega⟩)
      · exact Or.inr (Or.inl ⟨rfl, by omega, by omega⟩)
      · have := m5 p h; exact Or.inr (Or.inr ⟨by omega, by omega, by omega⟩)
  cases q
  · exact ⟨hArchF, hBackF, hCrossF⟩
  · refine ⟨?_, ?_, ?_⟩
    · simpa [show 2 * ym - (ym + 4) = ym - 4 by omega, show 2 * ym - (ym + h + 8) = ym - h - 8 by omega] using
        vflip_seg (Or.inl rfl) hy hArchF fun p hp => gapWireSpec_vflip xR0 ym h p.1 p.2 (by omega)
          (by have := (subGeoMem_box (by omega : h + 8 ≤ ym) hp).2.2.1; omega)
          (by have := (subGeoMem_box (by omega : h + 8 ≤ ym) hp).2.2.2; omega)
    · simpa [show 2 * ym - (ym + h + 4) = ym - h - 4 by omega, show 2 * ym - ym = ym by omega] using
        vflip_seg (Or.inr (Or.inl rfl)) hy hBackF fun p hp => gapWireSpec_vflip xR0 ym h p.1 p.2 (by omega)
          (by have := (subGeoMem_box (by omega : h + 8 ≤ ym) hp).2.2.1; omega)
          (by have := (subGeoMem_box (by omega : h + 8 ≤ ym) hp).2.2.2; omega)
    · simpa [show 2 * ym - (ym - 4) = ym + 4 by omega, show 2 * ym - ym = ym by omega] using
        vflip_seg (Or.inr (Or.inr (Or.inl rfl))) hy hCrossF fun p hp => gapWireSpec_vflip xR0 ym h p.1 p.2 (by omega)
          (by have := (subGeoMem_box (by omega : h + 8 ≤ ym) hp).2.2.1; omega)
          (by have := (subGeoMem_box (by omega : h + 8 ≤ ym) hp).2.2.2; omega)

private theorem right_connector_paths {xL w ym h : Nat} (hy : h + 12 ≤ ym) (hh : 4 ≤ h)
    (hx : 1 ≤ xL + 4 + w + 16 + w) {c0L c0M c1L c1M : (Nat × Nat) → Prop} (q : Bool) :
    let xR1 := xL + 4 + w + 16 + w
    let M := subGeoMem xL w ym h q c0L c0M c1L c1M
    (∃ tr, WirePath (rightWireSpec xR1 ym h q) (xR1, if !q then ym + h + 8 else ym - h - 8)
        (xR1 + 12, if !q then ym + 4 else ym - 4) (h + 16) tr ∧ ∀ p ∈ tr, M p .rOut) ∧
    (∃ tr, WirePath (rightWireSpec xR1 ym h q) (xR1, if !q then ym + 4 else ym - 4)
        (xR1 - 1, if !q then ym + h + 4 else ym - h - 4) (h + 9) tr ∧ ∀ p ∈ tr, M p .rW) ∧
    (∃ tr, WirePath (rightWireSpec xR1 ym h q) (xR1 + 11, ym) (xR1 - 1, ym) 12 tr ∧ ∀ p ∈ tr, M p .rInm) ∧
    (∃ tr, WirePath (rightWireSpec xR1 ym h q) (xR1, if !q then ym - 4 else ym + 4)
        (xR1 + 12, if !q then ym - 4 else ym + 4) 12 tr ∧ ∀ p ∈ tr, M p .rPass) := by
  intro xR1 M
  have hOutF : ∃ tr, WirePath (rightWireSpec xR1 ym h false) (xR1, ym + h + 8) (xR1 + 12, ym + 4)
      (h + 16) tr ∧ ∀ p ∈ tr, subGeoMem xL w ym h false c0L c0M c1L c1M p .rOut := by
    obtain ⟨t1, p1, m1⟩ := walkDir_path (W := rightWireSpec xR1 ym h false) .E xR1 (ym + h + 8) 8
      (by simp) fun i hi => by
      simp only [stepDirN]; rw [rightWireSpec, ite_eq_right (by omega)]
      simp only [Bool.not_false, ↓reduceIte, and_true]
      (repeat rw [ite_eq_right (by omega)]); rw [ite_eq_left (by omega)]
    have h2 : rightWireSpec xR1 ym h false (xR1 + 8) (ym + h + 8) = some (.E, .S) := by
      rw [rightWireSpec, ite_eq_right (by omega)]; simp only [Bool.not_false, ↓reduceIte, and_true]
      (repeat rw [ite_eq_right (by omega)]); rw [ite_eq_left (by omega)]
    obtain ⟨t3, p3, m3⟩ := walkDir_path (W := rightWireSpec xR1 ym h false) .S (xR1 + 8) (ym + h + 7) (h + 3)
      ⟨fun h_ => (by cases h_), fun _ => by omega⟩ fun i hi => by
        simp only [stepDirN]; rw [rightWireSpec, ite_eq_right (by omega)]; simp only [Bool.not_false, ↓reduceIte]
        (repeat rw [ite_eq_right (by omega)]); rw [ite_eq_left]; exact ⟨by omega, by omega, by omega⟩
    have h4 : rightWireSpec xR1 ym h false (xR1 + 8) (ym + 4) = some (.S, .E) := by
      rw [rightWireSpec, ite_eq_right (by omega)]; simp only [Bool.not_false, ↓reduceIte, and_true]
      (repeat rw [ite_eq_right (by omega)]); rw [ite_eq_left (by omega)]
    obtain ⟨t5, p5, m5⟩ := walkDir_path (W := rightWireSpec xR1 ym h false) .E (xR1 + 9) (ym + 4) 3
      (by simp) fun i hi => by
      simp only [stepDirN]; rw [rightWireSpec, ite_eq_right (by omega)]
      simp only [Bool.not_false, ↓reduceIte, and_true]
      (repeat rw [ite_eq_right (by omega)]); rw [ite_eq_left (by omega)]
    have p3' : WirePath (rightWireSpec xR1 ym h false) (xR1 + 8, ym + h + 7) (xR1 + 8, ym + 4) (h + 3) t3 := by
      simpa [stepDirN, show ym + h + 7 - (h + 3) = ym + 4 by omega] using p3
    have hq := wirePath_trans (wirePath_trans p1 (wirePath_step1 h2))
      (wirePath_trans p3' (wirePath_trans (wirePath_step1 h4) p5)); simp only [stepDirN] at hq
    rw [show xR1 + 9 + 3 = xR1 + 12 by omega, show (8 + 1) + (h + 3 + (1 + 3)) = h + 16 by omega] at hq
    refine ⟨_, hq, ?_⟩
    · intro p hp; simp only [List.mem_append, List.mem_singleton] at hp
      simp only [subGeoMem, inWalkBox, Bool.not_false, ↓reduceIte] at m1 m3 m5 ⊢
      rcases hp with ((h | rfl) | h | rfl | h)
      · have := m1 p h; exact Or.inl ⟨by omega, by omega, by omega⟩
      · exact Or.inl ⟨rfl, by omega, by omega⟩
      · have := m3 p h; exact Or.inr (Or.inl ⟨by omega, by omega, by omega⟩)
      · exact Or.inr (Or.inl ⟨rfl, by omega, by omega⟩)
      · have := m5 p h; exact Or.inr (Or.inr ⟨by omega, by omega, by omega⟩)
  have hWF : ∃ tr, WirePath (rightWireSpec xR1 ym h false) (xR1, ym + 4) (xR1 - 1, ym + h + 4)
      (h + 9) tr ∧ ∀ p ∈ tr, subGeoMem xL w ym h false c0L c0M c1L c1M p .rW := by
    obtain ⟨t1, p1, m1⟩ := walkDir_path (W := rightWireSpec xR1 ym h false) .E xR1 (ym + 4) 4 (by simp) fun i hi => by
      simp only [stepDirN]; rw [rightWireSpec, ite_eq_right (by omega)]
      simp only [Bool.not_false, ↓reduceIte, and_true]; rw [ite_eq_left (by omega)]
    have h2 : rightWireSpec xR1 ym h false (xR1 + 4) (ym + 4) = some (.E, .N) := by
      rw [rightWireSpec, ite_eq_right (by omega)]; simp only [Bool.not_false, ↓reduceIte, and_true]
      (repeat rw [ite_eq_right (by omega)]); rw [ite_eq_left (by omega)]
    obtain ⟨t3, p3, m3⟩ := walkDir_path (W := rightWireSpec xR1 ym h false) .N (xR1 + 4) (ym + 5) (h - 1)
      (by simp) fun i hi => by
      simp only [stepDirN]; rw [rightWireSpec, ite_eq_right (by omega)]; simp only [Bool.not_false, ↓reduceIte]
      (repeat rw [ite_eq_right (by omega)]); rw [ite_eq_left]; exact ⟨by omega, by omega, by omega⟩
    have h4 : rightWireSpec xR1 ym h false (xR1 + 4) (ym + h + 4) = some (.N, .W) := by
      rw [rightWireSpec, ite_eq_right (by omega)]; simp only [Bool.not_false, ↓reduceIte, and_true]
      (repeat rw [ite_eq_right (by omega)]); rw [ite_eq_left (by omega)]
    obtain ⟨t5, p5, m5⟩ := walkDir_path (W := rightWireSpec xR1 ym h false) .W (xR1 + 3) (ym + h + 4) 4
      ⟨fun _ => by omega, fun h_ => by cases h_⟩ fun i hi => by
        simp only [stepDirN]; rw [rightWireSpec, ite_eq_right (by omega)]
        simp only [Bool.not_false, ↓reduceIte, and_true]
        (repeat rw [ite_eq_right (by omega)]); rw [ite_eq_left (by omega)]
    have p3' : WirePath (rightWireSpec xR1 ym h false) (xR1 + 4, ym + 5) (xR1 + 4, ym + h + 4) (h - 1) t3 := by
      simpa [stepDirN, show ym + 5 + (h - 1) = ym + h + 4 by omega] using p3
    have hq := wirePath_trans (wirePath_trans p1 (wirePath_step1 h2))
      (wirePath_trans p3' (wirePath_trans (wirePath_step1 h4) p5)); simp only [stepDirN] at hq
    rw [show xR1 + 3 - 4 = xR1 - 1 by omega, show (4 + 1) + (h - 1 + (1 + 4)) = h + 9 by omega] at hq
    refine ⟨_, hq, ?_⟩
    · intro p hp; simp only [List.mem_append, List.mem_singleton] at hp
      simp only [subGeoMem, inWalkBox, Bool.not_false, ↓reduceIte] at m1 m3 m5 ⊢
      rcases hp with ((h | rfl) | h | rfl | h)
      · have := m1 p h; exact Or.inl ⟨by omega, by omega, by omega⟩
      · exact Or.inl ⟨rfl, by omega, by omega⟩
      · have := m3 p h; exact Or.inr (Or.inl ⟨by omega, by omega, by omega⟩)
      · exact Or.inr (Or.inl ⟨rfl, by omega, by omega⟩)
      · have := m5 p h; exact Or.inr (Or.inr ⟨by omega, by omega, by omega⟩)
  have hInm : ∃ tr, WirePath (rightWireSpec xR1 ym h q) (xR1 + 11, ym) (xR1 - 1, ym) 12 tr ∧
      ∀ p ∈ tr, M p .rInm := by
    obtain ⟨tr, hp, hm⟩ := walkDir_path (W := rightWireSpec xR1 ym h q) .W (xR1 + 11) ym 12
      ⟨fun _ => by omega, fun h_ => by cases h_⟩ fun i hi => by
        simp only [stepDirN]; rw [rightWireSpec, ite_eq_right (by omega)]
        cases q
        · simp only [Bool.not_false, ↓reduceIte]; repeat (rw [ite_eq_right (by omega)])
        · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]; repeat (rw [ite_eq_right (by omega)])
    exact ⟨tr, by simpa [stepDirN, show xR1 + 11 - 12 = xR1 - 1 by omega] using hp,
      fun p h => by have := hm p h; simp only [inWalkBox] at this; simp only [M, subGeoMem]; omega⟩
  have hPass : ∃ tr, WirePath (rightWireSpec xR1 ym h q) (xR1, if !q then ym - 4 else ym + 4)
      (xR1 + 12, if !q then ym - 4 else ym + 4) 12 tr ∧ ∀ p ∈ tr, M p .rPass := by
    cases q
    · obtain ⟨tr, hp, hm⟩ := walkDir_path (W := rightWireSpec xR1 ym h false) .E xR1 (ym - 4) 12 (by simp)
        fun i hi => by
          simp only [stepDirN]; rw [rightWireSpec, ite_eq_right (by omega)]
          simp only [Bool.not_false, ↓reduceIte]; repeat (rw [ite_eq_right (by omega)])
      exact ⟨tr, hp, fun p h => by have := hm p h; simp only [inWalkBox] at this; simp [M, subGeoMem]; omega⟩
    · obtain ⟨tr, hp, hm⟩ := walkDir_path (W := rightWireSpec xR1 ym h true) .E xR1 (ym + 4) 12 (by simp)
        fun i hi => by
          simp only [stepDirN]; rw [rightWireSpec, ite_eq_right (by omega)]
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]; repeat (rw [ite_eq_right (by omega)])
      exact ⟨tr, hp, fun p h => by have := hm p h; simp only [inWalkBox] at this; simp [M, subGeoMem]; omega⟩
  cases q
  · exact ⟨hOutF, hWF, hInm, hPass⟩
  · refine ⟨?_, ?_, hInm, hPass⟩
    · simpa [show 2 * ym - (ym + h + 8) = ym - h - 8 by omega, show 2 * ym - (ym + 4) = ym - 4 by omega] using
        vflip_seg (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) hy hOutF fun p hp =>
          rightWireSpec_vflip xR1 ym h p.1 p.2 (by omega)
            (by have := (subGeoMem_box (by omega : h + 8 ≤ ym) hp).2.2.1; omega)
            (by have := (subGeoMem_box (by omega : h + 8 ≤ ym) hp).2.2.2; omega)
    · simpa [show 2 * ym - (ym + 4) = ym - 4 by omega, show 2 * ym - (ym + h + 4) = ym - h - 4 by omega] using
        vflip_seg (Or.inr (Or.inr (Or.inr (Or.inr rfl)))) hy hWF fun p hp =>
          rightWireSpec_vflip xR1 ym h p.1 p.2 (by omega)
            (by have := (subGeoMem_box (by omega : h + 8 ≤ ym) hp).2.2.1; omega)
            (by have := (subGeoMem_box (by omega : h + 8 ≤ ym) hp).2.2.2; omega)

/-! ### Recursive Lifting, `subWireSpec_paths_exact`, Internal Loop, & `Theorem 1.1` -/

private theorem sub_lift_left (q : Bool) (qs : List Bool) (f : Formula (q :: qs).length)
    (xL ym : Nat) {c0L c0M c1L c1M : (Nat × Nat) → Prop} :
    ∃ tr, WirePath (subWireSpec xL ym (q :: qs) f) (xL, ym) (xL + 4, ym) 4 tr ∧
      ∀ p ∈ tr, subGeoMem xL (boxW qs.length) ym (boxH qs.length) q c0L c0M c1L c1M p .leftIn := by
  obtain ⟨tr, hp, hm⟩ := walkDir_path (W := subWireSpec xL ym (q :: qs) f) .E xL ym 4 (by simp) fun i hi => by
    simp only [stepDirN]; rw [subWireSpec_step_left q qs f (by omega) (by omega), ite_eq_left rfl]
  exact ⟨tr, hp, fun p h => by have := hm p h; simp only [inWalkBox] at this; exact this⟩

private theorem sub_lift_child0 {q : Bool} {qs : List Bool} {f : Formula (q :: qs).length} {xL ym : Nat}
    {s t : Nat × Nat} {k : Nat} {tr : List (Nat × Nat)}
    (hp : WirePath (subWireSpec (xL + 4) ym qs (f.restrict false)) s t k tr)
    (hbox : ∀ p ∈ tr, xL + 4 ≤ p.1 ∧ p.1 < xL + 4 + boxW qs.length ∧
      ym - boxH qs.length ≤ p.2 ∧ p.2 ≤ ym + boxH qs.length) :
    WirePath (subWireSpec xL ym (q :: qs) f) s t k tr :=
  wirePath_map hp fun p hm => (subWireSpec_step_child0 q qs f (hbox p hm).1 (hbox p hm).2.1).symm

private theorem sub_lift_gap {q : Bool} {qs : List Bool} {f : Formula (q :: qs).length} {xL ym : Nat}
    {s t : Nat × Nat} {k : Nat} {tr : List (Nat × Nat)}
    (hp : WirePath (gapWireSpec (xL + 4 + boxW qs.length) ym (boxH qs.length) q) s t k tr)
    (hbox : ∀ p ∈ tr, xL + 4 + boxW qs.length ≤ p.1 ∧ p.1 < xL + 4 + boxW qs.length + 16) :
    WirePath (subWireSpec xL ym (q :: qs) f) s t k tr :=
  wirePath_map hp fun p hm => (subWireSpec_step_gap q qs f (hbox p hm).1 (hbox p hm).2).symm

private theorem sub_lift_child1 {q : Bool} {qs : List Bool} {f : Formula (q :: qs).length}
    {xL ym : Nat} (hy : boxH qs.length + 8 ≤ ym) {s t : Nat × Nat} {k : Nat}
    {tr : List (Nat × Nat)}
    (hp : WirePath (subWireSpec (xL + 4 + boxW qs.length + 16) ym qs (f.restrict true)) s t k tr)
    (hbox : ∀ p ∈ tr, xL + 4 + boxW qs.length + 16 ≤ p.1 ∧
      p.1 < xL + 4 + boxW qs.length + 16 + boxW qs.length ∧
      ym - boxH qs.length ≤ p.2 ∧ p.2 ≤ ym + boxH qs.length) :
    WirePath (subWireSpec xL ym (q :: qs) f) s t k tr :=
  wirePath_map hp fun p hm => by
    have hb := hbox p hm; rw [subWireSpec_step_child1 q qs f hb.1 hb.2.1]
    have hnone : archWireSpec (xL + 4 + boxW qs.length + 16)
        (xL + 4 + boxW qs.length + 16 + boxW qs.length) ym (boxH qs.length) q p.1 p.2 = none := by
      cases ha : archWireSpec _ _ ym (boxH qs.length) q p.1 p.2 with
      | none => rfl
      | some _ =>
          have has := archWireSpec_support hy ha
          unfold boxH at hy has hb
          omega
    simp only [hnone, hb.2.2.1, hb.2.2.2, and_self, ↓reduceIte]

private theorem sub_lift_right {q : Bool} {qs : List Bool} {f : Formula (q :: qs).length} {xL ym : Nat}
    {s t : Nat × Nat} {k : Nat} {tr : List (Nat × Nat)}
    (hp : WirePath (rightWireSpec (xL + 4 + boxW qs.length + 16 + boxW qs.length) ym
      (boxH qs.length) q) s t k tr)
    (hbox : ∀ p ∈ tr, xL + 4 + boxW qs.length + 16 + boxW qs.length ≤ p.1 ∧
      p.1 < xL + 4 + boxW qs.length + 16 + boxW qs.length + 12) :
    WirePath (subWireSpec xL ym (q :: qs) f) s t k tr :=
  wirePath_map hp fun p hm => (subWireSpec_step_right q qs f (hbox p hm).1 (hbox p hm).2).symm

private theorem arch_connector_paths (q : Bool) (qs : List Bool) (f : Formula (q :: qs).length)
    (xL ym : Nat) (hy12 : boxH qs.length + 12 ≤ ym) (h12 : 12 ≤ boxW qs.length)
    {c0L c0M c1L c1M : (Nat × Nat) → Prop} :
    let w := boxW qs.length; let hSub := boxH qs.length; let xL1 := xL + 4 + w + 16
    let M := subGeoMem xL w ym hSub q c0L c0M c1L c1M
    (∃ tr, WirePath (subWireSpec xL ym (q :: qs) f)
        (xL1, if !q then ym + hSub + 8 else ym - hSub - 8)
        (xL1 + w, if !q then ym + hSub + 8 else ym - hSub - 8) w tr ∧ ∀ p ∈ tr, M p .archE) ∧
    (∃ tr, WirePath (subWireSpec xL ym (q :: qs) f)
        (xL1 + w - 1, if !q then ym + hSub + 4 else ym - hSub - 4)
        (xL1 - 1, if !q then ym + hSub + 4 else ym - hSub - 4) w tr ∧ ∀ p ∈ tr, M p .archW) := by
  intro w hSub xL1 M
  have hh4 : 4 ≤ hSub := by unfold hSub boxH; omega
  obtain ⟨trE, pE, mE⟩ := walkDir_path (W := subWireSpec xL ym (q :: qs) f) .E xL1
    (if !q then ym + hSub + 8 else ym - hSub - 8) w (by simp) fun i hi => by
      simp only [stepDirN]
      rw [subWireSpec_step_child1 q qs f (by omega) (by omega), archWireSpec, ite_eq_right (by omega)]
      cases q
      · simp only [Bool.not_false, ↓reduceIte, hSub]
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hSub]
  obtain ⟨trW, pW, mW⟩ := walkDir_path (W := subWireSpec xL ym (q :: qs) f) .W (xL1 + w - 1)
    (if !q then ym + hSub + 4 else ym - hSub - 4) w ⟨fun _ => by omega, fun h_ => by cases h_⟩
    fun i hi => by
      simp only [stepDirN]
      rw [subWireSpec_step_child1 q qs f (by omega) (by omega), archWireSpec, ite_eq_right (by omega)]
      cases q
      · simp only [Bool.not_false, ↓reduceIte, hSub]; rw [ite_eq_right (by omega)]
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hSub]; rw [ite_eq_right (by omega)]
  refine ⟨⟨trE, pE, fun p h => by have := mE p h; simp only [inWalkBox] at this; exact this⟩,
    ⟨trW, by simpa [stepDirN, show xL1 + w - 1 - w = xL1 - 1 by omega] using pW,
      fun p h => by have := mW p h; simp only [inWalkBox] at this; exact ⟨this.1, by omega, by omega⟩⟩⟩

private def inSegs (xL w ym h : Nat) (q : Bool) (c0L c0M c1L c1M : (Nat × Nat) → Prop)
    (segs : List SubSeg) (p : Nat × Nat) : Prop :=
  ∃ s ∈ segs, subGeoMem xL w ym h q c0L c0M c1L c1M p s

private theorem inSegs_single {xL w ym h : Nat} {q : Bool} {c0L c0M c1L c1M : (Nat × Nat) → Prop}
    {s : SubSeg} {p : Nat × Nat} (hm : subGeoMem xL w ym h q c0L c0M c1L c1M p s) :
    inSegs xL w ym h q c0L c0M c1L c1M [s] p := ⟨s, List.mem_singleton.mpr rfl, hm⟩

private theorem inSegs_append {xL w ym h : Nat} {q : Bool} {c0L c0M c1L c1M : (Nat × Nat) → Prop}
    {s1 s2 : List SubSeg} {tr1 tr2 : List (Nat × Nat)}
    (h1 : ∀ p ∈ tr1, inSegs xL w ym h q c0L c0M c1L c1M s1 p)
    (h2 : ∀ p ∈ tr2, inSegs xL w ym h q c0L c0M c1L c1M s2 p) :
    ∀ p ∈ tr1 ++ tr2, inSegs xL w ym h q c0L c0M c1L c1M (s1 ++ s2) p := fun p hp =>
  match List.mem_append.mp hp with
  | .inl hm => let ⟨s, hs, hsm⟩ := h1 p hm; ⟨s, List.mem_append_left s2 hs, hsm⟩
  | .inr hm => let ⟨s, hs, hsm⟩ := h2 p hm; ⟨s, List.mem_append_right s1 hs, hsm⟩

private theorem inSegs_disjoint {xL w ym h : Nat} {q : Bool} {c0L c0M c1L c1M : (Nat × Nat) → Prop}
    (hh : 4 ≤ h) (hy : h + 12 ≤ ym) (hc0 : ∀ p, c0L p → ¬ c0M p) (hc1 : ∀ p, c1L p → ¬ c1M p)
    {s1 s2 : List SubSeg} (hd : s1.all (fun s => !s2.contains s) = true) :
    ∀ p, inSegs xL w ym h q c0L c0M c1L c1M s1 p → ¬ inSegs xL w ym h q c0L c0M c1L c1M s2 p := by
  simp only [List.all_eq_true, Bool.not_eq_true', List.contains_eq_mem] at hd
  intro p ⟨a, ha, hpa⟩ ⟨b, hb, hpb⟩
  have hne : a ≠ b := fun h => by subst h; exact absurd hb (by simpa using hd a ha)
  exact subGeoMem_disjoint hh hy hc0 hc1 hne hpa hpb

private theorem inSegs_box {xL w ym h : Nat} {q : Bool} {c0L c0M c1L c1M : (Nat × Nat) → Prop}
    {segs : List SubSeg} (hy : h + 8 ≤ ym) {tr : List (Nat × Nat)}
    (hm : ∀ p ∈ tr, inSegs xL w ym h q c0L c0M c1L c1M segs p) :
    ∀ p ∈ tr, xL ≤ p.1 ∧ p.1 < xL + 4 + w + 16 + w + 12 ∧ ym - (h + 8) ≤ p.2 ∧ p.2 ≤ ym + (h + 8) :=
  fun p hp => let ⟨_, _, hps⟩ := hm p hp; subGeoMem_box hy hps

private theorem step_bind {W : WireSpec} {s u t : Nat × Nat} {k1 k2 : Nat} {tr1 tr2 : List (Nat × Nat)}
    {xL w ym h : Nat} {q : Bool} {c0L c0M c1L c1M : (Nat × Nat) → Prop} {s1 s2 : List SubSeg}
    (h1 : WirePath W s u k1 tr1 ∧ ∀ p ∈ tr1, inSegs xL w ym h q c0L c0M c1L c1M s1 p)
    (h2 : WirePath W u t k2 tr2 ∧ ∀ p ∈ tr2, inSegs xL w ym h q c0L c0M c1L c1M s2 p) :
    WirePath W s t (k1 + k2) (tr1 ++ tr2) ∧
      ∀ p ∈ tr1 ++ tr2, inSegs xL w ym h q c0L c0M c1L c1M (s1 ++ s2) p :=
  ⟨wirePath_trans h1.1 h2.1, inSegs_append h1.2 h2.2⟩

private theorem seg_child0L {xL w ym h : Nat} {q : Bool} {tL0 tM0 tL1 tM1 : List (Nat × Nat)}
    (hb : ∀ p ∈ tL0, xL + 4 ≤ p.1 ∧ p.1 < xL + 4 + w ∧ ym - h ≤ p.2 ∧ p.2 ≤ ym + h) :
    ∀ p ∈ tL0, inSegs xL w ym h q (· ∈ tL0) (· ∈ tM0) (· ∈ tL1) (· ∈ tM1) [.c0L] p :=
  fun _ hp => inSegs_single ⟨hp, (hb _ hp).1, (hb _ hp).2.1, (hb _ hp).2.2.1, (hb _ hp).2.2.2⟩

private theorem seg_child0M {xL w ym h : Nat} {q : Bool} {tL0 tM0 tL1 tM1 : List (Nat × Nat)}
    (hb : ∀ p ∈ tM0, xL + 4 ≤ p.1 ∧ p.1 < xL + 4 + w ∧ ym - h ≤ p.2 ∧ p.2 ≤ ym + h) :
    ∀ p ∈ tM0, inSegs xL w ym h q (· ∈ tL0) (· ∈ tM0) (· ∈ tL1) (· ∈ tM1) [.c0M] p :=
  fun _ hp => inSegs_single ⟨hp, (hb _ hp).1, (hb _ hp).2.1, (hb _ hp).2.2.1, (hb _ hp).2.2.2⟩

private theorem seg_child1L {xL w ym h : Nat} {q : Bool} {tL0 tM0 tL1 tM1 : List (Nat × Nat)}
    (hb : ∀ p ∈ tL1, xL + 4 + w + 16 ≤ p.1 ∧ p.1 < xL + 4 + w + 16 + w ∧ ym - h ≤ p.2 ∧ p.2 ≤ ym + h) :
    ∀ p ∈ tL1, inSegs xL w ym h q (· ∈ tL0) (· ∈ tM0) (· ∈ tL1) (· ∈ tM1) [.c1L] p :=
  fun _ hp => inSegs_single ⟨hp, (hb _ hp).1, (hb _ hp).2.1, (hb _ hp).2.2.1, (hb _ hp).2.2.2⟩

private theorem seg_child1M {xL w ym h : Nat} {q : Bool} {tL0 tM0 tL1 tM1 : List (Nat × Nat)}
    (hb : ∀ p ∈ tM1, xL + 4 + w + 16 ≤ p.1 ∧ p.1 < xL + 4 + w + 16 + w ∧ ym - h ≤ p.2 ∧ p.2 ≤ ym + h) :
    ∀ p ∈ tM1, inSegs xL w ym h q (· ∈ tL0) (· ∈ tM0) (· ∈ tL1) (· ∈ tM1) [.c1M] p :=
  fun _ hp => inSegs_single ⟨hp, (hb _ hp).1, (hb _ hp).2.1, (hb _ hp).2.2.1, (hb _ hp).2.2.2⟩

private theorem sub_cons_bundle (q : Bool) (qs : List Bool) (f : Formula (q :: qs).length)
    (xL ym : Nat) (hy12 : boxH qs.length + 12 ≤ ym) (c0L c0M c1L c1M : (Nat × Nat) → Prop) :
    let w := boxW qs.length; let h := boxH qs.length
    let xR0 := xL + 4 + w; let xL1 := xR0 + 16; let xR1 := xL1 + w
    let W := subWireSpec xL ym (q :: qs) f
    let P := inSegs xL w ym h q c0L c0M c1L c1M
    (∃ tLeft, WirePath W (xL, ym) (xL + 4, ym) 4 tLeft ∧ ∀ p ∈ tLeft, P [.leftIn] p) ∧
    (∃ tGA, WirePath W (xR0, if !q then ym + 4 else ym - 4)
        (xL1, if !q then ym + h + 8 else ym - h - 8) (h + 20) tGA ∧ ∀ p ∈ tGA, P [.gapArch] p) ∧
    (∃ tGB, WirePath W (xR0 + 15, if !q then ym + h + 4 else ym - h - 4)
        (xR0 - 1, ym) (h + 20) tGB ∧ ∀ p ∈ tGB, P [.gapBack] p) ∧
    (∃ tGC, WirePath W (xR0, if !q then ym - 4 else ym + 4) (xL1, ym) 20 tGC ∧
        ∀ p ∈ tGC, P [.gapCross] p) ∧
    (∃ tAE, WirePath W (xL1, if !q then ym + h + 8 else ym - h - 8)
        (xR1, if !q then ym + h + 8 else ym - h - 8) w tAE ∧ ∀ p ∈ tAE, P [.archE] p) ∧
    (∃ tAW, WirePath W (xR1 - 1, if !q then ym + h + 4 else ym - h - 4)
        (xR0 + 15, if !q then ym + h + 4 else ym - h - 4) w tAW ∧ ∀ p ∈ tAW, P [.archW] p) ∧
    (∃ tRO, WirePath W (xR1, if !q then ym + h + 8 else ym - h - 8)
        (xR1 + 12, if !q then ym + 4 else ym - 4) (h + 16) tRO ∧ ∀ p ∈ tRO, P [.rOut] p) ∧
    (∃ tRW, WirePath W (xR1, if !q then ym + 4 else ym - 4)
        (xR1 - 1, if !q then ym + h + 4 else ym - h - 4) (h + 9) tRW ∧ ∀ p ∈ tRW, P [.rW] p) ∧
    (∃ tRI, WirePath W (xR1 + 11, ym) (xR1 - 1, ym) 12 tRI ∧ ∀ p ∈ tRI, P [.rInm] p) ∧
    (∃ tRP, WirePath W (xR1, if !q then ym - 4 else ym + 4)
        (xR1 + 12, if !q then ym - 4 else ym + 4) 12 tRP ∧ ∀ p ∈ tRP, P [.rPass] p) := by
  intro w h xR0 xL1 xR1 W P
  have hh4 : 4 ≤ h := by unfold h boxH; omega
  have hw12 : 12 ≤ w := twelve_le_boxW qs.length
  obtain ⟨tLeft, pLeft, mLeft⟩ := sub_lift_left q qs f xL ym (c0L := c0L) (c0M := c0M)
    (c1L := c1L) (c1M := c1M)
  obtain ⟨⟨tGA, pGA, mGA⟩, ⟨tGB, pGB, mGB⟩, ⟨tGC, pGC, mGC⟩⟩ :=
    gap_connector_paths (xL := xL) (w := w) hy12 hh4 (by omega) (c0L := c0L) (c0M := c0M)
      (c1L := c1L) (c1M := c1M) q
  obtain ⟨⟨tRO, pRO, mRO⟩, ⟨tRW, pRW, mRW⟩, ⟨tRI, pRI, mRI⟩, ⟨tRP, pRP, mRP⟩⟩ :=
    right_connector_paths (xL := xL) (w := w) hy12 hh4 (by omega) (c0L := c0L) (c0M := c0M)
      (c1L := c1L) (c1M := c1M) q
  obtain ⟨⟨tAE, pAE, mAE⟩, ⟨tAW, pAW, mAW⟩⟩ :=
    arch_connector_paths q qs f xL ym hy12 hw12 (c0L := c0L) (c0M := c0M) (c1L := c1L) (c1M := c1M)
  refine ⟨⟨tLeft, pLeft, fun p h => inSegs_single (mLeft p h)⟩,
    ⟨tGA, sub_lift_gap pGA fun p hm => subGeoMem_xZone (mGA p hm), fun p h => inSegs_single (mGA p h)⟩,
    ⟨tGB, sub_lift_gap pGB fun p hm => subGeoMem_xZone (mGB p hm), fun p h => inSegs_single (mGB p h)⟩,
    ⟨tGC, sub_lift_gap pGC fun p hm => subGeoMem_xZone (mGC p hm), fun p h => inSegs_single (mGC p h)⟩,
    ⟨tAE, pAE, fun p h => inSegs_single (mAE p h)⟩,
    ⟨tAW, by rw [show xL1 - 1 = xR0 + 15 by omega] at pAW; exact pAW, fun p h => inSegs_single (mAW p h)⟩,
    ⟨tRO, sub_lift_right pRO fun p hm => subGeoMem_xZone (mRO p hm), fun p h => inSegs_single (mRO p h)⟩,
    ⟨tRW, sub_lift_right pRW fun p hm => subGeoMem_xZone (mRW p hm), fun p h => inSegs_single (mRW p h)⟩,
    ⟨tRI, sub_lift_right pRI fun p hm => subGeoMem_xZone (mRI p hm), fun p h => inSegs_single (mRI p h)⟩,
    ⟨tRP, sub_lift_right pRP fun p hm => subGeoMem_xZone (mRP p hm), fun p h => inSegs_single (mRP p h)⟩⟩

/-- Exact inductive characterization of `subWireSpec xL ym qs f`: both open paths (`IN_L →
YES/NO` and `IN_M → NO/YES`) halt cleanly in `≤ maxSubSteps qs.length` steps, stay inside
the box `[xL, xL + boxW qs.length) × [ym - boxH qs.length, ym + boxH qs.length]`, and
have strictly disjoint trace lists (`∀ p ∈ trL, p ∉ trM`). -/
theorem subWireSpec_paths_exact :
    ∀ (qs : List Bool) (f : Formula qs.length) (xL ym : Nat),
      boxH qs.length + 4 ≤ ym →
      ∃ trL trM kL kM,
        kL ≤ maxSubSteps qs.length ∧ kM ≤ maxSubSteps qs.length ∧
        WirePath (subWireSpec xL ym qs f) (xL, ym)
          (xL + boxW qs.length, boxOutY ym (evalQBF qs f)) kL trL ∧
        WirePath (subWireSpec xL ym qs f) (xL + boxW qs.length - 1, ym)
          (xL + boxW qs.length, boxOutY ym (!(evalQBF qs f))) kM trM ∧
        (∀ p ∈ trL, xL ≤ p.1 ∧ p.1 < xL + boxW qs.length ∧
          ym - boxH qs.length ≤ p.2 ∧ p.2 ≤ ym + boxH qs.length) ∧
        (∀ p ∈ trM, xL ≤ p.1 ∧ p.1 < xL + boxW qs.length ∧
          ym - boxH qs.length ≤ p.2 ∧ p.2 ≤ ym + boxH qs.length) ∧
        (∀ p ∈ trL, p ∉ trM) := by
  intro qs
  induction qs with
  | nil =>
      intro f xL ym hy
      have hy4 : 4 ≤ ym := by unfold boxH at hy; omega
      obtain ⟨trL, trM, pL, pM, mL, mM, dj⟩ := leaf_paths xL ym hy4 (f.eval Fin.elim0)
      exact ⟨trL, trM, 16, 11, by unfold maxSubSteps; decide, by unfold maxSubSteps; decide,
        pL, pM, mL, mM, dj⟩
  | cons q qs ih =>
      intro f xL ym hy
      set w := boxW qs.length; set h := boxH qs.length
      set xR0 := xL + 4 + w; set xL1 := xR0 + 16; set xR1 := xL1 + w
      have hySub : h + 4 ≤ ym := by simp only [List.length_cons, boxH] at hy; unfold h boxH; omega
      have hy12 : h + 12 ≤ ym := by simp only [List.length_cons, boxH] at hy; unfold h boxH; omega
      have hh4 : 4 ≤ h := by unfold h boxH; omega
      obtain ⟨tL0, tM0, kL0, kM0, lkL0, lkM0, pL0, pM0, bL0, bM0, dj0⟩ := ih (f.restrict false) (xL + 4) ym hySub
      obtain ⟨tL1, tM1, kL1, kM1, lkL1, lkM1, pL1, pM1, bL1, bM1, dj1⟩ := ih (f.restrict true) xL1 ym hySub
      let W := subWireSpec xL ym (q :: qs) f
      let c0L := fun p => p ∈ tL0; let c0M := fun p => p ∈ tM0
      let c1L := fun p => p ∈ tL1; let c1M := fun p => p ∈ tM1
      let P := inSegs xL w ym h q c0L c0M c1L c1M
      have hc0 : ∀ p, c0L p → ¬ c0M p := dj0; have hc1 : ∀ p, c1L p → ¬ c1M p := dj1
      obtain ⟨⟨_, sLeft⟩, ⟨_, sGA⟩, ⟨_, sGB⟩, ⟨_, sGC⟩, ⟨_, sAE⟩, ⟨_, sAW⟩,
        ⟨_, sRO⟩, ⟨_, sRW⟩, ⟨_, sRI⟩, ⟨_, sRP⟩⟩ := sub_cons_bundle q qs f xL ym hy12 c0L c0M c1L c1M
      have sC0L : WirePath W (xL + 4, ym) (xR0, boxOutY ym (evalQBF qs (f.restrict false))) kL0 tL0 ∧
          ∀ p ∈ tL0, P [.c0L] p := ⟨sub_lift_child0 pL0 bL0, seg_child0L bL0⟩
      have sC0M : WirePath W (xR0 - 1, ym) (xR0, boxOutY ym (!(evalQBF qs (f.restrict false)))) kM0 tM0 ∧
          ∀ p ∈ tM0, P [.c0M] p := ⟨sub_lift_child0 pM0 bM0, seg_child0M bM0⟩
      have hy8 : boxH qs.length + 8 ≤ ym := by unfold h at hy12; omega
      have sC1L : WirePath W (xL1, ym) (xR1, boxOutY ym (evalQBF qs (f.restrict true))) kL1 tL1 ∧
          ∀ p ∈ tL1, P [.c1L] p := ⟨sub_lift_child1 hy8 pL1 bL1, seg_child1L bL1⟩
      have sC1M : WirePath W (xR1 - 1, ym) (xR1, boxOutY ym (!(evalQBF qs (f.restrict true)))) kM1 tM1 ∧
          ∀ p ∈ tM1, P [.c1M] p := ⟨sub_lift_child1 hy8 pM1 bM1, seg_child1M bM1⟩
      have hsub : 4 * h + 2 * w + 89 ≤ maxSubSteps qs.length := by
        have hlin := arch_linear_le_maxSubSteps qs.length
        unfold h w boxH boxW; have : 1 ≤ 2 ^ qs.length := Nat.one_le_two_pow; omega
      have hmax : 3 * maxSubSteps qs.length + (4 * h + 2 * w + 89) ≤ maxSubSteps (q :: qs).length := by
        simp only [List.length_cons]; unfold maxSubSteps at hsub ⊢; rw [Nat.pow_succ 4]; omega
      have hwCons : boxW (q :: qs).length = 4 + w + 16 + w + 12 := by
        simp only [List.length_cons, boxW, w]; rw [Nat.pow_succ]; have : 1 ≤ 2 ^ qs.length := Nat.one_le_two_pow; omega
      have hhCons : boxH (q :: qs).length = h + 8 := by simp only [List.length_cons, boxH, h]; omega
      let yPlus := if !q then ym + 4 else ym - 4; let yMinus := if !q then ym - 4 else ym + 4
      have hxCons : xL + boxW (q :: qs).length = xR1 + 12 := by omega
      have hxConsM : xL + boxW (q :: qs).length - 1 = xR1 + 11 := by omega
      have hyPlus : boxOutY ym q = yPlus := by cases q <;> rfl
      have hyMinus : boxOutY ym (!q) = yMinus := by cases q <;> rfl
      have hbeqT : ∀ a b : Bool, (a == b) = true → a = b := by decide
      have hbeqF : ∀ a b : Bool, (a == b) = false → a = !b := by decide
      cases hu0 : (evalQBF qs (f.restrict false) == q) <;>
        cases hu1 : (evalQBF qs (f.restrict true) == q)
      · have hb0 : evalQBF qs (f.restrict false) = !q := hbeqF _ _ hu0
        have hb1 : evalQBF qs (f.restrict true) = !q := hbeqF _ _ hu1
        have hev : evalQBF (q :: qs) f = !q := by cases q <;> simp [evalQBF, hb0, hb1]
        rw [hb0, hyMinus] at sC0L; rw [hb0, Bool.not_not, hyPlus] at sC0M
        rw [hb1, hyMinus] at sC1L; rw [hb1, Bool.not_not, hyPlus] at sC1M
        have cL := step_bind sLeft (step_bind sC0L (step_bind sGC (step_bind sC1L sRP)))
        have cM := step_bind sRI (step_bind sC1M (step_bind sRW (step_bind sAW
          (step_bind sGB (step_bind sC0M (step_bind sGA (step_bind sAE sRO)))))))
        refine ⟨_, _, 4 + (kL0 + (20 + (kL1 + 12))),
          12 + (kM1 + (h + 9 + (w + (h + 20 + (kM0 + (h + 20 + (w + (h + 16)))))))), by omega, by omega,
          by rw [hxCons, hev, hyMinus]; exact cL.1,
          by rw [hxConsM, hxCons, hev, Bool.not_not, hyPlus]; exact cM.1,
          fun p hp => by have hb := inSegs_box hy8 cL.2 p hp; exact ⟨hb.1, by omega, by omega, by omega⟩,
          fun p hp => by have hb := inSegs_box hy8 cM.2 p hp; exact ⟨hb.1, by omega, by omega, by omega⟩,
          fun p h1 h2 => inSegs_disjoint hh4 hy12 hc0 hc1 (by decide) p (cL.2 p h1) (cM.2 p h2)⟩
      · have hb0 : evalQBF qs (f.restrict false) = !q := hbeqF _ _ hu0
        have hb1 : evalQBF qs (f.restrict true) = q := hbeqT _ _ hu1
        have hev : evalQBF (q :: qs) f = q := by cases q <;> simp [evalQBF, hb0, hb1]
        rw [hb0, hyMinus] at sC0L; rw [hb0, Bool.not_not, hyPlus] at sC0M
        rw [hb1, hyPlus] at sC1L; rw [hb1, hyMinus] at sC1M
        have cL := step_bind sLeft (step_bind sC0L (step_bind sGC (step_bind sC1L
          (step_bind sRW (step_bind sAW (step_bind sGB (step_bind sC0M
            (step_bind sGA (step_bind sAE sRO)))))))))
        have cM := step_bind sRI (step_bind sC1M sRP)
        refine ⟨_, _,
          4 + (kL0 + (20 + (kL1 + (h + 9 + (w + (h + 20 + (kM0 + (h + 20 + (w + (h + 16)))))))))),
          12 + (kM1 + 12), by omega, by omega,
          by rw [hxCons, hev, hyPlus]; exact cL.1,
          by rw [hxConsM, hxCons, hev, hyMinus]; exact cM.1,
          fun p hp => by have hb := inSegs_box hy8 cL.2 p hp; exact ⟨hb.1, by omega, by omega, by omega⟩,
          fun p hp => by have hb := inSegs_box hy8 cM.2 p hp; exact ⟨hb.1, by omega, by omega, by omega⟩,
          fun p h1 h2 => inSegs_disjoint hh4 hy12 hc0 hc1 (by decide) p (cL.2 p h1) (cM.2 p h2)⟩
      · have hb0 : evalQBF qs (f.restrict false) = q := hbeqT _ _ hu0
        have hb1 : evalQBF qs (f.restrict true) = !q := hbeqF _ _ hu1
        have hev : evalQBF (q :: qs) f = q := by cases q <;> simp [evalQBF, hb0, hb1]
        rw [hb0, hyPlus] at sC0L; rw [hb0, hyMinus] at sC0M
        rw [hb1, hyMinus] at sC1L; rw [hb1, Bool.not_not, hyPlus] at sC1M
        have cL := step_bind sLeft (step_bind sC0L (step_bind sGA (step_bind sAE sRO)))
        have cM := step_bind sRI (step_bind sC1M (step_bind sRW (step_bind sAW
          (step_bind sGB (step_bind sC0M (step_bind sGC (step_bind sC1L sRP)))))))
        refine ⟨_, _, 4 + (kL0 + (h + 20 + (w + (h + 16)))),
          12 + (kM1 + (h + 9 + (w + (h + 20 + (kM0 + (20 + (kL1 + 12))))))), by omega, by omega,
          by rw [hxCons, hev, hyPlus]; exact cL.1,
          by rw [hxConsM, hxCons, hev, hyMinus]; exact cM.1,
          fun p hp => by have hb := inSegs_box hy8 cL.2 p hp; exact ⟨hb.1, by omega, by omega, by omega⟩,
          fun p hp => by have hb := inSegs_box hy8 cM.2 p hp; exact ⟨hb.1, by omega, by omega, by omega⟩,
          fun p h1 h2 => inSegs_disjoint hh4 hy12 hc0 hc1 (by decide) p (cL.2 p h1) (cM.2 p h2)⟩
      · have hb0 : evalQBF qs (f.restrict false) = q := hbeqT _ _ hu0
        have hb1 : evalQBF qs (f.restrict true) = q := hbeqT _ _ hu1
        have hev : evalQBF (q :: qs) f = q := by cases q <;> simp [evalQBF, hb0, hb1]
        rw [hb0, hyPlus] at sC0L; rw [hb0, hyMinus] at sC0M; rw [hb1, hyPlus] at sC1L; rw [hb1, hyMinus] at sC1M
        have cL := step_bind sLeft (step_bind sC0L (step_bind sGA (step_bind sAE sRO)))
        have cM := step_bind sRI (step_bind sC1M sRP)
        refine ⟨_, _, 4 + (kL0 + (h + 20 + (w + (h + 16)))), 12 + (kM1 + 12), by omega, by omega,
          by rw [hxCons, hev, hyPlus]; exact cL.1,
          by rw [hxConsM, hxCons, hev, hyMinus]; exact cM.1,
          fun p hp => by have hb := inSegs_box hy8 cL.2 p hp; exact ⟨hb.1, by omega, by omega, by omega⟩,
          fun p hp => by have hb := inSegs_box hy8 cM.2 p hp; exact ⟨hb.1, by omega, by omega, by omega⟩,
          fun p h1 h2 => inSegs_disjoint hh4 hy12 hc0 hc1 (by decide) p (cL.2 p h1) (cM.2 p h2)⟩

/-- Explicit closed internal wire loop for `∀(F, F)` (`q = false`, `b0 = b1 = false`) and
`∃(T, T)` (`q = true`, `b0 = b1 = true`, `Fig. 5–6`): starts and closes at
`(xL + 4 + boxW qs.length + 16, ym)` with `0 < kLoop`, staying strictly disjoint from both open
paths `IN_L → out` and `IN_M → out`. -/
theorem subWireSpec_internal_loop (q : Bool) (qs : List Bool) (f : Formula (q :: qs).length)
    (xL ym : Nat) (hy : boxH (q :: qs).length + 4 ≤ ym)
    (hb0 : evalQBF qs (f.restrict false) = q) (hb1 : evalQBF qs (f.restrict true) = q) :
    let w := boxW qs.length; let xL1 := xL + 4 + w + 16
    ∃ trL trM trLoop kL kM kLoop,
      0 < kLoop ∧
      WirePath (subWireSpec xL ym (q :: qs) f) (xL, ym)
        (xL + boxW (q :: qs).length, boxOutY ym q) kL trL ∧
      WirePath (subWireSpec xL ym (q :: qs) f) (xL + boxW (q :: qs).length - 1, ym)
        (xL + boxW (q :: qs).length, boxOutY ym (!q)) kM trM ∧
      WirePath (subWireSpec xL ym (q :: qs) f) (xL1, ym) (xL1, ym) kLoop trLoop ∧
      (∀ p ∈ trLoop, p ∉ trL ∧ p ∉ trM) := by
  intro w xL1; set h := boxH qs.length
  set xR0 := xL + 4 + w; set xR1 := xL1 + w
  have hySub : h + 4 ≤ ym := by simp only [List.length_cons, boxH] at hy; unfold h boxH; omega
  have hy12 : h + 12 ≤ ym := by simp only [List.length_cons, boxH] at hy; unfold h boxH; omega
  have hh4 : 4 ≤ h := by unfold h boxH; omega
  obtain ⟨tL0, tM0, kL0, kM0, _, _, pL0, pM0, bL0, bM0, dj0⟩ :=
    subWireSpec_paths_exact qs (f.restrict false) (xL + 4) ym hySub
  obtain ⟨tL1, tM1, kL1, kM1, _, _, pL1, pM1, bL1, bM1, dj1⟩ :=
    subWireSpec_paths_exact qs (f.restrict true) xL1 ym hySub
  let W := subWireSpec xL ym (q :: qs) f
  let c0L := fun p => p ∈ tL0; let c0M := fun p => p ∈ tM0
  let c1L := fun p => p ∈ tL1; let c1M := fun p => p ∈ tM1
  let P := inSegs xL w ym h q c0L c0M c1L c1M
  have hc0 : ∀ p, c0L p → ¬ c0M p := fun p hp => dj0 p hp
  have hc1 : ∀ p, c1L p → ¬ c1M p := fun p hp => dj1 p hp
  obtain ⟨⟨_, sLeft⟩, ⟨_, sGA⟩, ⟨_, sGB⟩, ⟨_, sGC⟩, ⟨_, sAE⟩, ⟨_, sAW⟩,
    ⟨_, sRO⟩, ⟨_, sRW⟩, ⟨_, sRI⟩, ⟨_, sRP⟩⟩ :=
    sub_cons_bundle q qs f xL ym hy12 c0L c0M c1L c1M
  let yPlus := if !q then ym + 4 else ym - 4; let yMinus := if !q then ym - 4 else ym + 4
  have hyP : boxOutY ym q = yPlus := by cases q <;> rfl
  have hyM : boxOutY ym (!q) = yMinus := by cases q <;> rfl
  have hy8 : boxH qs.length + 8 ≤ ym := by unfold h at hy12; omega
  have sC0L : WirePath W (xL + 4, ym) (xR0, yPlus) kL0 tL0 ∧ ∀ p ∈ tL0, P [.c0L] p :=
    ⟨by simpa [hb0, hyP] using sub_lift_child0 (q := q) (qs := qs) (f := f) pL0 bL0, seg_child0L bL0⟩
  have sC0M : WirePath W (xR0 - 1, ym) (xR0, yMinus) kM0 tM0 ∧ ∀ p ∈ tM0, P [.c0M] p :=
    ⟨by simpa [hb0, hyM, xR0, w] using sub_lift_child0 (q := q) (qs := qs) (f := f) pM0 bM0, seg_child0M bM0⟩
  have sC1L : WirePath W (xL1, ym) (xR1, yPlus) kL1 tL1 ∧ ∀ p ∈ tL1, P [.c1L] p :=
    ⟨by simpa [hb1, hyP] using sub_lift_child1 (q := q) (qs := qs) (f := f) hy8 pL1 bL1, seg_child1L bL1⟩
  have sC1M : WirePath W (xR1 - 1, ym) (xR1, yMinus) kM1 tM1 ∧ ∀ p ∈ tM1, P [.c1M] p :=
    ⟨by simpa [hb1, hyM, xR1, xL1, w] using sub_lift_child1 (q := q) (qs := qs) (f := f) hy8 pM1 bM1, seg_child1M bM1⟩
  have cL := step_bind sLeft (step_bind sC0L (step_bind sGA (step_bind sAE sRO)))
  have cM := step_bind sRI (step_bind sC1M sRP)
  have cLoop := step_bind sC1L (step_bind sRW (step_bind sAW (step_bind sGB (step_bind sC0M sGC))))
  have hxCons : xL + boxW (q :: qs).length = xR1 + 12 := by
    simp only [List.length_cons, boxW, xR1, xL1, w]; rw [Nat.pow_succ]
    have : 1 ≤ 2 ^ qs.length := Nat.one_le_two_pow; omega
  have hxConsM : xL + boxW (q :: qs).length - 1 = xR1 + 11 := by omega
  refine ⟨_, _, _, 4 + (kL0 + (h + 20 + (w + (h + 16)))), 12 + (kM1 + 12), kL1 + (h + 9 + (w + (h + 20 + (kM0 + 20)))),
    by omega, by rw [hxCons, hyP]; exact cL.1, by rw [hxConsM, hxCons, hyM]; exact cM.1, cLoop.1, fun p hp => ⟨?_, ?_⟩⟩
  · intro hL; exact inSegs_disjoint hh4 hy12 hc0 hc1 (by decide) p (cLoop.2 p hp) (cL.2 p hL)
  · intro hM; exact inSegs_disjoint hh4 hy12 hc0 hc1 (by decide) p (cLoop.2 p hp) (cM.2 p hM)

/-- Complete root wire paths `(0, 0) → {yesSquare, noSquare}` and secondary path
`(4 + boxW qs.length + 2, yMid qs.length) → {noSquare, yesSquare}` on `qbfWireSpec qs f`,
mutually square-disjoint and bounded within `totalFuel qs.length`. -/
theorem qbfWireSpec_paths_exact (qs : List Bool) (f : Formula qs.length) :
    let n := qs.length; let ym := yMid n; let xR := 4 + boxW n
    ∃ trL trM kL kM,
      kL ≤ totalFuel n ∧ kM ≤ totalFuel n ∧
      WirePath (qbfWireSpec qs f) (0, 0) (if evalQBF qs f then yesSquare n else noSquare n) kL trL ∧
      WirePath (qbfWireSpec qs f) (xR + 2, ym)
        (if evalQBF qs f then noSquare n else yesSquare n) kM trM ∧
      (∀ p ∈ trL, p ∉ trM) := by
  intro n ym xR
  have hySub : boxH n + 4 ≤ ym := by unfold ym yMid boxH; omega
  have h12 : 12 ≤ boxW n := twelve_le_boxW n
  obtain ⟨tL, tM, kL, kM, lkL, lkM, pL, pM, bL, bM, dj⟩ := subWireSpec_paths_exact qs f 4 ym hySub
  obtain ⟨t0N, p0N, m0N⟩ := walkDir_path (W := qbfWireSpec qs f) .N 0 0 ym (by simp) fun i hi => by
    simp only [stepDirN, Nat.zero_add]; rw [qbfWireSpec_step_origin f, ite_eq_left]
    dsimp only [ym, n] at hi; exact hi
  have hturn : qbfWireSpec qs f 0 ym = some (.N, .E) := by
    have hlt : ¬ yMid qs.length < yMid qs.length := Nat.lt_irrefl _
    rw [qbfWireSpec_step_origin f]; simp only [ym, n, hlt, ↓reduceIte]
  obtain ⟨t1E, p1E, m1E⟩ := walkDir_path (W := qbfWireSpec qs f) .E 1 ym 3 (by simp) fun i hi => by
    simp only [stepDirN]; rw [qbfWireSpec_step_left f (by omega) (by omega)]; simp only [ym, n, ↓reduceIte]
  have pL' : WirePath (qbfWireSpec qs f) (4, ym) (xR, boxOutY ym (evalQBF qs f)) kL tL :=
    wirePath_map pL fun p hm => (qbfWireSpec_step_sub f (bL p hm).1 (bL p hm).2.1).symm
  have pM' : WirePath (qbfWireSpec qs f) (xR - 1, ym) (xR, boxOutY ym (!(evalQBF qs f))) kM tM :=
    wirePath_map pM fun p hm => (qbfWireSpec_step_sub f (bM p hm).1 (bM p hm).2.1).symm
  let yOutL := boxOutY ym (evalQBF qs f); let yOutM := boxOutY ym (!(evalQBF qs f))
  have hym8 : 8 ≤ yMid qs.length := by unfold yMid; omega
  obtain ⟨tExtL, pExtL, mExtL⟩ := walkDir_path (W := qbfWireSpec qs f) .E xR yOutL 3 (by simp) fun i hi => by
    have hxR : xR = 4 + boxW qs.length := rfl
    simp only [stepDirN]; rw [qbfWireSpec_step_ext f (by omega) (by omega)]
    cases hev : evalQBF qs f <;> simp only [yOutL, boxOutY, hev, ↓reduceIte, Bool.false_eq_true, ym, n]
    rw [ite_eq_right]; swap; omega; rw [ite_eq_right]; omega
  obtain ⟨tExtM, pExtM, mExtM⟩ := walkDir_path (W := qbfWireSpec qs f) .E xR yOutM 3 (by simp) fun i hi => by
    have hxR : xR = 4 + boxW qs.length := rfl
    simp only [stepDirN]; rw [qbfWireSpec_step_ext f (by omega) (by omega)]
    cases hev : evalQBF qs f <;>
      simp only [yOutM, boxOutY, hev, Bool.not_false, Bool.not_true, ↓reduceIte, Bool.false_eq_true, ym, n]
    rw [ite_eq_right]; swap; omega; rw [ite_eq_right]; omega
  obtain ⟨tInM, pInM, mInM⟩ := walkDir_path (W := qbfWireSpec qs f) .W (xR + 2) ym 3 (by simp; omega) fun i hi => by
    have hxR : xR = 4 + boxW qs.length := rfl
    simp only [stepDirN]; rw [qbfWireSpec_step_ext f (by omega) (by omega)]
    simp only [ym, n, ↓reduceIte]; rw [ite_eq_right]; omega
  have hp0N : WirePath (qbfWireSpec qs f) (0, 0) (0, ym) ym t0N := by simpa [stepDirN] using p0N
  have hp1E : WirePath (qbfWireSpec qs f) (1, ym) (4, ym) 3 t1E := by simpa [stepDirN] using p1E
  have hpInM : WirePath (qbfWireSpec qs f) (xR + 2, ym) (xR - 1, ym) 3 tInM := by
    simpa [stepDirN, show xR + 2 - 3 = xR - 1 by omega] using pInM
  have hpL := wirePath_trans (wirePath_trans (wirePath_trans hp0N (wirePath_step1 hturn)) hp1E)
    (wirePath_trans pL' pExtL)
  have hpM := wirePath_trans (wirePath_trans hpInM pM') pExtM
  have heL : stepDirN .E 3 xR yOutL = if evalQBF qs f then yesSquare n else noSquare n := by
    simp only [stepDirN, yOutL, boxOutY, yesSquare, noSquare, xR, ym]; cases evalQBF qs f <;> rfl
  have heM : stepDirN .E 3 xR yOutM = if evalQBF qs f then noSquare n else yesSquare n := by
    simp only [stepDirN, yOutM, boxOutY, yesSquare, noSquare, xR, ym]; cases evalQBF qs f <;> rfl
  have hkL : ym + 1 + 3 + (kL + 3) ≤ totalFuel n := by have := totalFuel_ge_root n kL lkL; omega
  have hkM : 3 + kM + 3 ≤ totalFuel n := by have := totalFuel_ge_root n kM lkM; unfold yMid at this; omega
  refine ⟨_, _, ym + 1 + 3 + (kL + 3), 3 + kM + 3, hkL, hkM,
    by rw [← heL]; exact hpL, by rw [← heM]; exact hpM, fun p h1 h2 => ?_⟩
  have hxR' : xR = 4 + boxW qs.length := rfl; have hym' : ym = yMid qs.length := rfl
  have hyn' : yMid n = yMid qs.length := rfl; have hbx' : boxW n = boxW qs.length := rfl
  simp only [List.mem_append, List.mem_singleton, or_assoc] at h1 h2
  have hmM' : p ∈ tInM ∨ p ∈ tM ∨ p ∈ tExtM → 4 ≤ p.1 := fun hq => by
    rcases hq with hq | hq | hq
    · have := mInM p hq; simp [inWalkBox] at this; omega
    · exact (bM p hq).1
    · have := mExtM p hq; simp [inWalkBox] at this; omega
  rcases h1 with h1 | rfl | h1 | h1L | h1E
  · have := m0N p h1; have := hmM' h2; simp [inWalkBox] at *; omega
  · have := hmM' h2; omega
  · have := m1E p h1; have := hmM' h2; simp [inWalkBox] at *; omega
  · rcases h2 with h2a | h2M | h2E
    · have := mInM p h2a; have := bL p h1L; simp [inWalkBox] at *; omega
    · exact dj p h1L h2M
    · have := mExtM p h2E; have := bL p h1L; simp [inWalkBox] at *; omega
  · have hE := mExtL p h1E; simp [inWalkBox] at hE
    rcases h2 with h2a | h2M | h2E
    · have := mInM p h2a; simp [inWalkBox] at this
      cases hev : evalQBF qs f <;> simp [yOutL, boxOutY, hev] at hE <;> omega
    · have := bM p h2M; omega
    · have := mExtM p h2E; simp [inWalkBox] at this
      cases hev : evalQBF qs f <;> simp [yOutL, yOutM, boxOutY, hev] at hE this <;> omega

/-- **Goldberg 2015 `Theorem 1.1` (`2D-Discrete-Brouwer` `PSPACE`-completeness):** for every prenex
QBF `(qs, f)`, `qbfBrouwer qs f` is a valid checkerboard-free `BrouwerInst (gridPow qs.length)`
on `{0 .. 2^{n+6}-1}^2` with zero spurious solutions (`qbfBrouwer_sol_iff`) whose natural
`Def 1.6` path-following execution from `(0, 0)` for `fuel ≥ totalFuel qs.length = 4^{n+6}` halts
precisely at `yesSquare qs.length` iff `evalQBF qs f = true` and at `noSquare qs.length` otherwise. -/
theorem goldberg15_theorem1_1_brouwer_qbf_reduction (qs : List Bool) (f : Formula qs.length)
    {fuel : Nat} (hfuel : totalFuel qs.length ≤ fuel) :
    NoCheckerboard (qbfBrouwer qs f) ∧
    (∀ sx sy, IsBrouwerSol (qbfBrouwer qs f) sx sy = true ↔
      (sx, sy) = yesSquare qs.length ∨ (sx, sy) = noSquare qs.length ∨
        (sx, sy) = inmSquare qs.length) ∧
    brouwerFollow (qbfBrouwer qs f) fuel =
      if evalQBF qs f then yesSquare qs.length else noSquare qs.length := by
  refine ⟨qbfBrouwer_noCheckerboard qs f, qbfBrouwer_sol_iff qs f, ?_⟩
  obtain ⟨trL, _, kL, _, lkL, _, pL, _, _⟩ := qbfWireSpec_paths_exact qs f
  have hsol : IsBrouwerSol (qbfBrouwer qs f)
      (if evalQBF qs f then yesSquare qs.length else noSquare qs.length).1
      (if evalQBF qs f then yesSquare qs.length else noSquare qs.length).2 = true := by
    cases hev : evalQBF qs f
    · simpa [noSquare] using (qbfBrouwer_sol_iff qs f _ _).mpr (Or.inr (Or.inl rfl))
    · simpa [yesSquare] using (qbfBrouwer_sol_iff qs f _ _).mpr (Or.inl rfl)
  exact wirePath_implies_brouwerFollow qs f pL hsol (lkL.trans hfuel)

end PNP.Goldberg15QBFWidgetReductionTheorem
