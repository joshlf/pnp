/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.AlogtimeAndBFVPCore

/-!
# Buss (1987) 1/3–2/3 Centroid 1-Hole Context Pebbling and Logarithmic-Depth Evaluation

This module formalizes Samuel R. Buss's (*STOC 1987*, pp. 123–131) 1/3–2/3 centroid decomposition
and 1-hole context contraction engine for evaluating arbitrary (possibly completely unbalanced,
depth-`|F|`) Boolean formulas in `O(log |F|)` alternating time and `O(log |F|)` bounded-fan-in
circuit depth:

1. **Exact 1/3–2/3 Centroid & 1-Hole Context Splitting (`Section 1`):**
   - `bussCentroid` and `exists_balanced_subformula_ctx`: every `BoolFormula` `F` with `2 ≤ F.size`
     splits constructively into `(ctx, sub)` with `ctx.plug sub = F`,
     `sub.size ≤ (2 * F.size + 1) / 3`, `ctx.size ≤ (2 * F.size + 1) / 3`, and exact `2/3`
     contraction `3 * (s' - 1) ≤ 2 * (F.size - 1)` for both pieces (plus `exists_balanced_subformula_ctx_five`
     for the `5 ≤ F.size`, `ctx.size + 1` Spira contraction bound).
   - `bussCtxSplit` and `bussCtxSplit_spec`: every 1-hole context `ctx` with `2 ≤ ctx.size`
     decomposes into a disjoint additive partition of `2`, `3`, or `4` sub-pieces (along the spine
     to `.hole`, splitting any heavy side formula at the same 1/3–2/3 threshold) where every piece
     satisfies `s' ≤ (2 * ctx.size + 1) / 3 < ctx.size` and `3 * (s' - 1) ≤ 2 * (ctx.size - 1)`.
   - Exact `(3/2)` capacity sequence `bussCap` proving `s - 1 ≤ bussCap (2 * Nat.log2 s + 2)`.
2. **Buss's Constructive `O(log |F|)`-Round Alternating Pebble Game (`Section 2`):**
   - Two-player existential/universal pebble game `BussGameWins` on closed formulas `(F, v)` and
     1-hole contexts `(ctx, f : UnaryBoolFn)`, with explicit soundness (`bussGame_sound`),
     completeness (`bussGame_complete_of_cap`), and exact equivalence (`bussGame_correct_tight` at
     `2 * Nat.log2 F.size + 2` rounds and `bussGame_correct` at `3 * Nat.log2 F.size + 4` rounds).
   - Explicit compilation `bussEvalGame : BoolFormula → AltTree` with exact semantics
     `(bussEvalGame F).eval x = bfvpEvalWord x F` and `timeDepth ≤ 18 * Nat.log2 F.size + 18`,
     yielding `buss_bfvp_in_alogtime` for arbitrary polynomial-size unbalanced formula families.
3. **Linear-Size `O(log |F|)`-Depth Circuit & `NC1Formula` Compilation (`Section 3`):**
   - `bussToCircuit n F : NC2Circuit` compiling every arbitrary unbalanced formula `F` directly
     from the 1-hole context contraction engine into a well-formed bounded fan-in-2 Boolean DAG
     circuit of exact logarithmic depth `≤ 10 * Nat.log2 F.size + 10` and strictly linear gate
     count `≤ 32 * F.size` (Brent 1974 / Buss 1987).
   - `bussToNC1Formula F : NC1Formula` and `buss_unbalanced_formula_to_log_depth_circuit`, plus
     exact semantic agreement with `PNP.SpiraFormulaBalancing.spiraBalance`
     (`buss_agrees_with_spiraBalance`).

## Literature Attribution & Prior Art

- Samuel R. Buss (*STOC 1987*, pp. 123–131), Walter L. Ruzzo (*JCSS* 22(3):365–383, 1981),
  Philip M. Spira (1971), Richard P. Brent (*JACM* 21(2):201–206, 1974), and
  Buss–Cook–Gupta–Ramachandran (*SIAM J. Comput.* 21(4):755–780, 1992).
- Related Lean 4 prior art: `cslib-community/cslib-frontier`
  (`Computability/Circuit/Boolean/Spira.lean`) formalizes Spira formula balancing; within this
  repository, this module connects directly to `PNP.SpiraFormulaBalancing`,
  `PNP.MultiplexorAndKRWToPNotInNC1`, and `PNP.CookNguyenSevenTierLatticeAtlas`.

All definitions and proofs in this module rely solely on Lean's standard axioms
(`[propext, Quot.sound, Classical.choice]`).
-/

namespace PNP.BussFormulaPebbling

open PNP.OracleCircuit (Word lookup)
open PNP.ConstructiveKarpLipton (wordsOfLen mem_wordsOfLen_iff)
open PNP.FregeTreeAndDepth (BForm)
open PNP.SpiraFormulaBalancing (spiraBalance bEval_spiraBalance)
open PNP.SecondOrderBoundedArith (NC1Formula InNC1)
open PNP.VLVNLSecondOrder (NC2Gate NC2Circuit nc2EvalGates nc2Depths nc2MaxDepth
  nc2GateDepth nc2GatesValid nc2EvalGates_lookup_mono nc2EvalGates_lookup_last
  nc2Depths_getD_mono nc2Depths_getD_last nc2MaxDepth_le_of_bound)
open PNP.AlogtimeAndBFVP

/-! ## Section 1: Exact 1/3–2/3 Centroid Decomposition & 1-Hole Context Splitting -/

/-- Helper: descend along the heaviest child of `cur` until finding a subformula of size `≤ thresh`. -/
def walkFormulaCentroid (thresh : Nat) (acc : FormulaCtx) : BoolFormula → FormulaCtx × BoolFormula
  | .const b => (acc, .const b)
  | .var idx => (acc, .var idx)
  | .not a =>
      if a.size ≤ thresh then (acc.comp (.not .hole), a)
      else walkFormulaCentroid thresh (acc.comp (.not .hole)) a
  | .and a b =>
      if b.size ≤ a.size then
        if a.size ≤ thresh then (acc.comp (.andL .hole b), a)
        else walkFormulaCentroid thresh (acc.comp (.andL .hole b)) a
      else
        if b.size ≤ thresh then (acc.comp (.andR a .hole), b)
        else walkFormulaCentroid thresh (acc.comp (.andR a .hole)) b
  | .or a b =>
      if b.size ≤ a.size then
        if a.size ≤ thresh then (acc.comp (.orL .hole b), a)
        else walkFormulaCentroid thresh (acc.comp (.orL .hole b)) a
      else
        if b.size ≤ thresh then (acc.comp (.orR a .hole), b)
        else walkFormulaCentroid thresh (acc.comp (.orR a .hole)) b

/-- Specification of `walkFormulaCentroid`: whenever `1 ≤ thresh < cur.size`,
the returned `(ctx, sub)` satisfies `ctx.plug sub = acc.plug cur`, `sub.size ≤ thresh`,
and `thresh ≤ 2 * sub.size`. -/
theorem walkFormulaCentroid_spec (thresh : Nat) (acc : FormulaCtx) (cur : BoolFormula)
    (h1 : 1 ≤ thresh) (hgt : thresh < cur.size) :
    let res := walkFormulaCentroid thresh acc cur
    res.1.plug res.2 = acc.plug cur ∧
    res.2.size ≤ thresh ∧
    thresh ≤ 2 * res.2.size := by
  induction cur generalizing acc with
  | const _ | var _ =>
      dsimp only [BoolFormula.size] at hgt; omega
  | not a ih =>
      dsimp only [walkFormulaCentroid]
      if hle : a.size ≤ thresh then
        simp only [hle, ↓reduceIte, FormulaCtx.plug_comp, FormulaCtx.plug]
        dsimp only [BoolFormula.size] at hgt
        exact ⟨trivial, trivial, by omega⟩
      else
        simp only [hle, ↓reduceIte]
        have h := ih (acc.comp (.not .hole)) (by omega)
        simpa only [FormulaCtx.plug_comp, FormulaCtx.plug] using h
  | and a b iha ihb =>
      dsimp only [walkFormulaCentroid]
      if hba : b.size ≤ a.size then
        simp only [hba, ↓reduceIte]
        if hle : a.size ≤ thresh then
          simp only [hle, ↓reduceIte, FormulaCtx.plug_comp, FormulaCtx.plug]
          dsimp only [BoolFormula.size] at hgt
          exact ⟨trivial, trivial, by omega⟩
        else
          simp only [hle, ↓reduceIte]
          have h := iha (acc.comp (.andL .hole b)) (by omega)
          simpa only [FormulaCtx.plug_comp, FormulaCtx.plug] using h
      else
        simp only [hba, ↓reduceIte]
        if hle : b.size ≤ thresh then
          simp only [hle, ↓reduceIte, FormulaCtx.plug_comp, FormulaCtx.plug]
          dsimp only [BoolFormula.size] at hgt
          exact ⟨trivial, trivial, by omega⟩
        else
          simp only [hle, ↓reduceIte]
          have h := ihb (acc.comp (.andR a .hole)) (by omega)
          simpa only [FormulaCtx.plug_comp, FormulaCtx.plug] using h
  | or a b iha ihb =>
      dsimp only [walkFormulaCentroid]
      if hba : b.size ≤ a.size then
        simp only [hba, ↓reduceIte]
        if hle : a.size ≤ thresh then
          simp only [hle, ↓reduceIte, FormulaCtx.plug_comp, FormulaCtx.plug]
          dsimp only [BoolFormula.size] at hgt
          exact ⟨trivial, trivial, by omega⟩
        else
          simp only [hle, ↓reduceIte]
          have h := iha (acc.comp (.orL .hole b)) (by omega)
          simpa only [FormulaCtx.plug_comp, FormulaCtx.plug] using h
      else
        simp only [hba, ↓reduceIte]
        if hle : b.size ≤ thresh then
          simp only [hle, ↓reduceIte, FormulaCtx.plug_comp, FormulaCtx.plug]
          dsimp only [BoolFormula.size] at hgt
          exact ⟨trivial, trivial, by omega⟩
        else
          simp only [hle, ↓reduceIte]
          have h := ihb (acc.comp (.orR a .hole)) (by omega)
          simpa only [FormulaCtx.plug_comp, FormulaCtx.plug] using h

/-- Constructive 1/3–2/3 centroid decomposition for a `BoolFormula`. -/
def bussCentroid (F : BoolFormula) : FormulaCtx × BoolFormula :=
  walkFormulaCentroid ((2 * F.size + 1) / 3) .hole F

/-- Arithmetic contraction lemma for the threshold `(2 * n + 1) / 3`:
for every `n ≥ 2` and `s ≤ (2 * n + 1) / 3`, we have `s < n` and `3 * (s - 1) ≤ 2 * (n - 1)`. -/
theorem two_thirds_contract {n s : Nat} (hn : 2 ≤ n) (hs : s ≤ (2 * n + 1) / 3) :
    s < n ∧ 3 * (s - 1) ≤ 2 * (n - 1) := by
  omega

/-- **Exact 1/3–2/3 Formula Centroid Specification (`bussCentroid_spec`):**
For every `BoolFormula` `F` with `2 ≤ F.size`, `(ctx, sub) := bussCentroid F` satisfies:
1. `ctx.plug sub = F` and `ctx.size + sub.size = F.size`;
2. `1 ≤ sub.size ∧ sub.size ≤ (2 * F.size + 1) / 3` and `sub.size < F.size`;
3. `1 ≤ ctx.size ∧ ctx.size ≤ (2 * F.size + 1) / 3` and `ctx.size < F.size`;
4. Exact `(2/3)` contraction: `3 * (sub.size - 1) ≤ 2 * (F.size - 1)` and
   `3 * (ctx.size - 1) ≤ 2 * (F.size - 1)`. -/
theorem bussCentroid_spec (F : BoolFormula) (h2 : 2 ≤ F.size) :
    let res := bussCentroid F
    res.1.plug res.2 = F ∧
    res.1.size + res.2.size = F.size ∧
    1 ≤ res.2.size ∧
    res.2.size ≤ (2 * F.size + 1) / 3 ∧
    res.2.size < F.size ∧
    1 ≤ res.1.size ∧
    res.1.size ≤ (2 * F.size + 1) / 3 ∧
    res.1.size < F.size ∧
    3 * (res.2.size - 1) ≤ 2 * (F.size - 1) ∧
    3 * (res.1.size - 1) ≤ 2 * (F.size - 1) := by
  dsimp only [bussCentroid]
  have h1 : 1 ≤ (2 * F.size + 1) / 3 := by omega
  have hlt : (2 * F.size + 1) / 3 < F.size := by omega
  obtain ⟨hplug, hle, hge⟩ := walkFormulaCentroid_spec ((2 * F.size + 1) / 3) .hole F h1 hlt
  dsimp only [FormulaCtx.plug] at hplug
  have hsz := congrArg BoolFormula.size hplug
  rw [FormulaCtx.size_plug] at hsz
  have hsub_pos := (walkFormulaCentroid ((2 * F.size + 1) / 3) .hole F).2.size_pos
  exact ⟨hplug, hsz, hsub_pos, hle, by omega, by omega, by omega, by omega, by omega, by omega⟩

/-- **Existential Binary-Tree 1/3–2/3 Separator Theorem (`exists_balanced_subformula_ctx`):**
Every Boolean formula `F` with `2 ≤ F.size` splits into `(ctx, sub)` with `ctx.plug sub = F`,
both pieces strictly shrinking by `≤ 2/3` (`sub.size ≤ (2 * F.size + 1) / 3`,
`ctx.size ≤ (2 * F.size + 1) / 3`, and `3 * (s' - 1) ≤ 2 * (F.size - 1)`). -/
theorem exists_balanced_subformula_ctx (F : BoolFormula) (h2 : 2 ≤ F.size) :
    ∃ (ctx : FormulaCtx) (sub : BoolFormula),
      ctx.plug sub = F ∧
      ctx.size + sub.size = F.size ∧
      1 ≤ sub.size ∧ sub.size ≤ (2 * F.size + 1) / 3 ∧
      1 ≤ ctx.size ∧ ctx.size ≤ (2 * F.size + 1) / 3 ∧
      3 * (sub.size - 1) ≤ 2 * (F.size - 1) ∧
      3 * (ctx.size - 1) ≤ 2 * (F.size - 1) := by
  have h := bussCentroid_spec F h2
  exact ⟨(bussCentroid F).1, (bussCentroid F).2, h.1, h.2.1, h.2.2.1, h.2.2.2.1,
    h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2⟩

/-- Spira-style `ctx.size + 1` contraction corollary when `5 ≤ F.size`. -/
theorem exists_balanced_subformula_ctx_five (F : BoolFormula) (h5 : 5 ≤ F.size) :
    ∃ (ctx : FormulaCtx) (sub : BoolFormula),
      ctx.plug sub = F ∧
      sub.size < F.size ∧
      ctx.size + 1 < F.size ∧
      3 * (sub.size - 3) ≤ 2 * (F.size - 3) ∧
      3 * ((ctx.size + 1) - 3) ≤ 2 * (F.size - 3) := by
  have h1 : 1 ≤ (2 * F.size + 1) / 3 := by omega
  have hlt : (2 * F.size + 1) / 3 < F.size := by omega
  obtain ⟨hplug, hle, hge⟩ := walkFormulaCentroid_spec ((2 * F.size + 1) / 3) .hole F h1 hlt
  dsimp only [FormulaCtx.plug] at hplug
  have hsz := congrArg BoolFormula.size hplug
  rw [FormulaCtx.size_plug] at hsz
  exact ⟨(walkFormulaCentroid ((2 * F.size + 1) / 3) .hole F).1,
    (walkFormulaCentroid ((2 * F.size + 1) / 3) .hole F).2,
    hplug, by omega, by omega, by omega, by omega⟩

/-- Single binary gate frame wrapping an inner 1-hole context and a closed side formula. -/
def binCtxFrame (isAnd isLeft : Bool) (inner : FormulaCtx) (side : BoolFormula) : FormulaCtx :=
  match isAnd, isLeft with
  | true, true => .andL inner side
  | true, false => .andR side inner
  | false, true => .orL inner side
  | false, false => .orR side inner

/-- Exact AST weight of `binCtxFrame`. -/
theorem binCtxFrame_size (isAnd isLeft : Bool) (inner : FormulaCtx) (side : BoolFormula) :
    (binCtxFrame isAnd isLeft inner side).size = inner.size + side.size + 1 := by
  cases isAnd <;> cases isLeft <;> dsimp only [binCtxFrame, FormulaCtx.size] <;> omega

/-- Validity of `binCtxFrame`. -/
theorem binCtxFrame_valid (n : Nat) (isAnd isLeft : Bool) (inner : FormulaCtx) (side : BoolFormula) :
    (binCtxFrame isAnd isLeft inner side).valid n = (inner.valid n && side.valid n) := by
  cases isAnd <;> cases isLeft <;>
    simp only [binCtxFrame, FormulaCtx.valid, Bool.and_comm]

/-- Composing a `binCtxFrame` at `.hole` with `inner` recovers `binCtxFrame ... inner side`. -/
theorem binCtxFrame_comp_hole (isAnd isLeft : Bool) (inner : FormulaCtx) (side : BoolFormula) :
    (binCtxFrame isAnd isLeft .hole side).comp inner = binCtxFrame isAnd isLeft inner side := by
  cases isAnd <;> cases isLeft <;> rfl

/-- Exact 2-bit semantics of `binCtxFrame` (independent of `isLeft` by commutativity of `&&`/`||`). -/
theorem ctxFn_binCtxFrame (ρ : Nat → Bool) (isAnd isLeft : Bool)
    (inner : FormulaCtx) (side : BoolFormula) :
    ctxFn ρ (binCtxFrame isAnd isLeft inner side) =
      (UnaryBoolFn.binWith isAnd (bfvpEval ρ side)).comp (ctxFn ρ inner) := by
  apply UnaryBoolFn.ext
  intro b
  rw [ctxFn_apply, UnaryBoolFn.apply_comp, UnaryBoolFn.apply_binWith, ctxFn_apply]
  cases isAnd <;> cases isLeft <;>
    dsimp only [binCtxFrame, ctxEval] <;>
    cases ctxEval ρ inner b <;> cases bfvpEval ρ side <;> rfl

/-- Result of Buss's constructive 1/3–2/3 decomposition of a 1-hole context `ctx`. -/
inductive CtxSplit : Type where
  | spineCut (outer inner : FormulaCtx)
  | gateCut (outer inner : FormulaCtx) (side : BoolFormula) (isAnd isLeft : Bool)
  | heavySideCut (outer inner sideCtx : FormulaCtx) (sideSub : BoolFormula) (isAnd isLeft : Bool)
  deriving DecidableEq, Repr

/-- Reconstruct the original 1-hole context from a `CtxSplit`. -/
def CtxSplit.reconstruct : CtxSplit → FormulaCtx
  | .spineCut outer inner => outer.comp inner
  | .gateCut outer inner side isAnd isLeft =>
      outer.comp (binCtxFrame isAnd isLeft inner side)
  | .heavySideCut outer inner sideCtx sideSub isAnd isLeft =>
      outer.comp (binCtxFrame isAnd isLeft inner (sideCtx.plug sideSub))

/-- Descend along the spine of a 1-hole context `cur` while `cur.size > thresh`, splitting at the
first spine node whose inner continuation drops to `≤ thresh` (and centroid-splitting its side
subformula if the side subformula itself exceeds `thresh`). -/
def walkCtxSpine (thresh : Nat) (outer : FormulaCtx) : FormulaCtx → CtxSplit
  | .hole => .spineCut outer .hole
  | .not c =>
      if c.size ≤ thresh then .spineCut (outer.comp (.not .hole)) c
      else walkCtxSpine thresh (outer.comp (.not .hole)) c
  | .andL c r =>
      if thresh < c.size then walkCtxSpine thresh (outer.comp (.andL .hole r)) c
      else if r.size ≤ thresh then .gateCut outer c r true true
      else
        let res := walkFormulaCentroid thresh .hole r
        .heavySideCut outer c res.1 res.2 true true
  | .andR l c =>
      if thresh < c.size then walkCtxSpine thresh (outer.comp (.andR l .hole)) c
      else if l.size ≤ thresh then .gateCut outer c l true false
      else
        let res := walkFormulaCentroid thresh .hole l
        .heavySideCut outer c res.1 res.2 true false
  | .orL c r =>
      if thresh < c.size then walkCtxSpine thresh (outer.comp (.orL .hole r)) c
      else if r.size ≤ thresh then .gateCut outer c r false true
      else
        let res := walkFormulaCentroid thresh .hole r
        .heavySideCut outer c res.1 res.2 false true
  | .orR l c =>
      if thresh < c.size then walkCtxSpine thresh (outer.comp (.orR l .hole)) c
      else if l.size ≤ thresh then .gateCut outer c l false false
      else
        let res := walkFormulaCentroid thresh .hole l
        .heavySideCut outer c res.1 res.2 false false

/-- Constructive 1/3–2/3 decomposition of any 1-hole context `ctx`. -/
def bussCtxSplit (ctx : FormulaCtx) : CtxSplit :=
  walkCtxSpine ((2 * ctx.size + 1) / 3) .hole ctx

/-- Predicate asserting that every sub-piece of a `CtxSplit` satisfies exact additive partitioning
and `≤ thresh` / `2/3` contraction bounds relative to total size `total`. -/
def CtxSplit.Balanced (total thresh : Nat) : CtxSplit → Prop
  | .spineCut outer inner =>
      outer.size + inner.size = total ∧
      1 ≤ outer.size ∧ outer.size ≤ thresh ∧
      1 ≤ inner.size ∧ inner.size ≤ thresh
  | .gateCut outer inner side _ _ =>
      outer.size + inner.size + side.size + 1 = total ∧
      outer.size ≤ thresh ∧ inner.size ≤ thresh ∧ side.size ≤ thresh
  | .heavySideCut outer inner sideCtx sideSub _ _ =>
      outer.size + inner.size + sideCtx.size + sideSub.size + 1 = total ∧
      outer.size ≤ thresh ∧ inner.size ≤ thresh ∧
      1 ≤ sideCtx.size ∧ sideCtx.size ≤ thresh ∧
      1 ≤ sideSub.size ∧ sideSub.size ≤ thresh

/-- Helper lemma for a single binary spine step in `walkCtxSpine`. -/
private theorem walkCtxSpine_bin_step (total thresh : Nat) (outer c : FormulaCtx)
    (side : BoolFormula) (isAnd isLeft : Bool)
    (h1 : 1 ≤ thresh) (htot : 2 ≤ total) (hthr : thresh = (2 * total + 1) / 3)
    (hsum : outer.size + (c.size + side.size + 1) = total)
    (hgt : thresh < c.size + side.size + 1)
    (hle_c : ¬ thresh < c.size) :
    let sp : CtxSplit :=
      if side.size ≤ thresh then .gateCut outer c side isAnd isLeft
      else
        let res := walkFormulaCentroid thresh .hole side
        .heavySideCut outer c res.1 res.2 isAnd isLeft
    sp.reconstruct = outer.comp (binCtxFrame isAnd isLeft c side) ∧
    sp.Balanced total thresh := by
  if hs : side.size ≤ thresh then
    simp only [hs, ↓reduceIte, CtxSplit.reconstruct, CtxSplit.Balanced]
    exact ⟨trivial, by omega, by omega, by omega, trivial⟩
  else
    simp only [hs, ↓reduceIte, CtxSplit.reconstruct, CtxSplit.Balanced]
    obtain ⟨hplug, hle, hge⟩ := walkFormulaCentroid_spec thresh .hole side h1 (by omega)
    dsimp only [FormulaCtx.plug] at hplug
    have hsz := congrArg BoolFormula.size hplug
    rw [FormulaCtx.size_plug] at hsz
    have hsub_pos := (walkFormulaCentroid thresh .hole side).2.size_pos
    refine ⟨by rw [hplug], by omega, by omega, by omega, by omega, by omega, hsub_pos, hle⟩

/-- Invariant of `walkCtxSpine` for any suffix `cur` with `thresh < cur.size`. -/
theorem walkCtxSpine_spec (total thresh : Nat) (outer cur : FormulaCtx)
    (h1 : 1 ≤ thresh) (htot : 2 ≤ total) (hthr : thresh = (2 * total + 1) / 3)
    (hsum : outer.size + cur.size = total) (hgt : thresh < cur.size) :
    let sp := walkCtxSpine thresh outer cur
    sp.reconstruct = outer.comp cur ∧ sp.Balanced total thresh := by
  induction cur generalizing outer with
  | hole =>
      dsimp only [FormulaCtx.size] at hgt; omega
  | not c ih =>
      dsimp only [walkCtxSpine]
      if hle : c.size ≤ thresh then
        simp only [hle, ↓reduceIte, CtxSplit.reconstruct, CtxSplit.Balanced,
          FormulaCtx.comp_assoc, FormulaCtx.comp, FormulaCtx.size_comp, FormulaCtx.size]
        dsimp only [FormulaCtx.size] at hsum hgt
        exact ⟨trivial, by omega, by omega, by omega, by omega, trivial⟩
      else
        simp only [hle, ↓reduceIte]
        have h := ih (outer.comp (.not .hole))
          (by rw [FormulaCtx.size_comp]; dsimp only [FormulaCtx.size] at hsum ⊢; omega)
          (by omega)
        simpa only [FormulaCtx.comp_assoc, FormulaCtx.comp] using h
  | andL c r ih =>
      dsimp only [walkCtxSpine]
      if hlt : thresh < c.size then
        simp only [hlt, ↓reduceIte]
        have h := ih (outer.comp (.andL .hole r))
          (by rw [FormulaCtx.size_comp]; dsimp only [FormulaCtx.size] at hsum ⊢; omega) hlt
        simpa only [FormulaCtx.comp_assoc, FormulaCtx.comp] using h
      else
        simp only [hlt, ↓reduceIte]
        exact walkCtxSpine_bin_step total thresh outer c r true true h1 htot hthr
          (by dsimp only [FormulaCtx.size] at hsum; omega)
          (by dsimp only [FormulaCtx.size] at hgt; omega) hlt
  | andR l c ih =>
      dsimp only [walkCtxSpine]
      if hlt : thresh < c.size then
        simp only [hlt, ↓reduceIte]
        have h := ih (outer.comp (.andR l .hole))
          (by rw [FormulaCtx.size_comp]; dsimp only [FormulaCtx.size] at hsum ⊢; omega) hlt
        simpa only [FormulaCtx.comp_assoc, FormulaCtx.comp] using h
      else
        simp only [hlt, ↓reduceIte]
        exact walkCtxSpine_bin_step total thresh outer c l true false h1 htot hthr
          (by dsimp only [FormulaCtx.size] at hsum; omega)
          (by dsimp only [FormulaCtx.size] at hgt; omega) hlt
  | orL c r ih =>
      dsimp only [walkCtxSpine]
      if hlt : thresh < c.size then
        simp only [hlt, ↓reduceIte]
        have h := ih (outer.comp (.orL .hole r))
          (by rw [FormulaCtx.size_comp]; dsimp only [FormulaCtx.size] at hsum ⊢; omega) hlt
        simpa only [FormulaCtx.comp_assoc, FormulaCtx.comp] using h
      else
        simp only [hlt, ↓reduceIte]
        exact walkCtxSpine_bin_step total thresh outer c r false true h1 htot hthr
          (by dsimp only [FormulaCtx.size] at hsum; omega)
          (by dsimp only [FormulaCtx.size] at hgt; omega) hlt
  | orR l c ih =>
      dsimp only [walkCtxSpine]
      if hlt : thresh < c.size then
        simp only [hlt, ↓reduceIte]
        have h := ih (outer.comp (.orR l .hole))
          (by rw [FormulaCtx.size_comp]; dsimp only [FormulaCtx.size] at hsum ⊢; omega) hlt
        simpa only [FormulaCtx.comp_assoc, FormulaCtx.comp] using h
      else
        simp only [hlt, ↓reduceIte]
        exact walkCtxSpine_bin_step total thresh outer c l false false h1 htot hthr
          (by dsimp only [FormulaCtx.size] at hsum; omega)
          (by dsimp only [FormulaCtx.size] at hgt; omega) hlt

/-- **Exact 1/3–2/3 1-Hole Context Splitting Theorem (`bussCtxSplit_spec`):**
For every 1-hole context `ctx` with `2 ≤ ctx.size`, `bussCtxSplit ctx` reconstructs `ctx`
exactly and partitions it into `2`, `3`, or `4` disjoint sub-pieces each bounded by
`(2 * ctx.size + 1) / 3` (hence strictly smaller and contracting `size - 1` by `≤ 2/3`). -/
theorem bussCtxSplit_spec (ctx : FormulaCtx) (h2 : 2 ≤ ctx.size) :
    (bussCtxSplit ctx).reconstruct = ctx ∧
    (bussCtxSplit ctx).Balanced ctx.size ((2 * ctx.size + 1) / 3) := by
  dsimp only [bussCtxSplit]
  have h := walkCtxSpine_spec ctx.size ((2 * ctx.size + 1) / 3) .hole ctx
    (by omega) h2 rfl (Nat.zero_add ctx.size) (by omega)
  exact h

/-- Exact `(3/2)` capacity sequence governing the round/depth bound of Buss's pebble game. -/
def bussCap : Nat → Nat
  | 0 => 0
  | m + 1 => (3 * bussCap m + 2) / 2

/-- Every step of `bussCap` accommodates a `2/3` potential contraction:
if `n - 1 ≤ bussCap (m + 1)` and `3 * (s' - 1) ≤ 2 * (n - 1)`, then `s' - 1 ≤ bussCap m`. -/
theorem bussCap_step {n s' m : Nat}
    (hn : n - 1 ≤ bussCap (m + 1)) (hcon : 3 * (s' - 1) ≤ 2 * (n - 1)) :
    s' - 1 ≤ bussCap m := by
  dsimp only [bussCap] at hn
  omega

/-- `bussCap` at least doubles every two rounds (`2 * bussCap m ≤ bussCap (m + 2)`). -/
theorem bussCap_add_two_ge (m : Nat) : 2 * bussCap m ≤ bussCap (m + 2) := by
  dsimp only [bussCap]
  omega

/-- Monotonicity of `bussCap`. -/
theorem bussCap_mono {a b : Nat} (h : a ≤ b) : bussCap a ≤ bussCap b := by
  induction h with
  | refl => exact Nat.le_refl _
  | @step m _ ih =>
      have hstep : bussCap m ≤ bussCap (m + 1) := by dsimp only [bussCap]; omega
      exact Nat.le_trans ih hstep

/-- Exponential capacity lower bound: `2 ^ (L + 1) ≤ bussCap (2 * L + 2)` for all `L : Nat`. -/
theorem two_pow_le_bussCap_double : ∀ L : Nat, 2 ^ (L + 1) ≤ bussCap (2 * L + 2)
  | 0 => by decide
  | L + 1 => by
      have ih := two_pow_le_bussCap_double L
      have h2 := bussCap_add_two_ge (2 * L + 2)
      have hpow : 2 ^ (L + 1 + 1) = 2 * 2 ^ (L + 1) := by
        rw [Nat.pow_succ, Nat.mul_comm]
      have hidx : 2 * (L + 1) + 2 = (2 * L + 2) + 2 := by omega
      rw [hpow, hidx]
      omega

/-- Every natural number `s` fits inside `bussCap (2 * Nat.log2 s + 2)`:
`s - 1 ≤ bussCap (2 * Nat.log2 s + 2)`. -/
theorem size_sub_one_le_bussCap (s : Nat) : s - 1 ≤ bussCap (2 * Nat.log2 s + 2) := by
  cases s with
  | zero => exact Nat.zero_le _
  | succ k =>
      have hlt : k + 1 < 2 ^ (Nat.log2 (k + 1) + 1) :=
        (Nat.log2_lt (Nat.succ_ne_zero k)).mp (Nat.lt_succ_self _)
      have hcap := two_pow_le_bussCap_double (Nat.log2 (k + 1))
      omega

/-! ## Section 2: Buss's Constructive `O(log |F|)`-Round Alternating Pebble Game -/

/-- Position in Buss's two-player alternating pebble game: either a closed formula claim `(F, v)`
or a 1-hole context truth-table claim `(ctx, f)`. -/
inductive BussPosition : Type where
  | form (F : BoolFormula) (target : Bool)
  | ctx (C : FormulaCtx) (target : UnaryBoolFn)
  deriving DecidableEq, Repr

/-- AST node weight of a `BussPosition`. -/
def BussPosition.size : BussPosition → Nat
  | .form F _ => F.size
  | .ctx C _ => C.size

/-- Validity of a `BussPosition` over `n` input variables. -/
def BussPosition.valid (n : Nat) : BussPosition → Bool
  | .form F _ => F.valid n
  | .ctx C _ => C.valid n

/-- Exact semantic truth predicate of a `BussPosition` under assignment `ρ`. -/
def BussPosition.Holds (ρ : Nat → Bool) : BussPosition → Prop
  | .form F v => bfvpEval ρ F = v
  | .ctx C f => ctxFn ρ C = f

/-- Base-case acceptance predicate for positions of size `≤ 1`. -/
def BussPosition.BaseWins (ρ : Nat → Bool) : BussPosition → Prop
  | .form (.const b) v => b = v
  | .form (.var idx) v => ρ idx = v
  | .ctx .hole f => f = UnaryBoolFn.id
  | .ctx (.not .hole) f => f = UnaryBoolFn.neg
  | _ => False

/-- Base-case equivalence: for every position with `pos.size ≤ 1`, `BaseWins ρ pos ↔ Holds ρ pos`. -/
theorem bussPosition_baseWins_iff_holds (ρ : Nat → Bool) (pos : BussPosition) (h1 : pos.size ≤ 1) :
    pos.BaseWins ρ ↔ pos.Holds ρ := by
  cases pos with
  | form F v =>
      cases F with
      | const b => exact Iff.rfl
      | var idx => exact Iff.rfl
      | not a =>
          dsimp only [BussPosition.size, BoolFormula.size] at h1
          have := a.size_pos; omega
      | and l r | or l r =>
          dsimp only [BussPosition.size, BoolFormula.size] at h1
          have := l.size_pos; have := r.size_pos; omega
  | ctx C f =>
      dsimp only [BussPosition.size] at h1
      if h0 : C.size = 0 then
        have hC := FormulaCtx.eq_hole_of_size_zero h0
        subst hC
        exact ⟨fun h => h.symm, fun h => h.symm⟩
      else
        have hC1 : C.size = 1 := by omega
        have hC := FormulaCtx.eq_not_hole_of_size_one hC1
        subst hC
        exact ⟨fun h => h.symm, fun h => h.symm⟩

/-- **Buss's Two-Player Existential/Universal Pebble Game (`BussGameWins`):**
Existential wins position `pos` within `r` rounds under assignment `ρ`.
At every step with `pos.size ≥ 2`, the position splits at its 1/3–2/3 centroid (`bussCentroid` or
`bussCtxSplit`), Existential guesses the 1-bit / 2-bit intermediate values satisfying exact
composition, and Universal challenges any one of the resulting sub-positions. -/
def BussGameWins (ρ : Nat → Bool) : Nat → BussPosition → Prop
  | r, pos =>
      if pos.size ≤ 1 then
        pos.BaseWins ρ
      else
        match r with
        | 0 => False
        | r' + 1 =>
            match pos with
            | .form F v =>
                let res := bussCentroid F
                ∃ (b : Bool) (f : UnaryBoolFn),
                  f.apply b = v ∧
                  BussGameWins ρ r' (.form res.2 b) ∧
                  BussGameWins ρ r' (.ctx res.1 f)
            | .ctx C f =>
                match bussCtxSplit C with
                | .spineCut outer inner =>
                    ∃ (h₁ h₂ : UnaryBoolFn),
                      h₁.comp h₂ = f ∧
                      BussGameWins ρ r' (.ctx outer h₁) ∧
                      BussGameWins ρ r' (.ctx inner h₂)
                | .gateCut outer inner side isAnd _ =>
                    ∃ (h₁ h₂ : UnaryBoolFn) (b : Bool),
                      h₁.comp ((UnaryBoolFn.binWith isAnd b).comp h₂) = f ∧
                      BussGameWins ρ r' (.ctx outer h₁) ∧
                      BussGameWins ρ r' (.ctx inner h₂) ∧
                      BussGameWins ρ r' (.form side b)
                | .heavySideCut outer inner sideCtx sideSub isAnd _ =>
                    ∃ (h₁ h₂ hS : UnaryBoolFn) (bS : Bool),
                      h₁.comp ((UnaryBoolFn.binWith isAnd (hS.apply bS)).comp h₂) = f ∧
                      BussGameWins ρ r' (.ctx outer h₁) ∧
                      BussGameWins ρ r' (.ctx inner h₂) ∧
                      BussGameWins ρ r' (.ctx sideCtx hS) ∧
                      BussGameWins ρ r' (.form sideSub bS)

/-- Round monotonicity of `BussGameWins`: extra rounds never hurt Existential. -/
theorem bussGame_mono (ρ : Nat → Bool) :
    ∀ {r₁ r₂ : Nat} (pos : BussPosition), r₁ ≤ r₂ →
      BussGameWins ρ r₁ pos → BussGameWins ρ r₂ pos
  | r₁, r₂, pos, hle, hwin => by
      induction r₁ generalizing r₂ pos with
      | zero =>
          unfold BussGameWins at hwin ⊢
          if h1 : pos.size ≤ 1 then
            simp only [h1, ↓reduceIte] at hwin ⊢; exact hwin
          else
            simp only [h1, ↓reduceIte] at hwin
      | succ k ih =>
          cases r₂ with
          | zero => omega
          | succ m =>
              unfold BussGameWins at hwin ⊢
              if h1 : pos.size ≤ 1 then
                simp only [h1, ↓reduceIte] at hwin ⊢; exact hwin
              else
                simp only [h1, ↓reduceIte] at hwin ⊢
                cases pos with
                | form F v =>
                    dsimp only at hwin ⊢
                    rcases hwin with ⟨b, f, happ, hsub, hctx⟩
                    exact ⟨b, f, happ, ih (r₂ := m) _ (by omega) hsub, ih (r₂ := m) _ (by omega) hctx⟩
                | ctx C f =>
                    dsimp only at hwin ⊢
                    cases hsp : bussCtxSplit C with
                    | spineCut outer inner =>
                        rw [hsp] at hwin
                        rcases hwin with ⟨h₁, h₂, hcomp, ho, hi⟩
                        exact ⟨h₁, h₂, hcomp, ih (r₂ := m) _ (by omega) ho, ih (r₂ := m) _ (by omega) hi⟩
                    | gateCut outer inner side isAnd isLeft =>
                        rw [hsp] at hwin
                        rcases hwin with ⟨h₁, h₂, b, hcomp, ho, hi, hs⟩
                        exact ⟨h₁, h₂, b, hcomp, ih (r₂ := m) _ (by omega) ho,
                          ih (r₂ := m) _ (by omega) hi, ih (r₂ := m) _ (by omega) hs⟩
                    | heavySideCut outer inner sideCtx sideSub isAnd isLeft =>
                        rw [hsp] at hwin
                        rcases hwin with ⟨h₁, h₂, hS, bS, hcomp, ho, hi, hsc, hss⟩
                        exact ⟨h₁, h₂, hS, bS, hcomp, ih (r₂ := m) _ (by omega) ho,
                          ih (r₂ := m) _ (by omega) hi, ih (r₂ := m) _ (by omega) hsc,
                          ih (r₂ := m) _ (by omega) hss⟩

/-- **Soundness of Buss's Pebble Game (`bussGame_sound`):**
If Existential has a winning strategy within `r` rounds on `pos`, then `pos.Holds ρ`. -/
theorem bussGame_sound (ρ : Nat → Bool) :
    ∀ (r : Nat) (pos : BussPosition), BussGameWins ρ r pos → pos.Holds ρ
  | r, pos, hwin => by
      induction r generalizing pos with
      | zero =>
          unfold BussGameWins at hwin
          if h1 : pos.size ≤ 1 then
            simp only [h1, ↓reduceIte] at hwin
            exact (bussPosition_baseWins_iff_holds ρ pos h1).mp hwin
          else
            simp only [h1, ↓reduceIte] at hwin
      | succ k ih =>
          unfold BussGameWins at hwin
          if h1 : pos.size ≤ 1 then
            simp only [h1, ↓reduceIte] at hwin
            exact (bussPosition_baseWins_iff_holds ρ pos h1).mp hwin
          else
            simp only [h1, ↓reduceIte] at hwin
            cases pos with
            | form F v =>
                dsimp only at hwin
                have h2 : 2 ≤ F.size := by dsimp only [BussPosition.size] at h1; omega
                have hspec := bussCentroid_spec F h2
                rcases hwin with ⟨b, f, happ, hsub, hctx⟩
                have hb : bfvpEval ρ (bussCentroid F).2 = b := ih _ hsub
                have hf : ctxFn ρ (bussCentroid F).1 = f := ih _ hctx
                dsimp only [BussPosition.Holds]
                rw [← hspec.1, bfvpEval_plug, ← ctxFn_apply, hf, hb, happ]
            | ctx C f =>
                dsimp only at hwin
                have h2 : 2 ≤ C.size := by dsimp only [BussPosition.size] at h1; omega
                have hrec := (bussCtxSplit_spec C h2).1
                cases hsp : bussCtxSplit C with
                | spineCut outer inner =>
                    rw [hsp] at hwin hrec
                    dsimp only [CtxSplit.reconstruct] at hrec
                    rcases hwin with ⟨h₁, h₂, hcomp, ho, hi⟩
                    have h1' : ctxFn ρ outer = h₁ := ih _ ho
                    have h2' : ctxFn ρ inner = h₂ := ih _ hi
                    dsimp only [BussPosition.Holds]
                    rw [← hrec, ctxFn_comp, h1', h2', hcomp]
                | gateCut outer inner side isAnd isLeft =>
                    rw [hsp] at hwin hrec
                    dsimp only [CtxSplit.reconstruct] at hrec
                    rcases hwin with ⟨h₁, h₂, b, hcomp, ho, hi, hs⟩
                    have h1' : ctxFn ρ outer = h₁ := ih _ ho
                    have h2' : ctxFn ρ inner = h₂ := ih _ hi
                    have hb' : bfvpEval ρ side = b := ih _ hs
                    dsimp only [BussPosition.Holds]
                    rw [← hrec, ctxFn_comp, ctxFn_binCtxFrame, h1', h2', hb', hcomp]
                | heavySideCut outer inner sideCtx sideSub isAnd isLeft =>
                    rw [hsp] at hwin hrec
                    dsimp only [CtxSplit.reconstruct] at hrec
                    rcases hwin with ⟨h₁, h₂, hS, bS, hcomp, ho, hi, hsc, hss⟩
                    have h1' : ctxFn ρ outer = h₁ := ih _ ho
                    have h2' : ctxFn ρ inner = h₂ := ih _ hi
                    have hS' : ctxFn ρ sideCtx = hS := ih _ hsc
                    have hbS' : bfvpEval ρ sideSub = bS := ih _ hss
                    dsimp only [BussPosition.Holds]
                    rw [← hrec, ctxFn_comp, ctxFn_binCtxFrame, bfvpEval_plug, ← ctxFn_apply,
                      h1', h2', hS', hbS', hcomp]

/-- **Completeness of Buss's Pebble Game Under `bussCap` (`bussGame_complete_of_cap`):**
Whenever `pos.size - 1 ≤ bussCap r` and `pos.Holds ρ`, Existential has an explicit winning
strategy in `r` rounds. -/
theorem bussGame_complete_of_cap (ρ : Nat → Bool) :
    ∀ (r : Nat) (pos : BussPosition),
      pos.size - 1 ≤ bussCap r → pos.Holds ρ → BussGameWins ρ r pos
  | 0, pos, hcap, hholds => by
      dsimp only [bussCap] at hcap
      have h1 : pos.size ≤ 1 := by omega
      unfold BussGameWins
      simp only [h1, ↓reduceIte]
      exact (bussPosition_baseWins_iff_holds ρ pos h1).mpr hholds
  | r + 1, pos, hcap, hholds => by
      unfold BussGameWins
      if h1 : pos.size ≤ 1 then
        simp only [h1, ↓reduceIte]
        exact (bussPosition_baseWins_iff_holds ρ pos h1).mpr hholds
      else
        simp only [h1, ↓reduceIte]
        cases pos with
        | form F v =>
            have h2 : 2 ≤ F.size := by dsimp only [BussPosition.size] at h1; omega
            have hspec := bussCentroid_spec F h2
            dsimp only [BussPosition.size] at hcap
            dsimp only [BussPosition.Holds] at hholds
            refine ⟨bfvpEval ρ (bussCentroid F).2, ctxFn ρ (bussCentroid F).1, ?_, ?_, ?_⟩
            · rw [ctxFn_apply, ← bfvpEval_plug, hspec.1, hholds]
            · exact bussGame_complete_of_cap ρ r (.form (bussCentroid F).2 (bfvpEval ρ (bussCentroid F).2))
                (bussCap_step hcap hspec.2.2.2.2.2.2.2.2.1) rfl
            · exact bussGame_complete_of_cap ρ r (.ctx (bussCentroid F).1 (ctxFn ρ (bussCentroid F).1))
                (bussCap_step hcap hspec.2.2.2.2.2.2.2.2.2) rfl
        | ctx C f =>
            dsimp only
            have h2 : 2 ≤ C.size := by dsimp only [BussPosition.size] at h1; omega
            have hsp_spec := bussCtxSplit_spec C h2
            dsimp only [BussPosition.size] at hcap
            dsimp only [BussPosition.Holds] at hholds
            cases hsp : bussCtxSplit C with
            | spineCut outer inner =>
                rw [hsp] at hsp_spec
                rcases hsp_spec with ⟨hrec, _, _, ho_le, _, hi_le⟩
                dsimp only [CtxSplit.reconstruct] at hrec
                refine ⟨ctxFn ρ outer, ctxFn ρ inner, ?_, ?_, ?_⟩
                · rw [← ctxFn_comp, hrec, hholds]
                · exact bussGame_complete_of_cap ρ r (.ctx outer (ctxFn ρ outer))
                    (bussCap_step hcap (two_thirds_contract h2 ho_le).2) rfl
                · exact bussGame_complete_of_cap ρ r (.ctx inner (ctxFn ρ inner))
                    (bussCap_step hcap (two_thirds_contract h2 hi_le).2) rfl
            | gateCut outer inner side isAnd isLeft =>
                rw [hsp] at hsp_spec
                rcases hsp_spec with ⟨hrec, _, ho_le, hi_le, hs_le⟩
                dsimp only [CtxSplit.reconstruct] at hrec
                refine ⟨ctxFn ρ outer, ctxFn ρ inner, bfvpEval ρ side, ?_, ?_, ?_, ?_⟩
                · rw [← ctxFn_binCtxFrame ρ isAnd isLeft inner side, ← ctxFn_comp, hrec, hholds]
                · exact bussGame_complete_of_cap ρ r (.ctx outer (ctxFn ρ outer))
                    (bussCap_step hcap (two_thirds_contract h2 ho_le).2) rfl
                · exact bussGame_complete_of_cap ρ r (.ctx inner (ctxFn ρ inner))
                    (bussCap_step hcap (two_thirds_contract h2 hi_le).2) rfl
                · exact bussGame_complete_of_cap ρ r (.form side (bfvpEval ρ side))
                    (bussCap_step hcap (two_thirds_contract h2 hs_le).2) rfl
            | heavySideCut outer inner sideCtx sideSub isAnd isLeft =>
                rw [hsp] at hsp_spec
                rcases hsp_spec with ⟨hrec, _, ho_le, hi_le, _, hsc_le, _, hss_le⟩
                dsimp only [CtxSplit.reconstruct] at hrec
                refine ⟨ctxFn ρ outer, ctxFn ρ inner, ctxFn ρ sideCtx, bfvpEval ρ sideSub, ?_, ?_, ?_, ?_, ?_⟩
                · rw [ctxFn_apply, ← bfvpEval_plug, ← ctxFn_binCtxFrame ρ isAnd isLeft inner _,
                    ← ctxFn_comp, hrec, hholds]
                · exact bussGame_complete_of_cap ρ r (.ctx outer (ctxFn ρ outer))
                    (bussCap_step hcap (two_thirds_contract h2 ho_le).2) rfl
                · exact bussGame_complete_of_cap ρ r (.ctx inner (ctxFn ρ inner))
                    (bussCap_step hcap (two_thirds_contract h2 hi_le).2) rfl
                · exact bussGame_complete_of_cap ρ r (.ctx sideCtx (ctxFn ρ sideCtx))
                    (bussCap_step hcap (two_thirds_contract h2 hsc_le).2) rfl
                · exact bussGame_complete_of_cap ρ r (.form sideSub (bfvpEval ρ sideSub))
                    (bussCap_step hcap (two_thirds_contract h2 hss_le).2) rfl

/-- **Tight `2 * log₂ |F| + 2` Correctness of Buss's Pebble Game (`bussGame_correct_tight`):**
For every formula `F`, assignment `ρ`, and target `v`, Existential wins in `2 * Nat.log2 F.size + 2`
rounds iff `bfvpEval ρ F = v`. -/
theorem bussGame_correct_tight (ρ : Nat → Bool) (F : BoolFormula) (v : Bool) :
    BussGameWins ρ (2 * Nat.log2 F.size + 2) (.form F v) ↔ bfvpEval ρ F = v :=
  ⟨bussGame_sound ρ _ (.form F v),
   bussGame_complete_of_cap ρ _ (.form F v) (size_sub_one_le_bussCap F.size)⟩

/-- **Buss (1987) Alternating Pebble-Game Correctness (`bussGame_correct`):**
Existential wins `(F, v)` within `3 * Nat.log2 F.size + 4` rounds iff `bfvpEval ρ F = v`. -/
theorem bussGame_correct (ρ : Nat → Bool) (F : BoolFormula) (v : Bool) :
    BussGameWins ρ (3 * Nat.log2 F.size + 4) (.form F v) ↔ bfvpEval ρ F = v :=
  ⟨bussGame_sound ρ _ (.form F v),
   fun h => bussGame_mono ρ (.form F v) (by omega) ((bussGame_correct_tight ρ F v).mpr h)⟩

/-! ### 2.1: Explicit `AltTree` Compilation (`bussEvalGame`) & `buss_bfvp_in_alogtime` -/

/-- Binary existential choice over `Bool` (`timeDepth + 1`). -/
def altTreeExBool (f : Bool → AltTree) : AltTree :=
  .ex (f false) (f true)

/-- Balanced 4-way existential choice over `UnaryBoolFn` (`timeDepth + 2`). -/
def altTreeExUnary (f : UnaryBoolFn → AltTree) : AltTree :=
  .ex (.ex (f ⟨false, false⟩) (f ⟨false, true⟩))
      (.ex (f ⟨true, false⟩) (f ⟨true, true⟩))

/-- Balanced 3-way universal branch (`timeDepth + 2`). -/
def altTreeAll3 (a b c : AltTree) : AltTree :=
  .all a (.all b c)

/-- Balanced 4-way universal branch (`timeDepth + 2`). -/
def altTreeAll4 (a b c d : AltTree) : AltTree :=
  .all (.all a b) (.all c d)

/-- Exact acceptance law for `altTreeExBool`. -/
theorem alogtimeAcc_altTreeExBool (f : Bool → AltTree) (x : Word) :
    AlogtimeAcc (altTreeExBool f) x ↔ ∃ b : Bool, AlogtimeAcc (f b) x := by
  constructor
  · intro h; cases h with
    | exLeft hl => exact ⟨false, hl⟩
    | exRight hr => exact ⟨true, hr⟩
  · rintro ⟨b, hb⟩; cases b with
    | false => exact .exLeft hb
    | true => exact .exRight hb

/-- Exact acceptance law for `altTreeExUnary`. -/
theorem alogtimeAcc_altTreeExUnary (f : UnaryBoolFn → AltTree) (x : Word) :
    AlogtimeAcc (altTreeExUnary f) x ↔ ∃ u : UnaryBoolFn, AlogtimeAcc (f u) x := by
  constructor
  · intro h; cases h with
    | exLeft hl => cases hl with
      | exLeft h00 => exact ⟨⟨false, false⟩, h00⟩
      | exRight h01 => exact ⟨⟨false, true⟩, h01⟩
    | exRight hr => cases hr with
      | exLeft h10 => exact ⟨⟨true, false⟩, h10⟩
      | exRight h11 => exact ⟨⟨true, true⟩, h11⟩
  · rintro ⟨⟨a, b⟩, hab⟩
    cases a <;> cases b
    · exact .exLeft (.exLeft hab)
    · exact .exLeft (.exRight hab)
    · exact .exRight (.exLeft hab)
    · exact .exRight (.exRight hab)

/-- Exact acceptance law for `altTreeAll3`. -/
theorem alogtimeAcc_altTreeAll3 (a b c : AltTree) (x : Word) :
    AlogtimeAcc (altTreeAll3 a b c) x ↔ AlogtimeAcc a x ∧ AlogtimeAcc b x ∧ AlogtimeAcc c x := by
  constructor
  · intro h; cases h with
    | all ha hbc => cases hbc with
      | all hb hc => exact ⟨ha, hb, hc⟩
  · rintro ⟨ha, hb, hc⟩; exact .all ha (.all hb hc)

/-- Exact acceptance law for `altTreeAll4`. -/
theorem alogtimeAcc_altTreeAll4 (a b c d : AltTree) (x : Word) :
    AlogtimeAcc (altTreeAll4 a b c d) x ↔
      AlogtimeAcc a x ∧ AlogtimeAcc b x ∧ AlogtimeAcc c x ∧ AlogtimeAcc d x := by
  constructor
  · intro h; cases h with
    | all hab hcd => cases hab with
      | all ha hb => cases hcd with
        | all hc hd => exact ⟨ha, hb, hc, hd⟩
  · rintro ⟨ha, hb, hc, hd⟩; exact .all (.all ha hb) (.all hc hd)

/-- Depth bound for `altTreeExBool`. -/
theorem timeDepth_altTreeExBool_le (f : Bool → AltTree) (D : Nat)
    (h : ∀ b : Bool, (f b).timeDepth ≤ D) : (altTreeExBool f).timeDepth ≤ D + 1 := by
  have h0 := h false; have h1 := h true
  dsimp only [altTreeExBool, AltTree.timeDepth]; omega

/-- Depth bound for `altTreeExUnary`. -/
theorem timeDepth_altTreeExUnary_le (f : UnaryBoolFn → AltTree) (D : Nat)
    (h : ∀ u : UnaryBoolFn, (f u).timeDepth ≤ D) : (altTreeExUnary f).timeDepth ≤ D + 2 := by
  have h00 := h ⟨false, false⟩; have h01 := h ⟨false, true⟩
  have h10 := h ⟨true, false⟩; have h11 := h ⟨true, true⟩
  dsimp only [altTreeExUnary, AltTree.timeDepth]; omega

/-- Validity preservation for `altTreeExBool`. -/
theorem valid_altTreeExBool (n : Nat) (f : Bool → AltTree)
    (h : ∀ b : Bool, (f b).valid n = true) : (altTreeExBool f).valid n = true := by
  dsimp only [altTreeExBool, AltTree.valid]
  rw [h false, h true]; rfl

/-- Validity preservation for `altTreeExUnary`. -/
theorem valid_altTreeExUnary (n : Nat) (f : UnaryBoolFn → AltTree)
    (h : ∀ u : UnaryBoolFn, (f u).valid n = true) : (altTreeExUnary f).valid n = true := by
  dsimp only [altTreeExUnary, AltTree.valid]
  rw [h ⟨false, false⟩, h ⟨false, true⟩, h ⟨true, false⟩, h ⟨true, true⟩]; rfl

/-- Base-case `AltTree` leaf for a position of size `≤ 1`. -/
def bussBaseTree : BussPosition → AltTree
  | .form (.const b) v => if b == v then .accept else .reject
  | .form (.var idx) v => .readBit idx v
  | .ctx .hole f => if f == UnaryBoolFn.id then .accept else .reject
  | .ctx (.not .hole) f => if f == UnaryBoolFn.neg then .accept else .reject
  | _ => .reject

/-- Exact acceptance equivalence for `bussBaseTree`. -/
theorem alogtimeAcc_bussBaseTree_iff (pos : BussPosition) (x : Word) :
    AlogtimeAcc (bussBaseTree pos) x ↔ pos.BaseWins (lookup x) := by
  cases pos with
  | form F v =>
      cases F with
      | const b =>
          dsimp only [bussBaseTree, BussPosition.BaseWins]
          cases b <;> cases v
          · exact ⟨fun _ => rfl, fun _ => .accept x⟩
          · exact ⟨fun h => (by cases h), fun h => (by cases h)⟩
          · exact ⟨fun h => (by cases h), fun h => (by cases h)⟩
          · exact ⟨fun _ => rfl, fun _ => .accept x⟩
      | var idx =>
          dsimp only [bussBaseTree, BussPosition.BaseWins]
          exact ⟨fun h => (by cases h with | readBit heq => exact heq), fun h => .readBit h⟩
      | not _ | and _ _ | or _ _ =>
          dsimp only [bussBaseTree, BussPosition.BaseWins]
          exact ⟨fun h => (by cases h), False.elim⟩
  | ctx C f =>
      cases C with
      | hole =>
          dsimp only [bussBaseTree, BussPosition.BaseWins]
          if h : f = UnaryBoolFn.id then
            subst h; simp only [beq_self_eq_true, ↓reduceIte]
            exact ⟨fun _ => trivial, fun _ => .accept x⟩
          else
            have hne : (f == UnaryBoolFn.id) = false := beq_false_of_ne h
            rw [hne]; simp only [Bool.false_eq_true, ↓reduceIte]
            exact ⟨fun ha => (by cases ha), fun heq => False.elim (h heq)⟩
      | not c =>
          cases c with
          | hole =>
              dsimp only [bussBaseTree, BussPosition.BaseWins]
              if h : f = UnaryBoolFn.neg then
                subst h; simp only [beq_self_eq_true, ↓reduceIte]
                exact ⟨fun _ => trivial, fun _ => .accept x⟩
              else
                have hne : (f == UnaryBoolFn.neg) = false := beq_false_of_ne h
                rw [hne]; simp only [Bool.false_eq_true, ↓reduceIte]
                exact ⟨fun ha => (by cases ha), fun heq => False.elim (h heq)⟩
          | not _ | andL _ _ | andR _ _ | orL _ _ | orR _ _ =>
              dsimp only [bussBaseTree, BussPosition.BaseWins]
              exact ⟨fun h => (by cases h), False.elim⟩
      | andL _ _ | andR _ _ | orL _ _ | orR _ _ =>
          dsimp only [bussBaseTree, BussPosition.BaseWins]
          exact ⟨fun h => (by cases h), False.elim⟩

/-- `bussBaseTree` always has `timeDepth = 0`. -/
theorem timeDepth_bussBaseTree (pos : BussPosition) : (bussBaseTree pos).timeDepth = 0 := by
  cases pos with
  | form F v =>
      cases F with
      | const b => cases b <;> cases v <;> rfl
      | var _ => rfl
      | not _ | and _ _ | or _ _ => rfl
  | ctx C f =>
      cases C with
      | hole => dsimp only [bussBaseTree]; cases f == UnaryBoolFn.id <;> rfl
      | not c =>
          cases c with
          | hole => dsimp only [bussBaseTree]; cases f == UnaryBoolFn.neg <;> rfl
          | not _ | andL _ _ | andR _ _ | orL _ _ | orR _ _ => rfl
      | andL _ _ | andR _ _ | orL _ _ | orR _ _ => rfl

/-- `bussBaseTree` preserves input-variable validity. -/
theorem valid_bussBaseTree (n : Nat) (pos : BussPosition) (hv : pos.valid n = true) :
    (bussBaseTree pos).valid n = true := by
  cases pos with
  | form F v =>
      cases F with
      | const b => cases b <;> cases v <;> rfl
      | var idx => exact hv
      | not _ | and _ _ | or _ _ => rfl
  | ctx C f =>
      cases C with
      | hole => dsimp only [bussBaseTree]; cases f == UnaryBoolFn.id <;> rfl
      | not c =>
          cases c with
          | hole => dsimp only [bussBaseTree]; cases f == UnaryBoolFn.neg <;> rfl
          | not _ | andL _ _ | andR _ _ | orL _ _ | orR _ _ => rfl
      | andL _ _ | andR _ _ | orL _ _ | orR _ _ => rfl

/-- Explicit `AltTree` compiler for `r` rounds of Buss's alternating pebble game on `pos`. -/
def bussEvalPosTree : Nat → BussPosition → AltTree
  | r, pos =>
      if pos.size ≤ 1 then
        bussBaseTree pos
      else
        match r with
        | 0 => .reject
        | r' + 1 =>
            match pos with
            | .form F v =>
                let res := bussCentroid F
                altTreeExBool fun b =>
                  altTreeExUnary fun f =>
                    if f.apply b == v then
                      .all (bussEvalPosTree r' (.form res.2 b))
                           (bussEvalPosTree r' (.ctx res.1 f))
                    else .reject
            | .ctx C f =>
                match bussCtxSplit C with
                | .spineCut outer inner =>
                    altTreeExUnary fun h₁ =>
                      altTreeExUnary fun h₂ =>
                        if h₁.comp h₂ == f then
                          .all (bussEvalPosTree r' (.ctx outer h₁))
                               (bussEvalPosTree r' (.ctx inner h₂))
                        else .reject
                | .gateCut outer inner side isAnd _ =>
                    altTreeExUnary fun h₁ =>
                      altTreeExUnary fun h₂ =>
                        altTreeExBool fun b =>
                          if h₁.comp ((UnaryBoolFn.binWith isAnd b).comp h₂) == f then
                            altTreeAll3
                              (bussEvalPosTree r' (.ctx outer h₁))
                              (bussEvalPosTree r' (.ctx inner h₂))
                              (bussEvalPosTree r' (.form side b))
                          else .reject
                | .heavySideCut outer inner sideCtx sideSub isAnd _ =>
                    altTreeExUnary fun h₁ =>
                      altTreeExUnary fun h₂ =>
                        altTreeExUnary fun hS =>
                          altTreeExBool fun bS =>
                            if h₁.comp ((UnaryBoolFn.binWith isAnd (hS.apply bS)).comp h₂) == f then
                              altTreeAll4
                                (bussEvalPosTree r' (.ctx outer h₁))
                                (bussEvalPosTree r' (.ctx inner h₂))
                                (bussEvalPosTree r' (.ctx sideCtx hS))
                                (bussEvalPosTree r' (.form sideSub bS))
                            else .reject

/-- Exact acceptance equivalence between `bussEvalPosTree` and `BussGameWins`. -/
theorem alogtimeAcc_bussEvalPosTree_iff (x : Word) :
    ∀ (r : Nat) (pos : BussPosition),
      AlogtimeAcc (bussEvalPosTree r pos) x ↔ BussGameWins (lookup x) r pos
  | 0, pos => by
      unfold bussEvalPosTree BussGameWins
      if h1 : pos.size ≤ 1 then
        simp only [h1, ↓reduceIte]
        exact alogtimeAcc_bussBaseTree_iff pos x
      else
        simp only [h1, ↓reduceIte]
        exact ⟨fun h => (by cases h), False.elim⟩
  | r + 1, pos => by
      unfold bussEvalPosTree BussGameWins
      if h1 : pos.size ≤ 1 then
        simp only [h1, ↓reduceIte]
        exact alogtimeAcc_bussBaseTree_iff pos x
      else
        simp only [h1, ↓reduceIte]
        cases pos with
        | form F v =>
            rw [alogtimeAcc_altTreeExBool]
            constructor
            · rintro ⟨b, hb⟩
              rw [alogtimeAcc_altTreeExUnary] at hb
              rcases hb with ⟨f, hf⟩
              if heq : f.apply b = v then
                rw [heq, beq_self_eq_true] at hf; simp only [↓reduceIte] at hf
                cases hf with
                | all hsub hctx =>
                    exact ⟨b, f, heq,
                      (alogtimeAcc_bussEvalPosTree_iff x r _).mp hsub,
                      (alogtimeAcc_bussEvalPosTree_iff x r _).mp hctx⟩
              else
                have hne : (f.apply b == v) = false := beq_false_of_ne heq
                rw [hne] at hf; simp only [Bool.false_eq_true, ↓reduceIte] at hf
                cases hf
            · rintro ⟨b, f, heq, hsub, hctx⟩
              refine ⟨b, (alogtimeAcc_altTreeExUnary _ x).mpr ⟨f, ?_⟩⟩
              rw [heq, beq_self_eq_true]; simp only [↓reduceIte]
              exact .all ((alogtimeAcc_bussEvalPosTree_iff x r _).mpr hsub)
                         ((alogtimeAcc_bussEvalPosTree_iff x r _).mpr hctx)
        | ctx C f =>
            dsimp only
            cases hsp : bussCtxSplit C with
            | spineCut outer inner =>
                rw [alogtimeAcc_altTreeExUnary]
                constructor
                · rintro ⟨h₁, h1p⟩
                  rw [alogtimeAcc_altTreeExUnary] at h1p
                  rcases h1p with ⟨h₂, h2p⟩
                  if heq : h₁.comp h₂ = f then
                    rw [heq, beq_self_eq_true] at h2p; simp only [↓reduceIte] at h2p
                    cases h2p with
                    | all ho hi =>
                        exact ⟨h₁, h₂, heq,
                          (alogtimeAcc_bussEvalPosTree_iff x r _).mp ho,
                          (alogtimeAcc_bussEvalPosTree_iff x r _).mp hi⟩
                  else
                    have hne : (h₁.comp h₂ == f) = false := beq_false_of_ne heq
                    rw [hne] at h2p; simp only [Bool.false_eq_true, ↓reduceIte] at h2p
                    cases h2p
                · rintro ⟨h₁, h₂, heq, ho, hi⟩
                  refine ⟨h₁, (alogtimeAcc_altTreeExUnary _ x).mpr ⟨h₂, ?_⟩⟩
                  rw [heq, beq_self_eq_true]; simp only [↓reduceIte]
                  exact .all ((alogtimeAcc_bussEvalPosTree_iff x r _).mpr ho)
                             ((alogtimeAcc_bussEvalPosTree_iff x r _).mpr hi)
            | gateCut outer inner side isAnd isLeft =>
                rw [alogtimeAcc_altTreeExUnary]
                constructor
                · rintro ⟨h₁, h1p⟩
                  rw [alogtimeAcc_altTreeExUnary] at h1p
                  rcases h1p with ⟨h₂, h2p⟩
                  rw [alogtimeAcc_altTreeExBool] at h2p
                  rcases h2p with ⟨b, hbp⟩
                  if heq : h₁.comp ((UnaryBoolFn.binWith isAnd b).comp h₂) = f then
                    rw [heq, beq_self_eq_true] at hbp; simp only [↓reduceIte] at hbp
                    rcases (alogtimeAcc_altTreeAll3 _ _ _ x).mp hbp with ⟨ho, hi, hs⟩
                    exact ⟨h₁, h₂, b, heq,
                      (alogtimeAcc_bussEvalPosTree_iff x r _).mp ho,
                      (alogtimeAcc_bussEvalPosTree_iff x r _).mp hi,
                      (alogtimeAcc_bussEvalPosTree_iff x r _).mp hs⟩
                  else
                    have hne : (h₁.comp ((UnaryBoolFn.binWith isAnd b).comp h₂) == f) = false :=
                      beq_false_of_ne heq
                    rw [hne] at hbp; simp only [Bool.false_eq_true, ↓reduceIte] at hbp
                    cases hbp
                · rintro ⟨h₁, h₂, b, heq, ho, hi, hs⟩
                  refine ⟨h₁, (alogtimeAcc_altTreeExUnary _ x).mpr
                    ⟨h₂, (alogtimeAcc_altTreeExBool _ x).mpr ⟨b, ?_⟩⟩⟩
                  rw [heq, beq_self_eq_true]; simp only [↓reduceIte]
                  exact (alogtimeAcc_altTreeAll3 _ _ _ x).mpr
                    ⟨(alogtimeAcc_bussEvalPosTree_iff x r _).mpr ho,
                     (alogtimeAcc_bussEvalPosTree_iff x r _).mpr hi,
                     (alogtimeAcc_bussEvalPosTree_iff x r _).mpr hs⟩
            | heavySideCut outer inner sideCtx sideSub isAnd isLeft =>
                rw [alogtimeAcc_altTreeExUnary]
                constructor
                · rintro ⟨h₁, h1p⟩
                  rw [alogtimeAcc_altTreeExUnary] at h1p
                  rcases h1p with ⟨h₂, h2p⟩
                  rw [alogtimeAcc_altTreeExUnary] at h2p
                  rcases h2p with ⟨hS, hSp⟩
                  rw [alogtimeAcc_altTreeExBool] at hSp
                  rcases hSp with ⟨bS, hbSp⟩
                  if heq : h₁.comp ((UnaryBoolFn.binWith isAnd (hS.apply bS)).comp h₂) = f then
                    rw [heq, beq_self_eq_true] at hbSp; simp only [↓reduceIte] at hbSp
                    rcases (alogtimeAcc_altTreeAll4 _ _ _ _ x).mp hbSp with ⟨ho, hi, hsc, hss⟩
                    exact ⟨h₁, h₂, hS, bS, heq,
                      (alogtimeAcc_bussEvalPosTree_iff x r _).mp ho,
                      (alogtimeAcc_bussEvalPosTree_iff x r _).mp hi,
                      (alogtimeAcc_bussEvalPosTree_iff x r _).mp hsc,
                      (alogtimeAcc_bussEvalPosTree_iff x r _).mp hss⟩
                  else
                    have hne : (h₁.comp ((UnaryBoolFn.binWith isAnd (hS.apply bS)).comp h₂) == f) = false :=
                      beq_false_of_ne heq
                    rw [hne] at hbSp; simp only [Bool.false_eq_true, ↓reduceIte] at hbSp
                    cases hbSp
                · rintro ⟨h₁, h₂, hS, bS, heq, ho, hi, hsc, hss⟩
                  refine ⟨h₁, (alogtimeAcc_altTreeExUnary _ x).mpr
                    ⟨h₂, (alogtimeAcc_altTreeExUnary _ x).mpr
                      ⟨hS, (alogtimeAcc_altTreeExBool _ x).mpr ⟨bS, ?_⟩⟩⟩⟩
                  rw [heq, beq_self_eq_true]; simp only [↓reduceIte]
                  exact (alogtimeAcc_altTreeAll4 _ _ _ _ x).mpr
                    ⟨(alogtimeAcc_bussEvalPosTree_iff x r _).mpr ho,
                     (alogtimeAcc_bussEvalPosTree_iff x r _).mpr hi,
                     (alogtimeAcc_bussEvalPosTree_iff x r _).mpr hsc,
                     (alogtimeAcc_bussEvalPosTree_iff x r _).mpr hss⟩

/-- Exact alternating time-depth bound: `(bussEvalPosTree r pos).timeDepth ≤ 9 * r`. -/
theorem timeDepth_bussEvalPosTree_le :
    ∀ (r : Nat) (pos : BussPosition), (bussEvalPosTree r pos).timeDepth ≤ 9 * r
  | 0, pos => by
      unfold bussEvalPosTree
      if h1 : pos.size ≤ 1 then
        simp only [h1, ↓reduceIte, timeDepth_bussBaseTree]; exact Nat.le_refl 0
      else
        simp only [h1, ↓reduceIte]; exact Nat.le_refl 0
  | r + 1, pos => by
      unfold bussEvalPosTree
      if h1 : pos.size ≤ 1 then
        simp only [h1, ↓reduceIte, timeDepth_bussBaseTree]; exact Nat.zero_le _
      else
        simp only [h1, ↓reduceIte]
        cases pos with
        | form F v =>
            dsimp only
            exact Nat.le_trans (timeDepth_altTreeExBool_le _ (9 * r + 3) fun b =>
              timeDepth_altTreeExUnary_le _ (9 * r + 1) fun f => by
                if hcond : (f.apply b == v) = true then
                  simp only [hcond, ↓reduceIte, AltTree.timeDepth]
                  have h1' := timeDepth_bussEvalPosTree_le r (.form (bussCentroid F).2 b)
                  have h2' := timeDepth_bussEvalPosTree_le r (.ctx (bussCentroid F).1 f)
                  omega
                else
                  simp only [hcond]; exact Nat.zero_le _) (by omega)
        | ctx C f =>
            dsimp only
            cases bussCtxSplit C with
            | spineCut outer inner =>
                dsimp only
                exact Nat.le_trans (timeDepth_altTreeExUnary_le _ (9 * r + 3) fun h₁ =>
                  timeDepth_altTreeExUnary_le _ (9 * r + 1) fun h₂ => by
                    if hcond : (h₁.comp h₂ == f) = true then
                      simp only [hcond, ↓reduceIte, AltTree.timeDepth]
                      have ho := timeDepth_bussEvalPosTree_le r (.ctx outer h₁)
                      have hi := timeDepth_bussEvalPosTree_le r (.ctx inner h₂)
                      omega
                    else
                      simp only [hcond]; exact Nat.zero_le _) (by omega)
            | gateCut outer inner side isAnd _ =>
                dsimp only
                exact Nat.le_trans (timeDepth_altTreeExUnary_le _ (9 * r + 5) fun h₁ =>
                  timeDepth_altTreeExUnary_le _ (9 * r + 3) fun h₂ =>
                    timeDepth_altTreeExBool_le _ (9 * r + 2) fun b => by
                      if hcond : (h₁.comp ((UnaryBoolFn.binWith isAnd b).comp h₂) == f) = true then
                        simp only [hcond, ↓reduceIte, altTreeAll3, AltTree.timeDepth]
                        have ho := timeDepth_bussEvalPosTree_le r (.ctx outer h₁)
                        have hi := timeDepth_bussEvalPosTree_le r (.ctx inner h₂)
                        have hs := timeDepth_bussEvalPosTree_le r (.form side b)
                        omega
                      else
                        simp only [hcond]; exact Nat.zero_le _) (by omega)
            | heavySideCut outer inner sideCtx sideSub isAnd _ =>
                dsimp only
                exact Nat.le_trans (timeDepth_altTreeExUnary_le _ (9 * r + 7) fun h₁ =>
                  timeDepth_altTreeExUnary_le _ (9 * r + 5) fun h₂ =>
                    timeDepth_altTreeExUnary_le _ (9 * r + 3) fun hS =>
                      timeDepth_altTreeExBool_le _ (9 * r + 2) fun bS => by
                        if hcond : (h₁.comp ((UnaryBoolFn.binWith isAnd (hS.apply bS)).comp h₂) == f) = true then
                          simp only [hcond, ↓reduceIte, altTreeAll4, AltTree.timeDepth]
                          have ho := timeDepth_bussEvalPosTree_le r (.ctx outer h₁)
                          have hi := timeDepth_bussEvalPosTree_le r (.ctx inner h₂)
                          have hsc := timeDepth_bussEvalPosTree_le r (.ctx sideCtx hS)
                          have hss := timeDepth_bussEvalPosTree_le r (.form sideSub bS)
                          omega
                        else
                          simp only [hcond]; exact Nat.zero_le _) (by omega)

/-- `bussEvalPosTree` preserves input-variable validity (`valid n = true`). -/
theorem valid_bussEvalPosTree (n : Nat) :
    ∀ (r : Nat) (pos : BussPosition), pos.valid n = true → (bussEvalPosTree r pos).valid n = true
  | 0, pos, hv => by
      unfold bussEvalPosTree
      if h1 : pos.size ≤ 1 then
        simp only [h1, ↓reduceIte]; exact valid_bussBaseTree n pos hv
      else
        simp only [h1, ↓reduceIte]; rfl
  | r + 1, pos, hv => by
      unfold bussEvalPosTree
      if h1 : pos.size ≤ 1 then
        simp only [h1, ↓reduceIte]; exact valid_bussBaseTree n pos hv
      else
        simp only [h1, ↓reduceIte]
        cases pos with
        | form F v =>
            dsimp only
            have h2 : 2 ≤ F.size := by dsimp only [BussPosition.size] at h1; omega
            have hplug := (bussCentroid_spec F h2).1
            dsimp only [BussPosition.valid] at hv
            rw [← hplug, FormulaCtx.valid_plug, Bool.and_eq_true] at hv
            refine valid_altTreeExBool n _ fun b => valid_altTreeExUnary n _ fun f => ?_
            if hcond : (f.apply b == v) = true then
              simp only [hcond, ↓reduceIte, AltTree.valid]
              rw [valid_bussEvalPosTree n r (.form (bussCentroid F).2 b) hv.2,
                  valid_bussEvalPosTree n r (.ctx (bussCentroid F).1 f) hv.1]; rfl
            else
              simp only [hcond]; rfl
        | ctx C f =>
            dsimp only
            have h2 : 2 ≤ C.size := by dsimp only [BussPosition.size] at h1; omega
            have hrec := (bussCtxSplit_spec C h2).1
            dsimp only [BussPosition.valid] at hv
            cases hsp : bussCtxSplit C with
            | spineCut outer inner =>
                rw [hsp] at hrec; dsimp only [CtxSplit.reconstruct] at hrec
                rw [← hrec, FormulaCtx.valid_comp, Bool.and_eq_true] at hv
                refine valid_altTreeExUnary n _ fun h₁ => valid_altTreeExUnary n _ fun h₂ => ?_
                if hcond : (h₁.comp h₂ == f) = true then
                  simp only [hcond, ↓reduceIte, AltTree.valid]
                  rw [valid_bussEvalPosTree n r (.ctx outer h₁) hv.1,
                      valid_bussEvalPosTree n r (.ctx inner h₂) hv.2]; rfl
                else
                  simp only [hcond]; rfl
            | gateCut outer inner side isAnd isLeft =>
                rw [hsp] at hrec; dsimp only [CtxSplit.reconstruct] at hrec
                rw [← hrec, FormulaCtx.valid_comp, binCtxFrame_valid,
                  Bool.and_eq_true, Bool.and_eq_true] at hv
                refine valid_altTreeExUnary n _ fun h₁ => valid_altTreeExUnary n _ fun h₂ =>
                  valid_altTreeExBool n _ fun b => ?_
                if hcond : (h₁.comp ((UnaryBoolFn.binWith isAnd b).comp h₂) == f) = true then
                  simp only [hcond, ↓reduceIte, altTreeAll3, AltTree.valid]
                  rw [valid_bussEvalPosTree n r (.ctx outer h₁) hv.1,
                      valid_bussEvalPosTree n r (.ctx inner h₂) hv.2.1,
                      valid_bussEvalPosTree n r (.form side b) hv.2.2]; rfl
                else
                  simp only [hcond]; rfl
            | heavySideCut outer inner sideCtx sideSub isAnd isLeft =>
                rw [hsp] at hrec; dsimp only [CtxSplit.reconstruct] at hrec
                rw [← hrec, FormulaCtx.valid_comp, binCtxFrame_valid, FormulaCtx.valid_plug,
                  Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at hv
                refine valid_altTreeExUnary n _ fun h₁ => valid_altTreeExUnary n _ fun h₂ =>
                  valid_altTreeExUnary n _ fun hS => valid_altTreeExBool n _ fun bS => ?_
                if hcond : (h₁.comp ((UnaryBoolFn.binWith isAnd (hS.apply bS)).comp h₂) == f) = true then
                  simp only [hcond, ↓reduceIte, altTreeAll4, AltTree.valid]
                  rw [valid_bussEvalPosTree n r (.ctx outer h₁) hv.1,
                      valid_bussEvalPosTree n r (.ctx inner h₂) hv.2.1,
                      valid_bussEvalPosTree n r (.ctx sideCtx hS) hv.2.2.1,
                      valid_bussEvalPosTree n r (.form sideSub bS) hv.2.2.2]; rfl
                else
                  simp only [hcond]; rfl

/-- Explicit `O(log |F|)`-depth alternating evaluation game `AltTree` for any arbitrary
(even completely unbalanced depth-`|F|`) Boolean formula `F`. -/
def bussEvalGame (F : BoolFormula) : AltTree :=
  bussEvalPosTree (2 * Nat.log2 F.size + 2) (.form F true)

/-- Exact acceptance equivalence of `bussEvalGame`. -/
theorem alogtimeAcc_bussEvalGame_iff (F : BoolFormula) (x : Word) :
    AlogtimeAcc (bussEvalGame F) x ↔ bfvpEvalWord x F = true :=
  (alogtimeAcc_bussEvalPosTree_iff x _ _).trans (bussGame_correct_tight (lookup x) F true)

/-- Exact Boolean evaluation equality for `bussEvalGame`. -/
theorem eval_bussEvalGame (F : BoolFormula) (x : Word) :
    (bussEvalGame F).eval x = bfvpEvalWord x F := by
  have hiff := (alogtimeAcc_iff_eval (bussEvalGame F) x).symm.trans (alogtimeAcc_bussEvalGame_iff F x)
  cases h1 : (bussEvalGame F).eval x <;> cases h2 : bfvpEvalWord x F
  · rfl
  · exact absurd (hiff.mpr h2) (by rw [h1]; intro h; cases h)
  · exact absurd (hiff.mp h1) (by rw [h2]; intro h; cases h)
  · rfl

/-- Exact logarithmic alternating time-depth bound for `bussEvalGame`. -/
theorem timeDepth_bussEvalGame_le (F : BoolFormula) :
    (bussEvalGame F).timeDepth ≤ 18 * Nat.log2 F.size + 18 := by
  dsimp only [bussEvalGame]
  have h := timeDepth_bussEvalPosTree_le (2 * Nat.log2 F.size + 2) (.form F true)
  omega

/-- `bussEvalGame` preserves input-variable well-formedness. -/
theorem valid_bussEvalGame {n : Nat} {F : BoolFormula} (hv : F.valid n = true) :
    (bussEvalGame F).valid n = true :=
  valid_bussEvalPosTree n _ (.form F true) hv

/-- Logarithmic bound for a polynomial `A * (n + 2) ^ k`:
`Nat.log2 (A * (n + 2) ^ k) ≤ k * Nat.log2 (n + 2) + (Nat.log2 A + k + 1)`. -/
theorem nat_log2_poly_le (A k n : Nat) :
    Nat.log2 (A * (n + 2) ^ k) ≤ k * Nat.log2 (n + 2) + (Nat.log2 A + k + 1) := by
  if hA : A = 0 then
    subst hA; simp only [Nat.zero_mul, Nat.log2_zero]; exact Nat.zero_le _
  else
    have hA_lt : A < 2 ^ (Nat.log2 A + 1) := (Nat.log2_lt hA).mp (Nat.lt_succ_self _)
    have hn_lt : n + 2 < 2 ^ (Nat.log2 (n + 2) + 1) :=
      (Nat.log2_lt (by omega)).mp (Nat.lt_succ_self _)
    have hpow_lt : (n + 2) ^ k ≤ (2 ^ (Nat.log2 (n + 2) + 1)) ^ k :=
      Nat.pow_le_pow_left (Nat.le_of_lt hn_lt) k
    have hprod_lt : A * (n + 2) ^ k < 2 ^ (k * Nat.log2 (n + 2) + (Nat.log2 A + k + 1)) := by
      have hpos : 0 < (2 ^ (Nat.log2 (n + 2) + 1)) ^ k := Nat.pow_pos (Nat.pow_pos (by omega))
      have hexp : 2 ^ (Nat.log2 A + 1) * (2 ^ (Nat.log2 (n + 2) + 1)) ^ k =
          2 ^ (k * Nat.log2 (n + 2) + (Nat.log2 A + k + 1)) := by
        rw [← Nat.pow_mul, ← Nat.pow_add]
        congr 1
        rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (Nat.log2 (n + 2)) k]
        omega
      calc A * (n + 2) ^ k
          ≤ A * (2 ^ (Nat.log2 (n + 2) + 1)) ^ k := Nat.mul_le_mul_left A hpow_lt
        _ < 2 ^ (Nat.log2 A + 1) * (2 ^ (Nat.log2 (n + 2) + 1)) ^ k :=
            Nat.mul_lt_mul_of_pos_right hA_lt hpos
        _ = 2 ^ (k * Nat.log2 (n + 2) + (Nat.log2 A + k + 1)) := hexp
    have hne : A * (n + 2) ^ k ≠ 0 :=
      Nat.ne_of_gt (Nat.mul_pos (by omega) (Nat.pow_pos (by omega)))
    have hlt := (Nat.log2_lt hne).mpr hprod_lt
    omega

/-- **Buss (STOC 1987) Unbalanced Formula Evaluation in `ALOGTIME` (`buss_bfvp_in_alogtime`):**
Every language computed by a polynomial-size family of arbitrary (possibly completely unbalanced,
depth-`poly(n)`) Boolean formulas lies in `InAlogtime` (and therefore in `InNC1`). -/
theorem buss_bfvp_in_alogtime {L : Word → Bool}
    (hF : ∃ (A k : Nat) (F : Nat → BoolFormula),
      (∀ n, (F n).WellFormed n) ∧
      (∀ n, (F n).size ≤ A * (n + 2) ^ k) ∧
      (∀ n, ∀ x : Word, x.length = n → bfvpEvalWord x (F n) = L x)) :
    InAlogtime L ∧ InNC1 L := by
  rcases hF with ⟨A, k, F, hwf, hsz, hev⟩
  have hAlog : InAlogtime L := by
    refine ⟨18 * k, 18 * (Nat.log2 A + k + 1) + 18, fun n => bussEvalGame (F n),
      fun n => valid_bussEvalGame (hwf n), fun n => ?_, fun n x hx => ?_⟩
    · have hd := timeDepth_bussEvalGame_le (F n)
      have hlog_mono : Nat.log2 (F n).size ≤ Nat.log2 (A * (n + 2) ^ k) := by
        have hpos : (F n).size ≠ 0 := Nat.ne_of_gt (F n).size_pos
        have hpos2 : A * (n + 2) ^ k ≠ 0 := by have := hsz n; have := (F n).size_pos; omega
        exact (Nat.le_log2 hpos2).mpr (Nat.le_trans ((Nat.le_log2 hpos).mp (Nat.le_refl _)) (hsz n))
      have hpoly := nat_log2_poly_le A k n
      have h18 : 18 * (k * Nat.log2 (n + 2) + (Nat.log2 A + k + 1)) =
          18 * k * Nat.log2 (n + 2) + 18 * (Nat.log2 A + k + 1) := by
        rw [Nat.mul_add, Nat.mul_assoc]
      dsimp only; omega
    · rw [alogtimeAcc_bussEvalGame_iff, hev n x hx]
  exact ⟨hAlog, (inAlogtime_iff_inNC1 L).mp hAlog⟩

/-! ## Section 3: Linear-Size `O(log |F|)`-Depth DAG Circuit & `NC1Formula` Compilation -/

/-- Emit a 2-to-1 Boolean multiplexer `(sel ∧ t) ∨ (¬sel ∧ f)` into an `NC2Gate` buffer
(exactly 4 gates, depth `+ 2`). -/
def emitMux (buf : List NC2Gate) (sel t f : Nat) : List NC2Gate × Nat :=
  let wNot := buf.length
  let wAnd1 := buf.length + 1
  let wAnd2 := buf.length + 2
  let wOr := buf.length + 3
  (buf ++ [.notGate sel, .andGate sel t, .andGate wNot f, .orGate wAnd1 wAnd2], wOr)

/-- Specification of `emitMux`: appends 4 valid gates, depth increases by at most `+ 2`, and the
output wire evaluates to `if val(sel) then val(t) else val(f)`. -/
theorem emitMux_spec {vc : Nat} (buf : List NC2Gate) {sel t f D : Nat}
    (hvb : nc2GatesValid vc buf)
    (hsel : sel < buf.length) (ht : t < buf.length) (hf : f < buf.length)
    (hdsel : (nc2Depths buf).getD sel 0 ≤ D)
    (hdt : (nc2Depths buf).getD t 0 ≤ D)
    (hdf : (nc2Depths buf).getD f 0 ≤ D) :
    let res := emitMux buf sel t f
    (∃ sfx, res.1 = buf ++ sfx) ∧
    res.1.length = buf.length + 4 ∧
    res.2 < res.1.length ∧
    nc2GatesValid vc res.1 ∧
    (∀ w, buf.length ≤ w → w < res.1.length → (nc2Depths res.1).getD w 0 ≤ D + 2) ∧
    (∀ x : Word, lookup (nc2EvalGates x res.1 []) res.2 =
      if lookup (nc2EvalGates x buf []) sel
      then lookup (nc2EvalGates x buf []) t
      else lookup (nc2EvalGates x buf []) f) := by
  let b1 := buf ++ [.notGate sel]
  let b2 := b1 ++ [.andGate sel t]
  let b3 := b2 ++ [.andGate buf.length f]
  let b4 := b3 ++ [.orGate (buf.length + 1) (buf.length + 2)]
  have hb4_eq : (emitMux buf sel t f).1 = b4 := by
    simp [emitMux, b4, b3, b2, b1, List.append_assoc]
  have hlen1 : b1.length = buf.length + 1 := by simp [b1]
  have hlen2 : b2.length = buf.length + 2 := by simp [b2, hlen1]
  have hlen3 : b3.length = buf.length + 3 := by simp [b3, hlen2]
  have hlen4 : b4.length = buf.length + 4 := by simp [b4, hlen3]
  have hvb1 : nc2GatesValid vc b1 :=
    nc2GatesValid_append_one buf (.notGate sel) hvb (by simp [NC2Gate.valid, hsel])
  have hvb2 : nc2GatesValid vc b2 :=
    nc2GatesValid_append_one b1 (.andGate sel t) hvb1
      (by simp [NC2Gate.valid, hlen1]; omega)
  have hvb3 : nc2GatesValid vc b3 :=
    nc2GatesValid_append_one b2 (.andGate buf.length f) hvb2
      (by simp [NC2Gate.valid, hlen2]; omega)
  have hvb4 : nc2GatesValid vc b4 :=
    nc2GatesValid_append_one b3 (.orGate (buf.length + 1) (buf.length + 2)) hvb3
      (by simp [NC2Gate.valid, hlen3])
  have hd_not : (nc2Depths b1).getD buf.length 0 ≤ D := by
    dsimp only [b1]; rw [nc2Depths_getD_last]; exact hdsel
  have hd_and1 : (nc2Depths b2).getD (buf.length + 1) 0 ≤ D + 1 := by
    dsimp only [b2]; rw [← hlen1, nc2Depths_getD_last]
    dsimp only [nc2GateDepth, b1]
    rw [nc2Depths_getD_mono buf [.notGate sel] hsel,
        nc2Depths_getD_mono buf [.notGate sel] ht]; omega
  have hd_and2 : (nc2Depths b3).getD (buf.length + 2) 0 ≤ D + 1 := by
    dsimp only [b3]; rw [← hlen2, nc2Depths_getD_last]
    dsimp only [nc2GateDepth]
    rw [nc2Depths_getD_mono b1 [.andGate sel t] (by omega),
        show b2 = buf ++ [.notGate sel, .andGate sel t] by simp [b2, b1, List.append_assoc],
        nc2Depths_getD_mono buf [.notGate sel, .andGate sel t] hf]
    omega
  have hd_or : (nc2Depths b4).getD (buf.length + 3) 0 ≤ D + 2 := by
    dsimp only [b4]; rw [← hlen3, nc2Depths_getD_last]
    dsimp only [nc2GateDepth]
    rw [nc2Depths_getD_mono b2 [.andGate buf.length f] (by omega)]
    omega
  refine ⟨⟨[.notGate sel, .andGate sel t, .andGate buf.length f,
      .orGate (buf.length + 1) (buf.length + 2)], rfl⟩,
    by rw [hb4_eq, hlen4], by rw [hb4_eq, hlen4]; dsimp only [emitMux]; omega,
    by rw [hb4_eq]; exact hvb4, ?_, ?_⟩
  · intro w hw1 hw2
    rw [hb4_eq] at hw2 ⊢
    rw [hlen4] at hw2
    if h0 : w = buf.length then
      subst h0
      have hb4_1 : b4 = b1 ++ [.andGate sel t, .andGate buf.length f,
          .orGate (buf.length + 1) (buf.length + 2)] := by simp [b4, b3, b2, List.append_assoc]
      rw [hb4_1, nc2Depths_getD_mono b1 _ (by omega)]; omega
    else if h1' : w = buf.length + 1 then
      subst h1'
      have hb4_2 : b4 = b2 ++ [.andGate buf.length f,
          .orGate (buf.length + 1) (buf.length + 2)] := by simp [b4, b3, List.append_assoc]
      rw [hb4_2, nc2Depths_getD_mono b2 _ (by omega)]; omega
    else if h2' : w = buf.length + 2 then
      subst h2'
      rw [show b4 = b3 ++ [.orGate (buf.length + 1) (buf.length + 2)] from rfl,
          nc2Depths_getD_mono b3 _ (by omega)]; omega
    else
      have h3' : w = buf.length + 3 := by omega
      subst h3'; exact hd_or
  · intro x
    dsimp only [emitMux]
    have heq4 : buf ++ [.notGate sel, .andGate sel t, .andGate buf.length f,
        .orGate (buf.length + 1) (buf.length + 2)] = b4 := by
      simp [b4, b3, b2, b1, List.append_assoc]
    rw [heq4]
    have hv_not : lookup (nc2EvalGates x b1 []) buf.length = !(lookup (nc2EvalGates x buf []) sel) := by
      dsimp only [b1]; rw [nc2EvalGates_lookup_last]; rfl
    have hv_and1 : lookup (nc2EvalGates x b2 []) (buf.length + 1) =
        (lookup (nc2EvalGates x buf []) sel && lookup (nc2EvalGates x buf []) t) := by
      dsimp only [b2]; rw [← hlen1, nc2EvalGates_lookup_last]
      dsimp only [NC2Gate.eval, b1]
      rw [nc2EvalGates_lookup_mono x buf [.notGate sel] hsel,
          nc2EvalGates_lookup_mono x buf [.notGate sel] ht]
    have hv_and2 : lookup (nc2EvalGates x b3 []) (buf.length + 2) =
        (!(lookup (nc2EvalGates x buf []) sel) && lookup (nc2EvalGates x buf []) f) := by
      dsimp only [b3]; rw [← hlen2, nc2EvalGates_lookup_last]
      dsimp only [NC2Gate.eval]
      rw [nc2EvalGates_lookup_mono x b1 [.andGate sel t] (by omega), hv_not,
          show b2 = buf ++ [.notGate sel, .andGate sel t] by simp [b2, b1, List.append_assoc],
          nc2EvalGates_lookup_mono x buf [.notGate sel, .andGate sel t] hf]
    dsimp only [b4]
    rw [← hlen3, nc2EvalGates_lookup_last]
    dsimp only [NC2Gate.eval]
    rw [nc2EvalGates_lookup_mono x b2 [.andGate buf.length f] (by omega), hv_and1, hv_and2]
    cases lookup (nc2EvalGates x buf []) sel <;>
      cases lookup (nc2EvalGates x buf []) t <;>
      cases lookup (nc2EvalGates x buf []) f <;> rfl

/-- Emit functional composition of two 2-bit wire pairs `(a0, a1) ∘ (b0, b1)` into an `NC2Gate`
buffer (exactly 8 gates, depth `+ 2`). -/
def emitCompose (buf : List NC2Gate) (a0 a1 b0 b1 : Nat) : List NC2Gate × (Nat × Nat) :=
  let (buf₁, w0) := emitMux buf b0 a1 a0
  let (buf₂, w1) := emitMux buf₁ b1 a1 a0
  (buf₂, (w0, w1))

/-- Specification of `emitCompose`: appends 8 valid gates, depth `≤ D + 2`, computing
`(if b0 then a1 else a0, if b1 then a1 else a0)`. -/
theorem emitCompose_spec {vc : Nat} (buf : List NC2Gate) {a0 a1 b0 b1 D : Nat}
    (hvb : nc2GatesValid vc buf)
    (ha0 : a0 < buf.length) (ha1 : a1 < buf.length)
    (hb0 : b0 < buf.length) (hb1 : b1 < buf.length)
    (hda0 : (nc2Depths buf).getD a0 0 ≤ D) (hda1 : (nc2Depths buf).getD a1 0 ≤ D)
    (hdb0 : (nc2Depths buf).getD b0 0 ≤ D) (hdb1 : (nc2Depths buf).getD b1 0 ≤ D) :
    let res := emitCompose buf a0 a1 b0 b1
    (∃ sfx, res.1 = buf ++ sfx) ∧
    res.1.length = buf.length + 8 ∧
    res.2.1 < res.1.length ∧ res.2.2 < res.1.length ∧
    nc2GatesValid vc res.1 ∧
    (∀ w, buf.length ≤ w → w < res.1.length → (nc2Depths res.1).getD w 0 ≤ D + 2) ∧
    (∀ x : Word,
      lookup (nc2EvalGates x res.1 []) res.2.1 =
        (if lookup (nc2EvalGates x buf []) b0
         then lookup (nc2EvalGates x buf []) a1
         else lookup (nc2EvalGates x buf []) a0) ∧
      lookup (nc2EvalGates x res.1 []) res.2.2 =
        (if lookup (nc2EvalGates x buf []) b1
         then lookup (nc2EvalGates x buf []) a1
         else lookup (nc2EvalGates x buf []) a0)) := by
  have sp1 := emitMux_spec buf hvb hb0 ha1 ha0 hdb0 hda1 hda0
  generalize h1 : emitMux buf b0 a1 a0 = r1 at sp1
  rcases sp1 with ⟨⟨sfx1, hbuf1⟩, hlen1, hw0, hvb1, hdep1, hev1⟩
  have hb1' : b1 < r1.1.length := by omega
  have ha1' : a1 < r1.1.length := by omega
  have ha0' : a0 < r1.1.length := by omega
  have hdb1' : (nc2Depths r1.1).getD b1 0 ≤ D := by
    rw [hbuf1, nc2Depths_getD_mono buf sfx1 hb1]; exact hdb1
  have hda1' : (nc2Depths r1.1).getD a1 0 ≤ D := by
    rw [hbuf1, nc2Depths_getD_mono buf sfx1 ha1]; exact hda1
  have hda0' : (nc2Depths r1.1).getD a0 0 ≤ D := by
    rw [hbuf1, nc2Depths_getD_mono buf sfx1 ha0]; exact hda0
  have sp2 := emitMux_spec r1.1 hvb1 hb1' ha1' ha0' hdb1' hda1' hda0'
  generalize h2 : emitMux r1.1 b1 a1 a0 = r2 at sp2
  rcases sp2 with ⟨⟨sfx2, hbuf2⟩, hlen2, hw1, hvb2, hdep2, hev2⟩
  have hres : emitCompose buf a0 a1 b0 b1 = (r2.1, (r1.2, r2.2)) := by
    dsimp only [emitCompose]; rw [h1, h2]
  rw [hres]
  refine ⟨⟨sfx1 ++ sfx2, by dsimp only; rw [hbuf2, hbuf1, List.append_assoc]⟩,
    by dsimp only; omega, by dsimp only; omega, hw1, hvb2, ?_, ?_⟩
  · intro w hw_lo hw_hi
    dsimp only at hw_hi ⊢
    if hlt : w < r1.1.length then
      rw [hbuf2, nc2Depths_getD_mono r1.1 sfx2 hlt]; exact hdep1 w hw_lo hlt
    else
      exact hdep2 w (by omega) hw_hi
  · intro x
    dsimp only
    constructor
    · rw [hbuf2, nc2EvalGates_lookup_mono x r1.1 sfx2 hw0, hev1 x]
    · rw [hev2 x, hbuf1,
        nc2EvalGates_lookup_mono x buf sfx1 hb1,
        nc2EvalGates_lookup_mono x buf sfx1 ha1,
        nc2EvalGates_lookup_mono x buf sfx1 ha0]

/-- Emit a single binary gate (`andGate` if `isAnd`, else `orGate`) onto an `NC2Gate` buffer. -/
def emitBinPair (isAnd : Bool) (buf : List NC2Gate) (b0 b1 s : Nat) : List NC2Gate × (Nat × Nat) :=
  let g0 := if isAnd then NC2Gate.andGate b0 s else NC2Gate.orGate b0 s
  let g1 := if isAnd then NC2Gate.andGate b1 s else NC2Gate.orGate b1 s
  (buf ++ [g0, g1], (buf.length, buf.length + 1))

/-- Specification of `emitBinPair`: appends 2 valid gates, depth `≤ D + 1`, computing
`(binOp isAnd b0 s, binOp isAnd b1 s)`. -/
theorem emitBinPair_spec {vc : Nat} (isAnd : Bool) (buf : List NC2Gate) {b0 b1 s D : Nat}
    (hvb : nc2GatesValid vc buf)
    (hb0 : b0 < buf.length) (hb1 : b1 < buf.length) (hs : s < buf.length)
    (hdb0 : (nc2Depths buf).getD b0 0 ≤ D) (hdb1 : (nc2Depths buf).getD b1 0 ≤ D)
    (hds : (nc2Depths buf).getD s 0 ≤ D) :
    let res := emitBinPair isAnd buf b0 b1 s
    (∃ sfx, res.1 = buf ++ sfx) ∧
    res.1.length = buf.length + 2 ∧
    res.2.1 < res.1.length ∧ res.2.2 < res.1.length ∧
    nc2GatesValid vc res.1 ∧
    (∀ w, buf.length ≤ w → w < res.1.length → (nc2Depths res.1).getD w 0 ≤ D + 1) ∧
    (∀ x : Word,
      lookup (nc2EvalGates x res.1 []) res.2.1 =
        (if isAnd then lookup (nc2EvalGates x buf []) b0 && lookup (nc2EvalGates x buf []) s
         else lookup (nc2EvalGates x buf []) b0 || lookup (nc2EvalGates x buf []) s) ∧
      lookup (nc2EvalGates x res.1 []) res.2.2 =
        (if isAnd then lookup (nc2EvalGates x buf []) b1 && lookup (nc2EvalGates x buf []) s
         else lookup (nc2EvalGates x buf []) b1 || lookup (nc2EvalGates x buf []) s)) := by
  let g0 := if isAnd then NC2Gate.andGate b0 s else NC2Gate.orGate b0 s
  let g1 := if isAnd then NC2Gate.andGate b1 s else NC2Gate.orGate b1 s
  let buf₁ := buf ++ [g0]
  have heq : (emitBinPair isAnd buf b0 b1 s).1 = buf₁ ++ [g1] := by
    simp [emitBinPair, buf₁, g0, g1, List.append_assoc]
  have hlen1 : buf₁.length = buf.length + 1 := by simp [buf₁]
  have hvg0 : g0.valid vc buf.length = true := by
    cases isAnd <;> simp [g0, NC2Gate.valid, hb0, hs]
  have hvg1 : g1.valid vc buf₁.length = true := by
    cases isAnd <;> simp [g1, NC2Gate.valid, hlen1] <;> omega
  have hvb1 : nc2GatesValid vc buf₁ := nc2GatesValid_append_one buf g0 hvb hvg0
  have hvb2 : nc2GatesValid vc (buf₁ ++ [g1]) := nc2GatesValid_append_one buf₁ g1 hvb1 hvg1
  have hdg0 : (nc2Depths buf₁).getD buf.length 0 ≤ D + 1 := by
    dsimp only [buf₁]; rw [nc2Depths_getD_last]
    cases isAnd with
    | true => simp only [g0, nc2GateDepth, ↓reduceIte]; omega
    | false => simp only [g0, nc2GateDepth, Bool.false_eq_true, ↓reduceIte]; omega
  have hdg1 : (nc2Depths (buf₁ ++ [g1])).getD (buf.length + 1) 0 ≤ D + 1 := by
    rw [← hlen1, nc2Depths_getD_last]
    cases isAnd with
    | true =>
        simp only [g1, nc2GateDepth, ↓reduceIte]
        dsimp only [buf₁]
        rw [nc2Depths_getD_mono buf [g0] hb1, nc2Depths_getD_mono buf [g0] hs]
        omega
    | false =>
        simp only [g1, nc2GateDepth, Bool.false_eq_true, ↓reduceIte]
        dsimp only [buf₁]
        rw [nc2Depths_getD_mono buf [g0] hb1, nc2Depths_getD_mono buf [g0] hs]
        omega
  refine ⟨⟨[g0, g1], rfl⟩, by rw [heq, List.length_append, List.length_singleton, hlen1],
    by rw [heq, List.length_append, List.length_singleton, hlen1]; dsimp only [emitBinPair]; omega,
    by rw [heq, List.length_append, List.length_singleton, hlen1]; dsimp only [emitBinPair]; omega,
    by rw [heq]; exact hvb2, ?_, ?_⟩
  · intro w hw1 hw2
    rw [heq] at hw2 ⊢
    rw [List.length_append, List.length_singleton, hlen1] at hw2
    if h0 : w = buf.length then
      subst h0; rw [nc2Depths_getD_mono buf₁ [g1] (by omega)]; exact hdg0
    else
      have h1' : w = buf.length + 1 := by omega
      subst h1'; exact hdg1
  · intro x
    dsimp only [emitBinPair]
    rw [show buf ++ [g0, g1] = buf₁ ++ [g1] by simp [buf₁, List.append_assoc]]
    constructor
    · rw [nc2EvalGates_lookup_mono x buf₁ [g1] (by omega)]
      dsimp only [buf₁]; rw [nc2EvalGates_lookup_last]
      cases isAnd with
      | true => simp only [g0, NC2Gate.eval, ↓reduceIte]
      | false => simp only [g0, NC2Gate.eval, Bool.false_eq_true, ↓reduceIte]
    · rw [← hlen1, nc2EvalGates_lookup_last]
      cases isAnd with
      | true =>
          simp only [g1, NC2Gate.eval, ↓reduceIte]
          dsimp only [buf₁]
          rw [nc2EvalGates_lookup_mono x buf [g0] hb1, nc2EvalGates_lookup_mono x buf [g0] hs]
      | false =>
          simp only [g1, NC2Gate.eval, Bool.false_eq_true, ↓reduceIte]
          dsimp only [buf₁]
          rw [nc2EvalGates_lookup_mono x buf [g0] hb1, nc2EvalGates_lookup_mono x buf [g0] hs]

/-- Unified AST size of a `BoolFormula ⊕ FormulaCtx` node for circuit compilation. -/
def bussNodeSize : (BoolFormula ⊕ FormulaCtx) → Nat
  | .inl F => F.size
  | .inr C => C.size

/-- Validity of a `BoolFormula ⊕ FormulaCtx` node over `vc` input variables. -/
def bussNodeValid (vc : Nat) : (BoolFormula ⊕ FormulaCtx) → Bool
  | .inl F => F.valid vc
  | .inr C => C.valid vc

/-- Linear gate budget for compiling a `BoolFormula ⊕ FormulaCtx` node:
`2` for `.hole` (`size = 0`) and `32 * s - 16` for any node of size `s ≥ 1`. -/
def bussGateBudget (s : Nat) : Nat :=
  if s = 0 then 2 else 32 * s - 16

/-- Unified semantic output pair of a `BoolFormula ⊕ FormulaCtx` node on input `x`:
`(val F, val F)` for a closed formula `F`, and `(ctxEval x C false, ctxEval x C true)` for a
1-hole context `C`. -/
def bussNodeSem (x : Word) : (BoolFormula ⊕ FormulaCtx) → Bool × Bool
  | .inl F => (bfvpEvalWord x F, bfvpEvalWord x F)
  | .inr C => (ctxEval (lookup x) C false, ctxEval (lookup x) C true)

/-- Unified linear-size, `O(log |F|)`-depth DAG circuit emitter from Buss's 1/3–2/3 centroid and
1-hole context decomposition engine (`Sum.inl F` emits 1 logical value `(w, w)`; `Sum.inr C` emits
the 2-bit truth-table wires `(w0, w1)`). -/
def emitBussNode : Nat → List NC2Gate → (BoolFormula ⊕ FormulaCtx) → List NC2Gate × (Nat × Nat)
  | r, buf, node =>
      if bussNodeSize node ≤ 1 then
        match node with
        | .inl (.const b) => (buf ++ [.const b], (buf.length, buf.length))
        | .inl (.var idx) => (buf ++ [.input idx], (buf.length, buf.length))
        | .inr .hole => (buf ++ [.const false, .const true], (buf.length, buf.length + 1))
        | .inr (.not .hole) => (buf ++ [.const true, .const false], (buf.length, buf.length + 1))
        | _ => (buf ++ [.const false], (buf.length, buf.length))
      else
        match r with
        | 0 => (buf ++ [.const false], (buf.length, buf.length))
        | r' + 1 =>
            match node with
            | .inl F =>
                let res := bussCentroid F
                let (buf₁, (wSub, _)) := emitBussNode r' buf (.inl res.2)
                let (buf₂, (wC0, wC1)) := emitBussNode r' buf₁ (.inr res.1)
                let (buf₃, wOut) := emitMux buf₂ wSub wC1 wC0
                (buf₃, (wOut, wOut))
            | .inr C =>
                match bussCtxSplit C with
                | .spineCut outer inner =>
                    let (buf₁, (a0, a1)) := emitBussNode r' buf (.inr outer)
                    let (buf₂, (b0, b1)) := emitBussNode r' buf₁ (.inr inner)
                    emitCompose buf₂ a0 a1 b0 b1
                | .gateCut outer inner side isAnd _ =>
                    let (buf₁, (a0, a1)) := emitBussNode r' buf (.inr outer)
                    let (buf₂, (b0, b1)) := emitBussNode r' buf₁ (.inr inner)
                    let (buf₃, (wS, _)) := emitBussNode r' buf₂ (.inl side)
                    let (buf₄, (c0, c1)) := emitBinPair isAnd buf₃ b0 b1 wS
                    emitCompose buf₄ a0 a1 c0 c1
                | .heavySideCut outer inner sideCtx sideSub isAnd _ =>
                    let (buf₁, (a0, a1)) := emitBussNode r' buf (.inr outer)
                    let (buf₂, (b0, b1)) := emitBussNode r' buf₁ (.inr inner)
                    let (buf₃, (s0, s1)) := emitBussNode r' buf₂ (.inr sideCtx)
                    let (buf₄, (wU, _)) := emitBussNode r' buf₃ (.inl sideSub)
                    let (buf₅, wS) := emitMux buf₄ wU s1 s0
                    let (buf₆, (c0, c1)) := emitBinPair isAnd buf₅ b0 b1 wS
                    emitCompose buf₆ a0 a1 c0 c1

/-- Helper: appending two constant gates to a valid `NC2Gate` buffer preserves validity and adds 0 depth. -/
private theorem emit_two_consts_spec {vc : Nat} (buf : List NC2Gate) (b0 b1 : Bool)
    (hvb : nc2GatesValid vc buf) :
    let out := buf ++ [.const b0, .const b1]
    (∃ sfx, out = buf ++ sfx) ∧
    out.length = buf.length + 2 ∧
    buf.length < out.length ∧ buf.length + 1 < out.length ∧
    nc2GatesValid vc out ∧
    (∀ w, buf.length ≤ w → w < out.length → (nc2Depths out).getD w 0 = 0) ∧
    (∀ x : Word,
      lookup (nc2EvalGates x out []) buf.length = b0 ∧
      lookup (nc2EvalGates x out []) (buf.length + 1) = b1) := by
  let buf₁ := buf ++ [.const b0]
  have heq : buf ++ [.const b0, .const b1] = buf₁ ++ [.const b1] := by
    simp [buf₁, List.append_assoc]
  have hlen1 : buf₁.length = buf.length + 1 := by simp [buf₁]
  have hvb1 : nc2GatesValid vc buf₁ := nc2GatesValid_append_one buf (.const b0) hvb rfl
  have hvb2 : nc2GatesValid vc (buf₁ ++ [.const b1]) := nc2GatesValid_append_one buf₁ (.const b1) hvb1 rfl
  refine ⟨⟨[.const b0, .const b1], rfl⟩, by simp, by simp, by simp, by rw [heq]; exact hvb2, ?_, ?_⟩
  · intro w hw1 hw2
    rw [heq] at hw2 ⊢
    rw [List.length_append, List.length_singleton, hlen1] at hw2
    if h0 : w = buf.length then
      subst h0; rw [nc2Depths_getD_mono buf₁ [.const b1] (by omega)]
      dsimp only [buf₁]; rw [nc2Depths_getD_last]; rfl
    else
      have h1' : w = buf.length + 1 := by omega
      subst h1'; rw [← hlen1, nc2Depths_getD_last]; rfl
  · intro x
    rw [heq]
    constructor
    · rw [nc2EvalGates_lookup_mono x buf₁ [.const b1] (by omega)]
      dsimp only [buf₁]; rw [nc2EvalGates_lookup_last]; rfl
    · rw [← hlen1, nc2EvalGates_lookup_last]; rfl

/-- Helper: exact base-case specification for `emitBussNode` when `bussNodeSize node ≤ 1`. -/
private theorem emitBussNode_base_spec {vc : Nat} (r : Nat) (buf : List NC2Gate)
    (node : BoolFormula ⊕ FormulaCtx)
    (hvb : nc2GatesValid vc buf) (hvn : bussNodeValid vc node = true)
    (h1 : bussNodeSize node ≤ 1) :
    let res := emitBussNode r buf node
    (∃ sfx, res.1 = buf ++ sfx) ∧
    res.1.length ≤ buf.length + bussGateBudget (bussNodeSize node) ∧
    (buf.length ≤ res.2.1 ∧ res.2.1 < res.1.length) ∧
    (buf.length ≤ res.2.2 ∧ res.2.2 < res.1.length) ∧
    nc2GatesValid vc res.1 ∧
    (∀ w, buf.length ≤ w → w < res.1.length → (nc2Depths res.1).getD w 0 ≤ 5 * r) ∧
    (∀ x : Word,
      lookup (nc2EvalGates x res.1 []) res.2.1 = (bussNodeSem x node).1 ∧
      lookup (nc2EvalGates x res.1 []) res.2.2 = (bussNodeSem x node).2) := by
  unfold emitBussNode
  simp only [h1, ↓reduceIte]
  cases node with
  | inl F =>
      cases F with
      | const b =>
          refine ⟨⟨[.const b], rfl⟩, by simp [bussNodeSize, BoolFormula.size, bussGateBudget],
            ⟨Nat.le_refl _, by simp⟩, ⟨Nat.le_refl _, by simp⟩,
            nc2GatesValid_append_one buf (.const b) hvb rfl, ?_, ?_⟩
          · intro w hw1 hw2
            simp only [List.length_append, List.length_singleton] at hw2
            have heq : w = buf.length := by omega
            subst heq; rw [nc2Depths_getD_last]; exact Nat.zero_le _
          · intro x; rw [nc2EvalGates_lookup_last]; exact ⟨rfl, rfl⟩
      | var idx =>
          dsimp only [bussNodeValid, BoolFormula.valid] at hvn
          refine ⟨⟨[.input idx], rfl⟩, by simp [bussNodeSize, BoolFormula.size, bussGateBudget],
            ⟨Nat.le_refl _, by simp⟩, ⟨Nat.le_refl _, by simp⟩,
            nc2GatesValid_append_one buf (.input idx) hvb hvn, ?_, ?_⟩
          · intro w hw1 hw2
            simp only [List.length_append, List.length_singleton] at hw2
            have heq : w = buf.length := by omega
            subst heq; rw [nc2Depths_getD_last]; exact Nat.zero_le _
          · intro x; rw [nc2EvalGates_lookup_last]; exact ⟨rfl, rfl⟩
      | not a =>
          dsimp only [bussNodeSize, BoolFormula.size] at h1; have := a.size_pos; omega
      | and l r | or l r =>
          dsimp only [bussNodeSize, BoolFormula.size] at h1
          have := l.size_pos; have := r.size_pos; omega
  | inr C =>
      dsimp only [bussNodeSize] at h1
      if h0 : C.size = 0 then
        have hC := FormulaCtx.eq_hole_of_size_zero h0
        subst hC
        dsimp only
        have sp := emit_two_consts_spec buf false true hvb
        exact ⟨sp.1, by
            dsimp only [bussNodeSize, FormulaCtx.size, bussGateBudget]
            have hlen := sp.2.1
            simp only [↓reduceIte]; omega,
          ⟨Nat.le_refl _, sp.2.2.1⟩, ⟨Nat.le_succ _, sp.2.2.2.1⟩, sp.2.2.2.2.1,
          fun w hw1 hw2 => by rw [sp.2.2.2.2.2.1 w hw1 hw2]; exact Nat.zero_le _,
          sp.2.2.2.2.2.2⟩
      else
        have hC1 : C.size = 1 := by omega
        have hC := FormulaCtx.eq_not_hole_of_size_one hC1
        subst hC
        dsimp only
        have sp := emit_two_consts_spec buf true false hvb
        exact ⟨sp.1, by
            dsimp only [bussNodeSize, FormulaCtx.size, bussGateBudget]
            have hlen := sp.2.1
            simp only [Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ↓reduceIte]; omega,
          ⟨Nat.le_refl _, sp.2.2.1⟩, ⟨Nat.le_succ _, sp.2.2.2.1⟩, sp.2.2.2.2.1,
          fun w hw1 hw2 => by rw [sp.2.2.2.2.2.1 w hw1 hw2]; exact Nat.zero_le _,
          sp.2.2.2.2.2.2⟩

/-- Helper: `if b then f true else f false = f b` for any `f : Bool → Bool`. -/
private theorem ite_bool_eval (f : Bool → Bool) (b : Bool) :
    (if b then f true else f false) = f b := by
  cases b <;> rfl

/-- **Exact Linear-Size, Logarithmic-Depth Specification of `emitBussNode` (`emitBussNode_spec`):**
Whenever `bussNodeSize node - 1 ≤ bussCap r`, `emitBussNode r buf node` appends at most
`bussGateBudget (bussNodeSize node)` valid gates (strictly `≤ 32 * size`!), has newly added gate
depths `≤ 5 * r`, and produces output wire(s) matching `bussNodeSem x node` on every `x : Word`. -/
theorem emitBussNode_spec {vc : Nat} :
    ∀ (r : Nat) (buf : List NC2Gate) (node : BoolFormula ⊕ FormulaCtx),
      nc2GatesValid vc buf →
      bussNodeValid vc node = true →
      bussNodeSize node - 1 ≤ bussCap r →
      let res := emitBussNode r buf node
      (∃ sfx, res.1 = buf ++ sfx) ∧
      res.1.length ≤ buf.length + bussGateBudget (bussNodeSize node) ∧
      (buf.length ≤ res.2.1 ∧ res.2.1 < res.1.length) ∧
      (buf.length ≤ res.2.2 ∧ res.2.2 < res.1.length) ∧
      nc2GatesValid vc res.1 ∧
      (∀ w, buf.length ≤ w → w < res.1.length → (nc2Depths res.1).getD w 0 ≤ 5 * r) ∧
      (∀ x : Word,
        lookup (nc2EvalGates x res.1 []) res.2.1 = (bussNodeSem x node).1 ∧
        lookup (nc2EvalGates x res.1 []) res.2.2 = (bussNodeSem x node).2)
  | 0, buf, node, hvb, hvn, hcap => by
      dsimp only [bussCap] at hcap
      exact emitBussNode_base_spec 0 buf node hvb hvn (by omega)
  | r + 1, buf, node, hvb, hvn, hcap => by
      if h1 : bussNodeSize node ≤ 1 then
        exact emitBussNode_base_spec (r + 1) buf node hvb hvn h1
      else
        unfold emitBussNode
        simp only [h1, ↓reduceIte]
        cases node with
        | inl F =>
            have h2 : 2 ≤ F.size := by dsimp only [bussNodeSize] at h1; omega
            have hspec := bussCentroid_spec F h2
            dsimp only [bussNodeSize] at hcap
            dsimp only [bussNodeValid] at hvn
            have hvn' := hvn
            rw [← hspec.1, FormulaCtx.valid_plug, Bool.and_eq_true] at hvn'
            have sp1 := emitBussNode_spec r buf (.inl (bussCentroid F).2) hvb hvn'.2
              (bussCap_step hcap hspec.2.2.2.2.2.2.2.2.1)
            generalize hE1 : emitBussNode r buf (.inl (bussCentroid F).2) = r1 at sp1
            rcases sp1 with ⟨⟨sfx1, hbuf1⟩, hlen1, ⟨hge1a, hlt1a⟩, _, hvb1, hdep1, hev1⟩
            have sp2 := emitBussNode_spec r r1.1 (.inr (bussCentroid F).1) hvb1 hvn'.1
              (bussCap_step hcap hspec.2.2.2.2.2.2.2.2.2)
            generalize hE2 : emitBussNode r r1.1 (.inr (bussCentroid F).1) = r2 at sp2
            rcases sp2 with ⟨⟨sfx2, hbuf2⟩, hlen2, ⟨hge2a, hlt2a⟩, ⟨hge2b, hlt2b⟩, hvb2, hdep2, hev2⟩
            have hbuf1_le : buf.length ≤ r1.1.length := by rw [hbuf1, List.length_append]; omega
            have hbuf2_le : r1.1.length ≤ r2.1.length := by rw [hbuf2, List.length_append]; omega
            have hSub_r2 : r1.2.1 < r2.1.length := Nat.lt_of_lt_of_le hlt1a hbuf2_le
            have hdSub : (nc2Depths r2.1).getD r1.2.1 0 ≤ 5 * r := by
              rw [hbuf2, nc2Depths_getD_mono r1.1 sfx2 hlt1a]; exact hdep1 r1.2.1 hge1a hlt1a
            have hdC0 : (nc2Depths r2.1).getD r2.2.1 0 ≤ 5 * r := hdep2 r2.2.1 hge2a hlt2a
            have hdC1 : (nc2Depths r2.1).getD r2.2.2 0 ≤ 5 * r := hdep2 r2.2.2 hge2b hlt2b
            have spM := emitMux_spec r2.1 hvb2 hSub_r2 hlt2b hlt2a hdSub hdC1 hdC0
            generalize hEM : emitMux r2.1 r1.2.1 r2.2.2 r2.2.1 = rM at spM
            rcases spM with ⟨⟨sfxM, hbufM⟩, hlenM, hltM, hvbM, hdepM, hevM⟩
            have hbudget : bussGateBudget (bussCentroid F).2.size +
                bussGateBudget (bussCentroid F).1.size + 4 ≤ bussGateBudget F.size := by
              dsimp only [bussGateBudget]
              have hs1 : (bussCentroid F).2.size ≠ 0 := by omega
              have hc1 : (bussCentroid F).1.size ≠ 0 := by omega
              have hf0 : F.size ≠ 0 := by omega
              simp only [hs1, hc1, hf0, ↓reduceIte]; omega
            simp only [hE1, hE2, hEM]
            refine ⟨⟨sfx1 ++ sfx2 ++ sfxM, by rw [hbufM, hbuf2, hbuf1]; simp only [List.append_assoc]⟩,
              by dsimp only [bussNodeSize] at hlen1 hlen2 ⊢; omega,
              ⟨by have hrM2 : rM.2 = r2.1.length + 3 := by rw [← hEM]; rfl
                  omega, hltM⟩,
              ⟨by have hrM2 : rM.2 = r2.1.length + 3 := by rw [← hEM]; rfl
                  omega, hltM⟩,
              hvbM, ?_, ?_⟩
            · intro w hw1 hw2
              if hlt2 : w < r2.1.length then
                rw [hbufM, nc2Depths_getD_mono r2.1 sfxM hlt2]
                if hlt1 : w < r1.1.length then
                  rw [hbuf2, nc2Depths_getD_mono r1.1 sfx2 hlt1]
                  have := hdep1 w hw1 hlt1; omega
                else
                  have := hdep2 w (by omega) hlt2; omega
              else
                have := hdepM w (by omega) hw2; omega
            · intro x
              dsimp only [bussNodeSem]
              have hval : lookup (nc2EvalGates x rM.1 []) rM.2 = bfvpEvalWord x F := by
                rw [hevM x, hbuf2, nc2EvalGates_lookup_mono x r1.1 sfx2 hlt1a, ← hbuf2,
                  (hev1 x).1, (hev2 x).1, (hev2 x).2]
                dsimp only [bussNodeSem, bfvpEvalWord]
                conv_rhs => rw [← hspec.1]
                rw [bfvpEval_plug]
                exact ite_bool_eval (ctxEval (lookup x) (bussCentroid F).1) _
              exact ⟨hval, hval⟩
        | inr C =>
            have h2 : 2 ≤ C.size := by dsimp only [bussNodeSize] at h1; omega
            have hsp_spec := bussCtxSplit_spec C h2
            dsimp only [bussNodeSize] at hcap
            dsimp only [bussNodeValid] at hvn
            cases hsp : bussCtxSplit C with
            | spineCut outer inner =>
                rw [hsp] at hsp_spec
                rcases hsp_spec with ⟨hrec, hsum, ho1, ho_le, hi1, hi_le⟩
                dsimp only [CtxSplit.reconstruct] at hrec
                have hvn' := hvn
                rw [← hrec, FormulaCtx.valid_comp, Bool.and_eq_true] at hvn'
                have sp1 := emitBussNode_spec r buf (.inr outer) hvb hvn'.1
                  (bussCap_step hcap (two_thirds_contract h2 ho_le).2)
                generalize hE1 : emitBussNode r buf (.inr outer) = r1 at sp1
                rcases sp1 with ⟨⟨sfx1, hbuf1⟩, hlen1, ⟨hge1a, hlt1a⟩, ⟨hge1b, hlt1b⟩, hvb1, hdep1, hev1⟩
                have sp2 := emitBussNode_spec r r1.1 (.inr inner) hvb1 hvn'.2
                  (bussCap_step hcap (two_thirds_contract h2 hi_le).2)
                generalize hE2 : emitBussNode r r1.1 (.inr inner) = r2 at sp2
                rcases sp2 with ⟨⟨sfx2, hbuf2⟩, hlen2, ⟨hge2a, hlt2a⟩, ⟨hge2b, hlt2b⟩, hvb2, hdep2, hev2⟩
                have hbuf1_le : buf.length ≤ r1.1.length := by rw [hbuf1, List.length_append]; omega
                have hbuf2_le : r1.1.length ≤ r2.1.length := by rw [hbuf2, List.length_append]; omega
                have ha0_r2 : r1.2.1 < r2.1.length := Nat.lt_of_lt_of_le hlt1a hbuf2_le
                have ha1_r2 : r1.2.2 < r2.1.length := Nat.lt_of_lt_of_le hlt1b hbuf2_le
                have hda0 : (nc2Depths r2.1).getD r1.2.1 0 ≤ 5 * r := by
                  rw [hbuf2, nc2Depths_getD_mono r1.1 sfx2 hlt1a]; exact hdep1 r1.2.1 hge1a hlt1a
                have hda1 : (nc2Depths r2.1).getD r1.2.2 0 ≤ 5 * r := by
                  rw [hbuf2, nc2Depths_getD_mono r1.1 sfx2 hlt1b]; exact hdep1 r1.2.2 hge1b hlt1b
                have spC := emitCompose_spec r2.1 hvb2 ha0_r2 ha1_r2 hlt2a hlt2b
                  hda0 hda1 (hdep2 r2.2.1 hge2a hlt2a) (hdep2 r2.2.2 hge2b hlt2b)
                generalize hEC : emitCompose r2.1 r1.2.1 r1.2.2 r2.2.1 r2.2.2 = rC at spC
                rcases spC with ⟨⟨sfxC, hbufC⟩, hlenC, hltC1, hltC2, hvbC, hdepC, hevC⟩
                have hgeC : buf.length ≤ rC.2.1 ∧ buf.length ≤ rC.2.2 := by
                  rw [← hEC]; dsimp only [emitCompose, emitMux]
                  simp only [List.length_append, List.length_cons, List.length_nil]; omega
                have hbudget : bussGateBudget outer.size + bussGateBudget inner.size + 8 ≤
                    bussGateBudget C.size := by
                  dsimp only [bussGateBudget]
                  have ho0 : outer.size ≠ 0 := by omega
                  have hi0 : inner.size ≠ 0 := by omega
                  have hc0 : C.size ≠ 0 := by omega
                  simp only [ho0, hi0, hc0, ↓reduceIte]; omega
                simp only [hsp, hE1, hE2, hEC]
                refine ⟨⟨sfx1 ++ sfx2 ++ sfxC, by rw [hbufC, hbuf2, hbuf1]; simp only [List.append_assoc]⟩,
                  by dsimp only [bussNodeSize] at hlen1 hlen2 ⊢; omega,
                  ⟨hgeC.1, hltC1⟩, ⟨hgeC.2, hltC2⟩, hvbC, ?_, ?_⟩
                · intro w hw1 hw2
                  if hlt2 : w < r2.1.length then
                    rw [hbufC, nc2Depths_getD_mono r2.1 sfxC hlt2]
                    if hlt1 : w < r1.1.length then
                      rw [hbuf2, nc2Depths_getD_mono r1.1 sfx2 hlt1]
                      have := hdep1 w hw1 hlt1; omega
                    else
                      have := hdep2 w (by omega) hlt2; omega
                  else
                    have := hdepC w (by omega) hw2; omega
                · intro x
                  rcases hevC x with ⟨h0, h1'⟩
                  rw [hbuf2, nc2EvalGates_lookup_mono x r1.1 sfx2 hlt1a,
                    nc2EvalGates_lookup_mono x r1.1 sfx2 hlt1b, ← hbuf2,
                    (hev1 x).1, (hev1 x).2, (hev2 x).1] at h0
                  rw [hbuf2, nc2EvalGates_lookup_mono x r1.1 sfx2 hlt1a,
                    nc2EvalGates_lookup_mono x r1.1 sfx2 hlt1b, ← hbuf2,
                    (hev1 x).1, (hev1 x).2, (hev2 x).2] at h1'
                  dsimp only [bussNodeSem] at h0 h1' ⊢
                  rw [← hrec, ctxEval_comp, ctxEval_comp]
                  constructor
                  · rw [h0]; exact ite_bool_eval (ctxEval (lookup x) outer) _
                  · rw [h1']; exact ite_bool_eval (ctxEval (lookup x) outer) _
            | gateCut outer inner side isAnd isLeft =>
                rw [hsp] at hsp_spec
                rcases hsp_spec with ⟨hrec, hsum, ho_le, hi_le, hs_le⟩
                dsimp only [CtxSplit.reconstruct] at hrec
                have hvn' := hvn
                rw [← hrec, FormulaCtx.valid_comp, binCtxFrame_valid,
                  Bool.and_eq_true, Bool.and_eq_true] at hvn'
                have sp1 := emitBussNode_spec r buf (.inr outer) hvb hvn'.1
                  (bussCap_step hcap (two_thirds_contract h2 ho_le).2)
                generalize hE1 : emitBussNode r buf (.inr outer) = r1 at sp1
                rcases sp1 with ⟨⟨sfx1, hbuf1⟩, hlen1, ⟨hge1a, hlt1a⟩, ⟨hge1b, hlt1b⟩, hvb1, hdep1, hev1⟩
                have sp2 := emitBussNode_spec r r1.1 (.inr inner) hvb1 hvn'.2.1
                  (bussCap_step hcap (two_thirds_contract h2 hi_le).2)
                generalize hE2 : emitBussNode r r1.1 (.inr inner) = r2 at sp2
                rcases sp2 with ⟨⟨sfx2, hbuf2⟩, hlen2, ⟨hge2a, hlt2a⟩, ⟨hge2b, hlt2b⟩, hvb2, hdep2, hev2⟩
                have sp3 := emitBussNode_spec r r2.1 (.inl side) hvb2 hvn'.2.2
                  (bussCap_step hcap (two_thirds_contract h2 hs_le).2)
                generalize hE3 : emitBussNode r r2.1 (.inl side) = r3 at sp3
                rcases sp3 with ⟨⟨sfx3, hbuf3⟩, hlen3, ⟨hge3a, hlt3a⟩, _, hvb3, hdep3, hev3⟩
                have h12 : buf.length ≤ r1.1.length ∧ r1.1.length ≤ r2.1.length ∧ r2.1.length ≤ r3.1.length :=
                  ⟨by rw [hbuf1, List.length_append]; omega,
                   by rw [hbuf2, List.length_append]; omega,
                   by rw [hbuf3, List.length_append]; omega⟩
                have hb0_r3 : r2.2.1 < r3.1.length := Nat.lt_of_lt_of_le hlt2a h12.2.2
                have hb1_r3 : r2.2.2 < r3.1.length := Nat.lt_of_lt_of_le hlt2b h12.2.2
                have hdb0 : (nc2Depths r3.1).getD r2.2.1 0 ≤ 5 * r := by
                  rw [hbuf3, nc2Depths_getD_mono r2.1 sfx3 hlt2a]; exact hdep2 r2.2.1 hge2a hlt2a
                have hdb1 : (nc2Depths r3.1).getD r2.2.2 0 ≤ 5 * r := by
                  rw [hbuf3, nc2Depths_getD_mono r2.1 sfx3 hlt2b]; exact hdep2 r2.2.2 hge2b hlt2b
                have spB := emitBinPair_spec isAnd r3.1 hvb3 hb0_r3 hb1_r3 hlt3a
                  hdb0 hdb1 (hdep3 r3.2.1 hge3a hlt3a)
                generalize hEB : emitBinPair isAnd r3.1 r2.2.1 r2.2.2 r3.2.1 = rB at spB
                rcases spB with ⟨⟨sfxB, hbufB⟩, hlenB, hltB1, hltB2, hvbB, hdepB, hevB⟩
                have h34 : r3.1.length ≤ rB.1.length := by rw [hbufB, List.length_append]; omega
                have ha0_rB : r1.2.1 < rB.1.length := by omega
                have ha1_rB : r1.2.2 < rB.1.length := by omega
                have h1B : rB.1 = r1.1 ++ (sfx2 ++ sfx3 ++ sfxB) := by
                  rw [hbufB, hbuf3, hbuf2]; simp only [List.append_assoc]
                have hda0 : (nc2Depths rB.1).getD r1.2.1 0 ≤ 5 * r + 1 := by
                  rw [h1B, nc2Depths_getD_mono r1.1 _ hlt1a]; have := hdep1 r1.2.1 hge1a hlt1a; omega
                have hda1 : (nc2Depths rB.1).getD r1.2.2 0 ≤ 5 * r + 1 := by
                  rw [h1B, nc2Depths_getD_mono r1.1 _ hlt1b]; have := hdep1 r1.2.2 hge1b hlt1b; omega
                have hgeB : r3.1.length ≤ rB.2.1 ∧ r3.1.length ≤ rB.2.2 := by
                  rw [← hEB]; dsimp only [emitBinPair]; omega
                have spC := emitCompose_spec rB.1 hvbB ha0_rB ha1_rB hltB1 hltB2
                  hda0 hda1 (hdepB rB.2.1 hgeB.1 hltB1) (hdepB rB.2.2 hgeB.2 hltB2)
                generalize hEC : emitCompose rB.1 r1.2.1 r1.2.2 rB.2.1 rB.2.2 = rC at spC
                rcases spC with ⟨⟨sfxC, hbufC⟩, hlenC, hltC1, hltC2, hvbC, hdepC, hevC⟩
                have hgeC : buf.length ≤ rC.2.1 ∧ buf.length ≤ rC.2.2 := by
                  rw [← hEC]; dsimp only [emitCompose, emitMux]
                  simp only [List.length_append, List.length_cons, List.length_nil]; omega
                have hbudget : bussGateBudget outer.size + bussGateBudget inner.size +
                    bussGateBudget side.size + 10 ≤ bussGateBudget C.size := by
                  have hs_pos := side.size_pos
                  dsimp only [bussGateBudget]
                  have hs0 : side.size ≠ 0 := by omega
                  have hc0 : C.size ≠ 0 := by omega
                  simp only [hs0, hc0, ↓reduceIte]
                  split_ifs <;> omega
                simp only [hsp, hE1, hE2, hE3, hEB, hEC]
                refine ⟨⟨sfx1 ++ sfx2 ++ sfx3 ++ sfxB ++ sfxC, by
                    rw [hbufC, hbufB, hbuf3, hbuf2, hbuf1]; simp only [List.append_assoc]⟩,
                  by dsimp only [bussNodeSize] at hlen1 hlen2 hlen3 ⊢; omega,
                  ⟨hgeC.1, hltC1⟩, ⟨hgeC.2, hltC2⟩, hvbC, ?_, ?_⟩
                · intro w hw1 hw2
                  if hltB : w < rB.1.length then
                    rw [hbufC, nc2Depths_getD_mono rB.1 sfxC hltB]
                    if hlt3 : w < r3.1.length then
                      rw [hbufB, nc2Depths_getD_mono r3.1 sfxB hlt3]
                      if hlt2 : w < r2.1.length then
                        rw [hbuf3, nc2Depths_getD_mono r2.1 sfx3 hlt2]
                        if hlt1 : w < r1.1.length then
                          rw [hbuf2, nc2Depths_getD_mono r1.1 sfx2 hlt1]
                          have := hdep1 w hw1 hlt1; omega
                        else
                          have := hdep2 w (by omega) hlt2; omega
                      else
                        have := hdep3 w (by omega) hlt3; omega
                    else
                      have := hdepB w (by omega) hltB; omega
                  else
                    have := hdepC w (by omega) hw2; omega
                · intro x
                  rcases hevC x with ⟨h0, h1'⟩
                  rcases hevB x with ⟨hb0', hb1'⟩
                  rw [hbuf3, nc2EvalGates_lookup_mono x r2.1 sfx3 hlt2a, ← hbuf3,
                    (hev2 x).1, (hev3 x).1] at hb0'
                  rw [hbuf3, nc2EvalGates_lookup_mono x r2.1 sfx3 hlt2b, ← hbuf3,
                    (hev2 x).2, (hev3 x).1] at hb1'
                  have ha0_eq : lookup (nc2EvalGates x rB.1 []) r1.2.1 = ctxEval (lookup x) outer false := by
                    rw [h1B, nc2EvalGates_lookup_mono x r1.1 _ hlt1a, (hev1 x).1]; rfl
                  have ha1_eq : lookup (nc2EvalGates x rB.1 []) r1.2.2 = ctxEval (lookup x) outer true := by
                    rw [h1B, nc2EvalGates_lookup_mono x r1.1 _ hlt1b, (hev1 x).2]; rfl
                  rw [ha0_eq, ha1_eq, hb0'] at h0
                  rw [ha0_eq, ha1_eq, hb1'] at h1'
                  dsimp only [bussNodeSem, bfvpEvalWord] at h0 h1' ⊢
                  have hbf : ∀ b : Bool,
                      ctxEval (lookup x) C b =
                        ctxEval (lookup x) outer
                          (if isAnd then ctxEval (lookup x) inner b && bfvpEval (lookup x) side
                           else ctxEval (lookup x) inner b || bfvpEval (lookup x) side) := by
                    intro b
                    rw [← hrec, ctxEval_comp]
                    congr 1
                    rw [← ctxFn_apply, ctxFn_binCtxFrame,
                      UnaryBoolFn.apply_comp, UnaryBoolFn.apply_binWith, ctxFn_apply]
                  constructor
                  · rw [h0, hbf false]; exact ite_bool_eval (ctxEval (lookup x) outer) _
                  · rw [h1', hbf true]; exact ite_bool_eval (ctxEval (lookup x) outer) _
            | heavySideCut outer inner sideCtx sideSub isAnd isLeft =>
                rw [hsp] at hsp_spec
                rcases hsp_spec with ⟨hrec, hsum, ho_le, hi_le, hsc1, hsc_le, hss1, hss_le⟩
                dsimp only [CtxSplit.reconstruct] at hrec
                have hvn' := hvn
                rw [← hrec, FormulaCtx.valid_comp, binCtxFrame_valid, FormulaCtx.valid_plug,
                  Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at hvn'
                have sp1 := emitBussNode_spec r buf (.inr outer) hvb hvn'.1
                  (bussCap_step hcap (two_thirds_contract h2 ho_le).2)
                generalize hE1 : emitBussNode r buf (.inr outer) = r1 at sp1
                rcases sp1 with ⟨⟨sfx1, hbuf1⟩, hlen1, ⟨hge1a, hlt1a⟩, ⟨hge1b, hlt1b⟩, hvb1, hdep1, hev1⟩
                have sp2 := emitBussNode_spec r r1.1 (.inr inner) hvb1 hvn'.2.1
                  (bussCap_step hcap (two_thirds_contract h2 hi_le).2)
                generalize hE2 : emitBussNode r r1.1 (.inr inner) = r2 at sp2
                rcases sp2 with ⟨⟨sfx2, hbuf2⟩, hlen2, ⟨hge2a, hlt2a⟩, ⟨hge2b, hlt2b⟩, hvb2, hdep2, hev2⟩
                have sp3 := emitBussNode_spec r r2.1 (.inr sideCtx) hvb2 hvn'.2.2.1
                  (bussCap_step hcap (two_thirds_contract h2 hsc_le).2)
                generalize hE3 : emitBussNode r r2.1 (.inr sideCtx) = r3 at sp3
                rcases sp3 with ⟨⟨sfx3, hbuf3⟩, hlen3, ⟨hge3a, hlt3a⟩, ⟨hge3b, hlt3b⟩, hvb3, hdep3, hev3⟩
                have sp4 := emitBussNode_spec r r3.1 (.inl sideSub) hvb3 hvn'.2.2.2
                  (bussCap_step hcap (two_thirds_contract h2 hss_le).2)
                generalize hE4 : emitBussNode r r3.1 (.inl sideSub) = r4 at sp4
                rcases sp4 with ⟨⟨sfx4, hbuf4⟩, hlen4, ⟨hge4a, hlt4a⟩, _, hvb4, hdep4, hev4⟩
                have hlens : buf.length ≤ r1.1.length ∧ r1.1.length ≤ r2.1.length ∧
                    r2.1.length ≤ r3.1.length ∧ r3.1.length ≤ r4.1.length :=
                  ⟨by rw [hbuf1, List.length_append]; omega,
                   by rw [hbuf2, List.length_append]; omega,
                   by rw [hbuf3, List.length_append]; omega,
                   by rw [hbuf4, List.length_append]; omega⟩
                have hs0_r4 : r3.2.1 < r4.1.length := Nat.lt_of_lt_of_le hlt3a hlens.2.2.2
                have hs1_r4 : r3.2.2 < r4.1.length := Nat.lt_of_lt_of_le hlt3b hlens.2.2.2
                have hds0 : (nc2Depths r4.1).getD r3.2.1 0 ≤ 5 * r := by
                  rw [hbuf4, nc2Depths_getD_mono r3.1 sfx4 hlt3a]; exact hdep3 r3.2.1 hge3a hlt3a
                have hds1 : (nc2Depths r4.1).getD r3.2.2 0 ≤ 5 * r := by
                  rw [hbuf4, nc2Depths_getD_mono r3.1 sfx4 hlt3b]; exact hdep3 r3.2.2 hge3b hlt3b
                have spM := emitMux_spec r4.1 hvb4 hlt4a hs1_r4 hs0_r4
                  (hdep4 r4.2.1 hge4a hlt4a) hds1 hds0
                generalize hEM : emitMux r4.1 r4.2.1 r3.2.2 r3.2.1 = rM at spM
                rcases spM with ⟨⟨sfxM, hbufM⟩, hlenM, hltM, hvbM, hdepM, hevM⟩
                have h4M : r4.1.length ≤ rM.1.length := by rw [hbufM, List.length_append]; omega
                have h2M : rM.1 = r2.1 ++ (sfx3 ++ sfx4 ++ sfxM) := by
                  rw [hbufM, hbuf4, hbuf3]; simp only [List.append_assoc]
                have hb0_rM : r2.2.1 < rM.1.length := by omega
                have hb1_rM : r2.2.2 < rM.1.length := by omega
                have hdb0 : (nc2Depths rM.1).getD r2.2.1 0 ≤ 5 * r + 2 := by
                  rw [h2M, nc2Depths_getD_mono r2.1 _ hlt2a]; have := hdep2 r2.2.1 hge2a hlt2a; omega
                have hdb1 : (nc2Depths rM.1).getD r2.2.2 0 ≤ 5 * r + 2 := by
                  rw [h2M, nc2Depths_getD_mono r2.1 _ hlt2b]; have := hdep2 r2.2.2 hge2b hlt2b; omega
                have hgeM : r4.1.length ≤ rM.2 := by rw [← hEM]; dsimp only [emitMux]; omega
                have spB := emitBinPair_spec isAnd rM.1 hvbM hb0_rM hb1_rM hltM
                  hdb0 hdb1 (hdepM rM.2 hgeM hltM)
                generalize hEB : emitBinPair isAnd rM.1 r2.2.1 r2.2.2 rM.2 = rB at spB
                rcases spB with ⟨⟨sfxB, hbufB⟩, hlenB, hltB1, hltB2, hvbB, hdepB, hevB⟩
                have hMB : rM.1.length ≤ rB.1.length := by rw [hbufB, List.length_append]; omega
                have h1B : rB.1 = r1.1 ++ (sfx2 ++ sfx3 ++ sfx4 ++ sfxM ++ sfxB) := by
                  rw [hbufB, hbufM, hbuf4, hbuf3, hbuf2]; simp only [List.append_assoc]
                have ha0_rB : r1.2.1 < rB.1.length := by omega
                have ha1_rB : r1.2.2 < rB.1.length := by omega
                have hda0 : (nc2Depths rB.1).getD r1.2.1 0 ≤ 5 * r + 3 := by
                  rw [h1B, nc2Depths_getD_mono r1.1 _ hlt1a]; have := hdep1 r1.2.1 hge1a hlt1a; omega
                have hda1 : (nc2Depths rB.1).getD r1.2.2 0 ≤ 5 * r + 3 := by
                  rw [h1B, nc2Depths_getD_mono r1.1 _ hlt1b]; have := hdep1 r1.2.2 hge1b hlt1b; omega
                have hgeB : rM.1.length ≤ rB.2.1 ∧ rM.1.length ≤ rB.2.2 := by
                  rw [← hEB]; dsimp only [emitBinPair]; omega
                have spC := emitCompose_spec rB.1 hvbB ha0_rB ha1_rB hltB1 hltB2
                  hda0 hda1 (hdepB rB.2.1 hgeB.1 hltB1) (hdepB rB.2.2 hgeB.2 hltB2)
                generalize hEC : emitCompose rB.1 r1.2.1 r1.2.2 rB.2.1 rB.2.2 = rC at spC
                rcases spC with ⟨⟨sfxC, hbufC⟩, hlenC, hltC1, hltC2, hvbC, hdepC, hevC⟩
                have hgeC : buf.length ≤ rC.2.1 ∧ buf.length ≤ rC.2.2 := by
                  rw [← hEC]; dsimp only [emitCompose, emitMux]
                  simp only [List.length_append, List.length_cons, List.length_nil]; omega
                have hbudget : bussGateBudget outer.size + bussGateBudget inner.size +
                    bussGateBudget sideCtx.size + bussGateBudget sideSub.size + 14 ≤
                    bussGateBudget C.size := by
                  dsimp only [bussGateBudget]
                  have hsc0 : sideCtx.size ≠ 0 := by omega
                  have hss0 : sideSub.size ≠ 0 := by omega
                  have hc0 : C.size ≠ 0 := by omega
                  simp only [hsc0, hss0, hc0, ↓reduceIte]
                  split_ifs <;> omega
                simp only [hsp, hE1, hE2, hE3, hE4, hEM, hEB, hEC]
                refine ⟨⟨sfx1 ++ sfx2 ++ sfx3 ++ sfx4 ++ sfxM ++ sfxB ++ sfxC, by
                    rw [hbufC, hbufB, hbufM, hbuf4, hbuf3, hbuf2, hbuf1]; simp only [List.append_assoc]⟩,
                  by dsimp only [bussNodeSize] at hlen1 hlen2 hlen3 hlen4 ⊢; omega,
                  ⟨hgeC.1, hltC1⟩, ⟨hgeC.2, hltC2⟩, hvbC, ?_, ?_⟩
                · intro w hw1 hw2
                  if hltB : w < rB.1.length then
                    rw [hbufC, nc2Depths_getD_mono rB.1 sfxC hltB]
                    if hltM' : w < rM.1.length then
                      rw [hbufB, nc2Depths_getD_mono rM.1 sfxB hltM']
                      if hlt4 : w < r4.1.length then
                        rw [hbufM, nc2Depths_getD_mono r4.1 sfxM hlt4]
                        if hlt3 : w < r3.1.length then
                          rw [hbuf4, nc2Depths_getD_mono r3.1 sfx4 hlt3]
                          if hlt2 : w < r2.1.length then
                            rw [hbuf3, nc2Depths_getD_mono r2.1 sfx3 hlt2]
                            if hlt1 : w < r1.1.length then
                              rw [hbuf2, nc2Depths_getD_mono r1.1 sfx2 hlt1]
                              have := hdep1 w hw1 hlt1; omega
                            else
                              have := hdep2 w (by omega) hlt2; omega
                          else
                            have := hdep3 w (by omega) hlt3; omega
                        else
                          have := hdep4 w (by omega) hlt4; omega
                      else
                        have := hdepM w (by omega) hltM'; omega
                    else
                      have := hdepB w (by omega) hltB; omega
                  else
                    have := hdepC w (by omega) hw2; omega
                · intro x
                  rcases hevC x with ⟨h0, h1'⟩
                  rcases hevB x with ⟨hb0', hb1'⟩
                  have hSideVal : lookup (nc2EvalGates x rM.1 []) rM.2 =
                      bfvpEval (lookup x) (sideCtx.plug sideSub) := by
                    rw [hevM x, hbuf4, nc2EvalGates_lookup_mono x r3.1 sfx4 hlt3a,
                      nc2EvalGates_lookup_mono x r3.1 sfx4 hlt3b, ← hbuf4,
                      (hev4 x).1, (hev3 x).1, (hev3 x).2]
                    dsimp only [bussNodeSem, bfvpEvalWord]
                    rw [bfvpEval_plug]
                    exact ite_bool_eval (ctxEval (lookup x) sideCtx) _
                  have hb0_eq : lookup (nc2EvalGates x rM.1 []) r2.2.1 = ctxEval (lookup x) inner false := by
                    rw [h2M, nc2EvalGates_lookup_mono x r2.1 _ hlt2a, (hev2 x).1]; rfl
                  have hb1_eq : lookup (nc2EvalGates x rM.1 []) r2.2.2 = ctxEval (lookup x) inner true := by
                    rw [h2M, nc2EvalGates_lookup_mono x r2.1 _ hlt2b, (hev2 x).2]; rfl
                  rw [hb0_eq, hSideVal] at hb0'
                  rw [hb1_eq, hSideVal] at hb1'
                  have ha0_eq : lookup (nc2EvalGates x rB.1 []) r1.2.1 = ctxEval (lookup x) outer false := by
                    rw [h1B, nc2EvalGates_lookup_mono x r1.1 _ hlt1a, (hev1 x).1]; rfl
                  have ha1_eq : lookup (nc2EvalGates x rB.1 []) r1.2.2 = ctxEval (lookup x) outer true := by
                    rw [h1B, nc2EvalGates_lookup_mono x r1.1 _ hlt1b, (hev1 x).2]; rfl
                  rw [ha0_eq, ha1_eq, hb0'] at h0
                  rw [ha0_eq, ha1_eq, hb1'] at h1'
                  dsimp only [bussNodeSem]
                  have hbf : ∀ b : Bool,
                      ctxEval (lookup x) C b =
                        ctxEval (lookup x) outer
                          (if isAnd then ctxEval (lookup x) inner b && bfvpEval (lookup x) (sideCtx.plug sideSub)
                           else ctxEval (lookup x) inner b || bfvpEval (lookup x) (sideCtx.plug sideSub)) := by
                    intro b
                    rw [← hrec, ctxEval_comp]
                    congr 1
                    rw [← ctxFn_apply, ctxFn_binCtxFrame,
                      UnaryBoolFn.apply_comp, UnaryBoolFn.apply_binWith, ctxFn_apply]
                  constructor
                  · rw [h0, hbf false]; exact ite_bool_eval (ctxEval (lookup x) outer) _
                  · rw [h1', hbf true]; exact ite_bool_eval (ctxEval (lookup x) outer) _

/-- Compile any arbitrary unbalanced `BoolFormula` `F` over `n` variables into a linear-size,
`O(log |F|)`-depth fan-in-2 Boolean DAG circuit `NC2Circuit`. -/
def bussToCircuit (n : Nat) (F : BoolFormula) : NC2Circuit :=
  let res := emitBussNode (2 * Nat.log2 F.size + 2) [] (.inl F)
  { varCount := n, gates := res.1, output := res.2.1 }

/-- Compile any arbitrary unbalanced `BoolFormula` `F` into an explicit `O(log |F|)`-depth,
`poly(|F|)`-size `NC1Formula` by unwinding `bussToCircuit`. -/
def bussToNC1Formula (F : BoolFormula) : NC1Formula :=
  altTreeToNC1Formula (nc2CircuitToAltTree (bussToCircuit 0 F))

/-- **Buss (1987) / Brent (1974) Unbalanced Formula to Logarithmic-Depth Circuit Theorem
(`buss_unbalanced_formula_to_log_depth_circuit`):**
Every arbitrary (even depth-`|F|`) Boolean formula `F` compiles constructively into:
1. A well-formed bounded fan-in-2 Boolean DAG circuit `C := bussToCircuit n F` with exact
   semantics `C.eval x = bfvpEvalWord x F`, exact logarithmic depth
   `C.depth ≤ 10 * Nat.log2 F.size + 10`, and strictly linear gate count `C.gates.length ≤ 32 * F.size`;
2. An explicit `NC1Formula` `Φ := bussToNC1Formula F` with `Φ.eval x = bfvpEvalWord x F`,
   `Φ.depth ≤ 10 * Nat.log2 F.size + 10`, and `Φ.size ≤ 2 ^ 12 * (F.size + 1) ^ 10` (`poly(|F|)`). -/
theorem buss_unbalanced_formula_to_log_depth_circuit (n : Nat) (F : BoolFormula)
    (hv : F.WellFormed n) :
    let C := bussToCircuit n F
    let Φ := bussToNC1Formula F
    C.WellFormed ∧
    C.varCount = n ∧
    C.depth ≤ 10 * Nat.log2 F.size + 10 ∧
    C.gates.length ≤ 32 * F.size ∧
    (∀ x : Word, C.eval x = bfvpEvalWord x F) ∧
    Φ.WellFormed n ∧
    Φ.depth ≤ 10 * Nat.log2 F.size + 10 ∧
    Φ.size ≤ 2 ^ 12 * (F.size + 1) ^ 10 ∧
    (∀ x : Word, Φ.eval x = bfvpEvalWord x F) := by
  have sp := emitBussNode_spec (vc := n) (2 * Nat.log2 F.size + 2) [] (.inl F)
    (fun i => absurd i.isLt (Nat.not_lt_zero _)) hv (size_sub_one_le_bussCap F.size)
  have hwfC : (bussToCircuit n F).WellFormed := ⟨sp.2.2.1.2, sp.2.2.2.2.1⟩
  have hdepC : (bussToCircuit n F).depth ≤ 10 * Nat.log2 F.size + 10 := by
    dsimp only [bussToCircuit, NC2Circuit.depth]
    have hm := nc2MaxDepth_le_of_bound _ (5 * (2 * Nat.log2 F.size + 2)) fun w hw =>
      sp.2.2.2.2.2.1 w (Nat.zero_le _) hw
    omega
  have hlenC : (bussToCircuit n F).gates.length ≤ 32 * F.size := by
    have h1 := sp.2.1
    dsimp only [bussToCircuit, bussNodeSize, bussGateBudget] at h1 ⊢
    have hpos := F.size_pos
    have hne : F.size ≠ 0 := by omega
    simp only [hne, List.length_nil, Nat.zero_add, ↓reduceIte] at h1
    omega
  have hevC : ∀ x : Word, (bussToCircuit n F).eval x = bfvpEvalWord x F :=
    fun x => (sp.2.2.2.2.2.2 x).1
  have hUnw := unwindNC2WireToAltTree_spec (bussToCircuit n F).gates hwfC.2
    (bussToCircuit n F).gates.length (bussToCircuit n F).output true hwfC.1 hwfC.1
  have hSame : nc2CircuitToAltTree (bussToCircuit 0 F) = nc2CircuitToAltTree (bussToCircuit n F) := rfl
  have hwfΦ : (bussToNC1Formula F).WellFormed n := by
    dsimp only [bussToNC1Formula, NC1Formula.WellFormed]
    rw [valid_altTreeToNC1Formula, hSame]
    exact hUnw.1
  have hdepΦ : (bussToNC1Formula F).depth ≤ 10 * Nat.log2 F.size + 10 := by
    dsimp only [bussToNC1Formula]
    rw [depth_altTreeToNC1Formula, hSame]
    exact Nat.le_trans hUnw.2.1
      (Nat.le_trans (nc2Depths_getD_le_maxDepth (bussToCircuit n F).gates hwfC.1) hdepC)
  have hszΦ : (bussToNC1Formula F).size ≤ 2 ^ 12 * (F.size + 1) ^ 10 := by
    dsimp only [bussToNC1Formula]
    have h1 := size_altTreeToNC1Formula_le (nc2CircuitToAltTree (bussToCircuit 0 F))
    have h2 := (nc2CircuitToAltTree (bussToCircuit 0 F)).treeSize_le_two_pow_timeDepth
    have hdT : (nc2CircuitToAltTree (bussToCircuit 0 F)).timeDepth ≤ 10 * Nat.log2 F.size + 10 := by
      rw [hSame]
      exact Nat.le_trans hUnw.2.1
        (Nat.le_trans (nc2Depths_getD_le_maxDepth (bussToCircuit n F).gates hwfC.1) hdepC)
    have hpow1 : 2 ^ ((nc2CircuitToAltTree (bussToCircuit 0 F)).timeDepth + 1) ≤
        2 ^ (10 * Nat.log2 F.size + 11) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    have hlog : 2 ^ Nat.log2 F.size ≤ F.size + 1 := by
      have hp := (Nat.le_log2 (Nat.ne_of_gt F.size_pos)).mp (Nat.le_refl _)
      exact Nat.le_succ_of_le hp
    have hpow2 : 2 ^ (10 * Nat.log2 F.size + 11) ≤ 2 ^ 11 * (F.size + 1) ^ 10 := by
      calc 2 ^ (10 * Nat.log2 F.size + 11)
          = 2 ^ (10 * Nat.log2 F.size) * 2 ^ 11 := Nat.pow_add _ _ _
        _ = (2 ^ Nat.log2 F.size) ^ 10 * 2 ^ 11 := by rw [Nat.mul_comm 10, Nat.pow_mul]
        _ ≤ (F.size + 1) ^ 10 * 2 ^ 11 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hlog 10)
        _ = 2 ^ 11 * (F.size + 1) ^ 10 := Nat.mul_comm _ _
    have h211 : 2 * 2 ^ 11 = 2 ^ 12 := by decide
    calc (altTreeToNC1Formula (nc2CircuitToAltTree (bussToCircuit 0 F))).size
        ≤ 2 * (nc2CircuitToAltTree (bussToCircuit 0 F)).treeSize := h1
      _ ≤ 2 * 2 ^ ((nc2CircuitToAltTree (bussToCircuit 0 F)).timeDepth + 1) :=
          Nat.mul_le_mul_left 2 (Nat.le_trans (Nat.le_succ _) h2)
      _ ≤ 2 * 2 ^ (10 * Nat.log2 F.size + 11) := Nat.mul_le_mul_left 2 hpow1
      _ ≤ 2 * (2 ^ 11 * (F.size + 1) ^ 10) := Nat.mul_le_mul_left 2 hpow2
      _ = 2 ^ 12 * (F.size + 1) ^ 10 := by rw [← Nat.mul_assoc, h211]
  have hevΦ : ∀ x : Word, (bussToNC1Formula F).eval x = bfvpEvalWord x F := fun x => by
    dsimp only [bussToNC1Formula]
    rw [eval_altTreeToNC1Formula, hSame]
    dsimp only [nc2CircuitToAltTree]
    rw [hUnw.2.2 x]
    have hc := hevC x
    dsimp only [NC2Circuit.eval] at hc
    rw [hc]
    cases bfvpEvalWord x F <;> rfl
  exact ⟨hwfC, rfl, hdepC, hlenC, hevC, hwfΦ, hdepΦ, hszΦ, hevΦ⟩

/-- Exact semantic agreement between Buss's 1-hole context pebbling engine (`bussEvalGame`,
`bussToCircuit`, `bussToNC1Formula`) and `PNP.SpiraFormulaBalancing.spiraBalance`. -/
theorem buss_agrees_with_spiraBalance (n : Nat) (F : BoolFormula) (hv : F.WellFormed n) (x : Word) :
    (bussEvalGame F).eval x = (spiraBalance F.toBForm).bEval (lookup x) ∧
    (bussToCircuit n F).eval x = (spiraBalance F.toBForm).bEval (lookup x) ∧
    (bussToNC1Formula F).eval x = (spiraBalance F.toBForm).bEval (lookup x) := by
  have hsp : (spiraBalance F.toBForm).bEval (lookup x) = bfvpEvalWord x F := by
    rw [bEval_spiraBalance, BoolFormula.bEval_toBForm]; rfl
  have hcirc := buss_unbalanced_formula_to_log_depth_circuit n F hv
  exact ⟨by rw [eval_bussEvalGame, hsp],
         by rw [hcirc.2.2.2.2.1 x, hsp],
         by rw [hcirc.2.2.2.2.2.2.2.2 x, hsp]⟩

end PNP.BussFormulaPebbling
