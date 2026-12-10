/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Smol93AC0pLinearAlgebraLBTheorem
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Probabilistic Polynomial Approximations for `AC⁰[MOD_p]` Formulas (Rossman–Srinivasan '17, §3)

This module formalizes Section 3 (`Lemma 8`, `Lemma 9`, and `Theorem 10`) of Benjamin Rossman &
Srikanth Srinivasan, *Separation of `AC⁰[⊕]` Formulas and Circuits* (ICALP 2017,
`doi:10.4230/LIPIcs.ICALP.2017.50`; ECCC TR17-022):

1. **`AC⁰[MOD_p]` Formula Model & DAG Compiler (`Section 1`):**
   - Defines unbounded-fan-in formula trees `RS17Formula n p` (`const`, `var`, `not`, `bigAnd`,
     `bigOr`, `modP`), leaf size `leafSize` (`1 ≤ F.leafSize` unconditionally), and depth `depth`.
   - Implements `RS17Formula.toAC0pDagCircuit` compiling any formula into
     `PNP.Smol93AC0pLinearAlgebraLBTheorem.AC0pDagCircuit n p` while preserving exact Boolean
     evaluation and depth (emitting fresh non-colliding output wires for every child so `MOD_p`
     multiset counts map faithfully to `Finset` cardinality).
2. **Probabilistic Polynomials & Self-Contained `Lemma 8` / `Lemma 9` (`Section 2`):**
   - Defines finite-sample probabilistic polynomial bundles `ProbPoly F n D` over `PolyLe F n D`
     and minimum `ε`-error degree `probPolyDeg F f ε`.
   - Proves `Lemma 8` (`rs17_or_and_prob_poly`): `D_ε(OR_m), D_ε(AND_m) ≤ (p - 1) · ⌈log₂(1/ε)⌉`
     over `ZMod p` for every prime `p`.
   - Proves `Lemma 9` (`rs17_prob_poly_error_amp`) completely self-contained without external
     citations using the exact multilinear indicator polynomial of `MAJ_{2k+1}` over any field `F`,
     requiring `0 < ε ≤ 1 / 2` and `Nat.clog 2 (Nat.ceil (1 / ε)) ≥ 1` (`c₁ = 3`).
3. **`Theorem 10` — Improved Degree Bound for `AC⁰[MOD_p]` Formulas (`Section 3`):**
   - Proves the elementary polynomial inequality
     `(b + 1) (a / d + 1)^d ≤ ((a + b)/(d + 1) + 1)^(d + 1)` via Bernoulli's inequality
     (`rs17_poly_ad_nonneg`), the explicit `depth = 2` (`d = 0 → 1`) bridge, and **`Theorem 10`
     (`rs17_ac0p_formula_prob_poly`)** over every prime field `ZMod p`:
     `D_{1/8}(F) ≤ 3 (p - 1) · (60 (p - 1) ((1 / d) · log₂ s + 1))^d`
     for every formula of `depth ≤ d + 1` and leaf size `s = F.leafSize`.
-/

set_option autoImplicit false

namespace PNP.RS17ProbPolyFormulaCore

open scoped BigOperators
open PNP.Smol93HilbertDimensionCore
open PNP.Smol93ExactModAndMajDegreeCore
open PNP.Smol93AC0pLinearAlgebraLBTheorem

/-! ## Section 1: `AC⁰[MOD_p]` Formula Trees and Exact `AC0pDagCircuit` Compilation -/

/-- Unbounded-fan-in `AC⁰[MOD_p]` formula trees on `n` Boolean inputs (`const`, `var`, `not`,
`bigAnd`, `bigOr`, `modP`). -/
inductive RS17Formula (n p : Nat) where
  -- Constant Boolean leaf.
  | const (b : Bool) : RS17Formula n p
  -- Input variable leaf `x_i`.
  | var (i : Fin n) : RS17Formula n p
  -- Unary negation (`0` depth cost).
  | not (F : RS17Formula n p) : RS17Formula n p
  -- Unbounded-fan-in conjunction over child subformulas.
  | bigAnd (children : List (RS17Formula n p)) : RS17Formula n p
  -- Unbounded-fan-in disjunction over child subformulas.
  | bigOr (children : List (RS17Formula n p)) : RS17Formula n p
  -- Unbounded-fan-in `MOD_p` gate returning `true` iff `p ∤ #{g ∈ children | g.eval x = true}`.
  | modP (children : List (RS17Formula n p)) : RS17Formula n p

/-- Structural induction principle for `RS17Formula n p` over nested `List` children. -/
theorem RS17Formula.ind {n p : Nat} {P : RS17Formula n p → Prop}
    (hconst : ∀ b, P (.const b))
    (hvar : ∀ i, P (.var i))
    (hnot : ∀ G, P G → P (.not G))
    (hbigAnd : ∀ cs, (∀ g ∈ cs, P g) → P (.bigAnd cs))
    (hbigOr : ∀ cs, (∀ g ∈ cs, P g) → P (.bigOr cs))
    (hmodP : ∀ cs, (∀ g ∈ cs, P g) → P (.modP cs))
    (F : RS17Formula n p) : P F := by
  match F with
  | .const b => exact hconst b
  | .var i => exact hvar i
  | .not G => exact hnot G (RS17Formula.ind hconst hvar hnot hbigAnd hbigOr hmodP G)
  | .bigAnd cs =>
    exact hbigAnd cs fun g hg =>
      have : sizeOf g < sizeOf (RS17Formula.bigAnd cs) := by
        have := List.sizeOf_lt_of_mem hg; simp [RS17Formula.bigAnd.sizeOf_spec]; omega
      RS17Formula.ind hconst hvar hnot hbigAnd hbigOr hmodP g
  | .bigOr cs =>
    exact hbigOr cs fun g hg =>
      have : sizeOf g < sizeOf (RS17Formula.bigOr cs) := by
        have := List.sizeOf_lt_of_mem hg; simp [RS17Formula.bigOr.sizeOf_spec]; omega
      RS17Formula.ind hconst hvar hnot hbigAnd hbigOr hmodP g
  | .modP cs =>
    exact hmodP cs fun g hg =>
      have : sizeOf g < sizeOf (RS17Formula.modP cs) := by
        have := List.sizeOf_lt_of_mem hg; simp [RS17Formula.modP.sizeOf_spec]; omega
      RS17Formula.ind hconst hvar hnot hbigAnd hbigOr hmodP g
termination_by sizeOf F

mutual
  /-- Evaluate an `RS17Formula n p` on Boolean cube point `x : Cube n`. -/
  def RS17Formula.eval {n p : Nat} (F : RS17Formula n p) (x : Cube n) : Bool :=
    match F with
    | .const b => b
    | .var i => x i
    | .not G => !(RS17Formula.eval G x)
    | .bigAnd cs => RS17Formula.evalAll cs x
    | .bigOr cs => RS17Formula.evalAny cs x
    | .modP cs => decide ((RS17Formula.evalCount cs x) % p ≠ 0)

  /-- Conjunction over a child formula list. -/
  def RS17Formula.evalAll {n p : Nat} (cs : List (RS17Formula n p)) (x : Cube n) : Bool :=
    match cs with
    | [] => true
    | g :: gs => RS17Formula.eval g x && RS17Formula.evalAll gs x

  /-- Disjunction over a child formula list. -/
  def RS17Formula.evalAny {n p : Nat} (cs : List (RS17Formula n p)) (x : Cube n) : Bool :=
    match cs with
    | [] => false
    | g :: gs => RS17Formula.eval g x || RS17Formula.evalAny gs x

  /-- Count of `true`-evaluating children in a child formula list. -/
  def RS17Formula.evalCount {n p : Nat} (cs : List (RS17Formula n p)) (x : Cube n) : Nat :=
    match cs with
    | [] => 0
    | g :: gs => (if RS17Formula.eval g x then 1 else 0) + RS17Formula.evalCount gs x
end

/-- `evalAll` matches `List.all` on child evaluations. -/
theorem RS17Formula.evalAll_eq_all {n p : Nat} (cs : List (RS17Formula n p)) (x : Cube n) :
    RS17Formula.evalAll cs x = cs.all (fun g => g.eval x) := by
  induction cs with
  | nil => rfl
  | cons g gs ih => simp [RS17Formula.evalAll, ih]

/-- `evalAny` matches `List.any` on child evaluations. -/
theorem RS17Formula.evalAny_eq_any {n p : Nat} (cs : List (RS17Formula n p)) (x : Cube n) :
    RS17Formula.evalAny cs x = cs.any (fun g => g.eval x) := by
  induction cs with
  | nil => rfl
  | cons g gs ih => simp [RS17Formula.evalAny, ih]

/-- `evalCount` matches `List.countP` on child evaluations. -/
theorem RS17Formula.evalCount_eq_countP {n p : Nat} (cs : List (RS17Formula n p)) (x : Cube n) :
    RS17Formula.evalCount cs x = cs.countP (fun g => g.eval x) := by
  induction cs with
  | nil => rfl
  | cons g gs ih =>
    simp only [RS17Formula.evalCount, List.countP_cons, ih]
    cases g.eval x <;> simp [Nat.add_comm]

mutual
  /-- Formula leaf size, clamped below at `1` so empty gates still satisfy `1 ≤ F.leafSize`. -/
  def RS17Formula.leafSize {n p : Nat} (F : RS17Formula n p) : Nat :=
    match F with
    | .const _ => 1
    | .var _ => 1
    | .not G => RS17Formula.leafSize G
    | .bigAnd cs => max 1 (RS17Formula.leafSizeSum cs)
    | .bigOr cs => max 1 (RS17Formula.leafSizeSum cs)
    | .modP cs => max 1 (RS17Formula.leafSizeSum cs)

  /-- Sum of child leaf sizes. -/
  def RS17Formula.leafSizeSum {n p : Nat} (cs : List (RS17Formula n p)) : Nat :=
    match cs with
    | [] => 0
    | g :: gs => RS17Formula.leafSize g + RS17Formula.leafSizeSum gs
end

/-- Every `RS17Formula` has `leafSize ≥ 1`. -/
theorem RS17Formula.one_le_leafSize {n p : Nat} (F : RS17Formula n p) : 1 ≤ F.leafSize := by
  induction F using RS17Formula.ind with
  | hconst _ => simp [RS17Formula.leafSize]
  | hvar _ => simp [RS17Formula.leafSize]
  | hnot _ ih => exact ih
  | hbigAnd _ _ => simp [RS17Formula.leafSize]
  | hbigOr _ _ => simp [RS17Formula.leafSize]
  | hmodP _ _ => simp [RS17Formula.leafSize]

private theorem leafSize_le_leafSizeSum {n p : Nat} (cs : List (RS17Formula n p))
    (g : RS17Formula n p) (hg : g ∈ cs) :
    g.leafSize ≤ RS17Formula.leafSizeSum cs := by
  induction cs with
  | nil => cases hg
  | cons a rest ih =>
    simp only [List.mem_cons] at hg
    simp only [RS17Formula.leafSizeSum]
    rcases hg with rfl | hg'
    · omega
    · have := ih hg'; omega

mutual
  /-- Formula depth (`const`/`var` have depth `0`; `not` preserves depth; `bigAnd`/`bigOr`/`modP`
  add `1` to the maximum child depth). -/
  def RS17Formula.depth {n p : Nat} (F : RS17Formula n p) : Nat :=
    match F with
    | .const _ => 0
    | .var _ => 0
    | .not G => RS17Formula.depth G
    | .bigAnd cs => 1 + RS17Formula.depthMax cs
    | .bigOr cs => 1 + RS17Formula.depthMax cs
    | .modP cs => 1 + RS17Formula.depthMax cs

  /-- Maximum depth over a child formula list. -/
  def RS17Formula.depthMax {n p : Nat} (cs : List (RS17Formula n p)) : Nat :=
    match cs with
    | [] => 0
    | g :: gs => max (RS17Formula.depth g) (RS17Formula.depthMax gs)
end

private theorem depth_le_depthMax {n p : Nat} (cs : List (RS17Formula n p))
    (g : RS17Formula n p) (hg : g ∈ cs) : g.depth ≤ RS17Formula.depthMax cs := by
  induction cs with
  | nil => cases hg
  | cons a rest ih =>
    simp only [List.mem_cons] at hg
    simp only [RS17Formula.depthMax]
    rcases hg with rfl | hg'
    · exact le_max_left _ _
    · exact le_trans (ih hg') (le_max_right _ _)

private theorem child_depth_lt_bigAnd {n p : Nat} {cs : List (RS17Formula n p)}
    {g : RS17Formula n p} (hg : g ∈ cs) : g.depth < (RS17Formula.bigAnd cs).depth := by
  have := depth_le_depthMax cs g hg
  change g.depth < 1 + RS17Formula.depthMax cs
  omega

private theorem child_depth_lt_bigOr {n p : Nat} {cs : List (RS17Formula n p)}
    {g : RS17Formula n p} (hg : g ∈ cs) : g.depth < (RS17Formula.bigOr cs).depth := by
  have := depth_le_depthMax cs g hg
  change g.depth < 1 + RS17Formula.depthMax cs
  omega

private theorem child_depth_lt_modP {n p : Nat} {cs : List (RS17Formula n p)}
    {g : RS17Formula n p} (hg : g ∈ cs) : g.depth < (RS17Formula.modP cs).depth := by
  have := depth_le_depthMax cs g hg
  change g.depth < 1 + RS17Formula.depthMax cs
  omega

private theorem list_foldl_max_ge (l : List Nat) (init : Nat) :
    init ≤ l.foldl max init ∧ ∀ a ∈ l, a ≤ l.foldl max init := by
  induction l generalizing init with
  | nil => exact ⟨le_rfl, fun _ h => by cases h⟩
  | cons x xs ih =>
    have h := ih (max init x)
    refine ⟨le_trans (le_max_left _ _) h.1, fun a ha => ?_⟩
    simp only [List.mem_cons] at ha
    rcases ha with rfl | hmem
    · exact le_trans (le_max_right _ _) h.1
    · exact h.2 a hmem

private theorem list_foldl_max_le (l : List Nat) (init bound : Nat)
    (hi : init ≤ bound) (hl : ∀ a ∈ l, a ≤ bound) :
    l.foldl max init ≤ bound := by
  induction l generalizing init with
  | nil => exact hi
  | cons x xs ih =>
    exact ih (max init x) (max_le hi (hl x (by simp))) (fun a ha => hl a (by simp [ha]))

/-- Untyped DAG gate descriptor with natural-number wire references, used as an intermediate
representation when compiling `RS17Formula` into `AC0pDagCircuit`. -/
private inductive RawGateOp where
  | const (b : Bool)
  | not (w : Nat)
  | bigOr (ws : List Nat)
  | bigAnd (ws : List Nat)
  | modP (ws : List Nat)

private def RawGateOp.valid (bound : Nat) : RawGateOp → Prop
  | .const _ => True
  | .not w => w < bound
  | .bigOr ws | .bigAnd ws | .modP ws => ∀ w ∈ ws, w < bound

private def RawGateOp.nodup : RawGateOp → Prop
  | .modP ws => ws.Nodup
  | _ => True

private def RawGateOp.eval (p : Nat) (wireVal : Nat → Bool) : RawGateOp → Bool
  | .const b => b
  | .not w => !(wireVal w)
  | .bigOr ws => ws.any wireVal
  | .bigAnd ws => ws.all wireVal
  | .modP ws => decide ((ws.countP wireVal) % p ≠ 0)

private def RawGateOp.depth (wireDepth : Nat → Nat) : RawGateOp → Nat
  | .const _ => 0
  | .not w => wireDepth w
  | .bigOr ws | .bigAnd ws | .modP ws => 1 + (ws.map wireDepth).foldl max 0

private def rawEvalWires (n p : Nat) (ops : List RawGateOp) (x : Cube n) (w : Nat) : Bool :=
  if h : w < n then
    x ⟨w, h⟩
  else
    match ops[w - n]? with
    | some g => g.eval p (fun u => if _ : u < w then rawEvalWires n p ops x u else false)
    | none => false
termination_by w

private def rawWireDepth (n : Nat) (ops : List RawGateOp) (w : Nat) : Nat :=
  if _ : w < n then
    0
  else
    match ops[w - n]? with
    | some g => g.depth (fun u => if _ : u < w then rawWireDepth n ops u else 0)
    | none => 0
termination_by w

private def compileRaw (n p base : Nat) : RS17Formula n p → List RawGateOp × Nat
  | .const b => ([.const b], n + base)
  | .var i => ([.not i.val, .not (n + base)], n + base + 1)
  | .not F =>
    let (ops, w) := compileRaw n p base F
    (ops ++ [.not w], n + base + ops.length)
  | .bigAnd cs =>
    let (ops, ws) := compileRawList n p base cs
    (ops ++ [.bigAnd ws], n + base + ops.length)
  | .bigOr cs =>
    let (ops, ws) := compileRawList n p base cs
    (ops ++ [.bigOr ws], n + base + ops.length)
  | .modP cs =>
    let (ops, ws) := compileRawList n p base cs
    (ops ++ [.modP ws], n + base + ops.length)
where
  compileRawList (n p base : Nat) : List (RS17Formula n p) → List RawGateOp × List Nat
    | [] => ([], [])
    | g :: gs =>
      let (ops1, w1) := compileRaw n p base g
      let (ops2, ws2) := compileRawList n p (base + ops1.length) gs
      (ops1 ++ ops2, w1 :: ws2)

private theorem compileRaw_spec_aux (n p : Nat) :
    (∀ (F : RS17Formula n p) (base : Nat),
      let r := compileRaw n p base F
      n + base ≤ r.2 ∧ r.2 = n + base + r.1.length - 1 ∧ 1 ≤ r.1.length ∧
      (∀ (i : Nat) (hi : i < r.1.length), r.1[i].valid (n + base + i) ∧ r.1[i].nodup)) ∧
    (∀ (cs : List (RS17Formula n p)) (base : Nat),
      let r := compileRaw.compileRawList n p base cs
      (∀ w ∈ r.2, n + base ≤ w ∧ w < n + base + r.1.length) ∧
      r.2.Nodup ∧ r.2.length = cs.length ∧
      (∀ (i : Nat) (hi : i < r.1.length), r.1[i].valid (n + base + i) ∧ r.1[i].nodup)) := by
  suffices h :
      ∀ (F : RS17Formula n p), (∀ (base : Nat),
        let r := compileRaw n p base F
        n + base ≤ r.2 ∧ r.2 = n + base + r.1.length - 1 ∧ 1 ≤ r.1.length ∧
        (∀ (i : Nat) (hi : i < r.1.length), r.1[i].valid (n + base + i) ∧ r.1[i].nodup)) by
    refine ⟨h, ?_⟩
    intro cs
    induction cs with
    | nil => intro base; simp [compileRaw.compileRawList]
    | cons g gs ih =>
      intro base
      dsimp only [compileRaw.compileRawList]
      have hg := h g base
      have hgs := ih (base + (compileRaw n p base g).1.length)
      dsimp only at hg hgs
      set r1 := compileRaw n p base g
      set r2 := compileRaw.compileRawList n p (base + r1.1.length) gs
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro w hw
        simp only [List.mem_cons] at hw
        rcases hw with rfl | hw2
        · exact ⟨hg.1, by simp only [List.length_append]; omega⟩
        · have hw2_b := hgs.1 w hw2
          simp only [List.length_append]
          omega
      · rw [List.nodup_cons]
        refine ⟨fun hmem => ?_, hgs.2.1⟩
        have hw1_lt : r1.2 < n + (base + r1.1.length) := by omega
        have hw1_ge := (hgs.1 r1.2 hmem).1
        omega
      · simp [hgs.2.2.1]
      · intro i hi
        rw [List.length_append] at hi
        by_cases hi1 : i < r1.1.length
        · rw [List.getElem_append_left hi1]
          exact hg.2.2.2 i hi1
        · have hi2 : i - r1.1.length < r2.1.length := by omega
          rw [List.getElem_append_right (Nat.le_of_not_lt hi1)]
          have hv := hgs.2.2.2 (i - r1.1.length) hi2
          have heq : n + (base + r1.1.length) + (i - r1.1.length) = n + base + i := by omega
          rwa [heq] at hv
  intro F
  induction F using RS17Formula.ind with
  | hconst b =>
    intro base
    simp [compileRaw, RawGateOp.valid, RawGateOp.nodup]
  | hvar i =>
    intro base
    dsimp only [compileRaw]
    refine ⟨by omega, by simp, by simp, fun idx hi => ?_⟩
    simp only [List.length_cons, List.length_nil] at hi
    rcases (show idx = 0 ∨ idx = 1 by omega) with rfl | rfl
    · simp only [List.getElem_cons_zero, RawGateOp.valid, RawGateOp.nodup]
      have hi_lt : i.val < n + base + 0 := by have := i.isLt; omega
      exact ⟨hi_lt, trivial⟩
    · simp only [List.getElem_cons_succ, List.getElem_cons_zero, RawGateOp.valid, RawGateOp.nodup]
      exact ⟨by omega, trivial⟩
  | hnot G ih =>
    intro base
    have hG := ih base
    dsimp only [compileRaw] at hG ⊢
    set r1 := compileRaw n p base G
    refine ⟨by omega, by simp only [List.length_append, List.length_singleton]; omega,
      by simp, fun i hi => ?_⟩
    simp only [List.length_append, List.length_singleton] at hi
    by_cases hi1 : i < r1.1.length
    · rw [List.getElem_append_left hi1]
      exact hG.2.2.2 i hi1
    · have hi_eq : i = r1.1.length := by omega
      subst hi_eq
      rw [List.getElem_append_right (le_refl _)]
      simp only [Nat.sub_self, List.getElem_cons_zero, RawGateOp.valid, RawGateOp.nodup]
      exact ⟨by omega, trivial⟩
  | hbigAnd cs ih | hbigOr cs ih | hmodP cs ih =>
    all_goals
      intro base
      have hlist : ∀ (base0 : Nat),
          let r := compileRaw.compileRawList n p base0 cs
          (∀ w ∈ r.2, n + base0 ≤ w ∧ w < n + base0 + r.1.length) ∧
          r.2.Nodup ∧ r.2.length = cs.length ∧
          (∀ (i : Nat) (hi : i < r.1.length), r.1[i].valid (n + base0 + i) ∧ r.1[i].nodup) := by
        clear base
        induction cs with
        | nil => intro base0; simp [compileRaw.compileRawList]
        | cons g gs ihgs =>
          intro base0
          have hg := ih g (by simp) base0
          have hgs := ihgs (fun a ha => ih a (by simp [ha]))
            (base0 + (compileRaw n p base0 g).1.length)
          dsimp only [compileRaw.compileRawList] at hg hgs ⊢
          set r1 := compileRaw n p base0 g
          set r2 := compileRaw.compileRawList n p (base0 + r1.1.length) gs
          refine ⟨?_, ?_, ?_, ?_⟩
          · intro w hw
            simp only [List.mem_cons] at hw
            rcases hw with rfl | hw2
            · exact ⟨hg.1, by simp only [List.length_append]; omega⟩
            · have hw2_b := hgs.1 w hw2
              simp only [List.length_append]
              omega
          · rw [List.nodup_cons]
            refine ⟨fun hmem => ?_, hgs.2.1⟩
            have hw1_lt : r1.2 < n + (base0 + r1.1.length) := by omega
            have hw1_ge := (hgs.1 r1.2 hmem).1
            omega
          · simp [hgs.2.2.1]
          · intro i hi
            rw [List.length_append] at hi
            by_cases hi1 : i < r1.1.length
            · rw [List.getElem_append_left hi1]
              exact hg.2.2.2 i hi1
            · have hi2 : i - r1.1.length < r2.1.length := by omega
              rw [List.getElem_append_right (Nat.le_of_not_lt hi1)]
              have hv := hgs.2.2.2 (i - r1.1.length) hi2
              have heq : n + (base0 + r1.1.length) + (i - r1.1.length) = n + base0 + i := by
                omega
              rwa [heq] at hv
      have hr := hlist base
      dsimp only [compileRaw] at hr ⊢
      set r1 := compileRaw.compileRawList n p base cs
      refine ⟨by omega, by simp only [List.length_append, List.length_singleton]; omega,
        by simp, fun i hi => ?_⟩
      simp only [List.length_append, List.length_singleton] at hi
      by_cases hi1 : i < r1.1.length
      · rw [List.getElem_append_left hi1]
        exact hr.2.2.2 i hi1
      · have hi_eq : i = r1.1.length := by omega
        subst hi_eq
        rw [List.getElem_append_right (le_refl _)]
        simp only [Nat.sub_self, List.getElem_cons_zero, RawGateOp.valid, RawGateOp.nodup]
        refine ⟨fun w hw => (hr.1 w hw).2, ?_⟩
        first
        | trivial
        | exact hr.2.1

private theorem rawList_any_congr {α : Type*} {l : List α} {f g : α → Bool}
    (h : ∀ x ∈ l, f x = g x) : l.any f = l.any g := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.any_cons, h a (by simp), ih (fun x hx => h x (by simp [hx]))]

private theorem rawList_all_congr {α : Type*} {l : List α} {f g : α → Bool}
    (h : ∀ x ∈ l, f x = g x) : l.all f = l.all g := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.all_cons, h a (by simp), ih (fun x hx => h x (by simp [hx]))]

private theorem rawEvalWires_prefix {n p : Nat} (ops pre post : List RawGateOp)
    (hvalid : ∀ i (hi : i < ops.length), ops[i].valid (n + pre.length + i))
    (x : Cube n) (w : Nat) (hw : w < n + pre.length + ops.length)
    (hpre : ∀ i (hi : i < pre.length), pre[i].valid (n + i)) :
    rawEvalWires n p (pre ++ ops ++ post) x w = rawEvalWires n p (pre ++ ops) x w := by
  induction w using Nat.strong_induction_on with
  | h m ih =>
    by_cases hlt : m < n
    · unfold rawEvalWires
      simp [hlt]
    · unfold rawEvalWires
      simp only [hlt, ↓reduceDIte]
      have hidx : m - n < (pre ++ ops).length := by rw [List.length_append]; omega
      have hget : (pre ++ ops ++ post)[m - n]? = (pre ++ ops)[m - n]? := by
        rw [List.getElem?_append_left hidx]
      rw [hget, List.getElem?_eq_getElem hidx]
      dsimp only
      have hval_m : (pre ++ ops)[m - n].valid m := by
        by_cases hp : m - n < pre.length
        · rw [List.getElem_append_left hp]
          have hv := hpre (m - n) hp
          have heq : n + (m - n) = m := by omega
          rwa [heq] at hv
        · have ho : m - n - pre.length < ops.length := by rw [List.length_append] at hidx; omega
          rw [List.getElem_append_right (Nat.le_of_not_lt hp)]
          have hv := hvalid (m - n - pre.length) ho
          have heq : n + pre.length + (m - n - pre.length) = m := by omega
          rwa [heq] at hv
      cases hg : (pre ++ ops)[m - n] with
      | const b => rfl
      | not u =>
        rw [hg] at hval_m
        have hu : u < m := hval_m
        simp only [RawGateOp.eval, hu, ↓reduceDIte]
        congr 1
        exact ih u hu (by omega)
      | bigOr ws =>
        rw [hg] at hval_m
        simp only [RawGateOp.eval]
        apply rawList_any_congr
        intro u hu
        have hlt_u : u < m := hval_m u hu
        simp only [hlt_u, ↓reduceDIte]
        exact ih u hlt_u (by omega)
      | bigAnd ws =>
        rw [hg] at hval_m
        simp only [RawGateOp.eval]
        apply rawList_all_congr
        intro u hu
        have hlt_u : u < m := hval_m u hu
        simp only [hlt_u, ↓reduceDIte]
        exact ih u hlt_u (by omega)
      | modP ws =>
        rw [hg] at hval_m
        simp only [RawGateOp.eval]
        refine congrArg (fun k => decide (k % p ≠ 0)) (List.countP_congr fun u hu => ?_)
        have hlt_u : u < m := hval_m u hu
        simp only [hlt_u, ↓reduceDIte, ih u hlt_u (by omega)]

private theorem rawWireDepth_prefix {n : Nat} (ops pre post : List RawGateOp)
    (hvalid : ∀ i (hi : i < ops.length), ops[i].valid (n + pre.length + i))
    (w : Nat) (hw : w < n + pre.length + ops.length)
    (hpre : ∀ i (hi : i < pre.length), pre[i].valid (n + i)) :
    rawWireDepth n (pre ++ ops ++ post) w = rawWireDepth n (pre ++ ops) w := by
  induction w using Nat.strong_induction_on with
  | h m ih =>
    by_cases hlt : m < n
    · unfold rawWireDepth
      simp [hlt]
    · unfold rawWireDepth
      simp only [hlt, ↓reduceDIte]
      have hidx : m - n < (pre ++ ops).length := by rw [List.length_append]; omega
      have hget : (pre ++ ops ++ post)[m - n]? = (pre ++ ops)[m - n]? := by
        rw [List.getElem?_append_left hidx]
      rw [hget, List.getElem?_eq_getElem hidx]
      dsimp only
      have hval_m : (pre ++ ops)[m - n].valid m := by
        by_cases hp : m - n < pre.length
        · rw [List.getElem_append_left hp]
          have hv := hpre (m - n) hp
          have heq : n + (m - n) = m := by omega
          rwa [heq] at hv
        · have ho : m - n - pre.length < ops.length := by rw [List.length_append] at hidx; omega
          rw [List.getElem_append_right (Nat.le_of_not_lt hp)]
          have hv := hvalid (m - n - pre.length) ho
          have heq : n + pre.length + (m - n - pre.length) = m := by omega
          rwa [heq] at hv
      cases hg : (pre ++ ops)[m - n] with
      | const b => rfl
      | not u =>
        rw [hg] at hval_m
        have hu : u < m := hval_m
        simp only [RawGateOp.depth, hu, ↓reduceDIte]
        exact ih u hu (by omega)
      | bigOr ws | bigAnd ws | modP ws =>
        all_goals
          rw [hg] at hval_m
          simp only [RawGateOp.depth]
          congr 2
          apply List.map_congr_left
          intro u hu
          have hlt_u : u < m := hval_m u hu
          simp only [hlt_u, ↓reduceDIte]
          exact ih u hlt_u (by omega)

private theorem list_foldl_max_eq_depthMax {n p : Nat} (cs : List (RS17Formula n p)) :
    (cs.map (fun g => g.depth)).foldl max 0 = RS17Formula.depthMax cs := by
  suffices h : ∀ (l : List (RS17Formula n p)) (init : Nat),
      (l.map RS17Formula.depth).foldl max init = max init (RS17Formula.depthMax l) by
    simpa using h cs 0
  intro l
  induction l with
  | nil => intro init; simp [RS17Formula.depthMax]
  | cons a rest ih =>
    intro init
    simp only [List.map_cons, List.foldl_cons, RS17Formula.depthMax]
    rw [ih (max init a.depth), max_assoc]

private theorem compileRaw_eval_and_depth (n p : Nat) :
    ∀ (F : RS17Formula n p) (pre post : List RawGateOp)
      (_hpre : ∀ i (hi : i < pre.length), pre[i].valid (n + i)) (x : Cube n),
      let r := compileRaw n p pre.length F
      rawEvalWires n p (pre ++ r.1 ++ post) x r.2 = F.eval x ∧
      rawWireDepth n (pre ++ r.1 ++ post) r.2 = F.depth := by
  intro F
  induction F using RS17Formula.ind with
  | hconst b =>
    intro pre post hpre x
    have hr := (compileRaw_spec_aux n p).1 (.const b) pre.length
    dsimp only [compileRaw] at hr ⊢
    constructor
    · rw [rawEvalWires_prefix _ pre post (fun i hi => (hr.2.2.2 i hi).1) x _
        (by dsimp; omega) hpre]
      conv_lhs => unfold rawEvalWires
      have hge : ¬ n + pre.length < n := by omega
      simp [hge, RawGateOp.eval, RS17Formula.eval]
    · rw [rawWireDepth_prefix _ pre post (fun i hi => (hr.2.2.2 i hi).1) _
        (by dsimp; omega) hpre]
      conv_lhs => unfold rawWireDepth
      have hge : ¬ n + pre.length < n := by omega
      simp [hge, RawGateOp.depth, RS17Formula.depth]
  | hvar i =>
    intro pre post hpre x
    have hr := (compileRaw_spec_aux n p).1 (.var i) pre.length
    dsimp only [compileRaw] at hr ⊢
    have h0 : rawEvalWires n p (pre ++ [.not i.val, .not (n + pre.length)]) x
        (n + pre.length) = !(x i) := by
      conv_lhs => unfold rawEvalWires
      have hge : ¬ n + pre.length < n := by omega
      simp only [hge, ↓reduceDIte, Nat.add_sub_cancel_left, List.getElem?_append_right (le_refl _),
        Nat.sub_self, List.getElem?_cons_zero]
      have hi_lt : i.val < n + pre.length := by omega
      simp only [RawGateOp.eval, hi_lt, ↓reduceDIte]
      conv_lhs => arg 1; unfold rawEvalWires
      simp [i.isLt]
    have hd0 : rawWireDepth n (pre ++ [.not i.val, .not (n + pre.length)])
        (n + pre.length) = 0 := by
      conv_lhs => unfold rawWireDepth
      have hge : ¬ n + pre.length < n := by omega
      simp only [hge, ↓reduceDIte, Nat.add_sub_cancel_left, List.getElem?_append_right (le_refl _),
        Nat.sub_self, List.getElem?_cons_zero]
      have hi_lt : i.val < n + pre.length := by omega
      simp only [RawGateOp.depth, hi_lt, ↓reduceDIte]
      conv_lhs => unfold rawWireDepth
      simp [i.isLt]
    constructor
    · rw [rawEvalWires_prefix _ pre post (fun i hi => (hr.2.2.2 i hi).1) x _
        (by dsimp; omega) hpre]
      conv_lhs => unfold rawEvalWires
      have hge : ¬ n + pre.length + 1 < n := by omega
      simp only [hge, ↓reduceDIte]
      have hidx : n + pre.length + 1 - n = pre.length + 1 := by omega
      rw [hidx, List.getElem?_append_right (by omega),
        show pre.length + 1 - pre.length = 1 by omega]
      simp only [List.getElem?_cons_succ, List.getElem?_cons_zero]
      have hlt : n + pre.length < n + pre.length + 1 := by omega
      simp only [RawGateOp.eval, hlt, ↓reduceDIte, h0, Bool.not_not, RS17Formula.eval]
    · rw [rawWireDepth_prefix _ pre post (fun i hi => (hr.2.2.2 i hi).1) _
        (by dsimp; omega) hpre]
      conv_lhs => unfold rawWireDepth
      have hge : ¬ n + pre.length + 1 < n := by omega
      simp only [hge, ↓reduceDIte]
      have hidx : n + pre.length + 1 - n = pre.length + 1 := by omega
      rw [hidx, List.getElem?_append_right (by omega),
        show pre.length + 1 - pre.length = 1 by omega]
      simp only [List.getElem?_cons_succ, List.getElem?_cons_zero]
      have hlt : n + pre.length < n + pre.length + 1 := by omega
      simp only [RawGateOp.depth, hlt, ↓reduceDIte, hd0, RS17Formula.depth]
  | hnot G ih =>
    intro pre post hpre x
    have hr := (compileRaw_spec_aux n p).1 (.not G) pre.length
    dsimp only [compileRaw] at hr ⊢
    set rG := compileRaw n p pre.length G
    have ihG_pre : rawEvalWires n p (pre ++ (rG.1 ++ [.not rG.2])) x rG.2 = G.eval x ∧
        rawWireDepth n (pre ++ (rG.1 ++ [.not rG.2])) rG.2 = G.depth := by
      have h1 := ih pre [.not rG.2] hpre x
      simpa [List.append_assoc] using h1
    constructor
    · rw [rawEvalWires_prefix _ pre post (fun i hi => (hr.2.2.2 i hi).1) x _
        (by simp only [List.length_append, List.length_singleton]; omega) hpre]
      conv_lhs => unfold rawEvalWires
      have hge : ¬ n + pre.length + rG.1.length < n := by omega
      simp only [hge, ↓reduceDIte]
      have hidx : n + pre.length + rG.1.length - n = (pre ++ rG.1).length := by
        rw [List.length_append]; omega
      rw [hidx, ← List.append_assoc, List.getElem?_append_right (le_refl _),
        Nat.sub_self, List.getElem?_cons_zero]
      have hrG_eq : rG = compileRaw n p pre.length G := rfl
      have hlt : rG.2 < n + pre.length + rG.1.length := by
        have hG := (compileRaw_spec_aux n p).1 G pre.length
        rw [← hrG_eq] at hG
        omega
      simp only [RawGateOp.eval, hlt, ↓reduceDIte, List.append_assoc]
      rw [ihG_pre.1, RS17Formula.eval]
    · rw [rawWireDepth_prefix _ pre post (fun i hi => (hr.2.2.2 i hi).1) _
        (by simp only [List.length_append, List.length_singleton]; omega) hpre]
      conv_lhs => unfold rawWireDepth
      have hge : ¬ n + pre.length + rG.1.length < n := by omega
      simp only [hge, ↓reduceDIte]
      have hidx : n + pre.length + rG.1.length - n = (pre ++ rG.1).length := by
        rw [List.length_append]; omega
      rw [hidx, ← List.append_assoc, List.getElem?_append_right (le_refl _),
        Nat.sub_self, List.getElem?_cons_zero]
      have hrG_eq : rG = compileRaw n p pre.length G := rfl
      have hlt : rG.2 < n + pre.length + rG.1.length := by
        have hG := (compileRaw_spec_aux n p).1 G pre.length
        rw [← hrG_eq] at hG
        omega
      simp only [RawGateOp.depth, hlt, ↓reduceDIte, List.append_assoc]
      rw [ihG_pre.2, RS17Formula.depth]
  | hbigAnd cs ih =>
    intro pre post hpre x
    have hlist : ∀ (cs0 : List (RS17Formula n p)) (pre0 post0 : List RawGateOp),
        (∀ g ∈ cs0, ∀ pre1 post1,
          (∀ i (hi : i < pre1.length), pre1[i].valid (n + i)) →
          rawEvalWires n p (pre1 ++ (compileRaw n p pre1.length g).1 ++ post1) x
            (compileRaw n p pre1.length g).2 = g.eval x ∧
          rawWireDepth n (pre1 ++ (compileRaw n p pre1.length g).1 ++ post1)
            (compileRaw n p pre1.length g).2 = g.depth) →
        (∀ i (hi : i < pre0.length), pre0[i].valid (n + i)) →
        let rl := compileRaw.compileRawList n p pre0.length cs0
        rl.2.map (rawEvalWires n p (pre0 ++ rl.1 ++ post0) x) = cs0.map (fun g => g.eval x) ∧
        rl.2.map (rawWireDepth n (pre0 ++ rl.1 ++ post0)) = cs0.map RS17Formula.depth := by
      intro cs0
      induction cs0 with
      | nil => intro pre0 post0 _ _; simp [compileRaw.compileRawList]
      | cons g gs ihgs =>
        intro pre0 post0 hrec hpre0
        set r1 := compileRaw n p pre0.length g
        set r2 := compileRaw.compileRawList n p (pre0.length + r1.1.length) gs
        have hg_spec := (compileRaw_spec_aux n p).1 g pre0.length
        have hr1_len : r1.1.length = (compileRaw n p pre0.length g).1.length := rfl
        have hpre1 : ∀ i (hi : i < (pre0 ++ r1.1).length), (pre0 ++ r1.1)[i].valid (n + i) := by
          intro i hi
          rw [List.length_append] at hi
          by_cases hip : i < pre0.length
          · rw [List.getElem_append_left hip]; exact hpre0 i hip
          · have hi_sub : i - pre0.length < (compileRaw n p pre0.length g).1.length := by
              rw [← hr1_len]; omega
            rw [List.getElem_append_right (Nat.le_of_not_lt hip)]
            have hv := (hg_spec.2.2.2 (i - pre0.length) hi_sub).1
            have heq : n + pre0.length + (i - pre0.length) = n + i := by omega
            rwa [heq] at hv
        have hg_ed := hrec g (by simp) pre0 (r2.1 ++ post0) hpre0
        have hgs_ed := ihgs (pre0 ++ r1.1) post0 (fun a ha => hrec a (by simp [ha])) hpre1
        dsimp only [compileRaw.compileRawList]
        have hlen1 : (pre0 ++ r1.1).length = pre0.length + r1.1.length := List.length_append
        rw [hlen1] at hgs_ed
        have hassoc : pre0 ++ (r1.1 ++ r2.1) ++ post0 = pre0 ++ r1.1 ++ (r2.1 ++ post0) := by
          simp only [List.append_assoc]
        have hassoc2 : pre0 ++ (r1.1 ++ r2.1) ++ post0 = (pre0 ++ r1.1) ++ r2.1 ++ post0 := by
          simp only [List.append_assoc]
        constructor
        · simp only [List.map_cons]; congr 1
          · rw [hassoc]; exact hg_ed.1
          · rw [hassoc2]; exact hgs_ed.1
        · simp only [List.map_cons]; congr 1
          · rw [hassoc]; exact hg_ed.2
          · rw [hassoc2]; exact hgs_ed.2
    have hr := (compileRaw_spec_aux n p).2 cs pre.length
    have htop := (compileRaw_spec_aux n p).1 (.bigAnd cs) pre.length
    dsimp only [compileRaw] at htop hr ⊢
    set rl := compileRaw.compileRawList n p pre.length cs
    have hed := hlist cs pre [.bigAnd rl.2] (fun g hg pre1 post1 hpre1 =>
      ih g hg pre1 post1 hpre1 x) hpre
    have hev_list : rl.2.map (rawEvalWires n p (pre ++ rl.1 ++ [.bigAnd rl.2]) x) =
        cs.map (fun g => g.eval x) := by simpa [List.append_assoc] using hed.1
    have hdep_list : rl.2.map (rawWireDepth n (pre ++ rl.1 ++ [.bigAnd rl.2])) =
        cs.map RS17Formula.depth := by simpa [List.append_assoc] using hed.2
    constructor
    · rw [rawEvalWires_prefix _ pre post (fun i hi => (htop.2.2.2 i hi).1) x _
        (by simp only [List.length_append, List.length_singleton]; omega) hpre]
      conv_lhs => unfold rawEvalWires
      have hge : ¬ n + pre.length + rl.1.length < n := by omega
      simp only [hge, ↓reduceDIte]
      have hidx : n + pre.length + rl.1.length - n = (pre ++ rl.1).length := by
        rw [List.length_append]; omega
      rw [hidx, ← List.append_assoc, List.getElem?_append_right (le_refl _),
        Nat.sub_self, List.getElem?_cons_zero]
      simp only [RawGateOp.eval]
      have hev_congr : rl.2.all (fun u =>
          if _ : u < n + pre.length + rl.1.length then
            rawEvalWires n p (pre ++ rl.1 ++ [.bigAnd rl.2]) x u else false) =
          rl.2.all (rawEvalWires n p (pre ++ rl.1 ++ [.bigAnd rl.2]) x) :=
        rawList_all_congr (fun w hw => by
          have hwb := (hr.1 w hw).2
          change (if _ : w < n + pre.length + rl.1.length then
              rawEvalWires n p (pre ++ rl.1 ++ [.bigAnd rl.2]) x w else false) = _
          simp only [hwb, ↓reduceDIte])
      rw [hev_congr]
      have hall_map : ∀ {α : Type} (l : List α) (f : α → Bool),
          l.all f = (l.map f).all id := by
        intro α l f
        induction l with
        | nil => rfl
        | cons a t iht => simp only [List.all_cons, List.map_cons, id_eq, iht]
      rw [hall_map rl.2 _, hev_list, ← hall_map cs _, ← RS17Formula.evalAll_eq_all,
        RS17Formula.eval]
    · rw [rawWireDepth_prefix _ pre post (fun i hi => (htop.2.2.2 i hi).1) _
        (by simp only [List.length_append, List.length_singleton]; omega) hpre]
      conv_lhs => unfold rawWireDepth
      have hge : ¬ n + pre.length + rl.1.length < n := by omega
      simp only [hge, ↓reduceDIte]
      have hidx : n + pre.length + rl.1.length - n = (pre ++ rl.1).length := by
        rw [List.length_append]; omega
      rw [hidx, ← List.append_assoc, List.getElem?_append_right (le_refl _),
        Nat.sub_self, List.getElem?_cons_zero]
      simp only [RawGateOp.depth]
      have hdep_congr : rl.2.map (fun u => if _ : u < n + pre.length + rl.1.length then
          rawWireDepth n (pre ++ rl.1 ++ [.bigAnd rl.2]) u else 0) =
          rl.2.map (rawWireDepth n (pre ++ rl.1 ++ [.bigAnd rl.2])) := by
        apply List.map_congr_left
        intro w hw
        have hwb := (hr.1 w hw).2
        simp only [hwb, ↓reduceDIte]
      rw [hdep_congr, hdep_list, list_foldl_max_eq_depthMax, RS17Formula.depth]
  | hbigOr cs ih =>
    intro pre post hpre x
    have hlist : ∀ (cs0 : List (RS17Formula n p)) (pre0 post0 : List RawGateOp),
        (∀ g ∈ cs0, ∀ pre1 post1,
          (∀ i (hi : i < pre1.length), pre1[i].valid (n + i)) →
          rawEvalWires n p (pre1 ++ (compileRaw n p pre1.length g).1 ++ post1) x
            (compileRaw n p pre1.length g).2 = g.eval x ∧
          rawWireDepth n (pre1 ++ (compileRaw n p pre1.length g).1 ++ post1)
            (compileRaw n p pre1.length g).2 = g.depth) →
        (∀ i (hi : i < pre0.length), pre0[i].valid (n + i)) →
        let rl := compileRaw.compileRawList n p pre0.length cs0
        rl.2.map (rawEvalWires n p (pre0 ++ rl.1 ++ post0) x) = cs0.map (fun g => g.eval x) ∧
        rl.2.map (rawWireDepth n (pre0 ++ rl.1 ++ post0)) = cs0.map RS17Formula.depth := by
      intro cs0
      induction cs0 with
      | nil => intro pre0 post0 _ _; simp [compileRaw.compileRawList]
      | cons g gs ihgs =>
        intro pre0 post0 hrec hpre0
        set r1 := compileRaw n p pre0.length g
        set r2 := compileRaw.compileRawList n p (pre0.length + r1.1.length) gs
        have hg_spec := (compileRaw_spec_aux n p).1 g pre0.length
        have hr1_len : r1.1.length = (compileRaw n p pre0.length g).1.length := rfl
        have hpre1 : ∀ i (hi : i < (pre0 ++ r1.1).length), (pre0 ++ r1.1)[i].valid (n + i) := by
          intro i hi
          rw [List.length_append] at hi
          by_cases hip : i < pre0.length
          · rw [List.getElem_append_left hip]; exact hpre0 i hip
          · have hi_sub : i - pre0.length < (compileRaw n p pre0.length g).1.length := by
              rw [← hr1_len]; omega
            rw [List.getElem_append_right (Nat.le_of_not_lt hip)]
            have hv := (hg_spec.2.2.2 (i - pre0.length) hi_sub).1
            have heq : n + pre0.length + (i - pre0.length) = n + i := by omega
            rwa [heq] at hv
        have hg_ed := hrec g (by simp) pre0 (r2.1 ++ post0) hpre0
        have hgs_ed := ihgs (pre0 ++ r1.1) post0 (fun a ha => hrec a (by simp [ha])) hpre1
        dsimp only [compileRaw.compileRawList]
        have hlen1 : (pre0 ++ r1.1).length = pre0.length + r1.1.length := List.length_append
        rw [hlen1] at hgs_ed
        have hassoc : pre0 ++ (r1.1 ++ r2.1) ++ post0 = pre0 ++ r1.1 ++ (r2.1 ++ post0) := by
          simp only [List.append_assoc]
        have hassoc2 : pre0 ++ (r1.1 ++ r2.1) ++ post0 = (pre0 ++ r1.1) ++ r2.1 ++ post0 := by
          simp only [List.append_assoc]
        constructor
        · simp only [List.map_cons]; congr 1
          · rw [hassoc]; exact hg_ed.1
          · rw [hassoc2]; exact hgs_ed.1
        · simp only [List.map_cons]; congr 1
          · rw [hassoc]; exact hg_ed.2
          · rw [hassoc2]; exact hgs_ed.2
    have hr := (compileRaw_spec_aux n p).2 cs pre.length
    have htop := (compileRaw_spec_aux n p).1 (.bigOr cs) pre.length
    dsimp only [compileRaw] at htop hr ⊢
    set rl := compileRaw.compileRawList n p pre.length cs
    have hed := hlist cs pre [.bigOr rl.2] (fun g hg pre1 post1 hpre1 =>
      ih g hg pre1 post1 hpre1 x) hpre
    have hev_list : rl.2.map (rawEvalWires n p (pre ++ rl.1 ++ [.bigOr rl.2]) x) =
        cs.map (fun g => g.eval x) := by simpa [List.append_assoc] using hed.1
    have hdep_list : rl.2.map (rawWireDepth n (pre ++ rl.1 ++ [.bigOr rl.2])) =
        cs.map RS17Formula.depth := by simpa [List.append_assoc] using hed.2
    constructor
    · rw [rawEvalWires_prefix _ pre post (fun i hi => (htop.2.2.2 i hi).1) x _
        (by simp only [List.length_append, List.length_singleton]; omega) hpre]
      conv_lhs => unfold rawEvalWires
      have hge : ¬ n + pre.length + rl.1.length < n := by omega
      simp only [hge, ↓reduceDIte]
      have hidx : n + pre.length + rl.1.length - n = (pre ++ rl.1).length := by
        rw [List.length_append]; omega
      rw [hidx, ← List.append_assoc, List.getElem?_append_right (le_refl _),
        Nat.sub_self, List.getElem?_cons_zero]
      simp only [RawGateOp.eval]
      have hev_congr : rl.2.any (fun u =>
          if _ : u < n + pre.length + rl.1.length then
            rawEvalWires n p (pre ++ rl.1 ++ [.bigOr rl.2]) x u else false) =
          rl.2.any (rawEvalWires n p (pre ++ rl.1 ++ [.bigOr rl.2]) x) :=
        rawList_any_congr (fun w hw => by
          have hwb := (hr.1 w hw).2
          change (if _ : w < n + pre.length + rl.1.length then
              rawEvalWires n p (pre ++ rl.1 ++ [.bigOr rl.2]) x w else false) = _
          simp only [hwb, ↓reduceDIte])
      rw [hev_congr]
      have hany_map : ∀ {α : Type} (l : List α) (f : α → Bool),
          l.any f = (l.map f).any id := by
        intro α l f
        induction l with
        | nil => rfl
        | cons a t iht => simp only [List.any_cons, List.map_cons, id_eq, iht]
      rw [hany_map rl.2 _, hev_list, ← hany_map cs _, ← RS17Formula.evalAny_eq_any,
        RS17Formula.eval]
    · rw [rawWireDepth_prefix _ pre post (fun i hi => (htop.2.2.2 i hi).1) _
        (by simp only [List.length_append, List.length_singleton]; omega) hpre]
      conv_lhs => unfold rawWireDepth
      have hge : ¬ n + pre.length + rl.1.length < n := by omega
      simp only [hge, ↓reduceDIte]
      have hidx : n + pre.length + rl.1.length - n = (pre ++ rl.1).length := by
        rw [List.length_append]; omega
      rw [hidx, ← List.append_assoc, List.getElem?_append_right (le_refl _),
        Nat.sub_self, List.getElem?_cons_zero]
      simp only [RawGateOp.depth]
      have hdep_congr : rl.2.map (fun u => if _ : u < n + pre.length + rl.1.length then
          rawWireDepth n (pre ++ rl.1 ++ [.bigOr rl.2]) u else 0) =
          rl.2.map (rawWireDepth n (pre ++ rl.1 ++ [.bigOr rl.2])) := by
        apply List.map_congr_left
        intro w hw
        have hwb := (hr.1 w hw).2
        simp only [hwb, ↓reduceDIte]
      rw [hdep_congr, hdep_list, list_foldl_max_eq_depthMax, RS17Formula.depth]
  | hmodP cs ih =>
    intro pre post hpre x
    have hlist : ∀ (cs0 : List (RS17Formula n p)) (pre0 post0 : List RawGateOp),
        (∀ g ∈ cs0, ∀ pre1 post1,
          (∀ i (hi : i < pre1.length), pre1[i].valid (n + i)) →
          rawEvalWires n p (pre1 ++ (compileRaw n p pre1.length g).1 ++ post1) x
            (compileRaw n p pre1.length g).2 = g.eval x ∧
          rawWireDepth n (pre1 ++ (compileRaw n p pre1.length g).1 ++ post1)
            (compileRaw n p pre1.length g).2 = g.depth) →
        (∀ i (hi : i < pre0.length), pre0[i].valid (n + i)) →
        let rl := compileRaw.compileRawList n p pre0.length cs0
        rl.2.map (rawEvalWires n p (pre0 ++ rl.1 ++ post0) x) = cs0.map (fun g => g.eval x) ∧
        rl.2.map (rawWireDepth n (pre0 ++ rl.1 ++ post0)) = cs0.map RS17Formula.depth := by
      intro cs0
      induction cs0 with
      | nil => intro pre0 post0 _ _; simp [compileRaw.compileRawList]
      | cons g gs ihgs =>
        intro pre0 post0 hrec hpre0
        set r1 := compileRaw n p pre0.length g
        set r2 := compileRaw.compileRawList n p (pre0.length + r1.1.length) gs
        have hg_spec := (compileRaw_spec_aux n p).1 g pre0.length
        have hr1_len : r1.1.length = (compileRaw n p pre0.length g).1.length := rfl
        have hpre1 : ∀ i (hi : i < (pre0 ++ r1.1).length), (pre0 ++ r1.1)[i].valid (n + i) := by
          intro i hi
          rw [List.length_append] at hi
          by_cases hip : i < pre0.length
          · rw [List.getElem_append_left hip]; exact hpre0 i hip
          · have hi_sub : i - pre0.length < (compileRaw n p pre0.length g).1.length := by
              rw [← hr1_len]; omega
            rw [List.getElem_append_right (Nat.le_of_not_lt hip)]
            have hv := (hg_spec.2.2.2 (i - pre0.length) hi_sub).1
            have heq : n + pre0.length + (i - pre0.length) = n + i := by omega
            rwa [heq] at hv
        have hg_ed := hrec g (by simp) pre0 (r2.1 ++ post0) hpre0
        have hgs_ed := ihgs (pre0 ++ r1.1) post0 (fun a ha => hrec a (by simp [ha])) hpre1
        dsimp only [compileRaw.compileRawList]
        have hlen1 : (pre0 ++ r1.1).length = pre0.length + r1.1.length := List.length_append
        rw [hlen1] at hgs_ed
        have hassoc : pre0 ++ (r1.1 ++ r2.1) ++ post0 = pre0 ++ r1.1 ++ (r2.1 ++ post0) := by
          simp only [List.append_assoc]
        have hassoc2 : pre0 ++ (r1.1 ++ r2.1) ++ post0 = (pre0 ++ r1.1) ++ r2.1 ++ post0 := by
          simp only [List.append_assoc]
        constructor
        · simp only [List.map_cons]; congr 1
          · rw [hassoc]; exact hg_ed.1
          · rw [hassoc2]; exact hgs_ed.1
        · simp only [List.map_cons]; congr 1
          · rw [hassoc]; exact hg_ed.2
          · rw [hassoc2]; exact hgs_ed.2
    have hr := (compileRaw_spec_aux n p).2 cs pre.length
    have htop := (compileRaw_spec_aux n p).1 (.modP cs) pre.length
    dsimp only [compileRaw] at htop hr ⊢
    set rl := compileRaw.compileRawList n p pre.length cs
    have hed := hlist cs pre [.modP rl.2] (fun g hg pre1 post1 hpre1 =>
      ih g hg pre1 post1 hpre1 x) hpre
    have hev_list : rl.2.map (rawEvalWires n p (pre ++ rl.1 ++ [.modP rl.2]) x) =
        cs.map (fun g => g.eval x) := by simpa [List.append_assoc] using hed.1
    have hdep_list : rl.2.map (rawWireDepth n (pre ++ rl.1 ++ [.modP rl.2])) =
        cs.map RS17Formula.depth := by simpa [List.append_assoc] using hed.2
    constructor
    · rw [rawEvalWires_prefix _ pre post (fun i hi => (htop.2.2.2 i hi).1) x _
        (by simp only [List.length_append, List.length_singleton]; omega) hpre]
      conv_lhs => unfold rawEvalWires
      have hge : ¬ n + pre.length + rl.1.length < n := by omega
      simp only [hge, ↓reduceDIte]
      have hidx : n + pre.length + rl.1.length - n = (pre ++ rl.1).length := by
        rw [List.length_append]; omega
      rw [hidx, ← List.append_assoc, List.getElem?_append_right (le_refl _),
        Nat.sub_self, List.getElem?_cons_zero]
      simp only [RawGateOp.eval]
      have hev_congr : rl.2.countP (fun u =>
          if _ : u < n + pre.length + rl.1.length then
            rawEvalWires n p (pre ++ rl.1 ++ [.modP rl.2]) x u else false) =
          rl.2.countP (rawEvalWires n p (pre ++ rl.1 ++ [.modP rl.2]) x) :=
        List.countP_congr (fun w hw => by simp [(hr.1 w hw).2])
      have hcp_map : ∀ {α : Type} (l : List α) (f : α → Bool),
          l.countP f = (l.map f).countP id := by
        intro α l f
        induction l with
        | nil => rfl
        | cons a l ih =>
          simp only [List.countP_cons, List.map_cons, id_eq]
          rw [ih]
      rw [hev_congr, hcp_map rl.2 _, hev_list, ← hcp_map cs _,
        ← RS17Formula.evalCount_eq_countP, RS17Formula.eval]
    · rw [rawWireDepth_prefix _ pre post (fun i hi => (htop.2.2.2 i hi).1) _
        (by simp only [List.length_append, List.length_singleton]; omega) hpre]
      conv_lhs => unfold rawWireDepth
      have hge : ¬ n + pre.length + rl.1.length < n := by omega
      simp only [hge, ↓reduceDIte]
      have hidx : n + pre.length + rl.1.length - n = (pre ++ rl.1).length := by
        rw [List.length_append]; omega
      rw [hidx, ← List.append_assoc, List.getElem?_append_right (le_refl _),
        Nat.sub_self, List.getElem?_cons_zero]
      simp only [RawGateOp.depth]
      have hdep_congr : rl.2.map (fun u => if _ : u < n + pre.length + rl.1.length then
          rawWireDepth n (pre ++ rl.1 ++ [.modP rl.2]) u else 0) =
          rl.2.map (rawWireDepth n (pre ++ rl.1 ++ [.modP rl.2])) := by
        apply List.map_congr_left
        intro w hw
        have hwb := (hr.1 w hw).2
        simp only [hwb, ↓reduceDIte]
      rw [hdep_congr, hdep_list, list_foldl_max_eq_depthMax, RS17Formula.depth]

private noncomputable def rawToAC0pGate {n : Nat} (ops : List RawGateOp)
    (hvalid : ∀ i (hi : i < ops.length), ops[i].valid (n + i))
    (i : Fin ops.length) : AC0pGateOp (n + i.val) :=
  match h : ops[i.val] with
  | .const b => .const b
  | .not u => .not ⟨u, by have hv := hvalid i.val i.isLt; rw [h] at hv; exact hv⟩
  | .bigOr ws =>
    .bigOr (ws.pmap (fun u hu => ⟨u, by have hv := hvalid i.val i.isLt; rw [h] at hv; exact hv u hu⟩)
      (fun _ hu => hu)).toFinset
  | .bigAnd ws =>
    .bigAnd (ws.pmap (fun u hu => ⟨u, by have hv := hvalid i.val i.isLt; rw [h] at hv; exact hv u hu⟩)
      (fun _ hu => hu)).toFinset
  | .modP ws =>
    .modP (ws.pmap (fun u hu => ⟨u, by have hv := hvalid i.val i.isLt; rw [h] at hv; exact hv u hu⟩)
      (fun _ hu => hu)).toFinset

/-- Exact compiler from `RS17Formula n p` into `PNP.Smol93AC0pLinearAlgebraLBTheorem.AC0pDagCircuit n p`
preserving evaluation and depth. -/
noncomputable def RS17Formula.toAC0pDagCircuit {n p : Nat} (F : RS17Formula n p) :
    AC0pDagCircuit n p :=
  let r := compileRaw n p 0 F
  have hspec := (compileRaw_spec_aux n p).1 F 0
  have hvalid : ∀ i (hi : i < r.1.length), r.1[i].valid (n + i) :=
    fun i hi => by simpa using (hspec.2.2.2 i hi).1
  { numGates := r.1.length
    gates := rawToAC0pGate r.1 hvalid
    output := ⟨r.2, by dsimp [r] at hspec ⊢; omega⟩ }

private theorem finset_sup_pmap_eq_foldl {m : Nat} (ws : List Nat)
    (hws : ∀ u ∈ ws, u < m) (f : Nat → Nat) :
    ((ws.pmap (fun u hu => (⟨u, hws u hu⟩ : Fin m)) (fun _ hu => hu)).toFinset).sup
        (fun u => f u.val) =
      (ws.map f).foldl max 0 := by
  apply le_antisymm
  · apply Finset.sup_le
    intro u hu
    rw [List.mem_toFinset, List.mem_pmap] at hu
    rcases hu with ⟨w, hw, rfl⟩
    exact (list_foldl_max_ge (ws.map f) 0).2 (f w) (List.mem_map.mpr ⟨w, hw, rfl⟩)
  · apply list_foldl_max_le _ _ _ (Nat.zero_le _)
    intro y hy
    rcases List.mem_map.mp hy with ⟨w, hw, rfl⟩
    have hmem : (⟨w, hws w hw⟩ : Fin m) ∈
        (ws.pmap (fun u hu => (⟨u, hws u hu⟩ : Fin m)) (fun _ hu => hu)).toFinset := by
      rw [List.mem_toFinset, List.mem_pmap]
      exact ⟨w, hw, rfl⟩
    exact Finset.le_sup (f := fun u : Fin m => f u.val) hmem

private theorem rawToAC0pGate_const {n : Nat} {ops : List RawGateOp}
    {hvalid : ∀ i (hi : i < ops.length), ops[i].valid (n + i)}
    {i : Fin ops.length} {b : Bool} (h : ops[i.val] = .const b) :
    rawToAC0pGate ops hvalid i = .const b := by
  unfold rawToAC0pGate
  split <;> simp_all

private theorem rawToAC0pGate_not {n : Nat} {ops : List RawGateOp}
    {hvalid : ∀ i (hi : i < ops.length), ops[i].valid (n + i)}
    {i : Fin ops.length} {u : Nat} (h : ops[i.val] = .not u) :
    ∃ hu : u < n + i.val, rawToAC0pGate ops hvalid i = .not ⟨u, hu⟩ := by
  have hu : u < n + i.val := by have := hvalid i.val i.isLt; rw [h] at this; exact this
  refine ⟨hu, ?_⟩
  unfold rawToAC0pGate
  split <;> simp_all

private theorem rawToAC0pGate_bigOr {n : Nat} {ops : List RawGateOp}
    {hvalid : ∀ i (hi : i < ops.length), ops[i].valid (n + i)}
    {i : Fin ops.length} {ws : List Nat} (h : ops[i.val] = .bigOr ws) :
    ∃ hws : ∀ u ∈ ws, u < n + i.val,
      rawToAC0pGate ops hvalid i =
        .bigOr (ws.pmap (fun u hu => ⟨u, hws u hu⟩) (fun _ hu => hu)).toFinset := by
  have hws : ∀ u ∈ ws, u < n + i.val := by have := hvalid i.val i.isLt; rw [h] at this; exact this
  refine ⟨hws, ?_⟩
  unfold rawToAC0pGate
  split <;> simp_all
  subst_vars; rfl

private theorem rawToAC0pGate_bigAnd {n : Nat} {ops : List RawGateOp}
    {hvalid : ∀ i (hi : i < ops.length), ops[i].valid (n + i)}
    {i : Fin ops.length} {ws : List Nat} (h : ops[i.val] = .bigAnd ws) :
    ∃ hws : ∀ u ∈ ws, u < n + i.val,
      rawToAC0pGate ops hvalid i =
        .bigAnd (ws.pmap (fun u hu => ⟨u, hws u hu⟩) (fun _ hu => hu)).toFinset := by
  have hws : ∀ u ∈ ws, u < n + i.val := by have := hvalid i.val i.isLt; rw [h] at this; exact this
  refine ⟨hws, ?_⟩
  unfold rawToAC0pGate
  split <;> simp_all
  subst_vars; rfl

private theorem rawToAC0pGate_modP {n : Nat} {ops : List RawGateOp}
    {hvalid : ∀ i (hi : i < ops.length), ops[i].valid (n + i)}
    {i : Fin ops.length} {ws : List Nat} (h : ops[i.val] = .modP ws) :
    ∃ hws : ∀ u ∈ ws, u < n + i.val,
      rawToAC0pGate ops hvalid i =
        .modP (ws.pmap (fun u hu => ⟨u, hws u hu⟩) (fun _ hu => hu)).toFinset := by
  have hws : ∀ u ∈ ws, u < n + i.val := by have := hvalid i.val i.isLt; rw [h] at this; exact this
  refine ⟨hws, ?_⟩
  unfold rawToAC0pGate
  split <;> simp_all
  subst_vars; rfl

private theorem rawToAC0pGate_eval_and_depth {n p : Nat} (ops : List RawGateOp)
    (hvalid : ∀ i (hi : i < ops.length), ops[i].valid (n + i))
    (hnodup : ∀ i (hi : i < ops.length), ops[i].nodup)
    (out : Fin (n + ops.length)) (x : Cube n) :
    let C : AC0pDagCircuit n p :=
      { numGates := ops.length
        gates := rawToAC0pGate ops hvalid
        output := out }
    (∀ w : Fin (n + ops.length), C.evalWire x w = rawEvalWires n p ops x w.val) ∧
    (∀ w : Fin (n + ops.length), C.wireDepth w = rawWireDepth n ops w.val) := by
  intro C
  suffices h : ∀ (m : Nat) (w : Fin (n + ops.length)), w.val = m →
      C.evalWire x w = rawEvalWires n p ops x w.val ∧
      C.wireDepth w = rawWireDepth n ops w.val from
    ⟨fun w => (h w.val w rfl).1, fun w => (h w.val w rfl).2⟩
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro w hwm
    subst hwm
    by_cases hlt : w.val < n
    · constructor
      · unfold AC0pDagCircuit.evalWire rawEvalWires; simp [hlt]
      · unfold AC0pDagCircuit.wireDepth rawWireDepth; simp [hlt]
    · have hi_lt : w.val - n < ops.length := by omega
      let i : Fin ops.length := ⟨w.val - n, hi_lt⟩
      have hraw_get : ops[w.val - n]? = some ops[i.val] := List.getElem?_eq_getElem hi_lt
      have hv := hvalid i.val i.isLt
      have hnd := hnodup i.val i.isLt
      let hlt_fn : ∀ {k : Nat}, k < w.val → k < n + C.numGates :=
        fun hk => Nat.lt_trans hk (by change w.val < n + ops.length; exact w.isLt)
      have hCgate : C.gates ⟨w.val - n, hi_lt⟩ = rawToAC0pGate ops hvalid i := rfl
      unfold AC0pDagCircuit.evalWire AC0pDagCircuit.wireDepth rawEvalWires rawWireDepth
      simp only [hlt, ↓reduceDIte, hraw_get, hCgate]
      have hni_eq : n + i.val = w.val := by dsimp [i]; omega
      cases hg : ops[i.val] with
      | const b =>
        rw [rawToAC0pGate_const hg]
        simp [RawGateOp.eval, RawGateOp.depth]
      | not u =>
        obtain ⟨hu, hgate_eq⟩ := rawToAC0pGate_not hg
        rw [hgate_eq]
        have hu_lt : u < w.val := by omega
        have ihu := ih u hu_lt ⟨u, hlt_fn hu_lt⟩ rfl
        simp only [RawGateOp.eval, RawGateOp.depth, hu_lt, ↓reduceDIte]
        exact ⟨congrArg Bool.not ihu.1, ihu.2⟩
      | bigOr ws =>
        obtain ⟨hws, hgate_eq⟩ := rawToAC0pGate_bigOr hg
        rw [hgate_eq]
        have hmem_eval : ∀ (a : Nat) (ha : a ∈ ws),
            C.evalWire x ⟨a, hlt_fn (by have := hws a ha; omega)⟩ =
              (if _ : a < w.val then rawEvalWires n p ops x a else false) := by
          intro a ha
          have ha_lt : a < w.val := by have := hws a ha; omega
          simp only [ha_lt, ↓reduceDIte]
          exact (ih a ha_lt ⟨a, hlt_fn ha_lt⟩ rfl).1
        constructor
        · simp only [RawGateOp.eval]
          by_cases hex : ws.any (fun u =>
              if _ : u < w.val then rawEvalWires n p ops x u else false)
          · rw [hex, decide_eq_true_iff]
            rcases List.any_eq_true.mp hex with ⟨a, ha, ha_t⟩
            refine ⟨⟨a, hws a ha⟩, ?_, ?_⟩
            · rw [List.mem_toFinset, List.mem_pmap]; exact ⟨a, ha, rfl⟩
            · simpa [hmem_eval a ha] using ha_t
          · have hfalse : ws.any (fun u =>
                if _ : u < w.val then rawEvalWires n p ops x u else false) = false :=
              Bool.eq_false_iff.mpr hex
            rw [hfalse, decide_eq_false_iff_not]
            rintro ⟨u, hu, hu_t⟩
            rw [List.mem_toFinset, List.mem_pmap] at hu
            rcases hu with ⟨a, ha, rfl⟩
            apply hex
            rw [List.any_eq_true]
            exact ⟨a, ha, by simpa [hmem_eval a ha] using hu_t⟩
        · simp only [RawGateOp.depth]
          congr 1
          have h1 : ∀ u ∈ (ws.pmap (fun u hu => (⟨u, hws u hu⟩ : Fin (n + i.val)))
              (fun _ hu => hu)).toFinset,
              C.wireDepth ⟨u.val, hlt_fn (by omega)⟩ =
              (if _ : u.val < w.val then rawWireDepth n ops u.val else 0) := by
            intro u hu
            rw [List.mem_toFinset, List.mem_pmap] at hu
            rcases hu with ⟨a, ha, rfl⟩
            have ha_lt : a < w.val := by have := hws a ha; omega
            simp only [ha_lt, ↓reduceDIte]
            exact (ih a ha_lt ⟨a, hlt_fn ha_lt⟩ rfl).2
          rw [Finset.sup_congr rfl (fun u hu => h1 u hu)]
          exact finset_sup_pmap_eq_foldl ws hws
            (fun u => if _ : u < w.val then rawWireDepth n ops u else 0)
      | bigAnd ws =>
        obtain ⟨hws, hgate_eq⟩ := rawToAC0pGate_bigAnd hg
        rw [hgate_eq]
        have hmem_eval : ∀ (a : Nat) (ha : a ∈ ws),
            C.evalWire x ⟨a, hlt_fn (by have := hws a ha; omega)⟩ =
              (if _ : a < w.val then rawEvalWires n p ops x a else false) := by
          intro a ha
          have ha_lt : a < w.val := by have := hws a ha; omega
          simp only [ha_lt, ↓reduceDIte]
          exact (ih a ha_lt ⟨a, hlt_fn ha_lt⟩ rfl).1
        constructor
        · simp only [RawGateOp.eval]
          by_cases hall : ws.all (fun u =>
              if _ : u < w.val then rawEvalWires n p ops x u else false)
          · rw [hall, decide_eq_true_iff]
            intro u hu
            rw [List.mem_toFinset, List.mem_pmap] at hu
            rcases hu with ⟨a, ha, rfl⟩
            simpa [hmem_eval a ha] using List.all_eq_true.mp hall a ha
          · have hfalse : ws.all (fun u =>
                if _ : u < w.val then rawEvalWires n p ops x u else false) = false :=
              Bool.eq_false_iff.mpr hall
            rw [hfalse, decide_eq_false_iff_not]
            intro hfor
            apply hall
            rw [List.all_eq_true]
            intro a ha
            rw [← hmem_eval a ha]
            exact hfor ⟨a, hws a ha⟩ (by rw [List.mem_toFinset, List.mem_pmap]; exact ⟨a, ha, rfl⟩)
        · simp only [RawGateOp.depth]
          congr 1
          have h1 : ∀ u ∈ (ws.pmap (fun u hu => (⟨u, hws u hu⟩ : Fin (n + i.val)))
              (fun _ hu => hu)).toFinset,
              C.wireDepth ⟨u.val, hlt_fn (by omega)⟩ =
              (if _ : u.val < w.val then rawWireDepth n ops u.val else 0) := by
            intro u hu
            rw [List.mem_toFinset, List.mem_pmap] at hu
            rcases hu with ⟨a, ha, rfl⟩
            have ha_lt : a < w.val := by have := hws a ha; omega
            simp only [ha_lt, ↓reduceDIte]
            exact (ih a ha_lt ⟨a, hlt_fn ha_lt⟩ rfl).2
          rw [Finset.sup_congr rfl (fun u hu => h1 u hu)]
          exact finset_sup_pmap_eq_foldl ws hws
            (fun u => if _ : u < w.val then rawWireDepth n ops u else 0)
      | modP ws =>
        obtain ⟨hws, hgate_eq⟩ := rawToAC0pGate_modP hg
        rw [hgate_eq]
        rw [hg] at hnd
        dsimp only [RawGateOp.nodup] at hnd
        let pl : List (Fin (n + i.val)) :=
          ws.pmap (fun u hu => ⟨u, hws u hu⟩) (fun _ hu => hu)
        have hpl_nd : pl.Nodup :=
          List.Nodup.pmap (fun _ _ _ _ hab => congrArg Fin.val hab) hnd
        let pred : Fin (n + i.val) → Bool :=
          fun u => if _ : u.val < w.val then rawEvalWires n p ops x u.val else false
        have hcard :
            (pl.toFinset.filter (fun u =>
              C.evalWire x ⟨u.val, hlt_fn (by omega)⟩ = true)).card =
              ws.countP (fun u => if _ : u < w.val then rawEvalWires n p ops x u else false) := by
          have hfg : pl.toFinset.filter (fun u =>
              C.evalWire x ⟨u.val, hlt_fn (by omega)⟩ = true) =
              pl.toFinset.filter (fun u => pred u = true) := by
            apply Finset.filter_congr
            intro u hu
            rw [List.mem_toFinset, List.mem_pmap] at hu
            rcases hu with ⟨a, ha, rfl⟩
            have ha_lt : a < w.val := by have := hws a ha; omega
            dsimp only [pred]
            simp only [ha_lt, ↓reduceDIte]
            rw [(ih a ha_lt ⟨a, hlt_fn ha_lt⟩ rfl).1]
          rw [hfg, ← List.toFinset_filter]
          have hfilt_nd : (pl.filter pred).Nodup := hpl_nd.filter _
          rw [List.toFinset_card_of_nodup hfilt_nd]
          have hlen_cp : ∀ {α : Type} (l : List α) (q : α → Bool),
              (l.filter q).length = l.countP q := by
            intro α l q; induction l with
            | nil => rfl
            | cons a t ih =>
              simp only [List.filter_cons, List.countP_cons]
              cases hq : q a <;> simp [ih]
          rw [hlen_cp]
          clear hfg hfilt_nd hlen_cp hpl_nd
          have hpmap : ∀ (l : List Nat) {q : Nat → Prop} (f : ∀ u, q u → Fin (n + i.val))
              (H : ∀ u ∈ l, q u), (∀ u (hu : q u), (f u hu).val = u) →
              (l.pmap f H).countP pred =
                l.countP (fun u => if _ : u < w.val then rawEvalWires n p ops x u else false) := by
            intro l
            induction l with
            | nil => intro _ _ _ _; rfl
            | cons a t iht =>
              intro q f H hfval
              simp only [List.pmap_cons, List.countP_cons]
              rw [iht f (fun u hu => H u (List.mem_cons_of_mem a hu)) hfval]
              have hfa : pred (f a (H a List.mem_cons_self)) =
                  if _ : a < w.val then rawEvalWires n p ops x a else false := by
                dsimp only [pred]; rw [hfval]
              rw [hfa]
          exact hpmap ws (fun u hu => ⟨u, hws u hu⟩) (fun _ hu => hu) (fun _ _ => rfl)
        constructor
        · dsimp only [pl] at hcard
          simp only [RawGateOp.eval]
          rw [hcard]
        · simp only [RawGateOp.depth]
          congr 1
          have h1 : ∀ u ∈ pl.toFinset,
              C.wireDepth ⟨u.val, hlt_fn (by omega)⟩ =
              (if _ : u.val < w.val then rawWireDepth n ops u.val else 0) := by
            intro u hu
            rw [List.mem_toFinset, List.mem_pmap] at hu
            rcases hu with ⟨a, ha, rfl⟩
            have ha_lt : a < w.val := by have := hws a ha; omega
            simp only [ha_lt, ↓reduceDIte]
            exact (ih a ha_lt ⟨a, hlt_fn ha_lt⟩ rfl).2
          rw [Finset.sup_congr rfl (fun u hu => h1 u hu)]
          exact finset_sup_pmap_eq_foldl ws hws
            (fun u => if _ : u < w.val then rawWireDepth n ops u else 0)

/-- Compiled `AC0pDagCircuit` evaluates identically to `F.eval` on every input `x : Cube n`. -/
theorem RS17Formula.toAC0pDagCircuit_eval {n p : Nat} (F : RS17Formula n p) (x : Cube n) :
    F.toAC0pDagCircuit.eval x = F.eval x := by
  have hspec := (compileRaw_spec_aux n p).1 F 0
  have hvalid : ∀ i (hi : i < (compileRaw n p 0 F).1.length),
      (compileRaw n p 0 F).1[i].valid (n + i) :=
    fun i hi => by simpa using (hspec.2.2.2 i hi).1
  have hnodup : ∀ i (hi : i < (compileRaw n p 0 F).1.length),
      (compileRaw n p 0 F).1[i].nodup :=
    fun i hi => (hspec.2.2.2 i hi).2
  have hbridge := (rawToAC0pGate_eval_and_depth (p := p) (compileRaw n p 0 F).1 hvalid hnodup
    ⟨(compileRaw n p 0 F).2, by omega⟩ x).1 ⟨(compileRaw n p 0 F).2, by omega⟩
  have hraw := (compileRaw_eval_and_depth n p F [] [] (fun _ hi => by cases hi) x).1
  simp only [List.length_nil, List.nil_append, List.append_nil] at hraw
  simpa [RS17Formula.toAC0pDagCircuit, AC0pDagCircuit.eval] using hbridge.trans hraw

/-- Compiled `AC0pDagCircuit` has the exact same depth as `F.depth`. -/
theorem RS17Formula.toAC0pDagCircuit_depth {n p : Nat} (F : RS17Formula n p) :
    F.toAC0pDagCircuit.depth = F.depth := by
  have hspec := (compileRaw_spec_aux n p).1 F 0
  have hvalid : ∀ i (hi : i < (compileRaw n p 0 F).1.length),
      (compileRaw n p 0 F).1[i].valid (n + i) :=
    fun i hi => by simpa using (hspec.2.2.2 i hi).1
  have hnodup : ∀ i (hi : i < (compileRaw n p 0 F).1.length),
      (compileRaw n p 0 F).1[i].nodup :=
    fun i hi => (hspec.2.2.2 i hi).2
  have hbridge := (rawToAC0pGate_eval_and_depth (p := p) (compileRaw n p 0 F).1 hvalid hnodup
    ⟨(compileRaw n p 0 F).2, by omega⟩ (fun _ => false)).2 ⟨(compileRaw n p 0 F).2, by omega⟩
  have hraw := (compileRaw_eval_and_depth n p F [] [] (fun _ hi => by cases hi)
    (fun _ => false)).2
  simp only [List.length_nil, List.nil_append, List.append_nil] at hraw
  simpa [RS17Formula.toAC0pDagCircuit, AC0pDagCircuit.depth] using hbridge.trans hraw

/-! ## Section 2: Probabilistic Polynomials, `Lemma 8`, and Self-Contained `Lemma 9` -/

/-- Finite-sample probabilistic polynomial over `F` of degree at most `D` on `{0, 1}^n`. -/
structure ProbPoly (F : Type*) [Field F] (n D : Nat) where
  -- Finite nonempty sample space of random seeds.
  Ω : Type
  fintypeΩ : Fintype Ω
  nonemptyΩ : Nonempty Ω
  -- Polynomial assigned to each seed `ω : Ω`.
  poly : Ω → FuncSpace F n
  -- Uniform degree bound `≤ D`.
  deg_le : ∀ ω : Ω, poly ω ∈ PolyLe F n D

attribute [instance] ProbPoly.fintypeΩ ProbPoly.nonemptyΩ

/-- Pointwise `ε`-error predicate for a probabilistic polynomial `P` computing `f : Cube n → Bool`:
for every `x : Cube n`, `Pr_ω[P.poly ω x ≠ boolToField F (f x)] ≤ ε`. -/
def HasProbPolyError {F : Type*} [Field F] [DecidableEq F] {n D : Nat}
    (P : ProbPoly F n D) (f : Cube n → Bool) (eps : ℚ) : Prop :=
  ∀ x : Cube n,
    ((Finset.univ.filter (fun ω : P.Ω => P.poly ω x ≠ boolToField F (f x))).card : ℚ) ≤
      eps * (Fintype.card P.Ω : ℚ)

/-- Monotonicity of `HasProbPolyError` in the error threshold `ε`. -/
theorem HasProbPolyError.mono_eps {F : Type*} [Field F] [DecidableEq F] {n D : Nat}
    {P : ProbPoly F n D} {f : Cube n → Bool} {eps₁ eps₂ : ℚ}
    (h : HasProbPolyError P f eps₁) (hle : eps₁ ≤ eps₂) : HasProbPolyError P f eps₂ := by
  intro x
  have hcard : (0 : ℚ) ≤ (Fintype.card P.Ω : ℚ) := Nat.cast_nonneg _
  exact (h x).trans (mul_le_mul_of_nonneg_right hle hcard)

/-- Monotonicity of `ProbPoly` in the degree bound `D`. -/
def ProbPoly.mono {F : Type*} [Field F] {n D₁ D₂ : Nat} (hD : D₁ ≤ D₂)
    (P : ProbPoly F n D₁) : ProbPoly F n D₂ where
  Ω := P.Ω
  fintypeΩ := P.fintypeΩ
  nonemptyΩ := P.nonemptyΩ
  poly := P.poly
  deg_le := fun ω => polyLe_mono F hD (P.deg_le ω)

/-- Negating a probabilistic polynomial (`1 - P`) preserves degree and error for `!f`. -/
def ProbPoly.not {F : Type*} [Field F] {n D : Nat} (P : ProbPoly F n D) : ProbPoly F n D where
  Ω := P.Ω
  fintypeΩ := P.fintypeΩ
  nonemptyΩ := P.nonemptyΩ
  poly := fun ω => 1 - P.poly ω
  deg_le := fun ω => Submodule.sub_mem _ (one_mem_polyLe F n D) (P.deg_le ω)

/-- `ProbPoly.not` preserves `HasProbPolyError` for `fun x => !(f x)`. -/
theorem ProbPoly.not_error {F : Type*} [Field F] [DecidableEq F] {n D : Nat}
    {P : ProbPoly F n D} {f : Cube n → Bool} {eps : ℚ} (h : HasProbPolyError P f eps) :
    HasProbPolyError P.not (fun x => !(f x)) eps := by
  intro x
  have hsub : Finset.univ.filter (fun ω : P.Ω =>
      (1 - P.poly ω) x ≠ boolToField F (!(f x))) =
      Finset.univ.filter (fun ω : P.Ω => P.poly ω x ≠ boolToField F (f x)) := by
    ext ω
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Pi.sub_apply, Pi.one_apply,
      boolToField_not]
    constructor <;> intro hne heq <;> apply hne
    · rw [heq]
    · exact sub_right_injective heq
  change ((Finset.univ.filter (fun ω : P.Ω =>
      (1 - P.poly ω) x ≠ boolToField F (!(f x)))).card : ℚ) ≤ eps * (Fintype.card P.Ω : ℚ)
  rw [hsub]
  exact h x

/-- Deterministic constant probabilistic polynomial (`degree ≤ 0`, `0` error). -/
def ProbPoly.const (F : Type*) [Field F] (n : Nat) (b : Bool) : ProbPoly F n 0 where
  Ω := Unit
  fintypeΩ := inferInstance
  nonemptyΩ := ⟨()⟩
  poly := fun _ _ => boolToField F b
  deg_le := fun _ => const_mem_polyLe F n 0 (boolToField F b)

/-- `ProbPoly.const` computes `fun _ => b` with `0` error. -/
theorem ProbPoly.const_error {F : Type*} [Field F] [DecidableEq F] (n : Nat) (b : Bool)
    {eps : ℚ} (heps : 0 ≤ eps) :
    HasProbPolyError (ProbPoly.const F n b) (fun _ => b) eps := by
  intro x
  have hcard0 : (Finset.univ.filter (fun ω : (ProbPoly.const F n b).Ω =>
      (ProbPoly.const F n b).poly ω x ≠ boolToField F b)).card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro ω _
    exact not_not.mpr rfl
  rw [hcard0, Nat.cast_zero]
  exact mul_nonneg heps (Nat.cast_nonneg _)

/-- Deterministic coordinate variable polynomial (`degree ≤ 1`, `0` error). -/
def ProbPoly.var (F : Type*) [Field F] {n : Nat} (i : Fin n) : ProbPoly F n 1 where
  Ω := Unit
  fintypeΩ := inferInstance
  nonemptyΩ := ⟨()⟩
  poly := fun _ x => boolToField F (x i)
  deg_le := fun _ => coord_mem_polyLe F i

/-- `ProbPoly.var` computes `fun x => x i` with `0` error. -/
theorem ProbPoly.var_error {F : Type*} [Field F] [DecidableEq F] {n : Nat} (i : Fin n)
    {eps : ℚ} (heps : 0 ≤ eps) :
    HasProbPolyError (ProbPoly.var F i) (fun x => x i) eps := by
  intro x
  have hcard0 : (Finset.univ.filter (fun ω : (ProbPoly.var F i).Ω =>
      (ProbPoly.var F i).poly ω x ≠ boolToField F (x i))).card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro ω _
    exact not_not.mpr rfl
  rw [hcard0, Nat.cast_zero]
  exact mul_nonneg heps (Nat.cast_nonneg _)

/-- Exact multilinear interpolation polynomial of any Boolean function `f : Cube n → Bool`
(degree `≤ n`, `0` error). -/
def exactInterpPoly (F : Type*) [Field F] {n : Nat} (f : Cube n → Bool) : FuncSpace F n :=
  fun x => ∑ y : Cube n, if f y then
    ∏ i : Fin n, (if y i then boolToField F (x i) else 1 - boolToField F (x i))
  else 0

private theorem exactInterpPoly_mem_polyLe (F : Type*) [Field F] {n : Nat} (f : Cube n → Bool) :
    exactInterpPoly F f ∈ PolyLe F n n := by
  have hfun : exactInterpPoly F f = ∑ y : Cube n,
      (if f y then (1 : F) else 0) •
        (∏ i : Fin n, fun x : Cube n =>
          if y i then boolToField F (x i) else 1 - boolToField F (x i)) := by
    funext x
    simp only [exactInterpPoly, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.prod_apply]
    apply Finset.sum_congr rfl
    intro y _
    cases f y <;> simp
  rw [hfun]
  apply Submodule.sum_mem
  intro y _
  apply Submodule.smul_mem
  have hprod := polyLe_prod_mem F (Finset.univ : Finset (Fin n))
    (fun i x => if y i then boolToField F (x i) else 1 - boolToField F (x i))
    (fun _ => 1)
    (fun i _ => by
      by_cases hy : y i = true
      · simp [hy]; exact coord_mem_polyLe F i
      · have hyf : y i = false := Bool.eq_false_iff.mpr hy
        simp only [hyf, Bool.false_eq_true, ↓reduceIte]
        exact Submodule.sub_mem _ (one_mem_polyLe F n 1) (coord_mem_polyLe F i))
  simpa using hprod

private theorem exactInterpPoly_eval (F : Type*) [Field F] {n : Nat} (f : Cube n → Bool)
    (x : Cube n) : exactInterpPoly F f x = boolToField F (f x) := by
  have hterm : ∀ y : Cube n, y ≠ x →
      (if f y then ∏ i : Fin n, (if y i then boolToField F (x i) else 1 - boolToField F (x i))
       else (0 : F)) = 0 := by
    intro y hyx
    have hdiff : ∃ i : Fin n, y i ≠ x i := by
      by_contra hall
      push Not at hall
      exact hyx (funext hall)
    rcases hdiff with ⟨i₀, hi₀⟩
    split_ifs with hfy
    · apply Finset.prod_eq_zero (Finset.mem_univ i₀)
      cases hyi : y i₀ <;> cases hxi : x i₀ <;> simp_all
    · rfl
  rw [exactInterpPoly, Finset.sum_eq_single x (fun y _ hy => hterm y hy) (by simp)]
  have hx1 : (∏ i : Fin n, (if x i then boolToField F (x i) else 1 - boolToField F (x i))) = 1 := by
    apply Finset.prod_eq_one
    intro i _
    cases hx : x i <;> simp
  split_ifs with hfx
  · simp [hx1, hfx]
  · simp [hfx]

/-- Minimum `ε`-error probabilistic polynomial degree `D_ε(f)` over `F`. -/
noncomputable def probPolyDeg (F : Type*) [Field F] [DecidableEq F] {n : Nat}
    (f : Cube n → Bool) (eps : ℚ) : Nat :=
  sInf {D : Nat | ∃ P : ProbPoly F n D, HasProbPolyError P f eps}

/-- Characterization `probPolyDeg F f eps ≤ D ↔ ∃ P : ProbPoly F n D, HasProbPolyError P f eps`
for every `0 ≤ eps`. -/
theorem probPolyDeg_le_iff {F : Type*} [Field F] [DecidableEq F] {n : Nat}
    {f : Cube n → Bool} {eps : ℚ} (heps : 0 ≤ eps) {D : Nat} :
    probPolyDeg F f eps ≤ D ↔ ∃ P : ProbPoly F n D, HasProbPolyError P f eps := by
  let S : Set Nat := {D' : Nat | ∃ P : ProbPoly F n D', HasProbPolyError P f eps}
  have hne : S.Nonempty := by
    refine ⟨n, ⟨Unit, inferInstance, ⟨()⟩, fun _ => exactInterpPoly F f,
      fun _ => exactInterpPoly_mem_polyLe F f⟩, fun x => ?_⟩
    simp [exactInterpPoly_eval, heps]
  constructor
  · intro hle
    obtain ⟨P, hP⟩ := Nat.sInf_mem hne
    exact ⟨P.mono hle, hP⟩
  · intro h
    exact Nat.sInf_le h

/-- Composition of an outer `ProbPoly F m D_Q` with inner `ProbPoly F n (D_P i)` bundles. -/
noncomputable def ProbPoly.comp {F : Type*} [Field F] {m n D_Q : Nat} {D_P : Fin m → Nat}
    (Q : ProbPoly F m D_Q) (P : ∀ i : Fin m, ProbPoly F n (D_P i)) :
    ProbPoly F n (D_Q * Finset.univ.sup D_P) where
  Ω := Q.Ω × (∀ i : Fin m, (P i).Ω)
  fintypeΩ := inferInstance
  nonemptyΩ := ⟨⟨Classical.arbitrary Q.Ω, fun i => Classical.arbitrary (P i).Ω⟩⟩
  poly := fun ⟨ωQ, ωP⟩ =>
    let c := Classical.choose ((mem_polyLe_iff_exists_coeffs F (Q.poly ωQ)).mp (Q.deg_le ωQ))
    ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin m) => T.card ≤ D_Q),
      c T • ∏ i ∈ T, (P i).poly (ωP i)
  deg_le := fun ⟨ωQ, ωP⟩ => by
    apply Submodule.sum_mem
    intro T hT
    rw [Finset.mem_filter] at hT
    apply Submodule.smul_mem
    have hprod : (∏ i ∈ T, (P i).poly (ωP i)) ∈ PolyLe F n (∑ _i ∈ T, Finset.univ.sup D_P) :=
      polyLe_prod_mem F T (fun i => (P i).poly (ωP i)) (fun _ => Finset.univ.sup D_P)
        (fun i _ => polyLe_mono F (Finset.le_sup (f := D_P) (Finset.mem_univ i)) ((P i).deg_le (ωP i)))
    have hdeg : (∑ _i ∈ T, Finset.univ.sup D_P) ≤ D_Q * Finset.univ.sup D_P := by
      rw [Finset.sum_const, smul_eq_mul]
      exact Nat.mul_le_mul_right _ hT.2
    exact polyLe_mono F hdeg hprod

private theorem card_pi_coord_filter {m : Nat} {α : Fin m → Type} [∀ i, Fintype (α i)]
    (i : Fin m) (S : Finset (α i)) [DecidablePred (fun f : ∀ j : Fin m, α j => f i ∈ S)] :
    (Finset.univ.filter (fun f : ∀ j : Fin m, α j => f i ∈ S)).card * Fintype.card (α i) =
      S.card * Fintype.card (∀ j : Fin m, α j) := by
  classical
  let rest := {j : Fin m // j ≠ i}
  let e : (∀ j : Fin m, α j) ≃ α i × (∀ j : rest, α j.1) :=
    { toFun := fun f => (f i, fun j => f j.1)
      invFun := fun p j => if h : j = i then h ▸ p.1 else p.2 ⟨j, h⟩
      left_inv := fun f => by
        funext j
        by_cases h : j = i
        · subst h; simp
        · simp [h]
      right_inv := fun ⟨a, g⟩ => by
        apply Prod.ext
        · simp
        · funext ⟨j, hj⟩
          simp [hj] }
  have hcard_filt : (Finset.univ.filter (fun f : ∀ j : Fin m, α j => f i ∈ S)).card =
      S.card * Fintype.card (∀ j : rest, α j.1) := by
    rw [← Finset.card_univ, ← Finset.card_product]
    apply Finset.card_bij (fun f _ => e f)
    · intro f hf
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf
      simp [e, hf]
    · intro f₁ _ f₂ _ hEq
      exact e.injective hEq
    · rintro ⟨a, g⟩ hag
      simp only [Finset.mem_product, Finset.mem_univ, and_true] at hag
      refine ⟨e.symm (a, g), ?_, e.apply_symm_apply _⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, e, Equiv.coe_fn_symm_mk]
      simpa using hag
  have hcard_tot : Fintype.card (∀ j : Fin m, α j) =
      Fintype.card (α i) * Fintype.card (∀ j : rest, α j.1) := by
    simpa [Fintype.card_prod] using Fintype.card_congr e
  rw [hcard_filt, hcard_tot]
  ring

/-- Union-bound error theorem for `ProbPoly.comp`. -/
theorem ProbPoly.comp_error {F : Type*} [Field F] [DecidableEq F]
    {m n D_Q : Nat} {D_P : Fin m → Nat}
    (Q : ProbPoly F m D_Q) (P : ∀ i : Fin m, ProbPoly F n (D_P i))
    (g : Cube m → Bool) (f : Fin m → Cube n → Bool)
    {δ : ℚ} {ε : Fin m → ℚ}
    (hQ : HasProbPolyError Q g δ) (hP : ∀ i : Fin m, HasProbPolyError (P i) (f i) (ε i)) :
    HasProbPolyError (Q.comp P) (fun x => g (fun i => f i x)) (δ + ∑ i : Fin m, ε i) := by
  classical
  intro x
  let y : Cube m := fun i => f i x
  let BadQ : Finset Q.Ω :=
    Finset.univ.filter (fun ωQ => Q.poly ωQ y ≠ boolToField F (g y))
  let BadP : ∀ i : Fin m, Finset (P i).Ω := fun i =>
    Finset.univ.filter (fun ωi => (P i).poly ωi x ≠ boolToField F (f i x))
  let fst : (Q.comp P).Ω → Q.Ω := fun ω => Prod.fst (α := Q.Ω) (β := ∀ i : Fin m, (P i).Ω) ω
  let snd : (Q.comp P).Ω → (∀ i : Fin m, (P i).Ω) :=
    fun ω => Prod.snd (α := Q.Ω) (β := ∀ i : Fin m, (P i).Ω) ω
  have hsub :
      Finset.univ.filter (fun ω : (Q.comp P).Ω =>
        (Q.comp P).poly ω x ≠ boolToField F (g y)) ⊆
      (Finset.univ.filter (fun ω : (Q.comp P).Ω => fst ω ∈ BadQ)) ∪
        Finset.univ.biUnion (fun i : Fin m =>
          Finset.univ.filter (fun ω : (Q.comp P).Ω => snd ω i ∈ BadP i)) := by
    intro ω hω
    let ωQ : Q.Ω := fst ω
    let ωP : ∀ i : Fin m, (P i).Ω := snd ω
    have hpoly_eq : (Q.comp P).poly ω =
        let c := Classical.choose ((mem_polyLe_iff_exists_coeffs F (Q.poly ωQ)).mp (Q.deg_le ωQ))
        ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin m) => T.card ≤ D_Q),
          c T • ∏ i ∈ T, (P i).poly (ωP i) := rfl
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω
    by_cases hgoodP : ∀ i : Fin m, ωP i ∉ BadP i
    · apply Finset.mem_union_left
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, BadQ]
      intro hQok
      apply hω
      rw [hpoly_eq]
      have hspec := Classical.choose_spec ((mem_polyLe_iff_exists_coeffs F (Q.poly ωQ)).mp (Q.deg_le ωQ))
      set c := Classical.choose ((mem_polyLe_iff_exists_coeffs F (Q.poly ωQ)).mp (Q.deg_le ωQ))
      have hP_eq : ∀ i : Fin m, (P i).poly (ωP i) x = boolToField F (y i) := by
        intro i
        have hi := hgoodP i
        simp only [BadP, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hi
        exact hi
      rw [Finset.sum_apply]
      have hprod_eq : ∀ T : Finset (Fin m),
          (c T • ∏ i ∈ T, (P i).poly (ωP i)) x = (c T • monomialFun F T) y := by
        intro T
        simp only [Pi.smul_apply, smul_eq_mul, Finset.prod_apply, monomialFun]
        congr 1
        exact Finset.prod_congr rfl (fun i _ => hP_eq i)
      rw [Finset.sum_congr rfl (fun T _ => hprod_eq T)]
      have hsum_all : (∑ T ∈ Finset.univ.filter (fun T : Finset (Fin m) => T.card ≤ D_Q),
          (c T • monomialFun F T) y) =
          ∑ T : Finset (Fin m), (c T • monomialFun F T) y := by
        rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
          (p := fun T : Finset (Fin m) => T.card ≤ D_Q)
          (f := fun T => (c T • monomialFun F T) y)]
        have hzero : ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin m) => ¬ T.card ≤ D_Q),
            (c T • monomialFun F T) y = 0 := by
          apply Finset.sum_eq_zero
          intro T hT
          rw [Finset.mem_filter] at hT
          simp [hspec.1 T hT.2]
        rw [hzero, add_zero]
      rw [hsum_all, ← Finset.sum_apply, ← hspec.2]
      exact hQok
    · apply Finset.mem_union_right
      push Not at hgoodP
      rcases hgoodP with ⟨i, hi⟩
      rw [Finset.mem_biUnion]
      exact ⟨i, Finset.mem_univ i, by simp [hi, ωP]⟩
  have hcard_le :
      (Finset.univ.filter (fun ω : (Q.comp P).Ω =>
        (Q.comp P).poly ω x ≠ boolToField F (g y))).card ≤
      (Finset.univ.filter (fun ω : (Q.comp P).Ω => fst ω ∈ BadQ)).card +
        ∑ i : Fin m, (Finset.univ.filter (fun ω : (Q.comp P).Ω =>
          snd ω i ∈ BadP i)).card := by
    exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_left Finset.card_biUnion_le _))
  let W := Fintype.card (∀ i : Fin m, (P i).Ω)
  have hW_pos : (0 : ℚ) < (W : ℚ) := Nat.cast_pos.mpr Fintype.card_pos
  have hQ_pos : (0 : ℚ) < (Fintype.card Q.Ω : ℚ) := Nat.cast_pos.mpr Fintype.card_pos
  have hcard_Q : (Finset.univ.filter (fun ω : (Q.comp P).Ω => fst ω ∈ BadQ)).card =
      BadQ.card * W := by
    change (Finset.univ.filter (fun ω : Q.Ω × (∀ i : Fin m, (P i).Ω) => ω.1 ∈ BadQ)).card =
      BadQ.card * (Finset.univ : Finset (∀ i : Fin m, (P i).Ω)).card
    rw [← Finset.card_product]
    apply Finset.card_bij (fun ω _ => ω)
      (fun ω hω => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω; simp [hω])
      (fun _ _ _ _ h => h)
      (fun ω hω => by
        simp only [Finset.mem_product, Finset.mem_univ, and_true] at hω
        exact ⟨ω, by simp [hω], rfl⟩)
  have hcard_Pi : ∀ i : Fin m,
      (Finset.univ.filter (fun ω : (Q.comp P).Ω => snd ω i ∈ BadP i)).card *
        Fintype.card (P i).Ω =
      (BadP i).card * (Fintype.card Q.Ω * W) := by
    intro i
    have hprod_eq : (Finset.univ.filter (fun ω : (Q.comp P).Ω => snd ω i ∈ BadP i)).card =
        Fintype.card Q.Ω *
          (Finset.univ.filter (fun ωP : ∀ j : Fin m, (P j).Ω => ωP i ∈ BadP i)).card := by
      change (Finset.univ.filter (fun ω : Q.Ω × (∀ j : Fin m, (P j).Ω) => ω.2 i ∈ BadP i)).card =
        (Finset.univ : Finset Q.Ω).card *
          (Finset.univ.filter (fun ωP : ∀ j : Fin m, (P j).Ω => ωP i ∈ BadP i)).card
      rw [← Finset.card_product]
      apply Finset.card_bij (fun ω _ => ω)
        (fun ω hω => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω; simp [hω])
        (fun _ _ _ _ h => h)
        (fun ω hω => by
          simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hω
          exact ⟨ω, by simp [hω], rfl⟩)
    rw [hprod_eq, mul_assoc, card_pi_coord_filter (α := fun j : Fin m => (P j).Ω) i (BadP i)]
    ring
  have htot_eq : (Fintype.card (Q.comp P).Ω : ℚ) = (Fintype.card Q.Ω : ℚ) * (W : ℚ) := by
    change (Fintype.card (Q.Ω × (∀ i : Fin m, (P i).Ω)) : ℚ) = _
    rw [Fintype.card_prod, Nat.cast_mul]
  have hcard_Q_rat : ((Finset.univ.filter (fun ω : (Q.comp P).Ω =>
      fst ω ∈ BadQ)).card : ℚ) ≤
      δ * ((Fintype.card Q.Ω : ℚ) * (W : ℚ)) := by
    have h1 : (BadQ.card : ℚ) ≤ δ * (Fintype.card Q.Ω : ℚ) := hQ y
    calc ((Finset.univ.filter (fun ω : (Q.comp P).Ω => fst ω ∈ BadQ)).card : ℚ)
        = (BadQ.card : ℚ) * (W : ℚ) := by exact_mod_cast hcard_Q
      _ ≤ (δ * (Fintype.card Q.Ω : ℚ)) * (W : ℚ) := mul_le_mul_of_nonneg_right h1 hW_pos.le
      _ = δ * ((Fintype.card Q.Ω : ℚ) * (W : ℚ)) := by ring
  have hcard_Pi_rat : ∀ i : Fin m,
      ((Finset.univ.filter (fun ω : (Q.comp P).Ω => snd ω i ∈ BadP i)).card : ℚ) ≤
      ε i * ((Fintype.card Q.Ω : ℚ) * (W : ℚ)) := by
    intro i
    have hPi_pos : (0 : ℚ) < (Fintype.card (P i).Ω : ℚ) := Nat.cast_pos.mpr Fintype.card_pos
    have h1 : ((BadP i).card : ℚ) ≤ ε i * (Fintype.card (P i).Ω : ℚ) := hP i x
    have h2 : ((Finset.univ.filter (fun ω : (Q.comp P).Ω =>
        snd ω i ∈ BadP i)).card : ℚ) *
        (Fintype.card (P i).Ω : ℚ) =
        ((BadP i).card : ℚ) * ((Fintype.card Q.Ω : ℚ) * (W : ℚ)) := by
      exact_mod_cast hcard_Pi i
    have h3 : ((BadP i).card : ℚ) * ((Fintype.card Q.Ω : ℚ) * (W : ℚ)) ≤
        (ε i * (Fintype.card (P i).Ω : ℚ)) * ((Fintype.card Q.Ω : ℚ) * (W : ℚ)) :=
      mul_le_mul_of_nonneg_right h1 (by positivity)
    nlinarith
  have hle_q : ((Finset.univ.filter (fun ω : (Q.comp P).Ω =>
      (Q.comp P).poly ω x ≠ boolToField F (g y))).card : ℚ) ≤
      ((Finset.univ.filter (fun ω : (Q.comp P).Ω => fst ω ∈ BadQ)).card : ℚ) +
        ∑ i : Fin m, ((Finset.univ.filter (fun ω : (Q.comp P).Ω =>
          snd ω i ∈ BadP i)).card : ℚ) := by
    exact_mod_cast hcard_le
  rw [htot_eq]
  calc ((Finset.univ.filter (fun ω : (Q.comp P).Ω =>
          (Q.comp P).poly ω x ≠ boolToField F (g y))).card : ℚ)
      ≤ ((Finset.univ.filter (fun ω : (Q.comp P).Ω => fst ω ∈ BadQ)).card : ℚ) +
          ∑ i : Fin m, ((Finset.univ.filter (fun ω : (Q.comp P).Ω =>
            snd ω i ∈ BadP i)).card : ℚ) :=
        hle_q
    _ ≤ δ * ((Fintype.card Q.Ω : ℚ) * (W : ℚ)) +
          ∑ i : Fin m, ε i * ((Fintype.card Q.Ω : ℚ) * (W : ℚ)) :=
        add_le_add hcard_Q_rat (Finset.sum_le_sum fun i _ => hcard_Pi_rat i)
    _ = (δ + ∑ i : Fin m, ε i) * ((Fintype.card Q.Ω : ℚ) * (W : ℚ)) := by
        rw [← Finset.sum_mul]; ring

/-! ### `Lemma 8` (Razborov '87 Over `ZMod p`) and `MOD_p` Exact Polynomial -/

/-- `m`-ary Boolean `OR` function on `Cube m`. -/
def orCube (m : Nat) (y : Cube m) : Bool :=
  decide (∃ i : Fin m, y i = true)

/-- `m`-ary Boolean `AND` function on `Cube m`. -/
def andCube (m : Nat) (y : Cube m) : Bool :=
  decide (∀ i : Fin m, y i = true)

/-- `m`-ary `MOD_p` function on `Cube m` (`true` iff `p ∤ |y|_1`). -/
def modPCube (p m : Nat) (y : Cube m) : Bool :=
  decide ((Finset.univ.filter (fun i : Fin m => y i = true)).card % p ≠ 0)

private theorem linear_hyperplane_card_zmod {p m : Nat} [Fact p.Prime] (v : Fin m → ZMod p)
    (i₀ : Fin m) (hi0 : v i₀ = 1) :
    (Finset.univ.filter (fun r : Fin m → ZMod p => ∑ i : Fin m, r i * v i = 0)).card * p =
      Fintype.card (Fin m → ZMod p) := by
  let rest := {i : Fin m // i ≠ i₀}
  let e : (Fin m → ZMod p) ≃ ZMod p × (rest → ZMod p) :=
    { toFun := fun r => (∑ i : Fin m, r i * v i, fun j => r j.1)
      invFun := fun p_pair i =>
        if h : i = i₀ then p_pair.1 - ∑ j : rest, p_pair.2 j * v j.1
        else p_pair.2 ⟨i, h⟩
      left_inv := fun r => by
        funext i
        by_cases h : i = i₀
        · subst h
          have hsum_split : (∑ j : Fin m, r j * v j) =
              r i * v i + ∑ j : rest, r j.1 * v j.1 := by
            rw [← Finset.add_sum_erase Finset.univ (fun j => r j * v j) (Finset.mem_univ i)]
            congr 1
            symm
            apply Finset.sum_bij (fun j _ => j.1)
            · intro j _; simp [j.2]
            · intro j₁ _ j₂ _ hEq; exact Subtype.ext hEq
            · intro j hj
              rw [Finset.mem_erase] at hj
              exact ⟨⟨j, hj.1⟩, Finset.mem_univ _, rfl⟩
            · intro j _; rfl
          simp [hsum_split, hi0]
        · simp [h]
      right_inv := fun ⟨s, u⟩ => by
        apply Prod.ext
        · have hsum_split : (∑ i : Fin m, (if h : i = i₀ then s - ∑ j : rest, u j * v j.1
              else u ⟨i, h⟩) * v i) =
              (s - ∑ j : rest, u j * v j.1) * v i₀ + ∑ j : rest, u j * v j.1 := by
            rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)]
            simp only [↓reduceDIte]
            congr 1
            symm
            apply Finset.sum_bij (fun j _ => j.1)
            · intro j _; simp [j.2]
            · intro j₁ _ j₂ _ hEq; exact Subtype.ext hEq
            · intro j hj
              rw [Finset.mem_erase] at hj
              exact ⟨⟨j, hj.1⟩, Finset.mem_univ _, rfl⟩
            · intro j _; simp [j.2]
          change (∑ i : Fin m, (if h : i = i₀ then s - ∑ j : rest, u j * v j.1
              else u ⟨i, h⟩) * v i) = s
          rw [hsum_split, hi0]
          ring
        · funext ⟨j, hj⟩
          simp [hj] }
  have hfilt : (Finset.univ.filter (fun r : Fin m → ZMod p => ∑ i : Fin m, r i * v i = 0)).card =
      Fintype.card (rest → ZMod p) := by
    rw [← Finset.card_univ]
    apply Finset.card_bij (fun r _ => (e r).2)
    · intro _ _; exact Finset.mem_univ _
    · intro r₁ hr₁ r₂ hr₂ hEq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr₁ hr₂
      apply e.injective
      exact Prod.ext (hr₁.trans hr₂.symm) hEq
    · intro u _
      refine ⟨e.symm (0, u), ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have h0 := congrArg Prod.fst (e.apply_symm_apply (0, u))
        simpa [e] using h0
      · exact congrArg Prod.snd (e.apply_symm_apply (0, u))
  have htot : Fintype.card (Fin m → ZMod p) = p * Fintype.card (rest → ZMod p) := by
    have h1 := Fintype.card_congr e
    rwa [Fintype.card_prod, ZMod.card] at h1
  rw [hfilt, htot, mul_comm]

private theorem multi_hyperplane_card_zmod {p m ℓ : Nat} [Fact p.Prime] (v : Fin m → ZMod p)
    (i₀ : Fin m) (hi0 : v i₀ = 1) :
    (Finset.univ.filter (fun r : Fin ℓ → Fin m → ZMod p =>
      ∀ t : Fin ℓ, ∑ i : Fin m, r t i * v i = 0)).card * p ^ ℓ =
      Fintype.card (Fin ℓ → Fin m → ZMod p) := by
  let S : Finset (Fin m → ZMod p) :=
    Finset.univ.filter (fun u => ∑ i : Fin m, u i * v i = 0)
  have hfilt : (Finset.univ.filter (fun r : Fin ℓ → Fin m → ZMod p =>
      ∀ t : Fin ℓ, ∑ i : Fin m, r t i * v i = 0)).card = S.card ^ ℓ := by
    have hpi : Finset.univ.filter (fun r : Fin ℓ → Fin m → ZMod p =>
        ∀ t : Fin ℓ, r t ∈ S) = Fintype.piFinset (fun _ : Fin ℓ => S) := by
      ext r; simp
    have hEq : (Finset.univ.filter (fun r : Fin ℓ → Fin m → ZMod p =>
        ∀ t : Fin ℓ, ∑ i : Fin m, r t i * v i = 0)) =
        Finset.univ.filter (fun r : Fin ℓ → Fin m → ZMod p => ∀ t : Fin ℓ, r t ∈ S) := by
      ext r; simp [S]
    rw [hEq, hpi, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [hfilt, ← mul_pow, linear_hyperplane_card_zmod v i₀ hi0]
  rw [Fintype.card_fun (α := Fin ℓ), Fintype.card_fin]

/-- Probabilistic polynomial of degree `≤ ℓ * (p - 1)` for `OR_m` over `ZMod p`. -/
def orProbPoly (p m ℓ : Nat) [Fact p.Prime] : ProbPoly (ZMod p) m (ℓ * (p - 1)) where
  Ω := Fin ℓ → Fin m → ZMod p
  fintypeΩ := inferInstance
  nonemptyΩ := ⟨fun _ _ => 0⟩
  poly := fun r y =>
    1 - ∏ t : Fin ℓ, (1 - (∑ i : Fin m, r t i * boolToField (ZMod p) (y i)) ^ (p - 1))
  deg_le := fun r => by
    have hfac : ∀ t : Fin ℓ,
        ((1 : FuncSpace (ZMod p) m) -
          (fun y : Cube m => ∑ i : Fin m, r t i * boolToField (ZMod p) (y i)) ^ (p - 1)) ∈
          PolyLe (ZMod p) m (p - 1) := by
      intro t
      have hlin : (fun y : Cube m => ∑ i : Fin m, r t i * boolToField (ZMod p) (y i)) ∈
          PolyLe (ZMod p) m 1 := by
        have hs : (fun y : Cube m => ∑ i : Fin m, r t i * boolToField (ZMod p) (y i)) =
            ∑ i : Fin m, r t i • (fun y : Cube m => boolToField (ZMod p) (y i)) := by
          funext y; simp [Finset.sum_apply]
        rw [hs]
        exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (coord_mem_polyLe (ZMod p) i)
      have hpow := polyLe_pow_mem (ZMod p) hlin (p - 1)
      rw [Nat.mul_one] at hpow
      exact Submodule.sub_mem (PolyLe (ZMod p) m (p - 1)) (one_mem_polyLe (ZMod p) m (p - 1)) hpow
    have hprod := polyLe_prod_mem (ZMod p) (Finset.univ : Finset (Fin ℓ))
      (fun t => (1 : FuncSpace (ZMod p) m) -
        (fun y : Cube m => ∑ i : Fin m, r t i * boolToField (ZMod p) (y i)) ^ (p - 1))
      (fun _ => p - 1) (fun t _ => hfac t)
    have hdeg_eq : (∑ _t : Fin ℓ, (p - 1)) = ℓ * (p - 1) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    rw [hdeg_eq] at hprod
    have hsub : ((1 : FuncSpace (ZMod p) m) -
        ∏ t : Fin ℓ, ((1 : FuncSpace (ZMod p) m) -
          (fun y : Cube m => ∑ i : Fin m, r t i * boolToField (ZMod p) (y i)) ^ (p - 1))) ∈
        PolyLe (ZMod p) m (ℓ * (p - 1)) :=
      Submodule.sub_mem (PolyLe (ZMod p) m (ℓ * (p - 1)))
        (one_mem_polyLe (ZMod p) m (ℓ * (p - 1))) hprod
    have heq : ((1 : FuncSpace (ZMod p) m) -
        ∏ t : Fin ℓ, ((1 : FuncSpace (ZMod p) m) -
          (fun y : Cube m => ∑ i : Fin m, r t i * boolToField (ZMod p) (y i)) ^ (p - 1))) =
        fun y : Cube m =>
          1 - ∏ t : Fin ℓ, (1 - (∑ i : Fin m, r t i * boolToField (ZMod p) (y i)) ^ (p - 1)) := by
      funext y
      simp only [Pi.sub_apply, Pi.one_apply, Finset.prod_apply, Pi.pow_apply]
    rwa [heq] at hsub

/-- Probabilistic polynomial of degree `≤ ℓ * (p - 1)` for `AND_m` over `ZMod p`. -/
def andProbPoly (p m ℓ : Nat) [Fact p.Prime] : ProbPoly (ZMod p) m (ℓ * (p - 1)) where
  Ω := Fin ℓ → Fin m → ZMod p
  fintypeΩ := inferInstance
  nonemptyΩ := ⟨fun _ _ => 0⟩
  poly := fun r y =>
    ∏ t : Fin ℓ, (1 - (∑ i : Fin m, r t i * (1 - boolToField (ZMod p) (y i))) ^ (p - 1))
  deg_le := fun r => by
    have hfac : ∀ t : Fin ℓ,
        ((1 : FuncSpace (ZMod p) m) -
          (fun y : Cube m => ∑ i : Fin m, r t i * (1 - boolToField (ZMod p) (y i))) ^ (p - 1)) ∈
          PolyLe (ZMod p) m (p - 1) := by
      intro t
      have hlin : (fun y : Cube m => ∑ i : Fin m, r t i * (1 - boolToField (ZMod p) (y i))) ∈
          PolyLe (ZMod p) m 1 := by
        have hs : (fun y : Cube m => ∑ i : Fin m, r t i * (1 - boolToField (ZMod p) (y i))) =
            ∑ i : Fin m, r t i • ((1 : FuncSpace (ZMod p) m) -
              fun y : Cube m => boolToField (ZMod p) (y i)) := by
          funext y; simp [Finset.sum_apply]
        rw [hs]
        exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
          (Submodule.sub_mem _ (one_mem_polyLe (ZMod p) m 1) (coord_mem_polyLe (ZMod p) i))
      have hpow := polyLe_pow_mem (ZMod p) hlin (p - 1)
      rw [Nat.mul_one] at hpow
      exact Submodule.sub_mem (PolyLe (ZMod p) m (p - 1)) (one_mem_polyLe (ZMod p) m (p - 1)) hpow
    have hprod := polyLe_prod_mem (ZMod p) (Finset.univ : Finset (Fin ℓ))
      (fun t => (1 : FuncSpace (ZMod p) m) -
        (fun y : Cube m => ∑ i : Fin m, r t i * (1 - boolToField (ZMod p) (y i))) ^ (p - 1))
      (fun _ => p - 1) (fun t _ => hfac t)
    have hdeg_eq : (∑ _t : Fin ℓ, (p - 1)) = ℓ * (p - 1) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    rw [hdeg_eq] at hprod
    have heq : (∏ t : Fin ℓ, ((1 : FuncSpace (ZMod p) m) -
        (fun y : Cube m => ∑ i : Fin m, r t i * (1 - boolToField (ZMod p) (y i))) ^ (p - 1))) =
        fun y : Cube m =>
          ∏ t : Fin ℓ, (1 - (∑ i : Fin m, r t i * (1 - boolToField (ZMod p) (y i))) ^ (p - 1)) := by
      funext y
      simp only [Finset.prod_apply, Pi.sub_apply, Pi.one_apply, Pi.pow_apply]
    rwa [heq] at hprod

/-- **`Lemma 8` (Razborov '87 Over `ZMod p`):**
For any prime `p` and `0 < eps ≤ 1 / 2`, `OR_m` and `AND_m` have `eps`-error probabilistic
polynomials over `ZMod p` of degree at most `(p - 1) * Nat.clog 2 (Nat.ceil (1 / eps))`
(and `D_eps(OR_m), D_eps(AND_m) ≤ (p - 1) * Nat.clog 2 (Nat.ceil (1 / eps))`). -/
theorem rs17_or_and_prob_poly {p m : Nat} [Fact p.Prime] {eps : ℚ}
    (heps0 : 0 < eps) (heps1 : eps ≤ 1 / 2) :
    let ℓ := Nat.clog 2 (Nat.ceil (1 / eps))
    HasProbPolyError (orProbPoly p m ℓ) (orCube m) eps ∧
    HasProbPolyError (andProbPoly p m ℓ) (andCube m) eps ∧
    1 ≤ ℓ := by
  let ℓ := Nat.clog 2 (Nat.ceil (1 / eps))
  have hceil_ge2 : 2 ≤ Nat.ceil (1 / eps) := by
    have h1 : (2 : ℚ) ≤ 1 / eps := by
      rw [le_div_iff₀ heps0]
      linarith
    exact_mod_cast h1.trans (Nat.le_ceil _)
  have hℓ1 : 1 ≤ ℓ := by
    by_contra hlt
    have h0 : ℓ = 0 := by omega
    have hp := Nat.le_pow_clog (by decide : 1 < 2) (Nat.ceil (1 / eps))
    change Nat.ceil (1 / eps) ≤ 2 ^ ℓ at hp
    rw [h0, pow_zero] at hp
    omega
  have hp_ge2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hp1_ne : p - 1 ≠ 0 := by omega
  have hpow_eps : (1 : ℚ) / (p ^ ℓ : ℚ) ≤ eps := by
    have h2le : (2 ^ ℓ : ℚ) ≤ (p ^ ℓ : ℚ) := by
      exact_mod_cast Nat.pow_le_pow_left hp_ge2 ℓ
    have hceil_le : (1 : ℚ) / eps ≤ (2 ^ ℓ : ℚ) := by
      have hp := Nat.le_pow_clog (by decide : 1 < 2) (Nat.ceil (1 / eps))
      exact (Nat.le_ceil _).trans (by exact_mod_cast hp)
    have h2pos : (0 : ℚ) < (2 ^ ℓ : ℚ) := by positivity
    have hppos : (0 : ℚ) < (p ^ ℓ : ℚ) := by positivity
    calc (1 : ℚ) / (p ^ ℓ : ℚ) ≤ (1 : ℚ) / (2 ^ ℓ : ℚ) := one_div_le_one_div_of_le h2pos h2le
      _ ≤ eps := by
        rw [div_le_iff₀ h2pos]
        have := (div_le_iff₀ heps0).mp hceil_le
        linarith
  refine ⟨?_, ?_, hℓ1⟩
  · intro y
    by_cases hy : ∃ i : Fin m, y i = true
    · rcases hy with ⟨i₀, hi₀⟩
      have hor : orCube m y = true := decide_eq_true ⟨i₀, hi₀⟩
      have hsub :
          Finset.univ.filter (fun r : Fin ℓ → Fin m → ZMod p =>
            (orProbPoly p m ℓ).poly r y ≠ boolToField (ZMod p) (orCube m y)) ⊆
          Finset.univ.filter (fun r : Fin ℓ → Fin m → ZMod p =>
            ∀ t : Fin ℓ, ∑ i : Fin m, r t i * boolToField (ZMod p) (y i) = 0) := by
        intro r hr
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hor, boolToField_true] at hr ⊢
        intro t
        by_contra hnz
        apply hr
        have hpow1 : (∑ i : Fin m, r t i * boolToField (ZMod p) (y i)) ^ (p - 1) = 1 := by
          rw [zmod_pow_pred_eq_ite]; simp [hnz]
        have hfac0 : 1 - (∑ i : Fin m, r t i * boolToField (ZMod p) (y i)) ^ (p - 1) = 0 := by
          rw [hpow1, sub_self]
        change 1 - ∏ s : Fin ℓ,
          (1 - (∑ i : Fin m, r s i * boolToField (ZMod p) (y i)) ^ (p - 1)) = 1
        rw [Finset.prod_eq_zero (Finset.mem_univ t) hfac0, sub_zero]
      have hcard := multi_hyperplane_card_zmod (p := p) (m := m) (ℓ := ℓ)
        (fun i => boolToField (ZMod p) (y i)) i₀ (by simp [hi₀])
      have hle : (Finset.univ.filter (fun r : (orProbPoly p m ℓ).Ω =>
          (orProbPoly p m ℓ).poly r y ≠ boolToField (ZMod p) (orCube m y))).card * p ^ ℓ ≤
          Fintype.card (orProbPoly p m ℓ).Ω :=
        (Nat.mul_le_mul_right _ (Finset.card_le_card hsub)).trans_eq hcard
      have hle_q : ((Finset.univ.filter (fun r : (orProbPoly p m ℓ).Ω =>
          (orProbPoly p m ℓ).poly r y ≠ boolToField (ZMod p) (orCube m y))).card : ℚ) *
          (p ^ ℓ : ℚ) ≤ (Fintype.card (orProbPoly p m ℓ).Ω : ℚ) := by exact_mod_cast hle
      have hppos : (0 : ℚ) < (p ^ ℓ : ℚ) := by positivity
      calc ((Finset.univ.filter (fun r : (orProbPoly p m ℓ).Ω =>
              (orProbPoly p m ℓ).poly r y ≠ boolToField (ZMod p) (orCube m y))).card : ℚ)
          ≤ (Fintype.card (orProbPoly p m ℓ).Ω : ℚ) / (p ^ ℓ : ℚ) := (le_div_iff₀ hppos).mpr hle_q
        _ = (1 / (p ^ ℓ : ℚ)) * (Fintype.card (orProbPoly p m ℓ).Ω : ℚ) := by ring
        _ ≤ eps * (Fintype.card (orProbPoly p m ℓ).Ω : ℚ) :=
            mul_le_mul_of_nonneg_right hpow_eps (Nat.cast_nonneg _)
    · have hor : orCube m y = false := decide_eq_false hy
      have hall0 : ∀ r : (orProbPoly p m ℓ).Ω,
          (orProbPoly p m ℓ).poly r y = boolToField (ZMod p) (orCube m y) := by
        intro r
        rw [hor, boolToField_false]
        change 1 - ∏ t : Fin ℓ, (1 - (∑ i : Fin m, r t i * boolToField (ZMod p) (y i)) ^ (p - 1)) = 0
        have hsum0 : ∀ t : Fin ℓ, (∑ i : Fin m, r t i * boolToField (ZMod p) (y i)) = 0 := by
          intro t
          apply Finset.sum_eq_zero
          intro i _
          have hfalse : y i = false := Bool.eq_false_iff.mpr (fun ht => hy ⟨i, ht⟩)
          simp [hfalse]
        simp [hsum0, zero_pow hp1_ne]
      have hemp : Finset.univ.filter (fun r : (orProbPoly p m ℓ).Ω =>
          (orProbPoly p m ℓ).poly r y ≠ boolToField (ZMod p) (orCube m y)) = ∅ := by
        ext r; simp [hall0 r]
      rw [hemp, Finset.card_empty, Nat.cast_zero]
      exact mul_nonneg heps0.le (Nat.cast_nonneg _)
  · intro y
    by_cases hy : ∀ i : Fin m, y i = true
    · have hand : andCube m y = true := decide_eq_true hy
      have hall1 : ∀ r : (andProbPoly p m ℓ).Ω,
          (andProbPoly p m ℓ).poly r y = boolToField (ZMod p) (andCube m y) := by
        intro r
        rw [hand, boolToField_true]
        change ∏ t : Fin ℓ, (1 - (∑ i : Fin m, r t i * (1 - boolToField (ZMod p) (y i))) ^ (p - 1)) = 1
        have hsum0 : ∀ t : Fin ℓ, (∑ i : Fin m, r t i * (1 - boolToField (ZMod p) (y i))) = 0 := by
          intro t
          apply Finset.sum_eq_zero
          intro i _
          simp [hy i]
        simp [hsum0, zero_pow hp1_ne]
      have hemp : Finset.univ.filter (fun r : (andProbPoly p m ℓ).Ω =>
          (andProbPoly p m ℓ).poly r y ≠ boolToField (ZMod p) (andCube m y)) = ∅ := by
        ext r; simp [hall1 r]
      rw [hemp, Finset.card_empty, Nat.cast_zero]
      exact mul_nonneg heps0.le (Nat.cast_nonneg _)
    · have hand : andCube m y = false := decide_eq_false hy
      push Not at hy
      rcases hy with ⟨i₀, hi₀⟩
      have hi0_f : y i₀ = false := Bool.eq_false_iff.mpr hi₀
      have hsub :
          Finset.univ.filter (fun r : Fin ℓ → Fin m → ZMod p =>
            (andProbPoly p m ℓ).poly r y ≠ boolToField (ZMod p) (andCube m y)) ⊆
          Finset.univ.filter (fun r : Fin ℓ → Fin m → ZMod p =>
            ∀ t : Fin ℓ, ∑ i : Fin m, r t i * (1 - boolToField (ZMod p) (y i)) = 0) := by
        intro r hr
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hand, boolToField_false] at hr ⊢
        intro t
        by_contra hnz
        apply hr
        have hpow1 : (∑ i : Fin m, r t i * (1 - boolToField (ZMod p) (y i))) ^ (p - 1) = 1 := by
          rw [zmod_pow_pred_eq_ite]; simp [hnz]
        have hfac0 : 1 - (∑ i : Fin m, r t i * (1 - boolToField (ZMod p) (y i))) ^ (p - 1) = 0 := by
          rw [hpow1, sub_self]
        change ∏ s : Fin ℓ,
          (1 - (∑ i : Fin m, r s i * (1 - boolToField (ZMod p) (y i))) ^ (p - 1)) = 0
        exact Finset.prod_eq_zero (Finset.mem_univ t) hfac0
      have hcard := multi_hyperplane_card_zmod (p := p) (m := m) (ℓ := ℓ)
        (fun i => 1 - boolToField (ZMod p) (y i)) i₀ (by simp [hi0_f])
      have hle : (Finset.univ.filter (fun r : (andProbPoly p m ℓ).Ω =>
          (andProbPoly p m ℓ).poly r y ≠ boolToField (ZMod p) (andCube m y))).card * p ^ ℓ ≤
          Fintype.card (andProbPoly p m ℓ).Ω :=
        (Nat.mul_le_mul_right _ (Finset.card_le_card hsub)).trans_eq hcard
      have hle_q : ((Finset.univ.filter (fun r : (andProbPoly p m ℓ).Ω =>
          (andProbPoly p m ℓ).poly r y ≠ boolToField (ZMod p) (andCube m y))).card : ℚ) *
          (p ^ ℓ : ℚ) ≤ (Fintype.card (andProbPoly p m ℓ).Ω : ℚ) := by exact_mod_cast hle
      have hppos : (0 : ℚ) < (p ^ ℓ : ℚ) := by positivity
      calc ((Finset.univ.filter (fun r : (andProbPoly p m ℓ).Ω =>
              (andProbPoly p m ℓ).poly r y ≠ boolToField (ZMod p) (andCube m y))).card : ℚ)
          ≤ (Fintype.card (andProbPoly p m ℓ).Ω : ℚ) / (p ^ ℓ : ℚ) := (le_div_iff₀ hppos).mpr hle_q
        _ = (1 / (p ^ ℓ : ℚ)) * (Fintype.card (andProbPoly p m ℓ).Ω : ℚ) := by ring
        _ ≤ eps * (Fintype.card (andProbPoly p m ℓ).Ω : ℚ) :=
            mul_le_mul_of_nonneg_right hpow_eps (Nat.cast_nonneg _)

/-- Exact deterministic polynomial of degree `≤ p - 1` computing `MOD_p` over `ZMod p`. -/
def modPExactProbPoly (p m : Nat) [Fact p.Prime] : ProbPoly (ZMod p) m (p - 1) where
  Ω := Unit
  fintypeΩ := inferInstance
  nonemptyΩ := ⟨()⟩
  poly := fun _ y => (∑ i : Fin m, boolToField (ZMod p) (y i)) ^ (p - 1)
  deg_le := fun _ => by
    have hlin : (fun y : Cube m => ∑ i : Fin m, boolToField (ZMod p) (y i)) ∈ PolyLe (ZMod p) m 1 := by
      have hs : (fun y : Cube m => ∑ i : Fin m, boolToField (ZMod p) (y i)) =
          ∑ i : Fin m, (fun y : Cube m => boolToField (ZMod p) (y i)) := by
        funext y; simp [Finset.sum_apply]
      rw [hs]
      exact Submodule.sum_mem _ fun i _ => coord_mem_polyLe (ZMod p) i
    have hpow := polyLe_pow_mem (ZMod p) hlin (p - 1)
    rw [Nat.mul_one] at hpow
    have heq : ((fun y : Cube m => ∑ i : Fin m, boolToField (ZMod p) (y i)) ^ (p - 1)) =
        fun y : Cube m => (∑ i : Fin m, boolToField (ZMod p) (y i)) ^ (p - 1) := by
      funext y; simp only [Pi.pow_apply]
    rwa [heq] at hpow

/-- `modPExactProbPoly` computes `modPCube p m` with `0` error. -/
theorem modPExactProbPoly_error {p m : Nat} [Fact p.Prime] {eps : ℚ} (heps : 0 ≤ eps) :
    HasProbPolyError (modPExactProbPoly p m) (modPCube p m) eps := by
  intro y
  have heq : (modPExactProbPoly p m).poly () y = boolToField (ZMod p) (modPCube p m y) := by
    change (∑ i : Fin m, boolToField (ZMod p) (y i)) ^ (p - 1) = _
    rw [zmod_modP_pow_exact Finset.univ y]
    rfl
  have hcard0 : (Finset.univ.filter (fun ω : (modPExactProbPoly p m).Ω =>
      (modPExactProbPoly p m).poly ω y ≠ boolToField (ZMod p) (modPCube p m y))).card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro ω _
    cases ω
    exact not_not.mpr heq
  rw [hcard0, Nat.cast_zero]
  exact mul_nonneg heps (Nat.cast_nonneg _)

/-! ### Self-Contained `Lemma 9` via Multilinear `MAJ_{2k+1}` Indicator Polynomial -/

/-- Exact multilinear indicator polynomial of `MAJ_m` evaluated on arbitrary field-valued functions
`P : Fin m → FuncSpace F n`:
`∑_{2 * |S| ≥ m} ∏_{i ∈ Fin m} (if i ∈ S then P i else 1 - P i)`. -/
def majIndicatorPoly (F : Type*) [Field F] {n : Nat} (m : Nat)
    (P : Fin m → FuncSpace F n) : FuncSpace F n :=
  ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin m) => m ≤ 2 * S.card),
    ∏ i : Fin m, (if i ∈ S then P i else 1 - P i)

private theorem majIndicatorPoly_mem_polyLe (F : Type*) [Field F] {n m D : Nat}
    (P : Fin m → FuncSpace F n) (hP : ∀ i : Fin m, P i ∈ PolyLe F n D) :
    majIndicatorPoly F m P ∈ PolyLe F n (m * D) := by
  apply Submodule.sum_mem
  intro S _
  have hprod := polyLe_prod_mem F (Finset.univ : Finset (Fin m))
    (fun i => if i ∈ S then P i else 1 - P i) (fun _ => D)
    (fun i _ => by
      by_cases hi : i ∈ S
      · simp [hi, hP i]
      · simp [hi]; exact Submodule.sub_mem _ (one_mem_polyLe F n D) (hP i))
  simpa [Finset.sum_const, smul_eq_mul] using hprod

private theorem majIndicatorPoly_eval_zero_of_majority {F : Type*} [Field F] [DecidableEq F] {k : Nat}
    (y : Fin (2 * k + 1) → F)
    (hz : k + 1 ≤ (Finset.univ.filter (fun i : Fin (2 * k + 1) => y i = 0)).card) :
    (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin (2 * k + 1)) => 2 * k + 1 ≤ 2 * S.card),
      ∏ i : Fin (2 * k + 1), (if i ∈ S then y i else 1 - y i)) = 0 := by
  apply Finset.sum_eq_zero
  intro S hS
  rw [Finset.mem_filter] at hS
  let Z := Finset.univ.filter (fun i : Fin (2 * k + 1) => y i = 0)
  have hinter : (S ∩ Z).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hdisj : Disjoint S Z := Finset.disjoint_iff_inter_eq_empty.mpr hemp
    have hcard := Finset.card_union_of_disjoint hdisj
    have hZc : k + 1 ≤ Z.card := hz
    have hle : (S ∪ Z).card ≤ 2 * k + 1 := by
      simpa [Fintype.card_fin] using Finset.card_le_univ (S ∪ Z)
    have hSk : k + 1 ≤ S.card := by omega
    rw [hcard] at hle
    omega
  rcases hinter with ⟨i₀, hi₀⟩
  obtain ⟨hi₀S, hi₀Z⟩ := Finset.mem_inter.mp hi₀
  have hy0 : y i₀ = 0 := (Finset.mem_filter.mp hi₀Z).2
  apply Finset.prod_eq_zero (Finset.mem_univ i₀)
  simp [hi₀S, hy0]

private theorem finset_prod_add_powerset {F : Type*} [CommRing F] {α : Type*} [DecidableEq α]
    (B : Finset α) (y : α → F) :
    (∑ T ∈ B.powerset, ∏ i ∈ B, (if i ∈ T then y i else 1 - y i)) =
      ∏ i ∈ B, (y i + (1 - y i)) := by
  rw [Finset.prod_add (s := B) (f := y) (g := fun i => 1 - y i)]
  apply Finset.sum_congr rfl
  intro T hT
  rw [Finset.mem_powerset] at hT
  have hdisj : Disjoint T (B \ T) := disjoint_sdiff_self_right
  have hunion : T ∪ (B \ T) = B := Finset.union_sdiff_of_subset hT
  have hprod_eq : (∏ i ∈ T, y i) * ∏ i ∈ B \ T, (1 - y i) =
      (∏ i ∈ T, (if i ∈ T then y i else 1 - y i)) *
      (∏ i ∈ B \ T, (if i ∈ T then y i else 1 - y i)) := by
    congr 1
    · exact Finset.prod_congr rfl (fun i hi => by simp [hi])
    · exact Finset.prod_congr rfl (fun i hi => by simp [(Finset.mem_sdiff.mp hi).2])
  rw [hprod_eq, ← Finset.prod_union hdisj, hunion]

private theorem majIndicatorPoly_eval_one_of_majority {F : Type*} [Field F] [DecidableEq F] {k : Nat}
    (y : Fin (2 * k + 1) → F)
    (ho : k + 1 ≤ (Finset.univ.filter (fun i : Fin (2 * k + 1) => y i = 1)).card) :
    (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin (2 * k + 1)) => 2 * k + 1 ≤ 2 * S.card),
      ∏ i : Fin (2 * k + 1), (if i ∈ S then y i else 1 - y i)) = 1 := by
  let A := Finset.univ.filter (fun i : Fin (2 * k + 1) => y i = 1)
  have hkeep : ∀ S : Finset (Fin (2 * k + 1)),
      S ∈ Finset.univ.filter (fun S : Finset (Fin (2 * k + 1)) => 2 * k + 1 ≤ 2 * S.card) →
      ¬ A ⊆ S → (∏ i : Fin (2 * k + 1), (if i ∈ S then y i else 1 - y i)) = 0 := by
    intro S _ hnsub
    rcases Finset.not_subset.mp hnsub with ⟨i₀, hi₀A, hi₀S⟩
    rw [Finset.mem_filter] at hi₀A
    apply Finset.prod_eq_zero (Finset.mem_univ i₀)
    simp [hi₀S, hi₀A.2]
  have hsub_all :
      Finset.univ.filter (fun S : Finset (Fin (2 * k + 1)) => A ⊆ S) ⊆
      Finset.univ.filter (fun S : Finset (Fin (2 * k + 1)) => 2 * k + 1 ≤ 2 * S.card) := by
    intro S hS
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS ⊢
    have hAc : k + 1 ≤ A.card := ho
    have hSc : A.card ≤ S.card := Finset.card_le_card hS
    omega
  rw [← Finset.sum_subset hsub_all (fun S hS1 hS2 => hkeep S hS1 (by simpa using hS2))]
  let B := Aᶜ
  have hdisj_AB : Disjoint A B := disjoint_compl_right
  have hunion_AB : A ∪ B = Finset.univ := Finset.union_compl A
  have hbij :
      (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin (2 * k + 1)) => A ⊆ S),
        ∏ i : Fin (2 * k + 1), (if i ∈ S then y i else 1 - y i)) =
      ∑ T ∈ B.powerset, ∏ i ∈ B, (if i ∈ T then y i else 1 - y i) := by
    apply Finset.sum_bij (fun S _ => S \ A)
    · intro S _; rw [Finset.mem_powerset]; intro i hi; simp [B, (Finset.mem_sdiff.mp hi).2]
    · intro S₁ hS₁ S₂ hS₂ hEq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS₁ hS₂
      rw [← Finset.union_sdiff_of_subset hS₁, ← Finset.union_sdiff_of_subset hS₂, hEq]
    · intro T hT
      rw [Finset.mem_powerset] at hT
      refine ⟨A ∪ T, by simp, ?_⟩
      ext i
      simp only [Finset.mem_sdiff, Finset.mem_union]
      constructor
      · rintro ⟨hiA | hiT, hniA⟩
        · exact absurd hiA hniA
        · exact hiT
      · intro hiT
        have hiB : i ∈ B := hT hiT
        have hniA : i ∉ A := by simpa [B] using hiB
        exact ⟨Or.inr hiT, hniA⟩
    · intro S hS
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
      rw [← hunion_AB, Finset.prod_union hdisj_AB]
      have hA_prod : ∏ i ∈ A, (if i ∈ S then y i else 1 - y i) = 1 := by
        apply Finset.prod_eq_one
        intro i hi
        simp [hS hi, (Finset.mem_filter.mp hi).2]
      rw [hA_prod, one_mul]
      apply Finset.prod_congr rfl
      intro i hi
      have hniA : i ∉ A := by simpa [B] using hi
      simp [Finset.mem_sdiff, hniA]
  rw [hbij, finset_prod_add_powerset]
  apply Finset.prod_eq_one
  intro i _
  ring

private theorem choose_succ_le_pow_two (k : Nat) :
    Nat.choose (2 * k + 1) (k + 1) ≤ 2 ^ (2 * k) := by
  have hsym : Nat.choose (2 * k + 1) (k + 1) = Nat.choose (2 * k + 1) k := by
    have := Nat.choose_symm (show k ≤ 2 * k + 1 by omega)
    simpa [show 2 * k + 1 - k = k + 1 by omega] using this
  have hsum : Nat.choose (2 * k + 1) k + Nat.choose (2 * k + 1) (k + 1) ≤
      ∑ j ∈ Finset.range (2 * k + 2), Nat.choose (2 * k + 1) j := by
    have hk_mem : k ∈ Finset.range (2 * k + 2) := Finset.mem_range.mpr (by omega)
    have hk1_mem : k + 1 ∈ Finset.range (2 * k + 2) := Finset.mem_range.mpr (by omega)
    have hdisj : Disjoint ({k} : Finset Nat) {k + 1} := by simp
    have hsub : ({k, k + 1} : Finset Nat) ⊆ Finset.range (2 * k + 2) := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have h1 := Finset.sum_le_sum_of_subset (f := fun j => Nat.choose (2 * k + 1) j) hsub
    simpa [Finset.sum_pair (by omega : k ≠ k + 1)] using h1
  rw [Nat.sum_range_choose, hsym.symm, pow_succ'] at hsum
  omega

private theorem card_pi_subset_bad {Ω : Type} [Fintype Ω] [DecidableEq Ω] (m : Nat)
    (Bad : Finset Ω) (S : Finset (Fin m)) :
    (Finset.univ.filter (fun ω : Fin m → Ω => ∀ i ∈ S, ω i ∈ Bad)).card =
      Bad.card ^ S.card * Fintype.card Ω ^ (m - S.card) := by
  let e : (Fin m → Ω) ≃ ({i : Fin m // i ∈ S} → Ω) × ({i : Fin m // i ∉ S} → Ω) :=
    { toFun := fun ω => (fun i => ω i.1, fun i => ω i.1)
      invFun := fun p i => if h : i ∈ S then p.1 ⟨i, h⟩ else p.2 ⟨i, h⟩
      left_inv := fun ω => by funext i; by_cases h : i ∈ S <;> simp [h]
      right_inv := fun ⟨p₁, p₂⟩ => by
        apply Prod.ext <;> funext ⟨i, hi⟩ <;> simp [hi] }
  have h1 : (Finset.univ.filter (fun ω : Fin m → Ω => ∀ i ∈ S, ω i ∈ Bad)).card =
      (Fintype.piFinset (fun _ : {i : Fin m // i ∈ S} => Bad)).card *
        Fintype.card ({i : Fin m // i ∉ S} → Ω) := by
    rw [← Finset.card_univ, ← Finset.card_product]
    apply Finset.card_bij (fun ω _ => e ω)
    · intro ω hω
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω
      simp only [Finset.mem_product, Fintype.mem_piFinset, Finset.mem_univ, and_true]
      exact fun ⟨i, hi⟩ => hω i hi
    · intro _ _ _ _ hEq; exact e.injective hEq
    · rintro ⟨p₁, p₂⟩ hp
      simp only [Finset.mem_product, Fintype.mem_piFinset, Finset.mem_univ, and_true] at hp
      refine ⟨e.symm (p₁, p₂), ?_, e.apply_symm_apply _⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      intro i hi
      simpa [e, hi] using hp ⟨i, hi⟩
  have hc1 : Fintype.card {i : Fin m // i ∈ S} = S.card := Fintype.card_coe S
  have hc2 : Fintype.card {i : Fin m // i ∉ S} = m - S.card := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, hc1]
  rw [h1, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, hc1, Fintype.card_fun, hc2]

/-- **`Lemma 9` (Kopparty–Srinivasan Error Amplification Inlined Self-Contained via `MAJ_{2k+1}`):**
For any field `F`, any `0 < eps ≤ 1 / 2`, and any `(1 / 8)`-error probabilistic polynomial
`P : ProbPoly F n D` for `f : Cube n → Bool`, setting `L := Nat.clog 2 (Nat.ceil (1 / eps))` (`≥ 1`)
and `k := L - 1` produces a probabilistic polynomial of degree `(2 * k + 1) * D ≤ 3 * L * D`
computing `f` with pointwise error at most `eps`. -/
noncomputable def ProbPoly.ampMaj {F : Type*} [Field F] {n D : Nat}
    (P : ProbPoly F n D) (k : Nat) : ProbPoly F n ((2 * k + 1) * D) where
  Ω := Fin (2 * k + 1) → P.Ω
  fintypeΩ := inferInstance
  nonemptyΩ := ⟨fun _ => Classical.arbitrary P.Ω⟩
  poly := fun ω => majIndicatorPoly F (2 * k + 1) (fun i => P.poly (ω i))
  deg_le := fun ω => majIndicatorPoly_mem_polyLe F _ (fun i => P.deg_le (ω i))

/-- **`Lemma 9` Error Bound (`rs17_prob_poly_error_amp`):**
`[P2-RS17-LEM9]` enforced: requires `0 < eps ≤ 1 / 2`, yielding `1 ≤ Nat.clog 2 (Nat.ceil (1 / eps))`
and `HasProbPolyError (P.ampMaj (L - 1)) f eps` with degree `(2 * (L - 1) + 1) * D ≤ 3 * L * D`. -/
theorem rs17_prob_poly_error_amp {F : Type*} [Field F] [DecidableEq F] {n D : Nat}
    (P : ProbPoly F n D) (f : Cube n → Bool) (hP : HasProbPolyError P f (1 / 8))
    {eps : ℚ} (heps0 : 0 < eps) (heps1 : eps ≤ 1 / 2) :
    let L := Nat.clog 2 (Nat.ceil (1 / eps))
    1 ≤ L ∧ (2 * (L - 1) + 1) * D ≤ 3 * L * D ∧
    HasProbPolyError (P.ampMaj (L - 1)) f eps := by
  classical
  let L := Nat.clog 2 (Nat.ceil (1 / eps))
  have hceil_ge2 : 2 ≤ Nat.ceil (1 / eps) := by
    have h1 : (2 : ℚ) ≤ 1 / eps := by rw [le_div_iff₀ heps0]; linarith
    exact_mod_cast h1.trans (Nat.le_ceil _)
  have hL1 : 1 ≤ L := by
    by_contra hlt
    have h0 : L = 0 := by omega
    have hp := Nat.le_pow_clog (by decide : 1 < 2) (Nat.ceil (1 / eps))
    change Nat.ceil (1 / eps) ≤ 2 ^ L at hp
    rw [h0, pow_zero] at hp
    omega
  let k := L - 1
  have hdeg_le : (2 * k + 1) * D ≤ 3 * L * D := Nat.mul_le_mul_right D (by omega)
  refine ⟨hL1, hdeg_le, fun x => ?_⟩
  let Bad : Finset P.Ω := Finset.univ.filter (fun ω₀ => P.poly ω₀ x ≠ boolToField F (f x))
  have hBad8 : 8 * Bad.card ≤ Fintype.card P.Ω := by
    have h1 : (Bad.card : ℚ) ≤ ((1 : ℚ) / 8) * (Fintype.card P.Ω : ℚ) := hP x
    exact_mod_cast (show (8 * Bad.card : ℚ) ≤ (Fintype.card P.Ω : ℚ) by linarith)
  have hsub_bad :
      Finset.univ.filter (fun ω : (P.ampMaj k).Ω =>
        (P.ampMaj k).poly ω x ≠ boolToField F (f x)) ⊆
      (Finset.powersetCard (k + 1) (Finset.univ : Finset (Fin (2 * k + 1)))).biUnion
        (fun S => Finset.univ.filter (fun ω : (P.ampMaj k).Ω => ∀ i ∈ S, ω i ∈ Bad)) := by
    intro ω hω
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω
    let badCoords := Finset.univ.filter (fun i : Fin (2 * k + 1) => ω i ∈ Bad)
    have hbad_ge : k + 1 ≤ badCoords.card := by
      by_contra hlt
      have hgood_ge : k + 1 ≤ (Finset.univ.filter (fun i : Fin (2 * k + 1) =>
          P.poly (ω i) x = boolToField F (f x))).card := by
        have hcomp : Finset.univ.filter (fun i : Fin (2 * k + 1) =>
            P.poly (ω i) x = boolToField F (f x)) = badCoordsᶜ := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl, badCoords,
            Bad, ne_eq, not_not]
        rw [hcomp, Finset.card_compl, Fintype.card_fin]
        omega
      apply hω
      dsimp only [ProbPoly.ampMaj, majIndicatorPoly]
      rw [Finset.sum_apply]
      have hif : ∀ (S : Finset (Fin (2 * k + 1))),
          (∏ i : Fin (2 * k + 1), (if i ∈ S then P.poly (ω i) else 1 - P.poly (ω i))) x =
            ∏ i : Fin (2 * k + 1), (if i ∈ S then P.poly (ω i) x else 1 - P.poly (ω i) x) := by
        intro S
        rw [Finset.prod_apply]
        apply Finset.prod_congr rfl
        intro i _
        by_cases hi : i ∈ S <;> simp [hi]
      simp_rw [hif]
      cases hfx : f x
      · rw [boolToField_false]
        apply majIndicatorPoly_eval_zero_of_majority
        simpa [hfx] using hgood_ge
      · rw [boolToField_true]
        apply majIndicatorPoly_eval_one_of_majority
        simpa [hfx] using hgood_ge
    obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq hbad_ge
    rw [Finset.mem_biUnion]
    refine ⟨S, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hScard⟩, ?_⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    intro i hi
    exact (Finset.mem_filter.mp (hSsub hi)).2
  have hcard_union :
      (Finset.univ.filter (fun ω : (P.ampMaj k).Ω =>
        (P.ampMaj k).poly ω x ≠ boolToField F (f x))).card ≤
      2 ^ (2 * k) * Bad.card ^ (k + 1) * Fintype.card P.Ω ^ k := by
    have h1 := (Finset.card_le_card hsub_bad).trans Finset.card_biUnion_le
    have hterm : ∀ S ∈ Finset.powersetCard (k + 1) (Finset.univ : Finset (Fin (2 * k + 1))),
        (Finset.univ.filter (fun ω : (P.ampMaj k).Ω => ∀ i ∈ S, ω i ∈ Bad)).card =
          Bad.card ^ (k + 1) * Fintype.card P.Ω ^ k := by
      intro S hS
      rw [Finset.mem_powersetCard] at hS
      have hcp : (Finset.univ.filter (fun ω : (P.ampMaj k).Ω => ∀ i ∈ S, ω i ∈ Bad)).card =
          Bad.card ^ S.card * Fintype.card P.Ω ^ (2 * k + 1 - S.card) := by
        rw [← card_pi_subset_bad (2 * k + 1) Bad S]
        exact Finset.card_bij (fun ω _ => (ω : Fin (2 * k + 1) → P.Ω))
          (fun _ hω => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hω).2⟩)
          (fun _ _ _ _ h => h)
          (fun ω hω => ⟨(ω : (P.ampMaj k).Ω),
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hω).2⟩, rfl⟩)
      rw [hcp, hS.2, show 2 * k + 1 - (k + 1) = k by omega]
    have hsum_eq : (∑ S ∈ Finset.powersetCard (k + 1) (Finset.univ : Finset (Fin (2 * k + 1))),
        (Finset.univ.filter (fun ω : (P.ampMaj k).Ω => ∀ i ∈ S, ω i ∈ Bad)).card) =
        Nat.choose (2 * k + 1) (k + 1) * (Bad.card ^ (k + 1) * Fintype.card P.Ω ^ k) := by
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, Finset.card_powersetCard,
        Finset.card_univ, Fintype.card_fin]
    rw [hsum_eq] at h1
    have h2 : Nat.choose (2 * k + 1) (k + 1) * (Bad.card ^ (k + 1) * Fintype.card P.Ω ^ k) ≤
        2 ^ (2 * k) * (Bad.card ^ (k + 1) * Fintype.card P.Ω ^ k) :=
      Nat.mul_le_mul_right _ (choose_succ_le_pow_two k)
    exact h1.trans (h2.trans_eq (by ring))
  have hmul_pow :
      2 ^ (k + 3) * (Finset.univ.filter (fun ω : (P.ampMaj k).Ω =>
        (P.ampMaj k).poly ω x ≠ boolToField F (f x))).card ≤
      Fintype.card (P.ampMaj k).Ω := by
    calc 2 ^ (k + 3) * (Finset.univ.filter (fun ω : (P.ampMaj k).Ω =>
            (P.ampMaj k).poly ω x ≠ boolToField F (f x))).card
        ≤ 2 ^ (k + 3) * (2 ^ (2 * k) * Bad.card ^ (k + 1) * Fintype.card P.Ω ^ k) :=
          Nat.mul_le_mul_left _ hcard_union
      _ = (8 * Bad.card) ^ (k + 1) * Fintype.card P.Ω ^ k := by
          have hpow8 : 2 ^ (k + 3) * 2 ^ (2 * k) = 8 ^ (k + 1) := by
            rw [← pow_add, show k + 3 + 2 * k = 3 * (k + 1) by omega, pow_mul]
            norm_num
          rw [mul_pow, ← mul_assoc, ← mul_assoc]
          congr 2
      _ ≤ Fintype.card P.Ω ^ (k + 1) * Fintype.card P.Ω ^ k :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hBad8 (k + 1))
      _ = Fintype.card (P.ampMaj k).Ω := by
          change Fintype.card P.Ω ^ (k + 1) * Fintype.card P.Ω ^ k =
            Fintype.card (Fin (2 * k + 1) → P.Ω)
          rw [Fintype.card_fun, Fintype.card_fin, ← pow_add, show k + 1 + k = 2 * k + 1 by omega]
  have h2L_le : (2 ^ L : Nat) ≤ 2 ^ (k + 3) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  have hceil_le : (1 : ℚ) / eps ≤ (2 ^ L : ℚ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) (Nat.ceil (1 / eps)))
  have hpow_eps : (1 : ℚ) / (2 ^ (k + 3) : ℚ) ≤ eps := by
    have h2L_pos : (0 : ℚ) < (2 ^ L : ℚ) := by positivity
    have h2k_pos : (0 : ℚ) < (2 ^ (k + 3) : ℚ) := by positivity
    calc (1 : ℚ) / (2 ^ (k + 3) : ℚ) ≤ (1 : ℚ) / (2 ^ L : ℚ) :=
          one_div_le_one_div_of_le h2L_pos (by exact_mod_cast h2L_le)
      _ ≤ eps := by
        rw [div_le_iff₀ h2L_pos]
        have := (div_le_iff₀ heps0).mp hceil_le
        linarith
  have hmul_q : ((Finset.univ.filter (fun ω : (P.ampMaj k).Ω =>
      (P.ampMaj k).poly ω x ≠ boolToField F (f x))).card : ℚ) * (2 ^ (k + 3) : ℚ) ≤
      (Fintype.card (P.ampMaj k).Ω : ℚ) := by
    exact_mod_cast (by simpa [mul_comm] using hmul_pow)
  have h2k_pos : (0 : ℚ) < (2 ^ (k + 3) : ℚ) := by positivity
  calc ((Finset.univ.filter (fun ω : (P.ampMaj k).Ω =>
          (P.ampMaj k).poly ω x ≠ boolToField F (f x))).card : ℚ)
      ≤ (Fintype.card (P.ampMaj k).Ω : ℚ) / (2 ^ (k + 3) : ℚ) := (le_div_iff₀ h2k_pos).mpr hmul_q
    _ = (1 / (2 ^ (k + 3) : ℚ)) * (Fintype.card (P.ampMaj k).Ω : ℚ) := by ring
    _ ≤ eps * (Fintype.card (P.ampMaj k).Ω : ℚ) :=
        mul_le_mul_of_nonneg_right hpow_eps (Nat.cast_nonneg _)

/-- Corollary of `Lemma 9` in `probPolyDeg` form (`[P2-RS17-LEM9]`). -/
theorem rs17_prob_poly_deg_amp {F : Type*} [Field F] [DecidableEq F] {n : Nat}
    (f : Cube n → Bool) {eps : ℚ} (heps0 : 0 < eps) (heps1 : eps ≤ 1 / 2) :
    probPolyDeg F f eps ≤
      3 * Nat.clog 2 (Nat.ceil (1 / eps)) * probPolyDeg F f (1 / 8) := by
  obtain ⟨P, hP⟩ :=
    (probPolyDeg_le_iff (F := F) (by norm_num : (0 : ℚ) ≤ 1 / 8) (f := f)
      (D := probPolyDeg F f (1 / 8))).mp le_rfl
  have hamp := rs17_prob_poly_error_amp P f hP heps0 heps1
  exact (probPolyDeg_le_iff heps0.le).mpr ⟨(P.ampMaj _).mono hamp.2.1, hamp.2.2⟩

/-! ## Section 3: `Theorem 10` — Improved Probabilistic Polynomial Degree for `AC⁰[MOD_p]` Formulas -/

/-- The `Theorem 10` upper bound `3 * (p - 1) * (60 * (p - 1) * ((1 / d) * log₂ s + 1)) ^ d`
with leading `(p - 1)` factor (`[P2-RS17-FP-BASE]`). -/
noncomputable def thm10Bound (p s d : Nat) : ℝ :=
  3 * ((p : ℝ) - 1) * (60 * ((p : ℝ) - 1) * ((1 / (d : ℝ)) * Real.logb 2 (s : ℝ) + 1)) ^ d

/-- Elementary polynomial inequality `p_{a,d}(b) ≥ 0`:
`(b + 1) * (a / d + 1)^d ≤ ((a + b) / (d + 1) + 1)^(d + 1)` for all `a, b ≥ 0` and `d ≥ 1`. -/
theorem rs17_poly_ad_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) {d : Nat} (hd : 1 ≤ d) :
    (b + 1) * (a / (d : ℝ) + 1) ^ d ≤ ((a + b) / ((d + 1 : Nat) : ℝ) + 1) ^ (d + 1) := by
  let u : ℝ := a / (d : ℝ) + 1
  let v : ℝ := b + 1
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hu_pos : 0 < u := by dsimp [u]; positivity
  have hv_pos : 0 < v := by dsimp [v]; linarith
  let δ : ℝ := (v / u - 1) / ((d + 1 : Nat) : ℝ)
  have h1δ_eq : 1 + δ = ((d : ℝ) + v / u) / ((d + 1 : Nat) : ℝ) := by
    dsimp [δ]; push_cast; field_simp; ring
  have hδ_ge : -1 ≤ δ := by
    have hpos : 0 < 1 + δ := by
      rw [h1δ_eq]
      have : 0 < (d : ℝ) + v / u := by positivity
      positivity
    linarith
  have hbern := one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ δ) (d + 1)
  have hmean : u * (1 + δ) = (a + b) / ((d + 1 : Nat) : ℝ) + 1 := by
    rw [h1δ_eq]
    have hdu : (d : ℝ) * u = a + (d : ℝ) := by dsimp [u]; field_simp [hd_pos.ne']
    have huv : u * ((d : ℝ) + v / u) = (d : ℝ) * u + v := by
      field_simp [hu_pos.ne']
    calc u * (((d : ℝ) + v / u) / ((d + 1 : Nat) : ℝ))
        = (u * ((d : ℝ) + v / u)) / ((d + 1 : Nat) : ℝ) := by ring
      _ = ((d : ℝ) * u + v) / ((d + 1 : Nat) : ℝ) := by rw [huv]
      _ = (a + (d : ℝ) + (b + 1)) / ((d + 1 : Nat) : ℝ) := by rw [hdu]
      _ = (a + b) / ((d + 1 : Nat) : ℝ) + 1 := by push_cast; field_simp; ring
  have hrhs_eq : 1 + ((d + 1 : Nat) : ℝ) * δ = v / u := by
    dsimp [δ]; push_cast; field_simp; ring
  rw [hrhs_eq] at hbern
  have hpow_nonneg : 0 ≤ u ^ (d + 1) := pow_nonneg hu_pos.le (d + 1)
  have hmul := mul_le_mul_of_nonneg_left hbern hpow_nonneg
  have hlhs_eq : u ^ (d + 1) * (v / u) = v * u ^ d := by
    rw [pow_succ]; field_simp [hu_pos.ne']
  have hpow_mul : u ^ (d + 1) * (1 + δ) ^ (d + 1) = (u * (1 + δ)) ^ (d + 1) := by
    rw [mul_pow]
  rw [hlhs_eq, hpow_mul, hmean] at hmul
  exact hmul

/-- Ceiling-log bound for `Lemma 9` inside `Theorem 10`:
`Nat.clog 2 (Nat.ceil (16 * r)) ≤ 5 * (log₂ r + 1)` for all `r ≥ 1`. -/
theorem rs17_clog_16_mul_le {r : ℝ} (hr : 1 ≤ r) :
    (Nat.clog 2 (Nat.ceil (16 * r)) : ℝ) ≤ 5 * (Real.logb 2 r + 1) := by
  have hlog_nn : 0 ≤ Real.logb 2 r := Real.logb_nonneg (by norm_num) hr
  by_cases hle32 : Nat.ceil (16 * r) ≤ 32
  · have hclog : Nat.clog 2 (Nat.ceil (16 * r)) ≤ 5 := by
      calc Nat.clog 2 (Nat.ceil (16 * r)) ≤ Nat.clog 2 32 := Nat.clog_mono_right 2 hle32
        _ = 5 := by decide
    have h5 : (Nat.clog 2 (Nat.ceil (16 * r)) : ℝ) ≤ 5 := by exact_mod_cast hclog
    linarith
  · have hgt32 : 32 < Nat.ceil (16 * r) := Nat.lt_of_not_le hle32
    have hr2 : 2 < r := by
      have h1 : (32 : ℝ) < 16 * r := Nat.lt_ceil.mp hgt32
      linarith
    have hlog_gt1 : 1 < Real.logb 2 r := by
      calc (1 : ℝ) = Real.logb 2 2 := (Real.logb_self_eq_one (by norm_num)).symm
        _ < Real.logb 2 r := Real.logb_lt_logb (by norm_num) (by norm_num) hr2
    have hclog_ge6 : 6 ≤ Nat.clog 2 (Nat.ceil (16 * r)) := by
      by_contra hlt6
      have h5 : Nat.clog 2 (Nat.ceil (16 * r)) ≤ 5 := by omega
      have hp := Nat.le_pow_clog (by decide : 1 < 2) (Nat.ceil (16 * r))
      have h25 : 2 ^ Nat.clog 2 (Nat.ceil (16 * r)) ≤ 2 ^ 5 := Nat.pow_le_pow_right (by decide) h5
      omega
    have hpred := Nat.pow_pred_clog_lt_self (by norm_num : 1 < 2) (by omega : 1 < Nat.ceil (16 * r))
    have hpred_r : (2 ^ (Nat.clog 2 (Nat.ceil (16 * r)) - 1) : ℝ) < (Nat.ceil (16 * r) : ℝ) := by
      exact_mod_cast hpred
    have hceil_lt : (Nat.ceil (16 * r) : ℝ) < 32 * r := by
      have h2 := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 16 * r by positivity)
      linarith
    have hpow_r : (2 : ℝ) ^ ((Nat.clog 2 (Nat.ceil (16 * r)) - 6 : Nat) : ℝ) < r := by
      have h1 : ((2 ^ (Nat.clog 2 (Nat.ceil (16 * r)) - 1) : Nat) : ℝ) < 32 * r :=
        by exact_mod_cast hpred_r.trans hceil_lt
      have hexp : Nat.clog 2 (Nat.ceil (16 * r)) - 1 = (Nat.clog 2 (Nat.ceil (16 * r)) - 6) + 5 := by
        omega
      rw [hexp, pow_add] at h1
      push_cast at h1
      have h32 : (2 : ℝ) ^ (Nat.clog 2 (Nat.ceil (16 * r)) - 6) < r := by nlinarith
      simpa [Real.rpow_natCast] using h32
    have hlog_lt : ((Nat.clog 2 (Nat.ceil (16 * r)) - 6 : Nat) : ℝ) < Real.logb 2 r := by
      calc ((Nat.clog 2 (Nat.ceil (16 * r)) - 6 : Nat) : ℝ)
          = Real.logb 2 ((2 : ℝ) ^ ((Nat.clog 2 (Nat.ceil (16 * r)) - 6 : Nat) : ℝ)) := by
              rw [Real.logb_rpow (by norm_num) (by norm_num)]
        _ < Real.logb 2 r := Real.logb_lt_logb (by norm_num) (by positivity) hpow_r
    have hsub_r : ((Nat.clog 2 (Nat.ceil (16 * r)) - 6 : Nat) : ℝ) =
        (Nat.clog 2 (Nat.ceil (16 * r)) : ℝ) - 6 := by
      rw [Nat.cast_sub hclog_ge6]; norm_num
    rw [hsub_r] at hlog_lt
    linarith

/-- Monotonicity of `thm10Bound p s d` in the depth parameter `d`. -/
theorem rs17_thm10_bound_mono {p s : Nat} (hp : 2 ≤ p) (hs : 1 ≤ s) {d₁ d₂ : Nat} (hd : d₁ ≤ d₂) :
    thm10Bound p s d₁ ≤ thm10Bound p s d₂ := by
  have hstep : ∀ d : Nat, thm10Bound p s d ≤ thm10Bound p s (d + 1) := by
    intro d
    have hp1_r : ((p - 1 : Nat) : ℝ) = (p : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; norm_num
    have hp1 : (1 : ℝ) ≤ (p : ℝ) - 1 := by
      rw [← hp1_r]; exact_mod_cast (by omega : 1 ≤ p - 1)
    have hs_r : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
    have hlog_nn : 0 ≤ Real.logb 2 (s : ℝ) := Real.logb_nonneg (by norm_num) hs_r
    rcases Nat.eq_zero_or_pos d with rfl | hd_pos
    · unfold thm10Bound
      simp only [Nat.cast_zero, div_zero, zero_mul, zero_add, pow_zero, mul_one,
        Nat.cast_one, div_one, pow_one]
      have h1 : (60 : ℝ) * ((p : ℝ) - 1) * (Real.logb 2 (s : ℝ) + 1) ≥ 1 := by nlinarith
      nlinarith
    · unfold thm10Bound
      have had := rs17_poly_ad_nonneg hlog_nn (le_refl (0 : ℝ)) hd_pos
      simp only [zero_add, add_zero, one_mul] at had
      have h60_ge1 : (1 : ℝ) ≤ 60 * ((p : ℝ) - 1) := by linarith
      have hbase : (60 * ((p : ℝ) - 1) * ((1 / (d : ℝ)) * Real.logb 2 (s : ℝ) + 1)) ^ d ≤
          (60 * ((p : ℝ) - 1) * ((1 / ((d + 1 : Nat) : ℝ)) * Real.logb 2 (s : ℝ) + 1)) ^ (d + 1) := by
        rw [mul_pow (60 * ((p : ℝ) - 1)), mul_pow (60 * ((p : ℝ) - 1)),
          pow_succ' (60 * ((p : ℝ) - 1)) d]
        have hmul_c : (60 * ((p : ℝ) - 1)) ^ d * (Real.logb 2 (s : ℝ) / (d : ℝ) + 1) ^ d ≤
            (60 * ((p : ℝ) - 1)) ^ d * (Real.logb 2 (s : ℝ) / ((d + 1 : Nat) : ℝ) + 1) ^ (d + 1) :=
          mul_le_mul_of_nonneg_left (by simpa [one_div_mul_eq_div] using had) (by positivity)
        have h60_mul : (60 * ((p : ℝ) - 1)) ^ d *
            (Real.logb 2 (s : ℝ) / ((d + 1 : Nat) : ℝ) + 1) ^ (d + 1) ≤
            (60 * ((p : ℝ) - 1)) * (60 * ((p : ℝ) - 1)) ^ d *
            (Real.logb 2 (s : ℝ) / ((d + 1 : Nat) : ℝ) + 1) ^ (d + 1) := by
          have hnn : 0 ≤ (60 * ((p : ℝ) - 1)) ^ d *
              (Real.logb 2 (s : ℝ) / ((d + 1 : Nat) : ℝ) + 1) ^ (d + 1) := by positivity
          calc (60 * ((p : ℝ) - 1)) ^ d *
                (Real.logb 2 (s : ℝ) / ((d + 1 : Nat) : ℝ) + 1) ^ (d + 1)
              = 1 * ((60 * ((p : ℝ) - 1)) ^ d *
                  (Real.logb 2 (s : ℝ) / ((d + 1 : Nat) : ℝ) + 1) ^ (d + 1)) := by ring
            _ ≤ (60 * ((p : ℝ) - 1)) * ((60 * ((p : ℝ) - 1)) ^ d *
                  (Real.logb 2 (s : ℝ) / ((d + 1 : Nat) : ℝ) + 1) ^ (d + 1)) :=
                mul_le_mul_of_nonneg_right h60_ge1 hnn
            _ = _ := by ring
        calc (60 * ((p : ℝ) - 1)) ^ d * ((1 / (d : ℝ)) * Real.logb 2 (s : ℝ) + 1) ^ d
            = (60 * ((p : ℝ) - 1)) ^ d * (Real.logb 2 (s : ℝ) / (d : ℝ) + 1) ^ d := by
              simp only [one_div_mul_eq_div]
          _ ≤ (60 * ((p : ℝ) - 1)) ^ d *
              (Real.logb 2 (s : ℝ) / ((d + 1 : Nat) : ℝ) + 1) ^ (d + 1) := hmul_c
          _ ≤ (60 * ((p : ℝ) - 1)) * (60 * ((p : ℝ) - 1)) ^ d *
              (Real.logb 2 (s : ℝ) / ((d + 1 : Nat) : ℝ) + 1) ^ (d + 1) := h60_mul
          _ = (60 * ((p : ℝ) - 1)) * (60 * ((p : ℝ) - 1)) ^ d *
              ((1 / ((d + 1 : Nat) : ℝ)) * Real.logb 2 (s : ℝ) + 1) ^ (d + 1) := by
              simp only [one_div_mul_eq_div]
      exact mul_le_mul_of_nonneg_left hbase (by positivity)
  induction hd with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (hstep _)

private theorem thm10Bound_ge_three {p s : Nat} (d : Nat) (hp : 2 ≤ p) (hs : 1 ≤ s) :
    3 * ((p : ℝ) - 1) ≤ thm10Bound p s d := by
  have hmono := rs17_thm10_bound_mono hp hs (Nat.zero_le d)
  have h0 : thm10Bound p s 0 = 3 * ((p : ℝ) - 1) := by simp [thm10Bound]
  linarith [h0 ▸ hmono]

private theorem depth_zero_exact_probPoly {n p : Nat} [Fact p.Prime]
    (G : RS17Formula n p) (hdep : G.depth = 0) :
    ∃ P : ProbPoly (ZMod p) n 1, HasProbPolyError P G.eval 0 := by
  induction G using RS17Formula.ind with
  | hconst b =>
    exact ⟨(ProbPoly.const (ZMod p) n b).mono (by decide), ProbPoly.const_error n b le_rfl⟩
  | hvar i =>
    exact ⟨ProbPoly.var (ZMod p) i, ProbPoly.var_error i le_rfl⟩
  | hnot H ih =>
    have hH : H.depth = 0 := hdep
    obtain ⟨P, hP⟩ := ih hH
    exact ⟨P.not, P.not_error hP⟩
  | hbigAnd cs _ => simp [RS17Formula.depth] at hdep
  | hbigOr cs _ => simp [RS17Formula.depth] at hdep
  | hmodP cs _ => simp [RS17Formula.depth] at hdep

private theorem list_eval_gate_via_fin {n p : Nat} (cs : List (RS17Formula n p)) (x : Cube n) :
    (RS17Formula.bigAnd cs).eval x = andCube cs.length (fun i => cs[i.val].eval x) ∧
    (RS17Formula.bigOr cs).eval x = orCube cs.length (fun i => cs[i.val].eval x) ∧
    (RS17Formula.modP cs).eval x = modPCube p cs.length (fun i => cs[i.val].eval x) := by
  have hall : cs.all (fun g => g.eval x) = decide (∀ i : Fin cs.length, cs[i.val].eval x = true) := by
    rw [Bool.eq_iff_iff, decide_eq_true_iff]
    constructor
    · intro h i
      exact List.all_eq_true.mp h cs[i.val] (List.getElem_mem i.isLt)
    · intro h
      have : ∀ (l : List (RS17Formula n p)),
          (∀ i : Fin l.length, l[i.val].eval x = true) → l.all (fun g => g.eval x) = true := by
        intro l hl
        induction l with
        | nil => rfl
        | cons a t iht =>
          simp only [List.all_cons, Bool.and_eq_true]
          exact ⟨hl ⟨0, by simp⟩, iht (fun i => hl ⟨i.val + 1, by simp [i.isLt]⟩)⟩
      exact this cs h
  have hany : cs.any (fun g => g.eval x) = decide (∃ i : Fin cs.length, cs[i.val].eval x = true) := by
    rw [Bool.eq_iff_iff, decide_eq_true_iff]
    constructor
    · intro h
      rcases List.any_eq_true.mp h with ⟨g, hg, hgt⟩
      rcases List.mem_iff_getElem.mp hg with ⟨idx, hlt, rfl⟩
      exact ⟨⟨idx, hlt⟩, hgt⟩
    · rintro ⟨i, hi⟩
      exact List.any_eq_true.mpr ⟨cs[i.val], List.getElem_mem i.isLt, hi⟩
  have hcnt : cs.countP (fun g => g.eval x) =
      (Finset.univ.filter (fun i : Fin cs.length => cs[i.val].eval x = true)).card := by
    have hbij : (Finset.univ.filter (fun i : Fin cs.length => cs[i.val].eval x = true)).card =
        ((List.finRange cs.length).filter (fun i => cs[i.val].eval x = true)).length := by
      rw [← List.toFinset_card_of_nodup ((List.nodup_finRange cs.length).filter _),
        List.toFinset_filter]
      congr 1
      ext i
      simp
    rw [hbij]
    have hlen : ∀ (l : List (Fin cs.length)),
        (l.filter (fun i => decide (cs[i.val].eval x = true))).length =
          l.countP (fun i => cs[i.val].eval x) := by
      intro l
      simp only [Bool.decide_eq_true]
      induction l with
      | nil => rfl
      | cons a t iht =>
        simp only [List.filter_cons, List.countP_cons]
        cases cs[a.val].eval x <;> simp [iht, Nat.add_comm]
    rw [hlen]
    clear hbij hlen
    have hmap : ∀ (l : List (RS17Formula n p)),
        l.countP (fun g => g.eval x) =
          (List.finRange l.length).countP (fun i => l[i.val].eval x) := by
      intro l; induction l with
      | nil => rfl
      | cons a t iht =>
        simp only [List.countP_cons, List.length_cons, List.finRange_succ,
          Fin.val_zero, List.getElem_cons_zero]
        have hcomp : ((List.finRange t.length).map Fin.succ).countP
            (fun i : Fin (t.length + 1) => (a :: t)[i.val].eval x) =
            (List.finRange t.length).countP (fun i => t[i.val].eval x) := by
          rw [List.countP_map]; rfl
        rw [hcomp, iht]
        rfl
    exact hmap cs
  refine ⟨?_, ?_, ?_⟩
  · simpa [RS17Formula.eval, RS17Formula.evalAll_eq_all, andCube] using hall
  · simpa [RS17Formula.eval, RS17Formula.evalAny_eq_any, orCube] using hany
  · simp [RS17Formula.eval, RS17Formula.evalCount_eq_countP, modPCube, hcnt]

private theorem leafSize_sum_fin {n p : Nat} (cs : List (RS17Formula n p)) :
    (∑ i : Fin cs.length, cs[i.val].leafSize) = RS17Formula.leafSizeSum cs := by
  induction cs with
  | nil => simp [RS17Formula.leafSizeSum]
  | cons a t ih =>
    simp only [List.length_cons, Fin.sum_univ_succ, Fin.val_zero, List.getElem_cons_zero,
      Fin.val_succ, List.getElem_cons_succ, RS17Formula.leafSizeSum]
    rw [ih]

private theorem rs17_formula_gate_d0_children {n p : Nat} [Fact p.Prime]
    (cs : List (RS17Formula n p)) (hchild0 : ∀ i : Fin cs.length, cs[i.val].depth = 0) :
    ∃ Pchild : Fin cs.length → ProbPoly (ZMod p) n 1,
      ∀ i : Fin cs.length, HasProbPolyError (Pchild i) cs[i.val].eval 0 := by
  have hchildP : ∀ i : Fin cs.length,
      ∃ P : ProbPoly (ZMod p) n 1, HasProbPolyError P cs[i.val].eval 0 :=
    fun i => depth_zero_exact_probPoly cs[i.val] (hchild0 i)
  exact ⟨fun i => Classical.choose (hchildP i), fun i => Classical.choose_spec (hchildP i)⟩

private theorem rs17_formula_gate_ind_children {n p d' : Nat} [Fact p.Prime]
    (cs : List (RS17Formula n p)) (hne : cs ≠ [])
    (hIH : ∀ i : Fin cs.length,
      ∃ D_i : Nat, (D_i : ℝ) ≤ thm10Bound p cs[i.val].leafSize d' ∧
        ∃ P_i : ProbPoly (ZMod p) n D_i, HasProbPolyError P_i cs[i.val].eval ((1 : ℚ) / 8)) :
    let s := max 1 (RS17Formula.leafSizeSum cs)
    ∃ (Dsup : Nat) (P_sub : Fin cs.length → ProbPoly (ZMod p) n Dsup)
      (eps_i : Fin cs.length → ℚ),
      ((4 * (p - 1) * Dsup : Nat) : ℝ) ≤ thm10Bound p s (d' + 1) ∧
      (∑ i : Fin cs.length, eps_i i) ≤ (1 : ℚ) / 16 ∧
      ∀ i : Fin cs.length, HasProbPolyError (P_sub i) cs[i.val].eval (eps_i i) := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hne_len : 0 < cs.length := List.length_pos_of_ne_nil hne
  let D_i : Fin cs.length → Nat := fun i => Classical.choose (hIH i)
  have hD_i : ∀ i : Fin cs.length, (D_i i : ℝ) ≤ thm10Bound p cs[i.val].leafSize d' :=
    fun i => (Classical.choose_spec (hIH i)).1
  let P_i : ∀ i : Fin cs.length, ProbPoly (ZMod p) n (D_i i) :=
    fun i => Classical.choose (Classical.choose_spec (hIH i)).2
  have hP_i : ∀ i : Fin cs.length, HasProbPolyError (P_i i) cs[i.val].eval ((1 : ℚ) / 8) :=
    fun i => Classical.choose_spec (Classical.choose_spec (hIH i)).2
  let s : Nat := max 1 (RS17Formula.leafSizeSum cs)
  have hs_ge1 : 1 ≤ s := le_max_left 1 _
  have hsi_ge1 : ∀ i : Fin cs.length, 1 ≤ cs[i.val].leafSize := fun i => cs[i.val].one_le_leafSize
  have hsi_le_s : ∀ i : Fin cs.length, cs[i.val].leafSize ≤ s :=
    fun i => (leafSize_le_leafSizeSum cs cs[i.val] (List.getElem_mem i.isLt)).trans (le_max_right 1 _)
  let eps_i : Fin cs.length → ℚ := fun i => (cs[i.val].leafSize : ℚ) / (16 * (s : ℚ))
  have heps_i_pos : ∀ i : Fin cs.length, 0 < eps_i i := by
    intro i
    have h1 : (0 : ℚ) < (cs[i.val].leafSize : ℚ) := Nat.cast_pos.mpr (hsi_ge1 i)
    have h2 : (0 : ℚ) < (s : ℚ) := Nat.cast_pos.mpr hs_ge1
    dsimp [eps_i]; positivity
  have heps_i_le : ∀ i : Fin cs.length, eps_i i ≤ 1 / 2 := by
    intro i
    have h1 : (cs[i.val].leafSize : ℚ) ≤ (s : ℚ) := by exact_mod_cast hsi_le_s i
    have h2 : (0 : ℚ) < (s : ℚ) := Nat.cast_pos.mpr hs_ge1
    dsimp [eps_i]
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hamp_i : ∀ i : Fin cs.length,
      let L := Nat.clog 2 (Nat.ceil (1 / eps_i i))
      1 ≤ L ∧ (2 * (L - 1) + 1) * D_i i ≤ 3 * L * D_i i ∧
      HasProbPolyError ((P_i i).ampMaj (L - 1)) cs[i.val].eval (eps_i i) :=
    fun i => rs17_prob_poly_error_amp (P_i i) cs[i.val].eval (hP_i i)
      (heps_i_pos i) (heps_i_le i)
  let D'_i : Fin cs.length → Nat := fun i => 3 * Nat.clog 2 (Nat.ceil (1 / eps_i i)) * D_i i
  let P'_i : ∀ i : Fin cs.length, ProbPoly (ZMod p) n (D'_i i) := fun i =>
    ((P_i i).ampMaj (Nat.clog 2 (Nat.ceil (1 / eps_i i)) - 1)).mono (hamp_i i).2.1
  have hP'_i : ∀ i : Fin cs.length, HasProbPolyError (P'_i i) cs[i.val].eval (eps_i i) :=
    fun i => (hamp_i i).2.2
  have hsum_eps : (∑ i : Fin cs.length, eps_i i) ≤ 1 / 16 := by
    have hs_pos : (0 : ℚ) < (s : ℚ) := Nat.cast_pos.mpr hs_ge1
    have hsum_nat : (∑ i : Fin cs.length, cs[i.val].leafSize) ≤ s := by
      rw [leafSize_sum_fin]; exact le_max_right 1 _
    have hsum_q : (∑ i : Fin cs.length, (cs[i.val].leafSize : ℚ)) ≤ (s : ℚ) := by
      exact_mod_cast hsum_nat
    calc (∑ i : Fin cs.length, eps_i i)
        = (∑ i : Fin cs.length, (cs[i.val].leafSize : ℚ)) / (16 * (s : ℚ)) := by
          simp [eps_i, Finset.sum_div]
      _ ≤ (s : ℚ) / (16 * (s : ℚ)) := div_le_div_of_nonneg_right hsum_q (by positivity)
      _ = 1 / 16 := by field_simp [hs_pos.ne']
  have hDi'_bound : ∀ i : Fin cs.length,
      ((4 * (p - 1) * D'_i i : Nat) : ℝ) ≤ thm10Bound p s (d' + 1) := by
    intro i
    let s_i := cs[i.val].leafSize
    have hs_i_pos : (0 : ℝ) < (s_i : ℝ) := Nat.cast_pos.mpr (hsi_ge1 i)
    have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs_ge1
    have hr_ge1 : (1 : ℝ) ≤ (s : ℝ) / (s_i : ℝ) := by
      rw [one_le_div hs_i_pos]
      exact_mod_cast hsi_le_s i
    have h1eps : ((1 / eps_i i : ℚ) : ℝ) = 16 * ((s : ℝ) / (s_i : ℝ)) := by
      dsimp [eps_i, s_i]
      push_cast
      field_simp [hs_i_pos.ne', hs_pos.ne']
    have hceil_eq : Nat.ceil (1 / eps_i i) = Nat.ceil (16 * ((s : ℝ) / (s_i : ℝ))) := by
      have h_iff : ∀ k : Nat, Nat.ceil (1 / eps_i i) ≤ k ↔
          Nat.ceil (16 * ((s : ℝ) / (s_i : ℝ))) ≤ k := by
        intro k
        rw [Nat.ceil_le, Nat.ceil_le, ← h1eps]
        exact_mod_cast (Rat.cast_le (K := ℝ) (p := 1 / eps_i i) (q := (k : ℚ)))
      exact le_antisymm ((h_iff _).mpr le_rfl) ((h_iff _).mp le_rfl)
    have hclog_le : (Nat.clog 2 (Nat.ceil (1 / eps_i i)) : ℝ) ≤
        5 * (Real.logb 2 ((s : ℝ) / (s_i : ℝ)) + 1) := by
      rw [hceil_eq]
      exact rs17_clog_16_mul_le hr_ge1
    have hp1_r : ((p - 1 : Nat) : ℝ) = (p : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]; norm_num
    have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by
      have : (1 : ℝ) ≤ (p : ℝ) - 1 := by rw [← hp1_r]; exact_mod_cast (by omega : 1 ≤ p - 1)
      linarith
    have hlog_ratio_nn : 0 ≤ Real.logb 2 ((s : ℝ) / (s_i : ℝ)) :=
      Real.logb_nonneg (by norm_num) hr_ge1
    have hlog_s_nn : 0 ≤ Real.logb 2 (s : ℝ) :=
      Real.logb_nonneg (by norm_num) (by exact_mod_cast hs_ge1)
    have hlog_bd_step :
        (Real.logb 2 ((s : ℝ) / (s_i : ℝ)) + 1) *
          ((1 / (d' : ℝ)) * Real.logb 2 (s_i : ℝ) + 1) ^ d' ≤
        ((1 / ((d' + 1 : Nat) : ℝ)) * Real.logb 2 (s : ℝ) + 1) ^ (d' + 1) := by
      have ha_nn : 0 ≤ Real.logb 2 (s_i : ℝ) :=
        Real.logb_nonneg (by norm_num) (by exact_mod_cast hsi_ge1 i)
      have hlog_sum : Real.logb 2 (s_i : ℝ) + Real.logb 2 ((s : ℝ) / (s_i : ℝ)) =
          Real.logb 2 (s : ℝ) := by
        rw [← Real.logb_mul hs_i_pos.ne' (by positivity)]
        congr 1; field_simp [hs_i_pos.ne']
      rcases Nat.eq_zero_or_pos d' with rfl | hd'_pos
      · simp only [Nat.cast_zero, div_zero, zero_mul, zero_add, pow_zero, mul_one,
          Nat.cast_one, div_one, pow_one]
        have hle : Real.logb 2 ((s : ℝ) / (s_i : ℝ)) ≤ Real.logb 2 (s : ℝ) := by
          linarith [ha_nn, hlog_sum]
        linarith
      · have had := rs17_poly_ad_nonneg ha_nn hlog_ratio_nn hd'_pos
        rw [hlog_sum] at had
        simpa [one_div, mul_comm, div_eq_mul_inv] using had
    have hD_i_pos : (0 : ℝ) ≤ thm10Bound p s_i d' :=
      (Nat.cast_nonneg _).trans (hD_i i)
    have hclog_nn : 0 ≤ (Nat.clog 2 (Nat.ceil (1 / eps_i i)) : ℝ) := Nat.cast_nonneg _
    have h12_nn : 0 ≤ 12 * ((p : ℝ) - 1) * (5 * (Real.logb 2 ((s : ℝ) / (s_i : ℝ)) + 1)) := by
      positivity
    calc ((4 * (p - 1) * D'_i i : Nat) : ℝ)
        = 4 * ((p : ℝ) - 1) *
            (3 * (Nat.clog 2 (Nat.ceil (1 / eps_i i)) : ℝ) * (D_i i : ℝ)) := by
          dsimp [D'_i]; push_cast; rw [hp1_r]
      _ = 12 * ((p : ℝ) - 1) * (Nat.clog 2 (Nat.ceil (1 / eps_i i)) : ℝ) * (D_i i : ℝ) := by
          ring
      _ ≤ 12 * ((p : ℝ) - 1) * (5 * (Real.logb 2 ((s : ℝ) / (s_i : ℝ)) + 1)) *
            thm10Bound p s_i d' := by
          apply mul_le_mul
          · exact mul_le_mul_of_nonneg_left hclog_le (by positivity)
          · exact hD_i i
          · exact Nat.cast_nonneg _
          · exact h12_nn
      _ = 3 * ((p : ℝ) - 1) * (60 * ((p : ℝ) - 1)) ^ (d' + 1) *
            ((Real.logb 2 ((s : ℝ) / (s_i : ℝ)) + 1) *
              ((1 / (d' : ℝ)) * Real.logb 2 (s_i : ℝ) + 1) ^ d') := by
          unfold thm10Bound
          rw [mul_pow (60 * ((p : ℝ) - 1)), pow_succ' (60 * ((p : ℝ) - 1)) d']
          ring
      _ ≤ 3 * ((p : ℝ) - 1) * (60 * ((p : ℝ) - 1)) ^ (d' + 1) *
            ((1 / ((d' + 1 : Nat) : ℝ)) * Real.logb 2 (s : ℝ) + 1) ^ (d' + 1) := by
          exact mul_le_mul_of_nonneg_left hlog_bd_step (by positivity)
      _ = thm10Bound p s (d' + 1) := by
          unfold thm10Bound
          rw [mul_pow (60 * ((p : ℝ) - 1))]
          ring
  let Dsup := Finset.univ.sup D'_i
  have hsup_bd : ((4 * (p - 1) * Dsup : Nat) : ℝ) ≤ thm10Bound p s (d' + 1) := by
    have hnat : 4 * (p - 1) * Dsup ≤ Finset.univ.sup (fun i => 4 * (p - 1) * D'_i i) := by
      rcases Finset.exists_mem_eq_sup Finset.univ
          (Finset.univ_nonempty_iff.mpr ⟨⟨0, hne_len⟩⟩) D'_i with ⟨i₀, _, hi₀⟩
      dsimp only [Dsup]
      rw [hi₀]
      exact Finset.le_sup (f := fun i => 4 * (p - 1) * D'_i i) (Finset.mem_univ i₀)
    have hsup_r : ((Finset.univ.sup (fun i => 4 * (p - 1) * D'_i i) : Nat) : ℝ) ≤
        thm10Bound p s (d' + 1) := by
      rcases Finset.exists_mem_eq_sup Finset.univ
          (Finset.univ_nonempty_iff.mpr ⟨⟨0, hne_len⟩⟩)
          (fun i => 4 * (p - 1) * D'_i i) with ⟨i₀, _, hi₀⟩
      rw [hi₀]
      exact hDi'_bound i₀
    exact (by exact_mod_cast hnat : ((4 * (p - 1) * Dsup : Nat) : ℝ) ≤
      ((Finset.univ.sup (fun i => 4 * (p - 1) * D'_i i) : Nat) : ℝ)).trans hsup_r
  refine ⟨Dsup, fun i => (P'_i i).mono (Finset.le_sup (f := D'_i) (Finset.mem_univ i)),
    eps_i, hsup_bd, hsum_eps, hP'_i⟩

/-- Constructive **`Theorem 10`** over `ZMod p` (enforcing `[P2-RS17-FP-BASE]` leading `(p - 1)`
factor and `[RS17-E6]` explicit `depth = 2` step): every `F : RS17Formula n p` of `depth ≤ d + 1`
admits a `(1 / 8)`-error probabilistic polynomial over `ZMod p` of degree
`D ≤ 3 * (p - 1) * (60 * (p - 1) * ((1 / d) * log₂(F.leafSize) + 1)) ^ d`. -/
theorem rs17_ac0p_formula_prob_poly_exists {n p : Nat} [Fact p.Prime] (d : Nat) :
    ∀ (F : RS17Formula n p), F.depth ≤ d + 1 →
      ∃ D : Nat, (D : ℝ) ≤ thm10Bound p F.leafSize d ∧
        ∃ P : ProbPoly (ZMod p) n D, HasProbPolyError P F.eval ((1 : ℚ) / 8) := by
  induction d using Nat.strong_induction_on with
  | h d ih_d =>
    intro F
    induction F using RS17Formula.ind with
    | hconst b =>
      intro _
      have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
      refine ⟨0, ?_, ProbPoly.const (ZMod p) n b, ProbPoly.const_error n b (by norm_num)⟩
      have h3 : ((0 : Nat) : ℝ) ≤ 3 * ((p : ℝ) - 1) := by
        simp only [Nat.cast_zero]
        have : (1 : ℝ) ≤ (p : ℝ) - 1 := by
          have : ((p - 1 : Nat) : ℝ) = (p : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; norm_num
          rw [← this]; exact_mod_cast (by omega : 1 ≤ p - 1)
        linarith
      exact h3.trans (thm10Bound_ge_three d hp2 (RS17Formula.const b).one_le_leafSize)
    | hvar i =>
      intro _
      have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
      refine ⟨1, ?_, ProbPoly.var (ZMod p) i, ProbPoly.var_error i (by norm_num)⟩
      have h1 : ((1 : Nat) : ℝ) ≤ 3 * ((p : ℝ) - 1) := by
        simp only [Nat.cast_one]
        have : (1 : ℝ) ≤ (p : ℝ) - 1 := by
          have : ((p - 1 : Nat) : ℝ) = (p : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; norm_num
          rw [← this]; exact_mod_cast (by omega : 1 ≤ p - 1)
        linarith
      exact h1.trans (thm10Bound_ge_three d hp2 (RS17Formula.var i).one_le_leafSize)
    | hnot G ihG =>
      intro hdep
      have hGdep : G.depth ≤ d + 1 := hdep
      obtain ⟨D, hD_bd, P, hP⟩ := ihG hGdep
      exact ⟨D, hD_bd, P.not, P.not_error hP⟩
    | hbigAnd cs _ =>
      intro hdep
      have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
      have hp1 : ((p - 1 : Nat) : ℝ) = (p : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; norm_num
      by_cases hcs_empty : cs = []
      · subst hcs_empty
        refine ⟨0, ?_, ProbPoly.const (ZMod p) n true, ?_⟩
        · have h0 : ((0 : Nat) : ℝ) ≤ 3 * ((p : ℝ) - 1) := by
            rw [Nat.cast_zero, ← hp1]; positivity
          exact h0.trans (thm10Bound_ge_three d hp2 (RS17Formula.bigAnd []).one_le_leafSize)
        · exact ProbPoly.const_error n true (by norm_num)
      · have hne_len : 0 < cs.length := List.length_pos_of_ne_nil hcs_empty
        rcases Nat.eq_zero_or_pos d with rfl | hd_pos
        · have hchild0 : ∀ i : Fin cs.length, cs[i.val].depth = 0 := fun i => by
            have := child_depth_lt_bigAnd (List.getElem_mem i.isLt); omega
          obtain ⟨Pchild, hPchild⟩ := rs17_formula_gate_d0_children cs hchild0
          obtain ⟨_, hAnd, _⟩ := rs17_or_and_prob_poly (p := p) (m := cs.length)
            (eps := (1 : ℚ) / 8) (by norm_num) (by norm_num)
          have hceil8 : Nat.ceil ((1 : ℚ) / ((1 : ℚ) / 8)) = 8 := by norm_num
          have hclog8 : Nat.clog 2 8 = 3 := by decide
          rw [hceil8, hclog8] at hAnd
          have hbd : ((3 * (p - 1) * Finset.univ.sup (fun _ : Fin cs.length => 1) : Nat) : ℝ) ≤
              thm10Bound p (RS17Formula.bigAnd cs).leafSize 0 := by
            have hsup1 : Finset.univ.sup (fun _ : Fin cs.length => 1) = 1 :=
              le_antisymm (Finset.sup_le fun _ _ => le_rfl)
                (Finset.le_sup (f := fun _ : Fin cs.length => 1) (Finset.mem_univ ⟨0, hne_len⟩))
            rw [hsup1, mul_one]
            simp only [thm10Bound, Nat.cast_zero, div_zero, zero_mul, zero_add, pow_zero, mul_one,
              Nat.cast_mul, Nat.cast_ofNat, hp1]
            rfl
          refine ⟨3 * (p - 1) * Finset.univ.sup (fun _ : Fin cs.length => 1), hbd,
            (andProbPoly p cs.length 3).comp Pchild, ?_⟩
          have hcomp := (andProbPoly p cs.length 3).comp_error Pchild
            (andCube cs.length) (fun i => cs[i.val].eval) hAnd hPchild
          simp only [Finset.sum_const_zero, add_zero] at hcomp
          intro x
          have hev := (list_eval_gate_via_fin cs x).1
          simpa [hev] using hcomp x
        · obtain ⟨d', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hd_pos)
          have hIH : ∀ i : Fin cs.length,
              ∃ D_i : Nat, (D_i : ℝ) ≤ thm10Bound p cs[i.val].leafSize d' ∧
                ∃ P_i : ProbPoly (ZMod p) n D_i, HasProbPolyError P_i cs[i.val].eval ((1 : ℚ) / 8) :=
            fun i => ih_d d' (Nat.lt_succ_self d') cs[i.val] (by
              have := child_depth_lt_bigAnd (List.getElem_mem i.isLt); omega)
          obtain ⟨Dsup, Psub, eps_i, hsup_bd, hsum_eps, hPsub⟩ :=
            rs17_formula_gate_ind_children cs hcs_empty hIH
          obtain ⟨_, hAnd, _⟩ := rs17_or_and_prob_poly (p := p) (m := cs.length)
            (eps := (1 : ℚ) / 16) (by norm_num) (by norm_num)
          have hceil16 : Nat.ceil ((1 : ℚ) / ((1 : ℚ) / 16)) = 16 := by norm_num
          have hclog16 : Nat.clog 2 16 = 4 := by decide
          rw [hceil16, hclog16] at hAnd
          have hsup_eq : Finset.univ.sup (fun _ : Fin cs.length => Dsup) = Dsup :=
            le_antisymm (Finset.sup_le fun _ _ => le_rfl)
              (Finset.le_sup (f := fun _ : Fin cs.length => Dsup) (Finset.mem_univ ⟨0, hne_len⟩))
          refine ⟨4 * (p - 1) * Finset.univ.sup (fun _ : Fin cs.length => Dsup),
            by rw [hsup_eq]; exact hsup_bd,
            (andProbPoly p cs.length 4).comp Psub, ?_⟩
          have hcomp := ((andProbPoly p cs.length 4).comp_error Psub
            (andCube cs.length) (fun i => cs[i.val].eval) hAnd hPsub).mono_eps
            (show (1 : ℚ) / 16 + ∑ i : Fin cs.length, eps_i i ≤ 1 / 8 by linarith)
          intro x
          have hev := (list_eval_gate_via_fin cs x).1
          simpa [hev] using hcomp x
    | hbigOr cs _ =>
      intro hdep
      have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
      have hp1 : ((p - 1 : Nat) : ℝ) = (p : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; norm_num
      by_cases hcs_empty : cs = []
      · subst hcs_empty
        refine ⟨0, ?_, ProbPoly.const (ZMod p) n false, ?_⟩
        · have h0 : ((0 : Nat) : ℝ) ≤ 3 * ((p : ℝ) - 1) := by
            rw [Nat.cast_zero, ← hp1]; positivity
          exact h0.trans (thm10Bound_ge_three d hp2 (RS17Formula.bigOr []).one_le_leafSize)
        · exact ProbPoly.const_error n false (by norm_num)
      · have hne_len : 0 < cs.length := List.length_pos_of_ne_nil hcs_empty
        rcases Nat.eq_zero_or_pos d with rfl | hd_pos
        · have hchild0 : ∀ i : Fin cs.length, cs[i.val].depth = 0 := fun i => by
            have := child_depth_lt_bigOr (List.getElem_mem i.isLt); omega
          obtain ⟨Pchild, hPchild⟩ := rs17_formula_gate_d0_children cs hchild0
          obtain ⟨hOr, _, _⟩ := rs17_or_and_prob_poly (p := p) (m := cs.length)
            (eps := (1 : ℚ) / 8) (by norm_num) (by norm_num)
          have hceil8 : Nat.ceil ((1 : ℚ) / ((1 : ℚ) / 8)) = 8 := by norm_num
          have hclog8 : Nat.clog 2 8 = 3 := by decide
          rw [hceil8, hclog8] at hOr
          have hbd : ((3 * (p - 1) * Finset.univ.sup (fun _ : Fin cs.length => 1) : Nat) : ℝ) ≤
              thm10Bound p (RS17Formula.bigOr cs).leafSize 0 := by
            have hsup1 : Finset.univ.sup (fun _ : Fin cs.length => 1) = 1 :=
              le_antisymm (Finset.sup_le fun _ _ => le_rfl)
                (Finset.le_sup (f := fun _ : Fin cs.length => 1) (Finset.mem_univ ⟨0, hne_len⟩))
            rw [hsup1, mul_one]
            simp only [thm10Bound, Nat.cast_zero, div_zero, zero_mul, zero_add, pow_zero, mul_one,
              Nat.cast_mul, Nat.cast_ofNat, hp1]
            rfl
          refine ⟨3 * (p - 1) * Finset.univ.sup (fun _ : Fin cs.length => 1), hbd,
            (orProbPoly p cs.length 3).comp Pchild, ?_⟩
          have hcomp := (orProbPoly p cs.length 3).comp_error Pchild
            (orCube cs.length) (fun i => cs[i.val].eval) hOr hPchild
          simp only [Finset.sum_const_zero, add_zero] at hcomp
          intro x
          have hev := (list_eval_gate_via_fin cs x).2.1
          simpa [hev] using hcomp x
        · obtain ⟨d', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hd_pos)
          have hIH : ∀ i : Fin cs.length,
              ∃ D_i : Nat, (D_i : ℝ) ≤ thm10Bound p cs[i.val].leafSize d' ∧
                ∃ P_i : ProbPoly (ZMod p) n D_i, HasProbPolyError P_i cs[i.val].eval ((1 : ℚ) / 8) :=
            fun i => ih_d d' (Nat.lt_succ_self d') cs[i.val] (by
              have := child_depth_lt_bigOr (List.getElem_mem i.isLt); omega)
          obtain ⟨Dsup, Psub, eps_i, hsup_bd, hsum_eps, hPsub⟩ :=
            rs17_formula_gate_ind_children cs hcs_empty hIH
          obtain ⟨hOr, _, _⟩ := rs17_or_and_prob_poly (p := p) (m := cs.length)
            (eps := (1 : ℚ) / 16) (by norm_num) (by norm_num)
          have hceil16 : Nat.ceil ((1 : ℚ) / ((1 : ℚ) / 16)) = 16 := by norm_num
          have hclog16 : Nat.clog 2 16 = 4 := by decide
          rw [hceil16, hclog16] at hOr
          have hsup_eq : Finset.univ.sup (fun _ : Fin cs.length => Dsup) = Dsup :=
            le_antisymm (Finset.sup_le fun _ _ => le_rfl)
              (Finset.le_sup (f := fun _ : Fin cs.length => Dsup) (Finset.mem_univ ⟨0, hne_len⟩))
          refine ⟨4 * (p - 1) * Finset.univ.sup (fun _ : Fin cs.length => Dsup),
            by rw [hsup_eq]; exact hsup_bd,
            (orProbPoly p cs.length 4).comp Psub, ?_⟩
          have hcomp := ((orProbPoly p cs.length 4).comp_error Psub
            (orCube cs.length) (fun i => cs[i.val].eval) hOr hPsub).mono_eps
            (show (1 : ℚ) / 16 + ∑ i : Fin cs.length, eps_i i ≤ 1 / 8 by linarith)
          intro x
          have hev := (list_eval_gate_via_fin cs x).2.1
          simpa [hev] using hcomp x
    | hmodP cs _ =>
      intro hdep
      have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
      have hp1 : ((p - 1 : Nat) : ℝ) = (p : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; norm_num
      by_cases hcs_empty : cs = []
      · subst hcs_empty
        refine ⟨0, ?_, ProbPoly.const (ZMod p) n false, ?_⟩
        · have h0 : ((0 : Nat) : ℝ) ≤ 3 * ((p : ℝ) - 1) := by
            rw [Nat.cast_zero, ← hp1]; positivity
          exact h0.trans (thm10Bound_ge_three d hp2 (RS17Formula.modP []).one_le_leafSize)
        · have hfun : (RS17Formula.modP ([] : List (RS17Formula n p))).eval = fun _ => false := by
            funext x; simp [RS17Formula.eval, RS17Formula.evalCount]
          rw [hfun]
          exact ProbPoly.const_error (F := ZMod p) n false (by norm_num : (0 : ℚ) ≤ 1 / 8)
      · have hne_len : 0 < cs.length := List.length_pos_of_ne_nil hcs_empty
        rcases Nat.eq_zero_or_pos d with rfl | hd_pos
        · have hchild0 : ∀ i : Fin cs.length, cs[i.val].depth = 0 := fun i => by
            have := child_depth_lt_modP (List.getElem_mem i.isLt); omega
          obtain ⟨Pchild, hPchild⟩ := rs17_formula_gate_d0_children cs hchild0
          have hbd : (((p - 1) * Finset.univ.sup (fun _ : Fin cs.length => 1) : Nat) : ℝ) ≤
              thm10Bound p (RS17Formula.modP cs).leafSize 0 := by
            have hsup1 : Finset.univ.sup (fun _ : Fin cs.length => 1) = 1 :=
              le_antisymm (Finset.sup_le fun _ _ => le_rfl)
                (Finset.le_sup (f := fun _ : Fin cs.length => 1) (Finset.mem_univ ⟨0, hne_len⟩))
            rw [hsup1, mul_one]
            simp only [thm10Bound, Nat.cast_zero, div_zero, zero_mul, zero_add, pow_zero, mul_one,
              hp1]
            have hp_nn : (0 : ℝ) ≤ (p : ℝ) - 1 := by rw [← hp1]; positivity
            have hle : ((p : ℝ) - 1) ≤ 3 * ((p : ℝ) - 1) := by linarith
            exact hle
          refine ⟨(p - 1) * Finset.univ.sup (fun _ : Fin cs.length => 1), hbd,
            (modPExactProbPoly p cs.length).comp Pchild, ?_⟩
          have hcomp := (modPExactProbPoly p cs.length).comp_error Pchild
            (modPCube p cs.length) (fun i => cs[i.val].eval)
            (modPExactProbPoly_error (eps := (1 : ℚ) / 8) (by norm_num)) hPchild
          simp only [Finset.sum_const_zero, add_zero] at hcomp
          intro x
          have hev := (list_eval_gate_via_fin cs x).2.2
          simpa [hev] using hcomp x
        · obtain ⟨d', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hd_pos)
          have hIH : ∀ i : Fin cs.length,
              ∃ D_i : Nat, (D_i : ℝ) ≤ thm10Bound p cs[i.val].leafSize d' ∧
                ∃ P_i : ProbPoly (ZMod p) n D_i, HasProbPolyError P_i cs[i.val].eval ((1 : ℚ) / 8) :=
            fun i => ih_d d' (Nat.lt_succ_self d') cs[i.val] (by
              have := child_depth_lt_modP (List.getElem_mem i.isLt); omega)
          obtain ⟨Dsup, Psub, eps_i, hsup_bd, hsum_eps, hPsub⟩ :=
            rs17_formula_gate_ind_children cs hcs_empty hIH
          have hsup_eq : Finset.univ.sup (fun _ : Fin cs.length => Dsup) = Dsup :=
            le_antisymm (Finset.sup_le fun _ _ => le_rfl)
              (Finset.le_sup (f := fun _ : Fin cs.length => Dsup) (Finset.mem_univ ⟨0, hne_len⟩))
          have hle_deg : p - 1 ≤ 4 * (p - 1) := by omega
          refine ⟨4 * (p - 1) * Finset.univ.sup (fun _ : Fin cs.length => Dsup),
            by rw [hsup_eq]; exact hsup_bd,
            ((modPExactProbPoly p cs.length).mono hle_deg).comp Psub, ?_⟩
          have hmod : HasProbPolyError ((modPExactProbPoly p cs.length).mono hle_deg)
              (modPCube p cs.length) ((1 : ℚ) / 16) := modPExactProbPoly_error (by norm_num)
          have hcomp := (((modPExactProbPoly p cs.length).mono hle_deg).comp_error Psub
            (modPCube p cs.length) (fun i => cs[i.val].eval) hmod hPsub).mono_eps
            (show (1 : ℚ) / 16 + ∑ i : Fin cs.length, eps_i i ≤ 1 / 8 by linarith)
          intro x
          have hev := (list_eval_gate_via_fin cs x).2.2
          simpa [hev] using hcomp x

/-- **`Theorem 10` (Rossman–Srinivasan '17, Improved `AC⁰[MOD_p]` Formula Degree Bound):**
For every prime `p` (`[Fact p.Prime]`) and every `RS17Formula n p` `F` of `F.depth ≤ d + 1` and
leaf size `s = F.leafSize`, the minimum `(1 / 8)`-error probabilistic polynomial degree over
`ZMod p` satisfies:
`D_{1/8}(F.eval) ≤ 3 * (p - 1) * (60 * (p - 1) * ((1 / d) * log₂ s + 1)) ^ d`. -/
theorem rs17_ac0p_formula_prob_poly {n p : Nat} [Fact p.Prime] (d : Nat)
    (F : RS17Formula n p) (hdep : F.depth ≤ d + 1) :
    (probPolyDeg (ZMod p) F.eval ((1 : ℚ) / 8) : ℝ) ≤
      3 * ((p : ℝ) - 1) * (60 * ((p : ℝ) - 1) * ((1 / (d : ℝ)) * Real.logb 2 (F.leafSize : ℝ) + 1)) ^ d := by
  obtain ⟨D, hD_bd, P, hP⟩ := rs17_ac0p_formula_prob_poly_exists d F hdep
  have hdeg : probPolyDeg (ZMod p) F.eval ((1 : ℚ) / 8) ≤ D :=
    (probPolyDeg_le_iff (by norm_num : (0 : ℚ) ≤ 1 / 8)).mpr ⟨P, hP⟩
  exact (by exact_mod_cast hdeg : (probPolyDeg (ZMod p) F.eval ((1 : ℚ) / 8) : ℝ) ≤ D).trans hD_bd

/-- Explicit `depth = 2` (`d = 1`) specialization of `Theorem 10` (`[RS17-E6]` + `[P2-RS17-FP-BASE]`):
`D_{1/8}(F.eval) ≤ 3 * (p - 1) * (60 * (p - 1) * (log₂ s + 1))`. -/
theorem rs17_ac0p_formula_prob_poly_depth2 {n p : Nat} [Fact p.Prime]
    (F : RS17Formula n p) (hdep : F.depth ≤ 2) :
    (probPolyDeg (ZMod p) F.eval ((1 : ℚ) / 8) : ℝ) ≤
      3 * ((p : ℝ) - 1) * (60 * ((p : ℝ) - 1) * (Real.logb 2 (F.leafSize : ℝ) + 1)) := by
  have h := rs17_ac0p_formula_prob_poly 1 F hdep
  simpa using h

end PNP.RS17ProbPolyFormulaCore
