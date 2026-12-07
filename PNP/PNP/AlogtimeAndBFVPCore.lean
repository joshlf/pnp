/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.SpiraFormulaBalancing
import PNP.SecondOrderBoundedArithWitnessing
import PNP.VLAndVNLSavitchNC2

/-!
# Alternating Logarithmic Time (`ALOGTIME`), Boolean Formulas, and 1-Hole Contexts

This module establishes the foundational syntax, 1-hole context algebra, prefix-free binary codec,
and exact alternating logarithmic-time (`ALOGTIME`) machine and evaluation-tree semantics for the
Boolean Formula Value Problem (`BFVP`) and its equivalence with `NC¹`:

1. **Boolean Formulas & 1-Hole Contexts (`Section 1`):**
   - Inductive `BoolFormula` over constants `{false, true}`, input variables `var i`, and gates
     `not`, `and`, `or`, with exact AST node size `size ≥ 1`, leaf count `leafCount ≥ 1`,
     connective depth `depth`, well-formedness `WellFormed`, and evaluation `bfvpEval`.
   - Exact 2-bit unary Boolean function algebra `UnaryBoolFn` (`Bool × Bool` with `apply`,
     `comp`, `id`, `neg`, `const`, `binWith`) representing the exact truth table `(f false, f true)`
     of any 1-hole formula context.
   - Inductive 1-hole contexts `FormulaCtx` (`hole`, `not`, `andL`, `andR`, `orL`, `orR`) with
     `plug`, `comp`, `size`, `holeDepth`, `ctxEval`, and `ctxFn`, proving exact compositional
     evaluation (`bfvpEval_plug : bfvpEval ρ (ctx.plug sub) = ctxEval ρ ctx (bfvpEval ρ sub)`),
     exact additive size (`FormulaCtx.size_plug : (ctx.plug sub).size = ctx.size + sub.size`),
     and bidirectional translations with `PNP.FregeTreeAndDepth.BForm` and
     `PNP.SecondOrderBoundedArith.NC1Formula`.
   - Prefix-free linear-length binary codec for ground formulas (`encodeBoolFormula`,
     `parseBoolFormula`) satisfying `2 * F.size ≤ (encodeBoolFormula F).length ≤ 3 * F.size`.
2. **Alternating Evaluation Trees, `RATM`, & `ALOGTIME = NC¹` (`Section 2`):**
   - Inductive alternating evaluation trees `AltTree` (`accept`, `reject`, `readBit`, `ex`, `all`)
     with exact `timeDepth`, `treeSize ≤ 2 ^ (timeDepth + 1)`, De Morgan dual `dual`, and
     game-theoretic winning semantics `AlogtimeAcc` proved equivalent to `AltTree.eval`.
   - Random-Access Alternating Turing Machine model `RATM` with random-access input bit queries
     `query addr qF qT` and existential/universal branching (`branchEx`, `branchAll`), proved
     equivalent in `O(log n)` time to `AltTree` (`ratm_iff_altTree`).
   - Classes `InAlogtime` and `InUniformAlogtime` (uniformity via Cook–Nguyen's `VNC¹`), closure
     under complement and all finite Boolean combinations, exact `ALOGTIME = NC¹` and
     `U_{E*}-NC¹` equivalence (`inAlogtime_iff_inNC1`, `inUniformAlogtime_iff_inUniformNC1`), and
     bounded-fan-in `O(log n)`-depth DAG circuit equivalence (`nc1_circuit_in_alogtime`,
     `inLogDepthCircuit_iff_inAlogtime`).

## Literature Attribution & Prior Art

- Samuel R. Buss (*STOC 1987*, pp. 123–131) proved `BFVP ∈ ALOGTIME` via the 1/3–2/3 centroid
  1-hole context pebbling game.
- Walter L. Ruzzo (*JCSS* 22(3):365–383, 1981) established `ALOGTIME = U_{E*}-NC¹`.
- Philip M. Spira (1971) and Buss–Cook–Gupta–Ramachandran (*SIAM J. Comput.* 21(4):755–780, 1992)
  developed logarithmic-depth formula balancing and `NC¹`-completeness of `BFVP`.
- Related Lean 4 prior art: `cslib-community/cslib-frontier`
  (`Computability/Circuit/Boolean/Spira.lean`) formalizes Spira formula balancing; within this
  repository, this module connects directly to `PNP.SpiraFormulaBalancing`,
  `PNP.MultiplexorAndKRWToPNotInNC1`, and `PNP.CookNguyenSevenTierLatticeAtlas`.

All definitions and proofs in this module rely solely on Lean's standard axioms
(`[propext, Quot.sound, Classical.choice]`).
-/

namespace PNP.AlogtimeAndBFVP

open PNP.OracleCircuit (Word lookup)
open PNP.ConstructiveKarpLipton (wordsOfLen mem_wordsOfLen_iff)
open PNP.FregeTreeAndDepth (BForm)
open PNP.SecondOrderBoundedArith (NC1Formula InNC1 InUniformNC1 ProvablyDefinesLang)
open PNP.VLVNLSecondOrder (NC2Gate NC2Circuit nc2EvalGates nc2Depths nc2MaxDepth
  nc2GateDepth nc2GatesValid nc2EvalGates_lookup_mono nc2EvalGates_lookup_last
  nc2Depths_getD_mono nc2Depths_getD_last)

/-! ## Section 1: Boolean Formulas (`BoolFormula`), `UnaryBoolFn`, & 1-Hole Contexts (`FormulaCtx`) -/

/-- Inductive Boolean formulas over constants `{false, true}`, input variables `var idx`,
negation, conjunction, and disjunction. -/
inductive BoolFormula : Type where
  | const (b : Bool)
  | var (idx : Nat)
  | not (f : BoolFormula)
  | and (l r : BoolFormula)
  | or (l r : BoolFormula)
  deriving DecidableEq, Repr

/-- Exact AST node count of a `BoolFormula` (`≥ 1`). -/
def BoolFormula.size : BoolFormula → Nat
  | .const _ | .var _ => 1
  | .not f => f.size + 1
  | .and l r | .or l r => l.size + r.size + 1

/-- Exact leaf count (`const` / `var` occurrences) of a `BoolFormula` (`≥ 1`). -/
def BoolFormula.leafCount : BoolFormula → Nat
  | .const _ | .var _ => 1
  | .not f => f.leafCount
  | .and l r | .or l r => l.leafCount + r.leafCount

/-- Exact connective nesting depth of a `BoolFormula` (`0` on leaves). -/
def BoolFormula.depth : BoolFormula → Nat
  | .const _ | .var _ => 0
  | .not f => f.depth + 1
  | .and l r | .or l r => max l.depth r.depth + 1

/-- Checks that every `var idx` leaf in a `BoolFormula` satisfies `idx < n`. -/
def BoolFormula.valid (n : Nat) : BoolFormula → Bool
  | .const _ => true
  | .var idx => decide (idx < n)
  | .not f => f.valid n
  | .and l r | .or l r => l.valid n && r.valid n

/-- Well-formedness predicate for a `BoolFormula` over `n` input variables. -/
def BoolFormula.WellFormed (F : BoolFormula) (n : Nat) : Prop := F.valid n = true

/-- Ground-formula predicate: `F` contains no `var` leaves. -/
def BoolFormula.isGround : BoolFormula → Bool
  | .const _ => true
  | .var _ => false
  | .not f => f.isGround
  | .and l r | .or l r => l.isGround && r.isGround

/-- Exact Boolean evaluation of a `BoolFormula` under variable assignment `ρ : Nat → Bool`. -/
def bfvpEval (ρ : Nat → Bool) : BoolFormula → Bool
  | .const b => b
  | .var idx => ρ idx
  | .not f => !(bfvpEval ρ f)
  | .and l r => bfvpEval ρ l && bfvpEval ρ r
  | .or l r => bfvpEval ρ l || bfvpEval ρ r

/-- Evaluate a `BoolFormula` on a binary input word `x : Word` via `OracleCircuit.lookup x`. -/
def bfvpEvalWord (x : Word) (F : BoolFormula) : Bool :=
  bfvpEval (lookup x) F

/-- Ground evaluation of a constant Boolean formula (defaulting variables to `false`). -/
def bfvpEvalGround (F : BoolFormula) : Bool :=
  bfvpEval (fun _ => false) F

/-- Substitute a Boolean word `x` for all `var` leaves, yielding a ground `BoolFormula`. -/
def BoolFormula.substWord (x : Word) : BoolFormula → BoolFormula
  | .const b => .const b
  | .var idx => .const (lookup x idx)
  | .not f => .not (f.substWord x)
  | .and l r => .and (l.substWord x) (r.substWord x)
  | .or l r => .or (l.substWord x) (r.substWord x)

/-- Every `BoolFormula` has positive AST node size (`1 ≤ F.size`). -/
theorem BoolFormula.size_pos : ∀ F : BoolFormula, 1 ≤ F.size
  | .const _ | .var _ => Nat.le_refl 1
  | .not _ | .and _ _ | .or _ _ => by dsimp only [BoolFormula.size]; omega

/-- Every `BoolFormula` has positive leaf count (`1 ≤ F.leafCount`). -/
theorem BoolFormula.leafCount_pos : ∀ F : BoolFormula, 1 ≤ F.leafCount
  | .const _ | .var _ => Nat.le_refl 1
  | .not f => f.leafCount_pos
  | .and l r | .or l r => by
      have hl := l.leafCount_pos; have hr := r.leafCount_pos
      dsimp only [BoolFormula.leafCount]; omega

/-- Leaf count never exceeds total AST node count (`F.leafCount ≤ F.size`). -/
theorem BoolFormula.leafCount_le_size : ∀ F : BoolFormula, F.leafCount ≤ F.size
  | .const _ | .var _ => Nat.le_refl 1
  | .not f => Nat.le_trans f.leafCount_le_size (Nat.le_succ _)
  | .and l r | .or l r => by
      have hl := l.leafCount_le_size; have hr := r.leafCount_le_size
      dsimp only [BoolFormula.leafCount, BoolFormula.size]; omega

/-- Connective depth is strictly less than AST node size (`F.depth < F.size`). -/
theorem BoolFormula.depth_lt_size : ∀ F : BoolFormula, F.depth < F.size
  | .const _ | .var _ => Nat.zero_lt_one
  | .not f => by have := f.depth_lt_size; dsimp only [BoolFormula.depth, BoolFormula.size]; omega
  | .and l r | .or l r => by
      have hl := l.depth_lt_size; have hr := r.depth_lt_size
      dsimp only [BoolFormula.depth, BoolFormula.size]; omega

/-- A `BoolFormula` of depth `d` has size at most `2 ^ (d + 1) - 1`. -/
theorem BoolFormula.size_le_two_pow_depth : ∀ F : BoolFormula, F.size + 1 ≤ 2 ^ (F.depth + 1)
  | .const _ | .var _ => Nat.le_refl 2
  | .not f => by
      have hf := f.size_le_two_pow_depth
      dsimp only [BoolFormula.size, BoolFormula.depth]
      rw [Nat.pow_succ, Nat.mul_two]
      have hpos := f.size_pos
      omega
  | .and l r | .or l r => by
      have hl := l.size_le_two_pow_depth
      have hr := r.size_le_two_pow_depth
      have h1 : 2 ^ (l.depth + 1) ≤ 2 ^ (max l.depth r.depth + 1) :=
        Nat.pow_le_pow_right (by omega) (Nat.succ_le_succ (Nat.le_max_left _ _))
      have h2 : 2 ^ (r.depth + 1) ≤ 2 ^ (max l.depth r.depth + 1) :=
        Nat.pow_le_pow_right (by omega) (Nat.succ_le_succ (Nat.le_max_right _ _))
      dsimp only [BoolFormula.size, BoolFormula.depth]
      rw [Nat.pow_succ, Nat.mul_two]
      omega

/-- Ground formulas evaluate identically under every variable assignment `ρ`. -/
theorem bfvpEval_of_isGround (ρ₁ ρ₂ : Nat → Bool) :
    ∀ F : BoolFormula, F.isGround = true → bfvpEval ρ₁ F = bfvpEval ρ₂ F
  | .const _, _ => rfl
  | .var _, h => by simp [BoolFormula.isGround] at h
  | .not f, h => congrArg Bool.not (bfvpEval_of_isGround ρ₁ ρ₂ f h)
  | .and l r, h => by
      simp only [BoolFormula.isGround, Bool.and_eq_true] at h
      simp only [bfvpEval, bfvpEval_of_isGround ρ₁ ρ₂ l h.1, bfvpEval_of_isGround ρ₁ ρ₂ r h.2]
  | .or l r, h => by
      simp only [BoolFormula.isGround, Bool.and_eq_true] at h
      simp only [bfvpEval, bfvpEval_of_isGround ρ₁ ρ₂ l h.1, bfvpEval_of_isGround ρ₁ ρ₂ r h.2]

/-- `substWord x F` always produces a ground formula. -/
theorem BoolFormula.isGround_substWord (x : Word) : ∀ F : BoolFormula, (F.substWord x).isGround = true
  | .const _ | .var _ => rfl
  | .not f => f.isGround_substWord x
  | .and l r | .or l r => by
      simp only [BoolFormula.substWord, BoolFormula.isGround, l.isGround_substWord x,
        r.isGround_substWord x, Bool.and_self]

/-- `substWord x F` preserves exact AST node size. -/
theorem BoolFormula.size_substWord (x : Word) : ∀ F : BoolFormula, (F.substWord x).size = F.size
  | .const _ | .var _ => rfl
  | .not f => congrArg Nat.succ (f.size_substWord x)
  | .and l r | .or l r => by
      dsimp only [BoolFormula.substWord, BoolFormula.size]
      rw [l.size_substWord x, r.size_substWord x]

/-- Ground evaluation of `F.substWord x` agrees with `bfvpEvalWord x F`. -/
theorem bfvpEvalGround_substWord (x : Word) :
    ∀ F : BoolFormula, bfvpEvalGround (F.substWord x) = bfvpEvalWord x F
  | .const _ | .var _ => rfl
  | .not f => congrArg Bool.not (bfvpEvalGround_substWord x f)
  | .and l r => congrArg₂ Bool.and (bfvpEvalGround_substWord x l) (bfvpEvalGround_substWord x r)
  | .or l r => congrArg₂ Bool.or (bfvpEvalGround_substWord x l) (bfvpEvalGround_substWord x r)

/-- Exact 2-bit representation of a unary Boolean function `f : Bool → Bool`,
storing `(onFalse, onTrue) = (f false, f true)`. -/
structure UnaryBoolFn : Type where
  -- Output on input `false`.
  onFalse : Bool
  -- Output on input `true`.
  onTrue : Bool
  deriving DecidableEq, Repr

/-- Apply a `UnaryBoolFn` to a Boolean argument. -/
def UnaryBoolFn.apply (f : UnaryBoolFn) (b : Bool) : Bool :=
  if b then f.onTrue else f.onFalse

/-- Identity unary Boolean function `fun b => b`. -/
def UnaryBoolFn.id : UnaryBoolFn := ⟨false, true⟩

/-- Negation unary Boolean function `fun b => !b`. -/
def UnaryBoolFn.neg : UnaryBoolFn := ⟨true, false⟩

/-- Constant unary Boolean function `fun _ => c`. -/
def UnaryBoolFn.const (c : Bool) : UnaryBoolFn := ⟨c, c⟩

/-- Binary gate applied with a fixed second operand `b` (`isAnd = true` for `∧`, `false` for `∨`). -/
def UnaryBoolFn.binWith (isAnd : Bool) (b : Bool) : UnaryBoolFn :=
  if isAnd then ⟨false && b, true && b⟩ else ⟨false || b, true || b⟩

/-- Functional composition `(f.comp g).apply b = f.apply (g.apply b)`. -/
def UnaryBoolFn.comp (f g : UnaryBoolFn) : UnaryBoolFn :=
  ⟨f.apply g.onFalse, f.apply g.onTrue⟩

/-- Complete 4-element enumeration of all unary Boolean functions `Bool → Bool`. -/
def allUnaryBoolFns : List UnaryBoolFn :=
  [⟨false, false⟩, ⟨false, true⟩, ⟨true, false⟩, ⟨true, true⟩]

/-- Every `UnaryBoolFn` belongs to `allUnaryBoolFns`. -/
theorem mem_allUnaryBoolFns (f : UnaryBoolFn) : f ∈ allUnaryBoolFns := by
  rcases f with ⟨a, b⟩
  cases a <;> cases b <;> simp [allUnaryBoolFns]

/-- Extensionality for `UnaryBoolFn`: agreement on `false` and `true` implies equality. -/
theorem UnaryBoolFn.ext {f g : UnaryBoolFn} (h : ∀ b : Bool, f.apply b = g.apply b) : f = g := by
  have h0 := h false
  have h1 := h true
  rcases f with ⟨f0, f1⟩
  rcases g with ⟨g0, g1⟩
  dsimp only [UnaryBoolFn.apply] at h0 h1
  subst h0; subst h1; rfl

/-- Composition law for `UnaryBoolFn.apply`. -/
theorem UnaryBoolFn.apply_comp (f g : UnaryBoolFn) (b : Bool) :
    (f.comp g).apply b = f.apply (g.apply b) := by
  cases b <;> rfl

/-- Associativity of `UnaryBoolFn.comp`. -/
theorem UnaryBoolFn.comp_assoc (f g h : UnaryBoolFn) :
    (f.comp g).comp h = f.comp (g.comp h) :=
  UnaryBoolFn.ext fun b => by simp only [UnaryBoolFn.apply_comp]

/-- Left identity law for `UnaryBoolFn.comp`. -/
theorem UnaryBoolFn.id_comp (f : UnaryBoolFn) : UnaryBoolFn.id.comp f = f := by
  rcases f with ⟨a, b⟩
  cases a <;> cases b <;> rfl

/-- Right identity law for `UnaryBoolFn.comp`. -/
theorem UnaryBoolFn.comp_id (f : UnaryBoolFn) : f.comp UnaryBoolFn.id = f := by
  rcases f with ⟨a, b⟩
  cases a <;> cases b <;> rfl

/-- Evaluation of `UnaryBoolFn.neg`. -/
theorem UnaryBoolFn.apply_neg (b : Bool) : UnaryBoolFn.neg.apply b = !b := by
  cases b <;> rfl

/-- Evaluation of `UnaryBoolFn.id`. -/
theorem UnaryBoolFn.apply_id (b : Bool) : UnaryBoolFn.id.apply b = b := by
  cases b <;> rfl

/-- Evaluation of `UnaryBoolFn.binWith`. -/
theorem UnaryBoolFn.apply_binWith (isAnd a b : Bool) :
    (UnaryBoolFn.binWith isAnd b).apply a = (if isAnd then a && b else a || b) := by
  cases isAnd <;> cases a <;> cases b <;> rfl

/-- Inductive 1-hole formula contexts over `BoolFormula`. -/
inductive FormulaCtx : Type where
  | hole
  | not (c : FormulaCtx)
  | andL (c : FormulaCtx) (r : BoolFormula)
  | andR (l : BoolFormula) (c : FormulaCtx)
  | orL (c : FormulaCtx) (r : BoolFormula)
  | orR (l : BoolFormula) (c : FormulaCtx)
  deriving DecidableEq, Repr

/-- Plug a subformula `sub` into the single hole of context `ctx`. -/
def FormulaCtx.plug : FormulaCtx → BoolFormula → BoolFormula
  | .hole, sub => sub
  | .not c, sub => .not (c.plug sub)
  | .andL c r, sub => .and (c.plug sub) r
  | .andR l c, sub => .and l (c.plug sub)
  | .orL c r, sub => .or (c.plug sub) r
  | .orR l c, sub => .or l (c.plug sub)

/-- Compose two 1-hole contexts so `(c₁.comp c₂).plug sub = c₁.plug (c₂.plug sub)`. -/
def FormulaCtx.comp : FormulaCtx → FormulaCtx → FormulaCtx
  | .hole, d => d
  | .not c, d => .not (c.comp d)
  | .andL c r, d => .andL (c.comp d) r
  | .andR l c, d => .andR l (c.comp d)
  | .orL c r, d => .orL (c.comp d) r
  | .orR l c, d => .orR l (c.comp d)

/-- Exact AST node weight of a 1-hole context outside its hole (`0` on `.hole`). -/
def FormulaCtx.size : FormulaCtx → Nat
  | .hole => 0
  | .not c => c.size + 1
  | .andL c r | .orL c r => c.size + r.size + 1
  | .andR l c | .orR l c => l.size + c.size + 1

/-- Spine depth (number of enclosing connectives around `.hole`) of a 1-hole context. -/
def FormulaCtx.holeDepth : FormulaCtx → Nat
  | .hole => 0
  | .not c | .andL c _ | .andR _ c | .orL c _ | .orR _ c => c.holeDepth + 1

/-- Checks that every `var idx` leaf in side subformulas of `ctx` satisfies `idx < n`. -/
def FormulaCtx.valid (n : Nat) : FormulaCtx → Bool
  | .hole => true
  | .not c => c.valid n
  | .andL c r | .orL c r => c.valid n && r.valid n
  | .andR l c | .orR l c => l.valid n && c.valid n

/-- Exact Boolean evaluation of a 1-hole context `ctx` as a function `Bool → Bool` under `ρ`. -/
def ctxEval (ρ : Nat → Bool) : FormulaCtx → Bool → Bool
  | .hole, b => b
  | .not c, b => !(ctxEval ρ c b)
  | .andL c r, b => ctxEval ρ c b && bfvpEval ρ r
  | .andR l c, b => bfvpEval ρ l && ctxEval ρ c b
  | .orL c r, b => ctxEval ρ c b || bfvpEval ρ r
  | .orR l c, b => bfvpEval ρ l || ctxEval ρ c b

/-- Exact 2-bit truth-table function `UnaryBoolFn` denoted by a 1-hole context `ctx` under `ρ`. -/
def ctxFn (ρ : Nat → Bool) (ctx : FormulaCtx) : UnaryBoolFn :=
  ⟨ctxEval ρ ctx false, ctxEval ρ ctx true⟩

/-- Composition law for `FormulaCtx.plug`. -/
theorem FormulaCtx.plug_comp :
    ∀ (c₁ c₂ : FormulaCtx) (sub : BoolFormula), (c₁.comp c₂).plug sub = c₁.plug (c₂.plug sub)
  | .hole, _, _ => rfl
  | .not c, d, sub => congrArg BoolFormula.not (c.plug_comp d sub)
  | .andL c r, d, sub => congrArg (fun x => BoolFormula.and x r) (c.plug_comp d sub)
  | .andR l c, d, sub => congrArg (BoolFormula.and l) (c.plug_comp d sub)
  | .orL c r, d, sub => congrArg (fun x => BoolFormula.or x r) (c.plug_comp d sub)
  | .orR l c, d, sub => congrArg (BoolFormula.or l) (c.plug_comp d sub)

/-- Right identity law for `FormulaCtx.comp`. -/
theorem FormulaCtx.comp_hole : ∀ c : FormulaCtx, c.comp .hole = c
  | .hole => rfl
  | .not c => congrArg FormulaCtx.not c.comp_hole
  | .andL c r => congrArg (fun x => FormulaCtx.andL x r) c.comp_hole
  | .andR l c => congrArg (FormulaCtx.andR l) c.comp_hole
  | .orL c r => congrArg (fun x => FormulaCtx.orL x r) c.comp_hole
  | .orR l c => congrArg (FormulaCtx.orR l) c.comp_hole

/-- Associativity of `FormulaCtx.comp`. -/
theorem FormulaCtx.comp_assoc :
    ∀ (c₁ c₂ c₃ : FormulaCtx), (c₁.comp c₂).comp c₃ = c₁.comp (c₂.comp c₃)
  | .hole, _, _ => rfl
  | .not c, d, e => congrArg FormulaCtx.not (c.comp_assoc d e)
  | .andL c r, d, e => congrArg (fun x => FormulaCtx.andL x r) (c.comp_assoc d e)
  | .andR l c, d, e => congrArg (FormulaCtx.andR l) (c.comp_assoc d e)
  | .orL c r, d, e => congrArg (fun x => FormulaCtx.orL x r) (c.comp_assoc d e)
  | .orR l c, d, e => congrArg (FormulaCtx.orR l) (c.comp_assoc d e)

/-- Exact additive size identity: `(ctx.plug sub).size = ctx.size + sub.size`. -/
theorem FormulaCtx.size_plug :
    ∀ (ctx : FormulaCtx) (sub : BoolFormula), (ctx.plug sub).size = ctx.size + sub.size
  | .hole, sub => (Nat.zero_add sub.size).symm
  | .not c, sub => by dsimp only [FormulaCtx.plug, FormulaCtx.size, BoolFormula.size]; rw [c.size_plug sub]; omega
  | .andL c r, sub | .orL c r, sub => by
      dsimp only [FormulaCtx.plug, FormulaCtx.size, BoolFormula.size]; rw [c.size_plug sub]; omega
  | .andR l c, sub | .orR l c, sub => by
      dsimp only [FormulaCtx.plug, FormulaCtx.size, BoolFormula.size]; rw [c.size_plug sub]; omega

/-- Exact additive size identity for context composition: `(c₁.comp c₂).size = c₁.size + c₂.size`. -/
theorem FormulaCtx.size_comp :
    ∀ (c₁ c₂ : FormulaCtx), (c₁.comp c₂).size = c₁.size + c₂.size
  | .hole, c₂ => (Nat.zero_add c₂.size).symm
  | .not c, c₂ => by dsimp only [FormulaCtx.comp, FormulaCtx.size]; rw [c.size_comp c₂]; omega
  | .andL c r, c₂ | .orL c r, c₂ => by
      dsimp only [FormulaCtx.comp, FormulaCtx.size]; rw [c.size_comp c₂]; omega
  | .andR l c, c₂ | .orR l c, c₂ => by
      dsimp only [FormulaCtx.comp, FormulaCtx.size]; rw [c.size_comp c₂]; omega

/-- Spine depth never exceeds context AST weight (`ctx.holeDepth ≤ ctx.size`). -/
theorem FormulaCtx.holeDepth_le_size : ∀ ctx : FormulaCtx, ctx.holeDepth ≤ ctx.size
  | .hole => Nat.le_refl 0
  | .not c => by have := c.holeDepth_le_size; dsimp only [FormulaCtx.holeDepth, FormulaCtx.size]; omega
  | .andL c _ | .orL c _ | .andR _ c | .orR _ c => by
      have := c.holeDepth_le_size; dsimp only [FormulaCtx.holeDepth, FormulaCtx.size]; omega

/-- Validity of `ctx.plug sub` is the conjunction of validity of `ctx` and `sub`. -/
theorem FormulaCtx.valid_plug (n : Nat) :
    ∀ (ctx : FormulaCtx) (sub : BoolFormula),
      (ctx.plug sub).valid n = (ctx.valid n && sub.valid n)
  | .hole, sub => by simp [FormulaCtx.plug, FormulaCtx.valid]
  | .not c, sub => by simpa [FormulaCtx.plug, FormulaCtx.valid, BoolFormula.valid] using c.valid_plug n sub
  | .andL c r, sub | .orL c r, sub => by
      simp only [FormulaCtx.plug, FormulaCtx.valid, BoolFormula.valid, c.valid_plug n sub]
      cases c.valid n <;> cases r.valid n <;> cases sub.valid n <;> rfl
  | .andR l c, sub | .orR l c, sub => by
      simp only [FormulaCtx.plug, FormulaCtx.valid, BoolFormula.valid, c.valid_plug n sub]
      cases l.valid n <;> cases c.valid n <;> cases sub.valid n <;> rfl

/-- Validity of `c₁.comp c₂` is the conjunction of validity of `c₁` and `c₂`. -/
theorem FormulaCtx.valid_comp (n : Nat) :
    ∀ (c₁ c₂ : FormulaCtx), (c₁.comp c₂).valid n = (c₁.valid n && c₂.valid n)
  | .hole, c₂ => by simp [FormulaCtx.comp, FormulaCtx.valid]
  | .not c, c₂ => by simpa [FormulaCtx.comp, FormulaCtx.valid] using c.valid_comp n c₂
  | .andL c r, c₂ | .orL c r, c₂ => by
      simp only [FormulaCtx.comp, FormulaCtx.valid, c.valid_comp n c₂]
      cases c.valid n <;> cases r.valid n <;> cases c₂.valid n <;> rfl
  | .andR l c, c₂ | .orR l c, c₂ => by
      simp only [FormulaCtx.comp, FormulaCtx.valid, c.valid_comp n c₂]
      cases l.valid n <;> cases c.valid n <;> cases c₂.valid n <;> rfl

/-- Exact compositional evaluation law: `bfvpEval ρ (ctx.plug sub) = ctxEval ρ ctx (bfvpEval ρ sub)`. -/
theorem bfvpEval_plug (ρ : Nat → Bool) :
    ∀ (ctx : FormulaCtx) (sub : BoolFormula),
      bfvpEval ρ (ctx.plug sub) = ctxEval ρ ctx (bfvpEval ρ sub)
  | .hole, _ => rfl
  | .not c, sub => congrArg Bool.not (bfvpEval_plug ρ c sub)
  | .andL c r, sub => by dsimp only [FormulaCtx.plug, bfvpEval, ctxEval]; rw [bfvpEval_plug ρ c sub]
  | .andR l c, sub => by dsimp only [FormulaCtx.plug, bfvpEval, ctxEval]; rw [bfvpEval_plug ρ c sub]
  | .orL c r, sub => by dsimp only [FormulaCtx.plug, bfvpEval, ctxEval]; rw [bfvpEval_plug ρ c sub]
  | .orR l c, sub => by dsimp only [FormulaCtx.plug, bfvpEval, ctxEval]; rw [bfvpEval_plug ρ c sub]

/-- Exact composition law for `ctxEval`. -/
theorem ctxEval_comp (ρ : Nat → Bool) :
    ∀ (c₁ c₂ : FormulaCtx) (b : Bool),
      ctxEval ρ (c₁.comp c₂) b = ctxEval ρ c₁ (ctxEval ρ c₂ b)
  | .hole, _, _ => rfl
  | .not c, c₂, b => congrArg Bool.not (ctxEval_comp ρ c c₂ b)
  | .andL c r, c₂, b => by dsimp only [FormulaCtx.comp, ctxEval]; rw [ctxEval_comp ρ c c₂ b]
  | .andR l c, c₂, b => by dsimp only [FormulaCtx.comp, ctxEval]; rw [ctxEval_comp ρ c c₂ b]
  | .orL c r, c₂, b => by dsimp only [FormulaCtx.comp, ctxEval]; rw [ctxEval_comp ρ c c₂ b]
  | .orR l c, c₂, b => by dsimp only [FormulaCtx.comp, ctxEval]; rw [ctxEval_comp ρ c c₂ b]

/-- Applying `ctxFn ρ ctx` agrees with `ctxEval ρ ctx` on every Boolean input. -/
theorem ctxFn_apply (ρ : Nat → Bool) (ctx : FormulaCtx) (b : Bool) :
    (ctxFn ρ ctx).apply b = ctxEval ρ ctx b := by
  cases b <;> rfl

/-- `ctxFn` is a homomorphism from `FormulaCtx.comp` to `UnaryBoolFn.comp`. -/
theorem ctxFn_comp (ρ : Nat → Bool) (c₁ c₂ : FormulaCtx) :
    ctxFn ρ (c₁.comp c₂) = (ctxFn ρ c₁).comp (ctxFn ρ c₂) :=
  UnaryBoolFn.ext fun b => by
    rw [ctxFn_apply, UnaryBoolFn.apply_comp, ctxFn_apply, ctxFn_apply, ctxEval_comp]

/-- Every context of size `0` is `.hole`. -/
theorem FormulaCtx.eq_hole_of_size_zero : ∀ {ctx : FormulaCtx}, ctx.size = 0 → ctx = .hole
  | .hole, _ => rfl
  | .not _, h | .andL _ _, h | .andR _ _, h | .orL _ _, h | .orR _ _, h => by
      dsimp only [FormulaCtx.size] at h; omega

/-- Every context of size `1` is `.not .hole`. -/
theorem FormulaCtx.eq_not_hole_of_size_one : ∀ {ctx : FormulaCtx}, ctx.size = 1 → ctx = .not .hole
  | .hole, h => by simp [FormulaCtx.size] at h
  | .not c, h => by
      dsimp only [FormulaCtx.size] at h
      have hc : c.size = 0 := by omega
      rw [FormulaCtx.eq_hole_of_size_zero hc]
  | .andL _ r, h | .orL _ r, h => by
      have hr := r.size_pos; dsimp only [FormulaCtx.size] at h; omega
  | .andR l _, h | .orR l _, h => by
      have hl := l.size_pos; dsimp only [FormulaCtx.size] at h; omega

/-! ### 1.1: Bidirectional Bridges with `NC1Formula` and `BForm` -/

/-- Translate a `BoolFormula` directly into `PNP.SecondOrderBoundedArith.NC1Formula`. -/
def BoolFormula.toNC1Formula : BoolFormula → NC1Formula
  | .const b => .const b
  | .var idx => .input idx
  | .not f => .neg f.toNC1Formula
  | .and l r => .and l.toNC1Formula r.toNC1Formula
  | .or l r => .or l.toNC1Formula r.toNC1Formula

/-- Translate an `NC1Formula` directly into `BoolFormula`. -/
def BoolFormula.ofNC1Formula : NC1Formula → BoolFormula
  | .const b => .const b
  | .input idx => .var idx
  | .neg f => .not (BoolFormula.ofNC1Formula f)
  | .and l r => .and (BoolFormula.ofNC1Formula l) (BoolFormula.ofNC1Formula r)
  | .or l r => .or (BoolFormula.ofNC1Formula l) (BoolFormula.ofNC1Formula r)

/-- Exact semantic agreement for `BoolFormula.toNC1Formula`. -/
theorem BoolFormula.eval_toNC1Formula (x : Word) :
    ∀ F : BoolFormula, F.toNC1Formula.eval x = bfvpEvalWord x F
  | .const _ | .var _ => rfl
  | .not f => congrArg Bool.not (f.eval_toNC1Formula x)
  | .and l r => congrArg₂ Bool.and (l.eval_toNC1Formula x) (r.eval_toNC1Formula x)
  | .or l r => congrArg₂ Bool.or (l.eval_toNC1Formula x) (r.eval_toNC1Formula x)

/-- Exact semantic agreement for `BoolFormula.ofNC1Formula`. -/
theorem BoolFormula.eval_ofNC1Formula (x : Word) :
    ∀ F : NC1Formula, bfvpEvalWord x (BoolFormula.ofNC1Formula F) = F.eval x
  | .const _ | .input _ => rfl
  | .neg f => congrArg Bool.not (BoolFormula.eval_ofNC1Formula x f)
  | .and l r => congrArg₂ Bool.and (BoolFormula.eval_ofNC1Formula x l) (BoolFormula.eval_ofNC1Formula x r)
  | .or l r => congrArg₂ Bool.or (BoolFormula.eval_ofNC1Formula x l) (BoolFormula.eval_ofNC1Formula x r)

/-- `BoolFormula.toNC1Formula` preserves validity (`valid`). -/
theorem BoolFormula.valid_toNC1Formula (n : Nat) :
    ∀ F : BoolFormula, F.toNC1Formula.valid n = F.valid n
  | .const _ | .var _ => rfl
  | .not f => f.valid_toNC1Formula n
  | .and l r | .or l r => by
      dsimp only [BoolFormula.toNC1Formula, NC1Formula.valid, BoolFormula.valid]
      rw [l.valid_toNC1Formula n, r.valid_toNC1Formula n]

/-- `BoolFormula.toNC1Formula` preserves exact AST size (`size`). -/
theorem BoolFormula.size_toNC1Formula : ∀ F : BoolFormula, F.toNC1Formula.size = F.size
  | .const _ | .var _ => rfl
  | .not f => by
      dsimp only [BoolFormula.toNC1Formula, NC1Formula.size, BoolFormula.size]
      rw [f.size_toNC1Formula]; omega
  | .and l r | .or l r => by
      dsimp only [BoolFormula.toNC1Formula, NC1Formula.size, BoolFormula.size]
      rw [l.size_toNC1Formula, r.size_toNC1Formula]; omega

/-- `BoolFormula.toNC1Formula` has depth at most `F.depth`. -/
theorem BoolFormula.depth_toNC1Formula_le : ∀ F : BoolFormula, F.toNC1Formula.depth ≤ F.depth
  | .const _ | .var _ => Nat.le_refl 0
  | .not f => Nat.le_trans f.depth_toNC1Formula_le (Nat.le_succ _)
  | .and l r | .or l r => by
      have hl := l.depth_toNC1Formula_le; have hr := r.depth_toNC1Formula_le
      dsimp only [BoolFormula.toNC1Formula, NC1Formula.depth, BoolFormula.depth]; omega

/-- `BoolFormula.ofNC1Formula` preserves validity (`valid`). -/
theorem BoolFormula.valid_ofNC1Formula (n : Nat) :
    ∀ F : NC1Formula, (BoolFormula.ofNC1Formula F).valid n = F.valid n
  | .const _ | .input _ => rfl
  | .neg f => BoolFormula.valid_ofNC1Formula n f
  | .and l r | .or l r => by
      dsimp only [BoolFormula.ofNC1Formula, BoolFormula.valid, NC1Formula.valid]
      rw [BoolFormula.valid_ofNC1Formula n l, BoolFormula.valid_ofNC1Formula n r]

/-- `BoolFormula.ofNC1Formula` preserves exact AST size (`size`). -/
theorem BoolFormula.size_ofNC1Formula : ∀ F : NC1Formula, (BoolFormula.ofNC1Formula F).size = F.size
  | .const _ | .input _ => rfl
  | .neg f => by
      dsimp only [BoolFormula.ofNC1Formula, BoolFormula.size, NC1Formula.size]
      rw [BoolFormula.size_ofNC1Formula f]; omega
  | .and l r | .or l r => by
      dsimp only [BoolFormula.ofNC1Formula, BoolFormula.size, NC1Formula.size]
      rw [BoolFormula.size_ofNC1Formula l, BoolFormula.size_ofNC1Formula r]; omega

/-- Translate a `BoolFormula` directly into `PNP.FregeTreeAndDepth.BForm`. -/
def BoolFormula.toBForm : BoolFormula → BForm
  | .const false => .bot
  | .const true => .top
  | .var idx => .var idx
  | .not f => .neg f.toBForm
  | .and l r => .and l.toBForm r.toBForm
  | .or l r => .or l.toBForm r.toBForm

/-- Translate a `PNP.FregeTreeAndDepth.BForm` into `BoolFormula` (expanding `imp a b` to `or (not a) b`). -/
def BoolFormula.ofBForm : BForm → BoolFormula
  | .var idx => .var idx
  | .bot => .const false
  | .top => .const true
  | .neg f => .not (BoolFormula.ofBForm f)
  | .and l r => .and (BoolFormula.ofBForm l) (BoolFormula.ofBForm r)
  | .or l r => .or (BoolFormula.ofBForm l) (BoolFormula.ofBForm r)
  | .imp l r => .or (.not (BoolFormula.ofBForm l)) (BoolFormula.ofBForm r)

/-- Exact semantic agreement for `BoolFormula.toBForm`. -/
theorem BoolFormula.bEval_toBForm (ρ : Nat → Bool) :
    ∀ F : BoolFormula, F.toBForm.bEval ρ = bfvpEval ρ F
  | .const false | .const true | .var _ => rfl
  | .not f => congrArg Bool.not (f.bEval_toBForm ρ)
  | .and l r => by dsimp only [BoolFormula.toBForm, BForm.bEval, bfvpEval]; rw [l.bEval_toBForm ρ, r.bEval_toBForm ρ]
  | .or l r => by dsimp only [BoolFormula.toBForm, BForm.bEval, bfvpEval]; rw [l.bEval_toBForm ρ, r.bEval_toBForm ρ]

/-- Exact size preservation for `BoolFormula.toBForm`. -/
theorem BoolFormula.bSize_toBForm : ∀ F : BoolFormula, F.toBForm.bSize = F.size
  | .const false | .const true | .var _ => rfl
  | .not f => congrArg Nat.succ f.bSize_toBForm
  | .and l r | .or l r => by
      dsimp only [BoolFormula.toBForm, BForm.bSize, BoolFormula.size]
      rw [l.bSize_toBForm, r.bSize_toBForm]

/-- Exact depth preservation for `BoolFormula.toBForm`. -/
theorem BoolFormula.bDepth_toBForm : ∀ F : BoolFormula, F.toBForm.bDepth = F.depth
  | .const false | .const true | .var _ => rfl
  | .not f => congrArg Nat.succ f.bDepth_toBForm
  | .and l r | .or l r => by
      dsimp only [BoolFormula.toBForm, BForm.bDepth, BoolFormula.depth]
      rw [l.bDepth_toBForm, r.bDepth_toBForm]

/-- Exact semantic agreement for `BoolFormula.ofBForm`. -/
theorem BoolFormula.bfvpEval_ofBForm (ρ : Nat → Bool) :
    ∀ φ : BForm, bfvpEval ρ (BoolFormula.ofBForm φ) = φ.bEval ρ
  | .var _ | .bot | .top => rfl
  | .neg f => congrArg Bool.not (BoolFormula.bfvpEval_ofBForm ρ f)
  | .and l r => by
      dsimp only [BoolFormula.ofBForm, bfvpEval, BForm.bEval]
      rw [BoolFormula.bfvpEval_ofBForm ρ l, BoolFormula.bfvpEval_ofBForm ρ r]
  | .or l r => by
      dsimp only [BoolFormula.ofBForm, bfvpEval, BForm.bEval]
      rw [BoolFormula.bfvpEval_ofBForm ρ l, BoolFormula.bfvpEval_ofBForm ρ r]
  | .imp l r => by
      dsimp only [BoolFormula.ofBForm, bfvpEval, BForm.bEval]
      rw [BoolFormula.bfvpEval_ofBForm ρ l, BoolFormula.bfvpEval_ofBForm ρ r]

/-! ### 1.2: Prefix-Free Linear-Length Binary Codec for Ground `BoolFormula` -/

/-- Prefix-free Polish binary encoding of a ground `BoolFormula`:
`00` = `const false`, `01` = `const true`, `10` = `not`, `110` = `and`, `111` = `or`. -/
def encodeBoolFormula : BoolFormula → Word
  | .const false => [false, false]
  | .const true => [false, true]
  | .var _ => [false, false]
  | .not f => [true, false] ++ encodeBoolFormula f
  | .and l r => [true, true, false] ++ encodeBoolFormula l ++ encodeBoolFormula r
  | .or l r => [true, true, true] ++ encodeBoolFormula l ++ encodeBoolFormula r

/-- Fuel-bounded prefix parser for `encodeBoolFormula`, returning the decoded ground formula
and remaining unconsumed suffix. -/
def parseBoolFormulaAux : Nat → Word → Option (BoolFormula × Word)
  | 0, _ => none
  | _ + 1, false :: false :: rest => some (.const false, rest)
  | _ + 1, false :: true :: rest => some (.const true, rest)
  | fuel + 1, true :: false :: rest =>
      (parseBoolFormulaAux fuel rest).map fun p => (.not p.1, p.2)
  | fuel + 1, true :: true :: false :: rest => do
      let (l, mid) ← parseBoolFormulaAux fuel rest
      let (r, tail) ← parseBoolFormulaAux fuel mid
      pure (.and l r, tail)
  | fuel + 1, true :: true :: true :: rest => do
      let (l, mid) ← parseBoolFormulaAux fuel rest
      let (r, tail) ← parseBoolFormulaAux fuel mid
      pure (.or l r, tail)
  | _ + 1, _ => none

/-- Total prefix parser for ground `BoolFormula` encodings using `w.length` fuel. -/
def parseBoolFormula (w : Word) : Option (BoolFormula × Word) :=
  parseBoolFormulaAux w.length w

/-- Exact linear bit-length bounds: `2 * F.size ≤ (encodeBoolFormula F).length ≤ 3 * F.size`. -/
theorem encodeBoolFormula_length_bounds :
    ∀ F : BoolFormula, 2 * F.size ≤ (encodeBoolFormula F).length ∧ (encodeBoolFormula F).length ≤ 3 * F.size
  | .const false | .const true | .var _ => by
      simp [encodeBoolFormula, BoolFormula.size]
  | .not f => by
      have hf := encodeBoolFormula_length_bounds f
      simp only [encodeBoolFormula, List.length_append, List.length_cons, List.length_nil, BoolFormula.size]
      omega
  | .and l r | .or l r => by
      have hl := encodeBoolFormula_length_bounds l
      have hr := encodeBoolFormula_length_bounds r
      simp only [encodeBoolFormula, List.length_append, List.length_cons, List.length_nil, BoolFormula.size]
      omega

/-- Prefix-free round-trip law for `parseBoolFormulaAux` on ground formulas. -/
theorem parseBoolFormulaAux_encode (F : BoolFormula) (hg : F.isGround = true) :
    ∀ (fuel : Nat) (rest : Word), F.size ≤ fuel →
      parseBoolFormulaAux fuel (encodeBoolFormula F ++ rest) = some (F, rest) := by
  induction F with
  | const b =>
      intro fuel rest hf
      cases fuel with
      | zero => simp [BoolFormula.size] at hf
      | succ k => cases b <;> rfl
  | var _ => simp [BoolFormula.isGround] at hg
  | not f ih =>
      intro fuel rest hf
      cases fuel with
      | zero => simp [BoolFormula.size] at hf
      | succ k =>
          dsimp only [encodeBoolFormula, List.cons_append, List.nil_append, parseBoolFormulaAux]
          rw [ih hg k rest (by dsimp only [BoolFormula.size] at hf; omega)]
          rfl
  | and l r ihl ihr =>
      intro fuel rest hf
      simp only [BoolFormula.isGround, Bool.and_eq_true] at hg
      cases fuel with
      | zero => simp [BoolFormula.size] at hf
      | succ k =>
          dsimp only [encodeBoolFormula]
          simp only [List.append_assoc, List.cons_append, List.nil_append, parseBoolFormulaAux]
          have hl := ihl hg.1 k (encodeBoolFormula r ++ rest) (by dsimp only [BoolFormula.size] at hf; omega)
          have hr := ihr hg.2 k rest (by dsimp only [BoolFormula.size] at hf; omega)
          rw [hl]; simp [hr]
  | or l r ihl ihr =>
      intro fuel rest hf
      simp only [BoolFormula.isGround, Bool.and_eq_true] at hg
      cases fuel with
      | zero => simp [BoolFormula.size] at hf
      | succ k =>
          dsimp only [encodeBoolFormula]
          simp only [List.append_assoc, List.cons_append, List.nil_append, parseBoolFormulaAux]
          have hl := ihl hg.1 k (encodeBoolFormula r ++ rest) (by dsimp only [BoolFormula.size] at hf; omega)
          have hr := ihr hg.2 k rest (by dsimp only [BoolFormula.size] at hf; omega)
          rw [hl]; simp [hr]

/-- Total prefix-free round-trip law for `parseBoolFormula` on ground formulas. -/
theorem parseBoolFormula_encode (F : BoolFormula) (hg : F.isGround = true) (rest : Word) :
    parseBoolFormula (encodeBoolFormula F ++ rest) = some (F, rest) := by
  dsimp only [parseBoolFormula]
  have hlen := (encodeBoolFormula_length_bounds F).1
  exact parseBoolFormulaAux_encode F hg (encodeBoolFormula F ++ rest).length rest (by
    rw [List.length_append]; omega)

/-! ## Section 2: Alternating Evaluation Trees (`AltTree`), `RATM`, & `ALOGTIME = NC¹` -/

/-- Binary alternating evaluation tree representing a random-access alternating computation:
internal nodes are binary existential (`ex`) or universal (`all`) choices, and leaves either
`accept`, `reject`, or query an input bit `x[idx] == expected` (`readBit`). -/
inductive AltTree : Type where
  | accept
  | reject
  | readBit (idx : Nat) (expected : Bool)
  | ex (left right : AltTree)
  | all (left right : AltTree)
  deriving DecidableEq, Repr

/-- Exact alternating time depth (maximum number of binary alternation steps along any path). -/
def AltTree.timeDepth : AltTree → Nat
  | .accept | .reject | .readBit _ _ => 0
  | .ex l r | .all l r => 1 + max l.timeDepth r.timeDepth

/-- Total node count of an `AltTree`. -/
def AltTree.treeSize : AltTree → Nat
  | .accept | .reject | .readBit _ _ => 1
  | .ex l r | .all l r => 1 + l.treeSize + r.treeSize

/-- Checks that every random-access input bit query `readBit idx _` satisfies `idx < n`. -/
def AltTree.valid (n : Nat) : AltTree → Bool
  | .accept | .reject => true
  | .readBit idx _ => decide (idx < n)
  | .ex l r | .all l r => l.valid n && r.valid n

/-- Well-formedness of an `AltTree` over `n`-bit inputs. -/
def AltTree.WellFormed (T : AltTree) (n : Nat) : Prop := T.valid n = true

/-- Computable Boolean evaluation of an `AltTree` on input word `x`. -/
def AltTree.eval (x : Word) : AltTree → Bool
  | .accept => true
  | .reject => false
  | .readBit idx expected => lookup x idx == expected
  | .ex l r => l.eval x || r.eval x
  | .all l r => l.eval x && r.eval x

/-- De Morgan dual of an `AltTree` (swaps `accept`/`reject`, `ex`/`all`, and flips `expected`). -/
def AltTree.dual : AltTree → AltTree
  | .accept => .reject
  | .reject => .accept
  | .readBit idx expected => .readBit idx (!expected)
  | .ex l r => .all l.dual r.dual
  | .all l r => .ex l.dual r.dual

/-- Inductive game-theoretic acceptance semantics `AlogtimeAcc T x` (Existential wins `T` on `x`). -/
inductive AlogtimeAcc : AltTree → Word → Prop where
  | accept (x : Word) : AlogtimeAcc .accept x
  | readBit {x : Word} {idx : Nat} {expected : Bool}
      (h : lookup x idx = expected) : AlogtimeAcc (.readBit idx expected) x
  | exLeft {l r : AltTree} {x : Word} (hl : AlogtimeAcc l x) : AlogtimeAcc (.ex l r) x
  | exRight {l r : AltTree} {x : Word} (hr : AlogtimeAcc r x) : AlogtimeAcc (.ex l r) x
  | all {l r : AltTree} {x : Word}
      (hl : AlogtimeAcc l x) (hr : AlogtimeAcc r x) : AlogtimeAcc (.all l r) x

/-- Exact equivalence between game-theoretic `AlogtimeAcc T x` and `T.eval x = true`. -/
theorem alogtimeAcc_iff_eval (T : AltTree) (x : Word) :
    AlogtimeAcc T x ↔ T.eval x = true := by
  induction T with
  | accept => exact ⟨fun _ => rfl, fun _ => .accept x⟩
  | reject => exact ⟨fun h => (by cases h), fun h => (by cases h)⟩
  | readBit idx expected =>
      constructor
      · intro h; cases h with
        | readBit heq => simp [AltTree.eval, heq]
      · intro h
        simp only [AltTree.eval, beq_iff_eq] at h
        exact .readBit h
  | ex l r ihl ihr =>
      constructor
      · intro h; cases h with
        | exLeft hl => simp [AltTree.eval, ihl.mp hl]
        | exRight hr => simp [AltTree.eval, ihr.mp hr]
      · intro h
        simp only [AltTree.eval, Bool.or_eq_true] at h
        rcases h with hl | hr
        · exact .exLeft (ihl.mpr hl)
        · exact .exRight (ihr.mpr hr)
  | all l r ihl ihr =>
      constructor
      · intro h; cases h with
        | all hl hr => simp [AltTree.eval, ihl.mp hl, ihr.mp hr]
      · intro h
        simp only [AltTree.eval, Bool.and_eq_true] at h
        exact .all (ihl.mpr h.1) (ihr.mpr h.2)

/-- Exact size upper bound in terms of `timeDepth`: `T.treeSize + 1 ≤ 2 ^ (T.timeDepth + 1)`. -/
theorem AltTree.treeSize_le_two_pow_timeDepth :
    ∀ T : AltTree, T.treeSize + 1 ≤ 2 ^ (T.timeDepth + 1)
  | .accept | .reject | .readBit _ _ => Nat.le_refl 2
  | .ex l r | .all l r => by
      have hl := l.treeSize_le_two_pow_timeDepth
      have hr := r.treeSize_le_two_pow_timeDepth
      have h1 : 2 ^ (l.timeDepth + 1) ≤ 2 ^ (max l.timeDepth r.timeDepth + 1) :=
        Nat.pow_le_pow_right (by omega) (Nat.succ_le_succ (Nat.le_max_left _ _))
      have h2 : 2 ^ (r.timeDepth + 1) ≤ 2 ^ (max l.timeDepth r.timeDepth + 1) :=
        Nat.pow_le_pow_right (by omega) (Nat.succ_le_succ (Nat.le_max_right _ _))
      dsimp only [AltTree.treeSize, AltTree.timeDepth]
      rw [Nat.add_comm 1 (max l.timeDepth r.timeDepth), Nat.pow_succ, Nat.mul_two]
      omega

/-- Exact De Morgan duality of `AltTree.dual` under `AltTree.eval`. -/
theorem AltTree.eval_dual (x : Word) : ∀ T : AltTree, T.dual.eval x = !(T.eval x)
  | .accept => rfl
  | .reject => rfl
  | .readBit idx expected => by
      dsimp only [AltTree.dual, AltTree.eval]
      cases lookup x idx <;> cases expected <;> rfl
  | .ex l r => by
      dsimp only [AltTree.dual, AltTree.eval]
      rw [l.eval_dual x, r.eval_dual x, Bool.not_or]
  | .all l r => by
      dsimp only [AltTree.dual, AltTree.eval]
      rw [l.eval_dual x, r.eval_dual x, Bool.not_and]

/-- `AltTree.dual` preserves exact `timeDepth`. -/
theorem AltTree.timeDepth_dual : ∀ T : AltTree, T.dual.timeDepth = T.timeDepth
  | .accept | .reject | .readBit _ _ => rfl
  | .ex l r | .all l r => by
      dsimp only [AltTree.dual, AltTree.timeDepth]
      rw [l.timeDepth_dual, r.timeDepth_dual]

/-- `AltTree.dual` preserves well-formedness (`valid`). -/
theorem AltTree.valid_dual (n : Nat) : ∀ T : AltTree, T.dual.valid n = T.valid n
  | .accept | .reject | .readBit _ _ => rfl
  | .ex l r | .all l r => by
      dsimp only [AltTree.dual, AltTree.valid]
      rw [l.valid_dual n, r.valid_dual n]

/-- Single step action of a Random-Access Alternating Turing Machine (`RATM`) over state type `Q`. -/
inductive RATMAction (Q : Type) : Type where
  | accept
  | reject
  | query (addr : Nat) (onFalse onTrue : Q)
  | branchEx (q₀ q₁ : Q)
  | branchAll (q₀ q₁ : Q)
  deriving DecidableEq, Repr

/-- Random-Access Alternating Turing Machine (`RATM`) over state space `Q` with initial state
`init` and transition function `step`. -/
structure RATM (Q : Type) : Type where
  -- Initial control configuration.
  init : Q
  -- Transition action at each configuration `q`.
  step : Q → RATMAction Q

/-- Bounded-time acceptance of `M : RATM Q` on input `x` from configuration `q` within `t` steps. -/
def RATM.Accepts {Q : Type} (M : RATM Q) (x : Word) : Nat → Q → Prop
  | 0, q => M.step q = .accept
  | t + 1, q =>
      match M.step q with
      | .accept => True
      | .reject => False
      | .query addr qF qT => M.Accepts x t (if lookup x addr then qT else qF)
      | .branchEx q₀ q₁ => M.Accepts x t q₀ ∨ M.Accepts x t q₁
      | .branchAll q₀ q₁ => M.Accepts x t q₀ ∧ M.Accepts x t q₁

/-- Checks that every random-access query reachable within `t` steps from `q` reads an address `< n`. -/
def RATM.Valid {Q : Type} (M : RATM Q) (n : Nat) : Nat → Q → Prop
  | 0, _ => True
  | t + 1, q =>
      match M.step q with
      | .accept | .reject => True
      | .query addr qF qT => addr < n ∧ M.Valid n t qF ∧ M.Valid n t qT
      | .branchEx q₀ q₁ | .branchAll q₀ q₁ => M.Valid n t q₀ ∧ M.Valid n t q₁

/-- Compile a `t`-step `RATM` execution from configuration `q` into an equivalent `AltTree`. -/
def ratmToAltTree {Q : Type} (M : RATM Q) : Nat → Q → AltTree
  | 0, q =>
      match M.step q with
      | .accept => .accept
      | _ => .reject
  | t + 1, q =>
      match M.step q with
      | .accept => .accept
      | .reject => .reject
      | .query addr qF qT =>
          .ex (.all (.readBit addr false) (ratmToAltTree M t qF))
              (.all (.readBit addr true) (ratmToAltTree M t qT))
      | .branchEx q₀ q₁ => .ex (ratmToAltTree M t q₀) (ratmToAltTree M t q₁)
      | .branchAll q₀ q₁ => .all (ratmToAltTree M t q₀) (ratmToAltTree M t q₁)

/-- `ratmToAltTree` has alternating time depth at most `2 * t`. -/
theorem ratmToAltTree_timeDepth_le {Q : Type} (M : RATM Q) :
    ∀ (t : Nat) (q : Q), (ratmToAltTree M t q).timeDepth ≤ 2 * t
  | 0, q => by
      dsimp only [ratmToAltTree]
      cases M.step q <;> exact Nat.le_refl 0
  | t + 1, q => by
      dsimp only [ratmToAltTree]
      cases h : M.step q with
      | accept | reject => exact Nat.zero_le _
      | query addr qF qT =>
          have hF := ratmToAltTree_timeDepth_le M t qF
          have hT := ratmToAltTree_timeDepth_le M t qT
          dsimp only [AltTree.timeDepth]
          omega
      | branchEx q₀ q₁ | branchAll q₀ q₁ =>
          have h0 := ratmToAltTree_timeDepth_le M t q₀
          have h1 := ratmToAltTree_timeDepth_le M t q₁
          dsimp only [AltTree.timeDepth]
          omega

/-- `ratmToAltTree` preserves well-formedness on `n`-bit inputs. -/
theorem ratmToAltTree_valid {Q : Type} (M : RATM Q) (n : Nat) :
    ∀ (t : Nat) (q : Q), M.Valid n t q → (ratmToAltTree M t q).valid n = true
  | 0, q, _ => by
      dsimp only [ratmToAltTree]
      cases M.step q <;> rfl
  | t + 1, q, hv => by
      dsimp only [RATM.Valid] at hv
      dsimp only [ratmToAltTree]
      cases h : M.step q with
      | accept | reject => rfl
      | query addr qF qT =>
          rw [h] at hv
          simp only [AltTree.valid, decide_eq_true hv.1,
            ratmToAltTree_valid M n t qF hv.2.1, ratmToAltTree_valid M n t qT hv.2.2,
            Bool.and_self]
      | branchEx q₀ q₁ | branchAll q₀ q₁ =>
          rw [h] at hv
          simp only [AltTree.valid,
            ratmToAltTree_valid M n t q₀ hv.1, ratmToAltTree_valid M n t q₁ hv.2,
            Bool.and_self]

/-- Exact acceptance equivalence between `RATM.Accepts` and `AlogtimeAcc (ratmToAltTree ...)`. -/
theorem alogtimeAcc_ratmToAltTree_iff {Q : Type} (M : RATM Q) (x : Word) :
    ∀ (t : Nat) (q : Q), AlogtimeAcc (ratmToAltTree M t q) x ↔ M.Accepts x t q
  | 0, q => by
      dsimp only [ratmToAltTree, RATM.Accepts]
      cases h : M.step q with
      | accept => exact ⟨fun _ => rfl, fun _ => .accept x⟩
      | reject | query _ _ _ | branchEx _ _ | branchAll _ _ =>
          exact ⟨fun ha => (by cases ha), fun heq => (by cases heq)⟩
  | t + 1, q => by
      dsimp only [ratmToAltTree, RATM.Accepts]
      cases h : M.step q with
      | accept => exact ⟨fun _ => trivial, fun _ => .accept x⟩
      | reject => exact ⟨fun ha => (by cases ha), False.elim⟩
      | query addr qF qT =>
          have ihF := alogtimeAcc_ratmToAltTree_iff M x t qF
          have ihT := alogtimeAcc_ratmToAltTree_iff M x t qT
          rw [alogtimeAcc_iff_eval]
          cases hb : lookup x addr with
          | false =>
              dsimp only [AltTree.eval]
              rw [hb]
              simp only [beq_self_eq_true, Bool.true_and, Bool.false_eq_true, ↓reduceIte]
              have hne : (false == true) = false := rfl
              rw [hne, Bool.false_and, Bool.or_false]
              exact (alogtimeAcc_iff_eval _ _).symm.trans ihF
          | true =>
              dsimp only [AltTree.eval]
              rw [hb]
              simp only [beq_self_eq_true, Bool.true_and, ↓reduceIte]
              have hne : (true == false) = false := rfl
              rw [hne, Bool.false_and, Bool.false_or]
              exact (alogtimeAcc_iff_eval _ _).symm.trans ihT
      | branchEx q₀ q₁ =>
          have ih0 := alogtimeAcc_ratmToAltTree_iff M x t q₀
          have ih1 := alogtimeAcc_ratmToAltTree_iff M x t q₁
          constructor
          · intro ha; cases ha with
            | exLeft h0 => exact Or.inl (ih0.mp h0)
            | exRight h1 => exact Or.inr (ih1.mp h1)
          · rintro (h0 | h1)
            · exact .exLeft (ih0.mpr h0)
            · exact .exRight (ih1.mpr h1)
      | branchAll q₀ q₁ =>
          have ih0 := alogtimeAcc_ratmToAltTree_iff M x t q₀
          have ih1 := alogtimeAcc_ratmToAltTree_iff M x t q₁
          constructor
          · intro ha; cases ha with
            | all h0 h1 => exact ⟨ih0.mp h0, ih1.mp h1⟩
          · rintro ⟨h0, h1⟩
            exact .all (ih0.mpr h0) (ih1.mpr h1)

/-- Embed any `AltTree` directly as a concrete `RATM AltTree` running in `T.timeDepth + 1` steps. -/
def altTreeToRATM (root : AltTree) : RATM AltTree where
  init := root
  step
    | .accept => .accept
    | .reject => .reject
    | .readBit idx true => .query idx .reject .accept
    | .readBit idx false => .query idx .accept .reject
    | .ex l r => .branchEx l r
    | .all l r => .branchAll l r

/-- Exact acceptance equivalence for `altTreeToRATM` within any time bound `t ≥ T.timeDepth + 1`. -/
theorem altTreeToRATM_accepts_iff (root : AltTree) (x : Word) :
    ∀ (T : AltTree) (t : Nat), T.timeDepth + 1 ≤ t →
      ((altTreeToRATM root).Accepts x t T ↔ AlogtimeAcc T x)
  | .accept, t, ht => by
      cases t with
      | zero => omega
      | succ k => exact ⟨fun _ => .accept x, fun _ => trivial⟩
  | .reject, t, ht => by
      cases t with
      | zero => omega
      | succ k => exact ⟨False.elim, fun h => by cases h⟩
  | .readBit idx expected, t, ht => by
      cases t with
      | zero => omega
      | succ k =>
          cases expected with
          | false =>
              change (altTreeToRATM root).Accepts x k (if lookup x idx then .reject else .accept) ↔ _
              cases hb : lookup x idx with
              | false =>
                  simp only [Bool.false_eq_true, ↓reduceIte]
                  have ha : (altTreeToRATM root).Accepts x k .accept := by
                    cases k <;> simp [RATM.Accepts, altTreeToRATM]
                  exact ⟨fun _ => .readBit hb, fun _ => ha⟩
              | true =>
                  simp only [↓reduceIte]
                  have hr : ¬ (altTreeToRATM root).Accepts x k .reject := by
                    cases k <;> simp [RATM.Accepts, altTreeToRATM]
                  exact ⟨fun h => False.elim (hr h), fun h => by
                    cases h with | readBit heq => rw [hb] at heq; cases heq⟩
          | true =>
              change (altTreeToRATM root).Accepts x k (if lookup x idx then .accept else .reject) ↔ _
              cases hb : lookup x idx with
              | false =>
                  simp only [Bool.false_eq_true, ↓reduceIte]
                  have hr : ¬ (altTreeToRATM root).Accepts x k .reject := by
                    cases k <;> simp [RATM.Accepts, altTreeToRATM]
                  exact ⟨fun h => False.elim (hr h), fun h => by
                    cases h with | readBit heq => rw [hb] at heq; cases heq⟩
              | true =>
                  simp only [↓reduceIte]
                  have ha : (altTreeToRATM root).Accepts x k .accept := by
                    cases k <;> simp [RATM.Accepts, altTreeToRATM]
                  exact ⟨fun _ => .readBit hb, fun _ => ha⟩
  | .ex l r, t, ht => by
      cases t with
      | zero => omega
      | succ k =>
          dsimp only [AltTree.timeDepth] at ht
          have ihl := altTreeToRATM_accepts_iff root x l k (by omega)
          have ihr := altTreeToRATM_accepts_iff root x r k (by omega)
          dsimp only [RATM.Accepts, altTreeToRATM]
          constructor
          · rintro (hl | hr)
            · exact .exLeft (ihl.mp hl)
            · exact .exRight (ihr.mp hr)
          · intro h; cases h with
            | exLeft hl => exact Or.inl (ihl.mpr hl)
            | exRight hr => exact Or.inr (ihr.mpr hr)
  | .all l r, t, ht => by
      cases t with
      | zero => omega
      | succ k =>
          dsimp only [AltTree.timeDepth] at ht
          have ihl := altTreeToRATM_accepts_iff root x l k (by omega)
          have ihr := altTreeToRATM_accepts_iff root x r k (by omega)
          dsimp only [RATM.Accepts, altTreeToRATM]
          constructor
          · rintro ⟨hl, hr⟩; exact .all (ihl.mp hl) (ihr.mp hr)
          · intro h; cases h with
            | all hl hr => exact ⟨ihl.mpr hl, ihr.mpr hr⟩

/-- `altTreeToRATM` preserves input-address validity on `n`-bit inputs. -/
theorem altTreeToRATM_valid (root : AltTree) (n : Nat) :
    ∀ (T : AltTree) (t : Nat), T.valid n = true → (altTreeToRATM root).Valid n t T
  | _, 0, _ => trivial
  | .accept, _ + 1, _ => trivial
  | .reject, _ + 1, _ => trivial
  | .readBit idx expected, k + 1, hv => by
      simp only [AltTree.valid, decide_eq_true_eq] at hv
      have ha : (altTreeToRATM root).Valid n k .accept := by cases k <;> trivial
      have hr : (altTreeToRATM root).Valid n k .reject := by cases k <;> trivial
      cases expected <;> exact ⟨hv, by assumption, by assumption⟩
  | .ex l r, k + 1, hv | .all l r, k + 1, hv => by
      simp only [AltTree.valid, Bool.and_eq_true] at hv
      exact ⟨altTreeToRATM_valid root n l k hv.1, altTreeToRATM_valid root n r k hv.2⟩

/-- Language class `InAlogtime`: decided by `O(log n)`-time alternating evaluation trees `AltTree`. -/
def InAlogtime (L : Word → Bool) : Prop :=
  ∃ (c d : Nat) (T : Nat → AltTree),
    (∀ n, (T n).WellFormed n) ∧
    (∀ n, (T n).timeDepth ≤ c * Nat.log2 (n + 2) + d) ∧
    (∀ n, ∀ x : Word, x.length = n → (AlogtimeAcc (T n) x ↔ L x = true))

/-- `RATM` characterization of `ALOGTIME`: decided by `O(log n)`-step random-access alternating
machines. -/
def InRATMAlogtime (L : Word → Bool) : Prop :=
  ∃ (c d : Nat) (Q : Nat → Type) (M : ∀ n, RATM (Q n)),
    (∀ n, (M n).Valid n (c * Nat.log2 (n + 2) + d) (M n).init) ∧
    (∀ n, ∀ x : Word, x.length = n →
      ((M n).Accepts x (c * Nat.log2 (n + 2) + d) (M n).init ↔ L x = true))

/-- Exact equivalence between the `RATM` step model and `AltTree` evaluation-tree `ALOGTIME`. -/
theorem ratm_iff_altTree (L : Word → Bool) : InRATMAlogtime L ↔ InAlogtime L := by
  constructor
  · rintro ⟨c, d, Q, M, hval, hacc⟩
    refine ⟨2 * c, 2 * d, fun n => ratmToAltTree (M n) (c * Nat.log2 (n + 2) + d) (M n).init,
      fun n => ratmToAltTree_valid (M n) n _ _ (hval n),
      fun n => by
        have h := ratmToAltTree_timeDepth_le (M n) (c * Nat.log2 (n + 2) + d) (M n).init
        rw [Nat.mul_add, ← Nat.mul_assoc] at h
        exact h,
      fun n x hx => (alogtimeAcc_ratmToAltTree_iff (M n) x _ _).trans (hacc n x hx)⟩
  · rintro ⟨c, d, T, hwf, hdep, hacc⟩
    refine ⟨c, d + 1, fun _ => AltTree, fun n => altTreeToRATM (T n),
      fun n => altTreeToRATM_valid (T n) n (T n) _ (hwf n),
      fun n x hx => (altTreeToRATM_accepts_iff (T n) x (T n) _ (by have := hdep n; omega)).trans
        (hacc n x hx)⟩

/-- Uniform `ALOGTIME` class (`InAlogtime` paired with Cook–Nguyen `VNC¹`-provable definability,
aligning directly with `InUniformNC1`). -/
def InUniformAlogtime (L : Word → Bool) : Prop :=
  InAlogtime L ∧ ProvablyDefinesLang .vnc1 L

/-! ### 2.1: Closure of `InAlogtime` Under Complement and Finite Boolean Combinations -/

/-- `InAlogtime` is closed under Boolean complement via `AltTree.dual`. -/
theorem alogtime_closed_complement {L : Word → Bool} (hL : InAlogtime L) :
    InAlogtime (fun x => !L x) := by
  rcases hL with ⟨c, d, T, hwf, hdep, hacc⟩
  refine ⟨c, d, fun n => (T n).dual,
    fun n => by dsimp only [AltTree.WellFormed]; rw [AltTree.valid_dual]; exact hwf n,
    fun n => by rw [AltTree.timeDepth_dual]; exact hdep n,
    fun n x hx => ?_⟩
  rw [alogtimeAcc_iff_eval, AltTree.eval_dual]
  have h1 := (alogtimeAcc_iff_eval (T n) x).symm.trans (hacc n x hx)
  cases ht : (T n).eval x <;> cases hl : L x <;> simp_all

/-- `InAlogtime` is closed under Boolean conjunction (`&&`). -/
theorem alogtime_closed_and {L₁ L₂ : Word → Bool}
    (h₁ : InAlogtime L₁) (h₂ : InAlogtime L₂) :
    InAlogtime (fun x => L₁ x && L₂ x) := by
  rcases h₁ with ⟨c₁, d₁, T₁, hwf₁, hdep₁, hacc₁⟩
  rcases h₂ with ⟨c₂, d₂, T₂, hwf₂, hdep₂, hacc₂⟩
  refine ⟨max c₁ c₂, max d₁ d₂ + 1, fun n => .all (T₁ n) (T₂ n),
    fun n => by
      have hv₁ : (T₁ n).valid n = true := hwf₁ n
      have hv₂ : (T₂ n).valid n = true := hwf₂ n
      simp [AltTree.WellFormed, AltTree.valid, hv₁, hv₂],
    fun n => by
      have hd₁ := hdep₁ n; have hd₂ := hdep₂ n
      have hm₁ : c₁ * Nat.log2 (n + 2) ≤ max c₁ c₂ * Nat.log2 (n + 2) :=
        Nat.mul_le_mul_right _ (Nat.le_max_left _ _)
      have hm₂ : c₂ * Nat.log2 (n + 2) ≤ max c₁ c₂ * Nat.log2 (n + 2) :=
        Nat.mul_le_mul_right _ (Nat.le_max_right _ _)
      dsimp only [AltTree.timeDepth]; omega,
    fun n x hx => ?_⟩
  rw [alogtimeAcc_iff_eval, AltTree.eval, Bool.and_eq_true, Bool.and_eq_true,
    ← alogtimeAcc_iff_eval, ← alogtimeAcc_iff_eval, hacc₁ n x hx, hacc₂ n x hx]

/-- `InAlogtime` is closed under Boolean disjunction (`||`). -/
theorem alogtime_closed_or {L₁ L₂ : Word → Bool}
    (h₁ : InAlogtime L₁) (h₂ : InAlogtime L₂) :
    InAlogtime (fun x => L₁ x || L₂ x) := by
  rcases h₁ with ⟨c₁, d₁, T₁, hwf₁, hdep₁, hacc₁⟩
  rcases h₂ with ⟨c₂, d₂, T₂, hwf₂, hdep₂, hacc₂⟩
  refine ⟨max c₁ c₂, max d₁ d₂ + 1, fun n => .ex (T₁ n) (T₂ n),
    fun n => by
      have hv₁ : (T₁ n).valid n = true := hwf₁ n
      have hv₂ : (T₂ n).valid n = true := hwf₂ n
      simp [AltTree.WellFormed, AltTree.valid, hv₁, hv₂],
    fun n => by
      have hd₁ := hdep₁ n; have hd₂ := hdep₂ n
      have hm₁ : c₁ * Nat.log2 (n + 2) ≤ max c₁ c₂ * Nat.log2 (n + 2) :=
        Nat.mul_le_mul_right _ (Nat.le_max_left _ _)
      have hm₂ : c₂ * Nat.log2 (n + 2) ≤ max c₁ c₂ * Nat.log2 (n + 2) :=
        Nat.mul_le_mul_right _ (Nat.le_max_right _ _)
      dsimp only [AltTree.timeDepth]; omega,
    fun n x hx => ?_⟩
  rw [alogtimeAcc_iff_eval, AltTree.eval, Bool.or_eq_true, Bool.or_eq_true,
    ← alogtimeAcc_iff_eval, ← alogtimeAcc_iff_eval, hacc₁ n x hx, hacc₂ n x hx]

/-- `InAlogtime` is closed under Boolean exclusive-or (`xor`). -/
theorem alogtime_closed_xor {L₁ L₂ : Word → Bool}
    (h₁ : InAlogtime L₁) (h₂ : InAlogtime L₂) :
    InAlogtime (fun x => xor (L₁ x) (L₂ x)) := by
  have h := alogtime_closed_or
    (alogtime_closed_and h₁ (alogtime_closed_complement h₂))
    (alogtime_closed_and (alogtime_closed_complement h₁) h₂)
  rcases h with ⟨c, d, T, hwf, hdep, hacc⟩
  refine ⟨c, d, T, hwf, hdep, fun n x hx => (hacc n x hx).trans ?_⟩
  dsimp only
  cases L₁ x <;> cases L₂ x <;> exact Iff.rfl

/-- Every constant Boolean language lies in `InAlogtime`. -/
theorem alogtime_closed_const (b : Bool) : InAlogtime (fun _ => b) := by
  refine ⟨0, 0, fun _ => if b then .accept else .reject,
    fun _ => by cases b <;> rfl,
    fun _ => by cases b <;> exact Nat.zero_le _,
    fun _ x _ => by cases b <;> simp [alogtimeAcc_iff_eval, AltTree.eval]⟩

/-! ### 2.2: Exact Equivalence `ALOGTIME = NC¹` & `U_{E*}-NC¹` (`Ruzzo 1981`) -/

/-- Compile an `AltTree` directly into an `NC1Formula` preserving exact depth and semantics. -/
def altTreeToNC1Formula : AltTree → NC1Formula
  | .accept => .const true
  | .reject => .const false
  | .readBit idx true => .input idx
  | .readBit idx false => .neg (.input idx)
  | .ex l r => .or (altTreeToNC1Formula l) (altTreeToNC1Formula r)
  | .all l r => .and (altTreeToNC1Formula l) (altTreeToNC1Formula r)

/-- Exact semantic agreement for `altTreeToNC1Formula`. -/
theorem eval_altTreeToNC1Formula (x : Word) :
    ∀ T : AltTree, (altTreeToNC1Formula T).eval x = T.eval x
  | .accept | .reject => rfl
  | .readBit idx true => by
      dsimp only [altTreeToNC1Formula, NC1Formula.eval, AltTree.eval]
      cases lookup x idx <;> rfl
  | .readBit idx false => by
      dsimp only [altTreeToNC1Formula, NC1Formula.eval, AltTree.eval]
      cases lookup x idx <;> rfl
  | .ex l r => by
      dsimp only [altTreeToNC1Formula, NC1Formula.eval, AltTree.eval]
      rw [eval_altTreeToNC1Formula x l, eval_altTreeToNC1Formula x r]
  | .all l r => by
      dsimp only [altTreeToNC1Formula, NC1Formula.eval, AltTree.eval]
      rw [eval_altTreeToNC1Formula x l, eval_altTreeToNC1Formula x r]

/-- `altTreeToNC1Formula` preserves well-formedness (`valid`). -/
theorem valid_altTreeToNC1Formula (n : Nat) :
    ∀ T : AltTree, (altTreeToNC1Formula T).valid n = T.valid n
  | .accept | .reject => rfl
  | .readBit _ true | .readBit _ false => rfl
  | .ex l r | .all l r => by
      dsimp only [altTreeToNC1Formula, NC1Formula.valid, AltTree.valid]
      rw [valid_altTreeToNC1Formula n l, valid_altTreeToNC1Formula n r]

/-- `altTreeToNC1Formula` preserves exact depth (`depth = timeDepth`). -/
theorem depth_altTreeToNC1Formula :
    ∀ T : AltTree, (altTreeToNC1Formula T).depth = T.timeDepth
  | .accept | .reject => rfl
  | .readBit _ true | .readBit _ false => rfl
  | .ex l r | .all l r => by
      dsimp only [altTreeToNC1Formula, NC1Formula.depth, AltTree.timeDepth]
      rw [depth_altTreeToNC1Formula l, depth_altTreeToNC1Formula r]

/-- `altTreeToNC1Formula` has size at most `2 * T.treeSize`. -/
theorem size_altTreeToNC1Formula_le :
    ∀ T : AltTree, (altTreeToNC1Formula T).size ≤ 2 * T.treeSize
  | .accept | .reject => Nat.le_succ 1
  | .readBit _ true => Nat.le_succ 1
  | .readBit _ false => Nat.le_refl 2
  | .ex l r | .all l r => by
      have hl := size_altTreeToNC1Formula_le l
      have hr := size_altTreeToNC1Formula_le r
      dsimp only [altTreeToNC1Formula, NC1Formula.size, AltTree.treeSize]
      omega

/-- Compile an `NC1Formula` directly into an `AltTree` with polarity flag `pos` (pushing negations
to leaves with zero depth increase!). -/
def nc1FormulaToAltTree (pos : Bool) : NC1Formula → AltTree
  | .const b => if (b == pos) then .accept else .reject
  | .input idx => .readBit idx pos
  | .neg f => nc1FormulaToAltTree (!pos) f
  | .and l r =>
      if pos then .all (nc1FormulaToAltTree true l) (nc1FormulaToAltTree true r)
      else .ex (nc1FormulaToAltTree false l) (nc1FormulaToAltTree false r)
  | .or l r =>
      if pos then .ex (nc1FormulaToAltTree true l) (nc1FormulaToAltTree true r)
      else .all (nc1FormulaToAltTree false l) (nc1FormulaToAltTree false r)

/-- Exact semantic agreement for `nc1FormulaToAltTree`. -/
theorem eval_nc1FormulaToAltTree (x : Word) :
    ∀ (F : NC1Formula) (pos : Bool),
      (nc1FormulaToAltTree pos F).eval x = (F.eval x == pos)
  | .const b, pos => by cases b <;> cases pos <;> rfl
  | .input _, _ => rfl
  | .neg f, pos => by
      dsimp only [nc1FormulaToAltTree, NC1Formula.eval]
      rw [eval_nc1FormulaToAltTree x f (!pos)]
      cases f.eval x <;> cases pos <;> rfl
  | .and l r, pos => by
      cases pos with
      | true =>
          simp only [nc1FormulaToAltTree, ↓reduceIte, NC1Formula.eval, AltTree.eval]
          rw [eval_nc1FormulaToAltTree x l true, eval_nc1FormulaToAltTree x r true]
          cases l.eval x <;> cases r.eval x <;> rfl
      | false =>
          simp only [nc1FormulaToAltTree, Bool.false_eq_true, ↓reduceIte, NC1Formula.eval, AltTree.eval]
          rw [eval_nc1FormulaToAltTree x l false, eval_nc1FormulaToAltTree x r false]
          cases l.eval x <;> cases r.eval x <;> rfl
  | .or l r, pos => by
      cases pos with
      | true =>
          simp only [nc1FormulaToAltTree, ↓reduceIte, NC1Formula.eval, AltTree.eval]
          rw [eval_nc1FormulaToAltTree x l true, eval_nc1FormulaToAltTree x r true]
          cases l.eval x <;> cases r.eval x <;> rfl
      | false =>
          simp only [nc1FormulaToAltTree, Bool.false_eq_true, ↓reduceIte, NC1Formula.eval, AltTree.eval]
          rw [eval_nc1FormulaToAltTree x l false, eval_nc1FormulaToAltTree x r false]
          cases l.eval x <;> cases r.eval x <;> rfl

/-- `nc1FormulaToAltTree` preserves exact depth (`timeDepth = F.depth`). -/
theorem timeDepth_nc1FormulaToAltTree :
    ∀ (F : NC1Formula) (pos : Bool), (nc1FormulaToAltTree pos F).timeDepth = F.depth
  | .const b, pos => by cases b <;> cases pos <;> rfl
  | .input _, _ => rfl
  | .neg f, pos => timeDepth_nc1FormulaToAltTree f (!pos)
  | .and l r, pos | .or l r, pos => by
      cases pos with
      | true =>
          simp only [nc1FormulaToAltTree, ↓reduceIte, AltTree.timeDepth, NC1Formula.depth]
          rw [timeDepth_nc1FormulaToAltTree l true, timeDepth_nc1FormulaToAltTree r true]
      | false =>
          simp only [nc1FormulaToAltTree, Bool.false_eq_true, ↓reduceIte, AltTree.timeDepth, NC1Formula.depth]
          rw [timeDepth_nc1FormulaToAltTree l false, timeDepth_nc1FormulaToAltTree r false]

/-- `nc1FormulaToAltTree` preserves well-formedness (`valid`). -/
theorem valid_nc1FormulaToAltTree (n : Nat) :
    ∀ (F : NC1Formula) (pos : Bool), (nc1FormulaToAltTree pos F).valid n = F.valid n
  | .const b, pos => by cases b <;> cases pos <;> rfl
  | .input _, _ => rfl
  | .neg f, pos => valid_nc1FormulaToAltTree n f (!pos)
  | .and l r, pos | .or l r, pos => by
      cases pos with
      | true =>
          simp only [nc1FormulaToAltTree, ↓reduceIte, AltTree.valid, NC1Formula.valid]
          rw [valid_nc1FormulaToAltTree n l true, valid_nc1FormulaToAltTree n r true]
      | false =>
          simp only [nc1FormulaToAltTree, Bool.false_eq_true, ↓reduceIte, AltTree.valid, NC1Formula.valid]
          rw [valid_nc1FormulaToAltTree n l false, valid_nc1FormulaToAltTree n r false]

/-- Power-of-two upper bound for logarithmic exponents:
`2 ^ (c * Nat.log2 (n + 2) + d) ≤ 2 ^ d * (n + 2) ^ c`. -/
theorem two_pow_log_linear_le (c d n : Nat) :
    2 ^ (c * Nat.log2 (n + 2) + d) ≤ 2 ^ d * (n + 2) ^ c := by
  have hlog : 2 ^ Nat.log2 (n + 2) ≤ n + 2 := (Nat.le_log2 (by omega)).mp (Nat.le_refl _)
  calc 2 ^ (c * Nat.log2 (n + 2) + d)
      = 2 ^ (c * Nat.log2 (n + 2)) * 2 ^ d := Nat.pow_add _ _ _
    _ = (2 ^ Nat.log2 (n + 2)) ^ c * 2 ^ d := by rw [Nat.mul_comm c, Nat.pow_mul]
    _ ≤ (n + 2) ^ c * 2 ^ d := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hlog c)
    _ = 2 ^ d * (n + 2) ^ c := Nat.mul_comm _ _

/-- **Exact `ALOGTIME = NC¹` Theorem (`inAlogtime_iff_inNC1`):**
A binary language `L : Word → Bool` is decidable in `InAlogtime` (`O(log n)`-time alternating
evaluation trees / `RATM`) iff it belongs to `InNC1` (`O(log n)`-depth polynomial-size fan-in-2
Boolean formulas). -/
theorem inAlogtime_iff_inNC1 (L : Word → Bool) : InAlogtime L ↔ InNC1 L := by
  constructor
  · rintro ⟨c, d, T, hwf, hdep, hacc⟩
    refine ⟨c, d, 2 ^ (d + 2), c, fun n => altTreeToNC1Formula (T n),
      fun n => by dsimp only [NC1Formula.WellFormed]; rw [valid_altTreeToNC1Formula]; exact hwf n,
      fun n => by rw [depth_altTreeToNC1Formula]; exact hdep n,
      fun n => ?_,
      fun n x hx => ?_⟩
    · have hsz := size_altTreeToNC1Formula_le (T n)
      have htree := (T n).treeSize_le_two_pow_timeDepth
      have hpow : 2 ^ ((T n).timeDepth + 1) ≤ 2 ^ (c * Nat.log2 (n + 2) + (d + 1)) :=
        Nat.pow_le_pow_right (by omega) (by have := hdep n; omega)
      have hlin := two_pow_log_linear_le c (d + 1) n
      have h2 : 2 * 2 ^ (d + 1) = 2 ^ (d + 2) := by
        rw [Nat.pow_succ 2 (d + 1), Nat.mul_comm]
      calc (altTreeToNC1Formula (T n)).size
          ≤ 2 * (T n).treeSize := hsz
        _ ≤ 2 * 2 ^ ((T n).timeDepth + 1) := by omega
        _ ≤ 2 * 2 ^ (c * Nat.log2 (n + 2) + (d + 1)) := Nat.mul_le_mul_left 2 hpow
        _ ≤ 2 * (2 ^ (d + 1) * (n + 2) ^ c) := Nat.mul_le_mul_left 2 hlin
        _ = 2 ^ (d + 2) * (n + 2) ^ c := by rw [← Nat.mul_assoc, h2]
    · have hlen : x.length = n := (mem_wordsOfLen_iff n x).mp hx
      rw [eval_altTreeToNC1Formula]
      have hiff := (alogtimeAcc_iff_eval (T n) x).symm.trans (hacc n x hlen)
      cases ht : (T n).eval x <;> cases hl : L x <;> simp_all
  · rintro ⟨c, d, _, _, F, hwf, hdep, _, hev⟩
    refine ⟨c, d, fun n => nc1FormulaToAltTree true (F n),
      fun n => by dsimp only [AltTree.WellFormed]; rw [valid_nc1FormulaToAltTree]; exact hwf n,
      fun n => by rw [timeDepth_nc1FormulaToAltTree]; exact hdep n,
      fun n x hx => ?_⟩
    rw [alogtimeAcc_iff_eval, eval_nc1FormulaToAltTree,
      hev n x ((mem_wordsOfLen_iff n x).mpr hx)]
    cases L x <;> simp

/-- **Ruzzo (1981) Uniform `ALOGTIME = U_{E*}-NC¹` Equivalence (`alogtime_iff_uniform_nc1`):**
Uniform `InUniformAlogtime` coincides identically with `InUniformNC1`. -/
theorem alogtime_iff_uniform_nc1 (L : Word → Bool) :
    InUniformAlogtime L ↔ InUniformNC1 L :=
  ⟨fun ⟨ha, hv⟩ => ⟨(inAlogtime_iff_inNC1 L).mp ha, hv⟩,
   fun ⟨hn, hv⟩ => ⟨(inAlogtime_iff_inNC1 L).mpr hn, hv⟩⟩

/-! ### 2.3: Bounded-Fan-In `O(log n)`-Depth DAG Circuit Equivalence (`nc1_circuit_in_alogtime`) -/

/-- Language class `InLogDepthCircuit`: decided by `O(log n)`-depth, polynomial-size bounded
fan-in-2 Boolean DAG circuits (`NC2Circuit`). -/
def InLogDepthCircuit (L : Word → Bool) : Prop :=
  ∃ (c d A k : Nat) (C : Nat → NC2Circuit),
    (∀ n, (C n).WellFormed) ∧
    (∀ n, (C n).varCount = n) ∧
    (∀ n, (C n).depth ≤ c * Nat.log2 (n + 2) + d) ∧
    (∀ n, (C n).gates.length ≤ A * (n + 2) ^ k) ∧
    (∀ n, ∀ x : Word, x.length = n → (C n).eval x = L x)

/-- Recursively unwind wire `w` of an acyclic `NC2Gate` list `gs` into an `AltTree` with polarity
`pos`, using wire index `w + 1` as structural fuel so termination is immediate. -/
def unwindNC2WireToAltTree (gs : List NC2Gate) : Nat → Nat → Bool → AltTree
  | 0, _, _ => .reject
  | fuel + 1, w, pos =>
      match gs[w]? with
      | none => if pos then .reject else .accept
      | some (.const b) => if (b == pos) then .accept else .reject
      | some (.input idx) => .readBit idx pos
      | some (.notGate src) => unwindNC2WireToAltTree gs fuel src (!pos)
      | some (.andGate l r) =>
          if pos then
            .all (unwindNC2WireToAltTree gs fuel l true) (unwindNC2WireToAltTree gs fuel r true)
          else
            .ex (unwindNC2WireToAltTree gs fuel l false) (unwindNC2WireToAltTree gs fuel r false)
      | some (.orGate l r) =>
          if pos then
            .ex (unwindNC2WireToAltTree gs fuel l true) (unwindNC2WireToAltTree gs fuel r true)
          else
            .all (unwindNC2WireToAltTree gs fuel l false) (unwindNC2WireToAltTree gs fuel r false)

/-- Clean lookup of wire `w` in `nc2EvalGates x gs []` under acyclicity `nc2GatesValid vc gs`. -/
theorem nc2EvalGates_lookup_at_valid (x : Word) {vc : Nat} (gs : List NC2Gate)
    (hvalid : nc2GatesValid vc gs) {w : Nat} (hw : w < gs.length) :
    lookup (nc2EvalGates x gs []) w = (gs[w]).eval x (nc2EvalGates x gs []) := by
  have hsplit : gs = gs.take w ++ [gs[w]] ++ gs.drop (w + 1) := by
    have h1 := List.take_append_drop w gs
    have h2 : gs.drop w = gs[w] :: gs.drop (w + 1) := List.drop_eq_getElem_cons hw
    rw [h2] at h1
    exact h1.symm.trans (by rw [List.append_assoc]; rfl)
  have hlen : (gs.take w).length = w := List.length_take_of_le (Nat.le_of_lt hw)
  have hw1 : w < (gs.take w ++ [gs[w]]).length := by
    rw [List.length_append, List.length_singleton, hlen]; omega
  have hmono1 : lookup (nc2EvalGates x gs []) w =
      lookup (nc2EvalGates x (gs.take w ++ [gs[w]]) []) w := by
    conv_lhs => rw [hsplit]
    exact nc2EvalGates_lookup_mono x (gs.take w ++ [gs[w]]) (gs.drop (w + 1)) hw1
  have hlast := nc2EvalGates_lookup_last x (gs.take w) gs[w]
  rw [hlen] at hlast
  rw [hmono1, hlast]
  have hpref : ∀ u < w, lookup (nc2EvalGates x (gs.take w) []) u = lookup (nc2EvalGates x gs []) u := by
    intro u hu
    conv_rhs => rw [hsplit, List.append_assoc]
    exact (nc2EvalGates_lookup_mono x (gs.take w) ([gs[w]] ++ gs.drop (w + 1)) (by omega)).symm
  have hgv := hvalid ⟨w, hw⟩
  cases hg : gs[w] with
  | const _ | input _ => rfl
  | notGate src =>
      rw [hg] at hgv
      simp only [NC2Gate.valid, decide_eq_true_eq] at hgv
      dsimp only [NC2Gate.eval]
      rw [hpref src hgv]
  | andGate l r =>
      rw [hg] at hgv
      simp only [NC2Gate.valid, decide_eq_true_eq] at hgv
      dsimp only [NC2Gate.eval]
      rw [hpref l hgv.1, hpref r hgv.2]
  | orGate l r =>
      rw [hg] at hgv
      simp only [NC2Gate.valid, decide_eq_true_eq] at hgv
      dsimp only [NC2Gate.eval]
      rw [hpref l hgv.1, hpref r hgv.2]

/-- Wire depth of gate `w` in a valid `NC2Gate` list equals `nc2GateDepth (nc2Depths gs) gs[w]`. -/
theorem nc2Depths_getD_at_valid {vc : Nat} (gs : List NC2Gate)
    (hvalid : nc2GatesValid vc gs) {w : Nat} (hw : w < gs.length) :
    (nc2Depths gs).getD w 0 = nc2GateDepth (nc2Depths gs) gs[w] := by
  have hsplit : gs = gs.take w ++ [gs[w]] ++ gs.drop (w + 1) := by
    have h1 := List.take_append_drop w gs
    have h2 : gs.drop w = gs[w] :: gs.drop (w + 1) := List.drop_eq_getElem_cons hw
    rw [h2] at h1
    exact h1.symm.trans (by rw [List.append_assoc]; rfl)
  have hlen : (gs.take w).length = w := List.length_take_of_le (Nat.le_of_lt hw)
  have hw1 : w < (gs.take w ++ [gs[w]]).length := by
    rw [List.length_append, List.length_singleton, hlen]; omega
  have hmono1 : (nc2Depths gs).getD w 0 = (nc2Depths (gs.take w ++ [gs[w]])).getD w 0 := by
    conv_lhs => rw [hsplit]
    exact nc2Depths_getD_mono (gs.take w ++ [gs[w]]) (gs.drop (w + 1)) hw1
  have hlast := nc2Depths_getD_last (gs.take w) gs[w]
  rw [hlen] at hlast
  rw [hmono1, hlast]
  have hpref : ∀ u < w, (nc2Depths (gs.take w)).getD u 0 = (nc2Depths gs).getD u 0 := by
    intro u hu
    conv_rhs => rw [hsplit, List.append_assoc]
    exact (nc2Depths_getD_mono (gs.take w) ([gs[w]] ++ gs.drop (w + 1)) (by omega)).symm
  have hgv := hvalid ⟨w, hw⟩
  cases hg : gs[w] with
  | const _ | input _ => rfl
  | notGate src =>
      rw [hg] at hgv
      simp only [NC2Gate.valid, decide_eq_true_eq] at hgv
      dsimp only [nc2GateDepth]
      rw [hpref src hgv]
  | andGate l r =>
      rw [hg] at hgv
      simp only [NC2Gate.valid, decide_eq_true_eq] at hgv
      dsimp only [nc2GateDepth]
      rw [hpref l hgv.1, hpref r hgv.2]
  | orGate l r =>
      rw [hg] at hgv
      simp only [NC2Gate.valid, decide_eq_true_eq] at hgv
      dsimp only [nc2GateDepth]
      rw [hpref l hgv.1, hpref r hgv.2]

/-- Every wire depth in `nc2Depths gs` is bounded above by `nc2MaxDepth gs`. -/
theorem nc2Depths_getD_le_maxDepth (gs : List NC2Gate) {w : Nat} (hw : w < gs.length) :
    (nc2Depths gs).getD w 0 ≤ nc2MaxDepth gs := by
  have haux : ∀ (l : List Nat) (acc : Nat),
      acc ≤ l.foldl max acc ∧ ∀ i < l.length, l.getD i 0 ≤ l.foldl max acc := by
    intro l
    induction l with
    | nil => intro acc; exact ⟨Nat.le_refl _, fun _ hi => absurd hi (Nat.not_lt_zero _)⟩
    | cons a rest ih =>
        intro acc
        simp only [List.foldl_cons]
        have hrec := ih (max acc a)
        refine ⟨Nat.le_trans (Nat.le_max_left _ _) hrec.1, fun i hi => ?_⟩
        cases i with
        | zero =>
            simpa only [List.getD_cons_zero] using Nat.le_trans (Nat.le_max_right acc a) hrec.1
        | succ j =>
            simp only [List.length_cons] at hi
            simpa only [List.getD_cons_succ] using hrec.2 j (by omega)
  have hlen : (nc2Depths gs).length = gs.length := by
    simp [nc2Depths]
  exact (haux (nc2Depths gs) 0).2 w (by omega)

/-- Exact semantic correctness, validity, and depth bound of `unwindNC2WireToAltTree` for any
valid `NC2Gate` list `gs` when `w < fuel`. -/
theorem unwindNC2WireToAltTree_spec {vc : Nat} (gs : List NC2Gate) (hvalid : nc2GatesValid vc gs) :
    ∀ (fuel w : Nat) (pos : Bool), w < gs.length → w < fuel →
      (unwindNC2WireToAltTree gs fuel w pos).valid vc = true ∧
      (unwindNC2WireToAltTree gs fuel w pos).timeDepth ≤ (nc2Depths gs).getD w 0 ∧
      ∀ x : Word, (unwindNC2WireToAltTree gs fuel w pos).eval x =
        (lookup (nc2EvalGates x gs []) w == pos)
  | 0, _, _, _, hlt => absurd hlt (Nat.not_lt_zero _)
  | fuel + 1, w, pos, hw, hwf => by
      have hgv := hvalid ⟨w, hw⟩
      have hdep := nc2Depths_getD_at_valid gs hvalid hw
      dsimp only [unwindNC2WireToAltTree]
      rw [List.getElem?_eq_getElem hw]
      cases hg : gs[w] with
      | const b =>
          refine ⟨by cases b <;> cases pos <;> rfl,
            by cases b <;> cases pos <;> exact Nat.zero_le _, fun x => ?_⟩
          have hev := nc2EvalGates_lookup_at_valid x gs hvalid hw
          rw [hev, hg]
          cases b <;> cases pos <;> rfl
      | input idx =>
          rw [hg] at hgv
          refine ⟨hgv, Nat.zero_le _, fun x => ?_⟩
          have hev := nc2EvalGates_lookup_at_valid x gs hvalid hw
          rw [hev, hg]; rfl
      | notGate src =>
          rw [hg] at hgv hdep
          simp only [NC2Gate.valid, decide_eq_true_eq] at hgv
          have ih := unwindNC2WireToAltTree_spec gs hvalid fuel src (!pos)
            (Nat.lt_trans hgv hw) (by omega)
          refine ⟨ih.1, by rw [hdep]; exact ih.2.1, fun x => ?_⟩
          have hev := nc2EvalGates_lookup_at_valid x gs hvalid hw
          rw [hev, hg, ih.2.2 x]
          dsimp only [NC2Gate.eval]
          cases lookup (nc2EvalGates x gs []) src <;> cases pos <;> rfl
      | andGate l r =>
          rw [hg] at hgv hdep
          simp only [NC2Gate.valid, decide_eq_true_eq] at hgv
          have ihl := unwindNC2WireToAltTree_spec gs hvalid fuel l pos
            (Nat.lt_trans hgv.1 hw) (by omega)
          have ihr := unwindNC2WireToAltTree_spec gs hvalid fuel r pos
            (Nat.lt_trans hgv.2 hw) (by omega)
          cases pos with
          | true =>
              refine ⟨by simp [AltTree.valid, ihl.1, ihr.1],
                by
                  rw [hdep]; simp only [↓reduceIte, AltTree.timeDepth, nc2GateDepth]
                  have := ihl.2.1; have := ihr.2.1; omega,
                fun x => ?_⟩
              have hev := nc2EvalGates_lookup_at_valid x gs hvalid hw
              rw [hev, hg]
              simp only [↓reduceIte, AltTree.eval, NC2Gate.eval]
              rw [ihl.2.2 x, ihr.2.2 x]
              cases lookup (nc2EvalGates x gs []) l <;> cases lookup (nc2EvalGates x gs []) r <;> rfl
          | false =>
              refine ⟨by simp [AltTree.valid, ihl.1, ihr.1],
                by
                  rw [hdep]; simp only [Bool.false_eq_true, ↓reduceIte, AltTree.timeDepth, nc2GateDepth]
                  have := ihl.2.1; have := ihr.2.1; omega,
                fun x => ?_⟩
              have hev := nc2EvalGates_lookup_at_valid x gs hvalid hw
              rw [hev, hg]
              simp only [Bool.false_eq_true, ↓reduceIte, AltTree.eval, NC2Gate.eval]
              rw [ihl.2.2 x, ihr.2.2 x]
              cases lookup (nc2EvalGates x gs []) l <;> cases lookup (nc2EvalGates x gs []) r <;> rfl
      | orGate l r =>
          rw [hg] at hgv hdep
          simp only [NC2Gate.valid, decide_eq_true_eq] at hgv
          have ihl := unwindNC2WireToAltTree_spec gs hvalid fuel l pos
            (Nat.lt_trans hgv.1 hw) (by omega)
          have ihr := unwindNC2WireToAltTree_spec gs hvalid fuel r pos
            (Nat.lt_trans hgv.2 hw) (by omega)
          cases pos with
          | true =>
              refine ⟨by simp [AltTree.valid, ihl.1, ihr.1],
                by
                  rw [hdep]; simp only [↓reduceIte, AltTree.timeDepth, nc2GateDepth]
                  have := ihl.2.1; have := ihr.2.1; omega,
                fun x => ?_⟩
              have hev := nc2EvalGates_lookup_at_valid x gs hvalid hw
              rw [hev, hg]
              simp only [↓reduceIte, AltTree.eval, NC2Gate.eval]
              rw [ihl.2.2 x, ihr.2.2 x]
              cases lookup (nc2EvalGates x gs []) l <;> cases lookup (nc2EvalGates x gs []) r <;> rfl
          | false =>
              refine ⟨by simp [AltTree.valid, ihl.1, ihr.1],
                by
                  rw [hdep]; simp only [Bool.false_eq_true, ↓reduceIte, AltTree.timeDepth, nc2GateDepth]
                  have := ihl.2.1; have := ihr.2.1; omega,
                fun x => ?_⟩
              have hev := nc2EvalGates_lookup_at_valid x gs hvalid hw
              rw [hev, hg]
              simp only [Bool.false_eq_true, ↓reduceIte, AltTree.eval, NC2Gate.eval]
              rw [ihl.2.2 x, ihr.2.2 x]
              cases lookup (nc2EvalGates x gs []) l <;> cases lookup (nc2EvalGates x gs []) r <;> rfl

/-- Compile any well-formed `NC2Circuit` into an `AltTree` of alternating time depth `≤ C.depth`. -/
def nc2CircuitToAltTree (C : NC2Circuit) : AltTree :=
  unwindNC2WireToAltTree C.gates C.gates.length C.output true

/-- **Logarithmic-Depth Bounded-Fan-In Circuits Lie in `ALOGTIME` (`nc1_circuit_in_alogtime`):**
Every language decided by `O(log n)`-depth bounded fan-in-2 Boolean DAG circuits belongs to
`InAlogtime`. -/
theorem nc1_circuit_in_alogtime {L : Word → Bool} (h : InLogDepthCircuit L) : InAlogtime L := by
  rcases h with ⟨c, d, _, _, C, hwf, hvc, hdep, _, hev⟩
  refine ⟨c, d, fun n => nc2CircuitToAltTree (C n), fun n => ?_, fun n => ?_, fun n x hx => ?_⟩
  · have hsp := unwindNC2WireToAltTree_spec (C n).gates (hwf n).2 (C n).gates.length
      (C n).output true (hwf n).1 (hwf n).1
    dsimp only [AltTree.WellFormed, nc2CircuitToAltTree]
    have hv := hsp.1
    rw [hvc n] at hv
    exact hv
  · have hsp := unwindNC2WireToAltTree_spec (C n).gates (hwf n).2 (C n).gates.length
      (C n).output true (hwf n).1 (hwf n).1
    exact Nat.le_trans hsp.2.1
      (Nat.le_trans (nc2Depths_getD_le_maxDepth (C n).gates (hwf n).1) (hdep n))
  · have hsp := unwindNC2WireToAltTree_spec (C n).gates (hwf n).2 (C n).gates.length
      (C n).output true (hwf n).1 (hwf n).1
    rw [alogtimeAcc_iff_eval]
    dsimp only [nc2CircuitToAltTree]
    rw [hsp.2.2 x]
    have he := hev n x hx
    dsimp only [NC2Circuit.eval] at he
    rw [he]
    cases L x <;> simp

/-- Emit an `AltTree` linearly into an `NC2Gate` DAG buffer, returning the updated buffer and
output wire index. -/
def emitAltTreeGates (buf : List NC2Gate) : AltTree → List NC2Gate × Nat
  | .accept => (buf ++ [.const true], buf.length)
  | .reject => (buf ++ [.const false], buf.length)
  | .readBit idx true => (buf ++ [.input idx], buf.length)
  | .readBit idx false =>
      let buf₁ := buf ++ [.input idx]
      (buf₁ ++ [.notGate buf.length], buf₁.length)
  | .ex l r =>
      let (buf₁, wl) := emitAltTreeGates buf l
      let (buf₂, wr) := emitAltTreeGates buf₁ r
      (buf₂ ++ [.orGate wl wr], buf₂.length)
  | .all l r =>
      let (buf₁, wl) := emitAltTreeGates buf l
      let (buf₂, wr) := emitAltTreeGates buf₁ r
      (buf₂ ++ [.andGate wl wr], buf₂.length)

/-- Appending a single valid gate to a valid `NC2Gate` buffer preserves `nc2GatesValid`. -/
theorem nc2GatesValid_append_one {vc : Nat} (buf : List NC2Gate) (g : NC2Gate)
    (hvb : nc2GatesValid vc buf) (hvg : g.valid vc buf.length = true) :
    nc2GatesValid vc (buf ++ [g]) := by
  intro ⟨i, hi⟩
  have hi' : i < buf.length + 1 := by simpa only [List.length_append, List.length_singleton] using hi
  if hlt : i < buf.length then
    simp only [List.getElem_append_left hlt]; exact hvb ⟨i, hlt⟩
  else
    have heq : i = buf.length := by omega
    subst heq
    simp only [List.getElem_append_right (Nat.le_refl _), Nat.sub_self, List.getElem_singleton]
    exact hvg

/-- Structural, semantic, size, and depth specification of `emitAltTreeGates`. -/
theorem emitAltTreeGates_spec (vc : Nat) :
    ∀ (T : AltTree) (buf : List NC2Gate),
      nc2GatesValid vc buf → T.valid vc = true →
      let res := emitAltTreeGates buf T
      (∃ sfx, res.1 = buf ++ sfx) ∧
      res.1.length ≤ buf.length + 2 * T.treeSize ∧
      (buf.length ≤ res.2 ∧ res.2 < res.1.length) ∧
      nc2GatesValid vc res.1 ∧
      (∀ w, buf.length ≤ w → w < res.1.length → (nc2Depths res.1).getD w 0 ≤ T.timeDepth) ∧
      (∀ x : Word, lookup (nc2EvalGates x res.1 []) res.2 = T.eval x) := by
  intro T
  induction T with
  | accept =>
      intro buf hvb _
      refine ⟨⟨[.const true], rfl⟩, by simp [emitAltTreeGates, AltTree.treeSize],
        ⟨Nat.le_refl _, by simp [emitAltTreeGates]⟩,
        nc2GatesValid_append_one buf (.const true) hvb rfl, ?_, ?_⟩
      · intro w hw1 hw2
        simp only [emitAltTreeGates, List.length_append, List.length_singleton] at hw2
        have heq : w = buf.length := by omega
        subst heq; dsimp only [emitAltTreeGates]; rw [nc2Depths_getD_last]; exact Nat.le_refl 0
      · intro x; dsimp only [emitAltTreeGates, AltTree.eval]; rw [nc2EvalGates_lookup_last]; rfl
  | reject =>
      intro buf hvb _
      refine ⟨⟨[.const false], rfl⟩, by simp [emitAltTreeGates, AltTree.treeSize],
        ⟨Nat.le_refl _, by simp [emitAltTreeGates]⟩,
        nc2GatesValid_append_one buf (.const false) hvb rfl, ?_, ?_⟩
      · intro w hw1 hw2
        simp only [emitAltTreeGates, List.length_append, List.length_singleton] at hw2
        have heq : w = buf.length := by omega
        subst heq; dsimp only [emitAltTreeGates]; rw [nc2Depths_getD_last]; exact Nat.le_refl 0
      · intro x; dsimp only [emitAltTreeGates, AltTree.eval]; rw [nc2EvalGates_lookup_last]; rfl
  | readBit idx expected =>
      intro buf hvb hvT
      simp only [AltTree.valid, decide_eq_true_eq] at hvT
      cases expected with
      | true =>
          refine ⟨⟨[.input idx], rfl⟩, by simp [emitAltTreeGates, AltTree.treeSize],
            ⟨Nat.le_refl _, by simp [emitAltTreeGates]⟩,
            nc2GatesValid_append_one buf (.input idx) hvb
              (by simp [NC2Gate.valid, hvT]), ?_, ?_⟩
          · intro w hw1 hw2
            simp only [emitAltTreeGates, List.length_append, List.length_singleton] at hw2
            have heq : w = buf.length := by omega
            subst heq; dsimp only [emitAltTreeGates]; rw [nc2Depths_getD_last]; exact Nat.le_refl 0
          · intro x
            dsimp only [emitAltTreeGates, AltTree.eval]
            rw [nc2EvalGates_lookup_last]
            dsimp only [NC2Gate.eval]
            cases lookup x idx <;> rfl
      | false =>
          let buf₁ := buf ++ [.input idx]
          have hvb1 : nc2GatesValid vc buf₁ :=
            nc2GatesValid_append_one buf (.input idx) hvb (by simp [NC2Gate.valid, hvT])
          have hvb2 : nc2GatesValid vc (buf₁ ++ [.notGate buf.length]) :=
            nc2GatesValid_append_one buf₁ (.notGate buf.length) hvb1
              (by simp [buf₁, NC2Gate.valid])
          refine ⟨⟨[.input idx, .notGate buf.length], by simp [emitAltTreeGates, List.append_assoc]⟩,
            by simp [emitAltTreeGates, AltTree.treeSize],
            ⟨by simp [emitAltTreeGates], by simp [emitAltTreeGates]⟩, hvb2, ?_, ?_⟩
          · intro w hw1 hw2
            simp only [emitAltTreeGates, List.length_append, List.length_singleton] at hw2
            if heq : w = buf.length then
              subst heq
              dsimp only [emitAltTreeGates]
              rw [nc2Depths_getD_mono buf₁ [.notGate buf.length] (by simp [buf₁]),
                nc2Depths_getD_last]
              exact Nat.le_refl 0
            else
              have heq2 : w = buf₁.length := by simp [buf₁]; omega
              rw [heq2]
              dsimp only [emitAltTreeGates]
              rw [nc2Depths_getD_last]
              dsimp only [nc2GateDepth, buf₁]
              rw [nc2Depths_getD_last]
              exact Nat.le_refl 0
          · intro x
            dsimp only [emitAltTreeGates, AltTree.eval]
            rw [nc2EvalGates_lookup_last]
            dsimp only [NC2Gate.eval]
            rw [nc2EvalGates_lookup_last]
            dsimp only [NC2Gate.eval]
            cases lookup x idx <;> rfl
  | ex l r ihl ihr =>
      intro buf hvb hvT
      simp only [AltTree.valid, Bool.and_eq_true] at hvT
      have spL := ihl buf hvb hvT.1
      have spR := ihr (emitAltTreeGates buf l).1 spL.2.2.2.1 hvT.2
      generalize hL : emitAltTreeGates buf l = resL at spL spR
      generalize hR : emitAltTreeGates resL.1 r = resR at spR
      rcases spL with ⟨⟨sfxL, hbufL⟩, hlenL, ⟨hgeL, hwL⟩, hvalL, hdepL, hevL⟩
      rcases spR with ⟨⟨sfxR, hbufR⟩, hlenR, ⟨hgeR, hwR⟩, hvalR, hdepR, hevR⟩
      have hbufL_le : buf.length ≤ resL.1.length := by rw [hbufL, List.length_append]; omega
      have hbufR_le : resL.1.length ≤ resR.1.length := by rw [hbufR, List.length_append]; omega
      have hwL_R : resL.2 < resR.1.length := Nat.lt_of_lt_of_le hwL hbufR_le
      have hres : emitAltTreeGates buf (.ex l r) = (resR.1 ++ [.orGate resL.2 resR.2], resR.1.length) := by
        dsimp only [emitAltTreeGates]; rw [hL, hR]
      rw [hres]
      refine ⟨⟨sfxL ++ sfxR ++ [.orGate resL.2 resR.2], by
          dsimp only; rw [hbufR, hbufL]; simp only [List.append_assoc]⟩,
        by
          dsimp only [AltTree.treeSize]
          rw [List.length_append, List.length_singleton]; omega,
        ⟨by omega, by rw [List.length_append, List.length_singleton]; omega⟩,
        nc2GatesValid_append_one resR.1 (.orGate resL.2 resR.2) hvalR
          (by simp [NC2Gate.valid, hwL_R, hwR]), ?_, ?_⟩
      · intro w hw1 hw2
        rw [List.length_append, List.length_singleton] at hw2
        if hlt : w < resR.1.length then
          rw [nc2Depths_getD_mono resR.1 [.orGate resL.2 resR.2] hlt]
          if hltL : w < resL.1.length then
            rw [hbufR, nc2Depths_getD_mono resL.1 sfxR hltL]
            have := hdepL w hw1 hltL
            dsimp only [AltTree.timeDepth]; omega
          else
            have := hdepR w (by omega) hlt
            dsimp only [AltTree.timeDepth]; omega
        else
          have heq : w = resR.1.length := by omega
          subst heq
          rw [nc2Depths_getD_last]
          dsimp only [nc2GateDepth, AltTree.timeDepth]
          have hdL : (nc2Depths resR.1).getD resL.2 0 ≤ l.timeDepth := by
            rw [hbufR, nc2Depths_getD_mono resL.1 sfxR hwL]
            exact hdepL resL.2 hgeL hwL
          have hdR : (nc2Depths resR.1).getD resR.2 0 ≤ r.timeDepth :=
            hdepR resR.2 hgeR hwR
          omega
      · intro x
        dsimp only [AltTree.eval]
        rw [nc2EvalGates_lookup_last]
        dsimp only [NC2Gate.eval]
        rw [hbufR, nc2EvalGates_lookup_mono x resL.1 sfxR hwL, ← hbufR, hevL x, hevR x]
  | all l r ihl ihr =>
      intro buf hvb hvT
      simp only [AltTree.valid, Bool.and_eq_true] at hvT
      have spL := ihl buf hvb hvT.1
      have spR := ihr (emitAltTreeGates buf l).1 spL.2.2.2.1 hvT.2
      generalize hL : emitAltTreeGates buf l = resL at spL spR
      generalize hR : emitAltTreeGates resL.1 r = resR at spR
      rcases spL with ⟨⟨sfxL, hbufL⟩, hlenL, ⟨hgeL, hwL⟩, hvalL, hdepL, hevL⟩
      rcases spR with ⟨⟨sfxR, hbufR⟩, hlenR, ⟨hgeR, hwR⟩, hvalR, hdepR, hevR⟩
      have hbufL_le : buf.length ≤ resL.1.length := by rw [hbufL, List.length_append]; omega
      have hbufR_le : resL.1.length ≤ resR.1.length := by rw [hbufR, List.length_append]; omega
      have hwL_R : resL.2 < resR.1.length := Nat.lt_of_lt_of_le hwL hbufR_le
      have hres : emitAltTreeGates buf (.all l r) = (resR.1 ++ [.andGate resL.2 resR.2], resR.1.length) := by
        dsimp only [emitAltTreeGates]; rw [hL, hR]
      rw [hres]
      refine ⟨⟨sfxL ++ sfxR ++ [.andGate resL.2 resR.2], by
          dsimp only; rw [hbufR, hbufL]; simp only [List.append_assoc]⟩,
        by
          dsimp only [AltTree.treeSize]
          rw [List.length_append, List.length_singleton]; omega,
        ⟨by omega, by rw [List.length_append, List.length_singleton]; omega⟩,
        nc2GatesValid_append_one resR.1 (.andGate resL.2 resR.2) hvalR
          (by simp [NC2Gate.valid, hwL_R, hwR]), ?_, ?_⟩
      · intro w hw1 hw2
        rw [List.length_append, List.length_singleton] at hw2
        if hlt : w < resR.1.length then
          rw [nc2Depths_getD_mono resR.1 [.andGate resL.2 resR.2] hlt]
          if hltL : w < resL.1.length then
            rw [hbufR, nc2Depths_getD_mono resL.1 sfxR hltL]
            have := hdepL w hw1 hltL
            dsimp only [AltTree.timeDepth]; omega
          else
            have := hdepR w (by omega) hlt
            dsimp only [AltTree.timeDepth]; omega
        else
          have heq : w = resR.1.length := by omega
          subst heq
          rw [nc2Depths_getD_last]
          dsimp only [nc2GateDepth, AltTree.timeDepth]
          have hdL : (nc2Depths resR.1).getD resL.2 0 ≤ l.timeDepth := by
            rw [hbufR, nc2Depths_getD_mono resL.1 sfxR hwL]
            exact hdepL resL.2 hgeL hwL
          have hdR : (nc2Depths resR.1).getD resR.2 0 ≤ r.timeDepth :=
            hdepR resR.2 hgeR hwR
          omega
      · intro x
        dsimp only [AltTree.eval]
        rw [nc2EvalGates_lookup_last]
        dsimp only [NC2Gate.eval]
        rw [hbufR, nc2EvalGates_lookup_mono x resL.1 sfxR hwL, ← hbufR, hevL x, hevR x]

/-- Compile an `AltTree` over `n` inputs into a well-formed `NC2Circuit` of depth `≤ T.timeDepth`. -/
def altTreeToNC2Circuit (n : Nat) (T : AltTree) : NC2Circuit :=
  let res := emitAltTreeGates [] T
  { varCount := n, gates := res.1, output := res.2 }

/-- **Exact Equivalence Between `O(log n)`-Depth Fan-In-2 Circuits and `ALOGTIME`
(`inLogDepthCircuit_iff_inAlogtime`):**
Every language in `InAlogtime` is decided by an `O(log n)`-depth polynomial-size `NC2Circuit`,
and conversely. -/
theorem inLogDepthCircuit_iff_inAlogtime (L : Word → Bool) :
    InLogDepthCircuit L ↔ InAlogtime L := by
  constructor
  · exact nc1_circuit_in_alogtime
  · rintro ⟨c, d, T, hwf, hdep, hacc⟩
    refine ⟨c, d, 2 ^ (d + 2), c, fun n => altTreeToNC2Circuit n (T n),
      fun n => ?_, fun _ => rfl, fun n => ?_, fun n => ?_, fun n x hx => ?_⟩
    · have sp := emitAltTreeGates_spec n (T n) [] (fun i => absurd i.isLt (Nat.not_lt_zero _)) (hwf n)
      exact ⟨sp.2.2.1.2, sp.2.2.2.1⟩
    · have sp := emitAltTreeGates_spec n (T n) [] (fun i => absurd i.isLt (Nat.not_lt_zero _)) (hwf n)
      dsimp only [altTreeToNC2Circuit, NC2Circuit.depth]
      exact Nat.le_trans
        (PNP.VLVNLSecondOrder.nc2MaxDepth_le_of_bound _ (T n).timeDepth fun w hw =>
          sp.2.2.2.2.1 w (Nat.zero_le _) hw)
        (hdep n)
    · have sp := emitAltTreeGates_spec n (T n) [] (fun i => absurd i.isLt (Nat.not_lt_zero _)) (hwf n)
      have htree := (T n).treeSize_le_two_pow_timeDepth
      have hpow : 2 ^ ((T n).timeDepth + 1) ≤ 2 ^ (c * Nat.log2 (n + 2) + (d + 1)) :=
        Nat.pow_le_pow_right (by omega) (by have := hdep n; omega)
      have hlin := two_pow_log_linear_le c (d + 1) n
      have h2 : 2 * 2 ^ (d + 1) = 2 ^ (d + 2) := by rw [Nat.pow_succ 2 (d + 1), Nat.mul_comm]
      have hlen : (emitAltTreeGates [] (T n)).1.length ≤ 2 * (T n).treeSize := by
        simpa using sp.2.1
      calc (altTreeToNC2Circuit n (T n)).gates.length
          ≤ 2 * (T n).treeSize := hlen
        _ ≤ 2 * 2 ^ ((T n).timeDepth + 1) := by omega
        _ ≤ 2 * 2 ^ (c * Nat.log2 (n + 2) + (d + 1)) := Nat.mul_le_mul_left 2 hpow
        _ ≤ 2 * (2 ^ (d + 1) * (n + 2) ^ c) := Nat.mul_le_mul_left 2 hlin
        _ = 2 ^ (d + 2) * (n + 2) ^ c := by rw [← Nat.mul_assoc, h2]
    · have sp := emitAltTreeGates_spec n (T n) [] (fun i => absurd i.isLt (Nat.not_lt_zero _)) (hwf n)
      dsimp only [altTreeToNC2Circuit, NC2Circuit.eval]
      rw [sp.2.2.2.2.2 x]
      have hiff := (alogtimeAcc_iff_eval (T n) x).symm.trans (hacc n x hx)
      cases ht : (T n).eval x <;> cases hl : L x <;> simp_all

end PNP.AlogtimeAndBFVP
