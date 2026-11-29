/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BoundedArithHierarchyCore
import PNP.TFNPSubclassesCore

/-!
# Colored Polynomial Local Search (`CPLS`), Syntactic Reductions, & `T²₂` / `S³₂` / `S²₂` Totality

This module is Part 1 of the Krajíček–Skelley–Thapen (*JSL* 72(2):649–672, 2007) Colored
Polynomial Local Search (`CPLS`) and `T¹₂(α) / S²₂(α) ⊊ T²₂(α)` bounded-arithmetic suite
(`PNP.ColoredPLSAndT22Core` → `PNP.T22WitnessingCPLS` → `PNP.RelativizedT12VsT22Separation`),
built cleanly in the style of `cslib-frontier` (`Computability/Complexity/Classes/TFNP/*`) and
extending `PNP.BoundedArithHierarchyCore` and `PNP.TFNPSubclassesCore`:

1. **Section 1 — Exact KST (2007) / Skelley–Thapen (2011) `CPLS`, Choice-Free Totality, & Unlevelled
   Equivalence:**
   - Defines abstract `CPLSInstance` over `[0, a] × [0, b] × [0, c]` with edge function
     `f : Nat → Nat → Nat` (`≤ b`), bottom coloring `u : Nat → Nat` (`≤ c`), and color predicate
     `G : Nat → Nat → Nat → Bool`, together with the three KST/Skelley–Thapen violation clauses
     (`rootColored`, `colorDrop`, `bottomUncolored`) and choice-free constructive totality
     `cpls_total`.
   - Defines pure Cobham `PV₁` syntactic instances `PV1CPLSInstance ctx` (feasibility-capped via
     `minTerm`), `PV1SearchProblem` packaging (`toSearchProblem`, `toSearchProblem_isSolution_iff`),
     and physical clocked `BinaryMachine` compilation (`compiles_to_bm`).
   - Also formalizes KST (2007) Definition 2 unlevelled `PV1UnlevelledCPLS ctx` on `[0, N]` and
     constructs the exact `PV₁` many-one reduction `unlevelledCpls_reduces_to_cpls`.
2. **Section 2 — Syntactic Reductions (`PLS ≤_m CPLS`, `LogLevelCPLS ∈ FP`, `LogColorCPLS ≤_m PLS`):**
   - Proves `pls_reduces_to_cpls`: every `PV1PLSInstance` many-one reduces (`ManyOneReduces`) to a
     1-color (`c = 0`) `PV1CPLSInstance`.
   - Proves `logLevelCpls_in_fp`: restricting levels to `a = |A|` (`LogLevelCPLS`) collapses the
     search problem into `FP` (solved by an explicit pure `PV₁` function compiling to
     `BMPolyTimeFn`).
   - Proves `logColorCpls_reduces_to_pls`: restricting colors to `c = |C|` (`LogColorCPLS`) many-one
     reduces to `PLS`, matching the classic logarithmic-parameter collapse of KST (2007) and
     Kołodziejczyk–Thapen (2021).
3. **Section 3 — Syntactic Bounded-Arithmetic Totality (`T²₂ ⊢ CPLS`, `S³₂ ⊢ CPLS`, and the Exact
   `S²₂` vs `T²₂` Boundary):**
   - Encodes `PV1CPLSInstance.totalityBussForm` as a `Σ₁ᵇ` `BussForm` matching semantic solutions.
   - Proves **`t22_proves_cpls`** (`Ti2Proof 2 [] [I.totalityBussForm]`, via linear `Σ₂ᵇ-IND`) and
     **`s32_proves_cpls`** (`Si2Proof 3 [] [I.totalityBussForm]`, via `ti2_to_si2_succ`).
   - Proves **`t12_proves_logColorCpls`** (`Ti2Proof 1`) and **`s22_proves_logColorCpls`**
     (`Si2Proof 2`), explicitly illuminating the `S²₂` vs `T²₂` boundary (by Buss 1990,
     `∀Σ₁ᵇ(S²₂) = ∀Σ₁ᵇ(T¹₂) = PLS`, so `S²₂` proves `LogColorCPLS` while full `CPLS` requires `T²₂`).

## References

- J. Krajíček, A. Skelley, and N. Thapen, *NP search problems in low fragments of bounded
  arithmetic*, Journal of Symbolic Logic 72(2), 649–672 (2007).
- P. Pudlák, *On reducibility and symmetry of disjoint NP pairs*, TCS 295, 323–339 (2003);
  *Consistency and games — in search of new combinatorial principles*, Logic Colloquium (2004).
- A. Skelley and N. Thapen, *The provably total search problems of bounded arithmetic*,
  Proc. London Math. Soc. 103(1), 106–138 (2011).
- S. R. Buss and A. S. Johnson, *Propositional Proofs and Reductions between NP Search Problems*,
  Annals of Pure and Applied Logic 163(9), 1163–1182 (2012).
- `cslib-frontier` (`Computability/Complexity/Classes/TFNP/*`) TFNP formalization conventions.
-/

set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.ColoredPLSAndT22Core

open PNP.PV1BoundedArithmetic
open PNP.BussS12Witnessing hiding evalTermPure pairNat fstNat sndNat fstNat_pairNat sndNat_pairNat
open PNP.BoundedArithmeticCollapseCore
open PNP.BoundedArithHierarchyCore
open PNP.KPTStudentTeacherAndT12PLS hiding succTerm predTerm bitLenTerm
  evalTerm_succTerm evalTerm_predTerm evalTerm_bitLenTerm
open PNP.TFNPBoundedArithLattice hiding evalTermPure_succTerm evalTermPure_predTerm
open PNP.HeytingFPBinaryBridge
open PNP.HeytingRefutationLattice

/-! ## Section 1: Abstract `CPLS`, Choice-Free Totality, `PV₁` Syntax, & Unlevelled Equivalence -/

/-- Abstract Krajíček–Skelley–Thapen (2007) / Skelley–Thapen (2011) Colored Polynomial Local Search
(`CPLS`) instance over inclusive grid `[0, a] × [0, b]` and color set `[0, c]`:
- `step i x` maps node `(i, x)` to node `(i + 1, step i x)` (expected `≤ b` when `i < a`),
- `botCol x` assigns a bottom-level color (`≤ c`) to node `(a, x)`,
- `hasColor i x y` tests whether node `(i, x)` carries color `y`. -/
structure CPLSInstance where
  -- Maximum level index `a` (levels are `0, 1, ..., a`).
  a : Nat
  -- Maximum node index `b` per level (nodes are `0, 1, ..., b`).
  b : Nat
  -- Maximum color index `c` (colors are `0, 1, ..., c`).
  c : Nat
  -- Downward pointer `f(i, x)` from level `i` to level `i + 1`.
  step : Nat → Nat → Nat
  -- Bottom-level color assignment `u(x)` at level `a`.
  botCol : Nat → Nat
  -- Color membership relation `G(i, x, y)`.
  hasColor : Nat → Nat → Nat → Bool
  -- Range preservation of `step`: `step i x ≤ b`.
  step_le : ∀ i x, x ≤ b → step i x ≤ b
  -- Range preservation of `botCol`: `botCol x ≤ c`.
  botCol_le : ∀ x, x ≤ b → botCol x ≤ c

/-- The three canonical `CPLS` violation clauses (KST 2007 / Skelley–Thapen 2011):
1. `rootColored y`: root `(0, 0)` carries color `y ≤ c`.
2. `colorDrop i x y`: `i + 1 ≤ a`, `x ≤ b`, `y ≤ c`, `(i + 1, f(i, x))` has color `y`, yet
   `(i, x)` lacks color `y`.
3. `bottomUncolored x`: bottom node `(a, x)` (`x ≤ b`) lacks its assigned color `u(x)`. -/
inductive CPLSSolution (I : CPLSInstance) where
  | rootColored (y : Nat) (hy : y ≤ I.c) (hcol : I.hasColor 0 0 y = true)
  | colorDrop (i x y : Nat) (hi : i + 1 ≤ I.a) (hx : x ≤ I.b) (hy : y ≤ I.c)
      (hnext : I.hasColor (i + 1) (I.step i x) y = true) (hcur : I.hasColor i x y = false)
  | bottomUncolored (x : Nat) (hx : x ≤ I.b) (hbot : I.hasColor I.a x (I.botCol x) = false)

/-- Deterministic forward walk from root `(0, 0)` along `I.step`: `walk 0 = 0`,
`walk (i + 1) = step i (walk i)`. -/
def CPLSInstance.walk (I : CPLSInstance) : Nat → Nat
  | 0 => 0
  | i + 1 => I.step i (I.walk i)

/-- Every node on `I.walk` stays within `[0, I.b]`. -/
theorem CPLSInstance.walk_le (I : CPLSInstance) : ∀ i : Nat, I.walk i ≤ I.b
  | 0 => Nat.zero_le I.b
  | i + 1 => I.step_le i (I.walk i) (I.walk_le i)

/-- Constructive backward color-drop search along `I.walk`: given `k ≤ I.a` and color `y ≤ I.c`
present at `(k, walk k)`, finds either a `rootColored` or `colorDrop` violation in `k` steps. -/
def CPLSInstance.backtrackColor (I : CPLSInstance) (y : Nat) (hy : y ≤ I.c) :
    ∀ k : Nat, k ≤ I.a → I.hasColor k (I.walk k) y = true → CPLSSolution I
  | 0, _, h0 => .rootColored y hy h0
  | k + 1, hk, hsucc =>
      match hcur : I.hasColor k (I.walk k) y with
      | false =>
          .colorDrop k (I.walk k) y hk (I.walk_le k) hy hsucc hcur
      | true =>
          I.backtrackColor y hy k (Nat.le_of_succ_le hk) hcur

/-- **Choice-Free Constructive `CPLS` Totality (`cpls_total`, `[propext, Quot.sound]`):**
Every `CPLSInstance` constructively yields a `CPLSSolution` by walking from `(0, 0)` to
`(a, walk a)` and either failing at `u(walk a)` (`bottomUncolored`) or backtracking color
`u(walk a)` to a `colorDrop` or `rootColored` violation. -/
def cpls_total (I : CPLSInstance) : CPLSSolution I :=
  let xEnd := I.walk I.a
  let hxEnd := I.walk_le I.a
  let yEnd := I.botCol xEnd
  let hyEnd := I.botCol_le xEnd hxEnd
  match hbot : I.hasColor I.a xEnd yEnd with
  | false => .bottomUncolored xEnd hxEnd hbot
  | true => I.backtrackColor yEnd hyEnd I.a (Nat.le_refl I.a) hbot

/-! ### Pure `PV₁` Syntactic `CPLS` Instances (`PV1CPLSInstance`) & `PV1SearchProblem` Bridge -/

/-- Pure `PV₁` term for `if c = 0 then e else t`. -/
def iteTerm {b : Bool} {ctx : Nat} (c t e : PV1Term b ctx) : PV1Term b ctx :=
  condTerm c t e

/-- Pure `PV₁` term testing equality `t₁ = t₂` (`1` if equal, `0` otherwise). -/
def eqBTerm {b : Bool} {ctx : Nat} (t₁ t₂ : PV1Term b ctx) : PV1Term b ctx :=
  .app .eqB (vec2 t₁ t₂)

/-- Pure `PV₁` term testing inequality `t₁ ≤ t₂` (`1` if `t₁ ≤ t₂`, `0` otherwise). -/
def leBTerm {b : Bool} {ctx : Nat} (t₁ t₂ : PV1Term b ctx) : PV1Term b ctx :=
  .app .leB (vec2 t₁ t₂)

/-- Pure `PV₁` term testing strict inequality `t₁ < t₂` (`1` if `t₁ + 1 ≤ t₂`, `0` otherwise). -/
def ltBTerm {ctx : Nat} (t₁ t₂ : PV1Term false ctx) : PV1Term false ctx :=
  leBTerm (succTerm t₁) t₂

/-- Local `@[simp]` evaluation of `succTerm` under `KPTStudentTeacherAndT12PLS.evalTermPure`. -/
@[simp] private theorem evalTermPure_succTerm' {ctx : Nat} (ρ : Fin ctx → Nat)
    (t : PV1Term false ctx) :
    evalTermPure ρ (succTerm t) = evalTermPure ρ t + 1 :=
  BoundedArithmeticCollapseCore.evalTermPure_succTerm ρ t

/-- Local `@[simp]` evaluation of `predTerm` under `KPTStudentTeacherAndT12PLS.evalTermPure`. -/
@[simp] private theorem evalTermPure_predTerm' {ctx : Nat} (ρ : Fin ctx → Nat)
    (t : PV1Term false ctx) :
    evalTermPure ρ (predTerm t) = evalTermPure ρ t - 1 :=
  BoundedArithmeticCollapseCore.evalTermPure_predTerm ρ t

/-- Local `@[simp]` evaluation of `bitLenTerm` under `KPTStudentTeacherAndT12PLS.evalTermPure`. -/
@[simp] private theorem evalTermPure_bitLenTerm' {ctx : Nat} (ρ : Fin ctx → Nat)
    (t : PV1Term false ctx) :
    evalTermPure ρ (bitLenTerm t) = bitLen (evalTermPure ρ t) :=
  BussS12Witnessing.evalTermPure_bitLenTerm ρ t

/-- Local `@[simp]` evaluation of `addTerm` under `KPTStudentTeacherAndT12PLS.evalTermPure`. -/
@[simp] private theorem evalTermPure_addTerm' {ctx : Nat} (ρ : Fin ctx → Nat)
    (t₁ t₂ : PV1Term false ctx) :
    evalTermPure ρ (addTerm t₁ t₂) = evalTermPure ρ t₁ + evalTermPure ρ t₂ :=
  BoundedArithmeticCollapseCore.evalTermPure_addTerm ρ t₁ t₂

@[simp] private theorem consEnv_one' {k : Nat} (a b : Nat) (ρ : Fin k → Nat) :
    consEnv a (consEnv b ρ) 1 = b := rfl

@[simp] private theorem consEnv_two' {k : Nat} (a b c : Nat) (ρ : Fin k → Nat) :
    consEnv a (consEnv b (consEnv c ρ)) 2 = c := rfl

private theorem pairNat_le_pairBound {ctx : Nat} (ρ : Fin ctx → Nat)
    {t₁ t₂ : PV1Term false ctx} {a b : Nat}
    (ha : a ≤ evalTermPure ρ t₁) (hb : b ≤ evalTermPure ρ t₂) :
    pairNat a b ≤ evalTermPure ρ (pairBoundTerm t₁ t₂) :=
  pairNat_le_eval_pairBoundTerm defaultOracleFamily ρ t₁ t₂ ha hb

private theorem evalTermPure_app {ctx m : Nat} (ρ : Fin ctx → Nat)
    (f : PV1Func false m) (args : Fin m → PV1Term false ctx) :
    evalTermPure ρ (.app f args) = evalPV1Pure f (fun j => evalTermPure ρ (args j)) := rfl

private theorem evalTermPure_bitNotLenTerm' {ctx : Nat} (ρ : Fin ctx → Nat)
    (c a : PV1Term false ctx) (hle : evalTermPure ρ a ≤ evalTermPure ρ c) :
    evalTermPure ρ (bitNotLenTerm c a) =
      onesWord (bitLen (evalTermPure ρ c)) - evalTermPure ρ a :=
  evalTerm_bitNotLenTerm defaultOracleFamily ρ c a hle

/-- Pure `PV₁` Boolean negation term `if c = 0 then 1 else 0`. -/
def notBTerm {b : Bool} {ctx : Nat} (c : PV1Term b ctx) : PV1Term b ctx :=
  iteTerm c zeroTerm oneTerm

/-- Pure `PV₁` Boolean conjunction term. -/
def andBTerm {b : Bool} {ctx : Nat} (c₁ c₂ : PV1Term b ctx) : PV1Term b ctx :=
  iteTerm c₁ (iteTerm c₂ oneTerm zeroTerm) zeroTerm

/-- Pure `PV₁` Boolean disjunction term. -/
def orBTerm {b : Bool} {ctx : Nat} (c₁ c₂ : PV1Term b ctx) : PV1Term b ctx :=
  iteTerm c₁ oneTerm (iteTerm c₂ oneTerm zeroTerm)

/-- Evaluation of `iteTerm`. -/
@[simp] theorem evalTermPure_iteTerm {ctx : Nat} (ρ : Fin ctx → Nat)
    (c t e : PV1Term false ctx) :
    evalTermPure ρ (iteTerm c t e) =
      if evalTermPure ρ c = 0 then evalTermPure ρ e else evalTermPure ρ t := by
  simp only [iteTerm, condTerm, evalTermPure, evalTerm, evalPV1, vec3, Fin.val_zero, Fin.val_one,
    Fin.val_two, ↓reduceIte, Nat.one_ne_zero, Nat.reduceEqDiff]
  rfl

/-- Evaluation of `eqBTerm`. -/
@[simp] theorem evalTermPure_eqBTerm {ctx : Nat} (ρ : Fin ctx → Nat)
    (t₁ t₂ : PV1Term false ctx) :
    evalTermPure ρ (eqBTerm t₁ t₂) = if evalTermPure ρ t₁ = evalTermPure ρ t₂ then 1 else 0 := by
  simp only [eqBTerm, evalTermPure, evalTerm, evalPV1, vec2, Fin.val_zero, Fin.val_one,
    ↓reduceIte, Nat.one_ne_zero]
  rfl

/-- Evaluation of `leBTerm`. -/
@[simp] theorem evalTermPure_leBTerm {ctx : Nat} (ρ : Fin ctx → Nat)
    (t₁ t₂ : PV1Term false ctx) :
    evalTermPure ρ (leBTerm t₁ t₂) = if evalTermPure ρ t₁ ≤ evalTermPure ρ t₂ then 1 else 0 := by
  simp only [leBTerm, evalTermPure, evalTerm, evalPV1, vec2, Fin.val_zero, Fin.val_one,
    ↓reduceIte, Nat.one_ne_zero]
  rfl

/-- Evaluation of `ltBTerm`. -/
@[simp] theorem evalTermPure_ltBTerm {ctx : Nat} (ρ : Fin ctx → Nat)
    (t₁ t₂ : PV1Term false ctx) :
    evalTermPure ρ (ltBTerm t₁ t₂) = if evalTermPure ρ t₁ < evalTermPure ρ t₂ then 1 else 0 := by
  simp only [ltBTerm, evalTermPure_leBTerm, evalTermPure_succTerm']
  by_cases h : evalTermPure ρ t₁ < evalTermPure ρ t₂
  · simp [h, show evalTermPure ρ t₁ + 1 ≤ evalTermPure ρ t₂ by omega]
  · simp [h, show ¬ (evalTermPure ρ t₁ + 1 ≤ evalTermPure ρ t₂) by omega]

/-- Evaluation of `notBTerm`. -/
@[simp] theorem evalTermPure_notBTerm {ctx : Nat} (ρ : Fin ctx → Nat) (c : PV1Term false ctx) :
    evalTermPure ρ (notBTerm c) = if evalTermPure ρ c = 0 then 1 else 0 := by
  simp only [notBTerm, evalTermPure_iteTerm, evalTermPure_zeroTerm, evalTermPure_oneTerm]

/-- Evaluation of `andBTerm`. -/
@[simp] theorem evalTermPure_andBTerm {ctx : Nat} (ρ : Fin ctx → Nat)
    (c₁ c₂ : PV1Term false ctx) :
    evalTermPure ρ (andBTerm c₁ c₂) =
      if evalTermPure ρ c₁ ≠ 0 ∧ evalTermPure ρ c₂ ≠ 0 then 1 else 0 := by
  simp only [andBTerm, evalTermPure_iteTerm, evalTermPure_zeroTerm, evalTermPure_oneTerm]
  by_cases h1 : evalTermPure ρ c₁ = 0 <;> by_cases h2 : evalTermPure ρ c₂ = 0 <;> simp [h1, h2]

/-- Evaluation of `orBTerm`. -/
@[simp] theorem evalTermPure_orBTerm {ctx : Nat} (ρ : Fin ctx → Nat)
    (c₁ c₂ : PV1Term false ctx) :
    evalTermPure ρ (orBTerm c₁ c₂) =
      if evalTermPure ρ c₁ ≠ 0 ∨ evalTermPure ρ c₂ ≠ 0 then 1 else 0 := by
  simp only [orBTerm, evalTermPure_iteTerm, evalTermPure_zeroTerm, evalTermPure_oneTerm]
  by_cases h1 : evalTermPure ρ c₁ = 0 <;> by_cases h2 : evalTermPure ρ c₂ = 0 <;> simp [h1, h2]

/-- Constant `2` term `s0Term oneTerm` (`= 2`). -/
def twoTerm {b : Bool} {ctx : Nat} : PV1Term b ctx :=
  s0Term oneTerm

/-- Evaluation of `twoTerm`. -/
@[simp] theorem evalTermPure_twoTerm {ctx : Nat} (ρ : Fin ctx → Nat) :
    evalTermPure ρ (twoTerm (b := false)) = 2 := by
  simp [twoTerm]

/-- Pure `PV₁`-encoded Krajíček–Skelley–Thapen `CPLS` instance in parameter context `ctx`.
Variables in `stepRaw` are `(0 = x, 1 = i, tail = ρ)`; in `botColRaw` are `(0 = x, tail = ρ)`;
in `colorPred` are `(0 = y, 1 = x, 2 = i, tail = ρ)`, where color membership holds iff
`colorPred(y, x, i, ρ) = 1`. -/
structure PV1CPLSInstance (ctx : Nat) where
  -- Level bound `a(ρ)` (levels `0 .. a(ρ)`).
  aBound : PV1Term false ctx
  -- Node bound `b(ρ)` per level (nodes `0 .. b(ρ)`).
  bBound : PV1Term false ctx
  -- Color bound `c(ρ)` (colors `0 .. c(ρ)`).
  cBound : PV1Term false ctx
  -- Raw downward pointer `f_raw(x, i, ρ)` (slot `0 = x`, slot `1 = i`), capped via `minTerm`.
  stepRaw : PV1Term false (ctx + 2)
  -- Raw bottom color `u_raw(x, ρ)` (slot `0 = x`), capped via `minTerm`.
  botColRaw : PV1Term false (ctx + 1)
  -- Pure `PV₁` color indicator `G(y, x, i, ρ)` (`= 1` means node `(i, x)` has color `y`).
  colorPred : PV1Term false (ctx + 3)

/-- Feasibility-capped step term `min(stepRaw(x, i, ρ), bBound(ρ))` in context `ctx + 2`. -/
def PV1CPLSInstance.step {ctx : Nat} (I : PV1CPLSInstance ctx) : PV1Term false (ctx + 2) :=
  minTerm I.stepRaw ((I.bBound.rename Fin.succ).rename Fin.succ)

/-- Feasibility-capped bottom color term `min(botColRaw(x, ρ), cBound(ρ))` in context `ctx + 1`. -/
def PV1CPLSInstance.botCol {ctx : Nat} (I : PV1CPLSInstance ctx) : PV1Term false (ctx + 1) :=
  minTerm I.botColRaw (I.cBound.rename Fin.succ)

/-- Evaluate `I.step` at `(i, x, ρ)`. -/
def PV1CPLSInstance.evalStep {ctx : Nat} (I : PV1CPLSInstance ctx)
    (ρ : Fin ctx → Nat) (i x : Nat) : Nat :=
  evalTermPure (consEnv x (consEnv i ρ)) I.step

/-- Evaluate `I.botCol` at `(x, ρ)`. -/
def PV1CPLSInstance.evalBotCol {ctx : Nat} (I : PV1CPLSInstance ctx)
    (ρ : Fin ctx → Nat) (x : Nat) : Nat :=
  evalTermPure (consEnv x ρ) I.botCol

/-- Evaluate `I.colorPred` as a Boolean (`= 1`) at `(i, x, y, ρ)`. -/
def PV1CPLSInstance.evalHasColor {ctx : Nat} (I : PV1CPLSInstance ctx)
    (ρ : Fin ctx → Nat) (i x y : Nat) : Bool :=
  decide (evalTermPure (consEnv y (consEnv x (consEnv i ρ))) I.colorPred = 1)

/-- `evalStep` always lies in `[0, bBound(ρ)]`. -/
theorem PV1CPLSInstance.evalStep_le {ctx : Nat} (I : PV1CPLSInstance ctx)
    (ρ : Fin ctx → Nat) (i x : Nat) :
    I.evalStep ρ i x ≤ evalTermPure ρ I.bBound := by
  simp only [PV1CPLSInstance.evalStep, PV1CPLSInstance.step, evalTermPure_minTerm,
    evalTermPure_weaken]
  exact Nat.min_le_right _ _

/-- `evalBotCol` always lies in `[0, cBound(ρ)]`. -/
theorem PV1CPLSInstance.evalBotCol_le {ctx : Nat} (I : PV1CPLSInstance ctx)
    (ρ : Fin ctx → Nat) (x : Nat) :
    I.evalBotCol ρ x ≤ evalTermPure ρ I.cBound := by
  simp only [PV1CPLSInstance.evalBotCol, PV1CPLSInstance.botCol, evalTermPure_minTerm,
    evalTermPure_weaken]
  exact Nat.min_le_right _ _

/-- Instantiate a syntactic `PV1CPLSInstance` at parameter environment `ρ` as an abstract
`CPLSInstance`. -/
def PV1CPLSInstance.toAbstract {ctx : Nat} (I : PV1CPLSInstance ctx)
    (ρ : Fin ctx → Nat) : CPLSInstance where
  a := evalTermPure ρ I.aBound
  b := evalTermPure ρ I.bBound
  c := evalTermPure ρ I.cBound
  step := I.evalStep ρ
  botCol := I.evalBotCol ρ
  hasColor := I.evalHasColor ρ
  step_le := fun i x _ => I.evalStep_le ρ i x
  botCol_le := fun x _ => I.evalBotCol_le ρ x

/-- Substitute terms `(tI, tX)` into `I.step` inside an arbitrary context `ctx'`, mapping parameter
variables via `paramMap : Fin ctx → PV1Term false ctx'`. -/
def PV1CPLSInstance.stepAt {ctx ctx' : Nat} (I : PV1CPLSInstance ctx)
    (paramMap : Fin ctx → PV1Term false ctx') (tI tX : PV1Term false ctx') :
    PV1Term false ctx' :=
  I.step.subst (Fin.cases tX (Fin.cases tI paramMap))

/-- Substitute term `tX` into `I.botCol` inside an arbitrary context `ctx'`. -/
def PV1CPLSInstance.botColAt {ctx ctx' : Nat} (I : PV1CPLSInstance ctx)
    (paramMap : Fin ctx → PV1Term false ctx') (tX : PV1Term false ctx') :
    PV1Term false ctx' :=
  I.botCol.subst (Fin.cases tX paramMap)

/-- Substitute terms `(tI, tX, tY)` into `I.colorPred` inside an arbitrary context `ctx'`. -/
def PV1CPLSInstance.colorPredAt {ctx ctx' : Nat} (I : PV1CPLSInstance ctx)
    (paramMap : Fin ctx → PV1Term false ctx') (tI tX tY : PV1Term false ctx') :
    PV1Term false ctx' :=
  I.colorPred.subst (Fin.cases tY (Fin.cases tX (Fin.cases tI paramMap)))

/-- Evaluation equation for `I.stepAt`. -/
theorem PV1CPLSInstance.eval_stepAt {ctx ctx' : Nat} (I : PV1CPLSInstance ctx)
    (paramMap : Fin ctx → PV1Term false ctx') (tI tX : PV1Term false ctx')
    (ρ' : Fin ctx' → Nat) :
    evalTermPure ρ' (I.stepAt paramMap tI tX) =
      I.evalStep (fun j => evalTermPure ρ' (paramMap j))
        (evalTermPure ρ' tI) (evalTermPure ρ' tX) := by
  simp only [PV1CPLSInstance.stepAt, PV1CPLSInstance.evalStep, evalTermPure_subst]
  congr 1; funext j; cases j using Fin.cases with
  | zero => rfl
  | succ q => cases q using Fin.cases <;> rfl

/-- Evaluation equation for `I.botColAt`. -/
theorem PV1CPLSInstance.eval_botColAt {ctx ctx' : Nat} (I : PV1CPLSInstance ctx)
    (paramMap : Fin ctx → PV1Term false ctx') (tX : PV1Term false ctx')
    (ρ' : Fin ctx' → Nat) :
    evalTermPure ρ' (I.botColAt paramMap tX) =
      I.evalBotCol (fun j => evalTermPure ρ' (paramMap j)) (evalTermPure ρ' tX) := by
  simp only [PV1CPLSInstance.botColAt, PV1CPLSInstance.evalBotCol, evalTermPure_subst]
  congr 1; funext j; cases j using Fin.cases <;> rfl

/-- Evaluation equation for `I.colorPredAt`. -/
theorem PV1CPLSInstance.eval_colorPredAt {ctx ctx' : Nat} (I : PV1CPLSInstance ctx)
    (paramMap : Fin ctx → PV1Term false ctx') (tI tX tY : PV1Term false ctx')
    (ρ' : Fin ctx' → Nat) :
    evalTermPure ρ' (I.colorPredAt paramMap tI tX tY) =
      evalTermPure
        (consEnv (evalTermPure ρ' tY)
          (consEnv (evalTermPure ρ' tX)
            (consEnv (evalTermPure ρ' tI) (fun j => evalTermPure ρ' (paramMap j)))))
        I.colorPred := by
  simp only [PV1CPLSInstance.colorPredAt, evalTermPure_subst]
  congr 1; funext j; cases j using Fin.cases with
  | zero => rfl
  | succ q =>
      cases q using Fin.cases with
      | zero => rfl
      | succ r => cases r using Fin.cases <;> rfl

/-- Canonical encoded `CPLS` solution payload bound `witBound` for `PV1CPLSInstance`:
encodes `(0, y)` for Type 1, `(1, (i, (x, y)))` for Type 2, and `(2, x)` for Type 3. -/
def PV1CPLSInstance.witBound {ctx : Nat} (I : PV1CPLSInstance ctx) : PV1Term false ctx :=
  pairBoundTerm twoTerm
    (maxTerm I.cBound
      (maxTerm (pairBoundTerm I.aBound (pairBoundTerm I.bBound I.cBound)) I.bBound))

/-- Sharply bounded `PV₁` verifier formula `verForm` (context `ctx + 1`, variable `0 = sol`)
accepting valid encoded Type 1, Type 2, or Type 3 `CPLS` violations. -/
def PV1CPLSInstance.verForm {ctx : Nat} (I : PV1CPLSInstance ctx) : PV1SharpFormula (ctx + 1) :=
  let tag := fstTerm (.var 0)
  let pay := sndTerm (.var 0)
  let pMap : Fin ctx → PV1Term false (ctx + 1) := fun j => .var j.succ
  let aT := I.aBound.rename Fin.succ
  let bT := I.bBound.rename Fin.succ
  let cT := I.cBound.rename Fin.succ
  let t1 : PV1SharpFormula (ctx + 1) :=
    .conj (.eq tag zeroTerm)
      (.conj (.le pay cT) (.eq (I.colorPredAt pMap zeroTerm zeroTerm pay) oneTerm))
  let iT := fstTerm pay
  let xT := fstTerm (sndTerm pay)
  let yT := sndTerm (sndTerm pay)
  let t2 : PV1SharpFormula (ctx + 1) :=
    .conj (.eq tag oneTerm)
      (.conj (.le (succTerm iT) aT)
        (.conj (.le xT bT)
          (.conj (.le yT cT)
            (.conj (.eq (I.colorPredAt pMap (succTerm iT) (I.stepAt pMap iT xT) yT) oneTerm)
              (.neg (.eq (I.colorPredAt pMap iT xT yT) oneTerm))))))
  let t3 : PV1SharpFormula (ctx + 1) :=
    .conj (.eq tag twoTerm)
      (.conj (.le pay bT)
        (.neg (.eq (I.colorPredAt pMap aT pay (I.botColAt pMap pay)) oneTerm)))
  .disj t1 (.disj t2 t3)

/-- Semantic predicate stating that encoded natural number `sol` is a valid `CPLS` solution for
`I` at input `ρ`. -/
def PV1CPLSInstance.IsSolution {ctx : Nat} (I : PV1CPLSInstance ctx)
    (ρ : Fin ctx → Nat) (sol : Nat) : Prop :=
  let tag := fstNat sol
  let pay := sndNat sol
  (tag = 0 ∧ pay ≤ evalTermPure ρ I.cBound ∧ I.evalHasColor ρ 0 0 pay = true) ∨
  (tag = 1 ∧ fstNat pay + 1 ≤ evalTermPure ρ I.aBound ∧
    fstNat (sndNat pay) ≤ evalTermPure ρ I.bBound ∧
    sndNat (sndNat pay) ≤ evalTermPure ρ I.cBound ∧
    I.evalHasColor ρ (fstNat pay + 1) (I.evalStep ρ (fstNat pay) (fstNat (sndNat pay)))
      (sndNat (sndNat pay)) = true ∧
    I.evalHasColor ρ (fstNat pay) (fstNat (sndNat pay)) (sndNat (sndNat pay)) = false) ∨
  (tag = 2 ∧ pay ≤ evalTermPure ρ I.bBound ∧
    I.evalHasColor ρ (evalTermPure ρ I.aBound) pay (I.evalBotCol ρ pay) = false)

/-- Encode an abstract `CPLSSolution (I.toAbstract ρ)` as a canonical `Nat` code. -/
def PV1CPLSInstance.encodeSolution {ctx : Nat} (I : PV1CPLSInstance ctx)
    (ρ : Fin ctx → Nat) : CPLSSolution (I.toAbstract ρ) → Nat
  | .rootColored y _ _ => pairNat 0 y
  | .colorDrop i x y _ _ _ _ _ => pairNat 1 (pairNat i (pairNat x y))
  | .bottomUncolored x _ _ => pairNat 2 x

/-- Helper: `evalSharp` on `I.verForm` matches `I.IsSolution` exactly. -/
theorem PV1CPLSInstance.evalSharp_verForm_iff {ctx : Nat} (I : PV1CPLSInstance ctx)
    (ρ : Fin ctx → Nat) (sol : Nat) :
    evalSharp (consEnv sol ρ) I.verForm = true ↔ I.IsSolution ρ sol := by
  have h1 : (fun j : Fin ctx => consEnv sol ρ j.succ) = ρ := rfl
  simp only [PV1CPLSInstance.verForm, PV1CPLSInstance.IsSolution, evalSharp,
    Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
    decide_eq_false_iff_not, evalTermPure_fstTerm, evalTermPure_sndTerm, evalTermPure_var,
    consEnv_zero, evalTermPure_zeroTerm, evalTermPure_oneTerm, evalTermPure_twoTerm,
    evalTermPure_succTerm', evalTermPure_weaken, I.eval_colorPredAt, I.eval_stepAt,
    I.eval_botColAt, h1, PV1CPLSInstance.evalHasColor]

/-- Every encoded `CPLSSolution` fits within `I.witBound` and satisfies `I.IsSolution`. -/
theorem PV1CPLSInstance.encodeSolution_spec {ctx : Nat} (I : PV1CPLSInstance ctx)
    (ρ : Fin ctx → Nat) (s : CPLSSolution (I.toAbstract ρ)) :
    I.encodeSolution ρ s ≤ evalTermPure ρ I.witBound ∧
    I.IsSolution ρ (I.encodeSolution ρ s) := by
  cases s with
  | rootColored y hy hcol =>
      simp only [PV1CPLSInstance.encodeSolution, PV1CPLSInstance.IsSolution,
        fstNat_pairNat, sndNat_pairNat]
      refine ⟨?_, Or.inl ⟨trivial, hy, hcol⟩⟩
      apply pairNat_le_eval_pairBoundTerm defaultOracleFamily ρ
      · change 0 ≤ evalTermPure ρ twoTerm; rw [evalTermPure_twoTerm]; omega
      · simp only [evalTermPure, evalTerm_maxTerm]
        exact Nat.le_trans hy (Nat.le_max_left _ _)
  | colorDrop i x y hi hx hy hnext hcur =>
      simp only [PV1CPLSInstance.encodeSolution, PV1CPLSInstance.IsSolution,
        fstNat_pairNat, sndNat_pairNat]
      refine ⟨?_, Or.inr (Or.inl ⟨trivial, hi, hx, hy, hnext, hcur⟩)⟩
      apply pairNat_le_eval_pairBoundTerm defaultOracleFamily ρ
      · change 1 ≤ evalTermPure ρ twoTerm; rw [evalTermPure_twoTerm]; omega
      · simp only [evalTermPure, evalTerm_maxTerm]
        apply Nat.le_trans _ (Nat.le_max_right _ _)
        apply Nat.le_trans _ (Nat.le_max_left _ _)
        exact pairNat_le_eval_pairBoundTerm defaultOracleFamily ρ I.aBound
          (pairBoundTerm I.bBound I.cBound) (Nat.le_of_succ_le hi)
          (pairNat_le_eval_pairBoundTerm defaultOracleFamily ρ I.bBound I.cBound hx hy)
  | bottomUncolored x hx hbot =>
      simp only [PV1CPLSInstance.encodeSolution, PV1CPLSInstance.IsSolution,
        fstNat_pairNat, sndNat_pairNat]
      refine ⟨?_, Or.inr (Or.inr ⟨trivial, hx, hbot⟩)⟩
      apply pairNat_le_pairBound ρ
      · rw [evalTermPure_twoTerm]
      · simp only [evalTermPure, evalTerm_maxTerm]
        exact Nat.le_trans hx (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))

/-- Package any `PV1CPLSInstance` as a uniform `PV1SearchProblem` (`TFNP`) with choice-free
totality from `cpls_total`. -/
def PV1CPLSInstance.toSearchProblem {ctx : Nat} (I : PV1CPLSInstance ctx) :
    PV1SearchProblem ctx where
  ver := I.verForm.toFunc
  witBound := I.witBound
  total ρ := by
    let sol := I.encodeSolution ρ (cpls_total (I.toAbstract ρ))
    have hsp := I.encodeSolution_spec ρ (cpls_total (I.toAbstract ρ))
    refine ⟨sol, hsp.1, ?_⟩
    rw [evalPV1_sharpToFunc (consEnv sol ρ) I.verForm]
    rw [(I.evalSharp_verForm_iff ρ sol).mpr hsp.2]
    rfl

/-- Exact characterization of solutions to `I.toSearchProblem`: every `PV1SearchProblem` witness
satisfies `I.IsSolution`. -/
theorem PV1CPLSInstance.toSearchProblem_isSolution_iff {ctx : Nat} (I : PV1CPLSInstance ctx)
    (ρ : Fin ctx → Nat) (sol : Nat) :
    I.toSearchProblem.IsSolution ρ sol ↔
      sol ≤ evalTermPure ρ I.witBound ∧ I.IsSolution ρ sol := by
  simp only [PV1SearchProblem.IsSolution, PV1CPLSInstance.toSearchProblem, evalPV1_sharpToFunc]
  constructor
  · rintro ⟨hle, hv⟩
    refine ⟨hle, (I.evalSharp_verForm_iff ρ sol).mp ?_⟩
    cases h : evalSharp (consEnv sol ρ) I.verForm with
    | true => rfl
    | false => rw [h] at hv; cases hv
  · rintro ⟨hle, hsol⟩
    refine ⟨hle, ?_⟩
    rw [(I.evalSharp_verForm_iff ρ sol).mpr hsol]
    rfl

/-- Physical clocked `BinaryMachine` compilation (`BMPolyTimeFn`) of every syntactic component of
`PV1CPLSInstance`. -/
theorem PV1CPLSInstance.compiles_to_bm {ctx : Nat} (I : PV1CPLSInstance ctx) :
    BMPolyTimeFn (fun w => natToBits (evalTermPure (decodeNatVec w) I.aBound)) ∧
    BMPolyTimeFn (fun w => natToBits (evalTermPure (decodeNatVec w) I.bBound)) ∧
    BMPolyTimeFn (fun w => natToBits (evalTermPure (decodeNatVec w) I.cBound)) ∧
    BMPolyTimeFn (fun w => natToBits (evalTermPure (decodeNatVec w) I.step)) ∧
    BMPolyTimeFn (fun w => natToBits (evalTermPure (decodeNatVec w) I.botCol)) ∧
    BMPolyTimeFn (fun w => natToBits (evalTermPure (decodeNatVec w) I.colorPred)) :=
  ⟨pv1Term_to_bmPolyTimeFn I.aBound, pv1Term_to_bmPolyTimeFn I.bBound,
   pv1Term_to_bmPolyTimeFn I.cBound, pv1Term_to_bmPolyTimeFn I.step,
   pv1Term_to_bmPolyTimeFn I.botCol, pv1Term_to_bmPolyTimeFn I.colorPred⟩

/-! ### KST (2007) Definition 2 Unlevelled `CPLS` & Many-One Equivalence to Levelled `CPLS` -/

/-- Pure `PV₁` unlevelled KST (2007) Definition 2 `CPLS` instance over nodes `[0, nodeBound]`
(source `= nodeBound`, leaves given by `isLeaf = 1`) and colors `[0, colorBound]`. -/
structure PV1UnlevelledCPLS (ctx : Nat) where
  -- Maximum node index `N(ρ)` (also the source node).
  nodeBound : PV1Term false ctx
  -- Maximum color index `C(ρ)`.
  colorBound : PV1Term false ctx
  -- Leaf indicator `isLeaf(k, ρ)` (`= 1` means `k` is a leaf).
  isLeaf : PV1Term false (ctx + 1)
  -- Raw neighbor pointer `nextRaw(k, ρ)` (capped to `≤ nodeBound`).
  nextRaw : PV1Term false (ctx + 1)
  -- Raw leaf color `leafColRaw(k, ρ)` (capped to `≤ colorBound`).
  leafColRaw : PV1Term false (ctx + 1)
  -- Color predicate `hasColor(y, k, ρ)` (`= 1` means node `k` has color `y`).
  hasColor : PV1Term false (ctx + 2)

/-- Feasibility-capped neighbor pointer `min(nextRaw, nodeBound)`. -/
def PV1UnlevelledCPLS.next {ctx : Nat} (U : PV1UnlevelledCPLS ctx) : PV1Term false (ctx + 1) :=
  minTerm U.nextRaw (U.nodeBound.rename Fin.succ)

/-- Feasibility-capped leaf color `min(leafColRaw, colorBound)`. -/
def PV1UnlevelledCPLS.leafCol {ctx : Nat} (U : PV1UnlevelledCPLS ctx) : PV1Term false (ctx + 1) :=
  minTerm U.leafColRaw (U.colorBound.rename Fin.succ)

/-- Evaluate `U.isLeaf` as a `Bool`. -/
def PV1UnlevelledCPLS.evalIsLeaf {ctx : Nat} (U : PV1UnlevelledCPLS ctx)
    (ρ : Fin ctx → Nat) (k : Nat) : Bool :=
  decide (evalTermPure (consEnv k ρ) U.isLeaf = 1)

/-- Evaluate `U.next` at `(k, ρ)`. -/
def PV1UnlevelledCPLS.evalNext {ctx : Nat} (U : PV1UnlevelledCPLS ctx)
    (ρ : Fin ctx → Nat) (k : Nat) : Nat :=
  evalTermPure (consEnv k ρ) U.next

/-- Evaluate `U.leafCol` at `(k, ρ)`. -/
def PV1UnlevelledCPLS.evalLeafCol {ctx : Nat} (U : PV1UnlevelledCPLS ctx)
    (ρ : Fin ctx → Nat) (k : Nat) : Nat :=
  evalTermPure (consEnv k ρ) U.leafCol

/-- Evaluate `U.hasColor` as a `Bool` (`= 1`) at `(k, y, ρ)`. -/
def PV1UnlevelledCPLS.evalHasColor {ctx : Nat} (U : PV1UnlevelledCPLS ctx)
    (ρ : Fin ctx → Nat) (k y : Nat) : Bool :=
  decide (evalTermPure (consEnv y (consEnv k ρ)) U.hasColor = 1)

/-- `evalNext` always lies in `[0, nodeBound(ρ)]`. -/
theorem PV1UnlevelledCPLS.evalNext_le {ctx : Nat} (U : PV1UnlevelledCPLS ctx)
    (ρ : Fin ctx → Nat) (k : Nat) :
    U.evalNext ρ k ≤ evalTermPure ρ U.nodeBound := by
  simp only [PV1UnlevelledCPLS.evalNext, PV1UnlevelledCPLS.next, evalTermPure_minTerm,
    evalTermPure_weaken]
  exact Nat.min_le_right _ _

/-- `evalLeafCol` always lies in `[0, colorBound(ρ)]`. -/
theorem PV1UnlevelledCPLS.evalLeafCol_le {ctx : Nat} (U : PV1UnlevelledCPLS ctx)
    (ρ : Fin ctx → Nat) (k : Nat) :
    U.evalLeafCol ρ k ≤ evalTermPure ρ U.colorBound := by
  simp only [PV1UnlevelledCPLS.evalLeafCol, PV1UnlevelledCPLS.leafCol, evalTermPure_minTerm,
    evalTermPure_weaken]
  exact Nat.min_le_right _ _

/-- The four KST (2007) Definition 2 violation clauses for `PV1UnlevelledCPLS`:
- tag `0`: `k ≤ N`, non-leaf, `next(k) ≥ k` (fails strict descent),
- tag `1`: `(k, y)`, `k ≤ N`, `y ≤ C`, non-leaf, `hasColor(next(k), y) ∧ ¬ hasColor(k, y)`,
- tag `2`: `k ≤ N`, leaf, `¬ hasColor(k, leafCol(k))`,
- tag `3`: `y ≤ C`, `hasColor(N, y)` (source colored). -/
def PV1UnlevelledCPLS.IsSolution {ctx : Nat} (U : PV1UnlevelledCPLS ctx)
    (ρ : Fin ctx → Nat) (sol : Nat) : Prop :=
  let tag := fstNat sol
  let pay := sndNat sol
  let N := evalTermPure ρ U.nodeBound
  let C := evalTermPure ρ U.colorBound
  (tag = 0 ∧ pay ≤ N ∧ U.evalIsLeaf ρ pay = false ∧ pay ≤ U.evalNext ρ pay) ∨
  (tag = 1 ∧ fstNat pay ≤ N ∧ sndNat pay ≤ C ∧ U.evalIsLeaf ρ (fstNat pay) = false ∧
    U.evalHasColor ρ (U.evalNext ρ (fstNat pay)) (sndNat pay) = true ∧
    U.evalHasColor ρ (fstNat pay) (sndNat pay) = false) ∨
  (tag = 2 ∧ pay ≤ N ∧ U.evalIsLeaf ρ pay = true ∧
    U.evalHasColor ρ pay (U.evalLeafCol ρ pay) = false) ∨
  (tag = 3 ∧ pay ≤ C ∧ U.evalHasColor ρ N pay = true)

/-- Helper: pure `PV₁` saturating subtraction `a - b` via two's-complement `bitNotLenTerm` and
`addTerm`: `if b ≤ a then W - ((W - a) + b) else 0` where `W = onesWord(|a|)`. -/
def subTerm {ctx : Nat} (t₁ t₂ : PV1Term false ctx) : PV1Term false ctx :=
  iteTerm (leBTerm t₂ t₁) (bitNotLenTerm t₁ (addTerm (bitNotLenTerm t₁ t₁) t₂)) zeroTerm

/-- Evaluation of `subTerm`. -/
@[simp] theorem evalTermPure_subTerm {ctx : Nat} (ρ : Fin ctx → Nat)
    (t₁ t₂ : PV1Term false ctx) :
    evalTermPure ρ (subTerm t₁ t₂) = evalTermPure ρ t₁ - evalTermPure ρ t₂ := by
  simp only [subTerm, evalTermPure_iteTerm, evalTermPure_leBTerm, evalTermPure_zeroTerm]
  set a := evalTermPure ρ t₁
  set b := evalTermPure ρ t₂
  by_cases hle : b ≤ a
  · simp only [hle, ↓reduceIte, Nat.one_ne_zero]
    have haW : a ≤ onesWord (bitLen a) := by
      have hlt := lt_two_pow_bitLen a; simp only [onesWord]; omega
    have h1 : evalTermPure ρ (bitNotLenTerm t₁ t₁) = onesWord (bitLen a) - a :=
      evalTerm_bitNotLenTerm defaultOracleFamily ρ t₁ t₁ (Nat.le_refl a)
    have h2 : evalTermPure ρ (addTerm (bitNotLenTerm t₁ t₁) t₂) = (onesWord (bitLen a) - a) + b := by
      rw [evalTermPure_addTerm', h1]
    have harg : (fun j : Fin 2 =>
        evalTermPure ρ (vec2 t₁ (addTerm (bitNotLenTerm t₁ t₁) t₂) j)) =
        vec2 a ((onesWord (bitLen a) - a) + b) := by
      funext j; fin_cases j
      · rfl
      · exact h2
    have h3 : evalTermPure ρ (bitNotLenTerm t₁ (addTerm (bitNotLenTerm t₁ t₁) t₂)) =
        onesWord (bitLen a) - ((onesWord (bitLen a) - a) + b) := by
      change evalPV1 defaultOracleFamily bitNotLenPV1
        (fun j => evalTermPure ρ (vec2 t₁ (addTerm (bitNotLenTerm t₁ t₁) t₂) j)) = _
      rw [harg]
      exact evalPV1_bitNotLenPV1 defaultOracleFamily a ((onesWord (bitLen a) - a) + b) (by omega)
    rw [h3]; omega
  · simp only [hle, ↓reduceIte]; omega

/-- Constant `3` term `s1Term oneTerm` (`= 3`). -/
def threeTerm {b : Bool} {ctx : Nat} : PV1Term b ctx :=
  s1Term oneTerm

/-- Evaluation of `threeTerm`. -/
@[simp] theorem evalTermPure_threeTerm {ctx : Nat} (ρ : Fin ctx → Nat) :
    evalTermPure ρ (threeTerm (b := false)) = 3 := by
  simp [threeTerm]

/-- Polynomial witness bound for `PV1UnlevelledCPLS`. -/
def PV1UnlevelledCPLS.witBound {ctx : Nat} (U : PV1UnlevelledCPLS ctx) : PV1Term false ctx :=
  pairBoundTerm threeTerm
    (maxTerm U.nodeBound (maxTerm (pairBoundTerm U.nodeBound U.colorBound) U.colorBound))

/-- Helper: substitute a term `tK` into `U.isLeaf` inside context `ctx'`. -/
def PV1UnlevelledCPLS.isLeafAt {ctx ctx' : Nat} (U : PV1UnlevelledCPLS ctx)
    (pMap : Fin ctx → PV1Term false ctx') (tK : PV1Term false ctx') : PV1Term false ctx' :=
  U.isLeaf.subst (Fin.cases tK pMap)

/-- Helper: substitute a term `tK` into `U.next` inside context `ctx'`. -/
def PV1UnlevelledCPLS.nextAt {ctx ctx' : Nat} (U : PV1UnlevelledCPLS ctx)
    (pMap : Fin ctx → PV1Term false ctx') (tK : PV1Term false ctx') : PV1Term false ctx' :=
  U.next.subst (Fin.cases tK pMap)

/-- Helper: substitute a term `tK` into `U.leafCol` inside context `ctx'`. -/
def PV1UnlevelledCPLS.leafColAt {ctx ctx' : Nat} (U : PV1UnlevelledCPLS ctx)
    (pMap : Fin ctx → PV1Term false ctx') (tK : PV1Term false ctx') : PV1Term false ctx' :=
  U.leafCol.subst (Fin.cases tK pMap)

/-- Helper: substitute `(tK, tY)` into `U.hasColor` inside context `ctx'`. -/
def PV1UnlevelledCPLS.hasColorAt {ctx ctx' : Nat} (U : PV1UnlevelledCPLS ctx)
    (pMap : Fin ctx → PV1Term false ctx') (tK tY : PV1Term false ctx') : PV1Term false ctx' :=
  U.hasColor.subst (Fin.cases tY (Fin.cases tK pMap))

/-- Evaluation of `U.isLeafAt`. -/
theorem PV1UnlevelledCPLS.eval_isLeafAt {ctx ctx' : Nat} (U : PV1UnlevelledCPLS ctx)
    (pMap : Fin ctx → PV1Term false ctx') (tK : PV1Term false ctx') (ρ' : Fin ctx' → Nat) :
    evalTermPure ρ' (U.isLeafAt pMap tK) =
      evalTermPure (consEnv (evalTermPure ρ' tK) (fun j => evalTermPure ρ' (pMap j))) U.isLeaf := by
  simp only [PV1UnlevelledCPLS.isLeafAt, evalTermPure_subst]
  congr 1; funext j; cases j using Fin.cases <;> rfl

/-- Evaluation of `U.nextAt`. -/
theorem PV1UnlevelledCPLS.eval_nextAt {ctx ctx' : Nat} (U : PV1UnlevelledCPLS ctx)
    (pMap : Fin ctx → PV1Term false ctx') (tK : PV1Term false ctx') (ρ' : Fin ctx' → Nat) :
    evalTermPure ρ' (U.nextAt pMap tK) =
      U.evalNext (fun j => evalTermPure ρ' (pMap j)) (evalTermPure ρ' tK) := by
  simp only [PV1UnlevelledCPLS.nextAt, PV1UnlevelledCPLS.evalNext, evalTermPure_subst]
  congr 1; funext j; cases j using Fin.cases <;> rfl

/-- Evaluation of `U.leafColAt`. -/
theorem PV1UnlevelledCPLS.eval_leafColAt {ctx ctx' : Nat} (U : PV1UnlevelledCPLS ctx)
    (pMap : Fin ctx → PV1Term false ctx') (tK : PV1Term false ctx') (ρ' : Fin ctx' → Nat) :
    evalTermPure ρ' (U.leafColAt pMap tK) =
      U.evalLeafCol (fun j => evalTermPure ρ' (pMap j)) (evalTermPure ρ' tK) := by
  simp only [PV1UnlevelledCPLS.leafColAt, PV1UnlevelledCPLS.evalLeafCol, evalTermPure_subst]
  congr 1; funext j; cases j using Fin.cases <;> rfl

/-- Evaluation of `U.hasColorAt`. -/
theorem PV1UnlevelledCPLS.eval_hasColorAt {ctx ctx' : Nat} (U : PV1UnlevelledCPLS ctx)
    (pMap : Fin ctx → PV1Term false ctx') (tK tY : PV1Term false ctx') (ρ' : Fin ctx' → Nat) :
    evalTermPure ρ' (U.hasColorAt pMap tK tY) =
      evalTermPure
        (consEnv (evalTermPure ρ' tY)
          (consEnv (evalTermPure ρ' tK) (fun j => evalTermPure ρ' (pMap j)))) U.hasColor := by
  simp only [PV1UnlevelledCPLS.hasColorAt, evalTermPure_subst]
  congr 1; funext j; cases j using Fin.cases with
  | zero => rfl
  | succ q => cases q using Fin.cases <;> rfl

/-- Sharply bounded verifier for `PV1UnlevelledCPLS`. -/
def PV1UnlevelledCPLS.verForm {ctx : Nat} (U : PV1UnlevelledCPLS ctx) :
    PV1SharpFormula (ctx + 1) :=
  let tag := fstTerm (.var 0)
  let pay := sndTerm (.var 0)
  let pMap : Fin ctx → PV1Term false (ctx + 1) := fun j => .var j.succ
  let nT := U.nodeBound.rename Fin.succ
  let cT := U.colorBound.rename Fin.succ
  let t0 : PV1SharpFormula (ctx + 1) :=
    .conj (.eq tag zeroTerm)
      (.conj (.le pay nT)
        (.conj (.neg (.eq (U.isLeafAt pMap pay) oneTerm))
          (.le pay (U.nextAt pMap pay))))
  let kT := fstTerm pay
  let yT := sndTerm pay
  let t1 : PV1SharpFormula (ctx + 1) :=
    .conj (.eq tag oneTerm)
      (.conj (.le kT nT)
        (.conj (.le yT cT)
          (.conj (.neg (.eq (U.isLeafAt pMap kT) oneTerm))
            (.conj (.eq (U.hasColorAt pMap (U.nextAt pMap kT) yT) oneTerm)
              (.neg (.eq (U.hasColorAt pMap kT yT) oneTerm))))))
  let t2 : PV1SharpFormula (ctx + 1) :=
    .conj (.eq tag twoTerm)
      (.conj (.le pay nT)
        (.conj (.eq (U.isLeafAt pMap pay) oneTerm)
          (.neg (.eq (U.hasColorAt pMap pay (U.leafColAt pMap pay)) oneTerm))))
  let t3 : PV1SharpFormula (ctx + 1) :=
    .conj (.eq tag threeTerm)
      (.conj (.le pay cT) (.eq (U.hasColorAt pMap nT pay) oneTerm))
  .disj t0 (.disj t1 (.disj t2 t3))

/-- `evalSharp` on `U.verForm` matches `U.IsSolution` exactly. -/
theorem PV1UnlevelledCPLS.evalSharp_verForm_iff {ctx : Nat} (U : PV1UnlevelledCPLS ctx)
    (ρ : Fin ctx → Nat) (sol : Nat) :
    evalSharp (consEnv sol ρ) U.verForm = true ↔ U.IsSolution ρ sol := by
  have h1 : (fun j : Fin ctx => consEnv sol ρ j.succ) = ρ := rfl
  simp only [PV1UnlevelledCPLS.verForm, PV1UnlevelledCPLS.IsSolution, evalSharp,
    Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
    decide_eq_false_iff_not, evalTermPure_fstTerm, evalTermPure_sndTerm, evalTermPure_var,
    consEnv_zero, evalTermPure_zeroTerm, evalTermPure_oneTerm, evalTermPure_twoTerm,
    evalTermPure_threeTerm, evalTermPure_weaken, U.eval_isLeafAt, U.eval_nextAt, U.eval_leafColAt,
    U.eval_hasColorAt, h1, PV1UnlevelledCPLS.evalIsLeaf, PV1UnlevelledCPLS.evalHasColor]

/-- Compile any unlevelled KST `CPLS` instance `U` on `[0, N]` into a levelled `PV1CPLSInstance`
on `[0, N] × [0, N + 1] × [0, C + 1]` (mapping node `x ≤ N` to `k = N - x`, with error sentinel
`N + 1` and error color `C + 1`). -/
def PV1UnlevelledCPLS.toLevelled {ctx : Nat} (U : PV1UnlevelledCPLS ctx) :
    PV1CPLSInstance ctx where
  aBound := U.nodeBound
  bBound := succTerm U.nodeBound
  cBound := succTerm U.colorBound
  stepRaw :=
    let pMap : Fin ctx → PV1Term false (ctx + 2) := fun j => .var j.succ.succ
    let nT := (U.nodeBound.rename Fin.succ).rename Fin.succ
    let xT : PV1Term false (ctx + 2) := .var 0
    let iT : PV1Term false (ctx + 2) := .var 1
    let kT := subTerm nT xT
    let isErr := ltBTerm nT xT
    let isL := eqBTerm (U.isLeafAt pMap kT) oneTerm
    let isValid := orBTerm isL (leBTerm iT xT)
    let kNext := U.nextAt pMap kT
    let goodStep := ltBTerm kNext kT
    iteTerm isErr (succTerm nT)
      (iteTerm isValid
        (iteTerm isL xT (iteTerm goodStep (subTerm nT kNext) (succTerm nT)))
        xT)
  botColRaw :=
    let pMap : Fin ctx → PV1Term false (ctx + 1) := fun j => .var j.succ
    let nT := U.nodeBound.rename Fin.succ
    let xT : PV1Term false (ctx + 1) := .var 0
    iteTerm (leBTerm xT nT) (U.leafColAt pMap (subTerm nT xT)) zeroTerm
  colorPred :=
    let pMap : Fin ctx → PV1Term false (ctx + 3) := fun j => .var j.succ.succ.succ
    let nT := ((U.nodeBound.rename Fin.succ).rename Fin.succ).rename Fin.succ
    let cT := ((U.colorBound.rename Fin.succ).rename Fin.succ).rename Fin.succ
    let yT : PV1Term false (ctx + 3) := .var 0
    let xT : PV1Term false (ctx + 3) := .var 1
    let iT : PV1Term false (ctx + 3) := .var 2
    let kT := subTerm nT xT
    let isErr := ltBTerm nT xT
    let isL := eqBTerm (U.isLeafAt pMap kT) oneTerm
    let isValid := orBTerm isL (leBTerm iT xT)
    iteTerm isErr oneTerm
      (iteTerm (leBTerm yT cT)
        (iteTerm isValid (eqBTerm (U.hasColorAt pMap kT yT) oneTerm) oneTerm)
        zeroTerm)

/-- Witness-recovery `PV₁` term decoding any solution of `U.toLevelled` back into a valid KST
violation of `U`. -/
def PV1UnlevelledCPLS.decodeFromLevelled {ctx : Nat} (U : PV1UnlevelledCPLS ctx) :
    PV1Term false (ctx + 1) :=
  let pMap : Fin ctx → PV1Term false (ctx + 1) := fun j => .var j.succ
  let nT := U.nodeBound.rename Fin.succ
  let tag := fstTerm (.var 0)
  let pay := sndTerm (.var 0)
  let x2 := fstTerm (sndTerm pay)
  let y2 := sndTerm (sndTerm pay)
  let k2 := subTerm nT x2
  let kNext2 := U.nextAt pMap k2
  let t2Code := iteTerm (ltBTerm kNext2 k2) (pairTerm oneTerm (pairTerm k2 y2))
    (pairTerm zeroTerm k2)
  let k3 := subTerm nT pay
  let t3Code := iteTerm (eqBTerm (U.isLeafAt pMap k3) oneTerm) (pairTerm twoTerm k3)
    (pairTerm zeroTerm k3)
  iteTerm (eqBTerm tag zeroTerm) (pairTerm threeTerm pay)
    (iteTerm (eqBTerm tag oneTerm) t2Code t3Code)

/-- Soundness of `U.decodeFromLevelled`: every `U.toLevelled` solution decodes to a bounded KST
violation of `U`. -/
theorem PV1UnlevelledCPLS.decodeFromLevelled_spec {ctx : Nat} (U : PV1UnlevelledCPLS ctx)
    (ρ : Fin ctx → Nat) (sol : Nat) (hsol : U.toLevelled.IsSolution ρ sol) :
    evalTermPure (consEnv sol ρ) U.decodeFromLevelled ≤ evalTermPure ρ U.witBound ∧
    U.IsSolution ρ (evalTermPure (consEnv sol ρ) U.decodeFromLevelled) := by
  set N := evalTermPure ρ U.nodeBound
  set C := evalTermPure ρ U.colorBound
  have hcol_eval : ∀ i x y : Nat,
      U.toLevelled.evalHasColor ρ i x y =
        if N < x then true
        else if y ≤ C then
          if U.evalIsLeaf ρ (N - x) = true ∨ i ≤ x then U.evalHasColor ρ (N - x) y else true
        else false := by
    intro i x y
    have hmap : (fun j : Fin ctx => consEnv y (consEnv x (consEnv i ρ)) j.succ.succ.succ) = ρ := rfl
    simp only [PV1CPLSInstance.evalHasColor, PV1UnlevelledCPLS.toLevelled,
      evalTermPure_iteTerm, evalTermPure_ltBTerm, evalTermPure_leBTerm, evalTermPure_orBTerm,
      evalTermPure_eqBTerm, evalTermPure_subTerm, evalTermPure_oneTerm, evalTermPure_zeroTerm,
      evalTermPure_var, consEnv_zero, consEnv_one', consEnv_two', evalTermPure_weaken,
      U.eval_isLeafAt, U.eval_hasColorAt, hmap]
    change decide ((if (if N < x then 1 else 0) = 0 then _ else 1) = 1) = _
    by_cases hx : N < x
    · simp [hx]
    · simp only [hx, ↓reduceIte]
      change decide ((if (if y ≤ C then 1 else 0) = 0 then 0
        else if (if (if evalTermPure (consEnv (N - x) ρ) U.isLeaf = 1 then 1 else 0) ≠ 0 ∨
            (if i ≤ x then 1 else 0) ≠ 0 then 1 else 0) = 0 then 1
        else if evalTermPure (consEnv y (consEnv (N - x) ρ)) U.hasColor = 1 then 1 else 0) = 1) = _
      by_cases hy : y ≤ C
      · simp only [hy, ↓reduceIte, Nat.one_ne_zero]
        by_cases hv : U.evalIsLeaf ρ (N - x) = true ∨ i ≤ x
        · have hv1 : (if (if evalTermPure (consEnv (N - x) ρ) U.isLeaf = 1 then 1 else 0) ≠ 0 ∨
              (if i ≤ x then 1 else 0) ≠ 0 then 1 else 0) = 1 := by
            rcases hv with hl | hix
            · simp only [PV1UnlevelledCPLS.evalIsLeaf, decide_eq_true_eq] at hl; simp [hl]
            · simp [hix]
          simp only [hv, hv1, ↓reduceIte, Nat.one_ne_zero]
          cases hc : U.evalHasColor ρ (N - x) y with
          | true =>
              simp only [PV1UnlevelledCPLS.evalHasColor, decide_eq_true_eq] at hc
              simp [hc]
          | false =>
              simp only [PV1UnlevelledCPLS.evalHasColor, decide_eq_false_iff_not] at hc
              simp only [hc, ↓reduceIte, decide_eq_false_iff_not]
              split_ifs <;> simp_all [PV1UnlevelledCPLS.evalIsLeaf]
        · have h1 : evalTermPure (consEnv (N - x) ρ) U.isLeaf ≠ 1 := by
            intro heq; exact hv (Or.inl (by simp [PV1UnlevelledCPLS.evalIsLeaf, heq]))
          have h2 : ¬ (i ≤ x) := fun hle => hv (Or.inr hle)
          simp only [hv, ↓reduceIte, decide_eq_true_eq]
          split_ifs <;> simp_all
      · simp [hy]
  have hstep_eval : ∀ i x : Nat,
      U.toLevelled.evalStep ρ i x =
        if N < x then N + 1
        else if U.evalIsLeaf ρ (N - x) = true ∨ i ≤ x then
          if U.evalIsLeaf ρ (N - x) = true then x
          else if U.evalNext ρ (N - x) < N - x then N - U.evalNext ρ (N - x)
          else N + 1
        else x := by
    intro i x
    have hmap : (fun j : Fin ctx => consEnv x (consEnv i ρ) j.succ.succ) = ρ := rfl
    simp only [PV1CPLSInstance.evalStep, PV1CPLSInstance.step, PV1UnlevelledCPLS.toLevelled,
      evalTermPure_minTerm, evalTermPure_iteTerm, evalTermPure_ltBTerm, evalTermPure_leBTerm,
      evalTermPure_orBTerm, evalTermPure_eqBTerm, evalTermPure_subTerm, evalTermPure_succTerm',
      evalTermPure_oneTerm, evalTermPure_var, consEnv_zero, consEnv_one', evalTermPure_weaken,
      U.eval_isLeafAt, U.eval_nextAt, hmap]
    change Nat.min (if (if N < x then 1 else 0) = 0 then _ else N + 1) (N + 1) = _
    by_cases hx : N < x
    · simp [hx]
    · simp only [hx, ↓reduceIte]
      change Nat.min (if (if (if evalTermPure (consEnv (N - x) ρ) U.isLeaf = 1 then 1 else 0) ≠ 0 ∨
          (if i ≤ x then 1 else 0) ≠ 0 then 1 else 0) = 0 then x
        else if (if evalTermPure (consEnv (N - x) ρ) U.isLeaf = 1 then 1 else 0) = 0 then
          if (if U.evalNext ρ (N - x) < N - x then 1 else 0) = 0 then N + 1
          else N - U.evalNext ρ (N - x)
        else x) (N + 1) = _
      by_cases hl : U.evalIsLeaf ρ (N - x) = true
      · have hl1 : evalTermPure (consEnv (N - x) ρ) U.isLeaf = 1 := by
          simpa [PV1UnlevelledCPLS.evalIsLeaf] using hl
        simp only [hl, hl1, ↓reduceIte, ne_eq, Nat.one_ne_zero, not_false_eq_true, true_or,
          ite_self]
        exact Nat.min_eq_left (by omega)
      · have hl0 : evalTermPure (consEnv (N - x) ρ) U.isLeaf ≠ 1 := by
          simpa [PV1UnlevelledCPLS.evalIsLeaf] using hl
        by_cases hix : i ≤ x
        · simp only [hl, hl0, hix, ↓reduceIte, ne_eq, Nat.one_ne_zero, not_false_eq_true,
            or_true, false_or]
          by_cases hlt : U.evalNext ρ (N - x) < N - x
          · simp only [hlt, ↓reduceIte, Nat.one_ne_zero]
            exact Nat.min_eq_left (by omega)
          · simp [hlt]
        · simp only [hl, hl0, hix, ↓reduceIte, ne_eq, not_true_eq_false, or_self]
          exact Nat.min_eq_left (by omega)
  have hbot_eval : ∀ x : Nat,
      U.toLevelled.evalBotCol ρ x = if x ≤ N then U.evalLeafCol ρ (N - x) else 0 := by
    intro x
    have hmap : (fun j : Fin ctx => consEnv x ρ j.succ) = ρ := rfl
    simp only [PV1CPLSInstance.evalBotCol, PV1CPLSInstance.botCol, PV1UnlevelledCPLS.toLevelled,
      evalTermPure_minTerm, evalTermPure_iteTerm, evalTermPure_leBTerm, evalTermPure_subTerm,
      evalTermPure_succTerm', evalTermPure_zeroTerm, evalTermPure_var, consEnv_zero,
      evalTermPure_weaken, U.eval_leafColAt, hmap]
    change Nat.min (if (if x ≤ N then 1 else 0) = 0 then 0 else U.evalLeafCol ρ (N - x)) (C + 1) = _
    by_cases hx : x ≤ N
    · simp only [hx, ↓reduceIte, Nat.one_ne_zero]
      have hle := U.evalLeafCol_le ρ (N - x)
      exact Nat.min_eq_left (by omega)
    · simp [hx]
  have hmap1 : (fun j : Fin ctx => consEnv sol ρ j.succ) = ρ := rfl
  have hdec : evalTermPure (consEnv sol ρ) U.decodeFromLevelled =
      if fstNat sol = 0 then pairNat 3 (sndNat sol)
      else if fstNat sol = 1 then
        let x2 := fstNat (sndNat (sndNat sol))
        let y2 := sndNat (sndNat (sndNat sol))
        let k2 := N - x2
        if U.evalNext ρ k2 < k2 then pairNat 1 (pairNat k2 y2) else pairNat 0 k2
      else
        let k3 := N - sndNat sol
        if U.evalIsLeaf ρ k3 = true then pairNat 2 k3 else pairNat 0 k3 := by
    simp only [PV1UnlevelledCPLS.decodeFromLevelled, evalTermPure_iteTerm, evalTermPure_eqBTerm,
      evalTermPure_ltBTerm, evalTermPure_pairTerm, evalTermPure_subTerm, evalTermPure_fstTerm,
      evalTermPure_sndTerm, evalTermPure_var, consEnv_zero, evalTermPure_zeroTerm,
      evalTermPure_oneTerm, evalTermPure_twoTerm, evalTermPure_threeTerm, evalTermPure_weaken,
      U.eval_nextAt, U.eval_isLeafAt, hmap1, PV1UnlevelledCPLS.evalIsLeaf]
    by_cases h0 : fstNat sol = 0
    · simp [h0]
    · simp only [h0, ↓reduceIte]
      by_cases h1 : fstNat sol = 1
      · simp only [h1, ↓reduceIte, Nat.one_ne_zero]
        by_cases hlt : U.evalNext ρ (N - fstNat (sndNat (sndNat sol))) < N - fstNat (sndNat (sndNat sol)) <;>
          simp [hlt, N]
      · simp only [h1, ↓reduceIte]
        by_cases hl : evalTermPure (consEnv (N - sndNat sol) ρ) U.isLeaf = 1 <;>
          simp [hl, N]
  rw [hdec]
  rcases hsol with ⟨ht0, hyC, hcol⟩ | ⟨ht1, hiA, hxB, hyC, hnextC, hcurC⟩ | ⟨ht2, hxB, hbotC⟩
  · -- Type 1: source colored
    simp only [ht0, ↓reduceIte]
    rw [hcol_eval 0 0 (sndNat sol)] at hcol
    have hnot : ¬ (N < 0) := Nat.not_lt_zero N
    simp only [hnot, ↓reduceIte, Nat.zero_le, or_true, Nat.sub_zero] at hcol
    by_cases hy : sndNat sol ≤ C
    · simp only [hy, ↓reduceIte] at hcol
      refine ⟨?_, Or.inr (Or.inr (Or.inr ⟨fstNat_pairNat 3 _, by rwa [sndNat_pairNat],
        by rwa [sndNat_pairNat]⟩))⟩
      apply pairNat_le_pairBound ρ
      · rw [evalTermPure_threeTerm]
      · simp only [evalTermPure, evalTerm_maxTerm]
        exact Nat.le_trans hy (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
    · simp [hy] at hcol
  · -- Type 2: colorDrop → either non-decreasing step (tag 0) or color drop (tag 1)
    simp only [ht1, Nat.one_ne_zero, ↓reduceIte]
    set i := fstNat (sndNat sol)
    set x := fstNat (sndNat (sndNat sol))
    set y := sndNat (sndNat (sndNat sol))
    have hxl : ¬ (N < x) := by
      intro hgt; rw [hcol_eval i x y] at hcurC; simp [hgt] at hcurC
    rw [hcol_eval i x y] at hcurC; simp only [hxl, ↓reduceIte] at hcurC
    have hval : U.evalIsLeaf ρ (N - x) = true ∨ i ≤ x := by
      by_contra hnv
      have hst : U.toLevelled.evalStep ρ i x = x := by
        rw [hstep_eval]; simp [hxl, hnv]
      rw [hst, hcol_eval (i + 1) x y] at hnextC; simp only [hxl, ↓reduceIte] at hnextC
      by_cases hy : y ≤ C
      · simp [hy, hnv] at hcurC
      · simp [hy] at hnextC
    have hnotL : U.evalIsLeaf ρ (N - x) = false := by
      cases hl : U.evalIsLeaf ρ (N - x) with
      | false => rfl
      | true =>
          have hst : U.toLevelled.evalStep ρ i x = x := by
            rw [hstep_eval]; simp [hxl, hl]
          rw [hst, hcol_eval (i + 1) x y] at hnextC; simp only [hxl, ↓reduceIte] at hnextC
          by_cases hy : y ≤ C
          · simp [hy, hl] at hcurC hnextC; rw [hcurC] at hnextC; cases hnextC
          · simp [hy] at hnextC
    have hix : i ≤ x := hval.elim (fun h => by rw [hnotL] at h; cases h) id
    by_cases hlt : U.evalNext ρ (N - x) < N - x
    · simp only [hlt, ↓reduceIte]
      have hst : U.toLevelled.evalStep ρ i x = N - U.evalNext ρ (N - x) := by
        rw [hstep_eval]; simp [hxl, hix, hnotL, hlt]
      rw [hst, hcol_eval (i + 1) (N - U.evalNext ρ (N - x)) y] at hnextC
      have hnx : ¬ (N < N - U.evalNext ρ (N - x)) := by omega
      simp only [hnx, ↓reduceIte] at hnextC
      by_cases hy : y ≤ C
      · simp only [hy, ↓reduceIte, hval] at hcurC
        have hix2 : i + 1 ≤ N - U.evalNext ρ (N - x) := by omega
        have hsub : N - (N - U.evalNext ρ (N - x)) = U.evalNext ρ (N - x) := by
          have hle := U.evalNext_le ρ (N - x); omega
        simp only [hy, ↓reduceIte, Or.inr hix2, hsub] at hnextC
        refine ⟨?_, Or.inr (Or.inl ⟨fstNat_pairNat 1 _, ?_, ?_, ?_, ?_, ?_⟩)⟩
        · apply pairNat_le_pairBound ρ
          · rw [evalTermPure_threeTerm]; omega
          · simp only [evalTermPure, evalTerm_maxTerm]
            apply Nat.le_trans _ (Nat.le_max_right _ _)
            apply Nat.le_trans _ (Nat.le_max_left _ _)
            exact pairNat_le_pairBound ρ (by omega : N - x ≤ evalTermPure ρ U.nodeBound) hy
        · simp only [sndNat_pairNat, fstNat_pairNat]; omega
        · simp only [sndNat_pairNat]; exact hy
        · simp only [sndNat_pairNat, fstNat_pairNat]; exact hnotL
        · simp only [sndNat_pairNat, fstNat_pairNat]; exact hnextC
        · simp only [sndNat_pairNat, fstNat_pairNat]; exact hcurC
      · simp [hy] at hnextC
    · simp only [hlt, ↓reduceIte]
      refine ⟨?_, Or.inl ⟨fstNat_pairNat 0 _, ?_, ?_, ?_⟩⟩
      · apply pairNat_le_pairBound ρ
        · rw [evalTermPure_threeTerm]; omega
        · simp only [evalTermPure, evalTerm_maxTerm]
          exact Nat.le_trans (by omega : N - x ≤ N) (Nat.le_max_left _ _)
      · simp only [sndNat_pairNat]; omega
      · simp only [sndNat_pairNat]; exact hnotL
      · simp only [sndNat_pairNat]; omega
  · -- Type 3: bottomUncolored → either leaf uncolored (tag 2) or node 0 non-leaf (tag 0)
    have ht0 : fstNat sol ≠ 0 := by omega
    have ht1 : fstNat sol ≠ 1 := by omega
    simp only [ht0, ht1, ↓reduceIte]
    set x := sndNat sol
    have hxl : ¬ (N < x) := by
      intro hgt
      change U.toLevelled.evalHasColor ρ N x (U.toLevelled.evalBotCol ρ x) = false at hbotC
      rw [hcol_eval N x _] at hbotC; simp [hgt] at hbotC
    have hxN : x ≤ N := by omega
    change U.toLevelled.evalHasColor ρ N x (U.toLevelled.evalBotCol ρ x) = false at hbotC
    rw [hbot_eval x, hcol_eval N x _] at hbotC
    have hlc : U.evalLeafCol ρ (N - x) ≤ C := U.evalLeafCol_le ρ (N - x)
    simp only [hxN, hxl, hlc, ↓reduceIte] at hbotC
    cases hl : U.evalIsLeaf ρ (N - x) with
    | true =>
        simp only [hl, ↓reduceIte, true_or] at hbotC ⊢
        refine ⟨?_, Or.inr (Or.inr (Or.inl ⟨fstNat_pairNat 2 _, ?_, ?_, ?_⟩))⟩
        · apply pairNat_le_pairBound ρ
          · rw [evalTermPure_threeTerm]; omega
          · simp only [evalTermPure, evalTerm_maxTerm]
            exact Nat.le_trans (by omega : N - x ≤ N) (Nat.le_max_left _ _)
        · simp only [sndNat_pairNat]; omega
        · simp only [sndNat_pairNat]; exact hl
        · simp only [sndNat_pairNat]; exact hbotC
    | false =>
        simp only [hl, Bool.false_eq_true, ↓reduceIte, false_or] at hbotC ⊢
        have hNx : N ≤ x := by
          by_contra hlt; simp [hlt] at hbotC
        have hzero : N - x = 0 := by omega
        refine ⟨?_, Or.inl ⟨fstNat_pairNat 0 _, ?_, ?_, ?_⟩⟩
        · apply pairNat_le_pairBound ρ
          · rw [evalTermPure_threeTerm]; omega
          · simp only [evalTermPure, evalTerm_maxTerm]
            exact Nat.le_trans (by omega : N - x ≤ N) (Nat.le_max_left _ _)
        · simp only [sndNat_pairNat]; omega
        · simp only [sndNat_pairNat]; exact hl
        · simp only [sndNat_pairNat, hzero]; exact Nat.zero_le _

/-- Package any `PV1UnlevelledCPLS` as a `PV1SearchProblem` using `U.toLevelled` totality. -/
def PV1UnlevelledCPLS.toSearchProblem {ctx : Nat} (U : PV1UnlevelledCPLS ctx) :
    PV1SearchProblem ctx where
  ver := U.verForm.toFunc
  witBound := U.witBound
  total ρ := by
    let s0 := U.toLevelled.encodeSolution ρ (cpls_total (U.toLevelled.toAbstract ρ))
    have hs0 := (U.toLevelled.encodeSolution_spec ρ (cpls_total (U.toLevelled.toAbstract ρ))).2
    have hdec := U.decodeFromLevelled_spec ρ s0 hs0
    refine ⟨evalTermPure (consEnv s0 ρ) U.decodeFromLevelled, hdec.1, ?_⟩
    rw [evalPV1_sharpToFunc, (U.evalSharp_verForm_iff ρ _).mpr hdec.2]; rfl

/-- Exact solution characterization for `U.toSearchProblem`. -/
theorem PV1UnlevelledCPLS.toSearchProblem_isSolution_iff {ctx : Nat} (U : PV1UnlevelledCPLS ctx)
    (ρ : Fin ctx → Nat) (sol : Nat) :
    U.toSearchProblem.IsSolution ρ sol ↔
      sol ≤ evalTermPure ρ U.witBound ∧ U.IsSolution ρ sol := by
  simp only [PV1SearchProblem.IsSolution, PV1UnlevelledCPLS.toSearchProblem, evalPV1_sharpToFunc]
  constructor
  · rintro ⟨hle, hv⟩
    refine ⟨hle, (U.evalSharp_verForm_iff ρ sol).mp ?_⟩
    cases h : evalSharp (consEnv sol ρ) U.verForm with
    | true => rfl
    | false => rw [h] at hv; cases hv
  · rintro ⟨hle, hsol⟩
    refine ⟨hle, ?_⟩
    rw [(U.evalSharp_verForm_iff ρ sol).mpr hsol]; rfl

/-- **Exact `PV₁` Many-One Equivalence (`unlevelledCpls_reduces_to_cpls`):**
Every KST (2007) Definition 2 unlevelled `CPLS` instance many-one reduces (`≤_m`) to a Skelley–Thapen
levelled `PV1CPLSInstance`. -/
def unlevelledCpls_reduces_to_cpls {ctx : Nat} (U : PV1UnlevelledCPLS ctx) :
    ManyOneReduces U.toSearchProblem U.toLevelled.toSearchProblem where
  instMap i := .proj i
  witMap := U.decodeFromLevelled.toFunc
  sound ρ z hz := by
    have hz' := (U.toLevelled.toSearchProblem_isSolution_iff ρ z).mp hz
    rw [U.toSearchProblem_isSolution_iff, evalPV1Pure_toFunc]
    exact U.decodeFromLevelled_spec ρ z hz'.2

/-! ## Section 2: Syntactic Reductions (`PLS ≤_m CPLS`, `LogLevelCPLS ∈ FP`, `LogColorCPLS ≤_m PLS`) -/

/-- Helper swapping `0` with `init` in `PV₁`: `swapInit(x) = if x = 0 then init else if x = init then 0 else x`. -/
def swapInitTerm {ctx : Nat} (initT xT : PV1Term false ctx) : PV1Term false ctx :=
  iteTerm (eqBTerm xT zeroTerm) initT (iteTerm (eqBTerm xT initT) zeroTerm xT)

/-- Evaluation of `swapInitTerm`. -/
theorem evalTermPure_swapInitTerm {ctx : Nat} (ρ : Fin ctx → Nat)
    (initT xT : PV1Term false ctx) :
    evalTermPure ρ (swapInitTerm initT xT) =
      if evalTermPure ρ xT = 0 then evalTermPure ρ initT
      else if evalTermPure ρ xT = evalTermPure ρ initT then 0
      else evalTermPure ρ xT := by
  simp only [swapInitTerm, evalTermPure_iteTerm, evalTermPure_eqBTerm, evalTermPure_zeroTerm]
  by_cases h0 : evalTermPure ρ xT = 0
  · simp [h0]
  · simp only [h0, ↓reduceIte, Nat.one_ne_zero]
    by_cases hi : evalTermPure ρ xT = evalTermPure ρ initT <;> simp [hi]

/-- Involution property of `swapInitTerm`: swapping twice is the identity. -/
theorem swapInit_invol (initV x : Nat) :
    (let s := if x = 0 then initV else if x = initV then 0 else x
     if s = 0 then initV else if s = initV then 0 else s) = x := by
  by_cases h0 : x = 0
  · subst h0; by_cases hi : initV = 0 <;> simp [hi]
  · by_cases hi : x = initV
    · subst hi; simp [h0]
    · simp [h0, hi]

/-- Compile any `PV1PLSInstance` into a 1-color (`c = 0`) `PV1CPLSInstance` with
`a = onesWord(|costBound|) + 1`, `b = bound`, `c = 0`, `u(x) = 0`,
`G(i, x, 0) :≡ (lvl(s) < i) ∨ IsLocalOpt(s)` where `s = swapInit(x)` and
`lvl(s) = onesWord(|costBound|) - cost(s)`. -/
def plsToCPLS {ctx : Nat} (P : PV1PLSInstance ctx) : PV1CPLSInstance ctx where
  aBound := succTerm (onesLenTerm P.costBound)
  bBound := P.bound
  cBound := zeroTerm
  stepRaw :=
    let init2 := (P.init.rename Fin.succ).rename Fin.succ
    let cBd2 := (P.costBound.rename Fin.succ).rename Fin.succ
    let xT : PV1Term false (ctx + 2) := .var 0
    let iT : PV1Term false (ctx + 2) := .var 1
    let sT := swapInitTerm init2 xT
    let sub2 : Fin (ctx + 1) → PV1Term false (ctx + 2) :=
      Fin.cases sT (fun j => .var j.succ.succ)
    let costS := P.cost.subst sub2
    let nextS := P.next.subst sub2
    let nextCostS := P.nextCost.subst sub2
    let lvlS := bitNotLenTerm cBd2 costS
    let isOpt := leBTerm costS nextCostS
    iteTerm (andBTerm (eqBTerm iT lvlS) (notBTerm isOpt)) (swapInitTerm init2 nextS) xT
  botColRaw := zeroTerm
  colorPred :=
    let init3 := ((P.init.rename Fin.succ).rename Fin.succ).rename Fin.succ
    let cBd3 := ((P.costBound.rename Fin.succ).rename Fin.succ).rename Fin.succ
    let xT : PV1Term false (ctx + 3) := .var 1
    let iT : PV1Term false (ctx + 3) := .var 2
    let sT := swapInitTerm init3 xT
    let sub3 : Fin (ctx + 1) → PV1Term false (ctx + 3) :=
      Fin.cases sT (fun j => .var j.succ.succ.succ)
    let costS := P.cost.subst sub3
    let nextCostS := P.nextCost.subst sub3
    let lvlS := bitNotLenTerm cBd3 costS
    orBTerm (ltBTerm lvlS iT) (leBTerm costS nextCostS)

/-- Witness-recovery `PV₁` term mapping any solution of `plsToCPLS P` back to a local optimum of `P`. -/
def plsDecodeFromCPLS {ctx : Nat} (P : PV1PLSInstance ctx) : PV1Term false (ctx + 1) :=
  let init1 := P.init.rename Fin.succ
  let tag := fstTerm (.var 0)
  let pay := sndTerm (.var 0)
  let x2 := fstTerm (sndTerm pay)
  let s2 := swapInitTerm init1 x2
  let sub1 : Fin (ctx + 1) → PV1Term false (ctx + 1) :=
    Fin.cases s2 (fun j => .var j.succ)
  iteTerm (eqBTerm tag zeroTerm) init1 (P.next.subst sub1)

/-- **Syntactic Reduction `PLS ≤_m CPLS` (`pls_reduces_to_cpls`):**
Every `PV1PLSInstance` constructively many-one reduces (`ManyOneReduces`) to the 1-color
`PV1CPLSInstance` `plsToCPLS P`, compiling to clocked `BinaryMachine` transducers (`BMPolyTimeFn`). -/
def pls_reduces_to_cpls {ctx : Nat} (P : PV1PLSInstance ctx) :
    ManyOneReduces (plsToSearchProblem P) (plsToCPLS P).toSearchProblem where
  instMap i := .proj i
  witMap := (plsDecodeFromCPLS P).toFunc
  sound ρ z hz := by
    have hz' := ((plsToCPLS P).toSearchProblem_isSolution_iff ρ z).mp hz
    rw [plsToSearchProblem_isSolution_iff, evalPV1Pure_toFunc]
    set B := evalTermPure ρ P.bound
    set initV := evalTermPure ρ P.init
    set cBdV := evalTermPure ρ P.costBound
    set W := onesWord (bitLen cBdV)
    let sw : Nat → Nat := fun x => if x = 0 then initV else if x = initV then 0 else x
    have hsw_le : ∀ x ≤ B, sw x ≤ B := by
      intro x hx; dsimp only [sw]
      split_ifs
      · exact P.eval_init_le ρ
      · exact Nat.zero_le B
      · exact hx
    have hcol : ∀ i x y : Nat, x ≤ B →
        (plsToCPLS P).evalHasColor ρ i x y =
          decide (W - evalTermPure (consEnv (sw x) ρ) P.cost < i ∨
            evalTermPure (consEnv (sw x) ρ) P.cost ≤
              evalTermPure (consEnv (evalTermPure (consEnv (sw x) ρ) P.next) ρ) P.cost) := by
      intro i x y hx
      have hsub : (fun j : Fin (ctx + 1) =>
          evalTermPure (consEnv y (consEnv x (consEnv i ρ)))
            (Fin.cases (swapInitTerm (((P.init.rename Fin.succ).rename Fin.succ).rename Fin.succ)
              (.var 1)) (fun k => .var k.succ.succ.succ) j)) = consEnv (sw x) ρ := by
        funext j; cases j using Fin.cases with
        | zero =>
            simp only [Fin.cases_zero, evalTermPure_swapInitTerm, evalTermPure_weaken,
              evalTermPure_var, consEnv_succ, consEnv_zero]
            rfl
        | succ _ => rfl
      have hcle : evalTermPure (consEnv (sw x) ρ) P.cost ≤ cBdV :=
        P.eval_cost_le_costBound ρ (hsw_le x hx)
      have hbn : evalTermPure (consEnv y (consEnv x (consEnv i ρ)))
          (bitNotLenTerm (((P.costBound.rename Fin.succ).rename Fin.succ).rename Fin.succ)
            (P.cost.subst (Fin.cases (swapInitTerm
              (((P.init.rename Fin.succ).rename Fin.succ).rename Fin.succ) (.var 1))
              (fun k => .var k.succ.succ.succ)))) =
          W - evalTermPure (consEnv (sw x) ρ) P.cost := by
        rw [evalTermPure_bitNotLenTerm']
        · simp only [evalTermPure_weaken, evalTermPure_subst, hsub]; rfl
        · simp only [evalTermPure_weaken, evalTermPure_subst, hsub]; exact hcle
      simp only [PV1CPLSInstance.evalHasColor, plsToCPLS, evalTermPure_orBTerm, evalTermPure_ltBTerm,
        evalTermPure_leBTerm, evalTermPure_var, consEnv_zero, consEnv_one', consEnv_two', hbn,
        evalTermPure_subst, hsub, P.eval_nextCost]
      by_cases h1 : W - evalTermPure (consEnv (sw x) ρ) P.cost < i <;>
        by_cases h2 : evalTermPure (consEnv (sw x) ρ) P.cost ≤
          evalTermPure (consEnv (evalTermPure (consEnv (sw x) ρ) P.next) ρ) P.cost <;>
        simp [h1, h2]
    have hstep : ∀ i x : Nat, x ≤ B →
        (plsToCPLS P).evalStep ρ i x =
          if i = W - evalTermPure (consEnv (sw x) ρ) P.cost ∧
            ¬ (evalTermPure (consEnv (sw x) ρ) P.cost ≤
              evalTermPure (consEnv (evalTermPure (consEnv (sw x) ρ) P.next) ρ) P.cost)
          then sw (evalTermPure (consEnv (sw x) ρ) P.next)
          else x := by
      intro i x hx
      have hsub : (fun j : Fin (ctx + 1) =>
          evalTermPure (consEnv x (consEnv i ρ))
            (Fin.cases (swapInitTerm ((P.init.rename Fin.succ).rename Fin.succ) (.var 0))
              (fun k => .var k.succ.succ) j)) = consEnv (sw x) ρ := by
        funext j; cases j using Fin.cases with
        | zero =>
            simp only [Fin.cases_zero, evalTermPure_swapInitTerm, evalTermPure_weaken,
              evalTermPure_var, consEnv_zero]
            rfl
        | succ _ => rfl
      have hcle : evalTermPure (consEnv (sw x) ρ) P.cost ≤ cBdV :=
        P.eval_cost_le_costBound ρ (hsw_le x hx)
      have hbn : evalTermPure (consEnv x (consEnv i ρ))
          (bitNotLenTerm ((P.costBound.rename Fin.succ).rename Fin.succ)
            (P.cost.subst (Fin.cases (swapInitTerm ((P.init.rename Fin.succ).rename Fin.succ) (.var 0))
              (fun k => .var k.succ.succ)))) =
          W - evalTermPure (consEnv (sw x) ρ) P.cost := by
        rw [evalTermPure_bitNotLenTerm']
        · simp only [evalTermPure_weaken, evalTermPure_subst, hsub]; rfl
        · simp only [evalTermPure_weaken, evalTermPure_subst, hsub]; exact hcle
      simp only [PV1CPLSInstance.evalStep, PV1CPLSInstance.step, plsToCPLS, evalTermPure_minTerm,
        evalTermPure_iteTerm, evalTermPure_andBTerm, evalTermPure_eqBTerm, evalTermPure_notBTerm,
        evalTermPure_leBTerm, evalTermPure_swapInitTerm, evalTermPure_weaken, evalTermPure_var,
        consEnv_zero, consEnv_one', hbn, evalTermPure_subst, hsub, P.eval_nextCost]
      by_cases hi : i = W - evalTermPure (consEnv (sw x) ρ) P.cost <;>
        by_cases hopt : evalTermPure (consEnv (sw x) ρ) P.cost ≤
          evalTermPure (consEnv (evalTermPure (consEnv (sw x) ρ) P.next) ρ) P.cost
      · simp only [hi, hopt, ↓reduceIte, not_true_eq_false, and_false]
        exact Nat.min_eq_left hx
      · simp only [hi, hopt, ↓reduceIte, Nat.one_ne_zero, and_self, not_false_eq_true]
        exact Nat.min_eq_left (hsw_le _ (P.eval_next_le ρ (sw x)))
      · simp only [hi, hopt, ↓reduceIte, false_and]
        exact Nat.min_eq_left hx
      · simp only [hi, hopt, ↓reduceIte, false_and]
        exact Nat.min_eq_left hx
    have hdec : evalTermPure (consEnv z ρ) (plsDecodeFromCPLS P) =
        if fstNat z = 0 then initV
        else evalTermPure (consEnv (sw (fstNat (sndNat (sndNat z)))) ρ) P.next := by
      have hsub1 : (fun j : Fin (ctx + 1) =>
          evalTermPure (consEnv z ρ)
            (Fin.cases (swapInitTerm (P.init.rename Fin.succ) (fstTerm (sndTerm (sndTerm (.var 0)))))
              (fun k => .var k.succ) j)) =
          consEnv (sw (fstNat (sndNat (sndNat z)))) ρ := by
        funext j; cases j using Fin.cases with
        | zero =>
            simp only [Fin.cases_zero, evalTermPure_swapInitTerm, evalTermPure_weaken,
              evalTermPure_fstTerm, evalTermPure_sndTerm, evalTermPure_var, consEnv_zero]
            rfl
        | succ _ => rfl
      simp only [plsDecodeFromCPLS, evalTermPure_iteTerm, evalTermPure_eqBTerm,
        evalTermPure_fstTerm, evalTermPure_var, consEnv_zero, evalTermPure_zeroTerm,
        evalTermPure_weaken, evalTermPure_subst, hsub1]
      by_cases h0 : fstNat z = 0 <;> simp [h0, initV]
    rw [hdec]
    rcases hz'.2 with ⟨ht0, _, hcol0⟩ | ⟨ht1, _, hxB, _, hnextC, hcurC⟩ | ⟨_, hxB, hbotC⟩
    · -- Type 1: root `(0, 0)` colored → `sw 0 = initV` is already a local optimum!
      simp only [ht0, ↓reduceIte]
      rw [hcol 0 0 (sndNat z) (Nat.zero_le B), decide_eq_true_eq] at hcol0
      have hsw0 : sw 0 = initV := by simp [sw]
      rw [hsw0] at hcol0
      exact ⟨P.eval_init_le ρ, hcol0.elim (fun hlt => absurd hlt (Nat.not_lt_zero _)) id⟩
    · -- Type 2: colorDrop at `(i, x)` forces `i = lvl(sw x)`, `¬ IsLocalOpt(sw x)`, and `next(sw x)` is local opt!
      simp only [ht1, Nat.one_ne_zero, ↓reduceIte]
      set i := fstNat (sndNat z)
      set x := fstNat (sndNat (sndNat z))
      set y := sndNat (sndNat (sndNat z))
      rw [hcol i x y hxB, decide_eq_false_iff_not] at hcurC
      have hnotLt : ¬ (W - evalTermPure (consEnv (sw x) ρ) P.cost < i) := fun h => hcurC (Or.inl h)
      have hnotOpt : ¬ (evalTermPure (consEnv (sw x) ρ) P.cost ≤
          evalTermPure (consEnv (evalTermPure (consEnv (sw x) ρ) P.next) ρ) P.cost) :=
        fun h => hcurC (Or.inr h)
      have hnext_le : (plsToCPLS P).evalStep ρ i x ≤ B := (plsToCPLS P).evalStep_le ρ i x
      rw [hcol (i + 1) _ y hnext_le, decide_eq_true_eq] at hnextC
      rw [hstep i x hxB] at hnextC
      by_cases hi : i = W - evalTermPure (consEnv (sw x) ρ) P.cost
      · simp only [hi, hnotOpt, and_self, not_false_eq_true, ↓reduceIte] at hnextC
        have hinv : sw (sw (evalTermPure (consEnv (sw x) ρ) P.next)) =
            evalTermPure (consEnv (sw x) ρ) P.next := swapInit_invol initV _
        rw [hinv] at hnextC
        have hcost_lt : evalTermPure (consEnv (evalTermPure (consEnv (sw x) ρ) P.next) ρ) P.cost <
            evalTermPure (consEnv (sw x) ρ) P.cost := by omega
        have hcle1 : evalTermPure (consEnv (sw x) ρ) P.cost ≤ W := by
          have h1 := P.eval_cost_le_costBound ρ (hsw_le x hxB)
          have h2 := lt_two_pow_bitLen cBdV
          simp only [W, onesWord]; omega
        have hcle2 : evalTermPure (consEnv (evalTermPure (consEnv (sw x) ρ) P.next) ρ) P.cost ≤ W := by
          have h1 := P.eval_cost_le_costBound ρ (P.eval_next_le ρ (sw x))
          have h2 := lt_two_pow_bitLen cBdV
          simp only [W, onesWord]; omega
        rcases hnextC with hlt_next | hopt_next
        · exfalso; omega
        · exact ⟨P.eval_next_le ρ (sw x), hopt_next⟩
      · simp only [hi, false_and, ↓reduceIte] at hnextC
        rcases hnextC with hlt_next | hopt_next
        · exfalso; omega
        · exact absurd hopt_next hnotOpt
    · -- Type 3: impossible because `W - cost(sw x) ≤ W < W + 1 = aBound`!
      exfalso
      have ha : evalTermPure ρ (plsToCPLS P).aBound = W + 1 := by
        simp [plsToCPLS, W, cBdV]
      rw [ha, hcol (W + 1) (sndNat z) _ hxB, decide_eq_false_iff_not] at hbotC
      exact hbotC (Or.inl (by omega))

/-! ### Logarithmic-Parameter Collapses: `LogLevelCPLS ∈ FP` & `LogColorCPLS ≤_m PLS` -/

/-- A `PV1CPLSInstance` whose level bound is logarithmic (`aBound = bitLenTerm aLog`). -/
structure PV1LogLevelCPLS (ctx : Nat) where
  -- Underlying `CPLS` instance.
  inst : PV1CPLSInstance ctx
  -- Polynomial parameter `A` whose bit-length bounds the levels (`inst.aBound = bitLenTerm aLog`).
  aLog : PV1Term false ctx
  -- Syntactic equality `inst.aBound = bitLenTerm aLog`.
  hLog : inst.aBound = bitLenTerm aLog

/-- `PV₁` helper scanning a walk of length `|A|` via `.lrn` (`evalLRN` halving recursion):
returns `(xEnd, walked)` where `walkLoop(cur, ρ) = walk(|cur|)`. -/
def logLevelWalkLoop {ctx : Nat} (I : PV1CPLSInstance ctx) : PV1Func false (ctx + 1) :=
  -- Variable `0 = cur`, tail `= ρ`. Step takes `(cur, prev, ρ)` and applies `I.step(|cur| - 1, prev)`.
  let stepBody : PV1Term false (ctx + 2) :=
    I.stepAt (fun j => .var j.succ.succ) (predTerm (bitLenTerm (.var 0))) (.var 1)
  let bdBody : PV1Term false (ctx + 1) := I.bBound.rename Fin.succ
  .lrn (.zero ctx) stepBody.toFunc stepBody.toFunc bdBody.toFunc

/-- Exact specification of `logLevelWalkLoop`: computes `(I.toAbstract ρ).walk (bitLen cur)`. -/
theorem evalPV1Pure_logLevelWalkLoop {ctx : Nat} (I : PV1CPLSInstance ctx)
    (ρ : Fin ctx → Nat) : ∀ cur : Nat,
    evalPV1Pure (logLevelWalkLoop I) (consEnv cur ρ) = (I.toAbstract ρ).walk (bitLen cur) := by
  intro cur
  induction cur using Nat.strongRecOn with
  | ind cur ih =>
      cases cur with
      | zero =>
          simp only [logLevelWalkLoop, evalPV1Pure, evalPV1, tailEnv_consEnv, consEnv_zero,
            evalLRN, bitLen_zero, CPLSInstance.walk]
      | succ m =>
          have hih := ih ((m + 1) / 2) (by omega)
          have hbl : bitLen (m + 1) = bitLen ((m + 1) / 2) + 1 := bitLen_pos (Nat.succ_ne_zero m)
          have hstep : evalPV1Pure
              (I.stepAt (fun j => .var j.succ.succ) (predTerm (bitLenTerm (.var 0))) (.var 1)).toFunc
              (consEnv (m + 1) (consEnv ((I.toAbstract ρ).walk (bitLen ((m + 1) / 2))) ρ)) =
              I.evalStep ρ (bitLen ((m + 1) / 2)) ((I.toAbstract ρ).walk (bitLen ((m + 1) / 2))) := by
            rw [evalPV1Pure_toFunc, I.eval_stepAt]
            simp only [evalTermPure_predTerm', evalTermPure_bitLenTerm', evalTermPure_var,
              consEnv_zero, consEnv_succ, hbl, Nat.add_sub_cancel]
            rfl
          have hbd : evalPV1Pure (I.bBound.rename Fin.succ).toFunc (consEnv (m + 1) ρ) =
              evalTermPure ρ I.bBound := by
            rw [evalPV1Pure_toFunc, evalTermPure_weaken]
          simp only [logLevelWalkLoop, evalPV1Pure, evalPV1, tailEnv_consEnv, consEnv_zero,
            evalLRN, ite_self]
          change Nat.min
            (evalPV1Pure _ (consEnv (m + 1) (consEnv (evalPV1Pure (logLevelWalkLoop I)
              (consEnv ((m + 1) / 2) ρ)) ρ)))
            (evalPV1Pure _ (consEnv (m + 1) ρ)) = _
          rw [hih, hstep, hbd, hbl, CPLSInstance.walk]
          exact Nat.min_eq_left (I.evalStep_le ρ _ _)

/-- `PV₁` forward scan for `LogLevelCPLS`: given `(cur, yEnd, ρ)`, tracks `(x_k, sol_k)` across
`k = 0 .. |cur|`, recording the first `k` where `G(k, x_k, yEnd) = 1` (yielding Type 1 if `k = 0`
or Type 2 at `k - 1` if `k > 0`). -/
def logLevelScanLoop {ctx : Nat} (I : PV1CPLSInstance ctx) : PV1Func false (ctx + 2) :=
  -- Input `(0 = cur, 1 = yEnd, tail = ρ)`. State `pairNat x_k sol_k` (where `sol_k = 0` means none found,
  -- `sol_k = code + 1` means solution `code` found!).
  let baseTerm : PV1Term false (ctx + 1) :=
    let pMap : Fin ctx → PV1Term false (ctx + 1) := fun j => .var j.succ
    let has0 := eqBTerm (I.colorPredAt pMap zeroTerm zeroTerm (.var 0)) oneTerm
    pairTerm zeroTerm (iteTerm has0 (succTerm (pairTerm zeroTerm (.var 0))) zeroTerm)
  let stepTerm : PV1Term false (ctx + 3) :=
    -- `(0 = cur, 1 = prev, 2 = yEnd, tail = ρ)`
    let pMap : Fin ctx → PV1Term false (ctx + 3) := fun j => .var j.succ.succ.succ
    let prevX := fstTerm (.var 1)
    let prevSol := sndTerm (.var 1)
    let kPrev := predTerm (bitLenTerm (.var 0))
    let kCur := bitLenTerm (.var 0)
    let nextX := I.stepAt pMap kPrev prevX
    let hasNext := eqBTerm (I.colorPredAt pMap kCur nextX (.var 2)) oneTerm
    let dropCode := pairTerm oneTerm (pairTerm kPrev (pairTerm prevX (.var 2)))
    let newSol := iteTerm prevSol prevSol (iteTerm hasNext (succTerm dropCode) zeroTerm)
    pairTerm nextX newSol
  let bdTerm : PV1Term false (ctx + 2) :=
    ((pairBoundTerm I.bBound (succTerm I.witBound)).rename Fin.succ).rename Fin.succ
  .lrn baseTerm.toFunc stepTerm.toFunc stepTerm.toFunc bdTerm.toFunc

/-- Full pure `PV₁` solver for any `PV1LogLevelCPLS` instance (`a = |A|`). -/
def logLevelCplsSolver {ctx : Nat} (L : PV1LogLevelCPLS ctx) : PV1Func false ctx :=
  let aT := L.aLog
  let xEnd : PV1Term false ctx := .app (logLevelWalkLoop L.inst) (Fin.cases aT PV1Term.var)
  let yEnd : PV1Term false ctx := L.inst.botColAt PV1Term.var xEnd
  let hasBot := eqBTerm (L.inst.colorPredAt PV1Term.var (bitLenTerm aT) xEnd yEnd) oneTerm
  let scanRes : PV1Term false ctx :=
    .app (logLevelScanLoop L.inst) (Fin.cases aT (Fin.cases yEnd PV1Term.var))
  (iteTerm hasBot (predTerm (sndTerm scanRes)) (pairTerm twoTerm xEnd)).toFunc

/-- **Log-Level `CPLS` Collapses to `FP` (`logLevelCpls_in_fp`, `[propext, Quot.sound]`):**
Every `PV1LogLevelCPLS` instance (`a = |A|`) is solved directly by the pure Cobham `PV₁` function
`logLevelCplsSolver L`, compiling to a physical clocked `BinaryMachine` (`BMPolyTimeFn`). -/
theorem logLevelCpls_in_fp {ctx : Nat} (L : PV1LogLevelCPLS ctx) :
    (∀ ρ : Fin ctx → Nat,
      L.inst.toSearchProblem.IsSolution ρ (evalPV1Pure (logLevelCplsSolver L) ρ)) ∧
    BMPolyTimeFn (fun w => natToBits (evalPV1Pure (logLevelCplsSolver L) (decodeNatVec w))) := by
  refine ⟨fun ρ => ?_, pv1_to_bmPolyTimeFn (logLevelCplsSolver L)⟩
  set A := evalTermPure ρ L.aLog
  set aV := bitLen A
  have haEq : evalTermPure ρ L.inst.aBound = aV := by rw [L.hLog, evalTermPure_bitLenTerm']
  set xEnd := (L.inst.toAbstract ρ).walk aV
  set yEnd := L.inst.evalBotCol ρ xEnd
  have hxEnd_le : xEnd ≤ evalTermPure ρ L.inst.bBound := (L.inst.toAbstract ρ).walk_le aV
  have hyEnd_le : yEnd ≤ evalTermPure ρ L.inst.cBound := L.inst.evalBotCol_le ρ xEnd
  have hwalk_ev : evalTermPure ρ (.app (logLevelWalkLoop L.inst) (Fin.cases L.aLog PV1Term.var)) =
      xEnd := by
    rw [evalTermPure_app]
    have harg : (fun j : Fin (ctx + 1) =>
        evalTermPure ρ (Fin.cases L.aLog PV1Term.var j)) = consEnv A ρ := by
      funext j; cases j using Fin.cases <;> rfl
    rw [harg, evalPV1Pure_logLevelWalkLoop]
  have hyEnd_ev : evalTermPure ρ (L.inst.botColAt PV1Term.var
      (.app (logLevelWalkLoop L.inst) (Fin.cases L.aLog PV1Term.var))) = yEnd := by
    rw [L.inst.eval_botColAt, hwalk_ev]; rfl
  -- Induct on `cur` for `logLevelScanLoop`:
  have hscan : ∀ cur : Nat, bitLen cur ≤ aV →
      let st := evalPV1Pure (logLevelScanLoop L.inst) (consEnv cur (consEnv yEnd ρ))
      fstNat st = (L.inst.toAbstract ρ).walk (bitLen cur) ∧
      ((sndNat st = 0 ∧ L.inst.evalHasColor ρ (bitLen cur) ((L.inst.toAbstract ρ).walk (bitLen cur)) yEnd = false) ∨
       (∃ c : Nat, sndNat st = c + 1 ∧ c ≤ evalTermPure ρ L.inst.witBound ∧ L.inst.IsSolution ρ c)) := by
    intro cur
    induction cur using Nat.strongRecOn with
    | ind cur ih =>
        intro hcur_le
        cases cur with
        | zero =>
            dsimp only
            simp only [logLevelScanLoop, evalPV1Pure, evalPV1, tailEnv_consEnv, consEnv_zero,
              evalLRN, bitLen_zero, CPLSInstance.walk]
            have hbase : evalPV1 defaultOracleFamily
                (pairTerm zeroTerm (iteTerm (eqBTerm
                  (L.inst.colorPredAt (fun j => .var j.succ) zeroTerm zeroTerm (.var 0)) oneTerm)
                  (succTerm (pairTerm zeroTerm (.var 0))) zeroTerm)).toFunc (consEnv yEnd ρ) =
                pairNat 0 (if L.inst.evalHasColor ρ 0 0 yEnd = true then pairNat 0 yEnd + 1 else 0) := by
              change evalPV1Pure _ (consEnv yEnd ρ) = _
              rw [evalPV1Pure_toFunc]
              have hm : (fun j : Fin ctx => consEnv yEnd ρ j.succ) = ρ := rfl
              simp only [evalTermPure_pairTerm, evalTermPure_zeroTerm, evalTermPure_iteTerm,
                evalTermPure_eqBTerm, evalTermPure_oneTerm, evalTermPure_succTerm', evalTermPure_var,
                consEnv_zero, L.inst.eval_colorPredAt, hm, PV1CPLSInstance.evalHasColor]
              by_cases hc : evalTermPure (consEnv yEnd (consEnv 0 (consEnv 0 ρ))) L.inst.colorPred = 1 <;>
                simp [hc]
            rw [hbase, fstNat_pairNat, sndNat_pairNat]
            refine ⟨rfl, ?_⟩
            cases hc : L.inst.evalHasColor ρ 0 0 yEnd with
            | false => exact Or.inl ⟨by simp, rfl⟩
            | true =>
                right
                refine ⟨pairNat 0 yEnd, by simp, ?_, Or.inl ⟨fstNat_pairNat 0 yEnd,
                  by rwa [sndNat_pairNat], by rwa [sndNat_pairNat]⟩⟩
                apply pairNat_le_pairBound ρ
                · rw [evalTermPure_twoTerm]; omega
                · simp only [evalTermPure, evalTerm_maxTerm]
                  exact Nat.le_trans hyEnd_le (Nat.le_max_left _ _)
        | succ m =>
            have hbl : bitLen (m + 1) = bitLen ((m + 1) / 2) + 1 := bitLen_pos (Nat.succ_ne_zero m)
            have hih := ih ((m + 1) / 2) (by omega) (by omega)
            set prevSt := evalPV1Pure (logLevelScanLoop L.inst) (consEnv ((m + 1) / 2) (consEnv yEnd ρ))
            set kP := bitLen ((m + 1) / 2)
            set xP := (L.inst.toAbstract ρ).walk kP
            set xN := L.inst.evalStep ρ kP xP
            have hxP_eq : fstNat prevSt = xP := hih.1
            have hxN_eq : (L.inst.toAbstract ρ).walk (bitLen (m + 1)) = xN := by
              rw [hbl, CPLSInstance.walk]; rfl
            have hstep_ev :
                evalPV1Pure (logLevelScanLoop L.inst) (consEnv (m + 1) (consEnv yEnd ρ)) =
                min (pairNat xN
                  (if sndNat prevSt ≠ 0 then sndNat prevSt
                   else if L.inst.evalHasColor ρ (kP + 1) xN yEnd = true then
                     pairNat 1 (pairNat kP (pairNat xP yEnd)) + 1
                   else 0))
                  (evalTermPure ρ (pairBoundTerm L.inst.bBound (succTerm L.inst.witBound))) := by
              simp only [logLevelScanLoop, evalPV1Pure, evalPV1, tailEnv_consEnv, consEnv_zero,
                evalLRN, ite_self]
              change Nat.min
                (evalPV1Pure _ (consEnv (m + 1) (consEnv prevSt (consEnv yEnd ρ))))
                (evalPV1Pure _ (consEnv (m + 1) (consEnv yEnd ρ))) = _
              rw [evalPV1Pure_toFunc, evalPV1Pure_toFunc]
              congr 1
              · have hm : (fun j : Fin ctx =>
                    consEnv (m + 1) (consEnv prevSt (consEnv yEnd ρ)) j.succ.succ.succ) = ρ := rfl
                simp only [evalTermPure_pairTerm, evalTermPure_iteTerm, evalTermPure_eqBTerm,
                  evalTermPure_succTerm', evalTermPure_predTerm', evalTermPure_bitLenTerm',
                  evalTermPure_fstTerm, evalTermPure_sndTerm, evalTermPure_oneTerm,
                  evalTermPure_zeroTerm, evalTermPure_var, consEnv_zero, consEnv_one', consEnv_two',
                  L.inst.eval_stepAt, L.inst.eval_colorPredAt, hm, hbl, Nat.add_sub_cancel,
                  hxP_eq, PV1CPLSInstance.evalHasColor]
                by_cases hs : sndNat prevSt = 0
                · simp only [hs, ↓reduceIte, not_true_eq_false]
                  by_cases hc : evalTermPure (consEnv yEnd (consEnv xN (consEnv (kP + 1) ρ)))
                      L.inst.colorPred = 1 <;>
                    simp [hc, xN, kP, xP]
                · simp [hs, xN]
              · rw [evalTermPure_weaken, evalTermPure_weaken]
            dsimp only
            rw [hstep_ev, hxN_eq]
            rcases hih.2 with ⟨hs0, hcolP⟩ | ⟨c, hsc, hcle, hcsol⟩
            · simp only [hs0, ne_eq, not_true_eq_false, ↓reduceIte]
              cases hcN : L.inst.evalHasColor ρ (kP + 1) xN yEnd with
              | false =>
                  simp only [Bool.false_eq_true, ↓reduceIte]
                  have hfit : pairNat xN 0 ≤ evalTermPure ρ (pairBoundTerm L.inst.bBound (succTerm L.inst.witBound)) :=
                    pairNat_le_pairBound ρ (L.inst.evalStep_le ρ kP xP) (Nat.zero_le _)
                  rw [Nat.min_eq_left hfit, fstNat_pairNat, sndNat_pairNat]
                  exact ⟨rfl, Or.inl ⟨rfl, by simpa [hbl, kP] using hcN⟩⟩
              | true =>
                  simp only [↓reduceIte]
                  set code := pairNat 1 (pairNat kP (pairNat xP yEnd))
                  have hcode_le : code ≤ evalTermPure ρ L.inst.witBound := by
                    apply pairNat_le_pairBound ρ
                    · rw [evalTermPure_twoTerm]; omega
                    · simp only [evalTermPure, evalTerm_maxTerm]
                      apply Nat.le_trans _ (Nat.le_max_right _ _)
                      apply Nat.le_trans _ (Nat.le_max_left _ _)
                      exact pairNat_le_pairBound ρ (by rw [haEq]; omega)
                        (pairNat_le_pairBound ρ ((L.inst.toAbstract ρ).walk_le kP) hyEnd_le)
                  have hfit : pairNat xN (code + 1) ≤
                      evalTermPure ρ (pairBoundTerm L.inst.bBound (succTerm L.inst.witBound)) :=
                    pairNat_le_pairBound ρ (L.inst.evalStep_le ρ kP xP)
                      (by rw [evalTermPure_succTerm']; omega)
                  rw [Nat.min_eq_left hfit, fstNat_pairNat, sndNat_pairNat]
                  refine ⟨rfl, Or.inr ⟨code, rfl, hcode_le, Or.inr (Or.inl ⟨fstNat_pairNat 1 _, ?_, ?_, ?_, ?_, ?_⟩)⟩⟩
                  · simp only [code, sndNat_pairNat, fstNat_pairNat]; rw [haEq]; omega
                  · simp only [code, sndNat_pairNat, fstNat_pairNat]; exact (L.inst.toAbstract ρ).walk_le kP
                  · simp only [code, sndNat_pairNat]; exact hyEnd_le
                  · simp only [code, sndNat_pairNat, fstNat_pairNat]; exact hcN
                  · simp only [code, sndNat_pairNat, fstNat_pairNat]; exact hcolP
            · simp only [hsc, ne_eq, Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false,
                not_false_eq_true, ↓reduceIte]
              have hfit : pairNat xN (c + 1) ≤
                  evalTermPure ρ (pairBoundTerm L.inst.bBound (succTerm L.inst.witBound)) :=
                pairNat_le_pairBound ρ (L.inst.evalStep_le ρ kP xP)
                  (by rw [evalTermPure_succTerm']; omega)
              rw [Nat.min_eq_left hfit, fstNat_pairNat, sndNat_pairNat]
              exact ⟨rfl, Or.inr ⟨c, rfl, hcle, hcsol⟩⟩
  -- Combine `hasBot` check with `hscan A`:
  rw [L.inst.toSearchProblem_isSolution_iff, logLevelCplsSolver, evalPV1Pure_toFunc]
  simp only [evalTermPure_iteTerm, evalTermPure_eqBTerm, evalTermPure_oneTerm, evalTermPure_predTerm',
    evalTermPure_sndTerm, evalTermPure_pairTerm, evalTermPure_twoTerm, L.inst.eval_colorPredAt,
    evalTermPure_bitLenTerm', evalTermPure_var, hwalk_ev, hyEnd_ev]
  have hargScan : (fun j : Fin (ctx + 2) =>
      evalTermPure ρ (Fin.cases L.aLog (Fin.cases (L.inst.botColAt PV1Term.var
        (.app (logLevelWalkLoop L.inst) (Fin.cases L.aLog PV1Term.var))) PV1Term.var) j)) =
      consEnv A (consEnv yEnd ρ) := by
    funext j; cases j using Fin.cases with
    | zero => rfl
    | succ q => cases q using Fin.cases with
      | zero => exact hyEnd_ev
      | succ _ => rfl
  cases hbot : L.inst.evalHasColor ρ aV xEnd yEnd with
  | false =>
      have hne : evalTermPure (consEnv yEnd (consEnv xEnd (consEnv (bitLen (evalTermPure ρ L.aLog)) ρ)))
          L.inst.colorPred ≠ 1 := by
        simpa [PV1CPLSInstance.evalHasColor, aV, A] using hbot
      simp only [hne, ↓reduceIte]
      refine ⟨?_, Or.inr (Or.inr ⟨fstNat_pairNat 2 xEnd, by rwa [sndNat_pairNat], ?_⟩)⟩
      · apply pairNat_le_pairBound ρ
        · rw [evalTermPure_twoTerm]
        · simp only [evalTermPure, evalTerm_maxTerm]
          exact Nat.le_trans hxEnd_le (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
      · rw [sndNat_pairNat, haEq]; exact hbot
  | true =>
      have heq : evalTermPure (consEnv yEnd (consEnv xEnd (consEnv (bitLen (evalTermPure ρ L.aLog)) ρ)))
          L.inst.colorPred = 1 := by
        simpa [PV1CPLSInstance.evalHasColor, aV, A] using hbot
      simp only [heq, ↓reduceIte, Nat.one_ne_zero]
      have hscanA := (hscan A (Nat.le_refl aV)).2
      rcases hscanA with ⟨_, hfalse⟩ | ⟨c, hsc, hcle, hcsol⟩
      · rw [hbot] at hfalse; cases hfalse
      · rw [evalTermPure_app, hargScan, hsc, Nat.add_sub_cancel]
        exact ⟨hcle, hcsol⟩

/-- A `PV1CPLSInstance` whose color bound is logarithmic (`cBound = bitLenTerm cLog`). -/
structure PV1LogColorCPLS (ctx : Nat) where
  -- Underlying `CPLS` instance.
  inst : PV1CPLSInstance ctx
  -- Polynomial parameter `C` whose bit-length bounds the colors (`inst.cBound = bitLenTerm cLog`).
  cLog : PV1Term false ctx
  -- Syntactic equality `inst.cBound = bitLenTerm cLog`.
  hLog : inst.cBound = bitLenTerm cLog

/-- Pure `PV₁` sharply bounded search `findColorLoop` returning `0` if `(i, x)` has no color in
`[0, |cur|]`, or `y + 1` for some `y ≤ |cur|` with `G(i, x, y) = 1`. -/
def logColorFindLoop {ctx : Nat} (I : PV1CPLSInstance ctx) : PV1Func false (ctx + 3) :=
  -- Input `(0 = cur, 1 = x, 2 = i, tail = ρ)`.
  let baseTerm : PV1Term false (ctx + 2) :=
    let pMap : Fin ctx → PV1Term false (ctx + 2) := fun j => .var j.succ.succ
    let has0 := eqBTerm (I.colorPredAt pMap (.var 1) (.var 0) zeroTerm) oneTerm
    iteTerm has0 oneTerm zeroTerm
  let stepTerm : PV1Term false (ctx + 4) :=
    -- `(0 = cur, 1 = prev, 2 = x, 3 = i, tail = ρ)`
    let pMap : Fin ctx → PV1Term false (ctx + 4) := fun j => .var j.succ.succ.succ.succ
    let yCur := bitLenTerm (.var 0)
    let hasY := eqBTerm (I.colorPredAt pMap (.var 3) (.var 2) yCur) oneTerm
    iteTerm (.var 1) (.var 1) (iteTerm hasY (succTerm yCur) zeroTerm)
  let bdTerm : PV1Term false (ctx + 3) := succTerm (bitLenTerm (.var 0))
  .lrn baseTerm.toFunc stepTerm.toFunc stepTerm.toFunc bdTerm.toFunc

/-- Exact specification of `logColorFindLoop`: returns `0` iff `(i, x)` has no color `≤ |cur|`,
and `y + 1` with `y ≤ |cur|` and `hasColor i x y = true` otherwise. -/
theorem evalPV1Pure_logColorFindLoop {ctx : Nat} (I : PV1CPLSInstance ctx)
    (ρ : Fin ctx → Nat) (i x : Nat) : ∀ cur : Nat,
    let r := evalPV1Pure (logColorFindLoop I) (consEnv cur (consEnv x (consEnv i ρ)))
    (r = 0 ∧ ∀ y ≤ bitLen cur, I.evalHasColor ρ i x y = false) ∨
    (∃ y ≤ bitLen cur, r = y + 1 ∧ I.evalHasColor ρ i x y = true) := by
  intro cur
  induction cur using Nat.strongRecOn with
  | ind cur ih =>
      cases cur with
      | zero =>
          dsimp only
          simp only [logColorFindLoop, evalPV1Pure, evalPV1, tailEnv_consEnv, consEnv_zero,
            evalLRN, bitLen_zero]
          have hbase : evalPV1 defaultOracleFamily
              (iteTerm (eqBTerm (I.colorPredAt (fun j => .var j.succ.succ) (.var 1) (.var 0) zeroTerm)
                oneTerm) oneTerm zeroTerm).toFunc (consEnv x (consEnv i ρ)) =
              if I.evalHasColor ρ i x 0 = true then 1 else 0 := by
            change evalPV1Pure _ (consEnv x (consEnv i ρ)) = _
            rw [evalPV1Pure_toFunc]
            have hm : (fun j : Fin ctx => consEnv x (consEnv i ρ) j.succ.succ) = ρ := rfl
            simp only [evalTermPure_iteTerm, evalTermPure_eqBTerm, evalTermPure_oneTerm,
              evalTermPure_zeroTerm, evalTermPure_var, consEnv_zero, consEnv_one',
              I.eval_colorPredAt, hm, PV1CPLSInstance.evalHasColor]
            by_cases hc : evalTermPure (consEnv 0 (consEnv x (consEnv i ρ))) I.colorPred = 1 <;>
              simp [hc]
          rw [hbase]
          cases hc : I.evalHasColor ρ i x 0 with
          | false => exact Or.inl ⟨by simp, fun y hy => by rw [Nat.le_zero.mp hy]; exact hc⟩
          | true => exact Or.inr ⟨0, Nat.le_refl 0, by simp, hc⟩
      | succ m =>
          have hbl : bitLen (m + 1) = bitLen ((m + 1) / 2) + 1 := bitLen_pos (Nat.succ_ne_zero m)
          have hih := ih ((m + 1) / 2) (by omega)
          set prev := evalPV1Pure (logColorFindLoop I) (consEnv ((m + 1) / 2) (consEnv x (consEnv i ρ)))
          have hstep : evalPV1Pure (logColorFindLoop I) (consEnv (m + 1) (consEnv x (consEnv i ρ))) =
              min (if prev ≠ 0 then prev
                   else if I.evalHasColor ρ i x (bitLen (m + 1)) = true then bitLen (m + 1) + 1
                   else 0)
                  (bitLen (m + 1) + 1) := by
            simp only [logColorFindLoop, evalPV1Pure, evalPV1, tailEnv_consEnv, consEnv_zero,
              evalLRN, ite_self]
            change Nat.min
              (evalPV1Pure _ (consEnv (m + 1) (consEnv prev (consEnv x (consEnv i ρ)))))
              (evalPV1Pure _ (consEnv (m + 1) (consEnv x (consEnv i ρ)))) = _
            rw [evalPV1Pure_toFunc, evalPV1Pure_toFunc]
            congr 1
            · have hm : (fun j : Fin ctx =>
                  consEnv (m + 1) (consEnv prev (consEnv x (consEnv i ρ))) j.succ.succ.succ.succ) = ρ := rfl
              have h3 : consEnv (m + 1) (consEnv prev (consEnv x (consEnv i ρ))) 3 = i := rfl
              simp only [evalTermPure_iteTerm, evalTermPure_eqBTerm, evalTermPure_succTerm',
                evalTermPure_bitLenTerm', evalTermPure_oneTerm, evalTermPure_zeroTerm,
                evalTermPure_var, consEnv_zero, consEnv_one', consEnv_two', h3, I.eval_colorPredAt,
                hm, PV1CPLSInstance.evalHasColor]
              by_cases hp : prev = 0
              · simp only [hp, ↓reduceIte, not_true_eq_false]
                by_cases hc : evalTermPure (consEnv (bitLen (m + 1)) (consEnv x (consEnv i ρ)))
                    I.colorPred = 1 <;> simp [hc]
              · simp [hp]
            · simp only [evalTermPure_succTerm', evalTermPure_bitLenTerm', evalTermPure_var,
                consEnv_zero]
          dsimp only
          rw [hstep]
          rcases hih with ⟨hp0, hnone⟩ | ⟨y, hy, hpy, hcy⟩
          · simp only [hp0, ne_eq, not_true_eq_false, ↓reduceIte]
            cases hc : I.evalHasColor ρ i x (bitLen (m + 1)) with
            | false =>
                simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_min]
                left; refine ⟨trivial, fun y' hy' => ?_⟩
                rcases Nat.eq_or_lt_of_le hy' with rfl | hlt
                · exact hc
                · exact hnone y' (by omega)
            | true =>
                simp only [↓reduceIte, Nat.min_self]
                exact Or.inr ⟨bitLen (m + 1), Nat.le_refl _, rfl, hc⟩
          · simp only [hpy, ne_eq, Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false,
              not_false_eq_true, ↓reduceIte]
            rw [Nat.min_eq_left (by omega)]
            exact Or.inr ⟨y, by omega, rfl, hcy⟩

/-- Compile any `PV1LogColorCPLS` (`c = |C|`) into a `PV1PLSInstance`:
states `s = pairNat i x` (`i ≤ a`, `x ≤ b`), initial state `pairNat 0 0`, cost
`if i ≤ a ∧ x ≤ b ∧ NoColor(i, x) then onesWord(|a|) - i else onesWord(|a|) + 1`, and step
`(i, x) ↦ (i + 1, f(i, x))` whenever `(i, x)` and `(i + 1, f(i, x))` are both uncolored and `i < a`. -/
def logColorCplsToPLS {ctx : Nat} (L : PV1LogColorCPLS ctx) : PV1PLSInstance ctx where
  bound := pairBoundTerm L.inst.aBound L.inst.bBound
  initRaw := pairTerm zeroTerm zeroTerm
  cost :=
    let aT := L.inst.aBound.rename Fin.succ
    let bT := L.inst.bBound.rename Fin.succ
    let cLogT := L.cLog.rename Fin.succ
    let iT := fstTerm (.var 0)
    let xT := sndTerm (.var 0)
    let findCur : PV1Term false (ctx + 1) :=
      .app (logColorFindLoop L.inst) (Fin.cases cLogT (Fin.cases xT (Fin.cases iT (fun j => .var j.succ))))
    let validUncol := andBTerm (leBTerm iT aT) (andBTerm (leBTerm xT bT) (eqBTerm findCur zeroTerm))
    iteTerm validUncol (bitNotLenTerm aT iT) (succTerm (onesLenTerm aT))
  nextRaw :=
    let pMap : Fin ctx → PV1Term false (ctx + 1) := fun j => .var j.succ
    let aT := L.inst.aBound.rename Fin.succ
    let bT := L.inst.bBound.rename Fin.succ
    let cLogT := L.cLog.rename Fin.succ
    let iT := fstTerm (.var 0)
    let xT := sndTerm (.var 0)
    let findCur : PV1Term false (ctx + 1) :=
      .app (logColorFindLoop L.inst) (Fin.cases cLogT (Fin.cases xT (Fin.cases iT pMap)))
    let xNext := L.inst.stepAt pMap iT xT
    let findNext : PV1Term false (ctx + 1) :=
      .app (logColorFindLoop L.inst) (Fin.cases cLogT (Fin.cases xNext (Fin.cases (succTerm iT) pMap)))
    let isValid := andBTerm (leBTerm iT aT) (andBTerm (leBTerm xT bT) (eqBTerm findCur zeroTerm))
    let canStep := andBTerm (ltBTerm iT aT) (eqBTerm findNext zeroTerm)
    iteTerm isValid (iteTerm canStep (pairTerm (succTerm iT) xNext) (.var 0))
      (pairTerm zeroTerm zeroTerm)
  proj := .var 0

/-- Witness-recovery `PV₁` term decoding any local optimum `s = pairNat i x` of
`logColorCplsToPLS L` back into a valid `CPLS` violation of `L.inst`. -/
def logColorDecodeFromPLS {ctx : Nat} (L : PV1LogColorCPLS ctx) : PV1Term false (ctx + 1) :=
  let pMap : Fin ctx → PV1Term false (ctx + 1) := fun j => .var j.succ
  let aT := L.inst.aBound.rename Fin.succ
  let cLogT := L.cLog.rename Fin.succ
  let findRoot : PV1Term false (ctx + 1) :=
    .app (logColorFindLoop L.inst) (Fin.cases cLogT (Fin.cases zeroTerm (Fin.cases zeroTerm pMap)))
  let iT := fstTerm (.var 0)
  let xT := sndTerm (.var 0)
  let xNext := L.inst.stepAt pMap iT xT
  let findNext : PV1Term false (ctx + 1) :=
    .app (logColorFindLoop L.inst) (Fin.cases cLogT (Fin.cases xNext (Fin.cases (succTerm iT) pMap)))
  let findCur : PV1Term false (ctx + 1) :=
    .app (logColorFindLoop L.inst) (Fin.cases cLogT (Fin.cases xT (Fin.cases iT pMap)))
  -- If root `(0, 0)` is colored, emit Type 1; else if `i = a`, emit Type 3; else emit Type 2!
  iteTerm findRoot (pairTerm zeroTerm (predTerm findRoot))
    (iteTerm (andBTerm (leBTerm iT aT) (andBTerm (leBTerm xT (L.inst.bBound.rename Fin.succ))
        (eqBTerm findCur zeroTerm)))
      (iteTerm (eqBTerm iT aT) (pairTerm twoTerm xT)
        (pairTerm oneTerm (pairTerm iT (pairTerm xT (predTerm findNext)))))
      (pairTerm twoTerm zeroTerm))

/-- **Log-Color `CPLS` Reduces to `PLS` (`logColorCpls_reduces_to_pls`, `[propext, Quot.sound]`):**
Every `PV1LogColorCPLS` (`c = |C|`) constructively many-one reduces (`ManyOneReduces`) to the
`PV1PLSInstance` `logColorCplsToPLS L`. -/
def logColorCpls_reduces_to_pls {ctx : Nat} (L : PV1LogColorCPLS ctx) :
    ManyOneReduces L.inst.toSearchProblem (plsToSearchProblem (logColorCplsToPLS L)) where
  instMap i := .proj i
  witMap := (logColorDecodeFromPLS L).toFunc
  sound ρ s hs := by
    have hopt := (plsToSearchProblem_isSolution_iff (logColorCplsToPLS L) ρ s).mp hs
    rw [L.inst.toSearchProblem_isSolution_iff, evalPV1Pure_toFunc]
    set aV := evalTermPure ρ L.inst.aBound
    set bV := evalTermPure ρ L.inst.bBound
    set cLogV := evalTermPure ρ L.cLog
    have hcEq : evalTermPure ρ L.inst.cBound = bitLen cLogV := by rw [L.hLog, evalTermPure_bitLenTerm']
    set W := onesWord (bitLen aV)
    set fRoot := evalPV1Pure (logColorFindLoop L.inst) (consEnv cLogV (consEnv 0 (consEnv 0 ρ)))
    have hmap1 : (fun j : Fin ctx => consEnv s ρ j.succ) = ρ := rfl
    have hfind_ev : ∀ (s0 : Nat),
        evalTermPure (consEnv s0 ρ)
          (.app (logColorFindLoop L.inst) (Fin.cases (L.cLog.rename Fin.succ)
            (Fin.cases (sndTerm (.var 0)) (Fin.cases (fstTerm (.var 0)) (fun j => .var j.succ))))) =
        evalPV1Pure (logColorFindLoop L.inst) (consEnv cLogV (consEnv (sndNat s0) (consEnv (fstNat s0) ρ))) := by
      intro s0
      rw [evalTermPure_app]
      congr 1; funext j; cases j using Fin.cases with
      | zero => exact evalTermPure_weaken s0 ρ L.cLog
      | succ q => cases q using Fin.cases with
        | zero =>
            simp only [Fin.cases_succ, Fin.cases_zero, evalTermPure_sndTerm, evalTermPure_var, consEnv_zero]
            rfl
        | succ r => cases r using Fin.cases with
          | zero =>
              simp only [Fin.cases_succ, Fin.cases_zero, evalTermPure_fstTerm, evalTermPure_var, consEnv_zero]
              rfl
          | succ _ => rfl
    have hcost_ev : ∀ s0 : Nat,
        evalTermPure (consEnv s0 ρ) (logColorCplsToPLS L).cost =
          if fstNat s0 ≤ aV ∧ sndNat s0 ≤ bV ∧
            evalPV1Pure (logColorFindLoop L.inst) (consEnv cLogV (consEnv (sndNat s0) (consEnv (fstNat s0) ρ))) = 0
          then W - fstNat s0
          else W + 1 := by
      intro s0
      simp only [logColorCplsToPLS, evalTermPure_iteTerm, evalTermPure_andBTerm,
        evalTermPure_leBTerm, evalTermPure_eqBTerm, evalTermPure_fstTerm, evalTermPure_sndTerm,
        evalTermPure_var, consEnv_zero, evalTermPure_zeroTerm, evalTermPure_weaken,
        evalTermPure_succTerm', evalTermPure_onesLenTerm, hfind_ev]
      change (if (if (if fstNat s0 ≤ aV then 1 else 0) ≠ 0 ∧
            (if (if sndNat s0 ≤ bV then 1 else 0) ≠ 0 ∧
              (if evalPV1Pure (logColorFindLoop L.inst)
                (consEnv cLogV (consEnv (sndNat s0) (consEnv (fstNat s0) ρ))) = 0
                then 1 else 0) ≠ 0 then 1 else 0) ≠ 0 then 1 else 0) = 0
        then W + 1
        else evalTermPure (consEnv s0 ρ)
          (bitNotLenTerm (L.inst.aBound.rename Fin.succ) (fstTerm (.var 0)))) = _
      by_cases hcond : fstNat s0 ≤ aV ∧ sndNat s0 ≤ bV ∧
          evalPV1Pure (logColorFindLoop L.inst) (consEnv cLogV (consEnv (sndNat s0) (consEnv (fstNat s0) ρ))) = 0
      · have hbn : evalTermPure (consEnv s0 ρ) (bitNotLenTerm (L.inst.aBound.rename Fin.succ) (fstTerm (.var 0))) =
            W - fstNat s0 := by
          rw [evalTermPure_bitNotLenTerm']
          · simp [evalTermPure_weaken, evalTermPure_fstTerm, W, aV]
          · simp [evalTermPure_weaken, evalTermPure_fstTerm]; exact hcond.1
        simp [hcond, hbn]
      · have hcond' : ¬ ((if fstNat s0 ≤ aV then 1 else 0) ≠ 0 ∧
            (if (if sndNat s0 ≤ bV then 1 else 0) ≠ 0 ∧
              (if evalPV1Pure (logColorFindLoop L.inst)
                (consEnv cLogV (consEnv (sndNat s0) (consEnv (fstNat s0) ρ))) = 0 then 1 else 0) ≠ 0
              then 1 else 0) ≠ 0) := by
          intro h; apply hcond; simp at h; exact h
        simp [hcond, hcond']
    have hfN : evalTermPure (consEnv s ρ)
        (.app (logColorFindLoop L.inst) (Fin.cases (L.cLog.rename Fin.succ)
          (Fin.cases (L.inst.stepAt (fun j => .var j.succ) (fstTerm (.var 0)) (sndTerm (.var 0)))
            (Fin.cases (succTerm (fstTerm (.var 0))) (fun j => .var j.succ))))) =
        evalPV1Pure (logColorFindLoop L.inst)
          (consEnv cLogV (consEnv (L.inst.evalStep ρ (fstNat s) (sndNat s)) (consEnv (fstNat s + 1) ρ))) := by
      rw [evalTermPure_app]
      congr 1; funext j; cases j using Fin.cases with
      | zero => exact evalTermPure_weaken s ρ L.cLog
      | succ q => cases q using Fin.cases with
        | zero => simp only [Fin.cases_succ, Fin.cases_zero, L.inst.eval_stepAt,
            evalTermPure_fstTerm, evalTermPure_sndTerm, evalTermPure_var, consEnv_zero, hmap1]; rfl
        | succ r => cases r using Fin.cases with
          | zero => simp only [Fin.cases_succ, Fin.cases_zero, evalTermPure_succTerm',
              evalTermPure_fstTerm, evalTermPure_var, consEnv_zero]; rfl
          | succ _ => rfl
    have hdec_ev : evalTermPure (consEnv s ρ) (logColorDecodeFromPLS L) =
        if fRoot ≠ 0 then pairNat 0 (fRoot - 1)
        else if fstNat s ≤ aV ∧ sndNat s ≤ bV ∧
            evalPV1Pure (logColorFindLoop L.inst) (consEnv cLogV (consEnv (sndNat s) (consEnv (fstNat s) ρ))) = 0
        then
          if fstNat s = aV then pairNat 2 (sndNat s)
          else
            let xN := L.inst.evalStep ρ (fstNat s) (sndNat s)
            let fN := evalPV1Pure (logColorFindLoop L.inst) (consEnv cLogV (consEnv xN (consEnv (fstNat s + 1) ρ)))
            pairNat 1 (pairNat (fstNat s) (pairNat (sndNat s) (fN - 1)))
        else pairNat 2 0 := by
      have hfR : evalTermPure (consEnv s ρ)
          (.app (logColorFindLoop L.inst) (Fin.cases (L.cLog.rename Fin.succ)
            (Fin.cases zeroTerm (Fin.cases zeroTerm (fun j => .var j.succ))))) = fRoot := by
        rw [evalTermPure_app]
        congr 1; funext j; cases j using Fin.cases with
        | zero => exact evalTermPure_weaken s ρ L.cLog
        | succ q => cases q using Fin.cases with
          | zero => rfl
          | succ r => cases r using Fin.cases <;> rfl
      simp only [logColorDecodeFromPLS, evalTermPure_iteTerm, evalTermPure_andBTerm,
        evalTermPure_leBTerm, evalTermPure_eqBTerm, evalTermPure_pairTerm, evalTermPure_predTerm',
        evalTermPure_fstTerm, evalTermPure_sndTerm, evalTermPure_var, consEnv_zero,
        evalTermPure_zeroTerm, evalTermPure_oneTerm, evalTermPure_twoTerm, evalTermPure_weaken,
        hfR, hfN, hfind_ev]
      by_cases hr : fRoot = 0
      · simp only [hr, ↓reduceIte, not_true_eq_false]
        by_cases hcond : fstNat s ≤ aV ∧ sndNat s ≤ bV ∧
            evalPV1Pure (logColorFindLoop L.inst) (consEnv cLogV (consEnv (sndNat s) (consEnv (fstNat s) ρ))) = 0
        · simp only [hcond, aV, bV, ↓reduceIte, Nat.one_ne_zero, and_self]
          by_cases ha : fstNat s = aV <;> simp [ha, aV]
        · have hcond' : ¬ ((if fstNat s ≤ aV then 1 else 0) ≠ 0 ∧
              (if (if sndNat s ≤ bV then 1 else 0) ≠ 0 ∧
                (if evalPV1Pure (logColorFindLoop L.inst)
                  (consEnv cLogV (consEnv (sndNat s) (consEnv (fstNat s) ρ))) = 0 then 1 else 0) ≠ 0
                then 1 else 0) ≠ 0) := by
            intro h; apply hcond; simp at h; exact h
          simp [hcond, hcond', aV, bV]
      · simp [hr]
    rw [hdec_ev]
    by_cases hr : fRoot = 0
    · simp only [hr, ne_eq, not_true_eq_false, ↓reduceIte]
      have hroot_le : pairNat 0 0 ≤ evalTermPure ρ (logColorCplsToPLS L).bound :=
        pairNat_le_pairBound ρ (Nat.zero_le aV) (Nat.zero_le bV)
      have hnext_ev : evalTermPure (consEnv s ρ) (logColorCplsToPLS L).next =
          if fstNat s ≤ aV ∧ sndNat s ≤ bV ∧
              evalPV1Pure (logColorFindLoop L.inst) (consEnv cLogV (consEnv (sndNat s) (consEnv (fstNat s) ρ))) = 0
          then
            if fstNat s < aV ∧
                evalPV1Pure (logColorFindLoop L.inst)
                  (consEnv cLogV (consEnv (L.inst.evalStep ρ (fstNat s) (sndNat s))
                    (consEnv (fstNat s + 1) ρ))) = 0
            then pairNat (fstNat s + 1) (L.inst.evalStep ρ (fstNat s) (sndNat s))
            else s
          else pairNat 0 0 := by
        simp only [PV1PLSInstance.next, logColorCplsToPLS, evalTermPure_minTerm,
          evalTermPure_iteTerm, evalTermPure_andBTerm, evalTermPure_leBTerm, evalTermPure_ltBTerm,
          evalTermPure_eqBTerm, evalTermPure_pairTerm, evalTermPure_succTerm', evalTermPure_fstTerm,
          evalTermPure_sndTerm, evalTermPure_var, consEnv_zero, evalTermPure_zeroTerm,
          evalTermPure_weaken, hfind_ev, hfN, L.inst.eval_stepAt, hmap1]
        by_cases hval : fstNat s ≤ aV ∧ sndNat s ≤ bV ∧
            evalPV1Pure (logColorFindLoop L.inst) (consEnv cLogV (consEnv (sndNat s) (consEnv (fstNat s) ρ))) = 0
        · simp only [hval, aV, bV, ↓reduceIte, Nat.one_ne_zero, and_self]
          by_cases hstep : fstNat s < aV ∧
              evalPV1Pure (logColorFindLoop L.inst)
                (consEnv cLogV (consEnv (L.inst.evalStep ρ (fstNat s) (sndNat s))
                  (consEnv (fstNat s + 1) ρ))) = 0
          · simp only [hstep, aV, ↓reduceIte, Nat.one_ne_zero, and_self]
            exact Nat.min_eq_left (pairNat_le_pairBound ρ (by omega) (L.inst.evalStep_le ρ _ _))
          · have hstep' : ¬ ((if fstNat s < aV then 1 else 0) ≠ 0 ∧
                (if evalPV1Pure (logColorFindLoop L.inst)
                  (consEnv cLogV (consEnv (L.inst.evalStep ρ (fstNat s) (sndNat s))
                    (consEnv (fstNat s + 1) ρ))) = 0 then 1 else 0) ≠ 0) := by
              intro h; apply hstep; simp at h; exact h
            simp only [hstep, hstep', aV, ↓reduceIte]
            exact Nat.min_eq_left hopt.1
        · have hval' : ¬ ((if fstNat s ≤ aV then 1 else 0) ≠ 0 ∧
              (if (if sndNat s ≤ bV then 1 else 0) ≠ 0 ∧
                (if evalPV1Pure (logColorFindLoop L.inst)
                  (consEnv cLogV (consEnv (sndNat s) (consEnv (fstNat s) ρ))) = 0 then 1 else 0) ≠ 0
                then 1 else 0) ≠ 0) := by
            intro h; apply hval; simp at h; exact h
          simp only [hval, hval', aV, bV, ↓reduceIte]
          exact Nat.min_eq_left hroot_le
      have hval : fstNat s ≤ aV ∧ sndNat s ≤ bV ∧
          evalPV1Pure (logColorFindLoop L.inst) (consEnv cLogV (consEnv (sndNat s) (consEnv (fstNat s) ρ))) = 0 := by
        by_contra hnv
        have hc1 : evalTermPure (consEnv s ρ) (logColorCplsToPLS L).cost = W + 1 := by
          rw [hcost_ev s]; simp [hnv]
        have hn1 : evalTermPure (consEnv s ρ) (logColorCplsToPLS L).next = pairNat 0 0 := by
          rw [hnext_ev]; simp [hnv]
        have hc2 : evalTermPure (consEnv (pairNat 0 0) ρ) (logColorCplsToPLS L).cost = W := by
          rw [hcost_ev (pairNat 0 0)]
          have hr' : evalPV1Pure (logColorFindLoop L.inst) (consEnv cLogV (consEnv 0 (consEnv 0 ρ))) = 0 := hr
          simp only [fstNat_pairNat, sndNat_pairNat, Nat.zero_le, true_and, hr', ↓reduceIte,
            Nat.sub_zero]
        have hle := hopt.2
        rw [hc1, hn1, hc2] at hle
        omega
      simp only [hval, true_and, ↓reduceIte]
      have hcur_uncol : ∀ y ≤ bitLen cLogV, L.inst.evalHasColor ρ (fstNat s) (sndNat s) y = false := by
        rcases evalPV1Pure_logColorFindLoop L.inst ρ (fstNat s) (sndNat s) cLogV with ⟨_, hnone⟩ | ⟨_, _, hne, _⟩
        · exact hnone
        · rw [hval.2.2] at hne; omega
      by_cases ha : fstNat s = aV
      · simp only [ha, ↓reduceIte]
        have hbot_f : L.inst.evalHasColor ρ aV (sndNat s) (L.inst.evalBotCol ρ (sndNat s)) = false := by
          rw [← ha]
          exact hcur_uncol _ (by rw [← hcEq]; exact L.inst.evalBotCol_le ρ (sndNat s))
        refine ⟨?_, Or.inr (Or.inr ⟨fstNat_pairNat 2 _, by rw [sndNat_pairNat]; exact hval.2.1,
          by rwa [sndNat_pairNat]⟩)⟩
        apply pairNat_le_pairBound ρ
        · rw [evalTermPure_twoTerm]
        · simp only [evalTermPure, evalTerm_maxTerm]
          exact Nat.le_trans hval.2.1 (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
      · simp only [ha, ↓reduceIte]
        set xN := L.inst.evalStep ρ (fstNat s) (sndNat s)
        set fN := evalPV1Pure (logColorFindLoop L.inst) (consEnv cLogV (consEnv xN (consEnv (fstNat s + 1) ρ)))
        have hltA : fstNat s < aV := by omega
        have hfN_ne : fN ≠ 0 := by
          intro hf0
          have hc1 : evalTermPure (consEnv s ρ) (logColorCplsToPLS L).cost = W - fstNat s := by
            rw [hcost_ev s]; simp [hval]
          have hn1 : evalTermPure (consEnv s ρ) (logColorCplsToPLS L).next = pairNat (fstNat s + 1) xN := by
            rw [hnext_ev]; simp [hval, hltA, hf0, xN]
          have hc2 : evalTermPure (consEnv (pairNat (fstNat s + 1) xN) ρ) (logColorCplsToPLS L).cost =
              W - (fstNat s + 1) := by
            rw [hcost_ev (pairNat (fstNat s + 1) xN)]
            simp only [fstNat_pairNat, sndNat_pairNat]
            have hok : fstNat s + 1 ≤ aV ∧ xN ≤ bV ∧
                evalPV1Pure (logColorFindLoop L.inst) (consEnv cLogV (consEnv xN (consEnv (fstNat s + 1) ρ))) = 0 :=
              ⟨by omega, L.inst.evalStep_le ρ _ _, hf0⟩
            simp [hok]
          have haW : aV ≤ W := by
            have hlt := lt_two_pow_bitLen aV
            simp only [W, onesWord]; omega
          have hle := hopt.2
          rw [hc1, hn1, hc2] at hle
          omega
        rcases evalPV1Pure_logColorFindLoop L.inst ρ (fstNat s + 1) xN cLogV with ⟨h0, _⟩ | ⟨y, hy, hfy, hcy⟩
        · exact absurd h0 hfN_ne
        · have hfsub : fN - 1 = y := by dsimp only [fN]; rw [hfy, Nat.add_sub_cancel]
          change pairNat 1 (pairNat (fstNat s) (pairNat (sndNat s) (fN - 1))) ≤
              evalTermPure ρ L.inst.witBound ∧
            L.inst.IsSolution ρ (pairNat 1 (pairNat (fstNat s) (pairNat (sndNat s) (fN - 1))))
          rw [hfsub]
          refine ⟨?_, Or.inr (Or.inl ⟨fstNat_pairNat 1 _, ?_, ?_, ?_, ?_, ?_⟩)⟩
          · apply pairNat_le_pairBound ρ
            · rw [evalTermPure_twoTerm]; omega
            · simp only [evalTermPure, evalTerm_maxTerm]
              apply Nat.le_trans _ (Nat.le_max_right _ _)
              apply Nat.le_trans _ (Nat.le_max_left _ _)
              exact pairNat_le_pairBound ρ hval.1
                (pairNat_le_pairBound ρ hval.2.1 (by rw [hcEq]; exact hy))
          · simp only [sndNat_pairNat, fstNat_pairNat]; omega
          · simp only [sndNat_pairNat, fstNat_pairNat]; exact hval.2.1
          · simp only [sndNat_pairNat]; rw [hcEq]; exact hy
          · simp only [sndNat_pairNat, fstNat_pairNat]; exact hcy
          · simp only [sndNat_pairNat, fstNat_pairNat]; exact hcur_uncol y hy
    · simp only [hr, ne_eq, not_false_eq_true, ↓reduceIte]
      rcases evalPV1Pure_logColorFindLoop L.inst ρ 0 0 cLogV with ⟨h0, _⟩ | ⟨y, hy, hfy, hcy⟩
      · exact absurd h0 hr
      · have hfr : fRoot - 1 = y := by dsimp only [fRoot]; rw [hfy, Nat.add_sub_cancel]
        rw [hfr]
        refine ⟨?_, Or.inl ⟨fstNat_pairNat 0 y, by rw [sndNat_pairNat, hcEq]; exact hy,
          by rwa [sndNat_pairNat]⟩⟩
        apply pairNat_le_pairBound ρ
        · rw [evalTermPure_twoTerm]; omega
        · simp only [evalTermPure, evalTerm_maxTerm]
          have hyC : y ≤ evalTermPure ρ L.inst.cBound := by rw [hcEq]; exact hy
          exact Nat.le_trans hyC (Nat.le_max_left _ _)

/-! ## Section 3: Syntactic Bounded-Arithmetic Totality (`T²₂ ⊢ CPLS`, `S³₂ ⊢ CPLS`, `S²₂ ⊢ LogColorCPLS`) -/

/-- `BussForm` atomic color predicate `G(tI, tX, tY)` (`colorPred(tY, tX, tI, params) = 1`). -/
def PV1CPLSInstance.hasColorBuss {ctx ctx' : Nat} (I : PV1CPLSInstance ctx)
    (pMap : Fin ctx → PV1Term false ctx') (tI tX tY : PV1Term false ctx') : BussForm ctx' :=
  .eq (I.colorPredAt pMap tI tX tY) oneTerm

/-- `hasColorBuss` is quantifier-free (`Σ₀ᵇ`). -/
theorem PV1CPLSInstance.isSigma0b_hasColorBuss {ctx ctx' : Nat} (I : PV1CPLSInstance ctx)
    (pMap : Fin ctx → PV1Term false ctx') (tI tX tY : PV1Term false ctx') :
    IsSigma0b (I.hasColorBuss pMap tI tX tY) = true := rfl

/-- Syntactic `Σ₁ᵇ` Type-1 `CPLS` violation formula: `∃ y ≤ c, G(0, 0, y)`. -/
def PV1CPLSInstance.type1Buss {ctx : Nat} (I : PV1CPLSInstance ctx) : BussForm ctx :=
  .exB I.cBound (I.hasColorBuss (fun j => .var j.succ) zeroTerm zeroTerm (.var 0))

/-- Syntactic `Σ₁ᵇ` Type-2 `CPLS` violation formula:
`∃ i ≤ a, ∃ x ≤ b, ∃ y ≤ c, i + 1 ≤ a ∧ G(i + 1, f(i, x), y) ∧ ¬ G(i, x, y)`. -/
def PV1CPLSInstance.type2Buss {ctx : Nat} (I : PV1CPLSInstance ctx) : BussForm ctx :=
  let p3 : Fin ctx → PV1Term false (ctx + 3) := fun j => .var j.succ.succ.succ
  let a3 := ((I.aBound.rename Fin.succ).rename Fin.succ).rename Fin.succ
  .exB I.aBound
    (.exB (I.bBound.rename Fin.succ)
      (.exB ((I.cBound.rename Fin.succ).rename Fin.succ)
        (.conj (.le (succTerm (.var 2)) a3)
          (.conj (I.hasColorBuss p3 (succTerm (.var 2)) (I.stepAt p3 (.var 2) (.var 1)) (.var 0))
            (.neg (I.hasColorBuss p3 (.var 2) (.var 1) (.var 0)))))))

/-- Syntactic `Σ₁ᵇ` Type-3 `CPLS` violation formula: `∃ x ≤ b, ¬ G(a, x, u(x))`. -/
def PV1CPLSInstance.type3Buss {ctx : Nat} (I : PV1CPLSInstance ctx) : BussForm ctx :=
  let p1 : Fin ctx → PV1Term false (ctx + 1) := fun j => .var j.succ
  .exB I.bBound (.neg (I.hasColorBuss p1 (I.aBound.rename Fin.succ) (.var 0) (I.botColAt p1 (.var 0))))

/-- Syntactic `Σ₁ᵇ` totality sentence `CPLS(I)` in `BussForm ctx`:
`type1Buss ∨ (type2Buss ∨ type3Buss)`. -/
def PV1CPLSInstance.totalityBussForm {ctx : Nat} (I : PV1CPLSInstance ctx) : BussForm ctx :=
  .disj I.type1Buss (.disj I.type2Buss I.type3Buss)

/-- `I.type1Buss`, `I.type2Buss`, `I.type3Buss`, and `I.totalityBussForm` are all `Σ₁ᵇ`. -/
theorem PV1CPLSInstance.isSigma1b_totalityBussForm {ctx : Nat} (I : PV1CPLSInstance ctx) :
    IsSigma1b I.type1Buss = true ∧ IsSigma1b I.type2Buss = true ∧
    IsSigma1b I.type3Buss = true ∧ IsSigma1b I.totalityBussForm = true :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Standard-model semantics of `I.totalityBussForm`: holds iff `∃ sol, I.IsSolution ρ sol`. -/
theorem PV1CPLSInstance.sat_totalityBussForm_iff {ctx : Nat} (I : PV1CPLSInstance ctx)
    (ρ : Fin ctx → Nat) :
    Sat ρ I.totalityBussForm ↔ ∃ sol : Nat, I.IsSolution ρ sol := by
  have heq_ev : ∀ {c : Nat} (e : Fin c → Nat) (t : PV1Term false c),
      BussS12Witnessing.evalTermPure e t = evalTermPure e t := fun _ _ => rfl
  constructor
  · intro h
    rcases h with ⟨y, hy, hcol⟩ | ⟨i, hi, x, hx, y, hy, hi1, hnext, hcur⟩ | ⟨x, hx, hbot⟩
    · refine ⟨pairNat 0 y, Or.inl ⟨fstNat_pairNat 0 y, by rwa [sndNat_pairNat], ?_⟩⟩
      rw [sndNat_pairNat]; simp only [PV1CPLSInstance.evalHasColor, decide_eq_true_eq]
      simp only [PV1CPLSInstance.hasColorBuss, Sat, heq_ev, I.eval_colorPredAt,
        evalTermPure_zeroTerm, evalTermPure_oneTerm, evalTermPure_var, consEnv_zero] at hcol
      exact hcol
    · refine ⟨pairNat 1 (pairNat i (pairNat x y)),
        Or.inr (Or.inl ⟨fstNat_pairNat 1 _, ?_, ?_, ?_, ?_, ?_⟩)⟩
      · simp only [Sat, heq_ev, evalTermPure_succTerm', evalTermPure_var, consEnv_two',
          evalTermPure_weaken] at hi1
        simpa only [sndNat_pairNat, fstNat_pairNat] using hi1
      · simp only [heq_ev, evalTermPure_weaken] at hx
        simpa only [sndNat_pairNat, fstNat_pairNat] using hx
      · simp only [heq_ev, evalTermPure_weaken] at hy
        simpa only [sndNat_pairNat] using hy
      · simp only [sndNat_pairNat, fstNat_pairNat, PV1CPLSInstance.evalHasColor, decide_eq_true_eq]
        simp only [PV1CPLSInstance.hasColorBuss, Sat, heq_ev, I.eval_colorPredAt, I.eval_stepAt,
          evalTermPure_succTerm', evalTermPure_oneTerm, evalTermPure_var, consEnv_zero,
          consEnv_one', consEnv_two'] at hnext
        exact hnext
      · simp only [sndNat_pairNat, fstNat_pairNat, PV1CPLSInstance.evalHasColor,
          decide_eq_false_iff_not]
        simp only [PV1CPLSInstance.hasColorBuss, Sat, heq_ev, I.eval_colorPredAt,
          evalTermPure_oneTerm, evalTermPure_var, consEnv_zero, consEnv_one', consEnv_two'] at hcur
        exact hcur
    · refine ⟨pairNat 2 x, Or.inr (Or.inr ⟨fstNat_pairNat 2 x, by rwa [sndNat_pairNat], ?_⟩)⟩
      rw [sndNat_pairNat]; simp only [PV1CPLSInstance.evalHasColor, decide_eq_false_iff_not]
      simp only [PV1CPLSInstance.hasColorBuss, Sat, heq_ev, I.eval_colorPredAt, I.eval_botColAt,
        evalTermPure_oneTerm, evalTermPure_var, consEnv_zero, evalTermPure_weaken] at hbot
      exact hbot
  · rintro ⟨sol, hsol⟩
    rcases hsol with ⟨_, hy, hcol⟩ | ⟨_, hi1, hx, hy, hnext, hcur⟩ | ⟨_, hx, hbot⟩
    · left; refine ⟨sndNat sol, hy, ?_⟩
      simp only [PV1CPLSInstance.evalHasColor, decide_eq_true_eq] at hcol
      simp only [PV1CPLSInstance.hasColorBuss, Sat, heq_ev, I.eval_colorPredAt,
        evalTermPure_zeroTerm, evalTermPure_oneTerm, evalTermPure_var, consEnv_zero]
      exact hcol
    · right; left
      refine ⟨fstNat (sndNat sol), Nat.le_of_succ_le hi1, fstNat (sndNat (sndNat sol)),
        by simpa only [heq_ev, evalTermPure_weaken] using hx,
        sndNat (sndNat (sndNat sol)), by simpa only [heq_ev, evalTermPure_weaken] using hy,
        by simpa only [Sat, heq_ev, evalTermPure_succTerm', evalTermPure_var, consEnv_two',
          evalTermPure_weaken] using hi1, ?_, ?_⟩
      · simp only [PV1CPLSInstance.evalHasColor, decide_eq_true_eq] at hnext
        simp only [PV1CPLSInstance.hasColorBuss, Sat, heq_ev, I.eval_colorPredAt, I.eval_stepAt,
          evalTermPure_succTerm', evalTermPure_oneTerm, evalTermPure_var, consEnv_zero,
          consEnv_one', consEnv_two']
        exact hnext
      · simp only [PV1CPLSInstance.evalHasColor, decide_eq_false_iff_not] at hcur
        simp only [PV1CPLSInstance.hasColorBuss, Sat, heq_ev, I.eval_colorPredAt,
          evalTermPure_oneTerm, evalTermPure_var, consEnv_zero, consEnv_one', consEnv_two']
        exact hcur
    · right; right
      refine ⟨sndNat sol, hx, ?_⟩
      simp only [PV1CPLSInstance.evalHasColor, decide_eq_false_iff_not] at hbot
      simp only [PV1CPLSInstance.hasColorBuss, Sat, heq_ev, I.eval_colorPredAt, I.eval_botColAt,
        evalTermPure_oneTerm, evalTermPure_var, consEnv_zero, evalTermPure_weaken]
      exact hbot

/-- `LKBProof` helper: `min(a, b) ≤ b` is derivable at any level `fLvl` from `leTotal`,
`minEqLeft`, and `minEqRight`. -/
theorem lkb_minLeRight {mode : IndMode} {fLvl indLvl ctx : Nat}
    {Γ Δ : List (BussForm ctx)} (hΔ : AllSigmaKb fLvl Δ) (a b : PV1Term false ctx) :
    LKBProof mode fLvl indLvl Γ (.le (minTerm a b) b :: Δ) := by
  have h0 := isSigmaKb_of_isSigma0b fLvl (φ := .le a b) rfl
  have h0' := isSigmaKb_of_isSigma0b fLvl (φ := .le b a) rfl
  apply LKBProof.cut (.disj (.le a b) (.le b a)) (isSigmaKb_of_isSigma0b fLvl rfl)
  · exact .basicAx (.leTotal a b) List.mem_cons_self
  · apply LKBProof.disjL h0 h0'
    · have heq : LKBProof mode fLvl indLvl (.le a b :: Γ) (.eq (minTerm a b) a :: Δ) :=
        lkb_arithImpl hΔ rfl rfl (.minEqLeft a b) (.ax List.mem_cons_self List.mem_cons_self h0)
      have hsym := lkb_eqSymm hΔ (minTerm a b) a heq
      have hsub := lkb_cutEqSubstR hΔ a (minTerm a b) (.le (.var 0) (b.rename Fin.succ))
        (isSigmaKb_of_isSigma0b fLvl rfl) hsym
        (by
          rw [BussForm.subst, pv1Term_substOne_rename_pub]
          exact .ax List.mem_cons_self List.mem_cons_self h0)
      rwa [BussForm.subst, pv1Term_substOne_rename_pub] at hsub
    · have heq : LKBProof mode fLvl indLvl (.le b a :: Γ) (.eq (minTerm a b) b :: Δ) :=
        lkb_arithImpl hΔ rfl rfl (.minEqRight a b) (.ax List.mem_cons_self List.mem_cons_self h0')
      have hsym := lkb_eqSymm hΔ (minTerm a b) b heq
      have hsub := lkb_cutEqSubstR hΔ b (minTerm a b) (.le (.var 0) (b.rename Fin.succ))
        (isSigmaKb_of_isSigma0b fLvl rfl) hsym
        (by
          rw [BussForm.subst, pv1Term_substOne_rename_pub]
          exact .basicAx (.leRefl b) List.mem_cons_self)
      rwa [BussForm.subst, pv1Term_substOne_rename_pub] at hsub

/-- Helper: syntactic substitution into `I.stepAt`. -/
private theorem stepAt_subst {ctx c₁ c₂ : Nat} (I : PV1CPLSInstance ctx)
    (pMap : Fin ctx → PV1Term false c₁) (tI tX : PV1Term false c₁)
    (σ : Fin c₁ → PV1Term false c₂) :
    (I.stepAt pMap tI tX).subst σ = I.stepAt (fun j => (pMap j).subst σ) (tI.subst σ) (tX.subst σ) := by
  simp only [PV1CPLSInstance.stepAt, pv1Term_subst_subst_pub]
  congr 1; funext j; cases j using Fin.cases with
  | zero => rfl
  | succ q => cases q using Fin.cases <;> rfl

/-- Helper: syntactic substitution into `I.botColAt`. -/
private theorem botColAt_subst {ctx c₁ c₂ : Nat} (I : PV1CPLSInstance ctx)
    (pMap : Fin ctx → PV1Term false c₁) (tX : PV1Term false c₁)
    (σ : Fin c₁ → PV1Term false c₂) :
    (I.botColAt pMap tX).subst σ = I.botColAt (fun j => (pMap j).subst σ) (tX.subst σ) := by
  simp only [PV1CPLSInstance.botColAt, pv1Term_subst_subst_pub]
  congr 1; funext j; cases j using Fin.cases <;> rfl

/-- Helper: syntactic substitution into `I.colorPredAt`. -/
private theorem colorPredAt_subst {ctx c₁ c₂ : Nat} (I : PV1CPLSInstance ctx)
    (pMap : Fin ctx → PV1Term false c₁) (tI tX tY : PV1Term false c₁)
    (σ : Fin c₁ → PV1Term false c₂) :
    (I.colorPredAt pMap tI tX tY).subst σ =
      I.colorPredAt (fun j => (pMap j).subst σ) (tI.subst σ) (tX.subst σ) (tY.subst σ) := by
  simp only [PV1CPLSInstance.colorPredAt, pv1Term_subst_subst_pub]
  congr 1; funext j; cases j using Fin.cases with
  | zero => rfl
  | succ q => cases q using Fin.cases with
    | zero => rfl
    | succ r => cases r using Fin.cases <;> rfl

/-- Helper: renaming preserves `zeroTerm`. -/
@[simp] private theorem pv1Term_rename_zeroTerm {c₁ c₂ : Nat} (r : Fin c₁ → Fin c₂) :
    (zeroTerm (b := false) (ctx := c₁)).rename r = zeroTerm := by
  simp only [zeroTerm, PV1Term.rename]; congr 1; funext i; exact i.elim0

/-- Helper: substitution preserves `zeroTerm`. -/
@[simp] private theorem pv1Term_subst_zeroTerm {c₁ c₂ : Nat} (σ : Fin c₁ → PV1Term false c₂) :
    (zeroTerm (b := false) (ctx := c₁)).subst σ = zeroTerm := by
  simp only [zeroTerm, PV1Term.subst]; congr 1; funext i; exact i.elim0

/-- Helper: renaming preserves `oneTerm`. -/
@[simp] private theorem pv1Term_rename_oneTerm {c₁ c₂ : Nat} (r : Fin c₁ → Fin c₂) :
    (oneTerm (b := false) (ctx := c₁)).rename r = oneTerm := by
  simp only [oneTerm, PV1Term.rename, pv1Term_rename_zeroTerm]

/-- Helper: substitution preserves `oneTerm`. -/
@[simp] private theorem pv1Term_subst_oneTerm {c₁ c₂ : Nat} (σ : Fin c₁ → PV1Term false c₂) :
    (oneTerm (b := false) (ctx := c₁)).subst σ = oneTerm := by
  simp only [oneTerm, PV1Term.subst, pv1Term_subst_zeroTerm]

/-- Helper: lifted single substitution cancels the second `Fin.succ` shift. -/
private theorem pv1Term_subst_liftSubst_substOne_rename2 {ctx : Nat}
    (t : PV1Term false ctx) (u : PV1Term false ctx) :
    ((t.rename Fin.succ).rename Fin.succ).subst (liftSubst (substOne u)) = t.rename Fin.succ := by
  rw [pv1Term_subst_rename_pub, pv1Term_subst_rename_pub, ← pv1Term_subst_var_pub]
  rfl

/-- Helper: doubly lifted single substitution cancels the third `Fin.succ` shift. -/
private theorem pv1Term_subst_liftSubst2_substOne_rename3 {ctx : Nat}
    (t : PV1Term false ctx) (u : PV1Term false ctx) :
    (((t.rename Fin.succ).rename Fin.succ).rename Fin.succ).subst
      (liftSubst (liftSubst (substOne u))) = (t.rename Fin.succ).rename Fin.succ := by
  rw [pv1Term_subst_rename_pub, pv1Term_subst_rename_pub, pv1Term_subst_rename_pub,
    ← pv1Term_subst_var_pub, pv1Term_subst_rename_pub]
  rfl

/-- Helper: substitution commutes with `succTerm`. -/
@[simp] private theorem pv1Term_subst_succTerm {c₁ c₂ : Nat}
    (σ : Fin c₁ → PV1Term false c₂) (t : PV1Term false c₁) :
    (succTerm t).subst σ = succTerm (t.subst σ) := by
  simp only [succTerm, PV1Term.subst]

/-- Helper: renaming commutes with `succTerm`. -/
@[simp] private theorem pv1Term_rename_succTerm {c₁ c₂ : Nat}
    (r : Fin c₁ → Fin c₂) (t : PV1Term false c₁) :
    (succTerm t).rename r = succTerm (t.rename r) := by
  simp only [succTerm, PV1Term.rename]

/-- Helper: syntactic renaming of `I.stepAt`. -/
private theorem stepAt_rename {ctx c₁ c₂ : Nat} (I : PV1CPLSInstance ctx)
    (pMap : Fin ctx → PV1Term false c₁) (tI tX : PV1Term false c₁)
    (r : Fin c₁ → Fin c₂) :
    (I.stepAt pMap tI tX).rename r =
      I.stepAt (fun j => (pMap j).rename r) (tI.rename r) (tX.rename r) := by
  rw [← pv1Term_subst_var_pub, stepAt_subst]
  congr 1
  · funext j; exact pv1Term_subst_var_pub r (pMap j)
  · exact pv1Term_subst_var_pub r tI
  · exact pv1Term_subst_var_pub r tX

/-- Helper: `liftRen Fin.succ` on a `Fin.succ`-shifted term equals `Fin.succ`. -/
private theorem pv1Term_rename_liftRen_succ_rename_succ {ctx : Nat} (t : PV1Term false ctx) :
    (t.rename Fin.succ).rename (liftRen Fin.succ) = (t.rename Fin.succ).rename Fin.succ := by
  rw [pv1Term_rename_rename_pub, pv1Term_rename_rename_pub]; rfl

/-- Helper: `substZeroInPlace` ignores variables shifted past index `0`. -/
private theorem pv1Term_subst_substZeroInPlace_rename_succ {ctx : Nat}
    (t : PV1Term false ctx) (u : PV1Term false (ctx + 1)) :
    (t.rename Fin.succ).subst (substZeroInPlace u) = t.rename Fin.succ := by
  rw [pv1Term_subst_rename_pub, ← pv1Term_subst_var_pub]; rfl

/-- Helper: lifted `substZeroInPlace` ignores doubly shifted terms. -/
private theorem pv1Term_subst_lift_substZeroInPlace_rename2 {ctx : Nat}
    (t : PV1Term false ctx) (u : PV1Term false (ctx + 1)) :
    ((t.rename Fin.succ).rename Fin.succ).subst (liftSubst (substZeroInPlace u)) =
      (t.rename Fin.succ).rename Fin.succ := by
  rw [pv1Term_subst_rename_pub, pv1Term_subst_rename_pub, ← pv1Term_subst_var_pub,
    pv1Term_subst_rename_pub]
  rfl

/-- Helper: syntactic renaming of `I.hasColorBuss`. -/
private theorem hasColorBuss_rename {ctx c₁ c₂ : Nat} (I : PV1CPLSInstance ctx)
    (pMap : Fin ctx → PV1Term false c₁) (tI tX tY : PV1Term false c₁)
    (r : Fin c₁ → Fin c₂) :
    (I.hasColorBuss pMap tI tX tY).rename r =
      I.hasColorBuss (fun j => (pMap j).rename r) (tI.rename r) (tX.rename r) (tY.rename r) := by
  rw [← bussForm_subst_var_pub]
  simp only [PV1CPLSInstance.hasColorBuss, BussForm.subst, colorPredAt_subst, pv1Term_subst_oneTerm]
  congr 1
  congr 1
  · funext j; exact pv1Term_subst_var_pub r (pMap j)
  · exact pv1Term_subst_var_pub r tI
  · exact pv1Term_subst_var_pub r tX
  · exact pv1Term_subst_var_pub r tY

/-- Helper: syntactic substitution into `I.hasColorBuss`. -/
private theorem hasColorBuss_subst {ctx c₁ c₂ : Nat} (I : PV1CPLSInstance ctx)
    (pMap : Fin ctx → PV1Term false c₁) (tI tX tY : PV1Term false c₁)
    (σ : Fin c₁ → PV1Term false c₂) :
    (I.hasColorBuss pMap tI tX tY).subst σ =
      I.hasColorBuss (fun j => (pMap j).subst σ) (tI.subst σ) (tX.subst σ) (tY.subst σ) := by
  simp only [PV1CPLSInstance.hasColorBuss, BussForm.subst, colorPredAt_subst, pv1Term_subst_oneTerm]

/-- **Krajíček–Skelley–Thapen (2007) Lemma 3 (`t22_proves_cpls`):**
Every `PV1CPLSInstance I` is provably total in `T²₂` (`Ti2Proof 2 [] [I.totalityBussForm]`) via
linear `Σ₂ᵇ-IND` on `Φ(i) := ∃ x ≤ b, ∀ y ≤ c, ¬ G(i, x, y)`. -/
theorem t22_proves_cpls {ctx : Nat} (I : PV1CPLSInstance ctx) :
    Ti2Proof 2 [] [I.totalityBussForm] := by
  let Δ : List (BussForm ctx) := [I.type1Buss, I.type2Buss, I.type3Buss]
  have hΔ : AllSigmaKb 2 Δ := fun φ hφ => by
    simp only [Δ, List.mem_cons, List.not_mem_nil, or_false] at hφ
    rcases hφ with rfl | rfl | rfl <;>
      exact isSigmaKb_succ (by rw [isSigmaKb_one]; rfl)
  -- Induction invariant `Φ(i)` in context `ctx + 1` (`var 0 = i`):
  let p3 : Fin ctx → PV1Term false (ctx + 3) := fun j => .var j.succ.succ.succ
  let Φ : BussForm (ctx + 1) :=
    .exB (I.bBound.rename Fin.succ)
      (.allB ((I.cBound.rename Fin.succ).rename Fin.succ)
        (.neg (I.hasColorBuss p3 (.var 2) (.var 1) (.var 0))))
  have hΦ : IsSigmaKb 2 Φ = true := rfl
  -- Step 1: Prove `[] ⊢ Φ(a) :: Δ` by linear `Σ₂ᵇ-IND` on `i = 0 .. a`:
  have hInd : Ti2Proof 2 [] (Φ.subst (substOne I.aBound) :: Δ) := by
    apply LKBProof.ind Φ I.aBound rfl hΦ hΔ
    · -- Base `i = 0`: witness `x = 0`!
      have hsub0 : Φ.subst (substOne zeroTerm) =
          .exB I.bBound (.allB (I.cBound.rename Fin.succ)
            (.neg (I.hasColorBuss (fun j => .var j.succ.succ) zeroTerm (.var 1) (.var 0)))) := by
        simp only [Φ, BussForm.subst, hasColorBuss_subst, pv1Term_substOne_rename_pub,
          pv1Term_subst_liftSubst_substOne_rename2]
        congr 1; congr 1; congr 1; congr 1
        change ((zeroTerm (b := false) (ctx := ctx)).rename Fin.succ).rename Fin.succ = zeroTerm
        simp only [pv1Term_rename_zeroTerm]
      rw [hsub0]
      apply LKBProof.exBR zeroTerm (by omega) hΔ
      · exact .basicAx (.leZero I.bBound) List.mem_cons_self
      · have hsubX : (BussForm.allB (I.cBound.rename Fin.succ)
            (.neg (I.hasColorBuss (fun j => .var j.succ.succ) zeroTerm (.var 1) (.var 0)))).subst
            (substOne zeroTerm) =
            .allB I.cBound (.neg (I.hasColorBuss (fun j => .var j.succ) zeroTerm zeroTerm (.var 0))) := by
          simp only [BussForm.subst, hasColorBuss_subst, pv1Term_substOne_rename_pub,
            pv1Term_subst_zeroTerm]
          congr 1; congr 1; congr 1
          change (zeroTerm (b := false) (ctx := ctx)).rename Fin.succ = zeroTerm
          simp only [pv1Term_rename_zeroTerm]
        rw [hsubX]
        apply LKBProof.allBR (by omega) rfl hΔ
        let Δ1 := Δ.map (·.rename Fin.succ)
        have hΔ1 : AllSigmaKb 2 Δ1 := allSigmaKb_map_rename Fin.succ hΔ
        apply LKBProof.negR (isLowerKb_of_isSigma0b 2 rfl)
        -- Goal: `G(0, 0, y), y ≤ c ⊢ Δ1`; witness `type1Buss.rename Fin.succ ∈ Δ1` with `y = .var 0`!
        have hT1_ren : I.type1Buss.rename Fin.succ =
            .exB (I.cBound.rename Fin.succ)
              (I.hasColorBuss (fun j => .var j.succ.succ) zeroTerm zeroTerm (.var 0)) := by
          simp only [PV1CPLSInstance.type1Buss, BussForm.rename, hasColorBuss_rename,
            pv1Term_rename_zeroTerm]; rfl
        have hT1_mem : I.type1Buss.rename Fin.succ ∈ Δ1 := List.mem_map_of_mem List.mem_cons_self
        have hT1_ok : IsSigmaKb 2 (I.type1Buss.rename Fin.succ) = true := by
          rw [isSigmaKb_rename]; exact hΔ _ List.mem_cons_self
        refine .weaken (fun _ h => h) (fun δ hδ => ?_) (allSigmaKb_cons hT1_ok hΔ1) ?_
        · rcases List.mem_cons.mp hδ with rfl | h'
          · exact hT1_mem
          · exact h'
        · rw [hT1_ren]
          apply LKBProof.exBR (.var 0) (by omega) hΔ1
          · exact .ax (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self
              (isSigmaKb_of_isSigma0b 2 rfl)
          · have hsubY : (I.hasColorBuss (fun j => .var j.succ.succ) zeroTerm zeroTerm (.var 0)).subst
                (substOne (.var 0)) =
                I.hasColorBuss (fun j => .var j.succ) zeroTerm zeroTerm (.var 0) := by
              simp only [hasColorBuss_subst, pv1Term_subst_zeroTerm]; rfl
            rw [hsubY]
            exact .ax List.mem_cons_self List.mem_cons_self (isSigmaKb_of_isSigma0b 2 rfl)
    · -- Inductive step `Φ(i), i + 1 ≤ a ⊢ Φ(i + 1) :: Δ↑`:
      let Δ1 := Δ.map (·.rename Fin.succ)
      have hΔ1 : AllSigmaKb 2 Δ1 := allSigmaKb_map_rename Fin.succ hΔ
      apply LKBProof.exBL (by omega)
      -- Context `ctx + 2`: `var 0 = x`, `var 1 = i`, tail `= ρ`.
      let p2 : Fin ctx → PV1Term false (ctx + 2) := fun j => .var j.succ.succ
      let a2 : PV1Term false (ctx + 2) := (I.aBound.rename Fin.succ).rename Fin.succ
      let b2 : PV1Term false (ctx + 2) := (I.bBound.rename Fin.succ).rename Fin.succ
      let c2 : PV1Term false (ctx + 2) := (I.cBound.rename Fin.succ).rename Fin.succ
      let Δ2 := Δ1.map (·.rename Fin.succ)
      have hΔ2 : AllSigmaKb 2 Δ2 := allSigmaKb_map_rename Fin.succ hΔ1
      let xNext : PV1Term false (ctx + 2) := I.stepAt p2 (.var 1) (.var 0)
      have hGoal_eq : (Φ.subst (substZeroInPlace (succTerm (.var 0)))).rename Fin.succ =
          .exB b2 (.allB (c2.rename Fin.succ)
            (.neg (I.hasColorBuss (fun j => .var j.succ.succ.succ.succ)
              (succTerm (.var 3)) (.var 1) (.var 0)))) := by
        simp only [Φ, BussForm.subst, BussForm.rename, hasColorBuss_subst, hasColorBuss_rename,
          pv1Term_subst_substZeroInPlace_rename_succ, pv1Term_subst_lift_substZeroInPlace_rename2,
          pv1Term_rename_liftRen_succ_rename_succ]
        congr 1
      change Ti2Proof 2 _ ((Φ.subst (substZeroInPlace (succTerm (.var 0)))).rename Fin.succ :: Δ2)
      rw [hGoal_eq]
      apply LKBProof.exBR xNext (by omega) hΔ2
      · -- `xNext ≤ b2`:
        have hstep_eq : xNext = minTerm (I.stepRaw.subst (Fin.cases (.var 0) (Fin.cases (.var 1) p2))) b2 := by
          simp only [xNext, PV1CPLSInstance.stepAt, PV1CPLSInstance.step, minTerm, condTerm,
            PV1Term.subst]
          congr 1; funext j; fin_cases j
          · simp only [vec3, ↓reduceIte, PV1Term.subst]
            congr 1; funext k; fin_cases k
            · rfl
            · simp only [vec2, Fin.val_one, Nat.one_ne_zero, ↓reduceIte, pv1Term_subst_rename_pub]
              dsimp only [b2]; rw [← pv1Term_subst_var_pub, ← pv1Term_subst_var_pub,
                pv1Term_subst_subst_pub]; rfl
          · rfl
          · simp only [vec3, Fin.val_two, Nat.reduceEqDiff, ↓reduceIte, pv1Term_subst_rename_pub]
            dsimp only [b2]; rw [← pv1Term_subst_var_pub, ← pv1Term_subst_var_pub,
              pv1Term_subst_subst_pub]; rfl
        rw [hstep_eq]
        exact lkb_minLeRight hΔ2 _ b2
      · have hsubN' : (BussForm.allB (c2.rename Fin.succ)
            (.neg (I.hasColorBuss (fun j => .var j.succ.succ.succ.succ)
              (succTerm (.var 3)) (.var 1) (.var 0)))).subst (substOne xNext) =
            .allB c2 (.neg (I.hasColorBuss (fun j => .var j.succ.succ.succ)
              (succTerm (.var 2)) (xNext.rename Fin.succ) (.var 0))) := by
          simp only [BussForm.subst, hasColorBuss_subst, pv1Term_substOne_rename_pub]
          rfl
        rw [hsubN']
        apply LKBProof.allBR (by omega) rfl hΔ2
        -- Context `ctx + 3`: `var 0 = y`, `var 1 = x`, `var 2 = i`, tail `= ρ`.
        let Δ3 := Δ2.map (·.rename Fin.succ)
        have hΔ3 : AllSigmaKb 2 Δ3 := allSigmaKb_map_rename Fin.succ hΔ2
        apply LKBProof.negR (isLowerKb_of_isSigma0b 2 rfl)
        -- Antecedent has: `G(i+1, step(i,x), y)`, `y ≤ c3`, `x ≤ b3`, `∀ y ≤ c3, ¬ G(i, x, y)`, `i + 1 ≤ a3`!
        let a3 := a2.rename Fin.succ
        let b3 := b2.rename Fin.succ
        let c3 := c2.rename Fin.succ
        have hxN_ren : xNext.rename Fin.succ = I.stepAt p3 (.var 2) (.var 1) := by
          rw [← pv1Term_subst_var_pub]
          simp only [xNext, stepAt_subst]; rfl
        let Γ3 : List (BussForm (ctx + 3)) :=
          (I.hasColorBuss p3 (succTerm (.var 2)) (xNext.rename Fin.succ) (.var 0)) ::
          (BussForm.le (.var 0) c3) ::
          (([BussForm.le (.var 0) b2,
             BussForm.allB c2 (.neg (I.hasColorBuss p3 (.var 2) (.var 1) (.var 0)))] ++
            ([BussForm.le (succTerm (.var 0)) (I.aBound.rename Fin.succ)] : List (BussForm (ctx + 1))).map
              (BussForm.rename Fin.succ)).map (BussForm.rename Fin.succ))
        have hAll_mem : BussForm.allB c3 (.neg (I.hasColorBuss (fun j => .var j.succ.succ.succ.succ)
            (.var 3) (.var 2) (.var 0))) ∈ Γ3 := by
          apply List.mem_cons_of_mem; apply List.mem_cons_of_mem
          rw [List.cons_append, List.cons_append, List.map_cons, List.map_cons]
          apply List.mem_cons_of_mem
          have hr : (BussForm.allB c2 (.neg (I.hasColorBuss p3 (.var 2) (.var 1) (.var 0)))).rename Fin.succ =
              .allB c3 (.neg (I.hasColorBuss (fun j => .var j.succ.succ.succ.succ)
                (.var 3) (.var 2) (.var 0))) := by
            simp only [BussForm.rename, hasColorBuss_rename]; rfl
          rw [hr]; exact List.mem_cons_self
        -- Instantiate `∀ y ≤ c3, ¬ G(i, x, y)` at `y = .var 0` via `allBL`:
        have hNegCur : Ti2Proof 2 (.neg (I.hasColorBuss p3 (.var 2) (.var 1) (.var 0)) :: Γ3) Δ3 := by
          -- Witness `type2Buss` in `Δ3` with `(.var 2, .var 1, .var 0)`!
          have hT2_mem : ((I.type2Buss.rename Fin.succ).rename Fin.succ).rename Fin.succ ∈ Δ3 :=
            List.mem_map_of_mem (List.mem_map_of_mem (List.mem_map_of_mem
              (List.mem_cons_of_mem _ List.mem_cons_self)))
          have hT2_ok : IsSigmaKb 2 (((I.type2Buss.rename Fin.succ).rename Fin.succ).rename Fin.succ) = true := by
            simp only [isSigmaKb_rename]
            exact hΔ _ (List.mem_cons_of_mem _ List.mem_cons_self)
          refine .weaken (fun _ h => h) (fun δ hδ => ?_) (allSigmaKb_cons hT2_ok hΔ3) ?_
          · rcases List.mem_cons.mp hδ with rfl | h'
            · exact hT2_mem
            · exact h'
          · have hT2_ren : ((I.type2Buss.rename Fin.succ).rename Fin.succ).rename Fin.succ =
                .exB a3 (.exB (b3.rename Fin.succ) (.exB ((c3.rename Fin.succ).rename Fin.succ)
                  (.conj (.le (succTerm (.var 2)) (((a3.rename Fin.succ).rename Fin.succ).rename Fin.succ))
                    (.conj (I.hasColorBuss (fun j => .var j.succ.succ.succ.succ.succ.succ)
                        (succTerm (.var 2)) (I.stepAt (fun j => .var j.succ.succ.succ.succ.succ.succ)
                          (.var 2) (.var 1)) (.var 0))
                      (.neg (I.hasColorBuss (fun j => .var j.succ.succ.succ.succ.succ.succ)
                        (.var 2) (.var 1) (.var 0))))))) := by
              simp only [PV1CPLSInstance.type2Buss, BussForm.rename, hasColorBuss_rename,
                stepAt_rename, pv1Term_rename_succTerm, a3, a2, b3, b2, c3, c2,
                pv1Term_rename_rename_pub]; rfl
            rw [hT2_ren]
            -- Witness `i = .var 2`, `x = .var 1`, `y = .var 0`:
            have hi_le_a3 : Ti2Proof 2 (.neg (I.hasColorBuss p3 (.var 2) (.var 1) (.var 0)) :: Γ3)
                (.le (.var 2) a3 :: Δ3) := by
              apply lkb_leTrans hΔ3 (.var 2) (succTerm (.var 2)) a3
              · exact .arithAx (.succLe (.var 2)) List.mem_cons_self
              · have hmem : BussForm.le (succTerm (.var 2)) a3 ∈
                    (.neg (I.hasColorBuss p3 (.var 2) (.var 1) (.var 0)) :: Γ3) := by
                  simp only [Γ3, List.cons_append, List.nil_append, List.map_cons, List.map_nil,
                    BussForm.rename, pv1Term_rename_succTerm, a3, a2]
                  exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
                exact .ax hmem List.mem_cons_self (isSigmaKb_of_isSigma0b 2 rfl)
            apply LKBProof.exBR (.var 2) (by omega) hΔ3 hi_le_a3
            have hsub1 : (BussForm.exB (b3.rename Fin.succ) (.exB ((c3.rename Fin.succ).rename Fin.succ)
                (.conj (.le (succTerm (.var 2)) (((a3.rename Fin.succ).rename Fin.succ).rename Fin.succ))
                  (.conj (I.hasColorBuss (fun j => .var j.succ.succ.succ.succ.succ.succ)
                      (succTerm (.var 2)) (I.stepAt (fun j => .var j.succ.succ.succ.succ.succ.succ)
                        (.var 2) (.var 1)) (.var 0))
                    (.neg (I.hasColorBuss (fun j => .var j.succ.succ.succ.succ.succ.succ)
                      (.var 2) (.var 1) (.var 0))))))).subst (substOne (.var 2)) =
                .exB b3 (.exB (c3.rename Fin.succ)
                  (.conj (.le (succTerm (.var 4)) ((a3.rename Fin.succ).rename Fin.succ))
                    (.conj (I.hasColorBuss (fun j => .var j.succ.succ.succ.succ.succ)
                        (succTerm (.var 4)) (I.stepAt (fun j => .var j.succ.succ.succ.succ.succ)
                          (.var 4) (.var 1)) (.var 0))
                      (.neg (I.hasColorBuss (fun j => .var j.succ.succ.succ.succ.succ)
                        (.var 4) (.var 1) (.var 0)))))) := by
              simp only [BussForm.subst, hasColorBuss_subst, stepAt_subst, pv1Term_subst_succTerm,
                pv1Term_substOne_rename_pub, pv1Term_subst_liftSubst_substOne_rename2,
                pv1Term_subst_liftSubst2_substOne_rename3]; rfl
            rw [hsub1]
            have hx_le_b3 : Ti2Proof 2 (.neg (I.hasColorBuss p3 (.var 2) (.var 1) (.var 0)) :: Γ3)
                (.le (.var 1) b3 :: Δ3) := by
              have hmem : BussForm.le (.var 1) b3 ∈
                  (.neg (I.hasColorBuss p3 (.var 2) (.var 1) (.var 0)) :: Γ3) := by
                simp only [Γ3, List.cons_append, List.map_cons, BussForm.rename, b3]
                exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                  List.mem_cons_self))
              exact .ax hmem List.mem_cons_self (isSigmaKb_of_isSigma0b 2 rfl)
            apply LKBProof.exBR (.var 1) (by omega) hΔ3 hx_le_b3
            have hsub2 : (BussForm.exB (c3.rename Fin.succ)
                (.conj (.le (succTerm (.var 4)) ((a3.rename Fin.succ).rename Fin.succ))
                  (.conj (I.hasColorBuss (fun j => .var j.succ.succ.succ.succ.succ)
                      (succTerm (.var 4)) (I.stepAt (fun j => .var j.succ.succ.succ.succ.succ)
                        (.var 4) (.var 1)) (.var 0))
                    (.neg (I.hasColorBuss (fun j => .var j.succ.succ.succ.succ.succ)
                      (.var 4) (.var 1) (.var 0)))))).subst (substOne (.var 1)) =
                .exB c3
                  (.conj (.le (succTerm (.var 3)) (a3.rename Fin.succ))
                    (.conj (I.hasColorBuss (fun j => .var j.succ.succ.succ.succ)
                        (succTerm (.var 3)) (I.stepAt (fun j => .var j.succ.succ.succ.succ)
                          (.var 3) (.var 2)) (.var 0))
                      (.neg (I.hasColorBuss (fun j => .var j.succ.succ.succ.succ)
                        (.var 3) (.var 2) (.var 0))))) := by
              simp only [BussForm.subst, hasColorBuss_subst, stepAt_subst, pv1Term_subst_succTerm,
                pv1Term_substOne_rename_pub, pv1Term_subst_liftSubst_substOne_rename2]; rfl
            rw [hsub2]
            have hy_le_c3 : Ti2Proof 2 (.neg (I.hasColorBuss p3 (.var 2) (.var 1) (.var 0)) :: Γ3)
                (.le (.var 0) c3 :: Δ3) :=
              .ax (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
                List.mem_cons_self (isSigmaKb_of_isSigma0b 2 rfl)
            apply LKBProof.exBR (.var 0) (by omega) hΔ3 hy_le_c3
            have hsub3 : (BussForm.conj (.le (succTerm (.var 3)) (a3.rename Fin.succ))
                (.conj (I.hasColorBuss (fun j => .var j.succ.succ.succ.succ)
                    (succTerm (.var 3)) (I.stepAt (fun j => .var j.succ.succ.succ.succ)
                      (.var 3) (.var 2)) (.var 0))
                  (.neg (I.hasColorBuss (fun j => .var j.succ.succ.succ.succ)
                    (.var 3) (.var 2) (.var 0))))).subst (substOne (.var 0)) =
                .conj (.le (succTerm (.var 2)) a3)
                  (.conj (I.hasColorBuss p3 (succTerm (.var 2)) (I.stepAt p3 (.var 2) (.var 1)) (.var 0))
                    (.neg (I.hasColorBuss p3 (.var 2) (.var 1) (.var 0)))) := by
              simp only [BussForm.subst, hasColorBuss_subst, stepAt_subst, pv1Term_subst_succTerm,
                pv1Term_substOne_rename_pub]; rfl
            rw [hsub3]
            apply LKBProof.conjR hΔ3
            · have hmem : BussForm.le (succTerm (.var 2)) a3 ∈
                  (.neg (I.hasColorBuss p3 (.var 2) (.var 1) (.var 0)) :: Γ3) := by
                simp only [Γ3, List.cons_append, List.nil_append, List.map_cons, List.map_nil,
                  BussForm.rename, pv1Term_rename_succTerm, a3, a2]
                exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                  (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
              exact .ax hmem List.mem_cons_self (isSigmaKb_of_isSigma0b 2 rfl)
            · apply LKBProof.conjR hΔ3
              · rw [← hxN_ren]
                exact .ax (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self
                  (isSigmaKb_of_isSigma0b 2 rfl)
              · exact .ax List.mem_cons_self List.mem_cons_self (isSigmaKb_of_isSigma0b 2 rfl)
        -- Connect `hNegCur` to `Γ3` via `allBL`:
        refine .weaken (Γ₁ := .allB c3 (.neg (I.hasColorBuss (fun j => .var j.succ.succ.succ.succ)
            (.var 3) (.var 2) (.var 0))) :: Γ3)
          (fun γ hγ => (List.mem_cons.mp hγ).elim (· ▸ hAll_mem) id) (fun _ h => h) hΔ3 ?_
        apply LKBProof.allBL (.var 0) (by omega) rfl hΔ3
        · exact .ax (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self
            (isSigmaKb_of_isSigma0b 2 rfl)
        · have hsubY : (BussForm.neg (I.hasColorBuss (fun j => .var j.succ.succ.succ.succ)
              (.var 3) (.var 2) (.var 0))).subst (substOne (.var 0)) =
              .neg (I.hasColorBuss p3 (.var 2) (.var 1) (.var 0)) := by
            simp only [BussForm.subst, hasColorBuss_subst]; rfl
          rw [hsubY]
          exact hNegCur
  -- Step 2: Eliminate `Φ(a)` against `type3Buss ∈ Δ`!
  have hElim : Ti2Proof 2 [Φ.subst (substOne I.aBound)] Δ := by
    have hsubA : Φ.subst (substOne I.aBound) =
        .exB I.bBound (.allB (I.cBound.rename Fin.succ)
          (.neg (I.hasColorBuss (fun j => .var j.succ.succ)
            ((I.aBound.rename Fin.succ).rename Fin.succ) (.var 1) (.var 0)))) := by
      simp only [Φ, BussForm.subst, hasColorBuss_subst, pv1Term_substOne_rename_pub,
        pv1Term_subst_liftSubst_substOne_rename2]
      rfl
    rw [hsubA]
    apply LKBProof.exBL (by omega)
    let Δ1 := Δ.map (·.rename Fin.succ)
    have hΔ1 : AllSigmaKb 2 Δ1 := allSigmaKb_map_rename Fin.succ hΔ
    let p1 : Fin ctx → PV1Term false (ctx + 1) := fun j => .var j.succ
    let uX := I.botColAt p1 (.var 0)
    -- Instantiate `∀ y ≤ c, ¬ G(a, x, y)` at `y = uX = I.botCol(x)`:
    refine .weaken (Γ₁ := .allB (I.cBound.rename Fin.succ)
        (.neg (I.hasColorBuss (fun j => .var j.succ.succ)
          ((I.aBound.rename Fin.succ).rename Fin.succ) (.var 1) (.var 0))) ::
        .le (.var 0) (I.bBound.rename Fin.succ) :: [])
      (fun γ hγ => by
        rcases List.mem_cons.mp hγ with rfl | h1
        · exact List.mem_cons_of_mem _ List.mem_cons_self
        · rcases List.mem_cons.mp h1 with rfl | h2
          · exact List.mem_cons_self
          · cases h2) (fun _ h => h) hΔ1 ?_
    apply LKBProof.allBL uX (by omega) rfl hΔ1
    · have hu_eq : uX = minTerm (I.botColRaw.subst (Fin.cases (.var 0) p1)) (I.cBound.rename Fin.succ) := by
        simp only [uX, PV1CPLSInstance.botColAt, PV1CPLSInstance.botCol, minTerm, condTerm,
          PV1Term.subst]
        congr 1; funext j; fin_cases j
        · simp only [vec3, ↓reduceIte, PV1Term.subst]
          congr 1; funext k; fin_cases k
          · rfl
          · simp only [vec2, Fin.val_one, Nat.one_ne_zero, ↓reduceIte, pv1Term_subst_rename_pub]
            rw [← pv1Term_subst_var_pub]; rfl
        · rfl
        · simp only [vec3, Fin.val_two, Nat.reduceEqDiff, ↓reduceIte, pv1Term_subst_rename_pub]
          rw [← pv1Term_subst_var_pub]; rfl
      rw [hu_eq]
      exact lkb_minLeRight hΔ1 _ (I.cBound.rename Fin.succ)
    · have hsubU : (BussForm.neg (I.hasColorBuss (fun j => .var j.succ.succ)
          ((I.aBound.rename Fin.succ).rename Fin.succ) (.var 1) (.var 0))).subst (substOne uX) =
          .neg (I.hasColorBuss p1 (I.aBound.rename Fin.succ) (.var 0) uX) := by
        simp only [BussForm.subst, hasColorBuss_subst, pv1Term_substOne_rename_pub]; rfl
      rw [hsubU]
      have hT3_mem : I.type3Buss.rename Fin.succ ∈ Δ1 :=
        List.mem_map_of_mem (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
      have hT3_ok : IsSigmaKb 2 (I.type3Buss.rename Fin.succ) = true := by
        rw [isSigmaKb_rename]
        exact hΔ _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
      refine .weaken (fun _ h => h) (fun δ hδ => ?_) (allSigmaKb_cons hT3_ok hΔ1) ?_
      · rcases List.mem_cons.mp hδ with rfl | h'
        · exact hT3_mem
        · exact h'
      · have hT3_ren : I.type3Buss.rename Fin.succ =
            .exB (I.bBound.rename Fin.succ)
              (.neg (I.hasColorBuss (fun j => .var j.succ.succ)
                ((I.aBound.rename Fin.succ).rename Fin.succ) (.var 0)
                (I.botColAt (fun j => .var j.succ.succ) (.var 0)))) := by
          simp only [PV1CPLSInstance.type3Buss, BussForm.rename, hasColorBuss_rename,
            pv1Term_rename_liftRen_succ_rename_succ]
          congr 1; congr 1; congr 1
          simp only [PV1CPLSInstance.botColAt, ← pv1Term_subst_var_pub, pv1Term_subst_subst_pub]
          congr 1; funext j; cases j using Fin.cases <;> rfl
        rw [hT3_ren]
        apply LKBProof.exBR (.var 0) (by omega) hΔ1
        · exact .ax (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self
            (isSigmaKb_of_isSigma0b 2 rfl)
        · have hsubX : (BussForm.neg (I.hasColorBuss (fun j => .var j.succ.succ)
              ((I.aBound.rename Fin.succ).rename Fin.succ) (.var 0)
              (I.botColAt (fun j => .var j.succ.succ) (.var 0)))).subst (substOne (.var 0)) =
              .neg (I.hasColorBuss p1 (I.aBound.rename Fin.succ) (.var 0) uX) := by
            simp only [BussForm.subst, hasColorBuss_subst, botColAt_subst,
              pv1Term_substOne_rename_pub]; rfl
          rw [hsubX]
          exact .ax List.mem_cons_self List.mem_cons_self (isSigmaKb_of_isSigma0b 2 rfl)
  -- Step 3: Cut `Φ(a)` and fold `Δ` into `I.totalityBussForm`:
  have hΔ_der : Ti2Proof 2 [] Δ :=
    .cut (Φ.subst (substOne I.aBound)) (by rw [isSigmaKb_subst]; exact hΦ) hInd hElim
  have h23 : Ti2Proof 2 [] [.disj I.type2Buss I.type3Buss, I.type1Buss] :=
    .disjR (.weaken (fun _ h => h) (fun δ hδ => by
      simp only [Δ, List.mem_cons, List.not_mem_nil, or_false] at hδ
      rcases hδ with rfl | rfl | rfl
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ List.mem_cons_self) hΔ hΔ_der)
  exact .disjR (.weaken (fun _ h => h) (fun δ hδ => by
    rcases List.mem_cons.mp hδ with rfl | h1
    · exact List.mem_cons_of_mem _ List.mem_cons_self
    · rcases List.mem_cons.mp h1 with rfl | h2
      · exact List.mem_cons_self
      · cases h2)
    (allSigmaKb_cons (isSigmaKb_succ (by rw [isSigmaKb_one]; rfl))
      (allSigmaKb_cons (isSigmaKb_succ (by rw [isSigmaKb_one]; rfl)) (allSigmaKb_nil 2 ctx)))
    h23)

/-- **`S³₂` Totality of `CPLS` (`s32_proves_cpls`):**
Immediate corollary of `t22_proves_cpls` and Buss's `T²₂ ⊆ S³₂` inclusion (`ti2_to_si2_succ`). -/
theorem s32_proves_cpls {ctx : Nat} (I : PV1CPLSInstance ctx) :
    Si2Proof 3 [] [I.totalityBussForm] :=
  ti2_to_si2_succ (t22_proves_cpls I)

/-- **`T¹₂` Totality of Log-Color `CPLS` (`t12_proves_logColorCpls`):**
When the color bound is logarithmic (`cBound = bitLenTerm cLog`), `∀ y ≤ |cLog|, ¬ G(i, x, y)` is
sharply bounded (`Σ₀ᵇ`), so `∃ x ≤ b, ∀ y ≤ |cLog|, ¬ G(i, x, y)` lies in `Σ₁ᵇ` and linear
`Σ₁ᵇ-IND` proves `L.inst.totalityBussForm` directly in `T¹₂` (`Ti2Proof 1`). -/
theorem t12_proves_logColorCpls {ctx : Nat} (L : PV1LogColorCPLS ctx) :
    Ti2Proof 1 [] [L.inst.totalityBussForm] := by
  let I := L.inst
  let Δ : List (BussForm ctx) := [I.type1Buss, I.type2Buss, I.type3Buss]
  have hΔ : AllSigmaKb 1 Δ := fun φ hφ => by
    simp only [Δ, List.mem_cons, List.not_mem_nil, or_false] at hφ
    rcases hφ with rfl | rfl | rfl <;> (rw [isSigmaKb_one]; rfl)
  -- `Σ₁ᵇ` induction invariant using `allSharp`: `∃ x ≤ b, ∀ y ≤ |cLog|, ¬ G(i, x, y)`!
  let p3 : Fin ctx → PV1Term false (ctx + 3) := fun j => .var j.succ.succ.succ
  let Φ : BussForm (ctx + 1) :=
    .exB (I.bBound.rename Fin.succ)
      (.allSharp ((L.cLog.rename Fin.succ).rename Fin.succ)
        (.neg (I.hasColorBuss p3 (.var 2) (.var 1) (.var 0))))
  have hΦ : IsSigmaKb 1 Φ = true := by rw [isSigmaKb_one]; rfl
  have hcEq : I.cBound = bitLenTerm L.cLog := L.hLog
  have hInd : Ti2Proof 1 [] (Φ.subst (substOne I.aBound) :: Δ) := by
    apply LKBProof.ind Φ I.aBound rfl hΦ hΔ
    · have hsub0 : Φ.subst (substOne zeroTerm) =
          .exB I.bBound (.allSharp (L.cLog.rename Fin.succ)
            (.neg (I.hasColorBuss (fun j => .var j.succ.succ) zeroTerm (.var 1) (.var 0)))) := by
        simp only [Φ, BussForm.subst, hasColorBuss_subst, pv1Term_substOne_rename_pub,
          pv1Term_subst_liftSubst_substOne_rename2]
        congr 1; congr 1; congr 1; congr 1
        change ((zeroTerm (b := false) (ctx := ctx)).rename Fin.succ).rename Fin.succ = zeroTerm
        simp only [pv1Term_rename_zeroTerm]
      rw [hsub0]
      apply LKBProof.exBR zeroTerm (Nat.le_refl 1) hΔ
      · exact .basicAx (.leZero I.bBound) List.mem_cons_self
      · have hsubX : (BussForm.allSharp (L.cLog.rename Fin.succ)
            (.neg (I.hasColorBuss (fun j => .var j.succ.succ) zeroTerm (.var 1) (.var 0)))).subst
            (substOne zeroTerm) =
            .allSharp L.cLog (.neg (I.hasColorBuss (fun j => .var j.succ) zeroTerm zeroTerm (.var 0))) := by
          simp only [BussForm.subst, hasColorBuss_subst, pv1Term_substOne_rename_pub,
            pv1Term_subst_zeroTerm]
          congr 1; congr 1; congr 1
          change (zeroTerm (b := false) (ctx := ctx)).rename Fin.succ = zeroTerm
          simp only [pv1Term_rename_zeroTerm]
        rw [hsubX]
        apply LKBProof.allSharpR (isSigmaKb_of_isSigma0b 1 rfl) hΔ
        let Δ1 := Δ.map (·.rename Fin.succ)
        have hΔ1 : AllSigmaKb 1 Δ1 := allSigmaKb_map_rename Fin.succ hΔ
        apply LKBProof.negR (isLowerKb_of_isSigma0b 1 rfl)
        have hT1_ren : I.type1Buss.rename Fin.succ =
            .exB (bitLenTerm (L.cLog.rename Fin.succ))
              (I.hasColorBuss (fun j => .var j.succ.succ) zeroTerm zeroTerm (.var 0)) := by
          simp only [PV1CPLSInstance.type1Buss, hcEq, BussForm.rename, hasColorBuss_rename,
            pv1Term_rename_zeroTerm]
          rfl
        have hT1_mem : I.type1Buss.rename Fin.succ ∈ Δ1 := List.mem_map_of_mem List.mem_cons_self
        have hT1_ok : IsSigmaKb 1 (I.type1Buss.rename Fin.succ) = true := by
          rw [isSigmaKb_rename]; exact hΔ _ List.mem_cons_self
        refine .weaken (fun _ h => h) (fun δ hδ => (List.mem_cons.mp hδ).elim (· ▸ hT1_mem) id)
          (allSigmaKb_cons hT1_ok hΔ1) ?_
        rw [hT1_ren]
        apply LKBProof.exBR (.var 0) (Nat.le_refl 1) hΔ1
        · exact .ax (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self
            (isSigmaKb_of_isSigma0b 1 rfl)
        · have hsubY : (I.hasColorBuss (fun j => .var j.succ.succ) zeroTerm zeroTerm (.var 0)).subst
              (substOne (.var 0)) =
              I.hasColorBuss (fun j => .var j.succ) zeroTerm zeroTerm (.var 0) := by
            simp only [hasColorBuss_subst, pv1Term_subst_zeroTerm]; rfl
          rw [hsubY]
          exact .ax List.mem_cons_self List.mem_cons_self (isSigmaKb_of_isSigma0b 1 rfl)
    · let Δ1 := Δ.map (·.rename Fin.succ)
      have hΔ1 : AllSigmaKb 1 Δ1 := allSigmaKb_map_rename Fin.succ hΔ
      apply LKBProof.exBL (Nat.le_refl 1)
      let p2 : Fin ctx → PV1Term false (ctx + 2) := fun j => .var j.succ.succ
      let a2 : PV1Term false (ctx + 2) := (I.aBound.rename Fin.succ).rename Fin.succ
      let b2 : PV1Term false (ctx + 2) := (I.bBound.rename Fin.succ).rename Fin.succ
      let cL2 : PV1Term false (ctx + 2) := (L.cLog.rename Fin.succ).rename Fin.succ
      let Δ2 := Δ1.map (·.rename Fin.succ)
      have hΔ2 : AllSigmaKb 1 Δ2 := allSigmaKb_map_rename Fin.succ hΔ1
      let xNext : PV1Term false (ctx + 2) := I.stepAt p2 (.var 1) (.var 0)
      have hGoal_eq : (Φ.subst (substZeroInPlace (succTerm (.var 0)))).rename Fin.succ =
          .exB b2 (.allSharp (cL2.rename Fin.succ)
            (.neg (I.hasColorBuss (fun j => .var j.succ.succ.succ.succ)
              (succTerm (.var 3)) (.var 1) (.var 0)))) := by
        simp only [Φ, BussForm.subst, BussForm.rename, hasColorBuss_subst, hasColorBuss_rename,
          pv1Term_subst_substZeroInPlace_rename_succ, pv1Term_subst_lift_substZeroInPlace_rename2,
          pv1Term_rename_liftRen_succ_rename_succ]
        congr 1
      change Ti2Proof 1 _ ((Φ.subst (substZeroInPlace (succTerm (.var 0)))).rename Fin.succ :: Δ2)
      rw [hGoal_eq]
      apply LKBProof.exBR xNext (Nat.le_refl 1) hΔ2
      · have hstep_eq : xNext = minTerm (I.stepRaw.subst (Fin.cases (.var 0) (Fin.cases (.var 1) p2))) b2 := by
          simp only [xNext, PV1CPLSInstance.stepAt, PV1CPLSInstance.step, minTerm, condTerm,
            PV1Term.subst]
          congr 1; funext j; fin_cases j
          · simp only [vec3, ↓reduceIte, PV1Term.subst]
            congr 1; funext k; fin_cases k
            · rfl
            · simp only [vec2, Fin.val_one, Nat.one_ne_zero, ↓reduceIte, pv1Term_subst_rename_pub]
              dsimp only [b2]; rw [← pv1Term_subst_var_pub, ← pv1Term_subst_var_pub,
                pv1Term_subst_subst_pub]; rfl
          · rfl
          · simp only [vec3, Fin.val_two, Nat.reduceEqDiff, ↓reduceIte, pv1Term_subst_rename_pub]
            dsimp only [b2]; rw [← pv1Term_subst_var_pub, ← pv1Term_subst_var_pub,
              pv1Term_subst_subst_pub]; rfl
        rw [hstep_eq]
        exact lkb_minLeRight hΔ2 _ b2
      · have hsubN : (BussForm.allSharp (cL2.rename Fin.succ)
            (.neg (I.hasColorBuss (fun j => .var j.succ.succ.succ.succ)
              (succTerm (.var 3)) (.var 1) (.var 0)))).subst (substOne xNext) =
            .allSharp cL2 (.neg (I.hasColorBuss (fun j => .var j.succ.succ.succ)
              (succTerm (.var 2)) (xNext.rename Fin.succ) (.var 0))) := by
          simp only [BussForm.subst, hasColorBuss_subst, pv1Term_substOne_rename_pub]
          rfl
        rw [hsubN]
        apply LKBProof.allSharpR (isSigmaKb_of_isSigma0b 1 rfl) hΔ2
        let Δ3 := Δ2.map (·.rename Fin.succ)
        have hΔ3 : AllSigmaKb 1 Δ3 := allSigmaKb_map_rename Fin.succ hΔ2
        apply LKBProof.negR (isLowerKb_of_isSigma0b 1 rfl)
        let a3 := a2.rename Fin.succ
        let b3 := b2.rename Fin.succ
        let cL3 := cL2.rename Fin.succ
        let c3 : PV1Term false (ctx + 3) := bitLenTerm cL3
        have hc3_eq : ((I.cBound.rename Fin.succ).rename Fin.succ).rename Fin.succ = c3 := by
          simp only [hcEq, c3, cL3, cL2, bitLenTerm, PV1Term.rename]
        have hxN_ren : xNext.rename Fin.succ = I.stepAt p3 (.var 2) (.var 1) := by
          rw [← pv1Term_subst_var_pub]; simp only [xNext, stepAt_subst]; rfl
        let Γ3 : List (BussForm (ctx + 3)) :=
          (I.hasColorBuss p3 (succTerm (.var 2)) (xNext.rename Fin.succ) (.var 0)) ::
          (BussForm.le (.var 0) c3) ::
          (([BussForm.le (.var 0) b2,
             BussForm.allSharp cL2 (.neg (I.hasColorBuss p3 (.var 2) (.var 1) (.var 0)))] ++
            ([BussForm.le (succTerm (.var 0)) (I.aBound.rename Fin.succ)] : List (BussForm (ctx + 1))).map
              (BussForm.rename Fin.succ)).map (BussForm.rename Fin.succ))
        have hAll_mem : BussForm.allSharp cL3 (.neg (I.hasColorBuss (fun j => .var j.succ.succ.succ.succ)
            (.var 3) (.var 2) (.var 0))) ∈ Γ3 := by
          apply List.mem_cons_of_mem; apply List.mem_cons_of_mem
          rw [List.cons_append, List.cons_append, List.map_cons, List.map_cons]
          apply List.mem_cons_of_mem
          have hr : (BussForm.allSharp cL2 (.neg (I.hasColorBuss p3 (.var 2) (.var 1) (.var 0)))).rename Fin.succ =
              .allSharp cL3 (.neg (I.hasColorBuss (fun j => .var j.succ.succ.succ.succ)
                (.var 3) (.var 2) (.var 0))) := by
            simp only [BussForm.rename, hasColorBuss_rename]; rfl
          rw [hr]; exact List.mem_cons_self
        have hNegCur : Ti2Proof 1 (.neg (I.hasColorBuss p3 (.var 2) (.var 1) (.var 0)) :: Γ3) Δ3 := by
          have hT2_mem : ((I.type2Buss.rename Fin.succ).rename Fin.succ).rename Fin.succ ∈ Δ3 :=
            List.mem_map_of_mem (List.mem_map_of_mem (List.mem_map_of_mem
              (List.mem_cons_of_mem _ List.mem_cons_self)))
          have hT2_ok : IsSigmaKb 1 (((I.type2Buss.rename Fin.succ).rename Fin.succ).rename Fin.succ) = true := by
            simp only [isSigmaKb_rename]
            exact hΔ _ (List.mem_cons_of_mem _ List.mem_cons_self)
          refine .weaken (fun _ h => h) (fun δ hδ => (List.mem_cons.mp hδ).elim (· ▸ hT2_mem) id)
            (allSigmaKb_cons hT2_ok hΔ3) ?_
          have hT2_ren : ((I.type2Buss.rename Fin.succ).rename Fin.succ).rename Fin.succ =
              .exB a3 (.exB (b3.rename Fin.succ) (.exB ((c3.rename Fin.succ).rename Fin.succ)
                (.conj (.le (succTerm (.var 2)) (((a3.rename Fin.succ).rename Fin.succ).rename Fin.succ))
                  (.conj (I.hasColorBuss (fun j => .var j.succ.succ.succ.succ.succ.succ)
                      (succTerm (.var 2)) (I.stepAt (fun j => .var j.succ.succ.succ.succ.succ.succ)
                        (.var 2) (.var 1)) (.var 0))
                    (.neg (I.hasColorBuss (fun j => .var j.succ.succ.succ.succ.succ.succ)
                      (.var 2) (.var 1) (.var 0))))))) := by
            simp only [PV1CPLSInstance.type2Buss, BussForm.rename, hasColorBuss_rename,
              stepAt_rename, pv1Term_rename_succTerm, a3, a2, b3, b2, c3, cL3, cL2, hcEq,
              bitLenTerm, PV1Term.rename, pv1Term_rename_rename_pub]; rfl
          rw [hT2_ren]
          have hi_le_a3 : Ti2Proof 1 (.neg (I.hasColorBuss p3 (.var 2) (.var 1) (.var 0)) :: Γ3)
              (.le (.var 2) a3 :: Δ3) := by
            apply lkb_leTrans hΔ3 (.var 2) (succTerm (.var 2)) a3
            · exact .arithAx (.succLe (.var 2)) List.mem_cons_self
            · have hmem : BussForm.le (succTerm (.var 2)) a3 ∈
                  (.neg (I.hasColorBuss p3 (.var 2) (.var 1) (.var 0)) :: Γ3) := by
                simp only [Γ3, List.cons_append, List.nil_append, List.map_cons, List.map_nil,
                  BussForm.rename, pv1Term_rename_succTerm, a3, a2]
                exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                  (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
              exact .ax hmem List.mem_cons_self (isSigmaKb_of_isSigma0b 1 rfl)
          apply LKBProof.exBR (.var 2) (Nat.le_refl 1) hΔ3 hi_le_a3
          have hsub1 : (BussForm.exB (b3.rename Fin.succ) (.exB ((c3.rename Fin.succ).rename Fin.succ)
              (.conj (.le (succTerm (.var 2)) (((a3.rename Fin.succ).rename Fin.succ).rename Fin.succ))
                (.conj (I.hasColorBuss (fun j => .var j.succ.succ.succ.succ.succ.succ)
                    (succTerm (.var 2)) (I.stepAt (fun j => .var j.succ.succ.succ.succ.succ.succ)
                      (.var 2) (.var 1)) (.var 0))
                  (.neg (I.hasColorBuss (fun j => .var j.succ.succ.succ.succ.succ.succ)
                    (.var 2) (.var 1) (.var 0))))))).subst (substOne (.var 2)) =
              .exB b3 (.exB (c3.rename Fin.succ)
                (.conj (.le (succTerm (.var 4)) ((a3.rename Fin.succ).rename Fin.succ))
                  (.conj (I.hasColorBuss (fun j => .var j.succ.succ.succ.succ.succ)
                      (succTerm (.var 4)) (I.stepAt (fun j => .var j.succ.succ.succ.succ.succ)
                        (.var 4) (.var 1)) (.var 0))
                    (.neg (I.hasColorBuss (fun j => .var j.succ.succ.succ.succ.succ)
                      (.var 4) (.var 1) (.var 0)))))) := by
            simp only [BussForm.subst, hasColorBuss_subst, stepAt_subst, pv1Term_subst_succTerm,
              pv1Term_substOne_rename_pub, pv1Term_subst_liftSubst_substOne_rename2,
              pv1Term_subst_liftSubst2_substOne_rename3]; rfl
          rw [hsub1]
          have hx_le_b3 : Ti2Proof 1 (.neg (I.hasColorBuss p3 (.var 2) (.var 1) (.var 0)) :: Γ3)
              (.le (.var 1) b3 :: Δ3) := by
            have hmem : BussForm.le (.var 1) b3 ∈
                (.neg (I.hasColorBuss p3 (.var 2) (.var 1) (.var 0)) :: Γ3) := by
              simp only [Γ3, List.cons_append, List.map_cons, BussForm.rename, b3]
              exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                List.mem_cons_self))
            exact .ax hmem List.mem_cons_self (isSigmaKb_of_isSigma0b 1 rfl)
          apply LKBProof.exBR (.var 1) (Nat.le_refl 1) hΔ3 hx_le_b3
          have hsub2 : (BussForm.exB (c3.rename Fin.succ)
              (.conj (.le (succTerm (.var 4)) ((a3.rename Fin.succ).rename Fin.succ))
                (.conj (I.hasColorBuss (fun j => .var j.succ.succ.succ.succ.succ)
                    (succTerm (.var 4)) (I.stepAt (fun j => .var j.succ.succ.succ.succ.succ)
                      (.var 4) (.var 1)) (.var 0))
                  (.neg (I.hasColorBuss (fun j => .var j.succ.succ.succ.succ.succ)
                    (.var 4) (.var 1) (.var 0)))))).subst (substOne (.var 1)) =
              .exB c3
                (.conj (.le (succTerm (.var 3)) (a3.rename Fin.succ))
                  (.conj (I.hasColorBuss (fun j => .var j.succ.succ.succ.succ)
                      (succTerm (.var 3)) (I.stepAt (fun j => .var j.succ.succ.succ.succ)
                        (.var 3) (.var 2)) (.var 0))
                    (.neg (I.hasColorBuss (fun j => .var j.succ.succ.succ.succ)
                      (.var 3) (.var 2) (.var 0))))) := by
            simp only [BussForm.subst, hasColorBuss_subst, stepAt_subst, pv1Term_subst_succTerm,
              pv1Term_substOne_rename_pub, pv1Term_subst_liftSubst_substOne_rename2]; rfl
          rw [hsub2]
          apply LKBProof.exBR (.var 0) (Nat.le_refl 1) hΔ3
            (.ax (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
              List.mem_cons_self (isSigmaKb_of_isSigma0b 1 rfl))
          have hsub3 : (BussForm.conj (.le (succTerm (.var 3)) (a3.rename Fin.succ))
              (.conj (I.hasColorBuss (fun j => .var j.succ.succ.succ.succ)
                  (succTerm (.var 3)) (I.stepAt (fun j => .var j.succ.succ.succ.succ)
                    (.var 3) (.var 2)) (.var 0))
                (.neg (I.hasColorBuss (fun j => .var j.succ.succ.succ.succ)
                  (.var 3) (.var 2) (.var 0))))).subst (substOne (.var 0)) =
              .conj (.le (succTerm (.var 2)) a3)
                (.conj (I.hasColorBuss p3 (succTerm (.var 2)) (I.stepAt p3 (.var 2) (.var 1)) (.var 0))
                  (.neg (I.hasColorBuss p3 (.var 2) (.var 1) (.var 0)))) := by
            simp only [BussForm.subst, hasColorBuss_subst, stepAt_subst, pv1Term_subst_succTerm,
              pv1Term_substOne_rename_pub]; rfl
          rw [hsub3]
          apply LKBProof.conjR hΔ3
          · have hmem : BussForm.le (succTerm (.var 2)) a3 ∈
                (.neg (I.hasColorBuss p3 (.var 2) (.var 1) (.var 0)) :: Γ3) := by
              simp only [Γ3, List.cons_append, List.nil_append, List.map_cons, List.map_nil,
                BussForm.rename, pv1Term_rename_succTerm, a3, a2]
              exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
            exact .ax hmem List.mem_cons_self (isSigmaKb_of_isSigma0b 1 rfl)
          · apply LKBProof.conjR hΔ3
            · rw [← hxN_ren]
              exact .ax (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self
                (isSigmaKb_of_isSigma0b 1 rfl)
            · exact .ax List.mem_cons_self List.mem_cons_self (isSigmaKb_of_isSigma0b 1 rfl)
        refine .weaken (Γ₁ := .allSharp cL3 (.neg (I.hasColorBuss (fun j => .var j.succ.succ.succ.succ)
            (.var 3) (.var 2) (.var 0))) :: Γ3)
          (fun γ hγ => (List.mem_cons.mp hγ).elim (· ▸ hAll_mem) id) (fun _ h => h) hΔ3 ?_
        apply LKBProof.allSharpL (.var 0) hΔ3
        · exact .ax (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self
            (isSigmaKb_of_isSigma0b 1 rfl)
        · have hsubY : (BussForm.neg (I.hasColorBuss (fun j => .var j.succ.succ.succ.succ)
              (.var 3) (.var 2) (.var 0))).subst (substOne (.var 0)) =
              .neg (I.hasColorBuss p3 (.var 2) (.var 1) (.var 0)) := by
            simp only [BussForm.subst, hasColorBuss_subst]; rfl
          rw [hsubY]
          exact hNegCur
  have hElim : Ti2Proof 1 [Φ.subst (substOne I.aBound)] Δ := by
    have hsubA : Φ.subst (substOne I.aBound) =
        .exB I.bBound (.allSharp (L.cLog.rename Fin.succ)
          (.neg (I.hasColorBuss (fun j => .var j.succ.succ)
            ((I.aBound.rename Fin.succ).rename Fin.succ) (.var 1) (.var 0)))) := by
      simp only [Φ, BussForm.subst, hasColorBuss_subst, pv1Term_substOne_rename_pub,
        pv1Term_subst_liftSubst_substOne_rename2]
      rfl
    rw [hsubA]
    apply LKBProof.exBL (Nat.le_refl 1)
    let Δ1 := Δ.map (·.rename Fin.succ)
    have hΔ1 : AllSigmaKb 1 Δ1 := allSigmaKb_map_rename Fin.succ hΔ
    let p1 : Fin ctx → PV1Term false (ctx + 1) := fun j => .var j.succ
    let uX := I.botColAt p1 (.var 0)
    refine .weaken (Γ₁ := .allSharp (L.cLog.rename Fin.succ)
        (.neg (I.hasColorBuss (fun j => .var j.succ.succ)
          ((I.aBound.rename Fin.succ).rename Fin.succ) (.var 1) (.var 0))) ::
        .le (.var 0) (I.bBound.rename Fin.succ) :: [])
      (fun γ hγ => by
        rcases List.mem_cons.mp hγ with rfl | h1
        · exact List.mem_cons_of_mem _ List.mem_cons_self
        · rcases List.mem_cons.mp h1 with rfl | h2
          · exact List.mem_cons_self
          · cases h2) (fun _ h => h) hΔ1 ?_
    apply LKBProof.allSharpL uX hΔ1
    · have hu_eq : uX = minTerm (I.botColRaw.subst (Fin.cases (.var 0) p1))
          (bitLenTerm (L.cLog.rename Fin.succ)) := by
        simp only [uX, PV1CPLSInstance.botColAt, PV1CPLSInstance.botCol, hcEq, minTerm, condTerm,
          PV1Term.subst]
        congr 1; funext j; fin_cases j
        · simp only [vec3, ↓reduceIte, PV1Term.subst]
          congr 1; funext k; fin_cases k
          · rfl
          · simp only [vec2, Fin.val_one, Nat.one_ne_zero, ↓reduceIte, pv1Term_subst_rename_pub]
            rw [← pv1Term_subst_var_pub]; simp only [bitLenTerm, PV1Term.rename]; rfl
        · rfl
        · simp only [vec3, Fin.val_two, Nat.reduceEqDiff, ↓reduceIte, pv1Term_subst_rename_pub]
          rw [← pv1Term_subst_var_pub]; simp only [bitLenTerm, PV1Term.rename]; rfl
      rw [hu_eq]
      exact lkb_minLeRight hΔ1 _ (bitLenTerm (L.cLog.rename Fin.succ))
    · have hsubU : (BussForm.neg (I.hasColorBuss (fun j => .var j.succ.succ)
          ((I.aBound.rename Fin.succ).rename Fin.succ) (.var 1) (.var 0))).subst (substOne uX) =
          .neg (I.hasColorBuss p1 (I.aBound.rename Fin.succ) (.var 0) uX) := by
        simp only [BussForm.subst, hasColorBuss_subst, pv1Term_substOne_rename_pub]; rfl
      rw [hsubU]
      have hT3_mem : I.type3Buss.rename Fin.succ ∈ Δ1 :=
        List.mem_map_of_mem (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
      have hT3_ok : IsSigmaKb 1 (I.type3Buss.rename Fin.succ) = true := by
        rw [isSigmaKb_rename]
        exact hΔ _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
      refine .weaken (fun _ h => h) (fun δ hδ => (List.mem_cons.mp hδ).elim (· ▸ hT3_mem) id)
        (allSigmaKb_cons hT3_ok hΔ1) ?_
      have hT3_ren : I.type3Buss.rename Fin.succ =
          .exB (I.bBound.rename Fin.succ)
            (.neg (I.hasColorBuss (fun j => .var j.succ.succ)
              ((I.aBound.rename Fin.succ).rename Fin.succ) (.var 0)
              (I.botColAt (fun j => .var j.succ.succ) (.var 0)))) := by
        simp only [PV1CPLSInstance.type3Buss, BussForm.rename, hasColorBuss_rename,
          pv1Term_rename_liftRen_succ_rename_succ]
        congr 1; congr 1; congr 1
        simp only [PV1CPLSInstance.botColAt, ← pv1Term_subst_var_pub, pv1Term_subst_subst_pub]
        congr 1; funext j; cases j using Fin.cases <;> rfl
      rw [hT3_ren]
      apply LKBProof.exBR (.var 0) (Nat.le_refl 1) hΔ1
      · exact .ax (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self
          (isSigmaKb_of_isSigma0b 1 rfl)
      · have hsubX : (BussForm.neg (I.hasColorBuss (fun j => .var j.succ.succ)
            ((I.aBound.rename Fin.succ).rename Fin.succ) (.var 0)
            (I.botColAt (fun j => .var j.succ.succ) (.var 0)))).subst (substOne (.var 0)) =
            .neg (I.hasColorBuss p1 (I.aBound.rename Fin.succ) (.var 0) uX) := by
          simp only [BussForm.subst, hasColorBuss_subst, botColAt_subst,
            pv1Term_substOne_rename_pub]; rfl
        rw [hsubX]
        exact .ax List.mem_cons_self List.mem_cons_self (isSigmaKb_of_isSigma0b 1 rfl)
  have hΔ_der : Ti2Proof 1 [] Δ :=
    .cut (Φ.subst (substOne I.aBound)) (by rw [isSigmaKb_subst]; exact hΦ) hInd hElim
  have h23 : Ti2Proof 1 [] [.disj I.type2Buss I.type3Buss, I.type1Buss] :=
    .disjR (.weaken (fun _ h => h) (fun δ hδ => by
      simp only [Δ, List.mem_cons, List.not_mem_nil, or_false] at hδ
      rcases hδ with rfl | rfl | rfl
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ List.mem_cons_self) hΔ hΔ_der)
  exact .disjR (.weaken (fun _ h => h) (fun δ hδ => by
    rcases List.mem_cons.mp hδ with rfl | h1
    · exact List.mem_cons_of_mem _ List.mem_cons_self
    · rcases List.mem_cons.mp h1 with rfl | h2
      · exact List.mem_cons_self
      · cases h2)
    (allSigmaKb_cons (by rw [isSigmaKb_one]; rfl)
      (allSigmaKb_cons (by rw [isSigmaKb_one]; rfl) (allSigmaKb_nil 1 ctx))) h23)

/-- **`S²₂` Totality of Log-Color `CPLS` (`s22_proves_logColorCpls`):**
Follows directly from `t12_proves_logColorCpls` and `T¹₂ ⊆ S²₂` (`ti2_to_si2_succ`). Together
with `t22_proves_cpls` and the relativized separation in `PNP.RelativizedT12VsT22Separation`, this
marks the exact boundary between `S²₂` (which proves `LogColorCPLS`, reducible to `PLS`) and `T²₂`
(which proves full `CPLS`). -/
theorem s22_proves_logColorCpls {ctx : Nat} (L : PV1LogColorCPLS ctx) :
    Si2Proof 2 [] [L.inst.totalityBussForm] :=
  ti2_to_si2_succ (t12_proves_logColorCpls L)

end PNP.ColoredPLSAndT22Core
