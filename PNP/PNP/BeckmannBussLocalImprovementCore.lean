/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.GameInductionAndKTurnSearchCore
import PNP.V0V1SearchPrincipleExtensions
import PNP.SecondOrderPHHierarchyCore

/-!
# Beckmann–Buss Local Improvement Principles (`LMIN`, `LLI`, `LI`, `PLI`, `LI_k`) & Reductions

This module formalizes the combinatorial local-improvement total `NP` search (`TFNP`) principles
of Arnold Beckmann and Samuel R. Buss (*Improved Witnessing and Local Improvement Principles for
Second-Order Bounded Arithmetic*, *ACM Trans. Comput. Logic* 15(1), Article 2, 2014,
`doi:10.1145/2559950`) and connects them directly to the `PLS`, `CPLS`, `GI_k`, and second-order
`AC⁰` search frameworks of `PNP.GameInductionAndKTurnSearchCore`, `PNP.ColoredPLSAndT22Core`,
`PNP.AC0ReducibleTFNPCore`, and `PNP.V0V1SearchPrincipleExtensions`:

1. **Section 1 — Abstract Semantic Local Improvement Principles & Choice-Free Totality:**
   - **Local Minimization (`LMinInstance`, `LMinSolution`, `lmin_total`):** finite domain `[0, a]`
     with value bound `b`, neighbor step `step`, and value function `val`, constructively finding
     a local minimum (`val x ≤ val (step x)`) via bounded descent with zero `Classical.choice`.
   - **Linear Local Improvement (`LLIInstance`, `LLISolution`, `lli_total`):** 1-dimensional stage
     line `[0, a]` with state space `[0, b]`, initial move `init`, local transition `step`, and
     validity predicate `good`, constructively finding a boundary or local-step violation.
   - **General 2-Dimensional Local Improvement (`LIInstance`, `LISolution`, `li_total`):**
     rectangular grid `[0, a] × [0, b] × [0, c]` with board predicate `board`, initial column-0
     move `initX`, adjacent-column transitions `stepX` / `stepY`, and terminal column-`a`
     counter-move `termY`, constructively total via forward `stepX` and backward `stepY` sweeps.
   - **Parametric Local Improvement (`PLIInstance`, `PLISolution`, `pli_total`):** parameterized
     family of local-improvement boards indexed by `p ∈ [0, pBound]` with a selected parameter
     `paramSel`, constructively total by evaluating the selected slice.
   - **`k`-Dimensional Local Improvement (`LIKInstance k`, `LIKSolution`, `liK_total`):**
     general `k`-dimensional alternating local-improvement board hierarchy unifying `LLI` (`k = 1`),
     `LI` (`k = 2`), and arbitrary depth `k`, constructively total via `giK_total`.
2. **Section 2 — Pure `PV₁` Syntactic Instances & Clocked `BinaryMachine` Compilation:**
   - Defines `PV1LMinInstance`, `PV1LLIInstance`, `PV1LIInstance`, `PV1PLIInstance`, and
     `PV1LIKInstance k` with syntactic `minTerm` feasibility capping, `toSearchProblem`,
     exact witness characterization (`toSearchProblem_isSolution_iff`), and compilation to clocked
     polynomial-time `BinaryMachine` transducers (`BMPolyTimeFn`).
3. **Section 3 — Exact `PV₁` Many-One Reductions & Equivalences (`≤_m`, `≡_m`):**
   - `pls_reduces_to_lmin` and `lmin_reduces_to_pls` (`LMIN ≡_m PLS`),
   - `lmin_reduces_to_lli`, `lli_reduces_to_lmin`, `pls_reduces_to_lli`, `lli_reduces_to_pls`
     (`LLI ≡_m LMIN ≡_m PLS`),
   - `lli_reduces_to_li` (`LLI ≤_m LI`) and `cpls_reduces_to_li` (`CPLS ≤_m LI`),
   - `li_reduces_to_gi2`, `gi2_reduces_to_li`, and **`li_equiv_gi2`** (`LI ≡_m GI_2`),
   - `pli_reduces_to_li` and `li_reduces_to_pli` (`PLI ≡_m LI`),
   - `liK_reduces_to_giK`, `giK_reduces_to_liK`, **`liK_equiv_giK`** (`LI_k ≡_m GI_k`),
     `liK_reduces_to_succ` (`LI_k ≤_m LI_{k+1}`), `li1_equiv_lli`, `li2_equiv_li`, and
     `liK_in_bm_fpspace` (`∀ k, LI_k ⊆ FPSPACE`).
4. **Section 4 — Second-Order `AC⁰` Local Improvement Principles (`LMinAC0Instance`,
   `LLIAC0Instance`, `LIAC0Instance`) & `AC⁰` Reductions:**
   - Defines second-order `Σ^B_0`-encoded `LMIN`, `LLI`, and `LI` instances over binary strings,
     proves choice-free totality for each, and proves `AC0ManyOneReduces` equivalences
     `LOCAL-SEARCH ≡_{AC⁰} LMIN` (`localSearchAC0_reduces_to_lminAC0`,
     `lminAC0_reduces_to_localSearchAC0`) and `LLI ≤_{AC⁰} LI` (`lliAC0_reduces_to_liAC0`).

## References

- A. Beckmann and S. R. Buss, *Improved witnessing and local improvement principles for
  second-order bounded arithmetic*, ACM Trans. Comput. Logic 15(1), Article 2, 1–35 (2014),
  `doi:10.1145/2559950`.
- A. Skelley and N. Thapen, *The provably total search problems of bounded arithmetic*,
  Proc. London Math. Soc. 103(1), 106–138 (2011).
- J. Krajíček, A. Skelley, and N. Thapen, *NP search problems in low fragments of bounded
  arithmetic*, J. Symbolic Logic 72(2), 649–672 (2007).
- L. A. Kołodziejczyk, P. Nguyen, and N. Thapen, *The provably total NP search problems of weak
  second order bounded arithmetic*, Ann. Pure Appl. Logic 162(6), 419–445 (2011).
-/

set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false

namespace PNP.BeckmannBussLocalImprovement

open PNP.PV1BoundedArithmetic
open PNP.BussS12Witnessing hiding evalTermPure pairNat fstNat sndNat fstNat_pairNat sndNat_pairNat Word
open PNP.BoundedArithmeticCollapseCore
open PNP.KPTStudentTeacherAndT12PLS hiding succTerm predTerm bitLenTerm
  evalTerm_succTerm evalTerm_predTerm evalTerm_bitLenTerm
open PNP.TFNPBoundedArithLattice hiding evalTermPure_succTerm evalTermPure_predTerm
open PNP.ColoredPLSAndT22Core
open PNP.GameInductionAndKTurnSearchCore
open PNP.HeytingFPBinaryBridge
open PNP.HeytingRefutationLattice hiding Word
open PNP.ParisWilkieAC0FregeIndependence
open PNP.SecondOrderBoundedArith
open PNP.KNTSecondOrder
open PNP.SecondOrderPHHierarchy (SOFormula IsSigmaB IsPiB IsSigmaOrPiB)

/-! ## Section 1: Abstract Local Improvement Principles & Choice-Free Constructive Totality -/

/-- Abstract Beckmann–Buss **Local Minimization (`LMIN`)** instance over finite domain `[0, a]`
with value bound `b`, initial position `init ≤ a`, neighborhood step `step`, and value `val`. -/
structure LMinInstance where
  -- Maximum domain index `a` (feasible positions are `0, 1, ..., a`).
  a : Nat
  -- Maximum objective value `b`.
  b : Nat
  -- Initial feasible position.
  init : Nat
  -- Neighborhood transition `step x`.
  step : Nat → Nat
  -- Value function `val x` to be locally minimized.
  val : Nat → Nat
  -- Feasibility of `init`.
  init_le : init ≤ a
  -- Feasibility preservation of `step`.
  step_le : ∀ x, x ≤ a → step x ≤ a
  -- Value upper bound `val x ≤ b`.
  val_le : ∀ x, x ≤ a → val x ≤ b

/-- A local minimum solution of `LMinInstance`: a feasible position `x ≤ a` with no strictly
smaller-value neighbor (`val x ≤ val (step x)`). -/
structure LMinSolution (I : LMinInstance) where
  -- Witness position `x`.
  pos : Nat
  -- Feasibility bound `pos ≤ a`.
  pos_le : pos ≤ I.a
  -- Local optimality `val pos ≤ val (step pos)`.
  isMin : I.val pos ≤ I.val (I.step pos)

/-- Choice-free fuel-bounded descent loop for `LMinInstance`. -/
def LMinInstance.descend (I : LMinInstance) :
    ∀ (fuel x : Nat), x ≤ I.a → I.val x ≤ fuel → LMinSolution I
  | 0, x, hx, hval =>
      ⟨x, hx, by
        have h0 : I.val x = 0 := Nat.eq_zero_of_le_zero hval
        rw [h0]; exact Nat.zero_le _⟩
  | fuel + 1, x, hx, hval =>
      if hopt : I.val x ≤ I.val (I.step x) then
        ⟨x, hx, hopt⟩
      else
        I.descend fuel (I.step x) (I.step_le x hx) (by omega)

/-- **Choice-Free Constructive `LMIN` Totality (`lmin_total`, `[propext, Quot.sound]`):**
Every `LMinInstance` constructively admits a local minimum via at most `b` descent steps. -/
def lmin_total (I : LMinInstance) : LMinSolution I :=
  I.descend I.b I.init I.init_le (I.val_le I.init I.init_le)

/-- Alias for Beckmann–Buss **Local Minimization** matching paper terminology. -/
abbrev LocalMinimization := LMinInstance

/-- Abstract Beckmann–Buss **Linear Local Improvement (`LLI`)** instance over stages `[0, a]`
and state space `[0, b]`:
- `init` is the starting state at stage `0`,
- `step i x` maps a state `x` at stage `i` to a state at stage `i + 1`,
- `good i x` tests whether state `x` satisfies the local improvement condition at stage `i`. -/
structure LLIInstance where
  -- Maximum stage index `a` (stages are `0, 1, ..., a`).
  a : Nat
  -- Maximum state value `b`.
  b : Nat
  -- Initial state at stage `0`.
  init : Nat
  -- Stage-to-stage local transition `step i x`.
  step : Nat → Nat → Nat
  -- Stage validity / improvement predicate `good i x`.
  good : Nat → Nat → Bool
  -- Feasibility of `init`.
  init_le : init ≤ b
  -- Feasibility preservation of `step`.
  step_le : ∀ i x, x ≤ b → step i x ≤ b

/-- Alias for Beckmann–Buss **Linear Local Improvement**. -/
abbrev LinearLocalImprovement := LLIInstance

/-- The three canonical violation clauses of `LLIInstance`:
1. `initFail`: stage `0` initial state `init` fails `good 0 init`.
2. `stepFail i x`: at `i + 1 ≤ a`, `x ≤ b`, `good i x = true` yet `good (i + 1) (step i x) = false`.
3. `termFail x`: at final stage `a`, `x ≤ b` satisfies `good a x = true`. -/
inductive LLISolution (I : LLIInstance) where
  | initFail (hfail : I.good 0 I.init = false)
  | stepFail (i x : Nat) (hi : i + 1 ≤ I.a) (hx : x ≤ I.b)
      (hcur : I.good i x = true) (hnext : I.good (i + 1) (I.step i x) = false)
  | termFail (x : Nat) (hx : x ≤ I.b) (hterm : I.good I.a x = true)

/-- Deterministic forward trajectory along `I.step` starting from `I.init`. -/
def LLIInstance.walk (I : LLIInstance) : Nat → Nat
  | 0 => I.init
  | i + 1 => I.step i (I.walk i)

/-- Every state along `I.walk` stays within `[0, I.b]`. -/
theorem LLIInstance.walk_le (I : LLIInstance) : ∀ i : Nat, I.walk i ≤ I.b
  | 0 => I.init_le
  | i + 1 => I.step_le i (I.walk i) (I.walk_le i)

/-- Choice-free forward scan finding the first local improvement failure along `I.walk`. -/
def LLIInstance.scanFrom (I : LLIInstance) :
    ∀ (i : Nat), i ≤ I.a → I.good i (I.walk i) = true → LLISolution I :=
  fun i hi hgood =>
    let rec go : ∀ (rem cur : Nat), cur + rem = I.a → I.good cur (I.walk cur) = true →
        LLISolution I
      | 0, cur, hsum, hcur =>
          have hEq : cur = I.a := by omega
          .termFail (I.walk cur) (I.walk_le cur) (hEq ▸ hcur)
      | rem + 1, cur, hsum, hcur =>
          match hnx : I.good (cur + 1) (I.step cur (I.walk cur)) with
          | false => .stepFail cur (I.walk cur) (by omega) (I.walk_le cur) hcur hnx
          | true => go rem (cur + 1) (by omega) hnx
    go (I.a - i) i (by omega) hgood

/-- **Choice-Free Constructive `LLI` Totality (`lli_total`, `[propext, Quot.sound]`):**
Every `LLIInstance` constructively yields an `LLISolution` in at most `a` forward steps. -/
def lli_total (I : LLIInstance) : LLISolution I :=
  match h0 : I.good 0 I.init with
  | false => .initFail h0
  | true => I.scanFrom 0 (Nat.zero_le I.a) h0

/-- Abstract Beckmann–Buss **General 2-Dimensional Local Improvement (`LI`)** instance over a
finite rectangular grid `[0, a] × [0, b] × [0, c]`:
- `board i x y` evaluates the local board consistency predicate at stage `i`, player-I move `x`,
  and player-II counter-move `y`,
- `initX` is the initial stage-`0` move (`≤ b`),
- `stepX i x` maps `(i, x)` forward to stage `i + 1` (`≤ b`),
- `stepY i x y` maps `(i + 1, y)` backward to a stage-`i` counter-move (`≤ c`),
- `termY x` provides a terminal stage-`a` counter-move (`≤ c`). -/
structure LIInstance where
  -- Maximum stage / column index `a` (columns `0, 1, ..., a`).
  a : Nat
  -- Maximum row / strategy index `b`.
  b : Nat
  -- Maximum counter-move / label index `c`.
  c : Nat
  -- Initial move at column `0`.
  initX : Nat
  -- Forward row improvement map `stepX i x` from column `i` to `i + 1`.
  stepX : Nat → Nat → Nat
  -- Backward counter-move map `stepY i x y` from column `i + 1` to `i`.
  stepY : Nat → Nat → Nat → Nat
  -- Terminal counter-move map `termY x` at column `a`.
  termY : Nat → Nat
  -- Board predicate `board i x y`.
  board : Nat → Nat → Nat → Bool
  -- Feasibility of `initX`.
  initX_le : initX ≤ b
  -- Feasibility preservation of `stepX`.
  stepX_le : ∀ i x, x ≤ b → stepX i x ≤ b
  -- Feasibility preservation of `stepY`.
  stepY_le : ∀ i x y, x ≤ b → y ≤ c → stepY i x y ≤ c
  -- Feasibility preservation of `termY`.
  termY_le : ∀ x, x ≤ b → termY x ≤ c

/-- Alias for Beckmann–Buss **General Local Improvement (`LI`)**. -/
abbrev LocalImprovement := LIInstance

/-- The three canonical violation clauses of 2-dimensional `LIInstance`:
1. `initFail y`: counter-move `y ≤ c` falsifies `board 0 initX y`.
2. `stepFail i x y`: at `i + 1 ≤ a`, `x ≤ b`, `y ≤ c`, `board i x (stepY i x y) = true` while
   `board (i + 1) (stepX i x) y = false`.
3. `termFail x`: at final column `a`, `x ≤ b` satisfies `board a x (termY x) = true`. -/
inductive LISolution (I : LIInstance) where
  | initFail (y : Nat) (hy : y ≤ I.c) (hboard : I.board 0 I.initX y = false)
  | stepFail (i x y : Nat) (hi : i + 1 ≤ I.a) (hx : x ≤ I.b) (hy : y ≤ I.c)
      (hprev : I.board i x (I.stepY i x y) = true)
      (hnext : I.board (i + 1) (I.stepX i x) y = false)
  | termFail (x : Nat) (hx : x ≤ I.b) (hboard : I.board I.a x (I.termY x) = true)

/-- Forward column walk `walkX i` along `I.stepX` starting from `I.initX`. -/
def LIInstance.walkX (I : LIInstance) : Nat → Nat
  | 0 => I.initX
  | i + 1 => I.stepX i (I.walkX i)

/-- Every position along `I.walkX` stays within `[0, I.b]`. -/
theorem LIInstance.walkX_le (I : LIInstance) : ∀ i : Nat, I.walkX i ≤ I.b
  | 0 => I.initX_le
  | i + 1 => I.stepX_le i (I.walkX i) (I.walkX_le i)

/-- Choice-free backward counter-move sweep along `I.walkX` using `I.stepY`. -/
def LIInstance.backtrackY (I : LIInstance) :
    ∀ (k y : Nat), k ≤ I.a → y ≤ I.c → I.board k (I.walkX k) y = false → LISolution I
  | 0, y, _, hy, h0 => .initFail y hy h0
  | k + 1, y, hk, hy, hnext =>
      let xk := I.walkX k
      let hxk := I.walkX_le k
      let yPrev := I.stepY k xk y
      let hyPrev := I.stepY_le k xk y hxk hy
      match hprev : I.board k xk yPrev with
      | true => .stepFail k xk y hk hxk hy hprev hnext
      | false => I.backtrackY k yPrev (Nat.le_of_succ_le hk) hyPrev hprev

/-- **Choice-Free Constructive `LI` Totality (`li_total`, `[propext, Quot.sound]`):**
Every 2-dimensional `LIInstance` constructively yields an `LISolution` via a forward `stepX` walk
to column `a` followed by a backward `stepY` sweep. -/
def li_total (I : LIInstance) : LISolution I :=
  let xEnd := I.walkX I.a
  let hxEnd := I.walkX_le I.a
  let yEnd := I.termY xEnd
  let hyEnd := I.termY_le xEnd hxEnd
  match hterm : I.board I.a xEnd yEnd with
  | true => .termFail xEnd hxEnd hterm
  | false => I.backtrackY I.a yEnd (Nat.le_refl I.a) hyEnd hterm

/-- Abstract Beckmann–Buss **Parametric Local Improvement (`PLI`)** instance: a family of
2-dimensional local-improvement boards indexed by parameter `p ∈ [0, pBound]` together with a
designated target parameter `paramSel ≤ pBound`. -/
structure PLIInstance where
  -- Maximum parameter index `pBound`.
  pBound : Nat
  -- Designated parameter slice `paramSel ≤ pBound`.
  paramSel : Nat
  -- Feasibility of `paramSel`.
  paramSel_le : paramSel ≤ pBound
  -- Family of 2-dimensional `LIInstance` boards indexed by parameter `p`.
  slice : Nat → LIInstance

/-- Alias for Beckmann–Buss **Parametric Local Improvement (`PLI`)**. -/
abbrev ParametricLocalImprovement := PLIInstance

/-- Solution to a `PLIInstance`: a valid parameter `p ≤ pBound` equal to `paramSel` together with
an `LISolution` on `slice p`. -/
structure PLISolution (I : PLIInstance) where
  -- Parameter index witnessing the solution.
  param : Nat
  -- Feasibility bound `param ≤ pBound`.
  param_le : param ≤ I.pBound
  -- Parameter selection agreement `param = paramSel`.
  param_eq : param = I.paramSel
  -- Underlying 2-dimensional local-improvement solution on slice `param`.
  sol : LISolution (I.slice param)

/-- **Choice-Free Constructive `PLI` Totality (`pli_total`, `[propext, Quot.sound]`):**
Every `PLIInstance` constructively admits a `PLISolution` on its designated slice. -/
def pli_total (I : PLIInstance) : PLISolution I :=
  ⟨I.paramSel, I.paramSel_le, rfl, li_total (I.slice I.paramSel)⟩

/-- Abstract **`k`-Dimensional Local Improvement (`LI_k`)** instance over stages `[0, a]` and
coordinate bound `[0, b]^k`: generalizes `LLI` (`k = 1`) and `LI` (`k = 2`) to arbitrary
alternation dimension `k`, aligning directly with Skelley–Thapen `GIKInstance k`. -/
structure LIKInstance (k : Nat) where
  -- Maximum stage index `a` (stages `0, 1, ..., a`).
  a : Nat
  -- Maximum coordinate value `b`.
  b : Nat
  -- `k`-dimensional board predicate `board i u` at stage `i` and coordinate vector `u : Fin k → Nat`.
  board : Nat → (Fin k → Nat) → Bool
  -- Initial boundary strategy at stage `0`.
  initStrat : Fin k → (Fin k → Nat) → Nat
  -- Adjacent-stage local improvement transition strategy between stage `i` and `i + 1`.
  stepStrat : Nat → Fin k → (Fin k → Nat) → Nat
  -- Terminal boundary counter-strategy at stage `a`.
  termStrat : Fin k → (Fin k → Nat) → Nat
  -- Range preservation for `initStrat`.
  initStrat_le : ∀ r u, initStrat r u ≤ b
  -- Range preservation for `stepStrat`.
  stepStrat_le : ∀ i r u, stepStrat i r u ≤ b
  -- Range preservation for `termStrat`.
  termStrat_le : ∀ r u, termStrat r u ≤ b

/-- Canonical view of a `LIKInstance k` as a `k`-turn game-induction instance `GIKInstance k`. -/
def LIKInstance.toGIK {k : Nat} (I : LIKInstance k) : GIKInstance k where
  a := I.a
  b := I.b
  payoff := I.board
  rootWhite := I.initStrat
  stepRed := I.stepStrat
  termBlack := I.termStrat
  rootWhite_le := I.initStrat_le
  stepRed_le := I.stepStrat_le
  termBlack_le := I.termStrat_le

/-- Canonical view of a `GIKInstance k` as a `k`-dimensional local-improvement instance `LIKInstance k`. -/
def gikToLIK {k : Nat} (I : GIKInstance k) : LIKInstance k where
  a := I.a
  b := I.b
  board := I.payoff
  initStrat := I.rootWhite
  stepStrat := I.stepRed
  termStrat := I.termBlack
  initStrat_le := I.rootWhite_le
  stepStrat_le := I.stepRed_le
  termStrat_le := I.termBlack_le

/-- Stage-`0` boundary play induced by `I.initStrat` against coordinate vector `m`. -/
def LIKInstance.initPlay {k : Nat} (I : LIKInstance k) (m : Fin k → Nat) : Fin k → Nat :=
  I.toGIK.rootPlay m

/-- Stage-`i` play induced by `I.stepStrat i` on master coordinate vector `m`. -/
def LIKInstance.prevPlay {k : Nat} (I : LIKInstance k) (i : Nat) (m : Fin k → Nat) : Fin k → Nat :=
  I.toGIK.topPlay i m

/-- Stage-`(i + 1)` play induced by `I.stepStrat i` on master coordinate vector `m`. -/
def LIKInstance.nextPlay {k : Nat} (I : LIKInstance k) (i : Nat) (m : Fin k → Nat) : Fin k → Nat :=
  I.toGIK.botPlay i m

/-- Stage-`a` terminal boundary play induced by `I.termStrat` against coordinate vector `m`. -/
def LIKInstance.termPlay {k : Nat} (I : LIKInstance k) (m : Fin k → Nat) : Fin k → Nat :=
  I.toGIK.termPlay m

/-- The three canonical violation clauses of `k`-dimensional `LIKInstance k`. -/
inductive LIKSolution {k : Nat} (I : LIKInstance k) where
  | initFail (m : Fin k → Nat) (hm : PlayBounded I.b m)
      (hboard : I.board 0 (I.initPlay m) = false)
  | stepFail (i : Nat) (m : Fin k → Nat) (hi : i + 1 ≤ I.a) (hm : PlayBounded I.b m)
      (hprev : I.board i (I.prevPlay i m) = true)
      (hnext : I.board (i + 1) (I.nextPlay i m) = false)
  | termFail (m : Fin k → Nat) (hm : PlayBounded I.b m)
      (hboard : I.board I.a (I.termPlay m) = true)

/-- **Choice-Free Constructive `LI_k` Totality (`liK_total`, `[propext, Quot.sound]`):**
Every `k`-dimensional `LIKInstance k` constructively admits an `LIKSolution` via `giK_total`. -/
def liK_total {k : Nat} (I : LIKInstance k) : LIKSolution I :=
  match giK_total I.toGIK with
  | .rootFail m hm hpay => .initFail m hm hpay
  | .stepFail i m hi hm htop hbot => .stepFail i m hi hm htop hbot
  | .termFail m hm hpay => .termFail m hm hpay

/-! ## Section 2: Pure `PV₁` Syntactic Local Improvement Instances & `BinaryMachine` Compilation -/

private def substCtx1 {ctx ctx' : Nat} (pMap : Fin ctx → PV1Term false ctx')
    (t0 : PV1Term false ctx') (e : PV1Term false (ctx + 1)) : PV1Term false ctx' :=
  e.subst (Fin.cases t0 pMap)

private def substCtx2 {ctx ctx' : Nat} (pMap : Fin ctx → PV1Term false ctx')
    (t1 t0 : PV1Term false ctx') (e : PV1Term false (ctx + 2)) : PV1Term false ctx' :=
  e.subst (Fin.cases t0 (Fin.cases t1 pMap))

private def substCtx3 {ctx ctx' : Nat} (pMap : Fin ctx → PV1Term false ctx')
    (t2 t1 t0 : PV1Term false ctx') (e : PV1Term false (ctx + 3)) : PV1Term false ctx' :=
  e.subst (Fin.cases t0 (Fin.cases t1 (Fin.cases t2 pMap)))

private theorem eval_substCtx1 {ctx ctx' : Nat} (ρ' : Fin ctx' → Nat)
    (pMap : Fin ctx → PV1Term false ctx') (t0 : PV1Term false ctx')
    (e : PV1Term false (ctx + 1)) :
    evalTermPure ρ' (substCtx1 pMap t0 e) =
      evalTermPure (consEnv (evalTermPure ρ' t0) (fun j => evalTermPure ρ' (pMap j))) e := by
  dsimp only [substCtx1]
  rw [evalTermPure_subst]
  congr 1; funext j; cases j using Fin.cases <;> rfl

private theorem eval_substCtx2 {ctx ctx' : Nat} (ρ' : Fin ctx' → Nat)
    (pMap : Fin ctx → PV1Term false ctx') (t1 t0 : PV1Term false ctx')
    (e : PV1Term false (ctx + 2)) :
    evalTermPure ρ' (substCtx2 pMap t1 t0 e) =
      evalTermPure (consEnv (evalTermPure ρ' t0)
        (consEnv (evalTermPure ρ' t1) (fun j => evalTermPure ρ' (pMap j)))) e := by
  dsimp only [substCtx2]
  rw [evalTermPure_subst]
  congr 1; funext j
  cases j using Fin.cases with
  | zero => rfl
  | succ j1 => cases j1 using Fin.cases <;> rfl

private theorem eval_substCtx3 {ctx ctx' : Nat} (ρ' : Fin ctx' → Nat)
    (pMap : Fin ctx → PV1Term false ctx') (t2 t1 t0 : PV1Term false ctx')
    (e : PV1Term false (ctx + 3)) :
    evalTermPure ρ' (substCtx3 pMap t2 t1 t0 e) =
      evalTermPure (consEnv (evalTermPure ρ' t0)
        (consEnv (evalTermPure ρ' t1)
          (consEnv (evalTermPure ρ' t2) (fun j => evalTermPure ρ' (pMap j))))) e := by
  dsimp only [substCtx3]
  rw [evalTermPure_subst]
  congr 1; funext j
  cases j using Fin.cases with
  | zero => rfl
  | succ j1 =>
      cases j1 using Fin.cases with
      | zero => rfl
      | succ j2 => cases j2 using Fin.cases <;> rfl

@[simp] private theorem bb_evalTermPure_succTerm {ctx : Nat} (ρ : Fin ctx → Nat)
    (t : PV1Term false ctx) :
    evalTermPure ρ (succTerm t) = evalTermPure ρ t + 1 :=
  BoundedArithmeticCollapseCore.evalTermPure_succTerm ρ t

@[simp] private theorem bb_evalTermPure_addTerm {ctx : Nat} (ρ : Fin ctx → Nat)
    (t₁ t₂ : PV1Term false ctx) :
    evalTermPure ρ (addTerm t₁ t₂) = evalTermPure ρ t₁ + evalTermPure ρ t₂ :=
  BoundedArithmeticCollapseCore.evalTermPure_addTerm ρ t₁ t₂

private theorem bb_evalTermPure_twoTerm {ctx : Nat} (ρ : Fin ctx → Nat) :
    evalTermPure ρ (twoTerm (b := false) (ctx := ctx)) = 2 :=
  evalTermPure_twoTerm ρ

/-! ### Pure `PV₁` Local Minimization (`PV1LMinInstance`) -/

/-- Pure Cobham `PV₁` syntactic **Local Minimization (`LMIN`)** instance in parameter context `ctx`.
All transitions and values are feasibility-capped via `minTerm`. -/
structure PV1LMinInstance (ctx : Nat) where
  -- Domain upper bound `a(ρ)`.
  aBound : PV1Term false ctx
  -- Value upper bound `b(ρ)`.
  bBound : PV1Term false ctx
  -- Raw initial position `initRaw(ρ)`.
  initRaw : PV1Term false ctx
  -- Raw neighborhood step `stepRaw(x, ρ)`.
  stepRaw : PV1Term false (ctx + 1)
  -- Raw value function `valRaw(x, ρ)`.
  valRaw : PV1Term false (ctx + 1)

/-- Feasibility-capped initial position `min(initRaw, aBound)`. -/
def PV1LMinInstance.init {ctx : Nat} (I : PV1LMinInstance ctx) : PV1Term false ctx :=
  minTerm I.initRaw I.aBound

/-- Feasibility-capped step term `min(stepRaw, aBound)`. -/
def PV1LMinInstance.step {ctx : Nat} (I : PV1LMinInstance ctx) : PV1Term false (ctx + 1) :=
  minTerm I.stepRaw (I.aBound.rename Fin.succ)

/-- Value-capped objective term `min(valRaw, bBound)`. -/
def PV1LMinInstance.val {ctx : Nat} (I : PV1LMinInstance ctx) : PV1Term false (ctx + 1) :=
  minTerm I.valRaw (I.bBound.rename Fin.succ)

/-- Semantic evaluation of `PV1LMinInstance` at `ρ` as an abstract `LMinInstance`. -/
def PV1LMinInstance.toAbstract {ctx : Nat} (I : PV1LMinInstance ctx)
    (ρ : Fin ctx → Nat) : LMinInstance where
  a := evalTermPure ρ I.aBound
  b := evalTermPure ρ I.bBound
  init := evalTermPure ρ I.init
  step x := evalTermPure (consEnv x ρ) I.step
  val x := evalTermPure (consEnv x ρ) I.val
  init_le := by simp only [PV1LMinInstance.init, evalTermPure_minTerm]; exact Nat.min_le_right _ _
  step_le x _ := by
    simp only [PV1LMinInstance.step, evalTermPure_minTerm, evalTermPure_weaken]
    exact Nat.min_le_right _ _
  val_le x _ := by
    simp only [PV1LMinInstance.val, evalTermPure_minTerm, evalTermPure_weaken]
    exact Nat.min_le_right _ _

/-- Sharply bounded local-minimum verifier formula `val(x) ≤ val(step(x))` in context `ctx + 1`. -/
def PV1LMinInstance.verForm {ctx : Nat} (I : PV1LMinInstance ctx) : PV1SharpFormula (ctx + 1) :=
  .le I.val (I.val.subst (substZeroInPlace I.step))

/-- Semantic solution predicate for `PV1LMinInstance`. -/
def PV1LMinInstance.IsSolution {ctx : Nat} (I : PV1LMinInstance ctx)
    (ρ : Fin ctx → Nat) (x : Nat) : Prop :=
  x ≤ evalTermPure ρ I.aBound ∧
    evalTermPure (consEnv x ρ) I.val ≤
      evalTermPure (consEnv (evalTermPure (consEnv x ρ) I.step) ρ) I.val

/-- Packaging `PV1LMinInstance` as a uniform `PV1SearchProblem ctx`. -/
def PV1LMinInstance.toSearchProblem {ctx : Nat} (I : PV1LMinInstance ctx) :
    PV1SearchProblem ctx where
  ver := I.verForm.toFunc
  witBound := I.aBound
  total ρ := by
    let sol := lmin_total (I.toAbstract ρ)
    refine ⟨sol.pos, sol.pos_le, ?_⟩
    rw [evalPV1_sharpToFunc]
    have hsh : evalSharp (consEnv sol.pos ρ) I.verForm = true := by
      simp only [PV1LMinInstance.verForm, evalSharp, decide_eq_true_eq,
        evalTermPure_substZeroInPlace]
      exact sol.isMin
    rw [hsh]; rfl

/-- Exact solution characterization for `PV1LMinInstance.toSearchProblem`. -/
theorem PV1LMinInstance.toSearchProblem_isSolution_iff {ctx : Nat} (I : PV1LMinInstance ctx)
    (ρ : Fin ctx → Nat) (x : Nat) :
    I.toSearchProblem.IsSolution ρ x ↔ I.IsSolution ρ x := by
  simp only [PV1SearchProblem.IsSolution, PV1LMinInstance.toSearchProblem,
    PV1LMinInstance.IsSolution, evalPV1_sharpToFunc, PV1LMinInstance.verForm, evalSharp,
    evalTermPure_substZeroInPlace]
  constructor
  · rintro ⟨hle, hv⟩
    refine ⟨hle, ?_⟩
    by_cases h : evalTermPure (consEnv x ρ) I.val ≤
        evalTermPure (consEnv (evalTermPure (consEnv x ρ) I.step) ρ) I.val
    · exact h
    · simp [h] at hv
  · rintro ⟨hle, hopt⟩
    exact ⟨hle, by simp [hopt]⟩

/-- Every component of `PV1LMinInstance` compiles to a clocked `BinaryMachine` `BMPolyTimeFn`. -/
theorem PV1LMinInstance.compiles_to_bm {ctx : Nat} (I : PV1LMinInstance ctx) :
    BMPolyTimeFn (fun w => natToBits (evalTermPure (decodeNatVec w) I.aBound)) ∧
    BMPolyTimeFn (fun w => natToBits (evalTermPure (decodeNatVec w) I.bBound)) ∧
    BMPolyTimeFn (fun w => natToBits (evalTermPure (decodeNatVec w) I.init)) ∧
    BMPolyTimeFn (fun w => natToBits (evalTermPure (decodeNatVec w) I.step)) ∧
    BMPolyTimeFn (fun w => natToBits (evalTermPure (decodeNatVec w) I.val)) :=
  ⟨pv1Term_to_bmPolyTimeFn I.aBound, pv1Term_to_bmPolyTimeFn I.bBound,
   pv1Term_to_bmPolyTimeFn I.init, pv1Term_to_bmPolyTimeFn I.step,
   pv1Term_to_bmPolyTimeFn I.val⟩

/-! ### Pure `PV₁` Linear Local Improvement (`PV1LLIInstance`) -/

/-- Pure Cobham `PV₁` syntactic **Linear Local Improvement (`LLI`)** instance in context `ctx`:
- `stepRaw` has context `ctx + 2` (`0 = x`, `1 = i`, tail `= ρ`),
- `goodPred` has context `ctx + 2` (`0 = x`, `1 = i`, tail `= ρ`), returning `1` iff valid. -/
structure PV1LLIInstance (ctx : Nat) where
  -- Stage upper bound `a(ρ)`.
  aBound : PV1Term false ctx
  -- State upper bound `b(ρ)`.
  bBound : PV1Term false ctx
  -- Raw initial state at stage `0`.
  initRaw : PV1Term false ctx
  -- Raw stage-to-stage transition `stepRaw(x, i, ρ)`.
  stepRaw : PV1Term false (ctx + 2)
  -- Validity indicator `goodPred(x, i, ρ) = 1`.
  goodPred : PV1Term false (ctx + 2)

/-- Feasibility-capped initial state `min(initRaw, bBound)`. -/
def PV1LLIInstance.init {ctx : Nat} (I : PV1LLIInstance ctx) : PV1Term false ctx :=
  minTerm I.initRaw I.bBound

/-- Feasibility-capped transition term `min(stepRaw, bBound)`. -/
def PV1LLIInstance.step {ctx : Nat} (I : PV1LLIInstance ctx) : PV1Term false (ctx + 2) :=
  minTerm I.stepRaw ((I.bBound.rename Fin.succ).rename Fin.succ)

/-- Semantic evaluation of `PV1LLIInstance` at `ρ` as an abstract `LLIInstance`. -/
def PV1LLIInstance.toAbstract {ctx : Nat} (I : PV1LLIInstance ctx)
    (ρ : Fin ctx → Nat) : LLIInstance where
  a := evalTermPure ρ I.aBound
  b := evalTermPure ρ I.bBound
  init := evalTermPure ρ I.init
  step i x := evalTermPure (consEnv x (consEnv i ρ)) I.step
  good i x := decide (evalTermPure (consEnv x (consEnv i ρ)) I.goodPred = 1)
  init_le := by simp only [PV1LLIInstance.init, evalTermPure_minTerm]; exact Nat.min_le_right _ _
  step_le i x _ := by
    simp only [PV1LLIInstance.step, evalTermPure_minTerm, evalTermPure_weaken]
    exact Nat.min_le_right _ _

/-- Polynomial witness bound for tagged `LLI` solutions `(tag, payload)`. -/
def PV1LLIInstance.witBound {ctx : Nat} (I : PV1LLIInstance ctx) : PV1Term false ctx :=
  pairBoundTerm twoTerm (maxTerm (pairBoundTerm I.aBound I.bBound) I.bBound)

/-- Semantic tagged solution predicate for `PV1LLIInstance`:
- `tag = 0`: `good 0 init = false` (`initFail`),
- `tag = 1`: `i + 1 ≤ a`, `x ≤ b`, `good i x = true ∧ good (i + 1) (step i x) = false` (`stepFail`),
- `tag = 2`: `x ≤ b`, `good a x = true` (`termFail`). -/
def PV1LLIInstance.IsSolution {ctx : Nat} (I : PV1LLIInstance ctx)
    (ρ : Fin ctx → Nat) (sol : Nat) : Prop :=
  let A := I.toAbstract ρ
  let tag := fstNat sol
  let pay := sndNat sol
  (tag = 0 ∧ A.good 0 A.init = false) ∨
  (tag = 1 ∧ fstNat pay + 1 ≤ A.a ∧ sndNat pay ≤ A.b ∧
    A.good (fstNat pay) (sndNat pay) = true ∧
    A.good (fstNat pay + 1) (A.step (fstNat pay) (sndNat pay)) = false) ∨
  (tag = 2 ∧ pay ≤ A.b ∧ A.good A.a pay = true)

/-- Encode an abstract `LLISolution (I.toAbstract ρ)` as a single natural number. -/
def PV1LLIInstance.encodeSolution {ctx : Nat} (I : PV1LLIInstance ctx)
    (ρ : Fin ctx → Nat) : LLISolution (I.toAbstract ρ) → Nat
  | .initFail _ => pairNat 0 0
  | .stepFail i x _ _ _ _ => pairNat 1 (pairNat i x)
  | .termFail x _ _ => pairNat 2 x

/-- Every encoded `LLISolution` satisfies `witBound` and `IsSolution`. -/
theorem PV1LLIInstance.encodeSolution_spec {ctx : Nat} (I : PV1LLIInstance ctx)
    (ρ : Fin ctx → Nat) (s : LLISolution (I.toAbstract ρ)) :
    I.encodeSolution ρ s ≤ evalTermPure ρ I.witBound ∧
    I.IsSolution ρ (I.encodeSolution ρ s) := by
  have h2 : evalTerm defaultOracleFamily ρ (twoTerm (b := false) (ctx := ctx)) = 2 :=
    evalTermPure_twoTerm ρ
  cases s with
  | initFail hfail =>
      refine ⟨?_, Or.inl ⟨by simp [encodeSolution], hfail⟩⟩
      exact pairNat_le_eval_pairBoundTerm defaultOracleFamily ρ twoTerm _
        (by rw [h2]; exact Nat.zero_le 2) (Nat.zero_le _)
  | stepFail i x hi hx hcur hnext =>
      refine ⟨?_, Or.inr (Or.inl ⟨by simp [encodeSolution], by simp [encodeSolution]; omega,
        by simp [encodeSolution]; exact hx, by simp [encodeSolution]; exact hcur,
        by simp [encodeSolution]; exact hnext⟩)⟩
      have hpx : pairNat i x ≤ evalTermPure ρ (pairBoundTerm I.aBound I.bBound) :=
        pairNat_le_eval_pairBoundTerm defaultOracleFamily ρ I.aBound I.bBound
          (Nat.le_of_succ_le hi) hx
      have hmx : evalTermPure ρ (pairBoundTerm I.aBound I.bBound) ≤
          evalTermPure ρ (maxTerm (pairBoundTerm I.aBound I.bBound) I.bBound) := by
        simp only [evalTermPure, evalTerm_maxTerm]; exact Nat.le_max_left _ _
      exact pairNat_le_eval_pairBoundTerm defaultOracleFamily ρ twoTerm _
        (by rw [h2]; omega) (Nat.le_trans hpx hmx)
  | termFail x hx hterm =>
      refine ⟨?_, Or.inr (Or.inr ⟨by simp [encodeSolution], by simp [encodeSolution]; exact hx,
        by simp [encodeSolution]; exact hterm⟩)⟩
      have hmx : x ≤ evalTermPure ρ (maxTerm (pairBoundTerm I.aBound I.bBound) I.bBound) := by
        simp only [evalTermPure, evalTerm_maxTerm]
        exact Nat.le_trans hx (Nat.le_max_right _ _)
      exact pairNat_le_eval_pairBoundTerm defaultOracleFamily ρ twoTerm _ (by rw [h2]) hmx

/-- Sharply bounded solution verifier formula for `PV1LLIInstance` in context `ctx + 1`. -/
def PV1LLIInstance.verForm {ctx : Nat} (I : PV1LLIInstance ctx) : PV1SharpFormula (ctx + 1) :=
  let pMap : Fin ctx → PV1Term false (ctx + 1) := fun j => .var j.succ
  let tag := fstTerm (.var 0)
  let pay := sndTerm (.var 0)
  let aT := I.aBound.rename Fin.succ
  let bT := I.bBound.rename Fin.succ
  let initT := I.init.rename Fin.succ
  let c0 : PV1SharpFormula (ctx + 1) :=
    .conj (.eq tag zeroTerm)
      (.neg (.eq (substCtx2 pMap zeroTerm initT I.goodPred) oneTerm))
  let i1 := fstTerm pay
  let x1 := sndTerm pay
  let nx1 := substCtx2 pMap i1 x1 I.step
  let c1 : PV1SharpFormula (ctx + 1) :=
    .conj (.eq tag oneTerm)
      (.conj (.le (succTerm i1) aT)
        (.conj (.le x1 bT)
          (.conj (.eq (substCtx2 pMap i1 x1 I.goodPred) oneTerm)
            (.neg (.eq (substCtx2 pMap (succTerm i1) nx1 I.goodPred) oneTerm)))))
  let c2 : PV1SharpFormula (ctx + 1) :=
    .conj (.eq tag twoTerm)
      (.conj (.le pay bT)
        (.eq (substCtx2 pMap aT pay I.goodPred) oneTerm))
  .disj c0 (.disj c1 c2)

/-- Exact semantic equivalence between `I.verForm` and `I.IsSolution`. -/
theorem PV1LLIInstance.evalSharp_verForm_iff {ctx : Nat} (I : PV1LLIInstance ctx)
    (ρ : Fin ctx → Nat) (sol : Nat) :
    evalSharp (consEnv sol ρ) I.verForm = true ↔ I.IsSolution ρ sol := by
  simp only [PV1LLIInstance.verForm, PV1LLIInstance.IsSolution, PV1LLIInstance.toAbstract,
    evalSharp, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
    decide_eq_false_iff_not, eval_substCtx2, evalTermPure_fstTerm, evalTermPure_sndTerm,
    evalTermPure_var, consEnv_zero, evalTermPure_zeroTerm, evalTermPure_oneTerm,
    evalTermPure_twoTerm, evalTermPure_weaken, bb_evalTermPure_succTerm]
  rfl

/-- Packaging `PV1LLIInstance` as a uniform `PV1SearchProblem ctx`. -/
def PV1LLIInstance.toSearchProblem {ctx : Nat} (I : PV1LLIInstance ctx) :
    PV1SearchProblem ctx where
  ver := I.verForm.toFunc
  witBound := I.witBound
  total ρ := by
    let s := lli_total (I.toAbstract ρ)
    have hsp := I.encodeSolution_spec ρ s
    refine ⟨I.encodeSolution ρ s, hsp.1, ?_⟩
    rw [evalPV1_sharpToFunc, (I.evalSharp_verForm_iff ρ _).mpr hsp.2]
    rfl

/-- Exact solution characterization for `PV1LLIInstance.toSearchProblem`. -/
theorem PV1LLIInstance.toSearchProblem_isSolution_iff {ctx : Nat} (I : PV1LLIInstance ctx)
    (ρ : Fin ctx → Nat) (sol : Nat) :
    I.toSearchProblem.IsSolution ρ sol ↔
      sol ≤ evalTermPure ρ I.witBound ∧ I.IsSolution ρ sol := by
  simp only [PV1SearchProblem.IsSolution, PV1LLIInstance.toSearchProblem, evalPV1_sharpToFunc]
  constructor
  · rintro ⟨hle, hv⟩
    refine ⟨hle, (I.evalSharp_verForm_iff ρ sol).mp ?_⟩
    cases h : evalSharp (consEnv sol ρ) I.verForm with
    | true => rfl
    | false => rw [h] at hv; cases hv
  · rintro ⟨hle, hsol⟩
    exact ⟨hle, by rw [(I.evalSharp_verForm_iff ρ sol).mpr hsol]; rfl⟩

/-- Every component of `PV1LLIInstance` compiles to a clocked `BinaryMachine` `BMPolyTimeFn`. -/
theorem PV1LLIInstance.compiles_to_bm {ctx : Nat} (I : PV1LLIInstance ctx) :
    BMPolyTimeFn (fun w => natToBits (evalTermPure (decodeNatVec w) I.aBound)) ∧
    BMPolyTimeFn (fun w => natToBits (evalTermPure (decodeNatVec w) I.bBound)) ∧
    BMPolyTimeFn (fun w => natToBits (evalTermPure (decodeNatVec w) I.init)) ∧
    BMPolyTimeFn (fun w => natToBits (evalTermPure (decodeNatVec w) I.step)) ∧
    BMPolyTimeFn (fun w => natToBits (evalTermPure (decodeNatVec w) I.goodPred)) :=
  ⟨pv1Term_to_bmPolyTimeFn I.aBound, pv1Term_to_bmPolyTimeFn I.bBound,
   pv1Term_to_bmPolyTimeFn I.init, pv1Term_to_bmPolyTimeFn I.step,
   pv1Term_to_bmPolyTimeFn I.goodPred⟩

/-! ### Pure `PV₁` General 2-Dimensional Local Improvement (`PV1LIInstance`) -/

/-- Pure Cobham `PV₁` syntactic **General 2-Dimensional Local Improvement (`LI`)** instance:
- `stepXRaw` has context `ctx + 2` (`0 = x`, `1 = i`, tail `= ρ`),
- `stepYRaw` has context `ctx + 3` (`0 = y`, `1 = x`, `2 = i`, tail `= ρ`),
- `termYRaw` has context `ctx + 1` (`0 = x`, tail `= ρ`),
- `boardPred` has context `ctx + 3` (`0 = y`, `1 = x`, `2 = i`, tail `= ρ`). -/
structure PV1LIInstance (ctx : Nat) where
  -- Stage / column upper bound `a(ρ)`.
  aBound : PV1Term false ctx
  -- Row / strategy upper bound `b(ρ)`.
  bBound : PV1Term false ctx
  -- Counter-move / label upper bound `c(ρ)`.
  cBound : PV1Term false ctx
  -- Raw initial move at column `0`.
  initXRaw : PV1Term false ctx
  -- Raw forward transition `stepXRaw(x, i, ρ)`.
  stepXRaw : PV1Term false (ctx + 2)
  -- Raw backward counter-move transition `stepYRaw(y, x, i, ρ)`.
  stepYRaw : PV1Term false (ctx + 3)
  -- Raw terminal counter-move `termYRaw(x, ρ)`.
  termYRaw : PV1Term false (ctx + 1)
  -- Board consistency predicate `boardPred(y, x, i, ρ) = 1`.
  boardPred : PV1Term false (ctx + 3)

/-- Feasibility-capped initial move `min(initXRaw, bBound)`. -/
def PV1LIInstance.initX {ctx : Nat} (I : PV1LIInstance ctx) : PV1Term false ctx :=
  minTerm I.initXRaw I.bBound

/-- Feasibility-capped forward transition `min(stepXRaw, bBound)`. -/
def PV1LIInstance.stepX {ctx : Nat} (I : PV1LIInstance ctx) : PV1Term false (ctx + 2) :=
  minTerm I.stepXRaw ((I.bBound.rename Fin.succ).rename Fin.succ)

/-- Feasibility-capped backward counter-move transition `min(stepYRaw, cBound)`. -/
def PV1LIInstance.stepY {ctx : Nat} (I : PV1LIInstance ctx) : PV1Term false (ctx + 3) :=
  minTerm I.stepYRaw (((I.cBound.rename Fin.succ).rename Fin.succ).rename Fin.succ)

/-- Feasibility-capped terminal counter-move `min(termYRaw, cBound)`. -/
def PV1LIInstance.termY {ctx : Nat} (I : PV1LIInstance ctx) : PV1Term false (ctx + 1) :=
  minTerm I.termYRaw (I.cBound.rename Fin.succ)

/-- Semantic evaluation of `PV1LIInstance` at `ρ` as an abstract `LIInstance`. -/
def PV1LIInstance.toAbstract {ctx : Nat} (I : PV1LIInstance ctx)
    (ρ : Fin ctx → Nat) : LIInstance where
  a := evalTermPure ρ I.aBound
  b := evalTermPure ρ I.bBound
  c := evalTermPure ρ I.cBound
  initX := evalTermPure ρ I.initX
  stepX i x := evalTermPure (consEnv x (consEnv i ρ)) I.stepX
  stepY i x y := evalTermPure (consEnv y (consEnv x (consEnv i ρ))) I.stepY
  termY x := evalTermPure (consEnv x ρ) I.termY
  board i x y := decide (evalTermPure (consEnv y (consEnv x (consEnv i ρ))) I.boardPred = 1)
  initX_le := by simp only [PV1LIInstance.initX, evalTermPure_minTerm]; exact Nat.min_le_right _ _
  stepX_le i x _ := by
    simp only [PV1LIInstance.stepX, evalTermPure_minTerm, evalTermPure_weaken]
    exact Nat.min_le_right _ _
  stepY_le i x y _ _ := by
    simp only [PV1LIInstance.stepY, evalTermPure_minTerm, evalTermPure_weaken]
    exact Nat.min_le_right _ _
  termY_le x _ := by
    simp only [PV1LIInstance.termY, evalTermPure_minTerm, evalTermPure_weaken]
    exact Nat.min_le_right _ _

/-- Polynomial witness bound for tagged `LI` solutions `(tag, payload)`. -/
def PV1LIInstance.witBound {ctx : Nat} (I : PV1LIInstance ctx) : PV1Term false ctx :=
  pairBoundTerm twoTerm
    (maxTerm I.cBound (maxTerm (pairBoundTerm I.aBound (pairBoundTerm I.bBound I.cBound)) I.bBound))

/-- Semantic tagged solution predicate for `PV1LIInstance`:
- `tag = 0`: `y ≤ c ∧ board 0 initX y = false`,
- `tag = 1`: `i + 1 ≤ a ∧ x ≤ b ∧ y ≤ c ∧ board i x (stepY i x y) = true ∧ board (i+1) (stepX i x) y = false`,
- `tag = 2`: `x ≤ b ∧ board a x (termY x) = true`. -/
def PV1LIInstance.IsSolution {ctx : Nat} (I : PV1LIInstance ctx)
    (ρ : Fin ctx → Nat) (sol : Nat) : Prop :=
  let A := I.toAbstract ρ
  let tag := fstNat sol
  let pay := sndNat sol
  (tag = 0 ∧ pay ≤ A.c ∧ A.board 0 A.initX pay = false) ∨
  (tag = 1 ∧ fstNat pay + 1 ≤ A.a ∧ fstNat (sndNat pay) ≤ A.b ∧ sndNat (sndNat pay) ≤ A.c ∧
    A.board (fstNat pay) (fstNat (sndNat pay))
      (A.stepY (fstNat pay) (fstNat (sndNat pay)) (sndNat (sndNat pay))) = true ∧
    A.board (fstNat pay + 1) (A.stepX (fstNat pay) (fstNat (sndNat pay)))
      (sndNat (sndNat pay)) = false) ∨
  (tag = 2 ∧ pay ≤ A.b ∧ A.board A.a pay (A.termY pay) = true)

/-- Encode an abstract `LISolution (I.toAbstract ρ)` as a single natural number. -/
def PV1LIInstance.encodeSolution {ctx : Nat} (I : PV1LIInstance ctx)
    (ρ : Fin ctx → Nat) : LISolution (I.toAbstract ρ) → Nat
  | .initFail y _ _ => pairNat 0 y
  | .stepFail i x y _ _ _ _ _ => pairNat 1 (pairNat i (pairNat x y))
  | .termFail x _ _ => pairNat 2 x

/-- Every encoded `LISolution` satisfies `witBound` and `IsSolution`. -/
theorem PV1LIInstance.encodeSolution_spec {ctx : Nat} (I : PV1LIInstance ctx)
    (ρ : Fin ctx → Nat) (s : LISolution (I.toAbstract ρ)) :
    I.encodeSolution ρ s ≤ evalTermPure ρ I.witBound ∧
    I.IsSolution ρ (I.encodeSolution ρ s) := by
  have h2 : evalTerm defaultOracleFamily ρ (twoTerm (b := false) (ctx := ctx)) = 2 :=
    evalTermPure_twoTerm ρ
  cases s with
  | initFail y hy hboard =>
      refine ⟨?_, Or.inl ⟨by simp [encodeSolution], by simp [encodeSolution]; exact hy,
        by simp [encodeSolution]; exact hboard⟩⟩
      have hmx : y ≤ evalTermPure ρ (maxTerm I.cBound
          (maxTerm (pairBoundTerm I.aBound (pairBoundTerm I.bBound I.cBound)) I.bBound)) := by
        simp only [evalTermPure, evalTerm_maxTerm]
        exact Nat.le_trans hy (Nat.le_max_left _ _)
      exact pairNat_le_eval_pairBoundTerm defaultOracleFamily ρ twoTerm _
        (by rw [h2]; exact Nat.zero_le 2) hmx
  | stepFail i x y hi hx hy hprev hnext =>
      refine ⟨?_, Or.inr (Or.inl ⟨by simp [encodeSolution], by simp [encodeSolution]; omega,
        by simp [encodeSolution]; exact hx, by simp [encodeSolution]; exact hy,
        by simp [encodeSolution]; exact hprev, by simp [encodeSolution]; exact hnext⟩)⟩
      have hxy : pairNat x y ≤ evalTermPure ρ (pairBoundTerm I.bBound I.cBound) :=
        pairNat_le_eval_pairBoundTerm defaultOracleFamily ρ I.bBound I.cBound hx hy
      have hixy : pairNat i (pairNat x y) ≤
          evalTermPure ρ (pairBoundTerm I.aBound (pairBoundTerm I.bBound I.cBound)) :=
        pairNat_le_eval_pairBoundTerm defaultOracleFamily ρ I.aBound _ (Nat.le_of_succ_le hi) hxy
      have hmx : evalTermPure ρ (pairBoundTerm I.aBound (pairBoundTerm I.bBound I.cBound)) ≤
          evalTermPure ρ (maxTerm I.cBound
            (maxTerm (pairBoundTerm I.aBound (pairBoundTerm I.bBound I.cBound)) I.bBound)) := by
        simp only [evalTermPure, evalTerm_maxTerm]
        exact Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
      exact pairNat_le_eval_pairBoundTerm defaultOracleFamily ρ twoTerm _
        (by rw [h2]; omega) (Nat.le_trans hixy hmx)
  | termFail x hx hboard =>
      refine ⟨?_, Or.inr (Or.inr ⟨by simp [encodeSolution], by simp [encodeSolution]; exact hx,
        by simp [encodeSolution]; exact hboard⟩)⟩
      have hmx : x ≤ evalTermPure ρ (maxTerm I.cBound
          (maxTerm (pairBoundTerm I.aBound (pairBoundTerm I.bBound I.cBound)) I.bBound)) := by
        simp only [evalTermPure, evalTerm_maxTerm]
        exact Nat.le_trans hx (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
      exact pairNat_le_eval_pairBoundTerm defaultOracleFamily ρ twoTerm _ (by rw [h2]) hmx

/-- Sharply bounded solution verifier formula for `PV1LIInstance` in context `ctx + 1`. -/
def PV1LIInstance.verForm {ctx : Nat} (I : PV1LIInstance ctx) : PV1SharpFormula (ctx + 1) :=
  let pMap : Fin ctx → PV1Term false (ctx + 1) := fun j => .var j.succ
  let tag := fstTerm (.var 0)
  let pay := sndTerm (.var 0)
  let aT := I.aBound.rename Fin.succ
  let bT := I.bBound.rename Fin.succ
  let cT := I.cBound.rename Fin.succ
  let initXT := I.initX.rename Fin.succ
  let c0 : PV1SharpFormula (ctx + 1) :=
    .conj (.eq tag zeroTerm)
      (.conj (.le pay cT)
        (.neg (.eq (substCtx3 pMap zeroTerm initXT pay I.boardPred) oneTerm)))
  let i1 := fstTerm pay
  let x1 := fstTerm (sndTerm pay)
  let y1 := sndTerm (sndTerm pay)
  let sy1 := substCtx3 pMap i1 x1 y1 I.stepY
  let sx1 := substCtx2 pMap i1 x1 I.stepX
  let c1 : PV1SharpFormula (ctx + 1) :=
    .conj (.eq tag oneTerm)
      (.conj (.le (succTerm i1) aT)
        (.conj (.le x1 bT)
          (.conj (.le y1 cT)
            (.conj (.eq (substCtx3 pMap i1 x1 sy1 I.boardPred) oneTerm)
              (.neg (.eq (substCtx3 pMap (succTerm i1) sx1 y1 I.boardPred) oneTerm))))))
  let ty2 := substCtx1 pMap pay I.termY
  let c2 : PV1SharpFormula (ctx + 1) :=
    .conj (.eq tag twoTerm)
      (.conj (.le pay bT)
        (.eq (substCtx3 pMap aT pay ty2 I.boardPred) oneTerm))
  .disj c0 (.disj c1 c2)

/-- Exact semantic equivalence between `I.verForm` and `I.IsSolution`. -/
theorem PV1LIInstance.evalSharp_verForm_iff {ctx : Nat} (I : PV1LIInstance ctx)
    (ρ : Fin ctx → Nat) (sol : Nat) :
    evalSharp (consEnv sol ρ) I.verForm = true ↔ I.IsSolution ρ sol := by
  simp only [PV1LIInstance.verForm, PV1LIInstance.IsSolution, PV1LIInstance.toAbstract,
    evalSharp, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
    decide_eq_false_iff_not, eval_substCtx3, eval_substCtx2, eval_substCtx1, evalTermPure_fstTerm,
    evalTermPure_sndTerm, evalTermPure_var, consEnv_zero, evalTermPure_zeroTerm,
    evalTermPure_oneTerm, evalTermPure_twoTerm, evalTermPure_weaken, bb_evalTermPure_succTerm]
  rfl

/-- Packaging `PV1LIInstance` as a uniform `PV1SearchProblem ctx`. -/
def PV1LIInstance.toSearchProblem {ctx : Nat} (I : PV1LIInstance ctx) :
    PV1SearchProblem ctx where
  ver := I.verForm.toFunc
  witBound := I.witBound
  total ρ := by
    let s := li_total (I.toAbstract ρ)
    have hsp := I.encodeSolution_spec ρ s
    refine ⟨I.encodeSolution ρ s, hsp.1, ?_⟩
    rw [evalPV1_sharpToFunc, (I.evalSharp_verForm_iff ρ _).mpr hsp.2]
    rfl

/-- Exact solution characterization for `PV1LIInstance.toSearchProblem`. -/
theorem PV1LIInstance.toSearchProblem_isSolution_iff {ctx : Nat} (I : PV1LIInstance ctx)
    (ρ : Fin ctx → Nat) (sol : Nat) :
    I.toSearchProblem.IsSolution ρ sol ↔
      sol ≤ evalTermPure ρ I.witBound ∧ I.IsSolution ρ sol := by
  simp only [PV1SearchProblem.IsSolution, PV1LIInstance.toSearchProblem, evalPV1_sharpToFunc]
  constructor
  · rintro ⟨hle, hv⟩
    refine ⟨hle, (I.evalSharp_verForm_iff ρ sol).mp ?_⟩
    cases h : evalSharp (consEnv sol ρ) I.verForm with
    | true => rfl
    | false => rw [h] at hv; cases hv
  · rintro ⟨hle, hsol⟩
    exact ⟨hle, by rw [(I.evalSharp_verForm_iff ρ sol).mpr hsol]; rfl⟩

/-- Every component of `PV1LIInstance` compiles to a clocked `BinaryMachine` `BMPolyTimeFn`. -/
theorem PV1LIInstance.compiles_to_bm {ctx : Nat} (I : PV1LIInstance ctx) :
    BMPolyTimeFn (fun w => natToBits (evalTermPure (decodeNatVec w) I.aBound)) ∧
    BMPolyTimeFn (fun w => natToBits (evalTermPure (decodeNatVec w) I.bBound)) ∧
    BMPolyTimeFn (fun w => natToBits (evalTermPure (decodeNatVec w) I.cBound)) ∧
    BMPolyTimeFn (fun w => natToBits (evalTermPure (decodeNatVec w) I.initX)) ∧
    BMPolyTimeFn (fun w => natToBits (evalTermPure (decodeNatVec w) I.stepX)) ∧
    BMPolyTimeFn (fun w => natToBits (evalTermPure (decodeNatVec w) I.stepY)) ∧
    BMPolyTimeFn (fun w => natToBits (evalTermPure (decodeNatVec w) I.termY)) ∧
    BMPolyTimeFn (fun w => natToBits (evalTermPure (decodeNatVec w) I.boardPred)) :=
  ⟨pv1Term_to_bmPolyTimeFn I.aBound, pv1Term_to_bmPolyTimeFn I.bBound,
   pv1Term_to_bmPolyTimeFn I.cBound, pv1Term_to_bmPolyTimeFn I.initX,
   pv1Term_to_bmPolyTimeFn I.stepX, pv1Term_to_bmPolyTimeFn I.stepY,
   pv1Term_to_bmPolyTimeFn I.termY, pv1Term_to_bmPolyTimeFn I.boardPred⟩

/-! ### Pure `PV₁` Parametric Local Improvement (`PV1PLIInstance`) & `k`-Dimensional `PV1LIKInstance` -/

/-- Pure Cobham `PV₁` syntactic **Parametric Local Improvement (`PLI`)** instance: adds an
explicit parameter slot `0 = p` (`≤ pBound`) to a family of `PV1LIInstance (ctx + 1)` boards
together with a designated parameter selector `paramSelRaw`. -/
structure PV1PLIInstance (ctx : Nat) where
  -- Parameter upper bound `P(ρ)`.
  pBound : PV1Term false ctx
  -- Raw designated parameter `p₀(ρ)`.
  paramSelRaw : PV1Term false ctx
  -- Parameterized family of 2-dimensional local-improvement boards (`slot 0 = p`, tail `= ρ`).
  family : PV1LIInstance (ctx + 1)

/-- Feasibility-capped designated parameter `min(paramSelRaw, pBound)`. -/
def PV1PLIInstance.paramSel {ctx : Nat} (I : PV1PLIInstance ctx) : PV1Term false ctx :=
  minTerm I.paramSelRaw I.pBound

/-- Specialize a `PV1PLIInstance` at its designated parameter `paramSel` into a `PV1LIInstance ctx`. -/
def PV1PLIInstance.selectedSlice {ctx : Nat} (I : PV1PLIInstance ctx) : PV1LIInstance ctx where
  aBound := I.family.aBound.subst (substOne I.paramSel)
  bBound := I.family.bBound.subst (substOne I.paramSel)
  cBound := I.family.cBound.subst (substOne I.paramSel)
  initXRaw := I.family.initXRaw.subst (substOne I.paramSel)
  stepXRaw :=
    let p2 := (I.paramSel.rename Fin.succ).rename Fin.succ
    I.family.stepXRaw.subst (Fin.cases (.var 0) (Fin.cases (.var 1)
      (Fin.cases p2 (fun j => .var j.succ.succ))))
  stepYRaw :=
    let p3 := ((I.paramSel.rename Fin.succ).rename Fin.succ).rename Fin.succ
    I.family.stepYRaw.subst (Fin.cases (.var 0) (Fin.cases (.var 1) (Fin.cases (.var 2)
      (Fin.cases p3 (fun j => .var j.succ.succ.succ)))))
  termYRaw :=
    let p1 := I.paramSel.rename Fin.succ
    I.family.termYRaw.subst (Fin.cases (.var 0) (Fin.cases p1 (fun j => .var j.succ)))
  boardPred :=
    let p3 := ((I.paramSel.rename Fin.succ).rename Fin.succ).rename Fin.succ
    I.family.boardPred.subst (Fin.cases (.var 0) (Fin.cases (.var 1) (Fin.cases (.var 2)
      (Fin.cases p3 (fun j => .var j.succ.succ.succ)))))

/-- Semantic evaluation of `PV1PLIInstance` at `ρ` as an abstract `PLIInstance`. -/
def PV1PLIInstance.toAbstract {ctx : Nat} (I : PV1PLIInstance ctx)
    (ρ : Fin ctx → Nat) : PLIInstance where
  pBound := evalTermPure ρ I.pBound
  paramSel := evalTermPure ρ I.paramSel
  paramSel_le := by
    simp only [PV1PLIInstance.paramSel, evalTermPure_minTerm]; exact Nat.min_le_right _ _
  slice p := I.family.toAbstract (consEnv p ρ)

/-- The specialized slice `I.selectedSlice.toAbstract ρ` agrees identically with
`I.family.toAbstract (consEnv (evalTermPure ρ I.paramSel) ρ)`. -/
theorem PV1PLIInstance.selectedSlice_toAbstract {ctx : Nat} (I : PV1PLIInstance ctx)
    (ρ : Fin ctx → Nat) :
    I.selectedSlice.toAbstract ρ = I.family.toAbstract (consEnv (evalTermPure ρ I.paramSel) ρ) := by
  have h1 : ∀ t : PV1Term false (ctx + 1),
      evalTermPure ρ (t.subst (substOne I.paramSel)) =
        evalTermPure (consEnv (evalTermPure ρ I.paramSel) ρ) t := fun t => by
    rw [evalTermPure_subst]; congr 1; funext j; cases j using Fin.cases <;> rfl
  have h2 : ∀ (x : Nat) (t : PV1Term false (ctx + 2)),
      evalTermPure (consEnv x ρ)
        (t.subst (Fin.cases (.var 0) (Fin.cases (I.paramSel.rename Fin.succ) (fun j => .var j.succ)))) =
      evalTermPure (consEnv x (consEnv (evalTermPure ρ I.paramSel) ρ)) t := fun x t => by
    rw [evalTermPure_subst]; congr 1; funext j
    cases j using Fin.cases with
    | zero => rfl
    | succ j1 =>
        cases j1 using Fin.cases with
        | zero => exact evalTermPure_weaken x ρ I.paramSel
        | succ j2 => rfl
  have h3 : ∀ (i x : Nat) (t : PV1Term false (ctx + 3)),
      evalTermPure (consEnv x (consEnv i ρ))
        (t.subst (Fin.cases (.var 0) (Fin.cases (.var 1)
          (Fin.cases ((I.paramSel.rename Fin.succ).rename Fin.succ)
            (fun j => .var j.succ.succ))))) =
      evalTermPure (consEnv x (consEnv i (consEnv (evalTermPure ρ I.paramSel) ρ))) t := fun i x t => by
    rw [evalTermPure_subst]; congr 1; funext j
    cases j using Fin.cases with
    | zero => rfl
    | succ j1 =>
        cases j1 using Fin.cases with
        | zero => rfl
        | succ j2 =>
            cases j2 using Fin.cases with
            | zero =>
                change evalTermPure (consEnv x (consEnv i ρ))
                  ((I.paramSel.rename Fin.succ).rename Fin.succ) = evalTermPure ρ I.paramSel
                rw [evalTermPure_weaken, evalTermPure_weaken]
            | succ j3 => rfl
  have h4 : ∀ (i x y : Nat) (t : PV1Term false (ctx + 4)),
      evalTermPure (consEnv y (consEnv x (consEnv i ρ)))
        (t.subst (Fin.cases (.var 0) (Fin.cases (.var 1) (Fin.cases (.var 2)
          (Fin.cases (((I.paramSel.rename Fin.succ).rename Fin.succ).rename Fin.succ)
            (fun j => .var j.succ.succ.succ)))))) =
      evalTermPure (consEnv y (consEnv x (consEnv i (consEnv (evalTermPure ρ I.paramSel) ρ)))) t :=
    fun i x y t => by
      rw [evalTermPure_subst]; congr 1; funext j
      cases j using Fin.cases with
      | zero => rfl
      | succ j1 =>
          cases j1 using Fin.cases with
          | zero => rfl
          | succ j2 =>
              cases j2 using Fin.cases with
              | zero => rfl
              | succ j3 =>
                  cases j3 using Fin.cases with
                  | zero =>
                      change evalTermPure (consEnv y (consEnv x (consEnv i ρ)))
                        (((I.paramSel.rename Fin.succ).rename Fin.succ).rename Fin.succ) =
                        evalTermPure ρ I.paramSel
                      rw [evalTermPure_weaken, evalTermPure_weaken, evalTermPure_weaken]
                  | succ j4 => rfl
  dsimp only [PV1LIInstance.toAbstract, PV1PLIInstance.selectedSlice,
    PV1LIInstance.initX, PV1LIInstance.stepX, PV1LIInstance.stepY, PV1LIInstance.termY]
  congr 1
  · exact h1 I.family.aBound
  · exact h1 I.family.bBound
  · exact h1 I.family.cBound
  · simp only [evalTermPure_minTerm, h1]
  · funext i x; simp only [evalTermPure_minTerm, evalTermPure_weaken, h1, h3]
  · funext i x y; simp only [evalTermPure_minTerm, evalTermPure_weaken, h1, h4]
  · funext x; simp only [evalTermPure_minTerm, evalTermPure_weaken, h1, h2]
  · funext i x y; simp only [h4]

/-- Polynomial witness bound for `PV1PLIInstance` solutions `⟨p, sol⟩`. -/
def PV1PLIInstance.witBound {ctx : Nat} (I : PV1PLIInstance ctx) : PV1Term false ctx :=
  pairBoundTerm I.pBound (I.selectedSlice.witBound)

/-- Packaging `PV1PLIInstance` as a `PV1SearchProblem ctx` whose solutions are pairs `⟨p, sol⟩`
with `p = paramSel` and `sol` solving `I.selectedSlice`. -/
def PV1PLIInstance.toSearchProblem {ctx : Nat} (I : PV1PLIInstance ctx) :
    PV1SearchProblem ctx where
  ver :=
    let pV := fstTerm (.var 0)
    let sV := sndTerm (.var 0)
    let checkSlice := I.selectedSlice.verForm.subst (Fin.cases sV (fun j => .var j.succ))
    (PV1SharpFormula.conj (.eq pV (I.paramSel.rename Fin.succ)) checkSlice).toFunc
  witBound := I.witBound
  total ρ := by
    obtain ⟨s, hsLe, hsOk⟩ := I.selectedSlice.toSearchProblem.total ρ
    let p0 := evalTermPure ρ I.paramSel
    have hp0 : p0 ≤ evalTermPure ρ I.pBound := by
      simp only [p0, PV1PLIInstance.paramSel, evalTermPure_minTerm]; exact Nat.min_le_right _ _
    refine ⟨pairNat p0 s, pairNat_le_eval_pairBoundTerm defaultOracleFamily ρ _ _ hp0 hsLe, ?_⟩
    rw [evalPV1_sharpToFunc]
    have hsp := (I.selectedSlice.toSearchProblem_isSolution_iff ρ s).mp ⟨hsLe, hsOk⟩
    have hsh : evalSharp (consEnv (pairNat p0 s) ρ)
        (PV1SharpFormula.conj (.eq (fstTerm (.var 0)) (I.paramSel.rename Fin.succ))
          (I.selectedSlice.verForm.subst (Fin.cases (sndTerm (.var 0)) (fun j => .var j.succ)))) =
        true := by
      simp only [evalSharp, Bool.and_eq_true, decide_eq_true_eq, evalTermPure_fstTerm,
        evalTermPure_var, consEnv_zero, fstNat_pairNat, evalTermPure_weaken, p0, true_and]
      rw [evalSharp_subst]
      have henv : (fun i => evalTermPure (consEnv (pairNat (evalTermPure ρ I.paramSel) s) ρ)
          (Fin.cases (sndTerm (.var 0)) (fun j => .var j.succ) i)) = consEnv s ρ := by
        funext i; cases i using Fin.cases <;> simp
      rw [henv]
      exact (I.selectedSlice.evalSharp_verForm_iff ρ s).mpr hsp.2
    rw [hsh]; rfl

/-- Exact solution characterization for `PV1PLIInstance.toSearchProblem`. -/
theorem PV1PLIInstance.toSearchProblem_isSolution_iff {ctx : Nat} (I : PV1PLIInstance ctx)
    (ρ : Fin ctx → Nat) (w : Nat) :
    I.toSearchProblem.IsSolution ρ w ↔
      w ≤ evalTermPure ρ I.witBound ∧
      fstNat w = evalTermPure ρ I.paramSel ∧
      I.selectedSlice.IsSolution ρ (sndNat w) := by
  simp only [PV1SearchProblem.IsSolution, PV1PLIInstance.toSearchProblem, evalPV1_sharpToFunc]
  have henv : (fun i => evalTermPure (consEnv w ρ)
      (Fin.cases (sndTerm (.var 0)) (fun j => .var j.succ) i)) = consEnv (sndNat w) ρ := by
    funext i; cases i using Fin.cases <;> simp
  have hsh : evalSharp (consEnv w ρ)
      (PV1SharpFormula.conj (.eq (fstTerm (.var 0)) (I.paramSel.rename Fin.succ))
        (I.selectedSlice.verForm.subst (Fin.cases (sndTerm (.var 0)) (fun j => .var j.succ)))) =
      (decide (fstNat w = evalTermPure ρ I.paramSel) &&
        evalSharp (consEnv (sndNat w) ρ) I.selectedSlice.verForm) := by
    simp only [evalSharp, evalTermPure_fstTerm, evalTermPure_var, consEnv_zero,
      evalTermPure_weaken, evalSharp_subst, henv]
  rw [hsh]
  constructor
  · rintro ⟨hle, hv⟩
    cases h1 : decide (fstNat w = evalTermPure ρ I.paramSel) <;>
      cases h2 : evalSharp (consEnv (sndNat w) ρ) I.selectedSlice.verForm
    · simp [h1, h2] at hv
    · simp [h1, h2] at hv
    · simp [h1, h2] at hv
    · exact ⟨hle, of_decide_eq_true h1, (I.selectedSlice.evalSharp_verForm_iff ρ (sndNat w)).mp h2⟩
  · rintro ⟨hle, heq, hsol⟩
    rw [decide_eq_true heq, (I.selectedSlice.evalSharp_verForm_iff ρ (sndNat w)).mpr hsol]
    exact ⟨hle, rfl⟩

/-- Pure Cobham `PV₁` syntactic **`k`-Dimensional Local Improvement (`PV1LIKInstance k ctx`)**:
direct syntactic counterpart of `LIKInstance k` with packed `k`-dimensional coordinate vectors. -/
structure PV1LIKInstance (k ctx : Nat) where
  -- Stage bound `a(ρ)`.
  aBound : PV1Term false ctx
  -- Coordinate bound `b(ρ)`.
  bBound : PV1Term false ctx
  -- Board consistency indicator (`= 1` iff valid at `(i, unpackMoves u)`).
  boardPred : PV1Term false (ctx + 2)
  -- Raw initial boundary strategy at coordinate `r`.
  initStratRaw : Fin k → PV1Term false (ctx + 1)
  -- Raw adjacent-stage local improvement map at coordinate `r`.
  stepStratRaw : Fin k → PV1Term false (ctx + 2)
  -- Raw terminal boundary counter-strategy at coordinate `r`.
  termStratRaw : Fin k → PV1Term false (ctx + 1)

/-- Convert a `PV1LIKInstance k ctx` directly into a `PV1GIKInstance k ctx`. -/
def PV1LIKInstance.toPV1GIK {k ctx : Nat} (I : PV1LIKInstance k ctx) : PV1GIKInstance k ctx where
  aBound := I.aBound
  bBound := I.bBound
  payoffPred := I.boardPred
  rootWhiteRaw := I.initStratRaw
  stepRedRaw := I.stepStratRaw
  termBlackRaw := I.termStratRaw

/-- Convert a `PV1GIKInstance k ctx` directly into a `PV1LIKInstance k ctx`. -/
def pv1GIKToLIK {k ctx : Nat} (I : PV1GIKInstance k ctx) : PV1LIKInstance k ctx where
  aBound := I.aBound
  bBound := I.bBound
  boardPred := I.payoffPred
  initStratRaw := I.rootWhiteRaw
  stepStratRaw := I.stepRedRaw
  termStratRaw := I.termBlackRaw

/-- Semantic evaluation of `PV1LIKInstance k ctx` at `ρ` as an abstract `LIKInstance k`. -/
def PV1LIKInstance.toAbstract {k ctx : Nat} (I : PV1LIKInstance k ctx)
    (ρ : Fin ctx → Nat) : LIKInstance k :=
  gikToLIK (I.toPV1GIK.toAbstract ρ)

/-- Packaging `PV1LIKInstance k ctx` as a uniform `PV1SearchProblem ctx`. -/
def PV1LIKInstance.toSearchProblem {k ctx : Nat} (I : PV1LIKInstance k ctx) :
    PV1SearchProblem ctx :=
  I.toPV1GIK.toSearchProblem

/-- Lift a `PV1LIKInstance k ctx` to `PV1LIKInstance (k + 1) ctx` by ignoring coordinate `k`. -/
def PV1LIKInstance.liftSucc {k ctx : Nat} (I : PV1LIKInstance k ctx) :
    PV1LIKInstance (k + 1) ctx :=
  pv1GIKToLIK I.toPV1GIK.liftSucc

/-! ## Section 3: Exact `PV₁` Many-One Reductions (`PLS ≡ LMIN ≡ LLI ≤ CPLS ≤ LI ≡ GI_2`, `LI_k ≡ GI_k`) -/

/-- Direct conversion of a `PV1PLSInstance ctx` into a `PV1LMinInstance ctx`. -/
def plsToLMin {ctx : Nat} (P : PV1PLSInstance ctx) : PV1LMinInstance ctx where
  aBound := P.bound
  bBound := P.costBound
  initRaw := P.initRaw
  stepRaw := P.nextRaw
  valRaw := P.cost

/-- Direct conversion of a `PV1LMinInstance ctx` into a `PV1PLSInstance ctx`. -/
def lminToPLS {ctx : Nat} (I : PV1LMinInstance ctx) : PV1PLSInstance ctx where
  bound := I.aBound
  initRaw := I.initRaw
  cost := I.val
  nextRaw := I.stepRaw
  proj := .var 0

/-- **Syntactic Reduction `PLS ≤_m LMIN` (`pls_reduces_to_lmin`):**
Every `PV1PLSInstance` many-one reduces directly to `plsToLMin P`. -/
def pls_reduces_to_lmin {ctx : Nat} (P : PV1PLSInstance ctx) :
    ManyOneReduces (plsToSearchProblem P) (plsToLMin P).toSearchProblem where
  instMap i := .proj i
  witMap := .proj 0
  sound ρ z hz := by
    have hz' := ((plsToLMin P).toSearchProblem_isSolution_iff ρ z).mp hz
    rw [plsToSearchProblem_isSolution_iff]
    refine ⟨hz'.1, ?_⟩
    have hstepEq : evalTermPure (consEnv z ρ) (plsToLMin P).step =
        evalTermPure (consEnv z ρ) P.next := rfl
    have hle1 : evalTermPure (consEnv z ρ) P.cost ≤ evalTermPure ρ P.costBound :=
      P.eval_cost_le_costBound ρ hz'.1
    have hle2 : evalTermPure (consEnv (evalTermPure (consEnv z ρ) P.next) ρ) P.cost ≤
        evalTermPure ρ P.costBound :=
      P.eval_cost_le_costBound ρ (P.eval_next_le ρ z)
    have hopt := hz'.2
    rw [hstepEq] at hopt
    simp only [plsToLMin, PV1LMinInstance.val, evalTermPure_minTerm, evalTermPure_weaken,
      Nat.min_eq_left hle1, Nat.min_eq_left hle2] at hopt
    exact hopt

/-- **Syntactic Reduction `LMIN ≤_m PLS` (`lmin_reduces_to_pls`):**
Every `PV1LMinInstance` many-one reduces directly to `lminToPLS I`. -/
def lmin_reduces_to_pls {ctx : Nat} (I : PV1LMinInstance ctx) :
    ManyOneReduces I.toSearchProblem (plsToSearchProblem (lminToPLS I)) where
  instMap i := .proj i
  witMap := .proj 0
  sound ρ z hz := by
    have hz' := (plsToSearchProblem_isSolution_iff (lminToPLS I) ρ z).mp hz
    rw [I.toSearchProblem_isSolution_iff]
    exact hz'

/-- **Exact Many-One Equivalence `LMIN ≡_m PLS` (`lmin_equiv_pls`).** -/
def lmin_equiv_pls {ctx : Nat} (I : PV1LMinInstance ctx) :
    ManyOneEquiv I.toSearchProblem (plsToSearchProblem (lminToPLS I)) where
  toFun := lmin_reduces_to_pls I
  invFun :=
    { instMap := fun i => .proj i
      witMap := .proj 0
      sound := fun ρ z hz => by
        have hz' := (I.toSearchProblem_isSolution_iff ρ z).mp hz
        rw [plsToSearchProblem_isSolution_iff]
        exact hz' }

/-- Convert a `PV1LMinInstance ctx` into a `PV1LLIInstance ctx` via descending value stages:
stage `i ∈ [0, b]` represents remaining value budget `b - i`; `good i x` asserts that `x` has
value `val(x) ≤ b - i` and is NOT yet a local minimum (`val(step(x)) < val(x)`). -/
def lminToLLI {ctx : Nat} (I : PV1LMinInstance ctx) : PV1LLIInstance ctx where
  aBound := succTerm I.bBound
  bBound := I.aBound
  initRaw := I.initRaw
  stepRaw := I.stepRaw.subst (Fin.cases (.var 0) (fun j => .var j.succ.succ))
  goodPred :=
    let p2 : Fin ctx → PV1Term false (ctx + 2) := fun j => .var j.succ.succ
    let b2 := (I.bBound.rename Fin.succ).rename Fin.succ
    let vx := substCtx1 p2 (.var 0) I.val
    let sx := substCtx1 p2 (.var 0) I.step
    let vsx := substCtx1 p2 sx I.val
    -- `good i x` iff `i ≤ b`, `val(x) + i ≤ b`, and `val(step(x)) < val(x)`.
    andBTerm (leBTerm (.var 1) b2)
      (andBTerm (leBTerm (addTerm vx (.var 1)) b2) (ltBTerm vsx vx))

/-- **Syntactic Reduction `LMIN ≤_m LLI` (`lmin_reduces_to_lli`):**
Every `PV1LMinInstance` many-one reduces to `lminToLLI I`. -/
def lmin_reduces_to_lli {ctx : Nat} (I : PV1LMinInstance ctx) :
    ManyOneReduces I.toSearchProblem (lminToLLI I).toSearchProblem where
  instMap i := .proj i
  witMap :=
    let tag := fstTerm (.var 0)
    let pay := sndTerm (.var 0)
    (iteTerm (eqBTerm tag zeroTerm)
      (I.init.rename Fin.succ)
      (iteTerm (eqBTerm tag oneTerm)
        (substCtx1 (fun j => .var j.succ) (sndTerm pay) I.step)
        pay)).toFunc
  sound ρ z hz := by
    have hz' := ((lminToLLI I).toSearchProblem_isSolution_iff ρ z).mp hz
    rw [I.toSearchProblem_isSolution_iff, evalPV1Pure_toFunc]
    let A := I.toAbstract ρ
    have hgood : ∀ i x : Nat,
        ((lminToLLI I).toAbstract ρ).good i x = true ↔
          i ≤ A.b ∧ A.val x + i ≤ A.b ∧ A.val (A.step x) < A.val x := by
      intro i x
      dsimp only [PV1LLIInstance.toAbstract, lminToLLI, A, PV1LMinInstance.toAbstract]
      simp only [decide_eq_true_eq, evalTermPure_andBTerm, evalTermPure_leBTerm,
        evalTermPure_ltBTerm, eval_substCtx1, evalTermPure_var, consEnv_zero, consEnv_succ,
        evalTermPure_weaken, bb_evalTermPure_addTerm]
      by_cases h1 : i ≤ evalTermPure ρ I.bBound <;>
        by_cases h2 : evalTermPure (consEnv x ρ) I.val + i ≤ evalTermPure ρ I.bBound <;>
        by_cases h3 : evalTermPure (consEnv (evalTermPure (consEnv x ρ) I.step) ρ) I.val <
          evalTermPure (consEnv x ρ) I.val <;>
        simp [h1, h2, h3]
    have hstepEq : ∀ i x : Nat,
        ((lminToLLI I).toAbstract ρ).step i x = A.step x := by
      intro i x
      dsimp only [PV1LLIInstance.toAbstract, PV1LLIInstance.step, lminToLLI, A,
        PV1LMinInstance.toAbstract, PV1LMinInstance.step]
      simp only [evalTermPure_minTerm, evalTermPure_weaken, evalTermPure_subst]
      congr 1; congr 1; funext j; cases j using Fin.cases <;> rfl
    rcases hz'.2 with ⟨ht0, hfail⟩ | ⟨ht1, hi, hx, hcur, hnext⟩ | ⟨ht2, hx, hterm⟩
    · have hinitEq : ((lminToLLI I).toAbstract ρ).init = A.init := rfl
      rw [hinitEq] at hfail
      have hnot := mt (hgood 0 A.init).mpr (by rw [hfail]; decide)
      have h0le : 0 ≤ A.b := Nat.zero_le _
      have hvle : A.val A.init + 0 ≤ A.b := by
        rw [Nat.add_zero]; exact A.val_le A.init A.init_le
      have hopt : A.val A.init ≤ A.val (A.step A.init) := by
        by_contra hlt; exact hnot ⟨h0le, hvle, by omega⟩
      simp only [evalTermPure_iteTerm, evalTermPure_eqBTerm, evalTermPure_fstTerm,
        evalTermPure_var, consEnv_zero, evalTermPure_zeroTerm, ht0, ↓reduceIte, Nat.one_ne_zero,
        evalTermPure_weaken]
      exact ⟨A.init_le, hopt⟩
    · let i := fstNat (sndNat z)
      let x := sndNat (sndNat z)
      obtain ⟨hiB, hvalSum, hdrop⟩ := (hgood i x).mp hcur
      have hnot := mt (hgood (i + 1) (A.step x)).mpr (by rw [← hstepEq i x, hnext]; decide)
      have hleNext : A.val (A.step x) + (i + 1) ≤ A.b := by omega
      have hi1le : i + 1 ≤ A.b := by omega
      have hopt : A.val (A.step x) ≤ A.val (A.step (A.step x)) := by
        by_contra hlt; exact hnot ⟨hi1le, hleNext, by omega⟩
      have hstepLe : A.step x ≤ A.a := A.step_le x hx
      simp only [evalTermPure_iteTerm, evalTermPure_eqBTerm, evalTermPure_fstTerm,
        evalTermPure_sndTerm, evalTermPure_var, consEnv_zero, evalTermPure_zeroTerm,
        evalTermPure_oneTerm, ht1, Nat.one_ne_zero, ↓reduceIte, eval_substCtx1]
      exact ⟨hstepLe, hopt⟩
    · have haEq : ((lminToLLI I).toAbstract ρ).a = A.b + 1 := by
        simp [PV1LLIInstance.toAbstract, lminToLLI, A, PV1LMinInstance.toAbstract]
      rw [haEq] at hterm
      obtain ⟨hiB, _, _⟩ := (hgood (A.b + 1) (sndNat z)).mp hterm
      omega

/-- Convert a `PV1LLIInstance ctx` into a `PV1PLSInstance ctx` (via `GI_1` / stage-descent cost). -/
def lliToPLS {ctx : Nat} (I : PV1LLIInstance ctx) : PV1PLSInstance ctx where
  bound := pairBoundTerm I.aBound I.bBound
  initRaw := pairTerm zeroTerm I.init
  cost :=
    let p1 : Fin ctx → PV1Term false (ctx + 1) := fun j => .var j.succ
    let iT := fstTerm (.var 0)
    let xT := sndTerm (.var 0)
    let aT := I.aBound.rename Fin.succ
    let bT := I.bBound.rename Fin.succ
    let rootOk := eqBTerm (substCtx2 p1 zeroTerm (I.init.rename Fin.succ) I.goodPred) oneTerm
    let validCur :=
      andBTerm (leBTerm iT aT)
        (andBTerm (leBTerm xT bT) (eqBTerm (substCtx2 p1 iT xT I.goodPred) oneTerm))
    iteTerm rootOk
      (iteTerm validCur (subTerm aT iT) (succTerm aT))
      zeroTerm
  nextRaw :=
    let p1 : Fin ctx → PV1Term false (ctx + 1) := fun j => .var j.succ
    let iT := fstTerm (.var 0)
    let xT := sndTerm (.var 0)
    let aT := I.aBound.rename Fin.succ
    let bT := I.bBound.rename Fin.succ
    let rootOk := eqBTerm (substCtx2 p1 zeroTerm (I.init.rename Fin.succ) I.goodPred) oneTerm
    let validCur :=
      andBTerm (leBTerm iT aT)
        (andBTerm (leBTerm xT bT) (eqBTerm (substCtx2 p1 iT xT I.goodPred) oneTerm))
    let nx := substCtx2 p1 iT xT I.step
    let validNext :=
      andBTerm (ltBTerm iT aT)
        (eqBTerm (substCtx2 p1 (succTerm iT) nx I.goodPred) oneTerm)
    iteTerm rootOk
      (iteTerm validCur
        (iteTerm validNext (pairTerm (succTerm iT) nx) (.var 0))
        (pairTerm zeroTerm (I.init.rename Fin.succ)))
      (.var 0)
  proj := .var 0

/-- **Syntactic Reduction `LLI ≤_m PLS` (`lli_reduces_to_pls`):**
Every `PV1LLIInstance` many-one reduces to `lliToPLS I`. -/
def lli_reduces_to_pls {ctx : Nat} (I : PV1LLIInstance ctx) :
    ManyOneReduces I.toSearchProblem (plsToSearchProblem (lliToPLS I)) where
  instMap i := .proj i
  witMap :=
    let p1 : Fin ctx → PV1Term false (ctx + 1) := fun j => .var j.succ
    let rootOk := eqBTerm (substCtx2 p1 zeroTerm (I.init.rename Fin.succ) I.goodPred) oneTerm
    let iT := fstTerm (.var 0)
    let xT := sndTerm (.var 0)
    let aT := I.aBound.rename Fin.succ
    (iteTerm rootOk
      (iteTerm (ltBTerm iT aT)
        (pairTerm oneTerm (pairTerm iT xT))
        (pairTerm twoTerm xT))
      (pairTerm zeroTerm zeroTerm)).toFunc
  sound ρ s hs := by
    have hs' := (plsToSearchProblem_isSolution_iff (lliToPLS I) ρ s).mp hs
    rw [I.toSearchProblem_isSolution_iff, evalPV1Pure_toFunc]
    let A := I.toAbstract ρ
    have hrootEval : ∀ z : Nat,
        evalTermPure (consEnv z ρ)
          (eqBTerm (substCtx2 (fun j => .var j.succ) zeroTerm (I.init.rename Fin.succ) I.goodPred)
            oneTerm) = if A.good 0 A.init = true then 1 else 0 := fun z => by
      rw [evalTermPure_eqBTerm, eval_substCtx2]
      simp only [evalTermPure_var, evalTermPure_zeroTerm, evalTermPure_oneTerm,
        evalTermPure_weaken, A, PV1LLIInstance.toAbstract]
      by_cases hp : evalTermPure (consEnv (evalTermPure ρ I.init) (consEnv 0 ρ)) I.goodPred = 1
      · simp [hp]
      · simp [hp]
    by_cases hroot : A.good 0 A.init = true
    · have hcost_at : ∀ z : Nat,
          evalTermPure (consEnv z ρ) (lliToPLS I).cost =
            if fstNat z ≤ A.a ∧ sndNat z ≤ A.b ∧ A.good (fstNat z) (sndNat z) = true
            then A.a - fstNat z else A.a + 1 := fun z => by
        dsimp only [lliToPLS]
        rw [evalTermPure_iteTerm, hrootEval z]
        simp only [hroot, ↓reduceIte, Nat.one_ne_zero, evalTermPure_iteTerm,
          evalTermPure_andBTerm, evalTermPure_leBTerm, evalTermPure_eqBTerm, eval_substCtx2,
          evalTermPure_fstTerm, evalTermPure_sndTerm, evalTermPure_var, consEnv_zero,
          evalTermPure_oneTerm, evalTermPure_weaken, evalTermPure_subTerm,
          bb_evalTermPure_succTerm]
        have hgoodZ : A.good (fstNat z) (sndNat z) =
            decide (evalTermPure (consEnv (sndNat z) (consEnv (fstNat z) ρ)) I.goodPred = 1) := rfl
        have haEq : A.a = evalTermPure ρ I.aBound := rfl
        have hbEq : A.b = evalTermPure ρ I.bBound := rfl
        rw [hgoodZ, haEq, hbEq]
        by_cases h1 : fstNat z ≤ evalTermPure ρ I.aBound <;>
          by_cases h2 : sndNat z ≤ evalTermPure ρ I.bBound <;>
          by_cases h3 : evalTermPure (consEnv (sndNat z) (consEnv (fstNat z) ρ)) I.goodPred = 1 <;>
          simp [h1, h2, h3]
      have hcurValid : fstNat s ≤ A.a ∧ sndNat s ≤ A.b ∧ A.good (fstNat s) (sndNat s) = true := by
        by_contra hbad
        have hcs : evalTermPure (consEnv s ρ) (lliToPLS I).cost = A.a + 1 := by
          rw [hcost_at s]; simp [hbad]
        have hval0 : evalTermPure (consEnv s ρ)
            (andBTerm (leBTerm (fstTerm (.var 0)) (I.aBound.rename Fin.succ))
              (andBTerm (leBTerm (sndTerm (.var 0)) (I.bBound.rename Fin.succ))
                (eqBTerm (substCtx2 (fun j => .var j.succ) (fstTerm (.var 0)) (sndTerm (.var 0))
                  I.goodPred) oneTerm))) = 0 := by
          simp only [evalTermPure_andBTerm, evalTermPure_leBTerm, evalTermPure_eqBTerm,
            eval_substCtx2, evalTermPure_fstTerm, evalTermPure_sndTerm, evalTermPure_var,
            consEnv_zero, evalTermPure_oneTerm, evalTermPure_weaken]
          have haEq : A.a = evalTermPure ρ I.aBound := rfl
          have hbEq : A.b = evalTermPure ρ I.bBound := rfl
          rw [← haEq, ← hbEq]
          by_cases h1 : fstNat s ≤ A.a <;> by_cases h2 : sndNat s ≤ A.b
          · have h3 : evalTermPure (consEnv (sndNat s) (consEnv (fstNat s) ρ)) I.goodPred ≠ 1 :=
              fun hp => hbad ⟨h1, h2, decide_eq_true hp⟩
            simp [h1, h2, h3]
          all_goals simp [h1, h2]
        have hnxRaw : evalTermPure (consEnv s ρ) (lliToPLS I).nextRaw = pairNat 0 A.init := by
          dsimp only [lliToPLS]
          rw [evalTermPure_iteTerm, hrootEval s]
          simp only [hroot, ↓reduceIte, Nat.one_ne_zero, evalTermPure_iteTerm, hval0,
            evalTermPure_pairTerm, evalTermPure_zeroTerm, evalTermPure_weaken]
          rfl
        have hpLe : pairNat 0 A.init ≤ evalTermPure ρ (lliToPLS I).bound :=
          pairNat_le_eval_pairBoundTerm defaultOracleFamily ρ I.aBound I.bBound
            (Nat.zero_le _) A.init_le
        have hnx : evalTermPure (consEnv s ρ) (lliToPLS I).next = pairNat 0 A.init := by
          simp only [PV1PLSInstance.next, evalTermPure_minTerm, hnxRaw, evalTermPure_weaken]
          exact Nat.min_eq_left hpLe
        have hcn : evalTermPure (consEnv (pairNat 0 A.init) ρ) (lliToPLS I).cost = A.a := by
          rw [hcost_at (pairNat 0 A.init)]
          simp [fstNat_pairNat, sndNat_pairNat, A.init_le, hroot]
        have hopt := hs'.2
        rw [hcs, hnx, hcn] at hopt
        omega
      by_cases hlt : fstNat s < A.a
      · have hnextFalse : A.good (fstNat s + 1) (A.step (fstNat s) (sndNat s)) = false := by
          cases hnf : A.good (fstNat s + 1) (A.step (fstNat s) (sndNat s)) with
          | false => rfl
          | true =>
              exfalso
              let xNx := A.step (fstNat s) (sndNat s)
              have hxNxLe : xNx ≤ A.b := A.step_le (fstNat s) (sndNat s) hcurValid.2.1
              have hnxRaw : evalTermPure (consEnv s ρ) (lliToPLS I).nextRaw =
                  pairNat (fstNat s + 1) xNx := by
                dsimp only [lliToPLS]
                rw [evalTermPure_iteTerm, hrootEval s]
                simp only [hroot, ↓reduceIte, Nat.one_ne_zero, evalTermPure_iteTerm]
                have hpCur : evalTermPure (consEnv (sndNat s) (consEnv (fstNat s) ρ)) I.goodPred = 1 :=
                  of_decide_eq_true hcurValid.2.2
                have hpNx : evalTermPure (consEnv xNx (consEnv (fstNat s + 1) ρ)) I.goodPred = 1 :=
                  of_decide_eq_true hnf
                have h1 : fstNat s ≤ evalTermPure ρ I.aBound := hcurValid.1
                have h2 : sndNat s ≤ evalTermPure ρ I.bBound := hcurValid.2.1
                have hlt' : fstNat s < evalTermPure ρ I.aBound := hlt
                have hxNxEq : evalTermPure (consEnv s ρ)
                    (substCtx2 (fun j => .var j.succ) (fstTerm (.var 0)) (sndTerm (.var 0)) I.step) =
                    xNx := by
                  rw [eval_substCtx2]
                  simp only [evalTermPure_fstTerm, evalTermPure_sndTerm, evalTermPure_var,
                    consEnv_zero]
                  rfl
                simp [evalTermPure_andBTerm, evalTermPure_leBTerm, evalTermPure_ltBTerm,
                  evalTermPure_eqBTerm, hxNxEq, eval_substCtx2, evalTermPure_fstTerm,
                  evalTermPure_sndTerm, evalTermPure_var, consEnv_zero, evalTermPure_oneTerm,
                  evalTermPure_weaken, evalTermPure_pairTerm, bb_evalTermPure_succTerm,
                  h1, h2, hpCur, hlt', hpNx]
              have hpLe : pairNat (fstNat s + 1) xNx ≤ evalTermPure ρ (lliToPLS I).bound :=
                pairNat_le_eval_pairBoundTerm defaultOracleFamily ρ I.aBound I.bBound
                  (Nat.succ_le_of_lt hlt) hxNxLe
              have hnx : evalTermPure (consEnv s ρ) (lliToPLS I).next =
                  pairNat (fstNat s + 1) xNx := by
                simp only [PV1PLSInstance.next, evalTermPure_minTerm, hnxRaw, evalTermPure_weaken]
                exact Nat.min_eq_left hpLe
              have hcs : evalTermPure (consEnv s ρ) (lliToPLS I).cost = A.a - fstNat s := by
                rw [hcost_at s]; simp [hcurValid]
              have hcn : evalTermPure (consEnv (pairNat (fstNat s + 1) xNx) ρ) (lliToPLS I).cost =
                  A.a - (fstNat s + 1) := by
                rw [hcost_at (pairNat (fstNat s + 1) xNx)]
                simp [fstNat_pairNat, sndNat_pairNat, Nat.succ_le_of_lt hlt, hxNxLe, hnf, xNx]
              have hopt := hs'.2
              rw [hcs, hnx, hcn] at hopt
              omega
        let hsol : LLISolution A := .stepFail (fstNat s) (sndNat s) (Nat.succ_le_of_lt hlt)
          hcurValid.2.1 hcurValid.2.2 hnextFalse
        have hsp := I.encodeSolution_spec ρ hsol
        have hout : evalTermPure (consEnv s ρ)
            (iteTerm (eqBTerm (substCtx2 (fun j => .var j.succ) zeroTerm (I.init.rename Fin.succ)
                I.goodPred) oneTerm)
              (iteTerm (ltBTerm (fstTerm (.var 0)) (I.aBound.rename Fin.succ))
                (pairTerm oneTerm (pairTerm (fstTerm (.var 0)) (sndTerm (.var 0))))
                (pairTerm twoTerm (sndTerm (.var 0))))
              (pairTerm zeroTerm zeroTerm)) = I.encodeSolution ρ hsol := by
          rw [evalTermPure_iteTerm, hrootEval s]
          have hlt' : fstNat s < evalTermPure ρ I.aBound := hlt
          simp [hroot, evalTermPure_iteTerm, evalTermPure_ltBTerm, evalTermPure_weaken, hlt',
            PV1LLIInstance.encodeSolution, hsol]
        rw [hout]; exact hsp
      · have hiEq : fstNat s = A.a := by omega
        let hsol : LLISolution A := .termFail (sndNat s) hcurValid.2.1 (hiEq ▸ hcurValid.2.2)
        have hsp := I.encodeSolution_spec ρ hsol
        have hout : evalTermPure (consEnv s ρ)
            (iteTerm (eqBTerm (substCtx2 (fun j => .var j.succ) zeroTerm (I.init.rename Fin.succ)
                I.goodPred) oneTerm)
              (iteTerm (ltBTerm (fstTerm (.var 0)) (I.aBound.rename Fin.succ))
                (pairTerm oneTerm (pairTerm (fstTerm (.var 0)) (sndTerm (.var 0))))
                (pairTerm twoTerm (sndTerm (.var 0))))
              (pairTerm zeroTerm zeroTerm)) = I.encodeSolution ρ hsol := by
          rw [evalTermPure_iteTerm, hrootEval s]
          have hlt' : ¬ (fstNat s < evalTermPure ρ I.aBound) := hlt
          simp [hroot, evalTermPure_iteTerm, evalTermPure_ltBTerm, evalTermPure_weaken, hlt',
            PV1LLIInstance.encodeSolution, hsol]
        rw [hout]; exact hsp
    · have hrf : A.good 0 A.init = false := Bool.eq_false_iff.mpr hroot
      let hsol : LLISolution A := .initFail hrf
      have hsp := I.encodeSolution_spec ρ hsol
      have hout : evalTermPure (consEnv s ρ)
          (iteTerm (eqBTerm (substCtx2 (fun j => .var j.succ) zeroTerm (I.init.rename Fin.succ)
              I.goodPred) oneTerm)
            (iteTerm (ltBTerm (fstTerm (.var 0)) (I.aBound.rename Fin.succ))
              (pairTerm oneTerm (pairTerm (fstTerm (.var 0)) (sndTerm (.var 0))))
              (pairTerm twoTerm (sndTerm (.var 0))))
            (pairTerm zeroTerm zeroTerm)) = I.encodeSolution ρ hsol := by
        rw [evalTermPure_iteTerm, hrootEval s]
        simp [hroot, PV1LLIInstance.encodeSolution, hsol]
      rw [hout]; exact hsp

/-- **Syntactic Reduction `PLS ≤_m LLI` (`pls_reduces_to_lli`):**
Every `PV1PLSInstance` many-one reduces to `lminToLLI (plsToLMin P)`. -/
def pls_reduces_to_lli {ctx : Nat} (P : PV1PLSInstance ctx) :
    ManyOneReduces (plsToSearchProblem P) (lminToLLI (plsToLMin P)).toSearchProblem :=
  (pls_reduces_to_lmin P).trans (lmin_reduces_to_lli (plsToLMin P))

/-- **Syntactic Reduction `LLI ≤_m LMIN` (`lli_reduces_to_lmin`):**
Every `PV1LLIInstance` many-one reduces to `plsToLMin (lliToPLS I)`. -/
def lli_reduces_to_lmin {ctx : Nat} (I : PV1LLIInstance ctx) :
    ManyOneReduces I.toSearchProblem (plsToLMin (lliToPLS I)).toSearchProblem :=
  (lli_reduces_to_pls I).trans (pls_reduces_to_lmin (lliToPLS I))

/-- Embed a `PV1LLIInstance ctx` into a degenerate (`c = 0`) 2-dimensional `PV1LIInstance ctx`. -/
def lliToLI {ctx : Nat} (I : PV1LLIInstance ctx) : PV1LIInstance ctx where
  aBound := I.aBound
  bBound := I.bBound
  cBound := zeroTerm
  initXRaw := I.initRaw
  stepXRaw := I.stepRaw
  stepYRaw := zeroTerm
  termYRaw := zeroTerm
  boardPred := I.goodPred.subst (Fin.cases (.var 1) (Fin.cases (.var 2) (fun j => .var j.succ.succ.succ)))

/-- **Syntactic Reduction `LLI ≤_m LI` (`lli_reduces_to_li`):**
Every 1-dimensional `PV1LLIInstance` many-one reduces to the 2-dimensional `PV1LIInstance`
`lliToLI I`. -/
def lli_reduces_to_li {ctx : Nat} (I : PV1LLIInstance ctx) :
    ManyOneReduces I.toSearchProblem (lliToLI I).toSearchProblem where
  instMap i := .proj i
  witMap :=
    let tag := fstTerm (.var 0)
    let pay := sndTerm (.var 0)
    (iteTerm (eqBTerm tag zeroTerm)
      (pairTerm zeroTerm zeroTerm)
      (iteTerm (eqBTerm tag oneTerm)
        (pairTerm oneTerm (pairTerm (fstTerm pay) (fstTerm (sndTerm pay))))
        (pairTerm twoTerm pay))).toFunc
  sound ρ z hz := by
    have hz' := ((lliToLI I).toSearchProblem_isSolution_iff ρ z).mp hz
    rw [I.toSearchProblem_isSolution_iff, evalPV1Pure_toFunc]
    let A := I.toAbstract ρ
    have hboard : ∀ i x y : Nat,
        ((lliToLI I).toAbstract ρ).board i x y = A.good i x := fun i x y => by
      dsimp only [PV1LIInstance.toAbstract, lliToLI, A, PV1LLIInstance.toAbstract]
      rw [evalTermPure_subst]
      have henv : (fun j => evalTermPure (consEnv y (consEnv x (consEnv i ρ)))
          (Fin.cases (.var 1) (Fin.cases (.var 2) (fun q => .var q.succ.succ.succ)) j)) =
          consEnv x (consEnv i ρ) := by
        funext j
        cases j using Fin.cases with
        | zero => rfl
        | succ j1 => cases j1 using Fin.cases <;> rfl
      rw [henv]
    rcases hz'.2 with ⟨ht0, _, h0⟩ | ⟨ht1, hi, hx, _, hprev, hnext⟩ | ⟨ht2, hx, hterm⟩
    · rw [hboard] at h0
      let hsol : LLISolution A := .initFail h0
      have hsp := I.encodeSolution_spec ρ hsol
      have hout : evalTermPure (consEnv z ρ)
          (iteTerm (eqBTerm (fstTerm (.var 0)) zeroTerm) (pairTerm zeroTerm zeroTerm)
            (iteTerm (eqBTerm (fstTerm (.var 0)) oneTerm)
              (pairTerm oneTerm (pairTerm (fstTerm (sndTerm (.var 0)))
                (fstTerm (sndTerm (sndTerm (.var 0))))))
              (pairTerm twoTerm (sndTerm (.var 0))))) = I.encodeSolution ρ hsol := by
        simp [ht0, PV1LLIInstance.encodeSolution, hsol]
      rw [hout]; exact hsp
    · rw [hboard] at hprev hnext
      let hsol : LLISolution A := .stepFail (fstNat (sndNat z)) (fstNat (sndNat (sndNat z)))
        hi hx hprev hnext
      have hsp := I.encodeSolution_spec ρ hsol
      have hout : evalTermPure (consEnv z ρ)
          (iteTerm (eqBTerm (fstTerm (.var 0)) zeroTerm) (pairTerm zeroTerm zeroTerm)
            (iteTerm (eqBTerm (fstTerm (.var 0)) oneTerm)
              (pairTerm oneTerm (pairTerm (fstTerm (sndTerm (.var 0)))
                (fstTerm (sndTerm (sndTerm (.var 0))))))
              (pairTerm twoTerm (sndTerm (.var 0))))) = I.encodeSolution ρ hsol := by
        simp [ht1, PV1LLIInstance.encodeSolution, hsol]
      rw [hout]; exact hsp
    · rw [hboard] at hterm
      let hsol : LLISolution A := .termFail (sndNat z) hx hterm
      have hsp := I.encodeSolution_spec ρ hsol
      have hout : evalTermPure (consEnv z ρ)
          (iteTerm (eqBTerm (fstTerm (.var 0)) zeroTerm) (pairTerm zeroTerm zeroTerm)
            (iteTerm (eqBTerm (fstTerm (.var 0)) oneTerm)
              (pairTerm oneTerm (pairTerm (fstTerm (sndTerm (.var 0)))
                (fstTerm (sndTerm (sndTerm (.var 0))))))
              (pairTerm twoTerm (sndTerm (.var 0))))) = I.encodeSolution ρ hsol := by
        simp [ht2, PV1LLIInstance.encodeSolution, hsol]
      rw [hout]; exact hsp

/-- Direct embedding of a Krajíček–Skelley–Thapen `PV1CPLSInstance ctx` into a 2-dimensional
Beckmann–Buss `PV1LIInstance ctx` (`board i x y := ¬ hasColor i x y`, `stepY i x y := y`). -/
def cplsToLI {ctx : Nat} (C : PV1CPLSInstance ctx) : PV1LIInstance ctx where
  aBound := C.aBound
  bBound := C.bBound
  cBound := C.cBound
  initXRaw := zeroTerm
  stepXRaw := C.stepRaw
  stepYRaw := .var 0
  termYRaw := C.botColRaw
  boardPred := notBTerm (eqBTerm C.colorPred oneTerm)

/-- **Syntactic Reduction `CPLS ≤_m LI` (`cpls_reduces_to_li`):**
Every Krajíček–Skelley–Thapen `PV1CPLSInstance` many-one reduces directly to `cplsToLI C`. -/
def cpls_reduces_to_li {ctx : Nat} (C : PV1CPLSInstance ctx) :
    ManyOneReduces C.toSearchProblem (cplsToLI C).toSearchProblem where
  instMap i := .proj i
  witMap :=
    let tag := fstTerm (.var 0)
    let pay := sndTerm (.var 0)
    let i1 := fstTerm pay
    let x1 := fstTerm (sndTerm pay)
    let y1 := sndTerm (sndTerm pay)
    (iteTerm (eqBTerm tag zeroTerm)
      (pairTerm zeroTerm pay)
      (iteTerm (eqBTerm tag oneTerm)
        (pairTerm oneTerm (pairTerm i1 (pairTerm x1 y1)))
        (pairTerm twoTerm pay))).toFunc
  sound ρ z hz := by
    have hz' := ((cplsToLI C).toSearchProblem_isSolution_iff ρ z).mp hz
    rw [C.toSearchProblem_isSolution_iff, evalPV1Pure_toFunc]
    have hboard : ∀ i x y : Nat,
        ((cplsToLI C).toAbstract ρ).board i x y = !(C.evalHasColor ρ i x y) := fun i x y => by
      dsimp only [PV1LIInstance.toAbstract, cplsToLI, PV1CPLSInstance.evalHasColor]
      simp only [evalTermPure_notBTerm, evalTermPure_eqBTerm, evalTermPure_oneTerm]
      by_cases h : evalTermPure (consEnv y (consEnv x (consEnv i ρ))) C.colorPred = 1
      · simp [h]
      · simp [h]
    have hinitX : ((cplsToLI C).toAbstract ρ).initX = 0 := by
      simp [PV1LIInstance.toAbstract, PV1LIInstance.initX, cplsToLI]
    have hstepX : ∀ i x, ((cplsToLI C).toAbstract ρ).stepX i x = C.evalStep ρ i x := fun _ _ => rfl
    have hstepY : ∀ i x y, y ≤ evalTermPure ρ C.cBound →
        ((cplsToLI C).toAbstract ρ).stepY i x y = y := fun i x y hy => by
      simp only [PV1LIInstance.toAbstract, PV1LIInstance.stepY, cplsToLI, evalTermPure_minTerm,
        evalTermPure_var, consEnv_zero, evalTermPure_weaken]
      exact Nat.min_eq_left hy
    have htermY : ∀ x, ((cplsToLI C).toAbstract ρ).termY x = C.evalBotCol ρ x := fun _ => rfl
    rcases hz'.2 with ⟨ht0, hy, h0⟩ | ⟨ht1, hi, hx, hy, hprev, hnext⟩ | ⟨ht2, hx, hterm⟩
    · rw [hboard, hinitX] at h0
      have hcol : C.evalHasColor ρ 0 0 (sndNat z) = true := by
        cases hc : C.evalHasColor ρ 0 0 (sndNat z) with
        | true => rfl
        | false => rw [hc] at h0; cases h0
      let hsol : CPLSSolution (C.toAbstract ρ) := .rootColored (sndNat z) hy hcol
      have hsp := C.encodeSolution_spec ρ hsol
      have hout : evalTermPure (consEnv z ρ)
          (iteTerm (eqBTerm (fstTerm (.var 0)) zeroTerm)
            (pairTerm zeroTerm (sndTerm (.var 0)))
            (iteTerm (eqBTerm (fstTerm (.var 0)) oneTerm)
              (pairTerm oneTerm (pairTerm (fstTerm (sndTerm (.var 0)))
                (pairTerm (fstTerm (sndTerm (sndTerm (.var 0))))
                  (sndTerm (sndTerm (sndTerm (.var 0)))))))
              (pairTerm twoTerm (sndTerm (.var 0))))) = C.encodeSolution ρ hsol := by
        simp [ht0, PV1CPLSInstance.encodeSolution, hsol]
      rw [hout]; exact hsp
    · let i := fstNat (sndNat z)
      let x := fstNat (sndNat (sndNat z))
      let y := sndNat (sndNat (sndNat z))
      rw [hboard, hstepY i x y hy] at hprev
      rw [hboard, hstepX i x] at hnext
      have hcurF : C.evalHasColor ρ i x y = false := by
        cases hc : C.evalHasColor ρ i x y with
        | false => rfl
        | true => rw [hc] at hprev; cases hprev
      have hnxT : C.evalHasColor ρ (i + 1) (C.evalStep ρ i x) y = true := by
        cases hc : C.evalHasColor ρ (i + 1) (C.evalStep ρ i x) y with
        | true => rfl
        | false => rw [hc] at hnext; cases hnext
      let hsol : CPLSSolution (C.toAbstract ρ) := .colorDrop i x y hi hx hy hnxT hcurF
      have hsp := C.encodeSolution_spec ρ hsol
      have hout : evalTermPure (consEnv z ρ)
          (iteTerm (eqBTerm (fstTerm (.var 0)) zeroTerm)
            (pairTerm zeroTerm (sndTerm (.var 0)))
            (iteTerm (eqBTerm (fstTerm (.var 0)) oneTerm)
              (pairTerm oneTerm (pairTerm (fstTerm (sndTerm (.var 0)))
                (pairTerm (fstTerm (sndTerm (sndTerm (.var 0))))
                  (sndTerm (sndTerm (sndTerm (.var 0)))))))
              (pairTerm twoTerm (sndTerm (.var 0))))) = C.encodeSolution ρ hsol := by
        simp [ht1, PV1CPLSInstance.encodeSolution, hsol, i, x, y]
      rw [hout]; exact hsp
    · have haEq : ((cplsToLI C).toAbstract ρ).a = evalTermPure ρ C.aBound := rfl
      rw [hboard, htermY, haEq] at hterm
      have hbotF : C.evalHasColor ρ (evalTermPure ρ C.aBound) (sndNat z)
          (C.evalBotCol ρ (sndNat z)) = false := by
        cases hc : C.evalHasColor ρ (evalTermPure ρ C.aBound) (sndNat z)
            (C.evalBotCol ρ (sndNat z)) with
        | false => rfl
        | true => rw [hc] at hterm; cases hterm
      let hsol : CPLSSolution (C.toAbstract ρ) := .bottomUncolored (sndNat z) hx hbotF
      have hsp := C.encodeSolution_spec ρ hsol
      have hout : evalTermPure (consEnv z ρ)
          (iteTerm (eqBTerm (fstTerm (.var 0)) zeroTerm)
            (pairTerm zeroTerm (sndTerm (.var 0)))
            (iteTerm (eqBTerm (fstTerm (.var 0)) oneTerm)
              (pairTerm oneTerm (pairTerm (fstTerm (sndTerm (.var 0)))
                (pairTerm (fstTerm (sndTerm (sndTerm (.var 0))))
                  (sndTerm (sndTerm (sndTerm (.var 0)))))))
              (pairTerm twoTerm (sndTerm (.var 0))))) = C.encodeSolution ρ hsol := by
        simp [ht2, PV1CPLSInstance.encodeSolution, hsol]
      rw [hout]; exact hsp

/-- Convert a 2-dimensional `PV1LIInstance ctx` into a 2-turn `PV1GIKInstance 2 ctx`. -/
def liToGI2 {ctx : Nat} (I : PV1LIInstance ctx) : PV1GIKInstance 2 ctx where
  aBound := I.aBound
  bBound := maxTerm I.bBound I.cBound
  payoffPred :=
    let p2 : Fin ctx → PV1Term false (ctx + 2) := fun j => .var j.succ.succ
    let x := fstTerm (.var 0)
    let y := fstTerm (sndTerm (.var 0))
    let bT := (I.bBound.rename Fin.succ).rename Fin.succ
    let cT := (I.cBound.rename Fin.succ).rename Fin.succ
    andBTerm (leBTerm x bT)
      (orBTerm (ltBTerm cT y)
        (eqBTerm (substCtx3 p2 (.var 1) x y I.boardPred) oneTerm))
  rootWhiteRaw r := if r.val = 0 then I.initX.rename Fin.succ else zeroTerm
  stepRedRaw r :=
    let p2 : Fin ctx → PV1Term false (ctx + 2) := fun j => .var j.succ.succ
    let x := minTerm (fstTerm (.var 0)) ((I.bBound.rename Fin.succ).rename Fin.succ)
    let y := minTerm (fstTerm (sndTerm (.var 0))) ((I.cBound.rename Fin.succ).rename Fin.succ)
    if r.val = 0 then substCtx2 p2 (.var 1) x I.stepX
    else substCtx3 p2 (.var 1) x y I.stepY
  termBlackRaw _ :=
    let p1 : Fin ctx → PV1Term false (ctx + 1) := fun j => .var j.succ
    let x := minTerm (fstTerm (.var 0)) (I.bBound.rename Fin.succ)
    substCtx1 p1 x I.termY

/-- Convert a 2-turn `PV1GIKInstance 2 ctx` into a 2-dimensional `PV1LIInstance ctx`. -/
def gi2ToLI {ctx : Nat} (G : PV1GIKInstance 2 ctx) : PV1LIInstance ctx where
  aBound := G.aBound
  bBound := G.bBound
  cBound := G.bBound
  initXRaw :=
    substCtx1 (fun j => .var j) (pairTerm zeroTerm (pairTerm zeroTerm zeroTerm)) (G.rootWhite 0)
  stepXRaw :=
    let p2 : Fin ctx → PV1Term false (ctx + 2) := fun j => .var j.succ.succ
    substCtx2 p2 (.var 1) (pairTerm (.var 0) (pairTerm zeroTerm zeroTerm)) (G.stepRed 0)
  stepYRaw :=
    let p3 : Fin ctx → PV1Term false (ctx + 3) := fun j => .var j.succ.succ.succ
    substCtx2 p3 (.var 2) (pairTerm (.var 1) (pairTerm (.var 0) zeroTerm)) (G.stepRed 1)
  termYRaw :=
    let p1 : Fin ctx → PV1Term false (ctx + 1) := fun j => .var j.succ
    substCtx1 p1 (pairTerm (.var 0) (pairTerm zeroTerm zeroTerm)) (G.termBlack 1)
  boardPred :=
    let p3 : Fin ctx → PV1Term false (ctx + 3) := fun j => .var j.succ.succ.succ
    substCtx2 p3 (.var 2) (pairTerm (.var 1) (pairTerm (.var 0) zeroTerm)) G.payoffPred

/-- **Syntactic Reduction `LI ≤_m GI_2` (`li_reduces_to_gi2`):**
Every 2-dimensional `PV1LIInstance` many-one reduces to `liToGI2 I`. -/
def li_reduces_to_gi2 {ctx : Nat} (I : PV1LIInstance ctx) :
    ManyOneReduces I.toSearchProblem (liToGI2 I).toSearchProblem where
  instMap i := .proj i
  witMap :=
    let tag := fstTerm (.var 0)
    let pay := sndTerm (.var 0)
    let y0 := fstTerm (sndTerm pay)
    let i1 := fstTerm pay
    let m1 := sndTerm pay
    let x1 := fstTerm m1
    let y1 := fstTerm (sndTerm m1)
    let x2 := fstTerm pay
    (iteTerm (eqBTerm tag zeroTerm)
      (pairTerm zeroTerm y0)
      (iteTerm (eqBTerm tag oneTerm)
        (pairTerm oneTerm (pairTerm i1 (pairTerm x1 y1)))
        (pairTerm twoTerm x2))).toFunc
  sound ρ z hz := by
    have hz' := ((liToGI2 I).toSearchProblem_isSolution_iff ρ z).mp hz
    rw [I.toSearchProblem_isSolution_iff, evalPV1Pure_toFunc]
    let A := I.toAbstract ρ
    have hpay2 : ∀ (i : Nat) (u : Fin 2 → Nat),
        ((liToGI2 I).toAbstract ρ).payoff i u = true ↔
          u 0 ≤ A.b ∧ (A.c < u 1 ∨ A.board i (u 0) (u 1) = true) := by
      intro i u
      dsimp only [PV1GIKInstance.toAbstract, liToGI2, A, PV1LIInstance.toAbstract]
      have hu0 : fstNat (packMoves u) = u 0 := by simp [packMoves]
      have hu1 : fstNat (sndNat (packMoves u)) = u 1 := by simp [packMoves]
      simp only [decide_eq_true_eq, evalTermPure_andBTerm, evalTermPure_orBTerm,
        evalTermPure_leBTerm, evalTermPure_ltBTerm, evalTermPure_eqBTerm, eval_substCtx3,
        evalTermPure_fstTerm, evalTermPure_sndTerm, evalTermPure_var, consEnv_zero, consEnv_succ,
        evalTermPure_oneTerm, evalTermPure_weaken, hu0, hu1]
      by_cases h1 : u 0 ≤ evalTermPure ρ I.bBound <;>
        by_cases h2 : evalTermPure ρ I.cBound < u 1 <;>
        by_cases h3 : evalTermPure (consEnv (u 1) (consEnv (u 0) (consEnv i ρ))) I.boardPred = 1 <;>
        simp [h1, h2, h3]
    have hmx : evalTermPure ρ (maxTerm I.bBound I.cBound) = max A.b A.c := by
      simp [evalTermPure, evalTerm_maxTerm, A, PV1LIInstance.toAbstract]
    rcases hz'.2 with ⟨ht0, _, hrf⟩ | ⟨ht1, hi, hmb, htop, hbot⟩ | ⟨ht2, _, htf⟩
    · let y := fstNat (sndNat (sndNat z))
      have hrp0 : (((liToGI2 I).toAbstract ρ).rootPlay (unpackMoves (sndNat z))) 0 = A.initX := by
        rw [GIKInstance.rootPlay, playStrategies_at]
        simp only [Fin.val_zero, Nat.zero_mod, ↓reduceIte, PV1GIKInstance.toAbstract,
          PV1GIKInstance.rootWhite, liToGI2, evalTermPure_minTerm, evalTermPure_weaken, hmx]
        exact Nat.min_eq_left (Nat.le_trans A.initX_le (Nat.le_max_left A.b A.c))
      have hrp1 : (((liToGI2 I).toAbstract ρ).rootPlay (unpackMoves (sndNat z))) 1 = y := by
        rw [GIKInstance.rootPlay, playStrategies_at]
        simp only [Fin.val_one, Nat.one_mod, Nat.one_ne_zero, ↓reduceIte]; rfl
      have hnot := mt (hpay2 0 _).mpr (by rw [hrf]; decide)
      rw [hrp0, hrp1] at hnot
      have hyLe : y ≤ A.c := by by_contra hgt; exact hnot ⟨A.initX_le, Or.inl (by omega)⟩
      have hboardF : A.board 0 A.initX y = false := by
        cases hb : A.board 0 A.initX y with
        | false => rfl
        | true => exact False.elim (hnot ⟨A.initX_le, Or.inr hb⟩)
      let hsol : LISolution A := .initFail y hyLe hboardF
      have hsp := I.encodeSolution_spec ρ hsol
      have hout : evalTermPure (consEnv z ρ)
          (iteTerm (eqBTerm (fstTerm (.var 0)) zeroTerm)
            (pairTerm zeroTerm (fstTerm (sndTerm (sndTerm (.var 0)))))
            (iteTerm (eqBTerm (fstTerm (.var 0)) oneTerm)
              (pairTerm oneTerm (pairTerm (fstTerm (sndTerm (.var 0)))
                (pairTerm (fstTerm (sndTerm (sndTerm (.var 0))))
                  (fstTerm (sndTerm (sndTerm (sndTerm (.var 0))))))))
              (pairTerm twoTerm (fstTerm (sndTerm (.var 0)))))) = I.encodeSolution ρ hsol := by
        simp [ht0, PV1LIInstance.encodeSolution, hsol, y]
      rw [hout]; exact hsp
    · let i := fstNat (sndNat z)
      let m := sndNat (sndNat z)
      let x := fstNat m
      let y := fstNat (sndNat m)
      have htop0 : (((liToGI2 I).toAbstract ρ).topPlay i (unpackMoves m)) 0 = x := rfl
      obtain ⟨hxLe, _⟩ := (hpay2 i _).mp htop
      rw [htop0] at hxLe
      have hbot0 : (((liToGI2 I).toAbstract ρ).botPlay i (unpackMoves m)) 0 = A.stepX i x := by
        dsimp only [GIKInstance.botPlay, Fin.val_zero, Nat.zero_mod, ↓reduceIte,
          PV1GIKInstance.toAbstract, PV1GIKInstance.stepRed, liToGI2]
        simp only [↓reduceIte, evalTermPure_minTerm, eval_substCtx2, evalTermPure_fstTerm,
          evalTermPure_var, consEnv_zero, consEnv_succ, evalTermPure_weaken, hmx]
        have hm0 : fstNat (packMoves (prefixMask (0 + 1) (unpackMoves (k := 2) m))) = x := by
          simp only [packMoves, prefixMask, Fin.val_zero, ↓reduceIte, fstNat_pairNat]; rfl
        have hxMin : x.min (evalTermPure ρ I.bBound) = x := Nat.min_eq_left hxLe
        rw [hm0, hxMin]
        exact Nat.min_eq_left (Nat.le_trans (A.stepX_le i x hxLe) (Nat.le_max_left A.b A.c))
      have hbot1 : (((liToGI2 I).toAbstract ρ).botPlay i (unpackMoves m)) 1 = y := rfl
      have hnot := mt (hpay2 (i + 1) _).mpr (by rw [hbot]; decide)
      rw [hbot0, hbot1] at hnot
      have hyLe : y ≤ A.c := by
        by_contra hgt; exact hnot ⟨A.stepX_le i x hxLe, Or.inl (by omega)⟩
      have hnextF : A.board (i + 1) (A.stepX i x) y = false := by
        cases hb : A.board (i + 1) (A.stepX i x) y with
        | false => rfl
        | true => exact False.elim (hnot ⟨A.stepX_le i x hxLe, Or.inr hb⟩)
      have htop1 : (((liToGI2 I).toAbstract ρ).topPlay i (unpackMoves m)) 1 = A.stepY i x y := by
        dsimp only [GIKInstance.topPlay, Fin.val_one, Nat.one_mod, Nat.one_ne_zero, ↓reduceIte,
          PV1GIKInstance.toAbstract, PV1GIKInstance.stepRed, liToGI2]
        simp only [Nat.one_ne_zero, ↓reduceIte, evalTermPure_minTerm, eval_substCtx3,
          evalTermPure_fstTerm, evalTermPure_sndTerm, evalTermPure_var, consEnv_zero, consEnv_succ,
          evalTermPure_weaken, hmx]
        have hm0 : fstNat (packMoves (prefixMask (1 + 1) (unpackMoves (k := 2) m))) = x := by
          simp only [packMoves, prefixMask, Fin.val_zero, ↓reduceIte, fstNat_pairNat]; rfl
        have hm1 : fstNat (sndNat (packMoves (prefixMask (1 + 1) (unpackMoves (k := 2) m)))) = y := by
          simp only [packMoves, prefixMask, Fin.val_zero, Fin.val_succ, ↓reduceIte,
            fstNat_pairNat, sndNat_pairNat]; rfl
        have hxMin : x.min (evalTermPure ρ I.bBound) = x := Nat.min_eq_left hxLe
        have hyMin : y.min (evalTermPure ρ I.cBound) = y := Nat.min_eq_left hyLe
        rw [hm0, hm1, hxMin, hyMin]
        exact Nat.min_eq_left (Nat.le_trans (A.stepY_le i x y hxLe hyLe) (Nat.le_max_right A.b A.c))
      obtain ⟨_, htopCol⟩ := (hpay2 i _).mp htop
      rw [htop0, htop1] at htopCol
      have hprevT : A.board i x (A.stepY i x y) = true := by
        rcases htopCol with hgt | ht
        · have hsyLe := A.stepY_le i x y hxLe hyLe; omega
        · exact ht
      let hsol : LISolution A := .stepFail i x y hi hxLe hyLe hprevT hnextF
      have hsp := I.encodeSolution_spec ρ hsol
      have hout : evalTermPure (consEnv z ρ)
          (iteTerm (eqBTerm (fstTerm (.var 0)) zeroTerm)
            (pairTerm zeroTerm (fstTerm (sndTerm (sndTerm (.var 0)))))
            (iteTerm (eqBTerm (fstTerm (.var 0)) oneTerm)
              (pairTerm oneTerm (pairTerm (fstTerm (sndTerm (.var 0)))
                (pairTerm (fstTerm (sndTerm (sndTerm (.var 0))))
                  (fstTerm (sndTerm (sndTerm (sndTerm (.var 0))))))))
              (pairTerm twoTerm (fstTerm (sndTerm (.var 0)))))) = I.encodeSolution ρ hsol := by
        simp [ht1, PV1LIInstance.encodeSolution, hsol, i, m, x, y]
      rw [hout]; exact hsp
    · let x := fstNat (sndNat z)
      let tp := ((liToGI2 I).toAbstract ρ).termPlay (unpackMoves (sndNat z))
      have htp0 : tp 0 = x := by
        dsimp only [tp]; rw [GIKInstance.termPlay, playStrategies_at]
        simp only [Fin.val_zero, Nat.zero_mod, ↓reduceIte]; rfl
      obtain ⟨hxLe, _⟩ := (hpay2 A.a tp).mp htf
      rw [htp0] at hxLe
      have htp1 : tp 1 = A.termY x := by
        have hm0 : fstNat (packMoves (prefixMask 1 tp)) = x := by
          simp only [packMoves, prefixMask, Fin.val_zero, ↓reduceIte, fstNat_pairNat]
          exact htp0
        have hstep1 : tp 1 = ((liToGI2 I).toAbstract ρ).termBlack 1 (prefixMask 1 tp) := by
          dsimp only [tp]; rw [GIKInstance.termPlay, playStrategies_at]
          simp only [Fin.val_one, Nat.one_mod, Nat.one_ne_zero, ↓reduceIte]
        rw [hstep1]
        dsimp only [PV1GIKInstance.toAbstract, PV1GIKInstance.termBlack, liToGI2]
        simp only [evalTermPure_minTerm, eval_substCtx1, evalTermPure_fstTerm, evalTermPure_var,
          consEnv_zero, evalTermPure_weaken, hmx, hm0]
        have hxMin : x.min (evalTermPure ρ I.bBound) = x := Nat.min_eq_left hxLe
        rw [hxMin]
        exact Nat.min_eq_left (Nat.le_trans (A.termY_le x hxLe) (Nat.le_max_right A.b A.c))
      obtain ⟨_, htermDisj⟩ := (hpay2 A.a tp).mp htf
      rw [htp0, htp1] at htermDisj
      have htermT : A.board A.a x (A.termY x) = true := by
        rcases htermDisj with hgt | ht
        · have htyLe := A.termY_le x hxLe; omega
        · exact ht
      let hsol : LISolution A := .termFail x hxLe htermT
      have hsp := I.encodeSolution_spec ρ hsol
      have hout : evalTermPure (consEnv z ρ)
          (iteTerm (eqBTerm (fstTerm (.var 0)) zeroTerm)
            (pairTerm zeroTerm (fstTerm (sndTerm (sndTerm (.var 0)))))
            (iteTerm (eqBTerm (fstTerm (.var 0)) oneTerm)
              (pairTerm oneTerm (pairTerm (fstTerm (sndTerm (.var 0)))
                (pairTerm (fstTerm (sndTerm (sndTerm (.var 0))))
                  (fstTerm (sndTerm (sndTerm (sndTerm (.var 0))))))))
              (pairTerm twoTerm (fstTerm (sndTerm (.var 0)))))) = I.encodeSolution ρ hsol := by
        simp [ht2, PV1LIInstance.encodeSolution, hsol, x]
      rw [hout]; exact hsp

/-- **Syntactic Reduction `GI_2 ≤_m LI` (`gi2_reduces_to_li`):**
Every 2-turn `PV1GIKInstance 2 ctx` many-one reduces to `gi2ToLI G`. -/
def gi2_reduces_to_li {ctx : Nat} (G : PV1GIKInstance 2 ctx) :
    ManyOneReduces G.toSearchProblem (gi2ToLI G).toSearchProblem where
  instMap i := .proj i
  witMap :=
    let tag := fstTerm (.var 0)
    let pay := sndTerm (.var 0)
    let i1 := fstTerm pay
    let x1 := fstTerm (sndTerm pay)
    let y1 := sndTerm (sndTerm pay)
    (iteTerm (eqBTerm tag zeroTerm)
      (pairTerm zeroTerm (pairTerm zeroTerm (pairTerm pay zeroTerm)))
      (iteTerm (eqBTerm tag oneTerm)
        (pairTerm oneTerm (pairTerm i1 (pairTerm x1 (pairTerm y1 zeroTerm))))
        (pairTerm twoTerm (pairTerm pay (pairTerm zeroTerm zeroTerm))))).toFunc
  sound ρ z hz := by
    have hz' := ((gi2ToLI G).toSearchProblem_isSolution_iff ρ z).mp hz
    rw [G.toSearchProblem_isSolution_iff, evalPV1Pure_toFunc]
    let A := G.toAbstract ρ
    have hpack2 : ∀ a b : Nat,
        packMoves (fun r : Fin 2 => if r.val = 0 then a else b) = pairNat a (pairNat b 0) :=
      fun _ _ => rfl
    have hboard : ∀ i x y : Nat,
        ((gi2ToLI G).toAbstract ρ).board i x y =
          A.payoff i (fun r : Fin 2 => if r.val = 0 then x else y) := fun i x y => by
      dsimp only [PV1LIInstance.toAbstract, gi2ToLI, A, PV1GIKInstance.toAbstract]
      rw [eval_substCtx2]
      simp only [evalTermPure_pairTerm, evalTermPure_var, consEnv_zero, consEnv_succ,
        evalTermPure_zeroTerm]
      rfl
    have hinitX : ((gi2ToLI G).toAbstract ρ).initX = A.rootWhite 0 (fun _ => 0) := by
      dsimp only [PV1LIInstance.toAbstract, PV1LIInstance.initX, gi2ToLI, A,
        PV1GIKInstance.toAbstract]
      rw [evalTermPure_minTerm, eval_substCtx1]
      simp only [evalTermPure_pairTerm, evalTermPure_zeroTerm, evalTermPure_var]
      have hle : A.rootWhite 0 (fun _ => 0) ≤ A.b := A.rootWhite_le 0 _
      exact Nat.min_eq_left hle
    have hstepX : ∀ i x : Nat,
        ((gi2ToLI G).toAbstract ρ).stepX i x =
          A.stepRed i 0 (fun r : Fin 2 => if r.val = 0 then x else 0) := fun i x => by
      dsimp only [PV1LIInstance.toAbstract, PV1LIInstance.stepX, gi2ToLI, A,
        PV1GIKInstance.toAbstract]
      rw [evalTermPure_minTerm, eval_substCtx2]
      simp only [evalTermPure_pairTerm, evalTermPure_var, consEnv_zero, consEnv_succ,
        evalTermPure_zeroTerm, evalTermPure_weaken]
      have hle : A.stepRed i 0 (fun r : Fin 2 => if r.val = 0 then x else 0) ≤ A.b :=
        A.stepRed_le i 0 _
      exact Nat.min_eq_left hle
    have hstepY : ∀ i x y : Nat,
        ((gi2ToLI G).toAbstract ρ).stepY i x y =
          A.stepRed i 1 (fun r : Fin 2 => if r.val = 0 then x else y) := fun i x y => by
      dsimp only [PV1LIInstance.toAbstract, PV1LIInstance.stepY, gi2ToLI, A,
        PV1GIKInstance.toAbstract]
      rw [evalTermPure_minTerm, eval_substCtx2]
      simp only [evalTermPure_pairTerm, evalTermPure_var, consEnv_zero, consEnv_succ,
        evalTermPure_zeroTerm, evalTermPure_weaken]
      have hle : A.stepRed i 1 (fun r : Fin 2 => if r.val = 0 then x else y) ≤ A.b :=
        A.stepRed_le i 1 _
      exact Nat.min_eq_left hle
    have htermY : ∀ x : Nat,
        ((gi2ToLI G).toAbstract ρ).termY x =
          A.termBlack 1 (fun r : Fin 2 => if r.val = 0 then x else 0) := fun x => by
      dsimp only [PV1LIInstance.toAbstract, PV1LIInstance.termY, gi2ToLI, A,
        PV1GIKInstance.toAbstract]
      rw [evalTermPure_minTerm, eval_substCtx1]
      simp only [evalTermPure_pairTerm, evalTermPure_var, consEnv_zero, evalTermPure_zeroTerm,
        evalTermPure_weaken]
      have hle : A.termBlack 1 (fun r : Fin 2 => if r.val = 0 then x else 0) ≤ A.b :=
        A.termBlack_le 1 _
      exact Nat.min_eq_left hle
    rcases hz'.2 with ⟨ht0, hy, h0⟩ | ⟨ht1, hi, hx, hy, hprev, hnext⟩ | ⟨ht2, hx, hterm⟩
    · let y := sndNat z
      let m : Fin 2 → Nat := fun r => if r.val = 0 then 0 else y
      have hmb : PlayBounded A.b m := fun r => by
        dsimp only [m]; split_ifs; exact Nat.zero_le _; exact hy
      have hrp : A.rootPlay m = (fun r : Fin 2 => if r.val = 0 then A.rootWhite 0 (fun _ => 0) else y) := by
        funext r
        rw [GIKInstance.rootPlay, playStrategies_at]
        cases r using Fin.cases with
        | zero =>
            simp only [Fin.val_zero, Nat.zero_mod, ↓reduceIte]
            have hpm0 : prefixMask 0 (playStrategies A.rootWhite (fun r _ => m r)) = (fun _ => 0) := by
              funext j; simp [prefixMask]
            rw [hpm0]
        | succ j =>
            have hj0 : j = 0 := Fin.ext (by omega); subst hj0
            simp [m]
      rw [hboard, hinitX, ← hrp] at h0
      let hsol : GIKSolution A := .rootFail m hmb h0
      have hsp := G.encodeSolution_spec ρ hsol
      have hpm : packMoves m = pairNat 0 (pairNat y 0) := hpack2 0 y
      have hout : evalTermPure (consEnv z ρ)
          (iteTerm (eqBTerm (fstTerm (.var 0)) zeroTerm)
            (pairTerm zeroTerm (pairTerm zeroTerm (pairTerm (sndTerm (.var 0)) zeroTerm)))
            (iteTerm (eqBTerm (fstTerm (.var 0)) oneTerm)
              (pairTerm oneTerm (pairTerm (fstTerm (sndTerm (.var 0)))
                (pairTerm (fstTerm (sndTerm (sndTerm (.var 0))))
                  (pairTerm (sndTerm (sndTerm (sndTerm (.var 0)))) zeroTerm))))
              (pairTerm twoTerm (pairTerm (sndTerm (.var 0)) (pairTerm zeroTerm zeroTerm))))) =
          G.encodeSolution ρ hsol := by
        simp [ht0, PV1GIKInstance.encodeSolution, hsol, hpm, y]
      rw [hout]; exact hsp
    · let i := fstNat (sndNat z)
      let x := fstNat (sndNat (sndNat z))
      let y := sndNat (sndNat (sndNat z))
      let m : Fin 2 → Nat := fun r => if r.val = 0 then x else y
      have hmb : PlayBounded A.b m := fun r => by
        dsimp only [m]; split_ifs; exact hx; exact hy
      have htp : A.topPlay i m =
          (fun r : Fin 2 => if r.val = 0 then x else A.stepRed i 1 m) := by
        funext r; dsimp only [GIKInstance.topPlay]
        cases r using Fin.cases with
        | zero => simp [m]
        | succ j =>
            have hj0 : j = 0 := Fin.ext (by omega); subst hj0
            simp only [Fin.val_succ, Fin.val_zero, Nat.one_mod, Nat.one_ne_zero, ↓reduceIte]
            have hpm2 : prefixMask 2 m = m := by
              funext q; dsimp only [prefixMask]
              have hq : q.val < 2 := q.isLt
              simp [hq]
            rw [hpm2]
            rfl
      have hbp : A.botPlay i m =
          (fun r : Fin 2 => if r.val = 0 then A.stepRed i 0 (fun q : Fin 2 => if q.val = 0 then x else 0) else y) := by
        funext r; dsimp only [GIKInstance.botPlay]
        cases r using Fin.cases with
        | zero =>
            simp only [Fin.val_zero, Nat.zero_mod, ↓reduceIte]
            have hpm1 : prefixMask 1 m = (fun q : Fin 2 => if q.val = 0 then x else 0) := by
              funext q; dsimp only [prefixMask, m]
              cases q using Fin.cases with
              | zero => simp
              | succ q1 => have hq0 : q1 = 0 := Fin.ext (by omega); subst hq0; simp
            rw [hpm1]
        | succ j =>
            have hj0 : j = 0 := Fin.ext (by omega); subst hj0
            simp [m]
      rw [hboard, hstepY] at hprev
      rw [hboard, hstepX] at hnext
      have hprev' : A.payoff i (A.topPlay i m) = true := by rw [htp]; exact hprev
      have hnext' : A.payoff (i + 1) (A.botPlay i m) = false := by rw [hbp]; exact hnext
      let hsol : GIKSolution A := .stepFail i m hi hmb hprev' hnext'
      have hsp := G.encodeSolution_spec ρ hsol
      have hpm : packMoves m = pairNat x (pairNat y 0) := hpack2 x y
      have hout : evalTermPure (consEnv z ρ)
          (iteTerm (eqBTerm (fstTerm (.var 0)) zeroTerm)
            (pairTerm zeroTerm (pairTerm zeroTerm (pairTerm (sndTerm (.var 0)) zeroTerm)))
            (iteTerm (eqBTerm (fstTerm (.var 0)) oneTerm)
              (pairTerm oneTerm (pairTerm (fstTerm (sndTerm (.var 0)))
                (pairTerm (fstTerm (sndTerm (sndTerm (.var 0))))
                  (pairTerm (sndTerm (sndTerm (sndTerm (.var 0)))) zeroTerm))))
              (pairTerm twoTerm (pairTerm (sndTerm (.var 0)) (pairTerm zeroTerm zeroTerm))))) =
          G.encodeSolution ρ hsol := by
        simp [ht1, PV1GIKInstance.encodeSolution, hsol, i, x, y, hpm]
      rw [hout]; exact hsp
    · let x := sndNat z
      let m : Fin 2 → Nat := fun r => if r.val = 0 then x else 0
      have hmb : PlayBounded A.b m := fun r => by
        dsimp only [m]; split_ifs; exact hx; exact Nat.zero_le _
      have htp : A.termPlay m =
          (fun r : Fin 2 => if r.val = 0 then x else A.termBlack 1 m) := by
        funext r; rw [GIKInstance.termPlay, playStrategies_at]
        cases r using Fin.cases with
        | zero => simp [m]
        | succ j =>
            have hj0 : j = 0 := Fin.ext (by omega); subst hj0
            simp only [Fin.val_succ, Fin.val_zero, Nat.one_mod, Nat.one_ne_zero, ↓reduceIte]
            have hpm1 : prefixMask 1 (playStrategies (fun r _ => m r) A.termBlack) = m := by
              funext q; dsimp only [prefixMask, m]
              cases q using Fin.cases with
              | zero =>
                  simp only [Fin.val_zero, Nat.zero_lt_one, ↓reduceIte]
                  rw [playStrategies_at]; simp [m]
              | succ q1 =>
                  have hq0 : q1 = 0 := Fin.ext (by omega); subst hq0
                  simp
            rw [hpm1]
            rfl
      rw [hboard, htermY] at hterm
      have hterm' : A.payoff A.a (A.termPlay m) = true := by rw [htp]; exact hterm
      let hsol : GIKSolution A := .termFail m hmb hterm'
      have hsp := G.encodeSolution_spec ρ hsol
      have hpm : packMoves m = pairNat x (pairNat 0 0) := hpack2 x 0
      have hout : evalTermPure (consEnv z ρ)
          (iteTerm (eqBTerm (fstTerm (.var 0)) zeroTerm)
            (pairTerm zeroTerm (pairTerm zeroTerm (pairTerm (sndTerm (.var 0)) zeroTerm)))
            (iteTerm (eqBTerm (fstTerm (.var 0)) oneTerm)
              (pairTerm oneTerm (pairTerm (fstTerm (sndTerm (.var 0)))
                (pairTerm (fstTerm (sndTerm (sndTerm (.var 0))))
                  (pairTerm (sndTerm (sndTerm (sndTerm (.var 0)))) zeroTerm))))
              (pairTerm twoTerm (pairTerm (sndTerm (.var 0)) (pairTerm zeroTerm zeroTerm))))) =
          G.encodeSolution ρ hsol := by
        simp [ht2, PV1GIKInstance.encodeSolution, hsol, x, hpm]
      rw [hout]; exact hsp

/-- **Exact Bidirectional Equivalence `LI ≡_m GI_2` (`li_equiv_gi2`):**
General 2-dimensional Local Improvement (`PV1LIInstance`) and 2-turn Game Induction
(`PV1GIKInstance 2`) are mutually polynomial-time many-one reducible. -/
theorem li_equiv_gi2 {ctx : Nat} :
    (∀ I : PV1LIInstance ctx,
      Nonempty (ManyOneReduces I.toSearchProblem (liToGI2 I).toSearchProblem)) ∧
    (∀ G : PV1GIKInstance 2 ctx,
      Nonempty (ManyOneReduces G.toSearchProblem (gi2ToLI G).toSearchProblem)) :=
  ⟨fun I => ⟨li_reduces_to_gi2 I⟩, fun G => ⟨gi2_reduces_to_li G⟩⟩

/-- **Syntactic Reduction `PLI ≤_m LI` (`pli_reduces_to_li`):**
Every `PV1PLIInstance` many-one reduces to its specialized `PV1LIInstance` slice. -/
def pli_reduces_to_li {ctx : Nat} (I : PV1PLIInstance ctx) :
    ManyOneReduces I.toSearchProblem I.selectedSlice.toSearchProblem where
  instMap i := .proj i
  witMap := (pairTerm (I.paramSel.rename Fin.succ) (.var 0)).toFunc
  sound ρ z hz := by
    have hz' := (I.selectedSlice.toSearchProblem_isSolution_iff ρ z).mp hz
    rw [I.toSearchProblem_isSolution_iff, evalPV1Pure_toFunc]
    simp only [evalTermPure_pairTerm, evalTermPure_weaken, evalTermPure_var, consEnv_zero,
      fstNat_pairNat, sndNat_pairNat]
    have hpLe : evalTermPure ρ I.paramSel ≤ evalTermPure ρ I.pBound := by
      simp only [PV1PLIInstance.paramSel, evalTermPure_minTerm]; exact Nat.min_le_right _ _
    exact ⟨pairNat_le_eval_pairBoundTerm defaultOracleFamily ρ _ _ hpLe hz'.1, trivial, hz'.2⟩

/-- Embed any `PV1LIInstance ctx` into a trivial (`pBound = 0`) `PV1PLIInstance ctx`. -/
def liToPLI {ctx : Nat} (I : PV1LIInstance ctx) : PV1PLIInstance ctx where
  pBound := zeroTerm
  paramSelRaw := zeroTerm
  family :=
    { aBound := I.aBound.rename Fin.succ
      bBound := I.bBound.rename Fin.succ
      cBound := I.cBound.rename Fin.succ
      initXRaw := I.initXRaw.rename Fin.succ
      stepXRaw := I.stepXRaw.subst (Fin.cases (.var 0) (Fin.cases (.var 1) (fun j => .var j.succ.succ.succ)))
      stepYRaw := I.stepYRaw.subst (Fin.cases (.var 0) (Fin.cases (.var 1) (Fin.cases (.var 2)
        (fun j => .var j.succ.succ.succ.succ))))
      termYRaw := I.termYRaw.subst (Fin.cases (.var 0) (fun j => .var j.succ.succ))
      boardPred := I.boardPred.subst (Fin.cases (.var 0) (Fin.cases (.var 1) (Fin.cases (.var 2)
        (fun j => .var j.succ.succ.succ.succ)))) }

/-- **Syntactic Reduction `LI ≤_m PLI` (`li_reduces_to_pli`):**
Every `PV1LIInstance` many-one reduces directly to `liToPLI I`. -/
def li_reduces_to_pli {ctx : Nat} (I : PV1LIInstance ctx) :
    ManyOneReduces I.toSearchProblem (liToPLI I).toSearchProblem where
  instMap i := .proj i
  witMap :=
    let s := sndTerm (.var 0)
    let tag := fstTerm s
    let pay := sndTerm s
    let i1 := fstTerm pay
    let x1 := fstTerm (sndTerm pay)
    let y1 := sndTerm (sndTerm pay)
    (iteTerm (eqBTerm tag zeroTerm)
      (pairTerm zeroTerm pay)
      (iteTerm (eqBTerm tag oneTerm)
        (pairTerm oneTerm (pairTerm i1 (pairTerm x1 y1)))
        (pairTerm twoTerm pay))).toFunc
  sound ρ z hz := by
    have hz' := ((liToPLI I).toSearchProblem_isSolution_iff ρ z).mp hz
    have hAbs : (liToPLI I).selectedSlice.toAbstract ρ = I.toAbstract ρ := by
      rw [(liToPLI I).selectedSlice_toAbstract ρ]
      generalize hp : evalTermPure ρ (liToPLI I).paramSel = p
      dsimp only [liToPLI, PV1LIInstance.toAbstract, PV1LIInstance.initX, PV1LIInstance.stepX,
        PV1LIInstance.stepY, PV1LIInstance.termY]
      have h1 : ∀ (x : Nat) (t : PV1Term false (ctx + 1)),
          evalTermPure (consEnv x (consEnv p ρ))
            (t.subst (Fin.cases (.var 0) (fun j => .var j.succ.succ))) =
          evalTermPure (consEnv x ρ) t := fun x t => by
        rw [evalTermPure_subst]; congr 1; funext j; cases j using Fin.cases <;> rfl
      have h2 : ∀ (i x : Nat) (t : PV1Term false (ctx + 2)),
          evalTermPure (consEnv x (consEnv i (consEnv p ρ)))
            (t.subst (Fin.cases (.var 0) (Fin.cases (.var 1) (fun j => .var j.succ.succ.succ)))) =
          evalTermPure (consEnv x (consEnv i ρ)) t := fun i x t => by
        rw [evalTermPure_subst]; congr 1; funext j
        cases j using Fin.cases with
        | zero => rfl
        | succ j1 => cases j1 using Fin.cases <;> rfl
      have h3 : ∀ (i x y : Nat) (t : PV1Term false (ctx + 3)),
          evalTermPure (consEnv y (consEnv x (consEnv i (consEnv p ρ))))
            (t.subst (Fin.cases (.var 0) (Fin.cases (.var 1) (Fin.cases (.var 2)
              (fun j => .var j.succ.succ.succ.succ))))) =
          evalTermPure (consEnv y (consEnv x (consEnv i ρ))) t := fun i x y t => by
        rw [evalTermPure_subst]; congr 1; funext j
        cases j using Fin.cases with
        | zero => rfl
        | succ j1 =>
            cases j1 using Fin.cases with
            | zero => rfl
            | succ j2 => cases j2 using Fin.cases <;> rfl
      congr 1
      · exact evalTermPure_weaken p ρ I.aBound
      · exact evalTermPure_weaken p ρ I.bBound
      · exact evalTermPure_weaken p ρ I.cBound
      · simp only [evalTermPure_minTerm, evalTermPure_weaken]
      · funext i x; rw [evalTermPure_minTerm, evalTermPure_minTerm, h2]; simp only [evalTermPure_weaken]
      · funext i x y; rw [evalTermPure_minTerm, evalTermPure_minTerm, h3]; simp only [evalTermPure_weaken]
      · funext x; rw [evalTermPure_minTerm, evalTermPure_minTerm, h1]; simp only [evalTermPure_weaken]
      · funext i x y; simp only [h3]
    have hsol : I.IsSolution ρ (sndNat z) := by
      have hs := hz'.2.2
      dsimp only [PV1LIInstance.IsSolution] at hs ⊢
      rw [hAbs] at hs
      exact hs
    rw [I.toSearchProblem_isSolution_iff, evalPV1Pure_toFunc]
    rcases hsol with ⟨ht0, hy, h0⟩ | ⟨ht1, hi, hx, hy, hprev, hnext⟩ | ⟨ht2, hx, hterm⟩
    · let hli : LISolution (I.toAbstract ρ) := .initFail (sndNat (sndNat z)) hy h0
      have hsp := I.encodeSolution_spec ρ hli
      have hout : evalTermPure (consEnv z ρ)
          (iteTerm (eqBTerm (fstTerm (sndTerm (.var 0))) zeroTerm)
            (pairTerm zeroTerm (sndTerm (sndTerm (.var 0))))
            (iteTerm (eqBTerm (fstTerm (sndTerm (.var 0))) oneTerm)
              (pairTerm oneTerm (pairTerm (fstTerm (sndTerm (sndTerm (.var 0))))
                (pairTerm (fstTerm (sndTerm (sndTerm (sndTerm (.var 0)))))
                  (sndTerm (sndTerm (sndTerm (sndTerm (.var 0))))))))
              (pairTerm twoTerm (sndTerm (sndTerm (.var 0)))))) = I.encodeSolution ρ hli := by
        simp [ht0, PV1LIInstance.encodeSolution, hli]
      rw [hout]; exact hsp
    · let hli : LISolution (I.toAbstract ρ) :=
        .stepFail (fstNat (sndNat (sndNat z))) (fstNat (sndNat (sndNat (sndNat z))))
          (sndNat (sndNat (sndNat (sndNat z)))) hi hx hy hprev hnext
      have hsp := I.encodeSolution_spec ρ hli
      have hout : evalTermPure (consEnv z ρ)
          (iteTerm (eqBTerm (fstTerm (sndTerm (.var 0))) zeroTerm)
            (pairTerm zeroTerm (sndTerm (sndTerm (.var 0))))
            (iteTerm (eqBTerm (fstTerm (sndTerm (.var 0))) oneTerm)
              (pairTerm oneTerm (pairTerm (fstTerm (sndTerm (sndTerm (.var 0))))
                (pairTerm (fstTerm (sndTerm (sndTerm (sndTerm (.var 0)))))
                  (sndTerm (sndTerm (sndTerm (sndTerm (.var 0))))))))
              (pairTerm twoTerm (sndTerm (sndTerm (.var 0)))))) = I.encodeSolution ρ hli := by
        simp [ht1, PV1LIInstance.encodeSolution, hli]
      rw [hout]; exact hsp
    · let hli : LISolution (I.toAbstract ρ) := .termFail (sndNat (sndNat z)) hx hterm
      have hsp := I.encodeSolution_spec ρ hli
      have hout : evalTermPure (consEnv z ρ)
          (iteTerm (eqBTerm (fstTerm (sndTerm (.var 0))) zeroTerm)
            (pairTerm zeroTerm (sndTerm (sndTerm (.var 0))))
            (iteTerm (eqBTerm (fstTerm (sndTerm (.var 0))) oneTerm)
              (pairTerm oneTerm (pairTerm (fstTerm (sndTerm (sndTerm (.var 0))))
                (pairTerm (fstTerm (sndTerm (sndTerm (sndTerm (.var 0)))))
                  (sndTerm (sndTerm (sndTerm (sndTerm (.var 0))))))))
              (pairTerm twoTerm (sndTerm (sndTerm (.var 0)))))) = I.encodeSolution ρ hli := by
        simp [ht2, PV1LIInstance.encodeSolution, hli]
      rw [hout]; exact hsp

/-- **Exact Bidirectional Equivalence `LI_k ≡_m GI_k` (`liK_equiv_giK`):**
For every dimension `k`, `PV1LIKInstance k` and `PV1GIKInstance k` are mutually many-one reducible. -/
theorem liK_equiv_giK (k : Nat) {ctx : Nat} :
    (∀ I : PV1LIKInstance k ctx,
      Nonempty (ManyOneReduces I.toSearchProblem I.toPV1GIK.toSearchProblem)) ∧
    (∀ G : PV1GIKInstance k ctx,
      Nonempty (ManyOneReduces G.toSearchProblem (pv1GIKToLIK G).toSearchProblem)) :=
  ⟨fun I => ⟨ManyOneReduces.refl I.toSearchProblem⟩,
   fun G => ⟨ManyOneReduces.refl G.toSearchProblem⟩⟩

/-- **Monotonicity of the `k`-Dimensional Local Improvement Hierarchy (`liK_reduces_to_succ`):**
For every `k`, `LI_k ≤_m LI_{k+1}`. -/
def liK_reduces_to_succ {k ctx : Nat} (I : PV1LIKInstance k ctx) :
    ManyOneReduces I.toSearchProblem I.liftSucc.toSearchProblem :=
  giK_reduces_to_succ I.toPV1GIK

/-- **Level-1 Equivalence `LI_1 ≡_m LLI ≡_m PLS` (`li1_equiv_lli`):**
`PV1LIKInstance 1` and `PV1LLIInstance` are mutually many-one reducible (via `PLS` / `GI_1`). -/
theorem li1_equiv_lli {ctx : Nat} :
    (∀ I : PV1LIKInstance 1 ctx,
      ∃ J : PV1LLIInstance ctx, Nonempty (ManyOneReduces I.toSearchProblem J.toSearchProblem)) ∧
    (∀ J : PV1LLIInstance ctx,
      ∃ I : PV1LIKInstance 1 ctx, Nonempty (ManyOneReduces J.toSearchProblem I.toSearchProblem)) :=
  ⟨fun I =>
      let r1 := (gi1_manyOneEquiv_pls (ctx := ctx)).1 I.toPV1GIK
      let r2 := pls_reduces_to_lli (gi1ToPLS I.toPV1GIK)
      ⟨lminToLLI (plsToLMin (gi1ToPLS I.toPV1GIK)), ⟨r1.trans r2⟩⟩,
   fun J =>
      let r1 := lli_reduces_to_pls J
      let r2 := (gi1_manyOneEquiv_pls (ctx := ctx)).2 (lliToPLS J)
      ⟨pv1GIKToLIK (plsToGI1 (lliToPLS J)), ⟨r1.trans r2⟩⟩⟩

/-- **Level-2 Equivalence `LI_2 ≡_m LI` (`li2_equiv_li`):**
`PV1LIKInstance 2` and `PV1LIInstance` are mutually many-one reducible (via `GI_2`). -/
theorem li2_equiv_li {ctx : Nat} :
    (∀ I : PV1LIKInstance 2 ctx,
      Nonempty (ManyOneReduces I.toSearchProblem (gi2ToLI I.toPV1GIK).toSearchProblem)) ∧
    (∀ J : PV1LIInstance ctx,
      Nonempty (ManyOneReduces J.toSearchProblem (pv1GIKToLIK (liToGI2 J)).toSearchProblem)) :=
  ⟨fun I => ⟨gi2_reduces_to_li I.toPV1GIK⟩,
   fun J => ⟨li_reduces_to_gi2 J⟩⟩

/-- **Physical `BinaryMachine` `FPSPACE` Containment (`liK_in_bm_fpspace`):**
For every `k`, every `PV1LIKInstance k` lies in `InBM_FPSPACE_Search`. -/
theorem liK_in_bm_fpspace (k : Nat) {ctx : Nat} (I : PV1LIKInstance k ctx) :
    InBM_FPSPACE_Search I.toSearchProblem :=
  giK_in_bm_fpspace k I.toPV1GIK

/-! ## Section 4: Second-Order `AC⁰` Local Improvement Principles & `AC⁰` Reductions -/

/-- Second-order `AC⁰` **Local Minimization (`LMinAC0Instance`)**: `Σ^B_0`-defined local
minimization over binary strings of length `stateLen` and first-order value `≤ valBound`. -/
structure LMinAC0Instance where
  -- State string length term (depends only on input string `0`).
  stateLen : NumTerm
  stateLen_str0 : numTermMaxStrVar stateLen = 0
  stateLen_closed : numTermFreeVarsIn [] stateLen = true
  -- First-order value upper bound term.
  valBound : NumTerm
  valBound_str0 : numTermMaxStrVar valBound = 0
  valBound_closed : numTermFreeVarsIn [] valBound = true
  -- Initial state `Σ^B_0`-definable string function.
  initMap : SigmaB0StrDef
  initMap_len : initMap.lenTerm = stateLen
  initMap_str0 : strDefMaxStrVar initMap = 0
  initMap_closed : sigmaB0FreeVarsIn [initMap.bitVar] initMap.bitForm = true
  -- Feasibility `Σ^B_0` formula over `(X, Y)`.
  validForm : SigmaB0Form
  validForm_str01 : sigmaB0MaxStrVar validForm ≤ 1
  validForm_closed : sigmaB0FreeVarsIn [] validForm = true
  -- Local improvement step `Σ^B_0`-definable string function.
  stepMap : SigmaB0StrDef
  stepMap_len : stepMap.lenTerm = stateLen
  stepMap_str01 : strDefMaxStrVar stepMap ≤ 1
  stepMap_closed : sigmaB0FreeVarsIn [stepMap.bitVar] stepMap.bitForm = true
  -- Value-predicate number variable `vVar`.
  vVar : Nat
  -- `Σ^B_0` value relation `valForm(vVar, X, Y)`.
  valForm : SigmaB0Form
  valForm_str01 : sigmaB0MaxStrVar valForm ≤ 1
  valForm_closed : sigmaB0FreeVarsIn [vVar] valForm = true

/-- Canonical view of `LMinAC0Instance` as a `LocalSearchAC0Instance`. -/
def LMinAC0Instance.toLocalSearch (L : LMinAC0Instance) : LocalSearchAC0Instance where
  stateLen := L.stateLen
  stateLen_str0 := L.stateLen_str0
  stateLen_closed := L.stateLen_closed
  costBound := L.valBound
  costBound_str0 := L.valBound_str0
  costBound_closed := L.valBound_closed
  initMap := L.initMap
  initMap_len := L.initMap_len
  initMap_str0 := L.initMap_str0
  initMap_closed := L.initMap_closed
  validForm := L.validForm
  validForm_str01 := L.validForm_str01
  validForm_closed := L.validForm_closed
  nextMap := L.stepMap
  nextMap_len := L.stepMap_len
  nextMap_str01 := L.stepMap_str01
  nextMap_closed := L.stepMap_closed
  cVar := L.vVar
  costForm := L.valForm
  costForm_str01 := L.valForm_str01
  costForm_closed := L.valForm_closed

/-- Canonical view of `LocalSearchAC0Instance` as a `LMinAC0Instance`. -/
def localSearchToLMinAC0 (L : LocalSearchAC0Instance) : LMinAC0Instance where
  stateLen := L.stateLen
  stateLen_str0 := L.stateLen_str0
  stateLen_closed := L.stateLen_closed
  valBound := L.costBound
  valBound_str0 := L.costBound_str0
  valBound_closed := L.costBound_closed
  initMap := L.initMap
  initMap_len := L.initMap_len
  initMap_str0 := L.initMap_str0
  initMap_closed := L.initMap_closed
  validForm := L.validForm
  validForm_str01 := L.validForm_str01
  validForm_closed := L.validForm_closed
  stepMap := L.nextMap
  stepMap_len := L.nextMap_len
  stepMap_str01 := L.nextMap_str01
  stepMap_closed := L.nextMap_closed
  vVar := L.cVar
  valForm := L.costForm
  valForm_str01 := L.costForm_str01
  valForm_closed := L.costForm_closed

/-- Compile `LMinAC0Instance` into a second-order `AC0SearchProblem`. -/
def LMinAC0Instance.toSearchProblem (L : LMinAC0Instance) : AC0SearchProblem :=
  L.toLocalSearch.toSearchProblem

/-- Exact-length verifier formula for `LMinAC0Instance`. -/
def LMinAC0Instance.exactLenVer (L : LMinAC0Instance) : SigmaB0Form :=
  L.toLocalSearch.exactLenVer

/-- **Choice-Free Second-Order `LMIN` Totality (`LMinAC0Instance.total`):**
Every `LMinAC0Instance` defines a total `AC0SearchProblem`. -/
theorem LMinAC0Instance.total (L : LMinAC0Instance) : L.toSearchProblem.IsTotal :=
  L.toLocalSearch.total

/-- **`AC⁰` Many-One Reduction `LOCAL-SEARCH ≤_{AC⁰} LMIN` (`localSearchAC0_reduces_to_lminAC0`).** -/
def localSearchAC0_reduces_to_lminAC0 (L : LocalSearchAC0Instance) :
    AC0ManyOneReduces L.toSearchProblem (localSearchToLMinAC0 L).toSearchProblem where
  instMap := idStrFn 0
  instMap_str0 := idStrFn_maxStrVar 0
  witMap := idStrFn 1
  witMap_str01 := by rw [idStrFn_maxStrVar]
  correct x y' hy' := by
    simp only [idStrFn_eval, pairStrEnv_zero, pairStrEnv_one] at hy' ⊢
    exact hy'

/-- **`AC⁰` Many-One Reduction `LMIN ≤_{AC⁰} LOCAL-SEARCH` (`lminAC0_reduces_to_localSearchAC0`).** -/
def lminAC0_reduces_to_localSearchAC0 (L : LMinAC0Instance) :
    AC0ManyOneReduces L.toSearchProblem L.toLocalSearch.toSearchProblem where
  instMap := idStrFn 0
  instMap_str0 := idStrFn_maxStrVar 0
  witMap := idStrFn 1
  witMap_str01 := by rw [idStrFn_maxStrVar]
  correct x y' hy' := by
    simp only [idStrFn_eval, pairStrEnv_zero, pairStrEnv_one] at hy' ⊢
    exact hy'

/-- Second-order `AC⁰` **Linear Local Improvement (`LLIAC0Instance`)**: `Σ^B_0`-defined stage line
`0 .. stageBound` over binary strings of length `stateLen` (input = string `0`, state = string `1`,
stage index = number variable `sVar`). -/
structure LLIAC0Instance where
  -- Stage upper bound `a(X)` (depends only on string `0`, closed in number variables).
  stageBound : NumTerm
  stageBound_str0 : numTermMaxStrVar stageBound = 0
  stageBound_closed : numTermFreeVarsIn [] stageBound = true
  -- State string length `bLen(X)` (depends only on string `0`, closed in number variables).
  stateLen : NumTerm
  stateLen_str0 : numTermMaxStrVar stateLen = 0
  stateLen_closed : numTermFreeVarsIn [] stateLen = true
  -- Designated stage number variable `sVar`.
  sVar : Nat
  -- Initial stage-`0` state string function (depends only on input string `0`).
  initMap : SigmaB0StrDef
  initMap_len : initMap.lenTerm = stateLen
  initMap_str0 : strDefMaxStrVar initMap = 0
  initMap_closed : sigmaB0FreeVarsIn [initMap.bitVar] initMap.bitForm = true
  -- Stage-to-stage transition `stepMap(sVar, X, Y)` (string vars `≤ 1`).
  stepMap : SigmaB0StrDef
  stepMap_len : stepMap.lenTerm = stateLen
  stepMap_str01 : strDefMaxStrVar stepMap ≤ 1
  stepMap_bitVar_ne : stepMap.bitVar ≠ sVar
  stepMap_closed : sigmaB0FreeVarsIn [stepMap.bitVar, sVar] stepMap.bitForm = true
  -- Stage validity predicate `goodForm(sVar, X, Y)` (string vars `≤ 1`).
  goodForm : SigmaB0Form
  goodForm_str01 : sigmaB0MaxStrVar goodForm ≤ 1
  goodForm_closed : sigmaB0FreeVarsIn [sVar] goodForm = true

/-- Semantic initial state `init(x)` of `LLIAC0Instance`. -/
def LLIAC0Instance.init (I : LLIAC0Instance) (x : Word) : Word :=
  I.initMap.eval zeroNumEnv (pairStrEnv x [])

/-- Semantic transition `step(x, i, s)` of `LLIAC0Instance`. -/
def LLIAC0Instance.step (I : LLIAC0Instance) (x : Word) (i : Nat) (s : Word) : Word :=
  I.stepMap.eval (updateEnv zeroNumEnv I.sVar i) (pairStrEnv x s)

/-- Semantic validity predicate `good(x, i, s)` of `LLIAC0Instance`. -/
def LLIAC0Instance.good (I : LLIAC0Instance) (x : Word) (i : Nat) (s : Word) : Bool :=
  satSigmaB0 (updateEnv zeroNumEnv I.sVar i) (pairStrEnv x s) I.goodForm

/-- Exact length of `I.init x`. -/
theorem LLIAC0Instance.init_length (I : LLIAC0Instance) (x : Word) :
    (I.init x).length = I.stateLen.eval zeroNumEnv (pairStrEnv x []) := by
  simp [LLIAC0Instance.init, SigmaB0StrDef.eval_length, I.initMap_len]

/-- Exact length of `I.step x i s`. -/
theorem LLIAC0Instance.step_length (I : LLIAC0Instance) (x : Word) (i : Nat) (s : Word) :
    (I.step x i s).length = I.stateLen.eval zeroNumEnv (pairStrEnv x []) := by
  dsimp only [LLIAC0Instance.step]
  rw [SigmaB0StrDef.eval_length, I.stepMap_len]
  exact numTerm_closed_eval_pair I.stateLen I.stateLen_str0 I.stateLen_closed _ x s

/-- Fresh bound variable index strictly above all number variables appearing in `LLIAC0Instance`. -/
def LLIAC0Instance.stageIdxVar (I : LLIAC0Instance) : Nat :=
  max I.sVar (max I.stageBound.maxVar (max I.stateLen.maxVar
    (max I.goodForm.maxVar (max I.initMap.bitForm.maxVar
      (max I.stepMap.bitForm.maxVar (max I.initMap.bitVar I.stepMap.bitVar)))))) + 5

/-- Exact-length `Σ^B_0` solution verifier `exactLenVer` for `LLIAC0Instance`:
asserts `|Y| = stateLen` and at least one of the three `LLI` violation clauses holds:
1. `¬ goodForm[0, init]`,
2. `∃ i < stageBound, goodForm[i, Y] ∧ ¬ goodForm[i + 1, step(i, Y)]`,
3. `goodForm[stageBound, Y]`. -/
def LLIAC0Instance.exactLenVer (I : LLIAC0Instance) : SigmaB0Form :=
  let iv := I.stageIdxVar
  let initFail := SigmaB0Form.neg ((I.goodForm.substStr 1 I.initMap).substNum I.sVar .zero)
  let curGood := I.goodForm.substNum I.sVar (.var iv)
  let nextGood := (I.goodForm.substStr 1 I.stepMap).substNum I.sVar (.add (.var iv) .one)
  let stepFail := SigmaB0Form.bEx iv I.stageBound (.and curGood (.neg nextGood))
  let termFail := I.goodForm.substNum I.sVar I.stageBound
  .and (.eq (.len 1) I.stateLen) (.or initFail (.or stepFail termFail))

/-- String-variable bound `sigmaB0MaxStrVar I.exactLenVer ≤ 1`. -/
theorem LLIAC0Instance.exactLenVer_str01 (I : LLIAC0Instance) :
    sigmaB0MaxStrVar I.exactLenVer ≤ 1 := by
  have h1 := sigmaB0MaxStrVar_substStr I.goodForm 1 I.initMap
  have h2 := sigmaB0MaxStrVar_substNum (I.goodForm.substStr 1 I.initMap) I.sVar .zero
  have h3 := sigmaB0MaxStrVar_substNum I.goodForm I.sVar (.var I.stageIdxVar)
  have h4 := sigmaB0MaxStrVar_substStr I.goodForm 1 I.stepMap
  have h5 := sigmaB0MaxStrVar_substNum (I.goodForm.substStr 1 I.stepMap) I.sVar
    (.add (.var I.stageIdxVar) .one)
  have h6 := sigmaB0MaxStrVar_substNum I.goodForm I.sVar I.stageBound
  have hgf := I.goodForm_str01; have him := I.initMap_str0; have hsm := I.stepMap_str01
  have hsl := I.stateLen_str0; have hsb := I.stageBound_str0
  simp only [numTermMaxStrVar, hsb] at h2 h3 h5 h6
  dsimp only [LLIAC0Instance.exactLenVer]
  simp only [sigmaB0MaxStrVar, numTermMaxStrVar, hsl, hsb]
  omega

/-- Compile `LLIAC0Instance` into an `AC0SearchProblem`. -/
def LLIAC0Instance.toSearchProblem (I : LLIAC0Instance) : AC0SearchProblem where
  witLen := I.stateLen
  witLen_str0 := I.stateLen_str0
  ver := I.exactLenVer
  ver_str01 := I.exactLenVer_str01

/-- Forward trajectory of `LLIAC0Instance` starting from `I.init x`. -/
def LLIAC0Instance.walk (I : LLIAC0Instance) (x : Word) : Nat → Word
  | 0 => I.init x
  | i + 1 => I.step x i (I.walk x i)

/-- Every state on `I.walk x` has exact length `stateLen(x)`. -/
theorem LLIAC0Instance.walk_length (I : LLIAC0Instance) (x : Word) :
    ∀ i : Nat, (I.walk x i).length = I.stateLen.eval zeroNumEnv (pairStrEnv x [])
  | 0 => I.init_length x
  | i + 1 => I.step_length x i (I.walk x i)

/-- Semantic evaluation of `I.exactLenVer` at `(x, y)` in `(ℕ, Word)`. -/
theorem LLIAC0Instance.sat_exactLenVer_iff (I : LLIAC0Instance) (x y : Word) :
    satSigmaB0 zeroNumEnv (pairStrEnv x y) I.exactLenVer = true ↔
      y.length = I.stateLen.eval zeroNumEnv (pairStrEnv x []) ∧
      (I.good x 0 (I.init x) = false ∨
        (∃ i < I.stageBound.eval zeroNumEnv (pairStrEnv x []),
          I.good x i y = true ∧ I.good x (i + 1) (I.step x (i + 1) y) = false) ∨
        I.good x (I.stageBound.eval zeroNumEnv (pairStrEnv x [])) y = true) := by
  dsimp only [LLIAC0Instance.exactLenVer]
  have hst := fun ρ' w' =>
    numTerm_closed_eval_pair I.stateLen I.stateLen_str0 I.stateLen_closed ρ' x w'
  have hsb := fun ρ' w' =>
    numTerm_closed_eval_pair I.stageBound I.stageBound_str0 I.stageBound_closed ρ' x w'
  have hgf_sub : ∀ ρ' v w, ρ' I.sVar = v →
      satSigmaB0 ρ' (pairStrEnv x w) I.goodForm = I.good x v w := fun ρ' v w hv => by
    dsimp only [LLIAC0Instance.good]
    exact satSigmaB0_freeVarsIn_congr (pairStrEnv x w) I.goodForm [I.sVar] _ _ I.goodForm_closed
      fun q hq => by rcases List.mem_singleton.mp hq with rfl; rw [hv, updateEnv_same]
  have hinit_eval : ∀ ρ', I.initMap.eval ρ' (pairStrEnv x y) = I.init x := fun ρ' => by
    dsimp only [LLIAC0Instance.init]
    have hcl := strDef_eval_closed I.initMap (I.initMap_len ▸ I.stateLen_closed) I.initMap_closed
      ρ' zeroNumEnv (pairStrEnv x y)
    rw [hcl]
    exact strDef_eval_congr_str zeroNumEnv _ _ I.initMap fun q hq => by
      have : q = 0 := by rw [I.initMap_str0] at hq; omega
      subst this; rfl
  have hstep_eval : ∀ ρ' v, ρ' I.sVar = v →
      I.stepMap.eval ρ' (pairStrEnv x y) = I.step x v y := fun ρ' v hv => by
    dsimp only [LLIAC0Instance.step, SigmaB0StrDef.eval]
    have hlenEq : I.stepMap.lenTerm.eval ρ' (pairStrEnv x y) =
        I.stepMap.lenTerm.eval (updateEnv zeroNumEnv I.sVar v) (pairStrEnv x y) := by
      rw [I.stepMap_len, hst ρ' y, hst _ y]
    rw [hlenEq]
    refine List.map_congr_left fun b _ => ?_
    exact satSigmaB0_freeVarsIn_congr (pairStrEnv x y) I.stepMap.bitForm
      [I.stepMap.bitVar, I.sVar] _ _ I.stepMap_closed fun q hq => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl
        · simp [updateEnv]
        · have hne : I.sVar ≠ I.stepMap.bitVar := I.stepMap_bitVar_ne.symm
          simp [updateEnv, hne, hv]
  have h0 : satSigmaB0 zeroNumEnv (pairStrEnv x y)
      ((I.goodForm.substStr 1 I.initMap).substNum I.sVar .zero) = I.good x 0 (I.init x) := by
    rw [satSigmaB0_substNum, satSigmaB0_substStr, updateEnv_pairStrEnv_one, hinit_eval]
    exact hgf_sub _ 0 _ (by simp [NumTerm.eval, updateEnv])
  have hterm : satSigmaB0 zeroNumEnv (pairStrEnv x y)
      (I.goodForm.substNum I.sVar I.stageBound) =
      I.good x (I.stageBound.eval zeroNumEnv (pairStrEnv x [])) y := by
    rw [satSigmaB0_substNum]
    exact hgf_sub _ _ _ (by rw [updateEnv_same, hsb zeroNumEnv y])
  have hcur : ∀ i, satSigmaB0 (updateEnv zeroNumEnv I.stageIdxVar i) (pairStrEnv x y)
      (I.goodForm.substNum I.sVar (.var I.stageIdxVar)) = I.good x i y := fun i => by
    rw [satSigmaB0_substNum]
    exact hgf_sub _ i _ (by simp [NumTerm.eval, updateEnv])
  have hnx : ∀ i, satSigmaB0 (updateEnv zeroNumEnv I.stageIdxVar i) (pairStrEnv x y)
      ((I.goodForm.substStr 1 I.stepMap).substNum I.sVar (.add (.var I.stageIdxVar) .one)) =
      I.good x (i + 1) (I.step x (i + 1) y) := fun i => by
    rw [satSigmaB0_substNum, satSigmaB0_substStr, updateEnv_pairStrEnv_one]
    have hval : (NumTerm.add (.var I.stageIdxVar) .one).eval
        (updateEnv zeroNumEnv I.stageIdxVar i) (pairStrEnv x y) = i + 1 := by
      simp [NumTerm.eval, NumTerm.evalLen, updateEnv]
    rw [hstep_eval _ (i + 1) (by rw [updateEnv_same, hval])]
    exact hgf_sub _ (i + 1) _ (by rw [updateEnv_same, hval])
  simp only [satSigmaB0, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq, List.any_eq_true, List.mem_range, hst, hsb, h0, hterm, hcur, hnx]
  simp only [NumTerm.eval, NumTerm.evalLen, pairStrEnv_one]

/-- Note: in `LLIAC0Instance.exactLenVer`, `substNum I.sVar (.add (.var iv) .one)` substitutes
`iv + 1` uniformly into both `goodForm` and `stepMap`, so the constructive walk steps by
`I.step x (i + 1) s`. -/
def LLIAC0Instance.walkNext (I : LLIAC0Instance) (x : Word) : Nat → Word
  | 0 => I.init x
  | i + 1 => I.step x (i + 1) (I.walkNext x i)

/-- Every state along `I.walkNext x` has exact length `stateLen(x)`. -/
theorem LLIAC0Instance.walkNext_length (I : LLIAC0Instance) (x : Word) :
    ∀ i : Nat, (I.walkNext x i).length = I.stateLen.eval zeroNumEnv (pairStrEnv x [])
  | 0 => I.init_length x
  | i + 1 => I.step_length x (i + 1) (I.walkNext x i)

/-- **Choice-Free Second-Order `LLI` Totality (`LLIAC0Instance.total`):**
Every `LLIAC0Instance` defines a total `AC0SearchProblem`. -/
theorem LLIAC0Instance.total (I : LLIAC0Instance) : I.toSearchProblem.IsTotal := by
  intro x
  let a := I.stageBound.eval zeroNumEnv (pairStrEnv x [])
  have hst := fun w => numTerm_closed_eval_pair I.stateLen I.stateLen_str0 I.stateLen_closed
    zeroNumEnv x w
  cases h0 : I.good x 0 (I.init x) with
  | false =>
      refine ⟨I.init x, ?_⟩
      dsimp only [AC0SearchProblem.Sol, LLIAC0Instance.toSearchProblem]
      rw [Bool.and_eq_true, decide_eq_true_eq, hst, I.init_length, I.sat_exactLenVer_iff]
      exact ⟨Nat.le_refl _, I.init_length x, Or.inl h0⟩
  | true =>
      let rec findFail : ∀ (rem cur : Nat), cur + rem = a →
          I.good x cur (I.walkNext x cur) = true →
          ∃ y : Word, y.length = I.stateLen.eval zeroNumEnv (pairStrEnv x []) ∧
            ((∃ i < a, I.good x i y = true ∧ I.good x (i + 1) (I.step x (i + 1) y) = false) ∨
              I.good x a y = true)
        | 0, cur, hsum, hcur =>
            have hEq : cur = a := by omega
            ⟨I.walkNext x cur, I.walkNext_length x cur, Or.inr (hEq ▸ hcur)⟩
        | rem + 1, cur, hsum, hcur =>
            match hnx : I.good x (cur + 1) (I.step x (cur + 1) (I.walkNext x cur)) with
            | false =>
                ⟨I.walkNext x cur, I.walkNext_length x cur,
                  Or.inl ⟨cur, by omega, hcur, hnx⟩⟩
            | true => findFail rem (cur + 1) (by omega) hnx
      obtain ⟨y, hylen, hcond⟩ := findFail a 0 (Nat.zero_add a) h0
      refine ⟨y, ?_⟩
      dsimp only [AC0SearchProblem.Sol, LLIAC0Instance.toSearchProblem]
      rw [Bool.and_eq_true, decide_eq_true_eq, hst, hylen, I.sat_exactLenVer_iff]
      exact ⟨Nat.le_refl _, hylen, Or.inr hcond⟩

/-- Second-order `AC⁰` **2-Dimensional Local Improvement (`LIAC0Instance`)**: `Σ^B_0`-defined
2-dimensional grid over stages `0 .. stageBound`, row strings of length `xLen` (string var `1`),
and counter-move strings of length `yLen` (string var `2`), with input string `0` and stage
number variable `sVar`. -/
structure LIAC0Instance where
  -- Stage upper bound `a(X)`.
  stageBound : NumTerm
  stageBound_str0 : numTermMaxStrVar stageBound = 0
  stageBound_closed : numTermFreeVarsIn [] stageBound = true
  -- Row string length `xLen(X)`.
  xLen : NumTerm
  xLen_str0 : numTermMaxStrVar xLen = 0
  xLen_closed : numTermFreeVarsIn [] xLen = true
  -- Counter-move string length `yLen(X)`.
  yLen : NumTerm
  yLen_str0 : numTermMaxStrVar yLen = 0
  yLen_closed : numTermFreeVarsIn [] yLen = true
  -- Stage number variable `sVar`.
  sVar : Nat
  -- Initial stage-`0` row string (depends only on string `0`).
  initXMap : SigmaB0StrDef
  initXMap_len : initXMap.lenTerm = xLen
  initXMap_str0 : strDefMaxStrVar initXMap = 0
  initXMap_closed : sigmaB0FreeVarsIn [initXMap.bitVar] initXMap.bitForm = true
  -- Forward row transition `stepXMap(sVar, input, X)` (string vars `≤ 1`).
  stepXMap : SigmaB0StrDef
  stepXMap_len : stepXMap.lenTerm = xLen
  stepXMap_str01 : strDefMaxStrVar stepXMap ≤ 1
  stepXMap_bitVar_ne : stepXMap.bitVar ≠ sVar
  stepXMap_closed : sigmaB0FreeVarsIn [stepXMap.bitVar, sVar] stepXMap.bitForm = true
  -- Backward counter-move transition `stepYMap(sVar, input, X, Y)` (string vars `≤ 2`).
  stepYMap : SigmaB0StrDef
  stepYMap_len : stepYMap.lenTerm = yLen
  stepYMap_str02 : strDefMaxStrVar stepYMap ≤ 2
  stepYMap_bitVar_ne : stepYMap.bitVar ≠ sVar
  stepYMap_closed : sigmaB0FreeVarsIn [stepYMap.bitVar, sVar] stepYMap.bitForm = true
  -- Terminal stage-`a` counter-move `termYMap(input, X)` (string vars `≤ 1`).
  termYMap : SigmaB0StrDef
  termYMap_len : termYMap.lenTerm = yLen
  termYMap_str01 : strDefMaxStrVar termYMap ≤ 1
  termYMap_closed : sigmaB0FreeVarsIn [termYMap.bitVar] termYMap.bitForm = true
  -- 2D board consistency predicate `boardForm(sVar, input, X, Y)` (string vars `≤ 2`).
  boardForm : SigmaB0Form
  boardForm_str02 : sigmaB0MaxStrVar boardForm ≤ 2
  boardForm_closed : sigmaB0FreeVarsIn [sVar] boardForm = true

/-- Three-string environment `(0 ↦ x, 1 ↦ u, 2 ↦ v, _ ↦ [])`. -/
def tripleStrEnv (x u v : Word) : Nat → Word
  | 0 => x
  | 1 => u
  | 2 => v
  | _ + 3 => []

/-- Fresh stage index variable strictly above all number variables in `LIAC0Instance`. -/
def LIAC0Instance.stageIdxVar (I : LIAC0Instance) : Nat :=
  max I.sVar (max I.stageBound.maxVar (max I.xLen.maxVar (max I.yLen.maxVar
    (max I.boardForm.maxVar (max I.initXMap.bitForm.maxVar
      (max I.stepXMap.bitForm.maxVar (max I.stepYMap.bitForm.maxVar
        (max I.termYMap.bitForm.maxVar
          (max I.initXMap.bitVar (max I.stepXMap.bitVar
            (max I.stepYMap.bitVar I.termYMap.bitVar))))))))))) + 5

/-- Second-order `Σ^B_0` verifier `verForm` for `LIAC0Instance` over `(input = 0, X = 1, Y = 2)`:
1. `¬ boardForm[0, initX, Y]`, OR
2. `∃ i < stageBound, boardForm[i, X, stepY(i, X, Y)] ∧ ¬ boardForm[i + 1, stepX(i, X), Y]`, OR
3. `boardForm[stageBound, X, termY(X)]`. -/
def LIAC0Instance.verForm (I : LIAC0Instance) : SigmaB0Form :=
  let iv := I.stageIdxVar
  let initFail := SigmaB0Form.neg ((I.boardForm.substStr 1 I.initXMap).substNum I.sVar .zero)
  let prevBoard := (I.boardForm.substStr 2 I.stepYMap).substNum I.sVar (.var iv)
  let nextBoard := (I.boardForm.substStr 1 I.stepXMap).substNum I.sVar (.add (.var iv) .one)
  let stepFail := SigmaB0Form.bEx iv I.stageBound (.and prevBoard (.neg nextBoard))
  let termFail := (I.boardForm.substStr 2 I.termYMap).substNum I.sVar I.stageBound
  .or initFail (.or stepFail termFail)

/-- Second-order `Σ^B_1` totality sentence `∃ X (|X| = xLen), ∃ Y (|Y| = yLen), I.verForm`
in `SOFormula` (ready for direct `ViProof 2` provability in `V²`). -/
def LIAC0Instance.totalitySO (I : LIAC0Instance) : SOFormula :=
  .exStr 1 I.xLen (.exStr 2 I.yLen (.s0 I.verForm))

/-- `LIAC0Instance.totalitySO` is syntactically `Σ^B_1` (and hence `Σ^B_2`). -/
theorem LIAC0Instance.totalitySO_isSigmaB1 (I : LIAC0Instance) :
    IsSigmaB 1 I.totalitySO = true := rfl

/-- Embed an `LLIAC0Instance` into a degenerate (`yLen = 0`) `LIAC0Instance`. -/
def lliAC0ToLIAC0 (I : LLIAC0Instance) : LIAC0Instance where
  stageBound := I.stageBound
  stageBound_str0 := I.stageBound_str0
  stageBound_closed := I.stageBound_closed
  xLen := I.stateLen
  xLen_str0 := I.stateLen_str0
  xLen_closed := I.stateLen_closed
  yLen := .zero
  yLen_str0 := rfl
  yLen_closed := rfl
  sVar := I.sVar
  initXMap := I.initMap
  initXMap_len := I.initMap_len
  initXMap_str0 := I.initMap_str0
  initXMap_closed := I.initMap_closed
  stepXMap := I.stepMap
  stepXMap_len := I.stepMap_len
  stepXMap_str01 := I.stepMap_str01
  stepXMap_bitVar_ne := I.stepMap_bitVar_ne
  stepXMap_closed := I.stepMap_closed
  stepYMap := { lenTerm := .zero, bitVar := I.sVar + 1, bitForm := .const false }
  stepYMap_len := rfl
  stepYMap_str02 := by simp [strDefMaxStrVar, numTermMaxStrVar, sigmaB0MaxStrVar]
  stepYMap_bitVar_ne := Nat.succ_ne_self I.sVar
  stepYMap_closed := rfl
  termYMap := { lenTerm := .zero, bitVar := 0, bitForm := .const false }
  termYMap_len := rfl
  termYMap_str01 := by simp [strDefMaxStrVar, numTermMaxStrVar, sigmaB0MaxStrVar]
  termYMap_closed := rfl
  boardForm := I.goodForm
  boardForm_str02 := Nat.le_trans I.goodForm_str01 (by omega)
  boardForm_closed := I.goodForm_closed

private theorem numTermMaxStrVar_substStrLen_drop (t : NumTerm) (Y B : Nat) (lenT : NumTerm)
    (ht : numTermMaxStrVar t ≤ Y) (hB : Y ≤ B + 1) (hlen : numTermMaxStrVar lenT ≤ B) :
    numTermMaxStrVar (t.substStrLen Y lenT) ≤ B := by
  induction t with
  | zero | one | var _ => exact Nat.zero_le B
  | add _ _ ih1 ih2 | mul _ _ ih1 ih2 =>
      simp only [NumTerm.substStrLen, numTermMaxStrVar] at ht ⊢
      exact Nat.max_le.mpr ⟨ih1 (by omega), ih2 (by omega)⟩
  | len Z =>
      simp only [NumTerm.substStrLen, numTermMaxStrVar] at ht ⊢
      by_cases hZ : Z = Y
      · subst hZ; simp only [↓reduceIte]; exact hlen
      · simp only [hZ, ↓reduceIte, numTermMaxStrVar]; omega

private theorem sigmaB0MaxStrVar_substStrRaw_drop (φ : SigmaB0Form) (Y B : Nat) (F : SigmaB0StrDef)
    (hφ : sigmaB0MaxStrVar φ ≤ Y) (hB : Y ≤ B + 1) (hF : strDefMaxStrVar F ≤ B) :
    sigmaB0MaxStrVar (φ.substStrRaw Y F) ≤ B := by
  have hlen : numTermMaxStrVar F.lenTerm ≤ B :=
    Nat.le_trans (Nat.le_max_left _ _) hF
  have hbit : sigmaB0MaxStrVar F.bitForm ≤ B :=
    Nat.le_trans (Nat.le_max_right _ _) hF
  induction φ with
  | eq t₁ t₂ | le t₁ t₂ | lt t₁ t₂ =>
      simp only [SigmaB0Form.substStrRaw, sigmaB0MaxStrVar] at hφ ⊢
      exact Nat.max_le.mpr ⟨numTermMaxStrVar_substStrLen_drop t₁ Y B F.lenTerm (by omega) hB hlen,
        numTermMaxStrVar_substStrLen_drop t₂ Y B F.lenTerm (by omega) hB hlen⟩
  | mem t Z =>
      simp only [SigmaB0Form.substStrRaw, sigmaB0MaxStrVar] at hφ ⊢
      have ht := numTermMaxStrVar_substStrLen_drop t Y B F.lenTerm (by omega) hB hlen
      by_cases hZ : Z = Y
      · subst hZ; simp only [↓reduceIte, sigmaB0MaxStrVar]
        have hsn := sigmaB0MaxStrVar_substNum F.bitForm F.bitVar (t.substStrLen Z F.lenTerm)
        omega
      · simp only [hZ, ↓reduceIte, sigmaB0MaxStrVar]; omega
  | const _ => exact Nat.zero_le B
  | neg _ ih => exact ih hφ
  | and _ _ ih1 ih2 | or _ _ ih1 ih2 =>
      simp only [SigmaB0Form.substStrRaw, sigmaB0MaxStrVar] at hφ ⊢
      exact Nat.max_le.mpr ⟨ih1 (by omega), ih2 (by omega)⟩
  | bAll _ bd _ ih | bEx _ bd _ ih =>
      simp only [SigmaB0Form.substStrRaw, sigmaB0MaxStrVar] at hφ ⊢
      exact Nat.max_le.mpr ⟨numTermMaxStrVar_substStrLen_drop bd Y B F.lenTerm (by omega) hB hlen,
        ih (by omega)⟩

/-- Eliminating the top string variable `Y` via `substStr Y G` drops `sigmaB0MaxStrVar` to `≤ B`. -/
theorem sigmaB0MaxStrVar_substStr_drop (φ : SigmaB0Form) (Y B : Nat) (G : SigmaB0StrDef)
    (hφ : sigmaB0MaxStrVar φ ≤ Y) (hB : Y ≤ B + 1) (hG : strDefMaxStrVar G ≤ B) :
    sigmaB0MaxStrVar (φ.substStr Y G) ≤ B := by
  dsimp only [SigmaB0Form.substStr]
  exact sigmaB0MaxStrVar_substStrRaw_drop _ Y B G (by rw [sigmaB0MaxStrVar_freshen]; exact hφ) hB hG

private def numTermStrVarsSatisfy (P : Nat → Prop) : NumTerm → Prop
  | .zero | .one | .var _ => True
  | .add a b | .mul a b => numTermStrVarsSatisfy P a ∧ numTermStrVarsSatisfy P b
  | .len Z => P Z

private def sigmaB0StrVarsSatisfy (P : Nat → Prop) : SigmaB0Form → Prop
  | .eq a b | .le a b | .lt a b => numTermStrVarsSatisfy P a ∧ numTermStrVarsSatisfy P b
  | .mem t Z => numTermStrVarsSatisfy P t ∧ P Z
  | .const _ => True
  | .neg φ => sigmaB0StrVarsSatisfy P φ
  | .and φ ψ | .or φ ψ => sigmaB0StrVarsSatisfy P φ ∧ sigmaB0StrVarsSatisfy P ψ
  | .bAll _ bd φ | .bEx _ bd φ => numTermStrVarsSatisfy P bd ∧ sigmaB0StrVarsSatisfy P φ

private theorem numTermStrVarsSatisfy_of_max (B : Nat) :
    ∀ t : NumTerm, numTermMaxStrVar t ≤ B → numTermStrVarsSatisfy (· ≤ B) t
  | .zero, _ | .one, _ | .var _, _ => trivial
  | .add a b, h | .mul a b, h => by
      simp only [numTermMaxStrVar] at h
      exact ⟨numTermStrVarsSatisfy_of_max B a (by omega), numTermStrVarsSatisfy_of_max B b (by omega)⟩
  | .len _, h => h

private theorem sigmaB0StrVarsSatisfy_of_max (B : Nat) :
    ∀ φ : SigmaB0Form, sigmaB0MaxStrVar φ ≤ B → sigmaB0StrVarsSatisfy (· ≤ B) φ
  | .eq a b, h | .le a b, h | .lt a b, h => by
      simp only [sigmaB0MaxStrVar] at h
      exact ⟨numTermStrVarsSatisfy_of_max B a (by omega), numTermStrVarsSatisfy_of_max B b (by omega)⟩
  | .mem t _, h => by
      simp only [sigmaB0MaxStrVar] at h
      exact ⟨numTermStrVarsSatisfy_of_max B t (by omega), by omega⟩
  | .const _, _ => trivial
  | .neg φ, h => sigmaB0StrVarsSatisfy_of_max B φ h
  | .and φ ψ, h | .or φ ψ, h => by
      simp only [sigmaB0MaxStrVar] at h
      exact ⟨sigmaB0StrVarsSatisfy_of_max B φ (by omega), sigmaB0StrVarsSatisfy_of_max B ψ (by omega)⟩
  | .bAll _ bd φ, h | .bEx _ bd φ, h => by
      simp only [sigmaB0MaxStrVar] at h
      exact ⟨numTermStrVarsSatisfy_of_max B bd (by omega), sigmaB0StrVarsSatisfy_of_max B φ (by omega)⟩

private theorem numTermMaxStrVar_of_satisfy (B : Nat) :
    ∀ t : NumTerm, numTermStrVarsSatisfy (· ≤ B) t → numTermMaxStrVar t ≤ B
  | .zero, _ | .one, _ | .var _, _ => Nat.zero_le B
  | .add a b, ⟨ha, hb⟩ | .mul a b, ⟨ha, hb⟩ =>
      Nat.max_le.mpr ⟨numTermMaxStrVar_of_satisfy B a ha, numTermMaxStrVar_of_satisfy B b hb⟩
  | .len _, h => h

private theorem sigmaB0MaxStrVar_of_satisfy (B : Nat) :
    ∀ φ : SigmaB0Form, sigmaB0StrVarsSatisfy (· ≤ B) φ → sigmaB0MaxStrVar φ ≤ B
  | .eq a b, ⟨ha, hb⟩ | .le a b, ⟨ha, hb⟩ | .lt a b, ⟨ha, hb⟩ =>
      Nat.max_le.mpr ⟨numTermMaxStrVar_of_satisfy B a ha, numTermMaxStrVar_of_satisfy B b hb⟩
  | .mem t _, ⟨ht, hZ⟩ => Nat.max_le.mpr ⟨numTermMaxStrVar_of_satisfy B t ht, hZ⟩
  | .const _, _ => Nat.zero_le B
  | .neg φ, h => sigmaB0MaxStrVar_of_satisfy B φ h
  | .and φ ψ, ⟨h1, h2⟩ | .or φ ψ, ⟨h1, h2⟩ =>
      Nat.max_le.mpr ⟨sigmaB0MaxStrVar_of_satisfy B φ h1, sigmaB0MaxStrVar_of_satisfy B ψ h2⟩
  | .bAll _ bd φ, ⟨h1, h2⟩ | .bEx _ bd φ, ⟨h1, h2⟩ =>
      Nat.max_le.mpr ⟨numTermMaxStrVar_of_satisfy B bd h1, sigmaB0MaxStrVar_of_satisfy B φ h2⟩

private theorem numTermStrVarsSatisfy_substNum (P : Nat → Prop) (x : Nat) (s : NumTerm)
    (hs : numTermStrVarsSatisfy P s) :
    ∀ t : NumTerm, numTermStrVarsSatisfy P t → numTermStrVarsSatisfy P (t.substNum x s)
  | .zero, _ | .one, _ => trivial
  | .var v, _ => by dsimp only [NumTerm.substNum]; split; exact hs; trivial
  | .add a b, ⟨ha, hb⟩ | .mul a b, ⟨ha, hb⟩ =>
      ⟨numTermStrVarsSatisfy_substNum P x s hs a ha, numTermStrVarsSatisfy_substNum P x s hs b hb⟩
  | .len _, h => h

private theorem sigmaB0StrVarsSatisfy_substNumRaw (P : Nat → Prop) (x : Nat) (s : NumTerm)
    (hs : numTermStrVarsSatisfy P s) :
    ∀ φ : SigmaB0Form, sigmaB0StrVarsSatisfy P φ → sigmaB0StrVarsSatisfy P (φ.substNumRaw x s)
  | .eq a b, ⟨ha, hb⟩ | .le a b, ⟨ha, hb⟩ | .lt a b, ⟨ha, hb⟩ =>
      ⟨numTermStrVarsSatisfy_substNum P x s hs a ha, numTermStrVarsSatisfy_substNum P x s hs b hb⟩
  | .mem t _, ⟨ht, hZ⟩ => ⟨numTermStrVarsSatisfy_substNum P x s hs t ht, hZ⟩
  | .const _, _ => trivial
  | .neg φ, h => sigmaB0StrVarsSatisfy_substNumRaw P x s hs φ h
  | .and φ ψ, ⟨h1, h2⟩ | .or φ ψ, ⟨h1, h2⟩ =>
      ⟨sigmaB0StrVarsSatisfy_substNumRaw P x s hs φ h1,
        sigmaB0StrVarsSatisfy_substNumRaw P x s hs ψ h2⟩
  | .bAll w bd φ, ⟨h1, h2⟩ | .bEx w bd φ, ⟨h1, h2⟩ => by
      dsimp only [SigmaB0Form.substNumRaw]
      split
      · exact ⟨numTermStrVarsSatisfy_substNum P x s hs bd h1, h2⟩
      · exact ⟨numTermStrVarsSatisfy_substNum P x s hs bd h1,
          sigmaB0StrVarsSatisfy_substNumRaw P x s hs φ h2⟩

private theorem numTermStrVarsSatisfy_mapVar (P : Nat → Prop) (ren : Nat → Nat) :
    ∀ t : NumTerm, numTermStrVarsSatisfy P t → numTermStrVarsSatisfy P (t.mapVar ren)
  | .zero, _ | .one, _ | .var _, _ => trivial
  | .add a b, ⟨ha, hb⟩ | .mul a b, ⟨ha, hb⟩ =>
      ⟨numTermStrVarsSatisfy_mapVar P ren a ha, numTermStrVarsSatisfy_mapVar P ren b hb⟩
  | .len _, h => h

private theorem sigmaB0StrVarsSatisfy_freshen (P : Nat → Prop) (φ : SigmaB0Form)
    (ren : Nat → Nat) (next : Nat) (hφ : sigmaB0StrVarsSatisfy P φ) :
    sigmaB0StrVarsSatisfy P (φ.freshen ren next).1 := by
  induction φ generalizing ren next with
  | eq a b | le a b | lt a b =>
      exact ⟨numTermStrVarsSatisfy_mapVar P ren a hφ.1, numTermStrVarsSatisfy_mapVar P ren b hφ.2⟩
  | mem t _ => exact ⟨numTermStrVarsSatisfy_mapVar P ren t hφ.1, hφ.2⟩
  | const _ => trivial
  | neg _ ih => exact ih ren next hφ
  | and _ _ i1 i2 | or _ _ i1 i2 => exact ⟨i1 ren next hφ.1, i2 ren _ hφ.2⟩
  | bAll x bd _ ih | bEx x bd _ ih =>
      exact ⟨numTermStrVarsSatisfy_mapVar P ren bd hφ.1, ih (updateEnv ren x next) (next + 1) hφ.2⟩

private theorem numTermStrVarsSatisfy_substStrLen (P Q : Nat → Prop) (Y : Nat) (lenT : NumTerm)
    (hlen : numTermStrVarsSatisfy Q lenT) (hPQ : ∀ Z, Z ≠ Y → P Z → Q Z) :
    ∀ t : NumTerm, numTermStrVarsSatisfy P t → numTermStrVarsSatisfy Q (t.substStrLen Y lenT)
  | .zero, _ | .one, _ | .var _, _ => trivial
  | .add a b, ⟨ha, hb⟩ | .mul a b, ⟨ha, hb⟩ =>
      ⟨numTermStrVarsSatisfy_substStrLen P Q Y lenT hlen hPQ a ha,
        numTermStrVarsSatisfy_substStrLen P Q Y lenT hlen hPQ b hb⟩
  | .len Z, hZ => by
      dsimp only [NumTerm.substStrLen]
      by_cases h : Z = Y
      · simp only [h, ↓reduceIte]; exact hlen
      · simp only [h, ↓reduceIte]; exact hPQ Z h hZ

private theorem sigmaB0StrVarsSatisfy_substStr (P Q : Nat → Prop) (Y : Nat) (G : SigmaB0StrDef)
    (hlen : numTermStrVarsSatisfy Q G.lenTerm) (hbit : sigmaB0StrVarsSatisfy Q G.bitForm)
    (hPQ : ∀ Z, Z ≠ Y → P Z → Q Z) (φ : SigmaB0Form) (hφ : sigmaB0StrVarsSatisfy P φ) :
    sigmaB0StrVarsSatisfy Q (φ.substStr Y G) := by
  have hraw : ∀ ψ : SigmaB0Form, sigmaB0StrVarsSatisfy P ψ →
      sigmaB0StrVarsSatisfy Q (ψ.substStrRaw Y G) := by
    intro ψ; induction ψ with
    | eq a b | le a b | lt a b =>
        rintro ⟨ha, hb⟩
        exact ⟨numTermStrVarsSatisfy_substStrLen P Q Y G.lenTerm hlen hPQ a ha,
          numTermStrVarsSatisfy_substStrLen P Q Y G.lenTerm hlen hPQ b hb⟩
    | mem t Z =>
        rintro ⟨ht, hZ⟩
        dsimp only [SigmaB0Form.substStrRaw]
        have ht' := numTermStrVarsSatisfy_substStrLen P Q Y G.lenTerm hlen hPQ t ht
        by_cases h : Z = Y
        · simp only [h, ↓reduceIte, sigmaB0StrVarsSatisfy]
          refine ⟨⟨ht', hlen⟩, ?_⟩
          exact sigmaB0StrVarsSatisfy_substNumRaw Q G.bitVar _ ht' _
            (sigmaB0StrVarsSatisfy_freshen Q G.bitForm _ _ hbit)
        · simp only [h, ↓reduceIte, sigmaB0StrVarsSatisfy]; exact ⟨ht', hPQ Z h hZ⟩
    | const _ => intro _; trivial
    | neg _ ih => exact ih
    | and _ _ i1 i2 | or _ _ i1 i2 => rintro ⟨h1, h2⟩; exact ⟨i1 h1, i2 h2⟩
    | bAll _ bd _ ih | bEx _ bd _ ih =>
        rintro ⟨h1, h2⟩
        exact ⟨numTermStrVarsSatisfy_substStrLen P Q Y G.lenTerm hlen hPQ bd h1, ih h2⟩
  exact hraw _ (sigmaB0StrVarsSatisfy_freshen P φ _ _ hφ)

/-- Simultaneous capture-free substitution of string variables `(1, 2)` by the two slices
`(z[0 .. xLen - 1], z[xLen .. xLen + yLen - 1])` of packed witness string `1`, staged via
auxiliary string slot `3` so neither slice shadows the other. -/
def substPair12 (φ : SigmaB0Form) (xLen yLen : NumTerm) : SigmaB0Form :=
  let bVar := max xLen.maxVar yLen.maxVar + 1
  let projX3 : SigmaB0StrDef :=
    { lenTerm := xLen, bitVar := bVar, bitForm := .mem (.var bVar) 3 }
  let projY3 : SigmaB0StrDef :=
    { lenTerm := yLen, bitVar := bVar, bitForm := .mem (.add xLen (.var bVar)) 3 }
  ((φ.substStr 1 projX3).substStr 2 projY3).substStr 3 (idStrDef 1)

/-- `substPair12` produces a formula with string variables `≤ 1` whenever `φ` has string variables
`≤ 2` and `xLen, yLen` depend only on input string `0`. -/
theorem sigmaB0MaxStrVar_substPair12 (φ : SigmaB0Form) (xLen yLen : NumTerm)
    (hx0 : numTermMaxStrVar xLen = 0) (hy0 : numTermMaxStrVar yLen = 0)
    (hφ : sigmaB0MaxStrVar φ ≤ 2) :
    sigmaB0MaxStrVar (substPair12 φ xLen yLen) ≤ 1 := by
  have hxSat : ∀ (Q : Nat → Prop), Q 0 → numTermStrVarsSatisfy Q xLen := fun Q h0 => by
    have h := numTermStrVarsSatisfy_of_max 0 xLen (by omega)
    have mono : ∀ t, numTermStrVarsSatisfy (· ≤ 0) t → numTermStrVarsSatisfy Q t := by
      intro t; induction t with
      | zero | one | var _ => intro _; trivial
      | add _ _ i1 i2 | mul _ _ i1 i2 => rintro ⟨a, b⟩; exact ⟨i1 a, i2 b⟩
      | len Z =>
          intro hZ; dsimp only [numTermStrVarsSatisfy] at hZ ⊢
          have hZ0 : Z = 0 := Nat.eq_zero_of_le_zero hZ
          exact hZ0 ▸ h0
    exact mono xLen h
  have hySat : ∀ (Q : Nat → Prop), Q 0 → numTermStrVarsSatisfy Q yLen := fun Q h0 => by
    have h := numTermStrVarsSatisfy_of_max 0 yLen (by omega)
    have mono : ∀ t, numTermStrVarsSatisfy (· ≤ 0) t → numTermStrVarsSatisfy Q t := by
      intro t; induction t with
      | zero | one | var _ => intro _; trivial
      | add _ _ i1 i2 | mul _ _ i1 i2 => rintro ⟨a, b⟩; exact ⟨i1 a, i2 b⟩
      | len Z =>
          intro hZ; dsimp only [numTermStrVarsSatisfy] at hZ ⊢
          have hZ0 : Z = 0 := Nat.eq_zero_of_le_zero hZ
          exact hZ0 ▸ h0
    exact mono yLen h
  dsimp only [substPair12]
  let bVar := max xLen.maxVar yLen.maxVar + 1
  let projX3 : SigmaB0StrDef := { lenTerm := xLen, bitVar := bVar, bitForm := .mem (.var bVar) 3 }
  let projY3 : SigmaB0StrDef :=
    { lenTerm := yLen, bitVar := bVar, bitForm := .mem (.add xLen (.var bVar)) 3 }
  have h1 := sigmaB0StrVarsSatisfy_substStr (· ≤ 2) (fun Z => Z = 0 ∨ Z = 2 ∨ Z = 3) 1 projX3
    (hxSat _ (Or.inl rfl)) ⟨trivial, Or.inr (Or.inr rfl)⟩
    (fun Z hne hle => by omega) φ (sigmaB0StrVarsSatisfy_of_max 2 φ hφ)
  have h2 := sigmaB0StrVarsSatisfy_substStr (fun Z => Z = 0 ∨ Z = 2 ∨ Z = 3)
    (fun Z => Z = 0 ∨ Z = 3) 2 projY3
    (hySat _ (Or.inl rfl)) ⟨⟨hxSat _ (Or.inl rfl), trivial⟩, Or.inr rfl⟩
    (fun Z hne hP => by rcases hP with rfl | rfl | rfl; left; rfl; exact absurd rfl hne; right; rfl)
    _ h1
  have h3 := sigmaB0StrVarsSatisfy_substStr (fun Z => Z = 0 ∨ Z = 3) (· ≤ 1) 3 (idStrDef 1)
    (by simp [idStrDef, numTermStrVarsSatisfy])
    (by simp [idStrDef, sigmaB0StrVarsSatisfy, numTermStrVarsSatisfy])
    (fun Z hne hP => by rcases hP with rfl | rfl; omega; exact absurd rfl hne)
    _ h2
  exact sigmaB0MaxStrVar_of_satisfy 1 _ h3

/-- Exact semantic evaluation of `substPair12`: simultaneously installs the `xLen` prefix slice
into string `1` and the `yLen` suffix slice (starting at `xLen`) into string `2`. -/
theorem satSigmaB0_substPair12 (φ : SigmaB0Form) (xLen yLen : NumTerm)
    (hx0 : numTermMaxStrVar xLen = 0) (hy0 : numTermMaxStrVar yLen = 0)
    (hφ : sigmaB0MaxStrVar φ ≤ 2) (ρ : Nat → Nat) (σ : Nat → Word) :
    let bVar := max xLen.maxVar yLen.maxVar + 1
    let u := ({ lenTerm := xLen, bitVar := bVar, bitForm := .mem (.var bVar) 1 : SigmaB0StrDef }).eval ρ σ
    let v := ({ lenTerm := yLen, bitVar := bVar, bitForm := .mem (.add xLen (.var bVar)) 1 : SigmaB0StrDef }).eval ρ σ
    satSigmaB0 ρ σ (substPair12 φ xLen yLen) =
      satSigmaB0 ρ (updateEnv (updateEnv σ 1 u) 2 v) φ := by
  dsimp only [substPair12]
  rw [satSigmaB0_substStr, idStrDef_eval, satSigmaB0_substStr, satSigmaB0_substStr]
  let bVar := max xLen.maxVar yLen.maxVar + 1
  have hxl : ∀ σ' : Nat → Word, σ' 0 = σ 0 → ∀ ρ', xLen.eval ρ' σ' = xLen.eval ρ' σ := fun σ' h0 ρ' =>
    numTerm_eval_congr_str ρ' σ' σ xLen fun q hq => by
      have : q = 0 := by rw [hx0] at hq; omega
      subst this; exact h0
  have hyl : ∀ σ' : Nat → Word, σ' 0 = σ 0 → ∀ ρ', yLen.eval ρ' σ' = yLen.eval ρ' σ := fun σ' h0 ρ' =>
    numTerm_eval_congr_str ρ' σ' σ yLen fun q hq => by
      have : q = 0 := by rw [hy0] at hq; omega
      subst this; exact h0
  have hvEq :
      ({ lenTerm := yLen, bitVar := bVar, bitForm := .mem (.add xLen (.var bVar)) 3 : SigmaB0StrDef }).eval
        ρ (updateEnv σ 3 (σ 1)) =
      ({ lenTerm := yLen, bitVar := bVar, bitForm := .mem (.add xLen (.var bVar)) 1 : SigmaB0StrDef }).eval
        ρ σ := by
    dsimp only [SigmaB0StrDef.eval]; rw [hyl (updateEnv σ 3 (σ 1)) rfl ρ]
    refine List.map_congr_left fun b _ => ?_
    simp only [satSigmaB0, NumTerm.eval, NumTerm.evalLen, updateEnv_same]
    have h1 := hxl (updateEnv σ 3 (σ 1)) rfl (updateEnv ρ bVar b)
    change OracleCircuit.lookup (σ 1) (xLen.eval (updateEnv ρ bVar b) (updateEnv σ 3 (σ 1)) + b) =
      OracleCircuit.lookup (σ 1) (xLen.eval (updateEnv ρ bVar b) σ + b)
    rw [h1]
  have huEq :
      ({ lenTerm := xLen, bitVar := bVar, bitForm := .mem (.var bVar) 3 : SigmaB0StrDef }).eval
        ρ (updateEnv (updateEnv σ 3 (σ 1)) 2
          (({ lenTerm := yLen, bitVar := bVar, bitForm := .mem (.add xLen (.var bVar)) 3 : SigmaB0StrDef }).eval
            ρ (updateEnv σ 3 (σ 1)))) =
      ({ lenTerm := xLen, bitVar := bVar, bitForm := .mem (.var bVar) 1 : SigmaB0StrDef }).eval
        ρ σ := by
    dsimp only [SigmaB0StrDef.eval]
    rw [hxl (updateEnv (updateEnv σ 3 (σ 1)) 2 _) rfl ρ]
    refine List.map_congr_left fun b _ => ?_
    simp [satSigmaB0, NumTerm.eval, NumTerm.evalLen, updateEnv]
  rw [huEq, hvEq]
  refine satSigmaB0_congr_str ρ _ _ φ fun q hq => ?_
  have hq3 : q = 0 ∨ q = 1 ∨ q = 2 := by omega
  rcases hq3 with rfl | rfl | rfl <;> simp [updateEnv, bVar]

/-- Compile `LIAC0Instance` into a single-witness `AC0SearchProblem` (representing the `(X, Y)`
pair as a concatenated word of length `xLen + yLen` via `substPair12`). -/
def LIAC0Instance.toSearchProblem (I : LIAC0Instance) : AC0SearchProblem :=
  let verPacked :=
    .and (.eq (.len 1) (.add I.xLen I.yLen)) (substPair12 I.verForm I.xLen I.yLen)
  { witLen := .add I.xLen I.yLen
    witLen_str0 := by simp [numTermMaxStrVar, I.xLen_str0, I.yLen_str0]
    ver := verPacked
    ver_str01 := by
      have hvf : sigmaB0MaxStrVar I.verForm ≤ 2 := by
        have h1 := sigmaB0MaxStrVar_substStr I.boardForm 1 I.initXMap
        have h2 := sigmaB0MaxStrVar_substNum (I.boardForm.substStr 1 I.initXMap) I.sVar .zero
        have h3 := sigmaB0MaxStrVar_substStr I.boardForm 2 I.stepYMap
        have h4 := sigmaB0MaxStrVar_substNum (I.boardForm.substStr 2 I.stepYMap) I.sVar
          (.var I.stageIdxVar)
        have h5 := sigmaB0MaxStrVar_substStr I.boardForm 1 I.stepXMap
        have h6 := sigmaB0MaxStrVar_substNum (I.boardForm.substStr 1 I.stepXMap) I.sVar
          (.add (.var I.stageIdxVar) .one)
        have h7 := sigmaB0MaxStrVar_substStr I.boardForm 2 I.termYMap
        have h8 := sigmaB0MaxStrVar_substNum (I.boardForm.substStr 2 I.termYMap) I.sVar I.stageBound
        have hbf := I.boardForm_str02; have him := I.initXMap_str0
        have hsx := I.stepXMap_str01; have hsy := I.stepYMap_str02; have hty := I.termYMap_str01
        have hsb := I.stageBound_str0
        simp only [numTermMaxStrVar, hsb] at h2 h4 h6 h8
        dsimp only [LIAC0Instance.verForm]
        simp only [sigmaB0MaxStrVar, numTermMaxStrVar, hsb]
        omega
      have hsp := sigmaB0MaxStrVar_substPair12 I.verForm I.xLen I.yLen I.xLen_str0 I.yLen_str0 hvf
      dsimp only [verPacked]
      simp only [sigmaB0MaxStrVar, numTermMaxStrVar, I.xLen_str0, I.yLen_str0]
      omega }

/-- **`AC⁰` Many-One Reduction `LLI ≤_{AC⁰} LI` (`lliAC0_reduces_to_liAC0`):**
Every second-order `LLIAC0Instance` reduces in `AC⁰` to `(lliAC0ToLIAC0 I).toSearchProblem`. -/
def lliAC0_reduces_to_liAC0 (I : LLIAC0Instance) :
    AC0ManyOneReduces I.toSearchProblem (lliAC0ToLIAC0 I).toSearchProblem where
  instMap := idStrFn 0
  instMap_str0 := idStrFn_maxStrVar 0
  witMap := idStrFn 1
  witMap_str01 := by rw [idStrFn_maxStrVar]
  correct x y' hy' := by
    simp only [idStrFn_eval, pairStrEnv_zero, pairStrEnv_one] at hy' ⊢
    let J := lliAC0ToLIAC0 I
    change J.toSearchProblem.Sol x y' = true at hy'
    dsimp only [AC0SearchProblem.Sol, LIAC0Instance.toSearchProblem] at hy'
    have hJx : J.xLen = I.stateLen := rfl
    have hJy : J.yLen = .zero := rfl
    simp only [Bool.and_eq_true, decide_eq_true_eq, satSigmaB0, pairStrEnv_one,
      NumTerm.eval, NumTerm.evalLen, hJx, hJy, Nat.add_zero] at hy'
    have hst := fun ρ' w' =>
      numTerm_closed_eval_pair I.stateLen I.stateLen_str0 I.stateLen_closed ρ' x w'
    have hlen : y'.length = I.stateLen.eval zeroNumEnv (pairStrEnv x []) := by
      have h := hy'.2.1
      rw [show I.stateLen.evalLen zeroNumEnv (fun k => (pairStrEnv x y' k).length) =
          I.stateLen.eval zeroNumEnv (pairStrEnv x y') from rfl, hst] at h
      exact h
    let bVar := max I.stateLen.maxVar (NumTerm.zero).maxVar + 1
    let projX : SigmaB0StrDef :=
      { lenTerm := I.stateLen, bitVar := bVar, bitForm := .mem (.var bVar) 1 }
    have hprojX : projX.eval zeroNumEnv (pairStrEnv x y') = y' := by
      dsimp only [projX, SigmaB0StrDef.eval]
      have hL : I.stateLen.eval zeroNumEnv (pairStrEnv x y') = y'.length := by rw [hst, hlen]
      rw [hL]
      apply List.ext_getElem (by simp)
      intro j h1 h2
      rw [List.getElem_map, List.getElem_range]
      simp only [satSigmaB0, NumTerm.eval, NumTerm.evalLen, updateEnv_same, pairStrEnv_one,
        OracleCircuit.lookup, List.getElem?_eq_getElem h2, Option.getD_some]
    have hstr2 : sigmaB0MaxStrVar J.verForm ≤ 1 := by
      have hbf : sigmaB0MaxStrVar J.boardForm ≤ 1 := I.goodForm_str01
      have him0 : strDefMaxStrVar J.initXMap = 0 := I.initMap_str0
      have hsm0 : strDefMaxStrVar J.stepXMap ≤ 1 := I.stepMap_str01
      have hsb0 : numTermMaxStrVar J.stageBound = 0 := I.stageBound_str0
      have hsy : strDefMaxStrVar J.stepYMap = 0 := rfl
      have hty : strDefMaxStrVar J.termYMap = 0 := rfl
      have h1 := sigmaB0MaxStrVar_substStr J.boardForm 1 J.initXMap
      have h2 := sigmaB0MaxStrVar_substNum (J.boardForm.substStr 1 J.initXMap) J.sVar .zero
      have h3 := sigmaB0MaxStrVar_substStr J.boardForm 2 J.stepYMap
      have h4 := sigmaB0MaxStrVar_substNum (J.boardForm.substStr 2 J.stepYMap) J.sVar
        (.var J.stageIdxVar)
      have h5 := sigmaB0MaxStrVar_substStr J.boardForm 1 J.stepXMap
      have h6 := sigmaB0MaxStrVar_substNum (J.boardForm.substStr 1 J.stepXMap) J.sVar
        (.add (.var J.stageIdxVar) .one)
      have h7 := sigmaB0MaxStrVar_substStr J.boardForm 2 J.termYMap
      have h8 := sigmaB0MaxStrVar_substNum (J.boardForm.substStr 2 J.termYMap) J.sVar J.stageBound
      simp only [numTermMaxStrVar, hsb0, him0, hsy, hty] at h1 h2 h3 h4 h5 h6 h7 h8
      dsimp only [LIAC0Instance.verForm]
      simp only [sigmaB0MaxStrVar, numTermMaxStrVar, hsb0]
      omega
    have hsatVer : satSigmaB0 zeroNumEnv (pairStrEnv x y') J.verForm = true := by
      have hv := hy'.2.2
      rw [satSigmaB0_substPair12 J.verForm I.stateLen .zero I.stateLen_str0 rfl
        (by omega) zeroNumEnv (pairStrEnv x y')] at hv
      change satSigmaB0 zeroNumEnv
        (updateEnv (updateEnv (pairStrEnv x y') 1 (projX.eval zeroNumEnv (pairStrEnv x y'))) 2 _)
        J.verForm = true at hv
      rw [hprojX, updateEnv_pairStrEnv_one] at hv
      rw [← hv]
      exact satSigmaB0_congr_str zeroNumEnv _ _ _ fun q hq => by
        have hne : q ≠ 2 := by omega
        simp [updateEnv, hne]
    -- Translate `satSigmaB0 zeroNumEnv (pairStrEnv x y') J.verForm` to `I.exactLenVer`:
    dsimp only [AC0SearchProblem.Sol, LLIAC0Instance.toSearchProblem]
    rw [Bool.and_eq_true, decide_eq_true_eq, hst, hlen, I.sat_exactLenVer_iff]
    refine ⟨Nat.le_refl _, hlen, ?_⟩
    have hsb := fun ρ' w' =>
      numTerm_closed_eval_pair I.stageBound I.stageBound_str0 I.stageBound_closed ρ' x w'
    have hgf_sub : ∀ ρ' v w, ρ' I.sVar = v →
        satSigmaB0 ρ' (pairStrEnv x w) I.goodForm = I.good x v w := fun ρ' v w hv => by
      dsimp only [LLIAC0Instance.good]
      exact satSigmaB0_freeVarsIn_congr (pairStrEnv x w) I.goodForm [I.sVar] _ _ I.goodForm_closed
        fun q hq => by rcases List.mem_singleton.mp hq with rfl; rw [hv, updateEnv_same]
    have hgf_upd2 : ∀ ρ' w, satSigmaB0 ρ' (updateEnv (pairStrEnv x y') 2 w) I.goodForm =
        satSigmaB0 ρ' (pairStrEnv x y') I.goodForm := fun ρ' w =>
      satSigmaB0_congr_str ρ' _ _ I.goodForm fun q hq => by
        have : q ≠ 2 := by have := I.goodForm_str01; omega
        simp [updateEnv, this]
    have hinit_eval : ∀ ρ', I.initMap.eval ρ' (pairStrEnv x y') = I.init x := fun ρ' => by
      dsimp only [LLIAC0Instance.init]
      rw [strDef_eval_closed I.initMap (I.initMap_len ▸ I.stateLen_closed) I.initMap_closed
        ρ' zeroNumEnv (pairStrEnv x y')]
      exact strDef_eval_congr_str zeroNumEnv _ _ I.initMap fun q hq => by
        have : q = 0 := by rw [I.initMap_str0] at hq; omega
        subst this; rfl
    have hstep_eval : ∀ ρ' v, ρ' I.sVar = v →
        I.stepMap.eval ρ' (pairStrEnv x y') = I.step x v y' := fun ρ' v hv => by
      dsimp only [LLIAC0Instance.step, SigmaB0StrDef.eval]
      have hlenEq : I.stepMap.lenTerm.eval ρ' (pairStrEnv x y') =
          I.stepMap.lenTerm.eval (updateEnv zeroNumEnv I.sVar v) (pairStrEnv x y') := by
        rw [I.stepMap_len, hst ρ' y', hst _ y']
      rw [hlenEq]
      refine List.map_congr_left fun b _ => ?_
      exact satSigmaB0_freeVarsIn_congr (pairStrEnv x y') I.stepMap.bitForm
        [I.stepMap.bitVar, I.sVar] _ _ I.stepMap_closed fun q hq => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
          rcases hq with rfl | rfl
          · simp [updateEnv]
          · have hne : I.sVar ≠ I.stepMap.bitVar := I.stepMap_bitVar_ne.symm
            simp [updateEnv, hne, hv]
    dsimp only [LIAC0Instance.verForm] at hsatVer
    have hJsVar : J.sVar = I.sVar := rfl
    have hJbf : J.boardForm = I.goodForm := rfl
    have hJim : J.initXMap = I.initMap := rfl
    have hJsx : J.stepXMap = I.stepMap := rfl
    have hJsb : J.stageBound = I.stageBound := rfl
    rw [hJsVar, hJbf, hJim, hJsx, hJsb] at hsatVer
    simp only [satSigmaB0, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_true,
      List.any_eq_true, List.mem_range, hsb] at hsatVer
    rcases hsatVer with h0 | ⟨i, hi, hprev, hnext⟩ | ht
    · left
      rw [satSigmaB0_substNum, satSigmaB0_substStr, updateEnv_pairStrEnv_one, hinit_eval] at h0
      rw [hgf_sub _ 0 _ (by simp [NumTerm.eval, updateEnv])] at h0
      exact h0
    · right; left
      refine ⟨i, hi, ?_, ?_⟩
      · rw [satSigmaB0_substNum, satSigmaB0_substStr, hgf_upd2] at hprev
        rw [hgf_sub _ i _ (by simp [NumTerm.eval, updateEnv])] at hprev
        exact hprev
      · rw [satSigmaB0_substNum, satSigmaB0_substStr, updateEnv_pairStrEnv_one] at hnext
        have hval : (NumTerm.add (.var J.stageIdxVar) .one).eval
            (updateEnv zeroNumEnv J.stageIdxVar i) (pairStrEnv x y') = i + 1 := by
          simp [NumTerm.eval, NumTerm.evalLen, updateEnv]
        rw [hstep_eval _ (i + 1) (by rw [updateEnv_same, hval])] at hnext
        rw [hgf_sub _ (i + 1) _ (by rw [updateEnv_same, hval])] at hnext
        exact hnext
    · right; right
      rw [satSigmaB0_substNum, satSigmaB0_substStr, hgf_upd2] at ht
      rw [hgf_sub _ _ _ (by rw [updateEnv_same, hsb zeroNumEnv y'])] at ht
      exact ht

end PNP.BeckmannBussLocalImprovement
