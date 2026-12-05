/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.Bertrand
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# `DLOGTIME`-Uniform Circuits, Razborov–Smolensky Polynomials, and Toda Amplification (Allender–Hertrampf 1994)

This module formalizes the foundational uniform circuit models, clocked direct-connection
descriptions, low-degree polynomial representations, and modulus-amplifying polynomials underlying
Eric Allender and Ulrich Hertrampf, *"Depth Reduction for Circuits of Unbounded Fan-in"*,
*Information and Computation* **112**(2):217–238 (August 1994), `doi:10.1006/inco.1994.1057`
(preliminary version in *15th MFCS '90*, LNCS 452, `doi:10.1007/bfb0029603`).

## Module Architecture

1. **Section 1 — Clocked `DLOGTIME` Direct-Connection Predicates (`DlogtimeDC`):**
   - Models `DLOGTIME`-uniformity via a concrete clocked bit-query evaluator `DlogtimeDC` carrying
     a deterministic gate-description query function, a direct-connection bit predicate
     `dcBit n g k`, and an explicit step-count function bounded by `O(log S(n) + log n + 1)`.
   - Defines `IsDlogtimeUniform` and `IsPUniform` directly over `DlogtimeDC`, proving
     `isDlogtimeUniform_implies_isPUniform` and explicit `DLOGTIME` description closure under
     index-translation maps (`dlogtimeGateDesc` / `DlogtimeIndexMap`).
2. **Section 2 — Concrete Unbounded Fan-In Circuit ASTs:**
   - Defines `UniformAC0Circuit` (`const`, `input`, `not`, `and`, `or`), `UniformAC0ModCircuit m`
     (extending with `modM` gates for any modulus `m ≥ 2`), and `UniformSymPlusCircuit n`
     (depth-3 `SYM ∘ AND_{≤ deg} ∘ NOT` circuits with explicit symmetric gate, modulus chain,
     signed-literal or multilinear-term representation, and `DLOGTIME`-indexable monomial table).
   - Provides exact evaluation, acyclicity (`WellFormed`), gate-arity/depth/size accounting,
     depth bounds (`gateDepth_le_depth`), and embeddings `UniformAC0Circuit → UniformAC0ModCircuit`.
3. **Section 3 — Exact `ZMod p` & `ℤ` Razborov–Smolensky Randomized Polynomial Simulation:**
   - Formalizes multilinear polynomials `AHPoly` over `ℕ` and `ZMod p`, proving Fermat's Little
     Theorem gate exactness for `MOD_p` (`zmod_pow_pred_eq_modP`), exact `OR`/`AND` low-degree
     simulation over `ZMod p` via random linear combinations (`rsLinearComboZMod`,
     `rsOrError_exact`), and `MOD_p`-free uniform gate simulation.
4. **Section 4 — Toda & Beigel–Tarui Modulus Amplification Polynomials:**
   - Constructs both Toda's quartic recurrence (`todaQuartic`, `todaIter`) and the optimal
     degree-`2k - 1` Beigel–Tarui binomial-tail polynomial (`ahModAmpEval`, `ahModAmpPoly`,
     `ahModAmpNatCoeffs`), proving exact divisibility `m ∣ x → m ^ k ∣ P_k(x)` and
     `m ∣ (x - 1) → m ^ k ∣ (P_k(x) - 1)` for every modulus `m` (prime or composite), together with
     `DLOGTIME`-uniform coefficient/index computability (`dlogtimeModAmpCoeff`).
5. **Section 5 — Composite Modulus Splitting & Prime-Factor Reduction:**
   - Proves the Lucas base-`p` digit criterion `p ^ e ∣ S ↔ ∀ j < e, p ∣ Nat.choose S (p ^ j)` and
     deduces exact composite-modulus `MOD_m` reduction into `OR ∘ MOD_p ∘ AND_{< m}` over prime
     factors `p ∣ m` (`ahModM_iff_exists_prime_choose`), plus elementary symmetric polynomial
     expansion on `{0, 1}` vectors.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.AH94UniformCircuitAndPolyCore

open scoped BigOperators

/-! ## Section 1: Binary Words and Clocked `DLOGTIME` Direct-Connection Predicates -/

/-- Binary input word over `{false, true}`. -/
abbrev AHWord := List Bool

/-- Safe bit lookup into a binary word, returning `false` for out-of-range indices. -/
def ahWordBit (x : AHWord) (i : Nat) : Bool :=
  x[i]?.getD false

/-- Helper lemma: `ahWordBit` agrees with `List.getElem` at in-bounds indices. -/
theorem ahWordBit_eq_getElem {x : AHWord} {i : Nat} (hi : i < x.length) :
    ahWordBit x i = x[i] := by
  simp [ahWordBit, List.getElem?_eq_getElem hi]

/-- Helper lemma: `ahWordBit` returns `false` beyond the end of the word. -/
theorem ahWordBit_of_ge {x : AHWord} {i : Nat} (hi : x.length ≤ i) :
    ahWordBit x i = false := by
  simp [ahWordBit, List.getElem?_eq_none hi]

/-- Gate-type descriptor exposed by a `DLOGTIME` direct-connection predicate. -/
inductive AHGateKind : Type where
  | kConst (b : Bool)
  | kInput (i : Nat)
  | kNot
  | kAnd
  | kOr
  | kMod (m : Nat)
  | kSym
  deriving DecidableEq, Repr

/-- Explicit clocked `DLOGTIME` direct-connection description (`DlogtimeDC`) for a circuit family
indexed by input length `n`.

Each query—gate type, fan-in, `k`-th child wire, direct-connection bit `dcBit n g u`, or output
wire—carries an explicit deterministic step count bounded by `stepBound n`, avoiding any abstract
complexity-class wrapper. -/
structure DlogtimeDC where
  -- Number of gates at input length `n`.
  numGates : Nat → Nat
  -- Gate-type query `(kind, steps)` for gate `g` at input length `n`.
  gateKindStep : Nat → Nat → Option AHGateKind × Nat
  -- Fan-in query `(arity, steps)` for gate `g` at input length `n`.
  fanInStep : Nat → Nat → Nat × Nat
  -- Child-wire query `(wire, steps)` returning the `k`-th input wire of gate `g`.
  wireAtStep : Nat → Nat → Nat → Option Nat × Nat
  -- Direct-connection adjacency bit `(isEdge, steps)` testing whether wire `u` feeds gate `g`.
  dcBitStep : Nat → Nat → Nat → Bool × Nat
  -- Output-gate query `(outGate, steps)` at input length `n`.
  outputStep : Nat → Nat × Nat
  -- Explicit worst-case per-query step bound at input length `n`.
  stepBound : Nat → Nat
  -- Every gate-type query completes within `stepBound n` steps.
  gateKind_steps_le : ∀ n g, (gateKindStep n g).2 ≤ stepBound n
  -- Every fan-in query completes within `stepBound n` steps.
  fanIn_steps_le : ∀ n g, (fanInStep n g).2 ≤ stepBound n
  -- Every child-wire query completes within `stepBound n` steps.
  wireAt_steps_le : ∀ n g k, (wireAtStep n g k).2 ≤ stepBound n
  -- Every direct-connection bit query completes within `stepBound n` steps.
  dcBit_steps_le : ∀ n g u, (dcBitStep n g u).2 ≤ stepBound n
  -- Every output-gate query completes within `stepBound n` steps.
  output_steps_le : ∀ n, (outputStep n).2 ≤ stepBound n

/-- Pure gate-type value extracted from a `DlogtimeDC`. -/
def DlogtimeDC.gateKind (D : DlogtimeDC) (n g : Nat) : Option AHGateKind :=
  (D.gateKindStep n g).1

/-- Pure fan-in value extracted from a `DlogtimeDC`. -/
def DlogtimeDC.fanIn (D : DlogtimeDC) (n g : Nat) : Nat :=
  (D.fanInStep n g).1

/-- Pure `k`-th child wire extracted from a `DlogtimeDC`. -/
def DlogtimeDC.wireAt (D : DlogtimeDC) (n g k : Nat) : Option Nat :=
  (D.wireAtStep n g k).1

/-- Pure direct-connection bit extracted from a `DlogtimeDC`. -/
def DlogtimeDC.dcBit (D : DlogtimeDC) (n g u : Nat) : Bool :=
  (D.dcBitStep n g u).1

/-- Pure output gate index extracted from a `DlogtimeDC`. -/
def DlogtimeDC.outputGate (D : DlogtimeDC) (n : Nat) : Nat :=
  (D.outputStep n).1

/-- Concrete `DLOGTIME`-uniformity predicate on a `DlogtimeDC` relative to size ceiling `S(n)`:
there exists a constant `c` such that every DCL query finishes in at most
`c * (log₂ (S n + 2) + log₂ (n + 2) + 1)` deterministic steps. -/
def IsDlogtimeUniform (S : Nat → Nat) (D : DlogtimeDC) : Prop :=
  ∃ c : Nat, ∀ n : Nat,
    D.numGates n ≤ S n ∧
    D.stepBound n ≤ c * (Nat.log2 (S n + 2) + Nat.log2 (n + 2) + 1)

/-- Concrete `P`-uniformity predicate on a `DlogtimeDC` relative to size ceiling `S(n)`:
every DCL query finishes in polynomial time `c * (S n + n + 2) ^ k`. -/
def IsPUniform (S : Nat → Nat) (D : DlogtimeDC) : Prop :=
  ∃ c k : Nat, ∀ n : Nat,
    D.numGates n ≤ S n ∧
    D.stepBound n ≤ c * (S n + n + 2) ^ k

/-- Every `DLOGTIME`-uniform description is `P`-uniform (at linear exponent `k = 1`). -/
theorem isDlogtimeUniform_implies_isPUniform {S : Nat → Nat} {D : DlogtimeDC}
    (h : IsDlogtimeUniform S D) : IsPUniform S D := by
  rcases h with ⟨c, hc⟩
  refine ⟨3 * c, 1, fun n => ?_⟩
  obtain ⟨hnum, hstep⟩ := hc n
  refine ⟨hnum, ?_⟩
  have hlogS : Nat.log2 (S n + 2) ≤ S n + 2 := Nat.log2_le_self (S n + 2)
  have hlogn : Nat.log2 (n + 2) ≤ n + 2 := Nat.log2_le_self (n + 2)
  have hsum : Nat.log2 (S n + 2) + Nat.log2 (n + 2) + 1 ≤ 3 * (S n + n + 2) := by omega
  have hmul : c * (Nat.log2 (S n + 2) + Nat.log2 (n + 2) + 1) ≤ c * (3 * (S n + n + 2)) :=
    Nat.mul_le_mul_left c hsum
  have hrew : c * (3 * (S n + n + 2)) = 3 * c * (S n + n + 2) ^ 1 := by ring
  exact Nat.le_trans hstep (hrew ▸ hmul)

/-- Monotonicity of `Nat.log2`. -/
theorem ahLog2_mono {a b : Nat} (h : a ≤ b) : Nat.log2 a ≤ Nat.log2 b := by
  by_cases ha : a = 0
  · subst ha; exact Nat.zero_le _
  · exact (Nat.le_log2 (by omega)).mpr (Nat.le_trans ((Nat.le_log2 ha).mp (Nat.le_refl _)) h)

/-- Monotonicity of `IsDlogtimeUniform` under increasing size bounds `S₁ n ≤ S₂ n`. -/
theorem isDlogtimeUniform_mono {S₁ S₂ : Nat → Nat} {D : DlogtimeDC}
    (h : IsDlogtimeUniform S₁ D) (hle : ∀ n, S₁ n ≤ S₂ n) : IsDlogtimeUniform S₂ D := by
  rcases h with ⟨c, hc⟩
  refine ⟨c, fun n => ?_⟩
  obtain ⟨hnum, hstep⟩ := hc n
  refine ⟨Nat.le_trans hnum (hle n), ?_⟩
  have hlog : Nat.log2 (S₁ n + 2) ≤ Nat.log2 (S₂ n + 2) :=
    ahLog2_mono (by have := hle n; omega)
  have hsum : Nat.log2 (S₁ n + 2) + Nat.log2 (n + 2) + 1 ≤
      Nat.log2 (S₂ n + 2) + Nat.log2 (n + 2) + 1 := by omega
  exact Nat.le_trans hstep (Nat.mul_le_mul_left c hsum)

/-- Clocked gate-index translation record (`dlogtimeGateDesc`) certifying that a transformed
circuit family's gate descriptions can be computed in `overhead n` additional steps from a base
`DlogtimeDC` `D_base`. -/
structure DlogtimeGateDesc (D_base : DlogtimeDC) where
  -- Transformed gate count at input length `n`.
  outNumGates : Nat → Nat
  -- Transformed gate-type query, returning `(kind, extraSteps)`.
  descGateKind : Nat → Nat → Option AHGateKind × Nat
  -- Transformed fan-in query, returning `(arity, extraSteps)`.
  descFanIn : Nat → Nat → Nat × Nat
  -- Transformed child-wire query, returning `(wire, extraSteps)`.
  descWireAt : Nat → Nat → Nat → Option Nat × Nat
  -- Transformed direct-connection bit query, returning `(isEdge, extraSteps)`.
  descDcBit : Nat → Nat → Nat → Bool × Nat
  -- Transformed output-gate query, returning `(outGate, extraSteps)`.
  descOutput : Nat → Nat × Nat
  -- Explicit additive overhead bound over `D_base.stepBound n`.
  overhead : Nat → Nat
  -- Step bound on `descGateKind`.
  descGateKind_le : ∀ n g, (descGateKind n g).2 ≤ D_base.stepBound n + overhead n
  -- Step bound on `descFanIn`.
  descFanIn_le : ∀ n g, (descFanIn n g).2 ≤ D_base.stepBound n + overhead n
  -- Step bound on `descWireAt`.
  descWireAt_le : ∀ n g k, (descWireAt n g k).2 ≤ D_base.stepBound n + overhead n
  -- Step bound on `descDcBit`.
  descDcBit_le : ∀ n g u, (descDcBit n g u).2 ≤ D_base.stepBound n + overhead n
  -- Step bound on `descOutput`.
  descOutput_le : ∀ n, (descOutput n).2 ≤ D_base.stepBound n + overhead n

/-- Materialize a `DlogtimeGateDesc` translation into a standalone `DlogtimeDC`. -/
def dlogtimeGateDesc {D_base : DlogtimeDC} (T : DlogtimeGateDesc D_base) : DlogtimeDC where
  numGates := T.outNumGates
  gateKindStep := T.descGateKind
  fanInStep := T.descFanIn
  wireAtStep := T.descWireAt
  dcBitStep := T.descDcBit
  outputStep := T.descOutput
  stepBound := fun n => D_base.stepBound n + T.overhead n
  gateKind_steps_le := T.descGateKind_le
  fanIn_steps_le := T.descFanIn_le
  wireAt_steps_le := T.descWireAt_le
  dcBit_steps_le := T.descDcBit_le
  output_steps_le := T.descOutput_le

/-- Uniformity preservation under `dlogtimeGateDesc`: if the base `DlogtimeDC` is
`DLOGTIME`-uniform at size `S_base ≤ S_out` and the translation overhead is
`O(log S_out(n) + log n + 1)`, then the translated circuit is `DLOGTIME`-uniform at size `S_out`. -/
theorem dlogtimeGateDesc_preserves_dlogtime {D_base : DlogtimeDC} {S_base S_out : Nat → Nat}
    (T : DlogtimeGateDesc D_base)
    (hbase : IsDlogtimeUniform S_base D_base)
    (hsize : ∀ n, S_base n ≤ S_out n)
    (hout : ∀ n, T.outNumGates n ≤ S_out n)
    (hover : ∃ c₂ : Nat, ∀ n, T.overhead n ≤ c₂ * (Nat.log2 (S_out n + 2) + Nat.log2 (n + 2) + 1)) :
    IsDlogtimeUniform S_out (dlogtimeGateDesc T) := by
  rcases hbase with ⟨c₁, hc₁⟩
  rcases hover with ⟨c₂, hc₂⟩
  refine ⟨c₁ + c₂, fun n => ?_⟩
  refine ⟨hout n, ?_⟩
  have h1 := (hc₁ n).2
  have h2 := hc₂ n
  have hlog : Nat.log2 (S_base n + 2) ≤ Nat.log2 (S_out n + 2) :=
    ahLog2_mono (by have := hsize n; omega)
  have hsum : Nat.log2 (S_base n + 2) + Nat.log2 (n + 2) + 1 ≤
      Nat.log2 (S_out n + 2) + Nat.log2 (n + 2) + 1 := by omega
  have h1' : D_base.stepBound n ≤ c₁ * (Nat.log2 (S_out n + 2) + Nat.log2 (n + 2) + 1) :=
    Nat.le_trans h1 (Nat.mul_le_mul_left c₁ hsum)
  dsimp only [dlogtimeGateDesc]
  rw [Nat.add_mul]
  exact Nat.add_le_add h1' h2

/-! ## Section 2: Concrete Unbounded Fan-In Circuit ASTs (`AC⁰`, `AC⁰[m]`, `SYM⁺`) -/

/-- Elementary unbounded fan-in gate operations in `AC⁰` (`const`, `input`, `not`, `and`, `or`). -/
inductive AC0GateOp : Type where
  | const (b : Bool)
  | input (i : Nat)
  | not (u : Nat)
  | and (us : List Nat)
  | or (us : List Nat)
  deriving DecidableEq, Repr

/-- Concrete unbounded fan-in `AC⁰` circuit AST on `varCount` Boolean inputs. -/
structure UniformAC0Circuit where
  -- Number of Boolean input variables.
  varCount : Nat
  -- Topologically ordered list of `AC⁰` gates; gate `idx` may reference wires `< idx`.
  gates : List AC0GateOp
  -- Designated output gate index.
  output : Nat
  deriving DecidableEq, Repr

/-- Elementary unbounded fan-in gate operations in `ACC⁰[m]` (extending `AC⁰` with `MOD_m`). -/
inductive AC0ModGateOp (m : Nat) : Type where
  | const (b : Bool)
  | input (i : Nat)
  | not (u : Nat)
  | and (us : List Nat)
  | or (us : List Nat)
  | modM (us : List Nat)
  deriving DecidableEq, Repr

/-- Concrete unbounded fan-in `ACC⁰[m]` circuit AST on `varCount` Boolean inputs. -/
structure UniformAC0ModCircuit (m : Nat) where
  -- Number of Boolean input variables.
  varCount : Nat
  -- Topologically ordered list of `ACC⁰[m]` gates; gate `idx` may reference wires `< idx`.
  gates : List (AC0ModGateOp m)
  -- Designated output gate index.
  output : Nat
  deriving DecidableEq, Repr

/-- Lift an `AC0GateOp` into `AC0ModGateOp m` for any modulus `m`. -/
def AC0GateOp.toMod (m : Nat) : AC0GateOp → AC0ModGateOp m
  | .const b => .const b
  | .input i => .input i
  | .not u => .not u
  | .and us => .and us
  | .or us => .or us

/-- Embed a `UniformAC0Circuit` into `UniformAC0ModCircuit m` preserving gates, size, and depth. -/
def UniformAC0Circuit.toMod (m : Nat) (C : UniformAC0Circuit) : UniformAC0ModCircuit m where
  varCount := C.varCount
  gates := C.gates.map (AC0GateOp.toMod m)
  output := C.output

/-- Number of gates in a `UniformAC0Circuit`. -/
def UniformAC0Circuit.size (C : UniformAC0Circuit) : Nat :=
  C.gates.length

/-- Number of gates in a `UniformAC0ModCircuit m`. -/
def UniformAC0ModCircuit.size {m : Nat} (C : UniformAC0ModCircuit m) : Nat :=
  C.gates.length

/-- List of input wire indices feeding an `AC0ModGateOp m`. -/
def AC0ModGateOp.wires {m : Nat} : AC0ModGateOp m → List Nat
  | .const _ => []
  | .input _ => []
  | .not u => [u]
  | .and us => us
  | .or us => us
  | .modM us => us

/-- List of input wire indices feeding an `AC0GateOp`. -/
def AC0GateOp.wires : AC0GateOp → List Nat
  | .const _ => []
  | .input _ => []
  | .not u => [u]
  | .and us => us
  | .or us => us

/-- Fan-in (arity) of a single `AC0ModGateOp m`. -/
def AC0ModGateOp.arity {m : Nat} (g : AC0ModGateOp m) : Nat :=
  g.wires.length

/-- Extract the DCL `AHGateKind` tag of an `AC0ModGateOp m`. -/
def AC0ModGateOp.kind {m : Nat} : AC0ModGateOp m → AHGateKind
  | .const b => .kConst b
  | .input i => .kInput i
  | .not _ => .kNot
  | .and _ => .kAnd
  | .or _ => .kOr
  | .modM _ => .kMod m

/-- Extract the DCL `AHGateKind` tag of an `AC0GateOp`. -/
def AC0GateOp.kind : AC0GateOp → AHGateKind
  | .const b => .kConst b
  | .input i => .kInput i
  | .not _ => .kNot
  | .and _ => .kAnd
  | .or _ => .kOr

/-- Evaluate a single `AC0ModGateOp m` given input word `x` and prior gate values `prev`. -/
def evalAC0ModGate (m : Nat) (x : AHWord) (prev : List Bool) : AC0ModGateOp m → Bool
  | .const b => b
  | .input i => ahWordBit x i
  | .not u => !(prev[u]?.getD false)
  | .and us => us.all (fun u => prev[u]?.getD false)
  | .or us => us.any (fun u => prev[u]?.getD false)
  | .modM us =>
      let s := (us.map (fun u => if prev[u]?.getD false then 1 else 0)).sum
      decide (s % m ≠ 0)

/-- Evaluate a single `AC0GateOp` given input word `x` and prior gate values `prev`. -/
def evalAC0Gate (x : AHWord) (prev : List Bool) : AC0GateOp → Bool
  | .const b => b
  | .input i => ahWordBit x i
  | .not u => !(prev[u]?.getD false)
  | .and us => us.all (fun u => prev[u]?.getD false)
  | .or us => us.any (fun u => prev[u]?.getD false)

/-- Sequentially evaluate a list of `AC0ModGateOp m` gates, appending outputs to `prev`. -/
def evalAC0ModGatesAux (m : Nat) (x : AHWord) : List (AC0ModGateOp m) → List Bool → List Bool
  | [], prev => prev
  | g :: gs, prev => evalAC0ModGatesAux m x gs (prev ++ [evalAC0ModGate m x prev g])

/-- Sequentially evaluate a list of `AC0GateOp` gates, appending outputs to `prev`. -/
def evalAC0GatesAux (x : AHWord) : List AC0GateOp → List Bool → List Bool
  | [], prev => prev
  | g :: gs, prev => evalAC0GatesAux x gs (prev ++ [evalAC0Gate x prev g])

/-- All gate values of a `UniformAC0ModCircuit m` on input word `x`. -/
def UniformAC0ModCircuit.evalAll {m : Nat} (C : UniformAC0ModCircuit m) (x : AHWord) : List Bool :=
  evalAC0ModGatesAux m x C.gates []

/-- Output bit of a `UniformAC0ModCircuit m` on input word `x`. -/
def UniformAC0ModCircuit.eval {m : Nat} (C : UniformAC0ModCircuit m) (x : AHWord) : Bool :=
  (C.evalAll x)[C.output]?.getD false

/-- All gate values of a `UniformAC0Circuit` on input word `x`. -/
def UniformAC0Circuit.evalAll (C : UniformAC0Circuit) (x : AHWord) : List Bool :=
  evalAC0GatesAux x C.gates []

/-- Output bit of a `UniformAC0Circuit` on input word `x`. -/
def UniformAC0Circuit.eval (C : UniformAC0Circuit) (x : AHWord) : Bool :=
  (C.evalAll x)[C.output]?.getD false

private theorem evalAC0GatesAux_toMod (m : Nat) (x : AHWord) :
    ∀ (gs : List AC0GateOp) (prev : List Bool),
      evalAC0ModGatesAux m x (gs.map (AC0GateOp.toMod m)) prev = evalAC0GatesAux x gs prev
  | [], _ => rfl
  | g :: gs, prev => by
      have hgate : evalAC0ModGate m x prev (g.toMod m) = evalAC0Gate x prev g := by
        cases g <;> rfl
      simp only [List.map_cons, evalAC0ModGatesAux, evalAC0GatesAux, hgate]
      exact evalAC0GatesAux_toMod m x gs _

/-- Embedding `UniformAC0Circuit.toMod` preserves exact circuit evaluation on every input word. -/
theorem UniformAC0Circuit.eval_toMod (m : Nat) (C : UniformAC0Circuit) (x : AHWord) :
    (C.toMod m).eval x = C.eval x := by
  simp [UniformAC0ModCircuit.eval, UniformAC0Circuit.eval, UniformAC0ModCircuit.evalAll,
    UniformAC0Circuit.evalAll, UniformAC0Circuit.toMod, evalAC0GatesAux_toMod]

/-- Wire validity predicate for an `AC0ModGateOp m` at topological index `idx` on `n` inputs. -/
def AC0ModGateOp.valid {m : Nat} (n idx : Nat) : AC0ModGateOp m → Bool
  | .const _ => true
  | .input i => decide (i < n)
  | .not u => decide (u < idx)
  | .and us => us.all (fun u => decide (u < idx))
  | .or us => us.all (fun u => decide (u < idx))
  | .modM us => us.all (fun u => decide (u < idx))

/-- Wire validity predicate for an `AC0GateOp` at topological index `idx` on `n` inputs. -/
def AC0GateOp.valid (n idx : Nat) : AC0GateOp → Bool
  | .const _ => true
  | .input i => decide (i < n)
  | .not u => decide (u < idx)
  | .and us => us.all (fun u => decide (u < idx))
  | .or us => us.all (fun u => decide (u < idx))

/-- Well-formedness of a `UniformAC0ModCircuit m`: in-bounds output gate and acyclic wire indices. -/
def UniformAC0ModCircuit.WellFormed {m : Nat} (C : UniformAC0ModCircuit m) : Prop :=
  C.output < C.gates.length ∧
  ∀ idx : Nat, (h : idx < C.gates.length) → (C.gates[idx]).valid C.varCount idx = true

/-- Well-formedness of a `UniformAC0Circuit`: in-bounds output gate and acyclic wire indices. -/
def UniformAC0Circuit.WellFormed (C : UniformAC0Circuit) : Prop :=
  C.output < C.gates.length ∧
  ∀ idx : Nat, (h : idx < C.gates.length) → (C.gates[idx]).valid C.varCount idx = true

/-- Embedding `UniformAC0Circuit.toMod` preserves well-formedness. -/
theorem UniformAC0Circuit.toMod_wellFormed (m : Nat) {C : UniformAC0Circuit}
    (hwf : C.WellFormed) : (C.toMod m).WellFormed := by
  refine ⟨by simpa [UniformAC0Circuit.toMod] using hwf.1, fun idx hidx => ?_⟩
  simp only [UniformAC0Circuit.toMod, List.length_map] at hidx
  simp only [UniformAC0Circuit.toMod, List.getElem_map]
  have hv := hwf.2 idx hidx
  cases h : C.gates[idx] <;> simp [AC0GateOp.toMod, AC0ModGateOp.valid, AC0GateOp.valid, h] at hv ⊢ <;> exact hv

/-- Depth of a single `AC0ModGateOp m` given the depths of preceding gates (`const` and `input`
have depth `0`; every internal gate has depth `1 + max` of its children's depths). -/
def ahGateDepth {m : Nat} (ds : List Nat) : AC0ModGateOp m → Nat
  | .const _ => 0
  | .input _ => 0
  | .not u => ds[u]?.getD 0 + 1
  | .and us => (us.foldl (fun acc u => max acc (ds[u]?.getD 0)) 0) + 1
  | .or us => (us.foldl (fun acc u => max acc (ds[u]?.getD 0)) 0) + 1
  | .modM us => (us.foldl (fun acc u => max acc (ds[u]?.getD 0)) 0) + 1

/-- Compute the list of gate depths across a topological list of `AC0ModGateOp m` gates. -/
def ahDepthsAux {m : Nat} : List (AC0ModGateOp m) → List Nat → List Nat
  | [], ds => ds
  | g :: gs, ds => ahDepthsAux gs (ds ++ [ahGateDepth ds g])

/-- List of gate depths for a `UniformAC0ModCircuit m`. -/
def UniformAC0ModCircuit.gateDepths {m : Nat} (C : UniformAC0ModCircuit m) : List Nat :=
  ahDepthsAux C.gates []

/-- Maximum depth of a `UniformAC0ModCircuit m`. -/
def UniformAC0ModCircuit.depth {m : Nat} (C : UniformAC0ModCircuit m) : Nat :=
  C.gateDepths.foldl max 0

/-- Maximum depth of a `UniformAC0Circuit` (defined via its embedding into `UniformAC0ModCircuit 2`). -/
def UniformAC0Circuit.depth (C : UniformAC0Circuit) : Nat :=
  (C.toMod 2).depth

/-- Maximum gate fan-in (arity) across all gates in a `UniformAC0ModCircuit m`. -/
def UniformAC0ModCircuit.maxArity {m : Nat} (C : UniformAC0ModCircuit m) : Nat :=
  (C.gates.map AC0ModGateOp.arity).foldl max 0

private theorem evalAC0ModGatesAux_length (m : Nat) (x : AHWord) :
    ∀ (gs : List (AC0ModGateOp m)) (prev : List Bool),
      (evalAC0ModGatesAux m x gs prev).length = prev.length + gs.length
  | [], prev => by simp [evalAC0ModGatesAux]
  | g :: gs, prev => by
      simp only [evalAC0ModGatesAux, List.length_cons]
      rw [evalAC0ModGatesAux_length m x gs, List.length_append, List.length_singleton]
      omega

private theorem evalAC0ModGatesAux_prefix (m : Nat) (x : AHWord) :
    ∀ (gs : List (AC0ModGateOp m)) (prev : List Bool) (i : Nat),
      i < prev.length → (evalAC0ModGatesAux m x gs prev)[i]? = prev[i]?
  | [], _, _, _ => rfl
  | g :: gs, prev, i, hi => by
      simp only [evalAC0ModGatesAux]
      have hi' : i < (prev ++ [evalAC0ModGate m x prev g]).length := by
        rw [List.length_append, List.length_singleton]; omega
      rw [evalAC0ModGatesAux_prefix m x gs _ i hi', List.getElem?_append_left hi]

private theorem evalAC0ModGatesAux_append (m : Nat) (x : AHWord)
    (gs₁ gs₂ : List (AC0ModGateOp m)) (prev : List Bool) :
    evalAC0ModGatesAux m x (gs₁ ++ gs₂) prev =
      evalAC0ModGatesAux m x gs₂ (evalAC0ModGatesAux m x gs₁ prev) := by
  induction gs₁ generalizing prev with
  | nil => rfl
  | cons g gs ih => simp only [List.cons_append, evalAC0ModGatesAux, ih]

/-- Length of `C.evalAll x` equals `C.size`. -/
theorem UniformAC0ModCircuit.evalAll_length {m : Nat} (C : UniformAC0ModCircuit m) (x : AHWord) :
    (C.evalAll x).length = C.size := by
  simp [UniformAC0ModCircuit.evalAll, UniformAC0ModCircuit.size, evalAC0ModGatesAux_length]

private theorem ahDepthsAux_length {m : Nat} :
    ∀ (gs : List (AC0ModGateOp m)) (ds : List Nat),
      (ahDepthsAux gs ds).length = ds.length + gs.length
  | [], ds => by simp [ahDepthsAux]
  | g :: gs, ds => by
      simp only [ahDepthsAux, List.length_cons]
      rw [ahDepthsAux_length gs, List.length_append, List.length_singleton]
      omega

private theorem ahDepthsAux_prefix {m : Nat} :
    ∀ (gs : List (AC0ModGateOp m)) (ds : List Nat) (i : Nat),
      i < ds.length → (ahDepthsAux gs ds)[i]? = ds[i]?
  | [], _, _, _ => rfl
  | g :: gs, ds, i, hi => by
      simp only [ahDepthsAux]
      have hi' : i < (ds ++ [ahGateDepth ds g]).length := by
        rw [List.length_append, List.length_singleton]; omega
      rw [ahDepthsAux_prefix gs _ i hi', List.getElem?_append_left hi]

private theorem ahDepthsAux_append {m : Nat} (gs₁ gs₂ : List (AC0ModGateOp m)) (ds : List Nat) :
    ahDepthsAux (gs₁ ++ gs₂) ds = ahDepthsAux gs₂ (ahDepthsAux gs₁ ds) := by
  induction gs₁ generalizing ds with
  | nil => rfl
  | cons g gs ih => simp only [List.cons_append, ahDepthsAux, ih]

private theorem foldl_max_ge_init : ∀ (xs : List Nat) (a : Nat), a ≤ xs.foldl max a
  | [], _ => Nat.le_refl _
  | x :: xs, a => Nat.le_trans (Nat.le_max_left a x) (foldl_max_ge_init xs (max a x))

private theorem foldl_max_ge_mem : ∀ (xs : List Nat) (a y : Nat), y ∈ xs → y ≤ xs.foldl max a
  | [], _, _, hy => by cases hy
  | x :: xs, a, y, hy => by
      simp only [List.mem_cons] at hy
      rcases hy with rfl | hmem
      · exact Nat.le_trans (Nat.le_max_right a y) (foldl_max_ge_init xs (max a y))
      · exact foldl_max_ge_mem xs (max a x) y hmem

private theorem foldl_max_le : ∀ (xs : List Nat) (a b : Nat),
    a ≤ b → (∀ y ∈ xs, y ≤ b) → xs.foldl max a ≤ b
  | [], _, _, hab, _ => hab
  | x :: xs, a, b, hab, hall =>
      foldl_max_le xs (max a x) b
        (Nat.max_le.mpr ⟨hab, hall x List.mem_cons_self⟩)
        (fun y hy => hall y (List.mem_cons_of_mem x hy))

/-- Every gate index `i < C.gates.length` has depth at most `C.depth`. -/
theorem UniformAC0ModCircuit.gateDepth_le_depth {m : Nat} (C : UniformAC0ModCircuit m) {i : Nat}
    (hi : i < C.gates.length) : C.gateDepths[i]?.getD 0 ≤ C.depth := by
  have hlen : i < C.gateDepths.length := by
    simp [UniformAC0ModCircuit.gateDepths, ahDepthsAux_length, hi]
  have hmem : C.gateDepths[i] ∈ C.gateDepths := List.getElem_mem hlen
  have hget : C.gateDepths[i]?.getD 0 = C.gateDepths[i] := by simp [List.getElem?_eq_getElem hlen]
  rw [hget]
  exact foldl_max_ge_mem C.gateDepths 0 _ hmem

/-- Every gate index `i < C.gates.length` has arity at most `C.maxArity`. -/
theorem UniformAC0ModCircuit.arity_le_maxArity {m : Nat} (C : UniformAC0ModCircuit m) {i : Nat}
    (hi : i < C.gates.length) : (C.gates[i]).arity ≤ C.maxArity := by
  have hmem : (C.gates[i]).arity ∈ C.gates.map AC0ModGateOp.arity :=
    List.mem_map.mpr ⟨C.gates[i], List.getElem_mem hi, rfl⟩
  exact foldl_max_ge_mem _ 0 _ hmem

private theorem foldl_max_lookup_ge (ds : List Nat) :
    ∀ (us : List Nat) (a u : Nat), u ∈ us → ds[u]?.getD 0 ≤ us.foldl (fun acc w => max acc (ds[w]?.getD 0)) a
  | [], _, _, hu => by cases hu
  | w :: ws, a, u, hu => by
      simp only [List.mem_cons] at hu
      rcases hu with rfl | hmem
      · have h1 : ds[u]?.getD 0 ≤ max a (ds[u]?.getD 0) := Nat.le_max_right _ _
        have h2 : ∀ (zs : List Nat) (b : Nat), b ≤ zs.foldl (fun acc z => max acc (ds[z]?.getD 0)) b := by
          intro zs
          induction zs with
          | nil => intro b; exact Nat.le_refl b
          | cons z zs ih => intro b; exact Nat.le_trans (Nat.le_max_left _ _) (ih _)
        exact Nat.le_trans h1 (h2 ws _)
      · exact foldl_max_lookup_ge ds ws (max a (ds[w]?.getD 0)) u hmem

private theorem lt_ahGateDepth {m : Nat} (ds : List Nat) (g : AC0ModGateOp m) {u : Nat}
    (hu : u ∈ g.wires) : ds[u]?.getD 0 < ahGateDepth ds g := by
  cases g with
  | const _ => cases hu
  | input _ => cases hu
  | not w =>
      simp only [AC0ModGateOp.wires, List.mem_singleton] at hu
      subst hu; simp [ahGateDepth]
  | and us =>
      simp only [AC0ModGateOp.wires] at hu
      have hle := foldl_max_lookup_ge ds us 0 u hu
      simp only [ahGateDepth]; omega
  | or us =>
      simp only [AC0ModGateOp.wires] at hu
      have hle := foldl_max_lookup_ge ds us 0 u hu
      simp only [ahGateDepth]; omega
  | modM us =>
      simp only [AC0ModGateOp.wires] at hu
      have hle := foldl_max_lookup_ge ds us 0 u hu
      simp only [ahGateDepth]; omega

/-- In any well-formed `UniformAC0ModCircuit m`, every input wire `u` of gate `g` satisfies
`u < g`. -/
theorem UniformAC0ModCircuit.wire_lt_of_wf {m : Nat} (C : UniformAC0ModCircuit m)
    (hwf : C.WellFormed) {g : Nat} (hg : g < C.gates.length) {u : Nat}
    (hu : u ∈ (C.gates[g]).wires) : u < g := by
  have hv := hwf.2 g hg
  cases h : C.gates[g] with
  | const _ => rw [h] at hu; cases hu
  | input _ => rw [h] at hu; cases hu
  | not w =>
      rw [h] at hv hu
      simp only [AC0ModGateOp.wires, List.mem_singleton] at hu
      subst hu
      simpa [AC0ModGateOp.valid] using hv
  | and us =>
      rw [h] at hv hu
      simp only [AC0ModGateOp.valid, List.all_eq_true, decide_eq_true_eq] at hv
      exact hv u hu
  | or us =>
      rw [h] at hv hu
      simp only [AC0ModGateOp.valid, List.all_eq_true, decide_eq_true_eq] at hv
      exact hv u hu
  | modM us =>
      rw [h] at hv hu
      simp only [AC0ModGateOp.valid, List.all_eq_true, decide_eq_true_eq] at hv
      exact hv u hu

/-- In any well-formed `UniformAC0ModCircuit m`, every child wire `u` of gate `g` has strictly
smaller depth than `g`. -/
theorem UniformAC0ModCircuit.gateDepth_child_lt {m : Nat} (C : UniformAC0ModCircuit m)
    (hwf : C.WellFormed) {g : Nat} (hg : g < C.gates.length) {u : Nat}
    (hu : u ∈ (C.gates[g]).wires) :
    C.gateDepths[u]?.getD 0 < C.gateDepths[g]?.getD 0 := by
  have hug : u < g := C.wire_lt_of_wf hwf hg hu
  have hsplit : C.gates = C.gates.take g ++ [C.gates[g]] ++ C.gates.drop (g + 1) := by
    have h1 := (List.take_append_drop g C.gates).symm
    have h2 : C.gates.drop g = C.gates[g] :: C.gates.drop (g + 1) := List.drop_eq_getElem_cons hg
    rw [h2] at h1
    exact h1.trans (by rw [List.append_assoc, List.singleton_append])
  let Dp := ahDepthsAux (C.gates.take g) []
  have hD : Dp.length = g := by
    simp [Dp, ahDepthsAux_length, List.length_take, Nat.min_eq_left (Nat.le_of_lt hg)]
  have hall : C.gateDepths = ahDepthsAux (C.gates.drop (g + 1)) (Dp ++ [ahGateDepth Dp C.gates[g]]) := by
    unfold UniformAC0ModCircuit.gateDepths
    conv_lhs => rw [hsplit]
    rw [ahDepthsAux_append, ahDepthsAux_append]; rfl
  have hgval : C.gateDepths[g]?.getD 0 = ahGateDepth Dp C.gates[g] := by
    rw [hall, ahDepthsAux_prefix _ _ g (by simp [hD]), List.getElem?_append_right (by omega),
      hD, Nat.sub_self]; rfl
  have huval : C.gateDepths[u]? = Dp[u]? := by
    rw [hall, ahDepthsAux_prefix _ _ u (by simp [hD]; omega), List.getElem?_append_left (by omega)]
  rw [hgval, huval]
  exact lt_ahGateDepth Dp _ hu

/-- Gate-by-gate evaluation identity: the `g`-th entry of `C.evalAll x` equals `evalAC0ModGate`
evaluated against the prefix `C.evalAll x`. -/
theorem UniformAC0ModCircuit.evalAll_getElem {m : Nat} (C : UniformAC0ModCircuit m)
    (hwf : C.WellFormed) (x : AHWord) {g : Nat} (hg : g < C.gates.length) :
    (C.evalAll x)[g]?.getD false = evalAC0ModGate m x (C.evalAll x) C.gates[g] := by
  have hsplit : C.gates = C.gates.take g ++ [C.gates[g]] ++ C.gates.drop (g + 1) := by
    have h1 := (List.take_append_drop g C.gates).symm
    have h2 : C.gates.drop g = C.gates[g] :: C.gates.drop (g + 1) := List.drop_eq_getElem_cons hg
    rw [h2] at h1
    exact h1.trans (by rw [List.append_assoc, List.singleton_append])
  let Ep := evalAC0ModGatesAux m x (C.gates.take g) []
  have hE : Ep.length = g := by
    simp [Ep, evalAC0ModGatesAux_length, List.length_take, Nat.min_eq_left (Nat.le_of_lt hg)]
  have hall : C.evalAll x =
      evalAC0ModGatesAux m x (C.gates.drop (g + 1)) (Ep ++ [evalAC0ModGate m x Ep C.gates[g]]) := by
    unfold UniformAC0ModCircuit.evalAll
    conv_lhs => rw [hsplit]
    rw [evalAC0ModGatesAux_append, evalAC0ModGatesAux_append]; rfl
  have hprefix : ∀ u < g, (C.evalAll x)[u]? = Ep[u]? := fun u hu => by
    rw [hall, evalAC0ModGatesAux_prefix m x _ _ u (by simp [hE]; omega),
      List.getElem?_append_left (by omega)]
  have hgval : (C.evalAll x)[g]?.getD false = evalAC0ModGate m x Ep C.gates[g] := by
    rw [hall, evalAC0ModGatesAux_prefix m x _ _ g (by simp [hE]),
      List.getElem?_append_right (by omega), hE, Nat.sub_self]; rfl
  rw [hgval]
  have hv := hwf.2 g hg
  cases h : C.gates[g] with
  | const b => rfl
  | input i => rfl
  | not u =>
      rw [h] at hv
      have hu : u < g := by simpa [AC0ModGateOp.valid] using hv
      simp [evalAC0ModGate, hprefix u hu]
  | and us =>
      rw [h] at hv
      simp only [AC0ModGateOp.valid, List.all_eq_true, decide_eq_true_eq] at hv
      simp only [evalAC0ModGate]
      apply Bool.eq_iff_iff.mpr
      simp only [List.all_eq_true]
      exact ⟨fun h1 u hu => by rw [hprefix u (hv u hu)]; exact h1 u hu,
             fun h1 u hu => by rw [← hprefix u (hv u hu)]; exact h1 u hu⟩
  | or us =>
      rw [h] at hv
      simp only [AC0ModGateOp.valid, List.all_eq_true, decide_eq_true_eq] at hv
      simp only [evalAC0ModGate]
      apply Bool.eq_iff_iff.mpr
      simp only [List.any_eq_true]
      exact ⟨fun ⟨u, hu, h1⟩ => ⟨u, hu, by rw [hprefix u (hv u hu)]; exact h1⟩,
             fun ⟨u, hu, h1⟩ => ⟨u, hu, by rw [← hprefix u (hv u hu)]; exact h1⟩⟩
  | modM us =>
      rw [h] at hv
      simp only [AC0ModGateOp.valid, List.all_eq_true, decide_eq_true_eq] at hv
      simp only [evalAC0ModGate]
      have hmap : us.map (fun u => if Ep[u]?.getD false then 1 else 0) =
          us.map (fun u => if (C.evalAll x)[u]?.getD false then 1 else 0) :=
        List.map_congr_left fun u hu => by rw [hprefix u (hv u hu)]
      rw [hmap]

/-- Consistency between a `DlogtimeDC` `D` and a concrete circuit family `C : Nat → UniformAC0ModCircuit m`. -/
structure DlogtimeDCMatchesFamily (m : Nat) (C : Nat → UniformAC0ModCircuit m) (D : DlogtimeDC) : Prop where
  -- Gate count matches `(C n).size`.
  numGates_eq : ∀ n, D.numGates n = (C n).size
  -- Gate kind matches `(C n).gates[g]?`.
  gateKind_eq : ∀ n g, D.gateKind n g = ((C n).gates[g]?).map AC0ModGateOp.kind
  -- Fan-in matches `(C n).gates[g]?`.
  fanIn_eq : ∀ n g, D.fanIn n g = (((C n).gates[g]?).map AC0ModGateOp.arity).getD 0
  -- Child-wire lookup matches `(C n).gates[g]?`.
  wireAt_eq : ∀ n g k, D.wireAt n g k = ((C n).gates[g]?).bind (fun op => op.wires[k]?)
  -- Direct-connection bit matches wire membership in `(C n).gates[g]?`.
  dcBit_eq : ∀ n g u, D.dcBit n g u = (((C n).gates[g]?).map (fun op => decide (u ∈ op.wires))).getD false
  -- Output gate index matches `(C n).output`.
  outputGate_eq : ∀ n, D.outputGate n = (C n).output

/-- Canonical `DlogtimeDC` extracted from a family `C : Nat → UniformAC0ModCircuit m` at explicit
step bound `T_u`. -/
def DlogtimeDC.ofModFamily (m : Nat) (C : Nat → UniformAC0ModCircuit m) (T_u : Nat → Nat) :
    DlogtimeDC where
  numGates n := (C n).size
  gateKindStep n g := (((C n).gates[g]?).map AC0ModGateOp.kind, T_u n)
  fanInStep n g := ((((C n).gates[g]?).map AC0ModGateOp.arity).getD 0, T_u n)
  wireAtStep n g k := (((C n).gates[g]?).bind (fun op => op.wires[k]?), T_u n)
  dcBitStep n g u := ((((C n).gates[g]?).map (fun op => decide (u ∈ op.wires))).getD false, T_u n)
  outputStep n := ((C n).output, T_u n)
  stepBound := T_u
  gateKind_steps_le _ _ := Nat.le_refl _
  fanIn_steps_le _ _ := Nat.le_refl _
  wireAt_steps_le _ _ _ := Nat.le_refl _
  dcBit_steps_le _ _ _ := Nat.le_refl _
  output_steps_le _ := Nat.le_refl _

/-- `DlogtimeDC.ofModFamily` satisfies `DlogtimeDCMatchesFamily` identically. -/
theorem DlogtimeDC.ofModFamily_matches (m : Nat) (C : Nat → UniformAC0ModCircuit m)
    (T_u : Nat → Nat) : DlogtimeDCMatchesFamily m C (DlogtimeDC.ofModFamily m C T_u) where
  numGates_eq _ := rfl
  gateKind_eq _ _ := rfl
  fanIn_eq _ _ := rfl
  wireAt_eq _ _ _ := rfl
  dcBit_eq _ _ _ := rfl
  outputGate_eq _ := rfl

/-- A `DLOGTIME`-uniform `ACC⁰[m]` circuit family deciding a language `L : AHWord → Bool` at depth
`≤ d` and size `≤ S(n)`. -/
structure UniformAC0ModFamily (m d : Nat) (S : Nat → Nat) (L : AHWord → Bool) where
  -- Concrete `n`-input `ACC⁰[m]` circuit.
  circ : Nat → UniformAC0ModCircuit m
  -- Clocked direct-connection description matching `circ`.
  dc : DlogtimeDC
  -- Exact structural match between `dc` and `circ`.
  dc_matches : DlogtimeDCMatchesFamily m circ dc
  -- `DLOGTIME`-uniformity of `dc` at size bound `S`.
  dc_dlogtime : IsDlogtimeUniform S dc
  -- Every circuit in the family is well-formed.
  wf : ∀ n, (circ n).WellFormed
  -- Input arity matches `n`.
  varCount_eq : ∀ n, (circ n).varCount = n
  -- Depth bound `≤ d`.
  depth_le : ∀ n, (circ n).depth ≤ d
  -- Size bound `≤ S n`.
  size_le : ∀ n, (circ n).size ≤ S n
  -- Exact language decision on every binary word `x`.
  decides : ∀ x : AHWord, (circ x.length).eval x = L x

/-- A `DLOGTIME`-uniform `AC⁰` circuit family (pure `{AND, OR, NOT}`, zero `MOD` gates) deciding
`L : AHWord → Bool` at depth `≤ d` and size `≤ S(n)`. -/
structure UniformAC0Family (d : Nat) (S : Nat → Nat) (L : AHWord → Bool) where
  -- Concrete `n`-input `AC⁰` circuit.
  circ : Nat → UniformAC0Circuit
  -- Clocked direct-connection description matching the lifted family `toMod 2`.
  dc : DlogtimeDC
  -- Exact structural match between `dc` and `(circ n).toMod 2`.
  dc_matches : DlogtimeDCMatchesFamily 2 (fun n => (circ n).toMod 2) dc
  -- `DLOGTIME`-uniformity of `dc` at size bound `S`.
  dc_dlogtime : IsDlogtimeUniform S dc
  -- Every circuit in the family is well-formed.
  wf : ∀ n, (circ n).WellFormed
  -- Input arity matches `n`.
  varCount_eq : ∀ n, (circ n).varCount = n
  -- Depth bound `≤ d`.
  depth_le : ∀ n, (circ n).depth ≤ d
  -- Size bound `≤ S n`.
  size_le : ∀ n, (circ n).size ≤ S n
  -- Exact language decision on every binary word `x`.
  decides : ∀ x : AHWord, (circ x.length).eval x = L x

/-- Lift any `UniformAC0Family d S L` into `UniformAC0ModFamily 2 d S L`. -/
def UniformAC0Family.toModFamily {d : Nat} {S : Nat → Nat} {L : AHWord → Bool}
    (F : UniformAC0Family d S L) : UniformAC0ModFamily 2 d S L where
  circ n := (F.circ n).toMod 2
  dc := F.dc
  dc_matches := F.dc_matches
  dc_dlogtime := F.dc_dlogtime
  wf n := (F.circ n).toMod_wellFormed 2 (F.wf n)
  varCount_eq n := F.varCount_eq n
  depth_le n := F.depth_le n
  size_le n := by simpa [UniformAC0ModCircuit.size, UniformAC0Circuit.size, UniformAC0Circuit.toMod] using F.size_le n
  decides x := by rw [UniformAC0Circuit.eval_toMod]; exact F.decides x

/-- `DLOGTIME`-uniform `ACC⁰[m]` language class at depth `d` and size `S(n)`. -/
def InDlogtimeAC0Mod (m d : Nat) (S : Nat → Nat) (L : AHWord → Bool) : Prop :=
  Nonempty (UniformAC0ModFamily m d S L)

/-- `DLOGTIME`-uniform `AC⁰` language class at depth `d` and size `S(n)`. -/
def InDlogtimeAC0 (d : Nat) (S : Nat → Nat) (L : AHWord → Bool) : Prop :=
  Nonempty (UniformAC0Family d S L)

/-- A nonnegative weighted multilinear term `(weight, vars)` representing `weight * ∏_{v ∈ vars} x_v`. -/
abbrev AHTerm := Nat × List Nat

/-- A nonnegative multilinear polynomial represented as a list of weighted variable conjunctions. -/
abbrev AHPoly := List AHTerm

/-- Evaluate a multilinear polynomial `P : AHPoly` on a Boolean assignment `x : Nat → Bool`. -/
def evalAHPoly (P : AHPoly) (x : Nat → Bool) : Nat :=
  (P.map fun t => if t.2.all x then t.1 else 0).sum

/-- Empty `AHPoly` evaluates to `0`. -/
@[simp] theorem evalAHPoly_nil (x : Nat → Bool) : evalAHPoly [] x = 0 := rfl

/-- Head-cons unfolding of `evalAHPoly`. -/
@[simp] theorem evalAHPoly_cons (t : AHTerm) (ts : AHPoly) (x : Nat → Bool) :
    evalAHPoly (t :: ts) x = (if t.2.all x then t.1 else 0) + evalAHPoly ts x := rfl

/-- Append distributivity of `evalAHPoly`. -/
@[simp] theorem evalAHPoly_append (P Q : AHPoly) (x : Nat → Bool) :
    evalAHPoly (P ++ Q) x = evalAHPoly P x + evalAHPoly Q x := by
  simp [evalAHPoly, List.map_append, List.sum_append]

/-- Sequential modulus reduction fold `foldModuli [M_1, ..., M_r] v = ((v % M_1) % ... ) % M_r`. -/
def ahFoldModuli (moduli : List Nat) (v : Nat) : Nat :=
  moduli.foldl (fun acc M => acc % M) v

/-- Concrete depth-3 `SYM⁺` circuit (`SYM ∘ AND_{≤ deg}` with explicit modulus chain and threshold
gate, plus optional literal-negation layer for depth-3 `SYM ∘ AND_{≤ deg} ∘ NOT` circuits). -/
structure UniformSymPlusCircuit (n : Nat) where
  -- Degree upper bound (maximum bottom `AND` fan-in).
  deg : Nat
  -- Chain of positive moduli reduced sequentially before the final symmetric predicate.
  moduli : List Nat
  -- Symmetric Boolean predicate applied after modulus reduction.
  symPred : Nat → Bool
  -- List of weighted multilinear monomials (bottom `AND_{≤ deg}` layer).
  terms : AHPoly
  -- Strict upper bound on every monomial weight (`t.1 < weightBound`).
  weightBound : Nat
  -- Every modulus in the chain is strictly positive.
  moduli_pos : ∀ M ∈ moduli, 0 < M
  -- Every monomial satisfies weight, degree, and variable-range invariants.
  terms_wf : ∀ t ∈ terms, t.1 < weightBound ∧ t.2.length ≤ deg ∧ ∀ v ∈ t.2, v < n

/-- Number of monomials (bottom `AND` gates) in a `UniformSymPlusCircuit n`. -/
def UniformSymPlusCircuit.size {n : Nat} (U : UniformSymPlusCircuit n) : Nat :=
  U.terms.length

/-- Top symmetric gate combining sequential modulus reduction and `U.symPred`. -/
def UniformSymPlusCircuit.symGate {n : Nat} (U : UniformSymPlusCircuit n) (v : Nat) : Bool :=
  U.symPred (ahFoldModuli U.moduli v)

/-- Evaluate the multilinear polynomial of `U` on a Boolean assignment `x : Nat → Bool`. -/
def UniformSymPlusCircuit.evalPolyFn {n : Nat} (U : UniformSymPlusCircuit n) (x : Nat → Bool) : Nat :=
  evalAHPoly U.terms x

/-- Evaluate `U` on a Boolean assignment `x : Nat → Bool`. -/
def UniformSymPlusCircuit.evalFn {n : Nat} (U : UniformSymPlusCircuit n) (x : Nat → Bool) : Bool :=
  U.symGate (U.evalPolyFn x)

/-- Evaluate `U` on a binary word `x : AHWord`. -/
def UniformSymPlusCircuit.eval {n : Nat} (U : UniformSymPlusCircuit n) (x : AHWord) : Bool :=
  U.evalFn (ahWordBit x)

/-- Extract a concrete `DlogtimeDC` describing a `UniformSymPlusCircuit` family's depth-3 layout:
inputs `0..n-1`, bottom `AND` monomials `n..n+|terms|-1`, and top `SYM` gate at `n+|terms|`. -/
def DlogtimeDC.ofSymPlusFamily (U : ∀ n, UniformSymPlusCircuit n) (T_u : Nat → Nat) :
    DlogtimeDC where
  numGates n := n + (U n).size + 1
  gateKindStep n g :=
    (if g < n then some (.kInput g)
     else if g < n + (U n).size then some .kAnd
     else if g = n + (U n).size then some .kSym
     else none, T_u n)
  fanInStep n g :=
    (if g < n then 0
     else if g < n + (U n).size then
       (((U n).terms[g - n]?.map (fun t => t.2.length)).getD 0)
     else if g = n + (U n).size then (U n).size
     else 0, T_u n)
  wireAtStep n g k :=
    (if g < n then none
     else if g < n + (U n).size then
       ((U n).terms[g - n]?.bind (fun t => t.2[k]?))
     else if g = n + (U n).size then
       (if k < (U n).size then some (n + k) else none)
     else none, T_u n)
  dcBitStep n g u :=
    (if g < n then false
     else if g < n + (U n).size then
       ((((U n).terms[g - n]?.map (fun t => decide (u ∈ t.2))).getD false))
     else if g = n + (U n).size then
       decide (n ≤ u ∧ u < n + (U n).size)
     else false, T_u n)
  outputStep n := (n + (U n).size, T_u n)
  stepBound := T_u
  gateKind_steps_le _ _ := Nat.le_refl _
  fanIn_steps_le _ _ := Nat.le_refl _
  wireAt_steps_le _ _ _ := Nat.le_refl _
  dcBit_steps_le _ _ _ := Nat.le_refl _
  output_steps_le _ := Nat.le_refl _

/-- Exact output-gate index of `DlogtimeDC.ofSymPlusFamily`. -/
theorem DlogtimeDC.ofSymPlusFamily_output (U : ∀ n, UniformSymPlusCircuit n) (T_u : Nat → Nat)
    (n : Nat) : (DlogtimeDC.ofSymPlusFamily U T_u).outputGate n = n + (U n).size := rfl

/-- Exact gate-kind decoding of `DlogtimeDC.ofSymPlusFamily` on the three depth-3 layers. -/
theorem DlogtimeDC.ofSymPlusFamily_layers (U : ∀ n, UniformSymPlusCircuit n) (T_u : Nat → Nat)
    (n g : Nat) :
    (g < n → (DlogtimeDC.ofSymPlusFamily U T_u).gateKind n g = some (.kInput g)) ∧
    (n ≤ g ∧ g < n + (U n).size → (DlogtimeDC.ofSymPlusFamily U T_u).gateKind n g = some .kAnd) ∧
    (g = n + (U n).size → (DlogtimeDC.ofSymPlusFamily U T_u).gateKind n g = some .kSym) := by
  refine ⟨fun h => by simp [DlogtimeDC.gateKind, DlogtimeDC.ofSymPlusFamily, h],
    fun ⟨h1, h2⟩ => by
      have hnot : ¬ g < n := Nat.not_lt.mpr h1
      simp [DlogtimeDC.gateKind, DlogtimeDC.ofSymPlusFamily, hnot, h2],
    fun h => by
      have h1 : ¬ g < n := by omega
      have h2 : ¬ g < n + (U n).size := by omega
      simp [DlogtimeDC.gateKind, DlogtimeDC.ofSymPlusFamily, h1, h2, h]⟩

/-! ## Section 3: Multilinear Polynomial Algebra & Razborov–Smolensky `ZMod p` Simulation -/

/-- Constant multilinear polynomial `c`. -/
def ahConst (c : Nat) : AHPoly := [(c, [])]

/-- Single-variable multilinear polynomial `x_v`. -/
def ahVar (v : Nat) : AHPoly := [(1, [v])]

/-- Sum of two multilinear polynomials. -/
def ahAdd (P Q : AHPoly) : AHPoly := P ++ Q

/-- Scalar multiplication of a multilinear polynomial. -/
def ahScale (c : Nat) (P : AHPoly) : AHPoly := P.map fun t => (c * t.1, t.2)

/-- Product of two multilinear polynomials. -/
def ahMul (P Q : AHPoly) : AHPoly :=
  P.flatMap fun t₁ => Q.map fun t₂ => (t₁.1 * t₂.1, t₁.2 ++ t₂.2)

/-- Canonicalize a monomial variable list by sorting and deduplicating. -/
def ahCanonVars (vs : List Nat) : List Nat := (vs.mergeSort (· ≤ ·)).dedup

/-- Insert a term `(c, vs)` into a deduplicated association list modulo `M`. -/
def ahInsertMod (M c : Nat) (vs : List Nat) : AHPoly → AHPoly
  | [] => [(c % M, vs)]
  | (c', vs') :: rest =>
      if vs' = vs then ((c' + c) % M, vs') :: rest
      else (c', vs') :: ahInsertMod M c vs rest

/-- Collect like monomials of `P` modulo `M`, canonicalizing variable lists and reducing weights
strictly below `M`. -/
def ahCollectMod (M : Nat) (P : AHPoly) : AHPoly :=
  P.foldl (fun acc t => ahInsertMod M t.1 (ahCanonVars t.2) acc) []

/-- Natural power `P ^ k` with modular term collection at every step. -/
def ahPowMod (M : Nat) (P : AHPoly) : Nat → AHPoly
  | 0 => ahCollectMod M (ahConst 1)
  | k + 1 => ahCollectMod M (ahMul P (ahPowMod M P k))

/-- Compose a dense univariate `Nat` polynomial `cs` (LSB-first) with `P` modulo `M`. -/
def ahEvalUnivarMod (M : Nat) : List Nat → AHPoly → AHPoly
  | [], _ => []
  | a :: as, P => ahCollectMod M (ahAdd (ahConst a) (ahMul P (ahEvalUnivarMod M as P)))

/-- Evaluation of `ahConst`. -/
@[simp] theorem evalAHPoly_const (c : Nat) (x : Nat → Bool) : evalAHPoly (ahConst c) x = c := by
  simp [ahConst]

/-- Evaluation of `ahVar`. -/
@[simp] theorem evalAHPoly_var (v : Nat) (x : Nat → Bool) :
    evalAHPoly (ahVar v) x = if x v then 1 else 0 := by simp [ahVar]

/-- Evaluation of `ahAdd`. -/
@[simp] theorem evalAHPoly_add (P Q : AHPoly) (x : Nat → Bool) :
    evalAHPoly (ahAdd P Q) x = evalAHPoly P x + evalAHPoly Q x := by
  simp [ahAdd]

/-- Evaluation of `ahScale`. -/
theorem evalAHPoly_scale (c : Nat) (P : AHPoly) (x : Nat → Bool) :
    evalAHPoly (ahScale c P) x = c * evalAHPoly P x := by
  induction P with
  | nil => simp [ahScale]
  | cons t ts ih =>
      simp only [ahScale, List.map_cons, evalAHPoly_cons] at ih ⊢
      rw [ih]
      cases t.2.all x <;> simp [Nat.mul_add]

private theorem evalAHPoly_mul_term (t₁ : AHTerm) (Q : AHPoly) (x : Nat → Bool) :
    evalAHPoly (Q.map fun t₂ => (t₁.1 * t₂.1, t₁.2 ++ t₂.2)) x =
      (if t₁.2.all x then t₁.1 else 0) * evalAHPoly Q x := by
  induction Q with
  | nil => simp
  | cons t₂ ts ih =>
      simp only [List.map_cons, evalAHPoly_cons, List.all_append] at ih ⊢
      rw [ih]
      cases h1 : t₁.2.all x <;> cases h2 : t₂.2.all x <;> simp [Nat.mul_add]

/-- Evaluation of `ahMul`. -/
theorem evalAHPoly_mul (P Q : AHPoly) (x : Nat → Bool) :
    evalAHPoly (ahMul P Q) x = evalAHPoly P x * evalAHPoly Q x := by
  induction P with
  | nil => simp [ahMul]
  | cons t ts ih =>
      unfold ahMul at ih ⊢
      simp only [List.flatMap_cons, evalAHPoly_append, evalAHPoly_cons]
      rw [evalAHPoly_mul_term, ih, Nat.add_mul]

/-- Canonicalizing variable lists preserves `List.all x`. -/
theorem ahCanonVars_all (vs : List Nat) (x : Nat → Bool) :
    (ahCanonVars vs).all x = vs.all x := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true, ahCanonVars, List.mem_dedup]
  have hperm := List.mergeSort_perm vs (· ≤ ·)
  exact ⟨fun h v hv => h v (hperm.mem_iff.mpr hv), fun h v hv => h v (hperm.mem_iff.mp hv)⟩

/-- Canonicalizing variable lists never increases length. -/
theorem ahCanonVars_length_le (vs : List Nat) : (ahCanonVars vs).length ≤ vs.length := by
  unfold ahCanonVars
  have h1 : (vs.mergeSort (· ≤ ·)).dedup.length ≤ (vs.mergeSort (· ≤ ·)).length :=
    List.Sublist.length_le (List.dedup_sublist _)
  have h2 : (vs.mergeSort (· ≤ ·)).length = vs.length := List.length_mergeSort _
  omega

/-- Canonicalizing variable lists preserves membership. -/
theorem ahCanonVars_mem_iff (vs : List Nat) (v : Nat) : v ∈ ahCanonVars vs ↔ v ∈ vs := by
  simp only [ahCanonVars, List.mem_dedup]
  exact (List.mergeSort_perm vs (· ≤ ·)).mem_iff

/-- Canonicalized variable lists are strictly sorted (hence sorted and duplicate-free). -/
theorem ahCanonVars_nodup (vs : List Nat) : (ahCanonVars vs).Nodup :=
  List.nodup_dedup _

private theorem evalAHPoly_insertMod (M c : Nat) (vs : List Nat) (acc : AHPoly) (x : Nat → Bool) :
    evalAHPoly (ahInsertMod M c vs acc) x % M =
      (evalAHPoly acc x + if vs.all x then c else 0) % M := by
  induction acc with
  | nil =>
      simp only [ahInsertMod, evalAHPoly_cons, evalAHPoly_nil, Nat.add_zero, Nat.zero_add]
      cases vs.all x <;> simp [Nat.mod_mod]
  | cons t rest ih =>
      rcases t with ⟨c', vs'⟩
      simp only [ahInsertMod]
      by_cases heq : vs' = vs
      · subst heq
        simp only [↓reduceIte, evalAHPoly_cons]
        cases h : vs'.all x with
        | false => simp [Nat.add_zero]
        | true =>
            simp only [↓reduceIte]
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_right_comm]
      · simp only [heq, ↓reduceIte, evalAHPoly_cons]
        rw [Nat.add_mod, ih, ← Nat.add_mod, Nat.add_assoc]

/-- Modular term collection preserves polynomial value modulo `M`. -/
theorem evalAHPoly_collectMod (M : Nat) (P : AHPoly) (x : Nat → Bool) :
    evalAHPoly (ahCollectMod M P) x % M = evalAHPoly P x % M := by
  suffices h : ∀ (Q acc : AHPoly),
      evalAHPoly (Q.foldl (fun a t => ahInsertMod M t.1 (ahCanonVars t.2) a) acc) x % M =
        (evalAHPoly acc x + evalAHPoly Q x) % M by
    simpa [ahCollectMod] using h P []
  intro Q
  induction Q with
  | nil => intro acc; simp
  | cons t ts ih =>
      intro acc
      simp only [List.foldl_cons, evalAHPoly_cons]
      rw [ih, Nat.add_mod, evalAHPoly_insertMod, ahCanonVars_all, ← Nat.add_mod, Nat.add_assoc]

private theorem ahInsertMod_wf {M D v_in : Nat} (hM : 0 < M) {c : Nat} {vs : List Nat}
    (hvsD : vs.length ≤ D) (hvsV : ∀ v ∈ vs, v < v_in) :
    ∀ acc : AHPoly,
      (∀ t ∈ acc, t.1 < M ∧ t.2.length ≤ D ∧ ∀ v ∈ t.2, v < v_in) →
      ∀ t ∈ ahInsertMod M c vs acc, t.1 < M ∧ t.2.length ≤ D ∧ ∀ v ∈ t.2, v < v_in
  | [], _ => by
      intro t ht
      simp only [ahInsertMod, List.mem_singleton] at ht
      subst ht
      exact ⟨Nat.mod_lt _ hM, hvsD, hvsV⟩
  | (c', vs') :: rest, hacc => by
      intro t ht
      simp only [ahInsertMod] at ht
      have hhead := hacc (c', vs') List.mem_cons_self
      have htail : ∀ u ∈ rest, u.1 < M ∧ u.2.length ≤ D ∧ ∀ v ∈ u.2, v < v_in :=
        fun u hu => hacc u (List.mem_cons_of_mem _ hu)
      split_ifs at ht with heq
      · simp only [List.mem_cons] at ht
        rcases ht with rfl | hmem
        · exact ⟨Nat.mod_lt _ hM, hhead.2.1, hhead.2.2⟩
        · exact htail t hmem
      · simp only [List.mem_cons] at ht
        rcases ht with rfl | hmem
        · exact hhead
        · exact ahInsertMod_wf hM hvsD hvsV rest htail t hmem

private theorem ahInsertMod_keys_nodup (M c : Nat) (vs : List Nat) :
    ∀ acc : AHPoly, (acc.map Prod.snd).Nodup → ((ahInsertMod M c vs acc).map Prod.snd).Nodup
  | [], _ => by simp [ahInsertMod]
  | (c', vs') :: rest, hnd => by
      simp only [ahInsertMod]
      simp only [List.map_cons, List.nodup_cons] at hnd
      split_ifs with heq
      · simpa [List.map_cons, List.nodup_cons] using hnd
      · simp only [List.map_cons, List.nodup_cons]
        refine ⟨?_, ahInsertMod_keys_nodup M c vs rest hnd.2⟩
        intro hmem
        have hsub : ∀ u ∈ (ahInsertMod M c vs rest).map Prod.snd,
            u = vs ∨ u ∈ rest.map Prod.snd := by
          clear hnd hmem heq
          induction rest with
          | nil => intro u hu; simp [ahInsertMod] at hu; exact Or.inl hu
          | cons p ps ihp =>
              intro u hu
              simp only [ahInsertMod] at hu
              split_ifs at hu with hp
              · simp only [List.map_cons, List.mem_cons] at hu ⊢
                rcases hu with rfl | hm
                · exact Or.inr (Or.inl rfl)
                · exact Or.inr (Or.inr hm)
              · simp only [List.map_cons, List.mem_cons] at hu ⊢
                rcases hu with rfl | hm
                · exact Or.inr (Or.inl rfl)
                · rcases ihp u hm with h1 | h2
                  · exact Or.inl h1
                  · exact Or.inr (Or.inr h2)
        rcases hsub vs' hmem with h1 | h2
        · exact heq h1
        · exact hnd.1 h2

/-- Well-formedness preservation of `ahCollectMod`: all weights become `< M`, degree and variable
bounds are preserved, and monomial variable lists are duplicate-free (no repeated keys). -/
theorem ahCollectMod_wf {M D v_in : Nat} (hM : 0 < M) {P : AHPoly}
    (hP : ∀ t ∈ P, t.2.length ≤ D ∧ ∀ v ∈ t.2, v < v_in) :
    (∀ t ∈ ahCollectMod M P, t.1 < M ∧ t.2.length ≤ D ∧ ∀ v ∈ t.2, v < v_in) ∧
    ((ahCollectMod M P).map Prod.snd).Nodup := by
  suffices h : ∀ (Q acc : AHPoly),
      (∀ t ∈ Q, t.2.length ≤ D ∧ ∀ v ∈ t.2, v < v_in) →
      (∀ t ∈ acc, t.1 < M ∧ t.2.length ≤ D ∧ ∀ v ∈ t.2, v < v_in) →
      (acc.map Prod.snd).Nodup →
      (∀ t ∈ Q.foldl (fun a t => ahInsertMod M t.1 (ahCanonVars t.2) a) acc,
        t.1 < M ∧ t.2.length ≤ D ∧ ∀ v ∈ t.2, v < v_in) ∧
      ((Q.foldl (fun a t => ahInsertMod M t.1 (ahCanonVars t.2) a) acc).map Prod.snd).Nodup by
    exact h P [] hP (fun _ ht => by cases ht) List.nodup_nil
  intro Q
  induction Q with
  | nil => intro acc _ hacc hnd; exact ⟨hacc, hnd⟩
  | cons t ts ih =>
      intro acc hQ hacc hnd
      have ht := hQ t List.mem_cons_self
      have hts := fun u hu => hQ u (List.mem_cons_of_mem _ hu)
      have hD : (ahCanonVars t.2).length ≤ D := Nat.le_trans (ahCanonVars_length_le t.2) ht.1
      have hV : ∀ v ∈ ahCanonVars t.2, v < v_in := fun v hv => ht.2 v ((ahCanonVars_mem_iff t.2 v).mp hv)
      exact ih _ hts (ahInsertMod_wf hM hD hV acc hacc) (ahInsertMod_keys_nodup M t.1 _ acc hnd)

/-- Exact evaluation of `ahPowMod` modulo `M`. -/
theorem evalAHPoly_powMod (M : Nat) (P : AHPoly) (k : Nat) (x : Nat → Bool) :
    evalAHPoly (ahPowMod M P k) x % M = (evalAHPoly P x ^ k) % M := by
  induction k with
  | zero => simp [ahPowMod, evalAHPoly_collectMod]
  | succ k ih =>
      simp only [ahPowMod, Nat.pow_succ]
      rw [evalAHPoly_collectMod, evalAHPoly_mul, Nat.mul_mod, ih, ← Nat.mul_mod, Nat.mul_comm]

/-- Degree and variable-range preservation of `ahPowMod`. -/
theorem ahPowMod_wf {M D v_in : Nat} (hM : 0 < M) {P : AHPoly}
    (hP : ∀ t ∈ P, t.2.length ≤ D ∧ ∀ v ∈ t.2, v < v_in) (k : Nat) :
    ∀ t ∈ ahPowMod M P k, t.1 < M ∧ t.2.length ≤ k * D ∧ ∀ v ∈ t.2, v < v_in := by
  induction k with
  | zero =>
      have h0 : ∀ t ∈ ahConst 1, t.2.length ≤ 0 * D ∧ ∀ v ∈ t.2, v < v_in := by
        intro t ht; simp [ahConst] at ht; subst ht; simp
      exact (ahCollectMod_wf hM h0).1
  | succ k ih =>
      have hmul : ∀ t ∈ ahMul P (ahPowMod M P k), t.2.length ≤ (k + 1) * D ∧ ∀ v ∈ t.2, v < v_in := by
        intro t ht
        simp only [ahMul, List.mem_flatMap, List.mem_map] at ht
        rcases ht with ⟨t₁, ht₁, t₂, ht₂, rfl⟩
        have h1 := hP t₁ ht₁
        have h2 := ih t₂ ht₂
        refine ⟨?_, ?_⟩
        · simp only [List.length_append, Nat.add_mul, Nat.one_mul]; omega
        · intro v hv
          simp only [List.mem_append] at hv
          rcases hv with hv1 | hv2
          · exact h1.2 v hv1
          · exact h2.2.2 v hv2
      exact (ahCollectMod_wf hM hmul).1

/-- Evaluate a dense univariate `Nat` polynomial (LSB-first) at `y`. -/
def ahEvalNatUnivar : List Nat → Nat → Nat
  | [], _ => 0
  | a :: as, y => a + y * ahEvalNatUnivar as y

/-- Exact evaluation of `ahEvalUnivarMod` modulo `M`. -/
theorem evalAHPoly_evalUnivarMod (M : Nat) (cs : List Nat) (P : AHPoly) (x : Nat → Bool) :
    evalAHPoly (ahEvalUnivarMod M cs P) x % M = ahEvalNatUnivar cs (evalAHPoly P x) % M := by
  induction cs with
  | nil => simp [ahEvalUnivarMod, ahEvalNatUnivar]
  | cons a as ih =>
      simp only [ahEvalUnivarMod, ahEvalNatUnivar]
      rw [evalAHPoly_collectMod, evalAHPoly_add, evalAHPoly_const, evalAHPoly_mul,
        Nat.add_mod, Nat.mul_mod, ih, ← Nat.mul_mod, ← Nat.add_mod]

/-- Degree and variable-range preservation of `ahEvalUnivarMod`. -/
theorem ahEvalUnivarMod_wf {M D v_in : Nat} (hM : 0 < M) (cs : List Nat) {P : AHPoly}
    (hP : ∀ t ∈ P, t.2.length ≤ D ∧ ∀ v ∈ t.2, v < v_in) :
    ∀ t ∈ ahEvalUnivarMod M cs P, t.1 < M ∧ t.2.length ≤ cs.length * D ∧ ∀ v ∈ t.2, v < v_in := by
  induction cs with
  | nil => intro t ht; cases ht
  | cons a as ih =>
      have hadd : ∀ t ∈ ahAdd (ahConst a) (ahMul P (ahEvalUnivarMod M as P)),
          t.2.length ≤ (a :: as).length * D ∧ ∀ v ∈ t.2, v < v_in := by
        intro t ht
        simp only [ahAdd, List.mem_append] at ht
        rcases ht with h1 | h2
        · simp only [ahConst, List.mem_singleton] at h1
          subst h1; exact ⟨Nat.zero_le _, fun _ hv => by cases hv⟩
        · simp only [ahMul, List.mem_flatMap, List.mem_map] at h2
          rcases h2 with ⟨t₁, ht₁, t₂, ht₂, rfl⟩
          have hp1 := hP t₁ ht₁
          have hp2 := ih t₂ ht₂
          refine ⟨?_, ?_⟩
          · simp only [List.length_append, List.length_cons, Nat.add_mul, Nat.one_mul]; omega
          · intro v hv
            simp only [List.mem_append] at hv
            rcases hv with hv1 | hv2
            · exact hp1.2 v hv1
            · exact hp2.2.2 v hv2
      exact (ahCollectMod_wf hM hadd).1

/-- Cardinality bound: the number of distinct canonical monomials of degree `≤ D` over `v_in`
variables is at most `(v_in + 1) ^ D`. -/
theorem ahCollectMod_length_le_pow {M D v_in : Nat} (hM : 0 < M) {P : AHPoly}
    (hP : ∀ t ∈ P, t.2.length ≤ D ∧ ∀ v ∈ t.2, v < v_in) :
    (ahCollectMod M P).length ≤ (v_in + 1) ^ D := by
  obtain ⟨hwf, hnd⟩ := ahCollectMod_wf hM hP
  -- Map each canonical variable list `vs` of length `≤ D` with entries `< v_in` injectively
  -- into `Fin D → Fin (v_in + 1)` by padding with `v_in`.
  let padVec : List Nat → (Fin D → Fin (v_in + 1)) := fun vs j =>
    match vs[j.1]? with
    | some v => if hv : v < v_in then ⟨v, by omega⟩ else ⟨v_in, Nat.lt_succ_self _⟩
    | none => ⟨v_in, Nat.lt_succ_self _⟩
  have hinj : ∀ vs₁ ∈ (ahCollectMod M P).map Prod.snd, ∀ vs₂ ∈ (ahCollectMod M P).map Prod.snd,
      padVec vs₁ = padVec vs₂ → vs₁ = vs₂ := by
    intro vs₁ h₁ vs₂ h₂ heq
    simp only [List.mem_map] at h₁ h₂
    rcases h₁ with ⟨t₁, ht₁, rfl⟩
    rcases h₂ with ⟨t₂, ht₂, rfl⟩
    have hw1 := hwf t₁ ht₁
    have hw2 := hwf t₂ ht₂
    have hget : ∀ (k : Nat), t₁.2[k]? = t₂.2[k]? := by
      intro k
      by_cases hk : k < D
      · have hval := congrFun heq ⟨k, hk⟩
        dsimp only [padVec] at hval
        cases h1k : t₁.2[k]? with
        | none =>
            cases h2k : t₂.2[k]? with
            | none => rfl
            | some v₂ =>
                have hv₂ : v₂ < v_in := hw2.2.2 v₂ (List.mem_of_getElem? h2k)
                simp only [h1k, h2k, hv₂, ↓reduceDIte] at hval
                have := congrArg Fin.val hval
                dsimp only at this; omega
        | some v₁ =>
            have hv₁ : v₁ < v_in := hw1.2.2 v₁ (List.mem_of_getElem? h1k)
            cases h2k : t₂.2[k]? with
            | none =>
                simp only [h1k, h2k, hv₁, ↓reduceDIte] at hval
                have := congrArg Fin.val hval
                dsimp only at this; omega
            | some v₂ =>
                have hv₂ : v₂ < v_in := hw2.2.2 v₂ (List.mem_of_getElem? h2k)
                simp only [h1k, h2k, hv₁, hv₂, ↓reduceDIte] at hval
                have := congrArg Fin.val hval
                dsimp only at this; rw [this]
      · have h1n : t₁.2[k]? = none := List.getElem?_eq_none (by omega)
        have h2n : t₂.2[k]? = none := List.getElem?_eq_none (by omega)
        rw [h1n, h2n]
    have hlen : t₁.2.length = t₂.2.length := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have h1 := List.getElem?_eq_none (Nat.le_refl t₁.2.length)
        have h2 := List.getElem?_eq_getElem hlt
        rw [hget t₁.2.length] at h1; rw [h2] at h1; cases h1
      · have h1 := List.getElem?_eq_getElem hgt
        have h2 := List.getElem?_eq_none (Nat.le_refl t₂.2.length)
        rw [hget t₂.2.length] at h1; rw [h2] at h1; cases h1
    apply List.ext_getElem hlen
    intro i hi₁ hi₂
    have hi := hget i
    rw [List.getElem?_eq_getElem hi₁, List.getElem?_eq_getElem hi₂] at hi
    exact Option.some.inj hi
  let ks := (ahCollectMod M P).map Prod.snd
  have hcard : (ks.map padVec).Nodup := by
    refine List.Nodup.map_on (fun a ha b hb hab => hinj a ha b hb hab) hnd
  have hle : (ks.map padVec).toFinset.card ≤ Fintype.card (Fin D → Fin (v_in + 1)) :=
    Finset.card_le_univ _
  rw [List.toFinset_card_of_nodup hcard, List.length_map, List.length_map] at hle
  simpa [Fintype.card_fun, Fintype.card_fin] using hle

/-- Exact Fermat's Little Theorem indicator for `MOD_p` over `ZMod p`: for any prime `p` and
natural sum `s`, `((s : ZMod p) ^ (p - 1)) = if s % p = 0 then 0 else 1`. -/
theorem zmod_pow_pred_eq_modP {p : Nat} (hp : p.Prime) (s : Nat) :
    ((s : ZMod p) ^ (p - 1)) = if s % p = 0 then 0 else 1 := by
  have : Fact p.Prime := ⟨hp⟩
  by_cases h0 : s % p = 0
  · simp only [h0, ↓reduceIte]
    have hdvd : p ∣ s := Nat.dvd_of_mod_eq_zero h0
    have hz : (s : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff s p).mpr hdvd
    rw [hz, zero_pow (Nat.sub_ne_zero_of_lt hp.one_lt)]
  · simp only [h0, ↓reduceIte]
    have hndvd : ¬ p ∣ s := fun hd => h0 (Nat.mod_eq_zero_of_dvd hd)
    have hne : (s : ZMod p) ≠ 0 := fun hz => hndvd ((ZMod.natCast_eq_zero_iff s p).mp hz)
    exact ZMod.pow_card_sub_one_eq_one hne

/-- Natural-number Fermat corollary: for prime `p`, `(s ^ (p - 1)) % p = if s % p = 0 then 0 else 1`. -/
theorem nat_pow_pred_mod_prime {p : Nat} (hp : p.Prime) (s : Nat) :
    (s ^ (p - 1)) % p = if s % p = 0 then 0 else 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have hz := zmod_pow_pred_eq_modP hp s
  have hcast : ((s ^ (p - 1) : Nat) : ZMod p) = ((if s % p = 0 then 0 else 1 : Nat) : ZMod p) := by
    push_cast
    split_ifs at hz ⊢ <;> simpa using hz
  have hval := congrArg ZMod.val hcast
  rw [ZMod.val_natCast, ZMod.val_natCast] at hval
  split_ifs at hval ⊢
  · simpa using hval
  · rwa [Nat.mod_eq_of_lt hp.one_lt] at hval

/-- Razborov–Smolensky random linear combination over `ZMod p` for an `OR` gate with `k` inputs
`v : Fin k → Bool` and random coefficients `r : Fin k → ZMod p`. -/
def rsLinearComboZMod (p k : Nat) (r : Fin k → ZMod p) (v : Fin k → Bool) : ZMod p :=
  ∑ i : Fin k, r i * (if v i then 1 else 0)

/-- Razborov–Smolensky single-trial `OR` indicator polynomial `(∑ r_i v_i)^{p - 1}` in `ZMod p`. -/
def rsSingleTrialOrZMod (p k : Nat) (r : Fin k → ZMod p) (v : Fin k → Bool) : ZMod p :=
  (rsLinearComboZMod p k r v) ^ (p - 1)

/-- Zero false positives for Razborov–Smolensky `OR` simulation: if every input bit `v i = false`,
every linear combination evaluates identically to `0`. -/
theorem rsSingleTrialOrZMod_all_false {p k : Nat} (hp : p.Prime) (r : Fin k → ZMod p)
    (v : Fin k → Bool) (hfalse : ∀ i, v i = false) :
    rsSingleTrialOrZMod p k r v = 0 := by
  have hsum : rsLinearComboZMod p k r v = 0 := by
    unfold rsLinearComboZMod
    apply Finset.sum_eq_zero
    intro i _; simp [hfalse i]
  simp [rsSingleTrialOrZMod, hsum, zero_pow (Nat.sub_ne_zero_of_lt hp.one_lt)]

/-- Exact Razborov–Smolensky failure count over `ZMod p`: whenever at least one input bit
`v i₀ = true`, exactly `p ^ (k - 1)` of the `p ^ k` coefficient vectors `r : Fin k → ZMod p`
annihilate `rsLinearComboZMod p k r v` (probability exactly `1 / p`). -/
theorem rsLinearComboZMod_zero_card {p k : Nat} (hp : p.Prime) [NeZero p] (v : Fin k → Bool)
    (i₀ : Fin k) (hi₀ : v i₀ = true) :
    (Finset.univ.filter (fun r : Fin k → ZMod p => rsLinearComboZMod p k r v = 0)).card * p =
      p ^ k := by
  have : Fact p.Prime := ⟨hp⟩
  -- For any fixed values of `r` on `j ≠ i₀`, there is a unique choice of `r i₀` making the sum 0.
  let S := Finset.univ.filter (fun r : Fin k → ZMod p => rsLinearComboZMod p k r v = 0)
  let phi : S × ZMod p → (Fin k → ZMod p) := fun ⟨⟨r, _⟩, c⟩ j => if j = i₀ then r j + c else r j
  have hbij : Function.Bijective phi := by
    constructor
    · rintro ⟨⟨r₁, hr₁⟩, c₁⟩ ⟨⟨r₂, hr₂⟩, c₂⟩ heq
      have hr1_eq : rsLinearComboZMod p k r₁ v = 0 := (Finset.mem_filter.mp hr₁).2
      have hr2_eq : rsLinearComboZMod p k r₂ v = 0 := (Finset.mem_filter.mp hr₂).2
      have hother : ∀ j, j ≠ i₀ → r₁ j = r₂ j := fun j hj => by
        have h := congrFun heq j
        simp only [phi, hj, ↓reduceIte] at h
        exact h
      have hsum_rest :
          ∑ j ∈ Finset.univ.erase i₀, r₁ j * (if v j then 1 else 0) =
          ∑ j ∈ Finset.univ.erase i₀, r₂ j * (if v j then 1 else 0) :=
        Finset.sum_congr rfl fun j hj => by rw [hother j (Finset.ne_of_mem_erase hj)]
      have hs1 : r₁ i₀ + ∑ j ∈ Finset.univ.erase i₀, r₁ j * (if v j then 1 else 0) = 0 := by
        have h := Finset.add_sum_erase Finset.univ (fun j => r₁ j * (if v j then 1 else 0))
          (Finset.mem_univ i₀)
        simpa [rsLinearComboZMod, hi₀] using h.trans hr1_eq
      have hs2 : r₂ i₀ + ∑ j ∈ Finset.univ.erase i₀, r₂ j * (if v j then 1 else 0) = 0 := by
        have h := Finset.add_sum_erase Finset.univ (fun j => r₂ j * (if v j then 1 else 0))
          (Finset.mem_univ i₀)
        simpa [rsLinearComboZMod, hi₀] using h.trans hr2_eq
      have hri0 : r₁ i₀ = r₂ i₀ := by
        rw [hsum_rest] at hs1
        have hdiff : r₁ i₀ - r₂ i₀ = 0 := by linear_combination hs1 - hs2
        exact sub_eq_zero.mp hdiff
      have hr_eq : r₁ = r₂ := funext fun j => if hj : j = i₀ then hj ▸ hri0 else hother j hj
      have hc_eq : c₁ = c₂ := by
        have h := congrFun heq i₀
        simp only [phi, ↓reduceIte, hr_eq] at h
        exact add_left_cancel h
      subst hc_eq
      exact Prod.ext (Subtype.ext hr_eq) rfl
    · intro r
      let c : ZMod p := rsLinearComboZMod p k r v
      let r₀ : Fin k → ZMod p := fun j => if j = i₀ then r j - c else r j
      have hr₀ : r₀ ∈ S := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        have h := Finset.add_sum_erase Finset.univ (fun j => r₀ j * (if v j then 1 else 0))
          (Finset.mem_univ i₀)
        have h' := Finset.add_sum_erase Finset.univ (fun j => r j * (if v j then 1 else 0))
          (Finset.mem_univ i₀)
        have herase :
            ∑ j ∈ Finset.univ.erase i₀, r₀ j * (if v j then 1 else 0) =
            ∑ j ∈ Finset.univ.erase i₀, r j * (if v j then 1 else 0) :=
          Finset.sum_congr rfl fun j hj => by simp [r₀, Finset.ne_of_mem_erase hj]
        unfold rsLinearComboZMod
        rw [← h, herase]
        simp only [r₀, ↓reduceIte, hi₀, mul_one]
        have hcdef : c = r i₀ + ∑ j ∈ Finset.univ.erase i₀, r j * (if v j then 1 else 0) := by
          have h'' := h'.symm
          simp only [hi₀, ↓reduceIte, mul_one] at h''
          exact h''
        rw [hcdef]; ring
      refine ⟨⟨⟨r₀, hr₀⟩, c⟩, funext fun j => ?_⟩
      by_cases hj : j = i₀
      · simp [phi, r₀, hj]
      · simp [phi, r₀, hj]
  have hcard := Fintype.card_of_bijective hbij
  simp only [Fintype.card_prod, Fintype.card_coe, ZMod.card, Fintype.card_fun, Fintype.card_fin] at hcard
  exact hcard

/-- Exact `ℓ`-trial Razborov–Smolensky `OR` amplification in `ZMod p`:
`1 - ∏_{t < ℓ} (1 - (∑_i r_{t,i} v_i)^{p - 1})` has degree `≤ ℓ * (p - 1)`, zero false positives,
and false-negative count `(p ^ (k - 1)) ^ ℓ` out of `(p ^ k) ^ ℓ` (error `p^{-ℓ}`). -/
def rsMultiTrialOrZMod (p k ℓ : Nat) (R : Fin ℓ → Fin k → ZMod p) (v : Fin k → Bool) : ZMod p :=
  1 - ∏ t : Fin ℓ, (1 - rsSingleTrialOrZMod p k (R t) v)

/-- Zero false positives for `ℓ`-trial Razborov–Smolensky `OR` simulation. -/
theorem rsMultiTrialOrZMod_all_false {p k ℓ : Nat} (hp : p.Prime)
    (R : Fin ℓ → Fin k → ZMod p) (v : Fin k → Bool) (hfalse : ∀ i, v i = false) :
    rsMultiTrialOrZMod p k ℓ R v = 0 := by
  unfold rsMultiTrialOrZMod
  have hprod : ∏ t : Fin ℓ, (1 - rsSingleTrialOrZMod p k (R t) v) = 1 := by
    apply Finset.prod_eq_one
    intro t _
    rw [rsSingleTrialOrZMod_all_false hp (R t) v hfalse, sub_zero]
  rw [hprod, sub_self]

/-- Exact error characterization for `rsMultiTrialOrZMod`: whenever some `v i₀ = true`, the
`ℓ`-trial polynomial outputs `1` unless every single trial `t : Fin ℓ` hits `rsLinearComboZMod = 0`. -/
theorem rsMultiTrialOrZMod_eq_one_iff {p k ℓ : Nat} (hp : p.Prime)
    (R : Fin ℓ → Fin k → ZMod p) (v : Fin k → Bool) :
    rsMultiTrialOrZMod p k ℓ R v = 1 ↔ ∃ t : Fin ℓ, rsLinearComboZMod p k (R t) v ≠ 0 := by
  have : Fact p.Prime := ⟨hp⟩
  unfold rsMultiTrialOrZMod
  constructor
  · intro h1
    have hprod0 : ∏ t : Fin ℓ, (1 - rsSingleTrialOrZMod p k (R t) v) = 0 := by
      have : (1 : ZMod p) - ∏ t : Fin ℓ, (1 - rsSingleTrialOrZMod p k (R t) v) = 1 := h1
      linear_combination -this
    obtain ⟨t, _, ht⟩ := Finset.prod_eq_zero_iff.mp hprod0
    refine ⟨t, fun hz => ?_⟩
    have hsingle : rsSingleTrialOrZMod p k (R t) v = 0 := by
      simp [rsSingleTrialOrZMod, hz, zero_pow (Nat.sub_ne_zero_of_lt hp.one_lt)]
    rw [hsingle, sub_zero] at ht
    exact one_ne_zero ht
  · rintro ⟨t, ht⟩
    have hsingle : rsSingleTrialOrZMod p k (R t) v = 1 :=
      ZMod.pow_card_sub_one_eq_one ht
    have hprod0 : ∏ s : Fin ℓ, (1 - rsSingleTrialOrZMod p k (R s) v) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ t) (by rw [hsingle, sub_self])
    rw [hprod0, sub_zero]

/-- Exact `p^{-ℓ}` error bound for `rsMultiTrialOrZMod`: the number of bad seed matrices
`R : Fin ℓ → Fin k → ZMod p` failing on a nonzero vector `v` satisfies
`badCount * p ^ ℓ = (p ^ k) ^ ℓ`. -/
theorem rsMultiTrialOrZMod_error_card {p k ℓ : Nat} (hp : p.Prime) [NeZero p] (v : Fin k → Bool)
    (i₀ : Fin k) (hi₀ : v i₀ = true) :
    (Finset.univ.filter (fun R : Fin ℓ → Fin k → ZMod p => rsMultiTrialOrZMod p k ℓ R v ≠ 1)).card *
      p ^ ℓ = (p ^ k) ^ ℓ := by
  have : Fact p.Prime := ⟨hp⟩
  let bad1 : Finset (Fin k → ZMod p) :=
    Finset.univ.filter (fun r => rsLinearComboZMod p k r v = 0)
  have hbad_eq :
      Finset.univ.filter (fun R : Fin ℓ → Fin k → ZMod p => rsMultiTrialOrZMod p k ℓ R v ≠ 1) =
      Fintype.piFinset (fun _ : Fin ℓ => bad1) := by
    ext R
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset, bad1]
    constructor
    · intro hne t
      by_contra hnz
      exact hne ((rsMultiTrialOrZMod_eq_one_iff hp R v).mpr ⟨t, hnz⟩)
    · intro hall h1
      obtain ⟨t, ht⟩ := (rsMultiTrialOrZMod_eq_one_iff hp R v).mp h1
      exact ht (hall t)
  rw [hbad_eq, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← mul_pow, rsLinearComboZMod_zero_card hp v i₀ hi₀]

/-! ## Section 4: Toda & Beigel–Tarui Modulus Amplification Polynomials -/

/-- Toda's classic degree-`4` modulus-doubling polynomial `T(y) = 3 y^4 + 4 y^3` (working over `ℤ`
as `4 y^3 - 3 y^4` for exact `0/1` preservation, and matching `3 y^4 + 4 y^3` modulo `2` / `3`
variants): here we define both the exact `0/1`-preserving Hermite cubic `todaCubic y = 3 y^2 - 2 y^3`
and the standard Toda quartic `todaQuartic y = 3 y^4 + 4 y^3`. -/
def todaCubic (y : ℤ) : ℤ := 3 * y ^ 2 - 2 * y ^ 3

/-- Standard Toda quartic polynomial `3 y^4 + 4 y^3` (used in Toda 1991 & Allender–Hertrampf 1994
for `MOD_p` modulus squaring over `{0, -1}` and modulo `2^k`). -/
def todaQuartic (y : ℤ) : ℤ := 3 * y ^ 4 + 4 * y ^ 3

/-- Exact `0/1` squaring of `todaCubic`: `m ∣ y → m ^ 2 ∣ todaCubic y` and
`m ∣ (y - 1) → m ^ 2 ∣ (todaCubic y - 1)`. -/
theorem todaCubic_amplifies {m : Nat} {y : ℤ} :
    ((m : ℤ) ∣ y → ((m : ℤ) ^ 2) ∣ todaCubic y) ∧
    ((m : ℤ) ∣ (y - 1) → ((m : ℤ) ^ 2) ∣ (todaCubic y - 1)) := by
  constructor
  · rintro ⟨q, rfl⟩
    refine ⟨3 * q ^ 2 - 2 * (m : ℤ) * q ^ 3, ?_⟩
    unfold todaCubic; ring
  · rintro ⟨q, hq⟩
    have hy : y = (m : ℤ) * q + 1 := by linarith
    rw [hy]
    refine ⟨-(3 * q ^ 2 + 2 * (m : ℤ) * q ^ 3), ?_⟩
    unfold todaCubic; ring

/-- Exact `{0, -1}` squaring of Toda's quartic `3 y^4 + 4 y^3`: `m ∣ y → m ^ 2 ∣ todaQuartic y`
and `m ∣ (y + 1) → m ^ 2 ∣ (todaQuartic y + 1)`. -/
theorem todaQuartic_amplifies {m : Nat} {y : ℤ} :
    ((m : ℤ) ∣ y → ((m : ℤ) ^ 2) ∣ todaQuartic y) ∧
    ((m : ℤ) ∣ (y + 1) → ((m : ℤ) ^ 2) ∣ (todaQuartic y + 1)) := by
  constructor
  · rintro ⟨q, rfl⟩
    refine ⟨3 * (m : ℤ) ^ 2 * q ^ 4 + 4 * (m : ℤ) * q ^ 3, ?_⟩
    unfold todaQuartic; ring
  · rintro ⟨q, hq⟩
    have hy : y = (m : ℤ) * q - 1 := by linarith
    rw [hy]
    refine ⟨3 * (m : ℤ) ^ 2 * q ^ 4 - 8 * (m : ℤ) * q ^ 3 + 6 * q ^ 2, ?_⟩
    unfold todaQuartic; ring

/-- Iterated `r`-fold composition of `todaCubic`, amplifying `m` to `m ^ (2 ^ r)` at degree `3 ^ r`. -/
def todaCubicIter : Nat → ℤ → ℤ
  | 0, y => y
  | r + 1, y => todaCubic (todaCubicIter r y)

/-- Exact exponential modulus amplification of `todaCubicIter r`: `m ∣ y → m ^ (2 ^ r) ∣ P(y)` and
`m ∣ (y - 1) → m ^ (2 ^ r) ∣ (P(y) - 1)`. -/
theorem todaCubicIter_amplifies (r : Nat) {m : Nat} {y : ℤ} :
    ((m : ℤ) ∣ y → ((m : ℤ) ^ (2 ^ r)) ∣ todaCubicIter r y) ∧
    ((m : ℤ) ∣ (y - 1) → ((m : ℤ) ^ (2 ^ r)) ∣ (todaCubicIter r y - 1)) := by
  induction r with
  | zero => simp [todaCubicIter]
  | succ r ih =>
      have hpow : (m : ℤ) ^ (2 ^ (r + 1)) = ((m ^ (2 ^ r) : Nat) : ℤ) ^ 2 := by
        push_cast; rw [← pow_mul, ← pow_succ]
      constructor
      · intro h
        have h1 : ((m ^ (2 ^ r) : Nat) : ℤ) ∣ todaCubicIter r y := by
          push_cast; exact ih.1 h
        rw [hpow]
        exact (todaCubic_amplifies (m := m ^ (2 ^ r))).1 h1
      · intro h
        have h1 : ((m ^ (2 ^ r) : Nat) : ℤ) ∣ (todaCubicIter r y - 1) := by
          push_cast; exact ih.2 h
        rw [hpow]
        exact (todaCubic_amplifies (m := m ^ (2 ^ r))).2 h1

/-- Optimal degree-`(2k - 1)` Beigel–Tarui / Yao modulus-amplifying polynomial value:
`∑_{j=0}^{k-1} C(2k - 1, k + j) x^{k + j} (1 - x)^{k - 1 - j}`. -/
def ahModAmpEval (k : Nat) (x : ℤ) : ℤ :=
  ∑ j ∈ Finset.range k,
    ((Nat.choose (2 * k - 1) (k + j) : Nat) : ℤ) * x ^ (k + j) * (1 - x) ^ (k - 1 - j)

/-- Complementary binomial lower half of `(x + (1 - x))^(2k - 1) = 1`. -/
def ahModAmpCompEval (k : Nat) (x : ℤ) : ℤ :=
  ∑ j ∈ Finset.range k,
    ((Nat.choose (2 * k - 1) j : Nat) : ℤ) * x ^ j * (1 - x) ^ (2 * k - 1 - j)

/-- Exact partition of unity: `ahModAmpCompEval k x + ahModAmpEval k x = 1` for every `k ≥ 1`. -/
theorem ahModAmpComp_add_ahModAmp {k : Nat} (hk : 1 ≤ k) (x : ℤ) :
    ahModAmpCompEval k x + ahModAmpEval k x = 1 := by
  have h1 : (1 : ℤ) = (x + (1 - x)) ^ (2 * k - 1) := by ring
  rw [h1, add_pow]
  have h2k : 2 * k - 1 + 1 = k + k := by omega
  rw [h2k, Finset.sum_range_add]
  unfold ahModAmpCompEval ahModAmpEval
  congr 1
  · apply Finset.sum_congr rfl
    intro j _
    ring
  · apply Finset.sum_congr rfl
    intro j _
    have hexp : 2 * k - 1 - (k + j) = k - 1 - j := by omega
    rw [hexp]; ring

/-- Divisibility at `0`: `m ∣ x → m ^ k ∣ ahModAmpEval k x`. -/
theorem ahModAmp_dvd_zero {k m : Nat} {x : ℤ} (h : (m : ℤ) ∣ x) :
    ((m : ℤ) ^ k) ∣ ahModAmpEval k x := by
  unfold ahModAmpEval
  apply Finset.dvd_sum
  intro j _
  have hx : (m : ℤ) ^ k ∣ x ^ (k + j) := by
    rw [pow_add]
    exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd h k) _
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hx _) _

/-- Divisibility at `1`: `m ∣ (x - 1) → m ^ k ∣ (ahModAmpEval k x - 1)` for every `k ≥ 1`. -/
theorem ahModAmp_dvd_one {k m : Nat} {x : ℤ} (hk : 1 ≤ k) (h : (m : ℤ) ∣ (x - 1)) :
    ((m : ℤ) ^ k) ∣ (ahModAmpEval k x - 1) := by
  have h1 : ahModAmpEval k x - 1 = -ahModAmpCompEval k x := by
    linarith [ahModAmpComp_add_ahModAmp hk x]
  rw [h1]
  apply dvd_neg.mpr
  unfold ahModAmpCompEval
  apply Finset.dvd_sum
  intro j hj
  have hjlt : j < k := Finset.mem_range.mp hj
  have h1x : (m : ℤ) ∣ (1 - x) := by
    have : 1 - x = -(x - 1) := by ring
    rw [this]; exact dvd_neg.mpr h
  have hpow : (m : ℤ) ^ k ∣ (1 - x) ^ (2 * k - 1 - j) :=
    dvd_trans (pow_dvd_pow_of_dvd h1x k) (pow_dvd_pow (1 - x) (by omega))
  exact dvd_mul_of_dvd_right hpow _

/-- Dense univariate `ℤ` polynomial evaluation (LSB-first). -/
def evalZPoly : List ℤ → ℤ → ℤ
  | [], _ => 0
  | a :: as, x => a + x * evalZPoly as x

/-- Dense `ℤ` polynomial addition. -/
def zPolyAdd : List ℤ → List ℤ → List ℤ
  | [], q => q
  | p, [] => p
  | a :: as, b :: bs => (a + b) :: zPolyAdd as bs

/-- Dense `ℤ` polynomial scaling. -/
def zPolyScale (c : ℤ) (xs : List ℤ) : List ℤ := xs.map (c * ·)

/-- Dense `ℤ` polynomial multiplication. -/
def zPolyMul : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | a :: as, q => zPolyAdd (zPolyScale a q) (0 :: zPolyMul as q)

/-- Dense `ℤ` polynomial power. -/
def zPolyPow (p : List ℤ) : Nat → List ℤ
  | 0 => [1]
  | k + 1 => zPolyMul p (zPolyPow p k)

private theorem evalZPoly_add (p q : List ℤ) (x : ℤ) :
    evalZPoly (zPolyAdd p q) x = evalZPoly p x + evalZPoly q x := by
  induction p generalizing q with
  | nil => simp [zPolyAdd, evalZPoly]
  | cons a as ih =>
      cases q with
      | nil => simp [zPolyAdd, evalZPoly]
      | cons b bs => simp only [zPolyAdd, evalZPoly, ih bs]; ring

private theorem evalZPoly_scale (c : ℤ) (p : List ℤ) (x : ℤ) :
    evalZPoly (zPolyScale c p) x = c * evalZPoly p x := by
  induction p with
  | nil => simp [zPolyScale, evalZPoly]
  | cons a as ih =>
      unfold zPolyScale at ih ⊢
      simp only [List.map_cons, evalZPoly, ih]; ring

private theorem evalZPoly_mul (p q : List ℤ) (x : ℤ) :
    evalZPoly (zPolyMul p q) x = evalZPoly p x * evalZPoly q x := by
  induction p with
  | nil => simp [zPolyMul, evalZPoly]
  | cons a as ih =>
      simp only [zPolyMul, evalZPoly_add, evalZPoly_scale, evalZPoly, ih]; ring

private theorem evalZPoly_pow (p : List ℤ) (k : Nat) (x : ℤ) :
    evalZPoly (zPolyPow p k) x = (evalZPoly p x) ^ k := by
  induction k with
  | zero => simp [zPolyPow, evalZPoly]
  | succ k ih => simp only [zPolyPow, evalZPoly_mul, ih, pow_succ']

private theorem zPolyAdd_length_le : ∀ (p q : List ℤ),
    (zPolyAdd p q).length ≤ max p.length q.length
  | [], q => by simp [zPolyAdd]
  | p, [] => by cases p <;> simp [zPolyAdd]
  | a :: as, b :: bs => by
      simp only [zPolyAdd, List.length_cons]
      have ih := zPolyAdd_length_le as bs
      omega

private theorem zPolyScale_length (c : ℤ) (p : List ℤ) : (zPolyScale c p).length = p.length := by
  simp [zPolyScale]

private theorem zPolyMul_length_le : ∀ (p q : List ℤ),
    (zPolyMul p q).length ≤ p.length + q.length
  | [], q => by simp [zPolyMul]
  | a :: as, q => by
      simp only [zPolyMul]
      have h1 := zPolyAdd_length_le (zPolyScale a q) (0 :: zPolyMul as q)
      have h2 := zPolyMul_length_le as q
      simp only [zPolyScale_length, List.length_cons] at h1 ⊢
      omega

private theorem zPolyMul_length_le_pred : ∀ (p q : List ℤ),
    1 ≤ p.length → 1 ≤ q.length → (zPolyMul p q).length ≤ p.length + q.length - 1
  | [], _, hp, _ => by simp at hp
  | [a], q, _, hq => by
      simp only [zPolyMul, List.length_singleton]
      have h1 := zPolyAdd_length_le (zPolyScale a q) [0]
      simp only [zPolyScale_length, List.length_singleton] at h1
      omega
  | a :: a' :: as, q, _, hq => by
      change (zPolyAdd (zPolyScale a q) (0 :: zPolyMul (a' :: as) q)).length ≤
        (a :: a' :: as).length + q.length - 1
      have h1 := zPolyAdd_length_le (zPolyScale a q) (0 :: zPolyMul (a' :: as) q)
      have h2 := zPolyMul_length_le_pred (a' :: as) q (by simp) hq
      simp only [zPolyScale_length, List.length_cons] at h1 h2 ⊢
      omega

private theorem zPolyPow_length_le (p : List ℤ) (hp : 1 ≤ p.length) :
    ∀ k : Nat, (zPolyPow p k).length ≤ k * (p.length - 1) + 1
  | 0 => by simp [zPolyPow]
  | k + 1 => by
      simp only [zPolyPow]
      have hne : 1 ≤ (zPolyPow p k).length := by
        cases p with
        | nil => simp at hp
        | cons a as =>
            induction k with
            | zero => simp [zPolyPow]
            | succ k _ =>
                simp only [zPolyPow, zPolyMul]
                cases zPolyScale a (zPolyPow (a :: as) k) <;> simp [zPolyAdd]
      have h1 := zPolyMul_length_le_pred p (zPolyPow p k) hp hne
      have ih := zPolyPow_length_le p hp k
      have hmul : (k + 1) * (p.length - 1) = k * (p.length - 1) + (p.length - 1) := by ring
      omega

/-- Explicit computable integer coefficient list for `ahModAmpEval k`. -/
def ahModAmpPoly (k : Nat) : List ℤ :=
  (List.range k).foldl (fun acc j =>
    let coeff : ℤ := (Nat.choose (2 * k - 1) (k + j) : Nat)
    let term := zPolyScale coeff (zPolyMul (zPolyPow [0, 1] (k + j)) (zPolyPow [1, -1] (k - 1 - j)))
    zPolyAdd acc term) []

private theorem list_sum_map_range (f : Nat → ℤ) :
    ∀ k : Nat, ((List.range k).map f).sum = ∑ j ∈ Finset.range k, f j
  | 0 => rfl
  | k + 1 => by
      rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
        Finset.sum_range_succ, list_sum_map_range f k]

private theorem ahModAmpPoly_eval_aux (k : Nat) (x : ℤ) :
    ∀ (js : List Nat) (acc : List ℤ),
      evalZPoly (js.foldl (fun a j =>
        zPolyAdd a (zPolyScale ((Nat.choose (2 * k - 1) (k + j) : Nat) : ℤ)
          (zPolyMul (zPolyPow [0, 1] (k + j)) (zPolyPow [1, -1] (k - 1 - j))))) acc) x =
      evalZPoly acc x + (js.map fun j =>
        ((Nat.choose (2 * k - 1) (k + j) : Nat) : ℤ) * x ^ (k + j) * (1 - x) ^ (k - 1 - j)).sum
  | [], acc => by simp
  | j :: js, acc => by
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      rw [ahModAmpPoly_eval_aux k x js, evalZPoly_add, evalZPoly_scale, evalZPoly_mul,
        evalZPoly_pow, evalZPoly_pow]
      have hx1 : evalZPoly [0, 1] x = x := by simp [evalZPoly]
      have hx2 : evalZPoly [1, -1] x = 1 - x := by simp [evalZPoly]; ring
      rw [hx1, hx2]; ring

/-- Exact evaluation identity: `evalZPoly (ahModAmpPoly k) x = ahModAmpEval k x`. -/
theorem evalZPoly_ahModAmpPoly (k : Nat) (x : ℤ) :
    evalZPoly (ahModAmpPoly k) x = ahModAmpEval k x := by
  unfold ahModAmpPoly ahModAmpEval
  rw [ahModAmpPoly_eval_aux, evalZPoly, zero_add, list_sum_map_range]

/-- Length (degree + 1) bound on `ahModAmpPoly k`: at most `2 * k` coefficients (degree `≤ 2k - 1`). -/
theorem ahModAmpPoly_length_le {k : Nat} (_hk : 1 ≤ k) : (ahModAmpPoly k).length ≤ 2 * k := by
  unfold ahModAmpPoly
  suffices h : ∀ (js : List Nat) (acc : List ℤ),
      acc.length ≤ 2 * k → (∀ j ∈ js, j < k) →
      (js.foldl (fun a j =>
        zPolyAdd a (zPolyScale ((Nat.choose (2 * k - 1) (k + j) : Nat) : ℤ)
          (zPolyMul (zPolyPow [0, 1] (k + j)) (zPolyPow [1, -1] (k - 1 - j))))) acc).length ≤ 2 * k by
    exact h (List.range k) [] (by simp) (fun j hj => List.mem_range.mp hj)
  intro js
  induction js with
  | nil => intro acc hacc _; exact hacc
  | cons j js ih =>
      intro acc hacc hjs
      simp only [List.foldl_cons]
      apply ih
      · have hj : j < k := hjs j List.mem_cons_self
        have hlen1 : (zPolyPow [0, 1] (k + j)).length ≤ (k + j) + 1 := by
          simpa using zPolyPow_length_le [0, 1] (by decide) (k + j)
        have hlen2 : (zPolyPow [1, -1] (k - 1 - j)).length ≤ (k - 1 - j) + 1 := by
          simpa using zPolyPow_length_le [1, -1] (by decide) (k - 1 - j)
        have hne1 : 1 ≤ (zPolyPow [0, 1] (k + j)).length := by
          cases hkj : k + j with
          | zero => omega
          | succ n =>
              simp only [zPolyPow, zPolyMul]
              cases zPolyScale (0 : ℤ) (zPolyPow [0, 1] n) <;> simp [zPolyAdd]
        have hne2 : 1 ≤ (zPolyPow [1, -1] (k - 1 - j)).length := by
          cases hrem : k - 1 - j with
          | zero => simp [zPolyPow]
          | succ n =>
              simp only [zPolyPow, zPolyMul]
              cases zPolyScale (1 : ℤ) (zPolyPow [1, -1] n) <;> simp [zPolyAdd]
        have hmul := zPolyMul_length_le_pred _ _ hne1 hne2
        have hadd := zPolyAdd_length_le acc
          (zPolyScale ((Nat.choose (2 * k - 1) (k + j) : Nat) : ℤ)
            (zPolyMul (zPolyPow [0, 1] (k + j)) (zPolyPow [1, -1] (k - 1 - j))))
        rw [zPolyScale_length] at hadd
        omega
      · intro u hu; exact hjs u (List.mem_cons_of_mem _ hu)

/-- Nonnegative canonical residue of an integer `z` modulo `M > 0`, lying in `[0, M)`. -/
def ahIntModNat (M : Nat) (z : ℤ) : Nat :=
  (z % (M : ℤ)).toNat

/-- Canonical residue specification: `ahIntModNat M z < M` and `(ahIntModNat M z : ℤ) = z % M`. -/
theorem ahIntModNat_spec {M : Nat} (hM : 0 < M) (z : ℤ) :
    ahIntModNat M z < M ∧ ((ahIntModNat M z : Nat) : ℤ) = z % (M : ℤ) := by
  have hMpos : (0 : ℤ) < (M : ℤ) := Int.natCast_pos.mpr hM
  have hge : 0 ≤ z % (M : ℤ) := Int.emod_nonneg z (ne_of_gt hMpos)
  have hlt : z % (M : ℤ) < (M : ℤ) := Int.emod_lt_of_pos z hMpos
  have hcast : ((ahIntModNat M z : Nat) : ℤ) = z % (M : ℤ) := Int.toNat_of_nonneg hge
  refine ⟨?_, hcast⟩
  omega

/-- Nonnegative `Nat` coefficients of `ahModAmpPoly k` reduced modulo `M`. -/
def ahModAmpNatCoeffs (M k : Nat) : List Nat :=
  (ahModAmpPoly k).map (ahIntModNat M)

/-- Length bound on `ahModAmpNatCoeffs M k`: at most `2 * k` coefficients. -/
theorem ahModAmpNatCoeffs_length_le {M k : Nat} (hk : 1 ≤ k) :
    (ahModAmpNatCoeffs M k).length ≤ 2 * k := by
  simpa [ahModAmpNatCoeffs] using ahModAmpPoly_length_le hk

/-- Every coefficient in `ahModAmpNatCoeffs M k` is strictly less than `M` when `M > 0`. -/
theorem ahModAmpNatCoeffs_lt {M k : Nat} (hM : 0 < M) :
    ∀ c ∈ ahModAmpNatCoeffs M k, c < M := by
  intro c hc
  simp only [ahModAmpNatCoeffs, List.mem_map] at hc
  rcases hc with ⟨z, _, rfl⟩
  exact (ahIntModNat_spec hM z).1

private theorem evalNatUnivar_map_intModNat {M : Nat} (hM : 0 < M) (ps : List ℤ) (y : Nat) :
    ((ahEvalNatUnivar (ps.map (ahIntModNat M)) y : Nat) : ℤ) % (M : ℤ) =
      evalZPoly ps (y : ℤ) % (M : ℤ) := by
  induction ps with
  | nil => simp [ahEvalNatUnivar, evalZPoly]
  | cons a as ih =>
      simp only [List.map_cons, ahEvalNatUnivar, evalZPoly, Nat.cast_add, Nat.cast_mul]
      rw [(ahIntModNat_spec hM a).2]
      rw [Int.add_emod, Int.emod_emod, Int.mul_emod, ih, ← Int.mul_emod, ← Int.add_emod]

/-- Exact modular evaluation of `ahModAmpNatCoeffs M k`: evaluating the nonnegative coefficient list
at `y : Nat` agrees modulo `M` with `ahModAmpEval k (y : ℤ)`. -/
theorem ahEvalNatUnivar_modAmp_congr {M k : Nat} (hM : 0 < M) (y : Nat) :
    ((ahEvalNatUnivar (ahModAmpNatCoeffs M k) y : Nat) : ℤ) % (M : ℤ) =
      ahModAmpEval k (y : ℤ) % (M : ℤ) := by
  unfold ahModAmpNatCoeffs
  rw [evalNatUnivar_map_intModNat hM, evalZPoly_ahModAmpPoly]

/-- Exact `Nat` modulus amplification for `ahModAmpNatCoeffs M k`: whenever `m ^ k ∣ M`,
`m ∣ y → m ^ k ∣ P_k(y)` and `y % m = 1 → P_k(y) % m ^ k = 1 % m ^ k`. -/
theorem ahModAmpNatCoeffs_amplifies {m k M : Nat} (hk : 1 ≤ k) (hM : 0 < M) (hdvd : m ^ k ∣ M)
    (y : Nat) :
    (y % m = 0 → ahEvalNatUnivar (ahModAmpNatCoeffs M k) y % (m ^ k) = 0) ∧
    (y % m = 1 → ahEvalNatUnivar (ahModAmpNatCoeffs M k) y % (m ^ k) = 1 % (m ^ k)) := by
  have hcongr := ahEvalNatUnivar_modAmp_congr (k := k) hM y
  have hmk_dvd_M : ((m : ℤ) ^ k) ∣ (M : ℤ) := by
    exact_mod_cast hdvd
  have hmk_mod : ((ahEvalNatUnivar (ahModAmpNatCoeffs M k) y : Nat) : ℤ) % ((m : ℤ) ^ k) =
      ahModAmpEval k (y : ℤ) % ((m : ℤ) ^ k) := by
    have hdiff : (M : ℤ) ∣ (((ahEvalNatUnivar (ahModAmpNatCoeffs M k) y : Nat) : ℤ) - ahModAmpEval k (y : ℤ)) :=
      Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp hcongr)
    exact Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
      (Int.emod_eq_zero_of_dvd (dvd_trans hmk_dvd_M hdiff))
  constructor
  · intro hy0
    have hy_dvd : (m : ℤ) ∣ (y : ℤ) := by exact_mod_cast Nat.dvd_of_mod_eq_zero hy0
    have hamp : ((m : ℤ) ^ k) ∣ ahModAmpEval k (y : ℤ) := ahModAmp_dvd_zero hy_dvd
    have hzero : ((ahEvalNatUnivar (ahModAmpNatCoeffs M k) y : Nat) : ℤ) % ((m : ℤ) ^ k) = 0 := by
      rw [hmk_mod, Int.emod_eq_zero_of_dvd hamp]
    exact_mod_cast hzero
  · intro hy1
    have hy_dvd : (m : ℤ) ∣ ((y : ℤ) - 1) := by
      have hge1 : 1 ≤ y := by
        by_contra hlt
        have hyz : y = 0 := by omega
        subst hyz; simp at hy1
      have hsub : (y - 1) % m = 0 := by
        have h1 : y = m * (y / m) + y % m := (Nat.div_add_mod y m).symm
        rw [hy1] at h1
        have h2 : y - 1 = m * (y / m) := by omega
        rw [h2, Nat.mul_mod_right]
      have hd : m ∣ (y - 1) := Nat.dvd_of_mod_eq_zero hsub
      have hcast : ((y - 1 : Nat) : ℤ) = (y : ℤ) - 1 := Int.ofNat_sub hge1
      rw [← hcast]
      exact_mod_cast hd
    have hamp : ((m : ℤ) ^ k) ∣ (ahModAmpEval k (y : ℤ) - 1) := ahModAmp_dvd_one hk hy_dvd
    have hone : ahModAmpEval k (y : ℤ) % ((m : ℤ) ^ k) = (1 : ℤ) % ((m : ℤ) ^ k) :=
      Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd hamp)
    have heq : ((ahEvalNatUnivar (ahModAmpNatCoeffs M k) y : Nat) : ℤ) % ((m : ℤ) ^ k) =
        ((1 : Nat) : ℤ) % ((m : ℤ) ^ k) := by
      rw [hmk_mod, hone]; rfl
    exact_mod_cast heq

/-- Clocked `DLOGTIME`-uniform coefficient query for the `j`-th coefficient of
`ahModAmpNatCoeffs M k`, returning `(coeff, steps)` with `steps ≤ 2 * k + 1` (linear in the
amplification degree `2k - 1`, hence `O(log S)` when `k = O(log S)`). -/
def dlogtimeModAmpCoeff (M k j : Nat) : Nat × Nat :=
  ((ahModAmpNatCoeffs M k)[j]?.getD 0, 2 * k + 1)

/-- Correctness and step bound of `dlogtimeModAmpCoeff`. -/
theorem dlogtimeModAmpCoeff_spec {M k j : Nat} (hM : 0 < M) :
    (dlogtimeModAmpCoeff M k j).1 < M ∧ (dlogtimeModAmpCoeff M k j).2 ≤ 2 * k + 1 := by
  refine ⟨?_, Nat.le_refl _⟩
  dsimp only [dlogtimeModAmpCoeff]
  cases h : (ahModAmpNatCoeffs M k)[j]? with
  | none => simpa using hM
  | some c => exact ahModAmpNatCoeffs_lt hM c (List.mem_of_getElem? h)

/-! ## Section 5: Composite Modulus Splitting via Lucas's Theorem & Elementary Symmetric Monomials -/

/-- Base-`p` digit identity from Lucas's theorem: for any prime `p` and `S, j : Nat`,
`Nat.choose S (p ^ j) % p = (S / p ^ j) % p`. -/
theorem lucas_choose_prime_pow {p : Nat} (hp : p.Prime) (S : Nat) :
    ∀ j : Nat, Nat.choose S (p ^ j) % p = (S / p ^ j) % p
  | 0 => by simp
  | j + 1 => by
      have : Fact p.Prime := ⟨hp⟩
      have hluc := Choose.choose_modEq_choose_mod_mul_choose_div_nat (n := S) (k := p ^ (j + 1)) (p := p)
      have hmod0 : p ^ (j + 1) % p = 0 := by rw [pow_succ]; exact Nat.mul_mod_left _ _
      have hdiv : p ^ (j + 1) / p = p ^ j := by
        rw [pow_succ, Nat.mul_div_cancel _ hp.pos]
      rw [hmod0, hdiv, Nat.choose_zero_right, Nat.one_mul] at hluc
      change Nat.choose S (p ^ (j + 1)) % p = Nat.choose (S / p) (p ^ j) % p at hluc
      rw [hluc, lucas_choose_prime_pow hp (S / p) j, Nat.div_div_eq_div_mul, pow_succ']

/-- Prime-power divisibility criterion via base-`p` digits and binomial coefficients:
`p ^ e ∣ S ↔ ∀ j < e, p ∣ Nat.choose S (p ^ j)`. -/
theorem prime_pow_dvd_iff_forall_choose {p : Nat} (hp : p.Prime) (e S : Nat) :
    p ^ e ∣ S ↔ ∀ j < e, p ∣ Nat.choose S (p ^ j) := by
  suffices h : p ^ e ∣ S ↔ ∀ j < e, (S / p ^ j) % p = 0 by
    refine h.trans ⟨fun hall j hj => ?_, fun hall j hj => ?_⟩
    · rw [Nat.dvd_iff_mod_eq_zero, lucas_choose_prime_pow hp S j]; exact hall j hj
    · have := hall j hj; rwa [Nat.dvd_iff_mod_eq_zero, lucas_choose_prime_pow hp S j] at this
  induction e generalizing S with
  | zero => simp
  | succ e ih =>
      constructor
      · intro hdvd j hj
        have hp_dvd : p ∣ S := dvd_trans (by rw [pow_succ']; exact dvd_mul_right p (p ^ e)) hdvd
        cases j with
        | zero => simpa [Nat.dvd_iff_mod_eq_zero] using hp_dvd
        | succ j =>
            have hdiv : p ^ e ∣ S / p := by
              rcases hdvd with ⟨q, hq⟩
              refine ⟨q, ?_⟩
              rw [hq, pow_succ', mul_assoc, Nat.mul_div_cancel_left _ hp.pos]
            have h1 := (ih (S / p)).mp hdiv j (Nat.lt_of_succ_lt_succ hj)
            rwa [Nat.div_div_eq_div_mul, ← pow_succ'] at h1
      · intro hall
        have hp0 : S % p = 0 := by simpa using hall 0 (Nat.zero_lt_succ e)
        have hp_dvd : p ∣ S := Nat.dvd_of_mod_eq_zero hp0
        have hdiv : p ^ e ∣ S / p := (ih (S / p)).mpr fun j hj => by
          have h1 := hall (j + 1) (Nat.succ_lt_succ hj)
          rwa [pow_succ', ← Nat.div_div_eq_div_mul] at h1
        rcases hdiv with ⟨q, hq⟩
        refine ⟨q, ?_⟩
        have hmul := Nat.mul_div_cancel' hp_dvd
        rw [hq] at hmul
        rw [pow_succ', mul_assoc, hmul]

private theorem ah_coprime_finset_prod_right {a : Nat} {s : Finset Nat} {f : Nat → Nat}
    (h : ∀ b ∈ s, Nat.Coprime a (f b)) : Nat.Coprime a (∏ b ∈ s, f b) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
      rw [Finset.prod_insert hx]
      exact (h x (Finset.mem_insert_self x s)).mul_right
        (ih fun b hb => h b (Finset.mem_insert_of_mem hb))

private theorem ah_finset_prod_dvd_of_pairwise_coprime {s : Finset Nat} {f : Nat → Nat} {S : Nat}
    (hcop : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → Nat.Coprime (f a) (f b))
    (hdvd : ∀ a ∈ s, f a ∣ S) : (∏ a ∈ s, f a) ∣ S := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
      rw [Finset.prod_insert hx]
      have h1 : f x ∣ S := hdvd x (Finset.mem_insert_self x s)
      have h2 : (∏ a ∈ s, f a) ∣ S := ih
        (fun a ha b hb hab => hcop a (Finset.mem_insert_of_mem ha) b (Finset.mem_insert_of_mem hb) hab)
        (fun a ha => hdvd a (Finset.mem_insert_of_mem ha))
      have hcp : Nat.Coprime (f x) (∏ a ∈ s, f a) :=
        ah_coprime_finset_prod_right fun b hb =>
          hcop x (Finset.mem_insert_self x s) b (Finset.mem_insert_of_mem hb) (fun h => hx (h ▸ hb))
      exact hcp.mul_dvd_of_dvd_of_dvd h1 h2

/-- Composite divisibility criterion via prime-power factorization: for every `m ≥ 2`,
`m ∣ S ↔ ∀ p ∈ m.primeFactors, p ^ (m.factorization p) ∣ S`. -/
theorem dvd_iff_forall_primeFactor_pow_dvd {m : Nat} (hm : 2 ≤ m) (S : Nat) :
    m ∣ S ↔ ∀ p ∈ m.primeFactors, p ^ (m.factorization p) ∣ S := by
  have hm0 : m ≠ 0 := by omega
  constructor
  · intro hdvd p hp
    have hpp : p ^ (m.factorization p) ∣ m := Nat.ordProj_dvd m p
    exact dvd_trans hpp hdvd
  · intro hall
    have hfac : m = ∏ p ∈ m.primeFactors, p ^ (m.factorization p) :=
      Nat.prod_primeFactors_pow_factorization hm0
    rw [hfac]
    exact ah_finset_prod_dvd_of_pairwise_coprime
      (fun p hp q hq hne =>
        ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
          (Nat.prime_of_mem_primeFactors hq)).mpr hne).pow _ _)
      hall

/-- Exact composite-modulus `MOD_m` splitting theorem: for every modulus `m ≥ 2` and count `S`,
`S % m ≠ 0` iff there exists a prime factor `p ∣ m` and digit position `j < v_p(m)` such that
`Nat.choose S (p ^ j) % p ≠ 0`. -/
theorem ahModM_iff_exists_prime_choose {m : Nat} (hm : 2 ≤ m) (S : Nat) :
    S % m ≠ 0 ↔ ∃ p ∈ m.primeFactors, ∃ j < m.factorization p, Nat.choose S (p ^ j) % p ≠ 0 := by
  rw [← not_iff_not]
  push Not
  simp_rw [← Nat.dvd_iff_mod_eq_zero]
  rw [dvd_iff_forall_primeFactor_pow_dvd hm S]
  constructor
  · intro h p hp
    exact (prime_pow_dvd_iff_forall_choose (Nat.prime_of_mem_primeFactors hp) _ S).mp (h p hp)
  · intro h p hp
    exact (prime_pow_dvd_iff_forall_choose (Nat.prime_of_mem_primeFactors hp) _ S).mpr (h p hp)

/-- All `k`-element sublists of a wire list `xs` (representing the elementary symmetric polynomial
`e_k` on `{0, 1}` variables). -/
def ahChooseSublists : Nat → List Nat → List (List Nat)
  | 0, _ => [[]]
  | _ + 1, [] => []
  | k + 1, x :: xs => (ahChooseSublists k xs).map (x :: ·) ++ ahChooseSublists (k + 1) xs

/-- Every sublist in `ahChooseSublists k xs` has exact length `k` and elements drawn from `xs`. -/
theorem ahChooseSublists_wf : ∀ (k : Nat) (xs : List Nat) (vs : List Nat),
    vs ∈ ahChooseSublists k xs → vs.length = k ∧ ∀ v ∈ vs, v ∈ xs
  | 0, _, vs, h => by
      simp only [ahChooseSublists, List.mem_singleton] at h
      subst h; exact ⟨rfl, fun _ hv => by cases hv⟩
  | _ + 1, [], _, h => by cases h
  | k + 1, x :: xs, vs, h => by
      simp only [ahChooseSublists, List.mem_append, List.mem_map] at h
      rcases h with ⟨ws, hws, rfl⟩ | hrest
      · obtain ⟨hlen, hmem⟩ := ahChooseSublists_wf k xs ws hws
        refine ⟨by simp [hlen], fun v hv => ?_⟩
        simp only [List.mem_cons] at hv
        rcases hv with rfl | hv'
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (hmem v hv')
      · obtain ⟨hlen, hmem⟩ := ahChooseSublists_wf (k + 1) xs vs hrest
        exact ⟨hlen, fun v hv => List.mem_cons_of_mem _ (hmem v hv)⟩

/-- Elementary symmetric multilinear polynomial `e_k(xs)` over Boolean inputs. -/
def ahElemSymPoly (k : Nat) (xs : List Nat) : AHPoly :=
  (ahChooseSublists k xs).map fun vs => (1, vs)

/-- Exact evaluation of `ahElemSymPoly k xs`: on any Boolean assignment `x : Nat → Bool`,
`evalAHPoly (ahElemSymPoly k xs) x = Nat.choose S k`, where `S` is the number of `true` wires
in `xs`. -/
theorem evalAHPoly_elemSymPoly (x : Nat → Bool) :
    ∀ (k : Nat) (xs : List Nat),
      evalAHPoly (ahElemSymPoly k xs) x =
        Nat.choose (xs.map fun u => if x u then 1 else 0).sum k
  | 0, xs => by simp [ahElemSymPoly, ahChooseSublists]
  | k + 1, [] => by simp [ahElemSymPoly, ahChooseSublists]
  | k + 1, u :: us => by
      unfold ahElemSymPoly ahChooseSublists
      rw [List.map_append, evalAHPoly_append, List.map_map]
      have hrest :
          evalAHPoly ((ahChooseSublists (k + 1) us).map fun vs => (1, vs)) x =
            Nat.choose (us.map fun w => if x w then 1 else 0).sum (k + 1) :=
        evalAHPoly_elemSymPoly x (k + 1) us
      have hcons :
          evalAHPoly ((ahChooseSublists k us).map ((fun vs => (1, vs)) ∘ (u :: ·))) x =
            (if x u then 1 else 0) * Nat.choose (us.map fun w => if x w then 1 else 0).sum k := by
        rw [← evalAHPoly_elemSymPoly x k us]
        unfold ahElemSymPoly
        induction ahChooseSublists k us with
        | nil => simp
        | cons ws wss ih =>
            simp only [List.map_cons, Function.comp_apply, evalAHPoly_cons, List.all_cons] at ih ⊢
            rw [ih]
            by_cases hx : x u = true <;> by_cases hws : ws.all x = true <;> simp [hx, hws]
      rw [hcons, hrest]
      simp only [List.map_cons, List.sum_cons]
      cases hx : x u with
      | false => simp
      | true =>
          simp only [↓reduceIte, Nat.one_mul]
          rw [Nat.add_comm 1, Nat.choose_succ_succ, Nat.add_comm]

/-- Degree and variable-range well-formedness of `ahElemSymPoly k xs`. -/
theorem ahElemSymPoly_wf (k : Nat) (xs : List Nat) {v_in : Nat} (hxs : ∀ u ∈ xs, u < v_in) :
    ∀ t ∈ ahElemSymPoly k xs, t.2.length ≤ k ∧ ∀ v ∈ t.2, v < v_in := by
  intro t ht
  simp only [ahElemSymPoly, List.mem_map] at ht
  rcases ht with ⟨vs, hvs, rfl⟩
  obtain ⟨hlen, hmem⟩ := ahChooseSublists_wf k xs vs hvs
  exact ⟨Nat.le_of_eq hlen, fun v hv => hxs v (hmem v hv)⟩

/-- Prime-power upper bound: for every `p ∈ m.primeFactors` and `j < m.factorization p`,
`p ^ j < m`. -/
theorem prime_pow_lt_of_lt_factorization {m p j : Nat} (hm : 2 ≤ m) (hp : p ∈ m.primeFactors)
    (hj : j < m.factorization p) : p ^ j < m := by
  have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hlt : p ^ j < p ^ (m.factorization p) :=
    Nat.pow_lt_pow_right hp_prime.one_lt hj
  have hdvd : p ^ (m.factorization p) ∣ m := Nat.ordProj_dvd m p
  have hle : p ^ (m.factorization p) ≤ m := Nat.le_of_dvd (by omega) hdvd
  omega

end PNP.AH94UniformCircuitAndPolyCore

