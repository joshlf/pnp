/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Algebra.BigOperators.Ring.Finset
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
# Uniform Constant-Depth `ACC⁰[m]` Circuits & Uniform `SYM⁺` Compilation (Allender–Gore 1994)

This module formalizes the uniform circuit model and polynomial-compilation core of
Eric Allender and Vivek Gore (*"A Uniform Circuit Lower Bound for the Permanent"*,
*SIAM J. Comput.* 23(5):1026–1049, 1994, `doi:10.1137/S0097539792233907`), together with a
self-contained Yao (1990) / Beigel–Tarui (1994) modulus-amplifying polynomial engine for
arbitrary composite moduli `m ≥ 2`:

1. **Section 1 — Uniform Constant-Depth `ACC⁰[m]` Circuits & Direct Connection Languages:**
   - Defines concrete constant-depth circuits `AGACC0Circuit m` with `const`, `input`, `not`,
     `and`, `or`, and arbitrary-modulus `modM` gates (`m ≥ 2`), explicit well-formedness,
     evaluation, size, and depth.
   - Formalizes `DirectConnOracle`, `UniformACC0Family`, `DLOGTIMEUniformACC0`, and
     `PUniformACC0`, proving `dlogtimeUniform_implies_pUniform`, size/depth monotonicity, and
     closure under complementation.
2. **Section 2 — Optimal Beigel–Tarui Degree-`(2k - 1)` Modulus-Amplifying Polynomials:**
   - Constructs `btModAmpEval k x` via the binomial partition of `(x + (1 - x))^(2k - 1) = 1`
     together with explicit computable polynomial coefficients (`btModAmpPoly`, `btModAmpNatCoeffs`).
   - Proves exact amplification `m ∣ x → m^k ∣ btModAmpEval k x` and
     `m ∣ (x - 1) → m^k ∣ (btModAmpEval k x - 1)` for every modulus `m` (prime or composite) at
     optimal linear degree `≤ 2k - 1`.
3. **Section 3 — Composite Modulus Splitting via CRT & Lucas's Theorem:**
   - Proves the base-`p` digit identity `Nat.choose S (p^j) % p = (S / p^j) % p` from Lucas's
     theorem and derives `p^e ∣ S ↔ ∀ j < e, p ∣ Nat.choose S (p^j)`.
   - Connects `chooseSublists k` (elementary symmetric polynomials on `{0, 1}`) to `Nat.choose`
     and proves `modM_iff_exists_prime_elemSym`: every composite `MOD_m` gate reduces uniformly
     to `OR ∘ MOD_p ∘ AND_{< m}` over the prime divisors `p ∣ m`.
4. **Section 4 — Uniform Small-Seed Valiant–Vazirani `OR` & `MAJ`-Top Derandomization:**
   - Constructs a computable Bertrand prime finder `vvPrime s ∈ (4s, 8s + 2]`, proves exact
     pairwise independence of affine hashes `(a * i + b) % q` over `ZMod q`, and derives
     isolation probability `≥ 1/8` via inclusion-exclusion.
   - Proves zero false positives and `(7/8)^R` false-negative decay for `R` trials, yielding
     exact deterministic `MAJ`-top derandomization over `q^(2R)` uniform seeds (`R = O(log S)`).
5. **Section 5 — Multilinear Polynomial Algebra, Exact Layer Absorption, & Uniform `SYM⁺`:**
   - Formalizes computable multilinear polynomials `MLPoly`, canonical term collection modulo `M`,
     and `UniformSymPlusCircuit n` with an explicit modulus-reduction chain and threshold top gate.
   - Proves exact zero-error absorption for affine (`NOT`/copy), small-fan-in `AND`, and prime
     `MOD_p` layers, compiling arbitrary depth-`d` `ACC⁰[m]` circuits (for any composite `m ≥ 2`,
     and with sharp linear-in-`d` exponents for prime powers `m = p^e`) into exact uniform
     `SYM⁺` circuits of polylogarithmic degree and quasipolynomial size `2^((log S)^(c(d, m)))`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.AllenderGoreUniformACCCore

open scoped BigOperators

/-! ## Section 1: Uniform Constant-Depth `ACC⁰[m]` Circuits & Direct Connection Languages -/

/-- Binary input word over `{false, true}`. -/
abbrev AGWord := List Bool

/-- Safe bit lookup into a binary word, defaulting out-of-range positions to `false`. -/
def wordBit (x : AGWord) (i : Nat) : Bool :=
  x[i]?.getD false

/-- Elementary gate operations in a constant-depth `ACC⁰[m]` circuit over modulus `m`. -/
inductive AGGateOp (m : Nat) : Type where
  | const (b : Bool)
  | input (i : Nat)
  | not (u : Nat)
  | and (us : List Nat)
  | or (us : List Nat)
  | modM (us : List Nat)
  deriving DecidableEq, Repr

/-- Concrete DAG representation of an `ACC⁰[m]` circuit on `varCount` Boolean inputs. -/
structure AGACC0Circuit (m : Nat) where
  -- Number of Boolean input variables.
  varCount : Nat
  -- Topologically ordered gate list; gate `idx` may reference wires `< idx`.
  gates : List (AGGateOp m)
  -- Index of the designated output gate.
  output : Nat
  deriving DecidableEq, Repr

/-- Number of gates in an `ACC⁰[m]` circuit. -/
def AGACC0Circuit.size {m : Nat} (C : AGACC0Circuit m) : Nat :=
  C.gates.length

/-- Evaluate a single gate operation given input word `x` and previously evaluated gate values. -/
def evalAGGate (m : Nat) (x : AGWord) (prev : List Bool) : AGGateOp m → Bool
  | .const b => b
  | .input i => wordBit x i
  | .not u => !(prev[u]?.getD false)
  | .and us => us.all (fun u => prev[u]?.getD false)
  | .or us => us.any (fun u => prev[u]?.getD false)
  | .modM us =>
      let s := (us.map (fun u => if prev[u]?.getD false then 1 else 0)).sum
      decide (s % m ≠ 0)

/-- Sequentially evaluate a list of gates, appending each gate's Boolean value to `prev`. -/
def evalAGGatesAux (m : Nat) (x : AGWord) : List (AGGateOp m) → List Bool → List Bool
  | [], prev => prev
  | g :: gs, prev => evalAGGatesAux m x gs (prev ++ [evalAGGate m x prev g])

/-- Vector of Boolean values produced by all gates in `C` on input `x`. -/
def AGACC0Circuit.evalAll {m : Nat} (C : AGACC0Circuit m) (x : AGWord) : List Bool :=
  evalAGGatesAux m x C.gates []

/-- Output Boolean value of an `ACC⁰[m]` circuit `C` on input word `x`. -/
def AGACC0Circuit.eval {m : Nat} (C : AGACC0Circuit m) (x : AGWord) : Bool :=
  (C.evalAll x)[C.output]?.getD false

/-- Wire validity predicate for a gate at index `idx` in an `n`-input circuit. -/
def AGGateOp.valid {m : Nat} (n idx : Nat) : AGGateOp m → Bool
  | .const _ => true
  | .input i => decide (i < n)
  | .not u => decide (u < idx)
  | .and us => us.all (fun u => decide (u < idx))
  | .or us => us.all (fun u => decide (u < idx))
  | .modM us => us.all (fun u => decide (u < idx))

/-- Well-formedness of an `ACC⁰[m]` circuit: acyclic wire references, valid input indices,
and an in-bounds output gate. -/
def AGACC0Circuit.WellFormed {m : Nat} (C : AGACC0Circuit m) : Prop :=
  C.output < C.gates.length ∧
  ∀ idx : Nat, (h : idx < C.gates.length) → (C.gates[idx]).valid C.varCount idx = true

/-- Depth of a single gate given the depths of all preceding gates (`const` and `input` have
depth `0`; every internal gate has depth `1 + max` of its children's depths). -/
def agGateDepth {m : Nat} (ds : List Nat) : AGGateOp m → Nat
  | .const _ => 0
  | .input _ => 0
  | .not u => ds[u]?.getD 0 + 1
  | .and us => (us.foldl (fun acc u => max acc (ds[u]?.getD 0)) 0) + 1
  | .or us => (us.foldl (fun acc u => max acc (ds[u]?.getD 0)) 0) + 1
  | .modM us => (us.foldl (fun acc u => max acc (ds[u]?.getD 0)) 0) + 1

/-- Compute the list of gate depths for a topological gate list. -/
def agDepthsAux {m : Nat} : List (AGGateOp m) → List Nat → List Nat
  | [], ds => ds
  | g :: gs, ds => agDepthsAux gs (ds ++ [agGateDepth ds g])

/-- List of depths of all gates in `C`. -/
def AGACC0Circuit.gateDepths {m : Nat} (C : AGACC0Circuit m) : List Nat :=
  agDepthsAux C.gates []

/-- Maximum depth across all gates in an `ACC⁰[m]` circuit. -/
def AGACC0Circuit.depth {m : Nat} (C : AGACC0Circuit m) : Nat :=
  C.gateDepths.foldl max 0

private theorem evalAGGatesAux_length (m : Nat) (x : AGWord) :
    ∀ (gs : List (AGGateOp m)) (prev : List Bool),
      (evalAGGatesAux m x gs prev).length = prev.length + gs.length
  | [], prev => by simp [evalAGGatesAux]
  | g :: gs, prev => by
      simp only [evalAGGatesAux, List.length_cons]
      rw [evalAGGatesAux_length m x gs, List.length_append, List.length_singleton]
      omega

private theorem evalAGGatesAux_prefix (m : Nat) (x : AGWord) :
    ∀ (gs : List (AGGateOp m)) (prev : List Bool) (i : Nat),
      i < prev.length → (evalAGGatesAux m x gs prev)[i]? = prev[i]?
  | [], _, _, _ => rfl
  | g :: gs, prev, i, hi => by
      simp only [evalAGGatesAux]
      have hi' : i < (prev ++ [evalAGGate m x prev g]).length := by
        rw [List.length_append, List.length_singleton]; omega
      rw [evalAGGatesAux_prefix m x gs _ i hi', List.getElem?_append_left hi]

private theorem evalAGGatesAux_append (m : Nat) (x : AGWord) (gs₁ gs₂ : List (AGGateOp m))
    (prev : List Bool) :
    evalAGGatesAux m x (gs₁ ++ gs₂) prev =
      evalAGGatesAux m x gs₂ (evalAGGatesAux m x gs₁ prev) := by
  induction gs₁ generalizing prev with
  | nil => rfl
  | cons g gs ih => simp only [List.cons_append, evalAGGatesAux, ih]

/-- Length of `C.evalAll x` equals `C.size`. -/
theorem AGACC0Circuit.evalAll_length {m : Nat} (C : AGACC0Circuit m) (x : AGWord) :
    (C.evalAll x).length = C.size := by
  simp [AGACC0Circuit.evalAll, AGACC0Circuit.size, evalAGGatesAux_length]

private theorem agDepthsAux_length {m : Nat} :
    ∀ (gs : List (AGGateOp m)) (ds : List Nat),
      (agDepthsAux gs ds).length = ds.length + gs.length
  | [], ds => by simp [agDepthsAux]
  | g :: gs, ds => by
      simp only [agDepthsAux, List.length_cons]
      rw [agDepthsAux_length gs, List.length_append, List.length_singleton]
      omega

private theorem agDepthsAux_prefix {m : Nat} :
    ∀ (gs : List (AGGateOp m)) (ds : List Nat) (i : Nat),
      i < ds.length → (agDepthsAux gs ds)[i]? = ds[i]?
  | [], _, _, _ => rfl
  | g :: gs, ds, i, hi => by
      simp only [agDepthsAux]
      have hi' : i < (ds ++ [agGateDepth ds g]).length := by
        rw [List.length_append, List.length_singleton]; omega
      rw [agDepthsAux_prefix gs _ i hi', List.getElem?_append_left hi]

private theorem agDepthsAux_append {m : Nat} (gs₁ gs₂ : List (AGGateOp m)) (ds : List Nat) :
    agDepthsAux (gs₁ ++ gs₂) ds = agDepthsAux gs₂ (agDepthsAux gs₁ ds) := by
  induction gs₁ generalizing ds with
  | nil => rfl
  | cons g gs ih => simp only [List.cons_append, agDepthsAux, ih]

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

/-- Every gate index `i < C.gates.length` has depth `≤ C.depth`. -/
theorem AGACC0Circuit.gateDepth_le_depth {m : Nat} (C : AGACC0Circuit m) {i : Nat}
    (hi : i < C.gates.length) : C.gateDepths[i]?.getD 0 ≤ C.depth := by
  have hlen : i < C.gateDepths.length := by
    simp [AGACC0Circuit.gateDepths, agDepthsAux_length, hi]
  have hmem : C.gateDepths[i] ∈ C.gateDepths := List.getElem_mem hlen
  have hget : C.gateDepths[i]?.getD 0 = C.gateDepths[i] := by simp [List.getElem?_eq_getElem hlen]
  rw [hget]
  exact foldl_max_ge_mem C.gateDepths 0 _ hmem

/-- Gate-type tag exposed by a Direct Connection Language (DCL) query. -/
inductive GateKindTag : Type where
  | tConst (b : Bool)
  | tInput (i : Nat)
  | tNot
  | tAnd
  | tOr
  | tModM
  deriving DecidableEq, Repr

/-- Extract the DCL gate-type tag of a concrete `AGGateOp`. -/
def AGGateOp.tag {m : Nat} : AGGateOp m → GateKindTag
  | .const b => .tConst b
  | .input i => .tInput i
  | .not _ => .tNot
  | .and _ => .tAnd
  | .or _ => .tOr
  | .modM _ => .tModM

/-- Extract the input-wire list of a concrete `AGGateOp`. -/
def AGGateOp.wires {m : Nat} : AGGateOp m → List Nat
  | .const _ => []
  | .input _ => []
  | .not u => [u]
  | .and us => us
  | .or us => us
  | .modM us => us

/-- Every wire referenced by a valid gate at index `idx` is strictly smaller than `idx`
(for non-leaf gates; leaf gates reference no wires). -/
theorem AGGateOp.wires_lt_of_valid {m n idx : Nat} {op : AGGateOp m}
    (hv : op.valid n idx = true) {u : Nat} (hu : u ∈ op.wires) : u < idx := by
  cases op with
  | const _ => simp [AGGateOp.wires] at hu
  | input _ => simp [AGGateOp.wires] at hu
  | not w =>
      simp only [AGGateOp.wires, List.mem_singleton] at hu; subst hu
      simpa [AGGateOp.valid] using hv
  | and us => simp only [AGGateOp.valid, List.all_eq_true, decide_eq_true_eq] at hv; exact hv u hu
  | or us => simp only [AGGateOp.valid, List.all_eq_true, decide_eq_true_eq] at hv; exact hv u hu
  | modM us => simp only [AGGateOp.valid, List.all_eq_true, decide_eq_true_eq] at hv; exact hv u hu

private theorem all_congr_mem {α : Type} {l : List α} {f g : α → Bool}
    (h : ∀ a ∈ l, f a = g a) : l.all f = l.all g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
      simp only [List.all_cons, h a List.mem_cons_self, ih fun b hb => h b (List.mem_cons_of_mem a hb)]

private theorem any_congr_mem {α : Type} {l : List α} {f g : α → Bool}
    (h : ∀ a ∈ l, f a = g a) : l.any f = l.any g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
      simp only [List.any_cons, h a List.mem_cons_self, ih fun b hb => h b (List.mem_cons_of_mem a hb)]

/-- A gate's value depends only on the previously computed values of its input wires. -/
theorem evalAGGate_congr {m : Nat} (x : AGWord) {prev prev' : List Bool} (op : AGGateOp m)
    (h : ∀ u ∈ op.wires, prev[u]? = prev'[u]?) : evalAGGate m x prev op = evalAGGate m x prev' op := by
  cases op with
  | const _ => rfl
  | input _ => rfl
  | not u => simp only [evalAGGate, h u (by simp [AGGateOp.wires])]
  | and us => exact all_congr_mem fun u hu => by rw [h u hu]
  | or us => exact any_congr_mem fun u hu => by rw [h u hu]
  | modM us =>
      simp only [evalAGGate]
      rw [List.map_congr_left fun u hu => by rw [h u hu]]

/-- **Gate Semantics of `evalAll`:** in a well-formed circuit, the value of gate `g` equals the
gate operation applied to the full value vector. -/
theorem AGACC0Circuit.evalAll_gate {m : Nat} (C : AGACC0Circuit m) (hwf : C.WellFormed)
    (x : AGWord) {g : Nat} (hg : g < C.gates.length) :
    (C.evalAll x)[g]?.getD false = evalAGGate m x (C.evalAll x) C.gates[g] := by
  have hsplit : C.gates = C.gates.take g ++ C.gates[g] :: C.gates.drop (g + 1) := by
    conv_lhs => rw [← List.take_append_drop g C.gates, List.drop_eq_getElem_cons hg]
  let P := evalAGGatesAux m x (C.gates.take g) []
  have hP : P.length = g := by
    simp [P, evalAGGatesAux_length, Nat.min_eq_left (Nat.le_of_lt hg)]
  have hall : C.evalAll x =
      evalAGGatesAux m x (C.gates.drop (g + 1)) (P ++ [evalAGGate m x P C.gates[g]]) := by
    unfold AGACC0Circuit.evalAll
    conv_lhs => rw [hsplit]
    rw [evalAGGatesAux_append]; rfl
  have hpre : ∀ u < g, (C.evalAll x)[u]? = P[u]? := by
    intro u hu
    rw [hall, evalAGGatesAux_prefix _ _ _ _ u (by simp [hP]; omega),
      List.getElem?_append_left (by omega)]
  have hgv : (C.evalAll x)[g]?.getD false = evalAGGate m x P C.gates[g] := by
    rw [hall, evalAGGatesAux_prefix _ _ _ _ g (by simp [hP]),
      List.getElem?_append_right (by omega), hP, Nat.sub_self]; rfl
  rw [hgv]
  exact evalAGGate_congr x _ fun u hu =>
    (hpre u (AGGateOp.wires_lt_of_valid (hwf.2 g hg) hu)).symm

private theorem foldl_max_map_ge_init (f : Nat → Nat) :
    ∀ (l : List Nat) (a : Nat), a ≤ l.foldl (fun acc w => max acc (f w)) a
  | [], _ => Nat.le_refl _
  | x :: xs, a => Nat.le_trans (Nat.le_max_left a (f x)) (foldl_max_map_ge_init f xs _)

private theorem foldl_max_map_ge (f : Nat → Nat) :
    ∀ (l : List Nat) (a u : Nat), u ∈ l → f u ≤ l.foldl (fun acc w => max acc (f w)) a
  | [], _, _, hu => by cases hu
  | x :: xs, a, u, hu => by
      rcases List.mem_cons.mp hu with rfl | hu'
      · exact Nat.le_trans (Nat.le_max_right a (f u)) (foldl_max_map_ge_init f xs _)
      · exact foldl_max_map_ge f xs _ u hu'

private theorem lt_agGateDepth {m : Nat} (ds : List Nat) (op : AGGateOp m) {u : Nat}
    (hu : u ∈ op.wires) : ds[u]?.getD 0 < agGateDepth ds op := by
  cases op with
  | const _ => simp [AGGateOp.wires] at hu
  | input _ => simp [AGGateOp.wires] at hu
  | not w => simp only [AGGateOp.wires, List.mem_singleton] at hu; subst hu; simp [agGateDepth]
  | and us => exact Nat.lt_succ_of_le (foldl_max_map_ge (fun w => ds[w]?.getD 0) us 0 u hu)
  | or us => exact Nat.lt_succ_of_le (foldl_max_map_ge (fun w => ds[w]?.getD 0) us 0 u hu)
  | modM us => exact Nat.lt_succ_of_le (foldl_max_map_ge (fun w => ds[w]?.getD 0) us 0 u hu)

/-- **Depth Monotonicity:** every input wire of gate `g` has strictly smaller gate depth. -/
theorem AGACC0Circuit.gateDepth_child_lt {m : Nat} (C : AGACC0Circuit m) (hwf : C.WellFormed)
    {g : Nat} (hg : g < C.gates.length) {u : Nat} (hu : u ∈ (C.gates[g]).wires) :
    C.gateDepths[u]?.getD 0 < C.gateDepths[g]?.getD 0 := by
  have hug : u < g := AGGateOp.wires_lt_of_valid (hwf.2 g hg) hu
  have hsplit : C.gates = C.gates.take g ++ C.gates[g] :: C.gates.drop (g + 1) := by
    conv_lhs => rw [← List.take_append_drop g C.gates, List.drop_eq_getElem_cons hg]
  let Dp := agDepthsAux (C.gates.take g) []
  have hD : Dp.length = g := by
    simp [Dp, agDepthsAux_length, Nat.min_eq_left (Nat.le_of_lt hg)]
  have hall : C.gateDepths =
      agDepthsAux (C.gates.drop (g + 1)) (Dp ++ [agGateDepth Dp C.gates[g]]) := by
    unfold AGACC0Circuit.gateDepths
    conv_lhs => rw [hsplit]
    rw [agDepthsAux_append]; rfl
  have hgval : C.gateDepths[g]?.getD 0 = agGateDepth Dp C.gates[g] := by
    rw [hall, agDepthsAux_prefix _ _ g (by simp [hD]), List.getElem?_append_right (by omega),
      hD, Nat.sub_self]; rfl
  have huval : C.gateDepths[u]? = Dp[u]? := by
    rw [hall, agDepthsAux_prefix _ _ u (by simp [hD]; omega), List.getElem?_append_left (by omega)]
  rw [hgval, huval]
  exact lt_agGateDepth Dp _ hu

/-- Direct Connection Language (DCL) uniformity oracle for a circuit family `C : Nat → AGACC0Circuit m`,
answering gate-type, fan-in, parent-wire, and output-gate queries within `queryTime n` steps. -/
structure DirectConnOracle (m : Nat) (C : Nat → AGACC0Circuit m) where
  -- Gate type of gate `g` in `C n` (`none` when `g ≥ (C n).size`).
  gateKind : Nat → Nat → Option GateKindTag
  -- Fan-in of gate `g` in `C n` (`0` when `g` is a leaf or out of range).
  fanIn : Nat → Nat → Nat
  -- The `k`-th input wire of gate `g` in `C n`.
  wireAt : Nat → Nat → Nat → Option Nat
  -- Output gate index of `C n`.
  outputGate : Nat → Nat
  -- Explicit deterministic step bound for answering any single DCL query at input length `n`.
  queryTime : Nat → Nat
  -- Exact gate-type agreement with `C n`.
  gateKind_spec : ∀ n g, gateKind n g = ((C n).gates[g]?).map AGGateOp.tag
  -- Exact fan-in agreement with `C n`.
  fanIn_spec : ∀ n g, fanIn n g = (((C n).gates[g]?).map (fun op => op.wires.length)).getD 0
  -- Exact parent-wire agreement with `C n`.
  wireAt_spec : ∀ n g k, wireAt n g k = ((C n).gates[g]?).bind (fun op => op.wires[k]?)
  -- Exact output-gate agreement with `C n`.
  outputGate_spec : ∀ n, outputGate n = (C n).output

/-- Canonical DCL oracle extracted directly from a circuit family at specified query time `T_u`. -/
def DirectConnOracle.ofFamily (m : Nat) (C : Nat → AGACC0Circuit m) (T_u : Nat → Nat) :
    DirectConnOracle m C where
  gateKind n g := ((C n).gates[g]?).map AGGateOp.tag
  fanIn n g := (((C n).gates[g]?).map (fun op => op.wires.length)).getD 0
  wireAt n g k := ((C n).gates[g]?).bind (fun op => op.wires[k]?)
  outputGate n := (C n).output
  queryTime := T_u
  gateKind_spec _ _ := rfl
  fanIn_spec _ _ := rfl
  wireAt_spec _ _ _ := rfl
  outputGate_spec _ := rfl

/-- A `T_u`-uniform constant-depth `ACC⁰[m]` circuit family deciding a language `L : AGWord → Bool`
with depth `≤ d`, size `≤ S n`, and DCL query time `≤ T_u n`. -/
structure UniformACC0Family (m d : Nat) (S T_u : Nat → Nat) (L : AGWord → Bool) where
  -- Concrete `n`-input `ACC⁰[m]` circuit.
  circ : Nat → AGACC0Circuit m
  -- Direct Connection Language uniformity oracle for `circ`.
  dcl : DirectConnOracle m circ
  -- Every circuit in the family is well-formed.
  wf : ∀ n, (circ n).WellFormed
  -- Input arity matches `n`.
  varCount_eq : ∀ n, (circ n).varCount = n
  -- Constant depth bound `≤ d`.
  depth_le : ∀ n, (circ n).depth ≤ d
  -- Size bound `≤ S n`.
  size_le : ∀ n, (circ n).size ≤ S n
  -- Uniformity query-time bound `≤ T_u n`.
  dcl_time_le : ∀ n, dcl.queryTime n ≤ T_u n
  -- Exact language decision on every binary word `x`.
  decides : ∀ x : AGWord, (circ x.length).eval x = L x

/-- `DLOGTIME`-uniform `ACC⁰[m]` of depth `d` and size `S(n)`: DCL queries run in time
`O(log S(n) + log n + 1)`. -/
def DLOGTIMEUniformACC0 (m d : Nat) (S : Nat → Nat) (L : AGWord → Bool) : Prop :=
  ∃ c : Nat, Nonempty (UniformACC0Family m d S
    (fun n => c * (Nat.log2 (S n + 2) + Nat.log2 (n + 2) + 1)) L)

/-- `P`-uniform (poly-size-time describable) `ACC⁰[m]` of depth `d` and size `S(n)`:
DCL queries run in time `O((S(n) + n + 2)^k)`. -/
def PUniformACC0 (m d : Nat) (S : Nat → Nat) (L : AGWord → Bool) : Prop :=
  ∃ c k : Nat, Nonempty (UniformACC0Family m d S (fun n => c * (S n + n + 2) ^ k) L)

/-- Every `DLOGTIME`-uniform `ACC⁰[m]` family is in particular `P`-uniform (at exponent `k = 1`). -/
theorem dlogtimeUniform_implies_pUniform {m d : Nat} {S : Nat → Nat} {L : AGWord → Bool}
    (h : DLOGTIMEUniformACC0 m d S L) : PUniformACC0 m d S L := by
  rcases h with ⟨c, ⟨F⟩⟩
  refine ⟨3 * c, 1, ⟨{
    circ := F.circ
    dcl := F.dcl
    wf := F.wf
    varCount_eq := F.varCount_eq
    depth_le := F.depth_le
    size_le := F.size_le
    dcl_time_le := fun n => by
      have h1 := F.dcl_time_le n
      have hlogS : Nat.log2 (S n + 2) ≤ S n + 2 := Nat.log2_le_self (S n + 2)
      have hlogn : Nat.log2 (n + 2) ≤ n + 2 := Nat.log2_le_self (n + 2)
      have hsum : Nat.log2 (S n + 2) + Nat.log2 (n + 2) + 1 ≤ 3 * (S n + n + 2) := by omega
      have hmul : c * (Nat.log2 (S n + 2) + Nat.log2 (n + 2) + 1) ≤ c * (3 * (S n + n + 2)) :=
        Nat.mul_le_mul_left c hsum
      have hrew : c * (3 * (S n + n + 2)) = 3 * c * (S n + n + 2) ^ 1 := by ring
      exact Nat.le_trans h1 (hrew ▸ hmul)
    decides := F.decides
  }⟩⟩

/-- Monotonicity of `UniformACC0Family` in depth, size, and uniformity query time. -/
def UniformACC0Family.weaken {m d d' : Nat} {S S' T T' : Nat → Nat} {L : AGWord → Bool}
    (F : UniformACC0Family m d S T L) (hd : d ≤ d')
    (hS : ∀ n, S n ≤ S' n) (hT : ∀ n, T n ≤ T' n) :
    UniformACC0Family m d' S' T' L where
  circ := F.circ
  dcl := F.dcl
  wf := F.wf
  varCount_eq := F.varCount_eq
  depth_le n := Nat.le_trans (F.depth_le n) hd
  size_le n := Nat.le_trans (F.size_le n) (hS n)
  dcl_time_le n := Nat.le_trans (F.dcl_time_le n) (hT n)
  decides := F.decides

/-- Append a top `not` gate to negate the output of an `ACC⁰[m]` circuit. -/
def AGACC0Circuit.negate {m : Nat} (C : AGACC0Circuit m) : AGACC0Circuit m where
  varCount := C.varCount
  gates := C.gates ++ [.not C.output]
  output := C.gates.length

/-- Negating an `ACC⁰[m]` circuit preserves well-formedness, increments size and depth by at most `1`,
and complements the output bit on every input word. -/
theorem AGACC0Circuit.negate_spec {m : Nat} (C : AGACC0Circuit m) (hwf : C.WellFormed) :
    C.negate.WellFormed ∧
    C.negate.size = C.size + 1 ∧
    C.negate.depth ≤ C.depth + 1 ∧
    ∀ x : AGWord, C.negate.eval x = !(C.eval x) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨by simp [AGACC0Circuit.negate], fun idx hidx => ?_⟩
    simp only [AGACC0Circuit.negate, List.length_append, List.length_singleton] at hidx ⊢
    by_cases hlt : idx < C.gates.length
    · rw [List.getElem_append_left hlt]
      exact hwf.2 idx hlt
    · have heq : idx = C.gates.length := by omega
      subst heq
      rw [List.getElem_append_right (Nat.le_refl _)]
      simp [AGGateOp.valid, hwf.1]
  · simp [AGACC0Circuit.negate, AGACC0Circuit.size]
  · simp only [AGACC0Circuit.depth, AGACC0Circuit.gateDepths, AGACC0Circuit.negate,
      agDepthsAux_append, agDepthsAux, List.foldl_append, List.foldl_cons, List.foldl_nil]
    have hcur : C.gateDepths[C.output]?.getD 0 ≤ C.depth := C.gateDepth_le_depth hwf.1
    change max C.depth (C.gateDepths[C.output]?.getD 0 + 1) ≤ C.depth + 1
    exact Nat.max_le.mpr ⟨Nat.le_succ _, Nat.add_le_add_right hcur 1⟩
  · intro x
    simp only [AGACC0Circuit.eval, AGACC0Circuit.evalAll, AGACC0Circuit.negate,
      evalAGGatesAux_append, evalAGGatesAux]
    have hlen : (C.evalAll x).length = C.gates.length := by
      simpa [AGACC0Circuit.size] using C.evalAll_length x
    change ((C.evalAll x) ++ [evalAGGate m x (C.evalAll x) (.not C.output)])[C.gates.length]?.getD
      false = !(C.eval x)
    rw [List.getElem?_append_right (by omega), hlen, Nat.sub_self]
    rfl

/-- Closure of `UniformACC0Family` under Boolean complementation. -/
def UniformACC0Family.complement {m d : Nat} {S T : Nat → Nat} {L : AGWord → Bool}
    (F : UniformACC0Family m d S T L) :
    UniformACC0Family m (d + 1) (fun n => S n + 1) (fun n => T n + 1) (fun x => !(L x)) where
  circ n := (F.circ n).negate
  dcl := DirectConnOracle.ofFamily m (fun n => (F.circ n).negate) (fun n => F.dcl.queryTime n + 1)
  wf n := ((F.circ n).negate_spec (F.wf n)).1
  varCount_eq n := F.varCount_eq n
  depth_le n := Nat.le_trans ((F.circ n).negate_spec (F.wf n)).2.2.1
    (Nat.add_le_add_right (F.depth_le n) 1)
  size_le n := by
    rw [((F.circ n).negate_spec (F.wf n)).2.1]
    exact Nat.add_le_add_right (F.size_le n) 1
  dcl_time_le n := Nat.add_le_add_right (F.dcl_time_le n) 1
  decides x := by
    rw [((F.circ x.length).negate_spec (F.wf x.length)).2.2.2 x, F.decides x]

/-! ## Section 2: Optimal Beigel–Tarui Degree-`(2k - 1)` Modulus-Amplifying Polynomials -/

/-- Optimal Beigel–Tarui modulus-amplifying polynomial evaluated at `x : ℤ`:
`Q_k(x) = ∑_{i = k}^{2k - 1} C(2k - 1, i) x^i (1 - x)^(2k - 1 - i)`,
obtained by splitting the binomial expansion `(x + (1 - x))^(2k - 1) = 1` at `i = k`. -/
def btModAmpEval (k : Nat) (x : ℤ) : ℤ :=
  ∑ i ∈ Finset.Ico k (2 * k),
    (Nat.choose (2 * k - 1) i : ℤ) * x ^ i * (1 - x) ^ (2 * k - 1 - i)

/-- Complementary lower half of the binomial partition of `(x + (1 - x))^(2k - 1) = 1`. -/
def btModAmpCompEval (k : Nat) (x : ℤ) : ℤ :=
  ∑ i ∈ Finset.range k,
    (Nat.choose (2 * k - 1) i : ℤ) * x ^ i * (1 - x) ^ (2 * k - 1 - i)

/-- Exact partition identity `btModAmpCompEval k x + btModAmpEval k x = 1` for every `k ≥ 1`. -/
theorem btModAmpComp_add_btModAmp {k : Nat} (hk : 1 ≤ k) (x : ℤ) :
    btModAmpCompEval k x + btModAmpEval k x = 1 := by
  unfold btModAmpCompEval btModAmpEval
  have hk2 : k ≤ 2 * k := by omega
  rw [Finset.sum_range_add_sum_Ico _ hk2]
  have h2k : 2 * k = (2 * k - 1) + 1 := by omega
  have hbin := add_pow x (1 - x) (2 * k - 1)
  have h1 : (x + (1 - x)) ^ (2 * k - 1) = 1 := by
    have : x + (1 - x) = 1 := by ring
    rw [this, one_pow]
  rw [h1] at hbin
  conv_rhs => rw [hbin]
  have hrange : Finset.range (2 * k) = Finset.range (2 * k - 1 + 1) := congrArg Finset.range h2k
  rw [hrange]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-- **Beigel–Tarui Modulus Amplification at `0` (`btModAmp_dvd_zero`):**
for every modulus `m` (prime or composite) and `k ≥ 1`, if `m ∣ x` then `m ^ k ∣ btModAmpEval k x`. -/
theorem btModAmp_dvd_zero {k m : Nat} {x : ℤ} (_hk : 1 ≤ k) (h : (m : ℤ) ∣ x) :
    (m : ℤ) ^ k ∣ btModAmpEval k x := by
  unfold btModAmpEval
  refine Finset.dvd_sum fun i hi => ?_
  have hki : k ≤ i := (Finset.mem_Ico.mp hi).1
  have hxk : x ^ k ∣ x ^ i := pow_dvd_pow x hki
  have hmk : (m : ℤ) ^ k ∣ x ^ k := pow_dvd_pow_of_dvd h k
  have hmi : (m : ℤ) ^ k ∣ x ^ i := dvd_trans hmk hxk
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hmi _) _

/-- **Beigel–Tarui Modulus Amplification at `1` (`btModAmp_dvd_one`):**
for every modulus `m` (prime or composite) and `k ≥ 1`, if `m ∣ (x - 1)` then
`m ^ k ∣ (btModAmpEval k x - 1)`. -/
theorem btModAmp_dvd_one {k m : Nat} {x : ℤ} (hk : 1 ≤ k) (h : (m : ℤ) ∣ (x - 1)) :
    (m : ℤ) ^ k ∣ (btModAmpEval k x - 1) := by
  have hpart := btModAmpComp_add_btModAmp hk x
  have hsub : btModAmpEval k x - 1 = -btModAmpCompEval k x := by linarith
  rw [hsub]
  refine dvd_neg.mpr ?_
  unfold btModAmpCompEval
  refine Finset.dvd_sum fun i hi => ?_
  have hik : i < k := Finset.mem_range.mp hi
  have hkle : k ≤ 2 * k - 1 - i := by omega
  have h1x : (m : ℤ) ∣ (1 - x) := by
    have : 1 - x = -(x - 1) := by ring
    rw [this]
    exact dvd_neg.mpr h
  have hmk : (m : ℤ) ^ k ∣ (1 - x) ^ k := pow_dvd_pow_of_dvd h1x k
  have hpow : (1 - x) ^ k ∣ (1 - x) ^ (2 * k - 1 - i) := pow_dvd_pow (1 - x) hkle
  exact dvd_mul_of_dvd_right (dvd_trans hmk hpow) _

/-- Evaluate a dense coefficient list `[a₀, a₁, …, a_d]` over `ℤ` at `x : ℤ`. -/
def evalZPoly : List ℤ → ℤ → ℤ
  | [], _ => 0
  | a :: as, x => a + x * evalZPoly as x

/-- Coefficient-wise addition of dense `ℤ` polynomials. -/
def zPolyAdd : List ℤ → List ℤ → List ℤ
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => (x + y) :: zPolyAdd xs ys

/-- Scalar multiplication of a dense `ℤ` polynomial. -/
def zPolyScale (c : ℤ) (xs : List ℤ) : List ℤ :=
  xs.map (fun a => c * a)

/-- Multiplication of dense `ℤ` polynomials. -/
def zPolyMul : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | x :: xs, ys => zPolyAdd (zPolyScale x ys) (0 :: zPolyMul xs ys)

/-- Exponentiation of a dense `ℤ` polynomial by a natural exponent. -/
def zPolyPow (p : List ℤ) : Nat → List ℤ
  | 0 => [1]
  | n + 1 => zPolyMul p (zPolyPow p n)

private theorem evalZPoly_add : ∀ (xs ys : List ℤ) (x : ℤ),
    evalZPoly (zPolyAdd xs ys) x = evalZPoly xs x + evalZPoly ys x
  | [], ys, x => by simp [zPolyAdd, evalZPoly]
  | a :: as, [], x => by simp [zPolyAdd, evalZPoly]
  | a :: as, b :: bs, x => by
      simp only [zPolyAdd, evalZPoly, evalZPoly_add as bs x]
      ring

private theorem evalZPoly_scale (c : ℤ) : ∀ (xs : List ℤ) (x : ℤ),
    evalZPoly (zPolyScale c xs) x = c * evalZPoly xs x
  | [], x => by simp [zPolyScale, evalZPoly]
  | a :: as, x => by
      simp only [zPolyScale, List.map_cons, evalZPoly]
      change c * a + x * evalZPoly (zPolyScale c as) x = c * (a + x * evalZPoly as x)
      rw [evalZPoly_scale c as x]
      ring

private theorem evalZPoly_mul : ∀ (xs ys : List ℤ) (x : ℤ),
    evalZPoly (zPolyMul xs ys) x = evalZPoly xs x * evalZPoly ys x
  | [], ys, x => by simp [zPolyMul, evalZPoly]
  | a :: as, ys, x => by
      simp only [zPolyMul, evalZPoly_add, evalZPoly_scale, evalZPoly, evalZPoly_mul as ys x]
      ring

private theorem evalZPoly_pow (p : List ℤ) (x : ℤ) :
    ∀ n : Nat, evalZPoly (zPolyPow p n) x = (evalZPoly p x) ^ n
  | 0 => by simp [zPolyPow, evalZPoly]
  | n + 1 => by
      simp only [zPolyPow, evalZPoly_mul, evalZPoly_pow p x n, pow_succ']

private theorem zPolyAdd_length_le : ∀ (xs ys : List ℤ),
    (zPolyAdd xs ys).length ≤ max xs.length ys.length
  | [], ys => by simp [zPolyAdd]
  | a :: as, [] => by simp [zPolyAdd]
  | a :: as, b :: bs => by
      simp only [zPolyAdd, List.length_cons]
      have ih := zPolyAdd_length_le as bs
      omega

private theorem zPolyScale_length (c : ℤ) (xs : List ℤ) :
    (zPolyScale c xs).length = xs.length :=
  List.length_map _

private theorem zPolyMul_length_le : ∀ (xs ys : List ℤ),
    ys ≠ [] → (zPolyMul xs ys).length ≤ xs.length + ys.length - 1
  | [], _, _ => by simp [zPolyMul]
  | [a], ys, hys => by
      simp only [zPolyMul, List.length_singleton]
      have hlen := zPolyAdd_length_le (zPolyScale a ys) [0]
      rw [zPolyScale_length, List.length_singleton] at hlen
      have hpos : 1 ≤ ys.length := List.length_pos_of_ne_nil hys
      omega
  | a :: a' :: as, ys, hys => by
      change (zPolyAdd (zPolyScale a ys) (0 :: zPolyMul (a' :: as) ys)).length ≤
        (a :: a' :: as).length + ys.length - 1
      have hlen := zPolyAdd_length_le (zPolyScale a ys) (0 :: zPolyMul (a' :: as) ys)
      rw [zPolyScale_length, List.length_cons] at hlen
      have ih := zPolyMul_length_le (a' :: as) ys hys
      simp only [List.length_cons] at ih ⊢
      omega

private theorem zPolyPow_ne_nil (p : List ℤ) (hp : p ≠ []) : ∀ n : Nat, zPolyPow p n ≠ []
  | 0 => by simp [zPolyPow]
  | n + 1 => by
      cases p with
      | nil => exact absurd rfl hp
      | cons a as =>
          simp only [zPolyPow, zPolyMul]
          have hne := zPolyPow_ne_nil (a :: as) hp n
          cases hys : zPolyPow (a :: as) n with
          | nil => exact absurd hys hne
          | cons b bs => simp [zPolyScale, zPolyAdd]

private theorem zPolyPow_length_le (p : List ℤ) (hp : p ≠ []) :
    ∀ n : Nat, (zPolyPow p n).length ≤ n * (p.length - 1) + 1
  | 0 => by simp [zPolyPow]
  | n + 1 => by
      simp only [zPolyPow]
      have hne := zPolyPow_ne_nil p hp n
      have hmul := zPolyMul_length_le p (zPolyPow p n) hne
      have ih := zPolyPow_length_le p hp n
      have hp1 : 1 ≤ p.length := List.length_pos_of_ne_nil hp
      have hmul' : (n + 1) * (p.length - 1) + 1 = (p.length - 1) + (n * (p.length - 1) + 1) := by
        ring
      omega

/-- Explicit computable dense `ℤ` coefficient list for the optimal degree-`(2k - 1)` Beigel–Tarui
modulus-amplifying polynomial `Q_k(X)`. -/
def btModAmpPoly (k : Nat) : List ℤ :=
  (List.range k).foldl
    (fun acc j =>
      let i := k + j
      let c : ℤ := (Nat.choose (2 * k - 1) i : ℤ)
      let term := zPolyScale c (zPolyMul (zPolyPow [0, 1] i) (zPolyPow [1, -1] (2 * k - 1 - i)))
      zPolyAdd acc term)
    []

private theorem foldl_zPolyAdd_eval (f : Nat → List ℤ) (x : ℤ) :
    ∀ (l : List Nat) (init : List ℤ),
      evalZPoly (l.foldl (fun acc j => zPolyAdd acc (f j)) init) x =
        evalZPoly init x + (l.map (fun j => evalZPoly (f j) x)).sum
  | [], init => by simp
  | a :: as, init => by
      simp only [List.foldl_cons, List.map_cons, List.sum_cons,
        foldl_zPolyAdd_eval f x as, evalZPoly_add]
      ring

private theorem foldl_zPolyAdd_length_le (f : Nat → List ℤ) (B : Nat) :
    ∀ (l : List Nat) (init : List ℤ),
      init.length ≤ B → (∀ j ∈ l, (f j).length ≤ B) →
      (l.foldl (fun acc j => zPolyAdd acc (f j)) init).length ≤ B
  | [], _, hinit, _ => hinit
  | a :: as, init, hinit, hf =>
      foldl_zPolyAdd_length_le f B as (zPolyAdd init (f a))
        (Nat.le_trans (zPolyAdd_length_le _ _)
          (Nat.max_le.mpr ⟨hinit, hf a List.mem_cons_self⟩))
        (fun j hj => hf j (List.mem_cons_of_mem a hj))

/-- Degree bound `(btModAmpPoly k).length ≤ 2 * k` (degree `≤ 2k - 1`) for every `k ≥ 1`. -/
theorem btModAmpPoly_length_le {k : Nat} (hk : 1 ≤ k) : (btModAmpPoly k).length ≤ 2 * k := by
  unfold btModAmpPoly
  refine foldl_zPolyAdd_length_le _ (2 * k) (List.range k) [] (Nat.zero_le _) fun j hj => ?_
  have hjk : j < k := List.mem_range.mp hj
  rw [zPolyScale_length]
  have hne2 : zPolyPow [1, -1] (2 * k - 1 - (k + j)) ≠ [] :=
    zPolyPow_ne_nil [1, -1] (by decide) _
  have hmul := zPolyMul_length_le (zPolyPow [0, 1] (k + j)) (zPolyPow [1, -1] (2 * k - 1 - (k + j))) hne2
  have h1 := zPolyPow_length_le [0, 1] (by decide) (k + j)
  have h2 := zPolyPow_length_le [1, -1] (by decide) (2 * k - 1 - (k + j))
  simp only [List.length_cons, List.length_nil] at h1 h2
  omega

private theorem list_range_map_sum (f : Nat → ℤ) :
    ∀ k : Nat, ((List.range k).map f).sum = ∑ j ∈ Finset.range k, f j
  | 0 => rfl
  | k + 1 => by
      rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
        List.sum_singleton, list_range_map_sum f k, Finset.sum_range_succ]

/-- Exact evaluation agreement `evalZPoly (btModAmpPoly k) x = btModAmpEval k x`. -/
theorem evalZPoly_btModAmpPoly (k : Nat) (x : ℤ) :
    evalZPoly (btModAmpPoly k) x = btModAmpEval k x := by
  unfold btModAmpPoly btModAmpEval
  rw [foldl_zPolyAdd_eval]
  simp only [evalZPoly, zero_add]
  have hsum :
      ((List.range k).map (fun j =>
        evalZPoly (zPolyScale (Nat.choose (2 * k - 1) (k + j) : ℤ)
          (zPolyMul (zPolyPow [0, 1] (k + j)) (zPolyPow [1, -1] (2 * k - 1 - (k + j))))) x)).sum =
      ∑ j ∈ Finset.range k,
        (Nat.choose (2 * k - 1) (k + j) : ℤ) * x ^ (k + j) * (1 - x) ^ (2 * k - 1 - (k + j)) := by
    rw [list_range_map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [evalZPoly_scale, evalZPoly_mul, evalZPoly_pow, evalZPoly_pow]
    have hx1 : evalZPoly [0, 1] x = x := by simp [evalZPoly]
    have hx2 : evalZPoly [1, -1] x = 1 - x := by simp [evalZPoly]; ring
    rw [hx1, hx2]
    ring
  rw [hsum]
  symm
  have hbij : Finset.Ico k (2 * k) = (Finset.range k).map ⟨(k + ·), add_right_injective k⟩ := by
    ext i
    simp only [Finset.mem_Ico, Finset.mem_map, Finset.mem_range, Function.Embedding.coeFn_mk]
    constructor
    · intro ⟨h1, h2⟩; exact ⟨i - k, by omega, by omega⟩
    · rintro ⟨j, hj, rfl⟩; omega
  rw [hbij, Finset.sum_map]
  rfl

/-- Reduce an integer into its canonical nonnegative residue modulo `M` (`0` when `M = 0`). -/
def intModNat (M : Nat) (z : ℤ) : Nat :=
  if M = 0 then 0 else ((z % (M : ℤ) + (M : ℤ)) % (M : ℤ)).toNat

/-- Canonical residue `intModNat M z` is strictly less than `M` and congruent to `z` modulo `M`. -/
theorem intModNat_spec {M : Nat} (hM : 0 < M) (z : ℤ) :
    intModNat M z < M ∧ ((intModNat M z : ℤ) % (M : ℤ) = z % (M : ℤ)) := by
  have hM0 : M ≠ 0 := Nat.ne_of_gt hM
  have hMz : (0 : ℤ) < (M : ℤ) := Int.natCast_pos.mpr hM
  have hnonneg : 0 ≤ (z % (M : ℤ) + (M : ℤ)) % (M : ℤ) :=
    Int.emod_nonneg _ (Int.ne_of_gt hMz)
  have hlt : (z % (M : ℤ) + (M : ℤ)) % (M : ℤ) < (M : ℤ) :=
    Int.emod_lt_of_pos _ hMz
  unfold intModNat
  simp only [hM0, ↓reduceIte]
  constructor
  · exact Int.ofNat_lt.mp (by rw [Int.toNat_of_nonneg hnonneg]; exact hlt)
  · rw [Int.toNat_of_nonneg hnonneg, Int.emod_emod, Int.add_emod_right, Int.emod_emod]

/-- Evaluate a dense `Nat` univariate coefficient list at `y : Nat`. -/
def evalNatUnivar : List Nat → Nat → Nat
  | [], _ => 0
  | a :: as, y => a + y * evalNatUnivar as y

/-- Unsigned coefficient list of `btModAmpPoly k` reduced modulo `M` (every entry `< M`). -/
def btModAmpNatCoeffs (M k : Nat) : List Nat :=
  (btModAmpPoly k).map (intModNat M)

/-- Length bound for `btModAmpNatCoeffs M k`: at most `2 * k` coefficients (degree `≤ 2k - 1`). -/
theorem btModAmpNatCoeffs_length_le {M k : Nat} (hk : 1 ≤ k) :
    (btModAmpNatCoeffs M k).length ≤ 2 * k := by
  simpa [btModAmpNatCoeffs, List.length_map] using btModAmpPoly_length_le hk

/-- Every coefficient of `btModAmpNatCoeffs M k` is strictly less than `M` (for `M > 0`). -/
theorem btModAmpNatCoeffs_lt {M k : Nat} (hM : 0 < M) :
    ∀ c ∈ btModAmpNatCoeffs M k, c < M := by
  intro c hc
  simp only [btModAmpNatCoeffs, List.mem_map] at hc
  rcases hc with ⟨z, _, rfl⟩
  exact (intModNat_spec hM z).1

private theorem evalNatUnivar_map_intModNat {M : Nat} (hM : 0 < M) (y : Nat) :
    ∀ ps : List ℤ,
      ((evalNatUnivar (ps.map (intModNat M)) y : Nat) : ℤ) % (M : ℤ) =
        evalZPoly ps (y : ℤ) % (M : ℤ)
  | [] => by simp [evalNatUnivar, evalZPoly]
  | a :: as => by
      simp only [List.map_cons, evalNatUnivar, evalZPoly, Nat.cast_add, Nat.cast_mul]
      rw [Int.add_emod, (intModNat_spec hM a).2, Int.mul_emod,
        evalNatUnivar_map_intModNat hM y as, ← Int.mul_emod, ← Int.add_emod]

/-- **Unsigned Modular Specification of `btModAmpNatCoeffs` (`btModAmpNatCoeffs_spec`):**
for every modulus `m ≥ 1` (prime or composite) and `k ≥ 1`, evaluating
`btModAmpNatCoeffs (m ^ k) k` at any `y : Nat` maps `y % m = 0` to `0 (mod m^k)` and
`y % m = 1` to `1 (mod m^k)`. -/
theorem btModAmpNatCoeffs_spec {m k : Nat} (hm : 0 < m) (hk : 1 ≤ k) (y : Nat) :
    (y % m = 0 → evalNatUnivar (btModAmpNatCoeffs (m ^ k) k) y % m ^ k = 0) ∧
    (y % m = 1 → evalNatUnivar (btModAmpNatCoeffs (m ^ k) k) y % m ^ k = 1 % m ^ k) := by
  have hMk : 0 < m ^ k := Nat.pow_pos hm
  have hcongr :
      ((evalNatUnivar (btModAmpNatCoeffs (m ^ k) k) y : Nat) : ℤ) % ((m ^ k : Nat) : ℤ) =
        btModAmpEval k (y : ℤ) % ((m ^ k : Nat) : ℤ) := by
    rw [btModAmpNatCoeffs, evalNatUnivar_map_intModNat hMk y, evalZPoly_btModAmpPoly]
  constructor
  · intro hy0
    have hdvd : (m : ℤ) ∣ (y : ℤ) := by
      exact_mod_cast Nat.dvd_of_mod_eq_zero hy0
    have hamp : (m : ℤ) ^ k ∣ btModAmpEval k (y : ℤ) := btModAmp_dvd_zero hk hdvd
    have hmod0 : btModAmpEval k (y : ℤ) % ((m ^ k : Nat) : ℤ) = 0 := by
      rw [Nat.cast_pow]; exact Int.emod_eq_zero_of_dvd hamp
    rw [hmod0] at hcongr
    exact Int.ofNat.inj (by simpa [← Int.natCast_emod] using hcongr)
  · intro hy1
    have hdvd : (m : ℤ) ∣ ((y : ℤ) - 1) := by
      have h1 : 1 ≤ y := by
        by_contra hlt
        have hyz : y = 0 := by omega
        subst hyz; simp at hy1
      have hdiv : m ∣ (y - 1) := by
        rw [Nat.dvd_iff_mod_eq_zero]
        have : y = m * (y / m) + 1 := by
          have := Nat.div_add_mod y m; omega
        have : y - 1 = m * (y / m) := by omega
        rw [this, Nat.mul_mod_right]
      have hz : (y : ℤ) - 1 = ((y - 1 : Nat) : ℤ) := by omega
      rw [hz]
      exact_mod_cast hdiv
    have hamp : (m : ℤ) ^ k ∣ (btModAmpEval k (y : ℤ) - 1) := btModAmp_dvd_one hk hdvd
    have hmod1 : btModAmpEval k (y : ℤ) % ((m ^ k : Nat) : ℤ) = (1 : ℤ) % ((m ^ k : Nat) : ℤ) := by
      rw [Nat.cast_pow]
      exact Int.ModEq.symm (Int.modEq_iff_dvd.mpr hamp)
    rw [hmod1] at hcongr
    exact Int.ofNat.inj (by simpa [← Int.natCast_emod] using hcongr)

/-! ## Section 3: Composite Modulus Splitting via CRT & Lucas's Theorem -/

/-- **Lucas Base-`p` Digit Lemma (`choose_prime_pow_mod`):**
for any prime `p`, `S : Nat`, and digit index `j : Nat`,
`Nat.choose S (p ^ j) % p = (S / p ^ j) % p`. -/
theorem choose_prime_pow_mod {p : Nat} (hp : p.Prime) :
    ∀ (j S : Nat), Nat.choose S (p ^ j) % p = (S / p ^ j) % p
  | 0, S => by simp
  | j + 1, S => by
      have : Fact p.Prime := ⟨hp⟩
      have hluc := Choose.choose_modEq_choose_mod_mul_choose_div_nat
        (n := S) (k := p ^ (j + 1)) (p := p)
      have hmod0 : p ^ (j + 1) % p = 0 := by
        rw [pow_succ, Nat.mul_mod_left]
      have hdiv : p ^ (j + 1) / p = p ^ j := by
        rw [pow_succ, Nat.mul_div_cancel _ hp.pos]
      rw [hmod0, hdiv, Nat.choose_zero_right, Nat.one_mul] at hluc
      change Nat.choose S (p ^ (j + 1)) % p = Nat.choose (S / p) (p ^ j) % p at hluc
      rw [hluc, choose_prime_pow_mod hp j (S / p), Nat.div_div_eq_div_mul, ← pow_succ']

/-- **Prime-Power Divisibility via Binomial Coefficients (`prime_pow_dvd_iff_forall_choose`):**
for any prime `p` and exponent `e`, `p ^ e ∣ S` iff `p ∣ Nat.choose S (p ^ j)` for all `j < e`. -/
theorem prime_pow_dvd_iff_forall_choose {p : Nat} (hp : p.Prime) :
    ∀ (e S : Nat), p ^ e ∣ S ↔ ∀ j < e, p ∣ Nat.choose S (p ^ j)
  | 0, S => by simp
  | e + 1, S => by
      constructor
      · intro h j hj
        rw [Nat.dvd_iff_mod_eq_zero, choose_prime_pow_mod hp j S]
        obtain ⟨q, rfl⟩ := h
        have hsplit : p ^ (e + 1) = p ^ j * p ^ (e + 1 - j) := by
          rw [← pow_add]; congr 1; omega
        rw [hsplit, mul_assoc, Nat.mul_div_cancel_left _ (Nat.pow_pos hp.pos)]
        have hpos : 1 ≤ e + 1 - j := by omega
        have hpow : p ∣ p ^ (e + 1 - j) := dvd_pow_self p (by omega)
        exact Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left hpow q)
      · intro hall
        have hpS : p ∣ S := by
          have h0 := hall 0 (Nat.zero_lt_succ e)
          simpa using h0
        obtain ⟨q, rfl⟩ := hpS
        have hq : p ^ e ∣ q := by
          rw [prime_pow_dvd_iff_forall_choose hp e q]
          intro j hj
          have h1 := hall (j + 1) (Nat.succ_lt_succ hj)
          rw [Nat.dvd_iff_mod_eq_zero, choose_prime_pow_mod hp (j + 1) (p * q),
            pow_succ', ← Nat.div_div_eq_div_mul, Nat.mul_div_cancel_left q hp.pos] at h1
          rw [Nat.dvd_iff_mod_eq_zero, choose_prime_pow_mod hp j q]
          exact h1
        obtain ⟨r, rfl⟩ := hq
        exact ⟨r, by rw [pow_succ', mul_assoc]⟩

/-- Computable generator of all `k`-element order-preserving sublists of a list `xs`. -/
def chooseSublists {α : Type} : Nat → List α → List (List α)
  | 0, _ => [[]]
  | _ + 1, [] => []
  | k + 1, a :: xs => (chooseSublists k xs).map (a :: ·) ++ chooseSublists (k + 1) xs

/-- Every sublist emitted by `chooseSublists k xs` has exact length `k`. -/
theorem chooseSublists_mem_length {α : Type} :
    ∀ (k : Nat) (xs : List α) (sub : List α),
      sub ∈ chooseSublists k xs → sub.length = k
  | 0, _, sub, h => by
      simp only [chooseSublists, List.mem_singleton] at h
      subst h; rfl
  | _ + 1, [], _, h => by simp [chooseSublists] at h
  | k + 1, a :: xs, sub, h => by
      simp only [chooseSublists, List.mem_append, List.mem_map] at h
      rcases h with ⟨sub', h', rfl⟩ | h'
      · simp [chooseSublists_mem_length k xs sub' h']
      · exact chooseSublists_mem_length (k + 1) xs sub h'

/-- Every element of a sublist emitted by `chooseSublists k xs` belongs to `xs`. -/
theorem chooseSublists_mem_subset {α : Type} :
    ∀ (k : Nat) (xs : List α) (sub : List α),
      sub ∈ chooseSublists k xs → ∀ u ∈ sub, u ∈ xs
  | 0, _, sub, h, u, hu => by
      simp only [chooseSublists, List.mem_singleton] at h
      subst h; cases hu
  | _ + 1, [], _, h, _, _ => by simp [chooseSublists] at h
  | k + 1, a :: xs, sub, h, u, hu => by
      simp only [chooseSublists, List.mem_append, List.mem_map] at h
      rcases h with ⟨sub', h', rfl⟩ | h'
      · simp only [List.mem_cons] at hu ⊢
        rcases hu with rfl | hu'
        · exact Or.inl rfl
        · exact Or.inr (chooseSublists_mem_subset k xs sub' h' u hu')
      · exact List.mem_cons_of_mem a (chooseSublists_mem_subset (k + 1) xs sub h' u hu)

/-- Exact count of sublists in `chooseSublists k xs` equals `Nat.choose xs.length k`. -/
theorem chooseSublists_length {α : Type} :
    ∀ (k : Nat) (xs : List α), (chooseSublists k xs).length = Nat.choose xs.length k
  | 0, _ => by simp [chooseSublists]
  | k + 1, [] => by simp [chooseSublists]
  | k + 1, a :: xs => by
      simp only [chooseSublists, List.length_append, List.length_map, List.length_cons,
        Nat.choose_succ_succ, chooseSublists_length k xs, chooseSublists_length (k + 1) xs]

/-- **Elementary Symmetric Polynomial Identity on Boolean Lists (`elemSym_eq_choose_count`):**
the number of `k`-element sublists of `bs` whose entries are all `true` equals
`Nat.choose (bs.count true) k`. -/
theorem elemSym_eq_choose_count :
    ∀ (k : Nat) (bs : List Bool),
      (chooseSublists k bs).countP (fun sub => sub.all id) = Nat.choose (bs.count true) k
  | 0, _ => by simp [chooseSublists]
  | k + 1, [] => by simp [chooseSublists]
  | k + 1, b :: bs => by
      simp only [chooseSublists, List.countP_append, List.countP_map, Function.comp_def,
        List.all_cons, id_eq]
      cases b with
      | false =>
          have h0 : (chooseSublists k bs).countP (fun sub => false && sub.all id) = 0 := by
            simp
          rw [h0, Nat.zero_add, List.count_cons_of_ne (by decide : false ≠ true)]
          exact elemSym_eq_choose_count (k + 1) bs
      | true =>
          have h1 : (chooseSublists k bs).countP (fun sub => true && sub.all id) =
              (chooseSublists k bs).countP (fun sub => sub.all id) := by
            simp
          rw [h1, elemSym_eq_choose_count k bs, elemSym_eq_choose_count (k + 1) bs,
            List.count_cons_self, Nat.choose_succ_succ]

private theorem coprime_finset_prod_right {a : Nat} {s : Finset Nat} {f : Nat → Nat}
    (h : ∀ b ∈ s, Nat.Coprime a (f b)) : Nat.Coprime a (∏ b ∈ s, f b) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert b s hb ih =>
      rw [Finset.prod_insert hb]
      exact (h b (Finset.mem_insert_self b s)).mul_right
        (ih fun c hc => h c (Finset.mem_insert_of_mem hc))

private theorem finset_prod_dvd_of_coprime_nat {s : Finset Nat} {f : Nat → Nat} {S : Nat}
    (hcop : Set.Pairwise (↑s : Set Nat) (fun a b => Nat.Coprime (f a) (f b)))
    (hdvd : ∀ a ∈ s, f a ∣ S) : (∏ a ∈ s, f a) ∣ S := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.prod_insert ha]
      have haS : f a ∣ S := hdvd a (Finset.mem_insert_self a s)
      have hsS : (∏ b ∈ s, f b) ∣ S :=
        ih (hcop.mono (by simp [Finset.subset_insert]))
          (fun b hb => hdvd b (Finset.mem_insert_of_mem hb))
      have hca : Nat.Coprime (f a) (∏ b ∈ s, f b) :=
        coprime_finset_prod_right fun b hb =>
          hcop (Finset.mem_insert_self a s) (Finset.mem_insert_of_mem hb)
            (fun h => ha (h ▸ hb))
      exact hca.mul_dvd_of_dvd_of_dvd haS hsS

/-- **CRT Divisibility Factorization (`dvd_iff_forall_primeFactors_pow_dvd`):**
for every `m ≥ 1`, `m ∣ S` iff `p ^ (m.factorization p) ∣ S` for every `p ∈ m.primeFactors`. -/
theorem dvd_iff_forall_primeFactors_pow_dvd {m : Nat} (hm : m ≠ 0) (S : Nat) :
    m ∣ S ↔ ∀ p ∈ m.primeFactors, p ^ (m.factorization p) ∣ S := by
  constructor
  · intro h p _
    exact dvd_trans (Nat.ordProj_dvd m p) h
  · intro hall
    rw [← Nat.prod_factorization_pow_eq_self hm]
    rw [Finsupp.prod]
    have hcop : Set.Pairwise (↑m.factorization.support : Set Nat)
        (fun p q => Nat.Coprime (p ^ m.factorization p) (q ^ m.factorization q)) := by
      intro p hp q hq hpq
      have hp' : p.Prime := Nat.prime_of_mem_primeFactors (by simpa [Nat.support_factorization] using hp)
      have hq' : q.Prime := Nat.prime_of_mem_primeFactors (by simpa [Nat.support_factorization] using hq)
      exact ((Nat.coprime_primes hp' hq').mpr hpq).pow _ _
    exact finset_prod_dvd_of_coprime_nat hcop fun p hp =>
      hall p (by simpa [Nat.support_factorization] using hp)

/-- **Composite `MOD_m` Reduction Theorem (`modM_iff_exists_prime_elemSym`):**
for every modulus `m ≥ 2` (prime or arbitrary composite) and Boolean input list `bs`,
`MOD_m(bs) = true` (`(bs.count true) % m ≠ 0`) iff there exists a prime divisor `p ∈ m.primeFactors`
and exponent `j < m.factorization p` (with bounded fan-in `p ^ j < m`) such that the
`p ^ j`-th elementary symmetric polynomial on `bs` is nonzero modulo `p`. -/
theorem modM_iff_exists_prime_elemSym {m : Nat} (hm : 2 ≤ m) (bs : List Bool) :
    decide ((bs.count true) % m ≠ 0) = true ↔
      ∃ p ∈ m.primeFactors, ∃ j < m.factorization p,
        (chooseSublists (p ^ j) bs).countP (fun sub => sub.all id) % p ≠ 0 := by
  have hm0 : m ≠ 0 := by omega
  simp only [decide_eq_true_eq, ne_eq, ← Nat.dvd_iff_mod_eq_zero]
  rw [dvd_iff_forall_primeFactors_pow_dvd hm0]
  push Not
  constructor
  · rintro ⟨p, hp, hndvd⟩
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
    rw [prime_pow_dvd_iff_forall_choose hp_prime] at hndvd
    push Not at hndvd
    rcases hndvd with ⟨j, hj, hnd⟩
    refine ⟨p, hp, j, hj, ?_⟩
    rw [elemSym_eq_choose_count]
    exact hnd
  · rintro ⟨p, hp, j, hj, hnd⟩
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
    refine ⟨p, hp, ?_⟩
    rw [prime_pow_dvd_iff_forall_choose hp_prime]
    push Not
    refine ⟨j, hj, ?_⟩
    rwa [elemSym_eq_choose_count] at hnd

/-- Every prime-power fan-in `p ^ j` arising from `p ∈ m.primeFactors` and `j < m.factorization p`
is strictly bounded by `m`. -/
theorem primePow_fanIn_lt {m p j : Nat} (hm : 2 ≤ m) (hp : p ∈ m.primeFactors)
    (hj : j < m.factorization p) : p ^ j < m := by
  have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
  have h1 : p ^ (j + 1) ∣ p ^ (m.factorization p) := pow_dvd_pow p (Nat.succ_le_of_lt hj)
  have h2 : p ^ (j + 1) ≤ m := Nat.le_of_dvd (by omega) (dvd_trans h1 (Nat.ordProj_dvd m p))
  have h3 : p ^ j < p ^ (j + 1) := by
    rw [pow_succ]
    have hpos : 0 < p ^ j := Nat.pow_pos hp_prime.pos
    have hp2 : 2 ≤ p := hp_prime.two_le
    nlinarith
  exact Nat.lt_of_lt_of_le h3 h2

/-! ## Section 4: Uniform Small-Seed Valiant–Vazirani `OR` & `MAJ`-Top Derandomization -/

/-- Linear search for the least prime in `[start, start + fuel]`. -/
def findPrimeFrom (start : Nat) : Nat → Nat
  | 0 => start
  | fuel + 1 => if start.Prime then start else findPrimeFrom (start + 1) fuel

private theorem findPrimeFrom_spec :
    ∀ (fuel start : Nat), (∃ q, start ≤ q ∧ q ≤ start + fuel ∧ q.Prime) →
      (findPrimeFrom start fuel).Prime ∧
        start ≤ findPrimeFrom start fuel ∧ findPrimeFrom start fuel ≤ start + fuel
  | 0, start, ⟨q, h1, h2, hq⟩ => by
      have heq : q = start := by omega
      subst heq
      exact ⟨hq, Nat.le_refl _, by simp [findPrimeFrom]⟩
  | fuel + 1, start, ⟨q, h1, h2, hq⟩ => by
      unfold findPrimeFrom
      by_cases hp : start.Prime
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hp)]
        exact ⟨hp, Nat.le_refl _, by omega⟩
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hp)]
        have hgt : start + 1 ≤ q := by
          have hne : q ≠ start := fun h => hp (h ▸ hq)
          omega
        have ih := findPrimeFrom_spec fuel (start + 1) ⟨q, hgt, by omega, hq⟩
        exact ⟨ih.1, by omega, by omega⟩

/-- Deterministically computable prime `vvPrime s` satisfying `4 * s < vvPrime s ≤ 8 * s + 2`. -/
def vvPrime (s : Nat) : Nat :=
  findPrimeFrom (4 * s + 1) (4 * s + 1)

/-- Bertrand's postulate specification of `vvPrime s`: prime and in `(4 * s, 8 * s + 2]`. -/
theorem vvPrime_spec (s : Nat) :
    (vvPrime s).Prime ∧ 4 * s < vvPrime s ∧ vvPrime s ≤ 8 * s + 2 := by
  have hex := Nat.exists_prime_lt_and_le_two_mul (4 * s + 1) (by omega)
  rcases hex with ⟨q, hqp, hlt, hle⟩
  have hres := findPrimeFrom_spec (4 * s + 1) (4 * s + 1) ⟨q, by omega, by omega, hqp⟩
  unfold vvPrime
  exact ⟨hres.1, by omega, by omega⟩

/-- Affine pairwise-independent hash `i ↦ (a * i + b) % q`. -/
def vvHash (q a b i : Nat) : Nat :=
  (a * i + b) % q

private theorem vvHash_zmod_val {q : Nat} [NeZero q] (a b i : Nat) :
    ((a : ZMod q) * (i : ZMod q) + (b : ZMod q)).val = vvHash q a b i := by
  have h : ((a : ZMod q) * (i : ZMod q) + (b : ZMod q)) = ((a * i + b : Nat) : ZMod q) := by
    push_cast; rfl
  rw [h, ZMod.val_natCast, vvHash]

/-- Single-coordinate uniformity of `vvHash` over `ZMod q × ZMod q`: for every prime `q`,
index `i`, and bucket size `B ≤ q`, exactly `q * B` pairs `(a, b)` satisfy `vvHash q a b i < B`. -/
theorem vvHash_single_count {q : Nat} [Fact q.Prime] (i : Nat) {B : Nat} (hB : B ≤ q) :
    (Finset.univ.filter fun ab : ZMod q × ZMod q =>
      vvHash q ab.1.val ab.2.val i < B).card = q * B := by
  have hbij :
      (Finset.univ.filter fun ab : ZMod q × ZMod q =>
        vvHash q ab.1.val ab.2.val i < B).card =
      (Finset.univ.filter fun au : ZMod q × ZMod q => au.2.val < B).card := by
    refine Finset.card_bij (fun ab _ => (ab.1, ab.1 * (i : ZMod q) + ab.2)) ?_ ?_ ?_
    · intro ab hab
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hab ⊢
      have hval : (ab.1 * (i : ZMod q) + ab.2).val = vvHash q ab.1.val ab.2.val i := by
        simpa [ZMod.natCast_zmod_val] using vvHash_zmod_val (q := q) ab.1.val ab.2.val i
      rwa [hval]
    · intro ab₁ _ ab₂ _ heq
      simp only [Prod.mk.injEq] at heq
      rcases heq with ⟨h1, h2⟩
      have h2' : ab₁.2 = ab₂.2 := by
        rw [h1] at h2
        exact add_left_cancel h2
      exact Prod.ext h1 h2'
    · intro au hau
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hau
      refine ⟨(au.1, au.2 - au.1 * (i : ZMod q)), ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hval :
            (au.1 * (i : ZMod q) + (au.2 - au.1 * (i : ZMod q))).val =
              vvHash q au.1.val (au.2 - au.1 * (i : ZMod q)).val i := by
          simpa [ZMod.natCast_zmod_val] using
            vvHash_zmod_val (q := q) au.1.val (au.2 - au.1 * (i : ZMod q)).val i
        rw [← hval]
        simpa [add_sub_cancel] using hau
      · exact Prod.ext rfl (add_sub_cancel _ _)
  rw [hbij]
  have hprod :
      (Finset.univ.filter fun au : ZMod q × ZMod q => au.2.val < B) =
        (Finset.univ : Finset (ZMod q)) ×ˢ (Finset.univ.filter fun u : ZMod q => u.val < B) := by
    ext ⟨a, u⟩; simp
  rw [hprod, Finset.card_product, Finset.card_univ, ZMod.card q]
  congr 1
  have hcardB : (Finset.univ.filter fun u : ZMod q => u.val < B).card = B := by
    have hbij2 :
        (Finset.univ.filter fun u : ZMod q => u.val < B).card = (Finset.range B).card := by
      refine Finset.card_bij (fun u _ => u.val) ?_ ?_ ?_
      · intro u hu
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
        exact Finset.mem_range.mpr hu
      · intro u₁ _ u₂ _ hval
        exact ZMod.val_injective q hval
      · intro r hr
        have hrB : r < B := Finset.mem_range.mp hr
        have hrq : r < q := Nat.lt_of_lt_of_le hrB hB
        refine ⟨(r : ZMod q), ?_, ZMod.val_natCast_of_lt hrq⟩
        simp [ZMod.val_natCast_of_lt hrq, hrB]
    rw [hbij2, Finset.card_range]
  exact hcardB

/-- Pairwise independence of `vvHash` over `ZMod q × ZMod q`: for distinct `i, j < q` and
`B ≤ q`, exactly `B * B` pairs `(a, b)` satisfy both `vvHash q a b i < B` and `vvHash q a b j < B`. -/
theorem vvHash_pair_count {q : Nat} [Fact q.Prime] {i j B : Nat}
    (hi : i < q) (hj : j < q) (hij : i ≠ j) (hB : B ≤ q) :
    (Finset.univ.filter fun ab : ZMod q × ZMod q =>
      vvHash q ab.1.val ab.2.val i < B ∧ vvHash q ab.1.val ab.2.val j < B).card = B * B := by
  have hdiff : ((i : ZMod q) - (j : ZMod q)) ≠ 0 := by
    intro h0
    have heq : (i : ZMod q) = (j : ZMod q) := sub_eq_zero.mp h0
    have hval := congrArg ZMod.val heq
    rw [ZMod.val_natCast_of_lt hi, ZMod.val_natCast_of_lt hj] at hval
    exact hij hval
  have hbij :
      (Finset.univ.filter fun ab : ZMod q × ZMod q =>
        vvHash q ab.1.val ab.2.val i < B ∧ vvHash q ab.1.val ab.2.val j < B).card =
      (Finset.univ.filter fun uv : ZMod q × ZMod q => uv.1.val < B ∧ uv.2.val < B).card := by
    refine Finset.card_bij
      (fun ab _ => (ab.1 * (i : ZMod q) + ab.2, ab.1 * (j : ZMod q) + ab.2)) ?_ ?_ ?_
    · intro ab hab
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hab ⊢
      have hvi : (ab.1 * (i : ZMod q) + ab.2).val = vvHash q ab.1.val ab.2.val i := by
        simpa [ZMod.natCast_zmod_val] using vvHash_zmod_val (q := q) ab.1.val ab.2.val i
      have hvj : (ab.1 * (j : ZMod q) + ab.2).val = vvHash q ab.1.val ab.2.val j := by
        simpa [ZMod.natCast_zmod_val] using vvHash_zmod_val (q := q) ab.1.val ab.2.val j
      rw [hvi, hvj]; exact hab
    · intro ab₁ _ ab₂ _ heq
      simp only [Prod.mk.injEq] at heq
      rcases heq with ⟨h1, h2⟩
      have hsub : (ab₁.1 - ab₂.1) * ((i : ZMod q) - (j : ZMod q)) = 0 := by
        calc (ab₁.1 - ab₂.1) * ((i : ZMod q) - (j : ZMod q))
            = (ab₁.1 * (i : ZMod q) + ab₁.2) - (ab₁.1 * (j : ZMod q) + ab₁.2) -
              ((ab₂.1 * (i : ZMod q) + ab₂.2) - (ab₂.1 * (j : ZMod q) + ab₂.2)) := by ring
          _ = 0 := by rw [h1, h2]; ring
      have ha : ab₁.1 = ab₂.1 := sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_right hdiff)
      have hb : ab₁.2 = ab₂.2 := by rw [ha] at h1; exact add_left_cancel h1
      exact Prod.ext ha hb
    · intro uv huv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at huv
      let d : ZMod q := (i : ZMod q) - (j : ZMod q)
      let a : ZMod q := (uv.1 - uv.2) * d⁻¹
      let b : ZMod q := uv.1 - a * (i : ZMod q)
      have hai : a * (i : ZMod q) + b = uv.1 := by dsimp only [b]; ring
      have haj : a * (j : ZMod q) + b = uv.2 := by
        have hd : d * d⁻¹ = 1 := mul_inv_cancel₀ hdiff
        dsimp only [b, a]
        calc (uv.1 - uv.2) * d⁻¹ * (j : ZMod q) + (uv.1 - (uv.1 - uv.2) * d⁻¹ * (i : ZMod q))
            = uv.1 - (uv.1 - uv.2) * (d * d⁻¹) := by dsimp only [d]; ring
          _ = uv.2 := by rw [hd]; ring
      refine ⟨(a, b), ?_, Prod.ext hai haj⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hvi : (a * (i : ZMod q) + b).val = vvHash q a.val b.val i := by
        simpa [ZMod.natCast_zmod_val] using vvHash_zmod_val (q := q) a.val b.val i
      have hvj : (a * (j : ZMod q) + b).val = vvHash q a.val b.val j := by
        simpa [ZMod.natCast_zmod_val] using vvHash_zmod_val (q := q) a.val b.val j
      rw [← hvi, ← hvj, hai, haj]
      exact huv
  rw [hbij]
  have hprod :
      (Finset.univ.filter fun uv : ZMod q × ZMod q => uv.1.val < B ∧ uv.2.val < B) =
        (Finset.univ.filter fun u : ZMod q => u.val < B) ×ˢ
        (Finset.univ.filter fun v : ZMod q => v.val < B) := by
    ext ⟨u, v⟩; simp
  rw [hprod, Finset.card_product]
  have hcardB : (Finset.univ.filter fun u : ZMod q => u.val < B).card = B := by
    have hbij2 :
        (Finset.univ.filter fun u : ZMod q => u.val < B).card = (Finset.range B).card := by
      refine Finset.card_bij (fun u _ => u.val) ?_ ?_ ?_
      · intro u hu
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
        exact Finset.mem_range.mpr hu
      · intro u₁ _ u₂ _ hval; exact ZMod.val_injective q hval
      · intro r hr
        have hrB : r < B := Finset.mem_range.mp hr
        have hrq : r < q := Nat.lt_of_lt_of_le hrB hB
        refine ⟨(r : ZMod q), ?_, ZMod.val_natCast_of_lt hrq⟩
        simp [ZMod.val_natCast_of_lt hrq, hrB]
    rw [hbij2, Finset.card_range]
  rw [hcardB]

private theorem card_isolated_ge_inclusion_exclusion {Ω α : Type} [DecidableEq α]
    (U : Finset Ω) (S : Finset α) (P : Ω → α → Prop) [∀ ω a, Decidable (P ω a)] :
    ∑ i ∈ S, (U.filter fun ω => P ω i).card ≤
      (U.filter fun ω => (S.filter fun i => P ω i).card = 1).card +
      ∑ i ∈ S, ∑ j ∈ S.erase i, (U.filter fun ω => P ω i ∧ P ω j).card := by
  have hlhs : ∑ i ∈ S, (U.filter fun ω => P ω i).card =
      ∑ ω ∈ U, (S.filter fun i => P ω i).card := by
    simp only [Finset.card_filter]
    rw [Finset.sum_comm]
  have hrhs1 : (U.filter fun ω => (S.filter fun i => P ω i).card = 1).card =
      ∑ ω ∈ U, if (S.filter fun i => P ω i).card = 1 then 1 else 0 := by
    rw [Finset.card_filter]
  have hrhs2 : ∑ i ∈ S, ∑ j ∈ S.erase i, (U.filter fun ω => P ω i ∧ P ω j).card =
      ∑ ω ∈ U, (S.filter fun i => P ω i).card * ((S.filter fun i => P ω i).card - 1) := by
    have hstep : ∑ i ∈ S, ∑ j ∈ S.erase i, (U.filter fun ω => P ω i ∧ P ω j).card =
        ∑ ω ∈ U, ∑ i ∈ S, ∑ j ∈ S.erase i, if P ω i ∧ P ω j then 1 else 0 := by
      simp only [Finset.card_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
    rw [hstep]
    refine Finset.sum_congr rfl fun ω _ => ?_
    let T := S.filter fun i => P ω i
    have hinner : ∀ i ∈ S, (∑ j ∈ S.erase i, if P ω i ∧ P ω j then 1 else 0) =
        if P ω i then (T.erase i).card else 0 := by
      intro i _
      by_cases hi : P ω i
      · simp only [hi, true_and, ↓reduceIte, T]
        rw [← Finset.filter_erase, Finset.card_filter]
      · simp [hi]
    rw [Finset.sum_congr rfl hinner]
    have hfilt : (∑ i ∈ S, if P ω i then (T.erase i).card else 0) =
        ∑ i ∈ T, (T.erase i).card := by
      rw [Finset.sum_filter]
    rw [hfilt]
    have hconst : ∀ i ∈ T, (T.erase i).card = T.card - 1 := fun i hi =>
      Finset.card_erase_of_mem hi
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul]
  rw [hlhs, hrhs1, hrhs2, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun ω _ => ?_
  set c := (S.filter fun i => P ω i).card
  match c with
  | 0 => simp
  | 1 => simp
  | c + 2 =>
      simp only [Nat.reduceEqDiff, ↓reduceIte, zero_add]
      have hsub1 : c + 2 - 1 = c + 1 := by omega
      rw [hsub1]
      nlinarith

private theorem exists_isolation_scale {c q : Nat} (hc : 1 ≤ c) (hq : 4 * c < q) :
    ∃ k ≤ Nat.log2 q, q < 4 * (c * 2 ^ k) ∧ 2 * (c * 2 ^ k) ≤ q := by
  have hrec : ∀ bound : Nat, ∀ k : Nat, 2 * (c * 2 ^ k) ≤ q → q < c * 2 ^ (k + bound) →
      ∃ k' ≤ Nat.log2 q, q < 4 * (c * 2 ^ k') ∧ 2 * (c * 2 ^ k') ≤ q := by
    intro bound
    induction bound with
    | zero =>
        intro k hle hgt
        rw [Nat.add_zero] at hgt
        omega
    | succ b ih =>
        intro k hle hgt
        by_cases hnext : 2 * (c * 2 ^ (k + 1)) ≤ q
        · exact ih (k + 1) hnext (by simpa [Nat.add_assoc, Nat.add_comm 1 b] using hgt)
        · refine ⟨k, ?_, ?_, hle⟩
          · have hpow : 2 ^ k ≤ q := by
              have : 1 * 2 ^ k ≤ c * 2 ^ k := Nat.mul_le_mul_right _ hc
              omega
            have hq0 : q ≠ 0 := by omega
            exact (Nat.le_log2 hq0).mpr hpow
          · have hmul2 : c * (2 ^ k * 2) = 2 * (c * 2 ^ k) := by ring
            rw [pow_succ, hmul2] at hnext
            omega
  have hgt0 : q < c * 2 ^ (0 + (Nat.log2 q + 1)) := by
    have hlt : q < 2 ^ (Nat.log2 q + 1) := by
      rw [Nat.log2_eq_log_two]
      exact Nat.lt_pow_succ_log_self (by decide : 1 < 2) q
    have hmul : 2 ^ (Nat.log2 q + 1) ≤ c * 2 ^ (Nat.log2 q + 1) := by
      simpa [Nat.one_mul] using Nat.mul_le_mul_right (2 ^ (Nat.log2 q + 1)) hc
    simpa [Nat.zero_add] using Nat.lt_of_lt_of_le hlt hmul
  exact hrec (Nat.log2 q + 1) 0 (by omega) hgt0

/-- **Valiant–Vazirani Isolation Lower Bound (`vv_isolation_card_ge`):**
for any nonempty set `S ⊆ Finset.range s` with prime `q > 4 * s`, there exists a bucket scale
`k ≤ Nat.log2 q` isolating a unique element of `S` for at least `q^2 / 8` pairs `(a, b)`. -/
theorem vv_isolation_card_ge {s q : Nat} [Fact q.Prime] (hqs : 4 * s < q)
    {S : Finset Nat} (hSsub : ∀ i ∈ S, i < s) (hSne : S.Nonempty) :
    ∃ k ≤ Nat.log2 q,
      q * q ≤ 8 * (Finset.univ.filter fun ab : ZMod q × ZMod q =>
        (S.filter fun i => vvHash q ab.1.val ab.2.val i < 2 ^ k).card = 1).card := by
  have hc1 : 1 ≤ S.card := Finset.card_pos.mpr hSne
  have hcs : S.card ≤ s := by
    have hsub : S ⊆ Finset.range s := fun i hi => Finset.mem_range.mpr (hSsub i hi)
    exact (Finset.card_le_card hsub).trans (by simp)
  obtain ⟨k, hk, hgt, hle⟩ := exists_isolation_scale hc1 (by omega : 4 * S.card < q)
  refine ⟨k, hk, ?_⟩
  have hBk : 2 ^ k ≤ q := by
    have : 1 * 2 ^ k ≤ S.card * 2 ^ k := Nat.mul_le_mul_right _ hc1
    omega
  have hie := card_isolated_ge_inclusion_exclusion (U := (Finset.univ : Finset (ZMod q × ZMod q))) S
    (fun ab i => vvHash q ab.1.val ab.2.val i < 2 ^ k)
  have hsingle : ∑ i ∈ S,
      (Finset.univ.filter fun ab : ZMod q × ZMod q =>
        vvHash q ab.1.val ab.2.val i < 2 ^ k).card = S.card * (q * 2 ^ k) := by
    have hcongr : ∀ i ∈ S,
        (Finset.univ.filter fun ab : ZMod q × ZMod q =>
          vvHash q ab.1.val ab.2.val i < 2 ^ k).card = q * 2 ^ k :=
      fun i _ => vvHash_single_count i hBk
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, smul_eq_mul]
  have hpair : ∑ i ∈ S, ∑ j ∈ S.erase i,
      (Finset.univ.filter fun ab : ZMod q × ZMod q =>
        vvHash q ab.1.val ab.2.val i < 2 ^ k ∧ vvHash q ab.1.val ab.2.val j < 2 ^ k).card =
      S.card * (S.card - 1) * (2 ^ k * 2 ^ k) := by
    have houter : ∀ i ∈ S,
        (∑ j ∈ S.erase i,
          (Finset.univ.filter fun ab : ZMod q × ZMod q =>
            vvHash q ab.1.val ab.2.val i < 2 ^ k ∧ vvHash q ab.1.val ab.2.val j < 2 ^ k).card) =
        (S.card - 1) * (2 ^ k * 2 ^ k) := by
      intro i hi
      have hinner : ∀ j ∈ S.erase i,
          (Finset.univ.filter fun ab : ZMod q × ZMod q =>
            vvHash q ab.1.val ab.2.val i < 2 ^ k ∧ vvHash q ab.1.val ab.2.val j < 2 ^ k).card =
          2 ^ k * 2 ^ k := by
        intro j hj
        have hji : j ≠ i := (Finset.mem_erase.mp hj).1
        have hjS : j ∈ S := (Finset.mem_erase.mp hj).2
        have hiq : i < q := by have := hSsub i hi; omega
        have hjq : j < q := by have := hSsub j hjS; omega
        exact vvHash_pair_count hiq hjq hji.symm hBk
      rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem hi]
    rw [Finset.sum_congr rfl houter, Finset.sum_const, smul_eq_mul, mul_assoc]
  rw [hsingle, hpair] at hie
  set u := S.card * 2 ^ k
  set iso := (Finset.univ.filter fun ab : ZMod q × ZMod q =>
    (S.filter fun i => vvHash q ab.1.val ab.2.val i < 2 ^ k).card = 1).card
  have hu1 : S.card * (q * 2 ^ k) = u * q := by dsimp only [u]; ring
  have hu2 : S.card * (S.card - 1) * (2 ^ k * 2 ^ k) ≤ u * u := by
    have hle1 : S.card - 1 ≤ S.card := Nat.sub_le _ _
    have hmul := Nat.mul_le_mul_left S.card hle1
    have hmul2 := Nat.mul_le_mul_right (2 ^ k * 2 ^ k) hmul
    have heq : S.card * S.card * (2 ^ k * 2 ^ k) = u * u := by dsimp only [u]; ring
    exact heq ▸ hmul2
  rw [hu1] at hie
  have hiso : u * q ≤ iso + u * u := Nat.le_trans hie (Nat.add_le_add_left hu2 iso)
  have h8 : q * q ≤ 8 * u * (q - u) := by
    have h4u : q ≤ 4 * u := by omega
    have h2qu : q ≤ 2 * (q - u) := by omega
    have hmul := Nat.mul_le_mul h4u h2qu
    have heq : 4 * u * (2 * (q - u)) = 8 * u * (q - u) := by ring
    exact heq ▸ hmul
  have h8' : 8 * u * (q - u) ≤ 8 * iso := by
    have huq : u ≤ q := by omega
    have hsub : u * (q - u) ≤ iso := by
      have : u * (q - u) + u * u = u * q := by
        rw [← Nat.mul_add, Nat.sub_add_cancel huq]
      omega
    have := Nat.mul_le_mul_left 8 hsub
    simpa [Nat.mul_assoc] using this
  exact Nat.le_trans h8 h8'

/-- Count of active wires in `ys` hashing into bucket `[0, 2^k)` under `(a, b) mod q`. -/
def vvBucketSum (q a b k : Nat) (ys : List Bool) : Nat :=
  ((List.range ys.length).filter fun i =>
    ys[i]?.getD false && decide (vvHash q a b i < 2 ^ k)).length

/-- Single-trial Valiant–Vazirani `OR` polynomial evaluated modulo prime `p` (`≥ 2`):
returns `1 - ∏_{k=0}^{log₂ q} (1 - S_k^{p-1}) mod p`, having zero false positives and
value `1 mod p` whenever any scale `k` isolates a unique `true` bit. -/
def vvTrialVal (p q a b : Nat) (ys : List Bool) : Nat :=
  let prod := (List.range (Nat.log2 q + 1)).foldl
    (fun acc k =>
      let s := vvBucketSum q a b k ys
      (acc * (1 + (p - 1) * (s ^ (p - 1) % p))) % p)
    1
  (1 + (p - 1) * prod) % p

private theorem foldl_mul_mod_zero {α : Type} (p : Nat) (f : α → Nat) :
    ∀ (l : List α) (init : Nat),
      (init % p = 0 ∨ ∃ k ∈ l, f k % p = 0) →
      (l.foldl (fun acc k => (acc * f k) % p) init) % p = 0
  | [], init, h => by
      rcases h with h0 | ⟨_, hmem, _⟩
      · exact h0
      · cases hmem
  | a :: as, init, h => by
      simp only [List.foldl_cons]
      apply foldl_mul_mod_zero p f as ((init * f a) % p)
      rcases h with h0 | ⟨k, hk, hfk⟩
      · left
        rw [Nat.mod_mod, Nat.mul_mod, h0, Nat.zero_mul, Nat.zero_mod]
      · simp only [List.mem_cons] at hk
        rcases hk with rfl | hmem
        · left
          rw [Nat.mod_mod, Nat.mul_mod, hfk, Nat.mul_zero, Nat.zero_mod]
        · right; exact ⟨k, hmem, hfk⟩

private theorem foldl_mul_mod_one {α : Type} (p : Nat) (f : α → Nat) :
    ∀ (l : List α) (init : Nat),
      init % p = 1 % p → (∀ k ∈ l, f k % p = 1 % p) →
      (l.foldl (fun acc k => (acc * f k) % p) init) % p = 1 % p
  | [], init, hinit, _ => hinit
  | a :: as, init, hinit, hall => by
      simp only [List.foldl_cons]
      apply foldl_mul_mod_one p f as ((init * f a) % p)
      · rw [Nat.mod_mod, Nat.mul_mod, hinit, hall a List.mem_cons_self, ← Nat.mul_mod, Nat.mul_one]
      · exact fun k hk => hall k (List.mem_cons_of_mem a hk)

/-- Zero false positives for `vvTrialVal`: when `ys` has no `true` entries, `vvTrialVal = 0`. -/
theorem vvTrialVal_all_false {p : Nat} (hp : 2 ≤ p) (q a b : Nat) {ys : List Bool}
    (hfalse : ys.any id = false) : vvTrialVal p q a b ys = 0 := by
  unfold vvTrialVal
  have hzero : ∀ k, vvBucketSum q a b k ys = 0 := by
    intro k
    unfold vvBucketSum
    rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
    intro i hi
    have hil : i < ys.length := List.mem_range.mp hi
    have hyi : ys[i] = false := by
      have hmem : ys[i] ∈ ys := List.getElem_mem hil
      have hall := List.any_eq_false.mp hfalse ys[i] hmem
      simpa using hall
    simp [List.getElem?_eq_getElem hil, hyi]
  have hprod :
      ((List.range (Nat.log2 q + 1)).foldl
        (fun acc k => (acc * (1 + (p - 1) * (vvBucketSum q a b k ys ^ (p - 1) % p))) % p) 1) % p =
      1 % p := by
    apply foldl_mul_mod_one p _ _ 1 rfl
    intro k _
    rw [hzero k, Nat.zero_pow (by omega : 0 < p - 1)]
    simp
  rw [Nat.add_mod, Nat.mul_mod, hprod, ← Nat.mul_mod, Nat.mul_one, ← Nat.add_mod]
  have hp1 : 1 + (p - 1) = p := by omega
  rw [hp1, Nat.mod_self]

/-- Isolation implies exact `1` output for `vvTrialVal`. -/
theorem vvTrialVal_eq_one_of_isolated {p : Nat} (hp : 2 ≤ p) (q a b k : Nat)
    (hk : k ≤ Nat.log2 q) (ys : List Bool) (hiso : vvBucketSum q a b k ys = 1) :
    vvTrialVal p q a b ys = 1 := by
  unfold vvTrialVal
  have hprod0 :
      ((List.range (Nat.log2 q + 1)).foldl
        (fun acc j => (acc * (1 + (p - 1) * (vvBucketSum q a b j ys ^ (p - 1) % p))) % p) 1) % p =
      0 := by
    apply foldl_mul_mod_zero p _ _ 1
    right
    refine ⟨k, List.mem_range.mpr (by omega), ?_⟩
    rw [hiso, Nat.one_pow, Nat.mod_eq_of_lt (by omega : 1 < p)]
    have hp1 : 1 + (p - 1) * 1 = p := by omega
    rw [hp1, Nat.mod_self]
  rw [Nat.add_mod, Nat.mul_mod, hprod0, Nat.mul_zero, Nat.zero_mod, Nat.add_zero,
    Nat.mod_mod, Nat.mod_eq_of_lt (by omega : 1 < p)]

/-- Boosted `R`-trial Valiant–Vazirani `OR` evaluator modulo prime `p`:
returns `1 - ∏_{t=0}^{R-1} (1 - vvTrialVal_t) mod p`. -/
def vvBoostedVal {q R : Nat} (p : Nat) (rs : Fin R → ZMod q × ZMod q) (ys : List Bool) : Nat :=
  let prod := (List.finRange R).foldl
    (fun acc t =>
      (acc * (1 + (p - 1) * vvTrialVal p q (rs t).1.val (rs t).2.val ys)) % p)
    1
  (1 + (p - 1) * prod) % p

/-- Zero false positives for `vvBoostedVal` across all `R`-tuple seeds. -/
theorem vvBoostedVal_all_false {p q R : Nat} (hp : 2 ≤ p)
    (rs : Fin R → ZMod q × ZMod q) {ys : List Bool} (hfalse : ys.any id = false) :
    vvBoostedVal p rs ys = 0 := by
  unfold vvBoostedVal
  have hprod :
      ((List.finRange R).foldl
        (fun acc t =>
          (acc * (1 + (p - 1) * vvTrialVal p q (rs t).1.val (rs t).2.val ys)) % p) 1) % p =
      1 % p := by
    apply foldl_mul_mod_one p _ _ 1 rfl
    intro t _
    rw [vvTrialVal_all_false hp q _ _ hfalse]
    simp
  rw [Nat.add_mod, Nat.mul_mod, hprod, ← Nat.mul_mod, Nat.mul_one, ← Nat.add_mod]
  have hp1 : 1 + (p - 1) = p := by omega
  rw [hp1, Nat.mod_self]

/-- If any trial `t : Fin R` outputs `1`, then `vvBoostedVal` outputs `1`. -/
theorem vvBoostedVal_eq_one_of_exists {p q R : Nat} (hp : 2 ≤ p)
    (rs : Fin R → ZMod q × ZMod q) (ys : List Bool)
    (hex : ∃ t : Fin R, vvTrialVal p q (rs t).1.val (rs t).2.val ys = 1) :
    vvBoostedVal p rs ys = 1 := by
  unfold vvBoostedVal
  rcases hex with ⟨t₀, ht₀⟩
  have hprod0 :
      ((List.finRange R).foldl
        (fun acc t =>
          (acc * (1 + (p - 1) * vvTrialVal p q (rs t).1.val (rs t).2.val ys)) % p) 1) % p =
      0 := by
    apply foldl_mul_mod_zero p _ _ 1
    right
    refine ⟨t₀, List.mem_finRange t₀, ?_⟩
    rw [ht₀]
    have hp1 : 1 + (p - 1) * 1 = p := by omega
    rw [hp1, Nat.mod_self]
  rw [Nat.add_mod, Nat.mul_mod, hprod0, Nat.mul_zero, Nat.zero_mod, Nat.add_zero,
    Nat.mod_mod, Nat.mod_eq_of_lt (by omega : 1 < p)]

/-- **Exponential Error Decay of `vvBoostedVal` (`vvBoostedVal_bad_card_le`):**
whenever `ys.any id = true` and `q > 4 * ys.length` is prime, the number of `R`-tuple seeds
`rs : Fin R → ZMod q × ZMod q` on which `vvBoostedVal p rs ys ≠ 1` satisfies
`8 ^ R * bad.card ≤ 7 ^ R * (q * q) ^ R`. -/
theorem vvBoostedVal_bad_card_le {p q R : Nat} [Fact q.Prime] (hp : 2 ≤ p)
    {ys : List Bool} (hqs : 4 * ys.length < q) (htrue : ys.any id = true) :
    8 ^ R * (Finset.univ.filter fun rs : Fin R → ZMod q × ZMod q =>
      vvBoostedVal p rs ys ≠ 1).card ≤ 7 ^ R * (q * q) ^ R := by
  let S : Finset Nat := (Finset.range ys.length).filter fun i => ys[i]?.getD false = true
  have hSsub : ∀ i ∈ S, i < ys.length := fun i hi =>
    Finset.mem_range.mp (Finset.mem_filter.mp hi).1
  have hSne : S.Nonempty := by
    obtain ⟨b, hb_mem, hb_true⟩ := List.any_eq_true.mp htrue
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hb_mem
    refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, ?_⟩⟩
    simpa [List.getElem?_eq_getElem hi] using hb_true
  obtain ⟨k, hk, hiso_card⟩ := vv_isolation_card_ge hqs hSsub hSne
  let good1 : Finset (ZMod q × ZMod q) := Finset.univ.filter fun ab =>
    (S.filter fun i => vvHash q ab.1.val ab.2.val i < 2 ^ k).card = 1
  let bad1 : Finset (ZMod q × ZMod q) := Finset.univ.filter fun ab =>
    (S.filter fun i => vvHash q ab.1.val ab.2.val i < 2 ^ k).card ≠ 1
  have hsplit : good1.card + bad1.card = q * q := by
    have hunion : good1 ∪ bad1 = Finset.univ := by
      ext ab; simp only [good1, bad1, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
        true_and, iff_true]; exact em _
    have hdisj : Disjoint good1 bad1 := Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_prod,
      ZMod.card q]
  have hiso' : q * q ≤ 8 * good1.card := hiso_card
  have hbad1_le : 8 * bad1.card ≤ 7 * (q * q) := by omega
  have hbucket_eq : ∀ ab : ZMod q × ZMod q,
      vvBucketSum q ab.1.val ab.2.val k ys =
        (S.filter fun i => vvHash q ab.1.val ab.2.val i < 2 ^ k).card := by
    intro ab
    unfold vvBucketSum
    have hnd : ((List.range ys.length).filter fun i =>
        ys[i]?.getD false && decide (vvHash q ab.1.val ab.2.val i < 2 ^ k)).Nodup :=
      (List.nodup_range).filter _
    rw [← List.toFinset_card_of_nodup hnd]
    congr 1
    ext i
    simp only [S, List.mem_toFinset, List.mem_filter, List.mem_range, Bool.and_eq_true,
      decide_eq_true_eq, Finset.mem_filter, Finset.mem_range]
    tauto
  have hsub : (Finset.univ.filter fun rs : Fin R → ZMod q × ZMod q =>
      vvBoostedVal p rs ys ≠ 1) ⊆
      Fintype.piFinset (fun _ : Fin R => bad1) := by
    intro rs hrs
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hrs
    rw [Fintype.mem_piFinset]
    intro t
    simp only [bad1, Finset.mem_filter, Finset.mem_univ, true_and]
    intro h1
    apply hrs
    apply vvBoostedVal_eq_one_of_exists hp rs ys
    refine ⟨t, vvTrialVal_eq_one_of_isolated hp q _ _ k hk ys ?_⟩
    rw [hbucket_eq, h1]
  have hcard_le : (Finset.univ.filter fun rs : Fin R → ZMod q × ZMod q =>
      vvBoostedVal p rs ys ≠ 1).card ≤ bad1.card ^ R := by
    calc (Finset.univ.filter fun rs : Fin R → ZMod q × ZMod q =>
            vvBoostedVal p rs ys ≠ 1).card
        ≤ (Fintype.piFinset (fun _ : Fin R => bad1)).card := Finset.card_le_card hsub
      _ = ∏ _ : Fin R, bad1.card := Fintype.card_piFinset _
      _ = bad1.card ^ R := by simp
  calc 8 ^ R * (Finset.univ.filter fun rs : Fin R → ZMod q × ZMod q =>
          vvBoostedVal p rs ys ≠ 1).card
      ≤ 8 ^ R * bad1.card ^ R := Nat.mul_le_mul_left _ hcard_le
    _ = (8 * bad1.card) ^ R := (Nat.mul_pow 8 bad1.card R).symm
    _ ≤ (7 * (q * q)) ^ R := Nat.pow_le_pow_left hbad1_le R
    _ = 7 ^ R * (q * q) ^ R := Nat.mul_pow 7 (q * q) R

/-- Explicit round count `vvRounds S = 6 * (Nat.log2 (4 * S + 1) + 1)` guaranteeing union-bound
error `< 1 / 4` across up to `S` `OR` gates simultaneously. -/
def vvRounds (S : Nat) : Nat :=
  6 * (Nat.log2 (4 * S + 1) + 1)

/-- Elementary `Nat` exponential bound `4 * S * 7 ^ (vvRounds S) < 8 ^ (vvRounds S)` (using
`2 * 7 ^ 6 = 235298 < 262144 = 8 ^ 6`). -/
theorem vvRounds_union_bound (S : Nat) :
    4 * S * 7 ^ vvRounds S < 8 ^ vvRounds S := by
  have hstep : 2 * 7 ^ 6 ≤ 8 ^ 6 := by decide
  have hpow : ∀ t : Nat, 2 ^ t * (7 ^ 6) ^ t ≤ (8 ^ 6) ^ t := by
    intro t
    rw [← Nat.mul_pow]
    exact Nat.pow_le_pow_left hstep t
  have hlog : 4 * S < 2 ^ (Nat.log2 (4 * S + 1) + 1) := by
    have hlt : 4 * S + 1 < 2 ^ (Nat.log2 (4 * S + 1) + 1) := by
      rw [Nat.log2_eq_log_two]
      exact Nat.lt_pow_succ_log_self (by decide : 1 < 2) (4 * S + 1)
    omega
  unfold vvRounds
  rw [pow_mul, pow_mul]
  have hpos : 0 < (7 ^ 6) ^ (Nat.log2 (4 * S + 1) + 1) := Nat.pow_pos (by decide)
  exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hlog hpos) (hpow _)

/-- **Shared-Seed Deterministic `MAJ`-Top Derandomization (`shared_seed_majority_exact`):**
if at most `S` gate-level error events each occur on a `≤ (7/8)^R` fraction of the seed space
`Ω = (Fin R → ZMod q × ZMod q)` with `R = vvRounds S`, then strictly more than `3/4` (hence
strictly more than `1/2`) of all seeds avoid every error simultaneously; consequently, taking the
majority over `Ω` recovers the target Boolean value `b` deterministically and with zero error. -/
theorem shared_seed_majority_exact {q S : Nat} [Fact q.Prime] (G : Finset Nat) (hGS : G.card ≤ S)
    (bad : Nat → Finset (Fin (vvRounds S) → ZMod q × ZMod q))
    (hbad : ∀ g ∈ G, 8 ^ vvRounds S * (bad g).card ≤ 7 ^ vvRounds S * (q * q) ^ vvRounds S)
    (b : Bool) (evalSeed : (Fin (vvRounds S) → ZMod q × ZMod q) → Bool)
    (hgood : ∀ rs, (∀ g ∈ G, rs ∉ bad g) → evalSeed rs = b) :
    decide (2 * (Finset.univ.filter fun rs => evalSeed rs = true).card >
      (q * q) ^ vvRounds S) = b := by
  have hq : q.Prime := Fact.out
  let R := vvRounds S
  let tot := (q * q) ^ R
  let Ubad : Finset (Fin R → ZMod q × ZMod q) := G.biUnion bad
  have hUcard : Ubad.card ≤ ∑ g ∈ G, (bad g).card := Finset.card_biUnion_le
  have h8U : 8 ^ R * Ubad.card ≤ S * 7 ^ R * tot := by
    calc 8 ^ R * Ubad.card
        ≤ 8 ^ R * ∑ g ∈ G, (bad g).card := Nat.mul_le_mul_left _ hUcard
      _ = ∑ g ∈ G, 8 ^ R * (bad g).card := Finset.mul_sum _ _ _
      _ ≤ ∑ _g ∈ G, 7 ^ R * tot := Finset.sum_le_sum fun g hg => hbad g hg
      _ = G.card * (7 ^ R * tot) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ S * (7 ^ R * tot) := Nat.mul_le_mul_right _ hGS
      _ = S * 7 ^ R * tot := by ring
  have h4U : 4 * Ubad.card < tot := by
    have hpos : 0 < tot := Nat.pow_pos (Nat.mul_pos hq.pos hq.pos)
    have hlt := vvRounds_union_bound S
    have h1 : 8 ^ R * (4 * Ubad.card) = 4 * (8 ^ R * Ubad.card) := by ring
    have h2 : 4 * (S * 7 ^ R * tot) = (4 * S * 7 ^ R) * tot := by ring
    have h3 : 8 ^ R * (4 * Ubad.card) < 8 ^ R * tot := by
      calc 8 ^ R * (4 * Ubad.card)
          = 4 * (8 ^ R * Ubad.card) := h1
        _ ≤ 4 * (S * 7 ^ R * tot) := Nat.mul_le_mul_left 4 h8U
        _ = (4 * S * 7 ^ R) * tot := h2
        _ < 8 ^ R * tot := Nat.mul_lt_mul_of_pos_right hlt hpos
    exact Nat.lt_of_mul_lt_mul_left h3
  have hcard_univ : (Finset.univ : Finset (Fin R → ZMod q × ZMod q)).card = tot := by
    simp [tot, Fintype.card_prod, ZMod.card q]
  cases b with
  | false =>
      have hsub : (Finset.univ.filter fun rs => evalSeed rs = true) ⊆ Ubad := by
        intro rs hrs
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hrs
        by_contra hnot
        have hall : ∀ g ∈ G, rs ∉ bad g := fun g hg hmem =>
          hnot (Finset.mem_biUnion.mpr ⟨g, hg, hmem⟩)
        have hf := hgood rs hall
        rw [hrs] at hf
        cases hf
      have hle : (Finset.univ.filter fun rs => evalSeed rs = true).card ≤ Ubad.card :=
        Finset.card_le_card hsub
      dsimp only [tot, R] at h4U
      exact decide_eq_false (by omega)
  | true =>
      have hsub : (Finset.univ.filter fun rs => evalSeed rs = false) ⊆ Ubad := by
        intro rs hrs
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hrs
        by_contra hnot
        have hall : ∀ g ∈ G, rs ∉ bad g := fun g hg hmem =>
          hnot (Finset.mem_biUnion.mpr ⟨g, hg, hmem⟩)
        have ht := hgood rs hall
        rw [hrs] at ht
        cases ht
      have hle : (Finset.univ.filter fun rs => evalSeed rs = false).card ≤ Ubad.card :=
        Finset.card_le_card hsub
      have hpart :
          (Finset.univ.filter fun rs => evalSeed rs = true).card +
          (Finset.univ.filter fun rs => evalSeed rs = false).card = tot := by
        have hunion :
            (Finset.univ.filter fun rs => evalSeed rs = true) ∪
            (Finset.univ.filter fun rs => evalSeed rs = false) = Finset.univ := by
          ext rs; simp
        have hdisj : Disjoint
            (Finset.univ.filter fun rs => evalSeed rs = true)
            (Finset.univ.filter fun rs => evalSeed rs = false) :=
          Finset.disjoint_filter.mpr fun _ _ h1 h2 => by rw [h1] at h2; cases h2
        rw [← Finset.card_union_of_disjoint hdisj, hunion, hcard_univ]
      dsimp only [tot, R] at h4U hpart
      exact decide_eq_true (by omega)

/-! ## Section 5: Multilinear Polynomial Algebra, Layer Absorption, & Uniform `SYM⁺` Compilation -/

/-- A single nonnegative weighted multilinear term `(coeff, vars)` over Boolean inputs. -/
abbrev MLTerm := Nat × List Nat

/-- A nonnegative multilinear polynomial represented as a list of `(coeff, vars)` terms. -/
abbrev MLPoly := List MLTerm

/-- Evaluate a multilinear polynomial `P` on a Boolean assignment `x : Nat → Bool`. -/
def evalMLPoly (P : MLPoly) (x : Nat → Bool) : Nat :=
  (P.map fun t => if t.2.all x then t.1 else 0).sum

/-- Empty multilinear polynomial evaluates to `0`. -/
@[simp] theorem evalMLPoly_nil (x : Nat → Bool) : evalMLPoly [] x = 0 := rfl

/-- Head-cons unfolding of `evalMLPoly`. -/
@[simp] theorem evalMLPoly_cons (t : MLTerm) (ts : MLPoly) (x : Nat → Bool) :
    evalMLPoly (t :: ts) x = (if t.2.all x then t.1 else 0) + evalMLPoly ts x := rfl

/-- Constant multilinear polynomial `c`. -/
def mlConst (c : Nat) : MLPoly := [(c, [])]

/-- Single-variable multilinear polynomial `x_v`. -/
def mlVar (v : Nat) : MLPoly := [(1, [v])]

/-- Addition of multilinear polynomials via term concatenation. -/
def mlAdd (P Q : MLPoly) : MLPoly := P ++ Q

/-- Scalar multiplication of a multilinear polynomial. -/
def mlScale (c : Nat) (P : MLPoly) : MLPoly := P.map fun t => (c * t.1, t.2)

/-- Product of two multilinear polynomials. -/
def mlMul (P Q : MLPoly) : MLPoly :=
  P.flatMap fun t₁ => Q.map fun t₂ => (t₁.1 * t₂.1, t₁.2 ++ t₂.2)

/-- Canonicalize a monomial's variable list by sorting and deduplicating. -/
def canonVars (vs : List Nat) : List Nat := (vs.mergeSort (· ≤ ·)).dedup

/-- Insert a term into a key-deduplicated association list modulo `M`. -/
def mlInsertMod (M c : Nat) (vs : List Nat) : MLPoly → MLPoly
  | [] => [(c % M, vs)]
  | (c', vs') :: rest =>
      if vs' = vs then ((c' + c) % M, vs') :: rest
      else (c', vs') :: mlInsertMod M c vs rest

/-- Canonicalize and collect like monomials of `P` modulo `M`, keeping weights `< M` and
distinct monomial variable lists. -/
def mlCollectMod (M : Nat) (P : MLPoly) : MLPoly :=
  P.foldl (fun acc t => mlInsertMod M t.1 (canonVars t.2) acc) []

/-- Natural power of a multilinear polynomial, collecting modulo `M` at each step. -/
def mlPowMod (M : Nat) (P : MLPoly) : Nat → MLPoly
  | 0 => mlCollectMod M (mlConst 1)
  | k + 1 => mlCollectMod M (mlMul P (mlPowMod M P k))

/-- Compose a dense univariate `Nat` polynomial `cs` with `P`, collecting modulo `M`. -/
def mlEvalUnivarMod (M : Nat) : List Nat → MLPoly → MLPoly
  | [], _ => []
  | a :: as, P => mlCollectMod M (mlAdd (mlConst a) (mlMul P (mlEvalUnivarMod M as P)))

/-- Evaluation of `mlConst`. -/
@[simp] theorem evalMLPoly_const (c : Nat) (x : Nat → Bool) : evalMLPoly (mlConst c) x = c := by
  simp [mlConst]

/-- Evaluation of `mlVar`. -/
@[simp] theorem evalMLPoly_var (v : Nat) (x : Nat → Bool) :
    evalMLPoly (mlVar v) x = if x v then 1 else 0 := by simp [mlVar]

/-- Evaluation of `mlAdd`. -/
@[simp] theorem evalMLPoly_add (P Q : MLPoly) (x : Nat → Bool) :
    evalMLPoly (mlAdd P Q) x = evalMLPoly P x + evalMLPoly Q x := by
  simp [evalMLPoly, mlAdd, List.map_append, List.sum_append]

/-- Evaluation of `mlScale`. -/
@[simp] theorem evalMLPoly_scale (c : Nat) (P : MLPoly) (x : Nat → Bool) :
    evalMLPoly (mlScale c P) x = c * evalMLPoly P x := by
  induction P with
  | nil => simp [mlScale]
  | cons t ts ih =>
      change evalMLPoly ((c * t.1, t.2) :: mlScale c ts) x = c * evalMLPoly (t :: ts) x
      simp only [evalMLPoly_cons, ih, Nat.mul_add]
      cases t.2.all x <;> simp

/-- Evaluation of `mlMul`. -/
@[simp] theorem evalMLPoly_mul (P Q : MLPoly) (x : Nat → Bool) :
    evalMLPoly (mlMul P Q) x = evalMLPoly P x * evalMLPoly Q x := by
  induction P with
  | nil => simp [mlMul]
  | cons t ts ih =>
      have hhead : evalMLPoly (Q.map fun t₂ => (t.1 * t₂.1, t.2 ++ t₂.2)) x =
          (if t.2.all x then t.1 else 0) * evalMLPoly Q x := by
        clear ih
        induction Q with
        | nil => simp
        | cons u us ihq =>
            simp only [List.map_cons, evalMLPoly_cons, List.all_append, ihq, Nat.mul_add]
            cases t.2.all x <;> cases u.2.all x <;> simp
      change evalMLPoly (mlAdd (Q.map fun t₂ => (t.1 * t₂.1, t.2 ++ t₂.2)) (mlMul ts Q)) x = _
      rw [evalMLPoly_add, hhead, ih, evalMLPoly_cons, Nat.add_mul]

/-- Evaluation of a concatenation of multilinear polynomials. -/
@[simp] theorem evalMLPoly_append (P Q : MLPoly) (x : Nat → Bool) :
    evalMLPoly (P ++ Q) x = evalMLPoly P x + evalMLPoly Q x := evalMLPoly_add P Q x

/-- A Boolean-guarded weight equals the weight times the `{0, 1}` indicator. -/
theorem ite_weight_eq_mul (c : Bool) (a : Nat) :
    (if c = true then a else 0) = a * (if c = true then 1 else 0) := by
  cases c <;> simp

private theorem canonVars_mem_iff (vs : List Nat) (v : Nat) : v ∈ canonVars vs ↔ v ∈ vs := by
  unfold canonVars; rw [List.mem_dedup]; exact (List.mergeSort_perm vs (· ≤ ·)).mem_iff

private theorem canonVars_length_le (vs : List Nat) : (canonVars vs).length ≤ vs.length := by
  unfold canonVars
  have h1 := List.Sublist.length_le (List.dedup_sublist (vs.mergeSort (· ≤ ·)))
  have h2 := List.length_mergeSort vs (le := (· ≤ ·))
  omega

private theorem canonVars_all (vs : List Nat) (x : Nat → Bool) :
    (canonVars vs).all x = vs.all x := by
  apply Bool.eq_iff_iff.mpr; simp only [List.all_eq_true]
  exact ⟨fun h v hv => h v ((canonVars_mem_iff vs v).mpr hv),
    fun h v hv => h v ((canonVars_mem_iff vs v).mp hv)⟩

private theorem evalMLPoly_mlInsertMod (M c : Nat) (vs : List Nat) (acc : MLPoly)
    (x : Nat → Bool) :
    evalMLPoly (mlInsertMod M c vs acc) x % M =
      (evalMLPoly acc x + if vs.all x then c else 0) % M := by
  induction acc with
  | nil =>
      simp only [mlInsertMod, evalMLPoly_nil, evalMLPoly_cons, Nat.zero_add, Nat.add_zero]
      cases vs.all x <;> simp
  | cons t ts ih =>
      rcases t with ⟨c', vs'⟩; unfold mlInsertMod
      by_cases h : vs' = vs
      · rw [ite_eq_left_of_eq_true _ _ (eq_true h)]; subst h
        simp only [evalMLPoly_cons]
        cases vs'.all x with
        | false => simp
        | true => simp only [↓reduceIte]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_right_comm]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false h)]
        simp only [evalMLPoly_cons] at ih ⊢
        rw [Nat.add_mod, ih, ← Nat.add_mod, Nat.add_assoc]

/-- Exact modular evaluation preservation of `mlCollectMod`. -/
theorem evalMLPoly_mlCollectMod (M : Nat) (P : MLPoly) (x : Nat → Bool) :
    evalMLPoly (mlCollectMod M P) x % M = evalMLPoly P x % M := by
  have hgen : ∀ (l acc : MLPoly),
      evalMLPoly (l.foldl (fun a t => mlInsertMod M t.1 (canonVars t.2) a) acc) x % M =
        (evalMLPoly acc x + evalMLPoly l x) % M := by
    intro l; induction l with
    | nil => intro acc; simp
    | cons t ts ih =>
        intro acc
        simp only [List.foldl_cons, evalMLPoly_cons] at ih ⊢
        rw [ih, Nat.add_mod, evalMLPoly_mlInsertMod, canonVars_all, ← Nat.add_mod, Nat.add_assoc]
  simpa [mlCollectMod] using hgen P []

/-- Modular negation gadget `1 + (p - 1) * Q`, collected modulo `p`. -/
def mlNotFac (p : Nat) (Q : MLPoly) : MLPoly :=
  mlCollectMod p (mlAdd (mlConst 1) (mlScale (p - 1) Q))

/-- Modular evaluation of `mlNotFac` in terms of any residue representative `e` of `Q`. -/
theorem evalMLPoly_mlNotFac (p : Nat) (Q : MLPoly) (x : Nat → Bool) {e : Nat}
    (h : evalMLPoly Q x % p = e % p) :
    evalMLPoly (mlNotFac p Q) x % p = (1 + (p - 1) * e) % p := by
  rw [mlNotFac, evalMLPoly_mlCollectMod, evalMLPoly_add, evalMLPoly_const, evalMLPoly_scale]
  exact Nat.ModEq.add_left 1 (Nat.ModEq.mul_left (p - 1) h)

/-- Modular evaluation of a collected product in terms of residue representatives. -/
theorem evalMLPoly_collect_mul (p : Nat) (A B : MLPoly) (x : Nat → Bool) {a b : Nat}
    (ha : evalMLPoly A x % p = a % p) (hb : evalMLPoly B x % p = b % p) :
    evalMLPoly (mlCollectMod p (mlMul A B)) x % p = (a * b) % p := by
  rw [evalMLPoly_mlCollectMod, evalMLPoly_mul]
  exact Nat.ModEq.mul ha hb

private theorem mlInsertMod_mem_keys (M c : Nat) (vs : List Nat) :
    ∀ (l : MLPoly) (k : List Nat), k ∈ (mlInsertMod M c vs l).map Prod.snd →
      k = vs ∨ k ∈ l.map Prod.snd
  | [], _, hm => by simp [mlInsertMod] at hm; exact Or.inl hm
  | (c', vs') :: rest, k, hm => by
      unfold mlInsertMod at hm
      by_cases h : vs' = vs
      · rw [ite_eq_left_of_eq_true _ _ (eq_true h)] at hm
        simp only [List.map_cons, List.mem_cons] at hm ⊢
        rcases hm with rfl | hm'; exact Or.inl h; exact Or.inr (Or.inr hm')
      · rw [ite_eq_right_of_eq_false _ _ (eq_false h)] at hm
        simp only [List.map_cons, List.mem_cons] at hm ⊢
        rcases hm with rfl | hm'
        · exact Or.inr (Or.inl rfl)
        · rcases mlInsertMod_mem_keys M c vs rest k hm' with rfl | hk
          · exact Or.inl rfl
          · exact Or.inr (Or.inr hk)

private theorem mlInsertMod_nodup (M c : Nat) (vs : List Nat) :
    ∀ acc : MLPoly, (acc.map Prod.snd).Nodup → ((mlInsertMod M c vs acc).map Prod.snd).Nodup
  | [], _ => by simp [mlInsertMod]
  | (c', vs') :: rest, hnd => by
      simp only [List.map_cons, List.nodup_cons] at hnd; unfold mlInsertMod
      by_cases h : vs' = vs
      · rw [ite_eq_left_of_eq_true _ _ (eq_true h)]
        simp [hnd]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false h)]
        simp only [List.map_cons, List.nodup_cons]
        refine ⟨fun hm => ?_, mlInsertMod_nodup M c vs rest hnd.2⟩
        rcases mlInsertMod_mem_keys M c vs rest vs' hm with heq | hm'
        · exact h heq
        · exact hnd.1 hm'

private theorem mlInsertMod_wf {M v D : Nat} (hM : 0 < M) {c : Nat} {vs : List Nat}
    (hlen : vs.length ≤ D) (hlt : ∀ u ∈ vs, u < v) :
    ∀ acc : MLPoly,
      (∀ t ∈ acc, t.1 < M ∧ t.2.length ≤ D ∧ ∀ u ∈ t.2, u < v) →
      ∀ t ∈ mlInsertMod M c vs acc, t.1 < M ∧ t.2.length ≤ D ∧ ∀ u ∈ t.2, u < v
  | [], _ => fun t ht => by
      simp only [mlInsertMod, List.mem_singleton] at ht; subst ht
      exact ⟨Nat.mod_lt _ hM, hlen, hlt⟩
  | (c', vs') :: rest, hacc => by
      unfold mlInsertMod
      have hh := hacc (c', vs') List.mem_cons_self
      have htl : ∀ t ∈ rest, t.1 < M ∧ t.2.length ≤ D ∧ ∀ u ∈ t.2, u < v :=
        fun t ht => hacc t (List.mem_cons_of_mem _ ht)
      by_cases h : vs' = vs
      · rw [ite_eq_left_of_eq_true _ _ (eq_true h)]
        intro t ht; simp only [List.mem_cons] at ht
        rcases ht with rfl | ht'; exact ⟨Nat.mod_lt _ hM, hh.2.1, hh.2.2⟩; exact htl t ht'
      · rw [ite_eq_right_of_eq_false _ _ (eq_false h)]
        intro t ht; simp only [List.mem_cons] at ht
        rcases ht with rfl | ht'; exact hh; exact mlInsertMod_wf hM hlen hlt rest htl t ht'

/-- Well-formedness and monomial-key deduplication of `mlCollectMod`. -/
theorem mlCollectMod_wf {M v D : Nat} (hM : 0 < M) (P : MLPoly)
    (hP : ∀ t ∈ P, t.2.length ≤ D ∧ ∀ u ∈ t.2, u < v) :
    ((mlCollectMod M P).map Prod.snd).Nodup ∧
    ∀ t ∈ mlCollectMod M P, t.1 < M ∧ t.2.length ≤ D ∧ ∀ u ∈ t.2, u < v := by
  have hgen : ∀ (l acc : MLPoly),
      (∀ t ∈ l, t.2.length ≤ D ∧ ∀ u ∈ t.2, u < v) → (acc.map Prod.snd).Nodup →
      (∀ t ∈ acc, t.1 < M ∧ t.2.length ≤ D ∧ ∀ u ∈ t.2, u < v) →
      ((l.foldl (fun a t => mlInsertMod M t.1 (canonVars t.2) a) acc).map Prod.snd).Nodup ∧
      ∀ t ∈ l.foldl (fun a t => mlInsertMod M t.1 (canonVars t.2) a) acc,
        t.1 < M ∧ t.2.length ≤ D ∧ ∀ u ∈ t.2, u < v := by
    intro l; induction l with
    | nil => intro _ _ hnd hwf; exact ⟨hnd, hwf⟩
    | cons t ts ih =>
        intro acc hl hnd hwf
        have ht := hl t List.mem_cons_self
        exact ih _ (fun q hq => hl q (List.mem_cons_of_mem _ hq))
          (mlInsertMod_nodup M t.1 (canonVars t.2) acc hnd)
          (mlInsertMod_wf hM (Nat.le_trans (canonVars_length_le t.2) ht.1)
            (fun u hu => ht.2 u ((canonVars_mem_iff t.2 u).mp hu)) acc hwf)
  exact hgen P [] hP List.nodup_nil (fun _ h => by cases h)

private def padMonomial (v D : Nat) (vs : List Nat) (h : ∀ u ∈ vs, u < v) :
    Fin D → Fin (v + 1) :=
  fun i => if hi : i.val < vs.length then
    ⟨vs[i.val], Nat.lt_succ_of_lt (h vs[i.val] (List.getElem_mem hi))⟩ else ⟨v, Nat.lt_succ_self v⟩

private theorem padMonomial_injective {v D : Nat} {vs₁ vs₂ : List Nat}
    (hlen₁ : vs₁.length ≤ D) (hlen₂ : vs₂.length ≤ D)
    (h₁ : ∀ u ∈ vs₁, u < v) (h₂ : ∀ u ∈ vs₂, u < v)
    (heq : padMonomial v D vs₁ h₁ = padMonomial v D vs₂ h₂) : vs₁ = vs₂ := by
  have hlen : vs₁.length = vs₂.length := by
    by_contra hne; rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have hv := congrFun heq ⟨vs₁.length, Nat.lt_of_lt_of_le hlt hlen₂⟩
      simp only [padMonomial, Nat.lt_irrefl, ↓reduceDIte, hlt, Fin.mk.injEq] at hv
      have := h₂ _ (List.getElem_mem hlt); omega
    · have hv := congrFun heq ⟨vs₂.length, Nat.lt_of_lt_of_le hgt hlen₁⟩
      simp only [padMonomial, Nat.lt_irrefl, ↓reduceDIte, hgt, Fin.mk.injEq] at hv
      have := h₁ _ (List.getElem_mem hgt); omega
  refine List.ext_getElem hlen fun i hi₁ hi₂ => ?_
  have hv := congrFun heq ⟨i, Nat.lt_of_lt_of_le hi₁ hlen₁⟩
  simpa only [padMonomial, hi₁, hi₂, ↓reduceDIte, Fin.mk.injEq] using hv

/-- **Combinatorial Monomial-Count Bound (`mlCollectMod_length_le`):**
any collected degree-`≤ D` multilinear polynomial over `v` variables has at most `(v + 1) ^ D`
terms. -/
theorem mlCollectMod_length_le {M v D : Nat} (hM : 0 < M) (P : MLPoly)
    (hP : ∀ t ∈ P, t.2.length ≤ D ∧ ∀ u ∈ t.2, u < v) :
    (mlCollectMod M P).length ≤ (v + 1) ^ D := by
  obtain ⟨hnd, hwf⟩ := mlCollectMod_wf hM P hP
  let Q := mlCollectMod M P
  let f : Fin Q.length → (Fin D → Fin (v + 1)) := fun i =>
    padMonomial v D Q[i.val].2 (hwf Q[i.val] (List.getElem_mem i.isLt)).2.2
  have hinj : Function.Injective f := by
    intro i j hij
    have heq := padMonomial_injective
      (hwf Q[i.val] (List.getElem_mem i.isLt)).2.1 (hwf Q[j.val] (List.getElem_mem j.isLt)).2.1
      (hwf Q[i.val] (List.getElem_mem i.isLt)).2.2 (hwf Q[j.val] (List.getElem_mem j.isLt)).2.2 hij
    have hget : (Q.map Prod.snd)[i.val]'(by simp [i.isLt]) =
        (Q.map Prod.snd)[j.val]'(by simp [j.isLt]) := by simp [heq]
    exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp hget)
  simpa [Fintype.card_fin, Fintype.card_fun] using Fintype.card_le_of_injective f hinj

/-- Exact modular evaluation of `mlPowMod`. -/
theorem evalMLPoly_mlPowMod (M : Nat) (P : MLPoly) (x : Nat → Bool) :
    ∀ k : Nat, evalMLPoly (mlPowMod M P k) x % M = (evalMLPoly P x) ^ k % M
  | 0 => by simp [mlPowMod, evalMLPoly_mlCollectMod]
  | k + 1 => by
      simp only [mlPowMod, evalMLPoly_mlCollectMod, evalMLPoly_mul]
      rw [Nat.mul_mod, evalMLPoly_mlPowMod M P x k, ← Nat.mul_mod, pow_succ']

/-- Well-formedness and degree bound `≤ k * D` for `mlPowMod`. -/
theorem mlPowMod_wf {M v D : Nat} (hM : 0 < M) (P : MLPoly)
    (hP : ∀ t ∈ P, t.2.length ≤ D ∧ ∀ u ∈ t.2, u < v) :
    ∀ k : Nat,
      (∀ t ∈ mlPowMod M P k, t.1 < M ∧ t.2.length ≤ k * D ∧ ∀ u ∈ t.2, u < v) ∧
      (mlPowMod M P k).length ≤ (v + 1) ^ (k * D)
  | 0 => by
      have hc : ∀ t ∈ mlConst 1, t.2.length ≤ 0 * D ∧ ∀ u ∈ t.2, u < v := by simp [mlConst]
      exact ⟨(mlCollectMod_wf hM _ hc).2, mlCollectMod_length_le hM _ hc⟩
  | k + 1 => by
      have ih := (mlPowMod_wf hM P hP k).1
      have hmul : ∀ t ∈ mlMul P (mlPowMod M P k), t.2.length ≤ (k + 1) * D ∧ ∀ u ∈ t.2, u < v := by
        intro t ht; simp only [mlMul, List.mem_flatMap, List.mem_map] at ht
        rcases ht with ⟨t₁, ht₁, t₂, ht₂, rfl⟩
        have h1 := hP t₁ ht₁; have h2 := ih t₂ ht₂
        refine ⟨by rw [List.length_append, Nat.succ_mul, Nat.add_comm (k * D) D]
                   exact Nat.add_le_add h1.1 h2.2.1,
          fun u hu => ?_⟩
        rcases List.mem_append.mp hu with hu₁ | hu₂; exact h1.2 u hu₁; exact h2.2.2 u hu₂
      exact ⟨(mlCollectMod_wf hM _ hmul).2, mlCollectMod_length_le hM _ hmul⟩

/-- Exact modular evaluation of `mlEvalUnivarMod`. -/
theorem evalMLPoly_mlEvalUnivarMod (M : Nat) (P : MLPoly) (x : Nat → Bool) :
    ∀ cs : List Nat,
      evalMLPoly (mlEvalUnivarMod M cs P) x % M = evalNatUnivar cs (evalMLPoly P x) % M
  | [] => by simp [mlEvalUnivarMod, evalNatUnivar]
  | a :: as => by
      simp only [mlEvalUnivarMod, evalMLPoly_mlCollectMod, evalMLPoly_add, evalMLPoly_const,
        evalMLPoly_mul, evalNatUnivar]
      rw [Nat.add_mod, Nat.mul_mod, evalMLPoly_mlEvalUnivarMod M P x as, ← Nat.mul_mod, ← Nat.add_mod]

/-- Well-formedness and degree bound `≤ (cs.length - 1) * D` for `mlEvalUnivarMod`. -/
theorem mlEvalUnivarMod_wf {M v D : Nat} (hM : 0 < M) (P : MLPoly)
    (hP : ∀ t ∈ P, t.2.length ≤ D ∧ ∀ u ∈ t.2, u < v) :
    ∀ cs : List Nat,
      (∀ t ∈ mlEvalUnivarMod M cs P,
        t.1 < M ∧ t.2.length ≤ (cs.length - 1) * D ∧ ∀ u ∈ t.2, u < v) ∧
      (mlEvalUnivarMod M cs P).length ≤ (v + 1) ^ ((cs.length - 1) * D)
  | [] => by simp [mlEvalUnivarMod]
  | a :: as => by
      have ih := (mlEvalUnivarMod_wf hM P hP as).1
      have harg : ∀ t ∈ mlAdd (mlConst a) (mlMul P (mlEvalUnivarMod M as P)),
          t.2.length ≤ ((a :: as).length - 1) * D ∧ ∀ u ∈ t.2, u < v := by
        intro t ht
        simp only [mlAdd, List.mem_append, mlConst, List.mem_singleton, mlMul,
          List.mem_flatMap, List.mem_map] at ht
        rcases ht with rfl | ⟨t₁, ht₁, t₂, ht₂, rfl⟩
        · exact ⟨Nat.zero_le _, fun _ h => by cases h⟩
        · have h1 := hP t₁ ht₁; have h2 := ih t₂ ht₂
          refine ⟨?_, fun u hu => ?_⟩
          · rw [List.length_append]
            cases as with
            | nil => simp [mlEvalUnivarMod] at ht₂
            | cons b bs =>
                simp only [List.length_cons, Nat.add_sub_cancel] at h2 ⊢
                rw [Nat.succ_mul, Nat.add_comm (bs.length * D) D]; exact Nat.add_le_add h1.1 h2.2.1
          · rcases List.mem_append.mp hu with hu₁ | hu₂; exact h1.2 u hu₁; exact h2.2.2 u hu₂
      exact ⟨(mlCollectMod_wf hM _ harg).2, mlCollectMod_length_le hM _ harg⟩

/-- Nested modular reduction `(((v % M₁) % M₂) ⋯ ) % M_L` used by the uniform `SYM⁺` top gate. -/
def foldModuli : List Nat → Nat → Nat
  | [], v => v
  | M :: ms, v => foldModuli ms (v % M)

/-- Concrete uniform `SYM⁺` circuit on `n` Boolean inputs: a nonnegative integer multilinear
polynomial `terms` of degree `≤ deg` and weights `< weightBound`, fed into a computable symmetric
top gate `V ↦ decide (foldModuli moduli V > thresh)`. -/
structure UniformSymPlusCircuit (n : Nat) where
  -- Degree upper bound of all monomials.
  deg : Nat
  -- Chain of positive moduli applied sequentially before the final threshold test.
  moduli : List Nat
  -- Strict lower threshold for acceptance after applying `foldModuli`.
  thresh : Nat
  -- List of weighted multilinear monomials.
  terms : MLPoly
  -- Strict upper bound on every monomial weight.
  weightBound : Nat
  -- Every modulus in the chain is positive.
  moduli_pos : ∀ M ∈ moduli, 0 < M
  -- Every monomial is well-formed (`weight < weightBound`, `deg` bound, variables `< n`).
  terms_wf : ∀ t ∈ terms, t.1 < weightBound ∧ t.2.length ≤ deg ∧ ∀ v ∈ t.2, v < n

/-- Number of monomials in a `UniformSymPlusCircuit`. -/
def UniformSymPlusCircuit.size {n : Nat} (U : UniformSymPlusCircuit n) : Nat := U.terms.length

/-- Symmetric top gate `V ↦ decide (foldModuli U.moduli V > U.thresh)`. -/
def UniformSymPlusCircuit.symGate {n : Nat} (U : UniformSymPlusCircuit n) (V : Nat) : Bool :=
  decide (foldModuli U.moduli V > U.thresh)

/-- Evaluate the polynomial body of `U` on an assignment `x : Nat → Bool`. -/
def UniformSymPlusCircuit.evalPolyFn {n : Nat} (U : UniformSymPlusCircuit n) (x : Nat → Bool) : Nat :=
  evalMLPoly U.terms x

/-- Evaluate `U` on an assignment `x : Nat → Bool`. -/
def UniformSymPlusCircuit.evalFn {n : Nat} (U : UniformSymPlusCircuit n) (x : Nat → Bool) : Bool :=
  U.symGate (U.evalPolyFn x)

/-- Evaluate `U` on a binary input word `x : AGWord`. -/
def UniformSymPlusCircuit.eval {n : Nat} (U : UniformSymPlusCircuit n) (x : AGWord) : Bool :=
  U.evalFn (wordBit x)

/-- Upper bound `U.evalPolyFn x ≤ U.size * U.weightBound` on the polynomial sum. -/
theorem UniformSymPlusCircuit.evalPolyFn_le {n : Nat} (U : UniformSymPlusCircuit n)
    (x : Nat → Bool) : U.evalPolyFn x ≤ U.size * U.weightBound := by
  have hgen : ∀ l : MLPoly, (∀ t ∈ l, t.1 ≤ U.weightBound) →
      evalMLPoly l x ≤ l.length * U.weightBound := by
    intro l; induction l with
    | nil => intro _; simp
    | cons t ts ih =>
        intro hl; simp only [evalMLPoly_cons, List.length_cons, Nat.succ_mul] at ih ⊢
        have ht := hl t List.mem_cons_self
        have hts := ih fun u hu => hl u (List.mem_cons_of_mem _ hu)
        cases t.2.all x <;> simp <;> omega
  exact hgen U.terms fun t ht => Nat.le_of_lt (U.terms_wf t ht).1

/-- A homogeneous prime-`p` polynomial gate layer mapping `v_in` wires to `polys.length` wires,
where wire `j` outputs `decide (evalMLPoly polys[j] x % p ≠ 0)` and every polynomial has
degree `≤ localDeg`. -/
structure ModPPolyLayer (v_in : Nat) where
  -- Prime modulus of this layer.
  p : Nat
  -- Proof that `p` is prime.
  hp : p.Prime
  -- Uniform degree bound on every gate polynomial in this layer.
  localDeg : Nat
  -- One multilinear polynomial per output wire of this layer.
  polys : List MLPoly
  -- Every gate polynomial has degree `≤ localDeg` and references inputs `< v_in`.
  polys_wf : ∀ P ∈ polys, ∀ t ∈ P, t.2.length ≤ localDeg ∧ ∀ u ∈ t.2, u < v_in

/-- Evaluate a `ModPPolyLayer` on input assignment `x : Nat → Bool`. -/
def ModPPolyLayer.eval {v_in : Nat} (L : ModPPolyLayer v_in) (x : Nat → Bool) : Nat → Bool :=
  fun j => decide ((evalMLPoly (L.polys[j]?.getD []) x) % L.p ≠ 0)

/-- Fermat's Little Theorem indicator in `Nat`: for prime `p`,
`s ^ (p - 1) % p = if s % p ≠ 0 then 1 else 0`. -/
theorem nat_fermat_indicator {p : Nat} (hp : p.Prime) (s : Nat) :
    s ^ (p - 1) % p = if s % p ≠ 0 then 1 else 0 := by
  have : Fact p.Prime := ⟨hp⟩
  by_cases h0 : s % p = 0
  · simp only [h0, ne_eq, not_true_eq_false, ↓reduceIte]
    exact Nat.mod_eq_zero_of_dvd (dvd_pow (Nat.dvd_of_mod_eq_zero h0) (by have := hp.two_le; omega))
  · simp only [h0, ne_eq, not_false_eq_true, ↓reduceIte]
    have hne : (s : ZMod p) ≠ 0 := fun hz =>
      h0 (Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff s p).mp hz))
    have hflt := ZMod.pow_card_sub_one_eq_one hne
    have hval := congrArg ZMod.val hflt
    rwa [← Nat.cast_pow, ZMod.val_natCast, ZMod.val_one] at hval

/-- Amplification exponent `k` chosen so that `p ^ k > W` (`k ≥ 1`). -/
def ampExponent (p W : Nat) : Nat := Nat.log p (W + 1) + 1

/-- Specification of `ampExponent`: `1 ≤ ampExponent p W` and `W < p ^ ampExponent p W`. -/
theorem ampExponent_spec {p : Nat} (hp : 2 ≤ p) (W : Nat) :
    1 ≤ ampExponent p W ∧ W < p ^ ampExponent p W := by
  refine ⟨by simp [ampExponent], ?_⟩
  have hlt : W + 1 < p ^ ampExponent p W := Nat.lt_pow_succ_log_self (by omega : 1 < p) (W + 1)
  omega

/-- Compile a single monomial `vars` across a `ModPPolyLayer` modulo `p`. -/
def substMonomialModP {v_in : Nat} (L : ModPPolyLayer v_in) : List Nat → MLPoly
  | [] => mlCollectMod L.p (mlConst 1)
  | j :: js =>
      mlCollectMod L.p
        (mlMul (mlPowMod L.p (L.polys[j]?.getD []) (L.p - 1)) (substMonomialModP L js))

private theorem evalMLPoly_substMonomialModP {v_in : Nat} (L : ModPPolyLayer v_in)
    (x : Nat → Bool) :
    ∀ vars : List Nat,
      evalMLPoly (substMonomialModP L vars) x % L.p = if vars.all (L.eval x) then 1 else 0
  | [] => by simp [substMonomialModP, evalMLPoly_mlCollectMod, Nat.mod_eq_of_lt L.hp.one_lt]
  | j :: js => by
      simp only [substMonomialModP, evalMLPoly_mlCollectMod, evalMLPoly_mul, List.all_cons]
      rw [Nat.mul_mod, evalMLPoly_mlPowMod, evalMLPoly_substMonomialModP L x js,
        nat_fermat_indicator L.hp]
      have h1 : 1 % L.p = 1 := Nat.mod_eq_of_lt L.hp.one_lt
      by_cases hj : evalMLPoly (L.polys[j]?.getD []) x % L.p = 0
      · have hf : L.eval x j = false := by simp [ModPPolyLayer.eval, hj]
        simp [hj, hf]
      · have ht : L.eval x j = true := by simp [ModPPolyLayer.eval, hj]
        by_cases hb : js.all (L.eval x) = true <;> simp [hj, h1, ht, hb]

private theorem substMonomialModP_wf {v_in : Nat} (L : ModPPolyLayer v_in) :
    ∀ vars : List Nat,
      ∀ t ∈ substMonomialModP L vars,
        t.1 < L.p ∧ t.2.length ≤ vars.length * ((L.p - 1) * L.localDeg) ∧ ∀ u ∈ t.2, u < v_in
  | [] => by
      have hc : ∀ t ∈ mlConst 1, t.2.length ≤ 0 * ((L.p - 1) * L.localDeg) ∧ ∀ u ∈ t.2, u < v_in := by
        simp [mlConst]
      exact (mlCollectMod_wf L.hp.pos _ hc).2
  | j :: js => by
      have hpoly_wf : ∀ t ∈ L.polys[j]?.getD [], t.2.length ≤ L.localDeg ∧ ∀ u ∈ t.2, u < v_in := by
        cases hget : L.polys[j]? with
        | none => intro _ ht; cases ht
        | some P => exact L.polys_wf P (List.mem_of_getElem? hget)
      have hpow := (mlPowMod_wf L.hp.pos (L.polys[j]?.getD []) hpoly_wf (L.p - 1)).1
      have htail := substMonomialModP_wf L js
      have hmul : ∀ t ∈ mlMul (mlPowMod L.p (L.polys[j]?.getD []) (L.p - 1))
          (substMonomialModP L js),
          t.2.length ≤ (j :: js).length * ((L.p - 1) * L.localDeg) ∧ ∀ u ∈ t.2, u < v_in := by
        intro t ht; simp only [mlMul, List.mem_flatMap, List.mem_map] at ht
        rcases ht with ⟨t₁, ht₁, t₂, ht₂, rfl⟩
        have h1 := hpow t₁ ht₁; have h2 := htail t₂ ht₂
        refine ⟨by rw [List.length_append, List.length_cons, Nat.succ_mul,
                     Nat.add_comm (js.length * ((L.p - 1) * L.localDeg))]
                   exact Nat.add_le_add h1.2.1 h2.2.1, fun u hu => ?_⟩
        rcases List.mem_append.mp hu with hu₁ | hu₂; exact h1.2.2 u hu₁; exact h2.2.2 u hu₂
      exact (mlCollectMod_wf L.hp.pos _ hmul).2

/-- **Exact Top-Down `ModPPolyLayer` Absorption (`absorbModPPolyLayer`):**
absorbs `L : ModPPolyLayer v_in` into `U : UniformSymPlusCircuit v_out` via optimal degree-`(2k-1)`
Beigel–Tarui modulus amplification modulo `p ^ k` (`p ^ k > U.size * U.weightBound`). -/
def absorbModPPolyLayer {v_out v_in : Nat} (U : UniformSymPlusCircuit v_out)
    (L : ModPPolyLayer v_in) : UniformSymPlusCircuit v_in :=
  let k := ampExponent L.p (U.size * U.weightBound)
  let M := L.p ^ k
  let ampCoeffs := btModAmpNatCoeffs M k
  let newTerms := mlCollectMod M
    (U.terms.flatMap fun t =>
      mlScale t.1 (mlEvalUnivarMod M ampCoeffs (substMonomialModP L t.2)))
  { deg := (2 * k - 1) * ((L.p - 1) * L.localDeg * U.deg)
    moduli := M :: U.moduli
    thresh := U.thresh
    terms := newTerms
    weightBound := M
    moduli_pos := fun q hq => by
      rcases List.mem_cons.mp hq with rfl | hq'; exact Nat.pow_pos L.hp.pos; exact U.moduli_pos q hq'
    terms_wf := by
      have hM : 0 < M := Nat.pow_pos L.hp.pos
      have hk1 : 1 ≤ k := (ampExponent_spec L.hp.two_le _).1
      have hlen_amp : ampCoeffs.length - 1 ≤ 2 * k - 1 := by
        have h : ampCoeffs.length ≤ 2 * k := btModAmpNatCoeffs_length_le (M := M) hk1; omega
      refine (mlCollectMod_wf hM _ fun u hu => ?_).2
      simp only [List.mem_flatMap, mlScale, List.mem_map] at hu
      rcases hu with ⟨t, ht, w, hw, rfl⟩
      have ht_wf := U.terms_wf t ht
      have hsub_wf : ∀ q ∈ substMonomialModP L t.2,
          q.2.length ≤ (L.p - 1) * L.localDeg * U.deg ∧ ∀ a ∈ q.2, a < v_in := by
        intro q hq; have hq' := substMonomialModP_wf L t.2 q hq
        rw [Nat.mul_comm ((L.p - 1) * L.localDeg) U.deg]
        exact ⟨Nat.le_trans hq'.2.1 (Nat.mul_le_mul_right _ ht_wf.2.1), hq'.2.2⟩
      have hev := (mlEvalUnivarMod_wf hM _ hsub_wf ampCoeffs).1 w hw
      exact ⟨Nat.le_trans hev.2.1 (Nat.mul_le_mul_right _ hlen_amp), hev.2.2⟩ }

/-- **Exact Zero-Error Absorption Theorem (`absorbModPPolyLayer_spec`):**
absorbing any `ModPPolyLayer` preserves Boolean evaluation identically on all inputs, with exact
degree `(2k - 1) * ((p - 1) * localDeg * U.deg)` and monomial count `≤ (v_in + 1) ^ deg'`. -/
theorem absorbModPPolyLayer_spec {v_out v_in : Nat} (U : UniformSymPlusCircuit v_out)
    (L : ModPPolyLayer v_in) :
    let U' := absorbModPPolyLayer U L
    let k := ampExponent L.p (U.size * U.weightBound)
    U'.deg = (2 * k - 1) * ((L.p - 1) * L.localDeg * U.deg) ∧
    U'.weightBound = L.p ^ k ∧
    U'.size ≤ (v_in + 1) ^ U'.deg ∧
    ∀ x : Nat → Bool, U'.evalFn x = U.evalFn (L.eval x) := by
  dsimp only
  let k := ampExponent L.p (U.size * U.weightBound)
  let M := L.p ^ k
  have hM : 0 < M := Nat.pow_pos L.hp.pos
  have hk := ampExponent_spec L.hp.two_le (U.size * U.weightBound)
  refine ⟨rfl, rfl, ?_, fun x => ?_⟩
  · have hlen_amp : (btModAmpNatCoeffs M k).length - 1 ≤ 2 * k - 1 := by
      have h : (btModAmpNatCoeffs M k).length ≤ 2 * k := btModAmpNatCoeffs_length_le (M := M) hk.1
      omega
    refine mlCollectMod_length_le hM _ fun u hu => ?_
    simp only [List.mem_flatMap, mlScale, List.mem_map] at hu
    rcases hu with ⟨t, ht, w, hw, rfl⟩
    have ht_wf := U.terms_wf t ht
    have hsub_wf : ∀ q ∈ substMonomialModP L t.2,
        q.2.length ≤ (L.p - 1) * L.localDeg * U.deg ∧ ∀ a ∈ q.2, a < v_in := by
      intro q hq; have hq' := substMonomialModP_wf L t.2 q hq
      rw [Nat.mul_comm ((L.p - 1) * L.localDeg) U.deg]
      exact ⟨Nat.le_trans hq'.2.1 (Nat.mul_le_mul_right _ ht_wf.2.1), hq'.2.2⟩
    have hev := (mlEvalUnivarMod_wf hM _ hsub_wf (btModAmpNatCoeffs M k)).1 w hw
    exact ⟨Nat.le_trans hev.2.1 (Nat.mul_le_mul_right _ hlen_amp), hev.2.2⟩
  · simp only [UniformSymPlusCircuit.evalFn, UniformSymPlusCircuit.symGate,
      UniformSymPlusCircuit.evalPolyFn, absorbModPPolyLayer, foldModuli]
    rw [evalMLPoly_mlCollectMod]
    have hsum_mod : ∀ ts : MLPoly,
        evalMLPoly (ts.flatMap fun t =>
          mlScale t.1 (mlEvalUnivarMod M (btModAmpNatCoeffs M k) (substMonomialModP L t.2))) x % M =
        evalMLPoly ts (L.eval x) % M := by
      intro ts; induction ts with
      | nil => simp
      | cons t ts iht =>
          rw [List.flatMap_cons, evalMLPoly_append, evalMLPoly_cons, ite_weight_eq_mul]
          refine Nat.ModEq.add ?_ iht
          rw [evalMLPoly_scale]
          refine Nat.ModEq.mul_left t.1 ?_
          have hsub := evalMLPoly_substMonomialModP L x t.2
          have hspec := btModAmpNatCoeffs_spec L.hp.pos hk.1 (evalMLPoly (substMonomialModP L t.2) x)
          show _ % M = _ % M
          rw [evalMLPoly_mlEvalUnivarMod]
          cases hall : t.2.all (L.eval x) with
          | false =>
              simp only [hall, Bool.false_eq_true, ↓reduceIte] at hsub ⊢
              rw [hspec.1 hsub, Nat.zero_mod]
          | true => simp only [hall, ↓reduceIte] at hsub ⊢; exact hspec.2 hsub
    have hlt : evalMLPoly U.terms (L.eval x) < M :=
      Nat.lt_of_le_of_lt (U.evalPolyFn_le (L.eval x)) hk.2
    rw [hsum_mod U.terms, Nat.mod_eq_of_lt hlt]
    rfl

/-- Well-formedness of the modular negation gadget `mlNotFac`. -/
theorem mlNotFac_wf {p v D : Nat} (hp : 0 < p) (Q : MLPoly)
    (hQ : ∀ t ∈ Q, t.2.length ≤ D ∧ ∀ u ∈ t.2, u < v) :
    ∀ t ∈ mlNotFac p Q, t.1 < p ∧ t.2.length ≤ D ∧ ∀ u ∈ t.2, u < v := by
  refine (mlCollectMod_wf hp _ fun t ht => ?_).2
  simp only [mlAdd, List.mem_append, mlConst, List.mem_singleton, mlScale, List.mem_map] at ht
  rcases ht with rfl | ⟨w, hw, rfl⟩
  · exact ⟨Nat.zero_le _, fun _ h => by cases h⟩
  · exact hQ w hw

/-- Bucket polynomial `∑_{idx < |us|, h(idx) < 2^k} x_{us[idx]}` for the affine hash `(a, b) mod q`. -/
def vvBucketPoly (q a b k : Nat) (us : List Nat) : MLPoly :=
  ((List.range us.length).filter fun idx => decide (vvHash q a b idx < 2 ^ k)).map
    fun idx => (1, [us[idx]?.getD 0])

/-- Explicit `MLPoly` realizing a single-trial Valiant–Vazirani `OR` polynomial modulo prime `p`
on wire list `us`, having degree `≤ (p - 1) * (Nat.log2 q + 1)`. -/
def vvTrialMLPoly (p q a b : Nat) (us : List Nat) : MLPoly :=
  mlNotFac p ((List.range (Nat.log2 q + 1)).foldl
    (fun acc k => mlCollectMod p (mlMul acc (mlNotFac p (mlPowMod p (vvBucketPoly q a b k us) (p - 1)))))
    (mlCollectMod p (mlConst 1)))

private theorem evalMLPoly_bucket (q a b k : Nat) (us : List Nat) (x : Nat → Bool) :
    evalMLPoly (vvBucketPoly q a b k us) x = vvBucketSum q a b k (us.map x) := by
  unfold vvBucketPoly vvBucketSum; rw [List.length_map]
  have hgen : ∀ l : List Nat, (∀ idx ∈ l, idx < us.length) →
      evalMLPoly ((l.filter fun idx => decide (vvHash q a b idx < 2 ^ k)).map
        fun idx => (1, [us[idx]?.getD 0])) x =
      (l.filter fun idx => (us.map x)[idx]?.getD false && decide (vvHash q a b idx < 2 ^ k)).length := by
    intro l; induction l with
    | nil => intro _; simp
    | cons idx rest ih =>
        intro hl; have hidx := hl idx List.mem_cons_self
        have ih' := ih fun j hj => hl j (List.mem_cons_of_mem _ hj)
        have hget : (us.map x)[idx]?.getD false = x (us[idx]?.getD 0) := by
          simp [List.getElem?_eq_getElem hidx]
        simp only [List.filter_cons, hget]
        cases decide (vvHash q a b idx < 2 ^ k) with
        | false => simpa using ih'
        | true =>
            cases hxi : x (us[idx]?.getD 0) with
            | false => simpa [hxi] using ih'
            | true => simp [hxi, ih']; omega
  exact hgen (List.range us.length) fun idx h => List.mem_range.mp h

private theorem evalMLPoly_foldl_collect_mul {α : Type} (p : Nat) (x : Nat → Bool)
    (F : α → MLPoly) (f : α → Nat) (hF : ∀ a, evalMLPoly (F a) x % p = f a % p) :
    ∀ (l : List α) (accP : MLPoly) (accN : Nat), evalMLPoly accP x % p = accN % p →
      evalMLPoly (l.foldl (fun acc a => mlCollectMod p (mlMul acc (F a))) accP) x % p =
        (l.foldl (fun acc a => (acc * f a) % p) accN) % p
  | [], _, _, h => h
  | a :: as, accP, accN, h => by
      simp only [List.foldl_cons]
      apply evalMLPoly_foldl_collect_mul p x F f hF as
      rw [Nat.mod_mod]
      exact evalMLPoly_collect_mul p accP (F a) x h (hF a)

/-- Exact modular evaluation of `vvTrialMLPoly`: agrees with `vvTrialVal` modulo `p`. -/
theorem evalMLPoly_vvTrialMLPoly (p q a b : Nat) (us : List Nat) (x : Nat → Bool) :
    evalMLPoly (vvTrialMLPoly p q a b us) x % p = vvTrialVal p q a b (us.map x) % p := by
  unfold vvTrialMLPoly vvTrialVal
  dsimp only
  rw [Nat.mod_mod]
  refine evalMLPoly_mlNotFac p _ x (evalMLPoly_foldl_collect_mul p x
    (fun k => mlNotFac p (mlPowMod p (vvBucketPoly q a b k us) (p - 1)))
    (fun k => 1 + (p - 1) * (vvBucketSum q a b k (us.map x) ^ (p - 1) % p)) (fun k => ?_) _ _ 1 ?_)
  · refine evalMLPoly_mlNotFac p _ x ?_
    rw [evalMLPoly_mlPowMod, evalMLPoly_bucket, Nat.mod_mod]
  · rw [evalMLPoly_mlCollectMod, evalMLPoly_const]

private theorem foldl_mlMul_deg {α : Type} {p v_in D₁ : Nat} (hp : 0 < p) (f : α → MLPoly)
    (hf : ∀ a, ∀ t ∈ f a, t.2.length ≤ D₁ ∧ ∀ u ∈ t.2, u < v_in) :
    ∀ (l : List α) (acc : MLPoly) (Dacc : Nat),
      (∀ t ∈ acc, t.2.length ≤ Dacc ∧ ∀ u ∈ t.2, u < v_in) →
      ∀ t ∈ l.foldl (fun a x => mlCollectMod p (mlMul a (f x))) acc,
        t.2.length ≤ Dacc + D₁ * l.length ∧ ∀ u ∈ t.2, u < v_in
  | [], _, _, hacc, t, ht => by simpa using hacc t ht
  | a :: as, acc, Dacc, hacc, t, ht => by
      simp only [List.foldl_cons] at ht
      have hnext : ∀ q ∈ mlCollectMod p (mlMul acc (f a)),
          q.2.length ≤ Dacc + D₁ ∧ ∀ u ∈ q.2, u < v_in := by
        intro q hq
        have h := (mlCollectMod_wf hp (D := Dacc + D₁) (v := v_in) _ (by
          intro w hw; simp only [mlMul, List.mem_flatMap, List.mem_map] at hw
          rcases hw with ⟨t₁, ht₁, t₂, ht₂, rfl⟩
          have h1 := hacc t₁ ht₁; have h2 := hf a t₂ ht₂
          refine ⟨by rw [List.length_append]; exact Nat.add_le_add h1.1 h2.1, fun u hu => ?_⟩
          rcases List.mem_append.mp hu with hu₁ | hu₂; exact h1.2 u hu₁; exact h2.2 u hu₂)).2 q hq
        exact ⟨h.2.1, h.2.2⟩
      have hres := foldl_mlMul_deg hp f hf as _ (Dacc + D₁) hnext t ht
      refine ⟨?_, hres.2⟩
      simp only [List.length_cons]
      have : Dacc + D₁ + D₁ * as.length = Dacc + D₁ * (as.length + 1) := by ring
      omega

private theorem collect_const_one_wf {p v : Nat} (hp : 0 < p) :
    ∀ t ∈ mlCollectMod p (mlConst 1), t.2.length ≤ 0 ∧ ∀ u ∈ t.2, u < v := fun t ht => by
  have h := (mlCollectMod_wf hp (D := 0) (v := v) (mlConst 1) (by simp [mlConst])).2 t ht
  exact ⟨h.2.1, h.2.2⟩

private theorem vvTrialMLPoly_wf {p q a b v_in : Nat} (hp : 0 < p) (us : List Nat)
    (hus : ∀ u ∈ us, u < v_in) :
    ∀ t ∈ vvTrialMLPoly p q a b us,
      t.1 < p ∧ t.2.length ≤ (p - 1) * (Nat.log2 q + 1) ∧ ∀ u ∈ t.2, u < v_in := by
  have hbuck : ∀ k, ∀ t ∈ vvBucketPoly q a b k us, t.2.length ≤ 1 ∧ ∀ u ∈ t.2, u < v_in := by
    intro k t ht; simp only [vvBucketPoly, List.mem_map, List.mem_filter, List.mem_range] at ht
    rcases ht with ⟨idx, ⟨hidx, _⟩, rfl⟩
    refine ⟨by simp, fun u hu => ?_⟩
    simp at hu; subst hu
    simpa [List.getElem?_eq_getElem hidx] using hus _ (List.getElem_mem hidx)
  have hfac : ∀ k, ∀ t ∈ mlNotFac p (mlPowMod p (vvBucketPoly q a b k us) (p - 1)),
      t.2.length ≤ p - 1 ∧ ∀ u ∈ t.2, u < v_in := by
    intro k t ht
    have h := mlNotFac_wf hp _ (fun w hw => by
      have := (mlPowMod_wf hp _ (hbuck k) (p - 1)).1 w hw
      exact ⟨by simpa using this.2.1, this.2.2⟩) t ht
    exact ⟨h.2.1, h.2.2⟩
  have hprod := foldl_mlMul_deg hp _ hfac (List.range (Nat.log2 q + 1)) _ 0 (collect_const_one_wf hp)
  unfold vvTrialMLPoly
  exact mlNotFac_wf hp _ fun w hw => by simpa [List.length_range] using hprod w hw

/-- Explicit `MLPoly` realizing the boosted `R`-trial Valiant–Vazirani `OR` polynomial modulo
prime `p` for seed `rs`, with degree `≤ R * ((p - 1) * (Nat.log2 q + 1))`. -/
def vvBoostedMLPoly {q R : Nat} (p : Nat) (rs : Fin R → ZMod q × ZMod q)
    (us : List Nat) : MLPoly :=
  mlNotFac p ((List.finRange R).foldl
    (fun acc t => mlCollectMod p (mlMul acc (mlNotFac p (vvTrialMLPoly p q (rs t).1.val (rs t).2.val us))))
    (mlCollectMod p (mlConst 1)))

/-- Exact modular evaluation of `vvBoostedMLPoly`: agrees with `vvBoostedVal` modulo `p`. -/
theorem evalMLPoly_vvBoostedMLPoly {q R : Nat} (p : Nat) (rs : Fin R → ZMod q × ZMod q)
    (us : List Nat) (x : Nat → Bool) :
    evalMLPoly (vvBoostedMLPoly p rs us) x % p = vvBoostedVal p rs (us.map x) % p := by
  unfold vvBoostedMLPoly vvBoostedVal
  dsimp only
  rw [Nat.mod_mod]
  refine evalMLPoly_mlNotFac p _ x (evalMLPoly_foldl_collect_mul p x
    (fun t => mlNotFac p (vvTrialMLPoly p q (rs t).1.val (rs t).2.val us))
    (fun t => 1 + (p - 1) * vvTrialVal p q (rs t).1.val (rs t).2.val (us.map x))
    (fun t => evalMLPoly_mlNotFac p _ x (evalMLPoly_vvTrialMLPoly p q _ _ us x)) _ _ 1 ?_)
  rw [evalMLPoly_mlCollectMod, evalMLPoly_const]

/-- Well-formedness and degree bound `≤ R * ((p - 1) * (Nat.log2 q + 1))` for `vvBoostedMLPoly`. -/
theorem vvBoostedMLPoly_wf {p q R v_in : Nat} (hp : 0 < p) (rs : Fin R → ZMod q × ZMod q)
    (us : List Nat) (hus : ∀ u ∈ us, u < v_in) :
    ∀ t ∈ vvBoostedMLPoly p rs us,
      t.1 < p ∧ t.2.length ≤ R * ((p - 1) * (Nat.log2 q + 1)) ∧ ∀ u ∈ t.2, u < v_in := by
  have hfac : ∀ r : Fin R, ∀ t ∈ mlNotFac p (vvTrialMLPoly p q (rs r).1.val (rs r).2.val us),
      t.2.length ≤ (p - 1) * (Nat.log2 q + 1) ∧ ∀ u ∈ t.2, u < v_in := by
    intro r t ht
    have h := mlNotFac_wf hp _ (fun w hw => by
      have h' := vvTrialMLPoly_wf (q := q) (a := (rs r).1.val) (b := (rs r).2.val) hp us hus w hw
      exact ⟨h'.2.1, h'.2.2⟩) t ht
    exact ⟨h.2.1, h.2.2⟩
  have hprod := foldl_mlMul_deg hp _ hfac (List.finRange R) _ 0 (collect_const_one_wf hp)
  unfold vvBoostedMLPoly
  refine mlNotFac_wf hp _ fun w hw => ?_
  have h := hprod w hw
  simp only [List.length_finRange, Nat.zero_add] at h
  exact ⟨by rw [Nat.mul_comm R]; exact h.1, h.2⟩

/-- Recursive layered stack of `ModPPolyLayer`s mapping `v_in` input wires to `v_out` output wires. -/
inductive LayeredModPStack : Nat → Nat → Type where
  | nil (v : Nat) : LayeredModPStack v v
  | cons {v_in v_mid v_out : Nat} (L : ModPPolyLayer v_in)
      (hmid : L.polys.length = v_mid) (rest : LayeredModPStack v_mid v_out) :
      LayeredModPStack v_in v_out

/-- Evaluate a `LayeredModPStack` bottom-up on input assignment `x : Nat → Bool`. -/
def LayeredModPStack.eval {v_in v_out : Nat} :
    LayeredModPStack v_in v_out → (Nat → Bool) → (Nat → Bool)
  | .nil _, x => x
  | .cons L _ rest, x => rest.eval (L.eval x)

/-- Number of `ModPPolyLayer`s in a `LayeredModPStack`. -/
def LayeredModPStack.numLayers {v_in v_out : Nat} : LayeredModPStack v_in v_out → Nat
  | .nil _ => 0
  | .cons _ _ rest => rest.numLayers + 1

/-- Append two `LayeredModPStack`s sequentially. -/
def LayeredModPStack.append {v₁ v₂ v₃ : Nat} :
    LayeredModPStack v₁ v₂ → LayeredModPStack v₂ v₃ → LayeredModPStack v₁ v₃
  | .nil _, st₂ => st₂
  | .cons L hmid rest, st₂ => .cons L hmid (rest.append st₂)

/-- Evaluation of an appended stack is sequential composition. -/
theorem LayeredModPStack.eval_append {v₁ v₂ v₃ : Nat}
    (st₁ : LayeredModPStack v₁ v₂) (st₂ : LayeredModPStack v₂ v₃) (x : Nat → Bool) :
    (st₁.append st₂).eval x = st₂.eval (st₁.eval x) := by
  induction st₁ generalizing x with
  | nil _ => rfl
  | cons L _ rest ih => simp [LayeredModPStack.append, LayeredModPStack.eval, ih]

/-- Layer count of an appended stack is additive. -/
theorem LayeredModPStack.numLayers_append {v₁ v₂ v₃ : Nat}
    (st₁ : LayeredModPStack v₁ v₂) (st₂ : LayeredModPStack v₂ v₃) :
    (st₁.append st₂).numLayers = st₁.numLayers + st₂.numLayers := by
  induction st₁ with
  | nil _ => simp [LayeredModPStack.append, LayeredModPStack.numLayers]
  | cons _ _ rest ih => simp [LayeredModPStack.append, LayeredModPStack.numLayers, ih]; omega

/-- Compile a `UniformSymPlusCircuit v_out` atop a `LayeredModPStack v_in v_out` into a single
exact `UniformSymPlusCircuit v_in` by top-down iterative absorption. -/
def absorbStack {v_in v_out : Nat} :
    LayeredModPStack v_in v_out → UniformSymPlusCircuit v_out → UniformSymPlusCircuit v_in
  | .nil _, U => U
  | .cons L _ rest, U => absorbModPPolyLayer (absorbStack rest U) L

/-- Exact evaluation preservation of `absorbStack`. -/
theorem absorbStack_eval {v_in v_out : Nat} (st : LayeredModPStack v_in v_out)
    (U : UniformSymPlusCircuit v_out) (x : Nat → Bool) :
    (absorbStack st U).evalFn x = U.evalFn (st.eval x) := by
  induction st generalizing x with
  | nil _ => rfl
  | cons L _ rest ih =>
      simp only [absorbStack, LayeredModPStack.eval]
      rw [(absorbModPPolyLayer_spec (absorbStack rest U) L).2.2.2 x, ih]

/-- One-layer degree and log-weight growth recurrence for `absorbStack`. -/
def stackBoundStep (P_max D_loc W_wire : Nat) (st : Nat × Nat) : Nat × Nat :=
  let D' := (2 * (st.2 + 2)) * ((P_max + 1) * (D_loc + 1) * (st.1 + 1))
  let B' := (st.2 + 2) * (Nat.log2 (P_max + 2) + 1) + D' * (Nat.log2 (W_wire + 2) + 1) + 2
  (D', B')

/-- Iterated `L`-layer degree and log-weight ceiling for composite `ACC⁰[m] → SYM⁺` compilation. -/
def stackBoundIter (P_max D_loc W_wire D₀ B₀ : Nat) : Nat → Nat × Nat
  | 0 => (D₀, B₀)
  | L + 1 => stackBoundStep P_max D_loc W_wire (stackBoundIter P_max D_loc W_wire D₀ B₀ L)

private theorem pow_le_two_pow_mul_log2 (a e : Nat) :
    a ^ e ≤ 2 ^ (e * (Nat.log2 (a + 1) + 1)) := by
  have ha : a ≤ 2 ^ (Nat.log2 (a + 1) + 1) := by
    have hlt : a + 1 < 2 ^ (Nat.log2 (a + 1) + 1) := by
      rw [Nat.log2_eq_log_two]; exact Nat.lt_pow_succ_log_self (by decide : 1 < 2) (a + 1)
    omega
  calc a ^ e ≤ (2 ^ (Nat.log2 (a + 1) + 1)) ^ e := Nat.pow_le_pow_left ha e
    _ = 2 ^ ((Nat.log2 (a + 1) + 1) * e) := (pow_mul 2 _ e).symm
    _ = 2 ^ (e * (Nat.log2 (a + 1) + 1)) := by rw [mul_comm]

/-- Quantitative degree, weight, and size bounds for absorbing a single `ModPPolyLayer`. -/
theorem absorbModPPolyLayer_bounds {v_out v_in P_max D_loc W_wire D B : Nat}
    (U : UniformSymPlusCircuit v_out) (L : ModPPolyLayer v_in)
    (hP : L.p ≤ P_max) (hDloc : L.localDeg ≤ D_loc) (hv : v_in ≤ W_wire)
    (hUD : U.deg ≤ D) (hUB : U.size * U.weightBound + 1 ≤ 2 ^ B) :
    let U' := absorbModPPolyLayer U L
    let res := stackBoundStep P_max D_loc W_wire (D, B)
    U'.deg ≤ res.1 ∧ U'.weightBound ≤ 2 ^ res.2 ∧
    U'.size * U'.weightBound + 1 ≤ 2 ^ res.2 ∧ U'.size ≤ (v_in + 1) ^ U'.deg := by
  dsimp only
  have hspec := absorbModPPolyLayer_spec U L
  let k := ampExponent L.p (U.size * U.weightBound)
  have hk_le : k ≤ B + 1 := by
    have h1 : Nat.log L.p (U.size * U.weightBound + 1) ≤ Nat.log 2 (U.size * U.weightBound + 1) :=
      Nat.log_anti_left (by decide : 1 < 2) L.hp.two_le
    have h2 : Nat.log 2 (U.size * U.weightBound + 1) ≤ B := by
      have := Nat.log_mono_right (b := 2) hUB
      rwa [Nat.log_pow (by decide : 1 < 2)] at this
    unfold k ampExponent; omega
  have hdeg_le : (absorbModPPolyLayer U L).deg ≤ (stackBoundStep P_max D_loc W_wire (D, B)).1 := by
    rw [hspec.1]; unfold stackBoundStep; dsimp only
    exact Nat.mul_le_mul (by omega)
      (Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega))
  let D' := (stackBoundStep P_max D_loc W_wire (D, B)).1
  have hwt : (absorbModPPolyLayer U L).weightBound ≤ 2 ^ ((B + 2) * (Nat.log2 (P_max + 2) + 1)) := by
    rw [hspec.2.1]
    have h1 : L.p ^ k ≤ (P_max + 1) ^ (B + 2) :=
      Nat.le_trans (Nat.pow_le_pow_left (by omega) k) (Nat.pow_le_pow_right (by omega) (by omega))
    exact Nat.le_trans h1 (pow_le_two_pow_mul_log2 (P_max + 1) (B + 2))
  have hwt_res : (absorbModPPolyLayer U L).weightBound ≤
      2 ^ (stackBoundStep P_max D_loc W_wire (D, B)).2 :=
    Nat.le_trans hwt (Nat.pow_le_pow_right (by decide) (by unfold stackBoundStep; dsimp only; omega))
  have hsz : (absorbModPPolyLayer U L).size ≤ 2 ^ (D' * (Nat.log2 (W_wire + 2) + 1)) := by
    have h1 : (absorbModPPolyLayer U L).size ≤ (W_wire + 1) ^ D' :=
      Nat.le_trans hspec.2.2.1
        (Nat.le_trans (Nat.pow_le_pow_left (by omega) _) (Nat.pow_le_pow_right (by omega) hdeg_le))
    exact Nat.le_trans h1 (pow_le_two_pow_mul_log2 (W_wire + 1) D')
  have hmul := Nat.mul_le_mul hsz hwt
  rw [← pow_add] at hmul
  have hadd1 : (absorbModPPolyLayer U L).size * (absorbModPPolyLayer U L).weightBound + 1 ≤
      2 ^ (D' * (Nat.log2 (W_wire + 2) + 1) + (B + 2) * (Nat.log2 (P_max + 2) + 1) + 1) := by
    rw [pow_succ, Nat.mul_two]
    have hpos : 1 ≤ 2 ^ (D' * (Nat.log2 (W_wire + 2) + 1) + (B + 2) * (Nat.log2 (P_max + 2) + 1)) :=
      Nat.one_le_two_pow
    omega
  have hB' : (stackBoundStep P_max D_loc W_wire (D, B)).2 =
      (B + 2) * (Nat.log2 (P_max + 2) + 1) + D' * (Nat.log2 (W_wire + 2) + 1) + 2 := rfl
  refine ⟨hdeg_le, hwt_res,
    Nat.le_trans hadd1 (Nat.pow_le_pow_right (by decide) (by rw [hB']; omega)), hspec.2.2.1⟩

/-- Uniform prime, local-degree, and wire-width ceilings across a `LayeredModPStack`. -/
def StackBounded (P_max D_loc W_wire : Nat) :
    ∀ {v_in v_out : Nat}, LayeredModPStack v_in v_out → Prop
  | _, _, .nil _ => True
  | v_in, _, .cons L _ rest =>
      L.p ≤ P_max ∧ L.localDeg ≤ D_loc ∧ v_in ≤ W_wire ∧ StackBounded P_max D_loc W_wire rest

/-- Iterative degree, weight, and size bounds for `absorbStack`. -/
theorem absorbStack_deg_and_weight {v_in v_out P_max D_loc W_wire D₀ B₀ : Nat}
    (st : LayeredModPStack v_in v_out) (hst : StackBounded P_max D_loc W_wire st)
    (U : UniformSymPlusCircuit v_out) (hUD : U.deg ≤ D₀) (hUW : U.weightBound ≤ 2 ^ B₀)
    (hUB : U.size * U.weightBound + 1 ≤ 2 ^ B₀) :
    let U' := absorbStack st U
    let res := stackBoundIter P_max D_loc W_wire D₀ B₀ st.numLayers
    U'.deg ≤ res.1 ∧ U'.weightBound ≤ 2 ^ res.2 ∧
    U'.size * U'.weightBound + 1 ≤ 2 ^ res.2 ∧
    (0 < st.numLayers → U'.size ≤ (v_in + 1) ^ U'.deg) := by
  induction st with
  | nil _ => exact ⟨hUD, hUW, hUB, fun h => by simp [LayeredModPStack.numLayers] at h⟩
  | cons L _ rest ih =>
      rcases hst with ⟨hP, hD, hv, hrest⟩
      have hih := ih hrest U hUD hUW hUB
      have hstep := absorbModPPolyLayer_bounds (absorbStack rest U) L hP hD hv hih.1 hih.2.2.1
      exact ⟨hstep.1, hstep.2.1, hstep.2.2.1, fun _ => hstep.2.2.2⟩

/-- Compose two `ModPPolyLayer`s sharing the same prime `p` with zero intermediate amplification. -/
def composeSamePrimeLayer {v_in v_mid : Nat} (L₁ : ModPPolyLayer v_in) (L₂ : ModPPolyLayer v_mid)
    (_hp_eq : L₁.p = L₂.p) : ModPPolyLayer v_in where
  p := L₁.p
  hp := L₁.hp
  localDeg := (L₁.p - 1) * L₁.localDeg * L₂.localDeg
  polys := L₂.polys.map fun P =>
    mlCollectMod L₁.p (P.flatMap fun t => mlScale t.1 (substMonomialModP L₁ t.2))
  polys_wf := by
    intro Q hQ t ht; simp only [List.mem_map] at hQ; rcases hQ with ⟨P, hP, rfl⟩
    have h := (mlCollectMod_wf L₁.hp.pos (D := (L₁.p - 1) * L₁.localDeg * L₂.localDeg) (v := v_in) _
      (by
        intro u hu; simp only [List.mem_flatMap, mlScale, List.mem_map] at hu
        rcases hu with ⟨tm, htm, w, hw, rfl⟩
        have htm' := L₂.polys_wf P hP tm htm; have hw' := substMonomialModP_wf L₁ tm.2 w hw
        rw [Nat.mul_comm ((L₁.p - 1) * L₁.localDeg) L₂.localDeg]
        exact ⟨Nat.le_trans hw'.2.1 (Nat.mul_le_mul_right _ htm'.1), hw'.2.2⟩)).2 t ht
    exact ⟨h.2.1, h.2.2⟩

/-- Exact evaluation preservation of `composeSamePrimeLayer`. -/
theorem composeSamePrimeLayer_eval {v_in v_mid : Nat} (L₁ : ModPPolyLayer v_in)
    (L₂ : ModPPolyLayer v_mid) (hp_eq : L₁.p = L₂.p) (x : Nat → Bool) :
    (composeSamePrimeLayer L₁ L₂ hp_eq).eval x = L₂.eval (L₁.eval x) := by
  have hsum : ∀ ts : MLPoly,
      evalMLPoly (ts.flatMap fun t => mlScale t.1 (substMonomialModP L₁ t.2)) x % L₁.p =
      evalMLPoly ts (L₁.eval x) % L₁.p := by
    intro ts; induction ts with
    | nil => simp
    | cons t ts iht =>
        rw [List.flatMap_cons, evalMLPoly_append, evalMLPoly_cons, ite_weight_eq_mul]
        refine Nat.ModEq.add ?_ iht
        rw [evalMLPoly_scale]
        exact Nat.ModEq.mul_left t.1 (by
          show _ % L₁.p = _ % L₁.p
          rw [evalMLPoly_substMonomialModP]
          cases t.2.all (L₁.eval x) <;> simp [Nat.mod_eq_of_lt L₁.hp.one_lt])
  funext j
  show decide (evalMLPoly ((composeSamePrimeLayer L₁ L₂ hp_eq).polys[j]?.getD []) x % L₁.p ≠ 0) =
    decide (evalMLPoly (L₂.polys[j]?.getD []) (L₁.eval x) % L₂.p ≠ 0)
  rw [← hp_eq]
  cases hget : L₂.polys[j]? with
  | none =>
      have h0 : (composeSamePrimeLayer L₁ L₂ hp_eq).polys[j]? = none := by
        simp [composeSamePrimeLayer, hget]
      rw [h0]; rfl
  | some P =>
      have h1 : (composeSamePrimeLayer L₁ L₂ hp_eq).polys[j]? =
          some (mlCollectMod L₁.p (P.flatMap fun t => mlScale t.1 (substMonomialModP L₁ t.2))) := by
        simp [composeSamePrimeLayer, hget]
      rw [h1, Option.getD_some, Option.getD_some, evalMLPoly_mlCollectMod, hsum P]

/-- Predicate asserting every layer in a `LayeredModPStack` has prime `p` and degree `≤ D_loc`. -/
def StackSamePrime (p D_loc : Nat) : ∀ {v_in v_out : Nat}, LayeredModPStack v_in v_out → Prop
  | _, _, .nil _ => True
  | _, _, .cons L _ rest => L.p = p ∧ L.localDeg ≤ D_loc ∧ StackSamePrime p D_loc rest

/-- Identity `ModPPolyLayer v` of prime `p` and degree `1`. -/
def idModPPolyLayer (v p : Nat) (hp : p.Prime) : ModPPolyLayer v where
  p := p
  hp := hp
  localDeg := 1
  polys := (List.range v).map mlVar
  polys_wf := by
    intro P hP t ht; simp only [List.mem_map, List.mem_range] at hP
    rcases hP with ⟨i, hi, rfl⟩; simp only [mlVar, List.mem_singleton] at ht; subst ht
    exact ⟨Nat.le_refl 1, fun u hu => by simp at hu; omega⟩

/-- Internal subtype-carrying same-prime stack collapse so `.p = p` is available structurally. -/
private def collapseSamePrimeCore {p D_loc : Nat} (hp : p.Prime) :
    ∀ {v_in v_out : Nat} (st : LayeredModPStack v_in v_out),
      StackSamePrime p D_loc st → { L : ModPPolyLayer v_in // L.p = p }
  | _, _, .nil v, _ => ⟨idModPPolyLayer v p hp, rfl⟩
  | _, _, .cons L _ rest, hst =>
      let r := collapseSamePrimeCore hp rest hst.2.2
      ⟨composeSamePrimeLayer L r.1 (hst.1.trans r.2.symm), hst.1⟩

/-- Collapse a same-prime `LayeredModPStack` into one `ModPPolyLayer` of prime `p` and
linear-in-`numLayers` degree `≤ ((p - 1) * D_loc + 1) ^ st.numLayers`. -/
def collapseSamePrimeStack {p D_loc : Nat} (hp : p.Prime) {v_in v_out : Nat}
    (st : LayeredModPStack v_in v_out) (hst : StackSamePrime p D_loc st) : ModPPolyLayer v_in :=
  (collapseSamePrimeCore hp st hst).1

/-- Exact prime, degree bound, and evaluation theorem for `collapseSamePrimeStack`. -/
theorem collapseSamePrimeStack_spec {p D_loc : Nat} (hp : p.Prime) :
    ∀ {v_in v_out : Nat} (st : LayeredModPStack v_in v_out) (hst : StackSamePrime p D_loc st),
      (collapseSamePrimeStack hp st hst).p = p ∧
      (collapseSamePrimeStack hp st hst).localDeg ≤ ((p - 1) * D_loc + 1) ^ st.numLayers ∧
      ∀ (x : Nat → Bool) (j : Nat), j < v_out →
        (collapseSamePrimeStack hp st hst).eval x j = st.eval x j
  | _, _, .nil v, _ => by
      refine ⟨rfl, by simp [collapseSamePrimeStack, collapseSamePrimeCore, idModPPolyLayer,
        LayeredModPStack.numLayers], fun x j hj => ?_⟩
      simp only [collapseSamePrimeStack, collapseSamePrimeCore, idModPPolyLayer,
        ModPPolyLayer.eval, LayeredModPStack.eval, List.getElem?_map, List.getElem?_range hj,
        Option.map_some, Option.getD_some, evalMLPoly_var]
      cases x j <;> simp [Nat.mod_eq_of_lt hp.one_lt]
  | _, _, .cons L _ rest, hst => by
      have hih := collapseSamePrimeStack_spec hp rest hst.2.2
      refine ⟨hst.1, ?_, fun x j hj => ?_⟩
      · simp only [collapseSamePrimeStack, collapseSamePrimeCore, composeSamePrimeLayer,
          LayeredModPStack.numLayers, pow_succ']
        rw [hst.1]
        exact Nat.mul_le_mul (Nat.le_trans (Nat.mul_le_mul_left _ hst.2.1) (Nat.le_succ _)) hih.2.1
      · simp only [collapseSamePrimeStack, collapseSamePrimeCore, LayeredModPStack.eval]
        rw [composeSamePrimeLayer_eval]
        exact hih.2.2 (L.eval x) j hj

/-- Projected top `MAJ` `UniformSymPlusCircuit W` summing `tot` designated wires. -/
def topMajProjSymPlus (W tot : Nat) (wireFn : Nat → Nat) (hwire : ∀ i < tot, wireFn i < W) :
    UniformSymPlusCircuit W where
  deg := 1
  moduli := []
  thresh := tot / 2
  terms := (List.range tot).map fun i => (1, [wireFn i])
  weightBound := 2
  moduli_pos := fun _ h => by cases h
  terms_wf := by
    intro t ht; simp only [List.mem_map, List.mem_range] at ht
    rcases ht with ⟨i, hi, rfl⟩
    exact ⟨Nat.one_lt_two, Nat.le_refl 1, fun v hv => by
      simp only [List.mem_singleton] at hv; subst hv; exact hwire i hi⟩

/-- Exact evaluation of `topMajProjSymPlus`. -/
theorem topMajProjSymPlus_eval (W tot : Nat) (wireFn : Nat → Nat)
    (hwire : ∀ i < tot, wireFn i < W) (x : Nat → Bool) :
    (topMajProjSymPlus W tot wireFn hwire).evalFn x =
      decide (2 * ((List.range tot).countP (fun i => x (wireFn i))) > tot) := by
  have hsum : ∀ l : List Nat, evalMLPoly (l.map fun i => (1, [wireFn i])) x =
      l.countP (fun i => x (wireFn i)) := by
    intro l; induction l with
    | nil => simp
    | cons i is ih =>
        simp only [List.map_cons, evalMLPoly_cons, List.all_cons, List.all_nil, Bool.and_true,
          List.countP_cons, ih]
        cases x (wireFn i) with
        | false => simp
        | true => simp; omega
  simp only [UniformSymPlusCircuit.evalFn, UniformSymPlusCircuit.symGate,
    UniformSymPlusCircuit.evalPolyFn, topMajProjSymPlus, foldModuli, hsum]
  apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]; omega

end PNP.AllenderGoreUniformACCCore
