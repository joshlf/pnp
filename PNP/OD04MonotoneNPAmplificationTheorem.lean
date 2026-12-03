/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.OD04NoiseStabilityCore
import PNP.OD04HardcoreAmplificationCore
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Monotone `NP`-Preservation, O'Donnell's (2004) Main Amplification Theorem, and Monotone Barriers

Building on `PNP.OD04NoiseStabilityCore` and `PNP.OD04HardcoreAmplificationCore`, this module
establishes the three headline results of Ryan O'Donnell, *"Hardness amplification within NP"*,
*Journal of Computer and System Sciences* 69(1):68–94, 2004 (`doi:10.1016/j.jcss.2004.01.001`;
*STOC 2002*, pp. 751–760, `doi:10.1145/510014.510015`):

1. **Concrete `B2Circuit` Wiring Gadgets and Monotone `NP`-Preservation (Section 1):**
   - Builds a general wire-remapping subcircuit inliner `inlineB2` and output-materializing
     helper `materializeOutB2` over `PNP.NearMaxCircuitAndLinearBounds.B2Circuit`.
   - Constructs explicit linear-size `B2Circuit`s for `andBool s`, `orBool r`, `tribesBool r s`,
     `maj3Bool`, `recMaj3Bool h`, and `tribesRecMaj3 r s h` (proving exact evaluation and
     linear gate-count bounds).
   - Defines concrete nondeterministic polynomial-size circuit verifiers `NPVerifierSlice` and
     `InNPFamily`, and proves **Monotone `NP`-Preservation (`monotone_comp_in_NP`)**: for any `f`
     verified by `V` and any monotone combiner `g` computed by `C_g`, the composed verifier
     `C_g(V(x_1, w_1), ..., V(x_k, w_k))` is both complete and sound for `g ∘ f^k` (requiring
     zero `coNP` witnesses), with explicit verifier size `≤ k * (V.size + 1) + C_g.size` and
     witness length `k * wLen`.
   - Proves the exact **Non-Monotone `PARITY` Unsoundness Contrast
     (`parity_witness_comp_unsound`)**: the same witness-composition verifier fails soundness for
     `PARITY_k` for every even `k ≥ 2` on any nontrivial `NP` verifier.

2. **O'Donnell (2004) Main Theorem: Hardness Amplification Within `NP` (Section 2):**
   - Proves the explicit finite theorem `od04_tribesRecMaj3_amplification` combining
     `tribesRecMaj3_noiseStab_and_expBias_le`, `od04_amplification_from_mild_hardness`, and
     `monotone_comp_in_NP`.
   - Proves the general polynomial-rate theorem `od04_hardness_amp_within_np_rate` achieving
     hardness `1/2 - 1 / N^{p/q}` (specifically `adv^q * N^p ≤ 1`) for **every** rational
     exponent `p / q < 1 / 2` from any balanced `(1 / poly(n))`-hard function in `NP`, and
     instantiates **`od04_hardness_amp_within_np`** at `(p, q) = (1, 3)` (`1/2 - 1 / N^{1/3}`,
     matching O'Donnell's headline `1/2 - 1 / N^{1/3 - o(1)}` rate with explicit finite
     polynomial parameters).

3. **Monotone Combiner Noise-Stability & Expected-Bias Barrier (Section 3):**
   - Proves unconditionally (`od04_monotone_combiner_barrier`) via Poincaré's inequality,
     monotone singleton Fourier equality (`ĝ({i}) = Inf_i(g)`), and Cauchy–Schwarz that
     **every** monotone Boolean combiner `g` on `k ≥ 2` bits (balanced or not; and every
     balanced monotone `g` on `k ≥ 1` bits) satisfies
     `(1 - δ) / k ≤ NoiseStab_{1 - δ}(g) ≤ ExpBias_δ(g)` for all `δ ∈ [0, 1]`.
   - Proves the strict exponential-vs-polynomial separation (`monotone_vs_parity_expBias_separation`)
     at `δ = 1 / 2` for all `k ≥ 4`:
     `ExpBias_{1/2}(PARITY_k) = 2^{-k} < 1 / (2 k) ≤ ExpBias_{1/2}(g)`.

**Scope boundary.** The `NP` verifier model (`NPVerifierSlice` / `InNPFamily`) uses concrete
polynomial-size `B2Circuit` verifiers with polynomial witness lengths; the main amplification
theorems assume a balanced base function `f` (as stated in the balanced-function case of
O'Donnell 2004). All exponents, circuit sizes, and witness lengths are explicit and unconditional.
-/

namespace PNP.OD04MonotoneNPAmplificationTheorem

open scoped BigOperators
open PNP.NearMaxCircuitAndLinearBounds
open PNP.ImpagliazzoHardcoreCore
open PNP.OD04NoiseStabilityCore
open PNP.OD04HardcoreAmplificationCore

/-! ## Section 1: Concrete `B2Circuit` Wiring Gadgets and Monotone `NP`-Preservation -/

section MonotoneNPPreservation

/-- Binary `B2Op` computing logical `AND` (`a && b`). -/
def opAnd : B2Op := ⟨false, false, false, true⟩

/-- Binary `B2Op` computing logical `OR` (`a || b`). -/
def opOr : B2Op := ⟨false, true, true, true⟩

/-- Binary `B2Op` computing `xor a neg` on its left wire (ignoring its right wire). -/
def opUnaryXor (neg : Bool) : B2Op :=
  if neg then ⟨true, true, false, false⟩ else ⟨false, false, true, true⟩

/-- Binary `B2Op` returning constant `b`. -/
def opConst (b : Bool) : B2Op := B2Op.constOp b

/-- `opAnd.eval a b = (a && b)`. -/
@[simp] theorem opAnd_eval (a b : Bool) : opAnd.eval a b = (a && b) := by
  cases a <;> cases b <;> rfl

/-- `opOr.eval a b = (a || b)`. -/
@[simp] theorem opOr_eval (a b : Bool) : opOr.eval a b = (a || b) := by
  cases a <;> cases b <;> rfl

/-- `(opUnaryXor neg).eval a b = xor a neg`. -/
@[simp] theorem opUnaryXor_eval (neg a b : Bool) : (opUnaryXor neg).eval a b = xor a neg := by
  cases neg <;> cases a <;> cases b <;> rfl

/-- `(opConst b).eval a c = b`. -/
@[simp] theorem opConst_eval (b a c : Bool) : (opConst b).eval a c = b := by
  cases b <;> cases a <;> cases c <;> rfl

/-- Remap a wire index `w` of a subcircuit `C` (with `m = C.varCount` inputs) into a host
gate list whose wire table currently has length `baseLen`, using `inMap` for input wires
`w < m` and shifting internal gate wires `w ≥ m` to `baseLen + (w - m)`. -/
def remapWire (m baseLen : Nat) (inMap : Nat → Nat) (w : Nat) : Nat :=
  if w < m then inMap w else baseLen + (w - m)

/-- Remap both wire inputs of a `B2Gate` via `remapWire`. -/
def remapGate (m baseLen : Nat) (inMap : Nat → Nat) (g : B2Gate) : B2Gate :=
  ⟨g.op, remapWire m baseLen inMap g.lhs, remapWire m baseLen inMap g.rhs⟩

/-- Remap a `B2Out` via `remapWire`. -/
def remapOut (m baseLen : Nat) (inMap : Nat → Nat) : B2Out → B2Out
  | .const b => .const b
  | .wire idx neg => .wire (remapWire m baseLen inMap idx) neg

private theorem remapWire_lt {m baseLen w bound : Nat} {inMap : Nat → Nat}
    (hin : ∀ i < m, inMap i < baseLen) (hw : w < m + bound) :
    remapWire m baseLen inMap w < baseLen + bound := by
  unfold remapWire
  split_ifs with hlt
  · exact Nat.lt_of_lt_of_le (hin w hlt) (Nat.le_add_right baseLen bound)
  · omega

/-- Inline any well-formed `B2Circuit` `C` into a host gate list `gs` over `n` host variables,
wiring input `i < C.varCount` to host wire `inMap i`. -/
def inlineB2 (n : Nat) (gs : List B2Gate) (C : B2Circuit) (inMap : Nat → Nat) :
    List B2Gate × B2Out :=
  let baseLen := n + gs.length
  (gs ++ C.gates.map (remapGate C.varCount baseLen inMap),
   remapOut C.varCount baseLen inMap C.out)

/-- Inlining `C` appends exactly `C.size` gates. -/
theorem inlineB2_length (n : Nat) (gs : List B2Gate) (C : B2Circuit) (inMap : Nat → Nat) :
    (inlineB2 n gs C inMap).1.length = gs.length + C.size := by
  simp only [inlineB2, B2Circuit.size, List.length_append, List.length_map]

/-- Inlining a well-formed `C` with valid input-wire map `inMap` preserves `GatesWF` and produces
a valid `B2Out`. -/
theorem inlineB2_wf {n : Nat} {gs : List B2Gate} {C : B2Circuit} {inMap : Nat → Nat}
    (hgs : GatesWF n gs) (hwf : C.WellFormed)
    (hin : ∀ i < C.varCount, inMap i < n + gs.length) :
    GatesWF n (inlineB2 n gs C inMap).1 ∧
    (inlineB2 n gs C inMap).2.valid (n + (inlineB2 n gs C inMap).1.length) = true := by
  constructor
  · intro i hi
    dsimp only [inlineB2] at hi ⊢
    by_cases hlt : i < gs.length
    · rw [List.getElem_append_left hlt]
      exact hgs i hlt
    · have hge : gs.length ≤ i := Nat.le_of_not_lt hlt
      rw [List.getElem_append_right hge, List.getElem_map]
      have hj : i - gs.length < C.gates.length := by
        simp only [List.length_append, List.length_map] at hi; omega
      have hgate : C.gates[i - gs.length].lhs < C.varCount + (i - gs.length) ∧
          C.gates[i - gs.length].rhs < C.varCount + (i - gs.length) := hwf.2 ⟨i - gs.length, hj⟩
      dsimp only [remapGate]
      have h1 := remapWire_lt hin hgate.1
      have h2 := remapWire_lt hin hgate.2
      exact ⟨by omega, by omega⟩
  · dsimp only [inlineB2]
    rw [List.length_append, List.length_map]
    have hco := hwf.1
    cases ho : C.out with
    | const _ => rfl
    | wire idx neg =>
        rw [ho] at hco
        simp only [B2Out.valid, decide_eq_true_eq] at hco
        simp only [remapOut, B2Out.valid, decide_eq_true_eq]
        have h1 := remapWire_lt hin hco
        omega

/-- Evaluating `inlineB2 n gs C inMap` produces `C.eval subIn`, where `subIn` reads the host
wire values at `inMap i` (`i < C.varCount`). -/
theorem inlineB2_eval {n : Nat} {gs : List B2Gate} {C : B2Circuit} {inMap : Nat → Nat}
    (hwf : C.WellFormed) (hin : ∀ i < C.varCount, inMap i < n + gs.length)
    (z : Word) (subIn : Word)
    (hsub : ∀ i < C.varCount,
      OracleCircuit.lookup (evalB2Gates gs (padInput n z)) (inMap i) =
        OracleCircuit.lookup subIn i) :
    (inlineB2 n gs C inMap).2.eval
      (evalB2Gates (inlineB2 n gs C inMap).1 (padInput n z)) = C.eval subIn := by
  let baseLen := n + gs.length
  let base := evalB2Gates gs (padInput n z)
  have hbase_len : base.length = baseLen := by
    dsimp only [base, baseLen]; rw [evalB2Gates_length, padInput_length]
  have hind : ∀ (m : Nat) (hm : m ≤ C.gates.length),
      (evalB2Gates ((C.gates.take m).map (remapGate C.varCount baseLen inMap)) base).length =
        baseLen + m ∧
      (evalB2Gates (C.gates.take m) (padInput C.varCount subIn)).length = C.varCount + m ∧
      ∀ w < C.varCount + m,
        OracleCircuit.lookup
          (evalB2Gates ((C.gates.take m).map (remapGate C.varCount baseLen inMap)) base)
          (remapWire C.varCount baseLen inMap w) =
        OracleCircuit.lookup (evalB2Gates (C.gates.take m) (padInput C.varCount subIn)) w := by
    intro m
    induction m with
    | zero =>
        intro _
        simp only [List.take_zero, List.map_nil, evalB2Gates, hbase_len, padInput_length,
          Nat.add_zero, true_and]
        intro w hw
        unfold remapWire
        simp only [hw, ↓reduceIte]
        rw [lookup_padInput subIn hw]
        exact hsub w hw
    | succ m ih =>
        intro hm
        have hm0 : m < C.gates.length := by omega
        rcases ih (by omega) with ⟨hl1, hl2, hagree⟩
        rw [List.take_succ_eq_append_getElem hm0, List.map_append, List.map_singleton,
          evalB2Gates_append, evalB2Gates_append]
        set v₁ := evalB2Gates ((C.gates.take m).map (remapGate C.varCount baseLen inMap)) base
        set v₂ := evalB2Gates (C.gates.take m) (padInput C.varCount subIn)
        let g := C.gates[m]'hm0
        have hg_wf := hwf.2 ⟨m, hm0⟩
        have hv_eq :
            (remapGate C.varCount baseLen inMap g).op.eval
              (OracleCircuit.lookup v₁ (remapGate C.varCount baseLen inMap g).lhs)
              (OracleCircuit.lookup v₁ (remapGate C.varCount baseLen inMap g).rhs) =
            g.op.eval (OracleCircuit.lookup v₂ g.lhs) (OracleCircuit.lookup v₂ g.rhs) := by
          dsimp only [remapGate]
          rw [hagree g.lhs hg_wf.1, hagree g.rhs hg_wf.2]
        refine ⟨?_, ?_, ?_⟩
        · simp only [evalB2Gates, List.length_append, List.length_cons, List.length_nil, hl1]
          omega
        · simp only [evalB2Gates, List.length_append, List.length_cons, List.length_nil, hl2]
          omega
        · intro w hw
          simp only [evalB2Gates]
          by_cases hlt : w < C.varCount + m
          · have hrm_lt : remapWire C.varCount baseLen inMap w < v₁.length := by
              rw [hl1]; exact remapWire_lt hin hlt
            rw [lookup_append_left_lt hrm_lt, lookup_append_left_lt (by rw [hl2]; exact hlt)]
            exact hagree w hlt
          · have hweq : w = C.varCount + m := by omega
            subst hweq
            have hnotlt : ¬ C.varCount + m < C.varCount := by omega
            have hrm_eq : remapWire C.varCount baseLen inMap (C.varCount + m) = baseLen + m := by
              unfold remapWire; simp only [hnotlt, ↓reduceIte]; omega
            rw [hrm_eq, lookup_append_singleton_eq hl1, lookup_append_singleton_eq hl2, hv_eq]
  have hfull := hind C.gates.length (le_refl _)
  rw [List.take_length] at hfull
  dsimp only [inlineB2]
  rw [evalB2Gates_append]
  change (remapOut C.varCount baseLen inMap C.out).eval
    (evalB2Gates (C.gates.map (remapGate C.varCount baseLen inMap)) base) =
    C.out.eval (evalB2Gates C.gates (padInput C.varCount subIn))
  have hco := hwf.1
  cases ho : C.out with
  | const b => rfl
  | wire idx neg =>
      rw [ho] at hco
      simp only [B2Out.valid, decide_eq_true_eq] at hco
      simp only [remapOut, B2Out.eval]
      rw [hfull.2.2 idx hco]

/-- Materialize any `B2Out` `o` into a concrete wire index by appending at most `1` gate.
Requires `n + gs.length ≥ 1` (satisfied whenever `n ≥ 1` or `gs` is nonempty) for constant
materialization; if `n + gs.length = 0`, we avoid calling it on empty circuits. -/
def materializeOutB2 (n : Nat) (gs : List B2Gate) (o : B2Out) : List B2Gate × Nat :=
  match o with
  | .wire idx false => (gs, idx)
  | .wire idx true => (gs ++ [⟨opUnaryXor true, idx, idx⟩], n + gs.length)
  | .const b => (gs ++ [⟨opConst b, 0, 0⟩], n + gs.length)

/-- `materializeOutB2` adds at most `1` gate. -/
theorem materializeOutB2_length_le (n : Nat) (gs : List B2Gate) (o : B2Out) :
    (materializeOutB2 n gs o).1.length ≤ gs.length + 1 := by
  cases o with
  | const b => simp [materializeOutB2]
  | wire idx neg => cases neg <;> simp [materializeOutB2]

/-- `materializeOutB2` preserves `GatesWF` and returns a valid wire index `< n + length`. -/
theorem materializeOutB2_wf {n : Nat} {gs : List B2Gate} {o : B2Out}
    (hpos : 0 < n + gs.length) (hgs : GatesWF n gs) (ho : o.valid (n + gs.length) = true) :
    GatesWF n (materializeOutB2 n gs o).1 ∧
    (materializeOutB2 n gs o).2 < n + (materializeOutB2 n gs o).1.length := by
  cases o with
  | const b =>
      dsimp only [materializeOutB2]
      refine ⟨?_, by simp⟩
      intro i hi
      by_cases hlt : i < gs.length
      · rw [List.getElem_append_left hlt]; exact hgs i hlt
      · have heq : i = gs.length := by simp at hi; omega
        subst heq
        rw [List.getElem_append_right (le_refl _)]
        simp only [Nat.sub_self, List.getElem_cons_zero]
        exact ⟨hpos, hpos⟩
  | wire idx neg =>
      simp only [B2Out.valid, decide_eq_true_eq] at ho
      cases neg
      · exact ⟨hgs, ho⟩
      · dsimp only [materializeOutB2]
        refine ⟨?_, by simp⟩
        intro i hi
        by_cases hlt : i < gs.length
        · rw [List.getElem_append_left hlt]; exact hgs i hlt
        · have heq : i = gs.length := by simp at hi; omega
          subst heq
          rw [List.getElem_append_right (le_refl _)]
          simp only [Nat.sub_self, List.getElem_cons_zero]
          exact ⟨ho, ho⟩

/-- Evaluating the wire returned by `materializeOutB2 n gs o` equals `o.eval` on the original
wire table. -/
theorem materializeOutB2_eval {n : Nat} {gs : List B2Gate} {o : B2Out}
    (ho : o.valid (n + gs.length) = true) (z : Word) :
    OracleCircuit.lookup (evalB2Gates (materializeOutB2 n gs o).1 (padInput n z))
      (materializeOutB2 n gs o).2 =
    o.eval (evalB2Gates gs (padInput n z)) := by
  have hlen : (evalB2Gates gs (padInput n z)).length = n + gs.length := by
    rw [evalB2Gates_length, padInput_length]
  cases o with
  | const b =>
      dsimp only [materializeOutB2, B2Out.eval]
      rw [evalB2Gates_append]
      simp only [evalB2Gates, opConst_eval]
      exact lookup_append_singleton_eq hlen
  | wire idx neg =>
      simp only [B2Out.valid, decide_eq_true_eq] at ho
      cases neg
      · simp [materializeOutB2, B2Out.eval]
      · dsimp only [materializeOutB2, B2Out.eval]
        rw [evalB2Gates_append]
        simp only [evalB2Gates, opUnaryXor_eval]
        exact lookup_append_singleton_eq hlen

/-- Evaluating `materializeOutB2` preserves all earlier wire values `< n + gs.length`. -/
theorem materializeOutB2_prefix {n : Nat} (gs : List B2Gate) (o : B2Out) (z : Word)
    {w : Nat} (hw : w < n + gs.length) :
    OracleCircuit.lookup (evalB2Gates (materializeOutB2 n gs o).1 (padInput n z)) w =
    OracleCircuit.lookup (evalB2Gates gs (padInput n z)) w := by
  have hlen : (evalB2Gates gs (padInput n z)).length = n + gs.length := by
    rw [evalB2Gates_length, padInput_length]
  cases o with
  | const b =>
      dsimp only [materializeOutB2]
      rw [evalB2Gates_append]
      exact evalB2Gates_prefix _ _ (by omega)
  | wire idx neg =>
      cases neg
      · rfl
      · dsimp only [materializeOutB2]
        rw [evalB2Gates_append]
        exact evalB2Gates_prefix _ _ (by omega)

/-- Build a fold chain of a binary `B2Op` across `m` input wires `0, 1, ..., m - 1` (with empty
value `init`), using at most `m` gates. -/
def foldOpB2Circuit (op : B2Op) (init : Bool) : (m : Nat) → B2Circuit
  | 0 => constB2Circuit 0 init
  | 1 => { varCount := 1, gates := [], out := .wire 0 false }
  | m + 2 =>
      let prev := foldOpB2Circuit op init (m + 1)
      let prevWire := match prev.out with
        | .wire idx _ => idx
        | .const _ => 0
      { varCount := m + 2
        gates := prev.gates.map (remapGate (m + 1) (m + 2) id) ++
          [⟨op, remapWire (m + 1) (m + 2) id prevWire, m + 1⟩]
        out := .wire ((m + 2) + prev.gates.length) false }

/-- Concrete `B2Circuit` computing `andBool s` with at most `s` gates. -/
def andB2Circuit (s : Nat) : B2Circuit := foldOpB2Circuit opAnd true s

/-- Concrete `B2Circuit` computing `orBool r` with at most `r` gates. -/
def orB2Circuit (r : Nat) : B2Circuit := foldOpB2Circuit opOr false r

private theorem foldOpB2Circuit_spec (op : B2Op) (init : Bool) :
    ∀ (m : Nat),
      let C := foldOpB2Circuit op init m
      C.WellFormed ∧ C.varCount = m ∧ C.size ≤ m ∧
      (1 ≤ m → ∃ idx, C.out = .wire idx false) := by
  intro m
  induction m with
  | zero =>
      refine ⟨constB2Circuit_wellFormed 0 init, rfl, le_refl 0, fun h => by omega⟩
  | succ m ih =>
      cases m with
      | zero =>
          dsimp only [foldOpB2Circuit]
          refine ⟨⟨by decide, fun i => Fin.elim0 i⟩, rfl, by decide, fun _ => ⟨0, rfl⟩⟩
      | succ m' =>
          rcases ih with ⟨hwf, hvc, hsz, hout⟩
          rcases hout (by omega) with ⟨idx, hidx_eq⟩
          set prev := foldOpB2Circuit op init (m' + 1)
          have hidx_lt : idx < (m' + 1) + prev.gates.length := by
            have hco := hwf.1
            rw [hvc, hidx_eq] at hco
            simpa [B2Out.valid] using hco
          have hin : ∀ i < prev.varCount, id i < (m' + 2) + ([] : List B2Gate).length := by
            intro i hi; rw [hvc] at hi; simp; omega
          have hgs_wf : GatesWF (m' + 2) (prev.gates.map (remapGate (m' + 1) (m' + 2) id)) := by
            have h := (inlineB2_wf (n := m' + 2) (gs := []) (C := prev) (inMap := id)
              (fun _ hi => by simp at hi) hwf hin).1
            simpa [inlineB2, hvc] using h
          have hC_gates_wf : GatesWF (m' + 2)
              (prev.gates.map (remapGate (m' + 1) (m' + 2) id) ++
                [⟨op, remapWire (m' + 1) (m' + 2) id idx, m' + 1⟩]) := by
            intro i hi
            by_cases hlt : i < prev.gates.length
            · rw [List.getElem_append_left (by simpa using hlt)]
              exact hgs_wf i (by simpa using hlt)
            · have heq : i = prev.gates.length := by simp at hi; omega
              subst heq
              rw [List.getElem_append_right (by simp)]
              simp only [List.length_map, Nat.sub_self, List.getElem_cons_zero]
              have h1 := remapWire_lt (m := m' + 1) (baseLen := m' + 2) (inMap := id)
                (fun j hj => by simp; omega) hidx_lt
              exact ⟨h1, by omega⟩
          dsimp only [foldOpB2Circuit]
          rw [hidx_eq]
          refine ⟨⟨?_, fun i => hC_gates_wf i.val i.isLt⟩, rfl, ?_, fun _ => ⟨_, rfl⟩⟩
          · simp only [B2Out.valid, decide_eq_true_eq, List.length_append, List.length_map,
              List.length_cons, List.length_nil]
            omega
          · simp only [B2Circuit.size, List.length_append, List.length_map, List.length_cons,
              List.length_nil]
            change prev.gates.length + 1 ≤ m' + 2
            have hsz' : prev.gates.length ≤ m' + 1 := hsz
            omega

private theorem foldOpB2Circuit_eval (op : B2Op) (init : Bool)
    (hleft : ∀ a, op.eval init a = a) :
    ∀ (m : Nat) (x : Fin m → Bool),
      evalB2Vec (foldOpB2Circuit op init m) x =
        (List.finRange m).foldl (fun acc i => op.eval acc (x i)) init := by
  intro m
  induction m with
  | zero =>
      intro x; rfl
  | succ m ih =>
      cases m with
      | zero =>
          intro x
          dsimp only [evalB2Vec, foldOpB2Circuit, B2Circuit.eval, B2Out.eval, evalB2Gates]
          rw [padInput_eq_self (vecToWord_length x), lookup_vecToWord x (by omega)]
          simp [List.finRange, hleft]
      | succ m' =>
          intro x
          have hspec := foldOpB2Circuit_spec op init (m' + 1)
          rcases hspec with ⟨hwf, hvc, _, hout⟩
          rcases hout (by omega) with ⟨idx, hidx_eq⟩
          set prev := foldOpB2Circuit op init (m' + 1)
          let xPre : Fin (m' + 1) → Bool := fun i => x ⟨i.val, by omega⟩
          have hprev_eval : prev.eval (vecToWord xPre) =
              (List.finRange (m' + 1)).foldl (fun acc i => op.eval acc (xPre i)) init :=
            ih xPre
          have hin : ∀ i < prev.varCount, id i < (m' + 2) + ([] : List B2Gate).length := by
            intro i hi; rw [hvc] at hi; simp; omega
          have hsub : ∀ i < prev.varCount,
              OracleCircuit.lookup (evalB2Gates [] (padInput (m' + 2) (vecToWord x))) (id i) =
                OracleCircuit.lookup (vecToWord xPre) i := by
            intro i hi
            rw [hvc] at hi
            simp only [evalB2Gates, id_eq]
            rw [padInput_eq_self (vecToWord_length x), lookup_vecToWord x (by omega),
              lookup_vecToWord xPre hi]
          have hinline := inlineB2_eval (n := m' + 2) (gs := []) (C := prev) (inMap := id)
            hwf hin (vecToWord x) (vecToWord xPre) hsub
          dsimp only [inlineB2] at hinline
          rw [hvc, hidx_eq] at hinline
          simp only [List.nil_append, List.length_nil, Nat.add_zero, remapOut, B2Out.eval,
            Bool.xor_false] at hinline
          dsimp only [evalB2Vec, foldOpB2Circuit, B2Circuit.eval]
          rw [hidx_eq]
          simp only [B2Out.eval, Bool.xor_false]
          rw [evalB2Gates_append]
          set vals := evalB2Gates (prev.gates.map (remapGate (m' + 1) (m' + 2) id))
            (padInput (m' + 2) (vecToWord x))
          have hvals_len : vals.length = (m' + 2) + prev.gates.length := by
            dsimp only [vals]; rw [evalB2Gates_length, padInput_length, List.length_map]
          have hlast_wire : OracleCircuit.lookup vals (m' + 1) = x ⟨m' + 1, by omega⟩ := by
            dsimp only [vals]
            rw [evalB2Gates_prefix _ _ (by rw [padInput_length]; omega),
              padInput_eq_self (vecToWord_length x), lookup_vecToWord x (by omega)]
          simp only [evalB2Gates]
          rw [lookup_append_singleton_eq hvals_len, hinline, hlast_wire, hprev_eval]
          -- Show `List.finRange (m' + 2)` folds as `finRange (m' + 1)` followed by the last element
          have hfin_last : List.finRange (m' + 2) =
              (List.finRange (m' + 1)).map (fun i : Fin (m' + 1) => (⟨i.val, by omega⟩ : Fin (m' + 2))) ++
                [⟨m' + 1, by omega⟩] := by
            apply List.ext_getElem
            · simp
            · intro i h1 h2
              by_cases hlt : i < m' + 1
              · rw [List.getElem_append_left (by simp; omega)]
                simp [List.getElem_finRange]
              · have heq : i = m' + 1 := by simp at h1; omega
                subst heq
                rw [List.getElem_append_right (by simp)]
                simp [List.getElem_finRange]
          rw [hfin_last, List.foldl_append, List.foldl_cons, List.foldl_nil, List.foldl_map]

/-- `andB2Circuit s` is well-formed, has `varCount = s`, size `≤ s`, and computes `andBool s`. -/
theorem andB2Circuit_spec (s : Nat) :
    (andB2Circuit s).WellFormed ∧ (andB2Circuit s).varCount = s ∧ (andB2Circuit s).size ≤ s ∧
    ∀ x : Fin s → Bool, evalB2Vec (andB2Circuit s) x = andBool s x := by
  have h1 := foldOpB2Circuit_spec opAnd true s
  refine ⟨h1.1, h1.2.1, h1.2.2.1, fun x => ?_⟩
  rw [andB2Circuit, foldOpB2Circuit_eval opAnd true (fun a => by simp) s x]
  unfold andBool
  have hfold : ∀ (L : List (Fin s)) (acc : Bool),
      L.foldl (fun a i => a && x i) acc = (acc && L.all x) := by
    intro L
    induction L with
    | nil => intro acc; simp
    | cons a as ih => intro acc; simp [ih, Bool.and_assoc]
  simpa [opAnd_eval] using hfold (List.finRange s) true

/-- `orB2Circuit r` is well-formed, has `varCount = r`, size `≤ r`, and computes `orBool r`. -/
theorem orB2Circuit_spec (r : Nat) :
    (orB2Circuit r).WellFormed ∧ (orB2Circuit r).varCount = r ∧ (orB2Circuit r).size ≤ r ∧
    ∀ x : Fin r → Bool, evalB2Vec (orB2Circuit r) x = orBool r x := by
  have h1 := foldOpB2Circuit_spec opOr false r
  refine ⟨h1.1, h1.2.1, h1.2.2.1, fun x => ?_⟩
  rw [orB2Circuit, foldOpB2Circuit_eval opOr false (fun a => by simp) r x]
  unfold orBool
  have hfold : ∀ (L : List (Fin r)) (acc : Bool),
      L.foldl (fun a i => a || x i) acc = (acc || L.any x) := by
    intro L
    induction L with
    | nil => intro acc; simp
    | cons a as ih => intro acc; simp [ih, Bool.or_assoc]
  simpa [opOr_eval] using hfold (List.finRange r) false

/-- Explicit 4-gate `B2Circuit` computing `maj3Bool`:
wire 3 = `x0 ∧ x1`, wire 4 = `x0 ∨ x1`, wire 5 = `x2 ∧ (x0 ∨ x1)`, wire 6 = `w3 ∨ w5`. -/
def maj3B2Circuit : B2Circuit :=
  { varCount := 3
    gates := [⟨opAnd, 0, 1⟩, ⟨opOr, 0, 1⟩, ⟨opAnd, 2, 4⟩, ⟨opOr, 3, 5⟩]
    out := .wire 6 false }

/-- `maj3B2Circuit` is well-formed, has `varCount = 3`, size `4`, and computes `maj3Bool`. -/
theorem maj3B2Circuit_spec :
    maj3B2Circuit.WellFormed ∧ maj3B2Circuit.varCount = 3 ∧ maj3B2Circuit.size = 4 ∧
    ∀ x : Fin 3 → Bool, evalB2Vec maj3B2Circuit x = maj3Bool x := by
  refine ⟨⟨by decide, fun i => by fin_cases i <;> decide⟩, rfl, rfl, fun x => ?_⟩
  dsimp only [evalB2Vec, maj3B2Circuit, B2Circuit.eval, B2Out.eval, evalB2Gates, maj3Bool]
  rw [padInput_eq_self (vecToWord_length x)]
  have h0 : OracleCircuit.lookup (vecToWord x) 0 = x 0 := lookup_vecToWord x (by omega)
  have h1 : OracleCircuit.lookup (vecToWord x) 1 = x 1 := lookup_vecToWord x (by omega)
  have h2 : OracleCircuit.lookup (vecToWord x) 2 = x 2 := lookup_vecToWord x (by omega)
  have hlen : (vecToWord x).length = 3 := vecToWord_length x
  have l0 : ∀ a : Bool, OracleCircuit.lookup (vecToWord x ++ [a]) 0 = x 0 := fun a => by
    rw [lookup_append_left_lt (by omega)]; exact h0
  have l1 : ∀ a : Bool, OracleCircuit.lookup (vecToWord x ++ [a]) 1 = x 1 := fun a => by
    rw [lookup_append_left_lt (by omega)]; exact h1
  have l2 : ∀ a b : Bool, OracleCircuit.lookup (vecToWord x ++ [a] ++ [b]) 2 = x 2 := fun a b => by
    rw [lookup_append_left_lt (by simp [hlen]), lookup_append_left_lt (by omega)]; exact h2
  have l4 : ∀ a b : Bool, OracleCircuit.lookup (vecToWord x ++ [a] ++ [b]) 4 = b := fun a b =>
    lookup_append_singleton_eq (by simp [hlen])
  have l3 : ∀ a b c : Bool, OracleCircuit.lookup (vecToWord x ++ [a] ++ [b] ++ [c]) 3 = a := fun a b c => by
    rw [lookup_append_left_lt (by simp [hlen]), lookup_append_left_lt (by simp [hlen])]
    exact lookup_append_singleton_eq (by omega)
  have l5 : ∀ a b c : Bool, OracleCircuit.lookup (vecToWord x ++ [a] ++ [b] ++ [c]) 5 = c := fun a b c =>
    lookup_append_singleton_eq (by simp [hlen])
  have l6 : ∀ a b c d : Bool,
      OracleCircuit.lookup (vecToWord x ++ [a] ++ [b] ++ [c] ++ [d]) 6 = d := fun a b c d =>
    lookup_append_singleton_eq (by simp [hlen])
  simp only [h0, h1, opAnd_eval, opOr_eval, l0, l1, l2, l4, l3, l5, l6, Bool.xor_false]
  cases x 0 <;> cases x 1 <;> cases x 2 <;> rfl

/-- Helper loop that inlines `m` disjoint subcircuits `C_H` (each on `t` bits) into `gs` and
records their materialized output wire indices. -/
def inlineParallelBlocks (totalVars t : Nat) (C_H : B2Circuit)
    (blockInputMap : Nat → Nat → Nat) : (m : Nat) → List B2Gate × List Nat
  | 0 => ([], [])
  | m + 1 =>
      let (gs, outs) := inlineParallelBlocks totalVars t C_H blockInputMap m
      let (gs1, o) := inlineB2 totalVars gs C_H (blockInputMap m)
      let (gs2, w) := materializeOutB2 totalVars gs1 o
      (gs2, outs ++ [w])

private theorem inlineParallelBlocks_spec {totalVars t : Nat} {C_H : B2Circuit}
    (hpos : 0 < totalVars) (hwfH : C_H.WellFormed) (hvcH : C_H.varCount = t)
    (blockInputMap : Nat → Nat → Nat)
    (hmap : ∀ b i, i < t → blockInputMap b i < totalVars) :
    ∀ (m : Nat),
      let res := inlineParallelBlocks totalVars t C_H blockInputMap m
      GatesWF totalVars res.1 ∧
      res.1.length ≤ m * (C_H.size + 1) ∧
      res.2.length = m ∧
      (∀ (i : Nat), i < m → res.2.getD i 0 < totalVars + res.1.length) ∧
      ∀ (z : Word) (i : Nat), i < m →
        OracleCircuit.lookup (evalB2Gates res.1 (padInput totalVars z)) (res.2.getD i 0) =
        C_H.eval ((List.range t).map fun j => OracleCircuit.lookup z (blockInputMap i j)) := by
  intro m
  induction m with
  | zero =>
      dsimp only [inlineParallelBlocks]
      refine ⟨fun _ hi => by simp at hi, by simp, rfl, fun _ hi => by omega, fun _ _ hi => by omega⟩
  | succ m ih =>
      rcases ih with ⟨hgs_wf, hlen_le, houts_len, houts_lt, houts_eval⟩
      dsimp only [inlineParallelBlocks]
      set res0 := inlineParallelBlocks totalVars t C_H blockInputMap m
      set p1 := inlineB2 totalVars res0.1 C_H (blockInputMap m)
      set p2 := materializeOutB2 totalVars p1.1 p1.2
      have hin : ∀ j < C_H.varCount, blockInputMap m j < totalVars + res0.1.length := by
        intro j hj; rw [hvcH] at hj
        exact Nat.lt_of_lt_of_le (hmap m j hj) (Nat.le_add_right _ _)
      have hwf1 := inlineB2_wf hgs_wf hwfH hin
      have hlen1 : p1.1.length = res0.1.length + C_H.size := inlineB2_length _ _ _ _
      have hwf2 := materializeOutB2_wf (by omega) hwf1.1 hwf1.2
      have hlen2_le : p2.1.length ≤ p1.1.length + 1 := materializeOutB2_length_le _ _ _
      have hlen_mono : res0.1.length ≤ p2.1.length := by
        have h1 : res0.1.length ≤ p1.1.length := by omega
        have h2 : p1.1.length ≤ p2.1.length := by
          dsimp only [p2]; cases p1.2 with
          | const _ => simp [materializeOutB2]
          | wire _ neg => cases neg <;> simp [materializeOutB2]
        omega
      have hgetD_lt : ∀ i < m, (res0.2 ++ [p2.2]).getD i 0 = res0.2.getD i 0 := by
        intro i hi
        simp only [List.getD, List.getElem?_append_left (by omega : i < res0.2.length)]
      have hgetD_eq : (res0.2 ++ [p2.2]).getD m 0 = p2.2 := by
        simp only [List.getD, List.getElem?_append_right (by omega : res0.2.length ≤ m),
          houts_len, Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
      refine ⟨hwf2.1, ?_, ?_, ?_, ?_⟩
      · calc p2.1.length ≤ res0.1.length + C_H.size + 1 := by omega
          _ ≤ m * (C_H.size + 1) + (C_H.size + 1) := by omega
          _ = (m + 1) * (C_H.size + 1) := by ring
      · simp [houts_len]
      · intro i hi
        by_cases hlt : i < m
        · rw [hgetD_lt i hlt]
          exact Nat.lt_of_lt_of_le (houts_lt i hlt) (by omega)
        · have heq : i = m := by omega
          rw [heq, hgetD_eq]
          exact hwf2.2
      · intro z i hi
        by_cases hlt : i < m
        · rw [hgetD_lt i hlt]
          have hw_lt : res0.2.getD i 0 < totalVars + res0.1.length := houts_lt i hlt
          have hp1_eq :
              OracleCircuit.lookup (evalB2Gates p1.1 (padInput totalVars z)) (res0.2.getD i 0) =
              OracleCircuit.lookup (evalB2Gates res0.1 (padInput totalVars z)) (res0.2.getD i 0) := by
            dsimp only [p1, inlineB2]
            rw [evalB2Gates_append]
            exact evalB2Gates_prefix _ _ (by rw [evalB2Gates_length, padInput_length]; exact hw_lt)
          have hp2_eq :
              OracleCircuit.lookup (evalB2Gates p2.1 (padInput totalVars z)) (res0.2.getD i 0) =
              OracleCircuit.lookup (evalB2Gates p1.1 (padInput totalVars z)) (res0.2.getD i 0) :=
            materializeOutB2_prefix p1.1 p1.2 z (by omega)
          rw [hp2_eq, hp1_eq]
          exact houts_eval z i hlt
        · have heq : i = m := by omega
          rw [heq, hgetD_eq, materializeOutB2_eval hwf1.2 z]
          have hsub : ∀ j < C_H.varCount,
              OracleCircuit.lookup (evalB2Gates res0.1 (padInput totalVars z)) (blockInputMap m j) =
              OracleCircuit.lookup
                ((List.range t).map fun j => OracleCircuit.lookup z (blockInputMap m j)) j := by
            intro j hj
            rw [hvcH] at hj
            rw [evalB2Gates_prefix _ _ (by rw [padInput_length]; exact hmap m j hj),
              lookup_padInput z (hmap m j hj)]
            simp [OracleCircuit.lookup, List.getElem?_map, List.getElem?_range hj]
          exact inlineB2_eval hwfH hin z _ hsub

/-- Construct a concrete `B2Circuit` for `blockComp G H` on `m * t` inputs from circuits `C_G`
and `C_H` (requiring `0 < m * t`; falls back to `constB2Circuit` when `m * t = 0`). -/
def blockCompB2 (m t : Nat) (C_G C_H : B2Circuit) : B2Circuit :=
  if m * t = 0 then
    constB2Circuit (m * t) (C_G.eval (List.replicate m (C_H.eval [])))
  else
    let (gs, outs) := inlineParallelBlocks (m * t) t C_H (fun b j => b * t + j) m
    let (gsFinal, outFinal) := inlineB2 (m * t) gs C_G (fun i => outs.getD i 0)
    { varCount := m * t, gates := gsFinal, out := outFinal }

/-- `blockCompB2 m t C_G C_H` is well-formed, has `varCount = m * t`, size
`≤ m * (C_H.size + 1) + C_G.size`, and computes `blockComp G H` on `Fin (m * t) → Bool`. -/
theorem blockCompB2_spec {m t : Nat} {G : (Fin m → Bool) → Bool} {H : (Fin t → Bool) → Bool}
    {C_G C_H : B2Circuit}
    (hwfG : C_G.WellFormed) (hvcG : C_G.varCount = m)
    (hevalG : ∀ u : Fin m → Bool, evalB2Vec C_G u = G u)
    (hwfH : C_H.WellFormed) (hvcH : C_H.varCount = t)
    (hevalH : ∀ v : Fin t → Bool, evalB2Vec C_H v = H v) :
    (blockCompB2 m t C_G C_H).WellFormed ∧
    (blockCompB2 m t C_G C_H).varCount = m * t ∧
    (blockCompB2 m t C_G C_H).size ≤ m * (C_H.size + 1) + C_G.size ∧
    ∀ x : Fin (m * t) → Bool, evalB2Vec (blockCompB2 m t C_G C_H) x = blockComp G H x := by
  by_cases hmt : m * t = 0
  · unfold blockCompB2
    simp only [hmt, ↓reduceIte]
    refine ⟨constB2Circuit_wellFormed _ _, rfl, by simp, fun x => ?_⟩
    have hconst : evalB2Vec (constB2Circuit 0 (C_G.eval (List.replicate m (C_H.eval [])))) x =
        C_G.eval (List.replicate m (C_H.eval [])) := rfl
    rw [hconst]
    have hrep : List.replicate m (C_H.eval []) =
        vecToWord (fun i : Fin m => H (fun j : Fin t => x (finProdFinEquiv (i, j)))) := by
      apply List.ext_getElem
      · simp [vecToWord_length]
      · intro i hi1 hi2
        have him : i < m := by simpa using hi1
        have ht0 : t = 0 := by
          rcases Nat.mul_eq_zero.mp hmt with rfl | rfl
          · omega
          · rfl
        subst ht0
        simp only [List.getElem_replicate, vecToWord, List.getElem_ofFn]
        have hvec0 : vecToWord (fun j : Fin 0 => x (finProdFinEquiv (⟨i, him⟩, j))) = [] := by
          apply List.eq_nil_of_length_eq_zero; exact vecToWord_length _
        have hhe := hevalH (fun j : Fin 0 => x (finProdFinEquiv (⟨i, him⟩, j)))
        dsimp only [evalB2Vec] at hhe
        rw [hvec0] at hhe
        exact hhe
    rw [hrep]
    exact hevalG _
  · have hpos : 0 < m * t := Nat.pos_of_ne_zero hmt
    have hmap : ∀ b j, b < m → j < t → b * t + j < m * t := by
      intro b j hb hj
      have : (b + 1) * t ≤ m * t := Nat.mul_le_mul_right t (Nat.succ_le_of_lt hb)
      have : b * t + t = (b + 1) * t := by ring
      omega
    have hmap_safe : ∀ b j, j < t → (if b < m then b * t + j else 0) < m * t := by
      intro b j hj; split_ifs with hb
      · exact hmap b j hb hj
      · exact hpos
    unfold blockCompB2
    simp only [hmt, ↓reduceIte]
    have hpar := inlineParallelBlocks_spec (totalVars := m * t) (t := t) (C_H := C_H)
      hpos hwfH hvcH (fun b j => if b < m then b * t + j else 0) hmap_safe m
    have hpar_eq :
        inlineParallelBlocks (m * t) t C_H (fun b j => b * t + j) m =
        inlineParallelBlocks (m * t) t C_H (fun b j => if b < m then b * t + j else 0) m := by
      have hgen : ∀ k : Nat, k ≤ m →
          inlineParallelBlocks (m * t) t C_H (fun b j => b * t + j) k =
          inlineParallelBlocks (m * t) t C_H (fun b j => if b < m then b * t + j else 0) k := by
        intro k
        induction k with
        | zero => intro _; rfl
        | succ k ih =>
            intro hk
            dsimp only [inlineParallelBlocks]
            rw [ih (Nat.le_of_lt hk)]
            have hkm : k < m := hk
            have hf : (fun j => k * t + j) = (fun j => if k < m then k * t + j else 0) := by
              funext j; simp [hkm]
            rw [hf]
      exact hgen m (le_refl m)
    rw [hpar_eq]
    set res := inlineParallelBlocks (m * t) t C_H (fun b j => if b < m then b * t + j else 0) m
    rcases hpar with ⟨hgs_wf, hlen_le, _, houts_lt, houts_eval⟩
    have hinG : ∀ i < C_G.varCount, res.2.getD i 0 < m * t + res.1.length := by
      intro i hi; rw [hvcG] at hi; exact houts_lt i hi
    have hwf_fin := inlineB2_wf hgs_wf hwfG hinG
    refine ⟨⟨hwf_fin.2, fun i => hwf_fin.1 i.val i.isLt⟩, True.intro, ?_, fun x => ?_⟩
    · dsimp only [B2Circuit.size] at hlen_le ⊢
      rw [inlineB2_length]
      dsimp only [B2Circuit.size]
      omega
    · dsimp only [evalB2Vec, B2Circuit.eval]
      let u : Fin m → Bool := fun i => H (fun j : Fin t => x (finProdFinEquiv (i, j)))
      have hsubG : ∀ i < C_G.varCount,
          OracleCircuit.lookup (evalB2Gates res.1 (padInput (m * t) (vecToWord x)))
            (res.2.getD i 0) =
          OracleCircuit.lookup (vecToWord u) i := by
        intro i hi
        rw [hvcG] at hi
        rw [houts_eval (vecToWord x) i hi, lookup_vecToWord u hi]
        have hword_eq :
            ((List.range t).map fun j =>
              OracleCircuit.lookup (vecToWord x) (if i < m then i * t + j else 0)) =
            vecToWord (fun j : Fin t => x (finProdFinEquiv (⟨i, hi⟩, j))) := by
          apply List.ext_getElem
          · simp [vecToWord_length]
          · intro j hj1 hj2
            have hjt : j < t := by simpa using hj1
            simp only [List.getElem_map, List.getElem_range, hi, ↓reduceIte]
            rw [lookup_vecToWord x (hmap i j hi hjt)]
            simp only [vecToWord, List.getElem_ofFn]
            congr 1
            apply Fin.ext
            simp [finProdFinEquiv]
            ring
        rw [hword_eq]
        exact hevalH (fun j : Fin t => x (finProdFinEquiv (⟨i, hi⟩, j)))
      rw [inlineB2_eval hwfG hinG (vecToWord x) (vecToWord u) hsubG]
      exact hevalG u

/-- Explicit `B2Circuit` computing `tribesBool r s` with size `≤ r * (s + 1) + r`. -/
def tribesB2Circuit (r s : Nat) : B2Circuit :=
  blockCompB2 r s (orB2Circuit r) (andB2Circuit s)

/-- `tribesB2Circuit r s` is well-formed, has `varCount = r * s`, size `≤ r * s + 2 * r`,
and computes `tribesBool r s`. -/
theorem tribesB2Circuit_spec (r s : Nat) :
    (tribesB2Circuit r s).WellFormed ∧
    (tribesB2Circuit r s).varCount = r * s ∧
    (tribesB2Circuit r s).size ≤ r * s + 2 * r ∧
    ∀ x : Fin (r * s) → Bool, evalB2Vec (tribesB2Circuit r s) x = tribesBool r s x := by
  have hor := orB2Circuit_spec r
  have hand := andB2Circuit_spec s
  have hbc := blockCompB2_spec hor.1 hor.2.1 hor.2.2.2 hand.1 hand.2.1 hand.2.2.2
  refine ⟨hbc.1, hbc.2.1, ?_, hbc.2.2.2⟩
  have h1 : (andB2Circuit s).size ≤ s := hand.2.2.1
  have h2 : (orB2Circuit r).size ≤ r := hor.2.2.1
  have h3 : r * ((andB2Circuit s).size + 1) ≤ r * (s + 1) :=
    Nat.mul_le_mul_left r (Nat.add_le_add_right h1 1)
  have h4 : r * (s + 1) + r = r * s + 2 * r := by ring
  dsimp only [tribesB2Circuit]
  have hbc_sz := hbc.2.2.1
  omega

/-- Explicit `B2Circuit` computing `recMaj3Bool h` with size `≤ 5 * 3^h`. -/
def recMaj3B2Circuit : (h : Nat) → B2Circuit
  | 0 => { varCount := 1, gates := [], out := .wire 0 false }
  | h + 1 =>
      let C := blockCompB2 3 (3 ^ h) maj3B2Circuit (recMaj3B2Circuit h)
      { varCount := 3 ^ (h + 1)
        gates := C.gates.map (remapGate (3 * 3 ^ h) (3 ^ (h + 1)) id)
        out := remapOut (3 * 3 ^ h) (3 ^ (h + 1)) id C.out }

/-- `recMaj3B2Circuit h` is well-formed, has `varCount = 3^h`, satisfies `size + 4 ≤ 4 * 3^h`
(hence `size ≤ 4 * 3^h`), and computes `recMaj3Bool h`. -/
theorem recMaj3B2Circuit_spec (h : Nat) :
    (recMaj3B2Circuit h).WellFormed ∧
    (recMaj3B2Circuit h).varCount = 3 ^ h ∧
    (recMaj3B2Circuit h).size + 4 ≤ 4 * 3 ^ h ∧
    ∀ x : Fin (3 ^ h) → Bool, evalB2Vec (recMaj3B2Circuit h) x = recMaj3Bool h x := by
  induction h with
  | zero =>
      refine ⟨⟨by decide, fun i => Fin.elim0 i⟩, rfl, by decide, fun x => ?_⟩
      dsimp only [evalB2Vec, recMaj3B2Circuit, B2Circuit.eval, B2Out.eval, evalB2Gates, recMaj3Bool]
      rw [padInput_eq_self (by rw [vecToWord_length]; rfl), lookup_vecToWord x (by omega)]
      simp
  | succ h ih =>
      rcases ih with ⟨hwfh, hvch, hszh, hevalh⟩
      have hm := maj3B2Circuit_spec
      have hbc := blockCompB2_spec hm.1 hm.2.1 hm.2.2.2 hwfh hvch hevalh
      set C := blockCompB2 3 (3 ^ h) maj3B2Circuit (recMaj3B2Circuit h)
      have heq_dim : 3 ^ (h + 1) = 3 * 3 ^ h := by rw [pow_succ, mul_comm]
      have hin : ∀ i < C.varCount, id i < 3 ^ (h + 1) + ([] : List B2Gate).length := by
        intro i hi; rw [hbc.2.1] at hi; simp; omega
      have hwf_inl := inlineB2_wf (n := 3 ^ (h + 1)) (gs := []) (C := C) (inMap := id)
        (fun _ hi => by simp at hi) hbc.1 hin
      dsimp only [inlineB2] at hwf_inl
      simp only [List.nil_append, List.length_nil, Nat.add_zero, hbc.2.1] at hwf_inl
      refine ⟨⟨hwf_inl.2, fun i => hwf_inl.1 i.val i.isLt⟩, rfl, ?_, fun x => ?_⟩
      · dsimp only [recMaj3B2Circuit, B2Circuit.size]
        rw [List.length_map]
        have hszC : C.size ≤ 3 * ((recMaj3B2Circuit h).size + 1) + 4 := by
          simpa [hm.2.2.1] using hbc.2.2.1
        change C.gates.length + 4 ≤ 4 * 3 ^ (h + 1)
        dsimp only [B2Circuit.size] at hszC hszh
        omega
      · let x' : Fin (3 * 3 ^ h) → Bool := x ∘ (finCongr heq_dim).symm
        have hsub : ∀ i < C.varCount,
            OracleCircuit.lookup (evalB2Gates [] (padInput (3 ^ (h + 1)) (vecToWord x))) (id i) =
              OracleCircuit.lookup (vecToWord x') i := by
          intro i hi
          rw [hbc.2.1] at hi
          simp only [evalB2Gates, id_eq]
          rw [padInput_eq_self (vecToWord_length x), lookup_vecToWord x (by omega),
            lookup_vecToWord x' hi]
          rfl
        have hinline := inlineB2_eval (n := 3 ^ (h + 1)) (gs := []) (C := C) (inMap := id)
          hbc.1 hin (vecToWord x) (vecToWord x') hsub
        dsimp only [inlineB2] at hinline
        simp only [List.nil_append, List.length_nil, Nat.add_zero, hbc.2.1] at hinline
        dsimp only [evalB2Vec, recMaj3B2Circuit, B2Circuit.eval]
        rw [hinline]
        exact hbc.2.2.2 x'

/-- Append two bit vectors `x : Fin n → Bool` and `w : Fin m → Bool` into `Fin (n + m) → Bool`. -/
def appendVec {n m : Nat} (x : Fin n → Bool) (w : Fin m → Bool) : Fin (n + m) → Bool :=
  fun i => if h : i.val < n then x ⟨i.val, h⟩ else w ⟨i.val - n, by omega⟩

/-- `vecToWord (appendVec x w) = vecToWord x ++ vecToWord w`. -/
theorem vecToWord_appendVec {n m : Nat} (x : Fin n → Bool) (w : Fin m → Bool) :
    vecToWord (appendVec x w) = vecToWord x ++ vecToWord w := by
  apply List.ext_getElem
  · simp [vecToWord_length]
  · intro i h1 h2
    simp only [vecToWord, List.getElem_ofFn, appendVec]
    by_cases hlt : i < n
    · rw [List.getElem_append_left (by simp; exact hlt)]
      simp [hlt]
    · rw [List.getElem_append_right (by simp; omega)]
      simp [hlt]

/-- Concrete nondeterministic circuit verifier for a Boolean function `f : (Fin n → Bool) → Bool`:
a well-formed `B2Circuit` taking `(x, w)` (`n + wLen` bits) such that
`f x = true ↔ ∃ w : Fin wLen → Bool, V(x, w) = true`. -/
structure NPVerifierSlice (n : Nat) (f : (Fin n → Bool) → Bool) where
  wLen : Nat
  circuit : B2Circuit
  wellFormed : circuit.WellFormed
  varCount_eq : circuit.varCount = n + wLen
  spec : ∀ x : Fin n → Bool,
    f x = true ↔ ∃ w : Fin wLen → Bool, evalB2Vec circuit (appendVec x w) = true

/-- **Polynomial-Size `NP` Family (`InNPFamily`):**
A family `F : (n : Nat) → (Fin n → Bool) → Bool` belongs to `InNPFamily` iff there exist
explicit polynomials bounding witness length `wLen n ≤ c_w * (n + 1)^d_w` and verifier
`B2Circuit` size `vSize n ≤ c_s * (n + 1)^d_s` for every input length `n`. -/
def InNPFamily (F : (n : Nat) → (Fin n → Bool) → Bool) : Prop :=
  ∃ (c_w d_w c_s d_s : Nat), ∀ n : Nat,
    ∃ V : NPVerifierSlice n (F n),
      V.wLen ≤ c_w * (n + 1) ^ d_w ∧ V.circuit.size ≤ c_s * (n + 1) ^ d_s

/-- Unflatten a `(k * n)`-bit vector into a `k`-tuple of `n`-bit vectors. -/
def unconcatVecs {k n : Nat} (z : Fin (k * n) → Bool) : Fin k → Fin n → Bool :=
  fun i j => z ⟨i.val * n + j.val, by
    have h1 : (i.val + 1) * n ≤ k * n := Nat.mul_le_mul_right n (Nat.succ_le_of_lt i.isLt)
    have h2 : i.val * n + n = (i.val + 1) * n := by ring
    omega⟩

/-- `unconcatVecs (concatVecs xs) = xs`. -/
theorem unconcatVecs_concatVecs {k n : Nat} (xs : Fin k → Fin n → Bool) :
    unconcatVecs (concatVecs xs) = xs := by
  funext i j
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le j.val) j.isLt
  dsimp only [unconcatVecs, concatVecs]
  have hdiv : (i.val * n + j.val) / n = i.val := by
    rw [Nat.mul_comm, Nat.mul_add_div hn, Nat.div_eq_of_lt j.isLt, add_zero]
  have hmod : (i.val * n + j.val) % n = j.val := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
  congr 1
  · exact Fin.ext hdiv
  · exact Fin.ext hmod

/-- `concatVecs (unconcatVecs z) = z`. -/
theorem concatVecs_unconcatVecs {k n : Nat} (z : Fin (k * n) → Bool) :
    concatVecs (unconcatVecs z) = z := by
  funext idx
  dsimp only [concatVecs, unconcatVecs]
  congr 1
  apply Fin.ext
  exact Nat.div_add_mod' idx.val n

/-- **Monotone `NP`-Preservation Theorem (`monotone_comp_in_NP`):**
Given ANY `f : (Fin n → Bool) → Bool` with concrete `NPVerifierSlice n f` (witness length
`wLen`, verifier circuit `V`), and ANY **monotone** combiner `g : (Fin k → Bool) → Bool`
computed by a well-formed `k`-input `B2Circuit` `C_g`, the direct-product composition
`z ↦ g(f(z_1), ..., f(z_k))` admits an explicit concrete `NPVerifierSlice (k * n)` with:
- witness length `k * wLen` (NO `coNP` witnesses needed!),
- verifier `B2Circuit` size `≤ k * (V.size + 1) + C_g.size`. -/
theorem monotone_comp_in_NP {k n : Nat}
    {f : (Fin n → Bool) → Bool} (V : NPVerifierSlice n f)
    {g : (Fin k → Bool) → Bool} (hg_mono : IsMonotoneBool g)
    {C_g : B2Circuit} (hwfG : C_g.WellFormed) (hvcG : C_g.varCount = k)
    (hevalG : ∀ u : Fin k → Bool, evalB2Vec C_g u = g u) :
    ∃ V' : NPVerifierSlice (k * n) (fun z => directProdComp g f (unconcatVecs z)),
      V'.wLen = k * V.wLen ∧ V'.circuit.size ≤ k * (V.circuit.size + 1) + C_g.size := by
  -- First prove the core witness equivalence independent of circuit wiring
  have hwitness_iff : ∀ z : Fin (k * n) → Bool,
      directProdComp g f (unconcatVecs z) = true ↔
        ∃ ws : Fin (k * V.wLen) → Bool,
          g (fun i : Fin k => evalB2Vec V.circuit
            (appendVec (unconcatVecs z i) (unconcatVecs ws i))) = true := by
    intro z
    constructor
    · intro htrue
      have hex_i : ∀ i : Fin k, ∃ w : Fin V.wLen → Bool,
          evalB2Vec V.circuit (appendVec (unconcatVecs z i) w) = f (unconcatVecs z i) := by
        intro i
        cases hf : f (unconcatVecs z i)
        · refine ⟨zeroVec V.wLen, ?_⟩
          cases hv : evalB2Vec V.circuit (appendVec (unconcatVecs z i) (zeroVec V.wLen))
          · rfl
          · exfalso
            have := (V.spec (unconcatVecs z i)).mpr ⟨zeroVec V.wLen, hv⟩
            rw [this] at hf; cases hf
        · exact (V.spec (unconcatVecs z i)).mp hf
      choose wfun hwfun using hex_i
      refine ⟨concatVecs wfun, ?_⟩
      have harg : (fun i : Fin k => evalB2Vec V.circuit
          (appendVec (unconcatVecs z i) (unconcatVecs (concatVecs wfun) i))) =
          fun i : Fin k => f (unconcatVecs z i) := by
        funext i
        rw [unconcatVecs_concatVecs, hwfun i]
      rw [harg]
      exact htrue
    · rintro ⟨ws, hgs⟩
      refine hg_mono _ _ (fun i hi => ?_) hgs
      exact (V.spec (unconcatVecs z i)).mpr ⟨unconcatVecs ws i, hi⟩
  -- Now construct the explicit `B2Circuit` computing `g (V(z_0, ws_0), ..., V(z_{k-1}, ws_{k-1}))`
  let totalVars := k * n + k * V.wLen
  by_cases htv : totalVars = 0
  · -- Degenerate case `k * n + k * V.wLen = 0`
    let C' := constB2Circuit totalVars (g (fun _ => evalB2Vec V.circuit (appendVec (zeroVec n) (zeroVec V.wLen))))
    refine ⟨⟨k * V.wLen, C', constB2Circuit_wellFormed _ _, rfl, ?_⟩, rfl, by simp [C']⟩
    intro z
    rw [hwitness_iff z]
    constructor
    · rintro ⟨ws, hws⟩
      refine ⟨ws, ?_⟩
      rw [constB2Circuit_eval]
      have heq_arg : (fun _ : Fin k => evalB2Vec V.circuit (appendVec (zeroVec n) (zeroVec V.wLen))) =
          fun i : Fin k => evalB2Vec V.circuit (appendVec (unconcatVecs z i) (unconcatVecs ws i)) := by
        funext i
        have hkn : k * n = 0 := by dsimp only [totalVars] at htv; omega
        have hkw : k * V.wLen = 0 := by dsimp only [totalVars] at htv; omega
        have hkpos : 0 < k := Nat.lt_of_le_of_lt (Nat.zero_le i.val) i.isLt
        have hn0 : n = 0 := by rcases Nat.mul_eq_zero.mp hkn with hk0 | hn0 <;> omega
        have hw0 : V.wLen = 0 := by rcases Nat.mul_eq_zero.mp hkw with hk0 | hw0 <;> omega
        congr 1; funext j
        have : j.val < 0 := by have := j.isLt; omega
        omega
      rw [heq_arg]; exact hws
    · rintro ⟨ws, hws⟩
      rw [constB2Circuit_eval] at hws
      refine ⟨zeroVec (k * V.wLen), ?_⟩
      have heq_arg : (fun i : Fin k => evalB2Vec V.circuit
            (appendVec (unconcatVecs z i) (unconcatVecs (zeroVec (k * V.wLen)) i))) =
          fun _ : Fin k => evalB2Vec V.circuit (appendVec (zeroVec n) (zeroVec V.wLen)) := by
        funext i
        have hkn : k * n = 0 := by dsimp only [totalVars] at htv; omega
        have hkw : k * V.wLen = 0 := by dsimp only [totalVars] at htv; omega
        have hkpos : 0 < k := Nat.lt_of_le_of_lt (Nat.zero_le i.val) i.isLt
        have hn0 : n = 0 := by rcases Nat.mul_eq_zero.mp hkn with hk0 | hn0 <;> omega
        have hw0 : V.wLen = 0 := by rcases Nat.mul_eq_zero.mp hkw with hk0 | hw0 <;> omega
        congr 1; funext j
        have : j.val < 0 := by have := j.isLt; omega
        omega
      rw [heq_arg]; exact hws
  · have hpos : 0 < totalVars := Nat.pos_of_ne_zero htv
    let blockMap : Nat → Nat → Nat := fun b j =>
      if b < k then
        if j < n then b * n + j else k * n + b * V.wLen + (j - n)
      else 0
    have hmap : ∀ b j, j < n + V.wLen → blockMap b j < totalVars := by
      intro b j hj
      dsimp only [blockMap, totalVars]
      split_ifs with hb hjn
      · have h1 : (b + 1) * n ≤ k * n := Nat.mul_le_mul_right n (Nat.succ_le_of_lt hb)
        have h2 : b * n + n = (b + 1) * n := by ring
        omega
      · have h1 : (b + 1) * V.wLen ≤ k * V.wLen :=
          Nat.mul_le_mul_right V.wLen (Nat.succ_le_of_lt hb)
        have h2 : b * V.wLen + V.wLen = (b + 1) * V.wLen := by ring
        omega
      · exact hpos
    have hpar := inlineParallelBlocks_spec hpos V.wellFormed V.varCount_eq blockMap hmap k
    set res := inlineParallelBlocks totalVars (n + V.wLen) V.circuit blockMap k
    rcases hpar with ⟨hgs_wf, hlen_le, _, houts_lt, houts_eval⟩
    have hinG : ∀ i < C_g.varCount, res.2.getD i 0 < totalVars + res.1.length := by
      intro i hi; rw [hvcG] at hi; exact houts_lt i hi
    have hwf_fin := inlineB2_wf hgs_wf hwfG hinG
    let C' : B2Circuit :=
      { varCount := totalVars
        gates := (inlineB2 totalVars res.1 C_g (fun i => res.2.getD i 0)).1
        out := (inlineB2 totalVars res.1 C_g (fun i => res.2.getD i 0)).2 }
    have hC'_wf : C'.WellFormed := ⟨hwf_fin.2, fun i => hwf_fin.1 i.val i.isLt⟩
    have hC'_sz : C'.size ≤ k * (V.circuit.size + 1) + C_g.size := by
      dsimp only [C', B2Circuit.size] at hlen_le ⊢
      rw [inlineB2_length]
      dsimp only [B2Circuit.size]
      omega
    have hC'_eval : ∀ (z : Fin (k * n) → Bool) (ws : Fin (k * V.wLen) → Bool),
        evalB2Vec C' (appendVec z ws) =
          g (fun i : Fin k => evalB2Vec V.circuit
            (appendVec (unconcatVecs z i) (unconcatVecs ws i))) := by
      intro z ws
      dsimp only [evalB2Vec, C', B2Circuit.eval]
      let u : Fin k → Bool := fun i =>
        evalB2Vec V.circuit (appendVec (unconcatVecs z i) (unconcatVecs ws i))
      have hsubG : ∀ i < C_g.varCount,
          OracleCircuit.lookup (evalB2Gates res.1 (padInput totalVars (vecToWord (appendVec z ws))))
            (res.2.getD i 0) =
          OracleCircuit.lookup (vecToWord u) i := by
        intro i hi
        rw [hvcG] at hi
        rw [houts_eval (vecToWord (appendVec z ws)) i hi, lookup_vecToWord u hi]
        have hword :
            ((List.range (n + V.wLen)).map fun j =>
              OracleCircuit.lookup (vecToWord (appendVec z ws)) (blockMap i j)) =
            vecToWord (appendVec (unconcatVecs z ⟨i, hi⟩) (unconcatVecs ws ⟨i, hi⟩)) := by
          apply List.ext_getElem
          · simp [vecToWord_length]
          · intro j hj1 hj2
            have hj : j < n + V.wLen := by simpa using hj1
            simp only [List.getElem_map, List.getElem_range, blockMap, hi, ↓reduceIte]
            by_cases hjn : j < n
            · simp only [hjn, ↓reduceIte]
              have hlt_kn : i * n + j < k * n := by
                have h1 : (i + 1) * n ≤ k * n := Nat.mul_le_mul_right n (Nat.succ_le_of_lt hi)
                have h2 : i * n + n = (i + 1) * n := by ring
                omega
              rw [lookup_vecToWord (appendVec z ws) (by omega)]
              simp only [vecToWord, List.getElem_ofFn, appendVec, hjn, hlt_kn, ↓reduceDIte,
                unconcatVecs]
            · simp only [hjn, ↓reduceIte]
              have hlt_kw : i * V.wLen + (j - n) < k * V.wLen := by
                have h1 : (i + 1) * V.wLen ≤ k * V.wLen :=
                  Nat.mul_le_mul_right V.wLen (Nat.succ_le_of_lt hi)
                have h2 : i * V.wLen + V.wLen = (i + 1) * V.wLen := by ring
                omega
              rw [lookup_vecToWord (appendVec z ws) (by omega)]
              have hnotlt : ¬ k * n + i * V.wLen + (j - n) < k * n := by omega
              simp only [vecToWord, List.getElem_ofFn, appendVec, hjn, hnotlt, ↓reduceDIte,
                unconcatVecs]
              congr 1; apply Fin.ext; dsimp only; omega
        rw [hword]; rfl
      rw [inlineB2_eval hwfG hinG (vecToWord (appendVec z ws)) (vecToWord u) hsubG]
      exact hevalG u
    refine ⟨⟨k * V.wLen, C', hC'_wf, rfl, fun z => ?_⟩, rfl, hC'_sz⟩
    rw [hwitness_iff z]
    constructor
    · rintro ⟨ws, hws⟩; exact ⟨ws, by rw [hC'_eval]; exact hws⟩
    · rintro ⟨ws, hws⟩; exact ⟨ws, by rw [← hC'_eval]; exact hws⟩

/-- **Non-Monotone `PARITY` Witness-Composition Unsoundness (`parity_witness_comp_unsound`):**
Unlike monotone combiners, plugging `k` independent `NP` verifiers into `PARITY_k` fails
soundness for every even `k ≥ 2` whenever `V` has any accepting `(x₀, w_good)` and rejecting
`(x₀, w_bad)` pair: `PARITY_k(f(x₀), ..., f(x₀)) = false`, yet
`PARITY_k(V(x₀, w_good), V(x₀, w_bad), ..., V(x₀, w_bad)) = true`. -/
theorem parity_witness_comp_unsound {k n : Nat} (hk_even : Even k) (hk_pos : 2 ≤ k)
    {f : (Fin n → Bool) → Bool} (V : NPVerifierSlice n f)
    {x₀ : Fin n → Bool} {w_good w_bad : Fin V.wLen → Bool}
    (hgood : evalB2Vec V.circuit (appendVec x₀ w_good) = true)
    (hbad : evalB2Vec V.circuit (appendVec x₀ w_bad) = false) :
    let xs : Fin k → Fin n → Bool := fun _ => x₀
    let ws : Fin k → Fin V.wLen → Bool := fun i => if i.val = 0 then w_good else w_bad
    directProdComp (parityBool k) f xs = false ∧
    parityBool k (fun i => evalB2Vec V.circuit (appendVec (xs i) (ws i))) = true := by
  intro xs ws
  have hfx₀ : f x₀ = true := (V.spec x₀).mpr ⟨w_good, hgood⟩
  have hfold_const : ∀ (L : List (Fin k)) (init : Bool),
      L.foldl (fun acc _ => xor acc true) init = if Even L.length then init else !init := by
    intro L
    induction L with
    | nil => intro init; simp
    | cons a as ih =>
        intro init
        simp only [List.foldl_cons, List.length_cons, ih]
        by_cases he : Even as.length
        · have hodd : ¬ Even (as.length + 1) := by
            rcases he with ⟨m, hm⟩; rintro ⟨r, hr⟩; omega
          simp [he, hodd]
        · have hev : Even (as.length + 1) := by
            have : as.length % 2 = 1 := by
              by_contra h0; exact he ⟨as.length / 2, by omega⟩
            exact ⟨as.length / 2 + 1, by omega⟩
          simp [he, hev]
  constructor
  · dsimp only [directProdComp, parityBool, xs]
    simp_rw [hfx₀]
    rw [hfold_const, List.length_finRange]
    simp [hk_even]
  · dsimp only [parityBool, xs, ws]
    have hsplit : List.finRange k = ⟨0, by omega⟩ :: (List.finRange (k - 1)).map
        (fun i : Fin (k - 1) => (⟨i.val + 1, by omega⟩ : Fin k)) := by
      have hk1 : k = (k - 1) + 1 := by omega
      apply List.ext_getElem
      · simp; omega
      · intro i h1 h2
        cases i with
        | zero => simp [List.getElem_finRange]
        | succ i' => simp [List.getElem_finRange]
    rw [hsplit, List.foldl_cons]
    simp only [↓reduceIte, hgood, Bool.false_xor, List.foldl_map]
    have hstep_fn :
        (fun (acc : Bool) (i : Fin (k - 1)) =>
          xor acc (evalB2Vec V.circuit (appendVec x₀ (if i.val + 1 = 0 then w_good else w_bad)))) =
        fun acc _ => acc := by
      funext acc i
      simp [hbad]
    rw [hstep_fn]
    have htail : ∀ (L : List (Fin (k - 1))), L.foldl (fun acc _ => acc) true = true := by
      intro L; induction L with
      | nil => rfl
      | cons _ _ ih => exact ih
    exact htail _

end MonotoneNPPreservation

/-! ## Section 2: O'Donnell (2004) Main Hardness Amplification Theorem Within `NP` -/

section MainAmplificationTheorem

/-- Concrete `B2Circuit` computing `tribesRecMaj3 r s h` (`Tribes_{r, s} ∘ RecMaj3_h`). -/
def tribesRecMaj3B2Circuit (r s h : Nat) : B2Circuit :=
  blockCompB2 (r * s) (3 ^ h) (tribesB2Circuit r s) (recMaj3B2Circuit h)

/-- `tribesRecMaj3B2Circuit r s h` is well-formed, has `varCount = (r * s) * 3^h`, linear gate
count `≤ 6 * ((r * s) * 3^h) + 2 * r`, and computes `tribesRecMaj3 r s h`. -/
theorem tribesRecMaj3B2Circuit_spec (r s h : Nat) :
    (tribesRecMaj3B2Circuit r s h).WellFormed ∧
    (tribesRecMaj3B2Circuit r s h).varCount = (r * s) * 3 ^ h ∧
    (tribesRecMaj3B2Circuit r s h).size ≤ 6 * ((r * s) * 3 ^ h) + 2 * r ∧
    ∀ x : Fin ((r * s) * 3 ^ h) → Bool,
      evalB2Vec (tribesRecMaj3B2Circuit r s h) x = tribesRecMaj3 r s h x := by
  have htr := tribesB2Circuit_spec r s
  have hrm := recMaj3B2Circuit_spec h
  have hbc := blockCompB2_spec htr.1 htr.2.1 htr.2.2.2 hrm.1 hrm.2.1 hrm.2.2.2
  refine ⟨hbc.1, hbc.2.1, ?_, hbc.2.2.2⟩
  have h3pow : 1 ≤ 3 ^ h := Nat.one_le_pow h 3 (by decide)
  have hrm_sz : (recMaj3B2Circuit h).size + 1 ≤ 4 * 3 ^ h := by omega
  have h1 : (r * s) * ((recMaj3B2Circuit h).size + 1) ≤ (r * s) * (4 * 3 ^ h) :=
    Nat.mul_le_mul_left (r * s) hrm_sz
  have h2 : (r * s) ≤ (r * s) * 3 ^ h := Nat.le_mul_of_pos_right (r * s) (by omega)
  have h3 : (r * s) * (4 * 3 ^ h) + (r * s + 2 * r) ≤ 6 * ((r * s) * 3 ^ h) + 2 * r := by
    have : (r * s) * (4 * 3 ^ h) = 4 * ((r * s) * 3 ^ h) := by ring
    omega
  have htr_sz := htr.2.2.1
  have hbc_sz := hbc.2.2.1
  dsimp only [tribesRecMaj3B2Circuit]
  omega

/-- Elementary upper bound `(9 / 8)^6 ≥ 2`, allowing `h₁ = 6 * t` to boost `(9/8)^{h₁} ≥ 2^t`. -/
theorem nine_eighths_pow_six_ge_two : (2 : ℝ) ≤ (9 / 8 : ℝ) ^ 6 := by
  norm_num

/-- Elementary upper bound `(13 / 16)^4 ≤ 1 / 2`, allowing `h₂ = 4 * u` to shrink
`(13/16)^{h₂} ≤ 2^{-u}`. -/
theorem thirteen_sixteenths_pow_four_le_half : (13 / 16 : ℝ) ^ 4 ≤ 1 / 2 := by
  norm_num

/-- `3 ^ (6 * t) ≤ (2 ^ t) ^ 10` (since `3^6 = 729 ≤ 1024 = 2^10`). -/
theorem three_pow_six_mul_le (t : Nat) : 3 ^ (6 * t) ≤ (2 ^ t) ^ 10 := by
  rw [pow_mul, ← pow_mul (2 : Nat) t 10, mul_comm t 10, pow_mul]
  exact Nat.pow_le_pow_left (by decide : 3 ^ 6 ≤ 2 ^ 10) t

/-- `3 ^ (4 * u) ≤ (2 ^ u) ^ 7` (since `3^4 = 81 ≤ 128 = 2^7`). -/
theorem three_pow_four_mul_le (u : Nat) : 3 ^ (4 * u) ≤ (2 ^ u) ^ 7 := by
  rw [pow_mul, ← pow_mul (2 : Nat) u 7, mul_comm u 7, pow_mul]
  exact Nat.pow_le_pow_left (by decide : 3 ^ 4 ≤ 2 ^ 7) u

/-- **O'Donnell (2004) Finite Quantitative `Tribes ∘ RecMaj3` Amplification Theorem
(`od04_tribesRecMaj3_amplification`):**
Given a balanced function `f : (Fin n → Bool) → Bool` that is `δ`-mildly hard against
`B2Circuit`s of size `majorityCircuitSizeBound (impagliazzoRounds ε δ) s` and verified in `NP`
by `V : NPVerifierSlice n f`:
for every `s_t ≥ 1` and heights `h₁, h₂` satisfying `(9/8)^{h₁} * δ ≥ 1/2` and
`(13/16)^{h₂} ≤ 1 / s_t`, letting `r = balancedTribesR s_t`, `k = (r * s_t) * 3^(h₁ + h₂)`,
and `g = tribesRecMaj3 r s_t (h₁ + h₂)`:
1. Every well-formed `(k * n)`-input `B2Circuit` `C` of size `≤ s` agrees with `g ∘ f^k` on at
   most `(1/2 + (1/2) * √(5 * 2^{-s_t}) + (3/2) * k * δ * ε) * (2^n)^k` inputs.
2. `g ∘ f^k` remains in `NP`, witnessed by an explicit `NPVerifierSlice (k * n)` with witness
   length `k * V.wLen` and verifier circuit size
   `≤ k * (V.circuit.size + 1) + (tribesRecMaj3B2Circuit r s_t (h₁ + h₂)).size`. -/
theorem od04_tribesRecMaj3_amplification {n s : Nat}
    {f : (Fin n → Bool) → Bool}
    (hbal : uniformExpect (boolToSignFun f) = 0)
    (V : NPVerifierSlice n f)
    {δ ε : ℚ} (hδ0 : (0 : ℚ) < δ) (hδ1 : δ ≤ 1) (hε0 : (0 : ℚ) < ε)
    (hhard : IsMildlyHardB2 f (majorityCircuitSizeBound (impagliazzoRounds ε δ) s) δ)
    {s_t h₁ h₂ : Nat} (hs_t : 1 ≤ s_t)
    (hh₁ : 1 / 2 ≤ (9 / 8 : ℝ) ^ h₁ * (δ : ℝ))
    (hh₂ : (13 / 16 : ℝ) ^ h₂ ≤ 1 / (s_t : ℝ)) :
    let r := balancedTribesR s_t
    let k := (r * s_t) * 3 ^ (h₁ + h₂)
    let g := tribesRecMaj3 r s_t (h₁ + h₂)
    (∀ C : B2Circuit, C.WellFormed → C.varCount = k * n → C.size ≤ s →
      (countTuples k n (fun xs => decide (evalB2Vec C (concatVecs xs) = directProdComp g f xs)) : ℝ) ≤
        (1 / 2 + (1 / 2) * Real.sqrt (5 * (2 : ℝ)⁻¹ ^ s_t) +
          (3 / 2) * (k : ℝ) * (δ : ℝ) * (ε : ℝ)) * (((2 ^ n) ^ k : Nat) : ℝ)) ∧
    (∃ V' : NPVerifierSlice (k * n) (fun z => directProdComp g f (unconcatVecs z)),
      V'.wLen = k * V.wLen ∧
      V'.circuit.size ≤ k * (V.circuit.size + 1) +
        (tribesRecMaj3B2Circuit r s_t (h₁ + h₂)).size) := by
  intro r k g
  have hδ0_r : (0 : ℝ) < (δ : ℝ) := by exact_mod_cast hδ0
  have hδ1_r : (δ : ℝ) ≤ 1 := by exact_mod_cast hδ1
  have hns := tribesRecMaj3_noiseStab_and_expBias_le hδ0_r hδ1_r hs_t hh₁ hh₂
  constructor
  · intro C hC_wf hC_vc hC_sz
    have hamp := (od04_amplification_from_mild_hardness g hδ0 hδ1 hε0 hhard hC_wf hC_vc hC_sz).1
    rw [funcBias_eq_zero_of_balanced hbal, mul_zero, add_zero] at hamp
    have hpow_nn : (0 : ℝ) ≤ (((2 ^ n) ^ k : Nat) : ℝ) := by positivity
    have hexp_le : expBias (δ : ℝ) (boolToSignFun g) ≤ Real.sqrt (5 * (2 : ℝ)⁻¹ ^ s_t) := hns.2
    nlinarith
  · have htr := tribesB2Circuit_spec r s_t
    have hrm := recMaj3B2Circuit_spec (h₁ + h₂)
    have hbc := blockCompB2_spec htr.1 htr.2.1 htr.2.2.2 hrm.1 hrm.2.1 hrm.2.2.2
    exact monotone_comp_in_NP V (tribesRecMaj3_monotone r s_t (h₁ + h₂))
      hbc.1 hbc.2.1 hbc.2.2.2

/-- **O'Donnell (2004) Arbitrary Rational Rate `< 1 / 2` Amplification Theorem
(`od04_hardness_amp_within_np_rate`):**
For ANY rational target exponent `p / q < 1 / 2` (`1 ≤ p`, `2 * p + 1 ≤ q`), ANY `n ≥ 1`,
ANY balanced `f : (Fin n → Bool) → Bool` with `NPVerifierSlice n f` that is `(1 / 2^t)`-hard
against `B2Circuit`s of size `majorityCircuitSizeBound (impagliazzoRounds ε (1 / 2^t)) s`,
choosing `s_t = 2 * m` (where `2^m` dominates `2^q * (2m * (2^t)^10 * (2^u)^7 * n)^p` and
`2^u ≥ 2 * m`), `h₁ = 6 * t`, `h₂ = 4 * u`, and `ε ≤ 1 / (3 * k * 2^m)` produces an explicit
`NP`-verifiable function `f' = g ∘ f^k` on `N = k * n` bits whose circuit advantage `adv`
against ALL size-`s` `B2Circuit`s satisfies **`adv ^ q * N ^ p ≤ 1`** (i.e.,
`adv ≤ 1 / N^{p/q}`, approaching `1/2 - 1 / N^{1/2 - o(1)}` as `p / q → 1 / 2`)! -/
theorem od04_hardness_amp_within_np_rate {n s t m u p q : Nat}
    (hm : 1 ≤ m) (hpq : 2 * p + 1 ≤ q)
    (hu : 2 * m ≤ 2 ^ u)
    (hdom : 2 ^ q * ((2 * m * (2 ^ t) ^ 10 * (2 ^ u) ^ 7 * n) ^ p) ≤ 2 ^ ((q - 2 * p) * m))
    {f : (Fin n → Bool) → Bool}
    (hbal : uniformExpect (boolToSignFun f) = 0)
    (V : NPVerifierSlice n f)
    {ε : ℚ} (hε0 : (0 : ℚ) < ε)
    (hhard : IsMildlyHardB2 f
      (majorityCircuitSizeBound (impagliazzoRounds ε (1 / ((2 ^ t : Nat) : ℚ))) s)
      (1 / ((2 ^ t : Nat) : ℚ)))
    (hε_small :
      let r := balancedTribesR (2 * m)
      let k := (r * (2 * m)) * 3 ^ (6 * t + 4 * u)
      (3 / 2 : ℝ) * (k : ℝ) * ((1 / ((2 ^ t : Nat) : ℚ) : ℚ) : ℝ) * (ε : ℝ) ≤
        (1 / 2 : ℝ) * (2 : ℝ)⁻¹ ^ m) :
    let r := balancedTribesR (2 * m)
    let k := (r * (2 * m)) * 3 ^ (6 * t + 4 * u)
    let g := tribesRecMaj3 r (2 * m) (6 * t + 4 * u)
    let adv : ℝ := (1 / 2) * Real.sqrt (5 * (2 : ℝ)⁻¹ ^ (2 * m)) +
      (3 / 2) * (k : ℝ) * ((1 / ((2 ^ t : Nat) : ℚ) : ℚ) : ℝ) * (ε : ℝ)
    (0 ≤ adv ∧ adv ^ q * ((k * n : Nat) : ℝ) ^ p ≤ 1) ∧
    (∀ C : B2Circuit, C.WellFormed → C.varCount = k * n → C.size ≤ s →
      (countTuples k n (fun xs => decide (evalB2Vec C (concatVecs xs) = directProdComp g f xs)) : ℝ) ≤
        (1 / 2 + adv) * (((2 ^ n) ^ k : Nat) : ℝ)) ∧
    (∃ V' : NPVerifierSlice (k * n) (fun z => directProdComp g f (unconcatVecs z)),
      V'.wLen = k * V.wLen ∧
      V'.circuit.size ≤ k * (V.circuit.size + 1) +
        (tribesRecMaj3B2Circuit r (2 * m) (6 * t + 4 * u)).size) := by
  intro r k g adv
  set δ : ℚ := 1 / ((2 ^ t : Nat) : ℚ)
  have h2t_pos_q : (0 : ℚ) < ((2 ^ t : Nat) : ℚ) := by positivity
  have h2t_ge1_q : (1 : ℚ) ≤ ((2 ^ t : Nat) : ℚ) := by
    exact_mod_cast Nat.one_le_pow t 2 (by decide)
  have hδ0 : (0 : ℚ) < δ := div_pos zero_lt_one h2t_pos_q
  have hδ1 : δ ≤ 1 := (div_le_one h2t_pos_q).mpr h2t_ge1_q
  have hδ_real : (δ : ℝ) = ((2 : ℝ) ^ t)⁻¹ := by
    dsimp only [δ]; push_cast; simp [one_div]
  have hh₁ : 1 / 2 ≤ (9 / 8 : ℝ) ^ (6 * t) * (δ : ℝ) := by
    rw [hδ_real, pow_mul]
    have hpow : (2 : ℝ) ^ t ≤ ((9 / 8 : ℝ) ^ 6) ^ t :=
      pow_le_pow_left₀ (by norm_num) nine_eighths_pow_six_ge_two t
    have h2t_pos : (0 : ℝ) < (2 : ℝ) ^ t := by positivity
    have h1 : (1 : ℝ) ≤ ((9 / 8 : ℝ) ^ 6) ^ t * ((2 : ℝ) ^ t)⁻¹ := by
      have hmul := mul_le_mul_of_nonneg_right hpow (inv_nonneg.mpr (le_of_lt h2t_pos))
      rwa [mul_inv_cancel₀ h2t_pos.ne'] at hmul
    linarith
  have hh₂ : (13 / 16 : ℝ) ^ (4 * u) ≤ 1 / ((2 * m : Nat) : ℝ) := by
    rw [pow_mul]
    have hpow : ((13 / 16 : ℝ) ^ 4) ^ u ≤ (1 / 2 : ℝ) ^ u :=
      pow_le_pow_left₀ (by positivity) thirteen_sixteenths_pow_four_le_half u
    have h2u_le : (1 / 2 : ℝ) ^ u ≤ 1 / ((2 * m : Nat) : ℝ) := by
      rw [one_div, inv_pow, one_div]
      have hu_r : ((2 * m : Nat) : ℝ) ≤ (2 : ℝ) ^ u := by exact_mod_cast hu
      have hm_pos : (0 : ℝ) < ((2 * m : Nat) : ℝ) := by exact_mod_cast (show 0 < 2 * m by omega)
      exact (inv_le_inv₀ (by positivity) hm_pos).mpr hu_r
    exact le_trans hpow h2u_le
  have hmain := od04_tribesRecMaj3_amplification hbal V hδ0 hδ1 hε0 hhard (by omega : 1 ≤ 2 * m)
    hh₁ hh₂
  refine ⟨⟨?_, ?_⟩, ?_, hmain.2⟩
  · dsimp only [adv]; positivity
  · -- Prove `adv ^ q * (k * n) ^ p ≤ 1`
    have hsqrt_le : Real.sqrt (5 * (2 : ℝ)⁻¹ ^ (2 * m)) ≤ 3 * (2 : ℝ)⁻¹ ^ m := by
      have hsq : 5 * (2 : ℝ)⁻¹ ^ (2 * m) ≤ (3 * (2 : ℝ)⁻¹ ^ m) ^ 2 := by
        rw [mul_pow, ← pow_mul, mul_comm m 2]
        have hnn : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ (2 * m) := by positivity
        nlinarith
      rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 3 * (2 : ℝ)⁻¹ ^ m)]
      exact Real.sqrt_le_sqrt hsq
    have hadv_le : adv ≤ 2 * (2 : ℝ)⁻¹ ^ m := by
      dsimp only [adv]
      linarith [hsqrt_le, hε_small]
    have hr_le : r ≤ 2 ^ (2 * m) := (balancedTribesR_spec (by omega : 1 ≤ 2 * m)).2.1
    have hk_le_nat : k * n ≤ 2 ^ (2 * m) * (2 * m * (2 ^ t) ^ 10 * (2 ^ u) ^ 7 * n) := by
      dsimp only [k]
      rw [pow_add]
      have h31 := three_pow_six_mul_le t
      have h32 := three_pow_four_mul_le u
      have hprod : r * (2 * m) * (3 ^ (6 * t) * 3 ^ (4 * u)) * n ≤
          2 ^ (2 * m) * (2 * m) * ((2 ^ t) ^ 10 * (2 ^ u) ^ 7) * n := by
        refine Nat.mul_le_mul_right n ?_
        refine Nat.mul_le_mul (Nat.mul_le_mul_right (2 * m) hr_le) (Nat.mul_le_mul h31 h32)
      calc r * (2 * m) * (3 ^ (6 * t) * 3 ^ (4 * u)) * n
          ≤ 2 ^ (2 * m) * (2 * m) * ((2 ^ t) ^ 10 * (2 ^ u) ^ 7) * n := hprod
        _ = 2 ^ (2 * m) * (2 * m * (2 ^ t) ^ 10 * (2 ^ u) ^ 7 * n) := by ring
    have hkn_le_real : ((k * n : Nat) : ℝ) ^ p ≤
        (2 : ℝ) ^ (2 * p * m) * (((2 * m * (2 ^ t) ^ 10 * (2 ^ u) ^ 7 * n : Nat) : ℝ) ^ p) := by
      have hcast : ((k * n : Nat) : ℝ) ≤
          (2 : ℝ) ^ (2 * m) * ((2 * m * (2 ^ t) ^ 10 * (2 ^ u) ^ 7 * n : Nat) : ℝ) := by
        exact_mod_cast hk_le_nat
      calc
        ((k * n : Nat) : ℝ) ^ p
            ≤ ((2 : ℝ) ^ (2 * m) * ((2 * m * (2 ^ t) ^ 10 * (2 ^ u) ^ 7 * n : Nat) : ℝ)) ^ p :=
              pow_le_pow_left₀ (Nat.cast_nonneg _) hcast p
        _ = ((2 : ℝ) ^ (2 * m)) ^ p * ((2 * m * (2 ^ t) ^ 10 * (2 ^ u) ^ 7 * n : Nat) : ℝ) ^ p :=
              mul_pow _ _ _
        _ = (2 : ℝ) ^ (2 * p * m) * ((2 * m * (2 ^ t) ^ 10 * (2 ^ u) ^ 7 * n : Nat) : ℝ) ^ p := by
              rw [← pow_mul]; congr 2; ring
    have hadv_pow : adv ^ q ≤ (2 : ℝ) ^ q * (2 : ℝ)⁻¹ ^ (q * m) := by
      calc
        adv ^ q ≤ (2 * (2 : ℝ)⁻¹ ^ m) ^ q := pow_le_pow_left₀ (by dsimp only [adv]; positivity) hadv_le q
        _ = (2 : ℝ) ^ q * ((2 : ℝ)⁻¹ ^ m) ^ q := mul_pow _ _ _
        _ = (2 : ℝ) ^ q * (2 : ℝ)⁻¹ ^ (q * m) := by rw [← pow_mul, mul_comm m q]
    have hdom_real :
        (2 : ℝ) ^ q * ((2 * m * (2 ^ t) ^ 10 * (2 ^ u) ^ 7 * n : Nat) : ℝ) ^ p ≤
          (2 : ℝ) ^ ((q - 2 * p) * m) := by
      set B : Nat := 2 * m * (2 ^ t) ^ 10 * (2 ^ u) ^ 7 * n
      have hcast : ((2 ^ q * B ^ p : Nat) : ℝ) ≤ ((2 ^ ((q - 2 * p) * m) : Nat) : ℝ) := by
        exact_mod_cast hdom
      simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hcast
    have hsplit_exp : (q - 2 * p) * m + 2 * p * m = q * m := by
      have : (q - 2 * p) + 2 * p = q := by omega
      calc (q - 2 * p) * m + 2 * p * m = ((q - 2 * p) + 2 * p) * m := by ring
        _ = q * m := by rw [this]
    have h2qm_pos : (0 : ℝ) < (2 : ℝ) ^ (q * m) := by positivity
    calc
      adv ^ q * ((k * n : Nat) : ℝ) ^ p
          ≤ ((2 : ℝ) ^ q * (2 : ℝ)⁻¹ ^ (q * m)) *
              ((2 : ℝ) ^ (2 * p * m) * ((2 * m * (2 ^ t) ^ 10 * (2 ^ u) ^ 7 * n : Nat) : ℝ) ^ p) :=
            mul_le_mul hadv_pow hkn_le_real (by positivity) (by positivity)
      _ = ((2 : ℝ) ^ q * ((2 * m * (2 ^ t) ^ 10 * (2 ^ u) ^ 7 * n : Nat) : ℝ) ^ p) *
            (2 : ℝ) ^ (2 * p * m) * (2 : ℝ)⁻¹ ^ (q * m) := by ring
      _ ≤ (2 : ℝ) ^ ((q - 2 * p) * m) * (2 : ℝ) ^ (2 * p * m) * (2 : ℝ)⁻¹ ^ (q * m) := by
            have hnn : (0 : ℝ) ≤ (2 : ℝ) ^ (2 * p * m) * (2 : ℝ)⁻¹ ^ (q * m) := by positivity
            calc
              ((2 : ℝ) ^ q * ((2 * m * (2 ^ t) ^ 10 * (2 ^ u) ^ 7 * n : Nat) : ℝ) ^ p) *
                  (2 : ℝ) ^ (2 * p * m) * (2 : ℝ)⁻¹ ^ (q * m)
                  = ((2 : ℝ) ^ q * ((2 * m * (2 ^ t) ^ 10 * (2 ^ u) ^ 7 * n : Nat) : ℝ) ^ p) *
                      ((2 : ℝ) ^ (2 * p * m) * (2 : ℝ)⁻¹ ^ (q * m)) := by ring
              _ ≤ (2 : ℝ) ^ ((q - 2 * p) * m) * ((2 : ℝ) ^ (2 * p * m) * (2 : ℝ)⁻¹ ^ (q * m)) :=
                    mul_le_mul_of_nonneg_right hdom_real hnn
              _ = (2 : ℝ) ^ ((q - 2 * p) * m) * (2 : ℝ) ^ (2 * p * m) * (2 : ℝ)⁻¹ ^ (q * m) := by ring
      _ = (2 : ℝ) ^ (q * m) * ((2 : ℝ) ^ (q * m))⁻¹ := by
            rw [← pow_add, hsplit_exp, inv_pow]
      _ = 1 := mul_inv_cancel₀ h2qm_pos.ne'
  · intro C hC_wf hC_vc hC_sz
    have h1 := hmain.1 C hC_wf hC_vc hC_sz
    dsimp only [adv, δ] at h1 ⊢
    linarith

/-- **O'Donnell (2004) Headline Theorem Within `NP` (`od04_hardness_amp_within_np`):**
Instantiating `od04_hardness_amp_within_np_rate` at `(p, q) = (1, 3)` achieves explicit
**`(1/2 - 1 / N^{1/3})`-hardness** (`adv ^ 3 ≤ 1 / N`) within `NP` from any balanced
`(1 / 2^t)`-hard function `f ∈ NP`, with explicit polynomial block count `k` and explicit
`NP` verifier `V'`. -/
theorem od04_hardness_amp_within_np {n s t m u : Nat}
    (hn : 1 ≤ n) (hm : 1 ≤ m) (hu : 2 * m ≤ 2 ^ u)
    (hdom : 8 * (2 * m * (2 ^ t) ^ 10 * (2 ^ u) ^ 7 * n) ≤ 2 ^ m)
    {f : (Fin n → Bool) → Bool}
    (hbal : uniformExpect (boolToSignFun f) = 0)
    (V : NPVerifierSlice n f)
    {ε : ℚ} (hε0 : (0 : ℚ) < ε)
    (hhard : IsMildlyHardB2 f
      (majorityCircuitSizeBound (impagliazzoRounds ε (1 / ((2 ^ t : Nat) : ℚ))) s)
      (1 / ((2 ^ t : Nat) : ℚ)))
    (hε_small :
      let r := balancedTribesR (2 * m)
      let k := (r * (2 * m)) * 3 ^ (6 * t + 4 * u)
      (3 / 2 : ℝ) * (k : ℝ) * ((1 / ((2 ^ t : Nat) : ℚ) : ℚ) : ℝ) * (ε : ℝ) ≤
        (1 / 2 : ℝ) * (2 : ℝ)⁻¹ ^ m) :
    let r := balancedTribesR (2 * m)
    let k := (r * (2 * m)) * 3 ^ (6 * t + 4 * u)
    let g := tribesRecMaj3 r (2 * m) (6 * t + 4 * u)
    let adv : ℝ := (1 / 2) * Real.sqrt (5 * (2 : ℝ)⁻¹ ^ (2 * m)) +
      (3 / 2) * (k : ℝ) * ((1 / ((2 ^ t : Nat) : ℚ) : ℚ) : ℝ) * (ε : ℝ)
    (0 ≤ adv ∧ adv ^ 3 ≤ 1 / ((k * n : Nat) : ℝ)) ∧
    (∀ C : B2Circuit, C.WellFormed → C.varCount = k * n → C.size ≤ s →
      (countTuples k n (fun xs => decide (evalB2Vec C (concatVecs xs) = directProdComp g f xs)) : ℝ) ≤
        (1 / 2 + adv) * (((2 ^ n) ^ k : Nat) : ℝ)) ∧
    (∃ V' : NPVerifierSlice (k * n) (fun z => directProdComp g f (unconcatVecs z)),
      V'.wLen = k * V.wLen ∧
      V'.circuit.size ≤ k * (V.circuit.size + 1) +
        (tribesRecMaj3B2Circuit r (2 * m) (6 * t + 4 * u)).size) := by
  have hrate := od04_hardness_amp_within_np_rate (p := 1) (q := 3) hm (by decide)
    hu (by simpa using hdom) hbal V hε0 hhard hε_small
  refine ⟨⟨hrate.1.1, ?_⟩, hrate.2.1, hrate.2.2⟩
  have hkn_pos : (0 : ℝ) < (((balancedTribesR (2 * m) * (2 * m)) * 3 ^ (6 * t + 4 * u) * n : Nat) : ℝ) := by
    have hr1 : 1 ≤ balancedTribesR (2 * m) := (balancedTribesR_spec (by omega : 1 ≤ 2 * m)).1
    have h3pos : 1 ≤ 3 ^ (6 * t + 4 * u) := Nat.one_le_pow _ 3 (by decide)
    have hpos : 0 < (balancedTribesR (2 * m) * (2 * m)) * 3 ^ (6 * t + 4 * u) * n :=
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)) (by omega)
    exact_mod_cast hpos
  rw [le_div_iff₀ hkn_pos]
  simpa using hrate.1.2

end MainAmplificationTheorem

/-! ## Section 3: Monotone Noise-Stability Optimality and `PARITY` Separation Barrier -/

section MonotoneCombinerBarrier

/-- **Level-0 + Level-1 Spectral Floor (`monotone_noiseStab_ge_level1`):**
For every monotone Boolean function `g : (Fin k → Bool) → Bool` and every `ρ ≥ 0`,
`NoiseStab_ρ(g) ≥ ĝ(∅)^2 + ρ · ∑_{i : Fin k} Inf_i(g)^2`. -/
theorem monotone_noiseStab_ge_level1 {k : Nat} {g : (Fin k → Bool) → Bool}
    (hg : IsMonotoneBool g) {ρ : ℝ} (hρ0 : 0 ≤ ρ) :
    (fourierCoeff (boolToSignFun g) ∅) ^ 2 +
      ρ * ∑ i : Fin k, (influence (boolToSignFun g) i) ^ 2 ≤
      noiseStab ρ (boolToSignFun g) := by
  rw [noiseStab_eq_fourier]
  let level01 : Finset (Finset (Fin k)) :=
    Finset.univ.filter fun S : Finset (Fin k) => S.card ≤ 1
  have hsub :
      ∑ S ∈ level01, ρ ^ S.card * (fourierCoeff (boolToSignFun g) S) ^ 2 ≤
        ∑ S : Finset (Fin k), ρ ^ S.card * (fourierCoeff (boolToSignFun g) S) ^ 2 := by
    refine Finset.sum_le_univ_sum_of_nonneg fun S => by positivity
  have h01_eq :
      ∑ S ∈ level01, ρ ^ S.card * (fourierCoeff (boolToSignFun g) S) ^ 2 =
        (fourierCoeff (boolToSignFun g) ∅) ^ 2 +
          ρ * ∑ i : Fin k, (influence (boolToSignFun g) i) ^ 2 := by
    have hmem0 : (∅ : Finset (Fin k)) ∈ level01 := by simp [level01]
    rw [← Finset.add_sum_erase _ _ hmem0]
    simp only [Finset.card_empty, pow_zero, one_mul]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun (S : Finset (Fin k)) (hS : S ∈ level01.erase ∅) =>
      Classical.choose (Finset.card_eq_one.mp (by
        have h1 : S.card ≤ 1 := (Finset.mem_filter.mp (Finset.mem_erase.mp hS).2).2
        have hne : S ≠ ∅ := (Finset.mem_erase.mp hS).1
        have hpos : 1 ≤ S.card := Finset.one_le_card.mpr (Finset.nonempty_iff_ne_empty.mpr hne)
        exact Nat.le_antisymm h1 hpos))) ?_ ?_ ?_ ?_
    · intro S _; exact Finset.mem_univ _
    · intro S1 hS1 S2 hS2 heq
      have h1 := Classical.choose_spec (Finset.card_eq_one.mp (by
        have hle : S1.card ≤ 1 := (Finset.mem_filter.mp (Finset.mem_erase.mp hS1).2).2
        have hne : S1 ≠ ∅ := (Finset.mem_erase.mp hS1).1
        have hpos : 1 ≤ S1.card := Finset.one_le_card.mpr (Finset.nonempty_iff_ne_empty.mpr hne)
        exact Nat.le_antisymm hle hpos))
      have h2 := Classical.choose_spec (Finset.card_eq_one.mp (by
        have hle : S2.card ≤ 1 := (Finset.mem_filter.mp (Finset.mem_erase.mp hS2).2).2
        have hne : S2 ≠ ∅ := (Finset.mem_erase.mp hS2).1
        have hpos : 1 ≤ S2.card := Finset.one_le_card.mpr (Finset.nonempty_iff_ne_empty.mpr hne)
        exact Nat.le_antisymm hle hpos))
      rw [h1, h2, heq]
    · intro i _
      refine ⟨{i}, Finset.mem_erase.mpr ⟨Finset.singleton_ne_empty i,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩⟩, ?_⟩
      have hs := Classical.choose_spec (Finset.card_eq_one.mp (Finset.card_singleton i))
      exact Finset.singleton_injective hs.symm
    · intro S hS
      have hspec := Classical.choose_spec (Finset.card_eq_one.mp (by
        have hle : S.card ≤ 1 := (Finset.mem_filter.mp (Finset.mem_erase.mp hS).2).2
        have hne : S ≠ ∅ := (Finset.mem_erase.mp hS).1
        have hpos : 1 ≤ S.card := Finset.one_le_card.mpr (Finset.nonempty_iff_ne_empty.mpr hne)
        exact Nat.le_antisymm hle hpos))
      set i := Classical.choose (Finset.card_eq_one.mp (by
        have hle : S.card ≤ 1 := (Finset.mem_filter.mp (Finset.mem_erase.mp hS).2).2
        have hne : S ≠ ∅ := (Finset.mem_erase.mp hS).1
        have hpos : 1 ≤ S.card := Finset.one_le_card.mpr (Finset.nonempty_iff_ne_empty.mpr hne)
        exact Nat.le_antisymm hle hpos))
      have hSi : S = {i} := hspec
      rw [hSi, Finset.card_singleton, pow_one, monotone_fourierCoeff_singleton_eq_influence hg i]
  linarith

/-- **Cauchy–Schwarz + Poincaré Influence-Squared Lower Bound (`influence_sum_sq_ge`):**
For every Boolean function `g : (Fin k → Bool) → Bool` on `k ≥ 1` bits,
`(1 - ĝ(∅)^2)^2 / k ≤ ∑_{i : Fin k} Inf_i(g)^2`. -/
theorem influence_sum_sq_ge {k : Nat} (hk : 1 ≤ k) (g : (Fin k → Bool) → Bool) :
    (1 - (fourierCoeff (boolToSignFun g) ∅) ^ 2) ^ 2 / (k : ℝ) ≤
      ∑ i : Fin k, (influence (boolToSignFun g) i) ^ 2 := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hpoinc := poincare_signValued (boolToSignFun_isSignValued g)
  have hvar_nn : 0 ≤ 1 - (fourierCoeff (boolToSignFun g) ∅) ^ 2 := by
    have hparse := parseval_signValued (boolToSignFun_isSignValued g)
    have h0 : (fourierCoeff (boolToSignFun g) ∅) ^ 2 ≤
        ∑ S : Finset (Fin k), (fourierCoeff (boolToSignFun g) S) ^ 2 :=
      Finset.single_le_sum (fun S _ => sq_nonneg _) (Finset.mem_univ ∅)
    linarith
  have hsq_poinc : (1 - (fourierCoeff (boolToSignFun g) ∅) ^ 2) ^ 2 ≤
      (totalInfluence (boolToSignFun g)) ^ 2 :=
    pow_le_pow_left₀ hvar_nn hpoinc 2
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (s := (Finset.univ : Finset (Fin k)))
    (fun _ => (1 : ℝ)) (fun i => influence (boolToSignFun g) i)
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one] at hcs
  change (totalInfluence (boolToSignFun g)) ^ 2 ≤
    (k : ℝ) * ∑ i : Fin k, (influence (boolToSignFun g) i) ^ 2 at hcs
  rw [div_le_iff₀ hk_pos]
  linarith

/-- **O'Donnell (2004) Monotone Combiner Noise-Stability & Expected-Bias Barrier
(`od04_monotone_combiner_barrier`):**
For **EVERY** monotone combiner `g : (Fin k → Bool) → Bool` on `k ≥ 2` bits (balanced or not!)
and **EVERY** `δ ∈ [0, 1]`:
1. `(1 - δ) / k ≤ NoiseStab_{1 - δ}(g)`,
2. `(1 - δ) / k ≤ ExpBias_δ(g)`,
3. `√((1 - δ) / k) ≤ √(NoiseStab_{1 - δ}(g))` (showing the `O(polylog(k) / √k)` noise-stability
   bound of `Tribes ∘ RecMaj3` is tight up to polylogarithmic factors!). -/
theorem od04_monotone_combiner_barrier {k : Nat} (hk : 2 ≤ k)
    {g : (Fin k → Bool) → Bool} (hg : IsMonotoneBool g)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    (1 - δ) / (k : ℝ) ≤ noiseStab (1 - δ) (boolToSignFun g) ∧
    (1 - δ) / (k : ℝ) ≤ expBias δ (boolToSignFun g) ∧
    Real.sqrt ((1 - δ) / (k : ℝ)) ≤ Real.sqrt (noiseStab (1 - δ) (boolToSignFun g)) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hρ0 : 0 ≤ 1 - δ := by linarith
  have hρ1 : 1 - δ ≤ 1 := by linarith
  have hlvl := monotone_noiseStab_ge_level1 hg hρ0
  have hcs := influence_sum_sq_ge (by omega : 1 ≤ k) g
  set t : ℝ := (fourierCoeff (boolToSignFun g) ∅) ^ 2
  set c : ℝ := (1 - δ) / (k : ℝ)
  have ht0 : 0 ≤ t := sq_nonneg _
  have hc0 : 0 ≤ c := div_nonneg hρ0 (le_of_lt hk_pos)
  have hc_half : c ≤ 1 / 2 := by
    dsimp only [c]
    rw [div_le_div_iff₀ hk_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hcomb : t + c * (1 - t) ^ 2 ≤ noiseStab (1 - δ) (boolToSignFun g) := by
    have hmul := mul_le_mul_of_nonneg_left hcs hρ0
    have hrew : (1 - δ) * ((1 - t) ^ 2 / (k : ℝ)) = c * (1 - t) ^ 2 := by dsimp only [c]; ring
    linarith
  have hmin : c ≤ t + c * (1 - t) ^ 2 := by
    have hid : t + c * (1 - t) ^ 2 - c = t * (1 - 2 * c + c * t) := by ring
    have hfac : 0 ≤ 1 - 2 * c + c * t := by nlinarith
    have hmul : 0 ≤ t * (1 - 2 * c + c * t) := mul_nonneg ht0 hfac
    linarith
  have hns : (1 - δ) / (k : ℝ) ≤ noiseStab (1 - δ) (boolToSignFun g) := le_trans hmin hcomb
  have heb : (1 - δ) / (k : ℝ) ≤ expBias δ (boolToSignFun g) :=
    le_trans hns (noiseStab_le_expBias hδ0 hδ1 (boolToSignFun_isSignValued g))
  exact ⟨hns, heb, Real.sqrt_le_sqrt hns⟩

/-- **Balanced Monotone Combiner Barrier for all `k ≥ 1` (`od04_balanced_monotone_barrier`):**
When `g` is balanced (`ĝ(∅) = 0`), the polynomial floor `(1 - δ) / k ≤ NoiseStab_{1 - δ}(g) ≤ ExpBias_δ(g)`
holds for every `k ≥ 1` (including `k = 1`). -/
theorem od04_balanced_monotone_barrier {k : Nat} (hk : 1 ≤ k)
    {g : (Fin k → Bool) → Bool} (hg : IsMonotoneBool g)
    (hbal : uniformExpect (boolToSignFun g) = 0)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    (1 - δ) / (k : ℝ) ≤ noiseStab (1 - δ) (boolToSignFun g) ∧
    (1 - δ) / (k : ℝ) ≤ expBias δ (boolToSignFun g) := by
  have hρ0 : 0 ≤ 1 - δ := by linarith
  have hlvl := monotone_noiseStab_ge_level1 hg hρ0
  have hcs := influence_sum_sq_ge hk g
  have h0 : fourierCoeff (boolToSignFun g) ∅ = 0 := by
    rw [fourierCoeff_empty]; exact hbal
  rw [h0] at hlvl hcs
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add, sub_zero,
    one_pow] at hlvl hcs
  have hmul := mul_le_mul_of_nonneg_left hcs hρ0
  have hns : (1 - δ) / (k : ℝ) ≤ noiseStab (1 - δ) (boolToSignFun g) := by
    have hrew : (1 - δ) * (1 / (k : ℝ)) = (1 - δ) / (k : ℝ) := by ring
    linarith
  exact ⟨hns, le_trans hns (noiseStab_le_expBias hδ0 hδ1 (boolToSignFun_isSignValued g))⟩

/-- **Strict Exponential-vs-Polynomial Separation Between `PARITY_k` and Every Monotone Combiner
(`monotone_vs_parity_expBias_separation`):**
At `δ = 1 / 2` and every `k ≥ 4`, `PARITY_k` achieves exponentially smaller restriction bias
and noise stability than ANY monotone combiner `g : (Fin k → Bool) → Bool`:
`ExpBias_{1/2}(PARITY_k) = (1/2)^k < 1 / (2k) ≤ NoiseStab_{1/2}(g) ≤ ExpBias_{1/2}(g)`. -/
theorem monotone_vs_parity_expBias_separation {k : Nat} (hk : 4 ≤ k)
    {g : (Fin k → Bool) → Bool} (hg : IsMonotoneBool g) :
    expBias (1 / 2) (boolToSignFun (parityBool k)) <
      noiseStab (1 / 2) (boolToSignFun g) ∧
    expBias (1 / 2) (boolToSignFun (parityBool k)) <
      expBias (1 / 2) (boolToSignFun g) := by
  have h2k_lt : 2 * k < 2 ^ k := by
    have hgen : ∀ n : Nat, 4 ≤ n → 2 * n < 2 ^ n := by
      intro n hn
      induction n, hn using Nat.le_induction with
      | base => decide
      | succ m hm ih =>
          rw [pow_succ]
          have hstep : 2 * (m + 1) ≤ 2 * (2 * m) := by omega
          calc 2 * (m + 1) ≤ 2 * (2 * m) := hstep
            _ < 2 * 2 ^ m := Nat.mul_lt_mul_of_pos_left ih (by decide)
            _ = 2 ^ m * 2 := Nat.mul_comm 2 (2 ^ m)
    exact hgen k hk
  have hpar : expBias (1 / 2) (boolToSignFun (parityBool k)) = (1 / 2 : ℝ) ^ k := by
    rw [parity_expBias]; norm_num
  have hbar := od04_monotone_combiner_barrier (by omega : 2 ≤ k) hg (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) ≤ 1)
  have hstrict : (1 / 2 : ℝ) ^ k < (1 - 1 / 2) / (k : ℝ) := by
    have hcast : ((2 * k : Nat) : ℝ) < ((2 ^ k : Nat) : ℝ) := by exact_mod_cast h2k_lt
    push_cast at hcast
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
    have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    have hlhs : (1 / 2 : ℝ) ^ k = ((2 : ℝ) ^ k)⁻¹ := by rw [one_div, inv_pow]
    have hrhs : (1 - 1 / 2 : ℝ) / (k : ℝ) = (2 * (k : ℝ))⁻¹ := by
      field_simp [hk_pos.ne']; ring
    rw [hlhs, hrhs]
    exact (inv_lt_inv₀ h2k_pos (by positivity)).mpr hcast
  have h1m : (1 - 1 / 2 : ℝ) = 1 / 2 := by norm_num
  rw [h1m] at hbar
  rw [hpar]
  exact ⟨lt_of_lt_of_le (by linarith) hbar.1, lt_of_lt_of_le (by linarith) hbar.2.1⟩

end MonotoneCombinerBarrier

end PNP.OD04MonotoneNPAmplificationTheorem
