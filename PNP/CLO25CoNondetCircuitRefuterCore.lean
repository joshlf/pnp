/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.AvoidAndIntuitionisticBounds
import PNP.IS12PolyTimeWitnessing
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Bits

/-!
# Co-Nondeterministic Circuit Refuters (`coNSIZE`) and `IS¹₂` Witnessing Core (CLO '25)

This module formalizes the co-nondeterministic circuit (`CoCircuit` / `coNSIZE[s(n)]`) and
uniform refuter foundations of Chen, Li, and Oliveira, *On the Unprovability of Circuit Size
Bounds in Intuitionistic `S¹₂`*, *Logical Methods in Computer Science* **21**(3:26) (2025),
`doi:10.46298/lmcs-21(3:26)2025`, and connects them directly to live
`PNP.AvoidAndIntuitionisticBounds` (`OracleCircuit` refuters) and `PNP.IS12PolyTimeWitnessing`
(Buss's `IS¹₂` feasible realizability and `PV₁`/`FP` witnessing).

## Main Components

1. **De Morgan Circuits & `CoCircuit n` (`coNSIZE[s(n)]`):**
   Defines fan-in-at-most-2 De Morgan circuits (`DMGate`: `not`, `and`, `or`; `DMCircuit`),
   co-nondeterministic circuits `CoCircuit n` with total node size `n + D.witnesses + D.gates.length`
   (matching Arora–Barak §6.1 and `UniformRefutersWanted.lean`), computable choice-free universal
   evaluation `CoCircuit.eval`, exact universal/existential characterizations
   (`CoCircuit.eval_eq_true_iff`, `CoCircuit.eval_eq_false_iff`, `CoCircuit.eval_iff_fin`),
   `InDetSIZE ⊆ InCoNSIZE`, and `InNSIZE` / `InCoNSIZE` complementation duality.
2. **Prefix-Free Binary Codec (`CoCircuit.encode` / `decodeCoCircuit`):**
   Self-delimiting doubled-bit binary encoding for `(1ⁿ, D)` with lossless roundtrip
   (`decodeCoCircuit_encode`) and explicit polynomial encoding-length upper bound
   (`CoCircuit.encode_length_le`).
3. **`BinaryMachine` / `InNP` Verifier-to-`CoCircuit` Compiler (`npVerifierToCoCircuit`):**
   Compiles any `SATCertificate.BGate` DAG (`SATCertificate.tableauDAG p x w T`) into a pure
   De Morgan `CoCircuit m` ignoring its `m` primary inputs and evaluating `!(L' x)` identically
   on every `y` (`npVerifierToCoCircuit_eval_eq_not_lang`), with explicit cubic size bound
   (`npVerifierToCoCircuit_size_le`), plus deterministic `BinaryMachine` compilation
   (`detProgramToCoCircuit`).
4. **Multi-Tape Deterministic Refuters & Live Deductions:**
   Defines concrete finite-state `k`-tape Turing machines (`MultiTapeTM`, `MultiTapeDTIME`),
   uniform `2^{O(n)}` `CoCircuit` refuters (`HasExpCoCircuitRefuter`), strict embedding of
   live `OracleCircuit.Circuit` into `CoCircuit` (`oracleCircuitToCoCircuit`), and direct
   extraction of `PV₁` / `BMPolyTimeFn` refuters from `IS12PolyTimeWitnessing.IS12Gen`
   derivations (`is12_derivation_extracts_pv1_refuter`).

## Scope Notes

- All circuit evaluations and encodings are concrete and computable.
- No unconditional separation of `P` from `NP` or `NP` from `coNSIZE` is claimed.
-/

set_option autoImplicit false

namespace PNP.CLO25CoNondetCircuitRefuterCore

open PNP.OracleCircuit
open PNP.ConstructiveKarpLipton
open PNP.SATCertificate
open PNP.AvoidAndIntuitionisticBounds
open PNP.IS12PolyTimeWitnessing
open PNP.PV1BoundedArithmetic
open PNP.BussS12Witnessing
open PNP.IntuitionisticS12Core
open PNP.HeytingFPBinaryBridge
open PNP.HeytingRefutationLattice
open PNP.WindowCollapseAndMetaComplexity

/-- Binary word type `List Bool` shared with `OracleCircuit` and `SATCertificate`. -/
abbrev Word := List Bool

/-! ## Section 1: De Morgan Basis & Co-Nondeterministic Circuits (`CoCircuit`) -/

/-- The standard De Morgan basis of fan-in at most two: unary NOT and binary AND, OR. -/
inductive DMGate : Type
  | not
  | and
  | or
  deriving DecidableEq, Repr

/-- Arity of each gate in the De Morgan basis (`1` for `not`, `2` for `and`/`or`). -/
def DMGate.arity : DMGate → Nat
  | .not => 1
  | .and => 2
  | .or => 2

/-- A single topologically ordered De Morgan gate referencing earlier wire indices. -/
inductive DMOp : Type
  | not (u : Nat)
  | and (u v : Nat)
  | or (u v : Nat)
  deriving DecidableEq, Repr

/-- Check that all wire indices referenced by a De Morgan gate lie strictly below `bound`. -/
def DMOp.valid (bound : Nat) : DMOp → Bool
  | .not u => decide (u < bound)
  | .and u v => decide (u < bound ∧ v < bound)
  | .or u v => decide (u < bound ∧ v < bound)

/-- A single-output circuit over the De Morgan basis `{not, and, or}`. -/
structure DMCircuit : Type where
  -- Number of input wires (primary plus witness inputs).
  inputs : Nat
  -- Topologically ordered internal De Morgan gates.
  gates : List DMOp
  -- Index of the designated output wire (`< inputs + gates.length`).
  output : Nat
  deriving DecidableEq, Repr

/-- Topological well-formedness of a `DMCircuit`: every gate `j` reads strictly earlier wires
(`< inputs + j`) and `output` lies within `inputs + gates.length`. -/
def DMCircuit.WellFormed (C : DMCircuit) : Prop :=
  C.output < C.inputs + C.gates.length ∧
    ∀ (j : Nat) (hj : j < C.gates.length), (C.gates[j]).valid (C.inputs + j) = true

/-- Pad or truncate a binary word to exact length `n` using trailing `false` bits. -/
def padWord (n : Nat) (w : Word) : Word :=
  w.take n ++ List.replicate (n - w.length) false

/-- `padWord n w` always has exact length `n`. -/
@[simp] theorem padWord_length (n : Nat) (w : Word) : (padWord n w).length = n := by
  simp only [padWord, List.length_append, List.length_take, List.length_replicate]
  omega

/-- On words already of length `n`, `padWord n w` is the identity. -/
@[simp] theorem padWord_of_length {n : Nat} {w : Word} (hw : w.length = n) :
    padWord n w = w := by
  simp [padWord, hw]

/-- `padWord n w` agrees at index `i < n` with `w.getD i false`. -/
theorem padWord_getD {n i : Nat} (hi : i < n) (w : Word) :
    (padWord n w).getD i false = w.getD i false := by
  unfold padWord
  by_cases hlt : i < w.length
  · have htake : i < (w.take n).length := by simp [List.length_take]; omega
    simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left htake,
      List.getElem?_take_of_lt hi, List.getElem?_eq_getElem hlt]
  · have hge : (w.take n).length ≤ i := by simp [List.length_take]; omega
    have hsub : i - (w.take n).length < n - w.length := by simp [List.length_take]; omega
    simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right hge,
      List.getElem?_replicate, hsub, ↓reduceIte,
      List.getElem?_eq_none (Nat.le_of_not_lt hlt), Option.getD_some, Option.getD_none]

/-- Evaluate a single De Morgan gate given the current wire-value table `vals`. -/
def evalDMOp (vals : Word) : DMOp → Bool
  | .not u => !(vals.getD u false)
  | .and u v => vals.getD u false && vals.getD v false
  | .or u v => vals.getD u false || vals.getD v false

/-- Evaluate a list of De Morgan gates sequentially, appending each output bit to `vals`. -/
def evalDMGates : List DMOp → Word → Word
  | [], vals => vals
  | g :: gs, vals => evalDMGates gs (vals ++ [evalDMOp vals g])

/-- `evalDMGates` distributes over list concatenation. -/
theorem evalDMGates_append (gs₁ gs₂ : List DMOp) (vals : Word) :
    evalDMGates (gs₁ ++ gs₂) vals = evalDMGates gs₂ (evalDMGates gs₁ vals) := by
  induction gs₁ generalizing vals with
  | nil => rfl
  | cons g gs ih => simp only [List.cons_append, evalDMGates, ih]

/-- Length of the wire table after evaluating `gs` starting from `vals`. -/
@[simp] theorem evalDMGates_length (gs : List DMOp) (vals : Word) :
    (evalDMGates gs vals).length = vals.length + gs.length := by
  induction gs generalizing vals with
  | nil => simp [evalDMGates]
  | cons g gs ih =>
      simp only [evalDMGates, ih, List.length_append, List.length_cons, List.length_nil]
      omega

/-- Prefix preservation: evaluating additional gates never mutates earlier wire values. -/
theorem evalDMGates_getD_prefix (gs : List DMOp) (vals : Word) {i : Nat} (hi : i < vals.length) :
    (evalDMGates gs vals).getD i false = vals.getD i false := by
  induction gs generalizing vals with
  | nil => rfl
  | cons g gs ih =>
      have hi' : i < (vals ++ [evalDMOp vals g]).length := by simp; omega
      rw [evalDMGates, ih (vals ++ [evalDMOp vals g]) hi']
      simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

/-- Evaluating a single gate appends its Boolean value at index `vals.length`. -/
@[simp] theorem evalDMGates_singleton_last (g : DMOp) (vals : Word) :
    (evalDMGates [g] vals).getD vals.length false = evalDMOp vals g := by
  simp [evalDMGates, List.getD_eq_getElem?_getD]

/-- Evaluate a `DMCircuit` on input word `x` (padded/truncated to `C.inputs`). -/
def DMCircuit.eval (C : DMCircuit) (x : Word) : Bool :=
  (evalDMGates C.gates (padWord C.inputs x)).getD C.output false

/-- A co-nondeterministic circuit `D` on `n` primary inputs (`coNSIZE`): `D` takes `n` ordinary
input bits followed by `D.witnesses` universally quantified witness bits. -/
structure CoCircuit (n : Nat) : Type where
  -- Number of universally quantified co-nondeterministic witness bits.
  witnesses : Nat
  -- Underlying De Morgan circuit on `n + witnesses` input wires.
  circuit : DMCircuit
  -- Topological well-formedness of the underlying De Morgan circuit.
  wf : circuit.WellFormed
  -- Input-wire arity matches primary inputs plus witness inputs.
  inputs_eq : circuit.inputs = n + witnesses
  deriving DecidableEq, Repr

/-- Total node count of a `CoCircuit` (Arora–Barak §6.1): primary inputs plus witness inputs
plus internal gates. -/
def CoCircuit.size {n : Nat} (D : CoCircuit n) : Nat :=
  n + D.witnesses + D.circuit.gates.length

/-- Computable, choice-free evaluation of a co-nondeterministic circuit `D` on input `w`:
accepts (`true`) iff every `D.witnesses`-bit witness string `z` makes `D.circuit` output `true`. -/
def CoCircuit.eval {n : Nat} (D : CoCircuit n) (w : Word) : Bool :=
  (wordsOfLen D.witnesses).all fun z => D.circuit.eval (padWord n w ++ z)

/-- Exact universal characterization of `CoCircuit.eval D w = true`. -/
theorem CoCircuit.eval_eq_true_iff {n : Nat} (D : CoCircuit n) (w : Word) :
    D.eval w = true ↔
      ∀ z : Word, z.length = D.witnesses → D.circuit.eval (padWord n w ++ z) = true := by
  simp only [CoCircuit.eval, List.all_eq_true]
  constructor
  · intro h z hz
    exact h z ((mem_wordsOfLen_iff D.witnesses z).mpr hz)
  · intro h z hz
    exact h z ((mem_wordsOfLen_iff D.witnesses z).mp hz)

/-- Exact existential characterization of `CoCircuit.eval D w = false`. -/
theorem CoCircuit.eval_eq_false_iff {n : Nat} (D : CoCircuit n) (w : Word) :
    D.eval w = false ↔
      ∃ z : Word, z.length = D.witnesses ∧ D.circuit.eval (padWord n w ++ z) = false := by
  constructor
  · intro hf
    by_contra hno
    have hall : ∀ z : Word, z.length = D.witnesses →
        D.circuit.eval (padWord n w ++ z) = true := by
      intro z hz
      cases hev : D.circuit.eval (padWord n w ++ z)
      · exact (hno ⟨z, hz, hev⟩).elim
      · rfl
    have ht := (CoCircuit.eval_eq_true_iff D w).mpr hall
    rw [ht] at hf
    exact Bool.noConfusion hf
  · rintro ⟨z, hz, hev⟩
    cases h : D.eval w
    · rfl
    · have ht := (CoCircuit.eval_eq_true_iff D w).mp h z hz
      rw [ht] at hev
      exact Bool.noConfusion hev

/-- Equivalence of `CoCircuit.eval` with `Fin`-indexed witness quantification (matching the
specification in `UniformRefutersWanted.lean`). -/
theorem CoCircuit.eval_iff_fin {n : Nat} (D : CoCircuit n) (w : Word) :
    D.eval w = true ↔
      ∀ z : Fin D.witnesses → Bool, D.circuit.eval (padWord n w ++ List.ofFn z) = true := by
  rw [CoCircuit.eval_eq_true_iff]
  constructor
  · intro h z
    exact h (List.ofFn z) (List.length_ofFn)
  · intro h z hz
    have hfn : List.ofFn (fun i : Fin D.witnesses => z.getD i.val false) = z := by
      apply List.ext_getElem
      · simp [hz]
      · intro i hi _
        have hi' : i < z.length := by simpa [hz] using hi
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi']
    rw [← hfn]
    exact h _

/-- Language `L` belongs to `coNSIZE[s(n)]` (integer size bound `s : Nat → Nat`, eventually
from threshold `n₀`). -/
def InCoNSIZE (s : Nat → Nat) (L : Word → Bool) : Prop :=
  ∃ n₀ : Nat, ∀ n : Nat, n₀ ≤ n →
    ∃ D : CoCircuit n, D.size ≤ s n ∧ ∀ w : Word, w.length = n → D.eval w = L w

/-- Language `L` belongs to `coNSIZE[s(n)]` with real-valued size bound `s : Nat → ℝ`. -/
def InCoNSIZEReal (s : Nat → ℝ) (L : Word → Bool) : Prop :=
  ∃ n₀ : Nat, ∀ n : Nat, n₀ ≤ n →
    ∃ D : CoCircuit n, (D.size : ℝ) ≤ s n ∧ ∀ w : Word, w.length = n → D.eval w = L w

/-- Language `L` belongs to deterministic De Morgan `SIZE[s(n)]` (`witnesses = 0`). -/
def InDetSIZE (s : Nat → Nat) (L : Word → Bool) : Prop :=
  ∃ n₀ : Nat, ∀ n : Nat, n₀ ≤ n →
    ∃ D : CoCircuit n, D.witnesses = 0 ∧ D.size ≤ s n ∧
      ∀ w : Word, w.length = n → D.eval w = L w

/-- Language `L` belongs to nondeterministic `NSIZE[s(n)]` (existential witness circuits). -/
def InNSIZE (s : Nat → Nat) (L : Word → Bool) : Prop :=
  ∃ n₀ : Nat, ∀ n : Nat, n₀ ≤ n →
    ∃ D : CoCircuit n, D.size ≤ s n ∧
      ∀ w : Word, w.length = n →
        (L w = true ↔ ∃ z : Word, z.length = D.witnesses ∧
          D.circuit.eval (padWord n w ++ z) = true)

/-- Every deterministic De Morgan circuit family is a `0`-witness `coNSIZE` circuit family. -/
theorem inDetSIZE_implies_inCoNSIZE {s : Nat → Nat} {L : Word → Bool}
    (h : InDetSIZE s L) : InCoNSIZE s L := by
  rcases h with ⟨n₀, hn⟩
  refine ⟨n₀, fun n hle => ?_⟩
  obtain ⟨D, _, hsz, hev⟩ := hn n hle
  exact ⟨D, hsz, hev⟩

/-- Append a single `.not` gate negating the output wire of a `CoCircuit`. -/
def CoCircuit.negateOutput {n : Nat} (D : CoCircuit n) : CoCircuit n where
  witnesses := D.witnesses
  circuit := {
    inputs := D.circuit.inputs
    gates := D.circuit.gates ++ [.not D.circuit.output]
    output := D.circuit.inputs + D.circuit.gates.length
  }
  wf := by
    refine ⟨by simp, fun j hj => ?_⟩
    simp only [List.length_append, List.length_singleton] at hj
    by_cases hlt : j < D.circuit.gates.length
    · rw [List.getElem_append_left hlt]
      exact D.wf.2 j hlt
    · have hjeq : j = D.circuit.gates.length := by omega
      subst hjeq
      rw [List.getElem_append_right (Nat.le_refl _)]
      simp only [Nat.sub_self, List.getElem_singleton, DMOp.valid, decide_eq_true_eq]
      exact D.wf.1
  inputs_eq := D.inputs_eq

/-- Negating the output wire increases `CoCircuit.size` by exactly `1`. -/
@[simp] theorem CoCircuit.negateOutput_size {n : Nat} (D : CoCircuit n) :
    D.negateOutput.size = D.size + 1 := by
  simp only [CoCircuit.size, CoCircuit.negateOutput, List.length_append, List.length_singleton]
  omega

/-- Underlying circuit evaluation of `D.negateOutput` negates `D.circuit.eval`. -/
@[simp] theorem CoCircuit.negateOutput_circuit_eval {n : Nat} (D : CoCircuit n) (x : Word) :
    D.negateOutput.circuit.eval x = !(D.circuit.eval x) := by
  simp only [DMCircuit.eval, CoCircuit.negateOutput, evalDMGates_append]
  have hlen : (evalDMGates D.circuit.gates (padWord D.circuit.inputs x)).length =
      D.circuit.inputs + D.circuit.gates.length := by
    rw [evalDMGates_length, padWord_length]
  rw [← hlen, evalDMGates_singleton_last]
  rfl

/-- Complementation duality: `L ∈ NSIZE[s(n)]` implies `¬L ∈ coNSIZE[s(n) + 1]`. -/
theorem inNSIZE_implies_inCoNSIZE_not {s : Nat → Nat} {L : Word → Bool}
    (h : InNSIZE s L) : InCoNSIZE (fun n => s n + 1) (fun w => !L w) := by
  rcases h with ⟨n₀, hn⟩
  refine ⟨n₀, fun n hle => ?_⟩
  obtain ⟨D, hsz, hev⟩ := hn n hle
  refine ⟨D.negateOutput, by rw [CoCircuit.negateOutput_size]; exact Nat.add_le_add_right hsz 1,
    fun w hw => ?_⟩
  apply Bool.eq_iff_iff.mpr
  rw [CoCircuit.eval_eq_true_iff]
  have hL := hev w hw
  have hwit : D.negateOutput.witnesses = D.witnesses := rfl
  rw [hwit]
  constructor
  · intro hall
    cases hLw : L w
    · simp [hLw]
    · obtain ⟨z, hz, hcz⟩ := hL.mp hLw
      have hbad := hall z hz
      rw [CoCircuit.negateOutput_circuit_eval, hcz] at hbad
      exact Bool.noConfusion hbad
  · intro hnot z hz
    have hLf : L w = false := by cases hLw : L w <;> simp [hLw] at hnot ⊢
    rw [CoCircuit.negateOutput_circuit_eval]
    cases hcz : D.circuit.eval (padWord n w ++ z)
    · rfl
    · have hLt := hL.mpr ⟨z, hz, hcz⟩
      rw [hLf] at hLt
      exact Bool.noConfusion hLt

/-! ## Section 2: Prefix-Free Binary Codec (`CoCircuit.encode` & `decodeCoCircuit`) -/

/-- Self-delimiting doubled-bit encoding of a binary list: `false ↦ [false, true]`,
`true ↦ [true, true]`, terminated by `[false, false]`. -/
def delimit : Word → Word
  | [] => [false, false]
  | b :: bs => b :: true :: delimit bs

/-- Length of `delimit bs` is exactly `2 * bs.length + 2`. -/
@[simp] theorem delimit_length (bs : Word) : (delimit bs).length = 2 * bs.length + 2 := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp only [delimit, List.length_cons, ih]; omega

/-- Parse a leading `delimit`-encoded bitstring, returning the decoded bits and remaining suffix. -/
def undelimit : Word → Option (Word × Word)
  | false :: false :: rest => some ([], rest)
  | b :: true :: rest =>
      (undelimit rest).map (fun p => (b :: p.1, p.2))
  | _ => none

/-- Exact prefix-free roundtrip law for `undelimit (delimit bs ++ rest)`. -/
@[simp] theorem undelimit_delimit_append (bs rest : Word) :
    undelimit (delimit bs ++ rest) = some (bs, rest) := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
      simp only [delimit, List.cons_append, undelimit, ih, Option.map_some]

/-- Convert a little-endian bit list (as produced by `Nat.bits`) back to a natural number. -/
def ofBitsList : Word → Nat
  | [] => 0
  | b :: bs => Nat.bit b (ofBitsList bs)

/-- Exact inverse law: `ofBitsList m.bits = m`. -/
@[simp] theorem ofBitsList_bits (m : Nat) : ofBitsList m.bits = m := by
  induction m using Nat.binaryRec with
  | zero => rfl
  | bit b n ih =>
      cases b with
      | false =>
          cases n with
          | zero => rfl
          | succ k =>
              rw [Nat.bits_append_bit _ _ (fun h => by cases h)]
              simp [ofBitsList, ih]
      | true =>
          rw [Nat.bits_append_bit _ _ (fun _ => rfl)]
          simp [ofBitsList, ih]

/-- Self-delimiting binary encoding of a natural number via `Nat.bits`. -/
def encodeNat (m : Nat) : Word :=
  delimit m.bits

/-- Parse a leading `encodeNat`-encoded natural number and unconsumed suffix. -/
def decodeNat (xs : Word) : Option (Nat × Word) :=
  (undelimit xs).map (fun p => (ofBitsList p.1, p.2))

/-- Exact prefix-free roundtrip law for `decodeNat (encodeNat m ++ rest)`. -/
@[simp] theorem decodeNat_encodeNat_append (m : Nat) (rest : Word) :
    decodeNat (encodeNat m ++ rest) = some (m, rest) := by
  simp only [decodeNat, encodeNat, undelimit_delimit_append, Option.map_some, ofBitsList_bits]

/-- Length of `Nat.bits m` is at most `m` (in fact `O(log₂(m + 1))`). -/
theorem nat_bits_length_le (m : Nat) : m.bits.length ≤ m := by
  induction m using Nat.binaryRec with
  | zero => simp
  | bit b n ih =>
      cases b with
      | false =>
          cases n with
          | zero => simp
          | succ k =>
              rw [Nat.bits_append_bit _ _ (fun h => by cases h)]
              simp only [List.length_cons, Nat.bit_false]
              omega
      | true =>
          rw [Nat.bits_append_bit _ _ (fun _ => rfl)]
          simp only [List.length_cons, Nat.bit_true]
          omega

/-- Length of `encodeNat m` is bounded by `2 * m + 2`. -/
theorem encodeNat_length_le (m : Nat) : (encodeNat m).length ≤ 2 * m + 2 := by
  simp only [encodeNat, delimit_length]
  have h := nat_bits_length_le m
  omega

/-- Encode a De Morgan gate `DMOp` with a 2-bit tag followed by delimited wire indices. -/
def encodeDMOp : DMOp → Word
  | .not u => [false, false] ++ encodeNat u
  | .and u v => [false, true] ++ encodeNat u ++ encodeNat v
  | .or u v => [true, false] ++ encodeNat u ++ encodeNat v

/-- Parse a single leading `DMOp` from a binary word. -/
def decodeDMOp : Word → Option (DMOp × Word)
  | false :: false :: rest =>
      (decodeNat rest).map (fun p => (.not p.1, p.2))
  | false :: true :: rest => do
      let (u, r1) ← decodeNat rest
      let (v, r2) ← decodeNat r1
      pure (.and u v, r2)
  | true :: false :: rest => do
      let (u, r1) ← decodeNat rest
      let (v, r2) ← decodeNat r1
      pure (.or u v, r2)
  | _ => none

/-- Exact roundtrip law for `decodeDMOp (encodeDMOp g ++ rest)`. -/
@[simp] theorem decodeDMOp_encodeDMOp_append (g : DMOp) (rest : Word) :
    decodeDMOp (encodeDMOp g ++ rest) = some (g, rest) := by
  cases g with
  | not u => simp [encodeDMOp, decodeDMOp]
  | and u v => simp [encodeDMOp, decodeDMOp, List.append_assoc]
  | or u v => simp [encodeDMOp, decodeDMOp, List.append_assoc]

/-- Encode a list of `DMOp` gates by flat-mapping `encodeDMOp`. -/
def encodeDMGates (gs : List DMOp) : Word :=
  gs.flatMap encodeDMOp

/-- Parse exactly `k` consecutive `DMOp` gates from a binary word. -/
def decodeDMGates : Nat → Word → Option (List DMOp × Word)
  | 0, xs => some ([], xs)
  | k + 1, xs => do
      let (g, r1) ← decodeDMOp xs
      let (gs, r2) ← decodeDMGates k r1
      pure (g :: gs, r2)

/-- Exact roundtrip law for `decodeDMGates gs.length (encodeDMGates gs ++ rest)`. -/
@[simp] theorem decodeDMGates_encodeDMGates_append (gs : List DMOp) (rest : Word) :
    decodeDMGates gs.length (encodeDMGates gs ++ rest) = some (gs, rest) := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
      simp only [encodeDMGates, List.flatMap_cons, List.append_assoc, List.length_cons,
        decodeDMGates, decodeDMOp_encodeDMOp_append]
      change (decodeDMGates gs.length (encodeDMGates gs ++ rest)).bind
        (fun p => some (g :: p.1, p.2)) = some (g :: gs, rest)
      rw [ih]
      rfl

/-- Canonical binary encoding of `(1ⁿ, D)` matching `UniformRefutersWanted.lean`:
unary input length `1ⁿ 0`, delimited binary witness and gate counts, topologically ordered gates,
and delimited binary output wire index. -/
def CoCircuit.encode {n : Nat} (D : CoCircuit n) : Word :=
  List.replicate n true ++ [false] ++ encodeNat D.witnesses ++
    encodeNat D.circuit.gates.length ++ encodeDMGates D.circuit.gates ++
    encodeNat D.circuit.output

/-- Check topological well-formedness of a `DMCircuit` computably. -/
def DMCircuit.checkWF (C : DMCircuit) : Bool :=
  decide (C.output < C.inputs + C.gates.length) &&
    (List.range C.gates.length).all fun j =>
      match C.gates[j]? with
      | some g => g.valid (C.inputs + j)
      | none => false

/-- Soundness and completeness of `DMCircuit.checkWF`. -/
theorem DMCircuit.checkWF_eq_true_iff (C : DMCircuit) :
    C.checkWF = true ↔ C.WellFormed := by
  simp only [DMCircuit.checkWF, DMCircuit.WellFormed, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true, List.mem_range]
  constructor
  · rintro ⟨hout, hgs⟩
    refine ⟨hout, fun j hj => ?_⟩
    have h := hgs j hj
    rwa [List.getElem?_eq_getElem hj] at h
  · rintro ⟨hout, hgs⟩
    refine ⟨hout, fun j hj => ?_⟩
    rw [List.getElem?_eq_getElem hj]
    exact hgs j hj

/-- Parse a canonical `(1ⁿ, D)` encoding back into `Σ n, CoCircuit n`. -/
def decodeCoCircuit (xs : Word) : Option (Σ n : Nat, CoCircuit n) := do
  let (n, r1) ← OracleCircuit.parseUnary xs
  let (w, r2) ← decodeNat r1
  let (gLen, r3) ← decodeNat r2
  let (gs, r4) ← decodeDMGates gLen r3
  let (out, r5) ← decodeNat r4
  if r5.isEmpty then
    let C : DMCircuit := ⟨n + w, gs, out⟩
    if hwf : C.checkWF = true then
      some ⟨n, ⟨w, C, (DMCircuit.checkWF_eq_true_iff C).mp hwf, rfl⟩⟩
    else none
  else none

/-- Exact lossless roundtrip law: `decodeCoCircuit D.encode = some ⟨n, D⟩`. -/
theorem decodeCoCircuit_encode {n : Nat} (D : CoCircuit n) :
    decodeCoCircuit D.encode = some ⟨n, D⟩ := by
  unfold CoCircuit.encode decodeCoCircuit
  have h1 : List.replicate n true ++ [false] ++ encodeNat D.witnesses ++
      encodeNat D.circuit.gates.length ++ encodeDMGates D.circuit.gates ++
      encodeNat D.circuit.output =
      OracleCircuit.unary n ++ (encodeNat D.witnesses ++
        (encodeNat D.circuit.gates.length ++ (encodeDMGates D.circuit.gates ++
          (encodeNat D.circuit.output ++ [])))) := by
    simp [OracleCircuit.unary, List.append_assoc]
  rw [h1, OracleCircuit.parseUnary_append]
  have hstep :
      (Option.bind (some (n, encodeNat D.witnesses ++
        (encodeNat D.circuit.gates.length ++ (encodeDMGates D.circuit.gates ++
          (encodeNat D.circuit.output ++ []))))) fun x =>
        Option.bind (decodeNat x.2) fun y =>
          Option.bind (decodeNat y.2) fun z =>
            Option.bind (decodeDMGates z.1 z.2) fun u =>
              Option.bind (decodeNat u.2) fun v =>
                if v.2.isEmpty then
                  let C : DMCircuit := ⟨x.1 + y.1, u.1, v.1⟩
                  if hwf : C.checkWF = true then
                    some (⟨x.1, ⟨y.1, C, (DMCircuit.checkWF_eq_true_iff C).mp hwf, rfl⟩⟩ :
                      Σ m : Nat, CoCircuit m)
                  else none
                else none) =
      (let C : DMCircuit := ⟨n + D.witnesses, D.circuit.gates, D.circuit.output⟩
       if hwf : C.checkWF = true then
         some (⟨n, ⟨D.witnesses, C, (DMCircuit.checkWF_eq_true_iff C).mp hwf, rfl⟩⟩ :
           Σ m : Nat, CoCircuit m)
       else none) := by
    simp only [Option.bind_some, decodeNat_encodeNat_append,
      decodeDMGates_encodeDMGates_append, List.isEmpty_nil, ↓reduceIte]
  change (Option.bind (some (n, encodeNat D.witnesses ++
      (encodeNat D.circuit.gates.length ++ (encodeDMGates D.circuit.gates ++
        (encodeNat D.circuit.output ++ []))))) fun x =>
      Option.bind (decodeNat x.2) fun y =>
        Option.bind (decodeNat y.2) fun z =>
          Option.bind (decodeDMGates z.1 z.2) fun u =>
            Option.bind (decodeNat u.2) fun v =>
              if v.2.isEmpty then
                let C : DMCircuit := ⟨x.1 + y.1, u.1, v.1⟩
                if hwf : C.checkWF = true then
                  some (⟨x.1, ⟨y.1, C, (DMCircuit.checkWF_eq_true_iff C).mp hwf, rfl⟩⟩ :
                    Σ m : Nat, CoCircuit m)
                else none
              else none) = some ⟨n, D⟩
  rw [hstep]
  have hCeq : (⟨n + D.witnesses, D.circuit.gates, D.circuit.output⟩ : DMCircuit) = D.circuit := by
    cases hC : D.circuit with
    | mk inp gs out =>
        have hinp : inp = n + D.witnesses := by
          have := D.inputs_eq; rw [hC] at this; exact this
        subst hinp; rfl
  have hwf : (⟨n + D.witnesses, D.circuit.gates, D.circuit.output⟩ : DMCircuit).checkWF = true := by
    rw [hCeq]
    exact (DMCircuit.checkWF_eq_true_iff D.circuit).mpr D.wf
  dsimp only
  simp only [hwf, ↓reduceDIte]
  cases D with
  | mk w C wf hinp =>
      cases C with
      | mk inp gs out =>
          dsimp only at hinp ⊢
          subst hinp
          rfl

/-- Explicit quadratic bit-length upper bound on `D.encode` in terms of `D.size`. -/
theorem CoCircuit.encode_length_le {n : Nat} (D : CoCircuit n) :
    D.encode.length ≤ 6 * (D.size + 1) ^ 2 := by
  have hgate_len : ∀ g ∈ D.circuit.gates, (encodeDMOp g).length ≤ 4 * D.size + 6 := by
    intro g hg
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hg
    have hval := D.wf.2 j hj
    have hbound : D.circuit.inputs + j ≤ D.size := by
      rw [D.inputs_eq, CoCircuit.size]; omega
    cases hop : D.circuit.gates[j] with
    | not u =>
        rw [hop] at hval
        simp only [DMOp.valid, decide_eq_true_eq] at hval
        simp only [encodeDMOp, List.length_append, List.length_cons, List.length_nil]
        have hu := encodeNat_length_le u
        omega
    | and u v =>
        rw [hop] at hval
        simp only [DMOp.valid, decide_eq_true_eq] at hval
        simp only [encodeDMOp, List.length_append, List.length_cons, List.length_nil]
        have hu := encodeNat_length_le u
        have hv := encodeNat_length_le v
        omega
    | or u v =>
        rw [hop] at hval
        simp only [DMOp.valid, decide_eq_true_eq] at hval
        simp only [encodeDMOp, List.length_append, List.length_cons, List.length_nil]
        have hu := encodeNat_length_le u
        have hv := encodeNat_length_le v
        omega
  have hflat : ∀ (gs : List DMOp), (∀ g ∈ gs, (encodeDMOp g).length ≤ 4 * D.size + 6) →
      (encodeDMGates gs).length ≤ gs.length * (4 * D.size + 6) := by
    intro gs hgs
    induction gs with
    | nil => simp [encodeDMGates]
    | cons g gs ih =>
        have h1 := hgs g List.mem_cons_self
        have h2 := ih fun g' hg' => hgs g' (List.mem_cons_of_mem _ hg')
        simp only [encodeDMGates, List.flatMap_cons, List.length_append, List.length_cons,
          Nat.succ_mul] at h2 ⊢
        omega
  have hgs_le := hflat D.circuit.gates hgate_len
  have hw := encodeNat_length_le D.witnesses
  have hgl := encodeNat_length_le D.circuit.gates.length
  have hout := encodeNat_length_le D.circuit.output
  have hout_lt : D.circuit.output < D.size := by
    have := D.wf.1; rw [D.inputs_eq] at this; unfold CoCircuit.size; omega
  have hparts : n + D.witnesses + D.circuit.gates.length = D.size := rfl
  have hprod : D.circuit.gates.length * (4 * D.size + 6) ≤ D.size * (4 * D.size + 6) :=
    Nat.mul_le_mul_right _ (by omega)
  simp only [CoCircuit.encode, List.length_append, List.length_replicate, List.length_singleton]
  have hsq : (D.size + 1) ^ 2 = D.size * D.size + 2 * D.size + 1 := by ring
  nlinarith

/-! ## Section 3: Compiling `SATCertificate.BGate` DAGs and `InNP` Verifiers to `CoCircuit`s -/

/-- Compile a single `SATCertificate.BGate` (`0=false, 1=true, 2=neg, _=conj`) into a pure
De Morgan gate `DMOp`, shifting every wire index by `off` and using precomputed constant wires
`fWire` (`false`) and `tWire` (`true`). -/
def bGateToDMOp (off fWire tWire : Nat) (g : SATCertificate.BGate) : DMOp :=
  match g.1 with
  | 0 => .and fWire fWire
  | 1 => .or tWire tWire
  | 2 => .not (off + g.2.1)
  | _ => .and (off + g.2.1) (off + g.2.2)

/-- Helper: map a wire index `u` in a `BGate` DAG of `w` inputs to its position in the shifted
De Morgan circuit `(m primary inputs) ++ (w witness inputs) ++ (1 anchor bit) ++ (3 const gates)
++ (DAG gates)`. -/
def dagWireIdx (m w u : Nat) : Nat :=
  if u < w then m + u else m + w + 4 + (u - w)

/-- Compile a `BGate` referencing `w`-input DAG wires into a `DMOp` in the shifted layout. -/
def bGateToShiftedDMOp (m w : Nat) (g : SATCertificate.BGate) : DMOp :=
  let fWire := m + w + 2
  let tWire := m + w + 3
  match g.1 with
  | 0 => .and fWire fWire
  | 1 => .or tWire tWire
  | 2 => .not (dagWireIdx m w g.2.1)
  | _ => .and (dagWireIdx m w g.2.1) (dagWireIdx m w g.2.2)

/-- Three-gate constant preamble using anchor wire `a := m + w`:
- gate `0` (index `m + w + 1`): `not a`
- gate `1` (index `m + w + 2`): `and a (not a) = false`
- gate `2` (index `m + w + 3`): `or a (not a) = true`. -/
def constPreambleGates (a : Nat) : List DMOp :=
  [.not a, .and a (a + 1), .or a (a + 1)]

/-- Evaluation of `constPreambleGates` when `vals.length = a + 1` appends `[!b, false, true]`
where `b` is the anchor bit at wire `a`. -/
theorem evalDMGates_constPreamble_exact (vals : Word) (a : Nat) (hlen : vals.length = a + 1) :
    evalDMGates (constPreambleGates a) vals =
      vals ++ [!(vals.getD a false), false, true] := by
  have ha : a < vals.length := by omega
  have ha_eq : a + 1 = vals.length := hlen.symm
  set x := vals.getD a false
  have h1 : (vals ++ [!x]).getD a false = x := by
    simp [x, List.getD_eq_getElem?_getD, List.getElem?_append_left ha]
  have h2 : (vals ++ [!x]).getD vals.length false = !x := by
    simp [List.getD_eq_getElem?_getD]
  have h5 : (vals ++ [!x, false]).getD a false = x := by
    simp [x, List.getD_eq_getElem?_getD, List.getElem?_append_left ha]
  have h6 : (vals ++ [!x, false]).getD vals.length false = !x := by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _),
      Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
  simp only [constPreambleGates, evalDMGates, evalDMOp, List.append_assoc, List.cons_append,
    List.nil_append]
  change vals ++ ((!x) :: ((vals ++ [!x]).getD a false && (vals ++ [!x]).getD (a + 1) false) ::
    [(vals ++ [!x, (vals ++ [!x]).getD a false && (vals ++ [!x]).getD (a + 1) false]).getD a false ||
     (vals ++ [!x, (vals ++ [!x]).getD a false && (vals ++ [!x]).getD (a + 1) false]).getD (a + 1) false]) =
    vals ++ [!x, false, true]
  rw [ha_eq, h1, h2]
  have hfalse : (x && !x) = false := by cases x <;> rfl
  rw [hfalse, h5, h6]
  have htrue : (x || !x) = true := by cases x <;> rfl
  rw [htrue]

/-- Evaluation correspondence between `SATCertificate.evalDAG z gs` and the shifted De Morgan
gate sequence `gs.reverse.map (bGateToShiftedDMOp m w)` starting after the constant preamble. -/
private theorem evalDMGates_shiftedDAG (m w : Nat) (y z : Word) (b : Bool)
    (hy : y.length = m) (hz : z.length = w) :
    ∀ (gs : List SATCertificate.BGate),
      let base := y ++ z ++ [b, !b, false, true]
      let res := evalDMGates (gs.reverse.map (bGateToShiftedDMOp m w)) base
      res.length = m + w + 4 + gs.length ∧
      res.getD (m + w + 2) false = false ∧
      res.getD (m + w + 3) false = true ∧
      (∀ u : Nat, u < w + gs.length →
        res.getD (dagWireIdx m w u) false =
          SATCertificate.wireVal (SATCertificate.evalDAG z gs) u) := by
  intro gs
  induction gs with
  | nil =>
      have hlen : (y ++ z ++ [b, !b, false, true]).length = m + w + 4 := by
        simp [hy, hz]; omega
      refine ⟨by simpa [evalDMGates] using hlen, ?_, ?_, ?_⟩
      · have hidx : m + w + 2 = (y ++ z).length + 2 := by simp [hy, hz]
        simp only [List.reverse_nil, List.map_nil, evalDMGates, hidx, List.getD_eq_getElem?_getD,
          List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
        rfl
      · have hidx : m + w + 3 = (y ++ z).length + 3 := by simp [hy, hz]
        simp only [List.reverse_nil, List.map_nil, evalDMGates, hidx, List.getD_eq_getElem?_getD,
          List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
        rfl
      · intro u hu
        simp only [List.length_nil, Nat.add_zero] at hu
        simp only [List.reverse_nil, List.map_nil, evalDMGates, dagWireIdx, hu, ↓reduceIte,
          SATCertificate.evalDAG, SATCertificate.wireVal]
        have hlen_z : u < z.length := by omega
        have h1 : (y ++ z ++ [b, !b, false, true]).getD (m + u) false = z.getD u false := by
          rw [List.getD_eq_getElem?_getD,
            List.getElem?_append_left (by simp [hy, hz]; omega),
            List.getElem?_append_right (by omega), hy, Nat.add_sub_cancel_left]
          simp [List.getD_eq_getElem?_getD]
        rw [h1]
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen_z]
  | cons g gs ih =>
      rcases ih with ⟨hlen_ih, hf_ih, ht_ih, hwire_ih⟩
      set base := y ++ z ++ [b, !b, false, true]
      set prev := evalDMGates (gs.reverse.map (bGateToShiftedDMOp m w)) base
      set cur := evalDMGates ((g :: gs).reverse.map (bGateToShiftedDMOp m w)) base
      have hcur_eq : cur = prev ++ [evalDMOp prev (bGateToShiftedDMOp m w g)] := by
        simp only [cur, List.reverse_cons, List.map_append, List.map_singleton,
          evalDMGates_append, evalDMGates, prev]
      have hlen_cur : cur.length = m + w + 4 + (g :: gs).length := by
        rw [hcur_eq, List.length_append, List.length_singleton, hlen_ih, List.length_cons]
        omega
      have hf_cur : cur.getD (m + w + 2) false = false := by
        rw [hcur_eq, List.getD_eq_getElem?_getD,
          List.getElem?_append_left (by omega)]
        simpa [List.getD_eq_getElem?_getD] using hf_ih
      have ht_cur : cur.getD (m + w + 3) false = true := by
        rw [hcur_eq, List.getD_eq_getElem?_getD,
          List.getElem?_append_left (by omega)]
        simpa [List.getD_eq_getElem?_getD] using ht_ih
      refine ⟨hlen_cur, hf_cur, ht_cur, fun u hu => ?_⟩
      -- Note: `evalDAG z (g :: gs) = evalDAG z gs ++ [evalGate (evalDAG z gs) g]`.
      have hevLen : (SATCertificate.evalDAG z gs).length = w + gs.length := by
        have haux : ∀ (ds : List SATCertificate.BGate),
            (SATCertificate.evalDAG z ds).length = z.length + ds.length := by
          intro ds; induction ds with
          | nil => simp [SATCertificate.evalDAG]
          | cons d ds' ih' =>
              simp only [SATCertificate.evalDAG, List.length_append, List.length_cons,
                List.length_nil, ih']; omega
        rw [haux, hz]
      by_cases hlt : u < w + gs.length
      · have hidx_lt : dagWireIdx m w u < prev.length := by
          unfold dagWireIdx; split_ifs <;> omega
        change cur.getD (dagWireIdx m w u) false = _
        rw [hcur_eq, List.getD_eq_getElem?_getD, List.getElem?_append_left hidx_lt]
        have hprev_eq := hwire_ih u hlt
        simp only [List.getD_eq_getElem?_getD] at hprev_eq
        rw [hprev_eq]
        have hu_dag : u < (SATCertificate.evalDAG z gs).length := by omega
        simp only [SATCertificate.evalDAG, SATCertificate.wireVal,
          List.getElem?_append_left hu_dag]
      · have hueq : u = w + gs.length := by simp only [List.length_cons] at hu; omega
        subst hueq
        have hidx_eq : dagWireIdx m w (w + gs.length) = prev.length := by
          unfold dagWireIdx
          have hnot : ¬ (w + gs.length < w) := by omega
          simp only [hnot, ↓reduceIte, Nat.add_sub_cancel_left, hlen_ih]
        change cur.getD (dagWireIdx m w (w + gs.length)) false = _
        rw [hcur_eq, hidx_eq, List.getD_eq_getElem?_getD,
          List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
          List.getElem?_cons_zero, Option.getD_some]
        rw [SATCertificate.evalDAG, SATCertificate.wireVal, ← hevLen,
          List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
          List.getElem?_cons_zero, Option.getD_some]
        rcases g with ⟨op, u1, u2⟩
        cases op with
        | zero =>
            simp only [bGateToShiftedDMOp, evalDMOp, hf_ih, Bool.and_self, SATCertificate.evalGate]
        | succ op1 =>
            cases op1 with
            | zero =>
                simp only [bGateToShiftedDMOp, evalDMOp, ht_ih, Bool.or_self,
                  SATCertificate.evalGate]
            | succ op2 =>
                cases op2 with
                | zero =>
                    simp only [bGateToShiftedDMOp, evalDMOp, SATCertificate.evalGate]
                    by_cases h1 : u1 < w + gs.length
                    · rw [hwire_ih u1 h1]
                    · have hout1 : prev.length ≤ dagWireIdx m w u1 := by
                        unfold dagWireIdx; split_ifs <;> omega
                      have hout2 : (SATCertificate.evalDAG z gs).length ≤ u1 := by omega
                      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_none hout1,
                        SATCertificate.wireVal, List.getElem?_eq_none hout2, Option.getD_none]
                | succ _ =>
                    simp only [bGateToShiftedDMOp, evalDMOp, SATCertificate.evalGate]
                    have hget : ∀ v : Nat, prev.getD (dagWireIdx m w v) false =
                        SATCertificate.wireVal (SATCertificate.evalDAG z gs) v := by
                      intro v
                      by_cases hv : v < w + gs.length
                      · exact hwire_ih v hv
                      · have h1 : prev.length ≤ dagWireIdx m w v := by
                          unfold dagWireIdx; split_ifs <;> omega
                        have h2 : (SATCertificate.evalDAG z gs).length ≤ v := by omega
                        simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_none h1,
                          SATCertificate.wireVal, List.getElem?_eq_none h2, Option.getD_none]
                    rw [hget u1, hget u2]

/-- Topological validity of a shifted `BGate` DAG compiled to `DMOp`s. -/
private theorem wfDAG_shifted_valid (m w : Nat) :
    ∀ (gs : List SATCertificate.BGate), SATCertificate.wfDAG w gs →
      ∀ (j : Nat) (hj : j < gs.length),
        (bGateToShiftedDMOp m w (gs.reverse[j]'(by simpa using hj))).valid
          (m + (w + 1) + (3 + j)) = true
  | [], _, _, hj => absurd hj (Nat.not_lt_zero _)
  | g :: gs, ⟨hwf_gs, hwf_g⟩, j, hj => by
      simp only [List.reverse_cons]
      by_cases hlt : j < gs.length
      · rw [List.getElem_append_left (by simpa using hlt)]
        exact wfDAG_shifted_valid m w gs hwf_gs j hlt
      · have hjeq : j = gs.length := by simp only [List.length_cons] at hj; omega
        subst hjeq
        rw [List.getElem_append_right (by simp)]
        simp only [List.length_reverse, Nat.sub_self, List.getElem_singleton]
        have hlt_wire : ∀ u : Nat, u < w + gs.length →
            dagWireIdx m w u < m + (w + 1) + (3 + gs.length) := by
          intro u hu; unfold dagWireIdx; split_ifs <;> omega
        rcases g with ⟨op, u1, u2⟩
        cases op with
        | zero => simp only [bGateToShiftedDMOp, DMOp.valid, decide_eq_true_eq]; omega
        | succ op1 =>
            cases op1 with
            | zero => simp only [bGateToShiftedDMOp, DMOp.valid, decide_eq_true_eq]; omega
            | succ op2 =>
                cases op2 with
                | zero =>
                    simp only [bGateToShiftedDMOp, DMOp.valid, decide_eq_true_eq]
                    exact hlt_wire u1 hwf_g
                | succ _ =>
                    simp only [bGateToShiftedDMOp, DMOp.valid, decide_eq_true_eq]
                    exact ⟨hlt_wire u1 hwf_g.1, hlt_wire u2 hwf_g.2⟩

/-- Compile any well-formed `SATCertificate.BGate` DAG `(gs, out)` on `w` witness inputs into a
`CoCircuit m` (ignoring its `m` primary inputs) that evaluates to `true` iff NO `w`-bit witness
makes the DAG output `true` (i.e., universal negation of the existential verifier). -/
def dagToNegatedCoCircuit (m w : Nat) (gs : List SATCertificate.BGate) (out : Nat)
    (hwf : SATCertificate.wfDAG w gs) (hout : out < w + gs.length) : CoCircuit m where
  witnesses := w + 1
  circuit := {
    inputs := m + (w + 1)
    gates := constPreambleGates (m + w) ++
      gs.reverse.map (bGateToShiftedDMOp m w) ++
      [.not (dagWireIdx m w out)]
    output := m + (w + 1) + (3 + gs.length)
  }
  wf := by
    have hlen : (constPreambleGates (m + w) ++ gs.reverse.map (bGateToShiftedDMOp m w) ++
        [DMOp.not (dagWireIdx m w out)]).length = 3 + gs.length + 1 := by
      simp [constPreambleGates]; omega
    refine ⟨by dsimp only; rw [hlen]; omega, fun j hj => ?_⟩
    rw [hlen] at hj
    dsimp only
    by_cases h3 : j < 3
    · rw [List.getElem_append_left (by simp [constPreambleGates]; omega),
        List.getElem_append_left (by simp [constPreambleGates]; omega)]
      interval_cases j
      · simp [constPreambleGates, DMOp.valid]
      · simp [constPreambleGates, DMOp.valid]
      · simp [constPreambleGates, DMOp.valid]; omega
    · by_cases hmid : j < 3 + gs.length
      · rw [List.getElem_append_left (by simp [constPreambleGates]; omega),
          List.getElem_append_right (by simp [constPreambleGates]; omega)]
        simp only [constPreambleGates, List.length_cons, List.length_nil, List.getElem_map]
        have hsub : j - 3 < gs.length := by omega
        have hv := wfDAG_shifted_valid m w gs hwf (j - 3) hsub
        have heq : 3 + (j - 3) = j := by omega
        rw [heq] at hv
        exact hv
      · have hjeq : j = 3 + gs.length := by omega
        subst hjeq
        rw [List.getElem_append_right (by simp [constPreambleGates]; omega)]
        simp only [List.getElem_singleton, DMOp.valid, decide_eq_true_eq]
        unfold dagWireIdx; split_ifs <;> omega
  inputs_eq := rfl

/-- Exact evaluation of `dagToNegatedCoCircuit`: for EVERY primary input `y : Word`, the
co-nondeterministic circuit accepts iff NO `w`-bit witness `z` causes `(gs, out)` to accept. -/
theorem dagToNegatedCoCircuit_eval (m w : Nat) (gs : List SATCertificate.BGate) (out : Nat)
    (hwf : SATCertificate.wfDAG w gs) (hout : out < w + gs.length) (y : Word) :
    (dagToNegatedCoCircuit m w gs out hwf hout).eval y = true ↔
      ¬ ∃ z : Word, z.length = w ∧ SATCertificate.wireVal (SATCertificate.evalDAG z gs) out = true := by
  rw [CoCircuit.eval_eq_true_iff]
  have hcircuit_eval : ∀ (z' : Word) (hz' : z'.length = w + 1),
      (dagToNegatedCoCircuit m w gs out hwf hout).circuit.eval (padWord m y ++ z') =
        !(SATCertificate.wireVal (SATCertificate.evalDAG (z'.take w) gs) out) := by
    intro z' hz'
    have hsplit : z' = z'.take w ++ [z'[w]'(by omega)] := by
      apply List.ext_getElem
      · simp [hz']
      · intro i hi _
        by_cases hlt : i < w
        · rw [List.getElem_append_left (by simp [hz']; omega), List.getElem_take]
        · have hieq : i = w := by omega
          subst hieq
          rw [List.getElem_append_right (by simp [hz'])]
          simp [hz']
    set z := z'.take w
    set b := z'[w]'(by omega)
    have hz_len : z.length = w := by simp [z, hz']
    have hy_len : (padWord m y).length = m := padWord_length m y
    have hinp_len : (padWord m y ++ z').length = m + (w + 1) := by
      simp [hy_len, hz']
    simp only [DMCircuit.eval, dagToNegatedCoCircuit, padWord_of_length hinp_len]
    rw [evalDMGates_append, evalDMGates_append]
    have hpre_len : (padWord m y ++ z').length = (m + w) + 1 := by omega
    rw [evalDMGates_constPreamble_exact (padWord m y ++ z') (m + w) hpre_len]
    have hget_b : (padWord m y ++ z').getD (m + w) false = b := by
      rw [hsplit, List.getD_eq_getElem?_getD, ← List.append_assoc,
        List.getElem?_append_right (by simp [hy_len, hz_len])]
      simp [hy_len, hz_len]
    rw [hget_b, hsplit]
    have hbase : padWord m y ++ (z ++ [b]) ++ [!b, false, true] =
        padWord m y ++ z ++ [b, !b, false, true] := by simp [List.append_assoc]
    rw [hbase]
    obtain ⟨hlen_res, _, _, hwire_res⟩ := evalDMGates_shiftedDAG m w (padWord m y) z b hy_len hz_len gs
    have hlen_eq : m + (w + 1) + (3 + gs.length) =
        (evalDMGates (gs.reverse.map (bGateToShiftedDMOp m w))
          (padWord m y ++ z ++ [b, !b, false, true])).length := by
      omega
    rw [hlen_eq, evalDMGates_singleton_last, evalDMOp, hwire_res out hout]
  constructor
  · rintro hall ⟨z, hz, hacc⟩
    have hz' : (z ++ [false]).length = w + 1 := by simp [hz]
    have h1 := hall (z ++ [false]) hz'
    rw [hcircuit_eval (z ++ [false]) hz'] at h1
    have htake : (z ++ [false]).take w = z := by
      rw [List.take_append_of_le_length (Nat.le_of_eq hz.symm), List.take_of_length_le (Nat.le_of_eq hz)]
    rw [htake, hacc] at h1
    exact Bool.noConfusion h1
  · intro hno z' hz'
    have hz'len : z'.length = w + 1 := hz'
    rw [hcircuit_eval z' hz'len]
    cases hval : SATCertificate.wireVal (SATCertificate.evalDAG (z'.take w) gs) out
    · rfl
    · exact (hno ⟨z'.take w, by simp [hz'len], hval⟩).elim

/-- **CLO '25 Verifier-to-`CoCircuit` Compiler (`npVerifierToCoCircuit`):**
Given a `BinaryMachine.Program` verifier `p`, hardcoded input `x`, witness length `w`, step bound
`T`, and target primary input length `m`, builds a genuine `CoCircuit m` ignoring its `m` primary
inputs and computing the negation of `∃ z_{|z|=w}, evaluate p (x ++ z) T = some true`. -/
def npVerifierToCoCircuit (p : BinaryMachine.Program) (x : Word) (w T m : Nat) : CoCircuit m :=
  let dag := SATCertificate.tableauDAG p x w T
  have hspec := SATCertificate.tableauDAG_spec p x w T
  dagToNegatedCoCircuit m w dag.1 dag.2 hspec.1 hspec.2.1

/-- Exact semantic negation property of `npVerifierToCoCircuit` on every input `y`. -/
theorem npVerifierToCoCircuit_eval (p : BinaryMachine.Program) (x : Word) (w T m : Nat)
    (y : Word) :
    (npVerifierToCoCircuit p x w T m).eval y = true ↔
      ¬ ∃ z : Word, z.length = w ∧ BinaryMachine.evaluate p (x ++ z) T = some true := by
  unfold npVerifierToCoCircuit
  rw [dagToNegatedCoCircuit_eval]
  have hspec := (SATCertificate.tableauDAG_spec p x w T).2.2.2
  constructor
  · rintro hno ⟨z, hz, hev⟩
    exact hno ⟨z, hz, (hspec z hz).mpr hev⟩
  · rintro hno ⟨z, hz, hwire⟩
    exact hno ⟨z, hz, (hspec z hz).mp hwire⟩

/-- For any `L' ∈ SATCertificate.InNP` verified by `(p, cw, kw, ct, kt)`, the compiled
`CoCircuit m` `npVerifierToCoCircuit` evaluates to `!(L' x)` on EVERY word `y`. -/
theorem npVerifierToCoCircuit_eval_eq_not_lang {L' : Word → Bool}
    {p : BinaryMachine.Program} {cw kw ct kt : Nat}
    (hV : ∀ x : Word, L' x = true ↔
      ∃ z : Word, z.length = cw * (x.length + 1) ^ kw ∧
        BinaryMachine.evaluate p (x ++ z) (ct * (x.length + 1) ^ kt) = some true)
    (x : Word) (m : Nat) (y : Word) :
    (npVerifierToCoCircuit p x (cw * (x.length + 1) ^ kw) (ct * (x.length + 1) ^ kt) m).eval y =
      !(L' x) := by
  apply Bool.eq_iff_iff.mpr
  rw [npVerifierToCoCircuit_eval, ← hV x]
  cases L' x <;> simp

/-- Explicit cubic size upper bound on `npVerifierToCoCircuit p x w T m`. -/
theorem npVerifierToCoCircuit_size_le (p : BinaryMachine.Program) (x : Word) (w T m : Nat) :
    (npVerifierToCoCircuit p x w T m).size ≤
      m + w + 1320 * (p.length + x.length + w + T + 1) ^ 3 + 5 := by
  have hlen := (SATCertificate.tableauDAG_spec p x w T).2.2.1
  simp only [npVerifierToCoCircuit, dagToNegatedCoCircuit, CoCircuit.size,
    constPreambleGates, List.length_append, List.length_cons, List.length_nil,
    List.length_map, List.length_reverse]
  omega

/-- Compile any deterministic `BinaryMachine.Program` `p` running in `T` steps on `n`-bit inputs
into a `CoCircuit n` (using `1` dummy anchor witness bit) computing `evaluate p x T = some true`
with exact cubic size `≤ n + 1320 * (p.length + n + T + 1)^3 + 5`. -/
def detProgramToCoCircuit (p : BinaryMachine.Program) (n T : Nat) : CoCircuit n :=
  let dag := SATCertificate.tableauDAG p [] n T
  have hspec := SATCertificate.tableauDAG_spec p [] n T
  { witnesses := 1
    circuit := {
      inputs := n + 1
      gates := constPreambleGates n ++
        dag.1.reverse.map (bGateToShiftedDMOp 0 n)
      output := dagWireIdx 0 n dag.2
    }
    wf := by
      have hgl : (constPreambleGates n ++ dag.1.reverse.map (bGateToShiftedDMOp 0 n)).length =
          3 + dag.1.length := by simp [constPreambleGates]; omega
      refine ⟨?_, fun j hj => ?_⟩
      · dsimp only
        rw [hgl]
        have hout_lt : dag.2 < n + dag.1.length := hspec.2.1
        unfold dagWireIdx; split_ifs <;> omega
      · rw [hgl] at hj
        by_cases h3 : j < 3
        · rw [List.getElem_append_left (by simp [constPreambleGates]; omega)]
          interval_cases j
          · simp [constPreambleGates, DMOp.valid]
          · simp [constPreambleGates, DMOp.valid]
          · simp [constPreambleGates, DMOp.valid]; omega
        · rw [List.getElem_append_right (by simp [constPreambleGates]; omega)]
          simp only [constPreambleGates, List.length_cons, List.length_nil, List.getElem_map]
          have hsub : j - 3 < dag.1.length := by omega
          have hv := wfDAG_shifted_valid 0 n dag.1 hspec.1 (j - 3) hsub
          have heq : 0 + (n + 1) + (3 + (j - 3)) = n + 1 + j := by omega
          rw [heq] at hv
          exact hv
    inputs_eq := rfl }

/-- Exact evaluation of `detProgramToCoCircuit`: on every `n`-bit word `w`, accepts iff
`BinaryMachine.evaluate p w T = some true`. -/
theorem detProgramToCoCircuit_eval (p : BinaryMachine.Program) (n T : Nat)
    {w : Word} (hw : w.length = n) :
    (detProgramToCoCircuit p n T).eval w = true ↔
      BinaryMachine.evaluate p w T = some true := by
  have hspec := (SATCertificate.tableauDAG_spec p [] n T).2.2.2 w hw
  simp only [List.nil_append] at hspec
  rw [CoCircuit.eval_eq_true_iff, ← hspec]
  have hbit : ∀ (z : Word) (hz : z.length = 1),
      (detProgramToCoCircuit p n T).circuit.eval (padWord n w ++ z) =
        SATCertificate.wireVal (SATCertificate.evalDAG w (SATCertificate.tableauDAG p [] n T).1)
          (SATCertificate.tableauDAG p [] n T).2 := by
    intro z hz
    have hsplit : z = [z[0]'(by omega)] := by
      cases z with
      | nil => cases hz
      | cons b tl =>
          cases tl with
          | nil => rfl
          | cons _ _ => cases hz
    set b := z[0]'(by omega)
    have hpad : padWord n w = w := padWord_of_length hw
    have hlen_wz : (w ++ z).length = n + 1 := by simp [hw, hz]
    simp only [DMCircuit.eval, detProgramToCoCircuit, hpad, padWord_of_length hlen_wz,
      evalDMGates_append]
    rw [evalDMGates_constPreamble_exact (w ++ z) n hlen_wz]
    have hgb : (w ++ z).getD n false = b := by
      rw [hsplit, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hw,
        Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
    rw [hgb, hsplit]
    have hbase : w ++ [b] ++ [!b, false, true] = [] ++ w ++ [b, !b, false, true] := by
      simp [List.append_assoc]
    rw [hbase]
    have hres := (evalDMGates_shiftedDAG 0 n [] w b rfl hw
      (SATCertificate.tableauDAG p [] n T).1).2.2.2
    exact hres (SATCertificate.tableauDAG p [] n T).2 (SATCertificate.tableauDAG_spec p [] n T).2.1
  constructor
  · intro hall
    have h1 := hall [false] rfl
    rwa [hbit [false] rfl] at h1
  · intro hwire z hz
    rwa [hbit z hz]

/-- Explicit cubic size upper bound on `detProgramToCoCircuit p n T`. -/
theorem detProgramToCoCircuit_size_le (p : BinaryMachine.Program) (n T : Nat) :
    (detProgramToCoCircuit p n T).size ≤
      n + 1320 * (p.length + n + T + 1) ^ 3 + 4 := by
  have hlen := (SATCertificate.tableauDAG_spec p [] n T).2.2.1
  simp only [List.length_nil, Nat.add_zero] at hlen
  simp only [detProgramToCoCircuit, CoCircuit.size, constPreambleGates, List.length_append,
    List.length_cons, List.length_nil, List.length_map, List.length_reverse]
  omega

/-! ## Section 4: Multi-Tape Deterministic Turing Machines & Live Deductions -/

/-- Head movement direction on a multi-tape Turing machine tape. -/
inductive TapeMove : Type
  | left
  | stay
  | right
  deriving DecidableEq, Repr

/-- Tape cell alphabet: blank (`none`) or binary bit (`some false`, `some true`). -/
abbrev TapeCell := Option Bool

/-- A single two-way infinite tape stored as reversed left cells, current cell, and right cells. -/
structure SingleTape : Type where
  -- Reversed cells strictly to the left of the head.
  left : List TapeCell
  -- Symbol currently under the head.
  head : TapeCell
  -- Cells strictly to the right of the head.
  right : List TapeCell
  deriving DecidableEq, Repr

/-- Initialize a tape containing binary word `w` starting at the head (all other cells blank). -/
def SingleTape.ofWord : Word → SingleTape
  | [] => ⟨[], none, []⟩
  | b :: bs => ⟨[], some b, bs.map some⟩

/-- Write symbol `c` and apply movement `mv` to a single tape. -/
def SingleTape.applyMove (t : SingleTape) (c : TapeCell) (mv : TapeMove) : SingleTape :=
  match mv with
  | .stay => ⟨t.left, c, t.right⟩
  | .left => ⟨t.left.tail, t.left.head?.getD none, c :: t.right⟩
  | .right => ⟨c :: t.left, t.right.head?.getD none, t.right.tail⟩

/-- Read consecutive non-blank binary bits starting at the head and moving rightward. -/
def SingleTape.readWord (t : SingleTape) : Word :=
  let rec go : List TapeCell → Word
    | some b :: rest => b :: go rest
    | _ => []
  match t.head with
  | none => []
  | some b => b :: go t.right

/-- Concrete finite-state deterministic `k`-tape Turing machine with `s + 1` control states
(`Fin (s + 1)`) over alphabet `Option Bool` (matching `UniformRefutersWanted.lean`). -/
structure MultiTapeTM (k s : Nat) : Type where
  -- Initial control state.
  start : Fin (s + 1)
  -- Transition function returning `none` on halt, or next state plus per-tape write/move.
  delta : Fin (s + 1) → (Fin k → TapeCell) → Option (Fin (s + 1) × (Fin k → TapeCell × TapeMove))

/-- Machine configuration of a `k`-tape `MultiTapeTM`: current state and `k` tapes. -/
structure MultiTapeCfg (k s : Nat) : Type where
  -- Active control state.
  state : Fin (s + 1)
  -- Contents of all `k` tapes.
  tapes : Fin k → SingleTape

/-- Initial configuration of `M` on binary input `w` (loaded on tape `0` when `k > 0`). -/
def MultiTapeTM.initCfg {k s : Nat} (M : MultiTapeTM k s) (w : Word) : MultiTapeCfg k s where
  state := M.start
  tapes := fun i => if i.val = 0 then SingleTape.ofWord w else ⟨[], none, []⟩

/-- Execute one deterministic step of `M`, returning `none` if halted. -/
def MultiTapeTM.step {k s : Nat} (M : MultiTapeTM k s) (cfg : MultiTapeCfg k s) :
    Option (MultiTapeCfg k s) :=
  match M.delta cfg.state (fun i => (cfg.tapes i).head) with
  | none => none
  | some (q', upd) =>
      some ⟨q', fun i => (cfg.tapes i).applyMove (upd i).1 (upd i).2⟩

/-- Run `M` for up to `t` steps, returning the final configuration and whether it halted. -/
def MultiTapeTM.run {k s : Nat} (M : MultiTapeTM k s) :
    Nat → MultiTapeCfg k s → MultiTapeCfg k s × Bool
  | 0, cfg =>
      match M.step cfg with
      | none => (cfg, true)
      | some _ => (cfg, false)
  | t + 1, cfg =>
      match M.step cfg with
      | none => (cfg, true)
      | some cfg' => M.run t cfg'

/-- `M` halts on input `w` within at most `t` transitions. -/
def MultiTapeTM.RunsInTime {k s : Nat} (M : MultiTapeTM k s) (w : Word) (t : Nat) : Prop :=
  (M.run t (M.initCfg w)).2 = true

/-- Output word read from tape `0` (or empty when `k = 0`) upon halting. -/
def MultiTapeCfg.outputWord {k s : Nat} (cfg : MultiTapeCfg k s) : Word :=
  if h : 0 < k then (cfg.tapes ⟨0, h⟩).readWord else []

/-- `M` halts on input `w` and outputs word `out`. -/
def MultiTapeTM.Computes {k s : Nat} (M : MultiTapeTM k s) (w out : Word) : Prop :=
  ∃ t : Nat, (M.run t (M.initCfg w)).2 = true ∧ (M.run t (M.initCfg w)).1.outputWord = out

/-- Monotonicity of `MultiTapeTM.run` once halted: extra fuel preserves both state and output. -/
theorem MultiTapeTM.run_mono_of_halted {k s : Nat} (M : MultiTapeTM k s)
    {t₁ t₂ : Nat} (hle : t₁ ≤ t₂) (cfg : MultiTapeCfg k s)
    (hhalt : (M.run t₁ cfg).2 = true) :
    M.run t₂ cfg = M.run t₁ cfg := by
  induction t₁ generalizing t₂ cfg with
  | zero =>
      simp only [MultiTapeTM.run] at hhalt ⊢
      cases hs : M.step cfg with
      | none =>
          cases t₂ with
          | zero => simp [MultiTapeTM.run, hs]
          | succ t₂' => simp [MultiTapeTM.run, hs]
      | some _ => simp [hs] at hhalt
  | succ t₁' ih =>
      cases t₂ with
      | zero => omega
      | succ t₂' =>
          simp only [MultiTapeTM.run] at hhalt ⊢
          cases hs : M.step cfg with
          | none => rfl
          | some cfg' =>
              simp only [hs] at hhalt ⊢
              exact ih (Nat.le_of_succ_le_succ hle) cfg' hhalt

/-- Uniqueness of the word computed by a deterministic `MultiTapeTM`. -/
theorem MultiTapeTM.computes_unique {k s : Nat} (M : MultiTapeTM k s) {w out₁ out₂ : Word}
    (h₁ : M.Computes w out₁) (h₂ : M.Computes w out₂) : out₁ = out₂ := by
  rcases h₁ with ⟨t₁, hh₁, ho₁⟩
  rcases h₂ with ⟨t₂, hh₂, ho₂⟩
  rcases Nat.le_total t₁ t₂ with hle | hle
  · rw [← ho₁, ← ho₂, M.run_mono_of_halted hle _ hh₁]
  · rw [← ho₁, ← ho₂, M.run_mono_of_halted hle _ hh₂]

/-- Deterministic multi-tape time class `MultiTapeDTIME T L`: some `MultiTapeTM` decides `L`
(outputting `[L w]`) within `T w.length` steps on every input `w`. -/
def MultiTapeDTIME (T : Nat → Nat) (L : Word → Bool) : Prop :=
  ∃ (k s : Nat) (M : MultiTapeTM k s),
    ∀ w : Word, M.RunsInTime w (T w.length) ∧ M.Computes w [L w]

/-- Concrete single-tape `BinaryMachine` time class `BMDTIME T L`: some `BinaryMachine.Program`
decides `L` within `T w.length` transitions on every input `w`. -/
def BMDTIME (T : Nat → Nat) (L : Word → Bool) : Prop :=
  ∃ p : BinaryMachine.Program, ∀ w : Word, BinaryMachine.evaluate p w (T w.length) = some (L w)

/-- **Uniform `2^{O(n)}` Multi-Tape `CoCircuit` Refuter (`HasExpCoCircuitRefuter`):**
Matches `UniformRefutersWanted.lean` exactly: a single deterministic finite-state multi-tape
machine `R` which, for all `n ≥ n₀` and every `D : CoCircuit n` of size `≤ 2^(n^δ)`, runs in
time `2^(c*n + b)` on `D.encode` and outputs an `n`-bit counterexample `w` with `D.eval w ≠ L w`. -/
def HasExpCoCircuitRefuter (L : Word → Bool) (δ : ℝ) : Prop :=
  ∃ (c b k s n₀ : Nat) (R : MultiTapeTM k s),
    ∀ (n : Nat), n₀ ≤ n → ∀ D : CoCircuit n,
      (D.size : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) ^ δ) →
        R.RunsInTime D.encode (2 ^ (c * n + b)) ∧
        ∃ w : Word, R.Computes D.encode w ∧ w.length = n ∧ D.eval w ≠ L w

/-- Natural-valued subexponential time bound `⌈2^(n^ε)⌉` (matching `UniformRefutersWanted.lean`). -/
noncomputable def subexponentialTime (ε : ℝ) (n : Nat) : Nat :=
  Nat.ceil ((2 : ℝ) ^ ((n : ℝ) ^ ε))

/-- **Strict Deduction of Live `OracleCircuit` (`AvoidAndIntuitionisticBounds`):**
Compile any pure well-formed `OracleCircuit.Circuit` `C` into a `CoCircuit C.varCount`
(`witnesses = 1` dummy anchor bit) whose evaluation agrees identically with `evalPure C` on all
`C.varCount`-bit inputs, with linear size blowup `≤ C.varCount + 4 * C.gates.length + 5`. -/
private def pureGateToDMOp (n : Nat) : OracleCircuit.Gate → DMOp
  | .falsum => .and (n + 2) (n + 2)
  | .verum => .or (n + 3) (n + 3)
  | .input i => .or i i
  | .neg u => .not (n + 4 + u)
  | .conj u v => .and (n + 4 + u) (n + 4 + v)
  | .oracle _ => .and (n + 2) (n + 2)

/-- Evaluation correspondence for `pureGateToDMOp` on pure well-formed gate lists. -/
private theorem evalDMGates_pureGates (n : Nat) (z : Word) (_b : Bool) (_hz : z.length = n) :
    ∀ (gs : List OracleCircuit.Gate) (acc : Word) (dmAcc : Word),
      dmAcc.length = n + 4 + acc.length →
      dmAcc.getD (n + 2) false = false →
      dmAcc.getD (n + 3) false = true →
      (∀ i : Nat, i < n → dmAcc.getD i false = z.getD i false) →
      (∀ j : Nat, j < acc.length → dmAcc.getD (n + 4 + j) false = acc.getD j false) →
      (∀ (j : Nat) (hj : j < gs.length),
        (gs[j]).valid n (acc.length + j) = true ∧ ∀ us, gs[j] ≠ .oracle us) →
      let res := evalDMGates (gs.map (pureGateToDMOp n)) dmAcc
      let ores := OracleCircuit.evalGates emptyOracle z gs acc
      res.length = n + 4 + ores.length ∧
      ∀ j : Nat, j < ores.length → res.getD (n + 4 + j) false = ores.getD j false := by
  intro gs
  induction gs with
  | nil =>
      intro acc dmAcc hlen _ _ _ hacc _
      exact ⟨hlen, hacc⟩
  | cons g gs ih =>
      intro acc dmAcc hlen hf ht hinp hacc hval
      have hg_pair := hval 0 (Nat.zero_lt_succ _)
      have hg_valid : g.valid n acc.length = true := by simpa using hg_pair.1
      have hg_pure : ∀ us, g ≠ .oracle us := by simpa using hg_pair.2
      have hbit : evalDMOp dmAcc (pureGateToDMOp n g) = g.eval emptyOracle z acc := by
        cases g with
        | falsum => simp only [pureGateToDMOp, evalDMOp, hf, Bool.and_self, OracleCircuit.Gate.eval]
        | verum => simp only [pureGateToDMOp, evalDMOp, ht, Bool.or_self, OracleCircuit.Gate.eval]
        | input i =>
            simp only [OracleCircuit.Gate.valid, decide_eq_true_eq] at hg_valid
            simp only [pureGateToDMOp, evalDMOp, hinp i hg_valid, Bool.or_self,
              OracleCircuit.Gate.eval, OracleCircuit.lookup, List.getD_eq_getElem?_getD]
        | neg u =>
            simp only [OracleCircuit.Gate.valid, decide_eq_true_eq] at hg_valid
            simp only [pureGateToDMOp, evalDMOp, hacc u hg_valid, OracleCircuit.Gate.eval,
              OracleCircuit.lookup, List.getD_eq_getElem?_getD]
        | conj u v =>
            simp only [OracleCircuit.Gate.valid, decide_eq_true_eq] at hg_valid
            simp only [pureGateToDMOp, evalDMOp, hacc u hg_valid.1, hacc v hg_valid.2,
              OracleCircuit.Gate.eval, OracleCircuit.lookup, List.getD_eq_getElem?_getD]
        | oracle us => exact (hg_pure us rfl).elim
      simp only [List.map_cons, evalDMGates, OracleCircuit.evalGates, hbit]
      refine ih (acc ++ [g.eval emptyOracle z acc]) (dmAcc ++ [g.eval emptyOracle z acc])
        (by simp [hlen]; omega)
        (by rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega)]
            simpa [List.getD_eq_getElem?_getD] using hf)
        (by rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega)]
            simpa [List.getD_eq_getElem?_getD] using ht)
        (fun i hi => by
          rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega)]
          simpa [List.getD_eq_getElem?_getD] using hinp i hi)
        (fun j hj => by
          simp only [List.length_append, List.length_singleton] at hj
          by_cases hlt : j < acc.length
          · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega),
              List.getD_eq_getElem?_getD, List.getElem?_append_left hlt]
            simpa [List.getD_eq_getElem?_getD] using hacc j hlt
          · have hjeq : j = acc.length := by omega
            subst hjeq
            have hidx : n + 4 + acc.length = dmAcc.length := hlen.symm
            rw [hidx, List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _),
              Nat.sub_self, List.getElem?_cons_zero, Option.getD_some,
              List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _),
              Nat.sub_self, List.getElem?_cons_zero, Option.getD_some])
        (fun j hj => by
          have hv := hval (j + 1) (Nat.succ_lt_succ hj)
          simp only [List.getElem_cons_succ, List.length_append, List.length_singleton] at hv ⊢
          have heq : acc.length + 1 + j = acc.length + (j + 1) := by omega
          rw [heq]; exact hv)

/-- Compile any pure, well-formed `OracleCircuit.Circuit` into a `CoCircuit C.varCount`. -/
def oracleCircuitToCoCircuit (C : OracleCircuit.Circuit) (hwf : C.WellFormed)
    (hpure : ∀ g ∈ C.gates, ∀ us, g ≠ .oracle us) : CoCircuit C.varCount where
  witnesses := 1
  circuit := {
    inputs := C.varCount + 1
    gates := constPreambleGates C.varCount ++ C.gates.map (pureGateToDMOp C.varCount)
    output := C.varCount + 4 + C.output
  }
  wf := by
    have hlen : (constPreambleGates C.varCount ++ C.gates.map (pureGateToDMOp C.varCount)).length =
        3 + C.gates.length := by simp [constPreambleGates]; omega
    refine ⟨by dsimp only; rw [hlen]; have := hwf.1; omega, fun j hj => ?_⟩
    rw [hlen] at hj
    by_cases h3 : j < 3
    · rw [List.getElem_append_left (by simp [constPreambleGates]; omega)]
      interval_cases j
      · simp [constPreambleGates, DMOp.valid]
      · simp [constPreambleGates, DMOp.valid]
      · simp [constPreambleGates, DMOp.valid]; omega
    · rw [List.getElem_append_right (by simp [constPreambleGates]; omega)]
      simp only [constPreambleGates, List.length_cons, List.length_nil, List.getElem_map]
      have hsub : j - 3 < C.gates.length := by omega
      have hval := hwf.2 ⟨j - 3, hsub⟩
      have hno := hpure C.gates[j - 3] (List.getElem_mem hsub)
      cases hg : C.gates[j - 3] with
      | falsum | verum => simp [pureGateToDMOp, DMOp.valid]; omega
      | input i =>
          rw [hg] at hval; simp only [OracleCircuit.Gate.valid, decide_eq_true_eq] at hval
          simp [pureGateToDMOp, DMOp.valid]; omega
      | neg u =>
          rw [hg] at hval; simp only [OracleCircuit.Gate.valid, decide_eq_true_eq] at hval
          simp [pureGateToDMOp, DMOp.valid]; omega
      | conj u v =>
          rw [hg] at hval; simp only [OracleCircuit.Gate.valid, decide_eq_true_eq] at hval
          simp [pureGateToDMOp, DMOp.valid]; omega
      | oracle us => exact (hno us hg).elim
  inputs_eq := rfl

/-- Exact semantic preservation: `oracleCircuitToCoCircuit C` agrees with `evalPure C` on every
`C.varCount`-bit word `z`. -/
theorem oracleCircuitToCoCircuit_eval (C : OracleCircuit.Circuit) (hwf : C.WellFormed)
    (hpure : ∀ g ∈ C.gates, ∀ us, g ≠ .oracle us) {z : Word} (hz : z.length = C.varCount) :
    (oracleCircuitToCoCircuit C hwf hpure).eval z = evalPure C z := by
  apply Bool.eq_iff_iff.mpr
  rw [CoCircuit.eval_eq_true_iff]
  have hev_all : ∀ (w : Word) (hw : w.length = 1),
      (oracleCircuitToCoCircuit C hwf hpure).circuit.eval (padWord C.varCount z ++ w) =
        evalPure C z := by
    intro w hw
    have hsplit : w = [w[0]'(by omega)] := by
      cases w with
      | nil => cases hw
      | cons b tl => cases tl with | nil => rfl | cons _ _ => cases hw
    set b := w[0]'(by omega)
    have hpad : padWord C.varCount z = z := padWord_of_length hz
    have hlen : (z ++ w).length = C.varCount + 1 := by simp [hz, hw]
    simp only [DMCircuit.eval, oracleCircuitToCoCircuit, hpad, padWord_of_length hlen,
      evalDMGates_append]
    rw [evalDMGates_constPreamble_exact (z ++ w) C.varCount hlen]
    have hgb : (z ++ w).getD C.varCount false = b := by
      rw [hsplit, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hz,
        Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
    rw [hgb, hsplit]
    set dm0 := z ++ [b] ++ [!b, false, true]
    have hdm0_len : dm0.length = C.varCount + 4 + ([] : Word).length := by
      simp [dm0, hz]
    have hdm0_f : dm0.getD (C.varCount + 2) false = false := by
      have hidx : C.varCount + 2 = (z ++ [b]).length + 1 := by simp [hz]
      rw [hidx, List.getD_eq_getElem?_getD]
      simp only [dm0, List.getElem?_append_right (Nat.le_add_right _ _),
        Nat.add_sub_cancel_left]
      rfl
    have hdm0_t : dm0.getD (C.varCount + 3) false = true := by
      have hidx : C.varCount + 3 = (z ++ [b]).length + 2 := by simp [hz]
      rw [hidx, List.getD_eq_getElem?_getD]
      simp only [dm0, List.getElem?_append_right (Nat.le_add_right _ _),
        Nat.add_sub_cancel_left]
      rfl
    have hdm0_inp : ∀ i < C.varCount, dm0.getD i false = z.getD i false := by
      intro i hi
      simp only [dm0, List.append_assoc, List.getD_eq_getElem?_getD,
        List.getElem?_append_left (by omega : i < z.length)]
    have hres := (evalDMGates_pureGates C.varCount z b hz C.gates [] dm0 hdm0_len hdm0_f hdm0_t
      hdm0_inp (fun _ h => absurd h (Nat.not_lt_zero _))
      (fun j hj => ⟨by simpa using hwf.2 ⟨j, hj⟩,
        fun us => hpure C.gates[j] (List.getElem_mem hj) us⟩)).2
    have hores_len : (OracleCircuit.evalGates emptyOracle z C.gates []).length = C.gates.length := by
      have haux : ∀ (gs : List OracleCircuit.Gate) (acc : Word),
          (OracleCircuit.evalGates emptyOracle z gs acc).length = acc.length + gs.length := by
        intro gs; induction gs with
        | nil => intro acc; simp [OracleCircuit.evalGates]
        | cons g gs' ih' =>
            intro acc; simp [OracleCircuit.evalGates, ih']; omega
      simpa using haux C.gates []
    have hout_lt : C.output < (OracleCircuit.evalGates emptyOracle z C.gates []).length := by
      rw [hores_len]; exact hwf.1
    rw [hres C.output hout_lt]
    rfl
  constructor
  · intro hall; have := hall [false] rfl; rwa [hev_all [false] rfl] at this
  · intro h w hw; rwa [hev_all w hw]

/-- Exact size of `oracleCircuitToCoCircuit C`: `C.varCount + C.gates.length + 4`. -/
theorem oracleCircuitToCoCircuit_size (C : OracleCircuit.Circuit) (hwf : C.WellFormed)
    (hpure : ∀ g ∈ C.gates, ∀ us, g ≠ .oracle us) :
    (oracleCircuitToCoCircuit C hwf hpure).size = C.varCount + C.gates.length + 4 := by
  simp only [oracleCircuitToCoCircuit, CoCircuit.size, constPreambleGates,
    List.length_append, List.length_cons, List.length_nil, List.length_map]
  omega

/-- **Strict Deduction of Live `AvoidAndIntuitionisticBounds` (`circuitRefuteSearch`):**
Any `CoCircuit` refuter valid against size `S(n) + 4` strictly refutes every pure well-formed
`OracleCircuit.Circuit` of gate count `≤ S(n) - n` (strictly generalizing deterministic
`OracleCircuit` refutation in `AvoidAndIntuitionisticBounds`). -/
theorem coCircuit_refuter_deduces_oracleCircuit_refuter {L : Word → Bool} {S : Nat → Nat}
    {n : Nat} {C : OracleCircuit.Circuit} (hwf : C.WellFormed) (hvar : C.varCount = n)
    (hpure : ∀ g ∈ C.gates, ∀ us, g ≠ .oracle us) (hsz : n + C.gates.length + 4 ≤ S n)
    (hRef : ∀ D : CoCircuit n, D.size ≤ S n → ∃ w : Word, w.length = n ∧ D.eval w ≠ L w) :
    ∃ w : Word, w.length = n ∧ evalPure C w ≠ L w := by
  subst hvar
  let D := oracleCircuitToCoCircuit C hwf hpure
  have hDsz : D.size ≤ S C.varCount := by
    rw [oracleCircuitToCoCircuit_size]; exact hsz
  obtain ⟨w, hw, hne⟩ := hRef D hDsz
  refine ⟨w, hw, ?_⟩
  rwa [← oracleCircuitToCoCircuit_eval C hwf hpure hw]

/-- **Strict Deduction of Live `IS12PolyTimeWitnessing` (`is12_derivation_extracts_pv1_refuter`):**
Every derivation in the live feasible fragment `IS12Gen true cutSig pm` of a bounded existential
formula `∃ y ≤ t(x), φ(x, y)` (for arbitrary bounded `φ`, including `CoCircuit` error formulas
`Error_L(n, D, y)`) extracts BOTH a Cobham `PV₁` function `g` AND a clocked `BinaryMachine`
polynomial-time transducer (`BMPolyTimeFn`) witnessing `φ` on every natural-number encoding `x`. -/
theorem is12_derivation_extracts_pv1_refuter {cutSig : Bool} {pm : PindMode}
    {t : PV1Term false 1} {φ : BussForm 2}
    (π : IS12Gen true cutSig pm [] (.exB t φ)) :
    ∃ (g : PV1Func false 1) (f : Word → Word),
      BMPolyTimeFn f ∧
      (∀ x : Nat,
        let y := evalPV1Pure g (fun _ => x)
        bitsToNat (f (natToBits x)) = y ∧
        y ≤ evalTermPure (fun _ => x) t ∧
        Sat (consEnv y (fun _ => x)) φ) := by
  obtain ⟨g, hg⟩ := is12_feasible_existence_property π
  refine ⟨g, fun w => natToBits (evalPV1Pure g (fun _ => bitsToNat w)),
    pv1_unary_to_bmPolyTimeFn g, fun x => ?_⟩
  simp only [bitsToNat_natToBits]
  exact ⟨trivial, (hg (fun _ => x)).1, (hg (fun _ => x)).2⟩

/-- **Concrete `IS¹₂` Witnessing-to-Refuter Adequacy Bridge (`IS12CoCircuitLBProof`):**
An `IS¹₂` derivation `π : IS12Gen true cutSig pm [] (.exB t φ)` whose formula `φ` faithfully
represents `CoCircuit` disagreement against `L` on inputs `D.encode` (`n ≥ n₀`,
`D.size ≤ 2^(n^δ)`) unconditionally yields a polynomial-time `BinaryMachine` transducer `f`
(`BMPolyTimeFn f`) refuting every such `CoCircuit`. -/
structure IS12CoCircuitLBProof (L : Word → Bool) (δ : ℝ) (n₀ : Nat) : Type where
  -- Cut-signature flag of the `IS12Gen` derivation.
  cutSig : Bool
  -- `PIND` mode of the `IS12Gen` derivation.
  pm : PindMode
  -- Bounding `PV₁` term on counterexample witnesses.
  boundTerm : PV1Term false 1
  -- Bounded formula asserting `CoCircuit` error against `L`.
  errorForm : BussForm 2
  -- Concrete `IS¹₂` sequent derivation of `∀ x, ∃ y ≤ boundTerm(x), errorForm(x, y)`.
  deriv : IS12Gen true cutSig pm [] (.exB boundTerm errorForm)
  -- Standard-model adequacy: on every encoded `(1ⁿ, D)` (with trailing sentinel bit `true` for
  -- injective little-endian `bitsToNat` representation) with `n ≥ n₀` and `D.size ≤ 2^(n^δ)`,
  -- every witness `y` satisfying `errorForm` decodes via `natToBits` to an `n`-bit word refuting `D`
  -- against `L`.
  adequate : ∀ (n : Nat), n₀ ≤ n → ∀ (D : CoCircuit n),
    (D.size : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) ^ δ) →
    ∀ y : Nat, Sat (consEnv y (fun _ => bitsToNat (D.encode ++ [true]))) errorForm →
      let w := (natToBits y).take n ++ List.replicate (n - (natToBits y).length) false
      w.length = n ∧ D.eval w ≠ L w

/-- Every `IS12CoCircuitLBProof L δ n₀` extracts an explicit `BMPolyTimeFn` polynomial-time
refuter against `coNSIZE[2^(n^δ)]` via `PNP.IS12PolyTimeWitnessing`. -/
theorem is12_coCircuit_lb_extracts_bm_refuter {L : Word → Bool} {δ : ℝ} {n₀ : Nat}
    (P : IS12CoCircuitLBProof L δ n₀) :
    ∃ f : Word → Word, BMPolyTimeFn f ∧
      ∀ (n : Nat), n₀ ≤ n → ∀ D : CoCircuit n,
        (D.size : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) ^ δ) →
        let raw := f (D.encode ++ [true])
        let w := raw.take n ++ List.replicate (n - raw.length) false
        w.length = n ∧ D.eval w ≠ L w := by
  obtain ⟨g, hg⟩ := is12_feasible_existence_property P.deriv
  refine ⟨fun w => natToBits (evalPV1Pure g (fun _ => bitsToNat w)),
    pv1_unary_to_bmPolyTimeFn g, fun n hn D hsz => ?_⟩
  exact P.adequate n hn D hsz _ (hg (fun _ => bitsToNat (D.encode ++ [true]))).2

end PNP.CLO25CoNondetCircuitRefuterCore
