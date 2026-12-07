/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Oracle Boolean Circuits, `MCSP^A`, Oracle-Free DNF Upper Bounds, and Oracle-Independent Shannon Counting

This module builds the circuit and meta-complexity foundation for the formalization of
Eric Allender, Dhiraj Holden, and Valentine Kabanets, *"The Minimum Oracle Circuit Size Problem"*,
*Computational Complexity* **26**(2):469–496 (2017), `doi:10.1007/s00037-016-0124-0`.

## Main Components

1. **Binary words, prefix-free codecs, and truth tables (Section 1).**
   Defines binary strings `Word := List Bool`, arbitrary Boolean oracles `Oracle := Word → Bool`,
   the empty oracle `emptyOracle`, unary prefix codecs `unary`/`parseUnary`, LSB-first binary
   encodings `bitsOf`/`bitsVal`, the equivalence `finToBitsEquiv : Fin (2 ^ m) ≃ (Fin m → Bool)`,
   truth-table codecs `encodeTT`/`decodeTT`, and the self-delimiting `MCSP^A` instance codec
   `encodeMCSP`/`decodeMCSP`.
2. **Concrete DAG oracle Boolean circuits (Section 2).**
   Defines `OracleGate` with constant, input, `not`, `and`, `or`, and arbitrary-fan-in
   `oracleGate (wires : List Nat)` (costing `wires.length + 1` in `OracleGate.size`), acyclic
   indexed DAGs `OracleCircuit m`, well-formedness `OracleCircuit.WellFormed`, evaluation
   `evalOracleCircuit`, oracle-independence for oracle-free circuits, and `replaceOracleWithFalse`.
3. **The Minimum Oracle Circuit Size Problem `MCSP^A` (Section 3).**
   Defines `HasOracleCircuit`, `OracleMCSPPair`, and `OracleMCSP`, proving monotonicity in the
   size threshold (`oracleMCSPPair_mono_size`) and inclusion of plain `MCSP^∅` inside `MCSP^A` for
   every oracle `A` (`oracleMCSP_empty_subset`).
4. **Single-oracle-gate prefix circuits and oracle-free DNF triviality (Section 4).**
   Constructs `prefixOracleCircuit` (one oracle gate on a fixed prefix followed by `m` input wires,
   size `pref.length + 2 * m + 3`), `sliceOracleCircuit` (size `2 * m + 1` for an `m`-bit oracle
   slice), `finiteSupportCircuit` (size `≤ 2 * m + 2 + (m + 1) * as.length`), and `dnfCircuit`,
   proving `ahk17_lupanov_dnf_upper_bound` and `ahk17_trivial_large_threshold`: every `m`-variable
   truth table belongs to `MCSP^A` once `s ≥ trivialSize m = (2 * m + 2) * 2 ^ m + 2`.
5. **Token-stream encoding, 1-token-per-step evaluation, and oracle-independent Shannon counting
   (Section 5).**
   Encodes every well-formed `OracleCircuit m` of size `≤ s` injectively into
   `Fin (3 * s + 1) → Fin (m + s + 10)`, proves exact completeness and soundness of the
   1-token-per-step evaluator `evalTokenVec` (`hasOracleCircuit_iff_exists_tokenVec`), yielding
   computable decidability of `HasOracleCircuit`, and proves `ahk17_oracle_shannon_counting`,
   `ahk17_oracle_shannon_lower_bound` (for every oracle `A`, even undecidable, and every `m ≥ 5`
   and `s` with `m * (3 * s + 1) < 2 ^ m`, there is a truth table outside `MCSP^A`), and the
   quantitative density bound `ahk17_almost_all_functions_oracle_hard`.
-/

set_option autoImplicit false

namespace PNP.AHK17OracleCircuitAndMCSPCore

/-! ## Section 1: Binary Words, Prefix-Free Codecs, and Truth Tables -/

/-- Binary strings over `{false, true}`. -/
abbrev Word := List Bool

/-- Arbitrary Boolean decision oracle mapping binary words to Booleans. -/
abbrev Oracle := Word → Bool

/-- The everywhere-false empty oracle `∅`. -/
def emptyOracle : Oracle := fun _ => false

/-- Unary self-delimiting encoding of a natural number: `k` copies of `true` followed by `false`. -/
def unary (k : Nat) : Word := List.replicate k true ++ [false]

/-- Length of `unary k` is `k + 1`. -/
@[simp] theorem unary_length (k : Nat) : (unary k).length = k + 1 := by
  simp [unary]

/-- Parse a leading unary-encoded natural number and return the remaining suffix. -/
def parseUnary : Word → Option (Nat × Word)
  | [] => none
  | false :: rest => some (0, rest)
  | true :: rest =>
      match parseUnary rest with
      | some (k, tail) => some (k + 1, tail)
      | none => none

/-- `parseUnary` is a left inverse to `unary` followed by any suffix. -/
@[simp] theorem parseUnary_unary (k : Nat) (rest : Word) :
    parseUnary (unary k ++ rest) = some (k, rest) := by
  induction k with
  | zero => simp [unary, parseUnary]
  | succ k ih =>
      simp only [unary, List.replicate_succ, List.cons_append, parseUnary]
      rw [show List.replicate k true ++ [false] ++ rest = unary k ++ rest from rfl, ih]

/-- Soundness of `parseUnary`: successful parsing reconstructs the original word. -/
theorem parseUnary_sound {w rest : Word} {k : Nat}
    (h : parseUnary w = some (k, rest)) : w = unary k ++ rest := by
  induction w generalizing k rest with
  | nil => simp [parseUnary] at h
  | cons b bs ih =>
      cases b with
      | false =>
          simp only [parseUnary, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          rfl
      | true =>
          simp only [parseUnary] at h
          cases hp : parseUnary bs with
          | none => rw [hp] at h; cases h
          | some p =>
              rw [hp] at h
              simp only [Option.some.injEq, Prod.mk.injEq] at h
              rcases h with ⟨rfl, rfl⟩
              have hbs := ih hp
              simp [unary, List.replicate_succ, hbs]

/-- LSB-first `m`-bit binary representation of a natural number `i`. -/
def bitsOf : Nat → Nat → Word
  | 0, _ => []
  | m + 1, i => (i % 2 == 1) :: bitsOf m (i / 2)

/-- Natural-number value of an LSB-first binary word. -/
def bitsVal : Word → Nat
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * bitsVal bs

/-- `bitsOf m i` has length exactly `m`. -/
@[simp] theorem bitsOf_length (m i : Nat) : (bitsOf m i).length = m := by
  induction m generalizing i with
  | zero => rfl
  | succ m ih => simp [bitsOf, ih]

/-- Evaluating `bitsOf m i` recovers `i % 2 ^ m`. -/
theorem bitsVal_bitsOf (m i : Nat) : bitsVal (bitsOf m i) = i % 2 ^ m := by
  induction m generalizing i with
  | zero => simp [bitsOf, bitsVal, Nat.mod_one]
  | succ m ih =>
      simp only [bitsOf, bitsVal, ih]
      rw [pow_succ', Nat.mod_mul]
      rcases Nat.mod_two_eq_zero_or_one i with h | h <;> simp [h]

/-- Evaluating `bitsOf m i` recovers `i` whenever `i < 2 ^ m`. -/
theorem bitsVal_bitsOf_of_lt {m i : Nat} (hi : i < 2 ^ m) : bitsVal (bitsOf m i) = i := by
  rw [bitsVal_bitsOf, Nat.mod_eq_of_lt hi]

/-- `bitsVal w` is strictly below `2 ^ w.length`. -/
theorem bitsVal_lt (w : Word) : bitsVal w < 2 ^ w.length := by
  induction w with
  | nil => simp [bitsVal]
  | cons b bs ih =>
      simp only [bitsVal, List.length_cons, pow_succ]
      cases b <;> simp <;> omega

/-- Encoding `bitsVal w` back into `w.length` bits recovers `w`. -/
theorem bitsOf_bitsVal (w : Word) : bitsOf w.length (bitsVal w) = w := by
  induction w with
  | nil => rfl
  | cons b bs ih =>
      simp only [List.length_cons, bitsVal, bitsOf]
      cases b
      · simp [ih]
      · have h1 : (1 + 2 * bitsVal bs) % 2 = 1 := by omega
        have h2 : (1 + 2 * bitsVal bs) / 2 = bitsVal bs := by omega
        simp [h1, h2, ih]

/-- Extract the `j`-th bit of a natural number `i`. -/
def bitAtNat (i j : Nat) : Bool := (i / 2 ^ j) % 2 == 1

/-- Convert an index `i : Fin (2 ^ m)` into an `m`-variable Boolean assignment. -/
def finToBits (m : Nat) (i : Fin (2 ^ m)) : Fin m → Bool :=
  fun j => bitAtNat i.val j.val

/-- Convert an `m`-variable Boolean assignment into its LSB-first index in `Fin (2 ^ m)`. -/
def bitsToFin (m : Nat) (x : Fin m → Bool) : Fin (2 ^ m) :=
  ⟨bitsVal (List.ofFn x), by simpa using bitsVal_lt (List.ofFn x)⟩

/-- Helper relating `bitsOf` indexing to `bitAtNat`. -/
theorem getElem_bitsOf {m i j : Nat} (hj : j < m) :
    (bitsOf m i)[j]'(by rw [bitsOf_length]; exact hj) = bitAtNat i j := by
  induction m generalizing i j with
  | zero => omega
  | succ m ih =>
      cases j with
      | zero => simp [bitsOf, bitAtNat]
      | succ j =>
          simp only [bitsOf, List.getElem_cons_succ]
          rw [ih (by omega)]
          simp only [bitAtNat, pow_succ', Nat.div_div_eq_div_mul]

/-- `List.ofFn (finToBits m i)` equals `bitsOf m i.val`. -/
theorem ofFn_finToBits (m : Nat) (i : Fin (2 ^ m)) :
    List.ofFn (finToBits m i) = bitsOf m i.val := by
  apply List.ext_getElem
  · simp
  · intro j h1 h2
    have hjm : j < m := by simpa using h1
    simp only [List.getElem_ofFn, finToBits]
    exact (getElem_bitsOf hjm).symm

/-- `bitsToFin` is a left inverse to `finToBits`. -/
theorem bitsToFin_finToBits (m : Nat) (i : Fin (2 ^ m)) :
    bitsToFin m (finToBits m i) = i := by
  apply Fin.ext
  simp only [bitsToFin, ofFn_finToBits]
  exact bitsVal_bitsOf_of_lt i.isLt

/-- `finToBits` is a left inverse to `bitsToFin`. -/
theorem finToBits_bitsToFin (m : Nat) (x : Fin m → Bool) :
    finToBits m (bitsToFin m x) = x := by
  funext j
  have hlen : (List.ofFn x).length = m := List.length_ofFn
  have h1 : bitsOf m (bitsVal (List.ofFn x)) = List.ofFn x := by
    simpa [hlen] using bitsOf_bitsVal (List.ofFn x)
  have hget : (bitsOf m (bitsVal (List.ofFn x)))[j.val]'(by rw [bitsOf_length]; exact j.isLt) =
      (List.ofFn x)[j.val]'(by rw [hlen]; exact j.isLt) := by
    simp [h1]
  rw [getElem_bitsOf j.isLt] at hget
  simpa [finToBits, bitsToFin] using hget

/-- Canonical bijection between `Fin (2 ^ m)` and `m`-bit Boolean assignments `Fin m → Bool`. -/
def finToBitsEquiv (m : Nat) : Fin (2 ^ m) ≃ (Fin m → Bool) where
  toFun := finToBits m
  invFun := bitsToFin m
  left_inv := bitsToFin_finToBits m
  right_inv := finToBits_bitsToFin m

/-- Encode an `m`-variable Boolean function as its `2 ^ m`-bit truth table. -/
def encodeTT (m : Nat) (f : (Fin m → Bool) → Bool) : Word :=
  List.ofFn fun i : Fin (2 ^ m) => f (finToBits m i)

/-- Decode a truth-table word `T` into an `m`-variable Boolean function (padding with `false`). -/
def decodeTT (m : Nat) (T : Word) : (Fin m → Bool) → Bool :=
  fun x => T.getD (bitsToFin m x).val false

/-- The length of `encodeTT m f` is `2 ^ m`. -/
@[simp] theorem encodeTT_length (m : Nat) (f : (Fin m → Bool) → Bool) :
    (encodeTT m f).length = 2 ^ m := by
  simp [encodeTT]

/-- Decoding `encodeTT m f` recovers `f` exactly. -/
@[simp] theorem decodeTT_encodeTT (m : Nat) (f : (Fin m → Bool) → Bool) :
    decodeTT m (encodeTT m f) = f := by
  funext x
  simp only [decodeTT, encodeTT, List.getD_eq_getElem?_getD]
  have hlt : (bitsToFin m x).val < (List.ofFn fun i : Fin (2 ^ m) => f (finToBits m i)).length := by
    simp
  rw [List.getElem?_eq_getElem hlt]
  simp [finToBits_bitsToFin]

/-- Re-encoding `decodeTT m T` recovers `T` whenever `T.length = 2 ^ m`. -/
theorem encodeTT_decodeTT {m : Nat} {T : Word} (hT : T.length = 2 ^ m) :
    encodeTT m (decodeTT m T) = T := by
  apply List.ext_getElem
  · simp [hT]
  · intro j h1 h2
    simp only [encodeTT, List.getElem_ofFn, decodeTT, List.getD_eq_getElem?_getD]
    have hidx : (bitsToFin m (finToBits m ⟨j, by simpa using h1⟩)).val = j := by
      rw [bitsToFin_finToBits]
    rw [hidx, List.getElem?_eq_getElem h2]
    rfl

/-- `encodeTT m` is injective on `m`-variable Boolean functions. -/
theorem encodeTT_injective (m : Nat) : Function.Injective (encodeTT m) := by
  intro f g h
  have := congrArg (decodeTT m) h
  simpa using this

/-- Self-delimiting binary encoding of an `MCSP^A` instance `(m, T, s)`:
`unary m ++ unary s ++ T`, where `T` is a `2 ^ m`-bit truth table. -/
def encodeMCSP (m : Nat) (T : Word) (s : Nat) : Word :=
  unary m ++ unary s ++ T

/-- Decode a raw binary word into an `MCSP^A` triple `(m, T, s)`, checking `T.length = 2 ^ m`. -/
def decodeMCSP (w : Word) : Option (Nat × Word × Nat) :=
  match parseUnary w with
  | none => none
  | some (m, rest1) =>
      match parseUnary rest1 with
      | none => none
      | some (s, T) =>
          if T.length == 2 ^ m then some (m, T, s) else none

/-- `decodeMCSP` inverts `encodeMCSP` whenever `T.length = 2 ^ m`. -/
theorem decodeMCSP_encodeMCSP {m s : Nat} {T : Word} (hT : T.length = 2 ^ m) :
    decodeMCSP (encodeMCSP m T s) = some (m, T, s) := by
  unfold decodeMCSP encodeMCSP
  rw [List.append_assoc, parseUnary_unary]
  dsimp only
  rw [parseUnary_unary]
  simp [hT]

/-- Whenever `decodeMCSP w = some (m, T, s)`, `T.length = 2 ^ m` and `w = encodeMCSP m T s`. -/
theorem decodeMCSP_sound {w T : Word} {m s : Nat}
    (h : decodeMCSP w = some (m, T, s)) :
    T.length = 2 ^ m ∧ w = encodeMCSP m T s := by
  unfold decodeMCSP at h
  cases h1 : parseUnary w with
  | none => rw [h1] at h; cases h
  | some p1 =>
      rcases p1 with ⟨m', rest1⟩
      rw [h1] at h
      dsimp only at h
      cases h2 : parseUnary rest1 with
      | none => rw [h2] at h; cases h
      | some p2 =>
          rcases p2 with ⟨s', T'⟩
          rw [h2] at h
          dsimp only at h
          split at h
          · next hlen =>
              simp only [Option.some.injEq, Prod.mk.injEq] at h
              rcases h with ⟨hm_eq, hT_eq, hs_eq⟩
              subst hm_eq hT_eq hs_eq
              have hlen' : T'.length = 2 ^ m' := by simpa using hlen
              refine ⟨hlen', ?_⟩
              rw [parseUnary_sound h1, parseUnary_sound h2, encodeMCSP, List.append_assoc]
          · cases h

/-! ## Section 2: Concrete DAG Oracle Boolean Circuits -/

/-- A single gate in an acyclic oracle Boolean circuit. -/
inductive OracleGate where
  -- Constant Boolean gate emitting `b`.
  | constGate (b : Bool)
  -- Input wire reading variable `idx`.
  | inputGate (idx : Nat)
  -- Unary negation of wire `w`.
  | notGate (w : Nat)
  -- Binary conjunction of wires `w₁` and `w₂`.
  | andGate (w₁ w₂ : Nat)
  -- Binary disjunction of wires `w₁` and `w₂`.
  | orGate (w₁ w₂ : Nat)
  -- Arbitrary-fan-in oracle gate querying `A` on the bitstring of `wires`.
  | oracleGate (wires : List Nat)
  deriving DecidableEq, Repr

/-- Size of a single gate: standard gates have size `1`, and an oracle gate of fan-in `k`
has size `k + 1` (counting the gate and all `k` input query wires). -/
def OracleGate.size : OracleGate → Nat
  | .constGate _ => 1
  | .inputGate _ => 1
  | .notGate _ => 1
  | .andGate _ _ => 1
  | .orGate _ _ => 1
  | .oracleGate wires => wires.length + 1

/-- Every gate has size at least `1`. -/
theorem OracleGate.size_pos (g : OracleGate) : 1 ≤ g.size := by
  cases g <;> simp [OracleGate.size]

/-- Boolean test checking whether a gate contains no oracle query. -/
def OracleGate.isOracleFree : OracleGate → Bool
  | .oracleGate _ => false
  | _ => true

/-- Well-formedness of a gate positioned at index `idx` inside an `m`-input DAG circuit:
input indices lie below `m`, and every internal wire refers strictly to an earlier gate `< idx`. -/
def OracleGate.WellFormed (m idx : Nat) : OracleGate → Prop
  | .constGate _ => True
  | .inputGate j => j < m
  | .notGate w => w < idx
  | .andGate w₁ w₂ => w₁ < idx ∧ w₂ < idx
  | .orGate w₁ w₂ => w₁ < idx ∧ w₂ < idx
  | .oracleGate wires => ∀ w ∈ wires, w < idx

/-- Concrete acyclic `m`-input oracle Boolean circuit given as a list of gates and an output wire. -/
structure OracleCircuit (m : Nat) where
  -- Topologically ordered sequence of circuit gates.
  gates : List OracleGate
  -- Index of the designated output wire.
  output : Nat
  deriving DecidableEq, Repr

/-- Total size of an oracle circuit, defined as the sum of its gate sizes. -/
def OracleCircuit.size {m : Nat} (C : OracleCircuit m) : Nat :=
  (C.gates.map OracleGate.size).sum

/-- The number of gates in a circuit never exceeds its size. -/
theorem OracleCircuit.gates_length_le_size {m : Nat} (C : OracleCircuit m) :
    C.gates.length ≤ C.size := by
  unfold OracleCircuit.size
  induction C.gates with
  | nil => simp
  | cons g gs ih =>
      have hg := g.size_pos
      simp only [List.length_cons, List.map_cons, List.sum_cons]
      omega

/-- A circuit is well-formed when every gate satisfies `OracleGate.WellFormed` at its topological
index and its output wire is valid (either `0` for an empty circuit or `< gates.length`). -/
def OracleCircuit.WellFormed {m : Nat} (C : OracleCircuit m) : Prop :=
  ((C.gates = [] ∧ C.output = 0) ∨ C.output < C.gates.length) ∧
  ∀ (i : Nat) (hi : i < C.gates.length), C.gates[i].WellFormed m i

/-- In any well-formed circuit, the output index is at most `C.size`. -/
theorem OracleCircuit.output_le_size {m : Nat} {C : OracleCircuit m} (hC : C.WellFormed) :
    C.output ≤ C.size := by
  have hlen := C.gates_length_le_size
  rcases hC.1 with ⟨_, h0⟩ | hlt
  · omega
  · omega

/-- Evaluate a single gate given oracle `A`, input assignment `x`, and earlier gate values `prev`. -/
def evalGate {m : Nat} (A : Oracle) (x : Fin m → Bool) (prev : List Bool) : OracleGate → Bool
  | .constGate b => b
  | .inputGate j => if h : j < m then x ⟨j, h⟩ else false
  | .notGate w => !(prev.getD w false)
  | .andGate w₁ w₂ => prev.getD w₁ false && prev.getD w₂ false
  | .orGate w₁ w₂ => prev.getD w₁ false || prev.getD w₂ false
  | .oracleGate wires => A (wires.map fun w => prev.getD w false)

/-- Evaluate a list of gates sequentially, extending the accumulated wire-value table `acc`. -/
def evalGatesRec {m : Nat} (A : Oracle) (x : Fin m → Bool) :
    List OracleGate → List Bool → List Bool
  | [], acc => acc
  | g :: gs, acc => evalGatesRec A x gs (acc ++ [evalGate A x acc g])

/-- Evaluate an `m`-input oracle circuit `C` under oracle `A` on assignment `x`. -/
def evalOracleCircuit {m : Nat} (A : Oracle) (C : OracleCircuit m) (x : Fin m → Bool) : Bool :=
  (evalGatesRec A x C.gates []).getD C.output false

/-- Evaluating `gs` extends `acc` by `gs.length` wire values. -/
@[simp] theorem evalGatesRec_length {m : Nat} (A : Oracle) (x : Fin m → Bool)
    (gs : List OracleGate) (acc : List Bool) :
    (evalGatesRec A x gs acc).length = acc.length + gs.length := by
  induction gs generalizing acc with
  | nil => simp [evalGatesRec]
  | cons g gs ih =>
      simp only [evalGatesRec, ih, List.length_append, List.length_cons, List.length_nil]
      omega

/-- Sequential composition law for `evalGatesRec`. -/
theorem evalGatesRec_append {m : Nat} (A : Oracle) (x : Fin m → Bool)
    (gs₁ gs₂ : List OracleGate) (acc : List Bool) :
    evalGatesRec A x (gs₁ ++ gs₂) acc = evalGatesRec A x gs₂ (evalGatesRec A x gs₁ acc) := by
  induction gs₁ generalizing acc with
  | nil => rfl
  | cons g gs₁ ih => simp [evalGatesRec, ih]

/-- Appending further gates never alters the evaluated values of earlier wires. -/
theorem evalGatesRec_getD_of_lt {m : Nat} (A : Oracle) (x : Fin m → Bool)
    (gs : List OracleGate) (acc : List Bool) {w : Nat} (hw : w < acc.length) :
    (evalGatesRec A x gs acc).getD w false = acc.getD w false := by
  induction gs generalizing acc with
  | nil => rfl
  | cons g gs ih =>
      have hw' : w < (acc ++ [evalGate A x acc g]).length := by simp; omega
      rw [evalGatesRec, ih (acc ++ [evalGate A x acc g]) hw']
      simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hw]

/-- Evaluating a single appended gate places its value at index `acc.length`. -/
theorem evalGatesRec_singleton_last {m : Nat} (A : Oracle) (x : Fin m → Bool)
    (g : OracleGate) (acc : List Bool) :
    (evalGatesRec A x [g] acc).getD acc.length false = evalGate A x acc g := by
  simp [evalGatesRec, List.getD_eq_getElem?_getD]

/-- Boolean predicate asserting that a circuit contains no oracle gates. -/
def OracleCircuit.isOracleFree {m : Nat} (C : OracleCircuit m) : Bool :=
  C.gates.all OracleGate.isOracleFree

/-- Oracle-free gates evaluate identically under every pair of oracles. -/
theorem evalGate_oracleFree_indep {m : Nat} (A B : Oracle) (x : Fin m → Bool)
    (prev : List Bool) {g : OracleGate} (hg : g.isOracleFree = true) :
    evalGate A x prev g = evalGate B x prev g := by
  cases g <;> simp [OracleGate.isOracleFree, evalGate] at hg ⊢

/-- Oracle-free gate lists evaluate identically under every pair of oracles. -/
theorem evalGatesRec_oracleFree_indep {m : Nat} (A B : Oracle) (x : Fin m → Bool)
    (gs : List OracleGate) (acc : List Bool) (hgs : gs.all OracleGate.isOracleFree = true) :
    evalGatesRec A x gs acc = evalGatesRec B x gs acc := by
  induction gs generalizing acc with
  | nil => rfl
  | cons g gs ih =>
      simp only [List.all_cons, Bool.and_eq_true] at hgs
      simp only [evalGatesRec, evalGate_oracleFree_indep A B x acc hgs.1]
      exact ih (acc ++ [evalGate B x acc g]) hgs.2

/-- Oracle-free circuits compute the exact same Boolean function under every oracle. -/
theorem evalOracleCircuit_oracleFree_indep {m : Nat} (A B : Oracle) (C : OracleCircuit m)
    (hC : C.isOracleFree = true) :
    evalOracleCircuit A C = evalOracleCircuit B C := by
  funext x
  unfold evalOracleCircuit
  rw [evalGatesRec_oracleFree_indep A B x C.gates [] hC]

/-- Replace every oracle gate with `constGate false`. -/
def OracleGate.replaceOracleWithFalse : OracleGate → OracleGate
  | .oracleGate _ => .constGate false
  | g => g

/-- Replace every oracle gate in a circuit with `constGate false`, preserving well-formedness
and never increasing circuit size. -/
def OracleCircuit.replaceOracleWithFalse {m : Nat} (C : OracleCircuit m) : OracleCircuit m where
  gates := C.gates.map OracleGate.replaceOracleWithFalse
  output := C.output

/-- `replaceOracleWithFalse` never increases the size of a gate. -/
theorem OracleGate.size_replaceOracleWithFalse_le (g : OracleGate) :
    g.replaceOracleWithFalse.size ≤ g.size := by
  cases g <;> simp [OracleGate.replaceOracleWithFalse, OracleGate.size]

/-- `replaceOracleWithFalse` never increases the size of a circuit. -/
theorem OracleCircuit.size_replaceOracleWithFalse_le {m : Nat} (C : OracleCircuit m) :
    C.replaceOracleWithFalse.size ≤ C.size := by
  unfold OracleCircuit.size OracleCircuit.replaceOracleWithFalse
  dsimp only
  induction C.gates with
  | nil => simp
  | cons g gs ih =>
      simp only [List.map_cons, List.sum_cons]
      have hg := g.size_replaceOracleWithFalse_le
      omega

/-- `replaceOracleWithFalse` always produces an oracle-free circuit. -/
theorem OracleCircuit.replaceOracleWithFalse_isOracleFree {m : Nat} (C : OracleCircuit m) :
    C.replaceOracleWithFalse.isOracleFree = true := by
  unfold OracleCircuit.isOracleFree OracleCircuit.replaceOracleWithFalse
  dsimp only
  induction C.gates with
  | nil => simp
  | cons g gs ih =>
      cases g <;> simp [OracleGate.replaceOracleWithFalse, OracleGate.isOracleFree, ih]

/-- `replaceOracleWithFalse` preserves circuit well-formedness. -/
theorem OracleCircuit.wellFormed_replaceOracleWithFalse {m : Nat} {C : OracleCircuit m}
    (hC : C.WellFormed) : C.replaceOracleWithFalse.WellFormed := by
  constructor
  · rcases hC.1 with ⟨h0, ho⟩ | hlt
    · left; exact ⟨by simp [OracleCircuit.replaceOracleWithFalse, h0], ho⟩
    · right; simpa [OracleCircuit.replaceOracleWithFalse] using hlt
  · intro i hi
    have hi' : i < C.gates.length := by simpa [OracleCircuit.replaceOracleWithFalse] using hi
    have hg := hC.2 i hi'
    simp only [OracleCircuit.replaceOracleWithFalse, List.getElem_map]
    cases hgi : C.gates[i] <;> rw [hgi] at hg
    · simp [OracleGate.replaceOracleWithFalse, OracleGate.WellFormed]
    · simpa [OracleGate.replaceOracleWithFalse, OracleGate.WellFormed] using hg
    · simpa [OracleGate.replaceOracleWithFalse, OracleGate.WellFormed] using hg
    · simpa [OracleGate.replaceOracleWithFalse, OracleGate.WellFormed] using hg
    · simpa [OracleGate.replaceOracleWithFalse, OracleGate.WellFormed] using hg
    · simp [OracleGate.replaceOracleWithFalse, OracleGate.WellFormed]

/-- Under any oracle `A`, evaluating `C.replaceOracleWithFalse` matches `C` under `emptyOracle`. -/
theorem evalOracleCircuit_replaceOracleWithFalse {m : Nat} (A : Oracle) (C : OracleCircuit m) :
    evalOracleCircuit A C.replaceOracleWithFalse = evalOracleCircuit emptyOracle C := by
  have haux : ∀ (x : Fin m → Bool) (gs : List OracleGate) (acc : List Bool),
      evalGatesRec A x (gs.map OracleGate.replaceOracleWithFalse) acc =
        evalGatesRec emptyOracle x gs acc := by
    intro x gs
    induction gs with
    | nil => intro acc; rfl
    | cons g gs ih =>
        intro acc
        simp only [List.map_cons, evalGatesRec]
        have hg : evalGate A x acc g.replaceOracleWithFalse = evalGate emptyOracle x acc g := by
          cases g <;> rfl
        rw [hg]
        exact ih _
  funext x
  unfold evalOracleCircuit OracleCircuit.replaceOracleWithFalse
  dsimp only
  rw [haux x C.gates []]

/-! ## Section 3: The Minimum Oracle Circuit Size Problem (`MCSP^A`) -/

/-- `HasOracleCircuit A m f s` holds iff there is a well-formed `m`-input `A`-oracle circuit
of size at most `s` computing `f`. -/
def HasOracleCircuit (A : Oracle) (m : Nat) (f : (Fin m → Bool) → Bool) (s : Nat) : Prop :=
  ∃ C : OracleCircuit m, C.WellFormed ∧ C.size ≤ s ∧ evalOracleCircuit A C = f

/-- Pair-form `MCSP^A` predicate on a truth table `T` of length `2 ^ m` and size threshold `s`. -/
def OracleMCSPPair (A : Oracle) (m : Nat) (T : Word) (s : Nat) : Prop :=
  T.length = 2 ^ m ∧ HasOracleCircuit A m (decodeTT m T) s

/-- Language-form Minimum Oracle Circuit Size Problem `MCSP^A` on self-delimiting binary words. -/
def OracleMCSP (A : Oracle) (w : Word) : Prop :=
  match decodeMCSP w with
  | some (m, T, s) => OracleMCSPPair A m T s
  | none => False

/-- `HasOracleCircuit` is monotone in the size threshold `s`. -/
theorem hasOracleCircuit_mono_size {A : Oracle} {m s₁ s₂ : Nat} {f : (Fin m → Bool) → Bool}
    (hs : s₁ ≤ s₂) (h : HasOracleCircuit A m f s₁) : HasOracleCircuit A m f s₂ := by
  rcases h with ⟨C, hwf, hsz, hev⟩
  exact ⟨C, hwf, Nat.le_trans hsz hs, hev⟩

/-- `OracleMCSPPair` is monotone in the size threshold `s`. -/
theorem oracleMCSPPair_mono_size {A : Oracle} {m s₁ s₂ : Nat} {T : Word}
    (hs : s₁ ≤ s₂) (h : OracleMCSPPair A m T s₁) : OracleMCSPPair A m T s₂ :=
  ⟨h.1, hasOracleCircuit_mono_size hs h.2⟩

/-- Any function computable with `emptyOracle` in size `s` is computable with every oracle `A`
in size `≤ s`. -/
theorem hasOracleCircuit_empty_subset {A : Oracle} {m s : Nat} {f : (Fin m → Bool) → Bool}
    (h : HasOracleCircuit emptyOracle m f s) : HasOracleCircuit A m f s := by
  rcases h with ⟨C, hwf, hsz, hev⟩
  refine ⟨C.replaceOracleWithFalse, C.wellFormed_replaceOracleWithFalse hwf,
    Nat.le_trans C.size_replaceOracleWithFalse_le hsz, ?_⟩
  rw [evalOracleCircuit_replaceOracleWithFalse, hev]

/-- Plain `MCSP^∅` is contained in `MCSP^A` for every oracle `A`. -/
theorem oracleMCSP_empty_subset (A : Oracle) {w : Word}
    (h : OracleMCSP emptyOracle w) : OracleMCSP A w := by
  unfold OracleMCSP at h ⊢
  cases hd : decodeMCSP w with
  | none => rw [hd] at h; exact h
  | some t =>
      rcases t with ⟨m, T, s⟩
      rw [hd] at h
      exact ⟨h.1, hasOracleCircuit_empty_subset h.2⟩

/-- Characterization of `OracleMCSP A` on canonical encodings `encodeMCSP m T s`. -/
theorem oracleMCSP_encodeMCSP_iff {A : Oracle} {m s : Nat} {T : Word} (hT : T.length = 2 ^ m) :
    OracleMCSP A (encodeMCSP m T s) ↔ HasOracleCircuit A m (decodeTT m T) s := by
  unfold OracleMCSP
  rw [decodeMCSP_encodeMCSP hT]
  exact ⟨fun h => h.2, fun h => ⟨hT, h⟩⟩

/-! ## Section 4: Single-Oracle-Gate Prefix Circuits and Oracle-Free DNF Triviality -/

/-- Helper: evaluating `k` consecutive input gates starting from `acc` appends the first `k`
coordinates of `x`. -/
private theorem evalGatesRec_inputGates {m : Nat} (A : Oracle) (x : Fin m → Bool)
    (acc : List Bool) (k : Nat) (hk : k ≤ m) :
    evalGatesRec A x ((List.range k).map OracleGate.inputGate) acc =
      acc ++ List.ofFn fun j : Fin k => x ⟨j.val, by omega⟩ := by
  induction k with
  | zero => simp [evalGatesRec]
  | succ k ih =>
      rw [List.range_succ, List.map_append, evalGatesRec_append, ih (by omega)]
      simp only [List.map_cons, List.map_nil, evalGatesRec, evalGate, show k < m by omega,
        ↓reduceDIte]
      rw [List.append_assoc]
      congr 1
      apply List.ext_getElem
      · simp
      · intro j hj1 hj2
        have hjk_le : j < k + 1 := by simpa using hj2
        by_cases hjk : j < k
        · rw [List.getElem_append_left (by simpa using hjk)]
          simp only [List.getElem_ofFn]
        · have hjeq : j = k := by omega
          subst hjeq
          rw [List.getElem_append_right (by simp)]
          simp only [List.length_ofFn, Nat.sub_self, List.getElem_cons_zero, List.getElem_ofFn]

/-- Build a well-formed single-oracle-gate circuit computing `x ↦ A (pref ++ List.ofFn x)`:
gate `0` is `false`, gate `1` is `true`, gates `2 .. m + 1` are the `m` inputs, and gate `m + 2`
queries `A` on `pref` followed by the `m` input wires. -/
def prefixOracleCircuit (m : Nat) (pref : Word) : OracleCircuit m where
  gates :=
    [OracleGate.constGate false, OracleGate.constGate true] ++
    (List.range m).map OracleGate.inputGate ++
    [OracleGate.oracleGate (pref.map (fun b => if b then 1 else 0) ++ List.range' 2 m)]
  output := m + 2

/-- The exact size of `prefixOracleCircuit m pref` is `pref.length + 2 * m + 3`. -/
theorem prefixOracleCircuit_size (m : Nat) (pref : Word) :
    (prefixOracleCircuit m pref).size = pref.length + 2 * m + 3 := by
  unfold OracleCircuit.size prefixOracleCircuit
  have hrange : ((List.range m).map OracleGate.inputGate |>.map OracleGate.size).sum = m := by
    rw [List.map_map]
    have : (OracleGate.size ∘ OracleGate.inputGate) = fun _ => 1 := by funext _; rfl
    rw [this]
    simp
  simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, OracleGate.size, List.length_append, List.length_map,
    List.length_range', hrange]
  omega

/-- `prefixOracleCircuit m pref` is well-formed. -/
theorem prefixOracleCircuit_wellFormed (m : Nat) (pref : Word) :
    (prefixOracleCircuit m pref).WellFormed := by
  have hlen : (prefixOracleCircuit m pref).gates.length = m + 3 := by
    simp only [prefixOracleCircuit, List.length_append, List.length_map, List.length_range,
      List.length_cons, List.length_nil]
    omega
  constructor
  · right; rw [hlen]; simp [prefixOracleCircuit]
  · intro i hi
    have hi' : i < m + 3 := by rwa [hlen] at hi
    change ([OracleGate.constGate false, OracleGate.constGate true] ++
      (List.range m).map OracleGate.inputGate ++
      [OracleGate.oracleGate (pref.map (fun b => if b then 1 else 0) ++ List.range' 2 m)])[i]'(by
        simpa [prefixOracleCircuit] using hi) |>.WellFormed m i
    by_cases h0 : i = 0
    · subst h0; simp [OracleGate.WellFormed]
    · by_cases h1 : i = 1
      · subst h1; simp [OracleGate.WellFormed]
      · by_cases hm : i < m + 2
        · have hlt1 : i < ([OracleGate.constGate false, OracleGate.constGate true] ++
              (List.range m).map OracleGate.inputGate).length := by simp; omega
          rw [List.getElem_append_left hlt1]
          rw [List.getElem_append_right (by simp; omega)]
          simp [OracleGate.WellFormed]
          omega
        · have hi_eq : i = m + 2 := by omega
          subst hi_eq
          have hge : ([OracleGate.constGate false, OracleGate.constGate true] ++
              (List.range m).map OracleGate.inputGate).length ≤ m + 2 := by simp
          rw [List.getElem_append_right hge]
          have hsub : m + 2 - ([OracleGate.constGate false, OracleGate.constGate true] ++
              (List.range m).map OracleGate.inputGate).length = 0 := by simp
          simp only [hsub, List.getElem_cons_zero, OracleGate.WellFormed, List.mem_append,
            List.mem_map, List.mem_range']
          intro w hw
          rcases hw with ⟨b, _, rfl⟩ | ⟨k, hk, rfl⟩
          · cases b <;> simp
          · omega

/-- Evaluating `prefixOracleCircuit m pref` under oracle `A` computes `x ↦ A (pref ++ List.ofFn x)`. -/
theorem evalOracleCircuit_prefixOracleCircuit (A : Oracle) (m : Nat) (pref : Word)
    (x : Fin m → Bool) :
    evalOracleCircuit A (prefixOracleCircuit m pref) x = A (pref ++ List.ofFn x) := by
  have hbase : evalGatesRec A x
      ([OracleGate.constGate false, OracleGate.constGate true] ++
        (List.range m).map OracleGate.inputGate) [] =
      [false, true] ++ List.ofFn x := by
    rw [evalGatesRec_append]
    have hc : evalGatesRec A x [OracleGate.constGate false, OracleGate.constGate true] [] =
        [false, true] := by simp [evalGatesRec, evalGate]
    rw [hc]
    simpa using evalGatesRec_inputGates A x [false, true] m (le_refl m)
  unfold evalOracleCircuit prefixOracleCircuit
  dsimp only
  rw [evalGatesRec_append, hbase]
  have hlen : ([false, true] ++ List.ofFn x).length = m + 2 := by
    simp only [List.length_append, List.length_cons, List.length_nil, List.length_ofFn]; omega
  rw [← hlen, evalGatesRec_singleton_last]
  simp only [evalGate, List.map_append]
  congr 1
  congr 1
  · induction pref with
    | nil => simp
    | cons b bs ihp =>
        cases b
        · simp only [List.map_cons, Bool.false_eq_true, ↓reduceIte, List.getD_eq_getElem?_getD,
            List.cons_append, List.getElem?_cons_zero, Option.getD_some]
          exact congrArg (false :: ·) ihp
        · simp only [List.map_cons, ↓reduceIte, List.getD_eq_getElem?_getD,
            List.cons_append, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]
          exact congrArg (true :: ·) ihp
  · apply List.ext_getElem
    · simp
    · intro j hj1 hj2
      have hjm : j < m := by simpa using hj2
      simp only [List.getElem_map, List.getElem_range', List.getElem_ofFn,
        List.getD_eq_getElem?_getD, Nat.one_mul]
      have hlt : 2 + j < ([false, true] ++ List.ofFn x).length := by simp; omega
      rw [List.getElem?_eq_getElem hlt]
      rw [List.getElem_append_right (by simp)]
      simp

/-- Direct `m`-input single-oracle-gate slice circuit computing `x ↦ A (List.ofFn x)` in size
exactly `2 * m + 1` (`m` input gates plus `1` oracle gate of fan-in `m`). -/
def sliceOracleCircuit (m : Nat) : OracleCircuit m where
  gates := (List.range m).map OracleGate.inputGate ++ [OracleGate.oracleGate (List.range m)]
  output := m

/-- The exact size of `sliceOracleCircuit m` is `2 * m + 1`. -/
theorem sliceOracleCircuit_size (m : Nat) : (sliceOracleCircuit m).size = 2 * m + 1 := by
  unfold OracleCircuit.size sliceOracleCircuit
  have hrange : ((List.range m).map OracleGate.inputGate |>.map OracleGate.size).sum = m := by
    rw [List.map_map]
    have : (OracleGate.size ∘ OracleGate.inputGate) = fun _ => 1 := by funext _; rfl
    rw [this]
    simp
  simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, OracleGate.size, List.length_range, hrange]
  omega

/-- `sliceOracleCircuit m` is well-formed. -/
theorem sliceOracleCircuit_wellFormed (m : Nat) : (sliceOracleCircuit m).WellFormed := by
  have hlen : (sliceOracleCircuit m).gates.length = m + 1 := by simp [sliceOracleCircuit]
  constructor
  · right; rw [hlen]; simp [sliceOracleCircuit]
  · intro i hi
    have hi' : i < m + 1 := by rwa [hlen] at hi
    change ((List.range m).map OracleGate.inputGate ++
      [OracleGate.oracleGate (List.range m)])[i]'(by simpa [sliceOracleCircuit] using hi) |>.WellFormed m i
    by_cases hm : i < m
    · have hlt : i < ((List.range m).map OracleGate.inputGate).length := by simpa using hm
      rw [List.getElem_append_left hlt]
      simp [OracleGate.WellFormed, hm]
    · have hieq : i = m := by omega
      subst i
      have hge : ((List.range m).map OracleGate.inputGate).length ≤ m := by simp
      rw [List.getElem_append_right hge]
      simp [OracleGate.WellFormed]

/-- `sliceOracleCircuit m` computes the `m`-bit oracle slice `x ↦ A (List.ofFn x)`. -/
theorem evalOracleCircuit_sliceOracleCircuit (A : Oracle) (m : Nat) (x : Fin m → Bool) :
    evalOracleCircuit A (sliceOracleCircuit m) x = A (List.ofFn x) := by
  unfold evalOracleCircuit sliceOracleCircuit
  dsimp only
  rw [evalGatesRec_append]
  have h1 : evalGatesRec A x ((List.range m).map OracleGate.inputGate) [] = List.ofFn x := by
    simpa using evalGatesRec_inputGates A x [] m (le_refl m)
  rw [h1]
  have hlen : (List.ofFn x).length = m := List.length_ofFn
  have hlast := evalGatesRec_singleton_last A x (OracleGate.oracleGate (List.range m)) (List.ofFn x)
  rw [hlen] at hlast
  rw [hlast]
  simp only [evalGate]
  congr 1
  apply List.ext_getElem
  · simp
  · intro j hj1 hj2
    have hjm : j < m := by simpa using hj2
    simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn, List.getD_eq_getElem?_getD]
    rw [List.getElem?_eq_getElem (by simpa using hjm)]
    simp

/-- Every `m`-bit slice of an oracle `A` has an `A`-oracle circuit of size `2 * m + 1`. -/
theorem single_oracle_gate_slice_upper_bound (A : Oracle) (m : Nat) :
    HasOracleCircuit A m (fun x => A (List.ofFn x)) (2 * m + 1) :=
  ⟨sliceOracleCircuit m, sliceOracleCircuit_wellFormed m,
   le_of_eq (sliceOracleCircuit_size m),
   funext (evalOracleCircuit_sliceOracleCircuit A m)⟩

/-- Base literal gates for oracle-free DNF construction:
`0 .. m - 1` are `x_j`, `m .. 2m - 1` are `¬x_j`, `2m` is `true`, and `2m + 1` is `false`. -/
def dnfBaseGates (m : Nat) : List OracleGate :=
  (List.range m).map OracleGate.inputGate ++
  (List.range m).map OracleGate.notGate ++
  [OracleGate.constGate true, OracleGate.constGate false]

/-- Length of `dnfBaseGates m` is `2 * m + 2`. -/
@[simp] theorem dnfBaseGates_length (m : Nat) : (dnfBaseGates m).length = 2 * m + 2 := by
  simp [dnfBaseGates]; omega

/-- All gates in `dnfBaseGates m` are oracle-free. -/
theorem dnfBaseGates_oracleFree (m : Nat) :
    (dnfBaseGates m).all OracleGate.isOracleFree = true := by
  simp [dnfBaseGates, OracleGate.isOracleFree]

/-- Size sum of `dnfBaseGates m` is `2 * m + 2`. -/
theorem dnfBaseGates_size (m : Nat) :
    ((dnfBaseGates m).map OracleGate.size).sum = 2 * m + 2 := by
  have h1 : ((List.range m).map OracleGate.inputGate |>.map OracleGate.size).sum = m := by
    rw [List.map_map]; simp [Function.comp_def, OracleGate.size]
  have h2 : ((List.range m).map OracleGate.notGate |>.map OracleGate.size).sum = m := by
    rw [List.map_map]; simp [Function.comp_def, OracleGate.size]
  simp only [dnfBaseGates, List.map_append, List.sum_append, h1, h2, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, OracleGate.size]
  omega

/-- Evaluated wire values of `dnfBaseGates m` on assignment `x`. -/
def dnfBaseVals {m : Nat} (x : Fin m → Bool) : List Bool :=
  List.ofFn x ++ List.ofFn (fun j => !x j) ++ [true, false]

/-- Length of `dnfBaseVals x` is `2 * m + 2`. -/
@[simp] theorem dnfBaseVals_length {m : Nat} (x : Fin m → Bool) :
    (dnfBaseVals x).length = 2 * m + 2 := by
  simp [dnfBaseVals]; omega

/-- Evaluating `dnfBaseGates m` yields `dnfBaseVals x`. -/
theorem evalGatesRec_dnfBaseGates {m : Nat} (A : Oracle) (x : Fin m → Bool) :
    evalGatesRec A x (dnfBaseGates m) [] = dnfBaseVals x := by
  have hnots : ∀ (k : Nat) (hk : k ≤ m),
      evalGatesRec A x ((List.range k).map OracleGate.notGate) (List.ofFn x) =
        List.ofFn x ++ List.ofFn fun j : Fin k => !x ⟨j.val, by omega⟩ := by
    intro k
    induction k with
    | zero => intro _; simp [evalGatesRec]
    | succ k ih =>
        intro hk
        rw [List.range_succ, List.map_append, evalGatesRec_append, ih (by omega)]
        simp only [List.map_cons, List.map_nil, evalGatesRec, evalGate]
        have hget : (List.ofFn x ++ List.ofFn fun j : Fin k => !x ⟨j.val, by omega⟩).getD k false =
            x ⟨k, by omega⟩ := by
          simp only [List.getD_eq_getElem?_getD]
          rw [List.getElem?_append_left (by simp; omega)]
          rw [List.getElem?_eq_getElem (by simp; omega)]
          simp
        rw [hget, List.append_assoc]
        congr 1
        apply List.ext_getElem
        · simp
        · intro j hj1 hj2
          have hjk_le : j < k + 1 := by simpa using hj2
          by_cases hjk : j < k
          · rw [List.getElem_append_left (by simpa using hjk)]
            simp only [List.getElem_ofFn]
          · have hjeq : j = k := by omega
            subst hjeq
            rw [List.getElem_append_right (by simp)]
            simp only [List.length_ofFn, Nat.sub_self, List.getElem_cons_zero, List.getElem_ofFn]
  unfold dnfBaseGates dnfBaseVals
  rw [evalGatesRec_append, evalGatesRec_append]
  have h1 : evalGatesRec A x ((List.range m).map OracleGate.inputGate) [] = List.ofFn x := by
    simpa using evalGatesRec_inputGates A x [] m (le_refl m)
  rw [h1]
  have h2 : evalGatesRec A x ((List.range m).map OracleGate.notGate) (List.ofFn x) =
      List.ofFn x ++ List.ofFn (fun j => !x j) := by
    simpa using hnots m (le_refl m)
  rw [h2]
  simp [evalGatesRec, evalGate]

/-- Append `k` conjunction gates matching the first `k` coordinates of target assignment `a`
starting from running wire `curWire` at gate offset `base`. -/
def mintermGatesAux (m : Nat) (a : Fin m → Bool) :
    (k : Nat) → k ≤ m → (base curWire : Nat) → List OracleGate × Nat
  | 0, _, _, curWire => ([], curWire)
  | k + 1, hk, base, curWire =>
      let litWire := if a ⟨k, hk⟩ then k else m + k
      let g := OracleGate.andGate curWire litWire
      let rest := mintermGatesAux m a k (Nat.le_of_succ_le hk) (base + 1) base
      (g :: rest.1, rest.2)

/-- Length of `mintermGatesAux` is `k`. -/
theorem mintermGatesAux_length (m : Nat) (a : Fin m → Bool) (k : Nat) (hk : k ≤ m)
    (base curWire : Nat) :
    (mintermGatesAux m a k hk base curWire).1.length = k := by
  induction k generalizing base curWire with
  | zero => rfl
  | succ k ih =>
      simp [mintermGatesAux, ih]

/-- Output wire bound for `mintermGatesAux`. -/
theorem mintermGatesAux_out_lt (m : Nat) (a : Fin m → Bool) (k : Nat) (hk : k ≤ m)
    (base curWire : Nat) (hcur : curWire < base) :
    (mintermGatesAux m a k hk base curWire).2 < base + k := by
  induction k generalizing base curWire with
  | zero => simpa [mintermGatesAux] using hcur
  | succ k ih =>
      have h := ih (Nat.le_of_succ_le hk) (base + 1) base (by omega)
      simp only [mintermGatesAux]
      omega

/-- All gates in `mintermGatesAux` are oracle-free and have size `1`. -/
theorem mintermGatesAux_oracleFree_and_size (m : Nat) (a : Fin m → Bool) (k : Nat) (hk : k ≤ m)
    (base curWire : Nat) :
    (mintermGatesAux m a k hk base curWire).1.all OracleGate.isOracleFree = true ∧
    ((mintermGatesAux m a k hk base curWire).1.map OracleGate.size).sum = k := by
  induction k generalizing base curWire with
  | zero => simp [mintermGatesAux]
  | succ k ih =>
      rcases ih (Nat.le_of_succ_le hk) (base + 1) base with ⟨hfree, hsz⟩
      simp [mintermGatesAux, OracleGate.isOracleFree, OracleGate.size, hfree, hsz]
      omega

/-- Every gate emitted by `mintermGatesAux` is well-formed when `2 * m ≤ base` and `curWire < base`. -/
theorem mintermGatesAux_wellFormed (m : Nat) (a : Fin m → Bool) (k : Nat) (hk : k ≤ m)
    (base curWire : Nat) (hbase : 2 * m ≤ base) (hcur : curWire < base) :
    ∀ (i : Nat) (hi : i < (mintermGatesAux m a k hk base curWire).1.length),
      (mintermGatesAux m a k hk base curWire).1[i].WellFormed m (base + i) := by
  induction k generalizing base curWire with
  | zero => intro i hi; simp [mintermGatesAux] at hi
  | succ k ih =>
      intro i hi
      cases i with
      | zero =>
          simp only [mintermGatesAux, List.getElem_cons_zero, Nat.add_zero, OracleGate.WellFormed]
          refine ⟨hcur, ?_⟩
          cases a ⟨k, hk⟩ <;> simp <;> omega
      | succ i =>
          have hi' : i < (mintermGatesAux m a k (Nat.le_of_succ_le hk) (base + 1) base).1.length := by
            simpa [mintermGatesAux] using hi
          have h := ih (Nat.le_of_succ_le hk) (base + 1) base (by omega) (by omega) i hi'
          simpa [mintermGatesAux, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h

/-- Exact semantic evaluation of `mintermGatesAux` on any table extending `dnfBaseVals x`. -/
theorem evalGatesRec_mintermGatesAux {m : Nat} (A : Oracle) (x a : Fin m → Bool)
    (k : Nat) (hk : k ≤ m) (acc : List Bool) (curWire : Nat)
    (hcur : curWire < acc.length)
    (hbase : 2 * m + 2 ≤ acc.length)
    (hpref : ∀ w < 2 * m + 2, acc.getD w false = (dnfBaseVals x).getD w false) :
    let res := mintermGatesAux m a k hk acc.length curWire
    (evalGatesRec A x res.1 acc).getD res.2 false =
      (acc.getD curWire false && decide (∀ j : Fin m, j.val < k → x j = a j)) := by
  induction k generalizing acc curWire with
  | zero =>
      simp [mintermGatesAux, evalGatesRec]
  | succ k ih =>
      dsimp only [mintermGatesAux]
      simp only [evalGatesRec]
      let litWire := if a ⟨k, hk⟩ then k else m + k
      let g := OracleGate.andGate curWire litWire
      let acc' := acc ++ [evalGate A x acc g]
      have hlen' : acc'.length = acc.length + 1 := by simp [acc']
      have hcur' : acc.length < acc'.length := by omega
      have hbase' : 2 * m + 2 ≤ acc'.length := by omega
      have hpref' : ∀ w < 2 * m + 2, acc'.getD w false = (dnfBaseVals x).getD w false := by
        intro w hw
        have hw' : w < acc.length := by omega
        have : acc'.getD w false = acc.getD w false := by
          simp [acc', List.getD_eq_getElem?_getD, List.getElem?_append_left hw']
        rw [this, hpref w hw]
      have hrec := ih (Nat.le_of_succ_le hk) acc' acc.length hcur' hbase' hpref'
      rw [← hlen']
      dsimp only at hrec
      rw [hrec]
      have hacc_last : acc'.getD acc.length false = evalGate A x acc g := by
        simp [acc', List.getD_eq_getElem?_getD]
      rw [hacc_last]
      have hlit : acc.getD litWire false = decide (x ⟨k, hk⟩ = a ⟨k, hk⟩) := by
        have hlt : litWire < 2 * m + 2 := by
          dsimp only [litWire]
          cases a ⟨k, hk⟩ <;> simp <;> omega
        rw [hpref litWire hlt]
        dsimp only [litWire, dnfBaseVals]
        cases ha : a ⟨k, hk⟩
        · simp only [Bool.false_eq_true, ↓reduceIte, List.getD_eq_getElem?_getD]
          rw [List.getElem?_append_left (by simp; omega)]
          rw [List.getElem?_append_right (by simp)]
          have hsub : m + k - (List.ofFn x).length = k := by simp
          rw [hsub, List.getElem?_eq_getElem (by simp; omega)]
          simp
        · simp only [↓reduceIte, List.getD_eq_getElem?_getD]
          rw [List.getElem?_append_left (by simp; omega)]
          rw [List.getElem?_append_left (by simp; omega)]
          rw [List.getElem?_eq_getElem (by simp; omega)]
          simp
      simp only [g, evalGate, hlit, Bool.and_assoc]
      congr 1
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      constructor
      · rintro ⟨hk_eq, hlt_eq⟩ j hj
        by_cases hjk : j.val < k
        · exact hlt_eq j hjk
        · have hjeq : j = ⟨k, hk⟩ := Fin.ext (show j.val = k by omega)
          simpa [hjeq] using hk_eq
      · intro hall
        exact ⟨hall ⟨k, hk⟩ (show (⟨k, hk⟩ : Fin m).val < k + 1 by simp),
          fun j hj => hall j (by omega)⟩

/-- Append minterm disjunction gates for a finite list of assignments `as`, starting at gate offset
`base` with running disjunction wire `accWire`. -/
def finiteSupportAux (m : Nat) :
    List (Fin m → Bool) → (base accWire : Nat) → List OracleGate × Nat
  | [], _, accWire => ([], accWire)
  | a :: rest, base, accWire =>
      let mt := mintermGatesAux m a m (le_refl m) base (2 * m)
      let orIdx := base + m
      let orG := OracleGate.orGate accWire mt.2
      let tail := finiteSupportAux m rest (orIdx + 1) orIdx
      (mt.1 ++ [orG] ++ tail.1, tail.2)

/-- Length of `finiteSupportAux m as base accWire` is `(m + 1) * as.length`. -/
theorem finiteSupportAux_length (m : Nat) (as : List (Fin m → Bool)) (base accWire : Nat) :
    (finiteSupportAux m as base accWire).1.length = (m + 1) * as.length := by
  induction as generalizing base accWire with
  | nil => simp [finiteSupportAux]
  | cons a rest ih =>
      simp only [finiteSupportAux, List.length_append, List.length_cons, List.length_nil,
        mintermGatesAux_length, ih]
      ring

/-- Output wire bound for `finiteSupportAux`. -/
theorem finiteSupportAux_out_lt (m : Nat) (as : List (Fin m → Bool)) (base accWire : Nat)
    (hacc : accWire < base) :
    (finiteSupportAux m as base accWire).2 < base + (m + 1) * as.length := by
  induction as generalizing base accWire with
  | nil => simpa [finiteSupportAux] using hacc
  | cons a rest ih =>
      have h := ih (base + m + 1) (base + m) (by omega)
      simp only [finiteSupportAux, List.length_cons]
      have hmul : (m + 1) * (rest.length + 1) = m + 1 + (m + 1) * rest.length := by ring
      omega

/-- All gates in `finiteSupportAux` are oracle-free and have size sum `(m + 1) * as.length`. -/
theorem finiteSupportAux_oracleFree_and_size (m : Nat) (as : List (Fin m → Bool))
    (base accWire : Nat) :
    (finiteSupportAux m as base accWire).1.all OracleGate.isOracleFree = true ∧
    ((finiteSupportAux m as base accWire).1.map OracleGate.size).sum = (m + 1) * as.length := by
  induction as generalizing base accWire with
  | nil => simp [finiteSupportAux]
  | cons a rest ih =>
      rcases mintermGatesAux_oracleFree_and_size m a m (le_refl m) base (2 * m) with ⟨hf1, hs1⟩
      rcases ih (base + m + 1) (base + m) with ⟨hf2, hs2⟩
      simp only [finiteSupportAux, List.all_append, List.all_cons, List.all_nil, Bool.and_true,
        OracleGate.isOracleFree, hf1, hf2, List.map_append, List.sum_append, List.map_cons,
        List.map_nil, List.sum_cons, List.sum_nil, OracleGate.size, hs1, hs2, List.length_cons]
      exact ⟨trivial, by ring⟩

/-- Every gate emitted by `finiteSupportAux` is well-formed when `2 * m + 2 ≤ base` and `accWire < base`. -/
theorem finiteSupportAux_wellFormed (m : Nat) (as : List (Fin m → Bool)) (base accWire : Nat)
    (hbase : 2 * m + 2 ≤ base) (hacc : accWire < base) :
    ∀ (i : Nat) (hi : i < (finiteSupportAux m as base accWire).1.length),
      (finiteSupportAux m as base accWire).1[i].WellFormed m (base + i) := by
  induction as generalizing base accWire with
  | nil => intro i hi; simp [finiteSupportAux] at hi
  | cons a rest ih =>
      intro i hi
      simp only [finiteSupportAux] at hi ⊢
      have hmt_len : (mintermGatesAux m a m (le_refl m) base (2 * m)).1.length = m :=
        mintermGatesAux_length m a m (le_refl m) base (2 * m)
      by_cases h1 : i < m
      · rw [List.getElem_append_left (by simp [hmt_len]; omega)]
        rw [List.getElem_append_left (by simp [hmt_len]; omega)]
        exact mintermGatesAux_wellFormed m a m (le_refl m) base (2 * m) (by omega) (by omega) i
          (by simpa [hmt_len] using h1)
      · by_cases h2 : i = m
        · subst i
          rw [List.getElem_append_left (by simp [hmt_len])]
          rw [List.getElem_append_right (by simp [hmt_len])]
          simp only [hmt_len, Nat.sub_self, List.getElem_cons_zero, OracleGate.WellFormed]
          exact ⟨by omega, mintermGatesAux_out_lt m a m (le_refl m) base (2 * m) (by omega)⟩
        · rw [List.getElem_append_right (by simp [hmt_len]; omega)]
          have hi' : i - (m + 1) < (finiteSupportAux m rest (base + m + 1) (base + m)).1.length := by
            simp only [List.length_append, hmt_len, List.length_cons, List.length_nil] at hi
            omega
          have h := ih (base + m + 1) (base + m) (by omega) (by omega) (i - (m + 1)) hi'
          have hsub : i - ((mintermGatesAux m a m (le_refl m) base (2 * m)).1 ++
              [OracleGate.orGate accWire (mintermGatesAux m a m (le_refl m) base (2 * m)).2]).length =
              i - (m + 1) := by
            simp [hmt_len]
          have hidx : base + m + 1 + (i - (m + 1)) = base + i := by omega
          rw [hidx] at h
          simp only [hsub]
          exact h

/-- Semantic evaluation of `finiteSupportAux` on any prefix extending `dnfBaseVals x`. -/
theorem evalGatesRec_finiteSupportAux {m : Nat} (A : Oracle) (x : Fin m → Bool)
    (as : List (Fin m → Bool)) (acc : List Bool) (accWire : Nat)
    (hacc : accWire < acc.length)
    (hbase : 2 * m + 2 ≤ acc.length)
    (hpref : ∀ w < 2 * m + 2, acc.getD w false = (dnfBaseVals x).getD w false) :
    let res := finiteSupportAux m as acc.length accWire
    (evalGatesRec A x res.1 acc).getD res.2 false =
      (acc.getD accWire false || decide (x ∈ as)) := by
  induction as generalizing acc accWire with
  | nil => simp [finiteSupportAux, evalGatesRec]
  | cons a rest ih =>
      dsimp only [finiteSupportAux]
      rw [evalGatesRec_append, evalGatesRec_append]
      let mt := mintermGatesAux m a m (le_refl m) acc.length (2 * m)
      let acc1 := evalGatesRec A x mt.1 acc
      have hlen1 : acc1.length = acc.length + m := by
        simp [acc1, mt, mintermGatesAux_length]
      let orG := OracleGate.orGate accWire mt.2
      let acc2 := evalGatesRec A x [orG] acc1
      have hlen2 : acc2.length = acc.length + m + 1 := by
        simp [acc2, hlen1]
      have hpref2 : ∀ w < 2 * m + 2, acc2.getD w false = (dnfBaseVals x).getD w false := by
        intro w hw
        have hw1 : w < acc1.length := by omega
        have hw0 : w < acc.length := by omega
        calc acc2.getD w false
            = acc1.getD w false := evalGatesRec_getD_of_lt A x [orG] acc1 hw1
          _ = acc.getD w false := evalGatesRec_getD_of_lt A x mt.1 acc hw0
          _ = (dnfBaseVals x).getD w false := hpref w hw
      have hrec := ih acc2 (acc.length + m) (by omega) (by omega) hpref2
      dsimp only at hrec
      rw [hlen2] at hrec
      change (evalGatesRec A x (finiteSupportAux m rest (acc.length + m + 1) (acc.length + m)).1 acc2).getD
        (finiteSupportAux m rest (acc.length + m + 1) (acc.length + m)).2 false = _
      rw [hrec]
      have hor_val : acc2.getD (acc.length + m) false = evalGate A x acc1 orG := by
        have hlast := evalGatesRec_singleton_last A x orG acc1
        rwa [hlen1] at hlast
      rw [hor_val]
      simp only [orG, evalGate]
      have hacc1_acc : acc1.getD accWire false = acc.getD accWire false :=
        evalGatesRec_getD_of_lt A x mt.1 acc hacc
      have hmt_val : acc1.getD mt.2 false = decide (x = a) := by
        have h := evalGatesRec_mintermGatesAux A x a m (le_refl m) acc (2 * m)
          (by omega) hbase hpref
        dsimp only at h
        rw [h]
        have htrue : acc.getD (2 * m) false = true := by
          rw [hpref (2 * m) (by omega)]
          simp only [dnfBaseVals, List.getD_eq_getElem?_getD]
          rw [List.getElem?_append_right (by simp; omega)]
          have hsub : 2 * m - (List.ofFn x ++ List.ofFn (fun j => !x j)).length = 0 := by
            simp; omega
          rw [hsub]
          rfl
        rw [htrue, Bool.true_and]
        apply Bool.eq_iff_iff.mpr
        simp only [decide_eq_true_eq]
        exact ⟨fun hf => funext fun j => hf j j.isLt, fun heq j _ => congrFun heq j⟩
      rw [hacc1_acc, hmt_val, Bool.or_assoc]
      congr 1
      apply Bool.eq_iff_iff.mpr
      simp

/-- Construct an explicit oracle-free circuit recognizing membership in a finite list of
assignments `as : List (Fin m → Bool)`. -/
def finiteSupportCircuit (m : Nat) (as : List (Fin m → Bool)) : OracleCircuit m :=
  let aux := finiteSupportAux m as (2 * m + 2) (2 * m + 1)
  { gates := dnfBaseGates m ++ aux.1
    output := aux.2 }

/-- Exact size of `finiteSupportCircuit m as` is `2 * m + 2 + (m + 1) * as.length`. -/
theorem finiteSupportCircuit_size (m : Nat) (as : List (Fin m → Bool)) :
    (finiteSupportCircuit m as).size = 2 * m + 2 + (m + 1) * as.length := by
  unfold OracleCircuit.size finiteSupportCircuit
  simp only [List.map_append, List.sum_append, dnfBaseGates_size,
    (finiteSupportAux_oracleFree_and_size m as (2 * m + 2) (2 * m + 1)).2]

/-- `finiteSupportCircuit m as` is oracle-free. -/
theorem finiteSupportCircuit_oracleFree (m : Nat) (as : List (Fin m → Bool)) :
    (finiteSupportCircuit m as).isOracleFree = true := by
  unfold OracleCircuit.isOracleFree finiteSupportCircuit
  simp only [List.all_append, dnfBaseGates_oracleFree,
    (finiteSupportAux_oracleFree_and_size m as (2 * m + 2) (2 * m + 1)).1, Bool.and_self]

/-- `finiteSupportCircuit m as` is well-formed. -/
theorem finiteSupportCircuit_wellFormed (m : Nat) (as : List (Fin m → Bool)) :
    (finiteSupportCircuit m as).WellFormed := by
  constructor
  · right
    simp only [finiteSupportCircuit, List.length_append, dnfBaseGates_length,
      finiteSupportAux_length]
    exact finiteSupportAux_out_lt m as (2 * m + 2) (2 * m + 1) (by omega)
  · intro i hi
    simp only [finiteSupportCircuit] at hi ⊢
    by_cases hbase : i < 2 * m + 2
    · rw [List.getElem_append_left (by simpa using hbase)]
      unfold dnfBaseGates
      by_cases h1 : i < m
      · rw [List.getElem_append_left (by simp; omega)]
        rw [List.getElem_append_left (by simpa using h1)]
        simp [OracleGate.WellFormed, h1]
      · by_cases h2 : i < 2 * m
        · rw [List.getElem_append_left (by simp; omega)]
          rw [List.getElem_append_right (by simp; omega)]
          simp [OracleGate.WellFormed]
          omega
        · rw [List.getElem_append_right (by simp; omega)]
          have hconst : ∀ (k : Nat) (hk : k < 2),
              ([OracleGate.constGate true, OracleGate.constGate false][k]).WellFormed m i := by
            intro k hk
            match k with
            | 0 => trivial
            | 1 => trivial
          exact hconst _ (by simp; omega)
    · rw [List.getElem_append_right (by simp; omega)]
      have hi' : i - (2 * m + 2) < (finiteSupportAux m as (2 * m + 2) (2 * m + 1)).1.length := by
        simp only [List.length_append, dnfBaseGates_length] at hi
        omega
      have h := finiteSupportAux_wellFormed m as (2 * m + 2) (2 * m + 1) (le_refl _) (by omega)
        (i - (2 * m + 2)) hi'
      have hidx : 2 * m + 2 + (i - (2 * m + 2)) = i := by omega
      simpa [dnfBaseGates_length, hidx] using h

/-- Evaluating `finiteSupportCircuit m as` under any oracle `A` decides `x ∈ as`. -/
theorem evalOracleCircuit_finiteSupportCircuit (A : Oracle) (m : Nat) (as : List (Fin m → Bool))
    (x : Fin m → Bool) :
    evalOracleCircuit A (finiteSupportCircuit m as) x = decide (x ∈ as) := by
  unfold evalOracleCircuit finiteSupportCircuit
  dsimp only
  rw [evalGatesRec_append, evalGatesRec_dnfBaseGates]
  have hlen : (dnfBaseVals x).length = 2 * m + 2 := dnfBaseVals_length x
  have h := evalGatesRec_finiteSupportAux A x as (dnfBaseVals x) (2 * m + 1)
    (by omega) (by omega) (fun _ _ => rfl)
  dsimp only at h
  rw [hlen] at h
  rw [h]
  have hfalse : (dnfBaseVals x).getD (2 * m + 1) false = false := by
    simp only [dnfBaseVals, List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_right (by simp; omega)]
    have hsub : 2 * m + 1 - (List.ofFn x ++ List.ofFn (fun j => !x j)).length = 1 := by
      simp; omega
    rw [hsub]
    rfl
  rw [hfalse, Bool.false_or]

/-- Canonical oracle-free DNF circuit computing an arbitrary `m`-variable Boolean function `f`. -/
def dnfCircuit (m : Nat) (f : (Fin m → Bool) → Bool) : OracleCircuit m :=
  finiteSupportCircuit m
    (((List.finRange (2 ^ m)).filter (fun i => f (finToBits m i))).map (finToBits m))

/-- Explicit universal DNF circuit-size upper bound `trivialSize m = (2 * m + 2) * 2 ^ m + 2`. -/
def trivialSize (m : Nat) : Nat := (2 * m + 2) * 2 ^ m + 2

/-- `dnfCircuit m f` has size at most `trivialSize m`. -/
theorem dnfCircuit_size_le (m : Nat) (f : (Fin m → Bool) → Bool) :
    (dnfCircuit m f).size ≤ trivialSize m := by
  unfold dnfCircuit trivialSize
  rw [finiteSupportCircuit_size]
  have hlen :
      (((List.finRange (2 ^ m)).filter (fun i => f (finToBits m i))).map (finToBits m)).length ≤
        2 ^ m := by
    rw [List.length_map]
    exact (List.length_filter_le _ _).trans (by simp)
  have hpow : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  have h1 : (m + 1) *
      (((List.finRange (2 ^ m)).filter (fun i => f (finToBits m i))).map (finToBits m)).length ≤
      (m + 1) * 2 ^ m := Nat.mul_le_mul_left (m + 1) hlen
  have h2 : 2 * m ≤ (m + 1) * 2 ^ m := by
    have : m + m ≤ m * 2 ^ m + 2 ^ m := by
      have hm1 : m ≤ m * 2 ^ m := Nat.le_mul_of_pos_right m (by omega)
      have hm2 : m ≤ 2 ^ m := by exact Nat.le_of_lt Nat.lt_two_pow_self
      omega
    nlinarith
  have h3 : (m + 1) * 2 ^ m + (m + 1) * 2 ^ m = (2 * m + 2) * 2 ^ m := by ring
  omega

/-- `dnfCircuit m f` computes `f` under every oracle `A`. -/
theorem evalOracleCircuit_dnfCircuit (A : Oracle) (m : Nat) (f : (Fin m → Bool) → Bool) :
    evalOracleCircuit A (dnfCircuit m f) = f := by
  funext x
  unfold dnfCircuit
  rw [evalOracleCircuit_finiteSupportCircuit]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq, List.mem_map, List.mem_filter, List.mem_finRange, true_and]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact hi
  · intro hx
    exact ⟨bitsToFin m x, by simpa [finToBits_bitsToFin] using hx, finToBits_bitsToFin m x⟩

/-- **Oracle-Free DNF / Lupanov Upper Bound (`ahk17_lupanov_dnf_upper_bound`):**
Every `m`-variable Boolean function admits a well-formed, oracle-free circuit of size at most
`trivialSize m = (2 * m + 2) * 2 ^ m + 2`. -/
theorem ahk17_lupanov_dnf_upper_bound (A : Oracle) (m : Nat) (f : (Fin m → Bool) → Bool) :
    HasOracleCircuit A m f (trivialSize m) :=
  ⟨dnfCircuit m f, finiteSupportCircuit_wellFormed m _, dnfCircuit_size_le m f,
   evalOracleCircuit_dnfCircuit A m f⟩

/-- **Large-Threshold Triviality (`ahk17_trivial_large_threshold`):**
For every oracle `A`, every `m`-variable truth table `T` of length `2 ^ m`, and every size
threshold `s ≥ trivialSize m`, `(T, s)` belongs to `MCSP^A`. -/
theorem ahk17_trivial_large_threshold (A : Oracle) {m s : Nat} {T : Word}
    (hT : T.length = 2 ^ m) (hs : trivialSize m ≤ s) :
    OracleMCSPPair A m T s ∧ OracleMCSP A (encodeMCSP m T s) := by
  have hpair : OracleMCSPPair A m T s :=
    ⟨hT, hasOracleCircuit_mono_size hs (ahk17_lupanov_dnf_upper_bound A m (decodeTT m T))⟩
  exact ⟨hpair, (oracleMCSP_encodeMCSP_iff hT).mpr hpair.2⟩

/-! ## Section 5: Token-Stream Encoding, 1-Token-Per-Step Evaluator, and Oracle-Independent Shannon Counting -/

/-- Token alphabet size `m + s + 10` for encoding well-formed `m`-input circuits of size `≤ s`. -/
def tokAlpha (m s : Nat) : Nat := m + s + 10

/-- Maximum token-stream length `3 * s + 1` for a circuit of size `≤ s`. -/
def tokLen (s : Nat) : Nat := 3 * s + 1

/-- Prefix-free token encoding of a single `OracleGate` using tokens `≥ 1` (`0` is reserved for padding):
`1` = `false`, `2` = `true`, `3, j+9` = `input j`, `4, w+9` = `not w`,
`5, w₁+9, w₂+9` = `and`, `6, w₁+9, w₂+9` = `or`, `7, ws+9..., 8` = `oracleGate ws`. -/
def encodeGateTokens : OracleGate → List Nat
  | .constGate false => [1]
  | .constGate true => [2]
  | .inputGate j => [3, j + 9]
  | .notGate w => [4, w + 9]
  | .andGate w₁ w₂ => [5, w₁ + 9, w₂ + 9]
  | .orGate w₁ w₂ => [6, w₁ + 9, w₂ + 9]
  | .oracleGate ws => [7] ++ ws.map (· + 9) ++ [8]

/-- Token length of any gate is at most `3 * g.size`. -/
theorem encodeGateTokens_length_le (g : OracleGate) :
    (encodeGateTokens g).length ≤ 3 * g.size := by
  cases g with
  | constGate b => cases b <;> simp [encodeGateTokens, OracleGate.size]
  | inputGate _ => simp [encodeGateTokens, OracleGate.size]
  | notGate _ => simp [encodeGateTokens, OracleGate.size]
  | andGate _ _ => simp [encodeGateTokens, OracleGate.size]
  | orGate _ _ => simp [encodeGateTokens, OracleGate.size]
  | oracleGate ws =>
      simp only [encodeGateTokens, OracleGate.size, List.length_append, List.length_map,
        List.length_cons, List.length_nil]
      omega

/-- Every token emitted by `encodeGateTokens` is nonzero. -/
theorem encodeGateTokens_pos (g : OracleGate) : ∀ t ∈ encodeGateTokens g, 0 < t := by
  cases g with
  | constGate b => cases b <;> simp [encodeGateTokens]
  | inputGate _ => simp [encodeGateTokens]
  | notGate _ => simp [encodeGateTokens]
  | andGate _ _ => simp [encodeGateTokens]
  | orGate _ _ => simp [encodeGateTokens]
  | oracleGate ws =>
      simp only [encodeGateTokens, List.mem_append, List.mem_singleton, List.mem_map]
      rintro t ((rfl | ⟨w, _, rfl⟩) | rfl) <;> omega

/-- Every token emitted by a well-formed gate at index `idx ≤ s` lies below `tokAlpha m s`. -/
theorem encodeGateTokens_lt {m idx s : Nat} {g : OracleGate}
    (hg : g.WellFormed m idx) (hidx : idx ≤ s) :
    ∀ t ∈ encodeGateTokens g, t < tokAlpha m s := by
  unfold tokAlpha
  cases g with
  | constGate b => cases b <;> simp [encodeGateTokens]
  | inputGate j =>
      simp only [OracleGate.WellFormed] at hg
      simp only [encodeGateTokens, List.mem_cons, List.not_mem_nil, or_false]
      rintro t (rfl | rfl) <;> omega
  | notGate w =>
      simp only [OracleGate.WellFormed] at hg
      simp only [encodeGateTokens, List.mem_cons, List.not_mem_nil, or_false]
      rintro t (rfl | rfl) <;> omega
  | andGate w₁ w₂ =>
      simp only [OracleGate.WellFormed] at hg
      simp only [encodeGateTokens, List.mem_cons, List.not_mem_nil, or_false]
      rintro t (rfl | rfl | rfl) <;> omega
  | orGate w₁ w₂ =>
      simp only [OracleGate.WellFormed] at hg
      simp only [encodeGateTokens, List.mem_cons, List.not_mem_nil, or_false]
      rintro t (rfl | rfl | rfl) <;> omega
  | oracleGate ws =>
      simp only [OracleGate.WellFormed] at hg
      simp only [encodeGateTokens, List.mem_append, List.mem_singleton, List.mem_map]
      rintro t ((rfl | ⟨w, hw, rfl⟩) | rfl)
      · omega
      · have := hg w hw; omega
      · omega

/-- Unpadded token stream for a circuit: `output + 9` followed by all encoded gates. -/
def encodeCircuitTokens {m : Nat} (C : OracleCircuit m) : List Nat :=
  (C.output + 9) :: C.gates.flatMap encodeGateTokens

/-- Length of `encodeCircuitTokens C` is at most `3 * C.size + 1`. -/
theorem encodeCircuitTokens_length_le {m : Nat} (C : OracleCircuit m) :
    (encodeCircuitTokens C).length ≤ 3 * C.size + 1 := by
  unfold encodeCircuitTokens OracleCircuit.size
  simp only [List.length_cons, Nat.add_le_add_iff_right]
  induction C.gates with
  | nil => simp
  | cons g gs ih =>
      simp only [List.flatMap_cons, List.length_append, List.map_cons, List.sum_cons]
      have hg := encodeGateTokens_length_le g
      omega

/-- Every token in `encodeCircuitTokens C` is nonzero. -/
theorem encodeCircuitTokens_pos {m : Nat} (C : OracleCircuit m) :
    ∀ t ∈ encodeCircuitTokens C, 0 < t := by
  intro t ht
  simp only [encodeCircuitTokens, List.mem_cons, List.mem_flatMap] at ht
  rcases ht with rfl | ⟨g, _, htg⟩
  · omega
  · exact encodeGateTokens_pos g t htg

/-- Every token in `encodeCircuitTokens C` lies below `tokAlpha m s` when `C` is well-formed
and `C.size ≤ s`. -/
theorem encodeCircuitTokens_lt {m s : Nat} {C : OracleCircuit m}
    (hC : C.WellFormed) (hsz : C.size ≤ s) :
    ∀ t ∈ encodeCircuitTokens C, t < tokAlpha m s := by
  intro t ht
  simp only [encodeCircuitTokens, List.mem_cons, List.mem_flatMap] at ht
  rcases ht with rfl | ⟨g, hg_mem, htg⟩
  · have hout := C.output_le_size hC
    unfold tokAlpha; omega
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hg_mem
    have hgi := hC.2 i hi
    have hlen := C.gates_length_le_size
    exact encodeGateTokens_lt hgi (by omega) t htg

/-- Parse oracle-gate wire tokens (`≥ 9`) up to the terminator `8`. -/
def decodeOracleWires : List Nat → Option (List Nat × List Nat)
  | [] => none
  | 8 :: rest => some ([], rest)
  | t :: rest =>
      if 9 ≤ t then
        match decodeOracleWires rest with
        | some (ws, tail) => some ((t - 9) :: ws, tail)
        | none => none
      else none

/-- `decodeOracleWires` recovers `ws` and any trailing suffix from `ws.map (· + 9) ++ [8] ++ tail`. -/
theorem decodeOracleWires_encode (ws tail : List Nat) :
    decodeOracleWires (ws.map (· + 9) ++ [8] ++ tail) = some (ws, tail) := by
  induction ws with
  | nil => simp [decodeOracleWires]
  | cons w ws ih =>
      simp only [List.map_cons, List.cons_append]
      unfold decodeOracleWires
      have h9 : 9 ≤ w + 9 := by omega
      simp only [h9, ↓reduceIte]
      rw [show List.map (· + 9) ws ++ [8] ++ tail = ws.map (· + 9) ++ [8] ++ tail from rfl]
      rw [ih]
      simp

/-- Parse a single gate from the front of a token stream. -/
def decodeOneGate : List Nat → Option (OracleGate × List Nat)
  | 1 :: rest => some (.constGate false, rest)
  | 2 :: rest => some (.constGate true, rest)
  | 3 :: a :: rest => if 9 ≤ a then some (.inputGate (a - 9), rest) else none
  | 4 :: a :: rest => if 9 ≤ a then some (.notGate (a - 9), rest) else none
  | 5 :: a :: b :: rest =>
      if 9 ≤ a ∧ 9 ≤ b then some (.andGate (a - 9) (b - 9), rest) else none
  | 6 :: a :: b :: rest =>
      if 9 ≤ a ∧ 9 ≤ b then some (.orGate (a - 9) (b - 9), rest) else none
  | 7 :: rest =>
      match decodeOracleWires rest with
      | some (ws, tail) => some (.oracleGate ws, tail)
      | none => none
  | _ => none

/-- `decodeOneGate` recovers any gate `g` and trailing stream `tail`. -/
theorem decodeOneGate_encode (g : OracleGate) (tail : List Nat) :
    decodeOneGate (encodeGateTokens g ++ tail) = some (g, tail) := by
  cases g with
  | constGate b => cases b <;> rfl
  | inputGate j => simp [encodeGateTokens, decodeOneGate]
  | notGate w => simp [encodeGateTokens, decodeOneGate]
  | andGate w₁ w₂ => simp [encodeGateTokens, decodeOneGate]
  | orGate w₁ w₂ => simp [encodeGateTokens, decodeOneGate]
  | oracleGate ws =>
      simp only [encodeGateTokens, List.append_assoc, List.singleton_append]
      change (match decodeOracleWires (ws.map (· + 9) ++ 8 :: tail) with
        | some (ws, tail) => some (OracleGate.oracleGate ws, tail)
        | none => none) = _
      have h : decodeOracleWires (ws.map (· + 9) ++ 8 :: tail) = some (ws, tail) := by
        simpa [List.append_assoc] using decodeOracleWires_encode ws tail
      rw [h]

/-- Decode a full list of gates using fuel `n`. -/
def decodeGatesAux : Nat → List Nat → Option (List OracleGate)
  | _, [] => some []
  | 0, _ :: _ => none
  | fuel + 1, toks =>
      match decodeOneGate toks with
      | some (g, rest) =>
          match decodeGatesAux fuel rest with
          | some gs => some (g :: gs)
          | none => none
      | none => none

/-- `decodeGatesAux` recovers any gate list `gs` whenever `gs.length ≤ fuel`. -/
theorem decodeGatesAux_encode (gs : List OracleGate) (fuel : Nat) (hfuel : gs.length ≤ fuel) :
    decodeGatesAux fuel (gs.flatMap encodeGateTokens) = some gs := by
  induction gs generalizing fuel with
  | nil => simp [decodeGatesAux]
  | cons g gs ih =>
      cases fuel with
      | zero => simp at hfuel
      | succ fuel =>
          have hne : encodeGateTokens g ++ gs.flatMap encodeGateTokens ≠ [] := by
            cases g with
            | constGate b => cases b <;> simp [encodeGateTokens]
            | inputGate _ => simp [encodeGateTokens]
            | notGate _ => simp [encodeGateTokens]
            | andGate _ _ => simp [encodeGateTokens]
            | orGate _ _ => simp [encodeGateTokens]
            | oracleGate _ => simp [encodeGateTokens]
          simp only [List.flatMap_cons]
          cases htok : encodeGateTokens g ++ gs.flatMap encodeGateTokens with
          | nil => exact absurd htok hne
          | cons t ts =>
              change (match decodeOneGate (t :: ts) with
                | some (g', rest) =>
                    match decodeGatesAux fuel rest with
                    | some gs' => some (g' :: gs')
                    | none => none
                | none => none) = some (g :: gs)
              rw [← htok, decodeOneGate_encode]
              dsimp only
              rw [ih fuel (by simpa using hfuel)]

/-- Decode an unpadded circuit token stream back into an `OracleCircuit m`. -/
def decodeCircuitTokens (m : Nat) : List Nat → Option (OracleCircuit m)
  | [] => none
  | outTok :: rest =>
      if 9 ≤ outTok then
        match decodeGatesAux rest.length rest with
        | some gs => some ⟨gs, outTok - 9⟩
        | none => none
      else none

/-- Every encoded gate list has token length at least its number of gates. -/
theorem gates_length_le_flatMap_encode (gs : List OracleGate) :
    gs.length ≤ (gs.flatMap encodeGateTokens).length := by
  induction gs with
  | nil => simp
  | cons g gs ih =>
      simp only [List.length_cons, List.flatMap_cons, List.length_append]
      have hpos : 1 ≤ (encodeGateTokens g).length := by
        cases g with
        | constGate b => cases b <;> simp [encodeGateTokens]
        | inputGate _ => simp [encodeGateTokens]
        | notGate _ => simp [encodeGateTokens]
        | andGate _ _ => simp [encodeGateTokens]
        | orGate _ _ => simp [encodeGateTokens]
        | oracleGate _ => simp [encodeGateTokens]
      omega

/-- `decodeCircuitTokens` is a left inverse to `encodeCircuitTokens`. -/
theorem decodeCircuitTokens_encodeCircuitTokens {m : Nat} (C : OracleCircuit m) :
    decodeCircuitTokens m (encodeCircuitTokens C) = some C := by
  unfold decodeCircuitTokens encodeCircuitTokens
  simp only [show 9 ≤ C.output + 9 by omega, ↓reduceIte, Nat.add_sub_cancel]
  rw [decodeGatesAux_encode C.gates _ (gates_length_le_flatMap_encode C.gates)]

/-- Encode a well-formed `OracleCircuit m` of size `≤ s` as a fixed-length padded vector
in `Fin (tokLen s) → Fin (tokAlpha m s)`. -/
def encodeCircuitVec (m s : Nat) (C : {C : OracleCircuit m // C.WellFormed ∧ C.size ≤ s}) :
    Fin (tokLen s) → Fin (tokAlpha m s) :=
  fun i =>
    let toks := encodeCircuitTokens C.val
    if h : i.val < toks.length then
      ⟨toks[i.val], encodeCircuitTokens_lt C.property.1 C.property.2 toks[i.val]
        (List.getElem_mem h)⟩
    else
      ⟨0, by unfold tokAlpha; omega⟩

/-- Recover the unpadded token prefix from a padded token vector by taking all leading nonzero tokens. -/
def unpadTokenVec {m s : Nat} (v : Fin (tokLen s) → Fin (tokAlpha m s)) : List Nat :=
  (List.ofFn fun i => (v i).val).takeWhile (· ≠ 0)

/-- `unpadTokenVec` recovers `encodeCircuitTokens C.val` exactly. -/
theorem unpadTokenVec_encodeCircuitVec (m s : Nat)
    (C : {C : OracleCircuit m // C.WellFormed ∧ C.size ≤ s}) :
    unpadTokenVec (encodeCircuitVec m s C) = encodeCircuitTokens C.val := by
  unfold unpadTokenVec
  have hlen : (encodeCircuitTokens C.val).length ≤ tokLen s :=
    (encodeCircuitTokens_length_le C.val).trans (by unfold tokLen; have := C.property.2; omega)
  have hofFn : (List.ofFn fun i => (encodeCircuitVec m s C i).val) =
      encodeCircuitTokens C.val ++
      List.replicate (tokLen s - (encodeCircuitTokens C.val).length) 0 := by
    apply List.ext_getElem
    · simp; omega
    · intro j hj1 hj2
      simp only [List.getElem_ofFn, encodeCircuitVec]
      by_cases hlt : j < (encodeCircuitTokens C.val).length
      · rw [dite_eq_left hlt, List.getElem_append_left hlt]
      · rw [dite_eq_right hlt, List.getElem_append_right (by omega)]
        simp
  rw [hofFn]
  have hne : ∀ t ∈ encodeCircuitTokens C.val, decide (t ≠ 0) = true := by
    intro t ht
    have hpos := encodeCircuitTokens_pos C.val t ht
    simp; omega
  have htw_all : ∀ (l : List Nat), (∀ t ∈ l, decide (t ≠ 0) = true) →
      l.takeWhile (· ≠ 0) = l := by
    intro l hl
    induction l with
    | nil => rfl
    | cons x xs ih =>
        have hx : decide (x ≠ 0) = true := hl x (by simp)
        simp only [List.takeWhile_cons, hx, ↓reduceIte]
        congr 1
        exact ih fun t ht => hl t (by simp [ht])
  cases hdiff : tokLen s - (encodeCircuitTokens C.val).length with
  | zero =>
      simp only [List.replicate_zero, List.append_nil]
      exact htw_all (encodeCircuitTokens C.val) hne
  | succ d =>
      simp only [List.replicate_succ]
      have htw : ∀ (l₁ l₂ : List Nat), (∀ t ∈ l₁, decide (t ≠ 0) = true) →
          (l₁ ++ 0 :: l₂).takeWhile (· ≠ 0) = l₁ := by
        intro l₁ l₂ hl₁
        induction l₁ with
        | nil => simp
        | cons x xs ih =>
            have hx : decide (x ≠ 0) = true := hl₁ x (by simp)
            simp only [List.cons_append, List.takeWhile_cons, hx, ↓reduceIte]
            congr 1
            exact ih fun t ht => hl₁ t (by simp [ht])
      exact htw (encodeCircuitTokens C.val) (List.replicate d 0) hne

/-- `encodeCircuitVec m s` is injective on well-formed circuits of size `≤ s`. -/
theorem encodeCircuitVec_injective (m s : Nat) :
    Function.Injective (encodeCircuitVec m s) := by
  intro C₁ C₂ h
  have hu := congrArg unpadTokenVec h
  rw [unpadTokenVec_encodeCircuitVec, unpadTokenVec_encodeCircuitVec] at hu
  have hd := congrArg (decodeCircuitTokens m) hu
  rw [decodeCircuitTokens_encodeCircuitTokens, decodeCircuitTokens_encodeCircuitTokens] at hd
  exact Subtype.ext (Option.some.inj hd)

/-- State of the 1-token-per-step streaming circuit parser and evaluator. -/
structure TokenEvalState where
  -- Parser mode: 0=tag, 1=input, 2=not, 3/4=and, 5/8=or, 6=oracle-wires, 7=padding.
  mode : Nat
  -- Accumulated evaluated gate values (index `w` is gate `w`).
  vals : List Bool
  -- Cumulative circuit size so far.
  sizeSoFar : Nat
  -- Saved first wire value for binary `and`/`or` gates.
  tmpBit : Bool
  -- Accumulated query word for an in-progress `oracleGate`.
  qWord : Word
  -- Validity flag (`false` on any malformed token or size overflow).
  valid : Bool
  deriving DecidableEq, Repr

/-- Initial state before reading the gate tokens (after the output-wire token). -/
def TokenEvalState.init : TokenEvalState where
  mode := 0
  vals := []
  sizeSoFar := 0
  tmpBit := false
  qWord := []
  valid := true

/-- Advance the streaming parser/evaluator by one token `tok`. -/
def stepCircuitToken (A : Oracle) (m s : Nat) (x : Fin m → Bool)
    (st : TokenEvalState) (tok : Nat) : TokenEvalState :=
  if !st.valid then st
  else match st.mode with
  | 0 =>
      match tok with
      | 0 => { st with mode := 7 }
      | 1 =>
          if st.sizeSoFar + 1 ≤ s then
            { st with vals := st.vals ++ [false], sizeSoFar := st.sizeSoFar + 1 }
          else { st with valid := false }
      | 2 =>
          if st.sizeSoFar + 1 ≤ s then
            { st with vals := st.vals ++ [true], sizeSoFar := st.sizeSoFar + 1 }
          else { st with valid := false }
      | 3 => { st with mode := 1 }
      | 4 => { st with mode := 2 }
      | 5 => { st with mode := 3 }
      | 6 => { st with mode := 5 }
      | 7 =>
          if st.sizeSoFar + 1 ≤ s then
            { st with mode := 6, sizeSoFar := st.sizeSoFar + 1, qWord := [] }
          else { st with valid := false }
      | _ => { st with valid := false }
  | 1 =>
      if 9 ≤ tok then
        let j := tok - 9
        if hj : j < m then
          if st.sizeSoFar + 1 ≤ s then
            { st with mode := 0, vals := st.vals ++ [x ⟨j, hj⟩], sizeSoFar := st.sizeSoFar + 1 }
          else { st with valid := false }
        else { st with valid := false }
      else { st with valid := false }
  | 2 =>
      if 9 ≤ tok then
        let w := tok - 9
        if w < st.vals.length ∧ st.sizeSoFar + 1 ≤ s then
          { st with mode := 0, vals := st.vals ++ [!(st.vals.getD w false)],
                    sizeSoFar := st.sizeSoFar + 1 }
        else { st with valid := false }
      else { st with valid := false }
  | 3 =>
      if 9 ≤ tok then
        let w := tok - 9
        if w < st.vals.length then
          { st with mode := 4, tmpBit := st.vals.getD w false }
        else { st with valid := false }
      else { st with valid := false }
  | 4 =>
      if 9 ≤ tok then
        let w := tok - 9
        if w < st.vals.length ∧ st.sizeSoFar + 1 ≤ s then
          { st with mode := 0, vals := st.vals ++ [st.tmpBit && st.vals.getD w false],
                    sizeSoFar := st.sizeSoFar + 1 }
        else { st with valid := false }
      else { st with valid := false }
  | 5 =>
      if 9 ≤ tok then
        let w := tok - 9
        if w < st.vals.length then
          { st with mode := 8, tmpBit := st.vals.getD w false }
        else { st with valid := false }
      else { st with valid := false }
  | 8 =>
      if 9 ≤ tok then
        let w := tok - 9
        if w < st.vals.length ∧ st.sizeSoFar + 1 ≤ s then
          { st with mode := 0, vals := st.vals ++ [st.tmpBit || st.vals.getD w false],
                    sizeSoFar := st.sizeSoFar + 1 }
        else { st with valid := false }
      else { st with valid := false }
  | 6 =>
      if tok == 8 then
        { st with mode := 0, vals := st.vals ++ [A st.qWord], qWord := [] }
      else if 9 ≤ tok then
        let w := tok - 9
        if w < st.vals.length ∧ st.sizeSoFar + 1 ≤ s then
          { st with sizeSoFar := st.sizeSoFar + 1,
                    qWord := st.qWord ++ [st.vals.getD w false] }
        else { st with valid := false }
      else { st with valid := false }
  | 7 =>
      if tok == 0 then st else { st with valid := false }
  | _ => { st with valid := false }

/-- Evaluate a padded token vector `v : Fin (tokLen s) → Fin (tokAlpha m s)` with the 1-token-per-step
evaluator, returning `some b` iff the token stream encodes a valid circuit of size `≤ s` evaluating to `b`. -/
def evalTokenVec (A : Oracle) (m s : Nat) (x : Fin m → Bool)
    (v : Fin (tokLen s) → Fin (tokAlpha m s)) : Option Bool :=
  let outTok := (v ⟨0, by unfold tokLen; omega⟩).val
  if 9 ≤ outTok then
    let outIdx := outTok - 9
    let gateToks := (List.range (3 * s)).map fun i =>
      if h : i + 1 < tokLen s then (v ⟨i + 1, h⟩).val else 0
    let finSt := gateToks.foldl (stepCircuitToken A m s x) TokenEvalState.init
    if finSt.valid && (finSt.mode == 0 || finSt.mode == 7) &&
        ((finSt.vals.isEmpty && outIdx == 0) || outIdx < finSt.vals.length) then
      some (finSt.vals.getD outIdx false)
    else none
  else none

/-- Feeding one well-formed gate's tokens to `stepCircuitToken` advances `vals` by `evalGate`
and `sizeSoFar` by `g.size`, preserving any prior `tmpBit` on non-binary gates. -/
theorem foldl_stepCircuitToken_gate (A : Oracle) (m s : Nat) (x : Fin m → Bool)
    (g : OracleGate) (vals : List Bool) (sz : Nat) (tb : Bool)
    (hg : g.WellFormed m vals.length) (hsz : sz + g.size ≤ s) :
    (encodeGateTokens g).foldl (stepCircuitToken A m s x)
      { mode := 0, vals := vals, sizeSoFar := sz, tmpBit := tb, qWord := [], valid := true } =
    { mode := 0, vals := vals ++ [evalGate A x vals g], sizeSoFar := sz + g.size,
      tmpBit := match g with
        | .andGate w₁ _ => vals.getD w₁ false
        | .orGate w₁ _ => vals.getD w₁ false
        | _ => tb,
      qWord := [], valid := true } := by
  cases g with
  | constGate b =>
      simp only [OracleGate.size] at hsz
      cases b <;> simp [encodeGateTokens, stepCircuitToken, evalGate, OracleGate.size, hsz]
  | inputGate j =>
      simp only [OracleGate.WellFormed] at hg
      simp only [OracleGate.size] at hsz
      simp [encodeGateTokens, stepCircuitToken, evalGate, OracleGate.size, hg, hsz]
  | notGate w =>
      simp only [OracleGate.WellFormed] at hg
      simp only [OracleGate.size] at hsz
      simp [encodeGateTokens, stepCircuitToken, evalGate, OracleGate.size, hg, hsz]
  | andGate w₁ w₂ =>
      simp only [OracleGate.WellFormed] at hg
      simp only [OracleGate.size] at hsz
      simp [encodeGateTokens, stepCircuitToken, evalGate, OracleGate.size, hg.1, hg.2, hsz]
  | orGate w₁ w₂ =>
      simp only [OracleGate.WellFormed] at hg
      simp only [OracleGate.size] at hsz
      simp [encodeGateTokens, stepCircuitToken, evalGate, OracleGate.size, hg.1, hg.2, hsz]
  | oracleGate ws =>
      simp only [OracleGate.WellFormed] at hg
      simp only [OracleGate.size] at hsz
      have hstep : ∀ (us : List Nat) (q : Word) (sz0 : Nat),
          (∀ w ∈ us, w < vals.length) → sz0 + us.length ≤ s →
          (us.map (· + 9)).foldl (stepCircuitToken A m s x)
            { mode := 6, vals := vals, sizeSoFar := sz0, tmpBit := tb, qWord := q, valid := true } =
          { mode := 6, vals := vals, sizeSoFar := sz0 + us.length, tmpBit := tb,
            qWord := q ++ us.map (fun w => vals.getD w false), valid := true } := by
        intro us
        induction us with
        | nil => intro q sz0 _ _; simp
        | cons u us ih =>
            intro q sz0 hus hsz0
            simp only [List.map_cons, List.foldl_cons]
            have hu : u < vals.length := hus u (by simp)
            have h1 : sz0 + 1 ≤ s := by simp at hsz0; omega
            have hst : stepCircuitToken A m s x
                { mode := 6, vals := vals, sizeSoFar := sz0, tmpBit := tb, qWord := q, valid := true }
                (u + 9) =
                { mode := 6, vals := vals, sizeSoFar := sz0 + 1, tmpBit := tb,
                  qWord := q ++ [vals.getD u false], valid := true } := by
              unfold stepCircuitToken
              simp [hu, h1]
            rw [hst, ih (q ++ [vals.getD u false]) (sz0 + 1)
              (fun w hw => hus w (by simp [hw])) (by simp at hsz0 ⊢; omega)]
            simp [Nat.add_comm, Nat.add_left_comm]
      simp only [encodeGateTokens, List.foldl_append, List.foldl_cons, List.foldl_nil]
      have h7 : stepCircuitToken A m s x
          { mode := 0, vals := vals, sizeSoFar := sz, tmpBit := tb, qWord := [], valid := true } 7 =
          { mode := 6, vals := vals, sizeSoFar := sz + 1, tmpBit := tb, qWord := [], valid := true } := by
        unfold stepCircuitToken
        simp [show sz + 1 ≤ s by omega]
      rw [h7, hstep ws [] (sz + 1) hg (by omega)]
      have hsz_eq : sz + 1 + ws.length = sz + (ws.length + 1) := by omega
      simp [stepCircuitToken, evalGate, OracleGate.size, hsz_eq]

/-- Trailing `0` padding preserves validity and evaluated wire values once in mode `0` or `7`. -/
theorem foldl_stepCircuitToken_zeros (A : Oracle) (m s : Nat) (x : Fin m → Bool)
    (k : Nat) (st : TokenEvalState) (hv : st.valid = true)
    (hm : st.mode = 0 ∨ st.mode = 7) :
    let fin := (List.replicate k 0).foldl (stepCircuitToken A m s x) st
    fin.valid = true ∧ (fin.mode = 0 ∨ fin.mode = 7) ∧ fin.vals = st.vals := by
  induction k generalizing st with
  | zero => exact ⟨hv, hm, rfl⟩
  | succ k ih =>
      simp only [List.replicate_succ, List.foldl_cons]
      have hst : stepCircuitToken A m s x st 0 = { st with mode := 7 } := by
        rcases hm with h0 | h7
        · unfold stepCircuitToken; simp [hv, h0]
        · unfold stepCircuitToken; simp [hv, h7]
          cases st; dsimp at hv h7 ⊢; subst hv h7; rfl
      rw [hst]
      exact ih { st with mode := 7 } hv (Or.inr rfl)

/-- Completeness of `evalTokenVec`: for any well-formed `C : OracleCircuit m` of size `≤ s`,
`evalTokenVec` on `encodeCircuitVec m s C` returns `some (evalOracleCircuit A C x)`. -/
theorem evalTokenVec_encodeCircuitVec (A : Oracle) (m s : Nat)
    (C : {C : OracleCircuit m // C.WellFormed ∧ C.size ≤ s}) (x : Fin m → Bool) :
    evalTokenVec A m s x (encodeCircuitVec m s C) = some (evalOracleCircuit A C.val x) := by
  have hgates : ∀ (gs : List OracleGate) (acc : List Bool) (sz : Nat) (tb : Bool),
      (∀ i (hi : i < gs.length), gs[i].WellFormed m (acc.length + i)) →
      sz + (gs.map OracleGate.size).sum ≤ s →
      ∃ tb', (gs.flatMap encodeGateTokens).foldl (stepCircuitToken A m s x)
        { mode := 0, vals := acc, sizeSoFar := sz, tmpBit := tb, qWord := [], valid := true } =
        { mode := 0, vals := evalGatesRec A x gs acc,
          sizeSoFar := sz + (gs.map OracleGate.size).sum,
          tmpBit := tb', qWord := [], valid := true } := by
    intro gs
    induction gs with
    | nil => intro acc sz tb _ _; exact ⟨tb, by simp [evalGatesRec]⟩
    | cons g gs ih =>
        intro acc sz tb hwf hsz
        simp only [List.flatMap_cons, List.foldl_append]
        have hg_wf : g.WellFormed m acc.length := by
          have h0 := hwf 0 (by simp)
          simpa using h0
        have hg_sz : sz + g.size ≤ s := by simp at hsz; omega
        rw [foldl_stepCircuitToken_gate A m s x g acc sz tb hg_wf hg_sz]
        have hwf_rest : ∀ i (hi : i < gs.length),
            gs[i].WellFormed m ((acc ++ [evalGate A x acc g]).length + i) := by
          intro i hi
          have h := hwf (i + 1) (by simpa using hi)
          have hidx : (acc ++ [evalGate A x acc g]).length + i = acc.length + (i + 1) := by
            simp; omega
          rw [hidx]
          exact h
        have hsz_rest : sz + g.size + (gs.map OracleGate.size).sum ≤ s := by
          simp at hsz; omega
        obtain ⟨tb', hrec⟩ := ih (acc ++ [evalGate A x acc g]) (sz + g.size) _ hwf_rest hsz_rest
        refine ⟨tb', ?_⟩
        simpa [evalGatesRec, List.map_cons, List.sum_cons, Nat.add_assoc] using hrec
  unfold evalTokenVec
  have h0 : (encodeCircuitVec m s C ⟨0, by unfold tokLen; omega⟩).val = C.val.output + 9 := by
    simp [encodeCircuitVec, encodeCircuitTokens]
  dsimp only
  rw [h0]
  simp only [show 9 ≤ C.val.output + 9 by omega, ↓reduceIte, Nat.add_sub_cancel]
  have htoks_len : (C.val.gates.flatMap encodeGateTokens).length ≤ 3 * s := by
    have h := encodeCircuitTokens_length_le C.val
    have hsz := C.property.2
    simp only [encodeCircuitTokens, List.length_cons] at h
    omega
  have hstream : ((List.range (3 * s)).map fun i =>
      if h : i + 1 < tokLen s then (encodeCircuitVec m s C ⟨i + 1, h⟩).val else 0) =
      C.val.gates.flatMap encodeGateTokens ++
      List.replicate (3 * s - (C.val.gates.flatMap encodeGateTokens).length) 0 := by
    apply List.ext_getElem
    · simp only [List.length_map, List.length_range, List.length_append, List.length_replicate]
      omega
    · intro j hj1 hj2
      have hj_lt : j < 3 * s := by simpa using hj1
      have hj_tok : j + 1 < tokLen s := by unfold tokLen; omega
      simp only [List.getElem_map, List.getElem_range, hj_tok, ↓reduceDIte, encodeCircuitVec,
        encodeCircuitTokens]
      by_cases hlt : j < (C.val.gates.flatMap encodeGateTokens).length
      · have hlt1 : j + 1 < ((C.val.output + 9) :: C.val.gates.flatMap encodeGateTokens).length := by
          simp only [List.length_cons]; omega
        rw [dite_eq_left hlt1, List.getElem_append_left hlt]
        rfl
      · have hge1 : ¬ j + 1 < ((C.val.output + 9) :: C.val.gates.flatMap encodeGateTokens).length := by
          simp only [List.length_cons]; omega
        rw [dite_eq_right hge1, List.getElem_append_right (by omega)]
        simp
  rw [hstream, List.foldl_append]
  obtain ⟨tb', hrun⟩ := hgates C.val.gates [] 0 false
    (fun i hi => by simpa using C.property.1.2 i hi)
    (by simpa [OracleCircuit.size] using C.property.2)
  have hinit : TokenEvalState.init =
      { mode := 0, vals := [], sizeSoFar := 0, tmpBit := false, qWord := [], valid := true } := rfl
  rw [hinit, hrun]
  let finSt := (List.replicate (3 * s - (C.val.gates.flatMap encodeGateTokens).length) 0).foldl
      (stepCircuitToken A m s x)
      { mode := 0, vals := evalGatesRec A x C.val.gates [],
        sizeSoFar := 0 + (C.val.gates.map OracleGate.size).sum,
        tmpBit := tb', qWord := [], valid := true }
  have hpad : finSt.valid = true ∧ (finSt.mode = 0 ∨ finSt.mode = 7) ∧
      finSt.vals = evalGatesRec A x C.val.gates [] :=
    foldl_stepCircuitToken_zeros A m s x
      (3 * s - (C.val.gates.flatMap encodeGateTokens).length)
      { mode := 0, vals := evalGatesRec A x C.val.gates [],
        sizeSoFar := 0 + (C.val.gates.map OracleGate.size).sum,
        tmpBit := tb', qWord := [], valid := true } rfl (Or.inl rfl)
  rcases hpad with ⟨hv, hm, hvals⟩
  have hmode : (finSt.mode == 0 || finSt.mode == 7) = true := by
    rcases hm with h | h <;> simp [h]
  have hout_ok : ((finSt.vals.isEmpty && (C.val.output == 0)) ||
      decide (C.val.output < finSt.vals.length)) = true := by
    rw [hvals]
    rcases C.property.1.1 with ⟨hnil, ho0⟩ | hlt
    · simp [hnil, evalGatesRec, ho0]
    · simp [evalGatesRec_length, hlt]
  change (if finSt.valid && (finSt.mode == 0 || finSt.mode == 7) &&
      ((finSt.vals.isEmpty && (C.val.output == 0)) || decide (C.val.output < finSt.vals.length)) then
      some (finSt.vals.getD C.val.output false) else none) = _
  rw [hv, hmode, hout_ok, hvals]
  rfl

/-- Pure syntactic companion state to `TokenEvalState`, reconstructing the concrete `List OracleGate`
in lockstep with `stepCircuitToken` independently of the oracle `A` and input `x`. -/
structure TokenParseState where
  -- Parser mode matching `TokenEvalState.mode`.
  mode : Nat
  -- Reconstructed topologically ordered gates so far.
  gates : List OracleGate
  -- Cumulative circuit size so far.
  sizeSoFar : Nat
  -- Saved first wire index for binary `and`/`or` gates.
  savedW : Nat
  -- Accumulated wire indices for an in-progress `oracleGate`.
  curWires : List Nat
  -- Validity flag matching `TokenEvalState.valid`.
  valid : Bool
  deriving DecidableEq, Repr

/-- Initial syntactic parser state. -/
def TokenParseState.init : TokenParseState where
  mode := 0
  gates := []
  sizeSoFar := 0
  savedW := 0
  curWires := []
  valid := true

/-- Advance the pure syntactic circuit parser by one token `tok`. -/
def stepParseToken (m s : Nat) (st : TokenParseState) (tok : Nat) : TokenParseState :=
  if !st.valid then st
  else match st.mode with
  | 0 =>
      match tok with
      | 0 => { st with mode := 7 }
      | 1 =>
          if st.sizeSoFar + 1 ≤ s then
            { st with gates := st.gates ++ [.constGate false], sizeSoFar := st.sizeSoFar + 1 }
          else { st with valid := false }
      | 2 =>
          if st.sizeSoFar + 1 ≤ s then
            { st with gates := st.gates ++ [.constGate true], sizeSoFar := st.sizeSoFar + 1 }
          else { st with valid := false }
      | 3 => { st with mode := 1 }
      | 4 => { st with mode := 2 }
      | 5 => { st with mode := 3 }
      | 6 => { st with mode := 5 }
      | 7 =>
          if st.sizeSoFar + 1 ≤ s then
            { st with mode := 6, sizeSoFar := st.sizeSoFar + 1, curWires := [] }
          else { st with valid := false }
      | _ => { st with valid := false }
  | 1 =>
      if 9 ≤ tok then
        let j := tok - 9
        if j < m then
          if st.sizeSoFar + 1 ≤ s then
            { st with mode := 0, gates := st.gates ++ [.inputGate j],
                      sizeSoFar := st.sizeSoFar + 1 }
          else { st with valid := false }
        else { st with valid := false }
      else { st with valid := false }
  | 2 =>
      if 9 ≤ tok then
        let w := tok - 9
        if w < st.gates.length ∧ st.sizeSoFar + 1 ≤ s then
          { st with mode := 0, gates := st.gates ++ [.notGate w], sizeSoFar := st.sizeSoFar + 1 }
        else { st with valid := false }
      else { st with valid := false }
  | 3 =>
      if 9 ≤ tok then
        let w := tok - 9
        if w < st.gates.length then
          { st with mode := 4, savedW := w }
        else { st with valid := false }
      else { st with valid := false }
  | 4 =>
      if 9 ≤ tok then
        let w := tok - 9
        if w < st.gates.length ∧ st.sizeSoFar + 1 ≤ s then
          { st with mode := 0, gates := st.gates ++ [.andGate st.savedW w],
                    sizeSoFar := st.sizeSoFar + 1 }
        else { st with valid := false }
      else { st with valid := false }
  | 5 =>
      if 9 ≤ tok then
        let w := tok - 9
        if w < st.gates.length then
          { st with mode := 8, savedW := w }
        else { st with valid := false }
      else { st with valid := false }
  | 8 =>
      if 9 ≤ tok then
        let w := tok - 9
        if w < st.gates.length ∧ st.sizeSoFar + 1 ≤ s then
          { st with mode := 0, gates := st.gates ++ [.orGate st.savedW w],
                    sizeSoFar := st.sizeSoFar + 1 }
        else { st with valid := false }
      else { st with valid := false }
  | 6 =>
      if tok == 8 then
        { st with mode := 0, gates := st.gates ++ [.oracleGate st.curWires], curWires := [] }
      else if 9 ≤ tok then
        let w := tok - 9
        if w < st.gates.length ∧ st.sizeSoFar + 1 ≤ s then
          { st with sizeSoFar := st.sizeSoFar + 1, curWires := st.curWires ++ [w] }
        else { st with valid := false }
      else { st with valid := false }
  | 7 =>
      if tok == 0 then st else { st with valid := false }
  | _ => { st with valid := false }

/-- Lockstep invariant connecting the syntactic parser state `pst` and semantic evaluator state `est`. -/
def TokenLockstepInv (A : Oracle) (m s : Nat) (x : Fin m → Bool)
    (pst : TokenParseState) (est : TokenEvalState) : Prop :=
  pst.valid = est.valid ∧
  (pst.valid = true →
    pst.mode = est.mode ∧
    pst.sizeSoFar = est.sizeSoFar ∧
    pst.sizeSoFar ≤ s ∧
    est.vals = evalGatesRec A x pst.gates [] ∧
    (∀ i (hi : i < pst.gates.length), pst.gates[i].WellFormed m i) ∧
    (pst.gates.map OracleGate.size).sum + (if pst.mode = 6 then 1 + pst.curWires.length else 0) =
      pst.sizeSoFar ∧
    ((pst.mode = 4 ∨ pst.mode = 8) →
      pst.savedW < pst.gates.length ∧ est.tmpBit = est.vals.getD pst.savedW false) ∧
    (pst.mode = 6 →
      (∀ w ∈ pst.curWires, w < pst.gates.length) ∧
      est.qWord = pst.curWires.map (fun w => est.vals.getD w false)))

/-- Appending one well-formed gate preserves the gate-wise well-formedness invariant. -/
private theorem gates_append_wellFormed {m : Nat} {gs : List OracleGate} {g : OracleGate}
    (hgs : ∀ i (hi : i < gs.length), gs[i].WellFormed m i)
    (hg : g.WellFormed m gs.length) :
    ∀ i (hi : i < (gs ++ [g]).length), (gs ++ [g])[i].WellFormed m i := by
  intro i hi
  by_cases hlt : i < gs.length
  · rw [List.getElem_append_left hlt]; exact hgs i hlt
  · have hieq : i = gs.length := by simp at hi; omega
    subst hieq
    rw [List.getElem_append_right (le_refl _)]
    simpa using hg

/-- One step of `stepParseToken` and `stepCircuitToken` preserves `TokenLockstepInv`. -/
theorem step_preserves_lockstep (A : Oracle) (m s : Nat) (x : Fin m → Bool)
    (pst : TokenParseState) (est : TokenEvalState) (tok : Nat)
    (hinv : TokenLockstepInv A m s x pst est) :
    TokenLockstepInv A m s x (stepParseToken m s pst tok) (stepCircuitToken A m s x est tok) := by
  rcases hinv with ⟨hveq, hbody⟩
  by_cases hv : pst.valid = true
  · rcases hbody hv with ⟨hm, hsz, hle, hvals, hwf, hsum, hsaved, horacle⟩
    have hv_e : est.valid = true := hveq.symm.trans hv
    have hlen_e : est.vals.length = pst.gates.length := by rw [hvals, evalGatesRec_length]; simp
    unfold stepParseToken stepCircuitToken
    simp only [hv, hv_e, Bool.not_true, Bool.false_eq_true, ↓reduceIte, ← hm, ← hsz, hlen_e]
    rcases pst with ⟨mode, gates, sizeSoFar, savedW, curWires, valid⟩
    dsimp only at hv hm hsz hle hvals hwf hsum hsaved horacle hlen_e ⊢
    match mode with
    | 0 =>
        have hsum0 : (gates.map OracleGate.size).sum = sizeSoFar := by simpa using hsum
        match tok with
        | 0 =>
            refine ⟨rfl, fun _ => ⟨rfl, rfl, hle, hvals, hwf, ?_, ?_, ?_⟩⟩
            · simpa using hsum0
            · rintro (h | h) <;> cases h
            · intro h; cases h
        | 1 =>
            by_cases h1 : sizeSoFar + 1 ≤ s
            · simp only [h1, ↓reduceIte]
              refine ⟨rfl, fun _ => ⟨rfl, rfl, h1, ?_, gates_append_wellFormed hwf trivial, ?_, ?_, ?_⟩⟩
              · rw [evalGatesRec_append, ← hvals]; rfl
              · simp [OracleGate.size, hsum0]
              · rintro (h | h) <;> cases h
              · intro h; cases h
            · simp [h1, TokenLockstepInv]
        | 2 =>
            by_cases h1 : sizeSoFar + 1 ≤ s
            · simp only [h1, ↓reduceIte]
              refine ⟨rfl, fun _ => ⟨rfl, rfl, h1, ?_, gates_append_wellFormed hwf trivial, ?_, ?_, ?_⟩⟩
              · rw [evalGatesRec_append, ← hvals]; rfl
              · simp [OracleGate.size, hsum0]
              · rintro (h | h) <;> cases h
              · intro h; cases h
            · simp [h1, TokenLockstepInv]
        | 3 =>
            refine ⟨rfl, fun _ => ⟨rfl, rfl, hle, hvals, hwf, ?_, ?_, ?_⟩⟩
            · simpa using hsum0
            · rintro (h | h) <;> cases h
            · intro h; cases h
        | 4 =>
            refine ⟨rfl, fun _ => ⟨rfl, rfl, hle, hvals, hwf, ?_, ?_, ?_⟩⟩
            · simpa using hsum0
            · rintro (h | h) <;> cases h
            · intro h; cases h
        | 5 =>
            refine ⟨rfl, fun _ => ⟨rfl, rfl, hle, hvals, hwf, ?_, ?_, ?_⟩⟩
            · simpa using hsum0
            · rintro (h | h) <;> cases h
            · intro h; cases h
        | 6 =>
            refine ⟨rfl, fun _ => ⟨rfl, rfl, hle, hvals, hwf, ?_, ?_, ?_⟩⟩
            · simpa using hsum0
            · rintro (h | h) <;> cases h
            · intro h; cases h
        | 7 =>
            by_cases h1 : sizeSoFar + 1 ≤ s
            · simp only [h1, ↓reduceIte]
              refine ⟨rfl, fun _ => ⟨rfl, rfl, h1, hvals, hwf, ?_, ?_, ?_⟩⟩
              · simp [hsum0]
              · rintro (h | h) <;> cases h
              · intro _; exact ⟨fun _ hw => (by cases hw), rfl⟩
            · simp [h1, TokenLockstepInv]
        | _ + 8 => simp [TokenLockstepInv]
    | 1 =>
        have hsum0 : (gates.map OracleGate.size).sum = sizeSoFar := by simpa using hsum
        by_cases h9 : 9 ≤ tok
        · simp only [h9, ↓reduceIte]
          by_cases hj : tok - 9 < m
          · simp only [hj, ↓reduceIte, ↓reduceDIte]
            by_cases h1 : sizeSoFar + 1 ≤ s
            · simp only [h1, ↓reduceIte]
              refine ⟨rfl, fun _ => ⟨rfl, rfl, h1, ?_, gates_append_wellFormed hwf hj, ?_, ?_, ?_⟩⟩
              · rw [evalGatesRec_append, ← hvals]; simp [evalGatesRec, evalGate, hj]
              · simp [OracleGate.size, hsum0]
              · rintro (h | h) <;> cases h
              · intro h; cases h
            · simp [h1, TokenLockstepInv]
          · simp [hj, TokenLockstepInv]
        · simp [h9, TokenLockstepInv]
    | 2 =>
        have hsum0 : (gates.map OracleGate.size).sum = sizeSoFar := by simpa using hsum
        by_cases h9 : 9 ≤ tok
        · simp only [h9, ↓reduceIte]
          by_cases hcond : tok - 9 < gates.length ∧ sizeSoFar + 1 ≤ s
          · simp only [hcond.1, hcond.2, and_self, ↓reduceIte]
            refine ⟨rfl, fun _ => ⟨rfl, rfl, hcond.2, ?_, gates_append_wellFormed hwf hcond.1, ?_, ?_, ?_⟩⟩
            · rw [evalGatesRec_append, ← hvals]; rfl
            · simp [OracleGate.size, hsum0]
            · rintro (h | h) <;> cases h
            · intro h; cases h
          · simp [hcond, TokenLockstepInv]
        · simp [h9, TokenLockstepInv]
    | 3 =>
        have hsum0 : (gates.map OracleGate.size).sum = sizeSoFar := by simpa using hsum
        by_cases h9 : 9 ≤ tok
        · simp only [h9, ↓reduceIte]
          by_cases hw : tok - 9 < gates.length
          · simp only [hw, ↓reduceIte]
            refine ⟨rfl, fun _ => ⟨rfl, rfl, hle, hvals, hwf, ?_, ?_, ?_⟩⟩
            · simpa using hsum0
            · intro _; exact ⟨hw, rfl⟩
            · intro h; cases h
          · simp [hw, TokenLockstepInv]
        · simp [h9, TokenLockstepInv]
    | 4 =>
        have hsum0 : (gates.map OracleGate.size).sum = sizeSoFar := by simpa using hsum
        rcases hsaved (Or.inl rfl) with ⟨hsaved_lt, htmp⟩
        by_cases h9 : 9 ≤ tok
        · simp only [h9, ↓reduceIte]
          by_cases hcond : tok - 9 < gates.length ∧ sizeSoFar + 1 ≤ s
          · simp only [hcond.1, hcond.2, and_self, ↓reduceIte]
            refine ⟨rfl, fun _ => ⟨rfl, rfl, hcond.2, ?_,
              gates_append_wellFormed hwf ⟨hsaved_lt, hcond.1⟩, ?_, ?_, ?_⟩⟩
            · rw [evalGatesRec_append, ← hvals, htmp]; rfl
            · simp [OracleGate.size, hsum0]
            · rintro (h | h) <;> cases h
            · intro h; cases h
          · simp [hcond, TokenLockstepInv]
        · simp [h9, TokenLockstepInv]
    | 5 =>
        have hsum0 : (gates.map OracleGate.size).sum = sizeSoFar := by simpa using hsum
        by_cases h9 : 9 ≤ tok
        · simp only [h9, ↓reduceIte]
          by_cases hw : tok - 9 < gates.length
          · simp only [hw, ↓reduceIte]
            refine ⟨rfl, fun _ => ⟨rfl, rfl, hle, hvals, hwf, ?_, ?_, ?_⟩⟩
            · simpa using hsum0
            · intro _; exact ⟨hw, rfl⟩
            · intro h; cases h
          · simp [hw, TokenLockstepInv]
        · simp [h9, TokenLockstepInv]
    | 8 =>
        have hsum0 : (gates.map OracleGate.size).sum = sizeSoFar := by simpa using hsum
        rcases hsaved (Or.inr rfl) with ⟨hsaved_lt, htmp⟩
        by_cases h9 : 9 ≤ tok
        · simp only [h9, ↓reduceIte]
          by_cases hcond : tok - 9 < gates.length ∧ sizeSoFar + 1 ≤ s
          · simp only [hcond.1, hcond.2, and_self, ↓reduceIte]
            refine ⟨rfl, fun _ => ⟨rfl, rfl, hcond.2, ?_,
              gates_append_wellFormed hwf ⟨hsaved_lt, hcond.1⟩, ?_, ?_, ?_⟩⟩
            · rw [evalGatesRec_append, ← hvals, htmp]; rfl
            · simp [OracleGate.size, hsum0]
            · rintro (h | h) <;> cases h
            · intro h; cases h
          · simp [hcond, TokenLockstepInv]
        · simp [h9, TokenLockstepInv]
    | 6 =>
        have hsum6 : (gates.map OracleGate.size).sum + (1 + curWires.length) = sizeSoFar := by
          simpa using hsum
        rcases horacle rfl with ⟨hwires_wf, hqw⟩
        by_cases h8 : tok = 8
        · subst h8
          simp only [beq_self_eq_true, ↓reduceIte]
          refine ⟨rfl, fun _ => ⟨rfl, rfl, hle, ?_, gates_append_wellFormed hwf hwires_wf, ?_, ?_, ?_⟩⟩
          · rw [evalGatesRec_append, ← hvals, hqw]; rfl
          · simp [OracleGate.size]; omega
          · rintro (h | h) <;> cases h
          · intro h; cases h
        · have h8b : (tok == 8) = false := beq_false_of_ne h8
          simp only [h8b, Bool.false_eq_true, ↓reduceIte]
          by_cases h9 : 9 ≤ tok
          · simp only [h9, ↓reduceIte]
            by_cases hcond : tok - 9 < gates.length ∧ sizeSoFar + 1 ≤ s
            · simp only [hcond.1, hcond.2, and_self, ↓reduceIte]
              refine ⟨rfl, fun _ => ⟨rfl, rfl, hcond.2, hvals, hwf, ?_, ?_, ?_⟩⟩
              · simp; omega
              · rintro (h | h) <;> cases h
              · intro _
                refine ⟨fun w hw => ?_, ?_⟩
                · simp only [List.mem_append, List.mem_singleton] at hw
                  rcases hw with hw | rfl
                  · exact hwires_wf w hw
                  · exact hcond.1
                · simp [hqw]
            · simp [hcond, TokenLockstepInv]
          · simp [h9, TokenLockstepInv]
    | 7 =>
        have hsum0 : (gates.map OracleGate.size).sum = sizeSoFar := by simpa using hsum
        by_cases h0 : tok = 0
        · subst h0
          simp only [beq_self_eq_true, ↓reduceIte]
          refine ⟨hveq, fun _ => ⟨hm, hsz, hle, hvals, hwf, ?_, ?_, ?_⟩⟩
          · simpa using hsum0
          · rintro (h | h) <;> cases h
          · intro h; cases h
        · have h0b : (tok == 0) = false := beq_false_of_ne h0
          simp [h0b, TokenLockstepInv]
    | _ + 9 =>
        simp [TokenLockstepInv]
  · have hvf : pst.valid = false := Bool.eq_false_iff.mpr hv
    have hvef : est.valid = false := hveq.symm.trans hvf
    unfold stepParseToken stepCircuitToken
    simp [TokenLockstepInv, hvf, hvef]

/-- Soundness of `evalTokenVec`: if a token vector `v` returns `some (f x)` on every `x`,
then the syntactic parse of `v` is a well-formed `OracleCircuit m` of size `≤ s` computing `f`. -/
theorem evalTokenVec_sound (A : Oracle) (m s : Nat) (f : (Fin m → Bool) → Bool)
    (v : Fin (tokLen s) → Fin (tokAlpha m s))
    (hv : ∀ x : Fin m → Bool, evalTokenVec A m s x v = some (f x)) :
    HasOracleCircuit A m f s := by
  let x0 : Fin m → Bool := fun _ => false
  have hv0 := hv x0
  unfold evalTokenVec at hv0
  dsimp only at hv0
  split at hv0
  · next h9 =>
      let outIdx := (v ⟨0, by unfold tokLen; omega⟩).val - 9
      let gateToks := (List.range (3 * s)).map fun i =>
        if h : i + 1 < tokLen s then (v ⟨i + 1, h⟩).val else 0
      let pstFin := gateToks.foldl (stepParseToken m s) TokenParseState.init
      have hfold : ∀ (x : Fin m → Bool),
          TokenLockstepInv A m s x pstFin
            (gateToks.foldl (stepCircuitToken A m s x) TokenEvalState.init) := by
        intro x
        have hinit : TokenLockstepInv A m s x TokenParseState.init TokenEvalState.init := by
          simp [TokenLockstepInv, TokenParseState.init, TokenEvalState.init, evalGatesRec]
        have hgen : ∀ (toks : List Nat) (p : TokenParseState) (e : TokenEvalState),
            TokenLockstepInv A m s x p e →
            TokenLockstepInv A m s x (toks.foldl (stepParseToken m s) p)
              (toks.foldl (stepCircuitToken A m s x) e) := by
          intro toks
          induction toks with
          | nil => intro p e h; exact h
          | cons t ts ih =>
              intro p e h
              exact ih _ _ (step_preserves_lockstep A m s x p e t h)
        exact hgen gateToks TokenParseState.init TokenEvalState.init hinit
      split at hv0
      · next hcond0 =>
          rcases hfold x0 with ⟨hveq0, hbody0⟩
          have hvalid_e0 : (gateToks.foldl (stepCircuitToken A m s x0) TokenEvalState.init).valid = true := by
            simp only [Bool.and_eq_true] at hcond0; exact hcond0.1.1
          have hvalid_p : pstFin.valid = true := hveq0.trans hvalid_e0
          rcases hbody0 hvalid_p with ⟨hm0, _, hle, hvals0, hwf, hsum, _, _⟩
          have hmode_p : pstFin.mode = 0 ∨ pstFin.mode = 7 := by
            simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hcond0
            rw [hm0]; exact hcond0.1.2
          have hsz_le : (pstFin.gates.map OracleGate.size).sum ≤ s := by
            have hne6 : pstFin.mode ≠ 6 := by rcases hmode_p with h | h <;> omega
            simp only [hne6, ↓reduceIte, Nat.add_zero] at hsum
            omega
          have hout_wf : (pstFin.gates = [] ∧ outIdx = 0) ∨ outIdx < pstFin.gates.length := by
            simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond0
            rcases hcond0.2 with ⟨hemp, ho0⟩ | hlt
            · left
              rw [hvals0] at hemp
              have hlen0 : (evalGatesRec A x0 pstFin.gates []).length = 0 := by
                rw [List.isEmpty_iff_length_eq_zero] at hemp
                exact hemp
              rw [evalGatesRec_length] at hlen0
              exact ⟨List.eq_nil_of_length_eq_zero (by simpa using hlen0), ho0⟩
            · right
              rw [hvals0, evalGatesRec_length] at hlt
              simpa using hlt
          refine ⟨⟨pstFin.gates, outIdx⟩, ⟨hout_wf, hwf⟩, hsz_le, ?_⟩
          funext x
          have hvx := hv x
          unfold evalTokenVec at hvx
          dsimp only at hvx
          simp only [h9, ↓reduceIte] at hvx
          rcases hfold x with ⟨hveqx, hbodyx⟩
          rcases hbodyx hvalid_p with ⟨_, _, _, hvalsx, _, _, _, _⟩
          split at hvx
          · simp only [Option.some.injEq] at hvx
            unfold evalOracleCircuit
            dsimp only
            rw [← hvalsx]
            exact hvx
          · cases hvx
      · cases hv0
  · cases hv0

/-- **Exact Characterization of `HasOracleCircuit` via Padded Token Vectors
(`hasOracleCircuit_iff_exists_tokenVec`):**
An `m`-variable Boolean function `f` has an `A`-oracle circuit of size `≤ s` iff there exists a
token vector `v : Fin (tokLen s) → Fin (tokAlpha m s)` on which `evalTokenVec A m s x v = some (f x)`
for every `x : Fin m → Bool`. -/
theorem hasOracleCircuit_iff_exists_tokenVec (A : Oracle) (m s : Nat) (f : (Fin m → Bool) → Bool) :
    HasOracleCircuit A m f s ↔
      ∃ v : Fin (tokLen s) → Fin (tokAlpha m s), ∀ x : Fin m → Bool, evalTokenVec A m s x v = some (f x) := by
  constructor
  · rintro ⟨C, hwf, hsz, hev⟩
    refine ⟨encodeCircuitVec m s ⟨C, hwf, hsz⟩, fun x => ?_⟩
    rw [evalTokenVec_encodeCircuitVec, hev]
  · rintro ⟨v, hv⟩
    exact evalTokenVec_sound A m s f v hv

/-- Computable `Decidable` instance for `HasOracleCircuit A m f s` via finite token-vector search. -/
instance instDecidableHasOracleCircuit (A : Oracle) (m s : Nat) (f : (Fin m → Bool) → Bool) :
    Decidable (HasOracleCircuit A m f s) :=
  decidable_of_iff _ (hasOracleCircuit_iff_exists_tokenVec A m s f).symm

/-- Cardinality of the set of `m`-variable Boolean functions computable by `A`-oracle circuits
of size `≤ s` is at most `(m + s + 10) ^ (3 * s + 1)`, independently of the oracle `A`. -/
theorem computableFunctionsCard_le (A : Oracle) (m s : Nat) :
    (Finset.univ.filter (fun f : (Fin m → Bool) → Bool => HasOracleCircuit A m f s)).card ≤
      (tokAlpha m s) ^ (tokLen s) := by
  let S := Finset.univ.filter (fun f : (Fin m → Bool) → Bool => HasOracleCircuit A m f s)
  have hsub : S ⊆ Finset.univ.image (fun (v : Fin (tokLen s) → Fin (tokAlpha m s)) =>
      fun x : Fin m → Bool => (evalTokenVec A m s x v).getD false) := by
    intro f hf
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hf
    obtain ⟨v, hv⟩ := (hasOracleCircuit_iff_exists_tokenVec A m s f).mp hf
    refine Finset.mem_image.mpr ⟨v, Finset.mem_univ _, ?_⟩
    funext x
    rw [hv x]
    rfl
  calc S.card
      ≤ (Finset.univ.image (fun (v : Fin (tokLen s) → Fin (tokAlpha m s)) =>
          fun x : Fin m → Bool => (evalTokenVec A m s x v).getD false)).card :=
        Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset (Fin (tokLen s) → Fin (tokAlpha m s))).card := Finset.card_image_le
    _ = (tokAlpha m s) ^ (tokLen s) := by simp [Fintype.card_pi, Fintype.card_fin]

/-- **Quantitative Oracle-Independent Shannon Counting (`ahk17_almost_all_functions_oracle_hard`):**
For every oracle `A` and every `m, s`, at least `2 ^ (2 ^ m) - (m + s + 10) ^ (3 * s + 1)`
distinct `m`-variable Boolean functions require `A`-oracle circuit size strictly greater than `s`. -/
theorem ahk17_almost_all_functions_oracle_hard (A : Oracle) (m s : Nat) :
    2 ^ (2 ^ m) - (tokAlpha m s) ^ (tokLen s) ≤
      (Finset.univ.filter (fun f : (Fin m → Bool) → Bool => ¬ HasOracleCircuit A m f s)).card := by
  have htot : (Finset.univ : Finset ((Fin m → Bool) → Bool)).card = 2 ^ (2 ^ m) := by
    simp [Fintype.card_pi, Fintype.card_bool, Fintype.card_fin]
  have hsum :
      (Finset.univ.filter (fun f : (Fin m → Bool) → Bool => HasOracleCircuit A m f s)).card +
      (Finset.univ.filter (fun f : (Fin m → Bool) → Bool => ¬ HasOracleCircuit A m f s)).card =
      2 ^ (2 ^ m) := by
    rw [← htot]
    exact Finset.card_filter_add_card_filter_not (fun f : (Fin m → Bool) → Bool => HasOracleCircuit A m f s)
  have hle := computableFunctionsCard_le A m s
  omega

/-- **Oracle-Independent Shannon Counting Theorem (`ahk17_oracle_shannon_counting`):**
For EVERY oracle `A` (even undecidable) and any `m, s` with `(m + s + 10) ^ (3 * s + 1) < 2 ^ (2 ^ m)`,
there exists an `m`-variable truth table `T` of length `2 ^ m` outside `MCSP^A` at threshold `s`. -/
theorem ahk17_oracle_shannon_counting (A : Oracle) {m s : Nat}
    (hlt : (tokAlpha m s) ^ (tokLen s) < 2 ^ (2 ^ m)) :
    ∃ T : Word, T.length = 2 ^ m ∧ ¬ OracleMCSPPair A m T s ∧ ¬ OracleMCSP A (encodeMCSP m T s) := by
  have hpos :
      0 < (Finset.univ.filter (fun f : (Fin m → Bool) → Bool => ¬ HasOracleCircuit A m f s)).card := by
    have h := ahk17_almost_all_functions_oracle_hard A m s
    omega
  obtain ⟨f, hf⟩ := Finset.card_pos.mp hpos
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf
  refine ⟨encodeTT m f, encodeTT_length m f, ?_, ?_⟩
  · intro hpair
    exact hf (by simpa [OracleMCSPPair] using hpair.2)
  · intro hmcsp
    exact hf (by simpa [oracleMCSP_encodeMCSP_iff (encodeTT_length m f)] using hmcsp)

/-- Arithmetic helper: `m + 10 ≤ 2 ^ (m - 1)` for every `m ≥ 5`. -/
theorem add_ten_le_pow_pred {m : Nat} (hm : 5 ≤ m) : m + 10 ≤ 2 ^ (m - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  induction k with
  | zero => norm_num
  | succ k ih =>
      have h1 : 5 + (k + 1) - 1 = (5 + k - 1) + 1 := by omega
      rw [h1, pow_succ]
      omega

/-- **Asymptotic Oracle-Independent Shannon Lower Bound (`ahk17_oracle_shannon_lower_bound`):**
For EVERY oracle `A`, every `m ≥ 5`, and every `s` satisfying `m * (3 * s + 1) < 2 ^ m`
(in particular `s = Ω(2 ^ m / m)`), there exists an `m`-variable truth table `T` requiring
`A`-oracle circuit size strictly greater than `s`. -/
theorem ahk17_oracle_shannon_lower_bound (A : Oracle) {m s : Nat}
    (hm : 5 ≤ m) (hs : m * (3 * s + 1) < 2 ^ m) :
    ∃ T : Word, T.length = 2 ^ m ∧ ¬ OracleMCSPPair A m T s ∧ ¬ OracleMCSP A (encodeMCSP m T s) := by
  apply ahk17_oracle_shannon_counting A
  have hhalf : m + 10 ≤ 2 ^ (m - 1) := add_ten_le_pow_pred hm
  have hs_le : s ≤ 2 ^ (m - 1) := by
    have hpow : 2 ^ m = 2 * 2 ^ (m - 1) := by
      have : m = (m - 1) + 1 := by omega
      conv_lhs => rw [this, pow_succ, Nat.mul_comm]
    have hmul : 2 * s ≤ m * (3 * s + 1) := by nlinarith
    omega
  have halpha : tokAlpha m s ≤ 2 ^ m := by
    unfold tokAlpha
    have hpow : 2 ^ m = 2 ^ (m - 1) + 2 ^ (m - 1) := by
      have : m = (m - 1) + 1 := by omega
      conv_lhs => rw [this, pow_succ]
      omega
    omega
  calc (tokAlpha m s) ^ (tokLen s)
      ≤ (2 ^ m) ^ (3 * s + 1) := Nat.pow_le_pow_left halpha (3 * s + 1)
    _ = 2 ^ (m * (3 * s + 1)) := (Nat.pow_mul 2 m (3 * s + 1)).symm
    _ < 2 ^ (2 ^ m) := Nat.pow_lt_pow_right (by omega) hs

/-! ## Section 7: Total Flat-Instruction Oracle Circuit Codec for Space-Bounded Simulation -/

/-- Appending a single bit `b` to an LSB-first binary word `bs` adds `(if b then 1 else 0) * 2 ^ bs.length`
to `bitsVal bs`. -/
theorem bitsVal_append_singleton (bs : Word) (b : Bool) :
    bitsVal (bs ++ [b]) = bitsVal bs + (if b then 1 else 0) * 2 ^ bs.length := by
  induction bs with
  | nil => cases b <;> simp [bitsVal]
  | cons a rest ih =>
      simp only [List.cons_append, bitsVal, List.length_cons, ih, pow_succ]
      ring

/-- Extracting bit `k` from `bitsVal bs` recovers `bs.getD k false`. -/
theorem bitsVal_bitAt (bs : Word) (k : Nat) :
    (bitsVal bs / 2 ^ k) % 2 = if bs.getD k false then 1 else 0 := by
  induction bs generalizing k with
  | nil => simp [bitsVal]
  | cons a rest ih =>
      cases k with
      | zero =>
          cases a <;> simp [bitsVal]
      | succ k =>
          have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ, Nat.mul_comm]
          rw [hpow, ← Nat.div_div_eq_div_mul]
          have hdiv : bitsVal (a :: rest) / 2 = bitsVal rest := by
            cases a
            · simp [bitsVal]
            · simp [bitsVal]; omega
          rw [hdiv]
          simpa using ih k

/-- Radix base for one flat circuit instruction `(op, a, b)` at input width `m` and size budget `s`. -/
def instBase (m s : Nat) : Nat :=
  9 * (m + s + 1) * (m + s + 1)

/-- Total number of flat-instruction circuit codes at input width `m` and size budget `s`. -/
def instCodeBound (m s : Nat) : Nat :=
  (s + 1) * (instBase m s) ^ s

/-- `instBase m s` is always at least `9`. -/
theorem instBase_pos (m s : Nat) : 9 ≤ instBase m s := by
  unfold instBase
  have : 1 ≤ (m + s + 1) * (m + s + 1) := Nat.mul_pos (by omega) (by omega)
  have hmul : 9 * (m + s + 1) * (m + s + 1) = 9 * ((m + s + 1) * (m + s + 1)) := by ring
  omega

/-- Pack a single flat instruction `(op, a, b)` with `op < 9`, `a < W`, `b < W` into `Nat`. -/
def packInst (W op a b : Nat) : Nat :=
  op + 9 * (a + W * b)

/-- Unpacking `packInst W op a b` recovers `(op, a, b)` whenever `op < 9` and `a < W`. -/
theorem unpack_packInst {W op a b : Nat} (hop : op < 9) (ha : a < W) :
    packInst W op a b % 9 = op ∧
    (packInst W op a b / 9) % W = a ∧
    (packInst W op a b / 9) / W = b := by
  have hdiv : packInst W op a b / 9 = a + W * b := by
    unfold packInst
    rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hop, Nat.zero_add]
  refine ⟨?_, ?_, ?_⟩
  · unfold packInst; rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hop]
  · rw [hdiv, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha]
  · rw [hdiv, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt ha, Nat.zero_add]

/-- `packInst (m + s + 1) op a b < instBase m s` whenever `op < 9`, `a < m + s + 1`, and
`b < m + s + 1`. -/
theorem packInst_lt_instBase {m s op a b : Nat}
    (hop : op < 9) (ha : a < m + s + 1) (hb : b < m + s + 1) :
    packInst (m + s + 1) op a b < instBase m s := by
  unfold packInst instBase
  set W := m + s + 1
  have h1 : a + W * b < W * W := by
    have : W * b + W ≤ W * W := by
      calc W * b + W = W * (b + 1) := by ring
        _ ≤ W * W := Nat.mul_le_mul_left W hb
    omega
  have : 9 * (a + W * b) + 9 ≤ 9 * (W * W) := by
    calc 9 * (a + W * b) + 9 = 9 * ((a + W * b) + 1) := by ring
      _ ≤ 9 * (W * W) := Nat.mul_le_mul_left 9 h1
  have hmul : 9 * W * W = 9 * (W * W) := by ring
  omega

/-- Execute one total flat instruction `inst` on `(vals, qWord)`. Every out-of-range wire defaults
safely so every instruction stream corresponds to a well-formed `OracleCircuit m` of size `≤ s`. -/
def stepInst (A : Oracle) (m W : Nat) (x : Fin m → Bool)
    (st : List Bool × Word) (inst : Nat) : List Bool × Word :=
  let op := inst % 9
  let rest := inst / 9
  let a := rest % W
  let b := rest / W
  match op with
  | 0 => st
  | 1 => (st.1 ++ [false], st.2)
  | 2 => (st.1 ++ [true], st.2)
  | 3 => (st.1 ++ [if h : a < m then x ⟨a, h⟩ else false], st.2)
  | 4 => (st.1 ++ [if a < st.1.length then !(st.1.getD a false) else false], st.2)
  | 5 => (st.1 ++ [if a < st.1.length ∧ b < st.1.length
            then st.1.getD a false && st.1.getD b false else false], st.2)
  | 6 => (st.1 ++ [if a < st.1.length ∧ b < st.1.length
            then st.1.getD a false || st.1.getD b false else false], st.2)
  | 7 => if a < st.1.length then (st.1, st.2 ++ [st.1.getD a false]) else st
  | _ => (st.1 ++ [A st.2], [])

/-- Execute `k` base-`instBase m s` instructions packed in `rem`. -/
def evalInstLoop (A : Oracle) (m s : Nat) (x : Fin m → Bool) :
    Nat → Nat → List Bool × Word → List Bool × Word
  | 0, _, st => st
  | k + 1, rem, st =>
      let B := instBase m s
      evalInstLoop A m s x k (rem / B) (stepInst A m (m + s + 1) x st (rem % B))

/-- Total circuit evaluator for a flat natural-number code `code : Nat`: extracts `outIdx = code % (s + 1)`
and runs `s` base-`instBase m s` instructions starting from `([], [])`. -/
def evalInstCode (A : Oracle) (m s code : Nat) (x : Fin m → Bool) : Bool :=
  let outIdx := code % (s + 1)
  let finSt := evalInstLoop A m s x s (code / (s + 1)) ([], [])
  if outIdx < finSt.1.length then finSt.1.getD outIdx false else false

/-- Single-step symbolic compiler mirroring `stepInst`: maps `(gates, pendingWires)` to the
updated gate list and pending oracle-query wire list. -/
def compileStepInst (m W : Nat) (st : List OracleGate × List Nat) (inst : Nat) :
    List OracleGate × List Nat :=
  let op := inst % 9
  let rest := inst / 9
  let a := rest % W
  let b := rest / W
  match op with
  | 0 => st
  | 1 => (st.1 ++ [.constGate false], st.2)
  | 2 => (st.1 ++ [.constGate true], st.2)
  | 3 => (st.1 ++ [if a < m then .inputGate a else .constGate false], st.2)
  | 4 => (st.1 ++ [if a < st.1.length then .notGate a else .constGate false], st.2)
  | 5 => (st.1 ++ [if a < st.1.length ∧ b < st.1.length
            then .andGate a b else .constGate false], st.2)
  | 6 => (st.1 ++ [if a < st.1.length ∧ b < st.1.length
            then .orGate a b else .constGate false], st.2)
  | 7 => if a < st.1.length then (st.1, st.2 ++ [a]) else st
  | _ => (st.1 ++ [.oracleGate st.2], [])

/-- Symbolic loop compiler for `k` instructions packed in `rem`. -/
def compileInstLoop (m s : Nat) :
    Nat → Nat → List OracleGate × List Nat → List OracleGate × List Nat
  | 0, _, st => st
  | k + 1, rem, st =>
      let B := instBase m s
      compileInstLoop m s k (rem / B) (compileStepInst m (m + s + 1) st (rem % B))

/-- Lockstep invariant connecting `compileStepInst` and `stepInst`: well-formedness, size potential
`(gates.map size).sum + pending.length`, and exact wire-value agreement on every input `x`. -/
private theorem compileStepInst_lockstep (A : Oracle) (m W : Nat) (x : Fin m → Bool)
    (gs : List OracleGate) (pw : List Nat) (inst : Nat)
    (hwf : ∀ i (hi : i < gs.length), gs[i].WellFormed m i)
    (hpw : ∀ w ∈ pw, w < gs.length) :
    let res := compileStepInst m W (gs, pw) inst
    (∀ i (hi : i < res.1.length), res.1[i].WellFormed m i) ∧
    (∀ w ∈ res.2, w < res.1.length) ∧
    (res.1.map OracleGate.size).sum + res.2.length ≤
      (gs.map OracleGate.size).sum + pw.length + 1 ∧
    stepInst A m W x (evalGatesRec A x gs [], pw.map fun w => (evalGatesRec A x gs []).getD w false) inst =
      (evalGatesRec A x res.1 [], res.2.map fun w => (evalGatesRec A x res.1 []).getD w false) := by
  have hlen : (evalGatesRec A x gs []).length = gs.length := by simp [evalGatesRec_length]
  have happ_wf : ∀ g : OracleGate, g.WellFormed m gs.length →
      ∀ i (hi : i < (gs ++ [g]).length), (gs ++ [g])[i].WellFormed m i := by
    intro g hg i hi
    simp only [List.length_append, List.length_singleton] at hi
    by_cases hlt : i < gs.length
    · rw [List.getElem_append_left hlt]; exact hwf i hlt
    · have hi_eq : i = gs.length := by omega
      subst hi_eq; simp [hg]
  have happ_eval : ∀ g : OracleGate,
      evalGatesRec A x (gs ++ [g]) [] =
        evalGatesRec A x gs [] ++ [evalGate A x (evalGatesRec A x gs []) g] := by
    intro g; simp [evalGatesRec_append, evalGatesRec]
  have happ_pw : ∀ (g : OracleGate) (w : Nat), w ∈ pw →
      (evalGatesRec A x gs [] ++ [evalGate A x (evalGatesRec A x gs []) g]).getD w false =
        (evalGatesRec A x gs []).getD w false := by
    intro g w hw
    have hwlt : w < (evalGatesRec A x gs []).length := by rw [hlen]; exact hpw w hw
    simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hwlt]
  set a := (inst / 9) % W with ha_def
  set b := (inst / 9) / W with hb_def
  rcases hop : inst % 9 with _ | _ | _ | _ | _ | _ | _ | _ | op'
  · simp only [compileStepInst, stepInst, hop]; exact ⟨hwf, hpw, by omega, trivial⟩
  · simp only [compileStepInst, stepInst, hop]
    refine ⟨happ_wf (.constGate false) trivial, fun w hw => by simp [Nat.lt_succ_of_lt (hpw w hw)],
      by simp [OracleGate.size]; omega, ?_⟩
    rw [happ_eval]; apply Prod.ext
    · simp [evalGate]
    · exact (List.map_congr_left fun w hw => happ_pw (.constGate false) w hw).symm
  · simp only [compileStepInst, stepInst, hop]
    refine ⟨happ_wf (.constGate true) trivial, fun w hw => by simp [Nat.lt_succ_of_lt (hpw w hw)],
      by simp [OracleGate.size]; omega, ?_⟩
    rw [happ_eval]; apply Prod.ext
    · simp [evalGate]
    · exact (List.map_congr_left fun w hw => happ_pw (.constGate true) w hw).symm
  · simp only [compileStepInst, stepInst, hop, ← ha_def]
    by_cases ha : a < m
    · simp only [ha, ↓reduceIte, ↓reduceDIte]
      refine ⟨happ_wf (.inputGate a) ha, fun w hw => by simp [Nat.lt_succ_of_lt (hpw w hw)],
        by simp [OracleGate.size]; omega, ?_⟩
      rw [happ_eval]; apply Prod.ext
      · simp [evalGate, ha]
      · exact (List.map_congr_left fun w hw => happ_pw (.inputGate a) w hw).symm
    · simp only [ha, ↓reduceIte, ↓reduceDIte]
      refine ⟨happ_wf (.constGate false) trivial, fun w hw => by simp [Nat.lt_succ_of_lt (hpw w hw)],
        by simp [OracleGate.size]; omega, ?_⟩
      rw [happ_eval]; apply Prod.ext
      · simp [evalGate]
      · exact (List.map_congr_left fun w hw => happ_pw (.constGate false) w hw).symm
  · simp only [compileStepInst, stepInst, hop, ← ha_def]
    by_cases ha : a < gs.length
    · simp only [ha, hlen, ↓reduceIte]
      refine ⟨happ_wf (.notGate a) ha, fun w hw => by simp [Nat.lt_succ_of_lt (hpw w hw)],
        by simp [OracleGate.size]; omega, ?_⟩
      rw [happ_eval]; apply Prod.ext
      · simp [evalGate]
      · exact (List.map_congr_left fun w hw => happ_pw (.notGate a) w hw).symm
    · simp only [ha, hlen, ↓reduceIte]
      refine ⟨happ_wf (.constGate false) trivial, fun w hw => by simp [Nat.lt_succ_of_lt (hpw w hw)],
        by simp [OracleGate.size]; omega, ?_⟩
      rw [happ_eval]; apply Prod.ext
      · simp [evalGate]
      · exact (List.map_congr_left fun w hw => happ_pw (.constGate false) w hw).symm
  · simp only [compileStepInst, stepInst, hop, ← ha_def, ← hb_def]
    by_cases hab : a < gs.length ∧ b < gs.length
    · simp only [hab, hlen]
      refine ⟨happ_wf (.andGate a b) hab, fun w hw => by simp [Nat.lt_succ_of_lt (hpw w hw)],
        by simp [OracleGate.size]; omega, ?_⟩
      rw [happ_eval]; apply Prod.ext
      · simp [evalGate]
      · exact (List.map_congr_left fun w hw => happ_pw (.andGate a b) w hw).symm
    · simp only [hab, hlen]
      refine ⟨happ_wf (.constGate false) trivial, fun w hw => by simp [Nat.lt_succ_of_lt (hpw w hw)],
        by simp [OracleGate.size]; omega, ?_⟩
      rw [happ_eval]; apply Prod.ext
      · simp [evalGate]
      · exact (List.map_congr_left fun w hw => happ_pw (.constGate false) w hw).symm
  · simp only [compileStepInst, stepInst, hop, ← ha_def, ← hb_def]
    by_cases hab : a < gs.length ∧ b < gs.length
    · simp only [hab, hlen]
      refine ⟨happ_wf (.orGate a b) hab, fun w hw => by simp [Nat.lt_succ_of_lt (hpw w hw)],
        by simp [OracleGate.size]; omega, ?_⟩
      rw [happ_eval]; apply Prod.ext
      · simp [evalGate]
      · exact (List.map_congr_left fun w hw => happ_pw (.orGate a b) w hw).symm
    · simp only [hab, hlen]
      refine ⟨happ_wf (.constGate false) trivial, fun w hw => by simp [Nat.lt_succ_of_lt (hpw w hw)],
        by simp [OracleGate.size]; omega, ?_⟩
      rw [happ_eval]; apply Prod.ext
      · simp [evalGate]
      · exact (List.map_congr_left fun w hw => happ_pw (.constGate false) w hw).symm
  · simp only [compileStepInst, stepInst, hop, ← ha_def]
    by_cases ha : a < gs.length
    · simp only [ha, hlen, ↓reduceIte]
      refine ⟨hwf, fun w hw => by simp at hw; rcases hw with hw | rfl; exact hpw w hw; exact ha,
        by simp; omega, by simp⟩
    · simp only [ha, hlen, ↓reduceIte]
      exact ⟨hwf, hpw, by omega, trivial⟩
  · simp only [compileStepInst, stepInst, hop]
    refine ⟨happ_wf (.oracleGate pw) hpw, fun w hw => by simp at hw,
      by simp [OracleGate.size]; omega, ?_⟩
    rw [happ_eval]; simp [evalGate]

/-- Soundness of `evalInstCode`: every flat natural-number code `code : Nat` denotes a well-formed
`OracleCircuit m` of size `≤ s`. -/
theorem evalInstCode_sound (A : Oracle) (m s code : Nat) :
    HasOracleCircuit A m (evalInstCode A m s code) s := by
  have hloop : ∀ k rem gs pw,
      (∀ i (hi : i < gs.length), gs[i].WellFormed m i) →
      (∀ w ∈ pw, w < gs.length) →
      let res := compileInstLoop m s k rem (gs, pw)
      (∀ i (hi : i < res.1.length), res.1[i].WellFormed m i) ∧
      (res.1.map OracleGate.size).sum + res.2.length ≤
        (gs.map OracleGate.size).sum + pw.length + k ∧
      ∀ x, evalInstLoop A m s x k rem
        (evalGatesRec A x gs [], pw.map fun w => (evalGatesRec A x gs []).getD w false) =
        (evalGatesRec A x res.1 [], res.2.map fun w => (evalGatesRec A x res.1 []).getD w false) := by
    intro k
    induction k with
    | zero => intro rem gs pw hwf _; exact ⟨hwf, by simp [compileInstLoop], fun _ => rfl⟩
    | succ k ih =>
        intro rem gs pw hwf hpw
        have hstep0 := compileStepInst_lockstep A m (m + s + 1) (fun _ => false) gs pw
          (rem % instBase m s) hwf hpw
        set st1 := compileStepInst m (m + s + 1) (gs, pw) (rem % instBase m s)
        have hrec := ih (rem / instBase m s) st1.1 st1.2 hstep0.1 hstep0.2.1
        have hcomp_eq : compileInstLoop m s (k + 1) rem (gs, pw) =
            compileInstLoop m s k (rem / instBase m s) (st1.1, st1.2) := rfl
        refine ⟨hrec.1, ?_, fun x => ?_⟩
        · rw [hcomp_eq]; have := hstep0.2.2.1; have := hrec.2.1; omega
        · simp only [evalInstLoop, compileInstLoop]
          have hstepx := compileStepInst_lockstep A m (m + s + 1) x gs pw (rem % instBase m s) hwf hpw
          rw [hstepx.2.2.2]
          exact hrec.2.2 x
  have hfin := hloop s (code / (s + 1)) [] [] (fun _ hi => by simp at hi) (fun _ hw => by simp at hw)
  set res := compileInstLoop m s s (code / (s + 1)) ([], [])
  set outIdx := code % (s + 1)
  by_cases hout : outIdx < res.1.length
  · refine ⟨{ gates := res.1, output := outIdx }, ⟨Or.inr hout, hfin.1⟩, ?_, ?_⟩
    · have hsz := hfin.2.1; simp [OracleCircuit.size] at hsz ⊢; omega
    · funext x
      have hx := hfin.2.2 x
      simp only [evalGatesRec, List.map_nil] at hx
      unfold evalInstCode evalOracleCircuit
      dsimp only
      rw [hx]
      have hlen : (evalGatesRec A x res.1 []).length = res.1.length := by simp [evalGatesRec_length]
      have hout' : code % (s + 1) < (evalGatesRec A x res.1 []).length := by
        dsimp only [outIdx] at hout; omega
      change (evalGatesRec A x res.1 []).getD outIdx false =
        if outIdx < (evalGatesRec A x res.1 []).length then
          (evalGatesRec A x res.1 []).getD outIdx false else false
      rw [ite_eq_left (by dsimp only [outIdx]; exact hout')]
  · refine ⟨{ gates := [], output := 0 }, ⟨Or.inl ⟨rfl, rfl⟩, fun _ hi => by simp at hi⟩,
      by simp [OracleCircuit.size], ?_⟩
    funext x
    have hx := hfin.2.2 x
    simp only [evalGatesRec, List.map_nil] at hx
    unfold evalInstCode evalOracleCircuit
    dsimp only
    rw [hx]
    have hlen : (evalGatesRec A x res.1 []).length = res.1.length := by simp [evalGatesRec_length]
    change false =
      if outIdx < (evalGatesRec A x res.1 []).length then
        (evalGatesRec A x res.1 []).getD outIdx false else false
    rw [ite_eq_right (by omega)]

/-- Flatten one `OracleGate` into `g.size` flat instructions (using radix width `W = m + s + 1`). -/
def gateToFlatInsts (W : Nat) : OracleGate → List Nat
  | .constGate false => [packInst W 1 0 0]
  | .constGate true => [packInst W 2 0 0]
  | .inputGate j => [packInst W 3 j 0]
  | .notGate w => [packInst W 4 w 0]
  | .andGate w₁ w₂ => [packInst W 5 w₁ w₂]
  | .orGate w₁ w₂ => [packInst W 6 w₁ w₂]
  | .oracleGate ws => ws.map (fun w => packInst W 7 w 0) ++ [packInst W 8 0 0]

/-- `gateToFlatInsts W g` has length exactly `g.size`. -/
theorem gateToFlatInsts_length (W : Nat) (g : OracleGate) :
    (gateToFlatInsts W g).length = g.size := by
  cases g with
  | constGate b => cases b <;> rfl
  | inputGate _ => rfl
  | notGate _ => rfl
  | andGate _ _ => rfl
  | orGate _ _ => rfl
  | oracleGate ws => simp [gateToFlatInsts, OracleGate.size]

/-- Pack a list of instructions `insts` in base `B` (LSB-first). -/
def packInstList (B : Nat) : List Nat → Nat
  | [] => 0
  | d :: ds => d + B * packInstList B ds

/-- `packInstList B insts < B ^ insts.length` whenever every element is `< B`. -/
theorem packInstList_lt {B : Nat} (insts : List Nat) (h : ∀ d ∈ insts, d < B) :
    packInstList B insts < B ^ insts.length := by
  induction insts with
  | nil => simp [packInstList]
  | cons d ds ih =>
      simp only [packInstList, List.length_cons, pow_succ]
      have hd : d < B := h d (by simp)
      have hds : packInstList B ds < B ^ ds.length := ih (fun x hx => h x (by simp [hx]))
      have hmul : B * packInstList B ds + B ≤ B ^ ds.length * B := by
        calc B * packInstList B ds + B = (packInstList B ds + 1) * B := by ring
          _ ≤ B ^ ds.length * B := Nat.mul_le_mul_right B hds
      omega

/-- Running `evalInstLoop` on `packInstList (instBase m s) insts` executes `insts` in order
followed by `k - insts.length` zero (NOP) instructions whenever `insts.length ≤ k` and every
element is `< instBase m s`. -/
private theorem evalInstLoop_packInstList (A : Oracle) (m s : Nat) (x : Fin m → Bool)
    (k : Nat) (insts : List Nat) (hk : insts.length ≤ k)
    (hb : ∀ d ∈ insts, d < instBase m s) (st : List Bool × Word) :
    evalInstLoop A m s x k (packInstList (instBase m s) insts) st =
      insts.foldl (stepInst A m (m + s + 1) x) st := by
  induction k generalizing insts st with
  | zero =>
      cases insts with
      | nil => rfl
      | cons _ _ => simp at hk
  | succ k ih =>
      cases insts with
      | nil =>
          simp only [packInstList, evalInstLoop, Nat.zero_div, Nat.zero_mod, List.foldl_nil]
          have h0 : stepInst A m (m + s + 1) x st 0 = st := by simp [stepInst]
          rw [h0]
          simpa [packInstList] using ih [] (Nat.zero_le k) (fun _ h => by simp at h) st
      | cons d ds =>
          have hd : d < instBase m s := hb d (by simp)
          have hBpos : 0 < instBase m s := lt_of_lt_of_le (by omega) (instBase_pos m s)
          have hmod : packInstList (instBase m s) (d :: ds) % instBase m s = d := by
            simp only [packInstList, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hd]
          have hdiv : packInstList (instBase m s) (d :: ds) / instBase m s =
              packInstList (instBase m s) ds := by
            simp only [packInstList, Nat.add_mul_div_left _ _ hBpos, Nat.div_eq_of_lt hd, Nat.zero_add]
          simp only [evalInstLoop, hmod, hdiv, List.foldl_cons]
          exact ih ds (by simp at hk; omega) (fun u hu => hb u (by simp [hu])) _

/-- Executing `gateToFlatInsts (m + s + 1) g` via `stepInst` advances `(vals, [])` by `evalGate`. -/
private theorem foldl_stepInst_gate (A : Oracle) (m s : Nat) (x : Fin m → Bool)
    (g : OracleGate) (vals : List Bool) (hg : g.WellFormed m vals.length) (hv : vals.length ≤ s) :
    (gateToFlatInsts (m + s + 1) g).foldl (stepInst A m (m + s + 1) x) (vals, []) =
      (vals ++ [evalGate A x vals g], []) := by
  set W := m + s + 1
  cases g with
  | constGate b =>
      cases b
      · have hu := unpack_packInst (W := W) (op := 1) (a := 0) (b := 0) (by omega) (by omega)
        simp [gateToFlatInsts, stepInst, evalGate, hu.1]
      · have hu := unpack_packInst (W := W) (op := 2) (a := 0) (b := 0) (by omega) (by omega)
        simp [gateToFlatInsts, stepInst, evalGate, hu.1]
  | inputGate j =>
      simp only [OracleGate.WellFormed] at hg
      have hu := unpack_packInst (W := W) (op := 3) (a := j) (b := 0) (by omega) (by omega)
      simp [gateToFlatInsts, stepInst, evalGate, hu.1, hu.2.1, hg]
  | notGate w =>
      simp only [OracleGate.WellFormed] at hg
      have hu := unpack_packInst (W := W) (op := 4) (a := w) (b := 0) (by omega) (by omega)
      simp [gateToFlatInsts, stepInst, evalGate, hu.1, hu.2.1, hg]
  | andGate w₁ w₂ =>
      simp only [OracleGate.WellFormed] at hg
      have hu := unpack_packInst (W := W) (op := 5) (a := w₁) (b := w₂) (by omega) (by omega)
      simp [gateToFlatInsts, stepInst, evalGate, hu.1, hu.2.1, hu.2.2, hg.1, hg.2]
  | orGate w₁ w₂ =>
      simp only [OracleGate.WellFormed] at hg
      have hu := unpack_packInst (W := W) (op := 6) (a := w₁) (b := w₂) (by omega) (by omega)
      simp [gateToFlatInsts, stepInst, evalGate, hu.1, hu.2.1, hu.2.2, hg.1, hg.2]
  | oracleGate ws =>
      simp only [OracleGate.WellFormed] at hg
      have hws : ∀ (us : List Nat) (q : Word), (∀ w ∈ us, w < vals.length) →
          (us.map fun w => packInst W 7 w 0).foldl (stepInst A m W x) (vals, q) =
            (vals, q ++ us.map fun w => vals.getD w false) := by
        intro us
        induction us with
        | nil => intro q _; simp
        | cons u us ih =>
            intro q hus
            have hu_lt : u < vals.length := hus u (by simp)
            have hu := unpack_packInst (W := W) (op := 7) (a := u) (b := 0) (by omega) (by omega)
            simp only [List.map_cons, List.foldl_cons]
            have hst : stepInst A m W x (vals, q) (packInst W 7 u 0) =
                (vals, q ++ [vals.getD u false]) := by
              simp [stepInst, hu.1, hu.2.1, hu_lt]
            rw [hst, ih (q ++ [vals.getD u false]) (fun w hw => hus w (by simp [hw]))]
            simp
      simp only [gateToFlatInsts, List.foldl_append, List.foldl_cons, List.foldl_nil]
      rw [hws ws [] hg]
      have hu8 := unpack_packInst (W := W) (op := 8) (a := 0) (b := 0) (by omega) (by omega)
      simp [stepInst, evalGate, hu8.1]

/-- **Exact Flat-Instruction Characterization of `HasOracleCircuit`
(`hasOracleCircuit_iff_exists_instCode`):**
An `m`-variable Boolean function `f` has an `A`-oracle circuit of size `≤ s` iff there exists a
flat code `code < instCodeBound m s` such that `evalInstCode A m s code = f`. -/
theorem hasOracleCircuit_iff_exists_instCode (A : Oracle) (m : Nat)
    (f : (Fin m → Bool) → Bool) (s : Nat) :
    HasOracleCircuit A m f s ↔
      ∃ code < instCodeBound m s, ∀ x, evalInstCode A m s code x = f x := by
  constructor
  · rintro ⟨C, hwf, hsz, heval⟩
    set W := m + s + 1
    let insts := C.gates.flatMap (gateToFlatInsts W)
    have hinsts_len : insts.length ≤ s := by
      have hlen : insts.length = (C.gates.map OracleGate.size).sum := by
        dsimp only [insts]
        induction C.gates with
        | nil => rfl
        | cons g gs ih => simp [gateToFlatInsts_length, ih]
      simpa [OracleCircuit.size] using hlen ▸ hsz
    have hgates_le : C.gates.length ≤ s := by
      have h1 : C.gates.length ≤ C.size := by
        unfold OracleCircuit.size
        induction C.gates with
        | nil => simp
        | cons g gs ih =>
            have hg := g.size_pos
            simp only [List.length_cons, List.map_cons, List.sum_cons]
            omega
      omega
    have hinsts_lt : ∀ d ∈ insts, d < instBase m s := by
      intro d hd
      simp only [insts, List.mem_flatMap] at hd
      rcases hd with ⟨g, hg_mem, hd_g⟩
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hg_mem
      have hgi_wf : C.gates[i].WellFormed m i := hwf.2 i hi
      cases hge : C.gates[i] with
      | constGate b =>
          rw [hge] at hd_g; cases b <;>
            (simp [gateToFlatInsts] at hd_g; subst hd_g; exact packInst_lt_instBase (by omega) (by omega) (by omega))
      | inputGate j =>
          rw [hge] at hd_g hgi_wf; simp [OracleGate.WellFormed] at hgi_wf
          simp [gateToFlatInsts] at hd_g; subst hd_g
          exact packInst_lt_instBase (by omega) (by omega) (by omega)
      | notGate w =>
          rw [hge] at hd_g hgi_wf; simp [OracleGate.WellFormed] at hgi_wf
          simp [gateToFlatInsts] at hd_g; subst hd_g
          exact packInst_lt_instBase (by omega) (by omega) (by omega)
      | andGate w₁ w₂ =>
          rw [hge] at hd_g hgi_wf; simp [OracleGate.WellFormed] at hgi_wf
          simp [gateToFlatInsts] at hd_g; subst hd_g
          exact packInst_lt_instBase (by omega) (by omega) (by omega)
      | orGate w₁ w₂ =>
          rw [hge] at hd_g hgi_wf; simp [OracleGate.WellFormed] at hgi_wf
          simp [gateToFlatInsts] at hd_g; subst hd_g
          exact packInst_lt_instBase (by omega) (by omega) (by omega)
      | oracleGate ws =>
          rw [hge] at hd_g hgi_wf; simp [OracleGate.WellFormed] at hgi_wf
          simp [gateToFlatInsts] at hd_g
          rcases hd_g with ⟨w, hw, rfl⟩ | rfl
          · have := hgi_wf w hw
            exact packInst_lt_instBase (by omega) (by omega) (by omega)
          · exact packInst_lt_instBase (by omega) (by omega) (by omega)
    let rem := packInstList (instBase m s) insts
    have hrem_lt : rem < (instBase m s) ^ s :=
      lt_of_lt_of_le (packInstList_lt insts hinsts_lt)
        (Nat.pow_le_pow_right (by have := instBase_pos m s; omega) hinsts_len)
    have hout_lt : C.output < s + 1 := by
      rcases hwf.1 with ⟨_, h0⟩ | hlt <;> omega
    let code := C.output + (s + 1) * rem
    have hcode_lt : code < instCodeBound m s := by
      unfold instCodeBound
      have hmul : (s + 1) * rem + (s + 1) ≤ (s + 1) * (instBase m s) ^ s := by
        calc (s + 1) * rem + (s + 1) = (s + 1) * (rem + 1) := by ring
          _ ≤ (s + 1) * (instBase m s) ^ s := Nat.mul_le_mul_left (s + 1) hrem_lt
      dsimp only [code]; omega
    refine ⟨code, hcode_lt, fun x => ?_⟩
    have hmod : code % (s + 1) = C.output := by
      dsimp only [code]; rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hout_lt]
    have hdiv : code / (s + 1) = rem := by
      dsimp only [code]
      rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hout_lt, Nat.zero_add]
    have hfold : ∀ (gs : List OracleGate) (acc : List Bool),
        (∀ i (hi : i < gs.length), gs[i].WellFormed m (acc.length + i)) →
        acc.length + gs.length ≤ s →
        (gs.flatMap (gateToFlatInsts W)).foldl (stepInst A m W x) (acc, []) =
          (evalGatesRec A x gs acc, []) := by
      intro gs
      induction gs with
      | nil => intro acc _ _; simp [evalGatesRec]
      | cons g gs ih =>
          intro acc hgs hlen
          simp only [List.flatMap_cons, List.foldl_append]
          have hg0 : g.WellFormed m acc.length := by
            have h0 := hgs 0 (by simp)
            simpa using h0
          rw [foldl_stepInst_gate A m s x g acc hg0 (by simp at hlen; omega)]
          have hrec := ih (acc ++ [evalGate A x acc g])
            (fun i hi => by
              have h := hgs (i + 1) (by simpa using hi)
              simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h)
            (by simp at hlen ⊢; omega)
          simpa [evalGatesRec] using hrec
    unfold evalInstCode
    rw [hmod, hdiv, evalInstLoop_packInstList A m s x s insts hinsts_len hinsts_lt ([], [])]
    rw [hfold C.gates [] (fun i hi => by simpa using hwf.2 i hi) (by simpa using hgates_le)]
    rw [← heval]
    unfold evalOracleCircuit
    have hlen_eval : (evalGatesRec A x C.gates []).length = C.gates.length := by
      simp [evalGatesRec_length]
    rcases hwf.1 with ⟨hnil, hout0⟩ | hlt
    · simp [hnil, hout0, evalGatesRec]
    · simp [hlen_eval, hlt]
  · rintro ⟨code, _, hcode⟩
    have hfun : evalInstCode A m s code = f := funext hcode
    rw [← hfun]
    exact evalInstCode_sound A m s code

end PNP.AHK17OracleCircuitAndMCSPCore
