/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Data.List.Basic
import Mathlib.Data.Nat.Pairing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Succinct Boolean Circuits, Clocked `EXP`/`NEXP` Computation, and the PY86 Projection Transfer Lemma

Foundational infrastructure for Christos H. Papadimitriou and Mihalis Yannakakis (1986),
*"A note on succinct representations of graphs"*, *Information and Control* **71**(3):181–185
(`doi:10.1016/s0019-9958(86)80009-2`), and the Galperin–Wigderson (1983) / Wagner (1986) framework:
1. Binary words, LSB-first indexing, self-delimiting codecs, and word enumerations (`Section 1`).
2. Concrete Boolean DAG circuits `SuccCircuit` / `MultiSuccCircuit`, projection composition,
   verified `CBuilder` combinators, circuit codecs, `expandTable`, and `SuccinctLang` (`Section 2`).
3. Concrete 1-tape Turing machines `PYNTM` and parameterized countable clocked word machines
   `PYProg B` (`ClockedBasis`, `coreBasis`) with bijective Gödel coding and `InP`/`InNP`/`InEXP`/`InNEXP`
   (`Section 3`).
4. Succinct blowup upper bounds (`py86_succinct_p_in_exp`, `py86_succinct_np_in_nexp`) and the
   Papadimitriou–Yannakakis Projection Transfer Lemma (`py86_projection_red_lifts_to_succinct`)
   (`Section 4`).
5. Unconditional deterministic (`P ⊊ EXP`) and Zak (1983) nondeterministic (`NP ⊊ NEXP`) time
   hierarchies (`py86_dtime_hierarchy`, `py86_ntime_hierarchy`, `py86_exp_hard_not_in_p`,
   `py86_nexp_hard_not_in_np`) (`Section 5`).
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace PNP.PY86SuccinctCircuitAndNExpModelCore

/-! ## Section 1: Binary Words, Fixed-Width Indexing, and Self-Delimiting Codecs -/

/-- Binary string over `{false, true}`. -/
abbrev Word := List Bool

/-- Decision language over binary strings. -/
abbrev Lang := Word → Bool

/-- Complement of a binary decision language. -/
def complLang (L : Lang) : Lang := fun x => !L x

/-- LSB-first `w`-bit binary representation of natural number `i`. -/
def bitsOfNat : Nat → Nat → Word
  | 0, _ => []
  | w + 1, i => (i % 2 == 1) :: bitsOfNat w (i / 2)

/-- Natural number decoded from an LSB-first binary word. -/
def natOfBits : Word → Nat
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * natOfBits bs

/-- `bitsOfNat w i` has exact length `w`. -/
@[simp] theorem bitsOfNat_length : ∀ (w i : Nat), (bitsOfNat w i).length = w
  | 0, _ => rfl
  | w + 1, i => by simp [bitsOfNat, bitsOfNat_length w]

/-- Decoding `bitsOfNat w i` recovers `i mod 2^w`. -/
theorem natOfBits_bitsOfNat : ∀ (w i : Nat), natOfBits (bitsOfNat w i) = i % 2 ^ w
  | 0, i => by simp [bitsOfNat, natOfBits, Nat.mod_one]
  | w + 1, i => by
      simp only [bitsOfNat, natOfBits, natOfBits_bitsOfNat w]
      rw [Nat.pow_succ', Nat.mod_mul]
      have hmod : i % 2 = 0 ∨ i % 2 = 1 := by omega
      rcases hmod with h | h <;> simp [h]

/-- Decoding `bitsOfNat w i` is exact whenever `i < 2^w`. -/
theorem natOfBits_bitsOfNat_of_lt {w i : Nat} (h : i < 2 ^ w) :
    natOfBits (bitsOfNat w i) = i := by
  rw [natOfBits_bitsOfNat, Nat.mod_eq_of_lt h]

/-- Every binary word `x` decodes to a natural number strictly below `2 ^ x.length`. -/
theorem natOfBits_lt_pow : ∀ x : Word, natOfBits x < 2 ^ x.length
  | [] => by simp [natOfBits]
  | b :: bs => by
      have ih := natOfBits_lt_pow bs
      simp only [natOfBits, List.length_cons, Nat.pow_succ]
      cases b <;> simp <;> omega

/-- Re-encoding `natOfBits x` at width `x.length` recovers `x`. -/
theorem bitsOfNat_natOfBits : ∀ x : Word, bitsOfNat x.length (natOfBits x) = x
  | [] => rfl
  | b :: bs => by
      simp only [List.length_cons, bitsOfNat, natOfBits]
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add,
          show (2 * natOfBits bs) % 2 = 0 by omega,
          show (2 * natOfBits bs) / 2 = natOfBits bs by omega]
        exact congrArg (List.cons false) (bitsOfNat_natOfBits bs)
      · simp only [↓reduceIte,
          show (1 + 2 * natOfBits bs) % 2 = 1 by omega,
          show (1 + 2 * natOfBits bs) / 2 = natOfBits bs by omega]
        exact congrArg (List.cons true) (bitsOfNat_natOfBits bs)

/-- Bit `k` of `bitsOfNat w i` equals `(i / 2^k) % 2 == 1` for `k < w`, and `false` otherwise. -/
theorem bitsOfNat_getD : ∀ (w i k : Nat),
    (bitsOfNat w i).getD k false = (decide (k < w) && ((i / 2 ^ k) % 2 == 1))
  | 0, _, _ => by simp [bitsOfNat]
  | w + 1, i, 0 => by simp [bitsOfNat]
  | w + 1, i, k + 1 => by
      have ih := bitsOfNat_getD w (i / 2) k
      simp only [bitsOfNat, List.getD_cons_succ, ih, Nat.div_div_eq_div_mul]
      rw [Nat.pow_succ']
      have hlt : k + 1 < w + 1 ↔ k < w := Nat.succ_lt_succ_iff
      simp [hlt]

/-- Bit `k` of `bitsOfNat w i` for `k < w`. -/
theorem bitsOfNat_getD_of_lt {w i k : Nat} (hk : k < w) :
    (bitsOfNat w i).getD k false = ((i / 2 ^ k) % 2 == 1) := by
  rw [bitsOfNat_getD]; simp [hk]

/-- `bitsOfNat w i` agrees with `bitsOfNat w (i % 2 ^ w)`. -/
theorem bitsOfNat_mod (w i : Nat) : bitsOfNat w (i % 2 ^ w) = bitsOfNat w i := by
  have h1 := bitsOfNat_natOfBits (bitsOfNat w i)
  rw [bitsOfNat_length, natOfBits_bitsOfNat] at h1
  exact h1

/-- Self-delimiting unary prefix: `n` `true` bits followed by one `false` bit. -/
def unary (n : Nat) : Word := List.replicate n true ++ [false]

/-- Exact bit-length of `unary n`. -/
@[simp] theorem unary_length (n : Nat) : (unary n).length = n + 1 := by
  simp [unary]

/-- Parse a leading self-delimiting `unary n` prefix, returning `(n, rest)`. -/
def parseUnary : Word → Option (Nat × Word)
  | [] => none
  | false :: rest => some (0, rest)
  | true :: rest => (parseUnary rest).map fun p => (p.1 + 1, p.2)

/-- `parseUnary` recovers `(n, rest)` from `unary n ++ rest`. -/
@[simp] theorem parseUnary_append (n : Nat) (rest : Word) :
    parseUnary (unary n ++ rest) = some (n, rest) := by
  induction n with
  | zero => rfl
  | succ k ih =>
      simp only [unary, List.replicate_succ, List.cons_append, parseUnary] at ih ⊢
      rw [ih]; rfl

/-- Soundness of `parseUnary`: `parseUnary w = some (n, rest)` implies `w = unary n ++ rest`. -/
theorem parseUnary_sound : ∀ (w : Word) (n : Nat) (rest : Word),
    parseUnary w = some (n, rest) → w = unary n ++ rest
  | [], _, _, h => by cases h
  | false :: rs, n, rest, h => by
      simp only [parseUnary, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩; rfl
  | true :: rs, n, rest, h => by
      simp only [parseUnary] at h
      cases hp : parseUnary rs with
      | none => simp [hp] at h
      | some p =>
          simp only [hp, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          have ih := parseUnary_sound rs p.1 p.2 hp
          simp [unary, List.replicate_succ, ih]

/-- Length conservation for `parseUnary`. -/
theorem parseUnary_length {w : Word} {n : Nat} {rest : Word}
    (h : parseUnary w = some (n, rest)) : n + 1 + rest.length = w.length := by
  have hs := parseUnary_sound w n rest h
  rw [hs, List.length_append, unary_length]

/-- Self-delimiting pairing of two binary words: `unary x.length ++ x ++ y`. -/
def pairWord (x y : Word) : Word := unary x.length ++ x ++ y

/-- Inverse of `pairWord`. -/
def unpairWord (z : Word) : Option (Word × Word) :=
  match parseUnary z with
  | none => none
  | some (k, rest) =>
      if k ≤ rest.length then some (rest.take k, rest.drop k) else none

/-- Exact length of `pairWord x y`. -/
@[simp] theorem pairWord_length (x y : Word) :
    (pairWord x y).length = 2 * x.length + 1 + y.length := by
  simp [pairWord]; omega

/-- Round-trip law for `unpairWord` and `pairWord`. -/
@[simp] theorem unpairWord_pairWord (x y : Word) :
    unpairWord (pairWord x y) = some (x, y) := by
  unfold unpairWord pairWord
  rw [List.append_assoc, parseUnary_append]
  have hle : x.length ≤ (x ++ y).length := by simp
  simp [hle, List.take_left, List.drop_left]

/-- Encode a list of natural numbers as a self-delimiting binary word. -/
def encodeNatList (ns : List Nat) : Word :=
  unary ns.length ++ ns.flatMap unary

/-- Decode `k` consecutive unary natural numbers from a binary word. -/
def decodeNatListAux : Nat → Word → Option (List Nat × Word)
  | 0, w => some ([], w)
  | k + 1, w =>
      match parseUnary w with
      | none => none
      | some (n, r₁) =>
          match decodeNatListAux k r₁ with
          | none => none
          | some (ns, r₂) => some (n :: ns, r₂)

/-- Decode a self-delimiting encoded list of natural numbers, returning `(ns, rest)`. -/
def decodeNatListPrefix (w : Word) : Option (List Nat × Word) :=
  match parseUnary w with
  | none => none
  | some (k, rest) => decodeNatListAux k rest

/-- Total decoder for `encodeNatList`, requiring empty trailing remainder. -/
def decodeNatList (w : Word) : Option (List Nat) :=
  match decodeNatListPrefix w with
  | some (ns, []) => some ns
  | _ => none

private theorem decodeNatListAux_flatMap (ns : List Nat) (rest : Word) :
    decodeNatListAux ns.length (ns.flatMap unary ++ rest) = some (ns, rest) := by
  induction ns with
  | nil => rfl
  | cons n tl ih =>
      simp only [List.length_cons, List.flatMap_cons, List.append_assoc, decodeNatListAux,
        parseUnary_append, ih]

/-- Round-trip prefix law for `decodeNatListPrefix` and `encodeNatList`. -/
@[simp] theorem decodeNatListPrefix_encodeNatList (ns : List Nat) (rest : Word) :
    decodeNatListPrefix (encodeNatList ns ++ rest) = some (ns, rest) := by
  unfold decodeNatListPrefix encodeNatList
  rw [List.append_assoc, parseUnary_append]
  exact decodeNatListAux_flatMap ns rest

/-- Round-trip law for `decodeNatList` and `encodeNatList`. -/
@[simp] theorem decodeNatList_encodeNatList (ns : List Nat) :
    decodeNatList (encodeNatList ns) = some ns := by
  have h := decodeNatListPrefix_encodeNatList ns []
  rw [List.append_nil] at h
  unfold decodeNatList; rw [h]

private theorem decodeNatListAux_bounds :
    ∀ (k : Nat) (w : Word) (ns : List Nat) (rest : Word),
      decodeNatListAux k w = some (ns, rest) →
      ns.length = k ∧ ns.length + rest.length ≤ w.length ∧
        ∀ a ∈ ns, a + 1 + rest.length ≤ w.length
  | 0, w, ns, rest, h => by
      simp only [decodeNatListAux, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      exact ⟨rfl, by simp, fun _ hm => by cases hm⟩
  | k + 1, w, ns, rest, h => by
      simp only [decodeNatListAux] at h
      cases hp : parseUnary w with
      | none => simp [hp] at h
      | some p =>
          simp only [hp] at h
          cases hd : decodeNatListAux k p.2 with
          | none => simp [hd] at h
          | some q =>
              simp only [hd, Option.some.injEq, Prod.mk.injEq] at h
              rcases h with ⟨rfl, rfl⟩
              have hplen := parseUnary_length hp
              obtain ⟨hlen, hsum, hall⟩ := decodeNatListAux_bounds k p.2 q.1 q.2 hd
              refine ⟨by simp [hlen], by simp only [List.length_cons]; omega, fun a ha => ?_⟩
              rcases List.mem_cons.mp ha with rfl | ha'
              · omega
              · have := hall a ha'; omega

/-- Every list decoded by `decodeNatList w` has length `< w.length` and every entry `< w.length`. -/
theorem decodeNatList_bounds {w : Word} {ns : List Nat} (h : decodeNatList w = some ns) :
    ns.length < w.length ∧ ∀ a ∈ ns, a < w.length := by
  unfold decodeNatList decodeNatListPrefix at h
  cases hp : parseUnary w with
  | none => simp [hp] at h
  | some p =>
      simp only [hp] at h
      cases hd : decodeNatListAux p.1 p.2 with
      | none => simp [hd] at h
      | some q =>
          rcases q with ⟨qns, qrest⟩
          simp only [hd] at h
          cases qrest with
          | cons _ _ => simp at h
          | nil =>
              simp only [Option.some.injEq] at h
              subst h
              have hplen := parseUnary_length hp
              obtain ⟨hlen, hsum, hall⟩ := decodeNatListAux_bounds p.1 p.2 qns [] hd
              refine ⟨by simp at hsum; omega, fun a ha => ?_⟩
              have := hall a ha; simp at this; omega

/-- Exact enumeration of all binary words of length `n`. -/
def wordsOfLen : Nat → List Word
  | 0 => [[]]
  | n + 1 => (wordsOfLen n).map (false :: ·) ++ (wordsOfLen n).map (true :: ·)

/-- `wordsOfLen n` contains exactly `2 ^ n` binary words. -/
@[simp] theorem wordsOfLen_length : ∀ n : Nat, (wordsOfLen n).length = 2 ^ n
  | 0 => rfl
  | n + 1 => by simp [wordsOfLen, wordsOfLen_length n, Nat.pow_succ]; omega

/-- A binary word belongs to `wordsOfLen n` iff its length equals `n`. -/
theorem mem_wordsOfLen_iff : ∀ (n : Nat) (w : Word), w ∈ wordsOfLen n ↔ w.length = n
  | 0, [] => by simp [wordsOfLen]
  | 0, _ :: _ => by simp [wordsOfLen]
  | n + 1, [] => by simp [wordsOfLen]
  | n + 1, false :: ws => by simp [wordsOfLen, mem_wordsOfLen_iff n ws]
  | n + 1, true :: ws => by simp [wordsOfLen, mem_wordsOfLen_iff n ws]

/-- All binary words of length `≤ L`. -/
def wordsUpTo : Nat → List Word
  | 0 => [[]]
  | L + 1 => wordsUpTo L ++ wordsOfLen (L + 1)

/-- Membership in `wordsUpTo L` holds iff `w.length ≤ L`. -/
theorem mem_wordsUpTo_iff : ∀ (L : Nat) (w : Word), w ∈ wordsUpTo L ↔ w.length ≤ L
  | 0, w => by simp only [wordsUpTo, List.mem_singleton, Nat.le_zero, List.length_eq_zero_iff]
  | L + 1, w => by
      simp only [wordsUpTo, List.mem_append, mem_wordsUpTo_iff L w, mem_wordsOfLen_iff]
      omega

/-- Bijective encoding of a binary word into `Nat`. -/
def encodeWordNat : Word → Nat
  | [] => 0
  | false :: ws => 2 * encodeWordNat ws + 1
  | true :: ws => 2 * encodeWordNat ws + 2

/-- Inverse decoding of `Nat` back to a binary word. -/
def decodeWordNat (n : Nat) : Word :=
  if n = 0 then []
  else if n % 2 = 1 then false :: decodeWordNat ((n - 1) / 2)
  else true :: decodeWordNat ((n - 2) / 2)
termination_by n

/-- Round-trip law `decodeWordNat (encodeWordNat w) = w`. -/
@[simp] theorem decodeWordNat_encodeWordNat : ∀ w : Word, decodeWordNat (encodeWordNat w) = w
  | [] => by simp [encodeWordNat, decodeWordNat]
  | false :: ws => by
      conv => lhs; unfold encodeWordNat decodeWordNat
      simp [show (2 * encodeWordNat ws + 1) % 2 = 1 by omega, decodeWordNat_encodeWordNat ws]
  | true :: ws => by
      conv => lhs; unfold encodeWordNat decodeWordNat
      simp [decodeWordNat_encodeWordNat ws]

/-! ## Section 2: Concrete Boolean Circuits, Composition, `CBuilder`, and `SuccinctLang` -/

/-- Elementary Boolean gate inside a topological DAG circuit. -/
inductive SuccGate where
  -- Constant Boolean value `b`.
  | const (b : Bool)
  -- Read input bit `i` of the circuit input vector.
  | input (i : Nat)
  -- Logical negation of prior wire `u`.
  | not (u : Nat)
  -- Logical conjunction of prior wires `u` and `v`.
  | and (u v : Nat)
  -- Logical disjunction of prior wires `u` and `v`.
  | or (u v : Nat)
  deriving DecidableEq, Repr

/-- Decidable local validity check for a single gate at wire index `bound` with `numInputs` inputs. -/
def SuccGate.valid (numInputs bound : Nat) : SuccGate → Bool
  | .const _ => true
  | .input i => decide (i < numInputs)
  | .not u => decide (u < bound)
  | .and u v => decide (u < bound) && decide (v < bound)
  | .or u v => decide (u < bound) && decide (v < bound)

/-- Evaluate one `SuccGate` given input vector `x` and prior wire values `vals`. -/
def evalGate (x vals : List Bool) : SuccGate → Bool
  | .const b => b
  | .input i => x.getD i false
  | .not u => !(vals.getD u false)
  | .and u v => vals.getD u false && vals.getD v false
  | .or u v => vals.getD u false || vals.getD v false

/-- Sequentially evaluate a topological gate list `gs`, appending wire outputs onto `acc`. -/
def evalWires (x : List Bool) : List SuccGate → List Bool → List Bool
  | [], acc => acc
  | g :: gs, acc => evalWires x gs (acc ++ [evalGate x acc g])

/-- `evalWires` appends exactly `gs.length` wire values onto `acc`. -/
@[simp] theorem evalWires_length (x : List Bool) (gs : List SuccGate) (acc : List Bool) :
    (evalWires x gs acc).length = acc.length + gs.length := by
  induction gs generalizing acc with
  | nil => simp [evalWires]
  | cons g gs ih =>
      simp only [evalWires, ih, List.length_append, List.length_cons, List.length_nil]
      omega

/-- `evalWires` distributes over gate-list concatenation. -/
theorem evalWires_append (x : List Bool) (gs₁ gs₂ : List SuccGate) (acc : List Bool) :
    evalWires x (gs₁ ++ gs₂) acc = evalWires x gs₂ (evalWires x gs₁ acc) := by
  induction gs₁ generalizing acc with
  | nil => rfl
  | cons g gs ih => simp only [List.cons_append, evalWires, ih]

/-- Appending further gates never modifies earlier wire values in `acc`. -/
theorem evalWires_prefix (x : List Bool) (gs : List SuccGate) (acc : List Bool)
    {k : Nat} (hk : k < acc.length) :
    (evalWires x gs acc).getD k false = acc.getD k false := by
  induction gs generalizing acc with
  | nil => rfl
  | cons g gs ih =>
      have hk' : k < (acc ++ [evalGate x acc g]).length := by simp; omega
      simp only [evalWires, ih (acc ++ [evalGate x acc g]) hk']
      simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hk]

/-- Wire `acc.length` after evaluating `g :: gs` holds `evalGate x acc g`. -/
theorem evalWires_cons_head (x : List Bool) (g : SuccGate) (gs : List SuccGate) (acc : List Bool) :
    (evalWires x (g :: gs) acc).getD acc.length false = evalGate x acc g := by
  have hk : acc.length < (acc ++ [evalGate x acc g]).length := by simp
  rw [evalWires, evalWires_prefix x gs (acc ++ [evalGate x acc g]) hk]
  simp [List.getD_eq_getElem?_getD]

/-- Concrete single-output DAG Boolean circuit. -/
structure SuccCircuit where
  -- Number of Boolean input bits.
  numInputs : Nat
  -- Topologically ordered gate array.
  gates : List SuccGate
  -- Index of the designated output wire.
  outWire : Nat
  deriving DecidableEq, Repr

/-- Gate count (circuit size) of a `SuccCircuit`. -/
def SuccCircuit.size (C : SuccCircuit) : Nat := C.gates.length

/-- Decidable check that every gate at index `k` is valid at wire bound `base + k`. -/
def gatesValidFrom (numInputs base : Nat) : List SuccGate → Bool
  | [] => true
  | g :: gs => g.valid numInputs base && gatesValidFrom numInputs (base + 1) gs

/-- Well-formedness predicate for a `SuccCircuit`: all gates are acyclic and `outWire < size`. -/
def SuccCircuit.WellFormed (C : SuccCircuit) : Prop :=
  gatesValidFrom C.numInputs 0 C.gates = true ∧ C.outWire < C.gates.length

/-- Decidable Boolean well-formedness test for `SuccCircuit`. -/
def SuccCircuit.wellFormedBool (C : SuccCircuit) : Bool :=
  gatesValidFrom C.numInputs 0 C.gates && decide (C.outWire < C.gates.length)

/-- `wellFormedBool C = true` iff `C.WellFormed`. -/
theorem SuccCircuit.wellFormedBool_iff (C : SuccCircuit) :
    C.wellFormedBool = true ↔ C.WellFormed := by
  simp [SuccCircuit.wellFormedBool, SuccCircuit.WellFormed]

/-- Evaluate a `SuccCircuit` on binary input vector `x`. -/
def evalSuccCircuit (C : SuccCircuit) (x : Word) : Bool :=
  (evalWires x C.gates []).getD C.outWire false

/-- Concrete multi-output DAG Boolean circuit (used for projection addresses and modes). -/
structure MultiSuccCircuit where
  -- Number of Boolean input bits.
  numInputs : Nat
  -- Topologically ordered gate array.
  gates : List SuccGate
  -- List of designated output wire indices.
  outWires : List Nat
  deriving DecidableEq, Repr

/-- Gate count of a `MultiSuccCircuit`. -/
def MultiSuccCircuit.size (M : MultiSuccCircuit) : Nat := M.gates.length

/-- Well-formedness predicate for a `MultiSuccCircuit`. -/
def MultiSuccCircuit.WellFormed (M : MultiSuccCircuit) : Prop :=
  gatesValidFrom M.numInputs 0 M.gates = true ∧ ∀ w ∈ M.outWires, w < M.gates.length

/-- Evaluate a `MultiSuccCircuit` on `x`, returning one Boolean per wire in `outWires`. -/
def evalMulti (M : MultiSuccCircuit) (x : Word) : Word :=
  let vals := evalWires x M.gates []
  M.outWires.map fun w => vals.getD w false

/-- `evalMulti M x` has length `M.outWires.length`. -/
@[simp] theorem evalMulti_length (M : MultiSuccCircuit) (x : Word) :
    (evalMulti M x).length = M.outWires.length := by
  simp [evalMulti]

/-- `gatesValidFrom` distributes over list append. -/
theorem gatesValidFrom_append (n base : Nat) (gs₁ gs₂ : List SuccGate) :
    gatesValidFrom n base (gs₁ ++ gs₂) =
      (gatesValidFrom n base gs₁ && gatesValidFrom n (base + gs₁.length) gs₂) := by
  induction gs₁ generalizing base with
  | nil => simp [gatesValidFrom]
  | cons g gs ih =>
      simp only [List.cons_append, gatesValidFrom, ih, List.length_cons, Bool.and_assoc]
      rw [show base + 1 + gs.length = base + (gs.length + 1) by omega]

/-- Wire-index shifting for circuit concatenation. -/
def shiftGate (off : Nat) : SuccGate → SuccGate
  | .const b => .const b
  | .input i => .input i
  | .not u => .not (u + off)
  | .and u v => .and (u + off) (v + off)
  | .or u v => .or (u + off) (v + off)

/-- Gate validity is preserved under uniform wire-index shifting by `off`. -/
theorem shiftGate_valid (n base off : Nat) (g : SuccGate) (hv : g.valid n base = true) :
    (shiftGate off g).valid n (base + off) = true := by
  cases g <;> simp only [shiftGate, SuccGate.valid, Bool.and_eq_true, decide_eq_true_eq] at hv ⊢ <;>
    omega

/-- Validity of a shifted gate list starting at `base + off`. -/
theorem gatesValidFrom_shift (n base off : Nat) (gs : List SuccGate)
    (hv : gatesValidFrom n base gs = true) :
    gatesValidFrom n (base + off) (gs.map (shiftGate off)) = true := by
  induction gs generalizing base with
  | nil => rfl
  | cons g gs ih =>
      simp only [gatesValidFrom, Bool.and_eq_true] at hv
      simp only [List.map_cons, gatesValidFrom, Bool.and_eq_true]
      refine ⟨shiftGate_valid n base off g hv.1, ?_⟩
      have h2 := ih (base + 1) hv.2
      rwa [show base + 1 + off = base + off + 1 by omega] at h2

/-- Evaluating shifted gates on top of prefix `pfx` produces `pfx ++ evalWires x gs []`. -/
theorem evalWires_shift (x pfx : List Bool) (n : Nat) (gs : List SuccGate)
    (hv : gatesValidFrom n 0 gs = true) :
    evalWires x (gs.map (shiftGate pfx.length)) pfx = pfx ++ evalWires x gs [] := by
  have haux : ∀ (gs : List SuccGate) (acc : List Bool),
      gatesValidFrom n acc.length gs = true →
      evalWires x (gs.map (shiftGate pfx.length)) (pfx ++ acc) = pfx ++ evalWires x gs acc := by
    intro gs
    induction gs with
    | nil => intro acc _; rfl
    | cons g gs ih =>
        intro acc hvg
        simp only [gatesValidFrom, Bool.and_eq_true] at hvg
        have hgate : evalGate x (pfx ++ acc) (shiftGate pfx.length g) = evalGate x acc g := by
          cases g with
          | const b => rfl
          | input i => rfl
          | not u =>
              simp only [shiftGate, evalGate, List.getD_eq_getElem?_getD]
              rw [Nat.add_comm u pfx.length, List.getElem?_append_right (Nat.le_add_right _ _)]
              simp
          | and u v =>
              simp only [shiftGate, evalGate, List.getD_eq_getElem?_getD]
              rw [Nat.add_comm u pfx.length, List.getElem?_append_right (Nat.le_add_right _ _),
                Nat.add_comm v pfx.length, List.getElem?_append_right (Nat.le_add_right _ _)]
              simp
          | or u v =>
              simp only [shiftGate, evalGate, List.getD_eq_getElem?_getD]
              rw [Nat.add_comm u pfx.length, List.getElem?_append_right (Nat.le_add_right _ _),
                Nat.add_comm v pfx.length, List.getElem?_append_right (Nat.le_add_right _ _)]
              simp
        simp only [List.map_cons, evalWires, hgate, List.append_assoc]
        apply ih; simpa using hvg.2
  simpa only [List.append_nil] using haux gs [] hv

/-- Remap a gate so `.input i` reads wire `inWires[i]` and internal references shift by `off`. -/
def remapGate (inWires : List Nat) (off : Nat) : SuccGate → SuccGate
  | .const b => .const b
  | .input i =>
      match inWires[i]? with
      | some w => .and w w
      | none => .const false
  | .not u => .not (u + off)
  | .and u v => .and (u + off) (v + off)
  | .or u v => .or (u + off) (v + off)

/-- Remapping preserves gate validity whenever every wire in `inWires` is `< off`. -/
theorem remapGate_valid (m n base off : Nat) (inWires : List Nat)
    (hIn : ∀ w ∈ inWires, w < off) (g : SuccGate) (hv : g.valid n base = true) :
    (remapGate inWires off g).valid m (base + off) = true := by
  cases g with
  | const _ => rfl
  | input i =>
      dsimp only [remapGate]
      cases hw : inWires[i]? with
      | none => rfl
      | some w =>
          have hlt : w < off := hIn w (List.mem_of_getElem? hw)
          simp only [SuccGate.valid, Bool.and_eq_true, decide_eq_true_eq]; omega
  | not _ => simp only [remapGate, SuccGate.valid, decide_eq_true_eq] at hv ⊢; omega
  | and _ _ =>
      simp only [remapGate, SuccGate.valid, Bool.and_eq_true, decide_eq_true_eq] at hv ⊢; omega
  | or _ _ =>
      simp only [remapGate, SuccGate.valid, Bool.and_eq_true, decide_eq_true_eq] at hv ⊢; omega

/-- Validity of a remapped gate list. -/
theorem gatesValidFrom_remap (m n base off : Nat) (inWires : List Nat)
    (hIn : ∀ w ∈ inWires, w < off) (gs : List SuccGate)
    (hv : gatesValidFrom n base gs = true) :
    gatesValidFrom m (base + off) (gs.map (remapGate inWires off)) = true := by
  induction gs generalizing base with
  | nil => rfl
  | cons g gs ih =>
      simp only [gatesValidFrom, Bool.and_eq_true] at hv
      simp only [List.map_cons, gatesValidFrom, Bool.and_eq_true]
      refine ⟨remapGate_valid m n base off inWires hIn g hv.1, ?_⟩
      have h2 := ih (base + 1) hv.2
      rwa [show base + 1 + off = base + off + 1 by omega] at h2

/-- Evaluating remapped gates on top of prefix `pfx` agrees with evaluating `gs` on `inWires`. -/
theorem evalWires_remap (x pfx : List Bool) (n : Nat) (inWires : List Nat)
    (hIn : ∀ w ∈ inWires, w < pfx.length) (gs : List SuccGate)
    (hv : gatesValidFrom n 0 gs = true) :
    evalWires x (gs.map (remapGate inWires pfx.length)) pfx =
      pfx ++ evalWires (inWires.map fun w => pfx.getD w false) gs [] := by
  let y : Word := inWires.map fun w => pfx.getD w false
  have haux : ∀ (gs : List SuccGate) (acc : List Bool),
      gatesValidFrom n acc.length gs = true →
      evalWires x (gs.map (remapGate inWires pfx.length)) (pfx ++ acc) =
        pfx ++ evalWires y gs acc := by
    intro gs
    induction gs with
    | nil => intro acc _; rfl
    | cons g gs ih =>
        intro acc hvg
        simp only [gatesValidFrom, Bool.and_eq_true] at hvg
        have hgate :
            evalGate x (pfx ++ acc) (remapGate inWires pfx.length g) = evalGate y acc g := by
          cases g with
          | const _ => rfl
          | input i =>
              dsimp only [remapGate, evalGate]
              cases hw : inWires[i]? with
              | none =>
                  have hy : y[i]? = none := by simp [y, hw]
                  simp [evalGate, List.getD_eq_getElem?_getD, hy]
              | some w =>
                  have hlt : w < pfx.length := hIn w (List.mem_of_getElem? hw)
                  have hy : y[i]? = some (pfx.getD w false) := by simp [y, hw]
                  simp only [evalGate, List.getD_eq_getElem?_getD, hy, Option.getD_some,
                    List.getElem?_append_left hlt, Bool.and_self]
          | not u =>
              simp only [remapGate, evalGate, List.getD_eq_getElem?_getD]
              rw [Nat.add_comm u pfx.length, List.getElem?_append_right (Nat.le_add_right _ _)]
              simp
          | and u v =>
              simp only [remapGate, evalGate, List.getD_eq_getElem?_getD]
              rw [Nat.add_comm u pfx.length, List.getElem?_append_right (Nat.le_add_right _ _),
                Nat.add_comm v pfx.length, List.getElem?_append_right (Nat.le_add_right _ _)]
              simp
          | or u v =>
              simp only [remapGate, evalGate, List.getD_eq_getElem?_getD]
              rw [Nat.add_comm u pfx.length, List.getElem?_append_right (Nat.le_add_right _ _),
                Nat.add_comm v pfx.length, List.getElem?_append_right (Nat.le_add_right _ _)]
              simp
        simp only [List.map_cons, evalWires, hgate, List.append_assoc]
        apply ih; simpa using hvg.2
  simpa only [List.append_nil] using haux gs [] hv

/-- Direct circuit composition `outer ∘ addr`. -/
def composeCircuit (outer : SuccCircuit) (addr : MultiSuccCircuit) : SuccCircuit where
  numInputs := addr.numInputs
  gates := addr.gates ++ outer.gates.map (remapGate addr.outWires addr.gates.length)
  outWire := addr.gates.length + outer.outWire

/-- Exact gate count of `composeCircuit outer addr`. -/
@[simp] theorem composeCircuit_size (outer : SuccCircuit) (addr : MultiSuccCircuit) :
    (composeCircuit outer addr).size = addr.size + outer.size := by
  simp [composeCircuit, SuccCircuit.size, MultiSuccCircuit.size]

/-- `composeCircuit` preserves well-formedness. -/
theorem composeCircuit_wellFormed {outer : SuccCircuit} {addr : MultiSuccCircuit}
    (ho : outer.WellFormed) (ha : addr.WellFormed) :
    (composeCircuit outer addr).WellFormed := by
  refine ⟨?_, ?_⟩
  · simp only [composeCircuit, gatesValidFrom_append, Bool.and_eq_true]
    refine ⟨ha.1, ?_⟩
    simpa [Nat.zero_add] using
      gatesValidFrom_remap addr.numInputs outer.numInputs 0 addr.gates.length
        addr.outWires ha.2 outer.gates ho.1
  · simp only [composeCircuit, List.length_append, List.length_map]
    have := ho.2; omega

/-- Semantic soundness of `composeCircuit`: `(outer ∘ addr)(x) = outer(addr(x))`. -/
theorem evalSuccCircuit_composeCircuit {outer : SuccCircuit} {addr : MultiSuccCircuit}
    (ho : outer.WellFormed) (ha : addr.WellFormed) (x : Word) :
    evalSuccCircuit (composeCircuit outer addr) x =
      evalSuccCircuit outer (evalMulti addr x) := by
  unfold evalSuccCircuit composeCircuit evalMulti
  dsimp only
  rw [evalWires_append]
  set pfx := evalWires x addr.gates []
  have hpfx_len : pfx.length = addr.gates.length := by simp [pfx]
  have hIn : ∀ w ∈ addr.outWires, w < pfx.length := fun w hw => by rw [hpfx_len]; exact ha.2 w hw
  have hremap := evalWires_remap x pfx outer.numInputs addr.outWires hIn outer.gates ho.1
  rw [← hpfx_len, hremap]
  simp only [List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_right (Nat.le_add_right _ _)]
  simp

/-- Projection output selector on 2-bit mode `(m0, m1)` and queried bit `val`:
`(false, false) ↦ false`, `(false, true) ↦ true`, `(true, false) ↦ val`, `(true, true) ↦ !val`. -/
def projBit (m0 m1 val : Bool) : Bool :=
  if m0 then (if m1 then !val else val) else m1

/-- 10-gate selector tail for `composeProjectionCircuit`. -/
private def projTail (wm0 wm1 wVal base : Nat) : List SuccGate :=
  [ .const false, .not wm0, .not wm1, .not wVal,
    .and wm1 (base + 3), .and (base + 2) wVal, .or (base + 4) (base + 5),
    .and wm0 (base + 6), .and (base + 1) wm1, .or (base + 7) (base + 8) ]

private theorem projTail_valid (n wm0 wm1 wVal base : Nat)
    (h0 : wm0 ≤ base) (h1 : wm1 ≤ base) (hv : wVal < base) :
    gatesValidFrom n base (projTail wm0 wm1 wVal base) = true := by
  simp only [projTail, gatesValidFrom, SuccGate.valid, Bool.and_eq_true, decide_eq_true_eq,
    true_and, and_true]
  repeat' constructor <;> omega

private theorem evalWires_projTail (x p2 : List Bool) (wm0 wm1 wVal : Nat)
    (h0 : wm0 ≤ p2.length) (h1 : wm1 ≤ p2.length) (hv : wVal < p2.length) :
    (evalWires x (projTail wm0 wm1 wVal p2.length) p2).getD (p2.length + 9) false =
      projBit ((p2 ++ [false]).getD wm0 false) ((p2 ++ [false]).getD wm1 false)
        (p2.getD wVal false) := by
  set base := p2.length
  set q0 := p2 ++ [false]
  have hq0 : q0.length = base + 1 := by simp [q0, base]
  have hget_ext (suf : List Bool) (k : Nat) (hk : k < q0.length) :
      (q0 ++ suf).getD k false = q0.getD k false := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hk]
  have hget_suf (suf : List Bool) (j : Nat) :
      (q0 ++ suf).getD (base + 1 + j) false = suf.getD j false := by
    rw [← hq0, List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_add_right _ _)]
    simp [List.getD_eq_getElem?_getD]
  have hm0 : wm0 < q0.length := by rw [hq0]; omega
  have hm1 : wm1 < q0.length := by rw [hq0]; omega
  have hvl : wVal < q0.length := by rw [hq0]; omega
  have hvq : q0.getD wVal false = p2.getD wVal false := by
    simp [q0, List.getD_eq_getElem?_getD, List.getElem?_append_left hv]
  set v0 := q0.getD wm0 false
  set v1 := q0.getD wm1 false
  set vv := p2.getD wVal false
  have hstep : evalWires x (projTail wm0 wm1 wVal base) p2 =
      q0 ++ [!v0, !v1, !vv, v1 && !vv, !v1 && vv, (v1 && !vv) || (!v1 && vv),
        v0 && ((v1 && !vv) || (!v1 && vv)), !v0 && v1,
        (v0 && ((v1 && !vv) || (!v1 && vv))) || (!v0 && v1)] := by
    unfold projTail
    have hget_suf' (suf : List Bool) (j : Nat) :
        (q0 ++ suf).getD (base + (j + 1)) false = suf.getD j false := by
      simpa [Nat.add_assoc, Nat.add_comm 1 j] using hget_suf suf j
    rw [evalWires]; dsimp only [evalGate]; change evalWires x _ q0 = _
    rw [evalWires]; dsimp only [evalGate]
    rw [evalWires]; dsimp only [evalGate]; rw [hget_ext _ _ hm1, List.append_assoc]
    rw [evalWires]; dsimp only [evalGate]
    rw [List.cons_append, List.nil_append, hget_ext _ _ hvl, hvq, List.append_assoc]
    rw [evalWires]; dsimp only [evalGate]
    rw [List.cons_append, List.cons_append, List.nil_append, hget_ext _ _ hm1,
      show (q0 ++ [!v0, !v1, !vv]).getD (base + 3) false = !vv from hget_suf' _ 2,
      List.append_assoc]
    rw [evalWires]; dsimp only [evalGate]
    rw [List.cons_append, List.cons_append, List.cons_append, List.nil_append,
      show (q0 ++ [!v0, !v1, !vv, v1 && !vv]).getD (base + 2) false = !v1 from hget_suf' _ 1,
      hget_ext _ _ hvl, hvq, List.append_assoc]
    rw [evalWires]; dsimp only [evalGate]
    rw [List.cons_append, List.cons_append, List.cons_append, List.cons_append, List.nil_append,
      show (q0 ++ [!v0, !v1, !vv, v1 && !vv, !v1 && vv]).getD (base + 4) false = (v1 && !vv) from
        hget_suf' _ 3,
      show (q0 ++ [!v0, !v1, !vv, v1 && !vv, !v1 && vv]).getD (base + 5) false = (!v1 && vv) from
        hget_suf' _ 4, List.append_assoc]
    let xor1 := (v1 && !vv) || (!v1 && vv)
    rw [evalWires]; dsimp only [evalGate]
    rw [List.cons_append, List.cons_append, List.cons_append, List.cons_append, List.cons_append,
      List.nil_append, hget_ext _ _ hm0,
      show (q0 ++ [!v0, !v1, !vv, v1 && !vv, !v1 && vv, xor1]).getD (base + 6) false = xor1 from
        hget_suf' _ 5, List.append_assoc]
    rw [evalWires]; dsimp only [evalGate]
    rw [List.cons_append, List.cons_append, List.cons_append, List.cons_append, List.cons_append,
      List.cons_append, List.nil_append,
      show (q0 ++ [!v0, !v1, !vv, v1 && !vv, !v1 && vv, xor1, v0 && xor1]).getD (base + 1)
          false = !v0 from hget_suf' _ 0, hget_ext _ _ hm1, List.append_assoc]
    rw [evalWires]; dsimp only [evalGate]
    rw [List.cons_append, List.cons_append, List.cons_append, List.cons_append, List.cons_append,
      List.cons_append, List.cons_append, List.nil_append,
      show (q0 ++ [!v0, !v1, !vv, v1 && !vv, !v1 && vv, xor1, v0 && xor1, !v0 && v1]).getD
          (base + 7) false = (v0 && xor1) from hget_suf' _ 6,
      show (q0 ++ [!v0, !v1, !vv, v1 && !vv, !v1 && vv, xor1, v0 && xor1, !v0 && v1]).getD
          (base + 8) false = (!v0 && v1) from hget_suf' _ 7, List.append_assoc]
    rfl
  rw [hstep, show base + 9 = base + 1 + 8 by omega, hget_suf _ 8]
  cases v0 <;> cases v1 <;> cases vv <;> rfl

/-- Compose a succinct circuit `C` with an address circuit `addr` and 2-output mode circuit `mode`
realizing `j ↦ projBit (mode j)[0] (mode j)[1] (C (addr j))`. -/
def composeProjectionCircuit (C : SuccCircuit) (addr mode : MultiSuccCircuit) : SuccCircuit :=
  let comp := composeCircuit C addr
  let off := comp.gates.length
  let base := off + mode.gates.length
  let wm0 := match mode.outWires[0]? with | some w => w + off | none => base
  let wm1 := match mode.outWires[1]? with | some w => w + off | none => base
  { numInputs := addr.numInputs
    gates := comp.gates ++ mode.gates.map (shiftGate off) ++ projTail wm0 wm1 comp.outWire base
    outWire := base + 9 }

/-- Exact linear gate count of `composeProjectionCircuit`. -/
theorem composeProjectionCircuit_size (C : SuccCircuit) (addr mode : MultiSuccCircuit) :
    (composeProjectionCircuit C addr mode).size = addr.size + C.size + mode.size + 10 := by
  simp [composeProjectionCircuit, projTail, SuccCircuit.size, MultiSuccCircuit.size, composeCircuit]
  omega

/-- `composeProjectionCircuit` preserves well-formedness when `addr.numInputs = mode.numInputs`. -/
theorem composeProjectionCircuit_wellFormed {C : SuccCircuit} {addr mode : MultiSuccCircuit}
    (hC : C.WellFormed) (ha : addr.WellFormed) (hm : mode.WellFormed)
    (hIn : addr.numInputs = mode.numInputs) :
    (composeProjectionCircuit C addr mode).WellFormed := by
  have hcomp := composeCircuit_wellFormed hC ha
  unfold composeProjectionCircuit
  dsimp only
  have hwVal : (composeCircuit C addr).outWire <
      (composeCircuit C addr).gates.length + mode.gates.length := by
    have := hcomp.2; omega
  have hwm (idx : Nat) :
      (match mode.outWires[idx]? with
        | some w => w + (composeCircuit C addr).gates.length
        | none => (composeCircuit C addr).gates.length + mode.gates.length) ≤
        (composeCircuit C addr).gates.length + mode.gates.length := by
    cases hw : mode.outWires[idx]? with
    | none => exact Nat.le_refl _
    | some w =>
        dsimp only
        rw [Nat.add_comm w _]
        exact Nat.add_le_add_left (Nat.le_of_lt (hm.2 w (List.mem_of_getElem? hw))) _
  refine ⟨?_, ?_⟩
  · rw [gatesValidFrom_append, gatesValidFrom_append]
    simp only [Bool.and_eq_true, Nat.zero_add]
    refine ⟨⟨hcomp.1, ?_⟩, ?_⟩
    · have hm' := gatesValidFrom_shift mode.numInputs 0 (composeCircuit C addr).gates.length
        mode.gates hm.1
      rw [← hIn, Nat.zero_add] at hm'; exact hm'
    · have hlen :
          ((composeCircuit C addr).gates ++
            mode.gates.map (shiftGate (composeCircuit C addr).gates.length)).length =
          (composeCircuit C addr).gates.length + mode.gates.length := by simp
      rw [hlen]
      exact projTail_valid addr.numInputs _ _ _ _ (hwm 0) (hwm 1) hwVal
  · simp only [projTail, List.length_append, List.length_map, List.length_cons, List.length_nil]
    omega

/-- Semantic correctness of `composeProjectionCircuit`. -/
theorem evalSuccCircuit_composeProjectionCircuit {C : SuccCircuit} {addr mode : MultiSuccCircuit}
    (hC : C.WellFormed) (ha : addr.WellFormed) (hm : mode.WellFormed) (x : Word) :
    evalSuccCircuit (composeProjectionCircuit C addr mode) x =
      projBit ((evalMulti mode x).getD 0 false) ((evalMulti mode x).getD 1 false)
        (evalSuccCircuit C (evalMulti addr x)) := by
  unfold composeProjectionCircuit evalSuccCircuit
  dsimp only
  have hcomp := composeCircuit_wellFormed hC ha
  set p1 := evalWires x (composeCircuit C addr).gates []
  have hp1_len : p1.length = (composeCircuit C addr).gates.length := by simp [p1]
  have hshift : evalWires x (mode.gates.map (shiftGate (composeCircuit C addr).gates.length)) p1 =
      p1 ++ evalWires x mode.gates [] := by
    rw [← hp1_len]; exact evalWires_shift x p1 mode.numInputs mode.gates hm.1
  set p2 := p1 ++ evalWires x mode.gates []
  have hp2_len : p2.length = (composeCircuit C addr).gates.length + mode.gates.length := by
    simp [p2, hp1_len]
  have hwm_le (idx : Nat) :
      (match mode.outWires[idx]? with
        | some w => w + (composeCircuit C addr).gates.length
        | none => p2.length) ≤ p2.length := by
    cases hw : mode.outWires[idx]? with
    | none => exact Nat.le_refl _
    | some w =>
        dsimp only
        rw [hp2_len, Nat.add_comm w _]
        exact Nat.add_le_add_left (Nat.le_of_lt (hm.2 w (List.mem_of_getElem? hw))) _
  have hval_lt : (composeCircuit C addr).outWire < p2.length := by
    rw [hp2_len]; have := hcomp.2; omega
  rw [evalWires_append, evalWires_append, hshift, ← hp2_len]
  rw [evalWires_projTail x p2 _ _ _ (hwm_le 0) (hwm_le 1) hval_lt]
  have hget_wm (idx : Nat) :
      (p2 ++ [false]).getD
        (match mode.outWires[idx]? with
          | some w => w + (composeCircuit C addr).gates.length
          | none => p2.length) false = (evalMulti mode x).getD idx false := by
    simp only [evalMulti]
    cases hw : mode.outWires[idx]? with
    | none =>
        simp only [List.getD_eq_getElem?_getD, List.getElem?_map, hw, Option.map_none,
          Option.getD_none, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
          List.getElem?_cons_zero, Option.getD_some]
    | some w =>
        have hlt2 : w + (composeCircuit C addr).gates.length < p2.length := by
          have := hm.2 w (List.mem_of_getElem? hw); rw [hp2_len]; omega
        simp only [List.getD_eq_getElem?_getD, List.getElem?_map, hw, Option.map_some,
          Option.getD_some, List.getElem?_append_left hlt2]
        rw [Nat.add_comm w (composeCircuit C addr).gates.length, ← hp1_len]
        simp only [p2, List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
  have hval_eq : p2.getD (composeCircuit C addr).outWire false =
      evalSuccCircuit C (evalMulti addr x) := by
    have hlt : (composeCircuit C addr).outWire < p1.length := by rw [hp1_len]; exact hcomp.2
    have hev := evalSuccCircuit_composeCircuit hC ha x
    simpa [p2, p1, evalSuccCircuit, List.getD_eq_getElem?_getD,
      List.getElem?_append_left hlt] using hev
  rw [hget_wm 0, hget_wm 1, hval_eq]
  rfl

/-! ### 2.1 Verified Circuit Builder Combinators (`CBuilder`) -/

/-- Pure topological circuit builder accumulating well-formed `SuccGate`s. -/
structure CBuilder where
  -- Fixed number of inputs.
  numInputs : Nat
  -- Accumulated topological gate list.
  gates : List SuccGate
  deriving DecidableEq, Repr

/-- Create an empty circuit builder with `n` input bits. -/
def CBuilder.empty (n : Nat) : CBuilder := ⟨n, []⟩

/-- Well-formedness invariant of a `CBuilder`. -/
def CBuilder.WellFormed (b : CBuilder) : Prop :=
  gatesValidFrom b.numInputs 0 b.gates = true

/-- Empty builder is well-formed. -/
theorem CBuilder.empty_wellFormed (n : Nat) : (CBuilder.empty n).WellFormed := rfl

/-- Evaluate wire `w` inside builder `b` on input `x`. -/
def CBuilder.evalWire (b : CBuilder) (x : Word) (w : Nat) : Bool :=
  (evalWires x b.gates []).getD w false

/-- Append one gate `g` to `b`, returning `(b', newWire)`. -/
def CBuilder.emit (b : CBuilder) (g : SuccGate) : CBuilder × Nat :=
  (⟨b.numInputs, b.gates ++ [g]⟩, b.gates.length)

/-- Wire index returned by `emit` is strictly less than the updated gate count. -/
theorem CBuilder.emit_wire_lt (b : CBuilder) (g : SuccGate) :
    (b.emit g).2 < (b.emit g).1.gates.length := by simp [CBuilder.emit]

/-- `emit` preserves well-formedness when `g.valid b.numInputs b.gates.length = true`. -/
theorem CBuilder.emit_wellFormed {b : CBuilder} {g : SuccGate}
    (hb : b.WellFormed) (hg : g.valid b.numInputs b.gates.length = true) :
    (b.emit g).1.WellFormed := by
  unfold CBuilder.WellFormed at hb ⊢
  unfold CBuilder.emit; dsimp only
  rw [gatesValidFrom_append, Nat.zero_add]; simp [hb, gatesValidFrom, hg]

/-- `emit` preserves all existing wire values (`w < b.gates.length`). -/
theorem CBuilder.emit_eval_old (b : CBuilder) (g : SuccGate) (x : Word) {w : Nat}
    (hw : w < b.gates.length) :
    (b.emit g).1.evalWire x w = b.evalWire x w := by
  unfold CBuilder.evalWire CBuilder.emit; dsimp only
  rw [evalWires_append]
  exact evalWires_prefix x [g] (evalWires x b.gates []) (by simpa using hw)

/-- Newly emitted wire evaluates to `evalGate x (evalWires x b.gates []) g`. -/
theorem CBuilder.emit_eval_new (b : CBuilder) (g : SuccGate) (x : Word) :
    (b.emit g).1.evalWire x (b.emit g).2 = evalGate x (evalWires x b.gates []) g := by
  unfold CBuilder.evalWire CBuilder.emit; dsimp only
  rw [evalWires_append, ← show (evalWires x b.gates []).length = b.gates.length by simp]
  exact evalWires_cons_head x g [] (evalWires x b.gates [])

/-- Evaluating a newly emitted `const` gate. -/
@[simp] theorem CBuilder.emit_const (b : CBuilder) (c : Bool) (x : Word) :
    (b.emit (.const c)).1.evalWire x (b.emit (.const c)).2 = c :=
  CBuilder.emit_eval_new b (.const c) x

/-- Evaluating a newly emitted `input` gate. -/
@[simp] theorem CBuilder.emit_input (b : CBuilder) (i : Nat) (x : Word) :
    (b.emit (.input i)).1.evalWire x (b.emit (.input i)).2 = x.getD i false :=
  CBuilder.emit_eval_new b (.input i) x

/-- Evaluating a newly emitted `not` gate. -/
@[simp] theorem CBuilder.emit_not (b : CBuilder) (u : Nat) (x : Word) :
    (b.emit (.not u)).1.evalWire x (b.emit (.not u)).2 = !(b.evalWire x u) :=
  CBuilder.emit_eval_new b (.not u) x

/-- Evaluating a newly emitted `and` gate. -/
@[simp] theorem CBuilder.emit_and (b : CBuilder) (u v : Nat) (x : Word) :
    (b.emit (.and u v)).1.evalWire x (b.emit (.and u v)).2 = (b.evalWire x u && b.evalWire x v) :=
  CBuilder.emit_eval_new b (.and u v) x

/-- Evaluating a newly emitted `or` gate. -/
@[simp] theorem CBuilder.emit_or (b : CBuilder) (u v : Nat) (x : Word) :
    (b.emit (.or u v)).1.evalWire x (b.emit (.or u v)).2 = (b.evalWire x u || b.evalWire x v) :=
  CBuilder.emit_eval_new b (.or u v) x

/-- Finalize a `CBuilder` at wire `out` into a `SuccCircuit`. -/
def CBuilder.toCircuit (b : CBuilder) (out : Nat) : SuccCircuit := ⟨b.numInputs, b.gates, out⟩

/-- `toCircuit` is well-formed whenever `b.WellFormed` and `out < b.gates.length`. -/
theorem CBuilder.toCircuit_wellFormed {b : CBuilder} {out : Nat}
    (hb : b.WellFormed) (hout : out < b.gates.length) :
    (b.toCircuit out).WellFormed := ⟨hb, hout⟩

/-- Evaluating `b.toCircuit out` agrees with `b.evalWire x out`. -/
@[simp] theorem CBuilder.eval_toCircuit (b : CBuilder) (out : Nat) (x : Word) :
    evalSuccCircuit (b.toCircuit out) x = b.evalWire x out := rfl

/-- Finalize a `CBuilder` at wire list `outs` into a `MultiSuccCircuit`. -/
def CBuilder.toMultiCircuit (b : CBuilder) (outs : List Nat) : MultiSuccCircuit :=
  ⟨b.numInputs, b.gates, outs⟩

/-- `toMultiCircuit` is well-formed whenever every output wire is `< b.gates.length`. -/
theorem CBuilder.toMultiCircuit_wellFormed {b : CBuilder} {outs : List Nat}
    (hb : b.WellFormed) (houts : ∀ w ∈ outs, w < b.gates.length) :
    (b.toMultiCircuit outs).WellFormed := ⟨hb, houts⟩

/-- Prefix-extension relation on `CBuilder` preserving all earlier wire values. -/
def CBuilder.Extends (b' b : CBuilder) : Prop :=
  b'.numInputs = b.numInputs ∧ ∃ suf : List SuccGate, b'.gates = b.gates ++ suf

/-- Reflexivity of `CBuilder.Extends`. -/
theorem CBuilder.extends_refl (b : CBuilder) : b.Extends b := ⟨rfl, [], by simp⟩

/-- Transitivity of `CBuilder.Extends`. -/
theorem CBuilder.extends_trans {b₃ b₂ b₁ : CBuilder} (h₂ : b₃.Extends b₂) (h₁ : b₂.Extends b₁) :
    b₃.Extends b₁ := by
  rcases h₂ with ⟨hn2, s2, hg2⟩; rcases h₁ with ⟨hn1, s1, hg1⟩
  exact ⟨hn2.trans hn1, s1 ++ s2, by rw [hg2, hg1, List.append_assoc]⟩

/-- `emit` extends the previous builder. -/
theorem CBuilder.emit_extends (b : CBuilder) (g : SuccGate) : (b.emit g).1.Extends b :=
  ⟨rfl, [g], rfl⟩

/-- Any extending builder satisfies `b.gates.length ≤ b'.gates.length`. -/
theorem CBuilder.extends_len_le {b' b : CBuilder} (h : b'.Extends b) :
    b.gates.length ≤ b'.gates.length := by
  rcases h with ⟨_, suf, hg⟩; rw [hg, List.length_append]; omega

/-- Any extending builder preserves all wire values below `b.gates.length`. -/
theorem CBuilder.extends_eval {b' b : CBuilder} (h : b'.Extends b) (x : Word) {w : Nat}
    (hw : w < b.gates.length) : b'.evalWire x w = b.evalWire x w := by
  rcases h with ⟨_, suf, hg⟩
  unfold CBuilder.evalWire; rw [hg, evalWires_append]
  exact evalWires_prefix x suf (evalWires x b.gates []) (by simpa using hw)

/-- Emit `XOR` of wires `u` and `v` (`5` gates). -/
def CBuilder.emitXor (b : CBuilder) (u v : Nat) : CBuilder × Nat :=
  let (b1, nu) := b.emit (.not u)
  let (b2, nv) := b1.emit (.not v)
  let (b3, a1) := b2.emit (.and u nv)
  let (b4, a2) := b3.emit (.and nu v)
  b4.emit (.or a1 a2)

/-- Emit `IFF` (equality) of wires `u` and `v` (`5` gates). -/
def CBuilder.emitIff (b : CBuilder) (u v : Nat) : CBuilder × Nat :=
  let (b1, nu) := b.emit (.not u)
  let (b2, nv) := b1.emit (.not v)
  let (b3, a1) := b2.emit (.and u v)
  let (b4, a2) := b3.emit (.and nu nv)
  b4.emit (.or a1 a2)

/-- Emit `ITE` mux `if c then t else f` (`4` gates). -/
def CBuilder.emitIte (b : CBuilder) (c t f : Nat) : CBuilder × Nat :=
  let (b1, nc) := b.emit (.not c)
  let (b2, a1) := b1.emit (.and c t)
  let (b3, a2) := b2.emit (.and nc f)
  b3.emit (.or a1 a2)

/-- Exact specification of `emitXor`. -/
theorem CBuilder.emitXor_spec {b : CBuilder} {u v : Nat}
    (hb : b.WellFormed) (hu : u < b.gates.length) (hv : v < b.gates.length) :
    (b.emitXor u v).1.WellFormed ∧ (b.emitXor u v).1.Extends b ∧
    (b.emitXor u v).2 < (b.emitXor u v).1.gates.length ∧
    (b.emitXor u v).1.gates.length = b.gates.length + 5 ∧
    ∀ x : Word, (b.emitXor u v).1.evalWire x (b.emitXor u v).2 =
      (b.evalWire x u != b.evalWire x v) := by
  unfold CBuilder.emitXor
  let r1 := b.emit (.not u); let r2 := r1.1.emit (.not v)
  let r3 := r2.1.emit (.and u r2.2); let r4 := r3.1.emit (.and r1.2 v)
  have h1 : r1.1.WellFormed := CBuilder.emit_wellFormed hb (by simp [SuccGate.valid, hu])
  have h2 : r2.1.WellFormed := CBuilder.emit_wellFormed h1 (by simp [SuccGate.valid, r1, CBuilder.emit]; omega)
  have h3 : r3.1.WellFormed := CBuilder.emit_wellFormed h2 (by
    simp [SuccGate.valid, r2, r1, CBuilder.emit]; omega)
  have h4 : r4.1.WellFormed := CBuilder.emit_wellFormed h3 (by
    simp [SuccGate.valid, r3, r2, r1, CBuilder.emit]; omega)
  have h5 : (r4.1.emit (.or r3.2 r4.2)).1.WellFormed := CBuilder.emit_wellFormed h4 (by
    simp [SuccGate.valid, r4, r3, r2, r1, CBuilder.emit])
  refine ⟨h5, CBuilder.extends_trans (CBuilder.emit_extends _ _) (CBuilder.extends_trans
    (CBuilder.emit_extends _ _) (CBuilder.extends_trans (CBuilder.emit_extends _ _)
      (CBuilder.extends_trans (CBuilder.emit_extends _ _) (CBuilder.emit_extends _ _)))),
    CBuilder.emit_wire_lt _ _, by simp [r4, r3, r2, r1, CBuilder.emit, Nat.add_assoc], fun x => ?_⟩
  have he2b : r2.1.Extends b := CBuilder.extends_trans (CBuilder.emit_extends _ _) (CBuilder.emit_extends _ _)
  have he31 : r3.1.Extends r1.1 := CBuilder.extends_trans (CBuilder.emit_extends _ _) (CBuilder.emit_extends _ _)
  have he3b : r3.1.Extends b := CBuilder.extends_trans he31 (CBuilder.emit_extends _ _)
  have hnu : r1.1.evalWire x r1.2 = !(b.evalWire x u) := CBuilder.emit_not b u x
  have hnv : r2.1.evalWire x r2.2 = !(b.evalWire x v) := by
    rw [CBuilder.emit_not, CBuilder.emit_eval_old b _ x hv]
  have ha1 : r3.1.evalWire x r3.2 = (b.evalWire x u && !(b.evalWire x v)) := by
    rw [CBuilder.emit_and, CBuilder.extends_eval he2b x hu, hnv]
  have ha2 : r4.1.evalWire x r4.2 = (!(b.evalWire x u) && b.evalWire x v) := by
    rw [CBuilder.emit_and, CBuilder.extends_eval he31 x (CBuilder.emit_wire_lt _ _), hnu,
      CBuilder.extends_eval he3b x hv]
  rw [CBuilder.emit_or, CBuilder.emit_eval_old r3.1 _ x (CBuilder.emit_wire_lt _ _), ha1, ha2]
  cases b.evalWire x u <;> cases b.evalWire x v <;> rfl

/-- Exact specification of `emitIff`. -/
theorem CBuilder.emitIff_spec {b : CBuilder} {u v : Nat}
    (hb : b.WellFormed) (hu : u < b.gates.length) (hv : v < b.gates.length) :
    (b.emitIff u v).1.WellFormed ∧ (b.emitIff u v).1.Extends b ∧
    (b.emitIff u v).2 < (b.emitIff u v).1.gates.length ∧
    (b.emitIff u v).1.gates.length = b.gates.length + 5 ∧
    ∀ x : Word, (b.emitIff u v).1.evalWire x (b.emitIff u v).2 =
      (b.evalWire x u == b.evalWire x v) := by
  unfold CBuilder.emitIff
  let r1 := b.emit (.not u); let r2 := r1.1.emit (.not v)
  let r3 := r2.1.emit (.and u v); let r4 := r3.1.emit (.and r1.2 r2.2)
  have h1 : r1.1.WellFormed := CBuilder.emit_wellFormed hb (by simp [SuccGate.valid, hu])
  have h2 : r2.1.WellFormed := CBuilder.emit_wellFormed h1 (by simp [SuccGate.valid, r1, CBuilder.emit]; omega)
  have h3 : r3.1.WellFormed := CBuilder.emit_wellFormed h2 (by
    simp [SuccGate.valid, r2, r1, CBuilder.emit]; omega)
  have h4 : r4.1.WellFormed := CBuilder.emit_wellFormed h3 (by
    simp [SuccGate.valid, r3, r2, r1, CBuilder.emit])
  have h5 : (r4.1.emit (.or r3.2 r4.2)).1.WellFormed := CBuilder.emit_wellFormed h4 (by
    simp [SuccGate.valid, r4, r3, r2, r1, CBuilder.emit])
  refine ⟨h5, CBuilder.extends_trans (CBuilder.emit_extends _ _) (CBuilder.extends_trans
    (CBuilder.emit_extends _ _) (CBuilder.extends_trans (CBuilder.emit_extends _ _)
      (CBuilder.extends_trans (CBuilder.emit_extends _ _) (CBuilder.emit_extends _ _)))),
    CBuilder.emit_wire_lt _ _, by simp [r4, r3, r2, r1, CBuilder.emit, Nat.add_assoc], fun x => ?_⟩
  have he2b : r2.1.Extends b := CBuilder.extends_trans (CBuilder.emit_extends _ _) (CBuilder.emit_extends _ _)
  have he31 : r3.1.Extends r1.1 := CBuilder.extends_trans (CBuilder.emit_extends _ _) (CBuilder.emit_extends _ _)
  have hnu : r1.1.evalWire x r1.2 = !(b.evalWire x u) := CBuilder.emit_not b u x
  have hnv : r2.1.evalWire x r2.2 = !(b.evalWire x v) := by
    rw [CBuilder.emit_not, CBuilder.emit_eval_old b _ x hv]
  have ha1 : r3.1.evalWire x r3.2 = (b.evalWire x u && b.evalWire x v) := by
    rw [CBuilder.emit_and, CBuilder.extends_eval he2b x hu, CBuilder.extends_eval he2b x hv]
  have ha2 : r4.1.evalWire x r4.2 = (!(b.evalWire x u) && !(b.evalWire x v)) := by
    rw [CBuilder.emit_and, CBuilder.extends_eval he31 x (CBuilder.emit_wire_lt _ _), hnu,
      CBuilder.emit_eval_old r2.1 _ x (CBuilder.emit_wire_lt _ _), hnv]
  rw [CBuilder.emit_or, CBuilder.emit_eval_old r3.1 _ x (CBuilder.emit_wire_lt _ _), ha1, ha2]
  cases b.evalWire x u <;> cases b.evalWire x v <;> rfl

/-- Exact specification of `emitIte`. -/
theorem CBuilder.emitIte_spec {b : CBuilder} {c t f : Nat}
    (hb : b.WellFormed) (hc : c < b.gates.length) (ht : t < b.gates.length)
    (hf : f < b.gates.length) :
    (b.emitIte c t f).1.WellFormed ∧ (b.emitIte c t f).1.Extends b ∧
    (b.emitIte c t f).2 < (b.emitIte c t f).1.gates.length ∧
    (b.emitIte c t f).1.gates.length = b.gates.length + 4 ∧
    ∀ x : Word, (b.emitIte c t f).1.evalWire x (b.emitIte c t f).2 =
      (if b.evalWire x c then b.evalWire x t else b.evalWire x f) := by
  unfold CBuilder.emitIte
  let r1 := b.emit (.not c); let r2 := r1.1.emit (.and c t); let r3 := r2.1.emit (.and r1.2 f)
  have h1 : r1.1.WellFormed := CBuilder.emit_wellFormed hb (by simp [SuccGate.valid, hc])
  have h2 : r2.1.WellFormed := CBuilder.emit_wellFormed h1 (by simp [SuccGate.valid, r1, CBuilder.emit]; omega)
  have h3 : r3.1.WellFormed := CBuilder.emit_wellFormed h2 (by
    simp [SuccGate.valid, r2, r1, CBuilder.emit]; omega)
  have h4 : (r3.1.emit (.or r2.2 r3.2)).1.WellFormed := CBuilder.emit_wellFormed h3 (by
    simp [SuccGate.valid, r3, r2, r1, CBuilder.emit])
  refine ⟨h4, CBuilder.extends_trans (CBuilder.emit_extends _ _) (CBuilder.extends_trans
    (CBuilder.emit_extends _ _) (CBuilder.extends_trans (CBuilder.emit_extends _ _)
      (CBuilder.emit_extends _ _))),
    CBuilder.emit_wire_lt _ _, by simp [r3, r2, r1, CBuilder.emit, Nat.add_assoc], fun x => ?_⟩
  have he2b : r2.1.Extends b := CBuilder.extends_trans (CBuilder.emit_extends _ _) (CBuilder.emit_extends _ _)
  have hnc : r1.1.evalWire x r1.2 = !(b.evalWire x c) := CBuilder.emit_not b c x
  have ha1 : r2.1.evalWire x r2.2 = (b.evalWire x c && b.evalWire x t) := by
    rw [CBuilder.emit_and, CBuilder.emit_eval_old b _ x hc, CBuilder.emit_eval_old b _ x ht]
  have ha2 : r3.1.evalWire x r3.2 = (!(b.evalWire x c) && b.evalWire x f) := by
    rw [CBuilder.emit_and, CBuilder.emit_eval_old r1.1 _ x (CBuilder.emit_wire_lt _ _), hnc,
      CBuilder.extends_eval he2b x hf]
  rw [CBuilder.emit_or, CBuilder.emit_eval_old r2.1 _ x (CBuilder.emit_wire_lt _ _), ha1, ha2]
  cases b.evalWire x c <;> cases b.evalWire x t <;> cases b.evalWire x f <;> rfl

/-- Emit conjunction of a list of wires (returning `const true` on `[]`). -/
def CBuilder.emitAndList (b : CBuilder) : List Nat → CBuilder × Nat
  | [] => b.emit (.const true)
  | [w] => b.emit (.and w w)
  | w :: ws => let (b1, acc) := b.emitAndList ws; b1.emit (.and w acc)

/-- Emit disjunction of a list of wires (returning `const false` on `[]`). -/
def CBuilder.emitOrList (b : CBuilder) : List Nat → CBuilder × Nat
  | [] => b.emit (.const false)
  | [w] => b.emit (.or w w)
  | w :: ws => let (b1, acc) := b.emitOrList ws; b1.emit (.or w acc)

/-- Exact specification of `emitAndList`. -/
theorem CBuilder.emitAndList_spec (ws : List Nat) :
    ∀ {b : CBuilder}, b.WellFormed → (∀ w ∈ ws, w < b.gates.length) →
      (b.emitAndList ws).1.WellFormed ∧ (b.emitAndList ws).1.Extends b ∧
      (b.emitAndList ws).2 < (b.emitAndList ws).1.gates.length ∧
      (b.emitAndList ws).1.gates.length ≤ b.gates.length + ws.length + 1 ∧
      ∀ x : Word, (b.emitAndList ws).1.evalWire x (b.emitAndList ws).2 = ws.all (b.evalWire x) := by
  induction ws with
  | nil =>
      intro b hb _
      exact ⟨CBuilder.emit_wellFormed hb rfl, CBuilder.emit_extends _ _, CBuilder.emit_wire_lt _ _,
        by simp [CBuilder.emitAndList, CBuilder.emit], fun _ => by
          simp [CBuilder.emitAndList, CBuilder.emit_eval_new, evalGate]⟩
  | cons w ws ih =>
      intro b hb hws
      cases ws with
      | nil =>
          have hw := hws w (List.mem_cons_self ..)
          refine ⟨CBuilder.emit_wellFormed hb (by simp [SuccGate.valid, hw]),
            CBuilder.emit_extends _ _, CBuilder.emit_wire_lt _ _,
            by simp [CBuilder.emitAndList, CBuilder.emit], fun x => ?_⟩
          simp only [CBuilder.emitAndList, CBuilder.emit_and, Bool.and_self, List.all_cons,
            List.all_nil, Bool.and_true]
      | cons w2 ws2 =>
          have hw := hws w (List.mem_cons_self ..)
          obtain ⟨hwf1, hext1, hlt1, hlen1, hev1⟩ :=
            ih hb fun u hu => hws u (List.mem_cons_of_mem _ hu)
          have hw1 := Nat.lt_of_lt_of_le hw (CBuilder.extends_len_le hext1)
          refine ⟨CBuilder.emit_wellFormed hwf1 (by simp [SuccGate.valid, hw1, hlt1]),
            CBuilder.extends_trans (CBuilder.emit_extends _ _) hext1, CBuilder.emit_wire_lt _ _,
            ?_, fun x => ?_⟩
          · change ((b.emitAndList (w2 :: ws2)).1.gates ++ [_]).length ≤ _
            rw [List.length_append, List.length_singleton, List.length_cons]
            omega
          · simp only [CBuilder.emitAndList, CBuilder.emit_and]
            rw [CBuilder.extends_eval hext1 x hw, hev1 x]; simp [List.all_cons]

/-- Exact specification of `emitOrList`. -/
theorem CBuilder.emitOrList_spec (ws : List Nat) :
    ∀ {b : CBuilder}, b.WellFormed → (∀ w ∈ ws, w < b.gates.length) →
      (b.emitOrList ws).1.WellFormed ∧ (b.emitOrList ws).1.Extends b ∧
      (b.emitOrList ws).2 < (b.emitOrList ws).1.gates.length ∧
      (b.emitOrList ws).1.gates.length ≤ b.gates.length + ws.length + 1 ∧
      ∀ x : Word, (b.emitOrList ws).1.evalWire x (b.emitOrList ws).2 = ws.any (b.evalWire x) := by
  induction ws with
  | nil =>
      intro b hb _
      exact ⟨CBuilder.emit_wellFormed hb rfl, CBuilder.emit_extends _ _, CBuilder.emit_wire_lt _ _,
        by simp [CBuilder.emitOrList, CBuilder.emit], fun _ => by
          simp [CBuilder.emitOrList]⟩
  | cons w ws ih =>
      intro b hb hws
      cases ws with
      | nil =>
          have hw := hws w (List.mem_cons_self ..)
          refine ⟨CBuilder.emit_wellFormed hb (by simp [SuccGate.valid, hw]),
            CBuilder.emit_extends _ _, CBuilder.emit_wire_lt _ _,
            by simp [CBuilder.emitOrList, CBuilder.emit], fun x => ?_⟩
          simp only [CBuilder.emitOrList, CBuilder.emit_or, Bool.or_self, List.any_cons,
            List.any_nil, Bool.or_false]
      | cons w2 ws2 =>
          have hw := hws w (List.mem_cons_self ..)
          obtain ⟨hwf1, hext1, hlt1, hlen1, hev1⟩ :=
            ih hb fun u hu => hws u (List.mem_cons_of_mem _ hu)
          have hw1 := Nat.lt_of_lt_of_le hw (CBuilder.extends_len_le hext1)
          refine ⟨CBuilder.emit_wellFormed hwf1 (by simp [SuccGate.valid, hw1, hlt1]),
            CBuilder.extends_trans (CBuilder.emit_extends _ _) hext1, CBuilder.emit_wire_lt _ _,
            ?_, fun x => ?_⟩
          · change ((b.emitOrList (w2 :: ws2)).1.gates ++ [_]).length ≤ _
            rw [List.length_append, List.length_singleton, List.length_cons]
            omega
          · simp only [CBuilder.emitOrList, CBuilder.emit_or]
            rw [CBuilder.extends_eval hext1 x hw, hev1 x]; simp [List.any_cons]

/-- Emit equality test comparing two equal-length wire lists. -/
def CBuilder.emitEqBits (b : CBuilder) : List Nat → List Nat → CBuilder × Nat
  | [], [] => b.emit (.const true)
  | u :: us, v :: vs =>
      let (b1, eqH) := b.emitIff u v
      let (b2, eqT) := b1.emitEqBits us vs
      b2.emit (.and eqH eqT)
  | _, _ => b.emit (.const false)

/-- Exact specification of `emitEqBits`. -/
theorem CBuilder.emitEqBits_spec : ∀ (us vs : List Nat), us.length = vs.length →
    ∀ {b : CBuilder}, b.WellFormed →
      (∀ u ∈ us, u < b.gates.length) → (∀ v ∈ vs, v < b.gates.length) →
      (b.emitEqBits us vs).1.WellFormed ∧ (b.emitEqBits us vs).1.Extends b ∧
      (b.emitEqBits us vs).2 < (b.emitEqBits us vs).1.gates.length ∧
      (b.emitEqBits us vs).1.gates.length ≤ b.gates.length + 6 * us.length + 1 ∧
      ∀ x : Word, (b.emitEqBits us vs).1.evalWire x (b.emitEqBits us vs).2 =
        decide (us.map (b.evalWire x) = vs.map (b.evalWire x))
  | [], [], _, b, hb, _, _ =>
      ⟨CBuilder.emit_wellFormed hb rfl, CBuilder.emit_extends _ _, CBuilder.emit_wire_lt _ _,
        by simp [CBuilder.emitEqBits, CBuilder.emit], fun _ => by simp [CBuilder.emitEqBits]⟩
  | u :: us, v :: vs, hlen, b, hb, hus, hvs => by
      obtain ⟨hwf1, hext1, hlt1, hlen1, hev1⟩ :=
        CBuilder.emitIff_spec hb (hus u (List.mem_cons_self ..)) (hvs v (List.mem_cons_self ..))
      let r1 := b.emitIff u v
      obtain ⟨hwf2, hext2, hlt2, hlen2, hev2⟩ := emitEqBits_spec us vs (by simpa using hlen) hwf1
        (fun w hw => Nat.lt_of_lt_of_le (hus w (List.mem_cons_of_mem _ hw)) (CBuilder.extends_len_le hext1))
        (fun w hw => Nat.lt_of_lt_of_le (hvs w (List.mem_cons_of_mem _ hw)) (CBuilder.extends_len_le hext1))
      let r2 := r1.1.emitEqBits us vs
      have hlt1' := Nat.lt_of_lt_of_le hlt1 (CBuilder.extends_len_le hext2)
      dsimp only [CBuilder.emitEqBits]
      refine ⟨CBuilder.emit_wellFormed hwf2 (by simp [SuccGate.valid, hlt1', hlt2, r2]),
        CBuilder.extends_trans (CBuilder.emit_extends _ _) (CBuilder.extends_trans hext2 hext1),
        CBuilder.emit_wire_lt _ _, ?_, fun x => ?_⟩
      · change (r2.1.gates ++ [_]).length ≤ b.gates.length + 6 * (u :: us).length + 1
        rw [List.length_append, List.length_singleton, List.length_cons]
        have hlen2' : r2.1.gates.length ≤ r1.1.gates.length + 6 * us.length + 1 := hlen2
        have hlen1' : r1.1.gates.length = b.gates.length + 5 := hlen1
        omega
      · rw [CBuilder.emit_and]
        rw [CBuilder.extends_eval hext2 x hlt1, hev1 x, hev2 x]
        rw [List.map_congr_left fun w hw => CBuilder.extends_eval hext1 x (hus w (List.mem_cons_of_mem _ hw)),
          List.map_congr_left fun w hw => CBuilder.extends_eval hext1 x (hvs w (List.mem_cons_of_mem _ hw))]
        cases h1 : (b.evalWire x u == b.evalWire x v) <;> simp_all
  | [], _ :: _, hlen, _, _, _, _ => by simp at hlen
  | _ :: _, [], hlen, _, _, _, _ => by simp at hlen

/-- Emit equality test comparing wire list `ws` against constant bit-pattern `bits`. -/
def CBuilder.emitEqConst (b : CBuilder) : List Nat → Word → CBuilder × Nat
  | [], [] => b.emit (.const true)
  | w :: ws, bit :: bits =>
      let (b1, lit) := if bit then b.emit (.and w w) else b.emit (.not w)
      let (b2, tl) := b1.emitEqConst ws bits
      b2.emit (.and lit tl)
  | _, _ => b.emit (.const false)

/-- Exact specification of `emitEqConst`. -/
theorem CBuilder.emitEqConst_spec : ∀ (ws : List Nat) (bits : Word), ws.length = bits.length →
    ∀ {b : CBuilder}, b.WellFormed → (∀ w ∈ ws, w < b.gates.length) →
      (b.emitEqConst ws bits).1.WellFormed ∧ (b.emitEqConst ws bits).1.Extends b ∧
      (b.emitEqConst ws bits).2 < (b.emitEqConst ws bits).1.gates.length ∧
      (b.emitEqConst ws bits).1.gates.length ≤ b.gates.length + 2 * ws.length + 1 ∧
      ∀ x : Word, (b.emitEqConst ws bits).1.evalWire x (b.emitEqConst ws bits).2 =
        decide (ws.map (b.evalWire x) = bits)
  | [], [], _, b, hb, _ =>
      ⟨CBuilder.emit_wellFormed hb rfl, CBuilder.emit_extends _ _, CBuilder.emit_wire_lt _ _,
        by simp [CBuilder.emitEqConst, CBuilder.emit], fun _ => by simp [CBuilder.emitEqConst]⟩
  | w :: ws, bit :: bits, hlen, b, hb, hws => by
      have hw := hws w (List.mem_cons_self ..)
      let r1 := if bit then b.emit (.and w w) else b.emit (.not w)
      have hr1 : r1.1.WellFormed ∧ r1.1.Extends b ∧ r1.2 < r1.1.gates.length ∧
          r1.1.gates.length = b.gates.length + 1 ∧
          ∀ x, r1.1.evalWire x r1.2 = (b.evalWire x w == bit) := by
        cases bit
        · refine ⟨CBuilder.emit_wellFormed hb (by simp [SuccGate.valid, hw]),
            CBuilder.emit_extends _ _, CBuilder.emit_wire_lt _ _,
            by simp [r1, CBuilder.emit], fun x => ?_⟩
          simp only [r1, Bool.false_eq_true, ↓reduceIte, CBuilder.emit_not]
          cases b.evalWire x w <;> rfl
        · refine ⟨CBuilder.emit_wellFormed hb (by simp [SuccGate.valid, hw]),
            CBuilder.emit_extends _ _, CBuilder.emit_wire_lt _ _,
            by simp [r1, CBuilder.emit], fun x => ?_⟩
          simp only [r1, ↓reduceIte, CBuilder.emit_and]
          cases b.evalWire x w <;> rfl
      rcases hr1 with ⟨hwf1, hext1, hlt1, hlen1, hev1⟩
      obtain ⟨hwf2, hext2, hlt2, hlen2, hev2⟩ := emitEqConst_spec ws bits (by simpa using hlen) hwf1
        fun u hu => Nat.lt_of_lt_of_le (hws u (List.mem_cons_of_mem _ hu)) (CBuilder.extends_len_le hext1)
      let r2 := r1.1.emitEqConst ws bits
      have hlt1' := Nat.lt_of_lt_of_le hlt1 (CBuilder.extends_len_le hext2)
      change (r2.1.emit (.and r1.2 r2.2)).1.WellFormed ∧ (r2.1.emit (.and r1.2 r2.2)).1.Extends b ∧
        (r2.1.emit (.and r1.2 r2.2)).2 < (r2.1.emit (.and r1.2 r2.2)).1.gates.length ∧
        (r2.1.emit (.and r1.2 r2.2)).1.gates.length ≤ b.gates.length + 2 * (w :: ws).length + 1 ∧
        ∀ x : Word, (r2.1.emit (.and r1.2 r2.2)).1.evalWire x (r2.1.emit (.and r1.2 r2.2)).2 =
          decide ((w :: ws).map (b.evalWire x) = bit :: bits)
      refine ⟨CBuilder.emit_wellFormed hwf2 (by simp [SuccGate.valid, hlt1', hlt2, r2]),
        CBuilder.extends_trans (CBuilder.emit_extends _ _) (CBuilder.extends_trans hext2 hext1),
        CBuilder.emit_wire_lt _ _, ?_, fun x => ?_⟩
      · change (r2.1.gates ++ [_]).length ≤ b.gates.length + 2 * (w :: ws).length + 1
        rw [List.length_append, List.length_singleton, List.length_cons]
        have hlen2' : r2.1.gates.length ≤ r1.1.gates.length + 2 * ws.length + 1 := hlen2
        have hlen1' : r1.1.gates.length = b.gates.length + 1 := hlen1
        omega
      · rw [CBuilder.emit_and]
        rw [CBuilder.extends_eval hext2 x hlt1, hev1 x, hev2 x]
        rw [List.map_congr_left fun u hu => CBuilder.extends_eval hext1 x (hws u (List.mem_cons_of_mem _ hu))]
        cases h1 : (b.evalWire x w == bit) <;> simp_all
  | [], _ :: _, hlen, _, _, _ => by simp at hlen
  | _ :: _, [], hlen, _, _, _ => by simp at hlen

/-- Emit `k` consecutive input wires starting at `start`. -/
def CBuilder.emitInputRange (b : CBuilder) (start : Nat) : Nat → CBuilder × List Nat
  | 0 => (b, [])
  | k + 1 =>
      let (b1, w) := b.emit (.input start)
      let (b2, ws) := b1.emitInputRange (start + 1) k
      (b2, w :: ws)

/-- Exact specification of `emitInputRange`. -/
theorem CBuilder.emitInputRange_spec : ∀ (k start : Nat) {b : CBuilder},
    b.WellFormed → start + k ≤ b.numInputs →
      (b.emitInputRange start k).1.WellFormed ∧ (b.emitInputRange start k).1.Extends b ∧
      (b.emitInputRange start k).2.length = k ∧
      (∀ w ∈ (b.emitInputRange start k).2, w < (b.emitInputRange start k).1.gates.length) ∧
      (b.emitInputRange start k).1.gates.length = b.gates.length + k ∧
      ∀ x : Word, ((b.emitInputRange start k).2.map ((b.emitInputRange start k).1.evalWire x)) =
        (List.range k).map fun j => x.getD (start + j) false
  | 0, _, b, hb, _ =>
      ⟨hb, CBuilder.extends_refl b, rfl, (fun _ h => by cases h),
        (by simp [CBuilder.emitInputRange]), fun _ => rfl⟩
  | k + 1, start, b, hb, hbd => by
      have hwf1 : (b.emit (.input start)).1.WellFormed :=
        CBuilder.emit_wellFormed hb (by simp only [SuccGate.valid, decide_eq_true_eq]; omega)
      have hbd1 : start + 1 + k ≤ (b.emit (.input start)).1.numInputs := by
        show start + 1 + k ≤ b.numInputs; omega
      obtain ⟨hwf2, hext2, hlen, houts, hglen, hev⟩ := emitInputRange_spec k (start + 1) hwf1 hbd1
      refine ⟨hwf2, CBuilder.extends_trans hext2 (CBuilder.emit_extends _ _),
        by simp [CBuilder.emitInputRange, hlen], fun u hu => by
          rcases List.mem_cons.mp hu with rfl | hu'
          · exact Nat.lt_of_lt_of_le (CBuilder.emit_wire_lt _ _) (CBuilder.extends_len_le hext2)
          · exact houts u hu',
        by simp only [CBuilder.emitInputRange, CBuilder.emit, List.length_append,
          List.length_singleton] at hglen ⊢; omega, fun x => ?_⟩
      simp only [CBuilder.emitInputRange, List.map_cons, List.range_succ_eq_map, List.map_map]
      rw [CBuilder.extends_eval hext2 x (CBuilder.emit_wire_lt _ _), CBuilder.emit_input, hev x]
      simp only [Nat.add_zero, Function.comp_def, Nat.add_assoc, Nat.add_comm 1]

/-- Emit a list of constant Boolean wires matching `bits`. -/
def CBuilder.emitConstBits (b : CBuilder) : Word → CBuilder × List Nat
  | [] => (b, [])
  | bit :: bits =>
      let (b1, w) := b.emit (.const bit)
      let (b2, ws) := b1.emitConstBits bits
      (b2, w :: ws)

/-- Exact specification of `emitConstBits`. -/
theorem CBuilder.emitConstBits_spec : ∀ (bits : Word) {b : CBuilder}, b.WellFormed →
      (b.emitConstBits bits).1.WellFormed ∧ (b.emitConstBits bits).1.Extends b ∧
      (b.emitConstBits bits).2.length = bits.length ∧
      (∀ w ∈ (b.emitConstBits bits).2, w < (b.emitConstBits bits).1.gates.length) ∧
      (b.emitConstBits bits).1.gates.length = b.gates.length + bits.length ∧
      ∀ x : Word, ((b.emitConstBits bits).2.map ((b.emitConstBits bits).1.evalWire x)) = bits
  | [], b, hb =>
      ⟨hb, CBuilder.extends_refl b, rfl, (fun _ h => by cases h),
        (by simp [CBuilder.emitConstBits]), fun _ => rfl⟩
  | bit :: bits, b, hb => by
      have hwf1 : (b.emit (.const bit)).1.WellFormed :=
        @CBuilder.emit_wellFormed b (.const bit) hb rfl
      obtain ⟨hwf2, hext2, hlen, houts, hglen, hev⟩ := emitConstBits_spec bits hwf1
      refine ⟨hwf2, CBuilder.extends_trans hext2 (CBuilder.emit_extends _ _),
        by simp [CBuilder.emitConstBits, hlen], fun u hu => by
          rcases List.mem_cons.mp hu with rfl | hu'
          · exact Nat.lt_of_lt_of_le (CBuilder.emit_wire_lt _ _) (CBuilder.extends_len_le hext2)
          · exact houts u hu',
        ?_, fun x => ?_⟩
      · change ((b.emit (.const bit)).1.emitConstBits bits).1.gates.length =
          b.gates.length + (bit :: bits).length
        rw [hglen, List.length_cons]
        change (b.gates ++ [_]).length + bits.length = _
        rw [List.length_append, List.length_singleton]; omega
      · simp only [CBuilder.emitConstBits, List.map_cons]
        rw [CBuilder.extends_eval hext2 x (CBuilder.emit_wire_lt _ _), CBuilder.emit_const, hev x]

/-! ### 2.2 Canonical Self-Delimiting Circuit Codec & Succinct Operator -/

/-- Encode one `SuccGate` as three natural numbers `(tag, a, b)`. -/
def encodeGateNats : SuccGate → List Nat
  | .const false => [0, 0, 0]
  | .const true => [1, 0, 0]
  | .input i => [2, i, 0]
  | .not u => [3, u, 0]
  | .and u v => [4, u, v]
  | .or u v => [5, u, v]

/-- Decode one `SuccGate` from `(tag, a, b)`. -/
def decodeGateNats (tag a b : Nat) : Option SuccGate :=
  match tag with
  | 0 => some (.const false)
  | 1 => some (.const true)
  | 2 => some (.input a)
  | 3 => some (.not a)
  | 4 => some (.and a b)
  | 5 => some (.or a b)
  | _ => none

/-- Decode a flat natural-number list into a list of `SuccGate`s. -/
def decodeGateList : List Nat → Option (List SuccGate)
  | [] => some []
  | tag :: a :: b :: rest =>
      match decodeGateNats tag a b, decodeGateList rest with
      | some g, some gs => some (g :: gs)
      | _, _ => none
  | _ => none

private theorem decodeGateList_flatMap (gs : List SuccGate) :
    decodeGateList (gs.flatMap encodeGateNats) = some gs := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
      cases g with
      | const b => cases b <;> simp [encodeGateNats, decodeGateList, decodeGateNats, ih]
      | input _ => simp [encodeGateNats, decodeGateList, decodeGateNats, ih]
      | not _ => simp [encodeGateNats, decodeGateList, decodeGateNats, ih]
      | and _ _ => simp [encodeGateNats, decodeGateList, decodeGateNats, ih]
      | or _ _ => simp [encodeGateNats, decodeGateList, decodeGateNats, ih]

private theorem decodeGateList_length :
    ∀ (ns : List Nat) (gs : List SuccGate), decodeGateList ns = some gs → 3 * gs.length = ns.length
  | [], gs, h => by simp only [decodeGateList, Option.some.injEq] at h; subst h; rfl
  | [_], _, h => by cases h
  | [_, _], _, h => by cases h
  | tag :: a :: b :: rest, gs, h => by
      simp only [decodeGateList] at h
      cases hg : decodeGateNats tag a b <;> cases htl : decodeGateList rest <;>
        simp [hg, htl] at h
      subst h
      have ih := decodeGateList_length rest _ htl
      simp only [List.length_cons]; omega

/-- Canonical self-delimiting binary encoding of a `SuccCircuit`. -/
def encodeSuccCircuit (C : SuccCircuit) : Word :=
  encodeNatList (C.numInputs :: C.outWire :: C.gates.flatMap encodeGateNats)

/-- Total decoder for `encodeSuccCircuit`. -/
def decodeSuccCircuit (w : Word) : Option SuccCircuit :=
  match decodeNatList w with
  | some (numInputs :: outWire :: rest) =>
      match decodeGateList rest with
      | some gs => some ⟨numInputs, gs, outWire⟩
      | none => none
  | _ => none

/-- Round-trip law: `decodeSuccCircuit (encodeSuccCircuit C) = some C`. -/
@[simp] theorem decodeSuccCircuit_encodeSuccCircuit (C : SuccCircuit) :
    decodeSuccCircuit (encodeSuccCircuit C) = some C := by
  unfold decodeSuccCircuit encodeSuccCircuit
  rw [decodeNatList_encodeNatList]
  dsimp only
  rw [decodeGateList_flatMap]

/-- Any circuit decoded from `w` satisfies `C.numInputs < w.length` and `C.size < w.length`. -/
theorem decodeSuccCircuit_bounds {w : Word} {C : SuccCircuit} (h : decodeSuccCircuit w = some C) :
    C.numInputs < w.length ∧ C.size < w.length := by
  unfold decodeSuccCircuit at h
  cases hd : decodeNatList w with
  | none => simp [hd] at h
  | some ns =>
      simp only [hd] at h
      cases ns with
      | nil => simp at h
      | cons ni tl =>
          cases tl with
          | nil => simp at h
          | cons ow rest =>
              simp only at h
              cases hg : decodeGateList rest with
              | none => simp [hg] at h
              | some gs =>
                  simp only [hg, Option.some.injEq] at h
                  subst h
                  obtain ⟨hlen, hall⟩ := decodeNatList_bounds hd
                  have hgl := decodeGateList_length rest gs hg
                  refine ⟨hall ni (List.mem_cons_self ..), ?_⟩
                  simp only [SuccCircuit.size, List.length_cons] at hlen ⊢
                  omega

/-- Explicit quadratic upper bound on `(encodeSuccCircuit C).length` for any well-formed `C`. -/
theorem encodeSuccCircuit_length_le {C : SuccCircuit} (hC : C.WellFormed) :
    (encodeSuccCircuit C).length ≤
      (2 * C.numInputs + 2 * C.size + 12) * (C.size + 1) := by
  have hsum : ∀ (base : Nat) (gs : List SuccGate),
      gatesValidFrom C.numInputs base gs = true →
      ((gs.flatMap encodeGateNats).flatMap unary).length ≤
        gs.length * (2 * C.numInputs + 2 * (base + gs.length) + 8) := by
    intro base gs
    induction gs generalizing base with
    | nil => intro _; simp
    | cons g gs ih =>
        intro hv
        simp only [gatesValidFrom, Bool.and_eq_true] at hv
        have htail := ih (base + 1) hv.2
        have hg : ((encodeGateNats g).flatMap unary).length ≤
            2 * C.numInputs + 2 * (base + (gs.length + 1)) + 8 := by
          cases g with
          | const b => cases b <;> simp [encodeGateNats, unary]
          | input _ => simp only [SuccGate.valid, decide_eq_true_eq] at hv; simp [encodeGateNats, unary]; omega
          | not _ => simp only [SuccGate.valid, decide_eq_true_eq] at hv; simp [encodeGateNats, unary]; omega
          | and _ _ =>
              simp only [SuccGate.valid, Bool.and_eq_true, decide_eq_true_eq] at hv
              simp [encodeGateNats, unary]; omega
          | or _ _ =>
              simp only [SuccGate.valid, Bool.and_eq_true, decide_eq_true_eq] at hv
              simp [encodeGateNats, unary]; omega
        have hglen : ((g :: gs).flatMap encodeGateNats).flatMap unary =
            (encodeGateNats g).flatMap unary ++ (gs.flatMap encodeGateNats).flatMap unary := by
          simp [List.flatMap_append]
        rw [hglen, List.length_append, List.length_cons, Nat.succ_mul]
        rw [show base + 1 + gs.length = base + (gs.length + 1) by omega] at htail
        omega
  have hflatLen : ∀ gs : List SuccGate, (gs.flatMap encodeGateNats).length = 3 * gs.length := by
    intro gs
    induction gs with
    | nil => rfl
    | cons g gs ih =>
        cases g with
        | const b => cases b <;> simp [encodeGateNats, ih] <;> omega
        | input _ => simp [encodeGateNats, ih]; omega
        | not _ => simp [encodeGateNats, ih]; omega
        | and _ _ => simp [encodeGateNats, ih]; omega
        | or _ _ => simp [encodeGateNats, ih]; omega
  have hbody := hsum 0 C.gates hC.1
  have hout : C.outWire < C.gates.length := hC.2
  simp only [encodeSuccCircuit, encodeNatList, SuccCircuit.size, List.length_append,
    unary_length, List.length_cons, List.flatMap_cons, hflatLen, Nat.zero_add] at hbody ⊢
  nlinarith

/-- Encode a `MultiSuccCircuit` as a self-delimiting binary word. -/
def encodeMultiSuccCircuit (M : MultiSuccCircuit) : Word :=
  pairWord (encodeNatList (M.numInputs :: M.outWires))
    (encodeNatList (M.gates.flatMap encodeGateNats))

/-- Total decoder for `encodeMultiSuccCircuit`. -/
def decodeMultiSuccCircuit (w : Word) : Option MultiSuccCircuit :=
  match unpairWord w with
  | some (wHead, wGates) =>
      match decodeNatList wHead, decodeNatList wGates with
      | some (numInputs :: outWires), some gNats =>
          match decodeGateList gNats with
          | some gs => some ⟨numInputs, gs, outWires⟩
          | none => none
      | _, _ => none
  | none => none

/-- Round-trip law for `decodeMultiSuccCircuit` and `encodeMultiSuccCircuit`. -/
@[simp] theorem decodeMultiSuccCircuit_encodeMultiSuccCircuit (M : MultiSuccCircuit) :
    decodeMultiSuccCircuit (encodeMultiSuccCircuit M) = some M := by
  unfold decodeMultiSuccCircuit encodeMultiSuccCircuit
  rw [unpairWord_pairWord]; dsimp only
  rw [decodeNatList_encodeNatList, decodeNatList_encodeNatList]; dsimp only
  rw [decodeGateList_flatMap]

/-- Succinct truth-table expansion: `T(C) := [C(0), C(1), ..., C(2^n - 1)]`. -/
def expandTable (C : SuccCircuit) : Word :=
  (List.range (2 ^ C.numInputs)).map fun i => evalSuccCircuit C (bitsOfNat C.numInputs i)

/-- The expanded truth table `expandTable C` has exact length `2 ^ C.numInputs`. -/
@[simp] theorem expandTable_length (C : SuccCircuit) :
    (expandTable C).length = 2 ^ C.numInputs := by simp [expandTable]

/-- Bit `i` of `expandTable C` equals `evalSuccCircuit C (bitsOfNat C.numInputs i)` for `i < 2^n`. -/
theorem expandTable_getD (C : SuccCircuit) {i : Nat} (hi : i < 2 ^ C.numInputs) :
    (expandTable C).getD i false = evalSuccCircuit C (bitsOfNat C.numInputs i) := by
  unfold expandTable; simp [List.getD_eq_getElem?_getD, hi]

/-- The Papadimitriou–Yannakakis / Galperin–Wigderson succinct language operator `Succinct(L)`:
`w ∈ SuccinctLang L` iff `w` decodes to a well-formed `SuccCircuit` `C` with `expandTable C ∈ L`. -/
def SuccinctLang (L : Lang) : Lang := fun w =>
  match decodeSuccCircuit w with
  | some C => C.wellFormedBool && L (expandTable C)
  | none => false

/-- On the canonical encoding of any well-formed `SuccCircuit` `C`, `SuccinctLang L` equals
`L (expandTable C)`. -/
@[simp] theorem succinctLang_encodeSuccCircuit (L : Lang) {C : SuccCircuit} (hC : C.WellFormed) :
    SuccinctLang L (encodeSuccCircuit C) = L (expandTable C) := by
  unfold SuccinctLang
  rw [decodeSuccCircuit_encodeSuccCircuit]; dsimp only
  rw [(SuccCircuit.wellFormedBool_iff C).mpr hC]; simp
/-! ## Section 3: Concrete 1-Tape Turing Machines (`PYNTM`) and Clocked Word Machines (`PYProg`) -/

/-- Three-symbol tape alphabet for concrete 1-tape Turing machines. -/
inductive TapeSym where
  -- Blank tape cell.
  | blank
  -- Binary `0` symbol.
  | b0
  -- Binary `1` symbol.
  | b1
  deriving DecidableEq, Repr

/-- Numeric index of a `TapeSym` (`0`, `1`, `2`). -/
def TapeSym.toNat : TapeSym → Nat
  | .blank => 0
  | .b0 => 1
  | .b1 => 2

/-- Convert a Boolean input bit to a tape symbol. -/
def TapeSym.ofBool (b : Bool) : TapeSym := if b then .b1 else .b0

/-- Tape head movement direction. -/
inductive TapeDir where
  -- Keep head stationary.
  | stay
  -- Move head one cell left (clamped at cell `0`).
  | left
  -- Move head one cell right.
  | right
  deriving DecidableEq, Repr

/-- Numeric index of a `TapeDir` (`0`, `1`, `2`). -/
def TapeDir.toNat : TapeDir → Nat
  | .stay => 0
  | .left => 1
  | .right => 2

/-- Concrete finite-table 1-tape nondeterministic Turing machine (`0` = start, `1` = accept). -/
structure PYNTM where
  -- Number of control states (`0` = start, `1` = accept).
  numStates : Nat
  -- Flat finite transition table of `(nextState, writeSym, dir)` entries.
  table : List (Nat × TapeSym × TapeDir)
  deriving DecidableEq, Repr

/-- Transition lookup for `M : PYNTM`, defaulting to a self-looping stay transition. -/
def PYNTM.trans (M : PYNTM) (q : Nat) (a : TapeSym) (b : Bool) : Nat × TapeSym × TapeDir :=
  let idx := q * 6 + a.toNat * 2 + if b then 1 else 0
  let entry := M.table.getD idx (q, a, .stay)
  (entry.1 % (M.numStates + 1), entry.2.1, entry.2.2)

/-- A `PYNTM` is deterministic when both binary choices select identical transitions everywhere. -/
def PYNTM.IsDet (M : PYNTM) : Prop :=
  ∀ q a, M.trans q a false = M.trans q a true

/-- Concrete configuration of a 1-tape `PYNTM` on a one-sided tape `0, 1, 2, ...`. -/
structure TMConfig where
  -- Current control state.
  state : Nat
  -- Current tape head position.
  head : Nat
  -- Total tape contents function.
  tape : Nat → TapeSym

/-- Initial configuration of a `PYNTM` on binary input word `x`. -/
def PYNTM.initConfig (x : Word) : TMConfig where
  state := 0
  head := 0
  tape := fun p => if h : p < x.length then TapeSym.ofBool x[p] else .blank

/-- Single transition step of `M : PYNTM` under nondeterministic choice bit `b`. -/
def PYNTM.step (M : PYNTM) (b : Bool) (cfg : TMConfig) : TMConfig :=
  let (q', a', d) := M.trans cfg.state (cfg.tape cfg.head) b
  let nextHead := match d with
    | .stay => cfg.head
    | .left => cfg.head - 1
    | .right => cfg.head + 1
  { state := q'
    head := nextHead
    tape := fun p => if p = cfg.head then a' else cfg.tape p }

/-- Run `M : PYNTM` for `T` steps from `cfg` using binary choice stream `choices`. -/
def PYNTM.runFrom (M : PYNTM) (choices : Nat → Bool) : Nat → TMConfig → TMConfig
  | 0, cfg => cfg
  | t + 1, cfg => M.step (choices t) (M.runFrom choices t cfg)

/-- Run `M : PYNTM` on input `x` for `T` steps using choice stream `choices`. -/
def PYNTM.run (M : PYNTM) (x : Word) (choices : Nat → Bool) (T : Nat) : TMConfig :=
  M.runFrom choices T (PYNTM.initConfig x)

/-- Head position after `t` steps from `initConfig x` never exceeds `t`. -/
theorem PYNTM.run_head_le (M : PYNTM) (x : Word) (choices : Nat → Bool) (t : Nat) :
    (M.run x choices t).head ≤ t := by
  induction t with
  | zero => exact Nat.le_refl 0
  | succ t ih =>
      unfold PYNTM.run PYNTM.runFrom PYNTM.step
      rw [show M.runFrom choices t (PYNTM.initConfig x) = M.run x choices t from rfl]
      dsimp only
      split <;> omega

/-- Nondeterministic acceptance of `M : PYNTM` on `x` within exact step horizon `T`. -/
def PYNTM.acceptsIn (M : PYNTM) (x : Word) (T : Nat) : Prop :=
  ∃ choices : Nat → Bool, (M.run x choices T).state = 1

/-- Deterministic acceptance of `M : PYNTM` on `x` within exact step horizon `T`. -/
def PYNTM.detAcceptsIn (M : PYNTM) (x : Word) (T : Nat) : Bool :=
  (M.run x (fun _ => false) T).state == 1

/-- For deterministic machines, `acceptsIn` and `detAcceptsIn` agree identically. -/
theorem PYNTM.acceptsIn_iff_detAcceptsIn {M : PYNTM} (hDet : M.IsDet) (x : Word) (T : Nat) :
    M.acceptsIn x T ↔ M.detAcceptsIn x T = true := by
  have hrun : ∀ (c₁ c₂ : Nat → Bool) (t : Nat), M.run x c₁ t = M.run x c₂ t := by
    intro c₁ c₂ t
    induction t with
    | zero => rfl
    | succ t ih =>
        unfold PYNTM.run PYNTM.runFrom PYNTM.step
        rw [show M.runFrom c₁ t (PYNTM.initConfig x) = M.run x c₁ t from rfl,
          show M.runFrom c₂ t (PYNTM.initConfig x) = M.run x c₂ t from rfl, ih]
        have htr :
            M.trans (M.run x c₂ t).state ((M.run x c₂ t).tape (M.run x c₂ t).head) (c₁ t) =
            M.trans (M.run x c₂ t).state ((M.run x c₂ t).tape (M.run x c₂ t).head) (c₂ t) := by
          cases c₁ t <;> cases c₂ t
          · rfl
          · exact hDet _ _
          · exact (hDet _ _).symm
          · rfl
        rw [htr]
  constructor
  · rintro ⟨c, hc⟩
    unfold PYNTM.detAcceptsIn; rw [← hrun c (fun _ => false) T, hc]; rfl
  · intro h; exact ⟨fun _ => false, by simpa [PYNTM.detAcceptsIn] using h⟩

/-- Exact 1-tape deterministic polynomial-time TM class `InP_TM`. -/
def InP_TM (L : Lang) : Prop :=
  ∃ (M : PYNTM) (c k : Nat), M.IsDet ∧
    ∀ x : Word, M.detAcceptsIn x (c * (x.length + 1) ^ k) = L x

/-- Exact 1-tape nondeterministic polynomial-time TM class `InNP_TM`. -/
def InNP_TM (L : Lang) : Prop :=
  ∃ (M : PYNTM) (c k : Nat),
    ∀ x : Word, L x = true ↔ M.acceptsIn x (c * (x.length + 1) ^ k)

/-- Exact 1-tape deterministic exponential-time TM class `InEXP_TM` (`2^{poly(n)} - 1` steps). -/
def InEXP_TM (L : Lang) : Prop :=
  ∃ (M : PYNTM) (c k : Nat), M.IsDet ∧
    ∀ x : Word, M.detAcceptsIn x (2 ^ (c * (x.length + 1) ^ k + 2) - 1) = L x

/-- Exact 1-tape nondeterministic exponential-time TM class `InNEXP_TM` (`2^{poly(n)} - 1` steps). -/
def InNEXP_TM (L : Lang) : Prop :=
  ∃ (M : PYNTM) (c k : Nat),
    ∀ x : Word, L x = true ↔ M.acceptsIn x (2 ^ (c * (x.length + 1) ^ k + 2) - 1)

/-! ### 3.1 Countable Clocked Basis & Step-Counted Machine Model (`PYProg`) -/

/-- Countable basis of primitive word operations with explicit bijective Gödel coding and
explicit step costs. Instantiated with empty-op `coreBasis` for pure core theorems and with
concrete polynomial-time verifiers/circuit-compilers in downstream completeness modules. -/
structure ClockedBasis where
  -- Countable syntax of primitive operations.
  Op : Type
  -- Bijective Gödel encoding of `Op` into `Nat`.
  encodeOp : Op → Nat
  -- Inverse decoder from `Nat` to `Option Op`.
  decodeOp : Nat → Option Op
  -- Round-trip law for `encodeOp` and `decodeOp`.
  decodeOp_encodeOp : ∀ op : Op, decodeOp (encodeOp op) = some op
  -- Concrete operational semantics of each primitive operation.
  execOp : Op → Word → Word
  -- Explicit step cost charged to `fuel` when invoking `op` on `w`.
  costOp : Op → Word → Nat

/-- Pure zero-operation basis (`Op = Empty`) for completely basis-free core theorems. -/
def coreBasis : ClockedBasis where
  Op := Empty
  encodeOp := Empty.elim
  decodeOp := fun _ => none
  decodeOp_encodeOp := fun op => Empty.elim op
  execOp := fun op => Empty.elim op
  costOp := fun op => Empty.elim op

/-- Step-bound expression for `univSim`, `capClock`, and `existsWord` inside `PYProg`. -/
inductive TimeSpec where
  -- Polynomial bound `c * (n + 1) ^ k`.
  | poly (c k : Nat)
  -- Exponential bound `2 ^ (c * (n + 1) ^ k + d)`.
  | exp (c k d : Nat)
  deriving DecidableEq, Repr

/-- Evaluate a `TimeSpec` at input length `n`. -/
def evalTimeSpec : TimeSpec → Nat → Nat
  | .poly c k, n => c * (n + 1) ^ k
  | .exp c k d, n => 2 ^ (c * (n + 1) ^ k + d)

/-- Bijective encoding of `TimeSpec` into `Nat`. -/
def encodeTimeSpec : TimeSpec → Nat
  | .poly c k => 2 * Nat.pair c k
  | .exp c k d => 2 * Nat.pair c (Nat.pair k d) + 1

/-- Inverse decoding of `Nat` to `TimeSpec`. -/
def decodeTimeSpec (n : Nat) : TimeSpec :=
  if n % 2 = 0 then
    let p := Nat.unpair (n / 2); .poly p.1 p.2
  else
    let p := Nat.unpair (n / 2); let q := Nat.unpair p.2; .exp p.1 q.1 q.2

/-- Round-trip law `decodeTimeSpec (encodeTimeSpec ts) = ts`. -/
@[simp] theorem decodeTimeSpec_encodeTimeSpec (ts : TimeSpec) :
    decodeTimeSpec (encodeTimeSpec ts) = ts := by
  cases ts with
  | poly c k =>
      simp only [encodeTimeSpec, decodeTimeSpec,
        show (2 * Nat.pair c k) % 2 = 0 by omega, ↓reduceIte,
        show (2 * Nat.pair c k) / 2 = Nat.pair c k by omega, Nat.unpair_pair]
  | exp c k d =>
      simp only [encodeTimeSpec, decodeTimeSpec,
        show (2 * Nat.pair c (Nat.pair k d) + 1) % 2 ≠ 0 by omega, ↓reduceIte,
        show (2 * Nat.pair c (Nat.pair k d) + 1) / 2 = Nat.pair c (Nat.pair k d) by omega,
        Nat.unpair_pair]

/-- Concrete finite-syntax, step-counted clocked word-machine language `PYProg B` over a
countable `ClockedBasis B`. -/
inductive PYProg (B : ClockedBasis) where
  -- Return the input word `x`.
  | idInput
  -- Return a fixed constant word `w`.
  | constW (w : Word)
  -- Pair outputs of two subprograms via `pairWord`.
  | pairW (p₁ p₂ : PYProg B)
  -- First component of `unpairWord` (or `[]`).
  | fstW (p : PYProg B)
  -- Second component of `unpairWord` (or `[]`).
  | sndW (p : PYProg B)
  -- Sequential composition: evaluate `p₂` on output of `p₁`.
  | seq (p₁ p₂ : PYProg B)
  -- Branch on the leading bit of `cond`.
  | ifHead (cond tProg fProg : PYProg B)
  -- Negate leading bit of subprogram output, returning `[!head]`.
  | notBit (p : PYProg B)
  -- Decode `SuccCircuit` `C` from `pCirc`, check well-formedness, and evaluate `C` on `pInp`.
  | evalCirc (pCirc pInp : PYProg B)
  -- Decode `SuccCircuit` `C` from `pCirc` and expand `expandTable C`.
  | expandCirc (pCirc : PYProg B)
  -- Decode `C`, `addr`, `mode` and return `encodeSuccCircuit (composeProjectionCircuit C addr mode)`.
  | composeProj (pCirc pAddr pMode : PYProg B)
  -- Return `unary C.numInputs` for decoded `C` (or `[]`).
  | circNumInputs (pCirc : PYProg B)
  -- Check whether `pCirc` decodes to a well-formed `SuccCircuit`.
  | checkCircWF (pCirc : PYProg B)
  -- Return `bitsOfNat (pW x).length k` for fixed index `k`.
  | bitsOfLen (pW : PYProg B) (k : Nat)
  -- Universal step-bounded simulation: decode program `e` from `parseUnary (pCode x)`, run it
  -- on `pArg x` for `evalTimeSpec ts (arg.length)` steps, returning `[true]` iff `some [true]`.
  | univSim (pCode pArg : PYProg B) (ts : TimeSpec)
  -- Exhaustive deterministic search over `w` with `|w| ≤ evalTimeSpec tsLen |x|`.
  | existsWord (tsLen tsSub : TimeSpec) (pBody : PYProg B)
  -- Clocked witness-length-capped wrapper for `NP`/`NEXP` verifiers (`pairWord x w`).
  | capClock (ts : TimeSpec) (pBody : PYProg B)
  -- Zak (1983) delayed-diagonalization verifier step (strictly fuel-charged).
  | zakStep
  -- Invoke a countable primitive operation from basis `B` (charging `B.costOp op w`).
  | opCall (op : B.Op) (pArg : PYProg B)

/-- Bijective Gödel encoding of `PYProg B` into `Nat`. -/
def encodePYProg (B : ClockedBasis) : PYProg B → Nat
  | .idInput => 0
  | .constW w => 19 * encodeWordNat w + 1
  | .pairW p₁ p₂ => 19 * Nat.pair (encodePYProg B p₁) (encodePYProg B p₂) + 2
  | .fstW p => 19 * encodePYProg B p + 3
  | .sndW p => 19 * encodePYProg B p + 4
  | .seq p₁ p₂ => 19 * Nat.pair (encodePYProg B p₁) (encodePYProg B p₂) + 5
  | .ifHead c t f =>
      19 * Nat.pair (encodePYProg B c) (Nat.pair (encodePYProg B t) (encodePYProg B f)) + 6
  | .notBit p => 19 * encodePYProg B p + 7
  | .evalCirc p₁ p₂ => 19 * Nat.pair (encodePYProg B p₁) (encodePYProg B p₂) + 8
  | .expandCirc p => 19 * encodePYProg B p + 9
  | .composeProj p₁ p₂ p₃ =>
      19 * Nat.pair (encodePYProg B p₁) (Nat.pair (encodePYProg B p₂) (encodePYProg B p₃)) + 10
  | .circNumInputs p => 19 * encodePYProg B p + 11
  | .checkCircWF p => 19 * encodePYProg B p + 12
  | .bitsOfLen p k => 19 * Nat.pair (encodePYProg B p) k + 13
  | .univSim p₁ p₂ ts =>
      19 * Nat.pair (encodePYProg B p₁) (Nat.pair (encodePYProg B p₂) (encodeTimeSpec ts)) + 14
  | .existsWord ts₁ ts₂ p =>
      19 * Nat.pair (encodeTimeSpec ts₁) (Nat.pair (encodeTimeSpec ts₂) (encodePYProg B p)) + 15
  | .capClock ts p => 19 * Nat.pair (encodeTimeSpec ts) (encodePYProg B p) + 16
  | .zakStep => 17
  | .opCall op p => 19 * Nat.pair (B.encodeOp op) (encodePYProg B p) + 18

/-- Inverse Gödel decoder from `Nat` to `PYProg B`. -/
def decodePYProg (B : ClockedBasis) (n : Nat) : PYProg B :=
  if hn : n = 0 then .idInput
  else
    let q := n / 19
    have hq : q < n := Nat.div_lt_self (Nat.pos_of_ne_zero hn) (by decide)
    match n % 19 with
    | 1 => .constW (decodeWordNat q)
    | 2 => have _ := Nat.lt_of_le_of_lt (Nat.unpair_left_le q) hq
           have _ := Nat.lt_of_le_of_lt (Nat.unpair_right_le q) hq
           .pairW (decodePYProg B (Nat.unpair q).1) (decodePYProg B (Nat.unpair q).2)
    | 3 => .fstW (decodePYProg B q)
    | 4 => .sndW (decodePYProg B q)
    | 5 => have _ := Nat.lt_of_le_of_lt (Nat.unpair_left_le q) hq
           have _ := Nat.lt_of_le_of_lt (Nat.unpair_right_le q) hq
           .seq (decodePYProg B (Nat.unpair q).1) (decodePYProg B (Nat.unpair q).2)
    | 6 => let bc := (Nat.unpair q).2
           have _ := Nat.lt_of_le_of_lt (Nat.unpair_left_le q) hq
           have hbc := Nat.lt_of_le_of_lt (Nat.unpair_right_le q) hq
           have _ := Nat.lt_of_le_of_lt (Nat.unpair_left_le bc) hbc
           have _ := Nat.lt_of_le_of_lt (Nat.unpair_right_le bc) hbc
           .ifHead (decodePYProg B (Nat.unpair q).1)
             (decodePYProg B (Nat.unpair bc).1) (decodePYProg B (Nat.unpair bc).2)
    | 7 => .notBit (decodePYProg B q)
    | 8 => have _ := Nat.lt_of_le_of_lt (Nat.unpair_left_le q) hq
           have _ := Nat.lt_of_le_of_lt (Nat.unpair_right_le q) hq
           .evalCirc (decodePYProg B (Nat.unpair q).1) (decodePYProg B (Nat.unpair q).2)
    | 9 => .expandCirc (decodePYProg B q)
    | 10 => let bc := (Nat.unpair q).2
            have _ := Nat.lt_of_le_of_lt (Nat.unpair_left_le q) hq
            have hbc := Nat.lt_of_le_of_lt (Nat.unpair_right_le q) hq
            have _ := Nat.lt_of_le_of_lt (Nat.unpair_left_le bc) hbc
            have _ := Nat.lt_of_le_of_lt (Nat.unpair_right_le bc) hbc
            .composeProj (decodePYProg B (Nat.unpair q).1)
              (decodePYProg B (Nat.unpair bc).1) (decodePYProg B (Nat.unpair bc).2)
    | 11 => .circNumInputs (decodePYProg B q)
    | 12 => .checkCircWF (decodePYProg B q)
    | 13 => have _ := Nat.lt_of_le_of_lt (Nat.unpair_left_le q) hq
            .bitsOfLen (decodePYProg B (Nat.unpair q).1) (Nat.unpair q).2
    | 14 => let bc := (Nat.unpair q).2
            have _ := Nat.lt_of_le_of_lt (Nat.unpair_left_le q) hq
            have hbc := Nat.lt_of_le_of_lt (Nat.unpair_right_le q) hq
            have _ := Nat.lt_of_le_of_lt (Nat.unpair_left_le bc) hbc
            .univSim (decodePYProg B (Nat.unpair q).1)
              (decodePYProg B (Nat.unpair bc).1) (decodeTimeSpec (Nat.unpair bc).2)
    | 15 =>
        let a := (Nat.unpair q).1; let bc := (Nat.unpair q).2
        let b := (Nat.unpair bc).1; let c := (Nat.unpair bc).2
        have hbc : bc < n := Nat.lt_of_le_of_lt (Nat.unpair_right_le q) hq
        have hc : c < n := Nat.lt_of_le_of_lt (Nat.unpair_right_le bc) hbc
        .existsWord (decodeTimeSpec a) (decodeTimeSpec b) (decodePYProg B c)
    | 16 =>
        let a := (Nat.unpair q).1; let b := (Nat.unpair q).2
        have hb : b < n := Nat.lt_of_le_of_lt (Nat.unpair_right_le q) hq
        .capClock (decodeTimeSpec a) (decodePYProg B b)
    | 17 => .zakStep
    | 18 =>
        let a := (Nat.unpair q).1; let b := (Nat.unpair q).2
        have hb : b < n := Nat.lt_of_le_of_lt (Nat.unpair_right_le q) hq
        match B.decodeOp a with
        | some op => .opCall op (decodePYProg B b)
        | none => .idInput
    | _ => .idInput
termination_by n

private theorem nat_mod_19 (q r : Nat) (hr : r < 19) : (19 * q + r) % 19 = r := by omega
private theorem nat_div_19 (q r : Nat) (hr : r < 19) : (19 * q + r) / 19 = q := by omega

/-- Bijective round-trip law: `decodePYProg B (encodePYProg B p) = p`. -/
@[simp] theorem decodePYProg_encodePYProg (B : ClockedBasis) (p : PYProg B) :
    decodePYProg B (encodePYProg B p) = p := by
  induction p with
  | idInput => simp [encodePYProg, decodePYProg]
  | zakStep => conv => lhs; unfold encodePYProg decodePYProg; simp
  | constW w => conv => lhs; unfold encodePYProg decodePYProg
                simp [nat_mod_19 _ 1 (by decide), nat_div_19 _ 1 (by decide)]
  | pairW _ _ ih₁ ih₂ => conv => lhs; unfold encodePYProg decodePYProg
                         simp [nat_mod_19 _ 2 (by decide), nat_div_19 _ 2 (by decide), ih₁, ih₂]
  | fstW _ ih => conv => lhs; unfold encodePYProg decodePYProg
                 simp [nat_mod_19 _ 3 (by decide), nat_div_19 _ 3 (by decide), ih]
  | sndW _ ih => conv => lhs; unfold encodePYProg decodePYProg
                 simp [nat_mod_19 _ 4 (by decide), nat_div_19 _ 4 (by decide), ih]
  | seq _ _ ih₁ ih₂ => conv => lhs; unfold encodePYProg decodePYProg
                       simp [nat_mod_19 _ 5 (by decide), nat_div_19 _ 5 (by decide), ih₁, ih₂]
  | ifHead _ _ _ ihc iht ihf =>
      conv => lhs; unfold encodePYProg decodePYProg
      simp [nat_mod_19 _ 6 (by decide), nat_div_19 _ 6 (by decide), ihc, iht, ihf]
  | notBit _ ih => conv => lhs; unfold encodePYProg decodePYProg
                   simp [nat_mod_19 _ 7 (by decide), nat_div_19 _ 7 (by decide), ih]
  | evalCirc _ _ ih₁ ih₂ => conv => lhs; unfold encodePYProg decodePYProg
                            simp [nat_mod_19 _ 8 (by decide), nat_div_19 _ 8 (by decide), ih₁, ih₂]
  | expandCirc _ ih => conv => lhs; unfold encodePYProg decodePYProg
                       simp [nat_mod_19 _ 9 (by decide), nat_div_19 _ 9 (by decide), ih]
  | composeProj _ _ _ ih₁ ih₂ ih₃ =>
      conv => lhs; unfold encodePYProg decodePYProg
      simp [nat_mod_19 _ 10 (by decide), nat_div_19 _ 10 (by decide), ih₁, ih₂, ih₃]
  | circNumInputs _ ih => conv => lhs; unfold encodePYProg decodePYProg
                          simp [nat_mod_19 _ 11 (by decide), nat_div_19 _ 11 (by decide), ih]
  | checkCircWF _ ih => conv => lhs; unfold encodePYProg decodePYProg
                        simp [nat_mod_19 _ 12 (by decide), nat_div_19 _ 12 (by decide), ih]
  | bitsOfLen _ _ ih => conv => lhs; unfold encodePYProg decodePYProg
                        simp [nat_mod_19 _ 13 (by decide), nat_div_19 _ 13 (by decide), ih]
  | univSim _ _ _ ih₁ ih₂ =>
      conv => lhs; unfold encodePYProg decodePYProg
      simp [nat_mod_19 _ 14 (by decide), nat_div_19 _ 14 (by decide), ih₁, ih₂]
  | existsWord _ _ _ ih => conv => lhs; unfold encodePYProg decodePYProg
                           simp [nat_mod_19 _ 15 (by decide), nat_div_19 _ 15 (by decide), ih]
  | capClock _ _ ih => conv => lhs; unfold encodePYProg decodePYProg
                       simp [nat_mod_19 _ 16 (by decide), nat_div_19 _ 16 (by decide), ih]
  | opCall _ _ ih =>
      conv => lhs; unfold encodePYProg decodePYProg
      simp [nat_mod_19 _ 18 (by decide), nat_div_19 _ 18 (by decide), B.decodeOp_encodeOp, ih]

/-- Zak (1983) exponentially separated tower of block boundaries `zakStart i`:
`zakStart 0 = 2`, and `zakStart (i + 1) = 2 ^ (4 * (zakStart i + 2) ^ (i + 2))`. -/
def zakStart : Nat → Nat
  | 0 => 2
  | i + 1 => 2 ^ (4 * (zakStart i + 2) ^ (i + 2))

/-- Step/witness bound `(r + 1) ^ (i + 1)` used inside Zak block `i` at length `r`. -/
def zakStepBound (i r : Nat) : Nat := (r + 1) ^ (i + 1)

/-- `zakStart i ≥ 2` for every block index `i`. -/
theorem zakStart_ge_two : ∀ i : Nat, 2 ≤ zakStart i
  | 0 => Nat.le_refl 2
  | i + 1 => by
      have hexp : 1 ≤ 4 * (zakStart i + 2) ^ (i + 2) := by
        have := Nat.one_le_pow (i + 2) (zakStart i + 2) (by omega); omega
      have hpow : 2 ^ 1 ≤ 2 ^ (4 * (zakStart i + 2) ^ (i + 2)) :=
        Nat.pow_le_pow_right (by omega) hexp
      simpa [zakStart] using hpow

/-- `zakStart` is strictly increasing: `zakStart i < zakStart (i + 1)`. -/
theorem zakStart_lt_succ (i : Nat) : zakStart i < zakStart (i + 1) := by
  have h1 : zakStart i + 2 ≤ 4 * (zakStart i + 2) ^ (i + 2) := by
    have hp : zakStart i + 2 ≤ (zakStart i + 2) ^ (i + 2) := by
      calc zakStart i + 2 = (zakStart i + 2) ^ 1 := (Nat.pow_one _).symm
        _ ≤ (zakStart i + 2) ^ (i + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have h2 : 4 * (zakStart i + 2) ^ (i + 2) < 2 ^ (4 * (zakStart i + 2) ^ (i + 2)) :=
    Nat.lt_two_pow_self
  change zakStart i < 2 ^ (4 * (zakStart i + 2) ^ (i + 2))
  omega

/-- Strict monotonicity of `zakStart`. -/
theorem zakStart_strictMono {i j : Nat} (h : i < j) : zakStart i < zakStart j := by
  induction h with
  | refl => exact zakStart_lt_succ i
  | step _ ih => exact Nat.lt_trans ih (zakStart_lt_succ _)

/-- `i < zakStart i` for every `i`. -/
theorem lt_zakStart : ∀ i : Nat, i < zakStart i
  | 0 => by decide
  | i + 1 => Nat.lt_of_le_of_lt (lt_zakStart i) (zakStart_lt_succ i)

/-- Find the unique Zak block `i` such that `zakStart i ≤ n < zakStart (i + 1)` (for `n ≥ 2`). -/
def zakBlockOf (n : Nat) : Nat :=
  let rec go (i fuel : Nat) : Nat :=
    match fuel with
    | 0 => i
    | fuel + 1 => if n < zakStart (i + 1) then i else go (i + 1) fuel
  go 0 n

private theorem zakBlockOf_go_spec (n : Nat) :
    ∀ (fuel i : Nat), zakStart i ≤ n → n < zakStart (i + fuel + 1) →
      zakStart (zakBlockOf.go n i fuel) ≤ n ∧ n < zakStart (zakBlockOf.go n i fuel + 1)
  | 0, i, hle, hlt => by simpa [zakBlockOf.go] using ⟨hle, hlt⟩
  | fuel + 1, i, hle, hlt => by
      unfold zakBlockOf.go
      by_cases h : n < zakStart (i + 1)
      · simp [h, hle]
      · simp only [h, ↓reduceIte]
        have hlt' : n < zakStart (i + 1 + fuel + 1) := by
          rwa [show i + 1 + fuel + 1 = i + (fuel + 1) + 1 by omega]
        exact zakBlockOf_go_spec n fuel (i + 1) (Nat.le_of_not_lt h) hlt'

/-- For `n ≥ 2`, `zakBlockOf n` satisfies `zakStart i ≤ n < zakStart (i + 1)`. -/
theorem zakBlockOf_spec {n : Nat} (hn : 2 ≤ n) :
    zakStart (zakBlockOf n) ≤ n ∧ n < zakStart (zakBlockOf n + 1) :=
  zakBlockOf_go_spec n n 0 hn (by simpa using Nat.lt_trans (Nat.lt_succ_self n) (lt_zakStart (n + 1)))

/-- Uniqueness of `zakBlockOf`: if `zakStart i ≤ n < zakStart (i + 1)`, then `zakBlockOf n = i`. -/
theorem zakBlockOf_eq {n i : Nat} (h1 : zakStart i ≤ n) (h2 : n < zakStart (i + 1)) :
    zakBlockOf n = i := by
  obtain ⟨ha, hb⟩ := zakBlockOf_spec (Nat.le_trans (zakStart_ge_two i) h1)
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · have : zakStart (zakBlockOf n + 1) ≤ zakStart i := by
      rcases Nat.eq_or_lt_of_le (show zakBlockOf n + 1 ≤ i from hlt) with heq | hlt'
      · rw [heq]
      · exact Nat.le_of_lt (zakStart_strictMono hlt')
    omega
  · have : zakStart (i + 1) ≤ zakStart (zakBlockOf n) := by
      rcases Nat.eq_or_lt_of_le (show i + 1 ≤ zakBlockOf n from hgt) with heq | hlt'
      · rw [heq]
      · exact Nat.le_of_lt (zakStart_strictMono hlt')
    omega

/-- Concrete strictly fuel-charged evaluator for `PYProg B`. -/
def evalPY (B : ClockedBasis) (p : PYProg B) (x : Word) : (fuel : Nat) → Option Word
  | 0 => none
  | fuel' + 1 =>
      match p with
      | .idInput => some x
      | .constW w => if w.length ≤ fuel' then some w else none
      | .pairW p₁ p₂ => do
          let w₁ ← evalPY B p₁ x fuel'
          let w₂ ← evalPY B p₂ x fuel'
          some (pairWord w₁ w₂)
      | .fstW p₁ => do
          let w ← evalPY B p₁ x fuel'
          some (match unpairWord w with | some (a, _) => a | none => [])
      | .sndW p₁ => do
          let w ← evalPY B p₁ x fuel'
          some (match unpairWord w with | some (_, b) => b | none => [])
      | .seq p₁ p₂ => do
          let w₁ ← evalPY B p₁ x fuel'
          evalPY B p₂ w₁ fuel'
      | .ifHead c t f => do
          let wc ← evalPY B c x fuel'
          if wc.getD 0 false then evalPY B t x fuel' else evalPY B f x fuel'
      | .notBit p₁ => do
          let w ← evalPY B p₁ x fuel'
          some [!(w.getD 0 false)]
      | .evalCirc pC pI => do
          let wC ← evalPY B pC x fuel'
          let wI ← evalPY B pI x fuel'
          match decodeSuccCircuit wC with
          | some C =>
              if C.size ≤ fuel' then
                some [C.wellFormedBool && evalSuccCircuit C wI]
              else none
          | none => some [false]
      | .expandCirc pC => do
          let wC ← evalPY B pC x fuel'
          match decodeSuccCircuit wC with
          | some C =>
              if 2 ^ C.numInputs * (C.size + 1) ≤ fuel' then some (expandTable C) else none
          | none => some []
      | .composeProj pC pA pM => do
          let wC ← evalPY B pC x fuel'
          let wA ← evalPY B pA x fuel'
          let wM ← evalPY B pM x fuel'
          match decodeSuccCircuit wC, decodeMultiSuccCircuit wA, decodeMultiSuccCircuit wM with
          | some C, some A, some M =>
              if C.size + A.size + M.size ≤ fuel' then
                if C.wellFormedBool && decide (A.numInputs = M.numInputs) then
                  some (encodeSuccCircuit (composeProjectionCircuit C A M))
                else some []
              else none
          | _, _, _ => some []
      | .circNumInputs pC => do
          let wC ← evalPY B pC x fuel'
          match decodeSuccCircuit wC with
          | some C => some (unary C.numInputs)
          | none => some []
      | .checkCircWF pC => do
          let wC ← evalPY B pC x fuel'
          if wC.length ≤ fuel' then
            match decodeSuccCircuit wC with
            | some C => some [C.wellFormedBool]
            | none => some [false]
          else none
      | .bitsOfLen pW k => do
          let wW ← evalPY B pW x fuel'
          if wW.length ≤ fuel' then some (bitsOfNat wW.length k) else none
      | .univSim pCode pArg ts => do
          let wCode ← evalPY B pCode x fuel'
          let wArg ← evalPY B pArg x fuel'
          let e := match parseUnary wCode with | some (k, _) => k | none => 0
          let t := evalTimeSpec ts wArg.length
          if ht : t ≤ fuel' then
            have _ : t < fuel' + 1 := Nat.lt_succ_of_le ht
            some [evalPY B (decodePYProg B e) wArg t == some [true]]
          else none
      | .existsWord tsLen tsSub pBody =>
          let L := evalTimeSpec tsLen x.length
          let subT := evalTimeSpec tsSub x.length
          if hbd : 2 ^ (L + 1) * (subT + 1) ≤ fuel' then
            have _ : subT < fuel' + 1 := by
              have h1 : 1 ≤ 2 ^ (L + 1) := Nat.one_le_two_pow
              have h2 : subT + 1 ≤ 2 ^ (L + 1) * (subT + 1) := Nat.le_mul_of_pos_left _ h1
              omega
            let found := (wordsUpTo L).any fun w =>
              evalPY B pBody (pairWord x w) subT == some [true]
            some [found]
          else none
      | .capClock ts pBody =>
          match unpairWord x with
          | some (inp, wit) =>
              let bound := evalTimeSpec ts inp.length
              if hbd : bound ≤ fuel' then
                have _ : bound < fuel' + 1 := Nat.lt_succ_of_le hbd
                if wit.length ≤ bound then
                  some [evalPY B pBody (pairWord inp wit) bound == some [true]]
                else some [false]
              else none
          | none => some [false]
      | .zakStep =>
          match unpairWord x with
          | some (inp, wit) =>
              let n := inp.length
              if n < 2 then some [false]
              else
                let i := zakBlockOf n
                let e := (Nat.unpair i).1
                if n + 1 = zakStart (i + 1) then
                  let m := zakStart i
                  let bound := zakStepBound i m
                  if hbd : 2 ^ (bound + 1) * (bound + 1) ≤ fuel' then
                    have _ : bound < fuel' + 1 := by
                      have h1 : 1 ≤ 2 ^ (bound + 1) := Nat.one_le_two_pow
                      have h2 : bound + 1 ≤ 2 ^ (bound + 1) * (bound + 1) :=
                        Nat.le_mul_of_pos_left _ h1
                      omega
                    let found := (wordsUpTo bound).any fun u =>
                      evalPY B (decodePYProg B e) (pairWord (List.replicate m false) u) bound ==
                        some [true]
                    some [!found]
                  else none
                else
                  let bound := zakStepBound i (n + 1)
                  if hbd : bound ≤ fuel' then
                    have _ : bound < fuel' + 1 := Nat.lt_succ_of_le hbd
                    if wit.length ≤ bound then
                      some [evalPY B (decodePYProg B e)
                        (pairWord (List.replicate (n + 1) false) wit) bound == some [true]]
                    else some [false]
                  else none
          | none => some [false]
      | .opCall op pArg => do
          let w ← evalPY B pArg x fuel'
          if B.costOp op w ≤ fuel' then some (B.execOp op w) else none
termination_by fuel => fuel

/-- Fuel monotonicity of `evalPY`: increasing fuel never alters a completed computation. -/
theorem evalPY_mono (B : ClockedBasis) :
    ∀ (fuel₁ fuel₂ : Nat) (p : PYProg B) (x out : Word),
      evalPY B p x fuel₁ = some out → fuel₁ ≤ fuel₂ → evalPY B p x fuel₂ = some out := by
  intro fuel₁
  induction fuel₁ with
  | zero => intro _ _ _ _ h _; unfold evalPY at h; cases h
  | succ f₁ ih =>
      intro fuel₂ p x out h hle
      cases fuel₂ with
      | zero => omega
      | succ f₂ =>
          have hle' : f₁ ≤ f₂ := by omega
          cases p with
          | idInput => unfold evalPY at h ⊢; exact h
          | constW w =>
              unfold evalPY at h ⊢; dsimp only at h ⊢
              by_cases hw : w.length ≤ f₁
              · have hw2 : w.length ≤ f₂ := by omega
                simp only [hw, hw2, ↓reduceIte] at h ⊢; exact h
              · simp only [hw, ↓reduceIte] at h; cases h
          | pairW p₁ p₂ =>
              unfold evalPY at h ⊢; dsimp only at h ⊢
              cases h1 : evalPY B p₁ x f₁ with
              | none => simp [h1] at h
              | some w₁ =>
                  cases h2 : evalPY B p₂ x f₁ with
                  | none => simp [h1, h2] at h
                  | some w₂ =>
                      simp only [h1, h2, Bind.bind, Option.bind] at h
                      rw [ih f₂ p₁ x w₁ h1 hle', ih f₂ p₂ x w₂ h2 hle']; exact h
          | fstW p₁ | sndW p₁ | notBit p₁ | circNumInputs p₁ =>
              unfold evalPY at h ⊢; dsimp only at h ⊢
              cases h1 : evalPY B p₁ x f₁ with
              | none => simp [h1] at h
              | some w =>
                  simp only [h1, Bind.bind, Option.bind] at h
                  rw [ih f₂ p₁ x w h1 hle']; exact h
          | seq p₁ p₂ =>
              unfold evalPY at h ⊢; dsimp only at h ⊢
              cases h1 : evalPY B p₁ x f₁ with
              | none => simp [h1] at h
              | some w₁ =>
                  simp only [h1, Bind.bind, Option.bind] at h
                  rw [ih f₂ p₁ x w₁ h1 hle']; exact ih f₂ p₂ w₁ out h hle'
          | ifHead c t f =>
              unfold evalPY at h ⊢; dsimp only at h ⊢
              cases hc : evalPY B c x f₁ with
              | none => simp [hc] at h
              | some wc =>
                  simp only [hc, Bind.bind, Option.bind] at h
                  rw [ih f₂ c x wc hc hle']; simp only [Bind.bind, Option.bind]
                  by_cases hb : wc.getD 0 false = true
                  · simp only [hb, ↓reduceIte] at h ⊢; exact ih f₂ t x out h hle'
                  · simp only [hb, ↓reduceIte] at h ⊢; exact ih f₂ f x out h hle'
          | evalCirc pC pI =>
              unfold evalPY at h ⊢; dsimp only at h ⊢
              cases h1 : evalPY B pC x f₁ with
              | none => simp [h1] at h
              | some wC =>
                  cases h2 : evalPY B pI x f₁ with
                  | none => simp [h1, h2] at h
                  | some wI =>
                      simp only [h1, h2, Bind.bind, Option.bind] at h
                      rw [ih f₂ pC x wC h1 hle', ih f₂ pI x wI h2 hle']
                      simp only [Bind.bind, Option.bind]
                      cases hd : decodeSuccCircuit wC with
                      | none => simpa [hd] using h
                      | some C =>
                          simp only [hd] at h ⊢
                          by_cases hs : C.size ≤ f₁
                          · simp only [hs, show C.size ≤ f₂ by omega, ↓reduceIte] at h ⊢; exact h
                          · simp only [hs, ↓reduceIte] at h; cases h
          | expandCirc pC =>
              unfold evalPY at h ⊢; dsimp only at h ⊢
              cases h1 : evalPY B pC x f₁ with
              | none => simp [h1] at h
              | some wC =>
                  simp only [h1, Bind.bind, Option.bind] at h
                  rw [ih f₂ pC x wC h1 hle']; simp only [Bind.bind, Option.bind]
                  cases hd : decodeSuccCircuit wC with
                  | none => simpa [hd] using h
                  | some C =>
                      simp only [hd] at h ⊢
                      by_cases hs : 2 ^ C.numInputs * (C.size + 1) ≤ f₁
                      · simp only [hs, show 2 ^ C.numInputs * (C.size + 1) ≤ f₂ by omega,
                          ↓reduceIte] at h ⊢; exact h
                      · simp only [hs, ↓reduceIte] at h; cases h
          | composeProj pC pA pM =>
              unfold evalPY at h ⊢; dsimp only at h ⊢
              cases h1 : evalPY B pC x f₁ with
              | none => simp [h1] at h
              | some wC =>
                  cases h2 : evalPY B pA x f₁ with
                  | none => simp [h1, h2] at h
                  | some wA =>
                      cases h3 : evalPY B pM x f₁ with
                      | none => simp [h1, h2, h3] at h
                      | some wM =>
                          simp only [h1, h2, h3, Bind.bind, Option.bind] at h
                          rw [ih f₂ pC x wC h1 hle', ih f₂ pA x wA h2 hle', ih f₂ pM x wM h3 hle']
                          simp only [Bind.bind, Option.bind]
                          cases hd1 : decodeSuccCircuit wC <;> cases hd2 : decodeMultiSuccCircuit wA <;>
                            cases hd3 : decodeMultiSuccCircuit wM <;> simp only [hd1, hd2, hd3] at h ⊢
                          all_goals try exact h
                          rename_i C A M
                          by_cases hs : C.size + A.size + M.size ≤ f₁
                          · simp only [hs, show C.size + A.size + M.size ≤ f₂ by omega,
                              ↓reduceIte] at h ⊢; exact h
                          · simp only [hs, ↓reduceIte] at h; cases h
          | checkCircWF pC =>
              unfold evalPY at h ⊢; dsimp only at h ⊢
              cases h1 : evalPY B pC x f₁ with
              | none => simp [h1] at h
              | some wC =>
                  simp only [h1, Bind.bind, Option.bind] at h
                  rw [ih f₂ pC x wC h1 hle']; simp only [Bind.bind, Option.bind]
                  by_cases hs : wC.length ≤ f₁
                  · simp only [hs, show wC.length ≤ f₂ by omega, ↓reduceIte] at h ⊢; exact h
                  · simp only [hs, ↓reduceIte] at h; cases h
          | bitsOfLen pW _ =>
              unfold evalPY at h ⊢; dsimp only at h ⊢
              cases h1 : evalPY B pW x f₁ with
              | none => simp [h1] at h
              | some wW =>
                  simp only [h1, Bind.bind, Option.bind] at h
                  rw [ih f₂ pW x wW h1 hle']; simp only [Bind.bind, Option.bind]
                  by_cases hs : wW.length ≤ f₁
                  · simp only [hs, show wW.length ≤ f₂ by omega, ↓reduceIte] at h ⊢; exact h
                  · simp only [hs, ↓reduceIte] at h; cases h
          | univSim pCode pArg ts =>
              unfold evalPY at h ⊢; dsimp only at h ⊢
              cases h1 : evalPY B pCode x f₁ with
              | none => simp [h1] at h
              | some wCode =>
                  cases h2 : evalPY B pArg x f₁ with
                  | none => simp [h1, h2] at h
                  | some wArg =>
                      simp only [h1, h2, Bind.bind, Option.bind] at h
                      rw [ih f₂ pCode x wCode h1 hle', ih f₂ pArg x wArg h2 hle']
                      simp only [Bind.bind, Option.bind]
                      by_cases hs : evalTimeSpec ts wArg.length ≤ f₁
                      · simp only [hs, show evalTimeSpec ts wArg.length ≤ f₂ by omega,
                          ↓reduceDIte] at h ⊢; exact h
                      · simp only [hs, ↓reduceDIte] at h; cases h
          | existsWord tsLen tsSub _ =>
              unfold evalPY at h ⊢; dsimp only at h ⊢
              by_cases hs :
                  2 ^ (evalTimeSpec tsLen x.length + 1) * (evalTimeSpec tsSub x.length + 1) ≤ f₁
              · simp only [hs, show 2 ^ (evalTimeSpec tsLen x.length + 1) *
                  (evalTimeSpec tsSub x.length + 1) ≤ f₂ by omega, ↓reduceDIte] at h ⊢; exact h
              · simp only [hs, ↓reduceDIte] at h; cases h
          | capClock ts _ =>
              unfold evalPY at h ⊢; dsimp only at h ⊢
              cases hu : unpairWord x with
              | none => simpa [hu] using h
              | some pr =>
                  simp only [hu] at h ⊢
                  by_cases hs : evalTimeSpec ts pr.1.length ≤ f₁
                  · simp only [hs, show evalTimeSpec ts pr.1.length ≤ f₂ by omega,
                      ↓reduceDIte] at h ⊢; exact h
                  · simp only [hs, ↓reduceDIte] at h; cases h
          | zakStep =>
              unfold evalPY at h ⊢; dsimp only at h ⊢
              cases hu : unpairWord x with
              | none => simpa [hu] using h
              | some pr =>
                  simp only [hu] at h ⊢
                  by_cases hlt : pr.1.length < 2
                  · simp only [hlt, ↓reduceIte] at h ⊢; exact h
                  · simp only [hlt, ↓reduceIte] at h ⊢
                    by_cases hend : pr.1.length + 1 = zakStart (zakBlockOf pr.1.length + 1)
                    · simp only [hend, ↓reduceIte] at h ⊢
                      set bd := zakStepBound (zakBlockOf pr.1.length) (zakStart (zakBlockOf pr.1.length))
                      by_cases hs : 2 ^ (bd + 1) * (bd + 1) ≤ f₁
                      · simp only [hs, show 2 ^ (bd + 1) * (bd + 1) ≤ f₂ by omega,
                          ↓reduceDIte] at h ⊢; exact h
                      · simp only [hs, ↓reduceDIte] at h; cases h
                    · simp only [hend, ↓reduceIte] at h ⊢
                      set bd := zakStepBound (zakBlockOf pr.1.length) (pr.1.length + 1)
                      by_cases hs : bd ≤ f₁
                      · simp only [hs, show bd ≤ f₂ by omega, ↓reduceDIte] at h ⊢; exact h
                      · simp only [hs, ↓reduceDIte] at h; cases h
          | opCall op pArg =>
              unfold evalPY at h ⊢; dsimp only at h ⊢
              cases h1 : evalPY B pArg x f₁ with
              | none => simp [h1] at h
              | some w =>
                  simp only [h1, Bind.bind, Option.bind] at h
                  rw [ih f₂ pArg x w h1 hle']; simp only [Bind.bind, Option.bind]
                  by_cases hs : B.costOp op w ≤ f₁
                  · simp only [hs, show B.costOp op w ≤ f₂ by omega, ↓reduceIte] at h ⊢; exact h
                  · simp only [hs, ↓reduceIte] at h; cases h


/-! ### 3.2 Clocked Complexity Classes (`InP`, `InNP`, `InEXP`, `InNEXP`, `PolyManyOneRed`) -/

/-- Concrete clocked deterministic time class `DTIME(T)` on `PYProg B`. -/
def InDTIME (B : ClockedBasis) (T : Nat → Nat) (L : Lang) : Prop :=
  ∃ p : PYProg B, ∀ x : Word, evalPY B p x (T x.length) = some [L x]

/-- Concrete clocked nondeterministic time class `NTIME(T)` on `PYProg B`. -/
def InNTIME (B : ClockedBasis) (T : Nat → Nat) (L : Lang) : Prop :=
  ∃ p : PYProg B, ∀ x : Word,
    L x = true ↔ ∃ w : Word, w.length ≤ T x.length ∧
      evalPY B p (pairWord x w) (T x.length) = some [true]

/-- Concrete clocked polynomial time `P = ⋃_{c, k} DTIME(c * (n + 1)^k)`. -/
def InP (B : ClockedBasis) (L : Lang) : Prop :=
  ∃ c k : Nat, InDTIME B (fun n => c * (n + 1) ^ k) L

/-- Concrete clocked nondeterministic polynomial time `NP = ⋃_{c, k} NTIME(c * (n + 1)^k)`. -/
def InNP (B : ClockedBasis) (L : Lang) : Prop :=
  ∃ c k : Nat, InNTIME B (fun n => c * (n + 1) ^ k) L

/-- Concrete clocked deterministic exponential time `EXP = ⋃_{c, k} DTIME(2^{c * (n + 1)^k})`. -/
def InEXP (B : ClockedBasis) (L : Lang) : Prop :=
  ∃ c k : Nat, InDTIME B (fun n => 2 ^ (c * (n + 1) ^ k)) L

/-- Concrete clocked nondeterministic exponential time `NEXP = ⋃_{c, k} NTIME(2^{c * (n + 1)^k})`. -/
def InNEXP (B : ClockedBasis) (L : Lang) : Prop :=
  ∃ c k : Nat, InNTIME B (fun n => 2 ^ (c * (n + 1) ^ k)) L

/-- Concrete polynomial-time computable word function on `PYProg B`. -/
def IsPolyTimeFn (B : ClockedBasis) (f : Word → Word) : Prop :=
  ∃ (p : PYProg B) (c k : Nat),
    (∀ x : Word, evalPY B p x (c * (x.length + 1) ^ k) = some (f x)) ∧
    (∀ x : Word, (f x).length ≤ c * (x.length + 1) ^ k)

/-- Concrete polynomial-time many-one reducibility `A ≤_m^p B` on `PYProg B`. -/
def PolyManyOneRed (B : ClockedBasis) (A L : Lang) : Prop :=
  ∃ f : Word → Word, IsPolyTimeFn B f ∧ ∀ x : Word, A x = L (f x)

/-- Monotonicity of `InDTIME` under pointwise larger time bounds. -/
theorem inDTIME_mono {B : ClockedBasis} {T₁ T₂ : Nat → Nat} {L : Lang}
    (h : InDTIME B T₁ L) (hle : ∀ n, T₁ n ≤ T₂ n) : InDTIME B T₂ L := by
  rcases h with ⟨p, hp⟩
  exact ⟨p, fun x => evalPY_mono B _ _ p x [L x] (hp x) (hle x.length)⟩

/-- Every polynomial `c * (n + 1)^k` is dominated by `2 ^ ((c + k + 1) * (n + 1))`. -/
theorem poly_le_two_pow (c k n : Nat) :
    c * (n + 1) ^ k ≤ 2 ^ ((c + k + 1) * (n + 1)) := by
  have hc : c ≤ 2 ^ c := Nat.le_of_lt Nat.lt_two_pow_self
  have hn : n + 1 ≤ 2 ^ (n + 1) := Nat.le_of_lt Nat.lt_two_pow_self
  have hpow : (n + 1) ^ k ≤ 2 ^ (k * (n + 1)) := by
    calc (n + 1) ^ k ≤ (2 ^ (n + 1)) ^ k := Nat.pow_le_pow_left hn k
      _ = 2 ^ ((n + 1) * k) := (Nat.pow_mul 2 (n + 1) k).symm
      _ = 2 ^ (k * (n + 1)) := by rw [Nat.mul_comm]
  calc c * (n + 1) ^ k ≤ 2 ^ c * 2 ^ (k * (n + 1)) := Nat.mul_le_mul hc hpow
    _ = 2 ^ (c + k * (n + 1)) := (Nat.pow_add 2 c _).symm
    _ ≤ 2 ^ ((c + k + 1) * (n + 1)) := Nat.pow_le_pow_right (by omega) (by nlinarith)

/-- `InP B ⊆ InNP B`. -/
theorem inP_subset_inNP {B : ClockedBasis} {L : Lang} (h : InP B L) : InNP B L := by
  rcases h with ⟨c, k, p, hp⟩
  refine ⟨c + 3, k, .seq (.fstW .idInput) p, fun x => ?_⟩
  have hle : c * (x.length + 1) ^ k + 3 ≤ (c + 3) * (x.length + 1) ^ k := by
    have := Nat.one_le_pow k (x.length + 1) (Nat.succ_pos _); nlinarith
  have hev (w : Word) :
      evalPY B (.seq (.fstW .idInput) p) (pairWord x w) ((c + 3) * (x.length + 1) ^ k) =
        some [L x] := by
    apply evalPY_mono B (c * (x.length + 1) ^ k + 3) _ _ _ _ _ hle
    have hstep : evalPY B (.seq (.fstW .idInput) p) (pairWord x w) (c * (x.length + 1) ^ k + 3) =
        evalPY B p x (c * (x.length + 1) ^ k + 2) := by
      simp [evalPY, unpairWord_pairWord]
    rw [hstep]
    exact evalPY_mono B _ (c * (x.length + 1) ^ k + 2) p x [L x] (hp x) (by dsimp only; omega)
  constructor
  · intro hLx; exact ⟨[], Nat.zero_le _, by rw [hev [], hLx]⟩
  · rintro ⟨w, _, hw⟩; rw [hev w] at hw; injection hw with hl; injection hl

/-- `InP B ⊆ InEXP B`. -/
theorem inP_subset_inEXP {B : ClockedBasis} {L : Lang} (h : InP B L) : InEXP B L := by
  rcases h with ⟨c, k, hdt⟩
  exact ⟨c + k + 1, 1, inDTIME_mono hdt fun n => by simpa [Nat.pow_one] using poly_le_two_pow c k n⟩

/-- `InEXP B ⊆ InNEXP B`. -/
theorem inEXP_subset_inNEXP {B : ClockedBasis} {L : Lang} (h : InEXP B L) : InNEXP B L := by
  rcases h with ⟨c, k, p, hp⟩
  refine ⟨c + 3, k, .seq (.fstW .idInput) p, fun x => ?_⟩
  have hle : 2 ^ (c * (x.length + 1) ^ k) + 3 ≤ 2 ^ ((c + 3) * (x.length + 1) ^ k) := by
    have hpow := Nat.one_le_pow k (x.length + 1) (Nat.succ_pos _)
    have hexp : c * (x.length + 1) ^ k + 3 ≤ (c + 3) * (x.length + 1) ^ k := by nlinarith
    have h1 : 2 ^ (c * (x.length + 1) ^ k) * 8 ≤ 2 ^ ((c + 3) * (x.length + 1) ^ k) := by
      calc 2 ^ (c * (x.length + 1) ^ k) * 8 = 2 ^ (c * (x.length + 1) ^ k + 3) := by rw [Nat.pow_add]
        _ ≤ 2 ^ ((c + 3) * (x.length + 1) ^ k) := Nat.pow_le_pow_right (by omega) hexp
    have hpos : 1 ≤ 2 ^ (c * (x.length + 1) ^ k) := Nat.one_le_two_pow
    omega
  have hev (w : Word) :
      evalPY B (.seq (.fstW .idInput) p) (pairWord x w)
        (2 ^ ((c + 3) * (x.length + 1) ^ k)) = some [L x] := by
    apply evalPY_mono B (2 ^ (c * (x.length + 1) ^ k) + 3) _ _ _ _ _ hle
    have hstep : evalPY B (.seq (.fstW .idInput) p) (pairWord x w)
        (2 ^ (c * (x.length + 1) ^ k) + 3) =
        evalPY B p x (2 ^ (c * (x.length + 1) ^ k) + 2) := by
      simp [evalPY, unpairWord_pairWord]
    rw [hstep]
    exact evalPY_mono B _ (2 ^ (c * (x.length + 1) ^ k) + 2) p x [L x] (hp x) (by dsimp only; omega)
  constructor
  · intro hLx; exact ⟨[], Nat.zero_le _, by rw [hev [], hLx]⟩
  · rintro ⟨w, _, hw⟩; rw [hev w] at hw; injection hw with hl; injection hl

/-- `InNP B ⊆ InEXP B`: deterministically enumerating all witnesses via `existsWord`. -/
theorem inNP_subset_inEXP {B : ClockedBasis} {L : Lang} (h : InNP B L) : InEXP B L := by
  rcases h with ⟨c, k, p, hp⟩
  refine ⟨3 * c + k + 4, k + 1, .existsWord (.poly c k) (.poly c k) p, fun x => ?_⟩
  set N := x.length + 1
  set bound := c * N ^ k
  have hN : 1 ≤ N := Nat.succ_pos _
  have hcost : 2 ^ (bound + 1) * (bound + 1) + 1 ≤ 2 ^ ((3 * c + k + 4) * N ^ (k + 1)) := by
    have hmul : 2 ^ (bound + 1) * (bound + 1) ≤ 2 ^ (2 * bound + 2) := by
      calc 2 ^ (bound + 1) * (bound + 1)
          ≤ 2 ^ (bound + 1) * 2 ^ (bound + 1) :=
            Nat.mul_le_mul_left _ (Nat.le_of_lt Nat.lt_two_pow_self)
        _ = 2 ^ (2 * bound + 2) := by rw [← Nat.pow_add]; ring_nf
    have hexp : 2 * bound + 3 ≤ (3 * c + k + 4) * N ^ (k + 1) := by
      have hNkp : N ^ k ≤ N ^ (k + 1) := Nat.pow_le_pow_right hN (Nat.le_succ k)
      have h1 : 1 ≤ N ^ (k + 1) := Nat.one_le_pow (k + 1) N hN
      dsimp only [bound]; nlinarith
    have hstep : 2 ^ (2 * bound + 2) + 1 ≤ 2 ^ (2 * bound + 3) := by
      have hpos : 1 ≤ 2 ^ (2 * bound + 2) := Nat.one_le_two_pow
      have hpow : 2 ^ (2 * bound + 3) = 2 ^ (2 * bound + 2) * 2 := Nat.pow_succ 2 (2 * bound + 2)
      omega
    exact Nat.le_trans (Nat.add_le_add_right hmul 1)
      (Nat.le_trans hstep (Nat.pow_le_pow_right (by omega) hexp))
  have hpos : 1 ≤ 2 ^ ((3 * c + k + 4) * N ^ (k + 1)) := Nat.one_le_two_pow
  obtain ⟨f', hpow_eq⟩ : ∃ f', 2 ^ ((3 * c + k + 4) * N ^ (k + 1)) = f' + 1 :=
    ⟨2 ^ ((3 * c + k + 4) * N ^ (k + 1)) - 1, by omega⟩
  have hf' : 2 ^ (bound + 1) * (bound + 1) ≤ f' := by omega
  change evalPY B (.existsWord (.poly c k) (.poly c k) p) x (2 ^ ((3 * c + k + 4) * N ^ (k + 1))) =
    some [L x]
  rw [hpow_eq]
  simp only [evalPY, evalTimeSpec, show x.length + 1 = N from rfl,
    show c * N ^ k = bound from rfl, hf', ↓reduceDIte, Option.some.injEq, List.cons.injEq,
    and_true]
  apply Bool.eq_iff_iff.mpr
  rw [List.any_eq_true, hp x]
  constructor
  · rintro ⟨w, hmem, hbeq⟩
    exact ⟨w, (mem_wordsUpTo_iff bound w).mp hmem, by simpa using hbeq⟩
  · rintro ⟨w, hlen, hev⟩
    exact ⟨w, (mem_wordsUpTo_iff bound w).mpr hlen, by simpa [bound, N] using hev⟩

/-- Reflexivity of `PolyManyOneRed`. -/
theorem polyManyOneRed_refl (B : ClockedBasis) (L : Lang) : PolyManyOneRed B L L := by
  refine ⟨id, ⟨.idInput, 1, 1, fun x => ?_, fun x => by simp⟩, fun _ => rfl⟩
  cases h : 1 * (x.length + 1) ^ 1 with
  | zero => simp at h
  | succ _ => simp [evalPY]

/-- Auxiliary polynomial-composition dominance lemma. -/
theorem poly_compose_bound (cf kf cg kg n : Nat) {m : Nat} (hm : m ≤ cf * (n + 1) ^ kf) :
    cg * (m + 1) ^ kg ≤ ((cf + 1) * (cg + 1) * (cf + 1) ^ kg + cf + cg + 4) *
      (n + 1) ^ (kf * kg + kf + kg + 1) := by
  set N := n + 1
  have hN : 1 ≤ N := Nat.succ_pos _
  have h1 : m + 1 ≤ (cf + 1) * N ^ kf := by
    have := Nat.one_le_pow kf N hN; nlinarith
  have h2 : (m + 1) ^ kg ≤ (cf + 1) ^ kg * N ^ (kf * kg) := by
    calc (m + 1) ^ kg ≤ ((cf + 1) * N ^ kf) ^ kg := Nat.pow_le_pow_left h1 kg
      _ = (cf + 1) ^ kg * (N ^ kf) ^ kg := Nat.mul_pow _ _ _
      _ = (cf + 1) ^ kg * N ^ (kf * kg) := by rw [← Nat.pow_mul]
  have h3 : N ^ (kf * kg) ≤ N ^ (kf * kg + kf + kg + 1) := Nat.pow_le_pow_right hN (by omega)
  have h4 : cg * (cf + 1) ^ kg ≤ (cf + 1) * (cg + 1) * (cf + 1) ^ kg + cf + cg + 4 := by
    have hcg : cg ≤ (cf + 1) * (cg + 1) := by nlinarith
    have := Nat.mul_le_mul_right ((cf + 1) ^ kg) hcg
    omega
  calc cg * (m + 1) ^ kg ≤ cg * ((cf + 1) ^ kg * N ^ (kf * kg)) := Nat.mul_le_mul_left cg h2
    _ = cg * (cf + 1) ^ kg * N ^ (kf * kg) := by ring
    _ ≤ cg * (cf + 1) ^ kg * N ^ (kf * kg + kf + kg + 1) := Nat.mul_le_mul_left _ h3
    _ ≤ _ := Nat.mul_le_mul_right _ h4

/-- Transitivity of `PolyManyOneRed`. -/
theorem polyManyOneRed_trans {B : ClockedBasis} {A M L : Lang}
    (h₁ : PolyManyOneRed B A M) (h₂ : PolyManyOneRed B M L) : PolyManyOneRed B A L := by
  rcases h₁ with ⟨f, ⟨pf, cf, kf, hpf, hlenf⟩, hAM⟩
  rcases h₂ with ⟨g, ⟨pg, cg, kg, hpg, hleng⟩, hML⟩
  set C0 := (cf + 1) * (cg + 1) * (cf + 1) ^ kg + cf + cg + 6
  set K0 := kf * kg + kf + kg + 1
  refine ⟨fun x => g (f x), ⟨.seq pf pg, C0, K0, fun x => ?_, fun x => ?_⟩,
    fun x => (hAM x).trans (hML (f x))⟩
  · set N := x.length + 1
    have hN : 1 ≤ N := Nat.succ_pos _
    have hN1 : 1 ≤ N ^ K0 := Nat.one_le_pow K0 N hN
    have hNk : N ^ kf ≤ N ^ K0 := Nat.pow_le_pow_right hN (by omega)
    have hcomp : cg * ((f x).length + 1) ^ kg ≤
        ((cf + 1) * (cg + 1) * (cf + 1) ^ kg + cf + cg + 4) * N ^ K0 :=
      poly_compose_bound cf kf cg kg x.length (hlenf x)
    have hf_le : cf * N ^ kf + 1 ≤ C0 * N ^ K0 := by
      have h1 : cf * N ^ kf ≤ cf * N ^ K0 := Nat.mul_le_mul_left cf hNk
      have h2 : cf + 1 ≤ C0 := by dsimp only [C0]; omega
      nlinarith
    have hg_le : cg * ((f x).length + 1) ^ kg + 1 ≤ C0 * N ^ K0 := by
      have : ((cf + 1) * (cg + 1) * (cf + 1) ^ kg + cf + cg + 4) * N ^ K0 + 1 ≤ C0 * N ^ K0 := by
        have hstep : (cf + 1) * (cg + 1) * (cf + 1) ^ kg + cf + cg + 4 + 1 ≤ C0 := by
          dsimp only [C0]; omega
        have := Nat.mul_le_mul_right (N ^ K0) hstep
        nlinarith
      omega
    have hpos : 1 ≤ C0 * N ^ K0 := by
      have : 1 ≤ C0 := by dsimp only [C0]; omega
      nlinarith
    obtain ⟨f', htot⟩ : ∃ f', C0 * N ^ K0 = f' + 1 := ⟨C0 * N ^ K0 - 1, by omega⟩
    change evalPY B (.seq pf pg) x (C0 * N ^ K0) = some (g (f x))
    rw [htot]
    simp only [evalPY, Bind.bind, Option.bind]
    have hpf' : evalPY B pf x f' = some (f x) :=
      evalPY_mono B _ f' pf x (f x) (hpf x) (by dsimp only [N] at hf_le htot; omega)
    rw [hpf']
    exact evalPY_mono B _ f' pg (f x) (g (f x)) (hpg (f x)) (by omega)
  · have hcomp : cg * ((f x).length + 1) ^ kg ≤
        ((cf + 1) * (cg + 1) * (cf + 1) ^ kg + cf + cg + 4) * (x.length + 1) ^ K0 :=
      poly_compose_bound cf kf cg kg x.length (hlenf x)
    have h2 : ((cf + 1) * (cg + 1) * (cf + 1) ^ kg + cf + cg + 4) * (x.length + 1) ^ K0 ≤
        C0 * (x.length + 1) ^ K0 := Nat.mul_le_mul_right _ (by dsimp only [C0]; omega)
    exact Nat.le_trans (hleng (f x)) (Nat.le_trans hcomp h2)

/-- `InP B` is closed downward under `PolyManyOneRed B`. -/
theorem inP_closed_polyManyOneRed {B : ClockedBasis} {A L : Lang}
    (hR : PolyManyOneRed B A L) (hL : InP B L) : InP B A := by
  rcases hR with ⟨f, ⟨pf, cf, kf, hpf, hlenf⟩, hAL⟩
  rcases hL with ⟨cb, kb, pb, hpb⟩
  set C0 := (cf + 1) * (cb + 1) * (cf + 1) ^ kb + cf + cb + 6
  set K0 := kf * kb + kf + kb + 1
  refine ⟨C0, K0, .seq pf pb, fun x => ?_⟩
  set N := x.length + 1
  have hN : 1 ≤ N := Nat.succ_pos _
  have hN1 : 1 ≤ N ^ K0 := Nat.one_le_pow K0 N hN
  have hNk : N ^ kf ≤ N ^ K0 := Nat.pow_le_pow_right hN (by omega)
  have hcomp : cb * ((f x).length + 1) ^ kb ≤
      ((cf + 1) * (cb + 1) * (cf + 1) ^ kb + cf + cb + 4) * N ^ K0 :=
    poly_compose_bound cf kf cb kb x.length (hlenf x)
  have hf_le : cf * N ^ kf + 1 ≤ C0 * N ^ K0 := by
    have h1 : cf * N ^ kf ≤ cf * N ^ K0 := Nat.mul_le_mul_left cf hNk
    have h2 : cf + 1 ≤ C0 := by dsimp only [C0]; omega
    nlinarith
  have hb_le : cb * ((f x).length + 1) ^ kb + 1 ≤ C0 * N ^ K0 := by
    have : ((cf + 1) * (cb + 1) * (cf + 1) ^ kb + cf + cb + 4) * N ^ K0 + 1 ≤ C0 * N ^ K0 := by
      have hstep : (cf + 1) * (cb + 1) * (cf + 1) ^ kb + cf + cb + 4 + 1 ≤ C0 := by
        dsimp only [C0]; omega
      have := Nat.mul_le_mul_right (N ^ K0) hstep
      nlinarith
    omega
  have hpos : 1 ≤ C0 * N ^ K0 := by
    have : 1 ≤ C0 := by dsimp only [C0]; omega
    nlinarith
  obtain ⟨f', htot⟩ : ∃ f', C0 * N ^ K0 = f' + 1 := ⟨C0 * N ^ K0 - 1, by omega⟩
  change evalPY B (.seq pf pb) x (C0 * N ^ K0) = some [A x]
  rw [htot]
  simp only [evalPY, Bind.bind, Option.bind]
  have hpf' : evalPY B pf x f' = some (f x) :=
    evalPY_mono B _ f' pf x (f x) (hpf x) (by dsimp only [N] at hf_le htot; omega)
  rw [hpf', hAL x]
  exact evalPY_mono B _ f' pb (f x) [L (f x)] (hpb (f x)) (by dsimp only; omega)

/-- `InNP B` is closed downward under `PolyManyOneRed B` (using `capClock` to prevent
oversized-witness false positives). -/
theorem inNP_closed_polyManyOneRed {B : ClockedBasis} {A L : Lang}
    (hR : PolyManyOneRed B A L) (hL : InNP B L) : InNP B A := by
  rcases hR with ⟨f, ⟨pf, cf, kf, hpf, hlenf⟩, hAL⟩
  rcases hL with ⟨cb, kb, pb, hpb⟩
  set C0 := (cf + 1) * (cb + 1) * (cf + 1) ^ kb + cf + cb + 10
  set K0 := kf * kb + kf + kb + 1
  let pA : PYProg B :=
    .seq (.pairW (.seq (.fstW .idInput) pf) (.sndW .idInput)) (.capClock (.poly cb kb) pb)
  refine ⟨C0, K0, pA, fun x => ?_⟩
  set N := x.length + 1
  have hN : 1 ≤ N := Nat.succ_pos _
  have hN1 : 1 ≤ N ^ K0 := Nat.one_le_pow K0 N hN
  have hNk : N ^ kf ≤ N ^ K0 := Nat.pow_le_pow_right hN (by omega)
  have hcomp : cb * ((f x).length + 1) ^ kb ≤
      ((cf + 1) * (cb + 1) * (cf + 1) ^ kb + cf + cb + 4) * N ^ K0 :=
    poly_compose_bound cf kf cb kb x.length (hlenf x)
  have hf_le : cf * N ^ kf + 5 ≤ C0 * N ^ K0 := by
    have h1 : cf * N ^ kf ≤ cf * N ^ K0 := Nat.mul_le_mul_left cf hNk
    have h2 : cf + 5 ≤ C0 := by dsimp only [C0]; omega
    nlinarith
  have hb_le : cb * ((f x).length + 1) ^ kb + 5 ≤ C0 * N ^ K0 := by
    have : ((cf + 1) * (cb + 1) * (cf + 1) ^ kb + cf + cb + 4) * N ^ K0 + 5 ≤ C0 * N ^ K0 := by
      have hstep : (cf + 1) * (cb + 1) * (cf + 1) ^ kb + cf + cb + 4 + 5 ≤ C0 := by
        dsimp only [C0]; omega
      have := Nat.mul_le_mul_right (N ^ K0) hstep
      nlinarith
    omega
  have heval (w : Word) :
      evalPY B pA (pairWord x w) (C0 * N ^ K0) =
        some [decide (w.length ≤ cb * ((f x).length + 1) ^ kb) &&
          (evalPY B pb (pairWord (f x) w) (cb * ((f x).length + 1) ^ kb) == some [true])] := by
    have hge5 : 5 ≤ C0 * N ^ K0 := by omega
    obtain ⟨f4, htot⟩ : ∃ f4, C0 * N ^ K0 = f4 + 5 := ⟨C0 * N ^ K0 - 5, by omega⟩
    rw [htot]
    simp only [pA, evalPY, Bind.bind, Option.bind, unpairWord_pairWord, evalTimeSpec]
    have hpf' : evalPY B pf x (f4 + 2) = some (f x) :=
      evalPY_mono B _ (f4 + 2) pf x (f x) (hpf x) (by dsimp only [N] at hf_le htot; omega)
    rw [hpf']
    simp only [Bind.bind, Option.bind, evalPY, unpairWord_pairWord, evalTimeSpec]
    have hbd : cb * ((f x).length + 1) ^ kb ≤ f4 + 3 := by omega
    simp only [hbd, ↓reduceDIte]
    by_cases hw : w.length ≤ cb * ((f x).length + 1) ^ kb
    · simp [hw]
    · simp [hw]
  rw [hAL x, hpb (f x)]
  constructor
  · rintro ⟨w, hwl, hwv⟩
    dsimp only at hwl
    refine ⟨w, by dsimp only [N] at hb_le ⊢; omega, ?_⟩
    rw [heval w]; simp [hwl, hwv]
  · rintro ⟨w, _, hwv⟩
    rw [heval w] at hwv
    simp only [Option.some.injEq, List.cons.injEq, and_true, Bool.and_eq_true,
      decide_eq_true_eq, beq_iff_eq] at hwv
    exact ⟨w, hwv.1, hwv.2⟩

/-! ## Section 4: Succinct Blowup Upper Bounds & Papadimitriou–Yannakakis Projection Transfer Lemma -/

/-- **Succinct Blowup Upper Bound for `P` (`py86_succinct_p_in_exp`):**
For every `L ∈ InP B`, `SuccinctLang L ∈ InEXP B`. -/
theorem py86_succinct_p_in_exp {B : ClockedBasis} {L : Lang} (hL : InP B L) :
    InEXP B (SuccinctLang L) := by
  rcases hL with ⟨c, k, p, hp⟩
  let prog : PYProg B :=
    .ifHead (.checkCircWF .idInput) (.seq (.expandCirc .idInput) p) (.constW [false])
  refine ⟨(c + 2) * (k + 2) + 8, 2, prog, fun w => ?_⟩
  set N := w.length + 1
  set E := ((c + 2) * (k + 2) + 8) * N ^ 2
  have hN : 1 ≤ N := Nat.succ_pos _
  have hN2 : 1 ≤ N ^ 2 := Nat.one_le_pow 2 N hN
  have hE_ge : 8 ≤ E := by
    have : 8 ≤ (c + 2) * (k + 2) + 8 := by omega
    dsimp only [E]; nlinarith
  have h2E_ge : 16 ≤ 2 ^ E := by
    calc 16 = 2 ^ 4 := by decide
      _ ≤ 2 ^ E := Nat.pow_le_pow_right (by omega) (by omega)
  obtain ⟨f4, htot⟩ : ∃ f4, 2 ^ E = f4 + 4 := ⟨2 ^ E - 4, by omega⟩
  have hf4_w : w.length ≤ f4 + 2 := by
    have hlt : N < 2 ^ N := Nat.lt_two_pow_self
    have hNE : N + 2 ≤ E := by
      have h1 : N ≤ N ^ 2 := by nlinarith
      have h2 : 8 ≤ (c + 2) * (k + 2) + 8 := by omega
      dsimp only [E]; nlinarith
    have h1 : 2 ^ (N + 2) ≤ 2 ^ E := Nat.pow_le_pow_right (by omega) hNE
    have h2 : 4 * N ≤ 2 ^ (N + 2) := by
      have : 2 ^ (N + 2) = 2 ^ N * 4 := by rw [Nat.pow_add]
      omega
    omega
  change evalPY B prog w (2 ^ E) = some [SuccinctLang L w]
  rw [htot]
  simp only [prog, evalPY, Bind.bind, Option.bind, hf4_w, ↓reduceIte]
  cases hd : decodeSuccCircuit w with
  | none =>
      simp only [SuccinctLang, hd, List.getD_cons_zero, Bool.false_eq_true, ↓reduceIte,
        evalPY, List.length_singleton, show 1 ≤ f4 + 2 by omega]
  | some C =>
      cases hwf : C.wellFormedBool with
      | false =>
          simp only [SuccinctLang, hd, hwf, Bool.false_and, List.getD_cons_zero,
            Bool.false_eq_true, ↓reduceIte, evalPY, List.length_singleton,
            show 1 ≤ f4 + 2 by omega]
      | true =>
          simp only [SuccinctLang, hd, hwf, Bool.true_and, List.getD_cons_zero, ↓reduceIte,
            evalPY, Bind.bind, Option.bind, hd]
          obtain ⟨hni, hsz⟩ := decodeSuccCircuit_bounds hd
          have hexp_le : 2 ^ C.numInputs * (C.size + 1) ≤ f4 + 1 := by
            have h1 : 2 ^ C.numInputs ≤ 2 ^ N := Nat.pow_le_pow_right (by omega) (by omega)
            have h2 : C.size + 1 ≤ 2 ^ N :=
              Nat.le_trans (by omega) (Nat.le_of_lt (@Nat.lt_two_pow_self N))
            have h3 : 2 ^ C.numInputs * (C.size + 1) ≤ 2 ^ (2 * N) := by
              calc 2 ^ C.numInputs * (C.size + 1) ≤ 2 ^ N * 2 ^ N := Nat.mul_le_mul h1 h2
                _ = 2 ^ (2 * N) := by rw [← Nat.pow_add]; ring_nf
            have h4 : 2 * N + 2 ≤ E := by
              have : N ≤ N ^ 2 := by nlinarith
              have h2 : 8 ≤ (c + 2) * (k + 2) + 8 := by omega
              dsimp only [E]; nlinarith
            have h5 : 4 * 2 ^ (2 * N) ≤ 2 ^ E := by
              calc 4 * 2 ^ (2 * N) = 2 ^ (2 * N + 2) := by
                    rw [Nat.pow_add, show 2 ^ 2 = 4 by decide, Nat.mul_comm]
                _ ≤ 2 ^ E := Nat.pow_le_pow_right (by omega) h4
            have := @Nat.one_le_two_pow (2 * N)
            omega
          simp only [hexp_le, ↓reduceIte, Bind.bind, Option.bind]
          have hrun_le : c * ((expandTable C).length + 1) ^ k ≤ f4 + 2 := by
            rw [expandTable_length]
            have hbase : 2 ^ C.numInputs + 1 ≤ 2 ^ N := by
              have hle : 2 ^ C.numInputs ≤ 2 ^ w.length :=
                Nat.pow_le_pow_right (by omega) (by omega)
              have hpos : 1 ≤ 2 ^ w.length := Nat.one_le_two_pow
              have : 2 ^ N = 2 ^ w.length * 2 := Nat.pow_succ 2 w.length
              omega
            have hpk : (2 ^ C.numInputs + 1) ^ k ≤ 2 ^ (k * N) := by
              calc (2 ^ C.numInputs + 1) ^ k ≤ (2 ^ N) ^ k := Nat.pow_le_pow_left hbase k
                _ = 2 ^ (N * k) := (Nat.pow_mul 2 N k).symm
                _ = 2 ^ (k * N) := by rw [Nat.mul_comm]
            have hc2 : c ≤ 2 ^ c := Nat.le_of_lt Nat.lt_two_pow_self
            have hmul : c * (2 ^ C.numInputs + 1) ^ k ≤ 2 ^ (c + k * N) := by
              calc c * (2 ^ C.numInputs + 1) ^ k ≤ 2 ^ c * 2 ^ (k * N) := Nat.mul_le_mul hc2 hpk
                _ = 2 ^ (c + k * N) := (Nat.pow_add 2 c _).symm
            have hE' : c + k * N + 2 ≤ E := by
              have h1 : N ≤ N ^ 2 := by nlinarith
              have h2 : c + k + 2 ≤ (c + 2) * (k + 2) + 8 := by nlinarith
              have h3 : c + k * N + 2 ≤ (c + k + 2) * N := by nlinarith
              exact Nat.le_trans h3 (Nat.mul_le_mul h2 h1)
            have h5 : 4 * 2 ^ (c + k * N) ≤ 2 ^ E := by
              calc 4 * 2 ^ (c + k * N) = 2 ^ (c + k * N + 2) := by
                    rw [Nat.pow_add 2 (c + k * N) 2, show 2 ^ 2 = 4 by decide, Nat.mul_comm]
                _ ≤ 2 ^ E := Nat.pow_le_pow_right (by omega) hE'
            have := @Nat.one_le_two_pow (c + k * N)
            omega
          exact evalPY_mono B _ (f4 + 2) p (expandTable C) [L (expandTable C)]
            (hp (expandTable C)) (by dsimp only; exact hrun_le)

/-- **Succinct Blowup Upper Bound for `NP` (`py86_succinct_np_in_nexp`):**
For every `L ∈ InNP B`, `SuccinctLang L ∈ InNEXP B`. -/
theorem py86_succinct_np_in_nexp {B : ClockedBasis} {L : Lang} (hL : InNP B L) :
    InNEXP B (SuccinctLang L) := by
  rcases hL with ⟨c, k, p, hp⟩
  let prog : PYProg B :=
    .ifHead (.checkCircWF (.fstW .idInput))
      (.seq (.pairW (.expandCirc (.fstW .idInput)) (.sndW .idInput)) (.capClock (.poly c k) p))
      (.constW [false])
  refine ⟨(c + 2) * (k + 2) + 10, 2, prog, fun w => ?_⟩
  set N := w.length + 1
  set E := ((c + 2) * (k + 2) + 10) * N ^ 2
  have hN : 1 ≤ N := Nat.succ_pos _
  have hN2 : 1 ≤ N ^ 2 := Nat.one_le_pow 2 N hN
  have hE_ge : 10 ≤ E := by
    have : 10 ≤ (c + 2) * (k + 2) + 10 := by omega
    dsimp only [E]; nlinarith
  have h2E_ge : 32 ≤ 2 ^ E := by
    calc 32 = 2 ^ 5 := by decide
      _ ≤ 2 ^ E := Nat.pow_le_pow_right (by omega) (by omega)
  obtain ⟨f6, htot⟩ : ∃ f6, 2 ^ E = f6 + 6 := ⟨2 ^ E - 6, by omega⟩
  have hf6_w : w.length ≤ f6 + 4 := by
    have hlt : N < 2 ^ N := Nat.lt_two_pow_self
    have hNE : N + 3 ≤ E := by
      have h1 : N ≤ N ^ 2 := by nlinarith
      have h2 : 10 ≤ (c + 2) * (k + 2) + 10 := by omega
      dsimp only [E]; nlinarith
    have h1 : 2 ^ (N + 3) ≤ 2 ^ E := Nat.pow_le_pow_right (by omega) hNE
    have h2 : 8 * N ≤ 2 ^ (N + 3) := by
      have : 2 ^ (N + 3) = 2 ^ N * 8 := by rw [Nat.pow_add]
      omega
    omega
  cases hd : decodeSuccCircuit w with
  | none =>
      simp only [SuccinctLang, hd, Bool.false_eq_true, false_iff, not_exists, not_and]
      intro u _
      change ¬ evalPY B prog (pairWord w u) (2 ^ E) = some [true]
      rw [htot]
      simp only [prog, evalPY, Bind.bind, Option.bind, unpairWord_pairWord, hf6_w, ↓reduceIte, hd,
        List.getD_cons_zero, Bool.false_eq_true, List.length_singleton,
        show 1 ≤ f6 + 4 by omega]
      decide
  | some C =>
      cases hwf : C.wellFormedBool with
      | false =>
          simp only [SuccinctLang, hd, hwf, Bool.false_and, Bool.false_eq_true, false_iff,
            not_exists, not_and]
          intro u _
          change ¬ evalPY B prog (pairWord w u) (2 ^ E) = some [true]
          rw [htot]
          simp only [prog, evalPY, Bind.bind, Option.bind, unpairWord_pairWord, hf6_w, ↓reduceIte, hd,
            hwf, List.getD_cons_zero, Bool.false_eq_true, List.length_singleton,
            show 1 ≤ f6 + 4 by omega]
          decide
      | true =>
          obtain ⟨hni, hsz⟩ := decodeSuccCircuit_bounds hd
          have hexp_le : 2 ^ C.numInputs * (C.size + 1) ≤ f6 + 2 := by
            have h1 : 2 ^ C.numInputs ≤ 2 ^ N := Nat.pow_le_pow_right (by omega) (by omega)
            have h2 : C.size + 1 ≤ 2 ^ N :=
              Nat.le_trans (by omega) (Nat.le_of_lt (@Nat.lt_two_pow_self N))
            have h3 : 2 ^ C.numInputs * (C.size + 1) ≤ 2 ^ (2 * N) := by
              calc 2 ^ C.numInputs * (C.size + 1) ≤ 2 ^ N * 2 ^ N := Nat.mul_le_mul h1 h2
                _ = 2 ^ (2 * N) := by rw [← Nat.pow_add]; ring_nf
            have h4 : 2 * N + 3 ≤ E := by
              have : N ≤ N ^ 2 := by nlinarith
              have h2 : 10 ≤ (c + 2) * (k + 2) + 10 := by omega
              dsimp only [E]; nlinarith
            have h5 : 8 * 2 ^ (2 * N) ≤ 2 ^ E := by
              calc 8 * 2 ^ (2 * N) = 2 ^ (2 * N + 3) := by
                    rw [Nat.pow_add 2 (2 * N) 3, show 2 ^ 3 = 8 by decide, Nat.mul_comm]
                _ ≤ 2 ^ E := Nat.pow_le_pow_right (by omega) h4
            have := @Nat.one_le_two_pow (2 * N)
            omega
          have hrun_le : c * ((expandTable C).length + 1) ^ k ≤ f6 + 3 := by
            rw [expandTable_length]
            have hbase : 2 ^ C.numInputs + 1 ≤ 2 ^ N := by
              have hle : 2 ^ C.numInputs ≤ 2 ^ w.length :=
                Nat.pow_le_pow_right (by omega) (by omega)
              have hpos : 1 ≤ 2 ^ w.length := Nat.one_le_two_pow
              have : 2 ^ N = 2 ^ w.length * 2 := Nat.pow_succ 2 w.length
              omega
            have hpk : (2 ^ C.numInputs + 1) ^ k ≤ 2 ^ (k * N) := by
              calc (2 ^ C.numInputs + 1) ^ k ≤ (2 ^ N) ^ k := Nat.pow_le_pow_left hbase k
                _ = 2 ^ (N * k) := (Nat.pow_mul 2 N k).symm
                _ = 2 ^ (k * N) := by rw [Nat.mul_comm]
            have hc2 : c ≤ 2 ^ c := Nat.le_of_lt Nat.lt_two_pow_self
            have hmul : c * (2 ^ C.numInputs + 1) ^ k ≤ 2 ^ (c + k * N) := by
              calc c * (2 ^ C.numInputs + 1) ^ k ≤ 2 ^ c * 2 ^ (k * N) := Nat.mul_le_mul hc2 hpk
                _ = 2 ^ (c + k * N) := (Nat.pow_add 2 c _).symm
            have hE' : c + k * N + 3 ≤ E := by
              have h1 : N ≤ N ^ 2 := by nlinarith
              have h2 : c + k + 3 ≤ (c + 2) * (k + 2) + 10 := by nlinarith
              have h3 : c + k * N + 3 ≤ (c + k + 3) * N := by nlinarith
              exact Nat.le_trans h3 (Nat.mul_le_mul h2 h1)
            have h5 : 8 * 2 ^ (c + k * N) ≤ 2 ^ E := by
              calc 8 * 2 ^ (c + k * N) = 2 ^ (c + k * N + 3) := by
                    rw [Nat.pow_add 2 (c + k * N) 3, show 2 ^ 3 = 8 by decide, Nat.mul_comm]
                _ ≤ 2 ^ E := Nat.pow_le_pow_right (by omega) hE'
            have := @Nat.one_le_two_pow (c + k * N)
            omega
          have hev (u : Word) :
              evalPY B prog (pairWord w u) (2 ^ E) =
                some [decide (u.length ≤ c * ((expandTable C).length + 1) ^ k) &&
                  (evalPY B p (pairWord (expandTable C) u)
                    (c * ((expandTable C).length + 1) ^ k) == some [true])] := by
            rw [htot]
            simp only [prog, evalPY, Bind.bind, Option.bind, unpairWord_pairWord, hf6_w, ↓reduceIte,
              hd, hwf, List.getD_cons_zero, hexp_le, evalTimeSpec, hrun_le, ↓reduceDIte]
            by_cases hu : u.length ≤ c * ((expandTable C).length + 1) ^ k
            · simp only [hu, ↓reduceIte, decide_true, Bool.true_and]
            · simp only [hu, ↓reduceIte, decide_false, Bool.false_and]
          simp only [SuccinctLang, hd, hwf, Bool.true_and, hp (expandTable C)]
          constructor
          · rintro ⟨u, hul, huv⟩
            refine ⟨u, by dsimp only [E, N] at htot hrun_le ⊢; omega, ?_⟩
            rw [hev u]
            simp only [Option.some.injEq, List.cons.injEq, and_true, Bool.and_eq_true,
              decide_eq_true_eq, beq_iff_eq]
            exact ⟨hul, huv⟩
          · rintro ⟨u, _, huv⟩
            rw [hev u] at huv
            simp only [Option.some.injEq, List.cons.injEq, and_true, Bool.and_eq_true,
              decide_eq_true_eq, beq_iff_eq] at huv
            exact ⟨u, huv.1, huv.2⟩

/-- Apply projection circuits `(addr, mode)` to a `2^n`-bit string `x`, yielding the
`2 ^ addr.numInputs`-bit projected string. -/
def projEval (addr mode : MultiSuccCircuit) (x : Word) : Word :=
  (List.range (2 ^ addr.numInputs)).map fun j =>
    let bits := bitsOfNat addr.numInputs j
    let mBits := evalMulti mode bits
    let target := natOfBits (evalMulti addr bits)
    projBit (mBits.getD 0 false) (mBits.getD 1 false) (x.getD target false)

/-- Expanding `composeProjectionCircuit C addr mode` produces `projEval addr mode (expandTable C)`. -/
theorem expandTable_composeProjectionCircuit {C : SuccCircuit} {addr mode : MultiSuccCircuit}
    (hC : C.WellFormed) (ha : addr.WellFormed) (hm : mode.WellFormed)
    (hOut : addr.outWires.length = C.numInputs) :
    expandTable (composeProjectionCircuit C addr mode) =
      projEval addr mode (expandTable C) := by
  unfold projEval
  conv => lhs; unfold expandTable
  have hni : (composeProjectionCircuit C addr mode).numInputs = addr.numInputs := rfl
  rw [hni]
  apply List.map_congr_left
  intro j _
  rw [evalSuccCircuit_composeProjectionCircuit hC ha hm (bitsOfNat addr.numInputs j)]
  set aBits := evalMulti addr (bitsOfNat addr.numInputs j)
  have haLen : aBits.length = C.numInputs := by simpa [aBits, evalMulti_length] using hOut
  have hlt : natOfBits aBits < 2 ^ C.numInputs := by rw [← haLen]; exact natOfBits_lt_pow aBits
  dsimp only
  rw [expandTable_getD C hlt, show bitsOfNat C.numInputs (natOfBits aBits) = aBits by
    rw [← haLen]; exact bitsOfNat_natOfBits aBits]

/-- Uniform projection / `DLOGTIME`-address reduction `IsProjectionRed B A L`. -/
structure IsProjectionRed (B : ClockedBasis) (A L : Lang) where
  -- Address-circuit generator for input bit-width `n`.
  addrOf : Nat → MultiSuccCircuit
  -- 2-bit mode-circuit generator for input bit-width `n`.
  modeOf : Nat → MultiSuccCircuit
  -- Well-formedness of every generated address circuit.
  addr_wf : ∀ n, (addrOf n).WellFormed
  -- Well-formedness of every generated mode circuit.
  mode_wf : ∀ n, (modeOf n).WellFormed
  -- Matching input arities `m(n)`.
  in_eq : ∀ n, (addrOf n).numInputs = (modeOf n).numInputs
  -- Address circuit outputs exactly `n` bits.
  addr_out : ∀ n, (addrOf n).outWires.length = n
  -- Polynomial-time computability of `unary n ↦ encodeMultiSuccCircuit (addrOf n)`.
  addr_poly : IsPolyTimeFn B (fun w =>
    match parseUnary w with | some (n, []) => encodeMultiSuccCircuit (addrOf n) | _ => [])
  -- Polynomial-time computability of `unary n ↦ encodeMultiSuccCircuit (modeOf n)`.
  mode_poly : IsPolyTimeFn B (fun w =>
    match parseUnary w with | some (n, []) => encodeMultiSuccCircuit (modeOf n) | _ => [])
  -- Polynomial size bound on `(addrOf n).size + (modeOf n).size`.
  size_bound : ∃ c k : Nat, ∀ n, (addrOf n).size + (modeOf n).size ≤ c * (n + 1) ^ k
  -- Polynomial bound on `m(n) = (addrOf n).numInputs`.
  arity_bound : ∃ c k : Nat, ∀ n, (addrOf n).numInputs ≤ c * (n + 1) ^ k
  -- Exact language preservation on all `2^n`-bit strings.
  correct : ∀ (n : Nat) (x : Word), x.length = 2 ^ n →
    A x = L (projEval (addrOf n) (modeOf n) x)

/-- **Papadimitriou–Yannakakis (1986) Projection Transfer Lemma
(`py86_projection_red_lifts_to_succinct`):**
Every uniform projection reduction `IsProjectionRed B A L` lifts directly to a polynomial-time
many-one reduction `PolyManyOneRed B (SuccinctLang A) (SuccinctLang L)` via circuit composition,
without ever expanding the `2^n`-bit table. -/
theorem py86_projection_red_lifts_to_succinct {B : ClockedBasis} {A L : Lang}
    (R : IsProjectionRed B A L) :
    PolyManyOneRed B (SuccinctLang A) (SuccinctLang L) := by
  rcases R.addr_poly with ⟨pA, cA, kA, hpA, _⟩
  rcases R.mode_poly with ⟨pM, cM, kM, hpM, _⟩
  rcases R.size_bound with ⟨cS, kS, hS⟩
  rcases R.arity_bound with ⟨cI, kI, hI⟩
  let f : Word → Word := fun w =>
    match decodeSuccCircuit w with
    | some C =>
        if C.wellFormedBool then
          encodeSuccCircuit
            (composeProjectionCircuit C (R.addrOf C.numInputs) (R.modeOf C.numInputs))
        else []
    | none => []
  let pf : PYProg B :=
    .ifHead (.checkCircWF .idInput)
      (.composeProj .idInput (.seq (.circNumInputs .idInput) pA) (.seq (.circNumInputs .idInput) pM))
      (.constW [])
  set K0 := max (max kA kM) (max kS kI) + 2
  set C0 := (2 * cI + 2 * cS + 40) * (cS + 20) + cA + cM + cS + 20
  refine ⟨f, ⟨pf, C0, 2 * K0, fun w => ?_, fun w => ?_⟩, fun w => ?_⟩
  · set N := w.length + 1
    have hN : 1 ≤ N := Nat.succ_pos _
    have hN2K : 1 ≤ N ^ (2 * K0) := Nat.one_le_pow (2 * K0) N hN
    have hN_le : N ≤ N ^ (2 * K0) := by
      calc N = N ^ 1 := (Nat.pow_one N).symm
        _ ≤ N ^ (2 * K0) := Nat.pow_le_pow_right hN (by dsimp only [K0]; omega)
    have hC0_ge : 20 * N ^ (2 * K0) ≤ C0 * N ^ (2 * K0) :=
      Nat.mul_le_mul_right _ (by dsimp only [C0]; omega)
    obtain ⟨f5, htot⟩ : ∃ f5, C0 * N ^ (2 * K0) = f5 + 5 := ⟨C0 * N ^ (2 * K0) - 5, by omega⟩
    have hwf_len : w.length ≤ f5 + 3 := by omega
    change evalPY B pf w (C0 * N ^ (2 * K0)) = some (f w)
    rw [htot]
    simp only [pf, f, evalPY, Bind.bind, Option.bind, hwf_len, ↓reduceIte]
    cases hd : decodeSuccCircuit w with
    | none =>
        simp only [List.getD_cons_zero, Bool.false_eq_true, ↓reduceIte, evalPY,
          List.length_nil, Nat.zero_le]
    | some C =>
        cases hwf : C.wellFormedBool with
        | false =>
            simp only [List.getD_cons_zero, Bool.false_eq_true, ↓reduceIte, evalPY,
              List.length_nil, Nat.zero_le, hwf]
        | true =>
            simp only [List.getD_cons_zero, ↓reduceIte, evalPY, Bind.bind, Option.bind, hd]
            obtain ⟨hni, hsz⟩ := decodeSuccCircuit_bounds hd
            have hparse : parseUnary (unary C.numInputs) = some (C.numInputs, []) := by
              simpa using parseUnary_append C.numInputs []
            have hA_run : evalPY B pA (unary C.numInputs) (f5 + 2) =
                some (encodeMultiSuccCircuit (R.addrOf C.numInputs)) := by
              have h1 := hpA (unary C.numInputs)
              dsimp only at h1; rw [hparse] at h1
              have hlen_u : (unary C.numInputs).length + 1 ≤ N := by simp; omega
              have hpowA : ((unary C.numInputs).length + 1) ^ kA ≤ N ^ (2 * K0) :=
                Nat.le_trans (Nat.pow_le_pow_left hlen_u kA)
                  (Nat.pow_le_pow_right hN (by dsimp only [K0]; omega))
              have hleA : cA * ((unary C.numInputs).length + 1) ^ kA ≤ f5 + 2 := by
                have h2 : cA * ((unary C.numInputs).length + 1) ^ kA ≤ cA * N ^ (2 * K0) :=
                  Nat.mul_le_mul_left cA hpowA
                have h3 : (cA + 20) * N ^ (2 * K0) ≤ C0 * N ^ (2 * K0) :=
                  Nat.mul_le_mul_right _ (by dsimp only [C0]; omega)
                nlinarith
              exact evalPY_mono B _ (f5 + 2) pA _ _ h1 hleA
            have hM_run : evalPY B pM (unary C.numInputs) (f5 + 2) =
                some (encodeMultiSuccCircuit (R.modeOf C.numInputs)) := by
              have h1 := hpM (unary C.numInputs)
              dsimp only at h1; rw [hparse] at h1
              have hlen_u : (unary C.numInputs).length + 1 ≤ N := by simp; omega
              have hpowM : ((unary C.numInputs).length + 1) ^ kM ≤ N ^ (2 * K0) :=
                Nat.le_trans (Nat.pow_le_pow_left hlen_u kM)
                  (Nat.pow_le_pow_right hN (by dsimp only [K0]; omega))
              have hleM : cM * ((unary C.numInputs).length + 1) ^ kM ≤ f5 + 2 := by
                have h2 : cM * ((unary C.numInputs).length + 1) ^ kM ≤ cM * N ^ (2 * K0) :=
                  Nat.mul_le_mul_left cM hpowM
                have h3 : (cM + 20) * N ^ (2 * K0) ≤ C0 * N ^ (2 * K0) :=
                  Nat.mul_le_mul_right _ (by dsimp only [C0]; omega)
                nlinarith
              exact evalPY_mono B _ (f5 + 2) pM _ _ h1 hleM
            rw [hA_run, hM_run]
            simp only [Bind.bind, Option.bind, hd, decodeMultiSuccCircuit_encodeMultiSuccCircuit]
            have hsz_tot :
                C.size + (R.addrOf C.numInputs).size + (R.modeOf C.numInputs).size ≤ f5 + 3 := by
              have hs1 := hS C.numInputs
              have hCsz_le : C.size ≤ N ^ (2 * K0) := Nat.le_trans (by omega) hN_le
              have hpowS : (C.numInputs + 1) ^ kS ≤ N ^ (2 * K0) :=
                Nat.le_trans (Nat.pow_le_pow_left (by omega) kS)
                  (Nat.pow_le_pow_right hN (by dsimp only [K0]; omega))
              have h2 : cS * (C.numInputs + 1) ^ kS ≤ cS * N ^ (2 * K0) :=
                Nat.mul_le_mul_left cS hpowS
              have h3 : (cS + 20) * N ^ (2 * K0) ≤ C0 * N ^ (2 * K0) :=
                Nat.mul_le_mul_right _ (by dsimp only [C0]; omega)
              nlinarith
            simp only [hsz_tot, hwf, R.in_eq C.numInputs, ↓reduceIte, decide_true, Bool.and_true]
  · dsimp only [f]
    cases hd : decodeSuccCircuit w with
    | none => simp
    | some C =>
        cases hwf : C.wellFormedBool with
        | false => simp [hwf]
        | true =>
            simp only [hwf, ↓reduceIte]
            have hCwf : C.WellFormed := (SuccCircuit.wellFormedBool_iff C).mp hwf
            set C' := composeProjectionCircuit C (R.addrOf C.numInputs) (R.modeOf C.numInputs)
            have hC'wf : C'.WellFormed :=
              composeProjectionCircuit_wellFormed hCwf (R.addr_wf _) (R.mode_wf _) (R.in_eq _)
            have hlen := encodeSuccCircuit_length_le hC'wf
            obtain ⟨hni, hsz⟩ := decodeSuccCircuit_bounds hd
            set N := w.length + 1
            have hN : 1 ≤ N := Nat.succ_pos _
            have hNK : 1 ≤ N ^ K0 := Nat.one_le_pow K0 N hN
            have hN_le : N ≤ N ^ K0 := by
              calc N = N ^ 1 := (Nat.pow_one N).symm
                _ ≤ N ^ K0 := Nat.pow_le_pow_right hN (by dsimp only [K0]; omega)
            have hCsz_le : C.size ≤ N ^ K0 := Nat.le_trans (by omega) hN_le
            have hS' : (R.addrOf C.numInputs).size + (R.modeOf C.numInputs).size ≤ cS * N ^ K0 :=
              Nat.le_trans (hS C.numInputs) (Nat.mul_le_mul_left cS
                (Nat.le_trans (Nat.pow_le_pow_left (by omega) kS)
                  (Nat.pow_le_pow_right hN (by dsimp only [K0]; omega))))
            have hI' : (R.addrOf C.numInputs).numInputs ≤ cI * N ^ K0 :=
              Nat.le_trans (hI C.numInputs) (Nat.mul_le_mul_left cI
                (Nat.le_trans (Nat.pow_le_pow_left (by omega) kI)
                  (Nat.pow_le_pow_right hN (by dsimp only [K0]; omega))))
            have hcs : C'.size = (R.addrOf C.numInputs).size + C.size + (R.modeOf C.numInputs).size + 10 :=
              composeProjectionCircuit_size C (R.addrOf C.numInputs) (R.modeOf C.numInputs)
            have hszC' : C'.size ≤ (cS + 12) * N ^ K0 := by nlinarith
            have hniC' : C'.numInputs ≤ cI * N ^ K0 := hI'
            have hfac1 : 2 * C'.numInputs + 2 * C'.size + 12 ≤ (2 * cI + 2 * cS + 40) * N ^ K0 := by
              nlinarith
            have hfac2 : C'.size + 1 ≤ (cS + 20) * N ^ K0 := by nlinarith
            have hmul : (encodeSuccCircuit C').length ≤
                ((2 * cI + 2 * cS + 40) * (cS + 20)) * (N ^ K0 * N ^ K0) := by
              calc (encodeSuccCircuit C').length
                  ≤ (2 * C'.numInputs + 2 * C'.size + 12) * (C'.size + 1) := hlen
                _ ≤ ((2 * cI + 2 * cS + 40) * N ^ K0) * ((cS + 20) * N ^ K0) :=
                    Nat.mul_le_mul hfac1 hfac2
                _ = ((2 * cI + 2 * cS + 40) * (cS + 20)) * (N ^ K0 * N ^ K0) := by ring
            have hpow2 : N ^ K0 * N ^ K0 = N ^ (2 * K0) := by rw [← Nat.pow_add, two_mul]
            rw [hpow2] at hmul
            have hleC0 : (2 * cI + 2 * cS + 40) * (cS + 20) ≤ C0 := by dsimp only [C0]; omega
            exact Nat.le_trans hmul (Nat.mul_le_mul_right _ hleC0)
  · dsimp only [f]
    have hnil : decodeSuccCircuit [] = none := rfl
    cases hd : decodeSuccCircuit w with
    | none => simp [SuccinctLang, hd, hnil]
    | some C =>
        cases hwf : C.wellFormedBool with
        | false => simp [SuccinctLang, hd, hwf, hnil]
        | true =>
            have hCwf : C.WellFormed := (SuccCircuit.wellFormedBool_iff C).mp hwf
            set C' := composeProjectionCircuit C (R.addrOf C.numInputs) (R.modeOf C.numInputs)
            have hC'wf : C'.WellFormed :=
              composeProjectionCircuit_wellFormed hCwf (R.addr_wf _) (R.mode_wf _) (R.in_eq _)
            simp only [SuccinctLang, hd, hwf, Bool.true_and, ↓reduceIte]
            rw [decodeSuccCircuit_encodeSuccCircuit]; dsimp only
            rw [(SuccCircuit.wellFormedBool_iff C').mpr hC'wf, Bool.true_and,
              expandTable_composeProjectionCircuit hCwf (R.addr_wf _) (R.mode_wf _) (R.addr_out _)]
            exact R.correct C.numInputs (expandTable C) (expandTable_length C)

/-! ## Section 5: Unconditional Deterministic & Nondeterministic Time Hierarchies -/

/-- Elementary quadratic-vs-exponential domination: `t ^ 2 ≤ 2 ^ t` for all `t ≥ 4`. -/
theorem sq_le_two_pow_of_ge_four : ∀ t : Nat, 4 ≤ t → t ^ 2 ≤ 2 ^ t
  | 0, h => by omega
  | 1, h => by omega
  | 2, h => by omega
  | 3, h => by omega
  | 4, _ => by decide
  | t + 5, _ => by
      have ih := sq_le_two_pow_of_ge_four (t + 4) (by omega)
      have hstep : (t + 5) ^ 2 ≤ 2 * (t + 4) ^ 2 := by nlinarith
      have hpow : 2 ^ (t + 5) = 2 ^ (t + 4) * 2 := Nat.pow_succ 2 (t + 4)
      linarith

/-- Explicit diagonal language separating `InEXP B` from `InP B`. -/
def diagExpLang (B : ClockedBasis) (x : Word) : Bool :=
  let e := match parseUnary x with | some (k, _) => k | none => 0
  !(evalPY B (decodePYProg B e) x (2 ^ (x.length + 2)) == some [true])

/-- **Unconditional Deterministic Time Hierarchy (`py86_dtime_hierarchy`):**
`P ⊊ EXP` for every `ClockedBasis B` (in particular for `coreBasis`). -/
theorem py86_dtime_hierarchy (B : ClockedBasis) :
    ∃ L : Lang, InEXP B L ∧ ¬ InP B L := by
  refine ⟨diagExpLang B, ?_, ?_⟩
  · refine ⟨4, 1, .notBit (.univSim .idInput .idInput (.exp 1 1 1)), fun x => ?_⟩
    set n := x.length
    have hpow_ge : 2 ^ (n + 2) + 3 ≤ 2 ^ (4 * (n + 1) ^ 1) := by
      have h1 : 2 ^ (n + 2) * 2 ≤ 2 ^ (4 * (n + 1) ^ 1) := by
        rw [← Nat.pow_succ]
        exact Nat.pow_le_pow_right (by omega) (by simp; omega)
      have hpos : 4 ≤ 2 ^ (n + 2) := by
        calc 4 = 2 ^ 2 := by decide
          _ ≤ 2 ^ (n + 2) := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    obtain ⟨f3, htot⟩ : ∃ f3, 2 ^ (4 * (n + 1) ^ 1) = f3 + 3 :=
      ⟨2 ^ (4 * (n + 1) ^ 1) - 3, by
        have := @Nat.one_le_two_pow (n + 2); omega⟩
    dsimp only
    rw [htot]
    simp only [evalPY, Bind.bind, Option.bind, evalTimeSpec, Nat.pow_one, Nat.one_mul,
      show x.length = n from rfl, show n + 1 + 1 = n + 2 by omega]
    have hbd : 2 ^ (n + 2) ≤ f3 + 1 := by omega
    simp only [hbd, ↓reduceDIte, List.getD_cons_zero]
    unfold diagExpLang; rfl
  · rintro ⟨c, k, p, hp⟩
    set e := encodePYProg B p
    set t := c + k + e + 4
    set n := 2 ^ (t + 1) - 1
    have ht1_ge : 4 ≤ t + 1 := by dsimp only [t]; omega
    have hsq : (t + 1) ^ 2 ≤ 2 ^ (t + 1) := sq_le_two_pow_of_ge_four (t + 1) ht1_ge
    have hn_succ : n + 1 = 2 ^ (t + 1) := by
      have := @Nat.one_le_two_pow (t + 1); dsimp only [n]; omega
    have he_lt : e + 1 ≤ n := by
      have h1 : t + 1 ≤ (t + 1) ^ 2 := by nlinarith
      dsimp only [t, n] at h1 hsq ⊢; omega
    let x : Word := unary e ++ List.replicate (n - (e + 1)) false
    have hx_len : x.length = n := by simp [x]; omega
    have hparse : parseUnary x = some (e, List.replicate (n - (e + 1)) false) :=
      parseUnary_append e _
    have hdom : c * (x.length + 1) ^ k ≤ 2 ^ (x.length + 2) := by
      rw [hx_len, hn_succ]
      have hc2 : c ≤ 2 ^ c := Nat.le_of_lt Nat.lt_two_pow_self
      have hmul : c * (2 ^ (t + 1)) ^ k ≤ 2 ^ (c + k * (t + 1)) := by
        calc c * (2 ^ (t + 1)) ^ k = c * 2 ^ ((t + 1) * k) := by rw [← Nat.pow_mul]
          _ = c * 2 ^ (k * (t + 1)) := by rw [Nat.mul_comm (t + 1) k]
          _ ≤ 2 ^ c * 2 ^ (k * (t + 1)) := Nat.mul_le_mul_right _ hc2
          _ = 2 ^ (c + k * (t + 1)) := (Nat.pow_add 2 c _).symm
      have hexp : c + k * (t + 1) ≤ n + 2 := by
        have h1 : c + k * (t + 1) ≤ (t + 1) ^ 2 := by dsimp only [t]; nlinarith
        omega
      exact Nat.le_trans hmul (Nat.pow_le_pow_right (by omega) hexp)
    have hev := evalPY_mono B _ (2 ^ (x.length + 2)) p x [diagExpLang B x] (hp x) hdom
    have hdiag : diagExpLang B x = !(evalPY B p x (2 ^ (x.length + 2)) == some [true]) := by
      unfold diagExpLang
      dsimp only
      rw [hparse, decodePYProg_encodePYProg]
    rw [hev] at hdiag
    cases hval : diagExpLang B x <;> simp [hval] at hdiag

/-- Computable Zak acceptance helper: does program `e` accept `0^r` with some witness
`|w| ≤ zakStepBound i r` in `zakStepBound i r` steps? -/
def zakAcceptsAt (B : ClockedBasis) (e i r : Nat) : Bool :=
  let bound := zakStepBound i r
  (wordsUpTo bound).any fun w =>
    evalPY B (decodePYProg B e) (pairWord (List.replicate r false) w) bound == some [true]

/-- Explicit Zak (1983) delayed-diagonalization language separating `InNEXP B` from `InNP B`. -/
def zakNExpLang (B : ClockedBasis) (x : Word) : Bool :=
  let n := x.length
  if n < 2 then false
  else
    let i := zakBlockOf n
    let e := (Nat.unpair i).1
    if n + 1 = zakStart (i + 1) then
      !(zakAcceptsAt B e i (zakStart i))
    else
      zakAcceptsAt B e i (n + 1)

/-- **Unconditional Nondeterministic Time Hierarchy (`py86_ntime_hierarchy`, Zak 1983):**
`NP ⊊ NEXP` for every `ClockedBasis B` (in particular for `coreBasis`). -/
theorem py86_ntime_hierarchy (B : ClockedBasis) :
    ∃ L : Lang, InNEXP B L ∧ ¬ InNP B L := by
  refine ⟨zakNExpLang B, ?_, ?_⟩
  · refine ⟨4, 2, .zakStep, fun x => ?_⟩
    set n := x.length
    set T := 2 ^ (4 * (n + 1) ^ 2)
    have hT_ge : 4 ≤ T := by
      have h1 : 4 ≤ 4 * (n + 1) ^ 2 := by
        have := Nat.one_le_pow 2 (n + 1) (Nat.succ_pos _); nlinarith
      calc 4 = 2 ^ 2 := by decide
        _ ≤ 2 ^ (4 * (n + 1) ^ 2) := Nat.pow_le_pow_right (by omega) (by omega)
    obtain ⟨f', hT_eq⟩ : ∃ f', T = f' + 1 := ⟨T - 1, by omega⟩
    by_cases hn2 : n < 2
    · simp only [zakNExpLang, show x.length = n from rfl, hn2, ↓reduceIte, Bool.false_eq_true,
        false_iff, not_exists, not_and]
      intro w _
      change ¬ evalPY B .zakStep (pairWord x w) T = some [true]
      rw [hT_eq]
      simp only [evalPY, unpairWord_pairWord, show x.length = n from rfl, hn2, ↓reduceIte]
      decide
    · have hn_ge : 2 ≤ n := by omega
      obtain ⟨hbi_lo, hbi_hi⟩ := zakBlockOf_spec hn_ge
      set i := zakBlockOf n
      set e := (Nat.unpair i).1
      by_cases hend : n + 1 = zakStart (i + 1)
      · set m := zakStart i
        set bd := zakStepBound i m
        have hcost : 2 ^ (bd + 1) * (bd + 1) ≤ f' := by
          have h1 : 2 ^ (bd + 1) * (bd + 1) ≤ 2 ^ (2 * bd + 2) := by
            calc 2 ^ (bd + 1) * (bd + 1)
                ≤ 2 ^ (bd + 1) * 2 ^ (bd + 1) :=
                  Nat.mul_le_mul_left _ (Nat.le_of_lt Nat.lt_two_pow_self)
              _ = 2 ^ (2 * bd + 2) := by rw [← Nat.pow_add]; ring_nf
          have h2 : 2 * bd + 2 ≤ 4 * (m + 2) ^ (i + 2) := by
            have hpow : (m + 1) ^ (i + 1) ≤ (m + 2) ^ (i + 2) :=
              Nat.le_trans (Nat.pow_le_pow_left (by omega) (i + 1))
                (Nat.pow_le_pow_right (by omega) (Nat.le_succ (i + 1)))
            have hpos := Nat.one_le_pow (i + 2) (m + 2) (by omega)
            dsimp only [bd, zakStepBound]; nlinarith
          have h3 : 2 ^ (2 * bd + 2) ≤ zakStart (i + 1) :=
            Nat.pow_le_pow_right (by omega) h2
          have h4 : n + 2 ≤ T := by
            have hlt : n + 2 < 2 ^ (n + 2) := Nat.lt_two_pow_self
            have he : n + 2 ≤ 4 * (n + 1) ^ 2 := by nlinarith
            exact Nat.le_trans (Nat.le_of_lt hlt) (Nat.pow_le_pow_right (by omega) he)
          omega
        have hzak : zakNExpLang B x = !(zakAcceptsAt B e i m) := by
          unfold zakNExpLang; simp only [show x.length = n from rfl, hn2, ↓reduceIte, hend, i, e, m]
        rw [hzak]
        have hev (w : Word) :
            evalPY B .zakStep (pairWord x w) T = some [!(zakAcceptsAt B e i m)] := by
          rw [hT_eq]
          simp only [evalPY, unpairWord_pairWord, show x.length = n from rfl, hn2, ↓reduceIte,
            hend, hcost, ↓reduceDIte, zakAcceptsAt, i, e, m, bd]
        constructor
        · intro hacc; exact ⟨[], Nat.zero_le _, by rw [hev [], hacc]⟩
        · rintro ⟨w, _, hw⟩; rw [hev w] at hw; injection hw with hl; injection hl
      · set bd := zakStepBound i (n + 1)
        have hcost : bd ≤ f' := by
          have hi_lt : i < n := Nat.lt_of_lt_of_le (lt_zakStart i) hbi_lo
          have h1 : n + 2 ≤ 2 ^ (n + 2) := Nat.le_of_lt Nat.lt_two_pow_self
          have h2 : bd ≤ 2 ^ ((n + 2) * n) := by
            calc bd = (n + 2) ^ (i + 1) := rfl
              _ ≤ (n + 2) ^ n := Nat.pow_le_pow_right (by omega) (by omega)
              _ ≤ (2 ^ (n + 2)) ^ n := Nat.pow_le_pow_left h1 n
              _ = 2 ^ ((n + 2) * n) := (Nat.pow_mul 2 (n + 2) n).symm
          have h3 : (n + 2) * n + 1 ≤ 4 * (n + 1) ^ 2 := by nlinarith
          have h4 : 2 * 2 ^ ((n + 2) * n) ≤ T := by
            calc 2 * 2 ^ ((n + 2) * n) = 2 ^ ((n + 2) * n + 1) := by rw [Nat.pow_succ]; ring
              _ ≤ T := Nat.pow_le_pow_right (by omega) h3
          have := @Nat.one_le_two_pow ((n + 2) * n)
          omega
        have hzak : zakNExpLang B x = zakAcceptsAt B e i (n + 1) := by
          unfold zakNExpLang; simp only [show x.length = n from rfl, hn2, ↓reduceIte, hend, i, e]
        rw [hzak]
        simp only [zakAcceptsAt, List.any_eq_true]
        have hev (w : Word) :
            evalPY B .zakStep (pairWord x w) T =
              some [decide (w.length ≤ bd) &&
                (evalPY B (decodePYProg B e) (pairWord (List.replicate (n + 1) false) w) bd ==
                  some [true])] := by
          rw [hT_eq]
          have hcost' : zakStepBound (zakBlockOf n) (n + 1) ≤ f' := hcost
          have hend' : ¬ n + 1 = zakStart (zakBlockOf n + 1) := hend
          simp only [evalPY, unpairWord_pairWord, show x.length = n from rfl, hn2, ↓reduceIte,
            hend', hcost', ↓reduceDIte]
          by_cases hw : w.length ≤ bd
          · have hw' : w.length ≤ zakStepBound (zakBlockOf n) (n + 1) := hw
            simp [hw, hw', bd, i, e]
          · have hw' : ¬ w.length ≤ zakStepBound (zakBlockOf n) (n + 1) := hw
            simp [hw, hw']
        constructor
        · rintro ⟨w, hmem, hbeq⟩
          have hlen := (mem_wordsUpTo_iff bd w).mp hmem
          refine ⟨w, by omega, ?_⟩
          rw [hev w]; simp [hlen, hbeq, bd]
        · rintro ⟨w, _, hw⟩
          rw [hev w] at hw
          simp only [Option.some.injEq, List.cons.injEq, and_true, Bool.and_eq_true,
            decide_eq_true_eq, beq_iff_eq] at hw
          exact ⟨w, (mem_wordsUpTo_iff bd w).mpr hw.1, by simp [hw.2, bd]⟩
  · rintro ⟨c, k, p, hp⟩
    let p' : PYProg B := .capClock (.poly c k) p
    set e' := encodePYProg B p'
    set i := Nat.pair e' (c + k + 4)
    have hi_fst : (Nat.unpair i).1 = e' := by simp [i]
    have hi_ge : c + k + 4 ≤ i := by
      have := Nat.unpair_right_le i
      have hr : (Nat.unpair i).2 = c + k + 4 := by simp [i]
      omega
    have hsim (r : Nat) (hr : 2 ≤ r) :
        zakAcceptsAt B e' i r = zakNExpLang B (List.replicate r false) := by
      set bd := zakStepBound i r
      have hbd_ge : c * (r + 1) ^ k + 1 ≤ bd := by
        have hc_pow : c + 1 ≤ (r + 1) ^ c := by
          have h3c : ∀ m : Nat, m + 1 ≤ 3 ^ m := by
            intro m
            induction m with
            | zero => decide
            | succ m ihm => rw [Nat.pow_succ]; omega
          exact Nat.le_trans (h3c c) (Nat.pow_le_pow_left (by omega) c)
        have h1 : (c + 1) * (r + 1) ^ k ≤ (r + 1) ^ (c + k) := by
          calc (c + 1) * (r + 1) ^ k ≤ (r + 1) ^ c * (r + 1) ^ k := Nat.mul_le_mul_right _ hc_pow
            _ = (r + 1) ^ (c + k) := (Nat.pow_add (r + 1) c k).symm
        have h2 : (r + 1) ^ (c + k) ≤ (r + 1) ^ (i + 1) :=
          Nat.pow_le_pow_right (by omega) (by omega)
        have hpos := Nat.one_le_pow k (r + 1) (by omega)
        dsimp only [bd, zakStepBound]; nlinarith
      apply Bool.eq_iff_iff.mpr
      rw [hp (List.replicate r false)]
      simp only [zakAcceptsAt, List.any_eq_true, List.length_replicate, beq_iff_eq]
      obtain ⟨bd', hbd_eq⟩ : ∃ bd', zakStepBound i r = bd' + 1 := ⟨bd - 1, by omega⟩
      have hbd_le : c * (r + 1) ^ k ≤ bd' := by omega
      constructor
      · rintro ⟨w, _, hev⟩
        rw [decodePYProg_encodePYProg, hbd_eq] at hev
        simp only [p', evalPY, unpairWord_pairWord, evalTimeSpec, List.length_replicate,
          hbd_le, ↓reduceDIte] at hev
        by_cases hw : w.length ≤ c * (r + 1) ^ k
        · simp only [hw, ↓reduceIte, Option.some.injEq, List.cons.injEq, and_true, beq_iff_eq] at hev
          exact ⟨w, hw, hev⟩
        · simp only [hw, ↓reduceIte] at hev; cases hev
      · rintro ⟨w, hwl, hwv⟩
        refine ⟨w, (mem_wordsUpTo_iff (zakStepBound i r) w).mpr (by omega), ?_⟩
        rw [decodePYProg_encodePYProg, hbd_eq]
        simp only [p', evalPY, unpairWord_pairWord, evalTimeSpec, List.length_replicate,
          hbd_le, ↓reduceDIte, hwl, ↓reduceIte, hwv, beq_self_eq_true]
    have hchain : ∀ d : Nat, zakStart i + d < zakStart (i + 1) →
        zakNExpLang B (List.replicate (zakStart i) false) =
          zakNExpLang B (List.replicate (zakStart i + d) false) := by
      intro d
      induction d with
      | zero => intro _; rfl
      | succ d ih =>
          intro hlt
          have hlt_prev : zakStart i + d < zakStart (i + 1) := by omega
          rw [ih hlt_prev]
          set r := zakStart i + d
          have hr_ge : 2 ≤ r := Nat.le_trans (zakStart_ge_two i) (Nat.le_add_right _ _)
          have hblk : zakBlockOf r = i := zakBlockOf_eq (Nat.le_add_right _ _) hlt_prev
          have hne : r + 1 ≠ zakStart (i + 1) := by omega
          have hstep : zakNExpLang B (List.replicate r false) = zakAcceptsAt B e' i (r + 1) := by
            unfold zakNExpLang
            simp only [List.length_replicate, show ¬ r < 2 by omega, ↓reduceIte, hblk, hi_fst, hne]
          rw [hstep, hsim (r + 1) (by omega)]
          rfl
    have hlt_start : zakStart i < zakStart (i + 1) := zakStart_lt_succ i
    set last := zakStart (i + 1) - 1
    have hlast_eq : zakStart i + (last - zakStart i) = last := by dsimp only [last]; omega
    have hsame := hchain (last - zakStart i) (by rw [hlast_eq]; dsimp only [last]; omega)
    rw [hlast_eq] at hsame
    have hlast_ge : 2 ≤ last := Nat.le_trans (zakStart_ge_two i) (by dsimp only [last]; omega)
    have hlast_blk : zakBlockOf last = i :=
      zakBlockOf_eq (by dsimp only [last]; omega) (by dsimp only [last]; omega)
    have hlast_end : last + 1 = zakStart (i + 1) := by dsimp only [last]; omega
    have hflip : zakNExpLang B (List.replicate last false) =
        !(zakNExpLang B (List.replicate (zakStart i) false)) := by
      conv => lhs; unfold zakNExpLang
      simp only [List.length_replicate, show ¬ last < 2 by omega, ↓reduceIte, hlast_blk, hi_fst,
        hlast_end]
      rw [hsim (zakStart i) (zakStart_ge_two i)]
    rw [← hsame] at hflip
    cases hval : zakNExpLang B (List.replicate (zakStart i) false) <;> simp [hval] at hflip

/-- Every `InEXP B`-hard language under `PolyManyOneRed B` lies unconditionally outside `InP B`. -/
theorem py86_exp_hard_not_in_p {B : ClockedBasis} {U : Lang}
    (hHard : ∀ L, InEXP B L → PolyManyOneRed B L U) : ¬ InP B U := by
  intro hP
  obtain ⟨L, hExp, hNotP⟩ := py86_dtime_hierarchy B
  exact hNotP (inP_closed_polyManyOneRed (hHard L hExp) hP)

/-- Every `InNEXP B`-hard language under `PolyManyOneRed B` lies unconditionally outside `InNP B`. -/
theorem py86_nexp_hard_not_in_np {B : ClockedBasis} {U : Lang}
    (hHard : ∀ L, InNEXP B L → PolyManyOneRed B L U) : ¬ InNP B U := by
  intro hNP
  obtain ⟨L, hNExp, hNotNP⟩ := py86_ntime_hierarchy B
  exact hNotNP (inNP_closed_polyManyOneRed (hHard L hNExp) hNP)

end PNP.PY86SuccinctCircuitAndNExpModelCore
