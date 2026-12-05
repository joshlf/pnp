/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.NearMaxCircuitAndLinearBounds
import PNP.ConstructiveKarpLipton
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Size
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Lutz (1992) Core: Concrete Boolean Circuits, Shannon Tail Decay, and Clocked Resource-Bounded Martingales

This module builds the foundational circuit-counting, operational complexity, and resource-bounded
measure infrastructure for Jack H. Lutz (1992), *"Almost everywhere high nonuniform complexity"*,
*Journal of Computer and System Sciences* **44**(2):220–258 (`doi:10.1016/0022-0000(92)90020-j`;
preliminary version in *4th IEEE SCT '89*, pp. 37–53, `doi:10.1109/sct.1989.41813`).

## Contents

1. **Length-Lexicographic Binary Words and Slice Indexing (`Section 1`):**
   - Bijective length-lexicographic encoding `wordToNat` / `natToWord` on `{0, 1}*` aligning
     each length-`n` slice `[sliceStart n, sliceEnd n)` with `ConstructiveKarpLipton.wordsOfLen n`.
   - Characteristic prefixes `charPrefix A m` and length-`n` truth-table slices `sliceTable A n`.
2. **Concrete Boolean Circuits (`PureCircuit`), Prefix-Gate Coding, and Shannon Tail Decay (`Section 2`):**
   - Full-basis binary Boolean circuits `PureCircuit` with exact evaluation (`PureCircuit.eval`),
     well-formedness (`PureCircuit.WellFormed`), slice predicates (`IsCircuitSizeAtMost`,
     `CircuitSizeSlice`), and direct equivalence to `NearMaxCircuitAndLinearBounds.B2Circuit`.
   - Explicit mixed-radix prefix-gate codec (`encodePureCircuit` / `decodePureCircuit` /
     `evalCircuitCode`) with proved injectivity on padded circuits and exact counting upper bound
     `circuit_counting_upper_bound`.
   - **Constructive Shannon-Counting Density Engine (`lutz92_shannon_tail_decay`):** proves
     explicitly that for every rational threshold `p / q ≤ 1 / 4` and every `n ≥ 5`,
     `|SIZE_n((p / q) · 2^n / n)| / 2^{2^n} ≤ 2^{-2^{n-2}}`, and establishes explicit polynomial
     domination witnesses for every `c * (n + 1) ^ k`.
3. **Bit-Charged First-Order `WordProg` Machine and Concrete Complexity Classes (`Section 3`):**
   - Total, countable, first-order program syntax `WordProg` with bounded iteration (`forLoop`) and
     isolated unary subcalls (`call1`), together with its exact time- and space-charged evaluator
     `execProg` satisfying `valSize ≤ time`, `valSize ≤ space`, and `space ≤ envSize + time`.
   - Concrete complexity classes `InE`, `InEXP`, `InPSPACE`, and `InESPACE` with verified
     inclusions (`inE_imp_inEXP`, `inE_imp_inESPACE`, `inPSPACE_imp_inESPACE`).
4. **Exact Rational Martingales and Resource-Bounded Measure (`Section 4`):**
   - Exact rational martingales (`IsMartingale`, `Succeeds`), Kraft conservation (`kraft_bound`),
     clocked martingale classes (`EMartingale`, `p2Martingale`, `PSPACEMartingale`), and
     resource-bounded measure zero / measure one (`HasEMeasureZero`, `HasP2MeasureZero`,
     `HasPSPACEMeasureZero`, `HasPSPACEMeasureOne`, `HasPSPACEMeasureOneIn`, `HasP2MeasureOneIn`)
     with verified subset monotonicity and finite-union closure via `addRatProg`.
-/

set_option autoImplicit false

namespace PNP.Lutz92SpaceBoundedMeasureAndCircuitCore

open PNP.ConstructiveKarpLipton
  (wordsOfLen wordsOfLen_length mem_wordsOfLen_iff wordsOfLen_nodup evalTable
    map_evalTable_eq_of_length)
open PNP.NearMaxCircuitAndLinearBounds
  (B2Op B2Out B2Gate B2Circuit ComputesB2Slice HasB2Size)

/-! ## Section 1: Length-Lexicographic Binary Words, Slice Indexing, and Cantor Sequences -/

/-- Binary string over `{false, true}`. -/
abbrev Word := List Bool

/-- Binary decision language `{0, 1}* → Bool`. -/
abbrev Lang := Word → Bool

/-- Finite binary prefix of a characteristic sequence. -/
abbrev Prefix := List Bool

/-- Infinite binary sequence in Cantor space `{0, 1}^∞`. -/
abbrev CantorSeq := Nat → Bool

/-- Standard length-lexicographic bijective base-2 encoding of `{0, 1}*` onto `Nat`:
`[] ↦ 0`, `[false] ↦ 1`, `[true] ↦ 2`, `[false, false] ↦ 3`, …. -/
def wordToNat (w : Word) : Nat :=
  w.foldl (fun acc b => 2 * acc + if b then 2 else 1) 0

/-- Appending one bit updates `wordToNat` by `2 * wordToNat w + (1 or 2)`. -/
theorem wordToNat_append_singleton (w : Word) (b : Bool) :
    wordToNat (w ++ [b]) = 2 * wordToNat w + if b then 2 else 1 := by
  simp [wordToNat, List.foldl_append]

/-- `wordToNat [] = 0`. -/
@[simp] theorem wordToNat_nil : wordToNat [] = 0 := rfl

/-- Exact inverse of `wordToNat`, decoding `n : Nat` into its unique length-lexicographic word. -/
def natToWord (n : Nat) : Word :=
  if _h : n = 0 then []
  else natToWord ((n - 1) / 2) ++ [decide ((n - 1) % 2 = 1)]
termination_by n

/-- `natToWord 0 = []`. -/
@[simp] theorem natToWord_zero : natToWord 0 = [] := by
  unfold natToWord; rfl

/-- Unfolding equation for `natToWord` on positive natural numbers. -/
theorem natToWord_succ (n : Nat) :
    natToWord (n + 1) = natToWord (n / 2) ++ [decide (n % 2 = 1)] := by
  conv_lhs => unfold natToWord
  simp

/-- Decoding after encoding recovers the original binary word. -/
theorem natToWord_wordToNat (w : Word) : natToWord (wordToNat w) = w := by
  induction w using List.reverseRecOn with
  | nil => exact natToWord_zero
  | append_singleton w b ih =>
      rw [wordToNat_append_singleton]
      cases b with
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          rw [natToWord_succ]
          have hdiv : (2 * wordToNat w) / 2 = wordToNat w := by omega
          have hmod : (2 * wordToNat w) % 2 = 0 := by omega
          simp [hdiv, hmod, ih]
      | true =>
          simp only [↓reduceIte]
          have h2 : 2 * wordToNat w + 2 = (2 * wordToNat w + 1) + 1 := by omega
          rw [h2, natToWord_succ]
          have hdiv : (2 * wordToNat w + 1) / 2 = wordToNat w := by omega
          have hmod : (2 * wordToNat w + 1) % 2 = 1 := by omega
          simp [hdiv, hmod, ih]

/-- Encoding after decoding recovers the original natural number. -/
theorem wordToNat_natToWord (n : Nat) : wordToNat (natToWord n) = n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
      cases n with
      | zero => simp
      | succ m =>
          rw [natToWord_succ, wordToNat_append_singleton]
          have hlt : m / 2 < m + 1 := by omega
          rw [ih (m / 2) hlt]
          by_cases hm : m % 2 = 1
          · simp [hm]; omega
          · simp [hm]; omega

/-- Starting index `2 ^ n - 1` of length-`n` strings in length-lexicographic order. -/
def sliceStart (n : Nat) : Nat := 2 ^ n - 1

/-- Ending index `2 ^ (n + 1) - 1` (exclusive) of length-`n` strings in length-lexicographic order. -/
def sliceEnd (n : Nat) : Nat := 2 ^ (n + 1) - 1

/-- Slice length `n` containing index `m` (namely `Nat.log 2 (m + 1)`). -/
def sliceOf (m : Nat) : Nat := Nat.log 2 (m + 1)

/-- Exact width identity: `sliceEnd n - sliceStart n = 2 ^ n`. -/
theorem sliceEnd_sub_sliceStart (n : Nat) : sliceEnd n - sliceStart n = 2 ^ n := by
  unfold sliceEnd sliceStart
  have hpos : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  rw [Nat.pow_succ, Nat.mul_two]
  omega

/-- `sliceStart n + 2 ^ n = sliceEnd n`. -/
theorem sliceStart_add_two_pow (n : Nat) : sliceStart n + 2 ^ n = sliceEnd n := by
  unfold sliceStart sliceEnd
  have hpos : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  rw [Nat.pow_succ, Nat.mul_two]
  omega

/-- `sliceEnd n = sliceStart (n + 1)`. -/
theorem sliceEnd_eq_sliceStart_succ (n : Nat) : sliceEnd n = sliceStart (n + 1) := rfl

/-- Monotonicity of `sliceStart`. -/
theorem sliceStart_mono {a b : Nat} (h : a ≤ b) : sliceStart a ≤ sliceStart b := by
  unfold sliceStart
  exact Nat.sub_le_sub_right (Nat.pow_le_pow_right (by omega) h) 1

/-- Any index `m` satisfies `m ≤ sliceEnd (sliceOf m)`. -/
theorem le_sliceEnd_sliceOf (m : Nat) : m ≤ sliceEnd (sliceOf m) := by
  unfold sliceEnd sliceOf
  have hlt : m + 1 < 2 ^ (Nat.log 2 (m + 1) + 1) :=
    Nat.lt_pow_succ_log_self (by omega : 1 < 2) (m + 1)
  omega

/-- For every `m`, `sliceStart (sliceOf m) ≤ m`. -/
theorem sliceStart_sliceOf_le (m : Nat) : sliceStart (sliceOf m) ≤ m := by
  unfold sliceStart sliceOf
  have hle : 2 ^ Nat.log 2 (m + 1) ≤ m + 1 := Nat.pow_log_le_self 2 (by omega)
  omega

/-- Every length-`n` word has `wordToNat w` inside `[sliceStart n, sliceEnd n)`. -/
theorem wordToNat_bounds (w : Word) :
    sliceStart w.length ≤ wordToNat w ∧ wordToNat w < sliceEnd w.length := by
  induction w using List.reverseRecOn with
  | nil => simp [sliceStart, sliceEnd]
  | append_singleton w b ih =>
      rw [wordToNat_append_singleton, List.length_append, List.length_singleton]
      unfold sliceStart sliceEnd at ih ⊢
      have hpos : 1 ≤ 2 ^ w.length := Nat.one_le_two_pow
      rw [Nat.pow_succ 2 w.length, Nat.pow_succ 2 (w.length + 1), Nat.pow_succ 2 w.length]
      cases b <;> simp <;> omega

/-- Length of `natToWord (sliceStart k + t)` is `k` whenever `t < 2 ^ k`. -/
theorem natToWord_sliceStart_add_length (k t : Nat) (ht : t < 2 ^ k) :
    (natToWord (sliceStart k + t)).length = k := by
  induction k generalizing t with
  | zero =>
      have ht0 : t = 0 := by omega
      subst ht0
      simp [sliceStart]
  | succ k ih =>
      have hpos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      have hsucc : sliceStart (k + 1) + t = (2 * (sliceStart k + t / 2) + t % 2) + 1 := by
        unfold sliceStart
        rw [Nat.pow_succ, Nat.mul_two]
        omega
      rw [hsucc, natToWord_succ, List.length_append, List.length_singleton]
      have hdiv : (2 * (sliceStart k + t / 2) + t % 2) / 2 = sliceStart k + t / 2 := by omega
      rw [hdiv, ih (t / 2) (by rw [Nat.pow_succ, Nat.mul_two] at ht; omega)]

private theorem wordToNat_cons_exact (b : Bool) (w : Word) :
    wordToNat (b :: w) =
      wordToNat w + (if b then 2 ^ (w.length + 1) else 2 ^ w.length) := by
  induction w using List.reverseRecOn with
  | nil => cases b <;> rfl
  | append_singleton w c ihw =>
      have h1 : b :: (w ++ [c]) = (b :: w) ++ [c] := rfl
      rw [h1, wordToNat_append_singleton, wordToNat_append_singleton, ihw]
      rw [List.length_append, List.length_singleton]
      cases b <;> cases c <;> simp [Nat.pow_succ] <;> omega

private theorem wordToNat_wordsOfLen_getElem :
    ∀ (m i : Nat) (hi : i < (wordsOfLen m).length),
      wordToNat (GetElem.getElem (wordsOfLen m) i hi) = sliceStart m + i
  | 0, i, hi => by
      have hi0 : i = 0 := by simp [wordsOfLen_length] at hi; omega
      subst hi0
      rfl
  | m + 1, i, hi => by
      have hi' : i < 2 ^ (m + 1) := by simpa [wordsOfLen_length] using hi
      have hpow : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by rw [Nat.pow_succ, Nat.mul_two]
      have hpm : 1 ≤ 2 ^ m := Nat.one_le_two_pow
      simp only [wordsOfLen]
      by_cases hlt : i < 2 ^ m
      · have hl : i < ((wordsOfLen m).map (false :: ·)).length := by
          simp [wordsOfLen_length, hlt]
        rw [List.getElem_append_left hl, List.getElem_map, wordToNat_cons_exact]
        have hi_m : i < (wordsOfLen m).length := by rw [wordsOfLen_length]; exact hlt
        have hlen : (GetElem.getElem (wordsOfLen m) i hi_m).length = m :=
          (mem_wordsOfLen_iff m _).mp (List.getElem_mem hi_m)
        rw [hlen, wordToNat_wordsOfLen_getElem m i hi_m]
        unfold sliceStart
        simp [hpow]; omega
      · have hge : ((wordsOfLen m).map (false :: ·)).length ≤ i := by
          simp [wordsOfLen_length]; omega
        rw [List.getElem_append_right hge, List.getElem_map, wordToNat_cons_exact]
        have hj : i - 2 ^ m < 2 ^ m := by omega
        have hidx : i - ((wordsOfLen m).map (false :: ·)).length = i - 2 ^ m := by
          simp [wordsOfLen_length]
        have hj_m : i - ((wordsOfLen m).map (false :: ·)).length < (wordsOfLen m).length := by
          rw [hidx, wordsOfLen_length]; exact hj
        have hlen :
            (GetElem.getElem (wordsOfLen m) (i - ((wordsOfLen m).map (false :: ·)).length) hj_m).length = m :=
          (mem_wordsOfLen_iff m _).mp (List.getElem_mem hj_m)
        rw [hlen, wordToNat_wordsOfLen_getElem m _ hj_m, hidx]
        unfold sliceStart
        simp [hpow]; omega

/-- Exact alignment between `natToWord (sliceStart k + t)` and `(wordsOfLen k)[t]`. -/
theorem natToWord_sliceStart_add_eq_wordsOfLen (k t : Nat) (ht : t < 2 ^ k) :
    natToWord (sliceStart k + t) =
      GetElem.getElem (wordsOfLen k) t (by rw [wordsOfLen_length]; exact ht) := by
  have hi : t < (wordsOfLen k).length := by rw [wordsOfLen_length]; exact ht
  have hw := wordToNat_wordsOfLen_getElem k t hi
  rw [← hw, natToWord_wordToNat]

/-- Length-`m` characteristic prefix `[A (natToWord 0), ..., A (natToWord (m - 1))]` of a language `A`. -/
def charPrefix (A : Lang) (m : Nat) : Prefix :=
  (List.range m).map (fun i => A (natToWord i))

/-- `charPrefix A m` has exact length `m`. -/
@[simp] theorem charPrefix_length (A : Lang) (m : Nat) : (charPrefix A m).length = m := by
  simp [charPrefix]

/-- Extending `charPrefix A m` by one bit produces `charPrefix A (m + 1)`. -/
theorem charPrefix_succ (A : Lang) (m : Nat) :
    charPrefix A (m + 1) = charPrefix A m ++ [A (natToWord m)] := by
  simp [charPrefix, List.range_succ]

/-- `i`-th bit of `charPrefix A m` equals `A (natToWord i)` for `i < m`. -/
theorem charPrefix_getElem (A : Lang) {m i : Nat} (hi : i < m) :
    GetElem.getElem (charPrefix A m) i (by rw [charPrefix_length]; exact hi) = A (natToWord i) := by
  simp [charPrefix]

/-- `take k` of `charPrefix A m` equals `charPrefix A k` whenever `k ≤ m`. -/
theorem charPrefix_take (A : Lang) {k m : Nat} (hkm : k ≤ m) :
    (charPrefix A m).take k = charPrefix A k := by
  apply List.ext_getElem
  · simp [Nat.min_eq_left hkm]
  · intro i _ _
    simp [charPrefix]

/-- Full `2 ^ n`-bit truth table of a language `A` on `{0, 1}^n` in `wordsOfLen` order. -/
def sliceTable (A : Lang) (n : Nat) : Word :=
  (wordsOfLen n).map A

/-- `sliceTable A n` has exact length `2 ^ n`. -/
@[simp] theorem sliceTable_length (A : Lang) (n : Nat) : (sliceTable A n).length = 2 ^ n := by
  simp [sliceTable, wordsOfLen_length]

/-- Dropping `sliceStart n` bits from `charPrefix A (sliceEnd n)` yields literally `sliceTable A n`. -/
theorem charPrefix_slice_drop (A : Lang) (n : Nat) :
    (charPrefix A (sliceEnd n)).drop (sliceStart n) = sliceTable A n := by
  apply List.ext_getElem
  · rw [List.length_drop, charPrefix_length, sliceTable_length, sliceEnd_sub_sliceStart]
  · intro i _ h2
    have hi : i < 2 ^ n := by simpa [sliceTable_length] using h2
    rw [List.getElem_drop]
    have hlt : sliceStart n + i < sliceEnd n := by
      have := sliceStart_add_two_pow n; omega
    have hce := charPrefix_getElem A hlt
    rw [hce, natToWord_sliceStart_add_eq_wordsOfLen n i hi]
    simp [sliceTable]

/-- Extract the characteristic Cantor sequence of a language. -/
def seqOfLang (A : Lang) : CantorSeq := fun m => A (natToWord m)

/-- Reconstruct a language from its Cantor sequence. -/
def langOfSeq (S : CantorSeq) : Lang := fun w => S (wordToNat w)

/-- Round-trip identity `langOfSeq (seqOfLang A) = A`. -/
@[simp] theorem langOfSeq_seqOfLang (A : Lang) : langOfSeq (seqOfLang A) = A := by
  funext w; simp [langOfSeq, seqOfLang, natToWord_wordToNat]

/-- Round-trip identity `seqOfLang (langOfSeq S) = S`. -/
@[simp] theorem seqOfLang_langOfSeq (S : CantorSeq) : seqOfLang (langOfSeq S) = S := by
  funext m; simp [seqOfLang, langOfSeq, wordToNat_natToWord]

/-! ## Section 2: Concrete Boolean Circuits (`PureCircuit`), Prefix-Gate Coding, and Shannon Tail Decay -/

/-- A binary Boolean gate over the full 16-operation basis `B_2` (`op < 16` encodes the 4-bit truth
table `f00, f01, f10, f11` as bits `0, 1, 2, 3`). -/
structure PureGate where
  -- Truth-table opcode `0..15` (`bit ((if a then 2 else 0) + (if b then 1 else 0))`).
  op : Nat
  -- Left wire index.
  lhs : Nat
  -- Right wire index.
  rhs : Nat
  deriving DecidableEq, Repr

/-- Evaluate a `PureGate` opcode `op : Nat` on Boolean inputs `a` and `b`. -/
def evalPureOp (op : Nat) (a b : Bool) : Bool :=
  op.testBit ((if a then 2 else 0) + (if b then 1 else 0))

/-- Convert a `B2Op` to its canonical 4-bit opcode in `0..15`. -/
def b2OpToNat (op : B2Op) : Nat :=
  (if op.f00 then 1 else 0) + (if op.f01 then 2 else 0) +
  (if op.f10 then 4 else 0) + (if op.f11 then 8 else 0)

/-- Convert an opcode `op : Nat` back to a `B2Op`. -/
def natToB2Op (op : Nat) : B2Op :=
  ⟨op.testBit 0, op.testBit 1, op.testBit 2, op.testBit 3⟩

/-- `b2OpToNat op < 16` for every `B2Op`. -/
theorem b2OpToNat_lt (op : B2Op) : b2OpToNat op < 16 := by
  rcases op with ⟨a, b, c, d⟩
  cases a <;> cases b <;> cases c <;> cases d <;> decide

/-- `evalPureOp (b2OpToNat op) a b = op.eval a b`. -/
theorem evalPureOp_b2OpToNat (op : B2Op) (a b : Bool) :
    evalPureOp (b2OpToNat op) a b = op.eval a b := by
  rcases op with ⟨f00, f01, f10, f11⟩
  cases f00 <;> cases f01 <;> cases f10 <;> cases f11 <;> cases a <;> cases b <;> decide

/-- `evalPureOp op a b = (natToB2Op op).eval a b`. -/
theorem evalPureOp_eq_natToB2Op (op : Nat) (a b : Bool) :
    evalPureOp op a b = (natToB2Op op).eval a b := by
  cases a <;> cases b <;> rfl

/-- Output selector of a `PureCircuit`: either a constant Boolean or a signed wire reference. -/
inductive PureOut where
  -- Constant Boolean output.
  | const (b : Bool)
  -- Wire `idx` optionally negated when `neg = true`.
  | wire (idx : Nat) (neg : Bool)
  deriving DecidableEq, Repr

/-- Evaluate a `PureOut` on the wire-value vector `vals`. -/
def PureOut.eval (vals : Word) : PureOut → Bool
  | .const b => b
  | .wire idx neg => xor (vals.getD idx false) neg

/-- A concrete pure (non-oracle) `B_2` Boolean circuit. -/
structure PureCircuit where
  -- Number of Boolean input variables.
  varCount : Nat
  -- Topologically ordered binary `B_2` gates.
  gates : List PureGate
  -- Final output selector.
  out : PureOut
  deriving DecidableEq, Repr

/-- Gate count (`size`) of a `PureCircuit`. -/
def PureCircuit.size (C : PureCircuit) : Nat := C.gates.length

/-- Topological and opcode well-formedness of a `PureCircuit`. -/
def PureCircuit.WellFormed (C : PureCircuit) : Prop :=
  (∀ (j : Nat) (hj : j < C.gates.length),
    let g := C.gates[j]'hj
    g.op < 16 ∧ g.lhs < C.varCount + j ∧ g.rhs < C.varCount + j) ∧
  match C.out with
  | .const _ => True
  | .wire idx _ => idx < C.varCount + C.gates.length

/-- Evaluate a list of `PureGate`s sequentially, appending each gate's output wire. -/
def evalPureGates : List PureGate → Word → Word
  | [], vals => vals
  | g :: gs, vals =>
      let a := vals.getD g.lhs false
      let b := vals.getD g.rhs false
      evalPureGates gs (vals ++ [evalPureOp g.op a b])

/-- `evalPureGates` increases the wire vector length by `gs.length`. -/
theorem evalPureGates_length (gs : List PureGate) (vals : Word) :
    (evalPureGates gs vals).length = vals.length + gs.length := by
  induction gs generalizing vals with
  | nil => simp [evalPureGates]
  | cons g gs ih =>
      simp only [evalPureGates, ih, List.length_append, List.length_cons, List.length_nil]
      omega

/-- `evalPureGates` distributes over list append. -/
theorem evalPureGates_append (gs₁ gs₂ : List PureGate) (vals : Word) :
    evalPureGates (gs₁ ++ gs₂) vals = evalPureGates gs₂ (evalPureGates gs₁ vals) := by
  induction gs₁ generalizing vals with
  | nil => rfl
  | cons g gs₁ ih => exact ih _

/-- `evalPureGates` never modifies existing prefix wire values. -/
theorem evalPureGates_getD_prefix (gs : List PureGate) (vals : Word) {i : Nat}
    (hi : i < vals.length) :
    (evalPureGates gs vals).getD i false = vals.getD i false := by
  induction gs generalizing vals with
  | nil => rfl
  | cons g gs ih =>
      simp only [evalPureGates]
      have hi' :
          i < (vals ++ [evalPureOp g.op (vals.getD g.lhs false) (vals.getD g.rhs false)]).length := by
        simp; omega
      rw [ih _ hi']
      simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

/-- Evaluate a `PureCircuit` on input word `z`. -/
def PureCircuit.eval (C : PureCircuit) (z : Word) : Bool :=
  C.out.eval (evalPureGates C.gates z)

/-- The `2 ^ n`-bit truth table computed by `C` on `wordsOfLen n`. -/
def PureCircuit.truthTable (C : PureCircuit) : Word :=
  (wordsOfLen C.varCount).map C.eval

/-- `PureCircuit.truthTable` has length `2 ^ C.varCount`. -/
@[simp] theorem PureCircuit.truthTable_length (C : PureCircuit) :
    C.truthTable.length = 2 ^ C.varCount := by
  simp [PureCircuit.truthTable, wordsOfLen_length]

/-- Predicate asserting that `C` is a well-formed `n`-input `PureCircuit` computing `L` on `{0, 1}^n`. -/
def ComputesSlicePure (C : PureCircuit) (L : Lang) (n : Nat) : Prop :=
  C.WellFormed ∧ C.varCount = n ∧ ∀ z : Word, z.length = n → C.eval z = L z

/-- Predicate asserting that a `2 ^ n`-bit truth table `T` is computed by a well-formed
`n`-input `PureCircuit` of size `≤ s`. -/
def IsCircuitSizeAtMost (n s : Nat) (T : Word) : Prop :=
  ∃ C : PureCircuit, C.WellFormed ∧ C.varCount = n ∧ C.size ≤ s ∧ C.truthTable = T

/-- Monotonicity of `IsCircuitSizeAtMost` in the size bound `s`. -/
theorem isCircuitSizeAtMost_mono {n s₁ s₂ : Nat} {T : Word}
    (hle : s₁ ≤ s₂) (h : IsCircuitSizeAtMost n s₁ T) : IsCircuitSizeAtMost n s₂ T := by
  rcases h with ⟨C, hwf, hvc, hsz, htab⟩
  exact ⟨C, hwf, hvc, Nat.le_trans hsz hle, htab⟩

/-- Non-uniform circuit class `SIZE(s)`: languages whose length-`n` slice has size `≤ s n` for all `n`. -/
def SizeClass (s : Nat → Nat) : Set Lang :=
  { A : Lang | ∀ n : Nat, IsCircuitSizeAtMost n (s n) (sliceTable A n) }

/-- Infinitely-often circuit class `i.o.-SIZE(s)`: languages hitting `SIZE_n(s n)` for infinitely many `n`. -/
def IOSizeClass (s : Nat → Nat) : Set Lang :=
  { A : Lang | ∀ N : Nat, ∃ n : Nat, N ≤ n ∧ IsCircuitSizeAtMost n (s n) (sliceTable A n) }

/-- Almost-everywhere circuit-hard class `a.e.-hard(s)`: complement of `i.o.-SIZE(s)`. -/
def AEHardClass (s : Nat → Nat) : Set Lang :=
  { A : Lang | ∃ N₀ : Nat, ∀ n : Nat, N₀ ≤ n → ¬ IsCircuitSizeAtMost n (s n) (sliceTable A n) }

/-- `AEHardClass s` is literally the complement of `IOSizeClass s`. -/
theorem aeHardClass_eq_compl_ioSizeClass (s : Nat → Nat) :
    AEHardClass s = (IOSizeClass s)ᶜ := by
  ext A
  simp only [AEHardClass, IOSizeClass, Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_exists,
    not_and]

/-- Monotonicity of `IOSizeClass` under eventual dominance of size bounds. -/
theorem ioSizeClass_mono_eventually {s₁ s₂ : Nat → Nat}
    (hdom : ∃ N₀ : Nat, ∀ n : Nat, N₀ ≤ n → s₁ n ≤ s₂ n) :
    IOSizeClass s₁ ⊆ IOSizeClass s₂ := by
  rcases hdom with ⟨N₀, hN₀⟩
  intro A hA N
  obtain ⟨n, hn, hsz⟩ := hA (max N N₀)
  exact ⟨n, le_trans (le_max_left _ _) hn,
    isCircuitSizeAtMost_mono (hN₀ n (le_trans (le_max_right _ _) hn)) hsz⟩

/-- `SizeClass s` is always contained in `IOSizeClass s`. -/
theorem sizeClass_subset_ioSizeClass (s : Nat → Nat) : SizeClass s ⊆ IOSizeClass s :=
  fun _ hA N => ⟨N, Nat.le_refl N, hA N⟩

/-- Non-uniform polynomial-size circuit class `P/poly` measured in `PureCircuit` gate count. -/
def PPolyClass : Set Lang :=
  { A : Lang | ∃ c k : Nat, A ∈ SizeClass (fun n => c * (n + 1) ^ k) }

/-- Infinitely-often polynomial-size circuit class `i.o.-P/poly`. -/
def IOPPolyClass : Set Lang :=
  { A : Lang | ∃ c k : Nat, A ∈ IOSizeClass (fun n => c * (n + 1) ^ k) }

/-- Convert a `NearMaxCircuitAndLinearBounds.B2Circuit` into a `PureCircuit` of identical size. -/
def pureCircuitOfB2 (C : B2Circuit) : PureCircuit where
  varCount := C.varCount
  gates := C.gates.map fun g => ⟨b2OpToNat g.op, g.lhs, g.rhs⟩
  out := match C.out with
    | .const b => .const b
    | .wire idx neg => .wire idx neg

/-- Convert a `PureCircuit` into a `NearMaxCircuitAndLinearBounds.B2Circuit` of identical size. -/
def b2OfPureCircuit (C : PureCircuit) : B2Circuit where
  varCount := C.varCount
  gates := C.gates.map fun g => ⟨natToB2Op g.op, g.lhs, g.rhs⟩
  out := match C.out with
    | .const b => .const b
    | .wire idx neg => .wire idx neg

private theorem lookup_eq_getD (vals : Word) (i : Nat) :
    PNP.OracleCircuit.lookup vals i = vals.getD i false := by
  simp [PNP.OracleCircuit.lookup, List.getD_eq_getElem?_getD]

private theorem evalPureGates_map_b2 (gs : List B2Gate) (vals : Word) :
    evalPureGates (gs.map fun g => ⟨b2OpToNat g.op, g.lhs, g.rhs⟩) vals =
      PNP.NearMaxCircuitAndLinearBounds.evalB2Gates gs vals := by
  induction gs generalizing vals with
  | nil => rfl
  | cons g gs ih =>
      simp only [List.map_cons, evalPureGates, PNP.NearMaxCircuitAndLinearBounds.evalB2Gates]
      rw [← lookup_eq_getD, ← lookup_eq_getD, evalPureOp_b2OpToNat]
      exact ih _

private theorem evalB2Gates_map_pure (gs : List PureGate) (vals : Word) :
    PNP.NearMaxCircuitAndLinearBounds.evalB2Gates
        (gs.map fun g => ⟨natToB2Op g.op, g.lhs, g.rhs⟩) vals =
      evalPureGates gs vals := by
  induction gs generalizing vals with
  | nil => rfl
  | cons g gs ih =>
      simp only [List.map_cons, evalPureGates, PNP.NearMaxCircuitAndLinearBounds.evalB2Gates]
      rw [lookup_eq_getD, lookup_eq_getD, ← evalPureOp_eq_natToB2Op]
      exact ih _

/-- Exact semantic equivalence between `HasB2Size L n s` and `IsCircuitSizeAtMost n s (sliceTable L n)`. -/
theorem hasB2Size_iff_isCircuitSizeAtMost (L : Lang) (n s : Nat) :
    HasB2Size L n s ↔ IsCircuitSizeAtMost n s (sliceTable L n) := by
  constructor
  · rintro ⟨C, hsz, hwf, hvc, hev⟩
    refine ⟨pureCircuitOfB2 C, ?_, hvc,
      by simpa [pureCircuitOfB2, PureCircuit.size, B2Circuit.size] using hsz, ?_⟩
    · refine ⟨fun j hj => ?_, ?_⟩
      · have hj' : j < C.gates.length := by simpa [pureCircuitOfB2] using hj
        have hwfj := hwf.2 ⟨j, hj'⟩
        simp only [pureCircuitOfB2, List.getElem_map]
        exact ⟨b2OpToNat_lt _, hwfj.1, hwfj.2⟩
      · have hwo := hwf.1
        cases ho : C.out with
        | const b => simp [pureCircuitOfB2, ho]
        | wire idx neg =>
            rw [ho] at hwo
            simp only [pureCircuitOfB2, ho, List.length_map]
            exact of_decide_eq_true hwo
    · simp only [PureCircuit.truthTable, pureCircuitOfB2, hvc, sliceTable]
      apply List.map_congr_left
      intro z hz
      have hzl := (mem_wordsOfLen_iff n z).mp hz
      have hce := hev z hzl
      have hpad : PNP.NearMaxCircuitAndLinearBounds.padInput C.varCount z = z := by
        simpa [PNP.NearMaxCircuitAndLinearBounds.padInput, hvc, ← hzl] using
          PNP.OracleCircuit.lookup_range z
      dsimp only [PureCircuit.eval, B2Circuit.eval] at hce ⊢
      rw [hpad] at hce
      rw [evalPureGates_map_b2]
      cases ho : C.out with
      | const b => simpa [PureOut.eval, B2Out.eval, ho] using hce
      | wire idx neg =>
          simpa [PureOut.eval, B2Out.eval, ho, lookup_eq_getD] using hce
  · rintro ⟨C, hwf, hvc, hsz, htab⟩
    refine ⟨b2OfPureCircuit C,
      by simpa [b2OfPureCircuit, B2Circuit.size, PureCircuit.size] using hsz, ?_, hvc, ?_⟩
    · apply B2Circuit.wellFormed_of_forall
      · have hwo := hwf.2
        cases ho : C.out with
        | const b => simp [b2OfPureCircuit, ho, B2Out.valid]
        | wire idx neg =>
            rw [ho] at hwo
            simp only [b2OfPureCircuit, ho, List.length_map, B2Out.valid, decide_eq_true_eq]
            exact hwo
      · intro i hi
        have hi' : i < C.gates.length := by simpa [b2OfPureCircuit] using hi
        have hwi := hwf.1 i hi'
        simp only [b2OfPureCircuit, List.getElem_map]
        exact ⟨hwi.2.1, hwi.2.2⟩
    · intro z hzl
      have hz_mem : z ∈ wordsOfLen n := (mem_wordsOfLen_iff n z).mpr hzl
      have hev_z : C.eval z = L z := by
        have hmap : (wordsOfLen n).map C.eval = (wordsOfLen n).map L := by
          simpa [PureCircuit.truthTable, hvc, sliceTable] using htab
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hz_mem
        have hget := congrArg (fun l => l[i]?) hmap
        simp only [List.getElem?_map, List.getElem?_eq_getElem hi, Option.map_some,
          Option.some.injEq] at hget
        exact hget
      have hpad : PNP.NearMaxCircuitAndLinearBounds.padInput C.varCount z = z := by
        simpa [PNP.NearMaxCircuitAndLinearBounds.padInput, hvc, ← hzl] using
          PNP.OracleCircuit.lookup_range z
      dsimp only [B2Circuit.eval, b2OfPureCircuit]
      rw [hpad, evalB2Gates_map_pure]
      cases ho : C.out with
      | const b => simpa [PureCircuit.eval, PureOut.eval, B2Out.eval, ho] using hev_z
      | wire idx neg =>
          simpa [PureCircuit.eval, PureOut.eval, B2Out.eval, ho, lookup_eq_getD] using hev_z

/-! ### Exact Mixed-Radix Prefix-Gate Encoding and Shannon Counting Upper Bound -/

/-- Exact mixed-radix radix per gate: `16 * (n + s) * (n + s)`. -/
def gateRadix (n s : Nat) : Nat := 16 * (n + s) * (n + s)

/-- Exact mixed-radix code-space bound `M(n, s) = (2 + 2 * (n + s)) * (16 * (n + s)^2)^s`
for `n`-input `PureCircuit`s of size `≤ s`. -/
def circuitCodeBound (n s : Nat) : Nat :=
  (2 + 2 * (n + s)) * (gateRadix n s) ^ s

/-- `circuitCodeBound n s` is strictly positive whenever `0 < n + s` or `s = 0`. -/
theorem circuitCodeBound_pos (n s : Nat) (h : 0 < n + s ∨ s = 0) :
    0 < circuitCodeBound n s := by
  unfold circuitCodeBound gateRadix
  rcases h with hpos | rfl
  · exact Nat.mul_pos (by omega) (Nat.pow_pos (by nlinarith))
  · simp

/-- Pad a `PureCircuit` of size `≤ s` to exact gate count `s` by appending dummy constant-`false`
gates (preserving evaluation and well-formedness when `0 < n`). -/
def PureCircuit.padTo (C : PureCircuit) (s : Nat) : PureCircuit where
  varCount := C.varCount
  gates := C.gates ++ List.replicate (s - C.gates.length) ⟨0, 0, 0⟩
  out := C.out

/-- Padding preserves evaluation for every well-formed circuit. -/
theorem PureCircuit.padTo_eval (C : PureCircuit) (hwf : C.WellFormed) (s : Nat) (z : Word)
    (hz : z.length = C.varCount) :
    (C.padTo s).eval z = C.eval z := by
  simp only [PureCircuit.eval, PureCircuit.padTo, evalPureGates_append]
  cases ho : C.out with
  | const b => rfl
  | wire idx neg =>
      have hidx : idx < C.varCount + C.gates.length := by
        have := hwf.2; simpa [ho] using this
      have hlen : idx < (evalPureGates C.gates z).length := by
        rw [evalPureGates_length, hz]; exact hidx
      simp only [PureOut.eval]
      rw [evalPureGates_getD_prefix _ _ hlen]

/-- Encode a `PureOut` into a natural number `< 2 + 2 * W`. -/
def encodePureOut : PureOut → Nat
  | .const false => 0
  | .const true => 1
  | .wire idx false => 2 + 2 * idx
  | .wire idx true => 3 + 2 * idx

/-- Decode a natural number into a `PureOut`. -/
def decodePureOut (code : Nat) : PureOut :=
  if code = 0 then .const false
  else if code = 1 then .const true
  else .wire ((code - 2) / 2) (decide ((code - 2) % 2 = 1))

/-- Exact round-trip decoding of `encodePureOut`. -/
theorem decodePureOut_encodePureOut (o : PureOut) : decodePureOut (encodePureOut o) = o := by
  cases o with
  | const b => cases b <;> rfl
  | wire idx neg =>
      cases neg with
      | false =>
          simp only [encodePureOut, decodePureOut]
          have h1 : ¬ 2 + 2 * idx = 1 := by omega
          simp [h1]
      | true =>
          simp only [encodePureOut, decodePureOut]
          have h1 : ¬ 3 + 2 * idx = 1 := by omega
          have hdiv : (3 + 2 * idx - 2) / 2 = idx := by omega
          have hmod : (3 + 2 * idx - 2) % 2 = 1 := by omega
          simp [h1, hdiv, hmod]

/-- Range bound on `encodePureOut`. -/
theorem encodePureOut_lt {W : Nat} {o : PureOut}
    (ho : match o with | .const _ => True | .wire idx _ => idx < W) :
    encodePureOut o < 2 + 2 * W := by
  cases o with
  | const b => cases b <;> (simp only [encodePureOut]; omega)
  | wire idx neg =>
      simp only at ho
      cases neg <;> (simp only [encodePureOut]; omega)

/-- Encode a single `PureGate` in mixed radix `(16, W, W)`. -/
def encodePureGate (W : Nat) (g : PureGate) : Nat :=
  g.op + 16 * (g.lhs + W * g.rhs)

/-- Decode a single `PureGate` from its mixed-radix code `< 16 * W * W`. -/
def decodePureGate (W code : Nat) : PureGate :=
  let op := code % 16
  let q := code / 16
  let lhs := q % W
  let rhs := q / W
  ⟨op, lhs, rhs⟩

/-- Exact round-trip decoding of `encodePureGate`. -/
theorem decodePureGate_encodePureGate {W : Nat} {g : PureGate}
    (hop : g.op < 16) (hl : g.lhs < W) (hr : g.rhs < W) :
    decodePureGate W (encodePureGate W g) = g := by
  rcases g with ⟨op, lhs, rhs⟩
  simp only [decodePureGate, encodePureGate] at hop hl hr ⊢
  have h1 : (op + 16 * (lhs + W * rhs)) % 16 = op := by omega
  have h2 : (op + 16 * (lhs + W * rhs)) / 16 = lhs + W * rhs := by omega
  have h3 : (lhs + W * rhs) % W = lhs := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hl]
  have h4 : (lhs + W * rhs) / W = rhs := by
    have hW : 0 < W := by omega
    rw [Nat.add_mul_div_left _ _ hW, Nat.div_eq_of_lt hl, Nat.zero_add]
  simp [h1, h2, h3, h4]

/-- Range bound on `encodePureGate`. -/
theorem encodePureGate_lt {W : Nat} {g : PureGate}
    (hop : g.op < 16) (hl : g.lhs < W) (hr : g.rhs < W) :
    encodePureGate W g < 16 * W * W := by
  unfold encodePureGate
  have h1 : g.lhs + W * g.rhs < W * W := by
    have hW : W * g.rhs + W ≤ W * W := by
      have := Nat.mul_le_mul_left W hr
      simpa [Nat.mul_add] using this
    omega
  have : 16 * (g.lhs + W * g.rhs) + 16 ≤ 16 * (W * W) := by
    have := Nat.mul_le_mul_left 16 h1
    omega
  rw [Nat.mul_assoc]
  omega

/-- Mixed-radix encoding of a gate list plus output code. -/
def encodePureGates (W : Nat) (outCode : Nat) : List PureGate → Nat
  | [] => outCode
  | g :: gs => encodePureGate W g + (16 * W * W) * encodePureGates W outCode gs

/-- Mixed-radix decoding of `s` gates and the remaining output code. -/
def decodePureGates (W : Nat) : Nat → Nat → List PureGate × Nat
  | 0, code => ([], code)
  | s + 1, code =>
      let R := 16 * W * W
      let g := decodePureGate W (code % R)
      let (gs, outCode) := decodePureGates W s (code / R)
      (g :: gs, outCode)

/-- Exact round-trip decoding of `encodePureGates`. -/
theorem decodePureGates_encodePureGates (W outCode : Nat) (gs : List PureGate)
    (hgs : ∀ g ∈ gs, g.op < 16 ∧ g.lhs < W ∧ g.rhs < W) :
    decodePureGates W gs.length (encodePureGates W outCode gs) = (gs, outCode) := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
      have hg := hgs g List.mem_cons_self
      have hlt : encodePureGate W g < 16 * W * W := encodePureGate_lt hg.1 hg.2.1 hg.2.2
      have hR : 0 < 16 * W * W := Nat.lt_of_le_of_lt (Nat.zero_le _) hlt
      simp only [List.length_cons, decodePureGates, encodePureGates]
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt,
        decodePureGate_encodePureGate hg.1 hg.2.1 hg.2.2,
        Nat.add_mul_div_left _ _ hR, Nat.div_eq_of_lt hlt, Nat.zero_add]
      rw [ih (fun g' hg' => hgs g' (List.mem_cons_of_mem g hg'))]

/-- Range bound on `encodePureGates`. -/
theorem encodePureGates_lt (W outCode B : Nat) (hout : outCode < B) (gs : List PureGate)
    (hgs : ∀ g ∈ gs, g.op < 16 ∧ g.lhs < W ∧ g.rhs < W) :
    encodePureGates W outCode gs < B * (16 * W * W) ^ gs.length := by
  induction gs with
  | nil => simpa [encodePureGates] using hout
  | cons g gs ih =>
      have hg := hgs g List.mem_cons_self
      have hlt : encodePureGate W g < 16 * W * W := encodePureGate_lt hg.1 hg.2.1 hg.2.2
      have ih' := ih (fun g' hg' => hgs g' (List.mem_cons_of_mem g hg'))
      simp only [encodePureGates, List.length_cons, Nat.pow_succ]
      set R := 16 * W * W
      have hstep : encodePureGate W g + R * encodePureGates W outCode gs <
          R * (encodePureGates W outCode gs + 1) := by
        rw [Nat.mul_add, Nat.mul_one]; omega
      have hle : R * (encodePureGates W outCode gs + 1) ≤ R * (B * R ^ gs.length) :=
        Nat.mul_le_mul_left R ih'
      have heq : R * (B * R ^ gs.length) = B * (R ^ gs.length * R) := by ring
      omega

/-- Encode a padded `n`-input `PureCircuit` of size `≤ s` into a code `< circuitCodeBound n s`. -/
def encodePureCircuit (n s : Nat) (C : PureCircuit) : Nat :=
  encodePureGates (n + s) (encodePureOut C.out) (C.padTo s).gates

/-- Decode a code into a `PureCircuit` of `n` inputs and `s` gates. -/
def decodePureCircuit (n s code : Nat) : PureCircuit :=
  let (gs, outCode) := decodePureGates (n + s) s code
  ⟨n, gs, decodePureOut outCode⟩

/-- Direct iterative circuit-code evaluator matching `(decodePureCircuit n s code).eval z`. -/
def evalCircuitCodeLoop (W : Nat) : Nat → Nat → Word → Nat × Word
  | 0, rem, vals => (rem, vals)
  | s + 1, rem, vals =>
      let R := 16 * W * W
      let gc := rem % R
      let op := gc % 16
      let q := gc / 16
      let lhs := q % W
      let rhs := q / W
      let a := vals.getD lhs false
      let b := vals.getD rhs false
      evalCircuitCodeLoop W s (rem / R) (vals ++ [evalPureOp op a b])

/-- Direct iterative evaluation of circuit code `code` on input `z`. -/
def evalCircuitCode (n s code : Nat) (z : Word) : Bool :=
  let (outCode, vals) := evalCircuitCodeLoop (n + s) s code z
  (decodePureOut outCode).eval vals

private theorem evalCircuitCodeLoop_eq (W : Nat) :
    ∀ (s rem : Nat) (vals : Word),
      evalCircuitCodeLoop W s rem vals =
        ((decodePureGates W s rem).2, evalPureGates (decodePureGates W s rem).1 vals)
  | 0, _, _ => rfl
  | s + 1, rem, vals => by
      simp only [evalCircuitCodeLoop, decodePureGates, decodePureGate, evalPureGates]
      exact evalCircuitCodeLoop_eq W s (rem / (16 * W * W)) _

/-- `evalCircuitCode n s code z` agrees identically with `(decodePureCircuit n s code).eval z`. -/
theorem evalCircuitCode_eq_decode (n s code : Nat) (z : Word) :
    evalCircuitCode n s code z = (decodePureCircuit n s code).eval z := by
  simp only [evalCircuitCode, decodePureCircuit, PureCircuit.eval, evalCircuitCodeLoop_eq]

/-- Exact round-trip injectivity: `decodePureCircuit n s (encodePureCircuit n s C) = C.padTo s`
for every well-formed `n`-input circuit `C` of size `≤ s` (with `0 < n + s`). -/
theorem decode_encodePureCircuit {n s : Nat} {C : PureCircuit}
    (hwf : C.WellFormed) (hvc : C.varCount = n) (hsz : C.size ≤ s) (hns : 0 < n + s) :
    decodePureCircuit n s (encodePureCircuit n s C) = C.padTo s := by
  have hlen : (C.padTo s).gates.length = s := by
    simp only [PureCircuit.padTo, List.length_append, List.length_replicate]
    dsimp only [PureCircuit.size] at hsz; omega
  have hgs : ∀ g ∈ (C.padTo s).gates, g.op < 16 ∧ g.lhs < n + s ∧ g.rhs < n + s := by
    intro g hg
    simp only [PureCircuit.padTo, List.mem_append, List.mem_replicate] at hg
    rcases hg with hg | ⟨_, rfl⟩
    · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hg
      have hwfj := hwf.1 j hj
      dsimp only [PureCircuit.size] at hsz
      rw [hvc] at hwfj
      exact ⟨hwfj.1, by omega, by omega⟩
    · exact ⟨by decide, hns, hns⟩
  have hdec := decodePureGates_encodePureGates (n + s) (encodePureOut C.out) (C.padTo s).gates hgs
  rw [hlen] at hdec
  dsimp only [decodePureCircuit, encodePureCircuit]
  rw [hdec]
  simp only [decodePureOut_encodePureOut, PureCircuit.padTo, hvc]

/-- Exact code-range bound: `encodePureCircuit n s C < circuitCodeBound n s`. -/
theorem encodePureCircuit_lt {n s : Nat} {C : PureCircuit}
    (hwf : C.WellFormed) (hvc : C.varCount = n) (hsz : C.size ≤ s) (hns : 0 < n + s) :
    encodePureCircuit n s C < circuitCodeBound n s := by
  have hlen : (C.padTo s).gates.length = s := by
    simp only [PureCircuit.padTo, List.length_append, List.length_replicate]
    dsimp only [PureCircuit.size] at hsz; omega
  have hgs : ∀ g ∈ (C.padTo s).gates, g.op < 16 ∧ g.lhs < n + s ∧ g.rhs < n + s := by
    intro g hg
    simp only [PureCircuit.padTo, List.mem_append, List.mem_replicate] at hg
    rcases hg with hg | ⟨_, rfl⟩
    · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hg
      have hwfj := hwf.1 j hj
      dsimp only [PureCircuit.size] at hsz
      rw [hvc] at hwfj
      exact ⟨hwfj.1, by omega, by omega⟩
    · exact ⟨by decide, hns, hns⟩
  have hout : encodePureOut C.out < 2 + 2 * (n + s) := by
    apply encodePureOut_lt
    have hwo := hwf.2
    cases ho : C.out with
    | const _ => trivial
    | wire idx neg =>
        rw [ho] at hwo
        dsimp only [PureCircuit.size] at hsz
        omega
  have hlt := encodePureGates_lt (n + s) (encodePureOut C.out) (2 + 2 * (n + s)) hout
    (C.padTo s).gates hgs
  rw [hlen] at hlt
  exact hlt

/-- Truth table computed by circuit code `code` on `wordsOfLen n`. -/
def circuitCodeTable (n s code : Nat) : Word :=
  (wordsOfLen n).map (evalCircuitCode n s code)

/-- `circuitCodeTable n s code` has length `2 ^ n`. -/
@[simp] theorem circuitCodeTable_length (n s code : Nat) :
    (circuitCodeTable n s code).length = 2 ^ n := by
  simp [circuitCodeTable, wordsOfLen_length]

/-- Every truth table satisfying `IsCircuitSizeAtMost n s T` is realized by some code
`code < circuitCodeBound n s`. -/
theorem exists_code_of_isCircuitSizeAtMost {n s : Nat} {T : Word}
    (hns : 0 < n + s) (h : IsCircuitSizeAtMost n s T) :
    ∃ code < circuitCodeBound n s, circuitCodeTable n s code = T := by
  rcases h with ⟨C, hwf, hvc, hsz, rfl⟩
  refine ⟨encodePureCircuit n s C, encodePureCircuit_lt hwf hvc hsz hns, ?_⟩
  simp only [circuitCodeTable, PureCircuit.truthTable, hvc]
  apply List.map_congr_left
  intro z hz
  have hzl := (mem_wordsOfLen_iff n z).mp hz
  rw [evalCircuitCode_eq_decode, decode_encodePureCircuit hwf hvc hsz hns]
  exact C.padTo_eval hwf s z (by rw [hvc]; exact hzl)

/-- Explicit duplicate-free list of all `2 ^ n`-bit truth tables realized by codes `< circuitCodeBound n s`. -/
def CircuitSizeSlice (n s : Nat) : List Word :=
  (wordsOfLen (2 ^ n)).filter fun T =>
    ((List.range (circuitCodeBound n s)).map (circuitCodeTable n s)).contains T

/-- `CircuitSizeSlice n s` is duplicate-free. -/
theorem circuitSizeSlice_nodup (n s : Nat) : (CircuitSizeSlice n s).Nodup :=
  (wordsOfLen_nodup (2 ^ n)).filter _

/-- Every truth table satisfying `IsCircuitSizeAtMost n s T` belongs to `CircuitSizeSlice n s`. -/
theorem mem_circuitSizeSlice_of_isCircuitSizeAtMost {n s : Nat} {T : Word}
    (hns : 0 < n + s) (h : IsCircuitSizeAtMost n s T) :
    T ∈ CircuitSizeSlice n s := by
  obtain ⟨code, hcode, rfl⟩ := exists_code_of_isCircuitSizeAtMost hns h
  simp only [CircuitSizeSlice, List.mem_filter, mem_wordsOfLen_iff, circuitCodeTable_length,
    List.contains_eq_mem, decide_eq_true_eq, List.mem_map, List.mem_range]
  exact ⟨trivial, code, hcode, rfl⟩

private theorem nodup_length_le_of_subset {α : Type} [DecidableEq α] :
    ∀ {xs ys : List α}, xs.Nodup → (∀ x ∈ xs, x ∈ ys) → xs.length ≤ ys.length
  | [], _, _, _ => Nat.zero_le _
  | x :: xs, ys, hnd, hsub => by
      obtain ⟨hx_not, hxs_nd⟩ := List.nodup_cons.mp hnd
      have hx_mem : x ∈ ys := hsub x List.mem_cons_self
      have hlen_er : (ys.erase x).length + 1 = ys.length := by
        have := List.length_erase_of_mem hx_mem
        have hpos : 0 < ys.length := List.length_pos_of_mem hx_mem
        omega
      have hsub' : ∀ y ∈ xs, y ∈ ys.erase x := by
        intro y hy
        have hne : y ≠ x := fun h => hx_not (h ▸ hy)
        exact (List.mem_erase_of_ne hne).mpr (hsub y (List.mem_cons_of_mem x hy))
      have ih := nodup_length_le_of_subset hxs_nd hsub'
      simp only [List.length_cons]
      omega

/-- **Exact Shannon Circuit-Counting Upper Bound (`circuit_counting_upper_bound`):**
The number of distinct `n`-variable Boolean truth tables realized by circuits of size `≤ s`
is bounded above by `circuitCodeBound n s`. -/
theorem circuit_counting_upper_bound (n s : Nat) :
    (CircuitSizeSlice n s).length ≤ circuitCodeBound n s := by
  have hsub : ∀ T ∈ CircuitSizeSlice n s,
      T ∈ (List.range (circuitCodeBound n s)).map (circuitCodeTable n s) := by
    intro T hT
    simp only [CircuitSizeSlice, List.mem_filter, List.contains_eq_mem, decide_eq_true_eq] at hT
    exact hT.2
  have hle := nodup_length_le_of_subset (circuitSizeSlice_nodup n s) hsub
  simpa only [List.length_map, List.length_range] using hle

/-! ### Constructive Shannon-Counting Density Engine (`lutz92_shannon_tail_decay`) -/

private theorem nat_le_two_pow_sub_two : ∀ n : Nat, 4 ≤ n → n ≤ 2 ^ (n - 2)
  | 0, h | 1, h | 2, h | 3, h => by omega
  | 4, _ => by decide
  | n + 1, h => by
      by_cases h4 : 4 ≤ n
      · have ih := nat_le_two_pow_sub_two n h4
        have heq : n + 1 - 2 = (n - 2) + 1 := by omega
        rw [heq, Nat.pow_succ, Nat.mul_two]
        omega
      · have : n + 1 = 4 := by omega
        rw [this]; decide

private theorem two_mul_le_two_pow_sub_two : ∀ m : Nat, 6 ≤ m → 2 * m ≤ 2 ^ (m - 2)
  | 0, h | 1, h | 2, h | 3, h | 4, h | 5, h => by omega
  | 6, _ => by decide
  | m + 1, h => by
      by_cases h6 : 6 ≤ m
      · have ih := two_mul_le_two_pow_sub_two m h6
        have heq : m + 1 - 2 = (m - 2) + 1 := by omega
        rw [heq, Nat.pow_succ, Nat.mul_two]; omega
      · have : m + 1 = 6 := by omega
        rw [this]; decide

/-- Exact arithmetic core of Shannon tail decay: for every `n ≥ 5` and every `s ≤ 2 ^ n / (4 * n)`,
`circuitCodeBound n s ≤ 2 ^ (2 ^ n - 2 ^ (n - 2))`. -/
theorem circuitCodeBound_le_two_pow_sub_quarter {n s : Nat}
    (hn : 5 ≤ n) (hs : s ≤ 2 ^ n / (4 * n)) :
    circuitCodeBound n s ≤ 2 ^ (2 ^ n - 2 ^ (n - 2)) := by
  have h4ns : 4 * n * s ≤ 2 ^ n :=
    Nat.le_trans (Nat.mul_le_mul_left (4 * n) hs) (Nat.mul_div_le (2 ^ n) (4 * n))
  have hn_pow : n ≤ 2 ^ (n - 2) := nat_le_two_pow_sub_two n (by omega)
  have h2pow_split : 2 ^ n = 4 * 2 ^ (n - 2) := by
    have heq : n = (n - 2) + 2 := by omega
    conv_lhs => rw [heq, Nat.pow_add]
    ring
  have hns_le : n + s ≤ 2 ^ (n - 2) := by
    by_cases hs0 : s = 0
    · subst hs0; simpa using hn_pow
    · have h4s : 4 * 5 * s ≤ 2 ^ n := Nat.le_trans (Nat.mul_le_mul_right s (by omega)) h4ns
      have hs_le : 5 * s ≤ 2 ^ (n - 2) := by omega
      by_cases hn6 : 6 ≤ n
      · have hn_half := two_mul_le_two_pow_sub_two n hn6
        omega
      · have hn5 : n = 5 := by omega
        subst hn5
        have hs1 : s ≤ 1 := hs
        omega
  have hhead : 2 + 2 * (n + s) ≤ 2 ^ n := by
    have hpos : 1 ≤ 2 ^ (n - 2) := Nat.one_le_two_pow
    omega
  have hbase : gateRadix n s ≤ 2 ^ (2 * n) := by
    unfold gateRadix
    have hmul : (n + s) * (n + s) ≤ 2 ^ (n - 2) * 2 ^ (n - 2) :=
      Nat.mul_le_mul hns_le hns_le
    calc 16 * (n + s) * (n + s)
        = 16 * ((n + s) * (n + s)) := by ring
      _ ≤ 16 * (2 ^ (n - 2) * 2 ^ (n - 2)) := Nat.mul_le_mul_left 16 hmul
      _ = 2 ^ (4 + (n - 2) + (n - 2)) := by
            rw [Nat.pow_add, Nat.pow_add]; norm_num; ring
      _ = 2 ^ (2 * n) := by
            congr 1; omega
  have hprod : circuitCodeBound n s ≤ 2 ^ (n + 2 * n * s) := by
    unfold circuitCodeBound
    rw [Nat.pow_add]
    refine Nat.mul_le_mul hhead ?_
    calc (gateRadix n s) ^ s
        ≤ (2 ^ (2 * n)) ^ s := Nat.pow_le_pow_left hbase s
      _ = 2 ^ (2 * n * s) := by rw [← Nat.pow_mul]
  have hexp : n + 2 * n * s ≤ 2 ^ n - 2 ^ (n - 2) := by
    have hdbl : 2 * (2 * n * s) = 4 * n * s := by ring
    have h2ns : 2 * n * s ≤ 2 * 2 ^ (n - 2) := by omega
    omega
  exact Nat.le_trans hprod (Nat.pow_le_pow_right (by omega) hexp)

/-- **Constructive Shannon-Counting Density Engine (`lutz92_shannon_tail_decay`):**
For any rational threshold `p / q ≤ 1 / 4` (`0 < q`, `4 * p ≤ q`) and every `n ≥ 5`,
at most a `2^{-2^{n-2}}` fraction of all `2^{2^n}` truth tables on `{0, 1}^n` have
`PureCircuit` size `≤ (p * 2 ^ n) / (q * n)`. -/
theorem lutz92_shannon_tail_decay {p q n s : Nat}
    (hq : 0 < q) (halpha : 4 * p ≤ q) (hn : 5 ≤ n) (hs : s ≤ (p * 2 ^ n) / (q * n)) :
    (CircuitSizeSlice n s).length * 2 ^ (2 ^ (n - 2)) ≤ 2 ^ (2 ^ n) ∧
    ((CircuitSizeSlice n s).length : ℚ) / (2 ^ (2 ^ n) : ℚ) ≤
      1 / (2 ^ (2 ^ (n - 2)) : ℚ) := by
  have hs' : s ≤ 2 ^ n / (4 * n) := by
    have hqns : q * n * s ≤ p * 2 ^ n :=
      Nat.le_trans (Nat.mul_le_mul_left (q * n) hs) (Nat.mul_div_le (p * 2 ^ n) (q * n))
    have h4qns : q * (4 * n * s) ≤ q * 2 ^ n := by
      have h1 : 4 * (q * n * s) ≤ 4 * (p * 2 ^ n) := Nat.mul_le_mul_left 4 hqns
      have h2 : 4 * (p * 2 ^ n) ≤ q * 2 ^ n := by
        calc 4 * (p * 2 ^ n) = (4 * p) * 2 ^ n := by ring
          _ ≤ q * 2 ^ n := Nat.mul_le_mul_right _ halpha
      have heq : q * (4 * n * s) = 4 * (q * n * s) := by ring
      omega
    have h4ns : 4 * n * s ≤ 2 ^ n := Nat.le_of_mul_le_mul_left h4qns hq
    exact (Nat.le_div_iff_mul_le (by omega : 0 < 4 * n)).mpr (by simpa [Nat.mul_comm] using h4ns)
  have hcb := circuitCodeBound_le_two_pow_sub_quarter hn hs'
  have hcnt := Nat.le_trans (circuit_counting_upper_bound n s) hcb
  have hsub : 2 ^ (n - 2) ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) (by omega)
  have hnat : (CircuitSizeSlice n s).length * 2 ^ (2 ^ (n - 2)) ≤ 2 ^ (2 ^ n) := by
    calc (CircuitSizeSlice n s).length * 2 ^ (2 ^ (n - 2))
        ≤ 2 ^ (2 ^ n - 2 ^ (n - 2)) * 2 ^ (2 ^ (n - 2)) := Nat.mul_le_mul_right _ hcnt
      _ = 2 ^ (2 ^ n - 2 ^ (n - 2) + 2 ^ (n - 2)) := (Nat.pow_add _ _ _).symm
      _ = 2 ^ (2 ^ n) := by rw [Nat.sub_add_cancel hsub]
  refine ⟨hnat, ?_⟩
  have hpos1 : (0 : ℚ) < (2 ^ (2 ^ n) : ℚ) := by positivity
  have hpos2 : (0 : ℚ) < (2 ^ (2 ^ (n - 2)) : ℚ) := by positivity
  rw [div_le_div_iff₀ hpos1 hpos2, one_mul]
  exact_mod_cast hnat

/-- Elementary quadratic-vs-exponential domination: `q * q ≤ 2 ^ q` for every `q ≥ 4`. -/
theorem sq_le_two_pow_of_four_le : ∀ q : Nat, 4 ≤ q → q * q ≤ 2 ^ q
  | 0, h | 1, h | 2, h | 3, h => by omega
  | 4, _ => by decide
  | q + 1, h => by
      by_cases h4 : 4 ≤ q
      · have ih := sq_le_two_pow_of_four_le q h4
        have hstep : (q + 1) * (q + 1) ≤ 2 * (q * q) := by nlinarith
        rw [Nat.pow_succ, Nat.mul_two]
        omega
      · have : q + 1 = 4 := by omega
        rw [this]; decide

/-- General polynomial-vs-exponential domination: for any `C, d : Nat`, there exists `M` such that
`C * (n + 1) ^ d ≤ 2 ^ n` for all `n ≥ M`. -/
theorem exists_const_poly_le_two_pow (C d : Nat) :
    ∃ M : Nat, ∀ n : Nat, M ≤ n → C * (n + 1) ^ d ≤ 2 ^ n := by
  let K : Nat := d + 2
  let Q : Nat := max 4 (max (2 * K) C)
  refine ⟨K * Q, fun n hn => ?_⟩
  let q : Nat := n / K
  have hKpos : 0 < K := by omega
  have hQq : Q ≤ q := (Nat.le_div_iff_mul_le hKpos).mpr (by simpa [Nat.mul_comm] using hn)
  have h4q : 4 ≤ q := le_trans (le_max_left _ _) hQq
  have h2Kq : 2 * K ≤ q := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hQq
  have hCq : C ≤ q := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hQq
  have hlt : n < K * (q + 1) := by
    have := Nat.lt_mul_div_succ n hKpos
    simpa [q, Nat.mul_comm] using this
  have hsq : q * q ≤ 2 ^ q := sq_le_two_pow_of_four_le q h4q
  have hn1 : n + 1 ≤ 2 ^ q := by
    have h1 : n + 1 ≤ K * (q + 1) := hlt
    have h2 : K * (q + 1) ≤ 2 * K * q := by nlinarith
    have h3 : 2 * K * q ≤ q * q := Nat.mul_le_mul_right q h2Kq
    exact le_trans (le_trans h1 (le_trans h2 h3)) hsq
  have hCpow : C ≤ 2 ^ q := le_trans hCq (le_trans (Nat.le_mul_self q) hsq)
  have hKq_le : K * q ≤ n := by
    have := Nat.mul_div_le n K
    simpa [q] using this
  calc C * (n + 1) ^ d
      ≤ 2 ^ q * (2 ^ q) ^ d := Nat.mul_le_mul hCpow (Nat.pow_le_pow_left hn1 d)
    _ = 2 ^ (q + q * d) := by rw [← Nat.pow_mul, ← Nat.pow_add]
    _ ≤ 2 ^ (K * q) := Nat.pow_le_pow_right (by omega) (by dsimp only [K]; nlinarith)
    _ ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) hKq_le

/-- Explicit polynomial-vs-threshold domination: for any `c, k : Nat`, there exists `N₀ ≥ 5` such
that `c * (n + 1) ^ k ≤ 2 ^ n / (4 * n)` for all `n ≥ N₀`. -/
theorem exists_poly_le_quarter_shannon (c k : Nat) :
    ∃ N₀ : Nat, 5 ≤ N₀ ∧ ∀ n : Nat, N₀ ≤ n → c * (n + 1) ^ k ≤ 2 ^ n / (4 * n) := by
  obtain ⟨M, hM⟩ := exists_const_poly_le_two_pow (4 * c) (k + 1)
  refine ⟨max 5 M, le_max_left _ _, fun n hn => ?_⟩
  have h5 : 5 ≤ n := le_trans (le_max_left _ _) hn
  have hMn : M ≤ n := le_trans (le_max_right _ _) hn
  have hdom : 4 * c * (n + 1) ^ (k + 1) ≤ 2 ^ n := hM n hMn
  have hmul : c * (n + 1) ^ k * (4 * n) ≤ 2 ^ n := by
    have hn_le : n ≤ n + 1 := Nat.le_succ n
    calc c * (n + 1) ^ k * (4 * n)
        = 4 * c * ((n + 1) ^ k * n) := by ring
      _ ≤ 4 * c * ((n + 1) ^ k * (n + 1)) :=
          Nat.mul_le_mul_left (4 * c) (Nat.mul_le_mul_left _ hn_le)
      _ = 4 * c * (n + 1) ^ (k + 1) := by rw [Nat.pow_succ]
      _ ≤ 2 ^ n := hdom
  exact (Nat.le_div_iff_mul_le (by omega : 0 < 4 * n)).mpr hmul

/-- Every polynomial-size infinitely-often class `i.o.-P/poly` is contained in
`i.o.-SIZE(2^n / (4 * n))`. -/
theorem ioPPolyClass_subset_quarter_shannon :
    IOPPolyClass ⊆ IOSizeClass (fun n => 2 ^ n / (4 * n)) := by
  rintro A ⟨c, k, hA⟩
  obtain ⟨N₀, _, hdom⟩ := exists_poly_le_quarter_shannon c k
  exact ioSizeClass_mono_eventually ⟨N₀, hdom⟩ hA

/-! ## Section 3: Bit-Charged First-Order `WordProg` Machine and Concrete Complexity Classes -/

/-- First-order runtime values of the concrete clocked word machine. -/
inductive Val where
  -- Boolean value.
  | bool (b : Bool)
  -- Natural number stored in exact binary representation.
  | nat (n : Nat)
  -- Binary string `List Bool`.
  | word (w : Word)
  -- Ordered pair of values.
  | pair (a b : Val)
  deriving DecidableEq, Repr

/-- Extract a Boolean payload from a `Val` (defaulting to `false`). -/
def Val.asBool : Val → Bool
  | .bool b => b
  | _ => false

/-- Extract a natural-number payload from a `Val` (defaulting to `0`). -/
def Val.asNat : Val → Nat
  | .nat n => n
  | _ => 0

/-- Extract a binary-word payload from a `Val` (defaulting to `[]`). -/
def Val.asWord : Val → Word
  | .word w => w
  | _ => []

/-- Extract the first component of a pair `Val`. -/
def Val.fstVal : Val → Val
  | .pair a _ => a
  | _ => .nat 0

/-- Extract the second component of a pair `Val`. -/
def Val.sndVal : Val → Val
  | .pair _ b => b
  | _ => .nat 0

/-- Exact bit-length cost of a `Val`. -/
def valSize : Val → Nat
  | .bool _ => 1
  | .nat n => Nat.size n + 1
  | .word w => w.length + 1
  | .pair a b => valSize a + valSize b + 1

/-- Every value has strictly positive bit-size (`1 ≤ valSize v`). -/
theorem valSize_pos (v : Val) : 1 ≤ valSize v := by
  cases v <;> simp [valSize]

/-- Total bit-size of a live environment frame. -/
def envSize : List Val → Nat
  | [] => 0
  | v :: vs => valSize v + envSize vs

/-- Elementary unary operations of `WordProg`. -/
inductive UnOp where
  -- Boolean negation.
  | notB
  -- Length of a binary word.
  | wordLen
  -- Length-lexicographic encoding `wordToNat`.
  | wordToNatOp
  -- Length-lexicographic decoding `natToWord`.
  | natToWordOp
  -- Floor base-2 logarithm `Nat.log 2`.
  | log2Nat
  -- Power of two `2 ^ n` (charged `n + 2` in both time and space).
  | pow2Nat
  -- Last bit of a binary word (default `false`).
  | lastBit
  -- First projection of a pair.
  | fstOp
  -- Second projection of a pair.
  | sndOp
  deriving DecidableEq, Repr

/-- Elementary binary operations of `WordProg`. -/
inductive BinOp where
  -- Natural addition.
  | addN
  -- Truncated natural subtraction.
  | subN
  -- Natural multiplication.
  | mulN
  -- Natural division.
  | divN
  -- Natural remainder.
  | modN
  -- Natural less-or-equal comparison.
  | leN
  -- Natural strict less-than comparison.
  | ltN
  -- Structural equality test.
  | eqVal
  -- Boolean conjunction.
  | andB
  -- Boolean disjunction.
  | orB
  -- Boolean exclusive-or.
  | xorB
  -- Prepend a bit to a word.
  | consBit
  -- Append a bit to a word.
  | snocBit
  -- Read bit `i` of a word (default `false`).
  | getBit
  -- Prefix of a word (`List.take`).
  | takeW
  -- Suffix of a word (`List.drop`).
  | dropW
  -- Word concatenation (`List.append`).
  | appendW
  -- Bit test `n.testBit i`.
  | testBitN
  deriving DecidableEq, Repr

/-- Apply a unary primitive to a runtime `Val`. -/
def applyUnOp : UnOp → Val → Val
  | .notB, v => .bool (!v.asBool)
  | .wordLen, v => .nat v.asWord.length
  | .wordToNatOp, v => .nat (wordToNat v.asWord)
  | .natToWordOp, v => .word (natToWord v.asNat)
  | .log2Nat, v => .nat (Nat.log 2 v.asNat)
  | .pow2Nat, v => .nat (2 ^ v.asNat)
  | .lastBit, v => .bool (v.asWord.getLastD false)
  | .fstOp, v => v.fstVal
  | .sndOp, v => v.sndVal

/-- Apply a binary primitive to two runtime `Val`s. -/
def applyBinOp : BinOp → Val → Val → Val
  | .addN, a, b => .nat (a.asNat + b.asNat)
  | .subN, a, b => .nat (a.asNat - b.asNat)
  | .mulN, a, b => .nat (a.asNat * b.asNat)
  | .divN, a, b => .nat (a.asNat / b.asNat)
  | .modN, a, b => .nat (a.asNat % b.asNat)
  | .leN, a, b => .bool (decide (a.asNat ≤ b.asNat))
  | .ltN, a, b => .bool (decide (a.asNat < b.asNat))
  | .eqVal, a, b => .bool (decide (a = b))
  | .andB, a, b => .bool (a.asBool && b.asBool)
  | .orB, a, b => .bool (a.asBool || b.asBool)
  | .xorB, a, b => .bool (xor a.asBool b.asBool)
  | .consBit, a, b => .word (a.asBool :: b.asWord)
  | .snocBit, a, b => .word (a.asWord ++ [b.asBool])
  | .getBit, a, b => .bool (a.asWord.getD b.asNat false)
  | .takeW, a, b => .word (a.asWord.take b.asNat)
  | .dropW, a, b => .word (a.asWord.drop b.asNat)
  | .appendW, a, b => .word (a.asWord ++ b.asWord)
  | .testBitN, a, b => .bool (a.asNat.testBit b.asNat)

/-- Concrete first-order syntactic program AST with bounded sequential iteration (`forLoop`) and
isolated unary subcalls (`call1`). Every program is finite, countable, total, and bit-charged in
both time and peak workspace. -/
inductive WordProg where
  -- Read variable `i` from the environment frame.
  | var (i : Nat)
  -- Constant Boolean literal.
  | cBool (b : Bool)
  -- Constant natural literal.
  | cNat (n : Nat)
  -- Constant binary-word literal.
  | cWord (w : Word)
  -- Construct a value pair.
  | mkPair (a b : WordProg)
  -- Apply a unary primitive.
  | unOp (op : UnOp) (a : WordProg)
  -- Apply a binary primitive.
  | binOp (op : BinOp) (a b : WordProg)
  -- Conditional branch.
  | ifThenElse (c t e : WordProg)
  -- Local let-binding with sequential workspace reuse.
  | letIn (rhs body : WordProg)
  -- Bounded sequential loop: runs `body` on `acc :: .nat idx :: env` for `idx = 0, …, N - 1`,
  -- summing step times and taking peak space (`max`) across iterations.
  | forLoop (bound init body : WordProg)
  -- Call closed subprogram `sub` on freshly evaluated argument `arg` in isolated frame `[va]`,
  -- retaining the caller's environment on the call stack for peak-space accounting.
  | call1 (sub arg : WordProg)
  deriving DecidableEq, Repr

/-- Helper executing `rem` sequential iterations of a loop step function, summing time and
taking peak space (`max`) across iterations. -/
def execLoop (step : List Val → Val × Nat × Nat) (env : List Val) :
    Nat → Nat → Val → Nat → Nat → Val × Nat × Nat
  | 0, _, acc, tAcc, sAcc => (acc, tAcc, sAcc)
  | rem + 1, idx, acc, tAcc, sAcc =>
      let r := step (acc :: .nat idx :: env)
      execLoop step env rem (idx + 1) r.1 (tAcc + r.2.1 + valSize (.nat idx) + 1) (max sAcc r.2.2)

/-- Total bit-charged evaluator returning `(result, totalTime, peakSpace)`. -/
def execProg : WordProg → List Val → Val × Nat × Nat
  | .var i, env =>
      let v := env.getD i (.nat 0)
      (v, valSize v + 1, envSize env + valSize v)
  | .cBool b, env =>
      let v := Val.bool b
      (v, valSize v + 1, envSize env + valSize v)
  | .cNat n, env =>
      let v := Val.nat n
      (v, valSize v + 1, envSize env + valSize v)
  | .cWord w, env =>
      let v := Val.word w
      (v, valSize v + 1, envSize env + valSize v)
  | .mkPair a b, env =>
      let ra := execProg a env
      let rb := execProg b env
      let v := Val.pair ra.1 rb.1
      (v, ra.2.1 + rb.2.1 + valSize v + 1,
        max ra.2.2 (max (valSize ra.1 + rb.2.2) (envSize env + valSize v)))
  | .unOp op a, env =>
      let ra := execProg a env
      let v := applyUnOp op ra.1
      (v, ra.2.1 + valSize v + 1, max ra.2.2 (envSize env + valSize v))
  | .binOp op a b, env =>
      let ra := execProg a env
      let rb := execProg b env
      let v := applyBinOp op ra.1 rb.1
      (v, ra.2.1 + rb.2.1 + valSize v + 1,
        max ra.2.2 (max (valSize ra.1 + rb.2.2) (envSize env + valSize v)))
  | .ifThenElse c t e, env =>
      let rc := execProg c env
      if rc.1.asBool then
        let rt := execProg t env
        (rt.1, rc.2.1 + rt.2.1 + 1, max rc.2.2 rt.2.2)
      else
        let re := execProg e env
        (re.1, rc.2.1 + re.2.1 + 1, max rc.2.2 re.2.2)
  | .letIn rhs body, env =>
      let rr := execProg rhs env
      let rb := execProg body (rr.1 :: env)
      (rb.1, rr.2.1 + rb.2.1 + 1, max rr.2.2 rb.2.2)
  | .forLoop bound init body, env =>
      let rb := execProg bound env
      let ri := execProg init env
      execLoop (execProg body) env rb.1.asNat 0 ri.1 (rb.2.1 + ri.2.1 + 1) (max rb.2.2 ri.2.2)
  | .call1 sub arg, env =>
      let ra := execProg arg env
      let rr := execProg sub [ra.1]
      (rr.1, ra.2.1 + rr.2.1 + 1, max ra.2.2 (envSize env + rr.2.2))

/-- Output value of executing `p` in environment `env`. -/
def progVal (p : WordProg) (env : List Val) : Val := (execProg p env).1

/-- Total bit-charged execution time of `p` in environment `env`. -/
def progTime (p : WordProg) (env : List Val) : Nat := (execProg p env).2.1

/-- Peak bit-charged workspace of `p` in environment `env`. -/
def progSpace (p : WordProg) (env : List Val) : Nat := (execProg p env).2.2

private theorem execLoop_invariants (step : List Val → Val × Nat × Nat) (env : List Val)
    (hstep : ∀ e,
      valSize (step e).1 ≤ (step e).2.1 ∧
      valSize (step e).1 ≤ (step e).2.2 ∧
      envSize e ≤ (step e).2.2 ∧
      (step e).2.2 ≤ envSize e + (step e).2.1) :
    ∀ (rem idx : Nat) (acc : Val) (tAcc sAcc : Nat),
      valSize acc ≤ tAcc →
      valSize acc ≤ sAcc →
      envSize env ≤ sAcc →
      sAcc ≤ envSize env + tAcc →
      let r := execLoop step env rem idx acc tAcc sAcc
      valSize r.1 ≤ r.2.1 ∧
      valSize r.1 ≤ r.2.2 ∧
      envSize env ≤ r.2.2 ∧
      r.2.2 ≤ envSize env + r.2.1
  | 0, _, acc, tAcc, sAcc, h1, h2, h3, h4 => ⟨h1, h2, h3, h4⟩
  | rem + 1, idx, acc, tAcc, sAcc, h1, h2, h3, h4 => by
      dsimp only [execLoop]
      obtain ⟨hs1, hs2, hs3, hs4⟩ := hstep (acc :: .nat idx :: env)
      have hnv : envSize (acc :: .nat idx :: env) = valSize acc + valSize (.nat idx) + envSize env := by
        simp [envSize, Nat.add_assoc]
      rw [hnv] at hs3 hs4
      refine execLoop_invariants step env hstep rem (idx + 1) _ _ _ ?_ ?_ ?_ ?_
      · omega
      · exact le_trans hs2 (le_max_right _ _)
      · exact le_trans h3 (le_max_left _ _)
      · exact max_le (by omega) (by omega)

/-- **Universal Resource Soundness (`execProg_invariants`):**
For every `WordProg` and every environment `env`, execution satisfies all four bit-accounting laws:
`valSize ≤ time`, `valSize ≤ space`, `envSize ≤ space`, and `space ≤ envSize + time`. -/
theorem execProg_invariants (p : WordProg) :
    ∀ env : List Val,
      valSize (progVal p env) ≤ progTime p env ∧
      valSize (progVal p env) ≤ progSpace p env ∧
      envSize env ≤ progSpace p env ∧
      progSpace p env ≤ envSize env + progTime p env := by
  induction p with
  | var i => intro env; simp [progVal, progTime, progSpace, execProg]
  | cBool b => intro env; simp [progVal, progTime, progSpace, execProg]
  | cNat n => intro env; simp [progVal, progTime, progSpace, execProg]
  | cWord w => intro env; simp [progVal, progTime, progSpace, execProg]
  | mkPair a b iha ihb =>
      intro env
      obtain ⟨ha1, ha2, ha3, ha4⟩ := iha env
      obtain ⟨hb1, hb2, hb3, hb4⟩ := ihb env
      dsimp only [progVal, progTime, progSpace, execProg] at ha1 ha2 ha3 ha4 hb1 hb2 hb3 hb4 ⊢
      refine ⟨by omega, le_trans (Nat.le_add_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)),
        le_trans ha3 (le_max_left _ _), ?_⟩
      exact max_le (by omega) (max_le (by omega) (by omega))
  | unOp op a iha =>
      intro env
      obtain ⟨ha1, ha2, ha3, ha4⟩ := iha env
      dsimp only [progVal, progTime, progSpace, execProg] at ha1 ha2 ha3 ha4 ⊢
      exact ⟨by omega, le_trans (Nat.le_add_left _ _) (le_max_right _ _),
        le_trans ha3 (le_max_left _ _), max_le (by omega) (by omega)⟩
  | binOp op a b iha ihb =>
      intro env
      obtain ⟨ha1, ha2, ha3, ha4⟩ := iha env
      obtain ⟨hb1, hb2, hb3, hb4⟩ := ihb env
      dsimp only [progVal, progTime, progSpace, execProg] at ha1 ha2 ha3 ha4 hb1 hb2 hb3 hb4 ⊢
      refine ⟨by omega, le_trans (Nat.le_add_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)),
        le_trans ha3 (le_max_left _ _), ?_⟩
      exact max_le (by omega) (max_le (by omega) (by omega))
  | ifThenElse c t e ihc iht ihe =>
      intro env
      obtain ⟨hc1, hc2, hc3, hc4⟩ := ihc env
      obtain ⟨ht1, ht2, ht3, ht4⟩ := iht env
      obtain ⟨he1, he2, he3, he4⟩ := ihe env
      dsimp only [progVal, progTime, progSpace, execProg] at hc1 hc2 hc3 hc4 ht1 ht2 ht3 ht4 he1 he2 he3 he4 ⊢
      cases (execProg c env).1.asBool with
      | true =>
          simp only [↓reduceIte]
          exact ⟨by omega, le_trans ht2 (le_max_right _ _),
            le_trans hc3 (le_max_left _ _), max_le (by omega) (by omega)⟩
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          exact ⟨by omega, le_trans he2 (le_max_right _ _),
            le_trans hc3 (le_max_left _ _), max_le (by omega) (by omega)⟩
  | letIn rhs body ihr ihb =>
      intro env
      obtain ⟨hr1, hr2, hr3, hr4⟩ := ihr env
      obtain ⟨hb1, hb2, hb3, hb4⟩ := ihb ((execProg rhs env).1 :: env)
      dsimp only [progVal, progTime, progSpace, execProg] at hr1 hr2 hr3 hr4 hb1 hb2 hb3 hb4 ⊢
      simp only [envSize] at hb3 hb4
      exact ⟨by omega, le_trans hb2 (le_max_right _ _),
        le_trans hr3 (le_max_left _ _), max_le (by omega) (by omega)⟩
  | forLoop bound init body ihb ihi ihbody =>
      intro env
      obtain ⟨hb1, hb2, hb3, hb4⟩ := ihb env
      obtain ⟨hi1, hi2, hi3, hi4⟩ := ihi env
      dsimp only [progVal, progTime, progSpace, execProg] at hb1 hb2 hb3 hb4 hi1 hi2 hi3 hi4 ⊢
      exact execLoop_invariants (execProg body) env ihbody _ 0 _ _ _
        (by omega) (le_trans hi2 (le_max_right _ _))
        (le_trans hb3 (le_max_left _ _)) (max_le (by omega) (by omega))
  | call1 sub arg ihs iha =>
      intro env
      obtain ⟨ha1, ha2, ha3, ha4⟩ := iha env
      obtain ⟨hs1, hs2, hs3, hs4⟩ := ihs [(execProg arg env).1]
      dsimp only [progVal, progTime, progSpace, execProg] at ha1 ha2 ha3 ha4 hs1 hs2 hs3 hs4 ⊢
      simp only [envSize, Nat.add_zero] at hs3 hs4
      exact ⟨by omega, le_trans (le_trans hs2 (Nat.le_add_left _ _)) (le_max_right _ _),
        le_trans ha3 (le_max_left _ _), max_le (by omega) (by omega)⟩

/-- Output value bit-size never exceeds execution time. -/
theorem valSize_le_progTime (p : WordProg) (env : List Val) :
    valSize (progVal p env) ≤ progTime p env :=
  (execProg_invariants p env).1

/-- Output value bit-size never exceeds peak space. -/
theorem valSize_le_progSpace (p : WordProg) (env : List Val) :
    valSize (progVal p env) ≤ progSpace p env :=
  (execProg_invariants p env).2.1

/-- Peak space never exceeds initial environment size plus execution time. -/
theorem progSpace_le_envSize_add_progTime (p : WordProg) (env : List Val) :
    progSpace p env ≤ envSize env + progTime p env :=
  (execProg_invariants p env).2.2.2

/-- Exact compositional helper bounding `execLoop` when each iteration `idx < rem` stays within
uniform time bound `T_step` and space bound `S_step` while preserving a state invariant `Inv`. -/
theorem execLoop_bound (step : List Val → Val × Nat × Nat) (env : List Val)
    (Inv : Nat → Val → Prop) (T_step S_step : Nat)
    (hstep : ∀ idx acc, Inv idx acc →
      let r := step (acc :: .nat idx :: env)
      Inv (idx + 1) r.1 ∧ r.2.1 + valSize (.nat idx) + 1 ≤ T_step ∧ r.2.2 ≤ S_step) :
    ∀ (rem idx : Nat) (acc : Val) (tAcc sAcc : Nat),
      Inv idx acc → sAcc ≤ S_step →
      let r := execLoop step env rem idx acc tAcc sAcc
      Inv (idx + rem) r.1 ∧ r.2.1 ≤ tAcc + rem * T_step ∧ r.2.2 ≤ S_step
  | 0, idx, acc, tAcc, sAcc, hInv, hs => by
      dsimp only [execLoop]
      exact ⟨by simpa using hInv, by simp, hs⟩
  | rem + 1, idx, acc, tAcc, sAcc, hInv, hs => by
      dsimp only [execLoop]
      obtain ⟨hInv', ht', hs'⟩ := hstep idx acc hInv
      have ih := execLoop_bound step env Inv T_step S_step hstep rem (idx + 1)
        (step (acc :: .nat idx :: env)).1
        (tAcc + (step (acc :: .nat idx :: env)).2.1 + valSize (.nat idx) + 1)
        (max sAcc (step (acc :: .nat idx :: env)).2.2)
        hInv' (max_le hs hs')
      refine ⟨by simpa [Nat.add_assoc, Nat.add_comm 1 rem] using ih.1, ?_, ih.2.2⟩
      have hmul : (rem + 1) * T_step = rem * T_step + T_step := by ring
      have hle := ih.2.1
      omega

/-- Compositional helper bounding `execLoop` when each iteration `idx < N` stays within
uniform time bound `T_step` and space bound `S_step` while preserving a state invariant `Inv`. -/
theorem execLoop_bound_lt (step : List Val → Val × Nat × Nat) (env : List Val)
    (N : Nat) (Inv : Nat → Val → Prop) (T_step S_step : Nat)
    (hstep : ∀ idx acc, idx < N → Inv idx acc →
      let r := step (acc :: .nat idx :: env)
      Inv (idx + 1) r.1 ∧ r.2.1 + valSize (.nat idx) + 1 ≤ T_step ∧ r.2.2 ≤ S_step) :
    ∀ (rem idx : Nat) (acc : Val) (tAcc sAcc : Nat),
      idx + rem ≤ N → Inv idx acc → sAcc ≤ S_step →
      let r := execLoop step env rem idx acc tAcc sAcc
      Inv (idx + rem) r.1 ∧ r.2.1 ≤ tAcc + rem * T_step ∧ r.2.2 ≤ S_step
  | 0, idx, acc, tAcc, sAcc, _, hInv, hs => by
      dsimp only [execLoop]
      exact ⟨by simpa using hInv, by simp, hs⟩
  | rem + 1, idx, acc, tAcc, sAcc, hN, hInv, hs => by
      dsimp only [execLoop]
      obtain ⟨hInv', ht', hs'⟩ := hstep idx acc (by omega) hInv
      have ih := execLoop_bound_lt step env N Inv T_step S_step hstep rem (idx + 1)
        (step (acc :: .nat idx :: env)).1
        (tAcc + (step (acc :: .nat idx :: env)).2.1 + valSize (.nat idx) + 1)
        (max sAcc (step (acc :: .nat idx :: env)).2.2)
        (by omega) hInv' (max_le hs hs')
      refine ⟨by simpa [Nat.add_assoc, Nat.add_comm 1 rem] using ih.1, ?_, ih.2.2⟩
      have hmul : (rem + 1) * T_step = rem * T_step + T_step := by ring
      have hle := ih.2.1
      omega

/-- Exact value-only folding equation for `execLoop`. -/
def foldLoopVal (stepVal : Val → Nat → Val) : Nat → Nat → Val → Val
  | 0, _, acc => acc
  | rem + 1, idx, acc => foldLoopVal stepVal rem (idx + 1) (stepVal acc idx)

/-- Compositional evaluation certificate asserting `progVal p env = v`, `progTime p env ≤ T`,
and `progSpace p env ≤ S`. -/
def EvalBound (p : WordProg) (env : List Val) (v : Val) (T S : Nat) : Prop :=
  progVal p env = v ∧ progTime p env ≤ T ∧ progSpace p env ≤ S

/-- Weakening rule for `EvalBound`. -/
theorem evalBound_weaken {p : WordProg} {env : List Val} {v : Val} {T T' S S' : Nat}
    (h : EvalBound p env v T S) (hT : T ≤ T') (hS : S ≤ S') :
    EvalBound p env v T' S' :=
  ⟨h.1, le_trans h.2.1 hT, le_trans h.2.2 hS⟩

/-- `EvalBound` rule for variable lookup. -/
theorem evalBound_var (i : Nat) (env : List Val) :
    let v := env.getD i (.nat 0)
    EvalBound (.var i) env v (valSize v + 1) (envSize env + valSize v) :=
  ⟨rfl, Nat.le_refl _, Nat.le_refl _⟩

/-- `EvalBound` rule for Boolean constants. -/
theorem evalBound_cBool (b : Bool) (env : List Val) :
    EvalBound (.cBool b) env (.bool b) 2 (envSize env + 1) :=
  ⟨rfl, Nat.le_refl _, Nat.le_refl _⟩

/-- `EvalBound` rule for natural-number constants. -/
theorem evalBound_cNat (n : Nat) (env : List Val) :
    EvalBound (.cNat n) env (.nat n) (Nat.size n + 2) (envSize env + Nat.size n + 1) :=
  ⟨rfl, Nat.le_refl _, by simp [progSpace, execProg, valSize, Nat.add_assoc]⟩

/-- `EvalBound` rule for binary-word constants. -/
theorem evalBound_cWord (w : Word) (env : List Val) :
    EvalBound (.cWord w) env (.word w) (w.length + 2) (envSize env + w.length + 1) :=
  ⟨rfl, Nat.le_refl _, by simp [progSpace, execProg, valSize, Nat.add_assoc]⟩

/-- `EvalBound` rule for `unOp`. -/
theorem evalBound_unOp (op : UnOp) {a : WordProg} {env : List Val} {va : Val} {ta sa : Nat}
    (ha : EvalBound a env va ta sa) :
    let v := applyUnOp op va
    EvalBound (.unOp op a) env v (ta + valSize v + 1) (max sa (envSize env + valSize v)) := by
  rcases ha with ⟨hva, hta, hsa⟩
  dsimp only [EvalBound, progVal, progTime, progSpace, execProg] at hva hta hsa ⊢
  rw [hva]
  exact ⟨rfl, by omega, max_le (le_trans hsa (le_max_left _ _)) (le_max_right _ _)⟩

/-- `EvalBound` rule for `binOp`. -/
theorem evalBound_binOp (op : BinOp) {a b : WordProg} {env : List Val} {va vb : Val}
    {ta sa tb sb : Nat} (ha : EvalBound a env va ta sa) (hb : EvalBound b env vb tb sb) :
    let v := applyBinOp op va vb
    EvalBound (.binOp op a b) env v (ta + tb + valSize v + 1)
      (max sa (max (valSize va + sb) (envSize env + valSize v))) := by
  rcases ha with ⟨hva, hta, hsa⟩
  rcases hb with ⟨hvb, htb, hsb⟩
  dsimp only [EvalBound, progVal, progTime, progSpace, execProg] at hva hta hsa hvb htb hsb ⊢
  rw [hva, hvb]
  refine ⟨rfl, by omega, max_le (le_trans hsa (le_max_left _ _)) ?_⟩
  exact max_le (le_trans (Nat.add_le_add_left hsb _) (le_trans (le_max_left _ _) (le_max_right _ _)))
    (le_trans (le_max_right _ _) (le_max_right _ _))

/-- `EvalBound` rule for `mkPair`. -/
theorem evalBound_mkPair {a b : WordProg} {env : List Val} {va vb : Val}
    {ta sa tb sb : Nat} (ha : EvalBound a env va ta sa) (hb : EvalBound b env vb tb sb) :
    let v := Val.pair va vb
    EvalBound (.mkPair a b) env v (ta + tb + valSize v + 1)
      (max sa (max (valSize va + sb) (envSize env + valSize v))) := by
  rcases ha with ⟨hva, hta, hsa⟩
  rcases hb with ⟨hvb, htb, hsb⟩
  dsimp only [EvalBound, progVal, progTime, progSpace, execProg] at hva hta hsa hvb htb hsb ⊢
  rw [hva, hvb]
  refine ⟨rfl, by omega, max_le (le_trans hsa (le_max_left _ _)) ?_⟩
  exact max_le (le_trans (Nat.add_le_add_left hsb _) (le_trans (le_max_left _ _) (le_max_right _ _)))
    (le_trans (le_max_right _ _) (le_max_right _ _))

/-- `EvalBound` rule for `letIn`. -/
theorem evalBound_letIn {rhs body : WordProg} {env : List Val} {vr vb : Val}
    {tr sr tb sb : Nat} (hr : EvalBound rhs env vr tr sr)
    (hb : EvalBound body (vr :: env) vb tb sb) :
    EvalBound (.letIn rhs body) env vb (tr + tb + 1) (max sr sb) := by
  rcases hr with ⟨hvr, htr, hsr⟩
  rcases hb with ⟨hvb, htb, hsb⟩
  dsimp only [EvalBound, progVal, progTime, progSpace, execProg] at hvr htr hsr hvb htb hsb ⊢
  rw [hvr]
  exact ⟨hvb, by omega, max_le (le_trans hsr (le_max_left _ _)) (le_trans hsb (le_max_right _ _))⟩

/-- `EvalBound` rule for `call1`. -/
theorem evalBound_call1 {sub arg : WordProg} {env : List Val} {va vr : Val}
    {ta sa tr sr : Nat} (ha : EvalBound arg env va ta sa)
    (hr : EvalBound sub [va] vr tr sr) :
    EvalBound (.call1 sub arg) env vr (ta + tr + 1) (max sa (envSize env + sr)) := by
  rcases ha with ⟨hva, hta, hsa⟩
  rcases hr with ⟨hvr, htr, hsr⟩
  dsimp only [EvalBound, progVal, progTime, progSpace, execProg] at hva hta hsa hvr htr hsr ⊢
  rw [hva]
  exact ⟨hvr, by omega, max_le (le_trans hsa (le_max_left _ _))
    (le_trans (Nat.add_le_add_left hsr _) (le_max_right _ _))⟩

/-- `EvalBound` rule for `ifThenElse` when the condition evaluates to `true`. -/
theorem evalBound_if_true {c t e : WordProg} {env : List Val} {vc vt : Val}
    {tc sc tt st : Nat} (hc : EvalBound c env vc tc sc) (hcond : vc.asBool = true)
    (ht : EvalBound t env vt tt st) :
    EvalBound (.ifThenElse c t e) env vt (tc + tt + 1) (max sc st) := by
  rcases hc with ⟨hvc, htc, hsc⟩
  rcases ht with ⟨hvt, htt, hst⟩
  dsimp only [EvalBound, progVal, progTime, progSpace, execProg] at hvc htc hsc hvt htt hst ⊢
  rw [hvc, hcond]
  simp only [↓reduceIte]
  exact ⟨hvt, by omega, max_le (le_trans hsc (le_max_left _ _)) (le_trans hst (le_max_right _ _))⟩

/-- `EvalBound` rule for `ifThenElse` when the condition evaluates to `false`. -/
theorem evalBound_if_false {c t e : WordProg} {env : List Val} {vc ve : Val}
    {tc sc te se : Nat} (hc : EvalBound c env vc tc sc) (hcond : vc.asBool = false)
    (he : EvalBound e env ve te se) :
    EvalBound (.ifThenElse c t e) env ve (tc + te + 1) (max sc se) := by
  rcases hc with ⟨hvc, htc, hsc⟩
  rcases he with ⟨hve, hte, hse⟩
  dsimp only [EvalBound, progVal, progTime, progSpace, execProg] at hvc htc hsc hve hte hse ⊢
  rw [hvc, hcond]
  simp only [Bool.false_eq_true, ↓reduceIte]
  exact ⟨hve, by omega, max_le (le_trans hsc (le_max_left _ _)) (le_trans hse (le_max_right _ _))⟩

/-- `EvalBound` rule for `forLoop`. -/
theorem evalBound_forLoop {bound init body : WordProg} {env : List Val} {N : Nat}
    {vi : Val} {tb sb ti si T_step S_step : Nat} (Inv : Nat → Val → Prop)
    (hb : EvalBound bound env (.nat N) tb sb)
    (hi : EvalBound init env vi ti si)
    (hInv0 : Inv 0 vi)
    (hs0 : max sb si ≤ S_step)
    (hstep : ∀ idx acc, idx < N → Inv idx acc →
      ∃ acc' tStep, EvalBound body (acc :: .nat idx :: env) acc' tStep S_step ∧
        Inv (idx + 1) acc' ∧ tStep + valSize (.nat idx) + 1 ≤ T_step) :
    ∃ vf : Val, Inv N vf ∧
      EvalBound (.forLoop bound init body) env vf (tb + ti + 1 + N * T_step) S_step := by
  rcases hb with ⟨hvb, htb, hsb⟩
  rcases hi with ⟨hvi, hti, hsi⟩
  dsimp only [progVal, progTime, progSpace] at hvb htb hsb hvi hti hsi
  have hst : ∀ idx acc, idx < N → Inv idx acc →
      let r := execProg body (acc :: .nat idx :: env)
      Inv (idx + 1) r.1 ∧ r.2.1 + valSize (.nat idx) + 1 ≤ T_step ∧ r.2.2 ≤ S_step := by
    intro idx acc hlt hInv
    obtain ⟨acc', tStep, ⟨hv', ht', hs'⟩, hInv', ht_le⟩ := hstep idx acc hlt hInv
    dsimp only [progVal, progTime, progSpace] at hv' ht' hs' ⊢
    rw [hv']
    exact ⟨hInv', by omega, hs'⟩
  have hloop := execLoop_bound_lt (execProg body) env N Inv T_step S_step hst N 0 vi
    ((execProg bound env).2.1 + (execProg init env).2.1 + 1)
    (max (execProg bound env).2.2 (execProg init env).2.2)
    (by omega) hInv0 (max_le (le_trans hsb (le_trans (le_max_left _ _) hs0))
      (le_trans hsi (le_trans (le_max_right _ _) hs0)))
  refine ⟨(execProg (.forLoop bound init body) env).1, ?_, rfl, ?_, ?_⟩
  · dsimp only [execProg]
    rw [hvb, hvi]
    simpa [Val.asNat] using hloop.1
  · dsimp only [progTime, execProg]
    rw [hvb, hvi]
    dsimp only [Val.asNat]
    have hle := hloop.2.1
    omega
  · dsimp only [progSpace, execProg]
    rw [hvb, hvi]
    exact hloop.2.2

/-- `(execLoop step env rem idx acc tAcc sAcc).1` depends only on the value component of `step`. -/
theorem execLoop_fst_eq (step : List Val → Val × Nat × Nat) (env : List Val)
    (stepVal : Val → Nat → Val)
    (heq : ∀ acc idx, (step (acc :: .nat idx :: env)).1 = stepVal acc idx) :
    ∀ (rem idx : Nat) (acc : Val) (tAcc sAcc : Nat),
      (execLoop step env rem idx acc tAcc sAcc).1 = foldLoopVal stepVal rem idx acc
  | 0, _, _, _, _ => rfl
  | rem + 1, idx, acc, tAcc, sAcc => by
      dsimp only [execLoop, foldLoopVal]
      rw [heq acc idx]
      exact execLoop_fst_eq step env stepVal heq rem (idx + 1) _ _ _

/-- Bit-size bound for natural numbers: if `n < 2 ^ B`, then `Nat.size n ≤ B`. -/
theorem nat_size_le_of_lt_two_pow {n B : Nat} (h : n < 2 ^ B) : Nat.size n ≤ B := by
  exact Nat.size_le.mpr h

/-- Bit-size bound for `Nat.size`: `Nat.size (a * b) ≤ Nat.size a + Nat.size b`. -/
theorem nat_size_mul_le (a b : Nat) : Nat.size (a * b) ≤ Nat.size a + Nat.size b := by
  apply Nat.size_le.mpr
  have ha : a < 2 ^ Nat.size a := Nat.lt_size_self a
  have hb : b < 2 ^ Nat.size b := Nat.lt_size_self b
  calc a * b < 2 ^ Nat.size a * 2 ^ Nat.size b :=
        Nat.mul_lt_mul'' ha hb
    _ = 2 ^ (Nat.size a + Nat.size b) := (Nat.pow_add 2 _ _).symm

/-- Bit-size bound for addition: `Nat.size (a + b) ≤ max (Nat.size a) (Nat.size b) + 1`. -/
theorem nat_size_add_le (a b : Nat) :
    Nat.size (a + b) ≤ max (Nat.size a) (Nat.size b) + 1 := by
  apply Nat.size_le.mpr
  have ha : a < 2 ^ max (Nat.size a) (Nat.size b) :=
    lt_of_lt_of_le (Nat.lt_size_self a) (Nat.pow_le_pow_right (by omega) (le_max_left _ _))
  have hb : b < 2 ^ max (Nat.size a) (Nat.size b) :=
    lt_of_lt_of_le (Nat.lt_size_self b) (Nat.pow_le_pow_right (by omega) (le_max_right _ _))
  rw [Nat.pow_succ, Nat.mul_two]
  omega

/-- Concrete deterministic linear-exponential time class `E = DTIME(2^{O(n)})` on `WordProg`. -/
def InE : Set Lang :=
  { L : Lang | ∃ (p : WordProg) (c : Nat),
      ∀ x : Word,
        progVal p [.word x] = .bool (L x) ∧
        progTime p [.word x] ≤ 2 ^ (c * (x.length + 1)) }

/-- Concrete deterministic polynomial-exponential time class `EXP = DTIME(2^{poly(n)})` on `WordProg`. -/
def InEXP : Set Lang :=
  { L : Lang | ∃ (p : WordProg) (c k : Nat),
      ∀ x : Word,
        progVal p [.word x] = .bool (L x) ∧
        progTime p [.word x] ≤ 2 ^ (c * (x.length + 1) ^ k) }

/-- Concrete deterministic polynomial space class `PSPACE = DSPACE(poly(n))` on `WordProg`. -/
def InPSPACE : Set Lang :=
  { L : Lang | ∃ (p : WordProg) (c k : Nat),
      ∀ x : Word,
        progVal p [.word x] = .bool (L x) ∧
        progSpace p [.word x] ≤ c * (x.length + 1) ^ k }

/-- Concrete deterministic linear-exponential space class `ESPACE = DSPACE(2^{O(n)})` on `WordProg`. -/
def InESPACE : Set Lang :=
  { L : Lang | ∃ (p : WordProg) (c : Nat),
      ∀ x : Word,
        progVal p [.word x] = .bool (L x) ∧
        progSpace p [.word x] ≤ 2 ^ (c * (x.length + 1)) }

/-- `E ⊆ EXP`. -/
theorem inE_imp_inEXP {L : Lang} (h : L ∈ InE) : L ∈ InEXP := by
  rcases h with ⟨p, c, hp⟩
  exact ⟨p, c, 1, fun x => by simpa [Nat.pow_one] using hp x⟩

/-- `E ⊆ ESPACE` via universal time-bounds-space soundness (`progSpace_le_envSize_add_progTime`). -/
theorem inE_imp_inESPACE {L : Lang} (h : L ∈ InE) : L ∈ InESPACE := by
  rcases h with ⟨p, c, hp⟩
  refine ⟨p, c + 2, fun x => ?_⟩
  obtain ⟨hv, ht⟩ := hp x
  refine ⟨hv, ?_⟩
  have hsp := progSpace_le_envSize_add_progTime p [.word x]
  have henv : envSize [.word x] = x.length + 1 := by simp [envSize, valSize]
  have hlin : x.length + 1 ≤ 2 ^ (x.length + 1) := Nat.le_of_lt Nat.lt_two_pow_self
  have h1 : 2 ^ (x.length + 1) ≤ 2 ^ ((c + 1) * (x.length + 1)) :=
    Nat.pow_le_pow_right (by omega) (by nlinarith)
  have h2 : 2 ^ (c * (x.length + 1)) ≤ 2 ^ ((c + 1) * (x.length + 1)) :=
    Nat.pow_le_pow_right (by omega) (by nlinarith)
  have hsum : 2 ^ ((c + 1) * (x.length + 1)) + 2 ^ ((c + 1) * (x.length + 1)) ≤
      2 ^ ((c + 2) * (x.length + 1)) := by
    have heq : 2 ^ ((c + 1) * (x.length + 1)) + 2 ^ ((c + 1) * (x.length + 1)) =
        2 ^ ((c + 1) * (x.length + 1) + 1) := by rw [Nat.pow_succ, Nat.mul_two]
    rw [heq]
    exact Nat.pow_le_pow_right (by omega) (by nlinarith)
  omega

/-- `PSPACE ⊆ ESPACE`. -/
theorem inPSPACE_imp_inESPACE {L : Lang} (h : L ∈ InPSPACE) : L ∈ InESPACE := by
  rcases h with ⟨p, c, k, hp⟩
  obtain ⟨M, hM⟩ := exists_const_poly_le_two_pow c k
  let C : Nat := c * (M + 1) ^ k + 1
  have hC : 1 ≤ C := by dsimp only [C]; omega
  refine ⟨p, C, fun x => ?_⟩
  obtain ⟨hv, hs⟩ := hp x
  refine ⟨hv, ?_⟩
  by_cases hx : M ≤ x.length
  · have h1 := hM x.length hx
    have h2 : 2 ^ x.length ≤ 2 ^ (C * (x.length + 1)) :=
      Nat.pow_le_pow_right (by omega) (by nlinarith)
    exact le_trans hs (le_trans h1 h2)
  · have hle : c * (x.length + 1) ^ k ≤ C := by
      have : (x.length + 1) ^ k ≤ (M + 1) ^ k := Nat.pow_le_pow_left (by omega) k
      have := Nat.mul_le_mul_left c this
      dsimp only [C]; omega
    have h2 : C ≤ 2 ^ (C * (x.length + 1)) :=
      le_trans (by nlinarith) (Nat.le_of_lt Nat.lt_two_pow_self)
    exact le_trans hs (le_trans hle h2)

/-! ## Section 4: Exact Rational Martingales and Resource-Bounded Measure -/

/-- Exact rational martingale on `{0, 1}*`: nonnegative everywhere and satisfies the exact
conservation identity `d (w ++ [false]) + d (w ++ [true]) = 2 * d w`. -/
def IsMartingale (d : Prefix → ℚ) : Prop :=
  (∀ w : Prefix, 0 ≤ d w) ∧
  (∀ w : Prefix, d (w ++ [false]) + d (w ++ [true]) = 2 * d w)

/-- Success set condition `A ∈ S^∞[d]`: the martingale capital `d (charPrefix A m)` is unbounded. -/
def Succeeds (d : Prefix → ℚ) (A : Lang) : Prop :=
  ∀ B : Nat, ∃ m : Nat, (B : ℚ) ≤ d (charPrefix A m)

/-- Elementary Kraft–Kolmogorov growth bound: every martingale satisfies `d w ≤ 2 ^ |w| * d []`. -/
theorem kraft_bound {d : Prefix → ℚ} (hd : IsMartingale d) (w : Prefix) :
    d w ≤ (2 ^ w.length : ℚ) * d [] := by
  induction w using List.reverseRecOn with
  | nil => simp
  | append_singleton w b ih =>
      have hconv := hd.2 w
      have h0 := hd.1 (w ++ [false])
      have h1 := hd.1 (w ++ [true])
      have hstep : d (w ++ [b]) ≤ 2 * d w := by
        cases b <;> linarith
      rw [List.length_append, List.length_singleton, pow_succ]
      nlinarith

/-- A `WordProg` computes a rational martingale `d` iff on every prefix `[.word w]` it outputs a
positive-denominator pair `.pair (.nat num) (.nat den)` representing `d w = num / den`. -/
def ComputesRat (p : WordProg) (d : Prefix → ℚ) : Prop :=
  ∀ w : Prefix, ∃ num den : Nat, 0 < den ∧
    progVal p [.word w] = .pair (.nat num) (.nat den) ∧
    d w = (num : ℚ) / (den : ℚ)

/-- `p`-computable (`E`-measure) martingale: computable by a `WordProg` in time `poly(|w|)`. -/
def EMartingale (d : Prefix → ℚ) : Prop :=
  IsMartingale d ∧
  ∃ (p : WordProg) (c k : Nat),
    ComputesRat p d ∧
    ∀ w : Prefix, progTime p [.word w] ≤ c * (w.length + 1) ^ k

/-- `p_2`-computable (`EXP`-measure) martingale: computable by a `WordProg` in quasipolynomial
time `2^{c * (log₂(|w| + 2) + 1) ^ k}`. -/
def p2Martingale (d : Prefix → ℚ) : Prop :=
  IsMartingale d ∧
  ∃ (p : WordProg) (c k : Nat),
    ComputesRat p d ∧
    ∀ w : Prefix, progTime p [.word w] ≤ 2 ^ (c * (Nat.log 2 (w.length + 2) + 1) ^ k)

/-- `pspace`-computable (`ESPACE`-measure) martingale: computable by a `WordProg` in space `poly(|w|)`. -/
def PSPACEMartingale (d : Prefix → ℚ) : Prop :=
  IsMartingale d ∧
  ∃ (p : WordProg) (c k : Nat),
    ComputesRat p d ∧
    ∀ w : Prefix, progSpace p [.word w] ≤ c * (w.length + 1) ^ k

/-- Every `EMartingale` is a `PSPACEMartingale` (via `progSpace ≤ envSize + progTime`). -/
theorem eMartingale_imp_pspaceMartingale {d : Prefix → ℚ} (h : EMartingale d) :
    PSPACEMartingale d := by
  rcases h with ⟨hm, p, c, k, hcomp, htime⟩
  refine ⟨hm, p, c + 1, k + 1, hcomp, fun w => ?_⟩
  have hsp := progSpace_le_envSize_add_progTime p [.word w]
  have henv : envSize [.word w] = w.length + 1 := by simp [envSize, valSize]
  have ht := htime w
  have h1 : w.length + 1 ≤ (w.length + 1) ^ (k + 1) :=
    Nat.le_self_pow (by omega : k + 1 ≠ 0) (w.length + 1)
  have h2 : (w.length + 1) ^ k ≤ (w.length + 1) ^ (k + 1) :=
    Nat.pow_le_pow_right (by omega) (Nat.le_succ k)
  have h3 : c * (w.length + 1) ^ k ≤ c * (w.length + 1) ^ (k + 1) := Nat.mul_le_mul_left c h2
  rw [Nat.add_mul, Nat.one_mul]
  omega

/-- Every `EMartingale` is a `p2Martingale` (since polynomial time is quasipolynomial). -/
theorem eMartingale_imp_p2Martingale {d : Prefix → ℚ} (h : EMartingale d) :
    p2Martingale d := by
  rcases h with ⟨hm, p, c, k, hcomp, htime⟩
  refine ⟨hm, p, c + k + 1, 1, hcomp, fun w => ?_⟩
  have ht := htime w
  have hlog : w.length + 1 < 2 ^ (Nat.log 2 (w.length + 2) + 1) := by
    have := Nat.lt_pow_succ_log_self (by omega : 1 < 2) (w.length + 2)
    omega
  have hc_pow : c ≤ 2 ^ c := Nat.le_of_lt Nat.lt_two_pow_self
  have hL_pos : 1 ≤ Nat.log 2 (w.length + 2) + 1 := by omega
  calc progTime p [.word w]
      ≤ c * (w.length + 1) ^ k := ht
    _ ≤ 2 ^ c * (2 ^ (Nat.log 2 (w.length + 2) + 1)) ^ k :=
        Nat.mul_le_mul hc_pow (Nat.pow_le_pow_left (Nat.le_of_lt hlog) k)
    _ = 2 ^ (c + (Nat.log 2 (w.length + 2) + 1) * k) := by rw [← Nat.pow_mul, ← Nat.pow_add]
    _ ≤ 2 ^ ((c + k + 1) * (Nat.log 2 (w.length + 2) + 1) ^ 1) := by
        apply Nat.pow_le_pow_right (by omega)
        rw [Nat.pow_one]
        nlinarith

/-- A class `X ⊆ {0, 1}^∞` has `p`-measure (`E`-measure) zero. -/
def HasEMeasureZero (X : Set Lang) : Prop :=
  ∃ d : Prefix → ℚ, EMartingale d ∧ ∀ A ∈ X, Succeeds d A

/-- A class `X ⊆ {0, 1}^∞` has `p_2`-measure zero (`μ_{p_2}(X) = 0`). -/
def HasP2MeasureZero (X : Set Lang) : Prop :=
  ∃ d : Prefix → ℚ, p2Martingale d ∧ ∀ A ∈ X, Succeeds d A

/-- A class `X ⊆ {0, 1}^∞` has `pspace`-measure zero (`μ_{pspace}(X) = 0`). -/
def HasPSPACEMeasureZero (X : Set Lang) : Prop :=
  ∃ d : Prefix → ℚ, PSPACEMartingale d ∧ ∀ A ∈ X, Succeeds d A

/-- A class `X` has `pspace`-measure one (`μ_{pspace}(X) = 1`) iff `Xᶜ` has `pspace`-measure zero. -/
def HasPSPACEMeasureOne (X : Set Lang) : Prop :=
  HasPSPACEMeasureZero Xᶜ

/-- A class `X` has `p_2`-measure one (`μ_{p_2}(X) = 1`) iff `Xᶜ` has `p_2`-measure zero. -/
def HasP2MeasureOne (X : Set Lang) : Prop :=
  HasP2MeasureZero Xᶜ

/-- Lutz's conditional measure `μ_{pspace}(X | C) = 1`: `C \ X` has `pspace`-measure zero and
`C` itself does not have `pspace`-measure zero. -/
def HasPSPACEMeasureOneIn (C X : Set Lang) : Prop :=
  HasPSPACEMeasureZero (C \ X) ∧ ¬ HasPSPACEMeasureZero C

/-- Lutz's conditional measure `μ_{p_2}(X | C) = 1`: `C \ X` has `p_2`-measure zero and
`C` itself does not have `p_2`-measure zero. -/
def HasP2MeasureOneIn (C X : Set Lang) : Prop :=
  HasP2MeasureZero (C \ X) ∧ ¬ HasP2MeasureZero C

/-- Subset monotonicity of `HasEMeasureZero`. -/
theorem hasEMeasureZero_subset {X Y : Set Lang} (hsub : X ⊆ Y) (hY : HasEMeasureZero Y) :
    HasEMeasureZero X := by
  rcases hY with ⟨d, hd, hS⟩
  exact ⟨d, hd, fun A hA => hS A (hsub hA)⟩

/-- Subset monotonicity of `HasP2MeasureZero`. -/
theorem hasP2MeasureZero_subset {X Y : Set Lang} (hsub : X ⊆ Y) (hY : HasP2MeasureZero Y) :
    HasP2MeasureZero X := by
  rcases hY with ⟨d, hd, hS⟩
  exact ⟨d, hd, fun A hA => hS A (hsub hA)⟩

/-- Subset monotonicity of `HasPSPACEMeasureZero`. -/
theorem hasPSPACEMeasureZero_subset {X Y : Set Lang} (hsub : X ⊆ Y) (hY : HasPSPACEMeasureZero Y) :
    HasPSPACEMeasureZero X := by
  rcases hY with ⟨d, hd, hS⟩
  exact ⟨d, hd, fun A hA => hS A (hsub hA)⟩

/-- `HasEMeasureZero` implies `HasP2MeasureZero`. -/
theorem hasEMeasureZero_imp_hasP2MeasureZero {X : Set Lang} (h : HasEMeasureZero X) :
    HasP2MeasureZero X := by
  rcases h with ⟨d, hd, hS⟩
  exact ⟨d, eMartingale_imp_p2Martingale hd, hS⟩

/-- `HasEMeasureZero` implies `HasPSPACEMeasureZero`. -/
theorem hasEMeasureZero_imp_hasPSPACEMeasureZero {X : Set Lang} (h : HasEMeasureZero X) :
    HasPSPACEMeasureZero X := by
  rcases h with ⟨d, hd, hS⟩
  exact ⟨d, eMartingale_imp_pspaceMartingale hd, hS⟩

/-- The constant-zero martingale program. -/
def zeroRatProg : WordProg := .mkPair (.cNat 0) (.cNat 1)

/-- The empty class has `E`-, `p_2`-, and `pspace`-measure zero. -/
theorem hasEMeasureZero_empty : HasEMeasureZero (∅ : Set Lang) := by
  refine ⟨fun _ => 0, ⟨⟨fun _ => le_refl 0, fun _ => by ring⟩,
    zeroRatProg, 16, 0, fun w => ⟨0, 1, Nat.one_pos, rfl, by simp⟩,
    fun w => by simp [progTime, execProg, zeroRatProg, valSize]⟩, fun _ h => False.elim h⟩

/-- Concrete `WordProg` computing the exact rational sum `d₁(w) + d₂(w)` from `p₁` and `p₂`. -/
def addRatProg (p₁ p₂ : WordProg) : WordProg :=
  .letIn (.call1 p₁ (.var 0))
    (.letIn (.call1 p₂ (.var 1))
      (.mkPair
        (.binOp .addN
          (.binOp .mulN (.unOp .fstOp (.var 1)) (.unOp .sndOp (.var 0)))
          (.binOp .mulN (.unOp .fstOp (.var 0)) (.unOp .sndOp (.var 1))))
        (.binOp .mulN (.unOp .sndOp (.var 1)) (.unOp .sndOp (.var 0)))))

/-- `addRatProg p₁ p₂` computes the exact rational sum `d₁ + d₂`. -/
theorem addRatProg_computesRat {p₁ p₂ : WordProg} {d₁ d₂ : Prefix → ℚ}
    (h₁ : ComputesRat p₁ d₁) (h₂ : ComputesRat p₂ d₂) :
    ComputesRat (addRatProg p₁ p₂) (fun w => d₁ w + d₂ w) := by
  intro w
  obtain ⟨n₁, den₁, hd₁, hv₁, heq₁⟩ := h₁ w
  obtain ⟨n₂, den₂, hd₂, hv₂, heq₂⟩ := h₂ w
  refine ⟨n₁ * den₂ + n₂ * den₁, den₁ * den₂, Nat.mul_pos hd₁ hd₂, ?_, ?_⟩
  · simp [progVal, addRatProg, execProg, applyUnOp, applyBinOp, Val.fstVal, Val.sndVal,
      Val.asNat, show (execProg p₁ [.word w]).1 = .pair (.nat n₁) (.nat den₁) from hv₁,
      show (execProg p₂ [.word w]).1 = .pair (.nat n₂) (.nat den₂) from hv₂]
  · dsimp only
    rw [heq₁, heq₂]
    have hq₁ : (den₁ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hq₂ : (den₂ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [div_add_div _ _ hq₁ hq₂]
    push_cast
    ring

/-- Pointwise sum of two martingales is a martingale. -/
theorem isMartingale_add {d₁ d₂ : Prefix → ℚ} (h₁ : IsMartingale d₁) (h₂ : IsMartingale d₂) :
    IsMartingale (fun w => d₁ w + d₂ w) :=
  ⟨fun w => add_nonneg (h₁.1 w) (h₂.1 w), fun w => by
    have := h₁.2 w; have := h₂.2 w; linarith⟩

private theorem addRatProg_space_le {p₁ p₂ : WordProg} {d₁ d₂ : Prefix → ℚ}
    (h₁ : ComputesRat p₁ d₁) (h₂ : ComputesRat p₂ d₂) (w : Prefix) :
    progSpace (addRatProg p₁ p₂) [.word w] ≤
      8 * (w.length + 1 + progSpace p₁ [.word w] + progSpace p₂ [.word w] + 10) := by
  obtain ⟨n₁, den₁, _, hv₁, _⟩ := h₁ w
  obtain ⟨n₂, den₂, _, hv₂, _⟩ := h₂ w
  have hs₁ : valSize (progVal p₁ [.word w]) ≤ progSpace p₁ [.word w] :=
    valSize_le_progSpace p₁ [.word w]
  have hs₂ : valSize (progVal p₂ [.word w]) ≤ progSpace p₂ [.word w] :=
    valSize_le_progSpace p₂ [.word w]
  rw [hv₁] at hs₁
  rw [hv₂] at hs₂
  dsimp only [progSpace, valSize] at hs₁ hs₂
  have hm₁ : Nat.size (n₁ * den₂) ≤ Nat.size n₁ + Nat.size den₂ := nat_size_mul_le n₁ den₂
  have hm₂ : Nat.size (n₂ * den₁) ≤ Nat.size n₂ + Nat.size den₁ := nat_size_mul_le n₂ den₁
  have hm₃ : Nat.size (den₁ * den₂) ≤ Nat.size den₁ + Nat.size den₂ := nat_size_mul_le den₁ den₂
  have ha : Nat.size (n₁ * den₂ + n₂ * den₁) ≤
      Nat.size n₁ + Nat.size den₂ + Nat.size n₂ + Nat.size den₁ + 1 := by
    have := nat_size_add_le (n₁ * den₂) (n₂ * den₁)
    omega
  have h1e : (execProg p₁ [.word w]).1 = .pair (.nat n₁) (.nat den₁) := hv₁
  have h2e : (execProg p₂ [.word w]).1 = .pair (.nat n₂) (.nat den₂) := hv₂
  dsimp only [progSpace, addRatProg, execProg, List.getD, List.getElem?_cons_zero,
    List.getElem?_cons_succ, Option.getD_some]
  rw [h1e, h2e]
  dsimp only [applyUnOp, applyBinOp, Val.fstVal, Val.sndVal, Val.asNat, envSize, valSize]
  repeat' apply max_le
  all_goals omega

private theorem addRatProg_time_le {p₁ p₂ : WordProg} {d₁ d₂ : Prefix → ℚ}
    (h₁ : ComputesRat p₁ d₁) (h₂ : ComputesRat p₂ d₂) (w : Prefix) :
    progTime (addRatProg p₁ p₂) [.word w] ≤
      16 * (w.length + 1 + progTime p₁ [.word w] + progTime p₂ [.word w] + 10) := by
  obtain ⟨n₁, den₁, _, hv₁, _⟩ := h₁ w
  obtain ⟨n₂, den₂, _, hv₂, _⟩ := h₂ w
  have ht₁ : valSize (progVal p₁ [.word w]) ≤ progTime p₁ [.word w] :=
    valSize_le_progTime p₁ [.word w]
  have ht₂ : valSize (progVal p₂ [.word w]) ≤ progTime p₂ [.word w] :=
    valSize_le_progTime p₂ [.word w]
  rw [hv₁] at ht₁
  rw [hv₂] at ht₂
  dsimp only [progTime, valSize] at ht₁ ht₂
  have hm₁ : Nat.size (n₁ * den₂) ≤ Nat.size n₁ + Nat.size den₂ := nat_size_mul_le n₁ den₂
  have hm₂ : Nat.size (n₂ * den₁) ≤ Nat.size n₂ + Nat.size den₁ := nat_size_mul_le n₂ den₁
  have hm₃ : Nat.size (den₁ * den₂) ≤ Nat.size den₁ + Nat.size den₂ := nat_size_mul_le den₁ den₂
  have ha : Nat.size (n₁ * den₂ + n₂ * den₁) ≤
      Nat.size n₁ + Nat.size den₂ + Nat.size n₂ + Nat.size den₁ + 1 := by
    have := nat_size_add_le (n₁ * den₂) (n₂ * den₁)
    omega
  have h1e : (execProg p₁ [.word w]).1 = .pair (.nat n₁) (.nat den₁) := hv₁
  have h2e : (execProg p₂ [.word w]).1 = .pair (.nat n₂) (.nat den₂) := hv₂
  dsimp only [progTime, addRatProg, execProg, List.getD, List.getElem?_cons_zero,
    List.getElem?_cons_succ, Option.getD_some]
  rw [h1e, h2e]
  dsimp only [applyUnOp, applyBinOp, Val.fstVal, Val.sndVal, Val.asNat, valSize]
  omega

/-- Closure of `PSPACEMartingale` under exact rational addition `d₁ + d₂`. -/
theorem pspaceMartingale_add {d₁ d₂ : Prefix → ℚ}
    (h₁ : PSPACEMartingale d₁) (h₂ : PSPACEMartingale d₂) :
    PSPACEMartingale (fun w => d₁ w + d₂ w) := by
  rcases h₁ with ⟨hm₁, p₁, c₁, k₁, hc₁, hs₁⟩
  rcases h₂ with ⟨hm₂, p₂, c₂, k₂, hc₂, hs₂⟩
  let K : Nat := max (max k₁ k₂) 1
  refine ⟨isMartingale_add hm₁ hm₂, addRatProg p₁ p₂, 8 * (1 + c₁ + c₂ + 10), K,
    addRatProg_computesRat hc₁ hc₂, fun w => ?_⟩
  have hsp := addRatProg_space_le hc₁ hc₂ w
  have hb₁ := hs₁ w
  have hb₂ := hs₂ w
  have hpos : 1 ≤ w.length + 1 := by omega
  have hpow1 : (w.length + 1) ^ k₁ ≤ (w.length + 1) ^ K :=
    Nat.pow_le_pow_right hpos (le_trans (le_max_left _ _) (le_max_left _ _))
  have hpow2 : (w.length + 1) ^ k₂ ≤ (w.length + 1) ^ K :=
    Nat.pow_le_pow_right hpos (le_trans (le_max_right _ _) (le_max_left _ _))
  have hpow_lin : w.length + 1 ≤ (w.length + 1) ^ K :=
    Nat.le_self_pow (by dsimp only [K]; omega) (w.length + 1)
  have hpow_one : 1 ≤ (w.length + 1) ^ K := Nat.one_le_pow K _ hpos
  have hc1' : c₁ * (w.length + 1) ^ k₁ ≤ c₁ * (w.length + 1) ^ K := Nat.mul_le_mul_left c₁ hpow1
  have hc2' : c₂ * (w.length + 1) ^ k₂ ≤ c₂ * (w.length + 1) ^ K := Nat.mul_le_mul_left c₂ hpow2
  calc progSpace (addRatProg p₁ p₂) [.word w]
      ≤ 8 * (w.length + 1 + progSpace p₁ [.word w] + progSpace p₂ [.word w] + 10) := hsp
    _ ≤ 8 * ((w.length + 1) ^ K + c₁ * (w.length + 1) ^ K + c₂ * (w.length + 1) ^ K +
          10 * (w.length + 1) ^ K) := by
        apply Nat.mul_le_mul_left 8
        omega
    _ = 8 * (1 + c₁ + c₂ + 10) * (w.length + 1) ^ K := by ring

/-- Closure of `p2Martingale` under exact rational addition `d₁ + d₂`. -/
theorem p2Martingale_add {d₁ d₂ : Prefix → ℚ}
    (h₁ : p2Martingale d₁) (h₂ : p2Martingale d₂) :
    p2Martingale (fun w => d₁ w + d₂ w) := by
  rcases h₁ with ⟨hm₁, p₁, c₁, k₁, hc₁, ht₁⟩
  rcases h₂ with ⟨hm₂, p₂, c₂, k₂, hc₂, ht₂⟩
  let K : Nat := max (max k₁ k₂) 1
  let C : Nat := c₁ + c₂ + 12
  refine ⟨isMartingale_add hm₁ hm₂, addRatProg p₁ p₂, C, K,
    addRatProg_computesRat hc₁ hc₂, fun w => ?_⟩
  let L : Nat := Nat.log 2 (w.length + 2) + 1
  have hL : 1 ≤ L := by omega
  have hLK : 1 ≤ L ^ K := Nat.one_le_pow K L hL
  have hL_le : L ≤ L ^ K := Nat.le_self_pow (by dsimp only [K]; omega) L
  have hlog : w.length + 1 < 2 ^ L := by
    have := Nat.lt_pow_succ_log_self (by omega : 1 < 2) (w.length + 2)
    dsimp only [L]
    omega
  have ht := addRatProg_time_le hc₁ hc₂ w
  have hb₁ : progTime p₁ [.word w] ≤ 2 ^ ((c₁ + c₂ + 1) * L ^ K) := by
    refine le_trans (ht₁ w) (Nat.pow_le_pow_right (by omega) ?_)
    have hpow1 : L ^ k₁ ≤ L ^ K :=
      Nat.pow_le_pow_right hL (le_trans (le_max_left _ _) (le_max_left _ _))
    calc c₁ * L ^ k₁ ≤ c₁ * L ^ K := Nat.mul_le_mul_left c₁ hpow1
      _ ≤ (c₁ + c₂ + 1) * L ^ K := Nat.mul_le_mul_right _ (by omega)
  have hb₂ : progTime p₂ [.word w] ≤ 2 ^ ((c₁ + c₂ + 1) * L ^ K) := by
    refine le_trans (ht₂ w) (Nat.pow_le_pow_right (by omega) ?_)
    have hpow2 : L ^ k₂ ≤ L ^ K :=
      Nat.pow_le_pow_right hL (le_trans (le_max_right _ _) (le_max_left _ _))
    calc c₂ * L ^ k₂ ≤ c₂ * L ^ K := Nat.mul_le_mul_left c₂ hpow2
      _ ≤ (c₁ + c₂ + 1) * L ^ K := Nat.mul_le_mul_right _ (by omega)
  have hw_le : w.length + 1 ≤ 2 ^ ((c₁ + c₂ + 1) * L ^ K) := by
    refine le_trans (Nat.le_of_lt hlog) (Nat.pow_le_pow_right (by omega) ?_)
    calc L ≤ 1 * L ^ K := by rw [Nat.one_mul]; exact hL_le
      _ ≤ (c₁ + c₂ + 1) * L ^ K := Nat.mul_le_mul_right _ (by omega)
  have h10 : 10 ≤ 10 * 2 ^ ((c₁ + c₂ + 1) * L ^ K) :=
    Nat.le_mul_of_pos_right 10 Nat.one_le_two_pow
  calc progTime (addRatProg p₁ p₂) [.word w]
      ≤ 16 * (w.length + 1 + progTime p₁ [.word w] + progTime p₂ [.word w] + 10) := ht
    _ ≤ 16 * (13 * 2 ^ ((c₁ + c₂ + 1) * L ^ K)) := by
        apply Nat.mul_le_mul_left 16; omega
    _ ≤ 2 ^ 8 * 2 ^ ((c₁ + c₂ + 1) * L ^ K) := by
        have : 16 * 13 ≤ 2 ^ 8 := by decide
        have heq : 16 * (13 * 2 ^ ((c₁ + c₂ + 1) * L ^ K)) =
            (16 * 13) * 2 ^ ((c₁ + c₂ + 1) * L ^ K) := by ring
        rw [heq]; exact Nat.mul_le_mul_right _ this
    _ = 2 ^ (8 + (c₁ + c₂ + 1) * L ^ K) := (Nat.pow_add 2 _ _).symm
    _ ≤ 2 ^ (C * L ^ K) := by
        apply Nat.pow_le_pow_right (by omega)
        dsimp only [C]; nlinarith

/-- Binary union closure of `HasPSPACEMeasureZero`. -/
theorem hasPSPACEMeasureZero_union {X Y : Set Lang}
    (hX : HasPSPACEMeasureZero X) (hY : HasPSPACEMeasureZero Y) :
    HasPSPACEMeasureZero (X ∪ Y) := by
  rcases hX with ⟨d₁, hd₁, hS₁⟩
  rcases hY with ⟨d₂, hd₂, hS₂⟩
  refine ⟨fun w => d₁ w + d₂ w, pspaceMartingale_add hd₁ hd₂, fun A hA B => ?_⟩
  rcases hA with hAX | hAY
  · obtain ⟨m, hm⟩ := hS₁ A hAX B
    exact ⟨m, by have := hd₂.1.1 (charPrefix A m); linarith⟩
  · obtain ⟨m, hm⟩ := hS₂ A hAY B
    exact ⟨m, by have := hd₁.1.1 (charPrefix A m); linarith⟩

/-- Binary union closure of `HasP2MeasureZero`. -/
theorem hasP2MeasureZero_union {X Y : Set Lang}
    (hX : HasP2MeasureZero X) (hY : HasP2MeasureZero Y) :
    HasP2MeasureZero (X ∪ Y) := by
  rcases hX with ⟨d₁, hd₁, hS₁⟩
  rcases hY with ⟨d₂, hd₂, hS₂⟩
  refine ⟨fun w => d₁ w + d₂ w, p2Martingale_add hd₁ hd₂, fun A hA B => ?_⟩
  rcases hA with hAX | hAY
  · obtain ⟨m, hm⟩ := hS₁ A hAX B
    exact ⟨m, by have := hd₂.1.1 (charPrefix A m); linarith⟩
  · obtain ⟨m, hm⟩ := hS₂ A hAY B
    exact ⟨m, by have := hd₁.1.1 (charPrefix A m); linarith⟩

/-- Finite union closure of `HasPSPACEMeasureZero`: any finite indexed family of `pspace`-measure-zero
classes has a `pspace`-measure-zero union. -/
theorem hasPSPACEMeasureZero_finUnion (F : Nat → Set Lang) (k : Nat)
    (hF : ∀ i < k, HasPSPACEMeasureZero (F i)) :
    HasPSPACEMeasureZero (⋃ i < k, F i) := by
  induction k with
  | zero =>
      refine hasPSPACEMeasureZero_subset ?_ (hasEMeasureZero_imp_hasPSPACEMeasureZero hasEMeasureZero_empty)
      intro A hA
      simp only [Set.mem_iUnion, exists_prop] at hA
      obtain ⟨i, hi, _⟩ := hA
      omega
  | succ k ih =>
      have hprev := ih (fun i hi => hF i (Nat.lt_succ_of_lt hi))
      have hlast := hF k (Nat.lt_succ_self k)
      refine hasPSPACEMeasureZero_subset ?_ (hasPSPACEMeasureZero_union hprev hlast)
      intro A hA
      simp only [Set.mem_iUnion, exists_prop] at hA
      obtain ⟨i, hi, hAi⟩ := hA
      by_cases hik : i < k
      · exact Or.inl (Set.mem_iUnion₂.mpr ⟨i, hik, hAi⟩)
      · have heq : i = k := by omega
        subst heq
        exact Or.inr hAi

/-- Finite union closure of `HasP2MeasureZero`. -/
theorem hasP2MeasureZero_finUnion (F : Nat → Set Lang) (k : Nat)
    (hF : ∀ i < k, HasP2MeasureZero (F i)) :
    HasP2MeasureZero (⋃ i < k, F i) := by
  induction k with
  | zero =>
      refine hasP2MeasureZero_subset ?_ (hasEMeasureZero_imp_hasP2MeasureZero hasEMeasureZero_empty)
      intro A hA
      simp only [Set.mem_iUnion, exists_prop] at hA
      obtain ⟨i, hi, _⟩ := hA
      omega
  | succ k ih =>
      have hprev := ih (fun i hi => hF i (Nat.lt_succ_of_lt hi))
      have hlast := hF k (Nat.lt_succ_self k)
      refine hasP2MeasureZero_subset ?_ (hasP2MeasureZero_union hprev hlast)
      intro A hA
      simp only [Set.mem_iUnion, exists_prop] at hA
      obtain ⟨i, hi, hAi⟩ := hA
      by_cases hik : i < k
      · exact Or.inl (Set.mem_iUnion₂.mpr ⟨i, hik, hAi⟩)
      · have heq : i = k := by omega
        subst heq
        exact Or.inr hAi

end PNP.Lutz92SpaceBoundedMeasureAndCircuitCore
