/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Nat.Pairing
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Concrete Clocked Oracle Machines and the Relativized Second Level (`Σ_2^{P,A}` vs `Π_2^{P,A}`)

This module builds a self-contained, syntactic, clocked polynomial-time oracle machine model for
Theodore P. Baker and Alan L. Selman, *"A second step toward the polynomial hierarchy"*,
*Theoretical Computer Science* **8**(2):177–187 (1979), `doi:10.1016/0304-3975(79)90043-4`.

## Architecture

1. **Words, Oracles, `BitVec` Grids, and Polynomial Bounds (Section 1):**
   Defines binary words (`Word := List Bool`), oracles (`Oracle := Word → Bool`), unary words
   `unaryWord n := List.replicate n true`, bijections between `BitVec n` and length-`n` words,
   disjoint even-length pair encodings `encodePair y z` (length `2n`) and odd-length encodings
   `encodeOdd y` (length `2n + 1`), and explicit `PolyBound` polynomials `c * (n + 1)^d` with a
   constructive exponential-dominance witness `expDominanceLen`.
2. **Concrete Clocked Oracle Automata (Section 2):**
   Defines finite instruction-table oracle programs (`OracleInstr`, `OracleProgram`) equipped with
   an input tape `x`, two witness tapes `u, v`, a unary polynomial clock tape `clockBuf`, a query
   tape `qRev`, and a work stack `wStk`. Proves exact query-count (`traceQueries_length_le`),
   query-length (`traceQueries_word_length_le`), and oracle-agreement (`runSteps_congr_on_trace`)
   invariants, structural register-masking/swapping simulations, and a computable surjection
   `enumWitnessMachine : Nat → WitnessOracleMachine`.
3. **Relativized Complexity Classes `P^A`, `NP^A`, `co-NP^A`, `Σ_2^{P,A}`, `Π_2^{P,A}` (Section 3):**
   Defines concrete relativized acceptance predicates and executable Boolean evaluators, proving
   exact complement duality (`InSigma2P A L ↔ InPi2P A (compLang L)`, `InNP A L ↔ InCoNP A (compLang L)`)
   and full hierarchy monotonicity (`P^A ⊆ NP^A ∩ co-NP^A` and `NP^A ∪ co-NP^A ⊆ Σ_2^{P,A} ∩ Π_2^{P,A}`).
4. **Baker–Selman Test Language `bs79Lang A` and Odd-Slice BGS Language `bgsOddLang A` (Section 4):**
   Constructs concrete linear-time, single-query oracle programs proving `bs79Lang A ∈ Π_2^{P,A}`,
   `compLang (bs79Lang A) ∈ Σ_2^{P,A}`, and `bgsOddLang A ∈ NP^A` for every oracle `A`.
-/

set_option autoImplicit false

namespace PNP.BS79Sigma2OracleMachineCore

/-! ## Section 1: Words, Oracles, `BitVec` Encodings, and Polynomial Bounds -/

/-- Binary words over `{false, true}`. -/
abbrev Word := List Bool

/-- An oracle is a total Boolean predicate on binary words. -/
abbrev Oracle := Word → Bool

/-- A decision language is a total Boolean predicate on binary words. -/
abbrev Lang := Word → Bool

/-- Pointwise Boolean complement of a language. -/
def compLang (L : Lang) : Lang := fun x => !L x

/-- Complementing a language twice recovers the original language. -/
@[simp] theorem compLang_compLang (L : Lang) : compLang (compLang L) = L := by
  funext x
  simp [compLang]

/-- The canonical unary word `1^n` of length `n`. -/
def unaryWord (n : Nat) : Word := List.replicate n true

/-- Length of `unaryWord n`. -/
@[simp] theorem unaryWord_length (n : Nat) : (unaryWord n).length = n :=
  List.length_replicate

/-- Decidable test checking whether every bit of `x` is `true` (i.e., `x = 1^|x|`). -/
def isUnary (x : Word) : Bool := x.all id

/-- `isUnary x = true` iff `x` equals `unaryWord x.length`. -/
theorem isUnary_iff_eq_unaryWord (x : Word) :
    isUnary x = true ↔ x = unaryWord x.length := by
  induction x with
  | nil => simp [isUnary, unaryWord]
  | cons b bs ih =>
      cases b with
      | false =>
          simp [isUnary, unaryWord, List.replicate_succ]
      | true =>
          simp only [isUnary, List.all_cons, id_eq, Bool.true_and, unaryWord, List.length_cons,
            List.replicate_succ, List.cons.injEq, true_and]
          exact ih

/-- Every `unaryWord n` satisfies `isUnary`. -/
@[simp] theorem isUnary_unaryWord (n : Nat) : isUnary (unaryWord n) = true :=
  (isUnary_iff_eq_unaryWord (unaryWord n)).mpr (by simp [unaryWord])

/-- Decode a binary word into its LSB-first natural number value. -/
def bitsToNat : Word → Nat
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * bitsToNat bs

/-- Bit `i` of `bitsToNat w` equals `w[i]` for `i < w.length`, and `false` otherwise. -/
theorem testBit_bitsToNat : ∀ (w : Word) (i : Nat),
    (bitsToNat w).testBit i = if h : i < w.length then w[i] else false
  | [], i => by simp [bitsToNat]
  | b :: bs, 0 => by
      cases b <;> simp [bitsToNat, Nat.testBit_zero]
  | b :: bs, i + 1 => by
      have hdiv : bitsToNat (b :: bs) / 2 = bitsToNat bs := by
        cases b
        · simp [bitsToNat]
        · simp [bitsToNat]; omega
      rw [Nat.testBit_succ, hdiv, testBit_bitsToNat bs i]
      by_cases hi : i < bs.length
      · simp [hi]
      · simp [hi]

/-- Convert an `n`-bit vector into a length-`n` binary word (LSB-first). -/
def bitVecToWord {n : Nat} (v : BitVec n) : Word :=
  List.ofFn fun i : Fin n => v.getLsbD i.val

/-- Length of `bitVecToWord v`. -/
@[simp] theorem bitVecToWord_length {n : Nat} (v : BitVec n) : (bitVecToWord v).length = n := by
  simp [bitVecToWord]

/-- Indexing into `bitVecToWord v`. -/
theorem bitVecToWord_getElem {n : Nat} (v : BitVec n) (i : Nat) (hi : i < n) :
    (bitVecToWord v)[i]'(by simpa using hi) = v.getLsbD i := by
  simp only [bitVecToWord, List.getElem_ofFn]

/-- Casting a `BitVec` along a width equality preserves `bitVecToWord`. -/
@[simp] theorem bitVecToWord_cast {m n : Nat} (h : m = n) (v : BitVec m) :
    bitVecToWord (v.cast h) = bitVecToWord v := by
  subst h
  rfl

/-- Convert a binary word `w` into a `BitVec w.length` (LSB-first). -/
def wordToBitVec (w : Word) : BitVec w.length :=
  BitVec.ofNat w.length (bitsToNat w)

/-- `bitVecToWord` is right-inverse to `wordToBitVec`. -/
theorem bitVecToWord_wordToBitVec (w : Word) : bitVecToWord (wordToBitVec w) = w := by
  apply List.ext_getElem
  · simp
  · intro i hi1 hi2
    rw [bitVecToWord_getElem (wordToBitVec w) i (by simpa using hi1)]
    rw [wordToBitVec, BitVec.getLsbD_ofNat, testBit_bitsToNat]
    simp [hi2]

/-- `bitVecToWord` is injective on `BitVec n`. -/
theorem bitVecToWord_injective {n : Nat} : Function.Injective (@bitVecToWord n) := by
  intro v₁ v₂ h
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hget : (bitVecToWord v₁)[i]'(by simpa using hi) =
      (bitVecToWord v₂)[i]'(by simpa using hi) := by
    simp [h]
  simpa [bitVecToWord_getElem _ i hi] using hget

/-- Every length-`n` word is the image of a unique `BitVec n`. -/
theorem exists_bitVec_of_length {n : Nat} {w : Word} (hw : w.length = n) :
    ∃ v : BitVec n, bitVecToWord v = w := by
  subst hw
  exact ⟨wordToBitVec w, bitVecToWord_wordToBitVec w⟩

/-- Canonical `2n`-bit pair encoding `⟨y, z⟩ := bitVecToWord y ++ bitVecToWord z`. -/
def encodePair {n : Nat} (y z : BitVec n) : Word :=
  bitVecToWord y ++ bitVecToWord z

/-- `encodePair y z` has exact length `2 * n`. -/
@[simp] theorem encodePair_length {n : Nat} (y z : BitVec n) :
    (encodePair y z).length = 2 * n := by
  simp [encodePair, Nat.two_mul]

/-- `encodePair` is injective on `BitVec n × BitVec n`. -/
theorem encodePair_injective {n : Nat} {y₁ z₁ y₂ z₂ : BitVec n}
    (h : encodePair y₁ z₁ = encodePair y₂ z₂) : y₁ = y₂ ∧ z₁ = z₂ := by
  unfold encodePair at h
  have hlen : (bitVecToWord y₁).length = (bitVecToWord y₂).length := by simp
  have ⟨hy, hz⟩ := List.append_inj h hlen
  exact ⟨bitVecToWord_injective hy, bitVecToWord_injective hz⟩

/-- Extract the pair `(y, z)` from a `2n`-bit word `w`. -/
def decodePair (n : Nat) (w : Word) (hw : w.length = 2 * n) : BitVec n × BitVec n :=
  have hy : (w.take n).length = n := by simp [hw]; omega
  have hz : (w.drop n).length = n := by simp [hw]; omega
  ((wordToBitVec (w.take n)).cast hy, (wordToBitVec (w.drop n)).cast hz)

/-- `encodePair` inverts `decodePair` on every `2n`-bit word. -/
theorem encodePair_decodePair (n : Nat) (w : Word) (hw : w.length = 2 * n) :
    encodePair (decodePair n w hw).1 (decodePair n w hw).2 = w := by
  unfold encodePair decodePair
  simp only [bitVecToWord_cast, bitVecToWord_wordToBitVec, List.take_append_drop]

/-- `decodePair` inverts `encodePair`. -/
theorem decodePair_encodePair {n : Nat} (y z : BitVec n) :
    decodePair n (encodePair y z) (encodePair_length y z) = (y, z) := by
  have h := encodePair_decodePair n (encodePair y z) (encodePair_length y z)
  have ⟨h1, h2⟩ := encodePair_injective h
  exact Prod.ext h1 h2

/-- Canonical `(2n + 1)`-bit odd-slice encoding for the companion BGS `NP^A \ co-NP^A` language. -/
def encodeOdd {n : Nat} (y : BitVec n) : Word :=
  true :: bitVecToWord y ++ List.replicate n false

/-- `encodeOdd y` has exact odd length `2 * n + 1`. -/
@[simp] theorem encodeOdd_length {n : Nat} (y : BitVec n) :
    (encodeOdd y).length = 2 * n + 1 := by
  simp [encodeOdd]
  omega

/-- `encodeOdd` is injective on `BitVec n`. -/
theorem encodeOdd_injective {n : Nat} {y₁ y₂ : BitVec n}
    (h : encodeOdd y₁ = encodeOdd y₂) : y₁ = y₂ := by
  unfold encodeOdd at h
  simp only [List.cons_append, List.cons.injEq, true_and] at h
  have hlen : (bitVecToWord y₁).length = (bitVecToWord y₂).length := by simp
  exact bitVecToWord_injective (List.append_inj h hlen).1

/-- Even-length `encodePair` words and odd-length `encodeOdd` words never collide. -/
theorem encodePair_ne_encodeOdd {n m : Nat} (y z : BitVec n) (u : BitVec m) :
    encodePair y z ≠ encodeOdd u := by
  intro h
  have hlen := congrArg List.length h
  simp at hlen
  omega

/-- Explicit polynomial bound `coeff * (n + 1) ^ deg`. -/
structure PolyBound where
  -- Leading nonnegative integer coefficient.
  coeff : Nat
  -- Polynomial degree.
  deg : Nat
  deriving DecidableEq, Repr

/-- Evaluate a `PolyBound` at input length `n`. -/
def PolyBound.eval (p : PolyBound) (n : Nat) : Nat :=
  p.coeff * (n + 1) ^ p.deg

/-- Constant polynomial `c`. -/
def PolyBound.const (c : Nat) : PolyBound := ⟨c, 0⟩

/-- Linear polynomial `c * (n + 1)`. -/
def PolyBound.linear (c : Nat) : PolyBound := ⟨c, 1⟩

/-- Sum-dominating polynomial bound for two polynomials. -/
def PolyBound.add (p q : PolyBound) : PolyBound :=
  ⟨p.coeff + q.coeff, max p.deg q.deg⟩

/-- Scalar multiple of a polynomial bound. -/
def PolyBound.scale (k : Nat) (p : PolyBound) : PolyBound :=
  ⟨k * p.coeff, p.deg⟩

/-- Evaluation of `PolyBound.const`. -/
@[simp] theorem PolyBound.eval_const (c n : Nat) : (PolyBound.const c).eval n = c := by
  simp [PolyBound.const, PolyBound.eval]

/-- Evaluation of `PolyBound.linear`. -/
@[simp] theorem PolyBound.eval_linear (c n : Nat) : (PolyBound.linear c).eval n = c * (n + 1) := by
  simp [PolyBound.linear, PolyBound.eval]

/-- Evaluation of `PolyBound.scale`. -/
@[simp] theorem PolyBound.eval_scale (k : Nat) (p : PolyBound) (n : Nat) :
    (p.scale k).eval n = k * p.eval n := by
  simp [PolyBound.scale, PolyBound.eval, Nat.mul_assoc]

/-- `PolyBound.add` dominates the sum of its operands at every `n`. -/
theorem PolyBound.le_eval_add (p q : PolyBound) (n : Nat) :
    p.eval n + q.eval n ≤ (p.add q).eval n := by
  unfold PolyBound.add PolyBound.eval
  rw [Nat.add_mul]
  have h1 : (n + 1) ^ p.deg ≤ (n + 1) ^ max p.deg q.deg :=
    Nat.pow_le_pow_right (Nat.succ_pos n) (Nat.le_max_left _ _)
  have h2 : (n + 1) ^ q.deg ≤ (n + 1) ^ max p.deg q.deg :=
    Nat.pow_le_pow_right (Nat.succ_pos n) (Nat.le_max_right _ _)
  exact Nat.add_le_add (Nat.mul_le_mul_left p.coeff h1) (Nat.mul_le_mul_left q.coeff h2)

/-- `PolyBound.eval` is monotone in `n`. -/
theorem PolyBound.eval_mono (p : PolyBound) {n m : Nat} (h : n ≤ m) :
    p.eval n ≤ p.eval m := by
  unfold PolyBound.eval
  exact Nat.mul_le_mul_left p.coeff (Nat.pow_le_pow_left (Nat.succ_le_succ h) p.deg)

/-- Elementary quadratic-vs-exponential inequality: `k^2 ≤ 2^k` for all `k ≥ 4`. -/
theorem sq_le_two_pow {k : Nat} (hk : 4 ≤ k) : k * k ≤ 2 ^ k := by
  induction k with
  | zero => omega
  | succ m ih =>
      by_cases hm : m = 3
      · subst hm; decide
      · have hm4 : 4 ≤ m := by omega
        have hih := ih hm4
        have hlin : 2 * m + 1 ≤ m * m := by nlinarith
        calc (m + 1) * (m + 1) = m * m + (2 * m + 1) := by ring
          _ ≤ m * m + m * m := Nat.add_le_add_left hlin _
          _ = 2 * (m * m) := by ring
          _ ≤ 2 * 2 ^ m := Nat.mul_le_mul_left 2 hih
          _ = 2 ^ (m + 1) := by rw [Nat.pow_succ, Nat.mul_comm]

/-- Constructive input length `2^s` at which `2^n` strictly exceeds `p.eval n` and `n ≥ minN`. -/
def expDominanceLen (p : PolyBound) (minN : Nat) : Nat :=
  2 ^ max (minN + 1) (p.coeff + p.deg + 4)

/-- `expDominanceLen p minN` is at least `minN + 1`. -/
theorem minN_lt_expDominanceLen (p : PolyBound) (minN : Nat) :
    minN < expDominanceLen p minN := by
  unfold expDominanceLen
  have h1 : minN + 1 ≤ max (minN + 1) (p.coeff + p.deg + 4) := Nat.le_max_left _ _
  have h2 : max (minN + 1) (p.coeff + p.deg + 4) < 2 ^ max (minN + 1) (p.coeff + p.deg + 4) :=
    Nat.lt_two_pow_self
  omega

/-- At `n = expDominanceLen p minN`, `p.eval n < 2^n`. -/
theorem eval_lt_two_pow_expDominanceLen (p : PolyBound) (minN : Nat) :
    p.eval (expDominanceLen p minN) < 2 ^ expDominanceLen p minN := by
  set s := max (minN + 1) (p.coeff + p.deg + 4)
  have hs_ge : p.coeff + p.deg + 4 ≤ s := Nat.le_max_right _ _
  have hs4 : 4 ≤ s := by omega
  have hc_lt : p.coeff < 2 ^ p.coeff := Nat.lt_two_pow_self
  have hn_le : 2 ^ s + 1 ≤ 2 ^ (s + 1) := by
    have hpos : 1 ≤ 2 ^ s := Nat.one_le_pow s 2 (by decide)
    rw [Nat.pow_succ]
    omega
  have hpow : (2 ^ s + 1) ^ p.deg ≤ 2 ^ ((s + 1) * p.deg) := by
    calc (2 ^ s + 1) ^ p.deg ≤ (2 ^ (s + 1)) ^ p.deg := Nat.pow_le_pow_left hn_le p.deg
      _ = 2 ^ ((s + 1) * p.deg) := by rw [← Nat.pow_mul]
  have hexp : p.coeff + (s + 1) * p.deg ≤ 2 ^ s := by
    have hsq : s * s ≤ 2 ^ s := sq_le_two_pow hs4
    have hcd : p.coeff + (s + 1) * p.deg ≤ s * s := by
      have hc : p.coeff + 4 ≤ s := by omega
      have hd : p.deg + 4 ≤ s := by omega
      nlinarith
    exact le_trans hcd hsq
  have h1 : p.coeff * (2 ^ s + 1) ^ p.deg < 2 ^ p.coeff * 2 ^ ((s + 1) * p.deg) := by
    have hpos : 0 < (2 ^ s + 1) ^ p.deg := Nat.pow_pos (Nat.succ_pos _)
    calc p.coeff * (2 ^ s + 1) ^ p.deg
        < 2 ^ p.coeff * (2 ^ s + 1) ^ p.deg := Nat.mul_lt_mul_of_pos_right hc_lt hpos
      _ ≤ 2 ^ p.coeff * 2 ^ ((s + 1) * p.deg) := Nat.mul_le_mul_left _ hpow
  have h2 : 2 ^ p.coeff * 2 ^ ((s + 1) * p.deg) ≤ 2 ^ (2 ^ s) := by
    rw [← Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) hexp
  exact lt_of_lt_of_le h1 h2

/-! ## Section 2: Concrete Clocked Oracle Automaton and Computable Enumeration -/

/-- Instruction set of the concrete clocked oracle automaton. -/
inductive OracleInstr : Type
  | halt (ans : Bool)
  | nop (next : Nat)
  | readX (onFalse onTrue onEnd : Nat)
  | readU (onFalse onTrue onEnd : Nat)
  | readV (onFalse onTrue onEnd : Nat)
  | readClock (onTick onEnd : Nat)
  | pushQ (b : Bool) (next : Nat)
  | clearQ (next : Nat)
  | queryOracle (onFalse onTrue : Nat)
  | pushW (b : Bool) (next : Nat)
  | popW (onFalse onTrue onEnd : Nat)
  deriving DecidableEq, Repr

/-- A finite instruction table indexed by program counter `pc : Nat`. -/
abbrev OracleProgram := List OracleInstr

/-- Instantaneous configuration of a clocked oracle automaton. -/
structure OracleCfg where
  -- Program counter.
  pc : Nat
  -- Remaining input tape `x`.
  xBuf : Word
  -- Remaining first witness tape `u`.
  uBuf : Word
  -- Remaining second witness tape `v`.
  vBuf : Word
  -- Remaining unary clock tape `1^{T(|x|)}`.
  clockBuf : Word
  -- Reversed oracle query tape (head is most recently pushed bit).
  qRev : Word
  -- Auxiliary binary work stack.
  wStk : Word
  deriving DecidableEq, Repr

/-- Initial configuration for input `x`, witnesses `u, v`, and unary clock length `clockLen`. -/
def initCfg (x u v : Word) (clockLen : Nat) : OracleCfg :=
  { pc := 0
    xBuf := x
    uBuf := u
    vBuf := v
    clockBuf := List.replicate clockLen true
    qRev := []
    wStk := [] }

/-- Concrete polynomial step and query budget `3 * tb.eval n + 16`. -/
def stepBudget (tb : PolyBound) (n : Nat) : Nat :=
  3 * tb.eval n + 16

/-- `stepBudget` is bounded by an explicit `PolyBound`. -/
def stepBudgetPoly (tb : PolyBound) : PolyBound :=
  (tb.scale 3).add (PolyBound.const 16)

/-- `stepBudget tb n ≤ (stepBudgetPoly tb).eval n` for all `n`. -/
theorem stepBudget_le_poly (tb : PolyBound) (n : Nat) :
    stepBudget tb n ≤ (stepBudgetPoly tb).eval n := by
  unfold stepBudget stepBudgetPoly
  have h := PolyBound.le_eval_add (tb.scale 3) (PolyBound.const 16) n
  simpa using h

/-- Execute `prog` with oracle `A` for at most `steps` transitions from configuration `cfg`. -/
def runSteps (prog : OracleProgram) (A : Oracle) : Nat → OracleCfg → Bool
  | 0, _ => false
  | steps + 1, cfg =>
      match prog[cfg.pc]? with
      | none => false
      | some (.halt ans) => ans
      | some (.nop nxt) => runSteps prog A steps { cfg with pc := nxt }
      | some (.readX f t e) =>
          match cfg.xBuf with
          | [] => runSteps prog A steps { cfg with pc := e }
          | false :: xs => runSteps prog A steps { cfg with pc := f, xBuf := xs }
          | true :: xs => runSteps prog A steps { cfg with pc := t, xBuf := xs }
      | some (.readU f t e) =>
          match cfg.uBuf with
          | [] => runSteps prog A steps { cfg with pc := e }
          | false :: us => runSteps prog A steps { cfg with pc := f, uBuf := us }
          | true :: us => runSteps prog A steps { cfg with pc := t, uBuf := us }
      | some (.readV f t e) =>
          match cfg.vBuf with
          | [] => runSteps prog A steps { cfg with pc := e }
          | false :: vs => runSteps prog A steps { cfg with pc := f, vBuf := vs }
          | true :: vs => runSteps prog A steps { cfg with pc := t, vBuf := vs }
      | some (.readClock tk e) =>
          match cfg.clockBuf with
          | [] => runSteps prog A steps { cfg with pc := e }
          | _ :: cs => runSteps prog A steps { cfg with pc := tk, clockBuf := cs }
      | some (.pushQ b nxt) =>
          runSteps prog A steps { cfg with pc := nxt, qRev := b :: cfg.qRev }
      | some (.clearQ nxt) =>
          runSteps prog A steps { cfg with pc := nxt, qRev := [] }
      | some (.queryOracle f t) =>
          let q := cfg.qRev.reverse
          let nxt := if A q then t else f
          runSteps prog A steps { cfg with pc := nxt, qRev := [] }
      | some (.pushW b nxt) =>
          runSteps prog A steps { cfg with pc := nxt, wStk := b :: cfg.wStk }
      | some (.popW f t e) =>
          match cfg.wStk with
          | [] => runSteps prog A steps { cfg with pc := e }
          | false :: ws => runSteps prog A steps { cfg with pc := f, wStk := ws }
          | true :: ws => runSteps prog A steps { cfg with pc := t, wStk := ws }

/-- List of all oracle query words issued during `runSteps prog A steps cfg`. -/
def traceQueries (prog : OracleProgram) (A : Oracle) : Nat → OracleCfg → List Word
  | 0, _ => []
  | steps + 1, cfg =>
      match prog[cfg.pc]? with
      | none => []
      | some (.halt _) => []
      | some (.nop nxt) => traceQueries prog A steps { cfg with pc := nxt }
      | some (.readX f t e) =>
          match cfg.xBuf with
          | [] => traceQueries prog A steps { cfg with pc := e }
          | false :: xs => traceQueries prog A steps { cfg with pc := f, xBuf := xs }
          | true :: xs => traceQueries prog A steps { cfg with pc := t, xBuf := xs }
      | some (.readU f t e) =>
          match cfg.uBuf with
          | [] => traceQueries prog A steps { cfg with pc := e }
          | false :: us => traceQueries prog A steps { cfg with pc := f, uBuf := us }
          | true :: us => traceQueries prog A steps { cfg with pc := t, uBuf := us }
      | some (.readV f t e) =>
          match cfg.vBuf with
          | [] => traceQueries prog A steps { cfg with pc := e }
          | false :: vs => traceQueries prog A steps { cfg with pc := f, vBuf := vs }
          | true :: vs => traceQueries prog A steps { cfg with pc := t, vBuf := vs }
      | some (.readClock tk e) =>
          match cfg.clockBuf with
          | [] => traceQueries prog A steps { cfg with pc := e }
          | _ :: cs => traceQueries prog A steps { cfg with pc := tk, clockBuf := cs }
      | some (.pushQ b nxt) =>
          traceQueries prog A steps { cfg with pc := nxt, qRev := b :: cfg.qRev }
      | some (.clearQ nxt) =>
          traceQueries prog A steps { cfg with pc := nxt, qRev := [] }
      | some (.queryOracle f t) =>
          let q := cfg.qRev.reverse
          let nxt := if A q then t else f
          q :: traceQueries prog A steps { cfg with pc := nxt, qRev := [] }
      | some (.pushW b nxt) =>
          traceQueries prog A steps { cfg with pc := nxt, wStk := b :: cfg.wStk }
      | some (.popW f t e) =>
          match cfg.wStk with
          | [] => traceQueries prog A steps { cfg with pc := e }
          | false :: ws => traceQueries prog A steps { cfg with pc := f, wStk := ws }
          | true :: ws => traceQueries prog A steps { cfg with pc := t, wStk := ws }

/-- A `steps`-step execution makes at most `steps` oracle queries. -/
theorem traceQueries_length_le (prog : OracleProgram) (A : Oracle) :
    ∀ (steps : Nat) (cfg : OracleCfg), (traceQueries prog A steps cfg).length ≤ steps
  | 0, _ => Nat.le_refl 0
  | steps + 1, cfg => by
      simp only [traceQueries]
      cases h : prog[cfg.pc]? with
      | none => simp
      | some instr =>
          cases instr with
          | halt _ => simp
          | nop _ => exact Nat.le_succ_of_le (traceQueries_length_le prog A steps _)
          | readX _ _ _ =>
              cases cfg.xBuf with
              | nil => exact Nat.le_succ_of_le (traceQueries_length_le prog A steps _)
              | cons b bs =>
                  cases b <;> exact Nat.le_succ_of_le (traceQueries_length_le prog A steps _)
          | readU _ _ _ =>
              cases cfg.uBuf with
              | nil => exact Nat.le_succ_of_le (traceQueries_length_le prog A steps _)
              | cons b bs =>
                  cases b <;> exact Nat.le_succ_of_le (traceQueries_length_le prog A steps _)
          | readV _ _ _ =>
              cases cfg.vBuf with
              | nil => exact Nat.le_succ_of_le (traceQueries_length_le prog A steps _)
              | cons b bs =>
                  cases b <;> exact Nat.le_succ_of_le (traceQueries_length_le prog A steps _)
          | readClock _ _ =>
              cases cfg.clockBuf with
              | nil => exact Nat.le_succ_of_le (traceQueries_length_le prog A steps _)
              | cons _ _ => exact Nat.le_succ_of_le (traceQueries_length_le prog A steps _)
          | pushQ _ _ => exact Nat.le_succ_of_le (traceQueries_length_le prog A steps _)
          | clearQ _ => exact Nat.le_succ_of_le (traceQueries_length_le prog A steps _)
          | queryOracle _ _ =>
              simp only [List.length_cons]
              exact Nat.succ_le_succ (traceQueries_length_le prog A steps _)
          | pushW _ _ => exact Nat.le_succ_of_le (traceQueries_length_le prog A steps _)
          | popW _ _ _ =>
              cases cfg.wStk with
              | nil => exact Nat.le_succ_of_le (traceQueries_length_le prog A steps _)
              | cons b bs =>
                  cases b <;> exact Nat.le_succ_of_le (traceQueries_length_le prog A steps _)

/-- Every word queried during a `steps`-step run has length at most `cfg.qRev.length + steps`. -/
theorem traceQueries_word_length_le (prog : OracleProgram) (A : Oracle) :
    ∀ (steps : Nat) (cfg : OracleCfg) (w : Word),
      w ∈ traceQueries prog A steps cfg → w.length ≤ cfg.qRev.length + steps
  | 0, _, _, hw => by simp [traceQueries] at hw
  | steps + 1, cfg, w, hw => by
      simp only [traceQueries] at hw
      cases h : prog[cfg.pc]? with
      | none => simp [h] at hw
      | some instr =>
          rw [h] at hw
          cases instr with
          | halt _ => simp at hw
          | nop nxt =>
              have ih := traceQueries_word_length_le prog A steps { cfg with pc := nxt } w hw
              dsimp at ih; omega
          | readX f t e =>
              cases hx : cfg.xBuf with
              | nil =>
                  rw [hx] at hw; dsimp only at hw
                  have ih := traceQueries_word_length_le prog A steps _ w hw
                  dsimp at ih; omega
              | cons b bs =>
                  rw [hx] at hw; dsimp only at hw
                  cases b with
                  | false =>
                      have ih := traceQueries_word_length_le prog A steps _ w hw
                      dsimp at ih; omega
                  | true =>
                      have ih := traceQueries_word_length_le prog A steps _ w hw
                      dsimp at ih; omega
          | readU f t e =>
              cases hu : cfg.uBuf with
              | nil =>
                  rw [hu] at hw; dsimp only at hw
                  have ih := traceQueries_word_length_le prog A steps _ w hw
                  dsimp at ih; omega
              | cons b bs =>
                  rw [hu] at hw; dsimp only at hw
                  cases b with
                  | false =>
                      have ih := traceQueries_word_length_le prog A steps _ w hw
                      dsimp at ih; omega
                  | true =>
                      have ih := traceQueries_word_length_le prog A steps _ w hw
                      dsimp at ih; omega
          | readV f t e =>
              cases hv : cfg.vBuf with
              | nil =>
                  rw [hv] at hw; dsimp only at hw
                  have ih := traceQueries_word_length_le prog A steps _ w hw
                  dsimp at ih; omega
              | cons b bs =>
                  rw [hv] at hw; dsimp only at hw
                  cases b with
                  | false =>
                      have ih := traceQueries_word_length_le prog A steps _ w hw
                      dsimp at ih; omega
                  | true =>
                      have ih := traceQueries_word_length_le prog A steps _ w hw
                      dsimp at ih; omega
          | readClock tk e =>
              cases hc : cfg.clockBuf with
              | nil =>
                  rw [hc] at hw; dsimp only at hw
                  have ih := traceQueries_word_length_le prog A steps _ w hw
                  dsimp at ih; omega
              | cons _ cs =>
                  rw [hc] at hw; dsimp only at hw
                  have ih := traceQueries_word_length_le prog A steps _ w hw
                  dsimp at ih; omega
          | pushQ b nxt =>
              have ih := traceQueries_word_length_le prog A steps
                { cfg with pc := nxt, qRev := b :: cfg.qRev } w hw
              simp only [List.length_cons] at ih; omega
          | clearQ nxt =>
              have ih := traceQueries_word_length_le prog A steps
                { cfg with pc := nxt, qRev := [] } w hw
              simp only [List.length_nil] at ih; omega
          | queryOracle f t =>
              simp only [List.mem_cons] at hw
              rcases hw with rfl | htail
              · simp
              · have ih := traceQueries_word_length_le prog A steps
                  { cfg with pc := if A cfg.qRev.reverse then t else f, qRev := [] } w htail
                simp only [List.length_nil] at ih; omega
          | pushW b nxt =>
              have ih := traceQueries_word_length_le prog A steps
                { cfg with pc := nxt, wStk := b :: cfg.wStk } w hw
              dsimp at ih; omega
          | popW f t e =>
              cases hwStk : cfg.wStk with
              | nil =>
                  rw [hwStk] at hw; dsimp only at hw
                  have ih := traceQueries_word_length_le prog A steps _ w hw
                  dsimp at ih; omega
              | cons b bs =>
                  rw [hwStk] at hw; dsimp only at hw
                  cases b with
                  | false =>
                      have ih := traceQueries_word_length_le prog A steps _ w hw
                      dsimp at ih; omega
                  | true =>
                      have ih := traceQueries_word_length_le prog A steps _ w hw
                      dsimp at ih; omega

/-- If two oracles agree on every word in `traceQueries prog A steps cfg`, then `runSteps`
produces the exact same Boolean output under both oracles. -/
theorem runSteps_congr_on_trace (prog : OracleProgram) (A A' : Oracle) :
    ∀ (steps : Nat) (cfg : OracleCfg),
      (∀ w ∈ traceQueries prog A steps cfg, A' w = A w) →
      runSteps prog A' steps cfg = runSteps prog A steps cfg
  | 0, _, _ => rfl
  | steps + 1, cfg, hagree => by
      simp only [runSteps]
      simp only [traceQueries] at hagree
      cases h : prog[cfg.pc]? with
      | none => rfl
      | some instr =>
          rw [h] at hagree
          cases instr with
          | halt _ => rfl
          | nop nxt => exact runSteps_congr_on_trace prog A A' steps _ hagree
          | readX f t e =>
              cases hx : cfg.xBuf with
              | nil =>
                  rw [hx] at hagree
                  exact runSteps_congr_on_trace prog A A' steps _ hagree
              | cons b bs =>
                  rw [hx] at hagree
                  cases b <;> exact runSteps_congr_on_trace prog A A' steps _ hagree
          | readU f t e =>
              cases hu : cfg.uBuf with
              | nil =>
                  rw [hu] at hagree
                  exact runSteps_congr_on_trace prog A A' steps _ hagree
              | cons b bs =>
                  rw [hu] at hagree
                  cases b <;> exact runSteps_congr_on_trace prog A A' steps _ hagree
          | readV f t e =>
              cases hv : cfg.vBuf with
              | nil =>
                  rw [hv] at hagree
                  exact runSteps_congr_on_trace prog A A' steps _ hagree
              | cons b bs =>
                  rw [hv] at hagree
                  cases b <;> exact runSteps_congr_on_trace prog A A' steps _ hagree
          | readClock tk e =>
              cases hc : cfg.clockBuf with
              | nil =>
                  rw [hc] at hagree
                  exact runSteps_congr_on_trace prog A A' steps _ hagree
              | cons _ _ =>
                  rw [hc] at hagree
                  exact runSteps_congr_on_trace prog A A' steps _ hagree
          | pushQ _ _ => exact runSteps_congr_on_trace prog A A' steps _ hagree
          | clearQ _ => exact runSteps_congr_on_trace prog A A' steps _ hagree
          | queryOracle f t =>
              have hq : A' cfg.qRev.reverse = A cfg.qRev.reverse :=
                hagree cfg.qRev.reverse (List.mem_cons_self ..)
              rw [hq]
              exact runSteps_congr_on_trace prog A A' steps _ (fun w hw =>
                hagree w (List.mem_cons_of_mem _ hw))
          | pushW _ _ => exact runSteps_congr_on_trace prog A A' steps _ hagree
          | popW f t e =>
              cases hws : cfg.wStk with
              | nil =>
                  rw [hws] at hagree
                  exact runSteps_congr_on_trace prog A A' steps _ hagree
              | cons b bs =>
                  rw [hws] at hagree
                  cases b <;> exact runSteps_congr_on_trace prog A A' steps _ hagree

/-- Corollary: if two oracles agree on all words of length at most `steps`, then `runSteps`
starting from an empty query tape agrees under both oracles. -/
theorem runSteps_congr_below (prog : OracleProgram) (A A' : Oracle)
    (steps : Nat) (cfg : OracleCfg) (hq : cfg.qRev = [])
    (hagree : ∀ w : Word, w.length ≤ steps → A' w = A w) :
    runSteps prog A' steps cfg = runSteps prog A steps cfg := by
  apply runSteps_congr_on_trace
  intro w hw
  have hlen := traceQueries_word_length_le prog A steps cfg w hw
  rw [hq, List.length_nil, Nat.zero_add] at hlen
  exact hagree w hlen

/-! ### Structural Program Transformations (Masking and Swapping Witness Tapes) -/

/-- Replace every `readU` instruction by an unconditional jump to its end-of-tape target. -/
def maskUInstr : OracleInstr → OracleInstr
  | .readU _ _ e => .nop e
  | i => i

/-- Replace every `readV` instruction by an unconditional jump to its end-of-tape target. -/
def maskVInstr : OracleInstr → OracleInstr
  | .readV _ _ e => .nop e
  | i => i

/-- Swap `readU` and `readV` instructions. -/
def swapUVInstr : OracleInstr → OracleInstr
  | .readU f t e => .readV f t e
  | .readV f t e => .readU f t e
  | i => i

/-- Program-level masking of tape `u`. -/
def maskUProg (prog : OracleProgram) : OracleProgram := prog.map maskUInstr

/-- Program-level masking of tape `v`. -/
def maskVProg (prog : OracleProgram) : OracleProgram := prog.map maskVInstr

/-- Program-level swapping of tapes `u` and `v`. -/
def swapUVProg (prog : OracleProgram) : OracleProgram := prog.map swapUVInstr

/-- Running `maskUProg prog` on any `uBuf` matches running `prog` with `uBuf = []`. -/
theorem runSteps_maskUProg (prog : OracleProgram) (A : Oracle) :
    ∀ (steps : Nat) (cfg : OracleCfg),
      runSteps (maskUProg prog) A steps cfg = runSteps prog A steps { cfg with uBuf := [] }
  | 0, _ => rfl
  | steps + 1, cfg => by
      simp only [runSteps, maskUProg, List.getElem?_map]
      cases h : prog[cfg.pc]? with
      | none => rfl
      | some instr =>
          cases instr with
          | halt _ => rfl
          | nop nxt => exact runSteps_maskUProg prog A steps { cfg with pc := nxt }
          | readX f t e =>
              cases cfg.xBuf with
              | nil => exact runSteps_maskUProg prog A steps _
              | cons b bs => cases b <;> exact runSteps_maskUProg prog A steps _
          | readU _ _ e => exact runSteps_maskUProg prog A steps { cfg with pc := e }
          | readV f t e =>
              cases cfg.vBuf with
              | nil => exact runSteps_maskUProg prog A steps _
              | cons b bs => cases b <;> exact runSteps_maskUProg prog A steps _
          | readClock tk e =>
              cases cfg.clockBuf with
              | nil => exact runSteps_maskUProg prog A steps _
              | cons _ _ => exact runSteps_maskUProg prog A steps _
          | pushQ _ _ => exact runSteps_maskUProg prog A steps _
          | clearQ _ => exact runSteps_maskUProg prog A steps _
          | queryOracle _ _ => exact runSteps_maskUProg prog A steps _
          | pushW _ _ => exact runSteps_maskUProg prog A steps _
          | popW f t e =>
              cases cfg.wStk with
              | nil => exact runSteps_maskUProg prog A steps _
              | cons b bs => cases b <;> exact runSteps_maskUProg prog A steps _

/-- Running `maskVProg prog` on any `vBuf` matches running `prog` with `vBuf = []`. -/
theorem runSteps_maskVProg (prog : OracleProgram) (A : Oracle) :
    ∀ (steps : Nat) (cfg : OracleCfg),
      runSteps (maskVProg prog) A steps cfg = runSteps prog A steps { cfg with vBuf := [] }
  | 0, _ => rfl
  | steps + 1, cfg => by
      simp only [runSteps, maskVProg, List.getElem?_map]
      cases h : prog[cfg.pc]? with
      | none => rfl
      | some instr =>
          cases instr with
          | halt _ => rfl
          | nop nxt => exact runSteps_maskVProg prog A steps { cfg with pc := nxt }
          | readX f t e =>
              cases cfg.xBuf with
              | nil => exact runSteps_maskVProg prog A steps _
              | cons b bs => cases b <;> exact runSteps_maskVProg prog A steps _
          | readU f t e =>
              cases cfg.uBuf with
              | nil => exact runSteps_maskVProg prog A steps _
              | cons b bs => cases b <;> exact runSteps_maskVProg prog A steps _
          | readV _ _ e => exact runSteps_maskVProg prog A steps { cfg with pc := e }
          | readClock tk e =>
              cases cfg.clockBuf with
              | nil => exact runSteps_maskVProg prog A steps _
              | cons _ _ => exact runSteps_maskVProg prog A steps _
          | pushQ _ _ => exact runSteps_maskVProg prog A steps _
          | clearQ _ => exact runSteps_maskVProg prog A steps _
          | queryOracle _ _ => exact runSteps_maskVProg prog A steps _
          | pushW _ _ => exact runSteps_maskVProg prog A steps _
          | popW f t e =>
              cases cfg.wStk with
              | nil => exact runSteps_maskVProg prog A steps _
              | cons b bs => cases b <;> exact runSteps_maskVProg prog A steps _

/-- Running `swapUVProg prog` swaps the roles of `uBuf` and `vBuf`. -/
theorem runSteps_swapUVProg (prog : OracleProgram) (A : Oracle) :
    ∀ (steps : Nat) (cfg : OracleCfg),
      runSteps (swapUVProg prog) A steps cfg =
        runSteps prog A steps { cfg with uBuf := cfg.vBuf, vBuf := cfg.uBuf }
  | 0, _ => rfl
  | steps + 1, cfg => by
      simp only [runSteps, swapUVProg, List.getElem?_map]
      cases h : prog[cfg.pc]? with
      | none => rfl
      | some instr =>
          cases instr with
          | halt _ => rfl
          | nop nxt => exact runSteps_swapUVProg prog A steps _
          | readX f t e =>
              cases cfg.xBuf with
              | nil => exact runSteps_swapUVProg prog A steps _
              | cons b bs => cases b <;> exact runSteps_swapUVProg prog A steps _
          | readU f t e =>
              cases cfg.vBuf with
              | nil => exact runSteps_swapUVProg prog A steps _
              | cons b bs => cases b <;> exact runSteps_swapUVProg prog A steps _
          | readV f t e =>
              cases cfg.uBuf with
              | nil => exact runSteps_swapUVProg prog A steps _
              | cons b bs => cases b <;> exact runSteps_swapUVProg prog A steps _
          | readClock tk e =>
              cases cfg.clockBuf with
              | nil => exact runSteps_swapUVProg prog A steps _
              | cons _ _ => exact runSteps_swapUVProg prog A steps _
          | pushQ _ _ => exact runSteps_swapUVProg prog A steps _
          | clearQ _ => exact runSteps_swapUVProg prog A steps _
          | queryOracle _ _ => exact runSteps_swapUVProg prog A steps _
          | pushW _ _ => exact runSteps_swapUVProg prog A steps _
          | popW f t e =>
              cases cfg.wStk with
              | nil => exact runSteps_swapUVProg prog A steps _
              | cons b bs => cases b <;> exact runSteps_swapUVProg prog A steps _

/-! ### Computable Gödel Enumeration of Programs and Machines -/

/-- Encode a Boolean as `0` or `1`. -/
def encodeBool (b : Bool) : Nat := if b then 1 else 0

/-- Decode a natural number to a Boolean (`0 ↦ false`, nonzero `↦ true`). -/
def decodeBool (n : Nat) : Bool := n != 0

/-- `decodeBool` is left-inverse to `encodeBool`. -/
@[simp] theorem decodeBool_encodeBool (b : Bool) : decodeBool (encodeBool b) = b := by
  cases b <;> rfl

/-- Encode a triple `(a, b, c) : Nat × Nat × Nat` using Cantor pairing. -/
def pack3 (a b c : Nat) : Nat := Nat.pair a (Nat.pair b c)

/-- Decode a triple from a Cantor-paired code. -/
def unpack3 (n : Nat) : Nat × Nat × Nat :=
  let p := Nat.unpair n
  let q := Nat.unpair p.2
  (p.1, q.1, q.2)

/-- `unpack3` inverts `pack3`. -/
@[simp] theorem unpack3_pack3 (a b c : Nat) : unpack3 (pack3 a b c) = (a, b, c) := by
  simp [unpack3, pack3, Nat.unpair_pair]

/-- Encode a single `OracleInstr` as a natural number. -/
def encodeInstr : OracleInstr → Nat
  | .halt ans => Nat.pair 0 (encodeBool ans)
  | .nop nxt => Nat.pair 1 nxt
  | .readX f t e => Nat.pair 2 (pack3 f t e)
  | .readU f t e => Nat.pair 3 (pack3 f t e)
  | .readV f t e => Nat.pair 4 (pack3 f t e)
  | .readClock tk e => Nat.pair 5 (Nat.pair tk e)
  | .pushQ b nxt => Nat.pair 6 (Nat.pair (encodeBool b) nxt)
  | .clearQ nxt => Nat.pair 7 nxt
  | .queryOracle f t => Nat.pair 8 (Nat.pair f t)
  | .pushW b nxt => Nat.pair 9 (Nat.pair (encodeBool b) nxt)
  | .popW f t e => Nat.pair 10 (pack3 f t e)

/-- Decode a natural number into an `OracleInstr`. -/
def decodeInstr (n : Nat) : OracleInstr :=
  let p := Nat.unpair n
  match p.1 with
  | 0 => .halt (decodeBool p.2)
  | 1 => .nop p.2
  | 2 => let t := unpack3 p.2; .readX t.1 t.2.1 t.2.2
  | 3 => let t := unpack3 p.2; .readU t.1 t.2.1 t.2.2
  | 4 => let t := unpack3 p.2; .readV t.1 t.2.1 t.2.2
  | 5 => let q := Nat.unpair p.2; .readClock q.1 q.2
  | 6 => let q := Nat.unpair p.2; .pushQ (decodeBool q.1) q.2
  | 7 => .clearQ p.2
  | 8 => let q := Nat.unpair p.2; .queryOracle q.1 q.2
  | 9 => let q := Nat.unpair p.2; .pushW (decodeBool q.1) q.2
  | _ => let t := unpack3 p.2; .popW t.1 t.2.1 t.2.2

/-- `decodeInstr` inverts `encodeInstr`. -/
@[simp] theorem decodeInstr_encodeInstr (i : OracleInstr) : decodeInstr (encodeInstr i) = i := by
  cases i <;> simp [decodeInstr, encodeInstr, Nat.unpair_pair]

/-- Encode a list of natural numbers via Cantor pairing (`[] ↦ 0`, `a :: as ↦ pair a (enc as) + 1`). -/
def encodeNatList : List Nat → Nat
  | [] => 0
  | a :: as => Nat.pair a (encodeNatList as) + 1

/-- Decode a natural number into a list of natural numbers by strong recursion. -/
def decodeNatList : Nat → List Nat
  | 0 => []
  | n + 1 =>
      have _ : (Nat.unpair n).2 < n + 1 :=
        Nat.lt_succ_of_le (Nat.unpair_right_le n)
      (Nat.unpair n).1 :: decodeNatList (Nat.unpair n).2

/-- `decodeNatList` inverts `encodeNatList`. -/
@[simp] theorem decodeNatList_encodeNatList (l : List Nat) :
    decodeNatList (encodeNatList l) = l := by
  induction l with
  | nil => simp [encodeNatList, decodeNatList]
  | cons a as ih =>
      simp only [encodeNatList, decodeNatList, Nat.unpair_pair, ih]

/-- Encode an `OracleProgram` as a natural number. -/
def encodeProg (prog : OracleProgram) : Nat :=
  encodeNatList (prog.map encodeInstr)

/-- Decode a natural number into an `OracleProgram`. -/
def decodeProg (n : Nat) : OracleProgram :=
  (decodeNatList n).map decodeInstr

/-- `decodeProg` inverts `encodeProg`. -/
@[simp] theorem decodeProg_encodeProg (prog : OracleProgram) :
    decodeProg (encodeProg prog) = prog := by
  simp [decodeProg, encodeProg, List.map_map, Function.comp_def]

/-- Encode a `PolyBound` as a natural number. -/
def encodePoly (p : PolyBound) : Nat := Nat.pair p.coeff p.deg

/-- Decode a natural number into a `PolyBound`. -/
def decodePoly (n : Nat) : PolyBound :=
  let p := Nat.unpair n
  ⟨p.1, p.2⟩

/-- `decodePoly` inverts `encodePoly`. -/
@[simp] theorem decodePoly_encodePoly (p : PolyBound) : decodePoly (encodePoly p) = p := by
  cases p
  simp [decodePoly, encodePoly, Nat.unpair_pair]

/-! ## Section 3: Concrete Relativized Complexity Classes (`P^A`, `NP^A`, `co-NP^A`, `Σ_2^{P,A}`, `Π_2^{P,A}`) -/

/-- A concrete deterministic polynomial-time oracle machine. -/
structure DetOracleMachine where
  -- Instruction table.
  prog : OracleProgram
  -- Polynomial clock and step budget parameter.
  timeBound : PolyBound
  -- Output polarity bit (modeling a 1-step post-clock negation wrapper).
  flip : Bool := false
  deriving DecidableEq, Repr

/-- A concrete witness-quantified polynomial-time oracle machine (used for `NP^A`, `co-NP^A`,
`Σ_2^{P,A}`, and `Π_2^{P,A}`). -/
structure WitnessOracleMachine where
  -- Instruction table.
  prog : OracleProgram
  -- Polynomial witness length bound `w(|x|)`.
  witBound : PolyBound
  -- Polynomial clock and step budget parameter.
  timeBound : PolyBound
  -- Output polarity bit.
  flip : Bool := false
  deriving DecidableEq, Repr

/-- Encode a `WitnessOracleMachine` as a natural number. -/
def encodeWitnessMachine (M : WitnessOracleMachine) : Nat :=
  Nat.pair (encodeProg M.prog) (pack3 (encodePoly M.witBound) (encodePoly M.timeBound) (encodeBool M.flip))

/-- Decode a natural number into a `WitnessOracleMachine` (total computable enumeration). -/
def enumWitnessMachine (code : Nat) : WitnessOracleMachine :=
  let p := Nat.unpair code
  let q := unpack3 p.2
  { prog := decodeProg p.1
    witBound := decodePoly q.1
    timeBound := decodePoly q.2.1
    flip := decodeBool q.2.2 }

/-- `enumWitnessMachine` inverts `encodeWitnessMachine`. -/
@[simp] theorem enumWitnessMachine_encode (M : WitnessOracleMachine) :
    enumWitnessMachine (encodeWitnessMachine M) = M := by
  cases M
  simp [enumWitnessMachine, encodeWitnessMachine, Nat.unpair_pair]

/-- Every `WitnessOracleMachine` occurs in the computable enumeration `enumWitnessMachine`. -/
theorem enumWitnessMachine_surjective : Function.Surjective enumWitnessMachine :=
  fun M => ⟨encodeWitnessMachine M, enumWitnessMachine_encode M⟩

/-- Deterministic evaluation of `DetOracleMachine` on oracle `A` and input `x`. -/
def evalDet (M : DetOracleMachine) (A : Oracle) (x : Word) : Bool :=
  xor M.flip (runSteps M.prog A (stepBudget M.timeBound x.length) (initCfg x [] [] (M.timeBound.eval x.length)))

/-- Deterministic body evaluation of `WitnessOracleMachine` on `(x, u, v)`. -/
def evalWitnessBody (M : WitnessOracleMachine) (A : Oracle) (x u v : Word) : Bool :=
  xor M.flip (runSteps M.prog A (stepBudget M.timeBound x.length) (initCfg x u v (M.timeBound.eval x.length)))

/-- Query trace of `WitnessOracleMachine` on `(x, u, v)`. -/
def traceWitnessBody (M : WitnessOracleMachine) (A : Oracle) (x u v : Word) : List Word :=
  traceQueries M.prog A (stepBudget M.timeBound x.length) (initCfg x u v (M.timeBound.eval x.length))

/-- `evalWitnessBody` depends only on oracle values along `traceWitnessBody`. -/
theorem evalWitnessBody_congr_on_trace (M : WitnessOracleMachine) (A A' : Oracle)
    (x u v : Word) (hagree : ∀ w ∈ traceWitnessBody M A x u v, A' w = A w) :
    evalWitnessBody M A' x u v = evalWitnessBody M A x u v := by
  unfold evalWitnessBody
  rw [runSteps_congr_on_trace M.prog A A' _ _ hagree]

/-- `evalWitnessBody` depends only on oracle values at words of length `≤ stepBudget M.timeBound x.length`. -/
theorem evalWitnessBody_congr_below (M : WitnessOracleMachine) (A A' : Oracle) (x u v : Word)
    (hagree : ∀ w : Word, w.length ≤ stepBudget M.timeBound x.length → A' w = A w) :
    evalWitnessBody M A' x u v = evalWitnessBody M A x u v := by
  unfold evalWitnessBody
  rw [runSteps_congr_below M.prog A A' _ _ rfl hagree]

/-- `traceWitnessBody` has length at most `stepBudget M.timeBound x.length`. -/
theorem traceWitnessBody_length_le (M : WitnessOracleMachine) (A : Oracle) (x u v : Word) :
    (traceWitnessBody M A x u v).length ≤ stepBudget M.timeBound x.length :=
  traceQueries_length_le M.prog A _ _

/-- Every word in `traceWitnessBody` has length at most `stepBudget M.timeBound x.length`. -/
theorem traceWitnessBody_word_length_le (M : WitnessOracleMachine) (A : Oracle) (x u v w : Word)
    (hw : w ∈ traceWitnessBody M A x u v) : w.length ≤ stepBudget M.timeBound x.length := by
  have h := traceQueries_word_length_le M.prog A _ _ w hw
  simpa [initCfg] using h

/-- `NP^A` acceptance predicate: `∃ u ∈ {0,1}^{w(|x|)}, M^A(x, u, ε) = true`. -/
def evalNP (M : WitnessOracleMachine) (A : Oracle) (x : Word) : Prop :=
  ∃ u : BitVec (M.witBound.eval x.length),
    evalWitnessBody M A x (bitVecToWord u) [] = true

/-- `co-NP^A` acceptance predicate: `∀ u ∈ {0,1}^{w(|x|)}, M^A(x, u, ε) = true`. -/
def evalCoNP (M : WitnessOracleMachine) (A : Oracle) (x : Word) : Prop :=
  ∀ u : BitVec (M.witBound.eval x.length),
    evalWitnessBody M A x (bitVecToWord u) [] = true

/-- `Σ_2^{P,A}` acceptance predicate: `∃ u ∈ {0,1}^{w(|x|)}, ∀ v ∈ {0,1}^{w(|x|)}, M^A(x, u, v) = true`. -/
def evalSigma2 (M : WitnessOracleMachine) (A : Oracle) (x : Word) : Prop :=
  ∃ u : BitVec (M.witBound.eval x.length),
    ∀ v : BitVec (M.witBound.eval x.length),
      evalWitnessBody M A x (bitVecToWord u) (bitVecToWord v) = true

/-- `Π_2^{P,A}` acceptance predicate: `∀ u ∈ {0,1}^{w(|x|)}, ∃ v ∈ {0,1}^{w(|x|)}, M^A(x, u, v) = true`. -/
def evalPi2 (M : WitnessOracleMachine) (A : Oracle) (x : Word) : Prop :=
  ∀ u : BitVec (M.witBound.eval x.length),
    ∃ v : BitVec (M.witBound.eval x.length),
      evalWitnessBody M A x (bitVecToWord u) (bitVecToWord v) = true

/-- Enumerate all `BitVec k` elements as an explicit finite list (computable, `Choice`-free). -/
def allBitVecs (k : Nat) : List (BitVec k) :=
  (List.finRange (2 ^ k)).map fun i => BitVec.ofNat k i.val

/-- Every `BitVec k` appears in `allBitVecs k`. -/
theorem mem_allBitVecs {k : Nat} (v : BitVec k) : v ∈ allBitVecs k := by
  unfold allBitVecs
  rw [List.mem_map]
  refine ⟨⟨v.toNat, v.isLt⟩, List.mem_finRange _, ?_⟩
  simp

/-- Computable Boolean evaluator for `evalNP`. -/
def evalNPBool (M : WitnessOracleMachine) (A : Oracle) (x : Word) : Bool :=
  (allBitVecs (M.witBound.eval x.length)).any fun u =>
    evalWitnessBody M A x (bitVecToWord u) []

/-- Computable Boolean evaluator for `evalCoNP`. -/
def evalCoNPBool (M : WitnessOracleMachine) (A : Oracle) (x : Word) : Bool :=
  (allBitVecs (M.witBound.eval x.length)).all fun u =>
    evalWitnessBody M A x (bitVecToWord u) []

/-- Computable Boolean evaluator for `evalSigma2`. -/
def evalSigma2Bool (M : WitnessOracleMachine) (A : Oracle) (x : Word) : Bool :=
  (allBitVecs (M.witBound.eval x.length)).any fun u =>
    (allBitVecs (M.witBound.eval x.length)).all fun v =>
      evalWitnessBody M A x (bitVecToWord u) (bitVecToWord v)

/-- Computable Boolean evaluator for `evalPi2`. -/
def evalPi2Bool (M : WitnessOracleMachine) (A : Oracle) (x : Word) : Bool :=
  (allBitVecs (M.witBound.eval x.length)).all fun u =>
    (allBitVecs (M.witBound.eval x.length)).any fun v =>
      evalWitnessBody M A x (bitVecToWord u) (bitVecToWord v)

/-- `evalNPBool` agrees with `evalNP`. -/
theorem evalNPBool_eq_true_iff (M : WitnessOracleMachine) (A : Oracle) (x : Word) :
    evalNPBool M A x = true ↔ evalNP M A x := by
  simp only [evalNPBool, evalNP, List.any_eq_true]
  exact ⟨fun ⟨u, _, hu⟩ => ⟨u, hu⟩, fun ⟨u, hu⟩ => ⟨u, mem_allBitVecs u, hu⟩⟩

/-- `evalCoNPBool` agrees with `evalCoNP`. -/
theorem evalCoNPBool_eq_true_iff (M : WitnessOracleMachine) (A : Oracle) (x : Word) :
    evalCoNPBool M A x = true ↔ evalCoNP M A x := by
  simp only [evalCoNPBool, evalCoNP, List.all_eq_true]
  exact ⟨fun h u => h u (mem_allBitVecs u), fun h u _ => h u⟩

/-- `evalSigma2Bool` agrees with `evalSigma2`. -/
theorem evalSigma2Bool_eq_true_iff (M : WitnessOracleMachine) (A : Oracle) (x : Word) :
    evalSigma2Bool M A x = true ↔ evalSigma2 M A x := by
  simp only [evalSigma2Bool, evalSigma2, List.any_eq_true, List.all_eq_true]
  constructor
  · rintro ⟨u, _, hu⟩
    exact ⟨u, fun v => hu v (mem_allBitVecs v)⟩
  · rintro ⟨u, hu⟩
    exact ⟨u, mem_allBitVecs u, fun v _ => hu v⟩

/-- `evalPi2Bool` agrees with `evalPi2`. -/
theorem evalPi2Bool_eq_true_iff (M : WitnessOracleMachine) (A : Oracle) (x : Word) :
    evalPi2Bool M A x = true ↔ evalPi2 M A x := by
  simp only [evalPi2Bool, evalPi2, List.all_eq_true, List.any_eq_true]
  constructor
  · intro h u
    obtain ⟨v, _, hv⟩ := h u (mem_allBitVecs u)
    exact ⟨v, hv⟩
  · intro h u _
    obtain ⟨v, hv⟩ := h u
    exact ⟨v, mem_allBitVecs v, hv⟩

/-- `evalSigma2Bool` depends only on oracle values at lengths `≤ stepBudget M.timeBound x.length`. -/
theorem evalSigma2Bool_congr_below (M : WitnessOracleMachine) (A A' : Oracle) (x : Word)
    (hagree : ∀ w : Word, w.length ≤ stepBudget M.timeBound x.length → A' w = A w) :
    evalSigma2Bool M A' x = evalSigma2Bool M A x := by
  apply Bool.eq_iff_iff.mpr
  rw [evalSigma2Bool_eq_true_iff, evalSigma2Bool_eq_true_iff]
  unfold evalSigma2
  constructor <;> (rintro ⟨u, hu⟩; refine ⟨u, fun v => ?_⟩; have h := hu v)
  · rwa [← evalWitnessBody_congr_below M A A' x (bitVecToWord u) (bitVecToWord v) hagree]
  · rwa [evalWitnessBody_congr_below M A A' x (bitVecToWord u) (bitVecToWord v) hagree]

/-- `evalCoNPBool` depends only on oracle values at lengths `≤ stepBudget M.timeBound x.length`. -/
theorem evalCoNPBool_congr_below (M : WitnessOracleMachine) (A A' : Oracle) (x : Word)
    (hagree : ∀ w : Word, w.length ≤ stepBudget M.timeBound x.length → A' w = A w) :
    evalCoNPBool M A' x = evalCoNPBool M A x := by
  apply Bool.eq_iff_iff.mpr
  rw [evalCoNPBool_eq_true_iff, evalCoNPBool_eq_true_iff]
  unfold evalCoNP
  constructor <;> (intro hu u; have h := hu u)
  · rwa [← evalWitnessBody_congr_below M A A' x (bitVecToWord u) [] hagree]
  · rwa [evalWitnessBody_congr_below M A A' x (bitVecToWord u) [] hagree]

/-- Language membership in relativized `P^A`. -/
def InP (A : Oracle) (L : Lang) : Prop :=
  ∃ M : DetOracleMachine, ∀ x : Word, L x = evalDet M A x

/-- Language membership in relativized `NP^A`. -/
def InNP (A : Oracle) (L : Lang) : Prop :=
  ∃ M : WitnessOracleMachine, ∀ x : Word, L x = true ↔ evalNP M A x

/-- Language membership in relativized `co-NP^A`. -/
def InCoNP (A : Oracle) (L : Lang) : Prop :=
  ∃ M : WitnessOracleMachine, ∀ x : Word, L x = true ↔ evalCoNP M A x

/-- Language membership in relativized `Σ_2^{P,A}`. -/
def InSigma2P (A : Oracle) (L : Lang) : Prop :=
  ∃ M : WitnessOracleMachine, ∀ x : Word, L x = true ↔ evalSigma2 M A x

/-- Language membership in relativized `Π_2^{P,A}`. -/
def InPi2P (A : Oracle) (L : Lang) : Prop :=
  ∃ M : WitnessOracleMachine, ∀ x : Word, L x = true ↔ evalPi2 M A x

/-! ### Exact Complementation Duality and Hierarchy Monotonicity -/

/-- Flipping the polarity bit of a `DetOracleMachine` complements its accepted language. -/
theorem evalDet_flip (M : DetOracleMachine) (A : Oracle) (x : Word) :
    evalDet { M with flip := !M.flip } A x = !(evalDet M A x) := by
  unfold evalDet
  cases M.flip <;> cases runSteps M.prog A (stepBudget M.timeBound x.length)
    (initCfg x [] [] (M.timeBound.eval x.length)) <;> rfl

/-- Flipping the polarity bit of a `WitnessOracleMachine` complements its body output. -/
theorem evalWitnessBody_flip (M : WitnessOracleMachine) (A : Oracle) (x u v : Word) :
    evalWitnessBody { M with flip := !M.flip } A x u v = !(evalWitnessBody M A x u v) := by
  unfold evalWitnessBody
  cases M.flip <;> cases runSteps M.prog A (stepBudget M.timeBound x.length)
    (initCfg x u v (M.timeBound.eval x.length)) <;> rfl

/-- `P^A` is closed under complement. -/
theorem inP_comp_iff (A : Oracle) (L : Lang) : InP A (compLang L) ↔ InP A L := by
  constructor
  · rintro ⟨M, hM⟩
    refine ⟨{ M with flip := !M.flip }, fun x => ?_⟩
    rw [evalDet_flip, ← hM x]
    simp [compLang]
  · rintro ⟨M, hM⟩
    refine ⟨{ M with flip := !M.flip }, fun x => ?_⟩
    rw [evalDet_flip, ← hM x]
    rfl

/-- Exact duality between `NP^A` and `co-NP^A`. -/
theorem inNP_iff_inCoNP_comp (A : Oracle) (L : Lang) :
    InNP A L ↔ InCoNP A (compLang L) := by
  constructor
  · rintro ⟨M, hM⟩
    refine ⟨{ M with flip := !M.flip }, fun x => ?_⟩
    simp only [compLang, Bool.not_eq_true', Bool.eq_false_iff, evalCoNP, evalWitnessBody_flip]
    show ¬(L x = true) ↔ _
    rw [not_congr (hM x)]
    unfold evalNP
    simp only [not_exists]
  · rintro ⟨M, hM⟩
    refine ⟨{ M with flip := !M.flip }, fun x => ?_⟩
    have hx := hM x
    simp only [compLang, Bool.not_eq_true', Bool.eq_false_iff, evalCoNP] at hx
    constructor
    · intro hL
      by_contra hno
      have hall : ∀ u : BitVec (M.witBound.eval x.length),
          evalWitnessBody M A x (bitVecToWord u) [] = true := by
        intro u
        by_contra hne
        have hf : evalWitnessBody M A x (bitVecToWord u) [] = false :=
          Bool.eq_false_iff.mpr hne
        apply hno
        exact ⟨u, by rw [evalWitnessBody_flip, hf]; rfl⟩
      exact (hx.mpr hall) hL
    · rintro ⟨u, hu⟩
      rw [evalWitnessBody_flip, Bool.not_eq_true'] at hu
      by_contra hne
      have hall := hx.mp hne
      rw [hall u] at hu
      cases hu

/-- Exact duality between `Σ_2^{P,A}` and `Π_2^{P,A}`. -/
theorem inSigma2P_iff_inPi2P_comp (A : Oracle) (L : Lang) :
    InSigma2P A L ↔ InPi2P A (compLang L) := by
  constructor
  · rintro ⟨M, hM⟩
    refine ⟨{ M with flip := !M.flip }, fun x => ?_⟩
    simp only [compLang, Bool.not_eq_true', Bool.eq_false_iff, evalPi2, evalWitnessBody_flip]
    show ¬(L x = true) ↔ _
    rw [not_congr (hM x)]
    unfold evalSigma2
    constructor
    · intro hno u
      by_contra hne
      apply hno
      refine ⟨u, fun v => ?_⟩
      by_contra hv
      exact hne ⟨v, hv⟩
    · intro hall ⟨u, hu⟩
      obtain ⟨v, hv⟩ := hall u
      exact hv (hu v)
  · rintro ⟨M, hM⟩
    refine ⟨{ M with flip := !M.flip }, fun x => ?_⟩
    have hx := hM x
    simp only [compLang, Bool.not_eq_true', Bool.eq_false_iff, evalPi2] at hx
    constructor
    · intro hL
      by_contra hno
      have hall : ∀ u : BitVec (M.witBound.eval x.length),
          ∃ v : BitVec (M.witBound.eval x.length),
            evalWitnessBody M A x (bitVecToWord u) (bitVecToWord v) = true := by
        intro u
        by_contra hne
        apply hno
        refine ⟨u, fun v => ?_⟩
        have hf : evalWitnessBody M A x (bitVecToWord u) (bitVecToWord v) = false :=
          Bool.eq_false_iff.mpr (fun ht => hne ⟨v, ht⟩)
        rw [evalWitnessBody_flip, hf]; rfl
      exact (hx.mpr hall) hL
    · rintro ⟨u, hu⟩
      by_contra hne
      obtain ⟨v, hv⟩ := (hx.mp hne) u
      have hv' := hu v
      rw [evalWitnessBody_flip, hv] at hv'
      cases hv'

/-- Symmetric duality: `L ∈ Π_2^{P,A} ↔ L^c ∈ Σ_2^{P,A}`. -/
theorem inPi2P_iff_inSigma2P_comp (A : Oracle) (L : Lang) :
    InPi2P A L ↔ InSigma2P A (compLang L) := by
  have h := inSigma2P_iff_inPi2P_comp A (compLang L)
  rw [compLang_compLang] at h
  exact h.symm

/-- Monotonicity: `P^A ⊆ NP^A`. -/
theorem inP_subset_inNP {A : Oracle} {L : Lang} (h : InP A L) : InNP A L := by
  rcases h with ⟨M, hM⟩
  refine ⟨⟨maskUProg M.prog, PolyBound.const 0, M.timeBound, M.flip⟩, fun x => ?_⟩
  rw [hM x]
  simp only [evalDet, evalNP, evalWitnessBody]
  constructor
  · intro ht
    refine ⟨0, ?_⟩
    rw [runSteps_maskUProg]
    exact ht
  · rintro ⟨_, ht⟩
    rw [runSteps_maskUProg] at ht
    exact ht

/-- Monotonicity: `P^A ⊆ co-NP^A`. -/
theorem inP_subset_inCoNP {A : Oracle} {L : Lang} (h : InP A L) : InCoNP A L := by
  have hc : InP A (compLang L) := (inP_comp_iff A L).mpr h
  have hnp : InNP A (compLang L) := inP_subset_inNP hc
  have hco := (inNP_iff_inCoNP_comp A (compLang L)).mp hnp
  rwa [compLang_compLang] at hco

/-- Monotonicity: `NP^A ⊆ Σ_2^{P,A}`. -/
theorem inNP_subset_inSigma2P {A : Oracle} {L : Lang} (h : InNP A L) : InSigma2P A L := by
  rcases h with ⟨M, hM⟩
  refine ⟨⟨maskVProg M.prog, M.witBound, M.timeBound, M.flip⟩, fun x => ?_⟩
  rw [hM x]
  simp only [evalNP, evalSigma2, evalWitnessBody]
  constructor
  · rintro ⟨u, hu⟩
    refine ⟨u, fun _ => ?_⟩
    rw [runSteps_maskVProg]
    exact hu
  · rintro ⟨u, hu⟩
    refine ⟨u, ?_⟩
    have h0 := hu 0
    rw [runSteps_maskVProg] at h0
    exact h0

/-- Monotonicity: `co-NP^A ⊆ Π_2^{P,A}`. -/
theorem inCoNP_subset_inPi2P {A : Oracle} {L : Lang} (h : InCoNP A L) : InPi2P A L := by
  have hnp : InNP A (compLang L) := by
    rw [inNP_iff_inCoNP_comp, compLang_compLang]
    exact h
  have hs := inNP_subset_inSigma2P hnp
  exact (inPi2P_iff_inSigma2P_comp A L).mpr hs

/-- Monotonicity: `co-NP^A ⊆ Σ_2^{P,A}`. -/
theorem inCoNP_subset_inSigma2P {A : Oracle} {L : Lang} (h : InCoNP A L) : InSigma2P A L := by
  rcases h with ⟨M, hM⟩
  refine ⟨⟨swapUVProg (maskVProg M.prog), M.witBound, M.timeBound, M.flip⟩, fun x => ?_⟩
  rw [hM x]
  simp only [evalCoNP, evalSigma2, evalWitnessBody]
  constructor
  · intro hall
    refine ⟨0, fun v => ?_⟩
    rw [runSteps_swapUVProg, runSteps_maskVProg]
    exact hall v
  · rintro ⟨_, hv⟩ v
    have h0 := hv v
    rw [runSteps_swapUVProg, runSteps_maskVProg] at h0
    exact h0

/-- Monotonicity: `NP^A ⊆ Π_2^{P,A}`. -/
theorem inNP_subset_inPi2P {A : Oracle} {L : Lang} (h : InNP A L) : InPi2P A L := by
  have hco : InCoNP A (compLang L) := (inNP_iff_inCoNP_comp A L).mp h
  have hs : InSigma2P A (compLang L) := inCoNP_subset_inSigma2P hco
  exact (inPi2P_iff_inSigma2P_comp A L).mpr hs

/-- Packaged hierarchy monotonicity: `P^A ⊆ NP^A ∩ co-NP^A` and
`NP^A ∪ co-NP^A ⊆ Σ_2^{P,A} ∩ Π_2^{P,A}` for every oracle `A`. -/
theorem oracle_hierarchy_monotonicity (A : Oracle) (L : Lang) :
    (InP A L → InNP A L ∧ InCoNP A L) ∧
    ((InNP A L ∨ InCoNP A L) → InSigma2P A L ∧ InPi2P A L) := by
  refine ⟨fun h => ⟨inP_subset_inNP h, inP_subset_inCoNP h⟩, ?_⟩
  rintro (h | h)
  · exact ⟨inNP_subset_inSigma2P h, inNP_subset_inPi2P h⟩
  · exact ⟨inCoNP_subset_inSigma2P h, inCoNP_subset_inPi2P h⟩

/-! ## Section 4: Baker–Selman Test Language `bs79Lang A` and Companion `bgsOddLang A` -/

/-- Slice predicate for Baker–Selman's test language at length `n`:
`∀ y ∈ {0,1}^n, ∃ z ∈ {0,1}^n, ⟨y, z⟩ ∈ A`. -/
def bs79SlicePred (A : Oracle) (n : Nat) : Prop :=
  ∀ y : BitVec n, ∃ z : BitVec n, A (encodePair y z) = true

/-- Computable Boolean slice predicate for `bs79SlicePred`. -/
def bs79SliceBool (A : Oracle) (n : Nat) : Bool :=
  (allBitVecs n).all fun y => (allBitVecs n).any fun z => A (encodePair y z)

/-- `bs79SliceBool A n = true` iff `bs79SlicePred A n`. -/
theorem bs79SliceBool_eq_true_iff (A : Oracle) (n : Nat) :
    bs79SliceBool A n = true ↔ bs79SlicePred A n := by
  simp only [bs79SliceBool, bs79SlicePred, List.all_eq_true, List.any_eq_true]
  constructor
  · intro h y
    obtain ⟨z, _, hz⟩ := h y (mem_allBitVecs y)
    exact ⟨z, hz⟩
  · intro h y _
    obtain ⟨z, hz⟩ := h y
    exact ⟨z, mem_allBitVecs z, hz⟩

/-- The Baker–Selman (1979) test language
`L(A) = {1^n | ∀ y ∈ {0,1}^n, ∃ z ∈ {0,1}^n, ⟨y, z⟩ ∈ A}`. -/
def bs79Lang (A : Oracle) : Lang :=
  fun x => isUnary x && bs79SliceBool A x.length

/-- Characterization of membership in `bs79Lang A`. -/
theorem bs79Lang_eq_true_iff (A : Oracle) (x : Word) :
    bs79Lang A x = true ↔ isUnary x = true ∧ bs79SlicePred A x.length := by
  simp [bs79Lang, bs79SliceBool_eq_true_iff]

/-- On unary input `1^n`, `bs79Lang A (unaryWord n)` reduces to `bs79SlicePred A n`. -/
theorem bs79Lang_unaryWord_iff (A : Oracle) (n : Nat) :
    bs79Lang A (unaryWord n) = true ↔ bs79SlicePred A n := by
  simp [bs79Lang_eq_true_iff]

/-- Concrete 13-instruction linear-time oracle program for the `Π_2^{P,A}` verifier of `bs79Lang A`.
Given `(x, u, v)` with `|u| = |v| = |x| + 1`, it verifies `isUnary x`, drops the padding bit
of `u` and `v`, copies `u.tail ++ v.tail` onto the query tape, queries `A`, and halts. -/
def bs79VerifierProg : OracleProgram :=
  [ -- 0: scan x; reject on false, advance to 1 at end
    .readX 12 0 1,
    -- 1: drop leading padding bit of u (length n+1 -> n)
    .readU 2 2 12,
    -- 2: copy remaining u bits onto qRev
    .readU 3 4 5,
    -- 3: push false onto qRev, loop to 2
    .pushQ false 2,
    -- 4: push true onto qRev, loop to 2
    .pushQ true 2,
    -- 5: drop leading padding bit of v (length n+1 -> n)
    .readV 6 6 12,
    -- 6: copy remaining v bits onto qRev
    .readV 7 8 9,
    -- 7: push false onto qRev, loop to 6
    .pushQ false 6,
    -- 8: push true onto qRev, loop to 6
    .pushQ true 6,
    -- 9: query A (u.tail ++ v.tail)
    .queryOracle 12 10,
    -- 10: accept
    .halt true,
    -- 11: unused nop
    .nop 12,
    -- 12: reject
    .halt false ]

/-- Helper lemma: scanning `xBuf` at pc `0` verifies `isUnary xBuf` and advances to pc `1`. -/
private theorem bs79_scanX (A : Oracle) :
    ∀ (xs u v clock q w : Word) (steps : Nat),
      xs.length + 1 < steps →
      runSteps bs79VerifierProg A steps ⟨0, xs, u, v, clock, q, w⟩ =
        if isUnary xs then
          runSteps bs79VerifierProg A (steps - (xs.length + 1)) ⟨1, [], u, v, clock, q, w⟩
        else false
  | [], u, v, clock, q, w, steps, hsteps => by
      obtain ⟨s, rfl⟩ : ∃ s, steps = s + 1 := ⟨steps - 1, by omega⟩
      rfl
  | false :: xs, u, v, clock, q, w, steps, hsteps => by
      obtain ⟨s, rfl⟩ : ∃ s, steps = s + 1 := ⟨steps - 1, by omega⟩
      obtain ⟨s', rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
      rfl
  | true :: xs, u, v, clock, q, w, steps, hsteps => by
      obtain ⟨s, rfl⟩ : ∃ s, steps = s + 1 := ⟨steps - 1, by omega⟩
      have hstep : runSteps bs79VerifierProg A (s + 1) ⟨0, true :: xs, u, v, clock, q, w⟩ =
          runSteps bs79VerifierProg A s ⟨0, xs, u, v, clock, q, w⟩ := rfl
      rw [hstep, bs79_scanX A xs u v clock q w s (by simp at hsteps; omega)]
      have hsub : s - (xs.length + 1) = s + 1 - ((true :: xs).length + 1) := by simp
      simp only [isUnary, List.all_cons, id_eq, Bool.true_and, hsub]

/-- Helper lemma: copying `uBuf` onto `qRev` at pc `2` reverses `uBuf` onto `qRev` and jumps to pc `5`. -/
private theorem bs79_copyU (A : Oracle) :
    ∀ (us v clock q w : Word) (steps : Nat),
      2 * us.length + 1 ≤ steps →
      runSteps bs79VerifierProg A steps ⟨2, [], us, v, clock, q, w⟩ =
        runSteps bs79VerifierProg A (steps - (2 * us.length + 1))
          ⟨5, [], [], v, clock, us.reverse ++ q, w⟩
  | [], v, clock, q, w, steps, hsteps => by
      obtain ⟨s, rfl⟩ : ∃ s, steps = s + 1 := ⟨steps - 1, by omega⟩
      rfl
  | b :: us, v, clock, q, w, steps, hsteps => by
      obtain ⟨s, rfl⟩ : ∃ s, steps = s + 1 := ⟨steps - 1, by omega⟩
      obtain ⟨s', rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by simp at hsteps; omega⟩
      have hstep : runSteps bs79VerifierProg A (s' + 1 + 1) ⟨2, [], b :: us, v, clock, q, w⟩ =
          runSteps bs79VerifierProg A s' ⟨2, [], us, v, clock, b :: q, w⟩ := by
        cases b <;> rfl
      rw [hstep, bs79_copyU A us v clock (b :: q) w s' (by simp at hsteps; omega)]
      have hsub : s' - (2 * us.length + 1) =
          s' + 1 + 1 - (2 * (b :: us).length + 1) := by simp; omega
      rw [hsub]
      simp [List.reverse_cons, List.append_assoc]

/-- Helper lemma: copying `vBuf` onto `qRev` at pc `6` reverses `vBuf` onto `qRev` and jumps to pc `9`. -/
private theorem bs79_copyV (A : Oracle) :
    ∀ (vs clock q w : Word) (steps : Nat),
      2 * vs.length + 1 ≤ steps →
      runSteps bs79VerifierProg A steps ⟨6, [], [], vs, clock, q, w⟩ =
        runSteps bs79VerifierProg A (steps - (2 * vs.length + 1))
          ⟨9, [], [], [], clock, vs.reverse ++ q, w⟩
  | [], clock, q, w, steps, hsteps => by
      obtain ⟨s, rfl⟩ : ∃ s, steps = s + 1 := ⟨steps - 1, by omega⟩
      rfl
  | b :: vs, clock, q, w, steps, hsteps => by
      obtain ⟨s, rfl⟩ : ∃ s, steps = s + 1 := ⟨steps - 1, by omega⟩
      obtain ⟨s', rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by simp at hsteps; omega⟩
      have hstep : runSteps bs79VerifierProg A (s' + 1 + 1) ⟨6, [], [], b :: vs, clock, q, w⟩ =
          runSteps bs79VerifierProg A s' ⟨6, [], [], vs, clock, b :: q, w⟩ := by
        cases b <;> rfl
      rw [hstep, bs79_copyV A vs clock (b :: q) w s' (by simp at hsteps; omega)]
      have hsub : s' - (2 * vs.length + 1) =
          s' + 1 + 1 - (2 * (b :: vs).length + 1) := by simp; omega
      rw [hsub]
      simp [List.reverse_cons, List.append_assoc]

/-- Exact end-to-end execution semantics of `bs79VerifierProg` on non-empty witness tapes. -/
theorem runSteps_bs79VerifierProg (A : Oracle) (x : Word) (bu bv : Bool) (y z clock : Word)
    (steps : Nat) (hsteps : x.length + 2 * y.length + 2 * z.length + 8 ≤ steps) :
    runSteps bs79VerifierProg A steps (initCfg x (bu :: y) (bv :: z) clock.length) =
      (isUnary x && A (y ++ z)) := by
  unfold initCfg
  rw [bs79_scanX A x (bu :: y) (bv :: z) (List.replicate clock.length true) [] [] steps (by omega)]
  cases hux : isUnary x with
  | false => simp
  | true =>
      simp only [↓reduceIte, Bool.true_and]
      set s1 := steps - (x.length + 1)
      have hs1 : 2 * y.length + 2 * z.length + 7 ≤ s1 := by omega
      obtain ⟨s2, hs2⟩ : ∃ s2, s1 = s2 + 1 := ⟨s1 - 1, by omega⟩
      rw [hs2]
      have hstep1 : runSteps bs79VerifierProg A (s2 + 1)
          ⟨1, [], bu :: y, bv :: z, List.replicate clock.length true, [], []⟩ =
          runSteps bs79VerifierProg A s2
          ⟨2, [], y, bv :: z, List.replicate clock.length true, [], []⟩ := by
        cases bu <;> rfl
      rw [hstep1]
      rw [bs79_copyU A y (bv :: z) (List.replicate clock.length true) [] [] s2 (by omega)]
      set s3 := s2 - (2 * y.length + 1)
      have hs3 : 2 * z.length + 5 ≤ s3 := by omega
      obtain ⟨s4, hs4⟩ : ∃ s4, s3 = s4 + 1 := ⟨s3 - 1, by omega⟩
      rw [hs4]
      have hstep5 : runSteps bs79VerifierProg A (s4 + 1)
          ⟨5, [], [], bv :: z, List.replicate clock.length true, y.reverse ++ [], []⟩ =
          runSteps bs79VerifierProg A s4
          ⟨6, [], [], z, List.replicate clock.length true, y.reverse ++ [], []⟩ := by
        cases bv <;> rfl
      rw [hstep5]
      rw [bs79_copyV A z (List.replicate clock.length true) (y.reverse ++ []) [] s4 (by omega)]
      set s5 := s4 - (2 * z.length + 1)
      have hs5 : 3 ≤ s5 := by omega
      obtain ⟨s6, hs6⟩ : ∃ s6, s5 = s6 + 2 := ⟨s5 - 2, by omega⟩
      rw [hs6]
      have hrev : (z.reverse ++ (y.reverse ++ [])).reverse = y ++ z := by
        simp [List.reverse_append]
      simp only [runSteps, bs79VerifierProg, List.getElem?_cons_succ, List.getElem?_cons_zero, hrev]
      cases A (y ++ z) <;> rfl

/-- Concrete `Π_2^{P,A}` oracle machine deciding `bs79Lang A`. -/
def bs79Pi2Machine : WitnessOracleMachine :=
  { prog := bs79VerifierProg
    witBound := PolyBound.linear 1
    timeBound := PolyBound.linear 2
    flip := false }

/-- Splitting a `(n + 1)`-bit vector into its LSB head bit and `n`-bit tail word. -/
theorem bitVecToWord_succ {n : Nat} (v : BitVec (n + 1)) :
    ∃ (b : Bool) (y : BitVec n), bitVecToWord v = b :: bitVecToWord y := by
  have hlen : (bitVecToWord v).length = n + 1 := bitVecToWord_length v
  cases hw : bitVecToWord v with
  | nil => simp [hw] at hlen
  | cons b tl =>
      have htl : tl.length = n := by simp [hw] at hlen; omega
      obtain ⟨y, hy⟩ := exists_bitVec_of_length htl
      exact ⟨b, y, by rw [hy]⟩

/-- Prepending a dummy LSB bit to a `BitVec n` yields a `BitVec (n + 1)` whose word tail is `y`. -/
theorem exists_bitVec_cons {n : Nat} (b : Bool) (y : BitVec n) :
    ∃ v : BitVec (n + 1), bitVecToWord v = b :: bitVecToWord y := by
  have hw : (b :: bitVecToWord y).length = n + 1 := by simp
  exact exists_bitVec_of_length hw

/-- **Membership Theorem 1:** For every oracle `A`, `bs79Lang A ∈ Π_2^{P,A}`. -/
theorem bs79Lang_inPi2P (A : Oracle) : InPi2P A (bs79Lang A) := by
  refine ⟨bs79Pi2Machine, fun x => ?_⟩
  rw [bs79Lang_eq_true_iff]
  unfold evalPi2 evalWitnessBody bs79Pi2Machine
  have hwlen : (PolyBound.linear 1).eval x.length = x.length + 1 := by simp
  simp only [Bool.false_xor]
  constructor
  · rintro ⟨hux, hslice⟩ u
    obtain ⟨bu, y, hu⟩ := bitVecToWord_succ (u.cast hwlen)
    obtain ⟨z, hz⟩ := hslice y
    obtain ⟨v, hv⟩ := exists_bitVec_cons false z
    refine ⟨v.cast hwlen.symm, ?_⟩
    rw [bitVecToWord_cast] at hu
    rw [bitVecToWord_cast, hu, hv]
    have hrun := runSteps_bs79VerifierProg A x bu false (bitVecToWord y) (bitVecToWord z)
      (List.replicate ((PolyBound.linear 2).eval x.length) true)
      (stepBudget (PolyBound.linear 2) x.length)
      (by simp [stepBudget]; omega)
    simp only [List.length_replicate] at hrun
    rw [hrun, hux, Bool.true_and]
    exact hz
  · intro hall
    obtain ⟨v0, hv0⟩ := hall (0 : BitVec ((PolyBound.linear 1).eval x.length))
    obtain ⟨bu0, y0, hu0⟩ := bitVecToWord_succ ((0 : BitVec ((PolyBound.linear 1).eval x.length)).cast hwlen)
    obtain ⟨bv0, z0, hv0'⟩ := bitVecToWord_succ (v0.cast hwlen)
    rw [bitVecToWord_cast] at hu0 hv0'
    rw [hu0, hv0'] at hv0
    have hrun0 := runSteps_bs79VerifierProg A x bu0 bv0 (bitVecToWord y0) (bitVecToWord z0)
      (List.replicate ((PolyBound.linear 2).eval x.length) true)
      (stepBudget (PolyBound.linear 2) x.length)
      (by simp [stepBudget]; omega)
    simp only [List.length_replicate] at hrun0
    rw [hrun0, Bool.and_eq_true] at hv0
    refine ⟨hv0.1, fun y => ?_⟩
    obtain ⟨u, hu⟩ := exists_bitVec_cons false y
    obtain ⟨v, hv⟩ := hall (u.cast hwlen.symm)
    obtain ⟨bv, z, hv'⟩ := bitVecToWord_succ (v.cast hwlen)
    rw [bitVecToWord_cast] at hv hv'
    rw [hu, hv'] at hv
    have hrun := runSteps_bs79VerifierProg A x false bv (bitVecToWord y) (bitVecToWord z)
      (List.replicate ((PolyBound.linear 2).eval x.length) true)
      (stepBudget (PolyBound.linear 2) x.length)
      (by simp [stepBudget]; omega)
    simp only [List.length_replicate] at hrun
    rw [hrun, Bool.and_eq_true] at hv
    exact ⟨z, hv.2⟩

/-- **Membership Theorem 2:** For every oracle `A`, `compLang (bs79Lang A) ∈ Σ_2^{P,A}`. -/
theorem comp_bs79Lang_inSigma2P (A : Oracle) : InSigma2P A (compLang (bs79Lang A)) :=
  (inPi2P_iff_inSigma2P_comp A (bs79Lang A)).mp (bs79Lang_inPi2P A)

/-! ### Companion Odd-Slice Language `bgsOddLang A ∈ NP^A` -/

/-- Odd-slice Baker–Gill–Solovay witness predicate at length `n`:
`∃ y ∈ {0,1}^n, encodeOdd y ∈ A`. -/
def bgsOddSlicePred (A : Oracle) (n : Nat) : Prop :=
  ∃ y : BitVec n, A (encodeOdd y) = true

/-- Computable Boolean version of `bgsOddSlicePred`. -/
def bgsOddSliceBool (A : Oracle) (n : Nat) : Bool :=
  (allBitVecs n).any fun y => A (encodeOdd y)

/-- `bgsOddSliceBool A n = true` iff `bgsOddSlicePred A n`. -/
theorem bgsOddSliceBool_eq_true_iff (A : Oracle) (n : Nat) :
    bgsOddSliceBool A n = true ↔ bgsOddSlicePred A n := by
  simp only [bgsOddSliceBool, bgsOddSlicePred, List.any_eq_true]
  exact ⟨fun ⟨y, _, hy⟩ => ⟨y, hy⟩, fun ⟨y, hy⟩ => ⟨y, mem_allBitVecs y, hy⟩⟩

/-- Companion odd-slice language `L_odd(A) = {1^n | ∃ y ∈ {0,1}^n, encodeOdd y ∈ A}`. -/
def bgsOddLang (A : Oracle) : Lang :=
  fun x => isUnary x && bgsOddSliceBool A x.length

/-- Characterization of `bgsOddLang A`. -/
theorem bgsOddLang_eq_true_iff (A : Oracle) (x : Word) :
    bgsOddLang A x = true ↔ isUnary x = true ∧ bgsOddSlicePred A x.length := by
  simp [bgsOddLang, bgsOddSliceBool_eq_true_iff]

/-- Concrete 13-instruction linear-time `NP^A` verifier program for `bgsOddLang A`.
Given `(x, u)` with `|u| = |x| + 1`, it verifies `isUnary x` while pushing `|x|` zeros onto `wStk`,
pushes the leading `true` bit onto `qRev`, copies `u.tail` onto `qRev`, appends `|x|` `false` bits
onto `qRev`, queries `A (encodeOdd y)`, and halts. -/
def bgsOddVerifierProg : OracleProgram :=
  [ -- 0: scan x; for each true bit push false onto wStk; reject on false; at end go to 2
    .readX 12 1 2,
    -- 1: push false onto wStk and return to 0
    .pushW false 0,
    -- 2: push leading true onto qRev
    .pushQ true 3,
    -- 3: drop leading padding bit of u
    .readU 4 4 12,
    -- 4: copy remaining u bits onto qRev
    .readU 5 6 7,
    -- 5: push false onto qRev, loop to 4
    .pushQ false 4,
    -- 6: push true onto qRev, loop to 4
    .pushQ true 4,
    -- 7: pop wStk to append |x| trailing false bits onto qRev
    .popW 8 8 9,
    -- 8: push false onto qRev, loop to 7
    .pushQ false 7,
    -- 9: query A
    .queryOracle 12 10,
    -- 10: accept
    .halt true,
    -- 11: unused nop
    .nop 12,
    -- 12: reject
    .halt false ]

/-- Scanning `x` in `bgsOddVerifierProg` verifies `isUnary x` and pushes `x.length` zeros on `wStk`. -/
private theorem bgsOdd_scanX (A : Oracle) :
    ∀ (xs u v clock q w : Word) (steps : Nat),
      2 * xs.length + 1 < steps →
      runSteps bgsOddVerifierProg A steps ⟨0, xs, u, v, clock, q, w⟩ =
        if isUnary xs then
          runSteps bgsOddVerifierProg A (steps - (2 * xs.length + 1))
            ⟨2, [], u, v, clock, q, List.replicate xs.length false ++ w⟩
        else false
  | [], u, v, clock, q, w, steps, hsteps => by
      obtain ⟨s, rfl⟩ : ∃ s, steps = s + 1 := ⟨steps - 1, by omega⟩
      rfl
  | false :: xs, u, v, clock, q, w, steps, hsteps => by
      obtain ⟨s, rfl⟩ : ∃ s, steps = s + 1 := ⟨steps - 1, by omega⟩
      obtain ⟨s', rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by simp at hsteps; omega⟩
      rfl
  | true :: xs, u, v, clock, q, w, steps, hsteps => by
      obtain ⟨s, rfl⟩ : ∃ s, steps = s + 1 := ⟨steps - 1, by omega⟩
      obtain ⟨s', rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by simp at hsteps; omega⟩
      have hstep : runSteps bgsOddVerifierProg A (s' + 1 + 1) ⟨0, true :: xs, u, v, clock, q, w⟩ =
          runSteps bgsOddVerifierProg A s' ⟨0, xs, u, v, clock, q, false :: w⟩ := rfl
      rw [hstep, bgsOdd_scanX A xs u v clock q (false :: w) s' (by simp at hsteps; omega)]
      have hsub : s' - (2 * xs.length + 1) =
          s' + 1 + 1 - (2 * (true :: xs).length + 1) := by simp; omega
      have hrep : List.replicate xs.length false ++ (false :: w) =
          List.replicate (true :: xs).length false ++ w := by
        simp only [List.length_cons, List.replicate_succ', List.append_assoc, List.singleton_append]
      simp [isUnary, hsub, hrep]

/-- Copying `u` onto `qRev` in `bgsOddVerifierProg`. -/
private theorem bgsOdd_copyU (A : Oracle) :
    ∀ (us v clock q w : Word) (steps : Nat),
      2 * us.length + 1 ≤ steps →
      runSteps bgsOddVerifierProg A steps ⟨4, [], us, v, clock, q, w⟩ =
        runSteps bgsOddVerifierProg A (steps - (2 * us.length + 1))
          ⟨7, [], [], v, clock, us.reverse ++ q, w⟩
  | [], v, clock, q, w, steps, hsteps => by
      obtain ⟨s, rfl⟩ : ∃ s, steps = s + 1 := ⟨steps - 1, by omega⟩
      rfl
  | b :: us, v, clock, q, w, steps, hsteps => by
      obtain ⟨s, rfl⟩ : ∃ s, steps = s + 1 := ⟨steps - 1, by omega⟩
      obtain ⟨s', rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by simp at hsteps; omega⟩
      have hstep : runSteps bgsOddVerifierProg A (s' + 1 + 1) ⟨4, [], b :: us, v, clock, q, w⟩ =
          runSteps bgsOddVerifierProg A s' ⟨4, [], us, v, clock, b :: q, w⟩ := by
        cases b <;> rfl
      rw [hstep, bgsOdd_copyU A us v clock (b :: q) w s' (by simp at hsteps; omega)]
      have hsub : s' - (2 * us.length + 1) =
          s' + 1 + 1 - (2 * (b :: us).length + 1) := by simp; omega
      rw [hsub]
      simp [List.reverse_cons, List.append_assoc]

/-- Draining `wStk` into trailing `false` bits on `qRev` in `bgsOddVerifierProg`. -/
private theorem bgsOdd_drainW (A : Oracle) :
    ∀ (k : Nat) (v clock q : Word) (steps : Nat),
      2 * k + 1 ≤ steps →
      runSteps bgsOddVerifierProg A steps ⟨7, [], [], v, clock, q, List.replicate k false⟩ =
        runSteps bgsOddVerifierProg A (steps - (2 * k + 1))
          ⟨9, [], [], v, clock, List.replicate k false ++ q, []⟩
  | 0, v, clock, q, steps, hsteps => by
      obtain ⟨s, rfl⟩ : ∃ s, steps = s + 1 := ⟨steps - 1, by omega⟩
      rfl
  | k + 1, v, clock, q, steps, hsteps => by
      obtain ⟨s, rfl⟩ : ∃ s, steps = s + 1 := ⟨steps - 1, by omega⟩
      obtain ⟨s', rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
      have hstep : runSteps bgsOddVerifierProg A (s' + 1 + 1)
          ⟨7, [], [], v, clock, q, List.replicate (k + 1) false⟩ =
          runSteps bgsOddVerifierProg A s'
          ⟨7, [], [], v, clock, false :: q, List.replicate k false⟩ := rfl
      rw [hstep, bgsOdd_drainW A k v clock (false :: q) s' (by omega)]
      have hsub : s' - (2 * k + 1) = s' + 1 + 1 - (2 * (k + 1) + 1) := by omega
      have hrep : List.replicate k false ++ (false :: q) =
          List.replicate (k + 1) false ++ q := by
        rw [List.replicate_succ', List.append_assoc, List.singleton_append]
      rw [hsub, hrep]

/-- Exact execution semantics of `bgsOddVerifierProg`. -/
theorem runSteps_bgsOddVerifierProg (A : Oracle) (x : Word) (bu : Bool) (y : Word)
    (clockLen steps : Nat) (hsteps : 4 * x.length + 2 * y.length + 9 ≤ steps) :
    runSteps bgsOddVerifierProg A steps (initCfg x (bu :: y) [] clockLen) =
      (isUnary x && A (true :: y ++ List.replicate x.length false)) := by
  unfold initCfg
  rw [bgsOdd_scanX A x (bu :: y) [] (List.replicate clockLen true) [] [] steps (by omega)]
  cases hux : isUnary x with
  | false => simp
  | true =>
      simp only [↓reduceIte, Bool.true_and, List.append_nil]
      set s1 := steps - (2 * x.length + 1)
      have hs1 : 2 * x.length + 2 * y.length + 8 ≤ s1 := by omega
      obtain ⟨s2, hs2⟩ : ∃ s2, s1 = s2 + 2 := ⟨s1 - 2, by omega⟩
      rw [hs2]
      have hstep23 : runSteps bgsOddVerifierProg A (s2 + 2)
          ⟨2, [], bu :: y, [], List.replicate clockLen true, [], List.replicate x.length false⟩ =
          runSteps bgsOddVerifierProg A s2
          ⟨4, [], y, [], List.replicate clockLen true, [true], List.replicate x.length false⟩ := by
        cases bu <;> rfl
      rw [hstep23]
      rw [bgsOdd_copyU A y [] (List.replicate clockLen true) [true]
        (List.replicate x.length false) s2 (by omega)]
      set s3 := s2 - (2 * y.length + 1)
      have hs3 : 2 * x.length + 5 ≤ s3 := by omega
      rw [bgsOdd_drainW A x.length [] (List.replicate clockLen true) (y.reverse ++ [true]) s3
        (by omega)]
      set s4 := s3 - (2 * x.length + 1)
      have hs4 : 4 ≤ s4 := by omega
      obtain ⟨s5, hs5⟩ : ∃ s5, s4 = s5 + 2 := ⟨s4 - 2, by omega⟩
      rw [hs5]
      have hrev : (List.replicate x.length false ++ (y.reverse ++ [true])).reverse =
          true :: y ++ List.replicate x.length false := by
        simp [List.reverse_append, List.reverse_replicate]
      simp only [runSteps, bgsOddVerifierProg, List.getElem?_cons_succ, List.getElem?_cons_zero,
        hrev]
      cases A (true :: y ++ List.replicate x.length false) <;> rfl

/-- Concrete `NP^A` oracle machine deciding `bgsOddLang A`. -/
def bgsOddNPMachine : WitnessOracleMachine :=
  { prog := bgsOddVerifierProg
    witBound := PolyBound.linear 1
    timeBound := PolyBound.linear 3
    flip := false }

/-- **Membership Theorem 3:** For every oracle `A`, `bgsOddLang A ∈ NP^A`. -/
theorem bgsOddLang_inNP (A : Oracle) : InNP A (bgsOddLang A) := by
  refine ⟨bgsOddNPMachine, fun x => ?_⟩
  rw [bgsOddLang_eq_true_iff]
  unfold evalNP evalWitnessBody bgsOddNPMachine
  have hwlen : (PolyBound.linear 1).eval x.length = x.length + 1 := by simp
  simp only [Bool.false_xor]
  constructor
  · rintro ⟨hux, y, hy⟩
    obtain ⟨u, hu⟩ := exists_bitVec_cons false y
    refine ⟨u.cast hwlen.symm, ?_⟩
    rw [bitVecToWord_cast, hu]
    rw [runSteps_bgsOddVerifierProg A x false (bitVecToWord y) ((PolyBound.linear 3).eval x.length)
      (stepBudget (PolyBound.linear 3) x.length) (by simp [stepBudget]; omega)]
    rw [hux, Bool.true_and]
    exact hy
  · rintro ⟨u, hu⟩
    obtain ⟨bu, y, hu'⟩ := bitVecToWord_succ (u.cast hwlen)
    rw [bitVecToWord_cast] at hu'
    rw [hu'] at hu
    rw [runSteps_bgsOddVerifierProg A x bu (bitVecToWord y) ((PolyBound.linear 3).eval x.length)
      (stepBudget (PolyBound.linear 3) x.length) (by simp [stepBudget]; omega)] at hu
    rw [Bool.and_eq_true] at hu
    exact ⟨hu.1, y, hu.2⟩

end PNP.BS79Sigma2OracleMachineCore
