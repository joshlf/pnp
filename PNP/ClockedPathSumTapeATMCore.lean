/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.ClockedClassRefutationAndKernelCore

/-!
# Clocked Exact-Integer Path-Sum `TapeATM` Core (`InClockedPSPACEPoly`)

This module builds a single uniform deterministic polynomial-space alternating Turing machine
(`CKSAlternatingTMCore.TapeATM`) that executes self-delimiting exact-integer path-sum register
programs over `InClockedPSPACEPoly`:

1. **Exact-Integer Path-Sum Register Virtual Machine (`Section 1`):**
   Defines a `Type 0` finite-register instruction language (`RegOp`, `RegJob`, `evalRegJob`) and its
   self-delimiting unary-operand advice encoding `encodeRegJob` (`PolyBounded`), supporting both
   classical reversible counting (`PP/poly`) and exact-integer Feynman path-integral trace summation
   (`QMA/poly`) with zero floating-point approximation.
2. **Deterministic `CKSAlternatingTMCore.TapeATM` Compiler (`Section 2`):**
   Constructs `pathSumTapeATM : TapeATM PState PSym` reading `BFP05.pairWord x (encodeRegJob (J x.length))`
   in work space `TCfg.size ≤ (J n).spaceBound n`, and proves `evalRegJob_inClockedPSPACEPoly` via
   `transportTapeATM` and `tapeATM_transport_equiv`.
3. **`PolyBounded` Closure Utilities & Reusable Register-Program Builders (`Section 3`):**
   Provides polynomial-bound closure lemmas (`pb_mono`, `pb_add`, `pb_mul`, `pb_of_mul_pow`,
   `pb_regJob_encode`, `pb_regJob_space`), finite-sum conversion (`sumPathTerms_eq_fin_sum`), and
   range-clear/input/constant/coin register loaders (`clearRange`, `loadRangeInput`, `loadConstWord`,
   `loadRangeCoin`).
-/

set_option autoImplicit false

namespace PNP.ClockedPathSumTapeATMCore

open PNP.CKSAlternatingTMCore
open PNP.CKSAPTimeEqPSPACETheorem
open PNP.ClockedClassRefutationAndKernelCore
open scoped BigOperators

/-- Binary word over `{false, true}`. -/
abbrev Word := List Bool

/-! ## Section 1: Pure Exact-Integer Path-Sum Register Machine & Self-Delimiting Advice Encoding -/

/-- Elementary bit-register operations executed inside each counter iteration of `pathSumTapeATM`. -/
inductive RegOp where
  -- Clear register bit `t` to `false`.
  | setZero (t : ℕ)
  -- Negate register bit `t`.
  | flip (t : ℕ)
  -- Copy input bit `x[src]` into register bit `dst`.
  | loadInput (src dst : ℕ)
  -- Copy loop-counter bit `coin[cIdx]` into register bit `dst`.
  | loadCoin (cIdx dst : ℕ)
  -- Controlled-NOT `reg[t] := reg[t] ^^ reg[c]`.
  | cnot (c t : ℕ)
  -- Toffoli `reg[t] := reg[t] ^^ (reg[c₁] && reg[c₂])`.
  | ccx (c₁ c₂ t : ℕ)
  deriving DecidableEq, Repr

/-- Pure single-instruction transition on a register state `reg : ℕ → Bool` given input bits `xBit`
and counter bits `coinBit`. -/
def evalRegOp (xBit coinBit : ℕ → Bool) (op : RegOp) (reg : ℕ → Bool) : ℕ → Bool := match op with
  | .setZero t => Function.update reg t false
  | .flip t => Function.update reg t (!reg t)
  | .loadInput src dst => Function.update reg dst (xBit src)
  | .loadCoin cIdx dst => Function.update reg dst (coinBit cIdx)
  | .cnot c t => Function.update reg t (reg t ^^ reg c)
  | .ccx c₁ c₂ t => Function.update reg t (reg t ^^ (reg c₁ && reg c₂))

/-- Sequential execution of a `List RegOp` program from initial register array `reg`. -/
def evalRegProg (xBit coinBit : ℕ → Bool) (prog : List RegOp) (reg : ℕ → Bool) : ℕ → Bool :=
  prog.foldl (fun st op => evalRegOp xBit coinBit op st) reg

/-- Evaluating the empty register program leaves registers unchanged. -/
@[simp] theorem evalRegProg_nil (xBit coinBit : ℕ → Bool) (reg : ℕ → Bool) :
    evalRegProg xBit coinBit [] reg = reg := rfl

/-- Evaluating a cons register program executes the head then the tail. -/
@[simp] theorem evalRegProg_cons (xBit coinBit : ℕ → Bool) (op : RegOp) (rest : List RegOp)
    (reg : ℕ → Bool) :
    evalRegProg xBit coinBit (op :: rest) reg = evalRegProg xBit coinBit rest (evalRegOp xBit coinBit op reg) := rfl

/-- Register program evaluation distributes over list concatenation. -/
@[simp] theorem evalRegProg_append (xBit coinBit : ℕ → Bool) (p₁ p₂ : List RegOp) (reg : ℕ → Bool) :
    evalRegProg xBit coinBit (p₁ ++ p₂) reg = evalRegProg xBit coinBit p₂ (evalRegProg xBit coinBit p₁ reg) :=
  List.foldl_append

/-- Non-negative `{0, 1, 2}` path weight contributed by `(valid, neg) = (reg 0, reg 1)`:
`1` when `valid = false` (neutral `0` sign shifted by `+1`), `2` when `valid = true ∧ neg = false`
(`+1` sign shifted by `+1`), and `0` when `valid = true ∧ neg = true` (`-1` sign shifted by `+1`). -/
def pathTerm (valid neg : Bool) : ℕ := if !valid then 1 else if neg then 0 else 2

/-- Well-scopedness of a single `RegOp` with respect to input length `n`, coin count `C`, and
register width `R`. -/
def RegOp.WellScoped (n C R : ℕ) : RegOp → Prop
  | .setZero t => t < R
  | .flip t => t < R
  | .loadInput src dst => src < n ∧ dst < R
  | .loadCoin cIdx dst => cIdx < C ∧ dst < R
  | .cnot c t => c < R ∧ t < R
  | .ccx c₁ c₂ t => c₁ < R ∧ c₂ < R ∧ t < R

/-- Upper bound on the maximum operand index mentioned in a `RegOp` (for advice-length bounding). -/
def RegOp.boundCost : RegOp → ℕ
  | .setZero t => t + 5
  | .flip t => t + 5
  | .loadInput src dst => src + dst + 6
  | .loadCoin cIdx dst => cIdx + dst + 6
  | .cnot c t => c + t + 6
  | .ccx c₁ c₂ t => c₁ + c₂ + t + 7

/-- Little-endian binary value of a Boolean list `bs : List Bool`. -/
def bitsToNatLE : List Bool → ℕ
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * bitsToNatLE bs

/-- Little-endian `k`-bit expansion of `m : ℕ`. -/
def natToBitsLE : ℕ → ℕ → List Bool
  | 0, _ => []
  | k + 1, m => (m % 2 == 1) :: natToBitsLE k (m / 2)

/-- Length of `natToBitsLE k m` is `k`. -/
@[simp] theorem natToBitsLE_length (k m : ℕ) : (natToBitsLE k m).length = k := by
  induction k generalizing m with
  | zero => rfl
  | succ k ih => simp [natToBitsLE, ih]

/-- `bitsToNatLE bs` is strictly less than `2 ^ bs.length`. -/
theorem bitsToNatLE_lt : ∀ bs : List Bool, bitsToNatLE bs < 2 ^ bs.length
  | [] => by simp [bitsToNatLE]
  | b :: bs => by
      have ih := bitsToNatLE_lt bs
      simp only [bitsToNatLE, List.length_cons, Nat.pow_succ']
      cases b <;> simp <;> omega

/-- `bitsToNatLE` is a left inverse to `natToBitsLE k` on numbers `< 2 ^ k`. -/
theorem bitsToNatLE_natToBitsLE : ∀ (k m : ℕ), m < 2 ^ k → bitsToNatLE (natToBitsLE k m) = m
  | 0, m, hm => by simp at hm; subst hm; rfl
  | k + 1, m, hm => by
      have hdiv : m / 2 < 2 ^ k := by rw [Nat.pow_succ'] at hm; omega
      simp only [natToBitsLE, bitsToNatLE, bitsToNatLE_natToBitsLE k (m / 2) hdiv]
      rcases Nat.mod_two_eq_zero_or_one m with h | h <;> simp [h] <;> omega

/-- Bit `j` of `bitsToNatLE bs` equals `bs.getD j false`. -/
theorem bitsToNatLE_testBit : ∀ (bs : List Bool) (j : ℕ), (bitsToNatLE bs).testBit j = bs.getD j false
  | [], j => by simp [bitsToNatLE]
  | b :: bs, 0 => by cases b <;> simp [bitsToNatLE, Nat.testBit_zero]
  | b :: bs, j + 1 => by
      rw [bitsToNatLE, Nat.testBit_succ]
      have hdiv : ((if b then 1 else 0) + 2 * bitsToNatLE bs) / 2 = bitsToNatLE bs := by
        cases b
        · simp
        · simp; omega
      rw [hdiv, bitsToNatLE_testBit bs j]
      simp

/-- Declarative `Type 0` path-sum job specification executed uniformly by `pathSumTapeATM`. -/
structure RegJob where
  -- Number of loop-counter coin bits `C`.
  numCoins : ℕ
  -- Unsigned accumulator bit-width `A` (`A = C + 2`).
  accWidth : ℕ
  -- Initial little-endian `A`-bit accumulator value `initAcc`.
  initAcc : List Bool
  -- Working register bit-width `R` (`R ≥ 2`; bit `0` = `valid`, bit `1` = `neg`).
  regWidth : ℕ
  -- Per-iteration straight-line register program.
  prog : List RegOp
  deriving DecidableEq, Repr

/-- Sum of `pathTerm` over `cnt` consecutive counter values starting at `startIdx`. -/
def sumPathTerms (J : RegJob) (x : Word) : ℕ → ℕ → ℕ
  | _, 0 => 0
  | start, k + 1 =>
      let finReg := evalRegProg (fun i => x.getD i false) (fun i => start.testBit i)
        J.prog (fun _ => false)
      pathTerm (finReg 0) (finReg 1) + sumPathTerms J x (start + 1) k

/-- Pure mathematical semantics of `RegJob` on input `x : Word`: adds all `2 ^ J.numCoins` path
terms into `bitsToNatLE J.initAcc` modulo `2 ^ J.accWidth` and tests the most-significant
accumulator bit `J.accWidth - 1`. -/
def evalRegJob (J : RegJob) (x : Word) : Bool :=
  let total := (bitsToNatLE J.initAcc + sumPathTerms J x 0 (2 ^ J.numCoins)) % (2 ^ J.accWidth)
  total.testBit (J.accWidth - 1)

/-- Well-formedness predicate for `J : RegJob` at input length `n`. -/
def RegJob.WellFormed (J : RegJob) (n : ℕ) : Prop := J.accWidth = J.numCoins + 2 ∧
  J.initAcc.length = J.accWidth ∧
  bitsToNatLE J.initAcc < 2 ^ (J.numCoins + 1) ∧
  2 ≤ J.regWidth ∧
  ∀ op ∈ J.prog, op.WellScoped n J.numCoins J.regWidth

/-- Work-tape cell budget sufficient to run `pathSumTapeATM` on `(x, encodeRegJob J)` for `|x| = n`. -/
def RegJob.spaceBound (J : RegJob) (n : ℕ) : ℕ := n + J.numCoins + J.accWidth + J.regWidth + 4

/-- Each path-sum iteration adds at most `2`, so `sumPathTerms ≤ 2 * k`. -/
theorem sumPathTerms_le (J : RegJob) (x : Word) :
    ∀ (start k : ℕ), sumPathTerms J x start k ≤ 2 * k
  | _, 0 => by simp [sumPathTerms]
  | start, k + 1 => by
      simp only [sumPathTerms]
      have ih := sumPathTerms_le J x (start + 1) k
      have hp : ∀ a b : Bool, pathTerm a b ≤ 2 := by decide
      have h1 := hp (evalRegProg (fun i => x.getD i false) (fun i => start.testBit i) J.prog
          (fun _ => false) 0)
        (evalRegProg (fun i => x.getD i false) (fun i => start.testBit i) J.prog (fun _ => false) 1)
      omega

/-- Well-formed `RegJob`s never overflow `2 ^ accWidth`, and `evalRegJob` tests bit `numCoins + 1`. -/
theorem evalRegJob_no_overflow {J : RegJob} (x : Word) {n : ℕ} (hwf : J.WellFormed n) :
    let raw := bitsToNatLE J.initAcc + sumPathTerms J x 0 (2 ^ J.numCoins)
    raw < 2 ^ J.accWidth ∧
    (evalRegJob J x = true ↔ 2 ^ (J.numCoins + 1) ≤ raw) := by
  rcases hwf with ⟨hA, _, hInit, _, _⟩
  intro raw
  have hsum : sumPathTerms J x 0 (2 ^ J.numCoins) ≤ 2 ^ (J.numCoins + 1) := by
    have h1 := sumPathTerms_le J x 0 (2 ^ J.numCoins)
    rw [Nat.pow_succ']
    omega
  have hlt : raw < 2 ^ J.accWidth := by
    dsimp only [raw]
    rw [hA, show J.numCoins + 2 = (J.numCoins + 1) + 1 by omega, Nat.pow_succ']
    omega
  refine ⟨hlt, ?_⟩
  unfold evalRegJob
  dsimp only at hlt ⊢
  change (raw % 2 ^ J.accWidth).testBit (J.accWidth - 1) = true ↔ 2 ^ (J.numCoins + 1) ≤ raw
  rw [Nat.mod_eq_of_lt hlt, show J.accWidth - 1 = J.numCoins + 1 by omega]
  rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq]
  have hdiv_lt : raw / 2 ^ (J.numCoins + 1) < 2 := by
    apply Nat.div_lt_of_lt_mul
    have hmul : 2 ^ (J.numCoins + 1) * 2 = 2 ^ J.accWidth := by
      rw [← Nat.pow_succ, show (J.numCoins + 1).succ = J.accWidth by omega]
    rwa [hmul]
  constructor
  · intro hmod
    have hne : raw / 2 ^ (J.numCoins + 1) ≠ 0 := fun h0 => by rw [h0] at hmod; simp at hmod
    have hpos : 1 ≤ raw / 2 ^ (J.numCoins + 1) := Nat.pos_of_ne_zero hne
    have h1 := (Nat.le_div_iff_mul_le (Nat.pow_pos (by norm_num))).mp hpos
    simpa using h1
  · intro hge
    have hpos : 1 ≤ raw / 2 ^ (J.numCoins + 1) := by
      rw [Nat.le_div_iff_mul_le (Nat.pow_pos (by norm_num)), one_mul]
      exact hge
    have heq : raw / 2 ^ (J.numCoins + 1) = 1 := by omega
    rw [heq]

/-- 2-bit `[true, b]` pair encoding used inside `encodeProg` so `[false, false]` never occurs inside
an encoded instruction stream. -/
def encProgBit (b : Bool) : Word := [true, b]

/-- Unary natural-number encoding `(true, true)^k ++ [true, false]` inside `encodeProg`. -/
def encProgNat : ℕ → Word
  | 0 => [true, false]
  | k + 1 => true :: true :: encProgNat k

/-- Unary-pair encoding `encProgNat k` has length `2 * k + 2`. -/
@[simp] theorem encProgNat_length (k : ℕ) : (encProgNat k).length = 2 * k + 2 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [encProgNat, ih]; omega

/-- 6-bit (`3` pair) opcode + unary operand encoding of a `RegOp`. -/
def encodeRegOp : RegOp → Word
  | .setZero t => [true, false, true, false, true, false] ++ encProgNat t
  | .flip t => [true, false, true, false, true, true] ++ encProgNat t
  | .loadInput s d => [true, false, true, true, true, false] ++ encProgNat s ++ encProgNat d
  | .loadCoin c d => [true, false, true, true, true, true] ++ encProgNat c ++ encProgNat d
  | .cnot c t => [true, true, true, false, true, false] ++ encProgNat c ++ encProgNat t
  | .ccx c₁ c₂ t =>
      [true, true, true, false, true, true] ++ encProgNat c₁ ++ encProgNat c₂ ++ encProgNat t

/-- Full encoded instruction list `encodeProg prog`. -/
def encodeProg : List RegOp → Word
  | [] => []
  | op :: rest => encodeRegOp op ++ encodeProg rest

/-- Header bit-list encoding `(bs.flatMap fun b => [true, b]) ++ [false]`. -/
def encHdrBits : List Bool → Word
  | [] => [false]
  | b :: bs => true :: b :: encHdrBits bs

/-- Self-delimiting advice word encoding an entire `RegJob`. -/
def encodeRegJob (J : RegJob) : Word := List.replicate J.numCoins true ++ [false] ++
  encHdrBits J.initAcc ++
  List.replicate J.regWidth true ++ [false, false] ++
  encodeProg J.prog

/-- Length bound for a well-scoped encoded register operation. -/
theorem encodeRegOp_length_le {n C R : ℕ} {op : RegOp} (h : op.WellScoped n C R) :
    (encodeRegOp op).length ≤ 6 * (n + C + R) + 12 := by
  cases op <;> simp only [RegOp.WellScoped] at h <;>
    simp only [encodeRegOp, List.length_append, encProgNat_length, List.length_cons, List.length_nil] <;> omega

/-- Length bound for a well-scoped encoded register program. -/
theorem encodeProg_length_le {n C R : ℕ} :
    ∀ (prog : List RegOp), (∀ op ∈ prog, op.WellScoped n C R) →
      (encodeProg prog).length ≤ prog.length * (6 * (n + C + R) + 12)
  | [], _ => by simp [encodeProg]
  | op :: rest, hall => by
      have h1 := encodeRegOp_length_le (hall op List.mem_cons_self)
      have h2 := encodeProg_length_le rest (fun u hu => hall u (List.mem_cons_of_mem op hu))
      rw [encodeProg, List.length_append, List.length_cons, Nat.succ_mul]
      omega

/-- Header bitlist encoding `encHdrBits bs` has length `2 * bs.length`. -/
@[simp] theorem encHdrBits_length (bs : List Bool) : (encHdrBits bs).length = 2 * bs.length + 1 := by
  induction bs with
  | nil => rfl
  | cons _ _ ih => simp [encHdrBits, ih]; omega

/-- Polynomial-friendly length bound for `encodeRegJob J`. -/
theorem encodeRegJob_length_le {n : ℕ} {J : RegJob} (hwf : J.WellFormed n) :
    (encodeRegJob J).length ≤
      J.numCoins + 2 * J.accWidth + J.regWidth + 6 +
        J.prog.length * (6 * (n + J.numCoins + J.regWidth) + 12) := by
  rcases hwf with ⟨_, hInitLen, _, _, hProg⟩
  have hp := encodeProg_length_le J.prog hProg
  simp only [encodeRegJob, List.length_append, List.length_replicate, encHdrBits_length,
    hInitLen, List.length_cons, List.length_nil]
  omega

/-- Every word inside `encodeProg` is an exact concatenation of 2-bit `[true, b]` pairs. -/
private inductive IsProgPairs : Word → Prop
  | nil : IsProgPairs []
  | cons (b : Bool) {w : Word} : IsProgPairs w → IsProgPairs (true :: b :: w)
private theorem isProgPairs_append {u v : Word} (hu : IsProgPairs u) (hv : IsProgPairs v) :
    IsProgPairs (u ++ v) := by
  induction hu with
  | nil => exact hv
  | cons b _ ih => exact .cons b ih
private theorem isProgPairs_encProgNat : ∀ k : ℕ, IsProgPairs (encProgNat k)
  | 0 => .cons false .nil
  | k + 1 => .cons true (isProgPairs_encProgNat k)
private theorem isProgPairs_encodeRegOp (op : RegOp) : IsProgPairs (encodeRegOp op) := by
  cases op with
  | setZero t =>
      exact .cons false (.cons false (.cons false (isProgPairs_encProgNat t)))
  | flip t =>
      exact .cons false (.cons false (.cons true (isProgPairs_encProgNat t)))
  | loadInput s d =>
      exact isProgPairs_append
        (.cons false (.cons true (.cons false (isProgPairs_encProgNat s))))
        (isProgPairs_encProgNat d)
  | loadCoin c d =>
      exact isProgPairs_append
        (.cons false (.cons true (.cons true (isProgPairs_encProgNat c))))
        (isProgPairs_encProgNat d)
  | cnot c t =>
      exact isProgPairs_append
        (.cons true (.cons false (.cons false (isProgPairs_encProgNat c))))
        (isProgPairs_encProgNat t)
  | ccx c₁ c₂ t =>
      exact isProgPairs_append
        (isProgPairs_append
          (.cons true (.cons false (.cons true (isProgPairs_encProgNat c₁))))
          (isProgPairs_encProgNat c₂))
        (isProgPairs_encProgNat t)
private theorem isProgPairs_encodeProg : ∀ prog : List RegOp, IsProgPairs (encodeProg prog)
  | [] => .nil
  | op :: rest => isProgPairs_append (isProgPairs_encodeRegOp op) (isProgPairs_encodeProg rest)

/-! ## Section 2: Uniform Deterministic `TapeATM` Compiler (`pathSumTapeATM`) -/

/-- Multi-track work-tape symbol of `pathSumTapeATM` (`2^8 = 256` symbols). -/
structure PSym where
  -- Marker true exclusively on work-tape cell `0`.
  atZero : Bool
  -- Cached input bit `x[i]`.
  xBit : Bool
  -- Domain mask `true` on coin cells `0 .. C - 1`.
  inCoin : Bool
  -- Current `C`-bit binary counter bit.
  coin : Bool
  -- Domain mask `true` on accumulator cells `0 .. A - 1`.
  inAcc : Bool
  -- Current `A`-bit unsigned accumulator bit.
  acc : Bool
  -- Domain mask `true` on working-register cells `0 .. R - 1`.
  inReg : Bool
  -- Current `R`-bit working-register bit.
  reg : Bool
  deriving DecidableEq, Repr

/-- Blank work-tape symbol (all tracks `false`). -/
def blankPSym : PSym := ⟨false, false, false, false, false, false, false, false⟩
private def psymTupleEquiv : PSym ≃
    Bool × Bool × Bool × Bool × Bool × Bool × Bool × Bool where
  toFun g := (g.atZero, g.xBit, g.inCoin, g.coin, g.inAcc, g.acc, g.inReg, g.reg)
  invFun t := ⟨t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.1, t.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2⟩
  left_inv g := by cases g; rfl
  right_inv t := by rcases t with ⟨_, _, _, _, _, _, _, _⟩; rfl

instance : Fintype PSym := Fintype.ofEquiv _ psymTupleEquiv.symm

/-- Continuation tag executed upon completing a unary operand scan `encProgNat k` at `whead = k`. -/
inductive ScanCont where
  -- Clear `reg[k] := false` and return to `fetch0`.
  | doSetZero
  -- Flip `reg[k] := !reg[k]` and return to `fetch0`.
  | doFlip
  -- Read `v := xBit[k]` and scan destination register operand.
  | readInput1
  -- Read `v := coin[k]` and scan destination register operand.
  | readCoin1
  -- Read `v := reg[k]` and scan `cnot` target operand.
  | readCnot1
  -- Read `v₁ := reg[k]` and scan second `ccx` control operand.
  | readCcx1
  -- Read `v₂ := reg[k]` and scan `ccx` target operand with `v₁ && v₂`.
  | readCcx2 (v₁ : Bool)
  -- Overwrite `reg[k] := v` and return to `fetch0`.
  | writeReg (v : Bool)
  -- Update `reg[k] := reg[k] ^^ v` and return to `fetch0`.
  | xorReg (v : Bool)
  deriving DecidableEq, Repr

instance : Fintype ScanCont where
  elems := {.doSetZero, .doFlip, .readInput1, .readCoin1, .readCnot1, .readCcx1,
    .readCcx2 false, .readCcx2 true, .writeReg false, .writeReg true, .xorReg false, .xorReg true}
  complete x := by
    cases x with
    | readCcx2 b => cases b <;> simp
    | writeReg b => cases b <;> simp
    | xorReg b => cases b <;> simp
    | _ => simp

/-- Continuation state entered once `rewindW` returns `whead` to cell `0`. -/
inductive RewindTarget where
  -- Begin scanning `numCoins` unary header.
  | toInitCoins
  -- Begin scanning `initAcc` header bits.
  | toInitAcc
  -- Begin scanning `regWidth` unary header.
  | toInitReg
  -- Begin clearing registers at start of a counter iteration.
  | toIterClear
  -- Fetch next instruction in `encodeProg`.
  | toFetch0
  -- Scan destination register operand and write `v`.
  | toWriteReg (v : Bool)
  -- Scan target register operand and XOR with `v`.
  | toXorReg (v : Bool)
  -- Scan second `ccx` control operand carrying `v₁`.
  | toCcx2 (v₁ : Bool)
  -- Increment `C`-bit coin counter after accumulator update.
  | toIncCoin
  -- Begin rewinding `ihead` from end-of-tape back to `progStart`.
  | toRewStart
  -- Scan to accumulator MSB `acc[A - 1]` to make final accept/reject decision.
  | toFindAccEnd
  deriving DecidableEq, Repr

instance : Fintype RewindTarget where
  elems := {.toInitCoins, .toInitAcc, .toInitReg, .toIterClear, .toFetch0,
    .toWriteReg false, .toWriteReg true, .toXorReg false, .toXorReg true,
    .toCcx2 false, .toCcx2 true, .toIncCoin, .toRewStart, .toFindAccEnd}
  complete x := by
    cases x with
    | toWriteReg b => cases b <;> simp
    | toXorReg b => cases b <;> simp
    | toCcx2 b => cases b <;> simp
    | _ => simp

/-- Control states of `pathSumTapeATM`. -/
inductive PState where
  -- Step 0: mark cell `0` with `atZero := true`.
  | initZero
  -- Read even bit of `doubleBits x ++ [false, true]`.
  | copyX0
  -- Read odd bit of `doubleBits x ++ [false, true]` and compare with `b0`.
  | copyX1 (b0 : Bool)
  -- Scan `1^C 0` and mark `inCoin := true`.
  | initCoins
  -- Read marker bit of `encHdrBits initAcc`.
  | initAcc0
  -- Read payload bit of `encHdrBits initAcc`.
  | initAcc1
  -- Scan `1^R 0` and mark `inReg := true`.
  | initReg
  -- Skip the second `false` of the `[false, false]` program-start delimiter.
  | skipProgDelim
  -- Rewind `whead` left until `g.atZero = true`, then enter `tgt`.
  | rewindW (tgt : RewindTarget)
  -- Clear `reg[0 .. R - 1]` to `false` before executing `prog`.
  | iterClearReg
  -- Read first bit of opcode pair `0` (or `none` at end of `prog`).
  | fetch0
  -- Read payload `b₂` of opcode pair `0`.
  | fetch1
  -- Read leading `true` of opcode pair `1`.
  | fetch2 (b₂ : Bool)
  -- Read payload `b₁` of opcode pair `1`.
  | fetch3 (b₂ : Bool)
  -- Read leading `true` of opcode pair `2`.
  | fetch4 (b₂ b₁ : Bool)
  -- Read payload `b₀` of opcode pair `2` and dispatch.
  | fetch5 (b₂ b₁ : Bool)
  -- Read leading `true` of unary operand pair `[true, b]`.
  | scanPair0 (cont : ScanCont)
  -- Read payload `b` of unary operand pair `[true, b]`.
  | scanPair1 (cont : ScanCont)
  -- Read `neg = reg[1]` at `whead = 1` carrying `valid = reg[0]`.
  | readNeg (valid : Bool)
  -- Ripple-carry increment `acc` while `g.inAcc = true`.
  | incAcc
  -- Ripple-carry increment `coin` while `g.inCoin = true`.
  | incCoin
  -- Step `ihead` left from endmarker `none` into `encodeProg`.
  | rewStart
  -- Move `ihead` left across `encodeProg` looking for first `false`.
  | rewScan
  -- Saw one `false` while moving `ihead` left; check if preceded by second `false`.
  | rewSawFalse
  -- Step `ihead` right one final cell onto `progStart` and start next iteration.
  | rewStepIn
  -- Scan right across `inAcc` to cell `A`, then step left to `A - 1`.
  | findAccEnd
  -- Read `acc[A - 1]` and transition to `accSt` or `rejSt`.
  | checkAccMSB
  -- Halting accepting state.
  | accSt
  -- Halting rejecting state.
  | rejSt
  deriving DecidableEq, Repr
private def pstateEquiv : PState ≃ Fin 36 ⊕ RewindTarget ⊕ ScanCont ⊕ ScanCont where
  toFun
    | .initZero => .inl 0 | .copyX0 => .inl 1 | .copyX1 false => .inl 2 | .copyX1 true => .inl 3
    | .initCoins => .inl 4 | .initAcc0 => .inl 5 | .initAcc1 => .inl 6 | .initReg => .inl 7
    | .skipProgDelim => .inl 8 | .iterClearReg => .inl 9 | .fetch0 => .inl 10 | .fetch1 => .inl 11
    | .fetch2 false => .inl 12 | .fetch2 true => .inl 13 | .fetch3 false => .inl 14 | .fetch3 true => .inl 15
    | .fetch4 false false => .inl 16 | .fetch4 false true => .inl 17 | .fetch4 true false => .inl 18
    | .fetch4 true true => .inl 19 | .fetch5 false false => .inl 20 | .fetch5 false true => .inl 21
    | .fetch5 true false => .inl 22 | .fetch5 true true => .inl 23 | .readNeg false => .inl 24
    | .readNeg true => .inl 25 | .incAcc => .inl 26 | .incCoin => .inl 27 | .rewStart => .inl 28
    | .rewScan => .inl 29 | .rewSawFalse => .inl 30 | .rewStepIn => .inl 31 | .findAccEnd => .inl 32
    | .checkAccMSB => .inl 33 | .accSt => .inl 34 | .rejSt => .inl 35 | .rewindW tgt => .inr (.inl tgt)
    | .scanPair0 c => .inr (.inr (.inl c)) | .scanPair1 c => .inr (.inr (.inr c))
  invFun
    | .inl ⟨0, _⟩ => .initZero | .inl ⟨1, _⟩ => .copyX0 | .inl ⟨2, _⟩ => .copyX1 false | .inl ⟨3, _⟩ => .copyX1 true
    | .inl ⟨4, _⟩ => .initCoins | .inl ⟨5, _⟩ => .initAcc0 | .inl ⟨6, _⟩ => .initAcc1 | .inl ⟨7, _⟩ => .initReg
    | .inl ⟨8, _⟩ => .skipProgDelim | .inl ⟨9, _⟩ => .iterClearReg | .inl ⟨10, _⟩ => .fetch0
    | .inl ⟨11, _⟩ => .fetch1 | .inl ⟨12, _⟩ => .fetch2 false | .inl ⟨13, _⟩ => .fetch2 true
    | .inl ⟨14, _⟩ => .fetch3 false | .inl ⟨15, _⟩ => .fetch3 true | .inl ⟨16, _⟩ => .fetch4 false false
    | .inl ⟨17, _⟩ => .fetch4 false true | .inl ⟨18, _⟩ => .fetch4 true false | .inl ⟨19, _⟩ => .fetch4 true true
    | .inl ⟨20, _⟩ => .fetch5 false false | .inl ⟨21, _⟩ => .fetch5 false true | .inl ⟨22, _⟩ => .fetch5 true false
    | .inl ⟨23, _⟩ => .fetch5 true true | .inl ⟨24, _⟩ => .readNeg false | .inl ⟨25, _⟩ => .readNeg true
    | .inl ⟨26, _⟩ => .incAcc | .inl ⟨27, _⟩ => .incCoin | .inl ⟨28, _⟩ => .rewStart | .inl ⟨29, _⟩ => .rewScan
    | .inl ⟨30, _⟩ => .rewSawFalse | .inl ⟨31, _⟩ => .rewStepIn | .inl ⟨32, _⟩ => .findAccEnd
    | .inl ⟨33, _⟩ => .checkAccMSB | .inl ⟨34, _⟩ => .accSt | .inl ⟨_, _⟩ => .rejSt
    | .inr (.inl tgt) => .rewindW tgt | .inr (.inr (.inl c)) => .scanPair0 c | .inr (.inr (.inr c)) => .scanPair1 c
  left_inv s := by
    cases s with
    | copyX1 b => cases b <;> rfl | fetch2 b => cases b <;> rfl | fetch3 b => cases b <;> rfl
    | fetch4 a b => cases a <;> cases b <;> rfl | fetch5 a b => cases a <;> cases b <;> rfl
    | readNeg b => cases b <;> rfl | _ => rfl
  right_inv x := by
    rcases x with ⟨k, hk⟩ | tgt | c | c
    · rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ |
        _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | k
      all_goals first | rfl | omega
    · rfl
    · rfl
    · rfl

instance : Fintype PState := Fintype.ofEquiv _ pstateEquiv.symm

/-- Map a `RewindTarget` to the next `PState` once `whead = 0` is reached. -/
def enterRewindTarget : RewindTarget → PState
  | .toInitCoins => .initCoins
  | .toInitAcc => .initAcc0
  | .toInitReg => .initReg
  | .toIterClear => .iterClearReg
  | .toFetch0 => .fetch0
  | .toWriteReg v => .scanPair0 (.writeReg v)
  | .toXorReg v => .scanPair0 (.xorReg v)
  | .toCcx2 v₁ => .scanPair0 (.readCcx2 v₁)
  | .toIncCoin => .incCoin
  | .toRewStart => .rewStart
  | .toFindAccEnd => .findAccEnd

/-- Execute the terminal action of a `ScanCont` at `whead = k` (with `ihead` advancing `.right`
past the `[true, false]` end-of-unary pair). -/
def execScanCont (cont : ScanCont) (g : PSym) : PState × PSym × Dir × Dir := match cont with
  | .doSetZero => (.rewindW .toFetch0, { g with reg := false }, .right, .stay)
  | .doFlip => (.rewindW .toFetch0, { g with reg := !g.reg }, .right, .stay)
  | .readInput1 => (.rewindW (.toWriteReg g.xBit), g, .right, .stay)
  | .readCoin1 => (.rewindW (.toWriteReg g.coin), g, .right, .stay)
  | .readCnot1 => (.rewindW (.toXorReg g.reg), g, .right, .stay)
  | .readCcx1 => (.rewindW (.toCcx2 g.reg), g, .right, .stay)
  | .readCcx2 v₁ => (.rewindW (.toXorReg (v₁ && g.reg)), g, .right, .stay)
  | .writeReg v => (.rewindW .toFetch0, { g with reg := v }, .right, .stay)
  | .xorReg v => (.rewindW .toFetch0, { g with reg := g.reg ^^ v }, .right, .stay)

/-- Dispatch 3-bit opcode `(b₂, b₁, b₀)` to its initial `ScanCont` (or `.rejSt` on unused tags). -/
def dispatchOpcode (b₂ b₁ b₀ : Bool) : PState := match b₂, b₁, b₀ with
  | false, false, false => .scanPair0 .doSetZero
  | false, false, true  => .scanPair0 .doFlip
  | false, true,  false => .scanPair0 .readInput1
  | false, true,  true  => .scanPair0 .readCoin1
  | true,  false, false => .scanPair0 .readCnot1
  | true,  false, true  => .scanPair0 .readCcx1
  | _,     _,     _     => .rejSt

/-- Deterministic single-transition step `(nextState, writtenSym, iDir, wDir)` of `pathSumTapeATM`. -/
def pathSumStep (q : PState) (a : Option Bool) (g : PSym) : PState × PSym × Dir × Dir := match q with
  | .initZero => (.copyX0, { g with atZero := true }, .stay, .stay)
  | .copyX0 =>
      match a with
      | some b0 => (.copyX1 b0, g, .right, .stay)
      | none => (.rejSt, g, .stay, .stay)
  | .copyX1 b0 =>
      match a with
      | some b1 =>
          if b0 = b1 then (.copyX0, { g with xBit := b0 }, .right, .right)
          else (.rewindW .toInitCoins, g, .right, .stay)
      | none => (.rejSt, g, .stay, .stay)
  | .initCoins =>
      match a with
      | some true => (.initCoins, { g with inCoin := true, coin := false }, .right, .right)
      | some false => (.rewindW .toInitAcc, g, .right, .stay)
      | none => (.rejSt, g, .stay, .stay)
  | .initAcc0 =>
      match a with
      | some true => (.initAcc1, g, .right, .stay)
      | some false => (.rewindW .toInitReg, g, .right, .stay)
      | none => (.rejSt, g, .stay, .stay)
  | .initAcc1 =>
      match a with
      | some b => (.initAcc0, { g with inAcc := true, acc := b }, .right, .right)
      | none => (.rejSt, g, .stay, .stay)
  | .initReg =>
      match a with
      | some true => (.initReg, { g with inReg := true, reg := false }, .right, .right)
      | some false => (.skipProgDelim, g, .right, .stay)
      | none => (.rejSt, g, .stay, .stay)
  | .skipProgDelim =>
      match a with
      | some false => (.rewindW .toIterClear, g, .right, .stay)
      | _ => (.rejSt, g, .stay, .stay)
  | .rewindW tgt =>
      if g.atZero then (enterRewindTarget tgt, g, .stay, .stay)
      else (.rewindW tgt, g, .stay, .left)
  | .iterClearReg =>
      if g.inReg then (.iterClearReg, { g with reg := false }, .stay, .right)
      else (.rewindW .toFetch0, g, .stay, .stay)
  | .fetch0 =>
      match a with
      | none => (.readNeg g.reg, g, .stay, .right)
      | some true => (.fetch1, g, .right, .stay)
      | some false => (.rejSt, g, .stay, .stay)
  | .fetch1 =>
      match a with
      | some b₂ => (.fetch2 b₂, g, .right, .stay)
      | none => (.rejSt, g, .stay, .stay)
  | .fetch2 b₂ =>
      match a with
      | some true => (.fetch3 b₂, g, .right, .stay)
      | _ => (.rejSt, g, .stay, .stay)
  | .fetch3 b₂ =>
      match a with
      | some b₁ => (.fetch4 b₂ b₁, g, .right, .stay)
      | none => (.rejSt, g, .stay, .stay)
  | .fetch4 b₂ b₁ =>
      match a with
      | some true => (.fetch5 b₂ b₁, g, .right, .stay)
      | _ => (.rejSt, g, .stay, .stay)
  | .fetch5 b₂ b₁ =>
      match a with
      | some b₀ => (dispatchOpcode b₂ b₁ b₀, g, .right, .stay)
      | none => (.rejSt, g, .stay, .stay)
  | .scanPair0 cont =>
      match a with
      | some true => (.scanPair1 cont, g, .right, .stay)
      | _ => (.rejSt, g, .stay, .stay)
  | .scanPair1 cont =>
      match a with
      | some true => (.scanPair0 cont, g, .right, .right)
      | some false => execScanCont cont g
      | none => (.rejSt, g, .stay, .stay)
  | .readNeg valid =>
      if !valid then (.incAcc, g, .stay, .left)
      else if !g.reg then (.incAcc, g, .stay, .stay)
      else (.incCoin, g, .stay, .left)
  | .incAcc =>
      if g.inAcc then
        if g.acc then (.incAcc, { g with acc := false }, .stay, .right)
        else (.rewindW .toIncCoin, { g with acc := true }, .stay, .stay)
      else (.rewindW .toIncCoin, g, .stay, .stay)
  | .incCoin =>
      if g.inCoin then
        if g.coin then (.incCoin, { g with coin := false }, .stay, .right)
        else (.rewindW .toRewStart, { g with coin := true }, .stay, .stay)
      else (.rewindW .toFindAccEnd, g, .stay, .stay)
  | .rewStart => (.rewScan, g, .left, .stay)
  | .rewScan =>
      match a with
      | some true => (.rewScan, g, .left, .stay)
      | some false => (.rewSawFalse, g, .left, .stay)
      | none => (.rejSt, g, .stay, .stay)
  | .rewSawFalse =>
      match a with
      | some true => (.rewScan, g, .left, .stay)
      | some false => (.rewStepIn, g, .right, .stay)
      | none => (.rejSt, g, .stay, .stay)
  | .rewStepIn => (.iterClearReg, g, .right, .stay)
  | .findAccEnd =>
      if g.inAcc then (.findAccEnd, g, .stay, .right)
      else (.checkAccMSB, g, .stay, .left)
  | .checkAccMSB =>
      if g.acc then (.accSt, g, .stay, .stay) else (.rejSt, g, .stay, .stay)
  | .accSt => (.accSt, g, .stay, .stay)
  | .rejSt => (.rejSt, g, .stay, .stay)

/-- Uniform deterministic `TapeATM` executing `evalRegJob` on `pairWord x (encodeRegJob J)`. -/
def pathSumTapeATM : TapeATM PState PSym where
  mode
    | .accSt => .acc
    | .rejSt => .rej
    | _ => .exist
  start := .initZero
  blank := blankPSym
  delta q a g := match q with
    | .accSt => []
    | .rejSt => []
    | _ => [pathSumStep q a g]

/-- `pathSumTapeATM` is strictly deterministic (universal mode with singleton transitions). -/
theorem pathSumTapeATM_isDet : pathSumTapeATM.IsDet := by
  refine ⟨fun q => by cases q <;> simp [pathSumTapeATM], fun q a g => ?_⟩
  cases q <;> simp [pathSumTapeATM]

/-! ### Forward Symbolic Simulation Combinators (`DetSim`) -/

/-- Joint deterministic simulation predicate: configuration `c` halts in finite time, stays within
work-space bound `B`, and accepts iff `ans = true`. -/
private def DetSim {Q Γ : Type} (M : TapeATM Q Γ) (inp : Word) (B : ℕ)
    (c : TCfg Q Γ) (ans : Bool) : Prop :=
  (∃ t, (M.toATM inp).HaltsIn t c) ∧
  (M.toATM inp).SpaceBound TCfg.size B c ∧
  ((M.toATM inp).Accepts c ↔ ans = true)
private theorem detSim_acc {Q Γ : Type} (M : TapeATM Q Γ) (inp : Word) (B : ℕ) (c : TCfg Q Γ)
    (hm : M.mode c.state = .acc) (hsz : c.size ≤ B) :
    DetSim M inp B c true := by
  refine ⟨⟨0, Or.inl hm⟩, ?_, ?_⟩
  · intro n d hr
    cases hr with
    | refl => exact hsz
    | step ha _ _ => simp [TapeATM.toATM, hm, Mode.IsActive] at ha
  · exact ⟨fun _ => rfl, fun _ => .acc hm⟩
private theorem detSim_rej {Q Γ : Type} (M : TapeATM Q Γ) (inp : Word) (B : ℕ) (c : TCfg Q Γ)
    (hm : M.mode c.state = .rej) (hsz : c.size ≤ B) :
    DetSim M inp B c false := by
  refine ⟨⟨0, Or.inr hm⟩, ?_, ?_⟩
  · intro n d hr
    cases hr with
    | refl => exact hsz
    | step ha _ _ => simp [TapeATM.toATM, hm, Mode.IsActive] at ha
  · refine ⟨fun hA => ?_, fun h => by cases h⟩
    cases hA with
    | acc h => simp [TapeATM.toATM, hm] at h
    | exist h _ _ => simp [TapeATM.toATM, hm] at h
    | univ h _ => simp [TapeATM.toATM, hm] at h
private theorem detSim_step {Q Γ : Type} {M : TapeATM Q Γ} {inp : Word} {B : ℕ}
    {c c' : TCfg Q Γ} {tr : Q × Γ × Dir × Dir} {ans : Bool}
    (hm : M.mode c.state = .exist)
    (hdelta : M.delta c.state inp[c.ihead]? (c.tape.getD c.whead M.blank) = [tr])
    (hc' : M.applyTr inp.length c tr = c')
    (hsz : c.size ≤ B)
    (hrest : DetSim M inp B c' ans) :
    DetSim M inp B c ans := by
  have hnext : (M.toATM inp).next c = [c'] := by
    simp only [TapeATM.toATM]
    rw [hdelta]
    simp [hc']
  rcases hrest with ⟨⟨t, ht⟩, hSB, hAcc⟩
  refine ⟨⟨t + 1, Or.inr (Or.inr fun d hd => ?_)⟩, ?_, ?_⟩
  · rw [hnext, List.mem_singleton] at hd; subst hd; exact ht
  · intro n d hr
    cases hr with
    | refl => exact hsz
    | @step _ d₁ _ n' _ hd hr' =>
        rw [hnext, List.mem_singleton] at hd; subst hd
        exact hSB n' d hr'
  · constructor
    · intro hA
      cases hA with
      | acc h => simp [TapeATM.toATM, hm] at h
      | univ h _ => simp [TapeATM.toATM, hm] at h
      | exist _ hd hA' =>
          rw [hnext, List.mem_singleton] at hd; subst hd
          exact hAcc.mp hA'
    · intro hans
      exact .exist hm (by rw [hnext]; exact List.mem_singleton_self _) (hAcc.mpr hans)

/-- Specialized one-step `DetSim` rule for any active state of `pathSumTapeATM`. -/
private theorem psim_step {inp : Word} {B : ℕ} {c : TCfg PState PSym} {ans : Bool}
    (hact : c.state ≠ .accSt ∧ c.state ≠ .rejSt)
    (hsz : c.size ≤ B)
    (hrest :
      let tr := pathSumStep c.state inp[c.ihead]? (c.tape.getD c.whead blankPSym)
      DetSim pathSumTapeATM inp B
        ⟨tr.1, min inp.length (tr.2.2.1.move c.ihead), tr.2.2.2.move c.whead,
          writeAt blankPSym c.tape c.whead tr.2.1⟩ ans) :
    DetSim pathSumTapeATM inp B c ans := by
  have hm : pathSumTapeATM.mode c.state = .exist := by
    rcases hact with ⟨h1, h2⟩
    cases hs : c.state <;> simp_all [pathSumTapeATM]
  have hd : pathSumTapeATM.delta c.state inp[c.ihead]? (c.tape.getD c.whead blankPSym) =
      [pathSumStep c.state inp[c.ihead]? (c.tape.getD c.whead blankPSym)] := by
    rcases hact with ⟨h1, h2⟩
    cases hs : c.state <;> simp_all [pathSumTapeATM]
  exact detSim_step (tr := pathSumStep c.state inp[c.ihead]? (c.tape.getD c.whead blankPSym))
    hm hd rfl hsz hrest

/-! ### Work-Tape Logical View (`cellAt`) & `writeAt` Lemmas -/
private def cellAt (l : List PSym) (j : ℕ) : PSym := l.getD j blankPSym
private theorem cellAt_writeAt (l : List PSym) (i : ℕ) (a : PSym) :
    cellAt (writeAt blankPSym l i a) = Function.update (cellAt l) i a := by
  funext j
  simp only [cellAt, writeAt, List.getD_eq_getElem?_getD, List.getElem?_set]
  by_cases hij : i = j
  · subst hij
    have hlt : i < l.length + (i + 1 - l.length) := by omega
    simp [hlt, Function.update_self]
  · have hji : j ≠ i := Ne.symm hij
    simp only [hij, ↓reduceIte, Function.update_of_ne hji, List.getElem?_append]
    by_cases hj : j < l.length
    · simp [hj, cellAt]
    · simp only [hj, ↓reduceIte]
      have hnil : cellAt l j = blankPSym := by
        simp [cellAt, List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hj)]
      rw [hnil]
      let rep := List.replicate (i + 1 - l.length) blankPSym
      cases hr : rep[j - l.length]? with
      | none => rfl
      | some v => simp [List.eq_of_mem_replicate (List.mem_of_getElem? hr)]
private theorem cellAt_writeAt_self (l : List PSym) (k : ℕ) :
    cellAt (writeAt blankPSym l k (cellAt l k)) = cellAt l := by
  rw [cellAt_writeAt]; funext j
  by_cases hj : j = k <;> [(subst hj; simp); simp [Function.update_of_ne hj]]
private theorem size_le_of_bounds {q : PState} {ih wh B : ℕ} {l : List PSym}
    (hl : l.length ≤ B) (hw : wh + 1 ≤ B) :
    (⟨q, ih, wh, l⟩ : TCfg PState PSym).size ≤ B := by
  simp only [TCfg.size]; omega
private theorem writeAt_len_le {l : List PSym} {wh B : ℕ} (a : PSym)
    (hl : l.length ≤ B) (hw : wh + 1 ≤ B) :
    (writeAt blankPSym l wh a).length ≤ B := by
  rw [writeAt_length]; omega

/-! ### Generic `rewindW` and `scanPair` Subroutines -/
private theorem rewindW_sim {inp : Word} {B : ℕ} (tgt : RewindTarget) (ih : ℕ)
    (hih : ih ≤ inp.length) :
    ∀ (wh : ℕ) (l : List PSym), l.length ≤ B → wh + 1 ≤ B →
      (∀ j, (cellAt l j).atZero = decide (j = 0)) →
      ∀ {ans : Bool}, (∀ l' : List PSym, l'.length ≤ B → cellAt l' = cellAt l →
          DetSim pathSumTapeATM inp B ⟨enterRewindTarget tgt, ih, 0, l'⟩ ans) →
        DetSim pathSumTapeATM inp B ⟨.rewindW tgt, ih, wh, l⟩ ans
  | 0, l, hl, hw, hz, ans, hcont => by
      refine psim_step (by simp) (size_le_of_bounds hl hw) ?_
      have hz0 : (l.getD 0 blankPSym).atZero = true := by simpa [cellAt] using hz 0
      simp only [pathSumStep, hz0, ↓reduceIte, Dir.move, Nat.min_eq_right hih]
      refine hcont _ (writeAt_len_le _ hl hw) ?_
      rw [cellAt_writeAt]
      funext j
      by_cases hj : j = 0
      · subst hj; simp [cellAt]
      · simp [Function.update_of_ne hj]
  | wh + 1, l, hl, hw, hz, ans, hcont => by
      refine psim_step (by simp) (size_le_of_bounds hl hw) ?_
      have hzn : (l.getD (wh + 1) blankPSym).atZero = false := by simpa [cellAt] using hz (wh + 1)
      simp only [pathSumStep, hzn, Bool.false_eq_true, ↓reduceIte, Dir.move,
        Nat.min_eq_right hih, Nat.add_sub_cancel]
      set l1 := writeAt blankPSym l (wh + 1) (l.getD (wh + 1) blankPSym)
      have hl1 : l1.length ≤ B := writeAt_len_le _ hl hw
      have hcell1 : cellAt l1 = cellAt l := cellAt_writeAt_self l (wh + 1)
      refine rewindW_sim tgt ih hih wh l1 hl1 (by omega) (fun j => by rw [hcell1]; exact hz j)
        fun l' hl' hc' => hcont l' hl' (hc'.trans hcell1)

/-- Helper reading consecutive bits from `inp = pre ++ seg ++ suf` at `ih = pre.length`. -/
private theorem getElem?_mid (pre seg suf : Word) {i : ℕ} (hi : i < seg.length) :
    let inp := pre ++ seg ++ suf
    inp[pre.length + i]? = some seg[i] := by
  intro inp
  have h1 : pre.length + i < (pre ++ seg).length := by simp; omega
  have h2 : pre.length + i < inp.length := by simp [inp]; omega
  rw [List.getElem?_eq_getElem h2]
  dsimp only [inp]
  rw [List.getElem_append_left h1, List.getElem_append_right (Nat.le_add_right _ _)]
  simp
private theorem scanPair_sim {B : ℕ} (cont : ScanCont) :
    ∀ (k : ℕ) (pre suf : Word) (wh : ℕ) (l : List PSym), l.length ≤ B → wh + k + 1 ≤ B →
      ∀ {ans : Bool}, (∀ l1 : List PSym, l1.length ≤ B → cellAt l1 = cellAt l →
          let tr := execScanCont cont (cellAt l (wh + k))
          DetSim pathSumTapeATM (pre ++ encProgNat k ++ suf) B
            ⟨tr.1, pre.length + (2 * k + 2), tr.2.2.2.move (wh + k), writeAt blankPSym l1 (wh + k) tr.2.1⟩ ans) →
        DetSim pathSumTapeATM (pre ++ encProgNat k ++ suf) B
          ⟨.scanPair0 cont, pre.length, wh, l⟩ ans
  | 0, pre, suf, wh, l, hl, hw, ans, hcont => by
      set inp := pre ++ encProgNat 0 ++ suf
      have hlen : pre.length + 2 ≤ inp.length := by simp [inp, encProgNat]
      have hb0 : inp[pre.length]? = some true := by
        have h := getElem?_mid pre [true, false] suf (i := 0) (by decide)
        simp only [inp, encProgNat]; exact h
      have hb1 : inp[pre.length + 1]? = some false := by
        have h := getElem?_mid pre [true, false] suf (i := 1) (by decide)
        simp only [inp, encProgNat]; exact h
      refine psim_step (by simp) (size_le_of_bounds hl (by omega)) ?_
      dsimp only
      simp only [pathSumStep, hb0, Dir.move, Nat.min_eq_right (by omega : pre.length + 1 ≤ inp.length)]
      set l1 := writeAt blankPSym l wh (l.getD wh blankPSym)
      have hl1 : l1.length ≤ B := writeAt_len_le _ hl (by omega)
      have hc1 : cellAt l1 = cellAt l := cellAt_writeAt_self l (wh)
      refine psim_step (by simp) (size_le_of_bounds hl1 (by omega)) ?_
      dsimp only
      have hg1 : l1.getD wh blankPSym = cellAt l wh := by change cellAt l1 wh = cellAt l wh; rw [hc1]
      rw [hb1, hg1]
      dsimp only [pathSumStep]
      have hi2 : min inp.length ((execScanCont cont (cellAt l wh)).2.2.1.move (pre.length + 1)) =
          pre.length + 2 := by
        cases cont <;> simp [execScanCont, Dir.move, Nat.min_eq_right hlen]
      rw [hi2]
      simpa [inp] using hcont l1 hl1 hc1
  | k + 1, pre, suf, wh, l, hl, hw, ans, hcont => by
      set inp := pre ++ encProgNat (k + 1) ++ suf
      have hinp_eq : inp = pre ++ ([true, true] ++ encProgNat k) ++ suf := by
        simp [inp, encProgNat, List.append_assoc]
      have hlen : pre.length + 2 ≤ inp.length := by simp [inp, encProgNat]
      have hb0 : inp[pre.length]? = some true := by
        rw [hinp_eq]
        exact getElem?_mid pre ([true, true] ++ encProgNat k) suf (i := 0) (by simp)
      have hb1 : inp[pre.length + 1]? = some true := by
        rw [hinp_eq]
        exact getElem?_mid pre ([true, true] ++ encProgNat k) suf (i := 1) (by simp)
      refine psim_step (by simp) (size_le_of_bounds hl (by omega)) ?_
      dsimp only
      simp only [pathSumStep, hb0, Dir.move, Nat.min_eq_right (by omega : pre.length + 1 ≤ inp.length)]
      set l1 := writeAt blankPSym l wh (l.getD wh blankPSym)
      have hl1 : l1.length ≤ B := writeAt_len_le _ hl (by omega)
      have hc1 : cellAt l1 = cellAt l := cellAt_writeAt_self l (wh)
      refine psim_step (by simp) (size_le_of_bounds hl1 (by omega)) ?_
      dsimp only
      simp only [pathSumStep, hb1, Dir.move, Nat.min_eq_right (by omega : pre.length + 1 + 1 ≤ inp.length)]
      set l2 := writeAt blankPSym l1 wh (l1.getD wh blankPSym)
      have hl2 : l2.length ≤ B := writeAt_len_le _ hl1 (by omega)
      have hc2 : cellAt l2 = cellAt l := (cellAt_writeAt_self l1 (wh)).trans hc1
      have hinp2 : inp = (pre ++ [true, true]) ++ encProgNat k ++ suf := by
        simp [inp, encProgNat, List.append_assoc]
      have hpre2 : (pre ++ [true, true]).length = pre.length + 1 + 1 := by simp
      rw [hinp2, ← hpre2]
      refine scanPair_sim cont k (pre ++ [true, true]) suf (wh + 1) l2 hl2 (by omega)
        fun l3 hl3 hc3 => ?_
      rw [hc2] at hc3 ⊢
      have hpos : (pre ++ [true, true]).length + (2 * k + 2) = pre.length + (2 * (k + 1) + 2) := by simp; omega
      have hwh : wh + 1 + k = wh + (k + 1) := by omega
      rw [hpos, hwh, ← hinp2]
      exact hcont l3 hl3 hc3

/-! ### Global Work-Tape Invariant, Instruction Execution, Arithmetic, & Master Compiler -/

/-- Exact logical state of all 8 tracks of `pathSumTapeATM`'s work tape during the main loop. -/
private def WorkTapeInv (J : RegJob) (x : Word) (coinVal accVal : ℕ) (regFn : ℕ → Bool)
    (l : List PSym) : Prop :=
  l.length ≤ J.spaceBound x.length ∧
  ∀ j : ℕ, (cellAt l j).atZero = decide (j = 0) ∧
    (cellAt l j).xBit = x.getD j false ∧
    (cellAt l j).inCoin = decide (j < J.numCoins) ∧
    (cellAt l j).coin = (decide (j < J.numCoins) && coinVal.testBit j) ∧
    (cellAt l j).inAcc = decide (j < J.accWidth) ∧
    (cellAt l j).acc = (decide (j < J.accWidth) && accVal.testBit j) ∧
    (cellAt l j).inReg = decide (j < J.regWidth) ∧
    (cellAt l j).reg = regFn j
private theorem workTapeInv_congr {J : RegJob} {x : Word} {cv av : ℕ} {rf : ℕ → Bool}
    {l₁ l₂ : List PSym} (h : WorkTapeInv J x cv av rf l₁) (hlen : l₂.length ≤ J.spaceBound x.length)
    (hcell : cellAt l₂ = cellAt l₁) : WorkTapeInv J x cv av rf l₂ :=
  ⟨hlen, fun j => by rw [hcell]; exact h.2 j⟩
private theorem workTapeInv_writeReg {J : RegJob} {x : Word} {cv av : ℕ} {rf : ℕ → Bool}
    {l : List PSym} (h : WorkTapeInv J x cv av rf l) {k : ℕ} (hk : k + 1 ≤ J.spaceBound x.length)
    (b : Bool) :
    WorkTapeInv J x cv av (Function.update rf k b)
      (writeAt blankPSym l k { cellAt l k with reg := b }) := by
  refine ⟨writeAt_len_le _ h.1 hk, fun j => ?_⟩
  rw [cellAt_writeAt]
  by_cases hj : j = k
  · subst hj
    simp only [Function.update_self]
    have h0 := h.2 j
    exact ⟨h0.1, h0.2.1, h0.2.2.1, h0.2.2.2.1, h0.2.2.2.2.1, h0.2.2.2.2.2.1, h0.2.2.2.2.2.2.1, trivial⟩
  · simp only [Function.update_of_ne hj]
    exact h.2 j
private theorem fetchOpcode_sim {B : ℕ} (b₂ b₁ b₀ : Bool) (pre suf : Word) (l : List PSym)
    (hl : l.length ≤ B) (hB : 1 ≤ B) {ans : Bool}
    (hcont : ∀ l' : List PSym, l'.length ≤ B → cellAt l' = cellAt l →
      DetSim pathSumTapeATM (pre ++ [true, b₂, true, b₁, true, b₀] ++ suf) B
        ⟨dispatchOpcode b₂ b₁ b₀, pre.length + 6, 0, l'⟩ ans) :
    DetSim pathSumTapeATM (pre ++ [true, b₂, true, b₁, true, b₀] ++ suf) B
      ⟨.fetch0, pre.length, 0, l⟩ ans := by
  set seg : Word := [true, b₂, true, b₁, true, b₀]
  set inp : Word := pre ++ seg ++ suf
  have hlen : pre.length + 6 ≤ inp.length := by simp [inp, seg]
  have hget : ∀ i (hi : i < 6), inp[pre.length + i]? = some (seg[i]'(by simpa [seg] using hi)) :=
    fun i hi => getElem?_mid pre seg suf (i := i) (by simpa [seg] using hi)
  have hstep_noop : ∀ (l0 : List PSym), l0.length ≤ B →
      let l1 := writeAt blankPSym l0 0 (l0.getD 0 blankPSym)
      l1.length ≤ B ∧ cellAt l1 = cellAt l0 := fun l0 hl0 => by
    refine ⟨writeAt_len_le _ hl0 hB, ?_⟩
    rw [cellAt_writeAt]; funext j
    by_cases hj : j = 0 <;> [ (subst hj; simp [cellAt]); simp [Function.update_of_ne hj] ]
  refine psim_step (by simp) (size_le_of_bounds hl hB) ?_
  dsimp only
  have h0 : inp[pre.length]? = some true := by simpa [seg] using hget 0 (by omega)
  simp only [pathSumStep, h0, Dir.move, Nat.min_eq_right (by omega : pre.length + 1 ≤ inp.length)]
  obtain ⟨hl1, hc1⟩ := hstep_noop l hl
  set l1 := writeAt blankPSym l 0 (l.getD 0 blankPSym)
  refine psim_step (by simp) (size_le_of_bounds hl1 hB) ?_
  dsimp only
  have h1 : inp[pre.length + 1]? = some b₂ := by simpa [seg] using hget 1 (by omega)
  simp only [pathSumStep, h1, Dir.move, Nat.min_eq_right (by omega : pre.length + 1 + 1 ≤ inp.length)]
  obtain ⟨hl2, hc2⟩ := hstep_noop l1 hl1
  set l2 := writeAt blankPSym l1 0 (l1.getD 0 blankPSym)
  refine psim_step (by simp) (size_le_of_bounds hl2 hB) ?_
  dsimp only
  have h2 : inp[pre.length + 1 + 1]? = some true := by simpa [seg, Nat.add_assoc] using hget 2 (by omega)
  simp only [pathSumStep, h2, Dir.move, Nat.min_eq_right (by omega : pre.length + 1 + 1 + 1 ≤ inp.length)]
  obtain ⟨hl3, hc3⟩ := hstep_noop l2 hl2
  set l3 := writeAt blankPSym l2 0 (l2.getD 0 blankPSym)
  refine psim_step (by simp) (size_le_of_bounds hl3 hB) ?_
  dsimp only
  have h3 : inp[pre.length + 1 + 1 + 1]? = some b₁ := by simpa [seg, Nat.add_assoc] using hget 3 (by omega)
  simp only [pathSumStep, h3, Dir.move, Nat.min_eq_right (by omega : pre.length + 1 + 1 + 1 + 1 ≤ inp.length)]
  obtain ⟨hl4, hc4⟩ := hstep_noop l3 hl3
  set l4 := writeAt blankPSym l3 0 (l3.getD 0 blankPSym)
  refine psim_step (by simp) (size_le_of_bounds hl4 hB) ?_
  dsimp only
  have h4 : inp[pre.length + 1 + 1 + 1 + 1]? = some true := by simpa [seg, Nat.add_assoc] using hget 4 (by omega)
  simp only [pathSumStep, h4, Dir.move, Nat.min_eq_right (by omega : pre.length + 1 + 1 + 1 + 1 + 1 ≤ inp.length)]
  obtain ⟨hl5, hc5⟩ := hstep_noop l4 hl4
  set l5 := writeAt blankPSym l4 0 (l4.getD 0 blankPSym)
  refine psim_step (by simp) (size_le_of_bounds hl5 hB) ?_
  dsimp only
  have h5 : inp[pre.length + 1 + 1 + 1 + 1 + 1]? = some b₀ := by simpa [seg, Nat.add_assoc] using hget 5 (by omega)
  simp only [pathSumStep, h5, Dir.move,
    Nat.min_eq_right (by omega : pre.length + 1 + 1 + 1 + 1 + 1 + 1 ≤ inp.length)]
  obtain ⟨hl6, hc6⟩ := hstep_noop l5 hl5
  set l6 := writeAt blankPSym l5 0 (l5.getD 0 blankPSym)
  have hpos : pre.length + 1 + 1 + 1 + 1 + 1 + 1 = pre.length + 6 := by omega
  rw [hpos]
  exact hcont l6 hl6 (hc6.trans (hc5.trans (hc4.trans (hc3.trans (hc2.trans hc1)))))
private theorem scanReadRewind {J : RegJob} {x : Word} {cv av : ℕ} {rf : ℕ → Bool}
    (cont : ScanCont) (tgt : RewindTarget) (k : ℕ) (hk : k + 1 ≤ J.spaceBound x.length)
    (p s : Word) (l : List PSym) (hinv : WorkTapeInv J x cv av rf l)
    (hspec : execScanCont cont (cellAt l k) = (.rewindW tgt, cellAt l k, .right, .stay)) {ans : Bool}
    (hcont : ∀ l' : List PSym, WorkTapeInv J x cv av rf l' →
      DetSim pathSumTapeATM (p ++ encProgNat k ++ s) (J.spaceBound x.length)
        ⟨enterRewindTarget tgt, (p ++ encProgNat k).length, 0, l'⟩ ans) :
    DetSim pathSumTapeATM (p ++ encProgNat k ++ s) (J.spaceBound x.length)
      ⟨.scanPair0 cont, p.length, 0, l⟩ ans := by
  refine scanPair_sim cont k p s 0 l hinv.1 (by omega) fun l2 hl2 hc2 => ?_
  have hinv2 := workTapeInv_congr hinv hl2 hc2
  simp only [Nat.zero_add, hspec, Dir.move]; rw [← hc2]
  have hinv2' := workTapeInv_congr hinv2 (writeAt_len_le _ hinv2.1 hk) (cellAt_writeAt_self l2 k)
  have hih : p.length + (2 * k + 2) ≤ (p ++ encProgNat k ++ s).length := by simp
  refine rewindW_sim tgt _ hih k _ hinv2'.1 hk (fun j => (hinv2'.2 j).1) fun l3 hl3 hc3 => ?_
  have hpos : p.length + (2 * k + 2) = (p ++ encProgNat k).length := by simp
  rw [hpos]; exact hcont l3 (workTapeInv_congr hinv2' hl3 hc3)
private theorem scanWriteFetch {J : RegJob} {x : Word} {cv av : ℕ} {rf : ℕ → Bool}
    (cont : ScanCont) (k : ℕ) (hk : k + 1 ≤ J.spaceBound x.length) (b : Bool)
    (p s : Word) (l : List PSym) (hinv : WorkTapeInv J x cv av rf l)
    (hspec : execScanCont cont (cellAt l k) = (.rewindW .toFetch0, { cellAt l k with reg := b }, .right, .stay))
    {ans : Bool}
    (hcont : ∀ l' : List PSym, WorkTapeInv J x cv av (Function.update rf k b) l' →
      DetSim pathSumTapeATM (p ++ encProgNat k ++ s) (J.spaceBound x.length)
        ⟨.fetch0, (p ++ encProgNat k).length, 0, l'⟩ ans) :
    DetSim pathSumTapeATM (p ++ encProgNat k ++ s) (J.spaceBound x.length)
      ⟨.scanPair0 cont, p.length, 0, l⟩ ans := by
  refine scanPair_sim cont k p s 0 l hinv.1 (by omega) fun l2 hl2 hc2 => ?_
  have hinv2 := workTapeInv_congr hinv hl2 hc2
  simp only [Nat.zero_add, hspec, Dir.move]; rw [← hc2]
  have hinv3 := workTapeInv_writeReg hinv2 hk b
  have hih : p.length + (2 * k + 2) ≤ (p ++ encProgNat k ++ s).length := by simp
  refine rewindW_sim .toFetch0 _ hih k _ hinv3.1 hk (fun j => (hinv3.2 j).1) fun l3 hl3 hc3 => ?_
  have hpos : p.length + (2 * k + 2) = (p ++ encProgNat k).length := by simp
  rw [hpos]; exact hcont l3 (workTapeInv_congr hinv3 hl3 hc3)
private theorem execOp_sim {J : RegJob} {x : Word} {cv av : ℕ} {rf : ℕ → Bool}
    (op : RegOp) (hop : op.WellScoped x.length J.numCoins J.regWidth)
    (pre suf : Word) (l : List PSym) (hinv : WorkTapeInv J x cv av rf l) {ans : Bool}
    (hcont : ∀ l' : List PSym, WorkTapeInv J x cv av
        (evalRegOp (fun i => x.getD i false) (fun i => cv.testBit i) op rf) l' →
      DetSim pathSumTapeATM (pre ++ encodeRegOp op ++ suf) (J.spaceBound x.length)
        ⟨.fetch0, pre.length + (encodeRegOp op).length, 0, l'⟩ ans) :
    DetSim pathSumTapeATM (pre ++ encodeRegOp op ++ suf) (J.spaceBound x.length)
      ⟨.fetch0, pre.length, 0, l⟩ ans := by
  have hB1 : 1 ≤ J.spaceBound x.length := by unfold RegJob.spaceBound; omega
  cases op with
  | setZero t =>
      simp only [RegOp.WellScoped] at hop
      have htB : t + 1 ≤ J.spaceBound x.length := by unfold RegJob.spaceBound; omega
      have h1 : pre ++ encodeRegOp (.setZero t) ++ suf =
          pre ++ [true, false, true, false, true, false] ++ (encProgNat t ++ suf) := by
        simp [encodeRegOp, List.append_assoc]
      rw [h1]; refine fetchOpcode_sim false false false pre _ l hinv.1 hB1 fun l1 hl1 hc1 => ?_
      set p1 := pre ++ [true, false, true, false, true, false]
      have h2 : pre ++ [true, false, true, false, true, false] ++ (encProgNat t ++ suf) =
          p1 ++ encProgNat t ++ suf := by simp [p1, List.append_assoc]
      rw [h2, ← (by simp [p1] : p1.length = pre.length + 6)]
      refine scanWriteFetch .doSetZero t htB false p1 suf l1 (workTapeInv_congr hinv hl1 hc1) rfl
        fun l2 hinv2 => ?_
      have hp : (p1 ++ encProgNat t).length = pre.length + (encodeRegOp (.setZero t)).length := by
        simp [p1, encodeRegOp]
      rw [hp, ← h2, ← h1]; exact hcont l2 hinv2
  | flip t =>
      simp only [RegOp.WellScoped] at hop
      have htB : t + 1 ≤ J.spaceBound x.length := by unfold RegJob.spaceBound; omega
      have h1 : pre ++ encodeRegOp (.flip t) ++ suf =
          pre ++ [true, false, true, false, true, true] ++ (encProgNat t ++ suf) := by
        simp [encodeRegOp, List.append_assoc]
      rw [h1]; refine fetchOpcode_sim false false true pre _ l hinv.1 hB1 fun l1 hl1 hc1 => ?_
      have hinv1 := workTapeInv_congr hinv hl1 hc1
      set p1 := pre ++ [true, false, true, false, true, true]
      have h2 : pre ++ [true, false, true, false, true, true] ++ (encProgNat t ++ suf) =
          p1 ++ encProgNat t ++ suf := by simp [p1, List.append_assoc]
      rw [h2, ← (by simp [p1] : p1.length = pre.length + 6)]
      refine scanWriteFetch .doFlip t htB (!rf t) p1 suf l1 hinv1
        (by simp [execScanCont, (hinv1.2 t).2.2.2.2.2.2.2]) fun l2 hinv2 => ?_
      have hp : (p1 ++ encProgNat t).length = pre.length + (encodeRegOp (.flip t)).length := by
        simp [p1, encodeRegOp]
      rw [hp, ← h2, ← h1]; exact hcont l2 hinv2
  | loadInput src dst =>
      rcases hop with ⟨hsrc, hdst⟩
      have hsB : src + 1 ≤ J.spaceBound x.length := by unfold RegJob.spaceBound; omega
      have hdB : dst + 1 ≤ J.spaceBound x.length := by unfold RegJob.spaceBound; omega
      have h1 : pre ++ encodeRegOp (.loadInput src dst) ++ suf =
          pre ++ [true, false, true, true, true, false] ++ (encProgNat src ++ encProgNat dst ++ suf) := by
        simp [encodeRegOp, List.append_assoc]
      rw [h1]; refine fetchOpcode_sim false true false pre _ l hinv.1 hB1 fun l1 hl1 hc1 => ?_
      have hinv1 := workTapeInv_congr hinv hl1 hc1
      set p1 := pre ++ [true, false, true, true, true, false]
      have h2 : pre ++ [true, false, true, true, true, false] ++ (encProgNat src ++ encProgNat dst ++ suf) =
          p1 ++ encProgNat src ++ (encProgNat dst ++ suf) := by simp [p1, List.append_assoc]
      rw [h2, ← (by simp [p1] : p1.length = pre.length + 6)]
      refine scanReadRewind .readInput1 (.toWriteReg (x.getD src false)) src hsB p1 _ l1 hinv1
        (by simp [execScanCont, (hinv1.2 src).2.1]) fun l2 hinv2 => ?_
      set p2 := p1 ++ encProgNat src
      have h3 : p1 ++ encProgNat src ++ (encProgNat dst ++ suf) = p2 ++ encProgNat dst ++ suf := by
        simp [p2, List.append_assoc]
      simp only [enterRewindTarget]; rw [h3]
      refine scanWriteFetch (.writeReg (x.getD src false)) dst hdB (x.getD src false) p2 suf l2 hinv2 rfl
        fun l3 hinv3 => ?_
      have hp : (p2 ++ encProgNat dst).length = pre.length + (encodeRegOp (.loadInput src dst)).length := by
        simp [p2, p1, encodeRegOp]
      rw [hp, ← h3, ← h2, ← h1]; exact hcont l3 hinv3
  | loadCoin cIdx dst =>
      rcases hop with ⟨hcIdx, hdst⟩
      have hcB : cIdx + 1 ≤ J.spaceBound x.length := by unfold RegJob.spaceBound; omega
      have hdB : dst + 1 ≤ J.spaceBound x.length := by unfold RegJob.spaceBound; omega
      have h1 : pre ++ encodeRegOp (.loadCoin cIdx dst) ++ suf =
          pre ++ [true, false, true, true, true, true] ++ (encProgNat cIdx ++ encProgNat dst ++ suf) := by
        simp [encodeRegOp, List.append_assoc]
      rw [h1]; refine fetchOpcode_sim false true true pre _ l hinv.1 hB1 fun l1 hl1 hc1 => ?_
      have hinv1 := workTapeInv_congr hinv hl1 hc1
      set p1 := pre ++ [true, false, true, true, true, true]
      have h2 : pre ++ [true, false, true, true, true, true] ++ (encProgNat cIdx ++ encProgNat dst ++ suf) =
          p1 ++ encProgNat cIdx ++ (encProgNat dst ++ suf) := by simp [p1, List.append_assoc]
      rw [h2, ← (by simp [p1] : p1.length = pre.length + 6)]
      have hcbit : (cellAt l1 cIdx).coin = cv.testBit cIdx := by
        have h := (hinv1.2 cIdx).2.2.2.1; simp [hcIdx] at h; exact h
      refine scanReadRewind .readCoin1 (.toWriteReg (cv.testBit cIdx)) cIdx hcB p1 _ l1 hinv1
        (by simp [execScanCont, hcbit]) fun l2 hinv2 => ?_
      set p2 := p1 ++ encProgNat cIdx
      have h3 : p1 ++ encProgNat cIdx ++ (encProgNat dst ++ suf) = p2 ++ encProgNat dst ++ suf := by
        simp [p2, List.append_assoc]
      simp only [enterRewindTarget]; rw [h3]
      refine scanWriteFetch (.writeReg (cv.testBit cIdx)) dst hdB (cv.testBit cIdx) p2 suf l2 hinv2 rfl
        fun l3 hinv3 => ?_
      have hp : (p2 ++ encProgNat dst).length = pre.length + (encodeRegOp (.loadCoin cIdx dst)).length := by
        simp [p2, p1, encodeRegOp]
      rw [hp, ← h3, ← h2, ← h1]; exact hcont l3 hinv3
  | cnot c t =>
      rcases hop with ⟨hc, ht⟩
      have hcB : c + 1 ≤ J.spaceBound x.length := by unfold RegJob.spaceBound; omega
      have htB : t + 1 ≤ J.spaceBound x.length := by unfold RegJob.spaceBound; omega
      have h1 : pre ++ encodeRegOp (.cnot c t) ++ suf =
          pre ++ [true, true, true, false, true, false] ++ (encProgNat c ++ encProgNat t ++ suf) := by
        simp [encodeRegOp, List.append_assoc]
      rw [h1]; refine fetchOpcode_sim true false false pre _ l hinv.1 hB1 fun l1 hl1 hc1 => ?_
      have hinv1 := workTapeInv_congr hinv hl1 hc1
      set p1 := pre ++ [true, true, true, false, true, false]
      have h2 : pre ++ [true, true, true, false, true, false] ++ (encProgNat c ++ encProgNat t ++ suf) =
          p1 ++ encProgNat c ++ (encProgNat t ++ suf) := by simp [p1, List.append_assoc]
      rw [h2, ← (by simp [p1] : p1.length = pre.length + 6)]
      refine scanReadRewind .readCnot1 (.toXorReg (rf c)) c hcB p1 _ l1 hinv1
        (by simp [execScanCont, (hinv1.2 c).2.2.2.2.2.2.2]) fun l2 hinv2 => ?_
      set p2 := p1 ++ encProgNat c
      have h3 : p1 ++ encProgNat c ++ (encProgNat t ++ suf) = p2 ++ encProgNat t ++ suf := by
        simp [p2, List.append_assoc]
      simp only [enterRewindTarget]; rw [h3]
      refine scanWriteFetch (.xorReg (rf c)) t htB (rf t ^^ rf c) p2 suf l2 hinv2
        (by simp [execScanCont, (hinv2.2 t).2.2.2.2.2.2.2]) fun l3 hinv3 => ?_
      have hp : (p2 ++ encProgNat t).length = pre.length + (encodeRegOp (.cnot c t)).length := by
        simp [p2, p1, encodeRegOp]
      rw [hp, ← h3, ← h2, ← h1]; exact hcont l3 hinv3
  | ccx c₁ c₂ t =>
      rcases hop with ⟨hc1, hc2, ht⟩
      have hc1B : c₁ + 1 ≤ J.spaceBound x.length := by unfold RegJob.spaceBound; omega
      have hc2B : c₂ + 1 ≤ J.spaceBound x.length := by unfold RegJob.spaceBound; omega
      have htB : t + 1 ≤ J.spaceBound x.length := by unfold RegJob.spaceBound; omega
      have h1 : pre ++ encodeRegOp (.ccx c₁ c₂ t) ++ suf = pre ++ [true, true, true, false, true, true] ++
            (encProgNat c₁ ++ encProgNat c₂ ++ encProgNat t ++ suf) := by
        simp [encodeRegOp, List.append_assoc]
      rw [h1]; refine fetchOpcode_sim true false true pre _ l hinv.1 hB1 fun l1 hl1 hca => ?_
      have hinv1 := workTapeInv_congr hinv hl1 hca
      set p1 := pre ++ [true, true, true, false, true, true]
      have h2 : pre ++ [true, true, true, false, true, true] ++
            (encProgNat c₁ ++ encProgNat c₂ ++ encProgNat t ++ suf) =
          p1 ++ encProgNat c₁ ++ (encProgNat c₂ ++ encProgNat t ++ suf) := by simp [p1, List.append_assoc]
      rw [h2, ← (by simp [p1] : p1.length = pre.length + 6)]
      refine scanReadRewind .readCcx1 (.toCcx2 (rf c₁)) c₁ hc1B p1 _ l1 hinv1
        (by simp [execScanCont, (hinv1.2 c₁).2.2.2.2.2.2.2]) fun l2 hinv2 => ?_
      set p2 := p1 ++ encProgNat c₁
      have h3 : p1 ++ encProgNat c₁ ++ (encProgNat c₂ ++ encProgNat t ++ suf) =
          p2 ++ encProgNat c₂ ++ (encProgNat t ++ suf) := by simp [p2, List.append_assoc]
      simp only [enterRewindTarget]; rw [h3]
      refine scanReadRewind (.readCcx2 (rf c₁)) (.toXorReg (rf c₁ && rf c₂)) c₂ hc2B p2 _ l2 hinv2
        (by simp [execScanCont, (hinv2.2 c₂).2.2.2.2.2.2.2]) fun l3 hinv3 => ?_
      set p3 := p2 ++ encProgNat c₂
      have h4 : p2 ++ encProgNat c₂ ++ (encProgNat t ++ suf) = p3 ++ encProgNat t ++ suf := by
        simp [p3, List.append_assoc]
      simp only [enterRewindTarget]; rw [h4]
      refine scanWriteFetch (.xorReg (rf c₁ && rf c₂)) t htB (rf t ^^ (rf c₁ && rf c₂)) p3 suf l3 hinv3
        (by simp [execScanCont, (hinv3.2 t).2.2.2.2.2.2.2]) fun l4 hinv4 => ?_
      have hp : (p3 ++ encProgNat t).length = pre.length + (encodeRegOp (.ccx c₁ c₂ t)).length := by
        simp [p3, p2, p1, encodeRegOp]
      rw [hp, ← h4, ← h3, ← h2, ← h1]; exact hcont l4 hinv4
private theorem execProg_sim {J : RegJob} {x : Word} {cv av : ℕ} :
    ∀ (prog : List RegOp), (∀ op ∈ prog, op.WellScoped x.length J.numCoins J.regWidth) →
      ∀ (pre suf : Word) (rf : ℕ → Bool) (l : List PSym), WorkTapeInv J x cv av rf l →
        ∀ {ans : Bool}, (∀ l' : List PSym,
            WorkTapeInv J x cv av
              (evalRegProg (fun i => x.getD i false) (fun i => cv.testBit i) prog rf) l' →
            DetSim pathSumTapeATM (pre ++ encodeProg prog ++ suf) (J.spaceBound x.length)
              ⟨.fetch0, pre.length + (encodeProg prog).length, 0, l'⟩ ans) →
          DetSim pathSumTapeATM (pre ++ encodeProg prog ++ suf) (J.spaceBound x.length)
            ⟨.fetch0, pre.length, 0, l⟩ ans
  | [], _, pre, suf, rf, l, hinv, _, hcont => by
      simpa [encodeProg] using hcont l hinv
  | op :: rest, hall, pre, suf, rf, l, hinv, _, hcont => by
      have hop := hall op List.mem_cons_self
      have hrest : ∀ u ∈ rest, u.WellScoped x.length J.numCoins J.regWidth :=
        fun u hu => hall u (List.mem_cons_of_mem op hu)
      have heq : pre ++ encodeProg (op :: rest) ++ suf = pre ++ encodeRegOp op ++ (encodeProg rest ++ suf) := by
        simp [encodeProg, List.append_assoc]
      rw [heq]
      refine execOp_sim op hop pre (encodeProg rest ++ suf) l hinv fun l1 hinv1 => ?_
      set p1 := pre ++ encodeRegOp op
      have heq2 : pre ++ encodeRegOp op ++ (encodeProg rest ++ suf) =
          p1 ++ encodeProg rest ++ suf := by simp [p1, List.append_assoc]
      have hp1 : p1.length = pre.length + (encodeRegOp op).length := by simp [p1]
      rw [heq2, ← hp1]
      refine execProg_sim rest hrest p1 suf _ l1 hinv1 fun l2 hinv2 => ?_
      have hpos : p1.length + (encodeProg rest).length = pre.length + (encodeProg (op :: rest)).length := by
        simp [p1, encodeProg, Nat.add_assoc]
      rw [hpos, ← heq2, ← heq]
      exact hcont l2 hinv2

/-! ### Binary Ripple-Carry Lemmas (`incAcc_sim`, `incCoin_sim`) -/
private theorem add_two_pow_testBit_of_false {v k : ℕ} (hk : v.testBit k = false) (j : ℕ) :
    (v + 2 ^ k).testBit j = if j = k then true else v.testBit j := by
  have hlo : v % 2 ^ k < 2 ^ k := Nat.mod_lt v (Nat.pow_pos (by norm_num))
  have hdiv_even : (v / 2 ^ k) % 2 = 0 := by
    rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_false_iff_not] at hk
    omega
  have hv : v = v % 2 ^ k + 2 ^ (k + 1) * (v / 2 ^ (k + 1)) := by
    have h1 := Nat.mod_add_div v (2 ^ k)
    have h2 := Nat.mod_add_div (v / 2 ^ k) 2
    rw [hdiv_even, zero_add] at h2
    have h3 : v / 2 ^ k / 2 = v / 2 ^ (k + 1) := by rw [Nat.div_div_eq_div_mul, ← Nat.pow_succ]
    rw [h3] at h2
    calc v = v % 2 ^ k + 2 ^ k * (v / 2 ^ k) := h1.symm
      _ = v % 2 ^ k + 2 ^ k * (2 * (v / 2 ^ (k + 1))) := by rw [← h2]
      _ = v % 2 ^ k + 2 ^ (k + 1) * (v / 2 ^ (k + 1)) := by rw [Nat.pow_succ]; ring
  have hsum : v + 2 ^ k = (v % 2 ^ k + 2 ^ k) + 2 ^ (k + 1) * (v / 2 ^ (k + 1)) := by omega
  have hsplit : ∀ (a b n : ℕ), a < 2 ^ n →
      (a + 2 ^ n * b).testBit j = if j < n then a.testBit j else b.testBit (j - n) := by
    intro a b n ha
    induction j generalizing a n with
    | zero =>
        cases n with
        | zero => simp at ha; subst ha; simp
        | succ n =>
            simp only [Nat.testBit_zero, Nat.zero_lt_succ, ↓reduceIte, Nat.pow_succ']
            rw [show a + 2 * 2 ^ n * b = a + 2 * (2 ^ n * b) by ring, Nat.add_mul_mod_self_left]
    | succ j ih =>
        cases n with
        | zero => simp at ha; subst ha; simp
        | succ n =>
            have ha' : a / 2 < 2 ^ n := by rw [Nat.pow_succ'] at ha; omega
            have hdiv : (a + 2 ^ (n + 1) * b) / 2 = a / 2 + 2 ^ n * b := by
              rw [Nat.pow_succ', show a + 2 * 2 ^ n * b = a + 2 * (2 ^ n * b) by ring,
                Nat.add_mul_div_left _ _ (by omega)]
            rw [Nat.testBit_succ, hdiv, ih (a / 2) n ha', Nat.testBit_succ]
            by_cases hjn : j < n
            · simp [hjn, show j + 1 < n + 1 by omega]
            · simp [hjn, show ¬ j + 1 < n + 1 by omega, Nat.succ_sub_succ]
  have hlt1 : v % 2 ^ k + 2 ^ k < 2 ^ (k + 1) := by rw [Nat.pow_succ']; omega
  have hlt0 : v % 2 ^ k < 2 ^ (k + 1) := by rw [Nat.pow_succ']; omega
  rw [hsum, hsplit _ _ (k + 1) hlt1]
  conv_rhs => rw [hv, hsplit _ _ (k + 1) hlt0]
  by_cases hj : j < k + 1
  · simp only [hj, ↓reduceIte]
    have hsplit_k : (v % 2 ^ k + 2 ^ k).testBit j =
        if j < k then (v % 2 ^ k).testBit j else (1 : ℕ).testBit (j - k) := by
      have := hsplit (v % 2 ^ k) 1 k hlo
      simpa using this
    rw [hsplit_k]
    by_cases hjk : j < k
    · simp only [hjk, ↓reduceIte, show j ≠ k by omega]
    · have heq : j = k := by omega
      subst heq
      simp
  · simp only [hj, ↓reduceIte, show j ≠ k by omega]
private theorem sub_two_pow_of_testBit_true {v k : ℕ} (hk : v.testBit k = true) :
    2 ^ k ≤ v ∧ ∀ j : ℕ, (v - 2 ^ k).testBit j = if j = k then false else v.testBit j := by
  have hge : 2 ^ k ≤ v := by
    by_contra hlt
    have hlt' : v < 2 ^ k := Nat.lt_of_not_ge hlt
    rw [Nat.testBit_lt_two_pow hlt'] at hk
    cases hk
  refine ⟨hge, fun j => ?_⟩
  have hsub_false : (v - 2 ^ k).testBit k = false := by
    rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_false_iff_not]
    rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq] at hk
    have hdiv : (v - 2 ^ k) / 2 ^ k = v / 2 ^ k - 1 := by
      have hpos : 0 < 2 ^ k := Nat.pow_pos (by norm_num)
      have hadd := Nat.add_div_right (v - 2 ^ k) hpos
      rw [Nat.sub_add_cancel hge] at hadd
      rw [hadd, Nat.add_sub_cancel]
    have hge1 : 1 ≤ v / 2 ^ k := by
      rw [Nat.le_div_iff_mul_le (Nat.pow_pos (by norm_num)), one_mul]
      exact hge
    rw [hdiv]
    generalize v / 2 ^ k = q at hk hge1 ⊢
    omega
  have hadd := add_two_pow_testBit_of_false hsub_false j
  rw [Nat.sub_add_cancel hge] at hadd
  by_cases hjk : j = k
  · subst hjk; simp [hsub_false]
  · simp only [hjk, ↓reduceIte] at hadd ⊢; exact hadd.symm
private theorem incAcc_sim {J : RegJob} {x : Word} {cv : ℕ} {rf : ℕ → Bool}
    (inp : Word) (ih : ℕ) (hih : ih ≤ inp.length) :
    ∀ (d k av : ℕ) (l : List PSym), k + d = J.accWidth → WorkTapeInv J x cv av rf l →
      ∀ {ans : Bool}, (∀ l' : List PSym, WorkTapeInv J x cv ((av + 2 ^ k) % 2 ^ J.accWidth) rf l' →
          DetSim pathSumTapeATM inp (J.spaceBound x.length) ⟨.incCoin, ih, 0, l'⟩ ans) →
        DetSim pathSumTapeATM inp (J.spaceBound x.length) ⟨.incAcc, ih, k, l⟩ ans
  | 0, k, av, l, hkd, hinv, _, hcont => by
      have hk : k = J.accWidth := by omega
      subst hk
      have hkB : J.accWidth + 1 ≤ J.spaceBound x.length := by unfold RegJob.spaceBound; omega
      refine psim_step (by simp) (size_le_of_bounds hinv.1 hkB) ?_
      dsimp only
      have hinA : (l.getD J.accWidth blankPSym).inAcc = false := by
        have h := (hinv.2 J.accWidth).2.2.2.2.1; simpa [cellAt] using h
      simp only [pathSumStep, hinA, Bool.false_eq_true, ↓reduceIte, Dir.move, Nat.min_eq_right hih]
      set l1 := writeAt blankPSym l J.accWidth (l.getD J.accWidth blankPSym)
      have hc1 : cellAt l1 = cellAt l := cellAt_writeAt_self l (J.accWidth)
      have hinv1 : WorkTapeInv J x cv ((av + 2 ^ J.accWidth) % 2 ^ J.accWidth) rf l1 := by
        refine ⟨writeAt_len_le _ hinv.1 hkB, fun j => ?_⟩
        rw [hc1]
        have h0 := hinv.2 j
        refine ⟨h0.1, h0.2.1, h0.2.2.1, h0.2.2.2.1, h0.2.2.2.2.1, ?_, h0.2.2.2.2.2.2.1, h0.2.2.2.2.2.2.2⟩
        rw [h0.2.2.2.2.2.1, Nat.add_mod_right]
        by_cases hj : j < J.accWidth
        · simp [hj, Nat.testBit_mod_two_pow]
        · simp [hj]
      refine rewindW_sim .toIncCoin ih hih J.accWidth l1 hinv1.1 hkB (fun j => (hinv1.2 j).1)
        fun l2 hl2 hc2 => ?_
      exact hcont l2 (workTapeInv_congr hinv1 hl2 hc2)
  | d + 1, k, av, l, hkd, hinv, _, hcont => by
      have hkA : k < J.accWidth := by omega
      have hkB : k + 1 ≤ J.spaceBound x.length := by unfold RegJob.spaceBound; omega
      refine psim_step (by simp) (size_le_of_bounds hinv.1 hkB) ?_
      dsimp only
      have hinA : (l.getD k blankPSym).inAcc = true := by
        have h := (hinv.2 k).2.2.2.2.1; simpa [cellAt, hkA] using h
      have haccK : (l.getD k blankPSym).acc = av.testBit k := by
        have h := (hinv.2 k).2.2.2.2.2.1; simpa [cellAt, hkA] using h
      cases hb : av.testBit k with
      | false =>
          rw [hb] at haccK
          simp only [pathSumStep, hinA, haccK, ↓reduceIte, Bool.false_eq_true, Dir.move, Nat.min_eq_right hih]
          set sym1 : PSym :=
            ⟨(l.getD k blankPSym).atZero, (l.getD k blankPSym).xBit, (l.getD k blankPSym).inCoin,
             (l.getD k blankPSym).coin, true, true, (l.getD k blankPSym).inReg, (l.getD k blankPSym).reg⟩
          set l1 := writeAt blankPSym l k sym1
          have hinv1 : WorkTapeInv J x cv ((av + 2 ^ k) % 2 ^ J.accWidth) rf l1 := by
            refine ⟨writeAt_len_le _ hinv.1 hkB, fun j => ?_⟩
            dsimp only [l1]; rw [cellAt_writeAt]
            by_cases hj : j = k
            · subst hj
              have h0 := hinv.2 j
              have htb := add_two_pow_testBit_of_false hb j
              simp only [↓reduceIte] at htb
              simp only [Function.update_self, sym1, hkA, decide_true, Bool.true_and]
              refine ⟨h0.1, h0.2.1, h0.2.2.1, h0.2.2.2.1, trivial, ?_, h0.2.2.2.2.2.2.1, h0.2.2.2.2.2.2.2⟩
              rw [Nat.testBit_mod_two_pow]; simp [hkA, htb]
            · simp only [Function.update_of_ne hj]
              have h0 := hinv.2 j
              refine ⟨h0.1, h0.2.1, h0.2.2.1, h0.2.2.2.1, h0.2.2.2.2.1, ?_, h0.2.2.2.2.2.2.1, h0.2.2.2.2.2.2.2⟩
              rw [h0.2.2.2.2.2.1]
              by_cases hjA : j < J.accWidth
              · rw [Nat.testBit_mod_two_pow]
                have htb := add_two_pow_testBit_of_false hb j
                simp [hjA, hj, htb]
              · simp [hjA]
          refine rewindW_sim .toIncCoin ih hih k l1 hinv1.1 hkB (fun j => (hinv1.2 j).1)
            fun l2 hl2 hc2 => ?_
          exact hcont l2 (workTapeInv_congr hinv1 hl2 hc2)
      | true =>
          rw [hb] at haccK
          simp only [pathSumStep, hinA, haccK, ↓reduceIte, Dir.move, Nat.min_eq_right hih]
          obtain ⟨hge, hsub_tb⟩ := sub_two_pow_of_testBit_true hb
          set sym1 : PSym :=
            ⟨(l.getD k blankPSym).atZero, (l.getD k blankPSym).xBit, (l.getD k blankPSym).inCoin,
             (l.getD k blankPSym).coin, true, false, (l.getD k blankPSym).inReg, (l.getD k blankPSym).reg⟩
          set l1 := writeAt blankPSym l k sym1
          have hinv1 : WorkTapeInv J x cv (av - 2 ^ k) rf l1 := by
            refine ⟨writeAt_len_le _ hinv.1 hkB, fun j => ?_⟩
            dsimp only [l1]; rw [cellAt_writeAt]
            by_cases hj : j = k
            · subst hj
              have h0 := hinv.2 j
              simp only [Function.update_self, sym1, hkA, decide_true, Bool.true_and, hsub_tb j, ↓reduceIte]
              exact ⟨h0.1, h0.2.1, h0.2.2.1, h0.2.2.2.1, trivial, trivial, h0.2.2.2.2.2.2.1, h0.2.2.2.2.2.2.2⟩
            · simp only [Function.update_of_ne hj]
              have h0 := hinv.2 j
              refine ⟨h0.1, h0.2.1, h0.2.2.1, h0.2.2.2.1, h0.2.2.2.2.1, ?_, h0.2.2.2.2.2.2.1, h0.2.2.2.2.2.2.2⟩
              rw [h0.2.2.2.2.2.1, hsub_tb j]; simp [hj]
          refine incAcc_sim inp ih hih d (k + 1) (av - 2 ^ k) l1 (by omega) hinv1
            fun l2 hinv2 => ?_
          have hsum_eq : (av - 2 ^ k) + 2 ^ (k + 1) = av + 2 ^ k := by rw [Nat.pow_succ']; omega
          rw [hsum_eq] at hinv2
          exact hcont l2 hinv2
private theorem incCoin_sim {J : RegJob} {x : Word} {av : ℕ} {rf : ℕ → Bool}
    (inp : Word) (ih : ℕ) (hih : ih ≤ inp.length) :
    ∀ (d k cv : ℕ) (l : List PSym),
      k + d = J.numCoins → cv < 2 ^ J.numCoins → 2 ^ k ∣ cv → WorkTapeInv J x cv av rf l →
      ∀ {ans : Bool}, (cv + 2 ^ k < 2 ^ J.numCoins →
          ∀ l' : List PSym, WorkTapeInv J x (cv + 2 ^ k) av rf l' →
            DetSim pathSumTapeATM inp (J.spaceBound x.length) ⟨.rewStart, ih, 0, l'⟩ ans) →
        (cv + 2 ^ k = 2 ^ J.numCoins → ∀ l' : List PSym, WorkTapeInv J x 0 av rf l' →
            DetSim pathSumTapeATM inp (J.spaceBound x.length) ⟨.findAccEnd, ih, 0, l'⟩ ans) →
        DetSim pathSumTapeATM inp (J.spaceBound x.length) ⟨.incCoin, ih, k, l⟩ ans
  | 0, k, cv, l, hkd, hlt, hdvd, hinv, _, _, hdone => by
      have hk : k = J.numCoins := by omega
      subst hk
      have hcv0 : cv = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hlt
      subst hcv0
      have hkB : J.numCoins + 1 ≤ J.spaceBound x.length := by unfold RegJob.spaceBound; omega
      refine psim_step (by simp) (size_le_of_bounds hinv.1 hkB) ?_
      dsimp only
      have hinC : (l.getD J.numCoins blankPSym).inCoin = false := by
        have h := (hinv.2 J.numCoins).2.2.1; simpa [cellAt] using h
      simp only [pathSumStep, hinC, Bool.false_eq_true, ↓reduceIte, Dir.move, Nat.min_eq_right hih]
      set l1 := writeAt blankPSym l J.numCoins (l.getD J.numCoins blankPSym)
      have hc1 : cellAt l1 = cellAt l := cellAt_writeAt_self l (J.numCoins)
      have hinv1 := workTapeInv_congr hinv (writeAt_len_le _ hinv.1 hkB) hc1
      refine rewindW_sim .toFindAccEnd ih hih J.numCoins l1 hinv1.1 hkB (fun j => (hinv1.2 j).1)
        fun l2 hl2 hc2 => ?_
      exact hdone (Nat.zero_add _) l2 (workTapeInv_congr hinv1 hl2 hc2)
  | d + 1, k, cv, l, hkd, hlt, hdvd, hinv, _, hnext, hdone => by
      have hkC : k < J.numCoins := by omega
      have hkB : k + 1 ≤ J.spaceBound x.length := by unfold RegJob.spaceBound; omega
      refine psim_step (by simp) (size_le_of_bounds hinv.1 hkB) ?_
      dsimp only
      have hinC : (l.getD k blankPSym).inCoin = true := by have h := (hinv.2 k).2.2.1; simpa [cellAt, hkC] using h
      have hcoinK : (l.getD k blankPSym).coin = cv.testBit k := by
        have h := (hinv.2 k).2.2.2.1; simpa [cellAt, hkC] using h
      rcases hdvd with ⟨q, hq⟩
      have hdivk : cv / 2 ^ k = q := by rw [hq, Nat.mul_div_cancel_left _ (Nat.pow_pos (by norm_num))]
      cases hb : cv.testBit k with
      | false =>
          rw [hb] at hcoinK
          simp only [pathSumStep, hinC, hcoinK, ↓reduceIte, Bool.false_eq_true, Dir.move, Nat.min_eq_right hih]
          have hq_even : q % 2 = 0 := by
            rw [Nat.testBit_eq_decide_div_mod_eq, hdivk, decide_eq_false_iff_not] at hb
            omega
          have hpowC : 2 ^ J.numCoins = 2 ^ k * 2 ^ (d + 1) := by rw [← Nat.pow_add, hkd]
          have hq_lt : q < 2 ^ (d + 1) := by
            rw [hq, hpowC] at hlt
            exact Nat.lt_of_mul_lt_mul_left hlt
          have h2d_even : 2 ^ (d + 1) % 2 = 0 := by rw [Nat.pow_succ']; omega
          have hsum_lt : cv + 2 ^ k < 2 ^ J.numCoins := by
            rw [hq, hpowC]
            have hq1 : q + 1 < 2 ^ (d + 1) := by omega
            calc 2 ^ k * q + 2 ^ k = 2 ^ k * (q + 1) := by ring
              _ < 2 ^ k * 2 ^ (d + 1) := Nat.mul_lt_mul_of_pos_left hq1 (Nat.pow_pos (by norm_num))
          set sym1 : PSym :=
            ⟨(l.getD k blankPSym).atZero, (l.getD k blankPSym).xBit, true, true,
             (l.getD k blankPSym).inAcc, (l.getD k blankPSym).acc, (l.getD k blankPSym).inReg,
             (l.getD k blankPSym).reg⟩
          set l1 := writeAt blankPSym l k sym1
          have hinv1 : WorkTapeInv J x (cv + 2 ^ k) av rf l1 := by
            refine ⟨writeAt_len_le _ hinv.1 hkB, fun j => ?_⟩
            dsimp only [l1]; rw [cellAt_writeAt]
            by_cases hj : j = k
            · subst hj
              have h0 := hinv.2 j
              have htb := add_two_pow_testBit_of_false hb j
              simp only [↓reduceIte] at htb
              simp only [Function.update_self, sym1, hkC, decide_true, Bool.true_and, htb]
              exact ⟨h0.1, h0.2.1, trivial, trivial, h0.2.2.2.2.1, h0.2.2.2.2.2.1,
                h0.2.2.2.2.2.2.1, h0.2.2.2.2.2.2.2⟩
            · simp only [Function.update_of_ne hj]
              have h0 := hinv.2 j
              have htb := add_two_pow_testBit_of_false hb j
              simp only [hj, ↓reduceIte] at htb
              refine ⟨h0.1, h0.2.1, h0.2.2.1, ?_, h0.2.2.2.2.1, h0.2.2.2.2.2.1, h0.2.2.2.2.2.2.1, h0.2.2.2.2.2.2.2⟩
              rw [h0.2.2.2.1, htb]
          refine rewindW_sim .toRewStart ih hih k l1 hinv1.1 hkB (fun j => (hinv1.2 j).1)
            fun l2 hl2 hc2 => ?_
          exact hnext hsum_lt l2 (workTapeInv_congr hinv1 hl2 hc2)
      | true =>
          rw [hb] at hcoinK
          simp only [pathSumStep, hinC, hcoinK, ↓reduceIte, Dir.move, Nat.min_eq_right hih]
          obtain ⟨hge, hsub_tb⟩ := sub_two_pow_of_testBit_true hb
          have hq_odd : q % 2 = 1 := by
            rw [Nat.testBit_eq_decide_div_mod_eq, hdivk, decide_eq_true_eq] at hb
            exact hb
          have hdvd' : 2 ^ (k + 1) ∣ cv - 2 ^ k := by
            refine ⟨q / 2, ?_⟩
            rw [hq, Nat.pow_succ']
            have hq2 : q = 2 * (q / 2) + 1 := by omega
            have hmul : 2 ^ k * q = 2 ^ k * (2 * (q / 2)) + 2 ^ k := by
              conv_lhs => rw [hq2]
              ring
            rw [hmul, Nat.add_sub_cancel]; ring
          set sym1 : PSym :=
            ⟨(l.getD k blankPSym).atZero, (l.getD k blankPSym).xBit, true, false,
             (l.getD k blankPSym).inAcc, (l.getD k blankPSym).acc, (l.getD k blankPSym).inReg,
             (l.getD k blankPSym).reg⟩
          set l1 := writeAt blankPSym l k sym1
          have hinv1 : WorkTapeInv J x (cv - 2 ^ k) av rf l1 := by
            refine ⟨writeAt_len_le _ hinv.1 hkB, fun j => ?_⟩
            dsimp only [l1]; rw [cellAt_writeAt]
            by_cases hj : j = k
            · subst hj
              have h0 := hinv.2 j
              simp only [Function.update_self, sym1, hkC, decide_true, Bool.true_and, hsub_tb j, ↓reduceIte]
              exact ⟨h0.1, h0.2.1, trivial, trivial, h0.2.2.2.2.1, h0.2.2.2.2.2.1,
                h0.2.2.2.2.2.2.1, h0.2.2.2.2.2.2.2⟩
            · simp only [Function.update_of_ne hj]
              have h0 := hinv.2 j
              refine ⟨h0.1, h0.2.1, h0.2.2.1, ?_, h0.2.2.2.2.1, h0.2.2.2.2.2.1, h0.2.2.2.2.2.2.1, h0.2.2.2.2.2.2.2⟩
              rw [h0.2.2.2.1, hsub_tb j]; simp [hj]
          have hsum_eq : (cv - 2 ^ k) + 2 ^ (k + 1) = cv + 2 ^ k := by rw [Nat.pow_succ']; omega
          refine incCoin_sim inp ih hih d (k + 1) (cv - 2 ^ k) l1 (by omega) (by omega) hdvd' hinv1
            (fun hlt' l2 hinv2 => by rw [hsum_eq] at hlt' hinv2; exact hnext hlt' l2 hinv2)
            (fun heq' l2 hinv2 => by rw [hsum_eq] at heq'; exact hdone heq' l2 hinv2)

/-! ### Input-Head Program Rewind, Register Clear, Loop Driver, & Startup -/
private theorem isProgPairs_even_true : ∀ {u : Word}, IsProgPairs u →
    ∃ m : ℕ, u.length = 2 * m ∧ ∀ k < m, u[2 * k]? = some true
  | [], .nil => ⟨0, rfl, fun _ h => by omega⟩
  | true :: _ :: w, .cons _ hw => by
      obtain ⟨m, hlen, htrue⟩ := isProgPairs_even_true hw
      refine ⟨m + 1, by simp [hlen]; omega, fun k hk => ?_⟩
      cases k with
      | zero => rfl
      | succ k =>
          simpa [Nat.mul_succ, Nat.add_assoc] using htrue k (by omega)
private theorem rewindPairs_sim {B : ℕ} (pre u : Word) (hpre_ge : 2 ≤ pre.length)
    (hpre_f1 : pre[pre.length - 2]? = some false)
    (hpre_f2 : pre[pre.length - 1]? = some false)
    (m : ℕ) (hm_le : 2 * m ≤ u.length) (htrue : ∀ k < m, u[2 * k]? = some true) :
    ∀ (l : List PSym), l.length ≤ B → 1 ≤ B → ∀ {ans : Bool},
        (∀ l' : List PSym, l'.length ≤ B → cellAt l' = cellAt l →
          DetSim pathSumTapeATM (pre ++ u) B ⟨.iterClearReg, pre.length, 0, l'⟩ ans) →
        DetSim pathSumTapeATM (pre ++ u) B ⟨.rewScan, pre.length + 2 * m - 1, 0, l⟩ ans := by
  induction m with
  | zero =>
      intro l hl hB ans hcont
      set inp := pre ++ u
      have hlen : pre.length ≤ inp.length := by simp [inp]
      have hpos1 : pre.length + 2 * 0 - 1 = pre.length - 1 := by omega
      rw [hpos1]
      have hb1 : inp[pre.length - 1]? = some false := by
        have hlt : pre.length - 1 < pre.length := by omega
        have hlt2 : pre.length - 1 < inp.length := by omega
        rw [List.getElem?_eq_getElem hlt2]
        simp only [inp, List.getElem_append_left hlt]
        simpa [List.getElem?_eq_getElem hlt] using hpre_f2
      have hb0 : inp[pre.length - 2]? = some false := by
        have hlt : pre.length - 2 < pre.length := by omega
        have hlt2 : pre.length - 2 < inp.length := by omega
        rw [List.getElem?_eq_getElem hlt2]
        simp only [inp, List.getElem_append_left hlt]
        simpa [List.getElem?_eq_getElem hlt] using hpre_f1
      have hstep_noop : ∀ (l0 : List PSym), l0.length ≤ B →
          let l1 := writeAt blankPSym l0 0 (l0.getD 0 blankPSym)
          l1.length ≤ B ∧ cellAt l1 = cellAt l0 := fun l0 hl0 => by
        refine ⟨writeAt_len_le _ hl0 hB, ?_⟩
        rw [cellAt_writeAt]; funext j
        by_cases hj : j = 0 <;> [ (subst hj; simp [cellAt]); simp [Function.update_of_ne hj] ]
      refine psim_step (by simp) (size_le_of_bounds hl hB) ?_
      dsimp only
      simp only [pathSumStep, hb1, Dir.move, show pre.length - 1 - 1 = pre.length - 2 by omega,
        Nat.min_eq_right (by omega : pre.length - 2 ≤ inp.length)]
      obtain ⟨hl1, hc1⟩ := hstep_noop l hl
      set l1 := writeAt blankPSym l 0 (l.getD 0 blankPSym)
      refine psim_step (by simp) (size_le_of_bounds hl1 hB) ?_
      dsimp only
      simp only [pathSumStep, hb0, Dir.move, show pre.length - 2 + 1 = pre.length - 1 by omega,
        Nat.min_eq_right (by omega : pre.length - 1 ≤ inp.length)]
      obtain ⟨hl2, hc2⟩ := hstep_noop l1 hl1
      set l2 := writeAt blankPSym l1 0 (l1.getD 0 blankPSym)
      refine psim_step (by simp) (size_le_of_bounds hl2 hB) ?_
      dsimp only
      simp only [pathSumStep, Dir.move, show pre.length - 1 + 1 = pre.length by omega,
        Nat.min_eq_right hlen]
      obtain ⟨hl3, hc3⟩ := hstep_noop l2 hl2
      exact hcont _ hl3 (hc3.trans (hc2.trans hc1))
  | succ m ih =>
      intro l hl hB ans hcont
      set inp := pre ++ u
      have hpos : pre.length + 2 * (m + 1) - 1 = pre.length + (2 * m + 1) := by omega
      rw [hpos]
      have h1lt : 2 * m + 1 < u.length := by omega
      have h0lt : 2 * m < u.length := by omega
      have hb_odd : inp[pre.length + (2 * m + 1)]? = some u[2 * m + 1] := by
        simpa [inp] using getElem?_mid pre u [] (i := 2 * m + 1) h1lt
      have hb_even : inp[pre.length + 2 * m]? = some true := by
        have h1 : inp[pre.length + 2 * m]? = some u[2 * m] := by
          simpa [inp] using getElem?_mid pre u [] (i := 2 * m) h0lt
        have h2 := htrue m (Nat.lt_succ_self m)
        rw [List.getElem?_eq_getElem h0lt] at h2
        exact h1.trans h2
      have hstep_noop : ∀ (l0 : List PSym), l0.length ≤ B →
          let l1 := writeAt blankPSym l0 0 (l0.getD 0 blankPSym)
          l1.length ≤ B ∧ cellAt l1 = cellAt l0 := fun l0 hl0 => by
        refine ⟨writeAt_len_le _ hl0 hB, ?_⟩
        rw [cellAt_writeAt]; funext j
        by_cases hj : j = 0 <;> [ (subst hj; simp [cellAt]); simp [Function.update_of_ne hj] ]
      refine psim_step (by simp) (size_le_of_bounds hl hB) ?_
      dsimp only
      rw [hb_odd]
      obtain ⟨hl1, hc1⟩ := hstep_noop l hl
      set l1 := writeAt blankPSym l 0 (l.getD 0 blankPSym)
      have hmin1 : min inp.length (pre.length + (2 * m + 1) - 1) = pre.length + 2 * m := by
        have : pre.length + (2 * m + 1) - 1 = pre.length + 2 * m := by omega
        rw [this, Nat.min_eq_right (by simp [inp]; omega)]
      have hmin2 : min inp.length (pre.length + 2 * m - 1) = pre.length + 2 * m - 1 :=
        Nat.min_eq_right (by simp [inp]; omega)
      cases hodd : u[2 * m + 1] with
      | true =>
          simp only [pathSumStep, Dir.move, hmin1]
          refine psim_step (by simp) (size_le_of_bounds hl1 hB) ?_
          dsimp only
          simp only [pathSumStep, hb_even, Dir.move, hmin2]
          obtain ⟨hl2, hc2⟩ := hstep_noop l1 hl1
          exact ih (by omega) (fun k hk => htrue k (Nat.lt_succ_of_lt hk)) _ hl2 hB
            fun l' hl' hc' => hcont l' hl' (hc'.trans (hc2.trans hc1))
      | false =>
          simp only [pathSumStep, Dir.move, hmin1]
          refine psim_step (by simp) (size_le_of_bounds hl1 hB) ?_
          dsimp only
          simp only [pathSumStep, hb_even, Dir.move, hmin2]
          obtain ⟨hl2, hc2⟩ := hstep_noop l1 hl1
          exact ih (by omega) (fun k hk => htrue k (Nat.lt_succ_of_lt hk)) _ hl2 hB
            fun l' hl' hc' => hcont l' hl' (hc'.trans (hc2.trans hc1))
private theorem findAccEnd_sim {J : RegJob} {x : Word} {cv av : ℕ} {rf : ℕ → Bool}
    (inp : Word) (ih : ℕ) (hih : ih ≤ inp.length) (hA2 : 2 ≤ J.accWidth) :
    ∀ (d k : ℕ) (l : List PSym), k + d = J.accWidth → WorkTapeInv J x cv av rf l →
      DetSim pathSumTapeATM inp (J.spaceBound x.length) ⟨.findAccEnd, ih, k, l⟩
        ((av % 2 ^ J.accWidth).testBit (J.accWidth - 1))
  | 0, k, l, hkd, hinv => by
      have hk : k = J.accWidth := by omega
      subst hk
      have hkB : J.accWidth + 1 ≤ J.spaceBound x.length := by unfold RegJob.spaceBound; omega
      refine psim_step (by simp) (size_le_of_bounds hinv.1 hkB) ?_
      dsimp only
      have hinA : (l.getD J.accWidth blankPSym).inAcc = false := by
        have h := (hinv.2 J.accWidth).2.2.2.2.1; simpa [cellAt] using h
      simp only [pathSumStep, hinA, Bool.false_eq_true, ↓reduceIte, Dir.move, Nat.min_eq_right hih]
      set l1 := writeAt blankPSym l J.accWidth (l.getD J.accWidth blankPSym)
      have hc1 : cellAt l1 = cellAt l := cellAt_writeAt_self l (J.accWidth)
      have hinv1 := workTapeInv_congr hinv (writeAt_len_le _ hinv.1 hkB) hc1
      refine psim_step (by simp) (size_le_of_bounds hinv1.1 (by omega)) ?_
      dsimp only
      have hmsb : (l1.getD (J.accWidth - 1) blankPSym).acc = (av % 2 ^ J.accWidth).testBit (J.accWidth - 1) := by
        have hlt : J.accWidth - 1 < J.accWidth := by omega
        have h := (hinv1.2 (J.accWidth - 1)).2.2.2.2.2.1
        rw [Nat.testBit_mod_two_pow]
        simp only [hlt, decide_true, Bool.true_and] at h ⊢
        exact h
      simp only [pathSumStep, hmsb]
      cases hbit : (av % 2 ^ J.accWidth).testBit (J.accWidth - 1) with
      | true =>
          simp only [↓reduceIte, Dir.move, Nat.min_eq_right hih]
          exact detSim_acc pathSumTapeATM inp (J.spaceBound x.length) _ rfl
            (size_le_of_bounds (writeAt_len_le _ hinv1.1 (by omega)) (by omega))
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, Dir.move, Nat.min_eq_right hih]
          exact detSim_rej pathSumTapeATM inp (J.spaceBound x.length) _ rfl
            (size_le_of_bounds (writeAt_len_le _ hinv1.1 (by omega)) (by omega))
  | d + 1, k, l, hkd, hinv => by
      have hkA : k < J.accWidth := by omega
      have hkB : k + 1 ≤ J.spaceBound x.length := by unfold RegJob.spaceBound; omega
      refine psim_step (by simp) (size_le_of_bounds hinv.1 hkB) ?_
      dsimp only
      have hinA : (l.getD k blankPSym).inAcc = true := by
        have h := (hinv.2 k).2.2.2.2.1; simpa [cellAt, hkA] using h
      simp only [pathSumStep, hinA, ↓reduceIte, Dir.move, Nat.min_eq_right hih]
      set l1 := writeAt blankPSym l k (l.getD k blankPSym)
      have hc1 : cellAt l1 = cellAt l := cellAt_writeAt_self l (k)
      exact findAccEnd_sim inp ih hih hA2 d (k + 1) l1 (by omega)
        (workTapeInv_congr hinv (writeAt_len_le _ hinv.1 hkB) hc1)
private theorem iterClearReg_sim {J : RegJob} {x : Word} {cv av : ℕ}
    (inp : Word) (ih : ℕ) (hih : ih ≤ inp.length) :
    ∀ (d k : ℕ) (rf : ℕ → Bool) (l : List PSym), k + d = J.regWidth →
      (∀ j, j < k ∨ J.regWidth ≤ j → rf j = false) →
      WorkTapeInv J x cv av rf l →
      ∀ {ans : Bool}, (∀ l' : List PSym, WorkTapeInv J x cv av (fun _ => false) l' →
          DetSim pathSumTapeATM inp (J.spaceBound x.length) ⟨.fetch0, ih, 0, l'⟩ ans) →
        DetSim pathSumTapeATM inp (J.spaceBound x.length) ⟨.iterClearReg, ih, k, l⟩ ans
  | 0, k, rf, l, hkd, hzero, hinv, _, hcont => by
      have hk : k = J.regWidth := by omega
      subst hk
      have hkB : J.regWidth + 1 ≤ J.spaceBound x.length := by unfold RegJob.spaceBound; omega
      have hrf0 : rf = fun _ => false := funext fun j => hzero j (by omega)
      subst hrf0
      refine psim_step (by simp) (size_le_of_bounds hinv.1 hkB) ?_
      dsimp only
      have hinR : (l.getD J.regWidth blankPSym).inReg = false := by
        have h := (hinv.2 J.regWidth).2.2.2.2.2.2.1; simpa [cellAt] using h
      simp only [pathSumStep, hinR, Bool.false_eq_true, ↓reduceIte, Dir.move, Nat.min_eq_right hih]
      set l1 := writeAt blankPSym l J.regWidth (l.getD J.regWidth blankPSym)
      have hc1 : cellAt l1 = cellAt l := cellAt_writeAt_self l (J.regWidth)
      have hinv1 := workTapeInv_congr hinv (writeAt_len_le _ hinv.1 hkB) hc1
      refine rewindW_sim .toFetch0 ih hih J.regWidth l1 hinv1.1 hkB (fun j => (hinv1.2 j).1)
        fun l2 hl2 hc2 => hcont l2 (workTapeInv_congr hinv1 hl2 hc2)
  | d + 1, k, rf, l, hkd, hzero, hinv, _, hcont => by
      have hkR : k < J.regWidth := by omega
      have hkB : k + 1 ≤ J.spaceBound x.length := by unfold RegJob.spaceBound; omega
      refine psim_step (by simp) (size_le_of_bounds hinv.1 hkB) ?_
      dsimp only
      have hinR : (l.getD k blankPSym).inReg = true := by
        have h := (hinv.2 k).2.2.2.2.2.2.1; simpa [cellAt, hkR] using h
      simp only [pathSumStep, hinR, ↓reduceIte, Dir.move, Nat.min_eq_right hih]
      have hsym_eq :
          ({ atZero := (l.getD k blankPSym).atZero, xBit := (l.getD k blankPSym).xBit,
             inCoin := (l.getD k blankPSym).inCoin, coin := (l.getD k blankPSym).coin,
             inAcc := (l.getD k blankPSym).inAcc, acc := (l.getD k blankPSym).acc,
             inReg := true, reg := false } : PSym) =
          { cellAt l k with reg := false } := by
        dsimp only [cellAt]
        cases hg : l.getD k blankPSym
        rw [hg] at hinR; dsimp only at hinR; subst hinR; rfl
      rw [hsym_eq]
      have hinv1 := workTapeInv_writeReg hinv hkB false
      refine iterClearReg_sim inp ih hih d (k + 1) (Function.update rf k false) _ (by omega)
        (fun j hj => by
          by_cases hjk : j = k
          · subst hjk; simp
          · rw [Function.update_of_ne hjk]; exact hzero j (by omega))
        hinv1 hcont
private theorem evalRegProg_preserves_high {xBit coinBit : ℕ → Bool} {n C R : ℕ} :
    ∀ (prog : List RegOp), (∀ op ∈ prog, op.WellScoped n C R) → ∀ (rf : ℕ → Bool), (∀ j ≥ R, rf j = false) →
        ∀ j ≥ R, evalRegProg xBit coinBit prog rf j = false
  | [], _, rf, hrf, j, hj => hrf j hj
  | op :: rest, hall, rf, hrf, j, hj => by
      have hop := hall op List.mem_cons_self
      have hrest : ∀ u ∈ rest, u.WellScoped n C R := fun u hu => hall u (List.mem_cons_of_mem op hu)
      refine evalRegProg_preserves_high rest hrest _ (fun k hk => ?_) j hj
      cases op <;> simp only [RegOp.WellScoped] at hop <;> simp only [evalRegOp] <;>
        rw [Function.update_of_ne (by omega)] <;> exact hrf k hk
private theorem iterLoop_sim {J : RegJob} {x : Word} (hwf : J.WellFormed x.length)
    (pre : Word) (hpre_ge : 2 ≤ pre.length)
    (hpre_f1 : pre[pre.length - 2]? = some false)
    (hpre_f2 : pre[pre.length - 1]? = some false) :
    ∀ (rem cv av : ℕ) (rf : ℕ → Bool) (l : List PSym), 1 ≤ rem → cv + rem = 2 ^ J.numCoins →
      (∀ j ≥ J.regWidth, rf j = false) →
      WorkTapeInv J x cv av rf l →
      DetSim pathSumTapeATM (pre ++ encodeProg J.prog) (J.spaceBound x.length)
        ⟨.iterClearReg, pre.length, 0, l⟩
        (((av + sumPathTerms J x cv rem) % 2 ^ J.accWidth).testBit (J.accWidth - 1)) := by
  intro rem
  induction rem with
  | zero => intro _ _ _ _ h1; omega
  | succ rem ih =>
      intro cv av rf l _ hsum hrf_hi hinv
      rcases hwf with ⟨hA_eq, _, _, hR2, hProgWS⟩
      have hA2 : 2 ≤ J.accWidth := by omega
      have hB1 : 1 ≤ J.spaceBound x.length := by unfold RegJob.spaceBound; omega
      have hB2 : 2 ≤ J.spaceBound x.length := by unfold RegJob.spaceBound; omega
      set inp := pre ++ encodeProg J.prog
      have hpre_le : pre.length ≤ inp.length := by simp [inp]
      refine iterClearReg_sim inp pre.length hpre_le J.regWidth 0 rf l (by omega)
        (fun j hj => hj.elim (fun h => by omega) (hrf_hi j)) hinv fun l1 hinv1 => ?_
      have hinp_suf : inp = pre ++ encodeProg J.prog ++ [] := by simp [inp]
      rw [hinp_suf]
      refine execProg_sim J.prog hProgWS pre [] (fun _ => false) l1 hinv1 fun l2 hinv2 => ?_
      rw [← hinp_suf]
      set finReg := evalRegProg (fun i => x.getD i false) (fun i => cv.testBit i) J.prog
        (fun _ => false)
      have hfin_hi : ∀ j ≥ J.regWidth, finReg j = false :=
        evalRegProg_preserves_high J.prog hProgWS (fun _ => false) (fun _ _ => rfl)
      have hend : pre.length + (encodeProg J.prog).length = inp.length := by simp [inp]
      rw [hend]
      have hnone : inp[inp.length]? = none := List.getElem?_eq_none (le_refl _)
      have hreg0 : (l2.getD 0 blankPSym).reg = finReg 0 := (hinv2.2 0).2.2.2.2.2.2.2
      refine psim_step (by simp) (size_le_of_bounds hinv2.1 hB1) ?_
      dsimp only
      simp only [pathSumStep, hnone, hreg0, Dir.move, Nat.min_eq_right (le_refl inp.length)]
      set l3 := writeAt blankPSym l2 0 (l2.getD 0 blankPSym)
      have hc3 : cellAt l3 = cellAt l2 := cellAt_writeAt_self l2 (0)
      have hinv3 := workTapeInv_congr hinv2 (writeAt_len_le _ hinv2.1 hB1) hc3
      have hreg1 : (l3.getD 1 blankPSym).reg = finReg 1 := (hinv3.2 1).2.2.2.2.2.2.2
      have hcont_incCoin : ∀ l4 : List PSym,
          WorkTapeInv J x cv ((av + pathTerm (finReg 0) (finReg 1)) % 2 ^ J.accWidth) finReg l4 →
          DetSim pathSumTapeATM inp (J.spaceBound x.length) ⟨.incCoin, inp.length, 0, l4⟩
            (((av + sumPathTerms J x cv (rem + 1)) % 2 ^ J.accWidth).testBit (J.accWidth - 1)) := by
        intro l4 hinv4
        have hcv_lt : cv < 2 ^ J.numCoins := by omega
        refine incCoin_sim inp inp.length (le_refl _) J.numCoins 0 cv l4 (by omega) hcv_lt
          (by simp) hinv4 (fun hlt' l5 hinv5 => ?_) (fun heq' l5 hinv5 => ?_)
        · have hrem_pos : 1 ≤ rem := by omega
          refine psim_step (by simp) (size_le_of_bounds hinv5.1 hB1) ?_
          dsimp only
          simp only [pathSumStep, Dir.move, Nat.min_eq_right (Nat.sub_le _ _)]
          set l6 := writeAt blankPSym l5 0 (l5.getD 0 blankPSym)
          have hc6 : cellAt l6 = cellAt l5 := cellAt_writeAt_self l5 (0)
          have hinv6 := workTapeInv_congr hinv5 (writeAt_len_le _ hinv5.1 hB1) hc6
          obtain ⟨m, hm_len, hm_true⟩ := isProgPairs_even_true (isProgPairs_encodeProg J.prog)
          have hpos_rew : inp.length - 1 = pre.length + 2 * m - 1 := by simp [inp, hm_len]
          rw [hpos_rew]
          refine rewindPairs_sim pre (encodeProg J.prog) hpre_ge hpre_f1 hpre_f2 m (by omega)
            hm_true l6 hinv6.1 hB1 fun l7 hl7 hc7 => ?_
          have hinv7 := workTapeInv_congr hinv6 hl7 hc7
          have hih_run := ih (cv + 1) ((av + pathTerm (finReg 0) (finReg 1)) % 2 ^ J.accWidth)
            finReg l7 hrem_pos (by omega) hfin_hi hinv7
          have hmod_eq :
              ((av + pathTerm (finReg 0) (finReg 1)) % 2 ^ J.accWidth +
                sumPathTerms J x (cv + 1) rem) % 2 ^ J.accWidth =
              (av + sumPathTerms J x cv (rem + 1)) % 2 ^ J.accWidth := by
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
            simp only [sumPathTerms, finReg, Nat.add_assoc]
          simpa [hmod_eq] using hih_run
        · have hrem0 : rem = 0 := by omega
          subst hrem0
          have hfin_run := findAccEnd_sim inp inp.length (le_refl _) hA2 J.accWidth 0 l5
            (by omega) hinv5
          have hmod_eq :
              ((av + pathTerm (finReg 0) (finReg 1)) % 2 ^ J.accWidth) % 2 ^ J.accWidth =
              (av + sumPathTerms J x cv 1) % 2 ^ J.accWidth := by
            rw [Nat.mod_mod]; simp [sumPathTerms, finReg]
          simpa [hmod_eq] using hfin_run
      refine psim_step (by simp) (size_le_of_bounds hinv3.1 hB2) ?_
      dsimp only
      set l3' := writeAt blankPSym l3 1 (l3.getD 1 blankPSym)
      have hc3' : cellAt l3' = cellAt l3 := by
        dsimp only [l3']; rw [cellAt_writeAt]; funext j
        by_cases hj : j = 1 <;> [ (subst hj; simp [cellAt]); simp [Function.update_of_ne hj] ]
      have hinv3' := workTapeInv_congr hinv3 (writeAt_len_le _ hinv3.1 hB2) hc3'
      cases hf0 : finReg 0 with
      | false =>
          simp only [pathSumStep, Bool.not_false, ↓reduceIte, Dir.move, Nat.min_eq_right (le_refl inp.length)]
          have hpt : pathTerm (finReg 0) (finReg 1) = 1 := by rw [hf0]; rfl
          rw [hpt] at hcont_incCoin
          exact incAcc_sim inp inp.length (le_refl _) J.accWidth 0 av l3' (by omega) hinv3'
            hcont_incCoin
      | true =>
          cases hf1 : finReg 1 with
          | false =>
              have hreg1' : (l3.getD 1 blankPSym).reg = false := by rw [hreg1, hf1]
              simp only [pathSumStep, hreg1', Bool.not_true, Bool.not_false, Bool.false_eq_true,
                ↓reduceIte, Dir.move, Nat.min_eq_right (le_refl inp.length)]
              have hpt : pathTerm (finReg 0) (finReg 1) = 2 := by rw [hf0, hf1]; rfl
              rw [hpt] at hcont_incCoin
              have h1A : 1 + (J.accWidth - 1) = J.accWidth := by omega
              exact incAcc_sim inp inp.length (le_refl _) (J.accWidth - 1) 1 av l3' h1A hinv3'
                (by simpa using hcont_incCoin)
          | true =>
              have hreg1' : (l3.getD 1 blankPSym).reg = true := by rw [hreg1, hf1]
              simp only [pathSumStep, hreg1', Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                Dir.move, Nat.min_eq_right (le_refl inp.length)]
              have hpt : pathTerm (finReg 0) (finReg 1) = 0 := by rw [hf0, hf1]; rfl
              rw [hpt, Nat.add_zero] at hcont_incCoin
              have hinv_mod : WorkTapeInv J x cv (av % 2 ^ J.accWidth) finReg l3' := by
                refine ⟨hinv3'.1, fun j => ?_⟩
                have h0 := hinv3'.2 j
                refine ⟨h0.1, h0.2.1, h0.2.2.1, h0.2.2.2.1, h0.2.2.2.2.1, ?_, h0.2.2.2.2.2.2.1, h0.2.2.2.2.2.2.2⟩
                rw [h0.2.2.2.2.2.1]
                by_cases hj : j < J.accWidth
                · simp [hj, Nat.testBit_mod_two_pow]
                · simp [hj]
              exact hcont_incCoin l3' hinv_mod

/-! ### Startup Phase Simulation (`initZero`, `copyX`, `initCoins`, `initAcc`, `initReg`) -/
private theorem copyX_sim {B : ℕ} (x adv : Word) (hB : x.length + 1 ≤ B) :
    ∀ (d k : ℕ) (l : List PSym), k + d = x.length → l.length ≤ B →
      (∀ j, (cellAt l j).atZero = decide (j = 0) ∧ (cellAt l j).xBit = (if j < k then x.getD j false else false) ∧
            (cellAt l j).inCoin = false ∧ (cellAt l j).coin = false ∧
            (cellAt l j).inAcc = false ∧ (cellAt l j).acc = false ∧
            (cellAt l j).inReg = false ∧ (cellAt l j).reg = false) →
      ∀ {ans : Bool}, (∀ l' : List PSym, l'.length ≤ B →
          (∀ j, (cellAt l' j).atZero = decide (j = 0) ∧ (cellAt l' j).xBit = x.getD j false ∧
                (cellAt l' j).inCoin = false ∧ (cellAt l' j).coin = false ∧
                (cellAt l' j).inAcc = false ∧ (cellAt l' j).acc = false ∧
                (cellAt l' j).inReg = false ∧ (cellAt l' j).reg = false) →
          DetSim pathSumTapeATM (PNP.BFP05RandomizedAndPromiseModelCore.pairWord x adv) B
            ⟨.initCoins, 2 * x.length + 2, 0, l'⟩ ans) →
        DetSim pathSumTapeATM (PNP.BFP05RandomizedAndPromiseModelCore.pairWord x adv) B
          ⟨.copyX0, 2 * k, k, l⟩ ans := by
  intro d
  induction d with
  | zero =>
      intro k l hkd hl hinv ans hcont
      have hk : k = x.length := by omega
      subst hk
      set inp := PNP.BFP05RandomizedAndPromiseModelCore.pairWord x adv
      have hlen : inp.length = 2 * x.length + 2 + adv.length :=
        PNP.BFP05RandomizedAndPromiseModelCore.pairWord_length x adv
      have hdb : (PNP.BFP05RandomizedAndPromiseModelCore.doubleBits x).length = 2 * x.length :=
        PNP.BFP05RandomizedAndPromiseModelCore.doubleBits_length x
      have hinp_eq : inp = PNP.BFP05RandomizedAndPromiseModelCore.doubleBits x ++ [false, true] ++ adv := rfl
      have h0 : inp[2 * x.length]? = some false := by
        rw [hinp_eq, ← hdb]; exact getElem?_mid _ [false, true] adv (i := 0) (by decide)
      have h1 : inp[2 * x.length + 1]? = some true := by
        rw [hinp_eq, ← hdb]; exact getElem?_mid _ [false, true] adv (i := 1) (by decide)
      refine psim_step (by simp) (size_le_of_bounds hl hB) ?_
      dsimp only
      simp only [pathSumStep, h0, Dir.move, Nat.min_eq_right (by omega : 2 * x.length + 1 ≤ inp.length)]
      set l1 := writeAt blankPSym l x.length (l.getD x.length blankPSym)
      have hl1 : l1.length ≤ B := writeAt_len_le _ hl hB
      have hc1 : cellAt l1 = cellAt l := cellAt_writeAt_self l (x.length)
      refine psim_step (by simp) (size_le_of_bounds hl1 hB) ?_
      dsimp only
      simp only [pathSumStep, h1, Bool.false_eq_true, ↓reduceIte, Dir.move,
        Nat.min_eq_right (by omega : 2 * x.length + 1 + 1 ≤ inp.length)]
      set l2 := writeAt blankPSym l1 x.length (l1.getD x.length blankPSym)
      have hl2 : l2.length ≤ B := writeAt_len_le _ hl1 hB
      have hc2 : cellAt l2 = cellAt l := (cellAt_writeAt_self l1 (x.length)).trans hc1
      have h2eq : 2 * x.length + 1 + 1 = 2 * x.length + 2 := by omega
      rw [h2eq]
      refine rewindW_sim .toInitCoins (2 * x.length + 2) (by omega) x.length l2 hl2 hB
        (fun j => by rw [hc2]; exact (hinv j).1) fun l3 hl3 hc3 => ?_
      refine hcont l3 hl3 fun j => ?_
      have hj := hinv j
      rw [hc3, hc2]
      refine ⟨hj.1, ?_, hj.2.2⟩
      rw [hj.2.1]
      by_cases hjx : j < x.length
      · simp [hjx]
      · simp [hjx, List.getD_eq_getElem?_getD]
  | succ d ih =>
      intro k l hkd hl hinv ans hcont
      have hkx : k < x.length := by omega
      set inp := PNP.BFP05RandomizedAndPromiseModelCore.pairWord x adv
      have hlen : inp.length = 2 * x.length + 2 + adv.length :=
        PNP.BFP05RandomizedAndPromiseModelCore.pairWord_length x adv
      have hdb_get : ∀ (w : Word) (i : ℕ) (hi : i < w.length),
          let db := PNP.BFP05RandomizedAndPromiseModelCore.doubleBits w
          db[2 * i]? = some w[i] ∧ db[2 * i + 1]? = some w[i] := by
        intro w
        induction w with
        | nil => intro _ hi; cases hi
        | cons b bs ihw =>
            intro i hi
            cases i with
            | zero => exact ⟨rfl, rfl⟩
            | succ i =>
                have hi' : i < bs.length := Nat.lt_of_succ_lt_succ hi
                simpa [PNP.BFP05RandomizedAndPromiseModelCore.doubleBits, Nat.mul_succ] using ihw i hi'
      have hdb_len := PNP.BFP05RandomizedAndPromiseModelCore.doubleBits_length x
      have h0 : inp[2 * k]? = some x[k] := by
        have hlt : 2 * k < (PNP.BFP05RandomizedAndPromiseModelCore.doubleBits x).length := by omega
        have hlt2 : 2 * k < (PNP.BFP05RandomizedAndPromiseModelCore.doubleBits x ++ [false, true]).length := by
          simp; omega
        have hlt3 : 2 * k < inp.length := by omega
        rw [List.getElem?_eq_getElem hlt3]
        simp only [inp, PNP.BFP05RandomizedAndPromiseModelCore.pairWord,
          List.getElem_append_left hlt2, List.getElem_append_left hlt]
        have := (hdb_get x k hkx).1
        rwa [List.getElem?_eq_getElem hlt] at this
      have h1 : inp[2 * k + 1]? = some x[k] := by
        have hlt : 2 * k + 1 < (PNP.BFP05RandomizedAndPromiseModelCore.doubleBits x).length := by omega
        have hlt2 : 2 * k + 1 < (PNP.BFP05RandomizedAndPromiseModelCore.doubleBits x ++ [false, true]).length := by
          simp; omega
        have hlt3 : 2 * k + 1 < inp.length := by omega
        rw [List.getElem?_eq_getElem hlt3]
        simp only [inp, PNP.BFP05RandomizedAndPromiseModelCore.pairWord,
          List.getElem_append_left hlt2, List.getElem_append_left hlt]
        have := (hdb_get x k hkx).2
        rwa [List.getElem?_eq_getElem hlt] at this
      refine psim_step (by simp) (size_le_of_bounds hl (by omega)) ?_
      dsimp only
      simp only [pathSumStep, h0, Dir.move, Nat.min_eq_right (by omega : 2 * k + 1 ≤ inp.length)]
      set l1 := writeAt blankPSym l k (l.getD k blankPSym)
      have hl1 : l1.length ≤ B := writeAt_len_le _ hl (by omega)
      have hc1 : cellAt l1 = cellAt l := cellAt_writeAt_self l (k)
      refine psim_step (by simp) (size_le_of_bounds hl1 (by omega)) ?_
      dsimp only
      simp only [pathSumStep, h1, ↓reduceIte, Dir.move, Nat.min_eq_right (by omega : 2 * k + 1 + 1 ≤ inp.length)]
      set l2 := writeAt blankPSym l1 k { l1.getD k blankPSym with xBit := x[k] }
      have hl2 : l2.length ≤ B := writeAt_len_le _ hl1 (by omega)
      have hinv2 : ∀ j, (cellAt l2 j).atZero = decide (j = 0) ∧
          (cellAt l2 j).xBit = (if j < k + 1 then x.getD j false else false) ∧
          (cellAt l2 j).inCoin = false ∧ (cellAt l2 j).coin = false ∧
          (cellAt l2 j).inAcc = false ∧ (cellAt l2 j).acc = false ∧
          (cellAt l2 j).inReg = false ∧ (cellAt l2 j).reg = false := fun j => by
        dsimp only [l2]; rw [cellAt_writeAt]
        by_cases hj : j = k
        · subst hj
          have h0j := hinv j
          have hget : x.getD j false = x[j] := by simp [List.getD_eq_getElem?_getD, hkx]
          simp only [Function.update_self, Nat.lt_succ_self, ↓reduceIte, hget]
          change (cellAt l1 j).atZero = decide (j = 0) ∧ True ∧
            (cellAt l1 j).inCoin = false ∧ (cellAt l1 j).coin = false ∧
            (cellAt l1 j).inAcc = false ∧ (cellAt l1 j).acc = false ∧
            (cellAt l1 j).inReg = false ∧ (cellAt l1 j).reg = false
          rw [hc1]
          exact ⟨h0j.1, trivial, h0j.2.2⟩
        · simp only [Function.update_of_ne hj]
          have h0j := hinv j
          rw [hc1]
          refine ⟨h0j.1, ?_, h0j.2.2⟩
          rw [h0j.2.1]
          by_cases hlt : j < k
          · simp [hlt, show j < k + 1 by omega]
          · simp [hlt, show ¬ j < k + 1 by omega]
      have h2eq : 2 * k + 1 + 1 = 2 * (k + 1) := by omega
      rw [h2eq]
      exact ih (k + 1) l2 (by omega) hl2 hinv2 hcont
private theorem initCoins_sim {B : ℕ} (C : ℕ) (hCB : C + 1 ≤ B) :
    ∀ (d k : ℕ) (pre suf : Word) (l : List PSym), k + d = C → l.length ≤ B →
      (∀ j, (cellAt l j).atZero = decide (j = 0) ∧
            (cellAt l j).inCoin = decide (j < k) ∧ (cellAt l j).coin = false ∧
            (cellAt l j).inAcc = false ∧ (cellAt l j).acc = false ∧
            (cellAt l j).inReg = false ∧ (cellAt l j).reg = false) →
      ∀ {ans : Bool}, (∀ l' : List PSym, l'.length ≤ B →
          (∀ j, (cellAt l' j).atZero = decide (j = 0) ∧ (cellAt l' j).xBit = (cellAt l j).xBit ∧
                (cellAt l' j).inCoin = decide (j < C) ∧ (cellAt l' j).coin = false ∧
                (cellAt l' j).inAcc = false ∧ (cellAt l' j).acc = false ∧
                (cellAt l' j).inReg = false ∧ (cellAt l' j).reg = false) →
          DetSim pathSumTapeATM (pre ++ (List.replicate d true ++ [false]) ++ suf) B
            ⟨.initAcc0, pre.length + d + 1, 0, l'⟩ ans) →
        DetSim pathSumTapeATM (pre ++ (List.replicate d true ++ [false]) ++ suf) B
          ⟨.initCoins, pre.length, k, l⟩ ans := by
  intro d
  induction d with
  | zero =>
      intro k pre suf l hkd hl hinv ans hcont
      have hk : k = C := by omega
      subst k
      set inp := pre ++ (List.replicate 0 true ++ [false]) ++ suf
      have hlen1 : pre.length + 1 ≤ inp.length := by simp [inp]
      have hf : inp[pre.length]? = some false := by
        have h := getElem?_mid pre [false] suf (i := 0) (by decide)
        simp only [inp, List.replicate_zero, List.nil_append]; exact h
      refine psim_step (by simp) (size_le_of_bounds hl hCB) ?_
      dsimp only
      simp only [pathSumStep, hf, Dir.move, Nat.min_eq_right hlen1]
      set l1 := writeAt blankPSym l C (l.getD C blankPSym)
      have hl1 : l1.length ≤ B := writeAt_len_le _ hl hCB
      have hc1 : cellAt l1 = cellAt l := cellAt_writeAt_self l (C)
      refine rewindW_sim .toInitAcc (pre.length + 1) hlen1 C l1 hl1 hCB
        (fun j => by rw [hc1]; exact (hinv j).1) fun l2 hl2 hc2 => ?_
      refine hcont l2 hl2 fun j => ?_
      rw [hc2, hc1]; exact ⟨(hinv j).1, rfl, (hinv j).2⟩
  | succ d ih =>
      intro k pre suf l hkd hl hinv ans hcont
      set inp := pre ++ (List.replicate (d + 1) true ++ [false]) ++ suf
      have hlen1 : pre.length + 1 ≤ inp.length := by simp [inp]; omega
      have ht : inp[pre.length]? = some true := by
        have h := getElem?_mid pre (true :: (List.replicate d true ++ [false])) suf (i := 0) (by simp)
        simp only [inp, List.replicate_succ, List.cons_append]; exact h
      refine psim_step (by simp) (size_le_of_bounds hl (by omega)) ?_
      dsimp only
      simp only [pathSumStep, ht, Dir.move, Nat.min_eq_right hlen1]
      set l1 := writeAt blankPSym l k { l.getD k blankPSym with inCoin := true, coin := false }
      have hl1 : l1.length ≤ B := writeAt_len_le _ hl (by omega)
      have hinv1 : ∀ j, (cellAt l1 j).atZero = decide (j = 0) ∧
          (cellAt l1 j).inCoin = decide (j < k + 1) ∧ (cellAt l1 j).coin = false ∧
          (cellAt l1 j).inAcc = false ∧ (cellAt l1 j).acc = false ∧
          (cellAt l1 j).inReg = false ∧ (cellAt l1 j).reg = false := fun j => by
        dsimp only [l1]; rw [cellAt_writeAt]
        by_cases hj : j = k
        · subst hj; have h0 := hinv j; simp only [Function.update_self, Nat.lt_succ_self, decide_true]
          exact ⟨h0.1, trivial, trivial, h0.2.2.2⟩
        · simp only [Function.update_of_ne hj]; have h0 := hinv j
          refine ⟨h0.1, ?_, h0.2.2⟩
          rw [h0.2.1]; by_cases hlt : j < k <;> simp [hlt, show j < k + 1 ↔ j < k by omega]
      have hx1 : ∀ j, (cellAt l1 j).xBit = (cellAt l j).xBit := fun j => by
        dsimp only [l1]; rw [cellAt_writeAt]
        by_cases hj : j = k <;> [ (subst hj; simp [cellAt]); simp [Function.update_of_ne hj] ]
      set p1 := pre ++ [true]
      have hinp2 : inp = p1 ++ (List.replicate d true ++ [false]) ++ suf := by
        simp [inp, p1, List.replicate_succ, List.append_assoc]
      have hp1 : p1.length = pre.length + 1 := by simp [p1]
      rw [hinp2, ← hp1]
      refine ih (k + 1) p1 suf l1 (by omega) hl1 hinv1 fun l2 hl2 hinv2 => ?_
      have hpos : p1.length + d + 1 = pre.length + (d + 1) + 1 := by simp [p1]; omega
      rw [hpos, ← hinp2]
      refine hcont l2 hl2 fun j => ?_
      have h2 := hinv2 j
      exact ⟨h2.1, h2.2.1.trans (hx1 j), h2.2.2⟩
private theorem initAcc_sim {B : ℕ} (A : ℕ) (hAB : A + 1 ≤ B) :
    ∀ (bs : List Bool) (k accSoFar : ℕ) (pre suf : Word) (l : List PSym), k + bs.length = A → l.length ≤ B →
      (∀ j, (cellAt l j).atZero = decide (j = 0) ∧ (cellAt l j).inAcc = decide (j < k) ∧
            (cellAt l j).acc = (decide (j < k) && accSoFar.testBit j) ∧
            (cellAt l j).inReg = false ∧ (cellAt l j).reg = false) →
      accSoFar < 2 ^ k →
      ∀ {ans : Bool}, (∀ l' : List PSym, l'.length ≤ B →
          (∀ j, (cellAt l' j).atZero = decide (j = 0) ∧ (cellAt l' j).xBit = (cellAt l j).xBit ∧
                (cellAt l' j).inCoin = (cellAt l j).inCoin ∧
                (cellAt l' j).coin = (cellAt l j).coin ∧
                (cellAt l' j).inAcc = decide (j < A) ∧
                (cellAt l' j).acc = (decide (j < A) &&
                  (accSoFar + 2 ^ k * bitsToNatLE bs).testBit j) ∧
                (cellAt l' j).inReg = false ∧ (cellAt l' j).reg = false) →
          DetSim pathSumTapeATM (pre ++ encHdrBits bs ++ suf) B
            ⟨.initReg, pre.length + (2 * bs.length + 1), 0, l'⟩ ans) →
        DetSim pathSumTapeATM (pre ++ encHdrBits bs ++ suf) B
          ⟨.initAcc0, pre.length, k, l⟩ ans := by
  intro bs
  induction bs with
  | nil =>
      intro k accSoFar pre suf l hkd hl hinv _ ans hcont
      have hk : k = A := by simp at hkd; omega
      subst k
      set inp := pre ++ encHdrBits [] ++ suf
      have hlen1 : pre.length + 1 ≤ inp.length := by simp [inp, encHdrBits]
      have hf : inp[pre.length]? = some false := by
        have h := getElem?_mid pre [false] suf (i := 0) (by decide)
        simp only [inp, encHdrBits]; exact h
      refine psim_step (by simp) (size_le_of_bounds hl hAB) ?_
      dsimp only
      simp only [pathSumStep, hf, Dir.move, Nat.min_eq_right hlen1]
      set l1 := writeAt blankPSym l A (l.getD A blankPSym)
      have hl1 : l1.length ≤ B := writeAt_len_le _ hl hAB
      have hc1 : cellAt l1 = cellAt l := cellAt_writeAt_self l (A)
      refine rewindW_sim .toInitReg (pre.length + 1) hlen1 A l1 hl1 hAB
        (fun j => by rw [hc1]; exact (hinv j).1) fun l2 hl2 hc2 => ?_
      refine hcont l2 hl2 fun j => ?_
      rw [hc2, hc1]; simpa [bitsToNatLE] using (hinv j)
  | cons b rest ih =>
      intro k accSoFar pre suf l hkd hl hinv hlt ans hcont
      set inp := pre ++ encHdrBits (b :: rest) ++ suf
      have hlen1 : pre.length + 1 ≤ inp.length := by simp [inp, encHdrBits]
      have hlen2 : pre.length + 1 + 1 ≤ inp.length := by simp [inp, encHdrBits]
      have ht : inp[pre.length]? = some true := by
        have h := getElem?_mid pre (true :: b :: encHdrBits rest) suf (i := 0) (by simp)
        simp only [inp, encHdrBits]; exact h
      have hb : inp[pre.length + 1]? = some b := by
        have h := getElem?_mid pre (true :: b :: encHdrBits rest) suf (i := 1) (by simp)
        simp only [inp, encHdrBits]; exact h
      refine psim_step (by simp) (size_le_of_bounds hl (by omega)) ?_
      dsimp only
      simp only [pathSumStep, ht, Dir.move, Nat.min_eq_right hlen1]
      set l1 := writeAt blankPSym l k (l.getD k blankPSym)
      have hl1 : l1.length ≤ B := writeAt_len_le _ hl (by omega)
      have hc1 : cellAt l1 = cellAt l := cellAt_writeAt_self l (k)
      refine psim_step (by simp) (size_le_of_bounds hl1 (by omega)) ?_
      dsimp only
      simp only [pathSumStep, hb, Dir.move, Nat.min_eq_right hlen2]
      set l2 := writeAt blankPSym l1 k { l1.getD k blankPSym with inAcc := true, acc := b }
      have hl2 : l2.length ≤ B := writeAt_len_le _ hl1 (by omega)
      let accNext := accSoFar + (if b then 2 ^ k else 0)
      have haccNext_lt : accNext < 2 ^ (k + 1) := by
        dsimp only [accNext]; rw [Nat.pow_succ']; cases b <;> simp <;> omega
      have haccNext_tb : ∀ j : ℕ, accNext.testBit j = if j = k then b else accSoFar.testBit j := by
        intro j
        have hfk : accSoFar.testBit k = false := Nat.testBit_lt_two_pow hlt
        cases b with
        | false =>
            simp only [accNext, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
            by_cases hjk : j = k
            · subst hjk; simp [hfk]
            · simp [hjk]
        | true =>
            simpa [accNext] using add_two_pow_testBit_of_false hfk j
      have hinv2 : ∀ j, (cellAt l2 j).atZero = decide (j = 0) ∧ (cellAt l2 j).inAcc = decide (j < k + 1) ∧
          (cellAt l2 j).acc = (decide (j < k + 1) && accNext.testBit j) ∧
          (cellAt l2 j).inReg = false ∧ (cellAt l2 j).reg = false := fun j => by
        dsimp only [l2]; rw [cellAt_writeAt]
        by_cases hj : j = k
        · subst hj; have h0 := hinv j
          simp only [Function.update_self, Nat.lt_succ_self, decide_true, Bool.true_and, haccNext_tb j, ↓reduceIte]
          rw [show (l1.getD j blankPSym) = cellAt l j from by change cellAt l1 j = cellAt l j; rw [hc1]]
          exact ⟨h0.1, trivial, trivial, h0.2.2.2⟩
        · simp only [Function.update_of_ne hj]; rw [hc1]; have h0 := hinv j
          refine ⟨h0.1, ?_, ?_, h0.2.2.2⟩
          · rw [h0.2.1]; by_cases hltj : j < k <;> simp [hltj, show j < k + 1 ↔ j < k by omega]
          · rw [h0.2.2.1, haccNext_tb j]
            simp only [hj, ↓reduceIte]
            by_cases hltj : j < k <;> simp [hltj, show j < k + 1 ↔ j < k by omega]
      have hpres2 : ∀ j, (cellAt l2 j).xBit = (cellAt l j).xBit ∧
          (cellAt l2 j).inCoin = (cellAt l j).inCoin ∧ (cellAt l2 j).coin = (cellAt l j).coin := by
        intro j; dsimp only [l2]; rw [cellAt_writeAt]
        by_cases hj : j = k
        · subst hj; simp only [Function.update_self]
          change (cellAt l1 j).xBit = _ ∧ (cellAt l1 j).inCoin = _ ∧ (cellAt l1 j).coin = _
          rw [hc1]; exact ⟨rfl, rfl, rfl⟩
        · simp [Function.update_of_ne hj, hc1]
      set p1 := pre ++ [true, b]
      have hinp2 : inp = p1 ++ encHdrBits rest ++ suf := by simp [inp, p1, encHdrBits, List.append_assoc]
      have hp1 : p1.length = pre.length + 1 + 1 := by simp [p1]
      rw [hinp2, ← hp1]
      refine ih (k + 1) accNext p1 suf l2 (by simp at hkd; omega) hl2 hinv2 haccNext_lt
        fun l3 hl3 hinv3 => ?_
      have hpos : p1.length + (2 * rest.length + 1) = pre.length + (2 * (b :: rest).length + 1) := by
        simp [p1]; omega
      have hval_eq : accNext + 2 ^ (k + 1) * bitsToNatLE rest = accSoFar + 2 ^ k * bitsToNatLE (b :: rest) := by
        dsimp only [accNext]; rw [bitsToNatLE, Nat.pow_succ']
        cases b <;> simp <;> ring
      rw [hpos, ← hinp2]
      refine hcont l3 hl3 fun j => ?_
      have h3 := hinv3 j; have hp := hpres2 j
      rw [hval_eq] at h3
      exact ⟨h3.1, h3.2.1.trans hp.1, h3.2.2.1.trans hp.2.1, h3.2.2.2.1.trans hp.2.2, h3.2.2.2.2⟩
private theorem initReg_sim {B : ℕ} (R : ℕ) (hRB : R + 1 ≤ B) :
    ∀ (d k : ℕ) (pre suf : Word) (l : List PSym), k + d = R → l.length ≤ B →
      (∀ j, (cellAt l j).atZero = decide (j = 0) ∧ (cellAt l j).inReg = decide (j < k) ∧ (cellAt l j).reg = false) →
      ∀ {ans : Bool}, (∀ l' : List PSym, l'.length ≤ B →
          (∀ j, (cellAt l' j).atZero = decide (j = 0) ∧ (cellAt l' j).xBit = (cellAt l j).xBit ∧
                (cellAt l' j).inCoin = (cellAt l j).inCoin ∧
                (cellAt l' j).coin = (cellAt l j).coin ∧
                (cellAt l' j).inAcc = (cellAt l j).inAcc ∧
                (cellAt l' j).acc = (cellAt l j).acc ∧
                (cellAt l' j).inReg = decide (j < R) ∧ (cellAt l' j).reg = false) →
          DetSim pathSumTapeATM (pre ++ (List.replicate d true ++ [false, false]) ++ suf) B
            ⟨.iterClearReg, pre.length + d + 2, 0, l'⟩ ans) →
        DetSim pathSumTapeATM (pre ++ (List.replicate d true ++ [false, false]) ++ suf) B
          ⟨.initReg, pre.length, k, l⟩ ans := by
  intro d
  induction d with
  | zero =>
      intro k pre suf l hkd hl hinv ans hcont
      have hk : k = R := by omega
      subst k
      set inp := pre ++ (List.replicate 0 true ++ [false, false]) ++ suf
      have hlen1 : pre.length + 1 ≤ inp.length := by simp [inp]
      have hlen2 : pre.length + 1 + 1 ≤ inp.length := by simp [inp]
      have hf0 : inp[pre.length]? = some false := by
        have h := getElem?_mid pre [false, false] suf (i := 0) (by decide)
        simp only [inp, List.replicate_zero, List.nil_append]; exact h
      have hf1 : inp[pre.length + 1]? = some false := by
        have h := getElem?_mid pre [false, false] suf (i := 1) (by decide)
        simp only [inp, List.replicate_zero, List.nil_append]; exact h
      refine psim_step (by simp) (size_le_of_bounds hl hRB) ?_
      dsimp only
      simp only [pathSumStep, hf0, Dir.move, Nat.min_eq_right hlen1]
      set l1 := writeAt blankPSym l R (l.getD R blankPSym)
      have hl1 : l1.length ≤ B := writeAt_len_le _ hl hRB
      have hc1 : cellAt l1 = cellAt l := cellAt_writeAt_self l (R)
      refine psim_step (by simp) (size_le_of_bounds hl1 hRB) ?_
      dsimp only
      simp only [pathSumStep, hf1, Dir.move, Nat.min_eq_right hlen2]
      set l2 := writeAt blankPSym l1 R (l1.getD R blankPSym)
      have hl2 : l2.length ≤ B := writeAt_len_le _ hl1 hRB
      have hc2 : cellAt l2 = cellAt l := (cellAt_writeAt_self l1 (R)).trans hc1
      have hpos : pre.length + 1 + 1 = pre.length + 0 + 2 := by omega
      rw [hpos]
      refine rewindW_sim .toIterClear (pre.length + 0 + 2) (by omega) R l2 hl2 hRB
        (fun j => by rw [hc2]; exact (hinv j).1) fun l3 hl3 hc3 => ?_
      refine hcont l3 hl3 fun j => ?_
      rw [hc3, hc2]
      exact ⟨(hinv j).1, rfl, rfl, rfl, rfl, rfl, (hinv j).2⟩
  | succ d ih =>
      intro k pre suf l hkd hl hinv ans hcont
      set inp := pre ++ (List.replicate (d + 1) true ++ [false, false]) ++ suf
      have hlen1 : pre.length + 1 ≤ inp.length := by simp [inp]; omega
      have ht : inp[pre.length]? = some true := by
        have h := getElem?_mid pre (true :: (List.replicate d true ++ [false, false])) suf (i := 0)
          (by simp)
        simp only [inp, List.replicate_succ, List.cons_append]; exact h
      refine psim_step (by simp) (size_le_of_bounds hl (by omega)) ?_
      dsimp only
      simp only [pathSumStep, ht, Dir.move, Nat.min_eq_right hlen1]
      set l1 := writeAt blankPSym l k { l.getD k blankPSym with inReg := true, reg := false }
      have hl1 : l1.length ≤ B := writeAt_len_le _ hl (by omega)
      have hinv1 : ∀ j, (cellAt l1 j).atZero = decide (j = 0) ∧
          (cellAt l1 j).inReg = decide (j < k + 1) ∧ (cellAt l1 j).reg = false := fun j => by
        dsimp only [l1]; rw [cellAt_writeAt]
        by_cases hj : j = k
        · subst hj; have h0 := hinv j
          simp only [Function.update_self, Nat.lt_succ_self, decide_true]
          exact ⟨h0.1, trivial, trivial⟩
        · simp only [Function.update_of_ne hj]; have h0 := hinv j
          refine ⟨h0.1, ?_, h0.2.2⟩
          rw [h0.2.1]; by_cases hlt : j < k <;> simp [hlt, show j < k + 1 ↔ j < k by omega]
      have hpres1 : ∀ j, (cellAt l1 j).xBit = (cellAt l j).xBit ∧
          (cellAt l1 j).inCoin = (cellAt l j).inCoin ∧ (cellAt l1 j).coin = (cellAt l j).coin ∧
          (cellAt l1 j).inAcc = (cellAt l j).inAcc ∧ (cellAt l1 j).acc = (cellAt l j).acc := by
        intro j; dsimp only [l1]; rw [cellAt_writeAt]
        by_cases hj : j = k
        · subst hj; simp [cellAt]
        · simp [Function.update_of_ne hj]
      set p1 := pre ++ [true]
      have hinp2 : inp = p1 ++ (List.replicate d true ++ [false, false]) ++ suf := by
        simp [inp, p1, List.replicate_succ, List.append_assoc]
      have hp1 : p1.length = pre.length + 1 := by simp [p1]
      rw [hinp2, ← hp1]
      refine ih (k + 1) p1 suf l1 (by omega) hl1 hinv1 fun l2 hl2 hinv2 => ?_
      have hpos : p1.length + d + 2 = pre.length + (d + 1) + 2 := by simp [p1]; omega
      rw [hpos, ← hinp2]
      refine hcont l2 hl2 fun j => ?_
      have h2 := hinv2 j; have hp := hpres1 j
      exact ⟨h2.1, h2.2.1.trans hp.1, h2.2.2.1.trans hp.2.1, h2.2.2.2.1.trans hp.2.2.1,
        h2.2.2.2.2.1.trans hp.2.2.2.1, h2.2.2.2.2.2.1.trans hp.2.2.2.2, h2.2.2.2.2.2.2⟩

/-- End-to-end simulation of `pathSumTapeATM` on `pairWord x (encodeRegJob J)` matching
`evalRegJob J x` within work space `J.spaceBound x.length`. -/
theorem pathSumTapeATM_simulates_evalRegJob {J : RegJob} {x : Word} (hwf : J.WellFormed x.length) :
    let inp := PNP.BFP05RandomizedAndPromiseModelCore.pairWord x (encodeRegJob J)
    (∃ t, (pathSumTapeATM.toATM inp).HaltsIn t pathSumTapeATM.init) ∧
    (pathSumTapeATM.toATM inp).SpaceBound TCfg.size (J.spaceBound x.length) pathSumTapeATM.init ∧
    ((pathSumTapeATM.toATM inp).Accepts pathSumTapeATM.init ↔ evalRegJob J x = true) := by
  intro inp
  change DetSim pathSumTapeATM inp (J.spaceBound x.length) pathSumTapeATM.init (evalRegJob J x)
  rcases hwf with ⟨hA_eq, hInitLen, hInitLt, hR2, hProgWS⟩
  have hwf_full : J.WellFormed x.length := ⟨hA_eq, hInitLen, hInitLt, hR2, hProgWS⟩
  have hB1 : 1 ≤ J.spaceBound x.length := by unfold RegJob.spaceBound; omega
  have hxB : x.length + 1 ≤ J.spaceBound x.length := by unfold RegJob.spaceBound; omega
  have hCB : J.numCoins + 1 ≤ J.spaceBound x.length := by unfold RegJob.spaceBound; omega
  have hAB : J.accWidth + 1 ≤ J.spaceBound x.length := by unfold RegJob.spaceBound; omega
  have hRB : J.regWidth + 1 ≤ J.spaceBound x.length := by unfold RegJob.spaceBound; omega
  refine psim_step (by simp [TapeATM.init, pathSumTapeATM])
    (by simp [TapeATM.init, TCfg.size]; exact hB1) ?_
  dsimp only [TapeATM.init, pathSumTapeATM]
  simp only [pathSumStep, Dir.move, Nat.min_zero]
  set l0 := writeAt blankPSym [] 0 { ([] : List PSym).getD 0 blankPSym with atZero := true }
  have hl0 : l0.length ≤ J.spaceBound x.length := by simp [l0, writeAt_length]; exact hB1
  have hinv0 : ∀ j, (cellAt l0 j).atZero = decide (j = 0) ∧
      (cellAt l0 j).xBit = (if j < 0 then x.getD j false else false) ∧
      (cellAt l0 j).inCoin = false ∧ (cellAt l0 j).coin = false ∧
      (cellAt l0 j).inAcc = false ∧ (cellAt l0 j).acc = false ∧
      (cellAt l0 j).inReg = false ∧ (cellAt l0 j).reg = false := fun j => by
    dsimp only [l0]; rw [cellAt_writeAt]
    by_cases hj : j = 0
    · subst hj; simp [blankPSym]
    · simp [cellAt, blankPSym, hj]
  refine copyX_sim x (encodeRegJob J) hxB x.length 0 l0 (by omega) hl0 hinv0 fun l1 hl1 hinv1 => ?_
  set pre1 := PNP.BFP05RandomizedAndPromiseModelCore.doubleBits x ++ [false, true]
  have hpre1_len : pre1.length = 2 * x.length + 2 := by
    simp [pre1, PNP.BFP05RandomizedAndPromiseModelCore.doubleBits_length]
  have hinp1 : PNP.BFP05RandomizedAndPromiseModelCore.pairWord x (encodeRegJob J) =
      pre1 ++ (List.replicate J.numCoins true ++ [false]) ++
      (encHdrBits J.initAcc ++ List.replicate J.regWidth true ++ [false, false] ++ encodeProg J.prog) := by
    simp [pre1, PNP.BFP05RandomizedAndPromiseModelCore.pairWord, encodeRegJob, List.append_assoc]
  rw [hinp1, ← hpre1_len]
  refine initCoins_sim J.numCoins hCB J.numCoins 0 pre1 _ l1 (by omega) hl1
    (fun j => ⟨(hinv1 j).1, by simp [(hinv1 j).2.2.1], (hinv1 j).2.2.2⟩) fun l2 hl2 hinv2 => ?_
  set pre2 := pre1 ++ (List.replicate J.numCoins true ++ [false])
  have hpre2_len : pre2.length = pre1.length + J.numCoins + 1 := by simp [pre2]; omega
  have hinp2 : pre1 ++ (List.replicate J.numCoins true ++ [false]) ++
        (encHdrBits J.initAcc ++ List.replicate J.regWidth true ++ [false, false] ++ encodeProg J.prog) =
      pre2 ++ encHdrBits J.initAcc ++ (List.replicate J.regWidth true ++ [false, false] ++ encodeProg J.prog) := by
    simp [pre2, List.append_assoc]
  rw [hinp2, ← hpre2_len]
  refine initAcc_sim J.accWidth hAB J.initAcc 0 0 pre2 _ l2 (by omega) hl2
    (fun j => ⟨(hinv2 j).1, by simp [(hinv2 j).2.2.2.2.1], by simp [(hinv2 j).2.2.2.2.2.1], (hinv2 j).2.2.2.2.2.2⟩)
    (by norm_num) fun l3 hl3 hinv3 => ?_
  set pre3 := pre2 ++ encHdrBits J.initAcc
  have hpre3_len : pre3.length = pre2.length + (2 * J.initAcc.length + 1) := by simp [pre3]
  have hinp3 : pre2 ++ encHdrBits J.initAcc ++
        (List.replicate J.regWidth true ++ [false, false] ++ encodeProg J.prog) =
      pre3 ++ (List.replicate J.regWidth true ++ [false, false]) ++ encodeProg J.prog := by
    simp [pre3, List.append_assoc]
  rw [hinp3, ← hpre3_len]
  refine initReg_sim J.regWidth hRB J.regWidth 0 pre3 (encodeProg J.prog) l3 (by omega) hl3
    (fun j => ⟨(hinv3 j).1, by simp [(hinv3 j).2.2.2.2.2.2.1], (hinv3 j).2.2.2.2.2.2.2⟩)
    fun l4 hl4 hinv4 => ?_
  set pre4 := pre3 ++ (List.replicate J.regWidth true ++ [false, false])
  have hpre4_len : pre4.length = pre3.length + J.regWidth + 2 := by simp [pre4]; omega
  have hinp4 : pre3 ++ (List.replicate J.regWidth true ++ [false, false]) ++ encodeProg J.prog =
      pre4 ++ encodeProg J.prog := by simp [pre4]
  have hpre4_ge : 2 ≤ pre4.length := by omega
  have hpre4_f1 : pre4[pre4.length - 2]? = some false := by
    have hsplit : pre4 = (pre3 ++ List.replicate J.regWidth true) ++ [false, false] ++ [] := by
      simp [pre4, List.append_assoc]
    have hpos : pre4.length - 2 = (pre3 ++ List.replicate J.regWidth true).length + 0 := by simp [pre4]; omega
    rw [hpos, hsplit]
    exact getElem?_mid _ [false, false] [] (i := 0) (by decide)
  have hpre4_f2 : pre4[pre4.length - 1]? = some false := by
    have hsplit : pre4 = (pre3 ++ List.replicate J.regWidth true) ++ [false, false] ++ [] := by
      simp [pre4, List.append_assoc]
    have hpos : pre4.length - 1 = (pre3 ++ List.replicate J.regWidth true).length + 1 := by simp [pre4]; omega
    rw [hpos, hsplit]
    exact getElem?_mid _ [false, false] [] (i := 1) (by decide)
  have hinv4_wt : WorkTapeInv J x 0 (bitsToNatLE J.initAcc) (fun _ => false) l4 := by
    refine ⟨hl4, fun j => ?_⟩
    have h4 := hinv4 j; have h3 := hinv3 j; have h2 := hinv2 j; have h1 := hinv1 j
    refine ⟨h4.1, h4.2.1.trans (h3.2.1.trans (h2.2.1.trans h1.2.1)), h4.2.2.1.trans (h3.2.2.1.trans h2.2.2.1), ?_,
      h4.2.2.2.2.1.trans h3.2.2.2.2.1, ?_, h4.2.2.2.2.2.2.1, h4.2.2.2.2.2.2.2⟩
    · rw [h4.2.2.2.1, h3.2.2.2.1, h2.2.2.2.1]; simp
    · rw [h4.2.2.2.2.2.1, h3.2.2.2.2.2.1]; simp
  rw [hinp4, ← hpre4_len]
  exact iterLoop_sim hwf_full pre4 hpre4_ge hpre4_f1 hpre4_f2 (2 ^ J.numCoins) 0
    (bitsToNatLE J.initAcc) (fun _ => false) l4 (Nat.one_le_two_pow) (by omega)
    (fun _ _ => rfl) hinv4_wt

/-- **Master Exact-Integer Path-Sum `TapeATM` Compiler (`evalRegJob_inClockedPSPACEPoly`):**
Any language `L` decided by a polynomial-size, polynomial-space family `J : ℕ → RegJob` belongs to
the uniform clocked `InClockedPSPACEPoly` class via `pathSumTapeATM` transported onto
`CanonicalTapeATM`. -/
theorem evalRegJob_inClockedPSPACEPoly {L : Word → Bool} (J : ℕ → RegJob)
    (hValid : ∀ n, (J n).WellFormed n)
    (hAdvPoly : PolyBounded (fun n => (encodeRegJob (J n)).length))
    (hSpacePoly : PolyBounded (fun n => (J n).spaceBound n))
    (hCorrect : ∀ x : Word, evalRegJob (J x.length) x = L x) :
    InClockedPSPACEPoly L := by
  let eQ : PState ≃ Fin (Fintype.card PState) := Fintype.equivFin PState
  let eΓ : PSym ≃ Fin (Fintype.card PSym) := Fintype.equivFin PSym
  let C : CanonicalTapeATM :=
    ⟨Fintype.card PState, Fintype.card PSym, Fintype.card_pos_iff.mpr ⟨.initZero⟩,
     Fintype.card_pos_iff.mpr ⟨blankPSym⟩, transportTapeATM eQ eΓ pathSumTapeATM⟩
  refine ⟨C, fun n => encodeRegJob (J n), fun n => (J n).spaceBound n,
    (tapeATM_transport_equiv eQ eΓ pathSumTapeATM []).1 pathSumTapeATM_isDet,
    hAdvPoly, hSpacePoly, fun x => ?_⟩
  let inp := PNP.BFP05RandomizedAndPromiseModelCore.pairWord x (encodeRegJob (J x.length))
  obtain ⟨_, hTH, hTS, hTA⟩ := tapeATM_transport_equiv eQ eΓ pathSumTapeATM inp
  obtain ⟨⟨t, ht⟩, hSB, hAcc⟩ := pathSumTapeATM_simulates_evalRegJob (hValid x.length) (x := x)
  have hinit : C.machine.init = transportTCfg eQ eΓ pathSumTapeATM.init := rfl
  refine ⟨⟨t, ?_⟩, ?_, ?_⟩
  · rw [hinit]; exact (hTH t pathSumTapeATM.init).mp ht
  · rw [hinit]; exact (hTS ((J x.length).spaceBound x.length) pathSumTapeATM.init).mp hSB
  · rw [hinit, ← hCorrect x]; exact (hTA pathSumTapeATM.init).symm.trans hAcc



/-! ## Section 3: `PolyBounded` Closure Utilities & Reusable Register-Program Builders -/
/-- Monotonicity of `PolyBounded`. -/
theorem pb_mono {f g : ℕ → ℕ} (hle : ∀ n, f n ≤ g n) (hg : PolyBounded g) : PolyBounded f :=
  let ⟨k, hk⟩ := hg; ⟨k, fun n => (hle n).trans (hk n)⟩
/-- Constant functions are `PolyBounded`. -/
theorem pb_const (c : ℕ) : PolyBounded (fun _ => c) := ⟨c, fun _ => by dsimp only; omega⟩
/-- Identity function is `PolyBounded`. -/
theorem pb_id : PolyBounded (fun n => n) := ⟨1, fun n => by simp⟩
/-- Sum of two `PolyBounded` functions is `PolyBounded`. -/
theorem pb_add {f g : ℕ → ℕ} (hf : PolyBounded f) (hg : PolyBounded g) :
    PolyBounded (fun n => f n + g n) := by
  rcases hf with ⟨a, ha⟩; rcases hg with ⟨b, hb⟩
  let k := max a b + 1 + (a + b + 2)
  refine ⟨k, fun n => ?_⟩
  have h1 := ha n; have h2 := hb n
  by_cases hn : n ≤ 1
  · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hn with rfl | rfl
    · have h0a : 0 ^ a ≤ 1 := by cases a <;> simp
      have h0b : 0 ^ b ≤ 1 := by cases b <;> simp
      have h0k : 0 ^ k = 0 := Nat.zero_pow (by dsimp [k]; omega)
      dsimp only at ⊢; rw [h0k]; dsimp only [k]; omega
    · simp only [one_pow] at h1 h2 ⊢; dsimp only [k]; omega
  · have hn2 : 2 ≤ n := by omega
    have hp1 : n ^ a ≤ n ^ max a b := Nat.pow_le_pow_right (by omega) (le_max_left _ _)
    have hp2 : n ^ b ≤ n ^ max a b := Nat.pow_le_pow_right (by omega) (le_max_right _ _)
    have hsum : n ^ a + n ^ b ≤ n ^ (max a b + 1) := by
      calc n ^ a + n ^ b ≤ 2 * n ^ max a b := by omega
        _ ≤ n * n ^ max a b := Nat.mul_le_mul_right _ hn2
        _ = n ^ (max a b + 1) := by rw [pow_succ, mul_comm]
    have hpow : n ^ (max a b + 1) ≤ n ^ k := Nat.pow_le_pow_right (by omega) (by dsimp [k]; omega)
    dsimp only [k] at hpow ⊢; omega
/-- Product of two `PolyBounded` functions is `PolyBounded`. -/
theorem pb_mul {f g : ℕ → ℕ} (hf : PolyBounded f) (hg : PolyBounded g) :
    PolyBounded (fun n => f n * g n) := by
  rcases hf with ⟨a, ha⟩; rcases hg with ⟨b, hb⟩
  let C := (a + 1) * (b + 1)
  let k := a + b + C + 2
  refine ⟨k, fun n => ?_⟩
  have h1 := ha n; have h2 := hb n
  by_cases hn : n ≤ 1
  · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hn with rfl | rfl
    · have h0a : 0 ^ a ≤ 1 := by cases a <;> simp
      have h0b : 0 ^ b ≤ 1 := by cases b <;> simp
      have h0k : 0 ^ k = 0 := Nat.zero_pow (by dsimp [k]; omega)
      have hprod : f 0 * g 0 ≤ C := by
        calc f 0 * g 0 ≤ (a + 1) * (b + 1) := Nat.mul_le_mul (by omega) (by omega)
          _ = C := rfl
      dsimp only at ⊢; rw [h0k]; dsimp only [k]; omega
    · simp only [one_pow] at h1 h2 ⊢
      have hprod : f 1 * g 1 ≤ C := Nat.mul_le_mul (by omega) (by omega)
      dsimp only [k] at ⊢; omega
  · have hn2 : 2 ≤ n := by omega
    have hfa : f n ≤ (a + 1) * n ^ a := by
      have : 1 ≤ n ^ a := Nat.one_le_pow _ _ (by omega)
      have : a ≤ a * n ^ a := Nat.le_mul_of_pos_right a this
      rw [Nat.add_mul, Nat.one_mul]; omega
    have hgb : g n ≤ (b + 1) * n ^ b := by
      have : 1 ≤ n ^ b := Nat.one_le_pow _ _ (by omega)
      have : b ≤ b * n ^ b := Nat.le_mul_of_pos_right b this
      rw [Nat.add_mul, Nat.one_mul]; omega
    have hC_le : C ≤ n ^ C := (Nat.lt_two_pow_self (n := C)).le.trans (Nat.pow_le_pow_left hn2 C)
    have hmul : f n * g n ≤ n ^ (a + b + C) := by
      calc f n * g n ≤ ((a + 1) * n ^ a) * ((b + 1) * n ^ b) := Nat.mul_le_mul hfa hgb
        _ = C * (n ^ a * n ^ b) := by dsimp [C]; ring
        _ = C * n ^ (a + b) := by rw [← pow_add]
        _ ≤ n ^ C * n ^ (a + b) := Nat.mul_le_mul_right _ hC_le
        _ = n ^ (a + b + C) := by rw [← pow_add, Nat.add_comm]
    have hpow : n ^ (a + b + C) ≤ n ^ k := Nat.pow_le_pow_right (by omega) (by dsimp [k]; omega)
    exact (hmul.trans hpow).trans (Nat.le_add_right _ _)
/-- Any `c * (n + 1) ^ d` bound is `PolyBounded`. -/
theorem pb_of_mul_pow (c d : ℕ) : PolyBounded (fun n => c * (n + 1) ^ d) := by
  have h1 : PolyBounded (fun n => n + 1) := pb_add pb_id (pb_const 1)
  have hpow : ∀ e : ℕ, PolyBounded (fun n => (n + 1) ^ e) := fun e => by
    induction e with
    | zero => simpa using pb_const 1
    | succ e ih =>
        simpa [pow_succ] using pb_mul ih h1
  exact pb_mul (pb_const c) (hpow d)
/-- Polynomial length bound for `encodeRegJob (J n)`. -/
theorem pb_regJob_encode {J : ℕ → RegJob} (hValid : ∀ n, (J n).WellFormed n)
    (hC : PolyBounded (fun n => (J n).numCoins))
    (hR : PolyBounded (fun n => (J n).regWidth))
    (hP : PolyBounded (fun n => (J n).prog.length)) :
    PolyBounded (fun n => (encodeRegJob (J n)).length) := by
  have hA : PolyBounded (fun n => (J n).accWidth) :=
    pb_mono (fun n => by have := (hValid n).1; omega) (pb_add hC (pb_const 2))
  have hlin : PolyBounded (fun n => (J n).numCoins + 2 * (J n).accWidth + (J n).regWidth + 6) :=
    pb_add (pb_add (pb_add hC (pb_mul (pb_const 2) hA)) hR) (pb_const 6)
  have hper : PolyBounded (fun n => 6 * (n + (J n).numCoins + (J n).regWidth) + 12) :=
    pb_add (pb_mul (pb_const 6) (pb_add (pb_add pb_id hC) hR)) (pb_const 12)
  exact pb_mono (fun n => encodeRegJob_length_le (hValid n)) (pb_add hlin (pb_mul hP hper))
/-- Polynomial space bound for `(J n).spaceBound n`. -/
theorem pb_regJob_space {J : ℕ → RegJob} (hValid : ∀ n, (J n).WellFormed n)
    (hC : PolyBounded (fun n => (J n).numCoins))
    (hR : PolyBounded (fun n => (J n).regWidth)) :
    PolyBounded (fun n => (J n).spaceBound n) := by
  have hA : PolyBounded (fun n => (J n).accWidth) :=
    pb_mono (fun n => by have := (hValid n).1; omega) (pb_add hC (pb_const 2))
  exact pb_add (pb_add (pb_add (pb_add pb_id hC) hA) hR) (pb_const 4)
/-- Express `sumPathTerms` as a finite sum over `Fin k`. -/
theorem sumPathTerms_eq_fin_sum (J : RegJob) (x : Word) :
    ∀ (k s : ℕ), sumPathTerms J x s k =
        ∑ i : Fin k,
          let finReg := evalRegProg (fun j => x.getD j false) (fun j => (s + i.val).testBit j)
            J.prog (fun _ => false)
          pathTerm (finReg 0) (finReg 1)
  | 0, _ => by simp [sumPathTerms]
  | k + 1, s => by
      rw [sumPathTerms, Fin.sum_univ_succ, sumPathTerms_eq_fin_sum J x k (s + 1)]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      have heq : s + 1 + i.val = s + (i.val + 1) := by omega
      simp [heq]

/-- Load `len` consecutive input bits `x[0 .. len - 1]` into registers `off .. off + len - 1`. -/
def loadRangeInput (off len : ℕ) : List RegOp := (List.range len).map fun i => .loadInput i (off + i)
/-- Exact register semantics of `loadRangeInput`. -/
theorem loadRangeInput_spec (xBit coinBit : ℕ → Bool) (off len : ℕ) (rf : ℕ → Bool) :
    ∀ j : ℕ, evalRegProg xBit coinBit (loadRangeInput off len) rf j =
      if off ≤ j ∧ j < off + len then xBit (j - off) else rf j := by
  induction len with
  | zero => intro j; simp [loadRangeInput]
  | succ len ih =>
      intro j
      unfold loadRangeInput
      rw [List.range_succ, List.map_append, List.map_singleton, evalRegProg_append,
        evalRegProg_cons, evalRegProg_nil, evalRegOp]
      change Function.update (evalRegProg xBit coinBit (loadRangeInput off len) rf)
        (off + len) (xBit len) j = _
      by_cases hj : j = off + len
      · subst hj; simp
      · rw [Function.update_of_ne hj, ih j]
        by_cases h1 : off ≤ j ∧ j < off + len
        · simp [h1, show j < off + (len + 1) by omega]
        · simp [h1, show ¬ (off ≤ j ∧ j < off + (len + 1)) by omega]

/-- Load constant word `w` into initially-zero registers `off .. off + w.length - 1`. -/
def loadConstWord (off : ℕ) (w : Word) : List RegOp :=
  (List.range w.length).flatMap fun i => if w.getD i false then [.flip (off + i)] else []
/-- Length bound for `loadConstWord`. -/
theorem loadConstWord_length_le (off : ℕ) (w : Word) :
    (loadConstWord off w).length ≤ w.length := by
  have haux : ∀ k : ℕ, ((List.range k).flatMap fun i =>
      if w.getD i false then [RegOp.flip (off + i)] else []).length ≤ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
        rw [List.range_succ, List.flatMap_append, List.length_append, List.flatMap_singleton]
        split_ifs <;> simp only [List.length_cons, List.length_nil] <;> omega
  exact haux w.length
/-- Exact register semantics of `loadConstWord`. -/
theorem loadConstWord_spec (xBit coinBit : ℕ → Bool) (off : ℕ) (w : Word) (rf : ℕ → Bool) :
    ∀ j : ℕ, evalRegProg xBit coinBit (loadConstWord off w) rf j =
      if off ≤ j ∧ j < off + w.length then rf j ^^ w.getD (j - off) false else rf j := by
  have haux : ∀ k : ℕ, ∀ j : ℕ, evalRegProg xBit coinBit ((List.range k).flatMap fun i =>
        if w.getD i false then [.flip (off + i)] else []) rf j =
      if off ≤ j ∧ j < off + k then rf j ^^ w.getD (j - off) false else rf j := by
    intro k
    induction k with
    | zero => intro j; simp
    | succ k ih =>
        intro j
        rw [List.range_succ, List.flatMap_append, evalRegProg_append, List.flatMap_singleton]
        cases hw : w.getD k false with
        | false =>
            simp only [Bool.false_eq_true, ↓reduceIte, evalRegProg_nil, ih j]
            by_cases hj : j = off + k
            · subst hj
              simp only [Nat.le_add_right, lt_irrefl, and_false, ↓reduceIte,
                show off + k < off + (k + 1) by omega, and_true, Nat.add_sub_cancel_left, hw,
                Bool.xor_false]
            · by_cases h1 : off ≤ j ∧ j < off + k
              · simp [h1, show j < off + (k + 1) by omega]
              · simp [h1, show ¬ (off ≤ j ∧ j < off + (k + 1)) by omega]
        | true =>
            simp only [↓reduceIte, evalRegProg_cons, evalRegProg_nil, evalRegOp]
            by_cases hj : j = off + k
            · subst hj
              simp only [Function.update_self, ih (off + k), Nat.le_add_right, lt_irrefl, and_false,
                ↓reduceIte, show off + k < off + (k + 1) by omega, and_true,
                Nat.add_sub_cancel_left, hw, Bool.xor_true]
            · rw [Function.update_of_ne hj, ih j]
              by_cases h1 : off ≤ j ∧ j < off + k
              · simp [h1, show j < off + (k + 1) by omega]
              · simp [h1, show ¬ (off ≤ j ∧ j < off + (k + 1)) by omega]
  exact haux w.length

/-- Load `len` consecutive coin bits `coin[cOff .. cOff + len - 1]` into registers
`rOff .. rOff + len - 1`. -/
def loadRangeCoin (cOff rOff len : ℕ) : List RegOp :=
  (List.range len).map fun i => .loadCoin (cOff + i) (rOff + i)
/-- Exact register semantics of `loadRangeCoin`. -/
theorem loadRangeCoin_spec (xBit coinBit : ℕ → Bool) (cOff rOff len : ℕ) (rf : ℕ → Bool) :
    ∀ j : ℕ, evalRegProg xBit coinBit (loadRangeCoin cOff rOff len) rf j =
      if rOff ≤ j ∧ j < rOff + len then coinBit (cOff + (j - rOff)) else rf j := by
  induction len with
  | zero => intro j; simp [loadRangeCoin]
  | succ len ih =>
      intro j
      unfold loadRangeCoin
      rw [List.range_succ, List.map_append, List.map_singleton, evalRegProg_append,
        evalRegProg_cons, evalRegProg_nil, evalRegOp]
      change Function.update (evalRegProg xBit coinBit (loadRangeCoin cOff rOff len) rf)
        (rOff + len) (coinBit (cOff + len)) j = _
      by_cases hj : j = rOff + len
      · subst hj; simp
      · rw [Function.update_of_ne hj, ih j]
        by_cases h1 : rOff ≤ j ∧ j < rOff + len
        · simp [h1, show j < rOff + (len + 1) by omega]
        · simp [h1, show ¬ (rOff ≤ j ∧ j < rOff + (len + 1)) by omega]

/-- Clear `len` consecutive registers `off .. off + len - 1` to `false`. -/
def clearRange (off len : ℕ) : List RegOp := (List.range len).map fun i => .setZero (off + i)

/-- Exact register semantics of `clearRange`. -/
theorem clearRange_spec (xBit coinBit : ℕ → Bool) (off len : ℕ) (rf : ℕ → Bool) :
    evalRegProg xBit coinBit (clearRange off len) rf =
      fun j => if off ≤ j ∧ j < off + len then false else rf j := by
  induction len with
  | zero =>
      funext j
      simp only [clearRange, List.range_zero, List.map_nil, evalRegProg_nil, add_zero,
        show ¬ (off ≤ j ∧ j < off) by omega, ↓reduceIte]
  | succ len ih =>
      unfold clearRange
      rw [List.range_succ, List.map_append, List.map_singleton, evalRegProg_append,
        evalRegProg_cons, evalRegProg_nil, evalRegOp]
      change Function.update (evalRegProg xBit coinBit (clearRange off len) rf) (off + len) false = _
      rw [ih]; funext j; by_cases hj : j = off + len
      · subst hj; simp
      · simp only [Function.update_of_ne hj]; by_cases hlt : off ≤ j ∧ j < off + len
        · simp [hlt, show j < off + (len + 1) by omega]
        · simp [hlt, show ¬ (off ≤ j ∧ j < off + (len + 1)) by omega]

end PNP.ClockedPathSumTapeATMCore
