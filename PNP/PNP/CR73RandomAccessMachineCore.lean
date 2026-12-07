/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Nat.Size
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Cook–Reckhow Random Access Machines, Cost Models, and Turing Machines (Part I)

This module defines the foundational machine models and bit-length invariants underlying
Stephen A. Cook and Robert A. Reckhow, *Time bounded random access machines*, Journal of Computer
and System Sciences **7**(4):354–375 (August 1973), `doi:10.1016/s0022-0000(73)80029-7`.

## Main Definitions and Results

1. **Signed Binary Bit-Length (`bitLen`):**
   `bitLen x = max 1 (Nat.size x.natAbs + 1)` measures the binary representation length of an
   integer `x : ℤ` (sign bit plus magnitude bits, always at least `1`). We establish tight
   growth bounds under addition (`bitLen_add_le`), subtraction (`bitLen_sub_le`), multiplication
   (`bitLen_mul_le`), and powers of two (`bitLen_two_pow`).
2. **Concrete Cook–Reckhow RAM (`CRInstr`, `CRProgram`, `CRState`, `ramStep`, `ramRun`):**
   A deterministic register machine over unbounded integer registers `reg : ℕ → ℤ` with direct
   and indirect loads/stores (`loadImm`, `load`, `store`, `loadInd`, `storeInd`), arithmetic
   (`add`, `sub`, plus the optional `mul` extension used in the unit-cost sharpness contrast),
   conditional/unconditional branching (`jz`, `jmp`), and explicit `halt`.
3. **Unit Cost vs. Logarithmic Cost (`runUnitCost`, `runLogCost`, `totalLogCost`):**
   We formalize both the unit cost model (`1` per executed instruction) and Cook–Reckhow's
   logarithmic cost model (sum of operand and address bit-lengths per instruction), and prove:
   - `unit_add_sub_bitlen_linear`: under `ADD`/`SUB`-only RAMs, every register's `bitLen` grows
     by at most `+1` per unit step (`bitLen (reg i) ≤ M₀ + t`);
   - `unit_add_sub_logCost_quadratic`: total logarithmic cost after `t` unit steps of an
     `ADD`/`SUB`-only RAM is `O((t + |x|)²)`;
   - `assocLookup_activeMem` and `active_memory_bits_le_logCost`: the sparse `(address, value)`
     write log faithfully represents `reg` at every step and has total bit-length bounded by
     `totalLogCost`.
4. **Concrete Multi-Tape and Single-Tape Deterministic Turing Machines (`CRMultiTM`, `CRSingleTM`):**
   Finite-state, finite-alphabet `k`-tape Turing machines over two-way infinite tapes (`Tape Γ`)
   with exact step counting (`tmSteps`), space span (`Tape.span`), and a canonical little-endian
   binary tape encoding (`TapeSym`, `encNat`, `encInt`, `encMem`) for compositional simulation
   subroutines in downstream modules.
-/

namespace PNP.CR73RandomAccessMachineCore

/-! ## Section 1: Integer Bit-Length and Growth Inequalities -/

/-- Binary bit-length of an integer `x : ℤ`: sign bit plus `Nat.size |x|`, always at least `1`.
Matches Cook–Reckhow's logarithmic cost measure `max 1 (Nat.size |x| + 1)`. -/
def bitLen (x : ℤ) : ℕ :=
  max 1 (Nat.size x.natAbs + 1)

/-- Since `Nat.size |x| + 1 ≥ 1`, `bitLen x` simplifies directly to `Nat.size x.natAbs + 1`. -/
@[simp] theorem bitLen_eq (x : ℤ) : bitLen x = Nat.size x.natAbs + 1 := by
  unfold bitLen
  omega

/-- Every integer has positive bit-length (`1 ≤ bitLen x`). -/
theorem bitLen_pos (x : ℤ) : 1 ≤ bitLen x := by
  rw [bitLen_eq]
  omega

/-- The bit-length of `0` is `1`. -/
@[simp] theorem bitLen_zero : bitLen 0 = 1 := by
  simp [bitLen]

/-- The bit-length of `1` is `2`. -/
@[simp] theorem bitLen_one : bitLen 1 = 2 := by
  simp [bitLen]

/-- Negation preserves integer bit-length. -/
@[simp] theorem bitLen_neg (x : ℤ) : bitLen (-x) = bitLen x := by
  simp [bitLen]

/-- Bit-length of a natural number embedded in `ℤ`. -/
@[simp] theorem bitLen_nat (n : ℕ) : bitLen (n : ℤ) = Nat.size n + 1 := by
  simp [bitLen]

/-- Monotonicity of `bitLen` on natural numbers. -/
theorem bitLen_mono_nat {a b : ℕ} (h : a ≤ b) : bitLen (a : ℤ) ≤ bitLen (b : ℤ) := by
  simp only [bitLen_nat]
  have hs : Nat.size a ≤ Nat.size b := Nat.size_le_size h
  omega

/-- Clamping an integer to `ℕ` via `Int.toNat` never increases its bit-length. -/
theorem bitLen_toNat_le (x : ℤ) : bitLen (x.toNat : ℤ) ≤ bitLen x := by
  rw [bitLen_nat, bitLen_eq]
  have hle : x.toNat ≤ x.natAbs := by
    cases x with
    | ofNat n => simp
    | negSucc n => simp
  have hs : Nat.size x.toNat ≤ Nat.size x.natAbs := Nat.size_le_size hle
  omega

/-- Every natural number `n` has `Nat.size n ≤ n`. -/
theorem size_le_self (n : ℕ) : Nat.size n ≤ n := by
  by_cases h0 : n = 0
  · subst h0; simp
  · rw [Nat.size_le]
    have hlt : n < 2 ^ n := Nat.lt_two_pow_self
    exact hlt

/-- `bitLen (n : ℤ) ≤ n + 1` for every natural number `n`. -/
theorem bitLen_nat_le_add_one (n : ℕ) : bitLen (n : ℤ) ≤ n + 1 := by
  rw [bitLen_nat]
  have := size_le_self n
  omega

/-- Adding two integers increases the maximum bit-length by at most `1`. -/
theorem bitLen_add_le (x y : ℤ) : bitLen (x + y) ≤ max (bitLen x) (bitLen y) + 1 := by
  rw [bitLen_eq, bitLen_eq, bitLen_eq]
  set sx := Nat.size x.natAbs
  set sy := Nat.size y.natAbs
  set m := max sx sy
  have hx : x.natAbs < 2 ^ sx := Nat.lt_size_self x.natAbs
  have hy : y.natAbs < 2 ^ sy := Nat.lt_size_self y.natAbs
  have hxm : 2 ^ sx ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) (le_max_left sx sy)
  have hym : 2 ^ sy ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) (le_max_right sx sy)
  have habs : (x + y).natAbs ≤ x.natAbs + y.natAbs := Int.natAbs_add_le x y
  have hlt : (x + y).natAbs < 2 ^ (m + 1) := by
    rw [pow_succ]
    omega
  have hsize : Nat.size (x + y).natAbs ≤ m + 1 := Nat.size_le.mpr hlt
  omega

/-- Subtracting two integers increases the maximum bit-length by at most `1`. -/
theorem bitLen_sub_le (x y : ℤ) : bitLen (x - y) ≤ max (bitLen x) (bitLen y) + 1 := by
  have h := bitLen_add_le x (-y)
  simpa [sub_eq_add_neg] using h

/-- Multiplying two integers at most adds their bit-lengths. -/
theorem bitLen_mul_le (x y : ℤ) : bitLen (x * y) ≤ bitLen x + bitLen y := by
  rw [bitLen_eq, bitLen_eq, bitLen_eq]
  have hx : x.natAbs < 2 ^ Nat.size x.natAbs := Nat.lt_size_self x.natAbs
  have hy : y.natAbs < 2 ^ Nat.size y.natAbs := Nat.lt_size_self y.natAbs
  have hlt : (x * y).natAbs < 2 ^ (Nat.size x.natAbs + Nat.size y.natAbs) := by
    rw [Int.natAbs_mul, pow_add]
    exact Nat.mul_lt_mul_of_lt_of_lt hx hy
  have hsize : Nat.size (x * y).natAbs ≤ Nat.size x.natAbs + Nat.size y.natAbs :=
    Nat.size_le.mpr hlt
  omega

/-- Exact bit-length of `2 ^ k` as an integer: `bitLen (2 ^ k) = k + 2`. -/
theorem bitLen_two_pow (k : ℕ) : bitLen ((2 ^ k : ℕ) : ℤ) = k + 2 := by
  rw [bitLen_nat]
  have hsize : Nat.size (2 ^ k) = k + 1 := by
    apply le_antisymm
    · rw [Nat.size_le, pow_succ]
      have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
      omega
    · by_contra hlt
      push Not at hlt
      have hle : Nat.size (2 ^ k) ≤ k := by omega
      have hpow : 2 ^ k < 2 ^ Nat.size (2 ^ k) := Nat.lt_size_self (2 ^ k)
      have hmono : 2 ^ Nat.size (2 ^ k) ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hle
      omega
  omega

/-- Exact bit-length of `(2 : ℤ) ^ k`: `bitLen ((2 : ℤ) ^ k) = k + 2`. -/
theorem bitLen_int_two_pow (k : ℕ) : bitLen ((2 : ℤ) ^ k) = k + 2 := by
  have hcast : ((2 : ℤ) ^ k) = ((2 ^ k : ℕ) : ℤ) := by norm_cast
  rw [hcast]
  exact bitLen_two_pow k

/-! ## Section 2: Cook–Reckhow Random Access Machine (`CRRAM`) -/

/-- Instruction set of the Cook–Reckhow Random Access Machine (`CRRAM`), including direct and
indirect loads/stores, integer addition/subtraction, optional multiplication (`mul`, used for the
unit-cost sharpness contrast), branching, and explicit `halt`. -/
inductive CRInstr where
  -- Load immediate constant `val` into register `dst`.
  | loadImm (dst : ℕ) (val : ℤ)
  -- Copy register `src` into register `dst`.
  | load (dst src : ℕ)
  -- Store register `src` into register `dst` (explicit store counterpart to `load`).
  | store (dst src : ℕ)
  -- Indirect load: `reg[dst] := reg[(reg[addrReg]).toNat]`.
  | loadInd (dst addrReg : ℕ)
  -- Indirect store: `reg[(reg[addrReg]).toNat] := reg[src]`.
  | storeInd (addrReg src : ℕ)
  -- Integer addition: `reg[dst] := reg[lhs] + reg[rhs]`.
  | add (dst lhs rhs : ℕ)
  -- Integer subtraction: `reg[dst] := reg[lhs] - reg[rhs]`.
  | sub (dst lhs rhs : ℕ)
  -- Integer multiplication extension: `reg[dst] := reg[lhs] * reg[rhs]`.
  | mul (dst lhs rhs : ℕ)
  -- Branch to `target` if `reg[condReg] = 0`, otherwise advance `pc` by `1`.
  | jz (condReg target : ℕ)
  -- Unconditional jump to `target`.
  | jmp (target : ℕ)
  -- Halt execution cleanly.
  | halt
  deriving DecidableEq, Repr

/-- A finite Cook–Reckhow RAM program is a list of instructions indexed by `pc : ℕ`. -/
abbrev CRProgram := List CRInstr

/-- Decidable check that an instruction uses only Cook–Reckhow's `ADD`/`SUB` arithmetic
(excluding the `mul` extension). -/
def CRInstr.isAddSubOnly : CRInstr → Bool
  | .mul _ _ _ => false
  | _ => true

/-- A program is `ADD`/`SUB`-only if none of its instructions is `mul`. -/
def CRProgram.isAddSubOnly (P : CRProgram) : Prop :=
  ∀ ins ∈ P, ins.isAddSubOnly = true

/-- Maximum bit-length of any immediate literal or static register/target index appearing in a
single instruction (at least `2`). -/
def CRInstr.constBound : CRInstr → ℕ
  | .loadImm dst val => max 2 (max (bitLen (dst : ℤ)) (bitLen val))
  | .load dst src => max 2 (max (bitLen (dst : ℤ)) (bitLen (src : ℤ)))
  | .store dst src => max 2 (max (bitLen (dst : ℤ)) (bitLen (src : ℤ)))
  | .loadInd dst addrReg => max 2 (max (bitLen (dst : ℤ)) (bitLen (addrReg : ℤ)))
  | .storeInd addrReg src => max 2 (max (bitLen (addrReg : ℤ)) (bitLen (src : ℤ)))
  | .add dst lhs rhs =>
      max 2 (max (bitLen (dst : ℤ)) (max (bitLen (lhs : ℤ)) (bitLen (rhs : ℤ))))
  | .sub dst lhs rhs =>
      max 2 (max (bitLen (dst : ℤ)) (max (bitLen (lhs : ℤ)) (bitLen (rhs : ℤ))))
  | .mul dst lhs rhs =>
      max 2 (max (bitLen (dst : ℤ)) (max (bitLen (lhs : ℤ)) (bitLen (rhs : ℤ))))
  | .jz condReg target => max 2 (max (bitLen (condReg : ℤ)) (bitLen (target : ℤ)))
  | .jmp target => max 2 (bitLen (target : ℤ))
  | .halt => 2

/-- Program-level static constant bit-length bound (at least `2`). -/
def CRProgram.constBound (P : CRProgram) : ℕ :=
  P.foldl (fun acc ins => max acc ins.constBound) 2

/-- `constBound` of any instruction is at least `2`. -/
theorem CRInstr.two_le_constBound (ins : CRInstr) : 2 ≤ ins.constBound := by
  cases ins <;> simp [CRInstr.constBound]

/-- Fold-max lower bound helper. -/
private theorem le_foldl_max {α : Type} (f : α → ℕ) :
    ∀ (l : List α) (init : ℕ), init ≤ l.foldl (fun acc x => max acc (f x)) init
  | [], _ => le_refl _
  | x :: xs, init => le_trans (le_max_left init (f x)) (le_foldl_max f xs _)

/-- Fold-max membership bound helper. -/
private theorem mem_le_foldl_max {α : Type} (f : α → ℕ) :
    ∀ (l : List α) (init : ℕ) {x : α}, x ∈ l →
      f x ≤ l.foldl (fun acc y => max acc (f y)) init
  | [], _, _, h => nomatch h
  | y :: xs, init, x, hx => by
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact le_trans (le_max_right init (f x)) (le_foldl_max f xs _)
    · exact mem_le_foldl_max f xs _ hx

/-- `CRProgram.constBound P` is always at least `2`. -/
theorem CRProgram.two_le_constBound (P : CRProgram) : 2 ≤ P.constBound :=
  le_foldl_max CRInstr.constBound P 2

/-- Every instruction in `P` has `constBound ≤ P.constBound`. -/
theorem CRProgram.constBound_le {P : CRProgram} {ins : CRInstr} (h : ins ∈ P) :
    ins.constBound ≤ P.constBound :=
  mem_le_foldl_max CRInstr.constBound P 2 h

/-- Runtime configuration of a `CRRAM`: instruction counter `pc`, unbounded register file
`reg : ℕ → ℤ`, and explicit `halted` flag. -/
structure CRState where
  -- Program counter indexing into `P : CRProgram`.
  pc : ℕ
  -- Unbounded integer register file (all non-input registers start at `0`).
  reg : ℕ → ℤ
  -- Halted status flag.
  halted : Bool

/-- Update a single register `dst` to `val` in a register file. -/
def regUpdate (reg : ℕ → ℤ) (dst : ℕ) (val : ℤ) : ℕ → ℤ :=
  fun i => if i = dst then val else reg i

/-- Reading the updated register returns the written value. -/
@[simp] theorem regUpdate_same (reg : ℕ → ℤ) (dst : ℕ) (val : ℤ) :
    regUpdate reg dst val dst = val := by
  simp [regUpdate]

/-- Reading any other register is unchanged by `regUpdate`. -/
@[simp] theorem regUpdate_ne (reg : ℕ → ℤ) {dst i : ℕ} (h : i ≠ dst) (val : ℤ) :
    regUpdate reg dst val i = reg i := by
  simp [regUpdate, h]

/-- Initial register file for binary input word `x : List Bool`:
`reg 0 = x.length`, `reg 1..9 = 0` (reserved scratch registers), `reg (i + 10) = 1` if `x[i] = true`
else `0` for `i < x.length`, and `0` for all other registers. -/
def initReg (x : List Bool) (i : ℕ) : ℤ :=
  if i = 0 then (x.length : ℤ)
  else if 10 ≤ i then
    match x[i - 10]? with
    | some true => 1
    | _ => 0
  else 0

/-- Initial RAM configuration on input `x : List Bool`. -/
def ramInit (x : List Bool) : CRState :=
  ⟨0, initReg x, false⟩

/-- Maximum bit-length of any initial register for input `x : List Bool` (at least `2`). -/
def maxInputBitLen (x : List Bool) : ℕ :=
  max 2 (bitLen (x.length : ℤ))

/-- Every initial register has bit-length at most `maxInputBitLen x`. -/
theorem bitLen_initReg_le (x : List Bool) (i : ℕ) :
    bitLen (initReg x i) ≤ maxInputBitLen x := by
  unfold initReg maxInputBitLen
  split_ifs with h0 h10
  · simp
  · cases hx : x[i - 10]? with
    | none => simp
    | some b => cases b <;> simp
  · simp

/-- Deterministic single-step semantics for executing one instruction on a non-halted state. -/
def execInstr (ins : CRInstr) (st : CRState) : CRState :=
  match ins with
  | .loadImm dst val => ⟨st.pc + 1, regUpdate st.reg dst val, false⟩
  | .load dst src => ⟨st.pc + 1, regUpdate st.reg dst (st.reg src), false⟩
  | .store dst src => ⟨st.pc + 1, regUpdate st.reg dst (st.reg src), false⟩
  | .loadInd dst addrReg =>
      ⟨st.pc + 1, regUpdate st.reg dst (st.reg (st.reg addrReg).toNat), false⟩
  | .storeInd addrReg src =>
      ⟨st.pc + 1, regUpdate st.reg (st.reg addrReg).toNat (st.reg src), false⟩
  | .add dst lhs rhs =>
      ⟨st.pc + 1, regUpdate st.reg dst (st.reg lhs + st.reg rhs), false⟩
  | .sub dst lhs rhs =>
      ⟨st.pc + 1, regUpdate st.reg dst (st.reg lhs - st.reg rhs), false⟩
  | .mul dst lhs rhs =>
      ⟨st.pc + 1, regUpdate st.reg dst (st.reg lhs * st.reg rhs), false⟩
  | .jz condReg target =>
      ⟨if st.reg condReg = 0 then target else st.pc + 1, st.reg, false⟩
  | .jmp target => ⟨target, st.reg, false⟩
  | .halt => ⟨st.pc, st.reg, true⟩

/-- Single deterministic step of `CRProgram P`: halted states stay halted, out-of-range `pc`
halts cleanly, and in-range `pc` executes `P[st.pc]`. -/
def ramStep (P : CRProgram) (st : CRState) : CRState :=
  if st.halted then st
  else match P[st.pc]? with
    | none => ⟨st.pc, st.reg, true⟩
    | some ins => execInstr ins st

/-- Multi-step execution of `CRProgram P` for `t` steps from `st`. -/
def ramRun (P : CRProgram) (st : CRState) : ℕ → CRState
  | 0 => st
  | t + 1 => ramRun P (ramStep P st) t

/-- Additive composition of `ramRun`. -/
theorem ramRun_add (P : CRProgram) (st : CRState) (a b : ℕ) :
    ramRun P st (a + b) = ramRun P (ramRun P st a) b := by
  induction a generalizing st with
  | zero => simp [ramRun]
  | succ a ih =>
    rw [Nat.succ_add, ramRun, ramRun]
    exact ih (ramStep P st)

/-- One step after `ramRun P st t` equals `ramRun P st (t + 1)`. -/
theorem ramRun_succ_right (P : CRProgram) (st : CRState) (t : ℕ) :
    ramRun P st (t + 1) = ramStep P (ramRun P st t) := by
  rw [ramRun_add]
  rfl

/-- Once a `CRState` is halted, `ramStep` is the identity. -/
theorem ramStep_halted (P : CRProgram) {st : CRState} (h : st.halted = true) :
    ramStep P st = st := by
  simp [ramStep, h]

/-- Once a `CRState` is halted, `ramRun` is constant for all further steps. -/
theorem ramRun_halted (P : CRProgram) {st : CRState} (h : st.halted = true) (t : ℕ) :
    ramRun P st t = st := by
  induction t with
  | zero => rfl
  | succ t ih => rw [ramRun, ramStep_halted P h, ih]

/-- Boolean decision output of a halted `CRRAM` configuration: accepts iff `reg 0 ≠ 0`. -/
def ramOutput (st : CRState) : Bool :=
  decide (st.reg 0 ≠ 0)

/-! ## Section 3: Unit Cost vs. Logarithmic Cost and Register-Bitwidth Invariants -/

/-- Logarithmic cost of executing a single instruction `ins` in state `st` (Cook–Reckhow 1973,
Section 2): sum of the bit-lengths of all operand values and register addresses accessed. -/
def instrLogCost (ins : CRInstr) (st : CRState) : ℕ :=
  match ins with
  | .loadImm dst val => bitLen (dst : ℤ) + bitLen val
  | .load dst src => bitLen (dst : ℤ) + bitLen (src : ℤ) + bitLen (st.reg src)
  | .store dst src => bitLen (dst : ℤ) + bitLen (src : ℤ) + bitLen (st.reg src)
  | .loadInd dst addrReg =>
      bitLen (dst : ℤ) + bitLen (addrReg : ℤ) + bitLen (st.reg addrReg) +
        bitLen (st.reg (st.reg addrReg).toNat)
  | .storeInd addrReg src =>
      bitLen (addrReg : ℤ) + bitLen (st.reg addrReg) + bitLen (src : ℤ) + bitLen (st.reg src)
  | .add dst lhs rhs =>
      bitLen (dst : ℤ) + bitLen (lhs : ℤ) + bitLen (rhs : ℤ) +
        bitLen (st.reg lhs) + bitLen (st.reg rhs)
  | .sub dst lhs rhs =>
      bitLen (dst : ℤ) + bitLen (lhs : ℤ) + bitLen (rhs : ℤ) +
        bitLen (st.reg lhs) + bitLen (st.reg rhs)
  | .mul dst lhs rhs =>
      bitLen (dst : ℤ) + bitLen (lhs : ℤ) + bitLen (rhs : ℤ) +
        bitLen (st.reg lhs) + bitLen (st.reg rhs)
  | .jz condReg target =>
      bitLen (condReg : ℤ) + bitLen (st.reg condReg) + bitLen (target : ℤ)
  | .jmp target => bitLen (target : ℤ)
  | .halt => 1

/-- Every instruction has logarithmic cost at least `1`. -/
theorem one_le_instrLogCost (ins : CRInstr) (st : CRState) : 1 ≤ instrLogCost ins st := by
  cases ins with
  | loadImm dst val =>
    simp only [instrLogCost]; have := bitLen_pos (dst : ℤ); omega
  | load dst src =>
    simp only [instrLogCost]; have := bitLen_pos (dst : ℤ); omega
  | store dst src =>
    simp only [instrLogCost]; have := bitLen_pos (dst : ℤ); omega
  | loadInd dst addrReg =>
    simp only [instrLogCost]; have := bitLen_pos (dst : ℤ); omega
  | storeInd addrReg src =>
    simp only [instrLogCost]; have := bitLen_pos (addrReg : ℤ); omega
  | add dst lhs rhs =>
    simp only [instrLogCost]; have := bitLen_pos (dst : ℤ); omega
  | sub dst lhs rhs =>
    simp only [instrLogCost]; have := bitLen_pos (dst : ℤ); omega
  | mul dst lhs rhs =>
    simp only [instrLogCost]; have := bitLen_pos (dst : ℤ); omega
  | jz condReg target =>
    simp only [instrLogCost]; have := bitLen_pos (condReg : ℤ); omega
  | jmp target =>
    simp only [instrLogCost]; exact bitLen_pos (target : ℤ)
  | halt =>
    simp [instrLogCost]

/-- Unit cost charged on a single step: `0` if already halted, `1` otherwise. -/
def stepUnitCost (_P : CRProgram) (st : CRState) : ℕ :=
  if st.halted then 0 else 1

/-- Logarithmic cost charged on a single step: `0` if already halted, `1` on implicit
out-of-bounds halt, and `instrLogCost ins st` on an in-range instruction. -/
def stepLogCost (P : CRProgram) (st : CRState) : ℕ :=
  if st.halted then 0
  else match P[st.pc]? with
    | none => 1
    | some ins => instrLogCost ins st

/-- Single-step unit cost never exceeds single-step logarithmic cost. -/
theorem stepUnitCost_le_stepLogCost (P : CRProgram) (st : CRState) :
    stepUnitCost P st ≤ stepLogCost P st := by
  unfold stepUnitCost stepLogCost
  split_ifs
  · exact le_refl 0
  · cases h : P[st.pc]? with
    | none => simp
    | some ins => exact one_le_instrLogCost ins st

/-- Cumulative unit cost over `t` steps starting from `st`. -/
def runUnitCost (P : CRProgram) (st : CRState) : ℕ → ℕ
  | 0 => 0
  | t + 1 => stepUnitCost P st + runUnitCost P (ramStep P st) t

/-- Cumulative execution logarithmic cost over `t` steps starting from `st`. -/
def runLogCost (P : CRProgram) (st : CRState) : ℕ → ℕ
  | 0 => 0
  | t + 1 => stepLogCost P st + runLogCost P (ramStep P st) t

/-- Additive decomposition of `runUnitCost`. -/
theorem runUnitCost_add (P : CRProgram) (st : CRState) (a b : ℕ) :
    runUnitCost P st (a + b) = runUnitCost P st a + runUnitCost P (ramRun P st a) b := by
  induction a generalizing st with
  | zero => simp [runUnitCost, ramRun]
  | succ a ih =>
    rw [Nat.succ_add, runUnitCost, runUnitCost, ramRun, ih]
    omega

/-- Additive decomposition of `runLogCost`. -/
theorem runLogCost_add (P : CRProgram) (st : CRState) (a b : ℕ) :
    runLogCost P st (a + b) = runLogCost P st a + runLogCost P (ramRun P st a) b := by
  induction a generalizing st with
  | zero => simp [runLogCost, ramRun]
  | succ a ih =>
    rw [Nat.succ_add, runLogCost, runLogCost, ramRun, ih]
    omega

/-- Cumulative unit cost is always bounded above by `t`. -/
theorem runUnitCost_le_steps (P : CRProgram) (st : CRState) (t : ℕ) :
    runUnitCost P st t ≤ t := by
  induction t generalizing st with
  | zero => simp [runUnitCost]
  | succ t ih =>
    rw [runUnitCost]
    have h1 : stepUnitCost P st ≤ 1 := by unfold stepUnitCost; split_ifs <;> omega
    have h2 := ih (ramStep P st)
    omega

/-- Cumulative unit cost never exceeds cumulative logarithmic cost. -/
theorem unitCost_le_logCost (P : CRProgram) (st : CRState) (t : ℕ) :
    runUnitCost P st t ≤ runLogCost P st t := by
  induction t generalizing st with
  | zero => simp [runUnitCost, runLogCost]
  | succ t ih =>
    rw [runUnitCost, runLogCost]
    exact Nat.add_le_add (stepUnitCost_le_stepLogCost P st) (ih (ramStep P st))

/-- Single-step register bit-length growth for `ADD`/`SUB`-only instructions: if every register
currently has `bitLen ≤ B` and `ins.constBound ≤ B`, then after executing `ins`, every register
has `bitLen ≤ B + 1`. -/
theorem execInstr_add_sub_bitLen_le {ins : CRInstr} (hadd : ins.isAddSubOnly = true)
    {st : CRState} {B : ℕ} (hB : ∀ i, bitLen (st.reg i) ≤ B) (hc : ins.constBound ≤ B) :
    ∀ i, bitLen ((execInstr ins st).reg i) ≤ B + 1 := by
  intro i
  cases ins with
  | loadImm dst val =>
    unfold execInstr
    dsimp only
    by_cases hi : i = dst
    · subst hi
      rw [regUpdate_same]
      have hv : bitLen val ≤ (CRInstr.loadImm i val).constBound := by
        simp [CRInstr.constBound]
      omega
    · rw [regUpdate_ne _ hi]
      have := hB i; omega
  | load dst src =>
    unfold execInstr; dsimp only
    by_cases hi : i = dst
    · subst hi; rw [regUpdate_same]; have := hB src; omega
    · rw [regUpdate_ne _ hi]; have := hB i; omega
  | store dst src =>
    unfold execInstr; dsimp only
    by_cases hi : i = dst
    · subst hi; rw [regUpdate_same]; have := hB src; omega
    · rw [regUpdate_ne _ hi]; have := hB i; omega
  | loadInd dst addrReg =>
    unfold execInstr; dsimp only
    by_cases hi : i = dst
    · subst hi; rw [regUpdate_same]; have := hB (st.reg addrReg).toNat; omega
    · rw [regUpdate_ne _ hi]; have := hB i; omega
  | storeInd addrReg src =>
    unfold execInstr; dsimp only
    by_cases hi : i = (st.reg addrReg).toNat
    · subst hi; rw [regUpdate_same]; have := hB src; omega
    · rw [regUpdate_ne _ hi]; have := hB i; omega
  | add dst lhs rhs =>
    unfold execInstr; dsimp only
    by_cases hi : i = dst
    · subst hi
      rw [regUpdate_same]
      have h1 := bitLen_add_le (st.reg lhs) (st.reg rhs)
      have hl := hB lhs
      have hr := hB rhs
      omega
    · rw [regUpdate_ne _ hi]; have := hB i; omega
  | sub dst lhs rhs =>
    unfold execInstr; dsimp only
    by_cases hi : i = dst
    · subst hi
      rw [regUpdate_same]
      have h1 := bitLen_sub_le (st.reg lhs) (st.reg rhs)
      have hl := hB lhs
      have hr := hB rhs
      omega
    · rw [regUpdate_ne _ hi]; have := hB i; omega
  | mul dst lhs rhs =>
    simp [CRInstr.isAddSubOnly] at hadd
  | jz condReg target =>
    unfold execInstr; dsimp only; have := hB i; omega
  | jmp target =>
    unfold execInstr; dsimp only; have := hB i; omega
  | halt =>
    unfold execInstr; dsimp only; have := hB i; omega

/-- **Linear Register-Bitwidth Invariant (Cook–Reckhow 1973, Lemma 1):**
Under an `ADD`/`SUB`-only RAM program `P`, after `t` unit steps from `ramInit x`, every register
satisfies `bitLen (reg i) ≤ max (maxInputBitLen x) P.constBound + t`. -/
theorem unit_add_sub_bitlen_linear {P : CRProgram} (hadd : P.isAddSubOnly) (x : List Bool)
    (t : ℕ) (i : ℕ) :
    bitLen ((ramRun P (ramInit x) t).reg i) ≤ max (maxInputBitLen x) P.constBound + t := by
  have hgen : ∀ (t : ℕ) (st : CRState) (B : ℕ),
      (∀ j, bitLen (st.reg j) ≤ B) → P.constBound ≤ B →
      ∀ j, bitLen ((ramRun P st t).reg j) ≤ B + t := by
    intro t
    induction t with
    | zero =>
      intro st B hB _ j
      simpa [ramRun] using hB j
    | succ t ih =>
      intro st B hB hPB j
      rw [ramRun]
      have hstep : ∀ k, bitLen ((ramStep P st).reg k) ≤ B + 1 := by
        intro k
        unfold ramStep
        split_ifs
        · have := hB k; omega
        · cases hp : P[st.pc]? with
          | none => dsimp only; have := hB k; omega
          | some ins =>
            have hmem : ins ∈ P := List.mem_of_getElem? hp
            exact execInstr_add_sub_bitLen_le (hadd ins hmem) hB
              (le_trans (P.constBound_le hmem) hPB) k
      have hrec := ih (ramStep P st) (B + 1) hstep (by omega) j
      omega
  exact hgen t (ramInit x) (max (maxInputBitLen x) P.constBound)
    (fun j => le_trans (bitLen_initReg_le x j) (le_max_left _ _))
    (le_max_right _ _) i

/-- Single-step logarithmic cost bound for `ADD`/`SUB`-only instructions when every register and
static program constant has bit-length at most `B`. -/
theorem stepLogCost_le_five_mul {P : CRProgram} {st : CRState} {B : ℕ}
    (hB : ∀ i, bitLen (st.reg i) ≤ B) (hPB : P.constBound ≤ B) (h1 : 1 ≤ B) :
    stepLogCost P st ≤ 5 * B := by
  unfold stepLogCost
  split_ifs
  · omega
  · cases hp : P[st.pc]? with
    | none => dsimp only; omega
    | some ins =>
      have hmem : ins ∈ P := List.mem_of_getElem? hp
      have hc : ins.constBound ≤ B := le_trans (P.constBound_le hmem) hPB
      cases ins with
      | loadImm dst val =>
        simp only [instrLogCost, CRInstr.constBound] at hc ⊢; omega
      | load dst src =>
        simp only [instrLogCost, CRInstr.constBound] at hc ⊢
        have := hB src; omega
      | store dst src =>
        simp only [instrLogCost, CRInstr.constBound] at hc ⊢
        have := hB src; omega
      | loadInd dst addrReg =>
        simp only [instrLogCost, CRInstr.constBound] at hc ⊢
        have h1' := hB addrReg; have h2' := hB (st.reg addrReg).toNat; omega
      | storeInd addrReg src =>
        simp only [instrLogCost, CRInstr.constBound] at hc ⊢
        have h1' := hB addrReg; have h2' := hB src; omega
      | add dst lhs rhs =>
        simp only [instrLogCost, CRInstr.constBound] at hc ⊢
        have h1' := hB lhs; have h2' := hB rhs; omega
      | sub dst lhs rhs =>
        simp only [instrLogCost, CRInstr.constBound] at hc ⊢
        have h1' := hB lhs; have h2' := hB rhs; omega
      | mul dst lhs rhs =>
        simp only [instrLogCost, CRInstr.constBound] at hc ⊢
        have h1' := hB lhs; have h2' := hB rhs; omega
      | jz condReg target =>
        simp only [instrLogCost, CRInstr.constBound] at hc ⊢
        have h1' := hB condReg; omega
      | jmp target =>
        simp only [instrLogCost, CRInstr.constBound] at hc ⊢; omega
      | halt =>
        simp only [instrLogCost]; omega

/-- Cumulative `runLogCost` of an `ADD`/`SUB`-only RAM after `t` unit steps is at most
`5 * t * (M₀ + t)` where `M₀ = max (maxInputBitLen x) P.constBound`. -/
theorem unit_add_sub_runLogCost_le {P : CRProgram} (hadd : P.isAddSubOnly) (x : List Bool)
    (t : ℕ) :
    runLogCost P (ramInit x) t ≤
      5 * t * (max (maxInputBitLen x) P.constBound + t) := by
  set M₀ := max (maxInputBitLen x) P.constBound
  have hM₀_ge : 2 ≤ M₀ := le_trans P.two_le_constBound (le_max_right _ _)
  have hPB : P.constBound ≤ M₀ := le_max_right _ _
  induction t with
  | zero => simp [runLogCost]
  | succ t ih =>
    rw [show t + 1 = t + 1 from rfl, runLogCost_add]
    have hlast : runLogCost P (ramRun P (ramInit x) t) 1 =
        stepLogCost P (ramRun P (ramInit x) t) := by
      simp [runLogCost]
    rw [hlast]
    have hstep : stepLogCost P (ramRun P (ramInit x) t) ≤ 5 * (M₀ + t) := by
      apply stepLogCost_le_five_mul
      · intro i; exact unit_add_sub_bitlen_linear hadd x t i
      · omega
      · omega
    have hmul : 5 * t * (M₀ + t) + 5 * (M₀ + t) ≤ 5 * (t + 1) * (M₀ + (t + 1)) := by
      nlinarith
    omega

/-! ## Section 4: Sparse Associative Memory Write Log and Total Active Bits -/

/-- Look up the most recent value associated with register address `a` in an oldest-first
associative write log `mem : List (ℕ × ℤ)`, defaulting to `0` if absent. -/
def assocLookup (mem : List (ℕ × ℤ)) (a : ℕ) : ℤ :=
  mem.foldl (fun acc p => if p.1 = a then p.2 else acc) 0

/-- Appending `(k, v)` to an associative write log updates address `k` to `v`. -/
@[simp] theorem assocLookup_append_singleton (mem : List (ℕ × ℤ)) (k : ℕ) (v : ℤ) (a : ℕ) :
    assocLookup (mem ++ [(k, v)]) a = if k = a then v else assocLookup mem a := by
  simp [assocLookup]

/-- Total bit-length of all `(address, value)` pairs stored in an associative memory log. -/
def assocBits (mem : List (ℕ × ℤ)) : ℕ :=
  (mem.map fun p => bitLen (p.1 : ℤ) + bitLen p.2).sum

/-- `assocBits` is additive over list concatenation. -/
@[simp] theorem assocBits_append (m₁ m₂ : List (ℕ × ℤ)) :
    assocBits (m₁ ++ m₂) = assocBits m₁ + assocBits m₂ := by
  simp [assocBits]

/-- `assocBits` of a singleton pair `(k, v)`. -/
@[simp] theorem assocBits_singleton (k : ℕ) (v : ℤ) :
    assocBits [(k, v)] = bitLen (k : ℤ) + bitLen v := by
  simp [assocBits]

/-- Every entry in `mem` contributes at least `2` bits to `assocBits`, so `2 * mem.length ≤ assocBits mem`. -/
theorem two_mul_length_le_assocBits (mem : List (ℕ × ℤ)) :
    2 * mem.length ≤ assocBits mem := by
  induction mem with
  | nil => simp [assocBits]
  | cons p ps ih =>
    simp only [assocBits, List.map_cons, List.sum_cons, List.length_cons] at ih ⊢
    have h1 := bitLen_pos (p.1 : ℤ)
    have h2 := bitLen_pos p.2
    omega

/-- Initial associative memory entries for binary input `x : List Bool`:
`(1, x[0]), (2, x[1]), ..., (n, x[n-1])` followed by `(0, n)`. This exact order matches the
single-pass streaming initialization of Tape 1 from Tape 0 in `ramToTM`. -/
def initInputEntriesAux : ℕ → List Bool → List (ℕ × ℤ)
  | _, [] => []
  | idx, b :: bs => (idx, if b then 1 else 0) :: initInputEntriesAux (idx + 1) bs

/-- Initial associative memory log encoding `initReg x`:
`(10, x[0]), (11, x[1]), ..., (9 + n, x[n-1])` followed by `(0, n)`. -/
def initMem (x : List Bool) : List (ℕ × ℤ) :=
  initInputEntriesAux 10 x ++ [(0, (x.length : ℤ))]

/-- Helper: folding `assocLookup` over `initInputEntriesAux idx bs` updates addresses in
`[idx, idx + bs.length)` and leaves all other addresses at `acc`. -/
private theorem foldl_initInputEntriesAux (idx : ℕ) (bs : List Bool) (a : ℕ) (acc : ℤ) :
    (initInputEntriesAux idx bs).foldl (fun c p => if p.1 = a then p.2 else c) acc =
      if idx ≤ a ∧ a < idx + bs.length then
        match bs[a - idx]? with
        | some true => 1
        | _ => 0
      else acc := by
  induction bs generalizing idx acc with
  | nil =>
    simp [initInputEntriesAux]
  | cons b bs ih =>
    simp only [initInputEntriesAux, List.foldl_cons, List.length_cons]
    rw [ih (idx + 1)]
    by_cases hlt : idx + 1 ≤ a ∧ a < idx + 1 + bs.length
    · have hlt' : idx ≤ a ∧ a < idx + (bs.length + 1) := by omega
      have hsub : a - idx = (a - (idx + 1)) + 1 := by omega
      simp [hlt, hlt', hsub]
    · by_cases heq : idx = a
      · subst heq
        have hlt' : idx ≤ idx ∧ idx < idx + (bs.length + 1) := by omega
        simp [hlt']
        cases b <;> rfl
      · have hlt' : ¬ (idx ≤ a ∧ a < idx + (bs.length + 1)) := by omega
        simp [hlt, hlt', heq]

/-- `assocLookup (initMem x)` agrees pointwise with `initReg x`. -/
theorem assocLookup_initMem (x : List Bool) (a : ℕ) :
    assocLookup (initMem x) a = initReg x a := by
  unfold initMem
  rw [assocLookup_append_singleton]
  by_cases ha0 : a = 0
  · subst ha0; simp [initReg]
  · simp only [assocLookup, Ne.symm ha0, ↓reduceIte]
    rw [foldl_initInputEntriesAux]
    by_cases ha10 : 10 ≤ a
    · by_cases hlt : a < 10 + x.length
      · have hcond : 10 ≤ a ∧ a < 10 + x.length := ⟨ha10, hlt⟩
        simp [hcond, initReg, ha0]
      · have hnone : x[a - 10]? = none := List.getElem?_eq_none (by omega)
        simp [initReg, ha0, ha10, hnone]
    · simp [initReg, ha0, ha10]

/-- Total bit-length of the initial input memory log `initMem x`. -/
def initMemBits (x : List Bool) : ℕ :=
  assocBits (initMem x)

/-- Upper bound on `assocBits (initInputEntriesAux idx bs)`. -/
private theorem assocBits_initInputEntriesAux_le (idx : ℕ) (bs : List Bool) :
    assocBits (initInputEntriesAux idx bs) ≤
      bs.length * (bitLen ((idx + bs.length : ℕ) : ℤ) + 2) := by
  induction bs generalizing idx with
  | nil => simp [initInputEntriesAux, assocBits]
  | cons b bs ih =>
    simp only [initInputEntriesAux, assocBits, List.map_cons, List.sum_cons, List.length_cons]
    have hhead : bitLen (idx : ℤ) ≤ bitLen ((idx + (bs.length + 1) : ℕ) : ℤ) :=
      bitLen_mono_nat (by omega)
    have hb : bitLen (if b then (1 : ℤ) else 0) ≤ 2 := by cases b <;> simp
    have hrec := ih (idx + 1)
    have heq : idx + 1 + bs.length = idx + (bs.length + 1) := by omega
    rw [heq] at hrec
    unfold assocBits at hrec
    have hmul : (bs.length + 1) * (bitLen ((idx + (bs.length + 1) : ℕ) : ℤ) + 2) =
        (bitLen ((idx + (bs.length + 1) : ℕ) : ℤ) + 2) +
        bs.length * (bitLen ((idx + (bs.length + 1) : ℕ) : ℤ) + 2) := by ring
    omega

/-- Upper bound on `initMemBits x`: at most `(x.length + 1) * (bitLen (x.length + 10) + 2)`. -/
theorem initMemBits_le (x : List Bool) :
    initMemBits x ≤ (x.length + 1) * (bitLen ((x.length + 10 : ℕ) : ℤ) + 2) := by
  unfold initMemBits initMem
  rw [assocBits_append, assocBits_singleton]
  have h1 := assocBits_initInputEntriesAux_le 10 x
  have h2 : bitLen (x.length : ℤ) ≤ bitLen ((10 + x.length : ℕ) : ℤ) :=
    bitLen_mono_nat (by omega)
  have hcomm : (10 + x.length : ℕ) = x.length + 10 := by omega
  rw [hcomm] at h1 h2
  simp only [Nat.cast_zero, bitLen_zero]
  have hmul : (x.length + 1) * (bitLen ((x.length + 10 : ℕ) : ℤ) + 2) =
      x.length * (bitLen ((x.length + 10 : ℕ) : ℤ) + 2) +
      (bitLen ((x.length + 10 : ℕ) : ℤ) + 2) := by ring
  omega

/-- `initMemBits x` is always at least `2` (since `(0, x.length)` is present). -/
theorem two_le_initMemBits (x : List Bool) : 2 ≤ initMemBits x := by
  unfold initMemBits initMem
  rw [assocBits_append, assocBits_singleton]
  simp only [Nat.cast_zero, bitLen_zero]
  have hn := bitLen_pos (x.length : ℤ)
  omega

/-- `x.length ≤ initMemBits x` (each input bit occupies at least 2 bits in `initMem`). -/
theorem length_le_initMemBits (x : List Bool) : x.length ≤ initMemBits x := by
  have hlen : (initMem x).length = x.length + 1 := by
    unfold initMem
    rw [List.length_append, List.length_singleton]
    have haux : ∀ idx (bs : List Bool), (initInputEntriesAux idx bs).length = bs.length := by
      intro idx bs
      induction bs generalizing idx with
      | nil => simp [initInputEntriesAux]
      | cons b bs ih => simp [initInputEntriesAux, ih]
    rw [haux]
  have h2 := two_mul_length_le_assocBits (initMem x)
  unfold initMemBits
  omega

/-- Total logarithmic cost of running `P` on `x` for `t` steps, combining the initial input
encoding cost `initMemBits x` and the execution cost `runLogCost P (ramInit x) t`. -/
def totalLogCost (P : CRProgram) (x : List Bool) (t : ℕ) : ℕ :=
  initMemBits x + runLogCost P (ramInit x) t

/-- Quadratic upper bound on `totalLogCost` for `ADD`/`SUB`-only RAMs in terms of `(t + |x| + 1)`. -/
theorem unit_add_sub_logCost_quadratic {P : CRProgram} (hadd : P.isAddSubOnly) (x : List Bool)
    (t : ℕ) :
    totalLogCost P x t ≤ (5 * P.constBound + 30) * (t + x.length + 1) ^ 2 := by
  unfold totalLogCost
  have hinit := initMemBits_le x
  have hrun := unit_add_sub_runLogCost_le hadd x t
  have hbl10 : bitLen ((x.length + 10 : ℕ) : ℤ) ≤ x.length + 11 := bitLen_nat_le_add_one (x.length + 10)
  have hbl0 : bitLen (x.length : ℤ) ≤ x.length + 1 := bitLen_nat_le_add_one x.length
  have hM₀ : max (maxInputBitLen x) P.constBound ≤ P.constBound + x.length + 2 := by
    unfold maxInputBitLen
    have hP2 := P.two_le_constBound
    omega
  set S := t + x.length + 1
  have hS1 : 1 ≤ S := by omega
  have hinit' : initMemBits x ≤ S * (S + 12) := by
    have h1 : x.length + 1 ≤ S := by omega
    have h2 : bitLen ((x.length + 10 : ℕ) : ℤ) + 2 ≤ S + 12 := by omega
    exact le_trans hinit (Nat.mul_le_mul h1 h2)
  have hrun' : runLogCost P (ramInit x) t ≤ 5 * S * (P.constBound + 2 * S + 1) := by
    have h1 : 5 * t ≤ 5 * S := by omega
    have h2 : max (maxInputBitLen x) P.constBound + t ≤ P.constBound + 2 * S + 1 := by omega
    exact le_trans hrun (Nat.mul_le_mul h1 h2)
  have hP2 := P.two_le_constBound
  have hSsq : S ≤ S * S := Nat.le_mul_self S
  have hPS : P.constBound * S ≤ P.constBound * (S * S) := Nat.mul_le_mul_left _ hSsq
  have hsq : S ^ 2 = S * S := sq S
  rw [hsq]
  nlinarith

/-- The `(address, value)` pair written by executing instruction `ins` in state `st`, or `none`
for control-flow/halt instructions. -/
def instrWrite (ins : CRInstr) (st : CRState) : Option (ℕ × ℤ) :=
  match ins with
  | .loadImm dst val => some (dst, val)
  | .load dst src => some (dst, st.reg src)
  | .store dst src => some (dst, st.reg src)
  | .loadInd dst addrReg => some (dst, st.reg (st.reg addrReg).toNat)
  | .storeInd addrReg src => some ((st.reg addrReg).toNat, st.reg src)
  | .add dst lhs rhs => some (dst, st.reg lhs + st.reg rhs)
  | .sub dst lhs rhs => some (dst, st.reg lhs - st.reg rhs)
  | .mul dst lhs rhs => some (dst, st.reg lhs * st.reg rhs)
  | .jz _ _ => none
  | .jmp _ => none
  | .halt => none

/-- The `(address, value)` pair written on a single `ramStep`, or `none`. -/
def stepWrite (P : CRProgram) (st : CRState) : Option (ℕ × ℤ) :=
  if st.halted then none
  else match P[st.pc]? with
    | none => none
    | some ins => instrWrite ins st

/-- Every written `(address, value)` entry has combined bit-length bounded directly by
`instrLogCost ins st` (with constant `1` — holding even for `add`, `sub`, and `mul`). -/
theorem instrWrite_bits_le_instrLogCost (ins : CRInstr) (st : CRState) {k : ℕ} {v : ℤ}
    (hw : instrWrite ins st = some (k, v)) :
    bitLen (k : ℤ) + bitLen v ≤ instrLogCost ins st := by
  cases ins with
  | loadImm dst val =>
    simp only [instrWrite, Option.some.injEq, Prod.mk.injEq] at hw
    rcases hw with ⟨rfl, rfl⟩
    simp [instrLogCost]
  | load dst src =>
    simp only [instrWrite, Option.some.injEq, Prod.mk.injEq] at hw
    rcases hw with ⟨rfl, rfl⟩
    simp only [instrLogCost]; omega
  | store dst src =>
    simp only [instrWrite, Option.some.injEq, Prod.mk.injEq] at hw
    rcases hw with ⟨rfl, rfl⟩
    simp only [instrLogCost]; omega
  | loadInd dst addrReg =>
    simp only [instrWrite, Option.some.injEq, Prod.mk.injEq] at hw
    rcases hw with ⟨rfl, rfl⟩
    simp only [instrLogCost]; omega
  | storeInd addrReg src =>
    simp only [instrWrite, Option.some.injEq, Prod.mk.injEq] at hw
    rcases hw with ⟨rfl, rfl⟩
    simp only [instrLogCost]
    have h := bitLen_toNat_le (st.reg addrReg)
    omega
  | add dst lhs rhs =>
    simp only [instrWrite, Option.some.injEq, Prod.mk.injEq] at hw
    rcases hw with ⟨rfl, rfl⟩
    simp only [instrLogCost]
    have h := bitLen_add_le (st.reg lhs) (st.reg rhs)
    have h1 := bitLen_pos (lhs : ℤ)
    have h2 := bitLen_pos (rhs : ℤ)
    omega
  | sub dst lhs rhs =>
    simp only [instrWrite, Option.some.injEq, Prod.mk.injEq] at hw
    rcases hw with ⟨rfl, rfl⟩
    simp only [instrLogCost]
    have h := bitLen_sub_le (st.reg lhs) (st.reg rhs)
    have h1 := bitLen_pos (lhs : ℤ)
    have h2 := bitLen_pos (rhs : ℤ)
    omega
  | mul dst lhs rhs =>
    simp only [instrWrite, Option.some.injEq, Prod.mk.injEq] at hw
    rcases hw with ⟨rfl, rfl⟩
    simp only [instrLogCost]
    have h := bitLen_mul_le (st.reg lhs) (st.reg rhs)
    omega
  | jz _ _ => simp [instrWrite] at hw
  | jmp _ => simp [instrWrite] at hw
  | halt => simp [instrWrite] at hw

/-- Write-log entries produced during `t` steps starting from state `st`. -/
def writtenMem (P : CRProgram) (st : CRState) : ℕ → List (ℕ × ℤ)
  | 0 => []
  | t + 1 =>
    match stepWrite P st with
    | none => writtenMem P (ramStep P st) t
    | some kv => kv :: writtenMem P (ramStep P st) t

/-- Full active associative memory log after `t` steps of `P` on input `x`. -/
def activeMem (P : CRProgram) (x : List Bool) (t : ℕ) : List (ℕ × ℤ) :=
  initMem x ++ writtenMem P (ramInit x) t

/-- Additive decomposition of `writtenMem`. -/
theorem writtenMem_add (P : CRProgram) (st : CRState) (a b : ℕ) :
    writtenMem P st (a + b) = writtenMem P st a ++ writtenMem P (ramRun P st a) b := by
  induction a generalizing st with
  | zero => simp [writtenMem, ramRun]
  | succ a ih =>
    rw [Nat.succ_add, writtenMem, writtenMem, ramRun]
    cases stepWrite P st with
    | none => exact ih (ramStep P st)
    | some kv => simp [ih (ramStep P st)]

/-- Single-step register preservation for `assocLookup` and `stepWrite`. -/
theorem assocLookup_stepWrite (P : CRProgram) (st : CRState) (mem : List (ℕ × ℤ))
    (hmem : ∀ i, assocLookup mem i = st.reg i) :
    ∀ i, assocLookup (match stepWrite P st with | none => mem | some kv => mem ++ [kv]) i =
      (ramStep P st).reg i := by
  intro i
  unfold ramStep stepWrite
  split_ifs
  · simpa using hmem i
  · cases hp : P[st.pc]? with
    | none => simpa using hmem i
    | some ins =>
      cases ins with
      | loadImm dst val =>
        simp only [instrWrite, execInstr, assocLookup_append_singleton]
        by_cases h : i = dst
        · subst h; simp
        · simp [Ne.symm h, h, hmem i]
      | load dst src =>
        simp only [instrWrite, execInstr, assocLookup_append_singleton]
        by_cases h : i = dst
        · subst h; simp
        · simp [Ne.symm h, h, hmem i]
      | store dst src =>
        simp only [instrWrite, execInstr, assocLookup_append_singleton]
        by_cases h : i = dst
        · subst h; simp
        · simp [Ne.symm h, h, hmem i]
      | loadInd dst addrReg =>
        simp only [instrWrite, execInstr, assocLookup_append_singleton]
        by_cases h : i = dst
        · subst h; simp
        · simp [Ne.symm h, h, hmem i]
      | storeInd addrReg src =>
        simp only [instrWrite, execInstr, assocLookup_append_singleton]
        by_cases h : i = (st.reg addrReg).toNat
        · subst h; simp
        · simp [Ne.symm h, h, hmem i]
      | add dst lhs rhs =>
        simp only [instrWrite, execInstr, assocLookup_append_singleton]
        by_cases h : i = dst
        · subst h; simp
        · simp [Ne.symm h, h, hmem i]
      | sub dst lhs rhs =>
        simp only [instrWrite, execInstr, assocLookup_append_singleton]
        by_cases h : i = dst
        · subst h; simp
        · simp [Ne.symm h, h, hmem i]
      | mul dst lhs rhs =>
        simp only [instrWrite, execInstr, assocLookup_append_singleton]
        by_cases h : i = dst
        · subst h; simp
        · simp [Ne.symm h, h, hmem i]
      | jz condReg target =>
        simp only [instrWrite, execInstr]; exact hmem i
      | jmp target =>
        simp only [instrWrite, execInstr]; exact hmem i
      | halt =>
        simp only [instrWrite, execInstr]; exact hmem i

/-- Exact memory bisimulation: `assocLookup (activeMem P x t)` equals `(ramRun P (ramInit x) t).reg`
at every register address `i`. -/
theorem assocLookup_activeMem (P : CRProgram) (x : List Bool) (t : ℕ) (i : ℕ) :
    assocLookup (activeMem P x t) i = (ramRun P (ramInit x) t).reg i := by
  induction t generalizing i with
  | zero =>
    simp [activeMem, writtenMem, ramRun, ramInit, assocLookup_initMem]
  | succ t ih =>
    unfold activeMem
    rw [writtenMem_add, ← List.append_assoc, ramRun_succ_right]
    have hw1 : writtenMem P (ramRun P (ramInit x) t) 1 =
        match stepWrite P (ramRun P (ramInit x) t) with | none => [] | some kv => [kv] := by
      simp [writtenMem]
    rw [hw1]
    have hstep := assocLookup_stepWrite P (ramRun P (ramInit x) t) (activeMem P x t) ih i
    cases hw : stepWrite P (ramRun P (ramInit x) t) with
    | none => simpa [activeMem, hw] using hstep
    | some kv => simpa [activeMem, hw] using hstep

/-- Total bit-length of all writes performed during `t` steps is bounded by `runLogCost`. -/
theorem writtenMem_bits_le_runLogCost (P : CRProgram) (st : CRState) (t : ℕ) :
    assocBits (writtenMem P st t) ≤ runLogCost P st t := by
  induction t generalizing st with
  | zero => simp [writtenMem, assocBits, runLogCost]
  | succ t ih =>
    rw [writtenMem, runLogCost]
    have hrec := ih (ramStep P st)
    cases hw : stepWrite P st with
    | none =>
      simp only
      omega
    | some kv =>
      simp only [assocBits, List.map_cons, List.sum_cons]
      have h1 : bitLen (kv.1 : ℤ) + bitLen kv.2 ≤ stepLogCost P st := by
        unfold stepWrite at hw
        unfold stepLogCost
        by_cases hh : st.halted = true
        · simp [hh] at hw
        · simp only [hh, Bool.false_eq_true, ↓reduceIte] at hw ⊢
          cases hp : P[st.pc]? with
          | none => simp [hp] at hw
          | some ins =>
            simp only [hp] at hw
            exact instrWrite_bits_le_instrLogCost ins st hw
      unfold assocBits at hrec
      omega

/-- **Active-Memory Bit Bound (Cook–Reckhow 1973):**
At every step `t`, the total bit-length of all `(address, value)` pairs in `activeMem P x t`
is at most `totalLogCost P x t`. -/
theorem active_memory_bits_le_logCost (P : CRProgram) (x : List Bool) (t : ℕ) :
    assocBits (activeMem P x t) ≤ totalLogCost P x t := by
  unfold activeMem totalLogCost initMemBits
  rw [assocBits_append]
  exact Nat.add_le_add_left (writtenMem_bits_le_runLogCost P (ramInit x) t) _

/-! ## Section 5: Concrete Multi-Tape and Single-Tape Deterministic Turing Machines -/

/-- Head movement direction on a Turing machine tape. -/
inductive Dir where
  -- Move tape head one cell left.
  | L
  -- Keep tape head stationary.
  | S
  -- Move tape head one cell right.
  | R
  deriving DecidableEq, Repr

/-- Explicit `Fintype` instance for `Dir`. -/
instance : Fintype Dir where
  elems := {.L, .S, .R}
  complete := fun d => by cases d <;> simp

/-- Finite representation of a two-way infinite tape over alphabet `Γ` with implicit `blank`
symbols beyond `left` (stored in reverse) and `right`. -/
structure Tape (Γ : Type) where
  -- Cells strictly to the left of the head, nearest cell first.
  left : List Γ
  -- Symbol currently scanned under the head.
  head : Γ
  -- Cells strictly to the right of the head, nearest cell first.
  right : List Γ
  deriving DecidableEq, Repr

/-- Move a `Tape` one cell left, revealing `blank` if `left` is empty. -/
def Tape.moveLeft {Γ : Type} (blank : Γ) (t : Tape Γ) : Tape Γ :=
  match t.left with
  | [] => ⟨[], blank, t.head :: t.right⟩
  | a :: ls => ⟨ls, a, t.head :: t.right⟩

/-- Move a `Tape` one cell right, revealing `blank` if `right` is empty. -/
def Tape.moveRight {Γ : Type} (blank : Γ) (t : Tape Γ) : Tape Γ :=
  match t.right with
  | [] => ⟨t.head :: t.left, blank, []⟩
  | a :: rs => ⟨t.head :: t.left, a, rs⟩

/-- Apply direction `d` to a tape. -/
def Tape.move {Γ : Type} (blank : Γ) (d : Dir) (t : Tape Γ) : Tape Γ :=
  match d with
  | .L => t.moveLeft blank
  | .S => t
  | .R => t.moveRight blank

/-- Overwrite the symbol currently under the tape head. -/
def Tape.write {Γ : Type} (a : Γ) (t : Tape Γ) : Tape Γ :=
  ⟨t.left, a, t.right⟩

/-- Write symbol `a` and then move in direction `d`. -/
def Tape.step {Γ : Type} (blank : Γ) (a : Γ) (d : Dir) (t : Tape Γ) : Tape Γ :=
  (t.write a).move blank d

/-- Active cell span of a tape (`left.length + 1 + right.length`). -/
def Tape.span {Γ : Type} (t : Tape Γ) : ℕ :=
  t.left.length + 1 + t.right.length

/-- Moving a tape increases its `span` by at most `1`. -/
theorem Tape.span_move_le {Γ : Type} (blank : Γ) (d : Dir) (t : Tape Γ) :
    (t.move blank d).span ≤ t.span + 1 := by
  cases d with
  | L =>
    simp only [Tape.move, Tape.moveLeft, Tape.span]
    cases t.left <;> simp <;> omega
  | S =>
    simp only [Tape.move, Tape.span]; omega
  | R =>
    simp only [Tape.move, Tape.moveRight, Tape.span]
    cases t.right with
    | nil => simp
    | cons a rs => simp; omega

/-- Writing a symbol preserves `Tape.span`. -/
@[simp] theorem Tape.span_write {Γ : Type} (a : Γ) (t : Tape Γ) :
    (t.write a).span = t.span := rfl

/-- Single tape step increases `span` by at most `1`. -/
theorem Tape.span_step_le {Γ : Type} (blank : Γ) (a : Γ) (d : Dir) (t : Tape Γ) :
    (t.step blank a d).span ≤ t.span + 1 := by
  unfold Tape.step
  rw [← Tape.span_write a t]
  exact Tape.span_move_le blank d (t.write a)

/-- All-blank initial tape. -/
def Tape.blankTape {Γ : Type} (blank : Γ) : Tape Γ :=
  ⟨[], blank, []⟩

/-- Initialize a tape with a list of symbols placed starting at the head (cells `0, 1, ...`). -/
def Tape.ofList {Γ : Type} (blank : Γ) (xs : List Γ) : Tape Γ :=
  match xs with
  | [] => Tape.blankTape blank
  | a :: rest => ⟨[], a, rest⟩

/-- Span of `Tape.ofList blank xs` is `max 1 xs.length`. -/
theorem Tape.span_ofList {Γ : Type} (blank : Γ) (xs : List Γ) :
    (Tape.ofList blank xs).span = max 1 xs.length := by
  cases xs with
  | nil => simp [Tape.ofList, Tape.blankTape, Tape.span]
  | cons a rest => simp [Tape.ofList, Tape.span]; omega

/-- Read cell at signed integer offset `pos : ℤ` relative to the current tape head (`0` = head). -/
def Tape.readRel {Γ : Type} (blank : Γ) (t : Tape Γ) : ℤ → Γ
  | Int.ofNat 0 => t.head
  | Int.ofNat (k + 1) => (t.right[k]?).getD blank
  | Int.negSucc k => (t.left[k]?).getD blank

/-- Concrete `k`-tape deterministic Turing machine with finite state type `Q`, finite tape
alphabet `Γ`, distinguished `blank`/`sym0`/`sym1` symbols, and explicit `accept`/`reject`
halting states. -/
structure CRMultiTM (k : ℕ) (Q Γ : Type) where
  -- Blank tape symbol.
  blank : Γ
  -- Input symbol for `false`.
  sym0 : Γ
  -- Input symbol for `true`.
  sym1 : Γ
  -- Initial control state.
  start : Q
  -- Accepting halting state.
  accept : Q
  -- Rejecting halting state.
  reject : Q
  -- Deterministic transition function; `none` signals halting.
  delta : Q → (Fin k → Γ) → Option (Q × (Fin k → Γ × Dir))
  -- `blank` differs from `sym0`.
  distinct_blank_0 : blank ≠ sym0
  -- `blank` differs from `sym1`.
  distinct_blank_1 : blank ≠ sym1
  -- `sym0` differs from `sym1`.
  distinct_0_1 : sym0 ≠ sym1
  -- Accepting and rejecting states are distinct.
  distinct_acc_rej : accept ≠ reject
  -- `accept` has no outgoing transitions.
  accept_halts : ∀ s, delta accept s = none
  -- `reject` has no outgoing transitions.
  reject_halts : ∀ s, delta reject s = none

/-- Single-tape deterministic Turing machine (`k = 1` specialization of `CRMultiTM`). -/
abbrev CRSingleTM (Q Γ : Type) := CRMultiTM 1 Q Γ

/-- Configuration of a `k`-tape `CRMultiTM`: control state and `k` tapes. -/
structure TMConfig (k : ℕ) (Q Γ : Type) where
  -- Current control state.
  state : Q
  -- Current contents and head positions of the `k` tapes.
  tapes : Fin k → Tape Γ

/-- Encode a binary input word `x : List Bool` onto tape `0` (when `k > 0`), leaving all
remaining work tapes blank. -/
def tmInit {k : ℕ} {Q Γ : Type} (M : CRMultiTM k Q Γ) (x : List Bool) : TMConfig k Q Γ :=
  ⟨M.start, fun i =>
    if i.val = 0 then Tape.ofList M.blank (x.map fun b => if b then M.sym1 else M.sym0)
    else Tape.blankTape M.blank⟩

/-- Single transition step of `CRMultiTM`: returns `none` when halted. -/
def tmStep {k : ℕ} {Q Γ : Type} (M : CRMultiTM k Q Γ) (cfg : TMConfig k Q Γ) :
    Option (TMConfig k Q Γ) :=
  match M.delta cfg.state (fun i => (cfg.tapes i).head) with
  | none => none
  | some (q', acts) =>
      some ⟨q', fun i => (cfg.tapes i).step M.blank (acts i).1 (acts i).2⟩

/-- Absorbing single step with exact active-step counter increment. -/
def tmTick {k : ℕ} {Q Γ : Type} (M : CRMultiTM k Q Γ)
    (p : TMConfig k Q Γ × ℕ) : TMConfig k Q Γ × ℕ :=
  match tmStep M p.1 with
  | none => p
  | some cfg' => (cfg', p.2 + 1)

/-- Run `M` from `cfg` for up to `fuel` steps, returning `(finalConfig, activeStepsTaken)`. -/
def tmRunWithSteps {k : ℕ} {Q Γ : Type} (M : CRMultiTM k Q Γ)
    (cfg : TMConfig k Q Γ) : ℕ → TMConfig k Q Γ × ℕ
  | 0 => (cfg, 0)
  | fuel + 1 =>
      match tmStep M cfg with
      | none => (cfg, 0)
      | some cfg' =>
          let res := tmRunWithSteps M cfg' fuel
          (res.1, res.2 + 1)

/-- Final configuration after running `M` from `cfg` for up to `fuel` steps. -/
def tmRun {k : ℕ} {Q Γ : Type} (M : CRMultiTM k Q Γ) (cfg : TMConfig k Q Γ) (fuel : ℕ) :
    TMConfig k Q Γ :=
  (tmRunWithSteps M cfg fuel).1

/-- Exact number of active transitions executed by `M` from `cfg` within `fuel` steps. -/
def tmSteps {k : ℕ} {Q Γ : Type} (M : CRMultiTM k Q Γ) (cfg : TMConfig k Q Γ) (fuel : ℕ) : ℕ :=
  (tmRunWithSteps M cfg fuel).2

/-- `tmSteps` never exceeds the provided fuel. -/
theorem tmSteps_le_fuel {k : ℕ} {Q Γ : Type} (M : CRMultiTM k Q Γ)
    (cfg : TMConfig k Q Γ) (fuel : ℕ) :
    tmSteps M cfg fuel ≤ fuel := by
  induction fuel generalizing cfg with
  | zero => simp [tmSteps, tmRunWithSteps]
  | succ fuel ih =>
    unfold tmSteps tmRunWithSteps
    cases h : tmStep M cfg with
    | none => simp
    | some cfg' =>
      have := ih cfg'
      unfold tmSteps at this
      dsimp only
      omega

/-- Exact multi-step transition relation: `M` moves from `c₁` to `c₂` in exactly `t` active steps. -/
inductive TMReaches {k : ℕ} {Q Γ : Type} (M : CRMultiTM k Q Γ) :
    TMConfig k Q Γ → ℕ → TMConfig k Q Γ → Prop where
  -- Zero steps: reflexivity.
  | refl (c : TMConfig k Q Γ) : TMReaches M c 0 c
  -- One active `tmStep` followed by `t` steps.
  | step {c₁ c₂ c₃ : TMConfig k Q Γ} {t : ℕ}
      (hs : tmStep M c₁ = some c₂) (hr : TMReaches M c₂ t c₃) :
      TMReaches M c₁ (t + 1) c₃

/-- Transitivity of `TMReaches`, adding exact step counts. -/
theorem TMReaches.trans {k : ℕ} {Q Γ : Type} {M : CRMultiTM k Q Γ}
    {c₁ c₂ c₃ : TMConfig k Q Γ} {t₁ t₂ : ℕ}
    (h₁ : TMReaches M c₁ t₁ c₂) (h₂ : TMReaches M c₂ t₂ c₃) :
    TMReaches M c₁ (t₁ + t₂) c₃ := by
  induction h₁ with
  | refl _ => simpa using h₂
  | step hs _ ih =>
    rw [Nat.succ_add]
    exact TMReaches.step hs (ih h₂)

/-- Convenience single-step constructor for `TMReaches`. -/
theorem TMReaches.single {k : ℕ} {Q Γ : Type} {M : CRMultiTM k Q Γ}
    {c₁ c₂ : TMConfig k Q Γ} (hs : tmStep M c₁ = some c₂) :
    TMReaches M c₁ 1 c₂ :=
  TMReaches.step hs (TMReaches.refl c₂)

/-- If `M` reaches a halting configuration `c₂` from `c₁` in `t` steps, then `tmRunWithSteps` with
any fuel `F ≥ t` terminates at `c₂` in exactly `t` steps. -/
theorem tmRunWithSteps_of_reaches_halted {k : ℕ} {Q Γ : Type} {M : CRMultiTM k Q Γ}
    {c₁ c₂ : TMConfig k Q Γ} {t F : ℕ}
    (hr : TMReaches M c₁ t c₂) (hh : tmStep M c₂ = none) (hF : t ≤ F) :
    tmRunWithSteps M c₁ F = (c₂, t) := by
  induction hr generalizing F with
  | refl c =>
    cases F with
    | zero => rfl
    | succ F => simp [tmRunWithSteps, hh]
  | step hs _ ih =>
    cases F with
    | zero => omega
    | succ F =>
      simp only [tmRunWithSteps, hs]
      rw [ih hh (by omega)]

/-- Space-bounded multi-step transition relation: every intermediate configuration along the
`t`-step run has all tape spans at most `S`. -/
inductive TMReachesSpace {k : ℕ} {Q Γ : Type} (M : CRMultiTM k Q Γ) (S : ℕ) :
    TMConfig k Q Γ → ℕ → TMConfig k Q Γ → Prop where
  -- Zero steps from a configuration with all tape spans `≤ S`.
  | refl {c : TMConfig k Q Γ} (hS : ∀ i, (c.tapes i).span ≤ S) :
      TMReachesSpace M S c 0 c
  -- One active step where the source configuration has all tape spans `≤ S`.
  | step {c₁ c₂ c₃ : TMConfig k Q Γ} {t : ℕ}
      (hS : ∀ i, (c₁.tapes i).span ≤ S)
      (hs : tmStep M c₁ = some c₂)
      (hr : TMReachesSpace M S c₂ t c₃) :
      TMReachesSpace M S c₁ (t + 1) c₃

/-- Transitivity of `TMReachesSpace`. -/
theorem TMReachesSpace.trans {k : ℕ} {Q Γ : Type} {M : CRMultiTM k Q Γ} {S : ℕ}
    {c₁ c₂ c₃ : TMConfig k Q Γ} {t₁ t₂ : ℕ}
    (h₁ : TMReachesSpace M S c₁ t₁ c₂) (h₂ : TMReachesSpace M S c₂ t₂ c₃) :
    TMReachesSpace M S c₁ (t₁ + t₂) c₃ := by
  induction h₁ with
  | refl _ => simpa using h₂
  | step hS hs _ ih =>
    rw [Nat.succ_add]
    exact TMReachesSpace.step hS hs (ih h₂)

/-- Monotonicity of `TMReachesSpace` in the space bound `S`. -/
theorem TMReachesSpace.mono {k : ℕ} {Q Γ : Type} {M : CRMultiTM k Q Γ} {S₁ S₂ : ℕ}
    (hS : S₁ ≤ S₂) {c₁ c₂ : TMConfig k Q Γ} {t : ℕ}
    (hr : TMReachesSpace M S₁ c₁ t c₂) :
    TMReachesSpace M S₂ c₁ t c₂ := by
  induction hr with
  | refl h => exact TMReachesSpace.refl (fun i => le_trans (h i) hS)
  | step h hs _ ih => exact TMReachesSpace.step (fun i => le_trans (h i) hS) hs ih

/-- Forget the space bound of `TMReachesSpace` to obtain `TMReaches`. -/
theorem TMReachesSpace.toReaches {k : ℕ} {Q Γ : Type} {M : CRMultiTM k Q Γ} {S : ℕ}
    {c₁ c₂ : TMConfig k Q Γ} {t : ℕ}
    (hr : TMReachesSpace M S c₁ t c₂) :
    TMReaches M c₁ t c₂ := by
  induction hr with
  | refl _ => exact TMReaches.refl _
  | step _ hs _ ih => exact TMReaches.step hs ih

/-- Every `TMReaches` derivation of `t` steps starting from tape spans `≤ S₀` is automatically
space-bounded by `S₀ + t`. -/
theorem TMReaches.toSpace {k : ℕ} {Q Γ : Type} {M : CRMultiTM k Q Γ}
    {c₁ c₂ : TMConfig k Q Γ} {t S₀ : ℕ}
    (hr : TMReaches M c₁ t c₂) (hS₀ : ∀ i, (c₁.tapes i).span ≤ S₀) :
    TMReachesSpace M (S₀ + t) c₁ t c₂ := by
  induction hr generalizing S₀ with
  | refl c =>
    exact TMReachesSpace.refl (by simpa using hS₀)
  | @step c₁ c₂ c₃ t hs _ ih =>
    have hS₂ : ∀ i, (c₂.tapes i).span ≤ S₀ + 1 := by
      intro i
      unfold tmStep at hs
      cases hd : M.delta c₁.state (fun j => (c₁.tapes j).head) with
      | none => simp [hd] at hs
      | some qa =>
        simp only [hd, Option.some.injEq] at hs
        subst hs
        exact le_trans (Tape.span_step_le M.blank (qa.2 i).1 (qa.2 i).2 (c₁.tapes i))
          (Nat.add_le_add_right (hS₀ i) 1)
    have hrec := ih hS₂
    have heq : S₀ + 1 + t = S₀ + (t + 1) := by omega
    rw [heq] at hrec
    exact TMReachesSpace.step (fun i => le_trans (hS₀ i) (by omega)) hs hrec

/-- A `CRMultiTM` decides `L` on input `x` in `t` steps if it reaches `M.accept` (when `L x = true`)
or `M.reject` (when `L x = false`) in `t` active steps. -/
def TMDecidesAt {k : ℕ} {Q Γ : Type} (M : CRMultiTM k Q Γ) (L : List Bool → Bool)
    (x : List Bool) (t : ℕ) : Prop :=
  ∃ cfg : TMConfig k Q Γ,
    TMReaches M (tmInit M x) t cfg ∧
    cfg.state = if L x then M.accept else M.reject

/-! ## Section 6: Canonical Little-Endian Tape Alphabet and Binary Codec -/

/-- Eight-symbol finite tape alphabet used by the concrete multi-tape RAM simulator `ramToTM`:
blank, binary digits `b0`/`b1`, sign markers `pos`/`neg`, entry delimiters `sep` (`:`) and
`term` (`;`), and a left-boundary sentinel `mark` (`#`). -/
inductive TapeSym where
  -- Blank cell.
  | blank
  -- Binary digit `0`.
  | b0
  -- Binary digit `1`.
  | b1
  -- Positive/zero sign marker (`+`).
  | pos
  -- Negative sign marker (`-`).
  | neg
  -- Address-value separator (`:`).
  | sep
  -- Entry terminator (`;`).
  | term
  -- Left-end sentinel (`#`) placed at cell `0` of each work tape.
  | mark
  deriving DecidableEq, Repr

/-- Explicit `Fintype` instance for `TapeSym` (`card = 8`). -/
instance : Fintype TapeSym where
  elems := {.blank, .b0, .b1, .pos, .neg, .sep, .term, .mark}
  complete := fun s => by cases s <;> simp

/-- Canonical little-endian (LSB-first) binary encoding of `n : ℕ` with no trailing `b0`
(`encNat 0 = []`). -/
def encNat : ℕ → List TapeSym
  | 0 => []
  | n + 1 =>
      (if (n + 1) % 2 = 0 then TapeSym.b0 else TapeSym.b1) :: encNat ((n + 1) / 2)
termination_by n => n

/-- Exact length of `encNat n` equals `Nat.size n`. -/
theorem encNat_length (n : ℕ) : (encNat n).length = Nat.size n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simp [encNat]
    | succ k =>
      rw [encNat, List.length_cons, ih ((k + 1) / 2) (by omega)]
      have hsz : Nat.size (k + 1) = Nat.size ((k + 1) / 2) + 1 := by
        apply le_antisymm
        · rw [Nat.size_le, pow_succ]
          have hlt : (k + 1) / 2 < 2 ^ Nat.size ((k + 1) / 2) := Nat.lt_size_self _
          omega
        · by_contra hlt
          push Not at hlt
          have hle : Nat.size (k + 1) ≤ Nat.size ((k + 1) / 2) := by omega
          cases hsz0 : Nat.size (k + 1) with
          | zero =>
            have : k + 1 < 2 ^ 0 := hsz0 ▸ Nat.lt_size_self (k + 1)
            omega
          | succ s =>
            have hlt1 : k + 1 < 2 ^ (s + 1) := hsz0 ▸ Nat.lt_size_self (k + 1)
            have hdiv : (k + 1) / 2 < 2 ^ s := by rw [pow_succ] at hlt1; omega
            have hsle : Nat.size ((k + 1) / 2) ≤ s := Nat.size_le.mpr hdiv
            omega
      omega

/-- Every symbol emitted by `encNat n` is either `b0` or `b1`. -/
theorem encNat_mem_bits {n : ℕ} {s : TapeSym} (hs : s ∈ encNat n) :
    s = TapeSym.b0 ∨ s = TapeSym.b1 := by
  induction n using Nat.strong_induction_on generalizing s with
  | h n ih =>
    cases n with
    | zero => simp [encNat] at hs
    | succ k =>
      rw [encNat] at hs
      simp only [List.mem_cons] at hs
      rcases hs with rfl | htail
      · split_ifs <;> simp
      · exact ih ((k + 1) / 2) (by omega) htail

/-- Decoding little-endian binary bits back to `ℕ`. -/
def decNat : List TapeSym → ℕ
  | [] => 0
  | s :: rest => (if s = TapeSym.b1 then 1 else 0) + 2 * decNat rest

/-- `decNat` is a left inverse to `encNat`. -/
theorem decNat_encNat (n : ℕ) : decNat (encNat n) = n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simp [encNat, decNat]
    | succ k =>
      rw [encNat, decNat, ih ((k + 1) / 2) (by omega)]
      rcases Nat.mod_two_eq_zero_or_one (k + 1) with h | h <;> simp [h] <;> omega

/-- `encNat` is injective. -/
theorem encNat_injective {a b : ℕ} (h : encNat a = encNat b) : a = b := by
  have := congrArg decNat h
  simpa [decNat_encNat] using this

/-- Little-endian binary increment on bit lists. -/
def incBits : List TapeSym → List TapeSym
  | [] => [TapeSym.b1]
  | TapeSym.b0 :: rest => TapeSym.b1 :: rest
  | TapeSym.b1 :: rest => TapeSym.b0 :: incBits rest
  | s :: rest => s :: rest

/-- `incBits (encNat n) = encNat (n + 1)` for every natural number `n`. -/
theorem incBits_encNat (n : ℕ) : incBits (encNat n) = encNat (n + 1) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero =>
      simp [encNat, incBits]
    | succ k =>
      rw [encNat]
      by_cases heven : (k + 1) % 2 = 0
      · simp only [heven, ↓reduceIte, incBits]
        conv_rhs => rw [encNat]
        have hodd : (k + 1 + 1) % 2 ≠ 0 := by omega
        have hdiv : (k + 1 + 1) / 2 = (k + 1) / 2 := by omega
        simp [hodd, hdiv]
      · simp only [heven, ↓reduceIte, incBits]
        rw [ih ((k + 1) / 2) (by omega)]
        conv_rhs => rw [encNat]
        have heven' : (k + 1 + 1) % 2 = 0 := by omega
        have hdiv : (k + 1 + 1) / 2 = (k + 1) / 2 + 1 := by omega
        simp [heven', hdiv]

/-- Canonical little-endian signed binary encoding of `z : ℤ`:
`pos :: encNat z.natAbs` for `z ≥ 0` (so `encInt 0 = [pos]`) and `neg :: encNat z.natAbs`
for `z < 0`. -/
def encInt (z : ℤ) : List TapeSym :=
  (if z < 0 then TapeSym.neg else TapeSym.pos) :: encNat z.natAbs

/-- Exact length identity: `(encInt z).length = bitLen z`. -/
@[simp] theorem encInt_length (z : ℤ) : (encInt z).length = bitLen z := by
  simp [encInt, encNat_length, bitLen_eq]

/-- `encInt 0 = [TapeSym.pos]`. -/
@[simp] theorem encInt_zero : encInt 0 = [TapeSym.pos] := by
  simp [encInt, encNat]

/-- Every symbol in `encInt z` is neither `blank`, `sep`, `term`, nor `mark`. -/
theorem encInt_mem_valid (x : ℤ) {s : TapeSym} (hs : s ∈ encInt x) :
    s ≠ TapeSym.blank ∧ s ≠ TapeSym.sep ∧ s ≠ TapeSym.term ∧ s ≠ TapeSym.mark := by
  unfold encInt at hs
  simp only [List.mem_cons] at hs
  rcases hs with rfl | htail
  · split_ifs <;> simp
  · rcases encNat_mem_bits htail with rfl | rfl <;> simp

/-- `encInt` is injective on `ℤ`. -/
theorem encInt_injective {x y : ℤ} (h : encInt x = encInt y) : x = y := by
  unfold encInt at h
  simp only [List.cons.injEq] at h
  rcases h with ⟨hsign, hmag⟩
  have habs : x.natAbs = y.natAbs := encNat_injective hmag
  by_cases hx : x < 0 <;> by_cases hy : y < 0
  · omega
  · simp [hx, hy] at hsign
  · simp [hx, hy] at hsign
  · omega

/-- Encoded `(address, value)` pair on Tape 1: `encNat a ++ [sep] ++ encInt v ++ [term]`. -/
def encEntry (a : ℕ) (v : ℤ) : List TapeSym :=
  encNat a ++ [TapeSym.sep] ++ encInt v ++ [TapeSym.term]

/-- Exact length of an encoded memory entry: `bitLen a + bitLen v + 1`. -/
@[simp] theorem encEntry_length (a : ℕ) (v : ℤ) :
    (encEntry a v).length = bitLen (a : ℤ) + bitLen v + 1 := by
  simp [encEntry, encNat_length]
  omega

/-- Encoded sparse associative memory log on Tape 1. -/
def encMem (mem : List (ℕ × ℤ)) : List TapeSym :=
  mem.flatMap fun p => encEntry p.1 p.2

/-- `encMem` distributes over list append. -/
@[simp] theorem encMem_append (m₁ m₂ : List (ℕ × ℤ)) :
    encMem (m₁ ++ m₂) = encMem m₁ ++ encMem m₂ := by
  simp [encMem]

/-- Exact length of `encMem mem`: equals `assocBits mem + mem.length`. -/
theorem encMem_length (mem : List (ℕ × ℤ)) :
    (encMem mem).length = assocBits mem + mem.length := by
  induction mem with
  | nil => simp [encMem, assocBits]
  | cons p ps ih =>
    simp only [encMem, List.flatMap_cons, List.length_append, encEntry_length,
      assocBits, List.map_cons, List.sum_cons, List.length_cons] at ih ⊢
    omega

/-- Upper bound on `(encMem mem).length` in terms of `assocBits mem`: at most `2 * assocBits mem`. -/
theorem encMem_length_le_two_mul_assocBits (mem : List (ℕ × ℤ)) :
    (encMem mem).length ≤ 2 * assocBits mem := by
  rw [encMem_length]
  have h := two_mul_length_le_assocBits mem
  omega

/-- Little-endian unsigned comparison over bit lists: scans LSB-to-MSB, tracking the latest
differing bit position. -/
def lsbCompareAux : Ordering → List TapeSym → List TapeSym → Ordering
  | acc, [], [] => acc
  | _, [], _ :: bs => lsbCompareAux .lt [] bs
  | _, _ :: as, [] => lsbCompareAux .gt as []
  | acc, a :: as, b :: bs =>
      let acc' :=
        if a = TapeSym.b0 ∧ b = TapeSym.b1 then Ordering.lt
        else if a = TapeSym.b1 ∧ b = TapeSym.b0 then Ordering.gt
        else acc
      lsbCompareAux acc' as bs

/-- Little-endian comparison starting from `.eq`. -/
def lsbCompare (as bs : List TapeSym) : Ordering :=
  lsbCompareAux .eq as bs

/-- Helper: scanning remaining non-empty `bs` against `[]` always yields `.lt`. -/
private theorem lsbCompareAux_nil_left (acc : Ordering) (bs : List TapeSym) (h : bs ≠ []) :
    lsbCompareAux acc [] bs = .lt := by
  induction bs generalizing acc with
  | nil => contradiction
  | cons b bs ih =>
    cases bs with
    | nil => simp [lsbCompareAux]
    | cons b' bs' => rw [lsbCompareAux]; exact ih .lt (by simp)

/-- Helper: scanning non-empty `as` against `[]` always yields `.gt`. -/
private theorem lsbCompareAux_nil_right (acc : Ordering) (as : List TapeSym) (h : as ≠ []) :
    lsbCompareAux acc as [] = .gt := by
  induction as generalizing acc with
  | nil => contradiction
  | cons a as ih =>
    cases as with
    | nil => simp [lsbCompareAux]
    | cons a' as' => rw [lsbCompareAux]; exact ih .gt (by simp)

/-- Helper connecting `lsbCompareAux` on `encNat a` and `encNat b` with `compare a b`. -/
private theorem lsbCompareAux_encNat (a b : ℕ) (acc : Ordering) :
    lsbCompareAux acc (encNat a) (encNat b) =
      if a < b then .lt else if a > b then .gt else acc := by
  induction a using Nat.strong_induction_on generalizing b acc with
  | h a ih =>
    cases a with
    | zero =>
      cases b with
      | zero => simp [encNat, lsbCompareAux]
      | succ k =>
        rw [encNat]
        have hne : encNat (k + 1) ≠ [] := by rw [encNat]; simp
        rw [lsbCompareAux_nil_left acc _ hne]
        simp
    | succ j =>
      cases b with
      | zero =>
        rw [encNat]
        have hne : encNat (j + 1) ≠ [] := by rw [encNat]; simp
        rw [lsbCompareAux_nil_right acc _ hne]
        simp
      | succ k =>
        conv_lhs => rw [encNat, encNat]
        rw [lsbCompareAux]
        rw [ih ((j + 1) / 2) (by omega) ((k + 1) / 2)]
        by_cases hdiv_lt : (j + 1) / 2 < (k + 1) / 2
        · have hlt : j + 1 < k + 1 := by omega
          simp [hdiv_lt, hlt]
        · by_cases hdiv_gt : (j + 1) / 2 > (k + 1) / 2
          · have hgt : j + 1 > k + 1 := by omega
            have hnlt : ¬ (j + 1 < k + 1) := by omega
            simp [hdiv_lt, hdiv_gt, hgt, hnlt]
          · have hdiv_eq : (j + 1) / 2 = (k + 1) / 2 := by omega
            simp only [hdiv_lt, hdiv_gt, ↓reduceIte]
            by_cases hj : (j + 1) % 2 = 0 <;> by_cases hk : (k + 1) % 2 = 0
            · have heq : j + 1 = k + 1 := by omega
              simp [hk, heq]
            · have hlt : j + 1 < k + 1 := by omega
              simp [hj, hk, hlt]
            · have hgt : j + 1 > k + 1 := by omega
              have hnlt : ¬ (j + 1 < k + 1) := by omega
              simp [hj, hk, hgt, hnlt]
            · have heq : j + 1 = k + 1 := by omega
              simp [hk, heq]

/-- Exact correctness of little-endian unsigned comparison on `encNat`. -/
theorem lsbCompare_encNat (a b : ℕ) : lsbCompare (encNat a) (encNat b) = compare a b := by
  unfold lsbCompare
  rw [lsbCompareAux_encNat]
  split_ifs with h1 h2
  · exact (compare_lt_iff_lt.mpr h1).symm
  · exact (compare_gt_iff_gt.mpr h2).symm
  · have heq : a = b := by omega
    subst heq; simp

/-- Little-endian binary addition with carry bit. -/
def lsbAdd : Bool → List TapeSym → List TapeSym → List TapeSym
  | false, [], [] => []
  | true, [], [] => [TapeSym.b1]
  | c, [], b :: bs =>
      let bv := if b = TapeSym.b1 then 1 else 0
      let sum := bv + if c then 1 else 0
      (if sum % 2 = 0 then TapeSym.b0 else TapeSym.b1) :: lsbAdd (decide (sum ≥ 2)) [] bs
  | c, a :: as, [] =>
      let av := if a = TapeSym.b1 then 1 else 0
      let sum := av + if c then 1 else 0
      (if sum % 2 = 0 then TapeSym.b0 else TapeSym.b1) :: lsbAdd (decide (sum ≥ 2)) as []
  | c, a :: as, b :: bs =>
      let av := if a = TapeSym.b1 then 1 else 0
      let bv := if b = TapeSym.b1 then 1 else 0
      let sum := av + bv + if c then 1 else 0
      (if sum % 2 = 0 then TapeSym.b0 else TapeSym.b1) :: lsbAdd (decide (sum ≥ 2)) as bs

/-- Helper converting the encoded parity bit back to `m % 2`. -/
private theorem bitVal_mod (m : ℕ) :
    (if (if m % 2 = 0 then TapeSym.b0 else TapeSym.b1) = TapeSym.b1 then 1 else 0) = m % 2 := by
  rcases Nat.mod_two_eq_zero_or_one m with h | h <;> simp [h]

/-- Helper: `lsbAdd` with `a = 0` matches `encNat (b + c)`. -/
theorem lsbAdd_zero_left (b : ℕ) (c : Bool) :
    lsbAdd c [] (encNat b) = encNat (b + if c then 1 else 0) := by
  induction b using Nat.strong_induction_on generalizing c with
  | h b ih =>
    cases b with
    | zero => cases c <;> simp [encNat, lsbAdd]
    | succ k =>
      conv_lhs => rw [encNat, lsbAdd]
      rw [bitVal_mod (k + 1), ih ((k + 1) / 2) (by omega)]
      rcases Nat.mod_two_eq_zero_or_one (k + 1) with hm | hm <;> cases c
      · conv_rhs => simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]; rw [encNat]
        simp [hm]
      · conv_rhs => simp only [↓reduceIte]; rw [encNat]
        have h1 : (k + 1 + 1) % 2 = 1 := by omega
        have h2 : (k + 1 + 1) / 2 = (k + 1) / 2 := by omega
        simp [hm, h1, h2]
      · conv_rhs => simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]; rw [encNat]
        simp [hm]
      · conv_rhs => simp only [↓reduceIte]; rw [encNat]
        have h1 : (k + 1 + 1) % 2 = 0 := by omega
        have h2 : (k + 1 + 1) / 2 = (k + 1) / 2 + 1 := by omega
        simp [hm, h1, h2]

/-- Helper: `lsbAdd` with `b = 0` matches `encNat (a + c)`. -/
theorem lsbAdd_zero_right (a : ℕ) (c : Bool) :
    lsbAdd c (encNat a) [] = encNat (a + if c then 1 else 0) := by
  induction a using Nat.strong_induction_on generalizing c with
  | h a ih =>
    cases a with
    | zero => cases c <;> simp [encNat, lsbAdd]
    | succ k =>
      conv_lhs => rw [encNat, lsbAdd]
      rw [bitVal_mod (k + 1), ih ((k + 1) / 2) (by omega)]
      rcases Nat.mod_two_eq_zero_or_one (k + 1) with hm | hm <;> cases c
      · conv_rhs => simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]; rw [encNat]
        simp [hm]
      · conv_rhs => simp only [↓reduceIte]; rw [encNat]
        have h1 : (k + 1 + 1) % 2 = 1 := by omega
        have h2 : (k + 1 + 1) / 2 = (k + 1) / 2 := by omega
        simp [hm, h1, h2]
      · conv_rhs => simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]; rw [encNat]
        simp [hm]
      · conv_rhs => simp only [↓reduceIte]; rw [encNat]
        have h1 : (k + 1 + 1) % 2 = 0 := by omega
        have h2 : (k + 1 + 1) / 2 = (k + 1) / 2 + 1 := by omega
        simp [hm, h1, h2]

/-- Exact correctness of `lsbAdd`: `lsbAdd c (encNat a) (encNat b) = encNat (a + b + c)`. -/
theorem lsbAdd_encNat (a b : ℕ) (c : Bool) :
    lsbAdd c (encNat a) (encNat b) = encNat (a + b + if c then 1 else 0) := by
  induction a using Nat.strong_induction_on generalizing b c with
  | h a ih =>
    cases a with
    | zero => simpa [encNat] using lsbAdd_zero_left b c
    | succ j =>
      cases b with
      | zero => simpa [encNat] using lsbAdd_zero_right (j + 1) c
      | succ k =>
        conv_lhs => rw [encNat, encNat, lsbAdd]
        rw [bitVal_mod (j + 1), bitVal_mod (k + 1), ih ((j + 1) / 2) (by omega) ((k + 1) / 2)]
        have hpos : j + 1 + (k + 1) + (if c then 1 else 0) =
            (j + k + 1 + if c then 1 else 0) + 1 := by omega
        conv_rhs => rw [hpos, encNat]
        have hj1 : j + 1 = 2 * ((j + 1) / 2) + (j + 1) % 2 := (Nat.div_add_mod (j + 1) 2).symm
        have hk1 : k + 1 = 2 * ((k + 1) / 2) + (k + 1) % 2 := (Nat.div_add_mod (k + 1) 2).symm
        rcases Nat.mod_two_eq_zero_or_one (j + 1) with h1 | h1 <;>
        rcases Nat.mod_two_eq_zero_or_one (k + 1) with h2 | h2 <;>
        cases c <;> simp [h1, h2]
        all_goals
          first
          | (constructor <;> omega)
          | (have hrem : (j + k + 2) % 2 = 0 := by omega;
             have hdiv : (j + k + 2) / 2 = (j + 1) / 2 + (k + 1) / 2 := by omega;
             simp [hrem, hdiv])
          | (have hrem : (j + k + 3) % 2 = 1 := by omega;
             have hdiv : (j + k + 3) / 2 = (j + 1) / 2 + (k + 1) / 2 := by omega;
             simp [hrem, hdiv])
          | (have hrem : (j + k + 2) % 2 = 1 := by omega;
             have hdiv : (j + k + 2) / 2 = (j + 1) / 2 + (k + 1) / 2 := by omega;
             simp [hrem, hdiv])
          | (have hrem : (j + k + 3) % 2 = 0 := by omega;
             have hdiv : (j + k + 3) / 2 = (j + 1) / 2 + (k + 1) / 2 + 1 := by omega;
             simp [hrem, hdiv])
          | (have hrem : (j + k + 2) % 2 = 0 := by omega;
             have hdiv : (j + k + 2) / 2 = (j + 1) / 2 + (k + 1) / 2 + 1 := by omega;
             simp [hrem, hdiv])
          | (have hrem : (j + k + 3) % 2 = 1 := by omega;
             have hdiv : (j + k + 3) / 2 = (j + 1) / 2 + (k + 1) / 2 + 1 := by omega;
             simp [hrem, hdiv])

/-- Strip trailing `b0` symbols from a little-endian bit list. -/
def stripZeros : List TapeSym → List TapeSym
  | [] => []
  | s :: rest =>
      match stripZeros rest with
      | [] => if s = TapeSym.b0 then [] else [s]
      | r => s :: r

/-- Little-endian binary subtraction with borrow bit (valid when `a ≥ b + borrow`). -/
def lsbSubRaw : Bool → List TapeSym → List TapeSym → List TapeSym
  | _, [], _ => []
  | br, a :: as, [] =>
      let av := if a = TapeSym.b1 then 1 else 0
      let bv := if br then 1 else 0
      let d := (av + 2 - bv) % 2
      let br' := decide (av < bv)
      (if d = 0 then TapeSym.b0 else TapeSym.b1) :: lsbSubRaw br' as []
  | br, a :: as, b :: bs =>
      let av := if a = TapeSym.b1 then 1 else 0
      let bv := (if b = TapeSym.b1 then 1 else 0) + if br then 1 else 0
      let d := (av + 2 - bv % 2) % 2
      let br' := decide (av < bv)
      (if d = 0 then TapeSym.b0 else TapeSym.b1) :: lsbSubRaw br' as bs

/-- `stripZeros` is the identity on canonical encodings `encNat q`. -/
private theorem stripZeros_encNat (q : ℕ) : stripZeros (encNat q) = encNat q := by
  induction q using Nat.strong_induction_on with
  | h q ih =>
    cases q with
    | zero => simp [encNat, stripZeros]
    | succ k =>
      rw [encNat, stripZeros, ih ((k + 1) / 2) (by omega)]
      cases hq : encNat ((k + 1) / 2) with
      | nil =>
        have h0 : (k + 1) / 2 = 0 := by
          have := congrArg decNat hq; simpa [decNat_encNat, decNat] using this
        have hodd : (k + 1) % 2 ≠ 0 := by omega
        simp [hodd]
      | cons _ _ => rfl

/-- Stripping trailing zeros from a single-bit prepend over `encNat`. -/
private theorem stripZeros_cons_encNat (bit : ℕ) (q : ℕ) (hb : bit < 2) :
    stripZeros ((if bit = 0 then TapeSym.b0 else TapeSym.b1) :: encNat q) =
      encNat (2 * q + bit) := by
  rw [stripZeros, stripZeros_encNat]
  cases q with
  | zero =>
    simp only [encNat, Nat.mul_zero, Nat.zero_add]
    by_cases h0 : bit = 0
    · subst h0; simp [encNat]
    · have h1 : bit = 1 := by omega
      subst h1; simp [encNat]
  | succ k =>
    have hne : encNat (k + 1) ≠ [] := by rw [encNat]; simp
    cases hq : encNat (k + 1) with
    | nil => exact absurd hq hne
    | cons h t =>
      have hpos : 2 * (k + 1) + bit = (2 * k + 1 + bit) + 1 := by omega
      conv_rhs => rw [hpos, encNat]
      have hrem : (2 * k + 1 + bit + 1) % 2 = bit := by omega
      have hdiv : (2 * k + 1 + bit + 1) / 2 = k + 1 := by omega
      rw [hrem, hdiv, hq]

/-- Helper: `stripZeros` is idempotent on `lsbSubRaw br (encNat a) []` when `br ≤ a`. -/
private theorem stripZeros_lsbSubRaw_nil (a : ℕ) (br : Bool)
    (hle : (if br then 1 else 0) ≤ a) :
    stripZeros (lsbSubRaw br (encNat a) []) = encNat (a - if br then 1 else 0) := by
  induction a using Nat.strong_induction_on generalizing br with
  | h a ih =>
    cases a with
    | zero =>
      cases br
      · simp [encNat, lsbSubRaw, stripZeros]
      · simp at hle
    | succ j =>
      conv_lhs => rw [encNat, lsbSubRaw]
      rw [bitVal_mod (j + 1)]
      have hj1 : j + 1 = 2 * ((j + 1) / 2) + (j + 1) % 2 := (Nat.div_add_mod (j + 1) 2).symm
      have hle' : (if decide ((j + 1) % 2 < if br then 1 else 0) then 1 else 0) ≤ (j + 1) / 2 := by
        rcases Nat.mod_two_eq_zero_or_one (j + 1) with h1 | h1 <;> cases br
        · simp [h1]
        · simp [h1]; omega
        · simp [h1]
        · simp [h1]
      have hrec := ih ((j + 1) / 2) (by omega) _ hle'
      rw [stripZeros, hrec]
      set q := (j + 1) / 2 - if decide ((j + 1) % 2 < if br then 1 else 0) then 1 else 0
      set bit := ((j + 1) % 2 + 2 - if br then 1 else 0) % 2
      have hbit : bit < 2 := by omega
      have hident : 2 * q + bit = j + 1 - if br then 1 else 0 := by
        rcases Nat.mod_two_eq_zero_or_one (j + 1) with h1 | h1 <;>
        cases br <;> simp [q, bit, h1] <;> omega
      rw [← hident, ← stripZeros_cons_encNat bit q hbit, stripZeros, stripZeros_encNat]

/-- Exact correctness of little-endian binary subtraction with trailing-zero stripping:
whenever `b + br ≤ a`, `stripZeros (lsbSubRaw br (encNat a) (encNat b)) = encNat (a - b - br)`. -/
theorem stripZeros_lsbSubRaw_encNat (a b : ℕ) (br : Bool)
    (hle : b + (if br then 1 else 0) ≤ a) :
    stripZeros (lsbSubRaw br (encNat a) (encNat b)) =
      encNat (a - b - if br then 1 else 0) := by
  induction a using Nat.strong_induction_on generalizing b br with
  | h a ih =>
    cases a with
    | zero =>
      have hb0 : b = 0 := by omega
      have hbr0 : br = false := by cases br <;> simp_all
      subst hb0; subst hbr0
      simp [encNat, lsbSubRaw, stripZeros]
    | succ j =>
      cases b with
      | zero =>
        simpa [encNat] using stripZeros_lsbSubRaw_nil (j + 1) br (by omega)
      | succ k =>
        conv_lhs => rw [encNat, encNat, lsbSubRaw]
        rw [bitVal_mod (j + 1), bitVal_mod (k + 1)]
        have hj1 : j + 1 = 2 * ((j + 1) / 2) + (j + 1) % 2 := (Nat.div_add_mod (j + 1) 2).symm
        have hk1 : k + 1 = 2 * ((k + 1) / 2) + (k + 1) % 2 := (Nat.div_add_mod (k + 1) 2).symm
        set bv := (k + 1) % 2 + if br then 1 else 0
        have hle' : (k + 1) / 2 + (if decide ((j + 1) % 2 < bv) then 1 else 0) ≤ (j + 1) / 2 := by
          rcases Nat.mod_two_eq_zero_or_one (j + 1) with h1 | h1 <;>
          rcases Nat.mod_two_eq_zero_or_one (k + 1) with h2 | h2 <;>
          cases br <;> simp [bv, h1, h2] at hle hj1 hk1 ⊢ <;> omega
        have hrec := ih ((j + 1) / 2) (by omega) ((k + 1) / 2) _ hle'
        rw [stripZeros, hrec]
        set q := (j + 1) / 2 - (k + 1) / 2 - if decide ((j + 1) % 2 < bv) then 1 else 0
        set bit := ((j + 1) % 2 + 2 - bv % 2) % 2
        have hbit : bit < 2 := by omega
        have hident : 2 * q + bit = j + 1 - (k + 1) - if br then 1 else 0 := by
          rcases Nat.mod_two_eq_zero_or_one (j + 1) with h1 | h1 <;>
          rcases Nat.mod_two_eq_zero_or_one (k + 1) with h2 | h2 <;>
          cases br <;> simp [q, bit, bv, h1, h2] at hle hj1 hk1 ⊢ <;> omega
        rw [← hident, ← stripZeros_cons_encNat bit q hbit, stripZeros, stripZeros_encNat]

/-- Canonical tape layout with `#` left sentinel at cell `0` and payload `xs` starting at cell `1`,
with head positioned at cell `1` (or `blank` if `xs = []`). -/
def payloadTape (xs : List TapeSym) : Tape TapeSym :=
  ⟨[TapeSym.mark], xs.head?.getD TapeSym.blank, xs.tail⟩

/-- Span of `payloadTape xs` is `max 2 (xs.length + 1)`. -/
theorem span_payloadTape (xs : List TapeSym) :
    (payloadTape xs).span = max 2 (xs.length + 1) := by
  cases xs with
  | nil => simp [payloadTape, Tape.span]
  | cons a rest => simp [payloadTape, Tape.span]; omega

/-! ## Section 7: Composable 6-Tape Turing Machine Subroutines for RAM Simulation -/

/-- Pure signed integer arithmetic specification matching our little-endian tape codec:
computes `encInt (if isSub then a - b else a + b)` directly from `encInt a` and `encInt b` using
`lsbAdd`, `lsbCompare`, `lsbSubRaw`, and `stripZeros`. -/
theorem encInt_add_sub_spec (a b : ℤ) (isSub : Bool) :
    let s3 : Bool := decide (a < 0)
    let s4 : Bool := if isSub then !decide (b < 0) else decide (b < 0)
    let target : ℤ := if isSub then a - b else a + b
    encInt target =
      if s3 = s4 then
        match lsbAdd false (encNat a.natAbs) (encNat b.natAbs) with
        | [] => [TapeSym.pos]
        | bits => (if s3 then TapeSym.neg else TapeSym.pos) :: bits
      else
        match lsbCompare (encNat a.natAbs) (encNat b.natAbs) with
        | .eq => [TapeSym.pos]
        | .gt =>
            (if s3 then TapeSym.neg else TapeSym.pos) ::
              stripZeros (lsbSubRaw false (encNat a.natAbs) (encNat b.natAbs))
        | .lt =>
            (if s4 then TapeSym.neg else TapeSym.pos) ::
              stripZeros (lsbSubRaw false (encNat b.natAbs) (encNat a.natAbs)) := by
  dsimp only
  rw [lsbAdd_encNat, lsbCompare_encNat]
  simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
  by_cases hsame : decide (a < 0) = (if isSub then !decide (b < 0) else decide (b < 0))
  · simp only [hsame, ↓reduceIte]
    by_cases h0 : a.natAbs + b.natAbs = 0
    · have ha0 : a = 0 := by omega
      have hb0 : b = 0 := by omega
      subst ha0; subst hb0
      cases isSub <;> simp [encInt, encNat]
    · have hne : encNat (a.natAbs + b.natAbs) ≠ [] := by
        cases hm : a.natAbs + b.natAbs with
        | zero => omega
        | succ m => rw [encNat]; simp
      cases hbits : encNat (a.natAbs + b.natAbs) with
      | nil => exact absurd hbits hne
      | cons h t =>
        rw [← hbits]
        unfold encInt
        have habs : (if isSub then a - b else a + b).natAbs = a.natAbs + b.natAbs := by
          cases isSub <;> by_cases ha : a < 0 <;> by_cases hb : b < 0 <;>
            simp [ha, hb] at hsame ⊢ <;> omega
        rw [habs]
        cases isSub with
        | false =>
          by_cases ha : a < 0 <;> by_cases hb : b < 0
          · have ht : a + b < 0 := by omega
            simp [ht, hb]
          · simp [ha, hb] at hsame
          · simp [ha, hb] at hsame
          · have ht : ¬ a + b < 0 := by omega
            simp [ht, hb]
        | true =>
          by_cases ha : a < 0 <;> by_cases hb : b < 0
          · simp [ha, hb] at hsame
          · have ht : a - b < 0 := by omega
            simp [ht, hb]
          · have ht : ¬ a - b < 0 := by omega
            simp [ht, hb]
          · simp [ha, hb] at hsame
  · simp only [hsame, ↓reduceIte]
    cases hcmp : compare a.natAbs b.natAbs with
    | eq =>
      have hab : a.natAbs = b.natAbs := compare_eq_iff_eq.mp hcmp
      have ht0 : (if isSub then a - b else a + b) = 0 := by
        cases isSub <;> by_cases ha : a < 0 <;> by_cases hb : b < 0 <;>
          simp [ha, hb] at hsame ⊢ <;> omega
      rw [ht0]; exact encInt_zero
    | gt =>
      have hgt : b.natAbs < a.natAbs := compare_gt_iff_gt.mp hcmp
      rw [stripZeros_lsbSubRaw_encNat a.natAbs b.natAbs false (by simp; omega)]
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.sub_zero]
      unfold encInt
      have habs : (if isSub then a - b else a + b).natAbs = a.natAbs - b.natAbs := by
        cases isSub <;> by_cases ha : a < 0 <;> by_cases hb : b < 0 <;>
          simp [ha, hb] at hsame ⊢ <;> omega
      rw [habs]
      cases isSub with
      | false =>
        by_cases ha : a < 0 <;> by_cases hb : b < 0 <;>
          simp only [ha, hb, Bool.false_eq_true, ↓reduceIte, decide_true, decide_false] at hsame ⊢
        · contradiction
        · have ht : a + b < 0 := by omega
          simp [ht]
        · have ht : ¬ a + b < 0 := by omega
          simp [ht]
        · contradiction
      | true =>
        by_cases ha : a < 0 <;> by_cases hb : b < 0 <;>
          simp only [ha, hb, ↓reduceIte, decide_true, decide_false,
            Bool.not_true, Bool.not_false] at hsame ⊢
        · have ht : a - b < 0 := by omega
          simp [ht]
        · contradiction
        · contradiction
        · have ht : ¬ a - b < 0 := by omega
          simp [ht]
    | lt =>
      have hlt : a.natAbs < b.natAbs := compare_lt_iff_lt.mp hcmp
      rw [stripZeros_lsbSubRaw_encNat b.natAbs a.natAbs false (by simp; omega)]
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.sub_zero]
      unfold encInt
      have habs : (if isSub then a - b else a + b).natAbs = b.natAbs - a.natAbs := by
        cases isSub <;> by_cases ha : a < 0 <;> by_cases hb : b < 0 <;>
          simp [ha, hb] at hsame ⊢ <;> omega
      rw [habs]
      cases isSub with
      | false =>
        by_cases ha : a < 0 <;> by_cases hb : b < 0 <;>
          simp only [ha, hb, Bool.false_eq_true, ↓reduceIte, decide_true, decide_false] at hsame ⊢
        · contradiction
        · have ht : ¬ a + b < 0 := by omega
          simp [ht]
        · have ht : a + b < 0 := by omega
          simp [ht]
        · contradiction
      | true =>
        by_cases ha : a < 0 <;> by_cases hb : b < 0 <;>
          simp only [ha, hb, ↓reduceIte, decide_true, decide_false,
            Bool.not_true, Bool.not_false] at hsame ⊢
        · have ht : ¬ a - b < 0 := by omega
          simp [ht]
        · contradiction
        · contradiction
        · have ht : a - b < 0 := by omega
          simp [ht]

/-- Canonical tape invariant for a work tape (`tapes 1..5`) positioned at cell `1` immediately
right of the `#` left sentinel (`TapeSym.mark`), holding non-blank/non-mark payload `xs`
followed only by trailing blanks `rs`. -/
def HasPayload (xs : List TapeSym) (t : Tape TapeSym) : Prop :=
  (∀ s ∈ xs, s ≠ TapeSym.blank ∧ s ≠ TapeSym.mark) ∧
  ∃ rs : List TapeSym, (∀ s ∈ rs, s = TapeSym.blank) ∧
    t = ⟨[TapeSym.mark], (xs ++ rs).head?.getD TapeSym.blank, (xs ++ rs).tail⟩

/-- Every `encNat n` satisfies the non-blank/non-mark payload symbol condition. -/
theorem encNat_valid_payload (n : ℕ) :
    ∀ s ∈ encNat n, s ≠ TapeSym.blank ∧ s ≠ TapeSym.mark := by
  intro s hs
  rcases encNat_mem_bits hs with rfl | rfl <;> simp

/-- Every `encInt z` satisfies the non-blank/non-mark payload symbol condition. -/
theorem encInt_valid_payload (z : ℤ) :
    ∀ s ∈ encInt z, s ≠ TapeSym.blank ∧ s ≠ TapeSym.mark := by
  intro s hs
  have h := encInt_mem_valid z hs
  exact ⟨h.1, h.2.2.2⟩

/-- Every `encMem mem` satisfies the non-blank/non-mark payload symbol condition. -/
theorem encMem_valid_payload (mem : List (ℕ × ℤ)) :
    ∀ s ∈ encMem mem, s ≠ TapeSym.blank ∧ s ≠ TapeSym.mark := by
  intro s hs
  simp only [encMem, List.mem_flatMap] at hs
  obtain ⟨p, _, hp⟩ := hs
  simp only [encEntry, List.mem_append, List.mem_singleton] at hp
  rcases hp with ((h1 | h2) | h3) | h4
  · exact encNat_valid_payload p.1 s h1
  · subst h2; simp
  · exact encInt_valid_payload p.2 s h3
  · subst h4; simp

/-- `HasPayload xs t` implies `xs.length + 1 ≤ t.span`. -/
theorem HasPayload.len_le_span {xs : List TapeSym} {t : Tape TapeSym} (h : HasPayload xs t) :
    xs.length + 1 ≤ t.span := by
  obtain ⟨_, rs, _, rfl⟩ := h
  simp only [Tape.span, List.length_singleton]
  cases xs with
  | nil => simp; omega
  | cons a rest => simp; omega

/-- Helper: tape cursor positioned at offset `p` inside `xs` (with reversed prefix `pre`,
remaining suffix `suf`, and trailing blanks `rs`). -/
def cursorTape (pre suf rs : List TapeSym) : Tape TapeSym :=
  ⟨pre ++ [TapeSym.mark], (suf ++ rs).head?.getD TapeSym.blank, (suf ++ rs).tail⟩

/-- At `pre = []`, `cursorTape [] xs rs` is the canonical start-of-payload tape. -/
theorem cursorTape_nil (xs rs : List TapeSym) :
    cursorTape [] xs rs = ⟨[TapeSym.mark], (xs ++ rs).head?.getD TapeSym.blank, (xs ++ rs).tail⟩ :=
  rfl

/-- Span of `cursorTape pre suf rs` is bounded by `pre.length + suf.length + rs.length + 2`. -/
theorem span_cursorTape_le (pre suf rs : List TapeSym) :
    (cursorTape pre suf rs).span ≤ pre.length + suf.length + rs.length + 2 := by
  unfold cursorTape Tape.span
  simp only [List.length_append, List.length_singleton]
  cases h : suf ++ rs with
  | nil => simp; omega
  | cons a rest =>
    have hlen : (a :: rest).length = suf.length + rs.length := by rw [← h, List.length_append]
    simp only [List.tail_cons, List.length_cons] at hlen ⊢
    omega

/-- Moving `cursorTape pre (a :: suf) rs` right after writing `b` yields
`cursorTape (b :: pre) suf rs`. -/
theorem cursorTape_step_right_cons (pre : List TapeSym) (a b : TapeSym)
    (suf rs : List TapeSym) :
    (cursorTape pre (a :: suf) rs).step TapeSym.blank b .R =
      cursorTape (b :: pre) suf rs := by
  unfold cursorTape Tape.step Tape.write Tape.move Tape.moveRight
  cases h : suf ++ rs with
  | nil => simp [h]
  | cons c cs => simp [h]

/-- Moving `cursorTape pre [] rs` right after writing `b` (when `rs` is all blank) yields
`cursorTape (b :: pre) [] rs.tail`. -/
theorem cursorTape_step_right_nil (pre : List TapeSym) (b : TapeSym)
    (rs : List TapeSym) (hrs : ∀ s ∈ rs, s = TapeSym.blank) :
    (cursorTape pre [] rs).step TapeSym.blank b .R =
      cursorTape (b :: pre) [] rs.tail := by
  unfold cursorTape Tape.step Tape.write Tape.move Tape.moveRight
  cases rs with
  | nil => simp
  | cons r rs' =>
    cases rs' with
    | nil => simp
    | cons r2 rs'' =>
      have hr2 : r2 = TapeSym.blank := hrs r2 (by simp)
      simp [hr2]

/-- Moving `cursorTape (a :: pre) suf rs` left after writing `b` (when `suf` is empty and
`rs` is all blank and `b = blank`) yields `cursorTape pre [a] (blank :: rs)` — more generally,
writing `b` and moving left yields `cursorTape pre (a :: b :: suf) rs` when `suf` is non-empty! -/
theorem cursorTape_step_left_cons (a : TapeSym) (pre : List TapeSym) (b : TapeSym)
    (suf rs : List TapeSym) (hsuf : suf ≠ [] ∨ b = TapeSym.blank)
    (hrs : ∀ s ∈ rs, s = TapeSym.blank) :
    (cursorTape (a :: pre) suf rs).step TapeSym.blank b .L =
      match suf with
      | [] => cursorTape pre [a] (TapeSym.blank :: rs.tail)
      | _ :: suf' => cursorTape pre (a :: b :: suf') rs := by
  unfold cursorTape Tape.step Tape.write Tape.move Tape.moveLeft
  cases suf with
  | nil =>
    rcases hsuf with hne | rfl
    · exact absurd rfl hne
    · cases rs with
      | nil => simp
      | cons r rs' => simp
  | cons c suf' =>
    simp

/-- Helper: moving `cursorTape [] suf rs` left (preserving head) lands on `#` (`mark`), and
then moving right lands back on `cursorTape [] suf rs`! -/
theorem cursorTape_hit_mark_bounce (suf rs : List TapeSym) (hrs : ∀ s ∈ rs, s = TapeSym.blank) :
    let t := cursorTape [] suf rs
    ((t.step TapeSym.blank t.head .L).step TapeSym.blank TapeSym.mark .R) = t := by
  unfold cursorTape Tape.step Tape.write Tape.move Tape.moveLeft Tape.moveRight
  cases suf with
  | nil =>
    cases rs with
    | nil => simp
    | cons r rs' =>
      have hr : r = TapeSym.blank := hrs r (by simp)
      simp [hr]
  | cons a suf' => simp

/-- Helper: stationary multi-tape action leaving all 6 tapes unchanged. -/
def stayAll6 (s : Fin 6 → TapeSym) : Fin 6 → TapeSym × Dir :=
  fun i => (s i, .S)

/-- Helper: update a single tape `idx : Fin 6` in an action tuple. -/
def act1 (s : Fin 6 → TapeSym) (idx : Fin 6) (sym : TapeSym) (dir : Dir) :
    Fin 6 → TapeSym × Dir :=
  fun i => if i = idx then (sym, dir) else (s i, .S)

/-- Helper: update two distinct tapes `i₁, i₂ : Fin 6` in an action tuple. -/
def act2 (s : Fin 6 → TapeSym) (i₁ : Fin 6) (a₁ : TapeSym) (d₁ : Dir)
    (i₂ : Fin 6) (a₂ : TapeSym) (d₂ : Dir) : Fin 6 → TapeSym × Dir :=
  fun i => if i = i₁ then (a₁, d₁) else if i = i₂ then (a₂, d₂) else (s i, .S)

/-- Helper: update three distinct tapes `i₁, i₂, i₃ : Fin 6` in an action tuple. -/
def act3 (s : Fin 6 → TapeSym) (i₁ : Fin 6) (a₁ : TapeSym) (d₁ : Dir)
    (i₂ : Fin 6) (a₂ : TapeSym) (d₂ : Dir)
    (i₃ : Fin 6) (a₃ : TapeSym) (d₃ : Dir) : Fin 6 → TapeSym × Dir :=
  fun i =>
    if i = i₁ then (a₁, d₁)
    else if i = i₂ then (a₂, d₂)
    else if i = i₃ then (a₃, d₃)
    else (s i, .S)

/-- Extract the `which`-th static literal (`which = 0, 1, 2`) from an instruction `ins` as a
symbol list over `TapeSym` for `ramToTM`:
- `0`: destination/address register `encNat r`
- `1`: first source register `encNat r` (or immediate value `encInt val` for `loadImm`)
- `2`: second source register `encNat r` (for `add`/`sub`). -/
def instrLit (ins : CRInstr) (which : Fin 3) : List TapeSym :=
  match ins, which.val with
  | .loadImm dst _, 0 => encNat dst
  | .loadImm _ val, 1 => encInt val
  | .load dst _, 0 => encNat dst
  | .load _ src, 1 => encNat src
  | .store dst _, 0 => encNat dst
  | .store _ src, 1 => encNat src
  | .loadInd dst _, 0 => encNat dst
  | .loadInd _ addrReg, 1 => encNat addrReg
  | .storeInd addrReg _, 0 => encNat addrReg
  | .storeInd _ src, 1 => encNat src
  | .add dst _ _, 0 => encNat dst
  | .add _ lhs _, 1 => encNat lhs
  | .add _ _ rhs, 2 => encNat rhs
  | .sub dst _ _, 0 => encNat dst
  | .sub _ lhs _, 1 => encNat lhs
  | .sub _ _ rhs, 2 => encNat rhs
  | .jz condReg _, 0 => encNat condReg
  | _, _ => []

/-- Every static literal `instrLit ins which` has length bounded by `ins.constBound`. -/
theorem instrLit_length_le (ins : CRInstr) (which : Fin 3) :
    (instrLit ins which).length ≤ ins.constBound := by
  rcases which with ⟨w, hw⟩
  have hw3 : w = 0 ∨ w = 1 ∨ w = 2 := by omega
  rcases hw3 with rfl | rfl | rfl <;> cases ins <;>
    simp [instrLit, CRInstr.constBound, encNat_length, encInt_length] <;> omega

/-- Every symbol in `instrLit ins which` is neither `blank` nor `mark`. -/
theorem instrLit_valid (ins : CRInstr) (which : Fin 3) :
    ∀ s ∈ instrLit ins which, s ≠ TapeSym.blank ∧ s ≠ TapeSym.mark := by
  rcases which with ⟨w, hw⟩
  have hw3 : w = 0 ∨ w = 1 ∨ w = 2 := by omega
  rcases hw3 with rfl | rfl | rfl <;> cases ins
  all_goals
    simp only [instrLit]
    first
    | exact encNat_valid_payload _
    | exact encInt_valid_payload _
    | (intro s hs; simp at hs)

/-- Sub-phase for the associative-memory lookup subroutine `lookupMem` on Tape 1 against Tape 2,
writing the most recently matched value onto Tape 3 (`dst4 = false`) or Tape 4 (`dst4 = true`). -/
inductive LookupPh where
  -- Erase target value tape before scan.
  | eraseDst
  -- Rewind target value tape to `#` and write default `[pos]` (`0`).
  | rewDstInit
  -- Write default `pos` on target value tape.
  | writeDefZero
  -- Rewind target value tape back to `#` after writing default `0`.
  | rewDefZero
  -- Compare current entry key on Tape 1 against Tape 2 symbol-by-symbol.
  | cmpKey
  -- Key matched (`Tape 1 = sep`, `Tape 2 = blank`): rewind Tape 2 to `#`.
  | rew2Match
  -- Erase previous value on target tape before copying new matched value.
  | eraseDstMatch
  -- Rewind target tape to `#` before copying new matched value.
  | rewDstMatch
  -- Copy value symbols from Tape 1 to target tape until `term`.
  | copyVal
  -- Rewind target tape to `#` after copying matched value, then resume scan on Tape 1.
  | rewDstDone
  -- Key mismatched: rewind Tape 2 to `#`.
  | rew2Miss
  -- Skip rest of mismatched entry on Tape 1 until past `term`.
  | skipEntry
  -- Finished scanning Tape 1 (hit `blank`): rewind Tape 1 to `#`.
  | rew1Done
  deriving DecidableEq, Repr

/-- Explicit `Fintype` instance for `LookupPh`. -/
instance : Fintype LookupPh where
  elems := {.eraseDst, .rewDstInit, .writeDefZero, .rewDefZero, .cmpKey, .rew2Match,
    .eraseDstMatch, .rewDstMatch, .copyVal, .rewDstDone, .rew2Miss, .skipEntry, .rew1Done}
  complete := fun p => by cases p <;> simp

/-- Sub-phase for appending `(Tape 2, src)` to Tape 1. -/
inductive AppendPh where
  -- Seek right end (`blank`) of Tape 1.
  | seekEnd
  -- Copy address bits from Tape 2 onto Tape 1.
  | copyKey
  -- Copy value symbols from source tape (`3` or `5`) onto Tape 1.
  | copyVal
  -- Rewind Tape 1 to `#`.
  | rew1
  -- Rewind Tape 2 to `#`.
  | rew2
  -- Rewind source tape to `#`.
  | rewSrc
  deriving DecidableEq, Repr

/-- Explicit `Fintype` instance for `AppendPh`. -/
instance : Fintype AppendPh where
  elems := {.seekEnd, .copyKey, .copyVal, .rew1, .rew2, .rewSrc}
  complete := fun p => by cases p <;> simp

/-- Sub-phase for converting signed integer on Tape 3 or 4 (`src4`) to unsigned address on Tape 2. -/
inductive CopyAddrPh where
  -- Erase Tape 2.
  | erase2
  -- Rewind Tape 2 to `#`.
  | rew2
  -- Inspect sign bit on source tape (`neg` => leave Tape 2 empty `0`; `pos` => copy magnitude).
  | readSign
  -- Copy magnitude bits from source tape to Tape 2.
  | copyBits
  -- Rewind Tape 2 to `#`.
  | rew2End
  -- Rewind source tape to `#`.
  | rewSrcEnd
  deriving DecidableEq, Repr

/-- Explicit `Fintype` instance for `CopyAddrPh`. -/
instance : Fintype CopyAddrPh where
  elems := {.erase2, .rew2, .readSign, .copyBits, .rew2End, .rewSrcEnd}
  complete := fun p => by cases p <;> simp

/-- Sub-phase for signed little-endian addition/subtraction (`Tape 3 ± Tape 4 → Tape 5`). -/
inductive ArithPh where
  -- Erase Tape 5.
  | erase5
  -- Rewind Tape 5 to `#`.
  | rew5
  -- Read signs of Tape 3 and Tape 4 (advance both past sign).
  | readSigns
  -- Same-sign check: inspect first magnitude bits; if both blank write `[pos]`, else write sign.
  | addCheckZero (signNeg : Bool)
  -- Same-sign ripple-carry addition loop (`Tape 3 + Tape 4 → Tape 5`).
  | addLoop (carry : Bool)
  -- Opposite-sign magnitude comparison scan (L→R).
  | cmpLoop (s3 s4 : Bool) (ord : Ordering)
  -- Rewind Tape 3 to `#` after comparison, then advance 1 cell past sign.
  | cmpRew3 (s3 s4 : Bool) (ord : Ordering)
  -- Advance Tape 3 one cell past sign after rewinding.
  | cmpSkip3 (s3 s4 : Bool) (ord : Ordering)
  -- Rewind Tape 4 to `#` after comparison.
  | cmpRew4 (s3 s4 : Bool) (ord : Ordering)
  -- Advance Tape 4 one cell past sign, write result sign on Tape 5, and enter `subLoop`.
  | cmpSkip4 (s3 s4 : Bool) (ord : Ordering)
  -- Ripple-borrow subtraction loop (`swap = false` => `Tape 3 - Tape 4`, `swap = true` => `4 - 3`).
  | subLoop (swap : Bool) (borrow : Bool)
  -- Step left from right end of Tape 5, stripping trailing `b0` bits.
  | stripZeros
  -- Rewind Tape 3 to `#`.
  | rew3
  -- Rewind Tape 4 to `#`.
  | rew4
  -- Rewind Tape 5 to `#`.
  | rew5End
  deriving DecidableEq, Repr

/-- Explicit `Fintype` instance for `Ordering`. -/
instance instFintypeOrdering : Fintype Ordering where
  elems := {.lt, .eq, .gt}
  complete := fun o => by cases o <;> simp

/-- Explicit `Fintype` instance for `ArithPh`. -/
instance : Fintype ArithPh :=
  let T1 := Unit ⊕ Unit ⊕ Unit ⊕ Bool ⊕ Bool
  let T2 := (Bool × Bool × Ordering) ⊕ (Bool × Bool × Ordering) ⊕ (Bool × Bool × Ordering) ⊕
    (Bool × Bool × Ordering) ⊕ (Bool × Bool × Ordering)
  let T3 := (Bool × Bool) ⊕ Unit ⊕ Unit ⊕ Unit ⊕ Unit
  Fintype.ofEquiv (T1 ⊕ T2 ⊕ T3)
    { toFun := fun
        | .inl (.inl ()) => .erase5
        | .inl (.inr (.inl ())) => .rew5
        | .inl (.inr (.inr (.inl ()))) => .readSigns
        | .inl (.inr (.inr (.inr (.inl b)))) => .addCheckZero b
        | .inl (.inr (.inr (.inr (.inr c)))) => .addLoop c
        | .inr (.inl (.inl (a, b, o))) => .cmpLoop a b o
        | .inr (.inl (.inr (.inl (a, b, o)))) => .cmpRew3 a b o
        | .inr (.inl (.inr (.inr (.inl (a, b, o))))) => .cmpSkip3 a b o
        | .inr (.inl (.inr (.inr (.inr (.inl (a, b, o)))))) => .cmpRew4 a b o
        | .inr (.inl (.inr (.inr (.inr (.inr (a, b, o)))))) => .cmpSkip4 a b o
        | .inr (.inr (.inl (s, b))) => .subLoop s b
        | .inr (.inr (.inr (.inl ()))) => .stripZeros
        | .inr (.inr (.inr (.inr (.inl ())))) => .rew3
        | .inr (.inr (.inr (.inr (.inr (.inl ()))))) => .rew4
        | .inr (.inr (.inr (.inr (.inr (.inr ()))))) => .rew5End
      invFun := fun
        | .erase5 => .inl (.inl ())
        | .rew5 => .inl (.inr (.inl ()))
        | .readSigns => .inl (.inr (.inr (.inl ())))
        | .addCheckZero b => .inl (.inr (.inr (.inr (.inl b))))
        | .addLoop c => .inl (.inr (.inr (.inr (.inr c))))
        | .cmpLoop a b o => .inr (.inl (.inl (a, b, o)))
        | .cmpRew3 a b o => .inr (.inl (.inr (.inl (a, b, o))))
        | .cmpSkip3 a b o => .inr (.inl (.inr (.inr (.inl (a, b, o)))))
        | .cmpRew4 a b o => .inr (.inl (.inr (.inr (.inr (.inl (a, b, o))))))
        | .cmpSkip4 a b o => .inr (.inl (.inr (.inr (.inr (.inr (a, b, o))))))
        | .subLoop s b => .inr (.inr (.inl (s, b)))
        | .stripZeros => .inr (.inr (.inr (.inl ())))
        | .rew3 => .inr (.inr (.inr (.inr (.inl ()))))
        | .rew4 => .inr (.inr (.inr (.inr (.inr (.inl ())))))
        | .rew5End => .inr (.inr (.inr (.inr (.inr (.inr ())))))
      left_inv := fun x => by
        rcases x with
          (⟨⟩ | ⟨⟩ | ⟨⟩ | b | c) |
          (⟨a, b, o⟩ | ⟨a, b, o⟩ | ⟨a, b, o⟩ | ⟨a, b, o⟩ | ⟨a, b, o⟩) |
          (⟨s, b⟩ | ⟨⟩ | ⟨⟩ | ⟨⟩ | ⟨⟩) <;> rfl
      right_inv := fun p => by cases p <;> rfl }

/-- Sub-phase for startup initialization of Tape 1 (`initMem x`) from Tape 0 (`x`). -/
inductive InitPh where
  -- Place `#` left sentinels on Tapes 1..5 and step right onto cell 1.
  | putMarks
  -- Initialize Tape 3 with `encNat 9 = [b1, b0, b0, b1]` (address counter offset).
  | putAddr (idx : Fin 4)
  -- Rewind Tape 3 to `#` after writing `encNat 9`.
  | rew3Init
  -- Inspect current Tape 0 bit (`b0`/`b1` => emit entry, `blank` => emit `(0, n)`).
  | loopRead
  -- Increment length counter on Tape 2 (`0 .. n`).
  | inc2 (bitVal : Bool)
  -- Rewind Tape 2 to `#` after increment.
  | rew2Inc (bitVal : Bool)
  -- Increment address counter on Tape 3 (`9 .. 9 + n`).
  | inc3 (bitVal : Bool)
  -- Rewind Tape 3 to `#` after increment.
  | rew3Inc (bitVal : Bool)
  -- Copy address counter from Tape 3 onto Tape 1.
  | copyKey (bitVal : Bool)
  -- Write value (`pos` or `pos, b1`) and `term` onto Tape 1.
  | writeVal1 (bitVal : Bool)
  -- Write `b1` (for bit `true`) or `term` (for bit `false`).
  | writeVal2 (bitVal : Bool)
  -- Write `term` for bit `true`.
  | writeVal3
  -- Rewind Tape 3 to `#` and step Tape 0 right.
  | rew3Next
  -- End of Tape 0: write `sep` (empty address `0`) on Tape 1.
  | finalSep
  -- Write `pos` sign for `x.length` on Tape 1.
  | finalSign
  -- Copy `x.length` bits from Tape 2 onto Tape 1.
  | finalCopyLen
  -- Rewind Tape 1 to `#`.
  | finalRew1
  -- Rewind Tape 2 to `#`.
  | finalRew2
  -- Erase Tape 2.
  | finalErase2
  -- Rewind Tape 2 to `#` and enter `dispatch 0`.
  | finalRew2End
  deriving DecidableEq, Repr

/-- Explicit `Fintype` instance for `InitPh`. -/
instance : Fintype InitPh where
  elems := {.putMarks, .putAddr 0, .putAddr 1, .putAddr 2, .putAddr 3, .rew3Init, .loopRead,
    .inc2 false, .inc2 true, .rew2Inc false, .rew2Inc true,
    .inc3 false, .inc3 true, .rew3Inc false, .rew3Inc true,
    .copyKey false, .copyKey true, .writeVal1 false, .writeVal1 true, .writeVal2 false,
    .writeVal2 true, .writeVal3, .rew3Next, .finalSep, .finalSign, .finalCopyLen, .finalRew1,
    .finalRew2, .finalErase2, .finalRew2End}
  complete := fun p => by
    cases p with
    | putAddr i =>
      rcases i with ⟨v, hv⟩
      match v, hv with
      | 0, _ => simp
      | 1, _ => simp
      | 2, _ => simp
      | 3, _ => simp
    | inc2 b => cases b <;> simp
    | rew2Inc b => cases b <;> simp
    | inc3 b => cases b <;> simp
    | rew3Inc b => cases b <;> simp
    | copyKey b => cases b <;> simp
    | writeVal1 b => cases b <;> simp
    | writeVal2 b => cases b <;> simp
    | _ => simp

/-- Finite control state of the concrete 6-tape RAM simulator `ramToTM P`. -/
inductive SimState (P : CRProgram) where
  -- Startup phase converting Tape 0 input `x` into `initMem x` on Tape 1.
  | init (ph : InitPh)
  -- Micro-program step `(pc, stepIdx)` executing `P[pc]?`.
  | exec (pc : Fin (P.length + 1)) (stepIdx : Fin 8)
  -- Subroutine: erase tape `t` (`2` or `3`) and write `which`-th static literal of `P[pc]`.
  | litErase (pc : Fin (P.length + 1)) (ret : Fin 8) (to3 : Bool) (which : Fin 3)
  | litRew (pc : Fin (P.length + 1)) (ret : Fin 8) (to3 : Bool) (which : Fin 3)
  | litWrite (pc : Fin (P.length + 1)) (ret : Fin 8) (to3 : Bool) (which : Fin 3)
      (idx : Fin (P.constBound + 1))
  | litRewEnd (pc : Fin (P.length + 1)) (ret : Fin 8) (to3 : Bool)
  -- Subroutine: associative memory lookup on Tape 1 using key on Tape 2.
  | lookup (pc : Fin (P.length + 1)) (ret : Fin 8) (dst4 : Bool) (ph : LookupPh)
  -- Subroutine: append `(Tape 2, src)` to Tape 1 (`src5 = false` => Tape 3, `true` => Tape 5).
  | append (pc : Fin (P.length + 1)) (ret : Fin 8) (src5 : Bool) (ph : AppendPh)
  -- Subroutine: convert signed integer on Tape 3/4 (`src4`) to unsigned address on Tape 2.
  | copyAddr (pc : Fin (P.length + 1)) (ret : Fin 8) (src4 : Bool) (ph : CopyAddrPh)
  -- Subroutine: signed binary addition/subtraction `Tape 3 ± Tape 4 → Tape 5`.
  | arith (pc : Fin (P.length + 1)) (ret : Fin 8) (isSub : Bool) (ph : ArithPh)
  -- Subroutine: inspect Tape 3 for zero (`[pos]` followed by `blank`), step 1 (check sign).
  | chkZero1 (pc : Fin (P.length + 1)) (forHalt : Bool)
  -- Subroutine: inspect Tape 3 cell 2 (blank iff zero), rewind Tape 3, and branch/halt.
  | chkZero2 (pc : Fin (P.length + 1)) (forHalt : Bool) (signPos : Bool)
  -- Accepting halting state.
  | accept
  -- Rejecting halting state.
  | reject
  deriving DecidableEq

/-- Explicit `Fintype` instance for `SimState P` (every component is finite). -/
instance instFintypeSimState (P : CRProgram) : Fintype (SimState P) :=
  let Pc := Fin (P.length + 1)
  let Ret := Fin 8
  let W := Fin 3
  let I := Fin (P.constBound + 1)
  let A := InitPh ⊕ (Pc × Ret) ⊕ (Pc × Ret × Bool × W) ⊕ (Pc × Ret × Bool × W) ⊕
    (Pc × Ret × Bool × W × I) ⊕ (Pc × Ret × Bool)
  let B := (Pc × Ret × Bool × LookupPh) ⊕ (Pc × Ret × Bool × AppendPh) ⊕
    (Pc × Ret × Bool × CopyAddrPh) ⊕ (Pc × Ret × Bool × ArithPh)
  let C := (Pc × Bool) ⊕ (Pc × Bool × Bool) ⊕ Unit ⊕ Unit
  Fintype.ofEquiv (A ⊕ B ⊕ C)
    { toFun := fun
        | .inl (.inl ph) => .init ph
        | .inl (.inr (.inl (pc, st))) => .exec pc st
        | .inl (.inr (.inr (.inl (pc, r, b, w)))) => .litErase pc r b w
        | .inl (.inr (.inr (.inr (.inl (pc, r, b, w))))) => .litRew pc r b w
        | .inl (.inr (.inr (.inr (.inr (.inl (pc, r, b, w, i)))))) => .litWrite pc r b w i
        | .inl (.inr (.inr (.inr (.inr (.inr (pc, r, b)))))) => .litRewEnd pc r b
        | .inr (.inl (.inl (pc, r, b, ph))) => .lookup pc r b ph
        | .inr (.inl (.inr (.inl (pc, r, b, ph)))) => .append pc r b ph
        | .inr (.inl (.inr (.inr (.inl (pc, r, b, ph))))) => .copyAddr pc r b ph
        | .inr (.inl (.inr (.inr (.inr (pc, r, b, ph))))) => .arith pc r b ph
        | .inr (.inr (.inl (pc, b))) => .chkZero1 pc b
        | .inr (.inr (.inr (.inl (pc, b1, b2)))) => .chkZero2 pc b1 b2
        | .inr (.inr (.inr (.inr (.inl ())))) => .accept
        | .inr (.inr (.inr (.inr (.inr ())))) => .reject
      invFun := fun
        | .init ph => .inl (.inl ph)
        | .exec pc st => .inl (.inr (.inl (pc, st)))
        | .litErase pc r b w => .inl (.inr (.inr (.inl (pc, r, b, w))))
        | .litRew pc r b w => .inl (.inr (.inr (.inr (.inl (pc, r, b, w)))))
        | .litWrite pc r b w i => .inl (.inr (.inr (.inr (.inr (.inl (pc, r, b, w, i))))))
        | .litRewEnd pc r b => .inl (.inr (.inr (.inr (.inr (.inr (pc, r, b))))))
        | .lookup pc r b ph => .inr (.inl (.inl (pc, r, b, ph)))
        | .append pc r b ph => .inr (.inl (.inr (.inl (pc, r, b, ph))))
        | .copyAddr pc r b ph => .inr (.inl (.inr (.inr (.inl (pc, r, b, ph)))))
        | .arith pc r b ph => .inr (.inl (.inr (.inr (.inr (pc, r, b, ph)))))
        | .chkZero1 pc b => .inr (.inr (.inl (pc, b)))
        | .chkZero2 pc b1 b2 => .inr (.inr (.inr (.inl (pc, b1, b2))))
        | .accept => .inr (.inr (.inr (.inr (.inl ()))))
        | .reject => .inr (.inr (.inr (.inr (.inr ()))))
      left_inv := fun x => by
        rcases x with
          (ph | ⟨pc, st⟩ | ⟨pc, r, b, w⟩ | ⟨pc, r, b, w⟩ | ⟨pc, r, b, w, i⟩ | ⟨pc, r, b⟩) |
          (⟨pc, r, b, ph⟩ | ⟨pc, r, b, ph⟩ | ⟨pc, r, b, ph⟩ | ⟨pc, r, b, ph⟩) |
          (⟨pc, b⟩ | ⟨pc, b1, b2⟩ | ⟨⟩ | ⟨⟩) <;> rfl
      right_inv := fun s => by cases s <;> rfl }

/-- Clamp a RAM program counter `n : ℕ` into `Fin (P.length + 1)` (out-of-range maps to
`⟨P.length, _⟩`, which triggers the halt output check). -/
def clampPC (P : CRProgram) (n : ℕ) : Fin (P.length + 1) :=
  if h : n < P.length then ⟨n, by omega⟩ else ⟨P.length, Nat.lt_succ_self P.length⟩

/-- Helper: tape index `2` or `3` selected by `to3 : Bool`. -/
def litTape (to3 : Bool) : Fin 6 := if to3 then 3 else 2

/-- Helper: tape index `3` or `4` selected by `dst4 : Bool`. -/
def valTape (dst4 : Bool) : Fin 6 := if dst4 then 4 else 3

/-- Helper: tape index `3` or `5` selected by `src5 : Bool`. -/
def appSrcTape (src5 : Bool) : Fin 6 := if src5 then 5 else 3

/-- Transition helper for startup initialization `InitPh`. -/
def simInitDelta (P : CRProgram) (ph : InitPh) (s : Fin 6 → TapeSym) :
    SimState P × (Fin 6 → TapeSym × Dir) :=
  match ph with
  | .putMarks =>
      (.init (.putAddr 0), fun i => if i.val = 0 then (s 0, .S) else (TapeSym.mark, .R))
  | .putAddr i =>
      match i.val with
      | 0 => (.init (.putAddr 1), act1 s 3 .b1 .R)
      | 1 => (.init (.putAddr 2), act1 s 3 .b0 .R)
      | 2 => (.init (.putAddr 3), act1 s 3 .b0 .R)
      | _ => (.init .rew3Init, act1 s 3 .b1 .L)
  | .rew3Init =>
      match s 3 with
      | .mark => (.init .loopRead, act1 s 3 .mark .R)
      | c => (.init .rew3Init, act1 s 3 c .L)
  | .loopRead =>
      match s 0 with
      | .b0 => (.init (.inc2 false), stayAll6 s)
      | .b1 => (.init (.inc2 true), stayAll6 s)
      | _ => (.init .finalSep, stayAll6 s)
  | .inc2 b =>
      match s 2 with
      | .b0 => (.init (.rew2Inc b), act1 s 2 .b1 .L)
      | .b1 => (.init (.inc2 b), act1 s 2 .b0 .R)
      | _ => (.init (.rew2Inc b), act1 s 2 .b1 .L)
  | .rew2Inc b =>
      match s 2 with
      | .mark => (.init (.inc3 b), act1 s 2 .mark .R)
      | c => (.init (.rew2Inc b), act1 s 2 c .L)
  | .inc3 b =>
      match s 3 with
      | .b0 => (.init (.rew3Inc b), act1 s 3 .b1 .L)
      | .b1 => (.init (.inc3 b), act1 s 3 .b0 .R)
      | _ => (.init (.rew3Inc b), act1 s 3 .b1 .L)
  | .rew3Inc b =>
      match s 3 with
      | .mark => (.init (.copyKey b), act1 s 3 .mark .R)
      | c => (.init (.rew3Inc b), act1 s 3 c .L)
  | .copyKey b =>
      match s 3 with
      | .blank => (.init (.writeVal1 b), act1 s 1 .sep .R)
      | c => (.init (.copyKey b), act2 s 1 c .R 3 c .R)
  | .writeVal1 b => (.init (.writeVal2 b), act1 s 1 .pos .R)
  | .writeVal2 b =>
      if b then (.init .writeVal3, act1 s 1 .b1 .R)
      else (.init .rew3Next, act1 s 1 .term .R)
  | .writeVal3 => (.init .rew3Next, act1 s 1 .term .R)
  | .rew3Next =>
      match s 3 with
      | .mark => (.init .loopRead, act2 s 3 .mark .R 0 (s 0) .R)
      | c => (.init .rew3Next, act1 s 3 c .L)
  | .finalSep => (.init .finalSign, act1 s 1 .sep .R)
  | .finalSign => (.init .finalCopyLen, act1 s 1 .pos .R)
  | .finalCopyLen =>
      match s 2 with
      | .blank => (.init .finalRew1, act1 s 1 .term .L)
      | c => (.init .finalCopyLen, act2 s 1 c .R 2 c .R)
  | .finalRew1 =>
      match s 1 with
      | .mark => (.init .finalRew2, act1 s 1 .mark .R)
      | c => (.init .finalRew1, act1 s 1 c .L)
  | .finalRew2 =>
      match s 2 with
      | .mark => (.init .finalErase2, act1 s 2 .mark .R)
      | c => (.init .finalRew2, act1 s 2 c .L)
  | .finalErase2 =>
      match s 2 with
      | .blank => (.init .finalRew2End, act1 s 2 .blank .L)
      | _ => (.init .finalErase2, act1 s 2 .blank .R)
  | .finalRew2End =>
      match s 2 with
      | .mark => (.exec (clampPC P 0) 0, act1 s 2 .mark .R)
      | c => (.init .finalRew2End, act1 s 2 c .L)

/-- Transition helper for associative memory lookup `LookupPh`. -/
def simLookupDelta (P : CRProgram) (pc : Fin (P.length + 1)) (ret : Fin 8) (dst4 : Bool)
    (ph : LookupPh) (s : Fin 6 → TapeSym) : SimState P × (Fin 6 → TapeSym × Dir) :=
  let td := valTape dst4
  match ph with
  | .eraseDst =>
      match s td with
      | .blank => (.lookup pc ret dst4 .rewDstInit, act1 s td .blank .L)
      | _ => (.lookup pc ret dst4 .eraseDst, act1 s td .blank .R)
  | .rewDstInit =>
      match s td with
      | .mark => (.lookup pc ret dst4 .writeDefZero, act1 s td .mark .R)
      | c => (.lookup pc ret dst4 .rewDstInit, act1 s td c .L)
  | .writeDefZero => (.lookup pc ret dst4 .rewDefZero, act1 s td .pos .L)
  | .rewDefZero => (.lookup pc ret dst4 .cmpKey, act1 s td .mark .R)
  | .cmpKey =>
      match s 1, s 2 with
      | .blank, _ => (.lookup pc ret dst4 .rew1Done, act1 s 1 .blank .L)
      | .sep, .blank => (.lookup pc ret dst4 .rew2Match, act2 s 1 .sep .R 2 .blank .L)
      | .b0, .b0 => (.lookup pc ret dst4 .cmpKey, act2 s 1 .b0 .R 2 .b0 .R)
      | .b1, .b1 => (.lookup pc ret dst4 .cmpKey, act2 s 1 .b1 .R 2 .b1 .R)
      | c1, c2 => (.lookup pc ret dst4 .rew2Miss, act2 s 1 c1 .S 2 c2 .L)
  | .rew2Match =>
      match s 2 with
      | .mark => (.lookup pc ret dst4 .eraseDstMatch, act1 s 2 .mark .R)
      | c => (.lookup pc ret dst4 .rew2Match, act1 s 2 c .L)
  | .eraseDstMatch =>
      match s td with
      | .blank => (.lookup pc ret dst4 .rewDstMatch, act1 s td .blank .L)
      | _ => (.lookup pc ret dst4 .eraseDstMatch, act1 s td .blank .R)
  | .rewDstMatch =>
      match s td with
      | .mark => (.lookup pc ret dst4 .copyVal, act1 s td .mark .R)
      | c => (.lookup pc ret dst4 .rewDstMatch, act1 s td c .L)
  | .copyVal =>
      match s 1 with
      | .term => (.lookup pc ret dst4 .rewDstDone, act2 s 1 .term .R td (s td) .L)
      | c => (.lookup pc ret dst4 .copyVal, act2 s 1 c .R td c .R)
  | .rewDstDone =>
      match s td with
      | .mark => (.lookup pc ret dst4 .cmpKey, act1 s td .mark .R)
      | c => (.lookup pc ret dst4 .rewDstDone, act1 s td c .L)
  | .rew2Miss =>
      match s 2 with
      | .mark => (.lookup pc ret dst4 .skipEntry, act1 s 2 .mark .R)
      | c => (.lookup pc ret dst4 .rew2Miss, act1 s 2 c .L)
  | .skipEntry =>
      match s 1 with
      | .term => (.lookup pc ret dst4 .cmpKey, act1 s 1 .term .R)
      | .blank => (.lookup pc ret dst4 .rew1Done, act1 s 1 .blank .L)
      | c => (.lookup pc ret dst4 .skipEntry, act1 s 1 c .R)
  | .rew1Done =>
      match s 1 with
      | .mark => (.exec pc ret, act1 s 1 .mark .R)
      | c => (.lookup pc ret dst4 .rew1Done, act1 s 1 c .L)

/-- Transition helper for appending `(Tape 2, src)` to Tape 1. -/
def simAppendDelta (P : CRProgram) (pc : Fin (P.length + 1)) (ret : Fin 8) (src5 : Bool)
    (ph : AppendPh) (s : Fin 6 → TapeSym) : SimState P × (Fin 6 → TapeSym × Dir) :=
  let ts := appSrcTape src5
  match ph with
  | .seekEnd =>
      match s 1 with
      | .blank => (.append pc ret src5 .copyKey, stayAll6 s)
      | c => (.append pc ret src5 .seekEnd, act1 s 1 c .R)
  | .copyKey =>
      match s 2 with
      | .blank => (.append pc ret src5 .copyVal, act1 s 1 .sep .R)
      | c => (.append pc ret src5 .copyKey, act2 s 1 c .R 2 c .R)
  | .copyVal =>
      match s ts with
      | .blank => (.append pc ret src5 .rew1, act1 s 1 .term .L)
      | c => (.append pc ret src5 .copyVal, act2 s 1 c .R ts c .R)
  | .rew1 =>
      match s 1 with
      | .mark => (.append pc ret src5 .rew2, act1 s 1 .mark .R)
      | c => (.append pc ret src5 .rew1, act1 s 1 c .L)
  | .rew2 =>
      match s 2 with
      | .mark => (.append pc ret src5 .rewSrc, act1 s 2 .mark .R)
      | c => (.append pc ret src5 .rew2, act1 s 2 c .L)
  | .rewSrc =>
      match s ts with
      | .mark => (.exec pc ret, act1 s ts .mark .R)
      | c => (.append pc ret src5 .rewSrc, act1 s ts c .L)

/-- Transition helper for `copyAddr` (converting signed integer on Tape 3/4 to unsigned address
on Tape 2). -/
def simCopyAddrDelta (P : CRProgram) (pc : Fin (P.length + 1)) (ret : Fin 8) (src4 : Bool)
    (ph : CopyAddrPh) (s : Fin 6 → TapeSym) : SimState P × (Fin 6 → TapeSym × Dir) :=
  let ts := valTape src4
  match ph with
  | .erase2 =>
      match s 2 with
      | .blank => (.copyAddr pc ret src4 .rew2, act1 s 2 .blank .L)
      | _ => (.copyAddr pc ret src4 .erase2, act1 s 2 .blank .R)
  | .rew2 =>
      match s 2 with
      | .mark => (.copyAddr pc ret src4 .readSign, act1 s 2 .mark .R)
      | c => (.copyAddr pc ret src4 .rew2, act1 s 2 c .L)
  | .readSign =>
      match s ts with
      | .pos => (.copyAddr pc ret src4 .copyBits, act1 s ts .pos .R)
      | _ => (.exec pc ret, stayAll6 s)
  | .copyBits =>
      match s ts with
      | .blank => (.copyAddr pc ret src4 .rew2End, act2 s 2 .blank .L ts .blank .L)
      | c => (.copyAddr pc ret src4 .copyBits, act2 s 2 c .R ts c .R)
  | .rew2End =>
      match s 2 with
      | .mark => (.copyAddr pc ret src4 .rewSrcEnd, act1 s 2 .mark .R)
      | c => (.copyAddr pc ret src4 .rew2End, act1 s 2 c .L)
  | .rewSrcEnd =>
      match s ts with
      | .mark => (.exec pc ret, act1 s ts .mark .R)
      | c => (.copyAddr pc ret src4 .rewSrcEnd, act1 s ts c .L)

/-- Transition helper for signed little-endian addition/subtraction (`Tape 3 ± Tape 4 → Tape 5`). -/
def simArithDelta (P : CRProgram) (pc : Fin (P.length + 1)) (ret : Fin 8) (isSub : Bool)
    (ph : ArithPh) (s : Fin 6 → TapeSym) : SimState P × (Fin 6 → TapeSym × Dir) :=
  match ph with
  | .erase5 =>
      match s 5 with
      | .blank => (.arith pc ret isSub .rew5, act1 s 5 .blank .L)
      | _ => (.arith pc ret isSub .erase5, act1 s 5 .blank .R)
  | .rew5 =>
      match s 5 with
      | .mark => (.arith pc ret isSub .readSigns, act1 s 5 .mark .R)
      | c => (.arith pc ret isSub .rew5, act1 s 5 c .L)
  | .readSigns =>
      let s3 := decide (s 3 = .neg)
      let raw4 := decide (s 4 = .neg)
      let s4 := if isSub then !raw4 else raw4
      if s3 = s4 then
        (.arith pc ret isSub (.addCheckZero s3), act2 s 3 (s 3) .R 4 (s 4) .R)
      else
        (.arith pc ret isSub (.cmpLoop s3 s4 .eq), act2 s 3 (s 3) .R 4 (s 4) .R)
  | .addCheckZero signNeg =>
      match s 3, s 4 with
      | .blank, .blank => (.arith pc ret isSub .rew3, act1 s 5 .pos .L)
      | _, _ =>
          let signSym := if signNeg then TapeSym.neg else TapeSym.pos
          (.arith pc ret isSub (.addLoop false), act1 s 5 signSym .R)
  | .addLoop c =>
      match s 3, s 4 with
      | .blank, .blank =>
          if c then (.arith pc ret isSub .rew3, act1 s 5 .b1 .L)
          else (.arith pc ret isSub .rew3, act1 s 5 .blank .L)
      | a, b =>
          let av := if a = .b1 then 1 else 0
          let bv := if b = .b1 then 1 else 0
          let sum := av + bv + if c then 1 else 0
          let outBit := if sum % 2 = 0 then TapeSym.b0 else TapeSym.b1
          let c' := decide (sum ≥ 2)
          let d3 := if a = .blank then Dir.S else Dir.R
          let d4 := if b = .blank then Dir.S else Dir.R
          (.arith pc ret isSub (.addLoop c'), act3 s 3 a d3 4 b d4 5 outBit .R)
  | .cmpLoop s3 s4 ord =>
      match s 3, s 4 with
      | .blank, .blank => (.arith pc ret isSub (.cmpRew3 s3 s4 ord), act1 s 3 .blank .L)
      | .blank, b => (.arith pc ret isSub (.cmpLoop s3 s4 .lt), act1 s 4 b .R)
      | a, .blank => (.arith pc ret isSub (.cmpLoop s3 s4 .gt), act1 s 3 a .R)
      | a, b =>
          let ord' :=
            if a = .b0 ∧ b = .b1 then Ordering.lt
            else if a = .b1 ∧ b = .b0 then Ordering.gt
            else ord
          (.arith pc ret isSub (.cmpLoop s3 s4 ord'), act2 s 3 a .R 4 b .R)
  | .cmpRew3 s3 s4 ord =>
      match s 3 with
      | .mark => (.arith pc ret isSub (.cmpSkip3 s3 s4 ord), act1 s 3 .mark .R)
      | c => (.arith pc ret isSub (.cmpRew3 s3 s4 ord), act1 s 3 c .L)
  | .cmpSkip3 s3 s4 ord =>
      (.arith pc ret isSub (.cmpRew4 s3 s4 ord), act2 s 3 (s 3) .R 4 (s 4) .L)
  | .cmpRew4 s3 s4 ord =>
      match s 4 with
      | .mark => (.arith pc ret isSub (.cmpSkip4 s3 s4 ord), act1 s 4 .mark .R)
      | c => (.arith pc ret isSub (.cmpRew4 s3 s4 ord), act1 s 4 c .L)
  | .cmpSkip4 s3 s4 ord =>
      match ord with
      | .eq => (.arith pc ret isSub .rew3, act2 s 4 (s 4) .R 5 .pos .L)
      | .gt =>
          let signSym := if s3 then TapeSym.neg else TapeSym.pos
          (.arith pc ret isSub (.subLoop false false), act2 s 4 (s 4) .R 5 signSym .R)
      | .lt =>
          let signSym := if s4 then TapeSym.neg else TapeSym.pos
          (.arith pc ret isSub (.subLoop true false), act2 s 4 (s 4) .R 5 signSym .R)
  | .subLoop swap br =>
      let big := if swap then s 4 else s 3
      let sml := if swap then s 3 else s 4
      match big with
      | .blank => (.arith pc ret isSub .stripZeros, act1 s 5 .blank .L)
      | a =>
          let av := if a = .b1 then 1 else 0
          let bv := (if sml = .b1 then 1 else 0) + if br then 1 else 0
          let d := (av + 2 - bv % 2) % 2
          let br' := decide (av < bv)
          let outBit := if d = 0 then TapeSym.b0 else TapeSym.b1
          let dBig := Dir.R
          let dSml := if sml = .blank then Dir.S else Dir.R
          let d3 := if swap then dSml else dBig
          let d4 := if swap then dBig else dSml
          (.arith pc ret isSub (.subLoop swap br'), act3 s 3 (s 3) d3 4 (s 4) d4 5 outBit .R)
  | .stripZeros =>
      match s 5 with
      | .b0 => (.arith pc ret isSub .stripZeros, act1 s 5 .blank .L)
      | c => (.arith pc ret isSub .rew3, act1 s 5 c .S)
  | .rew3 =>
      match s 3 with
      | .mark => (.arith pc ret isSub .rew4, act1 s 3 .mark .R)
      | c => (.arith pc ret isSub .rew3, act1 s 3 c .L)
  | .rew4 =>
      match s 4 with
      | .mark => (.arith pc ret isSub .rew5End, act1 s 4 .mark .R)
      | c => (.arith pc ret isSub .rew4, act1 s 4 c .L)
  | .rew5End =>
      match s 5 with
      | .mark => (.exec pc ret, act1 s 5 .mark .R)
      | c => (.arith pc ret isSub .rew5End, act1 s 5 c .L)

/-- Complete deterministic transition function of the concrete 6-tape RAM simulator `ramToTM P`. -/
def ramToTMDelta (P : CRProgram) :
    SimState P → (Fin 6 → TapeSym) → Option (SimState P × (Fin 6 → TapeSym × Dir))
  | .accept, _ => none
  | .reject, _ => none
  | .init ph, s => some (simInitDelta P ph s)
  | .litErase pc ret to3 w, s =>
      let tt := litTape to3
      match s tt with
      | .blank => some (.litRew pc ret to3 w, act1 s tt .blank .L)
      | _ => some (.litErase pc ret to3 w, act1 s tt .blank .R)
  | .litRew pc ret to3 w, s =>
      let tt := litTape to3
      match s tt with
      | .mark => some (.litWrite pc ret to3 w 0, act1 s tt .mark .R)
      | c => some (.litRew pc ret to3 w, act1 s tt c .L)
  | .litWrite pc ret to3 w idx, s =>
      let tt := litTape to3
      let syms := match P[pc.val]? with | none => [] | some ins => instrLit ins w
      match syms[idx.val]? with
      | none => some (.litRewEnd pc ret to3, act1 s tt .blank .L)
      | some sym =>
          if h : idx.val + 1 < P.constBound + 1 then
            some (.litWrite pc ret to3 w ⟨idx.val + 1, h⟩, act1 s tt sym .R)
          else
            some (.litRewEnd pc ret to3, act1 s tt sym .L)
  | .litRewEnd pc ret to3, s =>
      let tt := litTape to3
      match s tt with
      | .mark => some (.exec pc ret, act1 s tt .mark .R)
      | c => some (.litRewEnd pc ret to3, act1 s tt c .L)
  | .lookup pc ret dst4 ph, s => some (simLookupDelta P pc ret dst4 ph s)
  | .append pc ret src5 ph, s => some (simAppendDelta P pc ret src5 ph s)
  | .copyAddr pc ret src4 ph, s => some (simCopyAddrDelta P pc ret src4 ph s)
  | .arith pc ret isSub ph, s => some (simArithDelta P pc ret isSub ph s)
  | .chkZero1 pc forHalt, s =>
      let signPos := decide (s 3 = .pos)
      some (.chkZero2 pc forHalt signPos, act1 s 3 (s 3) .R)
  | .chkZero2 pc forHalt signPos, s =>
      let isZero := signPos && decide (s 3 = .blank)
      let act := act1 s 3 (s 3) .L
      if forHalt then
        some (if isZero then .reject else .accept, act)
      else
        match P[pc.val]? with
        | some (.jz _ target) =>
            let nextPC := if isZero then clampPC P target else clampPC P (pc.val + 1)
            some (.exec nextPC 0, act)
        | _ => some (.exec (clampPC P (pc.val + 1)) 0, act)
  | .exec pc st, s =>
      match P[pc.val]? with
      | none =>
          -- Implicit halt: check `reg 0` (`encNat 0 = []`)
          match st.val with
          | 0 => some (.litErase pc 1 false 2, stayAll6 s) -- empty literal for `none` => Tape 2 := []
          | 1 => some (.lookup pc 2 false .eraseDst, stayAll6 s)
          | _ => some (.chkZero1 pc true, stayAll6 s)
      | some ins =>
          match ins, st.val with
          | .loadImm _ _, 0 => some (.litErase pc 1 false 0, stayAll6 s)
          | .loadImm _ _, 1 => some (.litErase pc 2 true 1, stayAll6 s)
          | .loadImm _ _, 2 => some (.append pc 3 false .seekEnd, stayAll6 s)
          | .loadImm _ _, _ => some (.exec (clampPC P (pc.val + 1)) 0, stayAll6 s)
          | .load _ _, 0 => some (.litErase pc 1 false 1, stayAll6 s)
          | .load _ _, 1 => some (.lookup pc 2 false .eraseDst, stayAll6 s)
          | .load _ _, 2 => some (.litErase pc 3 false 0, stayAll6 s)
          | .load _ _, 3 => some (.append pc 4 false .seekEnd, stayAll6 s)
          | .load _ _, _ => some (.exec (clampPC P (pc.val + 1)) 0, stayAll6 s)
          | .store _ _, 0 => some (.litErase pc 1 false 1, stayAll6 s)
          | .store _ _, 1 => some (.lookup pc 2 false .eraseDst, stayAll6 s)
          | .store _ _, 2 => some (.litErase pc 3 false 0, stayAll6 s)
          | .store _ _, 3 => some (.append pc 4 false .seekEnd, stayAll6 s)
          | .store _ _, _ => some (.exec (clampPC P (pc.val + 1)) 0, stayAll6 s)
          | .loadInd _ _, 0 => some (.litErase pc 1 false 1, stayAll6 s)
          | .loadInd _ _, 1 => some (.lookup pc 2 false .eraseDst, stayAll6 s)
          | .loadInd _ _, 2 => some (.copyAddr pc 3 false .erase2, stayAll6 s)
          | .loadInd _ _, 3 => some (.lookup pc 4 false .eraseDst, stayAll6 s)
          | .loadInd _ _, 4 => some (.litErase pc 5 false 0, stayAll6 s)
          | .loadInd _ _, 5 => some (.append pc 6 false .seekEnd, stayAll6 s)
          | .loadInd _ _, _ => some (.exec (clampPC P (pc.val + 1)) 0, stayAll6 s)
          | .storeInd _ _, 0 => some (.litErase pc 1 false 1, stayAll6 s)
          | .storeInd _ _, 1 => some (.lookup pc 2 false .eraseDst, stayAll6 s)
          | .storeInd _ _, 2 => some (.litErase pc 3 false 0, stayAll6 s)
          | .storeInd _ _, 3 => some (.lookup pc 4 true .eraseDst, stayAll6 s)
          | .storeInd _ _, 4 => some (.copyAddr pc 5 true .erase2, stayAll6 s)
          | .storeInd _ _, 5 => some (.append pc 6 false .seekEnd, stayAll6 s)
          | .storeInd _ _, _ => some (.exec (clampPC P (pc.val + 1)) 0, stayAll6 s)
          | .add _ _ _, 0 => some (.litErase pc 1 false 1, stayAll6 s)
          | .add _ _ _, 1 => some (.lookup pc 2 false .eraseDst, stayAll6 s)
          | .add _ _ _, 2 => some (.litErase pc 3 false 2, stayAll6 s)
          | .add _ _ _, 3 => some (.lookup pc 4 true .eraseDst, stayAll6 s)
          | .add _ _ _, 4 => some (.arith pc 5 false .erase5, stayAll6 s)
          | .add _ _ _, 5 => some (.litErase pc 6 false 0, stayAll6 s)
          | .add _ _ _, 6 => some (.append pc 7 true .seekEnd, stayAll6 s)
          | .add _ _ _, _ => some (.exec (clampPC P (pc.val + 1)) 0, stayAll6 s)
          | .sub _ _ _, 0 => some (.litErase pc 1 false 1, stayAll6 s)
          | .sub _ _ _, 1 => some (.lookup pc 2 false .eraseDst, stayAll6 s)
          | .sub _ _ _, 2 => some (.litErase pc 3 false 2, stayAll6 s)
          | .sub _ _ _, 3 => some (.lookup pc 4 true .eraseDst, stayAll6 s)
          | .sub _ _ _, 4 => some (.arith pc 5 true .erase5, stayAll6 s)
          | .sub _ _ _, 5 => some (.litErase pc 6 false 0, stayAll6 s)
          | .sub _ _ _, 6 => some (.append pc 7 true .seekEnd, stayAll6 s)
          | .sub _ _ _, _ => some (.exec (clampPC P (pc.val + 1)) 0, stayAll6 s)
          | .mul _ _ _, _ => some (.reject, stayAll6 s)
          | .jz _ _, 0 => some (.litErase pc 1 false 0, stayAll6 s)
          | .jz _ _, 1 => some (.lookup pc 2 false .eraseDst, stayAll6 s)
          | .jz _ _, _ => some (.chkZero1 pc false, stayAll6 s)
          | .jmp target, _ => some (.exec (clampPC P target) 0, stayAll6 s)
          | .halt, 0 => some (.litErase pc 1 false 2, stayAll6 s)
          | .halt, 1 => some (.lookup pc 2 false .eraseDst, stayAll6 s)
          | .halt, _ => some (.chkZero1 pc true, stayAll6 s)

/-- **Constructive 6-Tape RAM Simulator (`ramToTM`):**
Concrete 6-tape deterministic Turing machine simulating any `ADD`/`SUB`-only `CRProgram P`
over the 8-symbol alphabet `TapeSym`. -/
def ramToTM (P : CRProgram) : CRMultiTM 6 (SimState P) TapeSym where
  blank := .blank
  sym0 := .b0
  sym1 := .b1
  start := .init .putMarks
  accept := .accept
  reject := .reject
  delta := ramToTMDelta P
  distinct_blank_0 := by intro h; cases h
  distinct_blank_1 := by intro h; cases h
  distinct_0_1 := by intro h; cases h
  distinct_acc_rej := by intro h; cases h
  accept_halts := fun _ => rfl
  reject_halts := fun _ => rfl

/-! ## Section 8: Track-Encoded Multi-Tape to Single-Tape Compiler Definitions -/

/-- Single-tape alphabet encoding `k` parallel tracks `(symbol, headMarker)` plus raw input
symbols `in0`/`in1` converted during initialization. -/
inductive TrackCell (k : ℕ) (Γ : Type) where
  -- Blank cell outside the active window.
  | blank
  -- Initial binary input bit `0` before window initialization.
  | in0
  -- Initial binary input bit `1` before window initialization.
  | in1
  -- Active window cell carrying a symbol and head-marker flag for each of the `k` tracks.
  | tracks (f : Fin k → Γ × Bool)
  deriving DecidableEq

/-- Finite-cardinality instance for `TrackCell k Γ` whenever `Γ` is finite. -/
instance instFintypeTrackCell (k : ℕ) (Γ : Type) [Fintype Γ] [DecidableEq Γ] :
    Fintype (TrackCell k Γ) :=
  Fintype.ofEquiv (Unit ⊕ Unit ⊕ Unit ⊕ (Fin k → Γ × Bool))
    { toFun := fun
        | .inl () => .blank
        | .inr (.inl ()) => .in0
        | .inr (.inr (.inl ())) => .in1
        | .inr (.inr (.inr f)) => .tracks f
      invFun := fun
        | .blank => .inl ()
        | .in0 => .inr (.inl ())
        | .in1 => .inr (.inr (.inl ()))
        | .tracks f => .inr (.inr (.inr f))
      left_inv := fun x => by rcases x with ⟨⟩ | ⟨⟩ | ⟨⟩ | f <;> rfl
      right_inv := fun c => by cases c <;> rfl }

/-- Finite control states of the 4-pass `k`-tape-to-`1`-tape compiler `compileMultiToSingle`. -/
inductive M2SState (k : ℕ) (Q Γ : Type) where
  -- Convert initial input symbols into `.tracks` cells, remembering if at cell `0`.
  | initScan (atStart : Bool)
  -- Rewind from the right boundary of the initialized window back to the left `.blank`.
  | initRewind
  -- Pass 1 (L→R): sweep right across active window, collecting head symbols of all `k` tracks.
  | pass1 (q : Q) (seen : Fin k → Option Γ)
  -- Pass 2 (R→L): write updated symbols and shift `.L` head markers one cell left.
  | pass2 (q' : Q) (acts : Fin k → Γ × Dir) (carryL : Fin k → Bool) (done : Fin k → Bool)
  -- Extra single step left after extending the left boundary by one new cell.
  | pass2Ext (q' : Q) (acts : Fin k → Γ × Dir)
  -- Pass 3 (L→R): shift `.R` head markers one cell right.
  | pass3 (q' : Q) (acts : Fin k → Γ × Dir) (carryR : Fin k → Bool) (done : Fin k → Bool)
  -- Pass 4 (R→L): return from the right boundary back to the left `.blank`.
  | pass4 (q' : Q)
  -- Accepting halting state.
  | accept
  -- Rejecting halting state.
  | reject
  deriving DecidableEq

/-- Finite-cardinality instance for `M2SState k Q Γ`. -/
instance instFintypeM2SState (k : ℕ) (Q Γ : Type)
    [Fintype Q] [DecidableEq Q] [Fintype Γ] [DecidableEq Γ] :
    Fintype (M2SState k Q Γ) :=
  let T1 := Bool
  let T2 := Unit
  let T3 := Q × (Fin k → Option Γ)
  let T4 := Q × (Fin k → Γ × Dir) × (Fin k → Bool) × (Fin k → Bool)
  let T5 := Q × (Fin k → Γ × Dir)
  let T6 := Q × (Fin k → Γ × Dir) × (Fin k → Bool) × (Fin k → Bool)
  let T7 := Q
  let T8 := Unit ⊕ Unit
  Fintype.ofEquiv (T1 ⊕ T2 ⊕ T3 ⊕ T4 ⊕ T5 ⊕ T6 ⊕ T7 ⊕ T8)
    { toFun := fun
        | .inl b => .initScan b
        | .inr (.inl ()) => .initRewind
        | .inr (.inr (.inl (q, s))) => .pass1 q s
        | .inr (.inr (.inr (.inl (q, a, c, d)))) => .pass2 q a c d
        | .inr (.inr (.inr (.inr (.inl (q, a))))) => .pass2Ext q a
        | .inr (.inr (.inr (.inr (.inr (.inl (q, a, c, d)))))) => .pass3 q a c d
        | .inr (.inr (.inr (.inr (.inr (.inr (.inl q)))))) => .pass4 q
        | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ()))))))) => .accept
        | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr ()))))))) => .reject
      invFun := fun
        | .initScan b => .inl b
        | .initRewind => .inr (.inl ())
        | .pass1 q s => .inr (.inr (.inl (q, s)))
        | .pass2 q a c d => .inr (.inr (.inr (.inl (q, a, c, d))))
        | .pass2Ext q a => .inr (.inr (.inr (.inr (.inl (q, a)))))
        | .pass3 q a c d => .inr (.inr (.inr (.inr (.inr (.inl (q, a, c, d))))))
        | .pass4 q => .inr (.inr (.inr (.inr (.inr (.inr (.inl q))))))
        | .accept => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ())))))))
        | .reject => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr ())))))))
      left_inv := fun x => by
        rcases x with b | ⟨⟩ | ⟨q, s⟩ | ⟨q, a, c, d⟩ | ⟨q, a⟩ | ⟨q, a, c, d⟩ | q | ⟨⟩ | ⟨⟩ <;> rfl
      right_inv := fun s => by cases s <;> rfl }

/-- Helper: check if any track has a pending carry bit (`∃ i, carry i = true`). -/
def anyCarry {k : ℕ} (carry : Fin k → Bool) : Bool :=
  (List.finRange k).any carry

/-- `anyCarry carry = true` iff there exists `i : Fin k` with `carry i = true`. -/
theorem anyCarry_eq_true {k : ℕ} (carry : Fin k → Bool) :
    anyCarry carry = true ↔ ∃ i : Fin k, carry i = true := by
  simp [anyCarry]

/-- Single-cell update during Pass 2 (R→L): writes updated symbols, resolves `.S`, clears `.L`
markers into `carryL`, and lands incoming `carryL` markers. -/
def pass2Cell {k : ℕ} {Γ : Type} (acts : Fin k → Γ × Dir)
    (carryL done : Fin k → Bool) (f : Fin k → Γ × Bool) :
    (Fin k → Γ × Bool) × (Fin k → Bool) × (Fin k → Bool) :=
  ( fun i =>
      if carryL i then ((f i).1, true)
      else if (f i).2 && !done i then
        match (acts i).2 with
        | .L => ((acts i).1, false)
        | .S => ((acts i).1, true)
        | .R => ((acts i).1, true)
      else f i,
    fun i =>
      if carryL i then false
      else if (f i).2 && !done i then
        match (acts i).2 with
        | .L => true
        | .S => false
        | .R => false
      else false,
    fun i =>
      if carryL i then true
      else if (f i).2 && !done i then true
      else done i )

/-- Single-cell update during Pass 3 (L→R): shifts `.R` markers one cell to the right. -/
def pass3Cell {k : ℕ} {Γ : Type} (acts : Fin k → Γ × Dir)
    (carryR done : Fin k → Bool) (f : Fin k → Γ × Bool) :
    (Fin k → Γ × Bool) × (Fin k → Bool) × (Fin k → Bool) :=
  ( fun i =>
      if carryR i then ((f i).1, true)
      else if (f i).2 && !done i && decide ((acts i).2 = .R) then ((f i).1, false)
      else f i,
    fun i =>
      if carryR i then false
      else if (f i).2 && !done i && decide ((acts i).2 = .R) then true
      else false,
    fun i =>
      if carryR i then true
      else if (f i).2 && !done i && decide ((acts i).2 = .R) then true
      else done i )

/-- Transition function for the 1-tape simulator `compileMultiToSingle M`. -/
def m2sDelta {k : ℕ} {Q Γ : Type} [DecidableEq Q] (M : CRMultiTM k Q Γ) :
    M2SState k Q Γ → (Fin 1 → TrackCell k Γ) →
      Option (M2SState k Q Γ × (Fin 1 → TrackCell k Γ × Dir))
  | .accept, _ => none
  | .reject, _ => none
  | .initScan atStart, s =>
      match s 0 with
      | .in0 =>
          let cell : Fin k → Γ × Bool := fun i =>
            (if i.val = 0 then M.sym0 else M.blank, atStart)
          some (.initScan false, fun _ => (.tracks cell, .R))
      | .in1 =>
          let cell : Fin k → Γ × Bool := fun i =>
            (if i.val = 0 then M.sym1 else M.blank, atStart)
          some (.initScan false, fun _ => (.tracks cell, .R))
      | .blank =>
          if atStart then
            let cell : Fin k → Γ × Bool := fun _ => (M.blank, true)
            some (.initRewind, fun _ => (.tracks cell, .L))
          else
            some (.initRewind, fun _ => (.blank, .L))
      | .tracks f => some (.initRewind, fun _ => (.tracks f, .L))
  | .initRewind, s =>
      match s 0 with
      | .blank => some (.pass1 M.start (fun _ => none), fun _ => (.blank, .R))
      | c => some (.initRewind, fun _ => (c, .L))
  | .pass1 q seen, s =>
      match s 0 with
      | .tracks f =>
          let seen' : Fin k → Option Γ := fun i =>
            if (f i).2 then some (f i).1 else seen i
          some (.pass1 q seen', fun _ => (.tracks f, .R))
      | c =>
          let syms : Fin k → Γ := fun i => (seen i).getD M.blank
          match M.delta q syms with
          | none =>
              let target := if q = M.accept then M2SState.accept else M2SState.reject
              some (target, fun _ => (c, .S))
          | some (q', acts) =>
              some (.pass2 q' acts (fun _ => false) (fun _ => false), fun _ => (c, .L))
  | .pass2 q' acts carryL done, s =>
      match s 0 with
      | .tracks f =>
          let (f', c', d') := pass2Cell acts carryL done f
          some (.pass2 q' acts c' d', fun _ => (.tracks f', .L))
      | _ =>
          if anyCarry carryL then
            let newCell : Fin k → Γ × Bool := fun i => (M.blank, carryL i)
            some (.pass2Ext q' acts, fun _ => (.tracks newCell, .L))
          else
            some (.pass3 q' acts (fun _ => false) (fun _ => false), fun _ => (.blank, .R))
  | .pass2Ext q' acts, s =>
      some (.pass3 q' acts (fun _ => false) (fun _ => false), fun _ => (s 0, .R))
  | .pass3 q' acts carryR done, s =>
      match s 0 with
      | .tracks f =>
          let (f', c', d') := pass3Cell acts carryR done f
          some (.pass3 q' acts c' d', fun _ => (.tracks f', .R))
      | _ =>
          if anyCarry carryR then
            let newCell : Fin k → Γ × Bool := fun i => (M.blank, carryR i)
            some (.pass4 q', fun _ => (.tracks newCell, .L))
          else
            some (.pass4 q', fun _ => (.blank, .L))
  | .pass4 q', s =>
      match s 0 with
      | .blank => some (.pass1 q' (fun _ => none), fun _ => (.blank, .R))
      | c => some (.pass4 q', fun _ => (c, .L))

/-- Concrete 1-tape Turing machine compiling any `k`-tape `CRMultiTM`. -/
def compileMultiToSingle {k : ℕ} {Q Γ : Type} [DecidableEq Q] (M : CRMultiTM k Q Γ) :
    CRSingleTM (M2SState k Q Γ) (TrackCell k Γ) where
  blank := .blank
  sym0 := .in0
  sym1 := .in1
  start := .initScan true
  accept := .accept
  reject := .reject
  delta := m2sDelta M
  distinct_blank_0 := by intro h; cases h
  distinct_blank_1 := by intro h; cases h
  distinct_0_1 := by intro h; cases h
  distinct_acc_rej := by intro h; cases h
  accept_halts := fun _ => rfl
  reject_halts := fun _ => rfl

/-- Two lists over `Γ` represent the same half-tape up to trailing `blank` symbols. -/
def BlankEq {Γ : Type} (blank : Γ) (xs ys : List Γ) : Prop :=
  ∀ j : ℕ, (xs[j]?).getD blank = (ys[j]?).getD blank

/-- `BlankEq` is reflexive. -/
theorem BlankEq.refl {Γ : Type} (blank : Γ) (xs : List Γ) : BlankEq blank xs xs :=
  fun _ => rfl

/-- `BlankEq` is transitive. -/
theorem BlankEq.trans {Γ : Type} {blank : Γ} {xs ys zs : List Γ}
    (h1 : BlankEq blank xs ys) (h2 : BlankEq blank ys zs) : BlankEq blank xs zs :=
  fun j => (h1 j).trans (h2 j)

/-- Prepending identical head symbols preserves `BlankEq`. -/
theorem BlankEq.cons {Γ : Type} {blank : Γ} (a : Γ) {xs ys : List Γ}
    (h : BlankEq blank xs ys) : BlankEq blank (a :: xs) (a :: ys) := by
  intro j
  cases j with
  | zero => rfl
  | succ k => exact h k

/-- Appending a trailing `blank` preserves `BlankEq`. -/
theorem BlankEq.append_blank {Γ : Type} (blank : Γ) (xs : List Γ) :
    BlankEq blank (xs ++ [blank]) xs := by
  intro j
  by_cases hj : j < xs.length
  · simp [List.getElem?_append_left hj]
  · have hge : xs.length ≤ j := by omega
    rw [List.getElem?_append_right hge, List.getElem?_eq_none hge]
    cases hsub : j - xs.length with
    | zero => simp
    | succ m => simp

/-- `BlankEq` between `[]` and `[blank]`. -/
theorem BlankEq.nil_blank {Γ : Type} (blank : Γ) : BlankEq blank [] [blank] := by
  intro j
  cases j with
  | zero => simp
  | succ k => simp

/-- Exact representation invariant relating an active 1-tape window `win` (with zero-coordinate
`origin < win.length`) to a `k`-tape configuration's tapes `tapes` and signed head offsets `pos`. -/
structure WindowRepresents {k : ℕ} {Γ : Type} (blank : Γ)
    (win : List (Fin k → Γ × Bool)) (origin : ℕ)
    (tapes : Fin k → Tape Γ) (pos : Fin k → ℤ) : Prop where
  -- Window is non-empty and `origin` lies inside it.
  origin_lt : origin < win.length
  -- Each track `i` has a unique head marker at index `idx = origin + pos i` inside `win`, and its
  -- left/right slices agree with `tapes i` up to trailing blanks.
  track_ok : ∀ i : Fin k,
    ∃ (idx : ℕ) (pre post : List (Fin k → Γ × Bool)) (cur : Fin k → Γ × Bool),
      win = pre ++ cur :: post ∧
      pre.length = idx ∧
      (idx : ℤ) = (origin : ℤ) + pos i ∧
      (cur i).2 = true ∧
      (cur i).1 = (tapes i).head ∧
      (∀ f ∈ pre, (f i).2 = false) ∧
      (∀ f ∈ post, (f i).2 = false) ∧
      BlankEq blank (pre.map (fun f => (f i).1)).reverse (tapes i).left ∧
      BlankEq blank (post.map (fun f => (f i).1)) (tapes i).right

/-- Signed head-position invariant for any reachable configuration of `M`:
`- (tapes i).right.length ≤ pos i ≤ (tapes i).left.length`. -/
def PosBounded {k : ℕ} {Γ : Type} (tapes : Fin k → Tape Γ) (pos : Fin k → ℤ) : Prop :=
  ∀ i : Fin k, -((tapes i).right.length : ℤ) ≤ pos i ∧ pos i ≤ ((tapes i).left.length : ℤ)

/-- Moving a tape updates `pos` by `dirDelta d` while preserving `PosBounded`. -/
def dirDelta : Dir → ℤ
  | .L => -1
  | .S => 0
  | .R => 1

/-- Single tape step preserves the signed head-position bound `PosBounded`. -/
theorem posBounded_step {k : ℕ} {Γ : Type} (blank : Γ)
    {tapes : Fin k → Tape Γ} {pos : Fin k → ℤ}
    (hb : PosBounded tapes pos) (acts : Fin k → Γ × Dir) :
    PosBounded (fun i => (tapes i).step blank (acts i).1 (acts i).2)
      (fun i => pos i + dirDelta (acts i).2) := by
  intro i
  obtain ⟨hlo, hhi⟩ := hb i
  cases hd : (acts i).2 with
  | L =>
    simp only [Tape.step, Tape.write, Tape.move, Tape.moveLeft, dirDelta, hd]
    cases hl : (tapes i).left with
    | nil => simp [hl] at hhi ⊢; omega
    | cons a ls => simp [hl] at hhi ⊢; omega
  | S =>
    simp only [Tape.step, Tape.write, Tape.move, dirDelta, hd]
    omega
  | R =>
    simp only [Tape.step, Tape.write, Tape.move, Tape.moveRight, dirDelta, hd]
    cases hr : (tapes i).right with
    | nil => simp [hr] at hlo ⊢; omega
    | cons a rs => simp [hr] at hlo ⊢; omega

/-- Helper: tape positioned at the first cell of `win`, with all cells strictly left of `win`
being `.blank` and all cells strictly right of `win` being `.blank`. -/
def AtWindowLeft {k : ℕ} {Γ : Type} (win : List (Fin k → Γ × Bool))
    (t : Tape (TrackCell k Γ)) : Prop :=
  (∀ s ∈ t.left, s = .blank) ∧
  ∃ (f : Fin k → Γ × Bool) (rest : List (Fin k → Γ × Bool)) (rs : List (TrackCell k Γ)),
    win = f :: rest ∧ t.head = .tracks f ∧ t.right = rest.map .tracks ++ rs ∧
    (∀ s ∈ rs, s = .blank)

/-- Helper: tape positioned immediately at the `.blank` to the right of `win`. -/
def AtWindowRight {k : ℕ} {Γ : Type} (win : List (Fin k → Γ × Bool))
    (t : Tape (TrackCell k Γ)) : Prop :=
  (∃ ls : List (TrackCell k Γ), t.left = (win.map .tracks).reverse ++ ls ∧
    (∀ s ∈ ls, s = .blank)) ∧
  t.head = .blank ∧
  (∀ s ∈ t.right, s = .blank)


end PNP.CR73RandomAccessMachineCore
