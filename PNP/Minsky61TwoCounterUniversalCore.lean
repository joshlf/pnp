/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Minsky61CounterMachineCore
import Mathlib.Computability.PartrecCode
import Mathlib.Computability.RE
import Mathlib.Computability.Halting
import Mathlib.Computability.Primrec.List
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Pairing

/-!
# Minsky (1961) Universality of `2`-Counter Machines and Halting Undecidability

This module proves the Turing universality of `2`-counter Minsky machines and the undecidability
of the `2`-counter Minsky Halting Problem (Marvin L. Minsky, *Recursive Unsolvability of Post's
Problem of "Tag" and other Topics in Theory of Turing Machines*, The Annals of Mathematics
74(3):437–455, 1961, `doi:10.2307/1970290`, Sections 1–2).

## Main Components

1. **Concrete Binary Turing Machines (`BinaryTM`, `BTMConfig`, `btmStep`, `btmTapeAt`):**
   One-tape deterministic Turing machines over `{false, true}` with the doubly-infinite tape
   encoded as two base-2 natural numbers `(leftNum, rightNum)` plus the scanned bit `head`.
   Exact bit-level tape-shift theorems verify that `btmStep` matches doubly-infinite `ℤ → Bool`
   tape semantics.
2. **Constructive `BinaryTM` → `3`-Counter → `2`-Counter Simulation (`compileTMTo3CM`,
   `compileTMTo2CM`, `btm_to_two_counter_simulation`):** Compiles any `BinaryTM` into a
   `3`-counter Minsky machine holding `(leftNum, rightNum, 0)` (storing `(state, head)` in finite
   control), and composes with `compileKTo2` to obtain an unconditional `2`-counter simulation.
3. **Constructive `2`-Counter → `BinaryTM` Simulation (`compile2CMToTM`,
   `two_counter_to_btm_simulation`):** Encodes `(c0, c1)` on a binary tape in unary as
   `(2 ^ c0 - 1, false, 2 ^ c1 - 1)` (zero shifting required) and compiles every `Minsky2CM` into
   an equivalent `BinaryTM` with exact bidirectional halting equivalence.
4. **Structured Compositional `k`-Counter Compiler for `Nat.Partrec.Code` (`compileCodeToK`,
   `compileCodeTo2CM`):** Compiles all eight constructors (`zero`, `succ`, `left`, `right`,
   `pair`, `comp`, `prec`, `rfind'`) into structured `k`-counter machines and thence via
   `compileKTo2` into `2`-counter machines.
5. **Exact Equivalence & Undecidability (`minsky61_tm_iff_two_counter`, `TwoCounterHalting`,
   `twoCounterHalting_undecidable`, `exists_universal_two_counter`):** Establishes full
   computable-function and RE-set equivalence between `BinaryTM`, `Minsky2CM`, and `Nat.Partrec`,
   constructs a universal `2`-counter machine, and proves `TwoCounterHalting ∈ RE \ co-RE` and
   `¬ ComputablePred TwoCounterHalting`.
-/

namespace PNP.Minsky61

open Encodable Denumerable
open Nat.Partrec (Code)

/-! ## Section 1: Concrete Binary Turing Machines (`BinaryTM`) -/

/-- Head movement direction for a binary Turing machine. -/
inductive BTMDir : Type
  | left
  | right
  deriving DecidableEq, Repr

/-- Transition action for a binary Turing machine: halt or write a bit, move, and transition. -/
inductive BTMAction : Type
  | halt
  | step (write : Bool) (dir : BTMDir) (next : ℕ)
  deriving DecidableEq, Repr

/-- A concrete deterministic binary Turing machine: one `(onFalse, onTrue)` transition pair
per control state. -/
structure BinaryTM : Type where
  trans : List (BTMAction × BTMAction)
  deriving DecidableEq, Repr

/-- Configuration of a binary Turing machine with doubly-infinite tape represented by
base-2 integers `(leftNum, rightNum)` plus the scanned bit `head`. -/
structure BTMConfig : Type where
  state : ℕ
  leftNum : ℕ
  head : Bool
  rightNum : ℕ
  deriving DecidableEq, Repr

/-- Single-step deterministic transition of a `BinaryTM`. Out-of-bounds states and `.halt`
return `none`. -/
def btmStep (M : BinaryTM) (c : BTMConfig) : Option BTMConfig :=
  match M.trans[c.state]? with
  | none => none
  | some row =>
    match (if c.head then row.2 else row.1) with
    | .halt => none
    | .step w .left next =>
      some ⟨next, c.leftNum / 2, c.leftNum % 2 == 1, 2 * c.rightNum + w.toNat⟩
    | .step w .right next =>
      some ⟨next, 2 * c.leftNum + w.toNat, c.rightNum % 2 == 1, c.rightNum / 2⟩

/-- Multi-step execution of a `BinaryTM` for exactly `t` steps. -/
def btmStepN (M : BinaryTM) (t : ℕ) (c : BTMConfig) : Option BTMConfig :=
  detStepN (btmStep M) t c

/-- `M` halts in exactly `t` steps from `c` at terminal configuration `c_end`. -/
def BTMHaltsIn (M : BinaryTM) (t : ℕ) (c c_end : BTMConfig) : Prop :=
  DetHaltsIn (btmStep M) t c c_end

/-- `M` halts in finitely many steps from `c`. -/
def BTMHaltsFrom (M : BinaryTM) (c : BTMConfig) : Prop :=
  DetHaltsFrom (btmStep M) c

/-- Doubly-infinite `ℤ → Bool` tape interpretation of `BTMConfig`: cell `0` is `head`,
positive cell `+(n+1)` is bit `n` of `rightNum`, negative cell `-(n+1)` is bit `n` of `leftNum`. -/
def btmTapeAt (c : BTMConfig) : ℤ → Bool
  | 0 => c.head
  | Int.ofNat (n + 1) => c.rightNum.testBit n
  | Int.negSucc n => c.leftNum.testBit n

/-- Helper: bit `0` of `2 * n + b.toNat` is `b`. -/
theorem testBit_two_mul_add_toNat_zero (n : ℕ) (b : Bool) :
    (2 * n + b.toNat).testBit 0 = b := by
  cases b <;> simp [Nat.testBit_zero]

/-- Helper: bit `k + 1` of `2 * n + b.toNat` is bit `k` of `n`. -/
theorem testBit_two_mul_add_toNat_succ (n : ℕ) (b : Bool) (k : ℕ) :
    (2 * n + b.toNat).testBit (k + 1) = n.testBit k := by
  rw [Nat.testBit_succ]
  cases b <;> simp [Nat.mul_add_div]

/-- Moving right with write bit `w` shifts the doubly-infinite tape left by one cell
after writing `w` at position `0`. -/
theorem btmTapeAt_moveRight (q L R : ℕ) (h w : Bool) (z : ℤ) :
    btmTapeAt ⟨q, 2 * L + w.toNat, R % 2 == 1, R / 2⟩ z =
      if z = -1 then w else btmTapeAt ⟨q, L, h, R⟩ (z + 1) := by
  cases z with
  | ofNat n =>
    cases n with
    | zero =>
      simp only [btmTapeAt, Int.ofNat_eq_natCast, Nat.cast_zero, zero_add]
      have hne : (0 : ℤ) ≠ -1 := by omega
      simp only [hne, ↓reduceIte]
      change (R % 2 == 1) = R.testBit 0
      rw [Nat.testBit_zero]
      rcases Nat.mod_two_eq_zero_or_one R with hR | hR <;> simp [hR]
    | succ n =>
      have hne : (Int.ofNat (n + 1) : ℤ) ≠ -1 := by
        rw [Int.ofNat_eq_natCast]; omega
      simp only [hne, ↓reduceIte, btmTapeAt]
      change (R / 2).testBit n = R.testBit (n + 1)
      rw [Nat.testBit_succ]
  | negSucc n =>
    cases n with
    | zero =>
      simp only [btmTapeAt, Int.negSucc_eq, Nat.cast_zero, zero_add, ↓reduceIte]
      exact testBit_two_mul_add_toNat_zero L w
    | succ n =>
      have hne : Int.negSucc (n + 1) ≠ -1 := by omega
      simp only [hne, ↓reduceIte]
      have hadd : Int.negSucc (n + 1) + 1 = Int.negSucc n := by omega
      rw [hadd]
      exact testBit_two_mul_add_toNat_succ L w n

/-- Moving left with write bit `w` shifts the doubly-infinite tape right by one cell
after writing `w` at position `0`. -/
theorem btmTapeAt_moveLeft (q L R : ℕ) (h w : Bool) (z : ℤ) :
    btmTapeAt ⟨q, L / 2, L % 2 == 1, 2 * R + w.toNat⟩ z =
      if z = 1 then w else btmTapeAt ⟨q, L, h, R⟩ (z - 1) := by
  cases z with
  | ofNat n =>
    cases n with
    | zero =>
      have hne : (0 : ℤ) ≠ 1 := by omega
      simp only [Int.ofNat_eq_natCast, Nat.cast_zero, hne, ↓reduceIte, btmTapeAt, zero_sub]
      change (L % 2 == 1) = L.testBit 0
      rw [Nat.testBit_zero]
      rcases Nat.mod_two_eq_zero_or_one L with hL | hL <;> simp [hL]
    | succ n =>
      cases n with
      | zero =>
        simp only [btmTapeAt, show Int.ofNat 1 = (1 : ℤ) from rfl, ↓reduceIte]
        exact testBit_two_mul_add_toNat_zero R w
      | succ n =>
        have hne : (Int.ofNat (n + 2) : ℤ) ≠ 1 := by
          rw [Int.ofNat_eq_natCast]; omega
        simp only [hne, ↓reduceIte]
        have hsub : Int.ofNat (n + 2) - 1 = Int.ofNat (n + 1) := by
          simp only [Int.ofNat_eq_natCast]; omega
        rw [hsub]
        exact testBit_two_mul_add_toNat_succ R w n
  | negSucc n =>
    have hne : Int.negSucc n ≠ 1 := by omega
    simp only [hne, ↓reduceIte]
    have hsub : Int.negSucc n - 1 = Int.negSucc (n + 1) := by omega
    rw [hsub]
    simp only [btmTapeAt]
    rw [Nat.testBit_succ]

/-! ## Section 2: Constructive `BinaryTM` → `3`-Counter → `2`-Counter Simulation -/

/-- Construct a `3`-counter configuration from `(pc, c0, c1, c2)`. -/
def mkCfg3 (pc c0 c1 c2 : ℕ) : MinskyConfig 3 :=
  ⟨pc, fun r => if r.val = 0 then c0 else if r.val = 1 then c1 else c2⟩

/-- Register `0` of `mkCfg3 pc c0 c1 c2`. -/
@[simp] theorem mkCfg3_r0 (pc c0 c1 c2 : ℕ) : (mkCfg3 pc c0 c1 c2).regs 0 = c0 := rfl
/-- Register `1` of `mkCfg3 pc c0 c1 c2`. -/
@[simp] theorem mkCfg3_r1 (pc c0 c1 c2 : ℕ) : (mkCfg3 pc c0 c1 c2).regs 1 = c1 := rfl
/-- Register `2` of `mkCfg3 pc c0 c1 c2`. -/
@[simp] theorem mkCfg3_r2 (pc c0 c1 c2 : ℕ) : (mkCfg3 pc c0 c1 c2).regs 2 = c2 := rfl

/-- Single-step helper for `3`-counter increment on register `0`. -/
private theorem step3_inc0 {M : MinskyMachine 3} {pc next c0 c1 c2 : ℕ}
    (h : M.prog[pc]? = some (.inc 0 next)) :
    minskyStep M (mkCfg3 pc c0 c1 c2) = some (mkCfg3 next (c0 + 1) c1 c2) := by
  rw [minskyStep_inc (c := mkCfg3 pc c0 c1 c2) h]
  exact congrArg some (MinskyConfig.ext rfl (fun r : Fin 3 => by fin_cases r <;> rfl))

/-- Single-step helper for `3`-counter increment on register `1`. -/
private theorem step3_inc1 {M : MinskyMachine 3} {pc next c0 c1 c2 : ℕ}
    (h : M.prog[pc]? = some (.inc 1 next)) :
    minskyStep M (mkCfg3 pc c0 c1 c2) = some (mkCfg3 next c0 (c1 + 1) c2) := by
  rw [minskyStep_inc (c := mkCfg3 pc c0 c1 c2) h]
  exact congrArg some (MinskyConfig.ext rfl (fun r : Fin 3 => by fin_cases r <;> rfl))

/-- Single-step helper for `3`-counter increment on register `2`. -/
private theorem step3_inc2 {M : MinskyMachine 3} {pc next c0 c1 c2 : ℕ}
    (h : M.prog[pc]? = some (.inc 2 next)) :
    minskyStep M (mkCfg3 pc c0 c1 c2) = some (mkCfg3 next c0 c1 (c2 + 1)) := by
  rw [minskyStep_inc (c := mkCfg3 pc c0 c1 c2) h]
  exact congrArg some (MinskyConfig.ext rfl (fun r : Fin 3 => by fin_cases r <;> rfl))

/-- Single-step helper for `3`-counter `decJump` on register `0` when zero. -/
private theorem step3_dec0_zero {M : MinskyMachine 3} {pc nz ns c1 c2 : ℕ}
    (h : M.prog[pc]? = some (.decJump 0 nz ns)) :
    minskyStep M (mkCfg3 pc 0 c1 c2) = some (mkCfg3 nz 0 c1 c2) :=
  minskyStep_decJump_zero (c := mkCfg3 pc 0 c1 c2) h rfl

/-- Single-step helper for `3`-counter `decJump` on register `0` when nonzero. -/
private theorem step3_dec0_succ {M : MinskyMachine 3} {pc nz ns c0 c1 c2 : ℕ}
    (h : M.prog[pc]? = some (.decJump 0 nz ns)) :
    minskyStep M (mkCfg3 pc (c0 + 1) c1 c2) = some (mkCfg3 ns c0 c1 c2) := by
  rw [minskyStep_decJump_succ (c := mkCfg3 pc (c0 + 1) c1 c2) h (Nat.succ_ne_zero c0)]
  exact congrArg some (MinskyConfig.ext rfl (fun r : Fin 3 => by fin_cases r <;> simp [mkCfg3]))

/-- Single-step helper for `3`-counter `decJump` on register `1` when zero. -/
private theorem step3_dec1_zero {M : MinskyMachine 3} {pc nz ns c0 c2 : ℕ}
    (h : M.prog[pc]? = some (.decJump 1 nz ns)) :
    minskyStep M (mkCfg3 pc c0 0 c2) = some (mkCfg3 nz c0 0 c2) :=
  minskyStep_decJump_zero (c := mkCfg3 pc c0 0 c2) h rfl

/-- Single-step helper for `3`-counter `decJump` on register `1` when nonzero. -/
private theorem step3_dec1_succ {M : MinskyMachine 3} {pc nz ns c0 c1 c2 : ℕ}
    (h : M.prog[pc]? = some (.decJump 1 nz ns)) :
    minskyStep M (mkCfg3 pc c0 (c1 + 1) c2) = some (mkCfg3 ns c0 c1 c2) := by
  rw [minskyStep_decJump_succ (c := mkCfg3 pc c0 (c1 + 1) c2) h (Nat.succ_ne_zero c1)]
  exact congrArg some (MinskyConfig.ext rfl (fun r : Fin 3 => by fin_cases r <;> simp [mkCfg3]))

/-- Single-step helper for `3`-counter `decJump` on register `2` when zero. -/
private theorem step3_dec2_zero {M : MinskyMachine 3} {pc nz ns c0 c1 : ℕ}
    (h : M.prog[pc]? = some (.decJump 2 nz ns)) :
    minskyStep M (mkCfg3 pc c0 c1 0) = some (mkCfg3 nz c0 c1 0) :=
  minskyStep_decJump_zero (c := mkCfg3 pc c0 c1 0) h rfl

/-- Single-step helper for `3`-counter `decJump` on register `2` when nonzero. -/
private theorem step3_dec2_succ {M : MinskyMachine 3} {pc nz ns c0 c1 c2 : ℕ}
    (h : M.prog[pc]? = some (.decJump 2 nz ns)) :
    minskyStep M (mkCfg3 pc c0 c1 (c2 + 1)) = some (mkCfg3 ns c0 c1 c2) := by
  rw [minskyStep_decJump_succ (c := mkCfg3 pc c0 c1 (c2 + 1)) h (Nat.succ_ne_zero c2)]
  exact congrArg some (MinskyConfig.ext rfl (fun r : Fin 3 => by fin_cases r <;> simp [mkCfg3]))

/-- Uniform block stride for compiling each `(state, head)` pair of a `BinaryTM` into
`MinskyMachine 3`. Every block has length `14`. -/
def tm3Stride : ℕ := 14

/-- Entry address in `compileTMTo3CM M` for `(state, head)` (clamped to end of program when
`state ≥ M.trans.length`). -/
def tm3Addr (M : BinaryTM) (state : ℕ) (head : Bool) : ℕ :=
  if state < M.trans.length then (2 * state + head.toNat) * tm3Stride
  else 2 * M.trans.length * tm3Stride

/-- Compile a single `BTMAction` at base address `b` into a `14`-instruction `MinskyMachine 3`
block acting on `(c0 = leftNum, c1 = rightNum, c2 = 0)`. -/
def compileBTMActionTo3 (M : BinaryTM) (b : ℕ) : BTMAction → List (MinskyInstr 3)
  | .halt => List.replicate tm3Stride .halt
  | .step w .right next =>
    let tF := tm3Addr M next false
    let tT := tm3Addr M next true
    -- 0..2: c2 := 2 * c0, c0 := 0
    -- 3..4: c0 := c2, c2 := 0 (then jump to 5 if w=true else 6)
    -- 5: c0 := c0 + 1, goto 6
    -- 6..8: div2 loop on c1 into c2 (even -> 9, odd -> 11)
    -- 9..10: copy c2 -> c1, goto tF
    -- 11..12: copy c2 -> c1, goto tT
    -- 13: pad halt
    [ .decJump 0 (b + 3) (b + 1),
      .inc 2 (b + 2),
      .inc 2 b,
      .decJump 2 (if w then b + 5 else b + 6) (b + 4),
      .inc 0 (b + 3),
      .inc 0 (b + 6),
      .decJump 1 (b + 9) (b + 7),
      .decJump 1 (b + 11) (b + 8),
      .inc 2 (b + 6),
      .decJump 2 tF (b + 10),
      .inc 1 (b + 9),
      .decJump 2 tT (b + 12),
      .inc 1 (b + 11),
      .halt ]
  | .step w .left next =>
    let tF := tm3Addr M next false
    let tT := tm3Addr M next true
    -- Mirror image: double c1 (+w), then halve c0 branching on parity
    [ .decJump 1 (b + 3) (b + 1),
      .inc 2 (b + 2),
      .inc 2 b,
      .decJump 2 (if w then b + 5 else b + 6) (b + 4),
      .inc 1 (b + 3),
      .inc 1 (b + 6),
      .decJump 0 (b + 9) (b + 7),
      .decJump 0 (b + 11) (b + 8),
      .inc 2 (b + 6),
      .decJump 2 tF (b + 10),
      .inc 0 (b + 9),
      .decJump 2 tT (b + 12),
      .inc 0 (b + 11),
      .halt ]

/-- Every compiled `BTMAction` block has exact length `tm3Stride = 14`. -/
@[simp] theorem compileBTMActionTo3_length (M : BinaryTM) (b : ℕ) (act : BTMAction) :
    (compileBTMActionTo3 M b act).length = tm3Stride := by
  cases act with
  | halt => simp [compileBTMActionTo3]
  | step w dir next => cases dir <;> rfl

/-- Constructive compiler from `BinaryTM` to `MinskyMachine 3`. -/
def compileTMTo3CM (M : BinaryTM) : MinskyMachine 3 :=
  ⟨((List.range (2 * M.trans.length)).map fun idx =>
      let q := idx / 2
      let h := (idx % 2 == 1)
      let act := match M.trans[q]? with
        | none => .halt
        | some row => if h then row.2 else row.1
      compileBTMActionTo3 M (idx * tm3Stride) act).flatten⟩

/-- Total program length of `compileTMTo3CM M` is `2 * M.trans.length * tm3Stride`. -/
theorem compileTMTo3CM_length (M : BinaryTM) :
    (compileTMTo3CM M).prog.length = 2 * M.trans.length * tm3Stride := by
  unfold compileTMTo3CM
  rw [List.length_flatten, List.map_map]
  have hmap : (List.map (List.length ∘ fun idx =>
      compileBTMActionTo3 M (idx * tm3Stride)
        (match M.trans[idx / 2]? with
         | none => BTMAction.halt
         | some row => if (idx % 2 == 1) then row.2 else row.1))
      (List.range (2 * M.trans.length))) =
      List.replicate (2 * M.trans.length) tm3Stride := by
    apply List.ext_getElem
    · simp
    · intro i hi1 hi2
      simp only [List.getElem_map, Function.comp_def,
        compileBTMActionTo3_length, List.getElem_replicate]
  rw [hmap, List.sum_replicate, smul_eq_mul]

/-- Every `(q, head)` block with `q < M.trans.length` appears verbatim in `compileTMTo3CM M`
at `tm3Addr M q head`. -/
theorem compileTMTo3CM_blockContains (M : BinaryTM) {q : ℕ} (hq : q < M.trans.length)
    (head : Bool) :
    BlockContains (compileTMTo3CM M) (tm3Addr M q head)
      (compileBTMActionTo3 M (tm3Addr M q head)
        (if head then M.trans[q].2 else M.trans[q].1)) := by
  let idx := 2 * q + head.toNat
  have hidx : idx < 2 * M.trans.length := by cases head <;> simp [idx] <;> omega
  have haddr : tm3Addr M q head = idx * tm3Stride := by simp [tm3Addr, hq, idx]
  let blocks := (List.range (2 * M.trans.length)).map fun i =>
    let q' := i / 2
    let h' := (i % 2 == 1)
    let act := match M.trans[q']? with
      | none => .halt
      | some row => if h' then row.2 else row.1
    compileBTMActionTo3 M (i * tm3Stride) act
  have hlen_i : idx < blocks.length := by simp [blocks, hidx]
  have hblk := blockContains_flatten blocks idx hlen_i
  have hoff : blockOffset blocks idx = idx * tm3Stride := by
    have hconst : ∀ (n m : ℕ) (f : ℕ → List (MinskyInstr 3)),
        (∀ j, (f j).length = tm3Stride) → m ≤ n →
        blockOffset ((List.range n).map f) m = m * tm3Stride := by
      intro n m f hf hmn
      induction m generalizing n f with
      | zero =>
        cases n with
        | zero => simp [blockOffset]
        | succ n => rw [List.range_succ_eq_map]; simp [blockOffset]
      | succ m ih =>
        cases n with
        | zero => omega
        | succ n =>
          rw [List.range_succ_eq_map, List.map_cons, List.map_map, blockOffset, hf 0]
          have ih' := ih n (fun j => f (j + 1)) (fun j => hf (j + 1)) (by omega)
          simp only [Function.comp_def] at ih' ⊢
          rw [ih']; ring
    exact hconst (2 * M.trans.length) idx _ (fun _ => compileBTMActionTo3_length _ _ _)
      (Nat.le_of_lt hidx)
  rw [hoff] at hblk
  have hdiv : idx / 2 = q := by
    cases head with
    | false => simp [idx]
    | true => simp [idx]; omega
  have hmod : (idx % 2 == 1) = head := by cases head <;> simp [idx]
  have hget : blocks[idx] =
      compileBTMActionTo3 M (idx * tm3Stride)
        (if head then M.trans[q].2 else M.trans[q].1) := by
    simp only [blocks, List.getElem_map, List.getElem_range, hdiv, hmod,
      List.getElem?_eq_getElem hq]
  rw [hget] at hblk
  rwa [haddr]

/-- Encode a `BTMConfig` into a `MinskyConfig 3` holding `(leftNum, rightNum, 0)`. -/
def encodeBTMTo3Cfg (M : BinaryTM) (c : BTMConfig) : MinskyConfig 3 :=
  mkCfg3 (tm3Addr M c.state c.head) c.leftNum c.rightNum 0

/-- Helper: `3`-counter double-into-`r2` loop on register `0`. -/
private theorem tm3_double0 {M : MinskyMachine 3} {b : ℕ}
    (h0 : M.prog[b]? = some (.decJump 0 (b + 3) (b + 1)))
    (h1 : M.prog[b + 1]? = some (.inc 2 (b + 2)))
    (h2 : M.prog[b + 2]? = some (.inc 2 b)) (a r1 acc : ℕ) :
    minskyStepN M (3 * a + 1) (mkCfg3 b a r1 acc) =
      some (mkCfg3 (b + 3) 0 r1 (acc + 2 * a)) := by
  induction a generalizing acc with
  | zero => simpa [minskyStepN] using step3_dec0_zero h0
  | succ a ih =>
    have s1 := step3_dec0_succ (c0 := a) (c1 := r1) (c2 := acc) h0
    have s2 := step3_inc2 (c0 := a) (c1 := r1) (c2 := acc) h1
    have s3 := step3_inc2 (c0 := a) (c1 := r1) (c2 := acc + 1) h2
    have s123 : minskyStepN M 3 (mkCfg3 b (a + 1) r1 acc) =
        some (mkCfg3 b a r1 (acc + 2)) := by
      simp only [minskyStepN, detStepN, s1, s2, s3, Option.bind_some]
    have hcomb := detStepN_trans (f := minskyStep M) s123 (ih (acc + 2))
    rw [show 3 + (3 * a + 1) = 3 * (a + 1) + 1 by omega,
      show acc + 2 + 2 * a = acc + 2 * (a + 1) by omega] at hcomb
    exact hcomb

/-- Helper: `3`-counter double-into-`r2` loop on register `1`. -/
private theorem tm3_double1 {M : MinskyMachine 3} {b : ℕ}
    (h0 : M.prog[b]? = some (.decJump 1 (b + 3) (b + 1)))
    (h1 : M.prog[b + 1]? = some (.inc 2 (b + 2)))
    (h2 : M.prog[b + 2]? = some (.inc 2 b)) (r0 a acc : ℕ) :
    minskyStepN M (3 * a + 1) (mkCfg3 b r0 a acc) =
      some (mkCfg3 (b + 3) r0 0 (acc + 2 * a)) := by
  induction a generalizing acc with
  | zero => simpa [minskyStepN] using step3_dec1_zero h0
  | succ a ih =>
    have s1 := step3_dec1_succ (c0 := r0) (c1 := a) (c2 := acc) h0
    have s2 := step3_inc2 (c0 := r0) (c1 := a) (c2 := acc) h1
    have s3 := step3_inc2 (c0 := r0) (c1 := a) (c2 := acc + 1) h2
    have s123 : minskyStepN M 3 (mkCfg3 b r0 (a + 1) acc) =
        some (mkCfg3 b r0 a (acc + 2)) := by
      simp only [minskyStepN, detStepN, s1, s2, s3, Option.bind_some]
    have hcomb := detStepN_trans (f := minskyStep M) s123 (ih (acc + 2))
    rw [show 3 + (3 * a + 1) = 3 * (a + 1) + 1 by omega,
      show acc + 2 + 2 * a = acc + 2 * (a + 1) by omega] at hcomb
    exact hcomb

/-- Helper: `3`-counter move `r2 → r0` jumping to `target`. -/
private theorem tm3_move20 {M : MinskyMachine 3} {p target : ℕ}
    (h0 : M.prog[p]? = some (.decJump 2 target (p + 1)))
    (h1 : M.prog[p + 1]? = some (.inc 0 p)) (a r1 c : ℕ) :
    minskyStepN M (2 * c + 1) (mkCfg3 p a r1 c) =
      some (mkCfg3 target (a + c) r1 0) := by
  induction c generalizing a with
  | zero => simpa [minskyStepN] using step3_dec2_zero h0
  | succ c ih =>
    have s1 := step3_dec2_succ (c0 := a) (c1 := r1) (c2 := c) h0
    have s2 := step3_inc0 (c0 := a) (c1 := r1) (c2 := c) h1
    have s12 : minskyStepN M 2 (mkCfg3 p a r1 (c + 1)) =
        some (mkCfg3 p (a + 1) r1 c) := by
      simp only [minskyStepN, detStepN, s1, s2, Option.bind_some]
    have hcomb := detStepN_trans (f := minskyStep M) s12 (ih (a + 1))
    rw [show 2 + (2 * c + 1) = 2 * (c + 1) + 1 by omega,
      show a + 1 + c = a + (c + 1) by omega] at hcomb
    exact hcomb

/-- Helper: `3`-counter move `r2 → r1` jumping to `target`. -/
private theorem tm3_move21 {M : MinskyMachine 3} {p target : ℕ}
    (h0 : M.prog[p]? = some (.decJump 2 target (p + 1)))
    (h1 : M.prog[p + 1]? = some (.inc 1 p)) (r0 a c : ℕ) :
    minskyStepN M (2 * c + 1) (mkCfg3 p r0 a c) =
      some (mkCfg3 target r0 (a + c) 0) := by
  induction c generalizing a with
  | zero => simpa [minskyStepN] using step3_dec2_zero h0
  | succ c ih =>
    have s1 := step3_dec2_succ (c0 := r0) (c1 := a) (c2 := c) h0
    have s2 := step3_inc1 (c0 := r0) (c1 := a) (c2 := c) h1
    have s12 : minskyStepN M 2 (mkCfg3 p r0 a (c + 1)) =
        some (mkCfg3 p r0 (a + 1) c) := by
      simp only [minskyStepN, detStepN, s1, s2, Option.bind_some]
    have hcomb := detStepN_trans (f := minskyStep M) s12 (ih (a + 1))
    rw [show 2 + (2 * c + 1) = 2 * (c + 1) + 1 by omega,
      show a + 1 + c = a + (c + 1) by omega] at hcomb
    exact hcomb

/-- Helper: `3`-counter halve `r1` into `r2`, branching on parity (`evenT` vs `oddT`). -/
private theorem tm3_halve1 {M : MinskyMachine 3} {p evenT oddT : ℕ}
    (h0 : M.prog[p]? = some (.decJump 1 evenT (p + 1)))
    (h1 : M.prog[p + 1]? = some (.decJump 1 oddT (p + 2)))
    (h2 : M.prog[p + 2]? = some (.inc 2 p)) (r0 n acc : ℕ) :
    ∃ t > 0, minskyStepN M t (mkCfg3 p r0 n acc) =
      some (mkCfg3 (if n % 2 == 1 then oddT else evenT) r0 0 (acc + n / 2)) := by
  induction n using Nat.strong_induction_on generalizing acc with
  | h n ih =>
    rcases n with _ | _ | n
    · exact ⟨1, by omega, by simpa [minskyStepN] using step3_dec1_zero h0⟩
    · have s1 := step3_dec1_succ (c0 := r0) (c1 := 0) (c2 := acc) h0
      have s2 := step3_dec1_zero (c0 := r0) (c2 := acc) h1
      exact ⟨2, by omega, by simp [minskyStepN, detStepN, s1, s2]⟩
    · have s1 := step3_dec1_succ (c0 := r0) (c1 := n + 1) (c2 := acc) h0
      have s2 := step3_dec1_succ (c0 := r0) (c1 := n) (c2 := acc) h1
      have s3 := step3_inc2 (c0 := r0) (c1 := n) (c2 := acc) h2
      have s123 : minskyStepN M 3 (mkCfg3 p r0 (n + 2) acc) =
          some (mkCfg3 p r0 n (acc + 1)) := by
        simp only [minskyStepN, detStepN, s1, s2, s3, Option.bind_some]
      obtain ⟨t, ht, hrun⟩ := ih n (by omega) (acc + 1)
      refine ⟨3 + t, by omega, ?_⟩
      have hcomb := detStepN_trans (f := minskyStep M) s123 hrun
      have hmod : (n + 2) % 2 = n % 2 := by omega
      have hdiv : (n + 2) / 2 = n / 2 + 1 := by omega
      simpa [minskyStepN, hmod, hdiv, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hcomb

/-- Helper: `3`-counter halve `r0` into `r2`, branching on parity (`evenT` vs `oddT`). -/
private theorem tm3_halve0 {M : MinskyMachine 3} {p evenT oddT : ℕ}
    (h0 : M.prog[p]? = some (.decJump 0 evenT (p + 1)))
    (h1 : M.prog[p + 1]? = some (.decJump 0 oddT (p + 2)))
    (h2 : M.prog[p + 2]? = some (.inc 2 p)) (n r1 acc : ℕ) :
    ∃ t > 0, minskyStepN M t (mkCfg3 p n r1 acc) =
      some (mkCfg3 (if n % 2 == 1 then oddT else evenT) 0 r1 (acc + n / 2)) := by
  induction n using Nat.strong_induction_on generalizing acc with
  | h n ih =>
    rcases n with _ | _ | n
    · exact ⟨1, by omega, by simpa [minskyStepN] using step3_dec0_zero h0⟩
    · have s1 := step3_dec0_succ (c0 := 0) (c1 := r1) (c2 := acc) h0
      have s2 := step3_dec0_zero (c1 := r1) (c2 := acc) h1
      exact ⟨2, by omega, by simp [minskyStepN, detStepN, s1, s2]⟩
    · have s1 := step3_dec0_succ (c0 := n + 1) (c1 := r1) (c2 := acc) h0
      have s2 := step3_dec0_succ (c0 := n) (c1 := r1) (c2 := acc) h1
      have s3 := step3_inc2 (c0 := n) (c1 := r1) (c2 := acc) h2
      have s123 : minskyStepN M 3 (mkCfg3 p (n + 2) r1 acc) =
          some (mkCfg3 p n r1 (acc + 1)) := by
        simp only [minskyStepN, detStepN, s1, s2, s3, Option.bind_some]
      obtain ⟨t, ht, hrun⟩ := ih n (by omega) (acc + 1)
      refine ⟨3 + t, by omega, ?_⟩
      have hcomb := detStepN_trans (f := minskyStep M) s123 hrun
      have hmod : (n + 2) % 2 = n % 2 := by omega
      have hdiv : (n + 2) / 2 = n / 2 + 1 := by omega
      simpa [minskyStepN, hmod, hdiv, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hcomb

/-- Halted `BinaryTM` configurations map to immediately halted `MinskyMachine 3` configurations. -/
theorem compileTMTo3CM_step_none (M : BinaryTM) (c : BTMConfig)
    (hnone : btmStep M c = none) :
    minskyStep (compileTMTo3CM M) (encodeBTMTo3Cfg M c) = none := by
  unfold btmStep at hnone
  cases hq : M.trans[c.state]? with
  | none =>
    have hge : M.trans.length ≤ c.state := List.getElem?_eq_none_iff.mp hq
    have haddr : tm3Addr M c.state c.head = (compileTMTo3CM M).prog.length := by
      simp [tm3Addr, Nat.not_lt.mpr hge, compileTMTo3CM_length]
    unfold minskyStep encodeBTMTo3Cfg mkCfg3
    dsimp only
    rw [haddr, List.getElem?_eq_none le_rfl]
  | some row =>
    have hlt : c.state < M.trans.length := by
      by_contra hge
      rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hq
      cases hq
    have hrow : M.trans[c.state] = row := Option.some.inj (by rwa [List.getElem?_eq_getElem hlt] at hq)
    rw [hq] at hnone; dsimp only at hnone
    cases hact : (if c.head then row.2 else row.1) with
    | step w dir next =>
      rw [hact] at hnone
      cases dir <;> cases hnone
    | halt =>
      have hblk := compileTMTo3CM_blockContains M hlt c.head
      rw [hrow, hact] at hblk
      have h0 : (compileTMTo3CM M).prog[tm3Addr M c.state c.head]? = some .halt := by
        simpa [compileBTMActionTo3, tm3Stride] using hblk 0 (by simp [compileBTMActionTo3, tm3Stride])
      unfold minskyStep encodeBTMTo3Cfg mkCfg3
      dsimp only
      rw [h0]

/-- Active `BinaryTM` transitions simulate in a positive finite number of `3`-counter steps. -/
theorem compileTMTo3CM_step_some (M : BinaryTM) {c c' : BTMConfig}
    (hsome : btmStep M c = some c') :
    ∃ t > 0, minskyStepN (compileTMTo3CM M) t (encodeBTMTo3Cfg M c) =
      some (encodeBTMTo3Cfg M c') := by
  unfold btmStep at hsome
  cases hq : M.trans[c.state]? with
  | none => rw [hq] at hsome; cases hsome
  | some row =>
    have hlt : c.state < M.trans.length := by
      by_contra hge
      rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hq
      cases hq
    have hrow : M.trans[c.state] = row :=
      Option.some.inj (by rwa [List.getElem?_eq_getElem hlt] at hq)
    rw [hq] at hsome; dsimp only at hsome
    have hblk := compileTMTo3CM_blockContains M hlt c.head
    rw [hrow] at hblk
    cases hact : (if c.head then row.2 else row.1) with
    | halt => rw [hact] at hsome; cases hsome
    | step w dir next =>
      rw [hact] at hsome hblk
      set b := tm3Addr M c.state c.head
      cases dir with
      | right =>
        cases hsome
        have g0 : (compileTMTo3CM M).prog[b]? = some (.decJump 0 (b + 3) (b + 1)) := by
          simpa [compileBTMActionTo3] using hblk 0 (by simp [compileBTMActionTo3])
        have g1 : (compileTMTo3CM M).prog[b + 1]? = some (.inc 2 (b + 2)) := by
          simpa [compileBTMActionTo3] using hblk 1 (by simp [compileBTMActionTo3])
        have g2 : (compileTMTo3CM M).prog[b + 2]? = some (.inc 2 b) := by
          simpa [compileBTMActionTo3] using hblk 2 (by simp [compileBTMActionTo3])
        have g3 : (compileTMTo3CM M).prog[b + 3]? =
            some (.decJump 2 (if w then b + 5 else b + 6) (b + 4)) := by
          simpa [compileBTMActionTo3] using hblk 3 (by simp [compileBTMActionTo3])
        have g4 : (compileTMTo3CM M).prog[b + 4]? = some (.inc 0 (b + 3)) := by
          simpa [compileBTMActionTo3] using hblk 4 (by simp [compileBTMActionTo3])
        have g5 : (compileTMTo3CM M).prog[b + 5]? = some (.inc 0 (b + 6)) := by
          simpa [compileBTMActionTo3] using hblk 5 (by simp [compileBTMActionTo3])
        have g6 : (compileTMTo3CM M).prog[b + 6]? = some (.decJump 1 (b + 9) (b + 7)) := by
          simpa [compileBTMActionTo3] using hblk 6 (by simp [compileBTMActionTo3])
        have g7 : (compileTMTo3CM M).prog[b + 7]? = some (.decJump 1 (b + 11) (b + 8)) := by
          simpa [compileBTMActionTo3] using hblk 7 (by simp [compileBTMActionTo3])
        have g8 : (compileTMTo3CM M).prog[b + 8]? = some (.inc 2 (b + 6)) := by
          simpa [compileBTMActionTo3] using hblk 8 (by simp [compileBTMActionTo3])
        have g9 : (compileTMTo3CM M).prog[b + 9]? =
            some (.decJump 2 (tm3Addr M next false) (b + 10)) := by
          simpa [compileBTMActionTo3] using hblk 9 (by simp [compileBTMActionTo3])
        have g10 : (compileTMTo3CM M).prog[b + 10]? = some (.inc 1 (b + 9)) := by
          simpa [compileBTMActionTo3] using hblk 10 (by simp [compileBTMActionTo3])
        have g11 : (compileTMTo3CM M).prog[b + 11]? =
            some (.decJump 2 (tm3Addr M next true) (b + 12)) := by
          simpa [compileBTMActionTo3] using hblk 11 (by simp [compileBTMActionTo3])
        have g12 : (compileTMTo3CM M).prog[b + 12]? = some (.inc 1 (b + 11)) := by
          simpa [compileBTMActionTo3] using hblk 12 (by simp [compileBTMActionTo3])
        have p1 := tm3_double0 g0 g1 g2 c.leftNum c.rightNum 0
        rw [Nat.zero_add] at p1
        have p2 := tm3_move20 g3 g4 0 c.rightNum (2 * c.leftNum)
        rw [Nat.zero_add] at p2
        have p12 := detStepN_trans (f := minskyStep (compileTMTo3CM M)) p1 p2
        have p_to6 : ∃ tA > 0, minskyStepN (compileTMTo3CM M) tA (encodeBTMTo3Cfg M c) =
            some (mkCfg3 (b + 6) (2 * c.leftNum + w.toNat) c.rightNum 0) := by
          cases w with
          | false =>
            exact ⟨3 * c.leftNum + 1 + (2 * (2 * c.leftNum) + 1), by omega,
              by simpa [minskyStepN, encodeBTMTo3Cfg] using p12⟩
          | true =>
            have s5 := step3_inc0 (c0 := 2 * c.leftNum) (c1 := c.rightNum) (c2 := 0) g5
            exact ⟨3 * c.leftNum + 1 + (2 * (2 * c.leftNum) + 1) + 1, by omega,
              detStepN_trans (f := minskyStep (compileTMTo3CM M))
                (by simpa [minskyStepN, encodeBTMTo3Cfg] using p12) (by rwa [detStepN_one])⟩
        obtain ⟨tA, htA, hA⟩ := p_to6
        obtain ⟨tB, htB, hB⟩ :=
          tm3_halve1 g6 g7 g8 (2 * c.leftNum + w.toNat) c.rightNum 0
        rw [Nat.zero_add] at hB
        have hAB := detStepN_trans (f := minskyStep (compileTMTo3CM M)) hA hB
        cases hpar : (c.rightNum % 2 == 1) with
        | false =>
          rw [hpar] at hAB
          have p3 := tm3_move21 g9 g10 (2 * c.leftNum + w.toNat) 0 (c.rightNum / 2)
          rw [Nat.zero_add] at p3
          exact ⟨tA + tB + (2 * (c.rightNum / 2) + 1), by omega, by
            simpa [minskyStepN, encodeBTMTo3Cfg, hpar] using
              detStepN_trans (f := minskyStep (compileTMTo3CM M)) hAB p3⟩
        | true =>
          rw [hpar] at hAB
          have p3 := tm3_move21 g11 g12 (2 * c.leftNum + w.toNat) 0 (c.rightNum / 2)
          rw [Nat.zero_add] at p3
          exact ⟨tA + tB + (2 * (c.rightNum / 2) + 1), by omega, by
            simpa [minskyStepN, encodeBTMTo3Cfg, hpar] using
              detStepN_trans (f := minskyStep (compileTMTo3CM M)) hAB p3⟩
      | left =>
        cases hsome
        have g0 : (compileTMTo3CM M).prog[b]? = some (.decJump 1 (b + 3) (b + 1)) := by
          simpa [compileBTMActionTo3] using hblk 0 (by simp [compileBTMActionTo3])
        have g1 : (compileTMTo3CM M).prog[b + 1]? = some (.inc 2 (b + 2)) := by
          simpa [compileBTMActionTo3] using hblk 1 (by simp [compileBTMActionTo3])
        have g2 : (compileTMTo3CM M).prog[b + 2]? = some (.inc 2 b) := by
          simpa [compileBTMActionTo3] using hblk 2 (by simp [compileBTMActionTo3])
        have g3 : (compileTMTo3CM M).prog[b + 3]? =
            some (.decJump 2 (if w then b + 5 else b + 6) (b + 4)) := by
          simpa [compileBTMActionTo3] using hblk 3 (by simp [compileBTMActionTo3])
        have g4 : (compileTMTo3CM M).prog[b + 4]? = some (.inc 1 (b + 3)) := by
          simpa [compileBTMActionTo3] using hblk 4 (by simp [compileBTMActionTo3])
        have g5 : (compileTMTo3CM M).prog[b + 5]? = some (.inc 1 (b + 6)) := by
          simpa [compileBTMActionTo3] using hblk 5 (by simp [compileBTMActionTo3])
        have g6 : (compileTMTo3CM M).prog[b + 6]? = some (.decJump 0 (b + 9) (b + 7)) := by
          simpa [compileBTMActionTo3] using hblk 6 (by simp [compileBTMActionTo3])
        have g7 : (compileTMTo3CM M).prog[b + 7]? = some (.decJump 0 (b + 11) (b + 8)) := by
          simpa [compileBTMActionTo3] using hblk 7 (by simp [compileBTMActionTo3])
        have g8 : (compileTMTo3CM M).prog[b + 8]? = some (.inc 2 (b + 6)) := by
          simpa [compileBTMActionTo3] using hblk 8 (by simp [compileBTMActionTo3])
        have g9 : (compileTMTo3CM M).prog[b + 9]? =
            some (.decJump 2 (tm3Addr M next false) (b + 10)) := by
          simpa [compileBTMActionTo3] using hblk 9 (by simp [compileBTMActionTo3])
        have g10 : (compileTMTo3CM M).prog[b + 10]? = some (.inc 0 (b + 9)) := by
          simpa [compileBTMActionTo3] using hblk 10 (by simp [compileBTMActionTo3])
        have g11 : (compileTMTo3CM M).prog[b + 11]? =
            some (.decJump 2 (tm3Addr M next true) (b + 12)) := by
          simpa [compileBTMActionTo3] using hblk 11 (by simp [compileBTMActionTo3])
        have g12 : (compileTMTo3CM M).prog[b + 12]? = some (.inc 0 (b + 11)) := by
          simpa [compileBTMActionTo3] using hblk 12 (by simp [compileBTMActionTo3])
        have p1 := tm3_double1 g0 g1 g2 c.leftNum c.rightNum 0
        rw [Nat.zero_add] at p1
        have p2 := tm3_move21 g3 g4 c.leftNum 0 (2 * c.rightNum)
        rw [Nat.zero_add] at p2
        have p12 := detStepN_trans (f := minskyStep (compileTMTo3CM M)) p1 p2
        have p_to6 : ∃ tA > 0, minskyStepN (compileTMTo3CM M) tA (encodeBTMTo3Cfg M c) =
            some (mkCfg3 (b + 6) c.leftNum (2 * c.rightNum + w.toNat) 0) := by
          cases w with
          | false =>
            exact ⟨3 * c.rightNum + 1 + (2 * (2 * c.rightNum) + 1), by omega,
              by simpa [minskyStepN, encodeBTMTo3Cfg] using p12⟩
          | true =>
            have s5 := step3_inc1 (c0 := c.leftNum) (c1 := 2 * c.rightNum) (c2 := 0) g5
            exact ⟨3 * c.rightNum + 1 + (2 * (2 * c.rightNum) + 1) + 1, by omega,
              detStepN_trans (f := minskyStep (compileTMTo3CM M))
                (by simpa [minskyStepN, encodeBTMTo3Cfg] using p12) (by rwa [detStepN_one])⟩
        obtain ⟨tA, htA, hA⟩ := p_to6
        obtain ⟨tB, htB, hB⟩ :=
          tm3_halve0 g6 g7 g8 c.leftNum (2 * c.rightNum + w.toNat) 0
        rw [Nat.zero_add] at hB
        have hAB := detStepN_trans (f := minskyStep (compileTMTo3CM M)) hA hB
        cases hpar : (c.leftNum % 2 == 1) with
        | false =>
          rw [hpar] at hAB
          have p3 := tm3_move20 g9 g10 0 (2 * c.rightNum + w.toNat) (c.leftNum / 2)
          rw [Nat.zero_add] at p3
          exact ⟨tA + tB + (2 * (c.leftNum / 2) + 1), by omega, by
            simpa [minskyStepN, encodeBTMTo3Cfg, hpar] using
              detStepN_trans (f := minskyStep (compileTMTo3CM M)) hAB p3⟩
        | true =>
          rw [hpar] at hAB
          have p3 := tm3_move20 g11 g12 0 (2 * c.rightNum + w.toNat) (c.leftNum / 2)
          rw [Nat.zero_add] at p3
          exact ⟨tA + tB + (2 * (c.leftNum / 2) + 1), by omega, by
            simpa [minskyStepN, encodeBTMTo3Cfg, hpar] using
              detStepN_trans (f := minskyStep (compileTMTo3CM M)) hAB p3⟩

/-- Constructive `BinaryTM` → `Minsky2CM` compiler obtained by composing `compileTMTo3CM`
with `compileKTo2`. -/
def compileTMTo2CM (M : BinaryTM) : Minsky2CM :=
  compileKTo2 (compileTMTo3CM M)

/-- Configuration encoding from `BinaryTM` directly into `compileTMTo2CM M`:
`(state, L, h, R)` maps to `(entryAddr, 2 ^ L * 3 ^ R, 0)`. -/
def encodeBTMTo2Cfg (M : BinaryTM) (c : BTMConfig) : Minsky2Config :=
  encodeKTo2Cfg (compileTMTo3CM M) (encodeBTMTo3Cfg M c)

/-- Explicit value of register `0` under `encodeBTMTo2Cfg`: `2 ^ c.leftNum * 3 ^ c.rightNum`. -/
theorem encodeBTMTo2Cfg_regs_zero (M : BinaryTM) (c : BTMConfig) :
    (encodeBTMTo2Cfg M c).regs 0 = 2 ^ c.leftNum * 3 ^ c.rightNum := by
  simp only [encodeBTMTo2Cfg, encodeKTo2Cfg, mkCfg2_regs_zero, godelEncode, encodeBTMTo3Cfg,
    mkCfg3, Fin.prod_univ_three]
  change (nthPrime 0) ^ c.leftNum * (nthPrime 1) ^ c.rightNum * (nthPrime 2) ^ 0 = _
  have hp0 : nthPrime 0 = 2 := rfl
  have hp1 : nthPrime 1 = 3 := rfl
  rw [hp0, hp1, pow_zero, mul_one]

/-- **Constructive `BinaryTM` → `3`-Counter and `2`-Counter Simulation Theorem:**
Every binary Turing machine `M` compiles constructively to `compileTMTo3CM M` and
`compileTMTo2CM M` with exact bidirectional halting and terminal-configuration equivalence. -/
theorem btm_to_two_counter_simulation (M : BinaryTM) (c : BTMConfig) :
    (BTMHaltsFrom M c ↔ MinskyHaltsFrom (compileTMTo3CM M) (encodeBTMTo3Cfg M c)) ∧
    (BTMHaltsFrom M c ↔ MinskyHaltsFrom (compileTMTo2CM M) (encodeBTMTo2Cfg M c)) ∧
    (∀ n c_end, BTMHaltsIn M n c c_end →
      ∃ t, MinskyHaltsIn (compileTMTo2CM M) t (encodeBTMTo2Cfg M c) (encodeBTMTo2Cfg M c_end)) ∧
    (∀ t c2_end, MinskyHaltsIn (compileTMTo2CM M) t (encodeBTMTo2Cfg M c) c2_end →
      ∃ n c_end, BTMHaltsIn M n c c_end ∧ c2_end = encodeBTMTo2Cfg M c_end) := by
  have h3 := det_lockstep_halts_exact (btmStep M) (minskyStep (compileTMTo3CM M))
    (encodeBTMTo3Cfg M) (compileTMTo3CM_step_none M) (fun _ _ h => compileTMTo3CM_step_some M h)
  have h3iff : BTMHaltsFrom M c ↔ MinskyHaltsFrom (compileTMTo3CM M) (encodeBTMTo3Cfg M c) := by
    constructor
    · rintro ⟨n, ce, hn⟩; obtain ⟨t, ht⟩ := h3.1 n c ce hn; exact ⟨t, _, ht⟩
    · rintro ⟨t, c3, ht⟩; obtain ⟨n, ce, hn, _⟩ := h3.2 t c c3 ht; exact ⟨n, ce, hn⟩
  have hk2 := minsky_k_to_2_simulation (compileTMTo3CM M) (encodeBTMTo3Cfg M c)
  refine ⟨h3iff, h3iff.trans hk2.1, ?_, ?_⟩
  · intro n c_end hn
    obtain ⟨t3, ht3⟩ := h3.1 n c c_end hn
    exact hk2.2.1 t3 (encodeBTMTo3Cfg M c_end) ht3
  · intro t c2_end ht
    obtain ⟨t3, c3_end, ht3, rfl⟩ := hk2.2.2.1 t c2_end ht
    obtain ⟨n, c_end, hn, rfl⟩ := h3.2 t3 c c3_end ht3
    exact ⟨n, c_end, hn, rfl⟩

/-! ## Section 3: Constructive `2`-Counter → `BinaryTM` Simulation -/

/-- Unary bit-block integer: `2 ^ n - 1` (`n` least-significant bits equal to `1`). -/
def unaryNat (n : ℕ) : ℕ := 2 ^ n - 1

/-- `unaryNat 0 = 0`. -/
@[simp] theorem unaryNat_zero : unaryNat 0 = 0 := rfl

/-- `unaryNat (n + 1) = 2 * unaryNat n + 1`. -/
theorem unaryNat_succ (n : ℕ) : unaryNat (n + 1) = 2 * unaryNat n + 1 := by
  unfold unaryNat
  have hpos : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  rw [pow_succ']
  omega

/-- Halving `unaryNat (n + 1)` yields `unaryNat n` with odd parity `1`. -/
theorem unaryNat_succ_div_mod (n : ℕ) :
    unaryNat (n + 1) / 2 = unaryNat n ∧ unaryNat (n + 1) % 2 = 1 := by
  rw [unaryNat_succ]
  omega

/-- Composite unary-separated integer: `a` ones (`2^a - 1`), followed by a `0` at bit `a`,
followed by `R` shifted to bit `a + 1`: `(2^a - 1) + 2^(a + 1) * R`. -/
def sepUnary (a R : ℕ) : ℕ := unaryNat a + 2 ^ (a + 1) * R

/-- `sepUnary 0 R = 2 * R`. -/
@[simp] theorem sepUnary_zero (R : ℕ) : sepUnary 0 R = 2 * R := by
  simp [sepUnary]

/-- `sepUnary (a + 1) R = 2 * sepUnary a R + 1`. -/
theorem sepUnary_succ (a R : ℕ) : sepUnary (a + 1) R = 2 * sepUnary a R + 1 := by
  unfold sepUnary
  rw [unaryNat_succ, pow_succ']
  ring

/-- Uniform stride for compiling each `MinskyInstr 2` into `BinaryTM` states (`6` states each). -/
def cm2TMStride : ℕ := 6

/-- Entry state in `compile2CMToTM M` for `Minsky2CM` PC `pc`. -/
def cm2TMAddr (M : Minsky2CM) (pc : ℕ) : ℕ :=
  if pc < M.prog.length then pc * cm2TMStride else M.prog.length * cm2TMStride

/-- Compile a single `MinskyInstr 2` at `BinaryTM` state base `b` into `6` transition rows.
At entry, the tape holds `(unaryNat c0, false, unaryNat c1)` (head on the middle `0` separator). -/
def compileInstr2ToTM (M : Minsky2CM) (b : ℕ) : MinskyInstr 2 → List (BTMAction × BTMAction)
  | .halt => List.replicate cm2TMStride (.halt, .halt)
  | .inc r next =>
    let tgt := cm2TMAddr M next
    if r.val = 0 then
      -- inc 0: scan left to 0, write 1, move R, scan right to middle 0, L then R -> tgt
      [ (.step false .left (b + 1), .halt),
        (.step true .right (b + 2), .step true .left (b + 1)),
        (.step false .left (b + 3), .step true .right (b + 2)),
        (.step false .right tgt, .step true .right tgt),
        (.halt, .halt),
        (.halt, .halt) ]
    else
      -- inc 1: exact mirror image (left <-> right)
      [ (.step false .right (b + 1), .halt),
        (.step true .left (b + 2), .step true .right (b + 1)),
        (.step false .right (b + 3), .step true .left (b + 2)),
        (.step false .left tgt, .step true .left tgt),
        (.halt, .halt),
        (.halt, .halt) ]
  | .decJump r nz ns =>
    let tZ := cm2TMAddr M nz
    let tS := cm2TMAddr M ns
    if r.val = 0 then
      -- dec0: L; if 0 -> R to tZ; if 1 -> scan L to 0, R, erase 1->0 & R, scan R to 0, L, R -> tS
      [ (.step false .left (b + 1), .halt),
        (.step false .right tZ, .step true .left (b + 2)),
        (.step false .right (b + 3), .step true .left (b + 2)),
        (.halt, .step false .right (b + 4)),
        (.step false .left (b + 5), .step true .right (b + 4)),
        (.step false .right tS, .step true .right tS) ]
    else
      -- dec1: exact mirror image (left <-> right)
      [ (.step false .right (b + 1), .halt),
        (.step false .left tZ, .step true .right (b + 2)),
        (.step false .left (b + 3), .step true .right (b + 2)),
        (.halt, .step false .left (b + 4)),
        (.step false .right (b + 5), .step true .left (b + 4)),
        (.step false .left tS, .step true .left tS) ]

/-- Every compiled `MinskyInstr 2` block has exact length `cm2TMStride = 6`. -/
@[simp] theorem compileInstr2ToTM_length (M : Minsky2CM) (b : ℕ) (ins : MinskyInstr 2) :
    (compileInstr2ToTM M b ins).length = cm2TMStride := by
  cases ins with
  | halt => simp [compileInstr2ToTM]
  | inc r _ => fin_cases r <;> rfl
  | decJump r _ _ => fin_cases r <;> rfl

/-- Constructive compiler from `Minsky2CM` to `BinaryTM`. -/
def compile2CMToTM (M : Minsky2CM) : BinaryTM :=
  ⟨((List.range M.prog.length).map fun i =>
      compileInstr2ToTM M (i * cm2TMStride) (M.prog.getD i .halt)).flatten⟩

/-- Total state count of `compile2CMToTM M` is `M.prog.length * cm2TMStride`. -/
theorem compile2CMToTM_length (M : Minsky2CM) :
    (compile2CMToTM M).trans.length = M.prog.length * cm2TMStride := by
  unfold compile2CMToTM
  rw [List.length_flatten, List.map_map]
  have hmap : (List.map (List.length ∘ fun i =>
      compileInstr2ToTM M (i * cm2TMStride) (M.prog.getD i .halt))
      (List.range M.prog.length)) =
      List.replicate M.prog.length cm2TMStride := by
    apply List.ext_getElem
    · simp
    · intro i hi1 hi2
      simp only [List.getElem_map, Function.comp_def,
        compileInstr2ToTM_length, List.getElem_replicate]
  rw [hmap, List.sum_replicate, smul_eq_mul]

/-- Containment predicate for `BinaryTM` transition blocks. -/
def BTMBlockContains (T : BinaryTM) (base : ℕ) (blk : List (BTMAction × BTMAction)) : Prop :=
  ∀ j (hj : j < blk.length), T.trans[base + j]? = some blk[j]

/-- Every instruction `M.prog[i]` compiles to a block contained in `compile2CMToTM M` at
`cm2TMAddr M i`. -/
theorem compile2CMToTM_blockContains (M : Minsky2CM) {i : ℕ} (hi : i < M.prog.length) :
    BTMBlockContains (compile2CMToTM M) (cm2TMAddr M i)
      (compileInstr2ToTM M (cm2TMAddr M i) M.prog[i]) := by
  have haddr : cm2TMAddr M i = i * cm2TMStride := by simp [cm2TMAddr, hi]
  rw [haddr]
  intro j hj
  rw [compileInstr2ToTM_length] at hj
  have hget : ∀ (n : ℕ) (f : ℕ → List (BTMAction × BTMAction)),
      (∀ k, (f k).length = cm2TMStride) →
      ∀ (i' : ℕ) (_ : i' < n) (j' : ℕ) (_ : j' < cm2TMStride),
        (((List.range n).map f).flatten)[i' * cm2TMStride + j']? = (f i')[j']? := by
    intro n f hf i' hi' j' hj'
    induction i' generalizing n f with
    | zero =>
      cases n with
      | zero => omega
      | succ n =>
        rw [List.range_succ_eq_map, List.map_cons, List.flatten_cons, Nat.zero_mul, Nat.zero_add]
        have hlt : j' < (f 0).length := by rw [hf 0]; exact hj'
        exact List.getElem?_append_left hlt
    | succ i' ih =>
      cases n with
      | zero => omega
      | succ n =>
        rw [List.range_succ_eq_map, List.map_cons, List.map_map, List.flatten_cons]
        have hlen0 : (f 0).length = cm2TMStride := hf 0
        have hge : (f 0).length ≤ (i' + 1) * cm2TMStride + j' := by
          rw [hlen0, Nat.succ_mul]; omega
        rw [List.getElem?_append_right hge]
        have hsub : (i' + 1) * cm2TMStride + j' - (f 0).length = i' * cm2TMStride + j' := by
          rw [hlen0, Nat.succ_mul]; omega
        rw [hsub]
        exact ih n (fun k => f (k + 1)) (fun k => hf (k + 1)) (by omega)
  have h := hget M.prog.length (fun k => compileInstr2ToTM M (k * cm2TMStride) (M.prog.getD k .halt))
    (fun k => compileInstr2ToTM_length M _ _) i hi j hj
  have hgetD : M.prog.getD i .halt = M.prog[i] := by simp [List.getD, List.getElem?_eq_getElem hi]
  rw [hgetD] at h
  rw [compile2CMToTM, h, List.getElem?_eq_getElem (by rw [compileInstr2ToTM_length]; exact hj)]

/-- Encode a `Minsky2Config` into a `BinaryTM` configuration using unary tape blocks:
`(pc, c0, c1)` maps to `(cm2TMAddr M pc, unaryNat c0, false, unaryNat c1)`. -/
def encode2CMToTMCfg (M : Minsky2CM) (c : Minsky2Config) : BTMConfig :=
  ⟨cm2TMAddr M c.pc, unaryNat (c.regs 0), false, unaryNat (c.regs 1)⟩

/-- Helper: scan left across `a + 1` ones (`a` on left plus `head = true`) keeping `R`
separated on the right. -/
private theorem btm_scanL_ones {T : BinaryTM} {s : ℕ} {act0 : BTMAction}
    (hs : T.trans[s]? = some (act0, .step true .left s)) (a b R : ℕ) :
    btmStepN T (a + 1) ⟨s, unaryNat a, true, sepUnary b R⟩ =
      some ⟨s, 0, false, sepUnary (b + a + 1) R⟩ := by
  induction a generalizing b with
  | zero =>
    have hstep : btmStep T ⟨s, 0, true, sepUnary b R⟩ =
        some ⟨s, 0, false, sepUnary (b + 1) R⟩ := by
      unfold btmStep; rw [hs]; dsimp only
      rw [sepUnary_succ]; rfl
    simpa [btmStepN] using hstep
  | succ a ih =>
    have hstep : btmStep T ⟨s, unaryNat (a + 1), true, sepUnary b R⟩ =
        some ⟨s, unaryNat a, true, sepUnary (b + 1) R⟩ := by
      unfold btmStep; rw [hs]; dsimp only
      have ⟨hdiv, hmod⟩ := unaryNat_succ_div_mod a
      rw [hdiv, hmod, sepUnary_succ]
      rfl
    have hcomb := detStepN_trans (f := btmStep T) (by rwa [detStepN_one]) (ih (b + 1))
    rw [show 1 + (a + 1) = a + 1 + 1 by omega, show b + 1 + a + 1 = b + (a + 1) + 1 by omega] at hcomb
    exact hcomb

/-- Helper: scan right across `b` ones (`sepUnary b R` on the right) until hitting the `0`
separator between `a + b` ones on the left and `R` on the right. -/
private theorem btm_scanR_ones {T : BinaryTM} {s : ℕ} {act0 : BTMAction}
    (hs : T.trans[s]? = some (act0, .step true .right s)) (b a R : ℕ) :
    btmStepN T b ⟨s, unaryNat a, (sepUnary b R % 2 == 1), sepUnary b R / 2⟩ =
      some ⟨s, unaryNat (a + b), false, R⟩ := by
  induction b generalizing a with
  | zero =>
    simp [btmStepN, sepUnary_zero]
  | succ b ih =>
    have hmod : (sepUnary (b + 1) R % 2 == 1) = true := by
      rw [sepUnary_succ]; simp
    have hdiv : sepUnary (b + 1) R / 2 = sepUnary b R := by
      rw [sepUnary_succ]; omega
    have hstep : btmStep T ⟨s, unaryNat a, (sepUnary (b + 1) R % 2 == 1), sepUnary (b + 1) R / 2⟩ =
        some ⟨s, unaryNat (a + 1), (sepUnary b R % 2 == 1), sepUnary b R / 2⟩ := by
      unfold btmStep; rw [hs, hmod, hdiv]; dsimp only
      rw [unaryNat_succ]
      rfl
    have hcomb := detStepN_trans (f := btmStep T) (by rwa [detStepN_one]) (ih (a + 1))
    rw [show 1 + b = b + 1 by omega, show a + 1 + b = a + (b + 1) by omega] at hcomb
    exact hcomb

/-- Mirror helper: scan right across `a + 1` ones (`a` on right plus `head = true`) keeping `L`
separated on the left. -/
private theorem btm_scanR_ones_mirror {T : BinaryTM} {s : ℕ} {act0 : BTMAction}
    (hs : T.trans[s]? = some (act0, .step true .right s)) (a b L : ℕ) :
    btmStepN T (a + 1) ⟨s, sepUnary b L, true, unaryNat a⟩ =
      some ⟨s, sepUnary (b + a + 1) L, false, 0⟩ := by
  induction a generalizing b with
  | zero =>
    have hstep : btmStep T ⟨s, sepUnary b L, true, 0⟩ =
        some ⟨s, sepUnary (b + 1) L, false, 0⟩ := by
      unfold btmStep; rw [hs]; dsimp only
      rw [sepUnary_succ]; rfl
    simpa [btmStepN] using hstep
  | succ a ih =>
    have hstep : btmStep T ⟨s, sepUnary b L, true, unaryNat (a + 1)⟩ =
        some ⟨s, sepUnary (b + 1) L, true, unaryNat a⟩ := by
      unfold btmStep; rw [hs]; dsimp only
      have ⟨hdiv, hmod⟩ := unaryNat_succ_div_mod a
      rw [hdiv, hmod, sepUnary_succ]
      rfl
    have hcomb := detStepN_trans (f := btmStep T) (by rwa [detStepN_one]) (ih (b + 1))
    rw [show 1 + (a + 1) = a + 1 + 1 by omega, show b + 1 + a + 1 = b + (a + 1) + 1 by omega] at hcomb
    exact hcomb

/-- Mirror helper: scan left across `b` ones (`sepUnary b L` on the left) until hitting the `0`
separator between `L` on the left and `a + b` ones on the right. -/
private theorem btm_scanL_ones_mirror {T : BinaryTM} {s : ℕ} {act0 : BTMAction}
    (hs : T.trans[s]? = some (act0, .step true .left s)) (b a L : ℕ) :
    btmStepN T b ⟨s, sepUnary b L / 2, (sepUnary b L % 2 == 1), unaryNat a⟩ =
      some ⟨s, L, false, unaryNat (a + b)⟩ := by
  induction b generalizing a with
  | zero =>
    simp [btmStepN, sepUnary_zero]
  | succ b ih =>
    have hmod : (sepUnary (b + 1) L % 2 == 1) = true := by
      rw [sepUnary_succ]; simp
    have hdiv : sepUnary (b + 1) L / 2 = sepUnary b L := by
      rw [sepUnary_succ]; omega
    have hstep : btmStep T ⟨s, sepUnary (b + 1) L / 2, (sepUnary (b + 1) L % 2 == 1), unaryNat a⟩ =
        some ⟨s, sepUnary b L / 2, (sepUnary b L % 2 == 1), unaryNat (a + 1)⟩ := by
      unfold btmStep; rw [hs, hmod, hdiv]; dsimp only
      rw [unaryNat_succ]
      rfl
    have hcomb := detStepN_trans (f := btmStep T) (by rwa [detStepN_one]) (ih (a + 1))
    rw [show 1 + b = b + 1 by omega, show a + 1 + b = a + (b + 1) by omega] at hcomb
    exact hcomb

/-- Helper: two-step no-op bounce left then right on the middle `0` separator jumping to `tgt`. -/
private theorem btm_bounceLR {T : BinaryTM} {s1 s2 tgt : ℕ} {act1 : BTMAction}
    (h1 : T.trans[s1]? = some (.step false .left s2, act1))
    (h2 : T.trans[s2]? = some (.step false .right tgt, .step true .right tgt)) (a R : ℕ) :
    btmStepN T 2 ⟨s1, unaryNat a, false, R⟩ = some ⟨tgt, unaryNat a, false, R⟩ := by
  cases a with
  | zero =>
    have p1 : btmStep T ⟨s1, 0, false, R⟩ = some ⟨s2, 0, false, 2 * R⟩ := by
      unfold btmStep; rw [h1]; simp
    have p2 : btmStep T ⟨s2, 0, false, 2 * R⟩ = some ⟨tgt, 0, false, R⟩ := by
      unfold btmStep; rw [h2]; dsimp only
      simp [Nat.mul_div_right _ (by omega : 0 < 2)]
    simp [btmStepN, detStepN, p1, p2]
  | succ a =>
    have ⟨hdiv, hmod⟩ := unaryNat_succ_div_mod a
    have p1 : btmStep T ⟨s1, unaryNat (a + 1), false, R⟩ =
        some ⟨s2, unaryNat a, true, 2 * R⟩ := by
      unfold btmStep; rw [h1]; dsimp only; rw [hdiv, hmod]; rfl
    have p2 : btmStep T ⟨s2, unaryNat a, true, 2 * R⟩ =
        some ⟨tgt, unaryNat (a + 1), false, R⟩ := by
      unfold btmStep; rw [h2]; dsimp only
      rw [unaryNat_succ]
      simp [Nat.mul_div_right _ (by omega : 0 < 2)]
    simp [btmStepN, detStepN, p1, p2]

/-- Mirror helper: two-step no-op bounce right then left on the middle `0` separator jumping to
`tgt`. -/
private theorem btm_bounceRL {T : BinaryTM} {s1 s2 tgt : ℕ} {act1 : BTMAction}
    (h1 : T.trans[s1]? = some (.step false .right s2, act1))
    (h2 : T.trans[s2]? = some (.step false .left tgt, .step true .left tgt)) (L a : ℕ) :
    btmStepN T 2 ⟨s1, L, false, unaryNat a⟩ = some ⟨tgt, L, false, unaryNat a⟩ := by
  cases a with
  | zero =>
    have p1 : btmStep T ⟨s1, L, false, 0⟩ = some ⟨s2, 2 * L, false, 0⟩ := by
      unfold btmStep; rw [h1]; simp
    have p2 : btmStep T ⟨s2, 2 * L, false, 0⟩ = some ⟨tgt, L, false, 0⟩ := by
      unfold btmStep; rw [h2]; dsimp only
      simp [Nat.mul_div_right _ (by omega : 0 < 2)]
    simp [btmStepN, detStepN, p1, p2]
  | succ a =>
    have ⟨hdiv, hmod⟩ := unaryNat_succ_div_mod a
    have p1 : btmStep T ⟨s1, L, false, unaryNat (a + 1)⟩ =
        some ⟨s2, 2 * L, true, unaryNat a⟩ := by
      unfold btmStep; rw [h1]; dsimp only; rw [hdiv, hmod]; rfl
    have p2 : btmStep T ⟨s2, 2 * L, true, unaryNat a⟩ =
        some ⟨tgt, L, false, unaryNat (a + 1)⟩ := by
      unfold btmStep; rw [h2]; dsimp only
      rw [unaryNat_succ]
      simp [Nat.mul_div_right _ (by omega : 0 < 2)]
    simp [btmStepN, detStepN, p1, p2]

/-- Halted `Minsky2CM` configurations map to immediately halted `BinaryTM` configurations. -/
theorem compile2CMToTM_step_none (M : Minsky2CM) (c : Minsky2Config)
    (hnone : minskyStep M c = none) :
    btmStep (compile2CMToTM M) (encode2CMToTMCfg M c) = none := by
  unfold minskyStep at hnone
  cases hpc : M.prog[c.pc]? with
  | none =>
    have hge : M.prog.length ≤ c.pc := List.getElem?_eq_none_iff.mp hpc
    have haddr : cm2TMAddr M c.pc = (compile2CMToTM M).trans.length := by
      simp [cm2TMAddr, Nat.not_lt.mpr hge, compile2CMToTM_length]
    unfold btmStep encode2CMToTMCfg
    dsimp only
    rw [haddr, List.getElem?_eq_none le_rfl]
  | some ins =>
    rw [hpc] at hnone
    cases ins with
    | inc r next => cases hnone
    | decJump r nz ns => dsimp only at hnone; split_ifs at hnone
    | halt =>
      have hi : c.pc < M.prog.length := by
        by_contra hge
        rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hpc; cases hpc
      have hblk := compile2CMToTM_blockContains M hi
      have hins : M.prog[c.pc] = .halt := Option.some.inj (by rwa [List.getElem?_eq_getElem hi] at hpc)
      rw [hins] at hblk
      have h0 : (compile2CMToTM M).trans[cm2TMAddr M c.pc]? = some (.halt, .halt) := by
        simpa [compileInstr2ToTM, cm2TMStride] using hblk 0 (by simp [compileInstr2ToTM, cm2TMStride])
      unfold btmStep encode2CMToTMCfg
      dsimp only
      rw [h0]
      rfl

/-- Active `Minsky2CM` transitions simulate in a positive finite number of `BinaryTM` steps. -/
theorem compile2CMToTM_step_some (M : Minsky2CM) {c c' : Minsky2Config}
    (hsome : minskyStep M c = some c') :
    ∃ t > 0, btmStepN (compile2CMToTM M) t (encode2CMToTMCfg M c) =
      some (encode2CMToTMCfg M c') := by
  have hc : c = mkCfg2 c.pc (c.regs 0) (c.regs 1) := minsky2Config_eq_mkCfg2 c
  rw [hc] at hsome ⊢
  generalize c.pc = pc at hsome ⊢
  generalize c.regs 0 = c0 at hsome ⊢
  generalize c.regs 1 = c1 at hsome ⊢
  cases hpc : M.prog[pc]? with
  | none =>
    unfold minskyStep at hsome; simp only [mkCfg2] at hsome; rw [hpc] at hsome; cases hsome
  | some ins =>
    have hi : pc < M.prog.length := by
      by_contra hge
      rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hpc; cases hpc
    have hins : M.prog[pc] = ins := Option.some.inj (by rwa [List.getElem?_eq_getElem hi] at hpc)
    have hblk := compile2CMToTM_blockContains M hi
    rw [hins] at hblk
    set b := cm2TMAddr M pc
    set T := compile2CMToTM M
    cases ins with
    | halt =>
      unfold minskyStep at hsome; simp only [mkCfg2] at hsome; rw [hpc] at hsome; cases hsome
    | inc r next =>
      fin_cases r
      · have hc' : c' = mkCfg2 next (c0 + 1) c1 := by
          have hs := minskyStep_inc0 (M := M) (pc := pc) (next := next) (c0 := c0) (c1 := c1) hpc
          exact Option.some.inj (hsome.symm.trans hs)
        subst hc'
        have g0 : T.trans[b]? = some (.step false .left (b + 1), .halt) := by
          simpa [compileInstr2ToTM] using hblk 0 (by simp [compileInstr2ToTM])
        have g1 : T.trans[b + 1]? = some (.step true .right (b + 2), .step true .left (b + 1)) := by
          simpa [compileInstr2ToTM] using hblk 1 (by simp [compileInstr2ToTM])
        have g2 : T.trans[b + 2]? = some (.step false .left (b + 3), .step true .right (b + 2)) := by
          simpa [compileInstr2ToTM] using hblk 2 (by simp [compileInstr2ToTM])
        have g3 : T.trans[b + 3]? =
            some (.step false .right (cm2TMAddr M next), .step true .right (cm2TMAddr M next)) := by
          simpa [compileInstr2ToTM] using hblk 3 (by simp [compileInstr2ToTM])
        cases c0 with
        | zero =>
          have p1 : btmStep T ⟨b, 0, false, unaryNat c1⟩ =
              some ⟨b + 1, 0, false, sepUnary 0 (unaryNat c1)⟩ := by
            unfold btmStep; rw [g0]; simp [sepUnary_zero]
          have p2 : btmStep T ⟨b + 1, 0, false, sepUnary 0 (unaryNat c1)⟩ =
              some ⟨b + 2, unaryNat 1, false, unaryNat c1⟩ := by
            unfold btmStep; rw [g1]; dsimp only
            simp [sepUnary_zero, unaryNat, Nat.mul_div_right _ (by omega : 0 < 2)]
          have p3 := btm_bounceLR g2 g3 1 (unaryNat c1)
          have p12 := detStepN_trans (f := btmStep T)
            (by rw [detStepN_one]; exact p1) (by rw [detStepN_one]; exact p2)
          exact ⟨4, by omega, by
            simpa [btmStepN, encode2CMToTMCfg, mkCfg2, T, b] using
              detStepN_trans (f := btmStep T) p12 p3⟩
        | succ k =>
          have ⟨hdiv, hmod⟩ := unaryNat_succ_div_mod k
          have p1 : btmStep T ⟨b, unaryNat (k + 1), false, unaryNat c1⟩ =
              some ⟨b + 1, unaryNat k, true, sepUnary 0 (unaryNat c1)⟩ := by
            unfold btmStep; rw [g0]; dsimp only; rw [hdiv, hmod, sepUnary_zero]; rfl
          have p2 := btm_scanL_ones g1 k 0 (unaryNat c1)
          rw [Nat.zero_add] at p2
          have p3 : btmStep T ⟨b + 1, 0, false, sepUnary (k + 1) (unaryNat c1)⟩ =
              some ⟨b + 2, unaryNat 1, (sepUnary (k + 1) (unaryNat c1) % 2 == 1),
                sepUnary (k + 1) (unaryNat c1) / 2⟩ := by
            unfold btmStep; rw [g1]; rfl
          have p4 := btm_scanR_ones g2 (k + 1) 1 (unaryNat c1)
          have p5 := btm_bounceLR g2 g3 (1 + (k + 1)) (unaryNat c1)
          have h12 := detStepN_trans (f := btmStep T) (by rw [detStepN_one]; exact p1) p2
          have h123 := detStepN_trans (f := btmStep T) h12 (by rw [detStepN_one]; exact p3)
          have h1234 := detStepN_trans (f := btmStep T) h123 p4
          have h12345 := detStepN_trans (f := btmStep T) h1234 p5
          refine ⟨1 + (k + 1) + 1 + (k + 1) + 2, by omega, ?_⟩
          have hadd : 1 + (k + 1) = k + 1 + 1 := by omega
          simpa [btmStepN, encode2CMToTMCfg, mkCfg2, T, b, hadd] using h12345
      · have hc' : c' = mkCfg2 next c0 (c1 + 1) := by
          have hs := minskyStep_inc1 (M := M) (pc := pc) (next := next) (c0 := c0) (c1 := c1) hpc
          exact Option.some.inj (hsome.symm.trans hs)
        subst hc'
        have g0 : T.trans[b]? = some (.step false .right (b + 1), .halt) := by
          simpa [compileInstr2ToTM] using hblk 0 (by simp [compileInstr2ToTM])
        have g1 : T.trans[b + 1]? = some (.step true .left (b + 2), .step true .right (b + 1)) := by
          simpa [compileInstr2ToTM] using hblk 1 (by simp [compileInstr2ToTM])
        have g2 : T.trans[b + 2]? = some (.step false .right (b + 3), .step true .left (b + 2)) := by
          simpa [compileInstr2ToTM] using hblk 2 (by simp [compileInstr2ToTM])
        have g3 : T.trans[b + 3]? =
            some (.step false .left (cm2TMAddr M next), .step true .left (cm2TMAddr M next)) := by
          simpa [compileInstr2ToTM] using hblk 3 (by simp [compileInstr2ToTM])
        cases c1 with
        | zero =>
          have p1 : btmStep T ⟨b, unaryNat c0, false, 0⟩ =
              some ⟨b + 1, sepUnary 0 (unaryNat c0), false, 0⟩ := by
            unfold btmStep; rw [g0]; simp [sepUnary_zero]
          have p2 : btmStep T ⟨b + 1, sepUnary 0 (unaryNat c0), false, 0⟩ =
              some ⟨b + 2, unaryNat c0, false, unaryNat 1⟩ := by
            unfold btmStep; rw [g1]; dsimp only
            simp [sepUnary_zero, unaryNat, Nat.mul_div_right _ (by omega : 0 < 2)]
          have p3 := btm_bounceRL g2 g3 (unaryNat c0) 1
          have p12 := detStepN_trans (f := btmStep T)
            (by rw [detStepN_one]; exact p1) (by rw [detStepN_one]; exact p2)
          exact ⟨4, by omega, by
            simpa [btmStepN, encode2CMToTMCfg, mkCfg2, T, b] using
              detStepN_trans (f := btmStep T) p12 p3⟩
        | succ k =>
          have ⟨hdiv, hmod⟩ := unaryNat_succ_div_mod k
          have p1 : btmStep T ⟨b, unaryNat c0, false, unaryNat (k + 1)⟩ =
              some ⟨b + 1, sepUnary 0 (unaryNat c0), true, unaryNat k⟩ := by
            unfold btmStep; rw [g0]; dsimp only; rw [hdiv, hmod, sepUnary_zero]; rfl
          have p2 := btm_scanR_ones_mirror g1 k 0 (unaryNat c0)
          rw [Nat.zero_add] at p2
          have p3 : btmStep T ⟨b + 1, sepUnary (k + 1) (unaryNat c0), false, 0⟩ =
              some ⟨b + 2, sepUnary (k + 1) (unaryNat c0) / 2,
                (sepUnary (k + 1) (unaryNat c0) % 2 == 1), unaryNat 1⟩ := by
            unfold btmStep; rw [g1]; rfl
          have p4 := btm_scanL_ones_mirror g2 (k + 1) 1 (unaryNat c0)
          have p5 := btm_bounceRL g2 g3 (unaryNat c0) (1 + (k + 1))
          have h12 := detStepN_trans (f := btmStep T) (by rw [detStepN_one]; exact p1) p2
          have h123 := detStepN_trans (f := btmStep T) h12 (by rw [detStepN_one]; exact p3)
          have h1234 := detStepN_trans (f := btmStep T) h123 p4
          have h12345 := detStepN_trans (f := btmStep T) h1234 p5
          refine ⟨1 + (k + 1) + 1 + (k + 1) + 2, by omega, ?_⟩
          have hadd : 1 + (k + 1) = k + 1 + 1 := by omega
          simpa [btmStepN, encode2CMToTMCfg, mkCfg2, T, b, hadd] using h12345
    | decJump r nz ns =>
      fin_cases r
      · have g0 : T.trans[b]? = some (.step false .left (b + 1), .halt) := by
          simpa [compileInstr2ToTM] using hblk 0 (by simp [compileInstr2ToTM])
        have g1 : T.trans[b + 1]? =
            some (.step false .right (cm2TMAddr M nz), .step true .left (b + 2)) := by
          simpa [compileInstr2ToTM] using hblk 1 (by simp [compileInstr2ToTM])
        have g2 : T.trans[b + 2]? = some (.step false .right (b + 3), .step true .left (b + 2)) := by
          simpa [compileInstr2ToTM] using hblk 2 (by simp [compileInstr2ToTM])
        have g3 : T.trans[b + 3]? = some (.halt, .step false .right (b + 4)) := by
          simpa [compileInstr2ToTM] using hblk 3 (by simp [compileInstr2ToTM])
        have g4 : T.trans[b + 4]? = some (.step false .left (b + 5), .step true .right (b + 4)) := by
          simpa [compileInstr2ToTM] using hblk 4 (by simp [compileInstr2ToTM])
        have g5 : T.trans[b + 5]? =
            some (.step false .right (cm2TMAddr M ns), .step true .right (cm2TMAddr M ns)) := by
          simpa [compileInstr2ToTM] using hblk 5 (by simp [compileInstr2ToTM])
        cases c0 with
        | zero =>
          have hc' : c' = mkCfg2 nz 0 c1 := by
            have hs := minskyStep_dec0_zero (M := M) (pc := pc) (nz := nz) (ns := ns) (c1 := c1) hpc
            exact Option.some.inj (hsome.symm.trans hs)
          subst hc'
          have p1 : btmStep T ⟨b, 0, false, unaryNat c1⟩ = some ⟨b + 1, 0, false, 2 * unaryNat c1⟩ := by
            unfold btmStep; rw [g0]; simp
          have p2 : btmStep T ⟨b + 1, 0, false, 2 * unaryNat c1⟩ =
              some ⟨cm2TMAddr M nz, 0, false, unaryNat c1⟩ := by
            unfold btmStep; rw [g1]; dsimp only
            simp [Nat.mul_div_right _ (by omega : 0 < 2)]
          exact ⟨2, by omega, by
            simpa [btmStepN, encode2CMToTMCfg, mkCfg2, T, b] using
              detStepN_trans (f := btmStep T)
                (by rw [detStepN_one]; exact p1) (by rw [detStepN_one]; exact p2)⟩
        | succ k =>
          have hc' : c' = mkCfg2 ns k c1 := by
            have hs := minskyStep_dec0_succ (M := M) (pc := pc) (nz := nz) (ns := ns)
              (c0 := k) (c1 := c1) hpc
            exact Option.some.inj (hsome.symm.trans hs)
          subst hc'
          have ⟨hdiv, hmod⟩ := unaryNat_succ_div_mod k
          have p1 : btmStep T ⟨b, unaryNat (k + 1), false, unaryNat c1⟩ =
              some ⟨b + 1, unaryNat k, true, sepUnary 0 (unaryNat c1)⟩ := by
            unfold btmStep; rw [g0]; dsimp only; rw [hdiv, hmod, sepUnary_zero]; rfl
          have h_to_left : ∃ tL > 0, btmStepN T tL ⟨b + 1, unaryNat k, true, sepUnary 0 (unaryNat c1)⟩ =
              some ⟨b + 2, 0, false, sepUnary (k + 1) (unaryNat c1)⟩ := by
            cases k with
            | zero =>
              refine ⟨1, by omega, ?_⟩
              unfold btmStepN detStepN btmStep; rw [g1]; dsimp only
              rw [sepUnary_succ]; rfl
            | succ m =>
              have ⟨hdivm, hmodm⟩ := unaryNat_succ_div_mod m
              have q1 : btmStep T ⟨b + 1, unaryNat (m + 1), true, sepUnary 0 (unaryNat c1)⟩ =
                  some ⟨b + 2, unaryNat m, true, sepUnary 1 (unaryNat c1)⟩ := by
                unfold btmStep; rw [g1]; dsimp only; rw [hdivm, hmodm, sepUnary_succ]; rfl
              have q2 := btm_scanL_ones g2 m 1 (unaryNat c1)
              refine ⟨1 + (m + 1), by omega, ?_⟩
              have hcomb := detStepN_trans (f := btmStep T) (by rw [detStepN_one]; exact q1) q2
              rwa [show 1 + m + 1 = m + 1 + 1 by omega] at hcomb
          obtain ⟨tL, htL, hL⟩ := h_to_left
          have p4 : btmStep T ⟨b + 2, 0, false, sepUnary (k + 1) (unaryNat c1)⟩ =
              some ⟨b + 3, 0, true, sepUnary k (unaryNat c1)⟩ := by
            unfold btmStep; rw [g2]; dsimp only
            rw [sepUnary_succ]; simp [Nat.mul_add_div]
          have p5 : btmStep T ⟨b + 3, 0, true, sepUnary k (unaryNat c1)⟩ =
              some ⟨b + 4, unaryNat 0, (sepUnary k (unaryNat c1) % 2 == 1),
                sepUnary k (unaryNat c1) / 2⟩ := by
            unfold btmStep; rw [g3]; rfl
          have p6 := btm_scanR_ones g4 k 0 (unaryNat c1)
          rw [Nat.zero_add] at p6
          have p7 := btm_bounceLR g4 g5 k (unaryNat c1)
          have h12 := detStepN_trans (f := btmStep T) (by rw [detStepN_one]; exact p1) hL
          have h123 := detStepN_trans (f := btmStep T) h12 (by rw [detStepN_one]; exact p4)
          have h1234 := detStepN_trans (f := btmStep T) h123 (by rw [detStepN_one]; exact p5)
          have h12345 := detStepN_trans (f := btmStep T) h1234 p6
          have h123456 := detStepN_trans (f := btmStep T) h12345 p7
          exact ⟨1 + tL + 1 + 1 + k + 2, by omega,
            by simpa [btmStepN, encode2CMToTMCfg, mkCfg2, T, b] using h123456⟩
      · have g0 : T.trans[b]? = some (.step false .right (b + 1), .halt) := by
          simpa [compileInstr2ToTM] using hblk 0 (by simp [compileInstr2ToTM])
        have g1 : T.trans[b + 1]? =
            some (.step false .left (cm2TMAddr M nz), .step true .right (b + 2)) := by
          simpa [compileInstr2ToTM] using hblk 1 (by simp [compileInstr2ToTM])
        have g2 : T.trans[b + 2]? = some (.step false .left (b + 3), .step true .right (b + 2)) := by
          simpa [compileInstr2ToTM] using hblk 2 (by simp [compileInstr2ToTM])
        have g3 : T.trans[b + 3]? = some (.halt, .step false .left (b + 4)) := by
          simpa [compileInstr2ToTM] using hblk 3 (by simp [compileInstr2ToTM])
        have g4 : T.trans[b + 4]? = some (.step false .right (b + 5), .step true .left (b + 4)) := by
          simpa [compileInstr2ToTM] using hblk 4 (by simp [compileInstr2ToTM])
        have g5 : T.trans[b + 5]? =
            some (.step false .left (cm2TMAddr M ns), .step true .left (cm2TMAddr M ns)) := by
          simpa [compileInstr2ToTM] using hblk 5 (by simp [compileInstr2ToTM])
        cases c1 with
        | zero =>
          have hc' : c' = mkCfg2 nz c0 0 := by
            have hs := minskyStep_dec1_zero (M := M) (pc := pc) (nz := nz) (ns := ns) (c0 := c0) hpc
            exact Option.some.inj (hsome.symm.trans hs)
          subst hc'
          have p1 : btmStep T ⟨b, unaryNat c0, false, 0⟩ = some ⟨b + 1, 2 * unaryNat c0, false, 0⟩ := by
            unfold btmStep; rw [g0]; simp
          have p2 : btmStep T ⟨b + 1, 2 * unaryNat c0, false, 0⟩ =
              some ⟨cm2TMAddr M nz, unaryNat c0, false, 0⟩ := by
            unfold btmStep; rw [g1]; dsimp only
            simp [Nat.mul_div_right _ (by omega : 0 < 2)]
          exact ⟨2, by omega, by
            simpa [btmStepN, encode2CMToTMCfg, mkCfg2, T, b] using
              detStepN_trans (f := btmStep T)
                (by rw [detStepN_one]; exact p1) (by rw [detStepN_one]; exact p2)⟩
        | succ k =>
          have hc' : c' = mkCfg2 ns c0 k := by
            have hs := minskyStep_dec1_succ (M := M) (pc := pc) (nz := nz) (ns := ns)
              (c0 := c0) (c1 := k) hpc
            exact Option.some.inj (hsome.symm.trans hs)
          subst hc'
          have ⟨hdiv, hmod⟩ := unaryNat_succ_div_mod k
          have p1 : btmStep T ⟨b, unaryNat c0, false, unaryNat (k + 1)⟩ =
              some ⟨b + 1, sepUnary 0 (unaryNat c0), true, unaryNat k⟩ := by
            unfold btmStep; rw [g0]; dsimp only; rw [hdiv, hmod, sepUnary_zero]; rfl
          have h_to_right : ∃ tR > 0, btmStepN T tR ⟨b + 1, sepUnary 0 (unaryNat c0), true, unaryNat k⟩ =
              some ⟨b + 2, sepUnary (k + 1) (unaryNat c0), false, 0⟩ := by
            cases k with
            | zero =>
              refine ⟨1, by omega, ?_⟩
              unfold btmStepN detStepN btmStep; rw [g1]; dsimp only
              rw [sepUnary_succ]; rfl
            | succ m =>
              have ⟨hdivm, hmodm⟩ := unaryNat_succ_div_mod m
              have q1 : btmStep T ⟨b + 1, sepUnary 0 (unaryNat c0), true, unaryNat (m + 1)⟩ =
                  some ⟨b + 2, sepUnary 1 (unaryNat c0), true, unaryNat m⟩ := by
                unfold btmStep; rw [g1]; dsimp only; rw [hdivm, hmodm, sepUnary_succ]; rfl
              have q2 := btm_scanR_ones_mirror g2 m 1 (unaryNat c0)
              refine ⟨1 + (m + 1), by omega, ?_⟩
              have hcomb := detStepN_trans (f := btmStep T) (by rw [detStepN_one]; exact q1) q2
              rwa [show 1 + m + 1 = m + 1 + 1 by omega] at hcomb
          obtain ⟨tR, htR, hR⟩ := h_to_right
          have p4 : btmStep T ⟨b + 2, sepUnary (k + 1) (unaryNat c0), false, 0⟩ =
              some ⟨b + 3, sepUnary k (unaryNat c0), true, 0⟩ := by
            unfold btmStep; rw [g2]; dsimp only
            rw [sepUnary_succ]; simp [Nat.mul_add_div]
          have p5 : btmStep T ⟨b + 3, sepUnary k (unaryNat c0), true, 0⟩ =
              some ⟨b + 4, sepUnary k (unaryNat c0) / 2, (sepUnary k (unaryNat c0) % 2 == 1),
                unaryNat 0⟩ := by
            unfold btmStep; rw [g3]; rfl
          have p6 := btm_scanL_ones_mirror g4 k 0 (unaryNat c0)
          rw [Nat.zero_add] at p6
          have p7 := btm_bounceRL g4 g5 (unaryNat c0) k
          have h12 := detStepN_trans (f := btmStep T) (by rw [detStepN_one]; exact p1) hR
          have h123 := detStepN_trans (f := btmStep T) h12 (by rw [detStepN_one]; exact p4)
          have h1234 := detStepN_trans (f := btmStep T) h123 (by rw [detStepN_one]; exact p5)
          have h12345 := detStepN_trans (f := btmStep T) h1234 p6
          have h123456 := detStepN_trans (f := btmStep T) h12345 p7
          exact ⟨1 + tR + 1 + 1 + k + 2, by omega,
            by simpa [btmStepN, encode2CMToTMCfg, mkCfg2, T, b] using h123456⟩

/-- **Constructive `2`-Counter → `BinaryTM` Simulation Theorem:**
Every `2`-counter Minsky machine `M` compiles constructively to `compile2CMToTM M` with exact
bidirectional halting and terminal-configuration equivalence. -/
theorem two_counter_to_btm_simulation (M : Minsky2CM) (c : Minsky2Config) :
    (MinskyHaltsFrom M c ↔ BTMHaltsFrom (compile2CMToTM M) (encode2CMToTMCfg M c)) ∧
    (∀ n c_end, MinskyHaltsIn M n c c_end →
      ∃ t, BTMHaltsIn (compile2CMToTM M) t (encode2CMToTMCfg M c) (encode2CMToTMCfg M c_end)) ∧
    (∀ t b_end, BTMHaltsIn (compile2CMToTM M) t (encode2CMToTMCfg M c) b_end →
      ∃ n c_end, MinskyHaltsIn M n c c_end ∧ b_end = encode2CMToTMCfg M c_end) := by
  have hexact := det_lockstep_halts_exact (minskyStep M) (btmStep (compile2CMToTM M))
    (encode2CMToTMCfg M) (compile2CMToTM_step_none M) (fun _ _ h => compile2CMToTM_step_some M h)
  have hiff : MinskyHaltsFrom M c ↔ BTMHaltsFrom (compile2CMToTM M) (encode2CMToTMCfg M c) := by
    constructor
    · rintro ⟨n, ce, hn⟩; obtain ⟨t, ht⟩ := hexact.1 n c ce hn; exact ⟨t, _, ht⟩
    · rintro ⟨t, be, ht⟩; obtain ⟨n, ce, hn, _⟩ := hexact.2 t c be ht; exact ⟨n, ce, hn⟩
  exact ⟨hiff, fun n ce h => hexact.1 n c ce h, fun t be h => hexact.2 t c be h⟩

/-! ## Section 4: Compositional Compiler for All 8 `Nat.Partrec.Code` Constructors -/


/-- Specification for a compiled `Nat.Partrec.Code` on `k ≥ 2` registers:
register `0` is preserved as input, register `1` receives output `y`, and all scratch registers
`≥ 2` start and end at `0`. -/
def CodeSpec (k : ℕ) (hk : 2 ≤ k) (p : List (MinskyInstr k)) (f : ℕ →. ℕ) : Prop :=
  StructuredProg p ∧ 0 < p.length ∧
  ∀ regs : Fin k → ℕ, (∀ i : Fin k, i.val ≠ 0 → regs i = 0) →
    (MinskyHaltsFrom ⟨p⟩ ⟨0, regs⟩ ↔ (f (regs ⟨0, by omega⟩)).Dom) ∧
    (∀ y ∈ f (regs ⟨0, by omega⟩),
      ∃ t > 0, minskyStepN ⟨p⟩ t ⟨0, regs⟩ =
        some ⟨p.length, Function.update regs ⟨1, by omega⟩ y⟩)

/-- Bundled compiled `k`-counter machine for a `Nat.Partrec.Code`. -/
structure CompiledCode (c : Code) : Type where
  k : ℕ
  hk : 2 ≤ k
  prog : List (MinskyInstr k)
  spec : CodeSpec k hk prog c.eval

/-- Domain equivalence for `Part.map` (definitional). -/
private theorem part_map_dom {α β : Type*} (f : α → β) (o : Part α) :
    (o.map f).Dom ↔ o.Dom := Iff.rfl

/-- Disequality of `Fin K` literals from disequality of their natural indices. -/
private theorem fin_mk_ne {K a b : ℕ} {ha : a < K} {hb : b < K} (h : a ≠ b) :
    (⟨a, ha⟩ : Fin K) ≠ ⟨b, hb⟩ :=
  fun heq => h (congrArg Fin.val heq)

/-- Recursive loop helper for `Code.prec` simulation (`n` remaining iterations from index `i`). -/
private def codePrecLoop (cg : Code) (a : ℕ) : ℕ → ℕ → ℕ →. ℕ
  | _, acc, 0 => Part.some acc
  | i, acc, n + 1 => (cg.eval (Nat.pair a (Nat.pair i acc))).bind fun v => codePrecLoop cg a (i + 1) v n

/-- Lift a `CodeSpec` program into a larger register bank `Fin K` mapping `0 ↦ rIn`,
`1 ↦ rOut`, and scratch `2 + j ↦ scratchBase + j`, leaving all other registers untouched. -/
private def codeEmbed {k K : ℕ} (_hk : 2 ≤ k) (rIn rOut : Fin K) (scratchBase : ℕ)
    (hfit : scratchBase + k ≤ K) : Fin k → Fin K :=
  fun i =>
    if i.val = 0 then rIn
    else if i.val = 1 then rOut
    else ⟨scratchBase + i.val, by omega⟩

/-- Injectivity of `codeEmbed` when `rIn ≠ rOut` and both lie below `scratchBase`. -/
private theorem codeEmbed_injective {k K : ℕ} {hk : 2 ≤ k} {rIn rOut : Fin K} {scratchBase : ℕ}
    {hfit : scratchBase + k ≤ K} (hne : rIn ≠ rOut)
    (hIn : rIn.val < scratchBase) (hOut : rOut.val < scratchBase) :
    Function.Injective (codeEmbed hk rIn rOut scratchBase hfit) := by
  intro i j hij
  unfold codeEmbed at hij
  by_cases hi0 : i.val = 0 <;> by_cases hj0 : j.val = 0
  · exact Fin.ext (by omega)
  · by_cases hj1 : j.val = 1
    · simp [hi0, hj1] at hij; exact absurd hij hne
    · simp only [hi0, ↓reduceIte, hj0, hj1] at hij
      have := congrArg Fin.val hij; dsimp at this; omega
  · by_cases hi1 : i.val = 1
    · simp [hj0, hi1] at hij; exact absurd hij.symm hne
    · simp only [hi0, ↓reduceIte, hj0, hi1] at hij
      have := congrArg Fin.val hij; dsimp at this; omega
  · by_cases hi1 : i.val = 1 <;> by_cases hj1 : j.val = 1
    · exact Fin.ext (by omega)
    · simp only [hi1, hj0, hj1, ↓reduceIte] at hij
      have := congrArg Fin.val hij; dsimp at this; omega
    · simp only [hi0, hi1, hj1, ↓reduceIte] at hij
      have := congrArg Fin.val hij; dsimp at this; omega
    · simp only [hi0, hi1, hj0, hj1, ↓reduceIte] at hij
      have := congrArg Fin.val hij; dsimp at this; exact Fin.ext (by omega)

/-- Lifting a `CodeSpec` via `codeEmbed` yields exact `KPartOn` on `(rIn, rOut)`. -/
private theorem codeEmbed_spec {k K : ℕ} {hk : 2 ≤ k} {p : List (MinskyInstr k)} {f : ℕ →. ℕ}
    (hc : CodeSpec k hk p f) {rIn rOut : Fin K} {scratchBase : ℕ}
    (hfit : scratchBase + k ≤ K) (hne : rIn ≠ rOut)
    (hIn : rIn.val < scratchBase) (hOut : rOut.val < scratchBase) :
    KPartOn (liftProg (codeEmbed hk rIn rOut scratchBase hfit) p)
      (fun regs => regs rOut = 0 ∧ ∀ j : Fin K, scratchBase ≤ j.val → regs j = 0)
      (fun regs => (f (regs rIn)).map (Function.update regs rOut)) := by
  let e := codeEmbed hk rIn rOut scratchBase hfit
  have hinj := codeEmbed_injective (hk := hk) (hfit := hfit) hne hIn hOut
  have hpart : KPartOn p (fun r => ∀ i : Fin k, i.val ≠ 0 → r i = 0)
      (fun r => (f (r ⟨0, by omega⟩)).map (Function.update r ⟨1, by omega⟩)) := by
    refine ⟨hc.1, hc.2.1, fun r hr => ⟨?_, ?_⟩⟩
    · rw [part_map_dom]; exact (hc.2.2 r hr).1
    · intro r' hmem
      rw [Part.mem_map_iff] at hmem
      obtain ⟨y, hy, rfl⟩ := hmem
      exact (hc.2.2 r hr).2 y hy
  have hlift := kPartOn_lift e hinj hpart
  refine ⟨hlift.1, hlift.2.1, fun regs ⟨hOut0, hScr⟩ => ?_⟩
  have hpre : ∀ i : Fin k, i.val ≠ 0 → (regs ∘ e) i = 0 := by
    intro i hi
    simp only [Function.comp_apply, e, codeEmbed, hi, ↓reduceIte]
    split_ifs
    · exact hOut0
    · exact hScr _ (by dsimp; omega)
  have he0 : e ⟨0, by omega⟩ = rIn := by simp [e, codeEmbed]
  have he1 : e ⟨1, by omega⟩ = rOut := by simp [e, codeEmbed]
  have hspec := hlift.2.2 regs hpre
  constructor
  · simpa [he0, part_map_dom] using hspec.1
  · intro regs' hmem
    rw [Part.mem_map_iff] at hmem
    obtain ⟨y, hy, rfl⟩ := hmem
    have hmem' : (fun j => if h : ∃ i, e i = j then
        Function.update (regs ∘ e) ⟨1, by omega⟩ y h.choose else regs j) ∈
        ((f ((regs ∘ e) ⟨0, by omega⟩)).map (Function.update (regs ∘ e) ⟨1, by omega⟩)).map
          (fun r' j => if h : ∃ i, e i = j then r' h.choose else regs j) :=
      Part.mem_map _ (Part.mem_map _ (by simpa [he0] using hy))
    obtain ⟨t, ht, hrun⟩ := hspec.2 _ hmem'
    refine ⟨t, ht, ?_⟩
    rw [hrun]
    refine congrArg some (MinskyConfig.ext rfl fun j => ?_)
    by_cases hje : ∃ i, e i = j
    · simp only [hje, ↓reduceDIte]
      by_cases h1 : hje.choose = ⟨1, by omega⟩
      · have hjout : j = rOut := by rw [← hje.choose_spec, h1, he1]
        subst j; simp [h1]
      · have hjne : j ≠ rOut := fun heq => h1 (hinj (hje.choose_spec.trans (heq.trans he1.symm)))
        simp [Function.update_of_ne h1, Function.update_of_ne hjne, hje.choose_spec]
    · have hjne : j ≠ rOut := fun heq => hje ⟨⟨1, by omega⟩, he1.trans heq.symm⟩
      simp [hje, Function.update_of_ne hjne]

/-- Constructive `Code.zero` base case for `compileCodeToK`. -/
private def compileCodeZero : CompiledCode Code.zero :=
  ⟨2, le_rfl, nopProg 0, by
    have h := kSimulatesTotal_nop (k := 2) 0
    refine ⟨h.1, h.2.1, fun regs hclean => ⟨⟨fun _ => trivial, fun _ => (h.2.2 regs).1.mpr trivial⟩, ?_⟩⟩
    intro y hy
    change y ∈ Part.some 0 at hy
    rw [Part.mem_some_iff] at hy
    rcases hy with rfl
    obtain ⟨t, ht, hrun⟩ := (h.2.2 regs).2 regs (Part.mem_some _)
    refine ⟨t, ht, ?_⟩
    have hupd : Function.update regs ⟨1, by omega⟩ 0 = regs := by
      funext j; by_cases hj : j = ⟨1, by omega⟩
      · subst j; rw [Function.update_self]; exact (hclean ⟨1, by omega⟩ (by simp)).symm
      · exact Function.update_of_ne hj _ _
    rwa [hupd]⟩

/-- Constructive `Code.succ` base case for `compileCodeToK`. -/
private def compileCodeSucc : CompiledCode Code.succ :=
  ⟨3, by omega, seqProg (copyAddProg 0 1 2) (incProg 1), by
    have h := kSimulatesTotal_seq
      (kSimulatesTotal_copyAdd (k := 3) (src := 0) (dst := 1) (tmp := 2)
        (by decide) (by decide) (by decide))
      (kSimulatesTotal_inc (k := 3) 1)
    refine ⟨h.1, h.2.1, fun regs hclean => ⟨⟨fun _ => trivial, fun _ => (h.2.2 regs).1.mpr trivial⟩, ?_⟩⟩
    intro y hy
    simp only [Code.eval, PFun.coe_val, Part.mem_some_iff] at hy
    rcases hy with rfl
    obtain ⟨t, ht, hrun⟩ := (h.2.2 regs).2 _ (Part.mem_some _)
    refine ⟨t, ht, ?_⟩
    rw [hrun]
    refine congrArg some (MinskyConfig.ext rfl fun j => ?_)
    fin_cases j <;> simp [hclean 1 (by decide), hclean 2 (by decide)]⟩

/-- Constructive `Code.left` base case for `compileCodeToK`. -/
private def compileCodeLeft : CompiledCode Code.left :=
  ⟨10, by omega, seqProg unpairCoreProg (clearProg 2), by
    have h := kRunsOn_seq kRunsOn_unpairCore
      (kRunsOn_of_total (Pre := fun _ => True) (kSimulatesTotal_clear (k := 10) 2))
      (fun _ _ => trivial)
    refine ⟨h.1, h.2.1, fun regs hclean => ?_⟩
    have hrun := h.2.2 regs hclean
    refine ⟨⟨fun _ => trivial, fun _ => let ⟨t, _, ht⟩ := hrun;
      ⟨t, _, ht, by unfold minskyStep; rw [List.getElem?_eq_none le_rfl]⟩⟩, ?_⟩
    intro y hy
    simp only [Code.eval, PFun.coe_val, Part.mem_some_iff] at hy
    rcases hy with rfl
    obtain ⟨t, ht, hstep⟩ := hrun
    refine ⟨t, ht, ?_⟩
    rw [hstep]
    refine congrArg some (MinskyConfig.ext rfl fun j => ?_)
    fin_cases j <;> simp [hclean 2 (by decide)]⟩

/-- Constructive `Code.right` base case for `compileCodeToK`. -/
private def compileCodeRight : CompiledCode Code.right :=
  ⟨10, by omega, seqProg unpairCoreProg (seqProg (clearProg 1) (moveAddProg 2 1)), by
    have h := kRunsOn_seq kRunsOn_unpairCore
      (kRunsOn_of_total (Pre := fun _ => True)
        (kSimulatesTotal_seq (kSimulatesTotal_clear (k := 10) 1)
          (kSimulatesTotal_moveAdd (k := 10) (src := 2) (dst := 1) (by decide))))
      (fun _ _ => trivial)
    refine ⟨h.1, h.2.1, fun regs hclean => ?_⟩
    have hrun := h.2.2 regs hclean
    refine ⟨⟨fun _ => trivial, fun _ => let ⟨t, _, ht⟩ := hrun;
      ⟨t, _, ht, by unfold minskyStep; rw [List.getElem?_eq_none le_rfl]⟩⟩, ?_⟩
    intro y hy
    simp only [Code.eval, PFun.coe_val, Part.mem_some_iff] at hy
    rcases hy with rfl
    obtain ⟨t, ht, hstep⟩ := hrun
    refine ⟨t, ht, ?_⟩
    rw [hstep]
    refine congrArg some (MinskyConfig.ext rfl fun j => ?_)
    fin_cases j <;> simp [hclean 2 (by decide)]⟩
/-- Constructive `Code.pair` combinator for `compileCodeToK`. -/
private def compileCodePair {cf cg : Code} (F : CompiledCode cf) (G : CompiledCode cg) :
    CompiledCode (Code.pair cf cg) :=
  let K := 8 + max F.k G.k
  let rIn : Fin K := ⟨0, by omega⟩
  let rOut : Fin K := ⟨1, by omega⟩
  let rF : Fin K := ⟨2, by omega⟩
  let rG : Fin K := ⟨3, by omega⟩
  let rFl : Fin K := ⟨4, by omega⟩
  let t1 : Fin K := ⟨5, by omega⟩
  let t2 : Fin K := ⟨6, by omega⟩
  let t3 : Fin K := ⟨7, by omega⟩
  let pF := liftProg (codeEmbed F.hk rIn rF 8 (by omega)) F.prog
  let pG := liftProg (codeEmbed G.hk rIn rG 8 (by omega)) G.prog
  let pPair := pairProg rF rG rOut rFl t1 t2 t3
  let prog := seqProg pF (seqProg pG (seqProg pPair (seqProg (clearProg rF) (clearProg rG))))
  ⟨K, by omega, prog, by
      have hF := codeEmbed_spec F.spec (K := K) (rIn := rIn) (rOut := rF) (scratchBase := 8)
        (by omega) (by intro h; have := congrArg Fin.val h; simp [rIn, rF] at this)
        (by simp [rIn]) (by simp [rF])
      have hG := codeEmbed_spec G.spec (K := K) (rIn := rIn) (rOut := rG) (scratchBase := 8)
        (by omega) (by intro h; have := congrArg Fin.val h; simp [rIn, rG] at this)
        (by simp [rIn]) (by simp [rG])
      have hP := kPartOn_of_runsOn (kRunsOn_pair (a := rF) (b := rG) (out := rOut) (flag := rFl)
        (t1 := t1) (t2 := t2) (t3 := t3)
        (by intro h; have := congrArg Fin.val h; simp [rF, rOut] at this)
        (by intro h; have := congrArg Fin.val h; simp [rF, rFl] at this)
        (by intro h; have := congrArg Fin.val h; simp [rF, t1] at this)
        (by intro h; have := congrArg Fin.val h; simp [rF, t2] at this)
        (by intro h; have := congrArg Fin.val h; simp [rF, t3] at this)
        (by intro h; have := congrArg Fin.val h; simp [rG, rOut] at this)
        (by intro h; have := congrArg Fin.val h; simp [rG, rFl] at this)
        (by intro h; have := congrArg Fin.val h; simp [rG, t1] at this)
        (by intro h; have := congrArg Fin.val h; simp [rG, t2] at this)
        (by intro h; have := congrArg Fin.val h; simp [rG, t3] at this)
        (by intro h; have := congrArg Fin.val h; simp [rOut, rFl] at this)
        (by intro h; have := congrArg Fin.val h; simp [rOut, t1] at this)
        (by intro h; have := congrArg Fin.val h; simp [rOut, t2] at this)
        (by intro h; have := congrArg Fin.val h; simp [rOut, t3] at this)
        (by intro h; have := congrArg Fin.val h; simp [rFl, t1] at this)
        (by intro h; have := congrArg Fin.val h; simp [rFl, t2] at this)
        (by intro h; have := congrArg Fin.val h; simp [rFl, t3] at this)
        (by intro h; have := congrArg Fin.val h; simp [t1, t2] at this)
        (by intro h; have := congrArg Fin.val h; simp [t1, t3] at this)
        (by intro h; have := congrArg Fin.val h; simp [t2, t3] at this))
      have hCl := kPartOn_of_runsOn (kRunsOn_of_total (Pre := fun _ => True)
        (kSimulatesTotal_seq (kSimulatesTotal_clear rF) (kSimulatesTotal_clear rG)))
      have hPCl := kPartOn_seq hP hCl (fun _ _ _ _ => trivial)
      have hGP := kPartOn_seq
        (⟨hG.1, hG.2.1, fun r
          (h : r rOut = 0 ∧ r rG = 0 ∧ r rFl = 0 ∧ r t1 = 0 ∧ r t2 = 0 ∧ r t3 = 0 ∧
            ∀ j : Fin K, 8 ≤ j.val → r j = 0) =>
          hG.2.2 r ⟨h.2.1, h.2.2.2.2.2.2⟩⟩ : KPartOn pG _ _)
        hPCl
        (fun r h r' hr' => by
          rw [Part.mem_map_iff] at hr'; obtain ⟨y, _, rfl⟩ := hr'
          refine ⟨by simp [rOut, rG, h.1], by simp [rFl, rG, h.2.2.1],
            by simp [t1, rG, h.2.2.2.1], by simp [t2, rG, h.2.2.2.2.1],
            by simp [t3, rG, h.2.2.2.2.2.1]⟩)
      have hAll := kPartOn_seq
        (⟨hF.1, hF.2.1, fun r (h : ∀ i : Fin K, i.val ≠ 0 → r i = 0) =>
          hF.2.2 r ⟨h rF (by simp [rF]), fun j hj => h j (by omega)⟩⟩ : KPartOn pF _ _)
        hGP
        (fun r h r' hr' => by
          rw [Part.mem_map_iff] at hr'; obtain ⟨y, _, rfl⟩ := hr'
          refine ⟨by simp [rOut, rF, h rOut (by simp [rOut])],
            by simp [rG, rF, h rG (by simp [rG])],
            by simp [rFl, rF, h rFl (by simp [rFl])],
            by simp [t1, rF, h t1 (by simp [t1])],
            by simp [t2, rF, h t2 (by simp [t2])],
            by simp [t3, rF, h t3 (by simp [t3])],
            fun j hj => by
              have hne : j ≠ rF := fun heq => by subst heq; simp [rF] at hj
              rw [Function.update_of_ne hne]; exact h j (by omega)⟩)
      refine ⟨hAll.1, hAll.2.1, fun regs hclean => ?_⟩
      have hspec := hAll.2.2 regs hclean
      constructor
      · rw [hspec.1]
        simp only [Code.eval, Seq.seq, Functor.map, Part.bind_dom, Part.map, Part.some_dom,
          Function.comp_apply, exists_prop, and_true]
        constructor
        · rintro ⟨hf, hg⟩
          have hget : Function.update regs rF ((cf.eval (regs rIn)).get hf) rIn = regs rIn := by
            simp [rIn, rF]
          rw [hget] at hg
          exact ⟨hf, hg⟩
        · rintro ⟨hf, hg⟩
          refine ⟨hf, ?_⟩
          have hget : Function.update regs rF ((cf.eval (regs rIn)).get hf) rIn = regs rIn := by
            simp [rIn, rF]
          rw [hget]; exact hg
      · intro y hy
        simp only [Code.eval, Seq.seq, Functor.map, Part.mem_bind_iff, Part.mem_map_iff] at hy
        obtain ⟨_, ⟨a, ha, rfl⟩, b, hb, rfl⟩ := hy
        have hmem : Function.update regs rOut (Nat.pair a b) ∈
            ((cf.eval (regs rIn)).map (Function.update regs rF)).bind fun r1 =>
              ((cg.eval (r1 rIn)).map (Function.update r1 rG)).bind fun r2 =>
                (Part.some (Function.update r2 rOut (Nat.pair (r2 rF) (r2 rG)))).bind fun r3 =>
                  Part.some (Function.update (Function.update r3 rF 0) rG 0) := by
          rw [Part.mem_bind_iff]
          refine ⟨Function.update regs rF a, Part.mem_map _ ha, ?_⟩
          rw [Part.mem_bind_iff]
          have hr1in : Function.update regs rF a rIn = regs rIn := by simp [rIn, rF]
          refine ⟨Function.update (Function.update regs rF a) rG b,
            Part.mem_map _ (by rwa [hr1in]), ?_⟩
          simp only [Part.bind_some, Part.mem_some_iff]
          funext j
          by_cases hjo : j = rOut
          · subst j; simp [rOut, rF, rG]
          · by_cases hjg : j = rG
            · subst j; simp [Function.update_of_ne hjo, hclean rG (by simp [rG])]
            · by_cases hjf : j = rF
              · subst j; simp [Function.update_of_ne hjo, Function.update_of_ne hjg,
                  hclean rF (by simp [rF])]
              · simp [Function.update_of_ne hjo, Function.update_of_ne hjg,
                  Function.update_of_ne hjf]
        exact hspec.2 _ hmem⟩

/-- Constructive `Code.comp` combinator for `compileCodeToK`. -/
private def compileCodeComp {cf cg : Code} (F : CompiledCode cf) (G : CompiledCode cg) :
    CompiledCode (Code.comp cf cg) :=
  let K := 3 + max F.k G.k
  let rIn : Fin K := ⟨0, by omega⟩
  let rOut : Fin K := ⟨1, by omega⟩
  let rMid : Fin K := ⟨2, by omega⟩
  let pG := liftProg (codeEmbed G.hk rIn rMid 3 (by omega)) G.prog
  let pF := liftProg (codeEmbed F.hk rMid rOut 3 (by omega)) F.prog
  let prog := seqProg pG (seqProg pF (clearProg rMid))
  ⟨K, by omega, prog, by
      have hG := codeEmbed_spec G.spec (K := K) (rIn := rIn) (rOut := rMid) (scratchBase := 3)
        (by omega) (by intro h; have := congrArg Fin.val h; simp [rIn, rMid] at this)
        (by simp [rIn]) (by simp [rMid])
      have hF := codeEmbed_spec F.spec (K := K) (rIn := rMid) (rOut := rOut) (scratchBase := 3)
        (by omega) (by intro h; have := congrArg Fin.val h; simp [rMid, rOut] at this)
        (by simp [rMid]) (by simp [rOut])
      have hCl := kPartOn_of_runsOn (kRunsOn_of_total (Pre := fun _ => True)
        (kSimulatesTotal_clear rMid))
      have hFCl := kPartOn_seq hF hCl (fun _ _ _ _ => trivial)
      have hAll := kPartOn_seq
        (⟨hG.1, hG.2.1, fun r (h : ∀ i : Fin K, i.val ≠ 0 → r i = 0) =>
          hG.2.2 r ⟨h rMid (by simp [rMid]), fun j hj => h j (by omega)⟩⟩ : KPartOn pG _ _)
        hFCl
        (fun r h r' hr' => by
          rw [Part.mem_map_iff] at hr'; obtain ⟨z, _, rfl⟩ := hr'
          refine ⟨by simp [rOut, rMid, h rOut (by simp [rOut])], fun j hj => by
            have hne : j ≠ rMid := fun heq => by subst heq; simp [rMid] at hj
            rw [Function.update_of_ne hne]; exact h j (by omega)⟩)
      refine ⟨hAll.1, hAll.2.1, fun regs hclean => ?_⟩
      have hspec := hAll.2.2 regs hclean
      constructor
      · rw [hspec.1]
        change _ ↔ ((cg.eval (regs rIn)).bind (fun z => cf.eval z)).Dom
        simp only [Part.bind_dom, Part.map, Part.some_dom, Function.comp_apply,
          Function.update_self, exists_prop, and_true]
      · intro y hy
        change y ∈ (cg.eval (regs rIn)).bind (fun z => cf.eval z) at hy
        obtain ⟨z, hz, hy'⟩ := Part.mem_bind_iff.mp hy
        have hmem : Function.update regs rOut y ∈
            ((cg.eval (regs rIn)).map (Function.update regs rMid)).bind fun r1 =>
              ((cf.eval (r1 rMid)).map (Function.update r1 rOut)).bind fun r2 =>
                Part.some (Function.update r2 rMid 0) := by
          rw [Part.mem_bind_iff]
          refine ⟨Function.update regs rMid z, Part.mem_map _ hz, ?_⟩
          rw [Part.mem_bind_iff]
          refine ⟨Function.update (Function.update regs rMid z) rOut y,
            Part.mem_map _ (by simpa using hy'), ?_⟩
          rw [Part.mem_some_iff]
          funext j
          by_cases hjo : j = rOut
          · subst j; simp [rOut, rMid]
          · by_cases hjm : j = rMid
            · subst j; simp [Function.update_of_ne hjo, hclean rMid (by simp [rMid])]
            · simp [Function.update_of_ne hjo, Function.update_of_ne hjm]
        exact hspec.2 _ hmem⟩

/-- Constructive `Code.prec` combinator for `compileCodeToK`. -/
private def compileCodePrec {cf cg : Code} (F : CompiledCode cf) (G : CompiledCode cg) :
    CompiledCode (Code.prec cf cg) :=
  let K := 16 + max F.k G.k
  let rIn : Fin K := ⟨0, by omega⟩; let rOut : Fin K := ⟨1, by omega⟩
  let rA : Fin K := ⟨2, by omega⟩; let rN : Fin K := ⟨3, by omega⟩
  let rI : Fin K := ⟨4, by omega⟩; let rAcc : Fin K := ⟨5, by omega⟩
  let rP1 : Fin K := ⟨6, by omega⟩; let rP2 : Fin K := ⟨7, by omega⟩
  let rTmp : Fin K := ⟨8, by omega⟩; let rFl : Fin K := ⟨9, by omega⟩
  let t1 : Fin K := ⟨10, by omega⟩; let t2 : Fin K := ⟨11, by omega⟩; let t3 : Fin K := ⟨12, by omega⟩
  let eUnp : Fin 10 → Fin K := fun i =>
    if i.val = 0 then rIn
    else if i.val = 1 then rA
    else if i.val = 2 then rN
    else ⟨6 + i.val, by have := i.isLt; omega⟩
  let pUnp := liftProg eUnp unpairCoreProg
  let pF := liftProg (codeEmbed F.hk rA rAcc 16 (by omega)) F.prog
  let pG := liftProg (codeEmbed G.hk rP2 rTmp 16 (by omega)) G.prog
  let body :=
    seqProg (pairProg rI rAcc rP1 rFl t1 t2 t3)
      (seqProg (pairProg rA rP1 rP2 rFl t1 t2 t3)
        (seqProg (clearProg rP1)
          (seqProg pG
            (seqProg (clearProg rP2)
              (seqProg (clearProg rAcc)
                (seqProg (moveAddProg rTmp rAcc) (incProg rI)))))))
  let prog := seqProg pUnp (seqProg pF (seqProg (loopProg rN body)
    (seqProg (moveAddProg rAcc rOut) (seqProg (clearProg rA) (clearProg rI)))))
  ⟨K, by omega, prog, by
      -- Prove prec cleanly via loop induction on n = (Nat.unpair x).2
      have hUnpInj : Function.Injective eUnp := by
        intro i j hij
        have hv := congrArg Fin.val hij
        unfold eUnp at hv
        split_ifs at hv <;> apply Fin.ext <;> dsimp [rIn, rA, rN] at hv <;> omega
      have hUnp := kPartOn_lift eUnp hUnpInj (kPartOn_of_runsOn kRunsOn_unpairCore)
      have hF := codeEmbed_spec F.spec (K := K) (rIn := rA) (rOut := rAcc) (scratchBase := 16)
        (by omega) (by intro h; have := congrArg Fin.val h; simp [rA, rAcc] at this)
        (by simp [rA]) (by simp [rAcc])
      have hG := codeEmbed_spec G.spec (K := K) (rIn := rP2) (rOut := rTmp) (scratchBase := 16)
        (by omega) (by intro h; have := congrArg Fin.val h; simp [rP2, rTmp] at this)
        (by simp [rP2]) (by simp [rTmp])
      have hPair1 := kPartOn_of_runsOn (kRunsOn_pair (a := rI) (b := rAcc) (out := rP1)
        (flag := rFl) (t1 := t1) (t2 := t2) (t3 := t3)
        (fin_mk_ne (by decide)) (fin_mk_ne (by decide)) (fin_mk_ne (by decide))
        (fin_mk_ne (by decide)) (fin_mk_ne (by decide)) (fin_mk_ne (by decide))
        (fin_mk_ne (by decide)) (fin_mk_ne (by decide)) (fin_mk_ne (by decide))
        (fin_mk_ne (by decide)) (fin_mk_ne (by decide)) (fin_mk_ne (by decide))
        (fin_mk_ne (by decide)) (fin_mk_ne (by decide)) (fin_mk_ne (by decide))
        (fin_mk_ne (by decide)) (fin_mk_ne (by decide)) (fin_mk_ne (by decide))
        (fin_mk_ne (by decide)) (fin_mk_ne (by decide)))
      have hPair2 := kPartOn_of_runsOn (kRunsOn_pair (a := rA) (b := rP1) (out := rP2)
        (flag := rFl) (t1 := t1) (t2 := t2) (t3 := t3)
        (fin_mk_ne (by decide)) (fin_mk_ne (by decide)) (fin_mk_ne (by decide))
        (fin_mk_ne (by decide)) (fin_mk_ne (by decide)) (fin_mk_ne (by decide))
        (fin_mk_ne (by decide)) (fin_mk_ne (by decide)) (fin_mk_ne (by decide))
        (fin_mk_ne (by decide)) (fin_mk_ne (by decide)) (fin_mk_ne (by decide))
        (fin_mk_ne (by decide)) (fin_mk_ne (by decide)) (fin_mk_ne (by decide))
        (fin_mk_ne (by decide)) (fin_mk_ne (by decide)) (fin_mk_ne (by decide))
        (fin_mk_ne (by decide)) (fin_mk_ne (by decide)))
      let PreBody : (Fin K → ℕ) → Prop := fun r =>
        r rP1 = 0 ∧ r rP2 = 0 ∧ r rTmp = 0 ∧ r rFl = 0 ∧ r t1 = 0 ∧ r t2 = 0 ∧ r t3 = 0 ∧
        ∀ j : Fin K, 16 ≤ j.val → r j = 0
      have hBody : KPartOn body PreBody
          (fun r => (cg.eval (Nat.pair (r rA) (Nat.pair (r rI) (r rAcc)))).map fun v =>
            Function.update (Function.update r rAcc v) rI (r rI + 1)) := by
        have hPost := kPartOn_of_runsOn (kRunsOn_of_total (Pre := fun _ => True)
          (kSimulatesTotal_seq (kSimulatesTotal_clear rP2)
            (kSimulatesTotal_seq (kSimulatesTotal_clear rAcc)
              (kSimulatesTotal_seq
                (kSimulatesTotal_moveAdd (src := rTmp) (dst := rAcc) (fin_mk_ne (by decide)))
                (kSimulatesTotal_inc rI)))))
        have hGPost := kPartOn_seq hG hPost (fun _ _ _ _ => trivial)
        have hClP1 := kPartOn_seq
          (kPartOn_of_runsOn (kRunsOn_of_total (Pre := fun r => r rTmp = 0 ∧ ∀ j : Fin K, 16 ≤ j.val → r j = 0)
            (kSimulatesTotal_clear rP1)))
          hGPost
          (fun r ⟨htmp, hscr⟩ r' hr' => by
            rw [Part.mem_some_iff] at hr'; subst hr'
            refine ⟨by simp [rTmp, rP1, htmp], fun j hj => by
              have hne : j ≠ rP1 := fun h => by subst h; simp [rP1] at hj
              rw [Function.update_of_ne hne]; exact hscr j hj⟩)
        have hP2All := kPartOn_seq
          (⟨hPair2.1, hPair2.2.1, fun r
            (h : r rP2 = 0 ∧ r rTmp = 0 ∧ r rFl = 0 ∧ r t1 = 0 ∧ r t2 = 0 ∧ r t3 = 0 ∧
              ∀ j : Fin K, 16 ≤ j.val → r j = 0) =>
            hPair2.2.2 r ⟨h.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1⟩⟩ : KPartOn _ _ _)
          hClP1
          (fun r h r' hr' => by
            rw [Part.mem_some_iff] at hr'; subst hr'
            refine ⟨by simp [rTmp, rP2, h.2.1], fun j hj => by
              have hne : j ≠ rP2 := fun h' => by subst h'; simp [rP2] at hj
              rw [Function.update_of_ne hne]; exact h.2.2.2.2.2.2 j hj⟩)
        have hB := kPartOn_seq
          (⟨hPair1.1, hPair1.2.1, fun r (h : PreBody r) =>
            hPair1.2.2 r ⟨h.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1⟩⟩ : KPartOn _ _ _)
          hP2All
          (fun r h r' hr' => by
            rw [Part.mem_some_iff] at hr'; subst hr'
            refine ⟨by simp [rP2, rP1, h.2.1], by simp [rTmp, rP1, h.2.2.1],
              by simp [rFl, rP1, h.2.2.2.1], by simp [t1, rP1, h.2.2.2.2.1],
              by simp [t2, rP1, h.2.2.2.2.2.1], by simp [t3, rP1, h.2.2.2.2.2.2.1],
              fun j hj => by
                have hne : j ≠ rP1 := fun h' => by subst h'; simp [rP1] at hj
                rw [Function.update_of_ne hne]; exact h.2.2.2.2.2.2.2 j hj⟩)
        refine ⟨hB.1, hB.2.1, fun r hr => ?_⟩
        have hs := hB.2.2 r hr
        have hkey : Nat.pair (Function.update r rP1 (Nat.pair (r rI) (r rAcc)) rA)
            (Function.update r rP1 (Nat.pair (r rI) (r rAcc)) rP1) =
            Nat.pair (r rA) (Nat.pair (r rI) (r rAcc)) := by simp [rA, rP1]
        have harg : Function.update (Function.update (Function.update r rP1 (Nat.pair (r rI) (r rAcc)))
            rP2 (Nat.pair (Function.update r rP1 (Nat.pair (r rI) (r rAcc)) rA)
              (Function.update r rP1 (Nat.pair (r rI) (r rAcc)) rP1))) rP1 0 rP2 =
            Nat.pair (r rA) (Nat.pair (r rI) (r rAcc)) := by
          rw [Function.update_of_ne (fin_mk_ne (by decide) : rP2 ≠ rP1), Function.update_self, hkey]
        constructor
        · rw [hs.1]
          simp only [Part.bind_some, Part.bind_dom, part_map_dom, Part.some_dom, harg,
            exists_prop, and_true]
        · intro r' hr'
          rw [Part.mem_map_iff] at hr'; obtain ⟨v, hv, rfl⟩ := hr'
          apply hs.2
          simp only [Part.bind_some, Part.mem_bind_iff, Part.mem_map_iff, Part.mem_some_iff]
          refine ⟨_, ⟨v, by rwa [harg], rfl⟩, ?_⟩
          funext j
          by_cases hji : j = rI
          · subst j; simp [rI, rAcc, rTmp, rP2, rP1]
          · by_cases hja : j = rAcc
            · subst j; simp [Function.update_of_ne hji, rAcc, rTmp, rP2, rP1]
            · by_cases hjt : j = rTmp
              · subst j; simp [Function.update_of_ne hji, Function.update_of_ne hja, hr.2.2.1]
              · by_cases hjp2 : j = rP2
                · subst j; simp [Function.update_of_ne hji, Function.update_of_ne hja,
                    Function.update_of_ne hjt, hr.2.1]
                · by_cases hjp1 : j = rP1
                  · subst j; simp [Function.update_of_ne hji, Function.update_of_ne hja,
                      Function.update_of_ne hjt, Function.update_of_ne hjp2, hr.1]
                  · simp [Function.update_of_ne hji, Function.update_of_ne hja,
                      Function.update_of_ne hjt, Function.update_of_ne hjp2,
                      Function.update_of_ne hjp1]
      -- Loop over rN computing Nat.rec for prec:
      have hLoop : KPartOn (loopProg rN body) PreBody
          (fun r => (codePrecLoop cg (r rA) (r rI) (r rAcc) (r rN)).map fun v =>
            Function.update (Function.update (Function.update r rAcc v) rI (r rI + r rN)) rN 0) := by
        refine ⟨structuredProg_loop rN hBody.1, by simp, fun r hr => ?_⟩
        dsimp only
        generalize hn : r rN = n
        induction n generalizing r with
        | zero =>
          simp only [codePrecLoop, Part.map_some]
          refine ⟨⟨fun _ => trivial, fun _ => ⟨1, _, by
            rw [detStepN_one]; exact loopProg_step_zero rN body r hn,
            by unfold minskyStep; rw [List.getElem?_eq_none le_rfl]⟩⟩, fun r' hr' => ?_⟩
          rw [Part.mem_some_iff] at hr'; subst hr'
          refine ⟨1, by omega, ?_⟩
          rw [minskyStepN, detStepN_one, loopProg_step_zero rN body r hn]
          refine congrArg some (MinskyConfig.ext rfl fun j => ?_)
          by_cases hjn : j = rN
          · subst j; simp [hn]
          · by_cases hji : j = rI
            · subst j; simp [Function.update_of_ne hjn]
            · by_cases hja : j = rAcc
              · subst j; simp [Function.update_of_ne hjn]
              · simp [Function.update_of_ne hjn]
        | succ n ih =>
          set r0 := Function.update r rN (r rN - 1)
          have hr0_pre : PreBody r0 := by
            refine ⟨by simp [r0, rP1, rN, hr.1], by simp [r0, rP2, rN, hr.2.1],
              by simp [r0, rTmp, rN, hr.2.2.1], by simp [r0, rFl, rN, hr.2.2.2.1],
              by simp [r0, t1, rN, hr.2.2.2.2.1], by simp [r0, t2, rN, hr.2.2.2.2.2.1],
              by simp [r0, t3, rN, hr.2.2.2.2.2.2.1], fun j hj => by
                have hne : j ≠ rN := fun h => by subst h; simp [rN] at hj
                dsimp only [r0]; rw [Function.update_of_ne hne]; exact hr.2.2.2.2.2.2.2 j hj⟩
          have hr0_eq : r0 rA = r rA ∧ r0 rI = r rI ∧ r0 rAcc = r rAcc ∧ r0 rN = n :=
            ⟨by simp [r0, rA, rN], by simp [r0, rI, rN], by simp [r0, rAcc, rN], by simp [r0, hn]⟩
          have hB0 := hBody.2.2 r0 hr0_pre
          have hfwd : ∀ r' ∈ (codePrecLoop cg (r rA) (r rI) (r rAcc) (n + 1)).map
              (fun v => Function.update (Function.update (Function.update r rAcc v) rI (r rI + (n + 1))) rN 0),
              ∃ t > 0, minskyStepN ⟨loopProg rN body⟩ t ⟨0, r⟩ = some ⟨(loopProg rN body).length, r'⟩ := by
            intro r' hr'
            rw [Part.mem_map_iff] at hr'; obtain ⟨v, hv, rfl⟩ := hr'
            simp only [codePrecLoop, Part.mem_bind_iff] at hv
            obtain ⟨v₁, hv₁, hv₂⟩ := hv
            obtain ⟨tb, htb, hrunB⟩ := hB0.2 _ (Part.mem_map _ (by simpa [hr0_eq] using hv₁))
            have hs1 := loopProg_step_succ rN hBody.1 htb (by omega : r rN ≠ 0) hrunB
            set r1 := Function.update (Function.update r0 rAcc v₁) rI (r0 rI + 1)
            have hr1_pre : PreBody r1 := by
              refine ⟨by simp [r1, rP1, rI, rAcc, hr0_pre.1], by simp [r1, rP2, rI, rAcc, hr0_pre.2.1],
                by simp [r1, rTmp, rI, rAcc, hr0_pre.2.2.1], by simp [r1, rFl, rI, rAcc, hr0_pre.2.2.2.1],
                by simp [r1, t1, rI, rAcc, hr0_pre.2.2.2.2.1], by simp [r1, t2, rI, rAcc, hr0_pre.2.2.2.2.2.1],
                by simp [r1, t3, rI, rAcc, hr0_pre.2.2.2.2.2.2.1], fun j hj => by
                  have h1 : j ≠ rI := fun h => by subst h; simp [rI] at hj
                  have h2 : j ≠ rAcc := fun h => by subst h; simp [rAcc] at hj
                  dsimp only [r1]; rw [Function.update_of_ne h1, Function.update_of_ne h2]
                  exact hr0_pre.2.2.2.2.2.2.2 j hj⟩
            have hr1_n : r1 rN = n := by simp [r1, rN, rI, rAcc, hr0_eq]
            have hr1_v : r1 rA = r rA ∧ r1 rI = r rI + 1 ∧ r1 rAcc = v₁ :=
              ⟨by simp [r1, rA, rI, rAcc, hr0_eq], by simp [r1, hr0_eq], by simp [r1, rAcc, rI]⟩
            obtain ⟨t2, ht2, hrun2⟩ :=
              (ih r1 hr1_pre hr1_n).2 _ (Part.mem_map _ (by simpa [hr1_v, hr1_n] using hv₂))
            refine ⟨1 + tb + t2, by omega, ?_⟩
            have hcomb := detStepN_trans (f := minskyStep ⟨loopProg rN body⟩) hs1 hrun2
            rw [minskyStepN, hcomb]
            refine congrArg some (MinskyConfig.ext rfl fun j => ?_)
            by_cases hjn : j = rN
            · subst j; simp
            · by_cases hji : j = rI
              · subst j; simp [Function.update_of_ne hjn, hr1_v]; omega
              · by_cases hja : j = rAcc
                · subst j; simp [Function.update_of_ne hjn, Function.update_of_ne hji]
                · simp [Function.update_of_ne hjn, Function.update_of_ne hji,
                    Function.update_of_ne hja, r1, r0]
          refine ⟨⟨?_, fun hd => let ⟨t, _, ht⟩ := hfwd _ (Part.get_mem hd);
            ⟨t, _, ht, by unfold minskyStep; rw [List.getElem?_eq_none le_rfl]⟩⟩, hfwd⟩
          rintro ⟨t, ce, hh⟩
          obtain ⟨t₁, mid, _, _, hrunB, hrem⟩ :=
            loopProg_halts_bwd_succ rN hBody.1 hBody.2.1 (by omega : r rN ≠ 0) hh
          have hdomB : (cg.eval (Nat.pair (r0 rA) (Nat.pair (r0 rI) (r0 rAcc)))).Dom := by
            have := hB0.1.mp ⟨t₁, _, hrunB, by unfold minskyStep; rw [List.getElem?_eq_none le_rfl]⟩
            rwa [part_map_dom] at this
          set v₁ := (cg.eval (Nat.pair (r0 rA) (Nat.pair (r0 rI) (r0 rAcc)))).get hdomB
          have hmid_eq : mid = Function.update (Function.update r0 rAcc v₁) rI (r0 rI + 1) := by
            obtain ⟨t₁', _, ht₁'⟩ := hB0.2 _ (Part.mem_map _ (Part.get_mem hdomB))
            have ⟨_, heq⟩ := minskyHaltsIn_unique
              ⟨hrunB, by unfold minskyStep; rw [List.getElem?_eq_none le_rfl]⟩
              ⟨ht₁', by unfold minskyStep; rw [List.getElem?_eq_none le_rfl]⟩
            exact congrArg MinskyConfig.regs heq
          have hr1_pre : PreBody mid := by
            rw [hmid_eq]
            refine ⟨by simp [rP1, rI, rAcc, hr0_pre.1], by simp [rP2, rI, rAcc, hr0_pre.2.1],
              by simp [rTmp, rI, rAcc, hr0_pre.2.2.1], by simp [rFl, rI, rAcc, hr0_pre.2.2.2.1],
              by simp [t1, rI, rAcc, hr0_pre.2.2.2.2.1], by simp [t2, rI, rAcc, hr0_pre.2.2.2.2.2.1],
              by simp [t3, rI, rAcc, hr0_pre.2.2.2.2.2.2.1], fun j hj => by
                have h1 : j ≠ rI := fun h => by subst h; simp [rI] at hj
                have h2 : j ≠ rAcc := fun h => by subst h; simp [rAcc] at hj
                rw [Function.update_of_ne h1, Function.update_of_ne h2]
                exact hr0_pre.2.2.2.2.2.2.2 j hj⟩
          have hr1_n : mid rN = n := by rw [hmid_eq]; simp [rN, rI, rAcc, hr0_eq]
          have hdom2 := (ih mid hr1_pre hr1_n).1.mp ⟨_, _, hrem⟩
          rw [part_map_dom] at hdom2 ⊢
          simp only [codePrecLoop, Part.bind_dom]
          refine ⟨by simpa [hr0_eq] using hdomB, ?_⟩
          have hr1_v : mid rA = r rA ∧ mid rI = r rI + 1 ∧ mid rAcc = v₁ := by
            rw [hmid_eq]; exact ⟨by simp [rA, rI, rAcc, hr0_eq], by simp [hr0_eq], by simp [rAcc, rI]⟩
          rw [hr1_v.1, hr1_v.2.1, hr1_v.2.2] at hdom2
          simpa [v₁, hr0_eq] using hdom2
      -- Relate `codePrecLoop` to `Code.eval (Code.prec cf cg)`!
      have hrec_eq : ∀ a n, (cf.eval a).bind (fun acc => codePrecLoop cg a 0 acc n) =
          (Code.prec cf cg).eval (Nat.pair a n) := by
        intro a n
        induction n with
        | zero => simp [Code.eval_prec_zero, codePrecLoop]
        | succ n ihn =>
          have hstep : ∀ m i acc, codePrecLoop cg a i acc (m + 1) =
              (codePrecLoop cg a i acc m).bind (fun v => cg.eval (Nat.pair a (Nat.pair (i + m) v))) := by
            intro m
            induction m with
            | zero => intro i acc; simp [codePrecLoop]
            | succ m ihk =>
              intro i acc
              simp only [codePrecLoop, Part.bind_assoc]
              congr 1; funext v
              rw [show i + (m + 1) = i + 1 + m by omega]
              exact ihk (i + 1) v
          rw [Code.eval_prec_succ, Part.bind_eq_bind, ← ihn, Part.bind_assoc]
          congr 1; funext acc
          simpa [Nat.zero_add] using hstep n 0 acc
      -- Assemble all phases of prec!
      have hFin := kPartOn_of_runsOn (kRunsOn_of_total (Pre := fun _ => True)
        (kSimulatesTotal_seq
          (kSimulatesTotal_moveAdd (src := rAcc) (dst := rOut) (fin_mk_ne (by decide)))
          (kSimulatesTotal_seq (kSimulatesTotal_clear rA) (kSimulatesTotal_clear rI))))
      have hLFin := kPartOn_seq hLoop hFin (fun _ _ _ _ => trivial)
      have hFL := kPartOn_seq
        (⟨hF.1, hF.2.1, fun r (h : r rAcc = 0 ∧ PreBody r) => hF.2.2 r ⟨h.1, h.2.2.2.2.2.2.2.2⟩⟩ : KPartOn pF _ _)
        hLFin
        (fun r ⟨_, hpb⟩ r' hr' => by
          rw [Part.mem_map_iff] at hr'; obtain ⟨v, _, rfl⟩ := hr'
          refine ⟨by simp [rP1, rAcc, hpb.1], by simp [rP2, rAcc, hpb.2.1],
            by simp [rTmp, rAcc, hpb.2.2.1], by simp [rFl, rAcc, hpb.2.2.2.1],
            by simp [t1, rAcc, hpb.2.2.2.2.1], by simp [t2, rAcc, hpb.2.2.2.2.2.1],
            by simp [t3, rAcc, hpb.2.2.2.2.2.2.1], fun j hj => by
              have hne : j ≠ rAcc := fun h => by subst h; simp [rAcc] at hj
              rw [Function.update_of_ne hne]; exact hpb.2.2.2.2.2.2.2 j hj⟩)
      have hAll := kPartOn_seq
        (⟨hUnp.1, hUnp.2.1, fun r (h : ∀ i : Fin K, i.val ≠ 0 → r i = 0) =>
          hUnp.2.2 r (fun i hi => by
            apply h; fin_cases i <;> simp [eUnp, rIn, rA, rN] at hi ⊢)⟩ : KPartOn pUnp _ _)
        hFL
        (fun r h r' hr' => by
          rw [Part.mem_map_iff] at hr'; obtain ⟨_, hmem, rfl⟩ := hr'
          rw [Part.mem_some_iff] at hmem; subst hmem
          have hnot : ∀ j : Fin K, j ≠ rIn → j ≠ rA → j ≠ rN →
              (if h' : ∃ i, eUnp i = j then
                Function.update (Function.update (r ∘ eUnp) 1 (Nat.unpair ((r ∘ eUnp) 0)).1) 2
                  (Nat.unpair ((r ∘ eUnp) 0)).2 h'.choose else r j) = 0 := by
            intro j hj0 hjA hjN
            by_cases h' : ∃ i, eUnp i = j
            · simp only [h', ↓reduceDIte]
              have hc1 : h'.choose ≠ 1 := fun heq => hjA (by rw [← h'.choose_spec, heq]; rfl)
              have hc2 : h'.choose ≠ 2 := fun heq => hjN (by rw [← h'.choose_spec, heq]; rfl)
              rw [Function.update_of_ne hc2, Function.update_of_ne hc1]
              exact h _ (by intro hv; exact hj0 (Fin.ext (by rw [← h'.choose_spec]; exact hv)))
            · simp only [h', ↓reduceDIte]
              exact h j (fun hv => hj0 (Fin.ext hv))
          refine ⟨hnot rAcc (fin_mk_ne (by decide)) (fin_mk_ne (by decide)) (fin_mk_ne (by decide)),
            hnot rP1 (fin_mk_ne (by decide)) (fin_mk_ne (by decide)) (fin_mk_ne (by decide)),
            hnot rP2 (fin_mk_ne (by decide)) (fin_mk_ne (by decide)) (fin_mk_ne (by decide)),
            hnot rTmp (fin_mk_ne (by decide)) (fin_mk_ne (by decide)) (fin_mk_ne (by decide)),
            hnot rFl (fin_mk_ne (by decide)) (fin_mk_ne (by decide)) (fin_mk_ne (by decide)),
            hnot t1 (fin_mk_ne (by decide)) (fin_mk_ne (by decide)) (fin_mk_ne (by decide)),
            hnot t2 (fin_mk_ne (by decide)) (fin_mk_ne (by decide)) (fin_mk_ne (by decide)),
            hnot t3 (fin_mk_ne (by decide)) (fin_mk_ne (by decide)) (fin_mk_ne (by decide)),
            fun j hj => hnot j (fun h' => by subst h'; simp [rIn] at hj)
              (fun h' => by subst h'; simp [rA] at hj)
              (fun h' => by subst h'; simp [rN] at hj)⟩)
      refine ⟨hAll.1, hAll.2.1, fun regs hclean => ?_⟩
      have hs := hAll.2.2 regs hclean
      set rU := fun j => if h' : ∃ i, eUnp i = j then
        Function.update (Function.update (regs ∘ eUnp) 1 (Nat.unpair ((regs ∘ eUnp) 0)).1) 2
          (Nat.unpair ((regs ∘ eUnp) 0)).2 h'.choose else regs j
      have hrU_A : rU rA = (Nat.unpair (regs rIn)).1 := by
        have hex : ∃ i, eUnp i = rA := ⟨1, rfl⟩
        simp only [rU, hex, ↓reduceDIte]
        have hc : hex.choose = 1 := hUnpInj hex.choose_spec
        rw [hc]; simp [eUnp]
      have hrU_N : rU rN = (Nat.unpair (regs rIn)).2 := by
        have hex : ∃ i, eUnp i = rN := ⟨2, rfl⟩
        simp only [rU, hex, ↓reduceDIte]
        have hc : hex.choose = 2 := hUnpInj hex.choose_spec
        rw [hc]; simp [eUnp]
      have hrU_I : rU rI = 0 := by
        by_cases hex : ∃ i, eUnp i = rI
        · exfalso; obtain ⟨i, hi⟩ := hex; fin_cases i <;>
            (have := congrArg Fin.val hi; simp [eUnp, rIn, rA, rN, rI] at this)
        · simp [rU, hex, hclean rI (by simp [rI])]
      have hpair_eq := hrec_eq (Nat.unpair (regs rIn)).1 (Nat.unpair (regs rIn)).2
      rw [Nat.pair_unpair] at hpair_eq
      constructor
      · rw [hs.1, ← hpair_eq]
        change (Part.bind (Part.some rU) _).Dom ↔ _
        simp only [Part.bind_some, Part.bind_dom, Part.map, Part.some_dom, Function.comp_apply,
          exists_prop, and_true, hrU_A]
        constructor
        · rintro ⟨hf, hg⟩
          refine ⟨hf, ?_⟩
          have hA : Function.update rU rAcc ((cf.eval (Nat.unpair (regs rIn)).1).get hf) rA =
              (Nat.unpair (regs rIn)).1 := by
            rw [Function.update_of_ne (fin_mk_ne (by decide)), hrU_A]
          have hI : Function.update rU rAcc ((cf.eval (Nat.unpair (regs rIn)).1).get hf) rI = 0 := by
            rw [Function.update_of_ne (fin_mk_ne (by decide)), hrU_I]
          have hN : Function.update rU rAcc ((cf.eval (Nat.unpair (regs rIn)).1).get hf) rN =
              (Nat.unpair (regs rIn)).2 := by
            rw [Function.update_of_ne (fin_mk_ne (by decide)), hrU_N]
          simpa only [hA, hI, hN, Function.update_self] using hg
        · rintro ⟨hf, hg⟩
          refine ⟨hf, ?_⟩
          have hA : Function.update rU rAcc ((cf.eval (Nat.unpair (regs rIn)).1).get hf) rA =
              (Nat.unpair (regs rIn)).1 := by
            rw [Function.update_of_ne (fin_mk_ne (by decide)), hrU_A]
          have hI : Function.update rU rAcc ((cf.eval (Nat.unpair (regs rIn)).1).get hf) rI = 0 := by
            rw [Function.update_of_ne (fin_mk_ne (by decide)), hrU_I]
          have hN : Function.update rU rAcc ((cf.eval (Nat.unpair (regs rIn)).1).get hf) rN =
              (Nat.unpair (regs rIn)).2 := by
            rw [Function.update_of_ne (fin_mk_ne (by decide)), hrU_N]
          simpa only [hA, hI, hN, Function.update_self] using hg
      · intro y hy
        rw [← hpair_eq, Part.mem_bind_iff] at hy
        obtain ⟨acc, hacc, hy'⟩ := hy
        have hargA : Function.update rU rAcc acc rA = (Nat.unpair (regs rIn)).1 := by
          rw [Function.update_of_ne (fin_mk_ne (by decide)), hrU_A]
        have hargI : Function.update rU rAcc acc rI = 0 := by
          rw [Function.update_of_ne (fin_mk_ne (by decide)), hrU_I]
        have hargN : Function.update rU rAcc acc rN = (Nat.unpair (regs rIn)).2 := by
          rw [Function.update_of_ne (fin_mk_ne (by decide)), hrU_N]
        have hmem_all : Function.update regs rOut y ∈
            (Part.some rU).bind fun r1 =>
              ((cf.eval (r1 rA)).map (Function.update r1 rAcc)).bind fun r2 =>
                ((codePrecLoop cg (r2 rA) (r2 rI) (r2 rAcc) (r2 rN)).map fun v =>
                  Function.update (Function.update (Function.update r2 rAcc v) rI (r2 rI + r2 rN)) rN 0).bind
                  fun r3 => Part.some (Function.update (Function.update (Function.update
                    (Function.update r3 rOut (r3 rOut + r3 rAcc)) rAcc 0) rA 0) rI 0) := by
          rw [Part.bind_some, Part.mem_bind_iff]
          refine ⟨Function.update rU rAcc acc, Part.mem_map _ (by rwa [hrU_A]), ?_⟩
          rw [Part.mem_bind_iff]
          refine ⟨_, Part.mem_map _ (by
            rw [hargA, hargI, hargN, Function.update_self]; exact hy'), ?_⟩
          rw [Part.mem_some_iff]
          funext j
          by_cases hjo : j = rOut
          · subst j
            have hno : ¬ ∃ i, eUnp i = rOut := by
              rintro ⟨i, hi⟩; have hv := congrArg Fin.val hi; unfold eUnp at hv
              split_ifs at hv <;> dsimp [rIn, rA, rN, rOut] at hv <;> omega
            simp [rU, hno, rOut, rI, rA, rN, rAcc, hclean rOut (by simp [rOut])]
          · by_cases hj0 : j = rIn
            · subst j
              have hex : ∃ i, eUnp i = rIn := ⟨0, rfl⟩
              rw [Function.update_of_ne hjo,
                Function.update_of_ne (fin_mk_ne (by decide) : rIn ≠ rI),
                Function.update_of_ne (fin_mk_ne (by decide) : rIn ≠ rA),
                Function.update_of_ne (fin_mk_ne (by decide) : rIn ≠ rAcc),
                Function.update_of_ne (fin_mk_ne (by decide) : rIn ≠ rOut),
                Function.update_of_ne (fin_mk_ne (by decide) : rIn ≠ rN),
                Function.update_of_ne (fin_mk_ne (by decide) : rIn ≠ rI),
                Function.update_of_ne (fin_mk_ne (by decide) : rIn ≠ rAcc),
                Function.update_of_ne (fin_mk_ne (by decide) : rIn ≠ rAcc)]
              dsimp only [rU]
              split_ifs with h'
              · have hc : h'.choose = 0 := hUnpInj (h'.choose_spec.trans (rfl : rIn = eUnp 0))
                rw [hc]; rfl
              · exact absurd hex h'
            · by_cases hji : j = rI
              · subst j; simp [Function.update_of_ne hjo, hclean rI (by simp [rI])]
              · by_cases hja : j = rA
                · subst j; simp [Function.update_of_ne hjo, Function.update_of_ne hji,
                    hclean rA (by simp [rA])]
                · by_cases hjacc : j = rAcc
                  · subst j; simp [Function.update_of_ne hjo, Function.update_of_ne hji,
                      Function.update_of_ne hja, hclean rAcc (by simp [rAcc])]
                  · by_cases hjn : j = rN
                    · subst j; simp [Function.update_of_ne hjo, Function.update_of_ne hji,
                        Function.update_of_ne hja, Function.update_of_ne hjacc, hclean rN (by simp [rN])]
                    · simp only [Function.update_of_ne hjo, Function.update_of_ne hji,
                        Function.update_of_ne hja, Function.update_of_ne hjacc,
                        Function.update_of_ne hjn]
                      by_cases hex : ∃ i, eUnp i = j
                      · simp only [rU, hex, ↓reduceDIte]
                        have hc1 : hex.choose ≠ 1 := fun h => hja (by rw [← hex.choose_spec, h]; rfl)
                        have hc2 : hex.choose ≠ 2 := fun h => hjn (by rw [← hex.choose_spec, h]; rfl)
                        rw [Function.update_of_ne hc2, Function.update_of_ne hc1]
                        simp only [Function.comp_apply, hex.choose_spec]
                      · simp only [rU, hex, ↓reduceDIte]
        exact hs.2 _ hmem_all⟩

/-- Constructive `Code.rfind'` combinator for `compileCodeToK`. -/
private def compileCodeRfind {cf : Code} (F : CompiledCode cf) :
    CompiledCode (Code.rfind' cf) :=
  let K := 16 + F.k
  let rIn : Fin K := ⟨0, by omega⟩; let rOut : Fin K := ⟨1, by omega⟩
  let rA : Fin K := ⟨2, by omega⟩; let rM : Fin K := ⟨3, by omega⟩
  let rP : Fin K := ⟨4, by omega⟩; let rTmp : Fin K := ⟨5, by omega⟩
  let rFl : Fin K := ⟨6, by omega⟩; let rCmp : Fin K := ⟨7, by omega⟩
  let t1 : Fin K := ⟨8, by omega⟩; let t2 : Fin K := ⟨9, by omega⟩; let t3 : Fin K := ⟨10, by omega⟩
  let eUnp : Fin 10 → Fin K := fun i =>
    if i.val = 0 then rIn
    else if i.val = 1 then rA
    else if i.val = 2 then rM
    else ⟨6 + i.val, by have := i.isLt; omega⟩
  let pUnp := liftProg eUnp unpairCoreProg
  let pF := liftProg (codeEmbed F.hk rP rTmp 16 (by omega)) F.prog
  let body :=
    seqProg (pairProg rA rM rP rCmp t1 t2 t3)
      (seqProg pF
        (seqProg (clearProg rP)
          (ifZeroProg rTmp (nopProg rTmp)
            (seqProg (clearProg rTmp) (seqProg (incProg rM) (incProg rFl))))))
  let prog := seqProg pUnp (seqProg (incProg rFl) (seqProg (loopProg rFl body)
    (seqProg (moveAddProg rM rOut) (clearProg rA))))
  ⟨K, by omega, prog, by
      -- Standard unbounded rfind loop proof
      have hUnpInj : Function.Injective eUnp := by
        intro i j hij
        have hv := congrArg Fin.val hij
        unfold eUnp at hv
        split_ifs at hv <;> apply Fin.ext <;> dsimp [rIn, rA, rM] at hv <;> omega
      have hUnp := kPartOn_lift eUnp hUnpInj (kPartOn_of_runsOn kRunsOn_unpairCore)
      have hF := codeEmbed_spec F.spec (K := K) (rIn := rP) (rOut := rTmp) (scratchBase := 16)
        (by omega) (by intro h; have := congrArg Fin.val h; simp [rP, rTmp] at this)
        (by simp [rP]) (by simp [rTmp])
      have hPair := kPartOn_of_runsOn (kRunsOn_pair (a := rA) (b := rM) (out := rP)
        (flag := rCmp) (t1 := t1) (t2 := t2) (t3 := t3)
        (fin_mk_ne (by decide)) (fin_mk_ne (by decide)) (fin_mk_ne (by decide))
        (fin_mk_ne (by decide)) (fin_mk_ne (by decide)) (fin_mk_ne (by decide))
        (fin_mk_ne (by decide)) (fin_mk_ne (by decide)) (fin_mk_ne (by decide))
        (fin_mk_ne (by decide)) (fin_mk_ne (by decide)) (fin_mk_ne (by decide))
        (fin_mk_ne (by decide)) (fin_mk_ne (by decide)) (fin_mk_ne (by decide))
        (fin_mk_ne (by decide)) (fin_mk_ne (by decide)) (fin_mk_ne (by decide))
        (fin_mk_ne (by decide)) (fin_mk_ne (by decide)))
      let PreB : (Fin K → ℕ) → Prop := fun r =>
        r rP = 0 ∧ r rTmp = 0 ∧ r rFl = 0 ∧ r rCmp = 0 ∧ r t1 = 0 ∧ r t2 = 0 ∧ r t3 = 0 ∧
        ∀ j : Fin K, 16 ≤ j.val → r j = 0
      have hBody : KPartOn body PreB
          (fun r => (cf.eval (Nat.pair (r rA) (r rM))).map fun v =>
            if v = 0 then r else Function.update (Function.update r rM (r rM + 1)) rFl 1) := by
        have hIf := kSimulates_ifZero rTmp (kSimulatesTotal_nop rTmp)
          (kSimulatesTotal_seq (kSimulatesTotal_clear rTmp)
            (kSimulatesTotal_seq (kSimulatesTotal_inc rM) (kSimulatesTotal_inc rFl)))
        have hIfP : KPartOn _ (fun _ => True) _ := ⟨hIf.1, hIf.2.1, fun r _ => hIf.2.2 r⟩
        have hClIf := kPartOn_seq
          (kPartOn_of_runsOn (kRunsOn_of_total (Pre := fun _ => True) (kSimulatesTotal_clear rP)))
          hIfP (fun _ _ _ _ => trivial)
        have hFAll := kPartOn_seq hF hClIf (fun _ _ _ _ => trivial)
        have hB := kPartOn_seq
          (⟨hPair.1, hPair.2.1, fun r (h : PreB r) =>
            hPair.2.2 r ⟨h.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1⟩⟩ : KPartOn _ _ _)
          hFAll
          (fun r h r' hr' => by
            rw [Part.mem_some_iff] at hr'; subst hr'
            refine ⟨by simp [rTmp, rP, h.2.1], fun j hj => by
              have hne : j ≠ rP := fun h' => by subst h'; simp [rP] at hj
              rw [Function.update_of_ne hne]; exact h.2.2.2.2.2.2.2 j hj⟩)
        refine ⟨hB.1, hB.2.1, fun r hr => ?_⟩
        have hs := hB.2.2 r hr
        constructor
        · rw [hs.1]
          simp only [Part.bind_some, Part.bind_dom, part_map_dom, Function.update_self]
          constructor
          · rintro ⟨h1, _⟩; exact h1
          · intro h1; refine ⟨h1, ?_⟩
            split_ifs <;> exact trivial
        · intro r' hr'
          rw [Part.mem_map_iff] at hr'; obtain ⟨v, hv, rfl⟩ := hr'
          apply hs.2
          simp only [Part.bind_some, Part.mem_bind_iff, Part.mem_map_iff, Function.update_self]
          refine ⟨_, ⟨v, hv, rfl⟩, ?_⟩
          have htmp_val : Function.update (Function.update (Function.update r rP (Nat.pair (r rA) (r rM)))
              rTmp v) rP 0 rTmp = v := by
            rw [Function.update_of_ne (fin_mk_ne (by decide)), Function.update_self]
          rw [htmp_val]
          by_cases hv0 : v = 0
          · subst hv0
            simp only [↓reduceIte, Part.mem_some_iff, id_eq]
            funext j
            by_cases hjp : j = rP
            · subst j; simp [hr.1]
            · by_cases hjt : j = rTmp
              · subst j; simp [Function.update_of_ne hjp, hr.2.1]
              · simp [Function.update_of_ne hjp, Function.update_of_ne hjt]
          · simp only [hv0, ↓reduceIte, Part.mem_some_iff]
            funext j
            by_cases hjf : j = rFl
            · subst j; simp [rFl, rM, rTmp, rP, hr.2.2.1]
            · by_cases hjm : j = rM
              · subst j; simp [Function.update_of_ne hjf, rM, rTmp, rP]
              · by_cases hjt : j = rTmp
                · subst j; simp [Function.update_of_ne hjf, Function.update_of_ne hjm, hr.2.1]
                · by_cases hjp : j = rP
                  · subst j; simp [Function.update_of_ne hjf, Function.update_of_ne hjm,
                      Function.update_of_ne hjt, hr.1]
                  · simp [Function.update_of_ne hjf, Function.update_of_ne hjm,
                      Function.update_of_ne hjt, Function.update_of_ne hjp]
      -- Loop over rFl computes Nat.rfind for cf.eval:
      let rfPart : ℕ → ℕ →. ℕ := fun a m =>
        (Nat.rfind fun n => (cf.eval (Nat.pair a (n + m))).map (fun v => decide (v = 0))).map (· + m)
      have hLoop : KPartOn (loopProg rFl body) (fun r => r rFl = 1 ∧ PreB (Function.update r rFl 0))
          (fun r => (rfPart (r rA) (r rM)).map fun res =>
            Function.update (Function.update r rM res) rFl 0) := by
        refine ⟨structuredProg_loop rFl hBody.1, by simp, fun r hpre => ?_⟩
        have hfwd : ∀ r' ∈ (rfPart (r rA) (r rM)).map
            (fun res => Function.update (Function.update r rM res) rFl 0),
            ∃ t > 0, minskyStepN ⟨loopProg rFl body⟩ t ⟨0, r⟩ =
              some ⟨(loopProg rFl body).length, r'⟩ := by
          intro r' hr'
          rw [Part.mem_map_iff] at hr'; obtain ⟨res, hres, rfl⟩ := hr'
          rw [Part.mem_map_iff] at hres; obtain ⟨d, hd, rfl⟩ := hres
          induction d generalizing r with
          | zero =>
            rcases hpre with ⟨hfl, hpb⟩
            have hspec := Nat.rfind_spec hd
            rw [Part.mem_map_iff] at hspec
            obtain ⟨v, hv, hv0⟩ := hspec
            have hvz : v = 0 := of_decide_eq_true hv0
            subst hvz
            simp only [Nat.zero_add] at hv
            set r0 := Function.update r rFl 0
            have hB0 := hBody.2.2 r0 hpb
            have hr0_eq : r0 rA = r rA ∧ r0 rM = r rM := ⟨by simp [r0, rA, rFl], by simp [r0, rM, rFl]⟩
            have hmemB : r0 ∈ (cf.eval (Nat.pair (r0 rA) (r0 rM))).map (fun v =>
                if v = 0 then r0 else Function.update (Function.update r0 rM (r0 rM + 1)) rFl 1) := by
              have h0 : 0 ∈ cf.eval (Nat.pair (r0 rA) (r0 rM)) := by rwa [hr0_eq.1, hr0_eq.2]
              have := Part.mem_map (fun v =>
                if v = 0 then r0 else Function.update (Function.update r0 rM (r0 rM + 1)) rFl 1) h0
              simpa only [↓reduceIte] using this
            obtain ⟨tb, htb, hrunB⟩ := hB0.2 r0 hmemB
            have hs1 := loopProg_step_succ rFl hBody.1 htb (by omega : r rFl ≠ 0)
              (by simpa [r0, hfl] using hrunB)
            have hs2 := loopProg_step_zero rFl body r0 (by simp [r0])
            refine ⟨1 + tb + 1, by omega, ?_⟩
            have hcomb := detStepN_trans (f := minskyStep ⟨loopProg rFl body⟩) hs1
              (by rw [detStepN_one]; exact hs2)
            rw [minskyStepN, hcomb]
            refine congrArg some (MinskyConfig.ext rfl fun j => ?_)
            by_cases hjf : j = rFl
            · subst j; simp [r0]
            · by_cases hjm : j = rM
              · subst j; simp [Function.update_of_ne hjf, r0]
              · simp [Function.update_of_ne hjf, r0]
          | succ d ih =>
            rcases hpre with ⟨hfl, hpb⟩
            have hmin := Nat.rfind_min hd (Nat.zero_lt_succ d)
            have hdom0 : (cf.eval (Nat.pair (r rA) (r rM))).Dom := by
              have hdom := Nat.rfind_dom.mp (Part.dom_iff_mem.mpr ⟨d + 1, hd⟩)
              obtain ⟨k, hk, hlt⟩ := hdom
              by_cases hk0 : k = 0
              · subst hk0
                have h0 : ((cf.eval (Nat.pair (r rA) (0 + r rM))).map (fun v => decide (v = 0))).Dom :=
                  Part.dom_iff_mem.mpr ⟨true, hk⟩
                simpa [part_map_dom] using h0
              · have h0 := hlt (Nat.pos_of_ne_zero hk0)
                simpa [part_map_dom] using h0
            set v0 := (cf.eval (Nat.pair (r rA) (r rM))).get hdom0
            have hv0_ne : v0 ≠ 0 := by
              intro hz
              have htrue : true ∈ (cf.eval (Nat.pair (r rA) (0 + r rM))).map (fun v => decide (v = 0)) := by
                rw [Part.mem_map_iff]
                exact ⟨v0, by simpa using Part.get_mem hdom0, by simp [hz]⟩
              exact Bool.noConfusion (Part.mem_unique hmin htrue)
            set r0 := Function.update r rFl 0
            have hB0 := hBody.2.2 r0 hpb
            have hr0_eq : r0 rA = r rA ∧ r0 rM = r rM := ⟨by simp [r0, rA, rFl], by simp [r0, rM, rFl]⟩
            have hmemB : Function.update (Function.update r0 rM (r0 rM + 1)) rFl 1 ∈
                (cf.eval (Nat.pair (r0 rA) (r0 rM))).map (fun v =>
                  if v = 0 then r0 else Function.update (Function.update r0 rM (r0 rM + 1)) rFl 1) := by
              have hv0' : v0 ∈ cf.eval (Nat.pair (r0 rA) (r0 rM)) := by
                rw [hr0_eq.1, hr0_eq.2]; exact Part.get_mem hdom0
              have := Part.mem_map (fun v =>
                if v = 0 then r0 else Function.update (Function.update r0 rM (r0 rM + 1)) rFl 1) hv0'
              simpa only [hv0_ne, ↓reduceIte] using this
            obtain ⟨tb, htb, hrunB⟩ := hB0.2 _ hmemB
            have hs1 := loopProg_step_succ rFl hBody.1 htb (by omega : r rFl ≠ 0)
              (by simpa [r0, hfl] using hrunB)
            set r1 := Function.update (Function.update r0 rM (r0 rM + 1)) rFl 1
            have hr1_fl : r1 rFl = 1 := by simp [r1]
            have hr1_pb : PreB (Function.update r1 rFl 0) := by
              refine ⟨by simp [r1, rP, rFl, rM, hpb.1], by simp [r1, rTmp, rFl, rM, hpb.2.1],
                by simp, by simp [r1, rCmp, rFl, rM, hpb.2.2.2.1],
                by simp [r1, t1, rFl, rM, hpb.2.2.2.2.1], by simp [r1, t2, rFl, rM, hpb.2.2.2.2.2.1],
                by simp [r1, t3, rFl, rM, hpb.2.2.2.2.2.2.1], fun j hj => by
                  have h1 : j ≠ rFl := fun h => by subst h; simp [rFl] at hj
                  have h2 : j ≠ rM := fun h => by subst h; simp [rM] at hj
                  dsimp only [r1]
                  rw [Function.update_of_ne h1, Function.update_of_ne h1, Function.update_of_ne h2]
                  exact hpb.2.2.2.2.2.2.2 j hj⟩
            have hd' : d ∈ Nat.rfind fun n =>
                (cf.eval (Nat.pair (r1 rA) (n + r1 rM))).map (fun v => decide (v = 0)) := by
              have hr1_am : r1 rA = r rA ∧ r1 rM = r rM + 1 :=
                ⟨by simp [r1, rA, rFl, rM, hr0_eq], by simp [r1, rM, rFl, hr0_eq]⟩
              refine Nat.mem_rfind.mpr ⟨?_, ?_⟩
              · rw [hr1_am.1, hr1_am.2]
                have := Nat.rfind_spec hd
                rwa [show d + (r rM + 1) = d + 1 + r rM by omega]
              · intro k hk
                rw [hr1_am.1, hr1_am.2]
                have := Nat.rfind_min hd (show k + 1 < d + 1 by omega)
                rwa [show k + (r rM + 1) = k + 1 + r rM by omega]
            obtain ⟨t2, ht2, hrun2⟩ := ih r1 ⟨hr1_fl, hr1_pb⟩ hd'
            refine ⟨1 + tb + t2, by omega, ?_⟩
            have hcomb := detStepN_trans (f := minskyStep ⟨loopProg rFl body⟩) hs1 hrun2
            rw [minskyStepN, hcomb]
            refine congrArg some (MinskyConfig.ext rfl fun j => ?_)
            by_cases hjf : j = rFl
            · subst j; simp
            · by_cases hjm : j = rM
              · subst j; simp [Function.update_of_ne hjf, r1, hr0_eq]; omega
              · simp [Function.update_of_ne hjf, Function.update_of_ne hjm, r1, r0]
        refine ⟨⟨?_, fun hd => let ⟨t, _, ht⟩ := hfwd _ (Part.get_mem hd);
          ⟨t, _, ht, by unfold minskyStep; rw [List.getElem?_eq_none le_rfl]⟩⟩, hfwd⟩
        clear hfwd
        rintro ⟨t, ce, hh⟩
        rw [part_map_dom]
        induction t using Nat.strong_induction_on generalizing r ce with
        | h t ih =>
          rcases hpre with ⟨hfl, hpb⟩
          obtain ⟨t₁, mid, ht₁pos, ht₁lt, hrunB, hrem⟩ :=
            loopProg_halts_bwd_succ rFl hBody.1 hBody.2.1 (by omega : r rFl ≠ 0) hh
          set r0 := Function.update r rFl 0
          have hr0_eq : r0 rA = r rA ∧ r0 rM = r rM := ⟨by simp [r0, rA, rFl], by simp [r0, rM, rFl]⟩
          have hr0_sub : Function.update r rFl (r rFl - 1) = r0 := by simp [r0, hfl]
          rw [hr0_sub] at hrunB
          have hB0 := hBody.2.2 r0 hpb
          have hdom0 : (cf.eval (Nat.pair (r rA) (r rM))).Dom := by
            have := hB0.1.mp ⟨t₁, _, hrunB,
              by unfold minskyStep; rw [List.getElem?_eq_none le_rfl]⟩
            rw [part_map_dom, hr0_eq.1, hr0_eq.2] at this; exact this
          set v0 := (cf.eval (Nat.pair (r rA) (r rM))).get hdom0
          have hmid_eq : mid = if v0 = 0 then r0 else Function.update (Function.update r0 rM (r0 rM + 1)) rFl 1 := by
            obtain ⟨t₁', _, ht₁'⟩ :=
              hB0.2 _ (Part.mem_map _ (by simpa [hr0_eq] using Part.get_mem hdom0))
            have ⟨_, heq⟩ := minskyHaltsIn_unique
              ⟨hrunB, by unfold minskyStep; rw [List.getElem?_eq_none le_rfl]⟩
              ⟨ht₁', by unfold minskyStep; rw [List.getElem?_eq_none le_rfl]⟩
            exact congrArg MinskyConfig.regs heq
          by_cases hv0 : v0 = 0
          · dsimp only [rfPart]
            refine Nat.rfind_dom.mpr ⟨0, ?_, fun {k} hk => by omega⟩
            rw [Part.mem_map_iff]
            exact ⟨v0, by simpa using Part.get_mem hdom0, by simp [hv0]⟩
          · simp only [hv0, ↓reduceIte] at hmid_eq
            have hmid_fl : mid rFl = 1 := by rw [hmid_eq]; simp
            have hmid_pb : PreB (Function.update mid rFl 0) := by
              rw [hmid_eq]
              refine ⟨by simp [rP, rFl, rM, hpb.1], by simp [rTmp, rFl, rM, hpb.2.1],
                by simp, by simp [rCmp, rFl, rM, hpb.2.2.2.1],
                by simp [t1, rFl, rM, hpb.2.2.2.2.1], by simp [t2, rFl, rM, hpb.2.2.2.2.2.1],
                by simp [t3, rFl, rM, hpb.2.2.2.2.2.2.1], fun j hj => by
                  have h1 : j ≠ rFl := fun h => by subst h; simp [rFl] at hj
                  have h2 : j ≠ rM := fun h => by subst h; simp [rM] at hj
                  rw [Function.update_of_ne h1, Function.update_of_ne h1, Function.update_of_ne h2]
                  exact hpb.2.2.2.2.2.2.2 j hj⟩
            have hdom_next := ih (t - (1 + t₁)) (by omega) mid ⟨hmid_fl, hmid_pb⟩ ce hrem
            have hmid_am : mid rA = r rA ∧ mid rM = r rM + 1 := by
              rw [hmid_eq]; exact ⟨by simp [rA, rFl, rM, hr0_eq], by simp [rM, rFl, hr0_eq]⟩
            dsimp only [rfPart] at hdom_next ⊢
            obtain ⟨d, hd, hlt⟩ := Nat.rfind_dom.mp hdom_next
            rw [hmid_am.1, hmid_am.2] at hd hlt
            refine Nat.rfind_dom.mpr ⟨d + 1, by rwa [show d + 1 + r rM = d + (r rM + 1) by omega],
              fun {k} hk => ?_⟩
            cases k with
            | zero => simpa [part_map_dom] using hdom0
            | succ k =>
              have := hlt (show k < d by omega)
              rwa [show k + 1 + r rM = k + (r rM + 1) by omega]
      -- Assemble all phases of rfind'
      have hFin := kPartOn_of_runsOn (kRunsOn_of_total (Pre := fun _ => True)
        (kSimulatesTotal_seq
          (kSimulatesTotal_moveAdd (src := rM) (dst := rOut) (fin_mk_ne (by decide)))
          (kSimulatesTotal_clear rA)))
      have hLFin := kPartOn_seq hLoop hFin (fun _ _ _ _ => trivial)
      have hIncL := kPartOn_seq
        (kPartOn_of_runsOn (kRunsOn_of_total (Pre := PreB) (kSimulatesTotal_inc rFl)))
        hLFin
        (fun r hpb r' hr' => by
          rw [Part.mem_some_iff] at hr'; subst hr'
          refine ⟨by simp [hpb.2.2.1], ?_⟩
          have heq : Function.update (Function.update r rFl (r rFl + 1)) rFl 0 = r := by
            funext j; by_cases hj : j = rFl
            · subst j; simp [hpb.2.2.1]
            · simp [Function.update_of_ne hj]
          rwa [heq])
      have hAll := kPartOn_seq
        (⟨hUnp.1, hUnp.2.1, fun r (h : ∀ i : Fin K, i.val ≠ 0 → r i = 0) =>
          hUnp.2.2 r (fun i hi => by
            apply h; fin_cases i <;> simp [eUnp, rIn, rA, rM] at hi ⊢)⟩ : KPartOn pUnp _ _)
        hIncL
        (fun r h r' hr' => by
          rw [Part.mem_map_iff] at hr'; obtain ⟨_, hmem, rfl⟩ := hr'
          rw [Part.mem_some_iff] at hmem; subst hmem
          have hnot : ∀ j : Fin K, j ≠ rIn → j ≠ rA → j ≠ rM →
              (if h' : ∃ i, eUnp i = j then
                Function.update (Function.update (r ∘ eUnp) 1 (Nat.unpair ((r ∘ eUnp) 0)).1) 2
                  (Nat.unpair ((r ∘ eUnp) 0)).2 h'.choose else r j) = 0 := by
            intro j hj0 hjA hjM
            by_cases h' : ∃ i, eUnp i = j
            · simp only [h', ↓reduceDIte]
              have hc1 : h'.choose ≠ 1 := fun heq => hjA (by rw [← h'.choose_spec, heq]; rfl)
              have hc2 : h'.choose ≠ 2 := fun heq => hjM (by rw [← h'.choose_spec, heq]; rfl)
              rw [Function.update_of_ne hc2, Function.update_of_ne hc1]
              exact h _ (fun hv => hj0 (Fin.ext (by rw [← h'.choose_spec]; exact hv)))
            · simp only [h', ↓reduceDIte]
              exact h j (fun hv => hj0 (Fin.ext hv))
          refine ⟨hnot rP (fin_mk_ne (by decide)) (fin_mk_ne (by decide)) (fin_mk_ne (by decide)),
            hnot rTmp (fin_mk_ne (by decide)) (fin_mk_ne (by decide)) (fin_mk_ne (by decide)),
            hnot rFl (fin_mk_ne (by decide)) (fin_mk_ne (by decide)) (fin_mk_ne (by decide)),
            hnot rCmp (fin_mk_ne (by decide)) (fin_mk_ne (by decide)) (fin_mk_ne (by decide)),
            hnot t1 (fin_mk_ne (by decide)) (fin_mk_ne (by decide)) (fin_mk_ne (by decide)),
            hnot t2 (fin_mk_ne (by decide)) (fin_mk_ne (by decide)) (fin_mk_ne (by decide)),
            hnot t3 (fin_mk_ne (by decide)) (fin_mk_ne (by decide)) (fin_mk_ne (by decide)),
            fun j hj => hnot j (fun h' => by subst h'; simp [rIn] at hj)
              (fun h' => by subst h'; simp [rA] at hj)
              (fun h' => by subst h'; simp [rM] at hj)⟩)
      refine ⟨hAll.1, hAll.2.1, fun regs hclean => ?_⟩
      have hs := hAll.2.2 regs hclean
      set rU := fun j => if h' : ∃ i, eUnp i = j then
        Function.update (Function.update (regs ∘ eUnp) 1 (Nat.unpair ((regs ∘ eUnp) 0)).1) 2
          (Nat.unpair ((regs ∘ eUnp) 0)).2 h'.choose else regs j
      have hrU_A : rU rA = (Nat.unpair (regs rIn)).1 := by
        have hex : ∃ i, eUnp i = rA := ⟨1, rfl⟩
        simp only [rU, hex, ↓reduceDIte]
        have hc : hex.choose = 1 := hUnpInj hex.choose_spec
        rw [hc]; simp [eUnp]
      have hrU_M : rU rM = (Nat.unpair (regs rIn)).2 := by
        have hex : ∃ i, eUnp i = rM := ⟨2, rfl⟩
        simp only [rU, hex, ↓reduceDIte]
        have hc : hex.choose = 2 := hUnpInj hex.choose_spec
        rw [hc]; simp [eUnp]
      constructor
      · rw [hs.1]
        change (Part.bind (Part.some rU) _).Dom ↔ _
        simp only [Part.bind_some, Part.bind_dom, Part.map, Part.some_dom, Function.comp_apply,
          exists_prop, and_true]
        rw [Function.update_of_ne (fin_mk_ne (by decide)),
            Function.update_of_ne (fin_mk_ne (by decide)), hrU_A, hrU_M]
        rfl
      · intro y hy
        simp only [Code.eval, Nat.unpaired] at hy
        have hmem_all : Function.update regs rOut y ∈
            (Part.some rU).bind fun r1 =>
              (Part.some (Function.update r1 rFl (r1 rFl + 1))).bind fun r2 =>
                ((rfPart (r2 rA) (r2 rM)).map fun res =>
                  Function.update (Function.update r2 rM res) rFl 0).bind fun r3 =>
                  Part.some (Function.update (Function.update
                    (Function.update r3 rOut (r3 rOut + r3 rM)) rM 0) rA 0) := by
          rw [Part.bind_some, Part.bind_some, Part.mem_bind_iff]
          refine ⟨_, Part.mem_map _ (by
            rw [Function.update_of_ne (fin_mk_ne (by decide)),
                Function.update_of_ne (fin_mk_ne (by decide)), hrU_A, hrU_M]
            exact hy), ?_⟩
          rw [Part.mem_some_iff]
          funext j
          by_cases hjo : j = rOut
          · subst j
            have hno : ¬ ∃ i, eUnp i = rOut := by
              rintro ⟨i, hi⟩; have hv := congrArg Fin.val hi; unfold eUnp at hv
              split_ifs at hv <;> dsimp [rIn, rA, rM, rOut] at hv <;> omega
            simp [rU, hno, rOut, rA, rM, rFl, hclean rOut (by simp [rOut])]
          · by_cases hj0 : j = rIn
            · subst j
              have hex : ∃ i, eUnp i = rIn := ⟨0, rfl⟩
              rw [Function.update_of_ne hjo,
                Function.update_of_ne (fin_mk_ne (by decide) : rIn ≠ rA),
                Function.update_of_ne (fin_mk_ne (by decide) : rIn ≠ rM),
                Function.update_of_ne (fin_mk_ne (by decide) : rIn ≠ rOut),
                Function.update_of_ne (fin_mk_ne (by decide) : rIn ≠ rFl),
                Function.update_of_ne (fin_mk_ne (by decide) : rIn ≠ rM),
                Function.update_of_ne (fin_mk_ne (by decide) : rIn ≠ rFl)]
              dsimp only [rU]
              split_ifs with h'
              · have hc : h'.choose = 0 := hUnpInj (h'.choose_spec.trans (rfl : rIn = eUnp 0))
                rw [hc]; rfl
              · exact absurd hex h'
            · by_cases hja : j = rA
              · subst j; simp [Function.update_of_ne hjo, hclean rA (by simp [rA])]
              · by_cases hjm : j = rM
                · subst j; simp [Function.update_of_ne hjo, Function.update_of_ne hja,
                    hclean rM (by simp [rM])]
                · by_cases hjf : j = rFl
                  · subst j; simp [Function.update_of_ne hjo, Function.update_of_ne hja,
                      Function.update_of_ne hjm, hclean rFl (by simp [rFl])]
                  · simp only [Function.update_of_ne hjo, Function.update_of_ne hja,
                      Function.update_of_ne hjm, Function.update_of_ne hjf]
                    by_cases hex : ∃ i, eUnp i = j
                    · simp only [rU, hex, ↓reduceDIte]
                      have hc1 : hex.choose ≠ 1 := fun h => hja (by rw [← hex.choose_spec, h]; rfl)
                      have hc2 : hex.choose ≠ 2 := fun h => hjm (by rw [← hex.choose_spec, h]; rfl)
                      rw [Function.update_of_ne hc2, Function.update_of_ne hc1]
                      simp only [Function.comp_apply, hex.choose_spec]
                    · simp only [rU, hex, ↓reduceDIte]
        exact hs.2 _ hmem_all⟩

/-- Constructive recursive compiler mapping EVERY `Nat.Partrec.Code` to an equivalent
structured `k`-counter Minsky machine (`CompiledCode c`). -/
def compileCodeToK : (c : Code) → CompiledCode c
  | .zero => compileCodeZero
  | .succ => compileCodeSucc
  | .left => compileCodeLeft
  | .right => compileCodeRight
  | .pair cf cg => compileCodePair (compileCodeToK cf) (compileCodeToK cg)
  | .comp cf cg => compileCodeComp (compileCodeToK cf) (compileCodeToK cg)
  | .prec cf cg => compileCodePrec (compileCodeToK cf) (compileCodeToK cg)
  | .rfind' cf => compileCodeRfind (compileCodeToK cf)

/-- Compile any `Nat.Partrec.Code` directly into a `2`-counter Minsky machine `Minsky2CM`
computing `c.eval` in Minsky's `(0, 2 ^ x, 0) ↦ (pc_end, 2 ^ y, 0)` convention. -/
def compileCodeTo2CM (c : Code) : Minsky2CM :=
  let C := compileCodeToK c
  let r0 : Fin C.k := ⟨0, by have := C.hk; omega⟩
  let r1 : Fin C.k := ⟨1, by have := C.hk; omega⟩
  compileKTo2 ⟨seqProg C.prog (seqProg (clearProg r0) (moveAddProg r1 r0))⟩

/-- Exact specification of `compileCodeTo2CM c`: started at `mkCfg2 0 (2 ^ x) 0`, it halts
iff `(c.eval x).Dom`, and upon halting holds `c_end.regs 0 = 2 ^ y` and `c_end.regs 1 = 0`. -/
theorem compileCodeTo2CM_spec (c : Code) (x : ℕ) :
    (MinskyHaltsFrom (compileCodeTo2CM c) (mkCfg2 0 (2 ^ x) 0) ↔ (c.eval x).Dom) ∧
    (∀ y ∈ c.eval x, ∃ t c_end,
      MinskyHaltsIn (compileCodeTo2CM c) t (mkCfg2 0 (2 ^ x) 0) c_end ∧
        c_end.regs 0 = 2 ^ y ∧ c_end.regs 1 = 0) := by
  let C := compileCodeToK c
  let r0 : Fin C.k := ⟨0, by have := C.hk; omega⟩
  let r1 : Fin C.k := ⟨1, by have := C.hk; omega⟩
  let M_k : MinskyMachine C.k := ⟨seqProg C.prog (seqProg (clearProg r0) (moveAddProg r1 r0))⟩
  have hclean : ∀ i : Fin C.k, i.val ≠ 0 → (initConfig C.k x).regs i = 0 := by
    intro i hi; simp [initConfig, hi]
  have hP0 : KPartOn C.prog (fun r => ∀ i : Fin C.k, i.val ≠ 0 → r i = 0)
      (fun r => (c.eval (r r0)).map (Function.update r r1)) :=
    ⟨C.spec.1, C.spec.2.1, fun r hr =>
      ⟨by rw [part_map_dom]; exact (C.spec.2.2 r hr).1,
       fun r' hmem => by rw [Part.mem_map_iff] at hmem; obtain ⟨y, hy, rfl⟩ := hmem; exact (C.spec.2.2 r hr).2 y hy⟩⟩
  have hPost := kPartOn_of_runsOn (kRunsOn_of_total (Pre := fun _ => True)
    (kSimulatesTotal_seq (kSimulatesTotal_clear r0)
      (kSimulatesTotal_moveAdd (src := r1) (dst := r0)
        (by intro h; have := congrArg Fin.val h; simp [r0, r1] at this))))
  have hSeq := kPartOn_seq hP0 hPost (fun _ _ _ _ => trivial)
  have hinit_enc : encodeKTo2Cfg M_k (initConfig C.k x) = mkCfg2 0 (2 ^ x) 0 := by
    have hpc0 : entryAddr M_k (initConfig C.k x).pc = 0 := by
      simp [initConfig, entryAddr]
    unfold encodeKTo2Cfg
    rw [hpc0, godelEncode_initConfig (by have := C.hk; omega) x]
  have hk2 := minsky_k_to_2_simulation M_k (initConfig C.k x)
  rw [hinit_enc] at hk2
  have hs := hSeq.2.2 (initConfig C.k x).regs hclean
  have hr0x : (initConfig C.k x).regs r0 = x := by simp [initConfig, r0]
  constructor
  · change MinskyHaltsFrom (compileKTo2 M_k) (mkCfg2 0 (2 ^ x) 0) ↔ (c.eval x).Dom
    rw [← hk2.1]
    change MinskyHaltsFrom M_k ⟨0, (initConfig C.k x).regs⟩ ↔ (c.eval x).Dom
    rw [hs.1]
    simp only [Part.bind_dom, part_map_dom, Part.some_dom, hr0x, exists_prop, and_true]
  · intro y hy
    have hmem : (initConfig C.k y).regs ∈
        ((c.eval ((initConfig C.k x).regs r0)).map (Function.update (initConfig C.k x).regs r1)).bind
          fun r' => Part.some (Function.update (Function.update (Function.update r' r0 0) r0
            (Function.update r' r0 0 r0 + Function.update r' r0 0 r1)) r1 0) := by
      rw [Part.mem_bind_iff]
      refine ⟨Function.update (initConfig C.k x).regs r1 y,
        Part.mem_map _ (by rwa [hr0x]), ?_⟩
      rw [Part.mem_some_iff]
      funext j
      by_cases hj1 : j = r1
      · subst j; simp [initConfig, r1]
      · by_cases hj0 : j = r0
        · subst j; simp [initConfig, r0, r1]
        · have hjne0 : j.val ≠ 0 := fun hv => hj0 (Fin.ext hv)
          simp [Function.update_of_ne hj1, Function.update_of_ne hj0, initConfig, hjne0]
    obtain ⟨t_k, _, hrun_k⟩ := hs.2 _ hmem
    have hhalts_k : MinskyHaltsIn M_k t_k (initConfig C.k x) ⟨M_k.prog.length, (initConfig C.k y).regs⟩ :=
      ⟨hrun_k, by unfold minskyStep; rw [List.getElem?_eq_none le_rfl]⟩
    obtain ⟨t2, ht2⟩ := hk2.2.1 t_k _ hhalts_k
    refine ⟨t2, encodeKTo2Cfg M_k ⟨M_k.prog.length, (initConfig C.k y).regs⟩, ht2, ?_, rfl⟩
    unfold encodeKTo2Cfg
    rw [mkCfg2_regs_zero, godelEncode_initConfig (by have := C.hk; omega) y]

/-! ## Section 5: `Primcodable`, Universality & Undecidability (`minsky61_tm_iff_two_counter`) -/

/-- Equivalence encoding `MinskyInstr 2` into `Option ((Bool × ℕ) ⊕ (Bool × ℕ × ℕ))`. -/
def minskyInstr2Equiv : MinskyInstr 2 ≃ Option ((Bool × ℕ) ⊕ (Bool × ℕ × ℕ)) where
  toFun
    | .halt => none
    | .inc r next => some (Sum.inl (r.val == 1, next))
    | .decJump r nz ns => some (Sum.inr (r.val == 1, nz, ns))
  invFun
    | none => .halt
    | some (Sum.inl (b, next)) => .inc (if b then 1 else 0) next
    | some (Sum.inr (b, nz, ns)) => .decJump (if b then 1 else 0) nz ns
  left_inv
    | .halt => rfl
    | .inc r next => by fin_cases r <;> rfl
    | .decJump r nz ns => by fin_cases r <;> rfl
  right_inv
    | none => rfl
    | some (Sum.inl (false, _)) => rfl
    | some (Sum.inl (true, _)) => rfl
    | some (Sum.inr (false, _, _)) => rfl
    | some (Sum.inr (true, _, _)) => rfl

/-- `Primcodable` instance for `MinskyInstr 2`. -/
instance instPrimcodableMinskyInstr2 : Primcodable (MinskyInstr 2) :=
  Primcodable.ofEquiv _ minskyInstr2Equiv

/-- Equivalence between `Minsky2CM` and `List (MinskyInstr 2)`. -/
def minsky2CMEquiv : Minsky2CM ≃ List (MinskyInstr 2) where
  toFun := MinskyMachine.prog
  invFun := MinskyMachine.mk
  left_inv _ := rfl
  right_inv _ := rfl

/-- `Primcodable` instance for `Minsky2CM`. -/
instance instPrimcodableMinsky2CM : Primcodable Minsky2CM :=
  Primcodable.ofEquiv _ minsky2CMEquiv

/-- Equivalence encoding `BTMAction` into `Option (Bool × Bool × ℕ)`. -/
def btmActionEquiv : BTMAction ≃ Option (Bool × Bool × ℕ) where
  toFun
    | .halt => none
    | .step w .left next => some (w, false, next)
    | .step w .right next => some (w, true, next)
  invFun
    | none => .halt
    | some (w, false, next) => .step w .left next
    | some (w, true, next) => .step w .right next
  left_inv
    | .halt => rfl
    | .step _ .left _ => rfl
    | .step _ .right _ => rfl
  right_inv
    | none => rfl
    | some (_, false, _) => rfl
    | some (_, true, _) => rfl

/-- `Primcodable` instance for `BTMAction`. -/
instance instPrimcodableBTMAction : Primcodable BTMAction :=
  Primcodable.ofEquiv _ btmActionEquiv

/-- `Primcodable` instance for `BinaryTM`. -/
instance instPrimcodableBinaryTM : Primcodable BinaryTM :=
  Primcodable.ofEquiv (List (BTMAction × BTMAction))
    ⟨BinaryTM.trans, BinaryTM.mk, fun _ => rfl, fun _ => rfl⟩

/-- Flat `ℕ × ℕ × ℕ` single-step function for `Minsky2CM`, matching `minskyStep` on `mkCfg2`. -/
def minsky2StepRaw (M : Minsky2CM) (s : ℕ × ℕ × ℕ) : Option (ℕ × ℕ × ℕ) :=
  (M.prog[s.1]?).bind fun ins =>
    match minskyInstr2Equiv ins with
    | none => none
    | some (Sum.inl (b, next)) =>
      if b then some (next, s.2.1, s.2.2 + 1) else some (next, s.2.1 + 1, s.2.2)
    | some (Sum.inr (b, nz, ns)) =>
      if b then
        if s.2.2 = 0 then some (nz, s.2.1, 0) else some (ns, s.2.1, s.2.2 - 1)
      else
        if s.2.1 = 0 then some (nz, 0, s.2.2) else some (ns, s.2.1 - 1, s.2.2)

/-- `minsky2StepRaw` agrees identically with `minskyStep` on `mkCfg2`. -/
theorem minsky2StepRaw_eq (M : Minsky2CM) (pc c0 c1 : ℕ) :
    minskyStep M (mkCfg2 pc c0 c1) =
      (minsky2StepRaw M (pc, c0, c1)).map fun s => mkCfg2 s.1 s.2.1 s.2.2 := by
  unfold minsky2StepRaw
  cases h : M.prog[pc]? with
  | none => unfold minskyStep; simp [mkCfg2, h]
  | some ins =>
    cases ins with
    | halt => unfold minskyStep; simp [mkCfg2, h, minskyInstr2Equiv]
    | inc r next =>
      fin_cases r
      · simpa [minskyInstr2Equiv] using minskyStep_inc0 (M := M) (c0 := c0) (c1 := c1) h
      · simpa [minskyInstr2Equiv] using minskyStep_inc1 (M := M) (c0 := c0) (c1 := c1) h
    | decJump r nz ns =>
      fin_cases r
      · cases c0 with
        | zero => simpa [minskyInstr2Equiv] using minskyStep_dec0_zero (M := M) (c1 := c1) h
        | succ k => simpa [minskyInstr2Equiv] using minskyStep_dec0_succ (M := M) (c0 := k) (c1 := c1) h
      · cases c1 with
        | zero => simpa [minskyInstr2Equiv] using minskyStep_dec1_zero (M := M) (c0 := c0) h
        | succ k => simpa [minskyInstr2Equiv] using minskyStep_dec1_succ (M := M) (c0 := c0) (c1 := k) h

/-- Multi-step raw `2`-counter execution. -/
def minsky2StepNRaw (M : Minsky2CM) (t : ℕ) (s : ℕ × ℕ × ℕ) : Option (ℕ × ℕ × ℕ) :=
  detStepN (minsky2StepRaw M) t s

/-- `minsky2StepNRaw` agrees identically with `minskyStepN` on `mkCfg2`. -/
theorem minsky2StepNRaw_eq (M : Minsky2CM) (t pc c0 c1 : ℕ) :
    minskyStepN M t (mkCfg2 pc c0 c1) =
      (minsky2StepNRaw M t (pc, c0, c1)).map fun s => mkCfg2 s.1 s.2.1 s.2.2 := by
  induction t generalizing pc c0 c1 with
  | zero => rfl
  | succ t ih =>
    simp only [minskyStepN, minsky2StepNRaw, detStepN_succ, minsky2StepRaw_eq]
    cases minsky2StepRaw M (pc, c0, c1) with
    | none => rfl
    | some s => exact ih s.1 s.2.1 s.2.2

/-- `minsky2StepRaw` is primitive recursive in `(M, s)`. -/
theorem primrec_minsky2StepRaw : Primrec (fun p : Minsky2CM × (ℕ × ℕ × ℕ) => minsky2StepRaw p.1 p.2) := by
  have hprog : Primrec (fun M : Minsky2CM => M.prog) :=
    Primrec.of_equiv (α := List (MinskyInstr 2)) (e := minsky2CMEquiv)
  have hget : Primrec (fun p : Minsky2CM × (ℕ × ℕ × ℕ) => p.1.prog[p.2.1]?) :=
    Primrec.list_getElem?.comp (hprog.comp Primrec.fst) (Primrec.fst.comp Primrec.snd)
  have heq : Primrec (fun ins : MinskyInstr 2 => minskyInstr2Equiv ins) :=
    Primrec.of_equiv (α := Option ((Bool × ℕ) ⊕ (Bool × ℕ × ℕ))) (e := minskyInstr2Equiv)
  have hbody : Primrec (fun p : (Minsky2CM × (ℕ × ℕ × ℕ)) × ((Bool × ℕ) ⊕ (Bool × ℕ × ℕ)) =>
      @Sum.casesOn (Bool × ℕ) (Bool × ℕ × ℕ) (fun _ => Option (ℕ × ℕ × ℕ)) p.2
        (fun x => some (x.2, if x.1 then p.1.2.2.1 else p.1.2.2.1 + 1,
          if x.1 then p.1.2.2.2 + 1 else p.1.2.2.2))
        (fun x => if x.1 then
          if p.1.2.2.2 = 0 then some (x.2.1, p.1.2.2.1, 0) else some (x.2.2, p.1.2.2.1, p.1.2.2.2 - 1)
        else
          if p.1.2.2.1 = 0 then some (x.2.1, 0, p.1.2.2.2) else some (x.2.2, p.1.2.2.1 - 1, p.1.2.2.2))) := by
    refine Primrec.sumCasesOn Primrec.snd ?_ ?_
    · let P := (Minsky2CM × (ℕ × ℕ × ℕ)) × ((Bool × ℕ) ⊕ (Bool × ℕ × ℕ))
      have hb : Primrec (fun q : P × (Bool × ℕ) => q.2.1) := Primrec.fst.comp Primrec.snd
      have hn : Primrec (fun q : P × (Bool × ℕ) => q.2.2) := Primrec.snd.comp Primrec.snd
      have hc0 : Primrec (fun q : P × (Bool × ℕ) => q.1.1.2.2.1) :=
        Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))
      have hc1 : Primrec (fun q : P × (Bool × ℕ) => q.1.1.2.2.2) :=
        Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))
      exact Primrec.option_some.comp (hn.pair
        ((Primrec.ite (PrimrecPred.comp (Primrec.eq.comp Primrec.id (Primrec.const true)) hb)
          hc0 (Primrec.succ.comp hc0)).pair
         (Primrec.ite (PrimrecPred.comp (Primrec.eq.comp Primrec.id (Primrec.const true)) hb)
          (Primrec.succ.comp hc1) hc1)))
    · let P := (Minsky2CM × (ℕ × ℕ × ℕ)) × ((Bool × ℕ) ⊕ (Bool × ℕ × ℕ))
      have hb : Primrec (fun q : P × (Bool × ℕ × ℕ) => q.2.1) := Primrec.fst.comp Primrec.snd
      have hnz : Primrec (fun q : P × (Bool × ℕ × ℕ) => q.2.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
      have hns : Primrec (fun q : P × (Bool × ℕ × ℕ) => q.2.2.2) := Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
      have hc0 : Primrec (fun q : P × (Bool × ℕ × ℕ) => q.1.1.2.2.1) :=
        Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))
      have hc1 : Primrec (fun q : P × (Bool × ℕ × ℕ) => q.1.1.2.2.2) :=
        Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))
      exact Primrec.ite (PrimrecPred.comp (Primrec.eq.comp Primrec.id (Primrec.const true)) hb)
        (Primrec.ite (PrimrecPred.comp (Primrec.eq.comp Primrec.id (Primrec.const 0)) hc1)
          (Primrec.option_some.comp (hnz.pair (hc0.pair (Primrec.const 0))))
          (Primrec.option_some.comp (hns.pair (hc0.pair (Primrec.pred.comp hc1)))))
        (Primrec.ite (PrimrecPred.comp (Primrec.eq.comp Primrec.id (Primrec.const 0)) hc0)
          (Primrec.option_some.comp (hnz.pair ((Primrec.const 0).pair hc1)))
          (Primrec.option_some.comp (hns.pair ((Primrec.pred.comp hc0).pair hc1))))
  have hraw : Primrec (fun p : Minsky2CM × (ℕ × ℕ × ℕ) =>
      (p.1.prog[p.2.1]?).bind fun ins => (minskyInstr2Equiv ins).bind fun x =>
        @Sum.casesOn (Bool × ℕ) (Bool × ℕ × ℕ) (fun _ => Option (ℕ × ℕ × ℕ)) x
          (fun x => some (x.2, if x.1 then p.2.2.1 else p.2.2.1 + 1,
            if x.1 then p.2.2.2 + 1 else p.2.2.2))
          (fun x => if x.1 then
            if p.2.2.2 = 0 then some (x.2.1, p.2.2.1, 0) else some (x.2.2, p.2.2.1, p.2.2.2 - 1)
          else
            if p.2.2.1 = 0 then some (x.2.1, 0, p.2.2.2) else some (x.2.2, p.2.2.1 - 1, p.2.2.2))) :=
    Primrec.option_bind hget (Primrec.option_bind (heq.comp Primrec.snd)
      (hbody.comp ((Primrec.fst.comp Primrec.fst).pair Primrec.snd)))
  refine hraw.of_eq fun p => ?_
  rcases p with ⟨M, pc, c0, c1⟩
  unfold minsky2StepRaw
  cases M.prog[pc]? with
  | none => rfl
  | some ins =>
    cases ins with
    | halt => rfl
    | inc r next => fin_cases r <;> rfl
    | decJump r nz ns =>
      fin_cases r
      · change (if c0 = 0 then some (nz, 0, c1) else some (ns, c0 - 1, c1)) = _; split_ifs <;> rfl
      · change (if c1 = 0 then some (nz, c0, 0) else some (ns, c0, c1 - 1)) = _; split_ifs <;> rfl

/-- `minsky2StepNRaw` is primitive recursive in `(M, t, s)`. -/
theorem primrec_minsky2StepNRaw :
    Primrec (fun p : (Minsky2CM × (ℕ × ℕ × ℕ)) × ℕ => minsky2StepNRaw p.1.1 p.2 p.1.2) := by
  have hstep : Primrec₂ (fun (a : Minsky2CM × (ℕ × ℕ × ℕ)) (ih : ℕ × Option (ℕ × ℕ × ℕ)) =>
      ih.2.bind (fun s => minsky2StepRaw a.1 s)) :=
    Primrec.option_bind (Primrec.snd.comp Primrec.snd)
      (primrec_minsky2StepRaw.comp ((Primrec.fst.comp (Primrec.fst.comp Primrec.fst)).pair Primrec.snd))
  have hrec := Primrec.nat_rec (Primrec.option_some.comp Primrec.snd) hstep
  refine Primrec.of_eq hrec fun p => ?_
  rcases p with ⟨⟨M, s⟩, t⟩
  induction t generalizing s with
  | zero => rfl
  | succ t ih =>
    have hright : ∀ n (a : ℕ × ℕ × ℕ),
        detStepN (minsky2StepRaw M) (n + 1) a = (detStepN (minsky2StepRaw M) n a).bind (minsky2StepRaw M) := by
      intro n a; rw [detStepN_add]; simp [detStepN_one]
    have hih := ih s
    dsimp only at hih
    change (@Nat.rec (fun _ => Option (ℕ × ℕ × ℕ)) (some s)
      (fun _ o => o.bind (minsky2StepRaw M)) t).bind (minsky2StepRaw M) = _
    rw [hih]; exact (hright t s).symm

/-- Bounded halting checker for `Minsky2CM` returning the halted raw state at exact step `t`. -/
def minsky2HaltAt (M : Minsky2CM) (s : ℕ × ℕ × ℕ) (t : ℕ) : Option (ℕ × ℕ × ℕ) :=
  (minsky2StepNRaw M t s).bind fun s' =>
    match minsky2StepRaw M s' with
    | none => some s'
    | some _ => none

/-- `minsky2HaltAt` is primitive recursive in `((M, s), t)`. -/
theorem primrec_minsky2HaltAt :
    Primrec (fun p : (Minsky2CM × (ℕ × ℕ × ℕ)) × ℕ => minsky2HaltAt p.1.1 p.1.2 p.2) := by
  have hnone : Primrec₂ (fun (_ : ((Minsky2CM × (ℕ × ℕ × ℕ)) × ℕ) × (ℕ × ℕ × ℕ))
      (_ : ℕ × ℕ × ℕ) => (none : Option (ℕ × ℕ × ℕ))) := Primrec₂.const none
  have hcheck : Primrec₂ (fun (p : (Minsky2CM × (ℕ × ℕ × ℕ)) × ℕ) (s' : ℕ × ℕ × ℕ) =>
      match minsky2StepRaw p.1.1 s' with
      | none => some s'
      | some _ => none) :=
    (Primrec.option_casesOn
      (primrec_minsky2StepRaw.comp ((Primrec.fst.comp (Primrec.fst.comp Primrec.fst)).pair Primrec.snd))
      (Primrec.option_some.comp Primrec.snd) hnone).of_eq fun ⟨p, s'⟩ => by
        cases h : minsky2StepRaw p.1.1 s' <;> simp [h]
  exact Primrec.option_bind primrec_minsky2StepNRaw hcheck

/-- `Minsky2CM` computes a partial function `f : ℕ →. ℕ` in Minsky's standard `(0, 2 ^ x, 0)`
input/output convention. -/
def Minsky2Computes (M : Minsky2CM) (f : ℕ →. ℕ) : Prop :=
  ∀ x, (MinskyHaltsFrom M (mkCfg2 0 (2 ^ x) 0) ↔ (f x).Dom) ∧
    (∀ y ∈ f x, ∃ t c_end, MinskyHaltsIn M t (mkCfg2 0 (2 ^ x) 0) c_end ∧
      c_end.regs 0 = 2 ^ y ∧ c_end.regs 1 = 0)

/-- `f : ℕ →. ℕ` is computable by some `2`-counter Minsky machine. -/
def Minsky2ComputableFn (f : ℕ →. ℕ) : Prop := ∃ M : Minsky2CM, Minsky2Computes M f

/-- `S : Set ℕ` is accepted (semi-decided) by some `2`-counter Minsky machine. -/
def Minsky2Acceptable (S : Set ℕ) : Prop :=
  ∃ M : Minsky2CM, ∀ x, MinskyHaltsFrom M (mkCfg2 0 (2 ^ x) 0) ↔ x ∈ S

/-- `BinaryTM` computes a partial function `f : ℕ →. ℕ` in Minsky's unary-counter tape
convention `⟨0, unaryNat (2 ^ x), false, 0⟩ ↦ ⟨q_end, unaryNat (2 ^ y), false, 0⟩`. -/
def BTMComputes (T : BinaryTM) (f : ℕ →. ℕ) : Prop :=
  ∀ x, (BTMHaltsFrom T ⟨0, unaryNat (2 ^ x), false, 0⟩ ↔ (f x).Dom) ∧
    (∀ y ∈ f x, ∃ t c_end, BTMHaltsIn T t ⟨0, unaryNat (2 ^ x), false, 0⟩ c_end ∧
      c_end.leftNum = unaryNat (2 ^ y) ∧ c_end.head = false ∧ c_end.rightNum = 0)

/-- `f : ℕ →. ℕ` is computable by some `BinaryTM`. -/
def BTMComputableFn (f : ℕ →. ℕ) : Prop := ∃ T : BinaryTM, BTMComputes T f

/-- `S : Set ℕ` is accepted (semi-decided) by some `BinaryTM`. -/
def BTMAcceptable (S : Set ℕ) : Prop :=
  ∃ T : BinaryTM, ∀ x, BTMHaltsFrom T ⟨0, unaryNat (2 ^ x), false, 0⟩ ↔ x ∈ S

/-- Every `Minsky2CM`-computable function is `BinaryTM`-computable via `compile2CMToTM`. -/
theorem minsky2Computable_to_btm {f : ℕ →. ℕ} (h : Minsky2ComputableFn f) :
    BTMComputableFn f := by
  obtain ⟨M, hM⟩ := h
  refine ⟨compile2CMToTM M, fun x => ?_⟩
  have hsim := two_counter_to_btm_simulation M (mkCfg2 0 (2 ^ x) 0)
  have hinit : encode2CMToTMCfg M (mkCfg2 0 (2 ^ x) 0) =
      ⟨cm2TMAddr M 0, unaryNat (2 ^ x), false, 0⟩ := rfl
  -- Note: if M.prog is empty, cm2TMAddr M 0 = 0 too!
  have haddr0 : cm2TMAddr M 0 = 0 := by unfold cm2TMAddr; split_ifs <;> simp_all
  rw [haddr0] at hinit
  rw [hinit] at hsim
  refine ⟨hsim.1.symm.trans (hM x).1, fun y hy => ?_⟩
  obtain ⟨t, c_end, hh, hc0, hc1⟩ := (hM x).2 y hy
  obtain ⟨tT, htT⟩ := hsim.2.1 t c_end hh
  exact ⟨tT, encode2CMToTMCfg M c_end, htT, by simp [encode2CMToTMCfg, hc0], rfl,
    by simp [encode2CMToTMCfg, hc1]⟩

/-- Injectivity of `y ↦ 2 ^ unaryNat (2 ^ y)`. -/
theorem pow_unaryNat_pow_injective : Function.Injective (fun y : ℕ => 2 ^ unaryNat (2 ^ y)) := by
  intro y₁ y₂ h
  have h1 : unaryNat (2 ^ y₁) = unaryNat (2 ^ y₂) :=
    Nat.pow_right_injective (by omega : 2 ≤ 2) h
  unfold unaryNat at h1
  have h2 : 2 ^ y₁ = 2 ^ y₂ := by
    have p1 : 1 ≤ 2 ^ (2 ^ y₁) := Nat.one_le_two_pow
    have p2 : 1 ≤ 2 ^ (2 ^ y₂) := Nat.one_le_two_pow
    have : 2 ^ (2 ^ y₁) = 2 ^ (2 ^ y₂) := by omega
    exact Nat.pow_right_injective (by omega : 2 ≤ 2) this
  exact Nat.pow_right_injective (by omega : 2 ≤ 2) h2

/-- Primitive recursiveness of `n ↦ 2 ^ n`. -/
private theorem primrec_two_pow : Primrec (fun n : ℕ => 2 ^ n) :=
  (Primrec.nat_rec₁ (1 : ℕ) (Primrec.nat_double.comp Primrec.snd).to₂).of_eq fun n => by
    induction n with
    | zero => rfl
    | succ n ih =>
      change 2 * Nat.rec 1 (fun _ a => 2 * a) n = 2 ^ (n + 1)
      rw [ih, Nat.pow_succ, Nat.mul_comm]

/-- Every `BinaryTM`-computable function is `Nat.Partrec` (via `compileTMTo2CM` + `minsky2HaltAt`). -/
theorem btmComputable_to_partrec {f : ℕ →. ℕ} (h : BTMComputableFn f) : Nat.Partrec f := by
  obtain ⟨T, hT⟩ := h
  let M := compileTMTo2CM T
  have hpow : Primrec (fun x : ℕ => 2 ^ x) := primrec_two_pow
  have hinit0 : Primrec (fun x : ℕ => 2 ^ unaryNat (2 ^ x)) :=
    hpow.comp (Primrec.pred.comp (hpow.comp hpow))
  let pc0 := entryAddr (compileTMTo3CM T) (tm3Addr T 0 false)
  have hhalt_pr : Primrec (fun p : ℕ × ℕ => minsky2HaltAt M (pc0, 2 ^ unaryNat (2 ^ p.1), 0) p.2) :=
    primrec_minsky2HaltAt.comp
      ((((Primrec.const M).pair
          ((Primrec.const pc0).pair ((hinit0.comp Primrec.fst).pair (Primrec.const 0))))).pair
        Primrec.snd)
  have hsearch : Partrec (fun x : ℕ => Nat.rfindOpt fun t =>
      minsky2HaltAt M (pc0, 2 ^ unaryNat (2 ^ x), 0) t) :=
    Partrec.rfindOpt hhalt_pr.to_comp
  have hdec : Partrec (fun c0 : ℕ => Nat.rfind fun y =>
      Part.some (decide (c0 = 2 ^ unaryNat (2 ^ y)))) :=
    Partrec.rfind (PrimrecPred.decide (Primrec.eq.comp Primrec.fst (hinit0.comp Primrec.snd))).to_comp
  have hcomp : Partrec (fun x : ℕ => (Nat.rfindOpt fun t =>
      minsky2HaltAt M (pc0, 2 ^ unaryNat (2 ^ x), 0) t).bind fun s =>
        Nat.rfind fun y => Part.some (decide (s.2.1 = 2 ^ unaryNat (2 ^ y)))) :=
    hsearch.bind (hdec.comp (Computable.fst.comp (Computable.snd.comp Computable.snd)))
  refine (Partrec.nat_iff.mp hcomp).of_eq fun x => ?_
  ext y
  have hsim := btm_to_two_counter_simulation T ⟨0, unaryNat (2 ^ x), false, 0⟩
  have henc0 : encodeBTMTo2Cfg T ⟨0, unaryNat (2 ^ x), false, 0⟩ =
      mkCfg2 pc0 (2 ^ unaryNat (2 ^ x)) 0 := by
    refine MinskyConfig.ext rfl fun r => ?_
    fin_cases r
    · change (encodeBTMTo2Cfg T _).regs 0 = (mkCfg2 pc0 (2 ^ unaryNat (2 ^ x)) 0).regs 0
      rw [encodeBTMTo2Cfg_regs_zero]; simp [mkCfg2]
    · rfl
  rw [henc0] at hsim
  simp only [Part.mem_bind_iff]
  constructor
  · rintro ⟨s, hs, hy⟩
    obtain ⟨t, ht⟩ := Nat.rfindOpt_spec hs
    unfold minsky2HaltAt at ht
    cases hrun : minsky2StepNRaw M t (pc0, 2 ^ unaryNat (2 ^ x), 0) with
    | none => rw [hrun] at ht; cases ht
    | some s' =>
      rw [hrun, Option.bind_some] at ht
      cases hst : minsky2StepRaw M s' with
      | some _ => rw [hst] at ht; cases ht
      | none =>
        rw [hst] at ht; dsimp only at ht; rw [Option.mem_some_iff] at ht; subst s'
        have hh2 : MinskyHaltsIn M t (mkCfg2 pc0 (2 ^ unaryNat (2 ^ x)) 0)
            (mkCfg2 s.1 s.2.1 s.2.2) :=
          ⟨by change minskyStepN M t _ = _; rw [minsky2StepNRaw_eq, hrun]; rfl,
           by rw [minsky2StepRaw_eq, hst]; rfl⟩
        have hdom : (f x).Dom := (hT x).1.mp (hsim.2.1.mpr ⟨t, _, hh2⟩)
        obtain ⟨tT, b_end, hhT, hL, hH, hR⟩ := (hT x).2 _ (Part.get_mem hdom)
        obtain ⟨t2', hh2'⟩ := hsim.2.2.1 tT b_end hhT
        have ⟨_, heq⟩ := minskyHaltsIn_unique hh2 hh2'
        have hs_c0 : s.2.1 = 2 ^ unaryNat (2 ^ ((f x).get hdom)) := by
          have := congrArg (fun c : Minsky2Config => c.regs 0) heq
          simp only [mkCfg2_regs_zero, encodeBTMTo2Cfg_regs_zero, hL, hR, pow_zero, mul_one] at this
          exact this
        have hspec := of_decide_eq_true (Part.mem_some_iff.mp (Nat.rfind_spec hy)).symm
        rw [hs_c0] at hspec
        have hyeq : (f x).get hdom = y := pow_unaryNat_pow_injective hspec
        rw [← hyeq]
        exact Part.get_mem hdom
  · intro hy
    obtain ⟨tT, b_end, hhT, hL, _, hR⟩ := (hT x).2 y hy
    obtain ⟨t2, hh2⟩ := hsim.2.2.1 tT b_end hhT
    have hrun := hh2.1; have hnone := hh2.2
    change minskyStepN M t2 (mkCfg2 pc0 (2 ^ unaryNat (2 ^ x)) 0) = _ at hrun
    rw [minsky2StepNRaw_eq] at hrun
    cases hraw : minsky2StepNRaw M t2 (pc0, 2 ^ unaryNat (2 ^ x), 0) with
    | none => rw [hraw] at hrun; cases hrun
    | some s =>
      rw [hraw, Option.map_some, Option.some.injEq] at hrun
      have hst : minsky2StepRaw M s = none := by
        rw [← hrun, minsky2StepRaw_eq] at hnone
        cases h' : minsky2StepRaw M s with
        | none => rfl
        | some _ => rw [h'] at hnone; cases hnone
      have hsc0 : s.2.1 = 2 ^ unaryNat (2 ^ y) := by
        have := congrArg (fun c : Minsky2Config => c.regs 0) hrun
        simp only [mkCfg2_regs_zero, encodeBTMTo2Cfg_regs_zero, hL, hR, pow_zero, mul_one] at this
        exact this
      have hopt : s ∈ Nat.rfindOpt fun t => minsky2HaltAt M (pc0, 2 ^ unaryNat (2 ^ x), 0) t := by
        have hdom_opt : (Nat.rfindOpt fun t =>
            minsky2HaltAt M (pc0, 2 ^ unaryNat (2 ^ x), 0) t).Dom := by
          rw [Nat.rfindOpt_dom]
          exact ⟨t2, s, by simp [minsky2HaltAt, hraw, hst]⟩
        set s0 := (Nat.rfindOpt fun t =>
            minsky2HaltAt M (pc0, 2 ^ unaryNat (2 ^ x), 0) t).get hdom_opt
        have hs0_spec := Nat.rfindOpt_spec (Part.get_mem hdom_opt)
        obtain ⟨t0, ht0⟩ := hs0_spec
        unfold minsky2HaltAt at ht0
        cases hr0 : minsky2StepNRaw M t0 (pc0, 2 ^ unaryNat (2 ^ x), 0) with
        | none => rw [hr0] at ht0; cases ht0
        | some s0' =>
          rw [hr0, Option.bind_some] at ht0
          cases hst0 : minsky2StepRaw M s0' with
          | some _ => rw [hst0] at ht0; cases ht0
          | none =>
            rw [hst0] at ht0; dsimp only at ht0; rw [Option.mem_some_iff] at ht0; subst s0'
            have hst0' : minsky2StepRaw M (s0.1, s0.2.1, s0.2.2) = none := hst0
            have hh0 : MinskyHaltsIn M t0 (mkCfg2 pc0 (2 ^ unaryNat (2 ^ x)) 0)
                (mkCfg2 s0.1 s0.2.1 s0.2.2) :=
              ⟨by change minskyStepN M t0 _ = _; rw [minsky2StepNRaw_eq, hr0]; rfl,
               by rw [minsky2StepRaw_eq, hst0']; rfl⟩
            have hh_s : MinskyHaltsIn M t2 (mkCfg2 pc0 (2 ^ unaryNat (2 ^ x)) 0)
                (mkCfg2 s.1 s.2.1 s.2.2) :=
              ⟨by change minskyStepN M t2 _ = _; rw [minsky2StepNRaw_eq, hraw]; rfl,
               by rw [minsky2StepRaw_eq, hst]; rfl⟩
            have ⟨_, heq⟩ := minskyHaltsIn_unique hh0 hh_s
            have hs0eq : s0 = s := by
              have hpc : s0.1 = s.1 := congrArg MinskyConfig.pc heq
              have h0 : s0.2.1 = s.2.1 := congrArg (fun c : Minsky2Config => c.regs 0) heq
              have h1 : s0.2.2 = s.2.2 := congrArg (fun c : Minsky2Config => c.regs 1) heq
              exact Prod.ext hpc (Prod.ext h0 h1)
            rw [← hs0eq]
            exact Part.get_mem hdom_opt
      refine ⟨s, hopt, ?_⟩
      refine Nat.mem_rfind.mpr ⟨by simp [hsc0], fun {k} hk => ?_⟩
      refine Part.mem_some_iff.mpr (Eq.symm (decide_eq_false fun heq => ?_))
      rw [hsc0] at heq
      have := pow_unaryNat_pow_injective heq
      omega

/-- Every `Nat.Partrec` partial function is `Minsky2CM`-computable. -/
theorem partrec_to_minsky2Computable {f : ℕ →. ℕ} (hf : Nat.Partrec f) :
    Minsky2ComputableFn f := by
  obtain ⟨c, rfl⟩ := Code.exists_code.mp hf
  exact ⟨compileCodeTo2CM c, fun x => compileCodeTo2CM_spec c x⟩

/-- Every `REPred` set is `Minsky2CM`-acceptable. -/
theorem rePred_to_minsky2Acceptable {S : Set ℕ} (hS : REPred S) : Minsky2Acceptable S := by
  have hf : Partrec (fun x : ℕ => (Part.assert (x ∈ S) fun _ => Part.some ()).map fun _ => (0 : ℕ)) :=
    Partrec.map hS (Computable.const (0 : ℕ)).to₂
  obtain ⟨c, hc⟩ := Code.exists_code.mp (Partrec.nat_iff.mp hf)
  refine ⟨compileCodeTo2CM c, fun x => ?_⟩
  rw [(compileCodeTo2CM_spec c x).1]
  have hfx := congrFun hc x
  rw [hfx]
  change (Part.assert (x ∈ S) fun _ => Part.some ()).Dom ↔ x ∈ S
  exact ⟨fun h => h.1, fun h => ⟨h, trivial⟩⟩

/-- Every `Minsky2CM`-acceptable set is `BinaryTM`-acceptable via `compile2CMToTM`. -/
theorem minsky2Acceptable_to_btm {S : Set ℕ} (hS : Minsky2Acceptable S) : BTMAcceptable S := by
  obtain ⟨M, hM⟩ := hS
  refine ⟨compile2CMToTM M, fun x => ?_⟩
  have hsim := two_counter_to_btm_simulation M (mkCfg2 0 (2 ^ x) 0)
  have haddr0 : cm2TMAddr M 0 = 0 := by unfold cm2TMAddr; split_ifs <;> simp_all
  have hinit : encode2CMToTMCfg M (mkCfg2 0 (2 ^ x) 0) =
      ⟨0, unaryNat (2 ^ x), false, 0⟩ := by
    show (⟨cm2TMAddr M 0, unaryNat (2 ^ x), false, unaryNat 0⟩ : BTMConfig) = _
    rw [haddr0]; rfl
  rw [hinit] at hsim
  exact hsim.1.symm.trans (hM x)

/-- Every `BinaryTM`-acceptable set is `REPred`. -/
theorem btmAcceptable_to_rePred {S : Set ℕ} (hS : BTMAcceptable S) : REPred S := by
  obtain ⟨T, hT⟩ := hS
  let M := compileTMTo2CM T
  have hpow : Primrec (fun x : ℕ => 2 ^ x) := primrec_two_pow
  have hinit0 : Primrec (fun x : ℕ => 2 ^ unaryNat (2 ^ x)) :=
    hpow.comp (Primrec.pred.comp (hpow.comp hpow))
  let pc0 := entryAddr (compileTMTo3CM T) (tm3Addr T 0 false)
  have hhalt_pr : Primrec (fun p : ℕ × ℕ => minsky2HaltAt M (pc0, 2 ^ unaryNat (2 ^ p.1), 0) p.2) :=
    primrec_minsky2HaltAt.comp
      ((((Primrec.const M).pair
          ((Primrec.const pc0).pair ((hinit0.comp Primrec.fst).pair (Primrec.const 0))))).pair
        Primrec.snd)
  have hsearch : Partrec (fun x : ℕ => Nat.rfindOpt fun t =>
      minsky2HaltAt M (pc0, 2 ^ unaryNat (2 ^ x), 0) t) :=
    Partrec.rfindOpt hhalt_pr.to_comp
  refine hsearch.dom_re.of_eq fun x => ?_
  change (Nat.rfindOpt fun t => minsky2HaltAt M (pc0, 2 ^ unaryNat (2 ^ x), 0) t).Dom ↔ x ∈ S
  rw [← hT x, Nat.rfindOpt_dom]
  have hsim := (btm_to_two_counter_simulation T ⟨0, unaryNat (2 ^ x), false, 0⟩).2.1
  have henc0 : encodeBTMTo2Cfg T ⟨0, unaryNat (2 ^ x), false, 0⟩ =
      mkCfg2 pc0 (2 ^ unaryNat (2 ^ x)) 0 := by
    refine MinskyConfig.ext rfl fun r => ?_
    fin_cases r
    · change (encodeBTMTo2Cfg T _).regs 0 = (mkCfg2 pc0 (2 ^ unaryNat (2 ^ x)) 0).regs 0
      rw [encodeBTMTo2Cfg_regs_zero]; simp [mkCfg2]
    · rfl
  rw [henc0] at hsim
  rw [hsim]
  constructor
  · rintro ⟨t, s, hs⟩
    unfold minsky2HaltAt at hs
    cases hrun : minsky2StepNRaw M t (pc0, 2 ^ unaryNat (2 ^ x), 0) with
    | none => rw [hrun] at hs; cases hs
    | some s' =>
      rw [hrun, Option.bind_some] at hs
      cases hst : minsky2StepRaw M s' with
      | some _ => rw [hst] at hs; cases hs
      | none =>
        rw [hst] at hs; dsimp only at hs; rw [Option.mem_some_iff] at hs; subst s'
        exact ⟨t, mkCfg2 s.1 s.2.1 s.2.2,
          by change minskyStepN M t _ = _; rw [minsky2StepNRaw_eq, hrun]; rfl,
          by rw [minsky2StepRaw_eq, hst]; rfl⟩
  · rintro ⟨t, ce, hrun, hnone⟩
    change minskyStepN M t _ = _ at hrun
    rw [minsky2StepNRaw_eq] at hrun
    cases hraw : minsky2StepNRaw M t (pc0, 2 ^ unaryNat (2 ^ x), 0) with
    | none => rw [hraw] at hrun; cases hrun
    | some s =>
      rw [hraw, Option.map_some, Option.some.injEq] at hrun; subst hrun
      rw [minsky2StepRaw_eq] at hnone
      have hst : minsky2StepRaw M s = none := by
        cases h' : minsky2StepRaw M s with
        | none => rfl
        | some _ => rw [h'] at hnone; cases hnone
      exact ⟨t, s, by simp [minsky2HaltAt, hraw, hst]⟩

/-- Prepend `n` `inc0` instructions to a `Minsky2CM` (shifting its jump targets by `n`). -/
def prependInc0 (n : ℕ) (M : Minsky2CM) : Minsky2CM :=
  ⟨(List.range n).map (fun i => inc0 (i + 1)) ++ shiftProg n M.prog⟩

/-- `prependInc0 n M` started at `(0, 0, 0)` halts iff `M` halts from `(0, n, 0)`. -/
theorem halts_prependInc0_iff (n : ℕ) (M : Minsky2CM) :
    MinskyHaltsFrom (prependInc0 n M) (mkCfg2 0 0 0) ↔ MinskyHaltsFrom M (mkCfg2 0 n 0) := by
  have hpref : minskyStepN (prependInc0 n M) n (mkCfg2 0 0 0) = some (mkCfg2 n n 0) := by
    have hgen : ∀ k (hk : k ≤ n),
        minskyStepN (prependInc0 n M) k (mkCfg2 0 0 0) = some (mkCfg2 k k 0) := by
      intro k hk
      induction k with
      | zero => rfl
      | succ k ih =>
        have hstep : minskyStep (prependInc0 n M) (mkCfg2 k k 0) = some (mkCfg2 (k + 1) (k + 1) 0) := by
          apply minskyStep_inc0
          unfold prependInc0
          rw [List.getElem?_append_left (by simp; omega), List.getElem?_map,
            List.getElem?_range (by omega)]
          rfl
        have hcomb := detStepN_trans (f := minskyStep (prependInc0 n M)) (ih (by omega))
          (by rw [detStepN_one]; exact hstep)
        simpa [minskyStepN] using hcomb
    exact hgen n le_rfl
  have hshift_sim : ∀ (c : Minsky2Config),
      MinskyHaltsFrom M c ↔ MinskyHaltsFrom (prependInc0 n M) ⟨n + c.pc, c.regs⟩ := by
    apply det_lockstep_halts_iff (minskyStep M) (minskyStep (prependInc0 n M))
      (fun c => ⟨n + c.pc, c.regs⟩)
    · intro c hnone
      refine ⟨0, ⟨n + c.pc, c.regs⟩, rfl, ?_⟩
      unfold minskyStep at hnone ⊢
      have hget : (prependInc0 n M).prog[n + c.pc]? = (M.prog[c.pc]?).map (shiftInstr n) := by
        unfold prependInc0 shiftProg
        rw [List.getElem?_append_right (by simp), List.length_map, List.length_range,
          Nat.add_sub_cancel_left, List.getElem?_map]
      dsimp only
      rw [hget]
      cases hpc : M.prog[c.pc]? with
      | none => rfl
      | some ins =>
        rw [hpc] at hnone
        cases ins with
        | halt => rfl
        | inc _ _ => cases hnone
        | decJump _ _ _ => dsimp only at hnone; split_ifs at hnone
    · intro c c' hs
      refine ⟨1, by omega, ?_⟩
      rw [detStepN_one]
      have hget : (prependInc0 n M).prog[n + c.pc]? = (M.prog[c.pc]?).map (shiftInstr n) := by
        unfold prependInc0 shiftProg
        rw [List.getElem?_append_right (by simp), List.length_map, List.length_range,
          Nat.add_sub_cancel_left, List.getElem?_map]
      unfold minskyStep at hs ⊢
      dsimp only
      rw [hget]
      cases hpc : M.prog[c.pc]? with
      | none => rw [hpc] at hs; cases hs
      | some ins =>
        rw [hpc] at hs
        cases ins with
        | halt => cases hs
        | inc r next => cases hs; rfl
        | decJump r nz ns =>
          dsimp only [Option.map, shiftInstr] at hs ⊢
          split_ifs at hs ⊢ <;> (cases hs; rfl)
  rw [hshift_sim (mkCfg2 0 n 0)]
  have hcfg : (⟨n + (mkCfg2 0 n 0).pc, (mkCfg2 0 n 0).regs⟩ : Minsky2Config) = mkCfg2 n n 0 := rfl
  rw [hcfg]
  constructor
  · rintro ⟨t, ce, hh⟩
    have hle := le_of_detStepN_some_of_haltsIn hpref hh
    refine ⟨t - n, ce, ?_, hh.2⟩
    have hadd : detStepN (minskyStep (prependInc0 n M)) (n + (t - n)) (mkCfg2 0 0 0) = some ce := by
      rw [Nat.add_sub_of_le hle]; exact hh.1
    rw [detStepN_add] at hadd
    change (minskyStepN (prependInc0 n M) n (mkCfg2 0 0 0)).bind _ = some ce at hadd
    rw [hpref, Option.bind_some] at hadd
    exact hadd
  · rintro ⟨t, ce, hrun, hnone⟩
    exact ⟨n + t, ce, detStepN_trans (f := minskyStep (prependInc0 n M)) hpref hrun, hnone⟩

/-- **Existence of a Universal `2`-Counter Minsky Machine:**
There exists a single fixed `Minsky2CM` `U` such that for every `Nat.Partrec.Code` `c`,
`U` halts from `(0, 2 ^ encode c, 0)` iff `(c.eval 0).Dom`. -/
theorem exists_universal_two_counter :
    ∃ U : Minsky2CM, ∀ c : Code,
      MinskyHaltsFrom U (mkCfg2 0 (2 ^ encode c) 0) ↔ (c.eval 0).Dom := by
  have hUpart : Nat.Partrec (fun e : ℕ => (ofNat Code e).eval 0) :=
    Partrec.nat_iff.mp (Code.eval_part.comp (Computable.ofNat Code) (Computable.const 0))
  obtain ⟨cU, hcU⟩ := Code.exists_code.mp hUpart
  refine ⟨compileCodeTo2CM cU, fun c => ?_⟩
  have hspec := (compileCodeTo2CM_spec cU (encode c)).1
  have heq : cU.eval (encode c) = c.eval 0 := by
    have := congrFun hcU (encode c)
    simpa [ofNat_encode] using this
  rwa [heq] at hspec

/-- The blank-input `2`-counter Minsky Halting Problem (`TwoCounterHalting : Set Minsky2CM`):
the set of `2`-counter machines that halt starting from `(pc = 0, c0 = 0, c1 = 0)`. -/
def TwoCounterHalting : Set Minsky2CM :=
  { M : Minsky2CM | MinskyHaltsFrom M (mkCfg2 0 0 0) }

/-- `TwoCounterHalting` is recursively enumerable (`REPred TwoCounterHalting`). -/
theorem twoCounterHalting_re : REPred TwoCounterHalting := by
  have hHalt : Primrec (fun p : Minsky2CM × ℕ => minsky2HaltAt p.1 (0, 0, 0) p.2) :=
    primrec_minsky2HaltAt.comp ((Primrec.fst.pair (Primrec.const (0, 0, 0))).pair Primrec.snd)
  have hSearch : Partrec (fun M : Minsky2CM => Nat.rfindOpt fun t => minsky2HaltAt M (0, 0, 0) t) :=
    Partrec.rfindOpt hHalt.to_comp
  refine hSearch.dom_re.of_eq fun M => ?_
  rw [Nat.rfindOpt_dom]
  constructor
  · rintro ⟨t, s, hs⟩
    unfold minsky2HaltAt at hs
    cases hrun : minsky2StepNRaw M t (0, 0, 0) with
    | none => rw [hrun] at hs; cases hs
    | some s' =>
      rw [hrun, Option.bind_some] at hs
      cases hst : minsky2StepRaw M s' with
      | some _ => rw [hst] at hs; cases hs
      | none =>
        rw [hst] at hs; cases hs
        refine ⟨t, mkCfg2 s.1 s.2.1 s.2.2, ?_, ?_⟩
        · change minskyStepN M t (mkCfg2 0 0 0) = some (mkCfg2 s.1 s.2.1 s.2.2)
          rw [minsky2StepNRaw_eq, hrun]; rfl
        · rw [minsky2StepRaw_eq, hst]; rfl
  · rintro ⟨t, c_end, hrun, hnone⟩
    change minskyStepN M t (mkCfg2 0 0 0) = some c_end at hrun
    rw [minsky2StepNRaw_eq] at hrun
    cases hraw : minsky2StepNRaw M t (0, 0, 0) with
    | none => rw [hraw] at hrun; cases hrun
    | some s =>
      rw [hraw, Option.map_some, Option.some.injEq] at hrun
      subst hrun
      rw [minsky2StepRaw_eq] at hnone
      have hst : minsky2StepRaw M s = none := by
        cases h' : minsky2StepRaw M s with
        | none => rfl
        | some _ => rw [h'] at hnone; cases hnone
      exact ⟨t, s, by simp [minsky2HaltAt, hraw, hst]⟩

/-- `prependInc0 n M` is primitive recursive in `n` for any fixed `M : Minsky2CM`. -/
theorem primrec_prependInc0_fixed (M : Minsky2CM) :
    Primrec (fun n : ℕ => prependInc0 n M) := by
  have hshift : Primrec (fun n : ℕ => shiftProg n M.prog) := by
    have hsi : Primrec₂ (fun (n : ℕ) (ins : MinskyInstr 2) => shiftInstr n ins) := by
      have heq : Primrec (fun ins : MinskyInstr 2 => minskyInstr2Equiv ins) :=
        Primrec.of_equiv (α := Option ((Bool × ℕ) ⊕ (Bool × ℕ × ℕ))) (e := minskyInstr2Equiv)
      have hinv : Primrec (fun x : Option ((Bool × ℕ) ⊕ (Bool × ℕ × ℕ)) => minskyInstr2Equiv.symm x) :=
        Primrec.of_equiv_symm (α := Option ((Bool × ℕ) ⊕ (Bool × ℕ × ℕ))) (e := minskyInstr2Equiv)
      have hbody : Primrec (fun p : (ℕ × MinskyInstr 2) × ((Bool × ℕ) ⊕ (Bool × ℕ × ℕ)) =>
          @Sum.casesOn (Bool × ℕ) (Bool × ℕ × ℕ) (fun _ => (Bool × ℕ) ⊕ (Bool × ℕ × ℕ)) p.2
            (fun x => Sum.inl (x.1, p.1.1 + x.2))
            (fun x => Sum.inr (x.1, p.1.1 + x.2.1, p.1.1 + x.2.2))) := by
        refine Primrec.sumCasesOn Primrec.snd ?_ ?_
        · exact Primrec.sumInl.comp ((Primrec.fst.comp Primrec.snd).pair
            (Primrec.nat_add.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
              (Primrec.snd.comp Primrec.snd)))
        · exact Primrec.sumInr.comp ((Primrec.fst.comp Primrec.snd).pair
            ((Primrec.nat_add.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
              (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))).pair
            (Primrec.nat_add.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
              (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))))
      have hraw : Primrec (fun p : ℕ × MinskyInstr 2 =>
          minskyInstr2Equiv.symm ((minskyInstr2Equiv p.2).map fun x =>
            @Sum.casesOn (Bool × ℕ) (Bool × ℕ × ℕ) (fun _ => (Bool × ℕ) ⊕ (Bool × ℕ × ℕ)) x
              (fun x => Sum.inl (x.1, p.1 + x.2))
              (fun x => Sum.inr (x.1, p.1 + x.2.1, p.1 + x.2.2)))) :=
        hinv.comp (Primrec.option_map (heq.comp Primrec.snd) hbody)
      refine hraw.of_eq fun p => ?_
      rcases p with ⟨n, ins⟩
      cases ins with
      | halt => rfl
      | inc r next => fin_cases r <;> rfl
      | decJump r nz ns => fin_cases r <;> rfl
    suffices ∀ l : List (MinskyInstr 2), Primrec (fun n : ℕ => l.map (shiftInstr n)) from this M.prog
    intro l
    induction l with
    | nil => exact Primrec.const []
    | cons ins rest ih =>
      exact Primrec.list_cons.comp (hsi.comp Primrec.id (Primrec.const ins)) ih
  have hpref : Primrec (fun n : ℕ => (List.range n).map (fun i => inc0 (i + 1))) := by
    have hinc : Primrec (fun i : ℕ => inc0 (i + 1)) := by
      have hinv : Primrec (fun x : Option ((Bool × ℕ) ⊕ (Bool × ℕ × ℕ)) => minskyInstr2Equiv.symm x) :=
        Primrec.of_equiv_symm (α := Option ((Bool × ℕ) ⊕ (Bool × ℕ × ℕ))) (e := minskyInstr2Equiv)
      exact hinv.comp (Primrec.option_some.comp (Primrec.sumInl.comp
        ((Primrec.const false).pair Primrec.succ)))
    have hrec : Primrec (fun n : ℕ => (List.range n).map (fun i => inc0 (i + 1))) := by
      have hstep : Primrec₂ (fun (i : ℕ) (acc : List (MinskyInstr 2)) =>
          acc ++ [inc0 (i + 1)]) :=
        Primrec.list_append.comp Primrec.snd
          (Primrec.list_cons.comp (hinc.comp Primrec.fst) (Primrec.const []))
      refine (Primrec.nat_rec₁ ([] : List (MinskyInstr 2)) hstep).of_eq fun n => ?_
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [List.range_succ, List.map_append, List.map_singleton, ← ih]
    exact hrec
  have hmk : Primrec (fun l : List (MinskyInstr 2) => (⟨l⟩ : Minsky2CM)) :=
    Primrec.of_equiv_symm (α := List (MinskyInstr 2)) (e := minsky2CMEquiv)
  exact hmk.comp (Primrec.list_append.comp hpref hshift)

/-- **Minsky (1961) `2`-Counter Halting Problem Undecidability:**
`TwoCounterHalting` is undecidable (`¬ ComputablePred TwoCounterHalting`) and its complement
is not recursively enumerable (`¬ REPred TwoCounterHaltingᶜ`). -/
theorem twoCounterHalting_undecidable :
    REPred TwoCounterHalting ∧ ¬ REPred TwoCounterHaltingᶜ ∧
      ¬ ComputablePred TwoCounterHalting := by
  have hnotcomp : ¬ ComputablePred TwoCounterHalting := by
    intro hcomp
    obtain ⟨U, hU⟩ := exists_universal_two_counter
    have hpow : Primrec (fun c : Code => 2 ^ encode c) :=
      primrec_two_pow.comp Primrec.encode
    have hred : Computable (fun c : Code => prependInc0 (2 ^ encode c) U) :=
      ((primrec_prependInc0_fixed U).comp hpow).to_comp
    obtain ⟨d, hd⟩ := hcomp
    have hhalt : ComputablePred (fun c : Code => (c.eval 0).Dom) := by
      classical
      refine ⟨inferInstance, (hd.comp hred).of_eq fun c => ?_⟩
      simp only [decide_eq_decide]
      change MinskyHaltsFrom (prependInc0 (2 ^ encode c) U) (mkCfg2 0 0 0) ↔ (c.eval 0).Dom
      rw [halts_prependInc0_iff, hU c]
    exact ComputablePred.halting_problem 0 hhalt
  have hnotcore : ¬ REPred TwoCounterHaltingᶜ := fun hcore =>
    hnotcomp (ComputablePred.computable_iff_re_compl_re'.mpr ⟨twoCounterHalting_re, hcore⟩)
  exact ⟨twoCounterHalting_re, hnotcore, hnotcomp⟩

/-- **Minsky (1961) Main Universality & Equivalence Theorem (`minsky61_tm_iff_two_counter`):**
1. `2`-counter Minsky machines compute the exact same partial functions as concrete deterministic
   binary Turing machines and `Nat.Partrec`.
2. `2`-counter Minsky machines accept the exact same sets of natural numbers as `BinaryTM` and
   `REPred`.
3. Every `BinaryTM` and every `Minsky2CM` constructively simulate each other at the configuration
   level (`btm_to_two_counter_simulation`, `two_counter_to_btm_simulation`).
4. A universal `2`-counter machine exists, and `TwoCounterHalting` is `RE \ co-RE` and
   undecidable (`¬ ComputablePred TwoCounterHalting`). -/
theorem minsky61_tm_iff_two_counter :
    (∀ f : ℕ →. ℕ, (Minsky2ComputableFn f ↔ BTMComputableFn f) ∧
      (Minsky2ComputableFn f ↔ Nat.Partrec f)) ∧
    (∀ S : Set ℕ, (Minsky2Acceptable S ↔ BTMAcceptable S) ∧
      (Minsky2Acceptable S ↔ REPred S)) ∧
    (∃ U : Minsky2CM, ∀ c : Code,
      MinskyHaltsFrom U (mkCfg2 0 (2 ^ encode c) 0) ↔ (c.eval 0).Dom) ∧
    (REPred TwoCounterHalting ∧ ¬ REPred TwoCounterHaltingᶜ ∧
      ¬ ComputablePred TwoCounterHalting) := by
  refine ⟨fun f => ?_, fun S => ?_, exists_universal_two_counter, twoCounterHalting_undecidable⟩
  · exact ⟨⟨minsky2Computable_to_btm, fun h => partrec_to_minsky2Computable (btmComputable_to_partrec h)⟩,
      ⟨fun h => btmComputable_to_partrec (minsky2Computable_to_btm h), partrec_to_minsky2Computable⟩⟩
  · exact ⟨⟨minsky2Acceptable_to_btm, fun h => rePred_to_minsky2Acceptable (btmAcceptable_to_rePred h)⟩,
      ⟨fun h => btmAcceptable_to_rePred (minsky2Acceptable_to_btm h), rePred_to_minsky2Acceptable⟩⟩

end PNP.Minsky61
