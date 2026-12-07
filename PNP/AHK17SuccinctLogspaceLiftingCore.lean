/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.AHK17OracleCircuitAndMCSPCore
import Mathlib.Data.Nat.Pairing
import Mathlib.Data.Nat.Size
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Concrete Space-Bounded Programs, Space Hierarchy `PSPACE ⊊ EXPSPACE`, and Succinct Logspace Lifting for `MCSP^{QBF}`

This module develops the computational complexity engine for Eric Allender, Dhiraj Holden, and
Valentine Kabanets, *"The Minimum Oracle Circuit Size Problem"*, *Computational Complexity*
**26**(2):469–496 (2017), `doi:10.1007/s00037-016-0124-0`.

## Main Components

1. **Concrete space- and time-tracked programs (`Section 1`).**
   Defines the countable syntax `SpaceProg` with explicit operational semantics `evalST` over a
   bit-indexed read-only input oracle `BitOracle`, explicit bit-width budget `B` (enforced via
   `Nat.size`), step counting, budget-tagged virtual-input composition `subInput`, and strictly
   budget-decreasing universal simulation `univExec`. Proves `decodeProg_encodeProg`,
   `evalST_ok_size_le`, exact budget monotonicity `evalST_mono_budget`, oracle-agreement
   invariance `evalST_agree`, time-scaled agreement `evalST_agree_timed`, and `evalOk_subInput`.
2. **Complexity classes, logspace transducers, and unconditional Space Hierarchy (`Section 2`).**
   Defines `InDSPACE`, `InL`, `InPSPACE`, `InEXPSPACE`, `InDTIME`, `InP`, `InNP`, `InNEXP`,
   `LogspaceTransducer`, and `LogspaceManyOneRed`. Diagonalizes at space `2 ^ (n + 6)` against
   all polynomial-space `SpaceProg` deciders to prove **`pspace_strict_subset_expspace`**:
   `∃ D_exp, InEXPSPACE D_exp ∧ ¬ InPSPACE D_exp` unconditionally.
3. **Universal `PSPACE` oracle `qbfOracle` and single-oracle-gate completeness (`Section 3`).**
   Defines the padded universal `PSPACE` oracle `qbfOracle`, proves `qbfOracle_in_pspace`,
   proves `pspace_pred_has_poly_qbf_circuit`, and introduces `PolyOracleComplete` for general
   `PSPACE` oracles `A`.
4. **Succinct logspace lifting and the `MCSP^{QBF}` dichotomy collapse (`Section 4`).**
   Proves `ahk17_succinct_logspace_bit_pspace`, compiles the streaming token-vector evaluator
   `evalTokenVec` of `PNP.AHK17OracleCircuitAndMCSPCore` into `SpaceProg` (`evalTokenVecProg`),
   and proves both **`ahk17_succinct_mcsp_qbf_in_pspace`** (generalized to
   `ahk17_succinct_mcsp_any_pspace_oracle_in_pspace`) and
   **`oracleMCSP_in_pspace_of_oracle_in_pspace`**.
-/

set_option autoImplicit false

namespace PNP.AHK17SuccinctLogspaceLiftingCore

open PNP.AHK17OracleCircuitAndMCSPCore

/-! ## Section 1: Concrete Space- and Time-Tracked Programs (`SpaceProg`) -/

/-- A read-only bit-indexed input oracle carrying an input length and a partial step-charged
bit lookup function `bit j = some (b, steps)`. -/
structure BitOracle where
  -- Length of the read-only input string.
  len : Nat
  -- Bit lookup at index `j`, returning `some (bit, steps)` when defined.
  bit : Nat → Option (Bool × Nat)

/-- Standard read-only `BitOracle` attached to a concrete binary word `x : Word`. -/
def wordOracle (x : Word) : BitOracle where
  len := x.length
  bit := fun j => some (x.getD j false, 1)

/-- The length field of `wordOracle x` is definitionally `x.length`. -/
@[simp] theorem wordOracle_len (x : Word) : (wordOracle x).len = x.length := rfl

/-- Elementary upper bound `Nat.size n ≤ n` for every natural number `n`. -/
theorem nat_size_le_self (n : Nat) : Nat.size n ≤ n :=
  Nat.size_le.mpr Nat.lt_two_pow_self

/-- Primitive arithmetic and bitwise operators for `SpaceProg`. -/
inductive SpaceBinOp where
  -- Addition `(a, b) ↦ a + b`.
  | add
  -- Truncated subtraction `(a, b) ↦ a - b`.
  | sub
  -- Multiplication `(a, b) ↦ a * b`.
  | mul
  -- Integer division `(a, b) ↦ a / b`.
  | div
  -- Integer remainder `(a, b) ↦ a % b`.
  | mod
  -- Equality indicator `(a, b) ↦ if a = b then 1 else 0`.
  | eq
  -- Strict order indicator `(a, b) ↦ if a < b then 1 else 0`.
  | lt
  -- Weak order indicator `(a, b) ↦ if a ≤ b then 1 else 0`.
  | le
  -- Bit extraction `(a, j) ↦ (a / 2 ^ j) % 2`.
  | bitAt
  -- Power of two `k ↦ 2 ^ k`.
  | pow2
  -- General exponentiation `(a, b) ↦ a ^ b`.
  | pow
  -- Bit length `a ↦ Nat.size a`.
  | natSize
  deriving DecidableEq, Repr

/-- Bijective natural-number code of a `SpaceBinOp`. -/
def SpaceBinOp.toNat : SpaceBinOp → Nat
  | .add => 0
  | .sub => 1
  | .mul => 2
  | .div => 3
  | .mod => 4
  | .eq => 5
  | .lt => 6
  | .le => 7
  | .bitAt => 8
  | .pow2 => 9
  | .pow => 10
  | .natSize => 11

/-- Inverse decoder for `SpaceBinOp.toNat`. -/
def SpaceBinOp.ofNatOpt : Nat → Option SpaceBinOp
  | 0 => some .add
  | 1 => some .sub
  | 2 => some .mul
  | 3 => some .div
  | 4 => some .mod
  | 5 => some .eq
  | 6 => some .lt
  | 7 => some .le
  | 8 => some .bitAt
  | 9 => some .pow2
  | 10 => some .pow
  | 11 => some .natSize
  | _ => none

/-- `SpaceBinOp.ofNatOpt` inverts `SpaceBinOp.toNat`. -/
@[simp] theorem SpaceBinOp.ofNatOpt_toNat (op : SpaceBinOp) :
    SpaceBinOp.ofNatOpt op.toNat = some op := by
  cases op <;> rfl

/-- Evaluate a `SpaceBinOp` on a natural-number argument (unpacking pairs for binary ops). -/
def evalBinOp (op : SpaceBinOp) (arg : Nat) : Nat :=
  let a := arg.unpair.1
  let b := arg.unpair.2
  match op with
  | .add => a + b
  | .sub => a - b
  | .mul => a * b
  | .div => a / b
  | .mod => a % b
  | .eq => if a == b then 1 else 0
  | .lt => if a < b then 1 else 0
  | .le => if a ≤ b then 1 else 0
  | .bitAt => (a / 2 ^ b) % 2
  | .pow2 => 2 ^ arg
  | .pow => a ^ b
  | .natSize => Nat.size arg

/-- Concrete countable syntax of space- and time-bounded programs with read-only bit-indexed
input access, bounded iteration, budget-tagged virtual-input composition, and strictly
budget-decreasing universal simulation. -/
inductive SpaceProg where
  -- Constant natural number `k`.
  | const (k : Nat)
  -- Identity on the current argument `arg`.
  | id
  -- Length of the active read-only input oracle.
  | inLen
  -- Read bit `arg` from the active read-only input oracle (`0` or `1`).
  | inBit
  -- First component of `Nat.unpair arg`.
  | fst
  -- Second component of `Nat.unpair arg`.
  | snd
  -- Primitive arithmetic or bitwise operator.
  | binOp (op : SpaceBinOp)
  -- Cantor pair of two subprogram results.
  | pair (p q : SpaceProg)
  -- Sequential composition `f ∘ g`.
  | comp (f g : SpaceProg)
  -- Conditional branch: if `c ≠ 0` run `t`, else run `e`.
  | cond (c t e : SpaceProg)
  -- Bounded loop on `arg = Nat.pair count init`: iterate `st ← step (Nat.pair i st)` `count` times.
  | loop (step : SpaceProg)
  -- Virtual-input composition on `arg = Nat.pair subB innerArg` with `subB < B`.
  | subInput (lenP bitP bodyP : SpaceProg)
  -- Budget-bounded universal simulator on `arg = Nat.pair code (Nat.pair reqB subArg)`.
  | univExec
  deriving DecidableEq, Repr

/-- Injective Gödel numbering of `SpaceProg` into `Nat`. -/
def encodeProg : SpaceProg → Nat
  | .const k => Nat.pair 1 k
  | .id => Nat.pair 2 0
  | .inLen => Nat.pair 3 0
  | .inBit => Nat.pair 4 0
  | .fst => Nat.pair 5 0
  | .snd => Nat.pair 6 0
  | .binOp op => Nat.pair 7 op.toNat
  | .pair p q => Nat.pair 8 (Nat.pair (encodeProg p) (encodeProg q))
  | .comp f g => Nat.pair 9 (Nat.pair (encodeProg f) (encodeProg g))
  | .cond c t e => Nat.pair 10 (Nat.pair (encodeProg c) (Nat.pair (encodeProg t) (encodeProg e)))
  | .loop s => Nat.pair 11 (encodeProg s)
  | .subInput l b body =>
      Nat.pair 12 (Nat.pair (encodeProg l) (Nat.pair (encodeProg b) (encodeProg body)))
  | .univExec => Nat.pair 13 0

/-- For any positive tag `1 ≤ tag`, the payload is strictly smaller than `Nat.pair tag payload`. -/
private theorem lt_pair_of_pos_left {tag payload : Nat} (ht : 1 ≤ tag) :
    payload < Nat.pair tag payload := by
  unfold Nat.pair
  split_ifs with h <;> nlinarith

/-- Left component of a pair is at most the pair itself. -/
private theorem left_le_pair (a b : Nat) : a ≤ Nat.pair a b := by
  unfold Nat.pair
  split_ifs with h <;> nlinarith

/-- Right component of a pair is at most the pair itself. -/
private theorem right_le_pair (a b : Nat) : b ≤ Nat.pair a b := by
  unfold Nat.pair
  split_ifs with h <;> nlinarith

/-- Exact inverse decoder for `encodeProg`, terminating by strong recursion on `n`. -/
def decodeProg (n : Nat) : Option SpaceProg :=
  let pay := n.unpair.2
  match n.unpair.1 with
  | 1 => some (.const pay)
  | 2 => if pay == 0 then some .id else none
  | 3 => if pay == 0 then some .inLen else none
  | 4 => if pay == 0 then some .inBit else none
  | 5 => if pay == 0 then some .fst else none
  | 6 => if pay == 0 then some .snd else none
  | 7 => (SpaceBinOp.ofNatOpt pay).map SpaceProg.binOp
  | 8 =>
      if hpay : pay < n then
        have _hL : pay.unpair.1 < n := lt_of_le_of_lt (by
          calc pay.unpair.1 ≤ Nat.pair pay.unpair.1 pay.unpair.2 := left_le_pair _ _
            _ = pay := Nat.pair_unpair pay) hpay
        have _hR : pay.unpair.2 < n := lt_of_le_of_lt (by
          calc pay.unpair.2 ≤ Nat.pair pay.unpair.1 pay.unpair.2 := right_le_pair _ _
            _ = pay := Nat.pair_unpair pay) hpay
        match decodeProg pay.unpair.1, decodeProg pay.unpair.2 with
        | some p, some q => some (.pair p q)
        | _, _ => none
      else none
  | 9 =>
      if hpay : pay < n then
        have _hL : pay.unpair.1 < n := lt_of_le_of_lt (by
          calc pay.unpair.1 ≤ Nat.pair pay.unpair.1 pay.unpair.2 := left_le_pair _ _
            _ = pay := Nat.pair_unpair pay) hpay
        have _hR : pay.unpair.2 < n := lt_of_le_of_lt (by
          calc pay.unpair.2 ≤ Nat.pair pay.unpair.1 pay.unpair.2 := right_le_pair _ _
            _ = pay := Nat.pair_unpair pay) hpay
        match decodeProg pay.unpair.1, decodeProg pay.unpair.2 with
        | some f, some g => some (.comp f g)
        | _, _ => none
      else none
  | 10 =>
      if hpay : pay < n then
        have _hC : pay.unpair.1 < n := lt_of_le_of_lt (by
          calc pay.unpair.1 ≤ Nat.pair pay.unpair.1 pay.unpair.2 := left_le_pair _ _
            _ = pay := Nat.pair_unpair pay) hpay
        let p2 := pay.unpair.2
        have hp2 : p2 < n := lt_of_le_of_lt (by
          calc p2 ≤ Nat.pair pay.unpair.1 p2 := right_le_pair _ _
            _ = pay := Nat.pair_unpair pay) hpay
        have _hT : p2.unpair.1 < n := lt_of_le_of_lt (by
          calc p2.unpair.1 ≤ Nat.pair p2.unpair.1 p2.unpair.2 := left_le_pair _ _
            _ = p2 := Nat.pair_unpair p2) hp2
        have _hE : p2.unpair.2 < n := lt_of_le_of_lt (by
          calc p2.unpair.2 ≤ Nat.pair p2.unpair.1 p2.unpair.2 := right_le_pair _ _
            _ = p2 := Nat.pair_unpair p2) hp2
        match decodeProg pay.unpair.1, decodeProg p2.unpair.1, decodeProg p2.unpair.2 with
        | some c, some t, some e => some (.cond c t e)
        | _, _, _ => none
      else none
  | 11 =>
      if _hpay : pay < n then
        match decodeProg pay with
        | some s => some (.loop s)
        | none => none
      else none
  | 12 =>
      if hpay : pay < n then
        have _hL : pay.unpair.1 < n := lt_of_le_of_lt (by
          calc pay.unpair.1 ≤ Nat.pair pay.unpair.1 pay.unpair.2 := left_le_pair _ _
            _ = pay := Nat.pair_unpair pay) hpay
        let p2 := pay.unpair.2
        have hp2 : p2 < n := lt_of_le_of_lt (by
          calc p2 ≤ Nat.pair pay.unpair.1 p2 := right_le_pair _ _
            _ = pay := Nat.pair_unpair pay) hpay
        have _hB : p2.unpair.1 < n := lt_of_le_of_lt (by
          calc p2.unpair.1 ≤ Nat.pair p2.unpair.1 p2.unpair.2 := left_le_pair _ _
            _ = p2 := Nat.pair_unpair p2) hp2
        have _hBody : p2.unpair.2 < n := lt_of_le_of_lt (by
          calc p2.unpair.2 ≤ Nat.pair p2.unpair.1 p2.unpair.2 := right_le_pair _ _
            _ = p2 := Nat.pair_unpair p2) hp2
        match decodeProg pay.unpair.1, decodeProg p2.unpair.1, decodeProg p2.unpair.2 with
        | some l, some b, some body => some (.subInput l b body)
        | _, _, _ => none
      else none
  | 13 => if pay == 0 then some .univExec else none
  | _ => none
termination_by n

/-- `decodeProg` is a left inverse to `encodeProg`. -/
@[simp] theorem decodeProg_encodeProg (p : SpaceProg) : decodeProg (encodeProg p) = some p := by
  induction p with
  | const k => unfold encodeProg; rw [decodeProg]; simp
  | id => unfold encodeProg; rw [decodeProg]; simp
  | inLen => unfold encodeProg; rw [decodeProg]; simp
  | inBit => unfold encodeProg; rw [decodeProg]; simp
  | fst => unfold encodeProg; rw [decodeProg]; simp
  | snd => unfold encodeProg; rw [decodeProg]; simp
  | binOp op => unfold encodeProg; rw [decodeProg]; simp
  | pair p q ihp ihq =>
      unfold encodeProg; rw [decodeProg]
      have hlt : Nat.pair (encodeProg p) (encodeProg q) <
          Nat.pair 8 (Nat.pair (encodeProg p) (encodeProg q)) := lt_pair_of_pos_left (by omega)
      simp [Nat.unpair_pair, hlt, ihp, ihq]
  | comp f g ihf ihg =>
      unfold encodeProg; rw [decodeProg]
      have hlt : Nat.pair (encodeProg f) (encodeProg g) <
          Nat.pair 9 (Nat.pair (encodeProg f) (encodeProg g)) := lt_pair_of_pos_left (by omega)
      simp [Nat.unpair_pair, hlt, ihf, ihg]
  | cond c t e ihc iht ihe =>
      unfold encodeProg; rw [decodeProg]
      have hlt : Nat.pair (encodeProg c) (Nat.pair (encodeProg t) (encodeProg e)) <
          Nat.pair 10 (Nat.pair (encodeProg c) (Nat.pair (encodeProg t) (encodeProg e))) :=
        lt_pair_of_pos_left (by omega)
      simp [Nat.unpair_pair, hlt, ihc, iht, ihe]
  | loop s ihs =>
      unfold encodeProg; rw [decodeProg]
      have hlt : encodeProg s < Nat.pair 11 (encodeProg s) := lt_pair_of_pos_left (by omega)
      simp [Nat.unpair_pair, hlt, ihs]
  | subInput l b body ihl ihb ihbody =>
      unfold encodeProg; rw [decodeProg]
      have hlt : Nat.pair (encodeProg l) (Nat.pair (encodeProg b) (encodeProg body)) <
          Nat.pair 12 (Nat.pair (encodeProg l) (Nat.pair (encodeProg b) (encodeProg body))) :=
        lt_pair_of_pos_left (by omega)
      simp [Nat.unpair_pair, hlt, ihl, ihb, ihbody]
  | univExec => unfold encodeProg; rw [decodeProg]; simp

/-- Helper executing a bounded loop `count` times inside a fixed space budget `B`,
threaded through an explicit step evaluator `evalStep`. -/
def evalLoopAux (B : Nat) (evalStep : Nat → Option (Nat × Nat)) :
    Nat → Nat → Nat → Nat → Option (Nat × Nat)
  | 0, _, st, steps =>
      if Nat.size st ≤ B then some (st, steps + 1) else none
  | rem + 1, idx, st, steps =>
      let arg := Nat.pair idx st
      if Nat.size arg ≤ B then
        match evalStep arg with
        | none => none
        | some (st', t) =>
            if Nat.size st' ≤ B then
              evalLoopAux B evalStep rem (idx + 1) st' (steps + t + 1)
            else none
      else none

/-- Structural-recursion evaluator for a fixed space budget `B`, parameterized by a
strictly-smaller-budget callback `recSmall` used by `subInput` (`subB < B`) and `univExec` (`reqB < B`). -/
def evalSTInner (B : Nat)
    (recSmall : (B' : Nat) → B' < B → SpaceProg → BitOracle → Nat → Option (Nat × Nat))
    (p : SpaceProg) (orc : BitOracle) (arg : Nat) : Option (Nat × Nat) :=
  if Nat.size arg ≤ B then
    match p with
    | .const k =>
        if Nat.size k ≤ B then some (k, 1) else none
    | .id => some (arg, 1)
    | .inLen =>
        if Nat.size orc.len ≤ B then some (orc.len, 1) else none
    | .inBit =>
        match orc.bit arg with
        | none => none
        | some (b, t) =>
            let v := if b then 1 else 0
            if Nat.size v ≤ B then some (v, t + 1) else none
    | .fst => some (arg.unpair.1, 1)
    | .snd => some (arg.unpair.2, 1)
    | .binOp op =>
        let res := evalBinOp op arg
        if Nat.size res ≤ B then some (res, 1) else none
    | .pair p q =>
        match evalSTInner B recSmall p orc arg with
        | none => none
        | some (r1, t1) =>
            match evalSTInner B recSmall q orc arg with
            | none => none
            | some (r2, t2) =>
                let res := Nat.pair r1 r2
                if Nat.size res ≤ B then some (res, t1 + t2 + 1) else none
    | .comp f g =>
        match evalSTInner B recSmall g orc arg with
        | none => none
        | some (y, t1) =>
            match evalSTInner B recSmall f orc y with
            | none => none
            | some (z, t2) => some (z, t1 + t2 + 1)
    | .cond c t e =>
        match evalSTInner B recSmall c orc arg with
        | none => none
        | some (b, tc) =>
            if b ≠ 0 then
              match evalSTInner B recSmall t orc arg with
              | none => none
              | some (z, tb) => some (z, tc + tb + 1)
            else
              match evalSTInner B recSmall e orc arg with
              | none => none
              | some (z, tb) => some (z, tc + tb + 1)
    | .loop step =>
        let count := arg.unpair.1
        let init := arg.unpair.2
        evalLoopAux B (evalSTInner B recSmall step orc) count 0 init 0
    | .subInput lenP bitP bodyP =>
        let subB := arg.unpair.1
        let innerArg := arg.unpair.2
        if hsub : subB < B then
          match recSmall subB hsub lenP orc innerArg with
          | none => none
          | some (vLen, tLen) =>
              let vOrc : BitOracle :=
                { len := vLen
                  bit := fun k =>
                    match recSmall subB hsub bitP orc (Nat.pair innerArg k) with
                    | some (v, t) => some (v ≠ 0, t)
                    | none => none }
              match evalSTInner B recSmall bodyP vOrc innerArg with
              | none => none
              | some (z, tBody) => some (z, tLen + tBody + 1)
        else none
    | .univExec =>
        let code := arg.unpair.1
        let reqB := arg.unpair.2.unpair.1
        let subArg := arg.unpair.2.unpair.2
        if hlt : reqB < B then
          match decodeProg code with
          | none => some (0, 1)
          | some q =>
              match recSmall reqB hlt q orc subArg with
              | none => some (0, 1)
              | some (v, t) =>
                  if Nat.size (v + 1) ≤ B then some (v + 1, t + 1) else none
        else none
  else none

/-- Well-founded space- and time-tracked evaluation `evalST B p orc arg`:
returns `some (val, steps)` when `p` finishes within bit-space budget `B` on `(orc, arg)`. -/
def evalST (B : Nat) (p : SpaceProg) (orc : BitOracle) (arg : Nat) : Option (Nat × Nat) :=
  evalSTInner B (fun B' _ q orc' arg' => evalST B' q orc' arg') p orc arg
termination_by B

/-- Unfolding equation for `evalST`. -/
theorem evalST_eq (B : Nat) (p : SpaceProg) (orc : BitOracle) (arg : Nat) :
    evalST B p orc arg =
      evalSTInner B (fun B' _ q orc' arg' => evalST B' q orc' arg') p orc arg := by
  rw [evalST]

/-- Bit-size bound for Cantor pairing: `Nat.size (Nat.pair a b) ≤ 2 * max (Nat.size a) (Nat.size b)`. -/
theorem size_pair_le (a b : Nat) :
    Nat.size (Nat.pair a b) ≤ 2 * max (Nat.size a) (Nat.size b) := by
  set k := max (Nat.size a) (Nat.size b)
  have ha : a < 2 ^ k :=
    lt_of_lt_of_le (Nat.lt_size_self a) (Nat.pow_le_pow_right (by omega) (le_max_left _ _))
  have hb : b < 2 ^ k :=
    lt_of_lt_of_le (Nat.lt_size_self b) (Nat.pow_le_pow_right (by omega) (le_max_right _ _))
  have hlt : Nat.pair a b < 2 ^ (2 * k) := by
    have hpow : 2 ^ (2 * k) = 2 ^ k * 2 ^ k := by rw [Nat.two_mul, pow_add]
    rw [hpow]
    unfold Nat.pair
    split_ifs with h <;> nlinarith
  exact Nat.size_le.mpr hlt

/-- Component bit-size bounds for `Nat.unpair`. -/
theorem size_unpair_le (n : Nat) :
    Nat.size n.unpair.1 ≤ Nat.size n ∧ Nat.size n.unpair.2 ≤ Nat.size n := by
  have h1 : n.unpair.1 ≤ n := by
    calc n.unpair.1 ≤ Nat.pair n.unpair.1 n.unpair.2 := left_le_pair _ _
      _ = n := Nat.pair_unpair n
  have h2 : n.unpair.2 ≤ n := by
    calc n.unpair.2 ≤ Nat.pair n.unpair.1 n.unpair.2 := right_le_pair _ _
      _ = n := Nat.pair_unpair n
  exact ⟨Nat.size_le_size h1, Nat.size_le_size h2⟩

/-- Bit-size bound for addition: `Nat.size (a + b) ≤ max (Nat.size a) (Nat.size b) + 1`. -/
theorem size_add_le (a b : Nat) : Nat.size (a + b) ≤ max (Nat.size a) (Nat.size b) + 1 := by
  set k := max (Nat.size a) (Nat.size b)
  have ha : a < 2 ^ k :=
    lt_of_lt_of_le (Nat.lt_size_self a) (Nat.pow_le_pow_right (by omega) (le_max_left _ _))
  have hb : b < 2 ^ k :=
    lt_of_lt_of_le (Nat.lt_size_self b) (Nat.pow_le_pow_right (by omega) (le_max_right _ _))
  exact Nat.size_le.mpr (by rw [pow_succ]; omega)

/-- Bit-size bound for multiplication: `Nat.size (a * b) ≤ Nat.size a + Nat.size b`. -/
theorem size_mul_le (a b : Nat) : Nat.size (a * b) ≤ Nat.size a + Nat.size b := by
  have ha := Nat.lt_size_self a
  have hb := Nat.lt_size_self b
  exact Nat.size_le.mpr (by rw [pow_add]; exact Nat.mul_lt_mul_of_lt_of_lt ha hb)

/-- Bit-size bound for powers: `Nat.size (a ^ k) ≤ k * Nat.size a + 1`. -/
theorem size_pow_le (a k : Nat) : Nat.size (a ^ k) ≤ k * Nat.size a + 1 := by
  cases k with
  | zero => simp
  | succ k =>
      have hlt : a ^ (k + 1) < 2 ^ ((k + 1) * Nat.size a) := by
        calc a ^ (k + 1) < (2 ^ Nat.size a) ^ (k + 1) :=
              Nat.pow_lt_pow_left (Nat.lt_size_self a) (Nat.succ_ne_zero k)
          _ = 2 ^ ((k + 1) * Nat.size a) := by rw [← Nat.pow_mul, Nat.mul_comm]
      have hle := Nat.size_le.mpr hlt
      omega

/-- Bit-size bound for `2 ^ k`: `Nat.size (2 ^ k) = k + 1`. -/
@[simp] theorem size_two_pow (k : Nat) : Nat.size (2 ^ k) = k + 1 := by
  apply le_antisymm
  · exact Nat.size_le.mpr (by rw [pow_succ]; have := @Nat.one_le_two_pow k; omega)
  · by_contra hlt
    have hle : Nat.size (2 ^ k) ≤ k := by omega
    have := lt_of_lt_of_le (Nat.lt_size_self (2 ^ k)) (Nat.pow_le_pow_right (by omega) hle)
    omega

/-- Every completed `evalLoopAux` run produces a value whose bit-width is at most `B`. -/
private theorem evalLoopAux_ok_size_le {B : Nat} {f : Nat → Option (Nat × Nat)}
    (rem idx st steps v t : Nat)
    (h : evalLoopAux B f rem idx st steps = some (v, t)) : Nat.size v ≤ B := by
  induction rem generalizing idx st steps with
  | zero =>
      simp only [evalLoopAux] at h
      by_cases hs : Nat.size st ≤ B
      · simp only [hs, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩; exact hs
      · simp [hs] at h
  | succ rem ih =>
      simp only [evalLoopAux] at h
      by_cases harg : Nat.size (Nat.pair idx st) ≤ B
      · simp only [harg, ↓reduceIte] at h
        cases hf : f (Nat.pair idx st) with
        | none => rw [hf] at h; cases h
        | some p =>
            rw [hf] at h; dsimp only at h
            by_cases hst' : Nat.size p.1 ≤ B
            · simp only [hst', ↓reduceIte] at h
              exact ih (idx + 1) p.1 (steps + p.2 + 1) h
            · simp [hst'] at h
      · simp [harg] at h

/-- Every completed `evalST B` run produces a value with bit-width at most `B`. -/
theorem evalST_ok_size_le {B : Nat} (p : SpaceProg) (orc : BitOracle) (arg v t : Nat)
    (h : evalST B p orc arg = some (v, t)) : Nat.size v ≤ B := by
  induction p generalizing orc arg v t with
  | const k =>
      rw [evalST_eq] at h; unfold evalSTInner at h
      by_cases ha : Nat.size arg ≤ B
      · simp only [ha, ↓reduceIte] at h; by_cases hk : Nat.size k ≤ B <;> simp_all
      · simp [ha] at h
  | id =>
      rw [evalST_eq] at h; unfold evalSTInner at h
      by_cases ha : Nat.size arg ≤ B <;> simp_all
  | inLen =>
      rw [evalST_eq] at h; unfold evalSTInner at h
      by_cases ha : Nat.size arg ≤ B
      · simp only [ha, ↓reduceIte] at h; by_cases hl : Nat.size orc.len ≤ B <;> simp_all
      · simp [ha] at h
  | inBit =>
      rw [evalST_eq] at h; unfold evalSTInner at h
      by_cases ha : Nat.size arg ≤ B
      · simp only [ha, ↓reduceIte] at h
        cases hb : orc.bit arg with
        | none => simp [hb] at h
        | some p' =>
            rw [hb] at h; dsimp only at h
            by_cases hv : Nat.size (if p'.1 = true then 1 else 0) ≤ B
            · simp only [hv, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
              rcases h with ⟨rfl, rfl⟩; exact hv
            · simp [hv] at h
      · simp [ha] at h
  | fst =>
      rw [evalST_eq] at h; unfold evalSTInner at h
      by_cases ha : Nat.size arg ≤ B
      · simp only [ha, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩; exact le_trans (size_unpair_le arg).1 ha
      · simp [ha] at h
  | snd =>
      rw [evalST_eq] at h; unfold evalSTInner at h
      by_cases ha : Nat.size arg ≤ B
      · simp only [ha, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩; exact le_trans (size_unpair_le arg).2 ha
      · simp [ha] at h
  | binOp op =>
      rw [evalST_eq] at h; unfold evalSTInner at h
      by_cases ha : Nat.size arg ≤ B
      · simp only [ha, ↓reduceIte] at h; by_cases hr : Nat.size (evalBinOp op arg) ≤ B <;> simp_all
      · simp [ha] at h
  | pair p1 p2 _ _ =>
      rw [evalST_eq] at h; unfold evalSTInner at h
      by_cases ha : Nat.size arg ≤ B
      · simp only [ha, ↓reduceIte] at h
        cases h1 : evalSTInner B (fun B' _ q o a => evalST B' q o a) p1 orc arg with
        | none => simp [h1] at h
        | some r1 =>
            simp only [h1] at h
            cases h2 : evalSTInner B (fun B' _ q o a => evalST B' q o a) p2 orc arg with
            | none => simp [h2] at h
            | some r2 =>
                simp only [h2] at h; by_cases hp : Nat.size (Nat.pair r1.1 r2.1) ≤ B <;> simp_all
      · simp [ha] at h
  | comp f g ihf _ =>
      rw [evalST_eq] at h; unfold evalSTInner at h
      by_cases ha : Nat.size arg ≤ B
      · simp only [ha, ↓reduceIte] at h
        cases hg : evalSTInner B (fun B' _ q o a => evalST B' q o a) g orc arg with
        | none => simp [hg] at h
        | some y =>
            simp only [hg] at h
            cases hf : evalSTInner B (fun B' _ q o a => evalST B' q o a) f orc y.1 with
            | none => simp [hf] at h
            | some z =>
                simp only [hf, Option.some.injEq, Prod.mk.injEq] at h
                rcases h with ⟨rfl, _⟩; exact ihf orc y.1 z.1 z.2 (by rw [evalST_eq]; exact hf)
      · simp [ha] at h
  | cond c tProg eProg _ iht ihe =>
      rw [evalST_eq] at h; unfold evalSTInner at h
      by_cases ha : Nat.size arg ≤ B
      · simp only [ha, ↓reduceIte] at h
        cases hc : evalSTInner B (fun B' _ q o a => evalST B' q o a) c orc arg with
        | none => simp [hc] at h
        | some b =>
            rcases b with ⟨bv, tc⟩; simp only [hc] at h
            by_cases hb : bv ≠ 0
            · rw [ite_eq_left hb] at h
              cases ht : evalSTInner B (fun B' _ q o a => evalST B' q o a) tProg orc arg with
              | none => simp [ht] at h
              | some z =>
                  simp only [ht, Option.some.injEq, Prod.mk.injEq] at h
                  rcases h with ⟨rfl, _⟩; exact iht orc arg z.1 z.2 (by rw [evalST_eq]; exact ht)
            · rw [ite_eq_right hb] at h
              cases he : evalSTInner B (fun B' _ q o a => evalST B' q o a) eProg orc arg with
              | none => simp [he] at h
              | some z =>
                  simp only [he, Option.some.injEq, Prod.mk.injEq] at h
                  rcases h with ⟨rfl, _⟩; exact ihe orc arg z.1 z.2 (by rw [evalST_eq]; exact he)
      · simp [ha] at h
  | loop step _ =>
      rw [evalST_eq] at h; unfold evalSTInner at h
      by_cases ha : Nat.size arg ≤ B
      · simp only [ha, ↓reduceIte] at h; exact evalLoopAux_ok_size_le _ _ _ _ v t h
      · simp [ha] at h
  | subInput lenP bitP bodyP _ _ ihbody =>
      rw [evalST_eq] at h; unfold evalSTInner at h
      by_cases ha : Nat.size arg ≤ B
      · simp only [ha, ↓reduceIte] at h
        by_cases hsub : arg.unpair.1 < B
        · simp only [hsub, ↓reduceDIte] at h
          cases hl : evalST arg.unpair.1 lenP orc arg.unpair.2 with
          | none => rw [hl] at h; cases h
          | some vl =>
              rw [hl] at h; dsimp only at h
              cases hbd : evalSTInner B (fun B' _ q o a => evalST B' q o a) bodyP _ arg.unpair.2 with
              | none => rw [hbd] at h; cases h
              | some z =>
                  rw [hbd] at h; simp only [Option.some.injEq, Prod.mk.injEq] at h
                  rcases h with ⟨rfl, _⟩; exact ihbody _ arg.unpair.2 z.1 z.2 (by rw [evalST_eq]; exact hbd)
        · simp [hsub] at h
      · simp [ha] at h
  | univExec =>
      rw [evalST_eq] at h; unfold evalSTInner at h
      by_cases ha : Nat.size arg ≤ B
      · simp only [ha, ↓reduceIte] at h
        by_cases hlt : arg.unpair.2.unpair.1 < B
        · simp only [hlt, ↓reduceDIte] at h
          cases hdec : decodeProg arg.unpair.1 with
          | none => simp only [hdec, Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, _⟩; simp
          | some q =>
              simp only [hdec] at h
              cases hr : evalST arg.unpair.2.unpair.1 q orc arg.unpair.2.unpair.2 with
              | none => simp only [hr, Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, _⟩; simp
              | some r => simp only [hr] at h; by_cases hsv : Nat.size (r.1 + 1) ≤ B <;> simp_all
        · simp [hlt] at h
      · simp [ha] at h

/-- Helper: budget monotonicity of `evalLoopAux` when the step evaluator is monotone. -/
private theorem evalLoopAux_mono_budget {B₁ B₂ : Nat} (hB : B₁ ≤ B₂)
    {f₁ f₂ : Nat → Option (Nat × Nat)}
    (hf : ∀ a r, f₁ a = some r → f₂ a = some r)
    (rem idx st steps : Nat) {res : Nat × Nat}
    (h : evalLoopAux B₁ f₁ rem idx st steps = some res) :
    evalLoopAux B₂ f₂ rem idx st steps = some res := by
  induction rem generalizing idx st steps with
  | zero =>
      simp only [evalLoopAux] at h ⊢
      by_cases hs : Nat.size st ≤ B₁
      · simp only [hs, ↓reduceIte] at h
        simp only [le_trans hs hB, ↓reduceIte]; exact h
      · simp [hs] at h
  | succ rem ih =>
      simp only [evalLoopAux] at h ⊢
      by_cases harg : Nat.size (Nat.pair idx st) ≤ B₁
      · simp only [harg, ↓reduceIte] at h
        simp only [le_trans harg hB, ↓reduceIte]
        cases hstep : f₁ (Nat.pair idx st) with
        | none => rw [hstep] at h; cases h
        | some p =>
            rw [hstep] at h; rw [hf _ _ hstep]; dsimp only at h ⊢
            by_cases hst' : Nat.size p.1 ≤ B₁
            · simp only [hst', ↓reduceIte] at h
              simp only [le_trans hst' hB, ↓reduceIte]
              exact ih (idx + 1) p.1 (steps + p.2 + 1) h
            · simp [hst'] at h
      · simp [harg] at h

/-- **Exact Budget Monotonicity (`evalST_mono_budget`):**
For ANY `SpaceProg` `p` (including arbitrary `subInput` and `univExec`), increasing the budget
`B₁ ≤ B₂` on a fixed oracle `orc` preserves every completed result `(v, t)` identically. -/
theorem evalST_mono_budget {B₁ B₂ : Nat} (hB : B₁ ≤ B₂) (p : SpaceProg)
    (orc : BitOracle) (arg : Nat) {res : Nat × Nat}
    (h : evalST B₁ p orc arg = some res) :
    evalST B₂ p orc arg = some res := by
  induction p generalizing orc arg res with
  | const k =>
      rw [evalST_eq] at h ⊢; unfold evalSTInner at h ⊢
      by_cases ha : Nat.size arg ≤ B₁
      · simp only [ha, ↓reduceIte] at h
        by_cases hk : Nat.size k ≤ B₁
        · simp only [hk, ↓reduceIte] at h
          simp only [le_trans ha hB, le_trans hk hB, ↓reduceIte]; exact h
        · simp [hk] at h
      · simp [ha] at h
  | id =>
      rw [evalST_eq] at h ⊢; unfold evalSTInner at h ⊢
      by_cases ha : Nat.size arg ≤ B₁
      · simp only [ha, ↓reduceIte] at h
        simp only [le_trans ha hB, ↓reduceIte]; exact h
      · simp [ha] at h
  | inLen =>
      rw [evalST_eq] at h ⊢; unfold evalSTInner at h ⊢
      by_cases ha : Nat.size arg ≤ B₁
      · simp only [ha, ↓reduceIte] at h
        by_cases hl : Nat.size orc.len ≤ B₁
        · simp only [hl, ↓reduceIte] at h
          simp only [le_trans ha hB, le_trans hl hB, ↓reduceIte]; exact h
        · simp [hl] at h
      · simp [ha] at h
  | inBit =>
      rw [evalST_eq] at h ⊢; unfold evalSTInner at h ⊢
      by_cases ha : Nat.size arg ≤ B₁
      · simp only [ha, ↓reduceIte] at h
        simp only [le_trans ha hB, ↓reduceIte]
        cases hb : orc.bit arg with
        | none => rw [hb] at h; cases h
        | some p' =>
            rw [hb] at h; dsimp only at h ⊢
            by_cases hv : Nat.size (if p'.1 = true then 1 else 0) ≤ B₁
            · simp only [hv, ↓reduceIte] at h
              simp only [le_trans hv hB, ↓reduceIte]; exact h
            · simp [hv] at h
      · simp [ha] at h
  | fst =>
      rw [evalST_eq] at h ⊢; unfold evalSTInner at h ⊢
      by_cases ha : Nat.size arg ≤ B₁
      · simp only [ha, ↓reduceIte] at h
        simp only [le_trans ha hB, ↓reduceIte]; exact h
      · simp [ha] at h
  | snd =>
      rw [evalST_eq] at h ⊢; unfold evalSTInner at h ⊢
      by_cases ha : Nat.size arg ≤ B₁
      · simp only [ha, ↓reduceIte] at h
        simp only [le_trans ha hB, ↓reduceIte]; exact h
      · simp [ha] at h
  | binOp op =>
      rw [evalST_eq] at h ⊢; unfold evalSTInner at h ⊢
      by_cases ha : Nat.size arg ≤ B₁
      · simp only [ha, ↓reduceIte] at h
        by_cases hr : Nat.size (evalBinOp op arg) ≤ B₁
        · simp only [hr, ↓reduceIte] at h
          simp only [le_trans ha hB, le_trans hr hB, ↓reduceIte]; exact h
        · simp [hr] at h
      · simp [ha] at h
  | pair p1 p2 ih1 ih2 =>
      rw [evalST_eq] at h ⊢; unfold evalSTInner at h ⊢
      by_cases ha : Nat.size arg ≤ B₁
      · simp only [ha, ↓reduceIte] at h
        simp only [le_trans ha hB, ↓reduceIte]
        cases h1 : evalSTInner B₁ (fun B' _ q o a => evalST B' q o a) p1 orc arg with
        | none => rw [h1] at h; cases h
        | some r1 =>
            rw [h1] at h
            have h1' := ih1 orc arg (by rw [evalST_eq]; exact h1)
            rw [evalST_eq] at h1'; rw [h1']
            cases h2 : evalSTInner B₁ (fun B' _ q o a => evalST B' q o a) p2 orc arg with
            | none => rw [h2] at h; cases h
            | some r2 =>
                rw [h2] at h
                have h2' := ih2 orc arg (by rw [evalST_eq]; exact h2)
                rw [evalST_eq] at h2'; rw [h2']; dsimp only at h ⊢
                by_cases hp : Nat.size (Nat.pair r1.1 r2.1) ≤ B₁
                · simp only [hp, ↓reduceIte] at h
                  simp only [le_trans hp hB, ↓reduceIte]; exact h
                · simp [hp] at h
      · simp [ha] at h
  | comp f g ihf ihg =>
      rw [evalST_eq] at h ⊢; unfold evalSTInner at h ⊢
      by_cases ha : Nat.size arg ≤ B₁
      · simp only [ha, ↓reduceIte] at h
        simp only [le_trans ha hB, ↓reduceIte]
        cases hg : evalSTInner B₁ (fun B' _ q o a => evalST B' q o a) g orc arg with
        | none => rw [hg] at h; cases h
        | some y =>
            rw [hg] at h; dsimp only at h
            have hg' := ihg orc arg (by rw [evalST_eq]; exact hg)
            rw [evalST_eq] at hg'; rw [hg']; dsimp only
            cases hf : evalSTInner B₁ (fun B' _ q o a => evalST B' q o a) f orc y.1 with
            | none => rw [hf] at h; cases h
            | some z =>
                rw [hf] at h
                have hf' := ihf orc y.1 (by rw [evalST_eq]; exact hf)
                rw [evalST_eq] at hf'; rw [hf']; exact h
      · simp [ha] at h
  | cond c tProg eProg ihc iht ihe =>
      rw [evalST_eq] at h ⊢; unfold evalSTInner at h ⊢
      by_cases ha : Nat.size arg ≤ B₁
      · simp only [ha, ↓reduceIte] at h
        simp only [le_trans ha hB, ↓reduceIte]
        cases hc : evalSTInner B₁ (fun B' _ q o a => evalST B' q o a) c orc arg with
        | none => rw [hc] at h; cases h
        | some b =>
            rcases b with ⟨bv, tc⟩
            rw [hc] at h
            have hc' := ihc orc arg (by rw [evalST_eq]; exact hc)
            rw [evalST_eq] at hc'; rw [hc']; dsimp only at h ⊢
            by_cases hb : bv ≠ 0
            · rw [ite_eq_left hb] at h ⊢
              cases ht : evalSTInner B₁ (fun B' _ q o a => evalST B' q o a) tProg orc arg with
              | none => rw [ht] at h; cases h
              | some z =>
                  rw [ht] at h
                  have ht' := iht orc arg (by rw [evalST_eq]; exact ht)
                  rw [evalST_eq] at ht'; rw [ht']; exact h
            · rw [ite_eq_right hb] at h ⊢
              cases he : evalSTInner B₁ (fun B' _ q o a => evalST B' q o a) eProg orc arg with
              | none => rw [he] at h; cases h
              | some z =>
                  rw [he] at h
                  have he' := ihe orc arg (by rw [evalST_eq]; exact he)
                  rw [evalST_eq] at he'; rw [he']; exact h
      · simp [ha] at h
  | loop step ihs =>
      rw [evalST_eq] at h ⊢; unfold evalSTInner at h ⊢
      by_cases ha : Nat.size arg ≤ B₁
      · simp only [ha, ↓reduceIte] at h
        simp only [le_trans ha hB, ↓reduceIte]
        exact evalLoopAux_mono_budget hB (fun a' r' hr' => by
          have h' := ihs orc a' (by rw [evalST_eq]; exact hr')
          rwa [evalST_eq] at h') _ _ _ _ h
      · simp [ha] at h
  | subInput lenP bitP bodyP _ _ ihbody =>
      rw [evalST_eq] at h ⊢; unfold evalSTInner at h ⊢
      by_cases ha : Nat.size arg ≤ B₁
      · simp only [ha, ↓reduceIte] at h
        simp only [le_trans ha hB, ↓reduceIte]
        by_cases hsub : arg.unpair.1 < B₁
        · have hsub2 : arg.unpair.1 < B₂ := lt_of_lt_of_le hsub hB
          simp only [hsub, ↓reduceDIte] at h
          simp only [hsub2, ↓reduceDIte]
          cases hl : evalST arg.unpair.1 lenP orc arg.unpair.2 with
          | none => rw [hl] at h; cases h
          | some vl =>
              rw [hl] at h; dsimp only at h ⊢
              cases hbd : evalSTInner B₁ (fun B' _ q o a => evalST B' q o a) bodyP _ arg.unpair.2 with
              | none => rw [hbd] at h; cases h
              | some z =>
                  rw [hbd] at h
                  have hbd' := ihbody _ arg.unpair.2 (by rw [evalST_eq]; exact hbd)
                  rw [evalST_eq] at hbd'; rw [hbd']; exact h
        · simp [hsub] at h
      · simp [ha] at h
  | univExec =>
      rw [evalST_eq] at h ⊢; unfold evalSTInner at h ⊢
      by_cases ha : Nat.size arg ≤ B₁
      · simp only [ha, ↓reduceIte] at h
        simp only [le_trans ha hB, ↓reduceIte]
        by_cases hlt : arg.unpair.2.unpair.1 < B₁
        · have hlt2 : arg.unpair.2.unpair.1 < B₂ := lt_of_lt_of_le hlt hB
          simp only [hlt, ↓reduceDIte] at h
          simp only [hlt2, ↓reduceDIte]
          cases hdec : decodeProg arg.unpair.1 with
          | none => rw [hdec] at h; exact h
          | some q =>
              rw [hdec] at h; dsimp only at h ⊢
              cases hr : evalST arg.unpair.2.unpair.1 q orc arg.unpair.2.unpair.2 with
              | none => rw [hr] at h; exact h
              | some r =>
                  rw [hr] at h; dsimp only at h ⊢
                  by_cases hsv : Nat.size (r.1 + 1) ≤ B₁
                  · simp only [hsv, ↓reduceIte] at h
                    simp only [le_trans hsv hB, ↓reduceIte]; exact h
                  · simp [hsv] at h
        · simp [hlt] at h
      · simp [ha] at h

/-- Two `BitOracle`s agree on bit-widths up to `B` when they have the same length and answer
every query `j` with `Nat.size j ≤ B` with the same Boolean value (in possibly different step
counts, or both `none`). -/
def BitOracle.AgreeUpTo (B : Nat) (o₁ o₂ : BitOracle) : Prop :=
  o₁.len = o₂.len ∧
  ∀ j, Nat.size j ≤ B →
    ((o₁.bit j = none ∧ o₂.bit j = none) ∨
     (∃ b t₁ t₂, o₁.bit j = some (b, t₁) ∧ o₂.bit j = some (b, t₂)))

/-- Stronger step-bounded oracle agreement: `o₂` answers every `j` with `Nat.size j ≤ B` with the
same Boolean bit as `o₁` and step count scaled by at most `C` (`1 ≤ C`). -/
def BitOracle.AgreeScaled (B C : Nat) (o₁ o₂ : BitOracle) : Prop :=
  o₁.len = o₂.len ∧
  ∀ j, Nat.size j ≤ B →
    ((o₁.bit j = none ∧ o₂.bit j = none) ∨
     (∃ b t₁ t₂, o₁.bit j = some (b, t₁) ∧ o₂.bit j = some (b, t₂) ∧ t₂ ≤ C * t₁))

/-- Monotonicity of `BitOracle.AgreeUpTo` to smaller budgets. -/
theorem BitOracle.agreeUpTo_mono {B' B : Nat} {o₁ o₂ : BitOracle}
    (hB : B' ≤ B) (h : o₁.AgreeUpTo B o₂) : o₁.AgreeUpTo B' o₂ :=
  ⟨h.1, fun j hj => h.2 j (le_trans hj hB)⟩

/-- Monotonicity of `BitOracle.AgreeScaled` to smaller budgets. -/
theorem BitOracle.agreeScaled_mono {B' B C : Nat} {o₁ o₂ : BitOracle}
    (hB : B' ≤ B) (h : o₁.AgreeScaled B C o₂) : o₁.AgreeScaled B' C o₂ :=
  ⟨h.1, fun j hj => h.2 j (le_trans hj hB)⟩

/-- Generic relation-parameterized oracle agreement up to bit-width `B`. -/
private def BitOracle.AgreeRel (B : Nat) (R : Nat → Nat → Prop) (o₁ o₂ : BitOracle) : Prop :=
  o₁.len = o₂.len ∧
  ∀ k, Nat.size k ≤ B →
    (o₁.bit k = none ∧ o₂.bit k = none) ∨
    (∃ b t₁ t₂, o₁.bit k = some (b, t₁) ∧ o₂.bit k = some (b, t₂) ∧ R t₁ t₂)

/-- Monotonicity of `BitOracle.AgreeRel` under smaller bit-width bounds. -/
private theorem BitOracle.agreeRel_mono {B₁ B₂ : Nat} {R : Nat → Nat → Prop}
    {o₁ o₂ : BitOracle} (hB : B₁ ≤ B₂) (h : o₁.AgreeRel B₂ R o₂) :
    o₁.AgreeRel B₁ R o₂ :=
  ⟨h.1, fun k hk => h.2 k (le_trans hk hB)⟩

/-- Helper lemma for `evalLoopAux` under any step-relation `R` closed under `0`, `+ 1`, and `+ _ + 1`. -/
private theorem evalLoopAux_agree_rel {B : Nat} {R : Nat → Nat → Prop}
    (hsucc : ∀ a b, R a b → R (a + 1) (b + 1))
    (hadd : ∀ a b c d, R a b → R c d → R (a + c + 1) (b + d + 1))
    {f₁ f₂ : Nat → Option (Nat × Nat)}
    (hf : ∀ a, Nat.size a ≤ B →
      ((f₁ a = none ∧ f₂ a = none) ∨
       (∃ v t₁ t₂, f₁ a = some (v, t₁) ∧ f₂ a = some (v, t₂) ∧ R t₁ t₂)))
    (rem idx st s₁ s₂ : Nat) (hs : R s₁ s₂) :
    (evalLoopAux B f₁ rem idx st s₁ = none ∧ evalLoopAux B f₂ rem idx st s₂ = none) ∨
    (∃ v t₁ t₂, evalLoopAux B f₁ rem idx st s₁ = some (v, t₁) ∧
      evalLoopAux B f₂ rem idx st s₂ = some (v, t₂) ∧ R t₁ t₂) := by
  induction rem generalizing idx st s₁ s₂ with
  | zero =>
      simp only [evalLoopAux]
      by_cases hst : Nat.size st ≤ B
      · simp only [hst, ↓reduceIte]; right; exact ⟨st, s₁ + 1, s₂ + 1, rfl, rfl, hsucc _ _ hs⟩
      · left; simp [hst]
  | succ rem ih =>
      simp only [evalLoopAux]
      by_cases harg : Nat.size (Nat.pair idx st) ≤ B
      · simp only [harg, ↓reduceIte]
        rcases hf (Nat.pair idx st) harg with ⟨h1, h2⟩ | ⟨st', t1', t2', h1, h2, htle⟩
        · left; simp [h1, h2]
        · rw [h1, h2]; dsimp only
          by_cases hst' : Nat.size st' ≤ B
          · simp only [hst', ↓reduceIte]
            exact ih (idx + 1) st' (s₁ + t1' + 1) (s₂ + t2' + 1) (hadd _ _ _ _ hs htle)
          · left; simp [hst']
      · left; simp [harg]

/-- Generic oracle-agreement invariance for any step-count relation `R` closed under `0`, `1`,
successor, and `+ _ + 1`. -/
private theorem evalST_agree_rel (B : Nat) {R : Nat → Nat → Prop}
    (h0 : R 0 0) (h1 : R 1 1)
    (hsucc : ∀ a b, R a b → R (a + 1) (b + 1))
    (hadd : ∀ a b c d, R a b → R c d → R (a + c + 1) (b + d + 1))
    (p : SpaceProg) {o₁ o₂ : BitOracle} (ho : o₁.AgreeRel B R o₂) (arg : Nat) :
    (evalST B p o₁ arg = none ∧ evalST B p o₂ arg = none) ∨
    (∃ v t₁ t₂, evalST B p o₁ arg = some (v, t₁) ∧
      evalST B p o₂ arg = some (v, t₂) ∧ R t₁ t₂) := by
  induction B using Nat.strongRecOn generalizing p o₁ o₂ arg with
  | ind B ihB =>
      induction p generalizing o₁ o₂ arg with
      | const k =>
          rw [evalST_eq, evalST_eq]; unfold evalSTInner
          by_cases ha : Nat.size arg ≤ B
          · simp only [ha, ↓reduceIte]
            by_cases hk : Nat.size k ≤ B
            · simp only [hk, ↓reduceIte]; right; exact ⟨k, 1, 1, rfl, rfl, h1⟩
            · left; simp [hk]
          · left; simp [ha]
      | id =>
          rw [evalST_eq, evalST_eq]; unfold evalSTInner
          by_cases ha : Nat.size arg ≤ B
          · simp only [ha, ↓reduceIte]; right; exact ⟨arg, 1, 1, rfl, rfl, h1⟩
          · left; simp [ha]
      | inLen =>
          rw [evalST_eq, evalST_eq]; unfold evalSTInner; rw [← ho.1]
          by_cases ha : Nat.size arg ≤ B
          · simp only [ha, ↓reduceIte]
            by_cases hl : Nat.size o₁.len ≤ B
            · simp only [hl, ↓reduceIte]; right; exact ⟨o₁.len, 1, 1, rfl, rfl, h1⟩
            · left; simp [hl]
          · left; simp [ha]
      | inBit =>
          rw [evalST_eq, evalST_eq]; unfold evalSTInner
          by_cases ha : Nat.size arg ≤ B
          · simp only [ha, ↓reduceIte]
            rcases ho.2 arg ha with ⟨he1, he2⟩ | ⟨b, t1, t2, he1, he2, htle⟩
            · left; simp [he1, he2]
            · rw [he1, he2]; dsimp only
              by_cases hv : Nat.size (if b = true then 1 else 0) ≤ B
              · simp only [hv, ↓reduceIte]
                right; exact ⟨if b then 1 else 0, t1 + 1, t2 + 1, rfl, rfl, hsucc _ _ htle⟩
              · left; simp [hv]
          · left; simp [ha]
      | fst =>
          rw [evalST_eq, evalST_eq]; unfold evalSTInner
          by_cases ha : Nat.size arg ≤ B
          · simp only [ha, ↓reduceIte]; right; exact ⟨arg.unpair.1, 1, 1, rfl, rfl, h1⟩
          · left; simp [ha]
      | snd =>
          rw [evalST_eq, evalST_eq]; unfold evalSTInner
          by_cases ha : Nat.size arg ≤ B
          · simp only [ha, ↓reduceIte]; right; exact ⟨arg.unpair.2, 1, 1, rfl, rfl, h1⟩
          · left; simp [ha]
      | binOp op =>
          rw [evalST_eq, evalST_eq]; unfold evalSTInner
          by_cases ha : Nat.size arg ≤ B
          · simp only [ha, ↓reduceIte]
            by_cases hr : Nat.size (evalBinOp op arg) ≤ B
            · simp only [hr, ↓reduceIte]; right; exact ⟨evalBinOp op arg, 1, 1, rfl, rfl, h1⟩
            · left; simp [hr]
          · left; simp [ha]
      | pair p1 p2 ih1 ih2 =>
          rw [evalST_eq, evalST_eq]; unfold evalSTInner
          by_cases ha : Nat.size arg ≤ B
          · simp only [ha, ↓reduceIte]
            rcases ih1 ho arg with ⟨he1, he2⟩ | ⟨r1, s1, s1', he1, he2, hs1⟩
            · rw [evalST_eq] at he1 he2; left; simp [he1, he2]
            · rw [evalST_eq] at he1 he2; rw [he1, he2]; dsimp only
              rcases ih2 ho arg with ⟨h3, h4⟩ | ⟨r2, s2, s2', h3, h4, hs2⟩
              · rw [evalST_eq] at h3 h4; left; simp [h3, h4]
              · rw [evalST_eq] at h3 h4; rw [h3, h4]; dsimp only
                by_cases hp : Nat.size (Nat.pair r1 r2) ≤ B
                · simp only [hp, ↓reduceIte]
                  right; exact ⟨Nat.pair r1 r2, s1 + s2 + 1, s1' + s2' + 1, rfl, rfl, hadd _ _ _ _ hs1 hs2⟩
                · left; simp [hp]
          · left; simp [ha]
      | comp f g ihf ihg =>
          rw [evalST_eq, evalST_eq]; unfold evalSTInner
          by_cases ha : Nat.size arg ≤ B
          · simp only [ha, ↓reduceIte]
            rcases ihg ho arg with ⟨he1, he2⟩ | ⟨y, s1, s1', he1, he2, hs1⟩
            · rw [evalST_eq] at he1 he2; left; simp [he1, he2]
            · rw [evalST_eq] at he1 he2; rw [he1, he2]; dsimp only
              rcases ihf ho y with ⟨h3, h4⟩ | ⟨z, s2, s2', h3, h4, hs2⟩
              · rw [evalST_eq] at h3 h4; left; simp [h3, h4]
              · rw [evalST_eq] at h3 h4; rw [h3, h4]
                right; exact ⟨z, s1 + s2 + 1, s1' + s2' + 1, rfl, rfl, hadd _ _ _ _ hs1 hs2⟩
          · left; simp [ha]
      | cond c tProg eProg ihc iht ihe =>
          rw [evalST_eq, evalST_eq]; unfold evalSTInner
          by_cases ha : Nat.size arg ≤ B
          · simp only [ha, ↓reduceIte]
            rcases ihc ho arg with ⟨he1, he2⟩ | ⟨b, sc, sc', he1, he2, hsc⟩
            · rw [evalST_eq] at he1 he2; left; simp [he1, he2]
            · rw [evalST_eq] at he1 he2; rw [he1, he2]; dsimp only
              by_cases hb : b ≠ 0
              · rw [ite_eq_left hb, ite_eq_left hb]
                rcases iht ho arg with ⟨h3, h4⟩ | ⟨z, sb, sb', h3, h4, hsb⟩
                · rw [evalST_eq] at h3 h4; left; simp [h3, h4]
                · rw [evalST_eq] at h3 h4; rw [h3, h4]
                  right; exact ⟨z, sc + sb + 1, sc' + sb' + 1, rfl, rfl, hadd _ _ _ _ hsc hsb⟩
              · rw [ite_eq_right hb, ite_eq_right hb]
                rcases ihe ho arg with ⟨h3, h4⟩ | ⟨z, sb, sb', h3, h4, hsb⟩
                · rw [evalST_eq] at h3 h4; left; simp [h3, h4]
                · rw [evalST_eq] at h3 h4; rw [h3, h4]
                  right; exact ⟨z, sc + sb + 1, sc' + sb' + 1, rfl, rfl, hadd _ _ _ _ hsc hsb⟩
          · left; simp [ha]
      | loop step ihs =>
          rw [evalST_eq, evalST_eq]; unfold evalSTInner
          by_cases ha : Nat.size arg ≤ B
          · simp only [ha, ↓reduceIte]
            exact evalLoopAux_agree_rel hsucc hadd (fun a _ => by
              rcases ihs ho a with ⟨he1, he2⟩ | ⟨v, t1, t2, he1, he2, ht⟩
              · rw [evalST_eq] at he1 he2; exact Or.inl ⟨he1, he2⟩
              · rw [evalST_eq] at he1 he2; exact Or.inr ⟨v, t1, t2, he1, he2, ht⟩) _ _ _ _ _ h0
          · left; simp [ha]
      | subInput lenP bitP bodyP _ _ ihbody =>
          rw [evalST_eq, evalST_eq]; unfold evalSTInner
          by_cases ha : Nat.size arg ≤ B
          · simp only [ha, ↓reduceIte]
            by_cases hsub : arg.unpair.1 < B
            · simp only [hsub, ↓reduceDIte]
              have hoSub := BitOracle.agreeRel_mono (le_of_lt hsub) ho
              rcases ihB _ hsub lenP hoSub arg.unpair.2 with ⟨he1, he2⟩ | ⟨vLen, tL1, tL2, he1, he2, htL⟩
              · left; simp [he1, he2]
              · rw [he1, he2]; dsimp only
                let vOrc1 : BitOracle :=
                  { len := vLen
                    bit := fun k =>
                      match evalST arg.unpair.1 bitP o₁ (Nat.pair arg.unpair.2 k) with
                      | some (v, t) => some (v ≠ 0, t)
                      | none => none }
                let vOrc2 : BitOracle :=
                  { len := vLen
                    bit := fun k =>
                      match evalST arg.unpair.1 bitP o₂ (Nat.pair arg.unpair.2 k) with
                      | some (v, t) => some (v ≠ 0, t)
                      | none => none }
                have hvAgree : vOrc1.AgreeRel B R vOrc2 := by
                  refine ⟨rfl, fun k _ => ?_⟩
                  dsimp only [vOrc1, vOrc2]
                  rcases ihB _ hsub bitP hoSub (Nat.pair arg.unpair.2 k) with
                      ⟨hb1, hb2⟩ | ⟨vb, tb1, tb2, hb1, hb2, htb⟩
                  · left; simp [hb1, hb2]
                  · right; exact ⟨decide (vb ≠ 0), tb1, tb2, by simp [hb1], by simp [hb2], htb⟩
                rcases ihbody hvAgree arg.unpair.2 with ⟨h3, h4⟩ | ⟨z, tB1, tB2, h3, h4, htB⟩
                · rw [evalST_eq] at h3 h4
                  simp only [vOrc1, vOrc2, ne_eq, decide_not] at h3 h4
                  left; simp [h3, h4]
                · rw [evalST_eq] at h3 h4
                  dsimp only [vOrc1, vOrc2] at h3 h4
                  rw [h3, h4]
                  right; exact ⟨z, tL1 + tB1 + 1, tL2 + tB2 + 1, rfl, rfl, hadd _ _ _ _ htL htB⟩
            · left; simp [hsub]
          · left; simp [ha]
      | univExec =>
          rw [evalST_eq, evalST_eq]; unfold evalSTInner
          by_cases ha : Nat.size arg ≤ B
          · simp only [ha, ↓reduceIte]
            by_cases hlt : arg.unpair.2.unpair.1 < B
            · simp only [hlt, ↓reduceDIte]
              cases hdec : decodeProg arg.unpair.1 with
              | none => dsimp only; right; exact ⟨0, 1, 1, rfl, rfl, h1⟩
              | some q =>
                  dsimp only
                  have hoReq := BitOracle.agreeRel_mono (le_of_lt hlt) ho
                  rcases ihB _ hlt q hoReq arg.unpair.2.unpair.2 with
                      ⟨he1, he2⟩ | ⟨v', t1', t2', he1, he2, ht'⟩
                  · rw [he1, he2]; right; exact ⟨0, 1, 1, rfl, rfl, h1⟩
                  · rw [he1, he2]; dsimp only
                    by_cases hsv : Nat.size (v' + 1) ≤ B
                    · simp only [hsv, ↓reduceIte]
                      right; exact ⟨v' + 1, t1' + 1, t2' + 1, rfl, rfl, hsucc _ _ ht'⟩
                    · left; simp [hsv]
            · left; simp [hlt]
          · left; simp [ha]

/-- **Scaled Oracle-Agreement Invariance (`evalST_agree_scaled`):**
If `o₁` and `o₂` agree on all bit indices of bit-width `≤ B` with step scaling `C ≥ 1`, then
every `SpaceProg` `p` either fails (`none`) on both or succeeds on both with the exact same
output `v` and `t₂ ≤ C * t₁`. -/
theorem evalST_agree_scaled (B C : Nat) (hC : 1 ≤ C) (p : SpaceProg)
    {o₁ o₂ : BitOracle} (ho : o₁.AgreeScaled B C o₂) (arg : Nat) :
    (evalST B p o₁ arg = none ∧ evalST B p o₂ arg = none) ∨
    (∃ v t₁ t₂, evalST B p o₁ arg = some (v, t₁) ∧
      evalST B p o₂ arg = some (v, t₂) ∧ t₂ ≤ C * t₁) :=
  evalST_agree_rel B (R := fun t₁ t₂ => t₂ ≤ C * t₁) (by omega) (by omega)
    (fun _ _ h => by nlinarith) (fun _ _ _ _ h1 h2 => by nlinarith) p ho arg

/-- **Unscaled Oracle-Agreement Invariance (`evalST_agree`):**
If `o₁` and `o₂` agree on all bit indices of bit-width `≤ B` (regardless of step counts),
then `evalST B p o₁ arg` and `evalST B p o₂ arg` have identical halting and output values. -/
theorem evalST_agree (B : Nat) (p : SpaceProg) {o₁ o₂ : BitOracle}
    (ho : o₁.AgreeUpTo B o₂) (arg : Nat) :
    (evalST B p o₁ arg = none ∧ evalST B p o₂ arg = none) ∨
    (∃ v t₁ t₂, evalST B p o₁ arg = some (v, t₁) ∧ evalST B p o₂ arg = some (v, t₂)) := by
  have hrel : o₁.AgreeRel B (fun _ _ => True) o₂ :=
    ⟨ho.1, fun k hk => (ho.2 k hk).imp id fun ⟨b, t1, t2, h1, h2⟩ => ⟨b, t1, t2, h1, h2, trivial⟩⟩
  exact (evalST_agree_rel B (R := fun _ _ => True) trivial trivial
    (fun _ _ _ => trivial) (fun _ _ _ _ _ _ => trivial) p hrel arg).imp id
    fun ⟨v, t1, t2, h1, h2, _⟩ => ⟨v, t1, t2, h1, h2⟩

/-- Value-focused completion predicate: `EvalOk B p orc arg v` holds iff `evalST B p orc arg`
completes with output value `v` (in some finite number of steps). -/
def EvalOk (B : Nat) (p : SpaceProg) (orc : BitOracle) (arg v : Nat) : Prop :=
  ∃ t, evalST B p orc arg = some (v, t)

/-- **Virtual-Input Composition Theorem (`evalOk_subInput`):**
Given `subB < B` and `B_body ≤ B`: if `lenP` outputs `X.length` at budget `subB`, `bitP` computes
`X.getD k false` at budget `subB` for every `k` with `Nat.size k ≤ B_body`, and `bodyP` outputs
`z` on `wordOracle X` at budget `B_body`, then `subInput lenP bitP bodyP` on `Nat.pair subB innerArg`
outputs `z` at budget `B`. -/
theorem evalOk_subInput {B B_body subB : Nat} (hB : B_body ≤ B) (hsub : subB < B)
    (lenP bitP bodyP : SpaceProg) (orc : BitOracle) (innerArg : Nat) (X : Word) (z : Nat)
    (harg : Nat.size (Nat.pair subB innerArg) ≤ B)
    (hlen : EvalOk subB lenP orc innerArg X.length)
    (hbit : ∀ k, Nat.size k ≤ B_body →
      ∃ vb tb, evalST subB bitP orc (Nat.pair innerArg k) = some (vb, tb) ∧
        (vb ≠ 0 ↔ X.getD k false = true))
    (hbody : EvalOk B_body bodyP (wordOracle X) innerArg z) :
    EvalOk B (.subInput lenP bitP bodyP) orc (Nat.pair subB innerArg) z := by
  rcases hlen with ⟨tLen, hlen⟩
  rcases hbody with ⟨tBody, hbody⟩
  let vOrc : BitOracle :=
    { len := X.length
      bit := fun k =>
        match evalST subB bitP orc (Nat.pair innerArg k) with
        | some (v, t) => some (v ≠ 0, t)
        | none => none }
  have hagree : (wordOracle X).AgreeUpTo B_body vOrc := by
    refine ⟨rfl, fun k hk => ?_⟩
    right
    obtain ⟨vb, tb, hbk, hiff⟩ := hbit k hk
    have hbeq : decide (vb ≠ 0) = X.getD k false :=
      Bool.eq_iff_iff.mpr (by simpa using hiff)
    exact ⟨X.getD k false, 1, tb, rfl, by simp [vOrc, hbk, hbeq]⟩
  have hbodyV : ∃ tBody', evalST B_body bodyP vOrc innerArg = some (z, tBody') := by
    rcases evalST_agree B_body bodyP hagree innerArg with ⟨h1, _⟩ | ⟨v', t1, t2, h1, h2⟩
    · rw [hbody] at h1; cases h1
    · rw [hbody] at h1; simp only [Option.some.injEq, Prod.mk.injEq] at h1
      exact ⟨t2, by rw [h1.1]; exact h2⟩
  rcases hbodyV with ⟨tBody', hbodyV⟩
  have hbodyB : evalST B bodyP vOrc innerArg = some (z, tBody') :=
    evalST_mono_budget hB bodyP vOrc innerArg hbodyV
  refine ⟨tLen + tBody' + 1, ?_⟩
  rw [evalST_eq]; unfold evalSTInner
  simp only [harg, ↓reduceIte, Nat.unpair_pair, hsub, ↓reduceDIte, hlen]
  rw [evalST_eq] at hbodyB
  rw [hbodyB]

/-- Time-tracked virtual-input composition theorem for polynomial-time reductions and `NP`/`NEXP`. -/
theorem evalST_subInput_timed {B B_body subB C : Nat} (hB : B_body ≤ B) (hsub : subB < B)
    (hC : 1 ≤ C) (lenP bitP bodyP : SpaceProg) (orc : BitOracle) (innerArg : Nat)
    (X : Word) (z tLen tBody : Nat)
    (harg : Nat.size (Nat.pair subB innerArg) ≤ B)
    (hlen : evalST subB lenP orc innerArg = some (X.length, tLen))
    (hbit : ∀ k, Nat.size k ≤ B_body →
      ∃ vb tb, evalST subB bitP orc (Nat.pair innerArg k) = some (vb, tb) ∧ tb ≤ C ∧
        (vb ≠ 0 ↔ X.getD k false = true))
    (hbody : evalST B_body bodyP (wordOracle X) innerArg = some (z, tBody)) :
    ∃ tOut, evalST B (.subInput lenP bitP bodyP) orc (Nat.pair subB innerArg) = some (z, tOut) ∧
      tOut ≤ tLen + C * tBody + 1 := by
  let vOrc : BitOracle :=
    { len := X.length
      bit := fun k =>
        match evalST subB bitP orc (Nat.pair innerArg k) with
        | some (v, t) => some (v ≠ 0, t)
        | none => none }
  have hagree : (wordOracle X).AgreeScaled B_body C vOrc := by
    refine ⟨rfl, fun k hk => ?_⟩
    right
    obtain ⟨vb, tb, hbk, htle, hiff⟩ := hbit k hk
    have hbeq : decide (vb ≠ 0) = X.getD k false :=
      Bool.eq_iff_iff.mpr (by simpa using hiff)
    exact ⟨X.getD k false, 1, tb, rfl, by simp [vOrc, hbk, hbeq], by omega⟩
  have hbodyV : ∃ tBody', evalST B_body bodyP vOrc innerArg = some (z, tBody') ∧ tBody' ≤ C * tBody := by
    rcases evalST_agree_scaled B_body C hC bodyP hagree innerArg with
        ⟨h1, _⟩ | ⟨v', t1, t2, h1, h2, htle⟩
    · rw [hbody] at h1; cases h1
    · rw [hbody] at h1; simp only [Option.some.injEq, Prod.mk.injEq] at h1
      exact ⟨t2, by rw [h1.1]; exact h2, by rw [h1.2]; exact htle⟩
  rcases hbodyV with ⟨tBody', hbodyV, htle⟩
  have hbodyB : evalST B bodyP vOrc innerArg = some (z, tBody') :=
    evalST_mono_budget hB bodyP vOrc innerArg hbodyV
  refine ⟨tLen + tBody' + 1, ?_, by omega⟩
  rw [evalST_eq]; unfold evalSTInner
  simp only [harg, ↓reduceIte, Nat.unpair_pair, hsub, ↓reduceDIte, hlen]
  rw [evalST_eq] at hbodyB
  rw [hbodyB]

/-! ### Ergonomic `SpaceProg` Combinators and `EvalOk` Rules -/

/-- Binary-operator application combinator `op(p(arg), q(arg))`. -/
def pBin (op : SpaceBinOp) (p q : SpaceProg) : SpaceProg :=
  .comp (.binOp op) (.pair p q)

/-- Unary-operator application combinator `op(p(arg))`. -/
def pUn (op : SpaceBinOp) (p : SpaceProg) : SpaceProg :=
  .comp (.binOp op) p

/-- Addition combinator. -/
def pAdd (p q : SpaceProg) : SpaceProg := pBin .add p q
/-- Truncated subtraction combinator. -/
def pSub (p q : SpaceProg) : SpaceProg := pBin .sub p q
/-- Multiplication combinator. -/
def pMul (p q : SpaceProg) : SpaceProg := pBin .mul p q
/-- Division combinator. -/
def pDiv (p q : SpaceProg) : SpaceProg := pBin .div p q
/-- Remainder combinator. -/
def pMod (p q : SpaceProg) : SpaceProg := pBin .mod p q
/-- Equality indicator combinator. -/
def pEq (p q : SpaceProg) : SpaceProg := pBin .eq p q
/-- Strict inequality combinator. -/
def pLt (p q : SpaceProg) : SpaceProg := pBin .lt p q
/-- Weak inequality combinator. -/
def pLe (p q : SpaceProg) : SpaceProg := pBin .le p q
/-- Bit extraction combinator `bitAt(p, q)`. -/
def pBitAt (p q : SpaceProg) : SpaceProg := pBin .bitAt p q
/-- Power-of-two combinator `2 ^ p`. -/
def pPow2 (p : SpaceProg) : SpaceProg := pUn .pow2 p
/-- General power combinator `p ^ q`. -/
def pPow (p q : SpaceProg) : SpaceProg := pBin .pow p q
/-- Bit-length combinator `Nat.size p`. -/
def pNatSize (p : SpaceProg) : SpaceProg := pUn .natSize p
/-- Boolean negation combinator (`1` iff `p = 0`). -/
def pNot (p : SpaceProg) : SpaceProg := pEq p (.const 0)
/-- Boolean conjunction combinator (`1` iff `p ≠ 0 ∧ q ≠ 0`). -/
def pAnd (p q : SpaceProg) : SpaceProg := .cond p (.cond q (.const 1) (.const 0)) (.const 0)
/-- Boolean disjunction combinator (`1` iff `p ≠ 0 ∨ q ≠ 0`). -/
def pOr (p q : SpaceProg) : SpaceProg := .cond p (.const 1) (.cond q (.const 1) (.const 0))

/-- `EvalOk` introduction for `const`. -/
theorem evalOk_const {B : Nat} (orc : BitOracle) (arg k : Nat)
    (ha : Nat.size arg ≤ B) (hk : Nat.size k ≤ B) :
    EvalOk B (.const k) orc arg k :=
  ⟨1, by rw [evalST_eq]; simp [evalSTInner, ha, hk]⟩

/-- `EvalOk` introduction for `id`. -/
theorem evalOk_id {B : Nat} (orc : BitOracle) (arg : Nat) (ha : Nat.size arg ≤ B) :
    EvalOk B .id orc arg arg :=
  ⟨1, by rw [evalST_eq]; simp [evalSTInner, ha]⟩

/-- `EvalOk` introduction for `inLen`. -/
theorem evalOk_inLen {B : Nat} (orc : BitOracle) (arg : Nat)
    (ha : Nat.size arg ≤ B) (hl : Nat.size orc.len ≤ B) :
    EvalOk B .inLen orc arg orc.len :=
  ⟨1, by rw [evalST_eq]; simp [evalSTInner, ha, hl]⟩

/-- `EvalOk` introduction for `inBit` on `wordOracle x`. -/
theorem evalOk_inBit_word {B : Nat} (x : Word) (arg : Nat)
    (ha : Nat.size arg ≤ B) (h1 : 1 ≤ B) :
    EvalOk B .inBit (wordOracle x) arg (if x.getD arg false then 1 else 0) :=
  ⟨2, by
    rw [evalST_eq]; unfold evalSTInner
    simp only [ha, ↓reduceIte, wordOracle]
    have hsz : Nat.size (if x.getD arg false = true then 1 else 0) ≤ B := by
      cases x.getD arg false
      · simp
      · simp; omega
    simp only [hsz, ↓reduceIte]⟩

/-- `EvalOk` introduction for `fst`. -/
theorem evalOk_fst {B : Nat} (orc : BitOracle) (arg : Nat) (ha : Nat.size arg ≤ B) :
    EvalOk B .fst orc arg arg.unpair.1 :=
  ⟨1, by rw [evalST_eq]; simp [evalSTInner, ha]⟩

/-- `EvalOk` introduction for `snd`. -/
theorem evalOk_snd {B : Nat} (orc : BitOracle) (arg : Nat) (ha : Nat.size arg ≤ B) :
    EvalOk B .snd orc arg arg.unpair.2 :=
  ⟨1, by rw [evalST_eq]; simp [evalSTInner, ha]⟩

/-- `EvalOk` introduction for `pair`. -/
theorem evalOk_pair {B : Nat} {p q : SpaceProg} {orc : BitOracle} {arg v1 v2 : Nat}
    (ha : Nat.size arg ≤ B)
    (h1 : EvalOk B p orc arg v1) (h2 : EvalOk B q orc arg v2)
    (hp : Nat.size (Nat.pair v1 v2) ≤ B) :
    EvalOk B (.pair p q) orc arg (Nat.pair v1 v2) := by
  rcases h1 with ⟨t1, h1⟩; rcases h2 with ⟨t2, h2⟩
  refine ⟨t1 + t2 + 1, ?_⟩
  rw [evalST_eq] at h1 h2 ⊢; unfold evalSTInner
  simp [ha, h1, h2, hp]

/-- `EvalOk` introduction for `comp`. -/
theorem evalOk_comp {B : Nat} {f g : SpaceProg} {orc : BitOracle} {arg y z : Nat}
    (ha : Nat.size arg ≤ B)
    (hg : EvalOk B g orc arg y) (hf : EvalOk B f orc y z) :
    EvalOk B (.comp f g) orc arg z := by
  rcases hg with ⟨t1, hg⟩; rcases hf with ⟨t2, hf⟩
  refine ⟨t1 + t2 + 1, ?_⟩
  rw [evalST_eq] at hg hf ⊢; unfold evalSTInner
  simp [ha, hg, hf]

/-- `EvalOk` introduction for `cond`. -/
theorem evalOk_cond {B : Nat} {c tProg eProg : SpaceProg} {orc : BitOracle} {arg b z : Nat}
    (ha : Nat.size arg ≤ B)
    (hc : EvalOk B c orc arg b)
    (hb : EvalOk B (if b ≠ 0 then tProg else eProg) orc arg z) :
    EvalOk B (.cond c tProg eProg) orc arg z := by
  rcases hc with ⟨tc, hc⟩; rcases hb with ⟨tb, hb⟩
  refine ⟨tc + tb + 1, ?_⟩
  by_cases hne : b ≠ 0
  · rw [ite_eq_left hne] at hb
    rw [evalST_eq] at hc hb ⊢; unfold evalSTInner
    simp [ha, hc, hne, hb]
  · rw [ite_eq_right hne] at hb
    rw [evalST_eq] at hc hb ⊢; unfold evalSTInner
    simp [ha, hc, hne, hb]

/-- `EvalOk` introduction for `pBin`. -/
theorem evalOk_pBin {B : Nat} {op : SpaceBinOp} {p q : SpaceProg} {orc : BitOracle}
    {arg v1 v2 : Nat} (ha : Nat.size arg ≤ B)
    (h1 : EvalOk B p orc arg v1) (h2 : EvalOk B q orc arg v2)
    (hp : Nat.size (Nat.pair v1 v2) ≤ B)
    (hr : Nat.size (evalBinOp op (Nat.pair v1 v2)) ≤ B) :
    EvalOk B (pBin op p q) orc arg (evalBinOp op (Nat.pair v1 v2)) := by
  apply evalOk_comp ha (evalOk_pair ha h1 h2 hp)
  exact ⟨1, by rw [evalST_eq]; simp [evalSTInner, hp, hr]⟩

/-- `EvalOk` introduction for `pUn`. -/
theorem evalOk_pUn {B : Nat} {op : SpaceBinOp} {p : SpaceProg} {orc : BitOracle}
    {arg v : Nat} (ha : Nat.size arg ≤ B)
    (h1 : EvalOk B p orc arg v)
    (hr : Nat.size (evalBinOp op v) ≤ B) :
    EvalOk B (pUn op p) orc arg (evalBinOp op v) := by
  rcases h1 with ⟨t1, h1⟩
  have hv : Nat.size v ≤ B := evalST_ok_size_le p orc arg v t1 h1
  apply evalOk_comp ha ⟨t1, h1⟩
  exact ⟨1, by rw [evalST_eq]; simp [evalSTInner, hv, hr]⟩

/-- Induction principle for `evalLoopAux`: if a state trajectory `seq : Nat → Nat` advances
along `step` within space budget `B`, `evalLoopAux` terminates at `seq (idx + rem)`. -/
theorem evalLoopAux_spec {B : Nat} {step : SpaceProg} {orc : BitOracle}
    (seq : Nat → Nat) (rem idx steps : Nat)
    (hsize : ∀ k ≤ rem, Nat.size (seq (idx + k)) ≤ B)
    (hstep : ∀ k < rem,
      Nat.size (Nat.pair (idx + k) (seq (idx + k))) ≤ B ∧
      EvalOk B step orc (Nat.pair (idx + k) (seq (idx + k))) (seq (idx + k + 1))) :
    ∃ t, evalLoopAux B (evalSTInner B (fun B' _ q o a => evalST B' q o a) step orc)
      rem idx (seq idx) steps = some (seq (idx + rem), t) := by
  induction rem generalizing idx steps with
  | zero =>
      refine ⟨steps + 1, ?_⟩
      simp only [evalLoopAux, Nat.add_zero]
      have h0 : Nat.size (seq idx) ≤ B := by simpa using hsize 0 (le_refl 0)
      simp [h0]
  | succ rem ih =>
      simp only [evalLoopAux]
      rcases hstep 0 (Nat.succ_pos rem) with ⟨harg0, ⟨t0, hst0⟩⟩
      simp only [Nat.add_zero] at harg0 hst0
      rw [evalST_eq] at hst0
      have hsz1 : Nat.size (seq (idx + 1)) ≤ B := hsize 1 (by omega)
      simp only [harg0, ↓reduceIte, hst0, hsz1]
      have hrec := ih (idx + 1) (steps + t0 + 1)
        (fun k hk => by
          have h := hsize (k + 1) (by omega)
          rwa [show idx + (k + 1) = idx + 1 + k by omega] at h)
        (fun k hk => by
          have hk' := hstep (k + 1) (by omega)
          have hidx : idx + (k + 1) = idx + 1 + k := by omega
          rwa [hidx] at hk')
      rwa [show idx + 1 + rem = idx + (rem + 1) by omega] at hrec

/-- `EvalOk` introduction for `loop` given a concrete state trajectory `seq : Nat → Nat`. -/
theorem evalOk_loop {B : Nat} {step : SpaceProg} {orc : BitOracle}
    (count : Nat) (seq : Nat → Nat)
    (harg : Nat.size (Nat.pair count (seq 0)) ≤ B)
    (hsize : ∀ k ≤ count, Nat.size (seq k) ≤ B)
    (hstep : ∀ k < count,
      Nat.size (Nat.pair k (seq k)) ≤ B ∧
      EvalOk B step orc (Nat.pair k (seq k)) (seq (k + 1))) :
    EvalOk B (.loop step) orc (Nat.pair count (seq 0)) (seq count) := by
  obtain ⟨t, ht⟩ := evalLoopAux_spec (B := B) (step := step) (orc := orc) seq count 0 0
    (fun k hk => by simpa using hsize k hk)
    (fun k hk => by simpa using hstep k hk)
  refine ⟨t, ?_⟩
  rw [evalST_eq]; unfold evalSTInner
  simp only [harg, ↓reduceIte, Nat.unpair_pair]
  simpa using ht

/-! ## Section 2: Complexity Classes, Logspace Transducers, and Space Hierarchy `PSPACE ⊊ EXPSPACE` -/

/-- `DecidesInSpace p S L` holds iff `SpaceProg` `p` decides `L` on every word `x` within
bit-width space budget `S x.length`. -/
def DecidesInSpace (p : SpaceProg) (S : Nat → Nat) (L : Word → Prop) : Prop :=
  ∀ x : Word, ∃ v t, evalST (S x.length) p (wordOracle x) 0 = some (v, t) ∧ (v ≠ 0 ↔ L x)

/-- Deterministic space class `DSPACE(S)`. -/
def InDSPACE (S : Nat → Nat) (L : Word → Prop) : Prop :=
  ∃ p : SpaceProg, DecidesInSpace p S L

/-- Deterministic logarithmic space `L`. -/
def InL (L : Word → Prop) : Prop :=
  ∃ c : Nat, InDSPACE (fun n => c * Nat.size n + c) L

/-- Deterministic polynomial space `PSPACE`. -/
def InPSPACE (L : Word → Prop) : Prop :=
  ∃ c k : Nat, InDSPACE (fun n => c * (n + 1) ^ k + c) L

/-- Deterministic exponential space `EXPSPACE`. -/
def InEXPSPACE (L : Word → Prop) : Prop :=
  ∃ c k : Nat, InDSPACE (fun n => 2 ^ (c * (n + 1) ^ k + c)) L

/-- `DecidesInTime p T L` holds iff `p` decides `L` on every word `x` within both space and
step-count budget `T x.length`. -/
def DecidesInTime (p : SpaceProg) (T : Nat → Nat) (L : Word → Prop) : Prop :=
  ∀ x : Word, ∃ v t, evalST (T x.length) p (wordOracle x) 0 = some (v, t) ∧ t ≤ T x.length ∧
    (v ≠ 0 ↔ L x)

/-- Deterministic time class `DTIME(T)`. -/
def InDTIME (T : Nat → Nat) (L : Word → Prop) : Prop :=
  ∃ p : SpaceProg, DecidesInTime p T L

/-- Deterministic polynomial time `P`. -/
def InP (L : Word → Prop) : Prop :=
  ∃ c k : Nat, InDTIME (fun n => c * (n + 1) ^ k + c) L

/-- Nondeterministic polynomial time `NP`: there exists a total polynomial-time `SpaceProg`
verifier `V` that halts within space and time `T(|x|) = c * (|x| + 1) ^ k + c` on every witness
`w` of length `T(|x|)` and accepts some witness iff `L x`. -/
def InNP (L : Word → Prop) : Prop :=
  ∃ (V : SpaceProg) (c k : Nat),
    (∀ x w : Word, w.length = c * (x.length + 1) ^ k + c →
      ∃ v t, evalST (c * (x.length + 1) ^ k + c) V (wordOracle (x ++ w)) 0 = some (v, t) ∧
        t ≤ c * (x.length + 1) ^ k + c) ∧
    (∀ x : Word, L x ↔ ∃ w : Word, w.length = c * (x.length + 1) ^ k + c ∧
      ∃ v t, evalST (c * (x.length + 1) ^ k + c) V (wordOracle (x ++ w)) 0 = some (v, t) ∧
        v ≠ 0)

/-- Nondeterministic exponential time `NEXP`: there exists a total exponential-time `SpaceProg`
verifier `V` that halts within space and time `E(|x|) = 2 ^ (c * (|x| + 1) ^ k + c)` on every
witness `w` of length `E(|x|)` and accepts some witness iff `L x`. -/
def InNEXP (L : Word → Prop) : Prop :=
  ∃ (V : SpaceProg) (c k : Nat),
    (∀ x w : Word, w.length = 2 ^ (c * (x.length + 1) ^ k + c) →
      ∃ v t, evalST (2 ^ (c * (x.length + 1) ^ k + c)) V (wordOracle (x ++ w)) 0 = some (v, t) ∧
        t ≤ 2 ^ (c * (x.length + 1) ^ k + c)) ∧
    (∀ x : Word, L x ↔ ∃ w : Word, w.length = 2 ^ (c * (x.length + 1) ^ k + c) ∧
      ∃ v t, evalST (2 ^ (c * (x.length + 1) ^ k + c)) V (wordOracle (x ++ w)) 0 = some (v, t) ∧
        v ≠ 0)

/-- Monotonicity of `InDSPACE` in the space bound. -/
theorem inDSPACE_mono {S₁ S₂ : Nat → Nat} {L : Word → Prop}
    (hS : ∀ n, S₁ n ≤ S₂ n) (hL : InDSPACE S₁ L) : InDSPACE S₂ L := by
  rcases hL with ⟨p, hp⟩
  refine ⟨p, fun x => ?_⟩
  rcases hp x with ⟨v, t, hrun, hiff⟩
  exact ⟨v, t, evalST_mono_budget (hS x.length) p (wordOracle x) 0 hrun, hiff⟩

/-- Every `InP` language belongs to `InPSPACE`. -/
theorem inP_subset_inPSPACE {L : Word → Prop} (hL : InP L) : InPSPACE L := by
  rcases hL with ⟨c, k, p, hp⟩
  exact ⟨c, k, p, fun x => let ⟨v, t, hr, _, hi⟩ := hp x; ⟨v, t, hr, hi⟩⟩

/-- Concrete bit-indexed logspace transducer computing a word function `X ↦ f(X)` in space
`c * Nat.size |X| + c`. -/
structure LogspaceTransducer where
  -- Program computing the output length `|f(X)|` on `(wordOracle X, 0)`.
  lenProg : SpaceProg
  -- Program computing bit `j` of `f(X)` on `(wordOracle X, j)`.
  bitProg : SpaceProg
  -- Constant `c` governing the logarithmic space bound `c * Nat.size |X| + c`.
  spaceC : Nat
  -- `lenProg` succeeds on every input word `X`.
  len_ok : ∀ X : Word, ∃ L t,
    evalST (spaceC * Nat.size X.length + spaceC) lenProg (wordOracle X) 0 = some (L, t)
  -- `bitProg` succeeds on every index `j` whose bit-width fits in the logspace budget.
  bit_ok : ∀ (X : Word) (j : Nat), Nat.size j ≤ spaceC * Nat.size X.length + spaceC →
    ∃ b t, evalST (spaceC * Nat.size X.length + spaceC) bitProg (wordOracle X) j = some (b, t)

/-- Extract the output length of a `LogspaceTransducer` on input `X`. -/
noncomputable def LogspaceTransducer.evalLen (f : LogspaceTransducer) (X : Word) : Nat :=
  Classical.choose (f.len_ok X)

/-- Specification of `LogspaceTransducer.evalLen`. -/
theorem LogspaceTransducer.evalLen_spec (f : LogspaceTransducer) (X : Word) :
    EvalOk (f.spaceC * Nat.size X.length + f.spaceC) f.lenProg (wordOracle X) 0 (f.evalLen X) :=
  Classical.choose_spec (f.len_ok X)

/-- Bit-width of `f.evalLen X` is bounded by the transducer's logspace budget. -/
theorem LogspaceTransducer.size_evalLen_le (f : LogspaceTransducer) (X : Word) :
    Nat.size (f.evalLen X) ≤ f.spaceC * Nat.size X.length + f.spaceC := by
  rcases f.evalLen_spec X with ⟨t, ht⟩
  exact evalST_ok_size_le f.lenProg (wordOracle X) 0 (f.evalLen X) t ht

/-- Extract the `j`-th output bit of a `LogspaceTransducer` on input `X`. -/
noncomputable def LogspaceTransducer.evalBit (f : LogspaceTransducer) (X : Word) (j : Nat) : Bool :=
  if h : Nat.size j ≤ f.spaceC * Nat.size X.length + f.spaceC then
    decide (Classical.choose (f.bit_ok X j h) ≠ 0)
  else false

/-- Specification of `LogspaceTransducer.evalBit` for every in-budget index `j`. -/
theorem LogspaceTransducer.evalBit_spec (f : LogspaceTransducer) (X : Word) {j : Nat}
    (hj : Nat.size j ≤ f.spaceC * Nat.size X.length + f.spaceC) :
    ∃ b t, evalST (f.spaceC * Nat.size X.length + f.spaceC) f.bitProg (wordOracle X) j = some (b, t) ∧
      (b ≠ 0 ↔ f.evalBit X j = true) := by
  unfold LogspaceTransducer.evalBit
  simp only [hj, ↓reduceDIte]
  rcases Classical.choose_spec (f.bit_ok X j hj) with ⟨t, ht⟩
  exact ⟨Classical.choose (f.bit_ok X j hj), t, ht, by simp⟩

/-- Complete output word `f(X)` produced by a `LogspaceTransducer` on input `X`. -/
noncomputable def LogspaceTransducer.evalWord (f : LogspaceTransducer) (X : Word) : Word :=
  List.ofFn fun j : Fin (f.evalLen X) => f.evalBit X j.val

/-- Length of `f.evalWord X` equals `f.evalLen X`. -/
@[simp] theorem LogspaceTransducer.evalWord_length (f : LogspaceTransducer) (X : Word) :
    (f.evalWord X).length = f.evalLen X := by
  simp [LogspaceTransducer.evalWord]

/-- Bit lookup on `f.evalWord X` agrees with `f.evalBit X j` for every `j < f.evalLen X`. -/
theorem LogspaceTransducer.evalWord_getD (f : LogspaceTransducer) (X : Word) {j : Nat}
    (hj : j < f.evalLen X) :
    (f.evalWord X).getD j false = f.evalBit X j := by
  unfold LogspaceTransducer.evalWord
  simp only [List.getD_eq_getElem?_getD]
  rw [List.getElem?_eq_getElem (by simpa using hj)]
  simp

/-- Logspace many-one reducibility `L₁ ≤_m^L L₂`. -/
def LogspaceManyOneRed (L₁ L₂ : Word → Prop) : Prop :=
  ∃ f : LogspaceTransducer, ∀ x : Word, L₁ x ↔ L₂ (f.evalWord x)

/-! ### Reusable Unary Prefix Scanner and Unconditional Space Hierarchy (`PSPACE ⊊ EXPSPACE`) -/

/-- Step program for `leadingOnesFromProg`: given `Nat.pair idx (Nat.pair off (Nat.pair done cnt))`,
scans consecutive `true` bits starting at offset `off`. -/
def leadingOnesFromStepProg : SpaceProg :=
  let idx := SpaceProg.fst
  let st := SpaceProg.snd
  let off := .comp .fst st
  let rest := .comp .snd st
  let done := .comp .fst rest
  let cnt := .comp .snd rest
  let pos := pAdd off idx
  let inB := pLt pos .inLen
  let bit := .comp .inBit pos
  .cond done st
    (.cond inB
      (.cond bit
        (.pair off (.pair (.const 0) (pAdd cnt (.const 1))))
        (.pair off (.pair (.const 1) cnt)))
      (.pair off (.pair (.const 1) cnt)))

/-- `SpaceProg` counting consecutive `true` bits of the active input starting at offset `arg`. -/
def leadingOnesFromProg : SpaceProg :=
  let init := .pair .id (.pair (.const 0) (.const 0))
  .comp .snd (.comp .snd (.comp (.loop leadingOnesFromStepProg) (.pair .inLen init)))

/-- `SpaceProg` counting leading `true` bits of the active input starting at index `0`. -/
def leadingOnesProg : SpaceProg :=
  .comp leadingOnesFromProg (.const 0)

/-- Reference function counting leading `true` bits of a binary word. -/
def leadingOnesCount : Word → Nat
  | [] => 0
  | false :: _ => 0
  | true :: rest => leadingOnesCount rest + 1

/-- `leadingOnesCount` on `unary k ++ rest` equals `k`. -/
@[simp] theorem leadingOnesCount_unary (k : Nat) (rest : Word) :
    leadingOnesCount (unary k ++ rest) = k := by
  induction k with
  | zero => simp [unary, leadingOnesCount]
  | succ k ih =>
      simp only [unary, List.replicate_succ, List.cons_append, leadingOnesCount]
      rw [show List.replicate k true ++ [false] ++ rest = unary k ++ rest from rfl, ih]

/-- `leadingOnesCount x` never exceeds `x.length`. -/
theorem leadingOnesCount_le_length (x : Word) : leadingOnesCount x ≤ x.length := by
  induction x with
  | nil => simp [leadingOnesCount]
  | cons b bs ih => cases b <;> (simp [leadingOnesCount]; try omega)

/-- Bit characterization of `leadingOnesCount`: bits strictly below `leadingOnesCount x` are `true`,
and if `leadingOnesCount x < x.length` then bit `leadingOnesCount x` is `false`. -/
theorem getD_leadingOnesCount (x : Word) :
    (∀ j < leadingOnesCount x, x.getD j false = true) ∧
    (leadingOnesCount x < x.length → x.getD (leadingOnesCount x) false = false) := by
  induction x with
  | nil => simp [leadingOnesCount]
  | cons b bs ih =>
      cases b with
      | false =>
          constructor
          · intro j hj; simp [leadingOnesCount] at hj
          · intro _; simp [leadingOnesCount]
      | true =>
          constructor
          · intro j hj
            cases j with
            | zero => simp
            | succ j =>
                simp only [leadingOnesCount] at hj
                simpa using ih.1 j (by omega)
          · intro hlt
            simp only [leadingOnesCount, List.length_cons] at hlt ⊢
            simpa using ih.2 (by omega)

/-- Relating `parseUnary w` to `leadingOnesCount w`. -/
theorem parseUnary_eq_leadingOnesCount (w : Word) :
    (leadingOnesCount w < w.length →
      parseUnary w = some (leadingOnesCount w, w.drop (leadingOnesCount w + 1))) ∧
    (w.length ≤ leadingOnesCount w → parseUnary w = none) := by
  induction w with
  | nil => simp [leadingOnesCount, parseUnary]
  | cons b bs ih =>
      cases b with
      | false =>
          constructor
          · intro _; simp [leadingOnesCount, parseUnary]
          · intro h; simp [leadingOnesCount] at h
      | true =>
          constructor
          · intro hlt
            simp only [leadingOnesCount, List.length_cons] at hlt ⊢
            rw [parseUnary, ih.1 (by omega)]
            simp
          · intro hge
            simp only [leadingOnesCount, List.length_cons] at hge ⊢
            rw [parseUnary, ih.2 (by omega)]

/-- Helper: `(x.drop off).getD j false = x.getD (off + j) false`. -/
private theorem getD_drop_eq (x : Word) (off j : Nat) :
    (x.drop off).getD j false = x.getD (off + j) false := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_drop]

/-- Correctness and space bound of `leadingOnesFromProg` on any word `x` and offset `off ≤ x.length`:
succeeds within space `16 * Nat.size x.length + 32` and returns `leadingOnesCount (x.drop off)`. -/
theorem leadingOnesFromProg_spec {B : Nat} (x : Word) (off : Nat) (hoff : off ≤ x.length)
    (hB : 16 * Nat.size x.length + 32 ≤ B) :
    EvalOk B leadingOnesFromProg (wordOracle x) off (leadingOnesCount (x.drop off)) := by
  have h1 : 1 ≤ B := by omega
  have hlen_sz : Nat.size x.length ≤ B := by omega
  have hoff_sz : Nat.size off ≤ Nat.size x.length := Nat.size_le_size hoff
  have hoff_B : Nat.size off ≤ B := by omega
  let L := leadingOnesCount (x.drop off)
  have hL_le_drop : L ≤ (x.drop off).length := leadingOnesCount_le_length (x.drop off)
  have hL_le : off + L ≤ x.length := by simp at hL_le_drop; omega
  have hL_sz : Nat.size L ≤ Nat.size x.length := Nat.size_le_size (by omega)
  let seq : Nat → Nat := fun k =>
    if k ≤ L then Nat.pair off (Nat.pair 0 k) else Nat.pair off (Nat.pair 1 L)
  have hseq_sz : ∀ k ≤ x.length, Nat.size (seq k) ≤ 4 * Nat.size x.length + 4 := by
    intro k hk
    dsimp only [seq]
    split_ifs
    · have hk_sz : Nat.size k ≤ Nat.size x.length := Nat.size_le_size hk
      have hinner := size_pair_le 0 k
      have houter := size_pair_le off (Nat.pair 0 k)
      simp at hinner; omega
    · have hinner := size_pair_le 1 L
      have houter := size_pair_le off (Nat.pair 1 L)
      simp at hinner; omega
  have harg_sz : ∀ k ≤ x.length, Nat.size (Nat.pair k (seq k)) ≤ 8 * Nat.size x.length + 8 := by
    intro k hk
    have h1' := size_pair_le k (seq k)
    have hk_sz : Nat.size k ≤ Nat.size x.length := Nat.size_le_size hk
    have hs := hseq_sz k hk
    omega
  have hloop : EvalOk B (.loop leadingOnesFromStepProg) (wordOracle x)
      (Nat.pair x.length (seq 0)) (seq x.length) := by
    apply evalOk_loop x.length seq
    · have := size_pair_le x.length (seq 0); have := hseq_sz 0 (Nat.zero_le _); omega
    · intro k hk; have := hseq_sz k hk; omega
    · intro k hk
      have ha : Nat.size (Nat.pair k (seq k)) ≤ B := by have := harg_sz k (le_of_lt hk); omega
      refine ⟨ha, ?_⟩
      unfold leadingOnesFromStepProg
      have hst : EvalOk B .snd (wordOracle x) (Nat.pair k (seq k)) (seq k) := by
        simpa [Nat.unpair_pair] using evalOk_snd (wordOracle x) (Nat.pair k (seq k)) ha
      have hst_sz : Nat.size (seq k) ≤ B := by have := hseq_sz k (le_of_lt hk); omega
      have hidx : EvalOk B .fst (wordOracle x) (Nat.pair k (seq k)) k := by
        simpa [Nat.unpair_pair] using evalOk_fst (wordOracle x) (Nat.pair k (seq k)) ha
      have hk_sz : Nat.size k ≤ Nat.size x.length := Nat.size_le_size (le_of_lt hk)
      by_cases hkL : k ≤ L
      · have hseqk : seq k = Nat.pair off (Nat.pair 0 k) := by simp [seq, hkL]
        have hinner_sz : Nat.size (Nat.pair 0 k) ≤ B := by
          have := size_pair_le 0 k; simp at this; omega
        have hoff_e : EvalOk B (.comp .fst .snd) (wordOracle x) (Nat.pair k (seq k)) off := by
          apply evalOk_comp ha hst
          rw [hseqk]
          simpa [Nat.unpair_pair] using
            evalOk_fst (wordOracle x) (Nat.pair off (Nat.pair 0 k)) (by rwa [← hseqk])
        have hrest_e : EvalOk B (.comp .snd .snd) (wordOracle x) (Nat.pair k (seq k)) (Nat.pair 0 k) := by
          apply evalOk_comp ha hst
          rw [hseqk]
          simpa [Nat.unpair_pair] using
            evalOk_snd (wordOracle x) (Nat.pair off (Nat.pair 0 k)) (by rwa [← hseqk])
        have hdone : EvalOk B (.comp .fst (.comp .snd .snd)) (wordOracle x) (Nat.pair k (seq k)) 0 := by
          apply evalOk_comp ha hrest_e
          simpa [Nat.unpair_pair] using evalOk_fst (wordOracle x) (Nat.pair 0 k) hinner_sz
        have hcnt : EvalOk B (.comp .snd (.comp .snd .snd)) (wordOracle x) (Nat.pair k (seq k)) k := by
          apply evalOk_comp ha hrest_e
          simpa [Nat.unpair_pair] using evalOk_snd (wordOracle x) (Nat.pair 0 k) hinner_sz
        apply evalOk_cond ha hdone
        simp only [ne_eq, not_true_eq_false, ↓reduceIte]
        have hpair_ok : Nat.size (Nat.pair off k) ≤ B := by
          have := size_pair_le off k; omega
        have hpos_sz : Nat.size (off + k) ≤ Nat.size x.length + 1 := by
          have := size_add_le off k; omega
        have hpos : EvalOk B (pAdd (.comp .fst .snd) .fst) (wordOracle x) (Nat.pair k (seq k)) (off + k) := by
          simpa [pAdd, evalBinOp, Nat.unpair_pair] using
            evalOk_pBin (op := .add) ha hoff_e hidx hpair_ok
              (by simpa [evalBinOp, Nat.unpair_pair] using le_trans hpos_sz (by omega))
        have hpair_inB : Nat.size (Nat.pair (off + k) x.length) ≤ B := by
          have := size_pair_le (off + k) x.length; omega
        have hinB : EvalOk B (pLt (pAdd (.comp .fst .snd) .fst) .inLen) (wordOracle x)
            (Nat.pair k (seq k)) (if off + k < x.length then 1 else 0) := by
          simpa [pLt, evalBinOp, Nat.unpair_pair] using
            evalOk_pBin (op := .lt) ha hpos (evalOk_inLen _ _ ha hlen_sz) hpair_inB
              (by simp only [evalBinOp, Nat.unpair_pair]; split_ifs <;> (simp; try omega))
        apply evalOk_cond ha hinB
        by_cases hlt : k < L
        · have hpos_lt : off + k < x.length := by omega
          simp only [hpos_lt, ↓reduceIte, ne_eq, one_ne_zero, not_false_eq_true]
          have hbit : EvalOk B (.comp .inBit (pAdd (.comp .fst .snd) .fst)) (wordOracle x)
              (Nat.pair k (seq k)) (if x.getD (off + k) false then 1 else 0) :=
            evalOk_comp ha hpos (evalOk_inBit_word x (off + k) (by omega) h1)
          have htrue : x.getD (off + k) false = true := by
            rw [← getD_drop_eq]; exact (getD_leadingOnesCount (x.drop off)).1 k hlt
          apply evalOk_cond ha hbit
          simp only [htrue, ↓reduceIte, ne_eq, one_ne_zero, not_false_eq_true]
          have hseq1 : seq (k + 1) = Nat.pair off (Nat.pair 0 (k + 1)) := by
            simp [seq, show k + 1 ≤ L by omega]
          rw [hseq1]
          have hk1_sz : Nat.size (k + 1) ≤ Nat.size x.length := Nat.size_le_size (by omega)
          have hpair_k1 : Nat.size (Nat.pair k 1) ≤ B := by
            have := size_pair_le k 1; simp at this; omega
          have hadd1 : EvalOk B (pAdd (.comp .snd (.comp .snd .snd)) (.const 1)) (wordOracle x)
              (Nat.pair k (seq k)) (k + 1) := by
            simpa [pAdd, evalBinOp, Nat.unpair_pair] using
              evalOk_pBin (op := .add) ha hcnt (evalOk_const _ _ 1 ha (by simp; omega)) hpair_k1
                (by simpa [evalBinOp, Nat.unpair_pair] using le_trans hk1_sz (by omega))
          have hinner1_sz : Nat.size (Nat.pair 0 (k + 1)) ≤ B := by
            have := size_pair_le 0 (k + 1); simp at this; omega
          have hinner1 := evalOk_pair ha (evalOk_const _ _ 0 ha (by simp)) hadd1 hinner1_sz
          have houter1_sz : Nat.size (Nat.pair off (Nat.pair 0 (k + 1))) ≤ B := by
            have := size_pair_le off (Nat.pair 0 (k + 1)); have := size_pair_le 0 (k + 1)
            simp at this; omega
          exact evalOk_pair ha hoff_e hinner1 houter1_sz
        · have hkeq : k = L := by omega
          subst k
          have hseq1 : seq (L + 1) = Nat.pair off (Nat.pair 1 L) := by
            simp [seq]
          have hinner1_sz : Nat.size (Nat.pair 1 L) ≤ B := by
            have := size_pair_le 1 L; simp at this; omega
          have houter1_sz : Nat.size (Nat.pair off (Nat.pair 1 L)) ≤ B := by
            have := size_pair_le off (Nat.pair 1 L); have := size_pair_le 1 L; simp at this; omega
          have hpair_done :
              EvalOk B (.pair (.comp .fst .snd) (.pair (.const 1) (.comp .snd (.comp .snd .snd))))
                (wordOracle x) (Nat.pair L (seq L)) (seq (L + 1)) := by
            rw [hseq1]
            exact evalOk_pair ha hoff_e
              (evalOk_pair ha (evalOk_const _ _ 1 ha (by simp; omega)) hcnt hinner1_sz) houter1_sz
          by_cases hpos_lt : off + L < x.length
          · simp only [hpos_lt, ↓reduceIte, ne_eq, one_ne_zero, not_false_eq_true]
            have hbit : EvalOk B (.comp .inBit (pAdd (.comp .fst .snd) .fst)) (wordOracle x)
                (Nat.pair L (seq L)) (if x.getD (off + L) false then 1 else 0) :=
              evalOk_comp ha hpos (evalOk_inBit_word x (off + L) (by omega) h1)
            have hfalse : x.getD (off + L) false = false := by
              rw [← getD_drop_eq]
              exact (getD_leadingOnesCount (x.drop off)).2 (by simp; omega)
            apply evalOk_cond ha hbit
            simp only [hfalse, Bool.false_eq_true, ↓reduceIte, ne_eq, not_true_eq_false]
            exact hpair_done
          · simp only [hpos_lt, ↓reduceIte, ne_eq, not_true_eq_false]
            exact hpair_done
      · have hseqk : seq k = Nat.pair off (Nat.pair 1 L) := by simp [seq, hkL]
        have hseq1 : seq (k + 1) = Nat.pair off (Nat.pair 1 L) := by
          simp [seq, show ¬ k + 1 ≤ L by omega]
        have hinner_sz : Nat.size (Nat.pair 1 L) ≤ B := by
          have := size_pair_le 1 L; simp at this; omega
        have hrest_e : EvalOk B (.comp .snd .snd) (wordOracle x) (Nat.pair k (seq k)) (Nat.pair 1 L) := by
          apply evalOk_comp ha hst
          rw [hseqk]
          simpa [Nat.unpair_pair] using
            evalOk_snd (wordOracle x) (Nat.pair off (Nat.pair 1 L)) (by rwa [← hseqk])
        have hdone : EvalOk B (.comp .fst (.comp .snd .snd)) (wordOracle x) (Nat.pair k (seq k)) 1 := by
          apply evalOk_comp ha hrest_e
          simpa [Nat.unpair_pair] using evalOk_fst (wordOracle x) (Nat.pair 1 L) hinner_sz
        apply evalOk_cond ha hdone
        simp only [ne_eq, one_ne_zero, not_false_eq_true, ↓reduceIte, hseq1, ← hseqk]
        exact hst
  have h00 : seq 0 = Nat.pair off (Nat.pair 0 0) := by simp [seq]
  have hinit_inner : EvalOk B (.pair .id (.pair (.const 0) (.const 0))) (wordOracle x) off (seq 0) := by
    rw [h00]
    apply evalOk_pair hoff_B (evalOk_id _ off hoff_B)
    · exact evalOk_pair hoff_B (evalOk_const _ off 0 hoff_B (by simp))
        (evalOk_const _ off 0 hoff_B (by simp)) (by simp [Nat.pair])
    · have h0pair : Nat.size (Nat.pair 0 0) = 0 := by simp [Nat.pair]
      have := size_pair_le off (Nat.pair 0 0)
      rw [h0pair] at this; omega
  have hinit : EvalOk B (.pair .inLen (.pair .id (.pair (.const 0) (.const 0)))) (wordOracle x)
      off (Nat.pair x.length (seq 0)) := by
    apply evalOk_pair hoff_B (evalOk_inLen _ off hoff_B hlen_sz) hinit_inner
    simp only [wordOracle_len]
    have := size_pair_le x.length (seq 0); have := hseq_sz 0 (Nat.zero_le _); omega
  have hcomp1 := evalOk_comp hoff_B hinit hloop
  have hfinal_sz : Nat.size (seq x.length) ≤ B := by have := hseq_sz x.length (le_refl _); omega
  have hcomp2 := evalOk_comp hoff_B hcomp1 (evalOk_snd (wordOracle x) (seq x.length) hfinal_sz)
  have hsnd_sz : Nat.size (seq x.length).unpair.2 ≤ B := le_trans (size_unpair_le _).2 hfinal_sz
  have hfinal_val : (seq x.length).unpair.2.unpair.2 = L := by
    dsimp only [seq]
    split_ifs with h
    · have : x.length = L := by omega
      simp [Nat.unpair_pair, this]
    · simp [Nat.unpair_pair]
  change EvalOk B leadingOnesFromProg (wordOracle x) off L
  rw [← hfinal_val]
  exact evalOk_comp hoff_B hcomp2 (evalOk_snd (wordOracle x) (seq x.length).unpair.2 hsnd_sz)

/-- Correctness and space bound of `leadingOnesProg` on any word `x`:
succeeds within space `16 * Nat.size x.length + 32` and returns `leadingOnesCount x`. -/
theorem leadingOnesProg_spec {B : Nat} (x : Word)
    (hB : 16 * Nat.size x.length + 32 ≤ B) :
    EvalOk B leadingOnesProg (wordOracle x) 0 (leadingOnesCount x) := by
  have h := leadingOnesFromProg_spec x 0 (Nat.zero_le _) hB
  simpa [leadingOnesProg] using
    evalOk_comp (by simp) (evalOk_const (wordOracle x) 0 0 (by simp) (by simp)) h

/-- Concrete `EXPSPACE` diagonalizer against all polynomial-space `SpaceProg` deciders:
reads `code := leadingOnesProg`, sets `reqB := 2 ^ (inLen + 1)`, simulates `code` at budget
`reqB` via `univExec`, and outputs `1` iff the simulated run succeeded with output `0`. -/
def expDiagProg : SpaceProg :=
  let reqB := pPow2 (pAdd .inLen (.const 1))
  let simRes := .comp .univExec (.pair leadingOnesProg (.pair reqB (.const 0)))
  pEq simRes (.const 1)

/-- The concrete exponential-space diagonal language `D_exp` decided by `expDiagProg` at space
`2 ^ (n + 6)`. -/
def expDiagLang (x : Word) : Prop :=
  ∃ v t, evalST (2 ^ (x.length + 6)) expDiagProg (wordOracle x) 0 = some (v, t) ∧ v ≠ 0

/-- Arithmetic lemma: `16 * (n + 1) + 32 ≤ 2 ^ (n + 6)` for every `n`. -/
private theorem exp_space_slack (n : Nat) : 16 * (n + 1) + 32 ≤ 2 ^ (n + 6) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
      rw [show n + 1 + 6 = (n + 6) + 1 by omega, pow_succ]
      omega

/-- Elementary quadratic-vs-exponential domination: `M ^ 2 + 1 ≤ 4 ^ M` for every `M`. -/
private theorem sq_add_one_le_four_pow (M : Nat) : M ^ 2 + 1 ≤ 4 ^ M := by
  induction M with
  | zero => norm_num
  | succ M ih =>
      rw [pow_succ 4 M]
      have hM : M ≤ M ^ 2 := Nat.le_self_pow (by omega) M
      nlinarith

/-- Elementary linear-vs-exponential domination: `M * (m + 2) ≤ 2 ^ m` whenever `2 * M + 4 ≤ m`. -/
private theorem mul_le_two_pow_of_ge (M m : Nat) (hm : 2 * M + 4 ≤ m) :
    M * (m + 2) ≤ 2 ^ m := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
  clear hm
  induction d with
  | zero =>
      have h4 : M ^ 2 + 1 ≤ 4 ^ M := sq_add_one_le_four_pow M
      have hpow : 2 ^ (2 * M + 4) = 16 * 4 ^ M := by
        rw [pow_add, show 2 ^ (2 * M) = (2 ^ 2) ^ M by rw [← Nat.pow_mul]]
        norm_num
        ring
      rw [Nat.add_zero, hpow]
      nlinarith
  | succ d ih =>
      have hpow : 2 ^ (2 * M + 4 + (d + 1)) = 2 * 2 ^ (2 * M + 4 + d) := by
        rw [← Nat.add_assoc, pow_succ, Nat.mul_comm]
      rw [hpow]
      have hM_le : M ≤ M * (2 * M + 4 + d + 2) := Nat.le_mul_of_pos_right M (by omega)
      nlinarith

/-- Arithmetic dominance: for any `c, k : Nat`, `c * (n + 1) ^ k + c ≤ 2 ^ (n + 1)` holds for
all sufficiently large `n`. -/
theorem poly_le_two_pow_eventually (c k : Nat) :
    ∃ n₀ : Nat, ∀ n ≥ n₀, c * (n + 1) ^ k + c ≤ 2 ^ (n + 1) := by
  let M := k + 1
  let m₀ := max (2 * M + 4) (2 * c + 2)
  refine ⟨M * m₀, fun n hn => ?_⟩
  let m := n / M
  have hm_ge : m₀ ≤ m :=
    (Nat.le_div_iff_mul_le (by omega)).mpr (by simpa [Nat.mul_comm] using hn)
  have hm1 : 2 * M + 4 ≤ m := le_trans (le_max_left _ _) hm_ge
  have hm2 : 2 * c + 2 ≤ m := le_trans (le_max_right _ _) hm_ge
  have hn_le : n + 1 ≤ M * (m + 2) := by
    have hdiv : n < M * (m + 1) := Nat.lt_mul_div_succ n (show 0 < M by omega)
    have : M * (m + 1) ≤ M * (m + 2) := Nat.mul_le_mul_left M (by omega)
    omega
  have hbase : n + 1 ≤ 2 ^ m := le_trans hn_le (mul_le_two_pow_of_ge M m hm1)
  have hpow_k : (n + 1) ^ k ≤ 2 ^ (k * m) := by
    calc (n + 1) ^ k ≤ (2 ^ m) ^ k := Nat.pow_le_pow_left hbase k
      _ = 2 ^ (k * m) := by rw [← Nat.pow_mul, Nat.mul_comm]
  have hc_le : 2 * c + 2 ≤ 2 ^ m := le_trans hm2 (Nat.le_of_lt Nat.lt_two_pow_self)
  have hMm_le : M * m ≤ n := Nat.mul_div_le n M
  calc c * (n + 1) ^ k + c
      ≤ (2 * c + 2) * (n + 1) ^ k := by
        have hpos : 1 ≤ (n + 1) ^ k := Nat.one_le_pow _ _ (by omega)
        nlinarith
    _ ≤ 2 ^ m * 2 ^ (k * m) := Nat.mul_le_mul hc_le hpow_k
    _ = 2 ^ (M * m) := by
        rw [← pow_add]
        congr 1
        dsimp only [M]
        ring
    _ ≤ 2 ^ (n + 1) := Nat.pow_le_pow_right (by omega) (by omega)

/-- `expDiagProg` always terminates cleanly on every word `x` within space `2 ^ (x.length + 6)`,
returning `1` iff the simulated program at `leadingOnesCount x` halted at budget `2 ^ (x.length + 1)`
with value `0`. -/
theorem expDiagProg_total (x : Word) :
    let B := 2 ^ (x.length + 6)
    let code := leadingOnesCount x
    let reqB := 2 ^ (x.length + 1)
    let simOut :=
      match decodeProg code with
      | none => 0
      | some q =>
          match evalST reqB q (wordOracle x) 0 with
          | some (v, _) => v + 1
          | none => 0
    EvalOk B expDiagProg (wordOracle x) 0 (if simOut == 1 then 1 else 0) := by
  intro B code reqB simOut
  have hslack : 16 * (x.length + 1) + 32 ≤ B := exp_space_slack x.length
  have hsz_len : Nat.size x.length ≤ x.length := nat_size_le_self x.length
  have hB_lead : 16 * Nat.size x.length + 32 ≤ B := by omega
  have h0 : Nat.size 0 ≤ B := by simp
  have hlead : EvalOk B leadingOnesProg (wordOracle x) 0 code :=
    leadingOnesProg_spec x hB_lead
  have hcode_sz : Nat.size code ≤ x.length :=
    le_trans (Nat.size_le_size (leadingOnesCount_le_length x)) hsz_len
  have hlen1 : EvalOk B (pAdd .inLen (.const 1)) (wordOracle x) 0 (x.length + 1) := by
    have hin : EvalOk B .inLen (wordOracle x) 0 x.length :=
      evalOk_inLen (wordOracle x) 0 h0 (by simpa using le_trans hsz_len (by omega))
    have hp : Nat.size (Nat.pair x.length 1) ≤ B := by
      have := size_pair_le x.length 1; simp at this; omega
    have hr : Nat.size (x.length + 1) ≤ B := by
      have := nat_size_le_self (x.length + 1); omega
    simpa [pAdd, evalBinOp, Nat.unpair_pair] using
      evalOk_pBin (op := .add) h0 hin (evalOk_const _ 0 1 h0 (by simp; omega)) hp
        (by simpa [evalBinOp, Nat.unpair_pair] using hr)
  have hreqB : EvalOk B (pPow2 (pAdd .inLen (.const 1))) (wordOracle x) 0 reqB := by
    have hr : Nat.size reqB ≤ B := by simp only [reqB, size_two_pow]; omega
    simpa [pPow2, evalBinOp, reqB] using evalOk_pUn (op := .pow2) h0 hlen1
      (by simpa [evalBinOp, reqB] using hr)
  have hreqB_sz : Nat.size reqB = x.length + 2 := size_two_pow (x.length + 1)
  have hpair_r0_sz : Nat.size (Nat.pair reqB 0) ≤ 2 * (x.length + 2) := by
    have := size_pair_le reqB 0; simp [hreqB_sz] at this; omega
  have hpair_arg_sz : Nat.size (Nat.pair code (Nat.pair reqB 0)) ≤ 4 * (x.length + 2) := by
    have := size_pair_le code (Nat.pair reqB 0); omega
  have hpair_arg : EvalOk B
      (.pair leadingOnesProg (.pair (pPow2 (pAdd .inLen (.const 1))) (.const 0)))
      (wordOracle x) 0 (Nat.pair code (Nat.pair reqB 0)) :=
    evalOk_pair h0 hlead (evalOk_pair h0 hreqB (evalOk_const _ 0 0 h0 h0) (by omega)) (by omega)
  have hreqB_lt : reqB < B :=
    Nat.pow_lt_pow_right (by omega) (by omega : x.length + 1 < x.length + 6)
  have huniv : EvalOk B .univExec (wordOracle x) (Nat.pair code (Nat.pair reqB 0)) simOut := by
    have harg_B : Nat.size (Nat.pair code (Nat.pair reqB 0)) ≤ B := by omega
    cases hdec : decodeProg code with
    | none =>
        refine ⟨1, ?_⟩
        rw [evalST_eq]; unfold evalSTInner
        simp [harg_B, Nat.unpair_pair, hreqB_lt, hdec, simOut]
    | some q =>
        cases hrun : evalST reqB q (wordOracle x) 0 with
        | none =>
            refine ⟨1, ?_⟩
            rw [evalST_eq]; unfold evalSTInner
            simp [harg_B, Nat.unpair_pair, hreqB_lt, hdec, hrun, simOut]
        | some r =>
            have hv_sz : Nat.size r.1 ≤ reqB := evalST_ok_size_le q (wordOracle x) 0 r.1 r.2 hrun
            have hv1_sz : Nat.size (r.1 + 1) ≤ B := by
              have := size_add_le r.1 1; simp at this; omega
            refine ⟨r.2 + 1, ?_⟩
            rw [evalST_eq]; unfold evalSTInner
            simp [harg_B, Nat.unpair_pair, hreqB_lt, hdec, hrun, hv1_sz, simOut]
  have hsim_eq : EvalOk B
      (.comp .univExec (.pair leadingOnesProg (.pair (pPow2 (pAdd .inLen (.const 1))) (.const 0))))
      (wordOracle x) 0 simOut := evalOk_comp h0 hpair_arg huniv
  have hsim_sz : Nat.size simOut ≤ reqB + 1 := by
    dsimp only [simOut]
    cases hdec : decodeProg code with
    | none => simp
    | some q =>
        dsimp only
        cases hrun : evalST reqB q (wordOracle x) 0 with
        | none => simp
        | some r =>
            dsimp only
            have hsz1 := evalST_ok_size_le q (wordOracle x) 0 r.1 r.2 hrun
            have hsz2 := size_add_le r.1 1; simp at hsz2
            have hreq1 : 1 ≤ reqB := Nat.one_le_pow _ _ (by omega)
            omega
  have hpair_eq_sz : Nat.size (Nat.pair simOut 1) ≤ B := by
    have := size_pair_le simOut 1; simp at this
    have hpow : 2 ^ (x.length + 6) = 32 * 2 ^ (x.length + 1) := by
      rw [show x.length + 6 = (x.length + 1) + 5 by omega, pow_add]; ring
    dsimp only [B, reqB] at hpow ⊢; omega
  simpa [expDiagProg, pEq, evalBinOp, Nat.unpair_pair] using
    evalOk_pBin (op := .eq) h0 hsim_eq (evalOk_const _ 0 1 h0 (by simp; omega)) hpair_eq_sz
      (by simp only [evalBinOp, Nat.unpair_pair]; split_ifs <;> (simp; try omega))

/-- `expDiagLang` belongs to `InEXPSPACE`. -/
theorem expDiagLang_in_expspace : InEXPSPACE expDiagLang := by
  refine ⟨6, 1, expDiagProg, fun x => ?_⟩
  obtain ⟨t, ht⟩ := expDiagProg_total x
  have hle : 2 ^ (x.length + 6) ≤ 2 ^ (6 * (x.length + 1) ^ 1 + 6) :=
    Nat.pow_le_pow_right (by omega) (by simp; omega)
  exact ⟨_, t, evalST_mono_budget hle expDiagProg (wordOracle x) 0 ht,
    ⟨fun hne => ⟨_, t, ht, hne⟩, fun ⟨v, tv, htv, hne⟩ => by
      rw [ht] at htv; simp only [Option.some.injEq, Prod.mk.injEq] at htv
      rwa [htv.1]⟩⟩

/-- **Unconditional Space Hierarchy Theorem (`pspace_strict_subset_expspace`):**
There exists a concrete language `D_exp` (`expDiagLang`) in `InEXPSPACE` that is NOT in
`InPSPACE`. -/
theorem pspace_strict_subset_expspace :
    ∃ D_exp : Word → Prop, InEXPSPACE D_exp ∧ ¬ InPSPACE D_exp := by
  refine ⟨expDiagLang, expDiagLang_in_expspace, ?_⟩
  · rintro ⟨c, k, p, hp⟩
    obtain ⟨n₀, hn₀⟩ := poly_le_two_pow_eventually c k
    let code := encodeProg p
    let n := max n₀ (code + 1)
    let x : Word := unary code ++ List.replicate (n - (code + 1)) false
    have hx_len : x.length = n := by
      simp [x, unary]; omega
    have hcode_x : leadingOnesCount x = code := leadingOnesCount_unary code _
    have hpoly_le : c * (x.length + 1) ^ k + c ≤ 2 ^ (x.length + 1) := by
      rw [hx_len]; exact hn₀ n (le_max_left _ _)
    rcases hp x with ⟨v, t, hrun_p, hiff_p⟩
    have hrun_req : evalST (2 ^ (x.length + 1)) p (wordOracle x) 0 = some (v, t) :=
      evalST_mono_budget hpoly_le p (wordOracle x) 0 hrun_p
    obtain ⟨td, htd⟩ := expDiagProg_total x
    rw [hcode_x, decodeProg_encodeProg] at htd
    dsimp only at htd
    simp only [hrun_req] at htd
    have hdiag_iff : expDiagLang x ↔ (v = 0) := by
      constructor
      · rintro ⟨vd, tvd, hvd, hne⟩
        rw [htd] at hvd
        simp only [Option.some.injEq, Prod.mk.injEq] at hvd
        rw [← hvd.1] at hne
        by_contra hv0
        have hbeq : (v + 1 == 1) = false := by simp [hv0]
        simp [hbeq] at hne
      · intro hv0
        refine ⟨1, td, ?_, by omega⟩
        simpa [hv0] using htd
    have hcontra : v ≠ 0 ↔ v = 0 := hiff_p.trans hdiag_iff
    by_cases hv : v = 0
    · exact (hcontra.mpr hv) hv
    · exact hv (hcontra.mp hv)

/-! ## Section 3: Universal `PSPACE` Oracle (`qbfOracle`) and One-Oracle-Gate Completeness -/

/-- Unary-prefixed universal query encoding `encodeUnivQuery code reqB y`:
`unary code ++ unary reqB ++ y`. For any fixed program code and polynomial space budget
`reqB`, its length is linear in `reqB + y.length`. -/
def encodeUnivQuery (code reqB : Nat) (y : Word) : Word :=
  unary code ++ unary reqB ++ y

/-- Exact decoder for `encodeUnivQuery` using `leadingOnesCount`. -/
def decodeUnivQuery (w : Word) : Option (Nat × Nat × Word) :=
  let code := leadingOnesCount w
  let offB := code + 1
  if offB ≤ w.length then
    let reqB := leadingOnesCount (w.drop offB)
    let offY := offB + reqB + 1
    if offY ≤ w.length then
      some (code, reqB, w.drop offY)
    else none
  else none

/-- `decodeUnivQuery` is a left inverse to `encodeUnivQuery`. -/
theorem decodeUnivQuery_encodeUnivQuery (code reqB : Nat) (y : Word) :
    decodeUnivQuery (encodeUnivQuery code reqB y) = some (code, reqB, y) := by
  unfold decodeUnivQuery encodeUnivQuery
  have h1 : leadingOnesCount (unary code ++ unary reqB ++ y) = code := by
    rw [List.append_assoc]; exact leadingOnesCount_unary code _
  have hlen1 : code + 1 ≤ (unary code ++ unary reqB ++ y).length := by
    simp [unary]
  have hdrop1 : (unary code ++ unary reqB ++ y).drop (code + 1) = unary reqB ++ y := by
    rw [List.append_assoc, List.drop_append]
    have hulen : (unary code).length = code + 1 := by simp [unary]
    simp [hulen]
  have h2 : leadingOnesCount ((unary code ++ unary reqB ++ y).drop (code + 1)) = reqB := by
    rw [hdrop1]; exact leadingOnesCount_unary reqB y
  have hlen2 : code + 1 + reqB + 1 ≤ (unary code ++ unary reqB ++ y).length := by
    simp [unary]; omega
  have hdrop2 : (unary code ++ unary reqB ++ y).drop (code + 1 + reqB + 1) = y := by
    rw [List.drop_append]
    have hulen : (unary code ++ unary reqB).length = code + 1 + reqB + 1 := by simp [unary]; omega
    simp [hulen]
  dsimp only
  rw [h1, ite_eq_left hlen1, h2, ite_eq_left hlen2, hdrop2]

/-- Canonical universal `PSPACE`-complete oracle `qbfOracle`: accepts a query `w` iff
`decodeUnivQuery w = some (code, reqB, y)` and `decodeProg code = some q` halts within space
budget `reqB` on `wordOracle y` with a nonzero value. -/
def qbfOracle : Oracle := fun w =>
  match decodeUnivQuery w with
  | none => false
  | some (code, reqB, y) =>
      match decodeProg code with
      | none => false
      | some q =>
          match evalST reqB q (wordOracle y) 0 with
          | some (v, _) => decide (v ≠ 0)
          | none => false

/-- Characterization of `qbfOracle` on a canonically encoded universal query. -/
theorem qbfOracle_encodeUnivQuery (q : SpaceProg) (reqB : Nat) (y : Word) :
    qbfOracle (encodeUnivQuery (encodeProg q) reqB y) = true ↔
      ∃ v t, evalST reqB q (wordOracle y) 0 = some (v, t) ∧ v ≠ 0 := by
  unfold qbfOracle
  rw [decodeUnivQuery_encodeUnivQuery]
  dsimp only
  rw [decodeProg_encodeProg]
  cases h : evalST reqB q (wordOracle y) 0 with
  | none => simp [h]
  | some r =>
      rcases r with ⟨v, t⟩
      simp [h]

/-- Concrete `SpaceProg` deciding `qbfOracle` in linear space `16 * (n + 1) + 64`.
Reads `code` and `reqB` via `leadingOnesProg` / `leadingOnesFromProg`, checks `offY ≤ inLen`,
slices the suffix `y = w.drop offY` via `subInput`, and executes `univExec` at budget `reqB`. -/
def qbfOracleProg : SpaceProg :=
  let codeP := leadingOnesProg
  let offBP := pAdd codeP (.const 1)
  let reqBP := .comp leadingOnesFromProg offBP
  let offYP := pAdd (pAdd offBP reqBP) (.const 1)
  let subBP := pAdd (pMul (.const 10) .inLen) (.const 32)
  let lenSub := pSub .inLen .fst
  let bitSub := .comp .inBit (pAdd (.comp .fst .fst) .snd)
  let simOut := .comp .univExec (.pair (.comp .fst .snd) (.pair (.comp .snd .snd) (.const 0)))
  let bodySub := pLt (.const 1) simOut
  let innerArg := .pair offYP (.pair codeP reqBP)
  let runSub := .comp (.subInput lenSub bitSub bodySub) (.pair subBP innerArg)
  .cond (pLe offBP .inLen) (.cond (pLe offYP .inLen) runSub (.const 0)) (.const 0)

/-- `qbfOracleProg` decides `qbfOracle` within linear space `16 * (w.length + 1) + 64`. -/
theorem qbfOracleProg_spec (w : Word) :
    let B := 16 * (w.length + 1) + 64
    EvalOk B qbfOracleProg (wordOracle w) 0 (if qbfOracle w then 1 else 0) := by
  intro B
  have h0 : Nat.size 0 ≤ B := by simp
  have h1 : 1 ≤ B := by omega
  have hsz_len : Nat.size w.length ≤ w.length := nat_size_le_self w.length
  have hB_lead : 16 * Nat.size w.length + 32 ≤ B := by omega
  let code := leadingOnesCount w
  have hcode_le : code ≤ w.length := leadingOnesCount_le_length w
  have hcode_sz : Nat.size code ≤ w.length := le_trans (Nat.size_le_size hcode_le) hsz_len
  have hcode : EvalOk B leadingOnesProg (wordOracle w) 0 code := leadingOnesProg_spec w hB_lead
  have hoffB_sz : Nat.size (code + 1) ≤ w.length + 1 :=
    le_trans (Nat.size_le_size (by omega : code + 1 ≤ w.length + 1)) (nat_size_le_self _)
  have hoffB : EvalOk B (pAdd leadingOnesProg (.const 1)) (wordOracle w) 0 (code + 1) := by
    have hp : Nat.size (Nat.pair code 1) ≤ B := by
      have := size_pair_le code 1; simp at this; omega
    simpa [pAdd, evalBinOp, Nat.unpair_pair] using
      evalOk_pBin (op := .add) h0 hcode (evalOk_const _ 0 1 h0 (by simp; omega)) hp
        (by simpa [evalBinOp, Nat.unpair_pair] using le_trans hoffB_sz (by omega))
  have hinLen : EvalOk B .inLen (wordOracle w) 0 w.length :=
    evalOk_inLen (wordOracle w) 0 h0 (by simpa using le_trans hsz_len (by omega))
  have hcond1 : EvalOk B (pLe (pAdd leadingOnesProg (.const 1)) .inLen) (wordOracle w) 0
      (if code + 1 ≤ w.length then 1 else 0) := by
    have hp : Nat.size (Nat.pair (code + 1) w.length) ≤ B := by
      have := size_pair_le (code + 1) w.length; omega
    simpa [pLe, evalBinOp, Nat.unpair_pair] using
      evalOk_pBin (op := .le) h0 hoffB hinLen hp
        (by simp only [evalBinOp, Nat.unpair_pair]; split_ifs <;> (simp; try omega))
  unfold qbfOracleProg
  apply evalOk_cond h0 hcond1
  by_cases hlen1 : code + 1 ≤ w.length
  · simp only [hlen1, ↓reduceIte, ne_eq, one_ne_zero, not_false_eq_true]
    let reqB := leadingOnesCount (w.drop (code + 1))
    have hreqB_le : reqB ≤ (w.drop (code + 1)).length := leadingOnesCount_le_length _
    have hreqB_w : code + 1 + reqB ≤ w.length := by simp at hreqB_le; omega
    have hreqB_sz : Nat.size reqB ≤ w.length :=
      le_trans (Nat.size_le_size (by omega)) hsz_len
    have hreqB : EvalOk B (.comp leadingOnesFromProg (pAdd leadingOnesProg (.const 1)))
        (wordOracle w) 0 reqB :=
      evalOk_comp h0 hoffB (leadingOnesFromProg_spec w (code + 1) hlen1 hB_lead)
    have hsum1_sz : Nat.size (code + 1 + reqB) ≤ w.length :=
      le_trans (Nat.size_le_size hreqB_w) hsz_len
    have hsum1 : EvalOk B (pAdd (pAdd leadingOnesProg (.const 1))
        (.comp leadingOnesFromProg (pAdd leadingOnesProg (.const 1))))
        (wordOracle w) 0 (code + 1 + reqB) := by
      have hp : Nat.size (Nat.pair (code + 1) reqB) ≤ B := by
        have := size_pair_le (code + 1) reqB; omega
      simpa [pAdd, evalBinOp, Nat.unpair_pair] using
        evalOk_pBin (op := .add) h0 hoffB hreqB hp
          (by simpa [evalBinOp, Nat.unpair_pair] using le_trans hsum1_sz (by omega))
    let offY := code + 1 + reqB + 1
    have hoffY_sz : Nat.size offY ≤ w.length + 1 :=
      le_trans (Nat.size_le_size (by omega : offY ≤ w.length + 1)) (nat_size_le_self _)
    have hoffY : EvalOk B (pAdd (pAdd (pAdd leadingOnesProg (.const 1))
        (.comp leadingOnesFromProg (pAdd leadingOnesProg (.const 1)))) (.const 1))
        (wordOracle w) 0 offY := by
      have hp : Nat.size (Nat.pair (code + 1 + reqB) 1) ≤ B := by
        have := size_pair_le (code + 1 + reqB) 1; simp at this; omega
      simpa [pAdd, evalBinOp, Nat.unpair_pair, offY] using
        evalOk_pBin (op := .add) h0 hsum1 (evalOk_const _ 0 1 h0 (by simp; omega)) hp
          (by simpa [evalBinOp, Nat.unpair_pair] using le_trans hoffY_sz (by omega))
    have hcond2 : EvalOk B (pLe (pAdd (pAdd (pAdd leadingOnesProg (.const 1))
        (.comp leadingOnesFromProg (pAdd leadingOnesProg (.const 1)))) (.const 1)) .inLen)
        (wordOracle w) 0 (if offY ≤ w.length then 1 else 0) := by
      have hp : Nat.size (Nat.pair offY w.length) ≤ B := by
        have := size_pair_le offY w.length; omega
      simpa [pLe, evalBinOp, Nat.unpair_pair] using
        evalOk_pBin (op := .le) h0 hoffY hinLen hp
          (by simp only [evalBinOp, Nat.unpair_pair]; split_ifs <;> (simp; try omega))
    apply evalOk_cond h0 hcond2
    by_cases hlen2 : offY ≤ w.length
    · simp only [hlen2, ↓reduceIte, ne_eq, one_ne_zero, not_false_eq_true]
      let subB := 10 * w.length + 32
      have hsubB_lt : subB < B := by omega
      have hsz10 : Nat.size 10 = 4 := by decide
      have hsz32 : Nat.size 32 = 6 := by decide
      have h10_sz : Nat.size (10 * w.length) ≤ 4 + Nat.size w.length := by
        have := size_mul_le 10 w.length
        omega
      have hsubB_sz2 : Nat.size subB ≤ Nat.size w.length + 8 := by
        have := size_add_le (10 * w.length) 32
        dsimp only [subB]
        omega
      have hmul10 : EvalOk B (pMul (.const 10) .inLen) (wordOracle w) 0 (10 * w.length) := by
        have hp : Nat.size (Nat.pair 10 w.length) ≤ B := by
          have := size_pair_le 10 w.length; omega
        simpa [pMul, evalBinOp, Nat.unpair_pair] using
          evalOk_pBin (op := .mul) h0 (evalOk_const _ 0 10 h0 (by omega)) hinLen hp
            (by simpa [evalBinOp, Nat.unpair_pair] using le_trans h10_sz (by omega))
      have hsubBP : EvalOk B (pAdd (pMul (.const 10) .inLen) (.const 32)) (wordOracle w) 0 subB := by
        have hp : Nat.size (Nat.pair (10 * w.length) 32) ≤ B := by
          have := size_pair_le (10 * w.length) 32; omega
        simpa [pAdd, evalBinOp, Nat.unpair_pair, subB] using
          evalOk_pBin (op := .add) h0 hmul10 (evalOk_const _ 0 32 h0 (by omega)) hp
            (by simpa [evalBinOp, Nat.unpair_pair] using le_trans hsubB_sz2 (by omega))
      let iArg := Nat.pair offY (Nat.pair code reqB)
      have hcr_sz : Nat.size (Nat.pair code reqB) ≤ 2 * Nat.size w.length := by
        have hc : Nat.size code ≤ Nat.size w.length := Nat.size_le_size hcode_le
        have hr : Nat.size reqB ≤ Nat.size w.length := Nat.size_le_size (by omega)
        have := size_pair_le code reqB; omega
      have hoffY_sz' : Nat.size offY ≤ Nat.size w.length := Nat.size_le_size hlen2
      have hiArg_sz : Nat.size iArg ≤ 4 * Nat.size w.length := by
        have := size_pair_le offY (Nat.pair code reqB)
        dsimp only [iArg]; omega
      have hiArg_p : EvalOk B
          (.pair (pAdd (pAdd (pAdd leadingOnesProg (.const 1))
            (.comp leadingOnesFromProg (pAdd leadingOnesProg (.const 1)))) (.const 1))
            (.pair leadingOnesProg (.comp leadingOnesFromProg (pAdd leadingOnesProg (.const 1)))))
          (wordOracle w) 0 iArg :=
        evalOk_pair h0 hoffY (evalOk_pair h0 hcode hreqB (by omega)) (by dsimp only [iArg] at hiArg_sz; omega)
      have hfull_arg_sz : Nat.size (Nat.pair subB iArg) ≤ B := by
        have := size_pair_le subB iArg; omega
      have hfull_arg := evalOk_pair h0 hsubBP hiArg_p hfull_arg_sz
      apply evalOk_comp h0 hfull_arg
      let y := w.drop offY
      have hylen : y.length = w.length - offY := List.length_drop
      have hlen_ok : EvalOk subB (pSub .inLen .fst) (wordOracle w) iArg y.length := by
        have ha : Nat.size iArg ≤ subB := by omega
        have hin_sub : EvalOk subB .inLen (wordOracle w) iArg w.length :=
          evalOk_inLen (wordOracle w) iArg ha (by simpa using (by omega : Nat.size w.length ≤ subB))
        have hp : Nat.size (Nat.pair w.length offY) ≤ subB := by
          have := size_pair_le w.length offY; omega
        have hr : Nat.size (w.length - offY) ≤ subB :=
          le_trans (Nat.size_le_size (Nat.sub_le _ _)) (by omega)
        rw [hylen]
        simpa [pSub, evalBinOp, Nat.unpair_pair] using
          evalOk_pBin (op := .sub) ha hin_sub
            (by simpa [iArg, Nat.unpair_pair] using evalOk_fst (wordOracle w) iArg ha) hp
            (by simpa [evalBinOp, Nat.unpair_pair] using hr)
      let B_body := 4 * w.length + 16
      have hB_body_le : B_body ≤ B := by omega
      have hbit_ok : ∀ k, Nat.size k ≤ B_body →
          ∃ vb tb, evalST subB (.comp .inBit (pAdd (.comp .fst .fst) .snd))
            (wordOracle w) (Nat.pair iArg k) = some (vb, tb) ∧
            (vb ≠ 0 ↔ y.getD k false = true) := by
        intro k hk
        have ha : Nat.size (Nat.pair iArg k) ≤ subB := by
          have := size_pair_le iArg k; omega
        have hf1 : EvalOk subB .fst (wordOracle w) (Nat.pair iArg k) iArg := by
          simpa [Nat.unpair_pair] using evalOk_fst (wordOracle w) (Nat.pair iArg k) ha
        have hoff_e : EvalOk subB (.comp .fst .fst) (wordOracle w) (Nat.pair iArg k) offY := by
          apply evalOk_comp ha hf1
          simpa [iArg, Nat.unpair_pair] using evalOk_fst (wordOracle w) iArg (by omega)
        have hk_e : EvalOk subB .snd (wordOracle w) (Nat.pair iArg k) k := by
          simpa [Nat.unpair_pair] using evalOk_snd (wordOracle w) (Nat.pair iArg k) ha
        have hp_ok : Nat.size (Nat.pair offY k) ≤ subB := by
          have := size_pair_le offY k; omega
        have hsum_sz : Nat.size (offY + k) ≤ subB := by
          have := size_add_le offY k; omega
        have hpos : EvalOk subB (pAdd (.comp .fst .fst) .snd) (wordOracle w) (Nat.pair iArg k)
            (offY + k) := by
          simpa [pAdd, evalBinOp, Nat.unpair_pair] using
            evalOk_pBin (op := .add) ha hoff_e hk_e hp_ok
              (by simpa [evalBinOp, Nat.unpair_pair] using hsum_sz)
        have hget : y.getD k false = w.getD (offY + k) false := getD_drop_eq w offY k
        obtain ⟨tb, htb⟩ := evalOk_comp ha hpos (evalOk_inBit_word w (offY + k) hsum_sz (by omega))
        refine ⟨if w.getD (offY + k) false then 1 else 0, tb, htb, ?_⟩
        rw [hget]; cases w.getD (offY + k) false <;> simp
      have hbody_ok : EvalOk B_body
          (pLt (.const 1) (.comp .univExec (.pair (.comp .fst .snd) (.pair (.comp .snd .snd) (.const 0)))))
          (wordOracle y) iArg (if qbfOracle w then 1 else 0) := by
        have ha : Nat.size iArg ≤ B_body := by omega
        have hcr_e : EvalOk B_body .snd (wordOracle y) iArg (Nat.pair code reqB) := by
          simpa [iArg, Nat.unpair_pair] using evalOk_snd (wordOracle y) iArg ha
        have hcode_e : EvalOk B_body (.comp .fst .snd) (wordOracle y) iArg code := by
          apply evalOk_comp ha hcr_e
          simpa [Nat.unpair_pair] using evalOk_fst (wordOracle y) (Nat.pair code reqB) (by omega)
        have hreq_e : EvalOk B_body (.comp .snd .snd) (wordOracle y) iArg reqB := by
          apply evalOk_comp ha hcr_e
          simpa [Nat.unpair_pair] using evalOk_snd (wordOracle y) (Nat.pair code reqB) (by omega)
        have hr0_sz : Nat.size (Nat.pair reqB 0) ≤ B_body := by
          have := size_pair_le reqB 0; simp at this; omega
        have hu_arg_sz : Nat.size (Nat.pair code (Nat.pair reqB 0)) ≤ B_body := by
          have := size_pair_le code (Nat.pair reqB 0); have := size_pair_le reqB 0
          simp at this; omega
        have hu_arg : EvalOk B_body
            (.pair (.comp .fst .snd) (.pair (.comp .snd .snd) (.const 0)))
            (wordOracle y) iArg (Nat.pair code (Nat.pair reqB 0)) :=
          evalOk_pair ha hcode_e (evalOk_pair ha hreq_e (evalOk_const _ _ 0 ha (by simp)) hr0_sz)
            hu_arg_sz
        let simOut :=
          match decodeProg code with
          | none => 0
          | some q =>
              match evalST reqB q (wordOracle y) 0 with
              | some (v, _) => v + 1
              | none => 0
        have hreq_lt : reqB < B_body := by omega
        have huniv : EvalOk B_body .univExec (wordOracle y)
            (Nat.pair code (Nat.pair reqB 0)) simOut := by
          cases hdec : decodeProg code with
          | none =>
              refine ⟨1, ?_⟩
              rw [evalST_eq]; unfold evalSTInner
              simp [hu_arg_sz, Nat.unpair_pair, hreq_lt, hdec, simOut]
          | some q =>
              cases hrun : evalST reqB q (wordOracle y) 0 with
              | none =>
                  refine ⟨1, ?_⟩
                  rw [evalST_eq]; unfold evalSTInner
                  simp [hu_arg_sz, Nat.unpair_pair, hreq_lt, hdec, hrun, simOut]
              | some r =>
                  have hsz1 := evalST_ok_size_le q (wordOracle y) 0 r.1 r.2 hrun
                  have hsz2 := size_add_le r.1 1; simp at hsz2
                  have hv1_sz : Nat.size (r.1 + 1) ≤ B_body := by omega
                  refine ⟨r.2 + 1, ?_⟩
                  rw [evalST_eq]; unfold evalSTInner
                  simp [hu_arg_sz, Nat.unpair_pair, hreq_lt, hdec, hrun, hv1_sz, simOut]
        have hsim_e := evalOk_comp ha hu_arg huniv
        have hsim_sz : Nat.size simOut ≤ w.length + 2 := by
          dsimp only [simOut]
          cases hdec : decodeProg code with
          | none => simp
          | some q =>
              dsimp only
              cases hrun : evalST reqB q (wordOracle y) 0 with
              | none => simp
              | some r =>
                  dsimp only
                  have hsz1 := evalST_ok_size_le q (wordOracle y) 0 r.1 r.2 hrun
                  have hsz2 := size_add_le r.1 1; simp at hsz2; omega
        have hp_lt : Nat.size (Nat.pair 1 simOut) ≤ B_body := by
          have := size_pair_le 1 simOut; simp at this; omega
        have hq_eq : (if 1 < simOut then 1 else 0) = (if qbfOracle w then 1 else 0) := by
          have hdec_w : decodeUnivQuery w = some (code, reqB, y) := by
            unfold decodeUnivQuery
            simp [code, hlen1, reqB, offY, hlen2, y]
          unfold qbfOracle
          rw [hdec_w]
          dsimp only [simOut]
          have hstep : ∀ d : Option SpaceProg,
              (if 1 < (match d with
                | none => 0
                | some q => match evalST reqB q (wordOracle y) 0 with
                    | some (v, _) => v + 1 | none => 0) then 1 else 0) =
              (if (match d with
                | none => false
                | some q => match evalST reqB q (wordOracle y) 0 with
                    | some (v, _) => decide (v ≠ 0) | none => false) then 1 else 0) := by
            intro d
            cases d with
            | none => simp
            | some q =>
                have hrun_eq : ∀ o : Option (Nat × Nat),
                    (if 1 < (match o with | some (v, _) => v + 1 | none => 0) then 1 else 0) =
                    (if (match o with | some (v, _) => decide (v ≠ 0) | none => false)
                      then 1 else 0) := by
                  intro o
                  cases o with
                  | none => simp
                  | some r => by_cases hv : r.1 = 0 <;> simp [hv]
                exact hrun_eq (evalST reqB q (wordOracle y) 0)
          exact hstep (decodeProg code)
        rw [← hq_eq]
        simpa [pLt, evalBinOp, Nat.unpair_pair] using
          evalOk_pBin (op := .lt) ha (evalOk_const _ _ 1 ha (by simp; omega)) hsim_e hp_lt
            (by simp only [evalBinOp, Nat.unpair_pair]; split_ifs <;> (simp; try omega))
      exact evalOk_subInput hB_body_le hsubB_lt _ _ _ (wordOracle w) iArg y
        (if qbfOracle w then 1 else 0) hfull_arg_sz hlen_ok hbit_ok hbody_ok
    · simp only [hlen2, ↓reduceIte, ne_eq, not_true_eq_false]
      have hq : qbfOracle w = false := by
        unfold qbfOracle decodeUnivQuery
        simp [code, hlen1, reqB, offY, hlen2]
      rw [hq]; simp only [Bool.false_eq_true, ↓reduceIte]
      exact evalOk_const _ 0 0 h0 h0
  · simp only [hlen1, ↓reduceIte, ne_eq, not_true_eq_false]
    have hq : qbfOracle w = false := by
      unfold qbfOracle decodeUnivQuery
      simp [code, hlen1]
    rw [hq]; simp only [Bool.false_eq_true, ↓reduceIte]
    exact evalOk_const _ 0 0 h0 h0

/-- The universal `PSPACE` oracle `qbfOracle` is decidable in `InPSPACE`. -/
theorem qbfOracle_in_pspace : InPSPACE (fun w => qbfOracle w = true) := by
  refine ⟨64, 1, qbfOracleProg, fun w => ?_⟩
  obtain ⟨t, ht⟩ := qbfOracleProg_spec w
  have hle : 16 * (w.length + 1) + 64 ≤ 64 * (w.length + 1) ^ 1 + 64 := by simp
  exact ⟨if qbfOracle w then 1 else 0, t,
    evalST_mono_budget hle qbfOracleProg (wordOracle w) 0 ht,
    by cases hq : qbfOracle w <;> simp [hq]⟩

/-- Prefix-free encoding of a pair of words `(x, z)` as `unary x.length ++ x ++ z`. -/
def encodeInputPair (x z : Word) : Word :=
  unary x.length ++ x ++ z

/-- Length of `encodeInputPair x z`. -/
@[simp] theorem encodeInputPair_length (x z : Word) :
    (encodeInputPair x z).length = 2 * x.length + 1 + z.length := by
  simp [encodeInputPair, unary]; omega

/-- **One-Oracle-Gate Universal Completeness of `qbfOracle` (`pspace_pred_has_poly_qbf_circuit`):**
For any `SpaceProg` `p`, budget `reqB`, base word `x`, and slice width `m`, the `m`-variable
Boolean function `z ↦ (p accepts encodeInputPair x z within space reqB)` is computed by the
explicit single-oracle-gate `prefixOracleCircuit` of size
`encodeProg p + reqB + 2 * x.length + 2 * m + 6`. -/
theorem pspace_pred_has_poly_qbf_circuit (p : SpaceProg) (reqB : Nat) (x : Word) (m : Nat) :
    let f : (Fin m → Bool) → Bool := fun z =>
      match evalST reqB p (wordOracle (encodeInputPair x (List.ofFn z))) 0 with
      | some (v, _) => decide (v ≠ 0)
      | none => false
    HasOracleCircuit qbfOracle m f (encodeProg p + reqB + 2 * x.length + 2 * m + 6) := by
  intro f
  let pref : Word := unary (encodeProg p) ++ unary reqB ++ unary x.length ++ x
  refine ⟨prefixOracleCircuit m pref, prefixOracleCircuit_wellFormed m pref, ?_, ?_⟩
  · simp only [prefixOracleCircuit_size, pref, List.length_append, unary, List.length_replicate,
      List.length_singleton]
    omega
  · funext z
    rw [evalOracleCircuit_prefixOracleCircuit]
    have heq : pref ++ List.ofFn z =
        encodeUnivQuery (encodeProg p) reqB (encodeInputPair x (List.ofFn z)) := by
      simp [pref, encodeUnivQuery, encodeInputPair, List.append_assoc]
    rw [heq]
    unfold qbfOracle
    rw [decodeUnivQuery_encodeUnivQuery]
    dsimp only
    rw [decodeProg_encodeProg]

/-- An oracle `A : Oracle` is `PolyOracleComplete` if every polynomial-space `SpaceProg`
predicate `(x, z) ↦ ...` on `encodeInputPair x (List.ofFn z)` has polynomial-size
`A`-oracle circuits in `|x| + m`. -/
def PolyOracleComplete (A : Oracle) : Prop :=
  ∀ (p : SpaceProg) (c k : Nat),
    ∃ cA kA : Nat, ∀ (x : Word) (m : Nat),
      let reqB := c * (2 * x.length + 1 + m + 1) ^ k + c
      let f : (Fin m → Bool) → Bool := fun z =>
        match evalST reqB p (wordOracle (encodeInputPair x (List.ofFn z))) 0 with
        | some (v, _) => decide (v ≠ 0)
        | none => false
      HasOracleCircuit A m f (cA * (x.length + m + 1) ^ kA + cA)

/-- `qbfOracle` satisfies `PolyOracleComplete` via `prefixOracleCircuit`. -/
theorem qbfOracle_polyOracleComplete : PolyOracleComplete qbfOracle := by
  intro p c k
  refine ⟨encodeProg p + c * 2 ^ k + c + 6, k + 1, fun x m => ?_⟩
  have h1 := pspace_pred_has_poly_qbf_circuit p (c * (2 * x.length + 1 + m + 1) ^ k + c) x m
  apply hasOracleCircuit_mono_size _ h1
  have hbase : 2 * x.length + 1 + m + 1 ≤ 2 * (x.length + m + 1) := by omega
  have hpow : (2 * x.length + 1 + m + 1) ^ k ≤ 2 ^ k * (x.length + m + 1) ^ k := by
    calc (2 * x.length + 1 + m + 1) ^ k
        ≤ (2 * (x.length + m + 1)) ^ k := Nat.pow_le_pow_left hbase k
      _ = 2 ^ k * (x.length + m + 1) ^ k := Nat.mul_pow 2 _ k
  have hpow1 : (x.length + m + 1) ^ k ≤ (x.length + m + 1) ^ (k + 1) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  have hck : c * (2 * x.length + 1 + m + 1) ^ k ≤ (c * 2 ^ k) * (x.length + m + 1) ^ (k + 1) := by
    calc c * (2 * x.length + 1 + m + 1) ^ k
        ≤ c * (2 ^ k * (x.length + m + 1) ^ k) := Nat.mul_le_mul_left c hpow
      _ = (c * 2 ^ k) * (x.length + m + 1) ^ k := by ring
      _ ≤ (c * 2 ^ k) * (x.length + m + 1) ^ (k + 1) := Nat.mul_le_mul_left _ hpow1
  have hlin : x.length + m + 1 ≤ (x.length + m + 1) ^ (k + 1) :=
    Nat.le_self_pow (by omega) (x.length + m + 1)
  have hpos : 1 ≤ (x.length + m + 1) ^ (k + 1) := Nat.one_le_pow _ _ (by omega)
  set P := (x.length + m + 1) ^ (k + 1)
  have he1 : encodeProg p ≤ encodeProg p * P := Nat.le_mul_of_pos_right _ (by omega)
  have he2 : c ≤ c * P := Nat.le_mul_of_pos_right _ (by omega)
  have hexp : (encodeProg p + c * 2 ^ k + c + 6) * P =
      encodeProg p * P + (c * 2 ^ k) * P + c * P + 6 * P := by ring
  omega

/-- Polynomial-size projection reducibility between oracles `A` and `B`: every fixed-prefix
slice `z ↦ A (pref ++ List.ofFn z)` has a `poly(|pref| + m)`-size `B`-oracle circuit. -/
def PolyProjRed (A B : Oracle) : Prop :=
  ∃ c k : Nat, ∀ (pref : Word) (m : Nat),
    HasOracleCircuit B m (fun z => A (pref ++ List.ofFn z))
      (c * (pref.length + m + 1) ^ k + c)

/-- Any oracle `A` to which `qbfOracle` reduces by polynomial-size projections is
`PolyOracleComplete`. -/
theorem polyOracleComplete_of_polyProjRed {A : Oracle} (hred : PolyProjRed qbfOracle A) :
    PolyOracleComplete A := by
  rcases hred with ⟨cr, kr, hred⟩
  intro p c k
  let D := encodeProg p + c * 2 ^ k + c + 6
  refine ⟨cr * (D + 1) ^ kr + cr, (k + 1) * kr + 1, fun x m => ?_⟩
  let reqB := c * (2 * x.length + 1 + m + 1) ^ k + c
  let pref : Word := unary (encodeProg p) ++ unary reqB ++ unary x.length ++ x
  have hcirc := hred pref m
  have hfun : (fun z : Fin m → Bool => qbfOracle (pref ++ List.ofFn z)) =
      (fun z : Fin m → Bool =>
        match evalST reqB p (wordOracle (encodeInputPair x (List.ofFn z))) 0 with
        | some (v, _) => decide (v ≠ 0)
        | none => false) := by
    funext z
    have heq : pref ++ List.ofFn z =
        encodeUnivQuery (encodeProg p) reqB (encodeInputPair x (List.ofFn z)) := by
      simp [pref, encodeUnivQuery, encodeInputPair, List.append_assoc]
    rw [heq]
    unfold qbfOracle
    rw [decodeUnivQuery_encodeUnivQuery]
    dsimp only
    rw [decodeProg_encodeProg]
  rw [hfun] at hcirc
  apply hasOracleCircuit_mono_size _ hcirc
  have hbase : 2 * x.length + 1 + m + 1 ≤ 2 * (x.length + m + 1) := by omega
  have hpow : (2 * x.length + 1 + m + 1) ^ k ≤ 2 ^ k * (x.length + m + 1) ^ k := by
    calc (2 * x.length + 1 + m + 1) ^ k
        ≤ (2 * (x.length + m + 1)) ^ k := Nat.pow_le_pow_left hbase k
      _ = 2 ^ k * (x.length + m + 1) ^ k := Nat.mul_pow 2 _ k
  have hpow1 : (x.length + m + 1) ^ k ≤ (x.length + m + 1) ^ (k + 1) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  have hck : c * (2 * x.length + 1 + m + 1) ^ k ≤ (c * 2 ^ k) * (x.length + m + 1) ^ (k + 1) := by
    calc c * (2 * x.length + 1 + m + 1) ^ k
        ≤ c * (2 ^ k * (x.length + m + 1) ^ k) := Nat.mul_le_mul_left c hpow
      _ = (c * 2 ^ k) * (x.length + m + 1) ^ k := by ring
      _ ≤ (c * 2 ^ k) * (x.length + m + 1) ^ (k + 1) := Nat.mul_le_mul_left _ hpow1
  have hlin : x.length + m + 1 ≤ (x.length + m + 1) ^ (k + 1) :=
    Nat.le_self_pow (by omega) (x.length + m + 1)
  have hpos : 1 ≤ (x.length + m + 1) ^ (k + 1) := Nat.one_le_pow _ _ (by omega)
  have hpref_len : pref.length + m + 1 ≤ (D + 1) * (x.length + m + 1) ^ (k + 1) := by
    have hpl : pref.length = encodeProg p + reqB + 2 * x.length + 3 := by
      simp [pref, unary]; omega
    rw [hpl]
    dsimp only [D, reqB]
    nlinarith
  have hkr : (pref.length + m + 1) ^ kr ≤
      (D + 1) ^ kr * (x.length + m + 1) ^ ((k + 1) * kr) := by
    calc (pref.length + m + 1) ^ kr
        ≤ ((D + 1) * (x.length + m + 1) ^ (k + 1)) ^ kr := Nat.pow_le_pow_left hpref_len kr
      _ = (D + 1) ^ kr * ((x.length + m + 1) ^ (k + 1)) ^ kr := Nat.mul_pow _ _ kr
      _ = (D + 1) ^ kr * (x.length + m + 1) ^ ((k + 1) * kr) := by rw [← Nat.pow_mul]
  have hmono : (x.length + m + 1) ^ ((k + 1) * kr) ≤
      (x.length + m + 1) ^ ((k + 1) * kr + 1) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  have hcrmul : cr * (pref.length + m + 1) ^ kr ≤
      (cr * (D + 1) ^ kr) * (x.length + m + 1) ^ ((k + 1) * kr + 1) := by
    calc cr * (pref.length + m + 1) ^ kr
        ≤ cr * ((D + 1) ^ kr * (x.length + m + 1) ^ ((k + 1) * kr)) := Nat.mul_le_mul_left cr hkr
      _ = (cr * (D + 1) ^ kr) * (x.length + m + 1) ^ ((k + 1) * kr) := by ring
      _ ≤ (cr * (D + 1) ^ kr) * (x.length + m + 1) ^ ((k + 1) * kr + 1) :=
          Nat.mul_le_mul_left _ hmono
  have hpos2 : 1 ≤ (x.length + m + 1) ^ ((k + 1) * kr + 1) := Nat.one_le_pow _ _ (by omega)
  set Q := (x.length + m + 1) ^ ((k + 1) * kr + 1)
  have hleQ : (cr * (D + 1) ^ kr) * Q ≤ (cr * (D + 1) ^ kr + cr) * Q :=
    Nat.mul_le_mul_right Q (by omega)
  omega

/-! ## Section 4: Succinct Logspace Lifting and the `MCSP^A` Dichotomy Collapse Engine -/

/-- `SpaceProg` computing the polynomial `c * (inLen + 1) ^ k + c` from the active input length. -/
def polyBoundProg (c k : Nat) : SpaceProg :=
  pAdd (pMul (.const c) (pPow (pAdd .inLen (.const 1)) (.const k))) (.const c)

/-- Correctness and space bound for `polyBoundProg c k`: evaluates `c * (orc.len + 1) ^ k + c`
whenever the budget `B` accommodates intermediate operands and the result bit-width. -/
theorem polyBoundProg_spec {B : Nat} (c k : Nat) (orc : BitOracle) (arg : Nat)
    (ha : Nat.size arg ≤ B)
    (hB : 4 * (k * Nat.size (orc.len + 1) + Nat.size c + Nat.size k + Nat.size orc.len + 4) ≤ B) :
    EvalOk B (polyBoundProg c k) orc arg (c * (orc.len + 1) ^ k + c) := by
  have hlen_sz : Nat.size orc.len ≤ B := by omega
  have h1_sz : Nat.size 1 ≤ B := by simp; omega
  have hlp_sz : Nat.size (Nat.pair orc.len 1) ≤ B := by
    have := size_pair_le orc.len 1; simp at this; omega
  have hl1_sz : Nat.size (orc.len + 1) ≤ B := by
    have := size_add_le orc.len 1; simp at this; omega
  have hl1 : EvalOk B (pAdd .inLen (.const 1)) orc arg (orc.len + 1) := by
    simpa [pAdd, evalBinOp, Nat.unpair_pair] using
      evalOk_pBin (op := .add) ha (evalOk_inLen orc arg ha hlen_sz)
        (evalOk_const orc arg 1 ha h1_sz) hlp_sz (by simpa [evalBinOp, Nat.unpair_pair] using hl1_sz)
  have hpow_sz : Nat.size ((orc.len + 1) ^ k) ≤ k * Nat.size (orc.len + 1) + 1 :=
    size_pow_le (orc.len + 1) k
  have hpk_sz : Nat.size (Nat.pair (orc.len + 1) k) ≤ B := by
    have := size_pair_le (orc.len + 1) k; have := size_add_le orc.len 1; simp at this; omega
  have hpow : EvalOk B (pPow (pAdd .inLen (.const 1)) (.const k)) orc arg ((orc.len + 1) ^ k) := by
    simpa [pPow, evalBinOp, Nat.unpair_pair] using
      evalOk_pBin (op := .pow) ha hl1 (evalOk_const orc arg k ha (by omega)) hpk_sz
        (by simpa [evalBinOp, Nat.unpair_pair] using le_trans hpow_sz (by omega))
  have hmul_sz : Nat.size (c * (orc.len + 1) ^ k) ≤ Nat.size c + k * Nat.size (orc.len + 1) + 1 := by
    have := size_mul_le c ((orc.len + 1) ^ k); omega
  have hcm_sz : Nat.size (Nat.pair c ((orc.len + 1) ^ k)) ≤ B := by
    have := size_pair_le c ((orc.len + 1) ^ k); omega
  have hmul : EvalOk B (pMul (.const c) (pPow (pAdd .inLen (.const 1)) (.const k))) orc arg
      (c * (orc.len + 1) ^ k) := by
    simpa [pMul, evalBinOp, Nat.unpair_pair] using
      evalOk_pBin (op := .mul) ha (evalOk_const orc arg c ha (by omega)) hpow hcm_sz
        (by simpa [evalBinOp, Nat.unpair_pair] using le_trans hmul_sz (by omega))
  have hadd_p : Nat.size (Nat.pair (c * (orc.len + 1) ^ k) c) ≤ B := by
    have := size_pair_le (c * (orc.len + 1) ^ k) c; omega
  have hadd_r : Nat.size (c * (orc.len + 1) ^ k + c) ≤ B := by
    have := size_add_le (c * (orc.len + 1) ^ k) c; omega
  simpa [polyBoundProg, pAdd, evalBinOp, Nat.unpair_pair] using
    evalOk_pBin (op := .add) ha hmul (evalOk_const orc arg c ha (by omega)) hadd_p
      (by simpa [evalBinOp, Nat.unpair_pair] using hadd_r)

/-- A succinct exponentially long word family `Y : Word → Word` whose output length and individual
bits are computable in polynomial space `spaceC * (|x| + 1) ^ spaceK + spaceC`. -/
structure SuccinctWordFamily (Y : Word → Word) where
  -- Program computing `(Y x).length` on `(wordOracle x, 0)`.
  lenProg : SpaceProg
  -- Program computing bit `j` of `Y x` (`0` or `nonzero`) on `(wordOracle x, j)`.
  bitProg : SpaceProg
  -- Constant factor of the polynomial space bound.
  spaceC : Nat
  -- Polynomial degree of the space bound.
  spaceK : Nat
  -- Correctness of `lenProg` at budget `spaceC * (x.length + 1) ^ spaceK + spaceC`.
  len_ok : ∀ x : Word,
    EvalOk (spaceC * (x.length + 1) ^ spaceK + spaceC) lenProg (wordOracle x) 0 (Y x).length
  -- Correctness of `bitProg` on every bit index `j` of bit-width within the space budget.
  bit_ok : ∀ (x : Word) (j : Nat),
    Nat.size j ≤ spaceC * (x.length + 1) ^ spaceK + spaceC →
    ∃ vb tb, evalST (spaceC * (x.length + 1) ^ spaceK + spaceC) bitProg (wordOracle x) j =
      some (vb, tb) ∧ (vb ≠ 0 ↔ (Y x).getD j false = true)

/-- The bit-width of `(Y x).length` for any `SuccinctWordFamily Y` is polynomially bounded. -/
theorem SuccinctWordFamily.size_len_le {Y : Word → Word} (fam : SuccinctWordFamily Y) (x : Word) :
    Nat.size (Y x).length ≤ fam.spaceC * (x.length + 1) ^ fam.spaceK + fam.spaceC := by
  rcases fam.len_ok x with ⟨t, ht⟩
  exact evalST_ok_size_le fam.lenProg (wordOracle x) 0 (Y x).length t ht

/-- If `Nat.size a < Nat.size b`, then `a < b`. -/
theorem lt_of_size_lt {a b : Nat} (h : Nat.size a < Nat.size b) : a < b := by
  by_contra hge
  have := Nat.size_le_size (show b ≤ a by omega)
  omega

/-- Elementary arithmetic helper: `2 * Nat.size m ≤ m` whenever `64 ≤ m`. -/
theorem two_mul_size_le_of_ge {m : Nat} (hm : 64 ≤ m) : 2 * Nat.size m ≤ m := by
  have hq : ∀ r, 6 ≤ r → 2 * r + 2 ≤ 2 ^ r := by
    intro r hr
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hr
    clear hr
    induction d with
    | zero => norm_num
    | succ d ih => rw [← Nat.add_assoc, pow_succ]; omega
  have h1 : m < 2 ^ (m / 2) := by have := hq (m / 2) (by omega); omega
  have h2 : Nat.size m ≤ m / 2 := Nat.size_le.mpr h1
  omega

/-- Elementary polynomial-vs-size domination helper for `polyBoundProg_spec`. -/
theorem poly_budget_for_polyBound {c k C K n : Nat} (hk : k ≤ K) (hK : 1 ≤ K)
    (hC : 16 * (K + 1) * (Nat.size c + Nat.size k + 8) ≤ C) :
    4 * (k * Nat.size (n + 1) + Nat.size c + Nat.size k + Nat.size n + 4) ≤
      C * (n + 1) ^ K + C := by
  set M := Nat.size c + Nat.size k + 8
  have hpos : 1 ≤ (n + 1) ^ K := Nat.one_le_pow _ _ (by omega)
  have hlin : n + 1 ≤ (n + 1) ^ K := Nat.le_self_pow (by omega) (n + 1)
  have hs1 : Nat.size (n + 1) ≤ n + 1 := nat_size_le_self (n + 1)
  have hs0 : Nat.size n ≤ n + 1 := le_trans (Nat.size_le_size (by omega)) hs1
  have h1 : k * Nat.size (n + 1) ≤ (K + 1) * (n + 1) ^ K :=
    calc k * Nat.size (n + 1) ≤ (K + 1) * (n + 1) := Nat.mul_le_mul (by omega) hs1
      _ ≤ (K + 1) * (n + 1) ^ K := Nat.mul_le_mul_left _ hlin
  have h2 : Nat.size n ≤ (K + 1) * (n + 1) ^ K :=
    calc Nat.size n ≤ 1 * (n + 1) := by omega
      _ ≤ (K + 1) * (n + 1) ^ K := Nat.mul_le_mul (by omega) hlin
  have h3 : (K + 1) * (n + 1) ^ K ≤ (K + 1) * M * (n + 1) ^ K := by
    calc (K + 1) * (n + 1) ^ K = (K + 1) * 1 * (n + 1) ^ K := by ring
      _ ≤ (K + 1) * M * (n + 1) ^ K := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
  have h4 : M ≤ (K + 1) * M * (n + 1) ^ K := by
    calc M = 1 * M * 1 := by ring
      _ ≤ (K + 1) * M * (n + 1) ^ K := Nat.mul_le_mul (Nat.mul_le_mul_right M (by omega)) hpos
  have hM : Nat.size c + Nat.size k + 4 ≤ M := by omega
  have h5 : 16 * (K + 1) * M * (n + 1) ^ K ≤ C * (n + 1) ^ K := Nat.mul_le_mul_right _ hC
  have h6 : 16 * (K + 1) * M * (n + 1) ^ K = 16 * ((K + 1) * M * (n + 1) ^ K) := by ring
  omega

/-- Elementary polynomial domination: if `a * c₁ + b ≤ c₂` and `k₁ ≤ k₂`, then
`a * (c₁ * (n + 1) ^ k₁ + c₁) + b ≤ c₂ * (n + 1) ^ k₂ + c₂`. -/
theorem poly_linear_le {a b c₁ c₂ k₁ k₂ n : Nat} (hc : a * c₁ + b ≤ c₂) (hk : k₁ ≤ k₂) :
    a * (c₁ * (n + 1) ^ k₁ + c₁) + b ≤ c₂ * (n + 1) ^ k₂ + c₂ := by
  have hp : (n + 1) ^ k₁ ≤ (n + 1) ^ k₂ := Nat.pow_le_pow_right (by omega) hk
  have h1 : a * (c₁ * (n + 1) ^ k₁) ≤ (a * c₁) * (n + 1) ^ k₂ := by
    rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_left _ hp
  have h2 : (a * c₁) * (n + 1) ^ k₂ ≤ c₂ * (n + 1) ^ k₂ := Nat.mul_le_mul_right _ (by omega)
  have h3 : a * (c₁ * (n + 1) ^ k₁ + c₁) = a * (c₁ * (n + 1) ^ k₁) + a * c₁ := Nat.mul_add _ _ _
  omega

/-- Auxiliary guarded bit program for `ahk17_succinct_logspace_bit_pspace`. -/
private def liftSubBitProg (famBit : SpaceProg) (c k : Nat) : SpaceProg :=
  .cond (pLe (pNatSize .snd) (polyBoundProg c k)) (.comp famBit .snd) (.const 0)

/-- Correctness of `liftSubBitProg` on any succinct family `X`. -/
private theorem liftSubBitProg_spec {X : Word → Word} (fam : SuccinctWordFamily X)
    (cF cSub kTot : Nat) (hk : fam.spaceK ≤ kTot) (hk1 : 1 ≤ kTot)
    (hcF : fam.spaceC ≤ cF) (hcSub1 : 8 * cF + 32 ≤ cSub)
    (hcSub2 : 16 * (kTot + 1) * (Nat.size fam.spaceC + Nat.size fam.spaceK + 8) ≤ cSub)
    (x : Word) (iArg : Nat)
    (hiArg : Nat.size iArg ≤ 2 * (cF * (x.length + 1) ^ fam.spaceK + cF) + 4)
    (k : Nat) (hk_sz : Nat.size k ≤ 2 * (cF * (x.length + 1) ^ fam.spaceK + cF) + 4) :
    ∃ vb tb, evalST (cSub * (x.length + 1) ^ kTot + cSub)
        (liftSubBitProg fam.bitProg fam.spaceC fam.spaceK)
        (wordOracle x) (Nat.pair iArg k) = some (vb, tb) ∧
      (vb ≠ 0 ↔ (X x).getD k false = true) := by
  set n := x.length
  set BF := cF * (n + 1) ^ fam.spaceK + cF
  set BSub := cSub * (n + 1) ^ kTot + cSub
  set BX := fam.spaceC * (n + 1) ^ fam.spaceK + fam.spaceC
  have h8BF : 8 * BF + 32 ≤ BSub := poly_linear_le hcSub1 hk
  have hBX_BF : BX ≤ BF := by
    simpa [BX, BF] using poly_linear_le (a := 1) (b := 0) (c₁ := fam.spaceC) (c₂ := cF) (n := n)
      (by omega) (le_refl fam.spaceK)
  have hBX_BSub : BX ≤ BSub := by omega
  have ha : Nat.size (Nat.pair iArg k) ≤ BSub := by have := size_pair_le iArg k; omega
  have hk_e : EvalOk BSub .snd (wordOracle x) (Nat.pair iArg k) k := by
    simpa [Nat.unpair_pair] using evalOk_snd (wordOracle x) (Nat.pair iArg k) ha
  have hszk_e : EvalOk BSub (pNatSize .snd) (wordOracle x) (Nat.pair iArg k) (Nat.size k) := by
    have hr : Nat.size (Nat.size k) ≤ BSub := le_trans (nat_size_le_self _) (by omega)
    simpa [pNatSize, evalBinOp] using evalOk_pUn (op := .natSize) ha hk_e (by simpa [evalBinOp] using hr)
  have hpolyX : EvalOk BSub (polyBoundProg fam.spaceC fam.spaceK) (wordOracle x) (Nat.pair iArg k) BX :=
    polyBoundProg_spec fam.spaceC fam.spaceK (wordOracle x) (Nat.pair iArg k) ha
      (by simpa [wordOracle_len, n] using poly_budget_for_polyBound hk hk1 hcSub2)
  have hcond : EvalOk BSub (pLe (pNatSize .snd) (polyBoundProg fam.spaceC fam.spaceK))
      (wordOracle x) (Nat.pair iArg k) (if Nat.size k ≤ BX then 1 else 0) := by
    have h1 : Nat.size (Nat.size k) ≤ 2 * BF + 4 := le_trans (nat_size_le_self _) hk_sz
    have h2 : Nat.size BX ≤ BF := le_trans (nat_size_le_self BX) hBX_BF
    have hp : Nat.size (Nat.pair (Nat.size k) BX) ≤ BSub := by
      have := size_pair_le (Nat.size k) BX; omega
    simpa [pLe, evalBinOp, Nat.unpair_pair] using
      evalOk_pBin (op := .le) ha hszk_e hpolyX hp
        (by simp only [evalBinOp, Nat.unpair_pair]; split_ifs <;> (simp; try omega))
  unfold liftSubBitProg
  by_cases hkle : Nat.size k ≤ BX
  · rcases fam.bit_ok x k hkle with ⟨vb, tb, htb, hiff⟩
    have hcomp : EvalOk BSub (.comp fam.bitProg .snd) (wordOracle x) (Nat.pair iArg k) vb :=
      evalOk_comp ha hk_e ⟨tb, evalST_mono_budget hBX_BSub fam.bitProg (wordOracle x) k htb⟩
    obtain ⟨t, ht⟩ := evalOk_cond ha hcond (by simpa [hkle] using hcomp)
    exact ⟨vb, t, ht, hiff⟩
  · have hlen_lt : (X x).length < k :=
      lt_of_size_lt (lt_of_le_of_lt (fam.size_len_le x) (Nat.lt_of_not_ge hkle))
    have hfalse : (X x).getD k false = false := by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_none (le_of_lt hlen_lt), Option.getD_none]
    obtain ⟨t, ht⟩ := evalOk_cond ha hcond (by simpa [hkle] using evalOk_const _ _ 0 ha (by simp))
    exact ⟨0, t, ht, by rw [hfalse]; simp⟩

/-- Polynomial space constant `cF` for the inner logspace transducer on a succinct family. -/
private def liftCF (fC xC : Nat) : Nat := fC * xC + fC + xC + 8

/-- Polynomial space constant `cSub` for virtual-input bit queries in `ahk17_succinct_logspace_bit_pspace`. -/
private def liftCSub (fC xC xK : Nat) : Nat :=
  8 * liftCF fC xC + 32 + 16 * (xK + 2) * (Nat.size xC + Nat.size xK + 8)

/-- Polynomial space constant `cTot` for the composed succinct family in `ahk17_succinct_logspace_bit_pspace`. -/
private def liftCTot (fC xC xK : Nat) : Nat :=
  16 * liftCSub fC xC xK + 64 +
    16 * (xK + 2) * (Nat.size (liftCSub fC xC xK) + Nat.size (liftCF fC xC) + Nat.size (xK + 1) + 8)

/-- **Succinct Logspace Composition Lemma (`ahk17_succinct_logspace_bit_pspace`):**
Composing any `LogspaceTransducer` `f` (`O(log |X|)` worktape) onto a `SuccinctWordFamily` `X`
(`|X(x)| ≤ 2^{poly(|x|)}`) produces a `SuccinctWordFamily` for `x ↦ f.evalWord (X x)`. -/
def ahk17_succinct_logspace_bit_pspace {X : Word → Word} (fam : SuccinctWordFamily X)
    (f : LogspaceTransducer) : SuccinctWordFamily (fun x => f.evalWord (X x)) :=
  let cF := liftCF f.spaceC fam.spaceC
  let kF := fam.spaceK
  let kTot := kF + 1
  let cSub := liftCSub f.spaceC fam.spaceC kF
  let cTot := liftCTot f.spaceC fam.spaceC kF
  let subLenP := SpaceProg.comp fam.lenProg (.const 0)
  let subBitP := liftSubBitProg fam.bitProg fam.spaceC kF
  let bodyBit := SpaceProg.cond (pLt .id (.comp f.lenProg (.const 0))) f.bitProg (.const 0)
  let lenP := SpaceProg.comp (.subInput subLenP subBitP (.comp f.lenProg (.const 0)))
    (.pair (polyBoundProg cSub kTot) (.const 0))
  let bitSub := SpaceProg.comp (.subInput subLenP subBitP bodyBit)
    (.pair (polyBoundProg cSub kTot) .id)
  let bitP := SpaceProg.cond (pLe (pNatSize .id) (polyBoundProg cF kF)) bitSub (.const 0)
  have hcF_ge : f.spaceC * fam.spaceC + f.spaceC ≤ cF ∧ fam.spaceC ≤ cF := by
    dsimp only [cF, liftCF]; omega
  have hcSub_ge : 8 * cF + 32 ≤ cSub ∧
      16 * (kTot + 1) * (Nat.size fam.spaceC + Nat.size kF + 8) ≤ cSub := by
    have hkt : kTot + 1 = kF + 2 := rfl
    rw [hkt]; dsimp only [cSub, cF, liftCSub]; omega
  have hcTot_ge : 16 * cSub + 64 ≤ cTot ∧
      16 * (kTot + 1) * (Nat.size cSub + Nat.size kTot + 8) ≤ cTot ∧
      16 * (kTot + 1) * (Nat.size cF + Nat.size kF + 8) ≤ cTot := by
    have hszkF : Nat.size kF ≤ Nat.size kTot := Nat.size_le_size (by omega)
    have h1 : 16 * (kTot + 1) * (Nat.size cSub + Nat.size kTot + 8) ≤
        16 * (kTot + 1) * (Nat.size cSub + Nat.size cF + Nat.size kTot + 8) :=
      Nat.mul_le_mul_left _ (by omega)
    have h2 : 16 * (kTot + 1) * (Nat.size cF + Nat.size kF + 8) ≤
        16 * (kTot + 1) * (Nat.size cSub + Nat.size cF + Nat.size kTot + 8) :=
      Nat.mul_le_mul_left _ (by omega)
    have hdef : cTot = 16 * cSub + 64 +
        16 * (kTot + 1) * (Nat.size cSub + Nat.size cF + Nat.size kTot + 8) := rfl
    omega
  { lenProg := lenP
    bitProg := bitP
    spaceC := cTot
    spaceK := kTot
    len_ok := fun x => by
      set BF := cF * (x.length + 1) ^ fam.spaceK + cF
      set BSub := cSub * (x.length + 1) ^ kTot + cSub
      set BTot := cTot * (x.length + 1) ^ kTot + cTot
      have h8BF : 8 * BF + 32 ≤ BSub := poly_linear_le hcSub_ge.1 (by omega : kF ≤ kTot)
      have h4BSub : 4 * BSub + 16 ≤ BTot := poly_linear_le (by omega) (le_refl kTot)
      have hBX : fam.spaceC * (x.length + 1) ^ fam.spaceK + fam.spaceC ≤ BSub := by
        have h1 : fam.spaceC * (x.length + 1) ^ kF + fam.spaceC ≤ BF := by
          simpa [BF] using poly_linear_le (a := 1) (b := 0) (c₁ := fam.spaceC) (c₂ := cF)
            (n := x.length) (by omega) (le_refl kF)
        exact le_trans h1 (by omega)
      have hBf : f.spaceC * Nat.size (X x).length + f.spaceC ≤ BF := by
        have h1 := Nat.mul_le_mul_left f.spaceC (fam.size_len_le x)
        have h2 : f.spaceC * (fam.spaceC * (x.length + 1) ^ fam.spaceK + fam.spaceC) + f.spaceC ≤ BF :=
          poly_linear_le hcF_ge.1 (le_refl fam.spaceK)
        exact le_trans (by omega) h2
      have h0 : Nat.size 0 ≤ BTot := by simp
      have hsubP : EvalOk BTot (polyBoundProg cSub kTot) (wordOracle x) 0 BSub :=
        polyBoundProg_spec cSub kTot (wordOracle x) 0 h0
          (by simpa [wordOracle_len] using
            poly_budget_for_polyBound (le_refl kTot) (by omega) hcTot_ge.2.1)
      have harg_sz : Nat.size (Nat.pair BSub 0) ≤ BTot := by
        have := nat_size_le_self BSub; have := size_pair_le BSub 0; simp at this; omega
      apply evalOk_comp h0 (evalOk_pair h0 hsubP (evalOk_const _ 0 0 h0 h0) harg_sz)
      have hlen_sub : EvalOk BSub subLenP (wordOracle x) 0 (X x).length := by
        obtain ⟨t, ht⟩ := fam.len_ok x
        exact evalOk_comp (by simp) (evalOk_const _ 0 0 (by simp) (by simp))
          ⟨t, evalST_mono_budget hBX fam.lenProg (wordOracle x) 0 ht⟩
      have hbody : EvalOk (2 * BF + 4) (.comp f.lenProg (.const 0)) (wordOracle (X x)) 0
          (f.evalWord (X x)).length := by
        rw [LogspaceTransducer.evalWord_length]
        obtain ⟨t, ht⟩ := f.evalLen_spec (X x)
        exact evalOk_comp (by simp) (evalOk_const _ 0 0 (by simp) (by simp))
          ⟨t, evalST_mono_budget (by omega) f.lenProg (wordOracle (X x)) 0 ht⟩
      exact evalOk_subInput (by omega) (by omega) subLenP subBitP (.comp f.lenProg (.const 0))
        (wordOracle x) 0 (X x) (f.evalWord (X x)).length harg_sz hlen_sub
        (liftSubBitProg_spec fam cF cSub kTot (by omega) (by omega) hcF_ge.2 hcSub_ge.1 hcSub_ge.2
          x 0 (by simp)) hbody
    bit_ok := fun x j hj => by
      set BF := cF * (x.length + 1) ^ fam.spaceK + cF
      set BSub := cSub * (x.length + 1) ^ kTot + cSub
      set BTot := cTot * (x.length + 1) ^ kTot + cTot
      have h8BF : 8 * BF + 32 ≤ BSub := poly_linear_le hcSub_ge.1 (by omega : kF ≤ kTot)
      have h4BSub : 4 * BSub + 16 ≤ BTot := poly_linear_le (by omega) (le_refl kTot)
      have hBX : fam.spaceC * (x.length + 1) ^ fam.spaceK + fam.spaceC ≤ BSub := by
        have h1 : fam.spaceC * (x.length + 1) ^ kF + fam.spaceC ≤ BF := by
          simpa [BF] using poly_linear_le (a := 1) (b := 0) (c₁ := fam.spaceC) (c₂ := cF)
            (n := x.length) (by omega) (le_refl kF)
        exact le_trans h1 (by omega)
      have hBf : f.spaceC * Nat.size (X x).length + f.spaceC ≤ BF := by
        have h1 := Nat.mul_le_mul_left f.spaceC (fam.size_len_le x)
        have h2 : f.spaceC * (fam.spaceC * (x.length + 1) ^ fam.spaceK + fam.spaceC) + f.spaceC ≤ BF :=
          poly_linear_le hcF_ge.1 (le_refl fam.spaceK)
        exact le_trans (by omega) h2
      have hszj_e : EvalOk BTot (pNatSize .id) (wordOracle x) j (Nat.size j) := by
        have hr : Nat.size (Nat.size j) ≤ BTot := le_trans (nat_size_le_self _) hj
        simpa [pNatSize, evalBinOp] using
          evalOk_pUn (op := .natSize) hj (evalOk_id _ j hj) (by simpa [evalBinOp] using hr)
      have hpolyF : EvalOk BTot (polyBoundProg cF kF) (wordOracle x) j BF :=
        polyBoundProg_spec cF kF (wordOracle x) j hj
          (by simpa [wordOracle_len] using
            poly_budget_for_polyBound (by omega : kF ≤ kTot) (by omega) hcTot_ge.2.2)
      have hcond : EvalOk BTot (pLe (pNatSize .id) (polyBoundProg cF kF)) (wordOracle x) j
          (if Nat.size j ≤ BF then 1 else 0) := by
        have h64 : 64 ≤ BTot := by
          have : 1 ≤ (x.length + 1) ^ kTot := Nat.one_le_pow _ _ (by omega); omega
        have hszBTot : 2 * Nat.size BTot ≤ BTot := two_mul_size_le_of_ge h64
        have hsz_szj : Nat.size (Nat.size j) ≤ Nat.size BTot := Nat.size_le_size hj
        have hsz_BF : Nat.size BF ≤ BF := nat_size_le_self BF
        have hp : Nat.size (Nat.pair (Nat.size j) BF) ≤ BTot := by
          have := size_pair_le (Nat.size j) BF; omega
        simpa [pLe, evalBinOp, Nat.unpair_pair] using
          evalOk_pBin (op := .le) hj hszj_e hpolyF hp
            (by simp only [evalBinOp, Nat.unpair_pair]; split_ifs <;> (simp; try omega))
      by_cases hjF : Nat.size j ≤ BF
      · have hsubP : EvalOk BTot (polyBoundProg cSub kTot) (wordOracle x) j BSub :=
          polyBoundProg_spec cSub kTot (wordOracle x) j hj
            (by simpa [wordOracle_len] using
              poly_budget_for_polyBound (le_refl kTot) (by omega) hcTot_ge.2.1)
        have harg_sz : Nat.size (Nat.pair BSub j) ≤ BTot := by
          have := nat_size_le_self BSub; have := size_pair_le BSub j; omega
        have hlen_sub : EvalOk BSub subLenP (wordOracle x) j (X x).length := by
          obtain ⟨t, ht⟩ := fam.len_ok x
          exact evalOk_comp (by omega) (evalOk_const _ j 0 (by omega) (by simp))
            ⟨t, evalST_mono_budget hBX fam.lenProg (wordOracle x) 0 ht⟩
        set BBody := 2 * BF + 4
        have hjB : Nat.size j ≤ BBody := by omega
        have hflen : EvalOk BBody (.comp f.lenProg (.const 0)) (wordOracle (X x)) j (f.evalLen (X x)) := by
          obtain ⟨t, ht⟩ := f.evalLen_spec (X x)
          exact evalOk_comp hjB (evalOk_const _ j 0 hjB (by simp))
            ⟨t, evalST_mono_budget (by omega) f.lenProg (wordOracle (X x)) 0 ht⟩
        have hlt_cond : EvalOk BBody (pLt .id (.comp f.lenProg (.const 0))) (wordOracle (X x)) j
            (if j < f.evalLen (X x) then 1 else 0) := by
          have hszL : Nat.size (f.evalLen (X x)) ≤ BF := le_trans (f.size_evalLen_le (X x)) hBf
          have hp : Nat.size (Nat.pair j (f.evalLen (X x))) ≤ BBody := by
            have := size_pair_le j (f.evalLen (X x)); omega
          simpa [pLt, evalBinOp, Nat.unpair_pair] using
            evalOk_pBin (op := .lt) hjB (evalOk_id _ j hjB) hflen hp
              (by simp only [evalBinOp, Nat.unpair_pair]; split_ifs <;> (simp; try omega))
        by_cases hjlen : j < f.evalLen (X x)
        · have hjf : Nat.size j ≤ f.spaceC * Nat.size (X x).length + f.spaceC :=
            le_trans (Nat.size_le_size (le_of_lt hjlen)) (f.size_evalLen_le (X x))
          rcases f.evalBit_spec (X x) hjf with ⟨vb, tb, htb, hiff⟩
          have hbody_ok : EvalOk BBody bodyBit (wordOracle (X x)) j vb := by
            apply evalOk_cond hjB hlt_cond
            rw [ite_eq_left (by simp [hjlen])]
            exact ⟨tb, evalST_mono_budget (by omega) f.bitProg (wordOracle (X x)) j htb⟩
          have hsub_ok : EvalOk BTot bitSub (wordOracle x) j vb :=
            evalOk_comp hj (evalOk_pair hj hsubP (evalOk_id _ j hj) harg_sz)
              (evalOk_subInput (by omega) (by omega) subLenP subBitP bodyBit (wordOracle x) j (X x) vb
                harg_sz hlen_sub
                (liftSubBitProg_spec fam cF cSub kTot (by omega) (by omega) hcF_ge.2 hcSub_ge.1
                  hcSub_ge.2 x j hjB) hbody_ok)
          obtain ⟨t, ht⟩ := evalOk_cond hj hcond (by simpa [hjF] using hsub_ok)
          refine ⟨vb, t, ht, ?_⟩
          rw [LogspaceTransducer.evalWord_getD f (X x) hjlen]; exact hiff
        · have hbody_ok : EvalOk BBody bodyBit (wordOracle (X x)) j 0 :=
            evalOk_cond hjB hlt_cond (by simpa [hjlen] using evalOk_const _ j 0 hjB (by simp))
          have hsub_ok : EvalOk BTot bitSub (wordOracle x) j 0 :=
            evalOk_comp hj (evalOk_pair hj hsubP (evalOk_id _ j hj) harg_sz)
              (evalOk_subInput (by omega) (by omega) subLenP subBitP bodyBit (wordOracle x) j (X x) 0
                harg_sz hlen_sub
                (liftSubBitProg_spec fam cF cSub kTot (by omega) (by omega) hcF_ge.2 hcSub_ge.1
                  hcSub_ge.2 x j hjB) hbody_ok)
          obtain ⟨t, ht⟩ := evalOk_cond hj hcond (by simpa [hjF] using hsub_ok)
          have hfalse : (f.evalWord (X x)).getD j false = false := by
            have hge : (f.evalWord (X x)).length ≤ j := by
              rw [LogspaceTransducer.evalWord_length]; omega
            simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_none hge, Option.getD_none]
          exact ⟨0, t, ht, by rw [hfalse]; simp⟩
      · have hlen_lt : (f.evalWord (X x)).length < j := by
          rw [LogspaceTransducer.evalWord_length]
          exact lt_of_size_lt (lt_of_le_of_lt (le_trans (f.size_evalLen_le (X x)) hBf) (by omega))
        have hfalse : (f.evalWord (X x)).getD j false = false := by
          simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_none (le_of_lt hlen_lt), Option.getD_none]
        obtain ⟨t, ht⟩ := evalOk_cond hj hcond (by simpa [hjF] using evalOk_const _ j 0 hj (by simp))
        exact ⟨0, t, ht, by rw [hfalse]; simp⟩ }

/-! ### Reusable `EvalOk` Combinator Wrappers and Flat-Circuit State Packing -/

/-- Concise `EvalOk` wrapper for `pAdd`. -/
theorem evalOk_pAdd {B : Nat} {p q : SpaceProg} {orc : BitOracle} {arg a b : Nat}
    (ha : Nat.size arg ≤ B) (h1 : EvalOk B p orc arg a) (h2 : EvalOk B q orc arg b)
    (hp : Nat.size (Nat.pair a b) ≤ B) (hr : Nat.size (a + b) ≤ B) :
    EvalOk B (pAdd p q) orc arg (a + b) := by
  simpa [pAdd, evalBinOp, Nat.unpair_pair] using
    evalOk_pBin (op := .add) ha h1 h2 hp (by simpa [evalBinOp, Nat.unpair_pair] using hr)

/-- Concise `EvalOk` wrapper for `pSub`. -/
theorem evalOk_pSub {B : Nat} {p q : SpaceProg} {orc : BitOracle} {arg a b : Nat}
    (ha : Nat.size arg ≤ B) (h1 : EvalOk B p orc arg a) (h2 : EvalOk B q orc arg b)
    (hp : Nat.size (Nat.pair a b) ≤ B) (hr : Nat.size (a - b) ≤ B) :
    EvalOk B (pSub p q) orc arg (a - b) := by
  simpa [pSub, evalBinOp, Nat.unpair_pair] using
    evalOk_pBin (op := .sub) ha h1 h2 hp (by simpa [evalBinOp, Nat.unpair_pair] using hr)

/-- Concise `EvalOk` wrapper for `pMul`. -/
theorem evalOk_pMul {B : Nat} {p q : SpaceProg} {orc : BitOracle} {arg a b : Nat}
    (ha : Nat.size arg ≤ B) (h1 : EvalOk B p orc arg a) (h2 : EvalOk B q orc arg b)
    (hp : Nat.size (Nat.pair a b) ≤ B) (hr : Nat.size (a * b) ≤ B) :
    EvalOk B (pMul p q) orc arg (a * b) := by
  simpa [pMul, evalBinOp, Nat.unpair_pair] using
    evalOk_pBin (op := .mul) ha h1 h2 hp (by simpa [evalBinOp, Nat.unpair_pair] using hr)

/-- Concise `EvalOk` wrapper for `pDiv`. -/
theorem evalOk_pDiv {B : Nat} {p q : SpaceProg} {orc : BitOracle} {arg a b : Nat}
    (ha : Nat.size arg ≤ B) (h1 : EvalOk B p orc arg a) (h2 : EvalOk B q orc arg b)
    (hp : Nat.size (Nat.pair a b) ≤ B) (hr : Nat.size (a / b) ≤ B) :
    EvalOk B (pDiv p q) orc arg (a / b) := by
  simpa [pDiv, evalBinOp, Nat.unpair_pair] using
    evalOk_pBin (op := .div) ha h1 h2 hp (by simpa [evalBinOp, Nat.unpair_pair] using hr)

/-- Concise `EvalOk` wrapper for `pMod`. -/
theorem evalOk_pMod {B : Nat} {p q : SpaceProg} {orc : BitOracle} {arg a b : Nat}
    (ha : Nat.size arg ≤ B) (h1 : EvalOk B p orc arg a) (h2 : EvalOk B q orc arg b)
    (hp : Nat.size (Nat.pair a b) ≤ B) (hr : Nat.size (a % b) ≤ B) :
    EvalOk B (pMod p q) orc arg (a % b) := by
  simpa [pMod, evalBinOp, Nat.unpair_pair] using
    evalOk_pBin (op := .mod) ha h1 h2 hp (by simpa [evalBinOp, Nat.unpair_pair] using hr)

/-- Concise `EvalOk` wrapper for `pEq`. -/
theorem evalOk_pEq {B : Nat} {p q : SpaceProg} {orc : BitOracle} {arg a b : Nat}
    (ha : Nat.size arg ≤ B) (h1 : EvalOk B p orc arg a) (h2 : EvalOk B q orc arg b)
    (hp : Nat.size (Nat.pair a b) ≤ B) (h1B : 1 ≤ B) :
    EvalOk B (pEq p q) orc arg (if a == b then 1 else 0) := by
  simpa [pEq, evalBinOp, Nat.unpair_pair] using
    evalOk_pBin (op := .eq) ha h1 h2 hp
      (by simp only [evalBinOp, Nat.unpair_pair]; split_ifs <;> (simp; try omega))

/-- Concise `EvalOk` wrapper for `pLt`. -/
theorem evalOk_pLt {B : Nat} {p q : SpaceProg} {orc : BitOracle} {arg a b : Nat}
    (ha : Nat.size arg ≤ B) (h1 : EvalOk B p orc arg a) (h2 : EvalOk B q orc arg b)
    (hp : Nat.size (Nat.pair a b) ≤ B) (h1B : 1 ≤ B) :
    EvalOk B (pLt p q) orc arg (if a < b then 1 else 0) := by
  simpa [pLt, evalBinOp, Nat.unpair_pair] using
    evalOk_pBin (op := .lt) ha h1 h2 hp
      (by simp only [evalBinOp, Nat.unpair_pair]; split_ifs <;> (simp; try omega))

/-- Concise `EvalOk` wrapper for `pLe`. -/
theorem evalOk_pLe {B : Nat} {p q : SpaceProg} {orc : BitOracle} {arg a b : Nat}
    (ha : Nat.size arg ≤ B) (h1 : EvalOk B p orc arg a) (h2 : EvalOk B q orc arg b)
    (hp : Nat.size (Nat.pair a b) ≤ B) (h1B : 1 ≤ B) :
    EvalOk B (pLe p q) orc arg (if a ≤ b then 1 else 0) := by
  simpa [pLe, evalBinOp, Nat.unpair_pair] using
    evalOk_pBin (op := .le) ha h1 h2 hp
      (by simp only [evalBinOp, Nat.unpair_pair]; split_ifs <;> (simp; try omega))

/-- Concise `EvalOk` wrapper for `pBitAt`. -/
theorem evalOk_pBitAt {B : Nat} {p q : SpaceProg} {orc : BitOracle} {arg a b : Nat}
    (ha : Nat.size arg ≤ B) (h1 : EvalOk B p orc arg a) (h2 : EvalOk B q orc arg b)
    (hp : Nat.size (Nat.pair a b) ≤ B) (h1B : 1 ≤ B) :
    EvalOk B (pBitAt p q) orc arg ((a / 2 ^ b) % 2) := by
  have hr : Nat.size ((a / 2 ^ b) % 2) ≤ B := by
    have hlt : (a / 2 ^ b) % 2 < 2 := Nat.mod_lt _ (by omega)
    have hle : Nat.size ((a / 2 ^ b) % 2) ≤ 1 := Nat.size_le.mpr (by omega)
    omega
  simpa [pBitAt, evalBinOp, Nat.unpair_pair] using
    evalOk_pBin (op := .bitAt) ha h1 h2 hp (by simpa [evalBinOp, Nat.unpair_pair] using hr)

/-- Concise `EvalOk` wrapper for `pPow2`. -/
theorem evalOk_pPow2 {B : Nat} {p : SpaceProg} {orc : BitOracle} {arg a : Nat}
    (ha : Nat.size arg ≤ B) (h1 : EvalOk B p orc arg a) (hr : a + 1 ≤ B) :
    EvalOk B (pPow2 p) orc arg (2 ^ a) := by
  simpa [pPow2, evalBinOp] using
    evalOk_pUn (op := .pow2) ha h1 (by simpa [evalBinOp, size_two_pow] using hr)

/-- Concise `EvalOk` wrapper for `pPow`. -/
theorem evalOk_pPow {B : Nat} {p q : SpaceProg} {orc : BitOracle} {arg a b : Nat}
    (ha : Nat.size arg ≤ B) (h1 : EvalOk B p orc arg a) (h2 : EvalOk B q orc arg b)
    (hp : Nat.size (Nat.pair a b) ≤ B) (hr : Nat.size (a ^ b) ≤ B) :
    EvalOk B (pPow p q) orc arg (a ^ b) := by
  simpa [pPow, evalBinOp, Nat.unpair_pair] using
    evalOk_pBin (op := .pow) ha h1 h2 hp (by simpa [evalBinOp, Nat.unpair_pair] using hr)

/-- Pack a flat-instruction evaluator state `(vals, qWord)` into `Nat` via depth-2 Cantor pairing. -/
def packFlatSt (st : List Bool × Word) : Nat :=
  Nat.pair (Nat.pair st.1.length (bitsVal st.1)) (Nat.pair st.2.length (bitsVal st.2))

/-- Bit-width bound for `packFlatSt`: if both `vals.length ≤ s` and `qWord.length ≤ s`, then
`Nat.size (packFlatSt st) ≤ 4 * s`. -/
theorem size_packFlatSt_le (st : List Bool × Word) {s : Nat}
    (hv : st.1.length ≤ s) (hq : st.2.length ≤ s) :
    Nat.size (packFlatSt st) ≤ 4 * s := by
  have h1 : Nat.size st.1.length ≤ s := le_trans (nat_size_le_self _) hv
  have h2 : Nat.size (bitsVal st.1) ≤ s := le_trans (Nat.size_le.mpr (bitsVal_lt st.1)) hv
  have h3 : Nat.size st.2.length ≤ s := le_trans (nat_size_le_self _) hq
  have h4 : Nat.size (bitsVal st.2) ≤ s := le_trans (Nat.size_le.mpr (bitsVal_lt st.2)) hq
  have hp1 := size_pair_le st.1.length (bitsVal st.1)
  have hp2 := size_pair_le st.2.length (bitsVal st.2)
  have hp3 := size_pair_le (Nat.pair st.1.length (bitsVal st.1)) (Nat.pair st.2.length (bitsVal st.2))
  dsimp only [packFlatSt]; omega

/-- Each `stepInst` increases `vals.length` and `qWord.length` by at most `1`. -/
theorem stepInst_len_le (A : Oracle) (m W : Nat) (x : Fin m → Bool)
    (st : List Bool × Word) (inst : Nat) :
    (stepInst A m W x st inst).1.length ≤ st.1.length + 1 ∧
    (stepInst A m W x st inst).2.length ≤ st.2.length + 1 := by
  rcases hop : inst % 9 with _ | _ | _ | _ | _ | _ | _ | _ | op'
  · simp [stepInst, hop]
  · simp [stepInst, hop]
  · simp [stepInst, hop]
  · simp [stepInst, hop]
  · simp [stepInst, hop]
  · simp [stepInst, hop]
  · simp [stepInst, hop]
  · simp only [stepInst, hop]; split_ifs <;> simp
  · simp [stepInst, hop]

end PNP.AHK17SuccinctLogspaceLiftingCore
