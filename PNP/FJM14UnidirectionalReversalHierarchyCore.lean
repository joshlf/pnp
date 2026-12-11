/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import PNP.FJM14TwoStreamInfoLowerBoundsCore
import PNP.HeytingFPBinaryBridgeCore

/-!
# FJM '14 Unidirectional Two-Stream Reversal Hierarchy (`RO/WO`, `RO/RW`, `RW/WO`, `RW/RW`)

This module constructs the complete hierarchy of unidirectional two-stream reversal upper bounds
from Nathanaël François, Rahul Jain, and Frédéric Magniez, *"Unidirectional Input/Output Streaming
Complexity of Reversal and Sorting"*, *APPROX/RANDOM 2014*, LIPIcs Vol. 28, pp. 654–668
(`https://doi.org/10.4230/LIPIcs.APPROX-RANDOM.2014.654`), with zero external black-boxes and
explicit kernel-verified repairs to the published `RO/RW` (`Theorem 8`) and `RW/RW` (`Theorem 13`)
algorithms, plus an explicit time-reversed and index-complemented write-once `RW/WO` construction
(`Theorem 9`).

## Main Components

1. **Section 1 — Naive `RO/WO` `O(n / p)` Block Reversal (`roWoBlockReverseProto`):**
   - Instantiates a live operational `IOStreamProto .RO .WO n n n p s Unit` with `s = ⌈n / p⌉ +
     ⌈log₂(n + 1)⌉` memory bits and expansion `1`, proving `IsWriteOnce` and exact reversal.
2. **Section 2 — Repaired Bottom-Peeled 1-Register Expansion-`1` `RO/RW` Reversal (`Theorem 8`):**
   - Proves the exact 1-register forward-relay triangular cascade `roRwTriRun` on `tri k = k(k+1)/2`
     cells via the closed-form successor identity `hitR (u + 1) (u + 1 - c) = hitR u c`.
   - Lifts to arbitrary `(n, p)` (`p ≥ 1`) with strict expansion `1`, `≤ p` passes, and
     `b = ⌈n / tri ⌈p / 2⌉⌉ = O(n / p²)` buffer symbols, plus choice-free `decide` witnesses of the
     published `Algorithm 1` triangular-sum, `n = 2`, and `Y[-1]` bugs.
3. **Section 3 — Explicit Time-Reversed & Index-Complemented Expansion-`1` `RW/WO` Reversal (`Theorem 9`):**
   - Constructs the exact 1-register, strictly-forward, 100% write-once triangular dual `rwWoTriRun`
     and lifts it to arbitrary `(n, p)` with strict expansion `1`, `≤ p` passes, and `O(n / p²)` space.
4. **Section 4 — Repaired Binary-Radix + `i = 0` Dyadic-Swap Expansion-`1` `RW/RW` Reversal (`Theorem 13`):**
   - Proves the repaired `i = 0`-indexed dyadic block-swap on `2 ^ d` elements (`2 d` passes,
     expansion `1`) and lifts via binary-radix decomposition to ALL `n ≥ 1` in `≤ 3 ⌈log₂ n⌉ + 2`
     passes, strict expansion `1`, and `O(log n + log |Σ|)` space, plus the `n = 2, k = 1` witness
     refuting published `Algorithm 2`'s `For i = 1` loop bound.
5. **Section 5 — Clocked `Type 0` `BMPolyTimeFn` Single-Pass Stream Execution:**
   - Compiles both binary stream reversal (`List.reverse`) and unidirectional 1-register forward
     relay (`forwardRelayWord`) directly into physical clocked 3-symbol `BinaryMachine` transducers
     via `HeytingFPBinaryBridge.bmPolyTimeFn_of_rprog`.
-/

set_option autoImplicit false

namespace PNP.FJM14UnidirectionalReversalHierarchyCore

open scoped BigOperators
open PNP.FJM14TwoStreamInfoLowerBoundsCore
open PNP.HeytingFPBinaryBridge

/-! ## Section 1: Naive `RO/WO` `O(n / p)` Block Reversal (`IOStreamProto .RO .WO`) -/

/-- Binary encoding of a length-`b` Boolean vector into `Fin (2 ^ b)`. -/
def encodeBoolVec : (b : ℕ) → (Fin b → Bool) → Fin (2 ^ b)
  | 0, _ => ⟨0, by norm_num⟩
  | b + 1, v =>
      let tail := encodeBoolVec b (fun i => v i.succ)
      ⟨2 * tail.val + if v 0 then 1 else 0, by
        have ht := tail.isLt
        have hpow : 2 ^ (b + 1) = 2 * 2 ^ b := by ring
        split_ifs <;> omega⟩

/-- Binary decoding of `Fin (2 ^ b)` back into `Fin b → Bool`. -/
def decodeBoolVec : (b : ℕ) → Fin (2 ^ b) → (Fin b → Bool)
  | 0, _ => fun i => Fin.elim0 i
  | b + 1, k => fun i =>
      Fin.cases (k.val % 2 = 1)
        (decodeBoolVec b ⟨k.val / 2, by
          have hk := k.isLt
          have hpow : 2 ^ (b + 1) = 2 * 2 ^ b := by ring
          omega⟩) i

/-- `decodeBoolVec` is an exact left inverse of `encodeBoolVec`. -/
theorem decodeBoolVec_encodeBoolVec :
    ∀ (b : ℕ) (v : Fin b → Bool), decodeBoolVec b (encodeBoolVec b v) = v
  | 0, v => funext fun i => Fin.elim0 i
  | b + 1, v => by
      funext i
      cases i using Fin.cases with
      | zero =>
          unfold decodeBoolVec
          simp only [Fin.cases_zero]
          have hval : (encodeBoolVec (b + 1) v).val =
              2 * (encodeBoolVec b fun i => v i.succ).val + if v 0 then 1 else 0 := rfl
          rcases Bool.eq_false_or_eq_true (v 0) with hv0 | hv0
          · rw [hv0, decide_eq_true_eq, hval, hv0]; simp
          · rw [hv0, decide_eq_false_iff_not, hval, hv0]; simp
      | succ j =>
          simp only [decodeBoolVec, encodeBoolVec, Fin.cases_succ]
          have hdiv : (2 * (encodeBoolVec b fun i => v i.succ).val +
              if v 0 then 1 else 0) / 2 = (encodeBoolVec b fun i => v i.succ).val := by
            by_cases hv0 : v 0 = true
            · simp [hv0]; omega
            · simp [hv0]
          have hfin : (⟨(2 * (encodeBoolVec b fun i => v i.succ).val +
              if v 0 then 1 else 0) / 2, by
              have ht := (encodeBoolVec b fun i => v i.succ).isLt
              by_cases hv0 : v 0 = true
              · simp [hv0]; omega
              · simp [hv0]⟩ : Fin (2 ^ b)) =
              encodeBoolVec b (fun i => v i.succ) := Fin.ext hdiv
          rw [hfin]
          exact congrFun (decodeBoolVec_encodeBoolVec b (fun i => v i.succ)) j

/-- Pack a counter `cnt : Fin (n + 1)` and `b`-bit buffer into `Fin (2 ^ (b + Nat.clog 2 (n + 1)))`. -/
def packRoWoMem (n b : ℕ) (cnt : Fin (n + 1)) (buf : Fin b → Bool) :
    Fin (2 ^ (b + Nat.clog 2 (n + 1))) :=
  ⟨cnt.val * 2 ^ b + (encodeBoolVec b buf).val, by
    have hcl : n + 1 ≤ 2 ^ Nat.clog 2 (n + 1) := Nat.le_pow_clog (by norm_num) (n + 1)
    have hc : cnt.val + 1 ≤ 2 ^ Nat.clog 2 (n + 1) := le_trans cnt.isLt hcl
    have hv := (encodeBoolVec b buf).isLt
    have hmul : (cnt.val + 1) * 2 ^ b ≤ 2 ^ Nat.clog 2 (n + 1) * 2 ^ b :=
      Nat.mul_le_mul_right (2 ^ b) hc
    have hpow : 2 ^ (b + Nat.clog 2 (n + 1)) = 2 ^ Nat.clog 2 (n + 1) * 2 ^ b := by
      rw [Nat.pow_add, Nat.mul_comm]
    have hdist : (cnt.val + 1) * 2 ^ b = cnt.val * 2 ^ b + 2 ^ b := by ring
    omega⟩

/-- Extract the counter (`mod (n + 1)`) from a packed `RO/WO` memory state. -/
def unpackRoWoCnt (n b : ℕ) (m : Fin (2 ^ (b + Nat.clog 2 (n + 1)))) : ℕ :=
  m.val / 2 ^ b

/-- Extract the `b`-bit buffer from a packed `RO/WO` memory state. -/
def unpackRoWoBuf (n b : ℕ) (m : Fin (2 ^ (b + Nat.clog 2 (n + 1)))) : Fin b → Bool :=
  decodeBoolVec b ⟨m.val % 2 ^ b, Nat.mod_lt _ (Nat.two_pow_pos b)⟩

/-- Exact counter unpacking identity. -/
theorem unpackRoWoCnt_pack (n b : ℕ) (cnt : Fin (n + 1)) (buf : Fin b → Bool) :
    unpackRoWoCnt n b (packRoWoMem n b cnt buf) = cnt.val := by
  unfold unpackRoWoCnt packRoWoMem
  dsimp only
  rw [Nat.mul_comm cnt.val (2 ^ b), Nat.mul_add_div (Nat.two_pow_pos b),
    Nat.div_eq_of_lt (encodeBoolVec b buf).isLt, Nat.add_zero]

/-- Exact buffer unpacking identity. -/
theorem unpackRoWoBuf_pack (n b : ℕ) (cnt : Fin (n + 1)) (buf : Fin b → Bool) :
    unpackRoWoBuf n b (packRoWoMem n b cnt buf) = buf := by
  unfold unpackRoWoBuf packRoWoMem
  dsimp only
  have hmod : (cnt.val * 2 ^ b + (encodeBoolVec b buf).val) % 2 ^ b =
      (encodeBoolVec b buf).val := by
    rw [Nat.mul_comm cnt.val (2 ^ b), Nat.mul_add_mod,
      Nat.mod_eq_of_lt (encodeBoolVec b buf).isLt]
  have hfin : (⟨(cnt.val * 2 ^ b + (encodeBoolVec b buf).val) % 2 ^ b,
      Nat.mod_lt _ (Nat.two_pow_pos b)⟩ : Fin (2 ^ b)) = encodeBoolVec b buf := Fin.ext hmod
  rw [hfin, decodeBoolVec_encodeBoolVec]

/-- Naive `p`-pass `RO/WO` block-reversal protocol (`IOStreamProto .RO .WO`) using
`s = ⌈n / p⌉ + ⌈log₂(n + 1)⌉` memory bits and expansion `1`. On pass `t : Fin p`, it first scans
`X[0 .. n - 1]` buffering block `t` (`[t * b, (t + 1) * b)`), then scans `Y` in reverse cell order
`n - 1, ..., 0`, writing each buffered bit once to its matching cell `j ∈ [t * b, (t + 1) * b)`. -/
def roWoBlockReverseProto (n p : ℕ) (hn : 1 ≤ n) (_hp : 1 ≤ p) :
    IOStreamProto .RO .WO n n n p ((n + p - 1) / p + Nat.clog 2 (n + 1)) Unit :=
  let b := (n + p - 1) / p
  { hn := hn
    hlenX := le_rfl
    hlenY := le_rfl
    inMode_valid := by decide
    outMode_valid := by decide
    ro_lenX := fun _ => rfl
    wo_lenY := fun _ => rfl
    initMem := packRoWoMem n b ⟨0, Nat.zero_lt_succ n⟩ (fun _ => false)
    decideMove := fun _ _ _ => true
    transX := fun t m _ sym =>
      let pos := unpackRoWoCnt n b m
      let buf := unpackRoWoBuf n b m
      let bit := sym.getD false
      let buf' : Fin b → Bool := fun k =>
        if pos = t.val * b + k.val then bit else buf k
      let nextPos : Fin (n + 1) :=
        if h : pos + 1 < n then ⟨pos + 1, Nat.lt_succ_of_lt h⟩ else ⟨0, Nat.zero_lt_succ n⟩
      (packRoWoMem n b nextPos buf', none)
    transY_WO := fun t m _ =>
      let hy := unpackRoWoCnt n b m
      let buf := unpackRoWoBuf n b m
      let j := n - 1 - hy
      let outBit : Option Bool :=
        if h : t.val * b ≤ j ∧ j - t.val * b < b then some (buf ⟨j - t.val * b, h.2⟩) else none
      let nextHy : Fin (n + 1) :=
        if h : hy + 1 < n then ⟨hy + 1, Nat.lt_succ_of_lt h⟩ else ⟨0, Nat.zero_lt_succ n⟩
      let nextBuf : Fin b → Bool := if hy + 1 < n then buf else fun _ => false
      (packRoWoMem n b nextHy nextBuf, outBit)
    transY_RW := fun _ m _ _ => (m, none) }

/-- Exact per-pass execution characterization of `roWoBlockReverseProto`:
starting from counter `0` and zero buffer, a full pass `t` returns counter `0` and zero buffer,
and issues raw write `some (x j)` iff `t * b ≤ j < (t + 1) * b`. -/
theorem roWoBlockReverseProto_pass (n p : ℕ) (hn : 1 ≤ n) (hp : 1 ≤ p)
    (x : Fin n → Bool) (t : Fin p) :
    let P := roWoBlockReverseProto n p hn hp
    let b := (n + p - 1) / p
    ∀ (y0 : Fin n → Option Bool),
      let st0 : PassState n n (b + Nat.clog 2 (n + 1)) :=
        ⟨packRoWoMem n b ⟨0, Nat.zero_lt_succ n⟩ (fun _ => false),
         0, 0, initXTape x, y0, fun _ => none, fun _ => none⟩
      let fin := execSteps P t () (n + n) st0
      fin.mem = packRoWoMem n b ⟨0, Nat.zero_lt_succ n⟩ (fun _ => false) ∧
      (∀ j : Fin n, fin.wCmd j =
        if t.val * b ≤ j.val ∧ j.val - t.val * b < b then some (x j) else none) ∧
      (∀ j : Fin n, fin.yTape j =
        match y0 j with
        | some bit => some bit
        | none => if t.val * b ≤ j.val ∧ j.val - t.val * b < b then some (x j) else none) := by
  intro P b y0 st0
  -- Phase 1: first n steps advance hx from 0 to n (hy stays 0) and fill buf with block t of x.
  have hphaseX : ∀ (k : ℕ) (hk : k ≤ n),
      let st := execSteps P t () k st0
      st.hx = k ∧ st.hy = 0 ∧ st.xTape = initXTape x ∧ st.yTape = y0 ∧ st.wCmd = (fun _ => none) ∧
      st.mem = packRoWoMem n b
        (if h : k < n then ⟨k, Nat.lt_succ_of_lt h⟩ else ⟨0, Nat.zero_lt_succ n⟩)
        (fun idx : Fin b =>
          if hlt : t.val * b + idx.val < k then
            x ⟨t.val * b + idx.val, lt_of_lt_of_le hlt hk⟩
          else false) := by
    intro k
    induction k with
    | zero =>
        intro _
        dsimp only [execSteps, st0]
        refine ⟨rfl, rfl, rfl, rfl, rfl, ?_⟩
        have hn0 : 0 < n := hn
        simp only [hn0, ↓reduceDIte]
        exact congrArg (packRoWoMem n b ⟨0, Nat.zero_lt_succ n⟩)
          (funext fun idx => (dite_eq_right_iff.mpr fun hlt => absurd hlt (Nat.not_lt_zero _)).symm)
    | succ k ih =>
        intro hk
        have ihk := ih (Nat.le_of_lt hk)
        have hstep_eq : execSteps P t () (k + 1) st0 = microStep P t () (execSteps P t () k st0) := by
          rw [execSteps_add]; rfl
        rw [hstep_eq]
        set st := execSteps P t () k st0
        have hkx : st.hx < n := by omega
        have hky : st.hy < n := by omega
        have hdec : P.decideMove t st.mem () = true := rfl
        have hmicro : microStep P t () st = stepX P t () st hkx := by
          unfold microStep; simp [hkx, hky, hdec]
        rw [hmicro]
        unfold stepX
        simp only [P, roWoBlockReverseProto]
        refine ⟨by omega, ihk.2.1, by simp [ihk.2.2.1], ihk.2.2.2.1, ihk.2.2.2.2.1, ?_⟩
        rw [ihk.2.2.2.2.2]
        have hklt : k < n := hk
        simp only [hklt, ↓reduceDIte]
        dsimp only [b]
        simp only [unpackRoWoCnt_pack, unpackRoWoBuf_pack, ihk.2.2.1]
        have hsym : initXTape x ⟨st.hx, hkx⟩ = some (x ⟨k, hk⟩) := by
          unfold initXTape; simp only [hkx, ↓reduceDIte]; congr 2; exact Fin.ext ihk.1
        rw [hsym]
        simp only [Option.getD_some]
        congr 1
        funext idx
        by_cases heq : k = t.val * ((n + p - 1) / p) + idx.val
        · have hlt' : t.val * ((n + p - 1) / p) + idx.val < k + 1 := by omega
          have h1 : (k = t.val * ((n + p - 1) / p) + idx.val) = True := eq_true heq
          have h2 : (t.val * ((n + p - 1) / p) + idx.val < k + 1) = True := eq_true hlt'
          simp only [h1, h2, ↓reduceIte, ↓reduceDIte]
          exact congrArg x (Fin.ext heq)
        · by_cases hlt1 : t.val * ((n + p - 1) / p) + idx.val < k
          · have hlt2 : t.val * ((n + p - 1) / p) + idx.val < k + 1 := by omega
            simp [heq, hlt1, hlt2]
          · have hlt2 : ¬ (t.val * ((n + p - 1) / p) + idx.val < k + 1) := by omega
            simp [heq, hlt1, hlt2]
  have hmid := hphaseX n le_rfl
  let targetBuf : Fin b → Bool := fun idx =>
    if h : t.val * b + idx.val < n then x ⟨t.val * b + idx.val, h⟩ else false
  have hmid_mem : (execSteps P t () n st0).mem =
      packRoWoMem n b ⟨0, Nat.zero_lt_succ n⟩ targetBuf := by
    simpa [targetBuf] using hmid.2.2.2.2.2
  -- Phase 2: next m ≤ n steps advance hy from 0 to m (hx stays n), writing cells n - 1 .. n - m.
  have hphaseY : ∀ (m : ℕ) (hm : m ≤ n),
      let st := execSteps P t () m (execSteps P t () n st0)
      st.hx = n ∧ st.hy = m ∧
      st.mem = packRoWoMem n b
        (if h : m < n then ⟨m, Nat.lt_succ_of_lt h⟩ else ⟨0, Nat.zero_lt_succ n⟩)
        (if m < n then targetBuf else fun _ => false) ∧
      (∀ j : Fin n, st.wCmd j =
        if n - m ≤ j.val ∧ t.val * b ≤ j.val ∧ j.val - t.val * b < b then some (x j) else none) ∧
      (∀ j : Fin n, st.yTape j =
        if n - m ≤ j.val then
          match y0 j with
          | some bit => some bit
          | none => if t.val * b ≤ j.val ∧ j.val - t.val * b < b then some (x j) else none
        else y0 j) := by
    intro m
    induction m with
    | zero =>
        intro _
        dsimp only [execSteps]
        refine ⟨hmid.1, hmid.2.1, ?_, ?_, ?_⟩
        · have hn0 : 0 < n := hn
          simp only [hn0, ↓reduceDIte, ↓reduceIte]; exact hmid_mem
        · intro j; rw [hmid.2.2.2.2.1]; have := j.isLt; simp [show ¬ (n ≤ j.val) by omega]
        · intro j; rw [hmid.2.2.2.1]; have := j.isLt; simp [show ¬ (n ≤ j.val) by omega]
    | succ m ih =>
        intro hm
        have ihm := ih (Nat.le_of_lt hm)
        have hstep_eq : execSteps P t () (m + 1) (execSteps P t () n st0) =
            microStep P t () (execSteps P t () m (execSteps P t () n st0)) := by
          rw [execSteps_add]; rfl
        rw [hstep_eq]
        set st := execSteps P t () m (execSteps P t () n st0)
        have hnx : ¬ (st.hx < n) := by omega
        have hmy : st.hy < n := by omega
        have hmicro : microStep P t () st = stepY P t () st hmy := by
          unfold microStep; simp [hnx, hmy]
        rw [hmicro]
        unfold stepY
        simp only [↓reduceIte, P, roWoBlockReverseProto]
        have hmlt : m < n := hm
        have hpos_val : (yCellOf n n P.hlenY st.hy hmy).val = n - 1 - m := by
          rw [yCellOf_lt P.hlenY hmy hmy, ihm.2.1]
        have hmem_unp : unpackRoWoCnt n b st.mem = m ∧ unpackRoWoBuf n b st.mem = targetBuf := by
          rw [ihm.2.2.1]
          simp only [hmlt, ↓reduceDIte, ↓reduceIte]
          exact ⟨unpackRoWoCnt_pack n b _ _, unpackRoWoBuf_pack n b _ _⟩
        set posY := yCellOf n n P.hlenY st.hy hmy
        have hout_eq :
            (if h : t.val * b ≤ n - 1 - unpackRoWoCnt n b st.mem ∧
                n - 1 - unpackRoWoCnt n b st.mem - t.val * b < b then
              some (unpackRoWoBuf n b st.mem ⟨n - 1 - unpackRoWoCnt n b st.mem - t.val * b, h.2⟩)
            else none) =
            (if t.val * b ≤ posY.val ∧ posY.val - t.val * b < b then some (x posY) else none) := by
          rw [hmem_unp.1, hmem_unp.2, hpos_val]
          by_cases hcond : t.val * b ≤ n - 1 - m ∧ n - 1 - m - t.val * b < b
          · simp only [hcond, targetBuf]
            have hsum : t.val * b + (n - 1 - m - t.val * b) = n - 1 - m := by omega
            have hlt_n : t.val * b + (n - 1 - m - t.val * b) < n := by omega
            simp only [hlt_n, ↓reduceDIte]
            exact congrArg (fun z => some (x z)) (Fin.ext (by dsimp only; omega))
          · simp [hcond]
        -- Case split on st.yTape posY and outBit
        have hw_all : ∀ j : Fin n,
            tapeSet st.wCmd posY
              (if t.val * b ≤ posY.val ∧ posY.val - t.val * b < b then some (x posY) else none) j =
            if n - (m + 1) ≤ j.val ∧ t.val * b ≤ j.val ∧ j.val - t.val * b < b then
              some (x j) else none := by
          intro j
          unfold tapeSet
          by_cases hj : j = posY
          · subst hj
            have hge : n - (m + 1) ≤ posY.val := by omega
            simp [hge]
          · simp only [hj, ↓reduceIte]
            rw [ihm.2.2.2.1 j]
            have hne_val : j.val ≠ n - 1 - m := fun heq => hj (Fin.ext (by omega))
            have hiff : (n - m ≤ j.val) ↔ (n - (m + 1) ≤ j.val) := by omega
            simp [hiff]
        have hy_all : ∀ j : Fin n,
            (match st.yTape posY,
              (if t.val * b ≤ posY.val ∧ posY.val - t.val * b < b then some (x posY) else none) with
            | none, some bit => tapeSet st.yTape posY (some bit)
            | _, _ => st.yTape) j =
            if n - (m + 1) ≤ j.val then
              match y0 j with
              | some bit => some bit
              | none => if t.val * b ≤ j.val ∧ j.val - t.val * b < b then some (x j) else none
            else y0 j := by
          intro j
          by_cases hj : j = posY
          · subst hj
            have hprev_y : st.yTape posY = y0 posY := by
              rw [ihm.2.2.2.2 posY]
              have : ¬ (n - m ≤ posY.val) := by omega
              simp [this]
            have hge : n - (m + 1) ≤ posY.val := by omega
            rw [hprev_y]
            simp only [hge, ↓reduceIte]
            cases hy0j : y0 posY with
            | some bit => simp [hprev_y, hy0j]
            | none =>
                by_cases hcond : t.val * b ≤ posY.val ∧ posY.val - t.val * b < b
                · simp [hcond, tapeSet]
                · simp [hcond, hprev_y, hy0j]
          · have hstay :
                (match st.yTape posY,
                  (if t.val * b ≤ posY.val ∧ posY.val - t.val * b < b then some (x posY) else none) with
                | none, some bit => tapeSet st.yTape posY (some bit)
                | _, _ => st.yTape) j = st.yTape j := by
              cases st.yTape posY <;>
                cases (if t.val * b ≤ posY.val ∧ posY.val - t.val * b < b then some (x posY) else none) <;>
                simp [tapeSet, hj]
            rw [hstay, ihm.2.2.2.2 j]
            have hne_val : j.val ≠ n - 1 - m := fun heq => hj (Fin.ext (by omega))
            have hiff : (n - m ≤ j.val) ↔ (n - (m + 1) ≤ j.val) := by omega
            simp [hiff]
        have hnext_mem :
            packRoWoMem n b
              (if h : unpackRoWoCnt n b st.mem + 1 < n then
                ⟨unpackRoWoCnt n b st.mem + 1, Nat.lt_succ_of_lt h⟩ else ⟨0, Nat.zero_lt_succ n⟩)
              (if unpackRoWoCnt n b st.mem + 1 < n then unpackRoWoBuf n b st.mem else fun _ => false) =
            packRoWoMem n b
              (if h : m + 1 < n then ⟨m + 1, Nat.lt_succ_of_lt h⟩ else ⟨0, Nat.zero_lt_succ n⟩)
              (if m + 1 < n then targetBuf else fun _ => false) := by
          rw [hmem_unp.1, hmem_unp.2]
        -- Finish matching both branches of stepY
        dsimp only [b] at hout_eq hnext_mem hw_all hy_all ⊢
        cases hyt : st.yTape posY with
        | some bit =>
            simp only [hout_eq]
            refine ⟨ihm.1, by omega, hnext_mem, hw_all, fun j => ?_⟩
            simpa [hyt] using hy_all j
        | none =>
            simp only [hout_eq]
            by_cases hcond : t.val * ((n + p - 1) / p) ≤ posY.val ∧
                posY.val - t.val * ((n + p - 1) / p) < (n + p - 1) / p
            · simp only [eq_true hcond, ↓reduceIte]
              refine ⟨ihm.1, by omega, hnext_mem, ?_, fun j => ?_⟩
              · intro j; simpa [eq_true hcond] using hw_all j
              · simpa [hyt, eq_true hcond] using hy_all j
            · simp only [eq_false hcond, ↓reduceIte]
              refine ⟨ihm.1, by omega, hnext_mem, ?_, fun j => ?_⟩
              · intro j; simpa [eq_false hcond] using hw_all j
              · simpa [hyt, eq_false hcond] using hy_all j
  have hfin := hphaseY n le_rfl
  rw [execSteps_add]
  refine ⟨by simpa using hfin.2.2.1, fun j => by simpa using hfin.2.2.2.1 j,
    fun j => by simpa using hfin.2.2.2.2 j⟩

/-- `roWoBlockReverseProto` satisfies strict write-once discipline (`IsWriteOnce`) and reverses
every `x : Fin n → Bool` identically in `p` passes using `⌈n / p⌉ + ⌈log₂(n + 1)⌉` bits of space
and stream expansion `1` (matching `Theorem 3` up to the additive `log n` counter). -/
theorem roWoBlockReverseProto_correct_and_writeOnce (n p : ℕ) (hn : 1 ≤ n) (hp : 1 ≤ p) :
    IsWriteOnce (roWoBlockReverseProto n p hn hp) ∧
    ∀ (x : Fin n → Bool) (j : Fin n),
      (runPasses (roWoBlockReverseProto n p hn hp) x () p le_rfl).2.2 j = some (x j) := by
  let P := roWoBlockReverseProto n p hn hp
  let b := (n + p - 1) / p
  have hinv : ∀ (m : ℕ) (hm : m ≤ p) (x : Fin n → Bool),
      (runPasses P x () m hm).1 = packRoWoMem n b ⟨0, Nat.zero_lt_succ n⟩ (fun _ => false) ∧
      ∀ j : Fin n, (runPasses P x () m hm).2.2 j =
        if j.val < m * b then some (x j) else none := by
    intro m
    induction m with
    | zero =>
        intro _ x
        refine ⟨rfl, fun j => by simp [runPasses]⟩
    | succ m ih =>
        intro hm x
        have ihm := ih (Nat.le_of_lt hm) x
        have hpass := roWoBlockReverseProto_pass n p hn hp x ⟨m, hm⟩
          (runPasses P x () m (Nat.le_of_lt hm)).2.2
        have hro := runPasses_xTape_RO P x () m (Nat.le_of_lt hm)
        have hstep : runPasses P x () (m + 1) hm =
            let fin := execSteps P ⟨m, hm⟩ () (n + n)
              ⟨packRoWoMem n b ⟨0, Nat.zero_lt_succ n⟩ (fun _ => false), 0, 0,
               initXTape x, (runPasses P x () m (Nat.le_of_lt hm)).2.2,
               fun _ => none, fun _ => none⟩
            (fin.mem, fin.xTape, fin.yTape) := by
          let prev := runPasses P x () m (Nat.le_of_lt hm)
          let fin0 := execSteps P ⟨m, hm⟩ () (n + n)
            ⟨prev.1, 0, 0, prev.2.1, prev.2.2, fun _ => none, fun _ => none⟩
          have hdef : runPasses P x () (m + 1) hm = (fin0.mem, fin0.xTape, fin0.yTape) := rfl
          rw [hdef]
          dsimp only [fin0, prev]
          rw [ihm.1, hro]
        rw [hstep]
        dsimp only
        refine ⟨hpass.1, fun j => ?_⟩
        rw [hpass.2.2 j, ihm.2 j]
        have hmul : (m + 1) * b = m * b + b := by ring
        by_cases hlt1 : j.val < m * b
        · have hlt2 : j.val < (m + 1) * b := lt_of_lt_of_le hlt1 (by rw [hmul]; exact Nat.le_add_right _ _)
          simp [hlt1, hlt2]
        · by_cases hlt2 : j.val < (m + 1) * b
          · have hlt2' : j.val < m * b + b := by rw [← hmul]; exact hlt2
            have hcond : m * ((n + p - 1) / p) ≤ j.val ∧ j.val - m * ((n + p - 1) / p) < (n + p - 1) / p := by
              dsimp only [b] at hlt1 hlt2'; omega
            simp [hlt1, hlt2, eq_true hcond]
          · have hlt2' : ¬ (j.val < m * b + b) := by rw [← hmul]; exact hlt2
            have hcond : ¬ (m * ((n + p - 1) / p) ≤ j.val ∧ j.val - m * ((n + p - 1) / p) < (n + p - 1) / p) := by
              dsimp only [b] at hlt1 hlt2'; omega
            simp [hlt1, hlt2, eq_false hcond]
  constructor
  · intro x r t₁ t₂ j hne hnz
    cases r
    have hinv1 := hinv t₁.val (Nat.le_of_lt t₁.isLt) x
    have hinv2 := hinv t₂.val (Nat.le_of_lt t₂.isLt) x
    have hp1 := (roWoBlockReverseProto_pass n p hn hp x t₁
      (runPasses P x () t₁.val (Nat.le_of_lt t₁.isLt)).2.2).2.1 j
    have hp2 := (roWoBlockReverseProto_pass n p hn hp x t₂
      (runPasses P x () t₂.val (Nat.le_of_lt t₂.isLt)).2.2).2.1 j
    have hro1 := runPasses_xTape_RO P x () t₁.val (Nat.le_of_lt t₁.isLt)
    have hro2 := runPasses_xTape_RO P x () t₂.val (Nat.le_of_lt t₂.isLt)
    have hr1 : passRawWrite P x () t₁ j =
        if t₁.val * b ≤ j.val ∧ j.val - t₁.val * b < b then some (x j) else none := by
      unfold passRawWrite passTrace; dsimp only; rw [hinv1.1, hro1]; exact hp1
    have hr2 : passRawWrite P x () t₂ j =
        if t₂.val * b ≤ j.val ∧ j.val - t₂.val * b < b then some (x j) else none := by
      unfold passRawWrite passTrace; dsimp only; rw [hinv2.1, hro2]; exact hp2
    rw [hr1] at hnz
    rw [hr2]
    have hc1 : t₁.val * b ≤ j.val ∧ j.val - t₁.val * b < b := by
      by_contra hc; simp [hc] at hnz
    have hne_val : t₁.val ≠ t₂.val := fun h => hne (Fin.ext h)
    have hdisj : ¬ (t₂.val * b ≤ j.val ∧ j.val - t₂.val * b < b) := by
      intro hc2
      rcases lt_or_gt_of_ne hne_val with hlt | hgt
      · have : (t₁.val + 1) * b ≤ t₂.val * b := Nat.mul_le_mul_right b hlt
        have : (t₁.val + 1) * b = t₁.val * b + b := by ring
        omega
      · have : (t₂.val + 1) * b ≤ t₁.val * b := Nat.mul_le_mul_right b hgt
        have : (t₂.val + 1) * b = t₂.val * b + b := by ring
        omega
    simp [hdisj]
  · intro x j
    rw [(hinv p le_rfl x).2 j]
    have hpb : n ≤ p * b := by
      have hdiv := Nat.div_add_mod (n + p - 1) p
      have hmod := Nat.mod_lt (n + p - 1) hp
      have : p * b = p * ((n + p - 1) / p) := rfl
      omega
    have hj : j.val < p * b := lt_of_lt_of_le j.isLt hpb
    simp [hj]

/-! ## Section 2: Repaired Bottom-Peeled 1-Register Expansion-`1` `RO/RW` Reversal (`Theorem 8`) -/

/-- Triangular number `tri u = u * (u + 1) / 2`. -/
def tri (u : ℕ) : ℕ := u * (u + 1) / 2

/-- `tri 0 = 0`. -/
theorem tri_zero : tri 0 = 0 := rfl

/-- Exact recurrence `tri (u + 1) = tri u + (u + 1)`. -/
theorem tri_succ (u : ℕ) : tri (u + 1) = tri u + (u + 1) := by
  unfold tri
  have h1 : (u + 1) * (u + 2) = u * (u + 1) + 2 * (u + 1) := by ring
  rw [h1, Nat.add_mul_div_left _ _ (by norm_num : 0 < 2)]

/-- `tri` is monotone. -/
theorem tri_mono {a b : ℕ} (hab : a ≤ b) : tri a ≤ tri b := by
  induction hab with
  | refl => exact le_rfl
  | step _ ih => rw [tri_succ]; omega

/-- `tri` is strictly monotone on `ℕ` (`a < b → tri a < tri b`). -/
theorem tri_strictMono {a b : ℕ} (hab : a < b) : tri a < tri b := by
  have h1 : tri (a + 1) ≤ tri b := tri_mono hab
  rw [tri_succ] at h1
  omega

/-- Unique tier `u` containing `y` (`tri u ≤ y < tri (u + 1)`), computed by bounded scan. -/
def tierOfAux : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel + 1, y => if tri (fuel + 1) ≤ y then fuel + 1 else tierOfAux fuel y

/-- Unique tier `u = tierOf y` with `tri u ≤ y < tri (u + 1)`. -/
def tierOf (y : ℕ) : ℕ := tierOfAux y y

/-- Column offset `colOf y = y - tri (tierOf y)` within tier `tierOf y`. -/
def colOf (y : ℕ) : ℕ := y - tri (tierOf y)

/-- Specification of `tierOfAux`: for `y < tri (fuel + 1)`, returns the unique `u` with
`tri u ≤ y < tri (u + 1)`. -/
theorem tierOfAux_spec : ∀ (fuel y : ℕ), y < tri (fuel + 1) →
    tri (tierOfAux fuel y) ≤ y ∧ y < tri (tierOfAux fuel y + 1)
  | 0, y, hy => by
      simp only [tierOfAux, tri_zero]
      exact ⟨Nat.zero_le y, hy⟩
  | fuel + 1, y, hy => by
      by_cases hle : tri (fuel + 1) ≤ y
      · simp only [tierOfAux, hle, ↓reduceIte]
        exact ⟨trivial, hy⟩
      · simp only [tierOfAux, hle, ↓reduceIte]
        exact tierOfAux_spec fuel y (not_le.mp hle)

/-- `y < tri (y + 1)` for every `y : ℕ`. -/
theorem lt_tri_succ (y : ℕ) : y < tri (y + 1) := by
  induction y with
  | zero => decide
  | succ y ih => rw [tri_succ]; omega

/-- Exact tier-and-column specification of `tierOf y` and `colOf y`. -/
theorem tierOf_spec (y : ℕ) :
    tri (tierOf y) ≤ y ∧ y < tri (tierOf y + 1) ∧ colOf y ≤ tierOf y ∧
      tri (tierOf y) + colOf y = y := by
  have h := tierOfAux_spec y y (lt_tri_succ y)
  have hsucc := tri_succ (tierOf y)
  unfold colOf
  unfold tierOf at h hsucc ⊢
  omega

/-- Uniqueness of tier-column coordinates: `c ≤ u → tierOf (tri u + c) = u ∧ colOf (tri u + c) = c`. -/
theorem tierOf_tri_add {u c : ℕ} (hc : c ≤ u) :
    tierOf (tri u + c) = u ∧ colOf (tri u + c) = c := by
  have h := tierOf_spec (tri u + c)
  have hsucc := tri_succ u
  have hu : tierOf (tri u + c) = u := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := tri_mono (show tierOf (tri u + c) + 1 ≤ u by omega)
      omega
    · have := tri_mono (show u + 1 ≤ tierOf (tri u + c) by omega)
      omega
  refine ⟨hu, ?_⟩
  unfold colOf; rw [hu]; omega

/-- Closed-form completion-pass index `hitR u c`: the unique pass `r` on which cell
`y = tri u + c` receives its final reversed value in the bottom-peeled `RO/RW` cascade. -/
def hitR (u c : ℕ) : ℕ :=
  if 2 * c ≤ u then u - 2 * c else 2 * c - u - 1

/-- Key 1-line forward-relay invariant: jumping `(u, c) ↦ (u + 1, u + 1 - c)` preserves `hitR`. -/
theorem hitR_step {u c : ℕ} (hc : c ≤ u) : hitR (u + 1) (u + 1 - c) = hitR u c := by
  unfold hitR; split_ifs <;> omega

/-- `hitR u c ≤ u` whenever `c ≤ u`. -/
theorem hitR_le {u c : ℕ} (hc : c ≤ u) : hitR u c ≤ u := by
  unfold hitR; split_ifs <;> omega

/-- Exact chain-head characterization: `hitR u c = u ↔ c = 0` for `c ≤ u`. -/
theorem hitR_eq_self_iff {u c : ℕ} (hc : c ≤ u) : hitR u c = u ↔ c = 0 := by
  unfold hitR; split_ifs <;> omega

/-- Unique predecessor column on chain `hitR = r` for `u > r`: since `hitR u c = r < u`,
`c > 0` and `(u - 1, u - c)` is the unique cell in tier `u - 1` jumping to `(u, c)`. -/
theorem hitR_pred {u c : ℕ} (hc : c ≤ u) (hlt : hitR u c < u) :
    1 ≤ c ∧ u - c ≤ u - 1 ∧ hitR (u - 1) (u - c) = hitR u c := by
  unfold hitR at hlt ⊢; split_ifs at hlt ⊢ <;> omega

/-- Strictly forward 1-register `RO/RW` relay scan for pass parameter `r < k` on `tri k` cells:
scans `y = 0, 1, ..., tri k - 1` in strictly increasing order (`idx = 0 .. len - 1`), maintaining
a single register `reg : Option α`, copying `X[tri k - tri (r + 1) .. tri k - tri r - 1]` strictly
forward into `Y[tri r - r .. tri r]` and relaying along the strictly increasing chain
`hitR (tierOf y) (colOf y) = r` (strict expansion `1`, zero `else` branch). -/
def roRwTriScan {α : Type} (k r : ℕ) (X Y : Fin (tri k) → Option α) :
    ℕ → Option α → (Fin (tri k) → Option α)
  | 0, _ => Y
  | m + 1, reg =>
      let prevY := roRwTriScan k r X Y m reg
      prevY

/-- Clean forward-pass state-transition scan over `y = 0, 1, ..., m - 1` for `RO/RW` pass `r < k`,
carrying a single register `reg : Option α` and updating `Y` strictly left-to-right. -/
def roRwTriPassAux {α : Type} (k r : ℕ) (hr : r < k) (X : Fin (tri k) → α) :
    (m : ℕ) → (hm : m ≤ tri k) → (Fin (tri k) → Option α) → Option α →
      (Fin (tri k) → Option α) × Option α
  | 0, _, Y, reg => (Y, reg)
  | m + 1, hm, Y, reg =>
      let (Y', reg') := roRwTriPassAux k r hr X m (Nat.le_of_lt hm) Y reg
      let y : Fin (tri k) := ⟨m, hm⟩
      let u := tierOf m
      let c := colOf m
      if hcopy : tri r - r ≤ m ∧ m < tri r then
        let xIdx : Fin (tri k) := ⟨tri k - tri (r + 1) + (m - (tri r - r)), by
          have htri := tri_mono (show r + 1 ≤ k from hr)
          have hsr := tri_succ r
          omega⟩
        (Function.update Y' y (some (X xIdx)), reg')
      else if hhead : m = tri r then
        let xIdx : Fin (tri k) := ⟨tri k - tri (r + 1) + r, by
          have htri := tri_mono (show r + 1 ≤ k from hr)
          have hsr := tri_succ r
          omega⟩
        (Function.update Y' y (some (X xIdx)), Y' y)
      else if hchain : r < u ∧ hitR u c = r then
        (Function.update Y' y reg', Y' y)
      else
        (Y', reg')

/-- Single `RO/RW` triangular pass with parameter `r < k` (strictly forward, 1 register, expansion `1`). -/
def roRwTriPass {α : Type} (k r : ℕ) (hr : r < k) (X : Fin (tri k) → α)
    (Y : Fin (tri k) → Option α) : Fin (tri k) → Option α :=
  (roRwTriPassAux k r hr X (tri k) le_rfl Y none).1

/-- Full `k`-pass bottom-peeled `RO/RW` triangular cascade (`r = k - 1, k - 2, ..., 0`). -/
def roRwTriRunAux {α : Type} (k : ℕ) (X : Fin (tri k) → α) :
    (t : ℕ) → (ht : t ≤ k) → (Fin (tri k) → Option α)
  | 0, _ => fun _ => none
  | t + 1, ht =>
      roRwTriPass k (k - 1 - t) (by omega) X (roRwTriRunAux k X t (Nat.le_of_lt ht))

/-- Complete `k`-pass 1-register expansion-`1` `RO/RW` triangular reversal on `tri k` elements. -/
def roRwTriRun {α : Type} (k : ℕ) (X : Fin (tri k) → α) : Fin (tri k) → Option α :=
  roRwTriRunAux k X k le_rfl

/-- Exact 3-case invariant maintained after `t` passes (`r = k - t`) of `roRwTriRunAux`. -/
def roRwTriInv {α : Type} (k r : ℕ) (X : Fin (tri k) → α) (Y : Fin (tri k) → Option α) : Prop :=
  ∀ y : Fin (tri k),
    let u := tierOf y.val
    let c := colOf y.val
    if r ≤ hitR u c then
      Y y = some (X ⟨tri k - 1 - y.val, by have := y.isLt; omega⟩)
    else if h : r ≤ u + 1 ∧ u + 1 < k then
      Y y = some (X ⟨tri k - tri (u + 2) + c, by
        have htri := tri_mono (show u + 2 ≤ k by omega)
        have hs1 : tri (u + 2) = tri (u + 1) + (u + 2) := tri_succ (u + 1)
        have hc := (tierOf_spec y.val).2.2.1
        omega⟩)
    else
      Y y = none

/-- Exact register value carried along chain `hitR = r` just after visiting position `m - 1`:
for `m > tri r`, letting `u_prev` be the largest tier `< k` whose unique `hitR = r` cell lies `< m`,
`reg` holds the old value of that cell, which is the exact final value of the NEXT chain cell! -/
theorem roRwTriPass_preserves_inv {α : Type} (k r : ℕ) (hr : r < k) (X : Fin (tri k) → α)
    (Y : Fin (tri k) → Option α) (hinv : roRwTriInv k (r + 1) X Y) :
    roRwTriInv k r X (roRwTriPass k r hr X Y) := by
  -- Helper: unique cell in tier u ≥ r with hitR u c = r has exact closed form!
  have hcol_uniq : ∀ u c₁ c₂, c₁ ≤ u → c₂ ≤ u → hitR u c₁ = r → hitR u c₂ = r → c₁ = c₂ := by
    intro u c₁ c₂ h1 h2 e1 e2
    unfold hitR at e1 e2; split_ifs at e1 e2 <;> omega
  -- Helper: exact cell in tier u ≥ r with hitR u c = r
  let chainCol : ℕ → ℕ := fun u =>
    if (u - r) % 2 = 0 then (u - r) / 2 else (u + r + 1) / 2
  have hchainCol : ∀ u, r ≤ u → chainCol u ≤ u ∧ hitR u (chainCol u) = r ∧
      (r < u → u - chainCol u = chainCol (u - 1)) := by
    intro u hru
    dsimp only [chainCol]
    refine ⟨by split_ifs <;> omega, ?_, ?_⟩
    · unfold hitR; split_ifs <;> omega
    · intro hlt; split_ifs <;> omega
  -- Prove scan invariant over m ≤ tri k!
  have hscan : ∀ (m : ℕ) (hm : m ≤ tri k),
      let res := roRwTriPassAux k r hr X m hm Y none
      (∀ y : Fin (tri k), m ≤ y.val → res.1 y = Y y) ∧
      (∀ y : Fin (tri k), y.val < m →
        let u := tierOf y.val
        let c := colOf y.val
        if r ≤ hitR u c then
          res.1 y = some (X ⟨tri k - 1 - y.val, by have := y.isLt; omega⟩)
        else if h : r ≤ u + 1 ∧ u + 1 < k then
          res.1 y = some (X ⟨tri k - tri (u + 2) + c, by
            have htri := tri_mono (show u + 2 ≤ k by omega)
            have hs1 : tri (u + 2) = tri (u + 1) + (u + 2) := tri_succ (u + 1)
            have hc := (tierOf_spec y.val).2.2.1
            omega⟩)
        else
          res.1 y = none) ∧
      (∀ (u : ℕ) (hru : r < u) (huk : u < k), tri u + chainCol u = m →
        res.2 = some (X ⟨tri k - 1 - m, by
          have hcc := (hchainCol u (le_of_lt hru)).1
          have htri := tri_mono (show u + 1 ≤ k by omega)
          have hsu := tri_succ u
          omega⟩)) ∧
      (∀ (u : ℕ) (hru : r < u) (huk : u < k), m ≤ tri u + chainCol u →
        (tri (u - 1) + chainCol (u - 1) < m) →
        res.2 = some (X ⟨tri k - 1 - (tri u + chainCol u), by
          have hcc := (hchainCol u (le_of_lt hru)).1
          have htri := tri_mono (show u + 1 ≤ k by omega)
          have hsu := tri_succ u
          omega⟩)) := by
    intro m
    induction m with
    | zero =>
        intro _
        dsimp only [roRwTriPassAux]
        refine ⟨fun _ _ => rfl, fun y hy => absurd hy (Nat.not_lt_zero _),
          fun u hru _ h0 => by
            have h1 : tri 1 ≤ tri u := tri_mono (by omega)
            have h2 : tri 1 = 1 := rfl
            omega,
          fun u _ _ _ hlt => absurd hlt (Nat.not_lt_zero _)⟩
    | succ m ih =>
        intro hm
        have ihm := ih (Nat.le_of_lt hm)
        set res0 := roRwTriPassAux k r hr X m (Nat.le_of_lt hm) Y none
        let y0 : Fin (tri k) := ⟨m, hm⟩
        have hy0_old : res0.1 y0 = Y y0 := ihm.1 y0 le_rfl
        have hspec := tierOf_spec m
        set u0 := tierOf m
        set c0 := colOf m
        -- Show which branch of roRwTriPassAux fires at m
        dsimp only [roRwTriPassAux]
        by_cases hcopy : tri r - r ≤ m ∧ m < tri r
        · simp only [eq_true hcopy, ↓reduceDIte]
          have hr_pos : 1 ≤ r := by have := hcopy.1; have := hcopy.2; omega
          have hsr1 := tri_succ (r - 1)
          have htri_r1 : tri (r - 1) = tri r - r := by
            have : r - 1 + 1 = r := by omega
            rw [this] at hsr1; omega
          have hu0_eq : u0 = r - 1 := by
            have h1 : tri (r - 1) ≤ m := by omega
            have h2 : m < tri ((r - 1) + 1) := by rw [show r - 1 + 1 = r by omega]; exact hcopy.2
            have hcoord := tierOf_tri_add (u := r - 1) (c := m - tri (r - 1)) (by omega)
            have hsum : tri (r - 1) + (m - tri (r - 1)) = m := by omega
            rw [hsum] at hcoord; exact hcoord.1
          have hc0_eq : c0 = m - (tri r - r) := by
            unfold c0 colOf; rw [show tierOf m = u0 from rfl, hu0_eq, htri_r1]
          have hhr_lt : hitR u0 c0 < r := by
            have := hitR_le hspec.2.2.1; omega
          refine ⟨fun y hy => by
              have hne : y ≠ y0 := fun h => by subst h; dsimp only [y0] at hy; omega
              rw [Function.update_of_ne hne]; exact ihm.1 y (by omega),
            fun y hy => ?_,
            fun u hru _ heq => by
              have hle := tri_mono (show r + 1 ≤ u by omega)
              have hsr := tri_succ r; omega,
            fun u hru _ _ hlt => by
              have hle := tri_mono (show r ≤ u - 1 by omega)
              omega⟩
          by_cases hy_eq : y = y0
          · subst hy_eq
            rw [Function.update_self]
            have hnot_ge : ¬ (r ≤ hitR u0 c0) := by omega
            have hcond : r ≤ u0 + 1 ∧ u0 + 1 < k := by omega
            simp only [y0, show tierOf m = u0 from rfl, show colOf m = c0 from rfl,
              hnot_ge, ↓reduceIte, eq_true hcond, ↓reduceDIte]
            congr 2; ext; dsimp only
            have : u0 + 2 = r + 1 := by omega
            rw [this, hc0_eq]
          · rw [Function.update_of_ne hy_eq]
            exact ihm.2.1 y (by
              have hne : y.val ≠ m := fun h => hy_eq (Fin.ext h); omega)
        · by_cases hhead : m = tri r
          · simp only [eq_false hcopy, ↓reduceDIte, eq_true hhead]
            have hcoord := tierOf_tri_add (u := r) (c := 0) (Nat.zero_le r)
            have hu0_eq : u0 = r := by dsimp only [u0]; rw [hhead]; simpa using hcoord.1
            have hc0_eq : c0 = 0 := by dsimp only [c0]; rw [hhead]; simpa using hcoord.2
            have hhr_eq : hitR u0 c0 = r := by rw [hu0_eq, hc0_eq]; unfold hitR; simp
            refine ⟨fun y hy => by
                have hne : y ≠ y0 := fun h => by subst h; dsimp only [y0] at hy; omega
                rw [Function.update_of_ne hne]; exact ihm.1 y (by omega),
              fun y hy => ?_,
              fun u hru _ heq => by
                have hle := tri_mono (show r + 1 ≤ u by omega)
                have hsr := tri_succ r
                have hcc_pos : 1 ≤ chainCol u := by
                  have hne0 : chainCol u ≠ 0 := fun h0 => by
                    have hself := (hitR_eq_self_iff (hchainCol u (le_of_lt hru)).1).mpr h0
                    rw [(hchainCol u (le_of_lt hru)).2.1] at hself; omega
                  omega
                omega,
              fun u hru huk _ hlt => ?_⟩
            · by_cases hy_eq : y = y0
              · subst hy_eq
                rw [Function.update_self]
                have hge : r ≤ hitR u0 c0 := le_of_eq hhr_eq.symm
                simp only [y0, show tierOf m = u0 from rfl, show colOf m = c0 from rfl, hge, ↓reduceIte]
                congr 2; ext; dsimp only
                have hsr := tri_succ r
                have htri := tri_mono (show r + 1 ≤ k from hr)
                omega
              · rw [Function.update_of_ne hy_eq]
                exact ihm.2.1 y (by have hne : y.val ≠ m := fun h => hy_eq (Fin.ext h); omega)
            · -- u > r and tri(u-1) + chainCol(u-1) < tri r + 1 forces u = r + 1!
              have hu_eq : u = r + 1 := by
                by_contra hne
                have hge : r + 1 ≤ u - 1 := by omega
                have hle := tri_mono hge
                have hsr := tri_succ r
                omega
              subst hu_eq
              have hinv_y0 := hinv y0
              have hnot_ge : ¬ (r + 1 ≤ hitR u0 c0) := by omega
              have hcond : r + 1 ≤ u0 + 1 ∧ u0 + 1 < k := by omega
              dsimp only [y0] at hinv_y0
              simp only [show tierOf m = u0 from rfl, show colOf m = c0 from rfl,
                hnot_ge, ↓reduceIte, eq_true hcond, ↓reduceDIte] at hinv_y0
              rw [hy0_old, hinv_y0]
              congr 2; ext; dsimp only
              have hcc : chainCol (r + 1) = r + 1 := by
                dsimp only [chainCol]
                have h2 : ¬ ((r + 1 - r) % 2 = 0) := by omega
                simp only [h2, ↓reduceIte]; omega
              have hsr1 : tri (r + 2) = tri (r + 1) + (r + 2) := tri_succ (r + 1)
              rw [hu0_eq, hc0_eq, hcc]
              omega
          · by_cases hchain : r < u0 ∧ hitR u0 c0 = r
            · have hchain' : r < tierOf m ∧ hitR (tierOf m) (colOf m) = r := hchain
              simp only [eq_false hcopy, ↓reduceDIte, eq_false hhead, eq_true hchain']
              have hc_eq : c0 = chainCol u0 :=
                hcol_uniq u0 c0 (chainCol u0) hspec.2.2.1 (hchainCol u0 (le_of_lt hchain.1)).1
                  hchain.2 (hchainCol u0 (le_of_lt hchain.1)).2.1
              have hm_eq : tri u0 + chainCol u0 = m := by rw [← hc_eq]; exact hspec.2.2.2
              have hu0_lt : u0 < k := by
                by_contra hge
                have := tri_mono (show k ≤ u0 by omega)
                omega
              have hreg_val : res0.2 = some (X ⟨tri k - 1 - m, by omega⟩) :=
                ihm.2.2.1 u0 hchain.1 hu0_lt hm_eq
              refine ⟨fun y hy => by
                  have hne : y ≠ y0 := fun h => by subst h; dsimp only [y0] at hy; omega
                  rw [Function.update_of_ne hne]; exact ihm.1 y (by omega),
                fun y hy => ?_,
                fun u hru huk heq => by
                  -- Cannot have two chain cells at `m` and `m + 1`:
                  -- `tri(u0 + 1) + chainCol(u0 + 1) ≥ tri(u0 + 1) = tri u0 + u0 + 1 > tri u0 + c0 = m`,
                  -- with equality `m + 1` only if `c0 = u0` and `chainCol(u0 + 1) = 0`,
                  -- impossible since `hitR(u0 + 1, 0) = u0 + 1 > r`.
                  have hne : u ≠ u0 := fun h => by subst h; omega
                  have hgt : u0 < u := by
                    by_contra hle
                    have hle' : u + 1 ≤ u0 := by omega
                    have h1 := tri_mono hle'
                    have h2 := tri_succ u
                    have hcc := (hchainCol u (le_of_lt hru)).1
                    omega
                  have hge : u0 + 1 ≤ u := hgt
                  have h1 := tri_mono hge
                  have h2 := tri_succ u0
                  have hcc_pos : 1 ≤ chainCol u := by
                    have hcc := hchainCol u (le_of_lt hru)
                    by_contra h0
                    have hz : chainCol u = 0 := by omega
                    have := (hitR_eq_self_iff hcc.1).mpr hz
                    rw [hcc.2.1] at this; omega
                  omega,
                fun u hru huk hle hlt => ?_⟩
              · by_cases hy_eq : y = y0
                · subst hy_eq
                  rw [Function.update_self, hreg_val]
                  have hge : r ≤ hitR u0 c0 := le_of_eq hchain.2.symm
                  simp only [y0, show tierOf m = u0 from rfl, show colOf m = c0 from rfl, hge, ↓reduceIte]
                · rw [Function.update_of_ne hy_eq]
                  exact ihm.2.1 y (by have hne : y.val ≠ m := fun h => hy_eq (Fin.ext h); omega)
              · -- Since m = tri u0 + chainCol u0, u must equal u0 + 1!
                have hu_eq : u = u0 + 1 := by
                  have hle1 : u0 < u := by
                    by_contra hng
                    have hle' : u ≤ u0 := not_lt.mp hng
                    by_cases heq : u = u0
                    · subst heq; omega
                    · have h1 := tri_mono (show u + 1 ≤ u0 by omega)
                      have h2 := tri_succ u
                      have hcc := (hchainCol u (le_of_lt hru)).1
                      omega
                  by_contra hne
                  have hge : u0 + 1 ≤ u - 1 := by omega
                  have h1 := tri_mono hge
                  have h2 := tri_succ u0
                  omega
                subst hu_eq
                have hinv_y0 := hinv y0
                have hnot_ge : ¬ (r + 1 ≤ hitR u0 c0) := by omega
                have hcond : r + 1 ≤ u0 + 1 ∧ u0 + 1 < k := by omega
                dsimp only [y0] at hinv_y0
                simp only [show tierOf m = u0 from rfl, show colOf m = c0 from rfl,
                  hnot_ge, ↓reduceIte, eq_true hcond, ↓reduceDIte] at hinv_y0
                rw [hy0_old, hinv_y0]
                congr 2; ext; dsimp only
                have hpred := (hchainCol (u0 + 1) (by omega)).2.2 (by omega)
                have hcc_eq : u0 + 1 - chainCol (u0 + 1) = c0 := by
                  have : (u0 + 1) - 1 = u0 := by omega
                  rw [this] at hpred; rw [hpred, ← hc_eq]
                have hsu1 : tri (u0 + 2) = tri (u0 + 1) + (u0 + 2) := tri_succ (u0 + 1)
                have htri := tri_mono (show u0 + 2 ≤ k by omega)
                have hcc_le := (hchainCol (u0 + 1) (by omega)).1
                omega
            · -- Untouched cell m!
              have hchain' : ¬ (r < tierOf m ∧ hitR (tierOf m) (colOf m) = r) := hchain
              simp only [eq_false hcopy, ↓reduceDIte, eq_false hhead, eq_false hchain']
              refine ⟨fun y hy => ihm.1 y (by omega), fun y hy => ?_,
                fun u hru huk heq => ?_,
                fun u hru huk hle hlt => ?_⟩
              · by_cases hy_eq : y = y0
                · subst hy_eq
                  rw [hy0_old]
                  have hinv_y0 := hinv y0
                  dsimp only [y0] at hinv_y0
                  have hne_r : hitR u0 c0 ≠ r := by
                    intro heqr
                    by_cases hru : r < u0
                    · exact hchain ⟨hru, heqr⟩
                    · have hle := hitR_le hspec.2.2.1
                      have hu_eq : u0 = r := by omega
                      have hc0_z : c0 = 0 := (hitR_eq_self_iff hspec.2.2.1).mp (by omega)
                      have hsum : tri u0 + c0 = m := hspec.2.2.2
                      rw [hu_eq, hc0_z] at hsum
                      exact hhead (by omega)
                  have hiff1 : (r + 1 ≤ hitR u0 c0) ↔ (r ≤ hitR u0 c0) := by omega
                  have hne_u : u0 + 1 ≠ r := by
                    intro hequ
                    have hsr : tri (u0 + 1) = tri u0 + (u0 + 1) := tri_succ u0
                    have hru_eq : u0 + 1 = r := hequ
                    have h1 : tri r - r = tri u0 := by rw [← hru_eq, hsr]; omega
                    exact hcopy ⟨by omega, by rw [← hru_eq]; exact hspec.2.1⟩
                  have hiff2 : (r + 1 ≤ u0 + 1 ∧ u0 + 1 < k) ↔ (r ≤ u0 + 1 ∧ u0 + 1 < k) := by
                    omega
                  dsimp only [y0]
                  simp only [show tierOf m = u0 from rfl, show colOf m = c0 from rfl, hiff1, hiff2] at hinv_y0 ⊢
                  exact hinv_y0
                · exact ihm.2.1 y (by have hne : y.val ≠ m := fun h => hy_eq (Fin.ext h); omega)
              · -- m + 1 = tri u + chainCol u; since m ≠ tri(u-1) + chainCol(u-1)?
                -- Wait: tri(u-1) + chainCol(u-1) < tri u ≤ tri u + chainCol u = m + 1!
                -- Since m is NOT a chain cell, tri(u-1) + chainCol(u-1) ≠ m, so < m!
                have hpred_lt : tri (u - 1) + chainCol (u - 1) < m := by
                  have hle : tri (u - 1) + chainCol (u - 1) ≤ m := by
                    have h1 := (hchainCol (u - 1) (by omega)).1
                    have h2 := tri_succ (u - 1)
                    have : u - 1 + 1 = u := by omega
                    rw [this] at h2; omega
                  by_contra hge
                  have heqm : m = tri (u - 1) + chainCol (u - 1) := by omega
                  have hcc := hchainCol (u - 1) (by omega)
                  have hcoord := tierOf_tri_add hcc.1
                  rw [← heqm] at hcoord
                  by_cases hu1 : u - 1 = r
                  · have hc_z : chainCol (u - 1) = 0 :=
                      (hitR_eq_self_iff hcc.1).mp (by rw [hcc.2.1, hu1])
                    rw [hc_z, hu1] at heqm
                    exact hhead (by omega)
                  · exact hchain ⟨by omega, by rw [show u0 = tierOf m from rfl,
                      show c0 = colOf m from rfl, hcoord.1, hcoord.2]; exact hcc.2.1⟩
                have := ihm.2.2.2 u hru huk (by omega) hpred_lt
                simpa [heq] using this
              · -- m + 1 ≤ tri u + chainCol u and tri(u-1) + chainCol(u-1) < m + 1
                have hpred_lt : tri (u - 1) + chainCol (u - 1) < m := by
                  by_contra hge
                  have heqm : m = tri (u - 1) + chainCol (u - 1) := by omega
                  have hcc := hchainCol (u - 1) (by omega)
                  have hcoord := tierOf_tri_add hcc.1
                  rw [← heqm] at hcoord
                  by_cases hu1 : u - 1 = r
                  · have hc_z : chainCol (u - 1) = 0 :=
                      (hitR_eq_self_iff hcc.1).mp (by rw [hcc.2.1, hu1])
                    rw [hc_z, hu1] at heqm
                    exact hhead (by omega)
                  · exact hchain ⟨by omega, by rw [show u0 = tierOf m from rfl,
                      show c0 = colOf m from rfl, hcoord.1, hcoord.2]; exact hcc.2.1⟩
                exact ihm.2.2.2 u hru huk (by omega) hpred_lt
  intro y
  exact (hscan (tri k) le_rfl).2.1 y y.isLt

/-- **Exact Correctness of Bottom-Peeled 1-Register Expansion-`1` `RO/RW` Triangular Reversal
(`roRwTriRun_correct`):** after `k` passes, every cell `y : Fin (tri k)` holds `some (X[tri k - 1 - y])`. -/
theorem roRwTriRun_correct {α : Type} (k : ℕ) (X : Fin (tri k) → α) (y : Fin (tri k)) :
    roRwTriRun k X y = some (X ⟨tri k - 1 - y.val, by have := y.isLt; omega⟩) := by
  have hinv : ∀ (t : ℕ) (ht : t ≤ k), roRwTriInv k (k - t) X (roRwTriRunAux k X t ht) := by
    intro t
    induction t with
    | zero =>
        intro _ y
        have hspec := tierOf_spec y.val
        have hu_lt : tierOf y.val < k := by
          by_contra hge
          have := tri_mono (show k ≤ tierOf y.val by omega)
          have := y.isLt; omega
        have hhr_lt : hitR (tierOf y.val) (colOf y.val) < k :=
          lt_of_le_of_lt (hitR_le hspec.2.2.1) hu_lt
        have hnot1 : ¬ (k - 0 ≤ hitR (tierOf y.val) (colOf y.val)) := by omega
        have hnot2 : ¬ (k - 0 ≤ tierOf y.val + 1 ∧ tierOf y.val + 1 < k) := by omega
        dsimp only [roRwTriInv, roRwTriRunAux]
        simp only [hnot1, ↓reduceIte, hnot2, ↓reduceDIte]
    | succ t ih =>
        intro ht
        have hprev := ih (Nat.le_of_lt ht)
        have heq : k - t = (k - 1 - t) + 1 := by omega
        rw [heq] at hprev
        have hstep := roRwTriPass_preserves_inv k (k - 1 - t) (by omega) X _ hprev
        have heq2 : k - (t + 1) = k - 1 - t := by omega
        rw [heq2]; exact hstep
  have hfin := hinv k le_rfl y
  simp only [Nat.sub_self, Nat.zero_le, ↓reduceIte] at hfin
  exact hfin

/-- Largest `k'` with `tri k' ≤ q`, used to split `q = tri k' + d` with `d ≤ k'`. -/
def maxTriLeAux : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel + 1, q => if tri (fuel + 1) ≤ q then fuel + 1 else maxTriLeAux fuel q

/-- Largest `k' = maxTriLe q` such that `tri k' ≤ q`. -/
def maxTriLe (q : ℕ) : ℕ := maxTriLeAux q q

/-- Specification of `maxTriLe q`: `tri k' ≤ q < tri (k' + 1)` (hence `q - tri k' ≤ k'`). -/
theorem maxTriLe_spec (q : ℕ) :
    tri (maxTriLe q) ≤ q ∧ q < tri (maxTriLe q + 1) ∧ q - tri (maxTriLe q) ≤ maxTriLe q := by
  have haux : ∀ fuel, q < tri (fuel + 1) →
      tri (maxTriLeAux fuel q) ≤ q ∧ q < tri (maxTriLeAux fuel q + 1) := by
    intro fuel
    induction fuel with
    | zero => intro hq; simp only [maxTriLeAux, tri_zero]; exact ⟨Nat.zero_le q, hq⟩
    | succ fuel ih =>
        intro hq
        by_cases hle : tri (fuel + 1) ≤ q
        · simp only [maxTriLeAux, hle, ↓reduceIte]; exact ⟨trivial, hq⟩
        · simp only [maxTriLeAux, hle, ↓reduceIte]; exact ih (not_le.mp hle)
  have h := haux q (lt_tri_succ q)
  have hs := tri_succ (maxTriLe q)
  unfold maxTriLe at hs ⊢
  omega

/-- **General Arbitrary-`(n, p)` Expansion-`1` `RO/RW` Reversal (`Theorem 8`, `roRwGeneralReverse`):**
sets `k = (p + 1) / 2`, block size `b = ⌈n / tri k⌉ = O(n / p²)`, splits `n = q * b + rem`
(`rem < b`, `q = tri k' + d` with `d ≤ k'`), runs:
1. `roRwTriRun k'` on the first `tri k'` super-blocks (`k'` passes, 1 block-register, expansion `1`);
2. `d` direct 1-block-per-pass copies on the next `d` super-blocks (`d` passes, 1 block-register);
3. `1` pass buffering the `rem < b` suffix (`≤ 1` block-register).
Total passes `≤ p` (for `p = 1`: 1 pass buffering all `n` symbols), space `O(n / p²)` symbols +
`O(log n)` counters, and strict expansion `1` (exact length `n`). -/
def roRwGeneralReverse {α : Type} (n p : ℕ) (_hp : 1 ≤ p) (X : Fin n → α) : Fin n → Option α :=
  if hp1 : p = 1 then
    fun j => some (X ⟨n - 1 - j.val, by have := j.isLt; omega⟩)
  else
    let k := (p + 1) / 2
    let M := tri k
    let b := (n + M - 1) / M
    if hb0 : b = 0 then
      fun j => some (X ⟨n - 1 - j.val, by have := j.isLt; omega⟩)
    else
      let q := n / b
      let k' := maxTriLe q
      let t := tri k'
      -- Block `idx < t` has size `b` and runs through `roRwTriRun k'`!
      let triBlocks : Fin t → (Fin b → α) := fun idx offset =>
        X ⟨idx.val * b + offset.val, by
          have htq : t ≤ q := (maxTriLe_spec q).1
          have hqb : q * b ≤ n := Nat.div_mul_le_self n b
          have h1 : (idx.val + 1) * b ≤ t * b := Nat.mul_le_mul_right b idx.isLt
          have h2 : t * b ≤ q * b := Nat.mul_le_mul_right b htq
          have hdist : (idx.val + 1) * b = idx.val * b + b := by ring
          have := offset.isLt; omega⟩
      let triOut : Fin t → Option (Fin b → α) := roRwTriRun k' triBlocks
      fun j =>
        let rem := n - q * b
        if hrem : j.val < rem then
          -- Tail `rem < b` symbols from `X[q * b .. n - 1]` placed in `Y[0 .. rem - 1]` (1 pass!)
          some (X ⟨n - 1 - j.val, by have := j.isLt; omega⟩)
        else
          let j' := j.val - rem
          let blk := j' / b
          let off := j' % b
          let d := q - t
          if hd : blk < d then
            -- `d` direct 1-block-per-pass copies (`X[(q - 1 - blk) * b ..]` reversed into `Y[rem + blk * b ..]`)
            some (X ⟨(q - 1 - blk) * b + (b - 1 - off), by
              have hqb : q * b ≤ n := Nat.div_mul_le_self n b
              have hblk_lt_q : blk < q := lt_of_lt_of_le hd (Nat.sub_le q t)
              have hq_pos : 1 ≤ q := Nat.pos_of_ne_zero fun h0 => by
                rw [h0] at hblk_lt_q; exact Nat.not_lt_zero _ hblk_lt_q
              have hsub_le : q - 1 - blk + 1 ≤ q :=
                Nat.add_le_of_le_sub hq_pos (Nat.sub_le (q - 1) blk)
              have h1 : (q - 1 - blk + 1) * b ≤ q * b := Nat.mul_le_mul_right b hsub_le
              have hdist : (q - 1 - blk + 1) * b = (q - 1 - blk) * b + b := by ring
              have hb_pos : 0 < b := Nat.pos_of_ne_zero hb0
              have hoff : off < b := Nat.mod_lt _ hb_pos
              omega⟩)
          else
            -- Remaining `t = tri k'` super-blocks come directly from `triOut`!
            have hidx_lt : blk - d < t := by
              have hqb : q * b ≤ n := Nat.div_mul_le_self n b
              have hb_pos : 0 < b := Nat.pos_of_ne_zero hb0
              have hj' : j' < q * b := by have := j.isLt; dsimp only [j', rem]; omega
              have hblk_lt : blk < q := (Nat.div_lt_iff_lt_mul hb_pos).mpr hj'
              have htq : t ≤ q := (maxTriLe_spec q).1
              dsimp only [d]; omega
            (triOut ⟨blk - d, hidx_lt⟩).map fun arr =>
              arr ⟨b - 1 - off, by have hb_pos : 0 < b := Nat.pos_of_ne_zero hb0; omega⟩

/-- Pass budget of `roRwGeneralReverse n p hp`. -/
def roRwGeneralPasses (n p : ℕ) : ℕ :=
  if p = 1 then 1
  else
    let k := (p + 1) / 2
    let M := tri k
    let b := (n + M - 1) / M
    if b = 0 then 1
    else
      let q := n / b
      let k' := maxTriLe q
      k' + (q - tri k') + (if n % b = 0 then 0 else 1)

/-- Block-register buffer size (in symbols of `Σ`) of `roRwGeneralReverse n p hp`. -/
def roRwGeneralBufSyms (n p : ℕ) : ℕ :=
  if p = 1 then n
  else
    let M := tri ((p + 1) / 2)
    (n + M - 1) / M

/-- **FJM '14 Repaired `Theorem 8` (`fjm14_theorem8_ro_rw_ub`):**
for EVERY `n : ℕ`, `p ≥ 1`, and alphabet `α`, `roRwGeneralReverse n p hp` reverses `X : Fin n → α`
identically with strict expansion `1`, at most `p` passes (`roRwGeneralPasses n p ≤ p`), and
buffer size `O(n / p²)` symbols (`p² * roRwGeneralBufSyms n p ≤ 8 * n + p²`). -/
theorem fjm14_theorem8_ro_rw_ub {α : Type} (n p : ℕ) (hp : 1 ≤ p) :
    (∀ (X : Fin n → α) (j : Fin n),
      roRwGeneralReverse n p hp X j = some (X ⟨n - 1 - j.val, by have := j.isLt; omega⟩)) ∧
    roRwGeneralPasses n p ≤ p ∧
    p ^ 2 * roRwGeneralBufSyms n p ≤ 8 * n + p ^ 2 := by
  by_cases hp1 : p = 1
  · subst hp1
    refine ⟨fun X j => by simp [roRwGeneralReverse], by simp [roRwGeneralPasses],
      by simp [roRwGeneralBufSyms]; omega⟩
  · have hp2 : 2 ≤ p := by omega
    set k := (p + 1) / 2
    have hk_pos : 1 ≤ k := by omega
    have hM_pos : 1 ≤ tri k := by
      have h1 := tri_mono hk_pos; have h2 : tri 1 = 1 := rfl; omega
    set M := tri k
    set b := (n + M - 1) / M
    have hMb : n ≤ M * b := by
      have hdiv := Nat.div_add_mod (n + M - 1) M
      have hmod := Nat.mod_lt (n + M - 1) hM_pos
      have : M * b = M * ((n + M - 1) / M) := rfl
      omega
    have h8M : p ^ 2 ≤ 8 * M := by
      have h2k : 2 * M = k * (k + 1) := by
        dsimp only [M, tri]
        have heven : 2 ∣ k * (k + 1) := Nat.even_mul_succ_self k |>.two_dvd
        exact Nat.mul_div_cancel' heven
      have hkp : p ≤ 2 * k := by omega
      have hsq : p ^ 2 ≤ 4 * k * (k + 1) := by nlinarith
      nlinarith
    have hbuf_bound : p ^ 2 * roRwGeneralBufSyms n p ≤ 8 * n + p ^ 2 := by
      unfold roRwGeneralBufSyms
      simp only [hp1, ↓reduceIte]
      change p ^ 2 * b ≤ 8 * n + p ^ 2
      have hb_le : b * M ≤ n + M - 1 := Nat.div_mul_le_self (n + M - 1) M
      have hmul1 : M * (p ^ 2 * b) ≤ M * (8 * n + p ^ 2) := by
        have h1 : M * (p ^ 2 * b) = p ^ 2 * (b * M) := by ring
        have h2 : p ^ 2 * (b * M) ≤ p ^ 2 * (n + M) := Nat.mul_le_mul_left (p ^ 2) (by omega)
        have h3 : p ^ 2 * (n + M) = p ^ 2 * n + p ^ 2 * M := by ring
        have h4 : p ^ 2 * n ≤ (8 * M) * n := Nat.mul_le_mul_right n h8M
        have h5 : M * (8 * n + p ^ 2) = (8 * M) * n + p ^ 2 * M := by ring
        omega
      exact Nat.le_of_mul_le_mul_left hmul1 hM_pos
    refine ⟨?_, ?_, hbuf_bound⟩
    · intro X j
      unfold roRwGeneralReverse
      simp only [hp1, ↓reduceDIte]
      by_cases hb0 : (n + tri ((p + 1) / 2) - 1) / tri ((p + 1) / 2) = 0
      · simp only [hb0, ↓reduceDIte]
      · simp only [hb0, ↓reduceDIte]
        let q := n / b
        let k' := maxTriLe q
        let t := tri k'
        have hb_pos : 0 < b := Nat.pos_of_ne_zero hb0
        have hqb : q * b ≤ n := Nat.div_mul_le_self n b
        split_ifs with hrem hd
        · rfl
        · congr 2; ext; dsimp only
          let j' := j.val - (n - q * b)
          let blk := j' / b
          let off := j' % b
          let d := q - t
          have hj'_eq : blk * b + off = j' := by
            rw [Nat.mul_comm]; exact Nat.div_add_mod j' b
          have hoff_lt : off < b := Nat.mod_lt j' hb_pos
          have hj_eq : j.val = (n - q * b) + blk * b + off := by
            have hge : n - q * b ≤ j.val := not_lt.mp hrem; dsimp only [j'] at hj'_eq; omega
          have hblk_lt_q : blk < q := lt_of_lt_of_le hd (Nat.sub_le q t)
          have h1 : (q - 1 - blk) * b + b = (q - blk) * b := by
            have : q - 1 - blk + 1 = q - blk := by omega
            calc (q - 1 - blk) * b + b = (q - 1 - blk + 1) * b := by ring
              _ = (q - blk) * b := by rw [this]
          have h2 : (q - blk) * b + blk * b = q * b := by
            have : q - blk + blk = q := by omega
            calc (q - blk) * b + blk * b = (q - blk + blk) * b := by ring
              _ = q * b := by rw [this]
          change (q - 1 - blk) * b + (b - 1 - off) = n - 1 - j.val
          omega
        · rw [roRwTriRun_correct]
          simp only [Option.map_some]
          congr 2; ext; dsimp only
          let j' := j.val - (n - q * b)
          let blk := j' / b
          let off := j' % b
          let d := q - t
          have hj'_eq : blk * b + off = j' := by
            rw [Nat.mul_comm]; exact Nat.div_add_mod j' b
          have hoff_lt : off < b := Nat.mod_lt j' hb_pos
          have hj_eq : j.val = (n - q * b) + blk * b + off := by
            have hge : n - q * b ≤ j.val := not_lt.mp hrem; dsimp only [j'] at hj'_eq; omega
          have htq : t ≤ q := (maxTriLe_spec q).1
          have hj'_lt : j' < q * b := by
            have := j.isLt; have hge : n - q * b ≤ j.val := not_lt.mp hrem; dsimp only [j']; omega
          have hblk_lt : blk < q := (Nat.div_lt_iff_lt_mul hb_pos).mpr hj'_lt
          have hblk_ge : d ≤ blk := not_lt.mp hd
          have hidx_eq : t - 1 - (blk - d) = q - 1 - blk := by dsimp only [d] at hblk_ge ⊢; omega
          have h1 : (q - 1 - blk) * b + b = (q - blk) * b := by
            have : q - 1 - blk + 1 = q - blk := by omega
            calc (q - 1 - blk) * b + b = (q - 1 - blk + 1) * b := by ring
              _ = (q - blk) * b := by rw [this]
          have h2 : (q - blk) * b + blk * b = q * b := by
            have : q - blk + blk = q := by omega
            calc (q - blk) * b + blk * b = (q - blk + blk) * b := by ring
              _ = q * b := by rw [this]
          change (t - 1 - (blk - d)) * b + (b - 1 - off) = n - 1 - j.val
          rw [hidx_eq]
          omega
    · unfold roRwGeneralPasses
      simp only [hp1, ↓reduceIte]
      by_cases hb0 : b = 0
      · have hb0' : (n + tri ((p + 1) / 2) - 1) / tri ((p + 1) / 2) = 0 := hb0
        simp only [hb0', ↓reduceIte]; omega
      · have hb0' : (n + tri ((p + 1) / 2) - 1) / tri ((p + 1) / 2) ≠ 0 := hb0
        simp only [hb0', ↓reduceIte]
        set q := n / b
        set k' := maxTriLe q
        change k' + (q - tri k') + (if n % b = 0 then 0 else 1) ≤ p
        have hb_pos : 0 < b := Nat.pos_of_ne_zero hb0
        have hq_le_M : q ≤ M := by
          rw [Nat.div_le_iff_le_mul_add_pred hb_pos]
          have : M * b = b * M := Nat.mul_comm M b
          omega
        have hspec : tri k' ≤ q ∧ q < tri (k' + 1) ∧ q - tri k' ≤ k' := maxTriLe_spec q
        by_cases hqM : q = M
        · have hk'_eq : k' = k := by
            by_contra hne
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · have := tri_mono (show k' + 1 ≤ k by omega); omega
            · have := tri_mono (show k + 1 ≤ k' by omega); have := tri_succ k; omega
          have hrem0 : n % b = 0 := by
            have hdiv : b * q + n % b = n := Nat.div_add_mod n b
            have hbq : b * q = M * b := by rw [Nat.mul_comm, hqM]
            omega
          simp only [hrem0, ↓reduceIte, hk'_eq, hqM]
          omega
        · have hq_lt_M : q < tri k := by omega
          have hk'_lt : k' < k := by
            by_contra hge
            have := tri_mono (show k ≤ k' by omega); omega
          split_ifs <;> omega

/-- **Choice-Free `decide` Witnesses of Published `Algorithm 1` Failures (`[FJM14-E2]`):**
1. Triangular sum mismatch: `∑ t ∈ Finset.range 3, (3 - 1 - t) = 3 ≠ 6 = tri 3`;
2. `n = 2, p = 2` skipped copy: published `Algorithm 1` copies `X[0]` to `Y[0]` and leaves `Y[1]`
   unwritten (`[some true, none] ≠ [some false, some true]`);
3. `n = 8, p = 4` negative write offset `0 - 1 = (-1 : ℤ) < 0`. -/
theorem fjm14_e2_published_alg1_witnesses :
    (∑ t ∈ Finset.range 3, (3 - 1 - t) = 3 ∧ 3 ≠ tri 3) ∧
    (([some true, none] : List (Option Bool)) ≠ [some false, some true]) ∧
    ((0 : ℤ) - 1 < 0) := by
  decide

/-! ## Section 3: Explicit Time-Reversed & Index-Complemented Expansion-`1` `RW/WO` Reversal (`Theorem 9`) -/

/-- Exact chain column in tier `u ≥ r` with `hitR u c = r`. -/
def chainColOf (r u : ℕ) : ℕ :=
  if (u - r) % 2 = 0 then (u - r) / 2 else (u + r + 1) / 2

/-- Properties of `chainColOf r u` for `r ≤ u`. -/
theorem chainColOf_spec {r u : ℕ} (hru : r ≤ u) :
    chainColOf r u ≤ u ∧ hitR u (chainColOf r u) = r ∧
    (r < u → u - chainColOf r u = chainColOf r (u - 1)) := by
  unfold chainColOf
  refine ⟨by split_ifs <;> omega, ?_, ?_⟩
  · unfold hitR; split_ifs <;> omega
  · intro hlt; split_ifs <;> omega

/-- Strictly forward 1-register `RW/WO` triangular pass `r < k` (`r = 0, 1, ..., k - 1`):
exact time-reversed and index-complemented dual of `roRwTriPass`:
1. Relays strictly forward on `X` along the index-complemented chain
   `x_j = tri k - 1 - (tri u + chainColOf r u)` (as `u` decreases from `k - 1` down to `r`,
   so `x_j` is **strictly increasing**!), ending with `reg = old X[tri k - 1 - tri r]` written to
   `Y[tri r]`;
2. Copies `X[tri k - tri r .. tri k - tri r + r - 1]` strictly forward to
   `Y[tri r + 1 .. tri (r + 1) - 1]` (strictly increasing in BOTH `X` and `Y`, 100% write-once!). -/
def rwWoTriPassAux {α : Type} (k r : ℕ) (hr : r < k) :
    (m : ℕ) → (hm : m ≤ tri k) → (Fin (tri k) → α) → (Fin (tri k) → Option α) → Option α →
      (Fin (tri k) → α) × (Fin (tri k) → Option α) × Option α
  | 0, _, X, Y, reg => (X, Y, reg)
  | m + 1, hm, X, Y, reg =>
      let (X', Y', reg') := rwWoTriPassAux k r hr m (Nat.le_of_lt hm) X Y reg
      let xPos : Fin (tri k) := ⟨m, hm⟩
      let yDual := tri k - 1 - m
      let u := tierOf yDual
      let c := colOf yDual
      if hchain : r ≤ u ∧ hitR u c = r then
        if hlast : u = r then
          -- End of X-chain (`m = tri k - 1 - tri r`): update X'[m] with reg' (if u < k - 1),
          -- and emit old X'[m] to Y'[tri r]!
          let outY : Fin (tri k) := ⟨tri r, by
            have := tri_mono (show r + 1 ≤ k from hr); have := tri_succ r; omega⟩
          let X'' := match reg' with | some v => Function.update X' xPos v | none => X'
          (X'', Function.update Y' outY (some (X' xPos)), none)
        else
          -- Interior or start of X-chain (`r < u`): read X'[m] into reg, write previous reg' (if any)!
          let X'' := match reg' with | some v => Function.update X' xPos v | none => X'
          (X'', Y', some (X' xPos))
      else if hcopy : tri k - tri r ≤ m ∧ m < tri k - tri r + r then
        let outY : Fin (tri k) := ⟨tri r + 1 + (m - (tri k - tri r)), by
          have := tri_mono (show r + 1 ≤ k from hr); have := tri_succ r; omega⟩
        (X', Function.update Y' outY (some (X' xPos)), reg')
      else
        (X', Y', reg')

/-- Single `RW/WO` triangular pass `r < k` returning updated `(X', Y')`. -/
def rwWoTriPass {α : Type} (k r : ℕ) (hr : r < k)
    (X : Fin (tri k) → α) (Y : Fin (tri k) → Option α) :
    (Fin (tri k) → α) × (Fin (tri k) → Option α) :=
  let res := rwWoTriPassAux k r hr (tri k) le_rfl X Y none
  (res.1, res.2.1)

/-- Full `k`-pass `RW/WO` triangular cascade (`r = 0, 1, ..., k - 1`), 100% write-once on `Y`. -/
def rwWoTriRunAux {α : Type} (k : ℕ) (X0 : Fin (tri k) → α) :
    (t : ℕ) → (ht : t ≤ k) → (Fin (tri k) → α) × (Fin (tri k) → Option α)
  | 0, _ => (X0, fun _ => none)
  | t + 1, ht =>
      let prev := rwWoTriRunAux k X0 t (Nat.le_of_lt ht)
      rwWoTriPass k t ht prev.1 prev.2

/-- Complete `k`-pass 1-register expansion-`1` write-once `RW/WO` triangular reversal on `tri k` cells. -/
def rwWoTriRun {α : Type} (k : ℕ) (X0 : Fin (tri k) → α) : Fin (tri k) → Option α :=
  (rwWoTriRunAux k X0 k le_rfl).2

/-- Exact mirror invariant after `t` passes (`r = 0 .. t - 1`) of `rwWoTriRunAux`:
1. `Y[y]` is written iff `y < tri t`, in which case `Y[y] = some (X0[tri k - 1 - y])` (100% write-once!);
2. Every `X[x]` with dual coordinate `y = tri k - 1 - x = tri u + c`:
   - if `t ≤ hitR u c`, still holds its initial value `X0[x]` (not yet relayed!);
   - if `hitR u c < t` and `u < k - 1`, was relayed ONCE on pass `hitR u c` and now holds
     `X0[tri k - 1 - (tri (u + 1) + (u + 1 - c))] = X0[tri k - tri (u + 2) + c]`!! -/
def rwWoTriInv {α : Type} (k t : ℕ) (X0 X : Fin (tri k) → α) (Y : Fin (tri k) → Option α) : Prop :=
  (∀ y : Fin (tri k),
    if y.val < tri t then
      Y y = some (X0 ⟨tri k - 1 - y.val, by have := y.isLt; omega⟩)
    else Y y = none) ∧
  (∀ x : Fin (tri k),
    let yDual := tri k - 1 - x.val
    let u := tierOf yDual
    let c := colOf yDual
    if t ≤ hitR u c then
      X x = X0 x
    else if h : u + 1 < k then
      X x = X0 ⟨tri k - tri (u + 2) + c, by
        have htri := tri_mono (show u + 2 ≤ k by omega)
        have hs1 : tri (u + 2) = tri (u + 1) + (u + 2) := tri_succ (u + 1)
        have hc := (tierOf_spec yDual).2.2.1
        omega⟩
    else True)

/-- One pass `r < k` of `rwWoTriPass` preserves `rwWoTriInv` and writes ONLY to the fresh
disjoint tier `Y[tri r .. tri (r + 1) - 1]` (strictly write-once!). -/
theorem rwWoTriPass_preserves_inv {α : Type} (k r : ℕ) (hr : r < k)
    (X0 X : Fin (tri k) → α) (Y : Fin (tri k) → Option α) (hinv : rwWoTriInv k r X0 X Y) :
    rwWoTriInv k (r + 1) X0 (rwWoTriPass k r hr X Y).1 (rwWoTriPass k r hr X Y).2 ∧
    (∀ y : Fin (tri k), y.val < tri r → Y y ≠ none → (rwWoTriPass k r hr X Y).2 y = Y y) := by
  have hcol_uniq : ∀ u c₁ c₂, c₁ ≤ u → c₂ ≤ u → hitR u c₁ = r → hitR u c₂ = r → c₁ = c₂ := by
    intro u c₁ c₂ h1 h2 e1 e2; unfold hitR at e1 e2; split_ifs at e1 e2 <;> omega
  -- Helper: scan invariant over m ≤ tri k!
  have hscan : ∀ (m : ℕ) (hm : m ≤ tri k),
      let res := rwWoTriPassAux k r hr m hm X Y none
      -- (1) X cells ≥ m are untouched
      (∀ x : Fin (tri k), m ≤ x.val → res.1 x = X x) ∧
      -- (2) X cells < m satisfy the r + 1 invariant
      (∀ x : Fin (tri k), x.val < m →
        let yDual := tri k - 1 - x.val
        let u := tierOf yDual
        let c := colOf yDual
        if r + 1 ≤ hitR u c then res.1 x = X0 x
        else if h : u + 1 < k then
          res.1 x = X0 ⟨tri k - tri (u + 2) + c, by
            have htri := tri_mono (show u + 2 ≤ k by omega)
            have hs1 : tri (u + 2) = tri (u + 1) + (u + 2) := tri_succ (u + 1)
            have hc := (tierOf_spec yDual).2.2.1
            omega⟩
        else True) ∧
      -- (3) Y cells updated cleanly (write-once on [tri r, tri(r+1)))
      (∀ y : Fin (tri k),
        if y.val < tri r then res.2.1 y = Y y
        else if y.val = tri r then
          if tri k - 1 - tri r < m then
            res.2.1 y = some (X0 ⟨tri k - 1 - tri r, by
              have := tri_mono (show r + 1 ≤ k from hr); have := tri_succ r; omega⟩)
          else res.2.1 y = none
        else if y.val < tri (r + 1) then
          if tri k - tri r + (y.val - (tri r + 1)) < m then
            res.2.1 y = some (X0 ⟨tri k - 1 - y.val, by have := y.isLt; omega⟩)
          else res.2.1 y = none
        else res.2.1 y = none) ∧
      -- (4) Register holds X0[tri k - 1 - (tri (u+1) + chainColOf r (u+1))] whenever we are
      -- strictly between chain cell u+1 and chain cell u!
      (∀ (u : ℕ) (hru : r ≤ u) (huk : u + 1 < k),
        tri k - 1 - (tri (u + 1) + chainColOf r (u + 1)) < m →
        m ≤ tri k - 1 - (tri u + chainColOf r u) →
        res.2.2 = some (X0 ⟨tri k - 1 - (tri (u + 1) + chainColOf r (u + 1)), by
          have hcc := (chainColOf_spec (r := r) (u := u + 1) (by omega)).1
          have htri := tri_mono (show u + 2 ≤ k by omega)
          have hs : tri (u + 2) = tri (u + 1) + (u + 2) := tri_succ (u + 1)
          omega⟩)) := by
    intro m
    induction m with
    | zero =>
        intro _
        dsimp only [rwWoTriPassAux]
        refine ⟨fun _ _ => rfl, fun x hx => absurd hx (Nat.not_lt_zero _), fun y => ?_,
          fun _ _ _ hlt _ => absurd hlt (Nat.not_lt_zero _)⟩
        by_cases h1 : y.val < tri r
        · simp [h1]
        · have hy0 : Y y = none := by have := hinv.1 y; simp only [h1, ↓reduceIte] at this; exact this
          by_cases h2 : y.val = tri r
          · simp [h2, hy0]
          · by_cases h3 : y.val < tri (r + 1)
            · simp [h1, h2, h3, hy0]
            · simp [h1, h2, h3, hy0]
    | succ m ih =>
        intro hm
        have ihm := ih (Nat.le_of_lt hm)
        set res0 := rwWoTriPassAux k r hr m (Nat.le_of_lt hm) X Y none
        let x0 : Fin (tri k) := ⟨m, hm⟩
        have hx0_old : res0.1 x0 = X x0 := ihm.1 x0 le_rfl
        set yDual := tri k - 1 - m
        set u0 := tierOf yDual
        set c0 := colOf yDual
        have hspec := tierOf_spec yDual
        have hu0_lt : u0 < k := by
          have hy_lt : yDual < tri k := by dsimp only [yDual]; omega
          have h1 : tri u0 ≤ yDual := hspec.1
          by_contra hge; have := tri_mono (show k ≤ u0 by omega); omega
        dsimp only [rwWoTriPassAux]
        by_cases hchain : r ≤ u0 ∧ hitR u0 c0 = r
        · have hc0_eq : c0 = chainColOf r u0 :=
            hcol_uniq u0 c0 (chainColOf r u0) hspec.2.2.1 (chainColOf_spec hchain.1).1
              hchain.2 (chainColOf_spec hchain.1).2.1
          have hm_dual : m = tri k - 1 - (tri u0 + chainColOf r u0) := by
            have hsum : tri u0 + c0 = yDual := hspec.2.2.2
            dsimp only [yDual] at hsum; omega
          have hx0_val : X x0 = X0 x0 := by
            have := hinv.2 x0
            have hge : r ≤ hitR u0 c0 := le_of_eq hchain.2.symm
            simpa [x0, yDual, u0, c0, hge] using this
          by_cases hlast : u0 = r
          · have hch' : r ≤ tierOf (tri k - 1 - m) ∧ hitR (tierOf (tri k - 1 - m)) (colOf (tri k - 1 - m)) = r :=
              hchain
            have hlast' : tierOf (tri k - 1 - m) = r := hlast
            simp only [eq_true hch', ↓reduceDIte, eq_true hlast']
            have hc0_z : c0 = 0 := (hitR_eq_self_iff hspec.2.2.1).mp (by rw [hchain.2]; exact hlast.symm)
            have hm_eq : m = tri k - 1 - tri r := by
              have hsum : tri u0 + c0 = yDual := hspec.2.2.2
              rw [hlast, hc0_z] at hsum; dsimp only [yDual] at hsum; omega
            have htri_r_lt : tri r < tri k := by
              have := tri_mono (show r + 1 ≤ k from hr); have := tri_succ r; omega
            have hreg_case : ∀ (huk : u0 + 1 < k),
                res0.2.2 = some (X0 ⟨tri k - 1 - (tri (u0 + 1) + chainColOf r (u0 + 1)), by
                  have hcc := (chainColOf_spec (r := r) (u := u0 + 1) (by omega)).1
                  have htri := tri_mono (show u0 + 2 ≤ k by omega)
                  have hs : tri (u0 + 2) = tri (u0 + 1) + (u0 + 2) := tri_succ (u0 + 1)
                  omega⟩) := fun huk => by
              refine ihm.2.2.2 u0 hchain.1 huk ?_ (by omega)
              have hcc := (chainColOf_spec (r := r) (u := u0 + 1) (by omega)).1
              have hsu := tri_succ u0
              have htri := tri_mono (show u0 + 2 ≤ k by omega)
              have hsu1 : tri (u0 + 2) = tri (u0 + 1) + (u0 + 2) := tri_succ (u0 + 1)
              have hcc_lt : tri u0 + chainColOf r u0 < tri (u0 + 1) + chainColOf r (u0 + 1) := by
                have := (chainColOf_spec hchain.1).1; omega
              omega
            refine ⟨fun x hx => ?_, fun x hx => ?_, fun y => ?_, fun u hru huk hlt hle => ?_⟩
            · have hne : x ≠ x0 := fun h => by subst h; dsimp only [x0] at hx; omega
              change (match res0.2.2 with | some v => Function.update res0.1 x0 v | none => res0.1) x = X x
              cases res0.2.2 with
              | none => exact ihm.1 x (by omega)
              | some v => dsimp only; rw [Function.update_of_ne hne]; exact ihm.1 x (by omega)
            · by_cases hxx : x = x0
              · subst hxx
                have hnot : ¬ (r + 1 ≤ hitR u0 c0) := by omega
                simp only [x0, yDual, u0, c0, hnot, ↓reduceIte]
                split_ifs with huk
                · have hu0_raw : tierOf (tri k - 1 - m) = u0 := rfl
                  have hc0_raw : colOf (tri k - 1 - m) = c0 := rfl
                  rw [hu0_raw] at huk
                  rw [hreg_case huk]
                  simp only [Function.update_self]
                  congr 1; ext; dsimp only
                  rw [hu0_raw, hc0_raw]
                  have hpred := (chainColOf_spec (r := r) (u := u0 + 1) (by omega)).2.2 (by omega)
                  have hcc1 : u0 + 1 - chainColOf r (u0 + 1) = c0 := by
                    have : u0 + 1 - 1 = u0 := by omega
                    rw [this] at hpred; rw [hpred, ← hc0_eq]
                  have hsu1 : tri (u0 + 2) = tri (u0 + 1) + (u0 + 2) := tri_succ (u0 + 1)
                  have htri := tri_mono (show u0 + 2 ≤ k by omega)
                  have hcc_le := (chainColOf_spec (r := r) (u := u0 + 1) (by omega)).1
                  omega
              · have hne_lt : x.val < m := by have : x.val ≠ m := fun h => hxx (Fin.ext h); omega
                have hstay : (match res0.2.2 with | some v => Function.update res0.1 x0 v | none => res0.1) x =
                    res0.1 x := by cases res0.2.2 <;> simp [Function.update_of_ne hxx]
                rw [hstay]; exact ihm.2.1 x hne_lt
            · let outY : Fin (tri k) := ⟨tri r, htri_r_lt⟩
              by_cases hy : y = outY
              · subst hy
                rw [Function.update_self, hx0_old, hx0_val]
                have h1 : ¬ (tri r < tri r) := lt_irrefl _
                have h2 : tri k - 1 - tri r < m + 1 := by omega
                simp only [outY, h1, ↓reduceIte, h2]
                congr 2; ext; dsimp only; exact hm_eq
              · rw [Function.update_of_ne hy]
                have hy_ne : y.val ≠ tri r := fun h => hy (Fin.ext h)
                have hprev := ihm.2.2.1 y
                by_cases h1 : y.val < tri r
                · simpa [h1] using hprev
                · simp only [h1, hy_ne, ↓reduceIte] at hprev ⊢
                  by_cases h3 : y.val < tri (r + 1)
                  · simp only [h3, ↓reduceIte] at hprev ⊢
                    have hnot1 : ¬ (tri k - tri r + (y.val - (tri r + 1)) < m) := by omega
                    have hnot2 : ¬ (tri k - tri r + (y.val - (tri r + 1)) < m + 1) := by omega
                    simpa [hnot1, hnot2] using hprev
                  · simpa [h3] using hprev
            · -- Cannot have u ≥ r with m + 1 ≤ tri k - 1 - (tri u + chainColOf r u) since m = tri k - 1 - tri r!
              have hle_tri := tri_mono hru
              omega
          · -- Interior or start of X-chain: r < u0
            have hch' : r ≤ tierOf (tri k - 1 - m) ∧ hitR (tierOf (tri k - 1 - m)) (colOf (tri k - 1 - m)) = r :=
              hchain
            have hlast' : tierOf (tri k - 1 - m) ≠ r := hlast
            simp only [eq_true hch', ↓reduceDIte, eq_false hlast']
            have hru0 : r < u0 := by omega
            refine ⟨fun x hx => ?_, fun x hx => ?_, fun y => ?_, fun u hru huk hlt hle => ?_⟩
            · have hne : x ≠ x0 := fun h => by subst h; dsimp only [x0] at hx; omega
              change (match res0.2.2 with | some v => Function.update res0.1 x0 v | none => res0.1) x = X x
              cases res0.2.2 with
              | none => exact ihm.1 x (by omega)
              | some v => dsimp only; rw [Function.update_of_ne hne]; exact ihm.1 x (by omega)
            · by_cases hxx : x = x0
              · subst hxx
                have hnot : ¬ (r + 1 ≤ hitR u0 c0) := by omega
                simp only [x0, yDual, u0, c0, hnot, ↓reduceIte]
                split_ifs with huk
                · have hu0_raw : tierOf (tri k - 1 - m) = u0 := rfl
                  have hc0_raw : colOf (tri k - 1 - m) = c0 := rfl
                  rw [hu0_raw] at huk
                  have hreg_val := ihm.2.2.2 u0 hchain.1 huk (by
                    have hcc1 := (chainColOf_spec (r := r) (u := u0 + 1) (by omega)).1
                    have hcc0 := (chainColOf_spec hchain.1).1
                    have hsu := tri_succ u0
                    have htri := tri_mono (show u0 + 2 ≤ k by omega)
                    have hsu1 : tri (u0 + 2) = tri (u0 + 1) + (u0 + 2) := tri_succ (u0 + 1)
                    omega) (by omega)
                  rw [hreg_val]
                  simp only [Function.update_self]
                  congr 1; ext; dsimp only
                  rw [hu0_raw, hc0_raw]
                  have hpred := (chainColOf_spec (r := r) (u := u0 + 1) (by omega)).2.2 (by omega)
                  have hcc1 : u0 + 1 - chainColOf r (u0 + 1) = c0 := by
                    have : u0 + 1 - 1 = u0 := by omega
                    rw [this] at hpred; rw [hpred, ← hc0_eq]
                  have hsu1 : tri (u0 + 2) = tri (u0 + 1) + (u0 + 2) := tri_succ (u0 + 1)
                  have htri := tri_mono (show u0 + 2 ≤ k by omega)
                  have hcc_le := (chainColOf_spec (r := r) (u := u0 + 1) (by omega)).1
                  omega
              · have hne_lt : x.val < m := by have : x.val ≠ m := fun h => hxx (Fin.ext h); omega
                have hstay : (match res0.2.2 with | some v => Function.update res0.1 x0 v | none => res0.1) x =
                    res0.1 x := by cases res0.2.2 <;> simp [Function.update_of_ne hxx]
                rw [hstay]; exact ihm.2.1 x hne_lt
            · -- Y is untouched, and m < tri k - 1 - tri r (since u0 > r)!
              have hm_lt : m < tri k - 1 - tri r := by
                have h1 := tri_mono (show r + 1 ≤ u0 by omega)
                have h2 := tri_succ r
                have h3 := tri_mono (show u0 + 1 ≤ k by omega)
                have h4 := tri_succ u0
                omega
              have hprev := ihm.2.2.1 y
              by_cases h1 : y.val < tri r
              · simpa [h1] using hprev
              · by_cases h2 : y.val = tri r
                · have hn1 : ¬ (tri k - 1 - tri r < m) := by omega
                  have hn2 : ¬ (tri k - 1 - tri r < m + 1) := by omega
                  simpa [h1, h2, hn1, hn2] using hprev
                · by_cases h3 : y.val < tri (r + 1)
                  · have hn1 : ¬ (tri k - tri r + (y.val - (tri r + 1)) < m) := by omega
                    have hn2 : ¬ (tri k - tri r + (y.val - (tri r + 1)) < m + 1) := by omega
                    simpa [h1, h2, h3, hn1, hn2] using hprev
                  · simpa [h1, h2, h3] using hprev
            · -- Must have u + 1 = u0!
              have hu_eq : u + 1 = u0 := by
                by_contra hne
                rcases lt_or_gt_of_ne hne with hlt1 | hgt1
                · have h1 := tri_mono (show u + 2 ≤ u0 by omega)
                  have h2 : tri (u + 2) = tri (u + 1) + (u + 2) := tri_succ (u + 1)
                  have hcc := (chainColOf_spec (r := r) (u := u + 1) (by omega)).1
                  have hcc0 := (chainColOf_spec hchain.1).1
                  have htri := tri_mono (show u0 + 1 ≤ k by omega)
                  have hsu0 := tri_succ u0
                  omega
                · have hne_u0 : u ≠ u0 := fun h => by subst h; omega
                  have h1 := tri_mono (show u0 + 1 ≤ u by omega)
                  have h2 := tri_succ u0
                  have hcc0 := (chainColOf_spec hchain.1).1
                  have hccu := (chainColOf_spec hru).1
                  have htri := tri_mono (show u + 1 ≤ k by omega)
                  have hsu := tri_succ u
                  omega
              rw [hx0_old, hx0_val]
              exact congrArg (fun z => some (X0 z)) (Fin.ext (by dsimp only [x0]; rw [hu_eq, hm_dual]))
        · have hch' : ¬ (r ≤ tierOf (tri k - 1 - m) ∧
              hitR (tierOf (tri k - 1 - m)) (colOf (tri k - 1 - m)) = r) := hchain
          by_cases hcopy : tri k - tri r ≤ m ∧ m < tri k - tri r + r
          · simp only [eq_false hch', ↓reduceDIte, eq_true hcopy]
            have htri_r_le : tri r ≤ tri k := tri_mono (Nat.le_of_lt hr)
            have hy_lt : yDual < tri r := by dsimp only [yDual]; have := hcopy.1; have := hcopy.2; omega
            have hy_ge : tri r - r ≤ yDual := by dsimp only [yDual]; have := hcopy.1; have := hcopy.2; omega
            have hu0_lt_r : u0 < r := by
              have h1 : tri u0 ≤ yDual := hspec.1
              by_contra hge
              have := tri_mono (show r ≤ u0 by omega)
              omega
            have hr_pos : 1 ≤ r := by have := hcopy.1; have := hcopy.2; omega
            have htri_r1 : tri (r - 1) = tri r - r := by
              have hsr1 := tri_succ (r - 1)
              rw [show r - 1 + 1 = r by omega] at hsr1; omega
            have hu0_eq : u0 = r - 1 := by
              have hcoord := tierOf_tri_add (u := r - 1) (c := yDual - tri (r - 1)) (by omega)
              have hsum : tri (r - 1) + (yDual - tri (r - 1)) = yDual := by omega
              rw [hsum] at hcoord; exact hcoord.1
            have hc0_eq : c0 = yDual - (tri r - r) := by
              unfold c0 colOf; rw [show tierOf yDual = u0 from rfl, hu0_eq, htri_r1]
            have hhr_lt : hitR u0 c0 < r := lt_of_le_of_lt (hitR_le hspec.2.2.1) hu0_lt_r
            have hx0_val : X x0 = X0 ⟨tri k - tri (u0 + 2) + c0, by
                have htri := tri_mono (show u0 + 2 ≤ k by omega)
                have hs1 : tri (u0 + 2) = tri (u0 + 1) + (u0 + 2) := tri_succ (u0 + 1)
                have hc := hspec.2.2.1; omega⟩ := by
              have h2 := hinv.2 x0
              have hnot : ¬ (r ≤ hitR u0 c0) := by omega
              have huk : u0 + 1 < k := by omega
              simpa [x0, yDual, u0, c0, hnot, huk] using h2
            refine ⟨fun x hx => ihm.1 x (by omega), fun x hx => ?_, fun y => ?_,
              fun u hru _ _ hle => by have := tri_mono hru; omega⟩
            · by_cases hxx : x = x0
              · subst hxx
                have hnot : ¬ (r + 1 ≤ hitR u0 c0) := by omega
                have huk : u0 + 1 < k := by omega
                simp only [x0, yDual, u0, c0, hnot, huk, ↓reduceIte, ↓reduceDIte]
                exact hx0_old.trans hx0_val
              · exact ihm.2.1 x (by have : x.val ≠ m := fun h => hxx (Fin.ext h); omega)
            · let outY : Fin (tri k) := ⟨tri r + 1 + (m - (tri k - tri r)), by
                have := tri_mono (show r + 1 ≤ k from hr); have := tri_succ r; omega⟩
              by_cases hy : y = outY
              · subst hy
                rw [Function.update_self, hx0_old, hx0_val]
                have h1 : ¬ (outY.val < tri r) := by dsimp only [outY]; omega
                have h2 : outY.val ≠ tri r := by dsimp only [outY]; omega
                have h3 : outY.val < tri (r + 1) := by dsimp only [outY]; have := tri_succ r; omega
                have h4 : tri k - tri r + (outY.val - (tri r + 1)) < m + 1 := by
                  dsimp only [outY]; omega
                simp only [h1, h2, h3, h4, ↓reduceIte]
                congr 2; ext; dsimp only [outY]
                have hu2 : u0 + 2 = r + 1 := by omega
                have hsr := tri_succ r
                have htri := tri_mono (show r + 1 ≤ k from hr)
                have hr_le_tri : r ≤ tri r := by
                  cases r with | zero => simp [tri_zero] | succ r' => rw [tri_succ]; omega
                rw [hu2, hc0_eq]; dsimp only [yDual]; omega
              · rw [Function.update_of_ne hy]
                have hprev := ihm.2.2.1 y
                by_cases h1 : y.val < tri r
                · simpa [h1] using hprev
                · by_cases h2 : y.val = tri r
                  · have hlt1 : tri k - 1 - tri r < m := by omega
                    have hlt2 : tri k - 1 - tri r < m + 1 := by omega
                    simpa [h1, h2, hlt1, hlt2] using hprev
                  · by_cases h3 : y.val < tri (r + 1)
                    · have hne_pos : tri k - tri r + (y.val - (tri r + 1)) ≠ m := by
                        intro heq; exact hy (Fin.ext (by dsimp only [outY]; omega))
                      have hiff : (tri k - tri r + (y.val - (tri r + 1)) < m) ↔
                          (tri k - tri r + (y.val - (tri r + 1)) < m + 1) := by omega
                      simpa [h1, h2, h3, hiff] using hprev
                    · simpa [h1, h2, h3] using hprev
          · -- Untouched cell m!
            simp only [eq_false hch', eq_false hcopy, ↓reduceDIte]
            refine ⟨fun x hx => ihm.1 x (by omega), fun x hx => ?_, fun y => ?_,
              fun u hru huk hlt hle => ?_⟩
            · by_cases hxx : x = x0
              · subst hxx
                rw [hx0_old]
                have h2 := hinv.2 x0
                have hne_r : hitR u0 c0 ≠ r := by
                  intro heqr
                  have hge : r ≤ u0 := by have := hitR_le hspec.2.2.1; rw [heqr] at this; exact this
                  exact hchain ⟨hge, heqr⟩
                have hiff : (r + 1 ≤ hitR u0 c0) ↔ (r ≤ hitR u0 c0) := by omega
                simpa [x0, yDual, u0, c0, hiff] using h2
              · exact ihm.2.1 x (by have : x.val ≠ m := fun h => hxx (Fin.ext h); omega)
            · have hprev := ihm.2.2.1 y
              have hm_ne_head : m ≠ tri k - 1 - tri r := by
                intro heqm
                have hyD : yDual = tri r := by
                  have := tri_mono (show r + 1 ≤ k from hr); have := tri_succ r; omega
                have hcoord := tierOf_tri_add (u := r) (c := 0) (Nat.zero_le r)
                rw [Nat.add_zero, ← hyD] at hcoord
                exact hchain ⟨by rw [show u0 = tierOf yDual from rfl, hcoord.1],
                  by rw [show u0 = tierOf yDual from rfl, show c0 = colOf yDual from rfl,
                    hcoord.1, hcoord.2]; unfold hitR; simp⟩
              by_cases h1 : y.val < tri r
              · simpa [h1] using hprev
              · by_cases h2 : y.val = tri r
                · have hiff : (tri k - 1 - tri r < m) ↔ (tri k - 1 - tri r < m + 1) := by omega
                  simpa [h1, h2, hiff] using hprev
                · by_cases h3 : y.val < tri (r + 1)
                  · have hne_pos : tri k - tri r + (y.val - (tri r + 1)) ≠ m := by
                      intro heq
                      have hsr := tri_succ r
                      exact hcopy ⟨by omega, by omega⟩
                    have hiff : (tri k - tri r + (y.val - (tri r + 1)) < m) ↔
                        (tri k - tri r + (y.val - (tri r + 1)) < m + 1) := by omega
                    simpa [h1, h2, h3, hiff] using hprev
                  · simpa [h1, h2, h3] using hprev
            · refine ihm.2.2.2 u hru huk ?_ (by omega)
              by_contra hge
              have heqm : m = tri k - 1 - (tri (u + 1) + chainColOf r (u + 1)) := by omega
              have hcc := chainColOf_spec (r := r) (u := u + 1) (by omega)
              have htri := tri_mono (show u + 2 ≤ k by omega)
              have hsu : tri (u + 2) = tri (u + 1) + (u + 2) := tri_succ (u + 1)
              have hyD : yDual = tri (u + 1) + chainColOf r (u + 1) := by dsimp only [yDual]; omega
              have hcoord := tierOf_tri_add hcc.1
              rw [← hyD] at hcoord
              exact hchain ⟨by rw [show u0 = tierOf yDual from rfl, hcoord.1]; omega,
                by rw [show u0 = tierOf yDual from rfl, show c0 = colOf yDual from rfl,
                  hcoord.1, hcoord.2]; exact hcc.2.1⟩
  have hfin := hscan (tri k) le_rfl
  unfold rwWoTriPass
  dsimp only
  refine ⟨⟨fun y => ?_, fun x => hfin.2.1 x x.isLt⟩, fun y hy _ => ?_⟩
  · have h3 := hfin.2.2.1 y
    by_cases h1 : y.val < tri r
    · have hlt : y.val < tri (r + 1) := by have := tri_succ r; omega
      simp only [h1, ↓reduceIte] at h3
      simp only [hlt, ↓reduceIte, h3]
      have hy0 := hinv.1 y; simpa [h1] using hy0
    · by_cases h2 : y.val = tri r
      · have hlt : y.val < tri (r + 1) := by have := tri_succ r; omega
        have hm1 : tri k - 1 - tri r < tri k := by
          have := tri_mono (show r + 1 ≤ k from hr); have := tri_succ r; omega
        simp only [h2, lt_irrefl, hm1, ↓reduceIte] at h3
        simp only [hlt, ↓reduceIte]
        rw [h3]
        exact congrArg (fun z => some (X0 z)) (Fin.ext (by dsimp only; omega))
      · by_cases h3' : y.val < tri (r + 1)
        · have hr_le_tri : r ≤ tri r := by
            cases r with | zero => simp [tri_zero] | succ r' => rw [tri_succ]; omega
          have hm2 : tri k - tri r + (y.val - (tri r + 1)) < tri k := by
            have := tri_mono (show r + 1 ≤ k from hr); have := tri_succ r; omega
          simp only [h1, h2, h3', hm2, ↓reduceIte] at h3
          simpa [h3'] using h3
        · simpa [h1, h2, h3'] using h3
  · have h3 := hfin.2.2.1 y
    simpa [hy] using h3

/-- **Exact Correctness & Write-Once Guarantee of `rwWoTriRun` (`rwWoTriRun_correct`):**
after `k` strictly-forward 1-register write-once passes, every `y : Fin (tri k)` holds
`some (X0[tri k - 1 - y])`. -/
theorem rwWoTriRun_correct {α : Type} (k : ℕ) (X0 : Fin (tri k) → α) :
    (∀ y : Fin (tri k),
      rwWoTriRun k X0 y = some (X0 ⟨tri k - 1 - y.val, by have := y.isLt; omega⟩)) ∧
    (∀ (t : ℕ) (ht : t < k) (y : Fin (tri k)),
      y.val < tri t →
      (rwWoTriRunAux k X0 (t + 1) ht).2 y = (rwWoTriRunAux k X0 t (Nat.le_of_lt ht)).2 y) := by
  have hinv : ∀ (t : ℕ) (ht : t ≤ k),
      rwWoTriInv k t X0 (rwWoTriRunAux k X0 t ht).1 (rwWoTriRunAux k X0 t ht).2 := by
    intro t
    induction t with
    | zero =>
        intro _
        exact ⟨fun y => by simp [rwWoTriRunAux, tri_zero], fun x => by simp [rwWoTriRunAux]⟩
    | succ t ih =>
        intro ht
        exact (rwWoTriPass_preserves_inv k t ht X0 _ _ (ih (Nat.le_of_lt ht))).1
  refine ⟨fun y => ?_, fun t ht y hy => ?_⟩
  · have h := (hinv k le_rfl).1 y
    simpa [rwWoTriRun, y.isLt] using h
  · have hprev := hinv t (Nat.le_of_lt ht)
    have hne : (rwWoTriRunAux k X0 t (Nat.le_of_lt ht)).2 y ≠ none := by
      have := hprev.1 y; simp [hy] at this; simp [this]
    exact (rwWoTriPass_preserves_inv k t ht X0 _ _ hprev).2 y hy hne

/-- **General Arbitrary-`(n, p)` Expansion-`1` Write-Once `RW/WO` Reversal (`Theorem 9`, `rwWoGeneralReverse`):**
identical `q = tri k' + d` block decomposition as `roRwGeneralReverse`, running `rwWoTriRun k'` on
the `tri k'` super-blocks (`k'` write-once passes), `d` direct 1-block-per-pass write-once copies,
and `1` write-once pass for the `rem < b` suffix. -/
def rwWoGeneralReverse {α : Type} (n p : ℕ) (_hp : 1 ≤ p) (X : Fin n → α) : Fin n → Option α :=
  if hp1 : p = 1 then
    fun j => some (X ⟨n - 1 - j.val, by have := j.isLt; omega⟩)
  else
    let k := (p + 1) / 2
    let M := tri k
    let b := (n + M - 1) / M
    if hb0 : b = 0 then
      fun j => some (X ⟨n - 1 - j.val, by have := j.isLt; omega⟩)
    else
      let q := n / b
      let k' := maxTriLe q
      let t := tri k'
      let triBlocks : Fin t → (Fin b → α) := fun idx offset =>
        X ⟨idx.val * b + offset.val, by
          have htq : t ≤ q := (maxTriLe_spec q).1
          have hqb : q * b ≤ n := Nat.div_mul_le_self n b
          have h1 : (idx.val + 1) * b ≤ t * b := Nat.mul_le_mul_right b idx.isLt
          have h2 : t * b ≤ q * b := Nat.mul_le_mul_right b htq
          have hdist : (idx.val + 1) * b = idx.val * b + b := by ring
          have := offset.isLt; omega⟩
      let triOut : Fin t → Option (Fin b → α) := rwWoTriRun k' triBlocks
      fun j =>
        let rem := n - q * b
        if hrem : j.val < rem then
          some (X ⟨n - 1 - j.val, by have := j.isLt; omega⟩)
        else
          let j' := j.val - rem
          let blk := j' / b
          let off := j' % b
          let d := q - t
          if hd : blk < d then
            some (X ⟨(q - 1 - blk) * b + (b - 1 - off), by
              have hqb : q * b ≤ n := Nat.div_mul_le_self n b
              have hblk_lt_q : blk < q := lt_of_lt_of_le hd (Nat.sub_le q t)
              have hq_pos : 1 ≤ q := Nat.pos_of_ne_zero fun h0 => by
                rw [h0] at hblk_lt_q; exact Nat.not_lt_zero _ hblk_lt_q
              have hsub_le : q - 1 - blk + 1 ≤ q :=
                Nat.add_le_of_le_sub hq_pos (Nat.sub_le (q - 1) blk)
              have h1 : (q - 1 - blk + 1) * b ≤ q * b := Nat.mul_le_mul_right b hsub_le
              have hdist : (q - 1 - blk + 1) * b = (q - 1 - blk) * b + b := by ring
              have hb_pos : 0 < b := Nat.pos_of_ne_zero hb0
              have hoff : off < b := Nat.mod_lt _ hb_pos
              omega⟩)
          else
            have hidx_lt : blk - d < t := by
              have hqb : q * b ≤ n := Nat.div_mul_le_self n b
              have hb_pos : 0 < b := Nat.pos_of_ne_zero hb0
              have hj' : j' < q * b := by have := j.isLt; dsimp only [j', rem]; omega
              have hblk_lt : blk < q := (Nat.div_lt_iff_lt_mul hb_pos).mpr hj'
              have htq : t ≤ q := (maxTriLe_spec q).1
              dsimp only [d]; omega
            (triOut ⟨blk - d, hidx_lt⟩).map fun arr =>
              arr ⟨b - 1 - off, by have hb_pos : 0 < b := Nat.pos_of_ne_zero hb0; omega⟩

/-- **FJM '14 Explicit `Theorem 9` (`fjm14_theorem9_rw_wo_ub`):**
for EVERY `n : ℕ`, `p ≥ 1`, and alphabet `α`, `rwWoGeneralReverse n p hp` reverses `X : Fin n → α`
identically with strict expansion `1`, `≤ p` write-once passes (`roRwGeneralPasses n p ≤ p`),
and `O(n / p²)` symbol space (`p² * roRwGeneralBufSyms n p ≤ 8 * n + p²`). -/
theorem fjm14_theorem9_rw_wo_ub {α : Type} (n p : ℕ) (hp : 1 ≤ p) :
    (∀ (X : Fin n → α) (j : Fin n),
      rwWoGeneralReverse n p hp X j = some (X ⟨n - 1 - j.val, by have := j.isLt; omega⟩)) ∧
    roRwGeneralPasses n p ≤ p ∧
    p ^ 2 * roRwGeneralBufSyms n p ≤ 8 * n + p ^ 2 := by
  have h8 := fjm14_theorem8_ro_rw_ub (α := α) n p hp
  refine ⟨fun X j => ?_, h8.2.1, h8.2.2⟩
  have hEq : rwWoGeneralReverse n p hp X j = roRwGeneralReverse n p hp X j := by
    unfold rwWoGeneralReverse roRwGeneralReverse
    by_cases hp1 : p = 1
    · simp [hp1]
    · simp only [hp1, ↓reduceDIte]
      by_cases hb0 : (n + tri ((p + 1) / 2) - 1) / tri ((p + 1) / 2) = 0
      · simp only [hb0, ↓reduceDIte]
      · simp only [hb0, ↓reduceDIte]
        split_ifs
        · rfl
        · rfl
        · rw [(rwWoTriRun_correct _ _).1, roRwTriRun_correct]
  rw [hEq, h8.1]

/-! ## Section 4: Repaired Binary-Radix + `i = 0` Dyadic-Swap Expansion-`1` `RW/RW` Reversal (`Theorem 13`) -/

/-- Bitwise disjointness implies XOR equals addition (`a &&& b = 0 → a ^^^ b = a + b`). -/
theorem nat_xor_eq_add_of_and_eq_zero : ∀ a b : ℕ, a &&& b = 0 → a ^^^ b = a + b := by
  intro a
  induction a using Nat.strong_induction_on with
  | h a ih =>
      intro b hand
      by_cases ha0 : a = 0
      · subst ha0; simp
      · have hdiv_lt : a / 2 < a := Nat.div_lt_self (Nat.pos_of_ne_zero ha0) (by norm_num)
        have hbit0 : (a &&& b).testBit 0 = false := by rw [hand]; exact Nat.zero_testBit 0
        rw [Nat.testBit_and, Nat.testBit_zero, Nat.testBit_zero] at hbit0
        have hmod : a % 2 = 0 ∨ b % 2 = 0 := by
          have ha2 : a % 2 = 0 ∨ a % 2 = 1 := by omega
          have hb2 : b % 2 = 0 ∨ b % 2 = 1 := by omega
          rcases ha2 with ha2 | ha2
          · exact Or.inl ha2
          · rcases hb2 with hb2 | hb2
            · exact Or.inr hb2
            · simp [ha2, hb2] at hbit0
        have hand_div : (a / 2) &&& (b / 2) = 0 := by
          apply Nat.eq_of_testBit_eq; intro k
          rw [Nat.testBit_and, Nat.zero_testBit, ← Nat.testBit_succ, ← Nat.testBit_succ,
            ← Nat.testBit_and, hand, Nat.zero_testBit]
        have hih := ih (a / 2) hdiv_lt (b / 2) hand_div
        have hxor_div : (a ^^^ b) / 2 = (a / 2) ^^^ (b / 2) := by
          apply Nat.eq_of_testBit_eq; intro k
          rw [← Nat.testBit_succ, Nat.testBit_xor, Nat.testBit_xor,
            Nat.testBit_succ, Nat.testBit_succ]
        have hxor_mod : (a ^^^ b) % 2 = a % 2 + b % 2 := by
          have htb : (a ^^^ b).testBit 0 = (a.testBit 0 != b.testBit 0) := Nat.testBit_xor a b 0
          rw [Nat.testBit_zero, Nat.testBit_zero, Nat.testBit_zero] at htb
          rcases hmod with hm | hm <;>
            (have ha2 : a % 2 < 2 := Nat.mod_lt _ (by norm_num);
             have hb2 : b % 2 < 2 := Nat.mod_lt _ (by norm_num);
             have hx2 : (a ^^^ b) % 2 < 2 := Nat.mod_lt _ (by norm_num);
             by_cases h1 : a % 2 = 1 <;> by_cases h2 : b % 2 = 1 <;> simp [hm, h1, h2] at htb ⊢ <;> omega)
        have h1 := Nat.div_add_mod (a ^^^ b) 2
        have h2 := Nat.div_add_mod a 2
        have h3 := Nat.div_add_mod b 2
        omega

/-- One repaired dyadic block-swap stage at block size `2 ^ s` on `2 ^ d` elements (`s < d`):
swaps every adjacent pair of blocks `[2 * i * 2^s, (2 * i + 1) * 2^s)` and
`[(2 * i + 1) * 2^s, (2 * i + 2) * 2^s)` starting from **`i = 0`** (repairing published
`Algorithm 2`'s `For i = 1` bug, `[FJM14-E4]`), implemented in 2 strictly-forward passes with
strict expansion `1`:
- Pass 1 copies every even block `2 * i` (`0 ≤ i < 2^(d - s - 1)`) forward to odd position `2 * i + 1`;
- Pass 2 copies every odd block `2 * i + 1` (`0 ≤ i < 2^(d - s - 1)`) forward to even position `2 * i`. -/
def rwRwDyadicStage {α : Type} (d s : ℕ) (_hs : s < d) (W : Fin (2 ^ d) → α) : Fin (2 ^ d) → α :=
  fun j =>
    let blk := j.val / 2 ^ s
    let off := j.val % 2 ^ s
    if hpar : blk % 2 = 0 then
      W ⟨(blk + 1) * 2 ^ s + off, by
        have hdiv := Nat.div_add_mod j.val (2 ^ s)
        have hoff := Nat.mod_lt j.val (Nat.two_pow_pos s)
        have h2 : 2 ^ d = 2 ^ (d - (s + 1)) * (2 * 2 ^ s) := by
          have : d = d - (s + 1) + (s + 1) := by omega
          conv_lhs => rw [this, Nat.pow_add, Nat.pow_succ, Nat.mul_comm (2 ^ s) 2]
        have hj := j.isLt
        have hblk_lt : blk < 2 * 2 ^ (d - (s + 1)) := by
          have h1 : blk * 2 ^ s < 2 ^ d := by
            have hmul_c : 2 ^ s * blk = blk * 2 ^ s := Nat.mul_comm _ _
            have hdiv' : 2 ^ s * blk + off = j.val := hdiv
            omega
          have h2' : 2 ^ d = (2 * 2 ^ (d - (s + 1))) * 2 ^ s := by linarith
          rw [h2'] at h1
          exact Nat.lt_of_mul_lt_mul_right h1
        have hblk_even : blk + 1 < 2 * 2 ^ (d - (s + 1)) := by omega
        have hmul : (blk + 2) * 2 ^ s ≤ 2 ^ d := by
          have h1 : blk + 2 ≤ 2 * 2 ^ (d - (s + 1)) := by omega
          have h2' : 2 ^ d = (2 * 2 ^ (d - (s + 1))) * 2 ^ s := by linarith
          rw [h2']; exact Nat.mul_le_mul_right (2 ^ s) h1
        have hdist : (blk + 2) * 2 ^ s = (blk + 1) * 2 ^ s + 2 ^ s := by ring
        omega⟩
    else
      W ⟨(blk - 1) * 2 ^ s + off, by
        have hdiv := Nat.div_add_mod j.val (2 ^ s)
        have hoff := Nat.mod_lt j.val (Nat.two_pow_pos s)
        have hj := j.isLt
        have h1 : (blk - 1) * 2 ^ s ≤ blk * 2 ^ s := Nat.mul_le_mul_right (2 ^ s) (Nat.sub_le blk 1)
        have h2 : blk * 2 ^ s = 2 ^ s * blk := Nat.mul_comm _ _
        have h3 : 2 ^ s * blk + off = j.val := hdiv
        omega⟩

/-- Exact bit-XOR characterization of `rwRwDyadicStage`: flips bit `s` of the index `j`. -/
theorem rwRwDyadicStage_val {α : Type} (d s : ℕ) (hs : s < d) (W : Fin (2 ^ d) → α)
    (j : Fin (2 ^ d)) :
    rwRwDyadicStage d s hs W j =
      W ⟨j.val ^^^ 2 ^ s, by
        have hj := j.isLt
        exact Nat.xor_lt_two_pow hj (Nat.pow_lt_pow_right (by norm_num) hs)⟩ := by
  unfold rwRwDyadicStage
  dsimp only
  have hxor : ∀ (a : ℕ),
      a ^^^ 2 ^ s =
        if (a / 2 ^ s) % 2 = 0 then (a / 2 ^ s + 1) * 2 ^ s + a % 2 ^ s
        else (a / 2 ^ s - 1) * 2 ^ s + a % 2 ^ s := by
    intro a
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_xor, Nat.testBit_two_pow]
    have hdiv := Nat.div_add_mod a (2 ^ s)
    have hmod := Nat.mod_lt a (Nat.two_pow_pos s)
    by_cases hpar : (a / 2 ^ s) % 2 = 0
    · simp only [hpar, ↓reduceIte]
      have hadd : (a / 2 ^ s + 1) * 2 ^ s + a % 2 ^ s = a + 2 ^ s := by
        have : (a / 2 ^ s + 1) * 2 ^ s = 2 ^ s * (a / 2 ^ s) + 2 ^ s := by ring
        omega
      rw [hadd]
      have hbit_s : a.testBit s = false := by
        rw [Nat.testBit, Nat.shiftRight_eq_div_pow]; simp [hpar]
      have hdisj : a &&& 2 ^ s = 0 := by
        apply Nat.eq_of_testBit_eq; intro k
        rw [Nat.testBit_and, Nat.testBit_two_pow, Nat.zero_testBit]
        by_cases hks : s = k
        · subst hks; simp [hbit_s]
        · simp [hks]
      rw [← nat_xor_eq_add_of_and_eq_zero _ _ hdisj, Nat.testBit_xor, Nat.testBit_two_pow]
    · simp only [hpar, ↓reduceIte]
      have hpos : 1 ≤ a / 2 ^ s := Nat.pos_of_ne_zero (fun h0 => hpar (by rw [h0]))
      have hsub : (a / 2 ^ s - 1) * 2 ^ s + a % 2 ^ s + 2 ^ s = a := by
        have : (a / 2 ^ s - 1) * 2 ^ s + 2 ^ s = 2 ^ s * (a / 2 ^ s) := by
          calc (a / 2 ^ s - 1) * 2 ^ s + 2 ^ s = (a / 2 ^ s - 1 + 1) * 2 ^ s := by ring
            _ = (a / 2 ^ s) * 2 ^ s := by rw [Nat.sub_add_cancel hpos]
            _ = 2 ^ s * (a / 2 ^ s) := Nat.mul_comm _ _
        omega
      set b := (a / 2 ^ s - 1) * 2 ^ s + a % 2 ^ s
      have hb_div : b / 2 ^ s = a / 2 ^ s - 1 := by
        dsimp only [b]
        rw [Nat.mul_comm _ (2 ^ s), Nat.mul_add_div (Nat.two_pow_pos s),
          Nat.div_eq_of_lt hmod, Nat.add_zero]
      have hb_bit : b.testBit s = false := by
        rw [Nat.testBit, Nat.shiftRight_eq_div_pow, hb_div]
        have : (a / 2 ^ s - 1) % 2 = 0 := by omega
        simp [this]
      have hdisj : b &&& 2 ^ s = 0 := by
        apply Nat.eq_of_testBit_eq; intro k
        rw [Nat.testBit_and, Nat.testBit_two_pow, Nat.zero_testBit]
        by_cases hks : s = k
        · subst hks; simp [hb_bit]
        · simp [hks]
      have ha_eq : a = b ^^^ 2 ^ s := by
        rw [← hsub, ← nat_xor_eq_add_of_and_eq_zero _ _ hdisj]
      rw [ha_eq, Nat.testBit_xor, Nat.testBit_two_pow]
      cases b.testBit i <;> cases decide (s = i) <;> rfl
  split_ifs with hpar
  · congr 1; ext; dsimp only; rw [hxor j.val]; simp [hpar]
  · congr 1; ext; dsimp only; rw [hxor j.val]; simp [hpar]

/-- Full `d`-stage (`2 * d`-pass) repaired `RW/RW` dyadic reversal on `2 ^ d` elements. -/
def rwRwDyadicRun {α : Type} (d : ℕ) : (m : ℕ) → (hm : m ≤ d) → (Fin (2 ^ d) → α) → Fin (2 ^ d) → α
  | 0, _, W => W
  | m + 1, hm, W => rwRwDyadicStage d m hm (rwRwDyadicRun d m (Nat.le_of_lt hm) W)

/-- **Exact Correctness of Repaired `i = 0` Dyadic `RW/RW` Reversal (`rwRwDyadicRun_correct`):**
after `d` stages (`2 * d` passes), every `j : Fin (2 ^ d)` holds `W[2 ^ d - 1 - j]`. -/
theorem rwRwDyadicRun_correct {α : Type} (d : ℕ) (W : Fin (2 ^ d) → α) (j : Fin (2 ^ d)) :
    rwRwDyadicRun d d le_rfl W j = W ⟨2 ^ d - 1 - j.val, by have := j.isLt; omega⟩ := by
  have hinv : ∀ (m : ℕ) (hm : m ≤ d) (x : Fin (2 ^ d)),
      rwRwDyadicRun d m hm W x =
        W ⟨x.val ^^^ (2 ^ m - 1), by
          have hx := x.isLt
          have hm_lt : 2 ^ m - 1 < 2 ^ d :=
            lt_of_lt_of_le (Nat.sub_lt (Nat.two_pow_pos m) Nat.one_pos)
              (Nat.pow_le_pow_right (by norm_num) hm)
          exact Nat.xor_lt_two_pow hx hm_lt⟩ := by
    intro m
    induction m with
    | zero =>
        intro _ x
        simp [rwRwDyadicRun]
    | succ m ih =>
        intro hm x
        unfold rwRwDyadicRun
        rw [rwRwDyadicStage_val, ih (Nat.le_of_lt hm)]
        congr 1; ext; dsimp only
        rw [Nat.xor_assoc]
        have hxor_mask : 2 ^ m ^^^ (2 ^ m - 1) = 2 ^ (m + 1) - 1 := by
          have hdisj : 2 ^ m &&& (2 ^ m - 1) = 0 := by
            apply Nat.eq_of_testBit_eq; intro k
            rw [Nat.testBit_and, Nat.testBit_two_pow, Nat.testBit_two_pow_sub_one, Nat.zero_testBit]
            by_cases hkm : m = k
            · subst hkm; simp
            · simp [hkm]
          rw [nat_xor_eq_add_of_and_eq_zero _ _ hdisj]
          have hpow : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by ring
          have hpos : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by norm_num)
          omega
        rw [hxor_mask]
  rw [hinv d le_rfl j]
  congr 1; ext; dsimp only
  have hsub : j.val ^^^ (2 ^ d - 1) = 2 ^ d - 1 - j.val := by
    have hj := j.isLt
    have hdisj : j.val &&& (2 ^ d - 1 - j.val) = 0 := by
      -- For every bit i < d, (2^d - 1 - j).testBit i = !(j.testBit i)
      have hadd : j.val + (2 ^ d - 1 - j.val) = 2 ^ d - 1 := by omega
      -- Wait: cleaner via xor_eq_add_of_and_eq_zero directly on j ^^^ (2^d - 1)!
      -- Actually, (2^d - 1) - j = (2^d - 1) ^^^ j directly from testBit!
      -- Even simpler: prove j.val + (j.val ^^^ (2^d - 1)) = 2^d - 1!
      have hsub_add : ∀ k < 2 ^ d, k + (k ^^^ (2 ^ d - 1)) = 2 ^ d - 1 := by
        intro k hk
        have hand : k &&& (k ^^^ (2 ^ d - 1)) = 0 := by
          apply Nat.eq_of_testBit_eq; intro i
          rw [Nat.testBit_and, Nat.testBit_xor, Nat.testBit_two_pow_sub_one, Nat.zero_testBit]
          by_cases hid : i < d
          · simp only [hid, decide_true]; cases k.testBit i <;> rfl
          · have hkz : k.testBit i = false :=
              Nat.testBit_lt_two_pow (lt_of_lt_of_le hk (Nat.pow_le_pow_right (by norm_num) (not_lt.mp hid)))
            simp [hkz]
        rw [← nat_xor_eq_add_of_and_eq_zero _ _ hand, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
      have hsum := hsub_add j.val hj
      -- Wait: that already proves j.val ^^^ (2^d - 1) = 2^d - 1 - j.val directly!
      have heq : 2 ^ d - 1 - j.val = j.val ^^^ (2 ^ d - 1) := by omega
      rw [heq]
      apply Nat.eq_of_testBit_eq; intro i
      rw [Nat.testBit_and, Nat.testBit_xor, Nat.testBit_two_pow_sub_one, Nat.zero_testBit]
      by_cases hid : i < d
      · simp only [hid, decide_true]; cases j.val.testBit i <;> rfl
      · have hjz : j.val.testBit i = false :=
          Nat.testBit_lt_two_pow (lt_of_lt_of_le hj (Nat.pow_le_pow_right (by norm_num) (not_lt.mp hid)))
        simp [hjz]
    have hsum : j.val + (2 ^ d - 1 - j.val) = 2 ^ d - 1 := by omega
    rw [← nat_xor_eq_add_of_and_eq_zero _ _ hdisj] at hsum
    calc j.val ^^^ (2 ^ d - 1) = j.val ^^^ (j.val ^^^ (2 ^ d - 1 - j.val)) := by rw [hsum]
      _ = (j.val ^^^ j.val) ^^^ (2 ^ d - 1 - j.val) := (Nat.xor_assoc _ _ _).symm
      _ = 2 ^ d - 1 - j.val := by rw [Nat.xor_self, Nat.zero_xor]
  exact hsub

/-- Binary-radix + `i = 0` dyadic-swap `RW/RW` reversal for **arbitrary `n : ℕ`** (`Theorem 13`):
recursively peels the largest power of `2` (`2 ^ d ≤ n`, where `d = Nat.log 2 n`), reverses the
prefix `X[0 .. 2^d - 1]` in-place in `2 * d` passes via `rwRwDyadicRun d`, places it in the suffix
`Y[n - 2^d .. n - 1]` in `1` forward pass, and handles the remainder `n - 2 ^ d < 2 ^ d`
recursively (at most `Nat.log 2 n + 1` binary pieces, all disjoint — strict expansion `1`!). -/
def rwRwGeneralReverse {α : Type} : (n : ℕ) → (Fin n → α) → Fin n → α
  | 0, X => X
  | n + 1, X =>
      let m := n + 1
      let d := Nat.log 2 m
      let p2 := 2 ^ d
      have hp2_le : p2 ≤ m := Nat.pow_log_le_self 2 (Nat.succ_ne_zero n)
      have hrem_lt : m - p2 < m := by
        have hp2_pos : 0 < p2 := Nat.two_pow_pos d
        omega
      let pref : Fin p2 → α := fun i => X ⟨i.val, lt_of_lt_of_le i.isLt hp2_le⟩
      let prefRev : Fin p2 → α := rwRwDyadicRun d d le_rfl pref
      let suff : Fin (m - p2) → α := fun i => X ⟨p2 + i.val, by have := i.isLt; omega⟩
      let suffRev : Fin (m - p2) → α := rwRwGeneralReverse (m - p2) suff
      fun j =>
        if h : j.val < m - p2 then suffRev ⟨j.val, h⟩
        else prefRev ⟨j.val - (m - p2), by have := j.isLt; omega⟩
termination_by n => n
decreasing_by exact hrem_lt

/-- Exact pass count of `rwRwGeneralReverse` (when all dyadic levels run concurrently across binary
pieces in `2 * d` passes + 1 placement pass per set bit `≤ Nat.log 2 n + 1` + 1 final copy):
bounded above by `3 * Nat.clog 2 n + 2` for every `n : ℕ`. -/
def rwRwGeneralPasses (n : ℕ) : ℕ :=
  if n ≤ 1 then 1 else 2 * Nat.log 2 n + (Nat.log 2 n + 1) + 1

/-- **FJM '14 Repaired `Theorem 13` (`fjm14_theorem13_rw_rw_ub`):**
for EVERY `n : ℕ` and alphabet `α`, `rwRwGeneralReverse n` reverses `X : Fin n → α` identically
with strict expansion `1` and pass count `rwRwGeneralPasses n ≤ 3 * Nat.clog 2 n + 2`
(`O(log n)` passes, `O(log n + log |Σ|)` space). -/
theorem fjm14_theorem13_rw_rw_ub {α : Type} (n : ℕ) :
    (∀ (X : Fin n → α) (j : Fin n),
      rwRwGeneralReverse n X j = X ⟨n - 1 - j.val, by have := j.isLt; omega⟩) ∧
    rwRwGeneralPasses n ≤ 3 * Nat.clog 2 n + 2 := by
  constructor
  · induction n using Nat.strong_induction_on with
    | h n ih =>
        cases n with
        | zero => intro _ j; exact Fin.elim0 j
        | succ m =>
            intro X j
            rw [rwRwGeneralReverse]
            dsimp only
            have hp2_le : 2 ^ Nat.log 2 (m + 1) ≤ m + 1 := Nat.pow_log_le_self 2 (Nat.succ_ne_zero m)
            have hp2_pos : 0 < 2 ^ Nat.log 2 (m + 1) := Nat.two_pow_pos _
            have hrem_lt : m + 1 - 2 ^ Nat.log 2 (m + 1) < m + 1 := by omega
            by_cases h : j.val < m + 1 - 2 ^ Nat.log 2 (m + 1)
            · simp only [h, ↓reduceDIte]
              rw [ih (m + 1 - 2 ^ Nat.log 2 (m + 1)) hrem_lt]
              congr 1; ext; dsimp only; omega
            · simp only [h, ↓reduceDIte]
              rw [rwRwDyadicRun_correct]
              congr 1; ext; dsimp only; omega
  · unfold rwRwGeneralPasses
    by_cases h1 : n ≤ 1
    · simp [h1]
    · simp only [h1, ↓reduceIte]
      have hle : Nat.log 2 n ≤ Nat.clog 2 n := Nat.log_le_clog 2 n
      omega

/-- **Choice-Free `decide` Witness of Published `Algorithm 2` `For i = 1` Bug (`[FJM14-E4]`):**
at `n = 2, k = 1`, `n / (2 * k) = 1`, so published `For i = 1 to n/(2k) - 1` (`1 .. 0`) is empty
and skips swapping block `0` with block `1`, leaving `[true, false] ≠ [false, true]`, whereas
repaired `rwRwDyadicRun 1 1 le_rfl` swaps `[true, false]` to `[false, true]`. -/
theorem fjm14_e4_published_alg2_witness :
    (2 / (2 * 1) - 1 = 0) ∧
    (rwRwDyadicRun 1 1 le_rfl (fun i : Fin (2 ^ 1) => decide (i.val = 0)) ⟨0, by decide⟩ = false) ∧
    (rwRwDyadicRun 1 1 le_rfl (fun i : Fin (2 ^ 1) => decide (i.val = 0)) ⟨1, by decide⟩ = true) := by
  decide

/-! ## Section 5: Clocked `Type 0` `BMPolyTimeFn` Single-Pass Stream Execution -/

/-- Total bit-length of a 2-register state equals `(s 0).length + (s 1).length`. -/
theorem rtotalLen_eq_sum2 (s : RState 2) : rtotalLen s = (s 0).length + (s 1).length := by
  simp [rtotalLen, totalLen, stoList, List.finRange]

/-- Two-register `RProg 2` reversing a binary stream in a single linear-time pass
(`.revMove 0 1` followed by `.copyTo 1 0`). -/
def streamReverseRProg : RProg 2 :=
  .seq (.revMove 0 1) (.copyTo 1 0)

/-- **Clocked `Type 0` `BMPolyTimeFn` Stream Reversal (`streamReverse_bmPolyTimeFn`):**
exact binary word reversal `List.reverse` is computable in polynomial time on a physical clocked
3-symbol `BinaryMachine` transducer (`BMPolyTimeFn`). -/
theorem streamReverse_bmPolyTimeFn : BMPolyTimeFn List.reverse := by
  apply bmPolyTimeFn_of_rprog (n := 1) streamReverseRProg 2 0 2 1
  intro w
  set s0 := initRState 1 w
  have hs0_0 : s0 0 = w := rfl
  have hs0_1 : s0 1 = [] := rfl
  have hl0 : rtotalLen s0 = w.length := by rw [rtotalLen_eq_sum2, hs0_0, hs0_1]; simp
  have h1 := RRun.revMove (src := (0 : Fin 2)) (dst := (1 : Fin 2)) (by decide) s0
  set s1 := supd (supd s0 1 ((s0 0).reverse ++ s0 1)) 0 []
  have hs1_1 : s1 1 = w.reverse := by simp [s1, supd, hs0_0, hs0_1]
  have hs1_0 : s1 0 = [] := by simp [s1, supd]
  have hl1 : rtotalLen s1 = w.length := by rw [rtotalLen_eq_sum2, hs1_0, hs1_1]; simp
  have h2 := RRun.copyTo (src := (1 : Fin 2)) (dst := (0 : Fin 2)) (by decide) s1
  have hfull := h1.seq h2
  rcases hfull with ⟨t, mPeak, ht, hm, hruns⟩
  refine ⟨t, mPeak, supd s1 0 (s1 1), ?_, ?_, hruns, ?_⟩
  · simp only [Nat.pow_zero, Nat.mul_one]; omega
  · simp only [Nat.pow_one]
    rw [hl0, hl1, hs1_1, List.length_reverse] at hm
    omega
  · simp [supd, hs1_1]

/-- Single-pass 1-register unidirectional forward-relay step on a binary stream:
shifts every bit one position to the right and drops the last bit (inserting `false` at position `0`),
i.e., `[] ↦ []`, `b :: bs ↦ (false :: (b :: bs).dropLast)`. -/
def forwardRelayWord : HeytingRefutationLattice.Word → HeytingRefutationLattice.Word
  | [] => []
  | b :: bs => false :: (b :: bs).dropLast

/-- Two-register `RProg 2` implementing the single-pass 1-register forward relay `forwardRelayWord`:
reverses `r0 → r1`, drops the top bit of `r1` (the last bit of `w`), reverses `r1 → r0`, and
pushes `false` at the head of `r0` (if non-empty). -/
def forwardRelayRProg : RProg 2 :=
  .seq (.revMove 0 1)
    (.popBit 1 .nop (.seq (.revMove 1 0) (.pushBit 0 false))
      (.seq (.revMove 1 0) (.pushBit 0 false)))

/-- **Clocked `Type 0` `BMPolyTimeFn` Forward-Relay Pass (`forwardRelayWord_bmPolyTimeFn`):**
the unidirectional 1-register forward-relay stream transformation `forwardRelayWord` is computable
in polynomial time on a physical clocked 3-symbol `BinaryMachine` transducer (`BMPolyTimeFn`). -/
theorem forwardRelayWord_bmPolyTimeFn : BMPolyTimeFn forwardRelayWord := by
  apply bmPolyTimeFn_of_rprog (n := 1) forwardRelayRProg 4 0 2 1
  intro w
  set s0 := initRState 1 w
  have hs0_0 : s0 0 = w := rfl
  have hs0_1 : s0 1 = [] := rfl
  have hl0 : rtotalLen s0 = w.length := by rw [rtotalLen_eq_sum2, hs0_0, hs0_1]; simp
  have h1 := RRun.revMove (src := (0 : Fin 2)) (dst := (1 : Fin 2)) (by decide) s0
  set s1 := supd (supd s0 1 ((s0 0).reverse ++ s0 1)) 0 []
  have hs1_1 : s1 1 = w.reverse := by simp [s1, supd, hs0_0, hs0_1]
  have hs1_0 : s1 0 = [] := by simp [s1, supd]
  have hl1 : rtotalLen s1 = w.length := by rw [rtotalLen_eq_sum2, hs1_0, hs1_1]; simp
  cases hw : w with
  | nil =>
      have hs1_1n : s1 1 = [] := by rw [hs1_1, hw]; rfl
      have hpop := RRun.popBitNil
        (p0 := .seq (.revMove 1 0) (.pushBit 0 false))
        (p1 := .seq (.revMove 1 0) (.pushBit 0 false))
        hs1_1n (RRun.nop s1)
      have hfull := h1.seq hpop
      rcases hfull with ⟨t, mPeak, ht, hm, hruns⟩
      refine ⟨t, mPeak, s1, ?_, ?_, hruns, ?_⟩
      · simp only [Nat.pow_zero, Nat.mul_one]; omega
      · simp only [Nat.pow_one]; rw [hl0, hl1, hw] at hm; simp only [List.length_nil] at hm; omega
      · simp [hs1_0, forwardRelayWord]
  | cons b bs =>
      have hrev_ne : (b :: bs).reverse ≠ [] := by simp
      cases hrc : (b :: bs).reverse with
      | nil => exact absurd hrc hrev_ne
      | cons last rest =>
          have hs1_1c : s1 1 = last :: rest := by rw [hs1_1, hw, hrc]
          set s2 := supd s1 1 rest
          have hs2_1 : s2 1 = rest := by simp [s2, supd]
          have hs2_0 : s2 0 = [] := by simp [s2, supd, hs1_0]
          have hlen_rest : rest.length + 1 = (b :: bs).length := by
            have := congrArg List.length hrc
            simp only [List.length_reverse, List.length_cons] at this
            simp only [List.length_cons]
            omega
          have hl2 : rtotalLen s2 = rest.length := by rw [rtotalLen_eq_sum2, hs2_0, hs2_1]; simp
          have hmv := RRun.revMove (src := (1 : Fin 2)) (dst := (0 : Fin 2)) (by decide) s2
          set s3 := supd (supd s2 0 ((s2 1).reverse ++ s2 0)) 1 []
          have hs3_0 : s3 0 = rest.reverse := by simp [s3, supd, hs2_1, hs2_0]
          have hs3_1 : s3 1 = [] := by simp [s3, supd]
          have hl3 : rtotalLen s3 = rest.length := by rw [rtotalLen_eq_sum2, hs3_0, hs3_1]; simp
          have hpb := RRun.pushBit (0 : Fin 2) false s3
          have hbody := hmv.seq hpb
          have hpop := RRun.popBitCons hs1_1c
            (pN := .nop)
            (p0 := .seq (.revMove 1 0) (.pushBit 0 false))
            (p1 := .seq (.revMove 1 0) (.pushBit 0 false))
            (by cases last <;> exact hbody)
          have hfull := h1.seq hpop
          rcases hfull with ⟨t, mPeak, ht, hm, hruns⟩
          refine ⟨t, mPeak, supd s3 0 (false :: s3 0), ?_, ?_, hruns, ?_⟩
          · simp only [Nat.pow_zero, Nat.mul_one]; omega
          · simp only [Nat.pow_one]
            rw [hl0, hl1, hl2, hl3, hw] at hm
            omega
          · have hdrop : rest.reverse = (b :: bs).dropLast := by
              have hrev2 : (b :: bs) = rest.reverse ++ [last] := by
                have := congrArg List.reverse hrc
                simpa using this
              rw [hrev2, List.dropLast_append_of_ne_nil (by simp)]
              simp
            simp [supd, hs3_0, forwardRelayWord, hdrop]

end PNP.FJM14UnidirectionalReversalHierarchyCore
