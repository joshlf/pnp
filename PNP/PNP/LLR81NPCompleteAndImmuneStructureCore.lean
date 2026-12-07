/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.LLR81SplittabilityAndDensityCore

/-!
# Landweber–Lipton–Robertson (1981): Gap-Thinning Density, `NP`-Completeness & `P`-Immunity

This module develops the low-density gap-thinning theorem, `P`-paddability obstructions,
concrete `NP`-completeness, and `P`-immunity separation consequences of:

> Lawrence H. Landweber, Richard J. Lipton, and Edward L. Robertson,
> *"On the structure of sets in NP and other complexity classes"*,
> *Theoretical Computer Science* **15**(2):181–200 (1981),
> `doi:10.1016/0304-3975(81)90069-4`.

## Main Components

1. **Effective 3-Phase Gap-Thinning Engine (`Section 1`):**
   - `ComputesNatBits`, `UnboundedMonotone`, `LLR81ThinState`, `llr81ThinStep`, `llr81ThinState`,
     and `llr81ThinFilter` with polynomial-time decidability (`llr81ThinFilter_inP`).
   - **Flagship Theorem 3 (`llr81_low_density_nonP_gap_split`):** For every recursive `A ∉ InP`
     and every computable monotone unbounded density schedule `f`, constructs `G ∈ InP` such
     that `A ∩ G ∉ InP`, `A \ G ∉ InP`, `A ∈ InNP → A ∩ G, A \ G ∈ InNP \ InP`, and for every
     `M : Nat` there is a zero-gap `(a, b]` with `M ≤ a < b`, `(A ∩ G) x = false` on `(a, b]`,
     and `census (A ∩ G) b ≤ census G b ≤ f b`.
   - Concrete logarithmic schedule `logDensitySchedule n := Nat.log 2 (n + 2)` (`logScheduleProg`,
     `llr81_log_sparse_interval_np_nonP`) yielding infinitely many `O(log n)`-sparse checkpoints
     in `NP \ P` whenever `P ≠ NP`.
2. **`P`-Paddability, Universal `NP`-Completeness, and `P`-Immunity (`Section 2`):**
   - `IsPPaddable`, cylinder `cyl`, `IsNPComplete`, and concrete universal `NP`-complete language
     `npUniversalLang` (`npUniversalLang_isNPComplete`, `cyl_npUniversalLang_complete_and_paddable`).
   - **Flagship Theorem 4 (`llr81_paddable_has_infinite_p_subset`, `llr81_paddable_not_p_immune`,
     `llr81_no_p_immune_paddable_np_complete`, `llr81_p_immune_in_NP_implies_P_ne_NP`):**
     Every nonempty `P`-paddable set contains an infinite `InP` subset (`¬ IsPImmune`) and is
     non-sparse (`¬ IsSparse`); hence no `P`-immune language is paddably `NP`-complete, and
     existence of any `P`-immune language in `NP` unconditionally implies `P ≠ NP`.
   - Unconditional recursive non-`P` diagonal witness `diagNonPLang` and `diagNonPLangNonEmpty`
     giving an unconditional `PSplittable`, `P`-paddable, non-`P`-immune language
     `cyl diagNonPLangNonEmpty`.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace PNP.LLR81NPCompleteAndImmuneStructureCore

open PNP.LLR81SplittabilityAndDensityCore

/-! ## Section 1: Effective 3-Phase Gap-Thinning Engine (`llr81ThinFilter`) -/

/-- Program `pF` totally computes the binary representation `natToBits (f m)` on `unary m`. -/
def ComputesNatBits (pF : LLRProg) (f : Nat → Nat) : Prop :=
  ∀ m : Nat, ∃ F s, evalProg F pF (unary m) = some (natToBits (f m), s)

/-- Monotone nondecreasing and unbounded natural-number density schedule `f : Nat → Nat`. -/
def UnboundedMonotone (f : Nat → Nat) : Prop :=
  (∀ a b : Nat, a ≤ b → f a ≤ f b) ∧ ∀ M : Nat, ∃ N : Nat, ∀ n ≥ N, M ≤ f n

/-- 3-phase delayed-diagonalization state for low-density gap thinning:
- `phase = 0` (ON): `G x = true`, searching for a witness `w` separating `A ∩ G` from `clockedP e`.
- `phase = 1` (GAP): `G x = false`, waiting until `f(m) ≥ 2 ^ (lastOnEnd + 1)` at some `m ≤ tick`.
- `phase = 2` (OFF): `G x = false`, searching for a witness `w` separating `A \ G` from `clockedP e`. -/
structure LLR81ThinState where
  -- Current clocked `P`-machine index `e`.
  e : Nat
  -- Current phase within index `e`: `0` (ON), `1` (GAP), or `2` (OFF).
  phase : Nat
  -- First input length belonging to the current `(e, phase)` block.
  mStart : Nat
  -- Last input length at which `G` was active (`phase = 0`) before the current gap.
  lastOnEnd : Nat
  -- Candidate scan counter within the current phase.
  testIdx : Nat
  -- Current lookback tick (`0, 1, ..., n`).
  tick : Nat
  deriving DecidableEq, Repr

/-- Monotone stage rank `3 * s.e + s.phase` of an `LLR81ThinState`. -/
def thinRank (s : LLR81ThinState) : Nat := 3 * s.e + s.phase

/-- Pack an `LLR81ThinState` into a single `Word` using unary fields and nested `pairWord`. -/
def packThinState (s : LLR81ThinState) : Word :=
  pairWord (unary s.e)
    (pairWord (unary s.phase)
      (pairWord (unary s.mStart)
        (pairWord (unary s.lastOnEnd)
          (pairWord (unary s.testIdx) (unary s.tick)))))

/-- Exact bit-length of `packThinState s`. -/
theorem packThinState_length (s : LLR81ThinState) :
    (packThinState s).length =
      2 * s.e + 2 * s.phase + 2 * s.mStart + 2 * s.lastOnEnd + 2 * s.testIdx + s.tick + 10 := by
  simp only [packThinState, pairWord_length, unary_length]
  omega

/-- Initial 3-phase gap-thinning state `(0, 0, 0, 0, 0, 0)`. -/
def initThinState : LLR81ThinState := ⟨0, 0, 0, 0, 0, 0⟩

/-- Single lookback step of the 3-phase LLR81 gap-thinning machine for decider `pA` and
density schedule program `pF`. -/
def llr81ThinStep (pA pF : LLRProg) (s : LLR81ThinState) : LLR81ThinState :=
  let (progCode, c, k) := unpackP s.e
  let r := (Nat.unpair s.testIdx).1
  let w := unrankWord r
  let bud := min (polyBound c k w.length) (s.tick + 1)
  if s.phase = 0 then
    if s.mStart ≤ w.length ∧ w.length ≤ s.tick ∧ bud ≤ s.tick then
      match evalProg s.tick pA w with
      | none => ⟨s.e, 0, s.mStart, s.lastOnEnd, s.testIdx + 1, s.tick + 1⟩
      | some (outA, _) =>
          let pBit :=
            match evalProg bud (decodeProg progCode) w with
            | none => false
            | some (outP, _) => toBool outP
          if toBool outA != pBit then
            ⟨s.e, 1, s.tick + 1, s.tick, 0, s.tick + 1⟩
          else
            ⟨s.e, 0, s.mStart, s.lastOnEnd, s.testIdx + 1, s.tick + 1⟩
    else
      ⟨s.e, 0, s.mStart, s.lastOnEnd, s.testIdx + 1, s.tick + 1⟩
  else if s.phase = 1 then
    if r ≤ s.tick then
      match evalProg s.tick pF (unary r) with
      | none => ⟨s.e, 1, s.mStart, s.lastOnEnd, s.testIdx + 1, s.tick + 1⟩
      | some (outF, _) =>
          if s.lastOnEnd + 2 ≤ outF.length then
            ⟨s.e, 2, s.tick + 1, s.lastOnEnd, 0, s.tick + 1⟩
          else
            ⟨s.e, 1, s.mStart, s.lastOnEnd, s.testIdx + 1, s.tick + 1⟩
    else
      ⟨s.e, 1, s.mStart, s.lastOnEnd, s.testIdx + 1, s.tick + 1⟩
  else
    if s.mStart ≤ w.length ∧ w.length ≤ s.tick ∧ bud ≤ s.tick then
      match evalProg s.tick pA w with
      | none => ⟨s.e, s.phase, s.mStart, s.lastOnEnd, s.testIdx + 1, s.tick + 1⟩
      | some (outA, _) =>
          let pBit :=
            match evalProg bud (decodeProg progCode) w with
            | none => false
            | some (outP, _) => toBool outP
          if toBool outA != pBit then
            ⟨s.e + 1, 0, s.tick + 1, s.lastOnEnd, 0, s.tick + 1⟩
          else
            ⟨s.e, s.phase, s.mStart, s.lastOnEnd, s.testIdx + 1, s.tick + 1⟩
    else
      ⟨s.e, s.phase, s.mStart, s.lastOnEnd, s.testIdx + 1, s.tick + 1⟩

/-- Iterating `llr81ThinStep pA pF` for `n` ticks from `initThinState`. -/
def llr81ThinState (pA pF : LLRProg) : Nat → LLR81ThinState
  | 0 => initThinState
  | n + 1 => llr81ThinStep pA pF (llr81ThinState pA pF n)

/-- Constructive 3-phase low-density gap filter `G = llr81ThinFilter pA pF`:
accepts word `x` iff the lookback state at length `x.length` is in phase `0` (ON). -/
def llr81ThinFilter (pA pF : LLRProg) (x : Word) : Bool :=
  (llr81ThinState pA pF x.length).phase == 0

/-- Exact tick counter, phase range (`phase ≤ 2`), and linear component bounds for `llr81ThinState`. -/
theorem llr81ThinState_bounds (pA pF : LLRProg) (n : Nat) :
    (llr81ThinState pA pF n).tick = n ∧
    (llr81ThinState pA pF n).phase ≤ 2 ∧
    (llr81ThinState pA pF n).e ≤ n ∧
    (llr81ThinState pA pF n).mStart ≤ n ∧
    (llr81ThinState pA pF n).lastOnEnd ≤ n ∧
    (llr81ThinState pA pF n).testIdx ≤ n := by
  induction n with
  | zero => simp [llr81ThinState, initThinState]
  | succ n ih =>
      rcases ih with ⟨ht, hph, he, hm, hlo, hi⟩
      set s := llr81ThinState pA pF n
      change (llr81ThinStep pA pF s).tick = n + 1 ∧ (llr81ThinStep pA pF s).phase ≤ 2 ∧
        (llr81ThinStep pA pF s).e ≤ n + 1 ∧ (llr81ThinStep pA pF s).mStart ≤ n + 1 ∧
        (llr81ThinStep pA pF s).lastOnEnd ≤ n + 1 ∧ (llr81ThinStep pA pF s).testIdx ≤ n + 1
      unfold llr81ThinStep
      dsimp only
      split_ifs
      · cases evalProg s.tick pA (unrankWord (Nat.unpair s.testIdx).1) with
        | none => dsimp only; omega
        | some r => dsimp only; split_ifs <;> dsimp only <;> omega
      · dsimp only; omega
      · cases evalProg s.tick pF (unary (Nat.unpair s.testIdx).1) with
        | none => dsimp only; omega
        | some r => dsimp only; split_ifs <;> dsimp only <;> omega
      · dsimp only; omega
      · cases evalProg s.tick pA (unrankWord (Nat.unpair s.testIdx).1) with
        | none => dsimp only; omega
        | some r => dsimp only; split_ifs <;> dsimp only <;> omega
      · dsimp only; omega

/-- Helper: diagonalization-hit subcomputation of `llr81ThinStepWord pA pF`. -/
def llr81ThinDiagHitWord (pA : LLRProg) (z : Word) : Word :=
  let acc := sndWord z
  let eW := fstWord acc
  let r1 := sndWord acc
  let r2 := sndWord r1
  let msW := fstWord r2
  let r3 := sndWord r2
  let r4 := sndWord r3
  let idxW := fstWord r4
  let tkW := sndWord r4
  let progCodeW := unary (Nat.unpair eW.length).1
  let ckW := unary (Nat.unpair eW.length).2
  let cW := unary (Nat.unpair ckW.length).1
  let kW := unary (Nat.unpair ckW.length).2
  let rW := unary (Nat.unpair idxW.length).1
  let w := unrankWord rW.length
  let budW := evalBinOp .cappedPoly (pairWord cW kW) (pairWord (unary w.length) tkW)
  let okDiag :=
    if LLR81SplittabilityAndDensityCore.toBool (evalBinOp .lenLe msW w) then
      if LLR81SplittabilityAndDensityCore.toBool (evalBinOp .lenLe w tkW) then
        evalBinOp .lenLe budW tkW
      else [false]
    else [false]
  if LLR81SplittabilityAndDensityCore.toBool okDiag then
    let simA : Word :=
      match evalProg tkW.length (decodeProg (unary (encodeProg pA)).length) w with
      | none => [false]
      | some (out, _) => true :: out
    if LLR81SplittabilityAndDensityCore.toBool simA then
      let aBit := toBitWord simA.tail
      let simP : Word :=
        match evalProg budW.length (decodeProg progCodeW.length) w with
        | none => [false]
        | some (out, _) => true :: out
      let pBit :=
        if LLR81SplittabilityAndDensityCore.toBool simP then toBitWord simP.tail else [false]
      if LLR81SplittabilityAndDensityCore.toBool (evalBinOp .eqW aBit pBit) then [false] else [true]
    else [false]
  else [false]

/-- Helper: gap-thinning-hit subcomputation of `llr81ThinStepWord pA pF`. -/
def llr81ThinGapHitWord (pF : LLRProg) (z : Word) : Word :=
  let acc := sndWord z
  let r1 := sndWord acc
  let r2 := sndWord r1
  let r3 := sndWord r2
  let loW := fstWord r3
  let r4 := sndWord r3
  let idxW := fstWord r4
  let tkW := sndWord r4
  let rW := unary (Nat.unpair idxW.length).1
  if LLR81SplittabilityAndDensityCore.toBool (evalBinOp .lenLe rW tkW) then
    let simF : Word :=
      match evalProg tkW.length (decodeProg (unary (encodeProg pF)).length) rW with
      | none => [false]
      | some (out, _) => true :: out
    if LLR81SplittabilityAndDensityCore.toBool simF then
      evalBinOp .lenLe (true :: true :: loW) simF.tail
    else [false]
  else [false]

/-- Word-level transition function matching `llr81ThinStep pA pF` on packed states. -/
def llr81ThinStepWord (pA pF : LLRProg) (z : Word) : Word :=
  let acc := sndWord z
  let eW := fstWord acc
  let r1 := sndWord acc
  let phW := fstWord r1
  let r2 := sndWord r1
  let msW := fstWord r2
  let r3 := sndWord r2
  let loW := fstWord r3
  let r4 := sndWord r3
  let idxW := fstWord r4
  let tkW := sndWord r4
  let stay :=
    pairWord eW (pairWord phW (pairWord msW (pairWord loW
      (pairWord (true :: idxW) (true :: tkW)))))
  let adv0 :=
    pairWord eW (pairWord [true] (pairWord (true :: tkW) (pairWord tkW
      (pairWord [] (true :: tkW)))))
  let adv1 :=
    pairWord eW (pairWord [true, true] (pairWord (true :: tkW) (pairWord loW
      (pairWord [] (true :: tkW)))))
  let adv2 :=
    pairWord (true :: eW) (pairWord [] (pairWord (true :: tkW) (pairWord loW
      (pairWord [] (true :: tkW)))))
  if LLR81SplittabilityAndDensityCore.toBool [phW.isEmpty] then
    if LLR81SplittabilityAndDensityCore.toBool (llr81ThinDiagHitWord pA z) then adv0 else stay
  else if LLR81SplittabilityAndDensityCore.toBool [phW.tail.isEmpty] then
    if LLR81SplittabilityAndDensityCore.toBool (llr81ThinGapHitWord pF z) then adv1 else stay
  else
    if LLR81SplittabilityAndDensityCore.toBool (llr81ThinDiagHitWord pA z) then adv2 else stay

/-- Exact evaluation of `llr81ThinDiagHitWord pA` on a packed state. -/
theorem llr81ThinDiagHitWord_pack (pA : LLRProg) (x : Word) (s : LLR81ThinState) :
    LLR81SplittabilityAndDensityCore.toBool (llr81ThinDiagHitWord pA (pairWord x (packThinState s))) =
      let (progCode, c, k) := unpackP s.e
      let w := unrankWord (Nat.unpair s.testIdx).1
      let bud := min (polyBound c k w.length) (s.tick + 1)
      if s.mStart ≤ w.length ∧ w.length ≤ s.tick ∧ bud ≤ s.tick then
        match evalProg s.tick pA w with
        | none => false
        | some (outA, _) =>
            let pBit := match evalProg bud (decodeProg progCode) w with
              | none => false | some (outP, _) => LLR81SplittabilityAndDensityCore.toBool outP
            LLR81SplittabilityAndDensityCore.toBool outA != pBit
      else false := by
  set progCode := (Nat.unpair s.e).1
  set c := (Nat.unpair (Nat.unpair s.e).2).1
  set k := (Nat.unpair (Nat.unpair s.e).2).2
  set w := unrankWord (Nat.unpair s.testIdx).1
  set bud := min (polyBound c k w.length) (s.tick + 1)
  have hbudW :
      evalBinOp .cappedPoly (pairWord (unary c) (unary k))
        (pairWord (unary w.length) (unary s.tick)) = unary bud := by
    simp [evalBinOp, bud]
  unfold llr81ThinDiagHitWord
  simp only [packThinState, fstWord_pairWord, sndWord_pairWord, unary_length,
    decodeProg_encodeProg, toBitWord_eq, unpackP]
  change LLR81SplittabilityAndDensityCore.toBool (
    let budW := evalBinOp .cappedPoly (pairWord (unary c) (unary k))
      (pairWord (unary w.length) (unary s.tick))
    let okDiag :=
      if LLR81SplittabilityAndDensityCore.toBool (evalBinOp .lenLe (unary s.mStart) w) then
        if LLR81SplittabilityAndDensityCore.toBool (evalBinOp .lenLe w (unary s.tick)) then
          evalBinOp .lenLe budW (unary s.tick)
        else [false]
      else [false]
    if LLR81SplittabilityAndDensityCore.toBool okDiag then
      let simA : Word := match evalProg s.tick pA w with
        | none => [false] | some (out, _) => true :: out
      if LLR81SplittabilityAndDensityCore.toBool simA then
        let aBit := [LLR81SplittabilityAndDensityCore.toBool simA.tail]
        let simP : Word := match evalProg budW.length (decodeProg progCode) w with
          | none => [false] | some (out, _) => true :: out
        let pBit := if LLR81SplittabilityAndDensityCore.toBool simP then
          [LLR81SplittabilityAndDensityCore.toBool simP.tail] else [false]
        if LLR81SplittabilityAndDensityCore.toBool (evalBinOp .eqW aBit pBit) then [false] else [true]
      else [false]
    else [false]) = _
  rw [hbudW]
  have hbudDef :
      min (polyBound (Nat.unpair (Nat.unpair s.e).2).1 (Nat.unpair (Nat.unpair s.e).2).2 w.length)
        (s.tick + 1) = bud := rfl
  have hprogDef : (Nat.unpair s.e).1 = progCode := rfl
  simp only [hbudDef, hprogDef, unary_length, evalBinOp, toBool_singleton]
  by_cases hc1 : s.mStart ≤ w.length
  · by_cases hc2 : w.length ≤ s.tick
    · by_cases hc3 : bud ≤ s.tick
      · simp only [hc1, hc2, hc3, decide_true, ↓reduceIte, toBool_singleton, and_self]
        cases hA : evalProg s.tick pA w with
        | none => simp
        | some rA =>
            rcases rA with ⟨outA, sA⟩
            simp only [toBool_cons_true, ↓reduceIte, List.tail_cons]
            cases hP : evalProg bud (decodeProg progCode) w with
            | none =>
                simp only [toBool_singleton, Bool.false_eq_true, ↓reduceIte]
                by_cases hbA : LLR81SplittabilityAndDensityCore.toBool outA = true <;> simp [hbA]
            | some rP =>
                rcases rP with ⟨outP, sP⟩
                simp only [toBool_cons_true, ↓reduceIte, List.tail_cons]
                by_cases hbA : LLR81SplittabilityAndDensityCore.toBool outA = true <;>
                  by_cases hbP : LLR81SplittabilityAndDensityCore.toBool outP = true <;>
                  simp [hbA, hbP]
      · simp [hc1, hc2, hc3]
    · simp [hc1, hc2]
  · simp [hc1]

/-- Exact evaluation of `llr81ThinGapHitWord pF` on a packed state. -/
theorem llr81ThinGapHitWord_pack (pF : LLRProg) (x : Word) (s : LLR81ThinState) :
    LLR81SplittabilityAndDensityCore.toBool (llr81ThinGapHitWord pF (pairWord x (packThinState s))) =
      let r := (Nat.unpair s.testIdx).1
      if r ≤ s.tick then
        match evalProg s.tick pF (unary r) with
        | none => false
        | some (outF, _) => decide (s.lastOnEnd + 2 ≤ outF.length)
      else false := by
  set r := (Nat.unpair s.testIdx).1
  unfold llr81ThinGapHitWord
  simp only [packThinState, fstWord_pairWord, sndWord_pairWord, unary_length,
    decodeProg_encodeProg, evalBinOp, toBool_singleton, List.length_cons]
  by_cases hr : r ≤ s.tick
  · simp only [hr, decide_true, ↓reduceIte]
    cases hF : evalProg s.tick pF (unary r) with
    | none => simp
    | some rF =>
        rcases rF with ⟨outF, sF⟩
        simp only [toBool_cons_true, ↓reduceIte, List.tail_cons, toBool_singleton]
        by_cases hlen : s.lastOnEnd + 2 ≤ outF.length
        · have hlen' : s.lastOnEnd + 1 + 1 ≤ outF.length := by omega
          simp [hlen, hlen', hr, r]
        · have hlen' : ¬ (s.lastOnEnd + 1 + 1 ≤ outF.length) := by omega
          simp [hlen, hlen', hr, r]
  · simp [hr, r]

/-- Exact agreement between `llr81ThinStepWord pA pF` and `packThinState ∘ llr81ThinStep pA pF`. -/
theorem llr81ThinStepWord_pack (pA pF : LLRProg) (x : Word) (s : LLR81ThinState) :
    llr81ThinStepWord pA pF (pairWord x (packThinState s)) =
      packThinState (llr81ThinStep pA pF s) := by
  rcases s with ⟨e, ph, ms, lo, idx, tk⟩
  have hD := llr81ThinDiagHitWord_pack pA x ⟨e, ph, ms, lo, idx, tk⟩
  have hG := llr81ThinGapHitWord_pack pF x ⟨e, ph, ms, lo, idx, tk⟩
  dsimp only [unpackP] at hD hG
  unfold llr81ThinStepWord llr81ThinStep
  dsimp only [unpackP]
  rw [hD, hG]
  simp only [packThinState, fstWord_pairWord, sndWord_pairWord, toBool_singleton]
  cases ph with
  | zero =>
      simp only [unary, List.replicate_zero, List.isEmpty_nil, ↓reduceIte]
      by_cases hc :
          ms ≤ (unrankWord (Nat.unpair idx).1).length ∧
          (unrankWord (Nat.unpair idx).1).length ≤ tk ∧
          min (polyBound (Nat.unpair (Nat.unpair e).2).1 (Nat.unpair (Nat.unpair e).2).2
            (unrankWord (Nat.unpair idx).1).length) (tk + 1) ≤ tk
      · simp only [hc, ↓reduceIte]
        cases evalProg tk pA (unrankWord (Nat.unpair idx).1) with
        | none => rfl
        | some rA =>
            rcases rA with ⟨outA, sA⟩
            dsimp only
            by_cases hneq :
                (LLR81SplittabilityAndDensityCore.toBool outA !=
                  match evalProg (min (polyBound (Nat.unpair (Nat.unpair e).2).1
                      (Nat.unpair (Nat.unpair e).2).2 (unrankWord (Nat.unpair idx).1).length)
                      (tk + 1)) (decodeProg (Nat.unpair e).1) (unrankWord (Nat.unpair idx).1) with
                  | none => false
                  | some (outP, _) => LLR81SplittabilityAndDensityCore.toBool outP) = true
            · simp only [hneq, ↓reduceIte]; rfl
            · simp only [hneq, ↓reduceIte]; rfl
      · simp only [hc, ↓reduceIte, Bool.false_eq_true]; rfl
  | succ ph' =>
      cases ph' with
      | zero =>
          simp only [unary, List.replicate_succ, List.replicate_zero, List.isEmpty_cons,
            List.tail_cons, List.isEmpty_nil, Bool.false_eq_true, ↓reduceIte, Nat.succ_ne_zero]
          by_cases hr : (Nat.unpair idx).1 ≤ tk
          · simp only [hr, ↓reduceIte]
            cases evalProg tk pF (List.replicate (Nat.unpair idx).1 true) with
            | none => rfl
            | some rF =>
                rcases rF with ⟨outF, sF⟩
                by_cases hlen : lo + 2 ≤ outF.length
                · simp only [hlen, decide_true, ↓reduceIte]; rfl
                · simp only [hlen, decide_false, Bool.false_eq_true, ↓reduceIte]; rfl
          · simp only [hr, ↓reduceIte, Bool.false_eq_true]; rfl
      | succ ph'' =>
          have hne0 : ph'' + 2 ≠ 0 := by omega
          have hne1 : ph'' + 2 ≠ 1 := by omega
          simp only [unary, List.replicate_succ, List.isEmpty_cons, List.tail_cons,
            Bool.false_eq_true, ↓reduceIte, hne0, hne1]
          by_cases hc :
              ms ≤ (unrankWord (Nat.unpair idx).1).length ∧
              (unrankWord (Nat.unpair idx).1).length ≤ tk ∧
              min (polyBound (Nat.unpair (Nat.unpair e).2).1 (Nat.unpair (Nat.unpair e).2).2
                (unrankWord (Nat.unpair idx).1).length) (tk + 1) ≤ tk
          · simp only [hc, ↓reduceIte]
            cases evalProg tk pA (unrankWord (Nat.unpair idx).1) with
            | none => simp only [Bool.false_eq_true, ↓reduceIte]; rfl
            | some rA =>
                rcases rA with ⟨outA, sA⟩
                dsimp only
                by_cases hneq :
                    (LLR81SplittabilityAndDensityCore.toBool outA !=
                      match evalProg (min (polyBound (Nat.unpair (Nat.unpair e).2).1
                          (Nat.unpair (Nat.unpair e).2).2 (unrankWord (Nat.unpair idx).1).length)
                          (tk + 1)) (decodeProg (Nat.unpair e).1) (unrankWord (Nat.unpair idx).1) with
                      | none => false
                      | some (outP, _) => LLR81SplittabilityAndDensityCore.toBool outP) = true
                · simp only [hneq, ↓reduceIte]; rfl
                · simp only [hneq, ↓reduceIte]; rfl
          · simp only [hc, ↓reduceIte, Bool.false_eq_true]; rfl

/-- `llr81ThinDiagHitWord pA` lies in `PolyTimeFn`. -/
theorem polyTimeFn_llr81ThinDiagHitWord (pA : LLRProg) : PolyTimeFn (llr81ThinDiagHitWord pA) := by
  let fAcc : Word → Word := fun z => sndWord z
  let fE : Word → Word := fun z => fstWord (fAcc z)
  let fR1 : Word → Word := fun z => sndWord (fAcc z)
  let fR2 : Word → Word := fun z => sndWord (fR1 z)
  let fMS : Word → Word := fun z => fstWord (fR2 z)
  let fR3 : Word → Word := fun z => sndWord (fR2 z)
  let fR4 : Word → Word := fun z => sndWord (fR3 z)
  let fIdx : Word → Word := fun z => fstWord (fR4 z)
  let fTk : Word → Word := fun z => sndWord (fR4 z)
  let fProgCode : Word → Word := fun z => unary (Nat.unpair (fE z).length).1
  let fCK : Word → Word := fun z => unary (Nat.unpair (fE z).length).2
  let fC : Word → Word := fun z => unary (Nat.unpair (fCK z).length).1
  let fK : Word → Word := fun z => unary (Nat.unpair (fCK z).length).2
  let fR : Word → Word := fun z => unary (Nat.unpair (fIdx z).length).1
  let fW : Word → Word := fun z => unrankWord (fR z).length
  let fBud : Word → Word := fun z =>
    evalBinOp .cappedPoly (pairWord (fC z) (fK z)) (pairWord (unary (fW z).length) (fTk z))
  have hAcc : PolyTimeFn fAcc := PolyTimeFn.unary .sndW PolyTimeFn.id
  have hE : PolyTimeFn fE := PolyTimeFn.unary .fstW hAcc
  have hR1 : PolyTimeFn fR1 := PolyTimeFn.unary .sndW hAcc
  have hR2 : PolyTimeFn fR2 := PolyTimeFn.unary .sndW hR1
  have hMS : PolyTimeFn fMS := PolyTimeFn.unary .fstW hR2
  have hR3 : PolyTimeFn fR3 := PolyTimeFn.unary .sndW hR2
  have hR4 : PolyTimeFn fR4 := PolyTimeFn.unary .sndW hR3
  have hIdx : PolyTimeFn fIdx := PolyTimeFn.unary .fstW hR4
  have hTk : PolyTimeFn fTk := PolyTimeFn.unary .sndW hR4
  have hProgCode : PolyTimeFn fProgCode := PolyTimeFn.unary .unpairLeft hE
  have hCK : PolyTimeFn fCK := PolyTimeFn.unary .unpairRight hE
  have hC : PolyTimeFn fC := PolyTimeFn.unary .unpairLeft hCK
  have hK : PolyTimeFn fK := PolyTimeFn.unary .unpairRight hCK
  have hR : PolyTimeFn fR := PolyTimeFn.unary .unpairLeft hIdx
  have hW : PolyTimeFn fW := PolyTimeFn.unary .unrankW hR
  have hBud : PolyTimeFn fBud :=
    PolyTimeFn.bin .cappedPoly (PolyTimeFn.bin .pairW hC hK)
      (PolyTimeFn.bin .pairW (PolyTimeFn.unary .lenUnary hW) hTk)
  have hOkDiag := PolyTimeFn.ite (PolyTimeFn.bin .lenLe hMS hW)
    (PolyTimeFn.ite (PolyTimeFn.bin .lenLe hW hTk)
      (PolyTimeFn.bin .lenLe hBud hTk) (PolyTimeFn.const [false]))
    (PolyTimeFn.const [false])
  have hSimA := PolyTimeFn.sim (PolyTimeFn.const (unary (encodeProg pA))) hW hTk
  have hSimP := PolyTimeFn.sim hProgCode hW hBud
  have hABit := PolyTimeFn.ite (PolyTimeFn.unary .tailW hSimA)
    (PolyTimeFn.const [true]) (PolyTimeFn.const [false])
  have hPBit := PolyTimeFn.ite hSimP
    (PolyTimeFn.ite (PolyTimeFn.unary .tailW hSimP)
      (PolyTimeFn.const [true]) (PolyTimeFn.const [false]))
    (PolyTimeFn.const [false])
  have hDiagHit := PolyTimeFn.ite hOkDiag
    (PolyTimeFn.ite hSimA
      (PolyTimeFn.ite (PolyTimeFn.bin .eqW hABit hPBit)
        (PolyTimeFn.const [false]) (PolyTimeFn.const [true]))
      (PolyTimeFn.const [false]))
    (PolyTimeFn.const [false])
  exact hDiagHit.congr fun _ => rfl

/-- `llr81ThinGapHitWord pF` lies in `PolyTimeFn`. -/
theorem polyTimeFn_llr81ThinGapHitWord (pF : LLRProg) : PolyTimeFn (llr81ThinGapHitWord pF) := by
  let fAcc : Word → Word := fun z => sndWord z
  let fR1 : Word → Word := fun z => sndWord (fAcc z)
  let fR2 : Word → Word := fun z => sndWord (fR1 z)
  let fR3 : Word → Word := fun z => sndWord (fR2 z)
  let fLO : Word → Word := fun z => fstWord (fR3 z)
  let fR4 : Word → Word := fun z => sndWord (fR3 z)
  let fIdx : Word → Word := fun z => fstWord (fR4 z)
  let fTk : Word → Word := fun z => sndWord (fR4 z)
  let fR : Word → Word := fun z => unary (Nat.unpair (fIdx z).length).1
  have hAcc : PolyTimeFn fAcc := PolyTimeFn.unary .sndW PolyTimeFn.id
  have hR1 : PolyTimeFn fR1 := PolyTimeFn.unary .sndW hAcc
  have hR2 : PolyTimeFn fR2 := PolyTimeFn.unary .sndW hR1
  have hR3 : PolyTimeFn fR3 := PolyTimeFn.unary .sndW hR2
  have hLO : PolyTimeFn fLO := PolyTimeFn.unary .fstW hR3
  have hR4 : PolyTimeFn fR4 := PolyTimeFn.unary .sndW hR3
  have hIdx : PolyTimeFn fIdx := PolyTimeFn.unary .fstW hR4
  have hTk : PolyTimeFn fTk := PolyTimeFn.unary .sndW hR4
  have hR : PolyTimeFn fR := PolyTimeFn.unary .unpairLeft hIdx
  have hSimF := PolyTimeFn.sim (PolyTimeFn.const (unary (encodeProg pF))) hR hTk
  have hGapHit := PolyTimeFn.ite (PolyTimeFn.bin .lenLe hR hTk)
    (PolyTimeFn.ite hSimF
      (PolyTimeFn.bin .lenLe
        (PolyTimeFn.unary (.consBit true) (PolyTimeFn.unary (.consBit true) hLO))
        (PolyTimeFn.unary .tailW hSimF))
      (PolyTimeFn.const [false]))
    (PolyTimeFn.const [false])
  exact hGapHit.congr fun _ => rfl

/-- `llr81ThinStepWord pA pF` lies in `PolyTimeFn`. -/
theorem polyTimeFn_llr81ThinStepWord (pA pF : LLRProg) : PolyTimeFn (llr81ThinStepWord pA pF) := by
  let fAcc : Word → Word := fun z => sndWord z
  let fE : Word → Word := fun z => fstWord (fAcc z)
  let fR1 : Word → Word := fun z => sndWord (fAcc z)
  let fPh : Word → Word := fun z => fstWord (fR1 z)
  let fR2 : Word → Word := fun z => sndWord (fR1 z)
  let fMS : Word → Word := fun z => fstWord (fR2 z)
  let fR3 : Word → Word := fun z => sndWord (fR2 z)
  let fLO : Word → Word := fun z => fstWord (fR3 z)
  let fR4 : Word → Word := fun z => sndWord (fR3 z)
  let fIdx : Word → Word := fun z => fstWord (fR4 z)
  let fTk : Word → Word := fun z => sndWord (fR4 z)
  have hAcc : PolyTimeFn fAcc := PolyTimeFn.unary .sndW PolyTimeFn.id
  have hE : PolyTimeFn fE := PolyTimeFn.unary .fstW hAcc
  have hR1 : PolyTimeFn fR1 := PolyTimeFn.unary .sndW hAcc
  have hPh : PolyTimeFn fPh := PolyTimeFn.unary .fstW hR1
  have hR2 : PolyTimeFn fR2 := PolyTimeFn.unary .sndW hR1
  have hMS : PolyTimeFn fMS := PolyTimeFn.unary .fstW hR2
  have hR3 : PolyTimeFn fR3 := PolyTimeFn.unary .sndW hR2
  have hLO : PolyTimeFn fLO := PolyTimeFn.unary .fstW hR3
  have hR4 : PolyTimeFn fR4 := PolyTimeFn.unary .sndW hR3
  have hIdx : PolyTimeFn fIdx := PolyTimeFn.unary .fstW hR4
  have hTk : PolyTimeFn fTk := PolyTimeFn.unary .sndW hR4
  have hStay := PolyTimeFn.bin .pairW hE (PolyTimeFn.bin .pairW hPh
    (PolyTimeFn.bin .pairW hMS (PolyTimeFn.bin .pairW hLO
      (PolyTimeFn.bin .pairW (PolyTimeFn.unary (.consBit true) hIdx)
        (PolyTimeFn.unary (.consBit true) hTk)))))
  have hAdv0 := PolyTimeFn.bin .pairW hE (PolyTimeFn.bin .pairW (PolyTimeFn.const [true])
    (PolyTimeFn.bin .pairW (PolyTimeFn.unary (.consBit true) hTk) (PolyTimeFn.bin .pairW hTk
      (PolyTimeFn.bin .pairW (PolyTimeFn.const []) (PolyTimeFn.unary (.consBit true) hTk)))))
  have hAdv1 := PolyTimeFn.bin .pairW hE (PolyTimeFn.bin .pairW (PolyTimeFn.const [true, true])
    (PolyTimeFn.bin .pairW (PolyTimeFn.unary (.consBit true) hTk) (PolyTimeFn.bin .pairW hLO
      (PolyTimeFn.bin .pairW (PolyTimeFn.const []) (PolyTimeFn.unary (.consBit true) hTk)))))
  have hAdv2 := PolyTimeFn.bin .pairW (PolyTimeFn.unary (.consBit true) hE)
    (PolyTimeFn.bin .pairW (PolyTimeFn.const [])
      (PolyTimeFn.bin .pairW (PolyTimeFn.unary (.consBit true) hTk) (PolyTimeFn.bin .pairW hLO
        (PolyTimeFn.bin .pairW (PolyTimeFn.const []) (PolyTimeFn.unary (.consBit true) hTk)))))
  have hBody := PolyTimeFn.ite (PolyTimeFn.unary .isNil hPh)
    (PolyTimeFn.ite (polyTimeFn_llr81ThinDiagHitWord pA) hAdv0 hStay)
    (PolyTimeFn.ite (PolyTimeFn.unary .isNil (PolyTimeFn.unary .tailW hPh))
      (PolyTimeFn.ite (polyTimeFn_llr81ThinGapHitWord pF) hAdv1 hStay)
      (PolyTimeFn.ite (polyTimeFn_llr81ThinDiagHitWord pA) hAdv2 hStay))
  exact hBody.congr fun _ => rfl

/-- Exact iteration identity connecting `iterWord (llr81ThinStepWord pA pF)` with `llr81ThinState`. -/
theorem iterWord_llr81ThinStepWord (pA pF : LLRProg) (x : Word) :
    ∀ k : Nat, iterWord (llr81ThinStepWord pA pF) x k (packThinState initThinState) =
      packThinState (llr81ThinState pA pF k) := by
  suffices h : ∀ k s,
      iterWord (llr81ThinStepWord pA pF) x k (packThinState s) =
        packThinState ((llr81ThinStep pA pF)^[k] s) by
    intro k
    rw [h k initThinState]
    congr 1
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', ih]; rfl
  intro k
  induction k with
  | zero => intro _; rfl
  | succ k ih =>
      intro s
      simp only [iterWord, llr81ThinStepWord_pack, ih, Function.iterate_succ_apply]

/-- **Polynomial-time computability of the 3-phase gap-thinning filter:**
`llr81ThinFilter pA pF ∈ PolyTimeLang` (`InP`). -/
theorem llr81ThinFilter_inP (pA pF : LLRProg) : PolyTimeLang (llr81ThinFilter pA pF) := by
  have hLoop : PolyTimeFn (fun x =>
      iterWord (llr81ThinStepWord pA pF) x x.length (packThinState initThinState)) := by
    refine PolyTimeFn.boundedLoop PolyTimeFn.id (PolyTimeFn.const (packThinState initThinState))
      (polyTimeFn_llr81ThinStepWord pA pF) 15 1 (fun x j hj => ?_)
    rw [iterWord_llr81ThinStepWord, packThinState_length]
    have hb := llr81ThinState_bounds pA pF j
    unfold polyBound
    simp only [Nat.pow_one]
    omega
  have hPh := PolyTimeFn.unary .isNil (PolyTimeFn.unary .fstW (PolyTimeFn.unary .sndW hLoop))
  refine polyTimeLang_of_polyTimeFn hPh fun x => ?_
  rw [iterWord_llr81ThinStepWord]
  simp only [evalUnaryOp, packThinState, sndWord_pairWord, fstWord_pairWord, toBool_singleton,
    llr81ThinFilter]
  cases (llr81ThinState pA pF x.length).phase <;> simp [unary]

/-- Stage-rank monotonicity of `llr81ThinState`: `thinRank` increases by `0` or `1` per tick. -/
theorem llr81ThinState_rank_step (pA pF : LLRProg) (n : Nat) :
    thinRank (llr81ThinState pA pF n) ≤ thinRank (llr81ThinState pA pF (n + 1)) ∧
    thinRank (llr81ThinState pA pF (n + 1)) ≤ thinRank (llr81ThinState pA pF n) + 1 := by
  have hph := (llr81ThinState_bounds pA pF n).2.1
  set s := llr81ThinState pA pF n
  change thinRank s ≤ thinRank (llr81ThinStep pA pF s) ∧
    thinRank (llr81ThinStep pA pF s) ≤ thinRank s + 1
  unfold llr81ThinStep thinRank
  dsimp only
  split_ifs
  · cases evalProg s.tick pA (unrankWord (Nat.unpair s.testIdx).1) with
    | none => dsimp only; omega
    | some r => dsimp only; split_ifs <;> dsimp only <;> omega
  · dsimp only; omega
  · cases evalProg s.tick pF (unary (Nat.unpair s.testIdx).1) with
    | none => dsimp only; omega
    | some r => dsimp only; split_ifs <;> dsimp only <;> omega
  · dsimp only; omega
  · cases evalProg s.tick pA (unrankWord (Nat.unpair s.testIdx).1) with
    | none => dsimp only; omega
    | some r => dsimp only; split_ifs <;> dsimp only <;> omega
  · dsimp only; omega

/-- Core 3-phase invariant of `llr81ThinState`:
1. Every length `m ∈ [mStart, n]` shares the current `(e, phase)` pair;
2. When `phase = 1`, `lastOnEnd + 1 = mStart` and `G` is `false` on `(lastOnEnd, n]`;
3. For every completed rank `k < thinRank (llr81ThinState pA pF n)`:
   - if `k = 3 * j`, there is a witness `w` with `G w = true` and `A w ≠ clockedP j w`;
   - if `k = 3 * j + 1`, there is a gap `(a, b]` with `j ≤ a < b`, `G` identically `false`
     on `(a, b]`, and `census G b ≤ f b`;
   - if `k = 3 * j + 2`, there is a witness `w` with `G w = false` and `A w ≠ clockedP j w`. -/
theorem llr81ThinState_inv {pA pF : LLRProg} {A : Lang} {f : Nat → Nat}
    (hA : DecidedBy pA A) (hF : ComputesNatBits pF f) (hfMono : ∀ a b, a ≤ b → f a ≤ f b)
    (n : Nat) :
    (∀ m : Nat, (llr81ThinState pA pF n).mStart ≤ m → m ≤ n →
      (llr81ThinState pA pF m).e = (llr81ThinState pA pF n).e ∧
      (llr81ThinState pA pF m).phase = (llr81ThinState pA pF n).phase) ∧
    ((llr81ThinState pA pF n).phase = 1 →
      (llr81ThinState pA pF n).mStart = (llr81ThinState pA pF n).lastOnEnd + 1 ∧
      (llr81ThinState pA pF n).e ≤ (llr81ThinState pA pF n).lastOnEnd) ∧
    (∀ k < thinRank (llr81ThinState pA pF n),
      (k % 3 = 0 → ∃ w : Word, llr81ThinFilter pA pF w = true ∧ A w ≠ clockedP (k / 3) w) ∧
      (k % 3 = 1 → ∃ a b : Nat, k / 3 ≤ a ∧ a < b ∧
        (∀ x : Word, a < x.length → x.length ≤ b → llr81ThinFilter pA pF x = false) ∧
        census (llr81ThinFilter pA pF) b ≤ f b) ∧
      (k % 3 = 2 → ∃ w : Word, llr81ThinFilter pA pF w = false ∧ A w ≠ clockedP (k / 3) w)) := by
  induction n with
  | zero =>
      refine ⟨fun m hm1 hm2 => ?_, fun h => by simp [llr81ThinState, initThinState] at h,
        fun k hk => by simp [llr81ThinState, initThinState, thinRank] at hk⟩
      have hm0 : m = 0 := by omega
      subst hm0; exact ⟨rfl, rfl⟩
  | succ n ih =>
      rcases ih with ⟨hSpan, hGapInfo, hDone⟩
      have hb := llr81ThinState_bounds pA pF n
      set s := llr81ThinState pA pF n
      have htick : s.tick = n := hb.1
      have hphLe : s.phase ≤ 2 := hb.2.1
      have heLe : s.e ≤ n := hb.2.2.1
      set progCode := (unpackP s.e).1
      set c := (unpackP s.e).2.1
      set kExp := (unpackP s.e).2.2
      set r := (Nat.unpair s.testIdx).1
      set w := unrankWord r
      set bud := min (polyBound c kExp w.length) (s.tick + 1)
      have hNext : llr81ThinState pA pF (n + 1) = llr81ThinStep pA pF s := rfl
      have hStayCase :
          llr81ThinStep pA pF s =
            ⟨s.e, s.phase, s.mStart, s.lastOnEnd, s.testIdx + 1, s.tick + 1⟩ →
          (∀ m, (llr81ThinState pA pF (n + 1)).mStart ≤ m → m ≤ n + 1 →
            (llr81ThinState pA pF m).e = (llr81ThinState pA pF (n + 1)).e ∧
            (llr81ThinState pA pF m).phase = (llr81ThinState pA pF (n + 1)).phase) ∧
          ((llr81ThinState pA pF (n + 1)).phase = 1 →
            (llr81ThinState pA pF (n + 1)).mStart = (llr81ThinState pA pF (n + 1)).lastOnEnd + 1 ∧
            (llr81ThinState pA pF (n + 1)).e ≤ (llr81ThinState pA pF (n + 1)).lastOnEnd) ∧
          (∀ k < thinRank (llr81ThinState pA pF (n + 1)),
            (k % 3 = 0 → ∃ w' : Word, llr81ThinFilter pA pF w' = true ∧ A w' ≠ clockedP (k / 3) w') ∧
            (k % 3 = 1 → ∃ a b : Nat, k / 3 ≤ a ∧ a < b ∧
              (∀ x : Word, a < x.length → x.length ≤ b → llr81ThinFilter pA pF x = false) ∧
              census (llr81ThinFilter pA pF) b ≤ f b) ∧
            (k % 3 = 2 → ∃ w' : Word, llr81ThinFilter pA pF w' = false ∧ A w' ≠ clockedP (k / 3) w')) := by
        intro hEq
        rw [hNext, hEq]
        refine ⟨fun m hm1 hm2 => ?_, hGapInfo, hDone⟩
        by_cases hmn : m = n + 1
        · subst hmn; rw [hNext, hEq]; exact ⟨rfl, rfl⟩
        · exact hSpan m hm1 (by omega)
      by_cases hph0 : s.phase = 0
      · by_cases hcond : s.mStart ≤ w.length ∧ w.length ≤ s.tick ∧ bud ≤ s.tick
        · cases hEvA : evalProg s.tick pA w with
          | none =>
              exact hStayCase (by
                unfold llr81ThinStep
                simp only [hph0, ↓reduceIte]
                change (if s.mStart ≤ w.length ∧ w.length ≤ s.tick ∧ bud ≤ s.tick then
                  match evalProg s.tick pA w with
                  | none => LLR81ThinState.mk s.e 0 s.mStart s.lastOnEnd (s.testIdx + 1) (s.tick + 1)
                  | some (outA, _) =>
                      let pb := match evalProg bud (decodeProg progCode) w with
                        | none => false | some (outP, _) => toBool outP
                      if toBool outA != pb then
                        LLR81ThinState.mk s.e 1 (s.tick + 1) s.tick 0 (s.tick + 1)
                      else LLR81ThinState.mk s.e 0 s.mStart s.lastOnEnd (s.testIdx + 1) (s.tick + 1)
                else LLR81ThinState.mk s.e 0 s.mStart s.lastOnEnd (s.testIdx + 1) (s.tick + 1)) = _
                simp only [hcond, ↓reduceIte, hEvA]; rfl)
          | some rA =>
              rcases rA with ⟨outA, sA⟩
              set pBit := match evalProg bud (decodeProg progCode) w with
                | none => false | some (outP, _) => toBool outP
              have hStepExp : llr81ThinStep pA pF s =
                  if toBool outA != pBit then
                    LLR81ThinState.mk s.e 1 (s.tick + 1) s.tick 0 (s.tick + 1)
                  else LLR81ThinState.mk s.e 0 s.mStart s.lastOnEnd (s.testIdx + 1) (s.tick + 1) := by
                unfold llr81ThinStep
                simp only [hph0, ↓reduceIte]
                change (if s.mStart ≤ w.length ∧ w.length ≤ s.tick ∧ bud ≤ s.tick then
                  match evalProg s.tick pA w with
                  | none => LLR81ThinState.mk s.e 0 s.mStart s.lastOnEnd (s.testIdx + 1) (s.tick + 1)
                  | some (outA, _) =>
                      let pb := match evalProg bud (decodeProg progCode) w with
                        | none => false | some (outP, _) => toBool outP
                      if toBool outA != pb then
                        LLR81ThinState.mk s.e 1 (s.tick + 1) s.tick 0 (s.tick + 1)
                      else LLR81ThinState.mk s.e 0 s.mStart s.lastOnEnd (s.testIdx + 1) (s.tick + 1)
                else LLR81ThinState.mk s.e 0 s.mStart s.lastOnEnd (s.testIdx + 1) (s.tick + 1)) = _
                simp only [hcond, ↓reduceIte, hEvA, pBit]; rfl
              by_cases hneq : (toBool outA != pBit) = true
              · have hAdv : llr81ThinStep pA pF s = ⟨s.e, 1, s.tick + 1, s.tick, 0, s.tick + 1⟩ := by
                  rw [hStepExp]; simp only [hneq, ↓reduceIte]
                rw [hNext, hAdv]
                refine ⟨fun m hm1 hm2 => ?_, fun _ => ⟨rfl, by dsimp only; omega⟩, fun k hk => ?_⟩
                · dsimp only at hm1
                  have hmn : m = n + 1 := by omega
                  subst hmn; rw [hNext, hAdv]; exact ⟨rfl, rfl⟩
                · dsimp only [thinRank] at hk
                  by_cases hklt : k < thinRank s
                  · exact hDone k hklt
                  · have hkeq : k = 3 * s.e := by dsimp only [thinRank] at hklt; omega
                    subst hkeq
                    refine ⟨fun _ => ?_, fun h1 => by omega, fun h2 => by omega⟩
                    refine ⟨w, ?_, ?_⟩
                    · have hsp := (hSpan w.length hcond.1 (by omega)).2
                      simp [llr81ThinFilter, hsp, hph0]
                    · obtain ⟨FA, sFA, hFA⟩ := hA w
                      have hdet := (evalProg_det hEvA hFA).1
                      have htoA : toBool outA = A w := by rw [hdet]; simp
                      have hbudEq : bud = polyBound c kExp w.length :=
                        Nat.min_eq_left (by have := hcond.2.2; dsimp only [bud] at this; omega)
                      have hpBitEq : pBit = clockedP s.e w := by
                        change (match evalProg bud (decodeProg (unpackP s.e).1) w with
                          | none => false | some (outP, _) => toBool outP) =
                          (match evalProg (polyBound (unpackP s.e).2.1 (unpackP s.e).2.2 w.length)
                            (decodeProg (unpackP s.e).1) w with
                          | none => false | some (outP, _) => toBool outP)
                        rw [hbudEq]
                      rw [show (3 * s.e) / 3 = s.e from by omega]
                      intro heq
                      rw [htoA, hpBitEq, heq] at hneq
                      simp at hneq
              · exact hStayCase (by rw [hStepExp]; simp [hneq, hph0])
        · exact hStayCase (by
            unfold llr81ThinStep
            simp only [hph0, ↓reduceIte]
            change (if s.mStart ≤ w.length ∧ w.length ≤ s.tick ∧ bud ≤ s.tick then
              match evalProg s.tick pA w with
              | none => LLR81ThinState.mk s.e 0 s.mStart s.lastOnEnd (s.testIdx + 1) (s.tick + 1)
              | some (outA, _) =>
                  let pb := match evalProg bud (decodeProg progCode) w with
                    | none => false | some (outP, _) => toBool outP
                  if toBool outA != pb then
                    LLR81ThinState.mk s.e 1 (s.tick + 1) s.tick 0 (s.tick + 1)
                  else LLR81ThinState.mk s.e 0 s.mStart s.lastOnEnd (s.testIdx + 1) (s.tick + 1)
            else LLR81ThinState.mk s.e 0 s.mStart s.lastOnEnd (s.testIdx + 1) (s.tick + 1)) = _
            simp only [hcond, ↓reduceIte, hph0])
      · by_cases hph1 : s.phase = 1
        · by_cases hr : r ≤ s.tick
          · cases hEvF : evalProg s.tick pF (unary r) with
            | none =>
                exact hStayCase (by
                  unfold llr81ThinStep
                  simp only [hph0, hph1, ↓reduceIte]
                  change (if r ≤ s.tick then
                    match evalProg s.tick pF (unary r) with
                    | none => LLR81ThinState.mk s.e 1 s.mStart s.lastOnEnd (s.testIdx + 1) (s.tick + 1)
                    | some (outF, _) =>
                        if s.lastOnEnd + 2 ≤ outF.length then
                          LLR81ThinState.mk s.e 2 (s.tick + 1) s.lastOnEnd 0 (s.tick + 1)
                        else LLR81ThinState.mk s.e 1 s.mStart s.lastOnEnd (s.testIdx + 1) (s.tick + 1)
                  else LLR81ThinState.mk s.e 1 s.mStart s.lastOnEnd (s.testIdx + 1) (s.tick + 1)) = _
                  simp only [hr, ↓reduceIte, hEvF, hph1])
            | some rF =>
                rcases rF with ⟨outF, sF⟩
                have hStepExp : llr81ThinStep pA pF s =
                    if s.lastOnEnd + 2 ≤ outF.length then
                      LLR81ThinState.mk s.e 2 (s.tick + 1) s.lastOnEnd 0 (s.tick + 1)
                    else LLR81ThinState.mk s.e 1 s.mStart s.lastOnEnd (s.testIdx + 1) (s.tick + 1) := by
                  unfold llr81ThinStep
                  simp only [hph0, hph1, ↓reduceIte]
                  change (if r ≤ s.tick then
                    match evalProg s.tick pF (unary r) with
                    | none => LLR81ThinState.mk s.e 1 s.mStart s.lastOnEnd (s.testIdx + 1) (s.tick + 1)
                    | some (outF, _) =>
                        if s.lastOnEnd + 2 ≤ outF.length then
                          LLR81ThinState.mk s.e 2 (s.tick + 1) s.lastOnEnd 0 (s.tick + 1)
                        else LLR81ThinState.mk s.e 1 s.mStart s.lastOnEnd (s.testIdx + 1) (s.tick + 1)
                  else LLR81ThinState.mk s.e 1 s.mStart s.lastOnEnd (s.testIdx + 1) (s.tick + 1)) = _
                  simp only [hr, ↓reduceIte, hEvF]
                by_cases hlen : s.lastOnEnd + 2 ≤ outF.length
                · have hAdv : llr81ThinStep pA pF s =
                      ⟨s.e, 2, s.tick + 1, s.lastOnEnd, 0, s.tick + 1⟩ := by
                    rw [hStepExp]; simp only [hlen, ↓reduceIte]
                  rw [hNext, hAdv]
                  refine ⟨fun m hm1 hm2 => ?_, fun h => by simp at h, fun k hk => ?_⟩
                  · dsimp only at hm1
                    have hmn : m = n + 1 := by omega
                    subst hmn; rw [hNext, hAdv]; exact ⟨rfl, rfl⟩
                  · dsimp only [thinRank] at hk
                    by_cases hklt : k < thinRank s
                    · exact hDone k hklt
                    · have hkeq : k = 3 * s.e + 1 := by dsimp only [thinRank] at hklt; omega
                      subst hkeq
                      refine ⟨fun h0 => by omega, fun _ => ?_, fun h2 => by omega⟩
                      rcases hGapInfo hph1 with ⟨hmsEq, heLo⟩
                      have hdiv : (3 * s.e + 1) / 3 = s.e := by omega
                      rw [hdiv]
                      have hloLt : s.lastOnEnd < n := by
                        have := hb.2.2.2.1; omega
                      have hFalseGap : ∀ x : Word, s.lastOnEnd < x.length → x.length ≤ n →
                          llr81ThinFilter pA pF x = false := by
                        intro x hgt hle
                        have hsp := (hSpan x.length (by omega) hle).2
                        simp [llr81ThinFilter, hsp, hph1]
                      have hCeq : census (llr81ThinFilter pA pF) n =
                          census (llr81ThinFilter pA pF) s.lastOnEnd :=
                        census_eq_of_false_above (Nat.le_of_lt hloLt) hFalseGap
                      have hClt : census (llr81ThinFilter pA pF) s.lastOnEnd <
                          2 ^ (s.lastOnEnd + 1) :=
                        census_lt_two_pow _ _
                      obtain ⟨FF, sFF, hFF⟩ := hF r
                      have hdetF : outF = natToBits (f r) := (evalProg_det hEvF hFF).1
                      have hPowLe : 2 ^ (s.lastOnEnd + 1) ≤ f r := by
                        apply two_pow_le_of_natToBits_length_ge
                        rw [← hdetF]; omega
                      have hfLe : f r ≤ f n := hfMono r n (by omega)
                      exact ⟨s.lastOnEnd, n, heLo, hloLt, hFalseGap, by omega⟩
                · exact hStayCase (by rw [hStepExp]; simp [hlen, hph1])
          · exact hStayCase (by
              unfold llr81ThinStep
              simp only [hph0, hph1, ↓reduceIte]
              change (if r ≤ s.tick then
                match evalProg s.tick pF (unary r) with
                | none => LLR81ThinState.mk s.e 1 s.mStart s.lastOnEnd (s.testIdx + 1) (s.tick + 1)
                | some (outF, _) =>
                    if s.lastOnEnd + 2 ≤ outF.length then
                      LLR81ThinState.mk s.e 2 (s.tick + 1) s.lastOnEnd 0 (s.tick + 1)
                    else LLR81ThinState.mk s.e 1 s.mStart s.lastOnEnd (s.testIdx + 1) (s.tick + 1)
              else LLR81ThinState.mk s.e 1 s.mStart s.lastOnEnd (s.testIdx + 1) (s.tick + 1)) = _
              simp only [hr, ↓reduceIte, hph1])
        · have hph2 : s.phase = 2 := by omega
          by_cases hcond : s.mStart ≤ w.length ∧ w.length ≤ s.tick ∧ bud ≤ s.tick
          · cases hEvA : evalProg s.tick pA w with
            | none =>
                exact hStayCase (by
                  unfold llr81ThinStep
                  simp only [hph0, hph1, ↓reduceIte]
                  change (if s.mStart ≤ w.length ∧ w.length ≤ s.tick ∧ bud ≤ s.tick then
                    match evalProg s.tick pA w with
                    | none => LLR81ThinState.mk s.e s.phase s.mStart s.lastOnEnd (s.testIdx + 1) (s.tick + 1)
                    | some (outA, _) =>
                        let pb := match evalProg bud (decodeProg progCode) w with
                          | none => false | some (outP, _) => toBool outP
                        if toBool outA != pb then
                          LLR81ThinState.mk (s.e + 1) 0 (s.tick + 1) s.lastOnEnd 0 (s.tick + 1)
                        else LLR81ThinState.mk s.e s.phase s.mStart s.lastOnEnd (s.testIdx + 1) (s.tick + 1)
                  else LLR81ThinState.mk s.e s.phase s.mStart s.lastOnEnd (s.testIdx + 1) (s.tick + 1)) = _
                  simp only [hcond, ↓reduceIte, hEvA]; rfl)
            | some rA =>
                rcases rA with ⟨outA, sA⟩
                set pBit := match evalProg bud (decodeProg progCode) w with
                  | none => false | some (outP, _) => toBool outP
                have hStepExp : llr81ThinStep pA pF s =
                    if toBool outA != pBit then
                      LLR81ThinState.mk (s.e + 1) 0 (s.tick + 1) s.lastOnEnd 0 (s.tick + 1)
                    else LLR81ThinState.mk s.e s.phase s.mStart s.lastOnEnd (s.testIdx + 1) (s.tick + 1) := by
                  unfold llr81ThinStep
                  simp only [hph0, hph1, ↓reduceIte]
                  change (if s.mStart ≤ w.length ∧ w.length ≤ s.tick ∧ bud ≤ s.tick then
                    match evalProg s.tick pA w with
                    | none => LLR81ThinState.mk s.e s.phase s.mStart s.lastOnEnd (s.testIdx + 1) (s.tick + 1)
                    | some (outA, _) =>
                        let pb := match evalProg bud (decodeProg progCode) w with
                          | none => false | some (outP, _) => toBool outP
                        if toBool outA != pb then
                          LLR81ThinState.mk (s.e + 1) 0 (s.tick + 1) s.lastOnEnd 0 (s.tick + 1)
                        else LLR81ThinState.mk s.e s.phase s.mStart s.lastOnEnd (s.testIdx + 1) (s.tick + 1)
                  else LLR81ThinState.mk s.e s.phase s.mStart s.lastOnEnd (s.testIdx + 1) (s.tick + 1)) = _
                  simp only [hcond, ↓reduceIte, hEvA, pBit]; rfl
                by_cases hneq : (toBool outA != pBit) = true
                · have hAdv : llr81ThinStep pA pF s =
                      ⟨s.e + 1, 0, s.tick + 1, s.lastOnEnd, 0, s.tick + 1⟩ := by
                    rw [hStepExp]; simp only [hneq, ↓reduceIte]
                  rw [hNext, hAdv]
                  refine ⟨fun m hm1 hm2 => ?_, fun h => by simp at h, fun k hk => ?_⟩
                  · dsimp only at hm1
                    have hmn : m = n + 1 := by omega
                    subst hmn; rw [hNext, hAdv]; exact ⟨rfl, rfl⟩
                  · dsimp only [thinRank] at hk
                    by_cases hklt : k < thinRank s
                    · exact hDone k hklt
                    · have hkeq : k = 3 * s.e + 2 := by dsimp only [thinRank] at hklt; omega
                      subst hkeq
                      refine ⟨fun h0 => by omega, fun h1 => by omega, fun _ => ?_⟩
                      refine ⟨w, ?_, ?_⟩
                      · have hsp := (hSpan w.length hcond.1 (by omega)).2
                        simp [llr81ThinFilter, hsp, hph2]
                      · obtain ⟨FA, sFA, hFA⟩ := hA w
                        have hdet := (evalProg_det hEvA hFA).1
                        have htoA : toBool outA = A w := by rw [hdet]; simp
                        have hbudEq : bud = polyBound c kExp w.length :=
                          Nat.min_eq_left (by have := hcond.2.2; dsimp only [bud] at this; omega)
                        have hpBitEq : pBit = clockedP s.e w := by
                          change (match evalProg bud (decodeProg (unpackP s.e).1) w with
                            | none => false | some (outP, _) => toBool outP) =
                            (match evalProg (polyBound (unpackP s.e).2.1 (unpackP s.e).2.2 w.length)
                              (decodeProg (unpackP s.e).1) w with
                            | none => false | some (outP, _) => toBool outP)
                          rw [hbudEq]
                        rw [show (3 * s.e + 2) / 3 = s.e from by omega]
                        intro heq
                        rw [htoA, hpBitEq, heq] at hneq
                        simp at hneq
                · exact hStayCase (by rw [hStepExp]; simp [hneq])
          · exact hStayCase (by
              unfold llr81ThinStep
              simp only [hph0, hph1, ↓reduceIte]
              change (if s.mStart ≤ w.length ∧ w.length ≤ s.tick ∧ bud ≤ s.tick then
                match evalProg s.tick pA w with
                | none => LLR81ThinState.mk s.e s.phase s.mStart s.lastOnEnd (s.testIdx + 1) (s.tick + 1)
                | some (outA, _) =>
                    let pb := match evalProg bud (decodeProg progCode) w with
                      | none => false | some (outP, _) => toBool outP
                    if toBool outA != pb then
                      LLR81ThinState.mk (s.e + 1) 0 (s.tick + 1) s.lastOnEnd 0 (s.tick + 1)
                    else LLR81ThinState.mk s.e s.phase s.mStart s.lastOnEnd (s.testIdx + 1) (s.tick + 1)
              else LLR81ThinState.mk s.e s.phase s.mStart s.lastOnEnd (s.testIdx + 1) (s.tick + 1)) = _
              simp only [hcond, ↓reduceIte])

/-- Unbounded stage-rank progression of `llr81ThinState` whenever `A ∉ InP` and `f` is
computable, monotone, and unbounded. -/
theorem llr81ThinState_unbounded {pA pF : LLRProg} {A : Lang} {f : Nat → Nat}
    (hA : DecidedBy pA A) (hNotP : ¬ PolyTimeLang A)
    (hF : ComputesNatBits pF f) (hfUnb : ∀ M : Nat, ∃ N : Nat, ∀ n ≥ N, M ≤ f n) :
    ∀ K : Nat, ∃ n : Nat, K < thinRank (llr81ThinState pA pF n) := by
  intro K
  by_contra hbdd
  push Not at hbdd
  have hexMax : ∃ rkMax ≤ K, (∃ n₀, thinRank (llr81ThinState pA pF n₀) = rkMax) ∧
      ∀ n, thinRank (llr81ThinState pA pF n) ≤ rkMax := by
    have hP : ∀ M : Nat, (∀ n, thinRank (llr81ThinState pA pF n) ≤ M) →
        ∃ rkMax ≤ M, (∃ n₀, thinRank (llr81ThinState pA pF n₀) = rkMax) ∧
          ∀ n, thinRank (llr81ThinState pA pF n) ≤ rkMax := by
      intro M
      induction M with
      | zero => intro hM; exact ⟨0, Nat.le_refl 0, ⟨0, rfl⟩, hM⟩
      | succ M ih =>
          intro hM
          by_cases hhit : ∃ n₀, thinRank (llr81ThinState pA pF n₀) = M + 1
          · exact ⟨M + 1, Nat.le_refl _, hhit, hM⟩
          · push Not at hhit
            have hM' : ∀ n, thinRank (llr81ThinState pA pF n) ≤ M := fun n => by
              have := hM n; have := hhit n; omega
            obtain ⟨rkMax, hle, h1, h2⟩ := ih hM'
            exact ⟨rkMax, Nat.le_succ_of_le hle, h1, h2⟩
    exact hP K hbdd
  obtain ⟨rkMax, _, ⟨n₀, hn₀⟩, hmax⟩ := hexMax
  have hFreeze : ∀ j : Nat,
      (llr81ThinState pA pF (n₀ + j)).e = (llr81ThinState pA pF n₀).e ∧
      (llr81ThinState pA pF (n₀ + j)).phase = (llr81ThinState pA pF n₀).phase ∧
      (llr81ThinState pA pF (n₀ + j)).mStart = (llr81ThinState pA pF n₀).mStart ∧
      (llr81ThinState pA pF (n₀ + j)).lastOnEnd = (llr81ThinState pA pF n₀).lastOnEnd ∧
      (llr81ThinState pA pF (n₀ + j)).testIdx = (llr81ThinState pA pF n₀).testIdx + j := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
        rcases ih with ⟨he, hph, hm, hlo, hi⟩
        have hphLe := (llr81ThinState_bounds pA pF (n₀ + j)).2.1
        have hrk : thinRank (llr81ThinState pA pF (n₀ + j)) = rkMax := by
          unfold thinRank at hn₀ ⊢; omega
        have hEqRk : thinRank (llr81ThinState pA pF (n₀ + j + 1)) = rkMax := by
          have hge : rkMax ≤ thinRank (llr81ThinState pA pF (n₀ + j + 1)) := by
            rw [← hrk]; exact (llr81ThinState_rank_step pA pF (n₀ + j)).1
          have hle := hmax (n₀ + j + 1)
          omega
        set s := llr81ThinState pA pF (n₀ + j)
        have hstep : llr81ThinState pA pF (n₀ + j + 1) = llr81ThinStep pA pF s := rfl
        have hstep' : thinRank (llr81ThinStep pA pF s) = thinRank s := by
          rw [← hstep, hEqRk, hrk]
        have hStay :
            llr81ThinStep pA pF s =
              ⟨s.e, s.phase, s.mStart, s.lastOnEnd, s.testIdx + 1, s.tick + 1⟩ := by
          unfold llr81ThinStep at hstep' ⊢
          unfold thinRank at hstep'
          dsimp only at hstep' ⊢
          split_ifs at hstep' ⊢ with h0 hc0 h1 hr1 hc2
          · cases hEv : evalProg s.tick pA (unrankWord (Nat.unpair s.testIdx).1) with
            | none => simp [hEv, h0]
            | some rA =>
                simp only [hEv] at hstep' ⊢
                split_ifs at hstep' ⊢
                · dsimp only at hstep'; omega
                · simp [h0]
          · simp [h0]
          · cases hEv : evalProg s.tick pF (unary (Nat.unpair s.testIdx).1) with
            | none => simp [hEv, h1]
            | some rF =>
                simp only [hEv] at hstep' ⊢
                split_ifs at hstep' ⊢
                · dsimp only at hstep'; omega
                · simp [h1]
          · simp [h1]
          · cases hEv : evalProg s.tick pA (unrankWord (Nat.unpair s.testIdx).1) with
            | none => simp [hEv]
            | some rA =>
                simp only [hEv] at hstep' ⊢
                split_ifs at hstep' ⊢
                · dsimp only at hstep'; omega
                · rfl
          · rfl
        have hadd : n₀ + (j + 1) = n₀ + j + 1 := by omega
        rw [hadd, hstep, hStay]
        exact ⟨he, hph, hm, hlo, by dsimp only; omega⟩
  set e₀ := (llr81ThinState pA pF n₀).e
  set ph₀ := (llr81ThinState pA pF n₀).phase
  set m₀ := (llr81ThinState pA pF n₀).mStart
  set lo₀ := (llr81ThinState pA pF n₀).lastOnEnd
  set idx₀ := (llr81ThinState pA pF n₀).testIdx
  have hph₀Le : ph₀ ≤ 2 := (llr81ThinState_bounds pA pF n₀).2.1
  by_cases hph1 : ph₀ = 1
  · -- Phase 1 (GAP): `f` is unbounded so eventually `2 ^ (lo₀ + 1) ≤ f m`, advancing to phase 2
    obtain ⟨N, hN⟩ := hfUnb (2 ^ (lo₀ + 1))
    obtain ⟨FF, sFF, hFF⟩ := hF N
    let b := idx₀ + N + FF
    let idx := Nat.pair N b
    have hb_le : b ≤ idx := by
      have h := Nat.unpair_right_le idx
      simpa [idx, Nat.unpair_pair] using h
    let j := idx - idx₀
    have hfr := hFreeze j
    have htick := (llr81ThinState_bounds pA pF (n₀ + j)).1
    set s := llr81ThinState pA pF (n₀ + j)
    have hs_e : s.e = e₀ := hfr.1
    have hs_ph : s.phase = 1 := by rw [hfr.2.1]; exact hph1
    have hs_lo : s.lastOnEnd = lo₀ := hfr.2.2.2.1
    have hs_idx : s.testIdx = idx := by omega
    have hs_tick : s.tick = n₀ + j := htick
    have hrEq : (Nat.unpair s.testIdx).1 = N := by simp [hs_idx, idx, Nat.unpair_pair]
    have hEvF : evalProg s.tick pF (unary N) = some (natToBits (f N), sFF) :=
      evalProg_mono (by omega : FF ≤ s.tick) hFF
    have hlen : s.lastOnEnd + 2 ≤ (natToBits (f N)).length := by
      rw [hs_lo]
      exact natToBits_length_ge_of_two_pow_le (hN N (Nat.le_refl N))
    have hAdv : thinRank (llr81ThinState pA pF (n₀ + j + 1)) = rkMax + 1 := by
      change thinRank (llr81ThinStep pA pF s) = rkMax + 1
      unfold llr81ThinStep
      dsimp only
      have hne0 : s.phase ≠ 0 := by omega
      rw [hrEq]
      simp only [hne0, hs_ph, Nat.one_ne_zero, ↓reduceIte, show N ≤ s.tick from by omega, hEvF, hlen]
      have hrkEq : rkMax = 3 * e₀ + 1 := by
        rw [← hn₀]; unfold thinRank; dsimp only [e₀, ph₀] at hph1 ⊢; omega
      dsimp only [thinRank]
      rw [hs_e, hrkEq]
    have hle := hmax (n₀ + j + 1)
    omega
  · -- Phase 0 or 2: since `A ∉ PolyTimeLang`, pick a disagreement witness `w` with `|w| ≥ m₀`
    have hexWit : ∃ w : Word, m₀ ≤ w.length ∧ A w ≠ clockedP e₀ w := by
      by_contra hall
      push Not at hall
      apply hNotP
      exact polyTimeLang_of_finiteSymmDiff ⟨m₀, hall⟩ (clockedP_inP e₀)
    obtain ⟨w, hwm₀, hwNeq⟩ := hexWit
    obtain ⟨FA, sFA, hFA⟩ := hA w
    let bud := polyBound (unpackP e₀).2.1 (unpackP e₀).2.2 w.length
    let b := idx₀ + w.length + FA + bud
    let idx := Nat.pair (rankWord w) b
    have hb_le : b ≤ idx := by
      have h := Nat.unpair_right_le idx
      simpa [idx, Nat.unpair_pair] using h
    let j := idx - idx₀
    have hfr := hFreeze j
    have htick := (llr81ThinState_bounds pA pF (n₀ + j)).1
    set s := llr81ThinState pA pF (n₀ + j)
    have hs_e : s.e = e₀ := hfr.1
    have hs_ph : s.phase = ph₀ := hfr.2.1
    have hs_m : s.mStart = m₀ := hfr.2.2.1
    have hs_idx : s.testIdx = idx := by omega
    have hs_tick : s.tick = n₀ + j := htick
    have hunrank : unrankWord (Nat.unpair s.testIdx).1 = w := by
      rw [hs_idx, show (Nat.unpair idx).1 = rankWord w from by simp [idx, Nat.unpair_pair]]
      exact unrankWord_rankWord w
    have hbudLe : bud ≤ s.tick := by omega
    have hbudMin : min (polyBound (unpackP s.e).2.1 (unpackP s.e).2.2 w.length) (s.tick + 1) =
        bud := by
      rw [hs_e]; exact Nat.min_eq_left (le_trans hbudLe (Nat.le_succ _))
    have hcond : s.mStart ≤ w.length ∧ w.length ≤ s.tick ∧
        min (polyBound (unpackP s.e).2.1 (unpackP s.e).2.2 w.length) (s.tick + 1) ≤ s.tick := by
      rw [hbudMin]; omega
    have hEvA : evalProg s.tick pA w = some ([A w], sFA) :=
      evalProg_mono (by omega : FA ≤ s.tick) hFA
    have hneB : (toBool [A w] != clockedP e₀ w) = true := by
      rw [toBool_singleton]
      cases h1 : A w <;> cases h2 : clockedP e₀ w <;> simp_all
    have hAdv : thinRank (llr81ThinState pA pF (n₀ + j + 1)) = rkMax + 1 := by
      change thinRank (llr81ThinStep pA pF s) = rkMax + 1
      by_cases hph0 : ph₀ = 0
      · have hsph0 : s.phase = 0 := by omega
        unfold llr81ThinStep
        dsimp only
        rw [hunrank]
        simp only [hsph0, ↓reduceIte, hcond, hEvA]
        rw [hbudMin, hs_e]
        change thinRank (if (toBool [A w] != clockedP e₀ w) = true then
          LLR81ThinState.mk e₀ 1 (s.tick + 1) s.tick 0 (s.tick + 1) else _) = rkMax + 1
        simp only [hneB, ↓reduceIte, thinRank]
        unfold thinRank at hn₀; omega
      · have hsph2 : s.phase = 2 := by omega
        have hne0 : s.phase ≠ 0 := by omega
        have hne1 : s.phase ≠ 1 := by omega
        unfold llr81ThinStep
        dsimp only
        rw [hunrank]
        simp only [hne0, hne1, ↓reduceIte, hcond, hEvA]
        rw [hbudMin, hs_e]
        change thinRank (if (toBool [A w] != clockedP e₀ w) = true then
          LLR81ThinState.mk (e₀ + 1) 0 (s.tick + 1) s.lastOnEnd 0 (s.tick + 1) else _) = rkMax + 1
        simp only [hneB, ↓reduceIte, thinRank]
        unfold thinRank at hn₀; omega
    have hle := hmax (n₀ + j + 1)
    omega

/-- **Flagship Theorem 3 (`llr81_low_density_nonP_gap_split`):**
Effective Landweber–Lipton–Robertson gap-thinning theorem: for any recursive language `A ∉ InP`
and any computable monotone unbounded density schedule `f`, there exists `G ∈ InP` splitting `A`
into non-`P` halves `A ∩ G ∉ InP` and `A \ G ∉ InP` (staying in `NP \ P` whenever `A ∈ NP \ P`)
such that for every `M : Nat`, `A ∩ G` admits a zero-gap `(a, b]` with `M ≤ a < b`,
`(A ∩ G) x = false` on `(a, b]`, and `census (A ∩ G) b ≤ census G b ≤ f b`. -/
theorem llr81_low_density_nonP_gap_split {A : Lang} {pF : LLRProg} {f : Nat → Nat}
    (hRec : RecursiveLang A) (hNotP : ¬ PolyTimeLang A)
    (hF : ComputesNatBits pF f) (hf : UnboundedMonotone f) :
    ∃ G : Lang, PolyTimeLang G ∧
      ¬ PolyTimeLang (langInter A G) ∧
      ¬ PolyTimeLang (langDiff A G) ∧
      (NPLang A → NPLang (langInter A G) ∧ NPLang (langDiff A G)) ∧
      (∀ M : Nat, ∃ a b : Nat, M ≤ a ∧ a < b ∧
        (∀ x : Word, a < x.length → x.length ≤ b → langInter A G x = false) ∧
        census (langInter A G) b ≤ census G b ∧ census G b ≤ f b) := by
  obtain ⟨pA, hA⟩ := hRec
  let G := llr81ThinFilter pA pF
  have hG : PolyTimeLang G := llr81ThinFilter_inP pA pF
  have hInterNotP : ¬ PolyTimeLang (langInter A G) := by
    intro hI
    obtain ⟨e, he⟩ := exists_clockedP_of_inP hI
    obtain ⟨n, hn⟩ := llr81ThinState_unbounded hA hNotP hF hf.2 (3 * e)
    obtain ⟨w, hwG, hwNeq⟩ := ((llr81ThinState_inv hA hF hf.1 n).2.2 (3 * e) hn).1 (by omega)
    rw [show (3 * e) / 3 = e from by omega] at hwNeq
    apply hwNeq
    have h1 := he w
    simp [langInter, G, hwG] at h1
    exact h1.symm
  have hDiffNotP : ¬ PolyTimeLang (langDiff A G) := by
    intro hD
    obtain ⟨e, he⟩ := exists_clockedP_of_inP hD
    obtain ⟨n, hn⟩ := llr81ThinState_unbounded hA hNotP hF hf.2 (3 * e + 2)
    obtain ⟨w, hwG, hwNeq⟩ := ((llr81ThinState_inv hA hF hf.1 n).2.2 (3 * e + 2) hn).2.2 (by omega)
    rw [show (3 * e + 2) / 3 = e from by omega] at hwNeq
    apply hwNeq
    have h1 := he w
    simp [langDiff, G, hwG] at h1
    exact h1.symm
  refine ⟨G, hG, hInterNotP, hDiffNotP,
    fun hNP => ⟨npLang_inter_inP hNP hG, npLang_diff_inP hNP hG⟩, fun M => ?_⟩
  obtain ⟨n, hn⟩ := llr81ThinState_unbounded hA hNotP hF hf.2 (3 * M + 1)
  obtain ⟨a, b, hMa, hab, hGfalse, hCens⟩ :=
    ((llr81ThinState_inv hA hF hf.1 n).2.2 (3 * M + 1) hn).2.1 (by omega)
  rw [show (3 * M + 1) / 3 = M from by omega] at hMa
  refine ⟨a, b, hMa, hab, fun x h1 h2 => ?_, ?_, hCens⟩
  · simp [langInter, G, hGfalse x h1 h2]
  · exact census_le_of_subset (fun x hx => by simp [langInter] at hx; exact hx.2) b

/-- Concrete logarithmic density schedule `n ↦ Nat.log 2 (n + 2)`. -/
def logDensitySchedule (n : Nat) : Nat := Nat.log 2 (n + 2)

/-- Exact bit-length relation: `(natToBits (n + 2)).length = Nat.log 2 (n + 2) + 1`. -/
theorem natToBits_length_eq_log_succ (n : Nat) :
    (natToBits (n + 2)).length = Nat.log 2 (n + 2) + 1 := by
  have h1 : 2 ^ ((natToBits (n + 2)).length - 1) ≤ n + 2 :=
    two_pow_pred_natToBits_length_le (by omega)
  have h2 : n + 2 < 2 ^ (natToBits (n + 2)).length := lt_two_pow_natToBits_length (n + 2)
  have hlenPos : 1 ≤ (natToBits (n + 2)).length := by
    have : natToBits (n + 2) ≠ [] := by simp [natToBits]
    cases h : natToBits (n + 2) with
    | nil => exact (this h).elim
    | cons _ _ => simp
  have hlogGe : (natToBits (n + 2)).length - 1 ≤ Nat.log 2 (n + 2) :=
    (Nat.le_log_iff_pow_le (by decide) (by omega)).mpr h1
  have hlogLt : Nat.log 2 (n + 2) < (natToBits (n + 2)).length :=
    (Nat.log_lt_iff_lt_pow (by decide) (by omega)).mpr h2
  omega

/-- Concrete `LLRProg` computing `natToBits (Nat.log 2 (m + 2))` on input `unary m`. -/
def logScheduleProg : LLRProg :=
  .unary .natToBitsOp (.unary .tailW
    (.unary .natToBitsOp (.unary (.consBit true) (.unary (.consBit true) .id))))

/-- `logScheduleProg` computes `logDensitySchedule` in polynomial time (`ComputesNatBits`). -/
theorem logScheduleProg_computes : ComputesNatBits logScheduleProg logDensitySchedule := by
  have hFn : PolyTimeFn (fun x => natToBits ((natToBits (x.length + 2)).tail.length)) := by
    have h1 := PolyTimeFn.unary (.consBit true) (PolyTimeFn.unary (.consBit true) PolyTimeFn.id)
    have h2 := PolyTimeFn.unary .natToBitsOp h1
    have h3 := PolyTimeFn.unary .tailW h2
    have h4 := PolyTimeFn.unary .natToBitsOp h3
    exact h4.congr fun x => by simp [evalUnaryOp]
  intro m
  have htail : (natToBits (m + 2)).tail.length = logDensitySchedule m := by
    rw [List.length_tail, natToBits_length_eq_log_succ]
    simp [logDensitySchedule]
  -- Evaluate `logScheduleProg` directly on `unary m`
  have hStep1 : evalProg 1 .id (unary m) = some (unary m, 1) := by simp [evalProg]
  have hStep2 : evalProg (m + 3) (.unary (.consBit true) .id) (unary m) =
      some (unary (m + 1), m + 2) := by
    rw [show m + 3 = (m + 2) + 1 from rfl, evalProg,
      evalProg_mono (by omega : 1 ≤ m + 2) hStep1]
    dsimp only [evalUnaryOp]; simp only [unary_length]
    exact guardSteps_eq_some.mpr ⟨by omega, rfl, by omega⟩
  have hStep3 : evalProg (2 * m + 5)
      (.unary (.consBit true) (.unary (.consBit true) .id)) (unary m) =
      some (unary (m + 2), 2 * m + 4) := by
    rw [show 2 * m + 5 = (2 * m + 4) + 1 from rfl, evalProg,
      evalProg_mono (by omega : m + 3 ≤ 2 * m + 4) hStep2]
    dsimp only [evalUnaryOp]; simp only [unary_length]
    exact guardSteps_eq_some.mpr ⟨by omega, rfl, by omega⟩
  have hStep4 : evalProg (3 * m + 8)
      (.unary .natToBitsOp (.unary (.consBit true) (.unary (.consBit true) .id))) (unary m) =
      some (natToBits (m + 2), 3 * m + 7) := by
    rw [show 3 * m + 8 = (3 * m + 7) + 1 from rfl, evalProg,
      evalProg_mono (by omega : 2 * m + 5 ≤ 3 * m + 7) hStep3]
    dsimp only [evalUnaryOp]; simp only [unary_length]
    exact guardSteps_eq_some.mpr ⟨by omega, rfl, by omega⟩
  have hlen4 : (natToBits (m + 2)).length ≤ m + 2 := natToBits_length_le (m + 2)
  have hStep5 : evalProg (4 * m + 11)
      (.unary .tailW (.unary .natToBitsOp
        (.unary (.consBit true) (.unary (.consBit true) .id)))) (unary m) =
      some ((natToBits (m + 2)).tail, 3 * m + 7 + (natToBits (m + 2)).length + 1) := by
    rw [show 4 * m + 11 = (4 * m + 10) + 1 from rfl, evalProg,
      evalProg_mono (by omega : 3 * m + 8 ≤ 4 * m + 10) hStep4]
    dsimp only [evalUnaryOp]
    exact guardSteps_eq_some.mpr ⟨by omega, rfl, rfl⟩
  have hlen5 : (natToBits (m + 2)).tail.length ≤ m + 2 := by
    rw [List.length_tail]; omega
  refine ⟨5 * m + 15,
    3 * m + 7 + (natToBits (m + 2)).length + 1 + (natToBits (m + 2)).tail.length + 1, ?_⟩
  rw [show 5 * m + 15 = (5 * m + 14) + 1 from rfl, logScheduleProg, evalProg,
    evalProg_mono (by omega : 4 * m + 11 ≤ 5 * m + 14) hStep5]
  dsimp only [evalUnaryOp]
  rw [htail]
  exact guardSteps_eq_some.mpr ⟨by omega, rfl, rfl⟩

/-- `logDensitySchedule` is monotone and unbounded. -/
theorem logDensitySchedule_unboundedMonotone : UnboundedMonotone logDensitySchedule := by
  refine ⟨fun a b hab => Nat.log_mono_right (by omega), fun M => ⟨2 ^ M, fun n hn => ?_⟩⟩
  unfold logDensitySchedule
  exact (Nat.le_log_iff_pow_le (by decide) (by omega)).mpr (by omega)

/-- **Logarithmic-Density Gap-Splitting Corollary for `NP \ P`:**
Every language `A ∈ InNP \ InP` admits `G ∈ InP` such that `B₁ = A ∩ G ∈ InNP \ InP`,
`B₂ = A \ G ∈ InNP \ InP`, and `B₁` hits infinitely many `O(log n)`-sparse checkpoints
`census B₁ b ≤ Nat.log 2 (b + 2)` preceded by arbitrarily long empty gaps `(a, b]`. -/
theorem llr81_log_sparse_interval_np_nonP {A : Lang}
    (hNP : NPLang A) (hNotP : ¬ PolyTimeLang A) :
    ∃ G : Lang, PolyTimeLang G ∧
      NPLang (langInter A G) ∧ ¬ PolyTimeLang (langInter A G) ∧
      NPLang (langDiff A G) ∧ ¬ PolyTimeLang (langDiff A G) ∧
      (∀ M : Nat, ∃ a b : Nat, M ≤ a ∧ a < b ∧
        (∀ x : Word, a < x.length → x.length ≤ b → langInter A G x = false) ∧
        census (langInter A G) b ≤ Nat.log 2 (b + 2)) := by
  obtain ⟨G, hG, hI, hD, hNPboth, hGaps⟩ :=
    llr81_low_density_nonP_gap_split (npLang_implies_recursiveLang hNP) hNotP
      logScheduleProg_computes logDensitySchedule_unboundedMonotone
  rcases hNPboth hNP with ⟨hNPI, hNPD⟩
  refine ⟨G, hG, hNPI, hI, hNPD, hD, fun M => ?_⟩
  obtain ⟨a, b, hMa, hab, hF, hc1, hc2⟩ := hGaps M
  exact ⟨a, b, hMa, hab, hF, le_trans hc1 hc2⟩

/-! ## Section 2: `P`-Paddability, Universal `NP`-Completeness, and `P`-Immunity -/

/-- Berman–Hartmanis `P`-paddability: `A` admits a polynomial-time pairing/padding function `pad`
preserving membership (`A (pad x y) = A x`) with a polynomial-time decoder `unpad` recovering
`pairWord x y`. -/
def IsPPaddable (A : Lang) : Prop :=
  ∃ pad : Word → Word → Word,
    PolyTimeFn (fun z => pad (fstWord z) (sndWord z)) ∧
    ∃ unpad : Word → Word,
      PolyTimeFn unpad ∧
      (∀ x y : Word, A (pad x y) = A x) ∧
      (∀ x y : Word, unpad (pad x y) = pairWord x y)

/-- Canonical `P`-paddable cylinder `cyl A := { pairWord x y | x ∈ A }` (tested via `fstWord`). -/
def cyl (A : Lang) : Lang := fun w => A (fstWord w)

/-- Every cylinder `cyl A` is `P`-paddable. -/
theorem cyl_isPPaddable (A : Lang) : IsPPaddable (cyl A) := by
  refine ⟨fun x y => pairWord (fstWord x) (pairWord x y), ?_, sndWord,
    PolyTimeFn.unary .sndW PolyTimeFn.id, ?_, ?_⟩
  · have hFst := PolyTimeFn.unary .fstW PolyTimeFn.id
    have hSnd := PolyTimeFn.unary .sndW PolyTimeFn.id
    exact PolyTimeFn.bin .pairW (PolyTimeFn.unary .fstW hFst) (PolyTimeFn.bin .pairW hFst hSnd)
  · intro x y; simp [cyl]
  · intro x y; simp

/-- Every language `A` is `≤_m^p`-equivalent to its `P`-paddable cylinder `cyl A`. -/
theorem cyl_polyManyOneEquiv (A : Lang) : PolyManyOneRed A (cyl A) ∧ PolyManyOneRed (cyl A) A := by
  refine ⟨⟨fun x => pairWord x [], PolyTimeFn.bin .pairW PolyTimeFn.id (PolyTimeFn.const []),
      fun x => by simp [cyl]⟩,
    ⟨fstWord, PolyTimeFn.unary .fstW PolyTimeFn.id, fun w => rfl⟩⟩

/-- Cylinder preserves `PolyTimeLang` in both directions. -/
theorem cyl_inP_iff (A : Lang) : PolyTimeLang (cyl A) ↔ PolyTimeLang A :=
  ⟨polyTimeLang_of_polyManyOneRed (cyl_polyManyOneEquiv A).1,
   polyTimeLang_of_polyManyOneRed (cyl_polyManyOneEquiv A).2⟩

/-- Cylinder preserves `NPLang` in both directions. -/
theorem cyl_inNP_iff (A : Lang) : NPLang (cyl A) ↔ NPLang A :=
  ⟨npLang_of_polyManyOneRed (cyl_polyManyOneEquiv A).1,
   npLang_of_polyManyOneRed (cyl_polyManyOneEquiv A).2⟩

/-- Cylinder preserves `RecursiveLang`. -/
theorem cyl_recursiveLang {A : Lang} (hRec : RecursiveLang A) : RecursiveLang (cyl A) := by
  obtain ⟨pA, hA⟩ := hRec
  refine ⟨.comp pA (.unary .fstW .id), fun w => ?_⟩
  obtain ⟨FA, sA, hevA⟩ := hA (fstWord w)
  have hId : evalProg 1 .id w = some (w, 1) := by simp [evalProg]
  have hFst : evalProg (w.length + 3) (.unary .fstW .id) w = some (fstWord w, w.length + 2) := by
    rw [show w.length + 3 = (w.length + 2) + 1 from rfl, evalProg,
      evalProg_mono (by omega : 1 ≤ w.length + 2) hId]
    dsimp only [evalUnaryOp]
    exact guardSteps_eq_some.mpr ⟨by omega, rfl, by omega⟩
  let F := max (w.length + 3) FA + (w.length + 2) + sA + 1
  refine ⟨F + 1, (w.length + 2) + sA + 1, ?_⟩
  rw [evalProg, evalProg_mono (by omega : w.length + 3 ≤ F) hFst]; dsimp only
  rw [evalProg_mono (by omega : FA ≤ F) hevA]; dsimp only
  exact guardSteps_eq_some.mpr ⟨by omega, rfl, rfl⟩

/-- **Flagship Theorem 4a (`llr81_paddable_has_infinite_p_subset`):**
Every nonempty `P`-paddable language `A` contains an infinite `PolyTimeLang` subset `B ⊆ A`,
and therefore cannot be `P`-immune (`¬ IsPImmune A`). -/
theorem llr81_paddable_has_infinite_p_subset {A : Lang}
    (hPad : IsPPaddable A) (hNonEmpty : ∃ x₀ : Word, A x₀ = true) :
    (∃ B : Lang, PolyTimeLang B ∧ LangSubset B A ∧ IsInfinite B) ∧ ¬ IsPImmune A := by
  obtain ⟨pad, hPadFn, unpad, hUnpadFn, hPres, hInv⟩ := hPad
  obtain ⟨x₀, hx₀⟩ := hNonEmpty
  let B : Lang := fun w => pad x₀ (sndWord (unpad w)) == w
  have hB_inP : PolyTimeLang B := by
    have hPair : PolyTimeFn (fun w => pairWord x₀ (sndWord (unpad w))) :=
      PolyTimeFn.bin .pairW (PolyTimeFn.const x₀) (PolyTimeFn.unary .sndW hUnpadFn)
    have hPadEval : PolyTimeFn (fun w => pad x₀ (sndWord (unpad w))) :=
      (hPadFn.comp hPair).congr fun w => by simp
    exact polyTimeLang_of_polyTimeFn (PolyTimeFn.bin .eqW hPadEval PolyTimeFn.id)
      fun w => by simp [evalBinOp, B]
  have hB_sub : LangSubset B A := by
    intro w hw
    have heq : pad x₀ (sndWord (unpad w)) = w := by simpa [B] using hw
    rw [← heq, hPres]
    exact hx₀
  have hPadMem : ∀ y : Word, B (pad x₀ y) = true := by
    intro y
    simp [B, hInv x₀ y]
  have hPadInj : ∀ y₁ y₂ : Word, pad x₀ y₁ = pad x₀ y₂ → y₁ = y₂ := by
    intro y₁ y₂ heq
    have h1 := congrArg unpad heq
    rw [hInv, hInv] at h1
    exact (pairWord_injective h1).2
  have hB_inf : IsInfinite B := by
    intro n
    by_contra hAllShort
    push Not at hAllShort
    have hShort : ∀ y ∈ wordsOfLen (n + 1), (pad x₀ y).length ≤ n := by
      intro y _
      have hnot := hAllShort (pad x₀ y)
      by_contra hgt
      exact hnot (by omega) (hPadMem y)
    have hCard : (wordsOfLen (n + 1)).toFinset.card ≤ (wordsOfLenLE n).toFinset.card := by
      refine Finset.card_le_card_of_injOn (fun y => pad x₀ y) ?_ ?_
      · intro y hy
        simp only [Finset.mem_coe, List.mem_toFinset, mem_wordsOfLenLE_iff]
        exact hShort y (List.mem_toFinset.mp hy)
      · intro y₁ _ y₂ _ heq
        exact hPadInj y₁ y₂ heq
    rw [List.toFinset_card_of_nodup (wordsOfLen_nodup (n + 1)),
      List.toFinset_card_of_nodup (wordsOfLenLE_nodup n),
      wordsOfLen_length, wordsOfLenLE_length] at hCard
    have hpos : 1 ≤ 2 ^ (n + 1) := Nat.one_le_two_pow
    omega
  refine ⟨⟨B, hB_inP, hB_sub, hB_inf⟩, ?_⟩
  intro hImm
  exact not_isInfinite_of_isFinite (hImm.2 B hB_sub hB_inP) hB_inf

/-- Every nonempty `P`-paddable language is non-sparse (`¬ IsSparse A`). -/
theorem llr81_paddable_not_sparse {A : Lang}
    (hPad : IsPPaddable A) (hNonEmpty : ∃ x₀ : Word, A x₀ = true) :
    ¬ IsSparse A := by
  obtain ⟨pad, hPadFn, unpad, _, hPres, hInv⟩ := hPad
  obtain ⟨x₀, hx₀⟩ := hNonEmpty
  obtain ⟨cP, kP, hLenP⟩ := polyTimeFn_length_bound hPadFn
  intro hSp
  obtain ⟨cS, kS, hCens⟩ := hSp
  let c₁ := cP * (2 * x₀.length + 4) ^ kP
  let cTot := cS * (c₁ + 1) ^ kS
  let kTot := kS * kP
  obtain ⟨N, hN⟩ := exists_two_pow_gt_polyBound cTot kTot
  have hLenBound : ∀ y : Word, y.length = N → (pad x₀ y).length ≤ polyBound c₁ kP N := by
    intro y hy
    have h1 := hLenP (pairWord x₀ y)
    simp only [fstWord_pairWord, sndWord_pairWord, pairWord_length, hy] at h1
    have h2 : 2 * x₀.length + 2 + N + 1 ≤ (2 * x₀.length + 4) * (N + 1) := by nlinarith
    calc
      (pad x₀ y).length ≤ cP * (2 * x₀.length + 2 + N + 1) ^ kP := h1
      _ ≤ cP * ((2 * x₀.length + 4) * (N + 1)) ^ kP :=
            Nat.mul_le_mul_left cP (Nat.pow_le_pow_left h2 kP)
      _ = c₁ * (N + 1) ^ kP := by rw [Nat.mul_pow, ← Nat.mul_assoc]
  have hInj : Function.Injective (fun i : Fin (2 ^ N) =>
      pad x₀ ((wordsOfLen N)[i.val]'(by rw [wordsOfLen_length]; exact i.isLt))) := by
    intro i j heq
    have h1 := congrArg unpad heq
    rw [hInv, hInv] at h1
    have h2 := (pairWord_injective h1).2
    have hnd := wordsOfLen_nodup N
    exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp h2)
  have hLower : 2 ^ N ≤ census A (polyBound c₁ kP N) := by
    refine census_ge_of_inj_fin
      (fun i : Fin (2 ^ N) =>
        pad x₀ ((wordsOfLen N)[i.val]'(by rw [wordsOfLen_length]; exact i.isLt)))
      (fun i => ?_) hInj
    have hmem : (wordsOfLen N)[i.val]'(by rw [wordsOfLen_length]; exact i.isLt) ∈ wordsOfLen N :=
      List.getElem_mem _
    have hlen : ((wordsOfLen N)[i.val]'(by rw [wordsOfLen_length]; exact i.isLt)).length = N :=
      (mem_wordsOfLen_iff N _).mp hmem
    exact ⟨hLenBound _ hlen, by rw [hPres]; exact hx₀⟩
  have hUpper : census A (polyBound c₁ kP N) ≤ polyBound cTot kTot N :=
    le_trans (hCens (polyBound c₁ kP N)) (polyBound_comp_le cS kS c₁ kP N)
  have hGt := hN N (Nat.le_refl N)
  omega

/-- `NP`-completeness under polynomial-time many-one reductions (`≤_m^p`). -/
def IsNPComplete (A : Lang) : Prop :=
  NPLang A ∧ ∀ L : Lang, NPLang L → PolyManyOneRed L A

/-- Statement `P = NP` in the uniform `LLRProg` machine model. -/
def PEqualsNP : Prop := ∀ L : Lang, NPLang L → PolyTimeLang L

/-- Every `NP`-complete language is both nonempty and co-nonempty. -/
theorem isNPComplete_nontrivial {A : Lang} (hC : IsNPComplete A) :
    (∃ x₁ : Word, A x₁ = true) ∧ (∃ x₀ : Word, A x₀ = false) := by
  obtain ⟨f₁, _, hf₁⟩ := hC.2 fullLang (polyTimeLang_subset_npLang (polyTimeLang_const true))
  obtain ⟨f₀, _, hf₀⟩ := hC.2 emptyLang (polyTimeLang_subset_npLang (polyTimeLang_const false))
  exact ⟨⟨f₁ [], (hf₁ []).symm⟩, ⟨f₀ [], (hf₀ []).symm⟩⟩

/-- Concrete universal `NP`-complete language `npUniversalLang`:
on `u = pairWord (pairWord progCodeW x) (pairWord budW witLenW)`, accepts iff there exists a
witness `w` with `|w| ≤ |witLenW|` such that `decodeProg |progCodeW|` accepts `pairWord x w`
within `|budW|` steps. -/
def npUniversalLang (u : Word) : Bool :=
  let lhs := fstWord u
  let rhs := sndWord u
  let progCode := (fstWord lhs).length
  let x := sndWord lhs
  let bud := (fstWord rhs).length
  let witLen := (sndWord rhs).length
  (wordsOfLenLE witLen).any fun w =>
    match evalProg bud (decodeProg progCode) (pairWord x w) with
    | none => false
    | some (out, _) => toBool out

/-- `npUniversalLang` is `NP`-complete (`IsNPComplete npUniversalLang`). -/
theorem npUniversalLang_isNPComplete : IsNPComplete npUniversalLang := by
  constructor
  · -- Membership in `NPLang`
    let fU : Word → Word := fun z => fstWord z
    let fW : Word → Word := fun z => sndWord z
    let fLhs : Word → Word := fun z => fstWord (fU z)
    let fRhs : Word → Word := fun z => sndWord (fU z)
    let fProg : Word → Word := fun z => fstWord (fLhs z)
    let fX : Word → Word := fun z => sndWord (fLhs z)
    let fBud : Word → Word := fun z => fstWord (fRhs z)
    let fWitLen : Word → Word := fun z => sndWord (fRhs z)
    have hU : PolyTimeFn fU := PolyTimeFn.unary .fstW PolyTimeFn.id
    have hW : PolyTimeFn fW := PolyTimeFn.unary .sndW PolyTimeFn.id
    have hLhs : PolyTimeFn fLhs := PolyTimeFn.unary .fstW hU
    have hRhs : PolyTimeFn fRhs := PolyTimeFn.unary .sndW hU
    have hProg : PolyTimeFn fProg := PolyTimeFn.unary .fstW hLhs
    have hX : PolyTimeFn fX := PolyTimeFn.unary .sndW hLhs
    have hBud : PolyTimeFn fBud := PolyTimeFn.unary .fstW hRhs
    have hWitLen : PolyTimeFn fWitLen := PolyTimeFn.unary .sndW hRhs
    have hLenOk : PolyTimeLang (fun z => decide ((fW z).length ≤ (fWitLen z).length)) :=
      polyTimeLang_of_polyTimeFn (PolyTimeFn.bin .lenLe hW hWitLen)
        fun z => by simp [evalBinOp, fW, fWitLen]
    have hSim := PolyTimeFn.sim hProg (PolyTimeFn.bin .pairW hX hW) hBud
    have hSimExtract : ∀ o : Option (Word × Nat),
        LLR81SplittabilityAndDensityCore.toBool
          (if LLR81SplittabilityAndDensityCore.toBool
              (match o with | none => [false] | some (out, _) => true :: out) then
            (match o with | none => [false] | some (out, _) => true :: out).tail
           else [false]) =
        match o with | none => false | some (out, _) => LLR81SplittabilityAndDensityCore.toBool out := by
      intro o; cases o <;> simp
    have hAccept : PolyTimeLang (fun z =>
        match evalProg (fBud z).length (decodeProg (fProg z).length) (pairWord (fX z) (fW z)) with
        | none => false
        | some (out, _) => toBool out) := by
      refine polyTimeLang_of_polyTimeFn
        (PolyTimeFn.ite hSim (PolyTimeFn.unary .tailW hSim) (PolyTimeFn.const [false]))
        fun z => ?_
      dsimp only [evalUnaryOp, evalBinOp, fProg, fX, fW, fBud]
      exact hSimExtract _
    let V : Lang := fun z =>
      decide ((fW z).length ≤ (fWitLen z).length) &&
      match evalProg (fBud z).length (decodeProg (fProg z).length) (pairWord (fX z) (fW z)) with
      | none => false
      | some (out, _) => toBool out
    refine ⟨V, polyTimeLang_inter hLenOk hAccept, 1, 1, fun u => ?_⟩
    simp only [npUniversalLang, List.any_eq_true, mem_wordsOfLenLE_iff, V, fU, fW, fLhs, fRhs,
      fProg, fX, fBud, fWitLen, fstWord_pairWord, sndWord_pairWord, Bool.and_eq_true,
      decide_eq_true_eq]
    constructor
    · rintro ⟨w, hwl, hacc⟩
      have h1 : (sndWord (sndWord u)).length ≤ u.length :=
        le_trans (sndWord_length_le _) (sndWord_length_le _)
      have h2 : u.length ≤ polyBound 1 1 u.length := by simp [polyBound]
      exact ⟨w, le_trans hwl (le_trans h1 h2), hwl, hacc⟩
    · rintro ⟨w, _, hwl, hacc⟩
      exact ⟨w, hwl, hacc⟩
  · -- `NP`-hardness under `≤_m^p`
    intro L hL
    obtain ⟨V, hV, cW, kW, hspec⟩ := hL
    obtain ⟨pV, cV, kV, hpV⟩ := hV
    -- Polynomial upper bound on `(pairWord x w).length` for `|w| ≤ polyBound cW kW |x|`
    let fWitLen : Word → Word := fun x => unary (polyBound cW kW x.length)
    have hWitLen : PolyTimeFn fWitLen := polyTimeFn_unary_polyBound cW kW
    have hMaxPair : PolyTimeFn (fun x => pairWord x (fWitLen x)) :=
      PolyTimeFn.bin .pairW PolyTimeFn.id hWitLen
    have hBud : PolyTimeFn (fun x => unary (polyBound cV kV (pairWord x (fWitLen x)).length)) :=
      (polyTimeFn_unary_polyBound cV kV).comp hMaxPair
    let fRed : Word → Word := fun x =>
      pairWord (pairWord (unary (encodeProg pV)) x)
        (pairWord (unary (polyBound cV kV (pairWord x (fWitLen x)).length)) (fWitLen x))
    have hRedFn : PolyTimeFn fRed :=
      PolyTimeFn.bin .pairW
        (PolyTimeFn.bin .pairW (PolyTimeFn.const (unary (encodeProg pV))) PolyTimeFn.id)
        (PolyTimeFn.bin .pairW hBud hWitLen)
    refine ⟨fRed, hRedFn, fun x => ?_⟩
    apply Bool.eq_iff_iff.mpr
    rw [hspec x]
    simp only [npUniversalLang, fRed, fstWord_pairWord, sndWord_pairWord, unary_length,
      decodeProg_encodeProg, List.any_eq_true, mem_wordsOfLenLE_iff, fWitLen]
    constructor
    · rintro ⟨w, hwl, hVw⟩
      obtain ⟨out, s, _, hev, hto⟩ := hpV (pairWord x w)
      have hpairLe : (pairWord x w).length ≤ (pairWord x (unary (polyBound cW kW x.length))).length := by
        simp only [pairWord_length, unary_length]; omega
      have hbudLe : polyBound cV kV (pairWord x w).length ≤
          polyBound cV kV (pairWord x (unary (polyBound cW kW x.length))).length :=
        polyBound_mono cV kV hpairLe
      have hev' := evalProg_mono hbudLe hev
      refine ⟨w, hwl, ?_⟩
      rw [hev']; dsimp only; rw [hto]
      exact hVw
    · rintro ⟨w, hwl, hacc⟩
      obtain ⟨out, s, _, hev, hto⟩ := hpV (pairWord x w)
      have hpairLe : (pairWord x w).length ≤ (pairWord x (unary (polyBound cW kW x.length))).length := by
        simp only [pairWord_length, unary_length]; omega
      have hbudLe : polyBound cV kV (pairWord x w).length ≤
          polyBound cV kV (pairWord x (unary (polyBound cW kW x.length))).length :=
        polyBound_mono cV kV hpairLe
      have hev' := evalProg_mono hbudLe hev
      rw [hev'] at hacc; dsimp only at hacc; rw [hto] at hacc
      exact ⟨w, hwl, hacc⟩

/-- The cylinder `cyl npUniversalLang` is both `NP`-complete and `P`-paddable, hence contains an
infinite `InP` subset, is non-`P`-immune, and is non-sparse. -/
theorem cyl_npUniversalLang_complete_and_paddable :
    IsNPComplete (cyl npUniversalLang) ∧
    IsPPaddable (cyl npUniversalLang) ∧
    (∃ B : Lang, PolyTimeLang B ∧ LangSubset B (cyl npUniversalLang) ∧ IsInfinite B) ∧
    ¬ IsPImmune (cyl npUniversalLang) ∧
    ¬ IsSparse (cyl npUniversalLang) := by
  have hU := npUniversalLang_isNPComplete
  have hC : IsNPComplete (cyl npUniversalLang) := by
    refine ⟨(cyl_inNP_iff npUniversalLang).mpr hU.1, fun L hL => ?_⟩
    obtain ⟨f, hf, hred⟩ := hU.2 L hL
    obtain ⟨g, hg, hcg⟩ := (cyl_polyManyOneEquiv npUniversalLang).1
    exact ⟨fun x => g (f x), hg.comp hf, fun x => (hred x).trans (hcg (f x))⟩
  have hPad : IsPPaddable (cyl npUniversalLang) := cyl_isPPaddable npUniversalLang
  have hNonEmpty := (isNPComplete_nontrivial hC).1
  have hSub := llr81_paddable_has_infinite_p_subset hPad hNonEmpty
  exact ⟨hC, hPad, hSub.1, hSub.2, llr81_paddable_not_sparse hPad hNonEmpty⟩

/-- **Flagship Theorem 4b (`llr81_no_p_immune_paddable_np_complete`):**
No `P`-immune (nor `P`-bi-immune, nor sparse) language can be `P`-paddably `NP`-complete. -/
theorem llr81_no_p_immune_paddable_np_complete {A : Lang}
    (hC : IsNPComplete A) (hPad : IsPPaddable A) :
    ¬ IsPImmune A ∧ ¬ IsPBiImmune A ∧ ¬ IsSparse A := by
  have hNE := (isNPComplete_nontrivial hC).1
  have hNotImm := (llr81_paddable_has_infinite_p_subset hPad hNE).2
  exact ⟨hNotImm, fun hBi => hNotImm hBi.1, llr81_paddable_not_sparse hPad hNE⟩

/-- Every `P`-immune language lies outside `PolyTimeLang`. -/
theorem llr81_p_immune_not_inP {A : Lang} (hImm : IsPImmune A) : ¬ PolyTimeLang A := by
  intro hP
  exact not_isInfinite_of_isFinite (hImm.2 A (fun _ h => h) hP) hImm.1

/-- **Flagship Theorem 4c (`llr81_p_immune_in_NP_implies_P_ne_NP`):**
Existence of any `P`-immune language in `NP` unconditionally implies `P ≠ NP` (`¬ PEqualsNP`). -/
theorem llr81_p_immune_in_NP_implies_P_ne_NP :
    (∃ A : Lang, NPLang A ∧ IsPImmune A) → ¬ PEqualsNP := by
  rintro ⟨A, hNP, hImm⟩ hEq
  exact llr81_p_immune_not_inP hImm (hEq A hNP)

/-- Every recursive `P`-immune language splits via `S ∈ InP` into two disjoint `P`-immune
halves `A ∩ S` and `A \ S` (which remain in `NP \ P` whenever `A ∈ NP`). -/
theorem llr81_p_immune_splits_into_p_immune {A : Lang}
    (hRec : RecursiveLang A) (hImm : IsPImmune A) :
    ∃ S : Lang, PolyTimeLang S ∧
      IsPImmune (langInter A S) ∧ IsPImmune (langDiff A S) ∧
      (NPLang A → NPLang (langInter A S) ∧ NPLang (langDiff A S)) := by
  have hNotP : ¬ PolyTimeLang A := llr81_p_immune_not_inP hImm
  obtain ⟨_, S, hS, hInterNotP, hDiffNotP, _, _⟩ :=
    llr81_recursive_nonP_is_psplittable hRec hNotP
  have hInfOfNotP : ∀ L : Lang, ¬ PolyTimeLang L → IsInfinite L := by
    intro L hL
    by_contra hNotInf
    exact hL (polyTimeLang_of_isFinite ((isFinite_iff_not_isInfinite L).mpr hNotInf))
  refine ⟨S, hS,
    ⟨hInfOfNotP _ hInterNotP, fun B hBsub hBP =>
      hImm.2 B (fun x hx => by have := hBsub x hx; simp [langInter] at this; exact this.1) hBP⟩,
    ⟨hInfOfNotP _ hDiffNotP, fun B hBsub hBP =>
      hImm.2 B (fun x hx => by have := hBsub x hx; simp [langDiff] at this; exact this.1) hBP⟩,
    fun hNP => ⟨npLang_inter_inP hNP hS, npLang_diff_inP hNP hS⟩⟩

/-! ## Section 3: Unconditional Recursive Non-`P` Diagonal Language (`diagNonPLang`) -/

/-- Unconditional tally diagonal language `diagNonPLang`:
on unary inputs `1^e`, negates `clockedP e (1^e)`; rejects all non-unary strings. -/
def diagNonPLang (x : Word) : Bool :=
  if x.all id then !(clockedP x.length x) else false

/-- `diagNonPLang` is a tally language (and hence sparse). -/
theorem diagNonPLang_isTally : IsTally diagNonPLang := by
  intro x hx
  unfold diagNonPLang at hx
  by_cases hall : x.all id = true
  · exact List.eq_replicate_iff.mpr ⟨rfl, fun b hb => List.all_eq_true.mp hall b hb⟩
  · simp [hall] at hx

/-- `diagNonPLang` is sparse (`IsSparse diagNonPLang`). -/
theorem diagNonPLang_isSparse : IsSparse diagNonPLang :=
  isTally_implies_isSparse diagNonPLang_isTally

/-- `diagNonPLang` does not lie in `PolyTimeLang` (unconditional diagonalization against `clockedP`). -/
theorem diagNonPLang_not_inP : ¬ PolyTimeLang diagNonPLang := by
  intro hP
  obtain ⟨e, he⟩ := exists_clockedP_of_inP hP
  have h1 := he (unary e)
  have hall : (unary e).all id = true := by simp [unary]
  simp only [diagNonPLang, hall, ↓reduceIte, unary_length] at h1
  cases h : clockedP e (unary e) <;> simp [h] at h1

/-- Auxiliary loop invariant for dynamic unary exponentiation `n ↦ unary ((m + 1) ^ k)`. -/
private theorem iterWord_powUnary (x : Word) :
    ∀ (k : Nat) (acc : Word),
      (iterWord (fun z => unary ((fstWord z).length.succ * (sndWord z).length)) x k acc).length =
        acc.length * (x.length + 1) ^ k
  | 0, acc => by simp [iterWord]
  | k + 1, acc => by
      simp only [iterWord, fstWord_pairWord, sndWord_pairWord]
      rw [iterWord_powUnary x k _, unary_length, Nat.pow_succ, Nat.succ_eq_add_one]
      ring

/-- `diagNonPLang` is recursive (`RecursiveLang diagNonPLang`): computable via dynamic unary
`polyBound` evaluation and universal self-simulation `.sim`. -/
theorem diagNonPLang_recursive : RecursiveLang diagNonPLang := by
  have hPowStep : PolyTimeFn (fun z => unary ((fstWord z).length.succ * (sndWord z).length)) := by
    have hBase : PolyTimeFn (fun z => true :: fstWord z) :=
      PolyTimeFn.unary (.consBit true) (PolyTimeFn.unary .fstW PolyTimeFn.id)
    exact (PolyTimeFn.bin .mulUnary hBase (PolyTimeFn.unary .sndW PolyTimeFn.id)).congr
      fun z => by simp [evalBinOp, evalUnaryOp]
  obtain ⟨pPowStep, cPS, kPS, hpPowStep⟩ := hPowStep
  have hPowStepHalts : ∀ z, ∃ F s,
      evalProg F pPowStep z = some (unary ((fstWord z).length.succ * (sndWord z).length), s) :=
    fun z => let ⟨s, _, h⟩ := hpPowStep z; ⟨polyBound cPS kPS z.length, s, h⟩
  -- `pPow`: computes `unary ((x.length + 1) ^ k)` where `k = (unpackP x.length).2.2`
  let pK : LLRProg := .unary .unpairRight (.unary .unpairRight .id)
  let pC : LLRProg := .unary .unpairLeft (.unary .unpairRight .id)
  let pProgCode : LLRProg := .unary .unpairLeft .id
  let pPow : LLRProg := .loop pK (.const [true]) pPowStep
  let pBud : LLRProg := .bin .mulUnary pC pPow
  let pSim : LLRProg := .sim pProgCode .id pBud
  let pNotSim : LLRProg := .ite pSim
    (.ite (.unary .tailW pSim) (.const [false]) (.const [true]))
    (.const [true])
  let pMain : LLRProg := .ite (.unary .isAllTrue .id) pNotSim (.const [false])
  have hEvalLoop : ∀ x k acc, ∃ F s,
      evalLoop F pPowStep x k acc =
        some (iterWord (fun z => unary ((fstWord z).length.succ * (sndWord z).length)) x k acc, s) := by
    intro x k
    induction k with
    | zero => intro acc; exact ⟨0, 0, by simp [evalLoop, iterWord]⟩
    | succ k ih =>
        intro acc
        obtain ⟨F₁, s₁, hev₁⟩ := hPowStepHalts (pairWord x acc)
        obtain ⟨F₂, s₂, hev₂⟩ := ih (unary ((fstWord (pairWord x acc)).length.succ *
          (sndWord (pairWord x acc)).length))
        let pCost := 2 * x.length + acc.length + 2
        let F := max F₁ F₂ + pCost + s₁ + s₂
        refine ⟨F + 1, pCost + s₁ + s₂, ?_⟩
        rw [evalLoop, evalProg_mono (by omega : F₁ ≤ F) hev₁]; dsimp only
        rw [evalLoop_mono (by omega : F₂ ≤ F) hev₂]; dsimp only [iterWord]
        exact guardSteps_eq_some.mpr ⟨by omega, rfl, rfl⟩
  have hId : ∀ x : Word, evalProg 1 .id x = some (x, 1) := fun _ => by simp [evalProg]
  have hEvalUnary : ∀ (op : UnaryOp) (p : LLRProg) (x v : Word) (F s : Nat),
      evalProg F p x = some (v, s) →
      ∃ F' s', evalProg F' (.unary op p) x = some (evalUnaryOp op v, s') := by
    intro op p x v F s hev
    let F' := max F (s + v.length + 1)
    refine ⟨F' + 1, s + v.length + 1, ?_⟩
    rw [evalProg, evalProg_mono (by omega : F ≤ F') hev]; dsimp only
    exact guardSteps_eq_some.mpr ⟨by omega, rfl, rfl⟩
  refine ⟨pMain, fun x => ?_⟩
  obtain ⟨FAll, sAll, hAll⟩ := hEvalUnary .isAllTrue .id x x 1 1 (hId x)
  dsimp only [evalUnaryOp] at hAll
  by_cases hall : x.all id = true
  · -- Compute `pProgCode`, `pC`, `pK`, `pPow`, `pBud`, `pSim`, `pNotSim`
    obtain ⟨FCode, sCode, hCode⟩ := hEvalUnary .unpairLeft .id x x 1 1 (hId x)
    obtain ⟨FCK, sCK, hCK⟩ := hEvalUnary .unpairRight .id x x 1 1 (hId x)
    obtain ⟨FC, sC, hC⟩ := hEvalUnary .unpairLeft _ x _ FCK sCK hCK
    obtain ⟨FK, sK, hK⟩ := hEvalUnary .unpairRight _ x _ FCK sCK hCK
    dsimp only [evalUnaryOp] at hCode hCK hC hK
    simp only [unary_length] at hC hK
    set progCode := (Nat.unpair x.length).1
    set c := (Nat.unpair (Nat.unpair x.length).2).1
    set k := (Nat.unpair (Nat.unpair x.length).2).2
    obtain ⟨FL, sL, hL⟩ := hEvalLoop x k [true]
    have hInit : evalProg 2 (.const [true]) x = some ([true], 2) := by
      simp [evalProg, guardSteps]
    let wPow := iterWord (fun z => unary ((fstWord z).length.succ * (sndWord z).length)) x k [true]
    have hwPowLen : wPow.length = (x.length + 1) ^ k := by
      rw [iterWord_powUnary]; simp
    let FPow := max (max FK 2) FL + sK + 2 + sL + 1
    have hPow : evalProg (FPow + 1) pPow x = some (wPow, sK + 2 + sL + 1) := by
      rw [evalProg, evalProg_mono (by omega : FK ≤ FPow) hK]; dsimp only
      rw [evalProg_mono (by omega : 2 ≤ FPow) hInit]; dsimp only
      simp only [unary_length]
      rw [evalLoop_mono (by omega : FL ≤ FPow) hL]; dsimp only
      exact guardSteps_eq_some.mpr ⟨by omega, rfl, rfl⟩
    let sPow := sK + 2 + sL + 1
    let bCost := binOpCost .mulUnary (unary c) wPow
    let FBud := max FC (FPow + 1) + sC + sPow + bCost
    have hBud : evalProg (FBud + 1) pBud x =
        some (unary (polyBound c k x.length), sC + sPow + bCost) := by
      rw [evalProg, evalProg_mono (by omega : FC ≤ FBud) hC]; dsimp only
      rw [evalProg_mono (by omega : FPow + 1 ≤ FBud) hPow]; dsimp only
      dsimp only [evalBinOp]
      rw [unary_length, hwPowLen]
      exact guardSteps_eq_some.mpr ⟨by omega, rfl, rfl⟩
    let sBud := sC + sPow + bCost
    let bud := polyBound c k x.length
    have hEvalSim : ∃ FSim sSim outSim,
        evalProg FSim pSim x = some (outSim, sSim) ∧
        outSim = match evalProg bud (decodeProg progCode) x with
                 | none => [false]
                 | some (out, _) => true :: out := by
      cases hRun : evalProg bud (decodeProg progCode) x with
      | none =>
          let FSim := max (max FCode 1) (max (FBud + 1) bud) + sCode + 1 + sBud + bud + 1
          refine ⟨FSim + 1, sCode + 1 + sBud + bud + 1, [false], ?_, rfl⟩
          rw [evalProg, evalProg_mono (by omega : FCode ≤ FSim) hCode]; dsimp only
          rw [evalProg_mono (by omega : 1 ≤ FSim) (hId x)]; dsimp only
          rw [evalProg_mono (by omega : FBud + 1 ≤ FSim) hBud]; dsimp only
          simp only [unary_length]
          split_ifs with hbudLe
          · change (match evalProg bud (decodeProg progCode) x with
              | none => guardSteps (FSim + 1) (sCode + 1 + sBud + bud + 1) [false]
              | some (out, _) => guardSteps (FSim + 1) (sCode + 1 + sBud + bud + out.length + 2)
                  (true :: out)) = _
            rw [hRun]
            exact guardSteps_eq_some.mpr ⟨by omega, rfl, rfl⟩
          · omega
      | some r =>
          rcases r with ⟨out, sOut⟩
          let FSim := max (max FCode 1) (max (FBud + 1) bud) +
            sCode + 1 + sBud + bud + out.length + 2
          refine ⟨FSim + 1, sCode + 1 + sBud + bud + out.length + 2, true :: out, ?_, rfl⟩
          rw [evalProg, evalProg_mono (by omega : FCode ≤ FSim) hCode]; dsimp only
          rw [evalProg_mono (by omega : 1 ≤ FSim) (hId x)]; dsimp only
          rw [evalProg_mono (by omega : FBud + 1 ≤ FSim) hBud]; dsimp only
          simp only [unary_length]
          split_ifs with hbudLe
          · change (match evalProg bud (decodeProg progCode) x with
              | none => guardSteps (FSim + 1) (sCode + 1 + sBud + bud + 1) [false]
              | some (out, _) => guardSteps (FSim + 1) (sCode + 1 + sBud + bud + out.length + 2)
                  (true :: out)) = _
            rw [hRun]
            exact guardSteps_eq_some.mpr ⟨by omega, rfl, rfl⟩
          · omega
    obtain ⟨FSim, sSim, outSim, hSim, houtSim⟩ := hEvalSim
    have hEvalNot : ∃ FNot sNot, evalProg FNot pNotSim x = some ([diagNonPLang x], sNot) := by
      have hDiagEq : diagNonPLang x = !(clockedP x.length x) := by simp [diagNonPLang, hall]
      rw [hDiagEq]
      cases hRun : evalProg bud (decodeProg progCode) x with
      | none =>
          rw [hRun] at houtSim
          subst houtSim
          have hCkF : clockedP x.length x = false := by
            change (match evalProg bud (decodeProg progCode) x with
              | none => false | some (out, _) => toBool out) = false
            rw [hRun]
          rw [hCkF]
          have hConstT : evalProg 2 (.const [true]) x = some ([true], 2) := by
            simp [evalProg, guardSteps]
          let FNot := max FSim 2 + sSim + 3
          refine ⟨FNot + 1, sSim + 3, ?_⟩
          rw [evalProg, evalProg_mono (by omega : FSim ≤ FNot) hSim]; dsimp only
          simp only [toBool_singleton, Bool.false_eq_true, ↓reduceIte]
          rw [evalProg_mono (by omega : 2 ≤ FNot) hConstT]; dsimp only
          exact guardSteps_eq_some.mpr ⟨by omega, rfl, rfl⟩
      | some r =>
          rcases r with ⟨out, sOut⟩
          rw [hRun] at houtSim
          subst houtSim
          have hCk : clockedP x.length x = toBool out := by
            change (match evalProg bud (decodeProg progCode) x with
              | none => false | some (out, _) => toBool out) = toBool out
            rw [hRun]
          rw [hCk]
          obtain ⟨FTail, sTail, hTail⟩ := hEvalUnary .tailW pSim x (true :: out) FSim sSim hSim
          dsimp only [evalUnaryOp, List.tail_cons] at hTail
          cases hbo : toBool out
          · have hConstT : evalProg 2 (.const [true]) x = some ([true], 2) := by
              simp [evalProg, guardSteps]
            let FIn := max FTail 2 + sTail + 3
            have hIn : evalProg (FIn + 1)
                (.ite (.unary .tailW pSim) (.const [false]) (.const [true])) x =
                some ([true], sTail + 3) := by
              rw [evalProg, evalProg_mono (by omega : FTail ≤ FIn) hTail]; dsimp only
              simp only [hbo, Bool.false_eq_true, ↓reduceIte]
              rw [evalProg_mono (by omega : 2 ≤ FIn) hConstT]; dsimp only
              exact guardSteps_eq_some.mpr ⟨by omega, rfl, rfl⟩
            let FNot := max FSim (FIn + 1) + sSim + (sTail + 3) + 1
            refine ⟨FNot + 1, sSim + (sTail + 3) + 1, ?_⟩
            rw [evalProg, evalProg_mono (by omega : FSim ≤ FNot) hSim]; dsimp only
            simp only [toBool_cons_true, ↓reduceIte]
            rw [evalProg_mono (by omega : FIn + 1 ≤ FNot) hIn]; dsimp only
            exact guardSteps_eq_some.mpr ⟨by omega, rfl, rfl⟩
          · have hConstF : evalProg 2 (.const [false]) x = some ([false], 2) := by
              simp [evalProg, guardSteps]
            let FIn := max FTail 2 + sTail + 3
            have hIn : evalProg (FIn + 1)
                (.ite (.unary .tailW pSim) (.const [false]) (.const [true])) x =
                some ([false], sTail + 3) := by
              rw [evalProg, evalProg_mono (by omega : FTail ≤ FIn) hTail]; dsimp only
              simp only [hbo, ↓reduceIte]
              rw [evalProg_mono (by omega : 2 ≤ FIn) hConstF]; dsimp only
              exact guardSteps_eq_some.mpr ⟨by omega, rfl, rfl⟩
            let FNot := max FSim (FIn + 1) + sSim + (sTail + 3) + 1
            refine ⟨FNot + 1, sSim + (sTail + 3) + 1, ?_⟩
            rw [evalProg, evalProg_mono (by omega : FSim ≤ FNot) hSim]; dsimp only
            simp only [toBool_cons_true, ↓reduceIte]
            rw [evalProg_mono (by omega : FIn + 1 ≤ FNot) hIn]; dsimp only
            exact guardSteps_eq_some.mpr ⟨by omega, rfl, rfl⟩
    obtain ⟨FNot, sNot, hNot⟩ := hEvalNot
    let FM := max FAll FNot + sAll + sNot + 1
    refine ⟨FM + 1, sAll + sNot + 1, ?_⟩
    rw [evalProg, evalProg_mono (by omega : FAll ≤ FM) hAll]; dsimp only
    simp only [toBool_singleton, hall, ↓reduceIte]
    rw [evalProg_mono (by omega : FNot ≤ FM) hNot]; dsimp only
    exact guardSteps_eq_some.mpr ⟨by omega, rfl, rfl⟩
  · have hDiagF : diagNonPLang x = false := by simp [diagNonPLang, hall]
    have hallF : x.all id = false := Bool.eq_false_iff.mpr hall
    have hConstF : evalProg 2 (.const [false]) x = some ([false], 2) := by
      simp [evalProg, guardSteps]
    let FM := max FAll 2 + sAll + 3
    refine ⟨FM + 1, sAll + 3, ?_⟩
    rw [evalProg, evalProg_mono (by omega : FAll ≤ FM) hAll]; dsimp only
    simp only [toBool_singleton, hallF, Bool.false_eq_true, ↓reduceIte]
    rw [evalProg_mono (by omega : 2 ≤ FM) hConstF]; dsimp only
    rw [hDiagF]
    exact guardSteps_eq_some.mpr ⟨by omega, rfl, rfl⟩

/-- `diagNonPLang` is nonempty (any empty language lies in `PolyTimeLang`). -/
theorem diagNonPLang_nonempty : ∃ x₀ : Word, diagNonPLang x₀ = true := by
  by_contra hAllFalse
  push Not at hAllFalse
  apply diagNonPLang_not_inP
  refine (polyTimeLang_const false).congr fun x => ?_
  cases hx : diagNonPLang x
  · rfl
  · exact (hAllFalse x hx).elim

/-- The cylinder `cyl diagNonPLang` is unconditionally recursive, non-`P`, `P`-splittable,
`P`-paddable, non-sparse, and contains an infinite `PolyTimeLang` subset (hence `¬ IsPImmune`). -/
theorem cyl_diagNonPLang_paddable_and_psplittable :
    RecursiveLang (cyl diagNonPLang) ∧
    ¬ PolyTimeLang (cyl diagNonPLang) ∧
    PSplittable (cyl diagNonPLang) ∧
    IsPPaddable (cyl diagNonPLang) ∧
    (∃ B : Lang, PolyTimeLang B ∧ LangSubset B (cyl diagNonPLang) ∧ IsInfinite B) ∧
    ¬ IsPImmune (cyl diagNonPLang) ∧
    ¬ IsSparse (cyl diagNonPLang) := by
  have hRec : RecursiveLang (cyl diagNonPLang) := cyl_recursiveLang diagNonPLang_recursive
  have hNotP : ¬ PolyTimeLang (cyl diagNonPLang) := by
    rw [cyl_inP_iff]; exact diagNonPLang_not_inP
  have hSplit : PSplittable (cyl diagNonPLang) :=
    (llr81_recursive_nonP_is_psplittable hRec hNotP).1
  have hPad : IsPPaddable (cyl diagNonPLang) := cyl_isPPaddable diagNonPLang
  obtain ⟨x₀, hx₀⟩ := diagNonPLang_nonempty
  have hNE : ∃ w : Word, cyl diagNonPLang w = true := ⟨pairWord x₀ [], by simp [cyl, hx₀]⟩
  have hSub := llr81_paddable_has_infinite_p_subset hPad hNE
  exact ⟨hRec, hNotP, hSplit, hPad, hSub.1, hSub.2, llr81_paddable_not_sparse hPad hNE⟩

end PNP.LLR81NPCompleteAndImmuneStructureCore
