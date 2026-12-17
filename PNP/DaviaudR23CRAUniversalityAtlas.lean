/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.DaviaudR23CRAModelCore
import PNP.DaviaudR23MinskyEncodingCore
import PNP.DaviaudR23ThreeRegUndecTheorem

/-!
# Three-Register Copyless CRA Universality Atlas (Daviaud & Ryzhikov 2023)

This module is a zero-Mathlib (`0` direct `import Mathlib.*` lines) atlas packaging the complete
Sections 2–4 formalization of Laure Daviaud and Andrew Ryzhikov, *"Universality and Forall-Exactness
of Cost Register Automata with Few Registers"*, *MFCS 2023*, LIPIcs Vol. 272, Article 40,
pp. 40:1–40:15 (`doi:10.4230/LIPIcs.MFCS.2023.40`).

## Scope & Main Components

1. **Section 3 — Equal-Length Blocks with 3 Registers (`Proposition 5`, `Lemma 6`):**
   - Constructs the strictly copyless 3-register linear min-plus CRA `equalBlocksCRA` over
     `{a, ♯}` and proves `lemma6_equalBlocks_eval` and `proposition5_equalBlocks`:
     `A(w) ≤ 0` for all `w`, and `A(w) = 0 ↔ ∃ n m, w = (a^n ♯)^m ♯ a^n`.
2. **Example 9 (`p = 5`) and Adversarial Negative Controls:**
   - Concrete 5-state Minsky machine `example9Machine` (`inc2 → inc1 → dec1 → test1`) with
     kernel-checked evaluation under both min-plus and plus-times (`ℚ_{≥0}`), plus exact
     verification of the repaired Lemma 10 register-`z` invariant (`z = -6 ≠ -3`).
   - Explicit negative controls demonstrating why each structural hypothesis is essential:
     - plus-times `0` fails as a reject sentinel while `f = 2` succeeds;
     - finite-order `α` (`α = -1`) collapses block-length soundness;
     - immediate-halt `M.init = M.halt` (`p = 1`) boundary is handled cleanly;
     - non-divisible `dec1`, divisible `test1`, malformed words, and `±1` block perturbations are
       strictly rejected;
     - non-Archimedean `LexMinPlusInt` instantiates Theorem 8 cleanly.
3. **Unified Atlas Theorem (`daviaudR23_universality_atlas`):**
   - Aggregates Example 2 (with `LombardyS22.KAutomaton` behavioral equivalence), Proposition 5,
     Lemma 6, Repaired Lemma 10, Unified Theorem 8 (over arbitrary `OrderedPeakSemifield`), and
     dual-semiring Theorem 3 (`¬ REPred ∧ ¬ ComputablePred` for both min-plus and plus-times
     3-register CRA universality).
   - Scope note: only Sections 2–4 (`Definition 1`, `Example 2`, `Theorem 3`, `Proposition 5`,
     `Lemma 6`, `Theorem 8`, `Example 9`, `Lemma 10`) are included here; Theorem 4 (Section 5,
     forall-exactness) is deferred out of scope.
-/

set_option autoImplicit false

namespace PNP.DaviaudR23

open PNP.RS59FiniteAutomataCore
open PNP.Minsky61

/-! ## Section 1: Equal-Length Blocks with 3 Registers (Section 3, Proposition 5 & Lemma 6) -/

/-- Helper constructing the valuation `(x, y, z)` in `Fin 3 → MinPlusInt`. -/
def mpVec3 (x y z : ℤ) : Fin 3 → MinPlusInt
  | ⟨0, _⟩ => .finite x
  | ⟨1, _⟩ => .finite y
  | ⟨2, _⟩ => .finite z

/-- Diagonal 3-register min-plus update `x ← x + dx, y ← y + dy, z ← z + dz`. -/
def mpDiag3 (dx dy dz : ℤ) : Fin 3 → RegUpdate MinPlusInt 3 :=
  fun i => RegUpdate.scale MinPlusInt.minPlusSemiring i
    (match i with | ⟨0, _⟩ => .finite dx | ⟨1, _⟩ => .finite dy | ⟨2, _⟩ => .finite dz)

/-- Copyless merge `x ← 0, y ← y, z ← min(x, z)`. -/
def mpMergeXZ : Fin 3 → RegUpdate MinPlusInt 3
  | ⟨0, _⟩ => .reset (.finite 0)
  | ⟨1, _⟩ => RegUpdate.scale MinPlusInt.minPlusSemiring 1 (.finite 0)
  | ⟨2, _⟩ => RegUpdate.comb2 MinPlusInt.minPlusSemiring 0 2 (.finite 0) (.finite 0)

/-- Copyless merge `x ← x, y ← 0, z ← min(y, z)`. -/
def mpMergeYZ : Fin 3 → RegUpdate MinPlusInt 3
  | ⟨0, _⟩ => RegUpdate.scale MinPlusInt.minPlusSemiring 0 (.finite 0)
  | ⟨1, _⟩ => .reset (.finite 0)
  | ⟨2, _⟩ => RegUpdate.comb2 MinPlusInt.minPlusSemiring 1 2 (.finite 0) (.finite 0)

/-- `mpMergeXZ` is strictly copyless. -/
theorem isCopyless_mpMergeXZ : IsCopyless MinPlusInt.minPlusSemiring mpMergeXZ := by
  intro j i₁ i₂ h1 h2
  match j, i₁, i₂ with
  | ⟨0, _⟩, ⟨0, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩, ⟨1, _⟩ | ⟨2, _⟩, ⟨2, _⟩, ⟨2, _⟩
  | ⟨0, _⟩, ⟨2, _⟩, ⟨2, _⟩ | ⟨1, _⟩, ⟨0, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨2, _⟩, ⟨2, _⟩
  | ⟨2, _⟩, ⟨0, _⟩, ⟨0, _⟩ | ⟨2, _⟩, ⟨1, _⟩, ⟨1, _⟩ | ⟨0, _⟩, ⟨1, _⟩, ⟨1, _⟩ => rfl
  | ⟨0, _⟩, ⟨0, _⟩, ⟨1, _⟩ | ⟨0, _⟩, ⟨0, _⟩, ⟨2, _⟩ | ⟨0, _⟩, ⟨1, _⟩, ⟨0, _⟩
  | ⟨0, _⟩, ⟨1, _⟩, ⟨2, _⟩ | ⟨0, _⟩, ⟨2, _⟩, ⟨0, _⟩ | ⟨0, _⟩, ⟨2, _⟩, ⟨1, _⟩
  | ⟨1, _⟩, ⟨0, _⟩, ⟨1, _⟩ | ⟨1, _⟩, ⟨0, _⟩, ⟨2, _⟩ | ⟨1, _⟩, ⟨1, _⟩, ⟨0, _⟩
  | ⟨1, _⟩, ⟨1, _⟩, ⟨2, _⟩ | ⟨1, _⟩, ⟨2, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨2, _⟩, ⟨1, _⟩
  | ⟨2, _⟩, ⟨0, _⟩, ⟨1, _⟩ | ⟨2, _⟩, ⟨0, _⟩, ⟨2, _⟩ | ⟨2, _⟩, ⟨1, _⟩, ⟨0, _⟩
  | ⟨2, _⟩, ⟨1, _⟩, ⟨2, _⟩ | ⟨2, _⟩, ⟨2, _⟩, ⟨0, _⟩ | ⟨2, _⟩, ⟨2, _⟩, ⟨1, _⟩ =>
    simp [mpMergeXZ, RegUpdate.usesReg, RegUpdate.scale, RegUpdate.comb2,
          MinPlusInt.minPlusSemiring] at h1 h2

/-- `mpMergeYZ` is strictly copyless. -/
theorem isCopyless_mpMergeYZ : IsCopyless MinPlusInt.minPlusSemiring mpMergeYZ := by
  intro j i₁ i₂ h1 h2
  match j, i₁, i₂ with
  | ⟨0, _⟩, ⟨0, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩, ⟨1, _⟩ | ⟨2, _⟩, ⟨2, _⟩, ⟨2, _⟩
  | ⟨0, _⟩, ⟨2, _⟩, ⟨2, _⟩ | ⟨1, _⟩, ⟨0, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨2, _⟩, ⟨2, _⟩
  | ⟨2, _⟩, ⟨0, _⟩, ⟨0, _⟩ | ⟨2, _⟩, ⟨1, _⟩, ⟨1, _⟩ | ⟨0, _⟩, ⟨1, _⟩, ⟨1, _⟩ => rfl
  | ⟨0, _⟩, ⟨0, _⟩, ⟨1, _⟩ | ⟨0, _⟩, ⟨0, _⟩, ⟨2, _⟩ | ⟨0, _⟩, ⟨1, _⟩, ⟨0, _⟩
  | ⟨0, _⟩, ⟨1, _⟩, ⟨2, _⟩ | ⟨0, _⟩, ⟨2, _⟩, ⟨0, _⟩ | ⟨0, _⟩, ⟨2, _⟩, ⟨1, _⟩
  | ⟨1, _⟩, ⟨0, _⟩, ⟨1, _⟩ | ⟨1, _⟩, ⟨0, _⟩, ⟨2, _⟩ | ⟨1, _⟩, ⟨1, _⟩, ⟨0, _⟩
  | ⟨1, _⟩, ⟨1, _⟩, ⟨2, _⟩ | ⟨1, _⟩, ⟨2, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨2, _⟩, ⟨1, _⟩
  | ⟨2, _⟩, ⟨0, _⟩, ⟨1, _⟩ | ⟨2, _⟩, ⟨0, _⟩, ⟨2, _⟩ | ⟨2, _⟩, ⟨1, _⟩, ⟨0, _⟩
  | ⟨2, _⟩, ⟨1, _⟩, ⟨2, _⟩ | ⟨2, _⟩, ⟨2, _⟩, ⟨0, _⟩ | ⟨2, _⟩, ⟨2, _⟩, ⟨1, _⟩ =>
    simp [mpMergeYZ, RegUpdate.usesReg, RegUpdate.scale, RegUpdate.comb2,
          MinPlusInt.minPlusSemiring] at h1 h2

/-- Evaluation of `mpDiag3 dx dy dz` on `mpVec3 x y z`. -/
theorem eval_mpDiag3 (dx dy dz x y z : ℤ) :
    (fun i : Fin 3 => evalRegUpdate MinPlusInt.minPlusSemiring (mpDiag3 dx dy dz i)
      (mpVec3 x y z)) = mpVec3 (x + dx) (y + dy) (z + dz) := by
  funext i
  match i with
  | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ =>
    simp [mpDiag3, evalRegUpdate_scale, MinPlusInt.minPlusSemiring, MinPlusInt.mul, mpVec3, Int.add_comm]

/-- Evaluation of `mpMergeXZ` on `mpVec3 x y z`. -/
theorem eval_mpMergeXZ (x y z : ℤ) :
    (fun i : Fin 3 => evalRegUpdate MinPlusInt.minPlusSemiring (mpMergeXZ i) (mpVec3 x y z)) =
      mpVec3 0 y (min x z) := by
  funext i
  match i with
  | ⟨0, _⟩ => rfl
  | ⟨1, _⟩ =>
    simp only [mpMergeXZ]; rw [evalRegUpdate_scale]
    change MinPlusInt.mul (.finite 0) (.finite y) = .finite y; simp [MinPlusInt.mul]
  | ⟨2, _⟩ =>
    simp [mpMergeXZ, evalRegUpdate, RegUpdate.comb2, mpVec3,
          MinPlusInt.minPlusSemiring, MinPlusInt.mul, MinPlusInt.add]

/-- Evaluation of `mpMergeYZ` on `mpVec3 x y z`. -/
theorem eval_mpMergeYZ (x y z : ℤ) :
    (fun i : Fin 3 => evalRegUpdate MinPlusInt.minPlusSemiring (mpMergeYZ i) (mpVec3 x y z)) =
      mpVec3 x 0 (min y z) := by
  funext i
  match i with
  | ⟨0, _⟩ =>
    simp only [mpMergeYZ]; rw [evalRegUpdate_scale]
    change MinPlusInt.mul (.finite 0) (.finite x) = .finite x; simp [MinPlusInt.mul]
  | ⟨1, _⟩ => rfl
  | ⟨2, _⟩ =>
    simp [mpMergeYZ, evalRegUpdate, RegUpdate.comb2, mpVec3,
          MinPlusInt.minPlusSemiring, MinPlusInt.mul, MinPlusInt.add]

/-- Canonical equal-length block word `(a^n ♯)^m ♯ a^n` of Proposition 5. -/
def equalBlockWord (n m : ℕ) : List BlockSym :=
  (List.replicate m (List.replicate n BlockSym.a ++ [BlockSym.hash])).flatten ++
    [BlockSym.hash] ++ List.replicate n BlockSym.a

/-- Multi-block word `a^{n_1} ♯ a^{n_2} ♯ ... ♯ a^{n_{p-1}} ♯♯ a^{n_p}` of Section 3. -/
def blockSeqWord : List ℕ → ℕ → List BlockSym
  | [], nLast => [BlockSym.hash] ++ List.replicate nLast BlockSym.a
  | [n₁], nLast => List.replicate n₁ BlockSym.a ++ [BlockSym.hash, BlockSym.hash] ++
      List.replicate nLast BlockSym.a
  | n₁ :: n₂ :: rest, nLast =>
      List.replicate n₁ BlockSym.a ++ [BlockSym.hash] ++ blockSeqWord (n₂ :: rest) nLast

/-- Remaining suffix after `a^{n_i} ♯` in `blockSeqWord`. -/
def blockTailWord : List ℕ → ℕ → List BlockSym
  | [], nLast => [BlockSym.hash] ++ List.replicate nLast BlockSym.a
  | n₂ :: rest, nLast => blockSeqWord (n₂ :: rest) nLast

/-- Recursive value `C_i` from Lemma 6: `C_i = min(n_i - n_{i+1}, -n_i + n_{i+1} + C_{i-1})`. -/
def blockCiAux (cPrev : ℤ) : ℕ → List ℕ → ℕ → ℤ
  | nPrev, [], nLast => min ((nPrev : ℤ) - nLast) (-(nPrev : ℤ) + nLast + cPrev)
  | nPrev, nNext :: rest, nLast =>
      let cCurr := min ((nPrev : ℤ) - nNext) (-(nPrev : ℤ) + nNext + cPrev)
      blockCiAux cCurr nNext rest nLast

/-- Output value `C_{p-1}` of the Lemma 6 recurrence on `(n₁ :: rest, nLast)`. -/
def blockCi (n₁ : ℕ) (rest : List ℕ) (nLast : ℕ) : ℤ :=
  blockCiAux 0 n₁ rest nLast

/-- `blockCiAux cPrev nPrev rest nLast ≤ 0` when `cPrev ≤ 0`, and equals `0` iff
`cPrev = 0` and all block lengths equal `nLast`. -/
theorem blockCiAux_spec (cPrev : ℤ) (hc : cPrev ≤ 0) (nPrev : ℕ) (rest : List ℕ) (nLast : ℕ) :
    blockCiAux cPrev nPrev rest nLast ≤ 0 ∧
    (blockCiAux cPrev nPrev rest nLast = 0 ↔
      cPrev = 0 ∧ nPrev = nLast ∧ ∀ x ∈ rest, x = nLast) := by
  induction rest generalizing cPrev nPrev with
  | nil =>
    unfold blockCiAux
    exact ⟨by omega, ⟨fun h => ⟨by omega, by omega, by simp⟩, fun ⟨hc0, hpn, _⟩ => by omega⟩⟩
  | cons nNext rest ih =>
    unfold blockCiAux
    set cCurr := min ((nPrev : ℤ) - nNext) (-(nPrev : ℤ) + nNext + cPrev)
    obtain ⟨hle, hiff⟩ := ih cCurr (by omega) nNext
    refine ⟨hle, ?_⟩
    rw [hiff, show cCurr = 0 ↔ cPrev = 0 ∧ nPrev = nNext from ⟨fun h => by omega, fun h => by omega⟩]
    constructor
    · rintro ⟨⟨hc0, hpn⟩, hnl, hall⟩
      refine ⟨hc0, hpn.trans hnl, fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact hnl
      · exact hall x hx'
    · rintro ⟨hc0, hpl, hall⟩
      have hnl : nNext = nLast := hall nNext List.mem_cons_self
      exact ⟨⟨hc0, hpl.trans hnl.symm⟩, hnl, fun x hx => hall x (List.mem_cons_of_mem _ hx)⟩

/-- States of the 3-register copyless min-plus CRA `equalBlocksCRA` (Proposition 5). -/
inductive BlockState : Type where
  -- Initial state (empty word).
  | start
  -- Read `[♯]`.
  | oneHash
  -- Read `♯^k` (`k ≥ 2`).
  | twoPlusHash
  -- Read `♯ a^+`.
  | hashThenA
  -- Reading first block `a^{n_1}` (`n_1 ≥ 1`).
  | firstA
  -- Read `a^{n_1} ♯`.
  | afterFirstHash
  -- Reading even interior block `a^{n_{2k}}`.
  | evenA
  -- Read `... a^{n_{2k}} ♯`.
  | afterEvenHash
  -- Reading odd interior block `a^{n_{2k+1}}` (`k ≥ 1`).
  | oddA
  -- Read `... a^{n_{2k+1}} ♯`.
  | afterOddHash
  -- Read `... a^{n_{2k+1}} ♯♯`, waiting for last block.
  | lastOddWait
  -- Reading last block `a^{n_{2k+2}}`.
  | lastOddA
  -- Read `... a^{n_{2k}} ♯♯`, waiting for last block.
  | lastEvenWait
  -- Reading last block `a^{n_{2k+1}}`.
  | lastEvenA
  -- Rejecting sink state.
  | dead
  deriving DecidableEq, Repr

/-- The 3-register copyless linear min-plus CRA recognizing equal-length blocks
`(a^n ♯)^m ♯ a^n` (Section 3.3, Proposition 5, Lemma 6, Figure 4). -/
def equalBlocksCRA : CopylessLinearCRA MinPlusInt.minPlusSemiring BlockState BlockSym 3 where
  start := .start
  step q s :=
    match q, s with
    | .start, .hash => .oneHash
    | .start, .a => .firstA
    | .oneHash, .hash => .twoPlusHash
    | .oneHash, .a => .hashThenA
    | .twoPlusHash, .hash => .twoPlusHash
    | .twoPlusHash, .a => .dead
    | .hashThenA, .a => .hashThenA
    | .hashThenA, .hash => .dead
    | .firstA, .a => .firstA
    | .firstA, .hash => .afterFirstHash
    | .afterFirstHash, .hash => .lastOddWait
    | .afterFirstHash, .a => .evenA
    | .evenA, .a => .evenA
    | .evenA, .hash => .afterEvenHash
    | .afterEvenHash, .hash => .lastEvenWait
    | .afterEvenHash, .a => .oddA
    | .oddA, .a => .oddA
    | .oddA, .hash => .afterOddHash
    | .afterOddHash, .hash => .lastOddWait
    | .afterOddHash, .a => .evenA
    | .lastOddWait, .a => .lastOddA
    | .lastOddWait, .hash => .dead
    | .lastOddA, .a => .lastOddA
    | .lastOddA, .hash => .dead
    | .lastEvenWait, .a => .lastEvenA
    | .lastEvenWait, .hash => .dead
    | .lastEvenA, .a => .lastEvenA
    | .lastEvenA, .hash => .dead
    | .dead, _ => .dead
  initRegs _ := .finite 0
  transUpd q s :=
    match q, s with
    | .start, .a => mpDiag3 1 0 (-1)
    | .firstA, .a => mpDiag3 1 0 (-1)
    | .afterFirstHash, .a => mpDiag3 (-2) 1 0
    | .evenA, .a => mpDiag3 (-2) 1 0
    | .evenA, .hash => mpMergeXZ
    | .afterEvenHash, .a => mpDiag3 1 (-2) 0
    | .oddA, .a => mpDiag3 1 (-2) 0
    | .oddA, .hash => mpMergeYZ
    | .afterOddHash, .a => mpDiag3 (-2) 1 0
    | .lastOddWait, .a => mpDiag3 (-1) 0 1
    | .lastOddA, .a => mpDiag3 (-1) 0 1
    | .lastEvenWait, .a => mpDiag3 0 (-1) 1
    | .lastEvenA, .a => mpDiag3 0 (-1) 1
    | _, _ => mpDiag3 0 0 0
  copyless q s := by
    cases q <;> cases s <;> first
      | exact isCopyless_diag _ _
      | exact isCopyless_mpMergeXZ
      | exact isCopyless_mpMergeYZ
  outFn q :=
    match q with
    | .oneHash | .twoPlusHash | .hashThenA => .const (.finite 0)
    | .lastOddA => .linear (fun j => match j with
        | ⟨0, _⟩ => .finite 0 | ⟨1, _⟩ => .top | ⟨2, _⟩ => .finite 0)
    | .lastEvenA => .linear (fun j => match j with
        | ⟨0, _⟩ => .top | ⟨1, _⟩ => .finite 0 | ⟨2, _⟩ => .finite 0)
    | _ => .const (.finite (-1))

/-- Iterated `a`-block execution helper for `equalBlocksCRA` on a self-looping state. -/
theorem equalBlocksCRA_runFrom_repA (q : BlockState) (dx dy dz x y z : ℤ) (n : ℕ)
    (hstep : equalBlocksCRA.step q .a = q)
    (hupd : equalBlocksCRA.transUpd q .a = mpDiag3 dx dy dz) :
    equalBlocksCRA.runFrom q (mpVec3 x y z) (List.replicate n BlockSym.a) =
      (q, mpVec3 (x + dx * n) (y + dy * n) (z + dz * n)) := by
  induction n generalizing x y z with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ, CopylessLinearCRA.runFrom_cons]
    have h1 : equalBlocksCRA.runStep q (mpVec3 x y z) .a =
        (q, mpVec3 (x + dx) (y + dy) (z + dz)) := by
      unfold CopylessLinearCRA.runStep; rw [hstep, hupd]
      exact Prod.ext rfl (eval_mpDiag3 dx dy dz x y z)
    rw [h1, ih (x + dx) (y + dy) (z + dz)]
    have hlin : ∀ (a d : ℤ), a + d + d * (n : ℤ) = a + d * ((n + 1 : ℕ) : ℤ) := fun a d => by
      rw [Int.natCast_add, Int.natCast_one, Int.mul_add, Int.mul_one]; omega
    congr 1; funext i
    match i with
    | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ => simp [mpVec3, hlin]

/-- Inductive execution of `equalBlocksCRA` across remaining blocks `rest` and final `nLast`. -/
theorem equalBlocksCRA_runFrom_blocks (odd : Bool) (cPrev : ℤ) (nPrev : ℕ)
    (rest : List ℕ) (nLast : ℕ) (hrest : ∀ x ∈ rest, 0 < x) (hlast : 0 < nLast) :
    let qStart := if odd then BlockState.afterOddHash else BlockState.afterEvenHash
    let σStart := if odd then mpVec3 nPrev 0 (-(nPrev : ℤ) + cPrev)
                  else mpVec3 0 nPrev (-(nPrev : ℤ) + cPrev)
    let res := equalBlocksCRA.runFrom qStart σStart (blockTailWord rest nLast)
    evalOutput MinPlusInt.minPlusSemiring (equalBlocksCRA.outFn res.1) res.2 =
      .finite (blockCiAux cPrev nPrev rest nLast) := by
  induction rest generalizing odd cPrev nPrev with
  | nil =>
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hlast)
    cases odd with
    | true =>
      simp only [blockTailWord, ↓reduceIte, List.cons_append, List.nil_append, List.replicate_succ,
                 CopylessLinearCRA.runFrom_cons]
      have h1 : equalBlocksCRA.runStep .afterOddHash (mpVec3 nPrev 0 (-(nPrev : ℤ) + cPrev)) .hash =
          (.lastOddWait, mpVec3 nPrev 0 (-(nPrev : ℤ) + cPrev)) := by
        unfold CopylessLinearCRA.runStep; refine Prod.ext rfl ?_
        simpa [equalBlocksCRA, mpVec3] using eval_mpDiag3 0 0 0 nPrev 0 (-(nPrev : ℤ) + cPrev)
      have h2 : equalBlocksCRA.runStep .lastOddWait (mpVec3 nPrev 0 (-(nPrev : ℤ) + cPrev)) .a =
          (.lastOddA, mpVec3 ((nPrev : ℤ) - 1) 0 (-(nPrev : ℤ) + cPrev + 1)) := by
        unfold CopylessLinearCRA.runStep; refine Prod.ext rfl ?_
        simpa [equalBlocksCRA, mpVec3, Int.sub_eq_add_neg] using
          eval_mpDiag3 (-1) 0 1 nPrev 0 (-(nPrev : ℤ) + cPrev)
      rw [h1, h2, equalBlocksCRA_runFrom_repA .lastOddA (-1) 0 1 _ _ _ m rfl rfl]
      simp only [equalBlocksCRA, evalOutput, finSum_three, mpVec3, MinPlusInt.minPlusSemiring,
                 MinPlusInt.mul, MinPlusInt.add, blockCiAux]
      congr 1; omega
    | false =>
      simp only [blockTailWord, Bool.false_eq_true, ↓reduceIte, List.cons_append, List.nil_append,
                 List.replicate_succ, CopylessLinearCRA.runFrom_cons]
      have h1 : equalBlocksCRA.runStep .afterEvenHash (mpVec3 0 nPrev (-(nPrev : ℤ) + cPrev)) .hash =
          (.lastEvenWait, mpVec3 0 nPrev (-(nPrev : ℤ) + cPrev)) := by
        unfold CopylessLinearCRA.runStep; refine Prod.ext rfl ?_
        simpa [equalBlocksCRA, mpVec3] using eval_mpDiag3 0 0 0 0 nPrev (-(nPrev : ℤ) + cPrev)
      have h2 : equalBlocksCRA.runStep .lastEvenWait (mpVec3 0 nPrev (-(nPrev : ℤ) + cPrev)) .a =
          (.lastEvenA, mpVec3 0 ((nPrev : ℤ) - 1) (-(nPrev : ℤ) + cPrev + 1)) := by
        unfold CopylessLinearCRA.runStep; refine Prod.ext rfl ?_
        simpa [equalBlocksCRA, mpVec3, Int.sub_eq_add_neg] using
          eval_mpDiag3 0 (-1) 1 0 nPrev (-(nPrev : ℤ) + cPrev)
      rw [h1, h2, equalBlocksCRA_runFrom_repA .lastEvenA 0 (-1) 1 _ _ _ m rfl rfl]
      simp only [equalBlocksCRA, evalOutput, finSum_three, mpVec3, MinPlusInt.minPlusSemiring,
                 MinPlusInt.mul, MinPlusInt.add, blockCiAux]
      congr 1; omega
  | cons nNext rest' ih =>
    have hnNext : 0 < nNext := hrest nNext List.mem_cons_self
    have hrest' : ∀ x ∈ rest', 0 < x := fun x hx => hrest x (List.mem_cons_of_mem _ hx)
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hnNext)
    have hword : blockTailWord ((m + 1) :: rest') nLast =
        List.replicate (m + 1) BlockSym.a ++ [BlockSym.hash] ++ blockTailWord rest' nLast := by
      cases rest' <;> simp [blockTailWord, blockSeqWord, List.append_assoc]
    have hmergeEq : min ((nPrev : ℤ) - 2 + -2 * (m : ℤ)) (-(nPrev : ℤ) + cPrev + 0 * (m : ℤ)) =
        -((m + 1 : ℕ) : ℤ) +
          min ((nPrev : ℤ) - ((m + 1 : ℕ) : ℤ)) (-(nPrev : ℤ) + ((m + 1 : ℕ) : ℤ) + cPrev) := by
      omega
    cases odd with
    | true =>
      dsimp only
      simp only [↓reduceIte]
      rw [hword, CopylessLinearCRA.runFrom_append, CopylessLinearCRA.runFrom_append,
          List.replicate_succ]
      simp only [CopylessLinearCRA.runFrom_cons, CopylessLinearCRA.runFrom_nil]
      have h1 : equalBlocksCRA.runStep .afterOddHash (mpVec3 nPrev 0 (-(nPrev : ℤ) + cPrev)) .a =
          (.evenA, mpVec3 ((nPrev : ℤ) - 2) 1 (-(nPrev : ℤ) + cPrev)) := by
        unfold CopylessLinearCRA.runStep; refine Prod.ext rfl ?_
        simpa [equalBlocksCRA, mpVec3, Int.sub_eq_add_neg] using
          eval_mpDiag3 (-2) 1 0 nPrev 0 (-(nPrev : ℤ) + cPrev)
      rw [h1, equalBlocksCRA_runFrom_repA .evenA (-2) 1 0 _ _ _ m rfl rfl]
      have h2 : equalBlocksCRA.runStep .evenA
          (mpVec3 ((nPrev : ℤ) - 2 + -2 * (m : ℤ)) (1 + 1 * (m : ℤ))
            (-(nPrev : ℤ) + cPrev + 0 * (m : ℤ))) .hash =
          (.afterEvenHash, mpVec3 0 ((m + 1 : ℕ) : ℤ)
            (-((m + 1 : ℕ) : ℤ) +
              min ((nPrev : ℤ) - ((m + 1 : ℕ) : ℤ))
                  (-(nPrev : ℤ) + ((m + 1 : ℕ) : ℤ) + cPrev))) := by
        unfold CopylessLinearCRA.runStep; refine Prod.ext rfl ?_
        change _ = mpVec3 0 ((m + 1 : ℕ) : ℤ) _
        rw [show equalBlocksCRA.transUpd .evenA .hash = mpMergeXZ from rfl, eval_mpMergeXZ]
        funext i
        match i with
        | ⟨0, _⟩ => rfl
        | ⟨1, _⟩ => simp [mpVec3]; omega
        | ⟨2, _⟩ => simp only [mpVec3]; exact congrArg MinPlusInt.finite hmergeEq
      rw [h2]
      simpa only [Bool.false_eq_true, ↓reduceIte, blockCiAux, Nat.succ_eq_add_one] using
        ih false (min ((nPrev : ℤ) - ((m + 1 : ℕ) : ℤ))
          (-(nPrev : ℤ) + ((m + 1 : ℕ) : ℤ) + cPrev)) (m + 1) hrest'
    | false =>
      dsimp only
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [hword, CopylessLinearCRA.runFrom_append, CopylessLinearCRA.runFrom_append,
          List.replicate_succ]
      simp only [CopylessLinearCRA.runFrom_cons, CopylessLinearCRA.runFrom_nil]
      have h1 : equalBlocksCRA.runStep .afterEvenHash (mpVec3 0 nPrev (-(nPrev : ℤ) + cPrev)) .a =
          (.oddA, mpVec3 1 ((nPrev : ℤ) - 2) (-(nPrev : ℤ) + cPrev)) := by
        unfold CopylessLinearCRA.runStep; refine Prod.ext rfl ?_
        simpa [equalBlocksCRA, mpVec3, Int.sub_eq_add_neg] using
          eval_mpDiag3 1 (-2) 0 0 nPrev (-(nPrev : ℤ) + cPrev)
      rw [h1, equalBlocksCRA_runFrom_repA .oddA 1 (-2) 0 _ _ _ m rfl rfl]
      have h2 : equalBlocksCRA.runStep .oddA
          (mpVec3 (1 + 1 * (m : ℤ)) ((nPrev : ℤ) - 2 + -2 * (m : ℤ))
            (-(nPrev : ℤ) + cPrev + 0 * (m : ℤ))) .hash =
          (.afterOddHash, mpVec3 ((m + 1 : ℕ) : ℤ) 0
            (-((m + 1 : ℕ) : ℤ) +
              min ((nPrev : ℤ) - ((m + 1 : ℕ) : ℤ))
                  (-(nPrev : ℤ) + ((m + 1 : ℕ) : ℤ) + cPrev))) := by
        unfold CopylessLinearCRA.runStep; refine Prod.ext rfl ?_
        change _ = mpVec3 ((m + 1 : ℕ) : ℤ) 0 _
        rw [show equalBlocksCRA.transUpd .oddA .hash = mpMergeYZ from rfl, eval_mpMergeYZ]
        funext i
        match i with
        | ⟨0, _⟩ => simp [mpVec3]; omega
        | ⟨1, _⟩ => rfl
        | ⟨2, _⟩ => simp only [mpVec3]; exact congrArg MinPlusInt.finite hmergeEq
      rw [h2]
      simpa only [↓reduceIte, blockCiAux, Nat.succ_eq_add_one] using
        ih true (min ((nPrev : ℤ) - ((m + 1 : ℕ) : ℤ))
          (-(nPrev : ℤ) + ((m + 1 : ℕ) : ℤ) + cPrev)) (m + 1) hrest'

/-- **Lemma 6 (Daviaud & Ryzhikov 2023, p. 40:8):**
On `a^{n_1} ♯ ... ♯ a^{n_{p-1}} ♯♯ a^{n_p}` (`p ≥ 2`, all `n_i ≥ 1`), `equalBlocksCRA` outputs
`C_{p-1}`, which is `0` iff all blocks have the same length and `< 0` otherwise. -/
theorem lemma6_equalBlocks_eval (n₁ : ℕ) (rest : List ℕ) (nLast : ℕ)
    (hn₁ : 0 < n₁) (hrest : ∀ x ∈ rest, 0 < x) (hlast : 0 < nLast) :
    equalBlocksCRA.eval (blockSeqWord (n₁ :: rest) nLast) = .finite (blockCi n₁ rest nLast) ∧
    MinPlusInt.le (equalBlocksCRA.eval (blockSeqWord (n₁ :: rest) nLast)) (.finite 0) ∧
    (equalBlocksCRA.eval (blockSeqWord (n₁ :: rest) nLast) = .finite 0 ↔
      n₁ = nLast ∧ ∀ x ∈ rest, x = nLast) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn₁)
  have hword : blockSeqWord ((m + 1) :: rest) nLast =
      List.replicate (m + 1) BlockSym.a ++ [BlockSym.hash] ++ blockTailWord rest nLast := by
    cases rest <;> simp [blockTailWord, blockSeqWord, List.append_assoc]
  have heval : equalBlocksCRA.eval (blockSeqWord ((m + 1) :: rest) nLast) =
      .finite (blockCi (m + 1) rest nLast) := by
    unfold CopylessLinearCRA.eval CopylessLinearCRA.run
    have hstart : equalBlocksCRA.start = .start := rfl
    have hinit : equalBlocksCRA.initRegs = mpVec3 0 0 0 := by
      funext i; match i with | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ => rfl
    rw [hstart, hinit, hword, CopylessLinearCRA.runFrom_append, CopylessLinearCRA.runFrom_append,
        List.replicate_succ]
    simp only [CopylessLinearCRA.runFrom_cons, CopylessLinearCRA.runFrom_nil]
    have h1 : equalBlocksCRA.runStep .start (mpVec3 0 0 0) .a = (.firstA, mpVec3 1 0 (-1)) := by
      unfold CopylessLinearCRA.runStep; refine Prod.ext rfl ?_
      simpa [equalBlocksCRA, mpVec3] using eval_mpDiag3 1 0 (-1) 0 0 0
    rw [h1, equalBlocksCRA_runFrom_repA .firstA 1 0 (-1) 1 0 (-1) m rfl rfl]
    have h2 : equalBlocksCRA.runStep .firstA
        (mpVec3 (1 + 1 * (m : ℤ)) (0 + 0 * (m : ℤ)) (-1 + -1 * (m : ℤ))) .hash =
        (.afterFirstHash, mpVec3 ((m + 1 : ℕ) : ℤ) 0 (-((m + 1 : ℕ) : ℤ) + 0)) := by
      unfold CopylessLinearCRA.runStep; refine Prod.ext rfl ?_
      change _ = mpVec3 ((m + 1 : ℕ) : ℤ) 0 _
      rw [show equalBlocksCRA.transUpd .firstA .hash = mpDiag3 0 0 0 from rfl, eval_mpDiag3]
      funext i
      match i with
      | ⟨0, _⟩ => simp [mpVec3]; omega
      | ⟨1, _⟩ => simp [mpVec3]
      | ⟨2, _⟩ => simp [mpVec3]
    rw [h2]
    dsimp only
    have hne : blockTailWord rest nLast ≠ [] := by
      cases rest with
      | nil => simp [blockTailWord]
      | cons n2 rest' =>
        obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (hrest n2 List.mem_cons_self))
        cases rest' <;> simp [blockTailWord, blockSeqWord]
    cases hu : blockTailWord rest nLast with
    | nil => exact absurd hu hne
    | cons s u' =>
      have hsame' : equalBlocksCRA.runFrom .afterFirstHash
          (mpVec3 ((m + 1 : ℕ) : ℤ) 0 (-((m + 1 : ℕ) : ℤ) + 0)) (s :: u') =
          equalBlocksCRA.runFrom .afterOddHash
          (mpVec3 ((m + 1 : ℕ) : ℤ) 0 (-((m + 1 : ℕ) : ℤ) + 0)) (s :: u') := by
        cases s <;> rfl
      rw [hsame', ← hu]
      simpa only [↓reduceIte, blockCi] using equalBlocksCRA_runFrom_blocks true 0 (m + 1) rest nLast hrest hlast
  obtain ⟨hle, hiff⟩ := blockCiAux_spec 0 (Int.le_refl 0) (m + 1) rest nLast
  refine ⟨heval, by rw [heval]; exact hle, ?_⟩
  rw [heval, MinPlusInt.finite.injEq]; unfold blockCi; rw [hiff]; simp

/-- Helper parsing any word reaching an accepting state of `equalBlocksCRA`. -/
private theorem equalBlocksCRA_reach_parse (w : List BlockSym) :
    match (equalBlocksCRA.run w).1 with
    | .oneHash => w = equalBlockWord 0 0
    | .twoPlusHash => ∃ m : ℕ, 1 ≤ m ∧ w = equalBlockWord 0 m
    | .hashThenA => ∃ n : ℕ, 1 ≤ n ∧ w = equalBlockWord n 0
    | .lastOddA | .lastEvenA =>
        ∃ (n₁ : ℕ) (rest : List ℕ) (nLast : ℕ),
          0 < n₁ ∧ (∀ x ∈ rest, 0 < x) ∧ 0 < nLast ∧ w = blockSeqWord (n₁ :: rest) nLast
    | _ => True := by
  suffices h : ∀ (u : List BlockSym),
      match (equalBlocksCRA.run u).1 with
      | .start => u = []
      | .oneHash => u = [.hash]
      | .twoPlusHash => ∃ k : ℕ, 2 ≤ k ∧ u = List.replicate k .hash
      | .hashThenA => ∃ n : ℕ, 1 ≤ n ∧ u = [.hash] ++ List.replicate n .a
      | .firstA => ∃ n₁ : ℕ, 1 ≤ n₁ ∧ u = List.replicate n₁ .a
      | .afterFirstHash => ∃ n₁ : ℕ, 1 ≤ n₁ ∧ u = List.replicate n₁ .a ++ [.hash]
      | .evenA | .oddA =>
          ∃ (n₁ : ℕ) (rest : List ℕ) (nCur : ℕ),
            0 < n₁ ∧ (∀ x ∈ rest, 0 < x) ∧ 0 < nCur ∧
            u = (n₁ :: rest).flatMap (fun k => List.replicate k .a ++ [.hash]) ++
                List.replicate nCur .a
      | .afterEvenHash | .afterOddHash =>
          ∃ (n₁ : ℕ) (rest : List ℕ),
            0 < n₁ ∧ (∀ x ∈ rest, 0 < x) ∧
            u = (n₁ :: rest).flatMap (fun k => List.replicate k .a ++ [.hash])
      | .lastOddWait | .lastEvenWait =>
          ∃ (n₁ : ℕ) (rest : List ℕ),
            0 < n₁ ∧ (∀ x ∈ rest, 0 < x) ∧
            u = (n₁ :: rest).flatMap (fun k => List.replicate k .a ++ [.hash]) ++ [.hash]
      | .lastOddA | .lastEvenA =>
          ∃ (n₁ : ℕ) (rest : List ℕ) (nLast : ℕ),
            0 < n₁ ∧ (∀ x ∈ rest, 0 < x) ∧ 0 < nLast ∧
            u = (n₁ :: rest).flatMap (fun k => List.replicate k .a ++ [.hash]) ++
                [.hash] ++ List.replicate nLast .a
      | .dead => True by
    have hflat : ∀ (n₁ : ℕ) (rest : List ℕ) (nLast : ℕ),
        (n₁ :: rest).flatMap (fun k => List.replicate k BlockSym.a ++ [.hash]) ++
          [.hash] ++ List.replicate nLast .a = blockSeqWord (n₁ :: rest) nLast := by
      intro n₁ rest nLast
      induction rest generalizing n₁ with
      | nil => simp [blockSeqWord]
      | cons n₂ rest' ih =>
        simp only [List.flatMap_cons, blockSeqWord, List.append_assoc]
        rw [← ih n₂]; simp [List.append_assoc]
    have hw := h w
    cases hq : (equalBlocksCRA.run w).1 with
    | oneHash => rw [hq] at hw; exact hw
    | twoPlusHash =>
      rw [hq] at hw; obtain ⟨k, hk, hw'⟩ := hw
      refine ⟨k - 1, by omega, ?_⟩
      rw [hw']; unfold equalBlockWord
      have hrep : (List.replicate (k - 1) [BlockSym.hash]).flatten =
          List.replicate (k - 1) BlockSym.hash := by
        clear hk; induction (k - 1) with | zero => rfl | succ m ih => simp [List.replicate_succ, ih]
      simp only [List.replicate_zero, List.nil_append, List.append_nil, hrep]
      rw [← List.replicate_succ', Nat.sub_add_cancel (by omega : 1 ≤ k)]
    | hashThenA =>
      rw [hq] at hw; obtain ⟨n, hn, hw'⟩ := hw; exact ⟨n, hn, by rw [hw']; simp [equalBlockWord]⟩
    | lastOddA | lastEvenA =>
      rw [hq] at hw; obtain ⟨n₁, rest, nLast, h1, h2, h3, hw'⟩ := hw
      exact ⟨n₁, rest, nLast, h1, h2, h3, hw'.trans (hflat n₁ rest nLast)⟩
    | _ => trivial
  intro u
  induction u using List.reverseRecOn with
  | nil => rfl
  | append_singleton u s ih =>
    have hstep : (equalBlocksCRA.run (u ++ [s])).1 =
        equalBlocksCRA.step (equalBlocksCRA.run u).1 s := by
      simp [CopylessLinearCRA.run_append, CopylessLinearCRA.runStep]
    rw [hstep]
    cases hq : (equalBlocksCRA.run u).1 <;> rw [hq] at ih <;> cases s <;>
      dsimp only [equalBlocksCRA] <;> try trivial
    · subst ih; exact ⟨1, Nat.le_refl 1, rfl⟩
    · subst ih; rfl
    · subst ih; exact ⟨1, Nat.le_refl 1, rfl⟩
    · subst ih; exact ⟨2, Nat.le_refl 2, rfl⟩
    · obtain ⟨k, hk, rfl⟩ := ih; exact ⟨k + 1, by omega, by rw [List.replicate_succ']⟩
    · obtain ⟨n, hn, rfl⟩ := ih; exact ⟨n + 1, by omega, by simp [List.replicate_succ']⟩
    · obtain ⟨n₁, hn₁, rfl⟩ := ih; exact ⟨n₁ + 1, by omega, by rw [List.replicate_succ']⟩
    · obtain ⟨n₁, hn₁, rfl⟩ := ih; exact ⟨n₁, hn₁, rfl⟩
    · obtain ⟨n₁, hn₁, rfl⟩ := ih; exact ⟨n₁, [], 1, hn₁, by simp, by omega, by simp⟩
    · obtain ⟨n₁, hn₁, rfl⟩ := ih; exact ⟨n₁, [], hn₁, by simp, by simp⟩
    · obtain ⟨n₁, rest, nCur, h1, h2, h3, rfl⟩ := ih
      exact ⟨n₁, rest, nCur + 1, h1, h2, by omega, by simp [List.replicate_succ', List.append_assoc]⟩
    · obtain ⟨n₁, rest, nCur, h1, h2, h3, rfl⟩ := ih
      refine ⟨n₁, rest ++ [nCur], h1, ?_, by simp [List.flatMap_append, List.append_assoc]⟩
      intro x hx; rcases List.mem_append.mp hx with hx | hx
      · exact h2 x hx
      · simp at hx; subst hx; exact h3
    · obtain ⟨n₁, rest, h1, h2, rfl⟩ := ih; exact ⟨n₁, rest, 1, h1, h2, by omega, by simp⟩
    · obtain ⟨n₁, rest, h1, h2, rfl⟩ := ih; exact ⟨n₁, rest, h1, h2, rfl⟩
    · obtain ⟨n₁, rest, nCur, h1, h2, h3, rfl⟩ := ih
      exact ⟨n₁, rest, nCur + 1, h1, h2, by omega, by simp [List.replicate_succ', List.append_assoc]⟩
    · obtain ⟨n₁, rest, nCur, h1, h2, h3, rfl⟩ := ih
      refine ⟨n₁, rest ++ [nCur], h1, ?_, by simp [List.flatMap_append, List.append_assoc]⟩
      intro x hx; rcases List.mem_append.mp hx with hx | hx
      · exact h2 x hx
      · simp at hx; subst hx; exact h3
    · obtain ⟨n₁, rest, h1, h2, rfl⟩ := ih; exact ⟨n₁, rest, 1, h1, h2, by omega, by simp⟩
    · obtain ⟨n₁, rest, h1, h2, rfl⟩ := ih; exact ⟨n₁, rest, h1, h2, rfl⟩
    · obtain ⟨n₁, rest, h1, h2, rfl⟩ := ih; exact ⟨n₁, rest, 1, h1, h2, by omega, by simp⟩
    · obtain ⟨n₁, rest, nLast, h1, h2, h3, rfl⟩ := ih
      exact ⟨n₁, rest, nLast + 1, h1, h2, by omega, by simp [List.replicate_succ', List.append_assoc]⟩
    · obtain ⟨n₁, rest, h1, h2, rfl⟩ := ih; exact ⟨n₁, rest, 1, h1, h2, by omega, by simp⟩
    · obtain ⟨n₁, rest, nLast, h1, h2, h3, rfl⟩ := ih
      exact ⟨n₁, rest, nLast + 1, h1, h2, by omega, by simp [List.replicate_succ', List.append_assoc]⟩

/-- `equalBlockWord n (m + 1)` equals `blockSeqWord (List.replicate (m + 1) n) n`. -/
theorem equalBlockWord_succ_eq_blockSeqWord (n m : ℕ) :
    equalBlockWord n (m + 1) = blockSeqWord (List.replicate (m + 1) n) n := by
  induction m with
  | zero => simp [equalBlockWord, blockSeqWord]
  | succ m ih =>
    unfold equalBlockWord at ih ⊢
    rw [List.replicate_succ, List.flatten_cons, List.append_assoc, List.append_assoc,
        ← List.append_assoc _ [BlockSym.hash], ih]
    simp [List.replicate_succ, blockSeqWord, List.append_assoc]

/-- Forward direction of Proposition 5: `equalBlocksCRA` outputs `0` on `equalBlockWord n m`. -/
theorem equalBlocksCRA_eval_equalBlockWord (n m : ℕ) :
    equalBlocksCRA.eval (equalBlockWord n m) = .finite 0 := by
  have hstart : equalBlocksCRA.start = .start := rfl
  have hinit : equalBlocksCRA.initRegs = mpVec3 0 0 0 := by
    funext i; match i with | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ => rfl
  cases n with
  | zero =>
    cases m with
    | zero => rfl
    | succ m =>
      have hrep : ∀ k : ℕ, (equalBlocksCRA.runFrom .twoPlusHash (mpVec3 0 0 0)
          (List.replicate k .hash)).1 = .twoPlusHash := by
        intro k; induction k with
        | zero => rfl
        | succ k ihk =>
          rw [List.replicate_succ, CopylessLinearCRA.runFrom_cons]
          have hs : equalBlocksCRA.runStep .twoPlusHash (mpVec3 0 0 0) .hash =
              (.twoPlusHash, mpVec3 0 0 0) := by
            unfold CopylessLinearCRA.runStep; refine Prod.ext rfl ?_
            simpa [equalBlocksCRA, mpVec3] using eval_mpDiag3 0 0 0 0 0 0
          rw [hs]; exact ihk
      have heq : equalBlockWord 0 (m + 1) = .hash :: .hash :: List.replicate m .hash := by
        unfold equalBlockWord
        have hfl : ∀ k : ℕ, (List.replicate k [BlockSym.hash]).flatten =
            List.replicate k BlockSym.hash := by
          intro k; induction k with | zero => rfl | succ k ihk => simp [List.replicate_succ, ihk]
        have hsnoc : ∀ k : ℕ, List.replicate k BlockSym.hash ++ [BlockSym.hash] =
            BlockSym.hash :: List.replicate k BlockSym.hash := by
          intro k; induction k with | zero => rfl | succ k ihk => simp [List.replicate_succ, ihk]
        simp [hfl, List.replicate_succ, hsnoc]
      rw [heq]; unfold CopylessLinearCRA.eval CopylessLinearCRA.run
      rw [hstart, hinit, CopylessLinearCRA.runFrom_cons, CopylessLinearCRA.runFrom_cons]
      have hs1 : equalBlocksCRA.runStep .start (mpVec3 0 0 0) .hash = (.oneHash, mpVec3 0 0 0) := by
        unfold CopylessLinearCRA.runStep; refine Prod.ext rfl ?_
        simpa [equalBlocksCRA, mpVec3] using eval_mpDiag3 0 0 0 0 0 0
      have hs2 : equalBlocksCRA.runStep .oneHash (mpVec3 0 0 0) .hash =
          (.twoPlusHash, mpVec3 0 0 0) := by
        unfold CopylessLinearCRA.runStep; refine Prod.ext rfl ?_
        simpa [equalBlocksCRA, mpVec3] using eval_mpDiag3 0 0 0 0 0 0
      rw [hs1, hs2]
      change evalOutput MinPlusInt.minPlusSemiring
        (equalBlocksCRA.outFn (equalBlocksCRA.runFrom .twoPlusHash (mpVec3 0 0 0)
          (List.replicate m .hash)).1) _ = .finite 0
      rw [hrep m]; rfl
  | succ n =>
    cases m with
    | zero =>
      have hrep : ∀ k : ℕ, (equalBlocksCRA.runFrom .hashThenA (mpVec3 0 0 0)
          (List.replicate k .a)).1 = .hashThenA := by
        intro k; induction k with
        | zero => rfl
        | succ k ihk =>
          rw [List.replicate_succ, CopylessLinearCRA.runFrom_cons]
          have hs : equalBlocksCRA.runStep .hashThenA (mpVec3 0 0 0) .a =
              (.hashThenA, mpVec3 0 0 0) := by
            unfold CopylessLinearCRA.runStep; refine Prod.ext rfl ?_
            simpa [equalBlocksCRA, mpVec3] using eval_mpDiag3 0 0 0 0 0 0
          rw [hs]; exact ihk
      rw [show equalBlockWord (n + 1) 0 = .hash :: .a :: List.replicate n .a by
            simp [equalBlockWord, List.replicate_succ]]
      unfold CopylessLinearCRA.eval CopylessLinearCRA.run
      rw [hstart, hinit, CopylessLinearCRA.runFrom_cons, CopylessLinearCRA.runFrom_cons]
      have hs1 : equalBlocksCRA.runStep .start (mpVec3 0 0 0) .hash = (.oneHash, mpVec3 0 0 0) := by
        unfold CopylessLinearCRA.runStep; refine Prod.ext rfl ?_
        simpa [equalBlocksCRA, mpVec3] using eval_mpDiag3 0 0 0 0 0 0
      have hs2 : equalBlocksCRA.runStep .oneHash (mpVec3 0 0 0) .a = (.hashThenA, mpVec3 0 0 0) := by
        unfold CopylessLinearCRA.runStep; refine Prod.ext rfl ?_
        simpa [equalBlocksCRA, mpVec3] using eval_mpDiag3 0 0 0 0 0 0
      rw [hs1, hs2]
      change evalOutput MinPlusInt.minPlusSemiring
        (equalBlocksCRA.outFn (equalBlocksCRA.runFrom .hashThenA (mpVec3 0 0 0)
          (List.replicate n .a)).1) _ = .finite 0
      rw [hrep n]; rfl
    | succ m =>
      rw [equalBlockWord_succ_eq_blockSeqWord, List.replicate_succ]
      exact (lemma6_equalBlocks_eval (n + 1) (List.replicate m (n + 1)) (n + 1) (Nat.succ_pos n)
        (fun x hx => by rw [List.eq_of_mem_replicate hx]; exact Nat.succ_pos n)
        (Nat.succ_pos n)).2.2.mpr ⟨rfl, fun x hx => List.eq_of_mem_replicate hx⟩

/-- **Proposition 5 (Daviaud & Ryzhikov 2023, p. 40:6):**
`equalBlocksCRA` is a 3-register copyless linear min-plus CRA over `{a, ♯}` such that
`A(w) ≤ 0` for all `w` and `A(w) = 0 ↔ ∃ n m, w = (a^n ♯)^m ♯ a^n`. -/
theorem proposition5_equalBlocks (w : List BlockSym) :
    MinPlusInt.le (equalBlocksCRA.eval w) (.finite 0) ∧
    (equalBlocksCRA.eval w = .finite 0 ↔ ∃ n m : ℕ, w = equalBlockWord n m) := by
  have hreject : ∀ (hq : equalBlocksCRA.outFn (equalBlocksCRA.run w).1 = .const (.finite (-1))),
      MinPlusInt.le (equalBlocksCRA.eval w) (.finite 0) ∧
      (equalBlocksCRA.eval w = .finite 0 ↔ ∃ n m : ℕ, w = equalBlockWord n m) := by
    intro hq
    have hev : equalBlocksCRA.eval w = .finite (-1) := by
      unfold CopylessLinearCRA.eval; dsimp only; rw [hq]; rfl
    rw [hev]
    exact ⟨by simp [MinPlusInt.le], ⟨fun h => absurd h (by decide), fun ⟨n, m, hw⟩ => by
      have := equalBlocksCRA_eval_equalBlockWord n m; rw [← hw, hev] at this
      exact absurd this (by decide)⟩⟩
  have hparse := equalBlocksCRA_reach_parse w
  cases hq : (equalBlocksCRA.run w).1 <;> rw [hq] at hparse
  · exact hreject (by rw [hq]; rfl)
  · have hev : equalBlocksCRA.eval w = .finite 0 := by
      unfold CopylessLinearCRA.eval; dsimp only; rw [hq]; rfl
    rw [hev]; exact ⟨by simp [MinPlusInt.le], ⟨fun _ => ⟨0, 0, hparse⟩, fun _ => rfl⟩⟩
  · have hev : equalBlocksCRA.eval w = .finite 0 := by
      unfold CopylessLinearCRA.eval; dsimp only; rw [hq]; rfl
    obtain ⟨m, _, hw⟩ := hparse
    rw [hev]; exact ⟨by simp [MinPlusInt.le], ⟨fun _ => ⟨0, m, hw⟩, fun _ => rfl⟩⟩
  · have hev : equalBlocksCRA.eval w = .finite 0 := by
      unfold CopylessLinearCRA.eval; dsimp only; rw [hq]; rfl
    obtain ⟨n, _, hw⟩ := hparse
    rw [hev]; exact ⟨by simp [MinPlusInt.le], ⟨fun _ => ⟨n, 0, hw⟩, fun _ => rfl⟩⟩
  · exact hreject (by rw [hq]; rfl)
  · exact hreject (by rw [hq]; rfl)
  · exact hreject (by rw [hq]; rfl)
  · exact hreject (by rw [hq]; rfl)
  · exact hreject (by rw [hq]; rfl)
  · exact hreject (by rw [hq]; rfl)
  · exact hreject (by rw [hq]; rfl)
  · obtain ⟨n₁, rest, nLast, h1, h2, h3, rfl⟩ := hparse
    obtain ⟨_, hle, hiff⟩ := lemma6_equalBlocks_eval n₁ rest nLast h1 h2 h3
    refine ⟨hle, ⟨fun heq0 => ?_, fun ⟨n, m, hw⟩ => by
      rw [hw]; exact equalBlocksCRA_eval_equalBlockWord n m⟩⟩
    obtain ⟨rfl, hall⟩ := hiff.mp heq0
    refine ⟨n₁, rest.length + 1, ?_⟩
    rw [equalBlockWord_succ_eq_blockSeqWord, List.replicate_succ]
    congr 1; congr 1; exact List.eq_replicate_iff.mpr ⟨rfl, hall⟩
  · exact hreject (by rw [hq]; rfl)
  · obtain ⟨n₁, rest, nLast, h1, h2, h3, rfl⟩ := hparse
    obtain ⟨_, hle, hiff⟩ := lemma6_equalBlocks_eval n₁ rest nLast h1 h2 h3
    refine ⟨hle, ⟨fun heq0 => ?_, fun ⟨n, m, hw⟩ => by
      rw [hw]; exact equalBlocksCRA_eval_equalBlockWord n m⟩⟩
    obtain ⟨rfl, hall⟩ := hiff.mp heq0
    refine ⟨n₁, rest.length + 1, ?_⟩
    rw [equalBlockWord_succ_eq_blockSeqWord, List.replicate_succ]
    congr 1; congr 1; exact List.eq_replicate_iff.mpr ⟨rfl, hall⟩
  · exact hreject (by rw [hq]; rfl)

/-! ## Section 2: Example 9 (`p = 5`) and Adversarial Negative Controls -/

/-- **Example 9 Minsky Machine (Daviaud & Ryzhikov 2023, p. 40:12):**
5-state machine `q_1 --inc2--> q_2 --inc1--> q_3 --dec1--> q_4 --test1--> q_5` (`init = 0`,
`halt = 4`). -/
def example9Machine : DRMinskyMachine (Fin 5) where
  init := 0
  halt := 4
  instr
    | ⟨0, _⟩ => .inc2 1
    | ⟨1, _⟩ => .inc1 2
    | ⟨2, _⟩ => .branch1 2 3
    | ⟨3, _⟩ => .branch1 4 3
    | ⟨4, _⟩ => .halt
  halt_spec q := by
    match q with
    | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ => simp

/-- The valid halting run word of Example 9:
`w = inc2 a^1 inc1 a^3 dec1 a^6 test1 a^3 ♯ a^3`. -/
def example9RunWord : List DRSym :=
  encodeBlocks [(.inc2, 1), (.inc1, 3), (.dec1, 6), (.test1, 3)] 3

/-- `example9RunWord` is a genuine halting run word of `example9Machine`. -/
theorem example9_isRunWord : IsRunWord example9Machine example9RunWord := by
  refine ⟨[(.inc2, (0, 0)), (.inc1, (0, 1)), (.dec1, (1, 1)), (.test1, (0, 1))], (0, 1), ?_, rfl⟩
  exact DRMinskyMachine.DRRunFrom.cons rfl (by simp [opStep])
    (DRMinskyMachine.DRRunFrom.cons rfl (by simp [opStep])
      (DRMinskyMachine.DRRunFrom.cons rfl (by simp [opStep])
        (DRMinskyMachine.DRRunFrom.cons rfl (by simp [opStep])
          (DRMinskyMachine.DRRunFrom.nil 4 (0, 1)))))

/-- On `example9RunWord`, `simCRA` outputs `F.one` over EVERY `OrderedPeakSemifield K`. -/
theorem example9_simCRA_eval_one {K : Type} (F : OrderedPeakSemifield K) :
    (simCRA F example9Machine).eval example9RunWord = F.one :=
  ((theorem8_orderedPeakSemifield F example9Machine).2.1 example9RunWord).mpr example9_isRunWord

/-- Concrete kernel check: `simCRA` over min-plus outputs `.finite 0` on `example9RunWord`. -/
theorem example9_minPlus_zero :
    (simCRA MinPlusInt.minPlusSemifield example9Machine).eval example9RunWord = .finite 0 :=
  example9_simCRA_eval_one MinPlusInt.minPlusSemifield

/-- Concrete kernel check: `simCRA` over `ℚ_{≥0}` outputs `1` on `example9RunWord`. -/
theorem example9_plusTimes_one :
    (simCRA NNRat.plusTimesSemifield example9Machine).eval example9RunWord = NNRat.one :=
  example9_simCRA_eval_one NNRat.plusTimesSemifield

/-- **Negative Control (Repaired Lemma 10 Register-`z` Exponent):**
In Example 9 after reading `inc2 a^1 inc1 a^3 dec1` (`t_1 = inc2`, `n_1 = 1`, `t_2 = inc1`,
`n_2 = 3`, separator `t_3 = dec1`), register `z` equals `-c(inc1) · n_2 = -2 · 3 = -6` (strictly
different from `-d(inc1) · n_2 = -1 · 3 = -3`). -/
theorem nc_repaired_lemma10_example9_z :
    ((simCRA MinPlusInt.minPlusSemifield example9Machine).run
      [.op .inc2, .a, .op .inc1, .a, .a, .a, .op .dec1]).2 2 = .finite (-6) ∧
    (MinPlusInt.finite (-6) ≠ MinPlusInt.finite (-3)) :=
  ⟨rfl, by decide⟩

/-- **Negative Control (Plus-Times Reject Sentinel):**
In `(ℚ_{≥0}, +, ×, ≥)`, the additive zero `0` does NOT satisfy `0 ≺ 1` (since `0 < 1` is on the
wrong side of `1`), whereas the reject sentinel `f = 2` satisfies `2 ≺ 1`. -/
theorem nc_plusTimes_zero_sentinel_fails :
    ¬ NNRat.plusTimesSemifield.lt NNRat.zero NNRat.one ∧
    NNRat.plusTimesSemifield.lt NNRat.plusTimesSemifield.rejectVal NNRat.one :=
  ⟨NNRat.plusTimes_zero_not_lt_one, NNRat.plusTimesSemifield.rejectVal_lt_one⟩

/-- **Negative Control (Infinite-Order `α` Necessity):**
If `α` has finite order `2` (`α = -1 ∈ ℚ`), distinct block lengths `n_1 = 1` and `n_2 = 3` satisfy
`α^{n_1 - n_2} = (-1)^{-2} = 1`, collapsing soundness; by contrast, `OrderedPeakSemifield` enforces
`F.zpow F.alpha k = F.one ↔ k = 0`. -/
theorem nc_finite_order_alpha_fails :
    ((-1 : ℚ) ^ (2 : ℕ) = 1) ∧
    ∀ {K : Type} (F : OrderedPeakSemifield K) (k : ℤ), F.zpow F.alpha k = F.one ↔ k = 0 :=
  ⟨by decide, fun F k => ⟨fun hk => F.alpha_inf_order k hk, fun hk => by rw [hk, F.zpow_zero]⟩⟩

/-- Trivial 1-state immediately-halting Minsky machine (`init = halt = 0`, `p = 1`). -/
def trivialHaltMachine : DRMinskyMachine (Fin 1) where
  init := 0
  halt := 0
  instr _ := .halt
  halt_spec q := by match q with | ⟨0, _⟩ => simp

/-- **Negative Control (`init = halt`, `p = 1` Boundary):**
`simCRA` handles `M.init = M.halt` cleanly: `trivialHaltMachine.HasHaltingRun`, the empty word `[]`
evaluates to `F.one`, and every nonempty word evaluates strictly below `F.one` (`F.rejectVal`). -/
theorem nc_immediate_halt_p1 {K : Type} (F : OrderedPeakSemifield K) :
    trivialHaltMachine.HasHaltingRun ∧
    (simCRA F trivialHaltMachine).eval [] = F.one ∧
    ∀ (sym : DRSym) (w : List DRSym),
      F.lt ((simCRA F trivialHaltMachine).eval (sym :: w)) F.one := by
  have hthm := theorem8_orderedPeakSemifield F trivialHaltMachine
  have hrun : IsRunWord trivialHaltMachine [] :=
    ⟨[], (0, 0), DRMinskyMachine.DRRunFrom.nil 0 (0, 0), rfl⟩
  refine ⟨⟨[], (0, 0), DRMinskyMachine.DRRunFrom.nil 0 (0, 0)⟩, (hthm.2.1 []).mpr hrun, ?_⟩
  intro sym w
  refine ⟨hthm.1 (sym :: w), fun heq => ?_⟩
  obtain ⟨steps, vEnd, hr, hw⟩ := (hthm.2.1 (sym :: w)).mp heq
  cases steps with
  | nil => simp [encodeRunWord] at hw
  | cons st rest => cases hr with | cons ht _ _ => cases ht

/-- **Negative Control (Non-Divisible `dec1` Rejected):**
Even when `dec1` is syntactically allowed from `init`, applying `dec1` to the odd initial value
`n_1 = 1` (`dec1 a^1 ♯ a^1`) is arithmetically inconsistent (`c(dec1) · 1 = 1 ≠ 2 = d(dec1) · 1`)
and strictly rejected (`< 0` in min-plus). -/
theorem nc_nondivisible_dec_rejected :
    let M : DRMinskyMachine (Fin 2) :=
      { init := 0, halt := 1
        instr := fun | ⟨0, _⟩ => .branch1 0 1 | ⟨1, _⟩ => .halt
        halt_spec := fun q => by match q with | ⟨0, _⟩ | ⟨1, _⟩ => simp }
    MinPlusInt.minPlusSemifield.lt
      ((simCRA MinPlusInt.minPlusSemifield M).eval [.op .dec1, .a, .hash, .a]) (.finite 0) := by
  intro M
  have hthm := theorem8_orderedPeakSemifield MinPlusInt.minPlusSemifield M
  refine ⟨hthm.1 _, fun heq => ?_⟩
  have hrun := (hthm.2.1 _).mp heq
  have hne : M.init ≠ M.halt := by decide
  obtain ⟨blocks, nLast, hw, _, harith⟩ := (isRunWord_iff_preRun_and_arith M hne _).mp hrun
  have hbl : blocks = [(.dec1, 1)] ∧ nLast = 1 :=
    encodeBlocks_injective (by simpa [encodeBlocks] using hw.symm)
  rcases hbl with ⟨rfl, rfl⟩
  simp [ArithConsistent, opC, opD] at harith

/-- **Negative Control (Divisible `test1` Rejected by `preRunDFA`):**
If block 4 of `example9Machine` has even length `n_4 = 2` on `test1`, `preRunDFA` rejects the word
and `simCRA` outputs `F.rejectVal ≺ F.one`. -/
theorem nc_divisible_test_rejected {K : Type} (F : OrderedPeakSemifield K) :
    let wBad := encodeBlocks [(.inc2, 1), (.inc1, 3), (.dec1, 6), (.test1, 2)] 2
    ¬ (preRunDFA example9Machine).accepts wBad ∧
    F.lt ((simCRA F example9Machine).eval wBad) F.one := by
  intro wBad
  have hnotAcc : ¬ (preRunDFA example9Machine).accepts wBad := by
    intro hacc
    have hpre := (preRunDFA_accepts_iff example9Machine wBad).mp hacc
    obtain ⟨blocks, nLast, hw, ⟨_, _, _, _, _, _, htest⟩⟩ := hpre
    have hbl := encodeBlocks_injective (hw.symm)
    rcases hbl with ⟨rfl, rfl⟩
    have h4 : opTestOk .test1 2 := htest (.test1, 2) (by decide)
    exact h4.1 rfl ⟨1, rfl⟩
  have hthm := theorem8_orderedPeakSemifield F example9Machine
  refine ⟨hnotAcc, hthm.1 wBad, fun heq => ?_⟩
  have hrun := (hthm.2.1 wBad).mp heq
  have hne : example9Machine.init ≠ example9Machine.halt := by decide
  obtain ⟨blocks, nLast, hw, hpre, _⟩ := (isRunWord_iff_preRun_and_arith example9Machine hne wBad).mp hrun
  exact hnotAcc ((preRunDFA_accepts_iff example9Machine wBad).mpr ⟨blocks, nLast, hw, hpre⟩)

/-- **Negative Control (Malformed Words Rejected):**
Malformed inputs `[]`, `[.a]`, and `[.hash]` on `example9Machine` are strictly below `F.one`. -/
theorem nc_malformed_words_rejected {K : Type} (F : OrderedPeakSemifield K) :
    F.lt ((simCRA F example9Machine).eval []) F.one ∧
    F.lt ((simCRA F example9Machine).eval [.a]) F.one ∧
    F.lt ((simCRA F example9Machine).eval [.hash]) F.one := by
  have hsim : simCRA F example9Machine = simCRANonTriv F example9Machine := by
    simp [simCRA, example9Machine]
  rw [hsim]
  exact ⟨F.rejectVal_lt_one, F.rejectVal_lt_one, F.rejectVal_lt_one⟩

/-- **Negative Control (Proposition 5 Block-Length Perturbations):**
`equalBlocksCRA` outputs `0` on `a^2 ♯ a^2 ♯♯ a^2` (`equalBlockWord 2 2`) and strictly `< 0` on
every `±1` single-block perturbation. -/
theorem nc_block_perturbation_prop5 :
    equalBlocksCRA.eval (blockSeqWord [2, 2] 2) = .finite 0 ∧
    MinPlusInt.minPlusSemifield.lt (equalBlocksCRA.eval (blockSeqWord [1, 2] 2)) (.finite 0) ∧
    MinPlusInt.minPlusSemifield.lt (equalBlocksCRA.eval (blockSeqWord [2, 3] 2)) (.finite 0) ∧
    MinPlusInt.minPlusSemifield.lt (equalBlocksCRA.eval (blockSeqWord [2, 2] 1)) (.finite 0) := by
  have hlt : ∀ (n₁ n₂ n₃ : ℕ), 0 < n₁ → 0 < n₂ → 0 < n₃ →
      ¬ (n₁ = n₃ ∧ n₂ = n₃) →
      MinPlusInt.minPlusSemifield.lt (equalBlocksCRA.eval (blockSeqWord [n₁, n₂] n₃)) (.finite 0) := by
    intro n₁ n₂ n₃ h1 h2 h3 hne
    have hlem := lemma6_equalBlocks_eval n₁ [n₂] n₃ h1 (fun x hx => by simp at hx; subst hx; exact h2) h3
    refine ⟨hlem.2.1, fun heq => hne ?_⟩
    obtain ⟨h13, hall⟩ := hlem.2.2.mp heq
    exact ⟨h13, hall n₂ List.mem_cons_self⟩
  exact ⟨rfl,
    hlt 1 2 2 (by decide) (by decide) (by decide) (by decide),
    hlt 2 3 2 (by decide) (by decide) (by decide) (by decide),
    hlt 2 2 1 (by decide) (by decide) (by decide) (by decide)⟩

/-- **Negative Control / Generalization (Non-Archimedean Lexicographic Min-Plus Semifield):**
Theorem 8 instantiates identically over the non-Archimedean lexicographic semifield
`LexMinPlusInt` (`ℤ ×_{lex} ℤ ∪ {+∞}`). -/
theorem nc_lex_nonarchimedean_theorem8 {Q : Type} [DecidableEq Q] (M : DRMinskyMachine Q) :
    (∀ w, LexMinPlusInt.lexMinPlusSemifield.le
      ((simCRA LexMinPlusInt.lexMinPlusSemifield M).eval w) (.finite 0 0)) ∧
    (∀ w, (simCRA LexMinPlusInt.lexMinPlusSemifield M).eval w = .finite 0 0 ↔ IsRunWord M w) ∧
    ((∀ w, LexMinPlusInt.lexMinPlusSemifield.lt
      ((simCRA LexMinPlusInt.lexMinPlusSemifield M).eval w) (.finite 0 0)) ↔
      ¬ M.HasHaltingRun) :=
  theorem8_orderedPeakSemifield LexMinPlusInt.lexMinPlusSemifield M

/-! ## Section 3: Unified Sections 2–4 Formalization Atlas -/

/-- **Unified Sections 2–4 Atlas Theorem (Daviaud & Ryzhikov, MFCS 2023):**
Packages all formalized results from Sections 2–4 (strictly excluding deferred Theorem 4):
1. **Example 2 (Section 2):** 2-register copyless min-plus CRA `example2CRA` exact evaluation.
2. **Proposition 5 & Lemma 6 (Section 3):** 3-register copyless min-plus CRA `equalBlocksCRA`
   exact recognition of `(a^n ♯)^m ♯ a^n`.
3. **Theorem 8 & Repaired Lemma 10 (Section 4.3):** Unified 3-register copyless simulation over
   every `OrderedPeakSemifield K` (including `MinPlusInt`, `NNRat`, and non-Archimedean
   `LexMinPlusInt`).
4. **Theorem 3 (Section 2.2 / 4.4):** Unconditional undecidability (`¬ REPred ∧ ¬ ComputablePred`)
   of universality for 3-register copyless linear CRAs with resets over both `(ℤ ∪ {+∞}, min, +, ≤)`
   and `(ℚ_{≥0}, +, ×, ≥)`. -/
theorem daviaudR23_universality_atlas :
    (example2CRA.eval [] = .finite 0 ∧
      ∀ w, example2CRA.eval (w ++ [.hash]) = .finite 0) ∧
    (∀ w, MinPlusInt.le (equalBlocksCRA.eval w) (.finite 0) ∧
      (equalBlocksCRA.eval w = .finite 0 ↔ ∃ n m : ℕ, w = equalBlockWord n m)) ∧
    (∀ {K Q : Type} [DecidableEq Q] (F : OrderedPeakSemifield K) (M : DRMinskyMachine Q),
      (∀ w, F.le ((simCRA F M).eval w) F.one) ∧
      (∀ w, (simCRA F M).eval w = F.one ↔ IsRunWord M w) ∧
      ((∀ w, F.lt ((simCRA F M).eval w) F.one) ↔ ¬ M.HasHaltingRun)) ∧
    (¬ REPred MinPlus3CRAUniversal ∧ ¬ ComputablePred MinPlus3CRAUniversal) ∧
    (¬ REPred PlusTimes3CRAUniversal ∧ ¬ ComputablePred PlusTimes3CRAUniversal) :=
  ⟨⟨example2CRA_eval_nil, example2CRA_eval_append_hash⟩,
   proposition5_equalBlocks,
   fun F M => theorem8_orderedPeakSemifield F M,
   theorem3_minPlus_undecidable,
   theorem3_plusTimes_undecidable⟩

end PNP.DaviaudR23
