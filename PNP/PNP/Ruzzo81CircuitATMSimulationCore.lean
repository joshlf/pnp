/-
Copyright (c) 2026 Josh Liebow-Feeser.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Josh Liebow-Feeser
-/
import Mathlib.Data.Nat.Log
import Mathlib.Data.List.Basic
import Mathlib.Data.List.GetD
import PNP.Ruzzo81UniformCircuitCore

/-!
# Ruzzo (1981) Uniform Circuit / Alternating Machine Simulation Core

This module proves the bit-register gadget specifications, constructible resource-bound
subroutine framework, and the forward uniform-circuit-to-alternating-machine simulation
(Theorem 1a) of Walter L. Ruzzo, *On uniform circuit complexity*, *Journal of Computer and
System Sciences* 22(3):365–383, 1981 (`doi:10.1016/0022-0000(81)90038-6`), over `RuzzoCircuit`
and `RuzzoATM` from `PNP.Ruzzo81UniformCircuitCore`.

## Main Results

1. **Block-execution & constructibility library:** Deterministic multi-step execution (`DetRunsTo`),
   embedded instruction blocks (`HasBlock`), verified specifications for `bitWidthBlock`,
   `cmpEqBlock`, `peelRevBitsBlock`, `guessBitsBlock`, and `cmpLtBlock`, plus composable
   `BoundSubroutine` embedding (`BoundSubroutine.embed`, `constSubroutine`, `bitWidthSubroutine`).
2. **Theorem 1a (`ruzzo81_uniform_circuit_to_atm`):** Every `U_E^*`-uniform circuit family of
   size `Z(n)` and depth `T(n)` (with constructible block width `B_step(n) = Θ(log Z(n))`,
   gate-bit bound `G(n) = Θ(log Z(n))`, and depth bound `T_bound(n) = O(T(n))`, assuming
   `log Z ≤ O(T)`) is decided in `ATISP(O(T), O(log Z))` via batched on-the-fly path
   verification with tail-called `L_EC` queries (`evalCircuitCore`, `evalCircuitATM`).

The reverse simulation (`ruzzo81_atm_to_uniform_circuit`), uniformity collapse for
`T ≥ Ω((log Z)^2)`, simultaneous-resource inclusions, and flagship `NC^k` characterizations
are assembled in `PNP.Ruzzo81UniformNCCharacterizationTheorem`.
-/

set_option autoImplicit false

namespace PNP.Ruzzo81CircuitATMSimulationCore

open PNP.Ruzzo81UniformCircuitCore

/-! ## Section 1: One-Step Dispatch, `DetRunsTo`, `HasBlock`, and Constructible Bounds -/

/-- `bitWidth` of a sum satisfies `bitWidth (a + b) ≤ max (bitWidth a) (bitWidth b) + 1`. -/
theorem bitWidth_add_le (a b : Nat) : bitWidth (a + b) ≤ max (bitWidth a) (bitWidth b) + 1 := by
  have ha := lt_two_pow_bitWidth a
  have hb := lt_two_pow_bitWidth b
  let m := max (bitWidth a) (bitWidth b)
  have ha' : a < 2 ^ m := Nat.lt_of_lt_of_le ha (Nat.pow_le_pow_right (by omega) (le_max_left _ _))
  have hb' : b < 2 ^ m := Nat.lt_of_lt_of_le hb (Nat.pow_le_pow_right (by omega) (le_max_right _ _))
  have hsum : a + b < 2 ^ (m + 1) := by rw [Nat.pow_succ]; omega
  exact bitWidth_le_of_lt_two_pow (by omega) hsum

/-- `bitWidth` of a product satisfies `bitWidth (a * b) ≤ bitWidth a + bitWidth b`. -/
theorem bitWidth_mul_le (a b : Nat) : bitWidth (a * b) ≤ bitWidth a + bitWidth b := by
  have ha := lt_two_pow_bitWidth a
  have hb := lt_two_pow_bitWidth b
  have hmul : a * b < 2 ^ (bitWidth a + bitWidth b) := by
    rw [Nat.pow_add]
    exact Nat.mul_lt_mul_of_lt_of_lt ha hb
  exact bitWidth_le_of_lt_two_pow (by have := bitWidth_pos a; omega) hmul

/-- `bitWidth` of a power satisfies `bitWidth (a ^ k) ≤ k * bitWidth a + 1`. -/
theorem bitWidth_pow_le (a k : Nat) : bitWidth (a ^ k) ≤ k * bitWidth a + 1 := by
  induction k with
  | zero => simp [bitWidth]; decide
  | succ k ih =>
    rw [Nat.pow_succ]
    have h1 := bitWidth_mul_le (a ^ k) a
    have h2 : (k + 1) * bitWidth a = k * bitWidth a + bitWidth a := by
      rw [Nat.add_mul, Nat.one_mul]
    omega

/-- Elementary quadratic-log bound: `(bitWidth n) ^ 2 ≤ 4 * n + 4` for all `n`. -/
theorem bitWidth_sq_le (n : Nat) : bitWidth n * bitWidth n ≤ 4 * n + 4 := by
  have h4 : ∀ k : Nat, (k + 1) * (k + 1) ≤ 4 * 2 ^ k + 4 := by
    intro k
    induction k with
    | zero => simp
    | succ m ihm =>
      cases m with
      | zero => simp
      | succ m₁ =>
        cases m₁ with
        | zero => simp
        | succ m₂ =>
          have hstep : 2 * (m₂ + 3) + 1 ≤ 4 * 2 ^ (m₂ + 2) := by
            clear ihm
            induction m₂ with
            | zero => simp
            | succ r ihr => rw [Nat.pow_succ]; omega
          have hsq : (m₂ + 4) * (m₂ + 4) = (m₂ + 3) * (m₂ + 3) + (2 * (m₂ + 3) + 1) := by
            rw [show m₂ + 4 = (m₂ + 3) + 1 from rfl, Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]; omega
          rw [Nat.pow_succ]
          calc (m₂ + 1 + 1 + 1 + 1) * (m₂ + 1 + 1 + 1 + 1)
              = (m₂ + 4) * (m₂ + 4) := rfl
            _ = (m₂ + 3) * (m₂ + 3) + (2 * (m₂ + 3) + 1) := hsq
            _ ≤ 4 * 2 ^ (m₂ + 2) + 4 + 4 * 2 ^ (m₂ + 2) := Nat.add_le_add ihm hstep
            _ = 4 * (2 ^ (m₂ + 2) * 2) + 4 := by omega
  by_cases hn : n = 0
  · subst hn; simp [bitWidth]
  · have hlb : 2 ^ Nat.log2 n ≤ n := (Nat.le_log2 hn).1 (le_refl _)
    have h5 := h4 (Nat.log2 n)
    have hbw : bitWidth n = Nat.log2 n + 1 := rfl
    rw [hbw]; omega

/-- Overwriting the same register twice keeps only the latest value. -/
theorem updateReg_overwrite {R : Nat} (regs : Fin R → Nat) (r : Fin R) (v₁ v₂ : Nat) :
    updateReg (updateReg regs r v₁) r v₂ = updateReg regs r v₂ := by
  funext i; by_cases h : i = r <;> simp [updateReg, h]

/-- Updating two distinct registers commutes. -/
theorem updateReg_comm {R : Nat} (regs : Fin R → Nat) {r₁ r₂ : Fin R} (hne : r₁ ≠ r₂) (v₁ v₂ : Nat) :
    updateReg (updateReg regs r₁ v₁) r₂ v₂ = updateReg (updateReg regs r₂ v₂) r₁ v₁ := by
  funext i
  by_cases h1 : i = r₁
  · subst h1; simp [updateReg, hne]
  · by_cases h2 : i = r₂
    · subst h2; simp [updateReg, hne.symm]
    · simp [updateReg, h1, h2]

/-- Updating register `r` to its current value is a no-op. -/
theorem updateReg_self {R : Nat} (regs : Fin R → Nat) (r : Fin R) :
    updateReg regs r (regs r) = regs := by
  funext i; by_cases h : i = r <;> simp [updateReg, h]

private theorem updateReg_upd2_ab {R : Nat} (regs : Fin R → Nat) {a b : Fin R} (hne : a ≠ b)
    (va1 vb1 va2 vb2 : Nat) :
    updateReg (updateReg (updateReg (updateReg regs a va1) b vb1) a va2) b vb2 =
      updateReg (updateReg regs a va2) b vb2 := by
  let _ := hne
  funext i; by_cases hb : i = b
  · simp [updateReg, hb]
  · by_cases ha : i = a <;> simp [updateReg, hb, ha]

private theorem updateReg_upd3_abc {R : Nat} (regs : Fin R → Nat) {a b c : Fin R}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (va1 vb1 vc1 va2 vb2 vc2 : Nat) :
    updateReg (updateReg (updateReg (updateReg (updateReg (updateReg regs a va1) b vb1) c vc1)
      a va2) b vb2) c vc2 =
      updateReg (updateReg (updateReg regs a va2) b vb2) c vc2 := by
  let _ := hab; let _ := hac; let _ := hbc
  funext i; by_cases hc : i = c
  · simp [updateReg, hc]
  · by_cases hb : i = b
    · simp [updateReg, hb]
    · by_cases ha : i = a <;> simp [updateReg, hc, hb, ha]

private theorem updateReg_upd3_cab {R : Nat} (regs : Fin R → Nat) {a b c : Fin R}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (vc1 va1 vb1 va2 vb2 vc2 : Nat) :
    updateReg (updateReg (updateReg (updateReg (updateReg (updateReg regs c vc1) a va1) b vb1)
      a va2) b vb2) c vc2 =
      updateReg (updateReg (updateReg regs a va2) b vb2) c vc2 := by
  let _ := hab; let _ := hac; let _ := hbc
  funext i; by_cases hc : i = c
  · simp [updateReg, hc]
  · by_cases hb : i = b
    · simp [updateReg, hb]
    · by_cases ha : i = a <;> simp [updateReg, hc, hb, ha]

private theorem updateReg_upd3_acb {R : Nat} (regs : Fin R → Nat) {a b c : Fin R}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (va1 vc1 vb1 va2 vb2 vc2 : Nat) :
    updateReg (updateReg (updateReg (updateReg (updateReg (updateReg regs a va1) c vc1) b vb1)
      a va2) b vb2) c vc2 =
      updateReg (updateReg (updateReg regs a va2) b vb2) c vc2 := by
  let _ := hab; let _ := hac; let _ := hbc
  funext i; by_cases hc : i = c
  · simp [updateReg, hc]
  · by_cases hb : i = b
    · simp [updateReg, hb]
    · by_cases ha : i = a <;> simp [updateReg, hc, hb, ha]

end PNP.Ruzzo81CircuitATMSimulationCore

namespace PNP.Ruzzo81UniformCircuitCore

/-- One-step lookup helper for `.accept`. -/
theorem RuzzoATM.stepNext_accept {H : RuzzoATM} {n pc : Nat} {regs : Fin H.numRegs → Nat}
    (h : H.prog[pc]? = some .accept) : H.stepNext n (pc, regs) = .acc := by
  unfold RuzzoATM.stepNext; dsimp only; rw [h]

/-- One-step lookup helper for `.reject`. -/
theorem RuzzoATM.stepNext_reject {H : RuzzoATM} {n pc : Nat} {regs : Fin H.numRegs → Nat}
    (h : H.prog[pc]? = some .reject) : H.stepNext n (pc, regs) = .rej := by
  unfold RuzzoATM.stepNext; dsimp only; rw [h]

/-- One-step lookup helper for `.checkInputBit`. -/
theorem RuzzoATM.stepNext_checkInputBit {H : RuzzoATM} {n pc : Nat} {idx : Fin H.numRegs}
    {exp oob : Bool} {regs : Fin H.numRegs → Nat}
    (h : H.prog[pc]? = some (.checkInputBit idx exp oob)) :
    H.stepNext n (pc, regs) = .readBit (regs idx) exp oob := by
  unfold RuzzoATM.stepNext; dsimp only; rw [h]

/-- One-step lookup helper for `.branchExist`. -/
theorem RuzzoATM.stepNext_branchExist {H : RuzzoATM} {n pc q₀ q₁ : Nat} {regs : Fin H.numRegs → Nat}
    (h : H.prog[pc]? = some (.branchExist q₀ q₁)) :
    H.stepNext n (pc, regs) = .exist (q₀, regs) (q₁, regs) := by
  unfold RuzzoATM.stepNext; dsimp only; rw [h]

/-- One-step lookup helper for `.branchUniv`. -/
theorem RuzzoATM.stepNext_branchUniv {H : RuzzoATM} {n pc q₀ q₁ : Nat} {regs : Fin H.numRegs → Nat}
    (h : H.prog[pc]? = some (.branchUniv q₀ q₁)) :
    H.stepNext n (pc, regs) = .univ (q₀, regs) (q₁, regs) := by
  unfold RuzzoATM.stepNext; dsimp only; rw [h]

/-- One-step lookup helper for `.goto`. -/
theorem RuzzoATM.stepNext_goto {H : RuzzoATM} {n pc q : Nat} {regs : Fin H.numRegs → Nat}
    (h : H.prog[pc]? = some (.goto q)) :
    H.stepNext n (pc, regs) = .det (q, regs) := by
  unfold RuzzoATM.stepNext; dsimp only; rw [h]

/-- One-step lookup helper for `.branchZero`. -/
theorem RuzzoATM.stepNext_branchZero {H : RuzzoATM} {n pc qZ qP : Nat} {r : Fin H.numRegs}
    {regs : Fin H.numRegs → Nat} (h : H.prog[pc]? = some (.branchZero r qZ qP)) :
    H.stepNext n (pc, regs) = .det (if regs r == 0 then qZ else qP, regs) := by
  unfold RuzzoATM.stepNext; dsimp only; rw [h]

/-- One-step lookup helper for `.branchOdd`. -/
theorem RuzzoATM.stepNext_branchOdd {H : RuzzoATM} {n pc qE qO : Nat} {r : Fin H.numRegs}
    {regs : Fin H.numRegs → Nat} (h : H.prog[pc]? = some (.branchOdd r qE qO)) :
    H.stepNext n (pc, regs) = .det (if regs r % 2 == 1 then qO else qE, regs) := by
  unfold RuzzoATM.stepNext; dsimp only; rw [h]

/-- One-step lookup helper for `.setConst`. -/
theorem RuzzoATM.stepNext_setConst {H : RuzzoATM} {n pc v q : Nat} {dst : Fin H.numRegs}
    {regs : Fin H.numRegs → Nat} (h : H.prog[pc]? = some (.setConst dst v q)) :
    H.stepNext n (pc, regs) = .det (q, updateReg regs dst v) := by
  unfold RuzzoATM.stepNext; dsimp only; rw [h]

/-- One-step lookup helper for `.copy`. -/
theorem RuzzoATM.stepNext_copy {H : RuzzoATM} {n pc q : Nat} {dst src : Fin H.numRegs}
    {regs : Fin H.numRegs → Nat} (h : H.prog[pc]? = some (.copy dst src q)) :
    H.stepNext n (pc, regs) = .det (q, updateReg regs dst (regs src)) := by
  unfold RuzzoATM.stepNext; dsimp only; rw [h]

/-- One-step lookup helper for `.loadLen`. -/
theorem RuzzoATM.stepNext_loadLen {H : RuzzoATM} {n pc q : Nat} {dst : Fin H.numRegs}
    {regs : Fin H.numRegs → Nat} (h : H.prog[pc]? = some (.loadLen dst q)) :
    H.stepNext n (pc, regs) = .det (q, updateReg regs dst n) := by
  unfold RuzzoATM.stepNext; dsimp only; rw [h]

/-- One-step lookup helper for `.shlBit`. -/
theorem RuzzoATM.stepNext_shlBit {H : RuzzoATM} {n pc q : Nat} {dst : Fin H.numRegs} {b : Bool}
    {regs : Fin H.numRegs → Nat} (h : H.prog[pc]? = some (.shlBit dst b q)) :
    H.stepNext n (pc, regs) = .det (q, updateReg regs dst (2 * regs dst + b.toNat)) := by
  unfold RuzzoATM.stepNext; dsimp only; rw [h]

/-- One-step lookup helper for `.shr`. -/
theorem RuzzoATM.stepNext_shr {H : RuzzoATM} {n pc q : Nat} {dst : Fin H.numRegs}
    {regs : Fin H.numRegs → Nat} (h : H.prog[pc]? = some (.shr dst q)) :
    H.stepNext n (pc, regs) = .det (q, updateReg regs dst (regs dst / 2)) := by
  unfold RuzzoATM.stepNext; dsimp only; rw [h]

/-- One-step lookup helper for `.inc`. -/
theorem RuzzoATM.stepNext_inc {H : RuzzoATM} {n pc q : Nat} {dst : Fin H.numRegs}
    {regs : Fin H.numRegs → Nat} (h : H.prog[pc]? = some (.inc dst q)) :
    H.stepNext n (pc, regs) = .det (q, updateReg regs dst (regs dst + 1)) := by
  unfold RuzzoATM.stepNext; dsimp only; rw [h]

/-- One-step lookup helper for `.dec`. -/
theorem RuzzoATM.stepNext_dec {H : RuzzoATM} {n pc q : Nat} {dst : Fin H.numRegs}
    {regs : Fin H.numRegs → Nat} (h : H.prog[pc]? = some (.dec dst q)) :
    H.stepNext n (pc, regs) = .det (q, updateReg regs dst (regs dst - 1)) := by
  unfold RuzzoATM.stepNext; dsimp only; rw [h]

/-- Deterministic multi-step transition relation keeping all intermediate registers in space `S`. -/
def RuzzoATM.DetRunsTo (H : RuzzoATM) (n S : Nat) :
    Nat → Cfg H.numRegs → Cfg H.numRegs → Prop
  | 0, c₁, c₂ => c₁ = c₂
  | t + 1, c₁, c₂ =>
    c₁.InSpace S ∧ ∃ c', H.stepNext n c₁ = .det c' ∧ H.DetRunsTo n S t c' c₂

/-- Reflexive zero-step `DetRunsTo`. -/
theorem RuzzoATM.DetRunsTo.refl {H : RuzzoATM} {n S : Nat} (c : Cfg H.numRegs) :
    H.DetRunsTo n S 0 c c := rfl

/-- Single-step `DetRunsTo`. -/
theorem RuzzoATM.DetRunsTo.single {H : RuzzoATM} {n S : Nat} {c₁ c₂ : Cfg H.numRegs}
    (hs : c₁.InSpace S) (hstep : H.stepNext n c₁ = .det c₂) :
    H.DetRunsTo n S 1 c₁ c₂ :=
  ⟨hs, c₂, hstep, rfl⟩

/-- Transitivity of `DetRunsTo` (exact step addition). -/
theorem RuzzoATM.DetRunsTo.trans {H : RuzzoATM} {n S t₁ t₂ : Nat} {c₁ c₂ c₃ : Cfg H.numRegs}
    (h₁ : H.DetRunsTo n S t₁ c₁ c₂) (h₂ : H.DetRunsTo n S t₂ c₂ c₃) :
    H.DetRunsTo n S (t₁ + t₂) c₁ c₃ := by
  induction t₁ generalizing c₁ with
  | zero => subst h₁; simpa using h₂
  | succ t₁ ih =>
    rcases h₁ with ⟨hs, c', hstep, hrest⟩
    have heq : t₁ + 1 + t₂ = (t₁ + t₂) + 1 := by omega
    rw [heq]
    exact ⟨hs, c', hstep, ih hrest⟩

/-- Monotonicity of `DetRunsTo` in the space parameter `S`. -/
theorem RuzzoATM.DetRunsTo.mono_space {H : RuzzoATM} {n S₁ S₂ t : Nat} {c₁ c₂ : Cfg H.numRegs}
    (h : H.DetRunsTo n S₁ t c₁ c₂) (hS : S₁ ≤ S₂) : H.DetRunsTo n S₂ t c₁ c₂ := by
  have hpow : 2 ^ S₁ ≤ 2 ^ S₂ := Nat.pow_le_pow_right (by omega) hS
  induction t generalizing c₁ with
  | zero => exact h
  | succ t ih =>
    rcases h with ⟨hs, c', hstep, hrest⟩
    exact ⟨fun r => Nat.lt_of_lt_of_le (hs r) hpow, c', hstep, ih hrest⟩

/-- Lift `DetRunsTo` to `HaltsIn`, `SpaceBoundedRun`, and `eval`. -/
theorem RuzzoATM.DetRunsTo.lift {H : RuzzoATM} {x : Word} {S t₁ t₂ : Nat} {c₁ c₂ : Cfg H.numRegs}
    (h : H.DetRunsTo x.length S t₁ c₁ c₂) :
    (H.HaltsIn x (t₁ + t₂) c₁ ↔ H.HaltsIn x t₂ c₂) ∧
    (H.SpaceBoundedRun x S (t₁ + t₂) c₁ ↔ H.SpaceBoundedRun x S t₂ c₂) ∧
    H.eval x (t₁ + t₂) c₁ = H.eval x t₂ c₂ := by
  induction t₁ generalizing c₁ with
  | zero => subst h; simp
  | succ t₁ ih =>
    rcases h with ⟨hs, c', hstep, hrest⟩
    have heq : t₁ + 1 + t₂ = (t₁ + t₂) + 1 := by omega
    rw [heq]
    have hrec := ih hrest
    refine ⟨?_, ?_, ?_⟩
    · rw [H.haltsIn_step_det hstep]; exact hrec.1
    · rw [H.space_step_det hstep]; exact ⟨fun h => hrec.2.1.mp h.2, fun h => ⟨hs, hrec.2.1.mpr h⟩⟩
    · rw [H.eval_step_det hstep]; exact hrec.2.2

end PNP.Ruzzo81UniformCircuitCore

namespace PNP.Ruzzo81CircuitATMSimulationCore

open PNP.Ruzzo81UniformCircuitCore

/-- `HasBlock H off blk` states that instruction slice `blk` is embedded verbatim in `H.prog` at `off`. -/
def HasBlock (H : RuzzoATM) (off : Nat) (blk : List (Instr H.numRegs)) : Prop :=
  ∀ i (hi : i < blk.length), H.prog[off + i]? = some blk[i]

/-- Any machine `H` contains its own full program at offset `0`. -/
theorem hasBlock_self (H : RuzzoATM) : HasBlock H 0 H.prog := by
  intro i hi; simp [hi]

/-- Extract the left prefix of a concatenated block. -/
theorem HasBlock.append_left {H : RuzzoATM} {off : Nat} {a b : List (Instr H.numRegs)}
    (h : HasBlock H off (a ++ b)) : HasBlock H off a := by
  intro i hi
  have h1 := h i (by simp; omega)
  rwa [List.getElem_append_left hi] at h1

/-- Extract the right suffix of a concatenated block. -/
theorem HasBlock.append_right {H : RuzzoATM} {off : Nat} {a b : List (Instr H.numRegs)}
    (h : HasBlock H off (a ++ b)) : HasBlock H (off + a.length) b := by
  intro i hi
  have h1 := h (a.length + i) (by simp; omega)
  have hidx : off + a.length + i = off + (a.length + i) := by omega
  rw [hidx, h1, List.getElem_append_right (by omega : a.length ≤ a.length + i)]
  simp

/-- Helper: updating register `dst` to `v < 2 ^ S` preserves `Cfg.InSpace S`. -/
theorem inSpace_update {R : Nat} {pc S v : Nat} {regs : Fin R → Nat} {dst : Fin R}
    (h : Cfg.InSpace S (pc, regs)) (hv : v < 2 ^ S) :
    Cfg.InSpace S (pc, updateReg regs dst v) := by
  intro r; dsimp only; by_cases hr : r = dst
  · subst hr; simpa [updateReg_same] using hv
  · rw [updateReg_ne _ hr]; exact h r

/-- `Cfg.InSpace S` is independent of the program counter. -/
theorem inSpace_pc {R : Nat} {pc₁ pc₂ S : Nat} {regs : Fin R → Nat}
    (h : Cfg.InSpace S (pc₁, regs)) : Cfg.InSpace S (pc₂, regs) := h

/-! ### Verified Specifications for M1 Bit-Register Gadgets -/

/-- Exact specification of `bitWidthBlock`: computes `dst := bitWidth (regs src)` in `≤ 4 * bitWidth (regs src) + 3`
deterministic steps, preserving all registers except `dst` and `tmp` (leaving `tmp = 0`). -/
theorem bitWidthBlock_spec {H : RuzzoATM} {off qDone n S : Nat}
    {src dst tmp : Fin H.numRegs} (hdt : dst ≠ tmp) (hst : src ≠ tmp) (hsd : src ≠ dst)
    (hb : HasBlock H off (bitWidthBlock src dst tmp off qDone))
    (regs : Fin H.numRegs → Nat)
    (hsp : Cfg.InSpace S (off, regs)) (hS : bitWidth (regs src) < 2 ^ S) :
    ∃ t ≤ 4 * bitWidth (regs src) + 3,
      H.DetRunsTo n S t (off, regs)
        (qDone, updateReg (updateReg regs tmp 0) dst (bitWidth (regs src))) := by
  let _ := hst; let _ := hsd
  have hloop : ∀ (v acc : Nat) (r : Fin H.numRegs → Nat),
      r tmp = v → r dst = acc → Cfg.InSpace S (off + 2, r) →
      (∀ k, acc + k ≤ bitWidth (regs src) → acc + k < 2 ^ S) →
      (acc + (bitWidth v - 1) = bitWidth (regs src)) →
      ∃ t ≤ 4 * (bitWidth v - 1) + 2,
        H.DetRunsTo n S t (off + 2, r)
          (qDone, updateReg (updateReg r tmp 0) dst (bitWidth (regs src))) := by
    intro v
    induction v using Nat.strong_induction_on with
    | _ v ih =>
      intro acc r htmp hdst hrsp hacc_lt hinv
      have h2 : H.prog[off + 2]? = some (.shr tmp (off + 3)) := hb 2 (by simp [bitWidthBlock])
      have h3 : H.prog[off + 3]? = some (.branchZero tmp qDone (off + 4)) := hb 3 (by simp [bitWidthBlock])
      have h4 : H.prog[off + 4]? = some (.inc dst (off + 2)) := hb 4 (by simp [bitWidthBlock])
      have hs2 : H.DetRunsTo n S 1 (off + 2, r) (off + 3, updateReg r tmp (v / 2)) := by
        refine RuzzoATM.DetRunsTo.single hrsp ?_
        rw [H.stepNext_shr h2, htmp]
      have hrsp3 : Cfg.InSpace S (off + 3, updateReg r tmp (v / 2)) :=
        inSpace_update hrsp (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (htmp ▸ hrsp tmp))
      by_cases hv2 : v / 2 = 0
      · have hbw1 : bitWidth v = 1 := by
          have hvle : v ≤ 1 := by omega
          rcases (by omega : v = 0 ∨ v = 1) with rfl | rfl <;> decide
        have hacc_eq : acc = bitWidth (regs src) := by omega
        have hs3 : H.DetRunsTo n S 1 (off + 3, updateReg r tmp (v / 2))
            (qDone, updateReg r tmp 0) := by
          refine RuzzoATM.DetRunsTo.single hrsp3 ?_
          rw [H.stepNext_branchZero h3, updateReg_same, hv2]; simp
        refine ⟨2, by omega, ?_⟩
        have htr := hs2.trans hs3
        have hfin : updateReg (updateReg r tmp 0) dst (bitWidth (regs src)) = updateReg r tmp 0 := by
          rw [← hacc_eq, ← hdst, ← updateReg_ne r hdt (val := 0)]
          exact updateReg_self _ dst
        rwa [hfin]
      · have hv_ge2 : 2 ≤ v := by omega
        have hv2_lt : v / 2 < v := Nat.div_lt_self (by omega) (by omega)
        have hbw_step : bitWidth (v / 2) + 1 = bitWidth v := bitWidth_div_two_succ hv_ge2
        have hbw_pos : 1 ≤ bitWidth (v / 2) := bitWidth_pos (v / 2)
        have hs3 : H.DetRunsTo n S 1 (off + 3, updateReg r tmp (v / 2))
            (off + 4, updateReg r tmp (v / 2)) := by
          refine RuzzoATM.DetRunsTo.single hrsp3 ?_
          rw [H.stepNext_branchZero h3, updateReg_same]
          have hne : (v / 2 == 0) = false := beq_false_of_ne hv2
          simp [hne]
        have hs4 : H.DetRunsTo n S 1 (off + 4, updateReg r tmp (v / 2))
            (off + 2, updateReg (updateReg r tmp (v / 2)) dst (acc + 1)) := by
          refine RuzzoATM.DetRunsTo.single hrsp3 ?_
          rw [H.stepNext_inc h4, updateReg_ne _ hdt, hdst]
        have hrsp2' : Cfg.InSpace S (off + 2, updateReg (updateReg r tmp (v / 2)) dst (acc + 1)) :=
          inSpace_update hrsp3 (hacc_lt 1 (by omega))
        obtain ⟨t', ht', hrec⟩ := ih (v / 2) hv2_lt (acc + 1)
          (updateReg (updateReg r tmp (v / 2)) dst (acc + 1))
          (by rw [updateReg_ne _ hdt.symm, updateReg_same])
          (by rw [updateReg_same])
          hrsp2'
          (fun k hk => by
            have := hacc_lt (k + 1) (by omega)
            have : acc + 1 + k = acc + (k + 1) := by omega
            rwa [this])
          (by omega)
        refine ⟨3 + t', by omega, ?_⟩
        have htr := ((hs2.trans hs3).trans hs4).trans hrec
        rw [updateReg_upd2_ab r hdt.symm (v / 2) (acc + 1) 0 (bitWidth (regs src))] at htr
        have h3eq : 1 + 1 + 1 + t' = 3 + t' := by omega
        rwa [h3eq] at htr
  have h0 : H.prog[off + 0]? = some (.copy tmp src (off + 1)) := hb 0 (by simp [bitWidthBlock])
  have h1 : H.prog[off + 1]? = some (.setConst dst 1 (off + 2)) := hb 1 (by simp [bitWidthBlock])
  have hs0 : H.DetRunsTo n S 1 (off, regs) (off + 1, updateReg regs tmp (regs src)) := by
    refine RuzzoATM.DetRunsTo.single hsp ?_
    simpa [Nat.add_zero] using H.stepNext_copy (n := n) (regs := regs) h0
  have hrsp1 : Cfg.InSpace S (off + 1, updateReg regs tmp (regs src)) :=
    inSpace_update hsp (hsp src)
  have hs1 : H.DetRunsTo n S 1 (off + 1, updateReg regs tmp (regs src))
      (off + 2, updateReg (updateReg regs tmp (regs src)) dst 1) := by
    refine RuzzoATM.DetRunsTo.single hrsp1 ?_
    exact H.stepNext_setConst h1
  have h1_lt : 1 < 2 ^ S := Nat.lt_of_le_of_lt (bitWidth_pos (regs src)) hS
  have hrsp2 : Cfg.InSpace S (off + 2, updateReg (updateReg regs tmp (regs src)) dst 1) :=
    inSpace_update hrsp1 h1_lt
  have hbw_eq : 1 + (bitWidth (regs src) - 1) = bitWidth (regs src) := by
    have := bitWidth_pos (regs src); omega
  obtain ⟨t', ht', hrec⟩ := hloop (regs src) 1 (updateReg (updateReg regs tmp (regs src)) dst 1)
    (by rw [updateReg_ne _ hdt.symm, updateReg_same])
    (by rw [updateReg_same])
    hrsp2
    (fun k hk => Nat.lt_of_le_of_lt hk hS)
    hbw_eq
  refine ⟨2 + t', by omega, ?_⟩
  have htr := (hs0.trans hs1).trans hrec
  rw [updateReg_upd2_ab regs hdt.symm (regs src) 1 0 (bitWidth (regs src))] at htr
  have h2eq : 1 + 1 + t' = 2 + t' := by omega
  rwa [h2eq] at htr

/-- Exact specification of `cmpEqBlock`: branches to `qEq` iff `regs r₁ = regs r₂`, else `qNe`,
in `≤ 7 * max (bitWidth (regs r₁)) (bitWidth (regs r₂)) + 4` deterministic steps. -/
theorem cmpEqBlock_spec {H : RuzzoATM} {off qEq qNe n S : Nat}
    {r₁ r₂ tmp₁ tmp₂ : Fin H.numRegs}
    (ht12 : tmp₁ ≠ tmp₂) (h1t1 : r₁ ≠ tmp₁) (h2t1 : r₂ ≠ tmp₁) (h1t2 : r₁ ≠ tmp₂) (h2t2 : r₂ ≠ tmp₂)
    (hb : HasBlock H off (cmpEqBlock r₁ r₂ tmp₁ tmp₂ off qEq qNe))
    (regs : Fin H.numRegs → Nat) (hsp : Cfg.InSpace S (off, regs)) :
    ∃ (t v₁ v₂ : Nat),
      t ≤ 7 * max (bitWidth (regs r₁)) (bitWidth (regs r₂)) + 4 ∧
      v₁ < 2 ^ S ∧ v₂ < 2 ^ S ∧
      H.DetRunsTo n S t (off, regs)
        (if regs r₁ = regs r₂ then qEq else qNe,
          updateReg (updateReg regs tmp₁ v₁) tmp₂ v₂) := by
  let _ := h1t1; let _ := h1t2; let _ := h2t2
  let nzBits : Nat → Nat := fun x => if x = 0 then 0 else bitWidth x
  have hnz_le : ∀ x, nzBits x ≤ bitWidth x := fun x => by dsimp [nzBits]; split_ifs <;> omega
  have hnz_step : ∀ x, x ≠ 0 → nzBits (x / 2) + 1 ≤ nzBits x := by
    intro x hx
    dsimp [nzBits]
    by_cases hx1 : x = 1
    · subst hx1; decide
    · have hdiv : x / 2 ≠ 0 := by omega
      simp only [hx, hdiv, ↓reduceIte]
      have := bitWidth_div_two_succ (by omega : 2 ≤ x)
      omega
  have hloop : ∀ (m a b : Nat) (r : Fin H.numRegs → Nat),
      a + b ≤ m → r tmp₁ = a → r tmp₂ = b → Cfg.InSpace S (off + 2, r) →
      ∃ (t v₁ v₂ : Nat),
        t ≤ 7 * max (nzBits a) (nzBits b) + 2 ∧
        v₁ < 2 ^ S ∧ v₂ < 2 ^ S ∧
        H.DetRunsTo n S t (off + 2, r)
          (if a = b then qEq else qNe, updateReg (updateReg r tmp₁ v₁) tmp₂ v₂) := by
    intro m
    induction m with
    | zero =>
      intro a b r hle ha hb_r hrsp
      have ha0 : a = 0 := by omega
      have hb0 : b = 0 := by omega
      subst ha0; subst hb0
      have p2 : H.prog[off + 2]? = some (.branchZero tmp₁ (off + 3) (off + 4)) :=
        hb 2 (by simp [cmpEqBlock])
      have p3 : H.prog[off + 3]? = some (.branchZero tmp₂ qEq qNe) :=
        hb 3 (by simp [cmpEqBlock])
      have s2 : H.DetRunsTo n S 1 (off + 2, r) (off + 3, r) :=
        RuzzoATM.DetRunsTo.single hrsp (by rw [H.stepNext_branchZero p2, ha]; simp)
      have s3 : H.DetRunsTo n S 1 (off + 3, r) (qEq, r) :=
        RuzzoATM.DetRunsTo.single hrsp (by rw [H.stepNext_branchZero p3, hb_r]; simp)
      refine ⟨2, 0, 0, by simp [nzBits], Nat.two_pow_pos S, Nat.two_pow_pos S, ?_⟩
      have hself : updateReg (updateReg r tmp₁ 0) tmp₂ 0 = r := by
        have h1 : updateReg r tmp₁ 0 = r := by rw [← ha, updateReg_self]
        rw [h1, ← hb_r, updateReg_self]
      simpa [hself] using s2.trans s3
    | succ m ih =>
      intro a b r hle ha hb_r hrsp
      have p2 : H.prog[off + 2]? = some (.branchZero tmp₁ (off + 3) (off + 4)) := hb 2 (by simp [cmpEqBlock])
      have p3 : H.prog[off + 3]? = some (.branchZero tmp₂ qEq qNe) := hb 3 (by simp [cmpEqBlock])
      have p5 : H.prog[off + 5]? = some (.branchOdd tmp₁ (off + 6) (off + 7)) := hb 5 (by simp [cmpEqBlock])
      have hself : updateReg (updateReg r tmp₁ a) tmp₂ b = r := by
        have h1 : updateReg r tmp₁ a = r := by rw [← ha, updateReg_self]
        rw [h1, ← hb_r, updateReg_self]
      by_cases ha0 : a = 0
      · have s2 : H.DetRunsTo n S 1 (off + 2, r) (off + 3, r) :=
          RuzzoATM.DetRunsTo.single hrsp (by rw [H.stepNext_branchZero p2, ha, ha0]; simp)
        by_cases hb0 : b = 0
        · have s3 : H.DetRunsTo n S 1 (off + 3, r) (qEq, r) :=
            RuzzoATM.DetRunsTo.single hrsp (by rw [H.stepNext_branchZero p3, hb_r, hb0]; simp)
          refine ⟨2, a, b, by omega, ha ▸ hrsp tmp₁, hb_r ▸ hrsp tmp₂, ?_⟩
          rw [hself]; simpa [ha0, hb0] using s2.trans s3
        · have s3 : H.DetRunsTo n S 1 (off + 3, r) (qNe, r) :=
            RuzzoATM.DetRunsTo.single hrsp (by
              rw [H.stepNext_branchZero p3, hb_r, beq_false_of_ne hb0]; simp)
          refine ⟨2, a, b, by omega, ha ▸ hrsp tmp₁, hb_r ▸ hrsp tmp₂, ?_⟩
          rw [hself]; simpa [ha0, Ne.symm hb0] using s2.trans s3
      · have s2 : H.DetRunsTo n S 1 (off + 2, r) (off + 4, r) :=
          RuzzoATM.DetRunsTo.single hrsp (by
            rw [H.stepNext_branchZero p2, ha, beq_false_of_ne ha0]; simp)
        by_cases hb0 : b = 0
        · have s4 : H.DetRunsTo n S 1 (off + 4, r) (qNe, r) :=
          RuzzoATM.DetRunsTo.single hrsp (by rw [H.stepNext_branchZero (hb 4 (by simp [cmpEqBlock])), hb_r, hb0]; simp)
          refine ⟨2, a, b, by omega, ha ▸ hrsp tmp₁, hb_r ▸ hrsp tmp₂, ?_⟩
          rw [hself]; simpa [ha0, hb0] using s2.trans s4
        · have s4 : H.DetRunsTo n S 1 (off + 4, r) (off + 5, r) :=
            RuzzoATM.DetRunsTo.single hrsp (by
              rw [H.stepNext_branchZero (hb 4 (by simp [cmpEqBlock])), hb_r, beq_false_of_ne hb0]; simp)
          by_cases hmod : a % 2 = b % 2
          · have s56 : H.DetRunsTo n S 2 (off + 5, r) (off + 8, r) := by
              by_cases hodd : a % 2 = 1
              · have hodd_b : b % 2 = 1 := by omega
                have s5 : H.DetRunsTo n S 1 (off + 5, r) (off + 7, r) :=
                  RuzzoATM.DetRunsTo.single hrsp (by rw [H.stepNext_branchOdd p5, ha, hodd]; simp)
                have s7 : H.DetRunsTo n S 1 (off + 7, r) (off + 8, r) :=
                  RuzzoATM.DetRunsTo.single hrsp
                    (by rw [H.stepNext_branchOdd (hb 7 (by simp [cmpEqBlock])), hb_r, hodd_b]; simp)
                exact s5.trans s7
              · have hev_a : a % 2 = 0 := by omega
                have hev_b : b % 2 = 0 := by omega
                have s5 : H.DetRunsTo n S 1 (off + 5, r) (off + 6, r) :=
                  RuzzoATM.DetRunsTo.single hrsp (by rw [H.stepNext_branchOdd p5, ha, hev_a]; simp)
                have s6 : H.DetRunsTo n S 1 (off + 6, r) (off + 8, r) :=
                  RuzzoATM.DetRunsTo.single hrsp
                    (by rw [H.stepNext_branchOdd (hb 6 (by simp [cmpEqBlock])), hb_r, hev_b]; simp)
                exact s5.trans s6
            have s8 : H.DetRunsTo n S 1 (off + 8, r) (off + 9, updateReg r tmp₁ (a / 2)) :=
              RuzzoATM.DetRunsTo.single hrsp (by rw [H.stepNext_shr (hb 8 (by simp [cmpEqBlock])), ha])
            have hrsp9 : Cfg.InSpace S (off + 9, updateReg r tmp₁ (a / 2)) :=
              inSpace_update hrsp (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (ha ▸ hrsp tmp₁))
            have s9 : H.DetRunsTo n S 1 (off + 9, updateReg r tmp₁ (a / 2))
                (off + 2, updateReg (updateReg r tmp₁ (a / 2)) tmp₂ (b / 2)) :=
              RuzzoATM.DetRunsTo.single hrsp9
                (by rw [H.stepNext_shr (hb 9 (by simp [cmpEqBlock])), updateReg_ne _ ht12.symm, hb_r])
            have hrsp2' : Cfg.InSpace S (off + 2, updateReg (updateReg r tmp₁ (a / 2)) tmp₂ (b / 2)) :=
              inSpace_update hrsp9 (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (hb_r ▸ hrsp tmp₂))
            obtain ⟨t', v₁, v₂, ht', hv₁, hv₂, hrec⟩ := ih (a / 2) (b / 2)
              (updateReg (updateReg r tmp₁ (a / 2)) tmp₂ (b / 2))
              (by omega)
              (by rw [updateReg_ne _ ht12, updateReg_same])
              (by rw [updateReg_same])
              hrsp2'
            have hda := hnz_step a ha0
            have hdb := hnz_step b hb0
            have hmax_le : max (nzBits (a / 2)) (nzBits (b / 2)) + 1 ≤ max (nzBits a) (nzBits b) := by omega
            have heq_ab : (a / 2 = b / 2) ↔ (a = b) := by omega
            refine ⟨6 + t', v₁, v₂, by omega, hv₁, hv₂, ?_⟩
            have htr := ((((s2.trans s4).trans s56).trans s8).trans s9).trans hrec
            rw [updateReg_upd2_ab r ht12 (a / 2) (b / 2) v₁ v₂, if_congr heq_ab rfl rfl] at htr
            have h6eq : 1 + 1 + 2 + 1 + 1 + t' = 6 + t' := by omega
            rwa [h6eq] at htr
          · have hne_ab : a ≠ b := fun h => hmod (by rw [h])
            have s56 : H.DetRunsTo n S 2 (off + 5, r) (qNe, r) := by
              by_cases hodd : a % 2 = 1
              · have hev_b : b % 2 = 0 := by omega
                have s5 : H.DetRunsTo n S 1 (off + 5, r) (off + 7, r) :=
                  RuzzoATM.DetRunsTo.single hrsp (by rw [H.stepNext_branchOdd p5, ha, hodd]; simp)
                have s7 : H.DetRunsTo n S 1 (off + 7, r) (qNe, r) :=
                  RuzzoATM.DetRunsTo.single hrsp
                    (by rw [H.stepNext_branchOdd (hb 7 (by simp [cmpEqBlock])), hb_r, hev_b]; simp)
                exact s5.trans s7
              · have hev_a : a % 2 = 0 := by omega
                have hodd_b : b % 2 = 1 := by omega
                have s5 : H.DetRunsTo n S 1 (off + 5, r) (off + 6, r) :=
                  RuzzoATM.DetRunsTo.single hrsp (by rw [H.stepNext_branchOdd p5, ha, hev_a]; simp)
                have s6 : H.DetRunsTo n S 1 (off + 6, r) (qNe, r) :=
                  RuzzoATM.DetRunsTo.single hrsp
                    (by rw [H.stepNext_branchOdd (hb 6 (by simp [cmpEqBlock])), hb_r, hodd_b]; simp)
                exact s5.trans s6
            have hnz_pos : 1 ≤ nzBits a := by dsimp [nzBits]; simp [ha0]; exact bitWidth_pos a
            refine ⟨4, a, b, by omega, ha ▸ hrsp tmp₁, hb_r ▸ hrsp tmp₂, ?_⟩
            have htr := (s2.trans s4).trans s56
            have h4eq : 1 + 1 + 2 = 4 := rfl
            rw [h4eq] at htr
            simpa [hne_ab, hself] using htr
  have p0 : H.prog[off + 0]? = some (.copy tmp₁ r₁ (off + 1)) := hb 0 (by simp [cmpEqBlock])
  have p1 : H.prog[off + 1]? = some (.copy tmp₂ r₂ (off + 2)) := hb 1 (by simp [cmpEqBlock])
  have s0 : H.DetRunsTo n S 1 (off, regs) (off + 1, updateReg regs tmp₁ (regs r₁)) :=
    RuzzoATM.DetRunsTo.single hsp (by simpa [Nat.add_zero] using H.stepNext_copy (n := n) (regs := regs) p0)
  have hrsp1 : Cfg.InSpace S (off + 1, updateReg regs tmp₁ (regs r₁)) := inSpace_update hsp (hsp r₁)
  have s1 : H.DetRunsTo n S 1 (off + 1, updateReg regs tmp₁ (regs r₁))
      (off + 2, updateReg (updateReg regs tmp₁ (regs r₁)) tmp₂ (regs r₂)) :=
    RuzzoATM.DetRunsTo.single hrsp1 (by rw [H.stepNext_copy p1, updateReg_ne _ h2t1])
  have hrsp2 : Cfg.InSpace S (off + 2, updateReg (updateReg regs tmp₁ (regs r₁)) tmp₂ (regs r₂)) :=
    inSpace_update hrsp1 (hsp r₂)
  obtain ⟨t', v₁, v₂, ht', hv₁, hv₂, hrec⟩ := hloop (regs r₁ + regs r₂) (regs r₁) (regs r₂)
    (updateReg (updateReg regs tmp₁ (regs r₁)) tmp₂ (regs r₂))
    (le_refl _)
    (by rw [updateReg_ne _ ht12, updateReg_same])
    (by rw [updateReg_same])
    hrsp2
  have hnz1 := hnz_le (regs r₁)
  have hnz2 := hnz_le (regs r₂)
  refine ⟨2 + t', v₁, v₂, by omega, hv₁, hv₂, ?_⟩
  have htr := (s0.trans s1).trans hrec
  rw [updateReg_upd2_ab regs ht12 (regs r₁) (regs r₂) v₁ v₂] at htr
  have h2eq : 1 + 1 + t' = 2 + t' := by omega
  rwa [h2eq] at htr

/-- Helper function computing the result of peeling `k` LSB bits from `src` and shifting them into `dst`. -/
def peelRevVal : Nat → Nat → Nat → Nat
  | 0, _, dst => dst
  | k + 1, src, dst => peelRevVal k (src / 2) (2 * dst + src % 2)

/-- `peelRevVal` is bounded by `2 ^ k * dst + 2 ^ k`. -/
theorem peelRevVal_lt (k src dst : Nat) : peelRevVal k src dst < 2 ^ k * (dst + 1) := by
  induction k generalizing src dst with
  | zero => simp [peelRevVal]
  | succ k ih =>
    simp only [peelRevVal, Nat.pow_succ]
    have h1 := ih (src / 2) (2 * dst + src % 2)
    have hmod : src % 2 ≤ 1 := Nat.le_of_lt_succ (Nat.mod_lt _ (by omega))
    have hmul : 2 ^ k * (2 * dst + src % 2 + 1) ≤ 2 ^ k * (2 * (dst + 1)) :=
      Nat.mul_le_mul_left _ (by omega)
    have hrw : 2 ^ k * (2 * (dst + 1)) = 2 ^ k * 2 * (dst + 1) := (Nat.mul_assoc _ _ _).symm
    omega

/-- Peeling `p.length` bits of `encodePath p.reverse` into `0` recovers `encodePath p` exactly. -/
theorem peelRevVal_encodePath_reverse (p : ConnPath) :
    peelRevVal p.length (encodePath p.reverse) 0 = encodePath p := by
  have henc_app : ∀ (p₁ p₂ : ConnPath),
      encodePath (p₁ ++ p₂) = encodePath p₁ + 2 ^ p₁.length * encodePath p₂ := by
    intro p₁ p₂
    induction p₁ with
    | nil => simp [encodePath]
    | cons a as iha =>
      cases a <;>
        (simp only [encodePath, List.cons_append, List.length_cons, Nat.pow_succ, iha]
         rw [Nat.mul_add, Nat.mul_left_comm 2 (2 ^ as.length), ← Nat.mul_assoc (2 ^ as.length) 2]
         try omega)
  suffices ∀ (r : ConnPath) (acc : Nat),
      peelRevVal r.length (encodePath r) acc = 2 ^ r.length * acc + encodePath r.reverse by
    have h := this p.reverse 0
    simpa [List.length_reverse, List.reverse_reverse] using h
  intro r
  induction r with
  | nil => intro acc; simp [peelRevVal, encodePath]
  | cons d ds ih =>
    intro acc
    cases d with
    | left =>
      have hdiv : (2 * encodePath ds) / 2 = encodePath ds := by omega
      have hmod : (2 * encodePath ds) % 2 = 0 := by omega
      simp only [List.length_cons, List.reverse_cons, encodePath, peelRevVal, hdiv, hmod, Nat.add_zero]
      rw [ih (2 * acc), henc_app ds.reverse [.left]]
      simp only [encodePath, Nat.pow_succ, List.length_reverse, Nat.mul_zero, Nat.add_zero]
      rw [Nat.mul_left_comm (2 ^ ds.length) 2 acc, Nat.mul_comm (2 ^ ds.length) 2, Nat.mul_assoc]
    | right =>
      have hdiv : (2 * encodePath ds + 1) / 2 = encodePath ds := by omega
      have hmod : (2 * encodePath ds + 1) % 2 = 1 := by omega
      simp only [List.length_cons, List.reverse_cons, encodePath, peelRevVal, hdiv, hmod]
      rw [ih (2 * acc + 1), henc_app ds.reverse [.right]]
      simp only [encodePath, Nat.pow_succ, List.length_reverse, Nat.mul_zero]
      rw [Nat.mul_add (2 ^ ds.length) (2 * acc) 1, Nat.mul_one,
        ← Nat.mul_assoc (2 ^ ds.length) 2 acc]
      omega

/-- Exact specification of `peelRevBitsBlock`: peels `k = regs cnt` LSB bits of `src` into `dst`
in exactly `5 * k + 2` deterministic steps, leaving `tmp = 0`. -/
theorem peelRevBitsBlock_spec {H : RuzzoATM} {off qDone n S : Nat}
    {src dst cnt tmp : Fin H.numRegs}
    (hsd : src ≠ dst) (hst : src ≠ tmp) (hdt : dst ≠ tmp)
    (hct : cnt ≠ tmp) (hcs : cnt ≠ src) (hcd : cnt ≠ dst)
    (hb : HasBlock H off (peelRevBitsBlock src dst cnt tmp off qDone))
    (regs : Fin H.numRegs → Nat) (hsp : Cfg.InSpace S (off, regs))
    (hfit : 2 ^ regs cnt * (regs dst + 1) ≤ 2 ^ S) :
    H.DetRunsTo n S (5 * regs cnt + 2) (off, regs)
      (qDone, updateReg (updateReg (updateReg regs tmp 0) src (regs src / 2 ^ regs cnt))
        dst (peelRevVal (regs cnt) (regs src) (regs dst))) := by
  let _ := hct; let _ := hcs; let _ := hcd
  have hloop : ∀ (k : Nat) (r : Fin H.numRegs → Nat),
      r tmp = k → Cfg.InSpace S (off + 1, r) → 2 ^ k * (r dst + 1) ≤ 2 ^ S →
      H.DetRunsTo n S (5 * k + 1) (off + 1, r)
        (qDone, updateReg (updateReg (updateReg r tmp 0) src (r src / 2 ^ k))
          dst (peelRevVal k (r src) (r dst))) := by
    intro k
    induction k with
    | zero =>
      intro r htmp hrsp _
      have p1 : H.prog[off + 1]? = some (.branchZero tmp qDone (off + 2)) :=
        hb 1 (by simp [peelRevBitsBlock])
      have s1 : H.DetRunsTo n S 1 (off + 1, r) (qDone, r) :=
        RuzzoATM.DetRunsTo.single hrsp (by rw [H.stepNext_branchZero p1, htmp]; simp)
      have hfin : updateReg (updateReg (updateReg r tmp 0) src (r src / 2 ^ 0))
          dst (peelRevVal 0 (r src) (r dst)) = r := by
        simp only [Nat.pow_zero, Nat.div_one, peelRevVal]
        have h1 : updateReg r tmp 0 = r := by rw [← htmp, updateReg_self]
        rw [h1, updateReg_self, updateReg_self]
      rw [hfin]; exact s1
    | succ k ih =>
      intro r htmp hrsp hkfit
      have p1 : H.prog[off + 1]? = some (.branchZero tmp qDone (off + 2)) :=
        hb 1 (by simp [peelRevBitsBlock])
      have p2 : H.prog[off + 2]? = some (.dec tmp (off + 3)) :=
        hb 2 (by simp [peelRevBitsBlock])
      have p3 : H.prog[off + 3]? = some (.branchOdd src (off + 4) (off + 5)) :=
        hb 3 (by simp [peelRevBitsBlock])
      have p4 : H.prog[off + 4]? = some (.shlBit dst false (off + 6)) :=
        hb 4 (by simp [peelRevBitsBlock])
      have p5 : H.prog[off + 5]? = some (.shlBit dst true (off + 6)) :=
        hb 5 (by simp [peelRevBitsBlock])
      have p6 : H.prog[off + 6]? = some (.shr src (off + 1)) :=
        hb 6 (by simp [peelRevBitsBlock])
      have s1 : H.DetRunsTo n S 1 (off + 1, r) (off + 2, r) :=
        RuzzoATM.DetRunsTo.single hrsp (by rw [H.stepNext_branchZero p1, htmp]; simp)
      have s2 : H.DetRunsTo n S 1 (off + 2, r) (off + 3, updateReg r tmp k) :=
        RuzzoATM.DetRunsTo.single hrsp (by rw [H.stepNext_dec p2, htmp, Nat.add_sub_cancel])
      have hrsp3 : Cfg.InSpace S (off + 3, updateReg r tmp k) := by
        have hlt : k + 1 < 2 ^ S := by simpa [htmp] using hrsp tmp
        exact inSpace_update hrsp (by omega)
      have hd_lt : 2 * r dst + r src % 2 < 2 ^ S := by
        have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
        have h2 : 2 * (r dst + 1) ≤ 2 ^ (k + 1) * (r dst + 1) := by
          rw [Nat.pow_succ, Nat.mul_comm (2 ^ k) 2, Nat.mul_assoc]
          exact Nat.mul_le_mul_left 2 (Nat.le_mul_of_pos_left _ h1)
        have h3 : r src % 2 ≤ 1 := Nat.le_of_lt_succ (Nat.mod_lt _ (by omega))
        calc 2 * r dst + r src % 2 < 2 * (r dst + 1) := by omega
          _ ≤ 2 ^ (k + 1) * (r dst + 1) := h2
          _ ≤ 2 ^ S := hkfit
      have s34 : H.DetRunsTo n S 2 (off + 3, updateReg r tmp k)
          (off + 6, updateReg (updateReg r tmp k) dst (2 * r dst + r src % 2)) := by
        by_cases hodd : r src % 2 = 1
        · have s3 : H.DetRunsTo n S 1 (off + 3, updateReg r tmp k) (off + 5, updateReg r tmp k) :=
            RuzzoATM.DetRunsTo.single hrsp3 (by
              rw [H.stepNext_branchOdd p3, updateReg_ne _ hst, hodd]; simp)
          have s5 : H.DetRunsTo n S 1 (off + 5, updateReg r tmp k)
              (off + 6, updateReg (updateReg r tmp k) dst (2 * r dst + 1)) :=
            RuzzoATM.DetRunsTo.single hrsp3 (by rw [H.stepNext_shlBit p5, updateReg_ne _ hdt]; simp)
          simpa [hodd] using s3.trans s5
        · have hev : r src % 2 = 0 := by omega
          have s3 : H.DetRunsTo n S 1 (off + 3, updateReg r tmp k) (off + 4, updateReg r tmp k) :=
            RuzzoATM.DetRunsTo.single hrsp3 (by
              rw [H.stepNext_branchOdd p3, updateReg_ne _ hst, hev]; simp)
          have s4 : H.DetRunsTo n S 1 (off + 4, updateReg r tmp k)
              (off + 6, updateReg (updateReg r tmp k) dst (2 * r dst + 0)) :=
            RuzzoATM.DetRunsTo.single hrsp3 (by rw [H.stepNext_shlBit p4, updateReg_ne _ hdt]; simp)
          simpa [hev] using s3.trans s4
      let r6 := updateReg (updateReg r tmp k) dst (2 * r dst + r src % 2)
      have hrsp6 : Cfg.InSpace S (off + 6, r6) := inSpace_update hrsp3 hd_lt
      have s6 : H.DetRunsTo n S 1 (off + 6, r6) (off + 1, updateReg r6 src (r src / 2)) :=
        RuzzoATM.DetRunsTo.single hrsp6 (by
          rw [H.stepNext_shr p6]
          have : r6 src = r src := by
            dsimp [r6]; rw [updateReg_ne _ hsd, updateReg_ne _ hst]
          rw [this])
      let r1' := updateReg r6 src (r src / 2)
      have hrsp1' : Cfg.InSpace S (off + 1, r1') :=
        inSpace_update hrsp6 (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (hrsp src))
      have hfit' : 2 ^ k * (r1' dst + 1) ≤ 2 ^ S := by
        have hrd : r1' dst = 2 * r dst + r src % 2 := by
          dsimp [r1', r6]; rw [updateReg_ne _ hsd.symm, updateReg_same]
        rw [hrd]
        have hmod : r src % 2 ≤ 1 := Nat.le_of_lt_succ (Nat.mod_lt _ (by omega))
        have hmul : 2 ^ k * (2 * r dst + r src % 2 + 1) ≤ 2 ^ k * (2 * (r dst + 1)) :=
          Nat.mul_le_mul_left _ (by omega)
        have hpow : 2 ^ (k + 1) * (r dst + 1) = 2 ^ k * (2 * (r dst + 1)) := by
          rw [Nat.pow_succ, Nat.mul_assoc]
        omega
      have hrec := ih r1'
        (by dsimp [r1', r6]; rw [updateReg_ne _ hst.symm, updateReg_ne _ hdt.symm, updateReg_same])
        hrsp1' hfit'
      have htr := (((s1.trans s2).trans s34).trans s6).trans hrec
      have hsteps : 1 + 1 + 2 + 1 + (5 * k + 1) = 5 * (k + 1) + 1 := by omega
      rw [hsteps] at htr
      have hr1_src : r1' src = r src / 2 := by dsimp [r1']; rw [updateReg_same]
      have hr1_dst : r1' dst = 2 * r dst + r src % 2 := by
        dsimp [r1', r6]; rw [updateReg_ne _ hsd.symm, updateReg_same]
      have hdiv_pow : r src / 2 / 2 ^ k = r src / 2 ^ (k + 1) := by
        rw [Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm]
      have hfin : updateReg (updateReg (updateReg r1' tmp 0) src (r1' src / 2 ^ k))
            dst (peelRevVal k (r1' src) (r1' dst)) =
          updateReg (updateReg (updateReg r tmp 0) src (r src / 2 ^ (k + 1)))
            dst (peelRevVal (k + 1) (r src) (r dst)) := by
        rw [hr1_src, hr1_dst, hdiv_pow]
        exact updateReg_upd3_acb r hst.symm hdt.symm hsd k (2 * r dst + r src % 2) (r src / 2)
          0 (r src / 2 ^ (k + 1)) (peelRevVal k (r src / 2) (2 * r dst + r src % 2))
      rwa [hfin] at htr
  have p0 : H.prog[off + 0]? = some (.copy tmp cnt (off + 1)) := hb 0 (by simp [peelRevBitsBlock])
  have s0 : H.DetRunsTo n S 1 (off, regs) (off + 1, updateReg regs tmp (regs cnt)) :=
    RuzzoATM.DetRunsTo.single hsp (by simpa [Nat.add_zero] using H.stepNext_copy (n := n) (regs := regs) p0)
  have hrsp1 : Cfg.InSpace S (off + 1, updateReg regs tmp (regs cnt)) := inSpace_update hsp (hsp cnt)
  have hfit1 : 2 ^ regs cnt * (updateReg regs tmp (regs cnt) dst + 1) ≤ 2 ^ S := by
    rw [updateReg_ne _ hdt]; exact hfit
  have hrec := hloop (regs cnt) (updateReg regs tmp (regs cnt)) (by rw [updateReg_same]) hrsp1 hfit1
  have htr := s0.trans hrec
  have hsteps : 1 + (5 * regs cnt + 1) = 5 * regs cnt + 2 := by omega
  rw [hsteps] at htr
  have hfin : updateReg (updateReg (updateReg (updateReg regs tmp (regs cnt)) tmp 0)
        src (updateReg regs tmp (regs cnt) src / 2 ^ regs cnt))
        dst (peelRevVal (regs cnt) (updateReg regs tmp (regs cnt) src)
          (updateReg regs tmp (regs cnt) dst)) =
      updateReg (updateReg (updateReg regs tmp 0) src (regs src / 2 ^ regs cnt))
        dst (peelRevVal (regs cnt) (regs src) (regs dst)) := by
    rw [updateReg_overwrite, updateReg_ne _ hst, updateReg_ne _ hdt]
  rwa [hfin] at htr

/-- Exact specification of `guessBitsBlock`: existentially guesses every `v < 2 ^ (regs cnt)` into `dst`
in `4 * regs cnt + 3` alternating steps, leaving `tmp = 0`. -/
theorem guessBitsBlock_spec {H : RuzzoATM} {off qDone S : Nat}
    {dst cnt tmp : Fin H.numRegs} (hdt : dst ≠ tmp) (hct : cnt ≠ tmp) (hcd : cnt ≠ dst)
    (hb : HasBlock H off (guessBitsBlock dst cnt tmp off qDone))
    (x : Word) (regs : Fin H.numRegs → Nat)
    (hsp : Cfg.InSpace S (off, regs)) (hkS : regs cnt ≤ S) (t : Nat) :
    (H.HaltsIn x (4 * regs cnt + 3 + t) (off, regs) ↔
      ∀ v < 2 ^ regs cnt, H.HaltsIn x t (qDone, updateReg (updateReg regs dst v) tmp 0)) ∧
    (H.SpaceBoundedRun x S (4 * regs cnt + 3 + t) (off, regs) ↔
      ∀ v < 2 ^ regs cnt, H.SpaceBoundedRun x S t (qDone, updateReg (updateReg regs dst v) tmp 0)) ∧
    (H.eval x (4 * regs cnt + 3 + t) (off, regs) = true ↔
      ∃ v < 2 ^ regs cnt, H.eval x t (qDone, updateReg (updateReg regs dst v) tmp 0) = true) := by
  let _ := hct
  have hloop : ∀ (k acc : Nat) (r : Fin H.numRegs → Nat),
      r tmp = k → r dst = acc → Cfg.InSpace S (off + 2, r) →
      2 ^ k * (acc + 1) ≤ 2 ^ S →
      (H.HaltsIn x (4 * k + 1 + t) (off + 2, r) ↔
        ∀ w < 2 ^ k, H.HaltsIn x t (qDone, updateReg (updateReg r dst (2 ^ k * acc + w)) tmp 0)) ∧
      (H.SpaceBoundedRun x S (4 * k + 1 + t) (off + 2, r) ↔
        ∀ w < 2 ^ k, H.SpaceBoundedRun x S t (qDone, updateReg (updateReg r dst (2 ^ k * acc + w)) tmp 0)) ∧
      (H.eval x (4 * k + 1 + t) (off + 2, r) = true ↔
        ∃ w < 2 ^ k, H.eval x t (qDone, updateReg (updateReg r dst (2 ^ k * acc + w)) tmp 0) = true) := by
    intro k
    induction k with
    | zero =>
      intro acc r htmp hdst hrsp _
      have p2 : H.prog[off + 2]? = some (.branchZero tmp qDone (off + 3)) := hb 2 (by simp [guessBitsBlock])
      have s2 : H.DetRunsTo x.length S 1 (off + 2, r) (qDone, r) :=
        RuzzoATM.DetRunsTo.single hrsp (by rw [H.stepNext_branchZero p2, htmp]; simp)
      have hl := s2.lift (x := x) (t₂ := t)
      have hself : updateReg (updateReg r dst acc) tmp 0 = r := by
        rw [← hdst, updateReg_self, ← htmp, updateReg_self]
      have h1t : 4 * 0 + 1 + t = 1 + t := by omega
      rw [h1t, hl.1, hl.2.1, hl.2.2]
      refine ⟨?_, ?_, ?_⟩
      · constructor
        · intro h w hw; have hw0 : w = 0 := by omega
          subst hw0; simpa [hself] using h
        · intro h; simpa [hself] using h 0 (by omega)
      · constructor
        · intro h w hw; have hw0 : w = 0 := by omega
          subst hw0; simpa [hself] using h
        · intro h; simpa [hself] using h 0 (by omega)
      · constructor
        · intro h; exact ⟨0, by omega, by simpa [hself] using h⟩
        · rintro ⟨w, hw, h⟩; have hw0 : w = 0 := by omega
          subst hw0; simpa [hself] using h
    | succ k ih =>
      intro acc r htmp hdst hrsp hkfit
      have p2 : H.prog[off + 2]? = some (.branchZero tmp qDone (off + 3)) := hb 2 (by simp [guessBitsBlock])
      have p3 : H.prog[off + 3]? = some (.dec tmp (off + 4)) := hb 3 (by simp [guessBitsBlock])
      have p4 : H.prog[off + 4]? = some (.branchExist (off + 5) (off + 6)) := hb 4 (by simp [guessBitsBlock])
      have p5 : H.prog[off + 5]? = some (.shlBit dst false (off + 2)) := hb 5 (by simp [guessBitsBlock])
      have p6 : H.prog[off + 6]? = some (.shlBit dst true (off + 2)) := hb 6 (by simp [guessBitsBlock])
      have s2 : H.DetRunsTo x.length S 1 (off + 2, r) (off + 3, r) :=
        RuzzoATM.DetRunsTo.single hrsp (by rw [H.stepNext_branchZero p2, htmp]; simp)
      have s3 : H.DetRunsTo x.length S 1 (off + 3, r) (off + 4, updateReg r tmp k) :=
        RuzzoATM.DetRunsTo.single hrsp (by rw [H.stepNext_dec p3, htmp, Nat.add_sub_cancel])
      have hrsp4 : Cfg.InSpace S (off + 4, updateReg r tmp k) := by
        have hlt : k + 1 < 2 ^ S := by simpa [htmp] using hrsp tmp
        exact inSpace_update hrsp (by omega)
      have h23 := (s2.trans s3).lift (x := x) (t₂ := 4 * k + 3 + t)
      have hstep4 : H.stepNext x.length (off + 4, updateReg r tmp k) =
          .exist (off + 5, updateReg r tmp k) (off + 6, updateReg r tmp k) :=
        H.stepNext_branchExist p4
      have hfit0 : 2 ^ k * (2 * acc + 1) ≤ 2 ^ S := by
        rw [Nat.pow_succ] at hkfit
        have h1 : 2 ^ k * (2 * acc + 1) ≤ 2 ^ k * 2 * (acc + 1) := by
          rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ (by omega)
        exact le_trans h1 hkfit
      have hfit1 : 2 ^ k * (2 * acc + 1 + 1) ≤ 2 ^ S := by
        rw [Nat.pow_succ] at hkfit
        have h1 : 2 ^ k * (2 * acc + 1 + 1) = 2 ^ k * 2 * (acc + 1) := by
          rw [Nat.mul_assoc]; exact congrArg (2 ^ k * ·) (by omega)
        exact le_trans (le_of_eq h1) hkfit
      have h2a0_lt : 2 * acc < 2 ^ S := by
        have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
        have h2 : 2 * acc + 1 ≤ 2 ^ k * (2 * acc + 1) := Nat.le_mul_of_pos_left _ h1
        omega
      have h2a1_lt : 2 * acc + 1 < 2 ^ S := by
        have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
        have h2 : 2 * acc + 1 + 1 ≤ 2 ^ k * (2 * acc + 1 + 1) := Nat.le_mul_of_pos_left _ h1
        omega
      have s5 : H.DetRunsTo x.length S 1 (off + 5, updateReg r tmp k)
          (off + 2, updateReg (updateReg r tmp k) dst (2 * acc)) :=
        RuzzoATM.DetRunsTo.single hrsp4 (by rw [H.stepNext_shlBit p5, updateReg_ne _ hdt, hdst]; simp)
      have s6 : H.DetRunsTo x.length S 1 (off + 6, updateReg r tmp k)
          (off + 2, updateReg (updateReg r tmp k) dst (2 * acc + 1)) :=
        RuzzoATM.DetRunsTo.single hrsp4 (by rw [H.stepNext_shlBit p6, updateReg_ne _ hdt, hdst]; simp)
      have hrsp5' : Cfg.InSpace S (off + 2, updateReg (updateReg r tmp k) dst (2 * acc)) :=
        inSpace_update hrsp4 h2a0_lt
      have hrsp6' : Cfg.InSpace S (off + 2, updateReg (updateReg r tmp k) dst (2 * acc + 1)) :=
        inSpace_update hrsp4 h2a1_lt
      have ih0 := ih (2 * acc) (updateReg (updateReg r tmp k) dst (2 * acc))
        (by rw [updateReg_ne _ hdt.symm, updateReg_same]) (by rw [updateReg_same]) hrsp5' hfit0
      have ih1 := ih (2 * acc + 1) (updateReg (updateReg r tmp k) dst (2 * acc + 1))
        (by rw [updateReg_ne _ hdt.symm, updateReg_same]) (by rw [updateReg_same]) hrsp6' hfit1
      have hupd_eq : ∀ b v,
          updateReg (updateReg (updateReg (updateReg r tmp k) dst b) dst v) tmp 0 =
            updateReg (updateReg r dst v) tmp 0 := by
        intro b v
        rw [updateReg_overwrite, updateReg_comm _ hdt.symm, updateReg_overwrite, updateReg_comm _ hdt]
      have hsteps_eq : 4 * (k + 1) + 1 + t = 1 + 1 + (4 * k + 3 + t) := by omega
      have hstep_ex : 4 * k + 3 + t = (1 + (4 * k + 1 + t)) + 1 := by omega
      have h5l := s5.lift (x := x) (t₂ := 4 * k + 1 + t)
      have h6l := s6.lift (x := x) (t₂ := 4 * k + 1 + t)
      have hmul_even : 2 ^ (k + 1) * acc = 2 ^ k * (2 * acc) := by
        rw [Nat.pow_succ, Nat.mul_assoc]
      have hmul_odd : 2 ^ k * (2 * acc + 1) = 2 ^ (k + 1) * acc + 2 ^ k := by
        rw [Nat.mul_add, Nat.mul_one, ← hmul_even]
      have hsplit_all : ∀ P : Nat → Prop,
          (∀ w < 2 ^ k, P (2 ^ k * (2 * acc) + w)) ∧ (∀ w < 2 ^ k, P (2 ^ k * (2 * acc + 1) + w)) ↔
          (∀ w < 2 ^ (k + 1), P (2 ^ (k + 1) * acc + w)) := by
        intro P
        constructor
        · rintro ⟨h0, h1⟩ w hw
          by_cases hlt : w < 2 ^ k
          · rw [hmul_even]; exact h0 w hlt
          · have hlt' : w - 2 ^ k < 2 ^ k := by rw [Nat.pow_succ] at hw; omega
            have heq : 2 ^ (k + 1) * acc + w = 2 ^ k * (2 * acc + 1) + (w - 2 ^ k) := by
              rw [hmul_odd]; omega
            rw [heq]; exact h1 (w - 2 ^ k) hlt'
        · intro hall
          refine ⟨fun w hw => ?_, fun w hw => ?_⟩
          · rw [← hmul_even]; exact hall w (by rw [Nat.pow_succ]; omega)
          · have heq : 2 ^ k * (2 * acc + 1) + w = 2 ^ (k + 1) * acc + (2 ^ k + w) := by
              rw [hmul_odd]; omega
            rw [heq]; exact hall (2 ^ k + w) (by rw [Nat.pow_succ]; omega)
      have hsplit_ex : ∀ P : Nat → Prop,
          ((∃ w < 2 ^ k, P (2 ^ k * (2 * acc) + w)) ∨ (∃ w < 2 ^ k, P (2 ^ k * (2 * acc + 1) + w))) ↔
          (∃ w < 2 ^ (k + 1), P (2 ^ (k + 1) * acc + w)) := by
        intro P
        constructor
        · rintro (⟨w, hw, hp⟩ | ⟨w, hw, hp⟩)
          · refine ⟨w, by rw [Nat.pow_succ]; omega, ?_⟩
            rwa [hmul_even]
          · refine ⟨2 ^ k + w, by rw [Nat.pow_succ]; omega, ?_⟩
            have heq : 2 ^ (k + 1) * acc + (2 ^ k + w) = 2 ^ k * (2 * acc + 1) + w := by
              rw [hmul_odd]; omega
            rwa [heq]
        · rintro ⟨w, hw, hp⟩
          by_cases hlt : w < 2 ^ k
          · left; refine ⟨w, hlt, ?_⟩
            rwa [← hmul_even]
          · right; refine ⟨w - 2 ^ k, by rw [Nat.pow_succ] at hw; omega, ?_⟩
            have heq : 2 ^ k * (2 * acc + 1) + (w - 2 ^ k) = 2 ^ (k + 1) * acc + w := by
              rw [hmul_odd]; omega
            rwa [heq]
      rw [hsteps_eq, h23.1, h23.2.1, h23.2.2, hstep_ex]
      refine ⟨?_, ?_, ?_⟩
      · rw [(H.step_exist hstep4).1, h5l.1, h6l.1, ih0.1, ih1.1]
        simp only [hupd_eq]
        exact hsplit_all (fun v => H.HaltsIn x t (qDone, updateReg (updateReg r dst v) tmp 0))
      · simp only [RuzzoATM.SpaceBoundedRun, hstep4, h5l.2.1, h6l.2.1, ih0.2.1, ih1.2.1, hupd_eq]
        rw [and_iff_right hrsp4]
        exact hsplit_all (fun v => H.SpaceBoundedRun x S t (qDone, updateReg (updateReg r dst v) tmp 0))
      · rw [(H.step_exist hstep4).2, Bool.or_eq_true, h5l.2.2, h6l.2.2, ih0.2.2, ih1.2.2]
        simp only [hupd_eq]
        exact hsplit_ex (fun v => H.eval x t (qDone, updateReg (updateReg r dst v) tmp 0) = true)
  have p0 : H.prog[off + 0]? = some (.setConst dst 0 (off + 1)) := hb 0 (by simp [guessBitsBlock])
  have p1 : H.prog[off + 1]? = some (.copy tmp cnt (off + 2)) := hb 1 (by simp [guessBitsBlock])
  have s0 : H.DetRunsTo x.length S 1 (off, regs) (off + 1, updateReg regs dst 0) :=
    RuzzoATM.DetRunsTo.single hsp (by simpa [Nat.add_zero] using H.stepNext_setConst (n := x.length) (regs := regs) p0)
  have hrsp1 : Cfg.InSpace S (off + 1, updateReg regs dst 0) := inSpace_update hsp (Nat.two_pow_pos S)
  have s1 : H.DetRunsTo x.length S 1 (off + 1, updateReg regs dst 0)
      (off + 2, updateReg (updateReg regs dst 0) tmp (regs cnt)) :=
    RuzzoATM.DetRunsTo.single hrsp1 (by rw [H.stepNext_copy p1, updateReg_ne _ hcd])
  have hrsp2 : Cfg.InSpace S (off + 2, updateReg (updateReg regs dst 0) tmp (regs cnt)) :=
    inSpace_update hrsp1 (hsp cnt)
  have h01 := (s0.trans s1).lift (x := x) (t₂ := 4 * regs cnt + 1 + t)
  have hsteps : 4 * regs cnt + 3 + t = 1 + 1 + (4 * regs cnt + 1 + t) := by omega
  have hrec := hloop (regs cnt) 0 (updateReg (updateReg regs dst 0) tmp (regs cnt))
    (by rw [updateReg_same]) (by rw [updateReg_ne _ hdt, updateReg_same]) hrsp2
    (by simpa using Nat.pow_le_pow_right (by omega : 1 ≤ 2) hkS)
  have hupd_eq : ∀ v,
      updateReg (updateReg (updateReg (updateReg regs dst 0) tmp (regs cnt)) dst (2 ^ regs cnt * 0 + v)) tmp 0 =
        updateReg (updateReg regs dst v) tmp 0 := fun v => by
    simp only [Nat.mul_zero, Nat.zero_add]
    exact updateReg_upd2_ab regs hdt 0 (regs cnt) v 0
  rw [hsteps, h01.1, h01.2.1, h01.2.2, hrec.1, hrec.2.1, hrec.2.2]
  simp only [hupd_eq, and_self]

/-- Exact specification of `cmpLtBlock`: branches to `qLt` iff `regs r₁ < regs r₂`, else `qGe`,
in `≤ 8 * max (bitWidth (regs r₁)) (bitWidth (regs r₂)) + 6` deterministic steps. -/
theorem cmpLtBlock_spec {H : RuzzoATM} {off qLt qGe n S : Nat}
    {r₁ r₂ tmp₁ tmp₂ flag : Fin H.numRegs}
    (ht12 : tmp₁ ≠ tmp₂) (ht1f : tmp₁ ≠ flag) (ht2f : tmp₂ ≠ flag)
    (h1t1 : r₁ ≠ tmp₁) (h2t1 : r₂ ≠ tmp₁) (h1t2 : r₁ ≠ tmp₂) (h2t2 : r₂ ≠ tmp₂)
    (h1f : r₁ ≠ flag) (h2f : r₂ ≠ flag)
    (hb : HasBlock H off (cmpLtBlock r₁ r₂ tmp₁ tmp₂ flag off qLt qGe))
    (regs : Fin H.numRegs → Nat) (hsp : Cfg.InSpace S (off, regs)) (hS : 1 ≤ S) :
    ∃ (t v₁ v₂ vf : Nat),
      t ≤ 8 * max (bitWidth (regs r₁)) (bitWidth (regs r₂)) + 6 ∧
      v₁ < 2 ^ S ∧ v₂ < 2 ^ S ∧ vf < 2 ^ S ∧
      H.DetRunsTo n S t (off, regs)
        (if regs r₁ < regs r₂ then qLt else qGe,
          updateReg (updateReg (updateReg regs tmp₁ v₁) tmp₂ v₂) flag vf) := by
  let _ := h1t1; let _ := h1t2; let _ := h2t2; let _ := h1f; let _ := h2f
  let nzBits : Nat → Nat := fun x => if x = 0 then 0 else bitWidth x
  have hnz_le : ∀ x, nzBits x ≤ bitWidth x := fun x => by dsimp [nzBits]; split_ifs <;> omega
  have hnz_step : ∀ x, x ≠ 0 → nzBits (x / 2) + 1 ≤ nzBits x := by
    intro x hx
    dsimp [nzBits]
    by_cases hx1 : x = 1
    · subst hx1; decide
    · have hdiv : x / 2 ≠ 0 := by omega
      simp only [hx, hdiv, ↓reduceIte]
      have := bitWidth_div_two_succ (by omega : 2 ≤ x)
      omega
  have h1_lt : 1 < 2 ^ S := by
    have : 2 ^ 1 ≤ 2 ^ S := Nat.pow_le_pow_right (by omega) hS; omega
  have hbase : ∀ (fl : Bool) (r : Fin H.numRegs → Nat),
      r tmp₁ = 0 → r tmp₂ = 0 → r flag = fl.toNat → Cfg.InSpace S (off + 3, r) →
      ∃ (t v₁ v₂ vf : Nat),
        t ≤ 8 * max (nzBits 0) (nzBits 0) + 3 ∧
        v₁ < 2 ^ S ∧ v₂ < 2 ^ S ∧ vf < 2 ^ S ∧
        H.DetRunsTo n S t (off + 3, r)
          (if (0 < 0 ∨ (0 = 0 ∧ fl = true)) then qLt else qGe,
            updateReg (updateReg (updateReg r tmp₁ v₁) tmp₂ v₂) flag vf) := by
    intro fl r ha hb_r hfl hrsp
    have p3 : H.prog[off + 3]? = some (.branchZero tmp₁ (off + 4) (off + 6)) := hb 3 (by simp [cmpLtBlock])
    have p4 : H.prog[off + 4]? = some (.branchZero tmp₂ (off + 5) (off + 6)) := hb 4 (by simp [cmpLtBlock])
    have p5 : H.prog[off + 5]? = some (.branchZero flag qGe qLt) := hb 5 (by simp [cmpLtBlock])
    have s3 : H.DetRunsTo n S 1 (off + 3, r) (off + 4, r) :=
      RuzzoATM.DetRunsTo.single hrsp (by rw [H.stepNext_branchZero p3, ha]; simp)
    have s4 : H.DetRunsTo n S 1 (off + 4, r) (off + 5, r) :=
      RuzzoATM.DetRunsTo.single hrsp (by rw [H.stepNext_branchZero p4, hb_r]; simp)
    have s5 : H.DetRunsTo n S 1 (off + 5, r) (if fl = true then qLt else qGe, r) :=
      RuzzoATM.DetRunsTo.single hrsp (by rw [H.stepNext_branchZero p5, hfl]; cases fl <;> simp)
    have hself : updateReg (updateReg (updateReg r tmp₁ 0) tmp₂ 0) flag fl.toNat = r := by
      have h1 : updateReg r tmp₁ 0 = r := by rw [← ha, updateReg_self]
      have h2 : updateReg r tmp₂ 0 = r := by rw [← hb_r, updateReg_self]
      rw [h1, h2, ← hfl, updateReg_self]
    refine ⟨3, 0, 0, fl.toNat, by simp [nzBits], Nat.two_pow_pos S, Nat.two_pow_pos S, hfl ▸ hrsp flag, ?_⟩
    simpa [hself] using (s3.trans s4).trans s5
  have hloop : ∀ (m a b : Nat) (fl : Bool) (r : Fin H.numRegs → Nat),
      a + b ≤ m → r tmp₁ = a → r tmp₂ = b → r flag = fl.toNat → Cfg.InSpace S (off + 3, r) →
      ∃ (t v₁ v₂ vf : Nat),
        t ≤ 8 * max (nzBits a) (nzBits b) + 3 ∧
        v₁ < 2 ^ S ∧ v₂ < 2 ^ S ∧ vf < 2 ^ S ∧
        H.DetRunsTo n S t (off + 3, r)
          (if (a < b ∨ (a = b ∧ fl = true)) then qLt else qGe,
            updateReg (updateReg (updateReg r tmp₁ v₁) tmp₂ v₂) flag vf) := by
    intro m
    induction m with
    | zero =>
      intro a b fl r hle ha hb_r hfl hrsp
      have ha0 : a = 0 := by omega
      have hb0 : b = 0 := by omega
      subst ha0; subst hb0
      exact hbase fl r ha hb_r hfl hrsp
    | succ m ih =>
      intro a b fl r hle ha hb_r hfl hrsp
      by_cases hab0 : a = 0 ∧ b = 0
      · rcases hab0 with ⟨rfl, rfl⟩
        exact hbase fl r ha hb_r hfl hrsp
      · have p3 : H.prog[off + 3]? = some (.branchZero tmp₁ (off + 4) (off + 6)) := hb 3 (by simp [cmpLtBlock])
        have p4 : H.prog[off + 4]? = some (.branchZero tmp₂ (off + 5) (off + 6)) := hb 4 (by simp [cmpLtBlock])
        have p6 : H.prog[off + 6]? = some (.branchOdd tmp₁ (off + 7) (off + 8)) := hb 6 (by simp [cmpLtBlock])
        have p7 : H.prog[off + 7]? = some (.branchOdd tmp₂ (off + 11) (off + 9)) := hb 7 (by simp [cmpLtBlock])
        have p8 : H.prog[off + 8]? = some (.branchOdd tmp₂ (off + 10) (off + 11)) := hb 8 (by simp [cmpLtBlock])
        have p9 : H.prog[off + 9]? = some (.setConst flag 1 (off + 11)) := hb 9 (by simp [cmpLtBlock])
        have p10 : H.prog[off + 10]? = some (.setConst flag 0 (off + 11)) := hb 10 (by simp [cmpLtBlock])
        have p11 : H.prog[off + 11]? = some (.shr tmp₁ (off + 12)) := hb 11 (by simp [cmpLtBlock])
        have p12 : H.prog[off + 12]? = some (.shr tmp₂ (off + 3)) := hb 12 (by simp [cmpLtBlock])
        have s36 : ∃ d ≤ 2, H.DetRunsTo n S d (off + 3, r) (off + 6, r) := by
          by_cases ha0 : a = 0
          · have hbne : b ≠ 0 := fun hb0 => hab0 ⟨ha0, hb0⟩
            have s3 : H.DetRunsTo n S 1 (off + 3, r) (off + 4, r) :=
              RuzzoATM.DetRunsTo.single hrsp (by rw [H.stepNext_branchZero p3, ha, ha0]; simp)
            have s4 : H.DetRunsTo n S 1 (off + 4, r) (off + 6, r) :=
              RuzzoATM.DetRunsTo.single hrsp (by
                rw [H.stepNext_branchZero p4, hb_r, beq_false_of_ne hbne]; simp)
            exact ⟨2, le_refl _, s3.trans s4⟩
          · have s3 : H.DetRunsTo n S 1 (off + 3, r) (off + 6, r) :=
              RuzzoATM.DetRunsTo.single hrsp (by
                rw [H.stepNext_branchZero p3, ha, beq_false_of_ne ha0]; simp)
            exact ⟨1, by omega, s3⟩
        rcases s36 with ⟨d₁, hd₁, h36⟩
        let fl' : Bool := if a % 2 = b % 2 then fl else decide (a % 2 < b % 2)
        have h611 : ∃ d₂ ≤ 3, H.DetRunsTo n S d₂ (off + 6, r) (off + 11, updateReg r flag fl'.toNat) := by
          by_cases ha_odd : a % 2 = 1
          · have s6 : H.DetRunsTo n S 1 (off + 6, r) (off + 8, r) :=
              RuzzoATM.DetRunsTo.single hrsp (by rw [H.stepNext_branchOdd p6, ha, ha_odd]; simp)
            by_cases hb_odd : b % 2 = 1
            · have hfl'_eq : fl' = fl := by simp [fl', ha_odd, hb_odd]
              have s8 : H.DetRunsTo n S 1 (off + 8, r) (off + 11, r) :=
                RuzzoATM.DetRunsTo.single hrsp (by rw [H.stepNext_branchOdd p8, hb_r, hb_odd]; simp)
              refine ⟨2, by omega, ?_⟩
              simpa [hfl'_eq, ← hfl, updateReg_self] using s6.trans s8
            · have hb_ev : b % 2 = 0 := by omega
              have hfl'_eq : fl' = false := by simp [fl', ha_odd, hb_ev]
              have s8 : H.DetRunsTo n S 1 (off + 8, r) (off + 10, r) :=
                RuzzoATM.DetRunsTo.single hrsp (by rw [H.stepNext_branchOdd p8, hb_r, hb_ev]; simp)
              have s10 : H.DetRunsTo n S 1 (off + 10, r) (off + 11, updateReg r flag 0) :=
                RuzzoATM.DetRunsTo.single hrsp (H.stepNext_setConst p10)
              refine ⟨3, le_refl _, ?_⟩
              simpa [hfl'_eq] using (s6.trans s8).trans s10
          · have ha_ev : a % 2 = 0 := by omega
            have s6 : H.DetRunsTo n S 1 (off + 6, r) (off + 7, r) :=
              RuzzoATM.DetRunsTo.single hrsp (by rw [H.stepNext_branchOdd p6, ha, ha_ev]; simp)
            by_cases hb_odd : b % 2 = 1
            · have hfl'_eq : fl' = true := by simp [fl', ha_ev, hb_odd]
              have s7 : H.DetRunsTo n S 1 (off + 7, r) (off + 9, r) :=
                RuzzoATM.DetRunsTo.single hrsp (by rw [H.stepNext_branchOdd p7, hb_r, hb_odd]; simp)
              have s9 : H.DetRunsTo n S 1 (off + 9, r) (off + 11, updateReg r flag 1) :=
                RuzzoATM.DetRunsTo.single hrsp (H.stepNext_setConst p9)
              refine ⟨3, le_refl _, ?_⟩
              simpa [hfl'_eq] using (s6.trans s7).trans s9
            · have hb_ev : b % 2 = 0 := by omega
              have hfl'_eq : fl' = fl := by simp [fl', ha_ev, hb_ev]
              have s7 : H.DetRunsTo n S 1 (off + 7, r) (off + 11, r) :=
                RuzzoATM.DetRunsTo.single hrsp (by rw [H.stepNext_branchOdd p7, hb_r, hb_ev]; simp)
              refine ⟨2, by omega, ?_⟩
              simpa [hfl'_eq, ← hfl, updateReg_self] using s6.trans s7
        rcases h611 with ⟨d₂, hd₂, h611⟩
        let r11 := updateReg r flag fl'.toNat
        have hrsp11 : Cfg.InSpace S (off + 11, r11) :=
          inSpace_update hrsp (by cases fl' <;> simp [h1_lt])
        have s11 : H.DetRunsTo n S 1 (off + 11, r11) (off + 12, updateReg r11 tmp₁ (a / 2)) :=
          RuzzoATM.DetRunsTo.single hrsp11 (by
            rw [H.stepNext_shr p11]; dsimp [r11]; rw [updateReg_ne _ ht1f, ha])
        have hrsp12 : Cfg.InSpace S (off + 12, updateReg r11 tmp₁ (a / 2)) :=
          inSpace_update hrsp11 (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (ha ▸ hrsp tmp₁))
        let r3' := updateReg (updateReg r11 tmp₁ (a / 2)) tmp₂ (b / 2)
        have s12 : H.DetRunsTo n S 1 (off + 12, updateReg r11 tmp₁ (a / 2)) (off + 3, r3') :=
          RuzzoATM.DetRunsTo.single hrsp12 (by
            rw [H.stepNext_shr p12]; dsimp [r3', r11]
            rw [updateReg_ne _ ht12.symm, updateReg_ne _ ht2f, hb_r])
        have hrsp3' : Cfg.InSpace S (off + 3, r3') :=
          inSpace_update hrsp12 (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (hb_r ▸ hrsp tmp₂))
        have hab_lt : a / 2 + b / 2 ≤ m := by omega
        obtain ⟨t', v₁, v₂, vf, ht', hv₁, hv₂, hvf, hrec⟩ := ih (a / 2) (b / 2) fl' r3' hab_lt
          (by dsimp [r3']; rw [updateReg_ne _ ht12, updateReg_same])
          (by dsimp [r3']; rw [updateReg_same])
          (by dsimp [r3', r11]; rw [updateReg_ne _ ht2f.symm, updateReg_ne _ ht1f.symm, updateReg_same])
          hrsp3'
        have hnz_drop : max (nzBits (a / 2)) (nzBits (b / 2)) + 1 ≤ max (nzBits a) (nzBits b) := by
          by_cases ha0 : a = 0
          · have hbne : b ≠ 0 := fun hb0 => hab0 ⟨ha0, hb0⟩
            have hdb := hnz_step b hbne
            simp only [ha0, Nat.zero_div, nzBits, ↓reduceIte] at hdb ⊢; omega
          · by_cases hb0 : b = 0
            · have hda := hnz_step a ha0
              simp only [hb0, Nat.zero_div, nzBits, ↓reduceIte] at hda ⊢; omega
            · have hda := hnz_step a ha0
              have hdb := hnz_step b hb0
              omega
        have hiff : (a / 2 < b / 2 ∨ a / 2 = b / 2 ∧ fl' = true) ↔ (a < b ∨ a = b ∧ fl = true) := by
          dsimp [fl']
          by_cases hmod : a % 2 = b % 2
          · simp only [hmod, ↓reduceIte]; cases fl <;> simp <;> omega
          · simp only [hmod, ↓reduceIte, decide_eq_true_eq]; cases fl <;> simp <;> omega
        refine ⟨d₁ + d₂ + 2 + t', v₁, v₂, vf, by omega, hv₁, hv₂, hvf, ?_⟩
        have htr := (((h36.trans h611).trans s11).trans s12).trans hrec
        have hsteps : d₁ + d₂ + 1 + 1 + t' = d₁ + d₂ + 2 + t' := by omega
        rw [hsteps, if_congr hiff rfl rfl] at htr
        have hupd : updateReg (updateReg (updateReg r3' tmp₁ v₁) tmp₂ v₂) flag vf =
            updateReg (updateReg (updateReg r tmp₁ v₁) tmp₂ v₂) flag vf :=
          updateReg_upd3_cab r ht12 ht1f ht2f fl'.toNat (a / 2) (b / 2) v₁ v₂ vf
        rwa [hupd] at htr
  have p0 : H.prog[off + 0]? = some (.copy tmp₁ r₁ (off + 1)) := hb 0 (by simp [cmpLtBlock])
  have p1 : H.prog[off + 1]? = some (.copy tmp₂ r₂ (off + 2)) := hb 1 (by simp [cmpLtBlock])
  have p2 : H.prog[off + 2]? = some (.setConst flag 0 (off + 3)) := hb 2 (by simp [cmpLtBlock])
  have s0 : H.DetRunsTo n S 1 (off, regs) (off + 1, updateReg regs tmp₁ (regs r₁)) :=
    RuzzoATM.DetRunsTo.single hsp (by simpa [Nat.add_zero] using H.stepNext_copy (n := n) (regs := regs) p0)
  have hrsp1 : Cfg.InSpace S (off + 1, updateReg regs tmp₁ (regs r₁)) := inSpace_update hsp (hsp r₁)
  have s1 : H.DetRunsTo n S 1 (off + 1, updateReg regs tmp₁ (regs r₁))
      (off + 2, updateReg (updateReg regs tmp₁ (regs r₁)) tmp₂ (regs r₂)) :=
    RuzzoATM.DetRunsTo.single hrsp1 (by rw [H.stepNext_copy p1, updateReg_ne _ h2t1])
  have hrsp2 : Cfg.InSpace S (off + 2, updateReg (updateReg regs tmp₁ (regs r₁)) tmp₂ (regs r₂)) :=
    inSpace_update hrsp1 (hsp r₂)
  let r3 := updateReg (updateReg (updateReg regs tmp₁ (regs r₁)) tmp₂ (regs r₂)) flag 0
  have s2 : H.DetRunsTo n S 1 (off + 2, updateReg (updateReg regs tmp₁ (regs r₁)) tmp₂ (regs r₂)) (off + 3, r3) :=
    RuzzoATM.DetRunsTo.single hrsp2 (H.stepNext_setConst p2)
  have hrsp3 : Cfg.InSpace S (off + 3, r3) := inSpace_update hrsp2 (Nat.two_pow_pos S)
  obtain ⟨t', v₁, v₂, vf, ht', hv₁, hv₂, hvf, hrec⟩ :=
    hloop (regs r₁ + regs r₂) (regs r₁) (regs r₂) false r3 (le_refl _)
    (by dsimp [r3]; rw [updateReg_ne _ ht1f, updateReg_ne _ ht12, updateReg_same])
    (by dsimp [r3]; rw [updateReg_ne _ ht2f, updateReg_same])
    (by dsimp [r3]; rw [updateReg_same])
    hrsp3
  have hnz1 := hnz_le (regs r₁)
  have hnz2 := hnz_le (regs r₂)
  refine ⟨3 + t', v₁, v₂, vf, by omega, hv₁, hv₂, hvf, ?_⟩
  have htr := ((s0.trans s1).trans s2).trans hrec
  have hsteps : 1 + 1 + 1 + t' = 3 + t' := by omega
  rw [hsteps] at htr
  have hupd : updateReg (updateReg (updateReg r3 tmp₁ v₁) tmp₂ v₂) flag vf =
      updateReg (updateReg (updateReg regs tmp₁ v₁) tmp₂ v₂) flag vf :=
    updateReg_upd3_abc regs ht12 ht1f ht2f (regs r₁) (regs r₂) 0 v₁ v₂ vf
  simpa [hupd] using htr

/-! ### Constructible Resource-Bound Subroutines -/

/-- Relocate a single instruction `ins` of a program of length `len` into register file `R'`. -/
def relocateSubInstr {R R' : Nat} (len : Nat) (rmap : Fin R → Fin R')
    (off qExit : Nat) (ins : Instr R) : Instr R' :=
  let f : Nat → Nat := fun q => if q < len then off + q else qExit
  match ins.mapReg rmap with
  | .accept => .accept
  | .reject => .reject
  | .checkInputBit r e o => .checkInputBit r e o
  | .branchExist q₀ q₁ => .branchExist (f q₀) (f q₁)
  | .branchUniv q₀ q₁ => .branchUniv (f q₀) (f q₁)
  | .goto q => .goto (f q)
  | .branchZero r qZ qP => .branchZero r (f qZ) (f qP)
  | .branchOdd r qE qO => .branchOdd r (f qE) (f qO)
  | .setConst d v q => .setConst d v (f q)
  | .copy d s q => .copy d s (f q)
  | .loadLen d q => .loadLen d (f q)
  | .shlBit d b q => .shlBit d b (f q)
  | .shr d q => .shr d (f q)
  | .inc d q => .inc d (f q)
  | .dec d q => .dec d (f q)

/-- Relocate a subroutine `prog` of length `L` into register file `R'` at state offset `off`,
routing all out-of-range targets `q ≥ L` to the caller's continuation `qExit`. -/
def relocateSub {R R' : Nat} (prog : List (Instr R)) (rmap : Fin R → Fin R')
    (off qExit : Nat) : List (Instr R') :=
  prog.map (relocateSubInstr prog.length rmap off qExit)

/-- Length of `relocateSub` equals `prog.length`. -/
@[simp] theorem relocateSub_length {R R' : Nat} (prog : List (Instr R))
    (rmap : Fin R → Fin R') (off qExit : Nat) :
    (relocateSub prog rmap off qExit).length = prog.length := by
  simp [relocateSub]

/-- `relocateSub` preserves determinism. -/
theorem relocateSub_isDet {R R' : Nat} {prog : List (Instr R)}
    (hdet : (⟨R, prog⟩ : RuzzoATM).IsDet) (rmap : Fin R → Fin R') (off qExit : Nat) :
    ∀ ins ∈ relocateSub prog rmap off qExit,
      (∀ q₀ q₁, ins ≠ .branchExist q₀ q₁) ∧ (∀ q₀ q₁, ins ≠ .branchUniv q₀ q₁) := by
  intro ins hins
  rcases List.mem_map.mp hins with ⟨ins₀, hmem₀, rfl⟩
  have hd := hdet ins₀ hmem₀
  cases ins₀ <;> simp [relocateSubInstr, Instr.mapReg] at hd ⊢

/-- `relocateSub` preserves `NoInputReads`. -/
theorem relocateSub_noInputReads {R R' : Nat} {prog : List (Instr R)}
    (hni : (⟨R, prog⟩ : RuzzoATM).NoInputReads) (rmap : Fin R → Fin R') (off qExit : Nat) :
    ∀ ins ∈ relocateSub prog rmap off qExit, ∀ idx exp oob, ins ≠ .checkInputBit idx exp oob := by
  intro ins hins idx exp oob
  rcases List.mem_map.mp hins with ⟨ins₀, hmem₀, rfl⟩
  have h0 := hni ins₀ hmem₀
  cases ins₀ with
  | checkInputBit r e o => exact False.elim (h0 r e o rfl)
  | _ => simp [relocateSubInstr, Instr.mapReg]

/-- A deterministic `NoInputReads` register subroutine computing `f : Nat → Nat` into register `0`
(exiting at `pc = prog.length`) within time `O(T n)` and space `O(S n)`. -/
structure BoundSubroutine (T S f : Nat → Nat) where
  -- Number of scratch registers owned by the subroutine.
  numRegs : Nat
  -- At least one register (`0`) holds the output.
  numRegs_pos : 0 < numRegs
  -- Subroutine instruction list.
  prog : List (Instr numRegs)
  -- Subroutine has at least one instruction.
  prog_pos : 0 < prog.length
  -- Subroutine is deterministic.
  isDet : (⟨numRegs, prog⟩ : RuzzoATM).IsDet
  -- Subroutine never reads input bits (depends only on `n`).
  noInputReads : (⟨numRegs, prog⟩ : RuzzoATM).NoInputReads
  -- Multiplicative time constant.
  cT : Nat
  -- Additive time constant.
  dT : Nat
  -- Multiplicative space constant.
  cS : Nat
  -- Additive space constant.
  dS : Nat
  -- Correctness & resource guarantee from arbitrary space-bounded initial registers.
  runs : ∀ (n S' : Nat) (regs : Fin numRegs → Nat),
    cS * S n + dS ≤ S' →
    Cfg.InSpace S' (0, regs) →
    ∃ (t : Nat) (regs' : Fin numRegs → Nat),
      t ≤ cT * T n + dT ∧
      regs' ⟨0, numRegs_pos⟩ = f n ∧
      Cfg.InSpace S' (prog.length, regs') ∧
      (⟨numRegs, prog⟩ : RuzzoATM).DetRunsTo n S' t (0, regs) (prog.length, regs')

/-- Embedding theorem for `BoundSubroutine`: executing `relocateSub` inside any host machine `H`
reaches `qExit` with `regs' (rmap 0) = f n`, leaving all registers outside `range rmap` intact. -/
theorem BoundSubroutine.embed {T S f : Nat → Nat} (sub : BoundSubroutine T S f)
    {H : RuzzoATM} {off qExit n S' : Nat} {rmap : Fin sub.numRegs → Fin H.numRegs}
    (hinj : Function.Injective rmap)
    (hb : HasBlock H off (relocateSub sub.prog rmap off qExit))
    (regs : Fin H.numRegs → Nat)
    (hS : sub.cS * S n + sub.dS ≤ S') (hsp : Cfg.InSpace S' (off, regs)) :
    ∃ (t : Nat) (regs' : Fin H.numRegs → Nat),
      t ≤ sub.cT * T n + sub.dT ∧
      regs' (rmap ⟨0, sub.numRegs_pos⟩) = f n ∧
      (∀ r', (∀ r, rmap r ≠ r') → regs' r' = regs r') ∧
      Cfg.InSpace S' (qExit, regs') ∧
      H.DetRunsTo n S' t (off, regs) (qExit, regs') := by
  let subRegs0 : Fin sub.numRegs → Nat := fun r => regs (rmap r)
  have hsp0 : Cfg.InSpace S' (0, subRegs0) := fun r => hsp (rmap r)
  obtain ⟨t, regsOut, ht, hout, hout_sp, hrun⟩ := sub.runs n S' subRegs0 hS hsp0
  have hlift : ∀ (k pc : Nat) (hr : Fin H.numRegs → Nat) (sr : Fin sub.numRegs → Nat),
      (∀ r, hr (rmap r) = sr r) →
      Cfg.InSpace S' (if pc < sub.prog.length then off + pc else qExit, hr) →
      (⟨sub.numRegs, sub.prog⟩ : RuzzoATM).DetRunsTo n S' k (pc, sr) (sub.prog.length, regsOut) →
      ∃ hr' : Fin H.numRegs → Nat,
        (∀ r, hr' (rmap r) = regsOut r) ∧
        (∀ r', (∀ r, rmap r ≠ r') → hr' r' = hr r') ∧
        Cfg.InSpace S' (qExit, hr') ∧
        H.DetRunsTo n S' k (if pc < sub.prog.length then off + pc else qExit, hr) (qExit, hr') := by
    intro k
    induction k with
    | zero =>
      intro pc hr sr hagree hhrsp hdet
      injection hdet with hpc hsr
      subst hpc; subst hsr
      simp only [lt_irrefl, ↓reduceIte] at hhrsp ⊢
      exact ⟨hr, hagree, fun _ _ => rfl, hhrsp, rfl⟩
    | succ k ih =>
      intro pc hr sr hagree hhrsp hdet
      rcases hdet with ⟨_, c', hstep, hrest⟩
      by_cases hpc : pc < sub.prog.length
      · simp only [hpc, ↓reduceIte] at hhrsp ⊢
        have hget_sub : sub.prog[pc]? = some sub.prog[pc] := List.getElem?_eq_getElem hpc
        have hlen : pc < (relocateSub sub.prog rmap off qExit).length := by simp [hpc]
        have hget_H : H.prog[off + pc]? = some (relocateSub sub.prog rmap off qExit)[pc] := hb pc hlen
        have hrel_eq : (relocateSub sub.prog rmap off qExit)[pc] =
            relocateSubInstr sub.prog.length rmap off qExit sub.prog[pc] := by
          unfold relocateSub; exact List.getElem_map _
        rw [hrel_eq] at hget_H
        unfold relocateSubInstr at hget_H; dsimp only at hget_H
        unfold RuzzoATM.stepNext at hstep; dsimp only at hstep; rw [hget_sub] at hstep
        have hupd_agree : ∀ (dst : Fin sub.numRegs) (v : Nat),
            (∀ r, updateReg hr (rmap dst) v (rmap r) = updateReg sr dst v r) ∧
            (∀ r', (∀ r, rmap r ≠ r') → updateReg hr (rmap dst) v r' = hr r') := by
          intro dst v
          refine ⟨fun r => ?_, fun r' hne => updateReg_ne hr (Ne.symm (hne dst)) v⟩
          by_cases h : r = dst
          · subst h; simp [updateReg_same]
          · have hne : rmap r ≠ rmap dst := fun heq => h (hinj heq)
            rw [updateReg_ne _ hne, updateReg_ne _ h, hagree r]
        have hupd_sp : ∀ (dst : Fin sub.numRegs) (v : Nat), v < 2 ^ S' →
            ∀ q', Cfg.InSpace S' (q', updateReg hr (rmap dst) v) :=
          fun dst v hv _ => inSpace_update hhrsp hv
        have hc'_sp : ∀ q' sr', (⟨sub.numRegs, sub.prog⟩ : RuzzoATM).DetRunsTo n S' k
            (q', sr') (sub.prog.length, regsOut) → Cfg.InSpace S' (q', sr') := by
          intro q' sr' hr_det
          cases k with
          | zero => injection hr_det with hq hs; subst hq; subst hs; exact hout_sp
          | succ _ => exact hr_det.1
        cases hins : sub.prog[pc] with
        | accept | reject | checkInputBit _ _ _ | branchExist _ _ | branchUniv _ _ =>
          rw [hins] at hstep; simp at hstep
        | goto q =>
          rw [hins] at hstep hget_H; simp only [StepKind.det.injEq] at hstep; subst hstep
          obtain ⟨hr', ha', ho', hsp', hrec⟩ := ih q hr sr hagree hhrsp hrest
          exact ⟨hr', ha', ho', hsp', ⟨hhrsp, _, H.stepNext_goto hget_H, hrec⟩⟩
        | branchZero r qZ qP =>
          rw [hins] at hstep hget_H; simp only [StepKind.det.injEq] at hstep; subst hstep
          let q' := if sr r == 0 then qZ else qP
          have hstepH : H.stepNext n (off + pc, hr) =
              .det (if q' < sub.prog.length then off + q' else qExit, hr) := by
            rw [H.stepNext_branchZero hget_H, hagree r]
            dsimp [q']; split_ifs <;> rfl
          obtain ⟨hr', ha', ho', hsp', hrec⟩ := ih q' hr sr hagree hhrsp hrest
          exact ⟨hr', ha', ho', hsp', ⟨hhrsp, _, hstepH, hrec⟩⟩
        | branchOdd r qE qO =>
          rw [hins] at hstep hget_H; simp only [StepKind.det.injEq] at hstep; subst hstep
          let q' := if sr r % 2 == 1 then qO else qE
          have hstepH : H.stepNext n (off + pc, hr) =
              .det (if q' < sub.prog.length then off + q' else qExit, hr) := by
            rw [H.stepNext_branchOdd hget_H, hagree r]
            dsimp [q']; split_ifs <;> rfl
          obtain ⟨hr', ha', ho', hsp', hrec⟩ := ih q' hr sr hagree hhrsp hrest
          exact ⟨hr', ha', ho', hsp', ⟨hhrsp, _, hstepH, hrec⟩⟩
        | setConst dst v q =>
          rw [hins] at hstep hget_H; simp only [StepKind.det.injEq] at hstep; subst hstep
          have hv : v < 2 ^ S' := by simpa [updateReg_same] using hc'_sp q _ hrest dst
          obtain ⟨hr', ha', ho', hsp', hrec⟩ :=
            ih q (updateReg hr (rmap dst) v) (updateReg sr dst v)
              (hupd_agree dst v).1 (hupd_sp dst v hv _) hrest
          exact ⟨hr', ha', fun r' hne => (ho' r' hne).trans ((hupd_agree dst v).2 r' hne), hsp',
            ⟨hhrsp, _, H.stepNext_setConst hget_H, hrec⟩⟩
        | copy dst src q =>
          rw [hins] at hstep hget_H; simp only [StepKind.det.injEq] at hstep; subst hstep
          have hv : sr src < 2 ^ S' := by rw [← hagree src]; exact hhrsp (rmap src)
          have hstepH : H.stepNext n (off + pc, hr) =
              .det (if q < sub.prog.length then off + q else qExit, updateReg hr (rmap dst) (sr src)) := by
            rw [H.stepNext_copy hget_H, hagree src]
          obtain ⟨hr', ha', ho', hsp', hrec⟩ :=
            ih q (updateReg hr (rmap dst) (sr src)) (updateReg sr dst (sr src))
              (hupd_agree dst _).1 (hupd_sp dst _ hv _) hrest
          exact ⟨hr', ha', fun r' hne => (ho' r' hne).trans ((hupd_agree dst _).2 r' hne), hsp',
            ⟨hhrsp, _, hstepH, hrec⟩⟩
        | loadLen dst q =>
          rw [hins] at hstep hget_H; simp only [StepKind.det.injEq] at hstep; subst hstep
          have hv : n < 2 ^ S' := by simpa [updateReg_same] using hc'_sp q _ hrest dst
          obtain ⟨hr', ha', ho', hsp', hrec⟩ :=
            ih q (updateReg hr (rmap dst) n) (updateReg sr dst n)
              (hupd_agree dst n).1 (hupd_sp dst n hv _) hrest
          exact ⟨hr', ha', fun r' hne => (ho' r' hne).trans ((hupd_agree dst n).2 r' hne), hsp',
            ⟨hhrsp, _, H.stepNext_loadLen hget_H, hrec⟩⟩
        | shlBit dst b q =>
          rw [hins] at hstep hget_H; simp only [StepKind.det.injEq] at hstep; subst hstep
          have hv : 2 * sr dst + b.toNat < 2 ^ S' := by
            simpa [updateReg_same] using hc'_sp q _ hrest dst
          have hstepH : H.stepNext n (off + pc, hr) =
              .det (if q < sub.prog.length then off + q else qExit,
                updateReg hr (rmap dst) (2 * sr dst + b.toNat)) := by
            rw [H.stepNext_shlBit hget_H, hagree dst]
          obtain ⟨hr', ha', ho', hsp', hrec⟩ :=
            ih q (updateReg hr (rmap dst) (2 * sr dst + b.toNat))
              (updateReg sr dst (2 * sr dst + b.toNat))
              (hupd_agree dst _).1 (hupd_sp dst _ hv _) hrest
          exact ⟨hr', ha', fun r' hne => (ho' r' hne).trans ((hupd_agree dst _).2 r' hne), hsp',
            ⟨hhrsp, _, hstepH, hrec⟩⟩
        | shr dst q =>
          rw [hins] at hstep hget_H; simp only [StepKind.det.injEq] at hstep; subst hstep
          have hv : sr dst / 2 < 2 ^ S' :=
            Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (by rw [← hagree dst]; exact hhrsp (rmap dst))
          have hstepH : H.stepNext n (off + pc, hr) =
              .det (if q < sub.prog.length then off + q else qExit, updateReg hr (rmap dst) (sr dst / 2)) := by
            rw [H.stepNext_shr hget_H, hagree dst]
          obtain ⟨hr', ha', ho', hsp', hrec⟩ :=
            ih q (updateReg hr (rmap dst) (sr dst / 2)) (updateReg sr dst (sr dst / 2))
              (hupd_agree dst _).1 (hupd_sp dst _ hv _) hrest
          exact ⟨hr', ha', fun r' hne => (ho' r' hne).trans ((hupd_agree dst _).2 r' hne), hsp',
            ⟨hhrsp, _, hstepH, hrec⟩⟩
        | inc dst q =>
          rw [hins] at hstep hget_H; simp only [StepKind.det.injEq] at hstep; subst hstep
          have hv : sr dst + 1 < 2 ^ S' := by simpa [updateReg_same] using hc'_sp q _ hrest dst
          have hstepH : H.stepNext n (off + pc, hr) =
              .det (if q < sub.prog.length then off + q else qExit, updateReg hr (rmap dst) (sr dst + 1)) := by
            rw [H.stepNext_inc hget_H, hagree dst]
          obtain ⟨hr', ha', ho', hsp', hrec⟩ :=
            ih q (updateReg hr (rmap dst) (sr dst + 1)) (updateReg sr dst (sr dst + 1))
              (hupd_agree dst _).1 (hupd_sp dst _ hv _) hrest
          exact ⟨hr', ha', fun r' hne => (ho' r' hne).trans ((hupd_agree dst _).2 r' hne), hsp',
            ⟨hhrsp, _, hstepH, hrec⟩⟩
        | dec dst q =>
          rw [hins] at hstep hget_H; simp only [StepKind.det.injEq] at hstep; subst hstep
          have hv : sr dst - 1 < 2 ^ S' :=
            Nat.lt_of_le_of_lt (Nat.sub_le _ _) (by rw [← hagree dst]; exact hhrsp (rmap dst))
          have hstepH : H.stepNext n (off + pc, hr) =
              .det (if q < sub.prog.length then off + q else qExit, updateReg hr (rmap dst) (sr dst - 1)) := by
            rw [H.stepNext_dec hget_H, hagree dst]
          obtain ⟨hr', ha', ho', hsp', hrec⟩ :=
            ih q (updateReg hr (rmap dst) (sr dst - 1)) (updateReg sr dst (sr dst - 1))
              (hupd_agree dst _).1 (hupd_sp dst _ hv _) hrest
          exact ⟨hr', ha', fun r' hne => (ho' r' hne).trans ((hupd_agree dst _).2 r' hne), hsp',
            ⟨hhrsp, _, hstepH, hrec⟩⟩
      · exfalso
        have hnone : sub.prog[pc]? = none := List.getElem?_eq_none (by omega)
        unfold RuzzoATM.stepNext at hstep; dsimp only at hstep; rw [hnone] at hstep; simp at hstep
  have hpos : 0 < sub.prog.length := sub.prog_pos
  have hsp_if : Cfg.InSpace S' (if 0 < sub.prog.length then off + 0 else qExit, regs) := by
    simpa [hpos] using hsp
  obtain ⟨hr', ha', ho', hsp', hrec⟩ := hlift t 0 regs subRegs0 (fun _ => rfl) hsp_if hrun
  simp only [hpos, Nat.add_zero, ↓reduceIte] at hrec
  exact ⟨t, hr', ht, (ha' ⟨0, sub.numRegs_pos⟩).trans hout, ho', hsp', hrec⟩

/-- Constant subroutine computing `fun _ => k` in `1` step and `bitWidth k` space. -/
def constSubroutine (k : Nat) : BoundSubroutine (fun _ => 1) (fun _ => 1) (fun _ => k) where
  numRegs := 1
  numRegs_pos := by omega
  prog := [.setConst ⟨0, by omega⟩ k 1]
  prog_pos := by simp
  isDet := fun ins h => by simp at h; subst h; simp
  noInputReads := fun ins h => by simp at h; subst h; simp
  cT := 0
  dT := 1
  cS := 0
  dS := bitWidth k
  runs := fun n S' regs hS hsp => by
    have hk : k < 2 ^ S' := Nat.lt_of_lt_of_le (lt_two_pow_bitWidth k)
      (Nat.pow_le_pow_right (by omega) (by omega))
    refine ⟨1, updateReg regs ⟨0, by omega⟩ k, by omega, by rw [updateReg_same],
      inSpace_update hsp hk, RuzzoATM.DetRunsTo.single hsp ?_⟩
    exact RuzzoATM.stepNext_setConst (H := ⟨1, [.setConst ⟨0, by omega⟩ k 1]⟩) rfl

/-- Deterministic `O(bitWidth n)` subroutine computing `bitWidth n` from `n = x.length`. -/
def bitWidthSubroutine : BoundSubroutine bitWidth bitWidth bitWidth where
  numRegs := 3
  numRegs_pos := by omega
  prog := [.loadLen ⟨1, by omega⟩ 1] ++
    bitWidthBlock ⟨1, by omega⟩ ⟨0, by omega⟩ ⟨2, by omega⟩ 1 6
  prog_pos := by simp [bitWidthBlock]
  isDet := fun ins h => by
    simp only [bitWidthBlock, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
      or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  noInputReads := fun ins h => by
    simp only [bitWidthBlock, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
      or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  cT := 4
  dT := 4
  cS := 1
  dS := 1
  runs := fun n S' regs hS hsp => by
    let r0 : Fin 3 := ⟨0, by omega⟩
    let r1 : Fin 3 := ⟨1, by omega⟩
    let r2 : Fin 3 := ⟨2, by omega⟩
    let H : RuzzoATM := ⟨3, [.loadLen r1 1] ++ bitWidthBlock r1 r0 r2 1 6⟩
    have h0 : H.prog[0]? = some (.loadLen r1 1) := rfl
    have s0 : H.DetRunsTo n S' 1 (0, regs) (1, updateReg regs r1 n) :=
      RuzzoATM.DetRunsTo.single hsp (H.stepNext_loadLen h0)
    have hn_lt : n < 2 ^ S' := Nat.lt_of_lt_of_le (lt_two_pow_bitWidth n)
      (Nat.pow_le_pow_right (by omega) (by omega))
    have hsp1 : Cfg.InSpace S' (1, updateReg regs r1 n) := inSpace_update hsp hn_lt
    have hbw_lt : bitWidth n < 2 ^ S' := by
      have h1 := Nat.lt_two_pow_self (n := bitWidth n)
      exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) (by omega))
    have hb : HasBlock H 1 (bitWidthBlock r1 r0 r2 1 6) :=
      (hasBlock_self H).append_right
    obtain ⟨t, ht, hrun⟩ := bitWidthBlock_spec (H := H) (n := n) (S := S')
      (by simp [r0, r2]) (by simp [r1, r2]) (by simp [r1, r0]) hb (updateReg regs r1 n) hsp1
      (by rwa [updateReg_same])
    rw [updateReg_same] at ht hrun
    refine ⟨1 + t, updateReg (updateReg (updateReg regs r1 n) r2 0) r0 (bitWidth n),
      by omega, by rw [updateReg_same], ?_, s0.trans hrun⟩
    exact inSpace_update (inSpace_update hsp1 (Nat.two_pow_pos S')) hbw_lt

/-! ## Section 2: Theorem 1a — `U_E^*`-Uniform Circuits to Simultaneous `ATISP(O(T), O(log Z))` -/

/-- Core 92-instruction batched-path evaluation block for `evalCircuitATM` starting at offset `oCore`,
with embedded `L_EC` verifier starting at `oCore + 92`. -/
def evalCircuitCore (R₀ R : Nat) (hR7 : 7 ≤ R₀) (hR : R₀ + 10 ≤ R) (oCore : Nat) : List (Instr R) :=
  let r1 : Fin R := ⟨1, by omega⟩
  let r2 : Fin R := ⟨2, by omega⟩
  let r3 : Fin R := ⟨3, by omega⟩
  let r4 : Fin R := ⟨4, by omega⟩
  let r5 : Fin R := ⟨5, by omega⟩
  let r6 : Fin R := ⟨6, by omega⟩
  let rAnc : Fin R := ⟨R₀ + 0, by omega⟩
  let rPRev : Fin R := ⟨R₀ + 1, by omega⟩
  let rPLen : Fin R := ⟨R₀ + 2, by omega⟩
  let rRemB : Fin R := ⟨R₀ + 3, by omega⟩
  let rPol : Fin R := ⟨R₀ + 4, by omega⟩
  let rRemD : Fin R := ⟨R₀ + 5, by omega⟩
  let rB : Fin R := ⟨R₀ + 6, by omega⟩
  let rG : Fin R := ⟨R₀ + 7, by omega⟩
  let rTmp : Fin R := ⟨R₀ + 8, by omega⟩
  let qCallPath := oCore + 0
  let qCallKind := oCore + 12
  let qVerLeaf := oCore + 16
  let qAcc := oCore + 25
  let qRej := oCore + 26
  let qEvalFalse := oCore + 27
  let qEvalTrue := oCore + 28
  let qInPos := oCore + 29
  let qInNeg := oCore + 30
  let qBranchUnivLR := oCore + 31
  let qBranchExistLR := oCore + 32
  let qPushLeft := oCore + 33
  let qPushRight := oCore + 34
  let qAfterPush := oCore + 35
  let qReset := oCore + 38
  let qLoop := oCore + 51
  let oM := oCore + 92
  [
    -- 0..4: `qCallPath` preamble
    .setConst r1 1 (oCore + 1), .copy r2 rAnc (oCore + 2), .setConst r3 0 (oCore + 3),
    .copy r4 rPLen (oCore + 4), .setConst r6 0 (oCore + 5),
    -- 5..11: `peelRevBitsBlock rPRev r3 r4 rTmp (oCore + 5) oM`
    .copy rTmp r4 (oCore + 6), .branchZero rTmp oM (oCore + 7), .dec rTmp (oCore + 8),
    .branchOdd rPRev (oCore + 9) (oCore + 10), .shlBit r3 false (oCore + 11),
    .shlBit r3 true (oCore + 11), .shr rPRev (oCore + 6),
    -- 12..15: `qCallKind`
    .setConst r1 0 (oCore + 13), .setConst r3 0 (oCore + 14),
    .setConst r4 0 (oCore + 15), .goto oM,
    -- 16..22: `guessBitsBlock r2 rG rTmp (oCore + 16) (oCore + 23)`
    .setConst r2 0 (oCore + 17), .copy rTmp rG (oCore + 18), .branchZero rTmp (oCore + 23) (oCore + 19),
    .dec rTmp (oCore + 20), .branchExist (oCore + 21) (oCore + 22),
    .shlBit r2 false (oCore + 18), .shlBit r2 true (oCore + 18),
    -- 23..24: verify path and gate kind
    .branchUniv (oCore + 24) qCallKind, .copy r5 r2 qCallPath,
    -- 25..30: leaves & polarity checks
    .accept, .reject, .branchZero rPol qRej qAcc, .branchZero rPol qAcc qRej,
    .checkInputBit r6 true false, .checkInputBit r6 false true,
    -- 31..37: left/right branching and path push
    .branchUniv qPushLeft qPushRight, .branchExist qPushLeft qPushRight,
    .shlBit rPRev false qAfterPush, .shlBit rPRev true qAfterPush,
    .inc rPLen (oCore + 36), .dec rRemB (oCore + 37), .branchZero rRemB qReset qLoop,
    -- 38..44: `guessBitsBlock r5 rG rTmp (oCore + 38) (oCore + 45)`
    .setConst r5 0 (oCore + 39), .copy rTmp rG (oCore + 40), .branchZero rTmp (oCore + 45) (oCore + 41),
    .dec rTmp (oCore + 42), .branchExist (oCore + 43) (oCore + 44),
    .shlBit r5 false (oCore + 40), .shlBit r5 true (oCore + 40),
    -- 45..50: anchor reset
    .branchUniv qCallPath (oCore + 46), .copy rAnc r5 (oCore + 47), .setConst rPRev 0 (oCore + 48),
    .setConst rPLen 0 (oCore + 49), .copy rRemB rB (oCore + 50), .goto qLoop,
    -- 51..62: main loop dispatch & constant leaves
    .branchExist (oCore + 52) (oCore + 54), .branchExist (oCore + 53) (oCore + 62),
    .branchExist (oCore + 56) (oCore + 59), .branchExist (oCore + 55) (oCore + 72),
    .branchExist (oCore + 80) (oCore + 86),
    .setConst r5 0 (oCore + 57), .setConst r6 0 (oCore + 58), .branchUniv qVerLeaf qEvalFalse,
    .setConst r5 1 (oCore + 60), .setConst r6 0 (oCore + 61), .branchUniv qVerLeaf qEvalTrue,
    .setConst r5 5 (oCore + 63),
    -- 63..69: `guessBitsBlock r6 rG rTmp (oCore + 63) (oCore + 70)`
    .setConst r6 0 (oCore + 64), .copy rTmp rG (oCore + 65), .branchZero rTmp (oCore + 70) (oCore + 66),
    .dec rTmp (oCore + 67), .branchExist (oCore + 68) (oCore + 69),
    .shlBit r6 false (oCore + 65), .shlBit r6 true (oCore + 65),
    -- 70..71: input leaf verification
    .branchUniv qVerLeaf (oCore + 71), .branchZero rPol qInPos qInNeg,
    -- 72..79: `notGate`
    .setConst r5 2 (oCore + 73), .setConst r6 0 (oCore + 74), .branchUniv qVerLeaf (oCore + 75),
    .branchZero rRemD qRej (oCore + 76), .dec rRemD (oCore + 77),
    .branchZero rPol (oCore + 78) (oCore + 79), .setConst rPol 1 qPushLeft, .setConst rPol 0 qPushLeft,
    -- 80..85: `andGate`
    .setConst r5 3 (oCore + 81), .setConst r6 0 (oCore + 82), .branchUniv qVerLeaf (oCore + 83),
    .branchZero rRemD qRej (oCore + 84), .dec rRemD (oCore + 85),
    .branchZero rPol qBranchUnivLR qBranchExistLR,
    -- 86..91: `orGate`
    .setConst r5 4 (oCore + 87), .setConst r6 0 (oCore + 88), .branchUniv qVerLeaf (oCore + 89),
    .branchZero rRemD qRej (oCore + 90), .dec rRemD (oCore + 91),
    .branchZero rPol qBranchExistLR qBranchUnivLR
  ]

/-- Length of `evalCircuitCore` is exactly `92`. -/
@[simp] theorem evalCircuitCore_length (R₀ R : Nat) (hR7 : 7 ≤ R₀) (hR : R₀ + 10 ≤ R) (oCore : Nat) :
    (evalCircuitCore R₀ R hR7 hR oCore).length = 92 := rfl

/-- Concrete alternating machine `evalCircuitATM` implementing Ruzzo (1981) Theorem 1a:
evaluates a `U_E^*`-uniform circuit family in `ATISP(O(T), O(log Z))` by batching paths of length
`B_step n` and tail-calling the `L_EC` verifier `M`. -/
def evalCircuitATM {T Z B_step G T_bound : Nat → Nat}
    (M : RuzzoATM) (hReg : queryArity ≤ M.numRegs)
    (subB : BoundSubroutine T (logBound Z) B_step)
    (subG : BoundSubroutine T (logBound Z) G)
    (subT : BoundSubroutine T (logBound Z) T_bound) : RuzzoATM :=
  let R₀ := M.numRegs
  let subR := max subB.numRegs (max subG.numRegs subT.numRegs)
  let R := R₀ + 10 + subR
  have hR7 : 7 ≤ R₀ := hReg
  have hSubB : subB.numRegs ≤ subR := le_max_left _ _
  have hSubG : subG.numRegs ≤ subR := le_trans (le_max_left _ _) (le_max_right _ _)
  have hSubT : subT.numRegs ≤ subR := le_trans (le_max_right _ _) (le_max_right _ _)
  let r0 : Fin R := ⟨0, by omega⟩
  let rRemB : Fin R := ⟨R₀ + 3, by omega⟩
  let rRemD : Fin R := ⟨R₀ + 5, by omega⟩
  let rB : Fin R := ⟨R₀ + 6, by omega⟩
  let rG : Fin R := ⟨R₀ + 7, by omega⟩
  let rSub0 : Fin R := ⟨R₀ + 10, by have := subB.numRegs_pos; omega⟩
  let mapM : Fin M.numRegs → Fin R := fun r => ⟨r.1, by omega⟩
  let mapB : Fin subB.numRegs → Fin R := fun r => ⟨R₀ + 10 + r.1, by omega⟩
  let mapG : Fin subG.numRegs → Fin R := fun r => ⟨R₀ + 10 + r.1, by omega⟩
  let mapT : Fin subT.numRegs → Fin R := fun r => ⟨R₀ + 10 + r.1, by omega⟩
  let oB := 1
  let oBPost := oB + subB.prog.length
  let oG := oBPost + 2
  let oGPost := oG + subG.prog.length
  let oT := oGPost + 1
  let oTPost := oT + subT.prog.length
  let oCore := oTPost + 1
  let oM := oCore + 92
  let pStart : List (Instr R) :=
    [.loadLen r0 oB] ++
    relocateSub subB.prog mapB oB oBPost ++
    [.copy rB rSub0 (oBPost + 1), .copy rRemB rB oG] ++
    relocateSub subG.prog mapG oG oGPost ++
    [.copy rG rSub0 oT] ++
    relocateSub subT.prog mapT oT oTPost ++
    [.copy rRemD rSub0 (oCore + 51)]
  { numRegs := R,
    prog := pStart ++ evalCircuitCore R₀ R hR7 (by omega) oCore ++ M.relocateProg mapM oM }


private structure EvalEnv where
  F : CircuitFamily
  Z : Nat → Nat
  H : RuzzoATM
  R₀ : Nat
  hR7 : 7 ≤ R₀
  hR : R₀ + 10 ≤ H.numRegs
  oCore : Nat
  x : Word
  S : Nat
  B : Nat
  Gv : Nat
  tM : Nat
  hSize : (F x.length).size ≤ Z x.length
  hB1 : 1 ≤ B
  hBZ : B ≤ bitWidth (Z x.length)
  hGZ : bitWidth (Z x.length) ≤ Gv
  hGn : bitWidth x.length ≤ Gv
  hGS : Gv + 1 ≤ S
  hS4 : 4 ≤ S
  hbCore : HasBlock H oCore (evalCircuitCore R₀ H.numRegs hR7 hR oCore)
  hCallM : ∀ (q : ECQuery) (regs : Fin H.numRegs → Nat),
    q.inputLen = x.length → q.bitSize ≤ max 3 Gv → Cfg.InSpace S (oCore + 92, regs) →
    (∀ i (hi : i < queryArity), regs ⟨i, by unfold queryArity at hi; omega⟩ = encodeECQueryRegs q ⟨i, hi⟩) →
    (∀ i (hi : i < R₀), 7 ≤ i → regs ⟨i, by omega⟩ = 0) →
    H.HaltsIn x tM (oCore + 92, regs) ∧
    H.SpaceBoundedRun x S tM (oCore + 92, regs) ∧
    H.eval x tM (oCore + 92, regs) = extendedConnLang F Z q

namespace EvalEnv

private abbrev r0 (E : EvalEnv) : Fin E.H.numRegs := ⟨0, by have := E.hR7; have := E.hR; omega⟩
private abbrev r1 (E : EvalEnv) : Fin E.H.numRegs := ⟨1, by have := E.hR7; have := E.hR; omega⟩
private abbrev r2 (E : EvalEnv) : Fin E.H.numRegs := ⟨2, by have := E.hR7; have := E.hR; omega⟩
private abbrev r3 (E : EvalEnv) : Fin E.H.numRegs := ⟨3, by have := E.hR7; have := E.hR; omega⟩
private abbrev r4 (E : EvalEnv) : Fin E.H.numRegs := ⟨4, by have := E.hR7; have := E.hR; omega⟩
private abbrev r5 (E : EvalEnv) : Fin E.H.numRegs := ⟨5, by have := E.hR7; have := E.hR; omega⟩
private abbrev r6 (E : EvalEnv) : Fin E.H.numRegs := ⟨6, by have := E.hR7; have := E.hR; omega⟩
private abbrev rAnc (E : EvalEnv) : Fin E.H.numRegs := ⟨E.R₀ + 0, by have := E.hR; omega⟩
private abbrev rPRev (E : EvalEnv) : Fin E.H.numRegs := ⟨E.R₀ + 1, by have := E.hR; omega⟩
private abbrev rPLen (E : EvalEnv) : Fin E.H.numRegs := ⟨E.R₀ + 2, by have := E.hR; omega⟩
private abbrev rRemB (E : EvalEnv) : Fin E.H.numRegs := ⟨E.R₀ + 3, by have := E.hR; omega⟩
private abbrev rPol (E : EvalEnv) : Fin E.H.numRegs := ⟨E.R₀ + 4, by have := E.hR; omega⟩
private abbrev rRemD (E : EvalEnv) : Fin E.H.numRegs := ⟨E.R₀ + 5, by have := E.hR; omega⟩
private abbrev rB (E : EvalEnv) : Fin E.H.numRegs := ⟨E.R₀ + 6, by have := E.hR; omega⟩
private abbrev rG (E : EvalEnv) : Fin E.H.numRegs := ⟨E.R₀ + 7, by have := E.hR; omega⟩
private abbrev rTmp (E : EvalEnv) : Fin E.H.numRegs := ⟨E.R₀ + 8, by have := E.hR; omega⟩

private def Clean (E : EvalEnv) (regs : Fin E.H.numRegs → Nat) : Prop :=
  regs E.r0 = E.x.length ∧ regs E.rB = E.B ∧ regs E.rG = E.Gv ∧
  ∀ i (hi : i < E.R₀), 7 ≤ i → regs ⟨i, by have := E.hR; omega⟩ = 0

local macro "rupd" : tactic =>
  `(tactic| repeat rw [updateReg_ne _ (Fin.ne_of_val_ne (by dsimp; omega))])

private theorem clean_upd (E : EvalEnv) {regs : Fin E.H.numRegs → Nat} (r : Fin E.H.numRegs) (v : Nat)
    (hcl : E.Clean regs) (h0 : r.1 ≠ 0 := by dsimp; omega) (hB : r.1 ≠ E.R₀ + 6 := by dsimp; omega)
    (hG : r.1 ≠ E.R₀ + 7 := by dsimp; omega) (hhi : ¬ (7 ≤ r.1 ∧ r.1 < E.R₀) := by dsimp; omega) :
    E.Clean (updateReg regs r v) :=
  ⟨by rw [updateReg_ne _ (Fin.ne_of_val_ne (by simpa using h0.symm))]; exact hcl.1,
   by rw [updateReg_ne _ (Fin.ne_of_val_ne (by simpa using hB.symm))]; exact hcl.2.1,
   by rw [updateReg_ne _ (Fin.ne_of_val_ne (by simpa using hG.symm))]; exact hcl.2.2.1,
   fun i hi hi7 => by
     rw [updateReg_ne _ (Fin.ne_of_val_ne (fun h => by dsimp at h; exact hhi ⟨by omega, by omega⟩))]
     exact hcl.2.2.2 i hi hi7⟩

private theorem lit_lt (E : EvalEnv) {k : Nat} (hk : k ≤ 6) : k < 2 ^ E.S := by
  have h1 : 2 ^ 4 ≤ 2 ^ E.S := Nat.pow_le_pow_right (by omega) E.hS4
  omega

private theorem gv_lt_pow (E : EvalEnv) {v : Nat} (hv : v < 2 ^ E.Gv) : v < 2 ^ E.S :=
  Nat.lt_of_lt_of_le hv (Nat.pow_le_pow_right (by omega) (by have := E.hGS; omega))

private theorem b_lt_pow (E : EvalEnv) {v : Nat} (hv : v ≤ E.B) : v < 2 ^ E.S :=
  E.gv_lt_pow (Nat.lt_of_le_of_lt (le_trans hv (le_trans E.hBZ E.hGZ)) Nat.lt_two_pow_self)

private theorem u_lt_pow (E : EvalEnv) {g u : Nat} {p : ConnPath}
    (hf : (E.F E.x.length).followPath g p = some u) : u < 2 ^ E.Gv :=
  Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le ((E.F E.x.length).followPath_lt_size hf).2 E.hSize)
    (le_of_lt (Nat.lt_of_lt_of_le (lt_two_pow_bitWidth (E.Z E.x.length))
      (Nat.pow_le_pow_right (by omega) E.hGZ)))

private theorem hbPeel (E : EvalEnv) :
    HasBlock E.H (E.oCore + 5) (peelRevBitsBlock E.rPRev E.r3 E.r4 E.rTmp (E.oCore + 5) (E.oCore + 92)) := by
  intro i hi; simp only [peelRevBitsBlock, List.length_cons, List.length_nil] at hi
  have h := E.hbCore (5 + i) (by simp; omega)
  rw [Nat.add_assoc]; rw [h]
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem hbGuess (E : EvalEnv) (off qDone : Nat) (dst : Fin E.H.numRegs)
    (hspec : (off = 16 ∧ qDone = 23 ∧ dst = E.r2) ∨ (off = 38 ∧ qDone = 45 ∧ dst = E.r5) ∨
      (off = 63 ∧ qDone = 70 ∧ dst = E.r6)) :
    HasBlock E.H (E.oCore + off) (guessBitsBlock dst E.rG E.rTmp (E.oCore + off) (E.oCore + qDone)) := by
  intro i hi; simp only [guessBitsBlock, List.length_cons, List.length_nil] at hi
  rcases hspec with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · have h := E.hbCore (16 + i) (by simp; omega); rw [Nat.add_assoc, h]
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  · have h := E.hbCore (38 + i) (by simp; omega); rw [Nat.add_assoc, h]
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  · have h := E.hbCore (63 + i) (by simp; omega); rw [Nat.add_assoc, h]
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private abbrev tCallKind (E : EvalEnv) : Nat := 4 + E.tM
private abbrev tCallPath (E : EvalEnv) : Nat := 7 + 5 * E.B + E.tM
private abbrev tVerLeaf (E : EvalEnv) : Nat := 4 * E.Gv + 4 + max (1 + E.tCallPath) E.tCallKind
private abbrev tLeaf (E : EvalEnv) : Nat := 10 + 4 * E.Gv + E.tVerLeaf
private abbrev tStep : Nat := 14
private abbrev tBlk (E : EvalEnv) : Nat := 4 * E.Gv + 12
private abbrev budget (E : EvalEnv) (remD pLen : Nat) : Nat :=
  E.tLeaf + E.tBlk + remD * tStep + ((remD + pLen) / E.B) * E.tBlk

private theorem hbCoreAt (E : EvalEnv) (k : Nat) (hk : k < 92 := by decide) :
    E.H.prog[E.oCore + k]? =
      some ((evalCircuitCore E.R₀ E.H.numRegs E.hR7 E.hR E.oCore)[k]'(by rw [evalCircuitCore_length]; exact hk)) :=
  E.hbCore k (by rw [evalCircuitCore_length]; exact hk)

private theorem callKind (E : EvalEnv) (k : GateType) (regs : Fin E.H.numRegs → Nat)
    (hcl : E.Clean regs) (hsp : Cfg.InSpace E.S (E.oCore + 12, regs))
    (hg_lt : regs E.r2 < 2 ^ E.Gv) (hr5 : regs E.r5 = (encodeGateType k).1)
    (hr6 : regs E.r6 = (encodeGateType k).2) (hp_lt : (encodeGateType k).2 < 2 ^ E.Gv) :
    E.H.HaltsIn E.x E.tCallKind (E.oCore + 12, regs) ∧
    E.H.SpaceBoundedRun E.x E.S E.tCallKind (E.oCore + 12, regs) ∧
    E.H.eval E.x E.tCallKind (E.oCore + 12, regs) =
      extendedConnLang E.F E.Z (.gateKind E.x.length (regs E.r2) k) := by
  let rA := updateReg regs E.r1 0
  let rB' := updateReg rA E.r3 0
  let rC := updateReg rB' E.r4 0
  have hspA : Cfg.InSpace E.S (E.oCore + 13, rA) := inSpace_update hsp (Nat.two_pow_pos E.S)
  have hspB : Cfg.InSpace E.S (E.oCore + 14, rB') := inSpace_update hspA (Nat.two_pow_pos E.S)
  have hspC : Cfg.InSpace E.S (E.oCore + 15, rC) := inSpace_update hspB (Nat.two_pow_pos E.S)
  have hdet := (((RuzzoATM.DetRunsTo.single (n := E.x.length) hsp (E.H.stepNext_setConst (E.hbCoreAt 12))).trans
    (RuzzoATM.DetRunsTo.single hspA (E.H.stepNext_setConst (E.hbCoreAt 13)))).trans
    (RuzzoATM.DetRunsTo.single hspB (E.H.stepNext_setConst (E.hbCoreAt 14)))).trans
    (RuzzoATM.DetRunsTo.single hspC (E.H.stepNext_goto (E.hbCoreAt 15)))
  have hl := hdet.lift (x := E.x) (t₂ := E.tM)
  have hqb : (ECQuery.gateKind E.x.length (regs E.r2) k).bitSize ≤ max 3 E.Gv := by
    simp only [ECQuery.bitSize]
    have h1 := bitWidth_le_of_lt_two_pow (by have := E.hGn; have := bitWidth_pos E.x.length; omega) hg_lt
    have h2 := bitWidth_le_of_lt_two_pow (by have := E.hGn; have := bitWidth_pos E.x.length; omega) hp_lt
    have := E.hGn; omega
  have hcm := E.hCallM (.gateKind E.x.length (regs E.r2) k) rC rfl hqb hspC (by
    intro i hi; unfold queryArity at hi
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [rC, rB', rA, updateReg, encodeECQueryRegs, hcl.1, hr5, hr6])
    (fun i hi hi7 => by dsimp [rC, rB', rA]; rupd; exact hcl.2.2.2 i hi hi7)
  have h4eq : 1 + 1 + 1 + 1 + E.tM = E.tCallKind := rfl
  rw [h4eq] at hl
  exact ⟨hl.1.mpr hcm.1, hl.2.1.mpr hcm.2.1, hl.2.2.trans hcm.2.2⟩

private theorem callPath (E : EvalEnv) (g : Nat) (p : ConnPath) (regs : Fin E.H.numRegs → Nat)
    (hcl : E.Clean regs) (hsp : Cfg.InSpace E.S (E.oCore + 0, regs))
    (hAnc : regs E.rAnc = g) (hPRev : regs E.rPRev = encodePath p.reverse) (hPLen : regs E.rPLen = p.length)
    (hpB : p.length ≤ E.B) (hg_lt : g < 2 ^ E.Gv) (hh_lt : regs E.r5 < 2 ^ E.Gv) :
    E.H.HaltsIn E.x E.tCallPath (E.oCore + 0, regs) ∧
    E.H.SpaceBoundedRun E.x E.S E.tCallPath (E.oCore + 0, regs) ∧
    E.H.eval E.x E.tCallPath (E.oCore + 0, regs) =
      extendedConnLang E.F E.Z (.path E.x.length g p (regs E.r5)) := by
  have hR7 := E.hR7
  let rA := updateReg regs E.r1 1
  let rB' := updateReg rA E.r2 g
  let rC := updateReg rB' E.r3 0
  let rD := updateReg rC E.r4 p.length
  let rE := updateReg rD E.r6 0
  have hspA : Cfg.InSpace E.S (E.oCore + 1, rA) := inSpace_update hsp (E.lit_lt (by omega))
  have hspB : Cfg.InSpace E.S (E.oCore + 2, rB') := inSpace_update hspA (E.gv_lt_pow hg_lt)
  have hspC : Cfg.InSpace E.S (E.oCore + 3, rC) := inSpace_update hspB (Nat.two_pow_pos E.S)
  have hspD : Cfg.InSpace E.S (E.oCore + 4, rD) := inSpace_update hspC (E.b_lt_pow hpB)
  have hspE : Cfg.InSpace E.S (E.oCore + 5, rE) := inSpace_update hspD (Nat.two_pow_pos E.S)
  have s0 : E.H.DetRunsTo E.x.length E.S 1 (E.oCore + 0, regs) (E.oCore + 1, rA) :=
    RuzzoATM.DetRunsTo.single hsp (E.H.stepNext_setConst (E.hbCoreAt 0))
  have s1 : E.H.DetRunsTo E.x.length E.S 1 (E.oCore + 1, rA) (E.oCore + 2, rB') :=
    RuzzoATM.DetRunsTo.single hspA (by
      rw [E.H.stepNext_copy (E.hbCoreAt 1)]; dsimp [rB', rA, r2]; rupd
      dsimp [rAnc] at hAnc; rw [hAnc])
  have s2 : E.H.DetRunsTo E.x.length E.S 1 (E.oCore + 2, rB') (E.oCore + 3, rC) :=
    RuzzoATM.DetRunsTo.single hspB (E.H.stepNext_setConst (E.hbCoreAt 2))
  have s3 : E.H.DetRunsTo E.x.length E.S 1 (E.oCore + 3, rC) (E.oCore + 4, rD) :=
    RuzzoATM.DetRunsTo.single hspC (by
      rw [E.H.stepNext_copy (E.hbCoreAt 3)]; dsimp [rD, rC, rB', rA]; rupd; rw [hPLen])
  have s4 : E.H.DetRunsTo E.x.length E.S 1 (E.oCore + 4, rD) (E.oCore + 5, rE) :=
    RuzzoATM.DetRunsTo.single hspD (E.H.stepNext_setConst (E.hbCoreAt 4))
  have hrE4 : rE E.r4 = p.length := by dsimp [rE, rD]; rupd; rw [updateReg_same]
  have hrE3 : rE E.r3 = 0 := by dsimp [rE, rD, rC]; rupd; rw [updateReg_same]
  have hrEPR : rE E.rPRev = encodePath p.reverse := by dsimp [rE, rD, rC, rB', rA]; rupd; rw [hPRev]
  have hfit : 2 ^ rE E.r4 * (rE E.r3 + 1) ≤ 2 ^ E.S := by
    rw [hrE4, hrE3, Nat.zero_add, Nat.mul_one]
    exact Nat.pow_le_pow_right (by omega) (by have := E.hBZ; have := E.hGZ; have := E.hGS; omega)
  have sPeel := peelRevBitsBlock_spec (H := E.H) (n := E.x.length) (S := E.S)
    (Fin.ne_of_val_ne (by dsimp; omega)) (Fin.ne_of_val_ne (by dsimp; omega))
    (Fin.ne_of_val_ne (by dsimp; omega)) (Fin.ne_of_val_ne (by dsimp; omega))
    (Fin.ne_of_val_ne (by dsimp; omega)) (Fin.ne_of_val_ne (by dsimp; omega))
    E.hbPeel rE hspE hfit
  rw [hrE4, hrEPR, hrE3, peelRevVal_encodePath_reverse] at sPeel
  let rF := updateReg (updateReg (updateReg rE E.rTmp 0) E.rPRev (encodePath p.reverse / 2 ^ p.length))
    E.r3 (encodePath p)
  have hspF : Cfg.InSpace E.S (E.oCore + 92, rF) :=
    inSpace_update (inSpace_update (inSpace_update hspE (Nat.two_pow_pos E.S))
      (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (by rw [← hrEPR]; exact hspE E.rPRev)))
      (Nat.lt_of_lt_of_le (encodePath_lt_two_pow p)
        (Nat.pow_le_pow_right (by omega) (by have := E.hBZ; have := E.hGZ; have := E.hGS; omega)))
  have hqb : (ECQuery.path E.x.length g p (regs E.r5)).bitSize ≤ max 3 E.Gv := by
    simp only [ECQuery.bitSize]
    have h1 := bitWidth_le_of_lt_two_pow (by have := E.hGn; have := bitWidth_pos E.x.length; omega) hg_lt
    have h2 := bitWidth_le_of_lt_two_pow (by have := E.hGn; have := bitWidth_pos E.x.length; omega) hh_lt
    have := E.hGn; have := E.hBZ; have := E.hGZ; omega
  have hcm := E.hCallM (.path E.x.length g p (regs E.r5)) rF rfl hqb hspF (by
    intro i hi; unfold queryArity at hi
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · dsimp [rF, rE, rD, rC, rB', rA]; rupd; exact hcl.1
    · dsimp [rF, rE, rD, rC, rB', rA]; rupd; rw [updateReg_same]; rfl
    · dsimp [rF, rE, rD, rC, rB']; rupd; rw [updateReg_same]; rfl
    · dsimp [rF]; rw [updateReg_same]; rfl
    · dsimp [rF, rE, rD]; rupd; rw [updateReg_same]; rfl
    · dsimp [rF, rE, rD, rC, rB', rA]; rupd; rfl
    · dsimp [rF, rE]; rupd; rw [updateReg_same]; rfl)
    (fun i hi hi7 => by dsimp [rF, rE, rD, rC, rB', rA]; rupd; exact hcl.2.2.2 i hi hi7)
  have hl := (((((s0.trans s1).trans s2).trans s3).trans s4).trans sPeel).lift (x := E.x) (t₂ := E.tM)
  have hle : 1 + 1 + 1 + 1 + 1 + (5 * p.length + 2) + E.tM ≤ E.tCallPath := by dsimp [tCallPath]; omega
  exact ⟨E.H.haltsIn_mono (hl.1.mpr hcm.1) hle,
    E.H.spaceBoundedRun_mono_fuel_of_haltsIn (hl.1.mpr hcm.1) (hl.2.1.mpr hcm.2.1) hle,
    (E.H.eval_eq_of_haltsIn (hl.1.mpr hcm.1) hle).trans (hl.2.2.trans hcm.2.2)⟩

private theorem verLeaf (E : EvalEnv) (g : Nat) (p : ConnPath) (k : GateType) (regs : Fin E.H.numRegs → Nat)
    (hcl : E.Clean regs) (hsp : Cfg.InSpace E.S (E.oCore + 16, regs))
    (hAnc : regs E.rAnc = g) (hPRev : regs E.rPRev = encodePath p.reverse) (hPLen : regs E.rPLen = p.length)
    (hpB : p.length ≤ E.B) (hg_lt : g < 2 ^ E.Gv)
    (hr5 : regs E.r5 = (encodeGateType k).1) (hr6 : regs E.r6 = (encodeGateType k).2)
    (hp_lt : (encodeGateType k).2 < 2 ^ E.Gv) :
    E.H.HaltsIn E.x E.tVerLeaf (E.oCore + 16, regs) ∧
    E.H.SpaceBoundedRun E.x E.S E.tVerLeaf (E.oCore + 16, regs) ∧
    (E.H.eval E.x E.tVerLeaf (E.oCore + 16, regs) = true ↔
      ∃ u, (E.F E.x.length).followPath g p = some u ∧ ((E.F E.x.length).gate u).kind = k) := by
  have hR7 := E.hR7
  let tAfter := max (1 + E.tCallPath) E.tCallKind + 1
  have hspG := guessBitsBlock_spec (H := E.H) (S := E.S)
    (Fin.ne_of_val_ne (by dsimp; omega)) (Fin.ne_of_val_ne (by dsimp; omega))
    (Fin.ne_of_val_ne (by dsimp; omega)) (E.hbGuess 16 23 E.r2 (Or.inl ⟨rfl, rfl, rfl⟩))
    E.x regs hsp (by rw [hcl.2.2.1]; have := E.hGS; omega) tAfter
  rw [hcl.2.2.1] at hspG
  have hteq : 4 * E.Gv + 3 + tAfter = E.tVerLeaf := by dsimp [tAfter, tVerLeaf]; omega
  rw [hteq] at hspG
  have hbranch : ∀ v < 2 ^ E.Gv,
      let rV := updateReg (updateReg regs E.r2 v) E.rTmp 0
      E.H.HaltsIn E.x tAfter (E.oCore + 23, rV) ∧
      E.H.SpaceBoundedRun E.x E.S tAfter (E.oCore + 23, rV) ∧
      E.H.eval E.x tAfter (E.oCore + 23, rV) =
        (extendedConnLang E.F E.Z (.path E.x.length g p v) &&
         extendedConnLang E.F E.Z (.gateKind E.x.length v k)) := by
    intro v hv rV
    have hspV : Cfg.InSpace E.S (E.oCore + 23, rV) :=
      inSpace_update (inSpace_update hsp (E.gv_lt_pow hv)) (Nat.two_pow_pos E.S)
    have hclV : E.Clean rV := E.clean_upd E.rTmp 0 (E.clean_upd E.r2 v hcl)
    have hrV2 : rV E.r2 = v := by dsimp [rV]; rupd; rw [updateReg_same]
    have hck := E.callKind k rV hclV hspV (by rwa [hrV2])
      (by dsimp [rV]; rupd; rw [hr5]) (by dsimp [rV]; rupd; rw [hr6]) hp_lt
    rw [hrV2] at hck
    let rV5 := updateReg rV E.r5 v
    have s24 : E.H.DetRunsTo E.x.length E.S 1 (E.oCore + 24, rV) (E.oCore + 0, rV5) :=
      RuzzoATM.DetRunsTo.single hspV (by rw [E.H.stepNext_copy (E.hbCoreAt 24), hrV2])
    have hspV5 : Cfg.InSpace E.S (E.oCore + 0, rV5) := inSpace_update hspV (E.gv_lt_pow hv)
    have hclV5 : E.Clean rV5 := E.clean_upd E.r5 v hclV
    have hcp := E.callPath g p rV5 hclV5 hspV5
      (by dsimp [rV5, rV]; rupd; rw [hAnc]) (by dsimp [rV5, rV]; rupd; rw [hPRev])
      (by dsimp [rV5, rV]; rupd; rw [hPLen]) hpB hg_lt (by dsimp [rV5]; rw [updateReg_same]; exact hv)
    rw [show rV5 E.r5 = v by dsimp [rV5]; rw [updateReg_same]] at hcp
    have hl24 := s24.lift (x := E.x) (t₂ := E.tCallPath)
    have hle1 : 1 + E.tCallPath ≤ max (1 + E.tCallPath) E.tCallKind := le_max_left _ _
    have hle2 : E.tCallKind ≤ max (1 + E.tCallPath) E.tCallKind := le_max_right _ _
    have hstep23 := E.H.stepNext_branchUniv (n := E.x.length) (regs := rV) (E.hbCoreAt 23)
    refine ⟨(E.H.step_univ hstep23).1.mpr
      ⟨E.H.haltsIn_mono (hl24.1.mpr hcp.1) hle1, E.H.haltsIn_mono hck.1 hle2⟩, ?_, ?_⟩
    · rw [RuzzoATM.SpaceBoundedRun, hstep23]
      exact ⟨hspV, E.H.spaceBoundedRun_mono_fuel_of_haltsIn (hl24.1.mpr hcp.1) (hl24.2.1.mpr hcp.2.1) hle1,
        E.H.spaceBoundedRun_mono_fuel_of_haltsIn hck.1 hck.2.1 hle2⟩
    · rw [(E.H.step_univ hstep23).2, E.H.eval_eq_of_haltsIn (hl24.1.mpr hcp.1) hle1, hl24.2.2, hcp.2.2,
        E.H.eval_eq_of_haltsIn hck.1 hle2, hck.2.2]
  refine ⟨hspG.1.mpr (fun v hv => (hbranch v hv).1),
    hspG.2.1.mpr (fun v hv => (hbranch v hv).2.1), ?_⟩
  rw [hspG.2.2]
  constructor
  · rintro ⟨v, hv, hev⟩
    rw [(hbranch v hv).2.2, Bool.and_eq_true] at hev
    rcases hev with ⟨h1, h2⟩
    unfold extendedConnLang at h1 h2
    simp only [decide_eq_true_eq] at h1 h2
    cases hf : (E.F E.x.length).followPath g p with
    | none => rw [hf] at h1; simp at h1
    | some u =>
      rw [hf] at h1
      have huv : u = v := by simpa using h1.2
      rw [← huv] at h2
      exact ⟨u, rfl, h2.2⟩
  · rintro ⟨u, hf, hkind⟩
    have hu_lt : u < (E.F E.x.length).size := ((E.F E.x.length).followPath_lt_size hf).2
    have hu_pow : u < 2 ^ E.Gv := E.u_lt_pow hf
    refine ⟨u, hu_pow, ?_⟩
    rw [(hbranch u hu_pow).2.2, Bool.and_eq_true]
    unfold extendedConnLang
    simp [hf, hu_lt, hkind, le_trans hpB E.hBZ]

private theorem evalLeaf (E : EvalEnv) (g : Nat) (p : ConnPath) (pol : Bool) (regs : Fin E.H.numRegs → Nat)
    (hcl : E.Clean regs) (hsp : Cfg.InSpace E.S (E.oCore + 52, regs))
    (hAnc : regs E.rAnc = g) (hPRev : regs E.rPRev = encodePath p.reverse) (hPLen : regs E.rPLen = p.length)
    (hpB : p.length ≤ E.B) (hPol : regs E.rPol = (if pol then 0 else 1)) (hg_lt : g < 2 ^ E.Gv) :
    E.H.HaltsIn E.x E.tLeaf (E.oCore + 52, regs) ∧
    E.H.SpaceBoundedRun E.x E.S E.tLeaf (E.oCore + 52, regs) ∧
    (E.H.eval E.x E.tLeaf (E.oCore + 52, regs) = true ↔
      ∃ u, (E.F E.x.length).followPath g p = some u ∧
        (((E.F E.x.length).gate u).kind = .constFalse ∨ ((E.F E.x.length).gate u).kind = .constTrue ∨
          ∃ i, ((E.F E.x.length).gate u).kind = .input i) ∧
        ((E.F E.x.length).evalGate (wordToVec E.x) u == pol) = true) := by
  have hR7 := E.hR7
  have p25 : E.H.prog[E.oCore + 25]? = some .accept := E.hbCoreAt 25
  have p26 : E.H.prog[E.oCore + 26]? = some .reject := E.hbCoreAt 26
  have p27 : E.H.prog[E.oCore + 27]? = some (.branchZero E.rPol (E.oCore + 26) (E.oCore + 25)) := E.hbCoreAt 27
  have p28 : E.H.prog[E.oCore + 28]? = some (.branchZero E.rPol (E.oCore + 25) (E.oCore + 26)) := E.hbCoreAt 28
  have p29 : E.H.prog[E.oCore + 29]? = some (.checkInputBit E.r6 true false) := E.hbCoreAt 29
  have p30 : E.H.prog[E.oCore + 30]? = some (.checkInputBit E.r6 false true) := E.hbCoreAt 30
  have p71 : E.H.prog[E.oCore + 71]? = some (.branchZero E.rPol (E.oCore + 29) (E.oCore + 30)) := E.hbCoreAt 71
  -- Shared constant-leaf helper (`b = false` at 56/27, `b = true` at 59/28)
  have hConstLeaf : ∀ (b : Bool) (pc0 pcEv : Nat) (k : GateType),
      (b = false ∧ pc0 = E.oCore + 56 ∧ pcEv = E.oCore + 27 ∧ k = .constFalse) ∨
      (b = true ∧ pc0 = E.oCore + 59 ∧ pcEv = E.oCore + 28 ∧ k = .constTrue) →
      E.H.HaltsIn E.x (3 + E.tVerLeaf) (pc0, regs) ∧
      E.H.SpaceBoundedRun E.x E.S (3 + E.tVerLeaf) (pc0, regs) ∧
      (E.H.eval E.x (3 + E.tVerLeaf) (pc0, regs) = true ↔
        (∃ u, (E.F E.x.length).followPath g p = some u ∧ ((E.F E.x.length).gate u).kind = k) ∧
        (b == pol) = true) := by
    intro b pc0 pcEv k hspec
    let rA := updateReg regs E.r5 (if b then 1 else 0)
    let rC := updateReg rA E.r6 0
    have hspA : Cfg.InSpace E.S (pc0 + 1, rA) := inSpace_update hsp (E.lit_lt (by cases b <;> dsimp <;> omega))
    have hspC : Cfg.InSpace E.S (pc0 + 2, rC) := inSpace_update hspA (Nat.two_pow_pos E.S)
    have hclC : E.Clean rC :=
      E.clean_upd E.r6 0 (E.clean_upd E.r5 _ hcl)
    have hpolC : rC E.rPol = (if pol then 0 else 1) := by
      dsimp [rC, rA]; rupd; rw [hPol]
    have hvl := E.verLeaf g p k rC hclC hspC
      (by dsimp [rC, rA]; rupd; rw [hAnc])
      (by dsimp [rC, rA]; rupd; rw [hPRev])
      (by dsimp [rC, rA]; rupd; rw [hPLen])
      hpB hg_lt
      (by dsimp [rC, rA]; rupd; rw [updateReg_same]
          rcases hspec with ⟨rfl, _, _, rfl⟩ | ⟨rfl, _, _, rfl⟩ <;> rfl)
      (by dsimp [rC]; rw [updateReg_same]; rcases hspec with ⟨rfl, _, _, rfl⟩ | ⟨rfl, _, _, rfl⟩ <;> rfl)
      (by rcases hspec with ⟨rfl, _, _, rfl⟩ | ⟨rfl, _, _, rfl⟩ <;> exact Nat.two_pow_pos E.Gv)
    have hAcc : ∀ pc, E.H.prog[pc]? = some .accept →
        E.H.HaltsIn E.x 1 (pc, rC) ∧ E.H.SpaceBoundedRun E.x E.S 1 (pc, rC) ∧ E.H.eval E.x 1 (pc, rC) = true :=
      fun _ h => let ha := E.H.stepNext_accept (n := E.x.length) (regs := rC) h
        ⟨by simp [RuzzoATM.HaltsIn, ha], by simp [RuzzoATM.SpaceBoundedRun, ha]; exact hspC,
         by simp [RuzzoATM.eval, ha]⟩
    have hRej : ∀ pc, E.H.prog[pc]? = some .reject →
        E.H.HaltsIn E.x 1 (pc, rC) ∧ E.H.SpaceBoundedRun E.x E.S 1 (pc, rC) ∧ E.H.eval E.x 1 (pc, rC) = false :=
      fun _ h => let hr := E.H.stepNext_reject (n := E.x.length) (regs := rC) h
        ⟨by simp [RuzzoATM.HaltsIn, hr], by simp [RuzzoATM.SpaceBoundedRun, hr]; exact hspC,
         by simp [RuzzoATM.eval, hr]⟩
    have hev2 : E.H.HaltsIn E.x 2 (pcEv, rC) ∧ E.H.SpaceBoundedRun E.x E.S 2 (pcEv, rC) ∧
        E.H.eval E.x 2 (pcEv, rC) = (b == pol) := by
      rcases hspec with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;> cases pol
      · have sEv := RuzzoATM.DetRunsTo.single (n := E.x.length) (inSpace_pc hspC)
          (by rw [E.H.stepNext_branchZero p27, hpolC])
        have hlEv := sEv.lift (x := E.x) (t₂ := 1); rw [hlEv.1, hlEv.2.1, hlEv.2.2]; exact hAcc _ p25
      · have sEv := RuzzoATM.DetRunsTo.single (n := E.x.length) (inSpace_pc hspC)
          (by rw [E.H.stepNext_branchZero p27, hpolC])
        have hlEv := sEv.lift (x := E.x) (t₂ := 1); rw [hlEv.1, hlEv.2.1, hlEv.2.2]; exact hRej _ p26
      · have sEv := RuzzoATM.DetRunsTo.single (n := E.x.length) (inSpace_pc hspC)
          (by rw [E.H.stepNext_branchZero p28, hpolC])
        have hlEv := sEv.lift (x := E.x) (t₂ := 1); rw [hlEv.1, hlEv.2.1, hlEv.2.2]; exact hRej _ p26
      · have sEv := RuzzoATM.DetRunsTo.single (n := E.x.length) (inSpace_pc hspC)
          (by rw [E.H.stepNext_branchZero p28, hpolC])
        have hlEv := sEv.lift (x := E.x) (t₂ := 1); rw [hlEv.1, hlEv.2.1, hlEv.2.2]; exact hAcc _ p25
    have h2le : 2 ≤ E.tVerLeaf := by dsimp [tVerLeaf]; omega
    have hstep01 : E.H.prog[pc0]? = some (.setConst E.r5 (if b then 1 else 0) (pc0 + 1)) ∧
        E.H.prog[pc0 + 1]? = some (.setConst E.r6 0 (pc0 + 2)) ∧
        E.H.prog[pc0 + 2]? = some (.branchUniv (E.oCore + 16) pcEv) := by
      rcases hspec with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
      · exact ⟨E.hbCoreAt 56, E.hbCoreAt 57, E.hbCoreAt 58⟩
      · exact ⟨E.hbCoreAt 59, E.hbCoreAt 60, E.hbCoreAt 61⟩
    have hl01 := ((RuzzoATM.DetRunsTo.single (n := E.x.length) (inSpace_pc hsp)
      (E.H.stepNext_setConst hstep01.1)).trans
      (RuzzoATM.DetRunsTo.single (inSpace_pc hspA) (E.H.stepNext_setConst hstep01.2.1))).lift
      (x := E.x) (t₂ := E.tVerLeaf + 1)
    have hst := E.H.stepNext_branchUniv (n := E.x.length) (regs := rC) hstep01.2.2
    have h3 : 3 + E.tVerLeaf = 1 + 1 + (E.tVerLeaf + 1) := by omega
    rw [h3, hl01.1, hl01.2.1, hl01.2.2]
    change E.H.HaltsIn E.x (E.tVerLeaf + 1) (pc0 + 2, rC) ∧
      E.H.SpaceBoundedRun E.x E.S (E.tVerLeaf + 1) (pc0 + 2, rC) ∧
      (E.H.eval E.x (E.tVerLeaf + 1) (pc0 + 2, rC) = true ↔ _)
    refine ⟨(E.H.step_univ hst).1.mpr ⟨hvl.1, E.H.haltsIn_mono hev2.1 h2le⟩, ?_, ?_⟩
    · rw [RuzzoATM.SpaceBoundedRun, hst]
      exact ⟨hspC, hvl.2.1, E.H.spaceBoundedRun_mono_fuel_of_haltsIn hev2.1 hev2.2.1 h2le⟩
    · rw [(E.H.step_univ hst).2, E.H.eval_eq_of_haltsIn hev2.1 h2le, hev2.2.2, Bool.and_eq_true, hvl.2.2]
  have hF0 := hConstLeaf false (E.oCore + 56) (E.oCore + 27) .constFalse (Or.inl ⟨rfl, rfl, rfl, rfl⟩)
  have hT1 := hConstLeaf true (E.oCore + 59) (E.oCore + 28) .constTrue (Or.inr ⟨rfl, rfl, rfl, rfl⟩)
  -- Input leaf branch at `oCore + 62`
  let tIn := 5 + 4 * E.Gv + E.tVerLeaf
  have hIn : E.H.HaltsIn E.x tIn (E.oCore + 62, regs) ∧
      E.H.SpaceBoundedRun E.x E.S tIn (E.oCore + 62, regs) ∧
      (E.H.eval E.x tIn (E.oCore + 62, regs) = true ↔
        ∃ i < 2 ^ E.Gv, (∃ u, (E.F E.x.length).followPath g p = some u ∧ ((E.F E.x.length).gate u).kind = .input i) ∧
          ((if h : i < E.x.length then wordToVec E.x ⟨i, h⟩ else false) == pol) = true) := by
    let r5' := updateReg regs E.r5 5
    have s62 : E.H.DetRunsTo E.x.length E.S 1 (E.oCore + 62, regs) (E.oCore + 63, r5') :=
      RuzzoATM.DetRunsTo.single hsp (E.H.stepNext_setConst (E.hbCoreAt 62))
    have hsp63 : Cfg.InSpace E.S (E.oCore + 63, r5') := inSpace_update hsp (E.lit_lt (by omega))
    have hcl63 : E.Clean r5' := E.clean_upd E.r5 5 hcl
    have hG6 := guessBitsBlock_spec (H := E.H) (S := E.S)
      (Fin.ne_of_val_ne (by dsimp; omega)) (Fin.ne_of_val_ne (by dsimp; omega))
      (Fin.ne_of_val_ne (by dsimp; omega)) (E.hbGuess 63 70 E.r6 (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)))
      E.x r5' hsp63 (by rw [hcl63.2.2.1]; have := E.hGS; omega) (E.tVerLeaf + 1)
    rw [hcl63.2.2.1] at hG6
    have hbr6 : ∀ i < 2 ^ E.Gv,
        let rI := updateReg (updateReg r5' E.r6 i) E.rTmp 0
        E.H.HaltsIn E.x (E.tVerLeaf + 1) (E.oCore + 70, rI) ∧
        E.H.SpaceBoundedRun E.x E.S (E.tVerLeaf + 1) (E.oCore + 70, rI) ∧
        (E.H.eval E.x (E.tVerLeaf + 1) (E.oCore + 70, rI) = true ↔
          (∃ u, (E.F E.x.length).followPath g p = some u ∧ ((E.F E.x.length).gate u).kind = .input i) ∧
          ((if h : i < E.x.length then wordToVec E.x ⟨i, h⟩ else false) == pol) = true) := by
      intro i hi rI
      have hspI : Cfg.InSpace E.S (E.oCore + 70, rI) :=
        inSpace_update (inSpace_update hsp63 (E.gv_lt_pow hi)) (Nat.two_pow_pos E.S)
      have hclI : E.Clean rI := E.clean_upd E.rTmp 0 (E.clean_upd E.r6 i hcl63)
      have hrI6 : rI E.r6 = i := by dsimp [rI]; rupd; rw [updateReg_same]
      have hrIpol : rI E.rPol = (if pol then 0 else 1) := by dsimp [rI, r5']; rupd; rw [hPol]
      have hvl := E.verLeaf g p (.input i) rI hclI hspI
        (by dsimp [rI, r5']; rupd; rw [hAnc]) (by dsimp [rI, r5']; rupd; rw [hPRev])
        (by dsimp [rI, r5']; rupd; rw [hPLen]) hpB hg_lt
        (by dsimp [rI, r5']; rupd; rw [updateReg_same]; rfl) hrI6 hi
      have hbit : E.H.HaltsIn E.x 2 (E.oCore + 71, rI) ∧ E.H.SpaceBoundedRun E.x E.S 2 (E.oCore + 71, rI) ∧
          E.H.eval E.x 2 (E.oCore + 71, rI) =
            ((if h : i < E.x.length then wordToVec E.x ⟨i, h⟩ else false) == pol) := by
        have hrun : ∀ pc, E.H.prog[pc]? = some (.checkInputBit E.r6 pol (!pol)) →
            E.H.DetRunsTo E.x.length E.S 1 (E.oCore + 71, rI) (pc, rI) →
            E.H.HaltsIn E.x 2 (E.oCore + 71, rI) ∧ E.H.SpaceBoundedRun E.x E.S 2 (E.oCore + 71, rI) ∧
            E.H.eval E.x 2 (E.oCore + 71, rI) =
              ((if h : i < E.x.length then wordToVec E.x ⟨i, h⟩ else false) == pol) := by
          intro pc hpc s71
          have hl71 := s71.lift (x := E.x) (t₂ := 1)
          have hck := E.H.stepNext_checkInputBit (n := E.x.length) (regs := rI) hpc
          rw [hl71.1, hl71.2.1, hl71.2.2]
          refine ⟨by simp [RuzzoATM.HaltsIn, hck], by simp [RuzzoATM.SpaceBoundedRun, hck]; exact hspI, ?_⟩
          simp only [RuzzoATM.eval, hck, hrI6]
          split_ifs with hlt <;> [cases hxi : E.x[i] <;> simp [wordToVec, hxi]; cases pol <;> rfl]
        cases pol
        · exact hrun _ p30 (RuzzoATM.DetRunsTo.single hspI (by rw [E.H.stepNext_branchZero p71, hrIpol]; simp))
        · exact hrun _ p29 (RuzzoATM.DetRunsTo.single hspI (by rw [E.H.stepNext_branchZero p71, hrIpol]; simp))
      have h2le : 2 ≤ E.tVerLeaf := by dsimp [tVerLeaf]; omega
      have hst70 := E.H.stepNext_branchUniv (n := E.x.length) (regs := rI) (E.hbCoreAt 70)
      refine ⟨(E.H.step_univ hst70).1.mpr ⟨hvl.1, E.H.haltsIn_mono hbit.1 h2le⟩, ?_, ?_⟩
      · simp only [RuzzoATM.SpaceBoundedRun, hst70]
        exact ⟨hspI, hvl.2.1, E.H.spaceBoundedRun_mono_fuel_of_haltsIn hbit.1 hbit.2.1 h2le⟩
      · rw [(E.H.step_univ hst70).2, E.H.eval_eq_of_haltsIn hbit.1 h2le, hbit.2.2, Bool.and_eq_true, hvl.2.2]
    have hl62 := s62.lift (x := E.x) (t₂ := 4 * E.Gv + 3 + (E.tVerLeaf + 1))
    have hteq : tIn = 1 + (4 * E.Gv + 3 + (E.tVerLeaf + 1)) := by dsimp [tIn]; omega
    rw [hteq, hl62.1, hl62.2.1, hl62.2.2]
    refine ⟨hG6.1.mpr (fun i hi => (hbr6 i hi).1), hG6.2.1.mpr (fun i hi => (hbr6 i hi).2.1), ?_⟩
    rw [hG6.2.2]
    exact ⟨fun ⟨i, hi, hev⟩ => ⟨i, hi, (hbr6 i hi).2.2.mp hev⟩,
      fun ⟨i, hi, h⟩ => ⟨i, hi, (hbr6 i hi).2.2.mpr h⟩⟩
  -- Combine `oCore + 53` (constFalse/constTrue) and `oCore + 52` (const/input)
  have hst53 := E.H.stepNext_branchExist (n := E.x.length) (regs := regs) (E.hbCoreAt 53)
  have hst52 := E.H.stepNext_branchExist (n := E.x.length) (regs := regs) (E.hbCoreAt 52)
  have hleC : 3 + E.tVerLeaf + 1 ≤ E.tLeaf - 1 := by dsimp [tLeaf]; omega
  have hleI : tIn ≤ E.tLeaf - 1 := by dsimp [tLeaf, tIn]; omega
  have h53_h : E.H.HaltsIn E.x (3 + E.tVerLeaf + 1) (E.oCore + 53, regs) :=
    (E.H.step_exist hst53).1.mpr ⟨hF0.1, hT1.1⟩
  have h53_s : E.H.SpaceBoundedRun E.x E.S (3 + E.tVerLeaf + 1) (E.oCore + 53, regs) := by
    simp only [RuzzoATM.SpaceBoundedRun, hst53]; exact ⟨hsp, hF0.2.1, hT1.2.1⟩
  have hLeaf_eq : E.tLeaf = (E.tLeaf - 1) + 1 := by dsimp [tLeaf]; omega
  rw [hLeaf_eq]
  refine ⟨(E.H.step_exist hst52).1.mpr ⟨E.H.haltsIn_mono h53_h hleC, E.H.haltsIn_mono hIn.1 hleI⟩, ?_, ?_⟩
  · simp only [RuzzoATM.SpaceBoundedRun, hst52]
    exact ⟨hsp, E.H.spaceBoundedRun_mono_fuel_of_haltsIn h53_h h53_s hleC,
      E.H.spaceBoundedRun_mono_fuel_of_haltsIn hIn.1 hIn.2.1 hleI⟩
  · rw [(E.H.step_exist hst52).2, Bool.or_eq_true, E.H.eval_eq_of_haltsIn h53_h hleC,
      E.H.eval_eq_of_haltsIn hIn.1 hleI, (E.H.step_exist hst53).2, Bool.or_eq_true,
      hF0.2.2, hT1.2.2, hIn.2.2]
    constructor
    · rintro ((⟨⟨u, hf, hk⟩, hev⟩ | ⟨⟨u, hf, hk⟩, hev⟩) | ⟨i, _, ⟨u, hf, hk⟩, hev⟩)
      · have hu_lt := ((E.F E.x.length).followPath_lt_size hf).2
        exact ⟨u, hf, Or.inl hk, by rwa [(E.F E.x.length).evalGate_constFalse (wordToVec E.x) hu_lt hk]⟩
      · have hu_lt := ((E.F E.x.length).followPath_lt_size hf).2
        exact ⟨u, hf, Or.inr (Or.inl hk), by rwa [(E.F E.x.length).evalGate_constTrue (wordToVec E.x) hu_lt hk]⟩
      · have hu_lt := ((E.F E.x.length).followPath_lt_size hf).2
        refine ⟨u, hf, Or.inr (Or.inr ⟨i, hk⟩), ?_⟩
        by_cases hlt : i < E.x.length
        · rw [(E.F E.x.length).evalGate_input (wordToVec E.x) hu_lt hk hlt]
          simpa [hlt] using hev
        · rw [RuzzoCircuit.evalGate]; simp only [hu_lt, hk, hlt, ↓reduceDIte]
          simpa [hlt] using hev
    · rintro ⟨u, hf, hkind, hev⟩
      have hu_lt := ((E.F E.x.length).followPath_lt_size hf).2
      rcases hkind with hk | hk | ⟨i, hk⟩
      · left; left
        exact ⟨⟨u, hf, hk⟩, by rwa [(E.F E.x.length).evalGate_constFalse (wordToVec E.x) hu_lt hk] at hev⟩
      · left; right
        exact ⟨⟨u, hf, hk⟩, by rwa [(E.F E.x.length).evalGate_constTrue (wordToVec E.x) hu_lt hk] at hev⟩
      · right
        have hi_lt : i < E.x.length := by
          have ha := (E.F E.x.length).acyclic u hu_lt; rw [hk] at ha; exact ha
        have hi_pow : i < 2 ^ E.Gv :=
          Nat.lt_of_lt_of_le (Nat.lt_trans hi_lt (lt_two_pow_bitWidth E.x.length))
            (Nat.pow_le_pow_right (by omega) E.hGn)
        refine ⟨i, hi_pow, ⟨u, hf, hk⟩, ?_⟩
        rw [(E.F E.x.length).evalGate_input (wordToVec E.x) hu_lt hk hi_lt] at hev
        simpa [hi_lt] using hev

private theorem evalLoop_zero (E : EvalEnv) (g : Nat) (p : ConnPath) (pol : Bool)
    (regs : Fin E.H.numRegs → Nat) (hcl : E.Clean regs) (hsp : Cfg.InSpace E.S (E.oCore + 51, regs))
    (hAnc : regs E.rAnc = g) (hPRev : regs E.rPRev = encodePath p.reverse) (hPLen : regs E.rPLen = p.length)
    (hpB : p.length < E.B) (hPol : regs E.rPol = (if pol then 0 else 1))
    (hRemD : regs E.rRemD = 0) (hg_lt : g < 2 ^ E.Gv) :
    E.H.HaltsIn E.x (E.budget 0 p.length) (E.oCore + 51, regs) ∧
    E.H.SpaceBoundedRun E.x E.S (E.budget 0 p.length) (E.oCore + 51, regs) ∧
    (∀ u, (E.F E.x.length).followPath g p = some u → (E.F E.x.length).gateDepth u ≤ 0 →
      E.H.eval E.x (E.budget 0 p.length) (E.oCore + 51, regs) =
        ((E.F E.x.length).evalGate (wordToVec E.x) u == pol)) ∧
    ((E.F E.x.length).followPath g p = none →
      E.H.eval E.x (E.budget 0 p.length) (E.oCore + 51, regs) = false) := by
  have hR7 := E.hR7
  have hL := E.evalLeaf g p pol regs hcl hsp hAnc hPRev hPLen (le_of_lt hpB) hPol hg_lt
  have hIntZ : ∀ (k : GateType) (pc0 pcC : Nat),
      E.H.prog[pc0]? = some (.setConst E.r5 (encodeGateType k).1 (pc0 + 1)) →
      E.H.prog[pc0 + 1]? = some (.setConst E.r6 0 (pc0 + 2)) →
      E.H.prog[pc0 + 2]? = some (.branchUniv (E.oCore + 16) pcC) →
      E.H.prog[pcC]? = some (.branchZero E.rRemD (E.oCore + 26) (pcC + 1)) →
      (encodeGateType k).2 = 0 → (encodeGateType k).1 ≤ 6 →
      E.H.HaltsIn E.x (3 + E.tVerLeaf) (pc0, regs) ∧
      E.H.SpaceBoundedRun E.x E.S (3 + E.tVerLeaf) (pc0, regs) ∧
      E.H.eval E.x (3 + E.tVerLeaf) (pc0, regs) = false := by
    intro k pc0 pcC hp0 hp1 hp2 hpC hk2 hk1
    let rA := updateReg regs E.r5 (encodeGateType k).1
    let rB' := updateReg rA E.r6 0
    have hspA : Cfg.InSpace E.S (pc0 + 1, rA) := inSpace_update hsp (E.lit_lt hk1)
    have hspB : Cfg.InSpace E.S (pc0 + 2, rB') := inSpace_update hspA (Nat.two_pow_pos E.S)
    have hclB : E.Clean rB' := E.clean_upd E.r6 0 (E.clean_upd E.r5 _ hcl)
    have hvl := E.verLeaf g p k rB' hclB hspB
      (by dsimp [rB', rA]; rupd; rw [hAnc]) (by dsimp [rB', rA]; rupd; rw [hPRev])
      (by dsimp [rB', rA]; rupd; rw [hPLen]) (le_of_lt hpB) hg_lt
      (by dsimp [rB', rA]; rupd; rw [updateReg_same])
      (by dsimp [rB']; rw [updateReg_same, hk2]) (by rw [hk2]; exact Nat.two_pow_pos E.Gv)
    have sC : E.H.DetRunsTo E.x.length E.S 1 (pcC, rB') (E.oCore + 26, rB') :=
      RuzzoATM.DetRunsTo.single hspB (by
        rw [E.H.stepNext_branchZero hpC]
        have : rB' E.rRemD = 0 := by dsimp [rB', rA]; rupd; rw [hRemD]
        rw [this]; simp)
    have hrej : E.H.HaltsIn E.x 2 (pcC, rB') ∧ E.H.SpaceBoundedRun E.x E.S 2 (pcC, rB') ∧
        E.H.eval E.x 2 (pcC, rB') = false := by
      have hlC := sC.lift (x := E.x) (t₂ := 1)
      have hrj := E.H.stepNext_reject (n := E.x.length) (regs := rB') (E.hbCoreAt 26)
      rw [hlC.1, hlC.2.1, hlC.2.2]
      exact ⟨by simp [RuzzoATM.HaltsIn, hrj], by simp [RuzzoATM.SpaceBoundedRun, hrj]; exact hspB,
        by simp [RuzzoATM.eval, hrj]⟩
    have h2le : 2 ≤ E.tVerLeaf := by dsimp [tVerLeaf]; omega
    have hl01 := ((RuzzoATM.DetRunsTo.single (n := E.x.length) (inSpace_pc hsp)
      (E.H.stepNext_setConst hp0)).trans
      (RuzzoATM.DetRunsTo.single (inSpace_pc hspA) (E.H.stepNext_setConst hp1))).lift
      (x := E.x) (t₂ := E.tVerLeaf + 1)
    have hst2 := E.H.stepNext_branchUniv (n := E.x.length) (regs := rB') hp2
    have h3 : 3 + E.tVerLeaf = 1 + 1 + (E.tVerLeaf + 1) := by omega
    rw [h3, hl01.1, hl01.2.1, hl01.2.2]
    refine ⟨(E.H.step_univ hst2).1.mpr ⟨hvl.1, E.H.haltsIn_mono hrej.1 h2le⟩, ?_, ?_⟩
    · rw [RuzzoATM.SpaceBoundedRun, hst2]
      exact ⟨hspB, hvl.2.1, E.H.spaceBoundedRun_mono_fuel_of_haltsIn hrej.1 hrej.2.1 h2le⟩
    · rw [(E.H.step_univ hst2).2, E.H.eval_eq_of_haltsIn hrej.1 h2le, hrej.2.2, Bool.and_false]
  have hNot := hIntZ .notGate (E.oCore + 72) (E.oCore + 75)
    (E.hbCoreAt 72) (E.hbCoreAt 73) (E.hbCoreAt 74) (E.hbCoreAt 75) rfl (by decide)
  have hAnd := hIntZ .andGate (E.oCore + 80) (E.oCore + 83)
    (E.hbCoreAt 80) (E.hbCoreAt 81) (E.hbCoreAt 82) (E.hbCoreAt 83) rfl (by decide)
  have hOr := hIntZ .orGate (E.oCore + 86) (E.oCore + 89)
    (E.hbCoreAt 86) (E.hbCoreAt 87) (E.hbCoreAt 88) (E.hbCoreAt 89) rfl (by decide)
  have hst51 := E.H.stepNext_branchExist (n := E.x.length) (regs := regs) (E.hbCoreAt 51)
  have hst54 := E.H.stepNext_branchExist (n := E.x.length) (regs := regs) (E.hbCoreAt 54)
  have hst55 := E.H.stepNext_branchExist (n := E.x.length) (regs := regs) (E.hbCoreAt 55)
  let t1 := E.budget 0 p.length - 1
  have ht1 : E.budget 0 p.length = t1 + 1 := by clear * -; dsimp [budget, t1, tBlk]; omega
  have hleL : E.tLeaf ≤ t1 := by clear * -; dsimp [budget, t1, tBlk]; omega
  have hleI : 3 + E.tVerLeaf ≤ t1 - 2 := by clear * -; dsimp [budget, t1, tLeaf, tBlk]; omega
  have ht12 : t1 = (t1 - 2 + 1) + 1 := by clear * -; dsimp [budget, t1, tLeaf, tBlk]; omega
  have h55h : E.H.HaltsIn E.x (t1 - 2 + 1) (E.oCore + 55, regs) :=
    (E.H.step_exist hst55).1.mpr ⟨E.H.haltsIn_mono hAnd.1 hleI, E.H.haltsIn_mono hOr.1 hleI⟩
  have h55s : E.H.SpaceBoundedRun E.x E.S (t1 - 2 + 1) (E.oCore + 55, regs) := by
    simp only [RuzzoATM.SpaceBoundedRun, hst55]
    exact ⟨hsp, E.H.spaceBoundedRun_mono_fuel_of_haltsIn hAnd.1 hAnd.2.1 hleI,
      E.H.spaceBoundedRun_mono_fuel_of_haltsIn hOr.1 hOr.2.1 hleI⟩
  have h55e : E.H.eval E.x (t1 - 2 + 1) (E.oCore + 55, regs) = false := by
    rw [(E.H.step_exist hst55).2, E.H.eval_eq_of_haltsIn hAnd.1 hleI, hAnd.2.2,
      E.H.eval_eq_of_haltsIn hOr.1 hleI, hOr.2.2]; rfl
  have h54h : E.H.HaltsIn E.x t1 (E.oCore + 54, regs) := by
    rw [ht12]; exact (E.H.step_exist hst54).1.mpr ⟨h55h, E.H.haltsIn_mono hNot.1 (Nat.le_trans hleI (Nat.le_succ _))⟩
  have h54s : E.H.SpaceBoundedRun E.x E.S t1 (E.oCore + 54, regs) := by
    rw [ht12, RuzzoATM.SpaceBoundedRun, hst54]
    exact ⟨hsp, h55s, E.H.spaceBoundedRun_mono_fuel_of_haltsIn hNot.1 hNot.2.1 (Nat.le_trans hleI (Nat.le_succ _))⟩
  have h54e : E.H.eval E.x t1 (E.oCore + 54, regs) = false := by
    rw [ht12, (E.H.step_exist hst54).2, h55e,
      E.H.eval_eq_of_haltsIn hNot.1 (Nat.le_trans hleI (Nat.le_succ _)), hNot.2.2]; rfl
  rw [ht1]
  refine ⟨(E.H.step_exist hst51).1.mpr ⟨E.H.haltsIn_mono hL.1 hleL, h54h⟩, ?_, ?_, ?_⟩
  · simp only [RuzzoATM.SpaceBoundedRun, hst51]
    exact ⟨hsp, E.H.spaceBoundedRun_mono_fuel_of_haltsIn hL.1 hL.2.1 hleL, h54s⟩
  · intro u hf hd0
    rw [(E.H.step_exist hst51).2, h54e, Bool.or_false, E.H.eval_eq_of_haltsIn hL.1 hleL]
    have hu_lt := ((E.F E.x.length).followPath_lt_size hf).2
    have hleafK : ((E.F E.x.length).gate u).kind = .constFalse ∨
        ((E.F E.x.length).gate u).kind = .constTrue ∨
        ∃ i, ((E.F E.x.length).gate u).kind = .input i := by
      cases hk : ((E.F E.x.length).gate u).kind with
      | constFalse => exact Or.inl rfl
      | constTrue => exact Or.inr (Or.inl rfl)
      | input i => exact Or.inr (Or.inr ⟨i, rfl⟩)
      | notGate => have := (E.F E.x.length).gateDepth_not hu_lt hk; omega
      | andGate => have := (E.F E.x.length).gateDepth_and hu_lt hk; omega
      | orGate => have := (E.F E.x.length).gateDepth_or hu_lt hk; omega
    cases hwant : ((E.F E.x.length).evalGate (wordToVec E.x) u == pol)
    · cases hres : E.H.eval E.x E.tLeaf (E.oCore + 52, regs) with
      | false => rfl
      | true =>
        obtain ⟨u', hf', _, hev⟩ := hL.2.2.mp hres
        rw [hf] at hf'; cases hf'; rw [hwant] at hev; cases hev
    · exact hL.2.2.mpr ⟨u, hf, hleafK, hwant⟩
  · intro hnone
    rw [(E.H.step_exist hst51).2, h54e, Bool.or_false, E.H.eval_eq_of_haltsIn hL.1 hleL]
    cases hres : E.H.eval E.x E.tLeaf (E.oCore + 52, regs) with
    | false => rfl
    | true => obtain ⟨u, hf, _, _⟩ := hL.2.2.mp hres; rw [hnone] at hf; cases hf

private theorem evalLoop_decRemD (E : EvalEnv) (d : Nat) (rB' : Fin E.H.numRegs → Nat) (pcC : Nat)
    (hspB : Cfg.InSpace E.S (pcC, rB')) (hrD : rB' E.rRemD = d + 1)
    (hpC : E.H.prog[pcC]? = some (.branchZero E.rRemD (E.oCore + 26) (pcC + 1)))
    (hpD : E.H.prog[pcC + 1]? = some (.dec E.rRemD (pcC + 2))) :
    E.H.DetRunsTo E.x.length E.S 2 (pcC, rB') (pcC + 2, updateReg rB' E.rRemD d) ∧
    Cfg.InSpace E.S (pcC + 2, updateReg rB' E.rRemD d) := by
  have s1 : E.H.DetRunsTo E.x.length E.S 1 (pcC, rB') (pcC + 1, rB') :=
    RuzzoATM.DetRunsTo.single hspB (by rw [E.H.stepNext_branchZero hpC, hrD]; simp)
  have s2 : E.H.DetRunsTo E.x.length E.S 1 (pcC + 1, rB') (pcC + 2, updateReg rB' E.rRemD d) :=
    RuzzoATM.DetRunsTo.single hspB (by rw [E.H.stepNext_dec hpD, hrD, Nat.add_sub_cancel])
  exact ⟨s1.trans s2, inSpace_update hspB (by have h : rB' E.rRemD < 2 ^ E.S := hspB E.rRemD; rw [hrD] at h; omega)⟩

private theorem evalLoop_intWrap (E : EvalEnv) (d g : Nat) (p : ConnPath) (pol : Bool)
    (regs : Fin E.H.numRegs → Nat) (hcl : E.Clean regs) (hsp : Cfg.InSpace E.S (E.oCore + 51, regs))
    (hAnc : regs E.rAnc = g) (hPRev : regs E.rPRev = encodePath p.reverse) (hPLen : regs E.rPLen = p.length)
    (hpB : p.length < E.B) (hg_lt : g < 2 ^ E.Gv)
    (k : GateType) (pc0 pcCont : Nat)
    (hp0 : E.H.prog[pc0]? = some (.setConst E.r5 (encodeGateType k).1 (pc0 + 1)))
    (hp1 : E.H.prog[pc0 + 1]? = some (.setConst E.r6 0 (pc0 + 2)))
    (hp2 : E.H.prog[pc0 + 2]? = some (.branchUniv (E.oCore + 16) pcCont))
    (hk2 : (encodeGateType k).2 = 0) (hk1 : (encodeGateType k).1 ≤ 6)
    (hRight : let rC := updateReg (updateReg regs E.r5 (encodeGateType k).1) E.r6 0;
      let tPush := E.budget (d + 1) p.length - 10;
      E.H.HaltsIn E.x (4 + tPush) (pcCont, rC) ∧
      E.H.SpaceBoundedRun E.x E.S (4 + tPush) (pcCont, rC) ∧
      (∀ u, (E.F E.x.length).followPath g p = some u → ((E.F E.x.length).gate u).kind = k →
        (E.F E.x.length).gateDepth u ≤ d + 1 →
        E.H.eval E.x (4 + tPush) (pcCont, rC) = ((E.F E.x.length).evalGate (wordToVec E.x) u == pol))) :
    E.H.HaltsIn E.x (E.budget (d + 1) p.length - 3) (pc0, regs) ∧
    E.H.SpaceBoundedRun E.x E.S (E.budget (d + 1) p.length - 3) (pc0, regs) ∧
    (∀ u, (E.F E.x.length).followPath g p = some u → (E.F E.x.length).gateDepth u ≤ d + 1 →
      E.H.eval E.x (E.budget (d + 1) p.length - 3) (pc0, regs) =
        (decide (((E.F E.x.length).gate u).kind = k) && ((E.F E.x.length).evalGate (wordToVec E.x) u == pol))) ∧
    ((E.F E.x.length).followPath g p = none →
      E.H.eval E.x (E.budget (d + 1) p.length - 3) (pc0, regs) = false) := by
  have hR7 := E.hR7
  let tPush := E.budget (d + 1) p.length - 10
  have htVer_le : E.tVerLeaf ≤ 4 + tPush := by
    clear * -; dsimp [tPush, budget, tLeaf, tBlk, tStep]; omega
  let rA := updateReg regs E.r5 (encodeGateType k).1
  let rC := updateReg rA E.r6 0
  have hspA : Cfg.InSpace E.S (pc0 + 1, rA) := inSpace_update hsp (E.lit_lt hk1)
  have hspC : Cfg.InSpace E.S (pc0 + 2, rC) := inSpace_update hspA (Nat.two_pow_pos E.S)
  have hclC : E.Clean rC := E.clean_upd E.r6 0 (E.clean_upd E.r5 _ hcl)
  have hvl := E.verLeaf g p k rC hclC hspC
    (by dsimp [rC, rA]; rupd; rw [hAnc])
    (by dsimp [rC, rA]; rupd; rw [hPRev])
    (by dsimp [rC, rA]; rupd; rw [hPLen])
    (le_of_lt hpB) hg_lt
    (by dsimp [rC, rA]; rupd; rw [updateReg_same])
    (by dsimp [rC]; rw [updateReg_same, hk2]) (by rw [hk2]; exact Nat.two_pow_pos E.Gv)
  have hl01 := ((RuzzoATM.DetRunsTo.single (n := E.x.length) (inSpace_pc hsp)
    (E.H.stepNext_setConst hp0)).trans
    (RuzzoATM.DetRunsTo.single (inSpace_pc hspA) (E.H.stepNext_setConst hp1))).lift
    (x := E.x) (t₂ := (4 + tPush) + 1)
  have hst2 := E.H.stepNext_branchUniv (n := E.x.length) (regs := rC) hp2
  have hteq : E.budget (d + 1) p.length - 3 = 1 + 1 + ((4 + tPush) + 1) := by
    clear * -; dsimp [tPush, budget, tLeaf, tBlk, tStep]; omega
  rw [hteq, hl01.1, hl01.2.1, hl01.2.2]
  refine ⟨(E.H.step_univ hst2).1.mpr ⟨E.H.haltsIn_mono hvl.1 htVer_le, hRight.1⟩, ?_, ?_, ?_⟩
  · rw [RuzzoATM.SpaceBoundedRun, hst2]
    exact ⟨hspC, E.H.spaceBoundedRun_mono_fuel_of_haltsIn hvl.1 hvl.2.1 htVer_le, hRight.2.1⟩
  · intro u hf hdu
    rw [(E.H.step_univ hst2).2, E.H.eval_eq_of_haltsIn hvl.1 htVer_le]
    by_cases hk : ((E.F E.x.length).gate u).kind = k
    · rw [hvl.2.2.mpr ⟨u, hf, hk⟩, Bool.true_and, hRight.2.2 u hf hk hdu, hk]; simp
    · cases hv : E.H.eval E.x E.tVerLeaf (E.oCore + 16, rC) with
      | false => simp [hk]
      | true => obtain ⟨u', hf', hk'⟩ := hvl.2.2.mp hv; rw [hf] at hf'; cases hf'; exact absurd hk' hk
  · intro hnone
    rw [(E.H.step_univ hst2).2, E.H.eval_eq_of_haltsIn hvl.1 htVer_le]
    cases hv : E.H.eval E.x E.tVerLeaf (E.oCore + 16, rC) with
    | false => rfl
    | true => obtain ⟨u', hf', _⟩ := hvl.2.2.mp hv; rw [hnone] at hf'; cases hf'

private theorem evalLoop_pushDir (E : EvalEnv) (d : Nat)
    (ih : ∀ (g : Nat) (p : ConnPath) (pol : Bool) (regs : Fin E.H.numRegs → Nat),
      E.Clean regs → Cfg.InSpace E.S (E.oCore + 51, regs) →
      regs E.rAnc = g → regs E.rPRev = encodePath p.reverse → regs E.rPLen = p.length →
      regs E.rRemB = E.B - p.length → p.length < E.B →
      regs E.rPol = (if pol then 0 else 1) → regs E.rRemD = d → g < 2 ^ E.Gv →
      E.H.HaltsIn E.x (E.budget d p.length) (E.oCore + 51, regs) ∧
      E.H.SpaceBoundedRun E.x E.S (E.budget d p.length) (E.oCore + 51, regs) ∧
      (∀ u, (E.F E.x.length).followPath g p = some u → (E.F E.x.length).gateDepth u ≤ d →
        E.H.eval E.x (E.budget d p.length) (E.oCore + 51, regs) =
          ((E.F E.x.length).evalGate (wordToVec E.x) u == pol)) ∧
      ((E.F E.x.length).followPath g p = none →
        E.H.eval E.x (E.budget d p.length) (E.oCore + 51, regs) = false))
    (g : Nat) (p : ConnPath) (hpB : p.length < E.B) (hg_lt : g < 2 ^ E.Gv)
    (dir : Dir) (pol' : Bool) (rP : Fin E.H.numRegs → Nat)
    (hclP : E.Clean rP) (hspP : Cfg.InSpace E.S (if dir = .left then E.oCore + 33 else E.oCore + 34, rP))
    (hAncP : rP E.rAnc = g) (hPRevP : rP E.rPRev = encodePath p.reverse) (hPLenP : rP E.rPLen = p.length)
    (hRemBP : rP E.rRemB = E.B - p.length) (hPolP : rP E.rPol = (if pol' then 0 else 1))
    (hRemDP : rP E.rRemD = d) :
    let tPush := E.budget (d + 1) p.length - 10;
    E.H.HaltsIn E.x tPush (if dir = .left then E.oCore + 33 else E.oCore + 34, rP) ∧
    E.H.SpaceBoundedRun E.x E.S tPush (if dir = .left then E.oCore + 33 else E.oCore + 34, rP) ∧
    (∀ u w, (E.F E.x.length).followPath g p = some u → (E.F E.x.length).followDir u dir = some w →
      (E.F E.x.length).gateDepth w ≤ d →
      E.H.eval E.x tPush (if dir = .left then E.oCore + 33 else E.oCore + 34, rP) =
        ((E.F E.x.length).evalGate (wordToVec E.x) w == pol')) ∧
    ((E.F E.x.length).followPath g (p ++ [dir]) = none →
      E.H.eval E.x tPush (if dir = .left then E.oCore + 33 else E.oCore + 34, rP) = false) := by
  have hR7 := E.hR7
  let tPush := E.budget (d + 1) p.length - 10
  have hp'_enc : 2 * encodePath p.reverse + (match dir with | .left => 0 | .right => 1) =
      encodePath (p ++ [dir]).reverse := by cases dir <;> simp [encodePath, List.reverse_append]
  have hp'_lt : encodePath (p ++ [dir]).reverse < 2 ^ E.S := by
    have h1 := encodePath_lt_two_pow (p ++ [dir]).reverse
    simp only [List.length_reverse, List.length_append, List.length_singleton] at h1
    exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega)
      (by have := E.hBZ; have := E.hGZ; have := E.hGS; omega))
  let r1' := updateReg rP E.rPRev (encodePath (p ++ [dir]).reverse)
  let r2' := updateReg r1' E.rPLen (p.length + 1)
  let r3' := updateReg r2' E.rRemB (E.B - (p.length + 1))
  have sPush : E.H.DetRunsTo E.x.length E.S 1
      (if dir = .left then E.oCore + 33 else E.oCore + 34, rP) (E.oCore + 35, r1') := by
    cases dir
    · refine RuzzoATM.DetRunsTo.single hspP ?_
      simp only [↓reduceIte]; rw [E.H.stepNext_shlBit (E.hbCoreAt 33), hPRevP]
      simpa [r1'] using congrArg (StepKind.det ∘ (E.oCore + 35, ·)) (congrArg (updateReg rP E.rPRev) hp'_enc)
    · refine RuzzoATM.DetRunsTo.single hspP ?_
      simp only [reduceCtorEq, ↓reduceIte]; rw [E.H.stepNext_shlBit (E.hbCoreAt 34), hPRevP]
      simpa [r1'] using congrArg (StepKind.det ∘ (E.oCore + 35, ·)) (congrArg (updateReg rP E.rPRev) hp'_enc)
  have hsp1' : Cfg.InSpace E.S (E.oCore + 35, r1') := inSpace_update hspP hp'_lt
  have s35 : E.H.DetRunsTo E.x.length E.S 1 (E.oCore + 35, r1') (E.oCore + 36, r2') :=
    RuzzoATM.DetRunsTo.single hsp1' (by rw [E.H.stepNext_inc (E.hbCoreAt 35)]; dsimp [r2', r1']; rupd; rw [hPLenP])
  have hsp2' : Cfg.InSpace E.S (E.oCore + 36, r2') := inSpace_update hsp1' (E.b_lt_pow hpB)
  have s36 : E.H.DetRunsTo E.x.length E.S 1 (E.oCore + 36, r2') (E.oCore + 37, r3') :=
    RuzzoATM.DetRunsTo.single hsp2' (by
      rw [E.H.stepNext_dec (E.hbCoreAt 36)]; dsimp [r3', r2', r1']; rupd; rw [hRemBP]
      rw [show E.B - p.length - 1 = E.B - (p.length + 1) by omega])
  have hsp3' : Cfg.InSpace E.S (E.oCore + 37, r3') := inSpace_update hsp2' (E.b_lt_pow (Nat.sub_le _ _))
  have hcl3' : E.Clean r3' := E.clean_upd E.rRemB _ (E.clean_upd E.rPLen _ (E.clean_upd E.rPRev _ hclP))
  by_cases hltB : p.length + 1 < E.B
  · have s37 : E.H.DetRunsTo E.x.length E.S 1 (E.oCore + 37, r3') (E.oCore + 51, r3') :=
      RuzzoATM.DetRunsTo.single hsp3' (by
        rw [E.H.stepNext_branchZero (E.hbCoreAt 37)]
        simp only [r3', updateReg_same, beq_false_of_ne (by omega : E.B - (p.length + 1) ≠ 0),
          Bool.false_eq_true, ↓reduceIte])
    have hrec := ih g (p ++ [dir]) pol' r3' hcl3' hsp3'
      (by dsimp [r3', r2', r1']; rupd; rw [hAncP]) (by dsimp [r3', r2', r1']; rupd; rw [updateReg_same])
      (by dsimp [r3', r2']; rupd; rw [updateReg_same]; simp) (by dsimp [r3']; rw [updateReg_same]; simp)
      (by simp [hltB]) (by dsimp [r3', r2', r1']; rupd; rw [hPolP])
      (by dsimp [r3', r2', r1']; rupd; rw [hRemDP]) hg_lt
    have hl := (((sPush.trans s35).trans s36).trans s37).lift (x := E.x) (t₂ := E.budget d (p ++ [dir]).length)
    have h4eq : 1 + 1 + 1 + 1 + E.budget d (p ++ [dir]).length = 4 + E.budget d (p ++ [dir]).length := by
      clear * -; omega
    rw [h4eq] at hl
    have hbud : 4 + E.budget d (p ++ [dir]).length ≤ tPush := by
      clear * -
      have heq : d + (p ++ [dir]).length = d + 1 + p.length := by simp; omega
      dsimp [tPush, budget, tStep]; rw [heq]; omega
    refine ⟨E.H.haltsIn_mono (hl.1.mpr hrec.1) hbud,
      E.H.spaceBoundedRun_mono_fuel_of_haltsIn (hl.1.mpr hrec.1) (hl.2.1.mpr hrec.2.1) hbud,
      fun u w hf hdir hdw => ?_, fun hnone => ?_⟩
    · rw [E.H.eval_eq_of_haltsIn (hl.1.mpr hrec.1) hbud, hl.2.2]
      have hfp : (E.F E.x.length).followPath g (p ++ [dir]) = some w := by
        rw [(E.F E.x.length).followPath_append, hf]
        simp [RuzzoCircuit.followPath, hdir, ((E.F E.x.length).followDir_gt hdir).2]
      exact hrec.2.2.1 w hfp hdw
    · rw [E.H.eval_eq_of_haltsIn (hl.1.mpr hrec.1) hbud, hl.2.2]; exact hrec.2.2.2 hnone
  · have heqB : p.length + 1 = E.B := by omega
    have s37 : E.H.DetRunsTo E.x.length E.S 1 (E.oCore + 37, r3') (E.oCore + 38, r3') :=
      RuzzoATM.DetRunsTo.single hsp3' (by
        rw [E.H.stepNext_branchZero (E.hbCoreAt 37)]
        simp only [r3', updateReg_same, show E.B - (p.length + 1) = 0 by omega, beq_self_eq_true, ↓reduceIte])
    let tAft := 5 + E.budget d 0 + 1
    have hG5 := guessBitsBlock_spec (H := E.H) (S := E.S)
      (Fin.ne_of_val_ne (by dsimp; omega)) (Fin.ne_of_val_ne (by dsimp; omega))
      (Fin.ne_of_val_ne (by dsimp; omega)) (E.hbGuess 38 45 E.r5 (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))
      E.x r3' hsp3' (by rw [hcl3'.2.2.1]; have := E.hGS; omega) tAft
    rw [hcl3'.2.2.1] at hG5
    have hbr5 : ∀ v < 2 ^ E.Gv,
        let rV := updateReg (updateReg r3' E.r5 v) E.rTmp 0
        E.H.HaltsIn E.x tAft (E.oCore + 45, rV) ∧
        E.H.SpaceBoundedRun E.x E.S tAft (E.oCore + 45, rV) ∧
        (∀ w, (E.F E.x.length).followPath g (p ++ [dir]) = some w → (E.F E.x.length).gateDepth w ≤ d →
          E.H.eval E.x tAft (E.oCore + 45, rV) =
            (decide (v = w) && ((E.F E.x.length).evalGate (wordToVec E.x) w == pol'))) ∧
        ((E.F E.x.length).followPath g (p ++ [dir]) = none →
          E.H.eval E.x tAft (E.oCore + 45, rV) = false) := by
      intro v hv rV
      have hspV : Cfg.InSpace E.S (E.oCore + 45, rV) :=
        inSpace_update (inSpace_update hsp3' (E.gv_lt_pow hv)) (Nat.two_pow_pos E.S)
      have hclV : E.Clean rV := E.clean_upd E.rTmp 0 (E.clean_upd E.r5 v hcl3')
      have hrV5 : rV E.r5 = v := by dsimp [rV]; rupd; rw [updateReg_same]
      have hcp := E.callPath g (p ++ [dir]) rV hclV hspV
        (by dsimp [rV, r3', r2', r1']; rupd; rw [hAncP]) (by dsimp [rV, r3', r2', r1']; rupd; rw [updateReg_same])
        (by dsimp [rV, r3', r2']; rupd; rw [updateReg_same]; simp) (by simp [heqB]) hg_lt (by rwa [hrV5])
      rw [hrV5] at hcp
      let r47 := updateReg rV E.rAnc v
      let r48 := updateReg r47 E.rPRev 0
      let r49 := updateReg r48 E.rPLen 0
      let r50 := updateReg r49 E.rRemB E.B
      have hsp47 : Cfg.InSpace E.S (E.oCore + 47, r47) := inSpace_update hspV (E.gv_lt_pow hv)
      have hsp48 : Cfg.InSpace E.S (E.oCore + 48, r48) := inSpace_update hsp47 (Nat.two_pow_pos E.S)
      have hsp49 : Cfg.InSpace E.S (E.oCore + 49, r49) := inSpace_update hsp48 (Nat.two_pow_pos E.S)
      have hsp50 : Cfg.InSpace E.S (E.oCore + 50, r50) := inSpace_update hsp49 (E.b_lt_pow (le_refl _))
      have s46 : E.H.DetRunsTo E.x.length E.S 1 (E.oCore + 46, rV) (E.oCore + 47, r47) :=
        RuzzoATM.DetRunsTo.single hspV (by rw [E.H.stepNext_copy (E.hbCoreAt 46), hrV5])
      have s49 : E.H.DetRunsTo E.x.length E.S 1 (E.oCore + 49, r49) (E.oCore + 50, r50) :=
        RuzzoATM.DetRunsTo.single hsp49 (by
          rw [E.H.stepNext_copy (E.hbCoreAt 49)]; dsimp [r50, r49, r48, r47]; rupd; rw [hclV.2.1])
      have hdet5 := (((s46.trans (RuzzoATM.DetRunsTo.single hsp47 (E.H.stepNext_setConst (E.hbCoreAt 47)))).trans
        (RuzzoATM.DetRunsTo.single hsp48 (E.H.stepNext_setConst (E.hbCoreAt 48)))).trans s49).trans
        (RuzzoATM.DetRunsTo.single hsp50 (E.H.stepNext_goto (E.hbCoreAt 50)))
      have hcl50 : E.Clean r50 :=
        E.clean_upd E.rRemB _ (E.clean_upd E.rPLen _ (E.clean_upd E.rPRev _ (E.clean_upd E.rAnc _ hclV)))
      have hrec := ih v [] pol' r50 hcl50 hsp50
        (by dsimp [r50, r49, r48, r47]; rupd; rw [updateReg_same])
        (by dsimp [r50, r49, r48]; rupd; rw [updateReg_same]; rfl)
        (by dsimp [r50, r49]; rupd; rw [updateReg_same]) (by dsimp [r50]; rw [updateReg_same]) E.hB1
        (by dsimp [r50, r49, r48, r47, rV, r3', r2', r1']; rupd; rw [hPolP])
        (by dsimp [r50, r49, r48, r47, rV, r3', r2', r1']; rupd; rw [hRemDP]) hv
      have hl5 := hdet5.lift (x := E.x) (t₂ := E.budget d 0)
      have h5eq : 1 + 1 + 1 + 1 + 1 + E.budget d 0 = 5 + E.budget d 0 := by clear * -; omega
      rw [h5eq] at hl5
      have hcp_le : E.tCallPath ≤ 5 + E.budget d 0 := by clear * -; dsimp [budget, tLeaf, tVerLeaf]; omega
      have hst45 := E.H.stepNext_branchUniv (n := E.x.length) (regs := rV) (E.hbCoreAt 45)
      refine ⟨(E.H.step_univ hst45).1.mpr ⟨E.H.haltsIn_mono hcp.1 hcp_le, hl5.1.mpr hrec.1⟩, ?_,
        fun w hfp hdw => ?_, fun hnone => ?_⟩
      · rw [RuzzoATM.SpaceBoundedRun, hst45]
        exact ⟨hspV, E.H.spaceBoundedRun_mono_fuel_of_haltsIn hcp.1 hcp.2.1 hcp_le, hl5.2.1.mpr hrec.2.1⟩
      · rw [(E.H.step_univ hst45).2, E.H.eval_eq_of_haltsIn hcp.1 hcp_le, hcp.2.2, hl5.2.2]
        have hlen_le : (p ++ [dir]).length ≤ bitWidth (E.Z E.x.length) := by simp [heqB, E.hBZ]
        have hec : extendedConnLang E.F E.Z (.path E.x.length g (p ++ [dir]) v) = decide (v = w) := by
          unfold extendedConnLang; simp only [hlen_le, hfp]
          by_cases hvw : v = w <;> simp [hvw, eq_comm]
        rw [hec]
        by_cases hvw : v = w
        · subst hvw
          have hfp0 : (E.F E.x.length).followPath v [] = some v := by
            simp [RuzzoCircuit.followPath, ((E.F E.x.length).followPath_lt_size hfp).2]
          have hrec' := hrec.2.2.1 v hfp0 hdw; simp only [List.length_nil] at hrec'
          rw [hrec']
        · simp [hvw]
      · rw [(E.H.step_univ hst45).2, E.H.eval_eq_of_haltsIn hcp.1 hcp_le, hcp.2.2]
        unfold extendedConnLang; simp [hnone]
    have hdiv : (d + 1 + p.length) / E.B = d / E.B + 1 := by
      rw [show d + 1 + p.length = d + E.B by omega, Nat.add_div_right _ (by have := E.hB1; omega)]
    have hbud : 4 + (4 * E.Gv + 3 + tAft) ≤ tPush := by
      clear * - hdiv
      dsimp [tPush, tAft, budget, tStep, tBlk]
      rw [hdiv, Nat.add_mul (d / E.B) 1, Nat.one_mul, Nat.add_mul d 1, Nat.one_mul]; omega
    have hl4 := (((sPush.trans s35).trans s36).trans s37).lift (x := E.x) (t₂ := 4 * E.Gv + 3 + tAft)
    have h4eq : 1 + 1 + 1 + 1 + (4 * E.Gv + 3 + tAft) = 4 + (4 * E.Gv + 3 + tAft) := by clear * -; omega
    rw [h4eq] at hl4
    have hH := hl4.1.mpr (hG5.1.mpr (fun v hv => (hbr5 v hv).1))
    have hS' := hl4.2.1.mpr (hG5.2.1.mpr (fun v hv => (hbr5 v hv).2.1))
    refine ⟨E.H.haltsIn_mono hH hbud, E.H.spaceBoundedRun_mono_fuel_of_haltsIn hH hS' hbud,
      fun u w hf hdir hdw => ?_, fun hnone => ?_⟩
    · rw [E.H.eval_eq_of_haltsIn hH hbud, hl4.2.2]
      have hfp : (E.F E.x.length).followPath g (p ++ [dir]) = some w := by
        rw [(E.F E.x.length).followPath_append, hf]
        simp [RuzzoCircuit.followPath, hdir, ((E.F E.x.length).followDir_gt hdir).2]
      have hw_lt : w < 2 ^ E.Gv := E.u_lt_pow hfp
      cases hwant : ((E.F E.x.length).evalGate (wordToVec E.x) w == pol')
      · cases hres : E.H.eval E.x (4 * E.Gv + 3 + tAft) (E.oCore + 38, r3') with
        | false => rfl
        | true =>
          obtain ⟨v, hv, hev⟩ := hG5.2.2.mp hres
          rw [(hbr5 v hv).2.2.1 w hfp hdw, hwant, Bool.and_false] at hev; cases hev
      · exact hG5.2.2.mpr ⟨w, hw_lt, by rw [(hbr5 w hw_lt).2.2.1 w hfp hdw, hwant]; simp⟩
    · rw [E.H.eval_eq_of_haltsIn hH hbud, hl4.2.2]
      cases hres : E.H.eval E.x (4 * E.Gv + 3 + tAft) (E.oCore + 38, r3') with
      | false => rfl
      | true => obtain ⟨v, hv, hev⟩ := hG5.2.2.mp hres; rw [(hbr5 v hv).2.2.2 hnone] at hev; cases hev

private theorem evalLoop (E : EvalEnv) :
    ∀ (remD g : Nat) (p : ConnPath) (pol : Bool) (regs : Fin E.H.numRegs → Nat),
      E.Clean regs → Cfg.InSpace E.S (E.oCore + 51, regs) →
      regs E.rAnc = g → regs E.rPRev = encodePath p.reverse → regs E.rPLen = p.length →
      regs E.rRemB = E.B - p.length → p.length < E.B →
      regs E.rPol = (if pol then 0 else 1) → regs E.rRemD = remD → g < 2 ^ E.Gv →
      E.H.HaltsIn E.x (E.budget remD p.length) (E.oCore + 51, regs) ∧
      E.H.SpaceBoundedRun E.x E.S (E.budget remD p.length) (E.oCore + 51, regs) ∧
      (∀ u, (E.F E.x.length).followPath g p = some u → (E.F E.x.length).gateDepth u ≤ remD →
        E.H.eval E.x (E.budget remD p.length) (E.oCore + 51, regs) =
          ((E.F E.x.length).evalGate (wordToVec E.x) u == pol)) ∧
      ((E.F E.x.length).followPath g p = none →
        E.H.eval E.x (E.budget remD p.length) (E.oCore + 51, regs) = false) := by
  have hR7 := E.hR7
  have p51 : E.H.prog[E.oCore + 51]? = some (.branchExist (E.oCore + 52) (E.oCore + 54)) := E.hbCoreAt 51
  have p54 : E.H.prog[E.oCore + 54]? = some (.branchExist (E.oCore + 55) (E.oCore + 72)) := E.hbCoreAt 54
  have p55 : E.H.prog[E.oCore + 55]? = some (.branchExist (E.oCore + 80) (E.oCore + 86)) := E.hbCoreAt 55
  intro remD
  induction remD with
  | zero =>
    intro g p pol regs hcl hsp hAnc hPRev hPLen _ hpB hPol hRemD hg_lt
    exact E.evalLoop_zero g p pol regs hcl hsp hAnc hPRev hPLen hpB hPol hRemD hg_lt
  | succ d ih =>
    intro g p pol regs hcl hsp hAnc hPRev hPLen hRemB hpB hPol hRemD hg_lt
    have hL := E.evalLeaf g p pol regs hcl hsp hAnc hPRev hPLen (le_of_lt hpB) hPol hg_lt
    let tPush := E.budget (d + 1) p.length - 10
    have hPushDir := E.evalLoop_pushDir d ih g p hpB hg_lt
    let tInt := E.budget (d + 1) p.length - 3
    have hIntWrap := E.evalLoop_intWrap d g p pol regs hcl hsp hAnc hPRev hPLen hpB hg_lt
    have hDecRemD := E.evalLoop_decRemD d
    have hBinLR : ∀ (isUniv : Bool) (rD : Fin E.H.numRegs → Nat),
        E.Clean rD → Cfg.InSpace E.S (if isUniv then E.oCore + 31 else E.oCore + 32, rD) →
        rD E.rAnc = g → rD E.rPRev = encodePath p.reverse → rD E.rPLen = p.length →
        rD E.rRemB = E.B - p.length → rD E.rPol = (if pol then 0 else 1) → rD E.rRemD = d →
        E.H.HaltsIn E.x (tPush + 1) (if isUniv then E.oCore + 31 else E.oCore + 32, rD) ∧
        E.H.SpaceBoundedRun E.x E.S (tPush + 1) (if isUniv then E.oCore + 31 else E.oCore + 32, rD) ∧
        (∀ u wL wR, (E.F E.x.length).followPath g p = some u →
          (E.F E.x.length).followDir u .left = some wL → (E.F E.x.length).followDir u .right = some wR →
          (E.F E.x.length).gateDepth wL ≤ d → (E.F E.x.length).gateDepth wR ≤ d →
          E.H.eval E.x (tPush + 1) (if isUniv then E.oCore + 31 else E.oCore + 32, rD) =
            if isUniv then
              ((E.F E.x.length).evalGate (wordToVec E.x) wL == pol) &&
              ((E.F E.x.length).evalGate (wordToVec E.x) wR == pol)
            else
              ((E.F E.x.length).evalGate (wordToVec E.x) wL == pol) ||
              ((E.F E.x.length).evalGate (wordToVec E.x) wR == pol)) := by
      intro isUniv rD hclD hspD hAncD hPRevD hPLenD hRemBD hPolD hRemDD
      have hL' := hPushDir .left pol rD hclD hspD hAncD hPRevD hPLenD hRemBD hPolD hRemDD
      have hR' := hPushDir .right pol rD hclD hspD hAncD hPRevD hPLenD hRemBD hPolD hRemDD
      simp only [↓reduceIte] at hL'
      simp only [reduceCtorEq, ↓reduceIte] at hR'
      cases isUniv
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hst := E.H.stepNext_branchExist (n := E.x.length) (regs := rD) (E.hbCoreAt 32)
        refine ⟨(E.H.step_exist hst).1.mpr ⟨hL'.1, hR'.1⟩,
          by rw [RuzzoATM.SpaceBoundedRun, hst]; exact ⟨hspD, hL'.2.1, hR'.2.1⟩,
          fun u wL wR hf hdl hdr hdwL hdwR => by
            rw [(E.H.step_exist hst).2, hL'.2.2.1 u wL hf hdl hdwL, hR'.2.2.1 u wR hf hdr hdwR]⟩
      · simp only [↓reduceIte]
        have hst := E.H.stepNext_branchUniv (n := E.x.length) (regs := rD) (E.hbCoreAt 31)
        refine ⟨(E.H.step_univ hst).1.mpr ⟨hL'.1, hR'.1⟩,
          by rw [RuzzoATM.SpaceBoundedRun, hst]; exact ⟨hspD, hL'.2.1, hR'.2.1⟩,
          fun u wL wR hf hdl hdr hdwL hdwR => by
            rw [(E.H.step_univ hst).2, hL'.2.2.1 u wL hf hdl hdwL, hR'.2.2.1 u wR hf hdr hdwR]⟩
    have hNot := hIntWrap .notGate (E.oCore + 72) (E.oCore + 75)
        (E.hbCoreAt 72) (E.hbCoreAt 73) (E.hbCoreAt 74) rfl (by decide) (by
      let rC := updateReg (updateReg regs E.r5 2) E.r6 0
      have hspC : Cfg.InSpace E.S (E.oCore + 75, rC) :=
        inSpace_update (inSpace_update hsp (E.lit_lt (by omega))) (Nat.two_pow_pos E.S)
      have hclC : E.Clean rC := E.clean_upd E.r6 0 (E.clean_upd E.r5 2 hcl)
      obtain ⟨sDec, hspD⟩ := hDecRemD rC (E.oCore + 75) hspC (by dsimp [rC]; rupd; rw [hRemD])
        (E.hbCoreAt 75) (E.hbCoreAt 76)
      let rD := updateReg rC E.rRemD d
      let rE := updateReg rD E.rPol (if !pol then 0 else 1)
      have hrD_pol : rD E.rPol = (if pol then 0 else 1) := by dsimp [rD, rC]; rupd; rw [hPol]
      have hspD' : Cfg.InSpace E.S (E.oCore + 77, rD) := inSpace_pc hspD
      have sFlip : E.H.DetRunsTo E.x.length E.S 2 (E.oCore + 77, rD) (E.oCore + 33, rE) := by
        cases pol
        · exact (RuzzoATM.DetRunsTo.single hspD' (by rw [E.H.stepNext_branchZero (E.hbCoreAt 77), hrD_pol])).trans
            (RuzzoATM.DetRunsTo.single (inSpace_pc hspD') (by
              simpa [rE] using E.H.stepNext_setConst (n := E.x.length) (regs := rD) (E.hbCoreAt 79)))
        · exact (RuzzoATM.DetRunsTo.single hspD' (by rw [E.H.stepNext_branchZero (E.hbCoreAt 77), hrD_pol])).trans
            (RuzzoATM.DetRunsTo.single (inSpace_pc hspD') (by
              simpa [rE] using E.H.stepNext_setConst (n := E.x.length) (regs := rD) (E.hbCoreAt 78)))
      have hspE : Cfg.InSpace E.S (E.oCore + 33, rE) :=
        inSpace_update hspD' (by cases pol <;> dsimp <;> [exact Nat.two_pow_pos E.S; exact E.lit_lt (by omega)])
      have hclE : E.Clean rE := E.clean_upd E.rPol _ (E.clean_upd E.rRemD _ hclC)
      have hP := hPushDir .left (!pol) rE hclE hspE
        (by dsimp [rE, rD, rC]; rupd; rw [hAnc]) (by dsimp [rE, rD, rC]; rupd; rw [hPRev])
        (by dsimp [rE, rD, rC]; rupd; rw [hPLen]) (by dsimp [rE, rD, rC]; rupd; rw [hRemB])
        (by dsimp [rE]; rw [updateReg_same]) (by dsimp [rE, rD]; rupd; rw [updateReg_same])
      simp only [↓reduceIte] at hP
      have hl := (sDec.trans sFlip).lift (x := E.x) (t₂ := tPush)
      have h4 : 2 + 2 + tPush = 4 + tPush := by clear * -; omega
      rw [h4] at hl
      refine ⟨hl.1.mpr hP.1, hl.2.1.mpr hP.2.1, fun u hf hk hdu => ?_⟩
      change E.H.eval E.x (4 + tPush) (E.oCore + 75, rC) = _
      rw [hl.2.2]
      have hu_lt := ((E.F E.x.length).followPath_lt_size hf).2
      have hdir : (E.F E.x.length).followDir u .left = some ((E.F E.x.length).gate u).left := by
        simp [RuzzoCircuit.followDir, hu_lt, hk]
      have hgd := (E.F E.x.length).gateDepth_not hu_lt hk
      rw [hP.2.2.1 u ((E.F E.x.length).gate u).left hf hdir (by clear * - hgd hdu; omega),
        (E.F E.x.length).evalGate_not (wordToVec E.x) hu_lt hk]
      cases (E.F E.x.length).evalGate (wordToVec E.x) ((E.F E.x.length).gate u).left <;> cases pol <;> rfl)
    have hBinGate : ∀ (isAnd : Bool) (pc0 : Nat) (k : GateType),
        (isAnd = true ∧ pc0 = E.oCore + 80 ∧ k = .andGate) ∨
        (isAnd = false ∧ pc0 = E.oCore + 86 ∧ k = .orGate) →
        E.H.HaltsIn E.x tInt (pc0, regs) ∧ E.H.SpaceBoundedRun E.x E.S tInt (pc0, regs) ∧
        (∀ u, (E.F E.x.length).followPath g p = some u → (E.F E.x.length).gateDepth u ≤ d + 1 →
          E.H.eval E.x tInt (pc0, regs) =
            (decide (((E.F E.x.length).gate u).kind = k) && ((E.F E.x.length).evalGate (wordToVec E.x) u == pol))) ∧
        ((E.F E.x.length).followPath g p = none → E.H.eval E.x tInt (pc0, regs) = false) := by
      intro isAnd pc0 k hspec
      let isU := if isAnd then pol else !pol
      have hbody : ∀ (pcC : Nat),
          E.H.prog[pc0]? = some (.setConst E.r5 (encodeGateType k).1 (pc0 + 1)) →
          E.H.prog[pc0 + 1]? = some (.setConst E.r6 0 (pc0 + 2)) →
          E.H.prog[pc0 + 2]? = some (.branchUniv (E.oCore + 16) pcC) →
          E.H.prog[pcC]? = some (.branchZero E.rRemD (E.oCore + 26) (pcC + 1)) →
          E.H.prog[pcC + 1]? = some (.dec E.rRemD (pcC + 2)) →
          E.H.prog[pcC + 2]? = some (.branchZero E.rPol
            (if isAnd then E.oCore + 31 else E.oCore + 32) (if isAnd then E.oCore + 32 else E.oCore + 31)) →
          (encodeGateType k).2 = 0 → (encodeGateType k).1 ≤ 6 →
          E.H.HaltsIn E.x tInt (pc0, regs) ∧ E.H.SpaceBoundedRun E.x E.S tInt (pc0, regs) ∧
          (∀ u, (E.F E.x.length).followPath g p = some u → (E.F E.x.length).gateDepth u ≤ d + 1 →
            E.H.eval E.x tInt (pc0, regs) =
              (decide (((E.F E.x.length).gate u).kind = k) &&
                ((E.F E.x.length).evalGate (wordToVec E.x) u == pol))) ∧
          ((E.F E.x.length).followPath g p = none → E.H.eval E.x tInt (pc0, regs) = false) := by
        intro pcC hp0 hp1 hp2 hpC hpD hpBr hk2 hk1
        refine hIntWrap k pc0 pcC hp0 hp1 hp2 hk2 hk1 ?_
        let rC := updateReg (updateReg regs E.r5 (encodeGateType k).1) E.r6 0
        have hspC : Cfg.InSpace E.S (pcC, rC) :=
          inSpace_update (inSpace_update hsp (E.lit_lt hk1)) (Nat.two_pow_pos E.S)
        have hclC : E.Clean rC := E.clean_upd E.r6 0 (E.clean_upd E.r5 _ hcl)
        obtain ⟨sDec, hspD⟩ := hDecRemD rC pcC hspC (by dsimp [rC]; rupd; rw [hRemD]) hpC hpD
        let rD := updateReg rC E.rRemD d
        have hrD_pol : rD E.rPol = (if pol then 0 else 1) := by dsimp [rD, rC]; rupd; rw [hPol]
        have sBr : E.H.DetRunsTo E.x.length E.S 1 (pcC + 2, rD)
            (if isU then E.oCore + 31 else E.oCore + 32, rD) :=
          RuzzoATM.DetRunsTo.single hspD (by
            rw [E.H.stepNext_branchZero hpBr, hrD_pol]; dsimp [isU]; cases isAnd <;> cases pol <;> simp)
        have hB' := hBinLR isU rD (E.clean_upd E.rRemD _ hclC) hspD
          (by dsimp [rD, rC]; rupd; rw [hAnc]) (by dsimp [rD, rC]; rupd; rw [hPRev])
          (by dsimp [rD, rC]; rupd; rw [hPLen]) (by dsimp [rD, rC]; rupd; rw [hRemB])
          hrD_pol (by dsimp [rD]; rw [updateReg_same])
        have hl := (sDec.trans sBr).lift (x := E.x) (t₂ := tPush + 1)
        rw [show 2 + 1 + (tPush + 1) = 4 + tPush by clear * -; omega] at hl
        refine ⟨hl.1.mpr hB'.1, hl.2.1.mpr hB'.2.1, fun u hf hk hdu => ?_⟩
        change E.H.eval E.x (4 + tPush) (pcC, rC) = _
        rw [hl.2.2]
        have hu_lt := ((E.F E.x.length).followPath_lt_size hf).2
        rcases hspec with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
        · have hgd := (E.F E.x.length).gateDepth_and hu_lt hk
          rw [hB'.2.2 u ((E.F E.x.length).gate u).left ((E.F E.x.length).gate u).right hf
            (by simp [RuzzoCircuit.followDir, hu_lt, hk]) (by simp [RuzzoCircuit.followDir, hu_lt, hk])
            (by clear * - hgd hdu; omega) (by clear * - hgd hdu; omega),
            (E.F E.x.length).evalGate_and (wordToVec E.x) hu_lt hk]
          dsimp [isU]
          cases (E.F E.x.length).evalGate (wordToVec E.x) ((E.F E.x.length).gate u).left <;>
            cases (E.F E.x.length).evalGate (wordToVec E.x) ((E.F E.x.length).gate u).right <;> cases pol <;> rfl
        · have hgd := (E.F E.x.length).gateDepth_or hu_lt hk
          rw [hB'.2.2 u ((E.F E.x.length).gate u).left ((E.F E.x.length).gate u).right hf
            (by simp [RuzzoCircuit.followDir, hu_lt, hk]) (by simp [RuzzoCircuit.followDir, hu_lt, hk])
            (by clear * - hgd hdu; omega) (by clear * - hgd hdu; omega),
            (E.F E.x.length).evalGate_or (wordToVec E.x) hu_lt hk]
          dsimp [isU]
          cases (E.F E.x.length).evalGate (wordToVec E.x) ((E.F E.x.length).gate u).left <;>
            cases (E.F E.x.length).evalGate (wordToVec E.x) ((E.F E.x.length).gate u).right <;> cases pol <;> rfl
      rcases hspec with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · exact hbody (E.oCore + 83) (E.hbCoreAt 80) (E.hbCoreAt 81) (E.hbCoreAt 82)
          (E.hbCoreAt 83) (E.hbCoreAt 84) (E.hbCoreAt 85) rfl (by decide)
      · exact hbody (E.oCore + 89) (E.hbCoreAt 86) (E.hbCoreAt 87) (E.hbCoreAt 88)
          (E.hbCoreAt 89) (E.hbCoreAt 90) (E.hbCoreAt 91) rfl (by decide)
    have hAnd := hBinGate true (E.oCore + 80) .andGate (Or.inl ⟨rfl, rfl, rfl⟩)
    have hOr := hBinGate false (E.oCore + 86) .orGate (Or.inr ⟨rfl, rfl, rfl⟩)
    have hst51 := E.H.stepNext_branchExist (n := E.x.length) (regs := regs) p51
    have hst54 := E.H.stepNext_branchExist (n := E.x.length) (regs := regs) p54
    have hst55 := E.H.stepNext_branchExist (n := E.x.length) (regs := regs) p55
    have hbud_eq : E.budget (d + 1) p.length = (tInt + 2) + 1 := by
      clear * -; dsimp [tInt, budget, tLeaf, tBlk, tStep]; omega
    have hleL : E.tLeaf ≤ tInt + 2 := by clear * -; dsimp [tInt, budget, tLeaf, tBlk, tStep]; omega
    have h55h : E.H.HaltsIn E.x (tInt + 1) (E.oCore + 55, regs) :=
      (E.H.step_exist hst55).1.mpr ⟨hAnd.1, hOr.1⟩
    have h55s : E.H.SpaceBoundedRun E.x E.S (tInt + 1) (E.oCore + 55, regs) := by
      simp only [RuzzoATM.SpaceBoundedRun, hst55]; exact ⟨hsp, hAnd.2.1, hOr.2.1⟩
    have h54h : E.H.HaltsIn E.x (tInt + 2) (E.oCore + 54, regs) :=
      (E.H.step_exist hst54).1.mpr ⟨h55h, E.H.haltsIn_mono hNot.1 (Nat.le_succ tInt)⟩
    have h54s : E.H.SpaceBoundedRun E.x E.S (tInt + 2) (E.oCore + 54, regs) := by
      rw [RuzzoATM.SpaceBoundedRun, hst54]
      exact ⟨hsp, h55s, E.H.spaceBoundedRun_mono_fuel_of_haltsIn hNot.1 hNot.2.1 (Nat.le_succ tInt)⟩
    rw [hbud_eq]
    refine ⟨(E.H.step_exist hst51).1.mpr ⟨E.H.haltsIn_mono hL.1 hleL, h54h⟩, ?_, ?_, ?_⟩
    · simp only [RuzzoATM.SpaceBoundedRun, hst51]
      exact ⟨hsp, E.H.spaceBoundedRun_mono_fuel_of_haltsIn hL.1 hL.2.1 hleL, h54s⟩
    · intro u hf hdu
      rw [(E.H.step_exist hst51).2, E.H.eval_eq_of_haltsIn hL.1 hleL,
        (E.H.step_exist hst54).2, (E.H.step_exist hst55).2, E.H.eval_eq_of_haltsIn hNot.1 (Nat.le_succ tInt),
        hAnd.2.2.1 u hf hdu, hOr.2.2.1 u hf hdu, hNot.2.2.1 u hf hdu]
      have hLeafEq : (((E.F E.x.length).gate u).kind = .constFalse ∨ ((E.F E.x.length).gate u).kind = .constTrue ∨
          ∃ i, ((E.F E.x.length).gate u).kind = .input i) →
          E.H.eval E.x E.tLeaf (E.oCore + 52, regs) = ((E.F E.x.length).evalGate (wordToVec E.x) u == pol) := by
        intro hlk
        cases hwant : ((E.F E.x.length).evalGate (wordToVec E.x) u == pol)
        · cases hres : E.H.eval E.x E.tLeaf (E.oCore + 52, regs) with
          | false => rfl
          | true => obtain ⟨u', hf', _, hev⟩ := hL.2.2.mp hres; rw [hf] at hf'; cases hf'; rw [hwant] at hev; cases hev
        · exact hL.2.2.mpr ⟨u, hf, hlk, hwant⟩
      have hLeafF : ¬ (((E.F E.x.length).gate u).kind = .constFalse ∨ ((E.F E.x.length).gate u).kind = .constTrue ∨
          ∃ i, ((E.F E.x.length).gate u).kind = .input i) →
          E.H.eval E.x E.tLeaf (E.oCore + 52, regs) = false := by
        intro hnlk
        cases hres : E.H.eval E.x E.tLeaf (E.oCore + 52, regs) with
        | false => rfl
        | true => obtain ⟨u', hf', hlk, _⟩ := hL.2.2.mp hres; rw [hf] at hf'; cases hf'; exact absurd hlk hnlk
      have hnlk_of : ∀ k : GateType, k = .notGate ∨ k = .andGate ∨ k = .orGate →
          ¬ (k = .constFalse ∨ k = .constTrue ∨ ∃ i, k = .input i) := by
        rintro _ (rfl | rfl | rfl) (h | h | ⟨_, h⟩) <;> cases h
      cases hk : ((E.F E.x.length).gate u).kind with
      | constFalse => rw [hLeafEq (Or.inl hk)]; simp
      | constTrue => rw [hLeafEq (Or.inr (Or.inl hk))]; simp
      | input i => rw [hLeafEq (Or.inr (Or.inr ⟨i, hk⟩))]; simp
      | notGate => rw [hLeafF (hnlk_of _ (Or.inl hk))]; simp
      | andGate => rw [hLeafF (hnlk_of _ (Or.inr (Or.inl hk)))]; simp
      | orGate => rw [hLeafF (hnlk_of _ (Or.inr (Or.inr hk)))]; simp
    · intro hnone
      rw [(E.H.step_exist hst51).2, E.H.eval_eq_of_haltsIn hL.1 hleL,
        (E.H.step_exist hst54).2, (E.H.step_exist hst55).2, E.H.eval_eq_of_haltsIn hNot.1 (Nat.le_succ tInt),
        hAnd.2.2.2 hnone, hOr.2.2.2 hnone, hNot.2.2.2 hnone]
      cases hres : E.H.eval E.x E.tLeaf (E.oCore + 52, regs) with
      | false => rfl
      | true => obtain ⟨u, hf, _, _⟩ := hL.2.2.mp hres; rw [hnone] at hf; cases hf

end EvalEnv

private theorem ruzzo81_space_M_le (cS_M aGL bGL dS_M L Gv cS_tot dS_tot : Nat)
    (hGL : Gv ≤ aGL * L + bGL)
    (hc : cS_M * (1 + aGL) ≤ cS_tot)
    (hd : cS_M * (bGL + 3) + dS_M ≤ dS_tot) :
    cS_M * (L + max 3 Gv) + dS_M ≤ cS_tot * L + dS_tot := by
  have hsum : L + max 3 Gv ≤ (1 + aGL) * L + (bGL + 3) := by
    rw [Nat.add_mul, Nat.one_mul]; omega
  have hmul : cS_M * (L + max 3 Gv) ≤ cS_M * (1 + aGL) * L + cS_M * (bGL + 3) := by
    calc cS_M * (L + max 3 Gv) ≤ cS_M * ((1 + aGL) * L + (bGL + 3)) := Nat.mul_le_mul_left _ hsum
      _ = cS_M * (1 + aGL) * L + cS_M * (bGL + 3) := by rw [Nat.mul_add, Nat.mul_assoc]
  have hmul2 := Nat.mul_le_mul_right L hc
  omega

private theorem ruzzo81_timeBound_le
    (cT_subB cT_subG cT_subT dT_subB dT_subG dT_subT cT_M dT_M : Nat)
    (aGB bGB aGL bGL aT bT aLT bLT B Gv Tv Tn L tM tB tG tT : Nat)
    (hB1 : 1 ≤ B) (htB : tB ≤ cT_subB * Tn + dT_subB)
    (htG : tG ≤ cT_subG * Tn + dT_subG) (htT : tT ≤ cT_subT * Tn + dT_subT)
    (hGvB : Gv ≤ aGB * B + bGB) (hGL : Gv ≤ aGL * L + bGL)
    (hTv : Tv ≤ aT * Tn + bT) (hLT : L ≤ aLT * Tn + bLT)
    (htM : tM = cT_M * (Tn + max 3 Gv) + dT_M) :
    let cLog := 20 * aGL + 4 * aGB + 4 * bGB + 50
    let cT_tot := cT_subB + cT_subG + cT_subT + 2 * cT_M +
      (24 + 10 * aGB + 10 * bGB + 24) * aT + (cLog + 2 * cT_M * aGL) * aLT
    let dT_tot := dT_subB + dT_subG + dT_subT + 2 * (cT_M * (bGL + 3) + dT_M) +
      (24 + 10 * aGB + 10 * bGB + 24) * bT + (cLog + 2 * cT_M * aGL) * bLT + 20 * bGL + 160
    tB + tG + tT + (17 * Gv + 40 + tM) + Tv * 14 + (Tv / B) * (4 * Gv + 12) ≤ cT_tot * Tn + dT_tot := by
  intro cLog cT_tot dT_tot
  have htBlk_B : 4 * Gv + 12 ≤ (4 * aGB + 4 * bGB + 12) * B := by
    have h1 : 4 * bGB + 12 ≤ (4 * bGB + 12) * B := Nat.le_mul_of_pos_right _ hB1
    have h2 : (4 * aGB + 4 * bGB + 12) * B = 4 * (aGB * B) + (4 * bGB + 12) * B := by
      rw [Nat.add_assoc (4 * aGB), Nat.add_mul, Nat.mul_assoc]
    have h3 : 4 * Gv ≤ 4 * (aGB * B) + 4 * bGB := by rw [← Nat.mul_add]; exact Nat.mul_le_mul_left 4 hGvB
    omega
  have hDivBlk : (Tv / B) * (4 * Gv + 12) ≤ (4 * aGB + 4 * bGB + 12) * Tv :=
    calc (Tv / B) * (4 * Gv + 12) ≤ (Tv / B) * ((4 * aGB + 4 * bGB + 12) * B) := Nat.mul_le_mul_left _ htBlk_B
      _ = (4 * aGB + 4 * bGB + 12) * (B * (Tv / B)) := by rw [Nat.mul_comm B _, Nat.mul_left_comm]
      _ ≤ (4 * aGB + 4 * bGB + 12) * Tv := Nat.mul_le_mul_left _ (Nat.mul_div_le Tv B)
  have hTvPart : Tv * 14 + (Tv / B) * (4 * Gv + 12) ≤ (24 + 10 * aGB + 10 * bGB + 24) * Tv := by
    have hcoef : 14 + (4 * aGB + 4 * bGB + 12) ≤ 24 + 10 * aGB + 10 * bGB + 24 := by omega
    have h1 : Tv * 14 + (Tv / B) * (4 * Gv + 12) ≤ (14 + (4 * aGB + 4 * bGB + 12)) * Tv := by
      rw [Nat.add_mul]; omega
    exact le_trans h1 (Nat.mul_le_mul_right Tv hcoef)
  have hTvPartT : (24 + 10 * aGB + 10 * bGB + 24) * Tv ≤
      (24 + 10 * aGB + 10 * bGB + 24) * aT * Tn + (24 + 10 * aGB + 10 * bGB + 24) * bT :=
    calc (24 + 10 * aGB + 10 * bGB + 24) * Tv
        ≤ (24 + 10 * aGB + 10 * bGB + 24) * (aT * Tn + bT) := Nat.mul_le_mul_left _ hTv
      _ = (24 + 10 * aGB + 10 * bGB + 24) * aT * Tn + (24 + 10 * aGB + 10 * bGB + 24) * bT := by
          rw [Nat.mul_add, Nat.mul_assoc]
  have htM_le : tM ≤ cT_M * Tn + cT_M * aGL * L + cT_M * (bGL + 3) + dT_M := by
    have h1 : cT_M * (Tn + max 3 Gv) ≤ cT_M * (Tn + (aGL * L + (bGL + 3))) :=
      Nat.mul_le_mul_left _ (by omega)
    have h2 : cT_M * (Tn + (aGL * L + (bGL + 3))) =
        cT_M * Tn + cT_M * aGL * L + cT_M * (bGL + 3) := by
      rw [Nat.mul_add, Nat.mul_add, ← Nat.mul_assoc, ← Nat.add_assoc]
    omega
  have hLogPart : 17 * Gv + cT_M * aGL * L ≤ (cLog + 2 * cT_M * aGL) * L + 20 * bGL := by
    have h1 : 17 * Gv ≤ 17 * aGL * L + 17 * bGL :=
      calc 17 * Gv ≤ 17 * (aGL * L + bGL) := Nat.mul_le_mul_left _ hGL
        _ = 17 * aGL * L + 17 * bGL := by rw [Nat.mul_add, Nat.mul_assoc]
    have h2 : 17 * aGL + cT_M * aGL ≤ cLog + 2 * cT_M * aGL := by
      have hmul2 : 2 * cT_M * aGL = 2 * (cT_M * aGL) := Nat.mul_assoc _ _ _
      dsimp [cLog]; omega
    have h3 := Nat.mul_le_mul_right L h2
    have h4 : (17 * aGL + cT_M * aGL) * L = 17 * aGL * L + cT_M * aGL * L := Nat.add_mul _ _ _
    omega
  have hLogPartT : (cLog + 2 * cT_M * aGL) * L ≤
      (cLog + 2 * cT_M * aGL) * aLT * Tn + (cLog + 2 * cT_M * aGL) * bLT :=
    calc (cLog + 2 * cT_M * aGL) * L
        ≤ (cLog + 2 * cT_M * aGL) * (aLT * Tn + bLT) := Nat.mul_le_mul_left _ hLT
      _ = (cLog + 2 * cT_M * aGL) * aLT * Tn + (cLog + 2 * cT_M * aGL) * bLT := by
          rw [Nat.mul_add, Nat.mul_assoc (cLog + 2 * cT_M * aGL) aLT Tn]
  have hExp : cT_tot * Tn =
      cT_subB * Tn + cT_subG * Tn + cT_subT * Tn + 2 * (cT_M * Tn) +
      (24 + 10 * aGB + 10 * bGB + 24) * aT * Tn + (cLog + 2 * cT_M * aGL) * aLT * Tn := by
    dsimp [cT_tot]
    simp only [Nat.add_mul, Nat.mul_assoc]
  omega

/-- **Ruzzo (1981), Theorem 1a (`U_E^*`-Uniform Circuits → `ATISP(O(T), O(log Z))`):**
Every `U_E^*`-uniform circuit family `F` of size `≤ Z(n)` and depth `≤ T(n)` (with constructible
block width `B_step(n) = Θ(log Z(n))`, gate-bit bound `G(n) = Θ(log Z(n))`, and depth bound
`T_bound(n) = O(T(n))`, assuming `log Z ≤ O(T)`) is decided in `ATISP(O(T), O(log Z))`. -/
theorem ruzzo81_uniform_circuit_to_atm
    {F : CircuitFamily} {Z T B_step G T_bound : Nat → Nat}
    (hSize : ∀ n, (F n).size ≤ Z n)
    (hDepth : ∀ n, (F n).depth ≤ T_bound n)
    (hUnif : IsUEStarUniform F Z T)
    (subB : BoundSubroutine T (logBound Z) B_step)
    (subG : BoundSubroutine T (logBound Z) G)
    (subT : BoundSubroutine T (logBound Z) T_bound)
    (hB_range : ∀ n, 1 ≤ B_step n ∧ B_step n ≤ bitWidth (Z n))
    (hG_lo : ∀ n, logBound Z n ≤ G n)
    (hG_hi_B : ∃ a b, ∀ n, G n ≤ a * B_step n + b)
    (hG_hi_log : ∃ a b, ∀ n, G n ≤ a * logBound Z n + b)
    (hT_hi : ∃ a b, ∀ n, T_bound n ≤ a * T n + b)
    (hT_sp : ∃ a b, ∀ n, bitWidth (T_bound n) ≤ a * logBound Z n + b)
    (hLog_le_T : ∃ a b, ∀ n, logBound Z n ≤ a * T n + b) :
    InATISP T (logBound Z) (fun x => (F x.length).eval (wordToVec x)) := by
  obtain ⟨M, cT_M, dT_M, cS_M, dS_M, hReg, hni, hdec⟩ := hUnif
  obtain ⟨aGB, bGB, hGB⟩ := hG_hi_B
  obtain ⟨aGL, bGL, hGL⟩ := hG_hi_log
  obtain ⟨aT, bT, hT⟩ := hT_hi
  obtain ⟨aTS, bTS, hTS⟩ := hT_sp
  obtain ⟨aLT, bLT, hLT⟩ := hLog_le_T
  let R₀ := M.numRegs
  let subR := max subB.numRegs (max subG.numRegs subT.numRegs)
  let R := R₀ + 10 + subR
  have hR7 : 7 ≤ R₀ := hReg
  have hSubB : subB.numRegs ≤ subR := le_max_left _ _
  have hSubG : subG.numRegs ≤ subR := le_trans (le_max_left _ _) (le_max_right _ _)
  have hSubT : subT.numRegs ≤ subR := le_trans (le_max_right _ _) (le_max_right _ _)
  let r0 : Fin R := ⟨0, by omega⟩
  let rRemB : Fin R := ⟨R₀ + 3, by omega⟩
  let rRemD : Fin R := ⟨R₀ + 5, by omega⟩
  let rB : Fin R := ⟨R₀ + 6, by omega⟩
  let rG : Fin R := ⟨R₀ + 7, by omega⟩
  let rSub0 : Fin R := ⟨R₀ + 10, by have := subB.numRegs_pos; omega⟩
  let mapM : Fin M.numRegs → Fin R := fun r => ⟨r.1, by omega⟩
  let mapB : Fin subB.numRegs → Fin R := fun r => ⟨R₀ + 10 + r.1, by omega⟩
  let mapG : Fin subG.numRegs → Fin R := fun r => ⟨R₀ + 10 + r.1, by omega⟩
  let mapT : Fin subT.numRegs → Fin R := fun r => ⟨R₀ + 10 + r.1, by omega⟩
  have hinj_shift : ∀ {sR : Nat} (f : Fin sR → Fin R), (∀ a, (f a).1 = R₀ + 10 + a.1) → Function.Injective f :=
    fun f hf _ _ h => Fin.ext (by have h1 := congrArg Fin.val h; rw [hf, hf] at h1; omega)
  have hinjM : Function.Injective mapM := fun _ _ h => Fin.ext (by simpa [mapM] using congrArg Fin.val h)
  have hinjB : Function.Injective mapB := hinj_shift mapB (fun _ => rfl)
  have hinjG : Function.Injective mapG := hinj_shift mapG (fun _ => rfl)
  have hinjT : Function.Injective mapT := hinj_shift mapT (fun _ => rfl)
  let oB := 1
  let oBPost := oB + subB.prog.length
  let oG := oBPost + 2
  let oGPost := oG + subG.prog.length
  let oT := oGPost + 1
  let oTPost := oT + subT.prog.length
  let oCore := oTPost + 1
  let oM := oCore + 92
  let ps0 : List (Instr R) := [.loadLen r0 oB]
  let ps1 : List (Instr R) := relocateSub subB.prog mapB oB oBPost
  let ps2 : List (Instr R) := [.copy rB rSub0 (oBPost + 1), .copy rRemB rB oG]
  let ps3 : List (Instr R) := relocateSub subG.prog mapG oG oGPost
  let ps4 : List (Instr R) := [.copy rG rSub0 oT]
  let ps5 : List (Instr R) := relocateSub subT.prog mapT oT oTPost
  let ps6 : List (Instr R) := [.copy rRemD rSub0 (oCore + 51)]
  let pStart : List (Instr R) := ps0 ++ ps1 ++ ps2 ++ ps3 ++ ps4 ++ ps5 ++ ps6
  let pCore : List (Instr R) := evalCircuitCore R₀ R hR7 (by omega) oCore
  let H : RuzzoATM := ⟨R, (pStart ++ pCore) ++ M.relocateProg mapM oM⟩
  let cS_tot := max (max subB.cS (max subG.cS subT.cS)) (max (cS_M * (1 + aGL)) (max (aGL + 2) aTS))
  let dS_tot := max (max subB.dS (max subG.dS subT.dS)) (max (cS_M * (bGL + 3) + dS_M) (max (bGL + 4) (bTS + 4)))
  let cLog := 20 * aGL + 4 * aGB + 4 * bGB + 50
  let cT_tot := subB.cT + subG.cT + subT.cT + 2 * cT_M +
    (24 + 10 * aGB + 10 * bGB + 24) * aT + (cLog + 2 * cT_M * aGL) * aLT
  let dT_tot := subB.dT + subG.dT + subT.dT + 2 * (cT_M * (bGL + 3) + dT_M) +
    (24 + 10 * aGB + 10 * bGB + 24) * bT + (cLog + 2 * cT_M * aGL) * bLT + 20 * bGL + 160
  refine ⟨H, cT_tot, dT_tot, cS_tot, dS_tot, ?_⟩
  intro x
  let n := x.length
  let S := cS_tot * logBound Z n + dS_tot
  let B := B_step n
  let Gv := G n
  let Tv := T_bound n
  have hB1 : 1 ≤ B := (hB_range n).1
  have hBZ : B ≤ bitWidth (Z n) := (hB_range n).2
  have hGZ : bitWidth (Z n) ≤ Gv := by have := hG_lo n; unfold logBound at this; dsimp [Gv]; omega
  have hGn : bitWidth n ≤ Gv := by have := hG_lo n; unfold logBound at this; dsimp [Gv]; omega
  have hGS : Gv + 1 ≤ S := by
    have h1 := hGL n; have h2 : aGL + 2 ≤ cS_tot := by dsimp [cS_tot]; omega
    have h3 : bGL + 4 ≤ dS_tot := by dsimp [dS_tot]; omega
    have h4 := Nat.mul_le_mul_right (logBound Z n) (by omega : aGL ≤ cS_tot)
    dsimp [S, Gv]; omega
  have hS4 : 4 ≤ S := by
    have h : bGL + 4 ≤ dS_tot := by dsimp [dS_tot]; omega
    dsimp [S]; omega
  have hTS_le : bitWidth Tv ≤ S := by
    have h1 := hTS n; have h2 : aTS ≤ cS_tot := by dsimp [cS_tot]; omega
    have h3 : bTS + 4 ≤ dS_tot := by dsimp [dS_tot]; omega
    have h4 := Nat.mul_le_mul_right (logBound Z n) h2; dsimp [S, Tv]; omega
  have hS_M : cS_M * (logBound Z n + max 3 Gv) + dS_M ≤ S :=
    ruzzo81_space_M_le cS_M aGL bGL dS_M (logBound Z n) Gv cS_tot dS_tot (hGL n)
      (by dsimp [cS_tot]; omega) (by dsimp [dS_tot]; omega)
  have hpStartLen : pStart.length = oCore := by
    simp [pStart, ps0, ps1, ps2, ps3, ps4, ps5, ps6, oCore, oTPost, oT, oGPost, oG, oBPost, oB]; omega
  have hbStartCore : HasBlock H 0 (pStart ++ pCore) := (hasBlock_self H).append_left
  have hbStart : HasBlock H 0 pStart := hbStartCore.append_left
  have hbCore : HasBlock H oCore pCore := by
    have h1 := hbStartCore.append_right; rwa [Nat.zero_add, hpStartLen] at h1
  have hembM : EmbedsAt H M mapM oM := by
    have hlen : (pStart ++ pCore).length = oM := by simp [hpStartLen, pCore, oM]
    have hE := embedsAt_of_split (H := H) (M := M) hinjM (pStart ++ pCore) [] (by rw [hlen]; simp [H])
    rwa [hlen] at hE
  let tM := cT_M * (T n + max 3 Gv) + dT_M
  let E : EvalEnv := {
    F := F, Z := Z, H := H, R₀ := R₀, hR7 := hR7, hR := by dsimp [H, R]; omega, oCore := oCore,
    x := x, S := S, B := B, Gv := Gv, tM := tM, hSize := hSize n,
    hB1 := hB1, hBZ := hBZ, hGZ := hGZ, hGn := hGn, hGS := hGS, hS4 := hS4, hbCore := hbCore,
    hCallM := fun q regs hqn hqb hsp hq7 hqhi => by
      obtain ⟨hh, hsb, hev⟩ := hdec q
      have ht_le : cT_M * (T q.inputLen + q.bitSize) + dT_M ≤ tM := by
        rw [hqn]; exact Nat.add_le_add_right (Nat.mul_le_mul_left cT_M (Nat.add_le_add_left hqb _)) dT_M
      have hs_le : cS_M * (logBound Z q.inputLen + q.bitSize) + dS_M ≤ S := by
        rw [hqn]
        exact le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left cS_M (Nat.add_le_add_left hqb _)) dS_M) hS_M
      have hh' := M.haltsIn_mono hh ht_le
      have hsb' := M.spaceBoundedRun_mono_space (M.spaceBoundedRun_mono_fuel_of_haltsIn hh hsb ht_le) hs_le
      have hev' := (M.eval_eq_of_haltsIn hh ht_le).trans hev
      have hxlen : (List.replicate q.inputLen false).length = x.length := by simp [hqn]
      have hh_x := (M.haltsIn_congr_len hxlen _ _).mp hh'
      have hsb_x := (M.spaceBoundedRun_congr_len hxlen _ _ _).mp hsb'
      have hev_x := (M.eval_noInputReads hni hxlen _ _).symm.trans hev'
      have hreg_eq : (fun r => regs (mapM r)) = (initQueryCfg M.numRegs q).2 := by
        funext ⟨i, hi⟩; simp only [initQueryCfg]
        split_ifs with hlt
        · exact hq7 i hlt
        · exact hqhi i hi (by unfold queryArity at hlt; omega)
      have hct : oCore + 92 = clampTarget M.prog.length oM 0 := by
        by_cases hp : 0 < M.prog.length
        · simp [clampTarget, hp, oM]
        · have h0 : M.prog.length = 0 := by omega
          simp [clampTarget, h0, oM]
      rw [hct, embed_haltsIn hembM, hreg_eq, embed_eval hembM, hreg_eq]
      exact ⟨hh_x, embed_spaceBoundedRun hembM x S tM 0 regs (fun r _ => hsp r) (by rwa [hreg_eq]), hev_x⟩
  }
  -- Startup chain `pStart`
  have hS_sub : ∀ c d, c ≤ cS_tot → d ≤ dS_tot → c * logBound Z n + d ≤ S := fun c d hc hd => by
    have := Nat.mul_le_mul_right (logBound Z n) hc; dsimp [S]; omega
  have hbP5 : HasBlock H 0 (ps0 ++ ps1 ++ ps2 ++ ps3 ++ ps4 ++ ps5) := hbStart.append_left
  have hbP4 : HasBlock H 0 (ps0 ++ ps1 ++ ps2 ++ ps3 ++ ps4) := hbP5.append_left
  have hbP3 : HasBlock H 0 (ps0 ++ ps1 ++ ps2 ++ ps3) := hbP4.append_left
  have hbP2 : HasBlock H 0 (ps0 ++ ps1 ++ ps2) := hbP3.append_left
  have hbP1 : HasBlock H 0 (ps0 ++ ps1) := hbP2.append_left
  have hbS0 : H.prog[0]? = some (.loadLen r0 oB) := by simpa [ps0] using hbP1.append_left 0 (by simp [ps0])
  have hbSubB : HasBlock H oB (relocateSub subB.prog mapB oB oBPost) := by
    simpa [ps0, ps1, oB] using hbP1.append_right
  have hlen1 : (ps0 ++ ps1).length = oBPost := by simp [ps0, ps1, oBPost, oB]; omega
  have hbBPost0 : H.prog[oBPost]? = some (.copy rB rSub0 (oBPost + 1)) := by
    simpa [hlen1, ps2] using hbP2.append_right 0 (by simp [ps2])
  have hbBPost1 : H.prog[oBPost + 1]? = some (.copy rRemB rB oG) := by
    simpa [hlen1, ps2] using hbP2.append_right 1 (by simp [ps2])
  have hlen2 : (ps0 ++ ps1 ++ ps2).length = oG := by simp [ps0, ps1, ps2, oG, oBPost, oB]; omega
  have hbSubG : HasBlock H oG (relocateSub subG.prog mapG oG oGPost) := by
    have h := hbP3.append_right; rwa [Nat.zero_add, hlen2] at h
  have hlen3 : (ps0 ++ ps1 ++ ps2 ++ ps3).length = oGPost := by
    simp [ps0, ps1, ps2, ps3, oGPost, oG, oBPost, oB]; omega
  have hbGPost : H.prog[oGPost]? = some (.copy rG rSub0 oT) := by
    have h := hbP4.append_right 0 (by simp [ps4]); rwa [Nat.zero_add, hlen3, Nat.add_zero] at h
  have hlen4 : (ps0 ++ ps1 ++ ps2 ++ ps3 ++ ps4).length = oT := by
    simp [ps0, ps1, ps2, ps3, ps4, oT, oGPost, oG, oBPost, oB]; omega
  have hbSubT : HasBlock H oT (relocateSub subT.prog mapT oT oTPost) := by
    have h := hbP5.append_right; rwa [Nat.zero_add, hlen4] at h
  have hlen5 : (ps0 ++ ps1 ++ ps2 ++ ps3 ++ ps4 ++ ps5).length = oTPost := by
    simp [ps0, ps1, ps2, ps3, ps4, ps5, oTPost, oT, oGPost, oG, oBPost, oB]; omega
  have hbTPost : H.prog[oTPost]? = some (.copy rRemD rSub0 (oCore + 51)) := by
    have h := hbStart.append_right 0 (by simp [ps6]); rwa [Nat.zero_add, hlen5, Nat.add_zero] at h
  have hsp0 : Cfg.InSpace S (initWordCfg R) := fun _ => Nat.two_pow_pos S
  let rInit1 := updateReg (fun _ : Fin R => 0) r0 n
  have sInit0 : H.DetRunsTo n S 1 (initWordCfg R) (oB, rInit1) :=
    RuzzoATM.DetRunsTo.single hsp0 (H.stepNext_loadLen hbS0)
  have hsp1 : Cfg.InSpace S (oB, rInit1) :=
    inSpace_update hsp0 (Nat.lt_of_lt_of_le (lt_two_pow_bitWidth n) (Nat.pow_le_pow_right (by omega) (by omega)))
  obtain ⟨tB, rBEnd, htB, hrBOut, hrBOther, hspBEnd, sSubB⟩ :=
    subB.embed (H := H) (n := n) (S' := S) hinjB hbSubB rInit1
      (hS_sub _ _ (by dsimp [cS_tot]; omega) (by dsimp [dS_tot]; omega)) hsp1
  let rAfterB1 := updateReg rBEnd rB B
  let rAfterB2 := updateReg rAfterB1 rRemB B
  have hB_lt_S : B < 2 ^ S := E.b_lt_pow (le_refl B)
  have sB1 : H.DetRunsTo n S 1 (oBPost, rBEnd) (oBPost + 1, rAfterB1) :=
    RuzzoATM.DetRunsTo.single hspBEnd (by
      rw [H.stepNext_copy hbBPost0]
      exact congrArg (StepKind.det ∘ (oBPost + 1, ·)) (congrArg (updateReg rBEnd rB) hrBOut))
  have hspB1 : Cfg.InSpace S (oBPost + 1, rAfterB1) := inSpace_update hspBEnd hB_lt_S
  have sB2 : H.DetRunsTo n S 1 (oBPost + 1, rAfterB1) (oG, rAfterB2) :=
    RuzzoATM.DetRunsTo.single hspB1 (by rw [H.stepNext_copy hbBPost1]; simp [rAfterB2, rAfterB1, updateReg_same])
  have hspB2 : Cfg.InSpace S (oG, rAfterB2) := inSpace_update hspB1 hB_lt_S
  obtain ⟨tG, rGEnd, htG, hrGOut, hrGOther, hspGEnd, sSubG⟩ :=
    subG.embed (H := H) (n := n) (S' := S) hinjG hbSubG rAfterB2
      (hS_sub _ _ (by dsimp [cS_tot]; omega) (by dsimp [dS_tot]; omega)) hspB2
  let rAfterG := updateReg rGEnd rG Gv
  have sG1 : H.DetRunsTo n S 1 (oGPost, rGEnd) (oT, rAfterG) :=
    RuzzoATM.DetRunsTo.single hspGEnd (by
      rw [H.stepNext_copy hbGPost]
      exact congrArg (StepKind.det ∘ (oT, ·)) (congrArg (updateReg rGEnd rG) hrGOut))
  have hspG1 : Cfg.InSpace S (oT, rAfterG) :=
    inSpace_update hspGEnd (Nat.lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right (by omega) (by omega)))
  obtain ⟨tT, rTEnd, htT, hrTOut, hrTOther, hspTEnd, sSubT⟩ :=
    subT.embed (H := H) (n := n) (S' := S) hinjT hbSubT rAfterG
      (hS_sub _ _ (by dsimp [cS_tot]; omega) (by dsimp [dS_tot]; omega)) hspG1
  let rEnd := updateReg rTEnd rRemD Tv
  have sT1 : H.DetRunsTo n S 1 (oTPost, rTEnd) (oCore + 51, rEnd) :=
    RuzzoATM.DetRunsTo.single hspTEnd (by
      rw [H.stepNext_copy hbTPost]
      exact congrArg (StepKind.det ∘ (oCore + 51, ·)) (congrArg (updateReg rTEnd rRemD) hrTOut))
  have hspEnd : Cfg.InSpace S (oCore + 51, rEnd) :=
    inSpace_update hspTEnd (Nat.lt_of_lt_of_le (lt_two_pow_bitWidth Tv) (Nat.pow_le_pow_right (by omega) hTS_le))
  have hnotMap : ∀ (r : Fin R) {sR : Nat} (f : Fin sR → Fin R),
      r.1 < R₀ + 10 → (∀ m, (f m).1 = R₀ + 10 + m.1) → ∀ m, f m ≠ r :=
    fun r {_} f hr hf m h => by have := congrArg Fin.val h; rw [hf] at this; omega
  have hpres : ∀ r : Fin R, r.1 < R₀ + 10 → r ≠ rRemD → r ≠ rG → r ≠ rRemB → r ≠ rB →
      rEnd r = rInit1 r := by
    intro r hr hRD hG' hRB hB'
    dsimp [rEnd]; rw [updateReg_ne _ hRD, hrTOther r (hnotMap r mapT hr (fun _ => rfl))]
    dsimp [rAfterG]; rw [updateReg_ne _ hG', hrGOther r (hnotMap r mapG hr (fun _ => rfl))]
    dsimp [rAfterB2, rAfterB1]
    rw [updateReg_ne _ hRB, updateReg_ne _ hB', hrBOther r (hnotMap r mapB hr (fun _ => rfl))]
  have hpres0 : ∀ r : Fin R, r.1 < R₀ + 10 → r.1 ≠ R₀ + 5 → r.1 ≠ R₀ + 7 → r.1 ≠ R₀ + 3 →
      r.1 ≠ R₀ + 6 → rEnd r = rInit1 r := fun r hr h5 h7 h3 h6 =>
    hpres r hr (Fin.ne_of_val_ne h5) (Fin.ne_of_val_ne h7) (Fin.ne_of_val_ne h3) (Fin.ne_of_val_ne h6)
  have hpres_low : ∀ r : Fin R, r.1 < R₀ + 3 → rEnd r = rInit1 r := fun r hr =>
    hpres0 r (by omega) (by omega) (by omega) (by omega) (by omega)
  have hrInit0 : ∀ r : Fin R, 1 ≤ r.1 → r.1 < R₀ + 3 → rEnd r = 0 := fun r h1 h2 => by
    rw [hpres_low r h2]; dsimp [rInit1]; rw [updateReg_ne _ (Fin.ne_of_val_ne (by dsimp [r0]; omega))]
  have hclEnd : E.Clean rEnd := by
    refine ⟨?_, ?_, ?_, fun i hi hi7 =>
      hrInit0 ⟨i, Nat.lt_of_lt_of_le hi (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))⟩
        (Nat.le_trans (by decide : 1 ≤ 7) hi7) (Nat.lt_trans hi (Nat.lt_add_of_pos_right (by decide : 0 < 3)))⟩
    · change rEnd r0 = n; rw [hpres_low r0 (by dsimp [r0]; omega)]; simp [rInit1]
    · change rEnd rB = B
      dsimp [rEnd]; rw [updateReg_ne _ (Fin.ne_of_val_ne (by dsimp [rB, rRemD]; omega)),
        hrTOther rB (hnotMap rB mapT (by dsimp [rB]; omega) (fun _ => rfl))]
      dsimp [rAfterG]; rw [updateReg_ne _ (Fin.ne_of_val_ne (by dsimp [rB, rG]; omega)),
        hrGOther rB (hnotMap rB mapG (by dsimp [rB]; omega) (fun _ => rfl))]
      dsimp [rAfterB2, rAfterB1]
      rw [updateReg_ne _ (Fin.ne_of_val_ne (by dsimp [rB, rRemB]; omega)), updateReg_same]
    · change rEnd rG = Gv
      dsimp [rEnd]; rw [updateReg_ne _ (Fin.ne_of_val_ne (by dsimp [rG, rRemD]; omega)),
        hrTOther rG (hnotMap rG mapT (by dsimp [rG]; omega) (fun _ => rfl))]
      dsimp [rAfterG]; rw [updateReg_same]
  have hRunLoop := E.evalLoop Tv 0 [] true rEnd hclEnd hspEnd
    (hrInit0 E.rAnc (by dsimp [E]; omega) (by dsimp [E]; omega))
    (by rw [hrInit0 E.rPRev (by dsimp [E]; omega) (by dsimp [E]; omega)]; rfl)
    (hrInit0 E.rPLen (by dsimp [E]; omega) (by dsimp [E]; omega))
    (by change rEnd rRemB = B - [].length
        dsimp [rEnd]; rw [updateReg_ne _ (Fin.ne_of_val_ne (by dsimp [rRemB, rRemD]; omega)),
          hrTOther rRemB (hnotMap rRemB mapT (by dsimp [rRemB]; omega) (fun _ => rfl))]
        dsimp [rAfterG]; rw [updateReg_ne _ (Fin.ne_of_val_ne (by dsimp [rRemB, rG]; omega)),
          hrGOther rRemB (hnotMap rRemB mapG (by dsimp [rRemB]; omega) (fun _ => rfl))]
        dsimp [rAfterB2]; rw [updateReg_same])
    hB1
    (by rw [hpres0 E.rPol (by dsimp [E]; omega) (by dsimp [E]; omega) (by dsimp [E]; omega)
          (by dsimp [E]; omega) (by dsimp [E]; omega)]
        dsimp [rInit1]; rw [updateReg_ne _ (Fin.ne_of_val_ne (by dsimp [E, r0]; omega))])
    (by change rEnd rRemD = Tv; dsimp [rEnd]; rw [updateReg_same]) (Nat.two_pow_pos Gv)
  have hStartLift := (((((((sInit0.trans sSubB).trans sB1).trans sB2).trans sSubG).trans sG1).trans
    sSubT).trans sT1).lift (x := x) (t₂ := E.budget Tv 0)
  have hTimeBound : 1 + tB + 1 + 1 + tG + 1 + tT + 1 + E.budget Tv 0 ≤ cT_tot * T n + dT_tot := by
    have hbud0 : E.budget Tv 0 = E.tLeaf + E.tBlk + Tv * 14 + (Tv / B) * E.tBlk := by
      dsimp [EvalEnv.budget, EvalEnv.tStep, E]
    have hLeafBlk : 5 + E.tLeaf + E.tBlk ≤ 17 * Gv + 40 + tM := by
      clear * - hBZ hGZ
      dsimp [EvalEnv.tLeaf, EvalEnv.tVerLeaf, EvalEnv.tCallPath, EvalEnv.tCallKind, EvalEnv.tBlk, E]
      have : B ≤ Gv := le_trans hBZ hGZ; omega
    have hSum : 1 + tB + 1 + 1 + tG + 1 + tT + 1 + E.budget Tv 0 ≤
        tB + tG + tT + (17 * Gv + 40 + tM) + Tv * 14 + (Tv / B) * (4 * Gv + 12) := by
      clear * - hbud0 hLeafBlk
      rw [hbud0]; change 1 + tB + 1 + 1 + tG + 1 + tT + 1 +
        (E.tLeaf + E.tBlk + Tv * 14 + Tv / B * (4 * Gv + 12)) ≤ _; omega
    exact le_trans hSum (ruzzo81_timeBound_le subB.cT subG.cT subT.cT subB.dT subG.dT subT.dT
      cT_M dT_M aGB bGB aGL bGL aT bT aLT bLT B Gv Tv (T n) (logBound Z n) tM tB tG tT
      hB1 htB htG htT (hGB n) (hGL n) (hT n) (hLT n) rfl)
  have hfp0 : (F n).followPath 0 [] = some 0 := by simp [RuzzoCircuit.followPath, (F n).size_pos]
  refine ⟨H.haltsIn_mono (hStartLift.1.mpr hRunLoop.1) hTimeBound,
    H.spaceBoundedRun_mono_fuel_of_haltsIn (hStartLift.1.mpr hRunLoop.1) (hStartLift.2.1.mpr hRunLoop.2.1) hTimeBound,
    ?_⟩
  rw [H.eval_eq_of_haltsIn (hStartLift.1.mpr hRunLoop.1) hTimeBound, hStartLift.2.2]
  simpa [RuzzoCircuit.eval] using hRunLoop.2.2.1 0 hfp0 (hDepth n)

/-! ## Section 3: Bit-Reversal, Bitwise-Complement, and Unary-Addition Building Blocks -/

/-- `peelRevVal` is affine in its initial accumulator `dst`. -/
theorem peelRevVal_acc (k src dst : Nat) :
    peelRevVal k src dst = 2 ^ k * dst + peelRevVal k src 0 := by
  induction k generalizing src dst with
  | zero => simp [peelRevVal]
  | succ k ih =>
    simp only [peelRevVal, Nat.mul_zero, Nat.zero_add]
    rw [ih (src / 2) (2 * dst + src % 2), ih (src / 2) (src % 2), Nat.pow_succ,
      Nat.mul_comm (2 ^ k) 2, Nat.mul_assoc, Nat.mul_add (2 ^ k) (2 * dst) (src % 2),
      Nat.mul_left_comm (2 ^ k) 2 dst, Nat.add_assoc]

/-- `peelRevVal` depends only on `src % 2 ^ k`. -/
theorem peelRevVal_mod (k src dst : Nat) :
    peelRevVal k (src % 2 ^ k) dst = peelRevVal k src dst := by
  induction k generalizing src dst with
  | zero => simp [peelRevVal]
  | succ k ih =>
    have hdiv : src % 2 ^ (k + 1) / 2 = src / 2 % 2 ^ k := by
      rw [Nat.pow_succ, Nat.mod_mul_left_div_self]
    have hmod : src % 2 ^ (k + 1) % 2 = src % 2 := by
      rw [Nat.pow_succ, Nat.mod_mul_left_mod]
    simp only [peelRevVal, hdiv, hmod]
    exact ih (src / 2) (2 * dst + src % 2)

/-- Double bit-reversal of `k` bits recovers `src % 2 ^ k`. -/
theorem peelRevVal_invol (k src : Nat) :
    peelRevVal k (peelRevVal k src 0) 0 = src % 2 ^ k := by
  induction k generalizing src with
  | zero => simp [peelRevVal, Nat.mod_one]
  | succ k ih =>
    have hstep : peelRevVal (k + 1) src 0 = 2 ^ k * (src % 2) + peelRevVal k (src / 2) 0 := by
      simpa [peelRevVal] using peelRevVal_acc k (src / 2) (src % 2)
    have hlt : peelRevVal k (src / 2) 0 < 2 ^ k := by
      simpa using peelRevVal_lt k (src / 2) 0
    have hsplit : ∀ (m b r : Nat), b < 2 → r < 2 ^ m →
        peelRevVal (m + 1) (2 ^ m * b + r) 0 = 2 * peelRevVal m r 0 + b := by
      intro m
      induction m with
      | zero =>
        intro b r hb hr
        have hr0 : r = 0 := by omega
        subst hr0; simp [peelRevVal, Nat.mod_eq_of_lt hb]
      | succ m ihm =>
        intro b r hb hr
        have hrw : 2 ^ (m + 1) * b + r = r + 2 * (2 ^ m * b) := by
          rw [Nat.pow_succ, Nat.mul_comm (2 ^ m) 2, Nat.mul_assoc, Nat.add_comm]
        have hdiv : (2 ^ (m + 1) * b + r) / 2 = 2 ^ m * b + r / 2 := by
          rw [hrw, Nat.add_mul_div_left _ _ (by omega)]; omega
        have hmod : (2 ^ (m + 1) * b + r) % 2 = r % 2 := by
          rw [hrw, Nat.add_mul_mod_self_left]
        have hr2 : r / 2 < 2 ^ m := by rw [Nat.pow_succ] at hr; omega
        conv_lhs => unfold peelRevVal
        rw [hdiv, hmod, Nat.mul_zero, Nat.zero_add,
          peelRevVal_acc (m + 1) (2 ^ m * b + r / 2) (r % 2), ihm b (r / 2) hb hr2]
        conv_rhs => unfold peelRevVal
        rw [Nat.mul_zero, Nat.zero_add, peelRevVal_acc m (r / 2) (r % 2), Nat.pow_succ]
        rw [Nat.mul_add 2 (2 ^ m * (r % 2)) (peelRevVal m (r / 2) 0),
          Nat.mul_left_comm 2 (2 ^ m) (r % 2), Nat.mul_assoc]
        omega
    rw [hstep, hsplit k (src % 2) (peelRevVal k (src / 2) 0) (Nat.mod_lt _ (by omega)) hlt, ih (src / 2)]
    have hdivmod : src % 2 ^ (k + 1) = src % 2 + 2 * (src / 2 % 2 ^ k) := by
      rw [Nat.pow_succ, Nat.mul_comm (2 ^ k) 2, Nat.mod_mul]
    omega

/-- Double bit-reversal into an accumulator `acc` shifts `acc` left by `k` and appends `src % 2 ^ k`. -/
theorem peelRevVal_invol_acc (k src acc : Nat) :
    peelRevVal k (peelRevVal k src 0) acc = 2 ^ k * acc + src % 2 ^ k := by
  rw [peelRevVal_acc, peelRevVal_invol]

/-- Helper function peeling `k` inverted LSB bits from `src` into `dst`. -/
def peelNotVal : Nat → Nat → Nat → Nat
  | 0, _, dst => dst
  | k + 1, src, dst => peelNotVal k (src / 2) (2 * dst + (1 - src % 2))

/-- `peelNotVal` and `peelRevVal` sum to `2 ^ k - 1` when starting from `0`. -/
theorem peelNotVal_add_peelRevVal (k src : Nat) :
    peelNotVal k src 0 + peelRevVal k src 0 = 2 ^ k - 1 := by
  have hgen : ∀ (k src a b : Nat),
      peelNotVal k src a + peelRevVal k src b = 2 ^ k * (a + b) + (2 ^ k - 1) := by
    intro k
    induction k with
    | zero => intro src a b; simp [peelNotVal, peelRevVal]
    | succ k ih =>
      intro src a b
      simp only [peelNotVal, peelRevVal]
      rw [ih (src / 2) (2 * a + (1 - src % 2)) (2 * b + src % 2)]
      have hmod : src % 2 ≤ 1 := Nat.le_of_lt_succ (Nat.mod_lt _ (by omega))
      have hpos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      rw [Nat.pow_succ]
      have h1 : 2 * a + (1 - src % 2) + (2 * b + src % 2) = 2 * (a + b) + 1 := by omega
      have h2 : 2 ^ k * (2 * (a + b) + 1) = 2 ^ k * 2 * (a + b) + 2 ^ k := by
        rw [Nat.mul_add, Nat.mul_one, Nat.mul_assoc]
      rw [h1, h2]; omega
  simpa using hgen k src 0 0

/-- Bit-reversing the bitwise complement yields `(2 ^ k - 1) - (src % 2 ^ k)`. -/
theorem peelRevVal_peelNotVal (k src : Nat) :
    peelRevVal k (peelNotVal k src 0) 0 = (2 ^ k - 1) - src % 2 ^ k := by
  have hcomp : ∀ (k a b : Nat), a + b = 2 ^ k - 1 →
      peelRevVal k a 0 + peelRevVal k b 0 = 2 ^ k - 1 := by
    intro k
    induction k with
    | zero => intro a b _; simp [peelRevVal]
    | succ k ih =>
      intro a b hab
      have hpos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      have hmod : a % 2 + b % 2 = 1 := by rw [Nat.pow_succ] at hab; omega
      have hdiv : a / 2 + b / 2 = 2 ^ k - 1 := by rw [Nat.pow_succ] at hab; omega
      simp only [peelRevVal, Nat.mul_zero, Nat.zero_add]
      rw [peelRevVal_acc k (a / 2) (a % 2), peelRevVal_acc k (b / 2) (b % 2)]
      have hrec := ih (a / 2) (b / 2) hdiv
      have hsum : 2 ^ k * (a % 2) + 2 ^ k * (b % 2) = 2 ^ k := by
        rw [← Nat.mul_add, hmod, Nat.mul_one]
      rw [Nat.pow_succ]; omega
  have h1 := hcomp k (peelNotVal k src 0) (peelRevVal k src 0) (peelNotVal_add_peelRevVal k src)
  rw [peelRevVal_invol] at h1
  omega

/-- Deterministic 4-instruction unary addition block (`dst := dst + src`, `tmp := 0`). -/
def addLoopBlock {R : Nat} (dst src tmp : Fin R) (off qDone : Nat) : List (Instr R) := [
  .copy tmp src (off + 1),
  .branchZero tmp qDone (off + 2),
  .dec tmp (off + 3),
  .inc dst (off + 1)
]

/-- Exact specification of `addLoopBlock`: adds `regs src` into `dst` in `3 * regs src + 2` steps. -/
theorem addLoopBlock_spec {H : RuzzoATM} {off qDone n S : Nat} {dst src tmp : Fin H.numRegs}
    (hdt : dst ≠ tmp) (hb : HasBlock H off (addLoopBlock dst src tmp off qDone))
    (regs : Fin H.numRegs → Nat) (hsp : Cfg.InSpace S (off, regs))
    (hfit : regs dst + regs src < 2 ^ S) :
    H.DetRunsTo n S (3 * regs src + 2) (off, regs)
      (qDone, updateReg (updateReg regs tmp 0) dst (regs dst + regs src)) := by
  have p1 : H.prog[off + 1]? = some (.branchZero tmp qDone (off + 2)) := hb 1 (by simp [addLoopBlock])
  have hloop : ∀ (k : Nat) (r : Fin H.numRegs → Nat), r tmp = k → Cfg.InSpace S (off + 1, r) →
      r dst + k < 2 ^ S →
      H.DetRunsTo n S (3 * k + 1) (off + 1, r)
        (qDone, updateReg (updateReg r tmp 0) dst (r dst + k)) := by
    intro k
    induction k with
    | zero =>
      intro r htmp hrsp _
      have s1 : H.DetRunsTo n S 1 (off + 1, r) (qDone, r) :=
        RuzzoATM.DetRunsTo.single hrsp (by rw [H.stepNext_branchZero p1, htmp]; simp)
      have hfin : updateReg (updateReg r tmp 0) dst (r dst + 0) = r := by
        rw [Nat.add_zero, ← htmp, updateReg_self, updateReg_self]
      rwa [hfin]
    | succ k ih =>
      intro r htmp hrsp hkf
      have s1 : H.DetRunsTo n S 1 (off + 1, r) (off + 2, r) :=
        RuzzoATM.DetRunsTo.single hrsp (by rw [H.stepNext_branchZero p1, htmp]; simp)
      have s2 : H.DetRunsTo n S 1 (off + 2, r) (off + 3, updateReg r tmp k) :=
        RuzzoATM.DetRunsTo.single hrsp
          (by rw [H.stepNext_dec (hb 2 (by simp [addLoopBlock])), htmp, Nat.add_sub_cancel])
      have hsp3 : Cfg.InSpace S (off + 3, updateReg r tmp k) :=
        inSpace_update hrsp (by have hlt : r tmp < 2 ^ S := hrsp tmp; rw [htmp] at hlt; omega)
      let r1 := updateReg (updateReg r tmp k) dst (r dst + 1)
      have s3 : H.DetRunsTo n S 1 (off + 3, updateReg r tmp k) (off + 1, r1) :=
        RuzzoATM.DetRunsTo.single hsp3 (by
          rw [H.stepNext_inc (hb 3 (by simp [addLoopBlock])), updateReg_ne _ hdt])
      have hsp1 : Cfg.InSpace S (off + 1, r1) := inSpace_update hsp3 (by omega)
      have hrec := ih r1 (by dsimp [r1]; rw [updateReg_ne _ hdt.symm, updateReg_same]) hsp1
        (by dsimp [r1]; rw [updateReg_same]; omega)
      have htr := ((s1.trans s2).trans s3).trans hrec
      rw [show 1 + 1 + 1 + (3 * k + 1) = 3 * (k + 1) + 1 by omega] at htr
      have hfin : updateReg (updateReg r1 tmp 0) dst (r1 dst + k) =
          updateReg (updateReg r tmp 0) dst (r dst + (k + 1)) := by
        have hrd : r1 dst = r dst + 1 := by dsimp [r1]; rw [updateReg_same]
        rw [hrd]
        exact updateReg_upd2_ab r hdt.symm k (r dst + 1) 0 (r dst + (k + 1)) ▸
          (show r dst + 1 + k = r dst + (k + 1) by omega) ▸ rfl
      rwa [hfin] at htr
  have s0 : H.DetRunsTo n S 1 (off, regs) (off + 1, updateReg regs tmp (regs src)) :=
    RuzzoATM.DetRunsTo.single hsp
      (by simpa [Nat.add_zero] using H.stepNext_copy (n := n) (regs := regs) (hb 0 (by simp [addLoopBlock])))
  have hsp1 : Cfg.InSpace S (off + 1, updateReg regs tmp (regs src)) := inSpace_update hsp (hsp src)
  have hrec := hloop (regs src) (updateReg regs tmp (regs src)) (by rw [updateReg_same]) hsp1
    (by rw [updateReg_ne _ hdt]; exact hfit)
  have htr := s0.trans hrec
  rw [show 1 + (3 * regs src + 1) = 3 * regs src + 2 by omega] at htr
  have hfin : updateReg (updateReg (updateReg regs tmp (regs src)) tmp 0) dst
        (updateReg regs tmp (regs src) dst + regs src) =
      updateReg (updateReg regs tmp 0) dst (regs dst + regs src) := by
    rw [updateReg_overwrite, updateReg_ne _ hdt]
  rwa [hfin] at htr

end PNP.Ruzzo81CircuitATMSimulationCore
