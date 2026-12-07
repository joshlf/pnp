/-
Copyright (c) 2026 Josh Liebow-Feeser.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Josh Liebow-Feeser
-/
import Mathlib.Data.Nat.Log
import Mathlib.Data.List.Basic
import Mathlib.Data.List.GetD
import PNP.Ruzzo81UniformCircuitCore
import PNP.Ruzzo81CircuitATMSimulationCore

/-!
# Ruzzo (1981) Uniform `NC` Characterization Infrastructure and Circuit Construction

This module develops the uniformity-collapse theorem, constructible bound subroutines,
ATM-to-circuit simulation (`atmCircuit`), verified register-packing and dispatch chains, and
uniform circuit class definitions for Walter L. Ruzzo, *On uniform circuit complexity*,
*Journal of Computer and System Sciences* 22(3):365–383, 1981
(`doi:10.1016/0022-0000(81)90038-6`), building on `PNP.Ruzzo81UniformCircuitCore` and
`PNP.Ruzzo81CircuitATMSimulationCore`.

## Main Results

1. **Constructible polylogarithmic & linear-log bounds:** `pow2PolyLog`, `pow2PolyLogSubroutine`,
   `linLogSubroutine`, and `linLogLogSubroutine` computing `2 ^ (k * bitWidth (bitWidth n) + b₀)`,
   `c * bitWidth n + d`, and `k * bitWidth (bitWidth n) + d` in deterministic `O(bitWidth n)`
   time and space.
2. **Uniformity collapse (`isUEStarUniform_of_isUDUniform_of_log_sq`,
   `ruzzo81_uniformity_collapse_for_log_sq`):** For depth `T(n) ≥ Ω((log Z(n))²)`,
   `U_D`-uniformity implies `U_E^*`-uniformity (collapsing `U_D`, `U_E`, and `U_E^*` on `NC^k`
   for every `k ≥ 2`).
3. **ATM-to-circuit simulation (`atmCircuit`, `atmCircuit_depth_le`,
   `eval_atmCircuit_iff_accepts`):** Block-padded `2^{O(S + kT + log n)}`-size, `≤ 2^kT - 1`-depth
   bounded fan-in circuit family faithfully simulating any space-bounded `RuzzoATM`, together with
   verified register-unpacking, packing, power-of-two range-check, and PC-dispatch chains and
   uniform `NC^k` / `NC` complexity-class definitions (`UniformityKind`, `InUniformSizeDepth`,
   `InUniformNCk`, `InUniformNC`, `InNonUniformNCk`, `InNonUniformNC`).
-/

set_option autoImplicit false

namespace PNP.Ruzzo81UniformNCCharacterizationTheorem

open PNP.Ruzzo81UniformCircuitCore
open PNP.Ruzzo81CircuitATMSimulationCore

private theorem nat_two_mul_le_mul_pow_succ (x k : Nat) : 2 * x ≤ x * 2 ^ (k + 1) := by
  rw [Nat.mul_comm 2 x]
  exact Nat.mul_le_mul_left x (by rw [Nat.pow_succ, Nat.mul_comm]; exact Nat.le_mul_of_pos_right 2 Nat.one_le_two_pow)

private theorem nat_two_mul_pow_eq (x k : Nat) : 2 * x * 2 ^ k = x * 2 ^ (k + 1) := by
  rw [Nat.mul_comm 2 x, Nat.mul_assoc, Nat.mul_comm 2 (2 ^ k), ← Nat.pow_succ]

private theorem nat_two_mul_le_pow_succ_mul (k x : Nat) : 2 * x ≤ 2 ^ (k + 1) * x :=
  Nat.mul_le_mul_right x (by rw [Nat.pow_succ]; exact Nat.le_mul_of_pos_left 2 Nat.one_le_two_pow)

private theorem nat_add_mul_lt {a A b B : Nat} (ha : a < A) (hb : b < B) : a + A * b < A * B := by
  have h1 : a + A * b < A * (b + 1) := by
    rw [Nat.mul_add, Nat.mul_one, Nat.add_comm (A * b) A]; exact Nat.add_lt_add_right ha _
  exact Nat.lt_of_lt_of_le h1 (Nat.mul_le_mul_left A hb)

private theorem nat_pow_mul_succ (a b : Nat) : 2 ^ ((a + 1) * b) = 2 ^ b * 2 ^ (a * b) := by
  rw [Nat.add_mul, Nat.one_mul, Nat.add_comm, Nat.pow_add]

private theorem updateReg_comm {R : Nat} (r : Fin R → Nat) {a b : Fin R} (hab : a ≠ b) (va vb : Nat) :
    updateReg (updateReg r a va) b vb = updateReg (updateReg r b vb) a va := by
  funext i; by_cases h1 : i = a <;> by_cases h2 : i = b <;> simp [updateReg, h1, h2, hab, hab.symm]

local macro "dni" : tactic =>
  `(tactic| exact ⟨⟨fun _ _ => by simp, fun _ _ => by simp⟩, fun _ _ _ => by simp⟩)

/-! ## Section 1: Constructible Polylogarithmic and Linear-Logarithmic Bounds -/

/-- Power-of-two polylogarithmic bound `2 ^ (k * bitWidth (bitWidth n) + b₀)`, which is `Θ((bitWidth n)^k)`
and computable in deterministic `O(bitWidth n)` time and space. -/
def pow2PolyLog (k b₀ n : Nat) : Nat :=
  2 ^ (k * bitWidth (bitWidth n) + b₀)

/-- Upper bound: `pow2PolyLog k b₀ n ≤ 2 ^ (k + b₀) * (bitWidth n) ^ k`. -/
theorem pow2PolyLog_le (k b₀ n : Nat) :
    pow2PolyLog k b₀ n ≤ 2 ^ (k + b₀) * (bitWidth n) ^ k := by
  unfold pow2PolyLog
  have h1 : 2 ^ bitWidth (bitWidth n) ≤ 2 * bitWidth n := by
    have hpos : bitWidth n ≠ 0 := Nat.ne_of_gt (bitWidth_pos n)
    have hlb : 2 ^ Nat.log2 (bitWidth n) ≤ bitWidth n := (Nat.le_log2 hpos).1 (le_refl _)
    have hbw : bitWidth (bitWidth n) = Nat.log2 (bitWidth n) + 1 := rfl
    rw [hbw, Nat.pow_succ]; omega
  have h2 : (2 ^ bitWidth (bitWidth n)) ^ k ≤ (2 * bitWidth n) ^ k := Nat.pow_le_pow_left h1 k
  rw [← Nat.pow_mul, Nat.mul_comm (bitWidth (bitWidth n)) k, Nat.mul_pow] at h2
  rw [Nat.pow_add, Nat.pow_add, Nat.mul_right_comm (2 ^ k) (2 ^ b₀) ((bitWidth n) ^ k)]
  exact Nat.mul_le_mul_right _ h2

/-- Lower bound: `c * (bitWidth n) ^ k + d ≤ pow2PolyLog k (bitWidth c + bitWidth d + 1) n`. -/
theorem le_pow2PolyLog (c k d n : Nat) :
    c * (bitWidth n) ^ k + d ≤ pow2PolyLog k (bitWidth c + bitWidth d + 1) n := by
  unfold pow2PolyLog
  have hL : bitWidth n < 2 ^ bitWidth (bitWidth n) := lt_two_pow_bitWidth (bitWidth n)
  have hLk : (bitWidth n) ^ k ≤ 2 ^ (k * bitWidth (bitWidth n)) := by
    have := Nat.pow_le_pow_left (le_of_lt hL) k
    rwa [← Nat.pow_mul, Nat.mul_comm (bitWidth (bitWidth n)) k] at this
  have h1 : c * (bitWidth n) ^ k ≤ 2 ^ bitWidth c * 2 ^ (k * bitWidth (bitWidth n)) :=
    Nat.mul_le_mul (le_of_lt (lt_two_pow_bitWidth c)) hLk
  have h2 : 2 ^ bitWidth c * 2 ^ (k * bitWidth (bitWidth n)) ≤
      2 ^ (k * bitWidth (bitWidth n) + bitWidth c + bitWidth d) := by
    rw [Nat.pow_add, Nat.pow_add, Nat.mul_comm (2 ^ bitWidth c)]
    exact Nat.le_mul_of_pos_right _ Nat.one_le_two_pow
  have h3 : d ≤ 2 ^ (k * bitWidth (bitWidth n) + bitWidth c + bitWidth d) := by
    have hd := lt_two_pow_bitWidth d
    have hpow : 2 ^ bitWidth d ≤ 2 ^ (k * bitWidth (bitWidth n) + bitWidth c + bitWidth d) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have h4 : 2 ^ (k * bitWidth (bitWidth n) + (bitWidth c + bitWidth d + 1)) =
      2 * 2 ^ (k * bitWidth (bitWidth n) + bitWidth c + bitWidth d) := by
    rw [show k * bitWidth (bitWidth n) + (bitWidth c + bitWidth d + 1) =
        (k * bitWidth (bitWidth n) + bitWidth c + bitWidth d) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
  omega

/-- Deterministic `O(cnt)` shift-left loop: shifts `dst` left by `regs cnt` zero bits
(multiplying `dst` by `2 ^ regs cnt`), leaving `tmp = 0`. -/
def shlLoopBlock {R : Nat} (dst cnt tmp : Fin R) (off qDone : Nat) : List (Instr R) := [
  .copy tmp cnt (off + 1),
  .branchZero tmp qDone (off + 2),
  .dec tmp (off + 3),
  .shlBit dst false (off + 1)
]

/-- Exact specification of `shlLoopBlock`: multiplies `dst` by `2 ^ (regs cnt)` in `3 * regs cnt + 2` steps. -/
theorem shlLoopBlock_spec {H : RuzzoATM} {off qDone n S : Nat}
    {dst cnt tmp : Fin H.numRegs} (hdt : dst ≠ tmp) (hct : cnt ≠ tmp) (hcd : cnt ≠ dst)
    (hb : HasBlock H off (shlLoopBlock dst cnt tmp off qDone))
    (regs : Fin H.numRegs → Nat) (hsp : Cfg.InSpace S (off, regs))
    (hfit : regs dst * 2 ^ regs cnt < 2 ^ S) :
    H.DetRunsTo n S (3 * regs cnt + 2) (off, regs)
      (qDone, updateReg (updateReg regs tmp 0) dst (regs dst * 2 ^ regs cnt)) := by
  let _ := And.intro hct hcd
  have hloop : ∀ (k : Nat) (r : Fin H.numRegs → Nat),
      r tmp = k → Cfg.InSpace S (off + 1, r) → r dst * 2 ^ k < 2 ^ S →
      H.DetRunsTo n S (3 * k + 1) (off + 1, r)
        (qDone, updateReg (updateReg r tmp 0) dst (r dst * 2 ^ k)) := by
    intro k
    induction k with
    | zero =>
      intro r htmp hrsp _
      have p1 : H.prog[off + 1]? = some (.branchZero tmp qDone (off + 2)) := hb 1 (by simp [shlLoopBlock])
      have s1 : H.DetRunsTo n S 1 (off + 1, r) (qDone, r) :=
        RuzzoATM.DetRunsTo.single hrsp (by rw [H.stepNext_branchZero p1, htmp]; simp)
      have hfin : updateReg (updateReg r tmp 0) dst (r dst * 2 ^ 0) = r := by
        simp only [Nat.pow_zero, Nat.mul_one]
        have h1 : updateReg r tmp 0 = r := by rw [← htmp, updateReg_self]
        rw [h1, updateReg_self]
      rw [hfin]; exact s1
    | succ k ih =>
      intro r htmp hrsp hkfit
      have p1 : H.prog[off + 1]? = some (.branchZero tmp qDone (off + 2)) := hb 1 (by simp [shlLoopBlock])
      have p2 : H.prog[off + 2]? = some (.dec tmp (off + 3)) := hb 2 (by simp [shlLoopBlock])
      have p3 : H.prog[off + 3]? = some (.shlBit dst false (off + 1)) := hb 3 (by simp [shlLoopBlock])
      have s1 : H.DetRunsTo n S 1 (off + 1, r) (off + 2, r) :=
        RuzzoATM.DetRunsTo.single hrsp (by rw [H.stepNext_branchZero p1, htmp]; simp)
      have s2 : H.DetRunsTo n S 1 (off + 2, r) (off + 3, updateReg r tmp k) :=
        RuzzoATM.DetRunsTo.single hrsp (by rw [H.stepNext_dec p2, htmp, Nat.add_sub_cancel])
      have hrsp3 : Cfg.InSpace S (off + 3, updateReg r tmp k) := by
        have hlt : k + 1 < 2 ^ S := by simpa [htmp] using hrsp tmp
        exact inSpace_update hrsp (by omega)
      have h2d_lt : 2 * r dst < 2 ^ S :=
        Nat.lt_of_le_of_lt (nat_two_mul_le_mul_pow_succ (r dst) k) hkfit
      let r1' := updateReg (updateReg r tmp k) dst (2 * r dst)
      have s3 : H.DetRunsTo n S 1 (off + 3, updateReg r tmp k) (off + 1, r1') :=
        RuzzoATM.DetRunsTo.single hrsp3 (by
          rw [H.stepNext_shlBit p3, updateReg_ne _ hdt]; simp [r1'])
      have hrsp1' : Cfg.InSpace S (off + 1, r1') := inSpace_update hrsp3 h2d_lt
      have hfit' : r1' dst * 2 ^ k < 2 ^ S := by
        have hd : r1' dst = 2 * r dst := by dsimp [r1']; rw [updateReg_same]
        rwa [hd, nat_two_mul_pow_eq]
      have hrec := ih r1' (by dsimp [r1']; rw [updateReg_ne _ hdt.symm, updateReg_same]) hrsp1' hfit'
      have htr := ((s1.trans s2).trans s3).trans hrec
      have hsteps : 1 + 1 + 1 + (3 * k + 1) = 3 * (k + 1) + 1 := by omega
      rw [hsteps] at htr
      have hfin : updateReg (updateReg r1' tmp 0) dst (r1' dst * 2 ^ k) =
          updateReg (updateReg r tmp 0) dst (r dst * 2 ^ (k + 1)) := by
        have hd : r1' dst * 2 ^ k = r dst * 2 ^ (k + 1) := by
          have : r1' dst = 2 * r dst := by dsimp [r1']; rw [updateReg_same]
          rw [this, nat_two_mul_pow_eq]
        rw [hd]; dsimp [r1']
        rw [updateReg_comm (updateReg r tmp k) hdt, updateReg_overwrite, updateReg_overwrite]
      rwa [hfin] at htr
  have p0 : H.prog[off + 0]? = some (.copy tmp cnt (off + 1)) := hb 0 (by simp [shlLoopBlock])
  have s0 : H.DetRunsTo n S 1 (off, regs) (off + 1, updateReg regs tmp (regs cnt)) :=
    RuzzoATM.DetRunsTo.single hsp (by simpa [Nat.add_zero] using H.stepNext_copy (n := n) (regs := regs) p0)
  have hrsp1 : Cfg.InSpace S (off + 1, updateReg regs tmp (regs cnt)) := inSpace_update hsp (hsp cnt)
  have hrec := hloop (regs cnt) (updateReg regs tmp (regs cnt)) (by rw [updateReg_same]) hrsp1
    (by rwa [updateReg_ne _ hdt])
  have htr := s0.trans hrec
  have hsteps : 1 + (3 * regs cnt + 1) = 3 * regs cnt + 2 := by omega
  rw [hsteps] at htr
  have hfin : updateReg (updateReg (updateReg regs tmp (regs cnt)) tmp 0) dst
        (updateReg regs tmp (regs cnt) dst * 2 ^ regs cnt) =
      updateReg (updateReg regs tmp 0) dst (regs dst * 2 ^ regs cnt) := by
    rw [updateReg_overwrite, updateReg_ne _ hdt]
  rwa [hfin] at htr

/-- Repeated `k`-fold `shlLoopBlock` followed by `b₀` single `shlBit false` instructions. -/
def pow2ShlChain {R : Nat} (dst cnt tmp : Fin R) : Nat → Nat → Nat → List (Instr R)
  | 0, 0, _ => []
  | 0, b + 1, off => [.shlBit dst false (off + 1)] ++ pow2ShlChain dst cnt tmp 0 b (off + 1)
  | k + 1, b, off => shlLoopBlock dst cnt tmp off (off + 4) ++ pow2ShlChain dst cnt tmp k b (off + 4)

/-- Length of `pow2ShlChain`. -/
@[simp] theorem pow2ShlChain_length {R : Nat} (dst cnt tmp : Fin R) (k b off : Nat) :
    (pow2ShlChain dst cnt tmp k b off).length = 4 * k + b := by
  induction k generalizing off with
  | zero =>
    induction b generalizing off with
    | zero => simp [pow2ShlChain]
    | succ b ihb => simp [pow2ShlChain, ihb]
  | succ k ihk => simp [pow2ShlChain, shlLoopBlock, ihk]; omega

/-- `pow2ShlChain` is deterministic and reads no input bits. -/
theorem pow2ShlChain_det_noInput {R : Nat} (dst cnt tmp : Fin R) (k b off : Nat) :
    ∀ ins ∈ pow2ShlChain dst cnt tmp k b off,
      ((∀ q₀ q₁, ins ≠ .branchExist q₀ q₁) ∧ (∀ q₀ q₁, ins ≠ .branchUniv q₀ q₁)) ∧
      (∀ idx exp oob, ins ≠ .checkInputBit idx exp oob) := by
  induction k generalizing off with
  | zero =>
    induction b generalizing off with
    | zero => intro ins h; simp [pow2ShlChain] at h
    | succ b ihb =>
      intro ins h
      simp only [pow2ShlChain, List.cons_append, List.nil_append, List.mem_cons] at h
      rcases h with rfl | ht
      · simp
      · exact ihb (off + 1) ins ht
  | succ k ihk =>
    intro ins h
    simp only [pow2ShlChain, List.mem_append] at h
    rcases h with h1 | h2
    · simp only [shlLoopBlock, List.mem_cons, List.not_mem_nil, or_false] at h1
      rcases h1 with rfl | rfl | rfl | rfl <;> simp
    · exact ihk (off + 4) ins h2

/-- Specification of `pow2ShlChain`: multiplies `dst` by `2 ^ (k * regs cnt + b)`. -/
theorem pow2ShlChain_spec {H : RuzzoATM} {dst cnt tmp : Fin H.numRegs}
    (hdt : dst ≠ tmp) (hct : cnt ≠ tmp) (hcd : cnt ≠ dst)
    (k b off n S : Nat)
    (hb : HasBlock H off (pow2ShlChain dst cnt tmp k b off))
    (regs : Fin H.numRegs → Nat) (hsp : Cfg.InSpace S (off, regs))
    (hfit : regs dst * 2 ^ (k * regs cnt + b) < 2 ^ S) :
    ∃ vTmp < 2 ^ S,
      H.DetRunsTo n S (k * (3 * regs cnt + 2) + b) (off, regs)
        (off + 4 * k + b, updateReg (updateReg regs tmp vTmp) dst
          (regs dst * 2 ^ (k * regs cnt + b))) := by
  induction k generalizing off regs with
  | zero =>
    induction b generalizing off regs with
    | zero =>
      refine ⟨regs tmp, hsp tmp, ?_⟩
      simp only [Nat.zero_mul, Nat.add_zero, Nat.pow_zero, Nat.mul_one]
      rw [updateReg_self, updateReg_self]; rfl
    | succ b ihb =>
      have h0 : H.prog[off + 0]? = some (.shlBit dst false (off + 1)) := by
        simpa [pow2ShlChain] using hb 0 (by simp [pow2ShlChain])
      have s0 : H.DetRunsTo n S 1 (off, regs) (off + 1, updateReg regs dst (2 * regs dst)) :=
        RuzzoATM.DetRunsTo.single hsp (by
          simpa [Nat.add_zero] using H.stepNext_shlBit (n := n) (regs := regs) h0)
      have h2d_lt : 2 * regs dst < 2 ^ S := by
        simp only [Nat.zero_mul, Nat.zero_add] at hfit
        exact Nat.lt_of_le_of_lt (nat_two_mul_le_mul_pow_succ (regs dst) b) hfit
      have hsp1 : Cfg.InSpace S (off + 1, updateReg regs dst (2 * regs dst)) := inSpace_update hsp h2d_lt
      have hb' : HasBlock H (off + 1) (pow2ShlChain dst cnt tmp 0 b (off + 1)) := by
        rw [pow2ShlChain] at hb
        simpa using hb.append_right
      have hfit' : updateReg regs dst (2 * regs dst) dst *
          2 ^ (0 * updateReg regs dst (2 * regs dst) cnt + b) < 2 ^ S := by
        rw [updateReg_same, Nat.zero_mul, Nat.zero_add]
        simp only [Nat.zero_mul, Nat.zero_add] at hfit
        rwa [nat_two_mul_pow_eq]
      obtain ⟨vTmp, hvTmp, hrec⟩ := ihb (off + 1) hb' (updateReg regs dst (2 * regs dst)) hsp1 hfit'
      refine ⟨vTmp, hvTmp, ?_⟩
      have htr := s0.trans hrec
      have hsteps : 1 + (0 * (3 * updateReg regs dst (2 * regs dst) cnt + 2) + b) =
          0 * (3 * regs cnt + 2) + (b + 1) := by omega
      have hpc : off + 1 + 4 * 0 + b = off + 4 * 0 + (b + 1) := by omega
      rw [hsteps, hpc] at htr
      have hfin : updateReg (updateReg (updateReg regs dst (2 * regs dst)) tmp vTmp) dst
            (updateReg regs dst (2 * regs dst) dst *
              2 ^ (0 * updateReg regs dst (2 * regs dst) cnt + b)) =
          updateReg (updateReg regs tmp vTmp) dst (regs dst * 2 ^ (0 * regs cnt + (b + 1))) := by
        rw [updateReg_same, Nat.zero_mul, Nat.zero_add, Nat.zero_mul, Nat.zero_add, nat_two_mul_pow_eq]
        rw [updateReg_comm regs hdt, updateReg_overwrite]
      rwa [hfin] at htr
  | succ k ihk =>
    rw [pow2ShlChain] at hb
    have hb1 : HasBlock H off (shlLoopBlock dst cnt tmp off (off + 4)) := hb.append_left
    have hb2 : HasBlock H (off + 4) (pow2ShlChain dst cnt tmp k b (off + 4)) := by
      simpa [shlLoopBlock] using hb.append_right
    have hfit1 : regs dst * 2 ^ regs cnt < 2 ^ S := by
      have hle : 2 ^ regs cnt ≤ 2 ^ ((k + 1) * regs cnt + b) :=
        Nat.pow_le_pow_right (by omega) (by rw [Nat.add_mul, Nat.one_mul]; omega)
      have := Nat.mul_le_mul_left (regs dst) hle; omega
    have s1 := shlLoopBlock_spec (n := n) hdt hct hcd hb1 regs hsp hfit1
    let r1 := updateReg (updateReg regs tmp 0) dst (regs dst * 2 ^ regs cnt)
    have hsp1 : Cfg.InSpace S (off + 4, r1) :=
      inSpace_update (inSpace_update hsp (Nat.two_pow_pos S)) hfit1
    have hr1_cnt : r1 cnt = regs cnt := by
      dsimp [r1]; rw [updateReg_ne _ hcd, updateReg_ne _ hct]
    have hr1_dst : r1 dst = regs dst * 2 ^ regs cnt := by dsimp [r1]; rw [updateReg_same]
    have heq_mul : regs cnt + (k * regs cnt + b) = (k + 1) * regs cnt + b := by
      rw [Nat.add_mul, Nat.one_mul, Nat.add_comm (k * regs cnt) (regs cnt), Nat.add_assoc]
    have hfit2 : r1 dst * 2 ^ (k * r1 cnt + b) < 2 ^ S := by
      rw [hr1_dst, hr1_cnt, Nat.mul_assoc, ← Nat.pow_add, heq_mul]; exact hfit
    obtain ⟨vTmp, hvTmp, hrec⟩ := ihk (off + 4) hb2 r1 hsp1 hfit2
    refine ⟨vTmp, hvTmp, ?_⟩
    have htr := s1.trans hrec
    have hsteps : 3 * regs cnt + 2 + (k * (3 * r1 cnt + 2) + b) =
        (k + 1) * (3 * regs cnt + 2) + b := by
      rw [hr1_cnt, Nat.add_mul, Nat.one_mul]; omega
    have hpc : off + 4 + 4 * k + b = off + 4 * (k + 1) + b := by omega
    rw [hsteps, hpc] at htr
    have hfin : updateReg (updateReg r1 tmp vTmp) dst (r1 dst * 2 ^ (k * r1 cnt + b)) =
        updateReg (updateReg regs tmp vTmp) dst (regs dst * 2 ^ ((k + 1) * regs cnt + b)) := by
      rw [hr1_dst, hr1_cnt, Nat.mul_assoc, ← Nat.pow_add, heq_mul]; dsimp [r1]
      rw [updateReg_comm (updateReg regs tmp 0) hdt, updateReg_overwrite, updateReg_overwrite]
    rwa [hfin] at htr

private theorem bitWidthBlock_det_noInput {R : Nat} (src dst tmp : Fin R) (off qDone : Nat) :
    ∀ ins ∈ bitWidthBlock src dst tmp off qDone,
      ((∀ q₀ q₁, ins ≠ .branchExist q₀ q₁) ∧ (∀ q₀ q₁, ins ≠ .branchUniv q₀ q₁)) ∧
      (∀ idx exp oob, ins ≠ .checkInputBit idx exp oob) := by
  intro ins h; simp only [bitWidthBlock, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> dni

private def pow2PolyLogProg (k b₀ : Nat) : List (Instr 4) :=
  [.loadLen ⟨3, by omega⟩ 1] ++
  bitWidthBlock ⟨3, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ 1 6 ++
  bitWidthBlock ⟨1, by omega⟩ ⟨2, by omega⟩ ⟨3, by omega⟩ 6 11 ++
  [.setConst ⟨0, by omega⟩ 1 12] ++
  pow2ShlChain ⟨0, by omega⟩ ⟨2, by omega⟩ ⟨3, by omega⟩ k b₀ 12

private theorem pow2PolyLogProg_det_noInput (k b₀ : Nat) :
    ∀ ins ∈ pow2PolyLogProg k b₀,
      ((∀ q₀ q₁, ins ≠ .branchExist q₀ q₁) ∧ (∀ q₀ q₁, ins ≠ .branchUniv q₀ q₁)) ∧
      (∀ idx exp oob, ins ≠ .checkInputBit idx exp oob) := by
  intro ins h
  simp only [pow2PolyLogProg, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with (((rfl | h1) | h2) | rfl) | h3
  · dni
  · exact bitWidthBlock_det_noInput _ _ _ _ _ ins h1
  · exact bitWidthBlock_det_noInput _ _ _ _ _ ins h2
  · dni
  · exact pow2ShlChain_det_noInput _ _ _ k b₀ 12 ins h3

/-- Deterministic `O(bitWidth n)`-time, `O(bitWidth n)`-space subroutine computing
`pow2PolyLog k b₀ n = 2 ^ (k * bitWidth (bitWidth n) + b₀)` for any fixed `k, b₀`. -/
def pow2PolyLogSubroutine (k b₀ : Nat) :
    BoundSubroutine bitWidth bitWidth (pow2PolyLog k b₀) where
  numRegs := 4
  numRegs_pos := by omega
  prog := pow2PolyLogProg k b₀
  prog_pos := by simp [pow2PolyLogProg, bitWidthBlock]
  isDet := fun ins h => (pow2PolyLogProg_det_noInput k b₀ ins h).1
  noInputReads := fun ins h => (pow2PolyLogProg_det_noInput k b₀ ins h).2
  cT := 3 * k + 8
  dT := 2 * k + b₀ + 10
  cS := k + 1
  dS := b₀ + 2
  runs := fun n S' regs hS hsp => by
    let f0 : Fin 4 := ⟨0, by omega⟩; let f1 : Fin 4 := ⟨1, by omega⟩
    let f2 : Fin 4 := ⟨2, by omega⟩; let f3 : Fin 4 := ⟨3, by omega⟩
    let p := pow2PolyLogProg k b₀
    let H : RuzzoATM := ⟨4, p⟩
    have hself : HasBlock H 0 p := hasBlock_self H
    have hb_load : HasBlock H 0 [.loadLen f3 1] :=
      (((hself.append_left).append_left).append_left).append_left
    have hb_bw1 : HasBlock H 1 (bitWidthBlock f3 f1 f2 1 6) := by
      simpa [p, pow2PolyLogProg, f1, f2, f3] using ((((hself.append_left).append_left).append_left).append_right)
    have hb_bw2 : HasBlock H 6 (bitWidthBlock f1 f2 f3 6 11) := by
      simpa [p, pow2PolyLogProg, bitWidthBlock, f1, f2, f3] using (((hself.append_left).append_left).append_right)
    have hb_set : HasBlock H 11 [.setConst f0 1 12] := by
      simpa [p, pow2PolyLogProg, bitWidthBlock, f0] using ((hself.append_left).append_right)
    have hb_shl : HasBlock H 12 (pow2ShlChain f0 f2 f3 k b₀ 12) := by
      simpa [p, pow2PolyLogProg, bitWidthBlock, f0, f2, f3] using hself.append_right
    have hn_lt : n < 2 ^ S' := Nat.lt_of_lt_of_le (lt_two_pow_bitWidth n)
      (Nat.pow_le_pow_right (by decide) (by rw [Nat.add_mul, Nat.one_mul] at hS; omega))
    have hL_lt : bitWidth n < 2 ^ S' := Nat.lt_of_lt_of_le Nat.lt_two_pow_self
      (Nat.pow_le_pow_right (by decide) (by rw [Nat.add_mul, Nat.one_mul] at hS; omega))
    have hm_le_L : bitWidth (bitWidth n) ≤ bitWidth n :=
      bitWidth_le_of_lt_two_pow (bitWidth_pos n) Nat.lt_two_pow_self
    have hm_lt : bitWidth (bitWidth n) < 2 ^ S' := Nat.lt_of_le_of_lt hm_le_L hL_lt
    have h1_lt : 1 < 2 ^ S' := by
      have : 2 ^ 1 ≤ 2 ^ S' := Nat.pow_le_pow_right (by decide) (by omega); omega
    have s0 : H.DetRunsTo n S' 1 (0, regs) (1, updateReg regs f3 n) :=
      RuzzoATM.DetRunsTo.single hsp (H.stepNext_loadLen (hb_load 0 (by simp)))
    let r1 := updateReg regs f3 n
    have hsp1 : Cfg.InSpace S' (1, r1) := inSpace_update hsp hn_lt
    have hr1_3 : r1 f3 = n := by dsimp [r1]; rw [updateReg_same]
    obtain ⟨t1, ht1, s1⟩ := bitWidthBlock_spec (H := H) (n := n) (S := S')
      (by simp [f1, f2]) (by simp [f3, f2]) (by simp [f3, f1]) hb_bw1 r1 hsp1 (by simpa [hr1_3] using hL_lt)
    rw [hr1_3] at ht1 s1
    let r6 := updateReg (updateReg r1 f2 0) f1 (bitWidth n)
    have hsp6 : Cfg.InSpace S' (6, r6) :=
      inSpace_update (inSpace_update hsp1 (Nat.two_pow_pos S')) hL_lt
    have hr6_1 : r6 f1 = bitWidth n := by dsimp [r6]; rw [updateReg_same]
    obtain ⟨t2, ht2, s2⟩ := bitWidthBlock_spec (H := H) (n := n) (S := S')
      (by simp [f2, f3]) (by simp [f1, f3]) (by simp [f1, f2]) hb_bw2 r6 hsp6 (by simpa [hr6_1] using hm_lt)
    rw [hr6_1] at ht2 s2
    let r11 := updateReg (updateReg r6 f3 0) f2 (bitWidth (bitWidth n))
    have hsp11 : Cfg.InSpace S' (11, r11) :=
      inSpace_update (inSpace_update hsp6 (Nat.two_pow_pos S')) hm_lt
    have s11 : H.DetRunsTo n S' 1 (11, r11) (12, updateReg r11 f0 1) :=
      RuzzoATM.DetRunsTo.single hsp11 (H.stepNext_setConst (hb_set 0 (by simp)))
    let r12 := updateReg r11 f0 1
    have hsp12 : Cfg.InSpace S' (12, r12) := inSpace_update hsp11 h1_lt
    have hr12_0 : r12 f0 = 1 := by dsimp [r12]; rw [updateReg_same]
    have hr12_2 : r12 f2 = bitWidth (bitWidth n) := by
      dsimp [r12, r11]; rw [updateReg_ne _ (by simp [f0, f2]), updateReg_same]
    have hpow_lt : r12 f0 * 2 ^ (k * r12 f2 + b₀) < 2 ^ S' := by
      rw [hr12_0, hr12_2, Nat.one_mul]
      have hexp : k * bitWidth (bitWidth n) + b₀ < S' := by
        have := Nat.mul_le_mul_left k hm_le_L
        rw [Nat.add_mul, Nat.one_mul] at hS; omega
      exact Nat.pow_lt_pow_right (by decide) hexp
    obtain ⟨vTmp, hvTmp, s12⟩ := pow2ShlChain_spec (H := H)
      (by simp [f0, f3]) (by simp [f2, f3]) (by simp [f2, f0])
      k b₀ 12 n S' hb_shl r12 hsp12 hpow_lt
    rw [hr12_0, hr12_2, Nat.one_mul] at s12
    have hplen : p.length = 12 + 4 * k + b₀ := by
      simp only [p, pow2PolyLogProg, List.length_append, List.length_cons, List.length_nil,
        bitWidthBlock, pow2ShlChain_length]
      omega
    rw [← hplen] at s12
    refine ⟨1 + t1 + t2 + 1 + (k * (3 * bitWidth (bitWidth n) + 2) + b₀),
      updateReg (updateReg r12 f3 vTmp) f0 (2 ^ (k * bitWidth (bitWidth n) + b₀)), ?_,
      by rw [updateReg_same]; rfl, ?_, ?_⟩
    · have hk_le : k * (3 * bitWidth (bitWidth n) + 2) ≤ 3 * k * bitWidth n + 2 * k := by
        have h0 : 3 * k * bitWidth (bitWidth n) ≤ 3 * k * bitWidth n := Nat.mul_le_mul_left (3 * k) hm_le_L
        rw [Nat.mul_add, Nat.mul_comm k 2, Nat.mul_left_comm k 3, ← Nat.mul_assoc]; omega
      have : (3 * k + 8) * bitWidth n = 3 * k * bitWidth n + 8 * bitWidth n := Nat.add_mul (3 * k) 8 (bitWidth n)
      omega
    · exact inSpace_update (inSpace_update hsp12 hvTmp) (by simpa [hr12_0, hr12_2] using hpow_lt)
    · simpa [H, p, f0, f1, f2, f3] using (((s0.trans s1).trans s2).trans s11).trans s12


/-! ## Section 3: Uniformity Collapse (`U_D → U_E^*` for `T ≥ Ω((log Z)²)`) -/

/-- Core 73-instruction alternating `L_EC` verifier built over a `U_D` (`L_DC`) decider `M`
embedded at `oCore + 73`, walking paths of length `≤ bitWidth (Z n)` in `O((log Z)²)` alternating
time and `O(log Z)` space. -/
def collapseCore (R₀ R : Nat) (hR7 : 7 ≤ R₀) (hR : R₀ + 11 ≤ R) (oCore : Nat) : List (Instr R) :=
  let r1 : Fin R := ⟨1, by omega⟩; let r2 : Fin R := ⟨2, by omega⟩; let r3 : Fin R := ⟨3, by omega⟩
  let r4 : Fin R := ⟨4, by omega⟩; let r5 : Fin R := ⟨5, by omega⟩; let r6 : Fin R := ⟨6, by omega⟩
  let rCur : Fin R := ⟨R₀ + 0, by omega⟩; let rPath : Fin R := ⟨R₀ + 1, by omega⟩
  let rPLen : Fin R := ⟨R₀ + 2, by omega⟩; let rTarget : Fin R := ⟨R₀ + 3, by omega⟩
  let rLim : Fin R := ⟨R₀ + 4, by omega⟩; let rG : Fin R := ⟨R₀ + 5, by omega⟩
  let rDir : Fin R := ⟨R₀ + 6, by omega⟩; let rNext : Fin R := ⟨R₀ + 7, by omega⟩
  let rTmp1 : Fin R := ⟨R₀ + 8, by omega⟩; let rTmp2 : Fin R := ⟨R₀ + 9, by omega⟩
  let rFlag : Fin R := ⟨R₀ + 10, by omega⟩; let oM := oCore + 73
  [
    -- 0..12: `cmpLtBlock r4 rLim rTmp1 rTmp2 rFlag (oCore + 0) (oCore + 13) (oCore + 18)`
    .copy rTmp1 r4 (oCore + 1), .copy rTmp2 rLim (oCore + 2), .setConst rFlag 0 (oCore + 3),
    .branchZero rTmp1 (oCore + 4) (oCore + 6), .branchZero rTmp2 (oCore + 5) (oCore + 6),
    .branchZero rFlag (oCore + 18) (oCore + 13), .branchOdd rTmp1 (oCore + 7) (oCore + 8),
    .branchOdd rTmp2 (oCore + 11) (oCore + 9), .branchOdd rTmp2 (oCore + 10) (oCore + 11),
    .setConst rFlag 1 (oCore + 11), .setConst rFlag 0 (oCore + 11),
    .shr rTmp1 (oCore + 12), .shr rTmp2 (oCore + 3),
    -- 13..18: save query & reject
    .copy rCur r2 (oCore + 14), .copy rPath r3 (oCore + 15), .copy rPLen r4 (oCore + 16),
    .copy rTarget r5 (oCore + 17), .goto (oCore + 19), .reject,
    -- 19..24: loop step decode direction
    .branchZero rPLen (oCore + 38) (oCore + 20), .dec rPLen (oCore + 21),
    .branchOdd rPath (oCore + 22) (oCore + 23), .setConst rDir 0 (oCore + 24),
    .setConst rDir 1 (oCore + 24), .shr rPath (oCore + 25),
    -- 25..31: `guessBitsBlock rNext rG rTmp1 (oCore + 25) (oCore + 32)`
    .setConst rNext 0 (oCore + 26), .copy rTmp1 rG (oCore + 27),
    .branchZero rTmp1 (oCore + 32) (oCore + 28), .dec rTmp1 (oCore + 29),
    .branchExist (oCore + 30) (oCore + 31), .shlBit rNext false (oCore + 27),
    .shlBit rNext true (oCore + 27),
    -- 32..37: universal edge check & advance
    .branchUniv (oCore + 33) (oCore + 36), .copy r2 rCur (oCore + 34), .copy r3 rDir (oCore + 35),
    .setConst r4 1 (oCore + 71), .copy rCur rNext (oCore + 37), .goto (oCore + 19),
    -- 38..47: `cmpEqBlock rCur rTarget rTmp1 rTmp2 (oCore + 38) (oCore + 48) (oCore + 18)`
    .copy rTmp1 rCur (oCore + 39), .copy rTmp2 rTarget (oCore + 40),
    .branchZero rTmp1 (oCore + 41) (oCore + 42), .branchZero rTmp2 (oCore + 48) (oCore + 18),
    .branchZero rTmp2 (oCore + 18) (oCore + 43), .branchOdd rTmp1 (oCore + 44) (oCore + 45),
    .branchOdd rTmp2 (oCore + 46) (oCore + 18), .branchOdd rTmp2 (oCore + 18) (oCore + 46),
    .shr rTmp1 (oCore + 47), .shr rTmp2 (oCore + 40),
    -- 48..63: base case verify gate existence via `M(.gateKind)`
    .setConst r1 0 (oCore + 49), .copy r2 rCur (oCore + 50), .setConst r3 0 (oCore + 51),
    .setConst r4 0 (oCore + 52), .setConst r6 0 (oCore + 53),
    .branchExist (oCore + 54) (oCore + 57), .branchExist (oCore + 55) (oCore + 56),
    .setConst r5 0 oM, .setConst r5 1 oM,
    .branchExist (oCore + 58) (oCore + 61), .branchExist (oCore + 59) (oCore + 60),
    .setConst r5 2 oM, .setConst r5 3 oM,
    .branchExist (oCore + 62) (oCore + 63), .setConst r5 4 oM, .setConst r5 5 (oCore + 64),
    -- 64..70: `guessBitsBlock r6 rG rTmp1 (oCore + 64) oM`
    .setConst r6 0 (oCore + 65), .copy rTmp1 rG (oCore + 66),
    .branchZero rTmp1 oM (oCore + 67), .dec rTmp1 (oCore + 68),
    .branchExist (oCore + 69) (oCore + 70), .shlBit r6 false (oCore + 66),
    .shlBit r6 true (oCore + 66),
    -- 71..72: finish edge call to `oM`
    .copy r5 rNext (oCore + 72), .goto oM
  ]

/-- Length of `collapseCore` is `73`. -/
@[simp] theorem collapseCore_length (R₀ R : Nat) (hR7 : 7 ≤ R₀) (hR : R₀ + 11 ≤ R) (oCore : Nat) :
    (collapseCore R₀ R hR7 hR oCore).length = 73 := rfl

/-- `collapseCore` reads no input bits. -/
theorem collapseCore_noInputReads (R₀ R : Nat) (hR7 : 7 ≤ R₀) (hR : R₀ + 11 ≤ R) (oCore : Nat) :
    ∀ ins ∈ collapseCore R₀ R hR7 hR oCore, ∀ idx exp oob, ins ≠ .checkInputBit idx exp oob := by
  intro ins hm idx exp oob hEq; subst hEq; unfold collapseCore at hm
  simp only [List.mem_cons, List.not_mem_nil, reduceCtorEq, or_self] at hm

private theorem bitWidth_le_max_one (k : Nat) : bitWidth k ≤ max 1 k :=
  bitWidth_le_of_lt_two_pow (by omega)
    (Nat.lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right (by omega) (le_max_right 1 k)))

private structure CollapseEnv where
  F : CircuitFamily
  Z : Nat → Nat
  H : RuzzoATM
  R₀ : Nat
  hR7 : 7 ≤ R₀
  hR : R₀ + 11 ≤ H.numRegs
  oCore : Nat
  x : Word
  h : Nat
  b : Nat
  S : Nat
  Gv : Nat
  tM : Nat
  hSize : (F x.length).size ≤ Z x.length
  hGn : bitWidth x.length ≤ Gv
  hGZ : bitWidth (Z x.length) ≤ Gv
  hGS : Gv + 1 ≤ S
  hS4 : 4 ≤ S
  hbw_h : bitWidth h ≤ b
  hbCore : HasBlock H oCore (collapseCore R₀ H.numRegs hR7 hR oCore)
  hCallM : ∀ (q' : ECQuery) (regs : Fin H.numRegs → Nat),
    q'.inputLen = x.length → q'.bitSize ≤ max b (max 3 Gv) → Cfg.InSpace S (oCore + 73, regs) →
    (∀ i (hi : i < queryArity), regs ⟨i, by unfold queryArity at hi; omega⟩ = encodeECQueryRegs q' ⟨i, hi⟩) →
    (∀ i (hi : i < R₀), 7 ≤ i → regs ⟨i, by omega⟩ = 0) →
    H.HaltsIn x tM (oCore + 73, regs) ∧
    H.SpaceBoundedRun x S tM (oCore + 73, regs) ∧
    H.eval x tM (oCore + 73, regs) = liftDCPred (directConnLang F) q'

namespace CollapseEnv

private abbrev r0 (E : CollapseEnv) : Fin E.H.numRegs := ⟨0, by have := E.hR7; have := E.hR; omega⟩
private abbrev r1 (E : CollapseEnv) : Fin E.H.numRegs := ⟨1, by have := E.hR7; have := E.hR; omega⟩
private abbrev r2 (E : CollapseEnv) : Fin E.H.numRegs := ⟨2, by have := E.hR7; have := E.hR; omega⟩
private abbrev r3 (E : CollapseEnv) : Fin E.H.numRegs := ⟨3, by have := E.hR7; have := E.hR; omega⟩
private abbrev r4 (E : CollapseEnv) : Fin E.H.numRegs := ⟨4, by have := E.hR7; have := E.hR; omega⟩
private abbrev r5 (E : CollapseEnv) : Fin E.H.numRegs := ⟨5, by have := E.hR7; have := E.hR; omega⟩
private abbrev r6 (E : CollapseEnv) : Fin E.H.numRegs := ⟨6, by have := E.hR7; have := E.hR; omega⟩
private abbrev rCur (E : CollapseEnv) : Fin E.H.numRegs := ⟨E.R₀ + 0, by have := E.hR; omega⟩
private abbrev rPath (E : CollapseEnv) : Fin E.H.numRegs := ⟨E.R₀ + 1, by have := E.hR; omega⟩
private abbrev rPLen (E : CollapseEnv) : Fin E.H.numRegs := ⟨E.R₀ + 2, by have := E.hR; omega⟩
private abbrev rTarget (E : CollapseEnv) : Fin E.H.numRegs := ⟨E.R₀ + 3, by have := E.hR; omega⟩
private abbrev rLim (E : CollapseEnv) : Fin E.H.numRegs := ⟨E.R₀ + 4, by have := E.hR; omega⟩
private abbrev rG (E : CollapseEnv) : Fin E.H.numRegs := ⟨E.R₀ + 5, by have := E.hR; omega⟩
private abbrev rDir (E : CollapseEnv) : Fin E.H.numRegs := ⟨E.R₀ + 6, by have := E.hR; omega⟩
private abbrev rNext (E : CollapseEnv) : Fin E.H.numRegs := ⟨E.R₀ + 7, by have := E.hR; omega⟩
private abbrev rTmp1 (E : CollapseEnv) : Fin E.H.numRegs := ⟨E.R₀ + 8, by have := E.hR; omega⟩
private abbrev rTmp2 (E : CollapseEnv) : Fin E.H.numRegs := ⟨E.R₀ + 9, by have := E.hR; omega⟩
private abbrev rFlag (E : CollapseEnv) : Fin E.H.numRegs := ⟨E.R₀ + 10, by have := E.hR; omega⟩

local macro "fne" : term => `(Fin.ne_of_val_ne (by dsimp; omega))

local macro "crupd" : tactic =>
  `(tactic| repeat rw [updateReg_ne _ (Fin.ne_of_val_ne (by dsimp; omega))])

local macro "crupd0" : tactic => `(tactic| crupd)

private def Inv (E : CollapseEnv) (regs : Fin E.H.numRegs → Nat) : Prop :=
  regs E.r0 = E.x.length ∧ regs E.r1 = 1 ∧ regs E.r6 = 0 ∧ regs E.rG = E.Gv ∧ regs E.rTarget = E.h ∧
  ∀ i (hi : i < E.R₀), 7 ≤ i → regs ⟨i, by have := E.hR; omega⟩ = 0

private theorem inv_of_eq (E : CollapseEnv) {regs regs' : Fin E.H.numRegs → Nat}
    (hinv : E.Inv regs) (heq : ∀ r : Fin E.H.numRegs, r.1 < E.R₀ ∨ r.1 = E.R₀ + 3 ∨ r.1 = E.R₀ + 5 → regs' r = regs r) :
    E.Inv regs' :=
  have hR7 := E.hR7; have hR := E.hR
  ⟨(heq E.r0 (Or.inl (by dsimp [r0]; omega))).trans hinv.1,
   (heq E.r1 (Or.inl (by dsimp [r1]; omega))).trans hinv.2.1,
   (heq E.r6 (Or.inl (by dsimp [r6]; omega))).trans hinv.2.2.1,
   (heq E.rG (Or.inr (Or.inr (by dsimp [rG])))).trans hinv.2.2.2.1,
   (heq E.rTarget (Or.inr (Or.inl (by dsimp [rTarget])))).trans hinv.2.2.2.2.1,
   fun i hi hi7 => (heq ⟨i, by omega⟩ (Or.inl hi)).trans (hinv.2.2.2.2.2 i hi hi7)⟩

private theorem lit_lt (E : CollapseEnv) {k : Nat} (hk : k ≤ 6) : k < 2 ^ E.S := by
  have : 2 ^ 4 ≤ 2 ^ E.S := Nat.pow_le_pow_right (by omega) E.hS4; omega

private theorem gv_lt (E : CollapseEnv) {v : Nat} (hv : v < 2 ^ E.Gv) : v < 2 ^ E.S :=
  Nat.lt_of_lt_of_le hv (Nat.pow_le_pow_right (by omega) (by have := E.hGS; omega))

private theorem qb_le (E : CollapseEnv) {a b : Nat} (ha : a ≤ max E.b E.Gv)
    (hb : b ≤ max E.b (max 3 E.Gv)) :
    max 3 (max (bitWidth E.x.length) (max a b)) ≤ max E.b (max 3 E.Gv) :=
  max_le (le_trans (le_max_left 3 E.Gv) (le_max_right E.b _))
    (max_le (le_trans E.hGn (le_trans (le_max_right 3 E.Gv) (le_max_right E.b _)))
      (max_le (le_trans ha (max_le (le_max_left _ _)
        (le_trans (le_max_right 3 E.Gv) (le_max_right E.b _)))) hb))

private abbrev tBase (E : CollapseEnv) : Nat := 7 * max (max E.b E.Gv) E.b + 15 + (4 * E.Gv + 12) + E.tM
private abbrev tStep (E : CollapseEnv) : Nat := 4 * E.Gv + 12

private theorem hbG25 (E : CollapseEnv) :
    HasBlock E.H (E.oCore + 25) (guessBitsBlock E.rNext E.rG E.rTmp1 (E.oCore + 25) (E.oCore + 32)) := by
  intro i hi; simp only [guessBitsBlock, List.length_cons, List.length_nil] at hi
  have h1 := E.hbCore (25 + i) (by simp; omega); rw [Nat.add_assoc, h1]
  rcases i with _ | _ | _ | _ | _ | _ | _ | i
  all_goals first | exact absurd hi (Nat.not_lt.mpr (Nat.le_add_left 7 i)) | rfl

private theorem hbEq (E : CollapseEnv) :
    HasBlock E.H (E.oCore + 38)
      (cmpEqBlock E.rCur E.rTarget E.rTmp1 E.rTmp2 (E.oCore + 38) (E.oCore + 48) (E.oCore + 18)) := by
  intro i hi; simp only [cmpEqBlock, List.length_cons, List.length_nil] at hi
  have h1 := E.hbCore (38 + i) (by simp; omega); rw [Nat.add_assoc, h1]
  rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | i
  all_goals first | exact absurd hi (Nat.not_lt.mpr (Nat.le_add_left 10 i)) | rfl

private theorem hbG64 (E : CollapseEnv) :
    HasBlock E.H (E.oCore + 64) (guessBitsBlock E.r6 E.rG E.rTmp1 (E.oCore + 64) (E.oCore + 73)) := by
  intro i hi; simp only [guessBitsBlock, List.length_cons, List.length_nil] at hi
  have h1 := E.hbCore (64 + i) (by simp; omega); rw [Nat.add_assoc, h1]
  rcases i with _ | _ | _ | _ | _ | _ | _ | i
  all_goals first | exact absurd hi (Nat.not_lt.mpr (Nat.le_add_left 7 i)) | rfl

private theorem baseCase (E : CollapseEnv) (cur : Nat) (regs : Fin E.H.numRegs → Nat)
    (hinv : E.Inv regs) (hsp : Cfg.InSpace E.S (E.oCore + 19, regs))
    (hcur : regs E.rCur = cur) (hplen : regs E.rPLen = 0) (hbwCur : bitWidth cur ≤ max E.b E.Gv) :
    E.H.HaltsIn E.x E.tBase (E.oCore + 19, regs) ∧
    E.H.SpaceBoundedRun E.x E.S E.tBase (E.oCore + 19, regs) ∧
    E.H.eval E.x E.tBase (E.oCore + 19, regs) = decide ((E.F E.x.length).followPath cur [] = some E.h) := by
  have hR7 := E.hR7; have hbw_h := E.hbw_h
  have p18 : E.H.prog[E.oCore + 18]? = some .reject := E.hbCore 18 (by simp)
  have p19 : E.H.prog[E.oCore + 19]? = some (.branchZero E.rPLen (E.oCore + 38) (E.oCore + 20)) := E.hbCore 19 (by simp)
  have s19 : E.H.DetRunsTo E.x.length E.S 1 (E.oCore + 19, regs) (E.oCore + 38, regs) :=
    RuzzoATM.DetRunsTo.single hsp (by rw [E.H.stepNext_branchZero p19, hplen]; simp)
  obtain ⟨tEq, u1, u2, htEq, hu1, hu2, sEq⟩ :=
    cmpEqBlock_spec (H := E.H) (n := E.x.length) (S := E.S) (off := E.oCore + 38)
      fne fne fne fne fne E.hbEq regs (inSpace_pc hsp)
  rw [hcur, hinv.2.2.2.2.1] at htEq sEq
  let rEq := updateReg (updateReg regs E.rTmp1 u1) E.rTmp2 u2
  have hspEq : Cfg.InSpace E.S (E.oCore + 48, rEq) := inSpace_update (inSpace_update hsp hu1) hu2
  have hrEq_pres : ∀ r : Fin E.H.numRegs, r.1 < E.R₀ + 6 → rEq r = regs r := fun r hr => by
    dsimp [rEq]; crupd
  by_cases hch : cur = E.h
  · simp only [hch, ↓reduceIte] at sEq
    let r49 := updateReg rEq E.r1 0; let r50 := updateReg r49 E.r2 cur
    let r51 := updateReg r50 E.r3 0; let r52 := updateReg r51 E.r4 0; let r53 := updateReg r52 E.r6 0
    have hcur_lt_S : cur < 2 ^ E.S := by have h1 : regs E.rCur < 2 ^ E.S := hsp E.rCur; rwa [hcur] at h1
    have hsp49 : Cfg.InSpace E.S (E.oCore + 49, r49) := inSpace_update hspEq (Nat.two_pow_pos E.S)
    have hsp50 : Cfg.InSpace E.S (E.oCore + 50, r50) := inSpace_update hsp49 hcur_lt_S
    have hsp51 : Cfg.InSpace E.S (E.oCore + 51, r51) := inSpace_update hsp50 (Nat.two_pow_pos E.S)
    have hsp52 : Cfg.InSpace E.S (E.oCore + 52, r52) := inSpace_update hsp51 (Nat.two_pow_pos E.S)
    have hsp53 : Cfg.InSpace E.S (E.oCore + 53, r53) := inSpace_update hsp52 (Nat.two_pow_pos E.S)
    have hr53_0 : r53 E.r0 = E.x.length := by
      dsimp [r53, r52, r51, r50, r49]; crupd0; rw [hrEq_pres _ (by dsimp [r0]; omega), hinv.1]
    have hr53_G : r53 E.rG = E.Gv := by
      dsimp [r53, r52, r51, r50, r49]; crupd0; rw [hrEq_pres _ (by dsimp [rG]; omega), hinv.2.2.2.1]
    have hr53_hi : ∀ i (hi : i < E.R₀), 7 ≤ i → r53 ⟨i, by have := E.hR; omega⟩ = 0 := fun i hi hi7 => by
      dsimp [r53, r52, r51, r50, r49]; crupd0; rw [hrEq_pres _ (by dsimp; omega)]; exact hinv.2.2.2.2.2 i hi hi7
    have s48 : E.H.DetRunsTo E.x.length E.S 1 (E.oCore + 48, rEq) (E.oCore + 49, r49) :=
      RuzzoATM.DetRunsTo.single hspEq (E.H.stepNext_setConst (E.hbCore 48 (by simp)))
    have s49 : E.H.DetRunsTo E.x.length E.S 1 (E.oCore + 49, r49) (E.oCore + 50, r50) :=
      RuzzoATM.DetRunsTo.single hsp49 (by
        rw [E.H.stepNext_copy (E.hbCore 49 (by simp))]
        dsimp [r50, r49]; rw [updateReg_ne _ fne,
          hrEq_pres _ (by dsimp [rCur]; omega)]; erw [hcur])
    have s50 : E.H.DetRunsTo E.x.length E.S 1 (E.oCore + 50, r50) (E.oCore + 51, r51) :=
      RuzzoATM.DetRunsTo.single hsp50 (E.H.stepNext_setConst (E.hbCore 50 (by simp)))
    have s51 : E.H.DetRunsTo E.x.length E.S 1 (E.oCore + 51, r51) (E.oCore + 52, r52) :=
      RuzzoATM.DetRunsTo.single hsp51 (E.H.stepNext_setConst (E.hbCore 51 (by simp)))
    have s52 : E.H.DetRunsTo E.x.length E.S 1 (E.oCore + 52, r52) (E.oCore + 53, r53) :=
      RuzzoATM.DetRunsTo.single hsp52 (E.H.stepNext_setConst (E.hbCore 52 (by simp)))
    have hCallK : ∀ (k : GateType) (pcK : Nat) (hk2 : (encodeGateType k).2 = 0) (hk1 : (encodeGateType k).1 ≤ 6),
        E.H.prog[pcK]? = some (.setConst E.r5 (encodeGateType k).1 (E.oCore + 73)) →
        E.H.HaltsIn E.x (1 + E.tM) (pcK, r53) ∧ E.H.SpaceBoundedRun E.x E.S (1 + E.tM) (pcK, r53) ∧
        E.H.eval E.x (1 + E.tM) (pcK, r53) = directConnLang E.F (.gateKind E.x.length cur k) := by
      intro k pcK hk2 hk1 hpK
      let rK := updateReg r53 E.r5 (encodeGateType k).1
      have sK : E.H.DetRunsTo E.x.length E.S 1 (pcK, r53) (E.oCore + 73, rK) :=
        RuzzoATM.DetRunsTo.single (inSpace_pc hsp53) (E.H.stepNext_setConst hpK)
      have hspK : Cfg.InSpace E.S (E.oCore + 73, rK) := inSpace_update hsp53 (E.lit_lt hk1)
      have hqb : (ECQuery.gateKind E.x.length cur k).bitSize ≤ max E.b (max 3 E.Gv) := by
        simp only [ECQuery.bitSize, hk2]
        have h0 : bitWidth 0 ≤ max E.b (max 3 E.Gv) := by
          rw [show bitWidth 0 = 1 by decide]
          exact le_trans (by omega : 1 ≤ 3) (le_trans (le_max_left 3 E.Gv) (le_max_right E.b _))
        exact E.qb_le hbwCur h0
      have hcm := E.hCallM (.gateKind E.x.length cur k) rK rfl hqb hspK (fun i hi => by
        unfold queryArity at hi
        rcases i with _ | _ | _ | _ | _ | _ | _ | i
        · dsimp [rK]; rw [updateReg_ne _ (Fin.ne_of_val_ne (by dsimp [r5]; omega))]; exact hr53_0
        · dsimp [rK, r53, r52, r51, r50, r49]; crupd0; rw [updateReg_same]; rfl
        · dsimp [rK, r53, r52, r51, r50]; crupd0; rw [updateReg_same]; rfl
        · dsimp [rK, r53, r52, r51]; crupd0; rw [updateReg_same]; rfl
        · dsimp [rK, r53, r52]; crupd0; rw [updateReg_same]; rfl
        · dsimp [rK]; rw [updateReg_same]; rfl
        · dsimp [rK, r53]; crupd0; rw [updateReg_same]; simp only [encodeECQueryRegs, hk2]
        · exact absurd hi (Nat.not_lt.mpr (Nat.le_add_left 7 i)))
        (fun i hi hi7 => by
          dsimp [rK]; rw [updateReg_ne _ fne]; exact hr53_hi i hi hi7)
      have hl := sK.lift (x := E.x) (t₂ := E.tM)
      exact ⟨hl.1.mpr hcm.1, hl.2.1.mpr hcm.2.1, hl.2.2.trans hcm.2.2⟩
    have hK0 := hCallK .constFalse (E.oCore + 55) rfl (by decide) (E.hbCore 55 (by simp))
    have hK1 := hCallK .constTrue (E.oCore + 56) rfl (by decide) (E.hbCore 56 (by simp))
    have hK2 := hCallK .notGate (E.oCore + 59) rfl (by decide) (E.hbCore 59 (by simp))
    have hK3 := hCallK .andGate (E.oCore + 60) rfl (by decide) (E.hbCore 60 (by simp))
    have hK4 := hCallK .orGate (E.oCore + 62) rfl (by decide) (E.hbCore 62 (by simp))
    let tIn := 4 * E.Gv + 4 + E.tM
    have hK5 : E.H.HaltsIn E.x tIn (E.oCore + 63, r53) ∧ E.H.SpaceBoundedRun E.x E.S tIn (E.oCore + 63, r53) ∧
        (E.H.eval E.x tIn (E.oCore + 63, r53) = true ↔
          ∃ i < 2 ^ E.Gv, directConnLang E.F (.gateKind E.x.length cur (.input i)) = true) := by
      let r64 := updateReg r53 E.r5 5
      have s63 : E.H.DetRunsTo E.x.length E.S 1 (E.oCore + 63, r53) (E.oCore + 64, r64) :=
        RuzzoATM.DetRunsTo.single (inSpace_pc hsp53) (E.H.stepNext_setConst (E.hbCore 63 (by simp)))
      have hsp64 : Cfg.InSpace E.S (E.oCore + 64, r64) := inSpace_update hsp53 (E.lit_lt (by omega))
      have hr64G : r64 E.rG = E.Gv := by
        dsimp [r64]; rw [updateReg_ne _ fne]; exact hr53_G
      have hG64 := guessBitsBlock_spec (H := E.H) (S := E.S)
        fne fne fne E.hbG64 E.x r64 hsp64 (by rw [hr64G]; have := E.hGS; omega) E.tM
      rw [hr64G] at hG64
      have hbr : ∀ i < 2 ^ E.Gv,
          let rI := updateReg (updateReg r64 E.r6 i) E.rTmp1 0
          E.H.HaltsIn E.x E.tM (E.oCore + 73, rI) ∧ E.H.SpaceBoundedRun E.x E.S E.tM (E.oCore + 73, rI) ∧
          E.H.eval E.x E.tM (E.oCore + 73, rI) = directConnLang E.F (.gateKind E.x.length cur (.input i)) := by
        intro i hi rI
        have hspI : Cfg.InSpace E.S (E.oCore + 73, rI) :=
          inSpace_update (inSpace_update hsp64 (E.gv_lt hi)) (Nat.two_pow_pos E.S)
        have hqb : (ECQuery.gateKind E.x.length cur (.input i)).bitSize ≤ max E.b (max 3 E.Gv) := by
          simp only [ECQuery.bitSize, encodeGateType]
          have h1 : bitWidth i ≤ max E.b (max 3 E.Gv) :=
            le_trans (bitWidth_le_of_lt_two_pow (by have := E.hGn; have := bitWidth_pos E.x.length; omega) hi)
              (le_trans (le_max_right 3 E.Gv) (le_max_right E.b _))
          exact E.qb_le hbwCur h1
        exact E.hCallM (.gateKind E.x.length cur (.input i)) rI rfl hqb hspI (fun j hj => by
          unfold queryArity at hj
          rcases j with _ | _ | _ | _ | _ | _ | _ | j
          · dsimp [rI, r64]; crupd0; exact hr53_0
          · dsimp [rI, r64, r53, r52, r51, r50, r49]; crupd0; rw [updateReg_same]; rfl
          · dsimp [rI, r64, r53, r52, r51, r50]; crupd0; rw [updateReg_same]; rfl
          · dsimp [rI, r64, r53, r52, r51]; crupd0; rw [updateReg_same]; rfl
          · dsimp [rI, r64, r53, r52]; crupd0; rw [updateReg_same]; rfl
          · dsimp [rI, r64]; crupd0; rw [updateReg_same]; rfl
          · dsimp [rI]; crupd0; rw [updateReg_same]; rfl
          · exact absurd hj (Nat.not_lt.mpr (Nat.le_add_left 7 j)))
          (fun j hj hj7 => by dsimp [rI, r64]; crupd0; exact hr53_hi j hj hj7)
      have hl := s63.lift (x := E.x) (t₂ := 4 * E.Gv + 3 + E.tM)
      rw [show tIn = 1 + (4 * E.Gv + 3 + E.tM) by dsimp [tIn]; omega, hl.1, hl.2.1, hl.2.2]
      refine ⟨hG64.1.mpr (fun i hi => (hbr i hi).1), hG64.2.1.mpr (fun i hi => (hbr i hi).2.1), ?_⟩
      rw [hG64.2.2]; exact ⟨fun ⟨i, hi, hev⟩ => ⟨i, hi, (hbr i hi).2.2 ▸ hev⟩,
        fun ⟨i, hi, hev⟩ => ⟨i, hi, (hbr i hi).2.2.symm ▸ hev⟩⟩
    have hst53 := E.H.stepNext_branchExist (n := E.x.length) (regs := r53) (E.hbCore 53 (by simp))
    have hst54 := E.H.stepNext_branchExist (n := E.x.length) (regs := r53) (E.hbCore 54 (by simp))
    have hst57 := E.H.stepNext_branchExist (n := E.x.length) (regs := r53) (E.hbCore 57 (by simp))
    have hst58 := E.H.stepNext_branchExist (n := E.x.length) (regs := r53) (E.hbCore 58 (by simp))
    have hst61 := E.H.stepNext_branchExist (n := E.x.length) (regs := r53) (E.hbCore 61 (by simp))
    have hle1 : 1 + E.tM ≤ tIn := by dsimp [tIn]; omega
    have hle2 : 1 + E.tM + 1 ≤ tIn + 1 := by dsimp [tIn]; omega
    have hle3 : 1 + E.tM + 1 ≤ tIn + 2 := by dsimp [tIn]; omega
    have hEx : ∀ {k₀ k₁ k₂ tA tB : Nat},
        E.H.stepNext E.x.length (E.oCore + k₀, r53) = .exist (E.oCore + k₁, r53) (E.oCore + k₂, r53) →
        E.H.HaltsIn E.x tA (E.oCore + k₁, r53) → E.H.SpaceBoundedRun E.x E.S tA (E.oCore + k₁, r53) →
        E.H.HaltsIn E.x tB (E.oCore + k₂, r53) → E.H.SpaceBoundedRun E.x E.S tB (E.oCore + k₂, r53) →
        tA ≤ tB →
        E.H.HaltsIn E.x (tB + 1) (E.oCore + k₀, r53) ∧ E.H.SpaceBoundedRun E.x E.S (tB + 1) (E.oCore + k₀, r53) :=
      fun {k₀ k₁ k₂ tA tB} hst hA1 hA2 hB1 hB2 hle =>
        ⟨(E.H.step_exist hst).1.mpr ⟨E.H.haltsIn_mono hA1 hle, hB1⟩,
         by rw [RuzzoATM.SpaceBoundedRun, hst]
            exact ⟨hsp53, E.H.spaceBoundedRun_mono_fuel_of_haltsIn hA1 hA2 hle, hB2⟩⟩
    have h54 := hEx hst54 hK0.1 hK0.2.1 hK1.1 hK1.2.1 (le_refl _)
    have h58 := hEx hst58 hK2.1 hK2.2.1 hK3.1 hK3.2.1 (le_refl _)
    have h61 := hEx hst61 hK4.1 hK4.2.1 hK5.1 hK5.2.1 hle1
    have h57 := hEx hst57 h58.1 h58.2 h61.1 h61.2 hle2
    have h53 := hEx hst53 h54.1 h54.2 h57.1 h57.2 hle3
    have hl := ((((((s19.trans sEq).trans s48).trans s49).trans s50).trans s51).trans s52).lift
      (x := E.x) (t₂ := tIn + 3)
    have hbud : 1 + tEq + 1 + 1 + 1 + 1 + 1 + (tIn + 3) ≤ E.tBase := by
      have hmax : max (bitWidth cur) (bitWidth E.h) ≤ max (max E.b E.Gv) E.b :=
        max_le (le_trans hbwCur (le_max_left _ _)) (le_trans hbw_h (le_max_right _ _))
      dsimp [tBase, tIn]; omega
    have hH := E.H.haltsIn_mono (hl.1.mpr h53.1) hbud
    refine ⟨hH, E.H.spaceBoundedRun_mono_fuel_of_haltsIn (hl.1.mpr h53.1) (hl.2.1.mpr h53.2) hbud, ?_⟩
    rw [E.H.eval_eq_of_haltsIn (hl.1.mpr h53.1) hbud, hl.2.2, (E.H.step_exist hst53).2,
      E.H.eval_eq_of_haltsIn h54.1 hle3, (E.H.step_exist hst54).2, (E.H.step_exist hst57).2,
      E.H.eval_eq_of_haltsIn h58.1 hle2, (E.H.step_exist hst58).2, (E.H.step_exist hst61).2,
      E.H.eval_eq_of_haltsIn hK4.1 hle1, hK0.2.2, hK1.2.2, hK2.2.2, hK3.2.2, hK4.2.2]
    by_cases hlt : cur < (E.F E.x.length).size
    · have hfp : (E.F E.x.length).followPath cur [] = some cur := by simp [RuzzoCircuit.followPath, hlt]
      have hdec_true : decide (some cur = some E.h) = true := by rw [hch]; simp
      rw [hfp, hdec_true]
      cases hk : ((E.F E.x.length).gate cur).kind with
      | constFalse | constTrue | notGate | andGate | orGate => simp [directConnLang, hlt, hk]
      | input i =>
        have hi_lt : i < E.x.length := by have ha := (E.F E.x.length).acyclic cur hlt; rw [hk] at ha; exact ha
        have hi_pow : i < 2 ^ E.Gv := Nat.lt_of_lt_of_le (Nat.lt_trans hi_lt (lt_two_pow_bitWidth E.x.length))
          (Nat.pow_le_pow_right (by omega) E.hGn)
        have h5t : E.H.eval E.x tIn (E.oCore + 63, r53) = true :=
          hK5.2.2.mpr ⟨i, hi_pow, by simp [directConnLang, hlt, hk]⟩
        simp [h5t]
    · have hfp : (E.F E.x.length).followPath cur [] = none := by simp [RuzzoCircuit.followPath, hlt]
      rw [hfp]; simp only [reduceCtorEq, decide_false]
      have h5f : E.H.eval E.x tIn (E.oCore + 63, r53) = false := by
        cases he : E.H.eval E.x tIn (E.oCore + 63, r53) with
        | false => rfl
        | true => obtain ⟨i, _, hd⟩ := hK5.2.2.mp he; simp [directConnLang, hlt] at hd
      simp [directConnLang, hlt, h5f]
  · simp only [hch, ↓reduceIte] at sEq
    have hl := (s19.trans sEq).lift (x := E.x) (t₂ := 1)
    have hrj := E.H.stepNext_reject (n := E.x.length) (regs := rEq) p18
    have hbud : 1 + tEq + 1 ≤ E.tBase := by dsimp [tBase]; omega
    have hH : E.H.HaltsIn E.x (1 + tEq + 1) (E.oCore + 19, regs) :=
      hl.1.mpr (by rw [RuzzoATM.HaltsIn, hrj]; trivial)
    have hS' : E.H.SpaceBoundedRun E.x E.S (1 + tEq + 1) (E.oCore + 19, regs) :=
      hl.2.1.mpr (by rw [RuzzoATM.SpaceBoundedRun, hrj]; exact ⟨hspEq, trivial⟩)
    refine ⟨E.H.haltsIn_mono hH hbud, E.H.spaceBoundedRun_mono_fuel_of_haltsIn hH hS' hbud, ?_⟩
    rw [E.H.eval_eq_of_haltsIn hH hbud, hl.2.2,
      show E.H.eval E.x 1 (E.oCore + 18, rEq) = false by simp [RuzzoATM.eval, hrj]]
    simp [RuzzoCircuit.followPath, hch]

private theorem walkLoop (E : CollapseEnv) :
    ∀ (ps : ConnPath) (cur : Nat) (regs : Fin E.H.numRegs → Nat),
      E.Inv regs → Cfg.InSpace E.S (E.oCore + 19, regs) →
      regs E.rCur = cur → regs E.rPath = encodePath ps → regs E.rPLen = ps.length →
      bitWidth cur ≤ max E.b E.Gv →
      E.H.HaltsIn E.x (E.tBase + ps.length * E.tStep) (E.oCore + 19, regs) ∧
      E.H.SpaceBoundedRun E.x E.S (E.tBase + ps.length * E.tStep) (E.oCore + 19, regs) ∧
      E.H.eval E.x (E.tBase + ps.length * E.tStep) (E.oCore + 19, regs) =
        decide ((E.F E.x.length).followPath cur ps = some E.h) := by
  have hR7 := E.hR7
  intro ps
  induction ps with
  | nil =>
    intro cur regs hinv hsp hcur _ hplen hbwCur
    simpa using E.baseCase cur regs hinv hsp hcur hplen hbwCur
  | cons d ds ih =>
    intro cur regs hinv hsp hcur hpath hplen hbwCur
    let dVal := match d with | .left => 0 | .right => 1
    let r21 := updateReg regs E.rPLen ds.length
    let r24 := updateReg r21 E.rDir dVal
    let r25 := updateReg r24 E.rPath (encodePath ds)
    have hsp21 : Cfg.InSpace E.S (E.oCore + 21, r21) :=
      inSpace_update hsp (Nat.lt_of_le_of_lt (by change ds.length ≤ regs E.rPLen; rw [hplen]; simp) (hsp E.rPLen))
    have hsp24 : Cfg.InSpace E.S (E.oCore + 24, r24) :=
      inSpace_update hsp21 (E.lit_lt (by cases d <;> simp [dVal]))
    have hsp25 : Cfg.InSpace E.S (E.oCore + 25, r25) :=
      inSpace_update hsp24 (Nat.lt_of_le_of_lt (by
        have : encodePath ds ≤ encodePath (d :: ds) := by cases d <;> simp [encodePath] <;> omega
        omega) (by have h1 : regs E.rPath < 2 ^ E.S := hsp E.rPath; rwa [hpath] at h1))
    have s19 : E.H.DetRunsTo E.x.length E.S 1 (E.oCore + 19, regs) (E.oCore + 20, regs) :=
      RuzzoATM.DetRunsTo.single hsp (by rw [E.H.stepNext_branchZero (E.hbCore 19 (by simp)), hplen]; simp)
    have s20 : E.H.DetRunsTo E.x.length E.S 1 (E.oCore + 20, regs) (E.oCore + 21, r21) :=
      RuzzoATM.DetRunsTo.single hsp (by rw [E.H.stepNext_dec (E.hbCore 20 (by simp)), hplen]; simp [r21])
    have hr21P : r21 E.rPath = encodePath (d :: ds) := by dsimp [r21]; crupd; rw [hpath]
    have s21_24 : E.H.DetRunsTo E.x.length E.S 2 (E.oCore + 21, r21) (E.oCore + 24, r24) := by
      have p21 := E.hbCore 21 (by simp)
      cases d
      · exact (RuzzoATM.DetRunsTo.single hsp21 (by rw [E.H.stepNext_branchOdd p21, hr21P]; simp [encodePath])).trans
          (RuzzoATM.DetRunsTo.single (inSpace_pc hsp21) (E.H.stepNext_setConst (E.hbCore 22 (by simp))))
      · exact (RuzzoATM.DetRunsTo.single hsp21 (by rw [E.H.stepNext_branchOdd p21, hr21P]; simp [encodePath])).trans
          (RuzzoATM.DetRunsTo.single (inSpace_pc hsp21) (E.H.stepNext_setConst (E.hbCore 23 (by simp))))
    have s24 : E.H.DetRunsTo E.x.length E.S 1 (E.oCore + 24, r24) (E.oCore + 25, r25) :=
      RuzzoATM.DetRunsTo.single hsp24 (by
        rw [E.H.stepNext_shr (E.hbCore 24 (by simp))]; dsimp [r25, r24]; crupd; rw [hr21P]
        cases d <;> simp [encodePath, Nat.mul_add_div])
    have hr25_lt : ∀ r : Fin E.H.numRegs, r.1 < E.R₀ → r25 r = regs r := fun r hr => by
      dsimp [r25, r24, r21]; crupd
    have hr25G : r25 E.rG = E.Gv := by dsimp [r25, r24, r21]; crupd; exact hinv.2.2.2.1
    let tAft := (2 + (E.tBase + ds.length * E.tStep)) + 1
    have hG25 := guessBitsBlock_spec (H := E.H) (S := E.S)
      fne fne fne E.hbG25 E.x r25 hsp25 (by rw [hr25G]; have := E.hGS; omega) tAft
    rw [hr25G] at hG25
    have hbr : ∀ v < 2 ^ E.Gv,
        let rV := updateReg (updateReg r25 E.rNext v) E.rTmp1 0
        E.H.HaltsIn E.x tAft (E.oCore + 32, rV) ∧ E.H.SpaceBoundedRun E.x E.S tAft (E.oCore + 32, rV) ∧
        E.H.eval E.x tAft (E.oCore + 32, rV) =
          (directConnLang E.F (.edge E.x.length cur d v) && decide ((E.F E.x.length).followPath v ds = some E.h)) := by
      intro v hv rV
      have hspV : Cfg.InSpace E.S (E.oCore + 32, rV) :=
        inSpace_update (inSpace_update hsp25 (E.gv_lt hv)) (Nat.two_pow_pos E.S)
      have hrV_lt : ∀ r : Fin E.H.numRegs, r.1 < E.R₀ → rV r = regs r := fun r hr => by
        dsimp [rV]; rw [updateReg_ne _ fne,
          updateReg_ne _ fne, hr25_lt r hr]
      have hcur_lt_S : cur < 2 ^ E.S := by have h1 : regs E.rCur < 2 ^ E.S := hsp E.rCur; rwa [hcur] at h1
      let r34 := updateReg rV E.r2 cur; let r35 := updateReg r34 E.r3 dVal
      let r71 := updateReg r35 E.r4 1; let r72 := updateReg r71 E.r5 v
      have hsp34 : Cfg.InSpace E.S (E.oCore + 34, r34) := inSpace_update hspV hcur_lt_S
      have hsp35 : Cfg.InSpace E.S (E.oCore + 35, r35) := inSpace_update hsp34 (E.lit_lt (by cases d <;> simp [dVal]))
      have hsp71 : Cfg.InSpace E.S (E.oCore + 71, r71) := inSpace_update hsp35 (E.lit_lt (by omega))
      have hsp72 : Cfg.InSpace E.S (E.oCore + 72, r72) := inSpace_update hsp71 (E.gv_lt hv)
      have s33 : E.H.DetRunsTo E.x.length E.S 1 (E.oCore + 33, rV) (E.oCore + 34, r34) :=
        RuzzoATM.DetRunsTo.single (inSpace_pc hspV) (by
          rw [E.H.stepNext_copy (E.hbCore 33 (by simp))]
          dsimp [r34, rV, r25, r24, r21]; crupd; erw [hcur])
      have s34 : E.H.DetRunsTo E.x.length E.S 1 (E.oCore + 34, r34) (E.oCore + 35, r35) :=
        RuzzoATM.DetRunsTo.single hsp34 (by
          rw [E.H.stepNext_copy (E.hbCore 34 (by simp) :
            E.H.prog[E.oCore + 34]? = some (.copy E.r3 E.rDir (E.oCore + 35)))]
          dsimp [r35, r34, rV, r25, r24]; crupd; rw [updateReg_same])
      have s35 : E.H.DetRunsTo E.x.length E.S 1 (E.oCore + 35, r35) (E.oCore + 71, r71) :=
        RuzzoATM.DetRunsTo.single hsp35 (E.H.stepNext_setConst (E.hbCore 35 (by simp)))
      have s71 : E.H.DetRunsTo E.x.length E.S 1 (E.oCore + 71, r71) (E.oCore + 72, r72) :=
        RuzzoATM.DetRunsTo.single hsp71 (by
          rw [E.H.stepNext_copy (E.hbCore 71 (by simp) :
            E.H.prog[E.oCore + 71]? = some (.copy E.r5 E.rNext (E.oCore + 72)))]
          dsimp [r72, r71, r35, r34, rV]; crupd; rw [updateReg_same])
      have s72 : E.H.DetRunsTo E.x.length E.S 1 (E.oCore + 72, r72) (E.oCore + 73, r72) :=
        RuzzoATM.DetRunsTo.single hsp72 (E.H.stepNext_goto (E.hbCore 72 (by simp)))
      have hqb : (ECQuery.path E.x.length cur [d] v).bitSize ≤ max E.b (max 3 E.Gv) := by
        simp only [ECQuery.bitSize, List.length_singleton]
        have h1 : bitWidth v ≤ E.Gv :=
          bitWidth_le_of_lt_two_pow (by have := E.hGn; have := bitWidth_pos E.x.length; omega) hv
        exact E.qb_le hbwCur (max_le
          (le_trans (by omega : 1 ≤ 3) (le_trans (le_max_left 3 E.Gv) (le_max_right E.b _)))
          (le_trans h1 (le_trans (le_max_right 3 E.Gv) (le_max_right E.b _))))
      have hcm := E.hCallM (.path E.x.length cur [d] v) r72 rfl hqb hsp72 (fun i hi => by
        unfold queryArity at hi
        rcases i with _ | _ | _ | _ | _ | _ | _ | i
        · dsimp [r72, r71, r35, r34]; crupd0; rw [hrV_lt _ (by dsimp [r0]; omega)]; exact hinv.1
        · dsimp [r72, r71, r35, r34]; crupd0; rw [hrV_lt _ (by dsimp [r1]; omega)]; exact hinv.2.1
        · dsimp [r72, r71, r35, r34]; crupd0; rw [updateReg_same]; rfl
        · dsimp [r72, r71, r35]; crupd0; rw [updateReg_same]; cases d <;> rfl
        · dsimp [r72, r71]; crupd0; rw [updateReg_same]; rfl
        · dsimp [r72]; rw [updateReg_same]; rfl
        · dsimp [r72, r71, r35, r34]; crupd0; rw [hrV_lt _ (by dsimp [r6]; omega)]; exact hinv.2.2.1
        · exact absurd hi (Nat.not_lt.mpr (Nat.le_add_left 7 i)))
        (fun i hi hi7 => by
          dsimp [r72, r71, r35, r34]; crupd0; rw [hrV_lt _ (by dsimp; omega)]; exact hinv.2.2.2.2.2 i hi hi7)
      have hlL := ((((s33.trans s34).trans s35).trans s71).trans s72).lift (x := E.x) (t₂ := E.tM)
      have hleL : 1 + 1 + 1 + 1 + 1 + E.tM ≤ 2 + (E.tBase + ds.length * E.tStep) := by dsimp [tBase]; omega
      let r37 := updateReg rV E.rCur v
      have s36 : E.H.DetRunsTo E.x.length E.S 1 (E.oCore + 36, rV) (E.oCore + 37, r37) :=
        RuzzoATM.DetRunsTo.single (inSpace_pc hspV) (by
          rw [E.H.stepNext_copy (E.hbCore 36 (by simp))]
          dsimp [r37, rV]; crupd; erw [updateReg_same]; rfl)
      have hsp37 : Cfg.InSpace E.S (E.oCore + 37, r37) := inSpace_update hspV (E.gv_lt hv)
      have s37 : E.H.DetRunsTo E.x.length E.S 1 (E.oCore + 37, r37) (E.oCore + 19, r37) :=
        RuzzoATM.DetRunsTo.single hsp37 (E.H.stepNext_goto (E.hbCore 37 (by simp)))
      have hinv37 : E.Inv r37 := E.inv_of_eq hinv (fun r hr => by
        rcases hr with hlt | h3 | h5
        · dsimp [r37]; rw [updateReg_ne _ fne, hrV_lt r hlt]
        · dsimp [r37, rV, r25, r24, r21]; crupd
        · dsimp [r37, rV, r25, r24, r21]; crupd)
      have hrec := ih v r37 hinv37 hsp37 (by dsimp [r37]; rw [updateReg_same])
        (by dsimp [r37, rV, r25]; crupd; rw [updateReg_same])
        (by dsimp [r37, rV, r25, r24, r21]; crupd; rw [updateReg_same])
        (le_trans (bitWidth_le_of_lt_two_pow (by have := E.hGn; have := bitWidth_pos E.x.length; omega) hv)
          (le_max_right _ _))
      have hlR := (s36.trans s37).lift (x := E.x) (t₂ := E.tBase + ds.length * E.tStep)
      rw [show 1 + 1 + (E.tBase + ds.length * E.tStep) = 2 + (E.tBase + ds.length * E.tStep) by omega] at hlR
      have hst32 := E.H.stepNext_branchUniv (n := E.x.length) (regs := rV) (E.hbCore 32 (by simp))
      refine ⟨(E.H.step_univ hst32).1.mpr ⟨E.H.haltsIn_mono (hlL.1.mpr hcm.1) hleL, hlR.1.mpr hrec.1⟩, ?_, ?_⟩
      · rw [RuzzoATM.SpaceBoundedRun, hst32]
        exact ⟨hspV, E.H.spaceBoundedRun_mono_fuel_of_haltsIn (hlL.1.mpr hcm.1) (hlL.2.1.mpr hcm.2.1) hleL,
          hlR.2.1.mpr hrec.2.1⟩
      · rw [(E.H.step_univ hst32).2, E.H.eval_eq_of_haltsIn (hlL.1.mpr hcm.1) hleL, hlL.2.2, hcm.2.2,
          hlR.2.2, hrec.2.2]; rfl
    have hl := (((s19.trans s20).trans s21_24).trans s24).lift (x := E.x) (t₂ := 4 * E.Gv + 3 + tAft)
    have hbud : 1 + 1 + 2 + 1 + (4 * E.Gv + 3 + tAft) ≤ E.tBase + (d :: ds).length * E.tStep := by
      simp only [List.length_cons, Nat.add_mul, Nat.one_mul]; dsimp [tAft, tStep]; omega
    have hH := hl.1.mpr (hG25.1.mpr (fun v hv => (hbr v hv).1))
    have hS' := hl.2.1.mpr (hG25.2.1.mpr (fun v hv => (hbr v hv).2.1))
    refine ⟨E.H.haltsIn_mono hH hbud, E.H.spaceBoundedRun_mono_fuel_of_haltsIn hH hS' hbud, ?_⟩
    rw [E.H.eval_eq_of_haltsIn hH hbud, hl.2.2]
    cases hdir : (E.F E.x.length).followDir cur d with
    | none =>
      simp only [RuzzoCircuit.followPath, hdir, reduceCtorEq, decide_false]
      cases hres : E.H.eval E.x (4 * E.Gv + 3 + tAft) (E.oCore + 25, r25) with
      | false => rfl
      | true => obtain ⟨v, hv, hev⟩ := hG25.2.2.mp hres; rw [(hbr v hv).2.2] at hev; simp [directConnLang, hdir] at hev
    | some w =>
      have hw_lt : w < 2 ^ E.Gv :=
        Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le ((E.F E.x.length).followDir_gt hdir).2.2 E.hSize)
          (le_of_lt (Nat.lt_of_lt_of_le (lt_two_pow_bitWidth (E.Z E.x.length)) (Nat.pow_le_pow_right (by omega) E.hGZ)))
      simp only [RuzzoCircuit.followPath, hdir]
      cases hwant : decide ((E.F E.x.length).followPath w ds = some E.h) with
      | false =>
        cases hres : E.H.eval E.x (4 * E.Gv + 3 + tAft) (E.oCore + 25, r25) with
        | false => rfl
        | true =>
          obtain ⟨v, hv, hev⟩ := hG25.2.2.mp hres; rw [(hbr v hv).2.2, Bool.and_eq_true] at hev
          have hvw : w = v := by simpa [directConnLang, hdir] using hev.1
          subst hvw; rw [hwant] at hev; cases hev.2
      | true =>
        exact hG25.2.2.mpr ⟨w, hw_lt, by
          rw [(hbr w hw_lt).2.2, hwant, Bool.and_true]; simp [directConnLang, hdir]⟩

private theorem hbCmpLt (E : CollapseEnv) :
    HasBlock E.H (E.oCore + 0)
      (cmpLtBlock E.r4 E.rLim E.rTmp1 E.rTmp2 E.rFlag (E.oCore + 0) (E.oCore + 13) (E.oCore + 18)) := by
  intro i hi; simp only [cmpLtBlock, List.length_cons, List.length_nil] at hi
  have h1 := E.hbCore i (by simp; omega); rw [Nat.add_zero, h1]
  rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | i
  all_goals first | exact absurd hi (Nat.not_lt.mpr (Nat.le_add_left 13 i)) | rfl

private theorem runCore (E : CollapseEnv) (g : Nat) (p : ConnPath)
    (rC0 initRegs : Fin E.H.numRegs → Nat)
    (hspC0 : Cfg.InSpace E.S (E.oCore, rC0))
    (hpresC0 : ∀ r : Fin E.H.numRegs, r.1 < E.R₀ + 12 → r.1 ≠ E.R₀ + 4 → r.1 ≠ E.R₀ + 5 → rC0 r = initRegs r)
    (hinit : ∀ i (hi : i < queryArity),
      initRegs ⟨i, by unfold queryArity at hi; have := E.hR7; have := E.hR; omega⟩ =
        encodeECQueryRegs (.path E.x.length g p E.h) ⟨i, hi⟩)
    (hinit_hi : ∀ i (hi : i < E.R₀), 7 ≤ i → initRegs ⟨i, by have := E.hR; omega⟩ = 0)
    (hrC0_Lim : rC0 E.rLim = bitWidth (E.Z E.x.length) + 1)
    (hrC0_G : rC0 E.rG = E.Gv)
    (hbw_g : bitWidth g ≤ E.b) (hbw_p : bitWidth p.length ≤ E.b) :
    ∃ tCore : Nat,
      tCore ≤ (if p.length ≤ bitWidth (E.Z E.x.length)
        then (8 * max E.b (E.Gv + 1) + 6) + 5 + (E.tBase + p.length * E.tStep)
        else (8 * max E.b (E.Gv + 1) + 6) + 1) ∧
      E.H.HaltsIn E.x tCore (E.oCore, rC0) ∧
      E.H.SpaceBoundedRun E.x E.S tCore (E.oCore, rC0) ∧
      E.H.eval E.x tCore (E.oCore, rC0) = extendedConnLang E.F E.Z (.path E.x.length g p E.h) := by
  have hR7 := E.hR7; have hR := E.hR
  have hpres4 : rC0 E.r4 = p.length := by
    rw [hpresC0 E.r4 (by dsimp [r4]; omega) (by dsimp [r4]; omega) (by dsimp [r4]; omega)]
    have h4 := hinit 4 (by decide); change initRegs E.r4 = _ at h4; rw [h4]; rfl
  obtain ⟨tLt, v1, v2, vf, htLt, hv1, hv2, hvf, sLt⟩ :=
    cmpLtBlock_spec (H := E.H) (n := E.x.length) (S := E.S) (off := E.oCore + 0)
      fne fne fne fne fne fne fne fne fne E.hbCmpLt rC0 hspC0 (by have := E.hS4; omega)
  rw [hpres4, hrC0_Lim] at htLt sLt
  let rC1 := updateReg (updateReg (updateReg rC0 E.rTmp1 v1) E.rTmp2 v2) E.rFlag vf
  have hspC1 : Cfg.InSpace E.S (E.oCore + 13, rC1) :=
    inSpace_update (inSpace_update (inSpace_update hspC0 hv1) hv2) hvf
  have hpre_lt : tLt ≤ 8 * max E.b (E.Gv + 1) + 6 := by
    have h2 : bitWidth (bitWidth (E.Z E.x.length) + 1) ≤ E.Gv + 1 :=
      le_trans (bitWidth_le_max_one _) (by have := E.hGZ; omega)
    omega
  by_cases hlen : p.length ≤ bitWidth (E.Z E.x.length)
  · simp only [hlen, ↓reduceIte]
    have hlt_true : (if p.length < bitWidth (E.Z E.x.length) + 1
        then E.oCore + 13 else E.oCore + 18) = E.oCore + 13 := by
      simp [Nat.lt_succ_of_le hlen]
    rw [hlt_true] at sLt
    have hpresC1 : ∀ r : Fin E.H.numRegs, r.1 < E.R₀ + 8 → r.1 ≠ E.R₀ + 4 → r.1 ≠ E.R₀ + 5 →
        rC1 r = initRegs r := fun r hr h4 h5 => by
      dsimp [rC1]; crupd; exact hpresC0 r (by omega) h4 h5
    have hC1_2 : rC1 E.r2 = g := by
      rw [hpresC1 E.r2 (by dsimp [r2]; omega) (by dsimp [r2]; omega) (by dsimp [r2]; omega)]
      have h2 := hinit 2 (by decide); change initRegs E.r2 = _ at h2; rw [h2]; rfl
    have hC1_3 : rC1 E.r3 = encodePath p := by
      rw [hpresC1 E.r3 (by dsimp [r3]; omega) (by dsimp [r3]; omega) (by dsimp [r3]; omega)]
      have h3 := hinit 3 (by decide); change initRegs E.r3 = _ at h3; rw [h3]; rfl
    have hC1_4 : rC1 E.r4 = p.length := by
      rw [hpresC1 E.r4 (by dsimp [r4]; omega) (by dsimp [r4]; omega) (by dsimp [r4]; omega)]
      have h4 := hinit 4 (by decide); change initRegs E.r4 = _ at h4; rw [h4]; rfl
    have hC1_5 : rC1 E.r5 = E.h := by
      rw [hpresC1 E.r5 (by dsimp [r5]; omega) (by dsimp [r5]; omega) (by dsimp [r5]; omega)]
      have h5 := hinit 5 (by decide); change initRegs E.r5 = _ at h5; rw [h5]; rfl
    let r14 := updateReg rC1 E.rCur g; let r15 := updateReg r14 E.rPath (encodePath p)
    let r16 := updateReg r15 E.rPLen p.length; let r17 := updateReg r16 E.rTarget E.h
    have hsp14 : Cfg.InSpace E.S (E.oCore + 14, r14) := inSpace_update hspC1 (by rw [← hC1_2]; exact hspC1 E.r2)
    have hsp15 : Cfg.InSpace E.S (E.oCore + 15, r15) := inSpace_update hsp14 (by rw [← hC1_3]; exact hspC1 E.r3)
    have hsp16 : Cfg.InSpace E.S (E.oCore + 16, r16) := inSpace_update hsp15 (by rw [← hC1_4]; exact hspC1 E.r4)
    have hsp17 : Cfg.InSpace E.S (E.oCore + 17, r17) := inSpace_update hsp16 (by rw [← hC1_5]; exact hspC1 E.r5)
    have s13 : E.H.DetRunsTo E.x.length E.S 1 (E.oCore + 13, rC1) (E.oCore + 14, r14) :=
      RuzzoATM.DetRunsTo.single hspC1 (by rw [E.H.stepNext_copy (E.hbCore 13 (by simp)), hC1_2])
    have s14 : E.H.DetRunsTo E.x.length E.S 1 (E.oCore + 14, r14) (E.oCore + 15, r15) :=
      RuzzoATM.DetRunsTo.single hsp14 (by
        rw [E.H.stepNext_copy (E.hbCore 14 (by simp))]; dsimp [r15, r14]; crupd; rw [hC1_3])
    have s15 : E.H.DetRunsTo E.x.length E.S 1 (E.oCore + 15, r15) (E.oCore + 16, r16) :=
      RuzzoATM.DetRunsTo.single hsp15 (by
        rw [E.H.stepNext_copy (E.hbCore 15 (by simp))]; dsimp [r16, r15, r14]; crupd; rw [hC1_4])
    have s16 : E.H.DetRunsTo E.x.length E.S 1 (E.oCore + 16, r16) (E.oCore + 17, r17) :=
      RuzzoATM.DetRunsTo.single hsp16 (by
        rw [E.H.stepNext_copy (E.hbCore 16 (by simp))]; dsimp [r17, r16, r15, r14]; crupd; rw [hC1_5])
    have s17 : E.H.DetRunsTo E.x.length E.S 1 (E.oCore + 17, r17) (E.oCore + 19, r17) :=
      RuzzoATM.DetRunsTo.single hsp17 (E.H.stepNext_goto (E.hbCore 17 (by simp)))
    have hr17_lt : ∀ r : Fin E.H.numRegs, r.1 < E.R₀ → r17 r = initRegs r := fun r hr => by
      dsimp [r17, r16, r15, r14]; crupd
      exact hpresC1 r (by omega) (by omega) (by omega)
    have hinv17 : E.Inv r17 :=
      ⟨by rw [hr17_lt E.r0 (by dsimp [r0]; omega)]
          have h0 := hinit 0 (by decide); change initRegs E.r0 = _ at h0; rw [h0]; rfl,
       by rw [hr17_lt E.r1 (by dsimp [r1]; omega)]
          have h1 := hinit 1 (by decide); change initRegs E.r1 = _ at h1; rw [h1]; rfl,
       by rw [hr17_lt E.r6 (by dsimp [r6]; omega)]
          have h6 := hinit 6 (by decide); change initRegs E.r6 = _ at h6; rw [h6]; rfl,
       by dsimp [r17, r16, r15, r14, rC1]; crupd; exact hrC0_G,
       by dsimp [r17]; rw [updateReg_same],
       fun i hi hi7 => by rw [hr17_lt ⟨i, by omega⟩ hi]; exact hinit_hi i hi hi7⟩
    have hLrun := E.walkLoop p g r17 hinv17 hsp17
      (by dsimp [r17, r16, r15, r14]; crupd; rw [updateReg_same])
      (by dsimp [r17, r16, r15]; crupd; rw [updateReg_same])
      (by dsimp [r17, r16]; crupd; rw [updateReg_same])
      (le_trans hbw_g (le_max_left _ _))
    have hlAll := (((((sLt.trans s13).trans s14).trans s15).trans s16).trans s17).lift
      (x := E.x) (t₂ := E.tBase + p.length * E.tStep)
    refine ⟨tLt + 1 + 1 + 1 + 1 + 1 + (E.tBase + p.length * E.tStep), by omega,
      hlAll.1.mpr hLrun.1, hlAll.2.1.mpr hLrun.2.1, ?_⟩
    change E.H.eval E.x (tLt + 1 + 1 + 1 + 1 + 1 + (E.tBase + p.length * E.tStep)) (E.oCore + 0, rC0) = _
    rw [hlAll.2.2, hLrun.2.2]
    unfold extendedConnLang; simp [hlen]
  · simp only [hlen, ↓reduceIte]
    have hlt_false : (if p.length < bitWidth (E.Z E.x.length) + 1
        then E.oCore + 13 else E.oCore + 18) = E.oCore + 18 := by
      simp [show ¬ p.length < bitWidth (E.Z E.x.length) + 1 by omega]
    rw [hlt_false] at sLt
    have hl := sLt.lift (x := E.x) (t₂ := 1)
    have hrj := E.H.stepNext_reject (n := E.x.length) (regs := rC1) (E.hbCore 18 (by simp))
    have hH : E.H.HaltsIn E.x (tLt + 1) (E.oCore, rC0) :=
      hl.1.mpr (by rw [RuzzoATM.HaltsIn, hrj]; trivial)
    have hS' : E.H.SpaceBoundedRun E.x E.S (tLt + 1) (E.oCore, rC0) :=
      hl.2.1.mpr (by rw [RuzzoATM.SpaceBoundedRun, hrj]; exact ⟨hspC1, trivial⟩)
    refine ⟨tLt + 1, by omega, hH, hS', ?_⟩
    change E.H.eval E.x (tLt + 1) (E.oCore + 0, rC0) = _
    rw [hl.2.2, show E.H.eval E.x 1 (E.oCore + 18, rC1) = false by simp [RuzzoATM.eval, hrj]]
    unfold extendedConnLang; simp [hlen]

end CollapseEnv

private theorem ruzzo_s_bound {cS_M dS_M aG bG cS dS L b Gv : Nat}
    (h1 : cS_M * (1 + aG) + 1 ≤ cS) (h2 : cS_M * (bG + 3) + dS_M ≤ dS)
    (hGv : Gv ≤ aG * L + bG) :
    cS_M * (L + max b (max 3 Gv)) + dS_M ≤ cS * (L + b) + dS := by
  have hsum : L + max b (max 3 Gv) ≤ (1 + aG) * (L + b) + (bG + 3) := by
    have : (1 + aG) * (L + b) = L + b + aG * L + aG * b := by
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_add]; omega
    omega
  have hmul : cS_M * (L + max b (max 3 Gv)) ≤ cS_M * (1 + aG) * (L + b) + cS_M * (bG + 3) := by
    have := Nat.mul_le_mul_left cS_M hsum
    conv_rhs at this => rw [Nat.mul_add, ← Nat.mul_assoc]
    exact this
  have hmul2 := Nat.mul_le_mul_right (L + b) (by omega : cS_M * (1 + aG) ≤ cS)
  omega

private theorem ruzzo_tm_bound {cT_M dT_M aG bG L b Gv : Nat}
    (hGv : Gv ≤ aG * L + bG) :
    cT_M * (L + max b (max 3 Gv)) + dT_M ≤ cT_M * (1 + aG) * L + cT_M * b + cT_M * (bG + 3) + dT_M := by
  have h1 : L + max b (max 3 Gv) ≤ (1 + aG) * L + b + (bG + 3) := by
    rw [Nat.add_mul, Nat.one_mul]; omega
  have h2 := Nat.mul_le_mul_left cT_M h1
  conv_rhs at h2 => rw [Nat.mul_add, Nat.mul_add, ← Nat.mul_assoc]
  omega

private theorem ruzzo_tb
    {subBZ_cT subBZ_dT subG_cT subG_dT cT_M dT_M aG bG aSq bSq L Tn b Gv pLen tBZ tG tCore tM : Nat}
    (hL3 : 3 ≤ L) (hp_le : pLen ≤ L) (hGv_le : Gv ≤ aG * L + bG)
    (hLog_le_Sq : L ≤ L * L) (hSq : L * L ≤ aSq * Tn + bSq)
    (htBZ : tBZ ≤ subBZ_cT * Tn + subBZ_dT) (htG : tG ≤ subG_cT * Tn + subG_dT)
    (htM_le : tM ≤ cT_M * (1 + aG) * L + cT_M * b + cT_M * (bG + 3) + dT_M)
    (htCore : tCore ≤ (8 * max b (Gv + 1) + 6) + 5 +
      (7 * max (max b Gv) b + 15 + (4 * Gv + 12) + tM + pLen * (4 * Gv + 12))) :
    let cStep := 4 * aG + 4 * bG + 12 + cT_M * (1 + aG) + 19 * aG + 30
    let cT := subBZ_cT + subG_cT + cStep * aSq + cT_M + 20
    let dT := subBZ_dT + subG_dT + cStep * bSq + cT_M * (bG + 3) + dT_M + 19 * bG + 80
    1 + tBZ + 1 + 1 + tG + 1 + tCore ≤ cT * (Tn + b) + dT := by
  intro cStep cT dT
  have hpt : pLen * (4 * Gv + 12) ≤ (4 * aG + 4 * bG + 12) * (L * L) := by
    have h1 : 4 * Gv + 12 ≤ (4 * aG + 4 * bG + 12) * L := by
      have h2 : 4 * bG + 12 ≤ (4 * bG + 12) * L := Nat.le_mul_of_pos_right _ (by omega)
      have h3 : (4 * aG + 4 * bG + 12) * L = 4 * (aG * L) + (4 * bG + 12) * L := by
        rw [Nat.add_mul, Nat.add_mul, Nat.mul_assoc, Nat.add_mul]; omega
      omega
    have := Nat.mul_le_mul hp_le h1
    rwa [← Nat.mul_assoc, Nat.mul_comm L (4 * aG + 4 * bG + 12), Nat.mul_assoc] at this
  have hstep_sq : (4 * aG + 4 * bG + 12) * (L * L) + (cT_M * (1 + aG) + 19 * aG + 30) * L ≤
      cStep * aSq * Tn + cStep * bSq := by
    have h1 : (4 * aG + 4 * bG + 12) * (L * L) + (cT_M * (1 + aG) + 19 * aG + 30) * L ≤ cStep * (L * L) := by
      have h2 := Nat.mul_le_mul_left (cT_M * (1 + aG) + 19 * aG + 30) hLog_le_Sq
      have h3 : cStep * (L * L) = (4 * aG + 4 * bG + 12) * (L * L) +
          (cT_M * (1 + aG) + 19 * aG + 30) * (L * L) := by
        dsimp [cStep]; simp only [Nat.add_mul]; omega
      omega
    have h4 := le_trans h1 (Nat.mul_le_mul_left cStep hSq)
    conv_rhs at h4 => rw [Nat.mul_add, ← Nat.mul_assoc]
    exact h4
  have h19 : 19 * Gv ≤ 19 * aG * L + 19 * bG := by
    have := Nat.mul_le_mul_left 19 hGv_le
    conv_rhs at this => rw [Nat.mul_add, ← Nat.mul_assoc]
    exact this
  have h19s : (cT_M * (1 + aG) + 19 * aG + 30) * L = cT_M * (1 + aG) * L + 19 * aG * L + 30 * L := by
    rw [Nat.add_mul, Nat.add_mul]
  have hCT_T : subBZ_cT * Tn + subG_cT * Tn + cStep * aSq * Tn ≤ cT * Tn := by
    have := Nat.mul_le_mul_right Tn (by dsimp [cT]; omega : subBZ_cT + subG_cT + cStep * aSq ≤ cT)
    rwa [Nat.add_mul, Nat.add_mul] at this
  have hCT_b : cT_M * b + 15 * b ≤ cT * b := by
    have := Nat.mul_le_mul_right b (by dsimp [cT]; omega : cT_M + 15 ≤ cT)
    rwa [Nat.add_mul] at this
  rw [Nat.mul_add]; dsimp [dT]; omega

/-- **Ruzzo (1981), Uniformity Collapse (`U_D → U_E^*` for `T ≥ Ω((log Z)²)`):**
Every `U_D`-uniform circuit family of size `≤ Z(n)` is `U_E^*`-uniform at depth `T(n)` whenever
`bitWidth (Z n)` and `G(n) = Θ(log Z(n))` are constructible and `(log Z(n))² ≤ O(T(n))`. -/
theorem isUEStarUniform_of_isUDUniform_of_log_sq
    {F : CircuitFamily} {Z T G : Nat → Nat}
    (hSize : ∀ n, (F n).size ≤ Z n)
    (hUD : IsUDUniform F Z)
    (subBZ : BoundSubroutine T (logBound Z) (fun n => bitWidth (Z n)))
    (subG : BoundSubroutine T (logBound Z) G)
    (hG_lo : ∀ n, logBound Z n ≤ G n)
    (hG_hi : ∃ a b, ∀ n, G n ≤ a * logBound Z n + b)
    (hLogSq : ∃ a b, ∀ n, logBound Z n * logBound Z n ≤ a * T n + b) :
    IsUEStarUniform F Z T := by
  obtain ⟨M, cT_M, dT_M, cS_M, dS_M, hReg, hni, hdec⟩ := queryInDTIME_subset_queryInATISP hUD
  obtain ⟨aG, bG, hG⟩ := hG_hi; obtain ⟨aSq, bSq, hSq⟩ := hLogSq
  let R₀ := M.numRegs; let subR := max subBZ.numRegs subG.numRegs; let R := R₀ + 12 + subR
  have hR7 : 7 ≤ R₀ := hReg
  have hSubBZ : subBZ.numRegs ≤ subR := le_max_left _ _
  have hSubG : subG.numRegs ≤ subR := le_max_right _ _
  let r0 : Fin R := ⟨0, by omega⟩; let r1 : Fin R := ⟨1, by omega⟩
  let rLim : Fin R := ⟨R₀ + 4, by omega⟩; let rG : Fin R := ⟨R₀ + 5, by omega⟩
  let rSub0 : Fin R := ⟨R₀ + 12, by have := subBZ.numRegs_pos; omega⟩
  let mapM : Fin M.numRegs → Fin R := fun r => ⟨r.1, by omega⟩
  let mapBZ : Fin subBZ.numRegs → Fin R := fun r => ⟨R₀ + 12 + r.1, by omega⟩
  let mapG : Fin subG.numRegs → Fin R := fun r => ⟨R₀ + 12 + r.1, by omega⟩
  have hinjM : Function.Injective mapM := fun a b h => Fin.ext (by simpa [mapM] using congrArg Fin.val h)
  have hinjBZ : Function.Injective mapBZ := fun a b h =>
    Fin.ext (by have := congrArg Fin.val h; dsimp [mapBZ] at this; omega)
  have hinjG : Function.Injective mapG := fun a b h =>
    Fin.ext (by have := congrArg Fin.val h; dsimp [mapG] at this; omega)
  let oBZ := 1; let oBZPost := oBZ + subBZ.prog.length; let oG := oBZPost + 2
  let oGPost := oG + subG.prog.length; let oCore := oGPost + 1; let oM := oCore + 73
  let ps0 : List (Instr R) := [.branchZero r1 oM oBZ]
  let ps1 := relocateSub subBZ.prog mapBZ oBZ oBZPost
  let ps2 : List (Instr R) := [.copy rLim rSub0 (oBZPost + 1), .inc rLim oG]
  let ps3 := relocateSub subG.prog mapG oG oGPost
  let ps4 : List (Instr R) := [.copy rG rSub0 oCore]
  let pStart := ps0 ++ ps1 ++ ps2 ++ ps3 ++ ps4
  let pCore := collapseCore R₀ R hR7 (by omega) oCore
  let H : RuzzoATM := ⟨R, (pStart ++ pCore) ++ M.relocateProg mapM oM⟩
  have hHni : H.NoInputReads := by
    intro ins hm idx exp oob; simp only [H, pStart, pCore, List.mem_append] at hm
    rcases hm with (((((h | h) | h) | h) | h) | h) | h
    · simp only [ps0, List.mem_singleton] at h; subst h; simp
    · exact relocateSub_noInputReads subBZ.noInputReads _ _ _ ins h idx exp oob
    · simp only [ps2, List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl <;> simp
    · exact relocateSub_noInputReads subG.noInputReads _ _ _ ins h idx exp oob
    · simp only [ps4, List.mem_singleton] at h; subst h; simp
    · exact collapseCore_noInputReads R₀ R hR7 (by omega) oCore ins h idx exp oob
    · exact relocateProg_noInputReads hni mapM oM ins h idx exp oob
  let cS := max (max subBZ.cS subG.cS) (max (cS_M * (1 + aG) + 1) (aG + 4))
  let dS := max (max subBZ.dS subG.dS) (max (cS_M * (bG + 3) + dS_M) (bG + 5))
  let cStep := 4 * aG + 4 * bG + 12 + cT_M * (1 + aG) + 19 * aG + 30
  let cT := subBZ.cT + subG.cT + cStep * aSq + cT_M + 20
  let dT := subBZ.dT + subG.dT + cStep * bSq + cT_M * (bG + 3) + dT_M + 19 * bG + 80
  refine ⟨H, cT, dT, cS, dS, by dsimp [H, R]; unfold queryArity; omega, hHni, ?_⟩
  intro q
  let n := q.inputLen; let b := q.bitSize; let x := List.replicate n false
  have hx_len : x.length = n := List.length_replicate
  let S := cS * (logBound Z n + b) + dS; let Gv := G n
  have hL3 : 3 ≤ logBound Z n := three_le_logBound Z n
  have hGn : bitWidth n ≤ Gv := le_trans (bitWidth_le_logBound Z n) (hG_lo n)
  have hGZ : bitWidth (Z n) ≤ Gv := le_trans (bitWidth_size_le_logBound Z n) (hG_lo n)
  have hGv_le : Gv ≤ aG * logBound Z n + bG := hG n
  have hGS : Gv + 1 ≤ S := by
    have h1 : aG + 4 ≤ cS := by dsimp [cS]; omega
    have h2 : bG + 5 ≤ dS := by dsimp [dS]; omega
    have h3 := Nat.mul_le_mul_right (logBound Z n) (by omega : aG ≤ cS)
    have h4 : cS * logBound Z n ≤ cS * (logBound Z n + b) := Nat.mul_le_mul_left _ (by omega)
    dsimp [S]; omega
  have hS4 : 4 ≤ S := by
    have h1 : bG + 5 ≤ dS := by dsimp [dS]; omega
    dsimp [S]; omega
  have hb_lt_S : b ≤ S := by
    have h1 : 1 ≤ cS := by dsimp [cS]; omega
    have h2 : b ≤ cS * b := Nat.le_mul_of_pos_left _ h1
    have h3 : cS * b ≤ cS * (logBound Z n + b) := Nat.mul_le_mul_left _ (by omega)
    dsimp [S]; omega
  have hS_M : cS_M * (logBound Z n + max b (max 3 Gv)) + dS_M ≤ S :=
    ruzzo_s_bound (by dsimp [cS]; omega) (by dsimp [dS]; omega) hGv_le
  have hpStartLen : pStart.length = oCore := by
    simp only [pStart, ps0, ps1, ps2, ps3, ps4, List.length_append, List.length_cons, List.length_nil,
      relocateSub_length, oCore, oGPost, oG, oBZPost, oBZ]
  have hbStartCore : HasBlock H 0 (pStart ++ pCore) := (hasBlock_self H).append_left
  have hbStart : HasBlock H 0 pStart := hbStartCore.append_left
  have hbCore : HasBlock H oCore pCore := by
    have h := hbStartCore.append_right; rwa [Nat.zero_add, hpStartLen] at h
  have hembM : EmbedsAt H M mapM oM := by
    have hlen : (pStart ++ pCore).length = oM := by
      simp only [List.length_append, hpStartLen, pCore, collapseCore_length, oM]
    have hE := embedsAt_of_split (H := H) (M := M) hinjM (pStart ++ pCore) []
      (by rw [hlen]; simp only [H, List.append_nil])
    rwa [hlen] at hE
  let tM := cT_M * (logBound Z n + max b (max 3 Gv)) + dT_M
  have hCallM : ∀ (q' : ECQuery) (regs : Fin R → Nat),
      q'.inputLen = x.length → q'.bitSize ≤ max b (max 3 Gv) → Cfg.InSpace S (oM, regs) →
      (∀ i (hi : i < queryArity), regs ⟨i, by unfold queryArity at hi; omega⟩ = encodeECQueryRegs q' ⟨i, hi⟩) →
      (∀ i (hi : i < R₀), 7 ≤ i → regs ⟨i, by omega⟩ = 0) →
      H.HaltsIn x tM (oM, regs) ∧ H.SpaceBoundedRun x S tM (oM, regs) ∧
      H.eval x tM (oM, regs) = liftDCPred (directConnLang F) q' := by
    intro q' regs hqn hqb hsp hq7 hqhi
    obtain ⟨hh, hsb, hev⟩ := hdec q'
    have hqn' : q'.inputLen = n := hqn.trans hx_len
    have ht_le : cT_M * (logBound Z q'.inputLen + q'.bitSize) + dT_M ≤ tM := by
      rw [hqn']; exact Nat.add_le_add_right (Nat.mul_le_mul_left cT_M (Nat.add_le_add_left hqb _)) dT_M
    have hs_le : cS_M * (logBound Z q'.inputLen + q'.bitSize) + dS_M ≤ S := by
      rw [hqn']
      exact le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left cS_M (Nat.add_le_add_left hqb _)) dS_M) hS_M
    have hxlen : (List.replicate q'.inputLen false).length = x.length := by simp [hqn]
    have hh_x := (M.haltsIn_congr_len hxlen _ _).mp (M.haltsIn_mono hh ht_le)
    have hsb_x := (M.spaceBoundedRun_congr_len hxlen _ _ _).mp
      (M.spaceBoundedRun_mono_space (M.spaceBoundedRun_mono_fuel_of_haltsIn hh hsb ht_le) hs_le)
    have hev_x := (M.eval_noInputReads hni hxlen _ _).symm.trans ((M.eval_eq_of_haltsIn hh ht_le).trans hev)
    have hreg_eq : (fun r => regs (mapM r)) = (initQueryCfg M.numRegs q').2 := by
      funext ⟨i, hi⟩; simp only [initQueryCfg]; split_ifs with hlt
      · exact hq7 i hlt
      · exact hqhi i hi (by unfold queryArity at hlt; omega)
    have hct : oM = clampTarget M.prog.length oM 0 := by unfold clampTarget; split_ifs <;> omega
    rw [hct, embed_haltsIn hembM, hreg_eq, embed_eval hembM, hreg_eq]
    exact ⟨hh_x, embed_spaceBoundedRun hembM x S tM 0 regs (fun r _ => hsp r) (by rwa [hreg_eq]), hev_x⟩
  have hsp0 : Cfg.InSpace S (initQueryCfg R q) := fun ⟨i, hi⟩ => by
    simp only [initQueryCfg]; split_ifs with hlt
    · exact Nat.lt_of_lt_of_le (encodeECQueryRegs_lt_two_pow_bitSize q ⟨i, hlt⟩)
        (Nat.pow_le_pow_right (by omega) hb_lt_S)
    · exact Nat.two_pow_pos S
  have hbP3 : HasBlock H 0 (ps0 ++ ps1 ++ ps2 ++ ps3) := hbStart.append_left
  have hbP2 : HasBlock H 0 (ps0 ++ ps1 ++ ps2) := hbP3.append_left
  have hbP1 : HasBlock H 0 (ps0 ++ ps1) := hbP2.append_left
  have hbS0 : H.prog[0]? = some (.branchZero r1 oM oBZ) := by simpa [ps0] using hbP1.append_left 0 (by simp [ps0])
  have hLog_le_Sq : logBound Z n ≤ logBound Z n * logBound Z n := Nat.le_mul_of_pos_left _ (by omega)
  have htM_le : tM ≤ cT_M * (1 + aG) * logBound Z n + cT_M * b + cT_M * (bG + 3) + dT_M :=
    ruzzo_tm_bound hGv_le
  cases q with
  | gateKind n' g k =>
    have s0 : H.DetRunsTo x.length S 1 (initQueryCfg R (.gateKind n' g k))
        (oM, (initQueryCfg R (.gateKind n' g k)).2) :=
      RuzzoATM.DetRunsTo.single hsp0 (by
        change H.stepNext x.length (0, (initQueryCfg R (.gateKind n' g k)).2) = _
        rw [H.stepNext_branchZero hbS0]; simp [initQueryCfg, r1, encodeECQueryRegs, queryArity])
    have hcm := hCallM (.gateKind n' g k) (initQueryCfg R (.gateKind n' g k)).2 hx_len.symm (le_max_left _ _)
      (inSpace_pc hsp0) (fun i hi => by simp [initQueryCfg, hi])
      (fun i hi hi7 => by simp [initQueryCfg, show ¬ i < queryArity by unfold queryArity; omega])
    have hl := s0.lift (x := x) (t₂ := tM)
    have htb : 1 + tM ≤ cT * (T n + b) + dT :=
      have h0 : (0 : Nat) ≤ subBZ.cT * T n + subBZ.dT := Nat.zero_le _
      have h1 : (0 : Nat) ≤ subG.cT * T n + subG.dT := Nat.zero_le _
      have h2 : tM ≤ (8 * max b (Gv + 1) + 6) + 5 +
          (7 * max (max b Gv) b + 15 + (4 * Gv + 12) + tM + 0 * (4 * Gv + 12)) := by omega
      le_trans (by omega : 1 + tM ≤ 1 + 0 + 1 + 1 + 0 + 1 + tM)
        (ruzzo_tb hL3 (Nat.zero_le _) hGv_le hLog_le_Sq (hSq n) h0 h1 htM_le h2)
    have hH := H.haltsIn_mono (hl.1.mpr hcm.1) htb
    refine ⟨hH, H.spaceBoundedRun_mono_fuel_of_haltsIn (hl.1.mpr hcm.1) (hl.2.1.mpr hcm.2.1) htb, ?_⟩
    rw [H.eval_eq_of_haltsIn (hl.1.mpr hcm.1) htb, hl.2.2, hcm.2.2]; rfl
  | path n' g p h =>
    have s0 : H.DetRunsTo x.length S 1 (initQueryCfg R (.path n' g p h))
        (oBZ, (initQueryCfg R (.path n' g p h)).2) :=
      RuzzoATM.DetRunsTo.single hsp0 (by
        change H.stepNext x.length (0, (initQueryCfg R (.path n' g p h)).2) = _
        rw [H.stepNext_branchZero hbS0]; simp [initQueryCfg, r1, encodeECQueryRegs, queryArity])
    have hbSubBZ : HasBlock H oBZ (relocateSub subBZ.prog mapBZ oBZ oBZPost) := by
      simpa [ps0, ps1, oBZ] using hbP1.append_right
    have hlen1 : (ps0 ++ ps1).length = oBZPost := by
      simp only [ps0, ps1, List.length_append, List.length_singleton, relocateSub_length, oBZPost, oBZ]
    have hbBZ0 : H.prog[oBZPost]? = some (.copy rLim rSub0 (oBZPost + 1)) := by
      simpa [hlen1, ps2] using hbP2.append_right 0 (by simp [ps2])
    have hbBZ1 : H.prog[oBZPost + 1]? = some (.inc rLim oG) := by
      simpa [hlen1, ps2] using hbP2.append_right 1 (by simp [ps2])
    have hlen2 : (ps0 ++ ps1 ++ ps2).length = oG := by
      simp only [ps0, ps1, ps2, List.length_append, List.length_cons, List.length_nil,
        relocateSub_length, oG, oBZPost, oBZ]
    have hbSubG : HasBlock H oG (relocateSub subG.prog mapG oG oGPost) := by
      have h1 := hbP3.append_right; rwa [Nat.zero_add, hlen2] at h1
    have hlen3 : (ps0 ++ ps1 ++ ps2 ++ ps3).length = oGPost := by
      simp only [ps0, ps1, ps2, ps3, List.length_append, List.length_cons, List.length_nil,
        relocateSub_length, oGPost, oG, oBZPost, oBZ]
    have hbG0 : H.prog[oGPost]? = some (.copy rG rSub0 oCore) := by
      have h1 := hbStart.append_right 0 (by simp [ps4]); rwa [Nat.zero_add, hlen3, Nat.add_zero] at h1
    have hS_sub : ∀ c d, c ≤ cS → d ≤ dS → c * logBound Z n + d ≤ S := fun c d hc hd => by
      have h1 := Nat.mul_le_mul_right (logBound Z n) hc
      have h2 : cS * logBound Z n ≤ cS * (logBound Z n + b) := Nat.mul_le_mul_left _ (by omega)
      dsimp [S]; omega
    obtain ⟨tBZ, rBZE, htBZ, hrBZOut, hrBZOther, hspBZE, sSubBZ⟩ :=
      subBZ.embed (H := H) (n := x.length) (S' := S) hinjBZ hbSubBZ (initQueryCfg R (.path n' g p h)).2
        (by rw [hx_len]; exact hS_sub _ _ (by dsimp [cS]; omega) (by dsimp [dS]; omega)) (inSpace_pc hsp0)
    rw [hx_len] at htBZ hrBZOut
    have hBZ_lt : bitWidth (Z n) + 1 < 2 ^ S := by
      have h1 : bitWidth (Z n) + 1 ≤ Gv + 1 := by omega
      have h2 : Gv + 1 < 2 ^ (Gv + 1) := Nat.lt_two_pow_self
      exact Nat.lt_of_le_of_lt h1 (Nat.lt_of_lt_of_le h2 (Nat.pow_le_pow_right (by omega) hGS))
    let rL1 := updateReg rBZE rLim (bitWidth (Z n))
    let rL2 := updateReg rL1 rLim (bitWidth (Z n) + 1)
    have sBZ1 : H.DetRunsTo x.length S 1 (oBZPost, rBZE) (oBZPost + 1, rL1) :=
      RuzzoATM.DetRunsTo.single hspBZE (by
        rw [H.stepNext_copy hbBZ0]
        exact congrArg (StepKind.det ∘ (oBZPost + 1, ·)) (congrArg (updateReg rBZE rLim) hrBZOut))
    have hspL1 : Cfg.InSpace S (oBZPost + 1, rL1) := inSpace_update hspBZE (by omega)
    have sBZ2 : H.DetRunsTo x.length S 1 (oBZPost + 1, rL1) (oG, rL2) :=
      RuzzoATM.DetRunsTo.single hspL1 (by rw [H.stepNext_inc hbBZ1]; dsimp [rL2, rL1]; rw [updateReg_same])
    have hspL2 : Cfg.InSpace S (oG, rL2) := inSpace_update hspL1 hBZ_lt
    obtain ⟨tG, rGE, htG, hrGOut, hrGOther, hspGE, sSubG⟩ :=
      subG.embed (H := H) (n := x.length) (S' := S) hinjG hbSubG rL2
        (by rw [hx_len]; exact hS_sub _ _ (by dsimp [cS]; omega) (by dsimp [dS]; omega)) hspL2
    rw [hx_len] at htG hrGOut
    let rC0 := updateReg rGE rG Gv
    have hGv_lt_S : Gv < 2 ^ S :=
      Nat.lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right (by omega) (by omega))
    have sG1 : H.DetRunsTo x.length S 1 (oGPost, rGE) (oCore, rC0) :=
      RuzzoATM.DetRunsTo.single hspGE (by
        rw [H.stepNext_copy hbG0]
        exact congrArg (StepKind.det ∘ (oCore, ·)) (congrArg (updateReg rGE rG) hrGOut))
    have hspC0 : Cfg.InSpace S (oCore, rC0) := inSpace_update hspGE hGv_lt_S
    have hnotBZ : ∀ r : Fin R, r.1 < R₀ + 12 → ∀ m, mapBZ m ≠ r := fun r hr m hEq => by
      have := congrArg Fin.val hEq; dsimp [mapBZ] at this; omega
    have hnotG : ∀ r : Fin R, r.1 < R₀ + 12 → ∀ m, mapG m ≠ r := fun r hr m hEq => by
      have := congrArg Fin.val hEq; dsimp [mapG] at this; omega
    have hpresC0 : ∀ r : Fin R, r.1 < R₀ + 12 → r.1 ≠ R₀ + 4 → r.1 ≠ R₀ + 5 →
        rC0 r = (initQueryCfg R (.path n' g p h)).2 r := fun r hr h4 h5 => by
      dsimp [rC0]; rw [updateReg_ne _ (Fin.ne_of_val_ne (by dsimp [rG]; omega)), hrGOther r (hnotG r hr)]
      dsimp [rL2, rL1]; rw [updateReg_ne _ (Fin.ne_of_val_ne (by dsimp [rLim]; omega)),
        updateReg_ne _ (Fin.ne_of_val_ne (by dsimp [rLim]; omega)), hrBZOther r (hnotBZ r hr)]
    let E : CollapseEnv := {
      F := F, Z := Z, H := H, R₀ := R₀, hR7 := hR7, hR := by dsimp [H, R]; omega,
      oCore := oCore, x := x, h := h, b := b, S := S, Gv := Gv, tM := tM,
      hSize := by rw [hx_len]; exact hSize n, hGn := by rw [hx_len]; exact hGn,
      hGZ := by rw [hx_len]; exact hGZ, hGS := hGS, hS4 := hS4,
      hbw_h := by dsimp [b, ECQuery.bitSize]; omega, hbCore := hbCore, hCallM := hCallM
    }
    have hrC0_Lim : rC0 E.rLim = bitWidth (Z E.x.length) + 1 := by
      rw [hx_len]
      have hrl : E.rLim = rLim := rfl
      rw [hrl]; dsimp [rC0]
      rw [updateReg_ne _ (Fin.ne_of_val_ne (by dsimp [rLim, rG]; omega)),
        hrGOther rLim (hnotG rLim (by dsimp [rLim]; omega))]
      dsimp [rL2]; rw [updateReg_same]
    have hrC0_G : rC0 E.rG = Gv := by
      have hrg : E.rG = rG := rfl
      rw [hrg]; dsimp [rC0]; rw [updateReg_same]
    have hinit_eq : ∀ i (hi : i < queryArity),
        (initQueryCfg R (.path n' g p h)).2 ⟨i, by unfold queryArity at hi; dsimp [H, R]; omega⟩ =
          encodeECQueryRegs (.path x.length g p h) ⟨i, hi⟩ := fun i hi => by
      have hnx : x.length = n' := hx_len
      simp only [initQueryCfg, hi, ↓reduceDIte, hnx]
    obtain ⟨tCore, htCore, hHcore, hScore, hevCore⟩ :=
      E.runCore g p rC0 (initQueryCfg R (.path n' g p h)).2 hspC0 hpresC0 hinit_eq
        (fun i hi hi7 => by
          have hna : ¬ i < queryArity := by unfold queryArity; omega
          change (initQueryCfg R (.path n' g p h)).2 ⟨i, _⟩ = 0
          simp [initQueryCfg, hna])
        hrC0_Lim hrC0_G
        (by change bitWidth g ≤ b; dsimp [b, ECQuery.bitSize]; omega)
        (le_trans (bitWidth_le_max_one p.length) (by change max 1 p.length ≤ b; dsimp [b, ECQuery.bitSize]; omega))
    have hStartPre := (((((s0.trans sSubBZ).trans sBZ1).trans sBZ2).trans sSubG).trans sG1).lift
      (x := x) (t₂ := tCore)
    have hH0 := hStartPre.1.mpr hHcore
    have hS0 := hStartPre.2.1.mpr hScore
    have htb : 1 + tBZ + 1 + 1 + tG + 1 + tCore ≤ cT * (T n + b) + dT := by
      by_cases hlen : p.length ≤ bitWidth (Z n)
      · have hlen' : p.length ≤ bitWidth (E.Z E.x.length) := by
          change p.length ≤ bitWidth (Z x.length); rw [hx_len]; exact hlen
        simp only [hlen', ↓reduceIte] at htCore
        exact ruzzo_tb hL3 (le_trans hlen (bitWidth_size_le_logBound Z n))
          hGv_le hLog_le_Sq (hSq n) htBZ htG htM_le htCore
      · have hlen' : ¬ p.length ≤ bitWidth (E.Z E.x.length) := by
          change ¬ p.length ≤ bitWidth (Z x.length); rw [hx_len]; exact hlen
        simp only [hlen', ↓reduceIte] at htCore
        change tCore ≤ (8 * max b (Gv + 1) + 6) + 1 at htCore
        have h2 : tCore ≤ (8 * max b (Gv + 1) + 6) + 5 +
            (7 * max (max b Gv) b + 15 + (4 * Gv + 12) + tM + 0 * (4 * Gv + 12)) := by omega
        exact ruzzo_tb hL3 (Nat.zero_le _) hGv_le hLog_le_Sq (hSq n) htBZ htG htM_le h2
    refine ⟨H.haltsIn_mono hH0 htb, H.spaceBoundedRun_mono_fuel_of_haltsIn hH0 hS0 htb, ?_⟩
    rw [H.eval_eq_of_haltsIn hH0 htb, hStartPre.2.2, hevCore, hx_len]; rfl

/-- **Ruzzo (1981), Uniformity Collapse Equivalence for `T ≥ Ω((log Z)²)`:**
For any circuit family `F` of size `≤ Z(n)` at depth `T(n) ≥ Ω((log Z(n))²)` (with constructible
`bitWidth (Z n)` and `G(n) = Θ(log Z(n))`), `U_E`-uniformity implies `U_D`-uniformity and
`U_D`-uniformity implies `U_E^*`-uniformity (collapsing `U_D` and `U_E^*` on `NC^k` for `k ≥ 2`). -/
theorem ruzzo81_uniformity_collapse_for_log_sq
    {F : CircuitFamily} {Z T G : Nat → Nat}
    (hSize : ∀ n, (F n).size ≤ Z n)
    (subBZ : BoundSubroutine T (logBound Z) (fun n => bitWidth (Z n)))
    (subG : BoundSubroutine T (logBound Z) G)
    (hG_lo : ∀ n, logBound Z n ≤ G n)
    (hG_hi : ∃ a b, ∀ n, G n ≤ a * logBound Z n + b)
    (hLogSq : ∃ a b, ∀ n, logBound Z n * logBound Z n ≤ a * T n + b) :
    (IsUEUniform F Z → IsUDUniform F Z) ∧
    (IsUDUniform F Z → IsUEStarUniform F Z T) ∧
    (IsUEUniform F Z → IsUEStarUniform F Z T) :=
  ⟨isUDUniform_of_isUEUniform,
   fun hUD => isUEStarUniform_of_isUDUniform_of_log_sq hSize hUD subBZ subG hG_lo hG_hi hLogSq,
   fun hUE => isUEStarUniform_of_isUDUniform_of_log_sq hSize (isUDUniform_of_isUEUniform hUE)
     subBZ subG hG_lo hG_hi hLogSq⟩

/-! ## Section 3: Bit-Packing Gadgets, Linear-Log Subroutines, and Theorem 1b (`atmCircuit`) -/

/-- Deterministic 7-instruction inverted bit-peeling block (`bitNotPeelBlock`). -/
def bitNotPeelBlock {R : Nat} (src dst cnt tmp : Fin R) (off qDone : Nat) : List (Instr R) := [
  .copy tmp cnt (off + 1),
  .branchZero tmp qDone (off + 2),
  .dec tmp (off + 3),
  .branchOdd src (off + 4) (off + 5),
  .shlBit dst true (off + 6),
  .shlBit dst false (off + 6),
  .shr src (off + 1)
]

/-- Exact specification of `bitNotPeelBlock`: peels `k = regs cnt` inverted LSB bits of `src`
into `dst` in `5 * k + 2` deterministic steps, leaving `tmp = 0`. -/
theorem bitNotPeelBlock_spec {H : RuzzoATM} {off qDone n S : Nat}
    {src dst cnt tmp : Fin H.numRegs}
    (hsd : src ≠ dst) (hst : src ≠ tmp) (hdt : dst ≠ tmp)
    (hb : HasBlock H off (bitNotPeelBlock src dst cnt tmp off qDone))
    (regs : Fin H.numRegs → Nat) (hsp : Cfg.InSpace S (off, regs))
    (hfit : 2 ^ regs cnt * (regs dst + 1) ≤ 2 ^ S) :
    H.DetRunsTo n S (5 * regs cnt + 2) (off, regs)
      (qDone, updateReg (updateReg (updateReg regs tmp 0) src (regs src / 2 ^ regs cnt))
        dst (peelNotVal (regs cnt) (regs src) (regs dst))) := by
  have p0 : H.prog[off + 0]? = some (.copy tmp cnt (off + 1)) := hb 0 (by simp [bitNotPeelBlock])
  have p1 : H.prog[off + 1]? = some (.branchZero tmp qDone (off + 2)) := hb 1 (by simp [bitNotPeelBlock])
  have p2 : H.prog[off + 2]? = some (.dec tmp (off + 3)) := hb 2 (by simp [bitNotPeelBlock])
  have p3 : H.prog[off + 3]? = some (.branchOdd src (off + 4) (off + 5)) := hb 3 (by simp [bitNotPeelBlock])
  have p4 : H.prog[off + 4]? = some (.shlBit dst true (off + 6)) := hb 4 (by simp [bitNotPeelBlock])
  have p5 : H.prog[off + 5]? = some (.shlBit dst false (off + 6)) := hb 5 (by simp [bitNotPeelBlock])
  have p6 : H.prog[off + 6]? = some (.shr src (off + 1)) := hb 6 (by simp [bitNotPeelBlock])
  have hloop : ∀ (k : Nat) (r : Fin H.numRegs → Nat), r tmp = k → Cfg.InSpace S (off + 1, r) →
      2 ^ k * (r dst + 1) ≤ 2 ^ S →
      H.DetRunsTo n S (5 * k + 1) (off + 1, r)
        (qDone, updateReg (updateReg (updateReg r tmp 0) src (r src / 2 ^ k))
          dst (peelNotVal k (r src) (r dst))) := by
    intro k
    induction k with
    | zero =>
      intro r htmp hrsp _
      have s1 : H.DetRunsTo n S 1 (off + 1, r) (qDone, r) :=
        RuzzoATM.DetRunsTo.single hrsp (by rw [H.stepNext_branchZero p1, htmp]; simp)
      have hfin : updateReg (updateReg (updateReg r tmp 0) src (r src / 2 ^ 0))
          dst (peelNotVal 0 (r src) (r dst)) = r := by
        simp only [Nat.pow_zero, Nat.div_one, peelNotVal]
        rw [← htmp, updateReg_self, updateReg_self, updateReg_self]
      rwa [hfin]
    | succ k ih =>
      intro r htmp hrsp hkfit
      have s1 : H.DetRunsTo n S 1 (off + 1, r) (off + 2, r) :=
        RuzzoATM.DetRunsTo.single hrsp (by rw [H.stepNext_branchZero p1, htmp]; simp)
      have s2 : H.DetRunsTo n S 1 (off + 2, r) (off + 3, updateReg r tmp k) :=
        RuzzoATM.DetRunsTo.single hrsp (by rw [H.stepNext_dec p2, htmp, Nat.add_sub_cancel])
      have hrsp3 : Cfg.InSpace S (off + 3, updateReg r tmp k) :=
        inSpace_update hrsp (by have hlt : r tmp < 2 ^ S := hrsp tmp; rw [htmp] at hlt; omega)
      have hd_lt : 2 * r dst + (1 - r src % 2) < 2 ^ S := by
        have := nat_two_mul_le_pow_succ_mul k (r dst + 1)
        omega
      let r6 := updateReg (updateReg r tmp k) dst (2 * r dst + (1 - r src % 2))
      have s34 : H.DetRunsTo n S 2 (off + 3, updateReg r tmp k) (off + 6, r6) := by
        by_cases hodd : r src % 2 = 1
        · have s3 : H.DetRunsTo n S 1 (off + 3, updateReg r tmp k) (off + 5, updateReg r tmp k) :=
            RuzzoATM.DetRunsTo.single hrsp3 (by rw [H.stepNext_branchOdd p3, updateReg_ne _ hst, hodd]; simp)
          have s5 : H.DetRunsTo n S 1 (off + 5, updateReg r tmp k) (off + 6, r6) :=
            RuzzoATM.DetRunsTo.single hrsp3 (by rw [H.stepNext_shlBit p5, updateReg_ne _ hdt]; simp [r6, hodd])
          exact s3.trans s5
        · have hev : r src % 2 = 0 := by omega
          have s3 : H.DetRunsTo n S 1 (off + 3, updateReg r tmp k) (off + 4, updateReg r tmp k) :=
            RuzzoATM.DetRunsTo.single hrsp3 (by rw [H.stepNext_branchOdd p3, updateReg_ne _ hst, hev]; simp)
          have s4 : H.DetRunsTo n S 1 (off + 4, updateReg r tmp k) (off + 6, r6) :=
            RuzzoATM.DetRunsTo.single hrsp3 (by rw [H.stepNext_shlBit p4, updateReg_ne _ hdt]; simp [r6, hev])
          exact s3.trans s4
      have hrsp6 : Cfg.InSpace S (off + 6, r6) := inSpace_update hrsp3 hd_lt
      let r1' := updateReg r6 src (r src / 2)
      have s6 : H.DetRunsTo n S 1 (off + 6, r6) (off + 1, r1') :=
        RuzzoATM.DetRunsTo.single hrsp6 (by
          rw [H.stepNext_shr p6]; dsimp [r1', r6]; rw [updateReg_ne _ hsd, updateReg_ne _ hst])
      have hrsp1' : Cfg.InSpace S (off + 1, r1') :=
        inSpace_update hrsp6 (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (hrsp src))
      have hfit' : 2 ^ k * (r1' dst + 1) ≤ 2 ^ S := by
        have hrd : r1' dst = 2 * r dst + (1 - r src % 2) := by
          dsimp [r1', r6]; rw [updateReg_ne _ hsd.symm, updateReg_same]
        rw [hrd]
        have hmul : 2 ^ k * (2 * r dst + (1 - r src % 2) + 1) ≤ 2 ^ k * (2 * (r dst + 1)) :=
          Nat.mul_le_mul_left _ (by omega)
        have hpow : 2 ^ (k + 1) * (r dst + 1) = 2 ^ k * (2 * (r dst + 1)) := by
          rw [Nat.mul_comm (2 ^ (k + 1)), ← nat_two_mul_pow_eq, Nat.mul_comm (2 * (r dst + 1))]
        omega
      have hrec := ih r1' (by dsimp [r1', r6]; rw [updateReg_ne _ hst.symm, updateReg_ne _ hdt.symm, updateReg_same])
        hrsp1' hfit'
      have htr := (((s1.trans s2).trans s34).trans s6).trans hrec
      rw [show 1 + 1 + 2 + 1 + (5 * k + 1) = 5 * (k + 1) + 1 by omega] at htr
      have hr1_src : r1' src = r src / 2 := by dsimp [r1']; rw [updateReg_same]
      have hr1_dst : r1' dst = 2 * r dst + (1 - r src % 2) := by
        dsimp [r1', r6]; rw [updateReg_ne _ hsd.symm, updateReg_same]
      have hdiv_pow : r src / 2 / 2 ^ k = r src / 2 ^ (k + 1) := by
        rw [Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm]
      have hfin : updateReg (updateReg (updateReg r1' tmp 0) src (r1' src / 2 ^ k))
            dst (peelNotVal k (r1' src) (r1' dst)) =
          updateReg (updateReg (updateReg r tmp 0) src (r src / 2 ^ (k + 1)))
            dst (peelNotVal (k + 1) (r src) (r dst)) := by
        rw [hr1_src, hr1_dst, hdiv_pow]; dsimp [r1', r6, peelNotVal]; funext i
        by_cases hi_d : i = dst
        · subst hi_d; simp [updateReg]
        · by_cases hi_s : i = src
          · subst hi_s; simp [updateReg, hi_d]
          · by_cases hi_t : i = tmp <;> simp [updateReg, hi_d, hi_s, hi_t]
      rwa [hfin] at htr
  have s0 : H.DetRunsTo n S 1 (off, regs) (off + 1, updateReg regs tmp (regs cnt)) :=
    RuzzoATM.DetRunsTo.single hsp (by simpa [Nat.add_zero] using H.stepNext_copy (n := n) (regs := regs) p0)
  have hrec := hloop (regs cnt) (updateReg regs tmp (regs cnt)) (by rw [updateReg_same])
    (inSpace_update hsp (hsp cnt)) (by rw [updateReg_ne _ hdt]; exact hfit)
  have htr := s0.trans hrec
  rw [show 1 + (5 * regs cnt + 1) = 5 * regs cnt + 2 by omega] at htr
  have hfin : updateReg (updateReg (updateReg (updateReg regs tmp (regs cnt)) tmp 0)
        src (updateReg regs tmp (regs cnt) src / 2 ^ regs cnt))
        dst (peelNotVal (regs cnt) (updateReg regs tmp (regs cnt) src) (updateReg regs tmp (regs cnt) dst)) =
      updateReg (updateReg (updateReg regs tmp 0) src (regs src / 2 ^ regs cnt))
        dst (peelNotVal (regs cnt) (regs src) (regs dst)) := by
    rw [updateReg_overwrite, updateReg_ne _ hst, updateReg_ne _ hdt]
  rwa [hfin] at htr

/-- Deterministic 6-instruction power-of-two range check (`src < 2 ^ bnd`). -/
def checkLtPow2Block {R : Nat} (src bnd tmp cnt : Fin R) (off qLt qGe : Nat) : List (Instr R) := [
  .copy tmp src (off + 1),
  .copy cnt bnd (off + 2),
  .branchZero cnt (off + 5) (off + 3),
  .dec cnt (off + 4),
  .shr tmp (off + 2),
  .branchZero tmp qLt qGe
]

/-- Exact specification of `checkLtPow2Block`: branches to `qLt` iff `regs src < 2 ^ regs bnd`
in `3 * regs bnd + 4` steps, leaving `cnt = 0` and `tmp = regs src / 2 ^ regs bnd`. -/
theorem checkLtPow2Block_spec {H : RuzzoATM} {off qLt qGe n S : Nat}
    {src bnd tmp cnt : Fin H.numRegs} (hbt : bnd ≠ tmp) (htc : tmp ≠ cnt)
    (hb : HasBlock H off (checkLtPow2Block src bnd tmp cnt off qLt qGe))
    (regs : Fin H.numRegs → Nat) (hsp : Cfg.InSpace S (off, regs)) :
    H.DetRunsTo n S (3 * regs bnd + 4) (off, regs)
      (if regs src < 2 ^ regs bnd then qLt else qGe,
       updateReg (updateReg regs tmp (regs src / 2 ^ regs bnd)) cnt 0) := by
  have p0 : H.prog[off + 0]? = some (.copy tmp src (off + 1)) := hb 0 (by simp [checkLtPow2Block])
  have p1 : H.prog[off + 1]? = some (.copy cnt bnd (off + 2)) := hb 1 (by simp [checkLtPow2Block])
  have p2 : H.prog[off + 2]? = some (.branchZero cnt (off + 5) (off + 3)) := hb 2 (by simp [checkLtPow2Block])
  have p3 : H.prog[off + 3]? = some (.dec cnt (off + 4)) := hb 3 (by simp [checkLtPow2Block])
  have p4 : H.prog[off + 4]? = some (.shr tmp (off + 2)) := hb 4 (by simp [checkLtPow2Block])
  have p5 : H.prog[off + 5]? = some (.branchZero tmp qLt qGe) := hb 5 (by simp [checkLtPow2Block])
  have hloop : ∀ (k : Nat) (r : Fin H.numRegs → Nat), r cnt = k → Cfg.InSpace S (off + 2, r) →
      H.DetRunsTo n S (3 * k + 1) (off + 2, r)
        (off + 5, updateReg (updateReg r tmp (r tmp / 2 ^ k)) cnt 0) := by
    intro k
    induction k with
    | zero =>
      intro r hcnt hrsp
      have s2 : H.DetRunsTo n S 1 (off + 2, r) (off + 5, r) :=
        RuzzoATM.DetRunsTo.single hrsp (by rw [H.stepNext_branchZero p2, hcnt]; simp)
      have hfin : updateReg (updateReg r tmp (r tmp / 2 ^ 0)) cnt 0 = r := by
        simp only [Nat.pow_zero, Nat.div_one, updateReg_self]; rw [← hcnt, updateReg_self]
      rwa [hfin]
    | succ k ih =>
      intro r hcnt hrsp
      have s2 : H.DetRunsTo n S 1 (off + 2, r) (off + 3, r) :=
        RuzzoATM.DetRunsTo.single hrsp (by rw [H.stepNext_branchZero p2, hcnt]; simp)
      have s3 : H.DetRunsTo n S 1 (off + 3, r) (off + 4, updateReg r cnt k) :=
        RuzzoATM.DetRunsTo.single hrsp (by rw [H.stepNext_dec p3, hcnt, Nat.add_sub_cancel])
      have hsp4 : Cfg.InSpace S (off + 4, updateReg r cnt k) :=
        inSpace_update hrsp (by have hlt : r cnt < 2 ^ S := hrsp cnt; rw [hcnt] at hlt; omega)
      let r2 := updateReg (updateReg r cnt k) tmp (r tmp / 2)
      have s4 : H.DetRunsTo n S 1 (off + 4, updateReg r cnt k) (off + 2, r2) :=
        RuzzoATM.DetRunsTo.single hsp4 (by rw [H.stepNext_shr p4, updateReg_ne _ htc])
      have hsp2 : Cfg.InSpace S (off + 2, r2) :=
        inSpace_update hsp4 (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (hrsp tmp))
      have hrec := ih r2 (by dsimp [r2]; rw [updateReg_ne _ htc.symm, updateReg_same]) hsp2
      have htr := ((s2.trans s3).trans s4).trans hrec
      rw [show 1 + 1 + 1 + (3 * k + 1) = 3 * (k + 1) + 1 by omega] at htr
      have hdiv : r2 tmp / 2 ^ k = r tmp / 2 ^ (k + 1) := by
        have : r2 tmp = r tmp / 2 := by dsimp [r2]; rw [updateReg_same]
        rw [this, Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm]
      have hfin : updateReg (updateReg r2 tmp (r2 tmp / 2 ^ k)) cnt 0 =
          updateReg (updateReg r tmp (r tmp / 2 ^ (k + 1))) cnt 0 := by
        rw [hdiv]; dsimp [r2]
        rw [updateReg_overwrite, updateReg_comm r htc.symm, updateReg_overwrite]
      rwa [hfin] at htr
  let r1 := updateReg regs tmp (regs src)
  let r2 := updateReg r1 cnt (regs bnd)
  have s0 : H.DetRunsTo n S 1 (off, regs) (off + 1, r1) :=
    RuzzoATM.DetRunsTo.single hsp (by simpa [Nat.add_zero] using H.stepNext_copy (n := n) (regs := regs) p0)
  have hsp1 : Cfg.InSpace S (off + 1, r1) := inSpace_update hsp (hsp src)
  have s1 : H.DetRunsTo n S 1 (off + 1, r1) (off + 2, r2) :=
    RuzzoATM.DetRunsTo.single hsp1 (by rw [H.stepNext_copy p1]; dsimp [r2, r1]; rw [updateReg_ne _ hbt])
  have hsp2 : Cfg.InSpace S (off + 2, r2) := inSpace_update hsp1 (hsp bnd)
  have hrec := hloop (regs bnd) r2 (by dsimp [r2]; rw [updateReg_same]) hsp2
  have hfin : updateReg (updateReg r2 tmp (r2 tmp / 2 ^ regs bnd)) cnt 0 =
      updateReg (updateReg regs tmp (regs src / 2 ^ regs bnd)) cnt 0 := by
    have ht : r2 tmp = regs src := by dsimp [r2, r1]; rw [updateReg_ne _ htc, updateReg_same]
    rw [ht]; dsimp [r2, r1]
    rw [updateReg_comm _ htc, updateReg_overwrite, updateReg_comm _ htc.symm, updateReg_overwrite,
      updateReg_comm _ htc]
  rw [hfin] at hrec
  let r5 := updateReg (updateReg regs tmp (regs src / 2 ^ regs bnd)) cnt 0
  have hsp5 : Cfg.InSpace S (off + 5, r5) :=
    inSpace_update (inSpace_update hsp (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (hsp src))) (Nat.two_pow_pos S)
  have s5 : H.DetRunsTo n S 1 (off + 5, r5) (if regs src < 2 ^ regs bnd then qLt else qGe, r5) :=
    RuzzoATM.DetRunsTo.single hsp5 (by
      rw [H.stepNext_branchZero p5]
      have hrt : r5 tmp = regs src / 2 ^ regs bnd := by dsimp [r5]; rw [updateReg_ne _ htc, updateReg_same]
      rw [hrt]
      by_cases hlt : regs src < 2 ^ regs bnd
      · simp [Nat.div_eq_of_lt hlt, hlt]
      · have hge : 1 ≤ regs src / 2 ^ regs bnd := Nat.div_pos (Nat.le_of_not_lt hlt) (Nat.two_pow_pos _)
        have hne : regs src / 2 ^ regs bnd ≠ 0 := by omega
        simp [hne, hlt])
  have htr := ((s0.trans s1).trans hrec).trans s5
  rwa [show 1 + 1 + (3 * regs bnd + 1) + 1 = 3 * regs bnd + 4 by omega] at htr

/-- Chain of `c` unary `addLoopBlock`s adding `c * regs src` into `dst`. -/
def addMultChain {R : Nat} (dst src tmp : Fin R) : Nat → Nat → List (Instr R)
  | 0, _ => []
  | c + 1, off => addLoopBlock dst src tmp off (off + 4) ++ addMultChain dst src tmp c (off + 4)

/-- Length of `addMultChain` is `4 * c`. -/
@[simp] theorem addMultChain_length {R : Nat} (dst src tmp : Fin R) (c off : Nat) :
    (addMultChain dst src tmp c off).length = 4 * c := by
  induction c generalizing off with
  | zero => simp [addMultChain]
  | succ c ih => simp [addMultChain, addLoopBlock, ih]; omega

private theorem addMultChain_det_noInput {R : Nat} (dst src tmp : Fin R) (c off : Nat) :
    ∀ ins ∈ addMultChain dst src tmp c off,
      ((∀ q₀ q₁, ins ≠ .branchExist q₀ q₁) ∧ (∀ q₀ q₁, ins ≠ .branchUniv q₀ q₁)) ∧
      (∀ idx exp oob, ins ≠ .checkInputBit idx exp oob) := by
  induction c generalizing off with
  | zero => intro ins h; cases h
  | succ c ih =>
    intro ins h
    rcases List.mem_append.mp h with h1 | h2
    · simp only [addLoopBlock, List.mem_cons, List.not_mem_nil, or_false] at h1
      rcases h1 with rfl | rfl | rfl | rfl <;>
        dni
    · exact ih (off + 4) ins h2

/-- Specification of `addMultChain`: adds `c * regs src` into `dst` in `c * (3 * regs src + 2)` steps. -/
theorem addMultChain_spec {H : RuzzoATM} {dst src tmp : Fin H.numRegs} (hdt : dst ≠ tmp)
    (hds : dst ≠ src) (hst : src ≠ tmp) :
    ∀ (c off n S : Nat) (regs : Fin H.numRegs → Nat),
      HasBlock H off (addMultChain dst src tmp c off) →
      Cfg.InSpace S (off, regs) → regs dst + c * regs src < 2 ^ S →
      ∃ u : Nat, u < 2 ^ S ∧
        H.DetRunsTo n S (c * (3 * regs src + 2)) (off, regs)
          (off + 4 * c, updateReg (updateReg regs tmp u) dst (regs dst + c * regs src)) := by
  intro c
  induction c with
  | zero =>
    intro off n S regs _ hsp _
    refine ⟨regs tmp, hsp tmp, ?_⟩
    have hfin : updateReg (updateReg regs tmp (regs tmp)) dst (regs dst + 0 * regs src) = regs := by
      simp [updateReg_self]
    rw [hfin, Nat.mul_zero, Nat.add_zero, Nat.zero_mul]; rfl
  | succ c ih =>
    intro off n S regs hb hsp hfit
    have hb1 : HasBlock H off (addLoopBlock dst src tmp off (off + 4)) := fun i hi => by
      have hi' : i < (addMultChain dst src tmp (c + 1) off).length := by
        simp [addMultChain, addLoopBlock] at hi ⊢; omega
      have h := hb i hi'
      rw [h]; congr 1
      change (addLoopBlock dst src tmp off (off + 4) ++ addMultChain dst src tmp c (off + 4))[i]'hi' = _
      exact List.getElem_append_left hi
    have hb2 : HasBlock H (off + 4) (addMultChain dst src tmp c (off + 4)) := fun i hi => by
      have hi' : 4 + i < (addMultChain dst src tmp (c + 1) off).length := by
        simp [addMultChain, addLoopBlock] at hi ⊢; omega
      have h := hb (4 + i) hi'
      rw [Nat.add_assoc, h]; congr 1
      have hlen : (addLoopBlock dst src tmp off (off + 4)).length = 4 := rfl
      have hi'' : 4 + i < (addLoopBlock dst src tmp off (off + 4) ++ addMultChain dst src tmp c (off + 4)).length := by
        simpa [addMultChain] using hi'
      change (addLoopBlock dst src tmp off (off + 4) ++ addMultChain dst src tmp c (off + 4))[4 + i]'hi'' = _
      rw [List.getElem_append_right (by omega)]; simp [hlen]
    have hfit1 : regs dst + regs src < 2 ^ S := by
      have : regs src ≤ (c + 1) * regs src := Nat.le_mul_of_pos_left _ (by omega)
      omega
    have s1 := addLoopBlock_spec (n := n) hdt hb1 regs hsp hfit1
    let r1 := updateReg (updateReg regs tmp 0) dst (regs dst + regs src)
    have hsp1 : Cfg.InSpace S (off + 4, r1) := inSpace_update (inSpace_update hsp (Nat.two_pow_pos S)) hfit1
    have hr1s : r1 src = regs src := by dsimp [r1]; rw [updateReg_ne _ hds.symm, updateReg_ne _ hst]
    have hr1d : r1 dst = regs dst + regs src := by dsimp [r1]; rw [updateReg_same]
    have hfit2 : r1 dst + c * r1 src < 2 ^ S := by rw [hr1d, hr1s]; rw [Nat.succ_mul] at hfit; omega
    obtain ⟨u, hu, s2⟩ := ih (off + 4) n S r1 hb2 hsp1 hfit2
    rw [hr1s, hr1d] at s2
    refine ⟨u, hu, ?_⟩
    have htr := s1.trans s2
    rw [show 3 * regs src + 2 + c * (3 * regs src + 2) = (c + 1) * (3 * regs src + 2) by
        rw [Nat.add_mul, Nat.one_mul, Nat.add_comm],
      show off + 4 + 4 * c = off + 4 * (c + 1) by omega] at htr
    have hfin : updateReg (updateReg r1 tmp u) dst (regs dst + regs src + c * regs src) =
        updateReg (updateReg regs tmp u) dst (regs dst + (c + 1) * regs src) := by
      have hs : regs src + c * regs src = (c + 1) * regs src := by rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
      rw [Nat.add_assoc, hs]
      dsimp [r1]; rw [updateReg_comm _ hdt.symm, updateReg_overwrite, updateReg_comm _ hdt, updateReg_overwrite]
    rwa [hfin] at htr

private theorem linear_lt_two_pow (c d x : Nat) : c * x + d < 2 ^ (x + c + d + 2) := by
  have hd : d + 1 ≤ 2 ^ (d + 1) := le_of_lt Nat.lt_two_pow_self
  have h1 : c * x ≤ 2 ^ c * 2 ^ x :=
    Nat.mul_le_mul (le_of_lt Nat.lt_two_pow_self) (le_of_lt Nat.lt_two_pow_self)
  have h2 : 2 ^ (x + c + d + 2) = 2 ^ x * 2 ^ c * 2 ^ (d + 1) * 2 := by
    have he : x + c + d + 2 = x + c + (d + 1) + 1 := by omega
    rw [he, Nat.pow_succ, Nat.pow_add, Nat.pow_add]
  have h3 : 1 ≤ 2 ^ x := Nat.one_le_two_pow
  have h4 : 1 ≤ 2 ^ c := Nat.one_le_two_pow
  have h5 : 1 ≤ 2 ^ (d + 1) := Nat.one_le_two_pow
  have h6 : 2 ^ c * 2 ^ x ≤ 2 ^ x * 2 ^ c * 2 ^ (d + 1) := by
    rw [Nat.mul_comm (2 ^ c) (2 ^ x)]; exact Nat.le_mul_of_pos_right _ h5
  have h7 : d < 2 ^ x * 2 ^ c * 2 ^ (d + 1) :=
    Nat.lt_of_lt_of_le (by omega : d < 2 ^ (d + 1)) (Nat.le_mul_of_pos_left _ (Nat.mul_pos h3 h4))
  omega

private def linLogProg (c d : Nat) : List (Instr 4) :=
  [.loadLen ⟨1, by omega⟩ 1] ++
  bitWidthBlock ⟨1, by omega⟩ ⟨2, by omega⟩ ⟨3, by omega⟩ 1 6 ++
  [.setConst ⟨0, by omega⟩ d 7] ++
  addMultChain ⟨0, by omega⟩ ⟨2, by omega⟩ ⟨3, by omega⟩ c 7

private theorem linLogProg_det_noInput (c d : Nat) :
    ∀ ins ∈ linLogProg c d,
      ((∀ q₀ q₁, ins ≠ .branchExist q₀ q₁) ∧ (∀ q₀ q₁, ins ≠ .branchUniv q₀ q₁)) ∧
      (∀ idx exp oob, ins ≠ .checkInputBit idx exp oob) := by
  intro ins h
  simp only [linLogProg, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with ((rfl | h1) | rfl) | h2
  · dni
  · exact bitWidthBlock_det_noInput _ _ _ _ _ ins h1
  · dni
  · exact addMultChain_det_noInput _ _ _ c 7 ins h2

/-- Deterministic `O(bitWidth n)` subroutine computing `c * bitWidth n + d`. -/
def linLogSubroutine (c d : Nat) : BoundSubroutine bitWidth bitWidth (fun n => c * bitWidth n + d) where
  numRegs := 4
  numRegs_pos := by omega
  prog := linLogProg c d
  prog_pos := by simp [linLogProg, bitWidthBlock]
  isDet := fun ins h => (linLogProg_det_noInput c d ins h).1
  noInputReads := fun ins h => (linLogProg_det_noInput c d ins h).2
  cT := 3 * c + 4
  dT := 2 * c + 5
  cS := 1
  dS := c + d + 2
  runs := fun n S' regs hS hsp => by
    let r0 : Fin 4 := ⟨0, by omega⟩; let r1 : Fin 4 := ⟨1, by omega⟩
    let r2 : Fin 4 := ⟨2, by omega⟩; let r3 : Fin 4 := ⟨3, by omega⟩
    let pre : List (Instr 4) := [.loadLen r1 1] ++ bitWidthBlock r1 r2 r3 1 6 ++ [.setConst r0 d 7]
    let H : RuzzoATM := ⟨4, linLogProg c d⟩
    have hprog_eq : linLogProg c d = pre ++ addMultChain r0 r2 r3 c 7 := rfl
    have hpre : pre.length = 7 := by simp [pre, bitWidthBlock]
    have hlen : (linLogProg c d).length = 7 + 4 * c := by rw [hprog_eq]; simp [hpre]
    have hS_n : bitWidth n ≤ S' := by omega
    have hn_lt : n < 2 ^ S' := Nat.lt_of_lt_of_le (lt_two_pow_bitWidth n) (Nat.pow_le_pow_right (by omega) hS_n)
    have hval_lt : c * bitWidth n + d < 2 ^ S' :=
      Nat.lt_of_lt_of_le (linear_lt_two_pow c d (bitWidth n)) (Nat.pow_le_pow_right (by omega) (by omega))
    have hbw_lt : bitWidth n < 2 ^ S' :=
      Nat.lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right (by omega) hS_n)
    have p0 : H.prog[0]? = some (.loadLen r1 1) := rfl
    have hbBW : HasBlock H 1 (bitWidthBlock r1 r2 r3 1 6) := by
      simpa [linLogProg, pre, r1, r2, r3] using ((hasBlock_self H).append_left.append_left.append_right)
    have p6 : H.prog[6]? = some (.setConst r0 d 7) := rfl
    have hbMC : HasBlock H 7 (addMultChain r0 r2 r3 c 7) := fun i hi => by
      change (linLogProg c d)[7 + i]? = some _
      rw [List.getElem?_eq_getElem (by rw [hlen]; simp at hi; omega)]
      congr 1; simp only [hprog_eq]; rw [List.getElem_append_right (by omega)]; simp [hpre]
    let reg1 := updateReg regs r1 n
    have s0 : H.DetRunsTo n S' 1 (0, regs) (1, reg1) := RuzzoATM.DetRunsTo.single hsp (H.stepNext_loadLen p0)
    have hsp1 : Cfg.InSpace S' (1, reg1) := inSpace_update hsp hn_lt
    obtain ⟨tBW, htBW, sBW⟩ := bitWidthBlock_spec (H := H) (n := n) (S := S')
      (Fin.ne_of_val_ne (by simp [r2, r3])) (Fin.ne_of_val_ne (by simp [r1, r3]))
      (Fin.ne_of_val_ne (by simp [r1, r2])) hbBW reg1 hsp1
      (by dsimp [reg1]; rw [updateReg_same]; exact hbw_lt)
    rw [show reg1 r1 = n by dsimp [reg1]; rw [updateReg_same]] at htBW sBW
    let reg6 := updateReg (updateReg reg1 r3 0) r2 (bitWidth n)
    have hsp6 : Cfg.InSpace S' (6, reg6) := inSpace_update (inSpace_update hsp1 (Nat.two_pow_pos S')) hbw_lt
    let reg7 := updateReg reg6 r0 d
    have s6 : H.DetRunsTo n S' 1 (6, reg6) (7, reg7) := RuzzoATM.DetRunsTo.single hsp6 (H.stepNext_setConst p6)
    have hsp7 : Cfg.InSpace S' (7, reg7) := inSpace_update hsp6 (by omega)
    have hr7_0 : reg7 r0 = d := by dsimp [reg7]; rw [updateReg_same]
    have hr7_2 : reg7 r2 = bitWidth n := by
      dsimp [reg7, reg6]
      rw [updateReg_ne _ (Fin.ne_of_val_ne (by simp [r2, r0])), updateReg_same]
    obtain ⟨u, hu, sMC⟩ := addMultChain_spec (H := H)
      (Fin.ne_of_val_ne (by simp [r0, r3])) (Fin.ne_of_val_ne (by simp [r0, r2]))
      (Fin.ne_of_val_ne (by simp [r2, r3])) c 7 n S' reg7 hbMC hsp7 (by rw [hr7_0, hr7_2]; omega)
    rw [hr7_0, hr7_2] at sMC
    let regEnd := updateReg (updateReg reg7 r3 u) r0 (d + c * bitWidth n)
    have hspEnd : Cfg.InSpace S' ((linLogProg c d).length, regEnd) := inSpace_update (inSpace_update hsp7 hu) (by omega)
    refine ⟨1 + tBW + 1 + c * (3 * bitWidth n + 2), regEnd, ?_, ?_, hspEnd, ?_⟩
    · have : c * (3 * bitWidth n + 2) = 3 * c * bitWidth n + 2 * c := by
        rw [Nat.mul_add, Nat.mul_left_comm, ← Nat.mul_assoc, Nat.mul_comm c 2]
      have : (3 * c + 4) * bitWidth n = 3 * c * bitWidth n + 4 * bitWidth n := Nat.add_mul (3 * c) 4 (bitWidth n)
      omega
    · change regEnd r0 = c * bitWidth n + d; dsimp [regEnd]; rw [updateReg_same]; omega
    · have htr := ((s0.trans sBW).trans s6).trans sMC
      rw [← hlen] at htr; exact htr

private def linLogLogProg (k d : Nat) : List (Instr 4) :=
  [.loadLen ⟨1, by omega⟩ 1] ++
  bitWidthBlock ⟨1, by omega⟩ ⟨2, by omega⟩ ⟨3, by omega⟩ 1 6 ++
  bitWidthBlock ⟨2, by omega⟩ ⟨1, by omega⟩ ⟨3, by omega⟩ 6 11 ++
  [.setConst ⟨0, by omega⟩ d 12] ++
  addMultChain ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨3, by omega⟩ k 12

private theorem linLogLogProg_det_noInput (k d : Nat) :
    ∀ ins ∈ linLogLogProg k d,
      ((∀ q₀ q₁, ins ≠ .branchExist q₀ q₁) ∧ (∀ q₀ q₁, ins ≠ .branchUniv q₀ q₁)) ∧
      (∀ idx exp oob, ins ≠ .checkInputBit idx exp oob) := by
  intro ins h
  simp only [linLogLogProg, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with (((rfl | hb1) | hb2) | rfl) | h2
  · dni
  · exact bitWidthBlock_det_noInput _ _ _ _ _ ins hb1
  · exact bitWidthBlock_det_noInput _ _ _ _ _ ins hb2
  · dni
  · exact addMultChain_det_noInput _ _ _ k 12 ins h2

/-- Deterministic `O(bitWidth n)` subroutine computing `k * bitWidth (bitWidth n) + d`. -/
def linLogLogSubroutine (k d : Nat) :
    BoundSubroutine bitWidth bitWidth (fun n => k * bitWidth (bitWidth n) + d) where
  numRegs := 4
  numRegs_pos := by omega
  prog := linLogLogProg k d
  prog_pos := by simp [linLogLogProg, bitWidthBlock]
  isDet := fun ins h => (linLogLogProg_det_noInput k d ins h).1
  noInputReads := fun ins h => (linLogLogProg_det_noInput k d ins h).2
  cT := 3 * k + 8
  dT := 2 * k + 8
  cS := 1
  dS := k + d + 2
  runs := fun n S' regs hS hsp => by
    let r0 : Fin 4 := ⟨0, by omega⟩; let r1 : Fin 4 := ⟨1, by omega⟩
    let r2 : Fin 4 := ⟨2, by omega⟩; let r3 : Fin 4 := ⟨3, by omega⟩
    let pre : List (Instr 4) := [.loadLen r1 1] ++ bitWidthBlock r1 r2 r3 1 6 ++
      bitWidthBlock r2 r1 r3 6 11 ++ [.setConst r0 d 12]
    let H : RuzzoATM := ⟨4, linLogLogProg k d⟩
    have hprog_eq : linLogLogProg k d = pre ++ addMultChain r0 r1 r3 k 12 := rfl
    have hpre : pre.length = 12 := by simp [pre, bitWidthBlock]
    have hlen : (linLogLogProg k d).length = 12 + 4 * k := by rw [hprog_eq]; simp [hpre]
    have hS_n : bitWidth n ≤ S' := by omega
    have hbw2_le : bitWidth (bitWidth n) ≤ bitWidth n := by
      have := bitWidth_le_max_one (bitWidth n); have := bitWidth_pos n; omega
    have hn_lt : n < 2 ^ S' := Nat.lt_of_lt_of_le (lt_two_pow_bitWidth n) (Nat.pow_le_pow_right (by omega) hS_n)
    have hbw_lt : bitWidth n < 2 ^ S' := Nat.lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right (by omega) hS_n)
    have hbw2_lt : bitWidth (bitWidth n) < 2 ^ S' := by omega
    have hval_lt : k * bitWidth (bitWidth n) + d < 2 ^ S' := by
      have h1 : k * bitWidth (bitWidth n) + d ≤ k * bitWidth n + d := by
        have := Nat.mul_le_mul_left k hbw2_le; omega
      exact Nat.lt_of_le_of_lt h1
        (Nat.lt_of_lt_of_le (linear_lt_two_pow k d (bitWidth n)) (Nat.pow_le_pow_right (by omega) (by omega)))
    have p0 : H.prog[0]? = some (.loadLen r1 1) := rfl
    have hbBW1 : HasBlock H 1 (bitWidthBlock r1 r2 r3 1 6) := by
      simpa [linLogLogProg, pre, r1, r2, r3] using ((hasBlock_self H).append_left.append_left.append_left.append_right)
    have hbBW2 : HasBlock H 6 (bitWidthBlock r2 r1 r3 6 11) := by
      simpa [linLogLogProg, pre, bitWidthBlock, r1, r2, r3] using
        ((hasBlock_self H).append_left.append_left.append_right)
    have p11 : H.prog[11]? = some (.setConst r0 d 12) := rfl
    have hbMC : HasBlock H 12 (addMultChain r0 r1 r3 k 12) := fun i hi => by
      change (linLogLogProg k d)[12 + i]? = some _
      rw [List.getElem?_eq_getElem (by rw [hlen]; simp at hi; omega)]
      congr 1; simp only [hprog_eq]; rw [List.getElem_append_right (by omega)]; simp [hpre]
    let reg1 := updateReg regs r1 n
    have s0 : H.DetRunsTo n S' 1 (0, regs) (1, reg1) := RuzzoATM.DetRunsTo.single hsp (H.stepNext_loadLen p0)
    have hsp1 : Cfg.InSpace S' (1, reg1) := inSpace_update hsp hn_lt
    obtain ⟨tBW1, htBW1, sBW1⟩ := bitWidthBlock_spec (H := H) (n := n) (S := S')
      (Fin.ne_of_val_ne (by simp [r2, r3])) (Fin.ne_of_val_ne (by simp [r1, r3]))
      (Fin.ne_of_val_ne (by simp [r1, r2])) hbBW1 reg1 hsp1
      (by dsimp [reg1]; rw [updateReg_same]; exact hbw_lt)
    rw [show reg1 r1 = n by dsimp [reg1]; rw [updateReg_same]] at htBW1 sBW1
    let reg6 := updateReg (updateReg reg1 r3 0) r2 (bitWidth n)
    have hsp6 : Cfg.InSpace S' (6, reg6) := inSpace_update (inSpace_update hsp1 (Nat.two_pow_pos S')) hbw_lt
    have hr6_2 : reg6 r2 = bitWidth n := by dsimp [reg6]; rw [updateReg_same]
    obtain ⟨tBW2, htBW2, sBW2⟩ := bitWidthBlock_spec (H := H) (n := n) (S := S')
      (Fin.ne_of_val_ne (by simp [r1, r3])) (Fin.ne_of_val_ne (by simp [r2, r3]))
      (Fin.ne_of_val_ne (by simp [r2, r1])) hbBW2 reg6 hsp6 (by rw [hr6_2]; exact hbw2_lt)
    rw [hr6_2] at htBW2 sBW2
    let reg11 := updateReg (updateReg reg6 r3 0) r1 (bitWidth (bitWidth n))
    have hsp11 : Cfg.InSpace S' (11, reg11) := inSpace_update (inSpace_update hsp6 (Nat.two_pow_pos S')) hbw2_lt
    let reg12 := updateReg reg11 r0 d
    have s11 : H.DetRunsTo n S' 1 (11, reg11) (12, reg12) := RuzzoATM.DetRunsTo.single hsp11 (H.stepNext_setConst p11)
    have hsp12 : Cfg.InSpace S' (12, reg12) := inSpace_update hsp11 (by omega)
    have hr12_0 : reg12 r0 = d := by dsimp [reg12]; rw [updateReg_same]
    have hr12_1 : reg12 r1 = bitWidth (bitWidth n) := by
      dsimp [reg12, reg11]; rw [updateReg_ne _ (Fin.ne_of_val_ne (by simp [r1, r0])), updateReg_same]
    obtain ⟨u, hu, sMC⟩ := addMultChain_spec (H := H)
      (Fin.ne_of_val_ne (by simp [r0, r3])) (Fin.ne_of_val_ne (by simp [r0, r1]))
      (Fin.ne_of_val_ne (by simp [r1, r3])) k 12 n S' reg12 hbMC hsp12 (by rw [hr12_0, hr12_1]; omega)
    rw [hr12_0, hr12_1] at sMC
    let regEnd := updateReg (updateReg reg12 r3 u) r0 (d + k * bitWidth (bitWidth n))
    have hspEnd : Cfg.InSpace S' ((linLogLogProg k d).length, regEnd) :=
      inSpace_update (inSpace_update hsp12 hu) (by omega)
    refine ⟨1 + tBW1 + tBW2 + 1 + k * (3 * bitWidth (bitWidth n) + 2), regEnd, ?_, ?_, hspEnd, ?_⟩
    · have h1 : k * (3 * bitWidth (bitWidth n) + 2) ≤ k * (3 * bitWidth n + 2) :=
        Nat.mul_le_mul_left k (by omega)
      have h2 : k * (3 * bitWidth n + 2) = 3 * k * bitWidth n + 2 * k := by
        rw [Nat.mul_add, Nat.mul_left_comm, ← Nat.mul_assoc, Nat.mul_comm k 2]
      have h3 : (3 * k + 8) * bitWidth n = 3 * k * bitWidth n + 8 * bitWidth n := Nat.add_mul (3 * k) 8 (bitWidth n)
      omega
    · change regEnd r0 = k * bitWidth (bitWidth n) + d; dsimp [regEnd]; rw [updateReg_same]; omega
    · have htr := (((s0.trans sBW1).trans sBW2).trans s11).trans sMC
      rw [← hlen] at htr; exact htr

/-! ### Theorem 1b Circuit Construction: `atmCircuit` -/

/-- Pack a finite register array `Fin R → Nat` into a single natural number using `W`-bit slots
(register `0` in the least-significant `W` bits). -/
def packRegs (W : Nat) : ∀ {R : Nat}, (Fin R → Nat) → Nat
  | 0, _ => 0
  | _ + 1, regs => regs ⟨0, Nat.zero_lt_succ _⟩ + 2 ^ W * packRegs W (fun i => regs i.succ)

/-- Unpack the `i`-th `W`-bit register slot from a packed register integer. -/
def unpackReg (W : Nat) (v : Nat) (i : Nat) : Nat :=
  (v / 2 ^ (i * W)) % 2 ^ W

/-- `packRegs W regs < 2 ^ (R * W)` whenever every register fits in `W` bits. -/
theorem packRegs_lt (W : Nat) : ∀ {R : Nat} (regs : Fin R → Nat),
    (∀ i, regs i < 2 ^ W) → packRegs W regs < 2 ^ (R * W)
  | 0, _, _ => by simp [packRegs]
  | R + 1, regs, h => by
    simp only [packRegs]
    have h0 := h ⟨0, Nat.zero_lt_succ _⟩
    have hrest := packRegs_lt W (fun i => regs i.succ) (fun i => h i.succ)
    rw [nat_pow_mul_succ]; exact nat_add_mul_lt h0 hrest

/-- `unpackReg` inverts `packRegs` on every slot `i : Fin R`. -/
theorem unpackReg_packRegs (W : Nat) : ∀ {R : Nat} (regs : Fin R → Nat),
    (∀ i, regs i < 2 ^ W) → ∀ i : Fin R, unpackReg W (packRegs W regs) i.1 = regs i
  | 0, _, _, i => Fin.elim0 i
  | R + 1, regs, h, i => by
    refine Fin.cases ?_ ?_ i
    · simp only [unpackReg, packRegs, Fin.val_zero, Nat.zero_mul, Nat.pow_zero, Nat.div_one]
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (h ⟨0, Nat.zero_lt_succ _⟩)]; rfl
    · intro j
      have hdiv : packRegs W regs / 2 ^ W = packRegs W (fun k => regs k.succ) := by
        simp only [packRegs]
        rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos W), Nat.div_eq_of_lt (h ⟨0, Nat.zero_lt_succ _⟩), Nat.zero_add]
      have hpow : 2 ^ ((j.1 + 1) * W) = 2 ^ W * 2 ^ (j.1 * W) := nat_pow_mul_succ j.1 W
      simp only [unpackReg, Fin.val_succ, hpow, ← Nat.div_div_eq_div_mul, hdiv]
      exact unpackReg_packRegs W (fun k => regs k.succ) (fun k => h k.succ) j

/-- `packRegs` inverts `unpackReg` on any integer `v < 2 ^ (R * W)`. -/
theorem packRegs_unpackReg (W : Nat) : ∀ (R v : Nat),
    v < 2 ^ (R * W) → packRegs W (fun i : Fin R => unpackReg W v i.1) = v
  | 0, v, hv => by simp [packRegs] at hv ⊢; omega
  | R + 1, v, hv => by
    have hpow : 2 ^ ((R + 1) * W) = 2 ^ W * 2 ^ (R * W) := nat_pow_mul_succ R W
    have hv_div : v / 2 ^ W < 2 ^ (R * W) := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos W)]; rw [hpow, Nat.mul_comm] at hv; exact hv
    have hfun : (fun i : Fin R => unpackReg W v i.succ.1) = (fun i : Fin R => unpackReg W (v / 2 ^ W) i.1) := by
      funext i; simp only [unpackReg, Fin.val_succ]
      rw [show (i.1 + 1) * W = W + i.1 * W by rw [Nat.add_mul, Nat.one_mul, Nat.add_comm],
        Nat.pow_add, ← Nat.div_div_eq_div_mul]
    simp only [packRegs]
    rw [hfun, packRegs_unpackReg W R (v / 2 ^ W) hv_div]
    simp only [unpackReg, Nat.zero_mul, Nat.pow_zero, Nat.div_one]
    have := Nat.div_add_mod v (2 ^ W); omega

/-- `packRegs` of the all-zero register file is `0`. -/
@[simp] theorem packRegs_zero (W : Nat) : ∀ {R : Nat}, packRegs W (fun _ : Fin R => 0) = 0
  | 0 => rfl
  | _ + 1 => by simp [packRegs, packRegs_zero]

/-- Parameter bundle for Ruzzo's ATM-to-circuit simulation (`atmCircuit`). -/
def atmS0 (M : RuzzoATM) (S : Nat → Nat) (n : Nat) : Nat :=
  S n + bitWidth n + M.constBound + 2

/-- Program-counter bit width for `atmCircuit` (constant in `n`). -/
def atmQBits (M : RuzzoATM) : Nat :=
  bitWidth (M.prog.length + 1)

/-- Block-period exponent `kB(n)` for `atmCircuit`. -/
def atmKB (M : RuzzoATM) (kT S : Nat → Nat) (n : Nat) : Nat :=
  bitWidth (atmS0 M S n + kT n + atmQBits M + 2)

/-- Power-of-two block period `B(n) = 2 ^ kB(n)` for `atmCircuit`. -/
def atmBlockPeriod (M : RuzzoATM) (kT S : Nat → Nat) (n : Nat) : Nat :=
  2 ^ atmKB M kT S n

/-- Register slot width `W(n) = S₀(n) + B(n)` for `atmCircuit`. -/
def atmSlotWidth (M : RuzzoATM) (kT S : Nat → Nat) (n : Nat) : Nat :=
  atmS0 M S n + atmBlockPeriod M kT S n

/-- Configuration bit width `R * W(n) + qBits + 1` (excluding the time field `t`). -/
def atmCfgBits (M : RuzzoATM) (kT S : Nat → Nat) (n : Nat) : Nat :=
  M.numRegs * atmSlotWidth M kT S n + atmQBits M + 1

/-- Total gate-index bit width `kT(n) + cfgBits(n)` for `atmCircuit`. -/
def atmTotalBits (M : RuzzoATM) (kT S : Nat → Nat) (n : Nat) : Nat :=
  kT n + atmCfgBits M kT S n

/-- Exact gate count `Z(n) = 2 ^ totalBits(n)` of `atmCircuit`. -/
def atmCircuitSize (M : RuzzoATM) (kT S : Nat → Nat) (n : Nat) : Nat :=
  2 ^ atmTotalBits M kT S n

/-- Encode a timed machine configuration `(t, isNeg, pc, regs)` into a gate index. -/
def encAtmGate (W qBits : Nat) {R : Nat} (t : Nat) (isNeg : Bool) (pc : Nat) (regs : Fin R → Nat) : Nat :=
  packRegs W regs + 2 ^ (R * W) * (pc + 2 ^ qBits * (isNeg.toNat + 2 * t))

/-- Decode a gate index `g` into `(t, isNeg, pc, regs)`. -/
def decAtmGate (W qBits R g : Nat) : Nat × Bool × Nat × (Fin R → Nat) :=
  let regs : Fin R → Nat := fun i => unpackReg W g i.1
  let q1 := g / 2 ^ (R * W)
  let pc := q1 % 2 ^ qBits
  let q2 := q1 / 2 ^ qBits
  let isNeg := (q2 % 2) == 1
  let t := q2 / 2
  (t, isNeg, pc, regs)

/-- `encAtmGate` is strictly below `2 ^ (kT + (R * W + qBits + 1))` when all fields fit. -/
theorem encAtmGate_lt {W qBits R kT t pc : Nat} {isNeg : Bool} {regs : Fin R → Nat}
    (ht : t < 2 ^ kT) (hpc : pc < 2 ^ qBits) (hregs : ∀ i, regs i < 2 ^ W) :
    encAtmGate W qBits t isNeg pc regs < 2 ^ (kT + (R * W + qBits + 1)) := by
  unfold encAtmGate
  have hr := packRegs_lt W regs hregs
  have hb : isNeg.toNat < 2 := by cases isNeg <;> simp
  have h1 : isNeg.toNat + 2 * t < 2 ^ (kT + 1) := by rw [Nat.pow_succ]; omega
  have h2 : pc + 2 ^ qBits * (isNeg.toNat + 2 * t) < 2 ^ (qBits + (kT + 1)) := by
    rw [Nat.pow_add]; exact nat_add_mul_lt hpc h1
  have h3 : packRegs W regs + 2 ^ (R * W) * (pc + 2 ^ qBits * (isNeg.toNat + 2 * t)) <
      2 ^ (R * W + (qBits + (kT + 1))) := by rw [Nat.pow_add]; exact nat_add_mul_lt hr h2
  have hexp : R * W + (qBits + (kT + 1)) = kT + (R * W + qBits + 1) := by omega
  rwa [hexp] at h3

/-- `encAtmGate` is strictly increasing in the time coordinate `t`. -/
theorem encAtmGate_lt_succ_t {W qBits R t pc₁ pc₂ : Nat} {isNeg₁ isNeg₂ : Bool}
    {regs₁ regs₂ : Fin R → Nat} (hpc₁ : pc₁ < 2 ^ qBits) (hregs₁ : ∀ i, regs₁ i < 2 ^ W) :
    encAtmGate W qBits t isNeg₁ pc₁ regs₁ < encAtmGate W qBits (t + 1) isNeg₂ pc₂ regs₂ := by
  unfold encAtmGate
  have hr := packRegs_lt W regs₁ hregs₁
  have hb : isNeg₁.toNat < 2 := by cases isNeg₁ <;> simp
  have h1 : pc₁ + 2 ^ qBits * (isNeg₁.toNat + 2 * t) < 2 ^ qBits * (2 * (t + 1)) :=
    nat_add_mul_lt hpc₁ (by omega)
  have h2 : pc₁ + 2 ^ qBits * (isNeg₁.toNat + 2 * t) + 1 ≤
      pc₂ + 2 ^ qBits * (isNeg₂.toNat + 2 * (t + 1)) := by
    have : 2 ^ qBits * (2 * (t + 1)) ≤ 2 ^ qBits * (isNeg₂.toNat + 2 * (t + 1)) :=
      Nat.mul_le_mul_left _ (by omega)
    omega
  exact Nat.lt_of_lt_of_le (nat_add_mul_lt hr h1)
    (Nat.le_add_left_of_le (Nat.mul_le_mul_left _ (by
      have : 2 ^ qBits * (2 * (t + 1)) ≤ 2 ^ qBits * (isNeg₂.toNat + 2 * (t + 1)) :=
        Nat.mul_le_mul_left _ (by omega)
      omega)))

/-- `decAtmGate` inverts `encAtmGate` when all fields fit in their bit widths. -/
theorem decAtmGate_encAtmGate {W qBits R t pc : Nat} {isNeg : Bool} {regs : Fin R → Nat}
    (hpc : pc < 2 ^ qBits) (hregs : ∀ i, regs i < 2 ^ W) :
    decAtmGate W qBits R (encAtmGate W qBits t isNeg pc regs) = (t, isNeg, pc, regs) := by
  have hr := packRegs_lt W regs hregs
  have hq1 : encAtmGate W qBits t isNeg pc regs / 2 ^ (R * W) =
      pc + 2 ^ qBits * (isNeg.toNat + 2 * t) := by
    unfold encAtmGate
    rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hr, Nat.zero_add]
  have hpc_eq : (pc + 2 ^ qBits * (isNeg.toNat + 2 * t)) % 2 ^ qBits = pc := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hpc]
  have hq2 : (pc + 2 ^ qBits * (isNeg.toNat + 2 * t)) / 2 ^ qBits = isNeg.toNat + 2 * t := by
    rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hpc, Nat.zero_add]
  have hneg : ((isNeg.toNat + 2 * t) % 2 == 1) = isNeg := by cases isNeg <;> simp
  have ht : (isNeg.toNat + 2 * t) / 2 = t := by
    cases isNeg
    · simp
    · simp; omega
  have hreg_eq : (fun i : Fin R => unpackReg W (encAtmGate W qBits t isNeg pc regs) i.1) = regs := by
    funext i
    have hsplit : R * W = i.1 * W + (R - i.1) * W := by
      have : i.1 ≤ R := Nat.le_of_lt i.2; rw [← Nat.add_mul, Nat.add_sub_cancel' this]
    have hdiv : encAtmGate W qBits t isNeg pc regs / 2 ^ (i.1 * W) =
        packRegs W regs / 2 ^ (i.1 * W) + 2 ^ ((R - i.1) * W) * (pc + 2 ^ qBits * (isNeg.toNat + 2 * t)) := by
      unfold encAtmGate
      rw [hsplit, Nat.pow_add, Nat.mul_assoc, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _)]
    have hge1 : 1 ≤ R - i.1 := by omega
    have hmulW : 2 ^ ((R - i.1) * W) = 2 ^ W * 2 ^ ((R - i.1 - 1) * W) := by
      rw [← Nat.pow_add]; congr 1
      conv_lhs => rw [show R - i.1 = 1 + (R - i.1 - 1) by omega]
      rw [Nat.add_mul, Nat.one_mul]
    unfold unpackReg; rw [hdiv, hmulW, Nat.mul_assoc, Nat.add_mul_mod_self_left]
    exact unpackReg_packRegs W regs hregs i
  unfold decAtmGate; simp only [hq1, hpc_eq, hq2, hneg, ht, hreg_eq]

/-- `encAtmGate` inverts `decAtmGate` on any gate index `g`. -/
theorem encAtmGate_decAtmGate (W qBits R g : Nat) :
    let d := decAtmGate W qBits R g
    encAtmGate W qBits d.1 d.2.1 d.2.2.1 d.2.2.2 = g := by
  dsimp only [decAtmGate, encAtmGate]
  have hmod_lt : g % 2 ^ (R * W) < 2 ^ (R * W) := Nat.mod_lt _ (Nat.two_pow_pos _)
  have hreg_mod : (fun i : Fin R => unpackReg W g i.1) = (fun i : Fin R => unpackReg W (g % 2 ^ (R * W)) i.1) := by
    funext i; unfold unpackReg
    have hsplit : R * W = ((R - i.1 - 1) * W + W) + i.1 * W := by
      have : i.1 < R := i.2
      conv_lhs => rw [show R = (R - i.1 - 1) + 1 + i.1 by omega]
      rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]
    rw [hsplit, Nat.pow_add, Nat.pow_add, Nat.mod_mul_left_div_self, Nat.mod_mul_left_mod]
  rw [hreg_mod, packRegs_unpackReg W R (g % 2 ^ (R * W)) hmod_lt]
  let q1 := g / 2 ^ (R * W); let q2 := q1 / 2 ^ qBits
  have hb : ((q2 % 2 == 1).toNat) = q2 % 2 := by
    have := Nat.mod_lt q2 (by omega : 0 < 2)
    rcases (by omega : q2 % 2 = 0 ∨ q2 % 2 = 1) with h | h <;> simp [h]
  rw [hb]
  have hq2_eq : q2 % 2 + 2 * (q2 / 2) = q2 := by omega
  have hq1_eq : q1 % 2 ^ qBits + 2 ^ qBits * q2 = q1 := by
    dsimp [q2]; have := Nat.div_add_mod q1 (2 ^ qBits); omega
  rw [hq2_eq, hq1_eq]
  dsimp [q1]; have := Nat.div_add_mod g (2 ^ (R * W)); omega

/-- Clamped next-PC function mapping out-of-range targets to `M.prog.length`. -/
def clampPC (M : RuzzoATM) (q : Nat) : Nat :=
  if q < M.prog.length then q else M.prog.length

/-- `clampPC M q < 2 ^ atmQBits M`. -/
theorem clampPC_lt (M : RuzzoATM) (q : Nat) : clampPC M q < 2 ^ atmQBits M := by
  unfold clampPC atmQBits
  have hle : (if q < M.prog.length then q else M.prog.length) ≤ M.prog.length := by split_ifs <;> omega
  exact Nat.lt_of_le_of_lt (by omega : (if q < M.prog.length then q else M.prog.length) ≤ M.prog.length + 1)
    (lt_two_pow_bitWidth (M.prog.length + 1))

/-- Active-gate predicate for `atmCircuit`: normal configurations at layer `t` satisfy the
block-padded space envelope `S₀(n) + (t % B(n))`, while negation leaves store a valid index `< n`. -/
def atmGateActive (M : RuzzoATM) (kT S : Nat → Nat) (n t : Nat) (isNeg : Bool) (pc : Nat)
    (regs : Fin M.numRegs → Nat) : Prop :=
  if isNeg then
    pc = 0 ∧ ∃ hR : 0 < M.numRegs,
      regs ⟨0, hR⟩ < n ∧ ∀ i : Fin M.numRegs, i.1 ≠ 0 → regs i = 0
  else
    pc < M.prog.length ∧ ∀ i : Fin M.numRegs,
      regs i < 2 ^ (atmS0 M S n + t % atmBlockPeriod M kT S n)

instance (M : RuzzoATM) (kT S : Nat → Nat) (n t : Nat) (isNeg : Bool) (pc : Nat)
    (regs : Fin M.numRegs → Nat) : Decidable (atmGateActive M kT S n t isNeg pc regs) := by
  unfold atmGateActive; infer_instance

/-- Gate description at index `g` in Ruzzo's ATM-to-circuit simulation `atmCircuit`. -/
def atmCircuitGate (M : RuzzoATM) (kT S : Nat → Nat) (n g : Nat) : RuzzoGate :=
  let W := atmSlotWidth M kT S n
  let qB := atmQBits M
  let d := decAtmGate W qB M.numRegs g
  let t := d.1; let isNeg := d.2.1; let pc := d.2.2.1; let regs := d.2.2.2
  if atmGateActive M kT S n t isNeg pc regs then
    if isNeg then
      if hR : 0 < M.numRegs then ⟨.input (regs ⟨0, hR⟩), 0, 0⟩ else ⟨.constFalse, 0, 0⟩
    else if t + 1 < 2 ^ kT n then
      match M.prog[pc]? with
      | none => ⟨.constFalse, 0, 0⟩
      | some .accept => ⟨.constTrue, 0, 0⟩
      | some .reject => ⟨.constFalse, 0, 0⟩
      | some (.checkInputBit idx exp oob) =>
        if regs idx < n then
          if exp then ⟨.input (regs idx), 0, 0⟩
          else
            let negRegs : Fin M.numRegs → Nat :=
              fun i => if i.1 = 0 then regs idx else 0
            ⟨.notGate, encAtmGate W qB (t + 1) true 0 negRegs, 0⟩
        else ⟨if oob then .constTrue else .constFalse, 0, 0⟩
      | some (.branchExist q₀ q₁) =>
        ⟨.orGate, encAtmGate W qB (t + 1) false (clampPC M q₀) regs,
                  encAtmGate W qB (t + 1) false (clampPC M q₁) regs⟩
      | some (.branchUniv q₀ q₁) =>
        ⟨.andGate, encAtmGate W qB (t + 1) false (clampPC M q₀) regs,
                   encAtmGate W qB (t + 1) false (clampPC M q₁) regs⟩
      | some (.goto q) =>
        let ch := encAtmGate W qB (t + 1) false (clampPC M q) regs
        ⟨.orGate, ch, ch⟩
      | some (.branchZero r qZ qP) =>
        let q' := if regs r == 0 then clampPC M qZ else clampPC M qP
        let ch := encAtmGate W qB (t + 1) false q' regs
        ⟨.orGate, ch, ch⟩
      | some (.branchOdd r qE qO) =>
        let q' := if regs r % 2 == 1 then clampPC M qO else clampPC M qE
        let ch := encAtmGate W qB (t + 1) false q' regs
        ⟨.orGate, ch, ch⟩
      | some (.setConst dst v q) =>
        let ch := encAtmGate W qB (t + 1) false (clampPC M q) (updateReg regs dst v)
        ⟨.orGate, ch, ch⟩
      | some (.copy dst src q) =>
        let ch := encAtmGate W qB (t + 1) false (clampPC M q) (updateReg regs dst (regs src))
        ⟨.orGate, ch, ch⟩
      | some (.loadLen dst q) =>
        let ch := encAtmGate W qB (t + 1) false (clampPC M q) (updateReg regs dst n)
        ⟨.orGate, ch, ch⟩
      | some (.shlBit dst b q) =>
        let ch := encAtmGate W qB (t + 1) false (clampPC M q) (updateReg regs dst (2 * regs dst + b.toNat))
        ⟨.orGate, ch, ch⟩
      | some (.shr dst q) =>
        let ch := encAtmGate W qB (t + 1) false (clampPC M q) (updateReg regs dst (regs dst / 2))
        ⟨.orGate, ch, ch⟩
      | some (.inc dst q) =>
        let ch := encAtmGate W qB (t + 1) false (clampPC M q) (updateReg regs dst (regs dst + 1))
        ⟨.orGate, ch, ch⟩
      | some (.dec dst q) =>
        let ch := encAtmGate W qB (t + 1) false (clampPC M q) (updateReg regs dst (regs dst - 1))
        ⟨.orGate, ch, ch⟩
    else ⟨.constFalse, 0, 0⟩
  else ⟨.constFalse, 0, 0⟩

/-- Ruzzo's ATM-to-circuit simulation `atmCircuit M kT S n` of size `2^{O(S(n) + kT(n) + log n)}`
and depth `≤ 2 ^ kT n - 1`. -/
def atmCircuit (M : RuzzoATM) (kT S : Nat → Nat) (n : Nat) : RuzzoCircuit n where
  size := atmCircuitSize M kT S n
  size_pos := Nat.two_pow_pos _
  gate := atmCircuitGate M kT S n
  acyclic := by
    intro g hg
    let W := atmSlotWidth M kT S n
    let qB := atmQBits M
    let d := decAtmGate W qB M.numRegs g
    let t := d.1; let isNeg := d.2.1; let pc := d.2.2.1; let regs := d.2.2.2
    have henc : encAtmGate W qB t isNeg pc regs = g := encAtmGate_decAtmGate W qB M.numRegs g
    have hpc_lt : pc < 2 ^ qB := Nat.mod_lt _ (Nat.two_pow_pos _)
    have hregs_lt : ∀ i : Fin M.numRegs, regs i < 2 ^ W := fun i => Nat.mod_lt _ (Nat.two_pow_pos _)
    unfold atmCircuitGate
    dsimp only [W, qB, d, t, isNeg, pc, regs] at henc hpc_lt hregs_lt ⊢
    split_ifs with hAct hNeg hR ht1
    · unfold atmGateActive at hAct; simp only [hNeg, ↓reduceIte] at hAct
      obtain ⟨_, hR', hlt, _⟩ := hAct; exact hlt
    · trivial
    · unfold atmGateActive at hAct; simp only [hNeg, Bool.false_eq_true, ↓reduceIte] at hAct
      obtain ⟨hpc_m, hregs_env⟩ := hAct
      have hBpos : 0 < atmBlockPeriod M kT S n := Nat.two_pow_pos _
      have hmod_lt : t % atmBlockPeriod M kT S n < atmBlockPeriod M kT S n := Nat.mod_lt _ hBpos
      have hnext_env : atmS0 M S n + t % atmBlockPeriod M kT S n + 1 ≤ W := by
        dsimp [W, atmSlotWidth]; omega
      have hS0_le : atmS0 M S n ≤ W := by dsimp [W, atmSlotWidth]; omega
      have hchild_ok : ∀ (isNeg' : Bool) {pc' : Nat} {regs' : Fin M.numRegs → Nat},
          pc' < 2 ^ qB → (∀ i, regs' i < 2 ^ W) →
          g < encAtmGate W qB (t + 1) isNeg' pc' regs' ∧
          encAtmGate W qB (t + 1) isNeg' pc' regs' < atmCircuitSize M kT S n := by
        intro isNeg' pc' regs' hpc' hr'
        exact ⟨by rw [← henc]; exact encAtmGate_lt_succ_t hpc_lt hregs_lt,
          encAtmGate_lt ht1 hpc' hr'⟩
      have hchild_or : ∀ {pc' : Nat} {regs' : Fin M.numRegs → Nat},
          pc' < 2 ^ qB → (∀ i, regs' i < 2 ^ W) →
          let ch := encAtmGate W qB (t + 1) false pc' regs'
          g < ch ∧ ch < atmCircuitSize M kT S n ∧ g < ch ∧ ch < atmCircuitSize M kT S n :=
        fun hpc' hr' => let h := hchild_ok false hpc' hr'; ⟨h.1, h.2, h.1, h.2⟩
      have hshl : ∀ {v K : Nat} (b : Bool), v < 2 ^ K → 2 * v + b.toNat < 2 ^ (K + 1) := by
        intro v K b hv; rw [Nat.pow_succ]; cases b <;> simp <;> omega
      have hinc : ∀ {v K : Nat}, v < 2 ^ K → v + 1 < 2 ^ (K + 1) := by
        intro v K hv; rw [Nat.pow_succ]; have := Nat.two_pow_pos K; omega
      have hupd : ∀ (dst : Fin M.numRegs) (v : Nat), v < 2 ^ W → ∀ i, updateReg regs dst v i < 2 ^ W := by
        intro dst v hv i; by_cases hi : i = dst
        · subst hi; rw [updateReg_same]; exact hv
        · rw [updateReg_ne _ hi]; exact hregs_lt i
      cases hget : M.prog[pc]? with
      | none => trivial
      | some ins =>
        cases ins with
        | accept | reject => trivial
        | checkInputBit idx exp oob =>
          dsimp only
          by_cases hidx : (decAtmGate (atmSlotWidth M kT S n) (atmQBits M) M.numRegs g).2.2.2 idx < n
          · by_cases hexp : exp = true
            · simp only [hidx, hexp, ↓reduceIte]
            · simp only [hidx, hexp, Bool.false_eq_true, ↓reduceIte]
              refine hchild_ok true (Nat.two_pow_pos _) (fun i => ?_)
              by_cases hi0 : i.1 = 0
              · simp only [hi0, ↓reduceIte]
                exact Nat.lt_of_lt_of_le (Nat.lt_trans hidx (lt_two_pow_bitWidth n))
                  (Nat.pow_le_pow_right (by omega) (by dsimp [W, atmSlotWidth, atmS0]; omega))
              · simp only [hi0, ↓reduceIte]; exact Nat.two_pow_pos W
          · simp only [hidx, ↓reduceIte]; cases oob <;> trivial
        | branchExist q₀ q₁ =>
          exact ⟨(hchild_ok false (clampPC_lt M q₀) hregs_lt).1, (hchild_ok false (clampPC_lt M q₀) hregs_lt).2,
                 (hchild_ok false (clampPC_lt M q₁) hregs_lt).1, (hchild_ok false (clampPC_lt M q₁) hregs_lt).2⟩
        | branchUniv q₀ q₁ =>
          exact ⟨(hchild_ok false (clampPC_lt M q₀) hregs_lt).1, (hchild_ok false (clampPC_lt M q₀) hregs_lt).2,
                 (hchild_ok false (clampPC_lt M q₁) hregs_lt).1, (hchild_ok false (clampPC_lt M q₁) hregs_lt).2⟩
        | goto q => exact hchild_or (clampPC_lt M q) hregs_lt
        | branchZero r qZ qP =>
          have hq : (if regs r == 0 then clampPC M qZ else clampPC M qP) < 2 ^ qB := by
            split_ifs <;> exact clampPC_lt M _
          exact hchild_or hq hregs_lt
        | branchOdd r qE qO =>
          have hq : (if regs r % 2 == 1 then clampPC M qO else clampPC M qE) < 2 ^ qB := by
            split_ifs <;> exact clampPC_lt M _
          exact hchild_or hq hregs_lt
        | setConst dst v q =>
          have hv : v < 2 ^ W := Nat.lt_of_lt_of_le (M.setConst_lt_constBound (List.mem_of_getElem? hget))
            (Nat.pow_le_pow_right (by omega) (by dsimp [W, atmSlotWidth, atmS0]; omega))
          exact hchild_or (clampPC_lt M q) (hupd dst v hv)
        | copy dst src q => exact hchild_or (clampPC_lt M q) (hupd dst (regs src) (hregs_lt src))
        | loadLen dst q =>
          have hn : n < 2 ^ W := Nat.lt_of_lt_of_le (lt_two_pow_bitWidth n)
            (Nat.pow_le_pow_right (by omega) (by dsimp [W, atmSlotWidth, atmS0]; omega))
          exact hchild_or (clampPC_lt M q) (hupd dst n hn)
        | shlBit dst b q =>
          exact hchild_or (clampPC_lt M q) (hupd dst _ (Nat.lt_of_lt_of_le (hshl b (hregs_env dst))
            (Nat.pow_le_pow_right (by omega) hnext_env)))
        | shr dst q =>
          exact hchild_or (clampPC_lt M q) (hupd dst _ (Nat.lt_of_le_of_lt (Nat.div_le_self _ 2) (hregs_lt dst)))
        | inc dst q =>
          exact hchild_or (clampPC_lt M q) (hupd dst _ (Nat.lt_of_lt_of_le (hinc (hregs_env dst))
            (Nat.pow_le_pow_right (by omega) hnext_env)))
        | dec dst q =>
          exact hchild_or (clampPC_lt M q) (hupd dst _ (Nat.lt_of_le_of_lt (Nat.sub_le _ 1) (hregs_lt dst)))
    · trivial
    · trivial

/-- Circuit family `atmCircuitFamily M kT S n := atmCircuit M kT S n`. -/
def atmCircuitFamily (M : RuzzoATM) (kT S : Nat → Nat) : CircuitFamily :=
  fun n => atmCircuit M kT S n

/-- Exact size equality for `atmCircuit`. -/
@[simp] theorem atmCircuit_size (M : RuzzoATM) (kT S : Nat → Nat) (n : Nat) :
    (atmCircuit M kT S n).size = atmCircuitSize M kT S n := rfl

/-- Depth upper bound `(atmCircuit M kT S n).depth ≤ 2 ^ kT n - 1`. -/
theorem atmCircuit_depth_le (M : RuzzoATM) (kT S : Nat → Nat) (n : Nat) :
    (atmCircuit M kT S n).depth ≤ 2 ^ kT n - 1 := by
  let C := atmCircuit M kT S n
  let W := atmSlotWidth M kT S n
  let qB := atmQBits M
  have haux : ∀ (rem g : Nat), g < C.size → (2 ^ kT n - 1) - (decAtmGate W qB M.numRegs g).1 ≤ rem →
      C.gateDepth g ≤ rem := by
    intro rem
    induction rem with
    | zero =>
      intro g hg hrem
      have hnot : ¬ ((decAtmGate W qB M.numRegs g).1 + 1 < 2 ^ kT n) := by omega
      have hleaf : (C.gate g).kind = .constFalse ∨ (C.gate g).kind = .constTrue ∨
          ∃ i, (C.gate g).kind = .input i := by
        have hge : C.gate g = atmCircuitGate M kT S n g := rfl
        unfold atmCircuitGate at hge; dsimp only [W, qB] at hnot hge
        simp only [hnot, ↓reduceIte] at hge
        split_ifs at hge
        · exact Or.inr (Or.inr ⟨_, by rw [hge]⟩)
        · exact Or.inl (by rw [hge])
        · exact Or.inl (by rw [hge])
        · exact Or.inl (by rw [hge])
      rw [C.gateDepth_leaf hg hleaf]
    | succ rem ih =>
      intro g hg hrem
      have hchild : ∀ (t' : Nat) (isNeg' : Bool) (pc' : Nat) (regs' : Fin M.numRegs → Nat),
          t' = (decAtmGate W qB M.numRegs g).1 + 1 → t' < 2 ^ kT n →
          pc' < 2 ^ qB → (∀ i, regs' i < 2 ^ W) →
          C.gateDepth (encAtmGate W qB t' isNeg' pc' regs') ≤ rem := by
        intro t' isNeg' pc' regs' ht' ht_lt hpc' hr'
        apply ih _ (encAtmGate_lt ht_lt hpc' hr')
        rw [decAtmGate_encAtmGate hpc' hr']; dsimp only; omega
      have hgate_or : ∀ (ch₁ ch₂ : Nat),
          C.gate g = ⟨.orGate, ch₁, ch₂⟩ → C.gateDepth ch₁ ≤ rem → C.gateDepth ch₂ ≤ rem →
          C.gateDepth g ≤ rem + 1 := fun ch₁ ch₂ hge h1 h2 => by
        rw [C.gateDepth_or hg (by rw [hge]), hge]; dsimp only; exact Nat.add_le_add_right (max_le h1 h2) 1
      have hgate_and : ∀ (ch₁ ch₂ : Nat),
          C.gate g = ⟨.andGate, ch₁, ch₂⟩ → C.gateDepth ch₁ ≤ rem → C.gateDepth ch₂ ≤ rem →
          C.gateDepth g ≤ rem + 1 := fun ch₁ ch₂ hge h1 h2 => by
        rw [C.gateDepth_and hg (by rw [hge]), hge]; dsimp only; exact Nat.add_le_add_right (max_le h1 h2) 1
      let d := decAtmGate W qB M.numRegs g
      let t := d.1; let isNeg := d.2.1; let pc := d.2.2.1; let regs := d.2.2.2
      have hregs_lt : ∀ i : Fin M.numRegs, regs i < 2 ^ W := fun i => Nat.mod_lt _ (Nat.two_pow_pos _)
      have hgate_eq : C.gate g = atmCircuitGate M kT S n g := rfl
      unfold atmCircuitGate at hgate_eq
      dsimp only [W, qB, d, t, isNeg, pc, regs] at hchild hregs_lt hgate_eq ⊢
      split_ifs at hgate_eq with hAct hNeg hR ht1
      · rw [C.gateDepth_leaf hg (Or.inr (Or.inr ⟨_, by rw [hgate_eq]⟩))]; omega
      · rw [C.gateDepth_leaf hg (Or.inl (by rw [hgate_eq]))]; omega
      · unfold atmGateActive at hAct; simp only [hNeg, Bool.false_eq_true, ↓reduceIte] at hAct
        obtain ⟨_, hregs_env⟩ := hAct
        have hmod_lt : t % atmBlockPeriod M kT S n < atmBlockPeriod M kT S n := Nat.mod_lt _ (Nat.two_pow_pos _)
        have hnext_env : atmS0 M S n + t % atmBlockPeriod M kT S n + 1 ≤ W := by dsimp [W, atmSlotWidth]; omega
        have hshl : ∀ {v K : Nat} (b : Bool), v < 2 ^ K → 2 * v + b.toNat < 2 ^ (K + 1) := by
          intro v K b hv; rw [Nat.pow_succ]; cases b <;> simp <;> omega
        have hinc : ∀ {v K : Nat}, v < 2 ^ K → v + 1 < 2 ^ (K + 1) := by
          intro v K hv; rw [Nat.pow_succ]; have := Nat.two_pow_pos K; omega
        have hupd : ∀ (dst : Fin M.numRegs) (v : Nat), v < 2 ^ W → ∀ i, updateReg regs dst v i < 2 ^ W := by
          intro dst v hv i; by_cases hi : i = dst
          · subst hi; rw [updateReg_same]; exact hv
          · rw [updateReg_ne _ hi]; exact hregs_lt i
        cases hget : M.prog[pc]? with
        | none => rw [hget] at hgate_eq; rw [C.gateDepth_leaf hg (Or.inl (by rw [hgate_eq]))]; omega
        | some ins =>
          rw [hget] at hgate_eq
          have hgate_or1 : ∀ (pc' : Nat) (regs' : Fin M.numRegs → Nat),
              C.gate g = ⟨.orGate, encAtmGate W qB (t + 1) false pc' regs',
                                     encAtmGate W qB (t + 1) false pc' regs'⟩ →
              pc' < 2 ^ qB → (∀ i, regs' i < 2 ^ W) → C.gateDepth g ≤ rem + 1 := fun pc' regs' heq hpc' hr' =>
            let h := hchild (t + 1) false pc' regs' rfl ht1 hpc' hr'; hgate_or _ _ heq h h
          cases ins with
          | accept => rw [C.gateDepth_leaf hg (Or.inr (Or.inl (by rw [hgate_eq])))]; omega
          | reject => rw [C.gateDepth_leaf hg (Or.inl (by rw [hgate_eq]))]; omega
          | checkInputBit idx exp oob =>
            dsimp only at hgate_eq
            by_cases hidx : (decAtmGate (atmSlotWidth M kT S n) (atmQBits M) M.numRegs g).2.2.2 idx < n
            · by_cases hexp : exp = true
              · simp only [hidx, hexp, ↓reduceIte] at hgate_eq
                rw [C.gateDepth_leaf hg (Or.inr (Or.inr ⟨_, by rw [hgate_eq]⟩))]; omega
              · simp only [hidx, hexp, Bool.false_eq_true, ↓reduceIte] at hgate_eq
                have hgt_not : (C.gate g).kind = .notGate := by rw [hgate_eq]
                rw [C.gateDepth_not hg hgt_not, hgate_eq]
                exact Nat.add_le_add_right (hchild (t + 1) true 0 _ rfl ht1 (Nat.two_pow_pos _) (fun i => by
                  split_ifs
                  · exact Nat.lt_of_lt_of_le (Nat.lt_trans hidx (lt_two_pow_bitWidth n))
                      (Nat.pow_le_pow_right (by omega) (by dsimp [W, atmSlotWidth, atmS0]; omega))
                  · exact Nat.two_pow_pos W)) 1
            · simp only [hidx, ↓reduceIte] at hgate_eq
              cases oob
              · simp only [Bool.false_eq_true, ↓reduceIte] at hgate_eq
                rw [C.gateDepth_leaf hg (Or.inl (by rw [hgate_eq]))]; omega
              · simp only [↓reduceIte] at hgate_eq
                rw [C.gateDepth_leaf hg (Or.inr (Or.inl (by rw [hgate_eq])))]; omega
          | branchExist q₀ q₁ =>
            exact hgate_or _ _ hgate_eq (hchild (t + 1) false _ regs rfl ht1 (clampPC_lt M q₀) hregs_lt)
              (hchild (t + 1) false _ regs rfl ht1 (clampPC_lt M q₁) hregs_lt)
          | branchUniv q₀ q₁ =>
            exact hgate_and _ _ hgate_eq (hchild (t + 1) false _ regs rfl ht1 (clampPC_lt M q₀) hregs_lt)
              (hchild (t + 1) false _ regs rfl ht1 (clampPC_lt M q₁) hregs_lt)
          | goto q => exact hgate_or1 _ _ hgate_eq (clampPC_lt M q) hregs_lt
          | branchZero r qZ qP =>
            have hq : (if regs r == 0 then clampPC M qZ else clampPC M qP) < 2 ^ qB := by
              split_ifs <;> exact clampPC_lt M _
            exact hgate_or1 _ _ hgate_eq hq hregs_lt
          | branchOdd r qE qO =>
            have hq : (if regs r % 2 == 1 then clampPC M qO else clampPC M qE) < 2 ^ qB := by
              split_ifs <;> exact clampPC_lt M _
            exact hgate_or1 _ _ hgate_eq hq hregs_lt
          | setConst dst v q =>
            have hv : v < 2 ^ W := Nat.lt_of_lt_of_le (M.setConst_lt_constBound (List.mem_of_getElem? hget))
              (Nat.pow_le_pow_right (by omega) (by dsimp [W, atmSlotWidth, atmS0]; omega))
            exact hgate_or1 _ _ hgate_eq (clampPC_lt M q) (hupd dst v hv)
          | copy dst src q => exact hgate_or1 _ _ hgate_eq (clampPC_lt M q) (hupd dst (regs src) (hregs_lt src))
          | loadLen dst q =>
            have hn : n < 2 ^ W := Nat.lt_of_lt_of_le (lt_two_pow_bitWidth n)
              (Nat.pow_le_pow_right (by omega) (by dsimp [W, atmSlotWidth, atmS0]; omega))
            exact hgate_or1 _ _ hgate_eq (clampPC_lt M q) (hupd dst n hn)
          | shlBit dst b q =>
            exact hgate_or1 _ _ hgate_eq (clampPC_lt M q) (hupd dst _
              (Nat.lt_of_lt_of_le (hshl b (hregs_env dst)) (Nat.pow_le_pow_right (by omega) hnext_env)))
          | shr dst q =>
            exact hgate_or1 _ _ hgate_eq (clampPC_lt M q) (hupd dst _
              (Nat.lt_of_le_of_lt (Nat.div_le_self _ 2) (hregs_lt dst)))
          | inc dst q =>
            exact hgate_or1 _ _ hgate_eq (clampPC_lt M q) (hupd dst _
              (Nat.lt_of_lt_of_le (hinc (hregs_env dst)) (Nat.pow_le_pow_right (by omega) hnext_env)))
          | dec dst q =>
            exact hgate_or1 _ _ hgate_eq (clampPC_lt M q) (hupd dst _
              (Nat.lt_of_le_of_lt (Nat.sub_le _ 1) (hregs_lt dst)))
      · rw [C.gateDepth_leaf hg (Or.inl (by rw [hgate_eq]))]; omega
      · rw [C.gateDepth_leaf hg (Or.inl (by rw [hgate_eq]))]; omega
  exact haux (2 ^ kT n - 1) 0 C.size_pos (by omega)

/-- Exact semantic correspondence: `atmCircuit M kT S x.length` evaluates to `M.eval x (T x.length) init`. -/
theorem eval_atmCircuit_iff_accepts (M : RuzzoATM) (T S kT : Nat → Nat) (x : Word)
    (hh : M.HaltsIn x (T x.length) (initWordCfg M.numRegs))
    (hsb : M.SpaceBoundedRun x (S x.length) (T x.length) (initWordCfg M.numRegs))
    (hkT : T x.length + 1 < 2 ^ kT x.length) :
    (atmCircuit M kT S x.length).eval (wordToVec x) =
      M.eval x (T x.length) (initWordCfg M.numRegs) := by
  let n := x.length
  let C := atmCircuit M kT S n
  let W := atmSlotWidth M kT S n
  let qB := atmQBits M
  have hS_W : ∀ r_val, r_val < 2 ^ S n → r_val < 2 ^ W := fun _ hr =>
    Nat.lt_of_lt_of_le hr (Nat.pow_le_pow_right (by omega) (by dsimp [W, atmSlotWidth, atmS0]; omega))
  have hS_env : ∀ t r_val, r_val < 2 ^ S n → r_val < 2 ^ (atmS0 M S n + t % atmBlockPeriod M kT S n) :=
    fun _ _ hr => Nat.lt_of_lt_of_le hr (Nat.pow_le_pow_right (by omega) (by dsimp [atmS0]; omega))
  have hmain : ∀ (fuel t : Nat) (c : Cfg M.numRegs),
      t + fuel < 2 ^ kT n →
      M.HaltsIn x fuel c →
      M.SpaceBoundedRun x (S n) fuel c →
      C.evalGate (wordToVec x) (encAtmGate W qB t false (clampPC M c.1) c.2) = M.eval x fuel c := by
    intro fuel
    induction fuel with
    | zero => intro _ _ _ h; exact False.elim h
    | succ fuel ih =>
      intro t ⟨pc, regs⟩ ht_lt hH hSB
      have hregs_S : ∀ i, regs i < 2 ^ S n := hSB.1
      have hregs_W : ∀ i, regs i < 2 ^ W := fun i => hS_W _ (hregs_S i)
      let g := encAtmGate W qB t false (clampPC M pc) regs
      have hlt_size : g < C.size := encAtmGate_lt (by omega) (clampPC_lt M pc) hregs_W
      have hdec : decAtmGate W qB M.numRegs g = (t, false, clampPC M pc, regs) :=
        decAtmGate_encAtmGate (clampPC_lt M pc) hregs_W
      by_cases hpc_m : pc < M.prog.length
      · have hcl : clampPC M pc = pc := by simp only [clampPC, hpc_m, ↓reduceIte]
        have hact : atmGateActive M kT S n t false pc regs := by
          unfold atmGateActive; simp only [Bool.false_eq_true, ↓reduceIte]
          exact ⟨hpc_m, fun i => hS_env t _ (hregs_S i)⟩
        have ht1 : t + 1 < 2 ^ kT n := by omega
        have hget : M.prog[pc]? = some M.prog[pc] := List.getElem?_eq_getElem hpc_m
        have hge : C.gate g = atmCircuitGate M kT S n g := rfl
        unfold atmCircuitGate at hge; dsimp only [W, qB] at hdec hge; rw [hdec] at hge; dsimp only at hge
        rw [hcl] at hge
        simp only [hact, Bool.false_eq_true, ↓reduceIte, ht1, hget] at hge
        unfold RuzzoATM.eval RuzzoATM.stepNext; rw [hget]
        unfold RuzzoATM.HaltsIn RuzzoATM.stepNext at hH; rw [hget] at hH
        unfold RuzzoATM.SpaceBoundedRun RuzzoATM.stepNext at hSB; rw [hget] at hSB
        have hOrSelf : ∀ {pc' : Nat} {regs' : Fin M.numRegs → Nat},
            C.gate g = ⟨.orGate, encAtmGate W qB (t + 1) false (clampPC M pc') regs',
                                   encAtmGate W qB (t + 1) false (clampPC M pc') regs'⟩ →
            M.HaltsIn x fuel (pc', regs') → M.SpaceBoundedRun x (S n) fuel (pc', regs') →
            C.evalGate (wordToVec x) g = M.eval x fuel (pc', regs') := fun {pc' regs'} hge' hH' hSB' => by
          rw [C.evalGate_or (wordToVec x) hlt_size (by rw [hge']), hge']; dsimp only; rw [Bool.or_self]
          exact ih (t + 1) (pc', regs') (by omega) hH' hSB'
        cases hins : M.prog[pc] with
        | accept => rw [hins] at hge; exact C.evalGate_constTrue (wordToVec x) hlt_size (by rw [hge])
        | reject => rw [hins] at hge; exact C.evalGate_constFalse (wordToVec x) hlt_size (by rw [hge])
        | checkInputBit idx exp oob =>
          rw [hins] at hge; dsimp only at hge ⊢
          by_cases hidx : regs idx < n
          · have hidx' : regs idx < x.length := hidx
            by_cases hexp : exp = true
            · subst hexp; simp only [hidx, ↓reduceIte] at hge
              rw [C.evalGate_input (wordToVec x) hlt_size (by rw [hge]) hidx]
              simp [wordToVec, hidx']
            · have hexp_f : exp = false := Bool.eq_false_iff.mpr hexp
              subst hexp_f; simp only [hidx, Bool.false_eq_true, ↓reduceIte] at hge
              let negRegs : Fin M.numRegs → Nat := fun i => if i.1 = 0 then regs idx else 0
              have hneg_W : ∀ i, negRegs i < 2 ^ W := fun i => by
                dsimp [negRegs]; split_ifs
                · exact hregs_W idx
                · exact Nat.two_pow_pos W
              have hneg_sz : encAtmGate W qB (t + 1) true 0 negRegs < C.size :=
                encAtmGate_lt ht1 (Nat.two_pow_pos _) hneg_W
              have hneg_dec : decAtmGate W qB M.numRegs (encAtmGate W qB (t + 1) true 0 negRegs) =
                  (t + 1, true, 0, negRegs) := decAtmGate_encAtmGate (Nat.two_pow_pos _) hneg_W
              have hR0 : 0 < M.numRegs := Nat.lt_of_le_of_lt (Nat.zero_le _) idx.2
              have hneg_act : atmGateActive M kT S n (t + 1) true 0 negRegs := by
                unfold atmGateActive; simp only [↓reduceIte]
                exact ⟨trivial, hR0, by simp only [negRegs, ↓reduceIte, hidx],
                  fun i hi => by simp only [negRegs, hi, ↓reduceIte]⟩
              have hneg_ge : C.gate (encAtmGate W qB (t + 1) true 0 negRegs) = ⟨.input (regs idx), 0, 0⟩ := by
                change atmCircuitGate M kT S n _ = _
                unfold atmCircuitGate; dsimp only [W, qB] at hneg_dec ⊢; rw [hneg_dec]; dsimp only
                simp only [hneg_act, hR0, ↓reduceIte, ↓reduceDIte, negRegs]
              rw [C.evalGate_not (wordToVec x) hlt_size (by rw [hge]), hge]; dsimp only
              rw [C.evalGate_input (wordToVec x) hneg_sz (by rw [hneg_ge]) hidx]
              simp [wordToVec, hidx']
          · simp only [hidx, ↓reduceIte] at hge
            have hnotx : ¬ regs idx < x.length := hidx
            cases oob
            · rw [C.evalGate_constFalse (wordToVec x) hlt_size (by rw [hge]; rfl)]; simp [hnotx]
            · rw [C.evalGate_constTrue (wordToVec x) hlt_size (by rw [hge]; rfl)]; simp [hnotx]
        | branchExist q₀ q₁ =>
          rw [hins] at hge hH hSB; dsimp only at hH hSB ⊢
          rw [C.evalGate_or (wordToVec x) hlt_size (by rw [hge]), hge]; dsimp only
          rw [ih (t + 1) (q₀, regs) (by omega) hH.1 hSB.2.1, ih (t + 1) (q₁, regs) (by omega) hH.2 hSB.2.2]
        | branchUniv q₀ q₁ =>
          rw [hins] at hge hH hSB; dsimp only at hH hSB ⊢
          rw [C.evalGate_and (wordToVec x) hlt_size (by rw [hge]), hge]; dsimp only
          rw [ih (t + 1) (q₀, regs) (by omega) hH.1 hSB.2.1, ih (t + 1) (q₁, regs) (by omega) hH.2 hSB.2.2]
        | goto q => rw [hins] at hge hH hSB; dsimp only at hH hSB ⊢; exact hOrSelf hge hH hSB.2
        | branchZero r qZ qP =>
          rw [hins] at hge hH hSB; dsimp only at hge hH hSB ⊢
          have hcl_if : (if regs r == 0 then clampPC M qZ else clampPC M qP) =
              clampPC M (if regs r == 0 then qZ else qP) := by split_ifs <;> rfl
          rw [hcl_if] at hge; exact hOrSelf hge hH hSB.2
        | branchOdd r qE qO =>
          rw [hins] at hge hH hSB; dsimp only at hge hH hSB ⊢
          have hcl_if : (if regs r % 2 == 1 then clampPC M qO else clampPC M qE) =
              clampPC M (if regs r % 2 == 1 then qO else qE) := by split_ifs <;> rfl
          rw [hcl_if] at hge; exact hOrSelf hge hH hSB.2
        | setConst dst v q => rw [hins] at hge hH hSB; dsimp only at hH hSB ⊢; exact hOrSelf hge hH hSB.2
        | copy dst src q => rw [hins] at hge hH hSB; dsimp only at hH hSB ⊢; exact hOrSelf hge hH hSB.2
        | loadLen dst q => rw [hins] at hge hH hSB; dsimp only at hH hSB ⊢; exact hOrSelf hge hH hSB.2
        | shlBit dst b q => rw [hins] at hge hH hSB; dsimp only at hH hSB ⊢; exact hOrSelf hge hH hSB.2
        | shr dst q => rw [hins] at hge hH hSB; dsimp only at hH hSB ⊢; exact hOrSelf hge hH hSB.2
        | inc dst q => rw [hins] at hge hH hSB; dsimp only at hH hSB ⊢; exact hOrSelf hge hH hSB.2
        | dec dst q => rw [hins] at hge hH hSB; dsimp only at hH hSB ⊢; exact hOrSelf hge hH hSB.2
      · have hcl : clampPC M pc = M.prog.length := by simp only [clampPC, hpc_m, ↓reduceIte]
        have hnact : ¬ atmGateActive M kT S n t false (clampPC M pc) regs := by
          unfold atmGateActive
          simp only [Bool.false_eq_true, ↓reduceIte, hcl, Nat.lt_irrefl, false_and, not_false_eq_true]
        have hnone : M.prog[pc]? = none := List.getElem?_eq_none (Nat.le_of_not_lt hpc_m)
        have hge : C.gate g = ⟨.constFalse, 0, 0⟩ := by
          change atmCircuitGate M kT S n g = _
          unfold atmCircuitGate; dsimp only [W, qB] at hdec ⊢; rw [hdec]; dsimp only; simp only [hnact, ↓reduceIte]
        rw [C.evalGate_constFalse (wordToVec x) hlt_size (by rw [hge])]
        unfold RuzzoATM.eval RuzzoATM.stepNext; rw [hnone]
  have hres := hmain (T n) 0 (initWordCfg M.numRegs) (by dsimp [n]; omega) hh hsb
  by_cases hprog : 0 < M.prog.length
  · have h0 : encAtmGate W qB 0 false (clampPC M 0) (fun _ : Fin M.numRegs => 0) = 0 := by
      simp only [encAtmGate, clampPC, hprog, ↓reduceIte, packRegs_zero, Bool.toNat_false, Nat.mul_zero, Nat.add_zero]
    simpa only [RuzzoCircuit.eval, initWordCfg, h0] using hres
  · have hlen0 : M.prog.length = 0 := by omega
    have h0 : encAtmGate W qB 0 false (clampPC M 0) (fun _ : Fin M.numRegs => 0) = 0 := by
      simp only [encAtmGate, clampPC, hlen0, Nat.lt_irrefl, ↓reduceIte, packRegs_zero, Bool.toNat_false,
        Nat.mul_zero, Nat.add_zero]
    simpa only [RuzzoCircuit.eval, initWordCfg, h0] using hres

/-! ## Section 4: `U_E`-Uniformity of `atmCircuit` (Theorem 1b) -/

/-- Deterministic 15-instruction word-peeling block: extracts `cnt` LSBs from `src` and shifts
them onto the LSB of `dst` (`dst' = 2^cnt * dst + src % 2^cnt`, `src' = src / 2^cnt`). -/
def peelWordBlock {R : Nat} (src dst cnt tmp1 tmp2 : Fin R) (off qDone : Nat) : List (Instr R) :=
  [.setConst tmp1 0 (off + 1)] ++
  peelRevBitsBlock src tmp1 cnt tmp2 (off + 1) (off + 8) ++
  peelRevBitsBlock tmp1 dst cnt tmp2 (off + 8) qDone

/-- Length of `peelWordBlock` is `15`. -/
@[simp] theorem peelWordBlock_length {R : Nat} (src dst cnt tmp1 tmp2 : Fin R) (off qDone : Nat) :
    (peelWordBlock src dst cnt tmp1 tmp2 off qDone).length = 15 := by
  simp [peelWordBlock, peelRevBitsBlock]

private theorem peelRevBitsBlock_det_noInput {R : Nat} (src dst cnt tmp : Fin R) (off qDone : Nat) :
    ∀ ins ∈ peelRevBitsBlock src dst cnt tmp off qDone,
      ((∀ q₀ q₁, ins ≠ .branchExist q₀ q₁) ∧ (∀ q₀ q₁, ins ≠ .branchUniv q₀ q₁)) ∧
      (∀ idx exp oob, ins ≠ .checkInputBit idx exp oob) := by
  intro ins h; simp only [peelRevBitsBlock, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    dni

/-- `peelWordBlock` is deterministic and performs no input reads. -/
theorem peelWordBlock_det_noInput {R : Nat} (src dst cnt tmp1 tmp2 : Fin R) (off qDone : Nat) :
    ∀ ins ∈ peelWordBlock src dst cnt tmp1 tmp2 off qDone,
      ((∀ q₀ q₁, ins ≠ .branchExist q₀ q₁) ∧ (∀ q₀ q₁, ins ≠ .branchUniv q₀ q₁)) ∧
      (∀ idx exp oob, ins ≠ .checkInputBit idx exp oob) := by
  intro ins h
  simp only [peelWordBlock, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with (rfl | h1) | h2
  · dni
  · exact peelRevBitsBlock_det_noInput _ _ _ _ _ _ ins h1
  · exact peelRevBitsBlock_det_noInput _ _ _ _ _ _ ins h2

/-- Exact specification of `peelWordBlock`: shifts `cnt` LSBs of `src` onto `dst` in `10 * cnt + 5` steps. -/
theorem peelWordBlock_spec {H : RuzzoATM} {off qDone n S : Nat}
    {src dst cnt tmp1 tmp2 : Fin H.numRegs}
    (hsd : src ≠ dst) (hst1 : src ≠ tmp1) (hst2 : src ≠ tmp2)
    (hdt1 : dst ≠ tmp1) (hdt2 : dst ≠ tmp2) (ht12 : tmp1 ≠ tmp2)
    (hcs : cnt ≠ src) (hcd : cnt ≠ dst) (hct1 : cnt ≠ tmp1) (hct2 : cnt ≠ tmp2)
    (hb : HasBlock H off (peelWordBlock src dst cnt tmp1 tmp2 off qDone))
    (regs : Fin H.numRegs → Nat) (hsp : Cfg.InSpace S (off, regs))
    (hfit : 2 ^ regs cnt * (regs dst + 1) ≤ 2 ^ S) :
    H.DetRunsTo n S (10 * regs cnt + 5) (off, regs)
      (qDone, updateReg (updateReg (updateReg (updateReg regs tmp1 0) tmp2 0)
        src (regs src / 2 ^ regs cnt)) dst (2 ^ regs cnt * regs dst + regs src % 2 ^ regs cnt)) := by
  have p0 : H.prog[off + 0]? = some (.setConst tmp1 0 (off + 1)) := hb 0 (by simp)
  have hb1 : HasBlock H (off + 1) (peelRevBitsBlock src tmp1 cnt tmp2 (off + 1) (off + 8)) := by
    simpa [peelWordBlock] using hb.append_left.append_right
  have hb2 : HasBlock H (off + 8) (peelRevBitsBlock tmp1 dst cnt tmp2 (off + 8) qDone) := by
    simpa [peelWordBlock, peelRevBitsBlock] using hb.append_right
  let r1 := updateReg regs tmp1 0
  have s0 : H.DetRunsTo n S 1 (off, regs) (off + 1, r1) :=
    RuzzoATM.DetRunsTo.single hsp (by simpa [Nat.add_zero] using H.stepNext_setConst (n := n) (regs := regs) p0)
  have hsp1 : Cfg.InSpace S (off + 1, r1) := inSpace_update hsp (Nat.two_pow_pos S)
  have hr1c : r1 cnt = regs cnt := updateReg_ne _ hct1 _
  have hr1s : r1 src = regs src := updateReg_ne _ hst1 _
  have hr1t : r1 tmp1 = 0 := updateReg_same _ _ _
  have hr1d : r1 dst = regs dst := updateReg_ne _ hdt1 _
  have hpow_le : 2 ^ regs cnt ≤ 2 ^ S := by
    have : 1 ≤ regs dst + 1 := by omega
    have := Nat.mul_le_mul_left (2 ^ regs cnt) this; omega
  have s1 := peelRevBitsBlock_spec (n := n) hst1 hst2 ht12 hct2 hcs hct1 hb1 r1 hsp1
    (by rw [hr1c, hr1t]; omega)
  rw [hr1c, hr1s, hr1t] at s1
  let r8 := updateReg (updateReg (updateReg r1 tmp2 0) src (regs src / 2 ^ regs cnt))
    tmp1 (peelRevVal (regs cnt) (regs src) 0)
  have hpr_lt : peelRevVal (regs cnt) (regs src) 0 < 2 ^ regs cnt := by
    simpa using peelRevVal_lt (regs cnt) (regs src) 0
  have hsp8 : Cfg.InSpace S (off + 8, r8) :=
    inSpace_update (inSpace_update (inSpace_update hsp1 (Nat.two_pow_pos S))
      (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (hsp src))) (Nat.lt_of_lt_of_le hpr_lt hpow_le)
  have hr8c : r8 cnt = regs cnt := by
    dsimp [r8]; rw [updateReg_ne _ hct1, updateReg_ne _ hcs, updateReg_ne _ hct2, hr1c]
  have hr8d : r8 dst = regs dst := by
    dsimp [r8]; rw [updateReg_ne _ hdt1, updateReg_ne _ hsd.symm, updateReg_ne _ hdt2, hr1d]
  have hr8t : r8 tmp1 = peelRevVal (regs cnt) (regs src) 0 := by dsimp [r8]; rw [updateReg_same]
  have s2 := peelRevBitsBlock_spec (n := n) hdt1.symm ht12 hdt2 hct2 hct1 hcd hb2 r8 hsp8
    (by rw [hr8c, hr8d]; exact hfit)
  rw [hr8c, hr8d, hr8t, peelRevVal_invol_acc, Nat.div_eq_of_lt hpr_lt] at s2
  have htr := (s0.trans s1).trans s2
  rw [show 1 + (5 * regs cnt + 2) + (5 * regs cnt + 2) = 10 * regs cnt + 5 by omega] at htr
  have hfin : updateReg (updateReg (updateReg r8 tmp2 0) tmp1 0) dst
        (2 ^ regs cnt * regs dst + regs src % 2 ^ regs cnt) =
      updateReg (updateReg (updateReg (updateReg regs tmp1 0) tmp2 0)
        src (regs src / 2 ^ regs cnt)) dst (2 ^ regs cnt * regs dst + regs src % 2 ^ regs cnt) := by
    dsimp [r8, r1]; funext i
    by_cases hd : i = dst
    · subst hd; simp [updateReg]
    · by_cases hs : i = src
      · subst hs; simp [updateReg, hd, hst1, hst2]
      · by_cases ht2 : i = tmp2
        · subst ht2; simp [updateReg, hd, hs, ht12.symm]
        · by_cases ht1 : i = tmp1
          · subst ht1; simp [updateReg, hd, hs, ht2]
          · simp [updateReg, hd, hs, ht2, ht1]
  rwa [hfin] at htr

/-- Recursive chain unpacking `k` consecutive `W`-bit register slots from `src` into `regAt (idx + j)`. -/
def unpackRegsChain {R : Nat} (src cnt tmp1 tmp2 : Fin R) (regAt : Nat → Fin R) :
    Nat → Nat → Nat → List (Instr R)
  | _, 0, _ => []
  | idx, k + 1, off =>
    peelWordBlock src (regAt idx) cnt tmp1 tmp2 off (off + 15) ++
    unpackRegsChain src cnt tmp1 tmp2 regAt (idx + 1) k (off + 15)

/-- Length of `unpackRegsChain` is `15 * k`. -/
@[simp] theorem unpackRegsChain_length {R : Nat} (src cnt tmp1 tmp2 : Fin R) (regAt : Nat → Fin R)
    (idx k off : Nat) : (unpackRegsChain src cnt tmp1 tmp2 regAt idx k off).length = 15 * k := by
  induction k generalizing idx off with
  | zero => simp [unpackRegsChain]
  | succ k ih => simp [unpackRegsChain, ih]; omega

/-- `unpackRegsChain` is deterministic and performs no input reads. -/
theorem unpackRegsChain_det_noInput {R : Nat} (src cnt tmp1 tmp2 : Fin R) (regAt : Nat → Fin R)
    (idx k off : Nat) :
    ∀ ins ∈ unpackRegsChain src cnt tmp1 tmp2 regAt idx k off,
      ((∀ q₀ q₁, ins ≠ .branchExist q₀ q₁) ∧ (∀ q₀ q₁, ins ≠ .branchUniv q₀ q₁)) ∧
      (∀ i exp oob, ins ≠ .checkInputBit i exp oob) := by
  induction k generalizing idx off with
  | zero => intro ins h; cases h
  | succ k ih =>
    intro ins h
    rcases List.mem_append.mp h with h1 | h2
    · exact peelWordBlock_det_noInput _ _ _ _ _ _ _ ins h1
    · exact ih (idx + 1) (off + 15) ins h2

/-- Specification of `unpackRegsChain`: unpacks `k` slots in `k * (10 * W + 5)` steps. -/
theorem unpackRegsChain_spec {H : RuzzoATM} {src cnt tmp1 tmp2 : Fin H.numRegs}
    {regAt : Nat → Fin H.numRegs}
    (hst1 : src ≠ tmp1) (hst2 : src ≠ tmp2) (ht12 : tmp1 ≠ tmp2)
    (hcs : cnt ≠ src) (hct1 : cnt ≠ tmp1) (hct2 : cnt ≠ tmp2)
    (hreg_ne : ∀ a, regAt a ≠ src ∧ regAt a ≠ cnt ∧ regAt a ≠ tmp1 ∧ regAt a ≠ tmp2) :
    ∀ (k idx off n S : Nat) (regs : Fin H.numRegs → Nat),
      HasBlock H off (unpackRegsChain src cnt tmp1 tmp2 regAt idx k off) →
      Cfg.InSpace S (off, regs) →
      (∀ j < k, regs (regAt (idx + j)) = 0) →
      2 ^ regs cnt ≤ 2 ^ S →
      (∀ a b, a < idx + k → b < idx + k → regAt a = regAt b → a = b) →
      ∃ regs' : Fin H.numRegs → Nat,
        regs' src = regs src / 2 ^ (k * regs cnt) ∧
        (∀ j < k, regs' (regAt (idx + j)) = unpackReg (regs cnt) (regs src) j) ∧
        (∀ r, r ≠ src → r ≠ tmp1 → r ≠ tmp2 → (∀ j < k, r ≠ regAt (idx + j)) → regs' r = regs r) ∧
        Cfg.InSpace S (off + 15 * k, regs') ∧
        H.DetRunsTo n S (k * (10 * regs cnt + 5)) (off, regs) (off + 15 * k, regs') := by
  intro k
  induction k with
  | zero =>
    intro idx off n S regs _ hsp _ _ _
    exact ⟨regs, by simp, fun _ h => by omega, fun _ _ _ _ _ => rfl, hsp, by simp; rfl⟩
  | succ k ih =>
    intro idx off n S regs hb hsp hzero hpow hreg_inj
    have hb1 : HasBlock H off (peelWordBlock src (regAt idx) cnt tmp1 tmp2 off (off + 15)) :=
      hb.append_left
    have hb2 : HasBlock H (off + 15) (unpackRegsChain src cnt tmp1 tmp2 regAt (idx + 1) k (off + 15)) := by
      simpa [unpackRegsChain] using hb.append_right
    have h0 : regs (regAt idx) = 0 := by simpa using hzero 0 (by omega)
    have hne := hreg_ne idx
    have s1 := peelWordBlock_spec (n := n) hne.1.symm hst1 hst2 hne.2.2.1 hne.2.2.2 ht12 hcs hne.2.1.symm hct1 hct2
      hb1 regs hsp (by rw [h0]; omega)
    rw [h0, Nat.mul_zero, Nat.zero_add] at s1
    let r1 := updateReg (updateReg (updateReg (updateReg regs tmp1 0) tmp2 0)
      src (regs src / 2 ^ regs cnt)) (regAt idx) (regs src % 2 ^ regs cnt)
    have hsp1 : Cfg.InSpace S (off + 15, r1) :=
      inSpace_update (inSpace_update (inSpace_update (inSpace_update hsp (Nat.two_pow_pos S)) (Nat.two_pow_pos S))
        (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (hsp src)))
        (Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos _)) hpow)
    have hr1c : r1 cnt = regs cnt := by
      dsimp [r1]; rw [updateReg_ne _ hne.2.1.symm, updateReg_ne _ hcs, updateReg_ne _ hct2, updateReg_ne _ hct1]
    have hr1s : r1 src = regs src / 2 ^ regs cnt := by dsimp [r1]; rw [updateReg_ne _ hne.1.symm, updateReg_same]
    have hr1z : ∀ j < k, r1 (regAt (idx + 1 + j)) = 0 := by
      intro j hj; have hne' := hreg_ne (idx + 1 + j)
      have hne_idx : regAt (idx + 1 + j) ≠ regAt idx := fun heq => by
        have := hreg_inj (idx + 1 + j) idx (by omega) (by omega) heq; omega
      dsimp [r1]; rw [updateReg_ne _ hne_idx, updateReg_ne _ hne'.1, updateReg_ne _ hne'.2.2.2,
        updateReg_ne _ hne'.2.2.1]
      have := hzero (j + 1) (by omega); rwa [show idx + (j + 1) = idx + 1 + j by omega] at this
    obtain ⟨regs', hsrc', hslots', hoth', hsp', s2⟩ := ih (idx + 1) (off + 15) n S r1 hb2 hsp1 hr1z
      (by rw [hr1c]; exact hpow) (fun a b ha hb => hreg_inj a b (by omega) (by omega))
    rw [hr1c] at hsrc' hslots' s2; rw [hr1s] at hsrc' hslots'
    refine ⟨regs', ?_, ?_, ?_, by rwa [show off + 15 + 15 * k = off + 15 * (k + 1) by omega] at hsp', ?_⟩
    · rw [hsrc', Nat.div_div_eq_div_mul, ← Nat.pow_add]; congr 2
      rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
    · intro j hj
      cases j with
      | zero =>
        have hne_tail : ∀ j' < k, regAt idx ≠ regAt (idx + 1 + j') := fun j' _ heq => by
          have := hreg_inj idx (idx + 1 + j') (by omega) (by omega) heq; omega
        rw [Nat.add_zero, hoth' (regAt idx) hne.1 hne.2.2.1 hne.2.2.2 hne_tail]
        dsimp [r1]; rw [updateReg_same]; simp [unpackReg]
      | succ j =>
        rw [show idx + (j + 1) = idx + 1 + j by omega, hslots' j (by omega)]
        simp only [unpackReg, Nat.div_div_eq_div_mul, ← Nat.pow_add]; congr 3
        rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
    · intro r hrs hrt1 hrt2 hro
      rw [hoth' r hrs hrt1 hrt2 (fun j hj => by
        rw [show idx + 1 + j = idx + (j + 1) by omega]; exact hro (j + 1) (by omega))]
      dsimp [r1]
      rw [updateReg_ne _ (by simpa using hro 0 (by omega)), updateReg_ne _ hrs,
        updateReg_ne _ hrt2, updateReg_ne _ hrt1]
    · have htr := s1.trans s2
      rwa [show 10 * regs cnt + 5 + k * (10 * regs cnt + 5) = (k + 1) * (10 * regs cnt + 5) by
        rw [Nat.add_mul, Nat.one_mul, Nat.add_comm],
        show off + 15 + 15 * k = off + 15 * (k + 1) by omega] at htr

/-- Recursive chain packing `k` register slots `regAt (idx + j)` (MSB to LSB) onto `dst`. -/
def packRegsChain {R : Nat} (dst cnt tmp1 tmp2 : Fin R) (regAt : Nat → Fin R) :
    Nat → Nat → Nat → List (Instr R)
  | _, 0, _ => []
  | idx, k + 1, off =>
    packRegsChain dst cnt tmp1 tmp2 regAt (idx + 1) k off ++
    peelWordBlock (regAt idx) dst cnt tmp1 tmp2 (off + 15 * k) (off + 15 * (k + 1))

/-- Length of `packRegsChain` is `15 * k`. -/
@[simp] theorem packRegsChain_length {R : Nat} (dst cnt tmp1 tmp2 : Fin R) (regAt : Nat → Fin R)
    (idx k off : Nat) : (packRegsChain dst cnt tmp1 tmp2 regAt idx k off).length = 15 * k := by
  induction k generalizing idx off with
  | zero => simp [packRegsChain]
  | succ k ih => simp [packRegsChain, ih]; omega

/-- `packRegsChain` is deterministic and performs no input reads. -/
theorem packRegsChain_det_noInput {R : Nat} (dst cnt tmp1 tmp2 : Fin R) (regAt : Nat → Fin R)
    (idx k off : Nat) :
    ∀ ins ∈ packRegsChain dst cnt tmp1 tmp2 regAt idx k off,
      ((∀ q₀ q₁, ins ≠ .branchExist q₀ q₁) ∧ (∀ q₀ q₁, ins ≠ .branchUniv q₀ q₁)) ∧
      (∀ i exp oob, ins ≠ .checkInputBit i exp oob) := by
  induction k generalizing idx off with
  | zero => intro ins h; cases h
  | succ k ih =>
    intro ins h
    rcases List.mem_append.mp h with h1 | h2
    · exact ih (idx + 1) off ins h1
    · exact peelWordBlock_det_noInput _ _ _ _ _ _ _ ins h2

/-- Specification of `packRegsChain`: shifts `dst` left by `k * W` and packs `k` slots in `k * (10 * W + 5)` steps. -/
theorem packRegsChain_spec {H : RuzzoATM} {dst cnt tmp1 tmp2 : Fin H.numRegs}
    {regAt : Nat → Fin H.numRegs}
    (hdt1 : dst ≠ tmp1) (hdt2 : dst ≠ tmp2) (ht12 : tmp1 ≠ tmp2)
    (hcd : cnt ≠ dst) (hct1 : cnt ≠ tmp1) (hct2 : cnt ≠ tmp2)
    (hreg_ne : ∀ a, regAt a ≠ dst ∧ regAt a ≠ cnt ∧ regAt a ≠ tmp1 ∧ regAt a ≠ tmp2) :
    ∀ (k idx off n S : Nat) (regs : Fin H.numRegs → Nat),
      HasBlock H off (packRegsChain dst cnt tmp1 tmp2 regAt idx k off) →
      Cfg.InSpace S (off, regs) →
      (∀ j : Fin k, regs (regAt (idx + j.1)) < 2 ^ regs cnt) →
      2 ^ (k * regs cnt) * (regs dst + 1) ≤ 2 ^ S →
      (∀ a b, a < idx + k → b < idx + k → regAt a = regAt b → a = b) →
      ∃ regs' : Fin H.numRegs → Nat,
        regs' dst = packRegs (regs cnt) (fun j : Fin k => regs (regAt (idx + j.1))) +
          2 ^ (k * regs cnt) * regs dst ∧
        (∀ r, r ≠ dst → r ≠ tmp1 → r ≠ tmp2 → (∀ j < k, r ≠ regAt (idx + j)) → regs' r = regs r) ∧
        Cfg.InSpace S (off + 15 * k, regs') ∧
        H.DetRunsTo n S (k * (10 * regs cnt + 5)) (off, regs) (off + 15 * k, regs') := by
  intro k
  induction k with
  | zero =>
    intro idx off n S regs _ hsp _ _ _
    exact ⟨regs, by simp [packRegs], fun _ _ _ _ _ => rfl, hsp, by simp; rfl⟩
  | succ k ih =>
    intro idx off n S regs hb hsp hlt hfit hreg_inj
    have hb1 : HasBlock H off (packRegsChain dst cnt tmp1 tmp2 regAt (idx + 1) k off) :=
      hb.append_left
    have hb2 : HasBlock H (off + 15 * k)
        (peelWordBlock (regAt idx) dst cnt tmp1 tmp2 (off + 15 * k) (off + 15 * (k + 1))) := by
      simpa [packRegsChain] using hb.append_right
    have hfit1 : 2 ^ (k * regs cnt) * (regs dst + 1) ≤ 2 ^ S := by
      have hle : 2 ^ (k * regs cnt) ≤ 2 ^ ((k + 1) * regs cnt) :=
        Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_right _ (by omega))
      exact le_trans (Nat.mul_le_mul_right _ hle) hfit
    obtain ⟨r1, hr1d, hr1o, hsp1, s1⟩ := ih (idx + 1) off n S regs hb1 hsp
      (fun j => by have := hlt j.succ; rwa [Fin.val_succ, show idx + (j.1 + 1) = idx + 1 + j.1 by omega] at this)
      hfit1 (fun a b ha hb => hreg_inj a b (by omega) (by omega))
    have hne := hreg_ne idx
    have hne_tail : ∀ j < k, regAt idx ≠ regAt (idx + 1 + j) := fun j _ heq => by
      have := hreg_inj idx (idx + 1 + j) (by omega) (by omega) heq; omega
    have hr1c : r1 cnt = regs cnt := hr1o cnt hcd hct1 hct2 (fun j _ => (hreg_ne _).2.1.symm)
    have hr1i : r1 (regAt idx) = regs (regAt idx) := hr1o (regAt idx) hne.1 hne.2.2.1 hne.2.2.2 hne_tail
    have hfit2 : 2 ^ r1 cnt * (r1 dst + 1) ≤ 2 ^ S := by
      rw [hr1c, hr1d]
      have hp_lt := packRegs_lt (regs cnt) (fun j : Fin k => regs (regAt (idx + 1 + j.1)))
        (fun j => by have := hlt j.succ; rwa [Fin.val_succ, show idx + (j.1 + 1) = idx + 1 + j.1 by omega] at this)
      have hle : packRegs (regs cnt) (fun j : Fin k => regs (regAt (idx + 1 + j.1))) +
          2 ^ (k * regs cnt) * regs dst + 1 ≤ 2 ^ (k * regs cnt) * (regs dst + 1) := by
        rw [Nat.mul_add, Nat.mul_one]; omega
      have hpow : 2 ^ regs cnt * (2 ^ (k * regs cnt) * (regs dst + 1)) = 2 ^ ((k + 1) * regs cnt) * (regs dst + 1) := by
        rw [← Nat.mul_assoc, nat_pow_mul_succ]
      exact le_trans (Nat.mul_le_mul_left _ hle) (by rw [hpow]; exact hfit)
    have s2 := peelWordBlock_spec (n := n) hne.1 hne.2.2.1 hne.2.2.2 hdt1 hdt2 ht12 hne.2.1.symm hcd hct1 hct2
      hb2 r1 hsp1 hfit2
    rw [hr1c, hr1i, hr1d, Nat.mod_eq_of_lt (by simpa using hlt ⟨0, Nat.zero_lt_succ _⟩)] at s2
    let r2 := updateReg (updateReg (updateReg (updateReg r1 tmp1 0) tmp2 0)
      (regAt idx) (regs (regAt idx) / 2 ^ regs cnt)) dst
      (2 ^ regs cnt * (packRegs (regs cnt) (fun j : Fin k => regs (regAt (idx + 1 + j.1))) +
        2 ^ (k * regs cnt) * regs dst) + regs (regAt idx))
    have hsp2 : Cfg.InSpace S (off + 15 * (k + 1), r2) := by
      refine inSpace_update (inSpace_update (inSpace_update (inSpace_update hsp1 (Nat.two_pow_pos S))
        (Nat.two_pow_pos S)) (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (hsp (regAt idx)))) ?_
      have h0 : regs (regAt idx) < 2 ^ regs cnt := by simpa using hlt ⟨0, Nat.zero_lt_succ _⟩
      rw [hr1c, hr1d] at hfit2
      rw [Nat.mul_add, Nat.mul_one] at hfit2; omega
    refine ⟨r2, ?_, ?_, hsp2, ?_⟩
    · dsimp [r2]; rw [updateReg_same]; simp only [packRegs, Nat.add_zero]
      have htail : (fun i : Fin k => regs (regAt (idx + i.succ.1))) =
          (fun j : Fin k => regs (regAt (idx + 1 + j.1))) := by
        funext j; simp only [Fin.val_succ]; congr 2; omega
      rw [htail]
      have hpow : 2 ^ regs cnt * 2 ^ (k * regs cnt) = 2 ^ ((k + 1) * regs cnt) :=
        (nat_pow_mul_succ k (regs cnt)).symm
      have : 2 ^ regs cnt * (packRegs (regs cnt) (fun j : Fin k => regs (regAt (idx + 1 + j.1))) +
          2 ^ (k * regs cnt) * regs dst) =
          2 ^ regs cnt * packRegs (regs cnt) (fun j : Fin k => regs (regAt (idx + 1 + j.1))) +
          2 ^ ((k + 1) * regs cnt) * regs dst := by rw [Nat.mul_add, ← Nat.mul_assoc, hpow]
      omega
    · intro r hrd hrt1 hrt2 hro
      dsimp [r2]
      rw [updateReg_ne _ hrd, updateReg_ne _ (by simpa using hro 0 (by omega)),
        updateReg_ne _ hrt2, updateReg_ne _ hrt1]
      exact hr1o r hrd hrt1 hrt2 (fun j hj => by
        rw [show idx + 1 + j = idx + (j + 1) by omega]; exact hro (j + 1) (by omega))
    · have htr := s1.trans s2
      rwa [show k * (10 * regs cnt + 5) + (10 * regs cnt + 5) = (k + 1) * (10 * regs cnt + 5) by
        rw [Nat.add_mul, Nat.one_mul]] at htr

/-- Recursive chain checking `∀ j < k, regAt (idx + j) < 2 ^ bnd`. -/
def checkRegsPow2Chain {R : Nat} (bnd tmp cnt : Fin R) (regAt : Nat → Fin R) :
    Nat → Nat → Nat → Nat → List (Instr R)
  | _, 0, _, _ => []
  | idx, k + 1, off, qFail =>
    checkLtPow2Block (regAt idx) bnd tmp cnt off (off + 6) qFail ++
    checkRegsPow2Chain bnd tmp cnt regAt (idx + 1) k (off + 6) qFail

/-- Length of `checkRegsPow2Chain` is `6 * k`. -/
@[simp] theorem checkRegsPow2Chain_length {R : Nat} (bnd tmp cnt : Fin R) (regAt : Nat → Fin R)
    (idx k off qFail : Nat) : (checkRegsPow2Chain bnd tmp cnt regAt idx k off qFail).length = 6 * k := by
  induction k generalizing idx off with
  | zero => simp [checkRegsPow2Chain]
  | succ k ih => simp [checkRegsPow2Chain, checkLtPow2Block, ih]; omega

/-- `checkRegsPow2Chain` is deterministic and performs no input reads. -/
theorem checkRegsPow2Chain_det_noInput {R : Nat} (bnd tmp cnt : Fin R) (regAt : Nat → Fin R)
    (idx k off qFail : Nat) :
    ∀ ins ∈ checkRegsPow2Chain bnd tmp cnt regAt idx k off qFail,
      ((∀ q₀ q₁, ins ≠ .branchExist q₀ q₁) ∧ (∀ q₀ q₁, ins ≠ .branchUniv q₀ q₁)) ∧
      (∀ i exp oob, ins ≠ .checkInputBit i exp oob) := by
  induction k generalizing idx off with
  | zero => intro ins h; cases h
  | succ k ih =>
    intro ins h
    rcases List.mem_append.mp h with h1 | h2
    · simp only [checkLtPow2Block, List.mem_cons, List.not_mem_nil, or_false] at h1
      rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl <;>
        dni
    · exact ih (idx + 1) (off + 6) ins h2

/-- Specification of `checkRegsPow2Chain`: reaches `off + 6 * k` iff all `k` slots are `< 2 ^ regs bnd`. -/
theorem checkRegsPow2Chain_spec {H : RuzzoATM} {bnd tmp cnt : Fin H.numRegs}
    {regAt : Nat → Fin H.numRegs} (hbt : bnd ≠ tmp) (hbc : bnd ≠ cnt) (htc : tmp ≠ cnt)
    (hreg_ne : ∀ a, regAt a ≠ tmp ∧ regAt a ≠ cnt) :
    ∀ (k idx off qFail n S : Nat) (regs : Fin H.numRegs → Nat),
      HasBlock H off (checkRegsPow2Chain bnd tmp cnt regAt idx k off qFail) →
      Cfg.InSpace S (off, regs) →
      ∃ (t : Nat) (u : Nat), t ≤ k * (3 * regs bnd + 4) ∧ u < 2 ^ S ∧
        let r' := updateReg (updateReg regs tmp u) cnt (if k = 0 then regs cnt else 0)
        H.DetRunsTo n S t (off, regs)
          (if ∀ j < k, regs (regAt (idx + j)) < 2 ^ regs bnd then off + 6 * k else qFail, r') := by
  intro k
  induction k with
  | zero =>
    intro idx off qFail n S regs _ hsp
    refine ⟨0, regs tmp, by omega, hsp tmp, ?_⟩
    simp [updateReg_self]; rfl
  | succ k ih =>
    intro idx off qFail n S regs hb hsp
    have hb1 : HasBlock H off (checkLtPow2Block (regAt idx) bnd tmp cnt off (off + 6) qFail) :=
      hb.append_left
    have hb2 : HasBlock H (off + 6) (checkRegsPow2Chain bnd tmp cnt regAt (idx + 1) k (off + 6) qFail) := by
      simpa [checkRegsPow2Chain, checkLtPow2Block] using hb.append_right
    have s1 := checkLtPow2Block_spec (n := n) hbt htc hb1 regs hsp
    let u0 := regs (regAt idx) / 2 ^ regs bnd
    have hu0 : u0 < 2 ^ S := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (hsp (regAt idx))
    let r1 := updateReg (updateReg regs tmp u0) cnt 0
    have hsp1 : Cfg.InSpace S (off + 6, r1) := inSpace_update (inSpace_update hsp hu0) (Nat.two_pow_pos S)
    by_cases h0 : regs (regAt idx) < 2 ^ regs bnd
    · simp only [h0, ↓reduceIte] at s1
      obtain ⟨t2, u2, ht2, hu2, s2⟩ := ih (idx + 1) (off + 6) qFail n S r1 hb2 hsp1
      have hr1b : r1 bnd = regs bnd := by dsimp [r1]; rw [updateReg_ne _ hbc, updateReg_ne _ hbt]
      have hr1s : ∀ j, r1 (regAt j) = regs (regAt j) := fun j => by
        dsimp [r1]; rw [updateReg_ne _ (hreg_ne j).2, updateReg_ne _ (hreg_ne j).1]
      simp only [hr1b, hr1s] at ht2 s2
      have hiff : (∀ j < k + 1, regs (regAt (idx + j)) < 2 ^ regs bnd) ↔
          (∀ j < k, regs (regAt (idx + 1 + j)) < 2 ^ regs bnd) := by
        constructor
        · intro h j hj; rw [show idx + 1 + j = idx + (j + 1) by omega]; exact h (j + 1) (by omega)
        · intro h j hj; cases j with
          | zero => simpa using h0
          | succ j => rw [show idx + (j + 1) = idx + 1 + j by omega]; exact h j (by omega)
      have htr := s1.trans s2
      have hpc : (if ∀ j < k, regs (regAt (idx + 1 + j)) < 2 ^ regs bnd then off + 6 + 6 * k else qFail) =
          (if ∀ j < k + 1, regs (regAt (idx + j)) < 2 ^ regs bnd then off + 6 * (k + 1) else qFail) := by
        simp only [hiff, show off + 6 + 6 * k = off + 6 * (k + 1) by omega]
      have hrfin : updateReg (updateReg r1 tmp u2) cnt (if k = 0 then r1 cnt else 0) =
          updateReg (updateReg regs tmp u2) cnt 0 := by
        have hrc : r1 cnt = 0 := by dsimp [r1]; rw [updateReg_same]
        rw [hrc, show (if k = 0 then 0 else 0) = 0 by split_ifs <;> rfl]
        dsimp [r1]
        rw [updateReg_comm (updateReg regs tmp u0) htc.symm, updateReg_overwrite,
          updateReg_overwrite]
      rw [hpc, hrfin] at htr
      refine ⟨3 * regs bnd + 4 + t2, u2, ?_, hu2, by simpa using htr⟩
      rw [Nat.add_mul, Nat.one_mul]; omega
    · simp only [h0, ↓reduceIte] at s1
      have hnot : ¬ ∀ j < k + 1, regs (regAt (idx + j)) < 2 ^ regs bnd := fun h => h0 (by simpa using h 0 (by omega))
      refine ⟨3 * regs bnd + 4, u0, ?_, hu0, ?_⟩
      · have : 3 * regs bnd + 4 ≤ (k + 1) * (3 * regs bnd + 4) := Nat.le_mul_of_pos_left _ (by omega)
        omega
      · simp only [hnot, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]; exact s1

/-- Recursive chain checking `∀ j < k, regAt (idx + j) = 0` (`k` instructions). -/
def checkZeroChain {R : Nat} (regAt : Nat → Fin R) : Nat → Nat → Nat → Nat → List (Instr R)
  | _, 0, _, _ => []
  | idx, k + 1, off, qFail =>
    .branchZero (regAt idx) (off + 1) qFail :: checkZeroChain regAt (idx + 1) k (off + 1) qFail

/-- Length of `checkZeroChain` is `k`. -/
@[simp] theorem checkZeroChain_length {R : Nat} (regAt : Nat → Fin R) (idx k off qFail : Nat) :
    (checkZeroChain regAt idx k off qFail).length = k := by
  induction k generalizing idx off with
  | zero => simp [checkZeroChain]
  | succ k ih => simp [checkZeroChain, ih]

/-- `checkZeroChain` is deterministic and performs no input reads. -/
theorem checkZeroChain_det_noInput {R : Nat} (regAt : Nat → Fin R) (idx k off qFail : Nat) :
    ∀ ins ∈ checkZeroChain regAt idx k off qFail,
      ((∀ q₀ q₁, ins ≠ .branchExist q₀ q₁) ∧ (∀ q₀ q₁, ins ≠ .branchUniv q₀ q₁)) ∧
      (∀ i exp oob, ins ≠ .checkInputBit i exp oob) := by
  induction k generalizing idx off with
  | zero => intro ins h; cases h
  | succ k ih =>
    intro ins h
    rcases List.mem_cons.mp h with rfl | h2
    · dni
    · exact ih (idx + 1) (off + 1) ins h2

/-- Specification of `checkZeroChain`: reaches `off + k` iff all `k` slots equal `0`. -/
theorem checkZeroChain_spec {H : RuzzoATM} {regAt : Nat → Fin H.numRegs} :
    ∀ (k idx off qFail n S : Nat) (regs : Fin H.numRegs → Nat),
      HasBlock H off (checkZeroChain regAt idx k off qFail) →
      Cfg.InSpace S (off, regs) →
      ∃ t ≤ k, H.DetRunsTo n S t (off, regs)
        (if ∀ j < k, regs (regAt (idx + j)) = 0 then off + k else qFail, regs) := by
  intro k
  induction k with
  | zero => intro idx off qFail n S regs _ _; exact ⟨0, by omega, by simp; rfl⟩
  | succ k ih =>
    intro idx off qFail n S regs hb hsp
    have p0 : H.prog[off + 0]? = some (.branchZero (regAt idx) (off + 1) qFail) := hb 0 (by simp)
    have hb2 : HasBlock H (off + 1) (checkZeroChain regAt (idx + 1) k (off + 1) qFail) := fun i hi => by
      have hi' : 1 + i < (checkZeroChain regAt idx (k + 1) off qFail).length := by simp at hi ⊢; omega
      rw [Nat.add_assoc, hb (1 + i) hi']; congr 1
      have : (checkZeroChain regAt idx (k + 1) off qFail)[1 + i]'hi' =
          (checkZeroChain regAt (idx + 1) k (off + 1) qFail)[i]'hi := by
        simp [checkZeroChain, Nat.add_comm]
      exact this
    by_cases h0 : regs (regAt idx) = 0
    · have s0 : H.DetRunsTo n S 1 (off, regs) (off + 1, regs) :=
        RuzzoATM.DetRunsTo.single hsp
          (by simpa [Nat.add_zero, h0] using H.stepNext_branchZero (n := n) (regs := regs) p0)
      obtain ⟨t2, ht2, s2⟩ := ih (idx + 1) (off + 1) qFail n S regs hb2 (inSpace_pc hsp)
      have hiff : (∀ j < k + 1, regs (regAt (idx + j)) = 0) ↔ (∀ j < k, regs (regAt (idx + 1 + j)) = 0) := by
        constructor
        · intro h j hj; rw [show idx + 1 + j = idx + (j + 1) by omega]; exact h (j + 1) (by omega)
        · intro h j hj; cases j with
          | zero => simpa using h0
          | succ j => rw [show idx + (j + 1) = idx + 1 + j by omega]; exact h j (by omega)
      refine ⟨1 + t2, by omega, ?_⟩
      have htr := s0.trans s2
      rwa [show (if ∀ j < k, regs (regAt (idx + 1 + j)) = 0 then off + 1 + k else qFail) =
          (if ∀ j < k + 1, regs (regAt (idx + j)) = 0 then off + (k + 1) else qFail) by
        simp only [hiff, show off + 1 + k = off + (k + 1) by omega]] at htr
    · have hnot : ¬ ∀ j < k + 1, regs (regAt (idx + j)) = 0 := fun h => h0 (by simpa using h 0 (by omega))
      refine ⟨1, by omega, ?_⟩
      simp only [hnot, ↓reduceIte]
      exact RuzzoATM.DetRunsTo.single hsp
        (by simpa [Nat.add_zero, h0] using H.stepNext_branchZero (n := n) (regs := regs) p0)

/-- Recursive chain zeroing `k` slots `regAt (idx + j)` (`k` instructions). -/
def zeroRegsChain {R : Nat} (regAt : Nat → Fin R) : Nat → Nat → Nat → List (Instr R)
  | _, 0, _ => []
  | idx, k + 1, off => .setConst (regAt idx) 0 (off + 1) :: zeroRegsChain regAt (idx + 1) k (off + 1)

/-- Length of `zeroRegsChain` is `k`. -/
@[simp] theorem zeroRegsChain_length {R : Nat} (regAt : Nat → Fin R) (idx k off : Nat) :
    (zeroRegsChain regAt idx k off).length = k := by
  induction k generalizing idx off with
  | zero => simp [zeroRegsChain]
  | succ k ih => simp [zeroRegsChain, ih]

/-- `zeroRegsChain` is deterministic and performs no input reads. -/
theorem zeroRegsChain_det_noInput {R : Nat} (regAt : Nat → Fin R) (idx k off : Nat) :
    ∀ ins ∈ zeroRegsChain regAt idx k off,
      ((∀ q₀ q₁, ins ≠ .branchExist q₀ q₁) ∧ (∀ q₀ q₁, ins ≠ .branchUniv q₀ q₁)) ∧
      (∀ i exp oob, ins ≠ .checkInputBit i exp oob) := by
  induction k generalizing idx off with
  | zero => intro ins h; cases h
  | succ k ih =>
    intro ins h
    rcases List.mem_cons.mp h with rfl | h2
    · dni
    · exact ih (idx + 1) (off + 1) ins h2

/-- Specification of `zeroRegsChain`: sets `regAt (idx + j) := 0` for all `j < k` in `k` steps. -/
theorem zeroRegsChain_spec {H : RuzzoATM} {regAt : Nat → Fin H.numRegs} :
    ∀ (k idx off n S : Nat) (regs : Fin H.numRegs → Nat),
      HasBlock H off (zeroRegsChain regAt idx k off) →
      Cfg.InSpace S (off, regs) →
      (∀ a b, a < idx + k → b < idx + k → regAt a = regAt b → a = b) →
      ∃ regs' : Fin H.numRegs → Nat,
        (∀ j < k, regs' (regAt (idx + j)) = 0) ∧
        (∀ r, (∀ j < k, r ≠ regAt (idx + j)) → regs' r = regs r) ∧
        Cfg.InSpace S (off + k, regs') ∧
        H.DetRunsTo n S k (off, regs) (off + k, regs') := by
  intro k
  induction k with
  | zero => intro idx off n S regs _ hsp _; exact ⟨regs, fun _ h => by omega, fun _ _ => rfl, hsp, by simp; rfl⟩
  | succ k ih =>
    intro idx off n S regs hb hsp hreg_inj
    have p0 : H.prog[off + 0]? = some (.setConst (regAt idx) 0 (off + 1)) := hb 0 (by simp)
    have hb2 : HasBlock H (off + 1) (zeroRegsChain regAt (idx + 1) k (off + 1)) := fun i hi => by
      have hi' : 1 + i < (zeroRegsChain regAt idx (k + 1) off).length := by simp at hi ⊢; omega
      rw [Nat.add_assoc, hb (1 + i) hi']; congr 1
      have : (zeroRegsChain regAt idx (k + 1) off)[1 + i]'hi' =
          (zeroRegsChain regAt (idx + 1) k (off + 1))[i]'hi := by
        simp [zeroRegsChain, Nat.add_comm]
      exact this
    let r1 := updateReg regs (regAt idx) 0
    have s0 : H.DetRunsTo n S 1 (off, regs) (off + 1, r1) :=
      RuzzoATM.DetRunsTo.single hsp (by simpa [Nat.add_zero] using H.stepNext_setConst (n := n) (regs := regs) p0)
    have hsp1 : Cfg.InSpace S (off + 1, r1) := inSpace_update hsp (Nat.two_pow_pos S)
    obtain ⟨regs', hz', ho', hsp', s2⟩ := ih (idx + 1) (off + 1) n S r1 hb2 hsp1
      (fun a b ha hb => hreg_inj a b (by omega) (by omega))
    refine ⟨regs', ?_, ?_, by rwa [show off + 1 + k = off + (k + 1) by omega] at hsp', ?_⟩
    · intro j hj; cases j with
      | zero =>
        rw [Nat.add_zero, ho' (regAt idx) (fun j' _ heq => by
          have := hreg_inj idx (idx + 1 + j') (by omega) (by omega) heq; omega)]
        dsimp [r1]; rw [updateReg_same]
      | succ j => rw [show idx + (j + 1) = idx + 1 + j by omega]; exact hz' j (by omega)
    · intro r hro
      rw [ho' r (fun j hj => by rw [show idx + 1 + j = idx + (j + 1) by omega]; exact hro (j + 1) (by omega))]
      dsimp [r1]; rw [updateReg_ne _ (by simpa using hro 0 (by omega))]
    · have htr := s0.trans s2
      rwa [show 1 + k = k + 1 by omega, show off + 1 + k = off + (k + 1) by omega] at htr

/-- Recursive PC dispatch chain: jumps to `offTab + stride * (regs tmp)` if `regs tmp < k`, else `qOob`. -/
def pcDispChain {R : Nat} (tmp : Fin R) (stride : Nat) : Nat → Nat → Nat → Nat → List (Instr R)
  | 0, _, _, qOob => [.goto qOob]
  | k + 1, off, offTab, qOob =>
    [.branchZero tmp offTab (off + 1), .dec tmp (off + 2)] ++
    pcDispChain tmp stride k (off + 2) (offTab + stride) qOob

/-- Length of `pcDispChain` is `2 * k + 1`. -/
@[simp] theorem pcDispChain_length {R : Nat} (tmp : Fin R) (stride k off offTab qOob : Nat) :
    (pcDispChain tmp stride k off offTab qOob).length = 2 * k + 1 := by
  induction k generalizing off offTab with
  | zero => simp [pcDispChain]
  | succ k ih => simp [pcDispChain, ih]; omega

/-- `pcDispChain` is deterministic and performs no input reads. -/
theorem pcDispChain_det_noInput {R : Nat} (tmp : Fin R) (stride k off offTab qOob : Nat) :
    ∀ ins ∈ pcDispChain tmp stride k off offTab qOob,
      ((∀ q₀ q₁, ins ≠ .branchExist q₀ q₁) ∧ (∀ q₀ q₁, ins ≠ .branchUniv q₀ q₁)) ∧
      (∀ i exp oob, ins ≠ .checkInputBit i exp oob) := by
  induction k generalizing off offTab with
  | zero =>
    intro ins h; simp [pcDispChain] at h; subst h
    dni
  | succ k ih =>
    intro ins h
    rcases List.mem_append.mp h with h1 | h2
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
      rcases h1 with rfl | rfl <;> dni
    · exact ih (off + 2) (offTab + stride) ins h2

/-- Specification of `pcDispChain`: dispatches `regs tmp` in `≤ 2 * k + 1` steps. -/
theorem pcDispChain_spec {H : RuzzoATM} {tmp : Fin H.numRegs} {stride : Nat} :
    ∀ (k off offTab qOob n S : Nat) (regs : Fin H.numRegs → Nat),
      HasBlock H off (pcDispChain tmp stride k off offTab qOob) →
      Cfg.InSpace S (off, regs) →
      ∃ t ≤ 2 * k + 1, H.DetRunsTo n S t (off, regs)
        (if regs tmp < k then offTab + stride * regs tmp else qOob,
         updateReg regs tmp (regs tmp - k)) := by
  intro k
  induction k with
  | zero =>
    intro off offTab qOob n S regs hb hsp
    have p0 : H.prog[off + 0]? = some (.goto qOob) := hb 0 (by simp)
    refine ⟨1, by omega, ?_⟩
    simpa [Nat.add_zero, updateReg_self] using
      RuzzoATM.DetRunsTo.single hsp (H.stepNext_goto (n := n) (regs := regs) p0)
  | succ k ih =>
    intro off offTab qOob n S regs hb hsp
    have p0 : H.prog[off + 0]? = some (.branchZero tmp offTab (off + 1)) := hb 0 (by simp)
    have p1 : H.prog[off + 1]? = some (.dec tmp (off + 2)) := hb 1 (by simp)
    have hb2 : HasBlock H (off + 2) (pcDispChain tmp stride k (off + 2) (offTab + stride) qOob) := fun i hi => by
      have hi' : 2 + i < (pcDispChain tmp stride (k + 1) off offTab qOob).length := by simp at hi ⊢; omega
      rw [Nat.add_assoc, hb (2 + i) hi']; congr 1
      have : (pcDispChain tmp stride (k + 1) off offTab qOob)[2 + i]'hi' =
          (pcDispChain tmp stride k (off + 2) (offTab + stride) qOob)[i]'hi := by
        simp [pcDispChain, Nat.add_comm]
      exact this
    cases hv : regs tmp with
    | zero =>
      refine ⟨1, by omega, ?_⟩
      have s0 : H.DetRunsTo n S 1 (off, regs) (offTab, regs) :=
        RuzzoATM.DetRunsTo.single hsp
          (by simpa [Nat.add_zero, hv] using H.stepNext_branchZero (n := n) (regs := regs) p0)
      have hfin : updateReg regs tmp 0 = regs := by rw [← hv, updateReg_self]
      simpa [hfin] using s0
    | succ v =>
      have s0 : H.DetRunsTo n S 1 (off, regs) (off + 1, regs) :=
        RuzzoATM.DetRunsTo.single hsp
          (by simpa [Nat.add_zero, hv] using H.stepNext_branchZero (n := n) (regs := regs) p0)
      let r1 := updateReg regs tmp v
      have s1 : H.DetRunsTo n S 1 (off + 1, regs) (off + 2, r1) :=
        RuzzoATM.DetRunsTo.single (inSpace_pc hsp) (by simpa [hv] using H.stepNext_dec (n := n) (regs := regs) p1)
      have hsp1 : Cfg.InSpace S (off + 2, r1) := inSpace_update hsp (by have hlt : regs tmp < 2 ^ S := hsp tmp; omega)
      obtain ⟨t2, ht2, s2⟩ := ih (off + 2) (offTab + stride) qOob n S r1 hb2 hsp1
      have hr1 : r1 tmp = v := updateReg_same _ _ _
      rw [hr1] at s2
      have htr := (s0.trans s1).trans s2
      refine ⟨1 + 1 + t2, by omega, ?_⟩
      have hpc : (if v < k then offTab + stride + stride * v else qOob) =
          (if v + 1 < k + 1 then offTab + stride * (v + 1) else qOob) := by
        by_cases hvk : v < k
        · simp only [hvk, show v + 1 < k + 1 by omega, ↓reduceIte, Nat.mul_add, Nat.mul_one]; omega
        · simp only [hvk, show ¬ (v + 1 < k + 1) by omega, ↓reduceIte]
      have hru : updateReg r1 tmp (v - k) = updateReg regs tmp (v + 1 - (k + 1)) := by
        dsimp [r1]; rw [updateReg_overwrite]; congr 1; omega
      rwa [hpc, hru] at htr

/-! ## Section 5: Uniformity Kinds and Uniform / Non-Uniform `NC^k` Classes -/

/-- Ruzzo's four circuit uniformity notions (`U_E`, `U_D`, `U_E^*`, `U_BC`). -/
inductive UniformityKind where
  | uE
  | uD
  | uEStar
  | uBC
deriving DecidableEq, Repr

/-- Predicate asserting that circuit family `F` satisfies Ruzzo uniformity `u` at size `Z` and depth `T`. -/
def IsUniformOfKind (u : UniformityKind) (F : CircuitFamily) (Z T : Nat → Nat) : Prop :=
  match u with
  | .uE => IsUEUniform F Z
  | .uD => IsUDUniform F Z
  | .uEStar => IsUEStarUniform F Z T
  | .uBC => IsUBCUniform F Z

/-- Language `L` computed by a `u`-uniform circuit family of size `≤ Z(n)` and depth `≤ T(n)`. -/
def InUniformSizeDepth (u : UniformityKind) (Z T : Nat → Nat) (L : Word → Bool) : Prop :=
  ∃ F : CircuitFamily,
    (∀ x : Word, (F x.length).eval (wordToVec x) = L x) ∧
    (∀ n, (F n).size ≤ Z n) ∧
    (∀ n, (F n).depth ≤ T n) ∧
    IsUniformOfKind u F Z T

/-- Uniform `NC^k` (`u-NC^k`): polynomial size `2^{O(log n)}` and depth `O((log n)^k)` under uniformity `u`. -/
def InUniformNCk (u : UniformityKind) (k : Nat) (L : Word → Bool) : Prop :=
  ∃ (cZ dZ cT dT : Nat),
    InUniformSizeDepth u
      (fun n => 2 ^ (cZ * bitWidth n + dZ))
      (fun n => cT * (bitWidth n) ^ k + dT) L

/-- Uniform `NC` (`u-NC = ⋃_{k ≥ 1} u-NC^k`). -/
def InUniformNC (u : UniformityKind) (L : Word → Bool) : Prop :=
  ∃ k ≥ 1, InUniformNCk u k L

/-- Non-uniform `NC^k` (no uniformity constraint on the circuit family). -/
def InNonUniformNCk (k : Nat) (L : Word → Bool) : Prop :=
  ∃ (F : CircuitFamily) (cZ dZ cT dT : Nat),
    (∀ x : Word, (F x.length).eval (wordToVec x) = L x) ∧
    (∀ n, (F n).size ≤ 2 ^ (cZ * bitWidth n + dZ)) ∧
    (∀ n, (F n).depth ≤ cT * (bitWidth n) ^ k + dT)

/-- Non-uniform `NC` (`⋃_{k ≥ 1} NonUniformNC^k`). -/
def InNonUniformNC (L : Word → Bool) : Prop :=
  ∃ k ≥ 1, InNonUniformNCk k L

/-- Every uniform `NC^k` language lies in non-uniform `NC^k`. -/
theorem inUniformNCk_subset_nonUniform {u : UniformityKind} {k : Nat} {L : Word → Bool}
    (h : InUniformNCk u k L) : InNonUniformNCk k L := by
  obtain ⟨cZ, dZ, cT, dT, F, hev, hsz, hdp, _⟩ := h
  exact ⟨F, cZ, dZ, cT, dT, hev, hsz, hdp⟩

end PNP.Ruzzo81UniformNCCharacterizationTheorem
