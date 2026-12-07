/-
Copyright (c) 2026 Josh Liebow-Feeser.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Josh Liebow-Feeser
-/
import Mathlib.Data.Nat.Log
import PNP.Ruzzo81UniformCircuitCore
import PNP.Ruzzo81CircuitATMSimulationCore
import PNP.Ruzzo81UniformNCCharacterizationTheorem

/-!
# Ruzzo (1981) Extended-Connection Machine Gadgets and Query Subroutines (`PNP.Ruzzo81AtlasHelpers`)

Helper definitions, deterministic instruction blocks, `Reach` combinators, and phase
verification lemmas (`runParam`, `runRoute`, `runUnpack`, `runGK`) supporting the
`U_E`-uniformity proof for `atmCircuitFamily` in `PNP.UniformCircuitComplexityRuzzo81Atlas`.
-/

set_option autoImplicit false

namespace PNP.Ruzzo81AtlasHelpers

open PNP.Ruzzo81UniformCircuitCore
open PNP.Ruzzo81CircuitATMSimulationCore
open PNP.Ruzzo81UniformNCCharacterizationTheorem
private theorem nat_add_mul_lt {a A b B : Nat} (ha : a < A) (hb : b < B) : a + A * b < A * B := by
  have h1 : a + A * b < A * (b + 1) := by
    rw [Nat.mul_add, Nat.mul_one, Nat.add_comm (A * b) A]; exact Nat.add_lt_add_right ha _
  exact Nat.lt_of_lt_of_le h1 (Nat.mul_le_mul_left A hb)
private theorem nat_mul_linear_le {t R c₁ c₂ W L : Nat}
    (ht : t ≤ R * (c₁ * W + c₂)) (hWL : W ≤ L) :
    t ≤ c₁ * R * L + c₂ * R := by
  have h1 : R * (c₁ * W + c₂) ≤ R * (c₁ * L + c₂) :=
    Nat.mul_le_mul_left R (Nat.add_le_add_right (Nat.mul_le_mul_left c₁ hWL) c₂)
  have h2 : R * (c₁ * L + c₂) = c₁ * R * L + c₂ * R := by
    rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm R c₁, Nat.mul_comm R c₂]
  exact Nat.le_trans ht (h2 ▸ h1)
private theorem nat_mul_add_mul (a R c L : Nat) : (a * R + c) * L = a * R * L + c * L :=
  Nat.add_mul (a * R) c L
private theorem nat_pow_mul_succ_le {a x y S : Nat} (hx : x < 2 ^ y) (hxy : a + y ≤ S) :
    2 ^ a * (x + 1) ≤ 2 ^ S := by
  have h1 := Nat.mul_le_mul_left (2 ^ a) hx
  rw [← Nat.pow_add] at h1
  exact Nat.le_trans h1 (Nat.pow_le_pow_right Nat.zero_lt_two hxy)
private theorem updateReg_comm {R : Nat} (r : Fin R → Nat) {a b : Fin R} (hab : a ≠ b) (va vb : Nat) :
    updateReg (updateReg r a va) b vb = updateReg (updateReg r b vb) a va := by
  funext i; by_cases h1 : i = a <;> by_cases h2 : i = b <;> simp [updateReg, h1, h2, hab, hab.symm]
private abbrev p2 {k : Nat} : 0 < 2 ^ k := Nat.two_pow_pos k
private abbrev z0 {k : Nat} : 0 ≤ k := Nat.zero_le k
private theorem p2l {a b : Nat} (h : a ≤ b) : 2 ^ a ≤ 2 ^ b := Nat.pow_le_pow_right Nat.zero_lt_two h
private abbrev dc {p : Prop} [Decidable p] (h : decide p = true := by rfl) : p := of_decide_eq_true h

private def remapZeroInstr : Instr 0 → Instr 1
  | .accept => .accept
  | .reject => .reject
  | .branchExist q₀ q₁ => .branchExist q₀ q₁
  | .branchUniv q₀ q₁ => .branchUniv q₀ q₁
  | .goto q => .goto q
  | .checkInputBit r _ _ | .branchZero r _ _ | .branchOdd r _ _ | .setConst r _ _
  | .copy r _ _ | .loadLen r _ | .shlBit r _ _ | .shr r _ | .inc r _ | .dec r _ =>
    Fin.elim0 r

private def remapZeroProg (M : RuzzoATM) (h0 : M.numRegs = 0) : List (Instr 1) :=
  (h0 ▸ M.prog).map remapZeroInstr

/-- Pad a `RuzzoATM` to guarantee at least one register (`0 < numRegs`) while preserving semantics. -/
def padPosRegs (M : RuzzoATM) : RuzzoATM :=
  if 0 < M.numRegs then M
  else if h0 : M.numRegs = 0 then ⟨1, remapZeroProg M h0⟩
  else M

/-- `padPosRegs M` always has strictly positive register count. -/
theorem padPosRegs_pos (M : RuzzoATM) : 0 < (padPosRegs M).numRegs := by
  unfold padPosRegs
  by_cases hR : 0 < M.numRegs
  · simp [hR]
  · simp [Nat.eq_zero_of_not_pos hR]

/-- `padPosRegs M` preserves `DecidesIn T S L` verbatim. -/
theorem padPosRegs_decidesIn {M : RuzzoATM} {T S : Nat → Nat} {L : Word → Bool}
    (h : M.DecidesIn T S L) : (padPosRegs M).DecidesIn T S L := by
  unfold padPosRegs; split_ifs with hR h0
  · exact h
  · rcases M with ⟨numRegs, prog⟩; dsimp only at h0 h; subst h0
    let M' : RuzzoATM := ⟨1, prog.map remapZeroInstr⟩
    have hsim : ∀ (fuel : Nat) (x : Word) (pc : Nat) (r : Fin 0 → Nat) (r' : Fin 1 → Nat),
        (M'.HaltsIn x fuel (pc, r') ↔ (⟨0, prog⟩ : RuzzoATM).HaltsIn x fuel (pc, r)) ∧
        (M'.SpaceBoundedRun x (S x.length) fuel (pc, r') ↔
          (r' 0 < 2 ^ S x.length ∧ (⟨0, prog⟩ : RuzzoATM).SpaceBoundedRun x (S x.length) fuel (pc, r))) ∧
        M'.eval x fuel (pc, r') = (⟨0, prog⟩ : RuzzoATM).eval x fuel (pc, r) := by
      intro fuel; induction fuel with
      | zero =>
        intro x pc r r'
        refine ⟨Iff.rfl, ⟨fun hh => ⟨hh 0, fun i => Fin.elim0 i⟩,
          fun hh i => (Subsingleton.elim i 0 ▸ hh.1 : r' i < 2 ^ S x.length)⟩, rfl⟩
      | succ fuel ih =>
        intro x pc r r'
        have hget : M'.prog[pc]? = (prog[pc]?).map remapZeroInstr := by simp [M']
        have hsp_eq : (Cfg.InSpace (S x.length) (pc, r')) ↔ r' 0 < 2 ^ S x.length :=
          ⟨fun hh => hh 0, fun hh i => Subsingleton.elim i 0 ▸ hh⟩
        have hsp_M : Cfg.InSpace (S x.length) (pc, r) := fun i => Fin.elim0 i
        unfold RuzzoATM.HaltsIn RuzzoATM.SpaceBoundedRun RuzzoATM.eval RuzzoATM.stepNext
        dsimp only; rw [hget]; cases hM : prog[pc]? with
        | none => simp [hsp_eq, hsp_M]
        | some ins =>
          cases ins with
          | accept | reject => simp [remapZeroInstr, hsp_eq, hsp_M]
          | branchExist q₀ q₁ | branchUniv q₀ q₁ =>
            simp only [Option.map_some, remapZeroInstr]
            have h1 := ih x q₀ r r'; have h2 := ih x q₁ r r'
            exact ⟨and_congr h1.1 h2.1,
              ⟨fun ⟨hr, ha, hb⟩ => ⟨hsp_eq.mp hr, hsp_M, (h1.2.1.mp ha).2, (h2.2.1.mp hb).2⟩,
               fun ⟨hr, _, ha, hb⟩ => ⟨hsp_eq.mpr hr, h1.2.1.mpr ⟨hr, ha⟩, h2.2.1.mpr ⟨hr, hb⟩⟩⟩,
              by rw [h1.2.2, h2.2.2]⟩
          | goto q =>
            simp only [Option.map_some, remapZeroInstr]; have h1 := ih x q r r'
            exact ⟨h1.1, ⟨fun ⟨hr, ha⟩ => ⟨hsp_eq.mp hr, hsp_M, (h1.2.1.mp ha).2⟩,
              fun ⟨hr, _, ha⟩ => ⟨hsp_eq.mpr hr, h1.2.1.mpr ⟨hr, ha⟩⟩⟩, h1.2.2⟩
          | checkInputBit i _ _ | branchZero i _ _ | branchOdd i _ _ | setConst i _ _
          | copy i _ _ | loadLen i _ | shlBit i _ _ | shr i _ | inc i _ | dec i _ => exact Fin.elim0 i
    intro x; obtain ⟨hh, hsb, hev⟩ := h x
    have hs := hsim (T x.length) x 0 (initWordCfg 0).2 (initWordCfg 1).2
    exact ⟨hs.1.mpr hh, hs.2.1.mpr ⟨Nat.two_pow_pos _, hsb⟩, hs.2.2.trans hev⟩
  · exact absurd (Nat.eq_zero_of_not_pos hR) h0

/-! ## Section 1: `U_E`-Uniformity of `atmCircuit` (Theorem 1b) -/

/-- Generalize the time and space envelope of a `BoundSubroutine` along linear upper bounds. -/
def BoundSubroutine.monoBounds {T₁ T₂ S₁ S₂ f : Nat → Nat} (sub : BoundSubroutine T₁ S₁ f)
    {aT bT aS bS : Nat} (hT : ∀ n, T₁ n ≤ aT * T₂ n + bT) (hS : ∀ n, S₁ n ≤ aS * S₂ n + bS) :
    BoundSubroutine T₂ S₂ f where
  numRegs := sub.numRegs
  numRegs_pos := sub.numRegs_pos
  prog := sub.prog
  prog_pos := sub.prog_pos
  isDet := sub.isDet
  noInputReads := sub.noInputReads
  cT := sub.cT * aT
  dT := sub.cT * bT + sub.dT
  cS := sub.cS * aS
  dS := sub.cS * bS + sub.dS
  runs := fun n S' regs hS' hsp => by
    have h1 := sub.runs n S' regs (by
      have hmul := Nat.mul_le_mul_left sub.cS (hS n)
      rw [Nat.mul_add, ← Nat.mul_assoc] at hmul
      exact Nat.le_trans (Nat.le_trans (Nat.add_le_add_right hmul sub.dS) (by rw [Nat.add_assoc])) hS') hsp
    obtain ⟨t, regs', ht, ho, hsp', hdet⟩ := h1
    have ht' : t ≤ sub.cT * aT * T₂ n + (sub.cT * bT + sub.dT) := by
      have hmul := Nat.mul_le_mul_left sub.cT (hT n)
      rw [Nat.mul_add, ← Nat.mul_assoc] at hmul
      exact Nat.le_trans ht (by rw [← Nat.add_assoc]; exact Nat.add_le_add_right hmul sub.dT)
    exact ⟨t, regs', ht', ho, hsp', hdet⟩

/-- Exact instruction count of `bitNotPeelBlock` (`7`). -/
@[simp] theorem bitNotPeelBlock_length {R : Nat} (src dst cnt tmp : Fin R) (off qDone : Nat) :
    (bitNotPeelBlock src dst cnt tmp off qDone).length = 7 := rfl

@[simp] private theorem cmpEqBlock_length {R : Nat} (r₁ r₂ tmp₁ tmp₂ : Fin R) (off qEq qNe : Nat) :
    (cmpEqBlock r₁ r₂ tmp₁ tmp₂ off qEq qNe).length = 10 := rfl

@[simp] private theorem cmpLtBlock_length {R : Nat} (r₁ r₂ tmp₁ tmp₂ flag : Fin R) (off qLt qGe : Nat) :
    (cmpLtBlock r₁ r₂ tmp₁ tmp₂ flag off qLt qGe).length = 13 := rfl

@[simp] private theorem addLoopBlock_length {R : Nat} (dst src tmp : Fin R) (off qDone : Nat) :
    (addLoopBlock dst src tmp off qDone).length = 4 := rfl

@[simp] private theorem shlLoopBlock_length {R : Nat} (dst cnt tmp : Fin R) (off qDone : Nat) :
    (shlLoopBlock dst cnt tmp off qDone).length = 4 := rfl

@[simp] private theorem bitWidthBlock_length {R : Nat} (src dst tmp : Fin R) (off qDone : Nat) :
    (bitWidthBlock src dst tmp off qDone).length = 5 := rfl

@[simp] private theorem checkLtPow2Block_length {R : Nat} (src bnd tmp cnt : Fin R) (off qLt qGe : Nat) :
    (checkLtPow2Block src bnd tmp cnt off qLt qGe).length = 6 := rfl

/-- Predicate stating `x` does not occur in list `l`. -/
abbrev notIn (x : Nat) : List Nat → Prop
  | [] => True
  | a :: l => x ≠ a ∧ notIn x l
private theorem notIn_mono {x : Nat} {l : List Nat} (h : notIn x l) {y : Nat} (hy : y ∈ l) : x ≠ y := by
  induction l with
  | nil => cases hy
  | cons a t ih =>
    rcases List.mem_cons.mp hy with rfl | hy
    · exact h.1
    · exact ih h.2 hy

/-- Any index `≥ 30` is disjoint from a list of control registers `< 30`. -/
theorem notIn_ge30 {x : Nat} (hx : 30 ≤ x) {l : List Nat} (hl : l.all (· < 30) = true) :
    notIn x l := by
  induction l with
  | nil => trivial
  | cons a t ih =>
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hl
    exact ⟨by omega, ih hl.2⟩

/-- Derive `notIn x l` from a boolean `all (· != x)` check. -/
theorem notIn_of_all {x : Nat} {l : List Nat} (hl : l.all (· != x) = true) : notIn x l := by
  induction l with
  | nil => trivial
  | cons a t ih =>
    simp only [List.all_cons, Bool.and_eq_true, bne_iff_ne, ne_eq] at hl
    exact ⟨fun heq => hl.1 heq.symm, ih hl.2⟩

/-- Any index `≤ 13` is disjoint from a list of registers `≥ 14`. -/
theorem notIn_le13 {x : Nat} (hx : x ≤ 13) {l : List Nat} (hl : l.all (14 ≤ ·) = true) :
    notIn x l := by
  induction l with
  | nil => trivial
  | cons a t ih =>
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hl
    exact ⟨by omega, ih hl.2⟩
private abbrev NoDetRead {R : Nat} (ins : Instr R) : Prop :=
  ((∀ q₀ q₁, ins ≠ .branchExist q₀ q₁) ∧ (∀ q₀ q₁, ins ≠ .branchUniv q₀ q₁)) ∧
  (∀ i b oob, ins ≠ .checkInputBit i b oob)

private def AllNoDetRead {R : Nat} (l : List (Instr R)) : Prop :=
  ∀ ins ∈ l, NoDetRead ins

private def noDetReadBool {R : Nat} : Instr R → Bool
  | .branchExist _ _ | .branchUniv _ _ | .checkInputBit _ _ _ => false
  | _ => true
private theorem noDetRead_of_bool {R : Nat} {ins : Instr R} (h : noDetReadBool ins = true) :
    NoDetRead ins := by
  cases ins with
  | branchExist _ _ | branchUniv _ _ | checkInputBit _ _ _ => exact False.elim (Bool.noConfusion h)
  | accept | reject | goto _ | branchZero _ _ _ | branchOdd _ _ _ | setConst _ _ _
  | copy _ _ _ | loadLen _ _ | shlBit _ _ _ | shr _ _ | inc _ _ | dec _ _ =>
    exact ⟨⟨nofun, nofun⟩, nofun⟩
private theorem allNoDetRead_of_all {R : Nat} {l : List (Instr R)}
    (h : l.all noDetReadBool = true) : AllNoDetRead l :=
  fun ins hm => noDetRead_of_bool (List.all_eq_true.mp h ins hm)
private theorem allNoDetRead_append {R : Nat} {a b : List (Instr R)}
    (ha : AllNoDetRead a) (hb : AllNoDetRead b) : AllNoDetRead (a ++ b) := fun ins h =>
  (List.mem_append.mp h).elim (ha ins) (hb ins)

/-- Every instruction in `bitNotPeelBlock` is deterministic and input-free. -/
theorem bitNotPeelBlock_det_noInput {R : Nat} (src dst cnt tmp : Fin R) (off qDone : Nat) :
    AllNoDetRead (bitNotPeelBlock src dst cnt tmp off qDone) :=
  allNoDetRead_of_all (by simp [bitNotPeelBlock, noDetReadBool])

/-- Deterministic 15-instruction block computing `dst := (2 ^ cnt - 1) - (src % 2 ^ cnt)` (when
`dst = 0` initially), mutating `src := src / 2 ^ cnt` and leaving `tmp1 = 0, tmp2 = 0`. -/
def notWordBlock {R : Nat} (src dst cnt tmp1 tmp2 : Fin R) (off qDone : Nat) : List (Instr R) :=
  [.setConst tmp1 0 (off + 1)] ++
  bitNotPeelBlock src tmp1 cnt tmp2 (off + 1) (off + 8) ++
  peelRevBitsBlock tmp1 dst cnt tmp2 (off + 8) qDone

/-- Exact instruction count of `notWordBlock` (`15`). -/
@[simp] theorem notWordBlock_length {R : Nat} (src dst cnt tmp1 tmp2 : Fin R) (off qDone : Nat) :
    (notWordBlock src dst cnt tmp1 tmp2 off qDone).length = 15 := by
  simp [notWordBlock, bitNotPeelBlock, peelRevBitsBlock]

/-- Every instruction in `notWordBlock` is deterministic and input-free. -/
theorem notWordBlock_det_noInput {R : Nat} (src dst cnt tmp1 tmp2 : Fin R) (off qDone : Nat) :
    AllNoDetRead (notWordBlock src dst cnt tmp1 tmp2 off qDone) :=
  allNoDetRead_of_all (by simp [notWordBlock, bitNotPeelBlock, peelRevBitsBlock, noDetReadBool])

/-- Exact specification of `notWordBlock`: when `regs dst = 0` and `2 ^ regs cnt ≤ 2 ^ S`, sets
`dst := (2 ^ regs cnt - 1) - (regs src % 2 ^ regs cnt)` in `10 * regs cnt + 5` steps. -/
theorem notWordBlock_spec {H : RuzzoATM} {off qDone n S : Nat}
    {src dst cnt tmp1 tmp2 : Fin H.numRegs}
    (hsd : src ≠ dst) (hst1 : src ≠ tmp1) (hst2 : src ≠ tmp2)
    (hdt1 : dst ≠ tmp1) (hdt2 : dst ≠ tmp2) (ht12 : tmp1 ≠ tmp2)
    (hcs : cnt ≠ src) (hcd : cnt ≠ dst) (hct1 : cnt ≠ tmp1) (hct2 : cnt ≠ tmp2)
    (hb : HasBlock H off (notWordBlock src dst cnt tmp1 tmp2 off qDone))
    (regs : Fin H.numRegs → Nat) (hsp : Cfg.InSpace S (off, regs))
    (hd0 : regs dst = 0) (hfit : 2 ^ regs cnt ≤ 2 ^ S) :
    H.DetRunsTo n S (10 * regs cnt + 5) (off, regs)
      (qDone, updateReg (updateReg (updateReg (updateReg regs tmp1 0) tmp2 0)
        src (regs src / 2 ^ regs cnt)) dst ((2 ^ regs cnt - 1) - regs src % 2 ^ regs cnt)) := by
  have p0 : H.prog[off + 0]? = some (.setConst tmp1 0 (off + 1)) := hb 0 (by simp [notWordBlock])
  have hb1 : HasBlock H (off + 1) (bitNotPeelBlock src tmp1 cnt tmp2 (off + 1) (off + 8)) := by
    have h := hb.append_left.append_right; simpa using h
  have hb2 : HasBlock H (off + 8) (peelRevBitsBlock tmp1 dst cnt tmp2 (off + 8) qDone) := by
    have h := hb.append_right; simpa [notWordBlock, bitNotPeelBlock] using h
  let r1 := updateReg regs tmp1 0
  have s0 := RuzzoATM.DetRunsTo.single hsp
    (by simpa [Nat.add_zero] using H.stepNext_setConst (n := n) (regs := regs) p0)
  have hsp1 : Cfg.InSpace S (off + 1, r1) := inSpace_update hsp (Nat.two_pow_pos S)
  have hr1c : r1 cnt = regs cnt := updateReg_ne _ hct1 _
  have hr1s : r1 src = regs src := updateReg_ne _ hst1 _
  have hr1t : r1 tmp1 = 0 := updateReg_same _ _ _
  have hr1d : r1 dst = 0 := by rw [← hd0]; exact updateReg_ne _ hdt1 _
  have s1 := bitNotPeelBlock_spec (n := n) hst1 hst2 ht12 hb1 r1 hsp1 (by rw [hr1c, hr1t]; omega)
  rw [hr1c, hr1s, hr1t] at s1
  let r8 := updateReg (updateReg (updateReg r1 tmp2 0) src (regs src / 2 ^ regs cnt))
    tmp1 (peelNotVal (regs cnt) (regs src) 0)
  have hpn_lt : peelNotVal (regs cnt) (regs src) 0 < 2 ^ regs cnt := by
    have := peelNotVal_add_peelRevVal (regs cnt) (regs src); have := Nat.two_pow_pos (regs cnt); omega
  have hsp8 : Cfg.InSpace S (off + 8, r8) := inSpace_update (inSpace_update (inSpace_update hsp1
    (Nat.two_pow_pos S)) (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (hsp src))) (Nat.lt_of_lt_of_le hpn_lt hfit)
  have hr8c : r8 cnt = regs cnt := by
    dsimp [r8]; rw [updateReg_ne _ hct1, updateReg_ne _ hcs, updateReg_ne _ hct2, hr1c]
  have hr8d : r8 dst = 0 := by dsimp [r8]; rw [updateReg_ne _ hdt1, updateReg_ne _ hsd.symm, updateReg_ne _ hdt2, hr1d]
  have hr8t : r8 tmp1 = peelNotVal (regs cnt) (regs src) 0 := updateReg_same _ _ _
  have s2 := peelRevBitsBlock_spec (n := n) hdt1.symm ht12 hdt2 hct2 hct1 hcd hb2 r8 hsp8 (by rw [hr8c, hr8d]; omega)
  rw [hr8c, hr8d, hr8t, peelRevVal_peelNotVal, Nat.div_eq_of_lt hpn_lt] at s2
  have htr := (s0.trans s1).trans s2
  rw [show 1 + (5 * regs cnt + 2) + (5 * regs cnt + 2) = 10 * regs cnt + 5 by omega] at htr
  have hfin : updateReg (updateReg (updateReg r8 tmp2 0) tmp1 0) dst
        ((2 ^ regs cnt - 1) - regs src % 2 ^ regs cnt) =
      updateReg (updateReg (updateReg (updateReg regs tmp1 0) tmp2 0)
        src (regs src / 2 ^ regs cnt)) dst ((2 ^ regs cnt - 1) - regs src % 2 ^ regs cnt) := by
    dsimp [r8, r1]
    rw [updateReg_comm _ ht12.symm, updateReg_overwrite,
      updateReg_comm _ hst2.symm, updateReg_comm _ hst1.symm,
      updateReg_comm _ ht12.symm, updateReg_overwrite, updateReg_overwrite]
  rwa [hfin] at htr

/-- Recursive constant-comparison loop comparing `tmp = k` without underflow on `0`. -/
def checkConstLoop {R : Nat} (tmp : Fin R) : Nat → Nat → Nat → Nat → List (Instr R)
  | 0, _, qEq, qNe => [.branchZero tmp qEq qNe]
  | k + 1, off, qEq, qNe =>
    [.branchZero tmp qNe (off + 1), .dec tmp (off + 2)] ++ checkConstLoop tmp k (off + 2) qEq qNe

/-- Exact instruction count of `checkConstLoop` (`2 * k + 1`). -/
@[simp] theorem checkConstLoop_length {R : Nat} (tmp : Fin R) (k off qEq qNe : Nat) :
    (checkConstLoop tmp k off qEq qNe).length = 2 * k + 1 := by
  induction k generalizing off with
  | zero => rfl
  | succ k ih => simp [checkConstLoop, ih]; omega

/-- Every instruction in `checkConstLoop` is deterministic and input-free. -/
theorem checkConstLoop_det_noInput {R : Nat} (tmp : Fin R) (k off qEq qNe : Nat) :
    AllNoDetRead (checkConstLoop tmp k off qEq qNe) := by
  induction k generalizing off with
  | zero => exact allNoDetRead_of_all rfl
  | succ k ih => exact allNoDetRead_append (allNoDetRead_of_all rfl) (ih (off + 2))

/-- Exact specification of `checkConstLoop`: branches to `qEq` iff `regs tmp = k`. -/
theorem checkConstLoop_spec {H : RuzzoATM} {tmp : Fin H.numRegs} :
    ∀ (k off qEq qNe n S : Nat) (regs : Fin H.numRegs → Nat),
      HasBlock H off (checkConstLoop tmp k off qEq qNe) →
      Cfg.InSpace S (off, regs) →
      ∃ t ≤ 2 * k + 1, H.DetRunsTo n S t (off, regs)
        (if regs tmp = k then qEq else qNe, updateReg regs tmp (regs tmp - k)) := by
  intro k; induction k with
  | zero =>
    intro off qEq qNe n S regs hb hsp
    have p0 : H.prog[off + 0]? = some (.branchZero tmp qEq qNe) := hb 0 (by simp)
    refine ⟨1, by omega, ?_⟩
    by_cases h0 : regs tmp = 0
    · simp only [h0, ↓reduceIte, Nat.sub_zero]; rw [show updateReg regs tmp 0 = regs by rw [← h0, updateReg_self]]
      exact RuzzoATM.DetRunsTo.single hsp
        (by simpa [Nat.add_zero, h0] using H.stepNext_branchZero (n := n) (regs := regs) p0)
    · simp only [h0, ↓reduceIte, Nat.sub_zero]; rw [updateReg_self]
      have hne : (regs tmp == 0) = false := beq_false_of_ne h0
      exact RuzzoATM.DetRunsTo.single hsp
        (by simpa [Nat.add_zero, hne] using H.stepNext_branchZero (n := n) (regs := regs) p0)
  | succ k ih =>
    intro off qEq qNe n S regs hb hsp
    have p0 : H.prog[off + 0]? = some (.branchZero tmp qNe (off + 1)) := hb 0 (by simp)
    have p1 : H.prog[off + 1]? = some (.dec tmp (off + 2)) := hb 1 (by simp)
    have hb2 : HasBlock H (off + 2) (checkConstLoop tmp k (off + 2) qEq qNe) := by
      have h := hb.append_right; simpa using h
    cases hv : regs tmp with
    | zero =>
      refine ⟨1, by omega, ?_⟩
      simp only [show ¬ (0 : Nat) = k + 1 by omega, ↓reduceIte, Nat.zero_sub]; rw [← hv, updateReg_self]
      exact RuzzoATM.DetRunsTo.single hsp
        (by simpa [Nat.add_zero, hv] using H.stepNext_branchZero (n := n) (regs := regs) p0)
    | succ v =>
      let r1 := updateReg regs tmp v
      have hp0 : H.stepNext n (off, regs) = .det (off + 1, regs) := by
        unfold RuzzoATM.stepNext; rw [show H.prog[off]? = some (.branchZero tmp qNe (off + 1)) from p0]; simp [hv]
      have hp1 : H.stepNext n (off + 1, regs) = .det (off + 2, r1) := by
        unfold RuzzoATM.stepNext; rw [p1]; simp [hv, r1]
      have s01 := (RuzzoATM.DetRunsTo.single hsp hp0).trans (RuzzoATM.DetRunsTo.single (inSpace_pc hsp) hp1)
      obtain ⟨t2, ht2, s2⟩ := ih (off + 2) qEq qNe n S r1 hb2 (inSpace_update hsp (by
        have hlt := hsp tmp; dsimp at hlt; omega))
      rw [show r1 tmp = v from updateReg_same _ _ _] at s2
      refine ⟨2 + t2, by omega, ?_⟩
      have htr := s01.trans s2
      have hru : updateReg r1 tmp (v - k) = updateReg regs tmp (v + 1 - (k + 1)) := by
        dsimp [r1]; rw [updateReg_overwrite]; congr 1; omega
      have heq : (v = k) ↔ (v + 1 = k + 1) := by omega
      simp only [heq] at htr; rwa [hru] at htr

/-- Pad an instruction block to exact stride `20` using trailing `.reject` instructions. -/
def pad20 {R : Nat} (body : List (Instr R)) : List (Instr R) :=
  body ++ List.replicate (20 - body.length) .reject

/-- `pad20 body` has exact length `20` whenever `body.length ≤ 20`. -/
theorem pad20_length {R : Nat} {body : List (Instr R)} (hlen : body.length ≤ 20) :
    (pad20 body).length = 20 := by
  simp [pad20]; omega

/-- `pad20` preserves determinism and the absence of input-read instructions. -/
theorem pad20_det_noInput {R : Nat} {body : List (Instr R)}
    (h : ∀ ins ∈ body, ((∀ q₀ q₁, ins ≠ .branchExist q₀ q₁) ∧ (∀ q₀ q₁, ins ≠ .branchUniv q₀ q₁)) ∧
      (∀ i b oob, ins ≠ .checkInputBit i b oob)) :
    ∀ ins ∈ pad20 body, ((∀ q₀ q₁, ins ≠ .branchExist q₀ q₁) ∧ (∀ q₀ q₁, ins ≠ .branchUniv q₀ q₁)) ∧
      (∀ i b oob, ins ≠ .checkInputBit i b oob) := by
  intro ins hm
  rcases List.mem_append.mp hm with h1 | h2
  · exact h ins h1
  · rw [List.mem_replicate] at h2; rcases h2 with ⟨_, rfl⟩; simp

/-- Stride-20 instruction dispatch table indexed by `pc ∈ idx .. idx + k - 1`. -/
def buildArmTable {R : Nat} (arm : Nat → Nat → List (Instr R)) : Nat → Nat → Nat → List (Instr R)
  | _, 0, _ => []
  | idx, k + 1, off => arm idx off ++ buildArmTable arm (idx + 1) k (off + 20)

/-- Exact instruction count of `buildArmTable` (`20 * k`). -/
@[simp] theorem buildArmTable_length {R : Nat} (arm : Nat → Nat → List (Instr R))
    (harm : ∀ i off, (arm i off).length = 20) (idx k off : Nat) :
    (buildArmTable arm idx k off).length = 20 * k := by
  induction k generalizing idx off with
  | zero => simp [buildArmTable]
  | succ k ih => simp [buildArmTable, harm, ih]; omega

/-- `buildArmTable` preserves determinism and the absence of input-read instructions. -/
theorem buildArmTable_det_noInput {R : Nat} (arm : Nat → Nat → List (Instr R))
    (harm : ∀ i off ins, ins ∈ arm i off →
      ((∀ q₀ q₁, ins ≠ .branchExist q₀ q₁) ∧ (∀ q₀ q₁, ins ≠ .branchUniv q₀ q₁)) ∧
      (∀ j b oob, ins ≠ .checkInputBit j b oob))
    (idx k off : Nat) :
    ∀ ins ∈ buildArmTable arm idx k off,
      ((∀ q₀ q₁, ins ≠ .branchExist q₀ q₁) ∧ (∀ q₀ q₁, ins ≠ .branchUniv q₀ q₁)) ∧
      (∀ j b oob, ins ≠ .checkInputBit j b oob) := by
  induction k generalizing idx off with
  | zero => intro ins h; cases h
  | succ k ih =>
    intro ins h
    rcases List.mem_append.mp h with h1 | h2
    · exact harm idx off ins h1
    · exact ih (idx + 1) (off + 20) ins h2

/-- Extract the `j`-th stride-20 dispatch arm `HasBlock` from `buildArmTable`. -/
theorem buildArmTable_hasBlock {H : RuzzoATM} (arm : Nat → Nat → List (Instr H.numRegs))
    (harm : ∀ i off, (arm i off).length = 20) :
    ∀ (k idx off j : Nat), j < k →
      HasBlock H off (buildArmTable arm idx k off) →
      HasBlock H (off + 20 * j) (arm (idx + j) (off + 20 * j)) := by
  intro k
  induction k with
  | zero => intro _ _ j hj _; omega
  | succ k ih =>
    intro idx off j hj hb
    have hb1 : HasBlock H off (arm idx off) := hb.append_left
    have hb2 : HasBlock H (off + 20) (buildArmTable arm (idx + 1) k (off + 20)) := by
      have := hb.append_right; rwa [harm] at this
    cases j with
    | zero => simpa using hb1
    | succ j =>
      have hrec := ih (idx + 1) (off + 20) j (by omega) hb2
      rw [show off + 20 + 20 * j = off + 20 * (j + 1) by omega,
        show idx + 1 + j = idx + (j + 1) by omega] at hrec
      exact hrec

local macro "len_simp" : tactic =>
  `(tactic| simp only [List.length_append, List.length_cons, List.length_nil, Nat.add_zero,
    bitWidthBlock_length, addLoopBlock_length, shlLoopBlock_length, addMultChain_length,
    checkLtPow2Block_length, cmpLtBlock_length, cmpEqBlock_length, checkConstLoop_length,
    checkZeroChain_length, checkRegsPow2Chain_length, pcDispChain_length, zeroRegsChain_length,
    unpackRegsChain_length, packRegsChain_length, peelWordBlock_length, bitNotPeelBlock_length,
    notWordBlock_length, pad20_length, buildArmTable_length])

/-- Host register count for `atmECMachine`. -/
def ecHostRegs (M : RuzzoATM) (subR : Nat) : Nat := 30 + M.numRegs + subR

private def ecRegAt (M : RuzzoATM) (R_H : Nat) (hR : 30 + M.numRegs ≤ R_H) (i : Nat) : Fin R_H :=
  if h0 : 0 < M.numRegs then ⟨30 + i % M.numRegs, by have := Nat.mod_lt i h0; omega⟩
  else ⟨0, by omega⟩

private abbrev r30 {R_H : Nat} (k : Nat) (hR : 30 ≤ R_H := by assumption) (hk : k < 30 := by decide) :
    Fin R_H := ⟨k, Nat.lt_of_lt_of_le hk hR⟩
private abbrev fr {M R_H : Nat} (k : Nat) (hR : 30 + M ≤ R_H := by assumption)
    (hk : k < 30 := by decide) : Fin R_H :=
  ⟨k, Nat.lt_of_lt_of_le hk (Nat.le_trans (Nat.le_add_right 30 _) hR)⟩

private def atmParamPart1 (M : RuzzoATM) (R_H : Nat) (hR : 30 + M.numRegs ≤ R_H)
    (oP0 : Nat) : List (Instr R_H) :=
  let rS0 := fr 9
  let rB := fr 12; let rW := fr 13
  let rTmp1 := fr 27; let rTmp2 := fr 28
  [.copy rS0 (fr 8) (oP0 + 1)] ++
  bitWidthBlock (fr 0) rTmp1 rTmp2 (oP0 + 1) (oP0 + 6) ++
  addLoopBlock rS0 rTmp1 rTmp2 (oP0 + 6) (oP0 + 10) ++
  [.setConst rTmp1 (M.constBound + 2) (oP0 + 11)] ++
  addLoopBlock rS0 rTmp1 rTmp2 (oP0 + 11) (oP0 + 15) ++
  [.setConst (fr 10) (atmQBits M) (oP0 + 16), .copy rTmp1 rS0 (oP0 + 17)] ++
  addLoopBlock rTmp1 (fr 7) rTmp2 (oP0 + 17) (oP0 + 21) ++
  [.setConst (fr 16) (atmQBits M + 2) (oP0 + 22)] ++
  addLoopBlock rTmp1 (fr 16) rTmp2 (oP0 + 22) (oP0 + 26) ++
  bitWidthBlock rTmp1 (fr 11) rTmp2 (oP0 + 26) (oP0 + 31) ++
  [.setConst rB 1 (oP0 + 32)] ++
  shlLoopBlock rB (fr 11) rTmp1 (oP0 + 32) (oP0 + 36) ++
  [.copy rW rS0 (oP0 + 37)] ++
  addLoopBlock rW rB rTmp1 (oP0 + 37) (oP0 + 41) ++
  [.setConst (fr 14) 0 (oP0 + 42)] ++
  addMultChain (fr 14) rW rTmp1 M.numRegs (oP0 + 42)
@[simp] private theorem atmParamPart1_length (M : RuzzoATM) (R_H : Nat) (hR : 30 + M.numRegs ≤ R_H)
    (oP0 : Nat) : (atmParamPart1 M R_H hR oP0).length = 42 + 4 * M.numRegs := by
  unfold atmParamPart1; len_simp
private def atmParamPart2 (M : RuzzoATM) (R_H : Nat) (hR : 30 + M.numRegs ≤ R_H)
    (oTB oRoute : Nat) : List (Instr R_H) :=
  let rTotalBits := fr 15
  let rTmp1 := fr 27
  [.copy rTotalBits (fr 7) (oTB + 1)] ++
  addLoopBlock rTotalBits (fr 14) rTmp1 (oTB + 1) (oTB + 5) ++
  [.setConst rTmp1 (atmQBits M + 1) (oTB + 6)] ++
  addLoopBlock rTotalBits rTmp1 (fr 28) (oTB + 6) (oTB + 10) ++
  [.copy (fr 16) rTotalBits (oTB + 11), .inc (fr 16) oRoute]
@[simp] private theorem atmParamPart2_length (M : RuzzoATM) (R_H : Nat) (hR : 30 + M.numRegs ≤ R_H)
    (oTB oRoute : Nat) : (atmParamPart2 M R_H hR oTB oRoute).length = 12 := by
  unfold atmParamPart2; len_simp
private def atmParamBlock (M : RuzzoATM) (R_H : Nat) (hR : 30 + M.numRegs ≤ R_H)
    (oP0 oRoute : Nat) : List (Instr R_H) :=
  atmParamPart1 M R_H hR oP0 ++ atmParamPart2 M R_H hR (oP0 + 42 + 4 * M.numRegs) oRoute
/-- Exact instruction count of `atmParamBlock` (`54 + 4 * M.numRegs`). -/
@[simp] theorem atmParamBlock_length (M : RuzzoATM) (R_H : Nat) (hR : 30 + M.numRegs ≤ R_H)
    (oP0 oRoute : Nat) :
    (atmParamBlock M R_H hR oP0 oRoute).length = 54 + 4 * M.numRegs := by
  unfold atmParamBlock; simp only [List.length_append, atmParamPart1_length, atmParamPart2_length]; omega
private def atmRouteBlock (R_H : Nat) (hR : 30 ≤ R_H) (oRoute oUnpack : Nat) : List (Instr R_H) :=
  let rTag := r30 1
  let rTmp1 := r30 27; let rTmp2 := r30 28
  let oCheckLtG := oRoute + 17
  [.branchZero rTag oCheckLtG (oRoute + 1), .copy rTmp1 rTag (oRoute + 2),
   .dec rTmp1 (oRoute + 3), .branchZero rTmp1 (oRoute + 4) 1] ++
  cmpLtBlock (r30 16) (r30 4) rTmp1 rTmp2 (r30 29) (oRoute + 4) 1 oCheckLtG ++
  checkLtPow2Block (r30 2) (r30 15) rTmp1 rTmp2 oCheckLtG (oCheckLtG + 6) 1 ++
  [.branchZero rTag oUnpack (oCheckLtG + 7), .branchZero (r30 4) (oCheckLtG + 8) oUnpack] ++
  cmpEqBlock (r30 2) (r30 5) rTmp1 rTmp2 (oCheckLtG + 8) 2 1
/-- Exact instruction count of `atmRouteBlock` (`35`). -/
@[simp] theorem atmRouteBlock_length (R_H : Nat) (hR : 30 ≤ R_H) (oRoute oUnpack : Nat) :
    (atmRouteBlock R_H hR oRoute oUnpack).length = 35 := by
  unfold atmRouteBlock; len_simp
private def atmUnpackBlock (M : RuzzoATM) (R_H : Nat) (hR : 30 + M.numRegs ≤ R_H)
    (oUnp oGK oPathInit : Nat) : List (Instr R_H) :=
  let regAt := ecRegAt M R_H hR
  let rWork := fr 16
  let rTModB := fr 21
  let rTmp1 := fr 27
  let rTmp2 := fr 28
  let u1 := oUnp + 16 * M.numRegs + 2; let u2 := u1 + 15; let u3 := u2 + 5
  let u4 := u3 + 16; let u5 := u4 + 17; let u6 := u5 + 17
  zeroRegsChain regAt 0 M.numRegs oUnp ++
  [.setConst (fr 19) 0 (oUnp + M.numRegs + 1), .copy rWork (fr 2) (oUnp + M.numRegs + 2)] ++
  unpackRegsChain rWork (fr 13) rTmp1 rTmp2 regAt 0 M.numRegs (oUnp + M.numRegs + 2) ++
  peelWordBlock rWork (fr 19) (fr 10) rTmp1 rTmp2 u1 u2 ++
  [.setConst (fr 18) 0 (u2 + 1), .branchOdd rWork (u2 + 3) (u2 + 2),
   .setConst (fr 18) 1 (u2 + 3), .shr rWork (u2 + 4), .copy (fr 17) rWork u3,
   .setConst (fr 20) 0 (u3 + 1)] ++
  notWordBlock rWork (fr 20) (fr 7) rTmp1 rTmp2 (u3 + 1) u4 ++
  [.copy rWork (fr 17) (u4 + 1), .setConst rTModB 0 (u4 + 2)] ++
  peelWordBlock rWork rTModB (fr 11) rTmp1 rTmp2 (u4 + 2) u5 ++
  [.copy rWork rTModB (u5 + 1), .setConst (fr 22) 0 (u5 + 2)] ++
  notWordBlock rWork (fr 22) (fr 11) rTmp1 rTmp2 (u5 + 2) u6 ++
  [.copy (fr 23) (fr 9) (u6 + 1)] ++
  addLoopBlock (fr 23) rTModB rTmp1 (u6 + 1) (u6 + 5) ++
  [.branchZero (fr 1) oGK oPathInit]
/-- Exact instruction count of `atmUnpackBlock` (`16 * M.numRegs + 78`). -/
@[simp] theorem atmUnpackBlock_length (M : RuzzoATM) (R_H : Nat) (hR : 30 + M.numRegs ≤ R_H)
    (oUnp oGK oPathInit : Nat) :
    (atmUnpackBlock M R_H hR oUnp oGK oPathInit).length = 16 * M.numRegs + 78 := by
  unfold atmUnpackBlock; len_simp; omega
private def kindArmInstrs (M : RuzzoATM) (R_H : Nat) (hR : 30 + M.numRegs ≤ R_H)
    (oCF oCT oNot oAnd oOr oInputWork pc off : Nat) : List (Instr R_H) :=
  let regAt := ecRegAt M R_H hR
  pad20 <|
    match M.prog[pc]? with
    | none => [.goto oCF]
    | some .accept => [.goto oCT]
    | some .reject => [.goto oCF]
    | some (.checkInputBit idx isExp oob) =>
      cmpLtBlock (regAt idx.1) (fr 0) (fr 27) (fr 28) (fr 29) off (off + 13) (off + 15) ++
      (if isExp then [.copy (fr 16) (regAt idx.1) oInputWork, .goto 1] else [.goto oNot, .reject]) ++
      [.goto (if oob then oCT else oCF)]
    | some (.branchExist _ _) => [.goto oOr]
    | some (.branchUniv _ _) => [.goto oAnd]
    | some _ => [.goto oOr]
/-- Exact stride-20 length of `kindArmInstrs`. -/
theorem kindArmInstrs_length (M : RuzzoATM) (R_H : Nat) (hR : 30 + M.numRegs ≤ R_H)
    (oCF oCT oNot oAnd oOr oInputWork pc off : Nat) :
    (kindArmInstrs M R_H hR oCF oCT oNot oAnd oOr oInputWork pc off).length = 20 := by
  unfold kindArmInstrs
  apply pad20_length
  cases M.prog[pc]? with
  | none => simp only [List.length_cons, List.length_nil]; decide
  | some ins => cases ins with
    | checkInputBit idx isExp oob =>
      cases isExp <;> (simp only [Bool.false_eq_true, ↓reduceIte]; len_simp; decide)
    | _ => simp only [List.length_cons, List.length_nil]; decide
private def atmGKBlock (M : RuzzoATM) (R_H : Nat) (hR : 30 + M.numRegs ≤ R_H)
    (_hR_pos : 0 < M.numRegs) (oGK : Nat) : List (Instr R_H) :=
  let regAt := ecRegAt M R_H hR
  let P := M.prog.length
  let rH := fr 5
  let rTmp1 := fr 27
  let rTmp2 := fr 28
  let oNeg := oGK + 1; let oNonNeg := oNeg + 15 + (M.numRegs - 1)
  let oDisp := oNonNeg + 1 + 6 * M.numRegs; let oChkZ := oDisp + 2 * P + 2
  let oCF := oChkZ + 1; let oCT := oCF + 2; let oNot := oCT + 4; let oAnd := oNot + 6
  let oOr := oAnd + 8; let oInput := oOr + 10; let oTab := oInput + 22
  [.branchZero (fr 18) oNonNeg oNeg,
   .branchZero (fr 19) (oNeg + 1) oCF] ++
  cmpLtBlock (regAt 0) (fr 0) rTmp1 rTmp2 (fr 29) (oNeg + 1) (oNeg + 14) oCF ++
  checkZeroChain regAt 1 (M.numRegs - 1) (oNeg + 14) oCF ++
  [.copy (fr 16) (regAt 0) oInput,
   .branchZero (fr 20) oCF (oNonNeg + 1)] ++
  checkRegsPow2Chain (fr 23) rTmp1 rTmp2 regAt 0 M.numRegs (oNonNeg + 1) oCF ++
  [.copy rTmp1 (fr 19) (oDisp + 1)] ++
  pcDispChain rTmp1 20 P (oDisp + 1) oTab oCF ++
  [.branchZero (fr 6) 2 1,
   .copy rTmp1 rH (oCF + 1)] ++ checkConstLoop rTmp1 0 (oCF + 1) oChkZ 1 ++
  [.copy rTmp1 rH (oCT + 1)] ++ checkConstLoop rTmp1 1 (oCT + 1) oChkZ 1 ++
  [.copy rTmp1 rH (oNot + 1)] ++ checkConstLoop rTmp1 2 (oNot + 1) oChkZ 1 ++
  [.copy rTmp1 rH (oAnd + 1)] ++ checkConstLoop rTmp1 3 (oAnd + 1) oChkZ 1 ++
  [.copy rTmp1 rH (oOr + 1)] ++ checkConstLoop rTmp1 4 (oOr + 1) oChkZ 1 ++
  [.copy rTmp1 rH (oInput + 1)] ++ checkConstLoop rTmp1 5 (oInput + 1) (oInput + 12) 1 ++
  cmpEqBlock (fr 16) (fr 6) rTmp1 rTmp2 (oInput + 12) 2 1 ++
  buildArmTable (kindArmInstrs M R_H hR oCF oCT oNot oAnd oOr oInput) 0 P oTab
/-- Exact instruction count of `atmGKBlock`. -/
@[simp] theorem atmGKBlock_length (M : RuzzoATM) (R_H : Nat) (hR : 30 + M.numRegs ≤ R_H)
    (hR_pos : 0 < M.numRegs) (oGK : Nat) :
    (atmGKBlock M R_H hR hR_pos oGK).length = 71 + 7 * M.numRegs + 22 * M.prog.length := by
  unfold atmGKBlock; len_simp
  rw [buildArmTable_length _ (fun pc off => kindArmInstrs_length M R_H hR _ _ _ _ _ _ pc off)]; omega

/-- Dispatch arm instructions for simulating one `atmCircuit` path step at `pc`. -/
def pathArmInstrs (M : RuzzoATM) (R_H : Nat) (hR : 30 + M.numRegs ≤ R_H)
    (oStepDone oNegFinish pc off : Nat) : List (Instr R_H) :=
  let regAt := ecRegAt M R_H hR
  let rCurPC := fr 19
  pad20 <|
    match M.prog[pc]? with
    | none | some .accept | some .reject => [.goto 1]
    | some (.checkInputBit idx isExp _) =>
      if isExp then [.goto 1]
      else
        [.branchZero (fr 26) (off + 1) 1] ++
        cmpLtBlock (regAt idx.1) (fr 0) (fr 27) (fr 28) (fr 29) (off + 1) (off + 14) 1 ++
        [.copy (fr 16) (regAt idx.1) (off + 15), .setConst (fr 18) 1 (off + 16),
         .setConst rCurPC 0 (off + 17), .goto oNegFinish]
    | some (.branchExist q₀ q₁) | some (.branchUniv q₀ q₁) =>
      [.branchZero (fr 26) (off + 1) (off + 2),
       .setConst rCurPC (clampPC M q₀) oStepDone, .setConst rCurPC (clampPC M q₁) oStepDone]
    | some (.goto q) => [.setConst rCurPC (clampPC M q) oStepDone]
    | some (.branchZero r qZ qP) =>
      [.branchZero (regAt r.1) (off + 1) (off + 2),
       .setConst rCurPC (clampPC M qZ) oStepDone, .setConst rCurPC (clampPC M qP) oStepDone]
    | some (.branchOdd r qE qO) =>
      [.branchOdd (regAt r.1) (off + 1) (off + 2),
       .setConst rCurPC (clampPC M qE) oStepDone, .setConst rCurPC (clampPC M qO) oStepDone]
    | some (.setConst dst v q) =>
      [.setConst (regAt dst.1) v (off + 1), .setConst rCurPC (clampPC M q) oStepDone]
    | some (.copy dst src q) =>
      [.copy (regAt dst.1) (regAt src.1) (off + 1), .setConst rCurPC (clampPC M q) oStepDone]
    | some (.loadLen dst q) =>
      [.loadLen (regAt dst.1) (off + 1), .setConst rCurPC (clampPC M q) oStepDone]
    | some (.shlBit dst b q) =>
      [.shlBit (regAt dst.1) b (off + 1), .setConst rCurPC (clampPC M q) oStepDone]
    | some (.shr dst q) =>
      [.shr (regAt dst.1) (off + 1), .setConst rCurPC (clampPC M q) oStepDone]
    | some (.inc dst q) =>
      [.inc (regAt dst.1) (off + 1), .setConst rCurPC (clampPC M q) oStepDone]
    | some (.dec dst q) =>
      [.dec (regAt dst.1) (off + 1), .setConst rCurPC (clampPC M q) oStepDone]
/-- Exact stride-20 length of `pathArmInstrs`. -/
theorem pathArmInstrs_length (M : RuzzoATM) (R_H : Nat) (hR : 30 + M.numRegs ≤ R_H)
    (oStepDone oNegFinish pc off : Nat) :
    (pathArmInstrs M R_H hR oStepDone oNegFinish pc off).length = 20 := by
  unfold pathArmInstrs
  apply pad20_length
  cases M.prog[pc]? with
  | none => simp only [List.length_cons, List.length_nil]; decide
  | some ins => cases ins with
    | checkInputBit idx isExp oob =>
      cases isExp <;> (simp only [Bool.false_eq_true, ↓reduceIte]; len_simp; decide)
    | _ => simp only [List.length_cons, List.length_nil]; decide

/-- Deterministic extended-connection `path` verification subroutine for `atmCircuit`. -/
def atmPathBlock (M : RuzzoATM) (R_H : Nat) (hR : 30 + M.numRegs ≤ R_H)
    (oPathInit : Nat) : List (Instr R_H) :=
  let regAt := ecRegAt M R_H hR
  let P := M.prog.length
  let rWork := fr 16; let rCurT := fr 17
  let rIsNeg := fr 18
  let rRemT := fr 20
  let rModRem := fr 22; let rBound := fr 23
  let rNeedCheck := fr 24; let rRemSteps := fr 25
  let rTmp1 := fr 27
  let rTmp2 := fr 28
  let oLoopTop := oPathInit + 6 * M.numRegs + 4; let oLoopPop := oLoopTop + 6 * M.numRegs + 5
  let oStepDone := oLoopPop + 2 * P + 7; let oNegFinish := oStepDone + 11
  let oPathTab := oNegFinish + M.numRegs + 3; let oPathDone := oPathTab + 20 * P
  [.copy rRemSteps (fr 4) (oPathInit + 1),
   .branchZero rIsNeg (oPathInit + 2) 1,
   .branchZero rRemT 1 (oPathInit + 3)] ++
  checkRegsPow2Chain rBound rTmp1 rTmp2 regAt 0 M.numRegs (oPathInit + 3) 1 ++
  [.setConst rNeedCheck 0 oLoopTop,
   .branchZero rRemSteps oPathDone (oLoopTop + 1),
   .branchZero rIsNeg (oLoopTop + 2) 1,
   .branchZero rRemT 1 (oLoopTop + 3),
   .branchZero rNeedCheck oLoopPop (oLoopTop + 4),
   .setConst rNeedCheck 0 (oLoopTop + 5)] ++
  checkRegsPow2Chain rBound rTmp1 rTmp2 regAt 0 M.numRegs (oLoopTop + 5) 1 ++
  [.branchOdd (fr 3) (oLoopPop + 1) (oLoopPop + 2),
   .setConst (fr 26) 0 (oLoopPop + 3), .setConst (fr 26) 1 (oLoopPop + 3),
   .shr (fr 3) (oLoopPop + 4), .dec rRemSteps (oLoopPop + 5),
   .copy rTmp1 (fr 19) (oLoopPop + 6)] ++
  pcDispChain rTmp1 20 P (oLoopPop + 6) oPathTab 1 ++
  [.inc rCurT (oStepDone + 1), .dec rRemT (oStepDone + 2),
   .branchZero rModRem (oStepDone + 6) (oStepDone + 3),
   .inc (fr 21) (oStepDone + 4), .dec rModRem (oStepDone + 5),
   .inc rBound oLoopTop,
   .setConst (fr 21) 0 (oStepDone + 7), .copy rModRem (fr 12) (oStepDone + 8),
   .dec rModRem (oStepDone + 9), .copy rBound (fr 9) (oStepDone + 10),
   .setConst rNeedCheck 1 oLoopTop] ++
  zeroRegsChain regAt 0 M.numRegs oNegFinish ++
  [.copy (regAt 0) rWork (oNegFinish + M.numRegs + 1),
   .inc rCurT (oNegFinish + M.numRegs + 2), .dec rRemT oLoopTop] ++
  buildArmTable (pathArmInstrs M R_H hR oStepDone oNegFinish) 0 P oPathTab ++
  [.copy rWork rCurT (oPathDone + 1),
   .branchZero rIsNeg (oPathDone + 2) (oPathDone + 3),
   .shlBit rWork false (oPathDone + 4), .shlBit rWork true (oPathDone + 4)] ++
  peelWordBlock (fr 19) rWork (fr 10) rTmp1 rTmp2 (oPathDone + 4) (oPathDone + 19) ++
  packRegsChain rWork (fr 13) rTmp1 rTmp2 regAt 0 M.numRegs (oPathDone + 19) ++
  cmpEqBlock rWork (fr 5) rTmp1 rTmp2 (oPathDone + 19 + 15 * M.numRegs) 2 1
/-- Exact instruction count of `atmPathBlock`. -/
@[simp] theorem atmPathBlock_length (M : RuzzoATM) (R_H : Nat) (hR : 30 + M.numRegs ≤ R_H)
    (oPathInit : Nat) :
    (atmPathBlock M R_H hR oPathInit).length = 59 + 28 * M.numRegs + 22 * M.prog.length := by
  unfold atmPathBlock; len_simp
  rw [buildArmTable_length _ (fun pc off => pathArmInstrs_length M R_H hR _ _ pc off)]; omega

/-- Deterministic extended-connection machine `L_EC(atmCircuit M kT S)` running in `O(log Z + b)`
steps given `BoundSubroutine`s for `kT` and `S`. -/
def atmECMachine (M : RuzzoATM) (hR_pos : 0 < M.numRegs) (kT S Z : Nat → Nat)
    (subT : BoundSubroutine (logBound Z) (logBound Z) kT)
    (subS : BoundSubroutine (logBound Z) (logBound Z) S) : RuzzoATM :=
  let subR := max subT.numRegs subS.numRegs
  let R_H := ecHostRegs M subR
  have hSub : 0 < subR := Nat.lt_of_lt_of_le subT.numRegs_pos (le_max_left _ _)
  have hR : 30 + M.numRegs ≤ R_H := by dsimp [R_H, ecHostRegs]; omega
  let rSub0 : Fin R_H := ⟨30 + M.numRegs, by dsimp [R_H, ecHostRegs]; omega⟩
  let mapT : Fin subT.numRegs → Fin R_H := fun i => ⟨30 + M.numRegs + i.1, by dsimp [R_H, ecHostRegs, subR]; omega⟩
  let mapS : Fin subS.numRegs → Fin R_H := fun i => ⟨30 + M.numRegs + i.1, by dsimp [R_H, ecHostRegs, subR]; omega⟩
  let oT := 3; let oTAft := oT + subT.prog.length
  let oS := oTAft + 1; let oSAft := oS + subS.prog.length
  let oP0 := oSAft + 1; let oRoute := oP0 + 54 + 4 * M.numRegs
  let oUnp := oRoute + 35; let oGK := oUnp + 16 * M.numRegs + 78
  let oPathInit := oGK + 71 + 7 * M.numRegs + 22 * M.prog.length
  { numRegs := R_H
    prog :=
      [.goto 3, .reject, .accept] ++
      relocateSub subT.prog mapT oT oTAft ++ [.copy (fr 7) rSub0 oS] ++
      relocateSub subS.prog mapS oS oSAft ++ [.copy (fr 8) rSub0 oP0] ++
      atmParamBlock M R_H hR oP0 oRoute ++
      atmRouteBlock R_H (by omega) oRoute oUnp ++
      atmUnpackBlock M R_H hR oUnp oGK oPathInit ++
      atmGKBlock M R_H hR hR_pos oGK ++
      atmPathBlock M R_H hR oPathInit }
private theorem allNoDetRead_addMultChain {R : Nat} (dst src tmp : Fin R) (c off : Nat) :
    AllNoDetRead (addMultChain dst src tmp c off) := by
  induction c generalizing off with
  | zero => exact allNoDetRead_of_all rfl
  | succ c ih => exact allNoDetRead_append (allNoDetRead_of_all rfl) (ih (off + 4))
private theorem atmParamBlock_det_noInput (M : RuzzoATM) (R_H : Nat) (hR : 30 + M.numRegs ≤ R_H)
    (oP0 oRoute : Nat) : AllNoDetRead (atmParamBlock M R_H hR oP0 oRoute) := by
  unfold atmParamBlock
  repeat apply allNoDetRead_append
  all_goals first | exact allNoDetRead_of_all rfl | exact allNoDetRead_addMultChain _ _ _ _ _
private theorem atmRouteBlock_det_noInput (R_H : Nat) (hR : 30 ≤ R_H) (oRoute oUnpack : Nat) :
    AllNoDetRead (atmRouteBlock R_H hR oRoute oUnpack) := by
  unfold atmRouteBlock
  repeat apply allNoDetRead_append
  all_goals exact allNoDetRead_of_all rfl
private abbrev ndr {R : Nat} {l : List (Instr R)} (h : l.all noDetReadBool = true := by rfl) :
    AllNoDetRead l := allNoDetRead_of_all h
private theorem atmUnpackBlock_det_noInput (M : RuzzoATM) (R_H : Nat) (hR : 30 + M.numRegs ≤ R_H)
    (oUnp oGK oPathInit : Nat) : AllNoDetRead (atmUnpackBlock M R_H hR oUnp oGK oPathInit) := by
  unfold atmUnpackBlock; repeat apply allNoDetRead_append
  all_goals first
    | apply zeroRegsChain_det_noInput | apply unpackRegsChain_det_noInput
    | apply peelWordBlock_det_noInput | apply notWordBlock_det_noInput | exact allNoDetRead_of_all rfl
private theorem kindArmInstrs_det_noInput (M : RuzzoATM) (R_H : Nat) (hR : 30 + M.numRegs ≤ R_H)
    (oCF oCT oNot oAnd oOr oInputWork pc off : Nat) :
    AllNoDetRead (kindArmInstrs M R_H hR oCF oCT oNot oAnd oOr oInputWork pc off) := by
  unfold kindArmInstrs; apply pad20_det_noInput
  cases M.prog[pc]? with
  | none => exact ndr
  | some ins => cases ins with
    | checkInputBit idx isExp oob =>
      cases isExp <;> simp only [↓reduceIte, Bool.false_eq_true] <;>
        exact allNoDetRead_append (allNoDetRead_append ndr ndr) ndr
    | accept | reject | branchExist _ _ | branchUniv _ _ | goto _ | branchZero _ _ _
    | branchOdd _ _ _ | setConst _ _ _ | copy _ _ _ | loadLen _ _ | shlBit _ _ _
    | shr _ _ | inc _ _ | dec _ _ => exact ndr
private theorem atmGKBlock_det_noInput (M : RuzzoATM) (R_H : Nat) (hR : 30 + M.numRegs ≤ R_H)
    (hR_pos : 0 < M.numRegs) (oGK : Nat) : AllNoDetRead (atmGKBlock M R_H hR hR_pos oGK) := by
  unfold atmGKBlock; repeat apply allNoDetRead_append
  all_goals first
    | apply checkZeroChain_det_noInput | apply checkRegsPow2Chain_det_noInput
    | apply pcDispChain_det_noInput | apply checkConstLoop_det_noInput
    | exact buildArmTable_det_noInput _ (fun pc off => kindArmInstrs_det_noInput M R_H hR _ _ _ _ _ _ pc off) _ _ _
    | exact allNoDetRead_of_all rfl
private theorem pathArmInstrs_det_noInput (M : RuzzoATM) (R_H : Nat) (hR : 30 + M.numRegs ≤ R_H)
    (oStepDone oNegFinish pc off : Nat) :
    AllNoDetRead (pathArmInstrs M R_H hR oStepDone oNegFinish pc off) := by
  unfold pathArmInstrs; apply pad20_det_noInput
  cases M.prog[pc]? with
  | none => exact ndr
  | some ins => cases ins with
    | checkInputBit idx isExp _ =>
      cases isExp
      · simp only [↓reduceIte, Bool.false_eq_true]
        exact allNoDetRead_append (allNoDetRead_append ndr ndr) ndr
      · exact ndr
    | accept | reject | goto _ | branchExist _ _ | branchUniv _ _ | branchZero _ _ _
    | branchOdd _ _ _ | setConst _ _ _ | copy _ _ _ | loadLen _ _ | shlBit _ _ _
    | shr _ _ | inc _ _ | dec _ _ => exact ndr
private theorem atmPathBlock_det_noInput (M : RuzzoATM) (R_H : Nat) (hR : 30 + M.numRegs ≤ R_H)
    (oPathInit : Nat) : AllNoDetRead (atmPathBlock M R_H hR oPathInit) := by
  unfold atmPathBlock; repeat apply allNoDetRead_append
  all_goals first
    | apply checkRegsPow2Chain_det_noInput | apply pcDispChain_det_noInput
    | apply zeroRegsChain_det_noInput
    | exact buildArmTable_det_noInput _ (fun pc off => pathArmInstrs_det_noInput M R_H hR _ _ pc off) _ _ _
    | apply peelWordBlock_det_noInput | apply packRegsChain_det_noInput | exact allNoDetRead_of_all rfl
private theorem atmECMachine_allNoDetRead (M : RuzzoATM) (hR_pos : 0 < M.numRegs) (kT S Z : Nat → Nat)
    (subT : BoundSubroutine (logBound Z) (logBound Z) kT)
    (subS : BoundSubroutine (logBound Z) (logBound Z) S) :
    AllNoDetRead (atmECMachine M hR_pos kT S Z subT subS).prog := by
  unfold atmECMachine; dsimp only
  refine allNoDetRead_append (allNoDetRead_append (allNoDetRead_append (allNoDetRead_append
    (allNoDetRead_append (allNoDetRead_append (allNoDetRead_append (allNoDetRead_append
      (allNoDetRead_append ndr
        fun ins h => ⟨relocateSub_isDet subT.isDet _ _ _ ins h,
          relocateSub_noInputReads subT.noInputReads _ _ _ ins h⟩)
      ndr)
      fun ins h => ⟨relocateSub_isDet subS.isDet _ _ _ ins h,
        relocateSub_noInputReads subS.noInputReads _ _ _ ins h⟩)
    ndr)
    (atmParamBlock_det_noInput _ _ _ _ _))
    (atmRouteBlock_det_noInput _ _ _ _))
    (atmUnpackBlock_det_noInput _ _ _ _ _ _))
    (atmGKBlock_det_noInput _ _ _ _ _))
    (atmPathBlock_det_noInput _ _ _ _)

/-- `atmECMachine` is strictly deterministic. -/
theorem atmECMachine_isDet (M : RuzzoATM) (hR_pos : 0 < M.numRegs) (kT S Z : Nat → Nat)
    (subT : BoundSubroutine (logBound Z) (logBound Z) kT)
    (subS : BoundSubroutine (logBound Z) (logBound Z) S) :
    (atmECMachine M hR_pos kT S Z subT subS).IsDet := fun ins h =>
  (atmECMachine_allNoDetRead M hR_pos kT S Z subT subS ins h).1

/-- `atmECMachine` performs no input-bit reads (`NoInputReads`). -/
theorem atmECMachine_noInputReads (M : RuzzoATM) (hR_pos : 0 < M.numRegs) (kT S Z : Nat → Nat)
    (subT : BoundSubroutine (logBound Z) (logBound Z) kT)
    (subS : BoundSubroutine (logBound Z) (logBound Z) S) :
    (atmECMachine M hR_pos kT S Z subT subS).NoInputReads := fun ins h =>
  (atmECMachine_allNoDetRead M hR_pos kT S Z subT subS ins h).2

/-! ### `AtmECEnv` Simulation Environment (`atmCircuit_isUEUniform`) -/

/-- Environment bundling a `RuzzoATM`, resource subroutines, and an `ECQuery` for `atmCircuit`. -/
structure AtmECEnv where
  M : RuzzoATM
  hR_pos : 0 < M.numRegs
  kT : Nat → Nat
  S : Nat → Nat
  subT : BoundSubroutine (logBound (atmCircuitSize M kT S)) (logBound (atmCircuitSize M kT S)) kT
  subS : BoundSubroutine (logBound (atmCircuitSize M kT S)) (logBound (atmCircuitSize M kT S)) S
  q : ECQuery

namespace AtmECEnv

private def subR (E : AtmECEnv) : Nat := max E.subT.numRegs E.subS.numRegs
private theorem hSub (E : AtmECEnv) : 0 < E.subR :=
  Nat.lt_of_lt_of_le E.subT.numRegs_pos (le_max_left _ _)
private def R_H (E : AtmECEnv) : Nat := ecHostRegs E.M E.subR
/-- Proof that host register count `R_H` exceeds the control/work register block (`≥ 30 + R`). -/
theorem hR (E : AtmECEnv) : 30 + E.M.numRegs ≤ E.R_H := by
  dsimp [R_H, ecHostRegs]; omega
private theorem hR_sub (E : AtmECEnv) : 30 + E.M.numRegs < E.R_H := by
  have := E.hSub; dsimp [R_H, ecHostRegs]; omega

/-- Host deterministic `RuzzoATM` deciding `extendedConnLang` for `atmCircuitFamily`. -/
def H (E : AtmECEnv) : RuzzoATM :=
  atmECMachine E.M E.hR_pos E.kT E.S (atmCircuitSize E.M E.kT E.S) E.subT E.subS
private theorem hH_numRegs (E : AtmECEnv) : E.H.numRegs = E.R_H := rfl
/-- Proof that `E.H.numRegs` accommodates control registers plus all `E.M.numRegs` slots. -/
theorem hR_H (E : AtmECEnv) : 30 + E.M.numRegs ≤ E.H.numRegs := E.hR
private theorem hR_H_sub (E : AtmECEnv) : 30 + E.M.numRegs < E.H.numRegs := E.hR_sub

/-- Canonical circuit size function `atmCircuitSize E.M E.kT E.S`. -/
def Z (E : AtmECEnv) : Nat → Nat := atmCircuitSize E.M E.kT E.S
/-- Input length `E.q.inputLen` of the active `ECQuery`. -/
def n (E : AtmECEnv) : Nat := E.q.inputLen
/-- Query encoding bit-width `E.q.bitSize`. -/
def b (E : AtmECEnv) : Nat := E.q.bitSize
/-- Canonical dummy input word of length `E.n` (unused by `NoInputReads` host). -/
def x (E : AtmECEnv) : Word := List.replicate E.n false
/-- Exact length `E.x.length = E.n`. -/
theorem hx_len (E : AtmECEnv) : E.x.length = E.n := List.length_replicate
/-- Logarithmic circuit-size bound `logBound E.Z E.n`. -/
def L (E : AtmECEnv) : Nat := logBound E.Z E.n
/-- Total bit-width budget `S'` of the host extended-connection machine `E.H`. -/
def S' (E : AtmECEnv) : Nat :=
  max E.b E.L + max (E.subT.cS * E.L + E.subT.dS) (E.subS.cS * E.L + E.subS.dS) + 10
private theorem lt_numRegs (E : AtmECEnv) {k : Nat} (hk : k < 30 := by decide) : k < E.H.numRegs :=
  Nat.lt_of_lt_of_le hk (Nat.le_trans (Nat.le_add_right 30 _) E.hR_H)
private abbrev Rg (E : AtmECEnv) := Fin E.H.numRegs

/-- Host register holding query input length `n`. -/
abbrev rN (E : AtmECEnv) : Fin E.H.numRegs := ⟨0, E.lt_numRegs⟩
private abbrev rTag (E : AtmECEnv) : E.Rg := ⟨1, E.lt_numRegs⟩
/-- Host register holding source gate index `g`. -/
abbrev rG (E : AtmECEnv) : Fin E.H.numRegs := ⟨2, E.lt_numRegs⟩
/-- Host register holding packed path direction bits. -/
abbrev rPCode (E : AtmECEnv) : Fin E.H.numRegs := ⟨3, E.lt_numRegs⟩
private abbrev rPLen (E : AtmECEnv) : E.Rg := ⟨4, E.lt_numRegs⟩
/-- Host register holding target gate index `h`. -/
abbrev rH (E : AtmECEnv) : Fin E.H.numRegs := ⟨5, E.lt_numRegs⟩
private abbrev rKPar (E : AtmECEnv) : E.Rg := ⟨6, E.lt_numRegs⟩
private abbrev rKT (E : AtmECEnv) : E.Rg := ⟨7, E.lt_numRegs⟩
private abbrev rS (E : AtmECEnv) : E.Rg := ⟨8, E.lt_numRegs⟩
/-- Host register holding base register-space parameter `S₀`. -/
abbrev rS0 (E : AtmECEnv) : Fin E.H.numRegs := ⟨9, E.lt_numRegs⟩
/-- Host register holding program-counter bit-width `qBits`. -/
abbrev rQB (E : AtmECEnv) : Fin E.H.numRegs := ⟨10, E.lt_numRegs⟩
private abbrev rKB (E : AtmECEnv) : E.Rg := ⟨11, E.lt_numRegs⟩
/-- Host register holding power-of-two block period `B`. -/
abbrev rB (E : AtmECEnv) : Fin E.H.numRegs := ⟨12, E.lt_numRegs⟩
/-- Host register holding register slot width `W`. -/
abbrev rW (E : AtmECEnv) : Fin E.H.numRegs := ⟨13, E.lt_numRegs⟩
private abbrev rRW (E : AtmECEnv) : E.Rg := ⟨14, E.lt_numRegs⟩
private abbrev rTotalBits (E : AtmECEnv) : E.Rg := ⟨15, E.lt_numRegs⟩
/-- Scratch register used during packing, unpacking, and subtraction. -/
abbrev rWork (E : AtmECEnv) : Fin E.H.numRegs := ⟨16, E.lt_numRegs⟩
/-- Host register holding current simulated ATM step `t`. -/
abbrev rCurT (E : AtmECEnv) : Fin E.H.numRegs := ⟨17, E.lt_numRegs⟩
/-- Host register holding negation bit `isNeg`. -/
abbrev rIsNeg (E : AtmECEnv) : Fin E.H.numRegs := ⟨18, E.lt_numRegs⟩
/-- Host register holding current simulated ATM program counter `pc`. -/
abbrev rCurPC (E : AtmECEnv) : Fin E.H.numRegs := ⟨19, E.lt_numRegs⟩
/-- Host register holding remaining time `(2 ^ kT - 1) - t`. -/
abbrev rRemT (E : AtmECEnv) : Fin E.H.numRegs := ⟨20, E.lt_numRegs⟩
/-- Host register holding `t % B` within the current block period. -/
abbrev rTModB (E : AtmECEnv) : Fin E.H.numRegs := ⟨21, E.lt_numRegs⟩
/-- Host register holding `(B - 1) - t % B`. -/
abbrev rModRem (E : AtmECEnv) : Fin E.H.numRegs := ⟨22, E.lt_numRegs⟩
/-- Host register holding active space bound `S₀ + t % B`. -/
abbrev rBound (E : AtmECEnv) : Fin E.H.numRegs := ⟨23, E.lt_numRegs⟩
/-- Host flag register indicating whether periodic space re-check is needed. -/
abbrev rNeedCheck (E : AtmECEnv) : Fin E.H.numRegs := ⟨24, E.lt_numRegs⟩
/-- Host register holding remaining path steps in `path` queries. -/
abbrev rRemSteps (E : AtmECEnv) : Fin E.H.numRegs := ⟨25, E.lt_numRegs⟩
/-- Host register holding the current direction bit (`0` = left, `1` = right). -/
abbrev rDir (E : AtmECEnv) : Fin E.H.numRegs := ⟨26, E.lt_numRegs⟩
/-- First general-purpose host scratch register. -/
abbrev rTmp1 (E : AtmECEnv) : Fin E.H.numRegs := ⟨27, E.lt_numRegs⟩
/-- Second general-purpose host scratch register. -/
abbrev rTmp2 (E : AtmECEnv) : Fin E.H.numRegs := ⟨28, E.lt_numRegs⟩
/-- Host comparison result flag register. -/
abbrev rFlag (E : AtmECEnv) : Fin E.H.numRegs := ⟨29, E.lt_numRegs⟩
private abbrev rSub0 (E : AtmECEnv) : E.Rg := ⟨30 + E.M.numRegs, E.hR_H_sub⟩

/-- Host register storing simulated register `j < E.M.numRegs`. -/
def regAt (E : AtmECEnv) (i : Nat) : Fin E.H.numRegs :=
  ecRegAt E.M E.H.numRegs E.hR_H i
private theorem regAt_val (E : AtmECEnv) (i : Nat) :
    (E.regAt i).1 = 30 + i % E.M.numRegs := by
  unfold regAt ecRegAt; simp [E.hR_pos]

/-- Host register `regAt j` lies strictly inside `[30, 30 + E.M.numRegs)`. -/
theorem regAt_bounds (E : AtmECEnv) (i : Nat) :
    30 ≤ (E.regAt i).1 ∧ (E.regAt i).1 < 30 + E.M.numRegs := by
  rw [E.regAt_val]; have := Nat.mod_lt i E.hR_pos; omega

/-- Injectivity of `regAt` on distinct simulated register indices. -/
theorem regAt_inj (E : AtmECEnv) {a b : Nat}
    (ha : a < E.M.numRegs) (hb : b < E.M.numRegs) (heq : E.regAt a = E.regAt b) : a = b := by
  have h1 := congrArg Fin.val heq
  rw [E.regAt_val, E.regAt_val, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h1; omega

private def mapT (E : AtmECEnv) : Fin E.subT.numRegs → E.Rg :=
  fun i => ⟨30 + E.M.numRegs + i.1, by
    have : i.1 < E.subR := Nat.lt_of_lt_of_le i.2 (le_max_left _ _)
    change 30 + E.M.numRegs + i.1 < ecHostRegs E.M E.subR; dsimp [ecHostRegs]; omega⟩

private def mapS (E : AtmECEnv) : Fin E.subS.numRegs → E.Rg :=
  fun i => ⟨30 + E.M.numRegs + i.1, by
    have : i.1 < E.subR := Nat.lt_of_lt_of_le i.2 (le_max_right _ _)
    change 30 + E.M.numRegs + i.1 < ecHostRegs E.M E.subR; dsimp [ecHostRegs]; omega⟩
private theorem mapT_inj (E : AtmECEnv) : Function.Injective E.mapT := fun a b h =>
  Fin.ext (by have := congrArg Fin.val h; dsimp [mapT] at this; omega)
private theorem mapS_inj (E : AtmECEnv) : Function.Injective E.mapS := fun a b h =>
  Fin.ext (by have := congrArg Fin.val h; dsimp [mapS] at this; omega)

private abbrev oT (_ : AtmECEnv) : Nat := 3
private abbrev oTAft (E : AtmECEnv) : Nat := E.oT + E.subT.prog.length
private abbrev oS (E : AtmECEnv) : Nat := E.oTAft + 1
private abbrev oSAft (E : AtmECEnv) : Nat := E.oS + E.subS.prog.length
private abbrev oP0 (E : AtmECEnv) : Nat := E.oSAft + 1
private abbrev oRoute (E : AtmECEnv) : Nat := E.oP0 + 54 + 4 * E.M.numRegs
private abbrev oUnp (E : AtmECEnv) : Nat := E.oRoute + 35
private abbrev oGK (E : AtmECEnv) : Nat := E.oUnp + 16 * E.M.numRegs + 78
/-- Code offset of `atmPathBlock` inside `E.H.prog`. -/
def oPathInit (E : AtmECEnv) : Nat := E.oGK + 71 + 7 * E.M.numRegs + 22 * E.M.prog.length
private theorem rl {R₁ R₂ : Nat} (p : List (Instr R₁)) (f : Fin R₁ → Fin R₂) (o o' : Nat) :
    (relocateSub p f o o').length = p.length := by simp [relocateSub]
private theorem hbAll (E : AtmECEnv) :
    HasBlock E.H 0 (([.goto 3, .reject, .accept] : List (Instr E.H.numRegs)) ++
      relocateSub E.subT.prog E.mapT E.oT E.oTAft ++ [.copy E.rKT E.rSub0 E.oS] ++
      relocateSub E.subS.prog E.mapS E.oS E.oSAft ++ [.copy E.rS E.rSub0 E.oP0] ++
      atmParamBlock E.M E.H.numRegs E.hR_H E.oP0 E.oRoute ++
      atmRouteBlock E.H.numRegs (by have := E.hR_H; omega) E.oRoute E.oUnp ++
      atmUnpackBlock E.M E.H.numRegs E.hR_H E.oUnp E.oGK E.oPathInit ++
      atmGKBlock E.M E.H.numRegs E.hR_H E.hR_pos E.oGK ++
      atmPathBlock E.M E.H.numRegs E.hR_H E.oPathInit) :=
  hasBlock_self E.H
private theorem hbBoot (E : AtmECEnv) : HasBlock E.H 0 [.goto 3, .reject, .accept] :=
  E.hbAll.append_left.append_left.append_left.append_left.append_left.append_left.append_left.append_left.append_left
private theorem hbT (E : AtmECEnv) :
    HasBlock E.H E.oT (relocateSub E.subT.prog E.mapT E.oT E.oTAft) :=
  E.hbAll.append_left.append_left.append_left.append_left.append_left.append_left.append_left.append_left.append_right
private theorem hbCopyT (E : AtmECEnv) : HasBlock E.H E.oTAft [.copy E.rKT E.rSub0 E.oS] := by
  have h := E.hbAll.append_left.append_left.append_left.append_left.append_left.append_left.append_left.append_right
  rwa [show 0 + _ = E.oTAft by len_simp; simp only [rl]; dsimp [oTAft, oT]; omega] at h
private theorem hbS (E : AtmECEnv) :
    HasBlock E.H E.oS (relocateSub E.subS.prog E.mapS E.oS E.oSAft) := by
  have h := E.hbAll.append_left.append_left.append_left.append_left.append_left.append_left.append_right
  rwa [show 0 + _ = E.oS by len_simp; simp only [rl]; dsimp [oS, oTAft, oT]; omega] at h
private theorem hbCopyS (E : AtmECEnv) : HasBlock E.H E.oSAft [.copy E.rS E.rSub0 E.oP0] := by
  have h := E.hbAll.append_left.append_left.append_left.append_left.append_left.append_right
  rwa [show 0 + _ = E.oSAft by len_simp; simp only [rl]; dsimp [oSAft, oS, oTAft, oT]; omega] at h
private theorem hbParam (E : AtmECEnv) :
    HasBlock E.H E.oP0 (atmParamBlock E.M E.H.numRegs E.hR_H E.oP0 E.oRoute) := by
  have h := E.hbAll.append_left.append_left.append_left.append_left.append_right
  rwa [show 0 + _ = E.oP0 by len_simp; simp only [rl]; dsimp [oP0, oSAft, oS, oTAft, oT]; omega] at h
private theorem hbRoute (E : AtmECEnv) :
    HasBlock E.H E.oRoute (atmRouteBlock E.H.numRegs (by have := E.hR_H; omega) E.oRoute E.oUnp) := by
  have h := E.hbAll.append_left.append_left.append_left.append_right
  rwa [show 0 + _ = E.oRoute by
    len_simp; simp only [rl, atmParamBlock_length]; dsimp [oRoute, oP0, oSAft, oS, oTAft, oT]; omega] at h
private theorem hbUnp (E : AtmECEnv) :
    HasBlock E.H E.oUnp (atmUnpackBlock E.M E.H.numRegs E.hR_H E.oUnp E.oGK E.oPathInit) := by
  have h := E.hbAll.append_left.append_left.append_right
  rwa [show 0 + _ = E.oUnp by
    len_simp; simp only [rl, atmParamBlock_length, atmRouteBlock_length]
    dsimp [oUnp, oRoute, oP0, oSAft, oS, oTAft, oT]; omega] at h
private theorem hbGK (E : AtmECEnv) :
    HasBlock E.H E.oGK (atmGKBlock E.M E.H.numRegs E.hR_H E.hR_pos E.oGK) := by
  have h := E.hbAll.append_left.append_right
  rwa [show 0 + _ = E.oGK by
    len_simp; simp only [rl, atmParamBlock_length, atmRouteBlock_length, atmUnpackBlock_length]
    dsimp [oGK, oUnp, oRoute, oP0, oSAft, oS, oTAft, oT]; omega] at h

/-- Embedded `HasBlock` certificate for `atmPathBlock` in `E.H`. -/
theorem hbPath (E : AtmECEnv) :
    HasBlock E.H E.oPathInit (atmPathBlock E.M E.H.numRegs E.hR_H E.oPathInit) := by
  have h := E.hbAll.append_right
  rwa [show 0 + _ = E.oPathInit by
    len_simp; simp only [rl, atmParamBlock_length, atmRouteBlock_length, atmUnpackBlock_length, atmGKBlock_length]
    dsimp [oPathInit, oGK, oUnp, oRoute, oP0, oSAft, oS, oTAft, oT]; omega] at h

/-- Instruction lookup at `E.H.prog[0]?` dispatching to the parameter initializer. -/
theorem p0 (E : AtmECEnv) : E.H.prog[0]? = some (.goto 3) := E.hbBoot 0 (by simp)
private theorem pRej (E : AtmECEnv) : E.H.prog[1]? = some .reject := E.hbBoot 1 (by simp)
private theorem pAcc (E : AtmECEnv) : E.H.prog[2]? = some .accept := E.hbBoot 2 (by simp)
private theorem rej_eval (E : AtmECEnv) {t : Nat} (ht : 1 ≤ t) (regs : E.Rg → Nat) :
    E.H.HaltsIn E.x t (1, regs) ∧ E.H.eval E.x t (1, regs) = false := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ht
  have hs : E.H.stepNext E.x.length (1, regs) = .rej := by
    unfold RuzzoATM.stepNext; rw [E.pRej]
  exact ⟨by unfold RuzzoATM.HaltsIn; rw [hs]; trivial, by unfold RuzzoATM.eval; rw [hs]⟩
private theorem acc_eval (E : AtmECEnv) {t : Nat} (ht : 1 ≤ t) (regs : E.Rg → Nat) :
    E.H.HaltsIn E.x t (2, regs) ∧ E.H.eval E.x t (2, regs) = true := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ht
  have hs : E.H.stepNext E.x.length (2, regs) = .acc := by
    unfold RuzzoATM.stepNext; rw [E.pAcc]
  exact ⟨by unfold RuzzoATM.HaltsIn; rw [hs]; trivial, by unfold RuzzoATM.eval; rw [hs]⟩

/-- Lift a deterministic reachability proof to pc `1` into `H.HaltsIn` and `H.eval = false`. -/
theorem lift_rej (E : AtmECEnv) {t fuel : Nat} {c : Cfg E.H.numRegs} {regs : Fin E.H.numRegs → Nat}
    (hd : E.H.DetRunsTo E.x.length E.S' t c (1, regs)) (hft : t + 1 ≤ fuel) :
    E.H.HaltsIn E.x fuel c ∧ E.H.eval E.x fuel c = false := by
  have hl := hd.lift (x := E.x) (t₂ := 1)
  have h1 := E.rej_eval (le_refl 1) regs
  have hh := E.H.haltsIn_mono (hl.1.mpr h1.1) hft
  exact ⟨hh, (E.H.eval_eq_of_haltsIn (hl.1.mpr h1.1) hft).trans (hl.2.2.trans h1.2)⟩

/-- Lift a deterministic reachability proof to pc `2` into `H.HaltsIn` and `H.eval = true`. -/
theorem lift_acc (E : AtmECEnv) {t fuel : Nat} {c : Cfg E.H.numRegs} {regs : Fin E.H.numRegs → Nat}
    (hd : E.H.DetRunsTo E.x.length E.S' t c (2, regs)) (hft : t + 1 ≤ fuel) :
    E.H.HaltsIn E.x fuel c ∧ E.H.eval E.x fuel c = true := by
  have hl := hd.lift (x := E.x) (t₂ := 1)
  have h1 := E.acc_eval (le_refl 1) regs
  have hh := E.H.haltsIn_mono (hl.1.mpr h1.1) hft
  exact ⟨hh, (E.H.eval_eq_of_haltsIn (hl.1.mpr h1.1) hft).trans (hl.2.2.trans h1.2)⟩

/-- Value `E.kT E.n` for the active query length. -/
def kTv (E : AtmECEnv) : Nat := E.kT E.n
private def Sv (E : AtmECEnv) : Nat := E.S E.n
/-- Value `atmS0 E.M E.S E.n` for the active query length. -/
def S0v (E : AtmECEnv) : Nat := atmS0 E.M E.S E.n
/-- Value `atmQBits E.M` of PC bit-width. -/
def qBv (E : AtmECEnv) : Nat := atmQBits E.M
/-- Value `atmKB E.M E.kT E.S E.n` of block-period exponent. -/
def kBv (E : AtmECEnv) : Nat := atmKB E.M E.kT E.S E.n
/-- Power-of-two block period `atmBlockPeriod E.M E.kT E.S E.n`. -/
def Bv (E : AtmECEnv) : Nat := atmBlockPeriod E.M E.kT E.S E.n
/-- Register slot width `atmSlotWidth E.M E.kT E.S E.n`. -/
def Wv (E : AtmECEnv) : Nat := atmSlotWidth E.M E.kT E.S E.n
private def RWv (E : AtmECEnv) : Nat := E.M.numRegs * E.Wv
/-- Total gate-index bit-width `atmTotalBits E.M E.kT E.S E.n`. -/
def totalBitsv (E : AtmECEnv) : Nat := atmTotalBits E.M E.kT E.S E.n

/-- Identity `E.totalBitsv + 1 = bitWidth (E.Z E.n)`. -/
theorem totalBits_succ_eq_bw (E : AtmECEnv) : E.totalBitsv + 1 = bitWidth (E.Z E.n) := by
  dsimp [totalBitsv, Z, atmCircuitSize]; rw [bitWidth_two_pow]

/-- Bound `E.totalBitsv + 1 ≤ E.L`. -/
theorem totalBits_succ_le_L (E : AtmECEnv) : E.totalBitsv + 1 ≤ E.L := by
  rw [E.totalBits_succ_eq_bw]; exact bitWidth_size_le_logBound E.Z E.n

/-- Margin inequality `E.L + 10 ≤ E.S'` ensuring every `E.L`-bit width fits in `E.S'`. -/
theorem L_le_S' (E : AtmECEnv) : E.L + 10 ≤ E.S' := by
  dsimp [S']; omega

/-- Power-of-two margin `2 ^ K < 2 ^ E.S'` for any width `K ≤ E.L`. -/
theorem pow_le_pow_S' {K : Nat} (E : AtmECEnv) (hK : K ≤ E.L) : 2 ^ K < 2 ^ E.S' :=
  Nat.pow_lt_pow_right (by omega) (Nat.lt_of_le_of_lt hK (by have := E.L_le_S'; omega))

/-- Every integer `v ≤ E.totalBitsv + 1` fits strictly inside `E.S'` bits (`v < 2 ^ E.S'`). -/
theorem val_lt_pow_S' {v : Nat} (E : AtmECEnv) (hv : v ≤ E.totalBitsv + 1) :
    v < 2 ^ E.S' := by
  have h1 : v < 2 ^ E.L := Nat.lt_of_le_of_lt (Nat.le_trans hv E.totalBits_succ_le_L) Nat.lt_two_pow_self
  exact Nat.lt_trans h1 (E.pow_le_pow_S' (le_refl _))
private theorem bitWidth_le_of_pos {m : Nat} (hm : 0 < m) : bitWidth m ≤ m := by
  have hp : ∀ k : Nat, k + 1 ≤ 2 ^ k := fun k => by
    induction k with
    | zero => simp
    | succ k ih =>
      have : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ]; exact Nat.mul_two _
      omega
  have h1 := hp m.log2
  have h2 := Nat.log2_self_le (Nat.ne_of_gt hm)
  unfold bitWidth; omega
private theorem bitWidth_le_succ (m : Nat) : bitWidth m ≤ m + 1 := by
  cases m with
  | zero => simp [bitWidth]
  | succ m => exact Nat.le_trans (bitWidth_le_of_pos (Nat.succ_pos m)) (Nat.le_succ _)

/-- Bundle of structural bounds relating `kTv`, `S0v`, `qBv`, `kBv`, `Bv`, `Wv`, and `totalBitsv`. -/
theorem totalBits_bounds (E : AtmECEnv) :
    E.kTv + E.RWv + E.qBv + 1 = E.totalBitsv ∧
    E.RWv = E.M.numRegs * E.Wv ∧
    E.S0v + E.Bv = E.Wv ∧
    E.Wv ≤ E.RWv ∧
    E.kBv ≤ E.S0v + E.kTv + E.qBv + 2 ∧
    E.S0v + E.kTv + E.qBv + 2 < E.Bv ∧
    E.totalBitsv + 1 ≤ 2 * E.M.numRegs * E.Bv := by
  have hR1 : 1 ≤ E.M.numRegs := E.hR_pos
  have hW_le : E.Wv ≤ E.M.numRegs * E.Wv := Nat.le_mul_of_pos_left _ hR1
  have hkB_le : E.kBv ≤ E.S0v + E.kTv + E.qBv + 2 := by
    dsimp [kBv, atmKB, S0v, kTv, qBv]
    exact bitWidth_le_of_pos (by omega)
  have hS0_lt_B : E.S0v + E.kTv + E.qBv + 2 < E.Bv := by
    dsimp [Bv, atmBlockPeriod, kBv, atmKB]; exact lt_two_pow_bitWidth _
  have hTB_def : E.kTv + E.RWv + E.qBv + 1 = E.totalBitsv := by
    dsimp [totalBitsv, atmTotalBits, atmCfgBits, RWv, Wv, kTv, qBv]; omega
  have htot_lt : E.totalBitsv + 1 ≤ 2 * E.M.numRegs * E.Bv := by
    have h1 : E.S0v ≤ E.Bv := Nat.le_of_lt (Nat.lt_of_le_of_lt
      (Nat.le_trans (Nat.le_add_right E.S0v E.kTv)
        (Nat.le_trans (Nat.le_add_right _ E.qBv) (Nat.le_add_right _ 2))) hS0_lt_B)
    have h2 : E.RWv = E.M.numRegs * E.S0v + E.M.numRegs * E.Bv := Nat.mul_add E.M.numRegs E.S0v E.Bv
    have h3 : (E.M.numRegs - 1) * E.S0v ≤ (E.M.numRegs - 1) * E.Bv := Nat.mul_le_mul_left _ h1
    have h4 : E.M.numRegs * E.S0v = E.S0v + (E.M.numRegs - 1) * E.S0v := by
      have hm : E.M.numRegs = 1 + (E.M.numRegs - 1) := by omega
      conv_lhs => rw [hm, Nat.add_mul, Nat.one_mul]
    have h5 : E.Bv + (E.M.numRegs - 1) * E.Bv = E.M.numRegs * E.Bv := by
      have hm : E.M.numRegs = 1 + (E.M.numRegs - 1) := by omega
      conv_rhs => rw [hm, Nat.add_mul, Nat.one_mul]
    have h6 : 2 * E.M.numRegs * E.Bv = E.M.numRegs * E.Bv + E.M.numRegs * E.Bv := by
      rw [Nat.mul_assoc, Nat.two_mul]
    omega
  exact ⟨hTB_def, rfl, rfl, hW_le, hkB_le, hS0_lt_B, htot_lt⟩

/-- Component-wise `≤ E.L` upper bounds for all width parameters of `AtmECEnv`. -/
theorem totalBits_le_parts (E : AtmECEnv) :
    E.Wv ≤ E.L ∧ E.S0v ≤ E.L ∧ E.kTv ≤ E.L ∧ E.qBv ≤ E.L ∧ E.kBv ≤ E.L ∧ 2 ≤ E.Bv := by
  obtain ⟨hTB, _, hW, hWle, hkB, hB, _⟩ := E.totalBits_bounds
  have hL := E.totalBits_succ_le_L
  have hBv2 : 2 ≤ E.Bv := by
    have : E.S0v + E.kTv + E.qBv + 2 ≥ 2 := by omega
    omega
  refine ⟨by omega, by omega, by omega, by omega, by omega, hBv2⟩

/-- Transport a `HasBlock` certificate across a provably equal offset. -/
theorem hb_at {H : RuzzoATM} {off off' : Nat} {blk : List (Instr H.numRegs)}
    (h : HasBlock H off blk) (heq : off = off') : HasBlock H off' blk := heq ▸ h

/-- Extract a single `H.prog[off + i]?` lookup from a `HasBlock` certificate. -/
theorem hb_get? {H : RuzzoATM} {off i : Nat} {blk : List (Instr H.numRegs)} {ins : Instr H.numRegs}
    (h : HasBlock H off blk) (hi : blk[i]? = some ins) : H.prog[off + i]? = some ins := by
  have hl : i < blk.length := by
    cases hlen : blk.length with
    | zero => simp [hlen] at hi
    | succ m => by_contra hn; rw [List.getElem?_eq_none (by omega)] at hi; cases hi
  rw [List.getElem?_eq_getElem hl] at hi
  rw [h i hl]; exact congrArg some (Option.some.inj hi)

/-- Extract a single `H.prog[off']?` lookup given `off + i = off'`. -/
theorem p_at {H : RuzzoATM} {off i off' : Nat} {blk : List (Instr H.numRegs)} {ins : Instr H.numRegs}
    (h : HasBlock H off blk) (hi : blk[i]? = some ins) (heq : off + i = off') :
    H.prog[off']? = some ins := heq ▸ hb_get? h hi
private theorem g? {H : RuzzoATM} {off : Nat} {blk : List (Instr H.numRegs)} {ins : Instr H.numRegs}
    (h : HasBlock H off blk) (i : Nat) (hi : blk[i]? = some ins := by rfl) :
    H.prog[off + i]? = some ins := hb_get? h hi
private theorem hba {H : RuzzoATM} {off off' : Nat} {blk : List (Instr H.numRegs)}
    (h : HasBlock H off blk) (heq : off = off' := by len_simp; try omega) :
    HasBlock H off' blk := heq ▸ h
private theorem pat {H : RuzzoATM} {off off' : Nat} {blk : List (Instr H.numRegs)} {ins : Instr H.numRegs}
    (h : HasBlock H off blk) (i : Nat) (hi : blk[i]? = some ins := by rfl)
    (heq : off + i = off' := by len_simp; try omega) :
    H.prog[off']? = some ins := heq ▸ hb_get? h hi
private abbrev ni {x : Nat} {l : List Nat} (hl : l.all (· != x) = true := by rfl) : notIn x l :=
  notIn_of_all hl
private abbrev bl {a b : Nat} (h : Nat.ble a b = true := by rfl) : a ≤ b :=
  Nat.le_of_ble_eq_true h
private theorem urs {R : Nat} {r : Fin R → Nat} {d : Fin R} {v : Nat} :
    updateReg r d v d = v := updateReg_same _ _ _
private abbrev gkc (M H : RuzzoATM) (hR : 30 + M.numRegs ≤ H.numRegs) (k o oChkZ : Nat) : Prop :=
  H.prog[o]? = some (.copy (fr 27) (fr 5) (o + 1)) ∧
  HasBlock H (o + 1) (checkConstLoop (fr 27) k (o + 1) oChkZ 1)

private structure UnpackParts (M H : RuzzoATM) (hR : 30 + M.numRegs ≤ H.numRegs) (oUnp oGK oPathInit : Nat)
    (ec : Nat → Fin H.numRegs := ecRegAt M H.numRegs hR)
    (u0 : Nat := oUnp + M.numRegs + 2) (u1 : Nat := oUnp + 16 * M.numRegs + 2)
    (u2 : Nat := u1 + 15) (u3 : Nat := u2 + 5) (u4 : Nat := u3 + 16)
    (u5 : Nat := u4 + 17) (u6 : Nat := u5 + 17) : Prop where
  hbZ : HasBlock H oUnp (zeroRegsChain ec 0 M.numRegs oUnp)
  hb1 : HasBlock H (oUnp + M.numRegs) [.setConst (fr 19) 0 (oUnp + M.numRegs + 1), .copy (fr 16) (fr 2) u0]
  hb2 : HasBlock H u0 (unpackRegsChain (fr 16) (fr 13) (fr 27) (fr 28) ec 0 M.numRegs u0)
  hb3 : HasBlock H u1 (peelWordBlock (fr 16) (fr 19) (fr 10) (fr 27) (fr 28) u1 u2)
  hb4 : HasBlock H u2 [.setConst (fr 18) 0 (u2 + 1), .branchOdd (fr 16) (u2 + 3) (u2 + 2),
    .setConst (fr 18) 1 (u2 + 3), .shr (fr 16) (u2 + 4), .copy (fr 17) (fr 16) u3, .setConst (fr 20) 0 (u3 + 1)]
  hb5 : HasBlock H (u3 + 1) (notWordBlock (fr 16) (fr 20) (fr 7) (fr 27) (fr 28) (u3 + 1) u4)
  hb6 : HasBlock H u4 [.copy (fr 16) (fr 17) (u4 + 1), .setConst (fr 21) 0 (u4 + 2)]
  hb7 : HasBlock H (u4 + 2) (peelWordBlock (fr 16) (fr 21) (fr 11) (fr 27) (fr 28) (u4 + 2) u5)
  hb8 : HasBlock H u5 [.copy (fr 16) (fr 21) (u5 + 1), .setConst (fr 22) 0 (u5 + 2)]
  hb9 : HasBlock H (u5 + 2) (notWordBlock (fr 16) (fr 22) (fr 11) (fr 27) (fr 28) (u5 + 2) u6)
  hb10 : HasBlock H u6 [.copy (fr 23) (fr 9) (u6 + 1)]
  hb11 : HasBlock H (u6 + 1) (addLoopBlock (fr 23) (fr 21) (fr 27) (u6 + 1) (u6 + 5))
  pBranch : H.prog[u6 + 5]? = some (.branchZero (fr 1) oGK oPathInit)

private theorem atmUnpackBlock_parts {M H : RuzzoATM} {hR : 30 + M.numRegs ≤ H.numRegs} {oUnp oGK oPathInit : Nat}
    (hb : HasBlock H oUnp (atmUnpackBlock M H.numRegs hR oUnp oGK oPathInit)) :
    UnpackParts M H hR oUnp oGK oPathInit := by
  unfold atmUnpackBlock at hb
  have hc11 := hb.append_left; have hc10 := hc11.append_left; have hc9 := hc10.append_left
  have hc8 := hc9.append_left; have hc7 := hc8.append_left; have hc6 := hc7.append_left
  have hc5 := hc6.append_left; have hc4 := hc5.append_left; have hc3 := hc4.append_left
  have hc2 := hc3.append_left; have hc1 := hc2.append_left
  exact ⟨hc1.append_left, hba hc1.append_right (by rw [zeroRegsChain_length]),
    hba hc2.append_right, hba hc3.append_right, hba hc4.append_right, hba hc5.append_right,
    hba hc6.append_right, hba hc7.append_right, hba hc8.append_right, hba hc9.append_right,
    hba hc10.append_right, hba hc11.append_right, pat hb.append_right 0⟩

private structure GKParts (M H : RuzzoATM) (hR : 30 + M.numRegs ≤ H.numRegs) (hR_pos : 0 < M.numRegs) (oGK : Nat)
    (ec : Nat → Fin H.numRegs := ecRegAt M H.numRegs hR)
    (oNeg : Nat := oGK + 1) (oNonNeg : Nat := oNeg + 15 + (M.numRegs - 1))
    (oDisp : Nat := oNonNeg + 1 + 6 * M.numRegs) (oChkZ : Nat := oDisp + 2 * M.prog.length + 2)
    (oCF : Nat := oChkZ + 1) (oCT : Nat := oCF + 2) (oNot : Nat := oCT + 4) (oAnd : Nat := oNot + 6)
    (oOr : Nat := oAnd + 8) (oInput : Nat := oOr + 10) (oTab : Nat := oInput + 22) : Prop where
  pG0 : H.prog[oGK]? = some (.branchZero (fr 18) oNonNeg oNeg)
  pG1 : H.prog[oNeg]? = some (.branchZero (fr 19) (oNeg + 1) oCF)
  hbLtNeg : HasBlock H (oNeg + 1)
    (cmpLtBlock (ec 0) (fr 0) (fr 27) (fr 28) (fr 29) (oNeg + 1) (oNeg + 14) oCF)
  hbZeroCh : HasBlock H (oNeg + 14) (checkZeroChain ec 1 (M.numRegs - 1) (oNeg + 14) oCF)
  pNegCopy : H.prog[oNonNeg - 1]? = some (.copy (fr 16) (ec 0) oInput)
  pNonNeg0 : H.prog[oNonNeg]? = some (.branchZero (fr 20) oCF (oNonNeg + 1))
  hbPow2 : HasBlock H (oNonNeg + 1) (checkRegsPow2Chain (fr 23) (fr 27) (fr 28) ec 0 M.numRegs (oNonNeg + 1) oCF)
  pDisp0 : H.prog[oDisp]? = some (.copy (fr 27) (fr 19) (oDisp + 1))
  hbDisp : HasBlock H (oDisp + 1) (pcDispChain (fr 27) 20 M.prog.length (oDisp + 1) oTab oCF)
  pChkZ : H.prog[oChkZ]? = some (.branchZero (fr 6) 2 1)
  hCF : gkc M H hR 0 oCF oChkZ
  hCT : gkc M H hR 1 oCT oChkZ
  hNot : gkc M H hR 2 oNot oChkZ
  hAnd : gkc M H hR 3 oAnd oChkZ
  hOr : gkc M H hR 4 oOr oChkZ
  hIn : gkc M H hR 5 oInput (oInput + 12)
  hbInEq : HasBlock H (oInput + 12) (cmpEqBlock (fr 16) (fr 6) (fr 27) (fr 28) (oInput + 12) 2 1)
  hbTab : HasBlock H oTab
    (buildArmTable (kindArmInstrs M H.numRegs hR oCF oCT oNot oAnd oOr oInput) 0 M.prog.length oTab)

private theorem atmGKBlock_parts {M H : RuzzoATM} {hR : 30 + M.numRegs ≤ H.numRegs}
    (hR_pos : 0 < M.numRegs) {oGK : Nat} (hG : HasBlock H oGK (atmGKBlock M H.numRegs hR hR_pos oGK)) :
    GKParts M H hR hR_pos oGK := by
  unfold atmGKBlock at hG
  have g19 := hG.append_left; have g18 := g19.append_left; have g17 := g18.append_left
  have g16 := g17.append_left; have g15 := g16.append_left; have g14 := g15.append_left
  have g13 := g14.append_left; have g12 := g13.append_left; have g11 := g12.append_left
  have g10 := g11.append_left; have g9 := g10.append_left; have g8 := g9.append_left
  have g7 := g8.append_left; have g6 := g7.append_left; have g5 := g6.append_left
  have g4 := g5.append_left; have g3 := g4.append_left; have g2 := g3.append_left
  have g1 := g2.append_left; have g0 := g1.append_left
  exact ⟨g? g0 0, g? g0 1, hba g1.append_right rfl, hba g2.append_right, pat g3.append_right 0,
    pat g3.append_right 1, hba g4.append_right, pat g5.append_right 0, hba g6.append_right,
    pat g7.append_right 0, ⟨pat g7.append_right 1, hba g8.append_right⟩,
    ⟨pat g9.append_right 0, hba g10.append_right⟩, ⟨pat g11.append_right 0, hba g12.append_right⟩,
    ⟨pat g13.append_right 0, hba g14.append_right⟩, ⟨pat g15.append_right 0, hba g16.append_right⟩,
    ⟨pat g17.append_right 0, hba g18.append_right⟩, hba g19.append_right, hba hG.append_right⟩

/-- Any control register `< 30` is distinct from `E.regAt j`. -/
theorem ctrl_ne_regAt (E : AtmECEnv) {r : Fin E.H.numRegs} (hr : r.1 < 30) (j : Nat) :
    r ≠ E.regAt j :=
  Fin.ne_of_val_ne (by have := (E.regAt_bounds j).1; omega)

/-- Reachability witness bundling `Cfg.InSpace` and `RuzzoATM.DetRunsTo`. -/
structure Reach (H : RuzzoATM) (n S : Nat) (c₀ : Cfg H.numRegs) (t pc : Nat)
    (regs : Fin H.numRegs → Nat) : Prop where
  hsp : Cfg.InSpace S (pc, regs)
  run : H.DetRunsTo n S t c₀ (pc, regs)

/-- Elapsed deterministic step count of a `Reach` witness. -/
abbrev Reach.t {H : RuzzoATM} {n S t pc : Nat} {c₀ : Cfg H.numRegs}
    {r : Fin H.numRegs → Nat} (_ : Reach H n S c₀ t pc r) : Nat := t

/-- Resulting register assignment of a `Reach` witness. -/
abbrev Reach.r {H : RuzzoATM} {n S t pc : Nat} {c₀ : Cfg H.numRegs}
    {r : Fin H.numRegs → Nat} (_ : Reach H n S c₀ t pc r) : Fin H.numRegs → Nat := r

/-- Update-lookup cancellation for distinct `Fin R` register indices. -/
theorem upd_ne {R : Nat} (r : Fin R → Nat) {d x : Fin R} {v : Nat}
    (h : d.1 ≠ x.1 := by first | omega | (dsimp; omega)) :
    updateReg r d v x = r x :=
  updateReg_ne r (Fin.ne_of_val_ne h.symm) v

/-- Construct `x ≠ y` in `Fin R` from `x.1 ≠ y.1`. -/
theorem nfin {R : Nat} {x y : Fin R}
    (h : x.1 ≠ y.1 := by first | omega | (dsimp; omega)) : x ≠ y :=
  Fin.ne_of_val_ne h

private theorem nat_ne_of_beq_false {a b : Nat} (h : Nat.beq a b = false := by rfl) : a ≠ b :=
  Nat.ne_of_beq_eq_false h

private theorem u_ne {R : Nat} (r : Fin R → Nat) {d x : Fin R} {v : Nat}
    (h : Nat.beq d.1 x.1 = false := by rfl) : updateReg r d v x = r x :=
  updateReg_ne r (Fin.ne_of_val_ne (nat_ne_of_beq_false h).symm) v
private theorem un {R : Nat} {r : Fin R → Nat} {d x : Fin R} {v : Nat}
    (h : Nat.beq d.1 x.1 = false := by rfl) : updateReg r d v x = r x := u_ne r h
private theorem urn {R : Nat} {r : Fin R → Nat} {d x : Fin R} {v : Nat}
    (h : x ≠ d) : updateReg r d v x = r x := updateReg_ne r h v

private theorem nf {R : Nat} {x y : Fin R} (h : Nat.beq x.1 y.1 = false := by rfl) : x ≠ y :=
  Fin.ne_of_val_ne (nat_ne_of_beq_false h)

private abbrev nbf {a b : Nat} (h : Nat.beq a b = false := by rfl) : a ≠ b :=
  nat_ne_of_beq_false h

private theorem lt30 {R : Nat} {r : Fin R} (h : Nat.ble r.1 29 = true := by rfl) : r.1 < 30 :=
  Nat.lt_of_le_of_lt (Nat.le_of_ble_eq_true h) (Nat.lt_succ_self 29)

private theorem ctrl_ne_regAt' (E : AtmECEnv) (j : Nat) {r : E.Rg}
    (hr : Nat.ble r.1 29 = true := by rfl) :
    r ≠ E.regAt j :=
  E.ctrl_ne_regAt (lt30 hr) j

private theorem ctrl_ne_regAt_symm (E : AtmECEnv) (j : Nat) {r : E.Rg}
    (hr : Nat.ble r.1 29 = true := by rfl) :
    E.regAt j ≠ r :=
  (E.ctrl_ne_regAt (lt30 hr) j).symm

private abbrev cns {E : AtmECEnv} {j : Nat} {r : Fin E.H.numRegs}
    (hr : Nat.ble r.1 29 = true := by rfl) : E.regAt j ≠ r :=
  E.ctrl_ne_regAt_symm j hr

private theorem vp (E : AtmECEnv) {x : Nat} (hx : x ≤ E.totalBitsv + 1 := by omega) :
    x < 2 ^ E.S' := E.val_lt_pow_S' hx
private abbrev Rc (E : AtmECEnv) := Reach E.H E.x.length E.S'
private abbrev DR (E : AtmECEnv) := E.H.DetRunsTo E.x.length E.S'
private abbrev IS (E : AtmECEnv) := @Cfg.InSpace E.H.numRegs E.S'

private theorem ne_of_le13 {R : Nat} {r x : Fin R} (hr : r.1 ≤ 13)
    (hx : 14 ≤ x.1 := by exact Nat.le_of_ble_eq_true rfl) :
    r ≠ x :=
  Fin.ne_of_val_ne (Nat.ne_of_lt (Nat.lt_of_le_of_lt hr hx))

/-- Zero-step reflexivity witness for `Reach`. -/
theorem Reach.refl {H : RuzzoATM} {n S pc : Nat} {regs : Fin H.numRegs → Nat}
    (hsp : Cfg.InSpace S (pc, regs)) : Reach H n S (pc, regs) 0 pc regs :=
  ⟨hsp, RuzzoATM.DetRunsTo.refl _⟩

/-- Single-step deterministic transition combinator for `Reach`. -/
theorem Reach.step {H : RuzzoATM} {n S t pc q : Nat} {c₀ : Cfg H.numRegs}
    {r r' : Fin H.numRegs → Nat} (hr : Reach H n S c₀ t pc r)
    (hs : H.stepNext n (pc, r) = .det (q, r')) (hsp' : Cfg.InSpace S (q, r')) :
    Reach H n S c₀ (t + 1) q r' :=
  ⟨hsp', hr.run.trans (RuzzoATM.DetRunsTo.single hr.hsp hs)⟩

/-- Sequential composition of `Reach` with a `DetRunsTo` run. -/
theorem Reach.trans {H : RuzzoATM} {n S t₁ t₂ pc pc' : Nat} {c₀ : Cfg H.numRegs}
    {r r' : Fin H.numRegs → Nat} (hr : Reach H n S c₀ t₁ pc r)
    (hd : H.DetRunsTo n S t₂ (pc, r) (pc', r')) (hsp' : Cfg.InSpace S (pc', r')) :
    Reach H n S c₀ (t₁ + t₂) pc' r' :=
  ⟨hsp', hr.run.trans hd⟩

/-- `Reach` combinator for `Instr.setConst`. -/
theorem Reach.setConst {H : RuzzoATM} {n S t pc q v : Nat} {c₀ : Cfg H.numRegs}
    {r : Fin H.numRegs → Nat} {dst : Fin H.numRegs} (hr : Reach H n S c₀ t pc r)
    (hp : H.prog[pc]? = some (.setConst dst v q)) (hv : v < 2 ^ S) :
    Reach H n S c₀ (t + 1) q (updateReg r dst v) :=
  hr.step (H.stepNext_setConst hp) (inSpace_update hr.hsp hv)

/-- `Reach` combinator for `Instr.copy`. -/
theorem Reach.copy {H : RuzzoATM} {n S t pc q : Nat} {c₀ : Cfg H.numRegs}
    {r : Fin H.numRegs → Nat} {dst src : Fin H.numRegs} (hr : Reach H n S c₀ t pc r)
    (hp : H.prog[pc]? = some (.copy dst src q)) {v : Nat} (hv : r src = v := by rfl) :
    Reach H n S c₀ (t + 1) q (updateReg r dst v) :=
  hr.step (by rw [H.stepNext_copy hp, hv]) (inSpace_update hr.hsp (hv ▸ hr.hsp src))

/-- `Reach` combinator for `Instr.inc`. -/
theorem Reach.inc {H : RuzzoATM} {n S t pc q : Nat} {c₀ : Cfg H.numRegs}
    {r : Fin H.numRegs → Nat} {dst : Fin H.numRegs} (hr : Reach H n S c₀ t pc r)
    (hp : H.prog[pc]? = some (.inc dst q)) {v : Nat} (hv : r dst + 1 = v) (hlt : v < 2 ^ S) :
    Reach H n S c₀ (t + 1) q (updateReg r dst v) :=
  hr.step (by rw [H.stepNext_inc hp, hv]) (inSpace_update hr.hsp hlt)

/-- `Reach` combinator for `Instr.dec`. -/
theorem Reach.dec {H : RuzzoATM} {n S t pc q : Nat} {c₀ : Cfg H.numRegs}
    {r : Fin H.numRegs → Nat} {dst : Fin H.numRegs} (hr : Reach H n S c₀ t pc r)
    (hp : H.prog[pc]? = some (.dec dst q)) {v : Nat} (hv : r dst - 1 = v := by rfl) :
    Reach H n S c₀ (t + 1) q (updateReg r dst v) :=
  hr.step (by rw [H.stepNext_dec hp, hv])
    (inSpace_update hr.hsp (hv ▸ Nat.lt_of_le_of_lt (Nat.sub_le _ _) (hr.hsp dst)))

/-- `Reach` combinator for `Instr.shr`. -/
theorem Reach.shr {H : RuzzoATM} {n S t pc q : Nat} {c₀ : Cfg H.numRegs}
    {r : Fin H.numRegs → Nat} {dst : Fin H.numRegs} (hr : Reach H n S c₀ t pc r)
    (hp : H.prog[pc]? = some (.shr dst q)) {v : Nat} (hv : r dst / 2 = v := by rfl) :
    Reach H n S c₀ (t + 1) q (updateReg r dst v) :=
  hr.step (by rw [H.stepNext_shr hp, hv])
    (inSpace_update hr.hsp (hv ▸ Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (hr.hsp dst)))

/-- `Reach` combinator for `Instr.shlBit`. -/
theorem Reach.shlBit {H : RuzzoATM} {n S t pc q : Nat} {c₀ : Cfg H.numRegs}
    {r : Fin H.numRegs → Nat} {dst : Fin H.numRegs} {b : Bool} (hr : Reach H n S c₀ t pc r)
    (hp : H.prog[pc]? = some (.shlBit dst b q)) {v : Nat} (hv : 2 * r dst + b.toNat = v)
    (hlt : v < 2 ^ S) : Reach H n S c₀ (t + 1) q (updateReg r dst v) :=
  hr.step (by rw [H.stepNext_shlBit hp, hv]) (inSpace_update hr.hsp hlt)

/-- `Reach` combinator for `Instr.goto`. -/
theorem Reach.goto {H : RuzzoATM} {n S t pc q : Nat} {c₀ : Cfg H.numRegs}
    {r : Fin H.numRegs → Nat} (hr : Reach H n S c₀ t pc r) (hp : H.prog[pc]? = some (.goto q)) :
    Reach H n S c₀ (t + 1) q r :=
  hr.step (H.stepNext_goto hp) (inSpace_pc hr.hsp)

/-- `Reach` combinator for the zero branch of `Instr.branchZero`. -/
theorem Reach.bzT {H : RuzzoATM} {n S t pc qZ qP : Nat} {c₀ : Cfg H.numRegs}
    {r : Fin H.numRegs → Nat} {reg : Fin H.numRegs} (hr : Reach H n S c₀ t pc r)
    (hp : H.prog[pc]? = some (.branchZero reg qZ qP)) (hz : r reg = 0) :
    Reach H n S c₀ (t + 1) qZ r :=
  hr.step (by rw [H.stepNext_branchZero hp, hz]; rfl) (inSpace_pc hr.hsp)

/-- `Reach` combinator for the nonzero branch of `Instr.branchZero`. -/
theorem Reach.bzF {H : RuzzoATM} {n S t pc qZ qP : Nat} {c₀ : Cfg H.numRegs}
    {r : Fin H.numRegs → Nat} {reg : Fin H.numRegs} (hr : Reach H n S c₀ t pc r)
    (hp : H.prog[pc]? = some (.branchZero reg qZ qP)) (hnz : r reg ≠ 0) :
    Reach H n S c₀ (t + 1) qP r :=
  hr.step (by rw [H.stepNext_branchZero hp, beq_false_of_ne hnz]; rfl) (inSpace_pc hr.hsp)

/-- `Reach` combinator for the even branch of `Instr.branchOdd`. -/
theorem Reach.boE {H : RuzzoATM} {n S t pc qE qO : Nat} {c₀ : Cfg H.numRegs}
    {r : Fin H.numRegs → Nat} {reg : Fin H.numRegs} (hr : Reach H n S c₀ t pc r)
    (hp : H.prog[pc]? = some (.branchOdd reg qE qO)) (hev : r reg % 2 = 0) :
    Reach H n S c₀ (t + 1) qE r :=
  hr.step (by rw [H.stepNext_branchOdd hp, hev]; rfl) (inSpace_pc hr.hsp)

/-- `Reach` combinator for the odd branch of `Instr.branchOdd`. -/
theorem Reach.boO {H : RuzzoATM} {n S t pc qE qO : Nat} {c₀ : Cfg H.numRegs}
    {r : Fin H.numRegs → Nat} {reg : Fin H.numRegs} (hr : Reach H n S c₀ t pc r)
    (hp : H.prog[pc]? = some (.branchOdd reg qE qO)) (hodd : r reg % 2 = 1) :
    Reach H n S c₀ (t + 1) qO r :=
  hr.step (by rw [H.stepNext_branchOdd hp, hodd]; rfl) (inSpace_pc hr.hsp)

private theorem Reach.doAdd {H : RuzzoATM} {n S t pc q : Nat} {c₀ : Cfg H.numRegs}
    {r : Fin H.numRegs → Nat} {dst src tmp : Fin H.numRegs} {a b : Nat}
    (hr : Reach H n S c₀ t pc r) (hb : HasBlock H pc (addLoopBlock dst src tmp pc q))
    (ha : r dst = a) (hbv : r src = b) (hlt : a + b < 2 ^ S)
    (hdt : dst ≠ tmp := by exact nf) :
    ∃ r', r' dst = a + b ∧ r' tmp = 0 ∧ (∀ x, x ≠ dst → x ≠ tmp → r' x = r x) ∧
      Reach H n S c₀ (t + (3 * b + 2)) q r' := by
  have hd := addLoopBlock_spec (n := n) (S := S) hdt hb r hr.hsp (by rw [ha, hbv]; exact hlt)
  rw [ha, hbv] at hd
  exact ⟨_, urs, by rw [urn hdt.symm, urs],
    fun x h1 h2 => by rw [urn h1, urn h2],
    hr.trans hd (inSpace_update (inSpace_update hr.hsp (Nat.two_pow_pos S)) hlt)⟩

private theorem Reach.doBW {H : RuzzoATM} {n S t pc q : Nat} {c₀ : Cfg H.numRegs}
    {r : Fin H.numRegs → Nat} {src dst tmp : Fin H.numRegs} {a : Nat}
    (hr : Reach H n S c₀ t pc r) (hb : HasBlock H pc (bitWidthBlock src dst tmp pc q))
    (ha : r src = a) (hlt : bitWidth a < 2 ^ S)
    (hdt : dst ≠ tmp := by exact nf) (hst : src ≠ tmp := by exact nf) (hsd : src ≠ dst := by exact nf) :
    ∃ t' ≤ 4 * bitWidth a + 3, ∃ r', r' dst = bitWidth a ∧ r' tmp = 0 ∧
      (∀ x, x ≠ dst → x ≠ tmp → r' x = r x) ∧ Reach H n S c₀ (t + t') q r' := by
  obtain ⟨t', ht', hd⟩ := bitWidthBlock_spec (n := n) (S := S) hdt hst hsd hb r hr.hsp (by rw [ha]; exact hlt)
  rw [ha] at ht' hd
  exact ⟨t', ht', _, urs, by rw [urn hdt.symm, urs],
    fun x h1 h2 => by rw [urn h1, urn h2],
    hr.trans hd (inSpace_update (inSpace_update hr.hsp (Nat.two_pow_pos S)) hlt)⟩

private theorem Reach.doShl {H : RuzzoATM} {n S t pc q : Nat} {c₀ : Cfg H.numRegs}
    {r : Fin H.numRegs → Nat} {dst cnt tmp : Fin H.numRegs} {a b : Nat}
    (hr : Reach H n S c₀ t pc r) (hb : HasBlock H pc (shlLoopBlock dst cnt tmp pc q))
    (ha : r dst = a) (hbv : r cnt = b) (hlt : a * 2 ^ b < 2 ^ S)
    (hdt : dst ≠ tmp := by exact nf) (hct : cnt ≠ tmp := by exact nf) (hcd : cnt ≠ dst := by exact nf) :
    ∃ r', r' dst = a * 2 ^ b ∧ r' tmp = 0 ∧ (∀ x, x ≠ dst → x ≠ tmp → r' x = r x) ∧
      Reach H n S c₀ (t + (3 * b + 2)) q r' := by
  have hd := shlLoopBlock_spec (n := n) (S := S) hdt hct hcd hb r hr.hsp (by rw [ha, hbv]; exact hlt)
  rw [ha, hbv] at hd
  exact ⟨_, urs, by rw [urn hdt.symm, urs],
    fun x h1 h2 => by rw [urn h1, urn h2],
    hr.trans hd (inSpace_update (inSpace_update hr.hsp (Nat.two_pow_pos S)) hlt)⟩

private theorem Reach.doAddMult {H : RuzzoATM} {n S t pc : Nat} {c₀ : Cfg H.numRegs}
    {r : Fin H.numRegs → Nat} {dst src tmp : Fin H.numRegs} {c a b : Nat}
    (hr : Reach H n S c₀ t pc r) (hb : HasBlock H pc (addMultChain dst src tmp c pc))
    (ha : r dst = a) (hbv : r src = b) (hlt : a + c * b < 2 ^ S)
    (hdt : dst ≠ tmp := by exact nf) (hds : dst ≠ src := by exact nf) (hst : src ≠ tmp := by exact nf) :
    ∃ r', r' dst = a + c * b ∧ (∀ x, x ≠ dst → x ≠ tmp → r' x = r x) ∧
      Reach H n S c₀ (t + c * (3 * b + 2)) (pc + 4 * c) r' := by
  obtain ⟨u, hu, hd⟩ := addMultChain_spec hdt hds hst c pc n S r hb hr.hsp (by rw [ha, hbv]; exact hlt)
  rw [ha, hbv] at hd
  exact ⟨_, urs, fun x h1 h2 => by rw [urn h1, urn h2],
    hr.trans hd (inSpace_update (inSpace_update hr.hsp hu) hlt)⟩

/-- `Reach` combinator executing `peelWordBlock`. -/
theorem Reach.doPeel {H : RuzzoATM} {n S t pc q : Nat} {c₀ : Cfg H.numRegs}
    {r : Fin H.numRegs → Nat} {src dst cnt tmp1 tmp2 : Fin H.numRegs} {a b k : Nat}
    (hr : Reach H n S c₀ t pc r)
    (hsd : src ≠ dst) (hst1 : src ≠ tmp1) (hst2 : src ≠ tmp2)
    (hdt1 : dst ≠ tmp1) (hdt2 : dst ≠ tmp2) (ht12 : tmp1 ≠ tmp2)
    (hcs : cnt ≠ src) (hcd : cnt ≠ dst) (hct1 : cnt ≠ tmp1) (hct2 : cnt ≠ tmp2)
    (hb : HasBlock H pc (peelWordBlock src dst cnt tmp1 tmp2 pc q))
    (ha : r src = a) (hb0 : r dst = b) (hk : r cnt = k) (hfit : 2 ^ k * (b + 1) ≤ 2 ^ S) :
    ∃ r', r' src = a / 2 ^ k ∧ r' dst = 2 ^ k * b + a % 2 ^ k ∧ r' tmp1 = 0 ∧ r' tmp2 = 0 ∧
      (∀ x, x ≠ src → x ≠ dst → x ≠ tmp1 → x ≠ tmp2 → r' x = r x) ∧
      Reach H n S c₀ (t + (10 * k + 5)) q r' := by
  have hd := peelWordBlock_spec (n := n) (S := S) hsd hst1 hst2 hdt1 hdt2 ht12 hcs hcd hct1 hct2
    hb r hr.hsp (by rw [hk, hb0]; exact hfit)
  rw [ha, hb0, hk] at hd
  have hmod := Nat.mod_lt a (Nat.two_pow_pos k)
  have hmul : 2 ^ k * (b + 1) = 2 ^ k * b + 2 ^ k := Nat.mul_succ (2 ^ k) b
  have hdst_lt : 2 ^ k * b + a % 2 ^ k < 2 ^ S := by omega
  have hdiv_lt : a / 2 ^ k < 2 ^ S := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (ha ▸ hr.hsp src)
  refine ⟨_, by rw [urn hsd, urs], urs,
    by rw [urn hdt1.symm, urn hst1.symm, urn ht12, urs],
    by rw [urn hdt2.symm, urn hst2.symm, urs],
    fun x h1 h2 h3 h4 => by rw [urn h2, urn h1, urn h4, urn h3],
    hr.trans hd (inSpace_update (inSpace_update (inSpace_update (inSpace_update hr.hsp p2)
      p2) hdiv_lt) hdst_lt)⟩

private theorem Reach.doNot {H : RuzzoATM} {n S t pc q : Nat} {c₀ : Cfg H.numRegs}
    {r : Fin H.numRegs → Nat} {src dst cnt tmp1 tmp2 : Fin H.numRegs} {a k : Nat}
    (hr : Reach H n S c₀ t pc r) (hb : HasBlock H pc (notWordBlock src dst cnt tmp1 tmp2 pc q))
    (ha : r src = a) (hk : r cnt = k) (hd0 : r dst = 0) (hfit : 2 ^ k ≤ 2 ^ S)
    (hsd : src ≠ dst := by exact nf) (hst1 : src ≠ tmp1 := by exact nf) (hst2 : src ≠ tmp2 := by exact nf)
    (hdt1 : dst ≠ tmp1 := by exact nf) (hdt2 : dst ≠ tmp2 := by exact nf) (ht12 : tmp1 ≠ tmp2 := by exact nf)
    (hcs : cnt ≠ src := by exact nf) (hcd : cnt ≠ dst := by exact nf)
    (hct1 : cnt ≠ tmp1 := by exact nf) (hct2 : cnt ≠ tmp2 := by exact nf) :
    ∃ r', r' src = a / 2 ^ k ∧ r' dst = (2 ^ k - 1) - a % 2 ^ k ∧ r' tmp1 = 0 ∧ r' tmp2 = 0 ∧
      (∀ x, x ≠ src → x ≠ dst → x ≠ tmp1 → x ≠ tmp2 → r' x = r x) ∧
      Reach H n S c₀ (t + (10 * k + 5)) q r' := by
  have hd := notWordBlock_spec (n := n) (S := S) hsd hst1 hst2 hdt1 hdt2 ht12 hcs hcd hct1 hct2
    hb r hr.hsp hd0 (by rw [hk]; exact hfit)
  rw [ha, hk] at hd
  have hdst_lt : (2 ^ k - 1) - a % 2 ^ k < 2 ^ S := by have := Nat.two_pow_pos k; omega
  have hdiv_lt : a / 2 ^ k < 2 ^ S := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (ha ▸ hr.hsp src)
  exact ⟨_, by rw [urn hsd, urs], urs,
    by rw [urn hdt1.symm, urn hst1.symm, urn ht12, urs],
    by rw [urn hdt2.symm, urn hst2.symm, urs],
    fun x h1 h2 h3 h4 => by rw [urn h2, urn h1, urn h4, urn h3],
    hr.trans hd (inSpace_update (inSpace_update (inSpace_update (inSpace_update hr.hsp p2)
      p2) hdiv_lt) hdst_lt)⟩

/-- `Reach` combinator executing `cmpEqBlock`. -/
theorem Reach.doCmpEq {H : RuzzoATM} {n S t pc qEq qNe : Nat} {c₀ : Cfg H.numRegs}
    {r : Fin H.numRegs → Nat} {r₁ r₂ tmp₁ tmp₂ : Fin H.numRegs} {v₁ v₂ : Nat}
    (hr : Reach H n S c₀ t pc r) (ht12 : tmp₁ ≠ tmp₂)
    (h1t1 : r₁ ≠ tmp₁) (h2t1 : r₂ ≠ tmp₁) (h1t2 : r₁ ≠ tmp₂) (h2t2 : r₂ ≠ tmp₂)
    (hb : HasBlock H pc (cmpEqBlock r₁ r₂ tmp₁ tmp₂ pc qEq qNe))
    (hv1 : r r₁ = v₁) (hv2 : r r₂ = v₂) :
    ∃ t' ≤ 7 * max (bitWidth v₁) (bitWidth v₂) + 4, ∃ r',
      (∀ x, x ≠ tmp₁ → x ≠ tmp₂ → r' x = r x) ∧
      Reach H n S c₀ (t + t') (if v₁ = v₂ then qEq else qNe) r' := by
  obtain ⟨t', _, _, ht', hu1, hu2, hd⟩ := cmpEqBlock_spec ht12 h1t1 h2t1 h1t2 h2t2 hb r hr.hsp
  rw [hv1, hv2] at ht' hd
  exact ⟨t', ht', _, fun x h1 h2 => by rw [urn h2, urn h1],
    hr.trans hd (inSpace_update (inSpace_update hr.hsp hu1) hu2)⟩

/-- `Reach` combinator executing `cmpLtBlock`. -/
theorem Reach.doCmpLt {H : RuzzoATM} {n S t pc qLt qGe : Nat} {c₀ : Cfg H.numRegs}
    {r : Fin H.numRegs → Nat} {r₁ r₂ tmp₁ tmp₂ flag : Fin H.numRegs} {v₁ v₂ : Nat}
    (hr : Reach H n S c₀ t pc r) (hS : 1 ≤ S)
    (ht12 : tmp₁ ≠ tmp₂) (ht1f : tmp₁ ≠ flag) (ht2f : tmp₂ ≠ flag)
    (h1t1 : r₁ ≠ tmp₁) (h2t1 : r₂ ≠ tmp₁) (h1t2 : r₁ ≠ tmp₂) (h2t2 : r₂ ≠ tmp₂)
    (h1f : r₁ ≠ flag) (h2f : r₂ ≠ flag)
    (hb : HasBlock H pc (cmpLtBlock r₁ r₂ tmp₁ tmp₂ flag pc qLt qGe))
    (hv1 : r r₁ = v₁) (hv2 : r r₂ = v₂) :
    ∃ t' ≤ 8 * max (bitWidth v₁) (bitWidth v₂) + 6, ∃ r',
      (∀ x, x ≠ tmp₁ → x ≠ tmp₂ → x ≠ flag → r' x = r x) ∧
      Reach H n S c₀ (t + t') (if v₁ < v₂ then qLt else qGe) r' := by
  obtain ⟨t', _, _, _, ht', hu1, hu2, huf, hd⟩ :=
    cmpLtBlock_spec ht12 ht1f ht2f h1t1 h2t1 h1t2 h2t2 h1f h2f hb r hr.hsp hS
  rw [hv1, hv2] at ht' hd
  exact ⟨t', ht', _, fun x h1 h2 h3 => by rw [urn h3, urn h2, urn h1],
    hr.trans hd (inSpace_update (inSpace_update (inSpace_update hr.hsp hu1) hu2) huf)⟩

private theorem Reach.doLtPow2 {H : RuzzoATM} {n S t pc : Nat} {c₀ : Cfg H.numRegs}
    {r : Fin H.numRegs → Nat} {src bnd tmp cnt : Fin H.numRegs} {qLt qGe sv bv : Nat}
    (hr : Reach H n S c₀ t pc r) (hb : HasBlock H pc (checkLtPow2Block src bnd tmp cnt pc qLt qGe))
    (hs : r src = sv) (hbv : r bnd = bv) (hbt : bnd ≠ tmp := by exact nf) (htc : tmp ≠ cnt := by exact nf) :
    ∃ r', (∀ x, x ≠ tmp → x ≠ cnt → r' x = r x) ∧
      Reach H n S c₀ (t + (3 * bv + 4)) (if sv < 2 ^ bv then qLt else qGe) r' := by
  have hd := checkLtPow2Block_spec (n := n) (S := S) hbt htc hb r hr.hsp
  rw [hs, hbv] at hd
  exact ⟨_, fun x h1 h2 => by rw [urn h2, urn h1],
    hr.trans hd (inSpace_update (inSpace_update hr.hsp
      (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (hs ▸ hr.hsp src))) (Nat.two_pow_pos S))⟩

private theorem Reach.doCheckConst {H : RuzzoATM} {n S t pc : Nat} {c₀ : Cfg H.numRegs}
    {r : Fin H.numRegs → Nat} {tmp : Fin H.numRegs} {k qEq qNe v : Nat}
    (hr : Reach H n S c₀ t pc r) (hb : HasBlock H pc (checkConstLoop tmp k pc qEq qNe)) (hv : r tmp = v) :
    ∃ t' ≤ 2 * k + 1, ∃ r', (∀ x, x ≠ tmp → r' x = r x) ∧
      Reach H n S c₀ (t + t') (if v = k then qEq else qNe) r' := by
  obtain ⟨t', ht', hd⟩ := checkConstLoop_spec k pc qEq qNe n S r hb hr.hsp
  rw [hv] at hd
  exact ⟨t', ht', _, fun x hx => urn hx,
    hr.trans hd (inSpace_update hr.hsp (Nat.lt_of_le_of_lt (Nat.sub_le v k) (hv ▸ hr.hsp tmp)))⟩

/-- `Reach` combinator executing `pcDispChain`. -/
theorem Reach.doPcDisp {H : RuzzoATM} {n S t pc : Nat} {c₀ : Cfg H.numRegs}
    {r : Fin H.numRegs → Nat} {tmp : Fin H.numRegs} {stride k offTab qOob v : Nat}
    (hr : Reach H n S c₀ t pc r) (hb : HasBlock H pc (pcDispChain tmp stride k pc offTab qOob)) (hv : r tmp = v) :
    ∃ t' ≤ 2 * k + 1, ∃ r', (∀ x, x ≠ tmp → r' x = r x) ∧
      Reach H n S c₀ (t + t') (if v < k then offTab + stride * v else qOob) r' := by
  obtain ⟨t', ht', hd⟩ := pcDispChain_spec k pc offTab qOob n S r hb hr.hsp
  rw [hv] at hd
  exact ⟨t', ht', _, fun x hx => urn hx,
    hr.trans hd (inSpace_update hr.hsp (Nat.lt_of_le_of_lt (Nat.sub_le v k) (hv ▸ hr.hsp tmp)))⟩

/-- `Reach` combinator executing `checkRegsPow2Chain`. -/
theorem Reach.doCheckPow2 {H : RuzzoATM} {n S t pc : Nat} {c₀ : Cfg H.numRegs}
    {r : Fin H.numRegs → Nat} {bnd tmp cnt : Fin H.numRegs} {regAt : Nat → Fin H.numRegs}
    {k qFail bndV : Nat} (hr : Reach H n S c₀ t pc r)
    (hbt : bnd ≠ tmp) (hbc : bnd ≠ cnt) (htc : tmp ≠ cnt) (hreg : ∀ a, regAt a ≠ tmp ∧ regAt a ≠ cnt)
    (hb : HasBlock H pc (checkRegsPow2Chain bnd tmp cnt regAt 0 k pc qFail))
    (hk_pos : 0 < k) (hbv : r bnd = bndV) :
    ∃ t' ≤ k * (3 * bndV + 4), ∃ r', r' cnt = 0 ∧ (∀ x, x ≠ tmp → x ≠ cnt → r' x = r x) ∧
      Reach H n S c₀ (t + t') (if ∀ j < k, r (regAt j) < 2 ^ bndV then pc + 6 * k else qFail) r' := by
  obtain ⟨t', u, ht', hu, hd⟩ := checkRegsPow2Chain_spec hbt hbc htc hreg k 0 pc qFail n S r hb hr.hsp
  rw [hbv] at ht' hd; simp only [Nat.zero_add, show ¬ k = 0 by omega, ↓reduceIte] at hd
  exact ⟨t', ht', _, urs,
    fun x h1 h2 => by rw [urn h2, urn h1],
    hr.trans hd (inSpace_update (inSpace_update hr.hsp hu) (Nat.two_pow_pos S))⟩

/-- `Reach` combinator executing `zeroRegsChain`. -/
theorem Reach.doZeroRegs {H : RuzzoATM} {n S t pc : Nat} {c₀ : Cfg H.numRegs}
    {r : Fin H.numRegs → Nat} {regAt : Nat → Fin H.numRegs} {k : Nat}
    (hr : Reach H n S c₀ t pc r) (hb : HasBlock H pc (zeroRegsChain regAt 0 k pc))
    (hinj : ∀ a b, a < k → b < k → regAt a = regAt b → a = b) :
    ∃ r', (∀ j < k, r' (regAt j) = 0) ∧ (∀ x, (∀ j < k, x ≠ regAt j) → r' x = r x) ∧
      Reach H n S c₀ (t + k) (pc + k) r' := by
  obtain ⟨r', h1, h2, hsp', hd⟩ := zeroRegsChain_spec k 0 pc n S r hb hr.hsp (by simpa using hinj)
  exact ⟨r', fun j hj => by simpa using h1 j hj, fun x hx => h2 x (by simpa using hx), hr.trans hd hsp'⟩

private theorem Reach.doUnpack {H : RuzzoATM} {n S t pc : Nat} {c₀ : Cfg H.numRegs}
    {r : Fin H.numRegs → Nat} {src cnt tmp1 tmp2 : Fin H.numRegs} {regAt : Nat → Fin H.numRegs}
    {k a w : Nat} (hr : Reach H n S c₀ t pc r)
    (hreg : ∀ a, regAt a ≠ src ∧ regAt a ≠ cnt ∧ regAt a ≠ tmp1 ∧ regAt a ≠ tmp2)
    (hb : HasBlock H pc (unpackRegsChain src cnt tmp1 tmp2 regAt 0 k pc))
    (ha : r src = a) (hw : r cnt = w)
    (hzero : ∀ j < k, r (regAt j) = 0) (hfit : 2 ^ w ≤ 2 ^ S)
    (hinj : ∀ a b, a < k → b < k → regAt a = regAt b → a = b)
    (hst1 : src ≠ tmp1 := by exact nf) (hst2 : src ≠ tmp2 := by exact nf) (ht12 : tmp1 ≠ tmp2 := by exact nf)
    (hcs : cnt ≠ src := by exact nf) (hct1 : cnt ≠ tmp1 := by exact nf) (hct2 : cnt ≠ tmp2 := by exact nf) :
    ∃ r', r' src = a / 2 ^ (k * w) ∧ (∀ j < k, r' (regAt j) = unpackReg w a j) ∧
      (∀ x, x ≠ src → x ≠ tmp1 → x ≠ tmp2 → (∀ j < k, x ≠ regAt j) → r' x = r x) ∧
      Reach H n S c₀ (t + k * (10 * w + 5)) (pc + 15 * k) r' := by
  obtain ⟨r', h1, h2, h3, hsp', hd⟩ := unpackRegsChain_spec hst1 hst2 ht12 hcs hct1 hct2 hreg
    k 0 pc n S r hb hr.hsp (by simpa using hzero) (by rw [hw]; exact hfit) (by simpa using hinj)
  rw [ha] at h1 h2; rw [hw] at h1 h2 hd
  exact ⟨r', h1, fun j hj => by simpa using h2 j hj,
    fun x h1' h2' h3' hj => h3 x h1' h2' h3' (by simpa using hj), hr.trans hd hsp'⟩

/-- `Reach` combinator executing `packRegsChain`. -/
theorem Reach.doPack {H : RuzzoATM} {n S t pc : Nat} {c₀ : Cfg H.numRegs}
    {r : Fin H.numRegs → Nat} {dst cnt tmp1 tmp2 : Fin H.numRegs} {regAt : Nat → Fin H.numRegs}
    {k b w : Nat} (hr : Reach H n S c₀ t pc r)
    (hdt1 : dst ≠ tmp1) (hdt2 : dst ≠ tmp2) (ht12 : tmp1 ≠ tmp2)
    (hcd : cnt ≠ dst) (hct1 : cnt ≠ tmp1) (hct2 : cnt ≠ tmp2)
    (hreg : ∀ a, regAt a ≠ dst ∧ regAt a ≠ cnt ∧ regAt a ≠ tmp1 ∧ regAt a ≠ tmp2)
    (hb : HasBlock H pc (packRegsChain dst cnt tmp1 tmp2 regAt 0 k pc))
    (hbv : r dst = b) (hw : r cnt = w)
    (hlt : ∀ j : Fin k, r (regAt j.1) < 2 ^ w) (hfit : 2 ^ (k * w) * (b + 1) ≤ 2 ^ S)
    (hinj : ∀ a b, a < k → b < k → regAt a = regAt b → a = b) :
    ∃ r', r' dst = packRegs w (fun j : Fin k => r (regAt j.1)) + 2 ^ (k * w) * b ∧
      (∀ x, x ≠ dst → x ≠ tmp1 → x ≠ tmp2 → (∀ j < k, x ≠ regAt j) → r' x = r x) ∧
      Reach H n S c₀ (t + k * (10 * w + 5)) (pc + 15 * k) r' := by
  obtain ⟨r', h1, h2, hsp', hd⟩ := packRegsChain_spec hdt1 hdt2 ht12 hcd hct1 hct2 hreg
    k 0 pc n S r hb hr.hsp (by intro j; rw [Nat.zero_add, hw]; exact hlt j)
    (by rw [hbv, hw]; exact hfit) (by simpa using hinj)
  rw [hbv] at h1; rw [hw] at h1 hd
  exact ⟨r', by simpa using h1, fun x h1' h2' h3' hj => h2 x h1' h2' h3' (by simpa using hj), hr.trans hd hsp'⟩

/-- Invariant holding precomputed circuit-geometry parameters in host registers `0..15`. -/
structure HasParams (E : AtmECEnv) (regs : Fin E.H.numRegs → Nat) : Prop where
  hrN : regs E.rN = E.n
  hrTag : regs E.rTag = encodeECQueryRegs E.q 1
  hrG : regs E.rG = encodeECQueryRegs E.q 2
  hrPCode : regs E.rPCode = encodeECQueryRegs E.q 3
  hrPLen : regs E.rPLen = encodeECQueryRegs E.q 4
  hrH : regs E.rH = encodeECQueryRegs E.q 5
  hrKPar : regs E.rKPar = encodeECQueryRegs E.q 6
  hrKT : regs E.rKT = E.kTv
  hrS0 : regs E.rS0 = E.S0v
  hrQB : regs E.rQB = E.qBv
  hrKB : regs E.rKB = E.kBv
  hrB : regs E.rB = E.Bv
  hrW : regs E.rW = E.Wv

/-- Frame preservation lemma for `HasParams`. -/
theorem HasParams.pres {E : AtmECEnv} {r₁ r₂ : Fin E.H.numRegs → Nat}
    (hp : E.HasParams r₁) (h : ∀ r : Fin E.H.numRegs, r.1 ≤ 13 → r.1 ≠ 8 → r₂ r = r₁ r) :
    E.HasParams r₂ where
  hrN := (h _ bl (nat_ne_of_beq_false rfl)).trans hp.hrN
  hrTag := (h _ bl (nat_ne_of_beq_false rfl)).trans hp.hrTag
  hrG := (h _ bl (nat_ne_of_beq_false rfl)).trans hp.hrG
  hrPCode := (h _ bl (nat_ne_of_beq_false rfl)).trans hp.hrPCode
  hrPLen := (h _ bl (nat_ne_of_beq_false rfl)).trans hp.hrPLen
  hrH := (h _ bl (nat_ne_of_beq_false rfl)).trans hp.hrH
  hrKPar := (h _ bl (nat_ne_of_beq_false rfl)).trans hp.hrKPar
  hrKT := (h _ bl (nat_ne_of_beq_false rfl)).trans hp.hrKT
  hrS0 := (h _ bl (nat_ne_of_beq_false rfl)).trans hp.hrS0
  hrQB := (h _ bl (nat_ne_of_beq_false rfl)).trans hp.hrQB
  hrKB := (h _ bl (nat_ne_of_beq_false rfl)).trans hp.hrKB
  hrB := (h _ bl (nat_ne_of_beq_false rfl)).trans hp.hrB
  hrW := (h _ bl (nat_ne_of_beq_false rfl)).trans hp.hrW

/-- Update preservation lemma for `HasParams` above register `15`. -/
theorem HasParams.upd {E : AtmECEnv} {r : Fin E.H.numRegs → Nat}
    (hp : E.HasParams r) {dst : Fin E.H.numRegs} (hd : 14 ≤ dst.1) (v : Nat) :
    E.HasParams (updateReg r dst v) :=
  hp.pres fun _ hx _ => urn (ne_of_le13 hx hd)

private theorem HasParams.hp_upd {E : AtmECEnv} {r : Fin E.H.numRegs → Nat}
    (hp : E.HasParams r) {dst : E.Rg} (v : Nat)
    (hd : Nat.ble 14 dst.1 = true := by rfl) :
    E.HasParams (updateReg r dst v) :=
  hp.upd (Nat.le_of_ble_eq_true hd) v

private theorem hp_pres2 {E : AtmECEnv} {r₁ r₂ : Fin E.H.numRegs → Nat}
    (hp : E.HasParams r₁) {a b : E.Rg} (ho : ∀ x, x ≠ a → x ≠ b → r₂ x = r₁ x)
    (ha : 14 ≤ a.1 := by exact bl)
    (hb : 14 ≤ b.1 := by exact bl) : E.HasParams r₂ :=
  hp.pres fun _ hr _ => ho _ (ne_of_le13 hr ha) (ne_of_le13 hr hb)

private theorem hp_pres3 {E : AtmECEnv} {r₁ r₂ : Fin E.H.numRegs → Nat}
    (hp : E.HasParams r₁) {a b c : E.Rg} (ho : ∀ x, x ≠ a → x ≠ b → x ≠ c → r₂ x = r₁ x)
    (ha : 14 ≤ a.1 := by exact bl) (hb : 14 ≤ b.1 := by exact bl)
    (hc : 14 ≤ c.1 := by exact bl) : E.HasParams r₂ :=
  hp.pres fun _ hr _ => ho _ (ne_of_le13 hr ha) (ne_of_le13 hr hb) (ne_of_le13 hr hc)

private theorem hp_pres4 {E : AtmECEnv} {r₁ r₂ : Fin E.H.numRegs → Nat}
    (hp : E.HasParams r₁) {a b c d : E.Rg}
    (ho : ∀ x, x ≠ a → x ≠ b → x ≠ c → x ≠ d → r₂ x = r₁ x)
    (ha : 14 ≤ a.1 := by exact bl) (hb : 14 ≤ b.1 := by exact bl)
    (hc : 14 ≤ c.1 := by exact bl)
    (hd : 14 ≤ d.1 := by exact bl) : E.HasParams r₂ :=
  hp.pres fun _ hr _ => ho _ (ne_of_le13 hr ha) (ne_of_le13 hr hb) (ne_of_le13 hr hc) (ne_of_le13 hr hd)

/-- Base host-register invariant preserved throughout `atmPathBlock` execution. -/
structure HasPathBase (E : AtmECEnv) (regs : Fin E.H.numRegs → Nat) : Prop where
  hrN : regs E.rN = E.n
  hrH : regs E.rH = encodeECQueryRegs E.q 5
  hrKT : regs E.rKT = E.kTv
  hrS0 : regs E.rS0 = E.S0v
  hrQB : regs E.rQB = E.qBv
  hrB : regs E.rB = E.Bv
  hrW : regs E.rW = E.Wv

/-- Restrict `HasParams` to `HasPathBase` prior to entering `atmPathBlock`. -/
theorem HasParams.toPathBase {E : AtmECEnv} {r : Fin E.H.numRegs → Nat}
    (hp : E.HasParams r) : E.HasPathBase r :=
  ⟨hp.hrN, hp.hrH, hp.hrKT, hp.hrS0, hp.hrQB, hp.hrB, hp.hrW⟩

/-- Frame preservation lemma for `HasPathBase`. -/
theorem HasPathBase.pres {E : AtmECEnv} {r₁ r₂ : Fin E.H.numRegs → Nat}
    (hb : E.HasPathBase r₁) (h : ∀ r : Fin E.H.numRegs, r.1 ≤ 13 → r.1 ≠ 3 → r₂ r = r₁ r) :
    E.HasPathBase r₂ where
  hrN := (h _ bl (nat_ne_of_beq_false rfl)).trans hb.hrN
  hrH := (h _ bl (nat_ne_of_beq_false rfl)).trans hb.hrH
  hrKT := (h _ bl (nat_ne_of_beq_false rfl)).trans hb.hrKT
  hrS0 := (h _ bl (nat_ne_of_beq_false rfl)).trans hb.hrS0
  hrQB := (h _ bl (nat_ne_of_beq_false rfl)).trans hb.hrQB
  hrB := (h _ bl (nat_ne_of_beq_false rfl)).trans hb.hrB
  hrW := (h _ bl (nat_ne_of_beq_false rfl)).trans hb.hrW

/-- Update preservation lemma for `HasPathBase` outside `{0..2, 6..8, 11, 14..15}`. -/
theorem HasPathBase.upd {E : AtmECEnv} {r : Fin E.H.numRegs → Nat}
    (hb : E.HasPathBase r) {dst : Fin E.H.numRegs} (hd : 14 ≤ dst.1 ∨ dst = E.rPCode) (v : Nat) :
    E.HasPathBase (updateReg r dst v) :=
  hb.pres fun _ hx hnp => urn (Fin.ne_of_val_ne fun heq => by
    rcases hd with h14 | rfl <;> [omega; exact hnp (by dsimp [rPCode] at heq; exact heq)])

private theorem runParam_boot (E : AtmECEnv) :
    ∃ (t : Nat) (rP0 : E.Rg → Nat),
      t ≤ E.subT.cT * E.L + E.subS.cT * E.L + E.subT.dT + E.subS.dT + 3 ∧
      (∀ r : E.Rg, r.1 ≤ 8 →
        rP0 r = (if r = E.rKT then E.kTv else if r = E.rS then E.Sv else (initQueryCfg E.H.numRegs E.q).2 r)) ∧
      rP0 E.rKT = E.kTv ∧ rP0 E.rS = E.Sv ∧ rP0 E.rN = E.n ∧
      E.IS (E.oP0, rP0) ∧
      E.DR t (initQueryCfg E.H.numRegs E.q) (E.oP0, rP0) := by
  have hb_S' : E.q.bitSize ≤ E.S' := by change E.b ≤ E.S'; have := le_max_left E.b E.L; dsimp [S']; omega
  have hS_T : E.subT.cS * logBound (atmCircuitSize E.M E.kT E.S) E.x.length + E.subT.dS ≤ E.S' := by
    rw [E.hx_len]; change E.subT.cS * E.L + E.subT.dS ≤ E.S'
    have := le_max_left (E.subT.cS * E.L + E.subT.dS) (E.subS.cS * E.L + E.subS.dS); dsimp [S']; omega
  have hS_S : E.subS.cS * logBound (atmCircuitSize E.M E.kT E.S) E.x.length + E.subS.dS ≤ E.S' := by
    rw [E.hx_len]; change E.subS.cS * E.L + E.subS.dS ≤ E.S'
    have := le_max_right (E.subT.cS * E.L + E.subT.dS) (E.subS.cS * E.L + E.subS.dS); dsimp [S']; omega
  have s0 : E.Rc (initQueryCfg E.H.numRegs E.q) 0 0 (initQueryCfg E.H.numRegs E.q).2 :=
    Reach.refl fun r => by
      dsimp [initQueryCfg]; split_ifs with hr
      · exact Nat.lt_of_lt_of_le (encodeECQueryRegs_lt_two_pow_bitSize E.q ⟨r.1, hr⟩)
          (Nat.pow_le_pow_right (by omega) hb_S')
      · exact Nat.two_pow_pos _
  have sBoot := s0.goto E.p0
  obtain ⟨tT, rT, htT, hrT_out, hrT_oth, hspT, sT⟩ :=
    E.subT.embed (H := E.H) (n := E.x.length) (S' := E.S') E.mapT_inj E.hbT _ hS_T (inSpace_pc sBoot.hsp)
  rw [E.hx_len] at htT hrT_out
  have sCT := (sBoot.trans sT hspT).copy (g? E.hbCopyT 0) hrT_out
  obtain ⟨tS, rS_end, htS, hrS_out, hrS_oth, hspS, sS⟩ :=
    E.subS.embed (H := E.H) (n := E.x.length) (S' := E.S') E.mapS_inj E.hbS _ hS_S sCT.hsp
  rw [E.hx_len] at htS hrS_out
  have sCS := (sCT.trans sS hspS).copy (g? E.hbCopyS 0) hrS_out
  have hnotMap : ∀ (r : E.Rg), r.1 < 30 + E.M.numRegs → (∀ i, E.mapT i ≠ r) ∧ (∀ i, E.mapS i ≠ r) :=
    fun r hr => ⟨fun i h => by have := congrArg Fin.val h; dsimp [mapT] at this; omega,
      fun i h => by have := congrArg Fin.val h; dsimp [mapS] at this; omega⟩
  have hrP0_lt9 : ∀ r : E.Rg, r.1 ≤ 8 →
      sCS.r r = (if r = E.rKT then E.kTv else if r = E.rS then E.Sv else (initQueryCfg E.H.numRegs E.q).2 r) := by
    intro r hr; dsimp [Reach.r]; by_cases hS : r = E.rS
    · subst hS; rw [urs]; simp; rfl
    · by_cases hKT : r = E.rKT
      · subst hKT; rw [urn hS, hrS_oth _ (hnotMap _ (by dsimp; omega)).2, urs]; simp; rfl
      · simp only [hKT, hS, ↓reduceIte]
        rw [urn hS, hrS_oth r (hnotMap r (by omega)).2, urn hKT,
          hrT_oth r (hnotMap r (by omega)).1]
  have hrP0_N : sCS.r E.rN = E.n := by
    rw [hrP0_lt9 E.rN (by dsimp; omega)]
    simp [rN, rKT, rS, Fin.ext_iff, initQueryCfg, queryArity, n, ECQuery.inputLen]; cases E.q <;> rfl
  have hL_T : logBound (atmCircuitSize E.M E.kT E.S) E.n = E.L := rfl; rw [hL_T] at htT htS
  exact ⟨_, sCS.r, by omega, hrP0_lt9, by simpa [rKT, rS] using hrP0_lt9 E.rKT (by dsimp; omega),
    by simpa [rKT, rS] using hrP0_lt9 E.rS (by dsimp; omega), hrP0_N, sCS.hsp, sCS.run⟩

private theorem runParam_mid_time {tB tBW1 tBW2 cT1 cT2 L dT1 dT2 R cB qB kT kB bwn Bv M : Nat}
    (htB : tB ≤ cT1 * L + cT2 * L + dT1 + dT2 + 3) (htBW1 : tBW1 ≤ 4 * L + 3) (htBW2 : tBW2 ≤ 4 * kB + 3)
    (hMC_L : M ≤ 3 * R * L + 2 * R) (hkB_L : kB ≤ L) (hkT_L : kT ≤ L) (hbwn : bwn ≤ L) (hBv_L : Bv ≤ L) :
    tB + 1 + tBW1 + (3 * bwn + 2) + 1 + (3 * (cB + 2) + 2) + 1 + 1 + (3 * kT + 2) + 1 + (3 * (qB + 2) + 2) +
        tBW2 + 1 + (3 * kB + 2) + 1 + (3 * Bv + 2) + 1 + M ≤
      cT1 * L + cT2 * L + (3 * R + 20) * L + dT1 + dT2 + 3 * (cB + 2) + 3 * (qB + 2) + 2 * R + 52 := by
  have hBW2 : tBW2 ≤ 4 * L + 3 := Nat.le_trans htBW2 (Nat.add_le_add_right (Nat.mul_le_mul_left 4 hkB_L) 3)
  have h1 : 3 * bwn ≤ 3 * L := Nat.mul_le_mul_left 3 hbwn; have h2 : 3 * kT ≤ 3 * L := Nat.mul_le_mul_left 3 hkT_L
  have h3 : 3 * kB ≤ 3 * L := Nat.mul_le_mul_left 3 hkB_L; have h4 : 3 * Bv ≤ 3 * L := Nat.mul_le_mul_left 3 hBv_L
  rw [nat_mul_add_mul 3 R 20 L]; exact Nat.le_trans (by omega : _ ≤
    (cT1 * L + cT2 * L + dT1 + dT2 + 3) + 1 + (4 * L + 3) + (3 * L + 2) + 1 + (3 * (cB + 2) + 2) +
    1 + 1 + (3 * L + 2) + 1 + (3 * (qB + 2) + 2) + (4 * L + 3) + 1 + (3 * L + 2) + 1 + (3 * L + 2) +
    1 + (3 * R * L + 2 * R)) (by omega)

private theorem runParam_mid (E : AtmECEnv) :
    ∃ (t : Nat) (rTB : E.Rg → Nat),
      t ≤ E.subT.cT * E.L + E.subS.cT * E.L + (3 * E.M.numRegs + 20) * E.L +
          E.subT.dT + E.subS.dT + 3 * (E.M.constBound + 2) + 3 * (E.qBv + 2) + 2 * E.M.numRegs + 52 ∧
      (∀ r : E.Rg, r.1 ≤ 12 → rTB r = if r.1 ≤ 9 then
        (if r = E.rS0 then E.S0v else if r.1 < 9 then
          (if r.1 < queryArity then
            (if hqA : r.1 < queryArity then encodeECQueryRegs E.q ⟨r.1, hqA⟩ else 0)
           else if r = E.rKT then E.kTv else E.Sv) else 0)
        else if r = E.rQB then E.qBv else if r = E.rKB then E.kBv else E.Bv) ∧
      rTB E.rW = E.Wv ∧ rTB E.rRW = E.RWv ∧ E.IS (E.oP0 + 42 + 4 * E.M.numRegs, rTB) ∧
      E.DR t (initQueryCfg E.H.numRegs E.q) (E.oP0 + 42 + 4 * E.M.numRegs, rTB) := by
  have hL := E.totalBits_succ_le_L
  obtain ⟨hTB_def, hRW_def, hW_def, hW_le, hkB_le, hB_gt, htot_lt⟩ := E.totalBits_bounds
  obtain ⟨hW_L, hS0_L, hkT_L, hqB_L, hkB_L, hBv2⟩ := E.totalBits_le_parts
  obtain ⟨tB, rP0, htB, hrP0_lt9, hrP0_KT, hrP0_S, hrP0_N, hspP0, sBoot⟩ := E.runParam_boot
  have hbP1 : HasBlock E.H E.oP0 (atmParamPart1 E.M E.H.numRegs E.hR_H E.oP0) := by
    have h := E.hbParam; unfold atmParamBlock at h; exact h.append_left
  unfold atmParamPart1 at hbP1
  have h15 := hbP1.append_left; have h14 := h15.append_left; have h13 := h14.append_left
  have h12 := h13.append_left; have h11 := h12.append_left; have h10 := h11.append_left
  have h9 := h10.append_left; have h8 := h9.append_left; have h7 := h8.append_left
  have h6 := h7.append_left; have h5 := h6.append_left; have h4 := h5.append_left
  have h3 := h4.append_left; have h2 := h3.append_left; have h1 := h2.append_left
  have hbwn : bitWidth E.n ≤ E.L := bitWidth_le_logBound E.Z E.n
  have hS0v : E.S0v = E.Sv + bitWidth E.n + E.M.constBound + 2 := rfl
  have hbv_t : bitWidth (E.S0v + E.kTv + E.qBv + 2) = E.kBv := rfl
  have hS_lt : E.Sv + bitWidth E.n ≤ E.totalBitsv + 1 := by rw [hS0v] at hW_def; omega
  have hCB_lt : E.M.constBound + 2 ≤ E.totalBitsv + 1 := by rw [hS0v] at hW_def; omega
  have hQB_lt : atmQBits E.M + 2 ≤ E.totalBitsv + 1 := by change E.qBv + 2 ≤ _; omega
  have hM_lt : E.S0v + E.kTv + (E.qBv + 2) ≤ E.totalBitsv + 1 := by omega
  have s1 := (⟨hspP0, sBoot⟩ : E.Rc (initQueryCfg E.H.numRegs E.q) tB E.oP0 rP0).copy
    (g? h1 0) hrP0_S
  have hbwn_lt : bitWidth E.n < 2 ^ E.S' :=
    Nat.lt_trans (Nat.lt_of_le_of_lt hbwn Nat.lt_two_pow_self) (E.pow_le_pow_S' (le_refl _))
  obtain ⟨tBW1, htBW1, r2, hr2_T1, _, hr2_o, s2⟩ := s1.doBW (a := E.n)
    (hba h2.append_right) (by rw [un, hrP0_N]) hbwn_lt
  obtain ⟨r3, hr3_S0, _, hr3_o, s3⟩ := s2.doAdd (a := E.Sv) (b := bitWidth E.n)
    (hba h3.append_right) (by rw [hr2_o _ nf nf, urs]) hr2_T1 (E.val_lt_pow_S' hS_lt)
  have s10 := s3.setConst (pat h4.append_right 0) (E.val_lt_pow_S' hCB_lt)
  obtain ⟨r15, hr15_S0, _, hr15_o, s15⟩ := s10.doAdd (a := E.Sv + bitWidth E.n)
    (b := E.M.constBound + 2) (hba h5.append_right)
    (by rw [un, hr3_S0]) urs (vp E)
  have hr15_S0' : r15 E.rS0 = E.S0v := by rw [hr15_S0, hS0v]; omega
  have h15_lt9 : ∀ r : E.Rg, r.1 ≤ 9 → r15 r = if r = E.rS0 then E.S0v else rP0 r := fun r hr => by
    by_cases hS0 : r = E.rS0
    · subst hS0; exact hr15_S0'
    · have hne : r.1 ≠ 9 := fun h => hS0 (Fin.ext (by simpa [rS0] using h))
      rw [hr15_o r (nfin hne) nfin, upd_ne _,
        hr3_o r (nfin hne) nfin,
        hr2_o r nfin nfin, upd_ne _]; simp [hS0]
  have s17 := (s15.setConst (pat h6.append_right 0)
    (E.val_lt_pow_S' (Nat.le_trans (Nat.le_add_right _ 2) hQB_lt))).copy
    (pat h6.append_right 1) (by rw [un, hr15_S0'])
  obtain ⟨r21, hr21_T1, _, hr21_o, s21⟩ := s17.doAdd (a := E.S0v) (b := E.kTv) (hba h7.append_right) (by rw [urs])
    (by rw [un, un, h15_lt9 E.rKT bl]; simp [rKT, rS0, hrP0_KT])
    (vp E)
  have s22 := s21.setConst (pat h8.append_right 0) (E.val_lt_pow_S' hQB_lt)
  obtain ⟨r26, hr26_T1, _, hr26_o, s26⟩ := s22.doAdd (a := E.S0v + E.kTv) (b := E.qBv + 2)
    (hba h9.append_right) (by rw [un, hr21_T1]) urs (E.val_lt_pow_S' hM_lt)
  have hr26_T1' : r26 E.rTmp1 = E.S0v + E.kTv + E.qBv + 2 := by rw [hr26_T1]; omega
  obtain ⟨tBW2, htBW2, r31, hr31_KB, _, hr31_o, s31⟩ := s26.doBW (a := E.S0v + E.kTv + E.qBv + 2)
    (hba h10.append_right) hr26_T1' (vp E)
  have hr31_KB' : r31 E.rKB = E.kBv := by rw [hr31_KB, hbv_t]
  have s32 := s31.setConst (pat h11.append_right 0) (vp E)
  obtain ⟨r36, hr36_B, _, hr36_o, s36⟩ := s32.doShl (a := 1) (b := E.kBv)
    (hba h12.append_right) urs (by rw [un, hr31_KB'])
    (by rw [Nat.one_mul]; exact E.pow_le_pow_S' hkB_L)
  have hr36_B' : r36 E.rB = E.Bv := by rw [hr36_B, Nat.one_mul]; rfl
  have h36_9 : ∀ r : E.Rg, r.1 ≤ 9 → r36 r = if r = E.rS0 then E.S0v else rP0 r := fun r hr => by
    rw [hr36_o r nfin nfin, upd_ne _,
      hr31_o r nfin nfin,
      hr26_o r nfin nfin, upd_ne _,
      hr21_o r nfin nfin, upd_ne _,
      upd_ne _, h15_lt9 r hr]
  have hr36_QB : r36 E.rQB = E.qBv := by
    rw [hr36_o _ nf nf, un, hr31_o _ nf nf, hr26_o _ nf nf, un, hr21_o _ nf nf, un, urs]; rfl
  have hr36_KB : r36 E.rKB = E.kBv := by rw [hr36_o _ nf nf, un, hr31_KB']
  have s37 := s36.copy (pat h13.append_right 0)
    (v := E.S0v) (by rw [h36_9 E.rS0 bl]; simp)
  obtain ⟨r41, hr41_W, _, hr41_o, s41⟩ := s37.doAdd (a := E.S0v) (b := E.Bv)
    (hba h14.append_right) urs (by rw [un, hr36_B']) (vp E)
  have hr41_W' : r41 E.rW = E.Wv := hr41_W.trans rfl
  have s42 := s41.setConst (pat h15.append_right 0) p2
  obtain ⟨rTB, hrTB_RW, hrTB_o, sTB⟩ := s42.doAddMult (a := 0) (b := E.Wv)
    (hba hbP1.append_right) urs (by rw [un, hr41_W'])
    (by rw [Nat.zero_add]; exact E.val_lt_pow_S' (by omega))
  have hrTB_RW' : rTB E.rRW = E.RWv := by rw [hrTB_RW, Nat.zero_add]; exact hRW_def.symm
  have hMC_L : E.M.numRegs * (3 * E.Wv + 2) ≤ 3 * E.M.numRegs * E.L + 2 * E.M.numRegs :=
    nat_mul_linear_le le_rfl hW_L
  rw [hbv_t] at htBW2
  have htBW1_L : tBW1 ≤ 4 * E.L + 3 := Nat.le_trans htBW1 (Nat.add_le_add_right (Nat.mul_le_mul_left 4 hbwn) 3)
  have hBv_L : E.Bv ≤ E.L := by omega
  refine ⟨_, rTB, runParam_mid_time (cB := E.M.constBound) (qB := E.qBv) htB htBW1_L htBW2 hMC_L hkB_L hkT_L hbwn hBv_L,
    fun r hr => ?_, by rw [hrTB_o _ nf nf, un, hr41_W'], hrTB_RW', sTB.hsp, sTB.run⟩
  rw [hrTB_o r nfin nfin, upd_ne _,
    hr41_o r nfin nfin, upd_ne _]
  by_cases h9 : r.1 ≤ 9
  · simp only [h9, ↓reduceIte, h36_9 r h9]; by_cases hS0 : r = E.rS0
    · simp [hS0]
    · simp only [hS0, ↓reduceIte]
      have hlt9 : r.1 < 9 := Nat.lt_of_le_of_ne h9 (fun h => hS0 (Fin.ext (by simpa [rS0] using h)))
      have hlt8 : r.1 ≤ 8 := by omega
      simp only [hlt9, ↓reduceIte, hrP0_lt9 r hlt8, rKT, rS, initQueryCfg, Fin.ext_iff]; dsimp only [queryArity] at *
      by_cases hqA : r.1 < 7
      · simp [hqA, show r.1 ≠ 7 by omega, show r.1 ≠ 8 by omega]
      · rcases (show r.1 = 7 ∨ r.1 = 8 by omega) with h | h <;> simp [h]
  · simp only [h9, ↓reduceIte]; rcases (show r.1 = 10 ∨ r.1 = 11 ∨ r.1 = 12 by omega) with h | h | h
    · have heq : r = E.rQB := Fin.ext h; subst heq; simp [hr36_QB]
    · have heq : r = E.rKB := Fin.ext h; subst heq; simp [rQB, Fin.ext_iff, hr36_KB]
    · have heq : r = E.rB := Fin.ext h; subst heq; simp [rQB, rKB, Fin.ext_iff, hr36_B']

private theorem runParam_time {tM cT1 cT2 L R dT1 dT2 cB qB RW : Nat}
    (htM : tM ≤ cT1 * L + cT2 * L + (3 * R + 20) * L + dT1 + dT2 + 3 * (cB + 2) + 3 * (qB + 2) + 2 * R + 52)
    (hRW_L : RW ≤ L) (hqB_L : qB ≤ L) :
    tM + 1 + (3 * RW + 2) + 1 + (3 * (qB + 1) + 2) + 1 + 1 ≤
      cT1 * L + cT2 * L + (3 * R + 26) * L + dT1 + dT2 + 3 * (cB + 2) + 3 * (qB + 2) + 2 * R + 66 := by
  have h1 := nat_mul_add_mul 3 R 20 L
  have h2 := nat_mul_add_mul 3 R 26 L
  omega

/-- Execution specification for the parameter-computation phase (`atmParamBlock`). -/
theorem runParam (E : AtmECEnv) :
    ∃ (t : Nat) (regs : Fin E.H.numRegs → Nat),
      t ≤ E.subT.cT * E.L + E.subS.cT * E.L + (3 * E.M.numRegs + 26) * E.L +
          E.subT.dT + E.subS.dT + 3 * (E.M.constBound + 2) + 3 * (E.qBv + 2) +
          2 * E.M.numRegs + 66 ∧
      (∀ i : Fin queryArity, regs ⟨i.1, by
          have hi := i.2; dsimp [queryArity] at hi; have := E.hR_H; omega⟩ =
        encodeECQueryRegs E.q i) ∧
      regs E.rKT = E.kTv ∧ regs E.rS = E.Sv ∧ regs E.rS0 = E.S0v ∧
      regs E.rQB = E.qBv ∧ regs E.rKB = E.kBv ∧ regs E.rB = E.Bv ∧
      regs E.rW = E.Wv ∧ regs E.rRW = E.RWv ∧ regs E.rTotalBits = E.totalBitsv ∧
      regs E.rWork = E.totalBitsv + 1 ∧
      Cfg.InSpace E.S' (E.oRoute, regs) ∧
      E.H.DetRunsTo E.x.length E.S' t (initQueryCfg E.H.numRegs E.q) (E.oRoute, regs) := by
  have hL := E.totalBits_succ_le_L
  obtain ⟨hTB_def, hRW_def, hW_def, hW_le, hkB_le, hB_gt, htot_lt⟩ := E.totalBits_bounds
  obtain ⟨hW_L, hS0_L, hkT_L, hqB_L, hkB_L, hBv2⟩ := E.totalBits_le_parts
  obtain ⟨tM, rTB, htM, hrTB_12, hrTB_W, hrTB_RW, hspM, sM⟩ := E.runParam_mid
  have hbP2 : HasBlock E.H (E.oP0 + 42 + 4 * E.M.numRegs)
      (atmParamPart2 E.M E.H.numRegs E.hR_H (E.oP0 + 42 + 4 * E.M.numRegs) E.oRoute) := by
    have h := E.hbParam; unfold atmParamBlock at h
    exact hb_at h.append_right (by simp only [atmParamPart1_length]; omega)
  unfold atmParamPart2 at hbP2
  have h20 := hbP2.append_left; have h19 := h20.append_left; have h18 := h19.append_left; have h17 := h18.append_left
  have sTB1 := (⟨hspM, sM⟩ : E.Rc (initQueryCfg E.H.numRegs E.q) tM _ rTB).copy
    (g? h17 0) (v := E.kTv) (by
      simpa [rKT, rS0, Fin.ext_iff] using hrTB_12 E.rKT bl)
  obtain ⟨rTB5, hrTB5_TB, _, hrTB5_o, sTB5⟩ := sTB1.doAdd (a := E.kTv) (b := E.RWv)
    (hba h18.append_right) urs (by rw [un, hrTB_RW]) (vp E)
  have sTB6 := sTB5.setConst (pat h19.append_right 0)
    (E.val_lt_pow_S' (by rw [show atmQBits E.M = E.qBv from rfl]; omega))
  obtain ⟨rTB10, hrTB10_TB, _, hrTB10_o, sTB10⟩ := sTB6.doAdd (a := E.kTv + E.RWv) (b := E.qBv + 1)
    (hba h20.append_right) (by rw [un, hrTB5_TB]) urs
    (vp E)
  have sEnd := (sTB10.copy (pat hbP2.append_right 0) hrTB10_TB).inc
    (pat hbP2.append_right 1) (v := E.totalBitsv + 1) (by rw [urs]; omega)
    (E.val_lt_pow_S' (le_refl _))
  have hEnd_13 : ∀ r : E.Rg, r.1 ≤ 13 → sEnd.r r = rTB r := fun r hr => by
    dsimp [Reach.r]
    rw [upd_ne _, upd_ne _,
      hrTB10_o r nfin nfin, upd_ne _,
      hrTB5_o r nfin nfin, upd_ne _]
  have h12t : ∀ {r : E.Rg}, Nat.ble r.1 12 = true → sEnd.r r = rTB r := fun h =>
    hEnd_13 _ (Nat.le_trans (Nat.le_of_ble_eq_true h) (Nat.le_succ 12))
  refine ⟨_, sEnd.r, runParam_time htM (by omega) hqB_L, fun i => ?_,
    by simpa [rKT, rS0, queryArity] using (h12t rfl).trans (hrTB_12 E.rKT bl),
    by simpa [rS, rS0, rKT, queryArity] using (h12t rfl).trans (hrTB_12 E.rS bl),
    by simpa [rS0] using (h12t rfl).trans (hrTB_12 E.rS0 bl),
    by simpa [rQB, rS0, queryArity] using (h12t rfl).trans (hrTB_12 E.rQB bl),
    by simpa [rKB, rQB, rS0, queryArity] using (h12t rfl).trans (hrTB_12 E.rKB bl),
    by simpa [rB, rKB, rQB, rS0, queryArity] using (h12t rfl).trans (hrTB_12 E.rB bl),
    (hEnd_13 E.rW bl).trans hrTB_W,
    by dsimp [Reach.r]; (repeat rw [u_ne _]); rw [hrTB10_o _ nf nf, un, hrTB5_o _ nf nf, un, hrTB_RW],
    by dsimp [Reach.r]; (repeat rw [u_ne _]); rw [hrTB10_TB]; omega,
    by dsimp [Reach.r]; rw [urs], sEnd.hsp, sEnd.run⟩
  · have hi := i.2; dsimp [queryArity] at hi; have hR_H := E.hR_H; let rI : E.Rg := ⟨i.1, by omega⟩
    rw [hEnd_13 rI (by dsimp [rI]; omega), hrTB_12 rI (by dsimp [rI]; omega)]
    simp [rI, rS0, show i.1 ≤ 9 by omega, show i.1 < 9 by omega,
      show rI ≠ E.rS0 from Fin.ext_iff.not.mpr (by dsimp [rI]; omega), hi]

private theorem runRoute_time1 {tA bv L b : Nat} (htA : tA ≤ 8 * L + 8 * b + 18) (hbv : bv ≤ L) :
    tA + (3 * bv + 4) + 1 + 1 ≤ 11 * L + 15 * b + 30 := by omega

private theorem runRoute_time2 {tA bv tEq L b : Nat}
    (htA : tA ≤ 8 * L + 8 * b + 18) (hbv : bv ≤ L) (htEq : tEq ≤ 7 * b + 6) :
    tA + (3 * bv + 4) + 1 + 1 + tEq ≤ 11 * L + 15 * b + 30 := by omega

/-- Execution specification for query validation and routing (`atmRouteBlock`). -/
theorem runRoute (E : AtmECEnv) (regs : Fin E.H.numRegs → Nat)
    (hp : E.HasParams regs) (hrTB : regs E.rTotalBits = E.totalBitsv)
    (hrW : regs E.rWork = E.totalBitsv + 1) (hsp : Cfg.InSpace E.S' (E.oRoute, regs)) :
    ∃ (t : Nat) (regs' : Fin E.H.numRegs → Nat),
      t ≤ 11 * E.L + 15 * E.b + 30 ∧
      ((extendedConnLang (atmCircuitFamily E.M E.kT E.S) E.Z E.q = false ∧
          Cfg.InSpace E.S' (1, regs') ∧ E.H.DetRunsTo E.x.length E.S' t (E.oRoute, regs) (1, regs')) ∨
       (extendedConnLang (atmCircuitFamily E.M E.kT E.S) E.Z E.q = true ∧
          Cfg.InSpace E.S' (2, regs') ∧ E.H.DetRunsTo E.x.length E.S' t (E.oRoute, regs) (2, regs')) ∨
       (encodeECQueryRegs E.q 2 < E.Z E.n ∧
          (match E.q with
            | .gateKind _ _ _ => True
            | .path n' _ p _ => 1 ≤ p.length ∧ p.length ≤ bitWidth (E.Z n')) ∧
          E.HasParams regs' ∧ Cfg.InSpace E.S' (E.oUnp, regs') ∧
          E.H.DetRunsTo E.x.length E.S' t (E.oRoute, regs) (E.oUnp, regs'))) := by
  have hbR := E.hbRoute; unfold atmRouteBlock at hbR; let oCheckLtG := E.oRoute + 17
  have hbR4 := hbR.append_left; have hbR3 := hbR4.append_left
  have hbR2 := hbR3.append_left; have hbR0 := hbR2.append_left
  have hbRLtPow : HasBlock E.H oCheckLtG
      (checkLtPow2Block E.rG E.rTotalBits E.rTmp1 E.rTmp2 oCheckLtG (oCheckLtG + 6) 1) :=
    hb_at hbR3.append_right (by simp [oCheckLtG])
  have hbRPost : HasBlock E.H (oCheckLtG + 6)
      [.branchZero E.rTag E.oUnp (oCheckLtG + 7), .branchZero E.rPLen (oCheckLtG + 8) E.oUnp] :=
    hb_at hbR4.append_right (by simp [oCheckLtG])
  have hbRCmpEq : HasBlock E.H (oCheckLtG + 8) (cmpEqBlock E.rG E.rH E.rTmp1 E.rTmp2 (oCheckLtG + 8) 2 1) :=
    hb_at hbR.append_right (by simp [oCheckLtG])
  have hS1 : 1 ≤ E.S' := by have := E.L_le_S'; omega
  have hCheckG : ∀ (rA : E.Rg → Nat) (tA : Nat), tA ≤ 8 * E.L + 8 * E.b + 18 →
      E.HasParams rA → rA E.rTotalBits = E.totalBitsv →
      E.Rc (E.oRoute, regs) tA oCheckLtG rA →
      (match E.q with | .gateKind _ _ _ => True | .path n' _ p _ => p.length ≤ bitWidth (E.Z n')) →
      ∃ (t : Nat) (regs' : E.Rg → Nat),
        t ≤ 11 * E.L + 15 * E.b + 30 ∧
        ((extendedConnLang (atmCircuitFamily E.M E.kT E.S) E.Z E.q = false ∧
            E.IS (1, regs') ∧ E.DR t (E.oRoute, regs) (1, regs')) ∨
         (extendedConnLang (atmCircuitFamily E.M E.kT E.S) E.Z E.q = true ∧
            E.IS (2, regs') ∧ E.DR t (E.oRoute, regs) (2, regs')) ∨
         (encodeECQueryRegs E.q 2 < E.Z E.n ∧
            (match E.q with
              | .gateKind _ _ _ => True
              | .path n' _ p _ => 1 ≤ p.length ∧ p.length ≤ bitWidth (E.Z n')) ∧
            E.HasParams regs' ∧ E.IS (E.oUnp, regs') ∧
            E.DR t (E.oRoute, regs) (E.oUnp, regs'))) := by
    intro rA tA htA hpA hrA_TB sA hplen
    obtain ⟨rB, hrB_o, sLtPow⟩ := sA.doLtPow2 (sv := encodeECQueryRegs E.q 2) (bv := E.totalBitsv)
      hbRLtPow hpA.hrG hrA_TB
    rw [show 2 ^ E.totalBitsv = E.Z E.n from rfl] at sLtPow
    have hpB : E.HasParams rB := hp_pres2 hpA hrB_o
    have hTB_L : E.totalBitsv ≤ E.L := by have := E.totalBits_succ_le_L; omega
    by_cases hg : encodeECQueryRegs E.q 2 < E.Z E.n
    · simp only [hg, ↓reduceIte] at sLtPow
      cases hq : E.q with
      | gateKind n' g k =>
        have sPost := sLtPow.bzT (g? hbRPost 0) (by rw [hpB.hrTag, hq]; rfl)
        exact ⟨_, rB, Nat.le_trans (Nat.le_succ _) (runRoute_time1 htA hTB_L),
          Or.inr (Or.inr ⟨by rwa [← hq], trivial, hpB, sPost.hsp, sPost.run⟩)⟩
      | path n' g p h =>
        rw [hq] at hplen
        have sPost0 := sLtPow.bzF (g? hbRPost 0) (by rw [hpB.hrTag, hq]; simp [encodeECQueryRegs])
        cases p with
        | nil =>
          have sPost1 := sPost0.bzT (g? hbRPost 1) (by rw [hpB.hrPLen, hq]; rfl)
          obtain ⟨tEq, htEq, rC, _, sEq⟩ := sPost1.doCmpEq (v₁ := g) (v₂ := h) nf nf nf nf nf hbRCmpEq
            (by rw [hpB.hrG, hq]; rfl) (by rw [hpB.hrH, hq]; rfl)
          have hb_eq : E.b = max 3 (max (bitWidth n') (max (bitWidth g) (max 0 (bitWidth h)))) := by
            simp [b, hq, ECQuery.bitSize]
          have hbg : bitWidth g ≤ E.b := by omega
          have hbh : bitWidth h ≤ E.b := by omega
          have hn' : n' = E.n := by dsimp [n]; simp [hq, ECQuery.inputLen]
          have hsz : g < (atmCircuit E.M E.kT E.S n').size := by
            rw [atmCircuit_size, hn']; exact (by simpa [encodeECQueryRegs, queryArity, hq] using hg : g < E.Z E.n)
          have hfp0 : (atmCircuit E.M E.kT E.S n').followPath g [] = some g := by
            unfold RuzzoCircuit.followPath; simp only [hsz, ↓reduceIte]
          have hec : extendedConnLang (atmCircuitFamily E.M E.kT E.S) E.Z E.q = decide (g = h) := by
            conv_lhs => rw [hq]; unfold extendedConnLang atmCircuitFamily
            simp only [List.length_nil, Nat.zero_le, hfp0, Option.some.injEq, true_and]
          by_cases hgh : g = h <;> simp only [hgh, ↓reduceIte] at sEq
          · exact ⟨_, rC, runRoute_time2 htA hTB_L (by omega),
              Or.inr (Or.inl ⟨by rw [← hq, hec]; simp [hgh], sEq.hsp, sEq.run⟩)⟩
          · exact ⟨_, rC, runRoute_time2 htA hTB_L (by omega),
              Or.inl ⟨by rw [← hq, hec]; simp [hgh], sEq.hsp, sEq.run⟩⟩
        | cons d ds =>
          have sPost1 := sPost0.bzF (g? hbRPost 1) (by rw [hpB.hrPLen, hq]; simp [encodeECQueryRegs])
          exact ⟨_, rB, runRoute_time1 htA hTB_L,
            Or.inr (Or.inr ⟨by rwa [← hq], ⟨Nat.succ_pos _, hplen⟩, hpB, sPost1.hsp, sPost1.run⟩)⟩
    · simp only [hg, ↓reduceIte] at sLtPow
      have hfail : extendedConnLang (atmCircuitFamily E.M E.kT E.S) E.Z E.q = false := by
        cases hq : E.q with
        | gateKind n' g k =>
          have hn' : n' = E.n := by dsimp [n]; simp [hq, ECQuery.inputLen]
          unfold extendedConnLang atmCircuitFamily; simp only [atmCircuit_size, hn', decide_eq_false_iff_not, not_and]
          exact fun h => False.elim (hg (by rw [hq]; exact h))
        | path n' g p h =>
          have hn' : n' = E.n := by dsimp [n]; simp [hq, ECQuery.inputLen]
          have hsz' : ¬ g < (atmCircuit E.M E.kT E.S n').size := by
            rw [atmCircuit_size, hn']; exact fun hh => hg (by rw [hq]; exact hh)
          have hfp : (atmCircuit E.M E.kT E.S n').followPath g p = none := by
            cases p <;> unfold RuzzoCircuit.followPath <;> try unfold RuzzoCircuit.followDir
            all_goals simp only [hsz', ↓reduceIte]
          unfold extendedConnLang atmCircuitFamily; simp [hfp]
      exact ⟨_, rB, Nat.le_trans (Nat.le_add_right _ 2) (runRoute_time1 htA hTB_L),
        Or.inl ⟨hfail, sLtPow.hsp, sLtPow.run⟩⟩
  have s0 : E.Rc (E.oRoute, regs) 0 E.oRoute regs := Reach.refl hsp
  have hbR0' : HasBlock E.H E.oRoute [.branchZero E.rTag oCheckLtG (E.oRoute + 1),
      .copy E.rTmp1 E.rTag (E.oRoute + 2), .dec E.rTmp1 (E.oRoute + 3),
      .branchZero E.rTmp1 (E.oRoute + 4) 1] := hbR0
  cases hq : E.q with
  | gateKind n' g k =>
    simpa [hq] using hCheckG regs 1 (by omega) hp hrTB
      (s0.bzT (g? hbR0' 0) (by rw [hp.hrTag, hq]; rfl)) (by simp [hq])
  | path n' g p h =>
    have s4 := (((s0.bzF (g? hbR0' 0) (by rw [hp.hrTag, hq]; simp [encodeECQueryRegs])).copy
      (g? hbR0' 1) (v := 1) (by rw [hp.hrTag, hq]; simp [encodeECQueryRegs])).dec
      (g? hbR0' 2) (v := 0) (by rw [urs])).bzT
      (g? hbR0' 3) urs
    obtain ⟨tLt, htLt, rA, hrA_o, sLt⟩ := s4.doCmpLt (v₁ := E.totalBitsv + 1) (v₂ := p.length)
      hS1 nf nf nf nf nf nf nf nf nf
      hbR2.append_right (by rw [updateReg_overwrite, un, hrW])
      (by rw [updateReg_overwrite, un, hp.hrPLen, hq]; rfl)
    have hpA : E.HasParams rA := hp_pres3 hp fun x h1 h2 h3 => by
      rw [hrA_o x h1 h2 h3, updateReg_overwrite, urn h1]
    have hrA_TB : rA E.rTotalBits = E.totalBitsv := by
      rw [hrA_o _ nf nf nf, updateReg_overwrite, un, hrTB]
    have hbw_w : bitWidth (E.totalBitsv + 1) ≤ E.L + 1 := by
      have := bitWidth_le_of_pos (show 0 < E.totalBitsv + 1 by omega); have := E.totalBits_succ_le_L; omega
    have hbw_p : bitWidth p.length ≤ E.b + 1 := by
      have := bitWidth_le_succ p.length
      have : p.length ≤ E.b := by
        have : E.b = max 3 (max (bitWidth n') (max (bitWidth g) (max p.length (bitWidth h)))) := by
          simp [b, hq, ECQuery.bitSize]
        omega
      omega
    have htLt_b : 0 + 1 + 1 + 1 + 1 + tLt ≤ 8 * E.L + 8 * E.b + 18 := by omega
    have hn' : n' = E.n := by dsimp [n]; simp [hq, ECQuery.inputLen]
    by_cases hlen : E.totalBitsv + 1 < p.length
    · simp only [hlen, ↓reduceIte] at sLt
      have hfail : extendedConnLang (atmCircuitFamily E.M E.kT E.S) E.Z E.q = false := by
        conv_lhs => rw [hq]; unfold extendedConnLang
        simp [show ¬ p.length ≤ bitWidth (E.Z n') by rw [hn', ← E.totalBits_succ_eq_bw]; omega]
      rw [← hq]; exact ⟨_, rA, Nat.le_trans htLt_b (by omega), Or.inl ⟨hfail, sLt.hsp, sLt.run⟩⟩
    · simp only [hlen, ↓reduceIte] at sLt
      rw [← hq]; exact hCheckG rA _ htLt_b hpA hrA_TB sLt
        (by rw [hq, hn']; dsimp only; rw [← E.totalBits_succ_eq_bw]; omega)

private theorem runUnpack_time {R L qB kNeg kT kB tm MC : Nat}
    (hMC : MC ≤ 10 * R * L + 5 * R) (hkNeg : kNeg ≤ 2) (hqB_L : qB ≤ L) (hkT_L : kT ≤ L)
    (hkB_L : kB ≤ L) (htm_L : tm ≤ L) :
    0 + R + 1 + 1 + MC + (10 * qB + 5) + 1 + kNeg + 1 + 1 + 1 + (10 * kT + 5) + 1 + 1 +
        (10 * kB + 5) + 1 + 1 + (10 * kB + 5) + 1 + (3 * tm + 2) + 1 ≤
      (10 * R + 53) * L + 6 * R + 36 := by
  rw [nat_mul_add_mul 10 R 53 L]; omega

/-- Execution specification for gate-index unpacking (`atmUnpackBlock`). -/
theorem runUnpack (E : AtmECEnv) (regs : Fin E.H.numRegs → Nat)
    (hp : E.HasParams regs) (hg : encodeECQueryRegs E.q 2 < E.Z E.n)
    (hsp : Cfg.InSpace E.S' (E.oUnp, regs)) :
    ∃ (t : Nat) (regs' : Fin E.H.numRegs → Nat),
      let d := decAtmGate E.Wv E.qBv E.M.numRegs (encodeECQueryRegs E.q 2)
      t ≤ (10 * E.M.numRegs + 53) * E.L + 6 * E.M.numRegs + 36 ∧
      E.HasParams regs' ∧
      (∀ j (hj : j < E.M.numRegs), regs' (E.regAt j) = d.2.2.2 ⟨j, hj⟩) ∧
      regs' E.rCurT = d.1 ∧ regs' E.rIsNeg = d.2.1.toNat ∧ regs' E.rCurPC = d.2.2.1 ∧
      d.1 < 2 ^ E.kTv ∧ regs' E.rRemT = (2 ^ E.kTv - 1) - d.1 ∧
      regs' E.rTModB = d.1 % E.Bv ∧ regs' E.rModRem = (E.Bv - 1) - (d.1 % E.Bv) ∧
      regs' E.rBound = E.S0v + (d.1 % E.Bv) ∧
      Cfg.InSpace E.S' ((if encodeECQueryRegs E.q 1 = 0 then E.oGK else E.oPathInit), regs') ∧
      E.H.DetRunsTo E.x.length E.S' t (E.oUnp, regs)
        ((if encodeECQueryRegs E.q 1 = 0 then E.oGK else E.oPathInit), regs') := by
  have hL := E.totalBits_succ_le_L
  obtain ⟨hW_L, hS0_L, hkT_L, hqB_L, hkB_L, hBv2⟩ := E.totalBits_le_parts
  obtain ⟨hTB_def, _, hW_def, hW_le, hkB_le, hB_gt, htot_lt⟩ := E.totalBits_bounds
  let u0 := E.oUnp + E.M.numRegs + 2; let u1 := E.oUnp + 16 * E.M.numRegs + 2
  let u2 := u1 + 15; let u3 := u2 + 5; let u4 := u3 + 16; let u5 := u4 + 17; let u6 := u5 + 17
  obtain ⟨hbZ, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9, hb10, hb11, pBranch⟩ :=
    atmUnpackBlock_parts E.hbUnp
  obtain ⟨rZ, hrZ_z, hrZ_o, sZ⟩ := (Reach.refl (n := E.x.length) hsp).doZeroRegs
    hbZ (fun a b ha hb => E.regAt_inj ha hb)
  have hrZ_pres : ∀ r : E.Rg, r.1 < 30 → rZ r = regs r := fun r hr =>
    hrZ_o r (fun j _ => E.ctrl_ne_regAt hr j)
  have hpZ : E.HasParams rZ := hp.pres fun r hr _ => hrZ_pres r (Nat.lt_of_le_of_lt hr dc)
  let g := encodeECQueryRegs E.q 2
  have sH2 := ((sZ.setConst (g? hb1 0) p2).copy
    (g? hb1 1) (v := g) (by rw [un]; exact hpZ.hrG))
  have hpH2 : E.HasParams sH2.r := (hpZ.hp_upd _).hp_upd _
  have hpowW : 2 ^ E.Wv ≤ 2 ^ E.S' := p2l (by have := E.L_le_S'; omega)
  obtain ⟨rU, hrU_src, hrU_sl, hrU_o, sU⟩ := sH2.doUnpack (a := g) (w := E.Wv) (fun _ => ⟨cns, cns, cns, cns⟩)
    hb2 urs hpH2.hrW
    (fun j hj => by
      rw [urn (E.ctrl_ne_regAt' j).symm,
        urn (E.ctrl_ne_regAt' j).symm]
      exact hrZ_z j hj)
    hpowW (fun a b ha hb => E.regAt_inj ha hb)
  have sU' := sU
  rw [show E.oUnp + E.M.numRegs + 2 + 15 * E.M.numRegs = u1 by dsimp [u0, u1]; omega] at sU'
  have hrU_lt30 : ∀ r : E.Rg, r.1 < 30 → r ≠ E.rWork → r ≠ E.rTmp1 → r ≠ E.rTmp2 → rU r = sH2.r r :=
    fun r hr h1 h2 h3 => hrU_o r h1 h2 h3 (fun j _ heq => by have := (E.regAt_bounds j).1; rw [heq] at hr; omega)
  have hpU : E.HasParams rU := hpH2.pres fun r hr _ =>
    hrU_lt30 r (Nat.lt_of_le_of_lt hr dc) (ne_of_le13 hr) (ne_of_le13 hr) (ne_of_le13 hr)
  let q1 := g / 2 ^ (E.M.numRegs * E.Wv); let pc := q1 % 2 ^ E.qBv; let q2 := q1 / 2 ^ E.qBv
  let isNeg := q2 % 2 == 1; let t := q2 / 2
  obtain ⟨rU2, hrU2_W, hrU2_PC, _, _, hrU2_o, sU2⟩ := sU'.doPeel (a := q1) (b := 0) (k := E.qBv)
    nf nf nf nf nf nf nf nf nf nf hb3 hrU_src
    (by rw [hrU_lt30 E.rCurPC lt30 nf nf nf]; exact (un).trans urs)
    hpU.hrQB (by
      rw [Nat.zero_add, Nat.mul_one]; exact p2l (by have := E.L_le_S'; omega))
  rw [Nat.mul_zero, Nat.zero_add] at hrU2_PC
  have sN0 := sU2.setConst (g? hb4 0) p2
  have hsp2 : 2 ≤ 2 ^ E.S' := by
    simpa using Nat.pow_le_pow_right (by omega : 0 < 2) (by have := E.L_le_S'; omega : 1 ≤ E.S')
  have sN3 : ∃ k ≤ 2, E.Rc (E.oUnp, regs) (sN0.t + k) (u2 + 3)
      (updateReg rU2 E.rIsNeg isNeg.toNat) := by
    have hrN0_W : sN0.r E.rWork = q2 := (un).trans hrU2_W
    by_cases hodd : q2 % 2 = 1
    · have his : isNeg = true := by simp [isNeg, hodd]
      have s2 := (sN0.boO (g? hb4 1) (by change sN0.r E.rWork % 2 = 1; rw [hrN0_W, hodd])).setConst
        (g? hb4 2) (by omega)
      rw [updateReg_overwrite] at s2; exact ⟨2, le_refl _, by simpa [his] using s2⟩
    · have hev : q2 % 2 = 0 := by omega
      have his : isNeg = false := by simp [isNeg, hev]
      exact ⟨1, by omega, by
        simpa [his] using sN0.boE (g? hb4 1) (by change sN0.r E.rWork % 2 = 0; rw [hrN0_W, hev])⟩
  obtain ⟨kNeg, hkNeg, sNeg⟩ := sN3
  have sU3 := ((sNeg.shr (g? hb4 3) (v := t) (by rw [un, hrU2_W])).copy
    (g? hb4 4) (v := t) urs).setConst (g? hb4 5) p2
  have ht_lt_kT : t < 2 ^ E.kTv := by
    have hg' : g < 2 ^ (E.M.numRegs * E.Wv) * (2 ^ E.qBv * (2 * 2 ^ E.kTv)) := by
      have hexp : E.totalBitsv = E.M.numRegs * E.Wv + (E.qBv + (1 + E.kTv)) := by omega
      have hZ : E.Z E.n = 2 ^ E.totalBitsv := rfl
      rw [hZ, hexp, Nat.pow_add, Nat.pow_add, Nat.pow_add, Nat.pow_one] at hg; exact hg
    have hq2 : q2 < 2 * 2 ^ E.kTv := Nat.div_lt_of_lt_mul (Nat.div_lt_of_lt_mul hg'); dsimp [t]; omega
  have hpU3 : E.HasParams sU3.r := ((((hp_pres4 hpU hrU2_o).hp_upd _).hp_upd _).hp_upd _).hp_upd _
  obtain ⟨rU4, _, hrU4_RT, _, _, hrU4_o, sU4⟩ := sU3.doNot (a := t) (k := E.kTv) hb5 (by rw [un, un, urs]) hpU3.hrKT
    urs (p2l (by have := E.L_le_S'; omega))
  rw [Nat.mod_eq_of_lt ht_lt_kT] at hrU4_RT
  have hpU4 : E.HasParams rU4 := hp_pres4 hpU3 hrU4_o
  have sU4b := (sU4.copy (g? hb6 0) (v := t) (by
    rw [hrU4_o E.rCurT nf nf nf nf, un, urs])).setConst (g? hb6 1) p2
  have hpU4b : E.HasParams sU4b.r := (hpU4.hp_upd _).hp_upd _
  have hpowB : 2 ^ E.kBv ≤ 2 ^ E.S' := p2l (by have := E.L_le_S'; omega)
  let tm := t % E.Bv
  obtain ⟨rU5, _, hrU5_TM, _, _, hrU5_o, sU5⟩ := sU4b.doPeel (a := t) (b := 0) (k := E.kBv)
    nf nf nf nf nf nf nf nf nf nf hb7 (by rw [un, urs]) urs hpU4b.hrKB
    (by rw [Nat.zero_add, Nat.mul_one]; exact hpowB)
  rw [Nat.mul_zero, Nat.zero_add] at hrU5_TM
  have hpU5 : E.HasParams rU5 := hp_pres4 hpU4b hrU5_o
  have sU5b := (sU5.copy (g? hb8 0) hrU5_TM).setConst (g? hb8 1) p2
  have hpU5b : E.HasParams sU5b.r := (hpU5.hp_upd _).hp_upd _
  obtain ⟨rU6, _, hrU6_MR, _, _, hrU6_o, sU6⟩ := sU5b.doNot (a := tm) (k := E.kBv) hb9
    (by change updateReg (updateReg rU5 E.rWork tm) E.rModRem 0 E.rWork = tm; rw [un, urs])
    hpU5b.hrKB urs hpowB
  rw [show tm % 2 ^ E.kBv = tm from Nat.mod_eq_of_lt (Nat.mod_lt _ p2)] at hrU6_MR
  have hpU6 : E.HasParams rU6 := hp_pres4 hpU5b hrU6_o
  have sU6a := sU6.copy (g? hb10 0) hpU6.hrS0
  have hBnd_lt : E.S0v + tm < 2 ^ E.S' :=
    E.val_lt_pow_S' (by have : tm < E.Bv := Nat.mod_lt _ p2; omega)
  obtain ⟨rEnd1, hrEnd1_Bnd, _, hrEnd1_o, sEnd1⟩ := sU6a.doAdd (a := E.S0v) (b := tm) hb11 urs
    (by rw [un, hrU6_o E.rTModB nf nf nf nf, un, un]; exact hrU5_TM) hBnd_lt
  have hpEnd : E.HasParams rEnd1 := hp_pres2 (hpU6.hp_upd _) hrEnd1_o
  have hpc_next : (if rEnd1 E.rTag == 0 then E.oGK else E.oPathInit) =
      if encodeECQueryRegs E.q 1 = 0 then E.oGK else E.oPathInit := by
    rw [hpEnd.hrTag]; by_cases h0 : encodeECQueryRegs E.q 1 = 0 <;> simp [h0]
  have sEnd := sEnd1.step (by rw [E.H.stepNext_branchZero pBranch, hpc_next]) (inSpace_pc sEnd1.hsp)
  have hMC : E.M.numRegs * (10 * E.Wv + 5) ≤ 10 * E.M.numRegs * E.L + 5 * E.M.numRegs :=
    nat_mul_linear_le le_rfl hW_L
  have htm_L : tm ≤ E.L := by have : tm < E.Bv := Nat.mod_lt _ p2; omega
  have h19_eq : ∀ r : E.Rg, notIn r.1 [16, 17, 20, 21, 22, 23, 27, 28] →
      rEnd1 r = updateReg rU2 E.rIsNeg isNeg.toNat r := fun r hn => by
    rcases hn with ⟨h16, h17, h20, h21, h22, h23, h27, h28, _⟩
    rw [hrEnd1_o r (nfin h23) (nfin h27), upd_ne _ h23.symm,
      hrU6_o r (nfin h16) (nfin h22) (nfin h27) (nfin h28), upd_ne _ h22.symm, upd_ne _ h16.symm,
      hrU5_o r (nfin h16) (nfin h21) (nfin h27) (nfin h28), upd_ne _ h21.symm, upd_ne _ h16.symm,
      hrU4_o r (nfin h16) (nfin h20) (nfin h27) (nfin h28), upd_ne _ h20.symm, upd_ne _ h17.symm, upd_ne _ h16.symm]
  have ht_tot : sEnd.t ≤ (10 * E.M.numRegs + 53) * E.L + 6 * E.M.numRegs + 36 :=
    runUnpack_time hMC hkNeg hqB_L hkT_L hkB_L htm_L
  refine ⟨_, rEnd1, ht_tot, hpEnd, fun j hj => ?_, ?_, ?_, ?_, ht_lt_kT, ?_, ?_, ?_, hrEnd1_Bnd, sEnd.hsp, sEnd.run⟩
  · have hb := (E.regAt_bounds j).1
    rw [h19_eq (E.regAt j) (notIn_ge30 hb rfl), urn cns,
      hrU2_o (E.regAt j) cns cns
        cns cns]
    simpa [decAtmGate] using hrU_sl j hj
  · rw [hrEnd1_o E.rCurT nf nf, un, hrU6_o E.rCurT nf nf nf nf]; repeat rw [u_ne _]
    rw [hrU5_o E.rCurT nf nf nf nf]; (repeat rw [u_ne _]); rw [hrU4_o E.rCurT nf nf nf nf, un, urs]; rfl
  · rw [h19_eq E.rIsNeg ni, urs]; rfl
  · rw [h19_eq E.rCurPC ni, un, hrU2_PC]; rfl
  · rw [hrEnd1_o E.rRemT nf nf, un, hrU6_o E.rRemT nf nf nf nf]; repeat rw [u_ne _]
    rw [hrU5_o E.rRemT nf nf nf nf]; (repeat rw [u_ne _]); rw [hrU4_RT]; rfl
  · rw [hrEnd1_o E.rTModB nf nf, un, hrU6_o E.rTModB nf nf nf nf]; (repeat rw [u_ne _]); rw [hrU5_TM]; rfl
  · rw [hrEnd1_o E.rModRem nf nf, un, hrU6_MR]; rfl

/-- Evaluate `(atmCircuitGate ...).kind` for active non-negated gates. -/
theorem atmCircuitGate_active_false_kind (E : AtmECEnv) {t pc : Nat}
    {sRegs : Fin E.M.numRegs → Nat} (hact : atmGateActive E.M E.kT E.S E.n t false pc sRegs)
    (ht1 : t + 1 < 2 ^ E.kTv) (hpc_lt : pc < 2 ^ E.qBv) (hsW : ∀ i, sRegs i < 2 ^ E.Wv) :
    (atmCircuitGate E.M E.kT E.S E.n (encAtmGate E.Wv E.qBv t false pc sRegs)).kind =
      match E.M.prog[pc]? with
      | some .accept => .constTrue
      | some .reject | none => .constFalse
      | some (.checkInputBit idx isExp oob) =>
        if sRegs idx < E.n then if isExp then .input (sRegs idx) else .notGate
        else if oob then .constTrue else .constFalse
      | some (.branchUniv _ _) => .andGate
      | some _ => .orGate := by
  have hdec := decAtmGate_encAtmGate (W := E.Wv) (qBits := E.qBv) (t := t) (isNeg := false) hpc_lt hsW
  have hw : atmSlotWidth E.M E.kT E.S E.n = E.Wv := rfl
  have hqB : atmQBits E.M = E.qBv := rfl
  have ht1' : t + 1 < 2 ^ E.kT E.n := ht1
  unfold atmCircuitGate; dsimp only; rw [hw, hqB, hdec]
  simp only [hact, ↓reduceIte, Bool.false_eq_true]
  cases E.M.prog[pc]? with
  | none => simp [ht1']
  | some ins =>
    cases ins with
    | checkInputBit _ _ _ => simp [ht1']; split_ifs <;> rfl
    | _ => simp [ht1']

private theorem runConstKindExit (E : AtmECEnv) (o oChkZ tag n' g : Nat) (k expected : GateType)
    (htag : tag < 5) (henc : encodeGateType expected = (tag, 0)) (hq : E.q = .gateKind n' g k)
    (pCopy : E.H.prog[o]? = some (.copy E.rTmp1 E.rH (o + 1)))
    (hbC : HasBlock E.H (o + 1) (checkConstLoop E.rTmp1 tag (o + 1) oChkZ 1))
    (pChkZ : E.H.prog[oChkZ]? = some (.branchZero E.rKPar 2 1))
    (regs : E.Rg → Nat) (hp : E.HasParams regs) (hsp : E.IS (o, regs)) :
    ∃ (t : Nat) (regs' : E.Rg → Nat), t ≤ 11 ∧
      E.IS (if k = expected then 2 else 1, regs') ∧
      E.DR t (o, regs) (if k = expected then 2 else 1, regs') := by
  let tk := encodeGateType k
  have s0 := (Reach.refl (n := E.x.length) hsp).copy pCopy (by rw [hp.hrH, hq]; rfl : regs E.rH = tk.1)
  obtain ⟨tC, htC, r2, hr2_o, sC⟩ := s0.doCheckConst (v := tk.1) hbC urs
  have hr2_K : r2 E.rKPar = tk.2 := by rw [hr2_o _ nfin, upd_ne _, hp.hrKPar, hq]; rfl
  have heqv : (tk.1 = tag ∧ tk.2 = 0) ↔ k = expected := by
    cases expected <;> simp [encodeGateType] at henc
    all_goals first
      | exact absurd htag (by rw [← henc.1]; decide)
      | (rcases henc with ⟨rfl, _⟩; cases k <;> simp [tk, encodeGateType])
  by_cases h1 : tk.1 = tag
  · simp only [h1, ↓reduceIte] at sC
    have hpc : (if (tk.2 == 0) = true then 2 else 1) = if k = expected then 2 else 1 := by
      by_cases h2 : tk.2 = 0 <;> simp [h2, ← heqv, h1]
    have sZ := sC.step (by rw [E.H.stepNext_branchZero pChkZ, hr2_K]) (inSpace_pc sC.hsp)
    rw [hpc] at sZ
    exact ⟨0 + 1 + tC + 1, r2, by omega, sZ.hsp, sZ.run⟩
  · simp only [h1, ↓reduceIte] at sC
    have hne : k ≠ expected := fun heq => h1 (by rw [← heqv] at heq; exact heq.1)
    exact ⟨1 + tC, r2, by omega, by simpa [hne] using sC.hsp, by simpa [hne] using sC.run⟩

private theorem runInputKindExit (E : AtmECEnv) (oInput n' g idx : Nat) (k : GateType)
    (hq : E.q = .gateKind n' g k)
    (pCopy : E.H.prog[oInput]? = some (.copy E.rTmp1 E.rH (oInput + 1)))
    (hbC : HasBlock E.H (oInput + 1) (checkConstLoop E.rTmp1 5 (oInput + 1) (oInput + 12) 1))
    (hbEq : HasBlock E.H (oInput + 12) (cmpEqBlock E.rWork E.rKPar E.rTmp1 E.rTmp2 (oInput + 12) 2 1))
    (regs : E.Rg → Nat) (hp : E.HasParams regs) (hrW : regs E.rWork = idx)
    (hidx_bw : bitWidth idx ≤ E.L) (hsp : E.IS (oInput, regs)) :
    ∃ (t : Nat) (regs' : E.Rg → Nat), t ≤ 7 * E.L + 7 * E.b + 16 ∧
      E.IS (if k = .input idx then 2 else 1, regs') ∧
      E.DR t (oInput, regs) (if k = .input idx then 2 else 1, regs') := by
  let tk := encodeGateType k
  have s0 := (Reach.refl (n := E.x.length) hsp).copy pCopy (by rw [hp.hrH, hq]; rfl : regs E.rH = tk.1)
  obtain ⟨tC, htC, r2, hr2_o, sC⟩ := s0.doCheckConst (v := tk.1) hbC urs
  have heqv : (tk.1 = 5 ∧ idx = tk.2) ↔ k = .input idx := by cases k <;> simp [tk, encodeGateType]; omega
  by_cases h5 : tk.1 = 5
  · simp only [h5, ↓reduceIte] at sC
    obtain ⟨tE, htE, r3, _, sEq⟩ := sC.doCmpEq (v₁ := idx) (v₂ := tk.2) nfin nfin nfin nfin nfin hbEq
      (by rw [hr2_o _ nfin, upd_ne _, hrW]) (by rw [hr2_o _ nfin, upd_ne _, hp.hrKPar, hq]; rfl)
    have hbw2 : bitWidth tk.2 ≤ E.b := by
      change bitWidth (encodeGateType k).2 ≤ E.b; dsimp [b]; rw [hq]
      exact le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
    have hmax : max (bitWidth idx) (bitWidth tk.2) ≤ E.L + E.b :=
      max_le (le_trans hidx_bw (Nat.le_add_right _ _)) (le_trans hbw2 (Nat.le_add_left _ _))
    have hpc : (if idx = tk.2 then 2 else 1) = if k = .input idx then 2 else 1 := by
      simp only [← heqv, h5, true_and]
    rw [hpc] at sEq; exact ⟨1 + tC + tE, r3, by omega, sEq.hsp, sEq.run⟩
  · simp only [h5, ↓reduceIte] at sC
    have hne : k ≠ .input idx := fun heq => h5 (by rw [← heqv] at heq; exact heq.1)
    exact ⟨1 + tC, r2, by omega, by simpa [hne] using sC.hsp, by simpa [hne] using sC.run⟩

/-- Inactive non-negated gates have kind `.constFalse`. -/
theorem atmGateKind_constFalse_of_inact (M : RuzzoATM) (kT S : Nat → Nat) (n g : Nat)
    (h : ((decAtmGate (atmSlotWidth M kT S n) (atmQBits M) M.numRegs g).2.1 = false ∧
          ¬ ((decAtmGate (atmSlotWidth M kT S n) (atmQBits M) M.numRegs g).1 + 1 < 2 ^ kT n)) ∨
        ¬ atmGateActive M kT S n (decAtmGate (atmSlotWidth M kT S n) (atmQBits M) M.numRegs g).1
          (decAtmGate (atmSlotWidth M kT S n) (atmQBits M) M.numRegs g).2.1
          (decAtmGate (atmSlotWidth M kT S n) (atmQBits M) M.numRegs g).2.2.1
          (decAtmGate (atmSlotWidth M kT S n) (atmQBits M) M.numRegs g).2.2.2) :
    ((atmCircuit M kT S n).gate g).kind = .constFalse := by
  change (atmCircuitGate M kT S n g).kind = _; unfold atmCircuitGate; dsimp only
  rcases h with ⟨hn, ht⟩ | ha <;> split_ifs <;> simp_all

/-- Negated gates have kind either `.input idx` or `.constFalse`. -/
theorem atmGateKind_neg (M : RuzzoATM) (kT S : Nat → Nat) (n g : Nat) (hR : 0 < M.numRegs)
    (hN : (decAtmGate (atmSlotWidth M kT S n) (atmQBits M) M.numRegs g).2.1 = true) :
    ((atmCircuit M kT S n).gate g).kind =
      .input ((decAtmGate (atmSlotWidth M kT S n) (atmQBits M) M.numRegs g).2.2.2 ⟨0, hR⟩) ∨
    ((atmCircuit M kT S n).gate g).kind = .constFalse := by
  change (atmCircuitGate M kT S n g).kind = _ ∨ (atmCircuitGate M kT S n g).kind = _
  unfold atmCircuitGate; dsimp only; simp only [hN, ↓reduceIte]
  split_ifs <;> simp_all

private theorem ite_true_of {α : Type*} {c : Prop} [Decidable c] {a b : α} (h : c) :
    (if c then a else b) = a := by
  cases ‹Decidable c› with
  | isTrue _ => rfl
  | isFalse hn => exact absurd h hn

private theorem ite_false_of {α : Type*} {c : Prop} [Decidable c] {a b : α} (h : ¬ c) :
    (if c then a else b) = b := by
  cases ‹Decidable c› with
  | isTrue ht => exact absurd ht h
  | isFalse _ => rfl

private theorem runGK_tC {tP tD tLt tZ t0 R L P : Nat}
    (htP : tP ≤ 3 * R * L + 4 * R) (htD : tD ≤ 2 * P + 1) (htLt : tLt ≤ 8 * L + 10)
    (htZ : tZ ≤ R - 1) (_hL : 3 ≤ L) (h1 : t0 ≤ 2 + tP + 1 + tD + tLt + tZ + 1) :
    t0 ≤ (3 * R + 16) * L + 5 * R + 2 * P + 30 := by
  have := nat_mul_add_mul 3 R 16 L; omega

private theorem runGK_tK {tP tD tLt tZ tK R L b P : Nat}
    (htP : tP ≤ 3 * R * L + 4 * R) (htD : tD ≤ 2 * P + 1) (htLt : tLt ≤ 8 * L + 10)
    (htZ : tZ ≤ R - 1) (htK : tK ≤ 7 * L + 7 * b + 16) (_hL : 3 ≤ L) :
    (2 + tP + 1 + tD + tLt + tZ + 1) + tK ≤ (3 * R + 16) * L + 7 * b + 5 * R + 2 * P + 45 := by
  have := nat_mul_add_mul 3 R 16 L; omega

/-- Execution specification for `gateKind` extended-connection queries (`atmGKBlock`). -/
theorem runGK (E : AtmECEnv) (n' g : Nat) (k : GateType) (hq : E.q = .gateKind n' g k)
    (regs : Fin E.H.numRegs → Nat) (hp : E.HasParams regs) (hg : encodeECQueryRegs E.q 2 < E.Z E.n)
    (hr_slots : ∀ j (hj : j < E.M.numRegs),
      regs (E.regAt j) = (decAtmGate E.Wv E.qBv E.M.numRegs g).2.2.2 ⟨j, hj⟩)
    (_hr_T : regs E.rCurT = (decAtmGate E.Wv E.qBv E.M.numRegs g).1)
    (hr_Neg : regs E.rIsNeg = (decAtmGate E.Wv E.qBv E.M.numRegs g).2.1.toNat)
    (hr_PC : regs E.rCurPC = (decAtmGate E.Wv E.qBv E.M.numRegs g).2.2.1)
    (ht_lt : (decAtmGate E.Wv E.qBv E.M.numRegs g).1 < 2 ^ E.kTv)
    (hr_RemT : regs E.rRemT = (2 ^ E.kTv - 1) - (decAtmGate E.Wv E.qBv E.M.numRegs g).1)
    (hr_Bnd : regs E.rBound = E.S0v + (decAtmGate E.Wv E.qBv E.M.numRegs g).1 % E.Bv)
    (hsp : Cfg.InSpace E.S' (E.oGK, regs)) :
    ∃ (t : Nat) (regs' : Fin E.H.numRegs → Nat),
      t ≤ (3 * E.M.numRegs + 16) * E.L + 7 * E.b + 5 * E.M.numRegs + 2 * E.M.prog.length + 45 ∧
      Cfg.InSpace E.S' (if extendedConnLang (atmCircuitFamily E.M E.kT E.S) E.Z E.q then 2 else 1, regs') ∧
      E.H.DetRunsTo E.x.length E.S' t (E.oGK, regs)
        (if extendedConnLang (atmCircuitFamily E.M E.kT E.S) E.Z E.q then 2 else 1, regs') := by
  have hbnd := E.totalBits_bounds
  have hL_ge3 : 3 ≤ E.L := three_le_logBound E.Z E.n
  have hdist_GK := nat_mul_add_mul 3 E.M.numRegs 16 E.L
  obtain ⟨hW_L, hS0_L, hkT_L, hqB_L, hkB_L, hBv2⟩ := E.totalBits_le_parts
  let P := E.M.prog.length
  let oNeg := E.oGK + 1; let oNonNeg := oNeg + 15 + (E.M.numRegs - 1)
  let oDisp := oNonNeg + 1 + 6 * E.M.numRegs; let oChkZ := oDisp + 2 * P + 2
  let oCF := oChkZ + 1; let oCT := oCF + 2; let oNot := oCT + 4
  let oAnd := oNot + 6; let oOr := oAnd + 8; let oInput := oOr + 10; let oTab := oInput + 22
  obtain ⟨pG0, pG1, hbLtNeg, hbZeroCh, pNegCopy, pNonNeg0, hbPow2, pDisp0, hbDisp, pChkZ,
    ⟨pCF0, hbCF⟩, ⟨pCT0, hbCT⟩, ⟨pNot0, hbNot⟩, ⟨pAnd0, hbAnd⟩, ⟨pOr0, hbOr⟩, ⟨pIn0, hbInC⟩,
    hbInEq, hbTab⟩ := atmGKBlock_parts E.hR_pos E.hbGK
  change HasBlock E.H (oNeg + 14) (checkZeroChain E.regAt 1 (E.M.numRegs - 1) (oNeg + 14) oCF) at hbZeroCh
  change HasBlock E.H (oNonNeg + 1)
    (checkRegsPow2Chain E.rBound E.rTmp1 E.rTmp2 E.regAt 0 E.M.numRegs (oNonNeg + 1) oCF) at hbPow2
  have hS1 : 1 ≤ E.S' := by have := E.L_le_S'; omega
  have hn' : n' = E.n := by dsimp [n]; simp [hq, ECQuery.inputLen]
  have hg_lt : g < (atmCircuit E.M E.kT E.S E.n).size := by
    rw [atmCircuit_size]; exact (by simpa [encodeECQueryRegs, queryArity, hq] using hg : g < E.Z E.n)
  have hec_eq : extendedConnLang (atmCircuitFamily E.M E.kT E.S) E.Z E.q =
      decide (((atmCircuit E.M E.kT E.S E.n).gate g).kind = k) := by
    conv_lhs => rw [hq]; unfold extendedConnLang atmCircuitFamily
    rw [hn']; rw [atmCircuit_size] at hg_lt; simp [hg_lt]
  rw [hec_eq]
  let d := decAtmGate E.Wv E.qBv E.M.numRegs g
  let t := d.1; let isNeg := d.2.1; let pc := d.2.2.1; let sRegs := d.2.2.2
  have hNeg_t : regs E.rIsNeg = isNeg.toNat := hr_Neg
  have hPC_t : regs E.rCurPC = pc := hr_PC
  have hRT_t : regs E.rRemT = (2 ^ E.kTv - 1) - t := hr_RemT
  have hBnd_t : regs E.rBound = E.S0v + t % E.Bv := hr_Bnd
  have ht_lt' : t < 2 ^ E.kTv := ht_lt
  have mk_inact : (isNeg = false ∧ ¬ (t + 1 < 2 ^ E.kTv) ∨ ¬ atmGateActive E.M E.kT E.S E.n t isNeg pc sRegs) →
      ((atmCircuit E.M E.kT E.S E.n).gate g).kind = .constFalse := fun hna =>
    atmGateKind_constFalse_of_inact E.M E.kT E.S E.n g hna
  have runC : ∀ {t0 : Nat} {r0 : E.Rg → Nat} (oE tag : Nat) (expK : GateType),
      t0 ≤ (3 * E.M.numRegs + 16) * E.L + 5 * E.M.numRegs + 2 * P + 30 →
      tag < 5 → encodeGateType expK = (tag, 0) →
      E.H.prog[oE]? = some (.copy E.rTmp1 E.rH (oE + 1)) →
      HasBlock E.H (oE + 1) (checkConstLoop E.rTmp1 tag (oE + 1) oChkZ 1) →
      E.HasParams r0 → E.Rc (E.oGK, regs) t0 oE r0 →
      ((atmCircuit E.M E.kT E.S E.n).gate g).kind = expK →
      ∃ (t' : Nat) (r' : E.Rg → Nat),
        t' ≤ (3 * E.M.numRegs + 16) * E.L + 7 * E.b + 5 * E.M.numRegs + 2 * P + 45 ∧
        E.IS (if decide (((atmCircuit E.M E.kT E.S E.n).gate g).kind = k) then 2 else 1, r') ∧
        E.DR t' (E.oGK, regs)
          (if decide (((atmCircuit E.M E.kT E.S E.n).gate g).kind = k) then 2 else 1, r') := by
    intro t0 r0 oE tag expK ht0 htg henc pE hbE hp0 sGo hkK
    obtain ⟨tK, rK, htK, hspK, sK⟩ :=
      E.runConstKindExit oE oChkZ tag n' g k expK htg henc hq pE hbE pChkZ r0 hp0 sGo.hsp
    rw [hkK]; simp only [show (expK = k) ↔ (k = expK) from eq_comm, decide_eq_true_eq]
    exact ⟨t0 + tK, rK, by omega, hspK, sGo.run.trans sK⟩
  have hWv_pos : 0 < E.Wv := by have := hbnd.2.2.1; have := Nat.two_pow_pos E.kBv; omega
  have sStart : E.Rc (E.oGK, regs) 0 E.oGK regs := Reach.refl hsp
  cases hNeg : isNeg
  · have s0 := sStart.bzT pG0 (by rw [hNeg_t, hNeg]; rfl)
    by_cases hrt : regs E.rRemT = 0
    · exact runC oCF 0 .constFalse (by omega) dc rfl pCF0 hbCF hp (s0.bzT pNonNeg0 hrt)
        (mk_inact (Or.inl ⟨hNeg, by rw [hRT_t] at hrt; omega⟩))
    · have ht1 : t + 1 < 2 ^ E.kTv := by rw [hRT_t] at hrt; omega
      have s1 := s0.bzF pNonNeg0 hrt
      obtain ⟨tP, htP, r2, _, hr2_o, sPow⟩ := s1.doCheckPow2 (bndV := E.S0v + t % E.Bv) nf nf nf
        (fun _ => ⟨cns, cns⟩)
        hbPow2 E.hR_pos hBnd_t
      have hBnd_L : E.S0v + t % E.Bv ≤ E.L := by have : t % E.Bv < E.Bv := Nat.mod_lt _ p2; omega
      have htP_L : tP ≤ 3 * E.M.numRegs * E.L + 4 * E.M.numRegs := nat_mul_linear_le htP hBnd_L
      have hp2 : E.HasParams r2 := hp_pres2 hp hr2_o
      have hr2_PC : r2 E.rCurPC = pc := by rw [hr2_o _ nf nf, hPC_t]
      have hdisp_eq : oNonNeg + 1 + 6 * E.M.numRegs = oDisp := rfl
      have hiff_env : (∀ j < E.M.numRegs, regs (E.regAt j) < 2 ^ (E.S0v + t % E.Bv)) ↔
          (∀ i : Fin E.M.numRegs, sRegs i < 2 ^ (E.S0v + t % E.Bv)) :=
        ⟨fun h i => by simpa [hr_slots i.1 i.2] using h i.1 i.2, fun h j hj => by simpa [hr_slots j hj] using h ⟨j, hj⟩⟩
      by_cases henv : ∀ i : Fin E.M.numRegs, sRegs i < 2 ^ (E.S0v + t % E.Bv)
      · have henv' : ∀ j < E.M.numRegs, s1.r (E.regAt j) < 2 ^ (E.S0v + t % E.Bv) := hiff_env.mpr henv
        rw [ite_true_of henv', hdisp_eq] at sPow
        have s3 := sPow.copy pDisp0 hr2_PC
        obtain ⟨tD, htD, r4, hr4_o, sDisp⟩ := s3.doPcDisp (v := pc) hbDisp urs
        have hp4 : E.HasParams r4 := (hp2.hp_upd _).pres fun _ hr _ => hr4_o _ (ne_of_le13 hr)
        by_cases hpcP : pc < E.M.prog.length
        · simp only [hpcP, ↓reduceIte] at sDisp
          have hact : atmGateActive E.M E.kT E.S E.n t false pc sRegs := ⟨hpcP, henv⟩
          have hbArm := buildArmTable_hasBlock (kindArmInstrs E.M E.H.numRegs E.hR_H oCF oCT oNot oAnd oOr oInput)
            (fun j off => kindArmInstrs_length E.M E.H.numRegs E.hR_H oCF oCT oNot oAnd oOr oInput j off)
            P 0 oTab pc hpcP hbTab
          rw [Nat.zero_add] at hbArm
          have hr4_slot : ∀ j (hj : j < E.M.numRegs), r4 (E.regAt j) = sRegs ⟨j, hj⟩ := fun j hj => by
            rw [hr4_o _ cns, urn cns,
              hr2_o _ cns cns, hr_slots j hj]
          have hpc_lt : pc < 2 ^ E.qBv := Nat.mod_lt _ p2
          have hsW : ∀ i, sRegs i < 2 ^ E.Wv := fun i => Nat.lt_of_lt_of_le (henv i)
            (p2l (by
              change E.S0v + t % 2 ^ E.kBv ≤ E.S0v + 2 ^ E.kBv
              have := Nat.mod_lt t (Nat.two_pow_pos E.kBv); omega))
          have hg_eq : encAtmGate E.Wv E.qBv t false pc sRegs = g := by
            have := encAtmGate_decAtmGate E.Wv E.qBv E.M.numRegs g; simpa [d, t, isNeg, pc, sRegs, hNeg] using this
          have hk_eq := atmCircuitGate_active_false_kind E hact ht1 hpc_lt hsW; rw [hg_eq] at hk_eq
          change ((atmCircuit E.M E.kT E.S E.n).gate g).kind = _ at hk_eq
          let harm := kindArmInstrs E.M E.H.numRegs E.hR_H oCF oCT oNot oAnd oOr oInput pc (oTab + 20 * pc)
          have runArmG : ∀ oE target expK, target < 5 → encodeGateType expK = (target, 0) →
              E.H.prog[oE]? = some (.copy E.rTmp1 E.rH (oE + 1)) →
              HasBlock E.H (oE + 1) (checkConstLoop E.rTmp1 target (oE + 1) oChkZ 1) →
              harm = pad20 [.goto oE] → ((atmCircuit E.M E.kT E.S E.n).gate g).kind = expK → _ :=
            fun oE target expK htg henc pE hbE ha hkK =>
              runC oE target expK (runGK_tC htP_L htD z0 z0 hL_ge3 le_rfl) htg henc pE hbE hp4
                (sDisp.goto (by dsimp only [harm] at ha; rw [ha] at hbArm; exact hb_get? hbArm (i := 0) rfl)) hkK
          have hget : E.M.prog[pc]? = some E.M.prog[pc] := List.getElem?_eq_getElem hpcP
          cases hM : E.M.prog[pc]? with
          | none => rw [hM] at hget; cases hget
          | some ins =>
            cases ins with
            | accept =>
              exact runArmG oCT 1 .constTrue dc rfl pCT0 hbCT
                (by simp [harm, kindArmInstrs, hM]) (by rw [hk_eq, hM])
            | reject =>
              exact runArmG oCF 0 .constFalse dc rfl pCF0 hbCF
                (by simp [harm, kindArmInstrs, hM]) (by rw [hk_eq, hM])
            | branchUniv _ _ =>
              exact runArmG oAnd 3 .andGate dc rfl pAnd0 hbAnd
                (by simp [harm, kindArmInstrs, hM]) (by rw [hk_eq, hM])
            | branchExist _ _ | goto _ | branchZero _ _ _ | branchOdd _ _ _ | setConst _ _ _
            | copy _ _ _ | loadLen _ _ | shlBit _ _ _ | shr _ _ | inc _ _ | dec _ _ =>
              exact runArmG oOr 4 .orGate dc rfl pOr0 hbOr
                (by simp [harm, kindArmInstrs, hM]) (by rw [hk_eq, hM])
            | checkInputBit idx isExp oob =>
              have harm' : harm = pad20 (cmpLtBlock (E.regAt idx.1) E.rN E.rTmp1 E.rTmp2 E.rFlag (oTab + 20 * pc)
                  (oTab + 20 * pc + 13) (oTab + 20 * pc + 15) ++
                  (if isExp then [.copy E.rWork (E.regAt idx.1) oInput, .goto 1] else [.goto oNot, .reject]) ++
                  [.goto (if oob then oCT else oCF)]) := by simp [harm, kindArmInstrs, hM]; rfl
              dsimp only [harm] at harm'; rw [harm'] at hbArm
              have hbArmMid : HasBlock E.H (oTab + 20 * pc + 13)
                  (if isExp then [.copy E.rWork (E.regAt idx.1) oInput, .goto 1] else [.goto oNot, .reject]) :=
                hb_at hbArm.append_left.append_left.append_right (by simp [cmpLtBlock])
              have hbArmPost : HasBlock E.H (oTab + 20 * pc + 15) [.goto (if oob then oCT else oCF)] := by
                have hlen_pre : (cmpLtBlock (E.regAt idx.1) E.rN E.rTmp1 E.rTmp2 E.rFlag (oTab + 20 * pc)
                    (oTab + 20 * pc + 13) (oTab + 20 * pc + 15) ++
                    (if isExp then ([.copy E.rWork (E.regAt idx.1) oInput, .goto 1] : List (Instr E.H.numRegs))
                     else [.goto oNot, .reject])).length = 15 := by cases isExp <;> simp [cmpLtBlock]
                exact hb_at (off' := oTab + 20 * pc + 15) hbArm.append_left.append_right (by rw [hlen_pre])
              obtain ⟨tLt, htLt, r5, hr5_o, sLt⟩ := sDisp.doCmpLt (v₁ := sRegs idx) (v₂ := E.n) hS1 nf nf nf
                cns nf cns nf cns nf
                hbArm.append_left.append_left.append_left (hr4_slot idx.1 idx.2) hp4.hrN
              have hbw_idx : bitWidth (sRegs idx) ≤ E.L := by
                have := bitWidth_le_of_lt_two_pow hWv_pos (hsW idx); omega
              have htLt_L : tLt ≤ 8 * E.L + 10 := by
                have := max_le hbw_idx (bitWidth_le_logBound E.Z E.n); omega
              have hp5 : E.HasParams r5 := hp_pres3 hp4 hr5_o
              have hr5_idx : r5 (E.regAt idx.1) = sRegs idx := by rw [hr5_o _ cns
                cns cns, hr4_slot idx.1 idx.2]
              by_cases hlt_n : sRegs idx < E.n
              · simp only [hlt_n, ↓reduceIte] at sLt; cases isExp
                · simp only [Bool.false_eq_true, ↓reduceIte] at hbArmMid
                  exact runC oNot 2 .notGate (runGK_tC htP_L htD htLt_L z0 hL_ge3 le_rfl) dc rfl
                    pNot0 hbNot hp5 (sLt.goto (g? hbArmMid 0)) (by rw [hk_eq, hM]; simp [hlt_n])
                · simp only [↓reduceIte] at hbArmMid
                  have s6 := sLt.copy (g? hbArmMid 0) hr5_idx
                  obtain ⟨tK, rK, htK, hspK, sK⟩ := E.runInputKindExit oInput n' g (sRegs idx) k hq pIn0 hbInC hbInEq
                    _ (hp5.hp_upd _) urs hbw_idx s6.hsp
                  have hkIn : ((atmCircuit E.M E.kT E.S E.n).gate g).kind = .input (sRegs idx) := by
                    rw [hk_eq, hM]; simp [hlt_n]
                  rw [hkIn]; simp only [decide_eq_true_eq]
                  exact ⟨(2 + tP + 1 + tD + tLt + 0 + 1) + tK, rK,
                    runGK_tK htP_L htD htLt_L z0 htK hL_ge3,
                    by simpa [eq_comm] using hspK, by simpa [eq_comm] using s6.run.trans sK⟩
              · simp only [hlt_n, ↓reduceIte] at sLt
                have sGo := sLt.goto (g? hbArmPost 0)
                have ht_c := runGK_tC htP_L htD htLt_L z0 hL_ge3 le_rfl
                cases oob
                · exact runC oCF 0 .constFalse ht_c dc rfl pCF0 hbCF hp5 sGo
                    (by rw [hk_eq, hM]; simp [hlt_n])
                · exact runC oCT 1 .constTrue ht_c dc rfl pCT0 hbCT hp5 sGo
                    (by rw [hk_eq, hM]; simp [hlt_n])
        · simp only [hpcP, ↓reduceIte] at sDisp
          exact runC oCF 0 .constFalse
            (runGK_tC htP_L htD z0 z0 hL_ge3 (Nat.le_add_right _ _))
            dc rfl pCF0 hbCF hp4 sDisp
            (mk_inact (Or.inr fun ha => by simp only [atmGateActive, hNeg, Bool.false_eq_true, ↓reduceIte] at ha
                                           exact hpcP ha.1))
      · have henv' : ¬ ∀ j < E.M.numRegs, s1.r (E.regAt j) < 2 ^ (E.S0v + t % E.Bv) := fun h => henv (hiff_env.mp h)
        rw [ite_false_of henv'] at sPow
        exact runC oCF 0 .constFalse
          (runGK_tC htP_L z0 z0 z0 hL_ge3
            (Nat.le_trans (Nat.le_add_right _ 1) (Nat.le_trans (Nat.le_add_right _ 0) (Nat.le_add_right _ 1))))
          dc rfl pCF0 hbCF hp2 sPow
          (mk_inact (Or.inr fun ha => by simp only [atmGateActive, hNeg] at ha; exact henv ha.2))
  · have s0 := sStart.bzF pG0 (by rw [hNeg_t, hNeg]; decide); by_cases hpc0 : pc = 0
    · have s1 := s0.bzT pG1 (by rw [hPC_t, hpc0])
      obtain ⟨tLt, htLt, r2, hr2_o, sLt⟩ := s1.doCmpLt (v₁ := sRegs ⟨0, E.hR_pos⟩) (v₂ := E.n) hS1 nf nf nf
        cns nf cns nf cns nf
        hbLtNeg (hr_slots 0 E.hR_pos) hp.hrN
      have hbw0 : bitWidth (sRegs ⟨0, E.hR_pos⟩) ≤ E.L := by
        have hs0_W : sRegs ⟨0, E.hR_pos⟩ < 2 ^ E.Wv := by
          dsimp [sRegs, d, decAtmGate]; exact Nat.mod_lt _ p2
        have := bitWidth_le_of_lt_two_pow hWv_pos hs0_W; omega
      have htLt_L : tLt ≤ 8 * E.L + 10 := by have := max_le hbw0 (bitWidth_le_logBound E.Z E.n); omega
      have hp2 : E.HasParams r2 := hp_pres3 hp hr2_o
      have hr2_s : ∀ m (hm : m < E.M.numRegs), r2 (E.regAt m) = sRegs ⟨m, hm⟩ := fun m hm => by
        rw [hr2_o _ cns cns cns, hr_slots m hm]
      by_cases hlt_n : sRegs ⟨0, E.hR_pos⟩ < E.n
      · simp only [hlt_n, ↓reduceIte] at sLt
        obtain ⟨tZ, htZ, sZ⟩ :=
          checkZeroChain_spec (E.M.numRegs - 1) 1 (oNeg + 14) oCF E.x.length E.S' r2 hbZeroCh sLt.hsp
        have hiff_z : (∀ j < E.M.numRegs - 1, r2 (E.regAt (1 + j)) = 0) ↔
            ∀ i : Fin E.M.numRegs, i.1 ≠ 0 → sRegs i = 0 :=
          ⟨fun h i hi => by
             have := h (i.1 - 1) (by omega); rw [show 1 + (i.1 - 1) = i.1 by omega, hr2_s i.1 i.2] at this; exact this,
           fun h j hj => by have := E.hR_pos; rw [hr2_s (1 + j) (by omega)]; exact h ⟨1 + j, by omega⟩ (by simp)⟩
        by_cases hzs : ∀ i : Fin E.M.numRegs, i.1 ≠ 0 → sRegs i = 0
        · have hzs' := hiff_z.mpr hzs
          have hon : oNeg + 14 + (E.M.numRegs - 1) = oNonNeg - 1 := by dsimp [oNonNeg]; omega
          rw [ite_true_of hzs', hon] at sZ
          have sCp := (sLt.trans sZ (inSpace_pc sLt.hsp : E.IS (oNonNeg - 1, r2))).copy
            pNegCopy (hr2_s 0 E.hR_pos)
          obtain ⟨tK, rK, htK, hspK, sK⟩ := E.runInputKindExit oInput n' g (sRegs ⟨0, E.hR_pos⟩) k hq pIn0 hbInC hbInEq
            _ (hp2.hp_upd _) urs hbw0 sCp.hsp
          have hkIn : ((atmCircuit E.M E.kT E.S E.n).gate g).kind = .input (sRegs ⟨0, E.hR_pos⟩) := by
            have hw : atmSlotWidth E.M E.kT E.S E.n = E.Wv := rfl
            have hqB : atmQBits E.M = E.qBv := rfl
            change (atmCircuitGate E.M E.kT E.S E.n g).kind = _; unfold atmCircuitGate atmGateActive
            dsimp only [d, t, isNeg, pc, sRegs] at *; rw [hw, hqB]
            simp only [hNeg, hpc0, E.hR_pos, hlt_n, ↓reduceIte, ne_eq, exists_prop, true_and]
            rw [ite_true_of hzs]; simp only [dite_true]
          rw [hkIn]; simp only [decide_eq_true_eq]
          exact ⟨(2 + tLt + tZ + 1) + tK, rK,
            Nat.le_trans (by omega) (runGK_tK z0 z0 htLt_L htZ htK hL_ge3),
            by simpa [eq_comm] using hspK, by simpa [eq_comm] using sCp.run.trans sK⟩
        · have hnz : ¬ ∀ j < E.M.numRegs - 1, r2 (E.regAt (1 + j)) = 0 := fun h => hzs (hiff_z.mp h)
          rw [ite_false_of hnz] at sZ
          exact runC oCF 0 .constFalse (runGK_tC z0 z0 htLt_L htZ hL_ge3 (by omega))
            dc rfl pCF0 hbCF hp2 (sLt.trans sZ (inSpace_pc sLt.hsp : E.IS (oCF, r2)))
            (mk_inact (Or.inr fun ha => by simp only [atmGateActive, hNeg, ↓reduceIte] at ha; exact hzs ha.2.2.2))
      · simp only [hlt_n, ↓reduceIte] at sLt
        exact runC oCF 0 .constFalse (runGK_tC z0 z0 htLt_L z0 hL_ge3
          (Nat.le_trans (Nat.add_le_add_right (Nat.le_add_right 2 1) _) (Nat.le_add_right _ 1)))
          dc rfl pCF0 hbCF hp2 sLt
          (mk_inact (Or.inr fun ha => by simp only [atmGateActive, hNeg, ↓reduceIte] at ha; exact hlt_n ha.2.2.1))
    · exact runC oCF 0 .constFalse (runGK_tC z0 z0 z0 z0 hL_ge3
        (Nat.le_trans (Nat.le_add_right 2 1) (Nat.le_add_right _ 1)))
        dc rfl pCF0 hbCF hp (s0.bzF pG1 (by rw [hPC_t]; exact hpc0))
        (mk_inact (Or.inr fun ha => by simp only [atmGateActive, hNeg, ↓reduceIte] at ha; exact hpc0 ha.1))

/-- Invariant state maintained across iterations of the extended-connection path-walking loop. -/
structure PathState (E : AtmECEnv) (isNeg : Bool) (t pc : Nat)
    (sRegs : Fin E.M.numRegs → Nat) (ds : ConnPath) (regs : Fin E.H.numRegs → Nat) : Prop where
  base : E.HasPathBase regs
  hsp : ∀ o, Cfg.InSpace E.S' (o, regs)
  hrRemSteps : regs E.rRemSteps = ds.length
  hrPCode : regs E.rPCode = encodePath ds
  hrT : regs E.rCurT = t
  ht_lt : t < 2 ^ E.kTv
  hrRemT : regs E.rRemT = (2 ^ E.kTv - 1) - t
  hrNeg : regs E.rIsNeg = isNeg.toNat
  hrPC : regs E.rCurPC = pc
  hpc_lt : pc < 2 ^ E.qBv
  hrSlots : ∀ j (hj : j < E.M.numRegs), regs (E.regAt j) = sRegs ⟨j, hj⟩
  hsRegs_W : ∀ i : Fin E.M.numRegs, sRegs i < 2 ^ E.Wv
  hMod : isNeg = false → regs E.rTModB = t % E.Bv ∧ regs E.rModRem = (E.Bv - 1) - t % E.Bv ∧
    regs E.rBound = E.S0v + t % E.Bv
  hNeed : isNeg = false →
    (regs E.rNeedCheck = 0 → ∀ i, sRegs i < 2 ^ (E.S0v + t % E.Bv)) ∧
    (regs E.rNeedCheck ≠ 0 → regs E.rNeedCheck = 1 ∧ t % E.Bv = 0)
  hNegAct : isNeg = true →
    pc = 0 ∧ ∃ hR : 0 < E.M.numRegs, sRegs ⟨0, hR⟩ < E.n ∧ ∀ i, i.1 ≠ 0 → sRegs i = 0

/-- Pre-step invariant between popping a path bit and advancing the simulated configuration. -/
structure StepPre (E : AtmECEnv) (t pc' : Nat) (sRegs' : Fin E.M.numRegs → Nat)
    (ds' : ConnPath) (regs : Fin E.H.numRegs → Nat) : Prop where
  base : E.HasPathBase regs
  hsp : Cfg.InSpace E.S' (0, regs)
  ht_nxt : t + 1 < 2 ^ E.kTv
  hpc' : pc' < 2 ^ E.qBv
  hs_env1 : ∀ i : Fin E.M.numRegs, sRegs' i < 2 ^ (E.S0v + t % E.Bv + 1)
  hrRS : regs E.rRemSteps = ds'.length
  hrPC : regs E.rPCode = encodePath ds'
  hrT : regs E.rCurT = t
  hrRT : regs E.rRemT = (2 ^ E.kTv - 1) - t
  hrNeg : regs E.rIsNeg = 0
  hrCurPC : regs E.rCurPC = pc'
  hrSlots : ∀ j (hj : j < E.M.numRegs), regs (E.regAt j) = sRegs' ⟨j, hj⟩
  hrTM : regs E.rTModB = t % E.Bv
  hrMR : regs E.rModRem = (E.Bv - 1) - t % E.Bv
  hrBnd : regs E.rBound = E.S0v + t % E.Bv
  hrNC : regs E.rNeedCheck = 0

/-- Update the simulated program counter in `StepPre`. -/
theorem StepPre.updPC {E : AtmECEnv} {t pc : Nat} {sRegs : Fin E.M.numRegs → Nat}
    {ds' : ConnPath} {r : Fin E.H.numRegs → Nat} (sp : E.StepPre t pc sRegs ds' r)
    (qc : Nat) (hqc : qc < 2 ^ E.qBv) : E.StepPre t qc sRegs ds' (updateReg r E.rCurPC qc) := by
  have hbnd := E.totalBits_bounds; have hL := E.totalBits_succ_le_L
  refine ⟨sp.base.upd (Or.inl (by dsimp; omega)) _,
    inSpace_update sp.hsp (Nat.lt_trans hqc (E.pow_le_pow_S' (by omega))),
    sp.ht_nxt, hqc, sp.hs_env1, (upd_ne _).trans sp.hrRS, (upd_ne _).trans sp.hrPC,
    (upd_ne _).trans sp.hrT, (upd_ne _).trans sp.hrRT,
    (upd_ne _).trans sp.hrNeg, urs,
    fun j hj => (urn cns).trans (sp.hrSlots j hj),
    (upd_ne _).trans sp.hrTM, (upd_ne _).trans sp.hrMR,
    (upd_ne _).trans sp.hrBnd, (upd_ne _).trans sp.hrNC⟩

/-- Update one simulated register slot and program counter in `StepPre`. -/
theorem StepPre.updSlotPC {E : AtmECEnv} {t pc : Nat} {sRegs : Fin E.M.numRegs → Nat}
    {ds' : ConnPath} {r : Fin E.H.numRegs → Nat} (sp : E.StepPre t pc sRegs ds' r)
    (dst : Fin E.M.numRegs) (val qc : Nat) (hv : val < 2 ^ (E.S0v + t % E.Bv + 1))
    (hqc : qc < 2 ^ E.qBv) :
    E.StepPre t qc (updateReg sRegs dst val) ds' (updateReg (updateReg r (E.regAt dst.1) val) E.rCurPC qc) := by
  have hbnd := E.totalBits_bounds; have hL := E.totalBits_succ_le_L
  have hmod : t % E.Bv < E.Bv := Nat.mod_lt _ p2
  have hv_S' : val < 2 ^ E.S' := Nat.lt_trans hv (E.pow_le_pow_S' (by omega))
  have hr_ne : ∀ {x : E.Rg}, x.1 < 30 → x ≠ E.rCurPC →
      updateReg (updateReg r (E.regAt dst.1) val) E.rCurPC qc x = r x := fun hx hpc => by
    rw [urn hpc, urn (E.ctrl_ne_regAt hx _)]
  refine ⟨(sp.base.upd (Or.inl (by have := (E.regAt_bounds dst.1).1; omega)) _).upd (Or.inl (by dsimp; omega)) _,
    inSpace_update (inSpace_update sp.hsp hv_S') (Nat.lt_trans hqc (E.pow_le_pow_S' (by omega))),
    sp.ht_nxt, hqc, fun i => by by_cases hi : i = dst <;> [(subst hi; simp [hv]); simp [hi, sp.hs_env1 i]],
    (hr_ne (by dsimp; omega) nfin).trans sp.hrRS, (hr_ne (by dsimp; omega) nfin).trans sp.hrPC,
    (hr_ne (by dsimp; omega) nfin).trans sp.hrT, (hr_ne (by dsimp; omega) nfin).trans sp.hrRT,
    (hr_ne (by dsimp; omega) nfin).trans sp.hrNeg, urs,
    fun j hj => by
      rw [urn cns]
      by_cases hj' : j = dst.1
      · subst hj'; simp [Fin.eta]
      · rw [urn (fun h => hj' (E.regAt_inj hj dst.2 h)), sp.hrSlots j hj];
        simp [updateReg, Fin.ext_iff, hj'],
    (hr_ne (by dsimp; omega) nfin).trans sp.hrTM, (hr_ne (by dsimp; omega) nfin).trans sp.hrMR,
    (hr_ne (by dsimp; omega) nfin).trans sp.hrBnd, (hr_ne (by dsimp; omega) nfin).trans sp.hrNC⟩

/-- Terminal comparison phase of the extended-connection path walker when `remSteps = 0`. -/
theorem runPathDone (E : AtmECEnv) (n' g h : Nat) (p : ConnPath) (hq : E.q = .path n' g p h)
    (isNeg : Bool) (t pc : Nat) (sRegs : Fin E.M.numRegs → Nat) (regs : Fin E.H.numRegs → Nat)
    (ps : PathState E isNeg t pc sRegs [] regs)
    (oDone : Nat) (hd0 : HasBlock E.H oDone [.copy E.rWork E.rCurT (oDone + 1),
      .branchZero E.rIsNeg (oDone + 2) (oDone + 3),
      .shlBit E.rWork false (oDone + 4), .shlBit E.rWork true (oDone + 4)])
    (hbPeel : HasBlock E.H (oDone + 4) (peelWordBlock E.rCurPC E.rWork E.rQB E.rTmp1 E.rTmp2 (oDone + 4) (oDone + 19)))
    (hbPack : HasBlock E.H (oDone + 19) (packRegsChain E.rWork E.rW E.rTmp1 E.rTmp2 E.regAt 0 E.M.numRegs (oDone + 19)))
    (hbCmp : HasBlock E.H (oDone + 19 + 15 * E.M.numRegs)
      (cmpEqBlock E.rWork E.rH E.rTmp1 E.rTmp2 (oDone + 19 + 15 * E.M.numRegs) 2 1)) :
    let gEnd := encAtmGate E.Wv E.qBv t isNeg pc sRegs
    ∃ (tD : Nat) (regs' : Fin E.H.numRegs → Nat),
      tD ≤ 10 * E.M.numRegs * E.L + 22 * E.L + 7 * E.b + 5 * E.M.numRegs + 20 ∧
      Cfg.InSpace E.S' (if gEnd = h then 2 else 1, regs') ∧
      E.H.DetRunsTo E.x.length E.S' tD (oDone, regs) (if gEnd = h then 2 else 1, regs') := by
  have hbnd := E.totalBits_bounds; have hL := E.totalBits_succ_le_L
  have hW_L : E.Wv ≤ E.L := E.totalBits_le_parts.1
  have hbn : isNeg.toNat < 2 := by cases isNeg <;> simp
  have ht2_lt : 2 * t + isNeg.toNat < 2 ^ (E.kTv + 1) := by have := ps.ht_lt; rw [Nat.pow_succ]; omega
  have ht2_S' : 2 * t + isNeg.toNat < 2 ^ E.S' := Nat.lt_trans ht2_lt (E.pow_le_pow_S' (by omega))
  have s0 := (Reach.refl (n := E.x.length) (ps.hsp oDone)).copy (g? hd0 0) ps.hrT
  have s2 : E.Rc (oDone, regs) 3 (oDone + 4)
      (updateReg (updateReg regs E.rWork t) E.rWork (2 * t + isNeg.toNat)) := by
    have hneg : updateReg regs E.rWork t E.rIsNeg = isNeg.toNat := by rw [upd_ne _, ps.hrNeg]
    cases hN : isNeg
    · simpa [hN] using (s0.bzT (g? hd0 1) (by rw [hneg, hN]; rfl)).shlBit
        (g? hd0 2) (by rw [urs]; rfl) (by simpa [hN] using ht2_S')
    · simpa [hN] using (s0.bzF (g? hd0 1) (by rw [hneg, hN]; decide)).shlBit
        (g? hd0 3) (by rw [urs]; rfl) (by simpa [hN] using ht2_S')
  have hr2_o : ∀ r : E.Rg, r ≠ E.rWork → s2.r r = regs r := fun r h => by
    dsimp [Reach.r]; rw [urn h, urn h]
  have hfitP : 2 ^ E.qBv * (2 * t + isNeg.toNat + 1) ≤ 2 ^ E.S' :=
    nat_pow_mul_succ_le ht2_lt (by have := E.L_le_S'; omega)
  obtain ⟨r3, _, hr3_W, _, _, hr3_o, s3⟩ := s2.doPeel (a := pc) (b := 2 * t + isNeg.toNat) (k := E.qBv)
    nf nf nf nf nf nf nf nf nf nf hbPeel (hr2_o _ nf |>.trans ps.hrPC) urs
    (hr2_o _ nf |>.trans ps.base.hrQB) hfitP
  rw [Nat.mod_eq_of_lt ps.hpc_lt] at hr3_W
  let wMid := pc + 2 ^ E.qBv * (isNeg.toNat + 2 * t)
  have hr3_W' : r3 E.rWork = wMid := by rw [hr3_W, Nat.add_comm (2 * t) isNeg.toNat, Nat.add_comm _ pc]
  have hr3_W_reg : r3 E.rW = E.Wv := (hr3_o _ nf nf nf nf).trans ((hr2_o _ nf).trans ps.base.hrW)
  have hr3_sl : ∀ j (hj : j < E.M.numRegs), r3 (E.regAt j) = sRegs ⟨j, hj⟩ := fun j hj =>
    (hr3_o _ cns cns cns
      cns).trans ((hr2_o _ cns).trans (ps.hrSlots j hj))
  have hwMid_lt : wMid < 2 ^ (E.qBv + (E.kTv + 1)) := by
    rw [Nat.pow_add]; exact nat_add_mul_lt ps.hpc_lt (by rw [Nat.add_comm isNeg.toNat (2 * t)]; exact ht2_lt)
  have hfitPk : 2 ^ (E.M.numRegs * E.Wv) * (wMid + 1) ≤ 2 ^ E.S' :=
    nat_pow_mul_succ_le hwMid_lt (by have := E.L_le_S'; omega)
  obtain ⟨r4, hr4_W, hr4_o, s4⟩ := s3.doPack (b := wMid) (w := E.Wv) nf nf nf nf nf nf
    (fun _ => ⟨cns, cns, cns, cns⟩)
    hbPack hr3_W' hr3_W_reg (fun j => by rw [hr3_sl j.1 j.2]; exact ps.hsRegs_W j) hfitPk
    (fun a b ha hb => E.regAt_inj ha hb)
  have hr4_eq : r4 E.rWork = encAtmGate E.Wv E.qBv t isNeg pc sRegs := by
    rw [hr4_W, show (fun j : Fin E.M.numRegs => r3 (E.regAt j.1)) = sRegs from funext fun j => hr3_sl j.1 j.2]; rfl
  have hr4_H : r4 E.rH = h := by
    rw [hr4_o _ nf nf nf (fun j _ => E.ctrl_ne_regAt' j), hr3_o _ nf nf nf nf, un, un, ps.base.hrH, hq]; rfl
  obtain ⟨tE, htE, r5, _, sEq⟩ := s4.doCmpEq (v₁ := encAtmGate E.Wv E.qBv t isNeg pc sRegs) (v₂ := h)
    nf nf nf nf nf hbCmp hr4_eq hr4_H
  have hbw_g : bitWidth (encAtmGate E.Wv E.qBv t isNeg pc sRegs) ≤ E.L := by
    have hlt_enc : encAtmGate E.Wv E.qBv t isNeg pc sRegs < 2 ^ E.totalBitsv := by
      rw [← show E.kTv + (E.M.numRegs * E.Wv + E.qBv + 1) = E.totalBitsv by omega]
      exact encAtmGate_lt (isNeg := isNeg) ps.ht_lt ps.hpc_lt ps.hsRegs_W
    have := bitWidth_le_of_lt_two_pow (m := encAtmGate E.Wv E.qBv t isNeg pc sRegs) (by omega) hlt_enc; omega
  have hbw_h : bitWidth h ≤ E.b := by
    dsimp [b]; rw [hq]; exact le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
      (le_max_right _ _)))
  have hPack_L : E.M.numRegs * (10 * E.Wv + 5) ≤ 10 * E.M.numRegs * E.L + 5 * E.M.numRegs :=
    nat_mul_linear_le le_rfl hW_L
  have hmax : max (bitWidth (encAtmGate E.Wv E.qBv t isNeg pc sRegs)) (bitWidth h) ≤ E.L + E.b :=
    max_le (le_trans hbw_g (Nat.le_add_right _ _)) (le_trans hbw_h (Nat.le_add_left _ _))
  exact ⟨_, r5, by omega, sEq.hsp, sEq.run⟩

/-- Time-counter and block-period maintenance after simulating one forward step in `runPathLoop`. -/
theorem runStepDone (E : AtmECEnv) (oStepDone oLoopTop : Nat)
    (hbStepD : HasBlock E.H oStepDone ([.inc E.rCurT (oStepDone + 1), .dec E.rRemT (oStepDone + 2),
      .branchZero E.rModRem (oStepDone + 6) (oStepDone + 3),
      .inc E.rTModB (oStepDone + 4), .dec E.rModRem (oStepDone + 5), .inc E.rBound oLoopTop,
      .setConst E.rTModB 0 (oStepDone + 7), .copy E.rModRem E.rB (oStepDone + 8),
      .dec E.rModRem (oStepDone + 9), .copy E.rBound E.rS0 (oStepDone + 10),
      .setConst E.rNeedCheck 1 oLoopTop] : List (Instr E.H.numRegs)))
    (tCur pc' : Nat) (sRegs' : Fin E.M.numRegs → Nat) (ds' : ConnPath) (rSD : Fin E.H.numRegs → Nat)
    (sp : E.StepPre tCur pc' sRegs' ds' rSD) :
    ∃ (tS : Nat) (rNext : Fin E.H.numRegs → Nat),
      tS ≤ 8 ∧ PathState E false (tCur + 1) pc' sRegs' ds' rNext ∧
      (if rNext E.rNeedCheck = 0 then 0 else 1) + ((tCur + 1) % E.Bv + ds'.length) / E.Bv ≤
        (tCur % E.Bv + (ds'.length + 1)) / E.Bv ∧
      E.H.DetRunsTo E.x.length E.S' tS (oStepDone, rSD) (oLoopTop, rNext) := by
  have hbnd := E.totalBits_bounds; have hL := E.totalBits_succ_le_L
  have hmod_lt : tCur % E.Bv < E.Bv := Nat.mod_lt _ p2
  have hs'_W : ∀ i : Fin E.M.numRegs, sRegs' i < 2 ^ E.Wv := fun i =>
    Nat.lt_of_lt_of_le (sp.hs_env1 i) (Nat.pow_le_pow_right (by omega) (by omega))
  have s2 := ((Reach.refl (n := E.x.length) (inSpace_pc sp.hsp)).inc (g? hbStepD 0)
    (v := tCur + 1) (by rw [sp.hrT]) (Nat.lt_trans sp.ht_nxt (E.pow_le_pow_S' (by omega)))).dec
    (g? hbStepD 1) (v := (2 ^ E.kTv - 1) - (tCur + 1))
    (by rw [upd_ne _, sp.hrRT]; omega)
  have hr2_o : ∀ r : E.Rg, r.1 ≠ 17 → r.1 ≠ 20 →
      updateReg (updateReg rSD E.rCurT (tCur + 1)) E.rRemT ((2 ^ E.kTv - 1) - (tCur + 1)) r = rSD r :=
    fun r h17 h20 => by rw [upd_ne _ h20.symm, upd_ne _ h17.symm]
  have hBV_ge : 2 ≤ E.Bv := by have := hbnd.2.2.2.2.2.1; omega
  by_cases hwrap : tCur % E.Bv + 1 = E.Bv
  · have hmod_nxt : (tCur + 1) % E.Bv = 0 := by
      rw [← Nat.div_add_mod tCur E.Bv, Nat.add_assoc, hwrap, ← Nat.mul_succ, Nat.mul_mod_right]
    have s3 := s2.bzT (g? hbStepD 2) (by rw [hr2_o _ nbf nbf, sp.hrMR]; omega)
    have s6 := s3.setConst (g? hbStepD 6) p2
    have s7 := s6.copy (g? hbStepD 7) (v := E.Bv) (by rw [un, hr2_o _ nbf nbf, sp.base.hrB])
    have s8 := s7.dec (g? hbStepD 8) (v := E.Bv - 1) (by rw [urs])
    have s9 := s8.copy (g? hbStepD 9) (v := E.S0v)
      (by (repeat rw [u_ne _]); exact sp.base.hrS0)
    have sEnd := s9.setConst (g? hbStepD 10)
      (Nat.lt_of_lt_of_le (by omega) (E.val_lt_pow_S' (by omega : 2 ≤ E.totalBitsv + 1)))
    have hrEnd_o : ∀ r : E.Rg, notIn r.1 [17, 20, 21, 22, 23, 24] → sEnd.r r = rSD r := fun r hn => by
      rcases hn with ⟨h17, h20, h21, h22, h23, h24, _⟩
      dsimp [Reach.r]; rw [upd_ne _ h24.symm, upd_ne _ h23.symm, upd_ne _ h22.symm, upd_ne _ h22.symm,
        upd_ne _ h21.symm, hr2_o r h17 h20]
    have hw_div : 1 + (0 + ds'.length) / E.Bv ≤ (tCur % E.Bv + (ds'.length + 1)) / E.Bv := by
      rw [show tCur % E.Bv + (ds'.length + 1) = ds'.length + E.Bv by omega]
      change 1 + (0 + ds'.length) / 2 ^ E.kBv ≤ (ds'.length + 2 ^ E.kBv) / 2 ^ E.kBv
      rw [Nat.zero_add, Nat.add_div_right _ p2]; omega
    refine ⟨8, sEnd.r, le_refl _, ⟨sp.base.pres fun r hr _ => hrEnd_o r (notIn_le13 hr rfl), fun _ => sEnd.hsp,
      (hrEnd_o E.rRemSteps ni).trans sp.hrRS, (hrEnd_o E.rPCode ni).trans sp.hrPC,
      by dsimp [Reach.r]; (repeat rw [u_ne _]); rw [urs], sp.ht_nxt,
      by dsimp [Reach.r]; (repeat rw [u_ne _]); rw [urs],
      (hrEnd_o E.rIsNeg ni).trans sp.hrNeg, (hrEnd_o E.rCurPC ni).trans sp.hrCurPC,
      sp.hpc', fun j hj => (hrEnd_o (E.regAt j) (notIn_ge30 (E.regAt_bounds j).1 rfl)).trans (sp.hrSlots j hj),
      hs'_W, fun _ => by rw [hmod_nxt]; refine ⟨?_, ?_, ?_⟩ <;> (dsimp [Reach.r]; (repeat rw [u_ne _]); rw [urs]),
      fun _ => ⟨fun hz => by dsimp [Reach.r] at hz; rw [urs] at hz; omega,
        fun _ => ⟨urs, hmod_nxt⟩⟩,
      fun h => by cases h⟩, by rw [hmod_nxt]; exact hw_div, sEnd.run⟩
  · have hmod_nxt : (tCur + 1) % E.Bv = tCur % E.Bv + 1 := by
      have hlt : tCur % E.Bv + 1 < E.Bv := by omega
      rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < E.Bv), Nat.mod_eq_of_lt hlt]
    have s3 := s2.bzF (g? hbStepD 2) (by rw [hr2_o E.rModRem nbf nbf, sp.hrMR]; omega)
    have s4 := s3.inc (g? hbStepD 3) (v := tCur % E.Bv + 1)
      (by rw [hr2_o E.rTModB nbf nbf, sp.hrTM]) (vp E)
    have s5 := s4.dec (g? hbStepD 4) (v := (E.Bv - 1) - (tCur % E.Bv + 1))
      (by rw [un, hr2_o E.rModRem nbf nbf, sp.hrMR]; omega)
    have sEnd := s5.inc (g? hbStepD 5) (v := E.S0v + (tCur % E.Bv + 1))
      (by (repeat rw [u_ne _]); rw [sp.hrBnd]; omega) (vp E)
    have hrEnd_o : ∀ r : E.Rg, notIn r.1 [17, 20, 21, 22, 23] → sEnd.r r = rSD r := fun r hn => by
      rcases hn with ⟨h17, h20, h21, h22, h23, _⟩
      dsimp [Reach.r]; rw [upd_ne _ h23.symm, upd_ne _ h22.symm, upd_ne _ h21.symm, hr2_o r h17 h20]
    have hNC6 : sEnd.r E.rNeedCheck = 0 := (hrEnd_o E.rNeedCheck ni).trans sp.hrNC
    refine ⟨6, sEnd.r, by omega, ⟨sp.base.pres fun r hr _ => hrEnd_o r (notIn_le13 hr rfl), fun _ => sEnd.hsp,
      (hrEnd_o E.rRemSteps ni).trans sp.hrRS, (hrEnd_o E.rPCode ni).trans sp.hrPC,
      by dsimp [Reach.r]; (repeat rw [u_ne _]); rw [urs], sp.ht_nxt,
      by dsimp [Reach.r]; (repeat rw [u_ne _]); rw [urs],
      (hrEnd_o E.rIsNeg ni).trans sp.hrNeg, (hrEnd_o E.rCurPC ni).trans sp.hrCurPC,
      sp.hpc', fun j hj => by rw [hrEnd_o (E.regAt j) (notIn_ge30 (E.regAt_bounds j).1 rfl), sp.hrSlots j hj],
      hs'_W, fun _ => by rw [hmod_nxt]; refine ⟨?_, ?_, urs⟩ <;>
        (dsimp [Reach.r]; (repeat rw [u_ne _]); rw [urs]),
      fun _ => ⟨fun _ i => by rw [hmod_nxt]; exact sp.hs_env1 i, fun hne => False.elim (hne hNC6)⟩,
      fun h => by cases h⟩,
      by rw [hNC6, hmod_nxt]; simp; rw [show tCur % E.Bv + 1 + ds'.length = tCur % E.Bv + (ds'.length + 1) by omega],
      sEnd.run⟩

/-- Decode and dispatch one edge direction in the extended-connection path-walking loop. -/
theorem runPathPop (E : AtmECEnv) (oLoopTop oLoopPop oPathTab : Nat)
    (hoPop : oLoopTop + 5 + 6 * E.M.numRegs = oLoopPop)
    (p4 : E.H.prog[oLoopTop + 3]? = some (.branchZero E.rNeedCheck oLoopPop (oLoopTop + 4)))
    (p5 : E.H.prog[oLoopTop + 4]? = some (.setConst E.rNeedCheck 0 (oLoopTop + 5)))
    (hbPow : HasBlock E.H (oLoopTop + 5)
      (checkRegsPow2Chain E.rBound E.rTmp1 E.rTmp2 E.regAt 0 E.M.numRegs (oLoopTop + 5) 1))
    (hbPop : HasBlock E.H oLoopPop [.branchOdd E.rPCode (oLoopPop + 1) (oLoopPop + 2),
      .setConst E.rDir 0 (oLoopPop + 3), .setConst E.rDir 1 (oLoopPop + 3),
      .shr E.rPCode (oLoopPop + 4), .dec E.rRemSteps (oLoopPop + 5), .copy E.rTmp1 E.rCurPC (oLoopPop + 6)])
    (hbDisp : HasBlock E.H (oLoopPop + 6) (pcDispChain E.rTmp1 20 E.M.prog.length (oLoopPop + 6) oPathTab 1))
    (W_rem t pc : Nat) (sRegs : Fin E.M.numRegs → Nat) (d : Dir) (ds' : ConnPath) (regs : Fin E.H.numRegs → Nat)
    (ps : PathState E false t pc sRegs (d :: ds') regs)
    (hW : (if (false : Bool) then 0 else if regs E.rNeedCheck = 0 then 0 else 1) +
        (t % E.Bv + (d :: ds').length) / E.Bv ≤ W_rem)
    (ht1 : t + 1 < 2 ^ E.kTv) :
    ∃ (tA wUsed : Nat) (rOut : Fin E.H.numRegs → Nat),
      wUsed ≤ (if regs E.rNeedCheck = 0 then 0 else 1) ∧
      tA ≤ wUsed * (3 * E.M.numRegs * E.L + 4 * E.M.numRegs) + 2 * E.M.prog.length + 10 ∧
      ((¬ atmGateActive E.M E.kT E.S E.n t false pc sRegs ∧ Cfg.InSpace E.S' (1, rOut) ∧
        E.H.DetRunsTo E.x.length E.S' tA (oLoopTop + 3, regs) (1, rOut)) ∨
       (atmGateActive E.M E.kT E.S E.n t false pc sRegs ∧ E.StepPre t pc sRegs ds' rOut ∧
        rOut E.rDir = (match d with | .left => 0 | .right => 1) ∧
        (t % E.Bv + ds'.length) / E.Bv ≤ W_rem - wUsed ∧
        ((t + 1) % E.Bv + ds'.length) / E.Bv ≤ W_rem - wUsed ∧
        E.H.DetRunsTo E.x.length E.S' tA (oLoopTop + 3, regs) (oPathTab + 20 * pc, rOut))) := by
  have hbnd := E.totalBits_bounds; have hL := E.totalBits_succ_le_L
  have hpop : ∃ (tP wUsed : Nat) (rPop : E.Rg → Nat),
      tP ≤ wUsed * (3 * E.M.numRegs * E.L + 4 * E.M.numRegs) + 2 ∧ wUsed ≤ (if regs E.rNeedCheck = 0 then 0 else 1) ∧
      ((¬ (∀ i : Fin E.M.numRegs, sRegs i < 2 ^ (E.S0v + t % E.Bv)) ∧
        E.IS (1, rPop) ∧ E.DR tP (oLoopTop + 3, regs) (1, rPop)) ∨
       ((∀ i : Fin E.M.numRegs, sRegs i < 2 ^ (E.S0v + t % E.Bv)) ∧ rPop E.rNeedCheck = 0 ∧
        (∀ r : E.Rg, notIn r.1 [24, 27, 28] → rPop r = regs r) ∧
        E.Rc (oLoopTop + 3, regs) tP oLoopPop rPop)) := by
    by_cases hnc : regs E.rNeedCheck = 0
    · exact ⟨1, 0, regs, by omega, by simp [hnc], Or.inr ⟨(ps.hNeed rfl).1 hnc, hnc, fun _ _ => rfl,
        (Reach.refl (ps.hsp (oLoopTop + 3))).bzT p4 hnc⟩⟩
    · obtain ⟨hNC1, htmod0⟩ := (ps.hNeed rfl).2 hnc
      have s5 := ((Reach.refl (n := E.x.length) (ps.hsp (oLoopTop + 3))).bzF p4 hnc).setConst p5 p2
      obtain ⟨tChk, htChk, rPop, hNC_p, hPr_p, sChk⟩ := s5.doCheckPow2 (bndV := E.S0v + t % E.Bv) nf nf nf
        (fun _ => ⟨cns, cns⟩)
        hbPow E.hR_pos (by rw [un, (ps.hMod rfl).2.2])
      have hBL : E.S0v + t % E.Bv ≤ E.L := by rw [htmod0]; omega
      have htChk_L : tChk ≤ 3 * E.M.numRegs * E.L + 4 * E.M.numRegs :=
        nat_mul_linear_le htChk hBL
      have hpres : ∀ r : E.Rg, notIn r.1 [24, 27, 28] → rPop r = regs r := fun r hn => by
        rcases hn with ⟨h1, h2, h3, _⟩
        rw [hPr_p r (nfin h2) (nfin h3), upd_ne _ h1.symm]
      have hiff : (∀ j < E.M.numRegs, s5.r (E.regAt j) < 2 ^ (E.S0v + t % E.Bv)) ↔
          ∀ i : Fin E.M.numRegs, sRegs i < 2 ^ (E.S0v + t % E.Bv) :=
        have hsl : ∀ k (hk : k < E.M.numRegs), s5.r (E.regAt k) = sRegs ⟨k, hk⟩ := fun k hk => by
          change updateReg regs E.rNeedCheck 0 (E.regAt k) = _
          rw [urn cns, ps.hrSlots k hk]
        ⟨fun h i => hsl i.1 i.2 ▸ h i.1 i.2, fun h j hj => (hsl j hj).symm ▸ h ⟨j, hj⟩⟩
      by_cases henv : ∀ i : Fin E.M.numRegs, sRegs i < 2 ^ (E.S0v + t % E.Bv)
      · have henv' := hiff.mpr henv
        split_ifs at sChk with hcond
        · rw [hoPop] at sChk
          refine ⟨2 + tChk, 1, rPop, by omega, by simp [hnc], Or.inr ⟨henv, ?_, hpres, sChk⟩⟩
          rw [hPr_p E.rNeedCheck nf nf]; exact urs
        · exact absurd henv' (by simpa [Reach.r] using hcond)
      · split_ifs at sChk with hcond
        · exact absurd (hiff.mp (by simpa [Reach.r] using hcond)) henv
        · exact ⟨2 + tChk, 1, rPop, by omega, by simp [hnc], Or.inl ⟨henv, sChk.hsp, sChk.run⟩⟩
  obtain ⟨tP, wUsed, rPop, htP, hwUsed, hPopRes⟩ := hpop
  rcases hPopRes with ⟨hnenv, hspPop, sPop⟩ | ⟨henv, hPop_NC, hPop_o, sPop⟩
  · exact ⟨tP, wUsed, rPop, by omega, by omega, Or.inl ⟨fun ha => hnenv ha.2, hspPop, sPop⟩⟩
  · have hW_bnds : (t % E.Bv + ds'.length) / E.Bv ≤ W_rem - wUsed ∧
        ((t + 1) % E.Bv + ds'.length) / E.Bv ≤ W_rem - wUsed := by
      by_cases hnc : regs E.rNeedCheck = 0
      · rw [show wUsed = 0 by simp [hnc] at hwUsed; omega]; simp [hnc] at hW
        have hmod_le : (t + 1) % E.Bv ≤ t % E.Bv + 1 := by
          rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < E.Bv)]; exact Nat.mod_le _ _
        exact ⟨Nat.le_trans (Nat.div_le_div_right (c := E.Bv) (by omega)) hW,
          Nat.le_trans (Nat.div_le_div_right (c := E.Bv) (by omega)) hW⟩
      · have hwt : t % E.Bv = 0 := ((ps.hNeed rfl).2 hnc).2; simp [hnc] at hwUsed hW
        have ht_eq : t = E.Bv * (t / E.Bv) := by
          have h := Nat.div_add_mod t E.Bv; rw [hwt, Nat.add_zero] at h; exact h.symm
        have hmod_le : (t + 1) % E.Bv ≤ 1 := by
          rw [show t + 1 = E.Bv * (t / E.Bv) + 1 by exact congrArg (· + 1) ht_eq, Nat.mul_add_mod]
          exact Nat.le_trans (Nat.mod_le _ _) (by simp)
        rw [hwt, Nat.zero_add] at hW
        have h1 := Nat.div_le_div_right (c := E.Bv) (by omega : ds'.length ≤ ds'.length + 1)
        have h2 := Nat.div_le_div_right (c := E.Bv) (by omega : (t + 1) % E.Bv + ds'.length ≤ ds'.length + 1)
        rw [hwt, Nat.zero_add]; omega
    let dNat := match d with | .left => 0 | .right => 1
    have sDir : E.Rc (oLoopTop + 3, regs) (tP + 2) (oLoopPop + 3)
        (updateReg rPop E.rDir dNat) := by
      cases hd : d
      · simpa [dNat, hd] using (sPop.boE (g? hbPop 0) (by
          rw [hPop_o E.rPCode ni, ps.hrPCode, hd]; simp [encodePath])).setConst
          (g? hbPop 1) p2
      · simpa [dNat, hd] using (sPop.boO (g? hbPop 0) (by
          rw [hPop_o E.rPCode ni, ps.hrPCode, hd]; simp [encodePath])).setConst
          (g? hbPop 2) (vp E)
    have hdiv : encodePath (d :: ds') / 2 = encodePath ds' := by cases d <;> simp [encodePath]; try omega
    have s36 := ((sDir.shr (g? hbPop 3) (by
      rw [un, hPop_o E.rPCode ni, ps.hrPCode, hdiv])).dec (g? hbPop 4) (v := ds'.length) (by
        (repeat rw [u_ne _]); rw [hPop_o E.rRemSteps ni, ps.hrRemSteps]; exact Nat.add_sub_cancel _ 1)).copy
      (g? hbPop 5) (v := pc) (by (repeat rw [u_ne _]); rw [hPop_o E.rCurPC ni, ps.hrPC])
    obtain ⟨tD, htD, rArm, hPrA, sDisp⟩ := s36.doPcDisp (v := pc) hbDisp urs
    have hrA_eq : ∀ {r : E.Rg}, notIn r.1 [24, 25, 26, 27, 28, 3] → rArm r = regs r := fun {r} hn => by
      rcases hn with ⟨h24, h25, h26, h27, h28, h3, _⟩; rw [hPrA r (nfin h27)]
      rw [upd_ne _ h27.symm, upd_ne _ h25.symm, upd_ne _ h3.symm, upd_ne _ h26.symm, hPop_o r ⟨h24, h27, h28, trivial⟩]
    by_cases hpcP : pc < E.M.prog.length
    · simp only [hpcP, ↓reduceIte] at sDisp
      have spArm : E.StepPre t pc sRegs ds' rArm :=
        ⟨ps.base.pres (fun r hr h3 => by
            have hn5 := notIn_le13 hr (rfl : [24, 25, 26, 27, 28].all (14 ≤ ·) = true)
            exact hrA_eq ⟨hn5.1, hn5.2.1, hn5.2.2.1, hn5.2.2.2.1, hn5.2.2.2.2.1, h3, trivial⟩),
          inSpace_pc sDisp.hsp, ht1, ps.hpc_lt,
          fun i => Nat.lt_trans (henv i) (Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega)),
          by rw [hPrA E.rRemSteps nf, un, urs],
          by rw [hPrA E.rPCode nf]; (repeat rw [u_ne _]); rw [urs],
          (hrA_eq ni).trans ps.hrT, (hrA_eq ni).trans ps.hrRemT,
          (hrA_eq ni).trans (ps.hrNeg.trans (by simp)), (hrA_eq ni).trans ps.hrPC,
          fun j hj => (hrA_eq (notIn_ge30 (E.regAt_bounds j).1 rfl)).trans (ps.hrSlots j hj),
          (hrA_eq ni).trans (ps.hMod rfl).1, (hrA_eq ni).trans (ps.hMod rfl).2.1,
          (hrA_eq ni).trans (ps.hMod rfl).2.2,
          by rw [hPrA E.rNeedCheck nf]; (repeat rw [u_ne _]); exact hPop_NC⟩
      exact ⟨_, wUsed, rArm, hwUsed, by omega, Or.inr ⟨⟨hpcP, henv⟩, spArm,
        by rw [hPrA _ nf]; (repeat rw [u_ne _]); rw [urs]; cases d <;> rfl,
        hW_bnds.1, hW_bnds.2, sDisp.run⟩⟩
    · simp only [hpcP, ↓reduceIte] at sDisp
      exact ⟨_, wUsed, rArm, hwUsed, by omega, Or.inl ⟨fun ha => hpcP ha.1, sDisp.hsp, sDisp.run⟩⟩

/-- Handle negated-input transitions (`checkInputBit` with `expected = false`) in `runPathLoop`. -/
theorem runPathCheckNeg (E : AtmECEnv) (oLoopTop oNegFinish oArm : Nat)
    (hbNegZ : HasBlock E.H oNegFinish (zeroRegsChain E.regAt 0 E.M.numRegs oNegFinish))
    (hbNegTail : HasBlock E.H (oNegFinish + E.M.numRegs) [.copy (E.regAt 0) E.rWork (oNegFinish + E.M.numRegs + 1),
      .inc E.rCurT (oNegFinish + E.M.numRegs + 2), .dec E.rRemT oLoopTop])
    (t pc : Nat) (sRegs : Fin E.M.numRegs → Nat) (henv : ∀ i : Fin E.M.numRegs, sRegs i < 2 ^ (E.S0v + t % E.Bv))
    (ds' : ConnPath) (idx : Fin E.M.numRegs) (rArm : Fin E.H.numRegs → Nat)
    (spArm : E.StepPre t pc sRegs ds' rArm)
    (hbLt : HasBlock E.H (oArm + 1) (cmpLtBlock (E.regAt idx.1) E.rN E.rTmp1 E.rTmp2 E.rFlag (oArm + 1) (oArm + 14) 1))
    (hbTail : HasBlock E.H (oArm + 14) [.copy E.rWork (E.regAt idx.1) (oArm + 15),
      .setConst E.rIsNeg 1 (oArm + 16), .setConst E.rCurPC 0 (oArm + 17), .goto oNegFinish])
    (hsp0 : Cfg.InSpace E.S' (oArm + 1, rArm)) :
    (¬ sRegs idx < E.n ∧ ∃ tF ≤ 8 * E.L + 10, ∃ rF, Cfg.InSpace E.S' (1, rF) ∧
      E.H.DetRunsTo E.x.length E.S' tF (oArm + 1, rArm) (1, rF)) ∨
    (sRegs idx < E.n ∧ ∃ tN ≤ 8 * E.L + E.M.numRegs + 18, ∃ rNeg,
      PathState E true (t + 1) 0 (fun i => if i.1 = 0 then sRegs idx else 0) ds' rNeg ∧
      E.H.DetRunsTo E.x.length E.S' tN (oArm + 1, rArm) (oLoopTop, rNeg)) := by
  have hbnd := E.totalBits_bounds
  have hL_ge3 : 3 ≤ E.L := three_le_logBound E.Z E.n
  obtain ⟨hW_L, hS0_L, hkT_L, hqB_L, hkB_L, hBv2⟩ := E.totalBits_le_parts
  have hS1 : 1 ≤ E.S' := by have := E.L_le_S'; omega
  obtain ⟨tLt, htLt, rLt, hPrLt, sLt⟩ := (Reach.refl (n := E.x.length) hsp0).doCmpLt (v₁ := sRegs idx) (v₂ := E.n)
    hS1 nf nf nf cns nf cns nf cns nf
    hbLt (spArm.hrSlots idx.1 idx.2) spArm.base.hrN
  have hlt_W : sRegs idx < 2 ^ E.Wv := Nat.lt_of_lt_of_le (henv idx)
    (p2l (by have : t % E.Bv < E.Bv := Nat.mod_lt _ p2; omega))
  have hbw_idx : bitWidth (sRegs idx) ≤ E.L := by
    have := bitWidth_le_of_lt_two_pow (by have := Nat.two_pow_pos E.kBv; change 0 < E.S0v + E.Bv; omega) hlt_W; omega
  have htLt_L : tLt ≤ 8 * E.L + 6 := by
    have : max (bitWidth (sRegs idx)) (bitWidth E.n) ≤ E.L := max_le hbw_idx (bitWidth_le_logBound E.Z E.n); omega
  by_cases hlt_n : sRegs idx < E.n
  · simp only [hlt_n, ↓reduceIte] at sLt
    have hrLt_idx : rLt (E.regAt idx.1) = sRegs idx := (hPrLt _ cns
      cns cns).trans (spArm.hrSlots idx.1 idx.2)
    have sPost := (((sLt.copy (g? hbTail 0) hrLt_idx).setConst
      (g? hbTail 1) (vp E)).setConst
      (g? hbTail 2) p2).goto (g? hbTail 3)
    obtain ⟨rZ, hrZ_z, hrZ_o, sZ⟩ := sPost.doZeroRegs hbNegZ (fun a b ha hb => E.regAt_inj ha hb)
    have hrZ_pres : ∀ r : E.Rg, r.1 < 30 → notIn r.1 [16, 18, 19, 27, 28, 29] → rZ r = rArm r :=
      fun r hr ⟨h16, h18, h19, h27, h28, h29, _⟩ => by
        rw [hrZ_o r (fun j _ => E.ctrl_ne_regAt hr j)]
        rw [upd_ne _ h19.symm, upd_ne _ h18.symm, upd_ne _ h16.symm]
        exact hPrLt r (nfin h27) (nfin h28) (nfin h29)
    have hrZ_W : rZ E.rWork = sRegs idx := by
      rw [hrZ_o E.rWork (fun j _ => E.ctrl_ne_regAt' j), un, un, urs]
    have sNegEnd := ((sZ.copy (g? hbNegTail 0) hrZ_W).inc (g? hbNegTail 1)
      (v := t + 1) (by
        rw [urn (E.ctrl_ne_regAt' 0)]
        exact congrArg (· + 1) ((hrZ_pres E.rCurT lt30 ni).trans spArm.hrT))
      (Nat.lt_trans spArm.ht_nxt (E.pow_le_pow_S' (by omega)))).dec
      (g? hbNegTail 2) (v := (2 ^ E.kTv - 1) - (t + 1)) (by
        rw [un, urn (E.ctrl_ne_regAt' 0),
          (hrZ_pres E.rRemT lt30 ni).trans spArm.hrRT]; omega)
    have hrNeg_pres : ∀ r : E.Rg, r.1 < 30 → notIn r.1 [16, 17, 18, 19, 20, 27, 28, 29] →
        sNegEnd.r r = rArm r := fun r hr ⟨h16, h17, h18, h19, h20, h27, h28, h29, _⟩ => by
      dsimp [Reach.r]; rw [upd_ne _ h20.symm, upd_ne _ h17.symm, urn (E.ctrl_ne_regAt hr 0)]
      exact hrZ_pres r hr ⟨h16, h18, h19, h27, h28, h29, trivial⟩
    let negRegs : Fin E.M.numRegs → Nat := fun i => if i.1 = 0 then sRegs idx else 0
    have hnegW : ∀ i : Fin E.M.numRegs, negRegs i < 2 ^ E.Wv := fun i => by
      dsimp [negRegs]; split_ifs <;> [exact hlt_W; exact Nat.two_pow_pos _]
    have hneg_RS : sNegEnd.r E.rRemSteps = ds'.length :=
      (hrNeg_pres E.rRemSteps lt30 ni).trans spArm.hrRS
    have hneg_PC : sNegEnd.r E.rPCode = encodePath ds' :=
      (hrNeg_pres E.rPCode lt30 ni).trans spArm.hrPC
    have hneg_T : sNegEnd.r E.rCurT = t + 1 := by dsimp [Reach.r]; rw [un, urs]
    have hneg_Neg : sNegEnd.r E.rIsNeg = 1 := by
      dsimp [Reach.r]; rw [un, un, urn (E.ctrl_ne_regAt' 0),
        hrZ_o E.rIsNeg (fun j _ => E.ctrl_ne_regAt' j), un, urs]
    have hneg_CurPC : sNegEnd.r E.rCurPC = 0 := by
      dsimp [Reach.r]; rw [un, un, urn (E.ctrl_ne_regAt' 0),
        hrZ_o E.rCurPC (fun j _ => E.ctrl_ne_regAt' j), urs]
    have hneg_sl : ∀ j (hj : j < E.M.numRegs), sNegEnd.r (E.regAt j) = negRegs ⟨j, hj⟩ := fun j hj => by
      dsimp [Reach.r]; rw [urn ((E.ctrl_ne_regAt' j).symm),
        urn ((E.ctrl_ne_regAt' j).symm)]
      by_cases hj0 : j = 0
      · subst hj0; simp [negRegs]
      · rw [urn (fun h => hj0 (E.regAt_inj hj E.hR_pos h)), hrZ_z j hj]; simp [negRegs, hj0]
    have psNeg : PathState E true (t + 1) 0 negRegs ds' sNegEnd.r :=
      ⟨spArm.base.pres (fun r hr _ => hrNeg_pres r (Nat.lt_of_le_of_lt hr dc) (notIn_le13 hr rfl)),
        fun _ => sNegEnd.hsp, hneg_RS, hneg_PC, hneg_T, spArm.ht_nxt, urs,
        hneg_Neg, hneg_CurPC, Nat.two_pow_pos _, hneg_sl, hnegW,
        (fun h => by cases h), (fun h => by cases h),
        (fun _ => ⟨rfl, E.hR_pos, hlt_n, fun i hi => by simp [negRegs, hi]⟩)⟩
    exact Or.inr ⟨hlt_n, _, by omega, sNegEnd.r, psNeg, sNegEnd.run⟩
  · simp only [hlt_n, ↓reduceIte] at sLt
    exact Or.inl ⟨hlt_n, _, by omega, rLt, sLt.hsp, sLt.run⟩

/-- Single-step `followDir` transition formula at an active non-negated gate of `atmCircuit`. -/
theorem followDir_atmCircuit_active_false (E : AtmECEnv) {t pc : Nat}
    {sRegs : Fin E.M.numRegs → Nat} (hact : atmGateActive E.M E.kT E.S E.n t false pc sRegs)
    (ht1 : t + 1 < 2 ^ E.kTv) (hpc_lt : pc < 2 ^ E.qBv) (hsW : ∀ i, sRegs i < 2 ^ E.Wv)
    (d : Dir) :
    (atmCircuit E.M E.kT E.S E.n).followDir (encAtmGate E.Wv E.qBv t false pc sRegs) d =
      match E.M.prog[pc]? with
      | some (.branchExist q₀ q₁) | some (.branchUniv q₀ q₁) =>
        some (encAtmGate E.Wv E.qBv (t + 1) false
          (match d with | .left => clampPC E.M q₀ | .right => clampPC E.M q₁) sRegs)
      | some (.goto q) => some (encAtmGate E.Wv E.qBv (t + 1) false (clampPC E.M q) sRegs)
      | some (.branchZero r qZ qP) =>
        some (encAtmGate E.Wv E.qBv (t + 1) false (if sRegs r == 0 then clampPC E.M qZ else clampPC E.M qP) sRegs)
      | some (.branchOdd r qE qO) =>
        some (encAtmGate E.Wv E.qBv (t + 1) false (if sRegs r % 2 == 1 then clampPC E.M qO else clampPC E.M qE) sRegs)
      | some (.setConst dst v q) =>
        some (encAtmGate E.Wv E.qBv (t + 1) false (clampPC E.M q) (updateReg sRegs dst v))
      | some (.copy dst src q) =>
        some (encAtmGate E.Wv E.qBv (t + 1) false (clampPC E.M q) (updateReg sRegs dst (sRegs src)))
      | some (.loadLen dst q) =>
        some (encAtmGate E.Wv E.qBv (t + 1) false (clampPC E.M q) (updateReg sRegs dst E.n))
      | some (.shlBit dst b q) =>
        some (encAtmGate E.Wv E.qBv (t + 1) false (clampPC E.M q) (updateReg sRegs dst (2 * sRegs dst + b.toNat)))
      | some (.shr dst q) =>
        some (encAtmGate E.Wv E.qBv (t + 1) false (clampPC E.M q) (updateReg sRegs dst (sRegs dst / 2)))
      | some (.inc dst q) =>
        some (encAtmGate E.Wv E.qBv (t + 1) false (clampPC E.M q) (updateReg sRegs dst (sRegs dst + 1)))
      | some (.dec dst q) =>
        some (encAtmGate E.Wv E.qBv (t + 1) false (clampPC E.M q) (updateReg sRegs dst (sRegs dst - 1)))
      | some (.checkInputBit idx isExp _) =>
        if sRegs idx < E.n then
          if isExp then none
          else if d = .left then
            some (encAtmGate E.Wv E.qBv (t + 1) true 0
              (fun (i : Fin E.M.numRegs) => if i.1 = 0 then sRegs idx else 0))
          else none
        else none
      | _ => none := by
  have hg_lt : encAtmGate E.Wv E.qBv t false pc sRegs < (atmCircuit E.M E.kT E.S E.n).size := by
    rw [atmCircuit_size]; exact encAtmGate_lt (Nat.lt_of_succ_lt ht1) hpc_lt hsW
  unfold RuzzoCircuit.followDir; simp only [hg_lt, ↓reduceIte]
  unfold atmCircuit atmCircuitGate; dsimp only
  have hw : atmSlotWidth E.M E.kT E.S E.n = E.Wv := rfl
  have hqB : atmQBits E.M = E.qBv := rfl
  have hdec := decAtmGate_encAtmGate (W := E.Wv) (qBits := E.qBv) (t := t) (isNeg := false) hpc_lt hsW
  rw [hw, hqB, hdec]
  have ht1' : t + 1 < 2 ^ E.kT E.n := ht1
  simp only [hact, ↓reduceIte, Bool.false_eq_true, ht1']
  cases E.M.prog[pc]? with
  | none => rfl
  | some ins =>
    cases ins with
    | checkInputBit idx isExp oob =>
      dsimp only
      by_cases hlt : sRegs idx < E.n <;> cases isExp <;> cases oob <;> cases d <;> simp [hlt]
    | branchExist _ _ | branchUniv _ _ => cases d <;> rfl
    | accept | reject | goto _ | branchZero _ _ _ | branchOdd _ _ _ | setConst _ _ _
    | copy _ _ _ | loadLen _ _ | shlBit _ _ _ | shr _ _ | inc _ _ | dec _ _ =>
      cases d <;> rfl


end AtmECEnv

end PNP.Ruzzo81AtlasHelpers
