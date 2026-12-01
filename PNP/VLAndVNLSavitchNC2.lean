/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.VLAndVNLWitnessingBase

/-!
# `CONN` Evaluator (`nlEvalConnOracle`), `NC²` Boolean DAG Circuits, & Savitch's Theorem (`NL ⊆ NC²`)

This module builds atop `PNP.VLAndVNLWitnessingBase` in namespace `PNP.VLVNLSecondOrder` to
establish:

1. **`CONN` Equivalence & `nlEvalConnOracle` (`Section 1`):**
   - Exact equivalence between the bounded BFS connectivity table `evalConn` and `graphReachBool`
     (`evalConnRow_eq_graphReachBool`, `evalConn_lookup_graphReachBool`).
   - Register-level `O(log n)`-space nondeterministic block `nlEvalConnBlock` (sound and complete
     when `regs[regA]^2 < B`), together with `LSNatOracle` and the `NLBitOracle` wrapper
     `nlEvalConnOracle`.
2. **Uniform Fan-In-2 `NC²` Circuits & Savitch's Theorem (`Section 2`):**
   - `NC2Gate`, `NC2Circuit`, `WellFormed`, `evalGates`, `depthGates`, `InNC2Circuit`, and
     `NC2Witnessable`.
   - Shared balanced binary reduction tree `nc2ReduceTree` (`nc2OrTree`, `nc2AndTree`) and Savitch
     repeated Boolean matrix-squaring DAG `nc2MatPowGraph`.
   - Unconditional inclusion `inNL_subset_inNC2Circuit : ∀ L, InNL L → InNC2Circuit L`.
-/

namespace PNP.VLVNLSecondOrder

open PNP.ParisWilkieAC0FregeIndependence
open PNP.SecondOrderBoundedArith

/-! ## Section 1: `CONN` Equivalence (`evalConn`) & `nlEvalConnOracle` -/

/-- For `0 < a`, BFS rows `evalConnRow e a d` agree verbatim with `graphReachRow` from vertex `0`
over the clipped edge relation on `[0, a)`. -/
theorem evalConnRow_eq_graphReachBool (e : Word) {a : Nat} (ha : 0 < a) :
    ∀ d : Nat,
      evalConnRow e a d =
        graphReachRow (fun u v => decide (u < a ∧ v < a) && OracleCircuit.lookup e (u * a + v)) a 0 d
  | 0 => by
      dsimp only [evalConnRow, graphReachRow]
      refine List.map_congr_left fun v _ => ?_
      simp [ha, eq_comm]
  | d + 1 => by
      have ih := evalConnRow_eq_graphReachBool e ha d
      dsimp only [evalConnRow, graphReachRow]
      rw [← ih]
      refine List.map_congr_left fun v hv => ?_
      have hvLt : v < a := List.mem_range.mp hv
      congr 1
      rw [Bool.eq_iff_iff]
      simp only [List.any_eq_true, List.mem_range]
      refine exists_congr fun u => and_congr_right fun hu => ?_
      rw [decide_eq_true ⟨hu, hvLt⟩, Bool.true_and]

/-- Exact reduction of `OracleCircuit.lookup (evalConn e a s) idx` to `graphReachBool`. -/
theorem evalConn_lookup_graphReachBool (e : Word) (a s idx : Nat) :
    OracleCircuit.lookup (evalConn e a s) idx =
      if 0 < a ∧ idx / a ≤ s then
        graphReachBool (fun u v => decide (u < a ∧ v < a) && OracleCircuit.lookup e (u * a + v))
          a (idx / a) 0 (idx % a)
      else false := by
  let edge : Nat → Nat → Bool :=
    fun u v => decide (u < a ∧ v < a) && OracleCircuit.lookup e (u * a + v)
  rcases Decidable.em (0 < a ∧ idx / a ≤ s) with ⟨ha, hd⟩ | hnot
  · rw [ite_eq_left_iff.mpr (fun hn => absurd ⟨ha, hd⟩ hn)]
    have hmod : idx % a < a := Nat.mod_lt idx ha
    have hdiv : (idx / a) * a + idx % a = idx := by rw [Nat.mul_comm]; exact Nat.div_add_mod idx a
    calc
      OracleCircuit.lookup (evalConn e a s) idx
        = OracleCircuit.lookup (evalConn e a s) ((idx / a) * a + idx % a) := by rw [hdiv]
      _ = OracleCircuit.lookup (evalConnRow e a (idx / a)) (idx % a) :=
          evalConn_lookup e a s (idx / a) (idx % a) hd hmod
      _ = OracleCircuit.lookup (graphReachRow edge a 0 (idx / a)) (idx % a) := by
          rw [evalConnRow_eq_graphReachBool e ha (idx / a)]
  · rw [ite_eq_right_iff.mpr (fun h => absurd h hnot)]
    have hge : (evalConn e a s).length ≤ idx := by
      rw [evalConn_length]
      rcases Decidable.em (0 < a) with ha | ha0
      · have hs : s + 1 ≤ idx / a := by
          have : ¬ idx / a ≤ s := fun h => hnot ⟨ha, h⟩
          omega
        calc
          (s + 1) * a ≤ (idx / a) * a := Nat.mul_le_mul_right a hs
          _ ≤ (idx / a) * a + idx % a := Nat.le_add_right _ _
          _ = idx := by rw [Nat.mul_comm]; exact Nat.div_add_mod idx a
      · have ha' : a = 0 := by omega
        simp [ha']
    dsimp only [OracleCircuit.lookup]
    rw [List.getElem?_eq_none hge]; rfl

private theorem countNatLt_pos_iff_exists (p : Nat → Bool) :
    ∀ m : Nat, 0 < countNatLt p m ↔ ∃ u < m, p u = true
  | 0 => by simp [countNatLt]
  | m + 1 => by
      dsimp only [countNatLt]
      rcases Bool.dichotomy (p m) with hm | hm
      · simp only [hm, Bool.false_eq_true, ↓reduceIte, Nat.add_zero, countNatLt_pos_iff_exists p m]
        exact ⟨fun ⟨u, hu, h⟩ => ⟨u, Nat.lt_succ_of_lt hu, h⟩,
          fun ⟨u, hu, h⟩ => match Nat.lt_succ_iff_lt_or_eq.mp hu with
            | Or.inl hlt => ⟨u, hlt, h⟩
            | Or.inr rfl => by rw [hm] at h; cases h⟩
      · simp only [hm, ↓reduceIte]; exact ⟨fun _ => ⟨m, Nat.lt_succ_self m, hm⟩, fun _ => Nat.succ_pos _⟩

/-- Scratch register count required above `base` by `nlEvalConnBlock`. -/
def nlEvalConnScratch {ePred : Word → (Nat → Nat) → Nat → Bool}
    (eOracle : NLBitOracle ePred) : Nat :=
  3 + nlReachExistsScratch eOracle (nlEqRegOracle 0 0)

/-- Non-zero-graph helper block for `nlEvalConnBlock`: splits `regIdx / regA` and `regIdx % regA`,
checks `regIdx / regA ≤ regS`, and delegates reachability from `base` (`0`) to `base + 2` (`idx % a`). -/
private def nlEvalConnMain {ePred : Word → (Nat → Nat) → Nat → Bool}
    (eOracle : NLBitOracle ePred) (base regA regS regIdx outReg : Nat) : List NLInstr :=
  let rZero := base; let rD := base + 1; let rVtx := base + 2; let subBase := base + 3
  nlSeq [.det (.divMod rD rVtx regIdx regA 1)]
    (nlIfLt regS rD [.det (.setConst outReg 0 1)]
      (nlReachExistsBlock eOracle (nlEqRegOracle regA rVtx) subBase rZero rD outReg))

private theorem nlEvalConnMain_length {ePred : Word → (Nat → Nat) → Nat → Bool}
    (eOracle : NLBitOracle ePred) (base regA regS regIdx outReg : Nat) :
    (nlEvalConnMain eOracle base regA regS regIdx outReg).length =
      4 + (nlReachExistsBlock eOracle (nlEqRegOracle regA (base + 2)) (base + 3) base
        (base + 1) outReg).length := by
  dsimp only [nlEvalConnMain]
  rw [nlSeq_length, nlIfLt_length, List.length_singleton, List.length_singleton]; omega

private theorem nlEvalConnMain_valid {ePred : Word → (Nat → Nat) → Nat → Bool}
    (eOracle : NLBitOracle ePred) {base regA regS regIdx outReg : Nat}
    (hA : regA < base) (hS : regS < base) (hIdx : regIdx < base) (hOut : outReg < base) :
    NLBlockValid (base + nlEvalConnScratch eOracle) 0
      (nlEvalConnMain eOracle base regA regS regIdx outReg) := by
  let R := base + nlEvalConnScratch eOracle
  have hSc : 3 ≤ nlEvalConnScratch eOracle := by
    dsimp [nlEvalConnScratch, nlReachExistsScratch, nlReachCountScratch]; omega
  have hR1 : 1 ≤ R := by omega
  have h1 : ∀ ins : LSInstr, ins.valid R 2 = true → ins.isNonHalt = true →
      ins.preservesBelow 0 = true → NLBlockValid R 0 [.det ins] :=
    fun ins a b c => nlBlockValid_singleton_det a b c
  have hminSub : max regA (base + 2) + 1 ≤ base + 3 + 7 := by
    have hmax : max regA (base + 2) ≤ base + 2 := Nat.max_le.mpr ⟨by omega, by omega⟩
    omega
  have hRE : NLBlockValid R 0
      (nlReachExistsBlock eOracle (nlEqRegOracle regA (base + 2)) (base + 3) base (base + 1) outReg) :=
    nlBlockValid_mono (r₁ := (base + 3) + nlReachExistsScratch eOracle (nlEqRegOracle regA (base + 2)))
      (r₂ := R) (b₁ := 0) (b₂ := 0)
      (by dsimp [R, nlEvalConnScratch, nlReachExistsScratch, nlEqRegOracle]; omega)
      (Nat.le_refl 0)
      (nlReachExistsBlock_valid eOracle (nlEqRegOracle regA (base + 2))
        (base := base + 3) (rSrc := base) (rLen := base + 1) (outReg := outReg)
        hminSub (by omega) (by omega) (by omega) (by omega))
  exact nlBlockValid_seq
    (h1 _ (by simp [LSInstr.valid, R]; omega) rfl (by simp [LSInstr.preservesBelow]))
    (nlBlockValid_ifLt hR1 (by omega) (by omega)
      (h1 _ (by simp [LSInstr.valid, R]; omega) rfl (by simp [LSInstr.preservesBelow])) hRE)

/-- Self-certifying nondeterministic `O(log n)`-space block computing
`OracleCircuit.lookup (evalConn e (regs[regA]) (regs[regS])) (regs[regIdx])` into `outReg`. -/
def nlEvalConnBlock {ePred : Word → (Nat → Nat) → Nat → Bool}
    (eOracle : NLBitOracle ePred) (base regA regS regIdx outReg : Nat) : List NLInstr :=
  nlSeq [.det (.setConst base 0 1)]
    (nlIfEq regA base [.det (.setConst outReg 0 1)]
      (nlEvalConnMain eOracle base regA regS regIdx outReg))

/-- Length of `nlEvalConnBlock`. -/
theorem nlEvalConnBlock_length {ePred : Word → (Nat → Nat) → Nat → Bool}
    (eOracle : NLBitOracle ePred) (base regA regS regIdx outReg : Nat) :
    (nlEvalConnBlock eOracle base regA regS regIdx outReg).length =
      8 + (nlReachExistsBlock eOracle (nlEqRegOracle regA (base + 2)) (base + 3) base
        (base + 1) outReg).length := by
  dsimp only [nlEvalConnBlock]
  rw [nlSeq_length, nlIfEq_length, List.length_singleton, List.length_singleton, nlEvalConnMain_length]
  omega

/-- Structural validity of `nlEvalConnBlock`. -/
theorem nlEvalConnBlock_valid {ePred : Word → (Nat → Nat) → Nat → Bool}
    (eOracle : NLBitOracle ePred) {base regA regS regIdx outReg : Nat}
    (hA : regA < base) (hS : regS < base) (hIdx : regIdx < base) (hOut : outReg < base) :
    NLBlockValid (base + nlEvalConnScratch eOracle) 0
      (nlEvalConnBlock eOracle base regA regS regIdx outReg) := by
  let R := base + nlEvalConnScratch eOracle
  have hSc : 3 ≤ nlEvalConnScratch eOracle := by
    dsimp [nlEvalConnScratch, nlReachExistsScratch, nlReachCountScratch]; omega
  have hR1 : 1 ≤ R := by omega
  have h1 : ∀ ins : LSInstr, ins.valid R 2 = true → ins.isNonHalt = true →
      ins.preservesBelow 0 = true → NLBlockValid R 0 [.det ins] :=
    fun ins a b c => nlBlockValid_singleton_det a b c
  exact nlBlockValid_seq
    (h1 _ (by simp [LSInstr.valid, R]; omega) rfl (by simp [LSInstr.preservesBelow]))
    (nlBlockValid_ifEq hR1 (by omega) (by omega)
      (h1 _ (by simp [LSInstr.valid, R]; omega) rfl (by simp [LSInstr.preservesBelow]))
      (nlEvalConnMain_valid eOracle hA hS hIdx hOut))

private theorem nlEvalConnSeq1_split {P : List NLInstr} {r B off k cOut : Nat} {x : Word}
    (ins : LSInstr) (b₂ : List NLInstr) {regs : Nat → Nat}
    (hB : 0 < B) (hV1 : NLBlockValid r 0 [.det ins]) (hV2 : NLBlockValid r 0 b₂)
    (hAt : NLBlockAt P off (nlSeq [.det ins] b₂))
    (hSteps : NLBlockSteps P r B x off (off + (1 + b₂.length)) k (encodeCfg B r off regs) cOut)
    (hpc : pcOf B r cOut = off + (1 + b₂.length)) :
    ∃ k1 k2 c1,
      NLBlockSteps P r B x off (off + 1) k1 (encodeCfg B r off regs) c1 ∧
      pcOf B r c1 = off + 1 ∧
      NLBlockSteps P r B x (off + 1) (off + 1 + b₂.length) k2 c1 cOut := by
  have hL : (nlSeq [.det ins] b₂).length = 1 + b₂.length := by
    rw [nlSeq_length, List.length_singleton]
  obtain ⟨k1, k2, c1, _, hs1, hpc1, hrest1⟩ := nlBlockSteps_seq_split hB x hV1 hV2 hAt
    (by rw [hL]; exact hSteps) (pcOf_encodeCfg hB r _ _) (by rw [hL]; exact hpc)
  rw [List.length_singleton] at hs1 hpc1 hrest1
  exact ⟨k1, k2, c1, hs1, hpc1, hrest1⟩

private theorem nlEvalConnMain_sound {ePred : Word → (Nat → Nat) → Nat → Bool}
    (eOracle : NLBitOracle ePred) {base regA regS regIdx outReg r B : Nat} {x e : Word}
    {P : List NLInstr} {off k : Nat} {regs : Nat → Nat} {cOut : Nat}
    (hA : regA < base) (hS : regS < base) (hIdx : regIdx < base) (hOut : outReg < base)
    (hOutA : outReg ≠ regA)
    (hr : base + nlEvalConnScratch eOracle ≤ r)
    (hB_e : lsRegBound (max 1 eOracle.minExp) x.length ≤ B)
    (hvr : ValidRegs B r regs) (hA0 : 0 < regs regA) (hZ0 : regs base = 0)
    (hAa : regs regA * regs regA < B)
    (heAgree : ∀ rg m, (∀ j < base, j ≠ outReg → rg j = regs j) → m < regs regA * regs regA →
      ePred x rg m = OracleCircuit.lookup e m)
    (hAt : NLBlockAt P off (nlEvalConnMain eOracle base regA regS regIdx outReg))
    (hSteps : NLBlockSteps P r B x off
      (off + (nlEvalConnMain eOracle base regA regS regIdx outReg).length) k
      (encodeCfg B r off regs) cOut)
    (hpcOut : pcOf B r cOut = off + (nlEvalConnMain eOracle base regA regS regIdx outReg).length) :
    let rg' := decodeRegs B r cOut
    rg' outReg = (if OracleCircuit.lookup (evalConn e (regs regA) (regs regS)) (regs regIdx) then 1 else 0) ∧
    ∀ j < base, j ≠ outReg → rg' j = regs j := by
  have hB0 : 0 < B := Nat.lt_of_lt_of_le (lsRegBound_pos _ _) hB_e
  have hB1 : lsRegBound 1 x.length ≤ B := Nat.le_trans (lsRegBound_mono (le_max_left 1 _) x.length) hB_e
  have hExit : off + (nlEvalConnMain eOracle base regA regS regIdx outReg).length < P.length := by
    have hpcLt : pcOf B r cOut < P.length := by
      dsimp only [pcOf]; exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact nlBlockSteps_dst_lt hSteps)
    rwa [hpcOut] at hpcLt
  let rZero := base; let rD := base + 1; let rVtx := base + 2; let subBase := base + 3
  let bReach := nlReachExistsBlock eOracle (nlEqRegOracle regA rVtx) subBase rZero rD outReg
  let bIf := nlIfLt regS rD [.det (.setConst outReg 0 1)] bReach
  have hr_sub : subBase + nlReachExistsScratch eOracle (nlEqRegOracle regA rVtx) ≤ r := by
    dsimp [subBase, nlEvalConnScratch, nlReachExistsScratch, nlEqRegOracle] at hr ⊢; omega
  have hR1 : 1 ≤ r := by dsimp [subBase, nlReachExistsScratch, nlReachCountScratch] at hr_sub; omega
  have hminSub : max regA rVtx + 1 ≤ subBase + 7 := by
    have hmax : max regA rVtx ≤ rVtx := Nat.max_le.mpr ⟨by omega, by omega⟩
    dsimp [subBase, rVtx] at *; omega
  have hVReach : NLBlockValid r 0 bReach := nlBlockValid_mono hr_sub (Nat.le_refl 0)
    (nlReachExistsBlock_valid eOracle (nlEqRegOracle regA rVtx)
      (base := subBase) (rSrc := rZero) (rLen := rD) (outReg := outReg)
      hminSub (by omega) (by omega) (by omega) (by omega))
  have hVIf : NLBlockValid r 0 bIf := nlBlockValid_ifLt hR1 (by omega) (by omega)
    (nlBlockValid_singleton_det (by simp [LSInstr.valid]; try omega) rfl (by simp [LSInstr.preservesBelow]))
    hVReach
  have hbIfL : bIf.length = 3 + bReach.length := by
    dsimp only [bIf]; rw [nlIfLt_length, List.length_singleton]
  have hLenMain : (nlEvalConnMain eOracle base regA regS regIdx outReg).length = 1 + bIf.length := by
    rw [nlEvalConnMain_length, hbIfL]; dsimp only [bReach, subBase, rZero, rD, rVtx]; omega
  have hpc' : pcOf B r cOut = off + (1 + bIf.length) := by rw [hpcOut, hLenMain]
  have hSteps' : NLBlockSteps P r B x off (off + (1 + bIf.length)) k (encodeCfg B r off regs) cOut := by
    rw [← hLenMain]; exact hSteps
  obtain ⟨_, _, c1, hs1, hpc1, hrest1⟩ := nlEvalConnSeq1_split (.divMod rD rVtx regIdx regA 1) bIf hB0
    (nlBlockValid_singleton_det (by simp [LSInstr.valid]; try omega) rfl (by simp [LSInstr.preservesBelow]))
    hVIf hAt hSteps' hpc'
  have hAne : regs regA ≠ 0 := by omega
  have hrg1 := nlBlockSteps_divMod_sound hB0 (by omega) (by omega) (by omega) (by omega) hAne hvr
    (nlBlockAt_seq_left hAt) (by rw [nlEvalConnMain_length] at hExit; omega) hs1 hpc1
  let rg1 := updateReg r B (updateReg r B regs rD (regs regIdx / regs regA)) rVtx (regs regIdx % regs regA)
  have hvr1 : ValidRegs B r rg1 := validRegs_updateReg hB0 (validRegs_updateReg hB0 hvr _ _) _ _
  have hc1Eq : c1 = encodeCfg B r (off + 1) rg1 := by
    dsimp only [rg1]; rw [← hrg1, ← hpc1]; exact (encodeCfg_decode hB0 r c1).symm
  have hA1 : NLBlockAt P (off + 1) bIf := by
    have := nlBlockAt_seq_right hAt; rw [List.length_singleton] at this; exact this
  rw [hc1Eq] at hrest1
  have hIf := nlBlockSteps_ifLt_sound hB0 x
    (nlBlockValid_singleton_det (by simp [LSInstr.valid]; try omega) rfl (by simp [LSInstr.preservesBelow]))
    hVReach hA1 hvr1 hrest1 (by rw [hpc']; dsimp only [bIf]; omega)
  have hBel1 : ∀ j < base, rg1 j = regs j := fun j hj => by
    dsimp [rg1]; rw [updateReg_ne (by omega), updateReg_ne (by omega)]
  have hDLtB : regs regIdx / regs regA < B :=
    Nat.lt_of_le_of_lt (Nat.div_le_self _ _) ((hvr regIdx).1 (by omega))
  have hVtxLtB : regs regIdx % regs regA < B :=
    Nat.lt_trans (Nat.mod_lt _ hA0) (Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_right _ hA0) hAa)
  have hD1 : rg1 rD = regs regIdx / regs regA := by
    dsimp [rg1]; rw [updateReg_ne (by omega), updateReg_same (by omega), Nat.mod_eq_of_lt hDLtB]
  have hVtx1 : rg1 rVtx = regs regIdx % regs regA := by
    dsimp [rg1]; rw [updateReg_same (by omega), Nat.mod_eq_of_lt hVtxLtB]
  have hZ1 : rg1 rZero = 0 := by
    dsimp [rg1, rZero]; rw [updateReg_ne (by omega), updateReg_ne (by omega), hZ0]
  have hS1 : rg1 regS = regs regS := hBel1 regS hS
  have hA1reg : rg1 regA = regs regA := hBel1 regA hA
  rcases Decidable.em (rg1 regS < rg1 rD) with hSLt | hSGe
  · obtain ⟨_, _, hsM, hpcM, hEqM⟩ := hIf.1 hSLt
    have hrgM := nlBlockSteps_setConst_sound hB0 (by omega) hvr1 (nlBlockAt_branch2_left hA1)
      (by rw [nlEvalConnMain_length] at hExit; omega) hsM (by simpa only [List.length_singleton] using hpcM)
    rw [hEqM, hrgM]
    have hFalse : OracleCircuit.lookup (evalConn e (regs regA) (regs regS)) (regs regIdx) = false := by
      rw [evalConn_lookup_graphReachBool]
      exact ite_eq_right_iff.mpr (fun ⟨_, hle⟩ => by rw [hS1, hD1] at hSLt; omega)
    rw [hFalse]
    exact ⟨by rw [updateReg_same (by omega), Nat.zero_mod]; rfl,
      fun j hj hjne => by rw [updateReg_ne hjne, hBel1 j hj]⟩
  · obtain ⟨kE, hsE⟩ := hIf.2 hSGe
    let edge : Nat → Nat → Bool :=
      fun u v => decide (u < regs regA ∧ v < regs regA) && OracleCircuit.lookup e (u * regs regA + v)
    have hedge : ∀ u v, u < rg1 regA → edge u v = true → v < rg1 regA := fun u v _ huv => by
      dsimp only [edge] at huv; rw [Bool.and_eq_true, decide_eq_true_eq] at huv
      rw [hA1reg]; exact huv.1.2
    have h4 : (off + 1) + 1 + [NLInstr.det (.setConst outReg 0 1)].length + 1 = off + 4 := by
      rw [List.length_singleton]
    have hAtR : NLBlockAt P (off + 4) bReach := by
      have h := nlBlockAt_branch2_right hA1; rwa [h4] at h
    have hsE' : NLBlockSteps P r B x (off + 4) (off + 4 + bReach.length) kE (encodeCfg B r (off + 4) rg1) cOut := by
      have hEnd : (off + 1) + bIf.length = off + 4 + bReach.length := by rw [hbIfL]; omega
      rwa [h4, hEnd] at hsE
    have hpcE : pcOf B r cOut = off + 4 + bReach.length := by rw [hpc', hbIfL]; omega
    obtain ⟨hOutE, hBelE⟩ := nlReachExistsBlock_sound eOracle (nlEqRegOracle regA rVtx)
      (edge := edge) (acc := fun t => decide (t = rg1 rVtx))
      hminSub (by dsimp [subBase, rZero]; omega) (by dsimp [subBase, rD]; omega)
      (by dsimp [subBase]; omega) (by dsimp [subBase]; omega) (by omega) (by omega) hOutA hr_sub hB_e hB1 hvr1
      (by rw [hZ1, hA1reg]; exact hA0) (by rw [hA1reg]; exact hAa)
      (fun rg m hrg hm => by
        rw [hA1reg] at hm ⊢
        have hm' := heAgree rg m (fun j hj hne => by rw [hrg j (by dsimp [subBase]; omega) hne, hBel1 j hj]) hm
        have hq : m / regs regA < regs regA := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
        have hr' : m % regs regA < regs regA := Nat.mod_lt _ hA0
        dsimp only [edge]; rw [decide_eq_true ⟨hq, hr'⟩, Bool.true_and, Nat.div_add_mod', hm'])
      (fun rg _ hrg _ => by rw [hrg rVtx (by dsimp [subBase, rVtx]; omega) (by omega)])
      hedge hAtR hsE' hpcE
    have hiff : (0 < countNatLt (fun t => graphReachBool edge (rg1 regA) (rg1 rD) (rg1 rZero) t &&
          decide (t = rg1 rVtx)) (rg1 regA)) ↔
        OracleCircuit.lookup (evalConn e (regs regA) (regs regS)) (regs regIdx) = true := by
      rw [countNatLt_pos_iff_exists, hA1reg, hD1, hZ1, hVtx1, evalConn_lookup_graphReachBool]
      have hle : regs regIdx / regs regA ≤ regs regS := by rw [hS1, hD1] at hSGe; omega
      rw [ite_eq_left_iff.mpr (fun hn => absurd ⟨hA0, hle⟩ hn)]
      constructor
      · rintro ⟨t, _, ht⟩; rcases (Bool.and_eq_true _ _).mp ht with ⟨hG, hteq⟩
        rw [decide_eq_true_eq] at hteq; subst hteq; exact hG
      · intro hG; exact ⟨regs regIdx % regs regA, Nat.mod_lt _ hA0, by rw [hG, decide_eq_true rfl]; rfl⟩
    refine ⟨?_, fun j hj hjne => (hBelE j (by dsimp [subBase]; omega) hjne).trans (hBel1 j hj)⟩
    rw [hOutE]
    rcases Bool.dichotomy (OracleCircuit.lookup (evalConn e (regs regA) (regs regS)) (regs regIdx)) with hF | hT
    · rw [hF]; simp only [Bool.false_eq_true, ↓reduceIte]; split_ifs with hPos
      · rw [hiff, hF] at hPos; cases hPos
      · rfl
    · rw [hT]; simp only [↓reduceIte]; split_ifs with hPos
      · rfl
      · rw [hiff] at hPos; exact absurd hT hPos

private theorem nlEvalConnMain_complete {ePred : Word → (Nat → Nat) → Nat → Bool}
    (eOracle : NLBitOracle ePred) {base regA regS regIdx outReg r B : Nat} {x e : Word}
    {P : List NLInstr} {off : Nat} {regs : Nat → Nat}
    (hA : regA < base) (hS : regS < base) (hIdx : regIdx < base) (hOut : outReg < base)
    (hOutA : outReg ≠ regA)
    (hr : base + nlEvalConnScratch eOracle ≤ r)
    (hB_e : lsRegBound (max 1 eOracle.minExp) x.length ≤ B)
    (hvr : ValidRegs B r regs) (hA0 : 0 < regs regA) (hZ0 : regs base = 0)
    (hAa : regs regA * regs regA < B)
    (heAgree : ∀ rg m, (∀ j < base, j ≠ outReg → rg j = regs j) → m < regs regA * regs regA →
      ePred x rg m = OracleCircuit.lookup e m)
    (hAt : NLBlockAt P off (nlEvalConnMain eOracle base regA regS regIdx outReg))
    (hEx : off + (nlEvalConnMain eOracle base regA regS regIdx outReg).length < P.length) :
    ∃ k rg',
      NLBlockSteps P r B x off (off + (nlEvalConnMain eOracle base regA regS regIdx outReg).length) k
        (encodeCfg B r off regs)
        (encodeCfg B r (off + (nlEvalConnMain eOracle base regA regS regIdx outReg).length) rg') ∧
      ValidRegs B r rg' ∧
      rg' outReg = (if OracleCircuit.lookup (evalConn e (regs regA) (regs regS)) (regs regIdx) then 1 else 0) ∧
      ∀ j < base, j ≠ outReg → rg' j = regs j := by
  have hB0 : 0 < B := Nat.lt_of_lt_of_le (lsRegBound_pos _ _) hB_e
  have hB1 : lsRegBound 1 x.length ≤ B := Nat.le_trans (lsRegBound_mono (le_max_left 1 _) x.length) hB_e
  let rZero := base; let rD := base + 1; let rVtx := base + 2; let subBase := base + 3
  let bReach := nlReachExistsBlock eOracle (nlEqRegOracle regA rVtx) subBase rZero rD outReg
  let bIf := nlIfLt regS rD [.det (.setConst outReg 0 1)] bReach
  have hr_sub : subBase + nlReachExistsScratch eOracle (nlEqRegOracle regA rVtx) ≤ r := by
    dsimp [subBase, nlEvalConnScratch, nlReachExistsScratch, nlEqRegOracle] at hr ⊢; omega
  have hAne : regs regA ≠ 0 := by omega
  obtain ⟨k1, hs1⟩ := nlBlockSteps_divMod_complete x hB0 (by omega) (by omega) (by omega) (by omega) hAne hvr
    (nlBlockAt_seq_left hAt) (by rw [nlEvalConnMain_length] at hEx; omega)
  let rg1 := updateReg r B (updateReg r B regs rD (regs regIdx / regs regA)) rVtx (regs regIdx % regs regA)
  have hvr1 : ValidRegs B r rg1 := validRegs_updateReg hB0 (validRegs_updateReg hB0 hvr _ _) _ _
  have hA1 : NLBlockAt P (off + 1) bIf := by
    have := nlBlockAt_seq_right hAt; rw [List.length_singleton] at this; exact this
  have hbIfL : bIf.length = 3 + bReach.length := by
    dsimp only [bIf]; rw [nlIfLt_length, List.length_singleton]
  have hEx1 : (off + 1) + bIf.length < P.length := by
    rw [nlEvalConnMain_length] at hEx; rw [hbIfL]; dsimp only [bReach, subBase, rZero, rD, rVtx] at *; omega
  have hBel1 : ∀ j < base, rg1 j = regs j := fun j hj => by
    dsimp [rg1]; rw [updateReg_ne (by omega), updateReg_ne (by omega)]
  have hDLtB : regs regIdx / regs regA < B :=
    Nat.lt_of_le_of_lt (Nat.div_le_self _ _) ((hvr regIdx).1 (by omega))
  have hVtxLtB : regs regIdx % regs regA < B :=
    Nat.lt_trans (Nat.mod_lt _ hA0) (Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_right _ hA0) hAa)
  have hD1 : rg1 rD = regs regIdx / regs regA := by
    dsimp [rg1]; rw [updateReg_ne (by omega), updateReg_same (by omega), Nat.mod_eq_of_lt hDLtB]
  have hVtx1 : rg1 rVtx = regs regIdx % regs regA := by
    dsimp [rg1]; rw [updateReg_same (by omega), Nat.mod_eq_of_lt hVtxLtB]
  have hZ1 : rg1 rZero = 0 := by
    dsimp [rg1, rZero]; rw [updateReg_ne (by omega), updateReg_ne (by omega), hZ0]
  have hS1 : rg1 regS = regs regS := hBel1 regS hS
  have hA1reg : rg1 regA = regs regA := hBel1 regA hA
  have hLenMain : (nlEvalConnMain eOracle base regA regS regIdx outReg).length = 1 + bIf.length := by
    rw [nlEvalConnMain_length, hbIfL]; dsimp only [bReach, subBase, rZero, rD, rVtx]; omega
  obtain ⟨k2, rg2, hs2, hvr2, hOut2, hBel2⟩ : ∃ k2 rg2,
      NLBlockSteps P r B x (off + 1) (off + 1 + bIf.length) k2
        (encodeCfg B r (off + 1) rg1) (encodeCfg B r (off + 1 + bIf.length) rg2) ∧
      ValidRegs B r rg2 ∧
      rg2 outReg = (if OracleCircuit.lookup (evalConn e (regs regA) (regs regS)) (regs regIdx) then 1 else 0) ∧
      ∀ j < base, j ≠ outReg → rg2 j = regs j := by
    rcases Decidable.em (rg1 regS < rg1 rD) with hSLt | hSGe
    · obtain ⟨kT, hsT⟩ := nlBlockSteps_setConst_complete x hB0 (by omega) hvr1 (nlBlockAt_branch2_left hA1)
        (by rw [hbIfL] at hEx1; omega)
      let rg2 := updateReg r B rg1 outReg 0; have hvr2 : ValidRegs B r rg2 := validRegs_updateReg hB0 hvr1 outReg 0
      obtain ⟨kIf, hsIf⟩ := nlBlockSteps_ifLt_complete_pos hB0 hvr1 hA1 hEx1 hSLt
        (by simpa only [List.length_singleton] using hsT) (pcOf_encodeCfg hB0 r _ _)
      rw [decodeRegs_encodeCfg hB0 r _ hvr2] at hsIf
      have hFalse : OracleCircuit.lookup (evalConn e (regs regA) (regs regS)) (regs regIdx) = false := by
        rw [evalConn_lookup_graphReachBool]
        exact ite_eq_right_iff.mpr (fun ⟨_, hle⟩ => by rw [hS1, hD1] at hSLt; omega)
      refine ⟨kIf, rg2, hsIf, hvr2, ?_, fun j hj hjne => by dsimp [rg2]; rw [updateReg_ne hjne, hBel1 j hj]⟩
      dsimp [rg2]; rw [updateReg_same (by omega), Nat.zero_mod, hFalse]; rfl
    · let edge : Nat → Nat → Bool :=
        fun u v => decide (u < regs regA ∧ v < regs regA) && OracleCircuit.lookup e (u * regs regA + v)
      have hedge : ∀ u v, u < rg1 regA → edge u v = true → v < rg1 regA := fun u v _ huv => by
        dsimp only [edge] at huv; rw [Bool.and_eq_true, decide_eq_true_eq] at huv
        rw [hA1reg]; exact huv.1.2
      have hminSub : max regA rVtx + 1 ≤ subBase + 7 := by
        have hmax : max regA rVtx ≤ rVtx := Nat.max_le.mpr ⟨by omega, by omega⟩
        dsimp [subBase, rVtx] at *; omega
      have h4 : (off + 1) + 1 + [NLInstr.det (.setConst outReg 0 1)].length + 1 = off + 4 := by
        rw [List.length_singleton]
      have hAtR : NLBlockAt P (off + 4) bReach := by
        have h := nlBlockAt_branch2_right hA1; rwa [h4] at h
      obtain ⟨kE, rg2, hsE, hvr2, hOutE, hBelE⟩ := nlReachExistsBlock_complete eOracle (nlEqRegOracle regA rVtx)
        (edge := edge) (acc := fun t => decide (t = rg1 rVtx))
        hminSub (by dsimp [subBase, rZero]; omega) (by dsimp [subBase, rD]; omega)
        (by dsimp [subBase]; omega) (by dsimp [subBase]; omega) (by omega) (by omega) hOutA hr_sub hB_e hB1 hvr1
        (by rw [hZ1, hA1reg]; exact hA0) (by rw [hA1reg]; exact hAa)
        (fun rg m hrg hm => by
          rw [hA1reg] at hm ⊢
          have hm' := heAgree rg m (fun j hj hne => by rw [hrg j (by dsimp [subBase]; omega) hne, hBel1 j hj]) hm
          have hq : m / regs regA < regs regA := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
          have hr' : m % regs regA < regs regA := Nat.mod_lt _ hA0
          dsimp only [edge]; rw [decide_eq_true ⟨hq, hr'⟩, Bool.true_and, Nat.div_add_mod', hm'])
        (fun rg _ hrg _ => by rw [hrg rVtx (by dsimp [subBase, rVtx]; omega) (by omega)])
        hedge hAtR (by rw [hbIfL] at hEx1; dsimp only [bReach] at hEx1; omega)
      have hsE' : NLBlockSteps P r B x ((off + 1) + 1 + [NLInstr.det (.setConst outReg 0 1)].length + 1)
          ((off + 1) + bIf.length) kE
          (encodeCfg B r ((off + 1) + 1 + [NLInstr.det (.setConst outReg 0 1)].length + 1) rg1)
          (encodeCfg B r ((off + 1) + bIf.length) rg2) := by
        have hEnd : off + 4 + bReach.length = (off + 1) + bIf.length := by rw [hbIfL]; omega
        dsimp only [bReach] at hEnd
        rw [h4, ← hEnd]; exact hsE
      obtain ⟨kIf, hsIf⟩ := nlBlockSteps_ifLt_complete_neg hB0 hvr1 hA1 hEx1 hSGe hsE'
      have hiff : (0 < countNatLt (fun t => graphReachBool edge (rg1 regA) (rg1 rD) (rg1 rZero) t &&
            decide (t = rg1 rVtx)) (rg1 regA)) ↔
          OracleCircuit.lookup (evalConn e (regs regA) (regs regS)) (regs regIdx) = true := by
        rw [countNatLt_pos_iff_exists, hA1reg, hD1, hZ1, hVtx1, evalConn_lookup_graphReachBool]
        have hle : regs regIdx / regs regA ≤ regs regS := by rw [hS1, hD1] at hSGe; omega
        rw [ite_eq_left_iff.mpr (fun hn => absurd ⟨hA0, hle⟩ hn)]
        constructor
        · rintro ⟨t, _, ht⟩; rcases (Bool.and_eq_true _ _).mp ht with ⟨hG, hteq⟩
          rw [decide_eq_true_eq] at hteq; subst hteq; exact hG
        · intro hG; exact ⟨regs regIdx % regs regA, Nat.mod_lt _ hA0, by rw [hG, decide_eq_true rfl]; rfl⟩
      refine ⟨kIf, rg2, hsIf, hvr2, ?_, fun j hj hjne => (hBelE j (by dsimp [subBase]; omega) hjne).trans (hBel1 j hj)⟩
      rw [hOutE]
      rcases Bool.dichotomy (OracleCircuit.lookup (evalConn e (regs regA) (regs regS)) (regs regIdx)) with hF | hT
      · rw [hF]; simp only [Bool.false_eq_true, ↓reduceIte]; split_ifs with hPos
        · rw [hiff, hF] at hPos; cases hPos
        · rfl
      · rw [hT]; simp only [↓reduceIte]; split_ifs with hPos
        · rfl
        · rw [hiff] at hPos; exact absurd hT hPos
  have hs1' : NLBlockSteps P r B x off (off + [NLInstr.det (.divMod rD rVtx regIdx regA 1)].length) k1
      (encodeCfg B r off regs) (encodeCfg B r (off + [NLInstr.det (.divMod rD rVtx regIdx regA 1)].length) rg1) := by
    rw [List.length_singleton]; exact hs1
  have hs2' : NLBlockSteps P r B x (off + [NLInstr.det (.divMod rD rVtx regIdx regA 1)].length)
      (off + [NLInstr.det (.divMod rD rVtx regIdx regA 1)].length + bIf.length) k2
      (encodeCfg B r (off + [NLInstr.det (.divMod rD rVtx regIdx regA 1)].length) rg1)
      (encodeCfg B r (off + [NLInstr.det (.divMod rD rVtx regIdx regA 1)].length + bIf.length) rg2) := by
    rw [List.length_singleton]; exact hs2
  have hsAll := nlBlockSteps_seq hs1' hs2'
  have hEqM : off + (nlSeq [.det (.divMod rD rVtx regIdx regA 1)] bIf).length =
      off + (nlEvalConnMain eOracle base regA regS regIdx outReg).length := by
    rw [nlSeq_length, List.length_singleton, hLenMain]
  have hEndM : off + [NLInstr.det (.divMod rD rVtx regIdx regA 1)].length + bIf.length =
      off + (nlEvalConnMain eOracle base regA regS regIdx outReg).length := by
    rw [List.length_singleton, hLenMain]; exact Nat.add_assoc _ _ _
  rw [hEqM, hEndM] at hsAll
  exact ⟨k1 + k2, rg2, hsAll, hvr2, hOut2, hBel2⟩

/-- Soundness of `nlEvalConnBlock`: any exiting execution writes the bit of `evalConn e a s` at `idx`
into `outReg`, preserving registers `< base` other than `outReg`. -/
theorem nlEvalConnBlock_sound {ePred : Word → (Nat → Nat) → Nat → Bool}
    (eOracle : NLBitOracle ePred) {base regA regS regIdx outReg r B : Nat} {x e : Word}
    {P : List NLInstr} {off k : Nat} {regs : Nat → Nat} {cOut : Nat}
    (hA : regA < base) (hS : regS < base) (hIdx : regIdx < base) (hOut : outReg < base)
    (hOutA : outReg ≠ regA)
    (hr : base + nlEvalConnScratch eOracle ≤ r)
    (hB_e : lsRegBound (max 1 eOracle.minExp) x.length ≤ B)
    (hvr : ValidRegs B r regs) (hAa : regs regA * regs regA < B)
    (heAgree : ∀ rg m, (∀ j < base, j ≠ outReg → rg j = regs j) → m < regs regA * regs regA →
      ePred x rg m = OracleCircuit.lookup e m)
    (hAt : NLBlockAt P off (nlEvalConnBlock eOracle base regA regS regIdx outReg))
    (hSteps : NLBlockSteps P r B x off
      (off + (nlEvalConnBlock eOracle base regA regS regIdx outReg).length) k
      (encodeCfg B r off regs) cOut)
    (hpcOut : pcOf B r cOut = off + (nlEvalConnBlock eOracle base regA regS regIdx outReg).length) :
    let rg' := decodeRegs B r cOut
    rg' outReg = (if OracleCircuit.lookup (evalConn e (regs regA) (regs regS)) (regs regIdx) then 1 else 0) ∧
    ∀ j < base, j ≠ outReg → rg' j = regs j := by
  have hB0 : 0 < B := Nat.lt_of_lt_of_le (lsRegBound_pos _ _) hB_e
  have hExit : off + (nlEvalConnBlock eOracle base regA regS regIdx outReg).length < P.length := by
    have hpcLt : pcOf B r cOut < P.length := by
      dsimp only [pcOf]; exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact nlBlockSteps_dst_lt hSteps)
    rwa [hpcOut] at hpcLt
  let bMain := nlEvalConnMain eOracle base regA regS regIdx outReg
  let bIf := nlIfEq regA base [.det (.setConst outReg 0 1)] bMain
  have hSc : 3 ≤ nlEvalConnScratch eOracle := by
    dsimp [nlEvalConnScratch, nlReachExistsScratch, nlReachCountScratch]; omega
  have hVMain : NLBlockValid r 0 bMain := nlBlockValid_mono hr (Nat.le_refl 0)
    (nlEvalConnMain_valid eOracle hA hS hIdx hOut)
  have hVIf : NLBlockValid r 0 bIf := nlBlockValid_ifEq (by omega) (by omega) (by omega)
    (nlBlockValid_singleton_det (by simp [LSInstr.valid]; omega) rfl (by simp [LSInstr.preservesBelow]))
    hVMain
  have hbIfL : bIf.length = 3 + bMain.length := by
    dsimp only [bIf]; rw [nlIfEq_length, List.length_singleton]
  have hLenBlk : (nlEvalConnBlock eOracle base regA regS regIdx outReg).length = 1 + bIf.length := by
    rw [nlEvalConnBlock_length, hbIfL]; dsimp only [bMain]; rw [nlEvalConnMain_length]; omega
  have hpc' : pcOf B r cOut = off + (1 + bIf.length) := by rw [hpcOut, hLenBlk]
  have hSteps' : NLBlockSteps P r B x off (off + (1 + bIf.length)) k (encodeCfg B r off regs) cOut := by
    rw [← hLenBlk]; exact hSteps
  obtain ⟨_, _, c1, hs1, hpc1, hrest1⟩ := nlEvalConnSeq1_split (.setConst base 0 1) bIf hB0
    (nlBlockValid_singleton_det (by simp [LSInstr.valid]; omega) rfl (by simp [LSInstr.preservesBelow]))
    hVIf hAt hSteps' hpc'
  have hrg1 := nlBlockSteps_setConst_sound hB0 (by omega) hvr (nlBlockAt_seq_left hAt)
    (by rw [nlEvalConnBlock_length] at hExit; omega) hs1 hpc1
  let rg1 := updateReg r B regs base 0; have hvr1 : ValidRegs B r rg1 := validRegs_updateReg hB0 hvr base 0
  have hc1Eq : c1 = encodeCfg B r (off + 1) rg1 := by
    dsimp only [rg1]; rw [← hrg1, ← hpc1]; exact (encodeCfg_decode hB0 r c1).symm
  have hA1 : NLBlockAt P (off + 1) bIf := by
    have := nlBlockAt_seq_right hAt; rw [List.length_singleton] at this; exact this
  rw [hc1Eq] at hrest1
  have hIf := nlBlockSteps_ifEq_sound hB0 x
    (nlBlockValid_singleton_det (by simp [LSInstr.valid]; omega) rfl (by simp [LSInstr.preservesBelow]))
    hVMain hA1 hvr1 hrest1 (by rw [hpc']; dsimp only [bIf]; omega)
  have hBel1 : ∀ j < base, rg1 j = regs j := fun j hj => by dsimp [rg1]; rw [updateReg_ne (by omega)]
  have hZ1 : rg1 base = 0 := by dsimp [rg1]; rw [updateReg_same (by omega), Nat.zero_mod]
  have hA1reg : rg1 regA = regs regA := hBel1 regA hA
  rcases Nat.eq_zero_or_pos (regs regA) with ha0 | haPos
  · obtain ⟨_, _, hsM, hpcM, hEqM⟩ := hIf.1 (by rw [hA1reg, hZ1, ha0])
    have hrgM := nlBlockSteps_setConst_sound hB0 (by omega) hvr1 (nlBlockAt_branch2_left hA1)
      (by rw [nlEvalConnBlock_length] at hExit; omega)
      hsM (by simpa only [List.length_singleton] using hpcM)
    rw [hEqM, hrgM]
    have hFalse : OracleCircuit.lookup (evalConn e (regs regA) (regs regS)) (regs regIdx) = false := by
      dsimp only [OracleCircuit.lookup]
      rw [List.getElem?_eq_none (by rw [evalConn_length, ha0, Nat.mul_zero]; exact Nat.zero_le _)]; rfl
    rw [hFalse]
    exact ⟨by rw [updateReg_same (by omega), Nat.zero_mod]; rfl,
      fun j hj hjne => by rw [updateReg_ne hjne, hBel1 j hj]⟩
  · obtain ⟨kE, hsE⟩ := hIf.2 (by rw [hA1reg, hZ1]; omega)
    have h4 : (off + 1) + 1 + [NLInstr.det (.setConst outReg 0 1)].length + 1 = off + 4 := by
      rw [List.length_singleton]
    have hAtM : NLBlockAt P (off + 4) bMain := by
      have h := nlBlockAt_branch2_right hA1; rwa [h4] at h
    have hsE' : NLBlockSteps P r B x (off + 4) (off + 4 + bMain.length) kE (encodeCfg B r (off + 4) rg1) cOut := by
      have hEnd : (off + 1) + bIf.length = off + 4 + bMain.length := by rw [hbIfL]; omega
      rwa [h4, hEnd] at hsE
    have hpcE : pcOf B r cOut = off + 4 + bMain.length := by rw [hpc', hbIfL]; omega
    obtain ⟨hOutE, hBelE⟩ := nlEvalConnMain_sound eOracle hA hS hIdx hOut hOutA hr hB_e hvr1
      (by rw [hA1reg]; exact haPos) hZ1 (by rw [hA1reg]; exact hAa)
      (fun rg m hrg hm => heAgree rg m (fun j hj hne => (hrg j hj hne).trans (hBel1 j hj)) (by rwa [← hA1reg]))
      hAtM hsE' hpcE
    rw [hBel1 regA hA, hBel1 regS hS, hBel1 regIdx hIdx] at hOutE
    exact ⟨hOutE, fun j hj hjne => (hBelE j hj hjne).trans (hBel1 j hj)⟩

/-- Completeness of `nlEvalConnBlock`: an exiting execution exists whenever `regs[regA]^2 < B`. -/
theorem nlEvalConnBlock_complete {ePred : Word → (Nat → Nat) → Nat → Bool}
    (eOracle : NLBitOracle ePred) {base regA regS regIdx outReg r B : Nat} {x e : Word}
    {P : List NLInstr} {off : Nat} {regs : Nat → Nat}
    (hA : regA < base) (hS : regS < base) (hIdx : regIdx < base) (hOut : outReg < base)
    (hOutA : outReg ≠ regA)
    (hr : base + nlEvalConnScratch eOracle ≤ r)
    (hB_e : lsRegBound (max 1 eOracle.minExp) x.length ≤ B)
    (hvr : ValidRegs B r regs) (hAa : regs regA * regs regA < B)
    (heAgree : ∀ rg m, (∀ j < base, j ≠ outReg → rg j = regs j) → m < regs regA * regs regA →
      ePred x rg m = OracleCircuit.lookup e m)
    (hAt : NLBlockAt P off (nlEvalConnBlock eOracle base regA regS regIdx outReg))
    (hEx : off + (nlEvalConnBlock eOracle base regA regS regIdx outReg).length < P.length) :
    ∃ k rg',
      NLBlockSteps P r B x off (off + (nlEvalConnBlock eOracle base regA regS regIdx outReg).length) k
        (encodeCfg B r off regs)
        (encodeCfg B r (off + (nlEvalConnBlock eOracle base regA regS regIdx outReg).length) rg') ∧
      ValidRegs B r rg' ∧
      rg' outReg = (if OracleCircuit.lookup (evalConn e (regs regA) (regs regS)) (regs regIdx) then 1 else 0) ∧
      ∀ j < base, j ≠ outReg → rg' j = regs j := by
  have hB0 : 0 < B := Nat.lt_of_lt_of_le (lsRegBound_pos _ _) hB_e
  have hSc : 3 ≤ nlEvalConnScratch eOracle := by
    dsimp [nlEvalConnScratch, nlReachExistsScratch, nlReachCountScratch]; omega
  let bMain := nlEvalConnMain eOracle base regA regS regIdx outReg
  let bIf := nlIfEq regA base [.det (.setConst outReg 0 1)] bMain
  obtain ⟨k1, hs1⟩ := nlBlockSteps_setConst_complete x hB0 (by omega) hvr (nlBlockAt_seq_left hAt)
    (by rw [nlEvalConnBlock_length] at hEx; omega)
  let rg1 := updateReg r B regs base 0; have hvr1 : ValidRegs B r rg1 := validRegs_updateReg hB0 hvr base 0
  have hA1 : NLBlockAt P (off + 1) bIf := by
    have := nlBlockAt_seq_right hAt; rw [List.length_singleton] at this; exact this
  have hbIfL : bIf.length = 3 + bMain.length := by
    dsimp only [bIf]; rw [nlIfEq_length, List.length_singleton]
  have hEx1 : (off + 1) + bIf.length < P.length := by
    rw [nlEvalConnBlock_length] at hEx
    rw [hbIfL]; dsimp only [bMain]; rw [nlEvalConnMain_length]; omega
  have hBel1 : ∀ j < base, rg1 j = regs j := fun j hj => by dsimp [rg1]; rw [updateReg_ne (by omega)]
  have hZ1 : rg1 base = 0 := by dsimp [rg1]; rw [updateReg_same (by omega), Nat.zero_mod]
  have hA1reg : rg1 regA = regs regA := hBel1 regA hA
  have hLenBlk : (nlEvalConnBlock eOracle base regA regS regIdx outReg).length = 1 + bIf.length := by
    rw [nlEvalConnBlock_length, hbIfL]; dsimp only [bMain]; rw [nlEvalConnMain_length]; omega
  obtain ⟨k2, rg2, hs2, hvr2, hOut2, hBel2⟩ : ∃ k2 rg2,
      NLBlockSteps P r B x (off + 1) (off + 1 + bIf.length) k2
        (encodeCfg B r (off + 1) rg1) (encodeCfg B r (off + 1 + bIf.length) rg2) ∧
      ValidRegs B r rg2 ∧
      rg2 outReg = (if OracleCircuit.lookup (evalConn e (regs regA) (regs regS)) (regs regIdx) then 1 else 0) ∧
      ∀ j < base, j ≠ outReg → rg2 j = regs j := by
    rcases Nat.eq_zero_or_pos (regs regA) with ha0 | haPos
    · obtain ⟨kT, hsT⟩ := nlBlockSteps_setConst_complete x hB0 (by omega) hvr1 (nlBlockAt_branch2_left hA1)
        (by rw [hbIfL] at hEx1; omega)
      let rg2 := updateReg r B rg1 outReg 0; have hvr2 : ValidRegs B r rg2 := validRegs_updateReg hB0 hvr1 outReg 0
      obtain ⟨kIf, hsIf⟩ := nlBlockSteps_ifEq_complete_pos hB0 hvr1 hA1 hEx1 (by rw [hA1reg, hZ1, ha0])
        (by simpa only [List.length_singleton] using hsT) (pcOf_encodeCfg hB0 r _ _)
      rw [decodeRegs_encodeCfg hB0 r _ hvr2] at hsIf
      have hFalse : OracleCircuit.lookup (evalConn e (regs regA) (regs regS)) (regs regIdx) = false := by
        dsimp only [OracleCircuit.lookup]
        rw [List.getElem?_eq_none (by rw [evalConn_length, ha0, Nat.mul_zero]; exact Nat.zero_le _)]; rfl
      refine ⟨kIf, rg2, hsIf, hvr2, ?_, fun j hj hjne => by dsimp [rg2]; rw [updateReg_ne hjne, hBel1 j hj]⟩
      dsimp [rg2]; rw [updateReg_same (by omega), Nat.zero_mod, hFalse]; rfl
    · have h4 : (off + 1) + 1 + [NLInstr.det (.setConst outReg 0 1)].length + 1 = off + 4 := by
        rw [List.length_singleton]
      have hAtM : NLBlockAt P (off + 4) bMain := by
        have h := nlBlockAt_branch2_right hA1; rwa [h4] at h
      obtain ⟨kE, rg2, hsE, hvr2, hOutE, hBelE⟩ := nlEvalConnMain_complete eOracle hA hS hIdx hOut hOutA
        hr hB_e hvr1 (by rw [hA1reg]; exact haPos) hZ1 (by rw [hA1reg]; exact hAa)
        (fun rg m hrg hm => heAgree rg m (fun j hj hne => (hrg j hj hne).trans (hBel1 j hj)) (by rwa [← hA1reg]))
        hAtM (by rw [hbIfL] at hEx1; dsimp only [bMain] at hEx1; omega)
      have hsE' : NLBlockSteps P r B x ((off + 1) + 1 + [NLInstr.det (.setConst outReg 0 1)].length + 1)
          ((off + 1) + bIf.length) kE
          (encodeCfg B r ((off + 1) + 1 + [NLInstr.det (.setConst outReg 0 1)].length + 1) rg1)
          (encodeCfg B r ((off + 1) + bIf.length) rg2) := by
        have hEnd : off + 4 + bMain.length = (off + 1) + bIf.length := by rw [hbIfL]; omega
        dsimp only [bMain] at hEnd
        rw [h4, ← hEnd]; exact hsE
      obtain ⟨kIf, hsIf⟩ := nlBlockSteps_ifEq_complete_neg hB0 hvr1 hA1 hEx1 (by rw [hA1reg, hZ1]; omega) hsE'
      rw [hBel1 regA hA, hBel1 regS hS, hBel1 regIdx hIdx] at hOutE
      exact ⟨kIf, rg2, hsIf, hvr2, hOutE, fun j hj hjne => (hBelE j hj hjne).trans (hBel1 j hj)⟩
  have hs1' : NLBlockSteps P r B x off (off + [NLInstr.det (.setConst base 0 1)].length) k1
      (encodeCfg B r off regs) (encodeCfg B r (off + [NLInstr.det (.setConst base 0 1)].length) rg1) := by
    rw [List.length_singleton]; exact hs1
  have hs2' : NLBlockSteps P r B x (off + [NLInstr.det (.setConst base 0 1)].length)
      (off + [NLInstr.det (.setConst base 0 1)].length + bIf.length) k2
      (encodeCfg B r (off + [NLInstr.det (.setConst base 0 1)].length) rg1)
      (encodeCfg B r (off + [NLInstr.det (.setConst base 0 1)].length + bIf.length) rg2) := by
    rw [List.length_singleton]; exact hs2
  have hsAll := nlBlockSteps_seq hs1' hs2'
  have hEqB : off + (nlSeq [.det (.setConst base 0 1)] bIf).length =
      off + (nlEvalConnBlock eOracle base regA regS regIdx outReg).length := by
    rw [nlSeq_length, List.length_singleton, hLenBlk]
  have hEndB : off + [NLInstr.det (.setConst base 0 1)].length + bIf.length =
      off + (nlEvalConnBlock eOracle base regA regS regIdx outReg).length := by
    rw [List.length_singleton, hLenBlk]; exact Nat.add_assoc _ _ _
  rw [hEqB, hEndB] at hsAll
  exact ⟨k1 + k2, rg2, hsAll, hvr2, hOut2, hBel2⟩

/-- Deterministic `O(log n)`-space natural-number oracle computing `valFn x < lsRegBound minExp x.length`
into `outReg`, preserving all registers `< base` other than `outReg`. -/
structure LSNatOracle (valFn : Word → Nat) where
  -- Scratch registers required above `base`.
  scratch : Nat
  -- Minimum polynomial space exponent bounding `valFn x`.
  minExp : Nat
  -- Strict polynomial bound `valFn x < (x.length + 2) ^ minExp`.
  bound : ∀ x : Word, valFn x < lsRegBound minExp x.length
  -- Deterministic `LSBlock` computing `valFn x` into `outReg`.
  build : (base outReg : Nat) → List LSInstr
  -- Structural validity preserving registers `< base` other than `outReg`... note: `0`-base valid.
  valid : ∀ base outReg : Nat, outReg < base → LSBlockValid (base + scratch) 0 (build base outReg)
  -- Functional specification on valid inputs.
  spec : ∀ (base outReg r B : Nat) (x : Word) (P : List LSInstr) (off : Nat) (regs : Nat → Nat),
    outReg < base → base + scratch ≤ r → lsRegBound minExp x.length ≤ B → ValidRegs B r regs →
    LSBlockAt P off (build base outReg) → off + (build base outReg).length < P.length →
    ∃ regs', LSReaches P r B x off regs (off + (build base outReg).length) regs' ∧
      ValidRegs B r regs' ∧ regs' outReg = valFn x ∧ ∀ j < base, j ≠ outReg → regs' j = regs j

/-- Self-certifying nondeterministic `O(log n)`-space `CONN` oracle `nlEvalConnOracle`: wraps
`nlEvalConnBlock` with deterministic `LSNatOracle` size/step calculators `aCalc` and `sCalc`. -/
def nlEvalConnOracle {ePred : Word → Nat → Bool}
    (eOracle : NLBitOracle (fun x _ k => ePred x k))
    {aFn sFn : Word → Nat} (aCalc : LSNatOracle aFn) (sCalc : LSNatOracle sFn) :
    NLBitOracle (fun x _ idx =>
      OracleCircuit.lookup
        (evalConn ((List.range (aFn x * aFn x)).map (ePred x)) (aFn x) (sFn x)) idx) where
  scratch := 2 + max (max aCalc.scratch sCalc.scratch) (nlEvalConnScratch eOracle)
  minExp := max (max (2 * aCalc.minExp + 1) sCalc.minExp) (max 1 eOracle.minExp)
  build := fun base idxReg outReg =>
    let rA := base; let rS := base + 1; let subBase := base + 2
    nlSeq ((lsSeq (aCalc.build subBase rA) (sCalc.build subBase rS)).map NLInstr.det)
      (nlEvalConnBlock eOracle subBase rA rS idxReg outReg)
  valid := fun base idxReg outReg hi ho => by
    let R := base + (2 + max (max aCalc.scratch sCalc.scratch) (nlEvalConnScratch eOracle))
    have hVPre : LSBlockValid R 0 (lsSeq (aCalc.build (base + 2) base) (sCalc.build (base + 2) (base + 1))) :=
      lsBlockValid_seq
        (lsBlockValid_mono (by omega) (Nat.le_refl 0) (aCalc.valid (base + 2) base (by omega)))
        (lsBlockValid_mono (by omega) (Nat.le_refl 0) (sCalc.valid (base + 2) (base + 1) (by omega)))
    exact nlBlockValid_seq (nlBlockValid_of_ls hVPre)
      (nlBlockValid_mono (by omega) (Nat.le_refl 0)
        (nlEvalConnBlock_valid eOracle (by omega) (by omega) (by omega) (by omega)))
  sound := fun b i o r B x P off k regs cOut hi ho hr hB hvr hAt hSteps hpc => by
    have hB0 : 0 < B := Nat.lt_of_lt_of_le (lsRegBound_pos _ _) hB
    have hBa : lsRegBound aCalc.minExp x.length ≤ B :=
      lsRegBound_mono (Nat.le_trans (by omega) (Nat.le_trans (le_max_left _ _) (le_max_left _ _))) x.length |>.trans hB
    have hBs : lsRegBound sCalc.minExp x.length ≤ B :=
      lsRegBound_mono (Nat.le_trans (le_max_right _ _) (le_max_left _ _)) x.length |>.trans hB
    have hBe : lsRegBound (max 1 eOracle.minExp) x.length ≤ B :=
      lsRegBound_mono (le_max_right _ _) x.length |>.trans hB
    let rA := b; let rS := b + 1; let subBase := b + 2
    let bPreLS := lsSeq (aCalc.build subBase rA) (sCalc.build subBase rS)
    let bPre := bPreLS.map NLInstr.det
    let bConn := nlEvalConnBlock eOracle subBase rA rS i o
    have hVPreLS : LSBlockValid r 0 bPreLS := lsBlockValid_seq
      (lsBlockValid_mono (by omega) (Nat.le_refl 0) (aCalc.valid subBase rA (by omega)))
      (lsBlockValid_mono (by omega) (Nat.le_refl 0) (sCalc.valid subBase rS (by omega)))
    have hVPre : NLBlockValid r 0 bPre := nlBlockValid_of_ls hVPreLS
    have hVConn : NLBlockValid r 0 bConn := nlBlockValid_mono (by omega) (Nat.le_refl 0)
      (nlEvalConnBlock_valid eOracle (by omega) (by omega) (by omega) (by omega))
    have hExit : off + (bPre.length + bConn.length) < P.length := by
      have hpcLt : pcOf B r cOut < P.length := by
        dsimp only [pcOf]; exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact nlBlockSteps_dst_lt hSteps)
      rw [← nlSeq_length]; rw [hpc] at hpcLt; exact hpcLt
    obtain ⟨_, _, c1, _, hs1, hpc1, hrest⟩ := nlBlockSteps_seq_split hB0 x hVPre hVConn hAt
      (by simpa only [nlSeq_length] using hSteps) (pcOf_encodeCfg hB0 r _ _)
      (by simpa only [nlSeq_length] using hpc)
    obtain ⟨rPre1, hsP1, hvrP1, hrP1, hBelP1⟩ := aCalc.spec subBase rA r B x (bPreLS ++ [.halt false]) 0 regs
      (by omega) (by omega) hBa hvr (lsBlockAt_seq_left (lsBlockAt_haltTail bPreLS)) (by simp [bPreLS])
    obtain ⟨rPre2, hsP2, hvrP2, hrP2, hBelP2⟩ := sCalc.spec subBase rS r B x (bPreLS ++ [.halt false])
      (aCalc.build subBase rA).length rPre1 (by omega) (by omega) hBs hvrP1
      (by simpa only [Nat.zero_add] using lsBlockAt_seq_right (lsBlockAt_haltTail bPreLS))
      (by simp [bPreLS, lsSeq_length])
    have hrg1 := nlBlockSteps_det_block_sound hB0 hvr hVPreLS (nlBlockAt_seq_left hAt)
      (by change off + bPre.length < P.length; omega) hs1 hpc1
      (lsReaches_trans hsP1 (lsReaches_congr hsP2 (by rw [Nat.zero_add]) (by rw [← lsSeq_length])))
    have hc1Eq : c1 = encodeCfg B r (off + bPre.length) rPre2 := by
      rw [← hrg1, ← hpc1]; exact (encodeCfg_decode hB0 r c1).symm
    have hA1 : NLBlockAt P (off + bPre.length) bConn := nlBlockAt_seq_right hAt
    rw [hc1Eq] at hrest
    have hAa : rPre2 rA * rPre2 rA < B := by
      rw [hBelP2 rA (by omega) (by omega), hrP1]
      have hbd := aCalc.bound x
      have hmul : aFn x * aFn x < lsRegBound (2 * aCalc.minExp + 1) x.length := by
        dsimp [lsRegBound] at hbd ⊢
        have hp : aFn x * aFn x < (x.length + 2) ^ (2 * aCalc.minExp) := by
          rw [Nat.two_mul, Nat.pow_add]; exact Nat.mul_lt_mul_of_lt_of_lt hbd hbd
        exact Nat.lt_of_lt_of_le hp (Nat.pow_le_pow_right (by omega) (by omega))
      exact Nat.lt_of_lt_of_le hmul
        (lsRegBound_mono (Nat.le_trans (le_max_left _ _) (le_max_left _ _)) x.length |>.trans hB)
    let eW : Word := (List.range (rPre2 rA * rPre2 rA)).map (ePred x)
    obtain ⟨hOutC, hBelC⟩ := nlEvalConnBlock_sound eOracle (base := subBase) (regA := rA) (regS := rS)
      (regIdx := i) (outReg := o) (e := eW)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hBe hvrP2 hAa
      (fun _ m _ hm => by
        dsimp only [OracleCircuit.lookup, eW]
        rw [List.getElem?_eq_getElem (by rw [List.length_map, List.length_range]; exact hm),
          Option.getD_some, List.getElem_map, List.getElem_range])
      hA1 hrest (by rw [hpc, nlSeq_length]; dsimp only [bPre, bPreLS, bConn, rA, rS, subBase]; omega)
    have hrA_eq : rPre2 rA = aFn x := by rw [hBelP2 rA (by omega) (by omega), hrP1]
    have hrS_eq : rPre2 rS = sFn x := hrP2
    have hri_eq : rPre2 i = regs i := (hBelP2 i (by omega) (by omega)).trans (hBelP1 i (by omega) (by omega))
    refine ⟨?_, fun j hj hjne => (hBelC j (by omega) hjne).trans
      ((hBelP2 j (by omega) (by omega)).trans (hBelP1 j (by omega) (by omega)))⟩
    have hEvalEq : evalConn eW (rPre2 rA) (rPre2 rS) =
        evalConn ((List.range (aFn x * aFn x)).map (ePred x)) (aFn x) (sFn x) := by
      dsimp only [eW]; simp only [hrA_eq, hrS_eq]
    rw [hOutC, hri_eq, hEvalEq]
  complete := fun b i o r B x P off regs hi ho hr hB hvr hAt hEx => by
    have hB0 : 0 < B := Nat.lt_of_lt_of_le (lsRegBound_pos _ _) hB
    have hBa : lsRegBound aCalc.minExp x.length ≤ B :=
      lsRegBound_mono (Nat.le_trans (by omega) (Nat.le_trans (le_max_left _ _) (le_max_left _ _))) x.length |>.trans hB
    have hBs : lsRegBound sCalc.minExp x.length ≤ B :=
      lsRegBound_mono (Nat.le_trans (le_max_right _ _) (le_max_left _ _)) x.length |>.trans hB
    have hBe : lsRegBound (max 1 eOracle.minExp) x.length ≤ B :=
      lsRegBound_mono (le_max_right _ _) x.length |>.trans hB
    let rA := b; let rS := b + 1; let subBase := b + 2
    let bPreLS := lsSeq (aCalc.build subBase rA) (sCalc.build subBase rS)
    let bPre := bPreLS.map NLInstr.det
    let bConn := nlEvalConnBlock eOracle subBase rA rS i o
    have hVPreLS : LSBlockValid r 0 bPreLS := lsBlockValid_seq
      (lsBlockValid_mono (by omega) (Nat.le_refl 0) (aCalc.valid subBase rA (by omega)))
      (lsBlockValid_mono (by omega) (Nat.le_refl 0) (sCalc.valid subBase rS (by omega)))
    have hLen : (nlSeq bPre bConn).length = bPre.length + bConn.length := nlSeq_length _ _
    rw [hLen] at hEx
    obtain ⟨rPre1, hsP1, hvrP1, hrP1, hBelP1⟩ := aCalc.spec subBase rA r B x (bPreLS ++ [.halt false]) 0 regs
      (by omega) (by omega) hBa hvr (lsBlockAt_seq_left (lsBlockAt_haltTail bPreLS)) (by simp [bPreLS])
    obtain ⟨rPre2, hsP2, hvrP2, hrP2, hBelP2⟩ := sCalc.spec subBase rS r B x (bPreLS ++ [.halt false])
      (aCalc.build subBase rA).length rPre1 (by omega) (by omega) hBs hvrP1
      (by simpa only [Nat.zero_add] using lsBlockAt_seq_right (lsBlockAt_haltTail bPreLS))
      (by simp [bPreLS, lsSeq_length])
    obtain ⟨k1, hs1⟩ := nlBlockSteps_det_block_complete hB0 hvr hVPreLS (nlBlockAt_seq_left hAt)
      (by change off + bPre.length < P.length; omega)
      (lsReaches_trans hsP1 (lsReaches_congr hsP2 (by rw [Nat.zero_add]) (by rw [← lsSeq_length])))
    have hAa : rPre2 rA * rPre2 rA < B := by
      rw [hBelP2 rA (by omega) (by omega), hrP1]
      have hbd := aCalc.bound x
      have hmul : aFn x * aFn x < lsRegBound (2 * aCalc.minExp + 1) x.length := by
        dsimp [lsRegBound] at hbd ⊢
        have hp : aFn x * aFn x < (x.length + 2) ^ (2 * aCalc.minExp) := by
          rw [Nat.two_mul, Nat.pow_add]; exact Nat.mul_lt_mul_of_lt_of_lt hbd hbd
        exact Nat.lt_of_lt_of_le hp (Nat.pow_le_pow_right (by omega) (by omega))
      exact Nat.lt_of_lt_of_le hmul
        (lsRegBound_mono (Nat.le_trans (le_max_left _ _) (le_max_left _ _)) x.length |>.trans hB)
    have hA1 : NLBlockAt P (off + bPre.length) bConn := nlBlockAt_seq_right hAt
    let eW : Word := (List.range (rPre2 rA * rPre2 rA)).map (ePred x)
    obtain ⟨k2, rg2, hs2, _, _, _⟩ := nlEvalConnBlock_complete eOracle (base := subBase) (regA := rA)
      (regS := rS) (regIdx := i) (outReg := o) (e := eW)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hBe hvrP2 hAa
      (fun _ m _ hm => by
        dsimp only [OracleCircuit.lookup, eW]
        rw [List.getElem?_eq_getElem (by rw [List.length_map, List.length_range]; exact hm),
          Option.getD_some, List.getElem_map, List.getElem_range])
      hA1 (by dsimp only [bConn] at hEx; omega)
    have hsAll := nlBlockSteps_seq (b₁ := bPre) (b₂ := bConn) hs1 hs2
    have hEnd : off + bPre.length + (nlEvalConnBlock eOracle subBase rA rS i o).length =
        off + (nlSeq bPre bConn).length := by
      rw [hLen]; dsimp only [bConn]; omega
    rw [hEnd] at hsAll
    exact ⟨k1 + k2, _, hsAll, by rw [pcOf_encodeCfg hB0]⟩

/-! ## Section 2: Uniform Fan-In-2 `NC²` Circuits & Savitch's Theorem (`NL ⊆ NC²`) -/

/-- Fan-in-2 Boolean DAG gate (`const`, input literal `input`, unary `notGate`, binary
`andGate`/`orGate` referencing earlier wire indices). -/
inductive NC2Gate : Type where
  | const (b : Bool) : NC2Gate
  | input (idx : Nat) : NC2Gate
  | notGate (src : Nat) : NC2Gate
  | andGate (lhs rhs : Nat) : NC2Gate
  | orGate (lhs rhs : Nat) : NC2Gate
  deriving DecidableEq, Repr

/-- Evaluates a single `NC2Gate` against input word `x` and prior wire values `prev`. -/
def NC2Gate.eval (x : Word) (prev : List Bool) : NC2Gate → Bool
  | .const b => b
  | .input idx => OracleCircuit.lookup x idx
  | .notGate src => !(OracleCircuit.lookup prev src)
  | .andGate lhs rhs => OracleCircuit.lookup prev lhs && OracleCircuit.lookup prev rhs
  | .orGate lhs rhs => OracleCircuit.lookup prev lhs || OracleCircuit.lookup prev rhs

/-- Evaluates a sequence of `NC2Gate`s sequentially starting from wire buffer `prev`. -/
def nc2EvalGates (x : Word) (gs : List NC2Gate) (prev : List Bool) : List Bool :=
  gs.foldl (fun acc g => acc ++ [g.eval x acc]) prev

/-- Checks wire-index validity of an `NC2Gate` relative to `vc` inputs and `prev` prior gates. -/
def NC2Gate.valid (vc prev : Nat) : NC2Gate → Bool
  | .const _ => true
  | .input idx => decide (idx < vc)
  | .notGate src => decide (src < prev)
  | .andGate lhs rhs | .orGate lhs rhs => decide (lhs < prev ∧ rhs < prev)

/-- Acyclic DAG validity of a gate list `gs` over `vc` input variables. -/
def nc2GatesValid (vc : Nat) (gs : List NC2Gate) : Prop :=
  ∀ i : Fin gs.length, (gs[i.val]).valid vc i.val = true

/-- Computes the wire depth of a single `NC2Gate` from prior wire depths `ds` (`const`/`input` = `0`,
`notGate` preserves depth, `andGate`/`orGate` add `1`). -/
def nc2GateDepth (ds : List Nat) : NC2Gate → Nat
  | .const _ | .input _ => 0
  | .notGate src => ds.getD src 0
  | .andGate lhs rhs | .orGate lhs rhs => 1 + max (ds.getD lhs 0) (ds.getD rhs 0)

/-- Accumulates per-gate depths onto prefix depth buffer `ds`. -/
def nc2DepthsAux (gs : List NC2Gate) (ds : List Nat) : List Nat :=
  gs.foldl (fun acc g => acc ++ [nc2GateDepth acc g]) ds

/-- Computes the per-wire depth table for `gs`. -/
def nc2Depths (gs : List NC2Gate) : List Nat := nc2DepthsAux gs []

/-- Maximum gate depth across a list of `NC2Gate`s. -/
def nc2MaxDepth (gs : List NC2Gate) : Nat := (nc2Depths gs).foldl max 0

/-- Bounded fan-in-2 Boolean DAG circuit with `varCount` inputs, `gates`, and `output` wire. -/
structure NC2Circuit : Type where
  -- Number of input variables.
  varCount : Nat
  -- Topologically ordered list of fan-in-2 Boolean gates.
  gates : List NC2Gate
  -- Index of the output gate wire inside `gates`.
  output : Nat
  deriving DecidableEq, Repr

/-- Evaluates an `NC2Circuit` on input word `x` by reading wire `C.output`. -/
def NC2Circuit.eval (C : NC2Circuit) (x : Word) : Bool :=
  OracleCircuit.lookup (nc2EvalGates x C.gates []) C.output

/-- Well-formedness of an `NC2Circuit`: valid `output` index and acyclic `nc2GatesValid`. -/
def NC2Circuit.WellFormed (C : NC2Circuit) : Prop :=
  C.output < C.gates.length ∧ nc2GatesValid C.varCount C.gates

/-- Maximum Boolean-gate depth of an `NC2Circuit`. -/
def NC2Circuit.depth (C : NC2Circuit) : Nat := nc2MaxDepth C.gates

/-- Language class `InNC2Circuit` (`NC²`): languages decided by `O(log² n)`-depth,
polynomial-size uniform-syntax fan-in-2 Boolean circuits. -/
def InNC2Circuit (L : Word → Bool) : Prop :=
  ∃ (c d A k : Nat) (C : Nat → NC2Circuit),
    (∀ n, (C n).WellFormed) ∧
    (∀ n, (C n).varCount = n) ∧
    (∀ n, (C n).depth ≤ c * (Nat.log2 (n + 2)) ^ 2 + d) ∧
    (∀ n, (C n).gates.length ≤ A * (n + 2) ^ k) ∧
    (∀ n, ∀ x ∈ ConstructiveKarpLipton.wordsOfLen n, (C n).eval x = L x)

/-- Multi-bit string function `G : Word → Word` of output length `lenFn |x|` whose bits are
computable by `O(log² n)`-depth, polynomial-size `NC2Circuit` families. -/
def NC2Witnessable (G : Word → Word) (lenFn : Nat → Nat) : Prop :=
  (∀ x : Word, (G x).length = lenFn x.length) ∧
  ∃ (c d A k : Nat) (C : Nat → Nat → NC2Circuit),
    ∀ (n i : Nat), i < lenFn n →
      (C n i).WellFormed ∧
      (C n i).varCount = n ∧
      (C n i).depth ≤ c * (Nat.log2 (n + 2)) ^ 2 + d ∧
      (C n i).gates.length ≤ A * (n + 2) ^ k ∧
      ∀ x : Word, x.length = n → (C n i).eval x = OracleCircuit.lookup (G x) i

/-- Reading output bit `idxFn |x|` from any `NC2Witnessable` string function yields a language
in `InNC2Circuit`. -/
theorem nc2Witnessable_lookup_inNC2Circuit {G : Word → Word} {lenFn idxFn : Nat → Nat}
    (hG : NC2Witnessable G lenFn) :
    InNC2Circuit (fun x => OracleCircuit.lookup (G x) (idxFn x.length)) := by
  obtain ⟨hlenG, c, d, A, k, C, hC⟩ := hG
  let falseCirc (n : Nat) : NC2Circuit := { varCount := n, gates := [.const false], output := 0 }
  let D (n : Nat) : NC2Circuit := if idxFn n < lenFn n then C n (idxFn n) else falseCirc n
  refine ⟨c, d, A + 1, k, D, fun n => ?_, fun n => ?_, fun n => ?_, fun n => ?_, fun n x hx => ?_⟩
  · dsimp only [D]
    split_ifs with hlt
    · exact (hC n (idxFn n) hlt).1
    · refine ⟨by simp [falseCirc], fun i => by fin_cases i; rfl⟩
  · dsimp only [D]; split_ifs with hlt; exact (hC n (idxFn n) hlt).2.1; rfl
  · dsimp only [D]
    split_ifs with hlt
    · exact (hC n (idxFn n) hlt).2.2.1
    · simp [falseCirc, NC2Circuit.depth, nc2MaxDepth, nc2Depths, nc2DepthsAux, nc2GateDepth]
  · dsimp only [D]
    have hp : 1 ≤ (n + 2) ^ k := Nat.pow_pos (by omega)
    split_ifs with hlt
    · exact Nat.le_trans (hC n (idxFn n) hlt).2.2.2.1 (by rw [Nat.add_mul, Nat.one_mul]; omega)
    · simp only [falseCirc, List.length_singleton, Nat.add_mul, Nat.one_mul]; omega
  · have hlen : x.length = n := (ConstructiveKarpLipton.mem_wordsOfLen_iff n x).mp hx
    dsimp only [D]
    split_ifs with hlt
    · rw [hlen, (hC n (idxFn n) hlt).2.2.2.2 x hlen]
    · rw [hlen]
      have hge : (G x).length ≤ idxFn n := by rw [hlenG x, hlen]; omega
      have hlk : OracleCircuit.lookup (G x) (idxFn n) = false := by
        dsimp only [OracleCircuit.lookup]
        rw [List.getElem?_eq_none hge]; rfl
      rw [hlk]; rfl

/-- Appending gate lists commutes with `nc2EvalGates`. -/
theorem nc2EvalGates_append (x : Word) (gs₁ gs₂ : List NC2Gate) (prev : List Bool) :
    nc2EvalGates x (gs₁ ++ gs₂) prev = nc2EvalGates x gs₂ (nc2EvalGates x gs₁ prev) :=
  List.foldl_append

/-- Exact length of `nc2EvalGates x gs prev`. -/
@[simp] theorem nc2EvalGates_length (x : Word) (gs : List NC2Gate) (prev : List Bool) :
    (nc2EvalGates x gs prev).length = prev.length + gs.length := by
  induction gs generalizing prev with
  | nil => simp [nc2EvalGates]
  | cons g rest ih =>
      simp only [nc2EvalGates, List.foldl_cons] at ih ⊢
      rw [ih, List.length_append, List.length_singleton, List.length_cons]; omega

/-- Appending gates only appends suffix bits to `nc2EvalGates`. -/
theorem nc2EvalGates_prefix (x : Word) (gs₁ gs₂ : List NC2Gate) (prev : List Bool) :
    ∃ sfx, nc2EvalGates x (gs₁ ++ gs₂) prev = nc2EvalGates x gs₁ prev ++ sfx := by
  rw [nc2EvalGates_append]
  generalize nc2EvalGates x gs₁ prev = p
  induction gs₂ generalizing p with
  | nil => exact ⟨[], by simp [nc2EvalGates]⟩
  | cons g rest ih =>
      obtain ⟨sfx, hsfx⟩ := ih (p ++ [g.eval x p])
      exact ⟨g.eval x p :: sfx, by
        change nc2EvalGates x rest (p ++ [g.eval x p]) = p ++ g.eval x p :: sfx
        rw [hsfx, List.append_assoc, List.singleton_append]⟩

/-- Wire lookup for `w < gs₁.length` is invariant under appending `gs₂`. -/
theorem nc2EvalGates_lookup_mono (x : Word) (gs₁ gs₂ : List NC2Gate) {w : Nat} (hw : w < gs₁.length) :
    OracleCircuit.lookup (nc2EvalGates x (gs₁ ++ gs₂) []) w =
      OracleCircuit.lookup (nc2EvalGates x gs₁ []) w := by
  obtain ⟨sfx, hsfx⟩ := nc2EvalGates_prefix x gs₁ gs₂ []
  dsimp only [OracleCircuit.lookup]
  rw [hsfx, List.getElem?_append_left (by rw [nc2EvalGates_length, List.length_nil, Nat.zero_add]; exact hw)]

/-- Evaluating a single newly pushed gate at wire index `gs.length`. -/
theorem nc2EvalGates_lookup_last (x : Word) (gs : List NC2Gate) (g : NC2Gate) :
    OracleCircuit.lookup (nc2EvalGates x (gs ++ [g]) []) gs.length =
      g.eval x (nc2EvalGates x gs []) := by
  rw [nc2EvalGates_append]
  change OracleCircuit.lookup (nc2EvalGates x gs [] ++ [g.eval x (nc2EvalGates x gs [])]) gs.length = _
  have hlen : (nc2EvalGates x gs []).length = gs.length := by rw [nc2EvalGates_length, List.length_nil, Nat.zero_add]
  dsimp only [OracleCircuit.lookup]
  rw [List.getElem?_append_right (Nat.le_of_eq hlen), hlen, Nat.sub_self]; rfl

/-- Exact length of `nc2DepthsAux gs ds`. -/
@[simp] theorem nc2DepthsAux_length (gs : List NC2Gate) (ds : List Nat) :
    (nc2DepthsAux gs ds).length = ds.length + gs.length := by
  induction gs generalizing ds with
  | nil => simp [nc2DepthsAux]
  | cons g rest ih =>
      simp only [nc2DepthsAux, List.foldl_cons] at ih ⊢
      rw [ih, List.length_append, List.length_singleton, List.length_cons]; omega

/-- Appending gates preserves `nc2DepthsAux` as a prefix. -/
theorem nc2DepthsAux_prefix (gs₁ gs₂ : List NC2Gate) (ds : List Nat) :
    ∃ sfx, nc2DepthsAux (gs₁ ++ gs₂) ds = nc2DepthsAux gs₁ ds ++ sfx := by
  simp only [nc2DepthsAux, List.foldl_append]
  generalize List.foldl (fun acc g => acc ++ [nc2GateDepth acc g]) ds gs₁ = p
  induction gs₂ generalizing p with
  | nil => exact ⟨[], by simp⟩
  | cons g rest ih =>
      obtain ⟨sfx, hsfx⟩ := ih (p ++ [nc2GateDepth p g])
      exact ⟨nc2GateDepth p g :: sfx, by rw [List.foldl_cons, hsfx, List.append_assoc, List.singleton_append]⟩

/-- Wire depth at `w < gs₁.length` is invariant under appending `gs₂`. -/
theorem nc2Depths_getD_mono (gs₁ gs₂ : List NC2Gate) {w : Nat} (hw : w < gs₁.length) :
    (nc2Depths (gs₁ ++ gs₂)).getD w 0 = (nc2Depths gs₁).getD w 0 := by
  obtain ⟨sfx, hsfx⟩ := nc2DepthsAux_prefix gs₁ gs₂ []
  have hw' : w < (nc2Depths gs₁).length := by
    dsimp only [nc2Depths]; rw [nc2DepthsAux_length, List.length_nil, Nat.zero_add]; exact hw
  dsimp only [nc2Depths] at hw' ⊢
  simp only [hsfx, List.getD_eq_getElem?_getD, List.getElem?_append_left hw']

/-- Depth of a newly pushed gate at wire index `gs.length`. -/
theorem nc2Depths_getD_last (gs : List NC2Gate) (g : NC2Gate) :
    (nc2Depths (gs ++ [g])).getD gs.length 0 = nc2GateDepth (nc2Depths gs) g := by
  dsimp only [nc2Depths, nc2DepthsAux]; rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
  have hlen : (nc2DepthsAux gs []).length = gs.length := by
    rw [nc2DepthsAux_length, List.length_nil, Nat.zero_add]
  change (nc2DepthsAux gs [] ++ [nc2GateDepth (nc2DepthsAux gs []) g]).getD gs.length 0 =
    nc2GateDepth (nc2DepthsAux gs []) g
  rw [List.getD_eq_getElem?_getD, ← hlen, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
    List.getElem?_cons_zero, Option.getD_some]

/-- All-wires depth bound predicate `nc2DepthBound D gs`. -/
def nc2DepthBound (D : Nat) (gs : List NC2Gate) : Prop :=
  ∀ w < gs.length, (nc2Depths gs).getD w 0 ≤ D

/-- Converts `nc2DepthBound D gs` into `nc2MaxDepth gs ≤ D`. -/
theorem nc2MaxDepth_le_of_bound (gs : List NC2Gate) (D : Nat) (h : nc2DepthBound D gs) :
    nc2MaxDepth gs ≤ D := by
  have haux : ∀ (l : List Nat) (acc : Nat), acc ≤ D → (∀ w < l.length, l.getD w 0 ≤ D) →
      l.foldl max acc ≤ D := fun l => by
    induction l with
    | nil => exact fun _ ha _ => ha
    | cons a rest ih =>
        intro acc ha hl
        simp only [List.foldl_cons]
        have ha' : a ≤ D := by simpa using hl 0 (Nat.zero_lt_succ _)
        exact ih (max acc a) (Nat.max_le.mpr ⟨ha, ha'⟩) fun w hw => by
          simpa using hl (w + 1) (Nat.succ_lt_succ hw)
  exact haux (nc2Depths gs) 0 (Nat.zero_le D) fun w hw =>
    h w (by dsimp only [nc2Depths] at hw; rw [nc2DepthsAux_length, List.length_nil, Nat.zero_add] at hw; exact hw)

/-- Monotonicity of `nc2DepthBound` in the depth cap `D`. -/
theorem nc2DepthBound_mono {D₁ D₂ : Nat} (hD : D₁ ≤ D₂) {gs : List NC2Gate}
    (h : nc2DepthBound D₁ gs) : nc2DepthBound D₂ gs :=
  fun w hw => Nat.le_trans (h w hw) hD

/-- Appending one locally valid gate preserves `nc2GatesValid`. -/
theorem nc2GatesValid_append_singleton {vc : Nat} {gs : List NC2Gate} {g : NC2Gate}
    (hgs : nc2GatesValid vc gs) (hg : g.valid vc gs.length = true) :
    nc2GatesValid vc (gs ++ [g]) := fun i => by
  rcases Decidable.em (i.val < gs.length) with hlt | hge
  · rw [List.getElem_append_left hlt]; exact hgs ⟨i.val, hlt⟩
  · have hi : i.val = gs.length := by have := i.isLt; simp at this; omega
    simp only [hi, List.getElem_append_right (Nat.le_refl _), Nat.sub_self, List.getElem_cons_zero]
    exact hg

/-- Appending one bounded-depth gate preserves `nc2DepthBound`. -/
theorem nc2DepthBound_append_singleton {D₁ D₂ : Nat} {gs : List NC2Gate} {g : NC2Gate}
    (hD : D₁ ≤ D₂) (hgs : nc2DepthBound D₁ gs) (hg : nc2GateDepth (nc2Depths gs) g ≤ D₂) :
    nc2DepthBound D₂ (gs ++ [g]) := fun w hw => by
  rcases Decidable.em (w < gs.length) with hlt | hge
  · rw [nc2Depths_getD_mono gs [g] hlt]; exact Nat.le_trans (hgs w hlt) hD
  · have hweq : w = gs.length := by simp at hw; omega
    subst hweq; rw [nc2Depths_getD_last]; exact hg

/-- Appends one gate `g` to `gs`, returning `(gs ++ [g], gs.length)`. -/
def nc2Push (gs : List NC2Gate) (g : NC2Gate) : List NC2Gate × Nat :=
  (gs ++ [g], gs.length)

/-- Boolean fold corresponding to `isOr`: `any id` for `OR`, `all id` for `AND`. -/
def nc2BoolFold (isOr : Bool) (xs : List Bool) : Bool :=
  if isOr then xs.any id else xs.all id

/-- `nc2BoolFold` distributes over cons of two elements combined by `isOr`. -/
theorem nc2BoolFold_cons_cons (isOr b₁ b₂ : Bool) (rest : List Bool) :
    nc2BoolFold isOr ((if isOr then b₁ || b₂ else b₁ && b₂) :: rest) =
      nc2BoolFold isOr (b₁ :: b₂ :: rest) := by
  cases isOr <;> simp [nc2BoolFold, Bool.and_assoc, Bool.or_assoc]

/-- Pairwise gate-reduction layer combining adjacent wires `(w₁, w₂)` in `ws` via `orGate`/`andGate`. -/
def nc2PairStep (isOr : Bool) (gs : List NC2Gate) : List Nat → List NC2Gate × List Nat
  | [] => (gs, [])
  | [w] => (gs, [w])
  | w₁ :: w₂ :: rest =>
      let g := if isOr then NC2Gate.orGate w₁ w₂ else NC2Gate.andGate w₁ w₂
      let p := nc2PairStep isOr (gs ++ [g]) rest
      (p.1, gs.length :: p.2)

/-- Prefix, added-gate count, and output-length bounds for `nc2PairStep`. -/
theorem nc2PairStep_shape (isOr : Bool) :
    ∀ (ws : List Nat) (gs : List NC2Gate),
      (∃ sfx, (nc2PairStep isOr gs ws).1 = gs ++ sfx ∧ sfx.length = ws.length / 2) ∧
      (nc2PairStep isOr gs ws).2.length = (ws.length + 1) / 2
  | [], gs => ⟨⟨[], by simp [nc2PairStep]⟩, by simp [nc2PairStep]⟩
  | [w], gs => ⟨⟨[], by simp [nc2PairStep]⟩, by simp [nc2PairStep]⟩
  | w₁ :: w₂ :: rest, gs => by
      let g := if isOr then NC2Gate.orGate w₁ w₂ else NC2Gate.andGate w₁ w₂
      obtain ⟨⟨sfx, hsfx, hlen⟩, hout⟩ := nc2PairStep_shape isOr rest (gs ++ [g])
      refine ⟨⟨g :: sfx, ?_, ?_⟩, ?_⟩
      · dsimp only [nc2PairStep]; rw [hsfx, List.append_assoc, List.singleton_append]
      · simp only [List.length_cons, hlen]; omega
      · dsimp only [nc2PairStep]; simp only [List.length_cons]; rw [hout]; omega

/-- Validity and depth-bound preservation for `nc2PairStep`. -/
theorem nc2PairStep_valid_depth (isOr : Bool) (vc D Dgs : Nat) (hD : D ≤ Dgs) :
    ∀ (ws : List Nat) (gs : List NC2Gate),
      nc2GatesValid vc gs → nc2DepthBound Dgs gs →
      (∀ w ∈ ws, w < gs.length ∧ (nc2Depths gs).getD w 0 ≤ D) →
      let p := nc2PairStep isOr gs ws
      nc2GatesValid vc p.1 ∧
      nc2DepthBound (max Dgs (D + 1)) p.1 ∧
      ∀ w' ∈ p.2, w' < p.1.length ∧ (nc2Depths p.1).getD w' 0 ≤ D + 1
  | [], gs, hv, hd, _ =>
      ⟨hv, nc2DepthBound_mono (Nat.le_max_left _ _) hd, fun _ h => by simp [nc2PairStep] at h⟩
  | [w], gs, hv, hd, hws =>
      ⟨hv, nc2DepthBound_mono (Nat.le_max_left _ _) hd, fun w' hw' => by
        simp only [nc2PairStep, List.mem_singleton] at hw'; subst hw'
        have hw := hws w' (List.mem_singleton.mpr rfl)
        exact ⟨hw.1, Nat.le_trans hw.2 (Nat.le_succ _)⟩⟩
  | w₁ :: w₂ :: rest, gs, hv, hd, hws => by
      let g := if isOr then NC2Gate.orGate w₁ w₂ else NC2Gate.andGate w₁ w₂
      have hw1 := hws w₁ (List.mem_cons_self)
      have hw2 := hws w₂ (List.mem_cons_of_mem _ List.mem_cons_self)
      have hgV : g.valid vc gs.length = true := by
        dsimp only [g]; cases isOr <;> simp [NC2Gate.valid, hw1.1, hw2.1]
      have hgD : nc2GateDepth (nc2Depths gs) g ≤ D + 1 := by
        dsimp only [g]
        cases isOr <;> simp only [Bool.false_eq_true, ↓reduceIte, nc2GateDepth]
        · have := Nat.max_le.mpr ⟨hw1.2, hw2.2⟩; omega
        · have := Nat.max_le.mpr ⟨hw1.2, hw2.2⟩; omega
      have hv1 : nc2GatesValid vc (gs ++ [g]) := nc2GatesValid_append_singleton hv hgV
      have hd1 : nc2DepthBound (max Dgs (D + 1)) (gs ++ [g]) :=
        nc2DepthBound_append_singleton (Nat.le_max_left _ _) hd (Nat.le_trans hgD (Nat.le_max_right _ _))
      have hrest : ∀ w ∈ rest, w < (gs ++ [g]).length ∧ (nc2Depths (gs ++ [g])).getD w 0 ≤ D := fun w hw => by
        have hmem := hws w (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw))
        refine ⟨by simp; omega, ?_⟩
        rw [nc2Depths_getD_mono gs [g] hmem.1]; exact hmem.2
      have hih := nc2PairStep_valid_depth isOr vc D (max Dgs (D + 1)) (Nat.le_trans hD (Nat.le_max_left _ _))
        rest (gs ++ [g]) hv1 hd1 hrest
      have hmaxEq : max (max Dgs (D + 1)) (D + 1) = max Dgs (D + 1) := by omega
      rw [hmaxEq] at hih
      obtain ⟨⟨sfx, hsfx, _⟩, _⟩ := nc2PairStep_shape isOr rest (gs ++ [g])
      refine ⟨hih.1, hih.2.1, fun w' hw' => ?_⟩
      dsimp only [nc2PairStep] at hw'
      rcases List.mem_cons.mp hw' with rfl | hwRest
      · have hlt1 : gs.length < (gs ++ [g]).length := by simp
        have hlt2 : gs.length < (nc2PairStep isOr (gs ++ [g]) rest).1.length := by rw [hsfx]; simp
        refine ⟨hlt2, ?_⟩
        change (nc2Depths (nc2PairStep isOr (gs ++ [g]) rest).1).getD gs.length 0 ≤ D + 1
        rw [hsfx, nc2Depths_getD_mono (gs ++ [g]) sfx hlt1, nc2Depths_getD_last]
        exact hgD
      · exact hih.2.2 w' hwRest

/-- Evaluation preservation of `nc2PairStep`. -/
theorem nc2PairStep_eval (isOr : Bool) (x : Word) :
    ∀ (ws : List Nat) (gs : List NC2Gate), (∀ w ∈ ws, w < gs.length) →
      let p := nc2PairStep isOr gs ws
      nc2BoolFold isOr (p.2.map (OracleCircuit.lookup (nc2EvalGates x p.1 []))) =
        nc2BoolFold isOr (ws.map (OracleCircuit.lookup (nc2EvalGates x gs [])))
  | [], gs, _ => rfl
  | [w], gs, _ => rfl
  | w₁ :: w₂ :: rest, gs, hws => by
      let g := if isOr then NC2Gate.orGate w₁ w₂ else NC2Gate.andGate w₁ w₂
      have hw1 := hws w₁ List.mem_cons_self
      have hw2 := hws w₂ (List.mem_cons_of_mem _ List.mem_cons_self)
      have hrest : ∀ w ∈ rest, w < (gs ++ [g]).length := fun w hw => by
        have := hws w (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw)); simp; omega
      have hih := nc2PairStep_eval isOr x rest (gs ++ [g]) hrest
      obtain ⟨⟨sfx, hsfx, _⟩, _⟩ := nc2PairStep_shape isOr rest (gs ++ [g])
      dsimp only [nc2PairStep]
      have hSplit : ∀ b bs, nc2BoolFold isOr (b :: bs) =
          if isOr then b || nc2BoolFold isOr bs else b && nc2BoolFold isOr bs := fun b bs => by
        cases isOr <;> simp [nc2BoolFold]
      have hnew : OracleCircuit.lookup (nc2EvalGates x (nc2PairStep isOr (gs ++ [g]) rest).1 []) gs.length =
          if isOr then OracleCircuit.lookup (nc2EvalGates x gs []) w₁ ||
              OracleCircuit.lookup (nc2EvalGates x gs []) w₂
          else OracleCircuit.lookup (nc2EvalGates x gs []) w₁ &&
              OracleCircuit.lookup (nc2EvalGates x gs []) w₂ := by
        rw [hsfx, nc2EvalGates_lookup_mono x (gs ++ [g]) sfx (by simp), nc2EvalGates_lookup_last]
        dsimp only [g]; cases isOr <;> simp [NC2Gate.eval]
      have hrestEq : rest.map (OracleCircuit.lookup (nc2EvalGates x (gs ++ [g]) [])) =
          rest.map (OracleCircuit.lookup (nc2EvalGates x gs [])) := by
        refine List.map_congr_left fun w hw => ?_
        exact nc2EvalGates_lookup_mono x gs [g] (hws w (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw)))
      dsimp only [g] at hih hnew hrestEq
      rw [List.map_cons, hSplit, hnew, hih, hrestEq, ← hSplit, nc2BoolFold_cons_cons,
        List.map_cons, List.map_cons]

/-- Iterates `nc2PairStep` for `fuel` rounds until at most `1` wire remains. -/
def nc2ReduceAux (isOr : Bool) (gs : List NC2Gate) (ws : List Nat) : Nat → List NC2Gate × List Nat
  | 0 => (gs, ws)
  | fuel + 1 =>
      match ws with
      | [] => (gs, [])
      | [w] => (gs, [w])
      | _ =>
          let p := nc2PairStep isOr gs ws
          nc2ReduceAux isOr p.1 p.2 fuel

/-- Multi-round invariants for `nc2ReduceAux`: termination to length `1`, prefix/gate bound,
depth bound `+ fuel`, validity, and `nc2BoolFold` correctness. -/
theorem nc2ReduceAux_spec (isOr : Bool) (vc : Nat) (x : Word) :
    ∀ (fuel D Dgs : Nat) (gs : List NC2Gate) (ws : List Nat),
      D ≤ Dgs → 1 ≤ ws.length → ws.length ≤ 2 ^ fuel →
      nc2GatesValid vc gs → nc2DepthBound Dgs gs →
      (∀ w ∈ ws, w < gs.length ∧ (nc2Depths gs).getD w 0 ≤ D) →
      let p := nc2ReduceAux isOr gs ws fuel
      ∃ sfx, p.1 = gs ++ sfx ∧ sfx.length + 1 ≤ ws.length ∧
        p.2.length = 1 ∧ nc2GatesValid vc p.1 ∧ nc2DepthBound (max Dgs (D + fuel)) p.1 ∧
        (∀ w' ∈ p.2, w' < p.1.length ∧ (nc2Depths p.1).getD w' 0 ≤ D + fuel) ∧
        OracleCircuit.lookup (nc2EvalGates x p.1 []) (p.2.getD 0 0) =
          nc2BoolFold isOr (ws.map (OracleCircuit.lookup (nc2EvalGates x gs [])))
  | 0, D, Dgs, gs, ws, _, h1, h2p, hv, hd, hws => by
      have hlen1 : ws.length = 1 := by simp at h2p; omega
      rcases ws with _ | ⟨w, _ | ⟨_, _⟩⟩ <;> simp at hlen1
      refine ⟨[], by simp [nc2ReduceAux], by omega, rfl, hv,
        nc2DepthBound_mono (Nat.le_max_left _ _) hd, fun w' hw' => ?_, ?_⟩
      · simp only [nc2ReduceAux, List.mem_singleton] at hw'; subst hw'
        exact hws w' List.mem_cons_self
      · dsimp only [nc2ReduceAux]; simp only [List.getD_cons_zero, List.map_cons, List.map_nil]
        cases isOr <;> simp [nc2BoolFold]
  | fuel + 1, D, Dgs, gs, ws, hD, h1, h2p, hv, hd, hws => by
      cases ws with
      | nil => simp at h1
      | cons w rest =>
          cases rest with
          | nil =>
              refine ⟨[], by simp [nc2ReduceAux], by omega, rfl, hv,
                nc2DepthBound_mono (Nat.le_max_left _ _) hd, fun w' hw' => ?_, ?_⟩
              · simp only [nc2ReduceAux, List.mem_singleton] at hw'; subst hw'
                have hw := hws w' List.mem_cons_self
                exact ⟨hw.1, Nat.le_trans hw.2 (by omega)⟩
              · dsimp only [nc2ReduceAux]; simp only [List.getD_cons_zero, List.map_cons, List.map_nil]
                cases isOr <;> simp [nc2BoolFold]
          | cons w₂ rest₂ =>
              let ws0 := w :: w₂ :: rest₂
              have hShape := nc2PairStep_shape isOr ws0 gs
              obtain ⟨⟨sfx1, hsfx1, hlen1⟩, hout1⟩ := hShape
              have hStep := nc2PairStep_valid_depth isOr vc D Dgs hD ws0 gs hv hd hws
              have hEv1 := nc2PairStep_eval isOr x ws0 gs (fun z hz => (hws z hz).1)
              let p1 := nc2PairStep isOr gs ws0
              have h1' : 1 ≤ p1.2.length := by dsimp only [p1]; rw [hout1]; dsimp only [ws0]; simp; omega
              have h2p' : p1.2.length ≤ 2 ^ fuel := by
                dsimp only [p1]; rw [hout1]; rw [Nat.pow_succ] at h2p; dsimp only [ws0] at h2p ⊢; omega
              obtain ⟨sfx2, hsfx2, hlen2, hout2, hv2, hd2, hws2, hev2⟩ :=
                nc2ReduceAux_spec isOr vc x fuel (D + 1) (max Dgs (D + 1)) p1.1 p1.2
                  (Nat.le_max_right _ _) h1' h2p' hStep.1 hStep.2.1 hStep.2.2
              have hmaxEq : max (max Dgs (D + 1)) (D + 1 + fuel) = max Dgs (D + (fuel + 1)) := by omega
              rw [hmaxEq] at hd2
              refine ⟨sfx1 ++ sfx2, ?_, ?_, hout2, hv2, hd2, ?_, ?_⟩
              · change (nc2ReduceAux isOr p1.1 p1.2 fuel).1 = gs ++ (sfx1 ++ sfx2)
                rw [hsfx2, hsfx1, List.append_assoc]
              · have h1m : sfx1.length = ws0.length / 2 := hlen1
                have hout1m : p1.2.length = (ws0.length + 1) / 2 := hout1
                rw [List.length_append]; dsimp only [ws0] at *; omega
              · intro w' hw'
                have hw2 := hws2 w' hw'
                exact ⟨hw2.1, Nat.le_trans hw2.2 (by omega)⟩
              · change OracleCircuit.lookup (nc2EvalGates x (nc2ReduceAux isOr p1.1 p1.2 fuel).1 [])
                    ((nc2ReduceAux isOr p1.1 p1.2 fuel).2.getD 0 0) = _
                rw [hev2, hEv1]

/-- Balanced binary reduction tree (`OR`-tree if `isOr = true`, `AND`-tree if `isOr = false`)
over wire list `ws`, adding `≤ max 1 ws.length` gates and depth `≤ Nat.log2 (max 1 ws.length) + 1`. -/
def nc2ReduceTree (isOr : Bool) (gs : List NC2Gate) (ws : List Nat) : List NC2Gate × Nat :=
  match ws with
  | [] => nc2Push gs (.const (!isOr))
  | [w] => (gs, w)
  | _ =>
      let p := nc2ReduceAux isOr gs ws (Nat.log2 ws.length + 1)
      (p.1, p.2.getD 0 0)

/-- Full specification of `nc2ReduceTree`: prefix/size `≤ max 1 ws.length`, validity, depth bound
`+ (Nat.log2 (max 1 ws.length) + 1)`, and `nc2BoolFold` evaluation. -/
theorem nc2ReduceTree_spec (isOr : Bool) (vc D Dgs : Nat) (hD : D ≤ Dgs)
    (gs : List NC2Gate) (ws : List Nat)
    (hv : nc2GatesValid vc gs) (hd : nc2DepthBound Dgs gs)
    (hws : ∀ w ∈ ws, w < gs.length ∧ (nc2Depths gs).getD w 0 ≤ D) (x : Word) :
    let res := nc2ReduceTree isOr gs ws
    ∃ sfx, res.1 = gs ++ sfx ∧ sfx.length ≤ max 1 ws.length ∧
      res.2 < res.1.length ∧
      (nc2Depths res.1).getD res.2 0 ≤ D + (Nat.log2 (max 1 ws.length) + 1) ∧
      nc2GatesValid vc res.1 ∧
      nc2DepthBound (max Dgs (D + (Nat.log2 (max 1 ws.length) + 1))) res.1 ∧
      OracleCircuit.lookup (nc2EvalGates x res.1 []) res.2 =
        nc2BoolFold isOr (ws.map (OracleCircuit.lookup (nc2EvalGates x gs []))) := by
  cases ws with
  | nil =>
      refine ⟨[NC2Gate.const (!isOr)], rfl, by simp, by simp [nc2ReduceTree, nc2Push], ?_,
        nc2GatesValid_append_singleton hv (by rfl),
        nc2DepthBound_append_singleton (Nat.le_max_left _ _) hd (Nat.zero_le _), ?_⟩
      · dsimp only [nc2ReduceTree, nc2Push]; rw [nc2Depths_getD_last]; exact Nat.zero_le _
      · dsimp only [nc2ReduceTree, nc2Push]; rw [nc2EvalGates_lookup_last]
        cases isOr <;> simp [NC2Gate.eval, nc2BoolFold]
  | cons w rest =>
      cases rest with
      | nil =>
          have hw := hws w List.mem_cons_self
          refine ⟨[], by simp [nc2ReduceTree], by simp, hw.1, Nat.le_trans hw.2 (by omega),
            hv, nc2DepthBound_mono (Nat.le_max_left _ _) hd, ?_⟩
          dsimp only [nc2ReduceTree]; simp only [List.map_cons, List.map_nil]
          cases isOr <;> simp [nc2BoolFold]
      | cons w₂ rest₂ =>
          let ws0 := w :: w₂ :: rest₂
          let k := Nat.log2 ws0.length + 1
          have hkEq : Nat.log2 (max 1 ws0.length) + 1 = k := by
            have hmax : max 1 ws0.length = ws0.length := Nat.max_eq_right (by simp [ws0])
            rw [hmax]
          obtain ⟨sfx, hsfx, hlen, hout, hv', hd', hws', hev'⟩ :=
            nc2ReduceAux_spec isOr vc x k D Dgs gs ws0 hD (by simp [ws0])
              (Nat.le_of_lt (lt_pow_succ_log2_cn ws0.length)) hv hd hws
          have hmem : (nc2ReduceAux isOr gs ws0 k).2.getD 0 0 ∈ (nc2ReduceAux isOr gs ws0 k).2 := by
            have h0 : 0 < (nc2ReduceAux isOr gs ws0 k).2.length := by omega
            have := List.getElem_mem h0
            simpa only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h0, Option.getD_some] using this
          have hwOut := hws' _ hmem
          rw [hkEq]
          refine ⟨sfx, hsfx,
            by have hmax : max 1 ws0.length = ws0.length := Nat.max_eq_right (by simp [ws0])
               dsimp only [ws0] at *; omega,
            hwOut.1, hwOut.2, hv', hd', hev'⟩

/-- Convenience wire-list invariant: all wire indices `< gs.length` with depth `≤ D`. -/
def nc2WireListInv (D : Nat) (gs : List NC2Gate) (ws : List Nat) : Prop :=
  ∀ w ∈ ws, w < gs.length ∧ (nc2Depths gs).getD w 0 ≤ D

/-- Lifting `nc2WireListInv` across an appended gate suffix. -/
theorem nc2WireListInv_append {D : Nat} {gs sfx : List NC2Gate} {ws : List Nat}
    (h : nc2WireListInv D gs ws) : nc2WireListInv D (gs ++ sfx) ws := fun w hw => by
  have hw0 := h w hw
  exact ⟨by simp; omega, by rw [nc2Depths_getD_mono gs sfx hw0.1]; exact hw0.2⟩

/-- Lifting `nc2WireListInv` depth bound monotonically. -/
theorem nc2WireListInv_mono {D₁ D₂ : Nat} (hD : D₁ ≤ D₂) {gs : List NC2Gate} {ws : List Nat}
    (h : nc2WireListInv D₁ gs ws) : nc2WireListInv D₂ gs ws := fun w hw => by
  have hw0 := h w hw; exact ⟨hw0.1, Nat.le_trans hw0.2 hD⟩

/-- Negates wire `w` onto `gs` (`1` gate, preserves depth). -/
def nc2Not (gs : List NC2Gate) (w : Nat) : List NC2Gate × Nat := nc2Push gs (.notGate w)

/-- Conjoins wires `w₁` and `w₂` onto `gs` (`1` gate, adds `1` depth). -/
def nc2And (gs : List NC2Gate) (w₁ w₂ : Nat) : List NC2Gate × Nat := nc2Push gs (.andGate w₁ w₂)

/-- Disjoins wires `w₁` and `w₂` onto `gs` (`1` gate, adds `1` depth). -/
def nc2Or (gs : List NC2Gate) (w₁ w₂ : Nat) : List NC2Gate × Nat := nc2Push gs (.orGate w₁ w₂)

/-- Boolean multiplexer `if sel then wT else wF` (`(sel ∧ wT) ∨ (¬sel ∧ wF)`, `4` gates, `+2` depth). -/
def nc2Mux (gs : List NC2Gate) (sel wT wF : Nat) : List NC2Gate × Nat :=
  let p1 := nc2Push gs (.notGate sel)
  let p2 := nc2Push p1.1 (.andGate sel wT)
  let p3 := nc2Push p2.1 (.andGate p1.2 wF)
  nc2Push p3.1 (.orGate p2.2 p3.2)

/-- Specification of `nc2Push`. -/
theorem nc2Push_spec (vc D Dgs : Nat) (gs : List NC2Gate) (g : NC2Gate)
    (hv : nc2GatesValid vc gs) (hd : nc2DepthBound Dgs gs)
    (hgV : g.valid vc gs.length = true) (hgD : nc2GateDepth (nc2Depths gs) g ≤ D) :
    let p := nc2Push gs g
    p.1 = gs ++ [g] ∧ p.2 = gs.length ∧ p.2 < p.1.length ∧
      (nc2Depths p.1).getD p.2 0 ≤ D ∧
      nc2GatesValid vc p.1 ∧ nc2DepthBound (max Dgs D) p.1 := by
  dsimp only [nc2Push]
  refine ⟨rfl, rfl, by simp, ?_, nc2GatesValid_append_singleton hv hgV,
    nc2DepthBound_append_singleton (Nat.le_max_left _ _) hd (Nat.le_trans hgD (Nat.le_max_right _ _))⟩
  rw [nc2Depths_getD_last]; exact hgD

/-- Specification of `nc2Mux`. -/
theorem nc2Mux_spec (vc D Dgs : Nat) (gs : List NC2Gate) (sel wT wF : Nat)
    (hv : nc2GatesValid vc gs) (hd : nc2DepthBound Dgs gs)
    (hsel : sel < gs.length ∧ (nc2Depths gs).getD sel 0 ≤ D)
    (hwT : wT < gs.length ∧ (nc2Depths gs).getD wT 0 ≤ D)
    (hwF : wF < gs.length ∧ (nc2Depths gs).getD wF 0 ≤ D) (x : Word) :
    let p := nc2Mux gs sel wT wF
    p.1 = gs ++ [.notGate sel, .andGate sel wT, .andGate gs.length wF,
        .orGate (gs.length + 1) (gs.length + 2)] ∧
      p.2 < p.1.length ∧ (nc2Depths p.1).getD p.2 0 ≤ D + 2 ∧
      nc2GatesValid vc p.1 ∧ nc2DepthBound (max Dgs (D + 2)) p.1 ∧
      OracleCircuit.lookup (nc2EvalGates x p.1 []) p.2 =
        if OracleCircuit.lookup (nc2EvalGates x gs []) sel
        then OracleCircuit.lookup (nc2EvalGates x gs []) wT
        else OracleCircuit.lookup (nc2EvalGates x gs []) wF := by
  dsimp only [nc2Mux, nc2Push]
  let g1 := NC2Gate.notGate sel
  let g2 := NC2Gate.andGate sel wT
  let g3 := NC2Gate.andGate gs.length wF
  let g4 := NC2Gate.orGate (gs ++ [g1]).length (gs ++ [g1] ++ [g2]).length
  have hv1 : nc2GatesValid vc (gs ++ [g1]) := nc2GatesValid_append_singleton hv (by simp [g1, NC2Gate.valid, hsel.1])
  have hv2 : nc2GatesValid vc (gs ++ [g1] ++ [g2]) :=
    nc2GatesValid_append_singleton hv1 (by simp [g2, NC2Gate.valid]; omega)
  have hv3 : nc2GatesValid vc (gs ++ [g1] ++ [g2] ++ [g3]) :=
    nc2GatesValid_append_singleton hv2 (by simp [g3, NC2Gate.valid]; omega)
  have hv4 : nc2GatesValid vc (gs ++ [g1] ++ [g2] ++ [g3] ++ [g4]) :=
    nc2GatesValid_append_singleton hv3 (by simp [g4, NC2Gate.valid])
  have hd1Val : nc2GateDepth (nc2Depths gs) g1 ≤ D := by simpa [g1, nc2GateDepth] using hsel.2
  have hd1 : nc2DepthBound (max Dgs (D + 2)) (gs ++ [g1]) :=
    nc2DepthBound_append_singleton (Nat.le_max_left _ _) hd (by have := Nat.le_max_right Dgs (D + 2); omega)
  have hsel1 : (nc2Depths (gs ++ [g1])).getD sel 0 ≤ D := by
    rw [nc2Depths_getD_mono gs [g1] hsel.1]; exact hsel.2
  have hwT1 : (nc2Depths (gs ++ [g1])).getD wT 0 ≤ D := by
    rw [nc2Depths_getD_mono gs [g1] hwT.1]; exact hwT.2
  have hg1D : (nc2Depths (gs ++ [g1])).getD gs.length 0 ≤ D := by
    rw [nc2Depths_getD_last]; exact hd1Val
  have hd2Val : nc2GateDepth (nc2Depths (gs ++ [g1])) g2 ≤ D + 1 := by
    dsimp only [g2, nc2GateDepth]; have := Nat.max_le.mpr ⟨hsel1, hwT1⟩; omega
  have hd2 : nc2DepthBound (max Dgs (D + 2)) (gs ++ [g1] ++ [g2]) :=
    nc2DepthBound_append_singleton (Nat.le_refl _) hd1 (by have := Nat.le_max_right Dgs (D + 2); omega)
  have hwF2 : (nc2Depths (gs ++ [g1] ++ [g2])).getD wF 0 ≤ D := by
    rw [nc2Depths_getD_mono (gs ++ [g1]) [g2] (by simp; omega), nc2Depths_getD_mono gs [g1] hwF.1]; exact hwF.2
  have hg1D2 : (nc2Depths (gs ++ [g1] ++ [g2])).getD gs.length 0 ≤ D := by
    rw [nc2Depths_getD_mono (gs ++ [g1]) [g2] (by simp)]; exact hg1D
  have hd3Val : nc2GateDepth (nc2Depths (gs ++ [g1] ++ [g2])) g3 ≤ D + 1 := by
    dsimp only [g3, nc2GateDepth]; have := Nat.max_le.mpr ⟨hg1D2, hwF2⟩; omega
  have hd3 : nc2DepthBound (max Dgs (D + 2)) (gs ++ [g1] ++ [g2] ++ [g3]) :=
    nc2DepthBound_append_singleton (Nat.le_refl _) hd2 (by have := Nat.le_max_right Dgs (D + 2); omega)
  have h2D3 : (nc2Depths (gs ++ [g1] ++ [g2] ++ [g3])).getD (gs ++ [g1]).length 0 ≤ D + 1 := by
    rw [nc2Depths_getD_mono (gs ++ [g1] ++ [g2]) [g3] (by simp), nc2Depths_getD_last]; exact hd2Val
  have h3D3 : (nc2Depths (gs ++ [g1] ++ [g2] ++ [g3])).getD (gs ++ [g1] ++ [g2]).length 0 ≤ D + 1 := by
    rw [nc2Depths_getD_last]; exact hd3Val
  have hd4Val : nc2GateDepth (nc2Depths (gs ++ [g1] ++ [g2] ++ [g3])) g4 ≤ D + 2 := by
    dsimp only [g4, nc2GateDepth]; have := Nat.max_le.mpr ⟨h2D3, h3D3⟩; omega
  have hd4 : nc2DepthBound (max Dgs (D + 2)) (gs ++ [g1] ++ [g2] ++ [g3] ++ [g4]) :=
    nc2DepthBound_append_singleton (Nat.le_refl _) hd3 (Nat.le_trans hd4Val (Nat.le_max_right _ _))
  have hApp : gs ++ [g1] ++ [g2] ++ [g3] ++ [g4] =
      gs ++ [.notGate sel, .andGate sel wT, .andGate gs.length wF,
        .orGate (gs.length + 1) (gs.length + 2)] := by
    simp [g1, g2, g3, g4, List.append_assoc]
  refine ⟨hApp, by simp, ?_, hv4, hd4, ?_⟩
  · rw [nc2Depths_getD_last]; exact hd4Val
  · let gs1 := gs ++ [g1]; let gs2 := gs1 ++ [g2]; let gs3 := gs2 ++ [g3]
    have e1 : OracleCircuit.lookup (nc2EvalGates x gs1 []) gs.length =
        !(OracleCircuit.lookup (nc2EvalGates x gs []) sel) := by
      dsimp only [gs1]; rw [nc2EvalGates_lookup_last]; rfl
    have e2 : OracleCircuit.lookup (nc2EvalGates x gs2 []) gs1.length =
        (OracleCircuit.lookup (nc2EvalGates x gs []) sel &&
          OracleCircuit.lookup (nc2EvalGates x gs []) wT) := by
      dsimp only [gs2]; rw [nc2EvalGates_lookup_last]
      dsimp only [g2, NC2Gate.eval, gs1]
      rw [nc2EvalGates_lookup_mono x gs [g1] hsel.1, nc2EvalGates_lookup_mono x gs [g1] hwT.1]
    have e3 : OracleCircuit.lookup (nc2EvalGates x gs3 []) gs2.length =
        (!(OracleCircuit.lookup (nc2EvalGates x gs []) sel) &&
          OracleCircuit.lookup (nc2EvalGates x gs []) wF) := by
      dsimp only [gs3]; rw [nc2EvalGates_lookup_last]
      dsimp only [g3, NC2Gate.eval]
      rw [nc2EvalGates_lookup_mono x gs1 [g2] (by simp [gs1]), e1,
        nc2EvalGates_lookup_mono x gs1 [g2] (by simp [gs1]; omega),
        nc2EvalGates_lookup_mono x gs [g1] hwF.1]
    rw [nc2EvalGates_lookup_last]
    dsimp only [g4, NC2Gate.eval]
    change (OracleCircuit.lookup (nc2EvalGates x (gs2 ++ [g3]) []) gs1.length ||
        OracleCircuit.lookup (nc2EvalGates x (gs2 ++ [g3]) []) gs2.length) = _
    rw [nc2EvalGates_lookup_mono x gs2 [g3] (by simp [gs2, gs1]), e2, e3]
    cases OracleCircuit.lookup (nc2EvalGates x gs []) sel <;> simp

/-- Sequential wire-building fold over list `l`, preserving `gs` as prefix. -/
def nc2MapAccum {α : Type} (f : α → List NC2Gate → List NC2Gate × Nat) :
    List α → List NC2Gate → List NC2Gate × List Nat
  | [], gs => (gs, [])
  | a :: rest, gs =>
      let p1 := f a gs
      let p2 := nc2MapAccum f rest p1.1
      (p2.1, p1.2 :: p2.2)

/-- Exact specification of `nc2MapAccum` under uniform per-element step invariants. -/
theorem nc2MapAccum_spec {α : Type} (vc Dgs Dnew gateStep : Nat) (x : Word)
    (f : α → List NC2Gate → List NC2Gate × Nat) (target : α → Bool) :
    ∀ (l : List α) (gs : List NC2Gate),
      nc2GatesValid vc gs → nc2DepthBound Dgs gs →
      (∀ (a : α) (gsCur : List NC2Gate) (Dcur : Nat), a ∈ l →
        Dgs ≤ Dcur → nc2GatesValid vc gsCur → nc2DepthBound Dcur gsCur →
        (∃ sfx0, gsCur = gs ++ sfx0) →
        let p := f a gsCur
        ∃ sfx, p.1 = gsCur ++ sfx ∧ sfx.length ≤ gateStep ∧
          p.2 < p.1.length ∧ (nc2Depths p.1).getD p.2 0 ≤ Dnew ∧
          nc2GatesValid vc p.1 ∧ nc2DepthBound (max Dcur Dnew) p.1 ∧
          OracleCircuit.lookup (nc2EvalGates x p.1 []) p.2 = target a) →
      let res := nc2MapAccum f l gs
      ∃ sfx, res.1 = gs ++ sfx ∧ sfx.length ≤ l.length * gateStep ∧
        nc2GatesValid vc res.1 ∧ nc2DepthBound (max Dgs Dnew) res.1 ∧
        nc2WireListInv Dnew res.1 res.2 ∧
        res.2.map (OracleCircuit.lookup (nc2EvalGates x res.1 [])) = l.map target
  | [], gs, hv, hd, _ =>
      ⟨[], by simp [nc2MapAccum], by simp, hv, nc2DepthBound_mono (Nat.le_max_left _ _) hd,
        fun _ h => by simp [nc2MapAccum] at h, by simp [nc2MapAccum]⟩
  | a :: rest, gs, hv, hd, hf => by
      obtain ⟨sfx1, hsfx1, hlen1, hw1, hd1W, hv1, hd1, hev1⟩ :=
        hf a gs Dgs List.mem_cons_self (Nat.le_refl _) hv hd ⟨[], by simp⟩
      have hRestStep : ∀ (b : α) (gsCur : List NC2Gate) (Dcur : Nat), b ∈ rest →
          max Dgs Dnew ≤ Dcur → nc2GatesValid vc gsCur → nc2DepthBound Dcur gsCur →
          (∃ sfx0, gsCur = (f a gs).1 ++ sfx0) →
          let p := f b gsCur
          ∃ sfx, p.1 = gsCur ++ sfx ∧ sfx.length ≤ gateStep ∧
            p.2 < p.1.length ∧ (nc2Depths p.1).getD p.2 0 ≤ Dnew ∧
            nc2GatesValid vc p.1 ∧ nc2DepthBound (max Dcur Dnew) p.1 ∧
            OracleCircuit.lookup (nc2EvalGates x p.1 []) p.2 = target b := by
        intro b gsCur Dcur hb hDc hvC hdC ⟨sfx0, hsfx0⟩
        exact hf b gsCur Dcur (List.mem_cons_of_mem _ hb) (Nat.le_trans (Nat.le_max_left _ _) hDc) hvC hdC
          ⟨sfx1 ++ sfx0, by rw [hsfx0, hsfx1, List.append_assoc]⟩
      obtain ⟨sfx2, hsfx2, hlen2, hv2, hd2, hws2, hev2⟩ :=
        nc2MapAccum_spec vc (max Dgs Dnew) Dnew gateStep x f target rest (f a gs).1 hv1 hd1 hRestStep
      have hmaxEq : max (max Dgs Dnew) Dnew = max Dgs Dnew := by omega
      rw [hmaxEq] at hd2
      refine ⟨sfx1 ++ sfx2, ?_, ?_, hv2, hd2, fun w hw => ?_, ?_⟩
      · dsimp only [nc2MapAccum]; rw [hsfx2, hsfx1, List.append_assoc]
      · simp only [List.length_append, List.length_cons, Nat.add_mul, Nat.one_mul]; omega
      · dsimp only [nc2MapAccum] at hw
        rcases List.mem_cons.mp hw with rfl | hwRest
        · refine ⟨by dsimp only [nc2MapAccum]; rw [hsfx2]; simp; omega, ?_⟩
          dsimp only [nc2MapAccum]; rw [hsfx2, nc2Depths_getD_mono (f a gs).1 sfx2 hw1]; exact hd1W
        · exact hws2 w hwRest
      · dsimp only [nc2MapAccum]; rw [List.map_cons, List.map_cons, hev2]
        congr 1; rw [hsfx2, nc2EvalGates_lookup_mono x (f a gs).1 sfx2 hw1, hev1]

/-- Multi-wire sequential builder fold over `l`, concatenating returned wire lists. -/
def nc2FlatMapAccum {α : Type} (f : α → List NC2Gate → List NC2Gate × List Nat) :
    List α → List NC2Gate → List NC2Gate × List Nat
  | [], gs => (gs, [])
  | a :: rest, gs =>
      let p1 := f a gs
      let p2 := nc2FlatMapAccum f rest p1.1
      (p2.1, p1.2 ++ p2.2)

/-- Exact specification of `nc2FlatMapAccum` under uniform per-element step invariants. -/
theorem nc2FlatMapAccum_spec {α : Type} (vc Dgs Dnew gateStep : Nat) (x : Word)
    (f : α → List NC2Gate → List NC2Gate × List Nat) (target : α → Word) :
    ∀ (l : List α) (gs : List NC2Gate),
      nc2GatesValid vc gs → nc2DepthBound Dgs gs →
      (∀ (a : α) (gsCur : List NC2Gate) (Dcur : Nat), a ∈ l →
        Dgs ≤ Dcur → nc2GatesValid vc gsCur → nc2DepthBound Dcur gsCur →
        (∃ sfx0, gsCur = gs ++ sfx0) →
        let p := f a gsCur
        ∃ sfx, p.1 = gsCur ++ sfx ∧ sfx.length ≤ gateStep ∧
          nc2WireListInv Dnew p.1 p.2 ∧
          nc2GatesValid vc p.1 ∧ nc2DepthBound (max Dcur Dnew) p.1 ∧
          p.2.map (OracleCircuit.lookup (nc2EvalGates x p.1 [])) = target a) →
      let res := nc2FlatMapAccum f l gs
      ∃ sfx, res.1 = gs ++ sfx ∧ sfx.length ≤ l.length * gateStep ∧
        nc2GatesValid vc res.1 ∧ nc2DepthBound (max Dgs Dnew) res.1 ∧
        nc2WireListInv Dnew res.1 res.2 ∧
        res.2.map (OracleCircuit.lookup (nc2EvalGates x res.1 [])) = (l.map target).flatten
  | [], gs, hv, hd, _ =>
      ⟨[], by simp [nc2FlatMapAccum], by simp, hv, nc2DepthBound_mono (Nat.le_max_left _ _) hd,
        fun _ h => by simp [nc2FlatMapAccum] at h, by simp [nc2FlatMapAccum]⟩
  | a :: rest, gs, hv, hd, hf => by
      obtain ⟨sfx1, hsfx1, hlen1, hws1, hv1, hd1, hev1⟩ :=
        hf a gs Dgs List.mem_cons_self (Nat.le_refl _) hv hd ⟨[], by simp⟩
      have hRestStep : ∀ (b : α) (gsCur : List NC2Gate) (Dcur : Nat), b ∈ rest →
          max Dgs Dnew ≤ Dcur → nc2GatesValid vc gsCur → nc2DepthBound Dcur gsCur →
          (∃ sfx0, gsCur = (f a gs).1 ++ sfx0) →
          let p := f b gsCur
          ∃ sfx, p.1 = gsCur ++ sfx ∧ sfx.length ≤ gateStep ∧
            nc2WireListInv Dnew p.1 p.2 ∧
            nc2GatesValid vc p.1 ∧ nc2DepthBound (max Dcur Dnew) p.1 ∧
            p.2.map (OracleCircuit.lookup (nc2EvalGates x p.1 [])) = target b := by
        intro b gsCur Dcur hb hDc hvC hdC ⟨sfx0, hsfx0⟩
        exact hf b gsCur Dcur (List.mem_cons_of_mem _ hb) (Nat.le_trans (Nat.le_max_left _ _) hDc) hvC hdC
          ⟨sfx1 ++ sfx0, by rw [hsfx0, hsfx1, List.append_assoc]⟩
      obtain ⟨sfx2, hsfx2, hlen2, hv2, hd2, hws2, hev2⟩ :=
        nc2FlatMapAccum_spec vc (max Dgs Dnew) Dnew gateStep x f target rest (f a gs).1 hv1 hd1 hRestStep
      have hmaxEq : max (max Dgs Dnew) Dnew = max Dgs Dnew := by omega
      rw [hmaxEq] at hd2
      refine ⟨sfx1 ++ sfx2, ?_, ?_, hv2, hd2, fun w hw => ?_, ?_⟩
      · dsimp only [nc2FlatMapAccum]; rw [hsfx2, hsfx1, List.append_assoc]
      · simp only [List.length_append, List.length_cons, Nat.add_mul, Nat.one_mul]; omega
      · dsimp only [nc2FlatMapAccum] at hw
        rcases List.mem_append.mp hw with hw1 | hwRest
        · have hInv1 := nc2WireListInv_append (sfx := sfx2) hws1
          rw [← hsfx2] at hInv1
          exact hInv1 w hw1
        · exact hws2 w hwRest
      · dsimp only [nc2FlatMapAccum]
        rw [List.map_append, List.map_cons, List.flatten_cons, hev2]
        congr 1
        rw [hsfx2, ← hev1]
        refine List.map_congr_left fun w hw => ?_
        exact nc2EvalGates_lookup_mono x (f a gs).1 sfx2 (hws1 w hw).1

/-- Helper extracting a bit from a wire list `ws` matching word `w` at index `idx < w.length`. -/
theorem nc2Lookup_wire_getD {x w : Word} {gs : List NC2Gate} {ws : List Nat} {idx dflt : Nat}
    (heq : ws.map (OracleCircuit.lookup (nc2EvalGates x gs [])) = w) (hi : idx < w.length) :
    OracleCircuit.lookup (nc2EvalGates x gs []) (ws.getD idx dflt) = OracleCircuit.lookup w idx := by
  have hlen : ws.length = w.length := by rw [← List.length_map (OracleCircuit.lookup (nc2EvalGates x gs [])), heq]
  have hiWs : idx < ws.length := hlen ▸ hi
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hiWs, Option.getD_some]
  have hget : GetElem?.getElem? (ws.map (OracleCircuit.lookup (nc2EvalGates x gs []))) idx =
      some (w[idx]'hi) := by rw [heq, List.getElem?_eq_getElem hi]
  rw [List.getElem?_map, List.getElem?_eq_getElem hiWs, Option.map_some, Option.some.injEq] at hget
  dsimp only [OracleCircuit.lookup] at hget ⊢
  rw [List.getElem?_eq_getElem hi, Option.getD_some, hget]

/-- Single-instruction executor parameterized by input-oracle bit `bit` and input length `n`. -/
def lsExecInstrBit (progLen r B n : Nat) (bit : Bool) (pc : Nat) (regs : Nat → Nat) :
    LSInstr → Nat × (Nat → Nat)
  | .branchInput _ n1 n0 => (let nxt := if bit then n1 else n0; if nxt < progLen then nxt else pc, regs)
  | ins => lsExecInstr progLen r B (List.replicate n false) pc regs ins

/-- Transition relation `nlStep` parameterized by input length `n` and the queried input bit `bit`. -/
def nlStepAtLen (prog : List NLInstr) (r B n : Nat) (bit : Bool) (c₁ c₂ : Nat) : Bool :=
  let V := prog.length * B ^ r
  if c₁ < V ∧ c₂ < V then
    let pc := pcOf B r c₁; let regs := decodeRegs B r c₁
    match prog[pc]? with
    | none => false
    | some (.det ins) =>
        let st' := lsExecInstrBit prog.length r B n bit pc regs ins
        decide (c₂ = encodeCfg B r st'.1 st'.2)
    | some (.nondetBranch n1 n2) =>
        let p1 := if n1 < prog.length then n1 else pc
        let p2 := if n2 < prog.length then n2 else pc
        decide (c₂ = encodeCfg B r p1 regs ∨ c₂ = encodeCfg B r p2 regs)
  else false

/-- Optional input-tape bit index read at configuration `c₁`. -/
def nlStepInputIdx (prog : List NLInstr) (r B c₁ : Nat) : Option Nat :=
  match prog[pcOf B r c₁]? with
  | some (.det (.branchInput idxReg _ _)) => some (decodeRegs B r c₁ idxReg)
  | _ => none

/-- Exact equivalence between `nlStep` and `nlStepAtLen` on any word `x` of length `n`. -/
theorem nlStep_eq_nlStepAtLen (prog : List NLInstr) (r B n : Nat) {x : Word} (hx : x.length = n)
    (c₁ c₂ : Nat) :
    nlStep prog r B x c₁ c₂ =
      nlStepAtLen prog r B n
        (match nlStepInputIdx prog r B c₁ with | some j => OracleCircuit.lookup x j | none => false)
        c₁ c₂ := by
  dsimp only [nlStep, nlStepAtLen, nlStepInputIdx]
  split_ifs with hc
  · cases h : prog[pcOf B r c₁]? with
    | none => rfl
    | some ni =>
        cases ni with
        | nondetBranch n1 n2 => rfl
        | det ins =>
            cases ins with
            | branchInput idxReg n1 n0 => rfl
            | setLen dst nxt =>
                simp only [lsExecInstrBit, lsExecInstr, hx, List.length_replicate]
            | setConst _ _ _ | copy _ _ _ | inc _ _ | dec _ _ | add _ _ _ _ | mul _ _ _ _
            | divMod _ _ _ _ _ | branchEq _ _ _ _ | branchLt _ _ _ _ | halt _ => rfl
  · rfl

/-- Builds `≤ 2` depth-`0` gates computing `nlStep prog r B · c₁ c₂` over words of length `n`. -/
def nc2NLStepEntry (prog : List NLInstr) (r B n c₁ c₂ : Nat) (gs : List NC2Gate) : List NC2Gate × Nat :=
  match nlStepInputIdx prog r B c₁ with
  | none => nc2Push gs (.const (nlStepAtLen prog r B n false c₁ c₂))
  | some j =>
      if j < n then
        let bT := nlStepAtLen prog r B n true c₁ c₂
        let bF := nlStepAtLen prog r B n false c₁ c₂
        match bT, bF with
        | true, true => nc2Push gs (.const true)
        | false, false => nc2Push gs (.const false)
        | true, false => nc2Push gs (.input j)
        | false, true =>
            let p1 := nc2Push gs (.input j)
            nc2Push p1.1 (.notGate p1.2)
      else nc2Push gs (.const (nlStepAtLen prog r B n false c₁ c₂))

/-- Correctness, validity, and zero-depth bound for `nc2NLStepEntry`. -/
theorem nc2NLStepEntry_spec (prog : List NLInstr) (r B n c₁ c₂ Dgs : Nat)
    (gs : List NC2Gate) (hv : nc2GatesValid n gs) (hd : nc2DepthBound Dgs gs)
    {x : Word} (hx : x.length = n) :
    let p := nc2NLStepEntry prog r B n c₁ c₂ gs
    ∃ sfx, p.1 = gs ++ sfx ∧ sfx.length ≤ 2 ∧
      p.2 < p.1.length ∧ (nc2Depths p.1).getD p.2 0 ≤ 0 ∧
      nc2GatesValid n p.1 ∧ nc2DepthBound (max Dgs 0) p.1 ∧
      OracleCircuit.lookup (nc2EvalGates x p.1 []) p.2 = nlStep prog r B x c₁ c₂ := by
  dsimp only [nc2NLStepEntry]
  rw [nlStep_eq_nlStepAtLen prog r B n hx c₁ c₂]
  cases hIdx : nlStepInputIdx prog r B c₁ with
  | none =>
      refine ⟨[_], rfl, by simp, by simp [nc2Push], ?_, nc2GatesValid_append_singleton hv rfl,
        nc2DepthBound_append_singleton (Nat.le_max_left _ _) hd (Nat.zero_le _), ?_⟩
      · dsimp only [nc2Push]; rw [nc2Depths_getD_last]; exact Nat.zero_le _
      · dsimp only [nc2Push]; rw [nc2EvalGates_lookup_last]; rfl
  | some j =>
      dsimp only
      rcases Decidable.em (j < n) with hj | hj
      · rw [ite_eq_left_iff.mpr (fun hn => absurd hj hn)]
        have hLookup := (OracleCircuit.lookup x j).dichotomy
        cases hbT : nlStepAtLen prog r B n true c₁ c₂ <;> cases hbF : nlStepAtLen prog r B n false c₁ c₂
        · refine ⟨[_], rfl, by simp, by simp [nc2Push], ?_, nc2GatesValid_append_singleton hv rfl,
            nc2DepthBound_append_singleton (Nat.le_max_left _ _) hd (Nat.zero_le _), ?_⟩
          · dsimp only [nc2Push]; rw [nc2Depths_getD_last]; exact Nat.zero_le _
          · dsimp only [nc2Push]; rw [nc2EvalGates_lookup_last]
            rcases hLookup with hL | hL <;> simp [NC2Gate.eval, hL, hbT, hbF]
        · refine ⟨[NC2Gate.input j, NC2Gate.notGate gs.length], ?_, by simp, ?_, ?_, ?_, ?_, ?_⟩
          · simp [nc2Push, List.append_assoc]
          · simp [nc2Push]
          · dsimp only [nc2Push]; rw [nc2Depths_getD_last]
            change (nc2Depths (gs ++ [NC2Gate.input j])).getD gs.length 0 ≤ 0
            rw [nc2Depths_getD_last]; exact Nat.zero_le _
          · have hv1 := nc2GatesValid_append_singleton (g := NC2Gate.input j) hv (by simp [NC2Gate.valid, hj])
            have hv2 := nc2GatesValid_append_singleton (g := NC2Gate.notGate gs.length) hv1 (by simp [NC2Gate.valid])
            simpa only [nc2Push, List.append_assoc, List.cons_append, List.nil_append] using hv2
          · have hd1 := nc2DepthBound_append_singleton (D₂ := max Dgs 0) (g := NC2Gate.input j)
              (Nat.le_max_left _ _) hd (Nat.zero_le _)
            have hd2 := nc2DepthBound_append_singleton (D₂ := max Dgs 0) (g := NC2Gate.notGate gs.length)
              (Nat.le_refl _) hd1 (by rw [nc2GateDepth, nc2Depths_getD_last]; exact Nat.zero_le _)
            simpa only [nc2Push, List.append_assoc, List.cons_append, List.nil_append] using hd2
          · dsimp only [nc2Push]; rw [nc2EvalGates_lookup_last]
            dsimp only [NC2Gate.eval]; rw [nc2EvalGates_lookup_last]
            rcases hLookup with hL | hL <;> simp [NC2Gate.eval, hL, hbT, hbF]
        · refine ⟨[NC2Gate.input j], rfl, by simp, by simp [nc2Push], ?_,
            nc2GatesValid_append_singleton hv (by simp [NC2Gate.valid, hj]),
            nc2DepthBound_append_singleton (Nat.le_max_left _ _) hd (Nat.zero_le _), ?_⟩
          · dsimp only [nc2Push]; rw [nc2Depths_getD_last]; exact Nat.zero_le _
          · dsimp only [nc2Push]; rw [nc2EvalGates_lookup_last]
            rcases hLookup with hL | hL <;> simp [NC2Gate.eval, hL, hbT, hbF]
        · refine ⟨[_], rfl, by simp, by simp [nc2Push], ?_, nc2GatesValid_append_singleton hv rfl,
            nc2DepthBound_append_singleton (Nat.le_max_left _ _) hd (Nat.zero_le _), ?_⟩
          · dsimp only [nc2Push]; rw [nc2Depths_getD_last]; exact Nat.zero_le _
          · dsimp only [nc2Push]; rw [nc2EvalGates_lookup_last]
            rcases hLookup with hL | hL <;> simp [NC2Gate.eval, hL, hbT, hbF]
      · rw [ite_eq_right_iff.mpr (fun h => absurd h hj)]
        have hLookupF : OracleCircuit.lookup x j = false := by
          dsimp only [OracleCircuit.lookup]; rw [List.getElem?_eq_none (by omega)]; rfl
        refine ⟨[_], rfl, by simp, by simp [nc2Push], ?_, nc2GatesValid_append_singleton hv rfl,
          nc2DepthBound_append_singleton (Nat.le_max_left _ _) hd (Nat.zero_le _), ?_⟩
        · dsimp only [nc2Push]; rw [nc2Depths_getD_last]; exact Nat.zero_le _
        · dsimp only [nc2Push]; rw [nc2EvalGates_lookup_last, hLookupF]; rfl

/-- Builds the entire `V × V` transition-matrix wire list for `nlStep prog r B ·` on input length `n`
using `≤ 2 * V * V` gates at depth `0`. -/
def nc2NLStepMatrix (prog : List NLInstr) (r B n : Nat) (gs : List NC2Gate) : List NC2Gate × List Nat :=
  let V := prog.length * B ^ r
  nc2MapAccum (fun m gsCur => nc2NLStepEntry prog r B n (m / V) (m % V) gsCur) (List.range (V * V)) gs

/-- Full specification of `nc2NLStepMatrix`. -/
theorem nc2NLStepMatrix_spec (prog : List NLInstr) (r B n Dgs : Nat) (gs : List NC2Gate)
    (hv : nc2GatesValid n gs) (hd : nc2DepthBound Dgs gs) {x : Word} (hx : x.length = n) :
    let V := prog.length * B ^ r
    let res := nc2NLStepMatrix prog r B n gs
    ∃ sfx, res.1 = gs ++ sfx ∧ sfx.length ≤ V * V * 2 ∧
      nc2GatesValid n res.1 ∧ nc2DepthBound (max Dgs 0) res.1 ∧
      nc2WireListInv 0 res.1 res.2 ∧
      res.2.map (OracleCircuit.lookup (nc2EvalGates x res.1 [])) =
        (List.range (V * V)).map (fun m => nlStep prog r B x (m / V) (m % V)) := by
  let V := prog.length * B ^ r
  have h := nc2MapAccum_spec n Dgs 0 2 x
    (fun m gsCur => nc2NLStepEntry prog r B n (m / V) (m % V) gsCur)
    (fun m => nlStep prog r B x (m / V) (m % V))
    (List.range (V * V)) gs hv hd
    (fun m gsCur Dcur _ _ hvC hdC _ => nc2NLStepEntry_spec prog r B n (m / V) (m % V) Dcur gsCur hvC hdC hx)
  simpa only [nc2NLStepMatrix, List.length_range] using h

/-- Exact reachability step count produced by `evalMatPowLayer e a q fuel p`. -/
def matPowReachBound (q : Nat) : Nat → Nat → Nat
  | 0, _ => 1
  | fuel + 1, p => if q ≤ p then 1 else 2 * matPowReachBound q fuel (2 * p)

/-- Lower bound `q ≤ p * matPowReachBound q fuel p` whenever `1 ≤ p` and `q ≤ 2 ^ s * p` (`s + 1 ≤ fuel`). -/
theorem matPowReachBound_ge (q : Nat) :
    ∀ (s fuel p : Nat), 1 ≤ p → q ≤ 2 ^ s * p → s + 1 ≤ fuel →
      q ≤ p * matPowReachBound q fuel p
  | 0, fuel + 1, p, _, hq, _ => by
      have hqp : q ≤ p := by simpa using hq
      dsimp only [matPowReachBound]; rw [ite_eq_left_iff.mpr (fun hn => absurd hqp hn), Nat.mul_one]; exact hqp
  | s + 1, fuel + 1, p, hp, hq, hfuel => by
      dsimp only [matPowReachBound]
      rcases Decidable.em (q ≤ p) with hqp | hlt
      · rw [ite_eq_left_iff.mpr (fun hn => absurd hqp hn), Nat.mul_one]; exact hqp
      · rw [ite_eq_right_iff.mpr (fun h => absurd h hlt)]
        have hq2 : q ≤ 2 ^ s * (2 * p) := by rw [← Nat.mul_assoc, ← Nat.pow_succ]; exact hq
        have hih := matPowReachBound_ge q s fuel (2 * p) (by omega) hq2 (by omega)
        calc q ≤ (2 * p) * matPowReachBound q fuel (2 * p) := hih
          _ = p * (2 * matPowReachBound q fuel (2 * p)) := by rw [Nat.mul_comm 2 p, Nat.mul_assoc]

/-- Splits a `(k₁ + k₂)`-step `GraphReachIn` path at intermediate vertex `w < V`. -/
theorem graphReachIn_split {edge : Nat → Nat → Bool} {V u : Nat} :
    ∀ (k₁ k₂ v : Nat), v < V → GraphReachIn edge V (k₁ + k₂) u v →
      ∃ w < V, GraphReachIn edge V k₁ u w ∧ GraphReachIn edge V k₂ w v
  | k₁, 0, v, hv, h => ⟨v, hv, h, hv, rfl⟩
  | k₁, k₂ + 1, v, hv, h => by
      rw [Nat.add_succ] at h
      rcases h with h1 | ⟨z, hz, h1, hedge⟩
      · obtain ⟨w, hw, hA, hB⟩ := graphReachIn_split k₁ k₂ v hv h1
        exact ⟨w, hw, hA, Or.inl hB⟩
      · obtain ⟨w, hw, hA, hB⟩ := graphReachIn_split k₁ k₂ z hz h1
        exact ⟨w, hw, hA, Or.inr ⟨z, hz, hB, hedge⟩⟩

/-- Exact characterization of `evalMatPowLayer` in terms of `GraphReachIn` at `matPowReachBound`. -/
theorem evalMatPowLayer_iff_graphReachIn (e : Word) {a q : Nat} {edge : Nat → Nat → Bool}
    (heAgree : ∀ u < a, ∀ v < a, OracleCircuit.lookup e (u * a + v) = edge u v) :
    ∀ (s fuel p u v : Nat), 1 ≤ p → q ≤ 2 ^ s * p → s + 1 ≤ fuel → u < a → v < a →
      (OracleCircuit.lookup (evalMatPowLayer e a q fuel p) (u * a + v) = true ↔
        GraphReachIn edge a (matPowReachBound q fuel p) u v)
  | 0, fuel + 1, p, u, v, _, hq, _, hu, hv => by
      have hqp : q ≤ p := by simpa using hq
      dsimp only [evalMatPowLayer, matPowReachBound]
      rw [ite_eq_left_iff.mpr (fun hn => absurd hqp hn), ite_eq_left_iff.mpr (fun hn => absurd hqp hn)]
      rw [lookup_flatten_bool_range a a _ u v hu hv, heAgree u hu v hv]
      simp only [Bool.or_eq_true, decide_eq_true_eq]
      constructor
      · rintro (rfl | hedge)
        · exact Or.inl ⟨hu, rfl⟩
        · exact Or.inr ⟨u, hu, ⟨hu, rfl⟩, hedge⟩
      · rintro (⟨_, rfl⟩ | ⟨w, _, ⟨_, rfl⟩, hedge⟩)
        · exact Or.inl rfl
        · exact Or.inr hedge
  | s + 1, fuel + 1, p, u, v, hp, hq, hfuel, hu, hv => by
      dsimp only [evalMatPowLayer, matPowReachBound]
      rcases Decidable.em (q ≤ p) with hqp | hlt
      · rw [ite_eq_left_iff.mpr (fun hn => absurd hqp hn), ite_eq_left_iff.mpr (fun hn => absurd hqp hn)]
        rw [lookup_flatten_bool_range a a _ u v hu hv, heAgree u hu v hv]
        simp only [Bool.or_eq_true, decide_eq_true_eq]
        constructor
        · rintro (rfl | hedge); exact Or.inl ⟨hu, rfl⟩; exact Or.inr ⟨u, hu, ⟨hu, rfl⟩, hedge⟩
        · rintro (⟨_, rfl⟩ | ⟨w, _, ⟨_, rfl⟩, hedge⟩); exact Or.inl rfl; exact Or.inr hedge
      · have hp0 : 0 < p := hp
        rw [ite_eq_right_iff.mpr (fun h => absurd h hlt), ite_eq_left_iff.mpr (fun hn => absurd hp0 hn)]
        rw [ite_eq_right_iff.mpr (fun h => absurd h hlt)]
        have hq2 : q ≤ 2 ^ s * (2 * p) := by rw [← Nat.mul_assoc, ← Nat.pow_succ]; exact hq
        rw [lookup_flatten_bool_range a a _ u v hu hv, List.any_eq_true]
        simp only [List.mem_range, Bool.and_eq_true]
        have hih := fun w hw =>
          evalMatPowLayer_iff_graphReachIn e heAgree s fuel (2 * p) u w (by omega) hq2 (by omega) hu hw
        have hih2 := fun w hw =>
          evalMatPowLayer_iff_graphReachIn e heAgree s fuel (2 * p) w v (by omega) hq2 (by omega) hw hv
        constructor
        · rintro ⟨w, hw, hw1, hw2⟩
          rw [Nat.two_mul]
          exact graphReachIn_trans ((hih w hw).mp hw1) ((hih2 w hw).mp hw2)
        · intro hG
          rw [Nat.two_mul] at hG
          obtain ⟨w, hw, hG1, hG2⟩ := graphReachIn_split (matPowReachBound q fuel (2 * p))
            (matPowReachBound q fuel (2 * p)) v hv hG
          exact ⟨w, hw, (hih w hw).mpr hG1, (hih2 w hw).mpr hG2⟩

/-- Number of recursive squaring rounds executed by `evalMatPowLayer` at `(q, p)`. -/
def matPowRounds (q : Nat) : Nat → Nat
  | p => if q ≤ p ∨ p = 0 then 0 else 1 + matPowRounds q (2 * p)
termination_by p => 2 * q - p
decreasing_by
  omega

/-- Bound `matPowRounds q p ≤ s` whenever `1 ≤ p` and `q ≤ 2 ^ s * p`. -/
theorem matPowRounds_le (q : Nat) :
    ∀ (s p : Nat), 1 ≤ p → q ≤ 2 ^ s * p → matPowRounds q p ≤ s
  | 0, p, _, hq => by
      have hqp : q ≤ p := by simpa using hq
      rw [matPowRounds, ite_eq_left_iff.mpr (fun hn => absurd (Or.inl hqp) hn)]
  | s + 1, p, hp, hq => by
      rw [matPowRounds]
      rcases Decidable.em (q ≤ p ∨ p = 0) with hdone | hcont
      · rw [ite_eq_left_iff.mpr (fun hn => absurd hdone hn)]; exact Nat.zero_le _
      · rw [ite_eq_right_iff.mpr (fun h => absurd h hcont)]
        have hq2 : q ≤ 2 ^ s * (2 * p) := by rw [← Nat.mul_assoc, ← Nat.pow_succ]; exact hq
        have hih := matPowRounds_le q s (2 * p) (by omega) hq2
        omega

/-- Lower bound `matPowRounds q p + 1 ≤ 2 * q - p` whenever `1 ≤ p < 2 * q`. -/
theorem matPowRounds_lt_two_q_sub (q : Nat) (p : Nat) (hp : 1 ≤ p) (hlt : p < 2 * q) :
    matPowRounds q p + 1 ≤ 2 * q - p := by
  rw [matPowRounds]
  rcases Decidable.em (q ≤ p ∨ p = 0) with hdone | hcont
  · rw [ite_eq_left_iff.mpr (fun hn => absurd hdone hn)]; omega
  · rw [ite_eq_right_iff.mpr (fun h => absurd h hcont)]
    have hih := matPowRounds_lt_two_q_sub q (2 * p) (by omega) (by omega)
    omega
termination_by 2 * q - p
decreasing_by
  omega

/-- Builds `NC2Gate`s computing `evalMatPowLayer e a q fuel p` on input wires `eWires` of length `a * a`. -/
def nc2MatPowLayer (gs : List NC2Gate) (eWires : List Nat) (a q : Nat) :
    Nat → Nat → List NC2Gate × List Nat
  | 0, _ =>
      let p0 := nc2Push gs (.const false)
      (p0.1, List.replicate (a * a) p0.2)
  | fuel + 1, p =>
      if q ≤ p then
        let pT := nc2Push gs (.const true)
        let pF := nc2Push pT.1 (.const false)
        let wires := (List.range (a * a)).map fun m =>
          if m / a = m % a then pT.2 else eWires.getD m pF.2
        (pF.1, wires)
      else if 0 < p then
        let sub := nc2MatPowLayer gs eWires a q fuel (2 * p)
        nc2MapAccum (fun m gsCur =>
          let u := m / a; let v := m % a
          let pAnd := nc2MapAccum (fun w gsA =>
            nc2Push gsA (.andGate (sub.2.getD (u * a + w) 0) (sub.2.getD (w * a + v) 0)))
            (List.range a) gsCur
          nc2ReduceTree true pAnd.1 pAnd.2)
          (List.range (a * a)) sub.1
      else
        let p0 := nc2Push gs (.const false)
        (p0.1, List.replicate (a * a) p0.2)

/-- Full specification of `nc2MatPowLayer`: prefix, polynomial size `≤ s * (a * a * (2 * a + 1)) + 2`,
`O(s * log a)` depth increase, validity, and exact agreement with `evalMatPowLayer`. -/
theorem nc2MatPowLayer_spec (vc : Nat) (e : Word) (a q : Nat) (x : Word)
    (eWires : List Nat) (heLen : eWires.length = a * a) :
    ∀ (s fuel p D₀ Dgs : Nat) (gs : List NC2Gate),
      nc2GatesValid vc gs → nc2DepthBound Dgs gs → D₀ ≤ Dgs →
      nc2WireListInv D₀ gs eWires →
      (∀ m < a * a, OracleCircuit.lookup (nc2EvalGates x gs []) (eWires.getD m 0) = OracleCircuit.lookup e m) →
      (p = 0 ∨ q ≤ 2 ^ s * p) →
      let Dnew := D₀ + s * (Nat.log2 (max 1 a) + 2)
      let res := nc2MatPowLayer gs eWires a q fuel p
      ∃ sfx, res.1 = gs ++ sfx ∧
        sfx.length ≤ s * (a * a * (2 * a + 1)) + 2 ∧
        nc2GatesValid vc res.1 ∧
        nc2DepthBound (max Dgs Dnew) res.1 ∧
        nc2WireListInv Dnew res.1 res.2 ∧
        res.2.map (OracleCircuit.lookup (nc2EvalGates x res.1 [])) = evalMatPowLayer e a q fuel p
  | s, 0, p, D₀, Dgs, gs, hv, hd, hD, _, _, _ => by
      dsimp only [nc2MatPowLayer, evalMatPowLayer]
      refine ⟨[NC2Gate.const false], rfl, by simp, nc2GatesValid_append_singleton hv rfl,
        nc2DepthBound_append_singleton (Nat.le_max_left _ _) hd (Nat.zero_le _), fun w hw => ?_, ?_⟩
      · simp only [nc2Push, List.mem_replicate] at hw
        rcases hw with ⟨_, rfl⟩
        dsimp only [nc2Push]
        exact ⟨by simp, by rw [nc2Depths_getD_last]; exact Nat.zero_le _⟩
      · dsimp only [nc2Push]; rw [List.map_replicate, nc2EvalGates_lookup_last]; rfl
  | s, fuel + 1, p, D₀, Dgs, gs, hv, hd, hD, heInv, heAgree, hsp => by
      dsimp only [nc2MatPowLayer, evalMatPowLayer]
      rcases Decidable.em (q ≤ p) with hqp | hlt
      · rw [ite_eq_left_iff.mpr (fun hn => absurd hqp hn), ite_eq_left_iff.mpr (fun hn => absurd hqp hn)]
        let pT := nc2Push gs (.const true); let pF := nc2Push pT.1 (.const false)
        have hv1 : nc2GatesValid vc pT.1 := nc2GatesValid_append_singleton hv rfl
        have hv2 : nc2GatesValid vc pF.1 := nc2GatesValid_append_singleton hv1 rfl
        have hd1 : nc2DepthBound (max Dgs (D₀ + s * (Nat.log2 (max 1 a) + 2))) pT.1 :=
          nc2DepthBound_append_singleton (Nat.le_max_left _ _) hd (Nat.zero_le _)
        have hd2 : nc2DepthBound (max Dgs (D₀ + s * (Nat.log2 (max 1 a) + 2))) pF.1 :=
          nc2DepthBound_append_singleton (Nat.le_refl _) hd1 (Nat.zero_le _)
        have hSfx : pF.1 = gs ++ [NC2Gate.const true, NC2Gate.const false] := by
          simp [pF, pT, nc2Push, List.append_assoc]
        refine ⟨[NC2Gate.const true, NC2Gate.const false], hSfx, by simp, hv2, hd2, fun w hw => ?_, ?_⟩
        · simp only [List.mem_map, List.mem_range] at hw
          rcases hw with ⟨m, hm, rfl⟩
          split_ifs with hdiag
          · refine ⟨by dsimp only [pF, pT, nc2Push]; simp, ?_⟩
            have hD1 : (nc2Depths pF.1).getD pT.2 0 ≤ 0 := by
              change (nc2Depths (pT.1 ++ [.const false])).getD pT.2 0 ≤ 0
              rw [nc2Depths_getD_mono pT.1 [.const false] (by simp [pT, nc2Push])]
              change (nc2Depths (gs ++ [.const true])).getD gs.length 0 ≤ 0
              rw [nc2Depths_getD_last]; exact Nat.zero_le _
            exact Nat.le_trans hD1 (Nat.zero_le _)
          · have hmWs : eWires.getD m pF.2 ∈ eWires := by
              have hm' : m < eWires.length := heLen ▸ hm
              simpa only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hm', Option.getD_some] using
                List.getElem_mem hm'
            have heW := nc2WireListInv_append (sfx := [.const true, .const false]) heInv (eWires.getD m pF.2) hmWs
            rw [← hSfx] at heW
            exact ⟨heW.1, Nat.le_trans heW.2 (by omega)⟩
        · have hLenEq : (List.range (a * a)).length =
              ((List.range a).map fun u => (List.range a).map fun v =>
                decide (u = v) || OracleCircuit.lookup e (u * a + v)).flatten.length := by
            rw [flatten_map_const_length _ _ a (fun _ _ => by simp), List.length_range, List.length_range]
          refine List.ext_getElem
              (by dsimp only [pF]; rw [List.length_map, List.length_map, hLenEq]) fun idx h1 h2 => ?_
          rw [List.length_map, List.length_map, List.length_range] at h1
          have haPos : 0 < a := by cases a with | zero => simp at h1 | succ _ => omega
          have hu : idx / a < a := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
          have hv' : idx % a < a := Nat.mod_lt idx haPos
          have hdiv : idx / a * a + idx % a = idx := by rw [Nat.mul_comm]; exact Nat.div_add_mod idx a
          dsimp only [pF]
          rw [List.getElem_map, List.getElem_map, List.getElem_range]
          have hRhs : ((List.range a).map fun u => (List.range a).map fun v =>
              decide (u = v) || OracleCircuit.lookup e (u * a + v)).flatten[idx]'h2 =
              (decide (idx / a = idx % a) || OracleCircuit.lookup e idx) := by
            have hGet := getElem?_flatten_map_range a a
              (fun u => (List.range a).map fun v => decide (u = v) || OracleCircuit.lookup e (u * a + v))
              (fun _ _ => by simp) (idx / a) (idx % a) hu hv'
            rw [hdiv, List.getElem?_eq_getElem h2, List.getElem?_eq_getElem (by simp [hv'])] at hGet
            simp only [Option.some.injEq, List.getElem_map, List.getElem_range, hdiv] at hGet
            exact hGet
          rw [hRhs]
          split_ifs with hdiag
          · have hD : decide (idx / a = idx % a) = true := decide_eq_true hdiag
            rw [hD, Bool.true_or]
            dsimp only [pF, pT, nc2Push]
            have hMono := nc2EvalGates_lookup_mono x (gs ++ [NC2Gate.const true])
              [NC2Gate.const false] (w := gs.length) (by simp)
            rw [hMono, nc2EvalGates_lookup_last]; rfl
          · have hD : decide (idx / a = idx % a) = false := decide_eq_false hdiag
            rw [hD, Bool.false_or]
            have hm' : idx < eWires.length := heLen ▸ h1
            have hmMem : eWires.getD idx pF.2 ∈ eWires := by
              simpa only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hm', Option.getD_some] using
                List.getElem_mem hm'
            have hGetD : eWires.getD idx pF.2 = eWires.getD idx 0 := by
              simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hm']
            rw [hSfx, nc2EvalGates_lookup_mono x gs _ (heInv _ hmMem).1, hGetD, heAgree idx h1]
      · rw [ite_eq_right_iff.mpr (fun h => absurd h hlt), ite_eq_right_iff.mpr (fun h => absurd h hlt)]
        rcases Nat.eq_zero_or_pos p with rfl | hpPos
        · simp only [Nat.lt_irrefl, ↓reduceIte]
          refine ⟨[NC2Gate.const false], rfl, by simp, nc2GatesValid_append_singleton hv rfl,
            nc2DepthBound_append_singleton (Nat.le_max_left _ _) hd (Nat.zero_le _), fun w hw => ?_, ?_⟩
          · simp only [nc2Push, List.mem_replicate] at hw
            rcases hw with ⟨_, rfl⟩
            dsimp only [nc2Push]
            exact ⟨by simp, by rw [nc2Depths_getD_last]; exact Nat.zero_le _⟩
          · dsimp only [nc2Push]; rw [List.map_replicate, nc2EvalGates_lookup_last]; rfl
        · rw [ite_eq_left_iff.mpr (fun hn => absurd hpPos hn),
            ite_eq_left_iff.mpr (fun hn => absurd hpPos hn)]
          have hsp' : s ≠ 0 := by
            intro hs0; subst hs0; simp at hsp; cases hsp with
            | inl hp0 => omega
            | inr hle => exact hlt hle
          obtain ⟨s', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hsp'
          have hq2 : 2 * p = 0 ∨ q ≤ 2 ^ s' * (2 * p) := by
            rcases hsp with hp0 | hq'
            · omega
            · right; rw [← Nat.mul_assoc, ← Nat.pow_succ]; exact hq'
          let Dsub := D₀ + s' * (Nat.log2 (max 1 a) + 2)
          obtain ⟨sfxSub, hsfxSub, hlenSub, hvSub, hdSub, hInvSub, hEvSub⟩ :=
            nc2MatPowLayer_spec vc e a q x eWires heLen s' fuel (2 * p) D₀ Dgs gs
              hv hd hD heInv heAgree hq2
          let sub := nc2MatPowLayer gs eWires a q fuel (2 * p)
          have hInvSub' : nc2WireListInv Dsub sub.1 sub.2 := hInvSub
          let Dnew := D₀ + (s' + 1) * (Nat.log2 (max 1 a) + 2)
          have hSubLen : sub.2.length = a * a := by
            rw [← List.length_map (OracleCircuit.lookup (nc2EvalGates x sub.1 [])), hEvSub,
              evalMatPowLayer_length]
          have hStep : ∀ (m : Nat) (gsCur : List NC2Gate) (Dcur : Nat),
              m ∈ List.range (a * a) → max Dgs Dsub ≤ Dcur →
              nc2GatesValid vc gsCur → nc2DepthBound Dcur gsCur →
              (∃ sfx0, gsCur = sub.1 ++ sfx0) →
              let r :=
                let u := m / a; let v := m % a
                let pAnd := nc2MapAccum (fun w gsA =>
                  nc2Push gsA (.andGate (sub.2.getD (u * a + w) 0) (sub.2.getD (w * a + v) 0)))
                  (List.range a) gsCur
                nc2ReduceTree true pAnd.1 pAnd.2
              ∃ sfx, r.1 = gsCur ++ sfx ∧ sfx.length ≤ 2 * a + 1 ∧
                r.2 < r.1.length ∧ (nc2Depths r.1).getD r.2 0 ≤ Dnew ∧
                nc2GatesValid vc r.1 ∧ nc2DepthBound (max Dcur Dnew) r.1 ∧
                OracleCircuit.lookup (nc2EvalGates x r.1 []) r.2 =
                  ((List.range a).any fun w =>
                    OracleCircuit.lookup (evalMatPowLayer e a q fuel (2 * p)) ((m / a) * a + w) &&
                      OracleCircuit.lookup (evalMatPowLayer e a q fuel (2 * p)) (w * a + (m % a))) := by
            intro m gsCur Dcur hm hDc hvC hdC ⟨sfx0, hsfx0⟩
            rw [List.mem_range] at hm
            have haPos : 0 < a := by cases a with | zero => simp at hm | succ _ => omega
            have hu : m / a < a := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
            have hv' : m % a < a := Nat.mod_lt m haPos
            have hAndStep : ∀ (w : Nat) (gsA : List NC2Gate) (DA : Nat), w ∈ List.range a →
                Dcur ≤ DA → nc2GatesValid vc gsA → nc2DepthBound DA gsA →
                (∃ sfxA, gsA = gsCur ++ sfxA) →
                let pa := nc2Push gsA (.andGate (sub.2.getD ((m / a) * a + w) 0) (sub.2.getD (w * a + (m % a)) 0))
                ∃ sfx, pa.1 = gsA ++ sfx ∧ sfx.length ≤ 1 ∧
                  pa.2 < pa.1.length ∧ (nc2Depths pa.1).getD pa.2 0 ≤ Dsub + 1 ∧
                  nc2GatesValid vc pa.1 ∧ nc2DepthBound (max DA (Dsub + 1)) pa.1 ∧
                  OracleCircuit.lookup (nc2EvalGates x pa.1 []) pa.2 =
                    (OracleCircuit.lookup (evalMatPowLayer e a q fuel (2 * p)) ((m / a) * a + w) &&
                      OracleCircuit.lookup (evalMatPowLayer e a q fuel (2 * p)) (w * a + (m % a))) := by
              intro w gsA DA hw hDA hvA hdA ⟨sfxA, hsfxA⟩
              rw [List.mem_range] at hw
              have idx1 : (m / a) * a + w < a * a := by
                have h1 : (m / a + 1) * a ≤ a * a := Nat.mul_le_mul_right a hu
                rw [Nat.add_mul, Nat.one_mul] at h1; omega
              have idx2 : w * a + (m % a) < a * a := by
                have h1 : (w + 1) * a ≤ a * a := Nat.mul_le_mul_right a hw
                rw [Nat.add_mul, Nat.one_mul] at h1; omega
              have mem1 : sub.2.getD ((m / a) * a + w) 0 ∈ sub.2 := by
                have hi1 : (m / a) * a + w < sub.2.length := hSubLen ▸ idx1
                simpa only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi1, Option.getD_some] using
                  List.getElem_mem hi1
              have mem2 : sub.2.getD (w * a + (m % a)) 0 ∈ sub.2 := by
                have hi2 : w * a + (m % a) < sub.2.length := hSubLen ▸ idx2
                simpa only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi2, Option.getD_some] using
                  List.getElem_mem hi2
              have inv1 := hInvSub' _ mem1
              have inv2 := hInvSub' _ mem2
              have hExt : gsA = sub.1 ++ (sfx0 ++ sfxA) := by rw [hsfxA, hsfx0, List.append_assoc]
              have inv1A : sub.2.getD ((m / a) * a + w) 0 < gsA.length ∧
                  (nc2Depths gsA).getD (sub.2.getD ((m / a) * a + w) 0) 0 ≤ Dsub := by
                rw [hExt]; exact ⟨by rw [List.length_append]; omega,
                  by rw [nc2Depths_getD_mono sub.1 _ inv1.1]; exact inv1.2⟩
              have inv2A : sub.2.getD (w * a + (m % a)) 0 < gsA.length ∧
                  (nc2Depths gsA).getD (sub.2.getD (w * a + (m % a)) 0) 0 ≤ Dsub := by
                rw [hExt]; exact ⟨by rw [List.length_append]; omega,
                  by rw [nc2Depths_getD_mono sub.1 _ inv2.1]; exact inv2.2⟩
              have hgV : (NC2Gate.andGate (sub.2.getD ((m / a) * a + w) 0)
                  (sub.2.getD (w * a + (m % a)) 0)).valid vc gsA.length = true := by
                dsimp only [NC2Gate.valid]; simp only [decide_eq_true_eq]
                exact ⟨inv1A.1, inv2A.1⟩
              have hgD : nc2GateDepth (nc2Depths gsA) (NC2Gate.andGate (sub.2.getD ((m / a) * a + w) 0)
                  (sub.2.getD (w * a + (m % a)) 0)) ≤ Dsub + 1 := by
                dsimp only [nc2GateDepth]; have := Nat.max_le.mpr ⟨inv1A.2, inv2A.2⟩; omega
              have hP := nc2Push_spec vc (Dsub + 1) DA gsA _ hvA hdA hgV hgD
              refine ⟨[_], hP.1, by simp, hP.2.2.1, hP.2.2.2.1, hP.2.2.2.2.1, hP.2.2.2.2.2, ?_⟩
              dsimp only [nc2Push]; rw [nc2EvalGates_lookup_last]
              dsimp only [NC2Gate.eval]
              have ev1 : OracleCircuit.lookup (nc2EvalGates x gsA []) (sub.2.getD ((m / a) * a + w) 0) =
                  OracleCircuit.lookup (evalMatPowLayer e a q fuel (2 * p)) ((m / a) * a + w) := by
                rw [hExt, nc2EvalGates_lookup_mono x sub.1 _ inv1.1]
                exact nc2Lookup_wire_getD (dflt := 0) hEvSub (by rw [evalMatPowLayer_length]; exact idx1)
              have ev2 : OracleCircuit.lookup (nc2EvalGates x gsA []) (sub.2.getD (w * a + (m % a)) 0) =
                  OracleCircuit.lookup (evalMatPowLayer e a q fuel (2 * p)) (w * a + (m % a)) := by
                rw [hExt, nc2EvalGates_lookup_mono x sub.1 _ inv2.1]
                exact nc2Lookup_wire_getD (dflt := 0) hEvSub (by rw [evalMatPowLayer_length]; exact idx2)
              rw [ev1, ev2]
            obtain ⟨sfxAnd, hsfxAnd, hlenAnd, hvAnd, hdAnd, hInvAnd, hEvAnd⟩ :=
              nc2MapAccum_spec vc Dcur (Dsub + 1) 1 x
                (fun w gsA => nc2Push gsA (.andGate (sub.2.getD ((m / a) * a + w) 0) (sub.2.getD (w * a + (m % a)) 0)))
                (fun w => OracleCircuit.lookup (evalMatPowLayer e a q fuel (2 * p)) ((m / a) * a + w) &&
                  OracleCircuit.lookup (evalMatPowLayer e a q fuel (2 * p)) (w * a + (m % a)))
                (List.range a) gsCur hvC hdC hAndStep
            let pAnd := nc2MapAccum
              (fun w gsA => nc2Push gsA (.andGate (sub.2.getD ((m / a) * a + w) 0) (sub.2.getD (w * a + (m % a)) 0)))
              (List.range a) gsCur
            have hDAnd : Dsub + 1 ≤ max Dcur (Dsub + 1) := Nat.le_max_right _ _
            obtain ⟨sfxRed, hsfxRed, hlenRed, houtRed, hdOutRed, hvRed, hdRed, hEvRed⟩ :=
              nc2ReduceTree_spec true vc (Dsub + 1) (max Dcur (Dsub + 1)) hDAnd pAnd.1 pAnd.2 hvAnd hdAnd hInvAnd x
            have hLenAndW : pAnd.2.length ≤ a := by
              dsimp only [pAnd]; rw [← List.length_map (OracleCircuit.lookup (nc2EvalGates x pAnd.1 [])), hEvAnd,
                List.length_map, List.length_range]
            have hLogMono : Nat.log2 (max 1 pAnd.2.length) ≤ Nat.log2 (max 1 a) :=
              log2_mono_cn (by omega)
            have hDnewEq : Dsub + 1 + (Nat.log2 (max 1 a) + 1) = Dnew := by
              dsimp only [Dnew, Dsub]; rw [Nat.add_mul, Nat.one_mul]; omega
            have hDoutLe : (nc2Depths (nc2ReduceTree true pAnd.1 pAnd.2).1).getD
                (nc2ReduceTree true pAnd.1 pAnd.2).2 0 ≤ Dnew := by
              exact Nat.le_trans hdOutRed (by omega)
            have hdRed' : nc2DepthBound (max Dcur Dnew) (nc2ReduceTree true pAnd.1 pAnd.2).1 := by
              refine nc2DepthBound_mono ?_ hdRed
              have hle1 : max Dcur (Dsub + 1) ≤ max Dcur Dnew := by
                refine Nat.max_le.mpr ⟨Nat.le_max_left _ _, ?_⟩
                exact Nat.le_trans (by dsimp [Dnew, Dsub]; rw [Nat.add_mul, Nat.one_mul]; omega)
                  (Nat.le_max_right _ _)
              have hle2 : Dsub + 1 + (Nat.log2 (max 1 pAnd.2.length) + 1) ≤ Dnew := by omega
              exact Nat.max_le.mpr ⟨hle1, Nat.le_trans hle2 (Nat.le_max_right _ _)⟩
            refine ⟨sfxAnd ++ sfxRed, ?_, ?_, houtRed, hDoutLe, hvRed, hdRed', ?_⟩
            · rw [hsfxRed, hsfxAnd, List.append_assoc]
            · rw [List.length_append]; rw [List.length_range] at hlenAnd; omega
            · rw [hEvRed, hEvAnd]; dsimp only [nc2BoolFold]
              rw [ite_eq_left_iff.mpr (fun hn => absurd rfl hn),
                Bool.eq_iff_iff, List.any_eq_true, List.any_eq_true]
              simp only [List.mem_map, List.mem_range, id_eq]
              constructor
              · rintro ⟨_, ⟨w, hw, rfl⟩, htrue⟩; exact ⟨w, hw, htrue⟩
              · rintro ⟨w, hw, htrue⟩; exact ⟨_, ⟨w, hw, rfl⟩, htrue⟩
          obtain ⟨sfxMap, hsfxMap, hlenMap, hvMap, hdMap, hInvMap, hEvMap⟩ :=
            nc2MapAccum_spec vc (max Dgs Dsub) Dnew (2 * a + 1) x
              (fun m gsCur =>
                let u := m / a; let v := m % a
                let pAnd := nc2MapAccum (fun w gsA =>
                  nc2Push gsA (.andGate (sub.2.getD (u * a + w) 0) (sub.2.getD (w * a + v) 0)))
                  (List.range a) gsCur
                nc2ReduceTree true pAnd.1 pAnd.2)
              (fun m => (List.range a).any fun w =>
                OracleCircuit.lookup (evalMatPowLayer e a q fuel (2 * p)) ((m / a) * a + w) &&
                  OracleCircuit.lookup (evalMatPowLayer e a q fuel (2 * p)) (w * a + (m % a)))
              (List.range (a * a)) sub.1 hvSub hdSub hStep
          have hDnewLe : Dsub ≤ Dnew := by dsimp [Dnew, Dsub]; rw [Nat.add_mul, Nat.one_mul]; omega
          have hdMap' : nc2DepthBound (max Dgs Dnew) (nc2MapAccum _ (List.range (a * a)) sub.1).1 :=
            nc2DepthBound_mono (by omega) hdMap
          refine ⟨sfxSub ++ sfxMap, ?_, ?_, hvMap, hdMap', hInvMap, ?_⟩
          · rw [hsfxMap, hsfxSub, List.append_assoc]
          · rw [List.length_append]; rw [List.length_range] at hlenMap
            change sfxSub.length + sfxMap.length ≤ (s' + 1) * (a * a * (2 * a + 1)) + 2
            rw [Nat.add_mul, Nat.one_mul]; omega
          · rw [hEvMap]
            have hLenEq : (List.range (a * a)).length =
                ((List.range a).map fun u => (List.range a).map fun v =>
                  (List.range a).any fun w =>
                    OracleCircuit.lookup (evalMatPowLayer e a q fuel (2 * p)) (u * a + w) &&
                      OracleCircuit.lookup (evalMatPowLayer e a q fuel (2 * p)) (w * a + v)).flatten.length := by
              rw [flatten_map_const_length _ _ a (fun _ _ => by simp), List.length_range, List.length_range]
            refine List.ext_getElem (by rw [List.length_map, hLenEq]) fun idx h1 h2 => ?_
            rw [List.length_map, List.length_range] at h1
            have haPos : 0 < a := by cases a with | zero => simp at h1 | succ _ => omega
            have hu : idx / a < a := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
            have hv' : idx % a < a := Nat.mod_lt idx haPos
            have hdiv : idx / a * a + idx % a = idx := by rw [Nat.mul_comm]; exact Nat.div_add_mod idx a
            rw [List.getElem_map, List.getElem_range]
            have hGet := getElem?_flatten_map_range a a
              (fun u => (List.range a).map fun v =>
                (List.range a).any fun w =>
                  OracleCircuit.lookup (evalMatPowLayer e a q fuel (2 * p)) (u * a + w) &&
                    OracleCircuit.lookup (evalMatPowLayer e a q fuel (2 * p)) (w * a + v))
              (fun _ _ => by simp) (idx / a) (idx % a) hu hv'
            rw [hdiv, List.getElem?_eq_getElem h2, List.getElem?_eq_getElem (by simp [hv'])] at hGet
            simp only [Option.some.injEq, List.getElem_map, List.getElem_range] at hGet
            exact hGet.symm

/-- Builds the full `MATPOW(e, a, q)` wire table of `(2 * q) * a * a` outputs matching `evalMatPow`. -/
def nc2MatPowTable (gs : List NC2Gate) (eWires : List Nat) (a q : Nat) : List NC2Gate × List Nat :=
  nc2FlatMapAccum (fun p gsCur => nc2MatPowLayer gsCur eWires a q (2 * q - p) p) (List.range (2 * q)) gs

/-- Full specification of `nc2MatPowTable` over all layers `p < 2 * q`. -/
theorem nc2MatPowTable_spec (vc : Nat) (e : Word) (a q D₀ Dgs : Nat) (x : Word)
    (gs : List NC2Gate) (eWires : List Nat) (heLen : eWires.length = a * a)
    (hv : nc2GatesValid vc gs) (hd : nc2DepthBound Dgs gs) (hD : D₀ ≤ Dgs)
    (heInv : nc2WireListInv D₀ gs eWires)
    (heAgree : ∀ m < a * a, OracleCircuit.lookup (nc2EvalGates x gs []) (eWires.getD m 0) = OracleCircuit.lookup e m) :
    let Dnew := D₀ + (Nat.log2 q + 1) * (Nat.log2 (max 1 a) + 2)
    let res := nc2MatPowTable gs eWires a q
    ∃ sfx, res.1 = gs ++ sfx ∧
      sfx.length ≤ 2 * q * ((Nat.log2 q + 1) * (a * a * (2 * a + 1)) + 2) ∧
      nc2GatesValid vc res.1 ∧
      nc2DepthBound (max Dgs Dnew) res.1 ∧
      nc2WireListInv Dnew res.1 res.2 ∧
      res.2.map (OracleCircuit.lookup (nc2EvalGates x res.1 [])) = evalMatPow e a q := by
  let s := Nat.log2 q + 1
  have hStep : ∀ (p : Nat) (gsCur : List NC2Gate) (Dcur : Nat),
      p ∈ List.range (2 * q) → Dgs ≤ Dcur →
      nc2GatesValid vc gsCur → nc2DepthBound Dcur gsCur →
      (∃ sfx0, gsCur = gs ++ sfx0) →
      let r := nc2MatPowLayer gsCur eWires a q (2 * q - p) p
      ∃ sfx, r.1 = gsCur ++ sfx ∧ sfx.length ≤ s * (a * a * (2 * a + 1)) + 2 ∧
        nc2WireListInv (D₀ + s * (Nat.log2 (max 1 a) + 2)) r.1 r.2 ∧
        nc2GatesValid vc r.1 ∧
        nc2DepthBound (max Dcur (D₀ + s * (Nat.log2 (max 1 a) + 2))) r.1 ∧
        r.2.map (OracleCircuit.lookup (nc2EvalGates x r.1 [])) = evalMatPowLayer e a q (2 * q - p) p := by
    intro p gsCur Dcur hp hDc hvC hdC ⟨sfx0, hsfx0⟩
    rw [List.mem_range] at hp
    have heInvC := nc2WireListInv_append (sfx := sfx0) heInv
    rw [← hsfx0] at heInvC
    have heAgreeC : ∀ m < a * a,
        OracleCircuit.lookup (nc2EvalGates x gsCur []) (eWires.getD m 0) = OracleCircuit.lookup e m := by
      intro m hm
      have hm' : m < eWires.length := heLen ▸ hm
      have hmem : eWires.getD m 0 ∈ eWires := by
        simpa only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hm', Option.getD_some] using
          List.getElem_mem hm'
      rw [hsfx0, nc2EvalGates_lookup_mono x gs sfx0 (heInv _ hmem).1]; exact heAgree m hm
    have hsp : p = 0 ∨ q ≤ 2 ^ s * p := by
      rcases Nat.eq_zero_or_pos p with rfl | hpPos
      · exact Or.inl rfl
      · right; have hq : q < 2 ^ s := lt_pow_succ_log2_cn q
        exact Nat.le_trans (Nat.le_of_lt hq) (Nat.le_mul_of_pos_right _ hpPos)
    obtain ⟨sfx, hsfx, hlen, hv', hd', hInv', hev'⟩ :=
      nc2MatPowLayer_spec vc e a q x eWires heLen s (2 * q - p) p D₀ Dcur gsCur
        hvC hdC (by omega) heInvC heAgreeC hsp
    exact ⟨sfx, hsfx, hlen, hInv', hv', hd', hev'⟩
  have hFlat := nc2FlatMapAccum_spec vc Dgs (D₀ + s * (Nat.log2 (max 1 a) + 2))
    (s * (a * a * (2 * a + 1)) + 2) x
    (fun p gsCur => nc2MatPowLayer gsCur eWires a q (2 * q - p) p)
    (fun p => evalMatPowLayer e a q (2 * q - p) p)
    (List.range (2 * q)) gs hv hd hStep
  simpa only [nc2MatPowTable, evalMatPow, List.length_range] using hFlat

/-- Upper bound `Nat.log2 a ≤ a` for all `a : Nat`. -/
theorem log2_le_self_cn : ∀ a : Nat, Nat.log2 a ≤ a := by
  intro a
  induction a using Nat.strong_induction_on with
  | h a ih =>
      rcases Decidable.em (a < 2) with h2 | h2
      · cases a with
        | zero => exact Nat.zero_le _
        | succ a' =>
            have ha0 : a' = 0 := by omega
            subst ha0; decide
      · rw [Nat.log2_def]; simp only [show 2 ≤ a by omega, ↓reduceIte]
        have := ih (a / 2) (by omega); omega

/-- Strict upper bound `Nat.log2 a + 1 ≤ a` whenever `1 ≤ a`. -/
theorem log2_succ_le_self_cn : ∀ a : Nat, 1 ≤ a → Nat.log2 a + 1 ≤ a := by
  intro a
  induction a using Nat.strong_induction_on with
  | h a ih =>
      intro ha
      rcases Decidable.em (a < 2) with h2 | h2
      · have : a = 1 := by omega
        subst this; decide
      · rw [Nat.log2_def]; simp only [show 2 ≤ a by omega, ↓reduceIte]
        have := ih (a / 2) (by omega) (by omega); omega

/-- Lower bound `1 ≤ Nat.log2 (n + 2)` for all `n : Nat`. -/
theorem one_le_log2_add_two (n : Nat) : 1 ≤ Nat.log2 (n + 2) := by
  have : Nat.log2 2 ≤ Nat.log2 (n + 2) := log2_mono_cn (by omega)
  simpa using this

/-- **Savitch's Theorem (`NL ⊆ NC²`)**: every language decidable by a well-formed `O(log n)`-space
nondeterministic machine is decidable by an `O(log² n)`-depth, polynomial-size fan-in-2 Boolean
circuit family (`InNC2Circuit`). -/
theorem inNL_subset_inNC2Circuit (L : Word → Bool) (hL : InNL L) : InNC2Circuit L := by
  obtain ⟨M, hM, hAcc⟩ := hL
  let K := M.spaceExp * M.numRegs
  let P₀ := M.prog.length
  let c₁ := Nat.log2 P₀ + 3 * K + 6
  let c := c₁ * c₁ + c₁
  let A := 5 * (P₀ + 1) ^ 4 + 1
  let k := 4 * K
  let C : Nat → NC2Circuit := fun n =>
    let V := M.configCount n
    let B := lsRegBound M.spaceExp n
    if V = 0 then
      { varCount := n, gates := [.const false], output := 0 }
    else
      let (gsStep, stepWires) := nc2NLStepMatrix M.prog M.numRegs B n []
      let (gsMat, matWires) := nc2MatPowLayer gsStep stepWires V V (2 * V) 1
      let accWires := ((List.range V).filter (M.isAcceptCfg n)).map (fun c => matWires.getD c 0)
      let (gsOut, outWire) := nc2ReduceTree true gsMat accWires
      { varCount := n, gates := gsOut, output := outWire }
  refine ⟨c, 0, A, k, C, fun n => ?_, fun n => ?_, fun n => ?_, fun n => ?_, fun n x hx => ?_⟩
  · dsimp only [C]
    split_ifs with hV0
    · refine ⟨by simp, fun i => by fin_cases i; rfl⟩
    · let V := M.configCount n; let B := lsRegBound M.spaceExp n
      let x0 : Word := List.replicate n false
      have hx0 : x0.length = n := List.length_replicate
      obtain ⟨sfxS, hsfxS, _, hvS, hdS, hInvS, hEvS⟩ :=
        nc2NLStepMatrix_spec M.prog M.numRegs B n 0 [] (fun i => Fin.elim0 i)
          (fun _ hw => by simp at hw) hx0
      have hEvS' : (nc2NLStepMatrix M.prog M.numRegs B n []).2.map
          (OracleCircuit.lookup (nc2EvalGates x0 (nc2NLStepMatrix M.prog M.numRegs B n []).1 [])) =
          (List.range (V * V)).map (fun m => nlStep M.prog M.numRegs B x0 (m / V) (m % V)) := hEvS
      have hStepLen : (nc2NLStepMatrix M.prog M.numRegs B n []).2.length = V * V := by
        rw [← List.length_map (OracleCircuit.lookup (nc2EvalGates x0 (nc2NLStepMatrix M.prog M.numRegs B n []).1 [])),
          hEvS', List.length_map, List.length_range]
      let e0 : Word := (List.range (V * V)).map (fun m => nlStep M.prog M.numRegs B x0 (m / V) (m % V))
      have he0 : ∀ m < V * V,
          OracleCircuit.lookup (nc2EvalGates x0 (nc2NLStepMatrix M.prog M.numRegs B n []).1 [])
            ((nc2NLStepMatrix M.prog M.numRegs B n []).2.getD m 0) = OracleCircuit.lookup e0 m := by
        intro m hm
        have hm' : m < e0.length := by simp [e0, hm]
        simpa only [e0, OracleCircuit.lookup, List.getElem?_eq_getElem hm', Option.getD_some,
          List.getElem_map, List.getElem_range] using
          nc2Lookup_wire_getD (dflt := 0) hEvS' hm'
      have hs0 : 1 = 0 ∨ V ≤ 2 ^ (Nat.log2 V + 1) * 1 := by
        right; rw [Nat.mul_one]; exact Nat.le_of_lt (lt_pow_succ_log2_cn V)
      obtain ⟨sfxM, _, _, hvM, hdM, hInvM, hEvM⟩ :=
        nc2MatPowLayer_spec n e0 V V x0 _ hStepLen (Nat.log2 V + 1) (2 * V) 1 0 0 _
          hvS hdS (Nat.le_refl 0) hInvS he0 hs0
      let subM := nc2MatPowLayer (nc2NLStepMatrix M.prog M.numRegs B n []).1
        (nc2NLStepMatrix M.prog M.numRegs B n []).2 V V (2 * V) 1
      have hMatLen : subM.2.length = V * V := by
        rw [← List.length_map (OracleCircuit.lookup (nc2EvalGates x0 subM.1 [])), hEvM, evalMatPowLayer_length]
      have hVpos : 0 < V := Nat.pos_of_ne_zero hV0
      have hInvAcc : ∀ w ∈ ((List.range V).filter (M.isAcceptCfg n)).map (fun c => subM.2.getD c 0),
          w < subM.1.length ∧ (nc2Depths subM.1).getD w 0 ≤ 0 + (Nat.log2 V + 1) * (Nat.log2 (max 1 V) + 2) := by
        intro w hw; simp only [List.mem_map, List.mem_filter, List.mem_range] at hw
        rcases hw with ⟨acc, ⟨hacc, _⟩, rfl⟩
        have haccVV : acc < subM.2.length := by
          rw [hMatLen]; exact Nat.lt_of_lt_of_le hacc (Nat.le_mul_of_pos_right _ hVpos)
        have hmem : subM.2.getD acc 0 ∈ subM.2 := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem haccVV, Option.getD_some]
          exact List.getElem_mem haccVV
        exact hInvM _ hmem
      obtain ⟨_, _, _, houtLt, _, hvOut, _, _⟩ :=
        nc2ReduceTree_spec true n (0 + (Nat.log2 V + 1) * (Nat.log2 (max 1 V) + 2))
          (max 0 (0 + (Nat.log2 V + 1) * (Nat.log2 (max 1 V) + 2)))
          (Nat.le_max_right _ _) subM.1 _ hvM hdM hInvAcc x0
      exact ⟨houtLt, hvOut⟩
  · dsimp only [C]; split_ifs <;> rfl
  · dsimp only [C]
    split_ifs with hV0
    · simp [NC2Circuit.depth, nc2MaxDepth, nc2Depths, nc2DepthsAux, nc2GateDepth]
    · let V := M.configCount n; let B := lsRegBound M.spaceExp n
      let x0 : Word := List.replicate n false
      have hx0 : x0.length = n := List.length_replicate
      obtain ⟨_, _, _, hvS, hdS, hInvS, hEvS⟩ :=
        nc2NLStepMatrix_spec M.prog M.numRegs B n 0 [] (fun i => Fin.elim0 i)
          (fun _ hw => by simp at hw) hx0
      have hEvS' : (nc2NLStepMatrix M.prog M.numRegs B n []).2.map
          (OracleCircuit.lookup (nc2EvalGates x0 (nc2NLStepMatrix M.prog M.numRegs B n []).1 [])) =
          (List.range (V * V)).map (fun m => nlStep M.prog M.numRegs B x0 (m / V) (m % V)) := hEvS
      have hStepLen : (nc2NLStepMatrix M.prog M.numRegs B n []).2.length = V * V := by
        rw [← List.length_map (OracleCircuit.lookup (nc2EvalGates x0 (nc2NLStepMatrix M.prog M.numRegs B n []).1 [])),
          hEvS', List.length_map, List.length_range]
      let e0 : Word := (List.range (V * V)).map (fun m => nlStep M.prog M.numRegs B x0 (m / V) (m % V))
      have he0 : ∀ m < V * V,
          OracleCircuit.lookup (nc2EvalGates x0 (nc2NLStepMatrix M.prog M.numRegs B n []).1 [])
            ((nc2NLStepMatrix M.prog M.numRegs B n []).2.getD m 0) = OracleCircuit.lookup e0 m := by
        intro m hm; have hm' : m < e0.length := by simp [e0, hm]
        simpa only [e0, OracleCircuit.lookup, List.getElem?_eq_getElem hm', Option.getD_some,
          List.getElem_map, List.getElem_range] using nc2Lookup_wire_getD (dflt := 0) hEvS' hm'
      have hs0 : 1 = 0 ∨ V ≤ 2 ^ (Nat.log2 V + 1) * 1 := by
        right; rw [Nat.mul_one]; exact Nat.le_of_lt (lt_pow_succ_log2_cn V)
      obtain ⟨_, _, _, hvM, hdM, hInvM, hEvM⟩ :=
        nc2MatPowLayer_spec n e0 V V x0 _ hStepLen (Nat.log2 V + 1) (2 * V) 1 0 0 _
          hvS hdS (Nat.le_refl 0) hInvS he0 hs0
      let subM := nc2MatPowLayer (nc2NLStepMatrix M.prog M.numRegs B n []).1
        (nc2NLStepMatrix M.prog M.numRegs B n []).2 V V (2 * V) 1
      have hMatLen : subM.2.length = V * V := by
        rw [← List.length_map (OracleCircuit.lookup (nc2EvalGates x0 subM.1 [])), hEvM, evalMatPowLayer_length]
      have hVpos : 0 < V := Nat.pos_of_ne_zero hV0
      let accW := ((List.range V).filter (M.isAcceptCfg n)).map (fun c => subM.2.getD c 0)
      have hInvAcc : ∀ w ∈ accW,
          w < subM.1.length ∧ (nc2Depths subM.1).getD w 0 ≤ 0 + (Nat.log2 V + 1) * (Nat.log2 (max 1 V) + 2) := by
        intro w hw; simp only [accW, List.mem_map, List.mem_filter, List.mem_range] at hw
        rcases hw with ⟨acc, ⟨hacc, _⟩, rfl⟩
        have haccVV : acc < subM.2.length := by
          rw [hMatLen]; exact Nat.lt_of_lt_of_le hacc (Nat.le_mul_of_pos_right _ hVpos)
        have hmem : subM.2.getD acc 0 ∈ subM.2 := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem haccVV, Option.getD_some]
          exact List.getElem_mem haccVV
        exact hInvM _ hmem
      obtain ⟨_, _, _, _, _, _, hdOut, _⟩ :=
        nc2ReduceTree_spec true n (0 + (Nat.log2 V + 1) * (Nat.log2 (max 1 V) + 2))
          (max 0 (0 + (Nat.log2 V + 1) * (Nat.log2 (max 1 V) + 2)))
          (Nat.le_max_right _ _) subM.1 accW hvM hdM hInvAcc x0
      have hAccLen : accW.length ≤ V := by
        dsimp only [accW]; rw [List.length_map]
        exact Nat.le_trans (List.length_filter_le _ _) (by rw [List.length_range])
      have hmaxV : max 1 V = V := Nat.max_eq_right hVpos
      have hL1 : 1 ≤ Nat.log2 (n + 2) := one_le_log2_add_two n
      have hLogV : Nat.log2 V ≤ Nat.log2 P₀ + K * (Nat.log2 (n + 2) + 2) + 2 := by
        have hVdef : V = P₀ * (n + 2) ^ K := by
          dsimp only [V, B, NLMachine.configCount, lsConfigCount, lsRegBound, P₀, K]
          rw [← Nat.pow_mul]
        rw [hVdef]
        exact Nat.le_trans (log2_mul_le_cn P₀ ((n + 2) ^ K))
          (by have := log2_pow_le_cn (n + 2) K; omega)
      have hLogBound : Nat.log2 V + 2 ≤ c₁ * Nat.log2 (n + 2) := by
        have hP0L : Nat.log2 P₀ ≤ Nat.log2 P₀ * Nat.log2 (n + 2) := Nat.le_mul_of_pos_right _ hL1
        have h4L : 4 ≤ 4 * Nat.log2 (n + 2) := by omega
        have h2L : 2 ≤ 2 * Nat.log2 (n + 2) := by omega
        have hKL : K * (Nat.log2 (n + 2) + 2) ≤ 3 * K * Nat.log2 (n + 2) := by
          calc K * (Nat.log2 (n + 2) + 2) ≤ K * (Nat.log2 (n + 2) + 2 * Nat.log2 (n + 2)) :=
                Nat.mul_le_mul_left K (by omega)
            _ = 3 * K * Nat.log2 (n + 2) := by ring_nf
        dsimp only [c₁]
        rw [Nat.add_mul, Nat.add_mul]
        omega
      have hLogAcc : Nat.log2 (max 1 accW.length) + 1 ≤ c₁ * Nat.log2 (n + 2) := by
        have h1 : max 1 accW.length ≤ V := Nat.max_le.mpr ⟨hVpos, hAccLen⟩
        have h2 := log2_mono_cn h1
        omega
      have hProd : (Nat.log2 V + 1) * (Nat.log2 (max 1 V) + 2) ≤ (c₁ * c₁) * (Nat.log2 (n + 2)) ^ 2 := by
        rw [hmaxV]
        calc (Nat.log2 V + 1) * (Nat.log2 V + 2) ≤ (c₁ * Nat.log2 (n + 2)) * (c₁ * Nat.log2 (n + 2)) :=
              Nat.mul_le_mul (by omega) hLogBound
          _ = (c₁ * c₁) * (Nat.log2 (n + 2)) ^ 2 := by
              rw [Nat.pow_two]; ring_nf
      have hLin : c₁ * Nat.log2 (n + 2) ≤ c₁ * (Nat.log2 (n + 2)) ^ 2 := by
        rw [Nat.pow_two]; exact Nat.mul_le_mul_left c₁ (Nat.le_mul_of_pos_right _ hL1)
      have hMaxDepth := nc2MaxDepth_le_of_bound _ _ hdOut
      dsimp only [NC2Circuit.depth]
      refine Nat.le_trans hMaxDepth ?_
      have hRhs : max (max 0 (0 + (Nat.log2 V + 1) * (Nat.log2 (max 1 V) + 2)))
          (0 + (Nat.log2 V + 1) * (Nat.log2 (max 1 V) + 2) + (Nat.log2 (max 1 accW.length) + 1)) =
          (Nat.log2 V + 1) * (Nat.log2 (max 1 V) + 2) + (Nat.log2 (max 1 accW.length) + 1) := by omega
      rw [hRhs]
      rw [hmaxV] at hProd ⊢
      calc (Nat.log2 V + 1) * (Nat.log2 V + 2) + (Nat.log2 (max 1 accW.length) + 1)
            ≤ (c₁ * c₁) * (Nat.log2 (n + 2)) ^ 2 + c₁ * Nat.log2 (n + 2) := Nat.add_le_add hProd hLogAcc
        _ ≤ (c₁ * c₁) * (Nat.log2 (n + 2)) ^ 2 + c₁ * (Nat.log2 (n + 2)) ^ 2 := Nat.add_le_add_left hLin _
        _ = c * (Nat.log2 (n + 2)) ^ 2 + 0 := by dsimp only [c]; ring
  · dsimp only [C]
    split_ifs with hV0
    · have hp : 1 ≤ (n + 2) ^ k := Nat.pow_pos (by omega)
      simp only [List.length_singleton, A]; rw [Nat.add_mul, Nat.one_mul]; omega
    · let V := M.configCount n; let B := lsRegBound M.spaceExp n
      let x0 : Word := List.replicate n false
      have hx0 : x0.length = n := List.length_replicate
      obtain ⟨sfxS, hsfxS, hlenS, hvS, hdS, hInvS, hEvS⟩ :=
        nc2NLStepMatrix_spec M.prog M.numRegs B n 0 [] (fun i => Fin.elim0 i)
          (fun _ hw => by simp at hw) hx0
      have hEvS' : (nc2NLStepMatrix M.prog M.numRegs B n []).2.map
          (OracleCircuit.lookup (nc2EvalGates x0 (nc2NLStepMatrix M.prog M.numRegs B n []).1 [])) =
          (List.range (V * V)).map (fun m => nlStep M.prog M.numRegs B x0 (m / V) (m % V)) := hEvS
      have hStepLen : (nc2NLStepMatrix M.prog M.numRegs B n []).2.length = V * V := by
        rw [← List.length_map (OracleCircuit.lookup (nc2EvalGates x0 (nc2NLStepMatrix M.prog M.numRegs B n []).1 [])),
          hEvS', List.length_map, List.length_range]
      let e0 : Word := (List.range (V * V)).map (fun m => nlStep M.prog M.numRegs B x0 (m / V) (m % V))
      have he0 : ∀ m < V * V,
          OracleCircuit.lookup (nc2EvalGates x0 (nc2NLStepMatrix M.prog M.numRegs B n []).1 [])
            ((nc2NLStepMatrix M.prog M.numRegs B n []).2.getD m 0) = OracleCircuit.lookup e0 m := by
        intro m hm; have hm' : m < e0.length := by simp [e0, hm]
        simpa only [e0, OracleCircuit.lookup, List.getElem?_eq_getElem hm', Option.getD_some,
          List.getElem_map, List.getElem_range] using nc2Lookup_wire_getD (dflt := 0) hEvS' hm'
      have hs0 : 1 = 0 ∨ V ≤ 2 ^ (Nat.log2 V + 1) * 1 := by
        right; rw [Nat.mul_one]; exact Nat.le_of_lt (lt_pow_succ_log2_cn V)
      obtain ⟨sfxM, hsfxM, hlenM, hvM, hdM, hInvM, hEvM⟩ :=
        nc2MatPowLayer_spec n e0 V V x0 _ hStepLen (Nat.log2 V + 1) (2 * V) 1 0 0 _
          hvS hdS (Nat.le_refl 0) hInvS he0 hs0
      let subM := nc2MatPowLayer (nc2NLStepMatrix M.prog M.numRegs B n []).1
        (nc2NLStepMatrix M.prog M.numRegs B n []).2 V V (2 * V) 1
      have hMatLen : subM.2.length = V * V := by
        rw [← List.length_map (OracleCircuit.lookup (nc2EvalGates x0 subM.1 [])), hEvM, evalMatPowLayer_length]
      have hVpos : 0 < V := Nat.pos_of_ne_zero hV0
      let accW := ((List.range V).filter (M.isAcceptCfg n)).map (fun c => subM.2.getD c 0)
      have hInvAcc : ∀ w ∈ accW,
          w < subM.1.length ∧ (nc2Depths subM.1).getD w 0 ≤ 0 + (Nat.log2 V + 1) * (Nat.log2 (max 1 V) + 2) := by
        intro w hw; simp only [accW, List.mem_map, List.mem_filter, List.mem_range] at hw
        rcases hw with ⟨acc, ⟨hacc, _⟩, rfl⟩
        have haccVV : acc < subM.2.length := by
          rw [hMatLen]; exact Nat.lt_of_lt_of_le hacc (Nat.le_mul_of_pos_right _ hVpos)
        have hmem : subM.2.getD acc 0 ∈ subM.2 := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem haccVV, Option.getD_some]
          exact List.getElem_mem haccVV
        exact hInvM _ hmem
      obtain ⟨sfxO, hsfxO, hlenO, _, _, _, _, _⟩ :=
        nc2ReduceTree_spec true n (0 + (Nat.log2 V + 1) * (Nat.log2 (max 1 V) + 2))
          (max 0 (0 + (Nat.log2 V + 1) * (Nat.log2 (max 1 V) + 2)))
          (Nat.le_max_right _ _) subM.1 accW hvM hdM hInvAcc x0
      have hAccLen : accW.length ≤ V := by
        dsimp only [accW]; rw [List.length_map]
        exact Nat.le_trans (List.length_filter_le _ _) (by rw [List.length_range])
      have hGatesPoly : (nc2ReduceTree true subM.1 accW).1.length ≤ 5 * (V + 1) ^ 4 := by
        have h1 : (nc2ReduceTree true subM.1 accW).1.length = sfxS.length + sfxM.length + sfxO.length := by
          rw [hsfxO, hsfxM, hsfxS, List.nil_append, List.length_append, List.length_append]
        have hS_V : sfxS.length ≤ V * V * 2 := hlenS
        have hM_V : sfxM.length ≤ (Nat.log2 V + 1) * (V * V * (2 * V + 1)) + 2 := hlenM
        have hLogLe : Nat.log2 V + 1 ≤ V + 1 := Nat.add_le_add_right (log2_le_self_cn V) 1
        have hO : sfxO.length ≤ V + 1 := Nat.le_trans hlenO (Nat.max_le.mpr ⟨by omega, by omega⟩)
        have hS1 : V * V * 2 ≤ 2 * (V + 1) ^ 4 := by nlinarith
        have hM1 : (Nat.log2 V + 1) * (V * V * (2 * V + 1)) + 2 ≤ 2 * (V + 1) ^ 4 + 2 := by
          have hP : (Nat.log2 V + 1) * (V * V * (2 * V + 1)) ≤ (V + 1) * ((V + 1) * (V + 1) * (2 * (V + 1))) :=
            Nat.mul_le_mul hLogLe (Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega))
          have hP' : (V + 1) * ((V + 1) * (V + 1) * (2 * (V + 1))) = 2 * (V + 1) ^ 4 := by ring_nf
          omega
        have h2Vp : V + 3 ≤ (V + 1) ^ 4 := by
          have hge2 : 2 ≤ V + 1 := by omega
          nlinarith [Nat.pow_le_pow_left hge2 4]
        omega
      have hVle : V + 1 ≤ (P₀ + 1) * (n + 2) ^ K := by
        have hVdef : V = P₀ * (n + 2) ^ K := by
          dsimp only [V, B, NLMachine.configCount, lsConfigCount, lsRegBound, P₀, K]
          rw [← Nat.pow_mul]
        have hPow : 1 ≤ (n + 2) ^ K := Nat.pow_pos (by omega)
        rw [hVdef, Nat.add_mul, Nat.one_mul]; omega
      have hPow4 : (V + 1) ^ 4 ≤ (P₀ + 1) ^ 4 * (n + 2) ^ k := by
        calc (V + 1) ^ 4 ≤ ((P₀ + 1) * (n + 2) ^ K) ^ 4 := Nat.pow_le_pow_left hVle 4
          _ = (P₀ + 1) ^ 4 * ((n + 2) ^ K) ^ 4 := Nat.mul_pow _ _ 4
          _ = (P₀ + 1) ^ 4 * (n + 2) ^ k := by rw [← Nat.pow_mul, Nat.mul_comm K 4]
      refine Nat.le_trans hGatesPoly (Nat.le_trans (Nat.mul_le_mul_left 5 hPow4) ?_)
      dsimp only [A]; rw [Nat.add_mul, Nat.one_mul, ← Nat.mul_assoc]; exact Nat.le_add_right _ _
  · have hxlen : x.length = n := (ConstructiveKarpLipton.mem_wordsOfLen_iff n x).mp hx
    rw [Bool.eq_iff_iff, hAcc x]
    dsimp only [C, NC2Circuit.eval]
    split_ifs with hV0
    · constructor
      · intro hF; cases hF
      · rintro ⟨cAcc, hcAcc, _⟩
        rw [← hxlen] at hV0; rw [hV0] at hcAcc; omega
    · let V := M.configCount n; let B := lsRegBound M.spaceExp n
      obtain ⟨sfxS, hsfxS, _, hvS, hdS, hInvS, hEvS⟩ :=
        nc2NLStepMatrix_spec M.prog M.numRegs B n 0 [] (fun i => Fin.elim0 i)
          (fun _ hw => by simp at hw) hxlen
      have hEvS' : (nc2NLStepMatrix M.prog M.numRegs B n []).2.map
          (OracleCircuit.lookup (nc2EvalGates x (nc2NLStepMatrix M.prog M.numRegs B n []).1 [])) =
          (List.range (V * V)).map (fun m => nlStep M.prog M.numRegs B x (m / V) (m % V)) := hEvS
      have hStepLen : (nc2NLStepMatrix M.prog M.numRegs B n []).2.length = V * V := by
        rw [← List.length_map (OracleCircuit.lookup (nc2EvalGates x (nc2NLStepMatrix M.prog M.numRegs B n []).1 [])),
          hEvS', List.length_map, List.length_range]
      let eX : Word := (List.range (V * V)).map (fun m => nlStep M.prog M.numRegs B x (m / V) (m % V))
      have heX : ∀ m < V * V,
          OracleCircuit.lookup (nc2EvalGates x (nc2NLStepMatrix M.prog M.numRegs B n []).1 [])
            ((nc2NLStepMatrix M.prog M.numRegs B n []).2.getD m 0) = OracleCircuit.lookup eX m := by
        intro m hm; have hm' : m < eX.length := by simp [eX, hm]
        simpa only [eX, OracleCircuit.lookup, List.getElem?_eq_getElem hm', Option.getD_some,
          List.getElem_map, List.getElem_range] using nc2Lookup_wire_getD (dflt := 0) hEvS' hm'
      have hs0 : 1 = 0 ∨ V ≤ 2 ^ (Nat.log2 V + 1) * 1 := by
        right; rw [Nat.mul_one]; exact Nat.le_of_lt (lt_pow_succ_log2_cn V)
      obtain ⟨_, _, _, hvM, hdM, hInvM, hEvM⟩ :=
        nc2MatPowLayer_spec n eX V V x _ hStepLen (Nat.log2 V + 1) (2 * V) 1 0 0 _
          hvS hdS (Nat.le_refl 0) hInvS heX hs0
      let subM := nc2MatPowLayer (nc2NLStepMatrix M.prog M.numRegs B n []).1
        (nc2NLStepMatrix M.prog M.numRegs B n []).2 V V (2 * V) 1
      have hMatLen : subM.2.length = V * V := by
        rw [← List.length_map (OracleCircuit.lookup (nc2EvalGates x subM.1 [])), hEvM, evalMatPowLayer_length]
      have hVpos : 0 < V := Nat.pos_of_ne_zero hV0
      let accW := ((List.range V).filter (M.isAcceptCfg n)).map (fun c => subM.2.getD c 0)
      have hInvAcc : ∀ w ∈ accW,
          w < subM.1.length ∧ (nc2Depths subM.1).getD w 0 ≤ 0 + (Nat.log2 V + 1) * (Nat.log2 (max 1 V) + 2) := by
        intro w hw; simp only [accW, List.mem_map, List.mem_filter, List.mem_range] at hw
        rcases hw with ⟨acc, ⟨hacc, _⟩, rfl⟩
        have haccVV : acc < subM.2.length := by
          rw [hMatLen]; exact Nat.lt_of_lt_of_le hacc (Nat.le_mul_of_pos_right _ hVpos)
        have hmem : subM.2.getD acc 0 ∈ subM.2 := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem haccVV, Option.getD_some]
          exact List.getElem_mem haccVV
        exact hInvM _ hmem
      obtain ⟨_, _, _, _, _, _, _, hEvOut⟩ :=
        nc2ReduceTree_spec true n (0 + (Nat.log2 V + 1) * (Nat.log2 (max 1 V) + 2))
          (max 0 (0 + (Nat.log2 V + 1) * (Nat.log2 (max 1 V) + 2)))
          (Nat.le_max_right _ _) subM.1 accW hvM hdM hInvAcc x
      rw [hEvOut]
      dsimp only [nc2BoolFold]; simp only [ite_true, List.any_map, List.any_eq_true, Function.comp_apply, id_eq]
      have hStepAgree : ∀ u < V, ∀ v < V,
          OracleCircuit.lookup eX (u * V + v) = nlStep M.prog M.numRegs B x u v := by
        intro u hu v hv
        have huv : u * V + v < V * V := by
          have h1 : (u + 1) * V ≤ V * V := Nat.mul_le_mul_right V hu
          rw [Nat.add_mul, Nat.one_mul] at h1; omega
        dsimp only [eX, OracleCircuit.lookup]
        rw [List.getElem?_eq_getElem (by simp; exact huv), Option.getD_some,
          List.getElem_map, List.getElem_range]
        have hq : (u * V + v) / V = u := by
          rw [Nat.mul_comm u V, Nat.mul_add_div hVpos, Nat.div_eq_of_lt hv, Nat.add_zero]
        have hr : (u * V + v) % V = v := by
          rw [Nat.mul_comm u V, Nat.mul_add_mod, Nat.mod_eq_of_lt hv]
        rw [hq, hr]
      have hMatIff : ∀ cAcc < V,
          OracleCircuit.lookup (nc2EvalGates x subM.1 []) (subM.2.getD cAcc 0) = true ↔
            NLReachIn M x (M.configCount x.length) 0 cAcc := by
        intro cAcc hcAcc
        have hcVV : cAcc < V * V := Nat.lt_of_lt_of_le hcAcc (Nat.le_mul_of_pos_right _ hVpos)
        rw [nc2Lookup_wire_getD (dflt := 0) hEvM (by rw [evalMatPowLayer_length]; exact hcVV)]
        have hIff := evalMatPowLayer_iff_graphReachIn eX (q := V) hStepAgree (Nat.log2 V + 1) (2 * V) 1 0 cAcc
          (le_rfl) (by rw [Nat.mul_one]; exact Nat.le_of_lt (lt_pow_succ_log2_cn V))
          (by have := log2_succ_le_self_cn V hVpos; omega) hVpos hcAcc
        have hDge : V ≤ matPowReachBound V (2 * V) 1 := by
          simpa using matPowReachBound_ge V (Nat.log2 V + 1) (2 * V) 1 (le_rfl)
            (by rw [Nat.mul_one]; exact Nat.le_of_lt (lt_pow_succ_log2_cn V))
            (by have := log2_succ_le_self_cn V hVpos; omega)
        simp only [Nat.zero_mul, Nat.zero_add] at hIff
        rw [hIff]
        dsimp only [NLReachIn, V, B]
        rw [← hxlen]
        have hedge : ∀ w v, w < M.configCount x.length →
            nlStep M.prog M.numRegs (lsRegBound M.spaceExp x.length) x w v = true →
            v < M.configCount x.length := fun _ _ _ h => (nlStep_lt _ _ _ _ h).2
        constructor
        · intro hG
          exact (graphReachIn_cycle_elim _ (M.configCount x.length) hedge 0 cAcc).mp ⟨_, hG⟩
        · intro hG
          dsimp only [V] at hDge
          rw [← hxlen] at hDge
          exact graphReachIn_mono hDge hG
      constructor
      · rintro ⟨_, hw, hTrue⟩
        simp only [accW, List.mem_map, List.mem_filter, List.mem_range] at hw
        rcases hw with ⟨cAcc, ⟨hcAcc, hcIs⟩, rfl⟩
        exact ⟨cAcc, by rw [hxlen]; exact hcAcc, (hMatIff cAcc hcAcc).mp hTrue, by rw [hxlen]; exact hcIs⟩
      · rintro ⟨cAcc, hcAcc, hR, hcIs⟩
        rw [hxlen] at hcAcc hcIs
        refine ⟨subM.2.getD cAcc 0, ?_, (hMatIff cAcc hcAcc).mpr hR⟩
        simp only [accW, List.mem_map, List.mem_filter, List.mem_range]
        exact ⟨cAcc, ⟨hcAcc, hcIs⟩, rfl⟩

end PNP.VLVNLSecondOrder
