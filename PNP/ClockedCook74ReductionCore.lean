/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.ClockedCook74ReductionEvalPhases

/-!
# Clocked Cook (1974) Reduction Core and Completeness Flagships

Completes the simulation proof for `tsMT` on Phase 4 (triple relation `R`), compiles `tsMT`
to an explicit `ClockedLogSpaceFn` (`stToPathSystem_logSpaceRed`), and establishes the
four clocked Cook (1974) (`doi:10.1016/s0022-0000(74)80046-2`) flagships.
-/

set_option autoImplicit false

namespace PNP.ClockedCook74ReductionCore

open PNP.ClockedCook74SpaceTimeTMRepairCore
open PNP.ClockedCook74PathSystemsCompletenessCore
open PNP.ClockedCook74ReductionBase
open PNP.ClockedCook74ReductionEvalPhases
open PNP.Cook74PathSystemCore
open PNP.Cook74PCompletenessAndTradeoffTheorem
open PNP.Hart78LogSpaceTransducerAndPadCore hiding Word LogSpaceFn InLogSpace LogSpaceRed
  pigeonhole_nat

export PNP.ClockedCook74ReductionBase (composeMT composeMT_decides
  clocked_logSpaceRed_closed_dspace_polylog clocked_logSpaceRed_closed_L
  clocked_logSpaceRed_closed_SC clocked_logSpaceRed_closed_P_SpaceTime
  tsLogLen tsWidth tsQBits tsABits tsNodeBits tsNumNodes tsPackNode
  tsKind tsF0 tsF1 tsF2 tsQ tsA tsSourcePred tsTargetPred tsRelPred
  stToPathSystem stToPathSystem_iff)

section Cook74StToPathSystemAndFlagships

private def tsSuccFold (acc c : Bool) : List Bool → List Bool → Bool × Bool
  | [], _ => (acc, c)
  | _, [] => (acc, c)
  | a :: as, b :: bs => tsSuccFold (acc && (b == xor a c)) (a && c) as bs

private theorem tsSuccFold_spec :
    ∀ (as bs : List Bool) (acc c : Bool), as.length = bs.length →
      ((tsSuccFold acc c as bs).1 && !(tsSuccFold acc c as bs).2) = (acc && tsSuccMatch as bs c)
  | [], [], acc, c, _ => rfl
  | [], _ :: _, _, _, h => by simp at h
  | _ :: _, [], _, _, h => by simp at h
  | a :: as, b :: bs, acc, c, h => by
      dsimp only [tsSuccFold, tsSuccMatch]
      rw [tsSuccFold_spec as bs _ _ (by simp at h; omega)]
      simp [Bool.and_assoc]

private theorem tsSuccFold_eq_comm_spec {k x y : Nat} (hx : x < 2 ^ k) (hy : y < 2 ^ k) :
    let p := tsSuccFold true true (tsBitsOfNat k x) (tsBitsOfNat k y)
    (p.1 && !p.2) = (y == x + 1) := by
  have hlen : (tsBitsOfNat k x).length = (tsBitsOfNat k y).length := by simp [tsBitsOfNat_length]
  have hs := tsSuccFold_spec (tsBitsOfNat k x) (tsBitsOfNat k y) true true hlen
  dsimp only; rw [hs, tsSuccMatch_spec true hx hy, Bool.true_and]
  simp only [↓reduceIte]
  by_cases h : x + 1 = y
  · rw [decide_eq_true h, beq_iff_eq.mpr h.symm]
  · rw [decide_eq_false h, beq_false_of_ne (Ne.symm h)]

private theorem tsEqBits_bool {k x y : Nat} (hx : x < 2 ^ k) (hy : y < 2 ^ k) :
    tsEqBits (tsBitsOfNat k x) (tsBitsOfNat k y) = (x == y) := by
  rw [tsEqBits_spec hx hy]; by_cases h : x = y <;> simp [h]

private theorem tsAllFalse_bool {k x : Nat} (hx : x < 2 ^ k) :
    tsAllFalse (tsBitsOfNat k x) = (x == 0) := by
  rw [tsAllFalse_spec hx]; by_cases h : x = 0 <;> simp [h]

private theorem tsAllTrue_not_lt {k x : Nat} (hx : x < 2 ^ k) :
    (!tsAllTrue (tsBitsOfNat k x)) = decide (x < 2 ^ k - 1) := by
  rw [tsAllTrue_spec hx]; by_cases h : x < 2 ^ k - 1 <;> simp [h] <;> omega

private theorem ts_relSweep_blk2 {M : ClockedSpaceTimeTM} {c d : Nat} {x : List Bool} (maxH : Nat)
    (t3 : Nat → Fin 8) (u_bits v_bits w_bits : List Bool)
    (h1m : 1 ≤ maxH) (hBm : u_bits.length + 1 ≤ maxH)
    (hlv : v_bits.length = u_bits.length) (hlw : w_bits.length = u_bits.length) :
    ∀ (blkU blkV blkW preU preV preW sufU sufV sufW : List Bool) (fl : TsRelFlags),
      blkV.length = blkU.length → blkW.length = blkU.length →
      preV.length = preU.length → preW.length = preU.length →
      u_bits = preU ++ blkU ++ sufU → v_bits = preV ++ blkV ++ sufV → w_bits = preW ++ blkW ++ sufW →
      1 ≤ preU.length → preU.length + blkU.length ≤ 1 + tsWidth c d x.length →
      let pos0 := preU.length + 1; let pos1 := preU.length + blkU.length + 1
      let fl' : TsRelFlags :=
        { fl with
          f0VU := fl.f0VU && tsEqBits blkV blkU,
          f0W_succ := (tsSuccFold fl.f0W_succ fl.f0W_c blkU blkW).1,
          f0W_c := (tsSuccFold fl.f0W_succ fl.f0W_c blkU blkW).2,
          f0U_allT := fl.f0U_allT && tsAllTrue blkU }
      (∀ s ≤ blkU.length, ∀ i, ((tsMT M c d).runSteps x s
          ⟨tsToNat (M := M) (c := c) (d := d) (.act (.relSweep false fl 0 0 0 0 0 0)), 0,
            vec5 pos0 pos0 pos0 1 pos0,
            vec5 (tsBitsTape u_bits) (tsBitsTape v_bits) (tsBitsTape w_bits) t3
              (tsMapTape M c d x.length)⟩).1.workHeads i ≤ maxH) ∧
        (tsMT M c d).runSteps x blkU.length
          ⟨tsToNat (M := M) (c := c) (d := d) (.act (.relSweep false fl 0 0 0 0 0 0)), 0,
            vec5 pos0 pos0 pos0 1 pos0,
            vec5 (tsBitsTape u_bits) (tsBitsTape v_bits) (tsBitsTape w_bits) t3
              (tsMapTape M c d x.length)⟩ =
          (⟨tsToNat (M := M) (c := c) (d := d) (.act (.relSweep false fl' 0 0 0 0 0 0)), 0,
            vec5 pos1 pos1 pos1 1 pos1,
            vec5 (tsBitsTape u_bits) (tsBitsTape v_bits) (tsBitsTape w_bits) t3
              (tsMapTape M c d x.length)⟩, []) := by
  intro blkU; induction blkU with
  | nil =>
      intro blkV blkW preU preV preW sufU sufV sufW fl hbv hbw hpv hpw heqU heqV heqW hpre hhi
      cases blkV with | cons _ _ => simp at hbv | nil =>
      cases blkW with | cons _ _ => simp at hbw | nil =>
      have hpl : preU.length ≤ u_bits.length := by have := congrArg List.length heqU; simp at this; omega
      simp only [List.length_nil, Nat.add_zero, tsEqBits, tsSuccFold, tsAllTrue, Bool.and_true]
      exact ⟨fun s hs => by rw [Nat.le_zero.mp hs]; exact vec5_le_of (by omega) (by omega) (by omega) h1m (by omega),
        rfl⟩
  | cons bU tlU ih =>
      intro blkV blkW preU preV preW sufU sufV sufW fl hbv hbw hpv hpw heqU heqV heqW hpre hhi
      cases blkV with | nil => simp at hbv | cons bV tlV =>
      cases blkW with | nil => simp at hbw | cons bW tlW =>
      have hu_at : tsBitsTape u_bits (preU.length + 1) = tsBitSym bU := by
        rw [heqU, List.append_assoc]; exact tsBitsTape_mid preU bU (tlU ++ sufU)
      have hv_at : tsBitsTape v_bits (preU.length + 1) = tsBitSym bV := by
        rw [← hpv, heqV, List.append_assoc]; exact tsBitsTape_mid preV bV (tlV ++ sufV)
      have hw_at : tsBitsTape w_bits (preU.length + 1) = tsBitSym bW := by
        rw [← hpw, heqW, List.append_assoc]; exact tsBitsTape_mid preW bW (tlW ++ sufW)
      have hm_at : tsMapTape M c d x.length (preU.length + 1) = ⟨2, by decide⟩ :=
        tsMapTape_blk M c d x.length 0 (by simp; omega) (by simp at hhi ⊢; omega)
      have hbeq : ∀ b : Bool, (tsBitSym b == ⟨2, by decide⟩) = b := fun b => by cases b <;> decide
      let fl1 : TsRelFlags :=
        { fl with
          f0VU := fl.f0VU && (bV == bU),
          f0W_succ := fl.f0W_succ && (bW == xor bU fl.f0W_c), f0W_c := bU && fl.f0W_c,
          f0U_allT := fl.f0U_allT && bU }
      have hd : tsDeltaSt M c d (.act (.relSweep false fl 0 0 0 0 0 0)) (readInput x 0)
          (vec5 (tsBitsTape u_bits (preU.length + 1)) (tsBitsTape v_bits (preU.length + 1))
            (tsBitsTape w_bits (preU.length + 1)) (t3 1) (tsMapTape M c d x.length (preU.length + 1))) =
          (.act (.relSweep false fl1 0 0 0 0 0 0), .stay,
            vec5 (tsBitsTape u_bits (preU.length + 1), .right) (tsBitsTape v_bits (preU.length + 1), .right)
              (tsBitsTape w_bits (preU.length + 1), .right) (t3 1, .stay)
              (tsMapTape M c d x.length (preU.length + 1), .right), none) := by
        dsimp only [tsDeltaSt, tsDeltaAct]; simp only [vec5_0, vec5_1, vec5_2, vec5_3, vec5_4,
          hu_at, hv_at, hw_at, hm_at, hbeq]; rfl
      have hlen_le : preU.length + 2 ≤ u_bits.length + 1 := by
        have := congrArg List.length heqU; simp at this; omega
      have hstep := ts_step_vec5 maxH (preU.length + 1) (preU.length + 1) (preU.length + 1) 1 (preU.length + 1)
        (preU.length + 2) (preU.length + 2) (preU.length + 2) 1 (preU.length + 2)
        (tsBitsTape u_bits) (tsBitsTape v_bits) (tsBitsTape w_bits) t3 (tsMapTape M c d x.length)
        (tsBitsTape u_bits) (tsBitsTape v_bits) (tsBitsTape w_bits) t3 (tsMapTape M c d x.length)
        hd (tsToNat_act_ne12 _) (applyMove_stay_eq x 0) rfl rfl rfl rfl rfl
        (setCell_self _ _) (setCell_self _ _) (setCell_self _ _) (setCell_self _ _) (setCell_self _ _)
        (by omega) (by omega) (by omega) (max_le h1m h1m) (by omega)
      rw [show tsEmit none = [] from rfl] at hstep
      have hsub := ih tlV tlW (preU ++ [bU]) (preV ++ [bV]) (preW ++ [bW]) sufU sufV sufW fl1
        (by simp at hbv; omega) (by simp at hbw; omega) (by simp [hpv]) (by simp [hpw])
        (by rw [heqU]; simp [List.append_assoc]) (by rw [heqV]; simp [List.append_assoc])
        (by rw [heqW]; simp [List.append_assoc]) (by simp) (by simp at hhi ⊢; omega)
      simp only [List.length_append, List.length_singleton] at hsub
      have hfl2 : { fl1 with
          f0VU := fl1.f0VU && tsEqBits tlV tlU,
          f0W_succ := (tsSuccFold fl1.f0W_succ fl1.f0W_c tlU tlW).1,
          f0W_c := (tsSuccFold fl1.f0W_succ fl1.f0W_c tlU tlW).2,
          f0U_allT := fl1.f0U_allT && tsAllTrue tlU } =
        { fl with
          f0VU := fl.f0VU && tsEqBits (bV :: tlV) (bU :: tlU),
          f0W_succ := (tsSuccFold fl.f0W_succ fl.f0W_c (bU :: tlU) (bW :: tlW)).1,
          f0W_c := (tsSuccFold fl.f0W_succ fl.f0W_c (bU :: tlU) (bW :: tlW)).2,
          f0U_allT := fl.f0U_allT && tsAllTrue (bU :: tlU) } := by
        cases fl; dsimp only [fl1, tsEqBits, tsSuccFold, tsAllTrue]; simp only [Bool.and_assoc]
      have hs := ts_seq_emit hstep hsub
      rw [hfl2, show 1 + tlU.length = (bU :: tlU).length from Nat.add_comm 1 _,
        show preU.length + 1 + tlU.length + 1 = preU.length + (bU :: tlU).length + 1 by simp; omega] at hs
      simpa only [List.nil_append] using hs

private theorem ts_relSweep_blk3 {M : ClockedSpaceTimeTM} {c d : Nat} {x : List Bool} (maxH : Nat)
    (u_bits v_bits w_bits : List Bool) (hBm : u_bits.length + 1 ≤ maxH) :
    ∀ (blkU blkV blkW preU preV preW sufU sufV sufW pre3 : List Bool) (fl : TsRelFlags),
      blkV.length = blkU.length → blkW.length = blkU.length →
      preV.length = preU.length → preW.length = preU.length →
      u_bits = preU ++ blkU ++ sufU → v_bits = preV ++ blkV ++ sufV → w_bits = preW ++ blkW ++ sufW →
      1 + tsWidth c d x.length ≤ preU.length →
      preU.length + blkU.length ≤ 1 + 2 * tsWidth c d x.length →
      pre3.length + blkU.length = tsWidth c d x.length →
      let pos0 := preU.length + 1; let pos1 := preU.length + blkU.length + 1
      let pos3_0 := pre3.length + 1; let pos3_1 := pre3.length + blkU.length + 1
      let fl' : TsRelFlags :=
        { fl with
          f1V_0 := fl.f1V_0 && tsAllFalse blkV, f1W_0 := fl.f1W_0 && tsAllFalse blkW,
          f1W_U := fl.f1W_U && tsEqBits blkW blkU,
          f1W_succ := (tsSuccFold fl.f1W_succ fl.f1W_c blkU blkW).1,
          f1W_c := (tsSuccFold fl.f1W_succ fl.f1W_c blkU blkW).2,
          f1U_succ := (tsSuccFold fl.f1U_succ fl.f1U_c blkW blkU).1,
          f1U_c := (tsSuccFold fl.f1U_succ fl.f1U_c blkW blkU).2 }
      (∀ s ≤ blkU.length, ∀ i, ((tsMT M c d).runSteps x s
          ⟨tsToNat (M := M) (c := c) (d := d) (.act (.relSweep false fl 0 0 0 0 0 0)), 0,
            vec5 pos0 pos0 pos0 pos3_0 pos0,
            vec5 (tsBitsTape u_bits) (tsBitsTape v_bits) (tsBitsTape w_bits)
              (tsBitsTape pre3) (tsMapTape M c d x.length)⟩).1.workHeads i ≤ maxH) ∧
        (tsMT M c d).runSteps x blkU.length
          ⟨tsToNat (M := M) (c := c) (d := d) (.act (.relSweep false fl 0 0 0 0 0 0)), 0,
            vec5 pos0 pos0 pos0 pos3_0 pos0,
            vec5 (tsBitsTape u_bits) (tsBitsTape v_bits) (tsBitsTape w_bits)
              (tsBitsTape pre3) (tsMapTape M c d x.length)⟩ =
          (⟨tsToNat (M := M) (c := c) (d := d) (.act (.relSweep false fl' 0 0 0 0 0 0)), 0,
            vec5 pos1 pos1 pos1 pos3_1 pos1,
            vec5 (tsBitsTape u_bits) (tsBitsTape v_bits) (tsBitsTape w_bits)
              (tsBitsTape (pre3 ++ blkU)) (tsMapTape M c d x.length)⟩, []) := by
  intro blkU; induction blkU with
  | nil =>
      intro blkV blkW preU preV preW sufU sufV sufW pre3 fl hbv hbw hpv hpw heqU heqV heqW hpre hhi h3
      cases blkV with | cons _ _ => simp at hbv | nil =>
      cases blkW with | cons _ _ => simp at hbw | nil =>
      have hpl : preU.length ≤ u_bits.length := by have := congrArg List.length heqU; simp at this; omega
      simp only [List.length_nil, Nat.add_zero, List.append_nil, tsAllFalse, tsEqBits, tsSuccFold, Bool.and_true]
      exact ⟨fun s hs => by
        rw [Nat.le_zero.mp hs]; exact vec5_le_of (by omega) (by omega) (by omega) (by omega) (by omega), rfl⟩
  | cons bU tlU ih =>
      intro blkV blkW preU preV preW sufU sufV sufW pre3 fl hbv hbw hpv hpw heqU heqV heqW hpre hhi h3
      cases blkV with | nil => simp at hbv | cons bV tlV =>
      cases blkW with | nil => simp at hbw | cons bW tlW =>
      have hu_at : tsBitsTape u_bits (preU.length + 1) = tsBitSym bU := by
        rw [heqU, List.append_assoc]; exact tsBitsTape_mid preU bU (tlU ++ sufU)
      have hv_at : tsBitsTape v_bits (preU.length + 1) = tsBitSym bV := by
        rw [← hpv, heqV, List.append_assoc]; exact tsBitsTape_mid preV bV (tlV ++ sufV)
      have hw_at : tsBitsTape w_bits (preU.length + 1) = tsBitSym bW := by
        rw [← hpw, heqW, List.append_assoc]; exact tsBitsTape_mid preW bW (tlW ++ sufW)
      have hm_at : tsMapTape M c d x.length (preU.length + 1) = ⟨3, by decide⟩ :=
        tsMapTape_blk M c d x.length 1 (by simp; omega) (by simp at hhi ⊢; omega)
      have hbeq : ∀ b : Bool, (tsBitSym b == ⟨2, by decide⟩) = b := fun b => by cases b <;> decide
      let fl1 : TsRelFlags :=
        { fl with
          f1V_0 := fl.f1V_0 && !bV, f1W_0 := fl.f1W_0 && !bW, f1W_U := fl.f1W_U && (bW == bU),
          f1W_succ := fl.f1W_succ && (bW == xor bU fl.f1W_c), f1W_c := bU && fl.f1W_c,
          f1U_succ := fl.f1U_succ && (bU == xor bW fl.f1U_c), f1U_c := bW && fl.f1U_c }
      have hd : tsDeltaSt M c d (.act (.relSweep false fl 0 0 0 0 0 0)) (readInput x 0)
          (vec5 (tsBitsTape u_bits (preU.length + 1)) (tsBitsTape v_bits (preU.length + 1))
            (tsBitsTape w_bits (preU.length + 1)) (tsBitsTape pre3 (pre3.length + 1))
            (tsMapTape M c d x.length (preU.length + 1))) =
          (.act (.relSweep false fl1 0 0 0 0 0 0), .stay,
            vec5 (tsBitsTape u_bits (preU.length + 1), .right) (tsBitsTape v_bits (preU.length + 1), .right)
              (tsBitsTape w_bits (preU.length + 1), .right) (tsBitSym bU, .right)
              (tsMapTape M c d x.length (preU.length + 1), .right), none) := by
        dsimp only [tsDeltaSt, tsDeltaAct]; simp only [vec5_0, vec5_1, vec5_2, vec5_4,
          hu_at, hv_at, hw_at, hm_at, hbeq]; rfl
      have hlen_le : preU.length + 2 ≤ u_bits.length + 1 := by
        have := congrArg List.length heqU; simp at this; omega
      have hstep := ts_step_vec5 maxH (preU.length + 1) (preU.length + 1) (preU.length + 1) (pre3.length + 1)
        (preU.length + 1) (preU.length + 2) (preU.length + 2) (preU.length + 2) (pre3.length + 2) (preU.length + 2)
        (tsBitsTape u_bits) (tsBitsTape v_bits) (tsBitsTape w_bits) (tsBitsTape pre3) (tsMapTape M c d x.length)
        (tsBitsTape u_bits) (tsBitsTape v_bits) (tsBitsTape w_bits) (tsBitsTape (pre3 ++ [bU]))
        (tsMapTape M c d x.length)
        hd (tsToNat_act_ne12 _) (applyMove_stay_eq x 0) rfl rfl rfl rfl rfl
        (setCell_self _ _) (setCell_self _ _) (setCell_self _ _) (ts_bitsTape_snoc pre3 bU) (setCell_self _ _)
        (by omega) (by omega) (by omega) (by simp at h3; omega) (by omega)
      rw [show tsEmit none = [] from rfl] at hstep
      have hsub := ih tlV tlW (preU ++ [bU]) (preV ++ [bV]) (preW ++ [bW]) sufU sufV sufW (pre3 ++ [bU]) fl1
        (by simp at hbv; omega) (by simp at hbw; omega) (by simp [hpv]) (by simp [hpw])
        (by rw [heqU]; simp [List.append_assoc]) (by rw [heqV]; simp [List.append_assoc])
        (by rw [heqW]; simp [List.append_assoc]) (by simp; omega) (by simp at hhi ⊢; omega) (by simp at h3 ⊢; omega)
      simp only [List.length_append, List.length_singleton] at hsub
      have hfl3 : { fl1 with
          f1V_0 := fl1.f1V_0 && tsAllFalse tlV, f1W_0 := fl1.f1W_0 && tsAllFalse tlW,
          f1W_U := fl1.f1W_U && tsEqBits tlW tlU,
          f1W_succ := (tsSuccFold fl1.f1W_succ fl1.f1W_c tlU tlW).1,
          f1W_c := (tsSuccFold fl1.f1W_succ fl1.f1W_c tlU tlW).2,
          f1U_succ := (tsSuccFold fl1.f1U_succ fl1.f1U_c tlW tlU).1,
          f1U_c := (tsSuccFold fl1.f1U_succ fl1.f1U_c tlW tlU).2 } =
        { fl with
          f1V_0 := fl.f1V_0 && tsAllFalse (bV :: tlV), f1W_0 := fl.f1W_0 && tsAllFalse (bW :: tlW),
          f1W_U := fl.f1W_U && tsEqBits (bW :: tlW) (bU :: tlU),
          f1W_succ := (tsSuccFold fl.f1W_succ fl.f1W_c (bU :: tlU) (bW :: tlW)).1,
          f1W_c := (tsSuccFold fl.f1W_succ fl.f1W_c (bU :: tlU) (bW :: tlW)).2,
          f1U_succ := (tsSuccFold fl.f1U_succ fl.f1U_c (bW :: tlW) (bU :: tlU)).1,
          f1U_c := (tsSuccFold fl.f1U_succ fl.f1U_c (bW :: tlW) (bU :: tlU)).2 } := by
        cases fl; dsimp only [fl1, tsAllFalse, tsEqBits, tsSuccFold]; simp only [Bool.and_assoc]
      have hs := ts_seq_emit hstep hsub
      rw [hfl3, show 1 + tlU.length = (bU :: tlU).length from Nat.add_comm 1 _,
        show preU.length + 1 + tlU.length + 1 = preU.length + (bU :: tlU).length + 1 by simp; omega,
        show pre3.length + 1 + tlU.length + 1 = pre3.length + (bU :: tlU).length + 1 by simp; omega,
        show pre3 ++ [bU] ++ tlU = pre3 ++ bU :: tlU by simp] at hs
      simpa only [List.nil_append] using hs

private theorem ts_relSweep_blk4 {M : ClockedSpaceTimeTM} {c d : Nat} {x : List Bool} (maxH : Nat)
    (t3 : Nat → Fin 8) (h3p : Nat) (u_bits v_bits w_bits : List Bool)
    (h3m : h3p ≤ maxH) (hBm : u_bits.length + 1 ≤ maxH) :
    ∀ (blkU blkV blkW preU preV preW sufU sufV sufW : List Bool) (fl : TsRelFlags),
      blkV.length = blkU.length → blkW.length = blkU.length →
      preV.length = preU.length → preW.length = preU.length →
      u_bits = preU ++ blkU ++ sufU → v_bits = preV ++ blkV ++ sufV → w_bits = preW ++ blkW ++ sufW →
      1 + 2 * tsWidth c d x.length ≤ preU.length →
      preU.length + blkU.length ≤ 1 + 3 * tsWidth c d x.length →
      let pos0 := preU.length + 1; let pos1 := preU.length + blkU.length + 1
      let fl' : TsRelFlags :=
        { fl with
          f2U_0 := fl.f2U_0 && tsAllFalse blkU, f2W_0 := fl.f2W_0 && tsAllFalse blkW,
          f2VU := fl.f2VU && tsEqBits blkV blkU, f2WV := fl.f2WV && tsEqBits blkW blkV,
          f2WU := fl.f2WU && tsEqBits blkW blkU,
          f2W_succ := (tsSuccFold fl.f2W_succ fl.f2W_c blkU blkW).1,
          f2W_c := (tsSuccFold fl.f2W_succ fl.f2W_c blkU blkW).2,
          f2U_succ := (tsSuccFold fl.f2U_succ fl.f2U_c blkW blkU).1,
          f2U_c := (tsSuccFold fl.f2U_succ fl.f2U_c blkW blkU).2 }
      (∀ s ≤ blkU.length, ∀ i, ((tsMT M c d).runSteps x s
          ⟨tsToNat (M := M) (c := c) (d := d) (.act (.relSweep false fl 0 0 0 0 0 0)), 0,
            vec5 pos0 pos0 pos0 h3p pos0,
            vec5 (tsBitsTape u_bits) (tsBitsTape v_bits) (tsBitsTape w_bits) t3
              (tsMapTape M c d x.length)⟩).1.workHeads i ≤ maxH) ∧
        (tsMT M c d).runSteps x blkU.length
          ⟨tsToNat (M := M) (c := c) (d := d) (.act (.relSweep false fl 0 0 0 0 0 0)), 0,
            vec5 pos0 pos0 pos0 h3p pos0,
            vec5 (tsBitsTape u_bits) (tsBitsTape v_bits) (tsBitsTape w_bits) t3
              (tsMapTape M c d x.length)⟩ =
          (⟨tsToNat (M := M) (c := c) (d := d) (.act (.relSweep false fl' 0 0 0 0 0 0)), 0,
            vec5 pos1 pos1 pos1 h3p pos1,
            vec5 (tsBitsTape u_bits) (tsBitsTape v_bits) (tsBitsTape w_bits) t3
              (tsMapTape M c d x.length)⟩, []) := by
  intro blkU; induction blkU with
  | nil =>
      intro blkV blkW preU preV preW sufU sufV sufW fl hbv hbw hpv hpw heqU heqV heqW hpre hhi
      cases blkV with | cons _ _ => simp at hbv | nil =>
      cases blkW with | cons _ _ => simp at hbw | nil =>
      have hpl : preU.length ≤ u_bits.length := by have := congrArg List.length heqU; simp at this; omega
      simp only [List.length_nil, Nat.add_zero, tsAllFalse, tsEqBits, tsSuccFold, Bool.and_true]
      exact ⟨fun s hs => by rw [Nat.le_zero.mp hs]; exact vec5_le_of (by omega) (by omega) (by omega) h3m (by omega),
        rfl⟩
  | cons bU tlU ih =>
      intro blkV blkW preU preV preW sufU sufV sufW fl hbv hbw hpv hpw heqU heqV heqW hpre hhi
      cases blkV with | nil => simp at hbv | cons bV tlV =>
      cases blkW with | nil => simp at hbw | cons bW tlW =>
      have hu_at : tsBitsTape u_bits (preU.length + 1) = tsBitSym bU := by
        rw [heqU, List.append_assoc]; exact tsBitsTape_mid preU bU (tlU ++ sufU)
      have hv_at : tsBitsTape v_bits (preU.length + 1) = tsBitSym bV := by
        rw [← hpv, heqV, List.append_assoc]; exact tsBitsTape_mid preV bV (tlV ++ sufV)
      have hw_at : tsBitsTape w_bits (preU.length + 1) = tsBitSym bW := by
        rw [← hpw, heqW, List.append_assoc]; exact tsBitsTape_mid preW bW (tlW ++ sufW)
      have hm_at : tsMapTape M c d x.length (preU.length + 1) = ⟨4, by decide⟩ :=
        tsMapTape_blk M c d x.length 2 (by simp; omega) (by simp at hhi ⊢; omega)
      have hbeq : ∀ b : Bool, (tsBitSym b == ⟨2, by decide⟩) = b := fun b => by cases b <;> decide
      let fl1 : TsRelFlags :=
        { fl with
          f2U_0 := fl.f2U_0 && !bU, f2W_0 := fl.f2W_0 && !bW, f2VU := fl.f2VU && (bV == bU),
          f2WV := fl.f2WV && (bW == bV), f2WU := fl.f2WU && (bW == bU),
          f2W_succ := fl.f2W_succ && (bW == xor bU fl.f2W_c), f2W_c := bU && fl.f2W_c,
          f2U_succ := fl.f2U_succ && (bU == xor bW fl.f2U_c), f2U_c := bW && fl.f2U_c }
      have hd : tsDeltaSt M c d (.act (.relSweep false fl 0 0 0 0 0 0)) (readInput x 0)
          (vec5 (tsBitsTape u_bits (preU.length + 1)) (tsBitsTape v_bits (preU.length + 1))
            (tsBitsTape w_bits (preU.length + 1)) (t3 h3p) (tsMapTape M c d x.length (preU.length + 1))) =
          (.act (.relSweep false fl1 0 0 0 0 0 0), .stay,
            vec5 (tsBitsTape u_bits (preU.length + 1), .right) (tsBitsTape v_bits (preU.length + 1), .right)
              (tsBitsTape w_bits (preU.length + 1), .right) (t3 h3p, .stay)
              (tsMapTape M c d x.length (preU.length + 1), .right), none) := by
        dsimp only [tsDeltaSt, tsDeltaAct]; simp only [vec5_0, vec5_1, vec5_2, vec5_3, vec5_4,
          hu_at, hv_at, hw_at, hm_at, hbeq]; rfl
      have hlen_le : preU.length + 2 ≤ u_bits.length + 1 := by
        have := congrArg List.length heqU; simp at this; omega
      have hstep := ts_step_vec5 maxH (preU.length + 1) (preU.length + 1) (preU.length + 1) h3p (preU.length + 1)
        (preU.length + 2) (preU.length + 2) (preU.length + 2) h3p (preU.length + 2)
        (tsBitsTape u_bits) (tsBitsTape v_bits) (tsBitsTape w_bits) t3 (tsMapTape M c d x.length)
        (tsBitsTape u_bits) (tsBitsTape v_bits) (tsBitsTape w_bits) t3 (tsMapTape M c d x.length)
        hd (tsToNat_act_ne12 _) (applyMove_stay_eq x 0) rfl rfl rfl rfl rfl
        (setCell_self _ _) (setCell_self _ _) (setCell_self _ _) (setCell_self _ _) (setCell_self _ _)
        (by omega) (by omega) (by omega) (max_le h3m h3m) (by omega)
      rw [show tsEmit none = [] from rfl] at hstep
      have hsub := ih tlV tlW (preU ++ [bU]) (preV ++ [bV]) (preW ++ [bW]) sufU sufV sufW fl1
        (by simp at hbv; omega) (by simp at hbw; omega) (by simp [hpv]) (by simp [hpw])
        (by rw [heqU]; simp [List.append_assoc]) (by rw [heqV]; simp [List.append_assoc])
        (by rw [heqW]; simp [List.append_assoc]) (by simp; omega) (by simp at hhi ⊢; omega)
      simp only [List.length_append, List.length_singleton] at hsub
      have hfl4 : { fl1 with
          f2U_0 := fl1.f2U_0 && tsAllFalse tlU, f2W_0 := fl1.f2W_0 && tsAllFalse tlW,
          f2VU := fl1.f2VU && tsEqBits tlV tlU, f2WV := fl1.f2WV && tsEqBits tlW tlV,
          f2WU := fl1.f2WU && tsEqBits tlW tlU,
          f2W_succ := (tsSuccFold fl1.f2W_succ fl1.f2W_c tlU tlW).1,
          f2W_c := (tsSuccFold fl1.f2W_succ fl1.f2W_c tlU tlW).2,
          f2U_succ := (tsSuccFold fl1.f2U_succ fl1.f2U_c tlW tlU).1,
          f2U_c := (tsSuccFold fl1.f2U_succ fl1.f2U_c tlW tlU).2 } =
        { fl with
          f2U_0 := fl.f2U_0 && tsAllFalse (bU :: tlU), f2W_0 := fl.f2W_0 && tsAllFalse (bW :: tlW),
          f2VU := fl.f2VU && tsEqBits (bV :: tlV) (bU :: tlU), f2WV := fl.f2WV && tsEqBits (bW :: tlW) (bV :: tlV),
          f2WU := fl.f2WU && tsEqBits (bW :: tlW) (bU :: tlU),
          f2W_succ := (tsSuccFold fl.f2W_succ fl.f2W_c (bU :: tlU) (bW :: tlW)).1,
          f2W_c := (tsSuccFold fl.f2W_succ fl.f2W_c (bU :: tlU) (bW :: tlW)).2,
          f2U_succ := (tsSuccFold fl.f2U_succ fl.f2U_c (bW :: tlW) (bU :: tlU)).1,
          f2U_c := (tsSuccFold fl.f2U_succ fl.f2U_c (bW :: tlW) (bU :: tlU)).2 } := by
        cases fl; dsimp only [fl1, tsAllFalse, tsEqBits, tsSuccFold]; simp only [Bool.and_assoc]
      have hs := ts_seq_emit hstep hsub
      rw [hfl4, show 1 + tlU.length = (bU :: tlU).length from Nat.add_comm 1 _,
        show preU.length + 1 + tlU.length + 1 = preU.length + (bU :: tlU).length + 1 by simp; omega] at hs
      simpa only [List.nil_append] using hs

private theorem ts_relSweep_blk5 {M : ClockedSpaceTimeTM} {c d : Nat} {x : List Bool} (maxH : Nat)
    (t3 : Nat → Fin 8) (h3p : Nat) (u_bits v_bits w_bits : List Bool)
    (h3m : h3p ≤ maxH) (hBm : u_bits.length + 1 ≤ maxH) :
    ∀ (blkU blkV blkW preU preV preW sufU sufV sufW : List Bool) (fl : TsRelFlags)
      (qP : Fin (tsQBits M + 1)) (qU qW : Fin (2 ^ tsQBits M))
      (hbv : blkV.length = blkU.length) (hbw : blkW.length = blkU.length)
      (hpv : preV.length = preU.length) (hpw : preW.length = preU.length)
      (heqU : u_bits = preU ++ blkU ++ sufU) (heqV : v_bits = preV ++ blkV ++ sufV)
      (heqW : w_bits = preW ++ blkW ++ sufW) (hpre : 1 + 3 * tsWidth c d x.length ≤ preU.length)
      (hhi : preU.length + blkU.length ≤ 1 + 3 * tsWidth c d x.length + tsQBits M)
      (hqlen : qP.val + blkU.length = tsQBits M) (hqu : qU.val < 2 ^ qP.val) (hqw : qW.val < 2 ^ qP.val),
      let pos0 := preU.length + 1; let pos1 := preU.length + blkU.length + 1
      let fl' : TsRelFlags := { fl with qV_0 := fl.qV_0 && tsAllFalse blkV }
      let qU_end : Fin (2 ^ tsQBits M) :=
        ⟨qU.val + 2 ^ qP.val * bitsVal blkU,
          by have hp : 2 ^ (qP.val + blkU.length) ≤ 2 ^ tsQBits M :=
               Nat.pow_le_pow_right (by decide : 1 ≤ 2) hqlen.le
             have hbv2 := ts_bitsVal_lt_pow blkU; rw [Nat.pow_add] at hp
             have h1 : qU.val + 2 ^ qP.val * bitsVal blkU < 2 ^ qP.val * (1 + bitsVal blkU) := by
               rw [Nat.mul_add, Nat.mul_one]; exact Nat.add_lt_add_right hqu _
             exact lt_of_lt_of_le h1 (le_trans (Nat.mul_le_mul_left _ (by omega)) hp)⟩
      let qW_end : Fin (2 ^ tsQBits M) :=
        ⟨qW.val + 2 ^ qP.val * bitsVal blkW,
          by have hp : 2 ^ (qP.val + blkU.length) ≤ 2 ^ tsQBits M :=
               Nat.pow_le_pow_right (by decide : 1 ≤ 2) hqlen.le
             have hbv2 := ts_bitsVal_lt_pow blkW; rw [← hbw, Nat.pow_add] at hp
             have h1 : qW.val + 2 ^ qP.val * bitsVal blkW < 2 ^ qP.val * (1 + bitsVal blkW) := by
               rw [Nat.mul_add, Nat.mul_one]; exact Nat.add_lt_add_right hqw _
             exact lt_of_lt_of_le h1 (le_trans (Nat.mul_le_mul_left _ (by omega)) hp)⟩
      (∀ s ≤ blkU.length, ∀ i, ((tsMT M c d).runSteps x s
          ⟨tsToNat (M := M) (c := c) (d := d) (.act (.relSweep false fl qP 0 qU qW 0 0)), 0,
            vec5 pos0 pos0 pos0 h3p pos0,
            vec5 (tsBitsTape u_bits) (tsBitsTape v_bits) (tsBitsTape w_bits) t3
              (tsMapTape M c d x.length)⟩).1.workHeads i ≤ maxH) ∧
        (tsMT M c d).runSteps x blkU.length
          ⟨tsToNat (M := M) (c := c) (d := d) (.act (.relSweep false fl qP 0 qU qW 0 0)), 0,
            vec5 pos0 pos0 pos0 h3p pos0,
            vec5 (tsBitsTape u_bits) (tsBitsTape v_bits) (tsBitsTape w_bits) t3
              (tsMapTape M c d x.length)⟩ =
          (⟨tsToNat (M := M) (c := c) (d := d)
              (.act (.relSweep false fl' ⟨tsQBits M, Nat.lt_succ_self _⟩ 0 qU_end qW_end 0 0)), 0,
            vec5 pos1 pos1 pos1 h3p pos1,
            vec5 (tsBitsTape u_bits) (tsBitsTape v_bits) (tsBitsTape w_bits) t3
              (tsMapTape M c d x.length)⟩, []) := by
  intro blkU; induction blkU with
  | nil =>
      intro blkV blkW preU preV preW sufU sufV sufW fl qP qU qW
        hbv hbw hpv hpw heqU heqV heqW hpre hhi hqlen hqu hqw
      cases blkV with | cons _ _ => simp at hbv | nil =>
      cases blkW with | cons _ _ => simp at hbw | nil =>
      have hpl : preU.length ≤ u_bits.length := by have := congrArg List.length heqU; simp at this; omega
      have hqP_eq : qP = ⟨tsQBits M, Nat.lt_succ_self _⟩ := Fin.ext (by simp at hqlen; omega)
      subst hqP_eq
      simp only [List.length_nil, Nat.add_zero, tsAllFalse, Bool.and_true, bitsVal, Nat.mul_zero]
      exact ⟨fun s hs => by rw [Nat.le_zero.mp hs]; exact vec5_le_of (by omega) (by omega) (by omega) h3m (by omega),
        rfl⟩
  | cons bU tlU ih =>
      intro blkV blkW preU preV preW sufU sufV sufW fl qP qU qW
        hbv hbw hpv hpw heqU heqV heqW hpre hhi hqlen hqu hqw
      cases blkV with | nil => simp at hbv | cons bV tlV =>
      cases blkW with | nil => simp at hbw | cons bW tlW =>
      have hqp_lt : qP.val < tsQBits M := by simp at hqlen; omega
      have hstep_u := ts_acc_step_lt bU hqu (by simp at hqlen; omega : qP.val + (tlU.length + 1) ≤ tsQBits M)
      have hstep_w := ts_acc_step_lt bW hqw (by simp at hqlen; omega : qP.val + (tlU.length + 1) ≤ tsQBits M)
      have hu_at : tsBitsTape u_bits (preU.length + 1) = tsBitSym bU := by
        rw [heqU, List.append_assoc]; exact tsBitsTape_mid preU bU (tlU ++ sufU)
      have hv_at : tsBitsTape v_bits (preU.length + 1) = tsBitSym bV := by
        rw [← hpv, heqV, List.append_assoc]; exact tsBitsTape_mid preV bV (tlV ++ sufV)
      have hw_at : tsBitsTape w_bits (preU.length + 1) = tsBitSym bW := by
        rw [← hpw, heqW, List.append_assoc]; exact tsBitsTape_mid preW bW (tlW ++ sufW)
      have hm_at : tsMapTape M c d x.length (preU.length + 1) = ⟨5, by decide⟩ :=
        tsMapTape_q M c d x.length _ (by omega) (by simp at hhi ⊢; omega)
      have hbeq : ∀ b : Bool, (tsBitSym b == ⟨2, by decide⟩) = b := fun b => by cases b <;> decide
      let fl1 : TsRelFlags := { fl with qV_0 := fl.qV_0 && !bV }
      let qP' : Fin (tsQBits M + 1) := ⟨qP.val + 1, by omega⟩
      let qU' : Fin (2 ^ tsQBits M) := ⟨qU.val + (if bU then 2 ^ qP.val else 0), hstep_u⟩
      let qW' : Fin (2 ^ tsQBits M) := ⟨qW.val + (if bW then 2 ^ qP.val else 0), hstep_w⟩
      have hd : tsDeltaSt M c d (.act (.relSweep false fl qP 0 qU qW 0 0)) (readInput x 0)
          (vec5 (tsBitsTape u_bits (preU.length + 1)) (tsBitsTape v_bits (preU.length + 1))
            (tsBitsTape w_bits (preU.length + 1)) (t3 h3p) (tsMapTape M c d x.length (preU.length + 1))) =
          (.act (.relSweep false fl1 qP' 0 qU' qW' 0 0), .stay,
            vec5 (tsBitsTape u_bits (preU.length + 1), .right) (tsBitsTape v_bits (preU.length + 1), .right)
              (tsBitsTape w_bits (preU.length + 1), .right) (t3 h3p, .stay)
              (tsMapTape M c d x.length (preU.length + 1), .right), none) := by
        dsimp only [tsDeltaSt, tsDeltaAct]
        simp only [vec5_0, vec5_1, vec5_2, vec5_3, vec5_4, hu_at, hv_at, hw_at, hm_at, hbeq,
          hqp_lt, hstep_u, hstep_w, ↓reduceDIte]; rfl
      have hlen_le : preU.length + 2 ≤ u_bits.length + 1 := by
        have := congrArg List.length heqU; simp at this; omega
      have hstep := ts_step_vec5 maxH (preU.length + 1) (preU.length + 1) (preU.length + 1) h3p (preU.length + 1)
        (preU.length + 2) (preU.length + 2) (preU.length + 2) h3p (preU.length + 2)
        (tsBitsTape u_bits) (tsBitsTape v_bits) (tsBitsTape w_bits) t3 (tsMapTape M c d x.length)
        (tsBitsTape u_bits) (tsBitsTape v_bits) (tsBitsTape w_bits) t3 (tsMapTape M c d x.length)
        hd (tsToNat_act_ne12 _) (applyMove_stay_eq x 0) rfl rfl rfl rfl rfl
        (setCell_self _ _) (setCell_self _ _) (setCell_self _ _) (setCell_self _ _) (setCell_self _ _)
        (by omega) (by omega) (by omega) (max_le h3m h3m) (by omega)
      rw [show tsEmit none = [] from rfl] at hstep
      have hqu' : qU'.val < 2 ^ qP'.val := by dsimp only [qU', qP']; rw [Nat.pow_succ]; cases bU <;> simp <;> omega
      have hqw' : qW'.val < 2 ^ qP'.val := by dsimp only [qW', qP']; rw [Nat.pow_succ]; cases bW <;> simp <;> omega
      have hsub := ih tlV tlW (preU ++ [bU]) (preV ++ [bV]) (preW ++ [bW]) sufU sufV sufW fl1 qP' qU' qW'
        (by simp at hbv; omega) (by simp at hbw; omega) (by simp [hpv]) (by simp [hpw])
        (by rw [heqU]; simp [List.append_assoc]) (by rw [heqV]; simp [List.append_assoc])
        (by rw [heqW]; simp [List.append_assoc]) (by simp; omega) (by simp at hhi ⊢; omega)
        (by dsimp only [qP']; simp at hqlen ⊢; omega) hqu' hqw'
      simp only [List.length_append, List.length_singleton] at hsub
      have hueq : qU'.val + 2 ^ qP'.val * bitsVal tlU = qU.val + 2 ^ qP.val * bitsVal (bU :: tlU) := by
        dsimp only [qU', qP', bitsVal]; rw [Nat.pow_succ]; cases bU <;> simp <;> ring
      have hweq : qW'.val + 2 ^ qP'.val * bitsVal tlW = qW.val + 2 ^ qP.val * bitsVal (bW :: tlW) := by
        dsimp only [qW', qP', bitsVal]; rw [Nat.pow_succ]; cases bW <;> simp <;> ring
      have hfl5 : { fl1 with qV_0 := fl1.qV_0 && tsAllFalse tlV } =
          { fl with qV_0 := fl.qV_0 && tsAllFalse (bV :: tlV) } := by
        cases fl; dsimp only [fl1, tsAllFalse]; simp only [Bool.and_assoc]
      have hqu_fin : ∀ (p₁ p₂ : _),
          (⟨qU'.val + 2 ^ qP'.val * bitsVal tlU, p₁⟩ : Fin (2 ^ tsQBits M)) =
          ⟨qU.val + 2 ^ qP.val * bitsVal (bU :: tlU), p₂⟩ := fun _ _ => Fin.ext hueq
      have hqw_fin : ∀ (p₁ p₂ : _),
          (⟨qW'.val + 2 ^ qP'.val * bitsVal tlW, p₁⟩ : Fin (2 ^ tsQBits M)) =
          ⟨qW.val + 2 ^ qP.val * bitsVal (bW :: tlW), p₂⟩ := fun _ _ => Fin.ext hweq
      have hs := ts_seq_emit hstep hsub
      rw [hfl5, hqu_fin _ _, hqw_fin _ _,
        show 1 + tlU.length = (bU :: tlU).length from Nat.add_comm 1 _,
        show preU.length + 1 + tlU.length + 1 = preU.length + (bU :: tlU).length + 1 by simp; omega] at hs
      simpa only [List.nil_append] using hs

private theorem ts_relSweep_blk6 {M : ClockedSpaceTimeTM} {c d : Nat} {x : List Bool} (maxH : Nat)
    (t3 : Nat → Fin 8) (h3p : Nat) (u_bits v_bits w_bits : List Bool)
    (h3m : h3p ≤ maxH) (hBm : u_bits.length + 1 ≤ maxH) :
    ∀ (blkU blkV blkW preU preV preW sufU sufV sufW : List Bool) (fl : TsRelFlags)
      (qU qW : Fin (2 ^ tsQBits M)) (aP : Fin (tsABits M + 1)) (aV aW : Fin (2 ^ tsABits M))
      (hbv : blkV.length = blkU.length) (hbw : blkW.length = blkU.length)
      (hpv : preV.length = preU.length) (hpw : preW.length = preU.length)
      (heqU : u_bits = preU ++ blkU ++ sufU) (heqV : v_bits = preV ++ blkV ++ sufV)
      (heqW : w_bits = preW ++ blkW ++ sufW) (hpre : 1 + 3 * tsWidth c d x.length + tsQBits M ≤ preU.length)
      (hhi : preU.length + blkU.length ≤ tsNodeBits M c d x.length)
      (halen : aP.val + blkU.length = tsABits M) (hav : aV.val < 2 ^ aP.val) (haw : aW.val < 2 ^ aP.val),
      let pos0 := preU.length + 1; let pos1 := preU.length + blkU.length + 1
      let fl' : TsRelFlags := { fl with aU_0 := fl.aU_0 && tsAllFalse blkU }
      let aV_end : Fin (2 ^ tsABits M) :=
        ⟨aV.val + 2 ^ aP.val * bitsVal blkV,
          by have hp : 2 ^ (aP.val + blkU.length) ≤ 2 ^ tsABits M :=
               Nat.pow_le_pow_right (by decide : 1 ≤ 2) halen.le
             have hbv2 := ts_bitsVal_lt_pow blkV; rw [← hbv, Nat.pow_add] at hp
             have h1 : aV.val + 2 ^ aP.val * bitsVal blkV < 2 ^ aP.val * (1 + bitsVal blkV) := by
               rw [Nat.mul_add, Nat.mul_one]; exact Nat.add_lt_add_right hav _
             exact lt_of_lt_of_le h1 (le_trans (Nat.mul_le_mul_left _ (by omega)) hp)⟩
      let aW_end : Fin (2 ^ tsABits M) :=
        ⟨aW.val + 2 ^ aP.val * bitsVal blkW,
          by have hp : 2 ^ (aP.val + blkU.length) ≤ 2 ^ tsABits M :=
               Nat.pow_le_pow_right (by decide : 1 ≤ 2) halen.le
             have hbv2 := ts_bitsVal_lt_pow blkW; rw [← hbw, Nat.pow_add] at hp
             have h1 : aW.val + 2 ^ aP.val * bitsVal blkW < 2 ^ aP.val * (1 + bitsVal blkW) := by
               rw [Nat.mul_add, Nat.mul_one]; exact Nat.add_lt_add_right haw _
             exact lt_of_lt_of_le h1 (le_trans (Nat.mul_le_mul_left _ (by omega)) hp)⟩
      (∀ s ≤ blkU.length, ∀ i, ((tsMT M c d).runSteps x s
          ⟨tsToNat (M := M) (c := c) (d := d)
              (.act (.relSweep false fl ⟨tsQBits M, Nat.lt_succ_self _⟩ aP qU qW aV aW)), 0,
            vec5 pos0 pos0 pos0 h3p pos0,
            vec5 (tsBitsTape u_bits) (tsBitsTape v_bits) (tsBitsTape w_bits) t3
              (tsMapTape M c d x.length)⟩).1.workHeads i ≤ maxH) ∧
        (tsMT M c d).runSteps x blkU.length
          ⟨tsToNat (M := M) (c := c) (d := d)
              (.act (.relSweep false fl ⟨tsQBits M, Nat.lt_succ_self _⟩ aP qU qW aV aW)), 0,
            vec5 pos0 pos0 pos0 h3p pos0,
            vec5 (tsBitsTape u_bits) (tsBitsTape v_bits) (tsBitsTape w_bits) t3
              (tsMapTape M c d x.length)⟩ =
          (⟨tsToNat (M := M) (c := c) (d := d)
              (.act (.relSweep false fl' ⟨tsQBits M, Nat.lt_succ_self _⟩ ⟨tsABits M, Nat.lt_succ_self _⟩
                qU qW aV_end aW_end)), 0,
            vec5 pos1 pos1 pos1 h3p pos1,
            vec5 (tsBitsTape u_bits) (tsBitsTape v_bits) (tsBitsTape w_bits) t3
              (tsMapTape M c d x.length)⟩, []) := by
  intro blkU; induction blkU with
  | nil =>
      intro blkV blkW preU preV preW sufU sufV sufW fl qU qW aP aV aW
        hbv hbw hpv hpw heqU heqV heqW hpre hhi halen hav haw
      cases blkV with | cons _ _ => simp at hbv | nil =>
      cases blkW with | cons _ _ => simp at hbw | nil =>
      have hpl : preU.length ≤ u_bits.length := by have := congrArg List.length heqU; simp at this; omega
      have haP_eq : aP = ⟨tsABits M, Nat.lt_succ_self _⟩ := Fin.ext (by simp at halen; omega)
      subst haP_eq
      simp only [List.length_nil, Nat.add_zero, tsAllFalse, Bool.and_true, bitsVal, Nat.mul_zero]
      exact ⟨fun s hs => by rw [Nat.le_zero.mp hs]; exact vec5_le_of (by omega) (by omega) (by omega) h3m (by omega),
        rfl⟩
  | cons bU tlU ih =>
      intro blkV blkW preU preV preW sufU sufV sufW fl qU qW aP aV aW
        hbv hbw hpv hpw heqU heqV heqW hpre hhi halen hav haw
      cases blkV with | nil => simp at hbv | cons bV tlV =>
      cases blkW with | nil => simp at hbw | cons bW tlW =>
      have hap_lt : aP.val < tsABits M := by simp at halen; omega
      have hstep_v := ts_acc_step_lt bV hav (by simp at halen; omega : aP.val + (tlU.length + 1) ≤ tsABits M)
      have hstep_w := ts_acc_step_lt bW haw (by simp at halen; omega : aP.val + (tlU.length + 1) ≤ tsABits M)
      have hu_at : tsBitsTape u_bits (preU.length + 1) = tsBitSym bU := by
        rw [heqU, List.append_assoc]; exact tsBitsTape_mid preU bU (tlU ++ sufU)
      have hv_at : tsBitsTape v_bits (preU.length + 1) = tsBitSym bV := by
        rw [← hpv, heqV, List.append_assoc]; exact tsBitsTape_mid preV bV (tlV ++ sufV)
      have hw_at : tsBitsTape w_bits (preU.length + 1) = tsBitSym bW := by
        rw [← hpw, heqW, List.append_assoc]; exact tsBitsTape_mid preW bW (tlW ++ sufW)
      have hm_at : tsMapTape M c d x.length (preU.length + 1) = ⟨6, by decide⟩ :=
        tsMapTape_a M c d x.length _ (by omega) (by simp at hhi ⊢; omega)
      have hbeq : ∀ b : Bool, (tsBitSym b == ⟨2, by decide⟩) = b := fun b => by cases b <;> decide
      let fl1 : TsRelFlags := { fl with aU_0 := fl.aU_0 && !bU }
      let aP' : Fin (tsABits M + 1) := ⟨aP.val + 1, by omega⟩
      let aV' : Fin (2 ^ tsABits M) := ⟨aV.val + (if bV then 2 ^ aP.val else 0), hstep_v⟩
      let aW' : Fin (2 ^ tsABits M) := ⟨aW.val + (if bW then 2 ^ aP.val else 0), hstep_w⟩
      have hd : tsDeltaSt M c d (.act (.relSweep false fl ⟨tsQBits M, Nat.lt_succ_self _⟩ aP qU qW aV aW))
          (readInput x 0)
          (vec5 (tsBitsTape u_bits (preU.length + 1)) (tsBitsTape v_bits (preU.length + 1))
            (tsBitsTape w_bits (preU.length + 1)) (t3 h3p) (tsMapTape M c d x.length (preU.length + 1))) =
          (.act (.relSweep false fl1 ⟨tsQBits M, Nat.lt_succ_self _⟩ aP' qU qW aV' aW'), .stay,
            vec5 (tsBitsTape u_bits (preU.length + 1), .right) (tsBitsTape v_bits (preU.length + 1), .right)
              (tsBitsTape w_bits (preU.length + 1), .right) (t3 h3p, .stay)
              (tsMapTape M c d x.length (preU.length + 1), .right), none) := by
        dsimp only [tsDeltaSt, tsDeltaAct]
        simp only [vec5_0, vec5_1, vec5_2, vec5_3, vec5_4, hu_at, hv_at, hw_at, hm_at, hbeq,
          hap_lt, hstep_v, hstep_w, ↓reduceDIte]; rfl
      have hlen_le : preU.length + 2 ≤ u_bits.length + 1 := by
        have := congrArg List.length heqU; simp at this; omega
      have hstep := ts_step_vec5 maxH (preU.length + 1) (preU.length + 1) (preU.length + 1) h3p (preU.length + 1)
        (preU.length + 2) (preU.length + 2) (preU.length + 2) h3p (preU.length + 2)
        (tsBitsTape u_bits) (tsBitsTape v_bits) (tsBitsTape w_bits) t3 (tsMapTape M c d x.length)
        (tsBitsTape u_bits) (tsBitsTape v_bits) (tsBitsTape w_bits) t3 (tsMapTape M c d x.length)
        hd (tsToNat_act_ne12 _) (applyMove_stay_eq x 0) rfl rfl rfl rfl rfl
        (setCell_self _ _) (setCell_self _ _) (setCell_self _ _) (setCell_self _ _) (setCell_self _ _)
        (by omega) (by omega) (by omega) (max_le h3m h3m) (by omega)
      rw [show tsEmit none = [] from rfl] at hstep
      have hav' : aV'.val < 2 ^ aP'.val := by dsimp only [aV', aP']; rw [Nat.pow_succ]; cases bV <;> simp <;> omega
      have haw' : aW'.val < 2 ^ aP'.val := by dsimp only [aW', aP']; rw [Nat.pow_succ]; cases bW <;> simp <;> omega
      have hsub := ih tlV tlW (preU ++ [bU]) (preV ++ [bV]) (preW ++ [bW]) sufU sufV sufW fl1 qU qW aP' aV' aW'
        (by simp at hbv; omega) (by simp at hbw; omega) (by simp [hpv]) (by simp [hpw])
        (by rw [heqU]; simp [List.append_assoc]) (by rw [heqV]; simp [List.append_assoc])
        (by rw [heqW]; simp [List.append_assoc]) (by simp; omega) (by simp at hhi ⊢; omega)
        (by dsimp only [aP']; simp at halen ⊢; omega) hav' haw'
      simp only [List.length_append, List.length_singleton] at hsub
      have hveq : aV'.val + 2 ^ aP'.val * bitsVal tlV = aV.val + 2 ^ aP.val * bitsVal (bV :: tlV) := by
        dsimp only [aV', aP', bitsVal]; rw [Nat.pow_succ]; cases bV <;> simp <;> ring
      have hweq : aW'.val + 2 ^ aP'.val * bitsVal tlW = aW.val + 2 ^ aP.val * bitsVal (bW :: tlW) := by
        dsimp only [aW', aP', bitsVal]; rw [Nat.pow_succ]; cases bW <;> simp <;> ring
      have hfl6 : { fl1 with aU_0 := fl1.aU_0 && tsAllFalse tlU } =
          { fl with aU_0 := fl.aU_0 && tsAllFalse (bU :: tlU) } := by
        cases fl; dsimp only [fl1, tsAllFalse]; simp only [Bool.and_assoc]
      have hav_fin : ∀ (p₁ p₂ : _),
          (⟨aV'.val + 2 ^ aP'.val * bitsVal tlV, p₁⟩ : Fin (2 ^ tsABits M)) =
          ⟨aV.val + 2 ^ aP.val * bitsVal (bV :: tlV), p₂⟩ := fun _ _ => Fin.ext hveq
      have haw_fin : ∀ (p₁ p₂ : _),
          (⟨aW'.val + 2 ^ aP'.val * bitsVal tlW, p₁⟩ : Fin (2 ^ tsABits M)) =
          ⟨aW.val + 2 ^ aP.val * bitsVal (bW :: tlW), p₂⟩ := fun _ _ => Fin.ext hweq
      have hs := ts_seq_emit hstep hsub
      rw [hfl6, hav_fin _ _, haw_fin _ _,
        show 1 + tlU.length = (bU :: tlU).length from Nat.add_comm 1 _,
        show preU.length + 1 + tlU.length + 1 = preU.length + (bU :: tlU).length + 1 by simp; omega] at hs
      simpa only [List.nil_append] using hs

private def tsRelEndFlags (M : ClockedSpaceTimeTM) (W u v w : Nat) : TsRelFlags :=
  let bf0U := tsBitsOfNat W (tsF0 W u); let bf0V := tsBitsOfNat W (tsF0 W v)
  let bf0W := tsBitsOfNat W (tsF0 W w); let bf1U := tsBitsOfNat W (tsF1 W u)
  let bf1V := tsBitsOfNat W (tsF1 W v); let bf1W := tsBitsOfNat W (tsF1 W w)
  let bf2U := tsBitsOfNat W (tsF2 W u); let bf2V := tsBitsOfNat W (tsF2 W v)
  let bf2W := tsBitsOfNat W (tsF2 W w); let bqV := tsBitsOfNat (tsQBits M) (tsQ M W v)
  let baU := tsBitsOfNat (tsABits M) (tsA M W u)
  { kU := tsKind u, kV := tsKind v, kW := tsKind w,
    aU_0 := true && tsAllFalse baU, qV_0 := true && tsAllFalse bqV,
    f0VU := true && tsEqBits bf0V bf0U,
    f0W_succ := (tsSuccFold true true bf0U bf0W).1, f0W_c := (tsSuccFold true true bf0U bf0W).2,
    f0U_allT := true && tsAllTrue bf0U,
    f1V_0 := true && tsAllFalse bf1V, f1W_0 := true && tsAllFalse bf1W,
    f1W_U := true && tsEqBits bf1W bf1U,
    f1W_succ := (tsSuccFold true true bf1U bf1W).1, f1W_c := (tsSuccFold true true bf1U bf1W).2,
    f1U_succ := (tsSuccFold true true bf1W bf1U).1, f1U_c := (tsSuccFold true true bf1W bf1U).2,
    f2U_0 := true && tsAllFalse bf2U, f2W_0 := true && tsAllFalse bf2W,
    f2VU := true && tsEqBits bf2V bf2U, f2WV := true && tsEqBits bf2W bf2V,
    f2WU := true && tsEqBits bf2W bf2U,
    f2W_succ := (tsSuccFold true true bf2U bf2W).1, f2W_c := (tsSuccFold true true bf2U bf2W).2,
    f2U_succ := (tsSuccFold true true bf2W bf2U).1, f2U_c := (tsSuccFold true true bf2W bf2U).2 }

private theorem ts_relPred_eq_tbl (M : ClockedSpaceTimeTM) (c d : Nat) (x : List Bool) (u v w : Nat) :
    let W := tsWidth c d x.length
    let tbl := tsRelEvalTable M (tsRelEndFlags M W u v w) (tsQ M W u) (tsQ M W w) (tsA M W v) (tsA M W w)
    tsRelPred M W x u v w = (decide (tsF1 W u ≤ x.length + 1) && tsTblLookup tbl (readInput x (tsF1 W u))) := by
  intro W tbl
  have hlt : ∀ z, tsF0 W z < 2 ^ W ∧ tsF1 W z < 2 ^ W ∧ tsF2 W z < 2 ^ W ∧
      tsQ M W z < 2 ^ tsQBits M ∧ tsA M W z < 2 ^ tsABits M := fun z =>
    ⟨Nat.mod_lt _ (by positivity), Nat.mod_lt _ (by positivity), Nat.mod_lt _ (by positivity),
     Nat.mod_lt _ (by positivity), Nat.mod_lt _ (by positivity)⟩
  obtain ⟨hf0u, hf1u, hf2u, hqu, hau⟩ := hlt u
  obtain ⟨hf0v, hf1v, hf2v, hqv, hav⟩ := hlt v
  obtain ⟨hf0w, hf1w, hf2w, hqw, haw⟩ := hlt w
  rw [show tbl = tsRelEvalTable M (tsRelEndFlags M W u v w) (tsQ M W u) (tsQ M W w) (tsA M W v) (tsA M W w) from rfl,
    tsTblLookup_eval]
  dsimp only [tsRelPred]
  by_cases hqU : tsQ M W u < M.numStates
  swap
  · simp [hqU]
  by_cases haV : tsA M W v < M.numWorkSym
  swap
  · simp [hqU, haV]
  simp only [hqU, haV, ↓reduceDIte]
  dsimp only [tsRelEndFlags]
  have hbase_eq : (tsKind u && !tsKind v && (true && tsAllFalse (tsBitsOfNat (tsABits M) (tsA M W u))) &&
        (true && tsAllFalse (tsBitsOfNat W (tsF1 W v))) &&
        (true && tsAllFalse (tsBitsOfNat (tsQBits M) (tsQ M W v))) &&
        (true && tsEqBits (tsBitsOfNat W (tsF0 W v)) (tsBitsOfNat W (tsF0 W u))) &&
        ((tsSuccFold true true (tsBitsOfNat W (tsF0 W u)) (tsBitsOfNat W (tsF0 W w))).1 &&
         !(tsSuccFold true true (tsBitsOfNat W (tsF0 W u)) (tsBitsOfNat W (tsF0 W w))).2) &&
        !(true && tsAllTrue (tsBitsOfNat W (tsF0 W u)))) =
      (tsKind u && !tsKind v && (tsA M W u == 0) && (tsF1 W v == 0) && (tsQ M W v == 0) &&
        (tsF0 W v == tsF0 W u) && (tsF0 W w == tsF0 W u + 1) && decide (tsF0 W u < 2 ^ W - 1)) := by
    simp only [Bool.true_and, tsAllFalse_bool hau, tsAllFalse_bool hf1v, tsAllFalse_bool hqv,
      tsEqBits_bool hf0v hf0u, tsSuccFold_eq_comm_spec hf0u hf0w, tsAllTrue_not_lt hf0u, Bool.and_assoc]
  simp only [hbase_eq]
  by_cases hle : tsF1 W u ≤ x.length + 1
  · simp only [hle, decide_true, Bool.and_true, Bool.true_and]
    by_cases hbase : (tsKind u && !tsKind v && (tsA M W u == 0) && (tsF1 W v == 0) && (tsQ M W v == 0) &&
        (tsF0 W v == tsF0 W u) && (tsF0 W w == tsF0 W u + 1) && decide (tsF0 W u < 2 ^ W - 1)) = true
    · simp only [hbase, ↓reduceIte]
      simp only [tsAllFalse_bool hf1w, tsAllFalse_bool hf2u, tsAllFalse_bool hf2w,
        tsEqBits_bool hf1w hf1u, tsEqBits_bool hf2v hf2u, tsEqBits_bool hf2w hf2v, tsEqBits_bool hf2w hf2u,
        tsSuccFold_eq_comm_spec hf1u hf1w, tsSuccFold_eq_comm_spec hf1w hf1u,
        tsSuccFold_eq_comm_spec hf2u hf2w, tsSuccFold_eq_comm_spec hf2w hf2u]
      cases hH : M.haltedState ⟨tsQ M W u, hqU⟩
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hright_eq : (readInput x (tsF1 W u) == .rightEnd) = decide (tsF1 W u = x.length + 1) := by
          by_cases htop : tsF1 W u = x.length + 1
          · rw [htop, readInput_succ_rightEnd le_rfl]; simp
          · cases hz : tsF1 W u with
            | zero => simp [readInput]
            | succ k =>
                rw [readInput_succ_bit (by omega)]
                simp only [show k + 1 ≠ x.length + 1 by omega, decide_false]
                cases x[k] <;> rfl
        have hleft_eq : (readInput x (tsF1 W u) == .leftEnd) = decide (tsF1 W u = 0) := by
          cases hz : tsF1 W u with
          | zero => simp [readInput]
          | succ k => rw [beq_false_of_ne (readInput_left_ne (x := x) (Nat.succ_pos k))]; simp
        have hmv1 : ∀ m : HeadMove, (match m with
            | .stay => tsF1 W w == tsF1 W u
            | .right => if readInput x (tsF1 W u) == .rightEnd then tsF1 W w == tsF1 W u
                        else tsF1 W w == tsF1 W u + 1
            | .left => if readInput x (tsF1 W u) == .leftEnd then tsF1 W w == 0
                       else tsF1 W u == tsF1 W w + 1) =
            (tsF1 W w == applyMove x.length (tsF1 W u) m) := by
          intro m; cases m
          · rw [hleft_eq]; dsimp only [applyMove]
            cases hz : tsF1 W u with
            | zero => simp
            | succ k =>
                simp only [Nat.succ_ne_zero, decide_false, Bool.false_eq_true, ↓reduceIte,
                  Nat.add_sub_cancel]
                apply Bool.eq_iff_iff.mpr; simp only [beq_iff_eq]; omega
          · rfl
          · rw [hright_eq]; dsimp only [applyMove]
            by_cases htop : tsF1 W u = x.length + 1
            · simp [htop]
            · simp [htop, show tsF1 W u < x.length + 1 by omega]
        have hmv2 : ∀ m : HeadMove, (match m with
            | .stay => tsF2 W w == tsF2 W u
            | .right => tsF2 W w == tsF2 W u + 1
            | .left => if tsF2 W u == 0 then tsF2 W w == 0 else tsF2 W u == tsF2 W w + 1) =
            (tsF2 W w == applyWorkMove (tsF2 W u) m) := by
          intro m; cases m
          · dsimp only [applyWorkMove]
            cases hz : tsF2 W u with
            | zero => simp
            | succ k =>
                rw [beq_false_of_ne (Nat.succ_ne_zero k)]
                simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_sub_cancel]
                apply Bool.eq_iff_iff.mpr; simp only [beq_iff_eq]; omega
          · rfl
          · rfl
        cases tsKind w
        · simp [Bool.and_assoc]
        · have h1r := hmv1 .right; have h1l := hmv1 .left; have h2l := hmv2 .left
          dsimp only at h1r h1l h2l
          cases (M.delta ⟨tsQ M W u, hqU⟩ (readInput x (tsF1 W u)) ⟨tsA M W v, haV⟩).2.1 <;>
            cases (M.delta ⟨tsQ M W u, hqU⟩ (readInput x (tsF1 W u)) ⟨tsA M W v, haV⟩).2.2.2 <;>
            · try rw [h1r]
              try rw [h1l]
              try rw [h2l]
              try dsimp only [applyMove, applyWorkMove]
              try simp [Bool.and_assoc]
      · cases tsKind w <;> simp [Bool.and_assoc]
    · simp only [hbase, Bool.false_eq_true, ↓reduceIte]
  · simp [hle]

private def tsRelFl4 (W u v w : Nat) : TsRelFlags :=
  let bf0U := tsBitsOfNat W (tsF0 W u); let bf0V := tsBitsOfNat W (tsF0 W v); let bf0W := tsBitsOfNat W (tsF0 W w)
  let bf1U := tsBitsOfNat W (tsF1 W u); let bf1V := tsBitsOfNat W (tsF1 W v); let bf1W := tsBitsOfNat W (tsF1 W w)
  let bf2U := tsBitsOfNat W (tsF2 W u); let bf2V := tsBitsOfNat W (tsF2 W v); let bf2W := tsBitsOfNat W (tsF2 W w)
  { kU := tsKind u, kV := tsKind v, kW := tsKind w,
    f0VU := true && tsEqBits bf0V bf0U,
    f0W_succ := (tsSuccFold true true bf0U bf0W).1, f0W_c := (tsSuccFold true true bf0U bf0W).2,
    f0U_allT := true && tsAllTrue bf0U,
    f1V_0 := true && tsAllFalse bf1V, f1W_0 := true && tsAllFalse bf1W,
    f1W_U := true && tsEqBits bf1W bf1U,
    f1W_succ := (tsSuccFold true true bf1U bf1W).1, f1W_c := (tsSuccFold true true bf1U bf1W).2,
    f1U_succ := (tsSuccFold true true bf1W bf1U).1, f1U_c := (tsSuccFold true true bf1W bf1U).2,
    f2U_0 := true && tsAllFalse bf2U, f2W_0 := true && tsAllFalse bf2W,
    f2VU := true && tsEqBits bf2V bf2U, f2WV := true && tsEqBits bf2W bf2V,
    f2WU := true && tsEqBits bf2W bf2U,
    f2W_succ := (tsSuccFold true true bf2U bf2W).1, f2W_c := (tsSuccFold true true bf2U bf2W).2,
    f2U_succ := (tsSuccFold true true bf2W bf2U).1, f2U_c := (tsSuccFold true true bf2W bf2U).2 }

private theorem ts_relSweep_14_sim (M : ClockedSpaceTimeTM) (c d : Nat) (x : List Bool) (maxH : Nat)
    (u v w : Nat) (hu : u < tsNumNodes M c d x.length) (hv : v < tsNumNodes M c d x.length)
    (hw : w < tsNumNodes M c d x.length) (hm : tsNodeBits M c d x.length + 1 ≤ maxH) (h1m : 1 ≤ maxH) :
    let B := tsNodeBits M c d x.length; let W := tsWidth c d x.length
    let p4 := 1 + 3 * W + 1
    let bu := tsBitsOfNat B u; let bv := tsBitsOfNat B v; let bw := tsBitsOfNat B w
    ∃ t : Nat,
      (∀ s ≤ t, ∀ i, ((tsMT M c d).runSteps x s
          ⟨tsToNat (M := M) (c := c) (d := d) (.act (.relSweep true {} 0 0 0 0 0 0)), 0,
            vec5 1 1 1 1 1, vec5 (tsBitsTape bu) (tsBitsTape bv) (tsBitsTape bw) (fun _ => 0)
              (tsMapTape M c d x.length)⟩).1.workHeads i ≤ maxH) ∧
        (tsMT M c d).runSteps x t
          ⟨tsToNat (M := M) (c := c) (d := d) (.act (.relSweep true {} 0 0 0 0 0 0)), 0,
            vec5 1 1 1 1 1, vec5 (tsBitsTape bu) (tsBitsTape bv) (tsBitsTape bw) (fun _ => 0)
              (tsMapTape M c d x.length)⟩ =
          (⟨tsToNat (M := M) (c := c) (d := d) (.act (.relSweep false (tsRelFl4 W u v w) 0 0 0 0 0 0)), 0,
            vec5 p4 p4 p4 (1 + W) p4,
            vec5 (tsBitsTape bu) (tsBitsTape bv) (tsBitsTape bw)
              (tsBitsTape (tsBitsOfNat W (tsF1 W u))) (tsMapTape M c d x.length)⟩, []) := by
  intro B W p4 bu bv bw
  have hB_eq : B = 1 + 3 * W + tsQBits M + tsABits M := rfl
  have hW_pos : 1 ≤ W := by have := (ts_width_bounds c d x.length).1; dsimp only [W]; omega
  have h2m : 2 ≤ maxH := by dsimp only [B] at hB_eq; omega
  have hWm : 1 + W ≤ maxH := by dsimp only [B] at hB_eq; omega
  have hBm : bu.length + 1 ≤ maxH := by simp [bu, tsBitsOfNat_length, B, hm]
  have hlv : bv.length = bu.length := by simp [bu, bv, tsBitsOfNat_length]
  have hlw : bw.length = bu.length := by simp [bu, bw, tsBitsOfNat_length]
  have hnu := tsBitsOfNat_node M c d x.length u hu
  have hnv := tsBitsOfNat_node M c d x.length v hv
  have hnw := tsBitsOfNat_node M c d x.length w hw
  set kU := tsKind u; set kV := tsKind v; set kW := tsKind w
  set bf0U := tsBitsOfNat W (tsF0 W u); set bf0V := tsBitsOfNat W (tsF0 W v); set bf0W := tsBitsOfNat W (tsF0 W w)
  set bf1U := tsBitsOfNat W (tsF1 W u); set bf1V := tsBitsOfNat W (tsF1 W v); set bf1W := tsBitsOfNat W (tsF1 W w)
  set bf2U := tsBitsOfNat W (tsF2 W u); set bf2V := tsBitsOfNat W (tsF2 W v); set bf2W := tsBitsOfNat W (tsF2 W w)
  set bqU := tsBitsOfNat (tsQBits M) (tsQ M W u); set bqV := tsBitsOfNat (tsQBits M) (tsQ M W v)
  set bqW := tsBitsOfNat (tsQBits M) (tsQ M W w); set baU := tsBitsOfNat (tsABits M) (tsA M W u)
  set baV := tsBitsOfNat (tsABits M) (tsA M W v); set baW := tsBitsOfNat (tsABits M) (tsA M W w)
  have hlW : ∀ a, (tsBitsOfNat W a).length = W := fun _ => tsBitsOfNat_length _ _
  have hl0u : bf0U.length = W := hlW _; have hl0v : bf0V.length = W := hlW _; have hl0w : bf0W.length = W := hlW _
  have hl1u : bf1U.length = W := hlW _; have hl1v : bf1V.length = W := hlW _; have hl1w : bf1W.length = W := hlW _
  have hl2u : bf2U.length = W := hlW _; have hl2v : bf2V.length = W := hlW _; have hl2w : bf2W.length = W := hlW _
  have h1u : tsBitsTape bu 1 = tsBitSym kU := by
    change tsBitsTape (tsBitsOfNat B u) (0 + 1) = _; rw [hnu, List.cons_append]; simp [tsBitsTape]
  have h1v : tsBitsTape bv 1 = tsBitSym kV := by
    change tsBitsTape (tsBitsOfNat B v) (0 + 1) = _; rw [hnv, List.cons_append]; simp [tsBitsTape]
  have h1w : tsBitsTape bw 1 = tsBitSym kW := by
    change tsBitsTape (tsBitsOfNat B w) (0 + 1) = _; rw [hnw, List.cons_append]; simp [tsBitsTape]
  have hbeq : ∀ b : Bool, (tsBitSym b == ⟨2, by decide⟩) = b := fun b => by cases b <;> decide
  have hd_hdr : tsDeltaSt M c d (.act (.relSweep true {} 0 0 0 0 0 0)) (readInput x 0)
      (vec5 (tsBitsTape bu 1) (tsBitsTape bv 1) (tsBitsTape bw 1) 0 (tsMapTape M c d x.length 1)) =
      (.act (.relSweep false { kU := kU, kV := kV, kW := kW } 0 0 0 0 0 0), .stay,
        vec5 (tsBitsTape bu 1, .right) (tsBitsTape bv 1, .right) (tsBitsTape bw 1, .right)
          ((⟨0, by decide⟩ : Fin 8), .stay) (tsMapTape M c d x.length 1, .right), none) := by
    dsimp only [tsDeltaSt, tsDeltaAct]; simp only [vec5_0, vec5_1, vec5_2, h1u, h1v, h1w, hbeq, ↓reduceIte]; rfl
  have hs_hdr := ts_step_vec5 maxH 1 1 1 1 1 2 2 2 1 2
    (tsBitsTape bu) (tsBitsTape bv) (tsBitsTape bw) (fun _ => 0) (tsMapTape M c d x.length)
    (tsBitsTape bu) (tsBitsTape bv) (tsBitsTape bw) (fun _ => 0) (tsMapTape M c d x.length)
    hd_hdr (tsToNat_act_ne12 _) (applyMove_stay_eq x 0) rfl rfl rfl rfl rfl
    (setCell_self _ _) (setCell_self _ _) (setCell_self _ _) (setCell_self _ _) (setCell_self _ _)
    (max_le h1m h2m) (max_le h1m h2m) (max_le h1m h2m) h1m (max_le h1m h2m)
  rw [show tsEmit none = [] from rfl] at hs_hdr
  have hbu_eq : bu = [kU] ++ bf0U ++ bf1U ++ bf2U ++ bqU ++ baU := hnu
  have hbv_eq : bv = [kV] ++ bf0V ++ bf1V ++ bf2V ++ bqV ++ baV := hnv
  have hbw_eq : bw = [kW] ++ bf0W ++ bf1W ++ bf2W ++ bqW ++ baW := hnw
  let fl1 : TsRelFlags := { kU := kU, kV := kV, kW := kW }
  let fl2 : TsRelFlags := { fl1 with
    f0VU := fl1.f0VU && tsEqBits bf0V bf0U,
    f0W_succ := (tsSuccFold fl1.f0W_succ fl1.f0W_c bf0U bf0W).1,
    f0W_c := (tsSuccFold fl1.f0W_succ fl1.f0W_c bf0U bf0W).2,
    f0U_allT := fl1.f0U_allT && tsAllTrue bf0U }
  let fl3 : TsRelFlags := { fl2 with
    f1V_0 := fl2.f1V_0 && tsAllFalse bf1V, f1W_0 := fl2.f1W_0 && tsAllFalse bf1W,
    f1W_U := fl2.f1W_U && tsEqBits bf1W bf1U,
    f1W_succ := (tsSuccFold fl2.f1W_succ fl2.f1W_c bf1U bf1W).1,
    f1W_c := (tsSuccFold fl2.f1W_succ fl2.f1W_c bf1U bf1W).2,
    f1U_succ := (tsSuccFold fl2.f1U_succ fl2.f1U_c bf1W bf1U).1,
    f1U_c := (tsSuccFold fl2.f1U_succ fl2.f1U_c bf1W bf1U).2 }
  have hb2 := ts_relSweep_blk2 (M := M) (c := c) (d := d) (x := x) maxH (fun _ => 0) bu bv bw h1m hBm hlv hlw
    bf0U bf0V bf0W [kU] [kV] [kW] (bf1U ++ bf2U ++ bqU ++ baU) (bf1V ++ bf2V ++ bqV ++ baV)
    (bf1W ++ bf2W ++ bqW ++ baW) fl1
    (by simp [hl0v, hl0u]) (by simp [hl0w, hl0u]) rfl rfl (by rw [hbu_eq]; simp only [List.append_assoc])
    (by rw [hbv_eq]; simp only [List.append_assoc]) (by rw [hbw_eq]; simp only [List.append_assoc])
    (by simp) (by simp [hl0u, W])
  have hb3 := ts_relSweep_blk3 (M := M) (c := c) (d := d) (x := x) maxH bu bv bw hBm
    bf1U bf1V bf1W ([kU] ++ bf0U) ([kV] ++ bf0V) ([kW] ++ bf0W)
    (bf2U ++ bqU ++ baU) (bf2V ++ bqV ++ baV) (bf2W ++ bqW ++ baW) [] fl2
    (by simp [hl1v, hl1u]) (by simp [hl1w, hl1u]) (by simp [hl0v, hl0u]) (by simp [hl0w, hl0u])
    (by rw [hbu_eq]; simp only [List.append_assoc]) (by rw [hbv_eq]; simp only [List.append_assoc])
    (by rw [hbw_eq]; simp only [List.append_assoc]) (by simp [hl0u, W]; omega)
    (by simp [hl0u, hl1u, W]; omega) (by simp [hl1u, W])
  have hb4 := ts_relSweep_blk4 (M := M) (c := c) (d := d) (x := x) maxH (tsBitsTape bf1U) (W + 1) bu bv bw
    (by omega) hBm bf2U bf2V bf2W ([kU] ++ bf0U ++ bf1U) ([kV] ++ bf0V ++ bf1V) ([kW] ++ bf0W ++ bf1W)
    (bqU ++ baU) (bqV ++ baV) (bqW ++ baW) fl3 (by simp [hl2v, hl2u]) (by simp [hl2w, hl2u])
    (by simp [hl0v, hl1v, hl0u, hl1u]) (by simp [hl0w, hl1w, hl0u, hl1u])
    (by rw [hbu_eq]; simp only [List.append_assoc]) (by rw [hbv_eq]; simp only [List.append_assoc])
    (by rw [hbw_eq]; simp only [List.append_assoc]) (by simp [hl0u, hl1u, W]; omega)
    (by simp [hl0u, hl1u, hl2u, W]; omega)
  simp only [List.length_nil, Nat.zero_add, List.nil_append, List.length_append, List.length_singleton,
    hl0u, hl1u, hl2u, Nat.add_assoc, show (1 : Nat) + 1 = 2 from rfl] at hb2 hb3 hb4
  have hp4_eq : 1 + (W + (W + (W + 1))) = p4 := by dsimp only [p4]; omega
  have hfl4 : { fl3 with
    f2U_0 := fl3.f2U_0 && tsAllFalse bf2U, f2W_0 := fl3.f2W_0 && tsAllFalse bf2W,
    f2VU := fl3.f2VU && tsEqBits bf2V bf2U, f2WV := fl3.f2WV && tsEqBits bf2W bf2V,
    f2WU := fl3.f2WU && tsEqBits bf2W bf2U,
    f2W_succ := (tsSuccFold fl3.f2W_succ fl3.f2W_c bf2U bf2W).1,
    f2W_c := (tsSuccFold fl3.f2W_succ fl3.f2W_c bf2U bf2W).2,
    f2U_succ := (tsSuccFold fl3.f2U_succ fl3.f2U_c bf2W bf2U).1,
    f2U_c := (tsSuccFold fl3.f2U_succ fl3.f2U_c bf2W bf2U).2 } = tsRelFl4 W u v w := rfl
  rw [hp4_eq, hfl4] at hb4
  have hz3 : (fun _ => (0 : Fin 8)) = tsBitsTape [] := by funext j; cases j <;> rfl
  have s0 := ts_seq_emit hs_hdr hb2
  rw [hz3] at s0
  have s1 := ts_seq_emit s0 hb3
  have s2 := ts_seq_emit s1 hb4
  rw [← hz3, show W + 1 = 1 + W from Nat.add_comm W 1] at s2
  exact ⟨_, s2.1, by simpa only [List.nil_append] using s2.2⟩

private theorem tsMapTape_end (M : ClockedSpaceTimeTM) (c d n : Nat) :
    tsMapTape M c d n (tsNodeBits M c d n + 1) = ⟨0, by decide⟩ := by
  have hbW := (ts_width_bounds c d n).1
  dsimp only [tsMapTape, tsNodeBits]
  simp only [show ¬ (1 + 3 * tsWidth c d n + tsQBits M + tsABits M + 1 = 0) by omega,
    show ¬ (1 + 3 * tsWidth c d n + tsQBits M + tsABits M + 1 = 1) by omega,
    show ¬ (1 + 3 * tsWidth c d n + tsQBits M + tsABits M + 1 ≤ 1 + tsWidth c d n) by omega,
    show ¬ (1 + 3 * tsWidth c d n + tsQBits M + tsABits M + 1 ≤ 1 + 2 * tsWidth c d n) by omega,
    show ¬ (1 + 3 * tsWidth c d n + tsQBits M + tsABits M + 1 ≤ 1 + 3 * tsWidth c d n) by omega,
    show ¬ (1 + 3 * tsWidth c d n + tsQBits M + tsABits M + 1 ≤ 1 + 3 * tsWidth c d n + tsQBits M) by omega,
    show ¬ (1 + 3 * tsWidth c d n + tsQBits M + tsABits M + 1 ≤
      1 + 3 * tsWidth c d n + tsQBits M + tsABits M) by omega, ↓reduceIte]

private theorem tsDeltaSt_relSweep_end (M : ClockedSpaceTimeTM) (c d : Nat) (fl : TsRelFlags)
    (qU qW : Fin (2 ^ tsQBits M)) (aV aW : Fin (2 ^ tsABits M)) (inS : TapeSym)
    (s0 s1 s2 s3 s4 : Fin 8) (hs4 : s4 = ⟨0, by decide⟩) :
    tsDeltaSt M c d (.act (.relSweep false fl ⟨tsQBits M, Nat.lt_succ_self _⟩
        ⟨tsABits M, Nat.lt_succ_self _⟩ qU qW aV aW))
      inS (vec5 s0 s1 s2 s3 s4) =
      (.act (.relRew5 (tsRelEvalTable M fl qU.val qW.val aV.val aW.val)), .stay,
        vec5 (s0, .left) (s1, .left) (s2, .left) (s3, .left) (s4, .left), none) := by
  dsimp only [tsDeltaSt, tsDeltaAct]; simp only [vec5_4, hs4]; rfl

private theorem ts_relRew5_sim (M : ClockedSpaceTimeTM) (c d : Nat) (x : List Bool) (maxH : Nat)
    (tbl : Fin 16) (bu bv bw bf1U : List Bool)
    (hm : tsNodeBits M c d x.length + 1 ≤ maxH)
    (hBu : bu.length = tsNodeBits M c d x.length) (hBv : bv.length = tsNodeBits M c d x.length)
    (hBw : bw.length = tsNodeBits M c d x.length) (hBf1 : bf1U.length = tsWidth c d x.length) :
    let B := tsNodeBits M c d x.length; let W := tsWidth c d x.length
    ∃ t : Nat,
      (∀ s ≤ t, ∀ i, ((tsMT M c d).runSteps x s
          ⟨tsToNat (M := M) (c := c) (d := d) (.act (.relRew5 tbl)), 0,
            vec5 B B B W B,
            vec5 (tsBitsTape bu) (tsBitsTape bv) (tsBitsTape bw) (tsBitsTape bf1U)
              (tsMapTape M c d x.length)⟩).1.workHeads i ≤ maxH) ∧
        (tsMT M c d).runSteps x t
          ⟨tsToNat (M := M) (c := c) (d := d) (.act (.relRew5 tbl)), 0,
            vec5 B B B W B,
            vec5 (tsBitsTape bu) (tsBitsTape bv) (tsBitsTape bw) (tsBitsTape bf1U)
              (tsMapTape M c d x.length)⟩ =
          (⟨tsToNat (M := M) (c := c) (d := d) (.act (.relDec 0 tbl)), 0, vec5 1 1 1 1 1,
            vec5 (tsBitsTape bu) (tsBitsTape bv) (tsBitsTape bw) (tsBitsTape bf1U)
              (tsMapTape M c d x.length)⟩, []) := by
  intro B W
  have hB_eq : B = 1 + 3 * W + tsQBits M + tsABits M := rfl
  have hW_pos : 1 ≤ W := by have := (ts_width_bounds c d x.length).1; dsimp only [W]; omega
  have hrew := ts_loop_silent (M := M) (c := c) (d := d) (x := x) (maxH := maxH)
    (fun j => ⟨tsToNat (M := M) (c := c) (d := d) (.act (.relRew5 tbl)), 0,
      vec5 (B - j) (B - j) (B - j) (W - j) (B - j),
      vec5 (tsBitsTape bu) (tsBitsTape bv) (tsBitsTape bw) (tsBitsTape bf1U)
        (tsMapTape M c d x.length)⟩)
    B (vec5_le_of (by omega) (by omega) (by omega) (by omega) (by omega))
    (fun j hj => by
      have hu0 : tsBitsTape bu (B - j) ≠ ⟨0, by decide⟩ :=
        tsBitsTape_ne_zero (by omega) (by rw [hBu]; omega)
      have hv0 : tsBitsTape bv (B - j) ≠ ⟨0, by decide⟩ :=
        tsBitsTape_ne_zero (by omega) (by rw [hBv]; omega)
      have hw0 : tsBitsTape bw (B - j) ≠ ⟨0, by decide⟩ :=
        tsBitsTape_ne_zero (by omega) (by rw [hBw]; omega)
      have hm0 : tsMapTape M c d x.length (B - j) ≠ ⟨0, by decide⟩ :=
        tsMapTape_ne_zero M c d x.length (B - j) (by omega) (by omega)
      have hdr : tsDeltaSt M c d (.act (.relRew5 tbl)) (readInput x 0)
          (vec5 (tsBitsTape bu (B - j)) (tsBitsTape bv (B - j)) (tsBitsTape bw (B - j))
            (tsBitsTape bf1U (W - j)) (tsMapTape M c d x.length (B - j))) =
          (.act (.relRew5 tbl), .stay,
            vec5 (tsBitsTape bu (B - j), .left) (tsBitsTape bv (B - j), .left)
              (tsBitsTape bw (B - j), .left)
              (tsBitsTape bf1U (W - j),
                if tsBitsTape bf1U (W - j) == ⟨0, by decide⟩ then .stay else .left)
              (tsMapTape M c d x.length (B - j), .left), none) := by
        dsimp only [tsDeltaSt, tsDeltaAct]
        simp only [vec5_0, vec5_1, vec5_2, vec5_3, vec5_4, beq_eq_false_iff_ne.mpr hu0,
          beq_eq_false_iff_ne.mpr hv0, beq_eq_false_iff_ne.mpr hw0, beq_eq_false_iff_ne.mpr hm0,
          Bool.false_and, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
        exact Prod.ext rfl (Prod.ext rfl (Prod.ext (vec5_ext rfl rfl rfl rfl rfl) rfl))
      have hmvB : applyWorkMove (B - j) .left = B - (j + 1) := by
        rw [show B - j = (B - (j + 1)) + 1 by omega]; rfl
      have hmv3 : applyWorkMove (W - j)
          (if tsBitsTape bf1U (W - j) == ⟨0, by decide⟩ then .stay else .left) = W - (j + 1) := by
        by_cases hw3 : j < W
        · have hne3 : tsBitsTape bf1U (W - j) ≠ ⟨0, by decide⟩ :=
            tsBitsTape_ne_zero (by omega) (by rw [hBf1]; omega)
          simp only [beq_eq_false_iff_ne.mpr hne3, Bool.false_eq_true, ↓reduceIte]
          rw [show W - j = (W - (j + 1)) + 1 by omega]; rfl
        · have hwz : W - j = 0 := by omega
          have hwz1 : W - (j + 1) = 0 := by omega
          rw [hwz, hwz1]; rfl
      exact ts_step_vec5 maxH (B - j) (B - j) (B - j) (W - j) (B - j)
        (B - (j + 1)) (B - (j + 1)) (B - (j + 1)) (W - (j + 1)) (B - (j + 1))
        (tsBitsTape bu) (tsBitsTape bv) (tsBitsTape bw) (tsBitsTape bf1U) (tsMapTape M c d x.length)
        (tsBitsTape bu) (tsBitsTape bv) (tsBitsTape bw) (tsBitsTape bf1U) (tsMapTape M c d x.length)
        hdr (tsToNat_act_ne12 _) (applyMove_stay_eq x 0) hmvB hmvB hmvB hmv3 hmvB
        (setCell_self _ _) (setCell_self _ _) (setCell_self _ _) (setCell_self _ _) (setCell_self _ _)
        (by omega) (by omega) (by omega) (by omega) (by omega))
  simp only [Nat.sub_zero, Nat.sub_self, show W - B = 0 by dsimp only [B] at hB_eq; omega] at hrew
  have hd_rew0 : tsDeltaSt M c d (.act (.relRew5 tbl)) (readInput x 0)
      (vec5 (tsBitsTape bu 0) (tsBitsTape bv 0) (tsBitsTape bw 0)
        (tsBitsTape bf1U 0) (tsMapTape M c d x.length 0)) =
      (.act (.relDec 0 tbl), .stay,
        vec5 (tsBitsTape bu 0, .right) (tsBitsTape bv 0, .right) (tsBitsTape bw 0, .right)
          (tsBitsTape bf1U 0, .right) (tsMapTape M c d x.length 0, .right), none) := rfl
  have hs_rew0 := ts_step_vec5 maxH 0 0 0 0 0 1 1 1 1 1
    (tsBitsTape bu) (tsBitsTape bv) (tsBitsTape bw) (tsBitsTape bf1U) (tsMapTape M c d x.length)
    (tsBitsTape bu) (tsBitsTape bv) (tsBitsTape bw) (tsBitsTape bf1U) (tsMapTape M c d x.length)
    hd_rew0 (tsToNat_act_ne12 _) (applyMove_stay_eq x 0) rfl rfl rfl rfl rfl
    (setCell_self _ _) (setCell_self _ _) (setCell_self _ _) (setCell_self _ _) (setCell_self _ _)
    (by omega) (by omega) (by omega) (by omega) (by omega)
  rw [show tsEmit none = [] from rfl] at hs_rew0
  have hall := ts_seq_emit hrew hs_rew0
  exact ⟨_, hall.1, by simpa only [List.nil_append] using hall.2⟩

private theorem ts_relSweep_56_sim (M : ClockedSpaceTimeTM) (c d : Nat) (x : List Bool) (maxH : Nat)
    (u v w : Nat) (hu : u < tsNumNodes M c d x.length) (hv : v < tsNumNodes M c d x.length)
    (hw : w < tsNumNodes M c d x.length) (hm : tsNodeBits M c d x.length + 1 ≤ maxH) :
    let B := tsNodeBits M c d x.length; let W := tsWidth c d x.length
    let p4 := 1 + 3 * W + 1
    let tbl := tsRelEvalTable M (tsRelEndFlags M W u v w) (tsQ M W u) (tsQ M W w) (tsA M W v) (tsA M W w)
    let bu := tsBitsOfNat B u; let bv := tsBitsOfNat B v; let bw := tsBitsOfNat B w
    ∃ t : Nat,
      (∀ s ≤ t, ∀ i, ((tsMT M c d).runSteps x s
          ⟨tsToNat (M := M) (c := c) (d := d) (.act (.relSweep false (tsRelFl4 W u v w) 0 0 0 0 0 0)), 0,
            vec5 p4 p4 p4 (1 + W) p4,
            vec5 (tsBitsTape bu) (tsBitsTape bv) (tsBitsTape bw)
              (tsBitsTape (tsBitsOfNat W (tsF1 W u))) (tsMapTape M c d x.length)⟩).1.workHeads i ≤
            maxH) ∧
        (tsMT M c d).runSteps x t
          ⟨tsToNat (M := M) (c := c) (d := d) (.act (.relSweep false (tsRelFl4 W u v w) 0 0 0 0 0 0)), 0,
            vec5 p4 p4 p4 (1 + W) p4,
            vec5 (tsBitsTape bu) (tsBitsTape bv) (tsBitsTape bw)
              (tsBitsTape (tsBitsOfNat W (tsF1 W u))) (tsMapTape M c d x.length)⟩ =
          (⟨tsToNat (M := M) (c := c) (d := d) (.act (.relRew5 tbl)), 0, vec5 B B B W B,
            vec5 (tsBitsTape bu) (tsBitsTape bv) (tsBitsTape bw)
              (tsBitsTape (tsBitsOfNat W (tsF1 W u))) (tsMapTape M c d x.length)⟩, []) := by
  intro B W p4 tbl bu bv bw
  have hB_eq : B = 1 + 3 * W + tsQBits M + tsABits M := rfl
  have hW_pos : 1 ≤ W := by have := (ts_width_bounds c d x.length).1; dsimp only [W]; omega
  have hWm : 1 + W ≤ maxH := by dsimp only [B] at hB_eq; omega
  have hBm : bu.length + 1 ≤ maxH := by simp [bu, tsBitsOfNat_length, B, hm]
  have hnu := tsBitsOfNat_node M c d x.length u hu
  have hnv := tsBitsOfNat_node M c d x.length v hv
  have hnw := tsBitsOfNat_node M c d x.length w hw
  set kU := tsKind u; set kV := tsKind v; set kW := tsKind w
  set bf0U := tsBitsOfNat W (tsF0 W u); set bf0V := tsBitsOfNat W (tsF0 W v); set bf0W := tsBitsOfNat W (tsF0 W w)
  set bf1U := tsBitsOfNat W (tsF1 W u); set bf1V := tsBitsOfNat W (tsF1 W v); set bf1W := tsBitsOfNat W (tsF1 W w)
  set bf2U := tsBitsOfNat W (tsF2 W u); set bf2V := tsBitsOfNat W (tsF2 W v); set bf2W := tsBitsOfNat W (tsF2 W w)
  set bqU := tsBitsOfNat (tsQBits M) (tsQ M W u); set bqV := tsBitsOfNat (tsQBits M) (tsQ M W v)
  set bqW := tsBitsOfNat (tsQBits M) (tsQ M W w); set baU := tsBitsOfNat (tsABits M) (tsA M W u)
  set baV := tsBitsOfNat (tsABits M) (tsA M W v); set baW := tsBitsOfNat (tsABits M) (tsA M W w)
  have hlW : ∀ a, (tsBitsOfNat W a).length = W := fun _ => tsBitsOfNat_length _ _
  have hlQ : ∀ a, (tsBitsOfNat (tsQBits M) a).length = tsQBits M := fun _ => tsBitsOfNat_length _ _
  have hlA : ∀ a, (tsBitsOfNat (tsABits M) a).length = tsABits M := fun _ => tsBitsOfNat_length _ _
  have hl0u : bf0U.length = W := hlW _; have hl0v : bf0V.length = W := hlW _; have hl0w : bf0W.length = W := hlW _
  have hl1u : bf1U.length = W := hlW _; have hl1v : bf1V.length = W := hlW _; have hl1w : bf1W.length = W := hlW _
  have hl2u : bf2U.length = W := hlW _; have hl2v : bf2V.length = W := hlW _; have hl2w : bf2W.length = W := hlW _
  have hlqu : bqU.length = tsQBits M := hlQ _; have hlqv : bqV.length = tsQBits M := hlQ _
  have hlqw : bqW.length = tsQBits M := hlQ _; have hlau : baU.length = tsABits M := hlA _
  have hlav : baV.length = tsABits M := hlA _; have hlaw : baW.length = tsABits M := hlA _
  have hbu_eq : bu = [kU] ++ bf0U ++ bf1U ++ bf2U ++ bqU ++ baU := hnu
  have hbv_eq : bv = [kV] ++ bf0V ++ bf1V ++ bf2V ++ bqV ++ baV := hnv
  have hbw_eq : bw = [kW] ++ bf0W ++ bf1W ++ bf2W ++ bqW ++ baW := hnw
  set fl4 := tsRelFl4 W u v w
  let fl5 : TsRelFlags := { fl4 with qV_0 := fl4.qV_0 && tsAllFalse bqV }
  have hb5 := ts_relSweep_blk5 (M := M) (c := c) (d := d) (x := x) maxH (tsBitsTape bf1U) (1 + W) bu bv bw
    hWm hBm bqU bqV bqW ([kU] ++ bf0U ++ bf1U ++ bf2U) ([kV] ++ bf0V ++ bf1V ++ bf2V)
    ([kW] ++ bf0W ++ bf1W ++ bf2W) baU baV baW fl4 0 0 0
    (by simp [hlqv, hlqu]) (by simp [hlqw, hlqu])
    (by simp [hl0v, hl1v, hl2v, hl0u, hl1u, hl2u]) (by simp [hl0w, hl1w, hl2w, hl0u, hl1u, hl2u])
    (by rw [hbu_eq]) (by rw [hbv_eq]) (by rw [hbw_eq])
    (by simp [hl0u, hl1u, hl2u, W]; omega) (by simp [hl0u, hl1u, hl2u, hlqu, W]; omega)
    (by simp [hlqu]) (by simp) (by simp)
  have hqu_lt : tsQ M W u < 2 ^ tsQBits M := Nat.mod_lt _ (by positivity)
  have hqw_lt : tsQ M W w < 2 ^ tsQBits M := Nat.mod_lt _ (by positivity)
  have hav_lt : tsA M W v < 2 ^ tsABits M := Nat.mod_lt _ (by positivity)
  have haw_lt : tsA M W w < 2 ^ tsABits M := Nat.mod_lt _ (by positivity)
  set qU_fin : Fin (2 ^ tsQBits M) :=
    ⟨0 + 2 ^ (0 : Fin (tsQBits M + 1)).val * bitsVal bqU, by simpa [hlqu] using ts_bitsVal_lt_pow bqU⟩
  set qW_fin : Fin (2 ^ tsQBits M) :=
    ⟨0 + 2 ^ (0 : Fin (tsQBits M + 1)).val * bitsVal bqW, by simpa [hlqw] using ts_bitsVal_lt_pow bqW⟩
  set aV_fin : Fin (2 ^ tsABits M) :=
    ⟨0 + 2 ^ (0 : Fin (tsABits M + 1)).val * bitsVal baV, by simpa [hlav] using ts_bitsVal_lt_pow baV⟩
  set aW_fin : Fin (2 ^ tsABits M) :=
    ⟨0 + 2 ^ (0 : Fin (tsABits M + 1)).val * bitsVal baW, by simpa [hlaw] using ts_bitsVal_lt_pow baW⟩
  have hb6 := ts_relSweep_blk6 (M := M) (c := c) (d := d) (x := x) maxH (tsBitsTape bf1U) (1 + W) bu bv bw
    hWm hBm baU baV baW ([kU] ++ bf0U ++ bf1U ++ bf2U ++ bqU) ([kV] ++ bf0V ++ bf1V ++ bf2V ++ bqV)
    ([kW] ++ bf0W ++ bf1W ++ bf2W ++ bqW) [] [] [] fl5 qU_fin qW_fin 0 0 0
    (by simp [hlav, hlau]) (by simp [hlaw, hlau])
    (by simp [hl0v, hl1v, hl2v, hlqv, hl0u, hl1u, hl2u, hlqu])
    (by simp [hl0w, hl1w, hl2w, hlqw, hl0u, hl1u, hl2u, hlqu])
    (by rw [hbu_eq]; simp only [List.append_assoc, List.append_nil])
    (by rw [hbv_eq]; simp only [List.append_assoc, List.append_nil])
    (by rw [hbw_eq]; simp only [List.append_assoc, List.append_nil])
    (by simp [hl0u, hl1u, hl2u, hlqu, W]; omega)
    (by simp [tsNodeBits, hl0u, hl1u, hl2u, hlqu, hlau, W]; omega)
    (by simp [hlau]) (by simp) (by simp)
  have h5_p4 : ([kU] ++ bf0U ++ bf1U ++ bf2U).length + 1 = p4 := by
    simp only [List.length_append, List.length_singleton, hl0u, hl1u, hl2u]; dsimp only [p4]; omega
  have h56_pos : ([kU] ++ bf0U ++ bf1U ++ bf2U).length + bqU.length + 1 =
      ([kU] ++ bf0U ++ bf1U ++ bf2U ++ bqU).length + 1 := by simp only [List.length_append]
  have hB_end : ([kU] ++ bf0U ++ bf1U ++ bf2U ++ bqU).length + baU.length + 1 = B + 1 := by
    simp only [List.length_append, List.length_singleton, hl0u, hl1u, hl2u, hlqu, hlau]
    dsimp only [B, tsNodeBits]; omega
  rw [h5_p4, h56_pos] at hb5
  rw [hB_end] at hb6
  set fl_fin := tsRelEndFlags M W u v w
  have hfl_fin : { fl5 with aU_0 := fl5.aU_0 && tsAllFalse baU } = fl_fin := rfl
  rw [hfl_fin] at hb6
  have hqu_eq : qU_fin.val = tsQ M W u := by simp [qU_fin, bqU, tsBitsVal_bitsOfNat hqu_lt]
  have hqw_eq : qW_fin.val = tsQ M W w := by simp [qW_fin, bqW, tsBitsVal_bitsOfNat hqw_lt]
  have hav_eq : aV_fin.val = tsA M W v := by simp [aV_fin, baV, tsBitsVal_bitsOfNat hav_lt]
  have haw_eq : aW_fin.val = tsA M W w := by simp [aW_fin, baW, tsBitsVal_bitsOfNat haw_lt]
  have hd_end := tsDeltaSt_relSweep_end M c d fl_fin qU_fin qW_fin aV_fin aW_fin (readInput x 0)
    (tsBitsTape bu (B + 1)) (tsBitsTape bv (B + 1)) (tsBitsTape bw (B + 1))
    (tsBitsTape bf1U (1 + W)) (tsMapTape M c d x.length (B + 1)) (tsMapTape_end M c d x.length)
  have htbl_eq : tsRelEvalTable M fl_fin qU_fin.val qW_fin.val aV_fin.val aW_fin.val = tbl := by
    rw [hqu_eq, hqw_eq, hav_eq, haw_eq]
  rw [htbl_eq] at hd_end
  have hs_end := ts_step_vec5 maxH (B + 1) (B + 1) (B + 1) (1 + W) (B + 1) B B B W B
    (tsBitsTape bu) (tsBitsTape bv) (tsBitsTape bw) (tsBitsTape bf1U) (tsMapTape M c d x.length)
    (tsBitsTape bu) (tsBitsTape bv) (tsBitsTape bw) (tsBitsTape bf1U) (tsMapTape M c d x.length)
    hd_end (tsToNat_act_ne12 _) (applyMove_stay_eq x 0)
    (by simp [applyWorkMove]) (by simp [applyWorkMove]) (by simp [applyWorkMove])
    (by simp [applyWorkMove]) (by simp [applyWorkMove])
    (setCell_self _ _) (setCell_self _ _) (setCell_self _ _) (setCell_self _ _) (setCell_self _ _)
    (by omega) (by omega) (by omega) (by omega) (by omega)
  rw [show tsEmit none = [] from rfl] at hs_end
  have s0 := ts_seq_emit hb5 hb6
  have s1 := ts_seq_emit s0 hs_end
  exact ⟨_, s1.1, by simpa only [List.nil_append] using s1.2⟩

private theorem ts_bitsTape_clear_last (pre : List Bool) (b : Bool) :
    (fun j => if j = pre.length + 1 then (⟨0, by decide⟩ : Fin 8) else tsBitsTape (pre ++ [b]) j) =
      tsBitsTape pre := by
  funext j
  cases j with
  | zero => simp [tsBitsTape]
  | succ k =>
      dsimp only [tsBitsTape]
      rcases lt_trichotomy k pre.length with hlt | rfl | hgt
      · simp [Nat.ne_of_lt hlt, List.getElem?_append_left hlt]
      · simp
      · simp [Nat.ne_of_gt hgt, List.getElem?_eq_none (by omega : pre.length ≤ k),
          List.getElem?_eq_none (by simp; omega : (pre ++ [b]).length ≤ k)]

private theorem ts_relClearLeft_sim {M : ClockedSpaceTimeTM} {c d : Nat} {x : List Bool} {maxH : Nat}
    (bs : List Bool) (out : Bool) (inH : Nat) (t0 t1 t2 t4 : Nat → Fin 8)
    (h1m : 1 ≤ maxH) (hbm : bs.length + 1 ≤ maxH) :
    ∃ t : Nat,
      (∀ s ≤ t, ∀ i, ((tsMT M c d).runSteps x s
          ⟨tsToNat (M := M) (c := c) (d := d) (.act (.relClearLeft out)), inH,
            vec5 1 1 1 bs.length 1, vec5 t0 t1 t2 (tsBitsTape bs) t4⟩).1.workHeads i ≤ maxH) ∧
        (tsMT M c d).runSteps x t
          ⟨tsToNat (M := M) (c := c) (d := d) (.act (.relClearLeft out)), inH,
            vec5 1 1 1 bs.length 1, vec5 t0 t1 t2 (tsBitsTape bs) t4⟩ =
          (⟨tsToNat (M := M) (c := c) (d := d) (.act (.relRewIn out)), inH,
            vec5 1 1 1 1 1, vec5 t0 t1 t2 (fun _ => 0) t4⟩, []) := by
  induction bs using List.reverseRecOn with
  | nil =>
      have hd : tsDeltaSt M c d (.act (.relClearLeft out)) (readInput x inH)
          (vec5 (t0 1) (t1 1) (t2 1) (tsBitsTape [] 0) (t4 1)) =
          (.act (.relRewIn out), .stay,
            vec5 (t0 1, .stay) (t1 1, .stay) (t2 1, .stay) (tsBitsTape [] 0, .right)
              (t4 1, .stay), none) := rfl
      have hfin := ts_step_vec5 maxH 1 1 1 0 1 1 1 1 1 1
        t0 t1 t2 (tsBitsTape []) t4 t0 t1 t2 (fun _ => 0) t4
        hd (tsToNat_act_ne12 _) (applyMove_stay_eq x inH) rfl rfl rfl rfl rfl
        (setCell_self _ _) (setCell_self _ _) (setCell_self _ _)
        (by funext j; cases j <;> simp [tsBitsTape]) (setCell_self _ _)
        h1m h1m h1m h1m h1m
      rw [show tsEmit none = [] from rfl] at hfin
      exact ⟨1, hfin.1, by simpa using hfin.2⟩
  | append_singleton pre b ih =>
      have hat : tsBitsTape (pre ++ [b]) (pre.length + 1) = tsBitSym b := by
        simpa using tsBitsTape_mid pre b []
      have hne0 : tsBitsTape (pre ++ [b]) (pre.length + 1) ≠ ⟨0, by decide⟩ := by
        rw [hat]; cases b <;> decide
      have hd : tsDeltaSt M c d (.act (.relClearLeft out)) (readInput x inH)
          (vec5 (t0 1) (t1 1) (t2 1) (tsBitsTape (pre ++ [b]) (pre.length + 1)) (t4 1)) =
          (.act (.relClearLeft out), .stay,
            vec5 (t0 1, .stay) (t1 1, .stay) (t2 1, .stay) ((⟨0, by decide⟩ : Fin 8), .left)
              (t4 1, .stay), none) := by
        dsimp only [tsDeltaSt, tsDeltaAct]; simp only [vec5_3, beq_eq_false_iff_ne.mpr hne0]; rfl
      have hstep := ts_step_vec5 maxH 1 1 1 (pre.length + 1) 1 1 1 1 pre.length 1
        t0 t1 t2 (tsBitsTape (pre ++ [b])) t4 t0 t1 t2 (tsBitsTape pre) t4
        hd (tsToNat_act_ne12 _) (applyMove_stay_eq x inH) rfl rfl rfl rfl rfl
        (setCell_self _ _) (setCell_self _ _) (setCell_self _ _)
        (ts_bitsTape_clear_last pre b) (setCell_self _ _)
        h1m h1m h1m (by simp at hbm; omega) h1m
      rw [show tsEmit none = [] from rfl] at hstep
      obtain ⟨t2', ht2'⟩ := ih (by simp at hbm; omega)
      have hall := ts_seq_emit hstep ht2'
      rw [show pre.length + 1 = (pre ++ [b]).length by simp] at hall
      exact ⟨1 + t2', hall.1, by simpa only [List.nil_append] using hall.2⟩

private theorem ts_relClearRight_sim {M : ClockedSpaceTimeTM} {c d : Nat} {x : List Bool} {maxH : Nat}
    (bs : List Bool) (out : Bool) (inH : Nat) (t0 t1 t2 t4 : Nat → Fin 8)
    (h1m : 1 ≤ maxH) (hbm : bs.length + 1 ≤ maxH) :
    ∃ t : Nat,
      (∀ s ≤ t, ∀ i, ((tsMT M c d).runSteps x s
          ⟨tsToNat (M := M) (c := c) (d := d) (.act (.relClearRight out)), inH,
            vec5 1 1 1 1 1, vec5 t0 t1 t2 (tsBitsTape bs) t4⟩).1.workHeads i ≤ maxH) ∧
        (tsMT M c d).runSteps x t
          ⟨tsToNat (M := M) (c := c) (d := d) (.act (.relClearRight out)), inH,
            vec5 1 1 1 1 1, vec5 t0 t1 t2 (tsBitsTape bs) t4⟩ =
          (⟨tsToNat (M := M) (c := c) (d := d) (.act (.relRewIn out)), inH,
            vec5 1 1 1 1 1, vec5 t0 t1 t2 (fun _ => 0) t4⟩, []) := by
  have hwalk := ts_loop_silent (M := M) (c := c) (d := d) (x := x) (maxH := maxH)
    (fun j => ⟨tsToNat (M := M) (c := c) (d := d) (.act (.relClearRight out)), inH,
      vec5 1 1 1 (1 + j) 1, vec5 t0 t1 t2 (tsBitsTape bs) t4⟩)
    bs.length (vec5_le_of h1m h1m h1m (by omega) h1m)
    (fun j hj => by
      have hne0 : tsBitsTape bs (1 + j) ≠ ⟨0, by decide⟩ := tsBitsTape_ne_zero (by omega) (by omega)
      have hd : tsDeltaSt M c d (.act (.relClearRight out)) (readInput x inH)
          (vec5 (t0 1) (t1 1) (t2 1) (tsBitsTape bs (1 + j)) (t4 1)) =
          (.act (.relClearRight out), .stay,
            vec5 (t0 1, .stay) (t1 1, .stay) (t2 1, .stay) (tsBitsTape bs (1 + j), .right)
              (t4 1, .stay), none) := by
        dsimp only [tsDeltaSt, tsDeltaAct]; simp only [vec5_3, beq_eq_false_iff_ne.mpr hne0]; rfl
      exact ts_step_vec5 maxH 1 1 1 (1 + j) 1 1 1 1 (1 + (j + 1)) 1
        t0 t1 t2 (tsBitsTape bs) t4 t0 t1 t2 (tsBitsTape bs) t4
        hd (tsToNat_act_ne12 _) (applyMove_stay_eq x inH) rfl rfl rfl
        (by simp [applyWorkMove]; omega) rfl
        (setCell_self _ _) (setCell_self _ _) (setCell_self _ _) (setCell_self _ _) (setCell_self _ _)
        h1m h1m h1m (by omega) h1m)
  rw [Nat.add_zero] at hwalk
  have hend : tsBitsTape bs (1 + bs.length) = ⟨0, by decide⟩ := by
    rw [Nat.add_comm]; exact tsBitsTape_end bs
  have hd_end : tsDeltaSt M c d (.act (.relClearRight out)) (readInput x inH)
      (vec5 (t0 1) (t1 1) (t2 1) (tsBitsTape bs (1 + bs.length)) (t4 1)) =
      (.act (.relClearLeft out), .stay,
        vec5 (t0 1, .stay) (t1 1, .stay) (t2 1, .stay) (tsBitsTape bs (1 + bs.length), .left)
          (t4 1, .stay), none) := by
    dsimp only [tsDeltaSt, tsDeltaAct]; simp only [vec5_3, hend]; rfl
  have hs_end := ts_step_vec5 maxH 1 1 1 (1 + bs.length) 1 1 1 1 bs.length 1
    t0 t1 t2 (tsBitsTape bs) t4 t0 t1 t2 (tsBitsTape bs) t4
    hd_end (tsToNat_act_ne12 _) (applyMove_stay_eq x inH) rfl rfl rfl
    (by rw [Nat.add_comm]; rfl) rfl
    (setCell_self _ _) (setCell_self _ _) (setCell_self _ _) (setCell_self _ _) (setCell_self _ _)
    h1m h1m h1m (by omega) h1m
  rw [show tsEmit none = [] from rfl] at hs_end
  obtain ⟨tcl, hcl⟩ := ts_relClearLeft_sim (M := M) (c := c) (d := d) (x := x) (maxH := maxH)
    bs out inH t0 t1 t2 t4 h1m hbm
  have hall := ts_seq_emit (ts_seq_emit hwalk hs_end) hcl
  exact ⟨_, hall.1, by simpa only [List.nil_append] using hall.2⟩

private theorem ts_relRewIn_sim {M : ClockedSpaceTimeTM} {c d : Nat} {x : List Bool} {maxH : Nat}
    (out : Bool) (inH : Nat) (hin : inH ≤ x.length + 1) (t0 t1 t2 t4 : Nat → Fin 8)
    (h1m : 1 ≤ maxH) :
    ∃ t : Nat,
      (∀ s ≤ t, ∀ i, ((tsMT M c d).runSteps x s
          ⟨tsToNat (M := M) (c := c) (d := d) (.act (.relRewIn out)), inH,
            vec5 1 1 1 1 1, vec5 t0 t1 t2 (fun _ => 0) t4⟩).1.workHeads i ≤ maxH) ∧
        (tsMT M c d).runSteps x t
          ⟨tsToNat (M := M) (c := c) (d := d) (.act (.relRewIn out)), inH,
            vec5 1 1 1 1 1, vec5 t0 t1 t2 (fun _ => 0) t4⟩ =
          (⟨tsToNat (M := M) (c := c) (d := d) (.act (.incTape 2 4 5)), 0,
            vec5 1 1 1 1 1, vec5 t0 t1 t2 (fun _ => 0) t4⟩, [out]) := by
  have hwalk := ts_loop_silent (M := M) (c := c) (d := d) (x := x) (maxH := maxH)
    (fun j => ⟨tsToNat (M := M) (c := c) (d := d) (.act (.relRewIn out)), inH - j,
      vec5 1 1 1 1 1, vec5 t0 t1 t2 (fun _ => 0) t4⟩)
    inH (vec5_le_of h1m h1m h1m h1m h1m)
    (fun j hj => by
      have hneL : readInput x (inH - j) ≠ .leftEnd := readInput_left_ne (by omega)
      have hd : tsDeltaSt M c d (.act (.relRewIn out)) (readInput x (inH - j))
          (vec5 (t0 1) (t1 1) (t2 1) 0 (t4 1)) =
          (.act (.relRewIn out), .left,
            vec5 (t0 1, .stay) (t1 1, .stay) (t2 1, .stay) (0, .stay) (t4 1, .stay), none) := by
        dsimp only [tsDeltaSt, tsDeltaAct]
        simp only [beq_eq_false_iff_ne.mpr hneL, Bool.false_eq_true, ↓reduceIte]
        exact Prod.ext rfl (Prod.ext rfl (Prod.ext (vec5_ext rfl rfl rfl rfl rfl) rfl))
      exact ts_step_vec5 maxH 1 1 1 1 1 1 1 1 1 1
        t0 t1 t2 (fun _ => 0) t4 t0 t1 t2 (fun _ => 0) t4
        hd (tsToNat_act_ne12 _) (applyMove_left_pos (by omega) (by omega))
        rfl rfl rfl rfl rfl
        (setCell_self _ _) (setCell_self _ _) (setCell_self _ _) (setCell_self _ _) (setCell_self _ _)
        h1m h1m h1m h1m h1m)
  simp only [Nat.sub_zero, Nat.sub_self] at hwalk
  have hd0 : tsDeltaSt M c d (.act (.relRewIn out)) (readInput x 0)
      (vec5 (t0 1) (t1 1) (t2 1) 0 (t4 1)) =
      (.act (.incTape 2 4 5), .stay,
        vec5 (t0 1, .stay) (t1 1, .stay) (t2 1, .stay) (0, .stay) (t4 1, .stay), some out) :=
    Prod.ext rfl (Prod.ext rfl (Prod.ext (vec5_ext rfl rfl rfl rfl rfl) rfl))
  have hs0 := ts_step_vec5 maxH 1 1 1 1 1 1 1 1 1 1
    t0 t1 t2 (fun _ => 0) t4 t0 t1 t2 (fun _ => 0) t4
    hd0 (tsToNat_act_ne12 _) (applyMove_stay_eq x 0) rfl rfl rfl rfl rfl
    (setCell_self _ _) (setCell_self _ _) (setCell_self _ _) (setCell_self _ _) (setCell_self _ _)
    h1m h1m h1m h1m h1m
  have hall := ts_seq_emit hwalk hs0
  exact ⟨_, hall.1, by simpa [tsEmit] using hall.2⟩

private theorem tsBitsOfNat_zero : ∀ k : Nat, tsBitsOfNat k 0 = List.replicate k false
  | 0 => rfl
  | k + 1 => by simp [tsBitsOfNat, List.replicate_succ, tsBitsOfNat_zero k]

private theorem ts_decBits_split : ∀ bs : List Bool, (tsDecBits bs).2 = false →
    ∃ tz : Nat, ∃ suf : List Bool,
      bs = List.replicate tz false ++ [true] ++ suf ∧
      (tsDecBits bs).1 = List.replicate tz true ++ [false] ++ suf
  | [], h => by simp [tsDecBits] at h
  | true :: tl, _ => ⟨0, tl, rfl, rfl⟩
  | false :: tl, h => by
      dsimp only [tsDecBits] at h ⊢
      obtain ⟨tz, suf, h1, h2⟩ := ts_decBits_split tl h
      exact ⟨tz + 1, suf, by simp [List.replicate_succ, h1], by simp [List.replicate_succ, h2]⟩

private theorem ts_relDec0_flip_falses {M : ClockedSpaceTimeTM} {c d : Nat} {x : List Bool} {maxH : Nat}
    (tbl : Fin 16) (inH : Nat) (t0 t1 t2 t4 : Nat → Fin 8) (h1m : 1 ≤ maxH) :
    ∀ (rem : Nat) (pre tail : List Bool), pre.length + rem + tail.length + 1 ≤ maxH →
      ∃ t : Nat,
        (∀ s ≤ t, ∀ i, ((tsMT M c d).runSteps x s
            ⟨tsToNat (M := M) (c := c) (d := d) (.act (.relDec 0 tbl)), inH,
              vec5 1 1 1 (pre.length + 1) 1,
              vec5 t0 t1 t2 (tsBitsTape (pre ++ List.replicate rem false ++ tail)) t4⟩).1.workHeads i ≤
              maxH) ∧
          (tsMT M c d).runSteps x t
            ⟨tsToNat (M := M) (c := c) (d := d) (.act (.relDec 0 tbl)), inH,
              vec5 1 1 1 (pre.length + 1) 1,
              vec5 t0 t1 t2 (tsBitsTape (pre ++ List.replicate rem false ++ tail)) t4⟩ =
            (⟨tsToNat (M := M) (c := c) (d := d) (.act (.relDec 0 tbl)), inH,
              vec5 1 1 1 (pre.length + rem + 1) 1,
              vec5 t0 t1 t2 (tsBitsTape (pre ++ List.replicate rem true ++ tail)) t4⟩, []) := by
  intro rem; induction rem with
  | zero =>
      intro pre tail hm
      simp only [List.replicate_zero, Nat.add_zero]
      exact ⟨0, fun s hs => by
        rw [Nat.le_zero.mp hs]; exact vec5_le_of h1m h1m h1m (by omega) h1m, rfl⟩
  | succ rem ih =>
      intro pre tail hm
      have hmid : tsBitsTape (pre ++ List.replicate (rem + 1) false ++ tail) (pre.length + 1) =
          tsBitSym false := by
        simpa [List.replicate_succ, List.append_assoc] using
          tsBitsTape_mid pre false (List.replicate rem false ++ tail)
      have hd : tsDeltaSt M c d (.act (.relDec 0 tbl)) (readInput x inH)
          (vec5 (t0 1) (t1 1) (t2 1)
            (tsBitsTape (pre ++ List.replicate (rem + 1) false ++ tail) (pre.length + 1)) (t4 1)) =
          (.act (.relDec 0 tbl), .stay,
            vec5 (t0 1, .stay) (t1 1, .stay) (t2 1, .stay) ((⟨2, by decide⟩ : Fin 8), .right)
              (t4 1, .stay), none) := by
        dsimp only [tsDeltaSt, tsDeltaAct]; simp only [vec5_3, hmid, tsBitSym]; rfl
      have hlen_at : pre.length < (pre ++ List.replicate (rem + 1) false ++ tail).length := by
        simp
      have hset : (fun j => if j = pre.length + 1 then (⟨2, by decide⟩ : Fin 8)
            else tsBitsTape (pre ++ List.replicate (rem + 1) false ++ tail) j) =
          tsBitsTape ((pre ++ [true]) ++ List.replicate rem false ++ tail) := by
        calc (fun j => if j = pre.length + 1 then tsBitSym true
              else tsBitsTape (pre ++ List.replicate (rem + 1) false ++ tail) j)
            = tsBitsTape ((pre ++ List.replicate (rem + 1) false ++ tail).set pre.length true) :=
                ts_bitsTape_set _ pre.length hlen_at true
          _ = tsBitsTape ((pre ++ [true]) ++ List.replicate rem false ++ tail) := by
                congr 1; simp [List.append_assoc, List.replicate_succ, List.set_append_right]
      have hstep := ts_step_vec5 maxH 1 1 1 (pre.length + 1) 1 1 1 1 (pre.length + 2) 1
        t0 t1 t2 (tsBitsTape (pre ++ List.replicate (rem + 1) false ++ tail)) t4
        t0 t1 t2 (tsBitsTape ((pre ++ [true]) ++ List.replicate rem false ++ tail)) t4
        hd (tsToNat_act_ne12 _) (applyMove_stay_eq x inH) rfl rfl rfl rfl rfl
        (setCell_self _ _) (setCell_self _ _) (setCell_self _ _) hset (setCell_self _ _)
        h1m h1m h1m (by omega) h1m
      rw [show tsEmit none = [] from rfl] at hstep
      obtain ⟨t2', ht2'⟩ := ih (pre ++ [true]) tail (by simp; omega)
      simp only [List.length_append, List.length_singleton] at ht2'
      have hall := ts_seq_emit hstep ht2'
      have hrep : (pre ++ [true]) ++ List.replicate rem true ++ tail =
          pre ++ List.replicate (rem + 1) true ++ tail := by
        simp only [List.append_assoc, List.singleton_append, List.replicate_succ]
      rw [hrep, show pre.length + 1 + rem + 1 = pre.length + (rem + 1) + 1 by omega] at hall
      exact ⟨_, hall.1, by simpa only [List.nil_append] using hall.2⟩

private theorem ts_relDec1_rew_trues {M : ClockedSpaceTimeTM} {c d : Nat} {x : List Bool} {maxH : Nat}
    (tbl : Fin 16) (inH : Nat) (t0 t1 t2 t4 : Nat → Fin 8)
    (tz : Nat) (tail : List Bool) (h1m : 1 ≤ maxH) (hm : tz + tail.length + 1 ≤ maxH) :
    ∃ t : Nat,
      (∀ s ≤ t, ∀ i, ((tsMT M c d).runSteps x s
          ⟨tsToNat (M := M) (c := c) (d := d) (.act (.relDec 1 tbl)), inH,
            vec5 1 1 1 tz 1, vec5 t0 t1 t2 (tsBitsTape (List.replicate tz true ++ tail)) t4⟩).1.workHeads i ≤
            maxH) ∧
        (tsMT M c d).runSteps x t
          ⟨tsToNat (M := M) (c := c) (d := d) (.act (.relDec 1 tbl)), inH,
            vec5 1 1 1 tz 1, vec5 t0 t1 t2 (tsBitsTape (List.replicate tz true ++ tail)) t4⟩ =
          (⟨tsToNat (M := M) (c := c) (d := d) (.act (.relDec 1 tbl)), inH,
            vec5 1 1 1 0 1, vec5 t0 t1 t2 (tsBitsTape (List.replicate tz true ++ tail)) t4⟩, []) := by
  have hwalk := ts_loop_silent (M := M) (c := c) (d := d) (x := x) (maxH := maxH)
    (fun j => ⟨tsToNat (M := M) (c := c) (d := d) (.act (.relDec 1 tbl)), inH,
      vec5 1 1 1 (tz - j) 1, vec5 t0 t1 t2 (tsBitsTape (List.replicate tz true ++ tail)) t4⟩)
    tz (vec5_le_of h1m h1m h1m (by omega) h1m)
    (fun j hj => by
      have hne0 : tsBitsTape (List.replicate tz true ++ tail) (tz - j) ≠ ⟨0, by decide⟩ :=
        tsBitsTape_ne_zero (by omega) (by simp; omega)
      have hd : tsDeltaSt M c d (.act (.relDec 1 tbl)) (readInput x inH)
          (vec5 (t0 1) (t1 1) (t2 1) (tsBitsTape (List.replicate tz true ++ tail) (tz - j)) (t4 1)) =
          (.act (.relDec 1 tbl), .stay,
            vec5 (t0 1, .stay) (t1 1, .stay) (t2 1, .stay)
              (tsBitsTape (List.replicate tz true ++ tail) (tz - j), .left) (t4 1, .stay), none) := by
        dsimp only [tsDeltaSt, tsDeltaAct]; simp only [vec5_3, beq_eq_false_iff_ne.mpr hne0]; rfl
      exact ts_step_vec5 maxH 1 1 1 (tz - j) 1 1 1 1 (tz - (j + 1)) 1
        t0 t1 t2 (tsBitsTape (List.replicate tz true ++ tail)) t4
        t0 t1 t2 (tsBitsTape (List.replicate tz true ++ tail)) t4
        hd (tsToNat_act_ne12 _) (applyMove_stay_eq x inH) rfl rfl rfl
        (by rw [show tz - j = (tz - (j + 1)) + 1 by omega]; rfl) rfl
        (setCell_self _ _) (setCell_self _ _) (setCell_self _ _) (setCell_self _ _) (setCell_self _ _)
        h1m h1m h1m (by omega) h1m)
  simp only [Nat.sub_zero, Nat.sub_self] at hwalk
  exact ⟨tz, hwalk⟩

private theorem ts_relDec_sim {M : ClockedSpaceTimeTM} {c d : Nat} {x : List Bool} {maxH : Nat}
    (tbl : Fin 16) (f1U : Nat) (t0 t1 t2 t4 : Nat → Fin 8)
    (hW_pos : 1 ≤ tsWidth c d x.length) (hWm : tsWidth c d x.length + 1 ≤ maxH)
    (hf1_lt : f1U < 2 ^ tsWidth c d x.length) :
    let W := tsWidth c d x.length
    let out := decide (f1U ≤ x.length + 1) && tsTblLookup tbl (readInput x f1U)
    ∃ t : Nat,
      (∀ s ≤ t, ∀ i, ((tsMT M c d).runSteps x s
          ⟨tsToNat (M := M) (c := c) (d := d) (.act (.relDec 0 tbl)), 0,
            vec5 1 1 1 1 1, vec5 t0 t1 t2 (tsBitsTape (tsBitsOfNat W f1U)) t4⟩).1.workHeads i ≤ maxH) ∧
        (tsMT M c d).runSteps x t
          ⟨tsToNat (M := M) (c := c) (d := d) (.act (.relDec 0 tbl)), 0,
            vec5 1 1 1 1 1, vec5 t0 t1 t2 (tsBitsTape (tsBitsOfNat W f1U)) t4⟩ =
          (⟨tsToNat (M := M) (c := c) (d := d) (.act (.incTape 2 4 5)), 0,
            vec5 1 1 1 1 1, vec5 t0 t1 t2 (fun _ => 0) t4⟩, [out]) := by
  intro W out
  have h1m : 1 ≤ maxH := by omega
  have hgen : ∀ (r k : Nat), r < 2 ^ W → k ≤ x.length + 1 → r + k = f1U →
      ∃ t : Nat,
        (∀ s ≤ t, ∀ i, ((tsMT M c d).runSteps x s
            ⟨tsToNat (M := M) (c := c) (d := d) (.act (.relDec 0 tbl)), k,
              vec5 1 1 1 1 1, vec5 t0 t1 t2 (tsBitsTape (tsBitsOfNat W r)) t4⟩).1.workHeads i ≤
              maxH) ∧
          (tsMT M c d).runSteps x t
            ⟨tsToNat (M := M) (c := c) (d := d) (.act (.relDec 0 tbl)), k,
              vec5 1 1 1 1 1, vec5 t0 t1 t2 (tsBitsTape (tsBitsOfNat W r)) t4⟩ =
            (⟨tsToNat (M := M) (c := c) (d := d) (.act (.incTape 2 4 5)), 0,
              vec5 1 1 1 1 1, vec5 t0 t1 t2 (fun _ => 0) t4⟩, [out]) := by
    intro r; induction r with
    | zero =>
        intro k _ hk hsum
        have hfk : k = f1U := by omega
        subst hfk
        have hout : out = tsTblLookup tbl (readInput x k) := by simp [out, hk]
        obtain ⟨tflp, hflp⟩ := ts_relDec0_flip_falses (M := M) (c := c) (d := d) (x := x) (maxH := maxH)
          tbl k t0 t1 t2 t4 h1m W [] [] (by simp; omega)
        simp only [List.nil_append, List.append_nil, List.length_nil, Nat.zero_add] at hflp
        rw [← tsBitsOfNat_zero W] at hflp
        have hend : tsBitsTape (List.replicate W true) (W + 1) = ⟨0, by decide⟩ := by
          simpa using tsBitsTape_end (List.replicate W true)
        have hd_end : tsDeltaSt M c d (.act (.relDec 0 tbl)) (readInput x k)
            (vec5 (t0 1) (t1 1) (t2 1) (tsBitsTape (List.replicate W true) (W + 1)) (t4 1)) =
            (.act (.relClearLeft (tsTblLookup tbl (readInput x k))), .stay,
              vec5 (t0 1, .stay) (t1 1, .stay) (t2 1, .stay)
                (tsBitsTape (List.replicate W true) (W + 1), .left) (t4 1, .stay), none) := by
          dsimp only [tsDeltaSt, tsDeltaAct]; simp only [vec5_3, hend]; rfl
        have hs_end := ts_step_vec5 maxH 1 1 1 (W + 1) 1 1 1 1 W 1
          t0 t1 t2 (tsBitsTape (List.replicate W true)) t4
          t0 t1 t2 (tsBitsTape (List.replicate W true)) t4
          hd_end (tsToNat_act_ne12 _) (applyMove_stay_eq x k) rfl rfl rfl
          (awm_l1 W) rfl (setCell_self _ _) (setCell_self _ _) (setCell_self _ _)
          (setCell_self _ _) (setCell_self _ _) h1m h1m h1m (by omega) h1m
        rw [show tsEmit none = [] from rfl] at hs_end
        obtain ⟨tcl, hcl⟩ := ts_relClearLeft_sim (M := M) (c := c) (d := d) (x := x) (maxH := maxH)
          (List.replicate W true) (tsTblLookup tbl (readInput x k)) k t0 t1 t2 t4 h1m (by simp; omega)
        simp only [List.length_replicate] at hcl
        obtain ⟨tri, hri⟩ := ts_relRewIn_sim (M := M) (c := c) (d := d) (x := x) (maxH := maxH)
          (tsTblLookup tbl (readInput x k)) k hk t0 t1 t2 t4 h1m
        have hall := ts_seq_emit (ts_seq_emit (ts_seq_emit hflp hs_end) hcl) hri
        rw [hout]
        exact ⟨_, hall.1, by simpa only [List.nil_append] using hall.2⟩
    | succ r ih =>
        intro k hr hk hsum
        have hdb := tsDecBits_spec W (r + 1) hr
        have hnz : r + 1 ≠ 0 := Nat.succ_ne_zero r
        simp only [hnz, ↓reduceIte, Nat.add_sub_cancel] at hdb
        have hs2 : (tsDecBits (tsBitsOfNat W (r + 1))).2 = false := by rw [hdb]
        obtain ⟨tz, suf, hbs_eq, hdec_eq⟩ := ts_decBits_split (tsBitsOfNat W (r + 1)) hs2
        have hlen_bs : tz + 1 + suf.length = W := by
          have := congrArg List.length hbs_eq
          simp only [tsBitsOfNat_length, List.length_append, List.length_replicate,
            List.length_singleton] at this
          omega
        obtain ⟨tflp, hflp⟩ := ts_relDec0_flip_falses (M := M) (c := c) (d := d) (x := x) (maxH := maxH)
          tbl k t0 t1 t2 t4 h1m tz [] ([true] ++ suf) (by simp; omega)
        simp only [List.nil_append, List.length_nil, Nat.zero_add, ← List.append_assoc,
          ← hbs_eq] at hflp
        have hmid : tsBitsTape (List.replicate tz true ++ [true] ++ suf) (tz + 1) = tsBitSym true := by
          simpa [List.append_assoc] using tsBitsTape_mid (List.replicate tz true) true suf
        have hd_piv : tsDeltaSt M c d (.act (.relDec 0 tbl)) (readInput x k)
            (vec5 (t0 1) (t1 1) (t2 1)
              (tsBitsTape (List.replicate tz true ++ [true] ++ suf) (tz + 1)) (t4 1)) =
            (.act (.relDec 1 tbl), .stay,
              vec5 (t0 1, .stay) (t1 1, .stay) (t2 1, .stay) ((⟨1, by decide⟩ : Fin 8), .left)
                (t4 1, .stay), none) := by
          dsimp only [tsDeltaSt, tsDeltaAct]; simp only [vec5_3, hmid, tsBitSym]; rfl
        have hbs_next : tsBitsOfNat W r = List.replicate tz true ++ [false] ++ suf :=
          (congrArg Prod.fst hdb).symm.trans hdec_eq
        have hlen_at : tz < (List.replicate tz true ++ [true] ++ suf).length := by simp
        have hset_piv : (fun j => if j = tz + 1 then (⟨1, by decide⟩ : Fin 8)
              else tsBitsTape (List.replicate tz true ++ [true] ++ suf) j) =
            tsBitsTape (tsBitsOfNat W r) := by
          calc (fun j => if j = tz + 1 then tsBitSym false
                else tsBitsTape (List.replicate tz true ++ [true] ++ suf) j)
              = tsBitsTape ((List.replicate tz true ++ [true] ++ suf).set tz false) := by
                  simpa using ts_bitsTape_set (List.replicate tz true ++ [true] ++ suf) tz hlen_at false
            _ = tsBitsTape (tsBitsOfNat W r) := by
                rw [hbs_next]; congr 1
                simp [List.append_assoc, List.set_append_right]
        have hs_piv := ts_step_vec5 maxH 1 1 1 (tz + 1) 1 1 1 1 tz 1
          t0 t1 t2 (tsBitsTape (List.replicate tz true ++ [true] ++ suf)) t4
          t0 t1 t2 (tsBitsTape (tsBitsOfNat W r)) t4
          hd_piv (tsToNat_act_ne12 _) (applyMove_stay_eq x k) rfl rfl rfl (awm_l1 tz) rfl
          (setCell_self _ _) (setCell_self _ _) (setCell_self _ _) hset_piv (setCell_self _ _)
          h1m h1m h1m (by omega) h1m
        rw [show tsEmit none = [] from rfl] at hs_piv
        obtain ⟨trew, hrew⟩ := ts_relDec1_rew_trues (M := M) (c := c) (d := d) (x := x) (maxH := maxH)
          tbl k t0 t1 t2 t4 tz ([false] ++ suf) h1m (by simp; omega)
        rw [← List.append_assoc, ← hbs_next] at hrew
        have hz0 : tsBitsTape (tsBitsOfNat W r) 0 = ⟨0, by decide⟩ := tsBitsTape_zero _
        by_cases hlt : k < x.length + 1
        · have hneR : readInput x k ≠ .rightEnd := by
            cases k with
            | zero => simp [readInput]
            | succ m => rw [readInput_succ_bit (by omega)]; cases x[m] <;> decide
          have hd0 : tsDeltaSt M c d (.act (.relDec 1 tbl)) (readInput x k)
              (vec5 (t0 1) (t1 1) (t2 1) (tsBitsTape (tsBitsOfNat W r) 0) (t4 1)) =
              (.act (.relDec 0 tbl), .right,
                vec5 (t0 1, .stay) (t1 1, .stay) (t2 1, .stay)
                  (tsBitsTape (tsBitsOfNat W r) 0, .right) (t4 1, .stay), none) := by
            dsimp only [tsDeltaSt, tsDeltaAct]; simp only [vec5_3, hz0, beq_eq_false_iff_ne.mpr hneR]; rfl
          have hs0 := ts_step_vec5 maxH 1 1 1 0 1 1 1 1 1 1
            t0 t1 t2 (tsBitsTape (tsBitsOfNat W r)) t4
            t0 t1 t2 (tsBitsTape (tsBitsOfNat W r)) t4
            hd0 (tsToNat_act_ne12 _) (applyMove_right_lt hlt) rfl rfl rfl rfl rfl
            (setCell_self _ _) (setCell_self _ _) (setCell_self _ _) (setCell_self _ _) (setCell_self _ _)
            h1m h1m h1m h1m h1m
          rw [show tsEmit none = [] from rfl] at hs0
          obtain ⟨t2', ht2'⟩ := ih (k + 1) (by omega) hlt (by omega)
          have hall := ts_seq_emit (ts_seq_emit (ts_seq_emit (ts_seq_emit hflp hs_piv) hrew) hs0) ht2'
          exact ⟨_, hall.1, by simpa only [List.nil_append] using hall.2⟩
        · have hkeq : k = x.length + 1 := by omega
          subst hkeq
          have hout : out = false := by simp [out, show ¬ (f1U ≤ x.length + 1) by omega]
          have hrend : readInput x (x.length + 1) = .rightEnd := readInput_succ_rightEnd le_rfl
          have hd0 : tsDeltaSt M c d (.act (.relDec 1 tbl)) (readInput x (x.length + 1))
              (vec5 (t0 1) (t1 1) (t2 1) (tsBitsTape (tsBitsOfNat W r) 0) (t4 1)) =
              (.act (.relClearRight false), .left,
                vec5 (t0 1, .stay) (t1 1, .stay) (t2 1, .stay)
                  (tsBitsTape (tsBitsOfNat W r) 0, .right) (t4 1, .stay), none) := by
            dsimp only [tsDeltaSt, tsDeltaAct]; simp only [vec5_3, hz0, hrend]; rfl
          have hs0 := ts_step_vec5 maxH 1 1 1 0 1 1 1 1 1 1
            t0 t1 t2 (tsBitsTape (tsBitsOfNat W r)) t4
            t0 t1 t2 (tsBitsTape (tsBitsOfNat W r)) t4
            hd0 (tsToNat_act_ne12 _) (applyMove_left_pos (by omega) le_rfl) rfl rfl rfl rfl rfl
            (setCell_self _ _) (setCell_self _ _) (setCell_self _ _) (setCell_self _ _) (setCell_self _ _)
            h1m h1m h1m h1m h1m
          rw [show tsEmit none = [] from rfl] at hs0
          obtain ⟨tcr, hcr⟩ := ts_relClearRight_sim (M := M) (c := c) (d := d) (x := x) (maxH := maxH)
            (tsBitsOfNat W r) false x.length t0 t1 t2 t4 h1m (by rw [tsBitsOfNat_length]; exact hWm)
          obtain ⟨tri, hri⟩ := ts_relRewIn_sim (M := M) (c := c) (d := d) (x := x) (maxH := maxH)
            false x.length (Nat.le_succ _) t0 t1 t2 t4 h1m
          have hall := ts_seq_emit (ts_seq_emit (ts_seq_emit
            (ts_seq_emit (ts_seq_emit hflp hs_piv) hrew) hs0) hcr) hri
          rw [hout]
          exact ⟨_, hall.1, by simpa only [List.nil_append] using hall.2⟩
  exact hgen f1U 0 hf1_lt (Nat.zero_le _) (Nat.add_zero _)

private theorem ts_updH2_vec5 (h : Nat) (a b c d e : Nat) :
    tsUpdH 2 h (vec5 a b c d e) = vec5 a b h d e := by
  funext i; match i with | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ => rfl

private theorem ts_updT2_vec5 (t : Nat → Fin 8) (a b c d e : Nat → Fin 8) :
    tsUpdT 2 t (vec5 a b c d e) = vec5 a b t d e := by
  funext i; match i with | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ => rfl

private theorem ts_updH1_vec5 (h : Nat) (a b c d e : Nat) :
    tsUpdH 1 h (vec5 a b c d e) = vec5 a h c d e := by
  funext i; match i with | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ => rfl

private theorem ts_updT1_vec5 (t : Nat → Fin 8) (a b c d e : Nat → Fin 8) :
    tsUpdT 1 t (vec5 a b c d e) = vec5 a t c d e := by
  funext i; match i with | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ => rfl

private theorem ts_updH0_vec5 (h : Nat) (a b c d e : Nat) :
    tsUpdH 0 h (vec5 a b c d e) = vec5 h b c d e := by
  funext i; match i with | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ => rfl

private theorem ts_updT0_vec5 (t : Nat → Fin 8) (a b c d e : Nat → Fin 8) :
    tsUpdT 0 t (vec5 a b c d e) = vec5 t b c d e := by
  funext i; match i with | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ => rfl

private theorem ts_relNode_sim (M : ClockedSpaceTimeTM) (c d : Nat) (x : List Bool) (maxH : Nat)
    (u v w : Nat) (hu : u < tsNumNodes M c d x.length) (hv : v < tsNumNodes M c d x.length)
    (hw : w < tsNumNodes M c d x.length) (hm : tsNodeBits M c d x.length + 1 ≤ maxH) :
    let B := tsNodeBits M c d x.length; let W := tsWidth c d x.length
    let bu := tsBitsOfNat B u; let bv := tsBitsOfNat B v; let r := tsIncBits (tsBitsOfNat B w)
    ∃ t : Nat,
      (∀ s ≤ t, ∀ i, ((tsMT M c d).runSteps x s
          ⟨tsToNat (M := M) (c := c) (d := d) (.act (.relSweep true {} 0 0 0 0 0 0)), 0,
            vec5 1 1 1 1 1, vec5 (tsBitsTape bu) (tsBitsTape bv) (tsBitsTape (tsBitsOfNat B w))
              (fun _ => 0) (tsMapTape M c d x.length)⟩).1.workHeads i ≤ maxH) ∧
        (tsMT M c d).runSteps x t
          ⟨tsToNat (M := M) (c := c) (d := d) (.act (.relSweep true {} 0 0 0 0 0 0)), 0,
            vec5 1 1 1 1 1, vec5 (tsBitsTape bu) (tsBitsTape bv) (tsBitsTape (tsBitsOfNat B w))
              (fun _ => 0) (tsMapTape M c d x.length)⟩ =
          (⟨tsToNat (M := M) (c := c) (d := d) (tsJumpRet M c d (if r.2 then 5 else 4)), 0,
            vec5 1 1 1 1 1, vec5 (tsBitsTape bu) (tsBitsTape bv) (tsBitsTape r.1)
              (fun _ => 0) (tsMapTape M c d x.length)⟩, [tsRelPred M W x u v w]) := by
  intro B W bu bv r
  have h1m : 1 ≤ maxH := by dsimp only [tsNodeBits] at hm; omega
  have hB_eq : B = 1 + 3 * W + tsQBits M + tsABits M := rfl
  have hW_pos : 1 ≤ W := by have := (ts_width_bounds c d x.length).1; dsimp only [W]; omega
  have hWm : W + 1 ≤ maxH := by dsimp only [B] at hB_eq; omega
  set tbl := tsRelEvalTable M (tsRelEndFlags M W u v w) (tsQ M W u) (tsQ M W w) (tsA M W v) (tsA M W w)
  have h14 := ts_relSweep_14_sim M c d x maxH u v w hu hv hw hm h1m
  have h56 := ts_relSweep_56_sim M c d x maxH u v w hu hv hw hm
  have hrew := ts_relRew5_sim M c d x maxH tbl bu bv (tsBitsOfNat B w) (tsBitsOfNat W (tsF1 W u))
    hm (tsBitsOfNat_length _ _) (tsBitsOfNat_length _ _) (tsBitsOfNat_length _ _) (tsBitsOfNat_length _ _)
  have hdec := ts_relDec_sim (M := M) (c := c) (d := d) (x := x) (maxH := maxH)
    tbl (tsF1 W u) (tsBitsTape bu) (tsBitsTape bv) (tsBitsOfNat B w |> tsBitsTape)
    (tsMapTape M c d x.length) hW_pos hWm (Nat.mod_lt _ (by positivity))
  have hrp : (decide (tsF1 W u ≤ x.length + 1) && tsTblLookup tbl (readInput x (tsF1 W u))) =
      tsRelPred M W x u v w := (ts_relPred_eq_tbl M c d x u v w).symm
  rw [hrp] at hdec
  have hwN : w < 2 ^ B := by simpa [B, tsNumNodes] using hw
  have hinc := ts_inc_sim (M := M) (c := c) (d := d) (x := x) (maxH := maxH)
    2 4 5 0 (vec5 1 1 1 1 1)
    (vec5 (tsBitsTape bu) (tsBitsTape bv) (tsBitsTape (tsBitsOfNat B w)) (fun _ => 0)
      (tsMapTape M c d x.length))
    B w hwN (by rw [ts_updH2_vec5]; exact vec5_le_of h1m h1m h1m h1m h1m) hm
  obtain ⟨t1, ht1⟩ := h14; obtain ⟨t2, ht2⟩ := h56; obtain ⟨t3, ht3⟩ := hrew
  obtain ⟨t4, ht4⟩ := hdec; obtain ⟨t5, ht5⟩ := hinc
  rw [ts_updH2_vec5, ts_updT2_vec5, ts_updT2_vec5] at ht5
  have hall := ts_seq_emit (ts_seq_emit (ts_seq_emit (ts_seq_emit ht1 ht2) ht3) ht4) ht5
  exact ⟨_, hall.1, by simpa only [List.nil_append, List.append_nil] using hall.2⟩

private theorem ts_phase4_w_loop (M : ClockedSpaceTimeTM) (c d : Nat) (x : List Bool)
    (u v : Nat) (hu : u < 2 ^ tsNodeBits M c d x.length) (hv : v < 2 ^ tsNodeBits M c d x.length) :
    let B := tsNodeBits M c d x.length; let W := tsWidth c d x.length
    let z := tsBitsTape (tsBitsOfNat B 0)
    let bu := tsBitsTape (tsBitsOfNat B u); let bv := tsBitsTape (tsBitsOfNat B v)
    let fw : Fin (tsNumNodes M c d x.length) → Bool := fun w => tsRelPred M W x u v w.val
    ∃ t : Nat,
      (∀ s ≤ t, ∀ i, ((tsMT M c d).runSteps x s
          ⟨tsToNat (M := M) (c := c) (d := d) (.act (.relSweep true {} 0 0 0 0 0 0)), 0,
            vec5 1 1 1 1 1, vec5 bu bv z (fun _ => 0) (tsMapTape M c d x.length)⟩).1.workHeads i ≤
          tsMaxH M c d x.length) ∧
        (tsMT M c d).runSteps x t
          ⟨tsToNat (M := M) (c := c) (d := d) (.act (.relSweep true {} 0 0 0 0 0 0)), 0,
            vec5 1 1 1 1 1, vec5 bu bv z (fun _ => 0) (tsMapTape M c d x.length)⟩ =
          (⟨tsToNat (M := M) (c := c) (d := d) (tsJumpRet M c d 5), 0, vec5 1 1 1 1 1,
            vec5 bu bv z (fun _ => 0) (tsMapTape M c d x.length)⟩, List.ofFn fw) := by
  intro B W z bu bv fw
  set maxH := tsMaxH M c d x.length
  have hbm := ts_maxH_bounds M c d x.length
  have h1m : 1 ≤ maxH := by have : 1 ≤ tsLogLen x.length := Nat.succ_pos _; dsimp only [maxH]; omega
  have hloop : ∀ k w : Nat, k + w = 2 ^ B → w < 2 ^ B →
      ∃ t : Nat,
        (∀ s ≤ t, ∀ i, ((tsMT M c d).runSteps x s
            ⟨tsToNat (M := M) (c := c) (d := d) (.act (.relSweep true {} 0 0 0 0 0 0)), 0,
              vec5 1 1 1 1 1,
              vec5 bu bv (tsBitsTape (tsBitsOfNat B w)) (fun _ => 0) (tsMapTape M c d x.length)⟩).1.workHeads i ≤
              maxH) ∧
          (tsMT M c d).runSteps x t
            ⟨tsToNat (M := M) (c := c) (d := d) (.act (.relSweep true {} 0 0 0 0 0 0)), 0,
              vec5 1 1 1 1 1,
              vec5 bu bv (tsBitsTape (tsBitsOfNat B w)) (fun _ => 0) (tsMapTape M c d x.length)⟩ =
            (⟨tsToNat (M := M) (c := c) (d := d) (tsJumpRet M c d 5), 0, vec5 1 1 1 1 1,
              vec5 bu bv z (fun _ => 0) (tsMapTape M c d x.length)⟩, (List.ofFn fw).drop w) := by
    intro k; induction k with
    | zero => intro w hk hw; omega
    | succ k ih =>
        intro w hk hw
        have huN : u < tsNumNodes M c d x.length := hu
        have hvN : v < tsNumNodes M c d x.length := hv
        have hwN : w < tsNumNodes M c d x.length := hw
        obtain ⟨t1, ht1⟩ := ts_relNode_sim M c d x maxH u v w huN hvN hwN hbm.1
        rw [tsIncBits_spec B w hw] at ht1
        have hlen_f : (List.ofFn fw).length = 2 ^ B := by rw [List.length_ofFn]; rfl
        have hdrop_w := List.getElem_cons_drop (as := List.ofFn fw) (i := w) (by rw [hlen_f]; exact hw)
        simp only [List.getElem_ofFn] at hdrop_w
        by_cases hlt : w + 1 < 2 ^ B
        · simp only [hlt, ↓reduceIte, Bool.false_eq_true] at ht1
          have hjmp : tsJumpRet M c d 4 = (.act (.relSweep true {} 0 0 0 0 0 0) : TsSt M c d) := rfl
          rw [hjmp] at ht1
          obtain ⟨t2, ht2⟩ := ih (w + 1) (by omega) hlt
          have h12 := ts_seq_emit ht1 ht2
          rw [← hdrop_w]
          exact ⟨_, h12.1, h12.2⟩
        · have hk0 : k = 0 := by omega
          subst hk0
          simp only [hlt, ↓reduceIte] at ht1
          have hnil : (List.ofFn fw).drop (w + 1) = [] :=
            List.drop_of_length_le (by rw [hlen_f]; omega)
          rw [hnil] at hdrop_w
          rw [← hdrop_w]
          exact ⟨t1, ht1.1, ht1.2⟩
  simpa using hloop (2 ^ B) 0 (by omega) (Nat.pow_pos (by decide))

private theorem ts_phase4_v_loop (M : ClockedSpaceTimeTM) (c d : Nat) (x : List Bool)
    (u : Nat) (hu : u < 2 ^ tsNodeBits M c d x.length) :
    let B := tsNodeBits M c d x.length; let W := tsWidth c d x.length
    let z := tsBitsTape (tsBitsOfNat B 0); let bu := tsBitsTape (tsBitsOfNat B u)
    let fv : Fin (tsNumNodes M c d x.length) → List Bool := fun v =>
      List.ofFn (fun w : Fin (tsNumNodes M c d x.length) => tsRelPred M W x u v.val w.val)
    ∃ t : Nat,
      (∀ s ≤ t, ∀ i, ((tsMT M c d).runSteps x s
          ⟨tsToNat (M := M) (c := c) (d := d) (.act (.relSweep true {} 0 0 0 0 0 0)), 0,
            vec5 1 1 1 1 1, vec5 bu z z (fun _ => 0) (tsMapTape M c d x.length)⟩).1.workHeads i ≤
          tsMaxH M c d x.length) ∧
        (tsMT M c d).runSteps x t
          ⟨tsToNat (M := M) (c := c) (d := d) (.act (.relSweep true {} 0 0 0 0 0 0)), 0,
            vec5 1 1 1 1 1, vec5 bu z z (fun _ => 0) (tsMapTape M c d x.length)⟩ =
          (⟨tsToNat (M := M) (c := c) (d := d) (tsJumpRet M c d 6), 0, vec5 1 1 1 1 1,
            vec5 bu z z (fun _ => 0) (tsMapTape M c d x.length)⟩, (List.ofFn fv).flatten) := by
  intro B W z bu fv
  set maxH := tsMaxH M c d x.length
  have hbm := ts_maxH_bounds M c d x.length
  have h1m : 1 ≤ maxH := by have : 1 ≤ tsLogLen x.length := Nat.succ_pos _; dsimp only [maxH]; omega
  have hloop : ∀ k v : Nat, k + v = 2 ^ B → v < 2 ^ B →
      ∃ t : Nat,
        (∀ s ≤ t, ∀ i, ((tsMT M c d).runSteps x s
            ⟨tsToNat (M := M) (c := c) (d := d) (.act (.relSweep true {} 0 0 0 0 0 0)), 0,
              vec5 1 1 1 1 1,
              vec5 bu (tsBitsTape (tsBitsOfNat B v)) z (fun _ => 0) (tsMapTape M c d x.length)⟩).1.workHeads i ≤
              maxH) ∧
          (tsMT M c d).runSteps x t
            ⟨tsToNat (M := M) (c := c) (d := d) (.act (.relSweep true {} 0 0 0 0 0 0)), 0,
              vec5 1 1 1 1 1,
              vec5 bu (tsBitsTape (tsBitsOfNat B v)) z (fun _ => 0) (tsMapTape M c d x.length)⟩ =
            (⟨tsToNat (M := M) (c := c) (d := d) (tsJumpRet M c d 6), 0, vec5 1 1 1 1 1,
              vec5 bu z z (fun _ => 0) (tsMapTape M c d x.length)⟩,
              ((List.ofFn fv).drop v).flatten) := by
    intro k; induction k with
    | zero => intro v hk hv; omega
    | succ k ih =>
        intro v hk hv
        obtain ⟨t1, ht1⟩ := ts_phase4_w_loop M c d x u v hu hv
        have hinc := ts_inc_sim (M := M) (c := c) (d := d) (x := x) (maxH := maxH)
          1 4 6 0 (vec5 1 1 1 1 1)
          (vec5 bu (tsBitsTape (tsBitsOfNat B v)) z (fun _ => 0) (tsMapTape M c d x.length))
          B v hv (by rw [ts_updH1_vec5]; exact vec5_le_of h1m h1m h1m h1m h1m) hbm.1
        obtain ⟨tinc, htinc⟩ := hinc
        rw [ts_updH1_vec5, ts_updT1_vec5, ts_updT1_vec5, tsIncBits_spec B v hv] at htinc
        have h5 : tsJumpRet M c d 5 = (.act (.incTape 1 4 6) : TsSt M c d) := rfl
        rw [h5] at ht1
        have h1i := ts_seq_emit ht1 htinc
        have hlen_f : (List.ofFn fv).length = 2 ^ B := by rw [List.length_ofFn]; rfl
        have hdrop_v := List.getElem_cons_drop (as := List.ofFn fv) (i := v) (by rw [hlen_f]; exact hv)
        simp only [List.getElem_ofFn] at hdrop_v
        by_cases hlt : v + 1 < 2 ^ B
        · simp only [hlt, ↓reduceIte, Bool.false_eq_true] at h1i
          have hjmp : tsJumpRet M c d 4 = (.act (.relSweep true {} 0 0 0 0 0 0) : TsSt M c d) := rfl
          rw [hjmp] at h1i
          obtain ⟨t2, ht2⟩ := ih (v + 1) (by omega) hlt
          have h12 := ts_seq_emit h1i ht2
          rw [← hdrop_v, List.flatten_cons]
          exact ⟨_, h12.1, by simpa only [List.append_nil, List.nil_append] using h12.2⟩
        · have hk0 : k = 0 := by omega
          subst hk0
          simp only [hlt, ↓reduceIte] at h1i
          have hnil : (List.ofFn fv).drop (v + 1) = [] :=
            List.drop_of_length_le (by rw [hlen_f]; omega)
          rw [hnil] at hdrop_v
          rw [← hdrop_v, List.flatten_cons, List.flatten_nil, List.append_nil]
          exact ⟨_, h1i.1, by simpa only [List.append_nil, List.nil_append] using h1i.2⟩
  simpa using hloop (2 ^ B) 0 (by omega) (Nat.pow_pos (by decide))

private theorem ts_phase4_sim (M : ClockedSpaceTimeTM) (c d : Nat) (x : List Bool)
    (k u : Nat) (hk : k + u = 2 ^ tsNodeBits M c d x.length) (hu : u < 2 ^ tsNodeBits M c d x.length) :
    let B := tsNodeBits M c d x.length; let W := tsWidth c d x.length
    let z := tsBitsTape (tsBitsOfNat B 0)
    let fu : Fin (tsNumNodes M c d x.length) → List Bool := fun u' =>
      (List.ofFn fun v : Fin (tsNumNodes M c d x.length) =>
        List.ofFn fun w : Fin (tsNumNodes M c d x.length) => tsRelPred M W x u'.val v.val w.val).flatten
    ∃ t : Nat,
      (∀ s ≤ t, ∀ i, ((tsMT M c d).runSteps x s
          ⟨tsToNat (M := M) (c := c) (d := d) (.act (.relSweep true {} 0 0 0 0 0 0)), 0,
            vec5 1 1 1 1 1,
            vec5 (tsBitsTape (tsBitsOfNat B u)) z z (fun _ => 0) (tsMapTape M c d x.length)⟩).1.workHeads i ≤
            tsMaxH M c d x.length) ∧
        (tsMT M c d).runSteps x t
          ⟨tsToNat (M := M) (c := c) (d := d) (.act (.relSweep true {} 0 0 0 0 0 0)), 0,
            vec5 1 1 1 1 1,
            vec5 (tsBitsTape (tsBitsOfNat B u)) z z (fun _ => 0) (tsMapTape M c d x.length)⟩ =
          (⟨1, 0, vec5 1 1 1 1 1, vec5 z z z (fun _ => 0) (tsMapTape M c d x.length)⟩,
            ((List.ofFn fu).drop u).flatten) := by
  intro B W z fu
  set maxH := tsMaxH M c d x.length
  have hbm := ts_maxH_bounds M c d x.length
  have h1m : 1 ≤ maxH := by have : 1 ≤ tsLogLen x.length := Nat.succ_pos _; dsimp only [maxH]; omega
  induction k generalizing u with
  | zero => omega
  | succ k ih =>
      obtain ⟨t1, ht1⟩ := ts_phase4_v_loop M c d x u hu
      have hinc := ts_inc_sim (M := M) (c := c) (d := d) (x := x) (maxH := maxH)
        0 4 7 0 (vec5 1 1 1 1 1)
        (vec5 (tsBitsTape (tsBitsOfNat B u)) z z (fun _ => 0) (tsMapTape M c d x.length))
        B u hu (by rw [ts_updH0_vec5]; exact vec5_le_of h1m h1m h1m h1m h1m) hbm.1
      obtain ⟨tinc, htinc⟩ := hinc
      rw [ts_updH0_vec5, ts_updT0_vec5, ts_updT0_vec5, tsIncBits_spec B u hu] at htinc
      have h6 : tsJumpRet M c d 6 = (.act (.incTape 0 4 7) : TsSt M c d) := rfl
      rw [h6] at ht1
      have h1i := ts_seq_emit ht1 htinc
      have hlen_f : (List.ofFn fu).length = 2 ^ B := by rw [List.length_ofFn]; rfl
      have hdrop_u := List.getElem_cons_drop (as := List.ofFn fu) (i := u) (by rw [hlen_f]; exact hu)
      simp only [List.getElem_ofFn] at hdrop_u
      by_cases hlt : u + 1 < 2 ^ B
      · simp only [hlt, ↓reduceIte, Bool.false_eq_true] at h1i
        have hjmp : tsJumpRet M c d 4 = (.act (.relSweep true {} 0 0 0 0 0 0) : TsSt M c d) := rfl
        rw [hjmp] at h1i
        obtain ⟨t2, ht2⟩ := ih (u + 1) (by omega) hlt
        have h12 := ts_seq_emit h1i ht2
        rw [← hdrop_u, List.flatten_cons]
        exact ⟨_, h12.1, by simpa only [List.append_nil, List.nil_append] using h12.2⟩
      · have hk0 : k = 0 := by dsimp only [B] at hlt; omega
        subst hk0
        simp only [hlt, ↓reduceIte] at h1i
        have h7 : tsToNat (tsJumpRet M c d 7) = 1 := rfl
        rw [h7] at h1i
        have hnil : (List.ofFn fu).drop (u + 1) = [] :=
          List.drop_of_length_le (by rw [hlen_f]; omega)
        rw [hnil] at hdrop_u
        rw [← hdrop_u, List.flatten_cons, List.flatten_nil, List.append_nil]
        exact ⟨_, h1i.1, by simpa only [List.append_nil, List.nil_append] using h1i.2⟩

private theorem list_ofFn_add {α : Type} (a b : Nat) (f : Fin (a + b) → α) :
    List.ofFn f =
      List.ofFn (fun i : Fin a => f ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right a b)⟩) ++
      List.ofFn (fun j : Fin b => f ⟨a + j.val, Nat.add_lt_add_left j.isLt a⟩) := by
  refine List.ext_getElem (by simp) fun k hk _ => ?_
  simp only [List.length_ofFn] at hk
  rw [List.getElem_ofFn, List.getElem_append]
  by_cases hka : k < a
  · simp [hka, List.getElem_ofFn]
  · have hge : a ≤ k := by omega
    simp [hka, List.getElem_ofFn, show a + (k - a) = k by omega]

private theorem list_ofFn_mul {α : Type} (a b : Nat) (f : Fin (a * b) → α) :
    List.ofFn f =
      (List.ofFn fun i : Fin a => List.ofFn fun j : Fin b =>
        f ⟨i.val * b + j.val, by nlinarith [i.isLt, j.isLt]⟩).flatten := by
  induction a with
  | zero => simp
  | succ a ih =>
      let g : Fin (b + a * b) → α := fun idx =>
        f ⟨idx.val, Nat.lt_of_lt_of_eq idx.isLt (by rw [Nat.succ_mul, Nat.add_comm])⟩
      have hfg : List.ofFn f = List.ofFn g := by
        refine List.ext_getElem (by simp [Nat.succ_mul, Nat.add_comm]) fun k hk _ => ?_
        simp [g]
      rw [hfg, list_ofFn_add b (a * b) g, List.ofFn_succ, List.flatten_cons]
      congr 1
      · refine List.ext_getElem (by simp) fun j hj _ => by simp [g]
      · have hsub := ih (fun idx => f ⟨b + idx.val, by rw [Nat.succ_mul]; have := idx.isLt; omega⟩)
        rw [hsub]
        congr 1
        refine List.ext_getElem (by simp) fun i hi _ => ?_
        simp only [List.getElem_ofFn]
        refine List.ext_getElem (by simp) fun j hj _ => ?_
        simp [show b + (i * b + j) = (i + 1) * b + j by ring]

private theorem encodePathSystem_R_flatten {N : Nat} (hN : 0 < N) (R : Fin N → Fin N → Fin N → Bool) :
    (List.ofFn fun u : Fin N =>
      (List.ofFn fun v : Fin N => List.ofFn fun w : Fin N => R u v w).flatten).flatten =
    List.ofFn fun idx : Fin (N * N * N) =>
      let u : Fin N := ⟨idx.val / (N * N), Nat.div_lt_of_lt_mul idx.isLt⟩
      let rem := idx.val % (N * N)
      let v : Fin N := ⟨rem / N, Nat.div_lt_of_lt_mul (Nat.mod_lt idx.val (Nat.mul_pos hN hN))⟩
      let w : Fin N := ⟨rem % N, Nat.mod_lt rem hN⟩
      R u v w := by
  symm
  let F : Fin (N * (N * N)) → Bool := fun idx =>
    let u : Fin N := ⟨idx.val / (N * N), Nat.div_lt_of_lt_mul
      (Nat.lt_of_lt_of_eq idx.isLt (Nat.mul_assoc N N N).symm)⟩
    let rem := idx.val % (N * N)
    let v : Fin N := ⟨rem / N, Nat.div_lt_of_lt_mul (Nat.mod_lt idx.val (Nat.mul_pos hN hN))⟩
    let w : Fin N := ⟨rem % N, Nat.mod_lt rem hN⟩
    R u v w
  have hre : List.ofFn (fun idx : Fin (N * N * N) =>
      let u : Fin N := ⟨idx.val / (N * N), Nat.div_lt_of_lt_mul idx.isLt⟩
      let rem := idx.val % (N * N)
      let v : Fin N := ⟨rem / N, Nat.div_lt_of_lt_mul (Nat.mod_lt idx.val (Nat.mul_pos hN hN))⟩
      let w : Fin N := ⟨rem % N, Nat.mod_lt rem hN⟩
      R u v w) = List.ofFn F := by
    refine List.ext_getElem (by simp [Nat.mul_assoc]) fun k hk _ => ?_
    simp [F]
  rw [hre, list_ofFn_mul N (N * N) F]
  congr 2; funext u
  rw [list_ofFn_mul N N]
  congr 2; funext v
  congr 1; funext w
  dsimp only [F]
  have hvw : v.val * N + w.val < N * N := by nlinarith [v.isLt, w.isLt]
  have h1 : (u.val * (N * N) + (v.val * N + w.val)) / (N * N) = u.val := by
    rw [Nat.mul_comm u.val (N * N), Nat.mul_add_div (Nat.mul_pos hN hN),
      Nat.div_eq_of_lt hvw, Nat.add_zero]
  have h2 : (u.val * (N * N) + (v.val * N + w.val)) % (N * N) = v.val * N + w.val := by
    rw [Nat.mul_comm u.val (N * N), Nat.mul_add_mod, Nat.mod_eq_of_lt hvw]
  have h3 : (v.val * N + w.val) / N = v.val := by
    rw [Nat.mul_comm v.val N, Nat.mul_add_div hN, Nat.div_eq_of_lt w.isLt, Nat.add_zero]
  have h4 : (v.val * N + w.val) % N = w.val := by
    rw [Nat.mul_comm v.val N, Nat.mul_add_mod, Nat.mod_eq_of_lt w.isLt]
  have hu_eq : ∀ p, (⟨(u.val * (N * N) + (v.val * N + w.val)) / (N * N), p⟩ : Fin N) = u :=
    fun _ => Fin.ext h1
  have hv_eq : ∀ p, (⟨((u.val * (N * N) + (v.val * N + w.val)) % (N * N)) / N, p⟩ : Fin N) = v :=
    fun _ => Fin.ext (by dsimp only; rw [h2, h3])
  have hw_eq : ∀ p, (⟨((u.val * (N * N) + (v.val * N + w.val)) % (N * N)) % N, p⟩ : Fin N) = w :=
    fun _ => Fin.ext (by dsimp only; rw [h2, h4])
  rw [hu_eq _, hv_eq _, hw_eq _]

private theorem tsMT_computes (M : ClockedSpaceTimeTM) (c d : Nat) :
    (tsMT M c d).Computes (tsMaxH M c d) (fun x => encodePathSystem (stToPathSystem M c d x)) := by
  intro x
  obtain ⟨t1, h1⟩ := ts_setup_phase1_sim M c d x
  obtain ⟨t2, h2⟩ := ts_phase23_sim M c d x false
  obtain ⟨t3, h3⟩ := ts_phase23_sim M c d x true
  obtain ⟨t4, h4⟩ := ts_phase4_sim M c d x (2 ^ tsNodeBits M c d x.length) 0
    (Nat.add_zero _) (Nat.pow_pos (by decide))
  simp only [Bool.false_eq_true, ↓reduceIte, List.drop_zero] at h2 h3 h4
  have hall := ts_seq_emit (ts_seq_emit (ts_seq_emit h1 h2) h3) h4
  refine ⟨_, hall.1, by rw [hall.2], ?_⟩
  rw [hall.2]
  dsimp only [encodePathSystem]
  have hN : 0 < tsNumNodes M c d x.length := Nat.pow_pos (by decide)
  rw [encodePathSystem_R_flatten hN]
  simp only [hN, ↓reduceDIte, List.append_assoc, List.cons_append]
  rfl

/-- **Bit-Sliced `O(log n)`-Space Reduction `stToPathSystem_logSpaceRed`:**
For any `ClockedSpaceTimeTM` `M` deciding `L` in simultaneous space and time `c * (n + 2) ^ d`,
the canonical map `x ↦ encodePathSystem (stToPathSystem M c d x)` is computed by a genuine
deterministic `O(log n)`-work-space transducer (`ClockedLogSpaceFn`) and constitutes a uniform
`ClockedLogSpaceRed L solvablePathSystemsLang`. -/
theorem stToPathSystem_logSpaceRed (M : ClockedSpaceTimeTM) (c d : Nat) {L : List Bool → Bool}
    (hdec : M.Decides (fun n => c * (n + 2) ^ d) (fun n => c * (n + 2) ^ d) L) :
    ClockedLogSpaceFn (fun x => encodePathSystem (stToPathSystem M c d x)) ∧
      ClockedLogSpaceRed L solvablePathSystemsLang := by
  have hfn : ClockedLogSpaceFn (fun x => encodePathSystem (stToPathSystem M c d x)) :=
    ⟨compileMultiTapeToClockedTransducer (tsMT M c d),
      3 * (c + 2 * d + 6) + tsQBits M + tsABits M + 2,
      compileMultiTape_computes (tsMT_computes M c d)⟩
  refine ⟨hfn, fun x => encodePathSystem (stToPathSystem M c d x), hfn, fun x => ?_⟩
  apply Bool.eq_iff_iff.mpr
  rw [solvablePathSystemsLang_encode, stToPathSystem_iff hdec x]

/-! ### Block E: Clocked Cook (1974) Completeness & Anti-Collapse Flagships -/

/-- **Cook (1974) Flagship 1 (`clocked_cook74_path_systems_p_complete`):**
`SOLVABLE PATH SYSTEMS` (`Cook74PCompletenessAndTradeoffTheorem.solvablePathSystemsLang`) lies in
`ClockedInP_SpaceTime` (`DTIME_SPACE(poly, poly)`) and every language in `ClockedInP_SpaceTime`
log-space reduces to it via `stToPathSystem_logSpaceRed`. -/
theorem clocked_cook74_path_systems_p_complete :
    ClockedInP_SpaceTime solvablePathSystemsLang ∧
      ∀ L : List Bool → Bool, ClockedInP_SpaceTime L → ClockedLogSpaceRed L solvablePathSystemsLang :=
  ⟨clocked_solvablePathSystems_in_P_SpaceTime, fun _ ⟨_, _, M, hdec⟩ =>
    (stToPathSystem_logSpaceRed M _ _ hdec).2⟩

/-- **Cook (1974) Flagship 2 (`clocked_cook74_path_systems_in_logspace_iff_p_eq_l`):**
Exact unconditional log-space and polylog-space completeness collapse characterization:
1. `SOLVABLE PATH SYSTEMS ∈ ClockedInL ↔ (∀ L, ClockedInP_SpaceTime L ↔ ClockedInL L)`.
2. For every `k ≥ 1`, `SOLVABLE PATH SYSTEMS ∈ DSPACE(log^k n) → P ⊆ DSPACE(log^k n)`. -/
theorem clocked_cook74_path_systems_in_logspace_iff_p_eq_l :
    (ClockedInL solvablePathSystemsLang ↔
      ∀ L : List Bool → Bool, ClockedInP_SpaceTime L ↔ ClockedInL L) ∧
    (∀ k : Nat, 1 ≤ k →
      ClockedInDSPACEPolyLog k solvablePathSystemsLang →
      ∀ L : List Bool → Bool, ClockedInP_SpaceTime L → ClockedInDSPACEPolyLog k L) := by
  have hcomp := clocked_cook74_path_systems_p_complete
  refine ⟨⟨fun hPS L => ⟨fun hP => clocked_logSpaceRed_closed_L (hcomp.2 L hP) hPS,
      clocked_inL_subset_inSC_subset_inP_SpaceTime.2.2 L⟩,
      fun heq => (heq solvablePathSystemsLang).mp hcomp.1⟩,
    fun k hk hPS L hP => clocked_logSpaceRed_closed_dspace_polylog hk (hcomp.2 L hP) hPS⟩

/-- **Cook (1974) Flagship 3 (`clocked_cook74_path_systems_in_sc_iff_p_eq_sc`):**
Exact Steve's Class (`SC`) completeness collapse characterization:
`SOLVABLE PATH SYSTEMS ∈ ClockedInSC ↔ (∀ L, ClockedInP_SpaceTime L ↔ ClockedInSC L)`. -/
theorem clocked_cook74_path_systems_in_sc_iff_p_eq_sc :
    ClockedInSC solvablePathSystemsLang ↔
      ∀ L : List Bool → Bool, ClockedInP_SpaceTime L ↔ ClockedInSC L := by
  have hcomp := clocked_cook74_path_systems_p_complete
  exact ⟨fun hPS L => ⟨fun hP => clocked_logSpaceRed_closed_SC (hcomp.2 L hP) hPS,
      clocked_inL_subset_inSC_subset_inP_SpaceTime.2.1 L⟩,
    fun heq => (heq solvablePathSystemsLang).mp hcomp.1⟩

/-- **Cook (1974) Flagship 4 (`cook74_marking_pebble_barrier_vs_logspace_preserved`):**
Synthesizes the restored clocked Cook (1974) results while preserving every genuine mathematical
result and open frontier:
1. Preserves Cook's unconditional `Ω(√n)` marking-machine pebble lower bound and super-polylogarithmic
   marking barrier (`cook74_marking_pebble_barrier_vs_logspace`).
2. Preserves unconditional Cantor tally anti-collapse and `T = 0` blindness across
   `ClockedInP_SpaceTime`, `ClockedInSC`, and `ClockedInL` (`clocked_cook74_anti_collapse`).
3. Preserves classical excluded-middle open status on `P = L` and `P = SC`, equivalently indexed
   by `SOLVABLE PATH SYSTEMS`. -/
theorem cook74_marking_pebble_barrier_vs_logspace_preserved :
    ((∀ (h : Nat) (strat : MarkingStrategy (pyramidPS h)),
        PebblesTarget (pyramidPS h) strat →
        h + 1 ≤ strat.pebSpace ∧ pyramidSize h ≤ strat.pebSpace ^ 2) ∧
      (∀ C k : Nat, ∃ h : Nat, ∀ strat : MarkingStrategy (pyramidPS h),
        PebblesTarget (pyramidPS h) strat →
        C * (Nat.log 2 (pyramidSize h + 2) + 1) ^ k < strat.pebSpace ∧
        C * (Nat.log 2 (pyramidSize h + 2) + 1) ^ k <
          strat.pebSpace * (Nat.log 2 (pyramidSize h) + 1))) ∧
    ((∃ f : Nat → Bool, ¬ ClockedInP_SpaceTime (fun x => f x.length) ∧
        ¬ ClockedInSC (fun x => f x.length) ∧ ¬ ClockedInL (fun x => f x.length)) ∧
      (∃ L : List Bool → Bool, ¬ ClockedInP_SpaceTime L) ∧
      (∀ (S : Nat → Nat) (L : List Bool → Bool),
        (∃ x y : List Bool, L x ≠ L y) → ¬ ClockedDTIME_SPACE (fun _ => 0) S L)) ∧
    ((ClockedInL solvablePathSystemsLang ↔
        ∀ L : List Bool → Bool, ClockedInP_SpaceTime L ↔ ClockedInL L) ∧
      (ClockedInSC solvablePathSystemsLang ↔
        ∀ L : List Bool → Bool, ClockedInP_SpaceTime L ↔ ClockedInSC L) ∧
      ((∀ L : List Bool → Bool, ClockedInP_SpaceTime L ↔ ClockedInL L) ∨
        ¬ ∀ L : List Bool → Bool, ClockedInP_SpaceTime L ↔ ClockedInL L) ∧
      ((∀ L : List Bool → Bool, ClockedInP_SpaceTime L ↔ ClockedInSC L) ∨
        ¬ ∀ L : List Bool → Bool, ClockedInP_SpaceTime L ↔ ClockedInSC L)) :=
  ⟨cook74_marking_pebble_barrier_vs_logspace, clocked_cook74_anti_collapse,
    clocked_cook74_path_systems_in_logspace_iff_p_eq_l.1,
    clocked_cook74_path_systems_in_sc_iff_p_eq_sc,
    Classical.em _, Classical.em _⟩

end Cook74StToPathSystemAndFlagships

end PNP.ClockedCook74ReductionCore
