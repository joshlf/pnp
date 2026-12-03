/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.NisanStochasticMatrixPowerCore
import PNP.NisanHashAveragingApproximationCore

/-!
# Nisan (1994) Deterministic `SC²` Simulator & Main Derandomization Theorems (`RL ⊆ BPL ⊆ SC²`)

Completes the constructive simulation of any `RLMachine` by an explicit `O(log² n)`-space,
`poly(n)`-time `SCMachine` (`nisanSCMachine`), proving `nisan_1994_bpl_and_rl_subset_sc2`,
`quasipolynomial_dominates_polynomial`, and `nisan94_vs_savitch_and_nisan92_contrast`.
-/

set_option autoImplicit false

namespace PNP.NisanRLInSC

open PNP.VLVNLSecondOrder
open PNP.ParisWilkieAC0FregeIndependence (Word)
private theorem lt_ne {a b c : Nat} (h : a ≤ b) (hlt : b < c) : a ≠ c := ne_of_lt (lt_of_le_of_lt h hlt)
private theorem hc1_ne {j0 a b c : Nat} (h : j0 ≤ a ∨ j0 = b) (h1 : a < c) (h2 : b ≠ c) : j0 ≠ c := by
  rcases h with h | rfl <;> [exact lt_ne h h1; exact h2]
private def scPadSetPC (progLen i nxt : Nat) : SCBlock := scDet (.setConst rPadPC (if nxt < progLen then nxt else i))
private def scDetRegStep (progLen i dst : Nat) (mkOp : Nat → LSInstr) (nxt : Nat) : SCBlock := scSeqList
    [ scDet mkOp, scDet (.divMod rPadIdx (48 + dst) (48 + dst) rBold), scPadSetPC progLen i nxt ]
private def scPadDetArm (progLen i : Nat) : LSInstr → SCBlock
  | .setConst d v nxt => scDetRegStep progLen i d (.setConst (48 + d) v) nxt
  | .setLen d nxt => scDetRegStep progLen i d (.setLen (48 + d)) nxt
  | .copy d src nxt => scDetRegStep progLen i d (.copy (48 + d) (48 + src)) nxt
  | .inc d nxt => scDetRegStep progLen i d (.inc (48 + d)) nxt
  | .dec d nxt => scDetRegStep progLen i d (.dec (48 + d)) nxt
  | .add d a b nxt => scDetRegStep progLen i d (.add (48 + d) (48 + a) (48 + b)) nxt
  | .mul d a b nxt => scDetRegStep progLen i d (.mul (48 + d) (48 + a) (48 + b)) nxt
  | .divMod q rm a b nxt =>
      scSeqList [ scDet (.divMod (48 + q) (48 + rm) (48 + a) (48 + b)), scDet (.divMod rPadIdx (48 + q) (48 + q) rBold),
        scDet (.divMod rPadIdx (48 + rm) (48 + rm) rBold), scPadSetPC progLen i nxt ]
  | .branchEq a b n1 n2 => .ifEq (48 + a) (48 + b) (scPadSetPC progLen i n1) (scPadSetPC progLen i n2)
  | .branchLt a b n1 n2 => .ifLt (48 + a) (48 + b) (scPadSetPC progLen i n1) (scPadSetPC progLen i n2)
  | .branchInput idx n1 n0 => .ifInput (48 + idx) (scPadSetPC progLen i n1) (scPadSetPC progLen i n0)
  | .halt _ => scSkip
private def scPadArm (M : RLMachine) (i : Nat) : SCBlock := match M.prog[i]? with
  | none => scSkip
  | some (.det ins) => scPadDetArm M.prog.length i ins
  | some (.coinBranch n0 n1) =>
      .ifEq rPadCoin rOne (scPadSetPC M.prog.length i n1) (scPadSetPC M.prog.length i n0)
private def scPadUnpack (r : Nat) : SCBlock := scSeqList
    [ scDet (.divMod rPadTmp rPadCoin rPopS rTwo), scDet (.divMod rPadPC rPadTmp rEvalU rBoldPow), scForRange r fun j
      => scDet (.divMod rPadTmp (48 + j) rPadTmp rBold) ]
private def scPadRepack (r : Nat) : SCBlock := scSeqList
    [ scDet (.copy rEvalU rPadPC), scForRange r fun j => .seq (scDet (.mul rEvalU rEvalU rBold)) (scDet (.add rEvalU
      rEvalU (48 + (r - 1 - j)))) ]
private def scPadStep1 (M : RLMachine) : SCBlock := .seq (scPadUnpack M.numRegs)
    (.seq (scDispatchFrom rPadPC rPadIdx (scPadArm M) 0 M.prog.length) (scPadRepack M.numRegs))
private theorem scBlock_valid_atom' {r off lim : Nat} {mk : Nat → SCInstr}
    (h : (mk (off + 1)).valid r lim = true) : (SCBlock.atom mk).Valid r off lim := by
  intro ins hins; simp only [scCompile, List.mem_singleton] at hins; subst hins; exact h
private theorem scV_sc {r d v o l} (hd : d < r) (ho : o + 1 < l) : (scDet (.setConst d v)).Valid r o l :=
  scBlock_valid_det (by simp [LSInstr.valid, hd, ho])
private theorem scV_sl {r d o l} (hd : d < r) (ho : o + 1 < l) : (scDet (.setLen d)).Valid r o l :=
  scBlock_valid_det (by simp [LSInstr.valid, hd, ho])
private theorem scV_cp {r d a o l} (hd : d < r) (ha : a < r) (ho : o + 1 < l) : (scDet (.copy d a)).Valid r o l :=
  scBlock_valid_det (by simp [LSInstr.valid, hd, ha, ho])
private theorem scV_inc {r d o l} (hd : d < r) (ho : o + 1 < l) : (scDet (.inc d)).Valid r o l :=
  scBlock_valid_det (by simp [LSInstr.valid, hd, ho])
private theorem scV_dec {r d o l} (hd : d < r) (ho : o + 1 < l) : (scDet (.dec d)).Valid r o l :=
  scBlock_valid_det (by simp [LSInstr.valid, hd, ho])
private theorem scV_add {r d a b o l} (hd : d < r) (ha : a < r) (hb : b < r) (ho : o + 1 < l) :
    (scDet (.add d a b)).Valid r o l := scBlock_valid_det (by simp [LSInstr.valid, hd, ha, hb, ho])
private theorem scV_mul {r d a b o l} (hd : d < r) (ha : a < r) (hb : b < r) (ho : o + 1 < l) :
    (scDet (.mul d a b)).Valid r o l := scBlock_valid_det (by simp [LSInstr.valid, hd, ha, hb, ho])
private theorem scV_dm {r q rm a b o l} (hq : q < r) (hrm : rm < r) (ha : a < r) (hb : b < r) (ho : o + 1 < l) :
    (scDet (.divMod q rm a b)).Valid r o l := scBlock_valid_det (by simp [LSInstr.valid, hq, hrm, ha, hb, ho])
private theorem scBlock_valid_padArm (M : RLMachine) (hM : M.WellFormed) {r : Nat} (hr : M.numRegs + 48 ≤ r) :
    ∀ i o l, o + (scPadArm M i).len < l → (scPadArm M i).Valid r o l := by
  intro i o l ho; have hr0 : ∀ x0, x0 < 48 → x0 < r := fun _ hx => Nat.lt_of_lt_of_le hx (by omega)
  have hvSetPC : ∀ nxt o' l', o' + 1 < l' → (scPadSetPC M.prog.length i nxt).Valid r o' l' :=
    fun _ _ _ h => scV_sc (hr0 rPadPC (by decide)) h
  cases hget : M.prog[i]? with
  | none => dsimp only [scPadArm] at ho ⊢; rw [hget] at ho ⊢; exact scBlock_valid_skip (by omega) ho
  | some ri =>
      have hwf := hM.2.2.2 ri (List.mem_of_getElem? hget)
      cases ri with
      | coinBranch n0 n1 =>
          dsimp only [scPadArm] at ho ⊢; rw [hget] at ho ⊢
          have hc : (SCBlock.ifEq rPadCoin rOne (scPadSetPC M.prog.length i n1)
              (scPadSetPC M.prog.length i n0)).len = 4 := rfl
          rw [hc] at ho; exact scBlock_valid_ifEq (by omega) (hr0 rPadCoin (by decide)) (hr0 rOne (by decide))
            (by rw [hc]; exact ho) (hvSetPC _ _ _ (by omega)) (hvSetPC _ _ _ (by change _ + 1 + 1 + 1 < l; omega))
      | det ins =>
          dsimp only [scPadArm, RLInstr.valid] at ho hwf ⊢; rw [hget] at ho ⊢
          have hStep : ∀ d mk nxt, d < M.numRegs → (∀ o' l', o' + 1 < l' → (scDet mk).Valid r o' l') →
              o + 3 < l → (scDetRegStep M.prog.length i d mk nxt).Valid r o l := fun d _ nxt hd hmk ho3 =>
            scBlock_valid_seq (hmk _ _ (by omega)) (scBlock_valid_seq
              (scV_dm (hr0 rPadIdx (by decide)) (by omega) (by omega) (hr0 rBold (by decide))
                (by dsimp [SCBlock.len, scDet]; omega))
              (hvSetPC nxt _ _ (by dsimp [SCBlock.len, scDet]; omega)))
          cases ins with
          | setConst d v nxt =>
            simp only [LSInstr.valid, Bool.and_eq_true, decide_eq_true_eq] at hwf
            exact hStep d (.setConst (48 + d) v) nxt hwf.1 (fun _ _ h => scV_sc (by omega) h) ho
          | setLen d nxt =>
            simp only [LSInstr.valid, Bool.and_eq_true, decide_eq_true_eq] at hwf
            exact hStep d (.setLen (48 + d)) nxt hwf.1 (fun _ _ h => scV_sl (by omega) h) ho
          | inc d nxt =>
            simp only [LSInstr.valid, Bool.and_eq_true, decide_eq_true_eq] at hwf
            exact hStep d (.inc (48 + d)) nxt hwf.1 (fun _ _ h => scV_inc (by omega) h) ho
          | dec d nxt =>
            simp only [LSInstr.valid, Bool.and_eq_true, decide_eq_true_eq] at hwf
            exact hStep d (.dec (48 + d)) nxt hwf.1 (fun _ _ h => scV_dec (by omega) h) ho
          | copy d src nxt =>
            simp only [LSInstr.valid, Bool.and_eq_true, decide_eq_true_eq] at hwf
            exact hStep d (.copy (48 + d) (48 + src)) nxt hwf.1.1 (fun _ _ h => scV_cp (by omega) (by omega) h) ho
          | add d a b nxt =>
            simp only [LSInstr.valid, Bool.and_eq_true, decide_eq_true_eq] at hwf
            exact hStep d (.add (48 + d) (48 + a) (48 + b)) nxt hwf.1.1.1
              (fun _ _ h => scV_add (by omega) (by omega) (by omega) h) ho
          | mul d a b nxt =>
            simp only [LSInstr.valid, Bool.and_eq_true, decide_eq_true_eq] at hwf
            exact hStep d (.mul (48 + d) (48 + a) (48 + b)) nxt hwf.1.1.1
              (fun _ _ h => scV_mul (by omega) (by omega) (by omega) h) ho
          | divMod q rm a b nxt =>
              simp only [LSInstr.valid, Bool.and_eq_true, decide_eq_true_eq] at hwf; dsimp only [scPadDetArm] at ho ⊢
              have h4 : (scSeqList [scDet (.divMod (48 + q) (48 + rm) (48 + a) (48 + b)),
                  scDet (.divMod rPadIdx (48 + q) (48 + q) rBold),
                  scDet (.divMod rPadIdx (48 + rm) (48 + rm) rBold), scPadSetPC M.prog.length i nxt]).len = 4 := rfl
              rw [h4] at ho; refine scBlock_valid_seq (scV_dm (by omega) (by omega) (by omega) (by omega) (by omega))
                (scBlock_valid_seq (scV_dm (hr0 rPadIdx (by decide)) (by omega) (by omega) (hr0 rBold (by decide))
                    (by dsimp [SCBlock.len, scDet]; omega))
                  (scBlock_valid_seq (scV_dm (hr0 rPadIdx (by decide)) (by omega) (by omega) (hr0 rBold (by decide))
                      (by dsimp [SCBlock.len, scDet]; omega))
                    (hvSetPC nxt _ _ (by dsimp [SCBlock.len, scDet]; omega))))
          | branchEq a b n1 n2 =>
              simp only [LSInstr.valid, Bool.and_eq_true, decide_eq_true_eq] at hwf; dsimp only [scPadDetArm] at ho ⊢
              have h4 : (SCBlock.ifEq (48 + a) (48 + b) (scPadSetPC M.prog.length i n1)
                  (scPadSetPC M.prog.length i n2)).len = 4 := rfl
              rw [h4] at ho; exact scBlock_valid_ifEq (by omega) (by omega) (by omega) (by rw [h4]; exact ho)
                (hvSetPC n1 _ _ (by omega)) (hvSetPC n2 _ _ (by change _ + 1 + 1 + 1 < l; omega))
          | branchLt a b n1 n2 =>
              simp only [LSInstr.valid, Bool.and_eq_true, decide_eq_true_eq] at hwf; dsimp only [scPadDetArm] at ho ⊢
              have h4 : (SCBlock.ifLt (48 + a) (48 + b) (scPadSetPC M.prog.length i n1)
                  (scPadSetPC M.prog.length i n2)).len = 4 := rfl
              rw [h4] at ho; exact scBlock_valid_ifLt (by omega) (by omega) (by omega) (by rw [h4]; exact ho)
                (hvSetPC n1 _ _ (by omega)) (hvSetPC n2 _ _ (by change _ + 1 + 1 + 1 < l; omega))
          | branchInput idx n1 n0 =>
              simp only [LSInstr.valid, Bool.and_eq_true, decide_eq_true_eq] at hwf; dsimp only [scPadDetArm] at ho ⊢
              have h4 : (SCBlock.ifInput (48 + idx) (scPadSetPC M.prog.length i n1)
                  (scPadSetPC M.prog.length i n0)).len = 4 := rfl
              rw [h4] at ho; exact scBlock_valid_ifInput (by omega) (by omega) (by rw [h4]; exact ho)
                (hvSetPC n1 _ _ (by omega)) (hvSetPC n0 _ _ (by change _ + 1 + 1 + 1 < l; omega))
          | halt _ => dsimp only [scPadDetArm] at ho ⊢; exact scBlock_valid_skip (by omega) ho
private theorem scBlock_valid_padStep1 (M : RLMachine) (hM : M.WellFormed) {r off lim : Nat} (hr : M.numRegs + 48 ≤ r)
    (hExit : off + (scPadStep1 M).len < lim) : (scPadStep1 M).Valid r off lim := by
  have hr0 : ∀ x0, x0 < 48 → x0 < r := fun _ hx => Nat.lt_of_lt_of_le hx (by omega)
  have hp2 := scBlock_len_pos (scDispatchFrom rPadPC rPadIdx (scPadArm M) 0 M.prog.length)
  have hp3 := scBlock_len_pos (scPadRepack M.numRegs); have hlen : (scPadStep1 M).len = (scPadUnpack M.numRegs).len +
      ((scDispatchFrom rPadPC rPadIdx (scPadArm M) 0 M.prog.length).len + (scPadRepack M.numRegs).len) := rfl
  rw [hlen] at hExit; refine scBlock_valid_seq ?_ (scBlock_valid_seq (scBlock_valid_dispatchFrom (by omega)
    (hr0 rPadPC (by decide)) (hr0 rPadIdx (by decide)) (scPadArm M) (scBlock_valid_padArm M hM hr) M.prog.length
    0 _ _ (by omega)) ?_)
  · have hu : (scPadUnpack M.numRegs).len = 1 + (1 + (scForRange M.numRegs
        fun j => scDet (.divMod rPadTmp (48 + j) rPadTmp rBold)).len) := rfl
    refine scBlock_valid_seq (scV_dm (hr0 rPadTmp (by decide)) (hr0 rPadCoin (by decide)) (hr0 rPopS (by decide))
        (hr0 rTwo (by decide)) (by rw [hu] at hExit; omega))
      (scBlock_valid_seq (scV_dm (hr0 rPadPC (by decide)) (hr0 rPadTmp (by decide)) (hr0 rEvalU (by decide))
          (hr0 rBoldPow (by decide)) (by dsimp [SCBlock.len, scDet]; rw [hu] at hExit; omega))
        (scBlock_valid_forRange (by omega) M.numRegs _ (fun _ _ _ _ ho =>
          scV_dm (hr0 rPadTmp (by decide)) (by omega) (hr0 rPadTmp (by decide)) (hr0 rBold (by decide)) ho)
          _ _ (by dsimp [SCBlock.len, scDet] at *; rw [hu] at hExit; omega)))
  · have hlenR : (scPadRepack M.numRegs).len = 1 + (scForRange M.numRegs fun j =>
        (scDet (.mul rEvalU rEvalU rBold)).seq (scDet (.add rEvalU rEvalU (48 + (M.numRegs - 1 - j))))).len := rfl
    rw [hlenR] at hExit
    refine scBlock_valid_seq (scV_cp (hr0 rEvalU (by decide)) (hr0 rPadPC (by decide)) (by omega))
      (scBlock_valid_forRange (by omega) M.numRegs _ (fun _ _ _ _ ho => scBlock_valid_seq
        (scV_mul (hr0 rEvalU (by decide)) (hr0 rEvalU (by decide)) (hr0 rBold (by decide))
          (by dsimp [SCBlock.len, scDet] at ho ⊢; omega))
        (scV_add (hr0 rEvalU (by decide)) (hr0 rEvalU (by decide)) (by omega)
          (by dsimp [SCBlock.len, scDet] at ho ⊢; omega)))
        _ _ (by dsimp [SCBlock.len, scDet] at hExit ⊢; omega))
private theorem scPadUnpack_spec (M : RLMachine) (hM : M.WellFormed) (S : SCMachine) (hRegs : S.numRegs = M.numRegs +
    48) (hExp : S.spaceExp = nisanSpaceExp M) (x : Word) {off : Nat} (hFits : SCFits S.prog off (scPadUnpack
    M.numRegs)) (hExit : off + (scPadUnpack M.numRegs).len < S.prog.length) (s : SCState) (hpc : s.pc = off) (hTwo :
    s.regs rTwo = 2) (hBold : s.regs rBold = lsRegBound M.spaceExp x.length) (hBP : s.regs rBoldPow = (lsRegBound
    M.spaceExp x.length) ^ M.numRegs) (u : Fin (M.configCount x.length)) (hu : s.regs rEvalU = u.val) {sd : Nat} (hsd
    : s.regs rPopS = sd) (hSD_B : sd < lsRegBound S.spaceExp x.length) : SCReachesBounded S x s (fun s' => s'.pc = off
    + (scPadUnpack M.numRegs).len ∧ s'.regs rPadPC = pcOf (lsRegBound M.spaceExp x.length) M.numRegs u.val ∧ s'.regs
    rPadCoin = sd % 2 ∧ (∀ j < M.numRegs, s'.regs (48 + j) = decodeRegs (lsRegBound M.spaceExp x.length) M.numRegs
    u.val j) ∧ (∀ j < 48, j ≠ rPadPC → j ≠ rPadCoin → j ≠ rPadTmp → s'.regs j = s.regs j) ∧ s'.keys = s.keys ∧ s'.stk
    = s.stk) (2 * M.numRegs + 4) := by
  let Bold := lsRegBound M.spaceExp x.length; let B := lsRegBound S.spaceExp x.length
  obtain ⟨_, h2Bold, hN_le, _, _, hm_e0, _, _, _, h1B⟩ := nisan_word_bounds M hM x.length
  have hB_e0 : M.configCount x.length < B := by
    have hexp : M.prog.length + M.spaceExp * M.numRegs ≤ nisanE0 M := by have := hM.2.1; dsimp [nisanE0]; nlinarith
    dsimp only [B]; rw [hExp]; exact lt_of_le_of_lt hN_le (lt_of_le_of_lt (Nat.pow_le_pow_right (by omega) hexp) hm_e0)
  have h2B : 2 < B := by
    have h1_le : 1 ≤ nisanE0 M := by dsimp [nisanE0]; omega
    dsimp only [B]; rw [hExp]
    exact lt_of_le_of_lt (by omega : 2 ≤ x.length + 2) (lt_of_le_of_lt (Nat.le_self_pow (by omega) _) hm_e0)
  have hBold_pos : 0 < Bold := lsRegBound_pos _ _; have hBP_pos : 0 < Bold ^ M.numRegs := Nat.pow_pos hBold_pos
  have hBP_ltB : Bold ^ M.numRegs < B := lt_of_le_of_lt
    (by simpa [RLMachine.configCount, lsConfigCount] using Nat.le_mul_of_pos_left (Bold ^ M.numRegs) hM.1) hB_e0
  have hu_ltB : u.val < B := lt_trans u.isLt hB_e0
  have hlen : (scPadUnpack M.numRegs).len = 1 + (1 + (M.numRegs + 1)) := by
    change 1 + (1 + (scForRange M.numRegs _).len) = _; rw [scForRange_unit_len _ (fun _ => rfl)]
  rw [hlen] at hExit ⊢
  obtain ⟨hf1, hf23⟩ := scFits_seq (hFits : SCFits S.prog off (.seq (scDet (.divMod rPadTmp rPadCoin rPopS rTwo))
    (.seq (scDet (.divMod rPadPC rPadTmp rEvalU rBoldPow))
      (scForRange M.numRegs fun j => scDet (.divMod rPadTmp (48 + j) rPadTmp rBold)))))
  rw [scDet_len] at hf23; obtain ⟨hf2, hf3⟩ := scFits_seq hf23; rw [scDet_len] at hf3
  have hk_lt : ∀ r0, r0 < 48 → r0 < S.numRegs := fun _ h => Nat.lt_of_lt_of_le h (by omega)
  have h1 := scReaches_detDivMod hf1 (by omega) s hpc (hk_lt _ (by decide)) (hk_lt _ (by decide)) (by decide)
    (by rw [hTwo]; decide) (by rw [hsd, hTwo]; exact lt_of_le_of_lt (Nat.div_le_self _ _) hSD_B)
    (by rw [hsd, hTwo]; exact lt_trans (Nat.mod_lt _ (by decide)) h2B)
  let P1 : SCState → Prop := fun s2 => s2.pc = off + 2 ∧ s2.regs rPadPC = pcOf Bold M.numRegs u.val ∧
    s2.regs rPadCoin = sd % 2 ∧ s2.regs rPadTmp = u.val % Bold ^ M.numRegs ∧ s2.regs rBold = Bold ∧
    (∀ j < 48, j ≠ rPadPC → j ≠ rPadCoin → j ≠ rPadTmp → s2.regs j = s.regs j) ∧ s2.keys = s.keys ∧ s2.stk = s.stk
  have h2 := scReaches_seq (R := P1) h1 fun s1 ⟨hp1, _, hC1, hne1, hk1, hs1⟩ => by
    have hu1 : s1.regs rEvalU = u.val := by rw [hne1 _ (by decide) (by decide), hu]
    have hBP1 : s1.regs rBoldPow = Bold ^ M.numRegs := by rw [hne1 _ (by decide) (by decide), hBP]
    exact scReaches_mono (scReaches_detDivMod hf2 (by omega) s1 hp1 (hk_lt _ (by decide)) (hk_lt _ (by decide))
      (by decide) (by rw [hBP1]; exact hBP_pos) (by rw [hu1, hBP1]; exact lt_of_le_of_lt (Nat.div_le_self _ _) hu_ltB)
      (by rw [hu1, hBP1]; exact lt_trans (Nat.mod_lt _ hBP_pos) hBP_ltB)) le_rfl
      fun s2 ⟨hp2, hPC2, hT2, hne2, hk2, hs2⟩ =>
        (⟨by omega, by rw [hPC2, hu1, hBP1]; rfl, by rw [hne2 _ (by decide) (by decide), hC1, hsd, hTwo],
          by rw [hT2, hu1, hBP1], by rw [hne2 _ (by decide) (by decide), hne1 _ (by decide) (by decide), hBold],
          fun j hj h1 h2 h3 => by rw [hne2 _ h1 h3, hne1 _ h3 h2], hk2.trans hk1, hs2.trans hs1⟩ : P1 s2)
  let Inv : Nat → (Nat → Nat) → List Nat → List (Nat × Nat) → Prop := fun i regs keys stk =>
    regs rPadPC = pcOf Bold M.numRegs u.val ∧ regs rPadCoin = sd % 2 ∧
    regs rPadTmp = (u.val % Bold ^ M.numRegs) / Bold ^ i ∧ regs rBold = Bold ∧
    (∀ j < i, regs (48 + j) = decodeRegs Bold M.numRegs u.val j) ∧
    (∀ j < 48, j ≠ rPadPC → j ≠ rPadCoin → j ≠ rPadTmp → regs j = s.regs j) ∧ keys = s.keys ∧ stk = s.stk
  have ⟨hrPadTmp_lt, hrPadPC_lt, hrPadCoin_lt, hrBold_lt⟩ :
      rPadTmp < 48 ∧ rPadPC < 48 ∧ rPadCoin < 48 ∧ rBold < 48 := by decide
  have h3 := scReaches_seq h2 fun s2 ⟨hp2, hPC2, hC2, hT2, hB2, hother2, hk2, hs2⟩ =>
    scReaches_forRange M.numRegs (fun j => scDet (.divMod rPadTmp (48 + j) rPadTmp rBold)) Inv 1
      (fun j hj o s3 hf3 hEx3 hp3 ⟨hPC3, hC3, hT3, hB3, hdig3, hother3, hk3, hs3⟩ => by
        have hq3 : (u.val % Bold ^ M.numRegs) / Bold ^ j / Bold < B :=
          lt_of_le_of_lt (Nat.div_le_self _ _)
            (lt_of_le_of_lt (Nat.div_le_self _ _) (lt_trans (Nat.mod_lt _ hBP_pos) hBP_ltB))
        have hrm3 : ((u.val % Bold ^ M.numRegs) / Bold ^ j) % Bold < B := by
          have h1r : Bold ≤ Bold ^ M.numRegs := by simpa using Nat.pow_le_pow_right hBold_pos (by omega : 1 ≤ M.numRegs)
          exact lt_trans (Nat.mod_lt _ hBold_pos) (lt_of_le_of_lt h1r hBP_ltB)
        refine scReaches_mono (scReaches_detDivMod hf3 (by dsimp [scDet] at hEx3; exact hEx3) s3 hp3
          (hk_lt _ (by decide)) (by omega) (by omega) (by rw [hB3]; exact hBold_pos)
          (by rw [hT3, hB3]; exact hq3) (by rw [hT3, hB3]; exact hrm3)) le_rfl
          fun sf ⟨hpf, hTf, hrf, hnef, hkf, hsf⟩ => by
            have hrem_eq : ((u.val % Bold ^ M.numRegs) / Bold ^ j) % Bold = decodeRegs Bold M.numRegs u.val j := by
              have hsplit : M.numRegs = j + (1 + (M.numRegs - 1 - j)) := by omega
              have hdvd : Bold ^ j * (Bold * Bold ^ (M.numRegs - 1 - j)) = Bold ^ M.numRegs := by
                conv_rhs => rw [hsplit, Nat.pow_add, Nat.pow_add, Nat.pow_one]
              have hu_eq : u.val = (u.val / Bold ^ M.numRegs * (Bold * Bold ^ (M.numRegs - 1 - j))) * Bold ^ j +
                  u.val % Bold ^ M.numRegs := by
                conv_lhs => rw [← Nat.div_add_mod u.val (Bold ^ M.numRegs)]
                rw [← hdvd]; ring
              have hdivj : u.val / Bold ^ j = u.val / Bold ^ M.numRegs * (Bold * Bold ^ (M.numRegs - 1 - j)) +
                  (u.val % Bold ^ M.numRegs) / Bold ^ j := by
                conv_lhs => rw [hu_eq, Nat.mul_comm _ (Bold ^ j)]; rw [Nat.mul_add_div (Nat.pow_pos hBold_pos)]
              dsimp only [decodeRegs]; simp only [hj, ↓reduceIte, hdivj]
              rw [show u.val / Bold ^ M.numRegs * (Bold * Bold ^ (M.numRegs - 1 - j)) =
                  Bold * (u.val / Bold ^ M.numRegs * Bold ^ (M.numRegs - 1 - j)) by ring, Nat.mul_add_mod]
            refine ⟨by dsimp [scDet] at hpf ⊢; exact hpf, by rw [hnef _ (by decide) (by omega), hPC3],
              by rw [hnef _ (by decide) (by omega), hC3], by rw [hTf, hT3, hB3, Nat.div_div_eq_div_mul, ← Nat.pow_succ],
              by rw [hnef _ (by decide) (by omega), hB3], fun j' hj' => by
                rcases Nat.lt_succ_iff_lt_or_eq.mp hj' with hlt | rfl
                · rw [hnef _ (by omega) (by omega), hdig3 j' hlt]
                · rw [hrf, hT3, hB3, hrem_eq],
              fun j0 hj0 h1 h2 h3 => by rw [hnef _ h3 (by omega), hother3 j0 hj0 h1 h2 h3],
              hkf.trans hk3, hsf.trans hs3⟩)
      (off + 2) s2 hf3 (by rw [scForRange_unit_len _ (fun _ => rfl)]; omega) hp2
      ⟨hPC2, hC2, by simpa using hT2, hB2, fun _ h => by omega, hother2, hk2, hs2⟩
  exact scReaches_mono h3 (by omega) fun sf ⟨hpf, hPC, hC, _, _, hdig, hother, hk, hs⟩ =>
    ⟨by rw [scForRange_unit_len _ (fun _ => rfl)] at hpf; omega, hPC, hC, hdig, hother, hk, hs⟩
private theorem scDetRegStep_spec (M : RLMachine) (S : SCMachine) (hRegs : S.numRegs = M.numRegs + 48) (hSpace :
    M.spaceExp ≤ S.spaceExp) (x : Word) {off i dst nxt rawVal : Nat} {mkOp : Nat → LSInstr} (hFits : SCFits S.prog off
    (scDetRegStep M.prog.length i dst mkOp nxt)) (hExit : off + 3 < S.prog.length) (hdst : dst < M.numRegs) (s :
    SCState) (hpc : s.pc = off) (hBold : s.regs rBold = lsRegBound M.spaceExp x.length) (hPC : (if nxt < M.prog.length
    then nxt else i) < lsRegBound S.spaceExp x.length) (hStep : ∀ o, o + 1 < S.prog.length → lsExecInstr S.prog.length
    S.numRegs (lsRegBound S.spaceExp x.length) x o s.regs (mkOp (o + 1)) = (o + 1, updateReg S.numRegs (lsRegBound
    S.spaceExp x.length) s.regs (48 + dst) rawVal)) : SCReachesBounded S x s (fun s' => s'.pc = off + 3 ∧ s'.regs
    rPadPC = (if nxt < M.prog.length then nxt else i) ∧ (∀ j < M.numRegs, s'.regs (48 + j) = updateReg M.numRegs
    (lsRegBound M.spaceExp x.length) (fun t => s.regs (48 + t)) dst rawVal j) ∧ (∀ j < 48, j ≠ rPadPC → j ≠ rPadIdx →
    s'.regs j = s.regs j) ∧ s'.keys = s.keys ∧ s'.stk = s.stk) 3 := by
  let Bold := lsRegBound M.spaceExp x.length; let B := lsRegBound S.spaceExp x.length
  obtain ⟨hf1, hf23⟩ := scFits_seq (hFits : SCFits S.prog off (.seq (scDet mkOp)
    (.seq (scDet (.divMod rPadIdx (48 + dst) (48 + dst) rBold)) (scPadSetPC M.prog.length i nxt))))
  rw [scDet_len] at hf23; obtain ⟨hf2, hf3⟩ := scFits_seq hf23; rw [scDet_len] at hf3
  have hBold_pos : 0 < Bold := lsRegBound_pos _ _; have hB_pos : 0 < B := lsRegBound_pos _ _
  have hk_lt : ∀ r0, r0 < 48 → r0 < S.numRegs := fun _ h => Nat.lt_of_lt_of_le h (by omega)
  have h1 := scReaches_detAtom (M := S) (x := x) hf1 s hpc; let P2 : SCState → Prop := fun s2 => s2.pc = off + 1 + 1 ∧
    (∀ j < M.numRegs, s2.regs (48 + j) = updateReg M.numRegs Bold (fun t => s.regs (48 + t)) dst rawVal j) ∧
    (∀ j < 48, j ≠ rPadIdx → s2.regs j = s.regs j) ∧ s2.keys = s.keys ∧ s2.stk = s.stk
  have hrPadIdx_lt : rPadIdx < 48 := (by decide); have hrPadPC_lt : rPadPC < 48 := (by decide)
  have hrBold_lt : rBold < 48 := (by decide); have h2 := scReaches_seq (R := P2) h1 fun s1 hs1 => by
    dsimp only at hs1; rw [hStep off (by omega)] at hs1; have hp1 : s1.pc = off + 1 := (by rw [hs1])
    have hB1 : s1.regs rBold = Bold := by rw [hs1]; dsimp only; rw [updateReg_ne (by omega), hBold]
    have hd1 : s1.regs (48 + dst) = rawVal % B := by rw [hs1]; dsimp only; exact updateReg_same (by omega) _
    have hne1 : ∀ j, j ≠ 48 + dst → s1.regs j = s.regs j := fun j hj => by rw [hs1]; dsimp only; exact updateReg_ne hj _
    have hk1 : s1.keys = s.keys := (by rw [hs1]); have hst1 : s1.stk = s.stk := (by rw [hs1])
    have hq_B : rawVal % B / Bold < B := lt_of_le_of_lt (Nat.div_le_self _ _) (Nat.mod_lt _ hB_pos)
    have hrm_B : (rawVal % B) % Bold < B :=
      lt_of_lt_of_le (Nat.mod_lt _ hBold_pos) (Nat.pow_le_pow_right (by omega) hSpace)
    refine scReaches_mono (scReaches_detDivMod hf2 (by omega) s1 hp1 (hk_lt _ (by decide)) (by omega) (by omega) (by
      rw [hB1]; exact hBold_pos) (by rw [hd1, hB1]; exact hq_B) (by rw [hd1, hB1]; exact hrm_B)) le_rfl
      fun s2 ⟨hp2, _, hrm2, hne2, hk2, hs2⟩ =>
        (⟨hp2, fun j hj => by
            by_cases hjd : j = dst
            · subst hjd; rw [hrm2, hd1, hB1, mod_regBound_dvd_eq hSpace, updateReg_same hdst]
            · rw [hne2 _ (by omega) (by omega), hne1 _ (by omega), updateReg_ne hjd],
          fun j hj hidx => by rw [hne2 _ hidx (by omega), hne1 _ (by omega)], hk2.trans hk1, hs2.trans hst1⟩ : P2 s2)
  exact scReaches_seq h2 fun s2 ⟨hp2, hregs2, hother2, hk2, hs2⟩ =>
    scReaches_mono (scReaches_detSetConst hf3 (by omega) s2 hp2 (hk_lt _ (by decide)) hPC) le_rfl
      fun sf ⟨hpf, hPCf, hnef, hkf, hsf⟩ =>
        ⟨by omega, hPCf, fun j hj => by rw [hnef _ (by omega), hregs2 j hj],
          fun j hj hpc' hidx => by rw [hnef _ hpc', hother2 j hj hidx], hkf.trans hk2, hsf.trans hs2⟩
private theorem rlNisanSpaceLe (M : RLMachine) (hM : M.WellFormed) (S : SCMachine) (hExp : S.spaceExp = nisanSpaceExp
    M) : M.spaceExp ≤ S.spaceExp := by
  have := hM.2.1; rw [hExp, nisanSpaceExp, nisanE0]
  have h_mul : M.spaceExp ≤ M.spaceExp * (M.numRegs + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _); omega
private theorem rlProgLen_lt_B (M : RLMachine) (hM : M.WellFormed) (S : SCMachine) (hExp : S.spaceExp = nisanSpaceExp
    M) (x : Word) : M.prog.length < lsRegBound S.spaceExp x.length := by
  have hm_e0 := (nisan_word_bounds M hM x.length).2.2.2.2.2.1
  have hexp : M.prog.length ≤ nisanE0 M := by dsimp [nisanE0]; omega
  exact lt_of_le_of_lt (pow_add_two_ge_coeff M.prog.length x.length)
    (lt_of_le_of_lt (Nat.pow_le_pow_right (by omega) hexp) (by rw [hExp]; exact hm_e0))
private theorem scForRange_const_len (c : Nat) (fn : Nat → SCBlock) (hfn : ∀ i, (fn i).len = c) :
    ∀ n, (scForRange n fn).len = n * c + 1
  | 0 => by simp [scForRange, scSkip, SCBlock.len]
  | n + 1 => by
      change (scForRange n fn).len + (fn n).len = (n + 1) * c + 1
      rw [scForRange_const_len c fn hfn n, hfn n]; ring
private theorem scPadArm_divMod_spec (M : RLMachine) (hM : M.WellFormed) (S : SCMachine) (hRegs : S.numRegs =
    M.numRegs + 48) (hExp : S.spaceExp = nisanSpaceExp M) (x : Word) {off i q rm a b nxt : Nat} (hFits : SCFits S.prog
    off (scPadDetArm M.prog.length i (.divMod q rm a b nxt))) (hExit : off + (scPadDetArm M.prog.length i (.divMod q
    rm a b nxt)).len < S.prog.length) (u : Fin (M.configCount x.length)) (s : SCState) (hpc : s.pc = off) (hBold :
    s.regs rBold = lsRegBound M.spaceExp x.length) (hlt : i < M.prog.length) (hwf : q < M.numRegs ∧ rm < M.numRegs ∧ a
    < M.numRegs ∧ b < M.numRegs ∧ nxt < M.prog.length) (hRegsEq : ∀ j < M.numRegs, s.regs (48 + j) = decodeRegs
    (lsRegBound M.spaceExp x.length) M.numRegs u.val j) : let Bold := lsRegBound M.spaceExp x.length
    let st' := lsExecInstr M.prog.length M.numRegs Bold x i (decodeRegs Bold M.numRegs u.val)
      (.divMod q rm a b nxt)
    SCReachesBounded S x s (fun s' =>
      s'.pc = off + (scPadDetArm M.prog.length i (.divMod q rm a b nxt)).len ∧
      s'.regs rPadPC = st'.1 ∧ (∀ j < M.numRegs, s'.regs (48 + j) = st'.2 j) ∧
      (∀ j < 48, j ≠ rPadPC → j ≠ rPadIdx → s'.regs j = s.regs j) ∧ s'.keys = s.keys ∧ s'.stk = s.stk) 6 := by
  intro Bold st'; let B := lsRegBound S.spaceExp x.length
  have hSpace : M.spaceExp ≤ S.spaceExp := rlNisanSpaceLe M hM S hExp
  have hPL_B : M.prog.length < B := rlProgLen_lt_B M hM S hExp x
  have hnxtB : (if nxt < M.prog.length then nxt else i) < B := lt_trans (by split_ifs <;> assumption) hPL_B
  have hBold_pos : 0 < Bold := lsRegBound_pos _ _; have hBold_B : Bold < B := by
    have := hM.2.1; have h_mul : M.spaceExp ≤ M.spaceExp * (M.numRegs + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    exact Nat.pow_lt_pow_right (by omega) (by rw [hExp, nisanSpaceExp, nisanE0]; omega)
  have hdec_lt : ∀ j, j < M.numRegs → decodeRegs Bold M.numRegs u.val j < Bold :=
    fun j hj => (validRegs_decodeRegs hBold_pos M.numRegs u.val j).1 hj
  have hk_lt : ∀ r0, r0 < 48 → r0 < S.numRegs := fun _ h => Nat.lt_of_lt_of_le h (by omega)
  have hPadIdx_lt : rPadIdx < 48 := by decide
  have hrBold_lt : rBold < 48 := by decide
  have hrPadPC_lt : rPadPC < 48 := by decide
  have h4 : (scPadDetArm M.prog.length i (.divMod q rm a b nxt)).len = 4 := rfl; rw [h4] at hExit ⊢
  dsimp only [scPadDetArm] at hFits; obtain ⟨hf1, hf234⟩ := scFits_seq hFits
  rw [scDet_len] at hf234; obtain ⟨hf2, hf34⟩ := scFits_seq hf234
  rw [scDet_len] at hf34; obtain ⟨hf3, hf4⟩ := scFits_seq hf34; rw [scDet_len] at hf4
  let ra := decodeRegs Bold M.numRegs u.val a; let rb := decodeRegs Bold M.numRegs u.val b
  let qv := if rb = 0 then 0 else ra / rb; let rmv := if rb = 0 then 0 else ra % rb
  have hqv_B : qv < Bold := by
    dsimp only [qv]; split_ifs
    · exact hBold_pos
    · exact lt_of_le_of_lt (Nat.div_le_self _ _) (hdec_lt a hwf.2.2.1)
  have hrmv_B : rmv < Bold := by
    dsimp only [rmv]; split_ifs
    · exact hBold_pos
    · exact lt_trans (Nat.mod_lt _ (Nat.pos_of_ne_zero ‹_›)) (hdec_lt b hwf.2.2.2.1)
  let regs' := updateReg M.numRegs Bold (updateReg M.numRegs Bold (decodeRegs Bold M.numRegs u.val) q qv) rm rmv
  let P1 : SCState → Prop := fun s1 => s1.pc = off + 1 ∧ s1.regs rBold = Bold ∧
    s1.regs (48 + q) = (if q = rm then rmv else qv) ∧ s1.regs (48 + rm) = rmv ∧
    (∀ j < M.numRegs, j ≠ q → j ≠ rm → s1.regs (48 + j) = decodeRegs Bold M.numRegs u.val j) ∧
    (∀ j < 48, s1.regs j = s.regs j) ∧ s1.keys = s.keys ∧ s1.stk = s.stk
  have h1' : SCReachesBounded S x s P1 1 := scReaches_mono (scReaches_detAtom (M := S) (x := x) hf1 s hpc)
    le_rfl fun s1 hs1 => by
      dsimp only [lsExecInstr] at hs1
      simp only [show off + 1 < S.prog.length by omega, ↓reduceIte, hRegsEq a hwf.2.2.1, hRegsEq b hwf.2.2.2.1] at hs1
      have hqB := lt_trans hqv_B hBold_B; have hrB := lt_trans hrmv_B hBold_B
      rw [hs1]; refine ⟨rfl, by dsimp only; rw [updateReg_ne (by omega), updateReg_ne (by omega), hBold], ?_,
        by dsimp only; rw [updateReg_same (by omega : 48 + rm < S.numRegs), Nat.mod_eq_of_lt hrB],
        fun j hj _ _ => by dsimp only; rw [updateReg_ne (by omega), updateReg_ne (by omega), hRegsEq j hj],
        fun j _ => by dsimp only; rw [updateReg_ne (by omega), updateReg_ne (by omega)], rfl, rfl⟩
      dsimp only; by_cases hqr : q = rm
      · subst hqr; rw [updateReg_same (by omega : 48 + q < S.numRegs)]; simp only [↓reduceIte]
        exact Nat.mod_eq_of_lt hrB
      · rw [updateReg_ne (by omega : 48 + q ≠ 48 + rm), updateReg_same (by omega : 48 + q < S.numRegs)]
        simp only [hqr, ↓reduceIte]; exact Nat.mod_eq_of_lt hqB
  let P2 : SCState → Prop := fun s2 => s2.pc = off + 2 ∧ s2.regs rBold = Bold ∧
    s2.regs (48 + q) = (if q = rm then rmv else qv) ∧ s2.regs (48 + rm) = rmv ∧
    (∀ j < M.numRegs, j ≠ q → j ≠ rm → s2.regs (48 + j) = decodeRegs Bold M.numRegs u.val j) ∧
    (∀ j < 48, j ≠ rPadIdx → s2.regs j = s.regs j) ∧ s2.keys = s.keys ∧ s2.stk = s.stk
  have h2 := scReaches_seq (R := P2) h1' fun s1 ⟨hp1, hB1, hq1, hrm1, hoth1, hlow1, hk1, hst1⟩ =>
    scReaches_mono (scReaches_detDivMod hf2 (by omega) s1 hp1 (hk_lt _ (by decide)) (by omega) (by omega)
      (by rw [hB1]; exact hBold_pos)
      (by rw [hq1, hB1]; split_ifs <;> exact lt_of_le_of_lt (Nat.div_le_self _ _) (lt_trans (by assumption) hBold_B))
      (by rw [hq1, hB1]; split_ifs <;> exact lt_trans (Nat.mod_lt _ hBold_pos) hBold_B)) le_rfl
      fun s2 ⟨hp2, _, hrm2, hne2, hk2, hs2⟩ =>
        (⟨by omega, by rw [hne2 _ (by decide) (by omega), hB1],
          by rw [hrm2, hq1, hB1]; by_cases hqr : q = rm <;> simp [hqr, Nat.mod_eq_of_lt hrmv_B, Nat.mod_eq_of_lt hqv_B],
          by by_cases hqr : q = rm
             · subst hqr; rw [hrm2, hq1, hB1]; simp [Nat.mod_eq_of_lt hrmv_B]
             · rw [hne2 _ (by omega) (by omega), hrm1],
          fun j hj h1' h2' => by rw [hne2 _ (by omega) (by omega), hoth1 j hj h1' h2'],
          fun j hj hidx => by rw [hne2 _ hidx (by omega), hlow1 j hj], hk2.trans hk1, hs2.trans hst1⟩ : P2 s2)
  let P3 : SCState → Prop := fun s3 => s3.pc = off + 3 ∧ (∀ j < M.numRegs, s3.regs (48 + j) = regs' j) ∧
    (∀ j < 48, j ≠ rPadIdx → s3.regs j = s.regs j) ∧ s3.keys = s.keys ∧ s3.stk = s.stk
  have h3 := scReaches_seq (R := P3) h2 fun s2 ⟨hp2, hB2, hq2, hrm2, hoth2, hlow2, hk2, hst2⟩ =>
    scReaches_mono (scReaches_detDivMod hf3 (by omega) s2 hp2 (hk_lt _ (by decide)) (by omega) (by omega)
      (by rw [hB2]; exact hBold_pos)
      (by rw [hrm2, hB2]; exact lt_of_le_of_lt (Nat.div_le_self _ _) (lt_trans hrmv_B hBold_B))
      (by rw [hrm2, hB2]; exact lt_trans (Nat.mod_lt _ hBold_pos) hBold_B)) le_rfl
      fun s3 ⟨hp3, _, hrm3, hne3, hk3, hs3⟩ =>
        (⟨by omega, fun j hj => by
            dsimp only [regs']; by_cases hjr : j = rm
            · subst hjr; rw [hrm3, hrm2, hB2, updateReg_same hwf.2.1, Nat.mod_eq_of_lt hrmv_B]
            · rw [updateReg_ne hjr]; by_cases hjq : j = q
              · subst hjq; rw [hne3 _ (by omega) (by omega), hq2, updateReg_same hwf.1,
                  Nat.mod_eq_of_lt hqv_B]; simp [hjr]
              · rw [hne3 _ (by omega) (by omega), hoth2 j hj hjq hjr, updateReg_ne hjq],
          fun j hj hidx => by rw [hne3 _ hidx (by omega), hlow2 j hj hidx], hk3.trans hk2, hs3.trans hst2⟩ : P3 s3)
  exact scReaches_mono (scReaches_seq h3 fun s3 ⟨hp3, hreg3, hlow3, hk3, hs3⟩ =>
    scReaches_mono (scReaches_detSetConst hf4 (by omega) s3 hp3 (hk_lt _ (by decide)) hnxtB)
      le_rfl fun sf ⟨hpf, hPCf, hnef, hkf, hsf⟩ => by
        dsimp only [st', lsExecInstr]; refine ⟨by omega, hPCf, fun j hj => ?_, ?_, hkf.trans hk3, hsf.trans hs3⟩
        · rw [hnef _ (by omega)]; exact hreg3 j hj
        · intro j hj h1' h2'; rw [hnef _ h1']; exact hlow3 j hj h2') (by omega) fun _ h => h
private theorem scPadArm_spec (M : RLMachine) (hM : M.WellFormed) (S : SCMachine) (hRegs : S.numRegs = M.numRegs + 48)
    (hExp : S.spaceExp = nisanSpaceExp M) (x : Word) {off i sd : Nat} (hFits : SCFits S.prog off (scPadArm M i))
    (hExit : off + (scPadArm M i).len < S.prog.length) (u : Fin (M.configCount x.length)) (s : SCState) (hpc : s.pc =
    off) (hBold : s.regs rBold = lsRegBound M.spaceExp x.length) (hPC : s.regs rPadPC = i) (hlt : i < M.prog.length)
    (hCoin : s.regs rPadCoin = sd % 2) (hOne : s.regs rOne = 1) (hRegsEq : ∀ j < M.numRegs, s.regs (48 + j) =
    decodeRegs (lsRegBound M.spaceExp x.length) M.numRegs u.val j) : let Bold := lsRegBound M.spaceExp x.length
    let st' : Nat × (Nat → Nat) := match M.prog[i]? with
      | none => (i, decodeRegs Bold M.numRegs u.val)
      | some (.det ins) => lsExecInstr M.prog.length M.numRegs Bold x i (decodeRegs Bold M.numRegs u.val) ins
      | some (.coinBranch n0 n1) =>
          let nxt := if decide (sd % 2 = 1) then n1 else n0
          (if nxt < M.prog.length then nxt else i, decodeRegs Bold M.numRegs u.val)
    SCReachesBounded S x s (fun s' => s'.pc = off + (scPadArm M i).len ∧
      s'.regs rPadPC = st'.1 ∧ (∀ j < M.numRegs, s'.regs (48 + j) = st'.2 j) ∧
      (∀ j < 48, j ≠ rPadPC → j ≠ rPadIdx → s'.regs j = s.regs j) ∧ s'.keys = s.keys ∧ s'.stk = s.stk) 6 := by
  intro Bold st'; let B := lsRegBound S.spaceExp x.length
  have hSpace : M.spaceExp ≤ S.spaceExp := rlNisanSpaceLe M hM S hExp
  have hPL_B : M.prog.length < B := rlProgLen_lt_B M hM S hExp x
  have hnxtB : ∀ nxt, (if nxt < M.prog.length then nxt else i) < B := fun nxt =>
    lt_trans (by split_ifs <;> assumption) hPL_B
  have hPadPC_lt : rPadPC < 48 := (by decide); have hPadIdx_lt : rPadIdx < 48 := (by decide)
  have hk_lt : ∀ r0, r0 < 48 → r0 < S.numRegs := fun _ h => Nat.lt_of_lt_of_le h (by omega)
  have hBranch : ∀ (o : Nat) (nxt tgt : Nat),
      SCFits S.prog o (scPadSetPC M.prog.length i nxt) → o + 1 < S.prog.length →
      ∀ s0 : SCState, s0.pc = o → s0.regs = s.regs → s0.keys = s.keys → s0.stk = s.stk →
      SCReachesBounded S x s0 (fun s' => s'.pc = o + 1 ∧
        let s'' := { s' with pc := tgt }
        s''.regs rPadPC = (if nxt < M.prog.length then nxt else i) ∧
        (∀ j < M.numRegs, s''.regs (48 + j) = decodeRegs Bold M.numRegs u.val j) ∧
        (∀ j < 48, j ≠ rPadPC → j ≠ rPadIdx → s''.regs j = s.regs j) ∧ s''.keys = s.keys ∧ s''.stk = s.stk) 1 := by
    intro o nxt tgt hf' hx' s0 hp0 hr0 hk0 hs0
    refine scReaches_mono (scReaches_detSetConst hf' hx' s0 hp0 (hk_lt _ (by decide)) (hnxtB nxt)) le_rfl
      fun sf ⟨hpf, hPCf, hnef, hkf, hsf⟩ => ⟨hpf, hPCf,
        fun j hj => by dsimp only; rw [hnef _ (by omega), hr0, hRegsEq j hj],
        fun j hj h1' _ => by dsimp only; rw [hnef _ h1', hr0], hkf.trans hk0, hsf.trans hs0⟩
  cases hget : M.prog[i]? with
  | none =>
      dsimp only [scPadArm, st'] at hFits hExit ⊢; rw [hget] at hFits hExit ⊢
      exact scReaches_mono (scReaches_skip hFits hExit s hpc) (by omega) fun sf hs => by
        subst hs; exact ⟨rfl, hPC, hRegsEq, fun _ _ _ _ => rfl, rfl, rfl⟩
  | some ri =>
      have hri : ri ∈ M.prog := List.mem_of_getElem? hget; have hwf := hM.2.2.2 ri hri
      cases ri with
      | coinBranch n0 n1 =>
          dsimp only [scPadArm, st'] at hFits hExit ⊢; rw [hget] at hFits hExit ⊢; dsimp only at hFits hExit ⊢
          have h4 : (SCBlock.ifEq rPadCoin rOne (scPadSetPC M.prog.length i n1)
              (scPadSetPC M.prog.length i n0)).len = 4 := rfl
          have hfP := scFits_if_parts (.ifEq rPadCoin rOne)
            (fun nT nE => .det (.branchEq rPadCoin rOne nT nE)) _ _ rfl rfl hFits
          have hc : (scPadSetPC M.prog.length i n1).len = 1 := rfl
          have hc0 : (scPadSetPC M.prog.length i n0).len = 1 := rfl
          refine scReaches_mono (scReaches_ifEq hFits hExit hpc (budget := 1)
            (fun heq => by
              have htr : decide (sd % 2 = 1) = true := decide_eq_true (by rw [← hCoin, heq, hOne])
              have hbr := hBranch (off + 1) n1 (off + 4) hfP.2.1 (by rw [h4] at hExit; omega)
                { s with pc := off + 1 } rfl rfl rfl rfl
              simp only [htr, ↓reduceIte]; exact hbr)
            (fun hne => by
              rw [hCoin, hOne] at hne; have hfl : decide (sd % 2 = 1) = false := decide_eq_false hne
              have hbr := hBranch (off + 1 + 1 + 1) n0 (off + 4) (by rw [hc] at hfP; exact hfP.2.2.2)
                (by rw [h4] at hExit; omega) { s with pc := off + 1 + 1 + 1 } rfl rfl rfl rfl
              simp only [hfl, Bool.false_eq_true, ↓reduceIte]
              exact scReaches_mono hbr le_rfl fun sf ⟨hpf, hex⟩ => ⟨by rw [hc, hc0] at *; omega, hex⟩))
            (by omega) fun sf ⟨hpc', hex⟩ => ⟨by rw [h4]; exact hpc', hex⟩
      | det ins =>
          dsimp only [scPadArm, st', RLInstr.valid] at hFits hExit hwf ⊢; rw [hget] at hFits hExit ⊢
          have hStep : ∀ (dst nxt rawVal : Nat) (hdst : dst < M.numRegs) (mkOp : Nat → LSInstr),
              SCFits S.prog off (scDetRegStep M.prog.length i dst mkOp nxt) →
              (scPadDetArm M.prog.length i ins).len = 3 →
              (∀ o, o + 1 < S.prog.length → lsExecInstr S.prog.length S.numRegs B x o s.regs (mkOp (o + 1)) = (o + 1,
                updateReg S.numRegs B s.regs (48 + dst) rawVal)) →
              (lsExecInstr M.prog.length M.numRegs Bold x i (decodeRegs Bold M.numRegs u.val) ins =
                (if nxt < M.prog.length then nxt else i,
                  updateReg M.numRegs Bold (decodeRegs Bold M.numRegs u.val) dst rawVal)) →
              SCReachesBounded S x s (fun s' =>
                s'.pc = off + (scPadDetArm M.prog.length i ins).len ∧ s'.regs rPadPC =
                  (lsExecInstr M.prog.length M.numRegs Bold x i (decodeRegs Bold M.numRegs u.val) ins).1 ∧
                (∀ j < M.numRegs, s'.regs (48 + j) =
                  (lsExecInstr M.prog.length M.numRegs Bold x i (decodeRegs Bold M.numRegs u.val) ins).2 j) ∧
                (∀ j < 48, j ≠ rPadPC → j ≠ rPadIdx → s'.regs j = s.regs j) ∧
                s'.keys = s.keys ∧ s'.stk = s.stk) 6 := fun dst nxt rawVal hdst mkOp hf3 h3d hs hEq => by
            refine scReaches_mono (scDetRegStep_spec M S hRegs hSpace x hf3
              (by rw [h3d] at hExit; exact hExit) hdst s hpc hBold (hnxtB nxt) hs) (by omega)
              fun sf ⟨hpf, hPCf, hregf, hotherf, hkf, hsf⟩ => by
                rw [hEq]; refine ⟨by omega, hPCf, fun j hj => ?_, hotherf, hkf, hsf⟩; rw [hregf j hj]
                by_cases hjd : j = dst
                · subst hjd; dsimp only [Bold]; rw [updateReg_same hdst, updateReg_same hdst]
                · dsimp only [Bold]; rw [updateReg_ne hjd, updateReg_ne hjd, hRegsEq j hj]
          cases ins with
          | setConst d v nxt =>
            simp only [LSInstr.valid, Bool.and_eq_true, decide_eq_true_eq] at hwf; exact hStep d nxt v
              hwf.1 (.setConst (48 + d) v) hFits rfl (fun _ ho => by simp [lsExecInstr, ho]) (by simp [lsExecInstr])
          | setLen d nxt =>
            simp only [LSInstr.valid, Bool.and_eq_true, decide_eq_true_eq] at hwf
            exact hStep d nxt x.length hwf.1 (.setLen (48 + d)) hFits rfl
              (fun _ ho => by simp [lsExecInstr, ho]) (by simp [lsExecInstr])
          | copy d src nxt =>
            simp only [LSInstr.valid, Bool.and_eq_true, decide_eq_true_eq] at hwf
            exact hStep d nxt (decodeRegs Bold M.numRegs u.val src) hwf.1.1 (.copy (48 + d) (48 + src)) hFits rfl
              (fun _ ho => by dsimp only [Bold]; simp [lsExecInstr, ho, hRegsEq src hwf.1.2]) (by simp [lsExecInstr])
          | inc d nxt =>
            simp only [LSInstr.valid, Bool.and_eq_true, decide_eq_true_eq] at hwf
            exact hStep d nxt (decodeRegs Bold M.numRegs u.val d + 1) hwf.1 (.inc (48 + d)) hFits rfl
              (fun _ ho => by dsimp only [Bold]; simp [lsExecInstr, ho, hRegsEq d hwf.1]) (by simp [lsExecInstr])
          | dec d nxt =>
            simp only [LSInstr.valid, Bool.and_eq_true, decide_eq_true_eq] at hwf
            exact hStep d nxt (decodeRegs Bold M.numRegs u.val d - 1) hwf.1 (.dec (48 + d)) hFits rfl
              (fun _ ho => by dsimp only [Bold]; simp [lsExecInstr, ho, hRegsEq d hwf.1]) (by simp [lsExecInstr])
          | add d a b nxt =>
            simp only [LSInstr.valid, Bool.and_eq_true, decide_eq_true_eq] at hwf
            exact hStep d nxt (decodeRegs Bold M.numRegs u.val a + decodeRegs Bold M.numRegs u.val b) hwf.1.1.1
              (.add (48 + d) (48 + a) (48 + b)) hFits rfl
              (fun _ ho => by dsimp only [Bold]; simp [lsExecInstr, ho, hRegsEq a hwf.1.1.2, hRegsEq b hwf.1.2])
              (by simp [lsExecInstr])
          | mul d a b nxt =>
            simp only [LSInstr.valid, Bool.and_eq_true, decide_eq_true_eq] at hwf
            exact hStep d nxt (decodeRegs Bold M.numRegs u.val a * decodeRegs Bold M.numRegs u.val b) hwf.1.1.1
              (.mul (48 + d) (48 + a) (48 + b)) hFits rfl
              (fun _ ho => by dsimp only [Bold]; simp [lsExecInstr, ho, hRegsEq a hwf.1.1.2, hRegsEq b hwf.1.2])
              (by simp [lsExecInstr])
          | divMod q rm a b nxt =>
            simp only [LSInstr.valid, Bool.and_eq_true, decide_eq_true_eq] at hwf
            exact scPadArm_divMod_spec M hM S hRegs hExp x hFits hExit u s hpc hBold hlt
              ⟨hwf.1.1.1.1, hwf.1.1.1.2, hwf.1.1.2, hwf.1.2, hwf.2⟩ hRegsEq
          | branchEq a b n1 n2 =>
              simp only [LSInstr.valid, Bool.and_eq_true, decide_eq_true_eq] at hwf
              dsimp only [scPadDetArm] at hFits hExit ⊢
              have h4 : (SCBlock.ifEq (48 + a) (48 + b) (scPadSetPC M.prog.length i n1)
                  (scPadSetPC M.prog.length i n2)).len = 4 := rfl
              have hfP := scFits_if_parts (.ifEq (48 + a) (48 + b))
                (fun nT nE => .det (.branchEq (48 + a) (48 + b) nT nE)) _ _ rfl rfl hFits
              have hc : (scPadSetPC M.prog.length i n1).len = 1 := rfl
              have hc2 : (scPadSetPC M.prog.length i n2).len = 1 := rfl
              refine scReaches_mono (scReaches_ifEq hFits hExit hpc (budget := 1)
                (fun heq => by
                  dsimp only [Bold] at *
                  have hEq : decodeRegs (lsRegBound M.spaceExp x.length) M.numRegs u.val a =
                      decodeRegs (lsRegBound M.spaceExp x.length) M.numRegs u.val b := by
                    rw [← hRegsEq a hwf.1.1.1, ← hRegsEq b hwf.1.1.2]; exact heq
                  have hbr := hBranch (off + 1) n1 (off + 4) hfP.2.1 (by rw [h4] at hExit; omega)
                    { s with pc := off + 1 } rfl rfl rfl rfl
                  simp only [lsExecInstr, hEq, ↓reduceIte]; exact hbr)
                (fun hne => by
                  dsimp only [Bold] at *
                  have hNe : decodeRegs (lsRegBound M.spaceExp x.length) M.numRegs u.val a ≠
                      decodeRegs (lsRegBound M.spaceExp x.length) M.numRegs u.val b := by
                    rw [← hRegsEq a hwf.1.1.1, ← hRegsEq b hwf.1.1.2]; exact hne
                  have hbr := hBranch (off + 1 + 1 + 1) n2 (off + 4) (by rw [hc] at hfP; exact hfP.2.2.2)
                    (by rw [h4] at hExit; omega) { s with pc := off + 1 + 1 + 1 } rfl rfl rfl rfl
                  simp only [lsExecInstr, hNe, ↓reduceIte]
                  exact scReaches_mono hbr le_rfl fun sf ⟨hpf, hex⟩ => ⟨by rw [hc, hc2] at *; omega, hex⟩))
                (by omega) fun sf ⟨hpc', hex⟩ => ⟨by rw [h4]; exact hpc', hex⟩
          | branchLt a b n1 n2 =>
              simp only [LSInstr.valid, Bool.and_eq_true, decide_eq_true_eq] at hwf
              dsimp only [scPadDetArm] at hFits hExit ⊢
              have h4 : (SCBlock.ifLt (48 + a) (48 + b) (scPadSetPC M.prog.length i n1)
                  (scPadSetPC M.prog.length i n2)).len = 4 := rfl
              have hfP := scFits_if_parts (.ifLt (48 + a) (48 + b))
                (fun nT nE => .det (.branchLt (48 + a) (48 + b) nT nE)) _ _ rfl rfl hFits
              have hc : (scPadSetPC M.prog.length i n1).len = 1 := rfl
              have hc2 : (scPadSetPC M.prog.length i n2).len = 1 := rfl
              refine scReaches_mono (scReaches_ifLt hFits hExit hpc (budget := 1)
                (fun hlt' => by
                  dsimp only [Bold] at *
                  have hLt : decodeRegs (lsRegBound M.spaceExp x.length) M.numRegs u.val a <
                      decodeRegs (lsRegBound M.spaceExp x.length) M.numRegs u.val b := by
                    rw [← hRegsEq a hwf.1.1.1, ← hRegsEq b hwf.1.1.2]; exact hlt'
                  have hbr := hBranch (off + 1) n1 (off + 4) hfP.2.1 (by rw [h4] at hExit; omega)
                    { s with pc := off + 1 } rfl rfl rfl rfl
                  simp only [lsExecInstr, hLt, ↓reduceIte]; exact hbr)
                (fun hnl => by
                  dsimp only [Bold] at *
                  have hNl : ¬(decodeRegs (lsRegBound M.spaceExp x.length) M.numRegs u.val a <
                      decodeRegs (lsRegBound M.spaceExp x.length) M.numRegs u.val b) := by
                    rw [← hRegsEq a hwf.1.1.1, ← hRegsEq b hwf.1.1.2]; exact hnl
                  have hbr := hBranch (off + 1 + 1 + 1) n2 (off + 4) (by rw [hc] at hfP; exact hfP.2.2.2)
                    (by rw [h4] at hExit; omega) { s with pc := off + 1 + 1 + 1 } rfl rfl rfl rfl
                  simp only [lsExecInstr, hNl, ↓reduceIte]
                  exact scReaches_mono hbr le_rfl fun sf ⟨hpf, hex⟩ => ⟨by rw [hc, hc2] at *; omega, hex⟩))
                (by omega) fun sf ⟨hpc', hex⟩ => ⟨by rw [h4]; exact hpc', hex⟩
          | branchInput idx n1 n0 =>
              simp only [LSInstr.valid, Bool.and_eq_true, decide_eq_true_eq] at hwf
              dsimp only [scPadDetArm] at hFits hExit ⊢
              have h4 : (SCBlock.ifInput (48 + idx) (scPadSetPC M.prog.length i n1)
                  (scPadSetPC M.prog.length i n0)).len = 4 := rfl
              have hfP := scFits_if_parts (.ifInput (48 + idx))
                (fun nT nE => .det (.branchInput (48 + idx) nT nE)) _ _ rfl rfl hFits
              have hc : (scPadSetPC M.prog.length i n1).len = 1 := rfl
              have hc0 : (scPadSetPC M.prog.length i n0).len = 1 := rfl
              refine scReaches_mono (scReaches_ifInput hFits hExit hpc (budget := 1)
                (fun htr => by
                  rw [hRegsEq idx hwf.1.1] at htr
                  have hbr := hBranch (off + 1) n1 (off + 4) hfP.2.1 (by rw [h4] at hExit; omega)
                    { s with pc := off + 1 } rfl rfl rfl rfl
                  dsimp only [Bold]; simp only [lsExecInstr, htr, ↓reduceIte]
                  exact scReaches_mono hbr le_rfl fun sf ⟨hpf, hex⟩ => ⟨hpf, by dsimp only at hex; exact hex⟩)
                (fun hfl => by
                  rw [hRegsEq idx hwf.1.1] at hfl
                  have hbr := hBranch (off + 1 + 1 + 1) n0 (off + 4) (by rw [hc] at hfP; exact hfP.2.2.2)
                    (by rw [h4] at hExit; omega) { s with pc := off + 1 + 1 + 1 } rfl rfl rfl rfl
                  dsimp only [Bold]; simp only [lsExecInstr, hfl, Bool.false_eq_true, ↓reduceIte]
                  exact scReaches_mono hbr le_rfl fun sf ⟨hpf, hex⟩ => by
                    dsimp only at hex; exact ⟨by rw [hc, hc0] at *; omega, hex⟩))
                (by omega) fun sf ⟨hpc', hex⟩ => ⟨by rw [h4]; exact hpc', hex⟩
          | halt _ =>
            dsimp only [scPadDetArm] at hFits hExit ⊢
            exact scReaches_mono (scReaches_skip hFits hExit s hpc) (by omega) fun sf hs => by
              subst hs; exact ⟨rfl, hPC, hRegsEq, fun _ _ _ _ => rfl, rfl, rfl⟩
private theorem scPadRepack_spec (M : RLMachine) (hM : M.WellFormed) (S : SCMachine) (hRegs : S.numRegs = M.numRegs +
    48) (hExp : S.spaceExp = nisanSpaceExp M) (x : Word) {off pc' : Nat} {regs' : Nat → Nat} (hFits : SCFits S.prog
    off (scPadRepack M.numRegs)) (hExit : off + (scPadRepack M.numRegs).len < S.prog.length) (s : SCState) (hpc : s.pc
    = off) (hBold : s.regs rBold = lsRegBound M.spaceExp x.length) (hPC : s.regs rPadPC = pc') (hpc_lt : pc' <
    M.prog.length) (hRegEq : ∀ j < M.numRegs, s.regs (48 + j) = regs' j) (hRegB : ∀ j < M.numRegs, regs' j <
    lsRegBound M.spaceExp x.length) : SCReachesBounded S x s (fun s' => s'.pc = off + (scPadRepack M.numRegs).len ∧
    s'.regs rEvalU = encodeCfg (lsRegBound M.spaceExp x.length) M.numRegs pc' regs' ∧ (∀ j < 48, j ≠ rEvalU → s'.regs
    j = s.regs j) ∧ s'.keys = s.keys ∧ s'.stk = s.stk) (3 * M.numRegs + 3) := by
  let Bold := lsRegBound M.spaceExp x.length; let B := lsRegBound S.spaceExp x.length
  obtain ⟨_, _, hN_le, _, _, hm_e0, _, _, _, _⟩ := nisan_word_bounds M hM x.length
  have hexp : M.prog.length + M.spaceExp * M.numRegs ≤ nisanE0 M := (by have := hM.2.1; dsimp [nisanE0]; nlinarith)
  have hN_B : M.configCount x.length < B := lt_of_le_of_lt hN_le
    (lt_of_le_of_lt (Nat.pow_le_pow_right (by omega) hexp) (by dsimp only [B]; rw [hExp]; exact hm_e0))
  have hBold_pos : 0 < Bold := lsRegBound_pos _ _
  have hEnc_lt : encodeCfg Bold M.numRegs pc' regs' < B := lt_trans (encodeCfg_lt hBold_pos hpc_lt _) hN_B
  have hlen2 : (scForRange M.numRegs fun j => (scDet (.mul rEvalU rEvalU rBold)).seq
      (scDet (.add rEvalU rEvalU (48 + (M.numRegs - 1 - j))))).len = 2 * M.numRegs + 1 := by
    rw [scForRange_const_len 2 _ (fun _ => rfl)]; ring
  have hlenR : (scPadRepack M.numRegs).len = 1 + (2 * M.numRegs + 1) := (by
    change 1 + (scForRange M.numRegs _).len = _; exact congrArg (1 + ·) hlen2)
  rw [hlenR] at hExit ⊢
  obtain ⟨hf1, hf2⟩ := scFits_seq (hFits : SCFits S.prog off (.seq (scDet (.copy rEvalU rPadPC)) (scForRange M.numRegs
    fun j => .seq (scDet (.mul rEvalU rEvalU rBold)) (scDet (.add rEvalU rEvalU (48 + (M.numRegs - 1 - j)))))))
  rw [scDet_len] at hf2; have hk_lt : ∀ r0, r0 < 48 → r0 < S.numRegs := fun _ h => Nat.lt_of_lt_of_le h (by omega)
  have hrEvalU_lt : rEvalU < 48 := (by decide); have hrBold_lt : rBold < 48 := (by decide)
  have hPC_B : pc' < B := lt_of_le_of_lt (encodeCfgPrefix_le Bold hBold_pos M.numRegs pc' regs' 0
    (Nat.zero_le _)) hEnc_lt
  have h1 := scReaches_detCopy hf1 (by omega) s hpc (hk_lt _ (by decide)) (by rw [hPC]; exact hPC_B)
  let Inv : Nat → (Nat → Nat) → List Nat → List (Nat × Nat) → Prop := fun j regs keys stk =>
    regs rBold = Bold ∧ regs rEvalU = encodeCfgPrefix Bold M.numRegs pc' regs' j ∧
    (∀ j' < M.numRegs, regs (48 + j') = regs' j') ∧
    (∀ j0 < 48, j0 ≠ rEvalU → regs j0 = s.regs j0) ∧ keys = s.keys ∧ stk = s.stk
  have h2 := scReaches_seq h1 fun s1 ⟨hp1, hU1, hne1, hk1, hs1⟩ =>
    scReaches_forRange M.numRegs (fun j =>
        .seq (scDet (.mul rEvalU rEvalU rBold)) (scDet (.add rEvalU rEvalU (48 + (M.numRegs - 1 - j)))))
      Inv 2 (fun j hj o s2 hf2' hEx2 hp2 ⟨hB2, hU2, hreg2, hother2, hk2, hs2⟩ => by
        obtain ⟨hfM, hfA⟩ := scFits_seq hf2'; rw [scDet_len] at hfA
        have hidx_lt : M.numRegs - 1 - j < M.numRegs := by omega
        have hstep_le : encodeCfgPrefix Bold M.numRegs pc' regs' j * Bold + regs' (M.numRegs - 1 - j) =
            encodeCfgPrefix Bold M.numRegs pc' regs' (j + 1) := by
          dsimp only [encodeCfgPrefix]; rw [Nat.mod_eq_of_lt (hRegB _ hidx_lt)]
        have hle_j1 : encodeCfgPrefix Bold M.numRegs pc' regs' (j + 1) < B :=
          lt_of_le_of_lt (encodeCfgPrefix_le Bold hBold_pos M.numRegs pc' regs' (j + 1) (by omega)) hEnc_lt
        have hmul_B : encodeCfgPrefix Bold M.numRegs pc' regs' j * Bold < B := by omega
        have ha := scReaches_detMul hfM (by change o + 2 < S.prog.length at hEx2; omega) s2 hp2
          (hk_lt _ (by decide)) (by rw [hU2, hB2]; exact hmul_B)
        exact scReaches_seq ha fun s3 ⟨hp3, hU3, hne3, hk3, hs3⟩ =>
          scReaches_mono (scReaches_detAdd hfA (by change o + 2 < S.prog.length at hEx2; omega) s3 hp3
            (hk_lt _ (by decide)) (by
              rw [hU3, hU2, hB2, hne3 _ (by omega), hreg2 _ hidx_lt, hstep_le]; exact hle_j1)) le_rfl
            fun sf ⟨hpf, hUf, hnef, hkf, hsf⟩ =>
              ⟨by change sf.pc = o + 2; exact hpf, by rw [hnef _ (by decide), hne3 _ (by decide), hB2],
                by rw [hUf, hU3, hU2, hB2, hne3 _ (by omega), hreg2 _ hidx_lt, hstep_le],
                fun j' hj' => by rw [hnef _ (by omega), hne3 _ (by omega), hreg2 j' hj'],
                fun j0 hj0 hneU => by rw [hnef _ hneU, hne3 _ hneU, hother2 j0 hj0 hneU],
                hkf.trans hk3 |>.trans hk2, hsf.trans hs3 |>.trans hs2⟩)
      (off + 1) s1 hf2 (by omega) hp1
      ⟨by rw [hne1 _ (by decide), hBold], by rw [hU1, hPC]; rfl,
        fun j' hj' => by rw [hne1 _ (by omega), hRegEq j' hj'], fun j0 hj0 hneU => hne1 _ hneU, hk1, hs1⟩
  exact scReaches_mono h2 (by omega) fun sf ⟨hpf, _, hUf, _, hotherf, hkf, hsf⟩ =>
    ⟨by rw [hlen2] at hpf; omega, by rw [hUf, encodeCfgPrefix_eq], hotherf, hkf, hsf⟩
private theorem scReaches_dispatchFromPre {M : SCMachine} {x : Word} {rPC rIdx : Nat} (hrPC : rPC < M.numRegs) (hrIdx
    : rIdx < M.numRegs) (hne : rPC ≠ rIdx) (arms : Nat → SCBlock) (Pre : (Nat → Nat) → List Nat → List (Nat × Nat) →
    Prop) (hPres : ∀ regs keys stk i, i < lsRegBound M.spaceExp x.length → Pre regs keys stk → Pre (updateReg
    M.numRegs (lsRegBound M.spaceExp x.length) regs rIdx i) keys stk) (Post : Nat → (Nat → Nat) → List Nat → List (Nat
    × Nat) → Prop) (armB : Nat) (hArms : ∀ i o s, SCFits M.prog o (arms i) → o + (arms i).len < M.prog.length → s.pc =
    o → s.regs rPC = i → Pre s.regs s.keys s.stk → SCReachesBounded M x s (fun s' => s'.pc = o + (arms i).len ∧ Post i
    s'.regs s'.keys s'.stk) armB) : ∀ m i off s, SCFits M.prog off (scDispatchFrom rPC rIdx arms i m) → off +
    (scDispatchFrom rPC rIdx arms i m).len < M.prog.length → s.pc = off → i ≤ s.regs rPC → s.regs rPC < i + m → i + m
    < lsRegBound M.spaceExp x.length → Pre s.regs s.keys s.stk → SCReachesBounded M x s (fun s' => s'.pc = off +
    (scDispatchFrom rPC rIdx arms i m).len ∧ Post (s.regs rPC) s'.regs s'.keys s'.stk) (m * (armB + 4) + 1)
  | 0, _, _, _, _, _, _, hlo, hhi, _, _ => by omega
  | m + 1, i, off, s, hFits, hExit, hpc, hlo, hhi, hBnd, hPre => by
      let B := lsRegBound M.spaceExp x.length
      have h1_len : (scDet (.setConst rIdx i)).len = 1 := rfl
      have hlen : (scDispatchFrom rPC rIdx arms i (m + 1)).len =
          1 + (1 + (arms i).len + 1 + (scDispatchFrom rPC rIdx arms (i + 1) m).len) := rfl
      have hpA := scBlock_len_pos (arms i); have hpD := scBlock_len_pos (scDispatchFrom rPC rIdx arms (i + 1) m)
      have h1_lt : off + 1 < M.prog.length := by rw [hlen] at hExit; omega
      have hstep : SCReachesBounded M x s (fun s' =>
          s'.pc = off + (1 + (1 + (arms i).len + 1 + (scDispatchFrom rPC rIdx arms (i + 1) m).len)) ∧
          Post (s.regs rPC) s'.regs s'.keys s'.stk) (1 + (max armB (m * (armB + 4) + 1) + 2)) := scReaches_seq_block
          (fun hf => scReaches_detAtom hf s hpc)
          (fun hf s1 hs1 => by
            dsimp only [lsExecInstr] at hs1; simp only [h1_lt, ↓reduceIte] at hs1; subst hs1; rw [h1_len] at hf
            have hrPC1 : (updateReg M.numRegs B s.regs rIdx i) rPC = s.regs rPC := updateReg_ne hne _
            have hrIdx1 : (updateReg M.numRegs B s.regs rIdx i) rIdx = i := by
              rw [updateReg_same hrIdx]; exact Nat.mod_eq_of_lt (by omega)
            have hPre1 := hPres s.regs s.keys s.stk i (by omega) hPre
            have hExitIf : off + 1 + (SCBlock.ifEq rPC rIdx (arms i)
                (scDispatchFrom rPC rIdx arms (i + 1) m)).len < M.prog.length := by
              dsimp [SCBlock.len]; rw [hlen] at hExit; omega
            refine scReaches_mono (scReaches_ifEq hf hExitIf rfl (budget := max armB (m * (armB + 4) + 1))
              (fun heq => by
                dsimp only at heq; have hpc_eq : s.regs rPC = i := (by rw [← hrPC1, heq, hrIdx1])
                refine scReaches_mono (hArms i (off + 1 + 1) _ (scFits_if_parts (.ifEq rPC rIdx)
                  (fun nT nE => .det (.branchEq rPC rIdx nT nE)) _ _ rfl rfl hf).2.1
                  (by rw [hlen] at hExit; omega) rfl (by dsimp only; rw [hrPC1, hpc_eq]) hPre1)
                  (le_max_left _ _)
                  fun s' ⟨hpc', hPost⟩ => ⟨hpc', by dsimp only; rw [← hpc_eq] at hPost; exact hPost⟩)
              (fun hne2 => by
                have hne_pc : s.regs rPC ≠ i := fun h => hne2 (by dsimp only; rw [hrPC1, hrIdx1, h])
                have hFitsR := (scFits_if_parts (.ifEq rPC rIdx) (fun nT nE => .det (.branchEq rPC rIdx nT nE))
                  _ _ rfl rfl hf).2.2.2
                have hrPC2 : (updateReg M.numRegs B s.regs rIdx i) rPC = s.regs rPC := updateReg_ne hne _
                have hRec := scReaches_dispatchFromPre hrPC hrIdx hne arms Pre hPres Post armB hArms m (i + 1)
                  (off + 1 + 1 + (arms i).len + 1)
                  (SCState.mk (off + 1 + 1 + (arms i).len + 1) (updateReg M.numRegs B s.regs rIdx i) s.keys s.stk)
                  hFitsR (by rw [hlen] at hExit; omega) rfl
                  (by dsimp only; rw [hrPC2]; omega) (by dsimp only; rw [hrPC2]; omega) (by omega) hPre1
                refine scReaches_mono hRec (le_max_right _ _)
                  fun s' ⟨hpc', hPost⟩ => by dsimp only at hPost; rw [hrPC2] at hPost; exact ⟨by omega, hPost⟩))
              le_rfl fun s' ⟨hpc', hPost⟩ => ⟨by omega, hPost⟩)
          hFits
      exact scReaches_mono hstep (by
        rw [Nat.add_mul, Nat.one_mul]
        by_cases hle : armB ≤ m * (armB + 4) + 1
        · rw [max_eq_right hle]; omega
        · rw [max_eq_left (by omega)]; omega) fun _ h => h
private theorem scPadStep1_spec (M : RLMachine) (hM : M.WellFormed) (S : SCMachine) (hRegs : S.numRegs = M.numRegs +
    48) (hExp : S.spaceExp = nisanSpaceExp M) (x : Word) {off sd : Nat} (hFits : SCFits S.prog off (scPadStep1 M))
    (hExit : off + (scPadStep1 M).len < S.prog.length) (s : SCState) (hpc : s.pc = off) (hOne : s.regs rOne = 1)
    (hTwo : s.regs rTwo = 2) (hBold : s.regs rBold = lsRegBound M.spaceExp x.length) (hBP : s.regs rBoldPow =
    (lsRegBound M.spaceExp x.length) ^ M.numRegs) (u : Fin (M.configCount x.length)) (hu : s.regs rEvalU = u.val) (hsd :
    s.regs rPopS = sd) (hSD_B : sd < lsRegBound S.spaceExp x.length) : SCReachesBounded S x s (fun s' => s'.pc = off +
    (scPadStep1 M).len ∧ s'.regs rEvalU = (padStep1 (rlStep1 M hM x) u sd).val ∧ (∀ j < 48, j ≠ rPadPC → j ≠ rPadCoin
    → j ≠ rPadTmp → j ≠ rPadIdx → j ≠ rEvalU → s'.regs j = s.regs j) ∧ s'.keys = s.keys ∧ s'.stk = s.stk) (5 *
    M.numRegs + 10 * M.prog.length + 12) := by
  let Bold := lsRegBound M.spaceExp x.length; let B := lsRegBound S.spaceExp x.length
  have hPL_B : M.prog.length < B := rlProgLen_lt_B M hM S hExp x; have hBold_pos : 0 < Bold := lsRegBound_pos _ _
  have hlen : (scPadStep1 M).len = (scPadUnpack M.numRegs).len + ((scDispatchFrom rPadPC rPadIdx (scPadArm M) 0
    M.prog.length).len + (scPadRepack M.numRegs).len) := rfl
  have hp2 := scBlock_len_pos (scDispatchFrom rPadPC rPadIdx (scPadArm M) 0 M.prog.length)
  have hp3 := scBlock_len_pos (scPadRepack M.numRegs); rw [hlen] at hExit ⊢
  obtain ⟨hfU, hfDR⟩ := scFits_seq (hFits : SCFits S.prog off (.seq (scPadUnpack M.numRegs)
    (.seq (scDispatchFrom rPadPC rPadIdx (scPadArm M) 0 M.prog.length) (scPadRepack M.numRegs))))
  obtain ⟨hfD, hfR⟩ := scFits_seq hfDR
  have hU := scPadUnpack_spec M hM S hRegs hExp x hfU (by omega) s hpc hTwo hBold hBP u hu hsd hSD_B
  have hpc_u : pcOf Bold M.numRegs u.val < M.prog.length :=
    (by dsimp only [pcOf]; exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact u.isLt))
  let st' : Nat × (Nat → Nat) := match M.prog[pcOf Bold M.numRegs u.val]? with
    | none => (pcOf Bold M.numRegs u.val, decodeRegs Bold M.numRegs u.val)
    | some (.det ins) => lsExecInstr M.prog.length M.numRegs Bold x (pcOf Bold M.numRegs u.val)
        (decodeRegs Bold M.numRegs u.val) ins
    | some (.coinBranch n0 n1) => let nxt := if decide (sd % 2 = 1) then n1 else n0;
        (if nxt < M.prog.length then nxt else pcOf Bold M.numRegs u.val, decodeRegs Bold M.numRegs u.val)
  have hst_pc : st'.1 < M.prog.length := by dsimp only [st']; cases hget : M.prog[pcOf Bold M.numRegs u.val]? with
    | none => exact hpc_u | some ri => cases ri with
      | det ins => exact (lsExecInstr_valid hBold_pos x hpc_u (validRegs_decodeRegs hBold_pos _ _) ins).1
      | coinBranch _ _ => dsimp only; split_ifs <;> assumption
  have hst_regB : ∀ j, j < M.numRegs → st'.2 j < Bold := fun j hj => by
    dsimp only [st']; cases hget : M.prog[pcOf Bold M.numRegs u.val]? with
    | none => exact (validRegs_decodeRegs hBold_pos _ _ j).1 hj | some ri => cases ri with
      | det ins => exact (lsExecInstr_valid hBold_pos x hpc_u (validRegs_decodeRegs hBold_pos _ _) ins).2 j |>.1 hj
      | coinBranch _ _ => exact (validRegs_decodeRegs hBold_pos _ _ j).1 hj
  have hk_lt : ∀ r0, r0 < 48 → r0 < S.numRegs := fun _ h => Nat.lt_of_lt_of_le h (by omega)
  let Pre : (Nat → Nat) → List Nat → List (Nat × Nat) → Prop := fun regs keys stk =>
    regs rPadPC = pcOf Bold M.numRegs u.val ∧ regs rBold = Bold ∧ regs rPadCoin = sd % 2 ∧
    (∀ j < M.numRegs, regs (48 + j) = decodeRegs Bold M.numRegs u.val j) ∧
    (∀ j < 48, j ≠ rPadPC → j ≠ rPadCoin → j ≠ rPadTmp → j ≠ rPadIdx → regs j = s.regs j) ∧ keys = s.keys ∧ stk = s.stk
  let PArm : Nat → (Nat → Nat) → List Nat → List (Nat × Nat) → Prop := fun _ regs keys stk =>
    regs rBold = Bold ∧ regs rPadPC = st'.1 ∧ (∀ j < M.numRegs, regs (48 + j) = st'.2 j) ∧
    (∀ j < 48, j ≠ rPadPC → j ≠ rPadCoin → j ≠ rPadTmp → j ≠ rPadIdx → regs j = s.regs j) ∧ keys = s.keys ∧ stk = s.stk
  have hPres : ∀ regs keys stk i, i < B → Pre regs keys stk → Pre (updateReg S.numRegs B regs rPadIdx i) keys stk :=
    fun regs keys stk i _ ⟨hPC, hB, hC, hdig, hoth, hk, hst⟩ => ⟨by rw [updateReg_ne (by decide), hPC],
      by rw [updateReg_ne (by decide), hB], by rw [updateReg_ne (by decide), hC],
      fun j hj => by rw [updateReg_ne (by dsimp [rPadIdx]; omega), hdig j hj],
      fun j hj h1 h2 h3 h4 => by rw [updateReg_ne h4, hoth j hj h1 h2 h3 h4], hk, hst⟩
  have hD := scReaches_seq hU fun s1 ⟨hp1, hPC1, hCoin1, hdig1, hoth1, hk1, hs1⟩ => by
    have hD' := scReaches_dispatchFromPre (M := S) (x := x) (hk_lt _ (by decide)) (hk_lt _ (by decide)) (by decide)
      (scPadArm M) Pre hPres PArm 6 (fun i o sa hfa hExa hpa hPCa ⟨hPCa0, hBa, hCa, hdiga, hotha, hka, hsta⟩ => by
      by_cases hi_eq : i = pcOf Bold M.numRegs u.val
      · subst hi_eq; have hOne_a : sa.regs rOne = 1 :=
          (by rw [hotha _ (by decide) (by decide) (by decide) (by decide) (by decide), hOne])
        exact scReaches_mono (scPadArm_spec M hM S hRegs hExp x hfa hExa u sa hpa hBa hPCa hpc_u hCa hOne_a hdiga)
          le_rfl fun sf ⟨hpf, hPCf, hregf, hlowf, hkf, hsf⟩ => ⟨hpf, by rw [hlowf _ (by decide) (by decide) (by decide),
          hBa], hPCf, hregf, fun j hj h1 h2 h3 h4 => by rw [hlowf j hj h1 h4, hotha j hj h1 h2 h3 h4],
          hkf.trans hka, hsf.trans hsta⟩
      · exact absurd (hPCa.symm.trans hPCa0) hi_eq) M.prog.length 0 (off + (scPadUnpack M.numRegs).len) s1 hfD (by
        omega)
      hp1 (Nat.zero_le _) (by rw [hPC1, Nat.zero_add]; exact hpc_u) (by rw [Nat.zero_add]; exact hPL_B) ⟨hPC1,
      by rw [hoth1 _ (by decide) (by decide) (by decide) (by decide), hBold], hCoin1, hdig1,
      fun j hj h1 h2 h3 _ => hoth1 j hj h1 h2 h3, hk1, hs1⟩
    exact scReaches_mono hD' le_rfl fun sf ⟨hpf, hB', hPC', hreg', hoth', hk', hs'⟩ =>
      (⟨hpf, hB', hPC', hreg', hoth', hk', hs'⟩ : sf.pc = off + (scPadUnpack M.numRegs).len + (scDispatchFrom rPadPC
        rPadIdx (scPadArm M) 0 M.prog.length).len ∧ PArm 0 sf.regs sf.keys sf.stk)
  have hF := scReaches_seq hD fun s2 ⟨hp2, hB2, hPC2, hreg2, hoth2, hk2, hs2⟩ =>
    scReaches_mono (scPadRepack_spec M hM S hRegs hExp x hfR (by omega) s2 hp2 hB2 hPC2 hst_pc hreg2 hst_regB) le_rfl
      fun sf ⟨hpf, hUf, hothf, hkf, hsf⟩ => (⟨by omega, by rw [hUf]; dsimp only [padStep1, rlStep1, st']; rfl,
      fun j hj h1 h2 h3 h4 h5 => by rw [hothf j hj h5, hoth2 j hj h1 h2 h3 h4], hkf.trans hk2, hsf.trans hs2⟩ :
      sf.pc = off + ((scPadUnpack M.numRegs).len + ((scDispatchFrom rPadPC rPadIdx (scPadArm M) 0 M.prog.length).len +
        (scPadRepack M.numRegs).len)) ∧ sf.regs rEvalU = (padStep1 (rlStep1 M hM x) u sd).val ∧
      (∀ j < 48, j ≠ rPadPC → j ≠ rPadCoin → j ≠ rPadTmp → j ≠ rPadIdx → j ≠ rEvalU → sf.regs j = s.regs j) ∧
      sf.keys = s.keys ∧ sf.stk = s.stk)
  exact scReaches_mono hF (by
    have hUlen : (scPadUnpack M.numRegs).len = 1 + (1 + (M.numRegs + 1)) := by
      change 1 + (1 + (scForRange M.numRegs _).len) = _; rw [scForRange_unit_len _ (fun _ => rfl)]
    omega) fun _ h => h
private abbrev scEvalElseList : List SCBlock :=
  [ scDet (.dec rPopL), .atom (fun nxt => .keyGet rEvalKey rPopL nxt), scDet (.copy rVecB rPopS), scToeplitzHash,
    .atom (fun nxt => .stkPush rPopL rHashOut nxt), .atom (fun nxt => .stkPush rPopL rPopS nxt) ]
private def scEvalFBody (M : RLMachine) : SCBlock := .ifEq rPopL rZero (scPadStep1 M) (scSeqList scEvalElseList)
private def scEvalF (M : RLMachine) : SCBlock :=
  .seq (.atom fun nxt => .stkPush rEvalLvl rEvalSeed nxt) (.whileStk rPopL rPopS (scEvalFBody M))
private theorem scBlock_valid_evalF (M : RLMachine) (hM : M.WellFormed) {r off lim : Nat}
    (hr : M.numRegs + 48 ≤ r) (hExit : off + (scEvalF M).len < lim) : (scEvalF M).Valid r off lim := by
  have hr0 : ∀ x0, x0 < 48 → x0 < r := fun _ hx => Nat.lt_of_lt_of_le hx (by omega)
  have hlenF : (scEvalF M).len = 1 + (1 + (scEvalFBody M).len + 1) := rfl
  have hlenB : (scEvalFBody M).len = 1 + (scPadStep1 M).len + 1 + (scSeqList scEvalElseList).len := rfl
  have hAtom1 : (SCBlock.atom fun nxt => SCInstr.stkPush rEvalLvl rEvalSeed nxt).len = 1 := rfl
  have hp1 := scBlock_len_pos (scPadStep1 M); have hp2 := scBlock_len_pos (scSeqList scEvalElseList)
  rw [hlenF] at hExit; refine scBlock_valid_seq
    (scBlock_valid_atom' (by simp [SCInstr.valid, hr0 rEvalLvl (by decide), hr0 rEvalSeed (by decide)]; omega))
    (scBlock_valid_whileStk (by omega) (hr0 rPopL (by decide)) (hr0 rPopS (by decide))
      (by rw [hAtom1]; change off + 1 + (1 + (scEvalFBody M).len + 1) < lim; omega) ?_)
  refine scBlock_valid_ifEq (by omega) (hr0 rPopL (by decide)) (hr0 rZero (by decide))
    (by change off + 1 + 1 + (scEvalFBody M).len < lim; omega)
    (scBlock_valid_padStep1 M hM hr (by rw [hlenB] at hExit; omega)) ?_
  refine scBlock_valid_seqList (by omega) scEvalElseList (off + 1 + 1 + 1 + (scPadStep1 M).len + 1) lim
    (by rw [hlenB] at hExit; omega) fun b hb o' l' ho' => ?_
  rcases ((by simpa [scEvalElseList, List.mem_cons] using hb) :
      b = scDet (.dec rPopL) ∨ b = .atom (fun nxt => .keyGet rEvalKey rPopL nxt) ∨
      b = scDet (.copy rVecB rPopS) ∨ b = scToeplitzHash ∨
      b = .atom (fun nxt => .stkPush rPopL rHashOut nxt) ∨ b = .atom (fun nxt => .stkPush rPopL rPopS nxt)) with
    rfl | rfl | rfl | rfl | rfl | rfl
  · exact scV_dec (hr0 rPopL (by decide)) (by dsimp [SCBlock.len, scDet] at ho'; omega)
  · exact scBlock_valid_atom' (by
      dsimp [SCBlock.len] at ho'; simp [SCInstr.valid, hr0 rEvalKey (by decide), hr0 rPopL (by decide)]; omega)
  · exact scV_cp (hr0 rVecB (by decide)) (hr0 rPopS (by decide)) (by dsimp [SCBlock.len, scDet] at ho'; omega)
  · exact scBlock_valid_toeplitzHash (by omega) ho'
  · exact scBlock_valid_atom' (by
      dsimp [SCBlock.len] at ho'; simp [SCInstr.valid, hr0 rPopL (by decide), hr0 rHashOut (by decide)]; omega)
  · exact scBlock_valid_atom' (by
      dsimp [SCBlock.len] at ho'; simp [SCInstr.valid, hr0 rPopL (by decide), hr0 rPopS (by decide)]; omega)
private def natStackPot : List (Nat × Nat) → Nat
  | [] => 0
  | (l, _) :: rest => (2 ^ (l + 1) - 1) + natStackPot rest
private theorem natStackPot_map_eq {rBits : Nat} : ∀ stkVal : List (Nat × Fin (2 ^ rBits)),
    natStackPot (stkVal.map fun p => (p.1, p.2.val)) = evalStackPot stkVal
  | [] => rfl
  | (_, _) :: tl => by simp [natStackPot, evalStackPot, natStackPot_map_eq tl]
private theorem validLvlStk_succ_rest_length_le {hi l : Nat} {ls : List Nat}
    (hv : ValidLvlStk hi ((l + 1) :: ls)) : ls.length ≤ hi := by
  cases ls with
  | nil => simp
  | cons b tl =>
      have hlen := strictlyIncLevels_length_le hv.2; have hle := (strictlyIncLevels_le_hi hv.2).1
      have hb : l + 1 ≤ b := hv.1; simp only [List.length_cons]; omega
private theorem scReaches_whileStk_nil {M : SCMachine} {x : Word} {off dLvl dSeed : Nat} {body : SCBlock} (hFits :
    SCFits M.prog off (.whileStk dLvl dSeed body)) (hExit : off + (SCBlock.whileStk dLvl dSeed body).len <
    M.prog.length) (Inv : (Nat → Nat) → List Nat → List (Nat × Nat) → Prop) (Post : SCState → Prop) (pot : List (Nat ×
    Nat) → Nat) (bodyB : Nat) (hStep : ∀ (s : SCState) (lv sd : Nat) (rest : List (Nat × Nat)), s.stk = (lv, sd) ::
    rest → Inv s.regs s.keys
      s.stk → let s₁ : SCState := SCState.mk (off + 1) (updateReg M.numRegs (lsRegBound M.spaceExp x.length)
      (updateReg M.numRegs (lsRegBound M.spaceExp x.length) s.regs dLvl lv) dSeed sd) s.keys rest;
      SCReachesBounded M x s₁ (fun s' => s'.pc = off + 1 + body.len ∧ Inv s'.regs s'.keys s'.stk ∧
        pot s'.stk < pot s.stk) bodyB)
    (hDone : ∀ s, s.pc = off + (1 + body.len + 1) → s.stk = [] → Inv s.regs s.keys [] → Post s) :
    ∀ (maxIters : Nat) (s : SCState), s.pc = off → Inv s.regs s.keys s.stk → pot s.stk ≤ maxIters →
      SCReachesBounded M x s (fun s' => s'.pc = off + (1 + body.len + 1) ∧ Post s')
        (maxIters * (bodyB + 2) + 1) := by
  obtain ⟨h0, _, hback⟩ := scFits_while_parts (.whileStk dLvl dSeed)
    (fun nNE nE => .stkPop dLvl dSeed nE nNE) body rfl rfl hFits
  have hlen : (SCBlock.whileStk dLvl dSeed body).len = 1 + body.len + 1 := rfl
  have hlt0 : off < M.prog.length := by rw [hlen] at hExit; omega
  have hlt1 : off + 1 < M.prog.length := by rw [hlen] at hExit; omega
  have hltE2 : off + (1 + (body.len + 1)) < M.prog.length := by rw [hlen] at hExit; omega
  intro maxIters; induction maxIters with
  | zero =>
      intro s hpc hinv hpot; cases hstk : s.stk with
      | nil =>
          have hs : scStep M.prog M.numRegs (lsRegBound M.spaceExp x.length)
              (M.memCap x.length) (M.stkCap x.length) x s = { s with pc := off + (1 + body.len + 1) } := by
            dsimp only [scStep]; rw [hpc, h0, hstk]; simp [hltE2, Nat.add_assoc]
          exact scReaches_mono (scReaches_step hs (Post := fun s' => s'.pc = off + (1 + body.len + 1) ∧ Post s')
            ⟨rfl, hDone _ rfl hstk (by rw [← hstk]; exact hinv)⟩) (by simp) fun _ h => h
      | cons hd rest =>
          rcases hd with ⟨lv, sd⟩; exfalso; obtain ⟨t, _, _, _, hdec⟩ := hStep s lv sd rest hstk hinv; omega
  | succ maxIters ih =>
      intro s hpc hinv hpot; cases hstk : s.stk with
      | nil =>
          have hs : scStep M.prog M.numRegs (lsRegBound M.spaceExp x.length)
              (M.memCap x.length) (M.stkCap x.length) x s = { s with pc := off + (1 + body.len + 1) } := by
            dsimp only [scStep]; rw [hpc, h0, hstk]; simp [hltE2, Nat.add_assoc]
          exact scReaches_mono (scReaches_step hs (Post := fun s' => s'.pc = off + (1 + body.len + 1) ∧ Post s')
            ⟨rfl, hDone _ rfl hstk (by rw [← hstk]; exact hinv)⟩) (by omega) fun _ h => h
      | cons hd rest =>
          rcases hd with ⟨lv, sd⟩
          have hs : scStep M.prog M.numRegs (lsRegBound M.spaceExp x.length)
              (M.memCap x.length) (M.stkCap x.length) x s =
              SCState.mk (off + 1) (updateReg M.numRegs (lsRegBound M.spaceExp x.length)
                (updateReg M.numRegs (lsRegBound M.spaceExp x.length) s.regs dLvl lv) dSeed sd) s.keys rest := by
            dsimp only [scStep]; rw [hpc, h0, hstk]; simp [hlt1]
          have hb := scReaches_seq (scReaches_step hs rfl) (fun _ h => by subst h; exact hStep s lv sd rest hstk hinv)
          have hb2 := scReaches_seq hb fun s' ⟨hpc', hinv', hdec⟩ => scReaches_step (scStep_jump (hpc' ▸ hback) hlt0)
            (Post := fun s'' =>
              s''.pc = off ∧ Inv s''.regs s''.keys s''.stk ∧ pot s''.stk < pot s.stk) ⟨rfl, hinv', hdec⟩
          exact scReaches_mono (scReaches_seq hb2 fun s'' ⟨hpc'', hinv'', _⟩ => ih s'' hpc'' hinv'' (by omega))
            (by ring_nf; omega) fun _ h => h
private theorem scEvalF_spec (M : RLMachine) (hM : M.WellFormed) (S : SCMachine) (hRegs : S.numRegs = M.numRegs + 48)
    (hExp : S.spaceExp = nisanSpaceExp M) (x : Word) {off k rBits lvl xSeed : Nat} (hFits : SCFits S.prog off (scEvalF
    M)) (hExit : off + (scEvalF M).len < S.prog.length) (s : SCState) (hpc : s.pc = off) (hInit : NisanInitOut M S
    x.length k rBits s.regs) (hlvl : lvl ≤ k) (hx_lt : xSeed < 2 ^ rBits) (u : Fin (M.configCount x.length)) (hU :
    s.regs rEvalU = u.val) (hLvl : s.regs rEvalLvl = lvl) (hSeed : s.regs rEvalSeed = xSeed) (hStk : s.stk = [])
    (keyFn : Nat → Nat) (hKeyB : ∀ j, keyFn j < (2 ^ rBits) ^ 3) (hKeys : ∀ j < lvl, s.keys.getD j 0 = keyFn j) :
    SCReachesBounded S x s (fun s' => s'.pc = off + (scEvalF M).len ∧ s'.regs rEvalU = (evalFLevel rBits (rlStep1 M hM
    x) keyFn lvl u ⟨xSeed, hx_lt⟩).val ∧ (∀ j0 < 48, j0 ≤ rBoldPow ∨ j0 = rEvalLvl ∨ j0 = rEvalSeed ∨ rCand ≤ j0 →
    s'.regs j0 = s.regs j0) ∧ s'.keys = s.keys ∧ s'.stk = []) ((2 ^ (k + 1) - 1) * (5 * M.numRegs + 10 * M.prog.length
    + 15 * rBits ^ 2 + 28 * rBits + 30) + 2) := by
  obtain ⟨hD_pos, h2k_lt_D, hk_lt_D, h2rB, hD3_ltB, _⟩ := nisan_init_bounds_B M hM S hExp hInit
  let B := lsRegBound S.spaceExp x.length; have hD_ltB : 2 ^ rBits < B := lt_of_le_of_lt
    ((Nat.pow_one (2 ^ rBits)).symm.trans_le (Nat.pow_le_pow_right hD_pos (by decide : 1 ≤ 3))) hD3_ltB
  have hk_lt : ∀ r0, r0 < 48 → r0 < S.numRegs := fun _ h => Nat.lt_of_lt_of_le h (by omega)
  have hlenF : (scEvalF M).len = 1 + (1 + (scEvalFBody M).len + 1) := rfl
  have hlenB : (scEvalFBody M).len = 1 + (scPadStep1 M).len + 1 + (scSeqList scEvalElseList).len := rfl
  have hpBody := scBlock_len_pos (scEvalFBody M)
  obtain ⟨hf1, hfW⟩ := scFits_seq (hFits : SCFits S.prog off
    (.seq (.atom fun nxt => .stkPush rEvalLvl rEvalSeed nxt) (.whileStk rPopL rPopS (scEvalFBody M))))
  have hPush0 := scReaches_stkPushAtom (M := S) (x := x) hf1 (by rw [hlenF] at hExit; omega) s hpc
    (by rw [hStk]; have hcap := hInit.k_add2_le_stkCap; change ([] : List (Nat × Nat)).length < S.stkCap x.length
        simp only [List.length_nil]; omega)
  let Inv : (Nat → Nat) → List Nat → List (Nat × Nat) → Prop := fun regs keys stk =>
    ∃ (u' : Fin (M.configCount x.length)) (stkVal : List (Nat × Fin (2 ^ rBits))),
      regs rEvalU = u'.val ∧ stk = stkVal.map (fun p => (p.1, p.2.val)) ∧ ValidLvlStk lvl (stkVal.map Prod.fst) ∧
      evalStackVal rBits (rlStep1 M hM x) keyFn u' stkVal = evalFLevel rBits (rlStep1 M hM x) keyFn lvl u ⟨xSeed, hx_lt⟩
      ∧ (∀ j0 < 48, j0 ≤ rBoldPow ∨ j0 = rEvalLvl ∨ j0 = rEvalSeed ∨ rCand ≤ j0 → regs j0 = s.regs j0) ∧ keys = s.keys
  let bodyB := 5 * M.numRegs + 10 * M.prog.length + 15 * rBits ^ 2 + 28 * rBits + 28
  have hB2 : bodyB + 2 = 5 * M.numRegs + 10 * M.prog.length + 15 * rBits ^ 2 + 28 * rBits + 30 := rfl
  refine scReaches_mono (scReaches_seq (b₂ := (2 ^ (k + 1) - 1) * (bodyB + 2) + 1) (R := fun s' => s'.pc = off +
    (scEvalF M).len ∧ s'.regs rEvalU = (evalFLevel rBits (rlStep1 M hM x) keyFn lvl u ⟨xSeed, hx_lt⟩).val ∧ (∀ j0 <
    48, j0 ≤ rBoldPow ∨ j0 = rEvalLvl ∨ j0 = rEvalSeed ∨ rCand ≤ j0 → s'.regs j0 = s.regs j0) ∧ s'.keys = s.keys ∧
    s'.stk = []) hPush0 fun s1 hs1 => ?_) (by rw [hB2]; omega) fun _ h => h
  rw [hs1]; have hlvl_B : lvl < B := lt_trans (lt_of_le_of_lt hlvl hk_lt_D) hD_ltB
  have hx_B : xSeed < B := lt_trans hx_lt hD_ltB; have hInv1 : Inv s.regs s.keys [(lvl, xSeed)] :=
    ⟨u, [(lvl, ⟨xSeed, hx_lt⟩)], hU, rfl, le_rfl, rfl, fun _ _ _ => rfl, rfl⟩
  have hstk1 : (s.regs rEvalLvl % B, s.regs rEvalSeed % B) :: s.stk = [(lvl, xSeed)] := by
    rw [hLvl, hSeed, hStk, Nat.mod_eq_of_lt hlvl_B, Nat.mod_eq_of_lt hx_B]
  rw [hstk1]; have hfW' : SCFits S.prog (off + 1) (.whileStk rPopL rPopS (scEvalFBody M)) := hfW
  have hExW : off + 1 + (SCBlock.whileStk rPopL rPopS (scEvalFBody M)).len < S.prog.length := by
    rw [hlenF] at hExit; change off + 1 + (1 + (scEvalFBody M).len + 1) < S.prog.length at *; omega
  have hwhile := scReaches_whileStk_nil (M := S) (x := x) (off := off + 1) (dLvl := rPopL) (dSeed := rPopS)
    (body := scEvalFBody M) hfW' hExW Inv
    (fun sf => sf.regs rEvalU = (evalFLevel rBits (rlStep1 M hM x) keyFn lvl u ⟨xSeed, hx_lt⟩).val ∧
      (∀ j0 < 48, j0 ≤ rBoldPow ∨ j0 = rEvalLvl ∨ j0 = rEvalSeed ∨ rCand ≤ j0 → sf.regs j0 = s.regs j0) ∧
      sf.keys = s.keys ∧ sf.stk = [])
    natStackPot bodyB
    (fun sw lv sd rest hsw_stk ⟨u', stkVal, hUw, hstkw, hvalw, heqw, hothw, hkw⟩ => by
      rcases stkVal with _ | ⟨⟨lv', sd'⟩, restVal⟩
      · rw [hstkw] at hsw_stk; simp at hsw_stk
      · rw [hsw_stk] at hstkw; simp only [List.map_cons, List.cons.injEq, Prod.mk.injEq] at hstkw
        have hlv_eq : lv' = lv := hstkw.1.1.symm; have hsd_eq : sd'.val = sd := hstkw.1.2.symm
        have hrest_eq : rest = restVal.map (fun p => (p.1, p.2.val)) := hstkw.2; subst hlv_eq
        let s2 : SCState := SCState.mk (off + 1 + 1)
          (updateReg S.numRegs B (updateReg S.numRegs B sw.regs rPopL lv') rPopS sd) sw.keys rest
        have hlv_B : lv' < B := lt_trans (lt_of_le_of_lt ((evalStackStep_validLvlStk rBits (rlStep1 M hM x) keyFn lvl
          (u := u') hvalw).2 _ List.mem_cons_self) (lt_of_le_of_lt hlvl hk_lt_D)) hD_ltB
        have hsd_B : sd < B := by rw [← hsd_eq]; exact lt_trans sd'.isLt hD_ltB
        have hs2_L : s2.regs rPopL = lv' := by
          dsimp [s2]; rw [updateReg_ne (by decide), updateReg_same (hk_lt _ (by decide)), Nat.mod_eq_of_lt hlv_B]
        have hs2_S : s2.regs rPopS = sd := by
          dsimp [s2]; rw [updateReg_same (hk_lt _ (by decide)), Nat.mod_eq_of_lt hsd_B]
        have hs2_Z : s2.regs rZero = 0 := by
          dsimp [s2]; rw [updateReg_ne (by decide), updateReg_ne (by decide),
            hothw _ (by decide) (Or.inl (by decide)), hInit.zero_eq]
        have hs2_U : s2.regs rEvalU = u'.val := by
          dsimp [s2]; rw [updateReg_ne (by decide), updateReg_ne (by decide), hUw]
        have hs2_oth : ∀ j0 < 48, j0 ≤ rBoldPow ∨ j0 = rEvalLvl ∨ j0 = rEvalSeed ∨ rCand ≤ j0 →
            s2.regs j0 = s.regs j0 := fun j0 hj0 hc => by
          dsimp [s2]; rw [updateReg_ne (by dsimp [rPopS, rBoldPow, rEvalLvl, rEvalSeed, rCand] at hc ⊢; omega),
            updateReg_ne (by dsimp [rPopL, rBoldPow, rEvalLvl, rEvalSeed, rCand] at hc ⊢; omega), hothw j0 hj0 hc]
        have hfBody := (scFits_while_parts (.whileStk rPopL rPopS)
          (fun nNE nE => .stkPop rPopL rPopS nE nNE) (scEvalFBody M) rfl rfl hfW').2.1
        have hExBody : off + 1 + 1 + (scEvalFBody M).len < S.prog.length := by
          change off + 1 + (1 + (scEvalFBody M).len + 1) < S.prog.length at hExW; omega
        have hfP := scFits_if_parts (.ifEq rPopL rZero)
          (fun nT nE => .det (.branchEq rPopL rZero nT nE)) (scPadStep1 M) (scSeqList scEvalElseList) rfl rfl hfBody
        refine scReaches_mono
          (scReaches_ifEq hfBody hExBody rfl
            (Post := fun sf => Inv sf.regs sf.keys sf.stk ∧ natStackPot sf.stk < natStackPot sw.stk)
            (budget := bodyB - 2)
            (fun heq => by
              have hlv0 : lv' = 0 := by rw [← hs2_L, heq, hs2_Z]
              subst hlv0; have hPad := scPadStep1_spec M hM S hRegs hExp x hfP.2.1 (by rw [hlenB] at hExBody; omega)
                { s2 with pc := off + 1 + 1 + 1 } rfl (by rw [hs2_oth _ (by decide) (Or.inl (by decide)), hInit.one_eq])
                (by rw [hs2_oth _ (by decide) (Or.inl (by decide)), hInit.two_eq])
                (by rw [hs2_oth _ (by decide) (Or.inl (by decide)), hInit.bold_eq])
                (by rw [hs2_oth _ (by decide) (Or.inl (by decide)), hInit.boldPow_eq]) u' hs2_U
                (hs2_S.trans hsd_eq.symm) (by rw [hsd_eq]; exact hsd_B)
              refine scReaches_mono hPad (by omega) fun sf ⟨hpf, hUf, hothf, hkf, hsf⟩ => ?_
              have hstep' := evalStackStep_validLvlStk rBits (rlStep1 M hM x) keyFn lvl (u := u') hvalw
              have hpres' := evalStackStep_preserves rBits (rlStep1 M hM x) keyFn (u', (0, sd') :: restVal)
              have hpot' := evalStackStep_pot rBits (rlStep1 M hM x) keyFn (u := u')
                (stk := (0, sd') :: restVal) (by simp)
              dsimp only [evalStackStep] at hstep' hpres' hpot'
              refine ⟨hpf, ⟨padStep1 (rlStep1 M hM x) u' sd'.val, restVal, hUf, by rw [hsf]; exact hrest_eq,
                hstep'.1, hpres'.trans heqw, fun j0 hj0 hc => by
                  have hne5 : j0 ≠ rPadPC ∧ j0 ≠ rPadCoin ∧ j0 ≠ rPadTmp ∧ j0 ≠ rPadIdx ∧ j0 ≠ rEvalU := by
                    dsimp only [rPadPC, rPadCoin, rPadTmp, rPadIdx, rEvalU, rBoldPow, rEvalLvl, rEvalSeed,
                      rCand] at hc ⊢; omega
                  rw [hothf j0 hj0 hne5.1 hne5.2.1 hne5.2.2.1 hne5.2.2.2.1 hne5.2.2.2.2, hs2_oth j0 hj0 hc],
                by rw [hkf, hkw]⟩, ?_⟩
              rw [hsf]; dsimp only [s2]; have hmap0 : ((0, sd) :: rest : List (Nat × Nat)) =
                  ((0, sd') :: restVal).map (fun p => (p.1, p.2.val)) := by rw [← hsd_eq, hrest_eq]; rfl
              rw [hrest_eq, natStackPot_map_eq, hpot', hsw_stk, hmap0, natStackPot_map_eq]
              simp only [evalStackPot]; omega)
          (fun hne => by
            cases hlv' : lv' with
            | zero => exact absurd (by rw [hs2_L, hs2_Z, hlv']) hne
            | succ l =>
                subst hlv'; have hval_pop := evalStackStep_validLvlStk rBits (rlStep1 M hM x) keyFn lvl (u := u') hvalw
                have hl_lt_lvl : l < lvl := by have := hval_pop.2 (l + 1, sd') List.mem_cons_self; omega
                have hrest_le : restVal.length ≤ lvl := by
                  have h := validLvlStk_succ_rest_length_le (by simpa using hvalw); rwa [List.length_map] at h
                have hk_rest1 : rest.length < S.stkCap x.length := by
                  rw [hrest_eq, List.length_map]
                  exact lt_of_le_of_lt hrest_le (by have := hInit.k_add2_le_stkCap; omega)
                have hk_rest2 : rest.length + 1 < S.stkCap x.length := by
                  rw [hrest_eq, List.length_map]
                  exact lt_of_le_of_lt (Nat.succ_le_succ hrest_le) (by have := hInit.k_add2_le_stkCap; omega)
                let hx : Fin (2 ^ rBits) := ⟨toeplitzHashNat rBits (keyFn l) sd'.val, toeplitzHashNat_lt _ _ _⟩
                let offE := off + 1 + 1 + 1 + (scPadStep1 M).len + 1
                have hfE : SCFits S.prog offE (scSeqList scEvalElseList) := hfP.2.2.2
                have hExE : offE + (scSeqList scEvalElseList).len < S.prog.length := by
                  rw [hlenB] at hExBody; dsimp [offE]; omega
                let Q : Nat → (Nat → Nat) → List Nat → List (Nat × Nat) → Prop := fun stp regs keys stk =>
                  regs rEvalU = u'.val ∧ regs rPopL = l ∧ regs rPopS = sd ∧ (∀ j0 < 48, j0 ≤ rBoldPow ∨ j0 = rEvalLvl ∨
                    j0 = rEvalSeed ∨ rCand ≤ j0 → regs j0 = s.regs j0) ∧ keys = s.keys ∧ match stp with
                  | 0 => False | 1 => stk = rest | 2 => stk = rest ∧ regs rEvalKey = keyFn l
                  | 3 => stk = rest ∧ regs rEvalKey = keyFn l ∧ regs rVecB = sd
                  | 4 => stk = rest ∧ regs rHashOut = hx.val | 5 => stk = (l, hx.val) :: rest
                  | _ => stk = (l, sd) :: (l, hx.val) :: rest
                let bList := [1, 1, 1, 15 * rBits ^ 2 + 28 * rBits + 14, 1, 1]
                have hElseStep : ∀ stp (hstp : stp < scEvalElseList.length) (b : SCBlock), scEvalElseList[stp] = b →
                    ∀ o, SCFits S.prog o b → o + b.len < S.prog.length → ∀ sa, Q stp sa.regs sa.keys sa.stk →
                    sa.pc = o → SCReachesBounded S x sa (fun sf => sf.pc = o + b.len ∧
                      Q (stp + 1) sf.regs sf.keys sf.stk) (bList.getD stp 0) := by
                  intro stp hstp b hb o hfb hExb sa ⟨hUa, hLa, hSa, hotha, hka, hmid⟩ hpca
                  rcases stp with _ | _ | _ | _ | _ | _ | _ <;>
                    simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hb
                  · exact False.elim hmid
                  · subst hb; rcases hmid with rfl
                    exact scReaches_mono (scReaches_keyGetAtom hfb hExb sa hpca) le_rfl fun sf hsf => by
                      rw [hsf]; dsimp only
                      exact ⟨rfl, by rw [updateReg_ne (by decide), hUa],
                        by rw [updateReg_ne (by decide), hLa],
                        by rw [updateReg_ne (by decide), hSa], fun j0 hj0 hc => by
                          rw [updateReg_ne (by dsimp [rEvalKey, rBoldPow, rEvalLvl, rEvalSeed, rCand] at hc ⊢; omega),
                            hotha j0 hj0 hc],
                        hka, rfl, by rw [updateReg_same (hk_lt _ (by decide)), hka, hLa, hKeys l hl_lt_lvl,
                          Nat.mod_eq_of_lt (lt_trans (hKeyB l) hD3_ltB)]⟩
                  · subst hb; rcases hmid with ⟨rfl, hKa⟩
                    exact scReaches_mono (scReaches_detCopy hfb hExb sa hpca (hk_lt _ (by decide))
                      (by rw [hSa]; exact hsd_B)) le_rfl fun sf ⟨hpf, hof, hnef, hkf, hsf⟩ =>
                      ⟨hpf, by rw [hnef _ (by decide), hUa], by rw [hnef _ (by decide), hLa],
                        by rw [hnef _ (by decide), hSa], fun j0 hj0 hc => by
                          rw [hnef _ (by dsimp [rVecB, rBoldPow, rEvalLvl, rEvalSeed, rCand] at hc ⊢; omega),
                            hotha j0 hj0 hc], hkf.trans hka, hsf, by rw [hnef _ (by decide), hKa], by rw [hof, hSa]⟩
                  · subst hb; rcases hmid with ⟨rfl, hKa, hVa⟩
                    exact scReaches_mono (scToeplitzHash_spec S (by omega) x hfb hExb sa hpca hInit.rb_pos
                      h2rB (hKeyB l) (by rw [← hsd_eq]; exact sd'.isLt) hD3_ltB
                      (by rw [hotha _ (by decide) (Or.inl (by decide)), hInit.two_eq])
                      (by rw [hotha _ (by decide) (Or.inl (by decide)), hInit.rb_eq])
                      (by rw [hotha _ (by decide) (Or.inl (by decide)), hInit.d_eq]) hKa hVa)
                      le_rfl fun sf ⟨hpf, hHOf, hothf, hkf, hsf⟩ =>
                      ⟨hpf, by rw [hothf _ (by decide) (Or.inl (by decide)), hUa],
                        by rw [hothf _ (by decide) (Or.inl (by decide)), hLa],
                        by rw [hothf _ (by decide) (Or.inl (by decide)), hSa], fun j0 hj0 hc => by
                          rw [hothf j0 hj0 (by
                            dsimp [rHashOut, rHTmp3, rBoldPow, rEvalLvl, rEvalSeed, rCand] at hc ⊢; omega),
                            hotha j0 hj0 hc], hkf.trans hka, hsf, by rw [hHOf, ← hsd_eq]⟩
                  · subst hb; rcases hmid with ⟨hstka, hHOf⟩
                    exact scReaches_mono (scReaches_stkPushAtom hfb hExb sa hpca (by rw [hstka]; exact hk_rest1))
                      le_rfl fun sf hsf => by
                        rw [hsf]; have hhx_B : hx.val < B := lt_trans hx.isLt hD_ltB
                        refine ⟨rfl, hUa, hLa, hSa, hotha, hka, ?_⟩
                        show (sa.regs rPopL % B, sa.regs rHashOut % B) :: sa.stk = (l, hx.val) :: rest
                        rw [hLa, hHOf, hstka, Nat.mod_eq_of_lt (by omega : l < B), Nat.mod_eq_of_lt hhx_B]
                  · subst hb; have hstka : sa.stk = (l, hx.val) :: rest := hmid
                    exact scReaches_mono (scReaches_stkPushAtom hfb hExb sa hpca (by rw [hstka]; exact hk_rest2))
                      le_rfl fun sf hsf => by
                        rw [hsf]; refine ⟨rfl, hUa, hLa, hSa, hotha, hka, ?_⟩
                        show (sa.regs rPopL % B, sa.regs rPopS % B) :: sa.stk = (l, sd) :: (l, hx.val) :: rest
                        rw [hLa, hSa, hstka, Nat.mod_eq_of_lt (by omega : l < B), Nat.mod_eq_of_lt hsd_B]
                  · simp [scEvalElseList] at hstp; omega
                have hElseLen : (scSeqList scEvalElseList).len = 1 + (scSeqList scEvalElseList.tail).len := rfl
                have hdec0 := scReaches_detDec (scFits_seq hfE).1
                  (by have := scBlock_len_pos (scSeqList scEvalElseList.tail); omega)
                  { pc := offE, regs := s2.regs, keys := s2.keys, stk := s2.stk } rfl (hk_lt _ (by decide))
                  (by show s2.regs rPopL - 1 < B; rw [hs2_L]; omega)
                have hseqRest := scReaches_seq hdec0 fun s3 ⟨hp3, hL3, hne3, hk3, hs3⟩ =>
                  scReaches_seqList scEvalElseList.tail (offE + 1) (fun i => Q (i + 1)) bList.tail rfl
                    (fun i hi bx hbx o hfb hExb sa hQa hpca => hElseStep (i + 1) (by simp at hi ⊢; omega) bx
                      (by simpa using hbx) o hfb hExb sa hQa hpca) s3 (scFits_seq hfE).2 (by omega)
                    ⟨by rw [hne3 _ (by decide), hs2_U], by rw [hL3, hs2_L]; simp, by rw [hne3 _ (by decide), hs2_S],
                      fun j0 hj0 hc => by
                        rw [hne3 _ (by dsimp [rPopL, rBoldPow, rEvalLvl, rEvalSeed, rCand] at hc ⊢; omega),
                          hs2_oth j0 hj0 hc],
                      by rw [hk3, hkw], by rw [hs3]; rfl⟩ hp3
                refine scReaches_mono hseqRest (by dsimp only [bodyB, bList, scEvalElseList]; simp; omega)
                  fun sf ⟨hpf, hUf, _, _, hothf, hkf, hstkf⟩ => ?_
                have hstep' := evalStackStep_validLvlStk rBits (rlStep1 M hM x) keyFn lvl (u := u') hvalw
                have hpres' := evalStackStep_preserves rBits (rlStep1 M hM x) keyFn (u', (l + 1, sd') :: restVal)
                have hpot' := evalStackStep_pot rBits (rlStep1 M hM x) keyFn (u := u')
                  (stk := (l + 1, sd') :: restVal) (by simp)
                dsimp only [evalStackStep] at hstep' hpres' hpot'
                refine ⟨by rw [hpf, hElseLen]; dsimp [offE]; omega,
                  ⟨u', (l, sd') :: (l, hx) :: restVal, hUf, by rw [hstkf, ← hsd_eq, hrest_eq]; rfl, hstep'.1,
                    hpres'.trans heqw, hothf, hkf⟩, ?_⟩
                rw [hstkf, ← hsd_eq, hrest_eq]
                have hmap : (l, sd'.val) :: (l, hx.val) :: restVal.map (fun p => (p.1, p.2.val)) =
                    ((l, sd') :: (l, hx) :: restVal).map (fun p => (p.1, p.2.val)) := rfl
                have hmap2 : ((l + 1, sd) :: rest : List (Nat × Nat)) =
                    ((l + 1, sd') :: restVal).map (fun p => (p.1, p.2.val)) := by rw [← hsd_eq, hrest_eq]; rfl
                rw [hmap, natStackPot_map_eq, hpot', hsw_stk, hmap2, natStackPot_map_eq]
                have hpos : 2 ≤ 2 ^ (l + 1 + 1) :=
                  le_trans (by decide) (Nat.pow_le_pow_right (by decide) (by omega : 1 ≤ l + 1 + 1))
                dsimp only [evalStackPot]; omega)) (by omega) fun sf ⟨hpf, hex⟩ => ⟨by rw [hlenB]; exact hpf, hex⟩)
    (fun sf _ hstkf ⟨u', stkVal, hUf, hstkv, _, heqf, hothf, hkf⟩ => by
      cases stkVal with
      | nil => exact ⟨by rw [hUf, ← heqf]; rfl, hothf, hkf, hstkf⟩
      | cons hd tl => simp at hstkv)
    (2 ^ (k + 1) - 1) { s with pc := off + 1, stk := [(lvl, xSeed)] } rfl hInv1
    (by
      have h0 : ([(lvl, xSeed)] : List (Nat × Nat)) =
          ([(lvl, ⟨xSeed, hx_lt⟩)] : List (Nat × Fin (2 ^ rBits))).map (fun p => (p.1, p.2.val)) := rfl
      rw [h0, natStackPot_map_eq]; dsimp [evalStackPot]
      have hpow : 2 ^ (lvl + 1) ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by decide) (by omega); omega)
  exact scReaches_mono hwhile (by rw [hB2]) fun sf ⟨hpf, hex⟩ => ⟨by
    rw [hlenF]; rw [show off + 1 + (1 + (scEvalFBody M).len + 1) =
      off + (1 + (1 + ((scEvalFBody M).len + 1))) by omega] at hpf; exact hpf, hex⟩
private def scSub (dst a b : Nat) : SCBlock := .atom (fun nxt => .sub dst a b nxt)
private def scIsGoodYBody (M : RLMachine) : SCBlock :=
  .seq (scDet (.copy rEvalU rMidV)) (.seq (scDet (.copy rEvalSeed rY))
    (.seq (scEvalF M) (.seq (.ifEq rEvalU rW (scDet (.inc rSqCnt)) scSkip) (scDet (.inc rY)))))
private def scIsGoodXBody (M : RLMachine) : SCBlock :=
  .seq (.seq (scDet (.copy rEvalU rU)) (.seq (scDet (.copy rEvalSeed rX))
      (.seq (scEvalF M) (scDet (.copy rMidV rEvalU)))))
    (.seq (.seq (scDet (.copy rEvalKey rCand)) (.seq (scDet (.copy rVecB rX)) scToeplitzHash))
      (.seq (.seq (scDet (.copy rEvalU rMidV)) (.seq (scDet (.copy rEvalSeed rHashOut))
          (.seq (scEvalF M) (.ifEq rEvalU rW (scDet (.inc rHashCnt)) scSkip))))
        (.seq (scDet (.setConst rY 0)) (.seq (.whileLt rY rD (scIsGoodYBody M)) (scDet (.inc rX))))))
private def scIsGoodWBody (M : RLMachine) : SCBlock :=
  .seq (.seq (scDet (.setConst rHashCnt 0)) (.seq (scDet (.setConst rSqCnt 0)) (scDet (.setConst rX 0))))
    (.seq (.whileLt rX rD (scIsGoodXBody M)) (.seq (scDet (.mul rGTmp1 rD rHashCnt)) (.seq (.ifLt rGTmp1 rSqCnt (scSub
      rGTmp2 rSqCnt rGTmp1) (scSub rGTmp2 rGTmp1 rSqCnt)) (.seq (scDet (.add rRowErr rRowErr rGTmp2)) (scDet (.inc
      rW))))))
private def scIsGoodUBody (M : RLMachine) : SCBlock :=
  .seq (.seq (scDet (.setConst rRowErr 0)) (scDet (.setConst rW 0)))
    (.seq (.whileLt rW rN (scIsGoodWBody M)) (.seq (scDet (.mul rGTmp1 rRowErr rDeltaDen)) (.seq (.ifLt rD2 rGTmp1
      (scDet (.setConst rIsGood 0)) scSkip) (scDet (.inc rU)))))
private def scIsGoodKey (M : RLMachine) : SCBlock :=
  .seq (scDet (.setConst rIsGood 1)) (.seq (scDet (.setConst rU 0)) (.whileLt rU rN (scIsGoodUBody M)))
private theorem scIsGoodYBody_len (M : RLMachine) : (scIsGoodYBody M).len = (scEvalF M).len + 7 := by
  dsimp only [scIsGoodYBody, SCBlock.len, scDet, scSkip]; omega
private theorem scIsGoodXBody_len (M : RLMachine) : (scIsGoodXBody M).len = 2 * (scEvalF M).len + scToeplitzHash.len +
    (scIsGoodYBody M).len + 15 := by dsimp only [scIsGoodXBody, SCBlock.len, scDet, scSkip]; omega
private theorem scIsGoodWBody_len (M : RLMachine) : (scIsGoodWBody M).len = (scIsGoodXBody M).len + 12 := by
  dsimp only [scIsGoodWBody, SCBlock.len, scDet, scSub, scSkip]; omega
private theorem scIsGoodUBody_len (M : RLMachine) : (scIsGoodUBody M).len = (scIsGoodWBody M).len + 10 := by
  dsimp only [scIsGoodUBody, SCBlock.len, scDet, scSkip]; omega
private theorem scIsGoodKey_len (M : RLMachine) : (scIsGoodKey M).len = (scIsGoodUBody M).len + 4 := by
  dsimp only [scIsGoodKey, SCBlock.len, scDet]; omega
private theorem scBlock_valid_isGoodKey (M : RLMachine) (hM : M.WellFormed) {r off lim : Nat}
    (hr : M.numRegs + 48 ≤ r) (hExit : off + (scIsGoodKey M).len < lim) : (scIsGoodKey M).Valid r off lim := by
  have hr0 : ∀ x0, x0 < 48 → x0 < r := fun _ hx => Nat.lt_of_lt_of_le hx (by omega)
  have hvC : ∀ d v o l, d < 48 → o + 1 < l → (scDet (.setConst d v)).Valid r o l :=
    fun _ _ _ _ hd ho => scV_sc (hr0 _ hd) ho
  have hvCp : ∀ d a o l, d < 48 → a < 48 → o + 1 < l → (scDet (.copy d a)).Valid r o l :=
    fun _ _ _ _ hd ha ho => scV_cp (hr0 _ hd) (hr0 _ ha) ho
  have hvInc : ∀ d o l, d < 48 → o + 1 < l → (scDet (.inc d)).Valid r o l := fun _ _ _ hd ho => scV_inc (hr0 _ hd) ho
  have hvMul : ∀ d a b o l, d < 48 → a < 48 → b < 48 → o + 1 < l → (scDet (.mul d a b)).Valid r o l :=
    fun _ _ _ _ _ hd ha hb ho => scV_mul (hr0 _ hd) (hr0 _ ha) (hr0 _ hb) ho
  have hvY : ∀ o l, o + (scIsGoodYBody M).len < l → (scIsGoodYBody M).Valid r o l := fun o l ho => by
    rw [scIsGoodYBody_len] at ho; dsimp only [scIsGoodYBody]
    refine scBlock_valid_seq (hvCp _ _ _ _ (by decide) (by decide) (by omega)) ?_; dsimp only [SCBlock.len, scDet]
    refine scBlock_valid_seq (hvCp _ _ _ _ (by decide) (by decide) (by omega)) ?_; dsimp only [SCBlock.len, scDet]
    refine scBlock_valid_seq (scBlock_valid_evalF M hM hr (by omega)) ?_
    refine scBlock_valid_seq (scBlock_valid_ifEq (by omega) (hr0 _ (by decide)) (hr0 _ (by decide))
      (by dsimp only [SCBlock.len, scDet, scSkip]; omega) (hvInc _ _ _ (by decide) (by omega))
      (scBlock_valid_skip (by omega) (by dsimp only [SCBlock.len, scDet, scSkip]; omega))) ?_
    dsimp only [SCBlock.len, scDet, scSkip]; exact hvInc _ _ _ (by decide) (by omega)
  have hvX : ∀ o l, o + (scIsGoodXBody M).len < l → (scIsGoodXBody M).Valid r o l := fun o l ho => by
    rw [scIsGoodXBody_len] at ho; dsimp only [scIsGoodXBody]
    refine scBlock_valid_seq (scBlock_valid_seq (hvCp _ _ _ _ (by decide) (by decide) (by omega)) ?_) ?_
    · dsimp only [SCBlock.len, scDet]
      refine scBlock_valid_seq (hvCp _ _ _ _ (by decide) (by decide) (by omega)) ?_; dsimp only [SCBlock.len, scDet]
      refine scBlock_valid_seq (scBlock_valid_evalF M hM hr (by omega)) ?_
      exact hvCp _ _ _ _ (by decide) (by decide) (by omega)
    · dsimp only [SCBlock.len, scDet]
      refine scBlock_valid_seq (scBlock_valid_seq (hvCp _ _ _ _ (by decide) (by decide) (by omega)) ?_) ?_
      · dsimp only [SCBlock.len, scDet]
        refine scBlock_valid_seq (hvCp _ _ _ _ (by decide) (by decide) (by omega)) ?_; dsimp only [SCBlock.len, scDet]
        exact scBlock_valid_toeplitzHash (by omega) (by omega)
      · dsimp only [SCBlock.len, scDet]
        refine scBlock_valid_seq (scBlock_valid_seq (hvCp _ _ _ _ (by decide) (by decide) (by omega)) ?_) ?_
        · dsimp only [SCBlock.len, scDet]
          refine scBlock_valid_seq (hvCp _ _ _ _ (by decide) (by decide) (by omega)) ?_; dsimp only [SCBlock.len, scDet]
          refine scBlock_valid_seq (scBlock_valid_evalF M hM hr (by omega)) ?_
          refine scBlock_valid_ifEq (by omega) (hr0 _ (by decide)) (hr0 _ (by decide))
            (by dsimp only [SCBlock.len, scDet, scSkip]; omega) (hvInc _ _ _ (by decide) (by omega))
            (scBlock_valid_skip (by omega) (by dsimp only [SCBlock.len, scDet, scSkip]; omega))
        · dsimp only [SCBlock.len, scDet, scSkip]
          refine scBlock_valid_seq (hvC _ _ _ _ (by decide) (by omega)) ?_; dsimp only [SCBlock.len, scDet]
          refine scBlock_valid_seq (scBlock_valid_whileLt (by omega) (hr0 _ (by decide)) (hr0 _ (by decide))
            (by dsimp only [SCBlock.len]; omega) (hvY _ _ (by omega))) ?_
          dsimp only [SCBlock.len, scDet]; exact hvInc _ _ _ (by decide) (by omega)
  have hvW : ∀ o l, o + (scIsGoodWBody M).len < l → (scIsGoodWBody M).Valid r o l := fun o l ho => by
    rw [scIsGoodWBody_len] at ho; dsimp only [scIsGoodWBody]
    refine scBlock_valid_seq (scBlock_valid_seq (hvC _ _ _ _ (by decide) (by omega)) ?_) ?_
    · dsimp only [SCBlock.len, scDet]
      refine scBlock_valid_seq (hvC _ _ _ _ (by decide) (by omega)) ?_; dsimp only [SCBlock.len, scDet]
      exact hvC _ _ _ _ (by decide) (by omega)
    · dsimp only [SCBlock.len, scDet]
      refine scBlock_valid_seq (scBlock_valid_whileLt (by omega) (hr0 _ (by decide)) (hr0 _ (by decide))
        (by dsimp only [SCBlock.len]; omega) (hvX _ _ (by omega))) ?_; dsimp only [SCBlock.len, scDet]
      refine scBlock_valid_seq (hvMul _ _ _ _ _ (by decide) (by decide) (by decide) (by omega)) ?_
      dsimp only [SCBlock.len, scDet]
      refine scBlock_valid_seq (scBlock_valid_ifLt (by omega) (hr0 _ (by decide)) (hr0 _ (by decide))
        (by dsimp only [SCBlock.len, scSub]; omega)
        (scBlock_valid_atom' (by
          simp [SCInstr.valid, hr0 rGTmp2 (by decide), hr0 rSqCnt (by decide), hr0 rGTmp1 (by decide)]; omega))
        (scBlock_valid_atom' (by
          dsimp only [SCBlock.len, scSub]
          simp [SCInstr.valid, hr0 rGTmp2 (by decide), hr0 rSqCnt (by decide), hr0 rGTmp1 (by decide)]; omega))) ?_
      dsimp only [SCBlock.len, scSub]
      refine scBlock_valid_seq (scV_add (hr0 _ (by decide)) (hr0 _ (by decide)) (hr0 _ (by decide)) (by omega)) ?_
      dsimp only [SCBlock.len, scDet]; exact hvInc _ _ _ (by decide) (by omega)
  have hvU : ∀ o l, o + (scIsGoodUBody M).len < l → (scIsGoodUBody M).Valid r o l := fun o l ho => by
    rw [scIsGoodUBody_len] at ho; dsimp only [scIsGoodUBody]
    refine scBlock_valid_seq (scBlock_valid_seq (hvC _ _ _ _ (by decide) (by omega)) ?_) ?_
    · dsimp only [SCBlock.len, scDet]; exact hvC _ _ _ _ (by decide) (by omega)
    · dsimp only [SCBlock.len, scDet]
      refine scBlock_valid_seq (scBlock_valid_whileLt (by omega) (hr0 _ (by decide)) (hr0 _ (by decide))
        (by dsimp only [SCBlock.len]; omega) (hvW _ _ (by omega))) ?_; dsimp only [SCBlock.len, scDet]
      refine scBlock_valid_seq (hvMul _ _ _ _ _ (by decide) (by decide) (by decide) (by omega)) ?_
      dsimp only [SCBlock.len, scDet]
      refine scBlock_valid_seq (scBlock_valid_ifLt (by omega) (hr0 _ (by decide)) (hr0 _ (by decide))
        (by dsimp only [SCBlock.len, scDet, scSkip]; omega) (hvC _ _ _ _ (by decide) (by omega))
        (scBlock_valid_skip (by omega) (by dsimp only [SCBlock.len, scDet, scSkip]; omega))) ?_
      dsimp only [SCBlock.len, scDet, scSkip]; exact hvInc _ _ _ (by decide) (by omega)
  rw [scIsGoodKey_len] at hExit; dsimp only [scIsGoodKey]
  refine scBlock_valid_seq (hvC _ _ _ _ (by decide) (by omega)) ?_; dsimp only [SCBlock.len, scDet]
  refine scBlock_valid_seq (hvC _ _ _ _ (by decide) (by omega)) ?_; dsimp only [SCBlock.len, scDet]
  exact scBlock_valid_whileLt (by omega) (hr0 _ (by decide)) (hr0 _ (by decide))
    (by dsimp only [SCBlock.len]; omega) (hvU _ _ (by omega))
private theorem finRange_take_succ (n i : Nat) (hi : i < n) : (List.finRange n).take (i + 1) = (List.finRange n).take
    i ++ [⟨i, hi⟩] := by rw [List.take_add_one]; simp [hi]
private theorem foldl_cond_inc_shift {α : Type} (l : List α) (p : α → Bool) (init : Nat) : l.foldl (fun acc a => if p
    a then acc + 1 else acc) init = init + l.foldl (fun acc a => if p a then acc + 1 else acc) 0 := by
  induction l generalizing init with
  | nil => simp
  | cons a tl ih => simp only [List.foldl_cons]; rw [ih, ih (if p a then 1 else 0)]; split_ifs <;> omega
private theorem foldl_cond_inc_le_length {α : Type} (l : List α) (p : α → Bool) (init : Nat) : l.foldl (fun acc a =>
    if p a then acc + 1 else acc) init ≤ init + l.length := by
  induction l generalizing init with
  | nil => simp
  | cons a tl ih =>
      simp only [List.foldl_cons, List.length_cons]; have h := ih (if p a then init + 1 else init)
      by_cases hp : p a = true <;> simp only [hp, ↓reduceIte, Bool.false_eq_true] at h ⊢ <;> omega
private theorem nisanInitOut_of_eq (M : RLMachine) (S : SCMachine) {n k rBits : Nat} {r1 r2 : Nat → Nat}
    (hInit : NisanInitOut M S n k rBits r1) (h : ∀ j ≤ rBoldPow, r2 j = r1 j) : NisanInitOut M S n k rBits r2 :=
  { zero_eq := (h _ (by decide)).trans hInit.zero_eq, one_eq := (h _ (by decide)).trans hInit.one_eq,
    two_eq := (h _ (by decide)).trans hInit.two_eq, n2_eq := (h _ (by decide)).trans hInit.n2_eq,
    bold_eq := (h _ (by decide)).trans hInit.bold_eq, boldPow_eq := (h _ (by decide)).trans hInit.boldPow_eq,
    n_eq := (h _ (by decide)).trans hInit.n_eq, t_eq := (h _ (by decide)).trans hInit.t_eq,
    k_eq := (h _ (by decide)).trans hInit.k_eq, twoK_eq := (h _ (by decide)).trans hInit.twoK_eq,
    rb_eq := (h _ (by decide)).trans hInit.rb_eq, rb_pos := hInit.rb_pos,
    d_eq := (h _ (by decide)).trans hInit.d_eq, deltaDen_eq := (h _ (by decide)).trans hInit.deltaDen_eq,
    d2_eq := (h _ (by decide)).trans hInit.d2_eq, candLim_eq := (h _ (by decide)).trans hInit.candLim_eq,
    lvl_eq := (h _ (by decide)).trans hInit.lvl_eq, t_le_twoK := hInit.t_le_twoK,
    twoK_lt_2T := hInit.twoK_lt_2T, d_ge := hInit.d_ge, d_lt_e0 := hInit.d_lt_e0,
    k_lt_memCap := hInit.k_lt_memCap, k_add2_le_stkCap := hInit.k_add2_le_stkCap }
private theorem nisan_N_lt_B (M : RLMachine) (hM : M.WellFormed) (S : SCMachine) (hExp : S.spaceExp = nisanSpaceExp M)
    (n : Nat) : M.configCount n < lsRegBound S.spaceExp n := by
  have hm := nisan_word_bounds M hM n
  have hexp : M.prog.length + M.spaceExp * M.numRegs ≤ nisanE0 M := by have := hM.2.1; dsimp [nisanE0]; nlinarith
  exact lt_of_le_of_lt hm.2.2.1 (lt_of_le_of_lt (Nat.pow_le_pow_right (by omega) hexp)
    (by rw [hExp]; exact hm.2.2.2.2.2.1))
private abbrev scEvalFBound (M : RLMachine) (k rBits : Nat) : Nat :=
  (2 ^ (k + 1) - 1) * (5 * M.numRegs + 10 * M.prog.length + 15 * rBits ^ 2 + 28 * rBits + 30) + 2
private theorem scIsGoodYBody_spec (M : RLMachine) (hM : M.WellFormed) (S : SCMachine) (hRegs : S.numRegs = M.numRegs
    + 48) (hExp : S.spaceExp = nisanSpaceExp M) (x : Word) {off k rBits lvl y curSq : Nat} (hFits : SCFits S.prog off
    (scIsGoodYBody M)) (hExit : off + (scIsGoodYBody M).len < S.prog.length) (s : SCState) (hpc : s.pc = off) (hInit :
    NisanInitOut M S x.length k rBits s.regs) (hlvl : lvl ≤ k) (hy : y < 2 ^ rBits) (hEvalLvl : s.regs rEvalLvl = lvl)
    (hStk : s.stk = []) (keyFn : Nat → Nat) (hKeyB : ∀ j, keyFn j < (2 ^ rBits) ^ 3) (hKeys : ∀ j < lvl, s.keys.getD j
    0 = keyFn j) (midV w : Fin (M.configCount x.length)) (hMidV : s.regs rMidV = midV.val) (hW : s.regs rW = w.val)
    (hY : s.regs rY = y) (hSq : s.regs rSqCnt = curSq) (hSqB : curSq + 1 < lsRegBound S.spaceExp x.length) :
    SCReachesBounded S x s (fun s' => s'.pc = off + (scIsGoodYBody M).len ∧ s'.regs rY = y + 1 ∧ s'.regs rSqCnt = (if
    evalFLevel rBits (rlStep1 M hM x) keyFn lvl midV ⟨y, hy⟩ = w then curSq + 1 else curSq) ∧ (∀ j0 < 48, j0 ≤
    rBoldPow ∨ j0 = rEvalLvl ∨ (rCand ≤ j0 ∧ j0 ≠ rY ∧ j0 ≠ rSqCnt) → s'.regs j0 = s.regs j0) ∧ s'.keys = s.keys ∧
    s'.stk = []) (scEvalFBound M k rBits + 7) := by
  obtain ⟨hD_pos, _, _, _, hD3_ltB, _⟩ := nisan_init_bounds_B M hM S hExp hInit
  have hD_ltB : 2 ^ rBits < lsRegBound S.spaceExp x.length :=
    lt_of_le_of_lt (Nat.le_self_pow (by decide : 3 ≠ 0) (2 ^ rBits)) hD3_ltB
  have hN_B : M.configCount x.length < lsRegBound S.spaceExp x.length := nisan_N_lt_B M hM S hExp x.length
  have hk_lt : ∀ r0, r0 < 48 → r0 < S.numRegs := fun _ h => Nat.lt_of_lt_of_le h (by omega)
  rw [scIsGoodYBody_len] at hExit ⊢; dsimp only [scIsGoodYBody] at hFits; obtain ⟨hf1, hf2345⟩ := scFits_seq hFits
  rw [scDet_len] at hf2345; obtain ⟨hf2, hf345⟩ := scFits_seq hf2345
  rw [scDet_len] at hf345; obtain ⟨hf3, hf45⟩ := scFits_seq hf345; obtain ⟨hf4, hf5⟩ := scFits_seq hf45
  have h4len : (SCBlock.ifEq rEvalU rW (scDet (.inc rSqCnt)) scSkip).len = 4 := rfl
  have h1 := scReaches_detCopy hf1 (by omega) s hpc (hk_lt _ (by decide)) (by rw [hMidV]; exact lt_trans midV.isLt hN_B)
  let P2 : SCState → Prop := fun s2 =>
    s2.pc = off + 1 + 1 ∧ s2.regs rEvalU = midV.val ∧ s2.regs rEvalSeed = y ∧
    s2.regs rY = y ∧ s2.regs rSqCnt = curSq ∧
    (∀ j0 < 48, j0 ≤ rBoldPow ∨ j0 = rEvalLvl ∨ (rCand ≤ j0 ∧ j0 ≠ rY ∧ j0 ≠ rSqCnt) →
      s2.regs j0 = s.regs j0) ∧ s2.keys = s.keys ∧ s2.stk = []
  have h2 := scReaches_seq (R := P2) h1 fun s1 ⟨hp1, hU1, hne1, hk1, hs1⟩ => by
    have hY1 : s1.regs rY = y := by rw [hne1 _ (by decide), hY]
    exact scReaches_mono (scReaches_detCopy hf2 (by omega) s1 hp1 (hk_lt _ (by decide))
      (by rw [hY1]; exact lt_trans hy hD_ltB)) le_rfl fun s2 ⟨hp2, hSd2, hne2, hk2, hs2⟩ =>
      (⟨hp2, by rw [hne2 _ (by decide), hU1, hMidV], by rw [hSd2, hY1],
        by rw [hne2 _ (by decide), hY1], by rw [hne2 _ (by decide), hne1 _ (by decide), hSq], fun j0 hj0 hc => by
          rw [hne2 _ (by dsimp [rEvalSeed, rBoldPow, rEvalLvl, rCand] at hc ⊢; omega),
            hne1 _ (by dsimp [rEvalU, rBoldPow, rEvalLvl, rCand] at hc ⊢; omega)],
        hk2.trans hk1, hs2.trans (hs1.trans hStk)⟩ : P2 s2)
  let P3 : SCState → Prop := fun s3 =>
    s3.pc = off + 1 + 1 + (scEvalF M).len ∧
    s3.regs rEvalU = (evalFLevel rBits (rlStep1 M hM x) keyFn lvl midV ⟨y, hy⟩).val ∧
    s3.regs rY = y ∧ s3.regs rSqCnt = curSq ∧
    (∀ j0 < 48, j0 ≤ rBoldPow ∨ j0 = rEvalLvl ∨ (rCand ≤ j0 ∧ j0 ≠ rY ∧ j0 ≠ rSqCnt) →
      s3.regs j0 = s.regs j0) ∧ s3.keys = s.keys ∧ s3.stk = []
  have h3 := scReaches_seq (R := P3) h2 fun s2 ⟨hp2, hU2, hSd2, hY2, hSq2, hoth2, hk2, hs2⟩ => by
    have hInit2 := nisanInitOut_of_eq M S hInit (fun j hj => hoth2 j (by dsimp [rBoldPow] at hj; omega) (Or.inl hj))
    have he := scEvalF_spec M hM S hRegs hExp x hf3 (by omega) s2 hp2 hInit2 hlvl hy
      midV hU2 (by rw [hoth2 _ (by decide) (Or.inr (Or.inl rfl)), hEvalLvl]) hSd2 hs2 keyFn hKeyB
      (fun j hj => by rw [hk2]; exact hKeys j hj)
    exact scReaches_mono he le_rfl fun s3 ⟨hp3, hU3, hoth3, hk3, hs3⟩ =>
      (⟨hp3, hU3, by rw [hoth3 _ (by decide) (Or.inr (Or.inr (Or.inr (by decide)))), hY2],
        by rw [hoth3 _ (by decide) (Or.inr (Or.inr (Or.inr (by decide)))), hSq2],
        fun j0 hj0 hc => by rw [hoth3 j0 hj0 (by dsimp [rBoldPow, rEvalLvl, rCand] at hc ⊢; omega), hoth2 j0 hj0 hc],
        hk3.trans hk2, hs3⟩ : P3 s3)
  let Q4 : SCState → Prop := fun s4 => s4.regs rY = y ∧
    s4.regs rSqCnt = (if evalFLevel rBits (rlStep1 M hM x) keyFn lvl midV ⟨y, hy⟩ = w then curSq + 1 else curSq) ∧
    (∀ j0 < 48, j0 ≤ rBoldPow ∨ j0 = rEvalLvl ∨ (rCand ≤ j0 ∧ j0 ≠ rY ∧ j0 ≠ rSqCnt) →
      s4.regs j0 = s.regs j0) ∧ s4.keys = s.keys ∧ s4.stk = []
  have h4 := scReaches_seq (R := fun s4 => s4.pc = off + 1 + 1 + (scEvalF M).len + 4 ∧ Q4 s4) h3
    fun s3 ⟨hp3, hU3, hY3, hSq3, hoth3, hk3, hs3⟩ => by
    have hfP := scFits_if_parts (.ifEq rEvalU rW) (fun nT nE => .det (.branchEq rEvalU rW nT nE))
      (scDet (.inc rSqCnt)) scSkip rfl rfl hf4
    have hWs3 : s3.regs rW = w.val := by
      rw [hoth3 _ (by decide) (Or.inr (Or.inr ⟨by decide, by decide, by decide⟩)), hW]
    have hc : (scDet (.inc rSqCnt)).len = 1 := rfl; have hsk : scSkip.len = 1 := rfl
    refine scReaches_mono (scReaches_ifEq hf4 (by rw [h4len]; omega) hp3 (Post := Q4) (budget := 1)
      (fun heq => by
        have hfw : evalFLevel rBits (rlStep1 M hM x) keyFn lvl midV ⟨y, hy⟩ = w := Fin.ext (by rw [← hU3, heq, hWs3])
        exact scReaches_mono (scReaches_detInc hfP.2.1 (by omega) { s3 with pc := off + 1 + 1 + (scEvalF M).len + 1 }
          rfl (hk_lt _ (by decide)) (by dsimp only; rw [hSq3]; exact hSqB)) le_rfl
          fun sf ⟨hpf, hof, hnef, hkf, hsf⟩ => ⟨hpf, by rw [hnef _ (by decide), hY3], by rw [hof, hSq3]; simp only [hfw,
            ↓reduceIte], fun j0 hj0 hc => by rw [hnef _ (by
              rcases hc with h | h | ⟨_, _, h⟩ <;> [exact lt_ne h (by
              decide); (rw [h]; decide); exact h]), hoth3 j0 hj0 hc], hkf.trans hk3, hsf.trans hs3⟩)
      (fun hne => by
        have hfw : evalFLevel rBits (rlStep1 M hM x) keyFn lvl midV ⟨y, hy⟩ ≠ w :=
          fun h => hne (by rw [hU3, hWs3, congrArg Fin.val h])
        exact scReaches_mono (scReaches_skip hfP.2.2.2 (by omega)
          { s3 with pc := off + 1 + 1 + (scEvalF M).len + 1 + (scDet (.inc rSqCnt)).len + 1 } rfl) le_rfl
          fun sf hsf => by rw [hsf]; exact ⟨by dsimp only; omega, hY3, by rw [hSq3]; simp only [hfw, ↓reduceIte],
            hoth3, hk3, hs3⟩)) le_rfl fun sf ⟨hpf, hex⟩ => ⟨by omega, hex⟩
  exact scReaches_mono (scReaches_seq h4 fun s4 ⟨hp4, hY4, hSq4, hoth4, hk4, hs4⟩ =>
    scReaches_mono (scReaches_detInc hf5 (by omega) s4 hp4 (hk_lt _ (by decide))
      (by rw [hY4]; exact lt_of_le_of_lt (by omega) hD_ltB)) le_rfl fun sf ⟨hpf, hYf, hnef, hkf, hsf⟩ =>
      ⟨by dsimp [scDet] at hpf; omega, by rw [hYf, hY4], by rw [hnef _ (by decide), hSq4],
        fun j0 hj0 hc => by rw [hnef _ (by
          rcases hc with h | h | ⟨_, h, _⟩ <;> [exact lt_ne h (by decide); (rw [h]; decide); exact h]),
          hoth4 j0 hj0 hc], hkf.trans hk4, hsf.trans hs4⟩) (by dsimp only [scEvalFBound]; omega)
    fun _ h => h
private theorem scIsGoodKey_yLoop_spec (M : RLMachine) (hM : M.WellFormed) (S : SCMachine) (hRegs : S.numRegs =
    M.numRegs + 48) (hExp : S.spaceExp = nisanSpaceExp M) (x : Word) {off k rBits lvl sq0 : Nat} (hFits : SCFits
    S.prog off (.whileLt rY rD (scIsGoodYBody M))) (hExit : off + (SCBlock.whileLt rY rD (scIsGoodYBody M)).len <
    S.prog.length) (s : SCState) (hpc : s.pc = off) (hInit : NisanInitOut M S x.length k rBits s.regs) (hlvl : lvl ≤
    k) (hEvalLvl : s.regs rEvalLvl = lvl) (hStk : s.stk = []) (keyFn : Nat → Nat) (hKeyB : ∀ j, keyFn j < (2 ^ rBits)
    ^ 3) (hKeys : ∀ j < lvl, s.keys.getD j 0 = keyFn j) (midV w : Fin (M.configCount x.length)) (hMidV : s.regs rMidV
    = midV.val) (hW : s.regs rW = w.val) (hY : s.regs rY = 0) (hSq : s.regs rSqCnt = sq0) (hSqB : sq0 + 2 ^ rBits ≤ (2
    ^ rBits) ^ 2) : SCReachesBounded S x s (fun s' => s'.pc = off + (SCBlock.whileLt rY rD (scIsGoodYBody M)).len ∧
    s'.regs rSqCnt = sq0 + (List.finRange (2 ^ rBits)).foldl (fun acc (y : Fin (2 ^ rBits)) => if evalFLevel rBits
    (rlStep1 M hM x) keyFn lvl midV y = w then acc + 1 else acc) 0 ∧ (∀ j0 < 48, j0 ≤ rBoldPow ∨ j0 = rEvalLvl ∨
    (rCand ≤ j0 ∧ j0 ≠ rY ∧ j0 ≠ rSqCnt) → s'.regs j0 = s.regs j0) ∧ s'.keys = s.keys ∧ s'.stk = []) (2 ^ rBits *
    (scEvalFBound M k rBits + 9) + 1) := by
  let f := evalFLevel rBits (rlStep1 M hM x) keyFn lvl
  obtain ⟨hD_pos, _, _, _, hD3_ltB, _⟩ := nisan_init_bounds_B M hM S hExp hInit
  have hD2_ltB : (2 ^ rBits) ^ 2 < lsRegBound S.spaceExp x.length :=
    lt_of_le_of_lt (Nat.pow_le_pow_right hD_pos (by decide)) hD3_ltB
  let Inv : (Nat → Nat) → List Nat → List (Nat × Nat) → Prop := fun regs keys stk =>
    ∃ y ≤ 2 ^ rBits, regs rY = y ∧ regs rSqCnt = ((List.finRange (2 ^ rBits)).take y).foldl
        (fun acc z => if f midV z = w then acc + 1 else acc) sq0 ∧
      (∀ j0 < 48, j0 ≤ rBoldPow ∨ j0 = rEvalLvl ∨ (rCand ≤ j0 ∧ j0 ≠ rY ∧ j0 ≠ rSqCnt) →
        regs j0 = s.regs j0) ∧ keys = s.keys ∧ stk = []
  have hw := scReaches_whileLt (M := S) (x := x) (off := off) (iReg := rY) (bndReg := rD)
    (body := scIsGoodYBody M) hFits hExit Inv
    (fun sf => sf.regs rSqCnt = sq0 + (List.finRange (2 ^ rBits)).foldl (fun acc z => if f midV z = w then acc + 1
      else acc) 0 ∧ (∀ j0 < 48, j0 ≤ rBoldPow ∨ j0 = rEvalLvl ∨ (rCand ≤ j0 ∧ j0 ≠ rY ∧ j0 ≠ rSqCnt) → sf.regs j0 =
      s.regs j0) ∧ sf.keys = s.keys ∧ sf.stk = [])
    (scEvalFBound M k rBits + 7)
    (fun s0 hp0 ⟨y, hyle, hY0, hSq0, hoth0, hk0, hst0⟩ hlt => by
      have hD0 : s0.regs rD = 2 ^ rBits := by rw [hoth0 _ (by decide) (Or.inl (by decide)), hInit.d_eq]
      have hy : y < 2 ^ rBits := by rw [hY0, hD0] at hlt; exact hlt
      have hInit0 := nisanInitOut_of_eq M S hInit (fun j hj => hoth0 j (by dsimp [rBoldPow] at hj; omega) (Or.inl hj))
      have hcurSq_le : s0.regs rSqCnt ≤ sq0 + y := by
        rw [hSq0]; have h := foldl_cond_inc_le_length ((List.finRange (2 ^ rBits)).take y)
          (fun z => decide (f midV z = w)) sq0
        have hlen : ((List.finRange (2 ^ rBits)).take y).length ≤ y := by simp
        simpa [decide_eq_true_eq] using le_trans h (Nat.add_le_add_left hlen sq0)
      have hfBody := (scFits_while_parts (.whileLt rY rD) (fun nB nE => .det (.branchLt rY rD nB nE))
        (scIsGoodYBody M) rfl rfl hFits).2.1
      have hExBody : off + 1 + (scIsGoodYBody M).len < S.prog.length := (by
        change off + (1 + (scIsGoodYBody M).len + 1) < S.prog.length at hExit; omega)
      have hb := scIsGoodYBody_spec M hM S hRegs hExp x hfBody hExBody s0 hp0 hInit0 hlvl hy
        (by rw [hoth0 _ (by decide) (Or.inr (Or.inl rfl)), hEvalLvl]) hst0 keyFn hKeyB
        (fun j hj => by rw [hk0]; exact hKeys j hj) midV w
        (by rw [hoth0 _ (by decide) (Or.inr (Or.inr ⟨by decide, by decide, by decide⟩)), hMidV])
        (by rw [hoth0 _ (by decide) (Or.inr (Or.inr ⟨by decide, by decide, by decide⟩)), hW])
        hY0 rfl (lt_of_le_of_lt (by omega : s0.regs rSqCnt + 1 ≤ (2 ^ rBits) ^ 2) hD2_ltB)
      refine scReaches_mono hb le_rfl fun sf ⟨hpf, hYf, hSqf, hothf, hkf, hsf⟩ => ?_
      have hnext : sf.regs rSqCnt = ((List.finRange (2 ^ rBits)).take (y + 1)).foldl
          (fun acc z => if f midV z = w then acc + 1 else acc) sq0 := by
        rw [hSqf, finRange_take_succ _ y hy, List.foldl_append, List.foldl_cons, List.foldl_nil, hSq0]
      exact ⟨hpf, ⟨y + 1, by omega, hYf, hnext, fun j0 hj0 hc => by rw [hothf j0 hj0 hc, hoth0 j0 hj0 hc],
        hkf.trans hk0, hsf⟩, by rw [hothf _ (by decide) (Or.inl (by decide)), hD0, hYf, hY0]; omega⟩)
    (fun sf _ ⟨y, hyle, hYf, hSqf, hothf, hkf, hsf⟩ hn => by
      have hDf : sf.regs rD = 2 ^ rBits := by rw [hothf _ (by decide) (Or.inl (by decide)), hInit.d_eq]
      have hy_eq : y = 2 ^ rBits := (by rw [hYf, hDf] at hn; omega); subst hy_eq
      rw [List.take_of_length_le (by simp)] at hSqf
      have hsh := foldl_cond_inc_shift (List.finRange (2 ^ rBits)) (fun z => decide (f midV z = w)) sq0
      simp only [decide_eq_true_eq] at hsh
      exact ⟨by rw [hSqf, hsh], hothf, hkf, hsf⟩)
    (2 ^ rBits) s hpc ⟨0, Nat.zero_le _, hY, by simp [hSq], fun _ _ _ => rfl, rfl, hStk⟩
    (by rw [hInit.d_eq, hY]; omega)
  exact scReaches_mono hw (le_of_eq (by ring)) fun _ h => h
private theorem foldl_nat_add_shift {α : Type} (l : List α) (g : α → Nat) (init : Nat) : l.foldl (fun acc a => acc + g
    a) init = init + l.foldl (fun acc a => acc + g a) 0 := by
  induction l generalizing init with
  | nil => simp
  | cons a tl ih => simp only [List.foldl_cons]; rw [ih, ih (0 + g a)]; omega
private theorem nisan_N_mul_delta_le_D (M : RLMachine) (hM : M.WellFormed) (S : SCMachine) {n k rBits : Nat} {regs :
    Nat → Nat} (hInit : NisanInitOut M S n k rBits regs) : M.configCount n * (6 * 2 ^ k) ≤ 2 ^ rBits := by
  have hN : 1 ≤ M.configCount n := M.configCount_pos hM n
  have hk : 1 ≤ 6 * 2 ^ k := by have := Nat.pow_pos (a := 2) (n := k) (by decide); omega
  have h1 : M.configCount n ≤ (M.configCount n) ^ 4 := Nat.le_self_pow (by decide : 4 ≠ 0) _
  have h2 : 6 * 2 ^ k ≤ (6 * 2 ^ k) ^ 2 := Nat.le_self_pow (by decide : 2 ≠ 0) _
  have hmul : M.configCount n * (6 * 2 ^ k) ≤ (M.configCount n) ^ 4 * (6 * 2 ^ k) ^ 2 := Nat.mul_le_mul h1 h2
  nlinarith [hInit.d_ge]
private theorem scReaches_detSub {M : SCMachine} {x : Word} {off d a b : Nat} (hFits : SCFits M.prog off (scSub d a
    b)) (hExit : off + 1 < M.prog.length) (st : SCState) (hpc : st.pc = off) (hd : d < M.numRegs) (hB : st.regs a -
    st.regs b < lsRegBound M.spaceExp x.length) : SCReachesBounded M x st (fun s => s.pc = off + 1 ∧ s.regs d =
    st.regs a - st.regs b ∧ (∀ j0, j0 ≠ d → s.regs j0 = st.regs j0) ∧ s.keys = st.keys ∧ s.stk = st.stk) 1 :=
  scReaches_mono (scReaches_subAtom hFits hExit st hpc) le_rfl fun sf hsf => by
    rw [hsf]; dsimp only
    exact ⟨rfl, by rw [updateReg_same hd]; exact Nat.mod_eq_of_lt hB, fun _ hj => updateReg_ne hj _, rfl, rfl⟩
private theorem scEvalF_pair_spec (M : RLMachine) (hM : M.WellFormed) (S : SCMachine) (hRegs : S.numRegs = M.numRegs +
    48) (hExp : S.spaceExp = nisanSpaceExp M) (x : Word) {off srcU srcS k rBits lvl xSeed : Nat} (hsrcS : 25 < srcS)
    (hf1 : SCFits S.prog off (scDet (.copy rEvalU srcU))) (hf2 : SCFits S.prog (off + 1) (scDet (.copy rEvalSeed
    srcS))) (hf3 : SCFits S.prog (off + 1 + 1) (scEvalF M)) (hExit : off + (1 + (1 + (scEvalF M).len)) <
    S.prog.length) (s : SCState) (hpc : s.pc = off) (hInit : NisanInitOut M S x.length k rBits s.regs) (hlvl : lvl ≤
    k) (hx : xSeed < 2 ^ rBits) (hEvalLvl : s.regs rEvalLvl = lvl) (hStk : s.stk = []) (keyFn : Nat → Nat) (hKeyB : ∀
    j, keyFn j < (2 ^ rBits) ^ 3) (hKeys : ∀ j < lvl, s.keys.getD j 0 = keyFn j) (u : Fin (M.configCount x.length))
    (hU : s.regs srcU = u.val) (hS : s.regs srcS = xSeed) : SCReachesBounded S x s (fun s' => s'.pc = off + 1 + 1 +
    (scEvalF M).len ∧ s'.regs rEvalU = (evalFLevel rBits (rlStep1 M hM x) keyFn lvl u ⟨xSeed, hx⟩).val ∧ (∀ j0 < 48,
    j0 ≤ rBoldPow ∨ j0 = rEvalLvl ∨ rCand ≤ j0 → s'.regs j0 = s.regs j0) ∧ s'.keys = s.keys ∧ s'.stk = [])
    (scEvalFBound M k rBits + 2) := by
  obtain ⟨_, _, _, _, hD3_ltB, _⟩ := nisan_init_bounds_B M hM S hExp hInit
  have hD_ltB : 2 ^ rBits < lsRegBound S.spaceExp x.length :=
    lt_of_le_of_lt (Nat.le_self_pow (by decide : 3 ≠ 0) (2 ^ rBits)) hD3_ltB
  have hN_B : M.configCount x.length < lsRegBound S.spaceExp x.length := nisan_N_lt_B M hM S hExp x.length
  have hk_lt : ∀ r0, r0 < 48 → r0 < S.numRegs := fun _ h => Nat.lt_of_lt_of_le h (by omega)
  have h1 := scReaches_detCopy hf1 (by omega) s hpc (hk_lt _ (by decide)) (by rw [hU]; exact lt_trans u.isLt hN_B)
  have h2 : SCReachesBounded S x s (fun s2 => s2.pc = off + 1 + 1 ∧ s2.regs rEvalU = u.val ∧ s2.regs rEvalSeed = xSeed
    ∧ (∀ j0 < 48, j0 ≤ rBoldPow ∨ j0 = rEvalLvl ∨ rCand ≤ j0 → s2.regs j0 = s.regs j0) ∧ s2.keys = s.keys ∧ s2.stk =
    []) 2 := scReaches_seq h1 fun s1 ⟨hp1, hU1, hne1, hk1, hs1⟩ =>
      scReaches_mono (scReaches_detCopy hf2 (by omega) s1 hp1 (hk_lt _ (by decide))
        (by rw [hne1 _ (by dsimp [rEvalU]; omega), hS]; exact lt_trans hx hD_ltB)) le_rfl
        fun s2 ⟨hp2, hSd2, hne2, hk2, hs2⟩ =>
        ⟨hp2, by rw [hne2 _ (by decide), hU1, hU], by rw [hSd2, hne1 _ (by dsimp [rEvalU]; omega), hS],
          fun j0 _ hc => by
            rw [hne2 _ (by dsimp [rEvalSeed, rBoldPow, rEvalLvl, rCand] at hc ⊢; omega),
              hne1 _ (by dsimp [rEvalU, rBoldPow, rEvalLvl, rCand] at hc ⊢; omega)],
          hk2.trans hk1, hs2.trans (hs1.trans hStk)⟩
  exact scReaches_mono (scReaches_seq h2 fun s2 ⟨hp2, hU2, hSd2, hoth2, hk2, hs2⟩ => by
    have he := scEvalF_spec M hM S hRegs hExp x hf3 (by omega) s2 hp2
      (nisanInitOut_of_eq M S hInit (fun j hj => hoth2 j (by dsimp [rBoldPow] at hj; omega) (Or.inl hj)))
      hlvl hx u hU2 (by rw [hoth2 _ (by decide) (Or.inr (Or.inl rfl)), hEvalLvl]) hSd2 hs2 keyFn hKeyB
      (fun j hj => by rw [hk2]; exact hKeys j hj)
    exact scReaches_mono he le_rfl fun s3 ⟨hp3, hU3, hoth3, hk3, hs3⟩ =>
      ⟨hp3, hU3, fun j0 hj0 hc => by
        rw [hoth3 j0 hj0 (by
          rcases hc with h | h | h; exact Or.inl h; exact Or.inr (Or.inl h);
          exact Or.inr (Or.inr (Or.inr h))), hoth2 j0 hj0 hc],
        hk3.trans hk2, hs3⟩) (by dsimp only [scEvalFBound]; omega) fun _ h => h
private theorem scIsGoodX_p1_spec (M : RLMachine) (hM : M.WellFormed) (S : SCMachine) (hRegs : S.numRegs = M.numRegs +
    48) (hExp : S.spaceExp = nisanSpaceExp M) (x : Word) {off k rBits lvl xIdx : Nat} (hFits : SCFits S.prog off (.seq
    (scDet (.copy rEvalU rU)) (.seq (scDet (.copy rEvalSeed rX)) (.seq (scEvalF M) (scDet (.copy rMidV rEvalU))))))
    (hExit : off + ((scEvalF M).len + 3) < S.prog.length) (s : SCState) (hpc : s.pc = off) (hInit : NisanInitOut M S
    x.length k rBits s.regs) (hlvl : lvl ≤ k) (hx : xIdx < 2 ^ rBits) (hEvalLvl : s.regs rEvalLvl = lvl) (hStk : s.stk
    = []) (keyFn : Nat → Nat) (hKeyB : ∀ j, keyFn j < (2 ^ rBits) ^ 3) (hKeys : ∀ j < lvl, s.keys.getD j 0 = keyFn j)
    (u : Fin (M.configCount x.length)) (hU : s.regs rU = u.val) (hX : s.regs rX = xIdx) : SCReachesBounded S x s (fun
    s' => s'.pc = off + ((scEvalF M).len + 3) ∧ s'.regs rMidV = (evalFLevel rBits (rlStep1 M hM x) keyFn lvl u ⟨xIdx,
    hx⟩).val ∧ (∀ j0 < 48, j0 ≤ rBoldPow ∨ j0 = rEvalLvl ∨ (rCand ≤ j0 ∧ j0 ≠ rMidV) → s'.regs j0 = s.regs j0) ∧
    s'.keys = s.keys ∧ s'.stk = []) (scEvalFBound M k rBits + 3) := by
  have hN_B : M.configCount x.length < lsRegBound S.spaceExp x.length := nisan_N_lt_B M hM S hExp x.length
  have hk_lt : ∀ r0, r0 < 48 → r0 < S.numRegs := fun _ h => Nat.lt_of_lt_of_le h (by omega)
  obtain ⟨hf1, hf234⟩ := scFits_seq hFits; rw [scDet_len] at hf234; obtain ⟨hf2, hf34⟩ := scFits_seq hf234
  rw [scDet_len] at hf34; obtain ⟨hf3, hf4⟩ := scFits_seq hf34
  have hp := scEvalF_pair_spec M hM S hRegs hExp x (by decide) hf1 hf2 hf3
    (by omega) s hpc hInit hlvl hx hEvalLvl hStk keyFn hKeyB hKeys u hU hX
  exact scReaches_mono (scReaches_seq hp fun s1 ⟨hp1, hU1, hoth1, hk1, hs1⟩ =>
    scReaches_mono (scReaches_detCopy hf4 (by omega) s1 (by omega) (hk_lt _ (by decide))
      (by rw [hU1]; exact lt_trans (Fin.isLt _) hN_B)) le_rfl fun sf ⟨hpf, hMf, hnef, hkf, hsf⟩ =>
      ⟨by omega, by rw [hMf, hU1], fun j0 hj0 hc => by
          have hne : j0 ≠ rMidV := (by
            rcases hc with h | h | ⟨_, h⟩ <;> [exact lt_ne h (by decide); (rw [h]; decide); exact h])
          rw [hnef _ hne, hoth1 j0 hj0 (by
            rcases hc with h | h | ⟨h, _⟩; exact Or.inl h; exact Or.inr (Or.inl h);
            exact Or.inr (Or.inr h))],
        hkf.trans hk1, hsf.trans hs1⟩) (by dsimp only [scEvalFBound]; omega) fun _ h => h
private theorem scIsGoodX_p2_spec (M : RLMachine) (hM : M.WellFormed) (S : SCMachine) (hRegs : S.numRegs = M.numRegs +
    48) (hExp : S.spaceExp = nisanSpaceExp M) (x : Word) {off k rBits cand xIdx : Nat} (hFits : SCFits S.prog off
    (.seq (scDet (.copy rEvalKey rCand)) (.seq (scDet (.copy rVecB rX)) scToeplitzHash))) (hExit : off +
    (scToeplitzHash.len + 2) < S.prog.length) (s : SCState) (hpc : s.pc = off) (hInit : NisanInitOut M S x.length k
    rBits s.regs) (hx : xIdx < 2 ^ rBits) (hCand : s.regs rCand = cand) (hCandB : cand < (2 ^ rBits) ^ 3) (hX : s.regs
    rX = xIdx) : SCReachesBounded S x s (fun s' => s'.pc = off + (scToeplitzHash.len + 2) ∧ s'.regs rHashOut =
    toeplitzHashNat rBits cand xIdx ∧ (∀ j0 < 48, j0 ≤ rBoldPow ∨ j0 = rEvalLvl ∨ rCand ≤ j0 → s'.regs j0 = s.regs j0)
    ∧ s'.keys = s.keys ∧ s'.stk = s.stk) (15 * rBits ^ 2 + 28 * rBits + 16) := by
  obtain ⟨_, _, _, h2rB, hD3_ltB, _⟩ := nisan_init_bounds_B M hM S hExp hInit
  have hD_ltB : 2 ^ rBits < lsRegBound S.spaceExp x.length :=
    lt_of_le_of_lt (Nat.le_self_pow (by decide : 3 ≠ 0) (2 ^ rBits)) hD3_ltB
  have hk_lt : ∀ r0, r0 < 48 → r0 < S.numRegs := fun _ h => Nat.lt_of_lt_of_le h (by omega)
  obtain ⟨hf1, hf23⟩ := scFits_seq hFits; rw [scDet_len] at hf23; obtain ⟨hf2, hf3⟩ := scFits_seq hf23
  have h1 := scReaches_detCopy hf1 (by omega) s hpc (hk_lt _ (by decide)) (by rw [hCand]; exact lt_trans hCandB hD3_ltB)
  have h2 : SCReachesBounded S x s (fun s2 => s2.pc = off + 1 + 1 ∧ s2.regs rEvalKey = cand ∧ s2.regs rVecB = xIdx ∧
      (∀ j0 < 48, j0 ≤ rBoldPow ∨ j0 = rEvalLvl ∨ rCand ≤ j0 → s2.regs j0 = s.regs j0) ∧
      s2.keys = s.keys ∧ s2.stk = s.stk) 2 := scReaches_seq h1 fun s1 ⟨hp1, hK1, hne1, hk1, hs1⟩ =>
      scReaches_mono (scReaches_detCopy hf2 (by omega) s1 hp1 (hk_lt _ (by decide))
        (by rw [hne1 _ (by decide), hX]; exact lt_trans hx hD_ltB)) le_rfl
        fun s2 ⟨hp2, hV2, hne2, hk2, hs2⟩ =>
        ⟨hp2, by rw [hne2 _ (by decide), hK1, hCand], by rw [hV2, hne1 _ (by decide), hX], fun j0 _ hc => by
            rw [hne2 _ (by dsimp [rVecB, rBoldPow, rEvalLvl, rCand] at hc ⊢; omega),
              hne1 _ (by dsimp [rEvalKey, rBoldPow, rEvalLvl, rCand] at hc ⊢; omega)], hk2.trans hk1, hs2.trans hs1⟩
  exact scReaches_mono (scReaches_seq h2 fun s2 ⟨hp2, hK2, hV2, hoth2, hk2, hs2⟩ => by
    have hTwo2 : s2.regs rTwo = 2 := by rw [hoth2 _ (by decide) (Or.inl (by decide)), hInit.two_eq]
    have hRB2 : s2.regs rRB = rBits := by rw [hoth2 _ (by decide) (Or.inl (by decide)), hInit.rb_eq]
    have hD2 : s2.regs rD = 2 ^ rBits := by rw [hoth2 _ (by decide) (Or.inl (by decide)), hInit.d_eq]
    have hvb : (scDet (.copy rVecB rX)).len = 1 := rfl
    refine scReaches_mono (scToeplitzHash_spec S (by omega) x hf3 (by omega) s2 hp2
      hInit.rb_pos h2rB hCandB hx hD3_ltB hTwo2 hRB2 hD2 hK2 hV2) le_rfl fun sf ⟨hpf, hHO, hothf, hkf, hsf⟩ =>
      ⟨by omega, hHO, fun j0 hj0 hc => by
        have hr : j0 < rHashOut ∨ rHTmp3 < j0 := by
          rcases hc with h | h | h
          · exact Or.inl (by dsimp [rBoldPow, rHashOut] at h ⊢; omega)
          · exact Or.inl (by rw [h]; decide)
          · exact Or.inr (by dsimp [rCand, rHTmp3] at h ⊢; omega)
        rw [hothf j0 hj0 hr, hoth2 j0 hj0 hc], hkf.trans hk2, hsf.trans hs2⟩) (by omega) fun _ h => h
private theorem scIsGoodX_p3_spec (M : RLMachine) (hM : M.WellFormed) (S : SCMachine) (hRegs : S.numRegs = M.numRegs +
    48) (hExp : S.spaceExp = nisanSpaceExp M) (x : Word) {off k rBits lvl curHash : Nat} (hFits : SCFits S.prog off
    (.seq (scDet (.copy rEvalU rMidV)) (.seq (scDet (.copy rEvalSeed rHashOut)) (.seq (scEvalF M) (.ifEq rEvalU rW
    (scDet (.inc rHashCnt)) scSkip))))) (hExit : off + ((scEvalF M).len + 6) < S.prog.length) (s : SCState) (hpc :
    s.pc = off) (hInit : NisanInitOut M S x.length k rBits s.regs) (hlvl : lvl ≤ k) (hEvalLvl : s.regs rEvalLvl = lvl)
    (hStk : s.stk = []) (keyFn : Nat → Nat) (hKeyB : ∀ j, keyFn j < (2 ^ rBits) ^ 3) (hKeys : ∀ j < lvl, s.keys.getD j
    0 = keyFn j) (midV w : Fin (M.configCount x.length)) (hxT : Fin (2 ^ rBits)) (hMidV : s.regs rMidV = midV.val)
    (hHO : s.regs rHashOut = hxT.val) (hW : s.regs rW = w.val) (hHash : s.regs rHashCnt = curHash) (hHashB : curHash +
    1 < lsRegBound S.spaceExp x.length) : SCReachesBounded S x s (fun s' => s'.pc = off + ((scEvalF M).len + 6) ∧
    s'.regs rHashCnt = (if evalFLevel rBits (rlStep1 M hM x) keyFn lvl midV hxT = w then curHash + 1 else curHash) ∧
    (∀ j0 < 48, j0 ≤ rBoldPow ∨ j0 = rEvalLvl ∨ (rCand ≤ j0 ∧ j0 ≠ rHashCnt) → s'.regs j0 = s.regs j0) ∧ s'.keys =
    s.keys ∧ s'.stk = []) (scEvalFBound M k rBits + 5) := by
  have hk_lt : ∀ r0, r0 < 48 → r0 < S.numRegs := fun _ h => Nat.lt_of_lt_of_le h (by omega)
  obtain ⟨hf1, hf234⟩ := scFits_seq hFits; rw [scDet_len] at hf234; obtain ⟨hf2, hf34⟩ := scFits_seq hf234
  rw [scDet_len] at hf34; obtain ⟨hf3, hf4⟩ := scFits_seq hf34
  have hp := scEvalF_pair_spec M hM S hRegs hExp x (by decide) hf1 hf2 hf3
    (by omega) s hpc hInit hlvl hxT.isLt hEvalLvl hStk keyFn hKeyB hKeys midV hMidV hHO
  have h4len : (SCBlock.ifEq rEvalU rW (scDet (.inc rHashCnt)) scSkip).len = 4 := rfl
  let Q4 : SCState → Prop := fun sf =>
    sf.regs rHashCnt = (if evalFLevel rBits (rlStep1 M hM x) keyFn lvl midV hxT = w then curHash + 1 else curHash) ∧
    (∀ j0 < 48, j0 ≤ rBoldPow ∨ j0 = rEvalLvl ∨ (rCand ≤ j0 ∧ j0 ≠ rHashCnt) → sf.regs j0 = s.regs j0) ∧
    sf.keys = s.keys ∧ sf.stk = []
  refine scReaches_mono (scReaches_seq
    (R := fun sf => sf.pc = off + 1 + 1 + (scEvalF M).len + 4 ∧ Q4 sf) hp
    fun s3 ⟨hp3, hU3, hoth3, hk3, hs3⟩ => by
    have hfP := scFits_if_parts (.ifEq rEvalU rW) (fun nT nE => .det (.branchEq rEvalU rW nT nE))
      (scDet (.inc rHashCnt)) scSkip rfl rfl hf4
    have hW3 : s3.regs rW = w.val := by rw [hoth3 _ (by decide) (Or.inr (Or.inr (by decide))), hW]
    have hH3 : s3.regs rHashCnt = curHash := by rw [hoth3 _ (by decide) (Or.inr (Or.inr (by decide))), hHash]
    have hinc : (scDet (.inc rHashCnt)).len = 1 := rfl; have hskp : scSkip.len = 1 := rfl
    refine scReaches_mono (scReaches_ifEq hf4 (by rw [h4len]; omega) hp3 (Post := Q4) (budget := 1)
      (fun heq => by
        have hfw : evalFLevel rBits (rlStep1 M hM x) keyFn lvl midV hxT = w := Fin.ext (by rw [← hU3, heq, hW3])
        refine scReaches_mono (scReaches_detInc hfP.2.1 (by omega)
          { s3 with pc := off + 1 + 1 + (scEvalF M).len + 1 } rfl (hk_lt _ (by decide))
          (by dsimp only; rw [hH3]; exact hHashB)) le_rfl fun sf ⟨hpf, hHf, hnef, hkf, hsf⟩ =>
          ⟨hpf, by rw [hHf, hH3]; simp only [hfw, ↓reduceIte], fun j0 hj0 hc => by
              have hne : j0 ≠ rHashCnt := (by
                rcases hc with h | h | ⟨_, h⟩ <;> [exact lt_ne h (by decide); (rw [h]; decide); exact h])
              rw [hnef _ hne, hoth3 j0 hj0 (by
                rcases hc with h | h | ⟨h, _⟩; exact Or.inl h;
                exact Or.inr (Or.inl h); exact Or.inr (Or.inr h))], hkf.trans hk3, hsf.trans hs3⟩)
      (fun hne => by
        have hfw : evalFLevel rBits (rlStep1 M hM x) keyFn lvl midV hxT ≠ w :=
          fun h => hne (by rw [hU3, hW3, congrArg Fin.val h])
        refine scReaches_mono (scReaches_skip hfP.2.2.2 (by omega)
          { s3 with pc := off + 1 + 1 + (scEvalF M).len + 1 + (scDet (.inc rHashCnt)).len + 1 } rfl)
          le_rfl fun sf hsf => by
          rw [hsf]; exact ⟨by dsimp only; omega, by rw [hH3]; simp only [hfw, ↓reduceIte],
            fun j0 hj0 hc => hoth3 j0 hj0 (by
              rcases hc with h | h | ⟨h, _⟩; exact Or.inl h; exact Or.inr (Or.inl h);
              exact Or.inr (Or.inr h)), hk3, hs3⟩)) le_rfl fun sf ⟨hpf, hex⟩ => ⟨by omega, hex⟩)
    (by dsimp only [scEvalFBound]; omega) fun sf ⟨hpf, hex⟩ => ⟨by omega, hex⟩
private theorem scIsGoodX_p4_spec (M : RLMachine) (hM : M.WellFormed) (S : SCMachine) (hRegs : S.numRegs = M.numRegs +
    48) (hExp : S.spaceExp = nisanSpaceExp M) (x : Word) {off k rBits lvl xIdx curSq : Nat} (hFits : SCFits S.prog off
    (.seq (scDet (.setConst rY 0)) (.seq (.whileLt rY rD (scIsGoodYBody M)) (scDet (.inc rX))))) (hExit : off + (1 +
    ((SCBlock.whileLt rY rD (scIsGoodYBody M)).len + 1)) < S.prog.length) (s : SCState) (hpc : s.pc = off) (hInit :
    NisanInitOut M S x.length k rBits s.regs) (hlvl : lvl ≤ k) (hx : xIdx < 2 ^ rBits) (hEvalLvl : s.regs rEvalLvl =
    lvl) (hStk : s.stk = []) (keyFn : Nat → Nat) (hKeyB : ∀ j, keyFn j < (2 ^ rBits) ^ 3) (hKeys : ∀ j < lvl,
    s.keys.getD j 0 = keyFn j) (midV w : Fin (M.configCount x.length)) (hMidV : s.regs rMidV = midV.val) (hW : s.regs
    rW = w.val) (hX : s.regs rX = xIdx) (hSq : s.regs rSqCnt = curSq) (hSqB : curSq + 2 ^ rBits ≤ (2 ^ rBits) ^ 2) :
    SCReachesBounded S x s (fun s' => s'.pc = off + (1 + ((SCBlock.whileLt rY rD (scIsGoodYBody M)).len + 1)) ∧
    s'.regs rX = xIdx + 1 ∧ s'.regs rSqCnt = curSq + (List.finRange (2 ^ rBits)).foldl (fun acc (y : Fin (2 ^ rBits))
    => if evalFLevel rBits (rlStep1 M hM x) keyFn lvl midV y = w then acc + 1 else acc) 0 ∧ (∀ j0 < 48, j0 ≤ rBoldPow
    ∨ j0 = rEvalLvl ∨ (rCand ≤ j0 ∧ j0 ≠ rX ∧ j0 ≠ rY ∧ j0 ≠ rSqCnt) → s'.regs j0 = s.regs j0) ∧ s'.keys = s.keys ∧
    s'.stk = []) (2 ^ rBits * (scEvalFBound M k rBits + 9) + 3) := by
  obtain ⟨hD_pos, _, _, _, hD3_ltB, _⟩ := nisan_init_bounds_B M hM S hExp hInit
  have hD_ltB : 2 ^ rBits < lsRegBound S.spaceExp x.length :=
    lt_of_le_of_lt (Nat.le_self_pow (by decide : 3 ≠ 0) (2 ^ rBits)) hD3_ltB
  have hk_lt : ∀ r0, r0 < 48 → r0 < S.numRegs := fun _ h => Nat.lt_of_lt_of_le h (by omega)
  obtain ⟨hf1, hf23⟩ := scFits_seq hFits; rw [scDet_len] at hf23; obtain ⟨hf2, hf3⟩ := scFits_seq hf23
  have h1 := scReaches_detSetConst hf1 (by omega) s hpc (hk_lt _ (by decide)) (lt_trans hD_pos hD_ltB)
  let P2p4 : SCState → Prop := fun s2 => s2.pc = off + 1 + (SCBlock.whileLt rY rD (scIsGoodYBody M)).len ∧
    s2.regs rSqCnt = curSq + (List.finRange (2 ^ rBits)).foldl (fun acc (y : Fin (2 ^ rBits)) =>
      if evalFLevel rBits (rlStep1 M hM x) keyFn lvl midV y = w then acc + 1 else acc) 0 ∧ s2.regs rX = xIdx ∧
    (∀ j0 < 48, j0 ≤ rBoldPow ∨ j0 = rEvalLvl ∨ (rCand ≤ j0 ∧ j0 ≠ rX ∧ j0 ≠ rY ∧ j0 ≠ rSqCnt) →
      s2.regs j0 = s.regs j0) ∧ s2.keys = s.keys ∧ s2.stk = []
  have h2 : SCReachesBounded S x s P2p4 (1 + (2 ^ rBits * (scEvalFBound M k rBits + 9) + 1)) :=
    scReaches_seq h1 fun s1 ⟨hp1, hY1, hne1, hk1, hs1⟩ => by
    have hoth1 : ∀ j0 < 48, j0 ≤ rBoldPow ∨ j0 = rEvalLvl ∨ (rCand ≤ j0 ∧ j0 ≠ rX ∧ j0 ≠ rY ∧ j0 ≠ rSqCnt) →
        s1.regs j0 = s.regs j0 := fun j0 hj0 hc => by
      have hne : j0 ≠ rY := (by
        rcases hc with h | h | ⟨_, _, h, _⟩ <;> [exact lt_ne h (by decide); (rw [h]; decide);
        exact h])
      exact hne1 j0 hne
    have hy := scIsGoodKey_yLoop_spec M hM S hRegs hExp x hf2 (by omega) s1 hp1
      (nisanInitOut_of_eq M S hInit (fun j hj => hoth1 j (by dsimp [rBoldPow] at hj; omega) (Or.inl hj)))
      hlvl (by rw [hoth1 _ (by decide) (Or.inr (Or.inl rfl)), hEvalLvl]) (hs1.trans hStk) keyFn hKeyB
      (fun j hj => by rw [hk1]; exact hKeys j hj) midV w (by rw [hne1 _ (by decide), hMidV])
      (by rw [hne1 _ (by decide), hW]) hY1 (by rw [hne1 _ (by decide), hSq]) hSqB
    exact scReaches_mono hy le_rfl fun s2 ⟨hp2, hSq2, hoth2, hk2, hs2⟩ =>
      ⟨hp2, hSq2, by rw [hoth2 _ (by decide) (Or.inr (Or.inr ⟨by decide, by decide, by decide⟩)), hne1 _ (by decide),
        hX], fun j0 hj0 hc => by
          have hne : j0 ≠ rY ∧ j0 ≠ rSqCnt := (by
            rcases hc with h | h | ⟨_, _, h1',
            h2'⟩ <;> [exact ⟨lt_ne h (by decide), lt_ne h (by decide)⟩; (rw [h]; decide); exact ⟨h1', h2'⟩])
          rw [hoth2 j0 hj0 (by
            rcases hc with h | h | ⟨h0, _⟩; exact Or.inl h; exact Or.inr (Or.inl h);
            exact Or.inr (Or.inr ⟨h0, hne.1, hne.2⟩)), hoth1 j0 hj0 hc], hk2.trans hk1, hs2⟩
  exact scReaches_mono (scReaches_seq h2 fun s2 ⟨hp2, hSq2, hX2, hoth2, hk2, hs2⟩ =>
    scReaches_mono (scReaches_detInc hf3 (by omega) s2 hp2 (hk_lt _ (by decide))
      (by rw [hX2]; exact lt_of_le_of_lt (by omega) hD_ltB)) le_rfl fun sf ⟨hpf, hXf, hnef, hkf, hsf⟩ =>
      ⟨by dsimp [SCBlock.len, scDet] at hpf ⊢; omega, by rw [hXf, hX2], by rw [hnef _ (by decide), hSq2],
        fun j0 hj0 hc => by
          have hne : j0 ≠ rX := (by
            rcases hc with h | h | ⟨_, h, _⟩ <;> [exact lt_ne h (by decide); (rw [h]; decide); exact h])
          rw [hnef _ hne, hoth2 j0 hj0 hc], hkf.trans hk2, hsf.trans hs2⟩) (by omega) fun _ h => h
private abbrev scIsGoodXBound (M : RLMachine) (k rBits : Nat) : Nat :=
  2 * scEvalFBound M k rBits + 15 * rBits ^ 2 + 28 * rBits + 2 ^ rBits * (scEvalFBound M k rBits + 9) + 27
private theorem scIsGoodXBody_spec (M : RLMachine) (hM : M.WellFormed) (S : SCMachine) (hRegs : S.numRegs = M.numRegs
    + 48) (hExp : S.spaceExp = nisanSpaceExp M) (x : Word) {off k rBits lvl cand xIdx curHash curSq : Nat} (hFits :
    SCFits S.prog off (scIsGoodXBody M)) (hExit : off + (scIsGoodXBody M).len < S.prog.length) (s : SCState) (hpc :
    s.pc = off) (hInit : NisanInitOut M S x.length k rBits s.regs) (hlvl : lvl ≤ k) (hx : xIdx < 2 ^ rBits) (hEvalLvl
    : s.regs rEvalLvl = lvl) (hStk : s.stk = []) (keyFn : Nat → Nat) (hKeyB : ∀ j, keyFn j < (2 ^ rBits) ^ 3) (hKeys :
    ∀ j < lvl, s.keys.getD j 0 = keyFn j) (hCand : s.regs rCand = cand) (hCandB : cand < (2 ^ rBits) ^ 3) (u w : Fin
    (M.configCount x.length)) (hU : s.regs rU = u.val) (hW : s.regs rW = w.val) (hX : s.regs rX = xIdx) (hHash :
    s.regs rHashCnt = curHash) (hHashB : curHash + 1 < lsRegBound S.spaceExp x.length) (hSq : s.regs rSqCnt = curSq)
    (hSqB : curSq + 2 ^ rBits ≤ (2 ^ rBits) ^ 2) : SCReachesBounded S x s (fun s' => s'.pc = off + (scIsGoodXBody
    M).len ∧ s'.regs rX = xIdx + 1 ∧ s'.regs rHashCnt = (if evalFLevel rBits (rlStep1 M hM x) keyFn lvl (evalFLevel
    rBits (rlStep1 M hM x) keyFn lvl u ⟨xIdx, hx⟩) ⟨toeplitzHashNat rBits cand xIdx, toeplitzHashNat_lt rBits cand
    xIdx⟩ = w then curHash + 1 else curHash) ∧ s'.regs rSqCnt = curSq + (List.finRange (2 ^ rBits)).foldl (fun acc (y
    : Fin (2 ^ rBits)) => if evalFLevel rBits (rlStep1 M hM x) keyFn lvl (evalFLevel rBits (rlStep1 M hM x) keyFn lvl
    u ⟨xIdx, hx⟩) y = w then acc + 1 else acc) 0 ∧ (∀ j0 < 48, j0 ≤ rBoldPow ∨ j0 = rEvalLvl ∨ (rCand ≤ j0 ∧ j0 ≠ rX ∧
    j0 ≠ rY ∧ j0 ≠ rHashCnt ∧ j0 ≠ rSqCnt ∧ j0 ≠ rMidV) → s'.regs j0 = s.regs j0) ∧ s'.keys = s.keys ∧ s'.stk = [])
    (scIsGoodXBound M k rBits) := by
  rw [scIsGoodXBody_len] at hExit ⊢; dsimp only [scIsGoodXBody] at hFits; obtain ⟨hf1, hf234⟩ := scFits_seq hFits
  have h1len : (SCBlock.seq (scDet (.copy rEvalU rU)) (.seq (scDet (.copy rEvalSeed rX))
      (.seq (scEvalF M) (scDet (.copy rMidV rEvalU))))).len = (scEvalF M).len + 3 := by
    dsimp only [SCBlock.len, scDet]; omega
  rw [h1len] at hf234; obtain ⟨hf2, hf34⟩ := scFits_seq hf234
  have h2len : (SCBlock.seq (scDet (.copy rEvalKey rCand)) (.seq (scDet (.copy rVecB rX))
      scToeplitzHash)).len = scToeplitzHash.len + 2 := by dsimp only [SCBlock.len, scDet]; omega
  rw [h2len] at hf34; obtain ⟨hf3, hf4⟩ := scFits_seq hf34
  have h3len : (SCBlock.seq (scDet (.copy rEvalU rMidV)) (.seq (scDet (.copy rEvalSeed rHashOut))
      (.seq (scEvalF M) (.ifEq rEvalU rW (scDet (.inc rHashCnt)) scSkip)))).len = (scEvalF M).len + 6 := by
    dsimp only [SCBlock.len, scDet, scSkip]; omega
  rw [h3len] at hf4; have hp1 := scIsGoodX_p1_spec M hM S hRegs hExp x hf1 (by omega) s hpc hInit hlvl hx hEvalLvl hStk
    keyFn hKeyB hKeys u hU hX
  let P12 : SCState → Prop := fun s2 => s2.pc = off + ((scEvalF M).len + 3) + (scToeplitzHash.len + 2) ∧
    s2.regs rHashOut = toeplitzHashNat rBits cand xIdx ∧
    s2.regs rMidV = (evalFLevel rBits (rlStep1 M hM x) keyFn lvl u ⟨xIdx, hx⟩).val ∧
    (∀ j0 < 48, j0 ≤ rBoldPow ∨ j0 = rEvalLvl ∨ (rCand ≤ j0 ∧ j0 ≠ rMidV) → s2.regs j0 = s.regs j0) ∧
    s2.keys = s.keys ∧ s2.stk = []
  have hp12 : SCReachesBounded S x s P12 ((scEvalFBound M k rBits + 3) + (15 * rBits ^ 2 + 28 * rBits + 16)) :=
    scReaches_seq hp1 fun s1 ⟨hp1, hM1, hoth1, hk1, hs1⟩ => by
    have hInit1 := nisanInitOut_of_eq M S hInit fun j hj => hoth1 j (by dsimp [rBoldPow] at hj; omega) (Or.inl hj)
    have hp2 := scIsGoodX_p2_spec M hM S hRegs hExp x hf2 (by omega) s1 hp1 hInit1 hx
      (by rw [hoth1 _ (by decide) (Or.inr (Or.inr (by decide))), hCand]) hCandB
      (by rw [hoth1 _ (by decide) (Or.inr (Or.inr (by decide))), hX])
    exact scReaches_mono hp2 le_rfl fun s2 ⟨hp2, hHO2, hoth2, hk2, hs2⟩ =>
      ⟨hp2, hHO2, by rw [hoth2 _ (by decide) (Or.inr (Or.inr (by decide))), hM1], fun j0 hj0 hc => by
          rw [hoth2 j0 hj0 (by
            rcases hc with h | h | ⟨h, _⟩; exact Or.inl h; exact Or.inr (Or.inl h);
            exact Or.inr (Or.inr h)), hoth1 j0 hj0 hc], hk2.trans hk1, hs2.trans hs1⟩
  let P123 : SCState → Prop := fun s3 =>
    s3.pc = off + ((scEvalF M).len + 3) + (scToeplitzHash.len + 2) + ((scEvalF M).len + 6) ∧
    s3.regs rHashCnt = (if evalFLevel rBits (rlStep1 M hM x) keyFn lvl (evalFLevel rBits (rlStep1 M hM x) keyFn lvl u
      ⟨xIdx, hx⟩) ⟨toeplitzHashNat rBits cand xIdx, toeplitzHashNat_lt rBits cand xIdx⟩ = w then curHash + 1 else
      curHash) ∧ s3.regs rMidV = (evalFLevel rBits (rlStep1 M hM x) keyFn lvl u ⟨xIdx, hx⟩).val ∧
    (∀ j0 < 48, j0 ≤ rBoldPow ∨ j0 = rEvalLvl ∨ (rCand ≤ j0 ∧ j0 ≠ rHashCnt ∧ j0 ≠ rMidV) → s3.regs j0 = s.regs j0) ∧
    s3.keys = s.keys ∧ s3.stk = []
  have hp123 : SCReachesBounded S x s P123
      (((scEvalFBound M k rBits + 3) + (15 * rBits ^ 2 + 28 * rBits + 16)) + (scEvalFBound M k rBits + 5)) :=
    scReaches_seq hp12 fun s2 ⟨hp2, hHO2, hM2, hoth2, hk2, hs2⟩ => by
    have hInit2 := nisanInitOut_of_eq M S hInit fun j hj => hoth2 j (by dsimp [rBoldPow] at hj; omega) (Or.inl hj)
    have hp3 := scIsGoodX_p3_spec M hM S hRegs hExp x hf3 (by omega) s2 hp2 hInit2 hlvl
      (by rw [hoth2 _ (by decide) (Or.inr (Or.inl rfl)), hEvalLvl]) hs2 keyFn hKeyB
      (fun j hj => by rw [hk2]; exact hKeys j hj)
      (evalFLevel rBits (rlStep1 M hM x) keyFn lvl u ⟨xIdx, hx⟩) w
      ⟨toeplitzHashNat rBits cand xIdx, toeplitzHashNat_lt rBits cand xIdx⟩ hM2 hHO2
      (by rw [hoth2 _ (by decide) (Or.inr (Or.inr (by decide))), hW])
      (by rw [hoth2 _ (by decide) (Or.inr (Or.inr (by decide))), hHash]) hHashB
    exact scReaches_mono hp3 le_rfl fun s3 ⟨hp3, hH3, hoth3, hk3, hs3⟩ =>
      ⟨hp3, hH3, by rw [hoth3 _ (by decide) (Or.inr (Or.inr (by decide))), hM2], fun j0 hj0 hc => by
          rw [hoth3 j0 hj0 (by
            rcases hc with h | h | ⟨h0, h3', _⟩; exact Or.inl h; exact Or.inr (Or.inl h);
            exact Or.inr (Or.inr ⟨h0, h3'⟩)), hoth2 j0 hj0 (by
              rcases hc with h | h | ⟨h0, _, h5⟩; exact Or.inl h; exact Or.inr (Or.inl h);
              exact Or.inr (Or.inr ⟨h0, h5⟩))], hk3.trans hk2, hs3⟩
  have hyLen : (SCBlock.whileLt rY rD (scIsGoodYBody M)).len = (scIsGoodYBody M).len + 2 := by
    dsimp only [SCBlock.len]; omega
  refine scReaches_mono (scReaches_seq hp123 fun s3 ⟨hp3, hH3, hM3, hoth3, hk3, hs3⟩ => by
    have hInit3 := nisanInitOut_of_eq M S hInit fun j hj => hoth3 j (by dsimp [rBoldPow] at hj; omega) (Or.inl hj)
    have hp4 := scIsGoodX_p4_spec M hM S hRegs hExp x hf4 (by omega)
      s3 hp3 hInit3 hlvl hx (by rw [hoth3 _ (by decide) (Or.inr (Or.inl rfl)), hEvalLvl]) hs3 keyFn hKeyB
      (fun j hj => by rw [hk3]; exact hKeys j hj) _ w hM3
      (by rw [hoth3 _ (by decide) (Or.inr (Or.inr (by decide))), hW])
      (by rw [hoth3 _ (by decide) (Or.inr (Or.inr (by decide))), hX])
      (by rw [hoth3 _ (by decide) (Or.inr (Or.inr (by decide))), hSq]) hSqB
    exact scReaches_mono hp4 le_rfl fun sf ⟨hpf, hXf, hSqf, hothf, hkf, hsf⟩ =>
      ⟨by omega, hXf, by rw [hothf _ (by decide) (Or.inr (Or.inr (by decide))), hH3], hSqf, fun j0 hj0 hc => by
        rw [hothf j0 hj0 (by
          rcases hc with h | h | ⟨h0, h1, h2, _, h4, _⟩; exact Or.inl h; exact Or.inr (Or.inl h);
          exact Or.inr (Or.inr ⟨h0, h1, h2, h4⟩)), hoth3 j0 hj0 (by
            rcases hc with h | h | ⟨h0, _, _, h3', _, h5⟩; exact Or.inl h; exact Or.inr (Or.inl h);
            exact Or.inr (Or.inr ⟨h0, h3', h5⟩))], hkf.trans hk3, hsf⟩)
    (by dsimp only [scIsGoodXBound]; omega) fun _ h => h
private theorem scIsGoodKey_xLoop_spec (M : RLMachine) (hM : M.WellFormed) (S : SCMachine) (hRegs : S.numRegs =
    M.numRegs + 48) (hExp : S.spaceExp = nisanSpaceExp M) (x : Word) {off k rBits lvl cand : Nat} (hFits : SCFits
    S.prog off (.whileLt rX rD (scIsGoodXBody M))) (hExit : off + (SCBlock.whileLt rX rD (scIsGoodXBody M)).len <
    S.prog.length) (s : SCState) (hpc : s.pc = off) (hInit : NisanInitOut M S x.length k rBits s.regs) (hlvl : lvl ≤
    k) (hEvalLvl : s.regs rEvalLvl = lvl) (hStk : s.stk = []) (keyFn : Nat → Nat) (hKeyB : ∀ j, keyFn j < (2 ^ rBits)
    ^ 3) (hKeys : ∀ j < lvl, s.keys.getD j 0 = keyFn j) (hCand : s.regs rCand = cand) (hCandB : cand < (2 ^ rBits) ^
    3) (u w : Fin (M.configCount x.length)) (hU : s.regs rU = u.val) (hW : s.regs rW = w.val) (hX : s.regs rX = 0)
    (hHash : s.regs rHashCnt = 0) (hSq : s.regs rSqCnt = 0) : SCReachesBounded S x s (fun s' => s'.pc = off +
    (SCBlock.whileLt rX rD (scIsGoodXBody M)).len ∧ s'.regs rHashCnt = hashWalkCount (evalFLevel rBits (rlStep1 M hM
    x) keyFn lvl) (fun xi => ⟨toeplitzHashNat rBits cand xi.val, toeplitzHashNat_lt rBits cand xi.val⟩) u w ∧ s'.regs
    rSqCnt = sqWalkCount (evalFLevel rBits (rlStep1 M hM x) keyFn lvl) u w ∧ s'.regs rHashCnt ≤ 2 ^ rBits ∧ s'.regs
    rSqCnt ≤ (2 ^ rBits) ^ 2 ∧ (∀ j0 < 48, j0 ≤ rBoldPow ∨ j0 = rEvalLvl ∨ (rCand ≤ j0 ∧ j0 ≠ rX ∧ j0 ≠ rY ∧ j0 ≠
    rHashCnt ∧ j0 ≠ rSqCnt ∧ j0 ≠ rMidV) → s'.regs j0 = s.regs j0) ∧ s'.keys = s.keys ∧ s'.stk = []) (2 ^ rBits *
    (scIsGoodXBound M k rBits + 2) + 1) := by
  let f := evalFLevel rBits (rlStep1 M hM x) keyFn lvl; let h : Fin (2 ^ rBits) → Fin (2 ^ rBits) :=
    fun xi => ⟨toeplitzHashNat rBits cand xi.val, toeplitzHashNat_lt rBits cand xi.val⟩
  obtain ⟨hD_pos, _, _, _, hD3_ltB, _⟩ := nisan_init_bounds_B M hM S hExp hInit
  have hD_ltB : 2 ^ rBits < lsRegBound S.spaceExp x.length :=
    lt_of_le_of_lt (Nat.le_self_pow (by decide : 3 ≠ 0) (2 ^ rBits)) hD3_ltB
  let Inv : (Nat → Nat) → List Nat → List (Nat × Nat) → Prop := fun regs keys stk =>
    ∃ xIdx ≤ 2 ^ rBits, regs rX = xIdx ∧ regs rHashCnt = ((List.finRange (2 ^ rBits)).take xIdx).foldl
        (fun acc xi => if f (f u xi) (h xi) = w then acc + 1 else acc) 0 ∧
      regs rSqCnt = ((List.finRange (2 ^ rBits)).take xIdx).foldl
        (fun acc xi => acc + (List.finRange (2 ^ rBits)).foldl
          (fun acc2 y => if f (f u xi) y = w then acc2 + 1 else acc2) 0) 0 ∧
      regs rHashCnt ≤ xIdx ∧ regs rSqCnt ≤ xIdx * 2 ^ rBits ∧
      (∀ j0 < 48, j0 ≤ rBoldPow ∨ j0 = rEvalLvl ∨ (rCand ≤ j0 ∧ j0 ≠ rX ∧ j0 ≠ rY ∧ j0 ≠ rHashCnt ∧ j0 ≠ rSqCnt ∧ j0 ≠
        rMidV) → regs j0 = s.regs j0) ∧ keys = s.keys ∧ stk = []
  have hw := scReaches_whileLt (M := S) (x := x) (off := off) (iReg := rX) (bndReg := rD)
    (body := scIsGoodXBody M) hFits hExit Inv
    (fun sf => sf.regs rHashCnt = hashWalkCount f h u w ∧ sf.regs rSqCnt = sqWalkCount f u w ∧ sf.regs rHashCnt ≤ 2 ^
      rBits ∧ sf.regs rSqCnt ≤ (2 ^ rBits) ^ 2 ∧ (∀ j0 < 48, j0 ≤ rBoldPow ∨ j0 = rEvalLvl ∨ (rCand ≤ j0 ∧ j0 ≠ rX ∧
      j0 ≠ rY ∧ j0 ≠ rHashCnt ∧ j0 ≠ rSqCnt ∧ j0 ≠ rMidV) → sf.regs j0 = s.regs j0) ∧ sf.keys = s.keys ∧ sf.stk = [])
    (scIsGoodXBound M k rBits)
    (fun s0 hp0 ⟨xIdx, hxle, hX0, hH0, hSq0, hHB0, hSqB0, hoth0, hk0, hst0⟩ hlt => by
      have hD0 : s0.regs rD = 2 ^ rBits := by rw [hoth0 _ (by decide) (Or.inl (by decide)), hInit.d_eq]
      have hx : xIdx < 2 ^ rBits := by rw [hX0, hD0] at hlt; exact hlt
      have hfBody := (scFits_while_parts (.whileLt rX rD) (fun nB nE => .det (.branchLt rX rD nB nE))
        (scIsGoodXBody M) rfl rfl hFits).2.1
      have hExBody : off + 1 + (scIsGoodXBody M).len < S.prog.length := (by
        change off + (1 + (scIsGoodXBody M).len + 1) < S.prog.length at hExit; omega)
      have hSq_step : s0.regs rSqCnt + 2 ^ rBits ≤ (2 ^ rBits) ^ 2 := by
        calc s0.regs rSqCnt + 2 ^ rBits ≤ xIdx * 2 ^ rBits + 2 ^ rBits := Nat.add_le_add_right hSqB0 _
          _ = (xIdx + 1) * 2 ^ rBits := by ring
          _ ≤ 2 ^ rBits * 2 ^ rBits := Nat.mul_le_mul_right _ (by omega)
          _ = (2 ^ rBits) ^ 2 := by ring
      have hH_lt : s0.regs rHashCnt + 1 < lsRegBound S.spaceExp x.length :=
        lt_of_le_of_lt (by omega : s0.regs rHashCnt + 1 ≤ 2 ^ rBits) hD_ltB
      have hb := scIsGoodXBody_spec M hM S hRegs hExp x hfBody hExBody s0 hp0
        (nisanInitOut_of_eq M S hInit (fun j hj => hoth0 j (by dsimp [rBoldPow] at hj; omega) (Or.inl hj)))
        hlvl hx (by rw [hoth0 _ (by decide) (Or.inr (Or.inl rfl)), hEvalLvl]) hst0 keyFn hKeyB
        (fun j hj => by rw [hk0]; exact hKeys j hj)
        (by rw [hoth0 _ (by decide) (Or.inr (Or.inr (by decide))), hCand]) hCandB u w
        (by rw [hoth0 _ (by decide) (Or.inr (Or.inr (by decide))), hU])
        (by rw [hoth0 _ (by decide) (Or.inr (Or.inr (by decide))), hW]) hX0 rfl hH_lt rfl hSq_step
      refine scReaches_mono hb le_rfl fun sf ⟨hpf, hXf, hHf, hSqf, hothf, hkf, hsf⟩ => ?_
      have hH_next : sf.regs rHashCnt = ((List.finRange (2 ^ rBits)).take (xIdx + 1)).foldl
          (fun acc xi => if f (f u xi) (h xi) = w then acc + 1 else acc) 0 := by
        rw [hHf, finRange_take_succ _ xIdx hx, List.foldl_append, List.foldl_cons, List.foldl_nil, hH0]
      have hSq_next : sf.regs rSqCnt = ((List.finRange (2 ^ rBits)).take (xIdx + 1)).foldl
          (fun acc xi => acc + (List.finRange (2 ^ rBits)).foldl
            (fun acc2 y => if f (f u xi) y = w then acc2 + 1 else acc2) 0) 0 := by
        rw [hSqf, finRange_take_succ _ xIdx hx, List.foldl_append, List.foldl_cons, List.foldl_nil, hSq0]
      have hYle : (List.finRange (2 ^ rBits)).foldl (fun acc2 (y : Fin (2 ^ rBits)) =>
          if f (f u ⟨xIdx, hx⟩) y = w then acc2 + 1 else acc2) 0 ≤ 2 ^ rBits := by
        have h1 := foldl_cond_inc_le_length (List.finRange (2 ^ rBits))
          (fun y => decide (f (f u ⟨xIdx, hx⟩) y = w)) 0
        simpa [decide_eq_true_eq] using h1
      have hH_le : sf.regs rHashCnt ≤ xIdx + 1 := by rw [hHf]; split_ifs <;> omega
      have hSq_le : sf.regs rSqCnt ≤ (xIdx + 1) * 2 ^ rBits := by
        rw [hSqf]; calc s0.regs rSqCnt + _ ≤ xIdx * 2 ^ rBits + 2 ^ rBits := Nat.add_le_add hSqB0 hYle
          _ = (xIdx + 1) * 2 ^ rBits := by ring
      exact ⟨hpf, ⟨xIdx + 1, by omega, hXf, hH_next, hSq_next, hH_le, hSq_le,
        fun j0 hj0 hc => by rw [hothf j0 hj0 hc, hoth0 j0 hj0 hc], hkf.trans hk0, hsf⟩,
        by rw [hothf _ (by decide) (Or.inl (by decide)), hD0, hXf, hX0]; omega⟩)
    (fun sf _ ⟨xIdx, hxle, hXf, hHf, hSqf, hHBf, hSqBf, hothf, hkf, hsf⟩ hn => by
      have hDf : sf.regs rD = 2 ^ rBits := by rw [hothf _ (by decide) (Or.inl (by decide)), hInit.d_eq]
      have hx_eq : xIdx = 2 ^ rBits := by rw [hXf, hDf] at hn; omega
      subst hx_eq; rw [List.take_of_length_le (by simp)] at hHf hSqf
      exact ⟨hHf, hSqf, hHBf, by simpa [sq] using hSqBf, hothf, hkf, hsf⟩)
    (2 ^ rBits) s hpc ⟨0, Nat.zero_le _, hX, by simp [hHash], by simp [hSq], by simp [hHash],
      by simp [hSq], fun _ _ _ => rfl, rfl, hStk⟩ (by rw [hInit.d_eq, hX]; omega)
  exact scReaches_mono hw le_rfl fun _ h => h
private abbrev scIsGoodWBound (M : RLMachine) (k rBits : Nat) : Nat := 2 ^ rBits * (scIsGoodXBound M k rBits + 2) + 10
private theorem natAbs_mul_comm_lt (a b c : Nat) (h : a * b < c) : c - a * b = Int.natAbs ((a : Int) * (b : Int) - (c
    : Int)) := by rw [← Int.natCast_mul]; omega
private theorem natAbs_mul_comm_ge (a b c : Nat) (h : c ≤ a * b) : a * b - c = Int.natAbs ((a : Int) * (b : Int) - (c
    : Int)) := by rw [← Int.natCast_mul]; omega
private theorem natAbs_mul_sub_le (a b c d : Nat) (h1 : a * b ≤ d) (h2 : c ≤ d) : Int.natAbs ((a : Int) * (b : Int) -
    (c : Int)) ≤ d := by rw [← Int.natCast_mul]; omega
private theorem scIsGoodW_tail_spec (M : RLMachine) (S : SCMachine) (hRegs : S.numRegs = M.numRegs + 48) (x : Word)
    {off rBits hashCnt sqCnt curErr wIdx : Nat} (hFits : SCFits S.prog off (.seq (scDet (.mul rGTmp1 rD rHashCnt))
    (.seq (.ifLt rGTmp1 rSqCnt (scSub rGTmp2 rSqCnt rGTmp1) (scSub rGTmp2 rGTmp1 rSqCnt)) (.seq (scDet (.add rRowErr
    rRowErr rGTmp2)) (scDet (.inc rW)))))) (hExit : off + 7 < S.prog.length) (s : SCState) (hpc : s.pc = off) (hStk :
    s.stk = []) (hD : s.regs rD = 2 ^ rBits) (hD2_ltB : (2 ^ rBits) ^ 2 < lsRegBound S.spaceExp x.length) (hHash :
    s.regs rHashCnt = hashCnt) (hHash_le : hashCnt ≤ 2 ^ rBits) (hSq : s.regs rSqCnt = sqCnt) (hSq_le : sqCnt ≤ (2 ^
    rBits) ^ 2) (hErr : s.regs rRowErr = curErr) (hErrB : curErr + Int.natAbs ((hashCnt : Int) * (2 ^ rBits : Int) -
    (sqCnt : Int)) < lsRegBound S.spaceExp x.length) (hW : s.regs rW = wIdx) (hWB : wIdx + 1 < lsRegBound S.spaceExp
    x.length) : SCReachesBounded S x s (fun s' => s'.pc = off + 7 ∧ s'.regs rW = wIdx + 1 ∧ s'.regs rRowErr = curErr +
    Int.natAbs ((hashCnt : Int) * (2 ^ rBits : Int) - (sqCnt : Int)) ∧ (∀ j0 < 48, j0 ≤ rBoldPow ∨ j0 = rEvalLvl ∨ j0
    = rCand ∨ j0 = rIsGood ∨ j0 = rU → s'.regs j0 = s.regs j0) ∧ s'.keys = s.keys ∧ s'.stk = []) 6 := by
  have hk_lt : ∀ r0, r0 < 48 → r0 < S.numRegs := fun _ h => Nat.lt_of_lt_of_le h (by omega)
  obtain ⟨hf1, hf234⟩ := scFits_seq hFits; rw [scDet_len] at hf234; obtain ⟨hf2, hf34⟩ := scFits_seq hf234
  have h4len : (SCBlock.ifLt rGTmp1 rSqCnt (scSub rGTmp2 rSqCnt rGTmp1) (scSub rGTmp2 rGTmp1 rSqCnt)).len = 4 := rfl
  rw [h4len] at hf34; obtain ⟨hf3, hf4⟩ := scFits_seq hf34
  have hMul_le : 2 ^ rBits * hashCnt ≤ (2 ^ rBits) ^ 2 := le_trans (Nat.mul_le_mul_left _ hHash_le) (by rw [pow_two])
  have hMulB : s.regs rD * s.regs rHashCnt < lsRegBound S.spaceExp x.length := by
    rw [hD, hHash]; exact lt_of_le_of_lt hMul_le hD2_ltB
  have hc1 := scReaches_detMul hf1 (by omega) s hpc (hk_lt _ (by decide)) hMulB
  let Q2 : SCState → Prop := fun s2 => s2.regs rGTmp2 = Int.natAbs ((hashCnt : Int) * (2 ^ rBits : Int) - (sqCnt : Int))
    ∧ (∀ j0 < 48, j0 ≤ rBoldPow ∨ j0 = rEvalLvl ∨ j0 = rCand ∨ j0 = rIsGood ∨ j0 = rU ∨ j0 = rW ∨ j0 = rRowErr →
      s2.regs j0 = s.regs j0) ∧ s2.keys = s.keys ∧ s2.stk = []
  have hc2 : SCReachesBounded S x s (fun s2 => s2.pc = off + 1 + 4 ∧ Q2 s2) 4 :=
    scReaches_seq (R := fun s2 => s2.pc = off + 1 + 4 ∧ Q2 s2) hc1 fun s1 ⟨hp1, hG1, hne1, hk1, hs1⟩ => by
      have hG1' : s1.regs rGTmp1 = hashCnt * 2 ^ rBits := by rw [hG1, hD, hHash, Nat.mul_comm]
      have hSq1 : s1.regs rSqCnt = sqCnt := by rw [hne1 _ (by decide), hSq]
      have hfP := scFits_if_parts (.ifLt rGTmp1 rSqCnt) (fun nT nE => .det (.branchLt rGTmp1 rSqCnt nT nE))
        (scSub rGTmp2 rSqCnt rGTmp1) (scSub rGTmp2 rGTmp1 rSqCnt) rfl rfl hf2
      have hsub1 : (scSub rGTmp2 rSqCnt rGTmp1).len = 1 := rfl; have hsub2 : (scSub rGTmp2 rGTmp1 rSqCnt).len = 1 := rfl
      have hStepSub : ∀ {o1 a1 b1} (hf : SCFits S.prog o1 (scSub rGTmp2 a1 b1)) (ho1 : o1 + 1 < S.prog.length)
          (s1' : SCState) (hp1' : s1'.pc = o1) (hR : s1'.regs = s1.regs) (hk1' : s1'.keys = s1.keys)
          (hs1' : s1'.stk = s1.stk) (hBd : s1.regs a1 - s1.regs b1 < lsRegBound S.spaceExp x.length)
          (hEq : s1.regs a1 - s1.regs b1 = Int.natAbs ((hashCnt : Int) * (2 ^ rBits : Int) - (sqCnt : Int))),
          SCReachesBounded S x s1' (fun s2 => s2.pc = o1 + 1 ∧ Q2 s2) 1 := fun hf ho1 s1' hp1' hR hk1' hs1' hBd hEq =>
        scReaches_mono (scReaches_detSub hf ho1 s1' hp1' (hk_lt _ (by decide)) (by rw [hR]; exact hBd)) le_rfl
          fun s2 ⟨hp2, hG2, hne2, hk2, hs2⟩ => ⟨hp2, by rw [hG2, hR, hEq], fun j0 _ hc => by
            have hne : j0 ≠ rGTmp2 ∧ j0 ≠ rGTmp1 := by rcases hc with h | h | h | h | h | h | h <;>
              first | exact ⟨lt_ne h (by decide), lt_ne h (by decide)⟩ | (rw [h]; decide)
            rw [hne2 _ hne.1, hR, hne1 _ hne.2], hk2.trans (hk1'.trans hk1), hs2.trans (hs1'.trans (hs1.trans hStk))⟩
      refine scReaches_mono (scReaches_ifLt hf2 (by rw [h4len]; omega) hp1 (Post := Q2) (budget := 1)
        (fun hlt => hStepSub hfP.2.1 (by omega) _ rfl rfl rfl rfl
          (lt_of_le_of_lt (Nat.sub_le _ _) (by rw [hSq1]; exact lt_of_le_of_lt hSq_le hD2_ltB))
          (by rw [hSq1, hG1']; exact natAbs_mul_comm_lt _ _ _ (by rw [← hSq1, ← hG1']; exact hlt)))
        (fun hge => scReaches_mono (hStepSub hfP.2.2.2 (by omega) { s1 with pc := off + 1 + 1 + 1 + 1 } (by rw [hsub1])
          rfl rfl rfl (lt_of_le_of_lt (Nat.sub_le _ _) (by
            rw [hG1', Nat.mul_comm]; exact lt_of_le_of_lt hMul_le hD2_ltB))
          (by rw [hSq1, hG1']; exact natAbs_mul_comm_ge _ _ _ (by rw [← hSq1, ← hG1']; omega))) le_rfl
          fun _ ⟨hp2, hq2⟩ => ⟨by rw [hsub1, hsub2]; omega, hq2⟩)) le_rfl fun sf ⟨hpf, hex⟩ => ⟨by omega, hex⟩
  have hc3 := scReaches_seq (R := fun s3 => s3.pc = off + 1 + 4 + 1 ∧ s3.regs rRowErr = curErr + Int.natAbs ((hashCnt :
      Int) * (2 ^ rBits : Int) - (sqCnt : Int)) ∧ (∀ j0 < 48, j0 ≤ rBoldPow ∨ j0 = rEvalLvl ∨ j0 = rCand ∨ j0 = rIsGood
      ∨ j0 = rU ∨ j0 = rW → s3.regs j0 = s.regs j0) ∧ s3.keys = s.keys ∧ s3.stk = []) hc2 fun s2 ⟨hp2, hG2, hoth2, hk2,
      hs2⟩ => by
    have hErr2 : s2.regs rRowErr = curErr := by
      rw [hoth2 _ (by decide) (by right; right; right; right; right; right; rfl), hErr]
    refine scReaches_mono (scReaches_detAdd hf3 (by omega) s2 hp2 (hk_lt _ (by decide))
      (by rw [hErr2, hG2]; exact hErrB))
      le_rfl fun s3 ⟨hp3, hE3, hne3, hk3, hs3⟩ => ⟨hp3, by rw [hE3, hErr2, hG2], fun j0 hj0 hc => by
      have hne : j0 ≠ rRowErr := by
        rcases hc with h | h | h | h | h | h <;> first | exact lt_ne h (by decide) | (rw [h]; decide)
      rw [hne3 _ hne, hoth2 j0 hj0 (by rcases hc with h | h | h | h | h | h <;> simp [h])], hk3.trans hk2,
        hs3.trans hs2⟩
  exact scReaches_mono (scReaches_seq hc3 fun s3 ⟨hp3, hE3, hoth3, hk3, hs3⟩ => by
    have hW3 : s3.regs rW = wIdx := by rw [hoth3 _ (by decide) (by right; right; right; right; right; rfl), hW]
    have h3l : (scDet (.add rRowErr rRowErr rGTmp2)).len = 1 := rfl
    exact scReaches_mono (scReaches_detInc hf4 (by omega) s3 hp3 (hk_lt _ (by decide)) (by rw [hW3]; exact hWB)) le_rfl
      fun sf ⟨hpf, hWf, hnef, hkf, hsf⟩ => ⟨by dsimp [SCBlock.len, scDet] at hpf ⊢; omega, by rw [hWf, hW3],
      by rw [hnef _ (by decide), hE3], fun j0 hj0 hc => by
        have hne : j0 ≠ rW := by
          rcases hc with h | h | h | h | h <;> first | exact lt_ne h (by decide) | (rw [h]; decide)
        rw [hnef _ hne, hoth3 j0 hj0 (by rcases hc with h | h | h | h | h <;> simp [h])],
      hkf.trans hk3, hsf.trans hs3⟩) (by omega) fun _ h => h
private theorem scIsGoodWBody_spec (M : RLMachine) (hM : M.WellFormed) (S : SCMachine) (hRegs : S.numRegs = M.numRegs
    + 48) (hExp : S.spaceExp = nisanSpaceExp M) (x : Word) {off k rBits lvl cand wIdx curErr : Nat} (hFits : SCFits
    S.prog off (scIsGoodWBody M)) (hExit : off + (scIsGoodWBody M).len < S.prog.length) (s : SCState) (hpc : s.pc =
    off) (hInit : NisanInitOut M S x.length k rBits s.regs) (hlvl : lvl ≤ k) (hw : wIdx < M.configCount x.length)
    (hEvalLvl : s.regs rEvalLvl = lvl) (hStk : s.stk = []) (keyFn : Nat → Nat) (hKeyB : ∀ j, keyFn j < (2 ^ rBits) ^
    3) (hKeys : ∀ j < lvl, s.keys.getD j 0 = keyFn j) (hCand : s.regs rCand = cand) (hCandB : cand < (2 ^ rBits) ^ 3)
    (u : Fin (M.configCount x.length)) (hU : s.regs rU = u.val) (hW : s.regs rW = wIdx) (hErr : s.regs rRowErr =
    curErr) (hErrB : curErr + (2 ^ rBits) ^ 2 ≤ M.configCount x.length * (2 ^ rBits) ^ 2) : SCReachesBounded S x s
    (fun s' => s'.pc = off + (scIsGoodWBody M).len ∧ s'.regs rW = wIdx + 1 ∧ s'.regs rRowErr = curErr + sqEntryErrNat
    (evalFLevel rBits (rlStep1 M hM x) keyFn lvl) (fun xi => ⟨toeplitzHashNat rBits cand xi.val, toeplitzHashNat_lt
    rBits cand xi.val⟩) u ⟨wIdx, hw⟩ ∧ (∀ j0 < 48, j0 ≤ rBoldPow ∨ j0 = rEvalLvl ∨ j0 = rCand ∨ j0 = rIsGood ∨ j0 = rU
    → s'.regs j0 = s.regs j0) ∧ s'.keys = s.keys ∧ s'.stk = []) (scIsGoodWBound M k rBits) := by
  obtain ⟨hD_pos, _, _, _, hD3_ltB, _⟩ := nisan_init_bounds_B M hM S hExp hInit
  have hD_ltB : 2 ^ rBits < lsRegBound S.spaceExp x.length :=
    lt_of_le_of_lt (Nat.le_self_pow (by decide : 3 ≠ 0) (2 ^ rBits)) hD3_ltB
  have hD2_ltB : (2 ^ rBits) ^ 2 < lsRegBound S.spaceExp x.length :=
    lt_of_le_of_lt (Nat.pow_le_pow_right hD_pos (by decide)) hD3_ltB
  have hND2_ltB : M.configCount x.length * (2 ^ rBits) ^ 2 < lsRegBound S.spaceExp x.length := by
    have hmul := nisan_N_mul_delta_le_D M hM S hInit
    have hk6 : 1 ≤ 6 * 2 ^ k := by have := Nat.pow_pos (a := 2) (n := k) (by decide); omega
    have h1 : M.configCount x.length ≤ 2 ^ rBits := le_trans (Nat.le_mul_of_pos_right _ hk6) hmul
    calc M.configCount x.length * (2 ^ rBits) ^ 2 ≤ 2 ^ rBits * (2 ^ rBits) ^ 2 := Nat.mul_le_mul_right _ h1
      _ = (2 ^ rBits) ^ 3 := by ring
      _ < lsRegBound S.spaceExp x.length := hD3_ltB
  have hN_B : M.configCount x.length < lsRegBound S.spaceExp x.length := nisan_N_lt_B M hM S hExp x.length
  have hk_lt : ∀ r0, r0 < 48 → r0 < S.numRegs := fun _ h => Nat.lt_of_lt_of_le h (by omega)
  rw [scIsGoodWBody_len] at hExit ⊢; dsimp only [scIsGoodWBody] at hFits; obtain ⟨hfA, hfBC⟩ := scFits_seq hFits
  have hAlen : (SCBlock.seq (scDet (.setConst rHashCnt 0))
      (.seq (scDet (.setConst rSqCnt 0)) (scDet (.setConst rX 0)))).len = 3 := rfl
  rw [hAlen] at hfBC; obtain ⟨hfB, hfC⟩ := scFits_seq hfBC
  have hBlen : (SCBlock.whileLt rX rD (scIsGoodXBody M)).len = (scIsGoodXBody M).len + 2 := by
    dsimp only [SCBlock.len]; omega
  rw [hBlen] at hfC; obtain ⟨hfA1, hfA23⟩ := scFits_seq hfA; rw [scDet_len] at hfA23
  obtain ⟨hfA2, hfA3⟩ := scFits_seq hfA23
  have ha1 := scReaches_detSetConst hfA1 (by omega) s hpc (hk_lt _ (by decide)) (lt_trans hD_pos hD_ltB)
  have ha2 : SCReachesBounded S x s (fun s2 => s2.pc = off + 2 ∧ s2.regs rHashCnt = 0 ∧ s2.regs rSqCnt = 0 ∧
      (∀ j0 < 48, j0 ≤ rBoldPow ∨ j0 = rEvalLvl ∨ rCand ≤ j0 ∧ j0 ≠ rHashCnt ∧ j0 ≠ rSqCnt →
        s2.regs j0 = s.regs j0) ∧ s2.keys = s.keys ∧ s2.stk = []) 2 :=
    scReaches_seq ha1 fun s1 ⟨hp1, hH1, hne1, hk1, hs1⟩ =>
      scReaches_mono (scReaches_detSetConst hfA2 (by omega) s1 hp1 (hk_lt _ (by decide)) (lt_trans hD_pos hD_ltB))
        le_rfl fun s2 ⟨hp2, hSq2, hne2, hk2, hs2⟩ =>
        ⟨by omega, by rw [hne2 _ (by decide), hH1], hSq2, fun j0 _ hc => by
          rcases hc with h | h | ⟨_, h1, h2⟩ <;> [rw [hne2 _ (lt_ne h (by decide)), hne1 _ (lt_ne h (by decide))];
            (rw [h] at *; rw [hne2 _ (by decide), hne1 _ (by decide)]); rw [hne2 _ h2, hne1 _ h1]],
          hk2.trans hk1, hs2.trans (hs1.trans hStk)⟩
  have hL2 : (scDet (.setConst rSqCnt 0)).len = 1 := rfl; have hL3 : (scDet (.setConst rX 0)).len = 1 := rfl
  have ha3 : SCReachesBounded S x s (fun s3 => s3.pc = off + 3 ∧ s3.regs rX = 0 ∧ s3.regs rHashCnt = 0 ∧ s3.regs
    rSqCnt = 0 ∧ (∀ j0 < 48, j0 ≤ rBoldPow ∨ j0 = rEvalLvl ∨ (rCand ≤ j0 ∧ j0 ≠ rX ∧ j0 ≠ rHashCnt ∧ j0 ≠ rSqCnt) →
    s3.regs j0 = s.regs j0) ∧ s3.keys = s.keys ∧ s3.stk = []) 3 :=
    scReaches_seq ha2 fun s2 ⟨hp2, hH2, hSq2, hoth2, hk2, hs2⟩ =>
      scReaches_mono (scReaches_detSetConst hfA3 (by omega) s2 hp2 (hk_lt _ (by decide)) (lt_trans hD_pos hD_ltB))
        le_rfl fun s3 ⟨hp3, hX3, hne3, hk3, hs3⟩ =>
        ⟨by omega, hX3, by rw [hne3 _ (by decide), hH2], by rw [hne3 _ (by decide), hSq2], fun j0 hj0 hc => by
          have hne : j0 ≠ rX ∧ j0 ≠ rHashCnt ∧ j0 ≠ rSqCnt := by
            rcases hc with h | h | ⟨_, h1, h2, h3⟩
            · exact ⟨lt_ne h (by decide), lt_ne h (by decide), lt_ne h (by decide)⟩
            · rw [h]; decide
            · exact ⟨h1, h2, h3⟩
          rw [hne3 _ hne.1, hoth2 j0 hj0 (by
            rcases hc with h | h | ⟨h0, _⟩ <;>
            [exact Or.inl h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr ⟨h0, hne.2.1, hne.2.2⟩)])],
          hk3.trans hk2, hs3.trans hs2⟩
  have hAB : SCReachesBounded S x s (fun s4 => s4.pc = off + 3 + (SCBlock.whileLt rX rD (scIsGoodXBody M)).len ∧
    s4.regs rHashCnt = hashWalkCount (evalFLevel rBits (rlStep1 M hM x) keyFn lvl) (fun xi => ⟨toeplitzHashNat rBits
    cand xi.val, toeplitzHashNat_lt rBits cand xi.val⟩) u ⟨wIdx, hw⟩ ∧ s4.regs rSqCnt = sqWalkCount (evalFLevel rBits
    (rlStep1 M hM x) keyFn lvl) u ⟨wIdx, hw⟩ ∧ s4.regs rHashCnt ≤ 2 ^ rBits ∧ s4.regs rSqCnt ≤ (2 ^ rBits) ^ 2 ∧ (∀ j0
    < 48, j0 ≤ rBoldPow ∨ j0 = rEvalLvl ∨ j0 = rCand ∨ j0 = rIsGood ∨ j0 = rU ∨ j0 = rW ∨ j0 = rRowErr → s4.regs j0 =
    s.regs j0) ∧ s4.keys = s.keys ∧ s4.stk = []) (3 + (2 ^ rBits * (scIsGoodXBound M k rBits + 2) + 1)) :=
    scReaches_seq ha3 fun s3 ⟨hp3, hX3, hH3, hSq3, hoth3, hk3, hs3⟩ => by
      have hoth3' : ∀ j0, j0 ≤ rBoldPow ∨ j0 = rEvalLvl ∨ j0 = rCand ∨ j0 = rIsGood ∨ j0 = rU ∨ j0 = rW ∨ j0 =
        rRowErr → s3.regs j0 = s.regs j0 := fun j0 hj =>
        hoth3 j0 (by rcases hj with h | h | h | h | h | h | h <;> first | dsimp [rBoldPow] at h; omega | rw [h]; decide)
          (by
            rcases hj with h | h | h | h | h | h | h
            · exact Or.inl h
            · exact Or.inr (Or.inl h)
            all_goals (rw [h]; exact Or.inr (Or.inr (by decide))))
      have hxL := scIsGoodKey_xLoop_spec M hM S hRegs hExp x hfB (by omega) s3 hp3
        (nisanInitOut_of_eq M S hInit fun j hj => hoth3' j (Or.inl hj)) hlvl
        (by rw [hoth3' _ (Or.inr (Or.inl rfl)), hEvalLvl]) hs3 keyFn hKeyB
        (fun j hj => by rw [hk3]; exact hKeys j hj)
        (by rw [hoth3' _ (Or.inr (Or.inr (Or.inl rfl))), hCand]) hCandB u ⟨wIdx, hw⟩
        (by rw [hoth3' _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))), hU])
        (by rw [hoth3' _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))), hW]) hX3 hH3 hSq3
      exact scReaches_mono hxL le_rfl fun s4 ⟨hp4, hH4, hSq4, hHB4, hSqB4, hoth4, hk4, hs4⟩ =>
        ⟨hp4, hH4, hSq4, hHB4, hSqB4, fun j0 hj0 hc => by
          rw [hoth4 j0 hj0 (by
            rcases hc with h | h | h | h | h | h | h <;>
              first | exact Or.inl h | exact Or.inr (Or.inl h) | (rw [h]; exact Or.inr (Or.inr (by decide)))),
            hoth3' j0 hc], hk4.trans hk3, hs4⟩
  refine scReaches_mono (scReaches_seq hAB fun s4 ⟨hp4, hH4, hSq4, hHB4, hSqB4, hoth4, hk4, hs4⟩ => by
    have hD4 : s4.regs rD = 2 ^ rBits := by rw [hoth4 _ (by decide) (Or.inl (by decide)), hInit.d_eq]
    have hErr4 : s4.regs rRowErr = curErr := by
      rw [hoth4 _ (by decide) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))), hErr]
    have hW4 : s4.regs rW = wIdx := by
      rw [hoth4 _ (by decide) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))), hW]
    have hMul_le : s4.regs rHashCnt * 2 ^ rBits ≤ (2 ^ rBits) ^ 2 := by
      calc s4.regs rHashCnt * 2 ^ rBits ≤ 2 ^ rBits * 2 ^ rBits := Nat.mul_le_mul_right _ hHB4
        _ = (2 ^ rBits) ^ 2 := by ring
    have hAbs_le : Int.natAbs ((s4.regs rHashCnt : Int) * (2 ^ rBits : Int) - (s4.regs rSqCnt : Int)) ≤
        (2 ^ rBits) ^ 2 := natAbs_mul_sub_le _ _ _ _ hMul_le hSqB4
    have hErrB4 : curErr + Int.natAbs ((s4.regs rHashCnt : Int) * (2 ^ rBits : Int) - (s4.regs rSqCnt : Int)) <
        lsRegBound S.spaceExp x.length :=
      lt_of_le_of_lt (le_trans (Nat.add_le_add_left hAbs_le curErr) hErrB) hND2_ltB
    have htail := scIsGoodW_tail_spec M S hRegs x hfC (by omega) s4 (by rw [hBlen] at hp4; exact hp4) hs4 hD4
      hD2_ltB rfl hHB4 rfl hSqB4 hErr4 hErrB4 hW4 (lt_of_le_of_lt (by omega : wIdx + 1 ≤ M.configCount x.length) hN_B)
    exact scReaches_mono htail le_rfl fun sf ⟨hpf, hWf, hErrf, hothf, hkf, hsf⟩ =>
      ⟨by omega, hWf, by rw [hErrf, hH4, hSq4]; rfl, fun j0 hj0 hc => by
        rw [hothf j0 hj0 hc, hoth4 j0 hj0 (by
          rcases hc with h | h | h | h | h <;> [exact Or.inl h;
          exact Or.inr (Or.inl h); exact Or.inr (Or.inr (Or.inl h)); exact Or.inr (Or.inr (Or.inr (Or.inl h)));
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))])], hkf.trans hk4, hsf⟩)
    (by dsimp only [scIsGoodWBound]; omega) fun _ h => h
private theorem scIsGoodKey_wLoop_spec (M : RLMachine) (hM : M.WellFormed) (S : SCMachine) (hRegs : S.numRegs =
    M.numRegs + 48) (hExp : S.spaceExp = nisanSpaceExp M) (x : Word) {off k rBits lvl cand : Nat} (hFits : SCFits
    S.prog off (.whileLt rW rN (scIsGoodWBody M))) (hExit : off + (SCBlock.whileLt rW rN (scIsGoodWBody M)).len <
    S.prog.length) (s : SCState) (hpc : s.pc = off) (hInit : NisanInitOut M S x.length k rBits s.regs) (hlvl : lvl ≤
    k) (hEvalLvl : s.regs rEvalLvl = lvl) (hStk : s.stk = []) (keyFn : Nat → Nat) (hKeyB : ∀ j, keyFn j < (2 ^ rBits)
    ^ 3) (hKeys : ∀ j < lvl, s.keys.getD j 0 = keyFn j) (hCand : s.regs rCand = cand) (hCandB : cand < (2 ^ rBits) ^
    3) (u : Fin (M.configCount x.length)) (hU : s.regs rU = u.val) (hW : s.regs rW = 0) (hErr : s.regs rRowErr = 0) :
    SCReachesBounded S x s (fun s' => s'.pc = off + (SCBlock.whileLt rW rN (scIsGoodWBody M)).len ∧ s'.regs rRowErr =
    streamingRowErrNat (evalFLevel rBits (rlStep1 M hM x) keyFn lvl) (fun xi => ⟨toeplitzHashNat rBits cand xi.val,
    toeplitzHashNat_lt rBits cand xi.val⟩) u ∧ s'.regs rRowErr ≤ M.configCount x.length * (2 ^ rBits) ^ 2 ∧ (∀ j0 <
    48, j0 ≤ rBoldPow ∨ j0 = rEvalLvl ∨ j0 = rCand ∨ j0 = rIsGood ∨ j0 = rU → s'.regs j0 = s.regs j0) ∧ s'.keys =
    s.keys ∧ s'.stk = []) (M.configCount x.length * (scIsGoodWBound M k rBits + 2) + 1) := by
  let f := evalFLevel rBits (rlStep1 M hM x) keyFn lvl; let h : Fin (2 ^ rBits) → Fin (2 ^ rBits) :=
    fun xi => ⟨toeplitzHashNat rBits cand xi.val, toeplitzHashNat_lt rBits cand xi.val⟩
  let Inv : (Nat → Nat) → List Nat → List (Nat × Nat) → Prop := fun regs keys stk =>
    ∃ wIdx ≤ M.configCount x.length, regs rW = wIdx ∧
      regs rRowErr = ((List.finRange (M.configCount x.length)).take wIdx).foldl
        (fun acc w => acc + sqEntryErrNat f h u w) 0 ∧ regs rRowErr ≤ wIdx * (2 ^ rBits) ^ 2 ∧
      (∀ j0 < 48, j0 ≤ rBoldPow ∨ j0 = rEvalLvl ∨ j0 = rCand ∨ j0 = rIsGood ∨ j0 = rU →
        regs j0 = s.regs j0) ∧ keys = s.keys ∧ stk = []
  have hw := scReaches_whileLt (M := S) (x := x) (off := off) (iReg := rW) (bndReg := rN)
    (body := scIsGoodWBody M) hFits hExit Inv
    (fun sf => sf.regs rRowErr = streamingRowErrNat f h u ∧ sf.regs rRowErr ≤ M.configCount x.length * (2 ^ rBits) ^ 2
      ∧ (∀ j0 < 48, j0 ≤ rBoldPow ∨ j0 = rEvalLvl ∨ j0 = rCand ∨ j0 = rIsGood ∨ j0 = rU → sf.regs j0 = s.regs j0) ∧
      sf.keys = s.keys ∧ sf.stk = [])
    (scIsGoodWBound M k rBits)
    (fun s0 hp0 ⟨wIdx, hwle, hW0, hErr0, hErrB0, hoth0, hk0, hst0⟩ hlt => by
      have hN0 : s0.regs rN = M.configCount x.length := by rw [hoth0 _ (by decide) (Or.inl (by decide)), hInit.n_eq]
      have hw : wIdx < M.configCount x.length := by rw [hW0, hN0] at hlt; exact hlt
      have hfBody := (scFits_while_parts (.whileLt rW rN) (fun nB nE => .det (.branchLt rW rN nB nE))
        (scIsGoodWBody M) rfl rfl hFits).2.1
      have hExBody : off + 1 + (scIsGoodWBody M).len < S.prog.length := (by
        change off + (1 + (scIsGoodWBody M).len + 1) < S.prog.length at hExit; omega)
      have hErr_step : s0.regs rRowErr + (2 ^ rBits) ^ 2 ≤ M.configCount x.length * (2 ^ rBits) ^ 2 := by
        calc s0.regs rRowErr + (2 ^ rBits) ^ 2 ≤ wIdx * (2 ^ rBits) ^ 2 + (2 ^ rBits) ^ 2 :=
            Nat.add_le_add_right hErrB0 _
          _ = (wIdx + 1) * (2 ^ rBits) ^ 2 := by ring
          _ ≤ M.configCount x.length * (2 ^ rBits) ^ 2 := Nat.mul_le_mul_right _ (by omega)
      have hb := scIsGoodWBody_spec M hM S hRegs hExp x hfBody hExBody s0 hp0
        (nisanInitOut_of_eq M S hInit fun j hj => hoth0 j (by dsimp [rBoldPow] at hj; omega) (Or.inl hj))
        hlvl hw (by rw [hoth0 _ (by decide) (Or.inr (Or.inl rfl)), hEvalLvl]) hst0 keyFn hKeyB
        (fun j hj => by rw [hk0]; exact hKeys j hj)
        (by rw [hoth0 _ (by decide) (Or.inr (Or.inr (Or.inl rfl))), hCand]) hCandB u
        (by rw [hoth0 _ (by decide) (Or.inr (Or.inr (Or.inr (Or.inr rfl)))), hU]) hW0 rfl hErr_step
      refine scReaches_mono hb le_rfl fun sf ⟨hpf, hWf, hErrf, hothf, hkf, hsf⟩ => ?_
      have hErr_next : sf.regs rRowErr = ((List.finRange (M.configCount x.length)).take (wIdx + 1)).foldl
          (fun acc w => acc + sqEntryErrNat f h u w) 0 := by
        rw [hErrf, finRange_take_succ _ wIdx hw, List.foldl_append, List.foldl_cons, List.foldl_nil, hErr0]
      have hsq_le : sqEntryErrNat f h u ⟨wIdx, hw⟩ ≤ (2 ^ rBits) ^ 2 := by
        have h1 : hashWalkCount f h u ⟨wIdx, hw⟩ ≤ 2 ^ rBits := by
          have := foldl_cond_inc_le_length (List.finRange (2 ^ rBits))
            (fun xi => decide (f (f u xi) (h xi) = ⟨wIdx, hw⟩)) 0
          simpa [hashWalkCount, decide_eq_true_eq] using this
        have h2 : sqWalkCount f u ⟨wIdx, hw⟩ ≤ (2 ^ rBits) ^ 2 := by
          have hind : ∀ l : List (Fin (2 ^ rBits)), l.foldl (fun acc xi => acc + (List.finRange (2 ^ rBits)).foldl
            (fun acc2 y => if f (f u xi) y = ⟨wIdx, hw⟩ then acc2 + 1 else acc2) 0) 0 ≤ l.length * 2 ^ rBits := by
            intro l; induction l with
            | nil => simp
            | cons a tl ih =>
                simp only [List.foldl_cons, List.length_cons]; rw [foldl_nat_add_shift, Nat.zero_add]
                have hy : (List.finRange (2 ^ rBits)).foldl
                    (fun acc2 y => if f (f u a) y = ⟨wIdx, hw⟩ then acc2 + 1 else acc2) 0 ≤ 2 ^ rBits := by
                  have := foldl_cond_inc_le_length (List.finRange (2 ^ rBits))
                    (fun y => decide (f (f u a) y = ⟨wIdx, hw⟩)) 0
                  simpa [decide_eq_true_eq] using this
                exact le_trans (Nat.add_le_add hy ih) (le_of_eq (by ring))
          have := hind (List.finRange (2 ^ rBits)); simp only [List.length_finRange] at this
          simpa [sqWalkCount, sq] using this
        have h1d : hashWalkCount f h u ⟨wIdx, hw⟩ * 2 ^ rBits ≤ (2 ^ rBits) ^ 2 := by
          calc hashWalkCount f h u ⟨wIdx, hw⟩ * 2 ^ rBits ≤ 2 ^ rBits * 2 ^ rBits := Nat.mul_le_mul_right _ h1
            _ = (2 ^ rBits) ^ 2 := by ring
        dsimp only [sqEntryErrNat]; omega
      have hErr_le : sf.regs rRowErr ≤ (wIdx + 1) * (2 ^ rBits) ^ 2 := by
        rw [hErrf]
        calc s0.regs rRowErr + sqEntryErrNat f h u ⟨wIdx, hw⟩ ≤ wIdx * (2 ^ rBits) ^ 2 + (2 ^ rBits) ^ 2 :=
            Nat.add_le_add hErrB0 hsq_le
          _ = (wIdx + 1) * (2 ^ rBits) ^ 2 := by ring
      exact ⟨hpf, ⟨wIdx + 1, by omega, hWf, hErr_next, hErr_le,
        fun j0 hj0 hc => by rw [hothf j0 hj0 hc, hoth0 j0 hj0 hc], hkf.trans hk0, hsf⟩,
        by rw [hothf _ (by decide) (Or.inl (by decide)), hN0, hWf, hW0]; omega⟩)
    (fun sf _ ⟨wIdx, hwle, hWf, hErrf, hErrBf, hothf, hkf, hsf⟩ hn => by
      have hNf : sf.regs rN = M.configCount x.length := by rw [hothf _ (by decide) (Or.inl (by decide)), hInit.n_eq]
      have hw_eq : wIdx = M.configCount x.length := by rw [hWf, hNf] at hn; omega
      subst hw_eq; rw [List.take_of_length_le (by simp)] at hErrf
      exact ⟨hErrf, hErrBf, hothf, hkf, hsf⟩)
    (M.configCount x.length) s hpc ⟨0, Nat.zero_le _, hW, by simp [hErr], by simp [hErr],
      fun _ _ _ => rfl, rfl, hStk⟩ (by rw [hInit.n_eq, hW]; omega)
  exact scReaches_mono hw le_rfl fun _ h => h
private abbrev scIsGoodUBound (M : RLMachine) (n k rBits : Nat) : Nat :=
  M.configCount n * (scIsGoodWBound M k rBits + 2) + 8
private theorem scIsGoodUBody_spec (M : RLMachine) (hM : M.WellFormed) (S : SCMachine) (hRegs : S.numRegs = M.numRegs
    + 48) (hExp : S.spaceExp = nisanSpaceExp M) (x : Word) {off k rBits lvl cand uIdx curMax : Nat} (hFits : SCFits
    S.prog off (scIsGoodUBody M)) (hExit : off + (scIsGoodUBody M).len < S.prog.length) (s : SCState) (hpc : s.pc =
    off) (hInit : NisanInitOut M S x.length k rBits s.regs) (hlvl : lvl ≤ k) (hu : uIdx < M.configCount x.length)
    (hEvalLvl : s.regs rEvalLvl = lvl) (hStk : s.stk = []) (keyFn : Nat → Nat) (hKeyB : ∀ j, keyFn j < (2 ^ rBits) ^
    3) (hKeys : ∀ j < lvl, s.keys.getD j 0 = keyFn j) (hCand : s.regs rCand = cand) (hCandB : cand < (2 ^ rBits) ^ 3)
    (hU : s.regs rU = uIdx) (hGood : s.regs rIsGood = (if curMax * (6 * 2 ^ k) ≤ (2 ^ rBits) ^ 2 then 1 else 0)) :
    SCReachesBounded S x s (fun s' => s'.pc = off + (scIsGoodUBody M).len ∧ s'.regs rU = uIdx + 1 ∧ s'.regs rIsGood =
    (if max curMax (streamingRowErrNat (evalFLevel rBits (rlStep1 M hM x) keyFn lvl) (fun xi => ⟨toeplitzHashNat rBits
    cand xi.val, toeplitzHashNat_lt rBits cand xi.val⟩) ⟨uIdx, hu⟩) * (6 * 2 ^ k) ≤ (2 ^ rBits) ^ 2 then 1 else 0) ∧
    (∀ j0 < 48, j0 ≤ rBoldPow ∨ j0 = rEvalLvl ∨ j0 = rCand → s'.regs j0 = s.regs j0) ∧ s'.keys = s.keys ∧ s'.stk = [])
    (scIsGoodUBound M x.length k rBits) := by
  obtain ⟨hD_pos, _, _, _, hD3_ltB, _⟩ := nisan_init_bounds_B M hM S hExp hInit
  have hD_ltB : 2 ^ rBits < lsRegBound S.spaceExp x.length :=
    lt_of_le_of_lt (Nat.le_self_pow (by decide : 3 ≠ 0) (2 ^ rBits)) hD3_ltB
  have hN_B : M.configCount x.length < lsRegBound S.spaceExp x.length := nisan_N_lt_B M hM S hExp x.length
  have hk_lt : ∀ r0, r0 < 48 → r0 < S.numRegs := fun _ h => Nat.lt_of_lt_of_le h (by omega)
  let f := evalFLevel rBits (rlStep1 M hM x) keyFn lvl; let h : Fin (2 ^ rBits) → Fin (2 ^ rBits) :=
    fun xi => ⟨toeplitzHashNat rBits cand xi.val, toeplitzHashNat_lt rBits cand xi.val⟩
  let gU := streamingRowErrNat f h ⟨uIdx, hu⟩; rw [scIsGoodUBody_len] at hExit ⊢; dsimp only [scIsGoodUBody] at hFits
  obtain ⟨hfA, hfBC⟩ := scFits_seq hFits
  have hAlen : (SCBlock.seq (scDet (.setConst rRowErr 0)) (scDet (.setConst rW 0))).len = 2 := rfl
  rw [hAlen] at hfBC; obtain ⟨hfB, hfC⟩ := scFits_seq hfBC
  have hBlen : (SCBlock.whileLt rW rN (scIsGoodWBody M)).len = (scIsGoodWBody M).len + 2 := by
    dsimp only [SCBlock.len]; omega
  rw [hBlen] at hfC; obtain ⟨hfA1, hfA2⟩ := scFits_seq hfA
  have ha1 := scReaches_detSetConst hfA1 (by omega) s hpc (hk_lt _ (by decide)) (lt_trans hD_pos hD_ltB)
  have h1l : (scDet (.setConst rRowErr 0)).len = 1 := rfl; have h2l : (scDet (.setConst rW 0)).len = 1 := rfl
  have ha2 : SCReachesBounded S x s (fun s2 => s2.pc = off + 2 ∧ s2.regs rRowErr = 0 ∧ s2.regs rW = 0 ∧
      (∀ j0 < 48, j0 ≤ rBoldPow ∨ j0 = rEvalLvl ∨ j0 = rCand ∨ j0 = rIsGood ∨ j0 = rU →
        s2.regs j0 = s.regs j0) ∧ s2.keys = s.keys ∧ s2.stk = []) 2 :=
    scReaches_seq ha1 fun s1 ⟨hp1, hE1, hne1, hk1, hs1⟩ =>
      scReaches_mono (scReaches_detSetConst hfA2 (by omega) s1 hp1 (hk_lt _ (by decide)) (lt_trans hD_pos hD_ltB))
        le_rfl fun s2 ⟨hp2, hW2, hne2, hk2, hs2⟩ =>
        ⟨by omega, by rw [hne2 _ (by decide), hE1], hW2, fun j0 _ hc => by
          have hne : j0 ≠ rW ∧ j0 ≠ rRowErr := by
            rcases hc with h | h | h | h | h <;> first | exact ⟨lt_ne h (by decide), lt_ne h (by decide)⟩ |
              (rw [h]; decide)
          rw [hne2 _ hne.1, hne1 _ hne.2], hk2.trans hk1, hs2.trans (hs1.trans hStk)⟩
  have hAB : SCReachesBounded S x s (fun s3 => s3.pc = off + 2 + (SCBlock.whileLt rW rN (scIsGoodWBody M)).len ∧
    s3.regs rRowErr = gU ∧ s3.regs rRowErr ≤ M.configCount x.length * (2 ^ rBits) ^ 2 ∧ (∀ j0 < 48, j0 ≤ rBoldPow ∨ j0
    = rEvalLvl ∨ j0 = rCand ∨ j0 = rIsGood ∨ j0 = rU → s3.regs j0 = s.regs j0) ∧ s3.keys = s.keys ∧ s3.stk = [])
      (2 + (M.configCount x.length * (scIsGoodWBound M k rBits + 2) + 1)) :=
    scReaches_seq ha2 fun s2 ⟨hp2, hE2, hW2, hoth2, hk2, hs2⟩ => by
      have hw := scIsGoodKey_wLoop_spec M hM S hRegs hExp x hfB (by omega) s2 hp2
        (nisanInitOut_of_eq M S hInit fun j hj => hoth2 j (by dsimp [rBoldPow] at hj; omega) (Or.inl hj))
        hlvl (by rw [hoth2 _ (by decide) (Or.inr (Or.inl rfl)), hEvalLvl]) hs2 keyFn hKeyB
        (fun j hj => by rw [hk2]; exact hKeys j hj)
        (by rw [hoth2 _ (by decide) (Or.inr (Or.inr (Or.inl rfl))), hCand]) hCandB ⟨uIdx, hu⟩
        (by rw [hoth2 _ (by decide) (Or.inr (Or.inr (Or.inr (Or.inr rfl)))), hU]) hW2 hE2
      exact scReaches_mono hw le_rfl fun s3 ⟨hp3, hE3, hEB3, hoth3, hk3, hs3⟩ =>
        ⟨hp3, hE3, hEB3, fun j0 hj0 hc => by rw [hoth3 j0 hj0 hc, hoth2 j0 hj0 hc], hk3.trans hk2, hs3⟩
  let offC := off + 2 + ((scIsGoodWBody M).len + 2); obtain ⟨hfC1, hfC23⟩ := scFits_seq hfC; rw [scDet_len] at hfC23
  obtain ⟨hfC2, hfC3⟩ := scFits_seq hfC23
  have h4len : (SCBlock.ifLt rD2 rGTmp1 (scDet (.setConst rIsGood 0)) scSkip).len = 4 := rfl
  refine scReaches_mono (scReaches_seq hAB fun s3 ⟨hp3, hE3, hEB3, hoth3, hk3, hs3⟩ => by
    have hp3' : s3.pc = offC := by dsimp [offC]; rw [hBlen] at hp3; exact hp3
    have hDel3 : s3.regs rDeltaDen = 6 * 2 ^ k := by rw [hoth3 _ (by decide) (Or.inl (by decide)), hInit.deltaDen_eq]
    have hD2_3 : s3.regs rD2 = (2 ^ rBits) ^ 2 := by rw [hoth3 _ (by decide) (Or.inl (by decide)), hInit.d2_eq]
    have hMulB : s3.regs rRowErr * s3.regs rDeltaDen < lsRegBound S.spaceExp x.length := by
      rw [hE3, hDel3]; have hmul := nisan_N_mul_delta_le_D M hM S hInit
      have hg : gU ≤ M.configCount x.length * (2 ^ rBits) ^ 2 := by rwa [← hE3]
      calc gU * (6 * 2 ^ k) ≤ (M.configCount x.length * (2 ^ rBits) ^ 2) * (6 * 2 ^ k) := Nat.mul_le_mul_right _ hg
        _ = (M.configCount x.length * (6 * 2 ^ k)) * (2 ^ rBits) ^ 2 := by ring
        _ ≤ 2 ^ rBits * (2 ^ rBits) ^ 2 := Nat.mul_le_mul_right _ hmul
        _ = (2 ^ rBits) ^ 3 := by ring
        _ < lsRegBound S.spaceExp x.length := hD3_ltB
    have hc1 := scReaches_detMul hfC1 (by omega) s3 hp3' (hk_lt _ (by decide)) hMulB
    let Q5 : SCState → Prop := fun s5 =>
      s5.regs rIsGood = (if max curMax gU * (6 * 2 ^ k) ≤ (2 ^ rBits) ^ 2 then 1 else 0) ∧
      (∀ j0 < 48, j0 ≤ rBoldPow ∨ j0 = rEvalLvl ∨ j0 = rCand ∨ j0 = rU → s5.regs j0 = s.regs j0) ∧
      s5.keys = s.keys ∧ s5.stk = []
    have hc2 : SCReachesBounded S x s3 (fun s5 => s5.pc = offC + 1 + 4 ∧ Q5 s5) 4 :=
      scReaches_seq (R := fun s5 => s5.pc = offC + 1 + 4 ∧ Q5 s5) hc1 fun s4 ⟨hp4, hG1, hne4, hk4, hs4⟩ => by
        have hG1' : s4.regs rGTmp1 = gU * (6 * 2 ^ k) := by rw [hG1, hE3, hDel3]
        have hD2_4 : s4.regs rD2 = (2 ^ rBits) ^ 2 := by rw [hne4 _ (by decide), hD2_3]
        have hGood4 : s4.regs rIsGood = (if curMax * (6 * 2 ^ k) ≤ (2 ^ rBits) ^ 2 then 1 else 0) := by
          rw [hne4 _ (by decide), hoth3 _ (by decide) (Or.inr (Or.inr (Or.inr (Or.inl rfl)))), hGood]
        have hfP := scFits_if_parts (.ifLt rD2 rGTmp1) (fun nT nE => .det (.branchLt rD2 rGTmp1 nT nE))
          (scDet (.setConst rIsGood 0)) scSkip rfl rfl hfC2
        refine scReaches_mono (scReaches_ifLt hfC2 (by rw [h4len]; omega) hp4 (Post := Q5) (budget := 1)
          (fun hlt => by
            have hlt' : (2 ^ rBits) ^ 2 < gU * (6 * 2 ^ k) := by rw [hD2_4, hG1'] at hlt; exact hlt
            have hmax : ¬ max curMax gU * (6 * 2 ^ k) ≤ (2 ^ rBits) ^ 2 := by
              have := Nat.mul_le_mul_right (6 * 2 ^ k) (le_max_right curMax gU); omega
            exact scReaches_mono (scReaches_detSetConst hfP.2.1 (by omega)
              { s4 with pc := offC + 1 + 1 } rfl (hk_lt _ (by decide)) (lt_trans hD_pos hD_ltB))
              le_rfl fun s5 ⟨hp5, hGd5, hne5, hk5, hs5⟩ =>
              ⟨hp5, by rw [hGd5]; simp only [hmax, ↓reduceIte], fun j0 hj0 hc => by
                have hne : j0 ≠ rIsGood ∧ j0 ≠ rGTmp1 := by
                  rcases hc with h | h | h | h <;> first | exact ⟨lt_ne h (by decide), lt_ne h (by decide)⟩ |
                    (rw [h]; decide)
                rw [hne5 _ hne.1, hne4 _ hne.2, hoth3 j0 hj0 (by
                  rcases hc with h | h | h | h; exact Or.inl h;
                  exact Or.inr (Or.inl h); exact Or.inr (Or.inr (Or.inl h));
                  exact Or.inr (Or.inr (Or.inr (Or.inr h))))], hk5.trans (hk4.trans hk3), hs5.trans (hs4.trans hs3)⟩)
          (fun hge => by
            have hge' : gU * (6 * 2 ^ k) ≤ (2 ^ rBits) ^ 2 := by rw [hD2_4, hG1'] at hge; omega
            have hiff : (max curMax gU * (6 * 2 ^ k) ≤ (2 ^ rBits) ^ 2) ↔
                (curMax * (6 * 2 ^ k) ≤ (2 ^ rBits) ^ 2) := by
              cases Nat.le_total curMax gU with
              | inl hle => rw [max_eq_right hle]; exact ⟨fun _ => le_trans (Nat.mul_le_mul_right _ hle) hge',
                  fun _ => hge'⟩
              | inr hle => rw [max_eq_left hle]
            have hc1 : (scDet (.setConst rIsGood 0)).len = 1 := rfl; have hsk : scSkip.len = 1 := rfl
            exact scReaches_mono (scReaches_skip hfP.2.2.2 (by omega)
              { s4 with pc := offC + 2 + (scDet (.setConst rIsGood 0)).len + 1 } rfl) le_rfl fun s5 hs5 => by
              rw [hs5]; refine ⟨by dsimp only; omega, by dsimp only; rw [hGood4]; simp only [hiff], fun j0 hj0 hc => by
                rw [hne4 _ (by rcases hc with h | h | h | h <;> first | exact lt_ne h (by decide) | (rw [h]; decide)),
                  hoth3 j0 hj0 (by
                    rcases hc with h | h | h | h; exact Or.inl h; exact Or.inr (Or.inl h);
                    exact Or.inr (Or.inr (Or.inl h)); exact Or.inr (Or.inr (Or.inr (Or.inr h))))],
                hk4.trans hk3, hs4.trans hs3⟩)) le_rfl fun sf ⟨hpf, hex⟩ =>
          ⟨by have h1' : (scDet (.setConst rIsGood 0)).len = 1 := rfl; have hsk : scSkip.len = 1 := rfl; omega, hex⟩
    exact scReaches_seq (R := fun sf => sf.pc = off + ((scIsGoodWBody M).len + 10) ∧ sf.regs rU = uIdx + 1 ∧
        sf.regs rIsGood = (if max curMax gU * (6 * 2 ^ k) ≤ (2 ^ rBits) ^ 2 then 1 else 0) ∧
        (∀ j0 < 48, j0 ≤ rBoldPow ∨ j0 = rEvalLvl ∨ j0 = rCand → sf.regs j0 = s.regs j0) ∧
        sf.keys = s.keys ∧ sf.stk = []) hc2 fun s5 ⟨hp5, hGd5, hoth5, hk5, hs5⟩ => by
      have hU5 : s5.regs rU = uIdx := by rw [hoth5 _ (by decide) (Or.inr (Or.inr (Or.inr rfl))), hU]
      exact scReaches_mono (scReaches_detInc hfC3 (by omega) s5 hp5 (hk_lt _ (by decide))
        (by rw [hU5]; exact lt_of_le_of_lt (by omega) hN_B)) le_rfl fun sf ⟨hpf, hUf, hnef, hkf, hsf⟩ =>
        ⟨by dsimp [SCBlock.len, scDet, offC] at hpf ⊢; omega, by rw [hUf, hU5],
          by rw [hnef _ (by decide), hGd5], fun j0 hj0 hc => by
            rw [hnef _ (by rcases hc with h | h | h <;> first | exact lt_ne h (by decide) | (rw [h]; decide)),
              hoth5 j0 hj0 (by
                rcases hc with h | h | h; exact Or.inl h; exact Or.inr (Or.inl h);
                exact Or.inr (Or.inr (Or.inl h)))], hkf.trans hk5, hsf.trans hs5⟩)
      (by dsimp only [scIsGoodUBound]; omega)
    fun _ h => h
private abbrev scIsGoodKeyBound (M : RLMachine) (n k rBits : Nat) : Nat :=
  M.configCount n * (scIsGoodUBound M n k rBits + 2) + 3
private theorem scIsGoodKey_spec (M : RLMachine) (hM : M.WellFormed) (S : SCMachine) (hRegs : S.numRegs = M.numRegs +
    48) (hExp : S.spaceExp = nisanSpaceExp M) (x : Word) {off k rBits lvl cand : Nat} (hFits : SCFits S.prog off
    (scIsGoodKey M)) (hExit : off + (scIsGoodKey M).len < S.prog.length) (s : SCState) (hpc : s.pc = off) (hInit :
    NisanInitOut M S x.length k rBits s.regs) (hlvl : lvl ≤ k) (hEvalLvl : s.regs rEvalLvl = lvl) (hStk : s.stk = [])
    (keyFn : Nat → Nat) (hKeyB : ∀ j, keyFn j < (2 ^ rBits) ^ 3) (hKeys : ∀ j < lvl, s.keys.getD j 0 = keyFn j) (hCand
    : s.regs rCand = cand) (hCandB : cand < (2 ^ rBits) ^ 3) : SCReachesBounded S x s (fun s' => s'.pc = off +
    (scIsGoodKey M).len ∧ s'.regs rIsGood = (if isGoodHash (evalFLevel rBits (rlStep1 M hM x) keyFn lvl) (6 * 2 ^ k)
    (fun xi => ⟨toeplitzHashNat rBits cand xi.val, toeplitzHashNat_lt rBits cand xi.val⟩) then 1 else 0) ∧ (∀ j0 < 48,
    j0 ≤ rBoldPow ∨ j0 = rEvalLvl ∨ j0 = rCand → s'.regs j0 = s.regs j0) ∧ s'.keys = s.keys ∧ s'.stk = [])
    (scIsGoodKeyBound M x.length k rBits) := by
  obtain ⟨hD_pos, _, _, _, hD3_ltB, _⟩ := nisan_init_bounds_B M hM S hExp hInit
  have hD_ltB : 2 ^ rBits < lsRegBound S.spaceExp x.length :=
    lt_of_le_of_lt (Nat.le_self_pow (by decide : 3 ≠ 0) (2 ^ rBits)) hD3_ltB
  have hk_lt : ∀ r0, r0 < 48 → r0 < S.numRegs := fun _ h => Nat.lt_of_lt_of_le h (by omega)
  let f := evalFLevel rBits (rlStep1 M hM x) keyFn lvl; let h : Fin (2 ^ rBits) → Fin (2 ^ rBits) :=
    fun xi => ⟨toeplitzHashNat rBits cand xi.val, toeplitzHashNat_lt rBits cand xi.val⟩
  rw [scIsGoodKey_len] at hExit ⊢; dsimp only [scIsGoodKey] at hFits
  obtain ⟨hf1, hf23⟩ := scFits_seq hFits; rw [scDet_len] at hf23; obtain ⟨hf2, hfW⟩ := scFits_seq hf23
  rw [scDet_len] at hfW; have h1_lt_D : 1 < 2 ^ rBits := by
    have hN := M.configCount_pos hM x.length; have hk := Nat.pow_pos (a := 2) (n := k) (by decide)
    have hN4 := Nat.pow_pos hN (n := 4); nlinarith [hInit.d_ge]
  have h1 := scReaches_detSetConst hf1 (by omega) s hpc (hk_lt _ (by decide)) (lt_trans h1_lt_D hD_ltB)
  have h12 : SCReachesBounded S x s (fun s2 => s2.pc = off + 2 ∧ s2.regs rIsGood = 1 ∧ s2.regs rU = 0 ∧ (∀ j0 < 48, j0
    ≤ rBoldPow ∨ j0 = rEvalLvl ∨ j0 = rCand → s2.regs j0 = s.regs j0) ∧ s2.keys = s.keys ∧ s2.stk = []) 2 :=
    scReaches_seq h1 fun s1 ⟨hp1, hG1, hne1, hk1, hs1⟩ =>
      scReaches_mono (scReaches_detSetConst hf2 (by omega) s1 hp1 (hk_lt _ (by decide)) (lt_trans hD_pos hD_ltB))
        le_rfl fun s2 ⟨hp2, hU2, hne2, hk2, hs2⟩ =>
        ⟨by omega, by rw [hne2 _ (by decide), hG1], hU2, fun j0 _ hc => by
          have hne : j0 ≠ rU ∧ j0 ≠ rIsGood := by
            rcases hc with h | h | h <;> first | exact ⟨lt_ne h (by decide), lt_ne h (by decide)⟩ | (rw [h]; decide)
          rw [hne2 _ hne.1, hne1 _ hne.2], hk2.trans hk1, hs2.trans (hs1.trans hStk)⟩
  let Inv : (Nat → Nat) → List Nat → List (Nat × Nat) → Prop := fun regs keys stk =>
    ∃ uIdx ≤ M.configCount x.length, regs rU = uIdx ∧
      regs rIsGood = (if ((List.finRange (M.configCount x.length)).take uIdx).foldl
          (fun acc u => max acc (streamingRowErrNat f h u)) 0 * (6 * 2 ^ k) ≤ (2 ^ rBits) ^ 2 then 1 else 0) ∧
      (∀ j0 < 48, j0 ≤ rBoldPow ∨ j0 = rEvalLvl ∨ j0 = rCand → regs j0 = s.regs j0) ∧ keys = s.keys ∧ stk = []
  refine scReaches_mono (scReaches_seq h12 fun s2 ⟨hp2, hG2, hU2, hoth2, hk2, hs2⟩ => by
    have hInit2 := nisanInitOut_of_eq M S hInit fun j hj => hoth2 j (by dsimp [rBoldPow] at hj; omega) (Or.inl hj)
    have hWlen : (SCBlock.whileLt rU rN (scIsGoodUBody M)).len = 1 + (scIsGoodUBody M).len + 1 := rfl
    have hw := scReaches_whileLt (M := S) (x := x) (off := off + 2) (iReg := rU) (bndReg := rN)
      (body := scIsGoodUBody M) (by simpa [Nat.add_assoc] using hfW) (by rw [hWlen]; omega) Inv
      (fun sf => sf.regs rIsGood = (if isGoodHash f (6 * 2 ^ k) h then 1 else 0) ∧ (∀ j0 < 48, j0 ≤ rBoldPow ∨ j0 =
        rEvalLvl ∨ j0 = rCand → sf.regs j0 = s.regs j0) ∧ sf.keys = s.keys ∧ sf.stk = [])
      (scIsGoodUBound M x.length k rBits)
      (fun s0 hp0 ⟨uIdx, hule, hU0, hG0, hoth0, hk0, hst0⟩ hlt => by
        have hN0 : s0.regs rN = M.configCount x.length := by rw [hoth0 _ (by decide) (Or.inl (by decide)), hInit.n_eq]
        have hu : uIdx < M.configCount x.length := by rw [hU0, hN0] at hlt; exact hlt
        have hfBody := (scFits_while_parts (.whileLt rU rN) (fun nB nE => .det (.branchLt rU rN nB nE))
          (scIsGoodUBody M) rfl rfl (by simpa [Nat.add_assoc] using hfW)).2.1
        have hb := scIsGoodUBody_spec M hM S hRegs hExp x hfBody (by omega) s0 hp0
          (nisanInitOut_of_eq M S hInit fun j hj => hoth0 j (by dsimp [rBoldPow] at hj; omega) (Or.inl hj))
          hlvl hu (by rw [hoth0 _ (by decide) (Or.inr (Or.inl rfl)), hEvalLvl]) hst0 keyFn hKeyB
          (fun j hj => by rw [hk0]; exact hKeys j hj)
          (by rw [hoth0 _ (by decide) (Or.inr (Or.inr rfl)), hCand]) hCandB hU0 hG0
        refine scReaches_mono hb le_rfl fun sf ⟨hpf, hUf, hGf, hothf, hkf, hsf⟩ => ?_
        have htake : ((List.finRange (M.configCount x.length)).take (uIdx + 1)).foldl
            (fun acc u => max acc (streamingRowErrNat f h u)) 0 =
            max (((List.finRange (M.configCount x.length)).take uIdx).foldl
              (fun acc u => max acc (streamingRowErrNat f h u)) 0) (streamingRowErrNat f h ⟨uIdx, hu⟩) := by
          rw [finRange_take_succ _ uIdx hu, List.foldl_append, List.foldl_cons, List.foldl_nil]
        exact ⟨hpf, ⟨uIdx + 1, by omega, hUf, by rw [htake]; exact hGf,
          fun j0 hj0 hc => by rw [hothf j0 hj0 hc, hoth0 j0 hj0 hc], hkf.trans hk0, hsf⟩,
          by rw [hothf _ (by decide) (Or.inl (by decide)), hN0, hUf, hU0]; omega⟩)
      (fun sf _ ⟨uIdx, _, hUf, hGf, hothf, hkf, hsf⟩ hn => by
        have hNf : sf.regs rN = M.configCount x.length := by rw [hothf _ (by decide) (Or.inl (by decide)), hInit.n_eq]
        have hu_eq : uIdx = M.configCount x.length := by rw [hUf, hNf] at hn; omega
        subst hu_eq; rw [List.take_of_length_le (by simp)] at hGf
        rw [show (2 ^ rBits) ^ 2 = 2 ^ rBits * 2 ^ rBits by ring] at hGf
        exact ⟨by rw [hGf]; unfold isGoodHash streamingMaxRowErrNat; simp, hothf, hkf, hsf⟩)
      (M.configCount x.length) s2 hp2 ⟨0, Nat.zero_le _, hU2, by simp [hG2], hoth2, hk2, hs2⟩
      (by rw [hInit2.n_eq, hU2]; omega)
    exact scReaches_mono hw le_rfl fun sf ⟨hpf, hex⟩ => ⟨by omega, hex⟩)
    (by dsimp only [scIsGoodKeyBound]; omega) fun _ h => h
private theorem ten_mul_le_two_pow : ∀ e : Nat, 6 ≤ e → 10 * e ≤ 2 ^ e
  | 0, h => by omega
  | k + 1, h => by
      rcases Nat.eq_or_lt_of_le h with heq | hlt
      · rw [show k = 5 by omega]; decide
      · have ih' := ten_mul_le_two_pow k (by omega); rw [Nat.pow_succ]; omega
private theorem nisan_isGoodKey_time_lt (M : RLMachine) (hM : M.WellFormed) (S : SCMachine) {n k rBits : Nat}
    {regs : Nat → Nat} (hInit : NisanInitOut M S n k rBits regs) :
    scIsGoodKeyBound M n k rBits < (n + 2) ^ (9 * nisanE0 M) := by
  have hm2 : 2 ≤ n + 2 := by omega
  have he0_ge : 20 ≤ nisanE0 M := by have := hM.1; have := hM.2.1; have := hM.2.2.1; dsimp [nisanE0]; nlinarith
  have hD_lt : 2 ^ rBits < (n + 2) ^ nisanE0 M := hInit.d_lt_e0
  have hN_lt : M.configCount n < (n + 2) ^ nisanE0 M := lt_of_le_of_lt (le_trans (Nat.le_mul_of_pos_right _
    (by have := Nat.pow_pos (a := 2) (n := k) (by decide); omega)) (nisan_N_mul_delta_le_D M hM S hInit)) hD_lt
  have h2k_lt : 2 ^ (k + 1) ≤ 2 ^ rBits := by
    have := Nat.pow_pos (a := 2) (n := k) (by decide); have := Nat.pow_pos (M.configCount_pos hM n) (n := 4)
    have hm : 2 * 2 ^ k ≤ 2 * (M.configCount n) ^ 4 * (6 * 2 ^ k) ^ 2 := by nlinarith
    exact le_trans (by rw [Nat.pow_succ, Nat.mul_comm _ 2]; exact hm) hInit.d_ge
  have hm_pow : ∀ a b, a ≤ b → (n + 2) ^ a ≤ (n + 2) ^ b := fun _ _ h => Nat.pow_le_pow_right (by omega) h
  have h2p : ∀ e, 2 * (n + 2) ^ e ≤ (n + 2) ^ (e + 1) := fun e =>
    le_trans (Nat.mul_le_mul_right _ hm2) (by rw [← Nat.pow_succ'])
  have h44 : 44 ≤ (n + 2) ^ 6 := le_trans (by decide : 44 ≤ 2 ^ 6) (Nat.pow_le_pow_left hm2 6)
  have h10_lt : 5 * M.numRegs + 10 * M.prog.length + 30 ≤ (n + 2) ^ nisanE0 M :=
    le_trans (le_trans ((by have := hM.2.1; dsimp [nisanE0]; nlinarith) :
      5 * M.numRegs + 10 * M.prog.length + 30 ≤ 10 * nisanE0 M) (ten_mul_le_two_pow _ (by omega)))
      (Nat.pow_le_pow_left hm2 _)
  have hrb_lt : rBits < 2 ^ rBits := Nat.lt_pow_self (n := rBits) (by decide : 1 < 2)
  have hrb2_lt : 15 * rBits ^ 2 + 28 * rBits < 43 * (2 ^ rBits) ^ 2 := by nlinarith
  have hd2 : (2 ^ rBits) ^ 2 < (n + 2) ^ (2 * nisanE0 M) := by
    rw [Nat.mul_comm 2 _, Nat.pow_mul]; exact Nat.pow_lt_pow_left hD_lt (by decide)
  have hbody : 5 * M.numRegs + 10 * M.prog.length + 15 * rBits ^ 2 + 28 * rBits + 30 < 44 * (n + 2) ^ (2 * nisanE0 M)
      := by have := hm_pow _ _ (by omega : nisanE0 M ≤ 2 * nisanE0 M); omega
  have h44' : (n + 2) ^ nisanE0 M * (44 * (n + 2) ^ (2 * nisanE0 M)) ≤ (n + 2) ^ (3 * nisanE0 M + 6) :=
    le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h44))
      (by rw [← Nat.pow_add, ← Nat.pow_add]; exact hm_pow _ _ (by omega))
  have hEval : scEvalFBound M k rBits + 9 < (n + 2) ^ (3 * nisanE0 M + 7) := by
    dsimp only [scEvalFBound]
    have hA : 2 ^ (k + 1) - 1 < (n + 2) ^ nisanE0 M := lt_of_le_of_lt (Nat.sub_le _ _) (lt_of_le_of_lt h2k_lt hD_lt)
    have := Nat.mul_lt_mul_of_lt_of_lt hA hbody
    have h11 : 11 ≤ (n + 2) ^ (3 * nisanE0 M + 6) :=
      le_trans (by decide : 11 ≤ 2 ^ 6) (le_trans (Nat.pow_le_pow_left hm2 6) (hm_pow 6 _ (by omega)))
    have := h2p (3 * nisanE0 M + 6); linarith
  have hX : scIsGoodXBound M k rBits + 2 < (n + 2) ^ (4 * nisanE0 M + 9) := by
    dsimp only [scIsGoodXBound]
    have hr2' : 15 * rBits ^ 2 + 28 * rBits + 29 < (n + 2) ^ (3 * nisanE0 M + 7) := by
      have h1 : 15 * rBits ^ 2 + 28 * rBits + 29 < 44 * (n + 2) ^ (2 * nisanE0 M) := by linarith
      exact lt_of_lt_of_le h1 (le_trans (Nat.mul_le_mul_right _ h44)
        (by rw [← Nat.pow_add]; exact hm_pow _ _ (by omega)))
    have hDmul : 2 ^ rBits * (scEvalFBound M k rBits + 9) < (n + 2) ^ (4 * nisanE0 M + 7) := by
      have := Nat.mul_lt_mul_of_lt_of_lt hD_lt hEval
      rwa [← Nat.pow_add, show nisanE0 M + (3 * nisanE0 M + 7) = 4 * nisanE0 M + 7 by omega] at this
    have h3 : 3 * (n + 2) ^ (3 * nisanE0 M + 7) ≤ (n + 2) ^ (4 * nisanE0 M + 7) :=
      le_trans (Nat.mul_le_mul_right _ (le_trans (by decide : 3 ≤ 2 ^ 20)
        (le_trans (Nat.pow_le_pow_left hm2 20) (hm_pow 20 _ he0_ge))))
        (by rw [← Nat.pow_add]; exact hm_pow _ _ (by omega))
    have := h2p (4 * nisanE0 M + 7)
    have hlt8 : scIsGoodXBound M k rBits + 2 < (n + 2) ^ (4 * nisanE0 M + 8) := by dsimp only [scIsGoodXBound]; linarith
    exact lt_of_lt_of_le hlt8 (hm_pow _ _ (by omega))
  have hW : scIsGoodWBound M k rBits + 2 < (n + 2) ^ (5 * nisanE0 M + 10) := by
    dsimp only [scIsGoodWBound]
    have hmul : 2 ^ rBits * (scIsGoodXBound M k rBits + 2) < (n + 2) ^ (5 * nisanE0 M + 9) := by
      have := Nat.mul_lt_mul_of_lt_of_lt hD_lt hX
      rwa [← Nat.pow_add, show nisanE0 M + (4 * nisanE0 M + 9) = 5 * nisanE0 M + 9 by omega] at this
    have h12 : 12 < (n + 2) ^ (5 * nisanE0 M + 9) :=
      lt_of_lt_of_le (by decide : 12 < 2 ^ 6) (le_trans (Nat.pow_le_pow_left hm2 6) (hm_pow 6 _ (by omega)))
    have := h2p (5 * nisanE0 M + 9); linarith
  have hU : scIsGoodUBound M n k rBits + 2 < (n + 2) ^ (6 * nisanE0 M + 11) := by
    dsimp only [scIsGoodUBound]
    have hmul : M.configCount n * (scIsGoodWBound M k rBits + 2) < (n + 2) ^ (6 * nisanE0 M + 10) := by
      have := Nat.mul_lt_mul_of_lt_of_lt hN_lt hW
      rwa [← Nat.pow_add, show nisanE0 M + (5 * nisanE0 M + 10) = 6 * nisanE0 M + 10 by omega] at this
    have h10 : 10 < (n + 2) ^ (6 * nisanE0 M + 10) :=
      lt_of_lt_of_le (by decide : 10 < 2 ^ 6) (le_trans (Nat.pow_le_pow_left hm2 6) (hm_pow 6 _ (by omega)))
    have := h2p (6 * nisanE0 M + 10); linarith
  dsimp only [scIsGoodKeyBound]
  have hmul : M.configCount n * (scIsGoodUBound M n k rBits + 2) < (n + 2) ^ (7 * nisanE0 M + 11) := by
    have := Nat.mul_lt_mul_of_lt_of_lt hN_lt hU
    rwa [← Nat.pow_add, show nisanE0 M + (6 * nisanE0 M + 11) = 7 * nisanE0 M + 11 by omega] at this
  have h3 : 3 < (n + 2) ^ (7 * nisanE0 M + 11) :=
    lt_of_lt_of_le (by decide : 3 < 2 ^ 2) (le_trans (Nat.pow_le_pow_left hm2 2) (hm_pow 2 _ (by omega)))
  have := h2p (7 * nisanE0 M + 11); exact lt_of_lt_of_le (by linarith) (hm_pow _ (9 * nisanE0 M) (by omega))
private theorem find?_exists_first_idx {α : Type} (p : α → Bool) :
    ∀ (l : List α) {x : α}, l.find? p = some x →
      ∃ (i : Nat) (hi : i < l.length), l[i] = x ∧ p x = true ∧ ∀ j (hj : j < i), p l[j] = false
  | [], _, h => by simp at h
  | a :: tl, x, h => by
      simp only [List.find?_cons] at h
      cases hpa : p a with
      | true => rw [hpa] at h; cases h; exact ⟨0, Nat.zero_lt_succ _, rfl, hpa, fun _ hj => by omega⟩
      | false =>
          rw [hpa] at h
          obtain ⟨i, hi, hget, hx, hprev⟩ := find?_exists_first_idx p tl h
          refine ⟨i + 1, Nat.succ_lt_succ hi, hget, hx, fun j hj => ?_⟩
          rcases j with _ | j
          · exact hpa
          · exact hprev j (Nat.lt_of_succ_lt_succ hj)
private theorem find?_finRange_first {K : Nat} (hK : 0 < K) (p : Fin K → Bool) (hex : ∃ k0 : Fin K, p k0 = true) :
    let kStar := ((List.finRange K).find? p).getD ⟨0, hK⟩
    p kStar = true ∧ ∀ j (hj : j < kStar.val), p ⟨j, lt_trans hj kStar.isLt⟩ = false := by
  dsimp only
  cases hfind : (List.finRange K).find? p with
  | none =>
      exfalso; obtain ⟨k0, hk0⟩ := hex
      exact absurd hk0 (List.find?_eq_none.mp hfind k0 (List.mem_finRange k0))
  | some kStar =>
      obtain ⟨i, hi, hget, hpk, hprev⟩ := find?_exists_first_idx p (List.finRange K) hfind
      rw [List.getElem_finRange] at hget; have hi_eq : i = kStar.val := congrArg Fin.val hget
      refine ⟨hpk, fun j hj => ?_⟩
      have hj' : j < i := (by rwa [hi_eq]); simpa [List.getElem_finRange] using hprev j hj'
private def scFindOneGoodBody (M : RLMachine) : SCBlock :=
  .seq (scIsGoodKey M) (.ifEq rIsGood rZero (scDet (.inc rCand)) scSkip)
private def scFindGoodKeyStep (M : RLMachine) : SCBlock :=
  scSeqList [scDet (.setConst rCand 0), scDet (.setConst rIsGood 0), .whileLt rIsGood rOne (scFindOneGoodBody M),
    .atom (fun nxt => .keyPush rCand nxt), scDet (.inc rEvalLvl)]
private def scFindGoodKeys (M : RLMachine) : SCBlock :=
  .seq (scDet (.setConst rEvalLvl 0)) (.whileLt rEvalLvl rK (scFindGoodKeyStep M))
private theorem scFindOneGoodBody_len (M : RLMachine) : (scFindOneGoodBody M).len = (scIsGoodKey M).len + 4 := by
  dsimp only [scFindOneGoodBody, SCBlock.len, scDet, scSkip]
private theorem scFindGoodKeyStep_len (M : RLMachine) : (scFindGoodKeyStep M).len = (scIsGoodKey M).len + 10 := by
  have hp := scFindOneGoodBody_len M; dsimp only [scFindGoodKeyStep, scSeqList, SCBlock.len, scDet]; omega
private theorem scFindGoodKeys_len (M : RLMachine) : (scFindGoodKeys M).len = (scIsGoodKey M).len + 13 := by
  have hp := scFindGoodKeyStep_len M; dsimp only [scFindGoodKeys, SCBlock.len, scDet]; omega
private theorem scBlock_valid_findGoodKeys (M : RLMachine) (hM : M.WellFormed) {r off lim : Nat}
    (hr : M.numRegs + 48 ≤ r) (hExit : off + (scFindGoodKeys M).len < lim) : (scFindGoodKeys M).Valid r off lim := by
  have hr0 : ∀ x0, x0 < 48 → x0 < r := fun _ hx => Nat.lt_of_lt_of_le hx (by omega)
  have h1 : 1 = 1 := rfl
  have hk_len := scFindGoodKeys_len M; have hs_len := scFindGoodKeyStep_len M; have hb_len := scFindOneGoodBody_len M
  have hWlen : (SCBlock.whileLt rIsGood rOne (scFindOneGoodBody M)).len = (scIsGoodKey M).len + 6 := by
    dsimp only [SCBlock.len]; omega
  have hW2 : (SCBlock.whileLt rEvalLvl rK (scFindGoodKeyStep M)).len = (scIsGoodKey M).len + 12 := by
    change 1 + (scFindGoodKeyStep M).len + 1 = _; omega
  rw [hk_len] at hExit; dsimp only [scFindGoodKeys]
  refine scBlock_valid_seq (scV_sc (hr0 rEvalLvl (by decide)) (by omega)) ?_; rw [scDet_len]
  refine scBlock_valid_whileLt (by omega) (hr0 rEvalLvl (by decide)) (hr0 rK (by decide)) (by rw [hW2]; omega) ?_
  dsimp only [scFindGoodKeyStep, scSeqList]
  refine scBlock_valid_seq (scV_sc (hr0 rCand (by decide)) (by omega)) ?_; rw [scDet_len]
  refine scBlock_valid_seq (scV_sc (hr0 rIsGood (by decide)) (by omega)) ?_; rw [scDet_len]
  refine scBlock_valid_seq (scBlock_valid_whileLt (by omega) (hr0 rIsGood (by decide)) (hr0 rOne (by decide))
    (by rw [hWlen]; omega) ?_) ?_
  · dsimp only [scFindOneGoodBody]
    refine scBlock_valid_seq (scBlock_valid_isGoodKey M hM hr (by omega)) ?_
    exact scBlock_valid_ifEq (by omega) (hr0 rIsGood (by decide)) (hr0 rZero (by decide))
      (by dsimp only [SCBlock.len, scDet, scSkip]; omega) (scV_inc (hr0 rCand (by decide)) (by omega))
      (scBlock_valid_skip (by omega) (by dsimp only [SCBlock.len, scDet, scSkip]; omega))
  · rw [hWlen]
    refine scBlock_valid_seq (scBlock_valid_atom' (by
      dsimp only [SCInstr.valid]; simp only [decide_eq_true_eq]; exact ⟨hr0 rCand (by decide), by omega⟩)) ?_
    dsimp only [SCBlock.len]; exact scV_inc (hr0 rEvalLvl (by decide)) (by omega)
private theorem scFindOneGoodBody_spec (M : RLMachine) (hM : M.WellFormed) (S : SCMachine) (hRegs : S.numRegs =
    M.numRegs + 48) (hExp : S.spaceExp = nisanSpaceExp M) (x : Word) {off k rBits lvl cand : Nat} (hFits : SCFits
    S.prog off (scFindOneGoodBody M)) (hExit : off + (scFindOneGoodBody M).len < S.prog.length) (s : SCState) (hpc :
    s.pc = off) (hInit : NisanInitOut M S x.length k rBits s.regs) (hlvl : lvl ≤ k) (hEvalLvl : s.regs rEvalLvl = lvl)
    (hStk : s.stk = []) (keyFn : Nat → Nat) (hKeyB : ∀ j, keyFn j < (2 ^ rBits) ^ 3) (hKeys : ∀ j < lvl, s.keys.getD j
    0 = keyFn j) (hCand : s.regs rCand = cand) (hCandB : cand < (2 ^ rBits) ^ 3) : SCReachesBounded S x s (fun s' =>
    s'.pc = off + (scFindOneGoodBody M).len ∧
      let good := isGoodHash (evalFLevel rBits (rlStep1 M hM x) keyFn lvl) (6 * 2 ^ k)
        (fun xi => ⟨toeplitzHashNat rBits cand xi.val, toeplitzHashNat_lt rBits cand xi.val⟩)
      s'.regs rIsGood = (if good then 1 else 0) ∧ s'.regs rCand = (if good then cand else cand + 1) ∧
      (∀ j0 < 48, j0 ≤ rBoldPow ∨ j0 = rEvalLvl → s'.regs j0 = s.regs j0) ∧
      s'.keys = s.keys ∧ s'.stk = []) (scIsGoodKeyBound M x.length k rBits + 3) := by
  obtain ⟨_, _, _, _, hD3_ltB, _⟩ := nisan_init_bounds_B M hM S hExp hInit
  have hk_lt : ∀ r0, r0 < 48 → r0 < S.numRegs := fun _ h => Nat.lt_of_lt_of_le h (by omega)
  let hFun : Fin (2 ^ rBits) → Fin (2 ^ rBits) :=
    fun xi => ⟨toeplitzHashNat rBits cand xi.val, toeplitzHashNat_lt rBits cand xi.val⟩
  let good := isGoodHash (evalFLevel rBits (rlStep1 M hM x) keyFn lvl) (6 * 2 ^ k) hFun
  rw [scFindOneGoodBody_len] at hExit ⊢; dsimp only [scFindOneGoodBody] at hFits; obtain ⟨hf1, hf2⟩ := scFits_seq hFits
  have h1 := scIsGoodKey_spec M hM S hRegs hExp x hf1 (by omega) s hpc hInit hlvl hEvalLvl hStk
    keyFn hKeyB hKeys hCand (by omega)
  have h2len : (SCBlock.ifEq rIsGood rZero (scDet (.inc rCand)) scSkip).len = 4 := rfl
  let Q2 : SCState → Prop := fun s' => s'.regs rIsGood = (if good then 1 else 0) ∧
    s'.regs rCand = (if good then cand else cand + 1) ∧
    (∀ j0 < 48, j0 ≤ rBoldPow ∨ j0 = rEvalLvl → s'.regs j0 = s.regs j0) ∧ s'.keys = s.keys ∧ s'.stk = []
  refine scReaches_mono (scReaches_seq (R := fun s' => s'.pc = off + (scIsGoodKey M).len + 4 ∧ Q2 s') h1
    fun s1 ⟨hp1, hG1, hoth1, hk1, hs1⟩ => by
      have hfP := scFits_if_parts (.ifEq rIsGood rZero) (fun nT nE => .det (.branchEq rIsGood rZero nT nE))
        (scDet (.inc rCand)) scSkip rfl rfl hf2
      have hZ1 : s1.regs rZero = 0 := by rw [hoth1 _ (by decide) (Or.inl (by decide)), hInit.zero_eq]
      have hC1 : s1.regs rCand = cand := by rw [hoth1 _ (by decide) (Or.inr (Or.inr rfl)), hCand]
      have hc1 : (scDet (.inc rCand)).len = 1 := rfl; have hsk : scSkip.len = 1 := rfl
      refine scReaches_mono (scReaches_ifEq hf2 (by rw [h2len]; omega) hp1 (Post := Q2) (budget := 1)
        (fun heq => by
          have hg0 : good = false := by
            by_cases hg : good = true
            · change s1.regs rIsGood = (if good then 1 else 0) at hG1
              simp only [hg, ↓reduceIte] at hG1; rw [hG1, hZ1] at heq; omega
            · exact Bool.eq_false_iff.mpr hg
          refine scReaches_mono (scReaches_detInc hfP.2.1 (by omega) { s1 with pc := off + (scIsGoodKey M).len + 1 }
            rfl (hk_lt _ (by decide)) (by dsimp only; rw [hC1]; omega))
            le_rfl fun sf ⟨hpf, hCf, hnef, hkf, hsf⟩ =>
            ⟨hpf, by rw [hnef _ (by decide), hG1], by rw [hCf, hC1, hg0]; rfl, fun j0 hj0 hc => by
                have hne : j0 ≠ rCand := (by rcases hc with h | h <;> [exact lt_ne h (by decide); (rw [h]; decide)])
                rw [hnef _ hne, hoth1 j0 hj0 (by rcases hc with h | h; exact Or.inl h; exact Or.inr (Or.inl h))],
              hkf.trans hk1, hsf.trans hs1⟩)
        (fun hne => by
          have hg1 : good = true := by
            by_cases hg : good = true
            · exact hg
            · change s1.regs rIsGood = (if good then 1 else 0) at hG1
              simp only [hg, Bool.false_eq_true, ↓reduceIte] at hG1; rw [hG1, hZ1] at hne; exact absurd rfl hne
          refine scReaches_mono (scReaches_skip hfP.2.2.2 (by omega)
            { s1 with pc := off + (scIsGoodKey M).len + 1 + (scDet (.inc rCand)).len + 1 } rfl)
            le_rfl fun sf hsf => by
            rw [hsf]; exact ⟨by dsimp only; omega, hG1, by rw [hC1, hg1]; rfl,
              fun j0 hj0 hc => hoth1 j0 hj0 (by rcases hc with h | h; exact Or.inl h; exact Or.inr (Or.inl h)),
              hk1, hs1⟩)) le_rfl fun sf ⟨hpf, hex⟩ => ⟨by dsimp only [SCBlock.len, scDet, scSkip] at hpf; omega, hex⟩)
    (by omega) fun sf ⟨hpf, hex⟩ => ⟨by omega, hex⟩
private theorem scReaches_whileLt_meas {M : SCMachine} {x : Word} {off iReg bndReg : Nat} {body : SCBlock} (hFits :
    SCFits M.prog off (.whileLt iReg bndReg body)) (hExit : off + (SCBlock.whileLt iReg bndReg body).len <
    M.prog.length) (meas : (Nat → Nat) → Nat) (Inv : (Nat → Nat) → List Nat → List (Nat × Nat) → Prop) (Post : SCState
    → Prop) (bodyB : Nat) (hStep : ∀ s, s.pc = off + 1 → Inv s.regs s.keys s.stk → s.regs iReg < s.regs bndReg →
    SCReachesBounded M x s (fun s' => s'.pc = off + 1 + body.len ∧ Inv s'.regs s'.keys s'.stk ∧ meas s'.regs < meas
    s.regs) bodyB) (hDone : ∀ s, s.pc = off + (1 + body.len + 1) → Inv s.regs s.keys s.stk → ¬(s.regs iReg < s.regs
    bndReg) → Post s) (hZero : ∀ regs keys stk, Inv regs keys stk → meas regs = 0 → ¬(regs iReg < regs bndReg)) : ∀
    (maxIters : Nat) (s : SCState), s.pc = off → Inv s.regs s.keys s.stk → meas s.regs ≤ maxIters → SCReachesBounded M
    x s (fun s' => s'.pc = off + (1 + body.len + 1) ∧ Post s') (maxIters * (bodyB + 2) + 1) := by
  obtain ⟨h0, _, hback⟩ := scFits_while_parts (.whileLt iReg bndReg)
    (fun nB nE => .det (.branchLt iReg bndReg nB nE)) body rfl rfl hFits
  have hlen : (SCBlock.whileLt iReg bndReg body).len = 1 + body.len + 1 := rfl
  have hlt0 : off < M.prog.length := by rw [hlen] at hExit; omega
  have hlt1 : off + 1 < M.prog.length := by rw [hlen] at hExit; omega
  have hltE2 : off + (1 + (body.len + 1)) < M.prog.length := by rw [hlen] at hExit; omega
  intro maxIters; induction maxIters with
  | zero =>
      intro s hpc hinv hrem; have hn := hZero _ _ _ hinv (by omega)
      have hs : scStep M.prog M.numRegs (lsRegBound M.spaceExp x.length) (M.memCap x.length) (M.stkCap x.length) x s =
          { s with pc := off + (1 + body.len + 1) } := by
        dsimp only [scStep]; rw [hpc, h0]; dsimp only [lsExecInstr]; simp [hn, hltE2, Nat.add_assoc]
      exact scReaches_mono (scReaches_step hs (Post := fun s' => s'.pc = off + (1 + body.len + 1) ∧ Post s')
        ⟨rfl, hDone _ rfl hinv hn⟩) (by simp) fun _ h => h
  | succ maxIters ih =>
      intro s hpc hinv hrem; by_cases hlt : s.regs iReg < s.regs bndReg
      · have hs : scStep M.prog M.numRegs (lsRegBound M.spaceExp x.length) (M.memCap x.length) (M.stkCap x.length) x s =
            { s with pc := off + 1 } := by
          dsimp only [scStep]; rw [hpc, h0]; dsimp only [lsExecInstr]; simp [hlt, hlt1]
        have hb := scReaches_seq (scReaches_step hs rfl) (fun s1 h1 => by subst h1; exact hStep _ rfl hinv hlt)
        have hb2 := scReaches_seq hb fun s' ⟨hpc', hinv', hdec⟩ => scReaches_step (scStep_jump (hpc' ▸ hback) hlt0)
          (Post := fun s'' => s''.pc = off ∧ Inv s''.regs s''.keys s''.stk ∧ meas s''.regs < meas s.regs)
          ⟨rfl, hinv', hdec⟩
        exact scReaches_mono (scReaches_seq hb2 fun s'' ⟨hpc'', hinv'', hdec''⟩ => ih s'' hpc'' hinv'' (by omega))
          (by ring_nf; omega) fun _ h => h
      · have hs : scStep M.prog M.numRegs (lsRegBound M.spaceExp x.length) (M.memCap x.length) (M.stkCap x.length) x s =
            { s with pc := off + (1 + body.len + 1) } := by
          dsimp only [scStep]; rw [hpc, h0]; dsimp only [lsExecInstr]; simp [hlt, hltE2, Nat.add_assoc]
        exact scReaches_mono (scReaches_step hs (Post := fun s' => s'.pc = off + (1 + body.len + 1) ∧ Post s')
          ⟨rfl, hDone _ rfl hinv hlt⟩) (by omega) fun _ h => h
private theorem scFindGoodKeyStep_spec (M : RLMachine) (hM : M.WellFormed) (S : SCMachine) (hRegs : S.numRegs =
    M.numRegs + 48) (hExp : S.spaceExp = nisanSpaceExp M) (x : Word) {off k rBits lvl : Nat} (hFits : SCFits S.prog
    off (scFindGoodKeyStep M)) (hExit : off + (scFindGoodKeyStep M).len < S.prog.length) (s : SCState) (hpc : s.pc =
    off) (hInit : NisanInitOut M S x.length k rBits s.regs) (hlvl : lvl < k) (hEvalLvl : s.regs rEvalLvl = lvl) (hKeys
    : s.keys.length = lvl ∧ ∀ j < lvl, s.keys.getD j 0 = (findGoodToeplitzHash rBits (evalHashTree rBits (rlStep1 M hM
    x) (nisanKeyList rBits (6 * 2 ^ k) (rlStep1 M hM x) j)) (6 * 2 ^ k)).val) (hStk : s.stk = []) : SCReachesBounded S
    x s (fun s' => s'.pc = off + (scFindGoodKeyStep M).len ∧ s'.regs rEvalLvl = lvl + 1 ∧ s'.keys = s.keys ++
    [(findGoodToeplitzHash rBits (evalHashTree rBits (rlStep1 M hM x) (nisanKeyList rBits (6 * 2 ^ k) (rlStep1 M hM x)
    lvl)) (6 * 2 ^ k)).val] ∧ (∀ j0 < 48, j0 ≤ rBoldPow → s'.regs j0 = s.regs j0) ∧ s'.stk = []) ((2 ^ rBits) ^ 3 *
    (scIsGoodKeyBound M x.length k rBits + 5) + 5) := by
  obtain ⟨hD_pos, h2k_lt_D, hk_lt_D, _, hD3_ltB, _⟩ := nisan_init_bounds_B M hM S hExp hInit
  have hD_ltB : 2 ^ rBits < lsRegBound S.spaceExp x.length :=
    lt_of_le_of_lt (Nat.le_self_pow (by decide : 3 ≠ 0) (2 ^ rBits)) hD3_ltB
  have h1_lt_D : 1 < 2 ^ rBits := by
    have := M.configCount_pos hM x.length; have hk := Nat.pow_pos (a := 2) (n := k) (by decide)
    have := Nat.pow_pos (a := M.configCount x.length) (n := 4) (by omega); nlinarith [hInit.d_ge]
  have hk_lt : ∀ r0, r0 < 48 → r0 < S.numRegs := fun _ h => Nat.lt_of_lt_of_le h (by omega)
  let keyFn : Nat → Nat := fun j => (findGoodToeplitzHash rBits (evalHashTree rBits (rlStep1 M hM x)
    (nisanKeyList rBits (6 * 2 ^ k) (rlStep1 M hM x) j)) (6 * 2 ^ k)).val
  have hKeyB : ∀ j, keyFn j < (2 ^ rBits) ^ 3 := fun j => by
    dsimp only [keyFn]
    have hlt := findGoodToeplitzHash_val_lt rBits (evalHashTree rBits (rlStep1 M hM x)
      (nisanKeyList rBits (6 * 2 ^ k) (rlStep1 M hM x) j)) (6 * 2 ^ k)
    rw [show (2 ^ rBits) ^ 3 = 2 ^ (3 * rBits) by rw [← Nat.pow_mul, Nat.mul_comm 3 rBits]]; exact hlt
  have heqF : evalHashTree rBits (rlStep1 M hM x) (nisanKeyList rBits (6 * 2 ^ k) (rlStep1 M hM x) lvl) =
      evalFLevel rBits (rlStep1 M hM x) keyFn lvl :=
    evalHashTree_nisanKeyList_eq_evalFLevel rBits (6 * 2 ^ k) (rlStep1 M hM x) lvl
  let f := evalFLevel rBits (rlStep1 M hM x) keyFn lvl; let p : Fin (2 ^ (3 * rBits)) → Bool := fun cand =>
    isGoodHash f (6 * 2 ^ k) ((toeplitzPairwiseIndep rBits).eval cand)
  have hex : ∃ k0 : Fin (2 ^ (3 * rBits)), p k0 = true := by
    have hD_q : 2 * (M.configCount x.length : ℚ) ^ 4 ≤ ((2 ^ rBits : Nat) : ℚ) * ((1 : ℚ) / ((6 * 2 ^ k : Nat) : ℚ))
      ^ 2 := by
      have hnat_q : 2 * (M.configCount x.length : ℚ) ^ 4 * ((6 * 2 ^ k : Nat) : ℚ) ^ 2 ≤ ((2 ^ rBits : Nat) : ℚ) :=
        (by exact_mod_cast hInit.d_ge)
      have hd0 : ((6 * 2 ^ k : Nat) : ℚ) ≠ 0 := by positivity
      rw [div_pow, one_pow, mul_div_assoc', le_div_iff₀ (by positivity)]; simpa [mul_assoc] using hnat_q
    obtain ⟨k0, _, hk0⟩ := exists_good_nisan_hash (toeplitzPairwiseIndep rBits) (M.configCount_pos hM x.length)
      (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide)) f ((1 : ℚ) / ((6 * 2 ^ k : Nat) : ℚ)) (by positivity) hD_q
    exact ⟨k0, (isGoodHash_iff_rowL1Norm_le (Nat.pow_pos (by decide)) f
      (Nat.mul_pos (by decide) (Nat.pow_pos (by decide))) _).mpr hk0⟩
  have hfirst := find?_finRange_first (Nat.pow_pos (a := 2) (n := 3 * rBits) (by decide)) p hex
  let kStar : Fin (2 ^ (3 * rBits)) := findGoodToeplitzHash rBits f (6 * 2 ^ k)
  have hkStar_eq : kStar.val = keyFn lvl := by dsimp only [kStar, keyFn]; rw [heqF]
  have hkStar_lt : kStar.val < (2 ^ rBits) ^ 3 := (by
    rw [show (2 ^ rBits) ^ 3 = 2 ^ (3 * rBits) by rw [←
    Nat.pow_mul, Nat.mul_comm 3 rBits]]; exact kStar.isLt)
  have hpStar : isGoodHash f (6 * 2 ^ k)
      (fun xi => ⟨toeplitzHashNat rBits kStar.val xi.val, toeplitzHashNat_lt rBits kStar.val xi.val⟩) = true :=
    hfirst.1
  have hpPrev : ∀ c (hc : c < kStar.val), isGoodHash f (6 * 2 ^ k)
      (fun xi => ⟨toeplitzHashNat rBits c xi.val, toeplitzHashNat_lt rBits c xi.val⟩) = false :=
    fun c hc => hfirst.2 c hc
  rw [scFindGoodKeyStep_len] at hExit ⊢; dsimp only [scFindGoodKeyStep, scSeqList] at hFits
  obtain ⟨hf1, hf2345⟩ := scFits_seq hFits; rw [scDet_len] at hf2345
  obtain ⟨hf2, hf345⟩ := scFits_seq hf2345; rw [scDet_len] at hf345; obtain ⟨hf3, hf45⟩ := scFits_seq hf345
  have hWlen : (SCBlock.whileLt rIsGood rOne (scFindOneGoodBody M)).len = 1 + (scFindOneGoodBody M).len + 1 := rfl
  have hBlen := scFindOneGoodBody_len M; rw [hWlen, hBlen] at hf45; obtain ⟨hf4, hf5⟩ := scFits_seq hf45
  have ha1 := scReaches_detSetConst hf1 (by omega) s hpc (hk_lt _ (by decide)) (lt_trans hD_pos hD_ltB)
  have ha2 : SCReachesBounded S x s (fun s2 => s2.pc = off + 2 ∧ s2.regs rCand = 0 ∧ s2.regs rIsGood = 0 ∧ (∀ j0 < 48,
    j0 ≤ rBoldPow ∨ j0 = rEvalLvl → s2.regs j0 = s.regs j0) ∧ s2.keys = s.keys ∧ s2.stk = []) 2 :=
    scReaches_seq ha1 fun s1 ⟨hp1, hC1, hne1, hk1, hs1⟩ =>
      scReaches_mono (scReaches_detSetConst hf2 (by omega) s1 hp1 (hk_lt _ (by decide)) (lt_trans hD_pos hD_ltB))
        le_rfl fun s2 ⟨hp2, hG2, hne2, hk2, hs2⟩ =>
        ⟨by omega, by rw [hne2 _ (by decide), hC1], hG2, fun j0 _ hc => by
          have hne : j0 ≠ rIsGood ∧ j0 ≠ rCand := (by
            rcases hc with h | h <;> [exact ⟨lt_ne h (by decide), lt_ne h (by decide)⟩; (rw [h]; decide)])
          rw [hne2 _ hne.1, hne1 _ hne.2], hk2.trans hk1, hs2.trans (hs1.trans hStk)⟩
  let Inv : (Nat → Nat) → List Nat → List (Nat × Nat) → Prop := fun regs keys stk =>
    regs rIsGood ≤ 1 ∧ regs rCand ≤ kStar.val ∧ (regs rIsGood = 1 → regs rCand = kStar.val) ∧
    (∀ j0 < 48, j0 ≤ rBoldPow ∨ j0 = rEvalLvl → regs j0 = s.regs j0) ∧ keys = s.keys ∧ stk = []
  have h123 : SCReachesBounded S x s (fun s3 => s3.pc = off + 2 + (1 + (scFindOneGoodBody M).len + 1) ∧ s3.regs rCand
    = kStar.val ∧ (∀ j0 < 48, j0 ≤ rBoldPow ∨ j0 = rEvalLvl → s3.regs j0 = s.regs j0) ∧ s3.keys = s.keys ∧ s3.stk =
    []) (2 + ((kStar.val + 1) * (scIsGoodKeyBound M x.length k rBits + 5) + 1)) :=
    scReaches_seq ha2 fun s2 ⟨hp2, hC2, hG2, hoth2, hk2, hs2⟩ => by
      have hw := scReaches_whileLt_meas (M := S) (x := x) (off := off + 2) (iReg := rIsGood) (bndReg := rOne)
        (body := scFindOneGoodBody M) hf3 (by rw [hWlen, hBlen]; omega)
        (fun regs => if regs rIsGood = 0 then kStar.val + 1 - regs rCand else 0) Inv
        (fun sf => sf.regs rCand = kStar.val ∧
          (∀ j0 < 48, j0 ≤ rBoldPow ∨ j0 = rEvalLvl → sf.regs j0 = s.regs j0) ∧ sf.keys = s.keys ∧ sf.stk = [])
        (scIsGoodKeyBound M x.length k rBits + 3)
        (fun s0 hp0 ⟨hG0_le, hC0_le, _, hoth0, hk0, hst0⟩ hlt => by
          have hO0 : s0.regs rOne = 1 := by rw [hoth0 _ (by decide) (Or.inl (by decide)), hInit.one_eq]
          have hG0 : s0.regs rIsGood = 0 := by rw [hO0] at hlt; omega
          have hInit0 := nisanInitOut_of_eq M S hInit fun j hj => hoth0 j (by dsimp [rBoldPow] at hj; omega) (Or.inl hj)
          have hfB := (scFits_while_parts (.whileLt rIsGood rOne) (fun nB nE => .det (.branchLt rIsGood rOne nB nE))
            (scFindOneGoodBody M) rfl rfl hf3).2.1
          have hb := scFindOneGoodBody_spec M hM S hRegs hExp x hfB (by rw [hBlen]; omega) s0 hp0 hInit0
            (le_of_lt hlvl) (by rw [hoth0 _ (by decide) (Or.inr rfl), hEvalLvl]) hst0 keyFn hKeyB
            (fun j hj => by rw [hk0]; exact hKeys.2 j hj) rfl (lt_of_le_of_lt hC0_le hkStar_lt)
          refine scReaches_mono hb le_rfl fun sf ⟨hpf, hGf, hCf, hothf, hkf, hsf⟩ => ?_
          by_cases heq : s0.regs rCand = kStar.val
          · have hg : isGoodHash (evalFLevel rBits (rlStep1 M hM x) keyFn lvl) (6 * 2 ^ k)
                (fun xi => ⟨toeplitzHashNat rBits (s0.regs rCand) xi.val,
                  toeplitzHashNat_lt rBits (s0.regs rCand) xi.val⟩) = true := by rw [heq]; exact hpStar
            simp only [hg, ↓reduceIte] at hGf hCf; refine ⟨hpf, ⟨by omega, by omega, fun _ => hCf.trans heq,
              fun j0 hj0 hc => by rw [hothf j0 hj0 hc, hoth0 j0 hj0 hc], hkf.trans hk0, hsf⟩, ?_⟩
            rw [hGf, hG0]; simp; omega
          · have hlt_k : s0.regs rCand < kStar.val := by omega
            have hg : isGoodHash (evalFLevel rBits (rlStep1 M hM x) keyFn lvl) (6 * 2 ^ k)
                (fun xi => ⟨toeplitzHashNat rBits (s0.regs rCand) xi.val,
                  toeplitzHashNat_lt rBits (s0.regs rCand) xi.val⟩) = false := hpPrev _ hlt_k
            simp only [hg, Bool.false_eq_true, ↓reduceIte] at hGf hCf; refine ⟨hpf, ⟨by omega, by omega,
              fun _ => by omega, fun j0 hj0 hc => by rw [hothf j0 hj0 hc, hoth0 j0 hj0 hc], hkf.trans hk0, hsf⟩, ?_⟩
            rw [hGf, hG0, hCf]; simp; omega)
        (fun sf _ ⟨_, _, hDone, hothf, hkf, hsf⟩ hn => by
          have hOf : sf.regs rOne = 1 := by rw [hothf _ (by decide) (Or.inl (by decide)), hInit.one_eq]
          exact ⟨hDone (by rw [hOf] at hn; omega), hothf, hkf, hsf⟩)
        (fun regs _ _ ⟨_, _, _, hoth, _, _⟩ hzero => by
          have hO : regs rOne = 1 := by rw [hoth _ (by decide) (Or.inl (by decide)), hInit.one_eq]
          have hG1 : regs rIsGood = 1 := by
            by_contra hn; have h0 : regs rIsGood = 0 := by omega
            simp only [h0, ↓reduceIte] at hzero; omega
          rw [hG1, hO]; omega)
        (kStar.val + 1) s2 hp2 ⟨by omega, by omega, fun _ => by omega, hoth2, hk2, hs2⟩ (by rw [hG2, hC2]; simp)
      exact scReaches_mono hw le_rfl fun _ h => h
  let off4 := off + 2 + (1 + (scFindOneGoodBody M).len + 1)
  have hk_add_lt : lvl + 1 < lsRegBound S.spaceExp x.length :=
    lt_of_le_of_lt (by omega : lvl + 1 ≤ k) (lt_trans hk_lt_D hD_ltB)
  have h4 := scReaches_seq (R := fun s' => s'.pc = off4 + 1 + 1 ∧ s'.regs rEvalLvl = lvl + 1 ∧
      s'.keys = s.keys ++ [keyFn lvl] ∧ (∀ j0 < 48, j0 ≤ rBoldPow → s'.regs j0 = s.regs j0) ∧ s'.stk = [])
    h123 fun s3 ⟨hp3, hC3, hoth3, hk3, hs3⟩ => by
    have hcap : s3.keys.length < S.memCap x.length := by rw [hk3, hKeys.1]; exact lt_trans hlvl hInit.k_lt_memCap
    have hp4 := scReaches_keyPushAtom (M := S) (x := x) hf4 (by change off4 + 1 < S.prog.length; dsimp [off4]; omega)
      s3 hp3 hcap
    exact scReaches_seq hp4 fun s4 hs4 => by
      rw [hs4]; have hinc := scReaches_detInc hf5 (by change off4 + 1 + 1 < S.prog.length; dsimp [off4]; omega)
        { s3 with pc := off4 + 1, keys := s3.keys ++ [s3.regs rCand % lsRegBound S.spaceExp x.length] }
        (by dsimp [SCBlock.len]; omega) (hk_lt _ (by decide))
        (by rw [hoth3 _ (by decide) (Or.inr rfl), hEvalLvl]; exact hk_add_lt)
      exact scReaches_mono hinc le_rfl fun sf ⟨hpf, hLf, hnef, hkf, hsf⟩ =>
        ⟨hpf, by rw [hLf, hoth3 _ (by decide) (Or.inr rfl), hEvalLvl], by
          have hk_mod : keyFn lvl % lsRegBound S.spaceExp x.length = keyFn lvl :=
            Nat.mod_eq_of_lt (by rw [← hkStar_eq]; exact lt_trans hkStar_lt hD3_ltB)
          rw [hkf, hk3, hC3, hkStar_eq, hk_mod], fun j0 _ hc => by
            rw [hnef _ (by dsimp [rBoldPow, rEvalLvl] at hc ⊢; omega), hoth3 j0 (by omega) (Or.inl hc)], hsf.trans hs3⟩
  have hbd : 2 + ((kStar.val + 1) * (scIsGoodKeyBound M x.length k rBits + 5) + 1) + (1 + 1) ≤
      (2 ^ rBits) ^ 3 * (scIsGoodKeyBound M x.length k rBits + 5) + 5 := by
    have := Nat.mul_le_mul_right (scIsGoodKeyBound M x.length k rBits + 5)
      (by omega : kStar.val + 1 ≤ (2 ^ rBits) ^ 3)
    omega
  exact scReaches_mono h4 hbd fun sf ⟨hpf, hLf, hkf, hothf, hsf⟩ =>
    ⟨by dsimp only [off4] at hpf; omega, hLf, hkf, hothf, hsf⟩
private def scFindGoodKeysBound (M : RLMachine) (n k rBits : Nat) : Nat :=
  k * ((2 ^ rBits) ^ 3 * (scIsGoodKeyBound M n k rBits + 5) + 7) + 2
private theorem scFindGoodKeys_spec (M : RLMachine) (hM : M.WellFormed) (S : SCMachine) (hRegs : S.numRegs = M.numRegs
    + 48) (hExp : S.spaceExp = nisanSpaceExp M) (x : Word) {off k rBits : Nat} (hFits : SCFits S.prog off
    (scFindGoodKeys M)) (hExit : off + (scFindGoodKeys M).len < S.prog.length) (s : SCState) (hpc : s.pc = off) (hInit
    : NisanInitOut M S x.length k rBits s.regs) (hKeys0 : s.keys = []) (hStk0 : s.stk = []) : SCReachesBounded S x s
    (fun s' => s'.pc = off + (scFindGoodKeys M).len ∧ s'.regs rEvalLvl = k ∧ s'.keys.length = k ∧ (∀ j < k,
    s'.keys.getD j 0 = (findGoodToeplitzHash rBits (evalHashTree rBits (rlStep1 M hM x) (nisanKeyList rBits (6 * 2 ^
    k) (rlStep1 M hM x) j)) (6 * 2 ^ k)).val) ∧ (∀ j0 < 48, j0 ≤ rBoldPow → s'.regs j0 = s.regs j0) ∧ s'.stk = [])
    (scFindGoodKeysBound M x.length k rBits) := by
  have hk_lt : ∀ r0, r0 < 48 → r0 < S.numRegs := fun _ h => Nat.lt_of_lt_of_le h (by omega)
  have hB_pos : 0 < lsRegBound S.spaceExp x.length :=
    lt_trans zero_lt_one (by rw [hExp]; exact (nisan_word_bounds M hM x.length).2.2.2.2.2.2.2.2.2)
  have hlen : (scFindGoodKeys M).len = 1 + (1 + (scFindGoodKeyStep M).len + 1) := rfl
  have hWlen : (SCBlock.whileLt rEvalLvl rK (scFindGoodKeyStep M)).len = 1 + (scFindGoodKeyStep M).len + 1 := rfl
  rw [hlen] at hExit
  obtain ⟨hf1, hfW⟩ := scFits_seq (hFits : SCFits S.prog off
    (.seq (scDet (.setConst rEvalLvl 0)) (.whileLt rEvalLvl rK (scFindGoodKeyStep M))))
  have ha1 := scReaches_detSetConst hf1 (by omega) s hpc (hk_lt _ (by decide)) hB_pos
  let keyFn : Nat → Nat := fun j => (findGoodToeplitzHash rBits (evalHashTree rBits (rlStep1 M hM x)
    (nisanKeyList rBits (6 * 2 ^ k) (rlStep1 M hM x) j)) (6 * 2 ^ k)).val
  let Inv : (Nat → Nat) → List Nat → List (Nat × Nat) → Prop := fun regs keys stk =>
    ∃ lvl ≤ k, regs rEvalLvl = lvl ∧ keys.length = lvl ∧ (∀ j < lvl, keys.getD j 0 = keyFn j) ∧
      (∀ j0 < 48, j0 ≤ rBoldPow → regs j0 = s.regs j0) ∧ stk = []
  have hStepExit : off + 1 + 1 + (scFindGoodKeyStep M).len < S.prog.length := by omega
  have h2 := scReaches_seq (R := fun s' => s'.pc = off + (1 + (1 + (scFindGoodKeyStep M).len + 1)) ∧
      s'.regs rEvalLvl = k ∧ s'.keys.length = k ∧ (∀ j < k, s'.keys.getD j 0 = keyFn j) ∧
      (∀ j0 < 48, j0 ≤ rBoldPow → s'.regs j0 = s.regs j0) ∧ s'.stk = []) ha1 fun s1 ⟨hp1, hL1, hne1, hk1, hs1⟩ => by
    have hw := scReaches_whileLt (M := S) (x := x) (off := off + 1) (iReg := rEvalLvl) (bndReg := rK)
      (body := scFindGoodKeyStep M) hfW (by rw [hWlen]; omega) Inv
      (fun sf => sf.regs rEvalLvl = k ∧ sf.keys.length = k ∧ (∀ j < k, sf.keys.getD j 0 = keyFn j) ∧
        (∀ j0 < 48, j0 ≤ rBoldPow → sf.regs j0 = s.regs j0) ∧ sf.stk = [])
      ((2 ^ rBits) ^ 3 * (scIsGoodKeyBound M x.length k rBits + 5) + 5)
      (fun s0 hp0 ⟨lvl, hle, hL0, hkl, hkd, hoth0, hst0⟩ hlt => by
        have hK0 : s0.regs rK = k := by rw [hoth0 _ (by decide) (by decide), hInit.k_eq]
        have hlvl : lvl < k := by rw [hL0, hK0] at hlt; exact hlt
        have hInit0 := nisanInitOut_of_eq M S hInit fun j hj => hoth0 j (by dsimp [rBoldPow] at hj; omega) hj
        refine scReaches_mono (scFindGoodKeyStep_spec M hM S hRegs hExp x
            (scFits_while_parts (.whileLt rEvalLvl rK) (fun nB nE => .det (.branchLt rEvalLvl rK nB nE))
              (scFindGoodKeyStep M) rfl rfl hfW).2.1 hStepExit s0 (by rw [hp0]; rfl) hInit0 hlvl hL0 ⟨hkl, hkd⟩ hst0)
          le_rfl fun sf ⟨hpf, hLf, hkf, hothf, hsf⟩ => ?_
        have hKf : sf.regs rK = k := by rw [hothf _ (by decide) (by decide), hoth0 _ (by decide) (by decide),
          hInit.k_eq]
        refine ⟨by dsimp only [SCBlock.len, scDet] at hpf; omega,
          ⟨lvl + 1, hlvl, hLf, by rw [hkf, List.length_append, hkl]; rfl,
            fun j hj => ?_, fun j0 hj0 hc => by rw [hothf j0 hj0 hc, hoth0 j0 hj0 hc], hsf⟩,
          by rw [hKf, hK0, hLf, hL0]; omega⟩
        rw [hkf]
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hjl | rfl
        · rw [List.getD_append _ _ _ _ (by rw [hkl]; exact hjl)]; exact hkd j hjl
        · rw [List.getD_append_right _ _ _ _ (by rw [hkl]), hkl, Nat.sub_self]; rfl)
      (fun sf _ ⟨lvl, hle, hL, hkl, hkd, hothf, hstf⟩ hn => by
        have hKf : sf.regs rK = k := by rw [hothf _ (by decide) (by decide), hInit.k_eq]
        have heq : lvl = k := by rw [hL, hKf] at hn; omega
        subst heq; exact ⟨hL, hkl, hkd, hothf, hstf⟩)
      k s1 hp1 ⟨0, Nat.zero_le _, hL1, by rw [hk1, hKeys0]; rfl, fun _ h => absurd h (Nat.not_lt_zero _),
        fun j0 _ hc => hne1 j0 (by dsimp [rBoldPow, rEvalLvl] at hc ⊢; omega), hs1.trans hStk0⟩
      (by rw [hne1 _ (by decide), hInit.k_eq, hL1]; omega)
    exact scReaches_mono hw le_rfl fun sf ⟨hpf, hex⟩ => ⟨by omega, hex⟩
  exact scReaches_mono h2 (by dsimp only [scFindGoodKeysBound]; rw [Nat.add_assoc _ 5 2]; omega) fun _ h => h
private theorem nisan_findGoodKeys_time_lt (M : RLMachine) (hM : M.WellFormed) (S : SCMachine) {n k rBits : Nat} {regs
    : Nat → Nat} (hInit : NisanInitOut M S n k rBits regs) : scFindGoodKeysBound M n k rBits < (n + 2) ^ (14 * nisanE0
    M) := by
  have hm2 : 2 ≤ n + 2 := by omega
  have he0_ge : 20 ≤ nisanE0 M := by have := hM.1; have := hM.2.1; have := hM.2.2.1; dsimp [nisanE0]; nlinarith
  have hm_pow : ∀ a b, a ≤ b → (n + 2) ^ a ≤ (n + 2) ^ b := fun _ _ h => Nat.pow_le_pow_right (by omega) h
  have hD_lt : 2 ^ rBits < (n + 2) ^ nisanE0 M := hInit.d_lt_e0
  have hD3_lt : (2 ^ rBits) ^ 3 < (n + 2) ^ (3 * nisanE0 M) := (by
    rw [Nat.mul_comm 3 _, Nat.pow_mul];
    exact Nat.pow_lt_pow_left hD_lt (by decide))
  have h2k_lt : 2 ^ k ≤ 2 ^ rBits := by
    have hk := Nat.pow_pos (a := 2) (n := k) (by decide)
    have hN4 : 1 ≤ (M.configCount n) ^ 4 := Nat.pow_pos (M.configCount_pos hM n)
    calc 2 ^ k ≤ 2 * (M.configCount n) ^ 4 * (6 * 2 ^ k) ^ 2 := by nlinarith
      _ ≤ 2 ^ rBits := hInit.d_ge
  have hk_lt : k < (n + 2) ^ nisanE0 M := lt_trans (lt_of_lt_of_le (Nat.lt_pow_self (by decide : 1 < 2)) h2k_lt) hD_lt
  have hG_lt : scIsGoodKeyBound M n k rBits < (n + 2) ^ (9 * nisanE0 M) := nisan_isGoodKey_time_lt M hM S hInit
  have hG5 : scIsGoodKeyBound M n k rBits + 5 < 2 * (n + 2) ^ (9 * nisanE0 M) := by
    have : 5 < (n + 2) ^ (9 * nisanE0 M) := lt_of_lt_of_le (by decide : 5 < 2 ^ 20)
      (le_trans (Nat.pow_le_pow_left hm2 20) (hm_pow 20 _ (by omega)))
    linarith
  have h2p : ∀ e, 2 * (n + 2) ^ e ≤ (n + 2) ^ (e + 1) := fun e =>
    le_trans (Nat.mul_le_mul_right _ hm2) (by rw [← Nat.pow_succ'])
  have hStep : (2 ^ rBits) ^ 3 * (scIsGoodKeyBound M n k rBits + 5) + 7 < (n + 2) ^ (12 * nisanE0 M + 2) := by
    have hmul := Nat.mul_lt_mul_of_lt_of_lt hD3_lt hG5
    have h2' : (n + 2) ^ (3 * nisanE0 M) * (2 * (n + 2) ^ (9 * nisanE0 M)) ≤ (n + 2) ^ (12 * nisanE0 M + 1) :=
      le_trans (Nat.mul_le_mul_left _ (h2p _)) (by rw [← Nat.pow_add]; exact hm_pow _ _ (by omega))
    have h7 : 7 < (n + 2) ^ (12 * nisanE0 M + 1) := lt_of_lt_of_le (by decide : 7 < 2 ^ 3)
      (le_trans (Nat.pow_le_pow_left hm2 3) (hm_pow 3 _ (by omega)))
    have := h2p (12 * nisanE0 M + 1); linarith
  dsimp only [scFindGoodKeysBound]; have hmul : k * ((2 ^ rBits) ^ 3 * (scIsGoodKeyBound M n k rBits + 5) + 7) <
      (n + 2) ^ nisanE0 M * (n + 2) ^ (12 * nisanE0 M + 2) := Nat.mul_lt_mul_of_lt_of_lt hk_lt hStep
  rw [← Nat.pow_add, show nisanE0 M + (12 * nisanE0 M + 2) = 13 * nisanE0 M + 2 by omega] at hmul
  have h3 : 2 < (n + 2) ^ (13 * nisanE0 M + 2) := lt_of_lt_of_le (by decide : 2 < 2 ^ 2)
    (le_trans (Nat.pow_le_pow_left hm2 2) (hm_pow 2 _ (by omega)))
  have := h2p (13 * nisanE0 M + 2); exact lt_of_lt_of_le (by linarith) (hm_pow (13 * nisanE0 M + 3) (14 * nisanE0 M)
    (by omega))
private def scAcceptArm (M : RLMachine) (i : Nat) : SCBlock := match M.prog[i]? with
  | some (.det (.halt true)) => scDet (.inc rSqCnt)
  | _ => scSkip
private theorem scAcceptArm_len (M : RLMachine) (i : Nat) : (scAcceptArm M i).len = 1 := by
  dsimp only [scAcceptArm]
  rcases M.prog[i]? with _ | _ | _ <;> first | rfl | (cases ‹_› with | halt b => cases b <;> rfl | _ => rfl)
private theorem scBlock_valid_acceptArm (M : RLMachine) {r : Nat} (hr : 48 ≤ r) : ∀ i o l, o + (scAcceptArm M i).len <
    l → (scAcceptArm M i).Valid r o l := by
  intro i o l ho; rw [scAcceptArm_len] at ho; have hr0 : ∀ x0, x0 < 48 → x0 < r := fun _ hx => Nat.lt_of_lt_of_le hx hr
  dsimp only [scAcceptArm]; cases M.prog[i]? with
  | none => exact scBlock_valid_skip (by omega) ho
  | some ri => cases ri with
      | coinBranch _ _ => exact scBlock_valid_skip (by omega) ho
      | det ins => cases ins with
          | halt b => cases b with
              | false => exact scBlock_valid_skip (by omega) ho
              | true => exact scV_inc (hr0 rSqCnt (by decide)) ho
          | _ => exact scBlock_valid_skip (by omega) ho
private def scAcceptSeedBody (M : RLMachine) : SCBlock := scSeqList
    [ scDet (.setConst rEvalU 0), scDet (.copy rEvalSeed rX), scEvalF M, scDet (.divMod rPadPC rGTmp1 rEvalU
      rBoldPow), scDispatchFrom rPadPC rPadIdx (scAcceptArm M) 0 M.prog.length, scDet (.inc rX) ]
private def scNisanTail : SCBlock := .seq (scDet (.mul rGTmp1 rTwo rSqCnt))
    (.ifLt rD rGTmp1 (scDet (fun _ => .halt true)) (scDet (fun _ => .halt false)))
private def scNisanSim (M : RLMachine) : SCBlock := scSeqList
    [ scInitParams M, scFindGoodKeys M, scDet (.copy rEvalLvl rK), scDet (.setConst rSqCnt 0), scDet (.setConst rX 0),
      .whileLt rX rD (scAcceptSeedBody M), scNisanTail ]
private def scNisanProg (M : RLMachine) : SCBlock := .seq (scNisanSim M) (scDet (fun _ => .halt false))
private theorem scBlock_valid_acceptSeedBody (M : RLMachine) (hM : M.WellFormed) {r off lim : Nat} (hr : M.numRegs +
    48 ≤ r) (hExit : off + (scAcceptSeedBody M).len < lim) : (scAcceptSeedBody M).Valid r off lim := by
  have hr0 : ∀ x0, x0 < 48 → x0 < r := fun _ hx => Nat.lt_of_lt_of_le hx (by omega)
  let bs := [scDet (.setConst rEvalU 0), scDet (.copy rEvalSeed rX), scEvalF M,
    scDet (.divMod rPadPC rGTmp1 rEvalU rBoldPow), scDispatchFrom rPadPC rPadIdx (scAcceptArm M) 0 M.prog.length,
      scDet (.inc rX)]
  refine scBlock_valid_seqList (by omega) bs off lim hExit fun b hb o l ho => ?_
  rcases ((by simpa [bs, List.mem_cons] using hb) :
      b = scDet (.setConst rEvalU 0) ∨ b = scDet (.copy rEvalSeed rX) ∨
      b = scEvalF M ∨ b = scDet (.divMod rPadPC rGTmp1 rEvalU rBoldPow) ∨
      b = scDispatchFrom rPadPC rPadIdx (scAcceptArm M) 0 M.prog.length ∨ b = scDet (.inc rX)) with
    rfl | rfl | rfl | rfl | rfl | rfl
  · exact scV_sc (hr0 rEvalU (by decide)) (by dsimp [SCBlock.len, scDet] at ho; omega)
  · exact scV_cp (hr0 rEvalSeed (by decide)) (hr0 rX (by decide)) (by dsimp [SCBlock.len, scDet] at ho; omega)
  · exact scBlock_valid_evalF M hM hr ho
  · exact scV_dm (hr0 rPadPC (by decide)) (hr0 rGTmp1 (by decide)) (hr0 rEvalU (by decide))
      (hr0 rBoldPow (by decide)) (by dsimp [SCBlock.len, scDet] at ho; omega)
  · exact scBlock_valid_dispatchFrom (by omega) (hr0 rPadPC (by decide)) (hr0 rPadIdx (by decide))
      (scAcceptArm M) (scBlock_valid_acceptArm M (by omega)) M.prog.length 0 o l ho
  · exact scV_inc (hr0 rX (by decide)) (by dsimp [SCBlock.len, scDet] at ho; omega)
private theorem scBlock_valid_nisanTail {r off lim : Nat} (hr : 48 ≤ r) (hExit : off + scNisanTail.len < lim) :
    scNisanTail.Valid r off lim := by
  have hr0 : ∀ x0, x0 < 48 → x0 < r := fun _ hx => Nat.lt_of_lt_of_le hx hr
  have hlen : scNisanTail.len = 1 + 4 := rfl
  have hif : (SCBlock.ifLt rD rGTmp1 (scDet (fun _ => .halt true)) (scDet (fun _ => .halt false))).len = 4 := rfl
  have hvH : ∀ b o' l', o' + 1 < l' → (scDet (fun _ => .halt b)).Valid r o' l' :=
    fun b _ _ _ => scBlock_valid_det (by cases b <;> simp [LSInstr.valid])
  rw [hlen] at hExit; dsimp only [scNisanTail]
  refine scBlock_valid_seq (scV_mul (hr0 rGTmp1 (by decide)) (hr0 rTwo (by decide)) (hr0 rSqCnt (by decide))
    (by omega)) ?_
  rw [scDet_len]
  exact scBlock_valid_ifLt (by omega) (hr0 rD (by decide)) (hr0 rGTmp1 (by decide)) (by rw [hif]; omega)
    (hvH true _ _ (by omega)) (hvH false _ _ (by rw [scDet_len]; omega))
private theorem scBlock_valid_nisanProg (M : RLMachine) (hM : M.WellFormed) :
    (scNisanProg M).Valid (M.numRegs + 48) 0 (scNisanProg M).len := by
  have hr : M.numRegs + 48 ≤ M.numRegs + 48 := le_rfl
  have hr0 : ∀ x0, x0 < 48 → x0 < M.numRegs + 48 := fun _ _ => by omega
  have hp : (scNisanProg M).len = (scNisanSim M).len + 1 := rfl; dsimp only [scNisanProg]
  refine scBlock_valid_seq ?_ (scBlock_valid_det (by simp [LSInstr.valid]))
  let bs := [scInitParams M, scFindGoodKeys M, scDet (.copy rEvalLvl rK),
    scDet (.setConst rSqCnt 0), scDet (.setConst rX 0), .whileLt rX rD (scAcceptSeedBody M), scNisanTail]
  have hbs_len : (scNisanSim M).len = (scSeqList bs).len := rfl
  refine scBlock_valid_seqList (by omega) bs 0 (scNisanProg M).len (by rw [hp, hbs_len]; omega) fun b hb o l ho => ?_
  rcases ((by simpa [bs, List.mem_cons] using hb) :
      b = scInitParams M ∨ b = scFindGoodKeys M ∨
      b = scDet (.copy rEvalLvl rK) ∨ b = scDet (.setConst rSqCnt 0) ∨ b = scDet (.setConst rX 0) ∨
      b = .whileLt rX rD (scAcceptSeedBody M) ∨ b = scNisanTail) with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact scBlock_valid_initParams M (by omega) ho
  · exact scBlock_valid_findGoodKeys M hM hr ho
  · exact scV_cp (hr0 rEvalLvl (by decide)) (hr0 rK (by decide)) (by dsimp [SCBlock.len, scDet] at ho; omega)
  · exact scV_sc (hr0 rSqCnt (by decide)) (by dsimp [SCBlock.len, scDet] at ho; omega)
  · exact scV_sc (hr0 rX (by decide)) (by dsimp [SCBlock.len, scDet] at ho; omega)
  · exact scBlock_valid_whileLt (by omega) (hr0 rX (by decide)) (hr0 rD (by decide)) ho
      (scBlock_valid_acceptSeedBody M hM hr (by dsimp [SCBlock.len] at ho; omega))
  · exact scBlock_valid_nisanTail (by omega) ho
private theorem scAcceptArm_spec (M : RLMachine) (_hM : M.WellFormed) (S : SCMachine) (hRegs : S.numRegs = M.numRegs +
    48) (_hExp : S.spaceExp = nisanSpaceExp M) (x : Word) {off i cnt : Nat} (hFits : SCFits S.prog off (scAcceptArm M
    i)) (hExit : off + (scAcceptArm M i).len < S.prog.length) (s : SCState) (hpc : s.pc = off) (hCnt : s.regs rSqCnt =
    cnt) (hCnt_lt : cnt + 1 < lsRegBound S.spaceExp x.length) : SCReachesBounded S x s (fun s' => s'.pc = off +
    (scAcceptArm M i).len ∧ s'.regs rSqCnt = cnt + (match M.prog[i]? with | some (.det (.halt true)) => 1 | _ => 0) ∧
    (∀ j0 < 48, j0 ≠ rSqCnt → s'.regs j0 = s.regs j0) ∧ s'.keys = s.keys ∧ s'.stk = s.stk) 1 := by
  have hk_lt : rSqCnt < S.numRegs := Nat.lt_of_lt_of_le (by decide : rSqCnt < 48) (by omega)
  have h1 := scAcceptArm_len M i; rw [h1] at hExit; dsimp only [scAcceptArm] at hFits ⊢
  have hSk : SCFits S.prog off scSkip →
      SCReachesBounded S x s (fun s' => s'.pc = off + scSkip.len ∧ s'.regs rSqCnt = cnt + 0 ∧
        (∀ j0 < 48, j0 ≠ rSqCnt → s'.regs j0 = s.regs j0) ∧ s'.keys = s.keys ∧ s'.stk = s.stk) 1 :=
    fun hf => scReaches_mono (scReaches_skip hf hExit s hpc) le_rfl fun sf hsf => by
      rw [hsf]; exact ⟨rfl, by simp [hCnt], fun _ _ _ => rfl, rfl, rfl⟩
  cases h : M.prog[i]? with
  | none => simp only [h] at hFits ⊢; exact hSk hFits
  | some ri => cases ri with
      | coinBranch _ _ => simp only [h] at hFits ⊢; exact hSk hFits
      | det ins => cases ins with
          | halt b => cases b with
              | false => simp only [h] at hFits ⊢; exact hSk hFits
              | true => simp only [h] at hFits ⊢; exact scReaches_mono (scReaches_detInc hFits hExit s hpc
                  hk_lt (by rw [hCnt]; omega)) le_rfl fun sf ⟨hpf, hCf, hnef, hkf, hsf⟩ =>
                  ⟨hpf, by rw [hCf, hCnt], fun j0 _ hj => hnef j0 hj, hkf, hsf⟩
          | _ => simp only [h] at hFits ⊢; exact hSk hFits
private theorem rlIsAccept_match_eq (M : RLMachine) (n : Nat) (u : Fin (M.configCount n)) : (match M.prog[pcOf
    (lsRegBound M.spaceExp n) M.numRegs u.val]? with | some (.det (.halt true)) => 1 | _ => 0) = if rlIsAccept M n u
    then 1 else 0 := by
  have hEq : ∀ opt : Option RLInstr, (match opt with | some (.det (.halt true)) => 1 | _ => 0) =
      if (match opt with | some (.det (.halt true)) => true | _ => false) then 1 else 0 := fun opt => by
    cases opt with
    | none => rfl
    | some ri => cases ri with
        | coinBranch _ _ => rfl
        | det ins => cases ins with | halt b => cases b <;> rfl | _ => rfl
  exact hEq _
private theorem scAcceptSeedBody_spec (M : RLMachine) (hM : M.WellFormed) (S : SCMachine) (hRegs : S.numRegs =
    M.numRegs + 48) (hExp : S.spaceExp = nisanSpaceExp M) (x : Word) {off k rBits xSeed cnt : Nat} (hFits : SCFits
    S.prog off (scAcceptSeedBody M)) (hExit : off + (scAcceptSeedBody M).len < S.prog.length) (s : SCState) (hpc :
    s.pc = off) (hInit : NisanInitOut M S x.length k rBits s.regs) (hEvalLvl : s.regs rEvalLvl = k) (_hKeysL :
    s.keys.length = k) (hKeysD : ∀ j < k, s.keys.getD j 0 = (findGoodToeplitzHash rBits (evalHashTree rBits (rlStep1 M
    hM x) (nisanKeyList rBits (6 * 2 ^ k) (rlStep1 M hM x) j)) (6 * 2 ^ k)).val) (hStk : s.stk = []) (hX : s.regs rX =
    xSeed) (hx_lt : xSeed < 2 ^ rBits) (hCnt : s.regs rSqCnt = cnt) (hCnt_le : cnt ≤ xSeed) : SCReachesBounded S x s
    (fun s' => s'.pc = off + (scAcceptSeedBody M).len ∧
      let uOut := evalHashTree rBits (rlStep1 M hM x) (nisanKeyList rBits (6 * 2 ^ k) (rlStep1 M hM x) k)
        ⟨0, M.configCount_pos hM x.length⟩ ⟨xSeed, hx_lt⟩
      s'.regs rX = xSeed + 1 ∧ s'.regs rSqCnt = cnt + (if rlIsAccept M x.length uOut then 1 else 0) ∧
      (∀ j0 < 48, j0 ≤ rBoldPow ∨ j0 = rEvalLvl → s'.regs j0 = s.regs j0) ∧
      s'.keys = s.keys ∧ s'.stk = []) (scEvalFBound M k rBits + 5 * M.prog.length + 14) := by
  obtain ⟨hD_pos, _, _, _, hD3_ltB, _⟩ := nisan_init_bounds_B M hM S hExp hInit
  have hD_ltB : 2 ^ rBits < lsRegBound S.spaceExp x.length :=
    lt_of_le_of_lt (Nat.le_self_pow (by decide : 3 ≠ 0) (2 ^ rBits)) hD3_ltB
  have hPL_B : M.prog.length < lsRegBound S.spaceExp x.length := rlProgLen_lt_B M hM S hExp x
  have hk_lt : ∀ r0, r0 < 48 → r0 < S.numRegs := fun _ h => Nat.lt_of_lt_of_le h (by omega)
  have hB_pos : 0 < lsRegBound S.spaceExp x.length := lt_trans hD_pos hD_ltB
  let keyFn : Nat → Nat := fun j => (findGoodToeplitzHash rBits (evalHashTree rBits (rlStep1 M hM x)
    (nisanKeyList rBits (6 * 2 ^ k) (rlStep1 M hM x) j)) (6 * 2 ^ k)).val
  have hKeyB : ∀ j, keyFn j < (2 ^ rBits) ^ 3 := fun j => by
    dsimp only [keyFn]; rw [show (2 ^ rBits) ^ 3 = 2 ^ (3 * rBits) by rw [← Nat.pow_mul, Nat.mul_comm 3 rBits]]
    exact findGoodToeplitzHash_val_lt _ _ _
  let uOut : Fin (M.configCount x.length) := evalHashTree rBits (rlStep1 M hM x)
    (nisanKeyList rBits (6 * 2 ^ k) (rlStep1 M hM x) k) ⟨0, M.configCount_pos hM x.length⟩ ⟨xSeed, hx_lt⟩
  have huOut_eq : uOut = evalFLevel rBits (rlStep1 M hM x) keyFn k
      ⟨0, M.configCount_pos hM x.length⟩ ⟨xSeed, hx_lt⟩ := by
    dsimp only [uOut]; rw [evalHashTree_nisanKeyList_eq_evalFLevel rBits (6 * 2 ^ k) (rlStep1 M hM x) k]
  let acceptAdd := match M.prog[pcOf (lsRegBound M.spaceExp x.length) M.numRegs uOut.val]? with
    | some (.det (.halt true)) => 1 | _ => 0
  have hAdd_eq : acceptAdd = (if rlIsAccept M x.length uOut then 1 else 0) := rlIsAccept_match_eq M x.length uOut
  let bs := [scDet (.setConst rEvalU 0), scDet (.copy rEvalSeed rX), scEvalF M, scDet (.divMod rPadPC rGTmp1 rEvalU
    rBoldPow), scDispatchFrom rPadPC rPadIdx (scAcceptArm M) 0 M.prog.length, scDet (.inc rX)]
  let oth : (Nat → Nat) → Prop := fun regs => ∀ j0 < 48, j0 ≤ rBoldPow ∨ j0 = rEvalLvl → regs j0 = s.regs j0
  let P : Nat → (Nat → Nat) → List Nat → List (Nat × Nat) → Prop
    | 0, r, k, t => oth r ∧ r rX = xSeed ∧ r rSqCnt = cnt ∧ k = s.keys ∧ t = []
    | 1, r, k, t => oth r ∧ r rEvalU = 0 ∧ r rX = xSeed ∧ r rSqCnt = cnt ∧ k = s.keys ∧ t = []
    | 2, r, k, t => oth r ∧ r rEvalU = 0 ∧ r rEvalSeed = xSeed ∧ r rX = xSeed ∧ r rSqCnt = cnt ∧ k = s.keys ∧ t = []
    | 3, r, k, t => oth r ∧ r rEvalU = uOut.val ∧ r rX = xSeed ∧ r rSqCnt = cnt ∧ k = s.keys ∧ t = []
    | 4, r, k, t => oth r ∧ r rPadPC = pcOf (lsRegBound M.spaceExp x.length) M.numRegs uOut.val ∧ r rX = xSeed ∧
        r rSqCnt = cnt ∧ k = s.keys ∧ t = []
    | 5, r, k, t => oth r ∧ r rX = xSeed ∧ r rSqCnt = cnt + acceptAdd ∧ k = s.keys ∧ t = []
    | _ + 6, r, k, t => oth r ∧ r rX = xSeed + 1 ∧ r rSqCnt = cnt + acceptAdd ∧ k = s.keys ∧ t = []
  let bList : List Nat := [1, 1, scEvalFBound M k rBits + 2, 1, M.prog.length * 5 + 1, 1]
  have hStep : ∀ stp (hstp : stp < bs.length) b (hb : bs[stp] = b) offB,
      SCFits S.prog offB b → offB + b.len < S.prog.length → ∀ sB, P stp sB.regs sB.keys sB.stk → sB.pc = offB →
      SCReachesBounded S x sB (fun sf => sf.pc = offB + b.len ∧ P (stp + 1) sf.regs sf.keys sf.stk)
        (bList.getD stp 0) := by
    intro stp hstp b hb offB hfb hExb sB hP hpB; rcases stp with _ | _ | _ | _ | _ | _ | stp
    · subst hb; rcases hP with ⟨hothB, hXB, hCB, hkB, hsB⟩
      exact scReaches_mono (scReaches_detSetConst hfb hExb sB hpB (hk_lt _ (by decide)) hB_pos) le_rfl
        fun sf ⟨hpf, hUf, hnef, hkf, hsf⟩ => ⟨hpf, fun j0 hj0 hc => by rw [hnef _ (hc1_ne hc (by decide) (by
          decide)), hothB j0 hj0 hc], hUf, by rw [hnef _ (by decide), hXB], by rw [hnef _ (by decide), hCB],
          hkf.trans hkB, hsf.trans hsB⟩
    · subst hb; rcases hP with ⟨hothB, hUB, hXB, hCB, hkB, hsB⟩
      exact scReaches_mono (scReaches_detCopy hfb hExb sB hpB (hk_lt _ (by decide))
        (by rw [hXB]; exact lt_trans hx_lt hD_ltB)) le_rfl fun sf ⟨hpf, hSf, hnef, hkf, hsf⟩ =>
        ⟨hpf, fun j0 hj0 hc => by rw [hnef _ (hc1_ne hc (by decide) (by decide)), hothB j0 hj0 hc],
          by rw [hnef _ (by decide), hUB], by rw [hSf, hXB], by rw [hnef _ (by decide), hXB],
          by rw [hnef _ (by decide), hCB], hkf.trans hkB, hsf.trans hsB⟩
    · subst hb; rcases hP with ⟨hothB, hUB, hSB, hXB, hCB, hkB, hsB⟩
      have hE := scEvalF_spec M hM S hRegs hExp x hfb hExb sB hpB
        (nisanInitOut_of_eq M S hInit fun j hj => hothB j (by dsimp [rBoldPow] at hj; omega) (Or.inl hj)) le_rfl hx_lt
        ⟨0, M.configCount_pos hM x.length⟩ hUB (by rw [hothB _ (by decide) (Or.inr rfl), hEvalLvl]) hSB hsB keyFn
        hKeyB (fun j hj => by rw [hkB]; exact hKeysD j hj)
      exact scReaches_mono hE (by change scEvalFBound M k rBits ≤ scEvalFBound M k rBits + 2; omega)
        fun sf ⟨hpf, hUf, hothf, hkf, hsf⟩ => ⟨hpf, fun j0 hj0 hc => by rw [hothf j0 hj0 (by
          rcases hc with h | h;
          exact Or.inl h; exact Or.inr (Or.inl h)), hothB j0 hj0 hc], by rw [hUf, huOut_eq],
          by rw [hothf _ (by decide) (Or.inr (Or.inr (Or.inr (by decide)))), hXB],
          by rw [hothf _ (by decide) (Or.inr (Or.inr (Or.inr (by decide)))), hCB], hkf.trans hkB, hsf⟩
    · subst hb; rcases hP with ⟨hothB, hUB, hXB, hCB, hkB, hsB⟩
      have hBP : sB.regs rBoldPow = (lsRegBound M.spaceExp x.length) ^ M.numRegs := by
        rw [hothB _ (by decide) (Or.inl (by decide)), hInit.boldPow_eq]
      have hBPos : 0 < sB.regs rBoldPow := by rw [hBP]; exact Nat.pow_pos (lsRegBound_pos _ _)
      have hpc_lt : uOut.val / sB.regs rBoldPow < M.prog.length := by
        rw [hBP]; exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact uOut.isLt)
      have hrem_lt : uOut.val % sB.regs rBoldPow < lsRegBound S.spaceExp x.length := by
        have hN_le : (lsRegBound M.spaceExp x.length) ^ M.numRegs ≤ M.configCount x.length := by
          dsimp only [RLMachine.configCount, lsConfigCount]; exact Nat.le_mul_of_pos_left _ hM.1
        have hN_le_D : M.configCount x.length ≤ 2 ^ rBits := by
          have := nisan_N_mul_delta_le_D M hM S hInit; have hk := Nat.pow_pos (a := 2) (n := k) (by decide)
          exact le_trans (Nat.le_mul_of_pos_right _ (by omega)) this
        exact lt_trans (lt_of_lt_of_le (Nat.mod_lt uOut.val hBPos) (by rw [hBP]; exact hN_le))
          (lt_trans (lt_of_le_of_lt hN_le_D hInit.d_lt_e0) (by
            rw [hExp]; exact (nisan_word_bounds M hM
            x.length).2.2.2.2.2.1))
      exact scReaches_mono (scReaches_detDivMod hfb hExb sB hpB (hk_lt _ (by decide)) (hk_lt _ (by decide)) (by
        decide) hBPos (by rw [hUB]; exact lt_trans hpc_lt hPL_B) (by rw [hUB]; exact hrem_lt)) le_rfl
        fun sf ⟨hpf, hPCf, _, hnef, hkf, hsf⟩ => ⟨hpf, fun j0 hj0 hc => by rw [hnef _ (hc1_ne hc (by decide) (by
          decide)) (hc1_ne hc (by decide) (by decide)), hothB j0 hj0 hc], by rw [hPCf, hUB, hBP]; rfl,
          by rw [hnef _ (by decide) (by decide), hXB], by rw [hnef _ (by decide) (by decide), hCB], hkf.trans hkB,
          hsf.trans hsB⟩
    · subst hb; rcases hP with ⟨hothB, hPCB, hXB, hCB, hkB, hsB⟩
      have hpc_u : pcOf (lsRegBound M.spaceExp x.length) M.numRegs uOut.val < M.prog.length := by
        dsimp only [pcOf]; exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact uOut.isLt)
      let Pre : (Nat → Nat) → List Nat → List (Nat × Nat) → Prop := fun regs keys stk =>
        (∀ j0 < 48, j0 ≤ rBoldPow ∨ j0 = rEvalLvl → regs j0 = s.regs j0) ∧
        regs rPadPC = pcOf (lsRegBound M.spaceExp x.length) M.numRegs uOut.val ∧
        regs rX = xSeed ∧ regs rSqCnt = cnt ∧ keys = s.keys ∧ stk = []
      let PArm : Nat → (Nat → Nat) → List Nat → List (Nat × Nat) → Prop := fun _ regs keys stk =>
        (∀ j0 < 48, j0 ≤ rBoldPow ∨ j0 = rEvalLvl → regs j0 = s.regs j0) ∧
        regs rX = xSeed ∧ regs rSqCnt = cnt + acceptAdd ∧ keys = s.keys ∧ stk = []
      have hPres : ∀ regs keys stk idx, idx < lsRegBound S.spaceExp x.length → Pre regs keys stk →
          Pre (updateReg S.numRegs (lsRegBound S.spaceExp x.length) regs rPadIdx idx) keys stk :=
        fun _ _ _ _ _ ⟨hoth0, hPC0, hX0, hC0, hk0, hst0⟩ => ⟨fun j0 hj0 hc => by rw [updateReg_ne (hc1_ne hc (by
          decide) (by decide)), hoth0 j0 hj0 hc], by rw [updateReg_ne (by decide), hPC0], by rw [updateReg_ne (by
          decide), hX0], by rw [updateReg_ne (by decide), hC0], hk0, hst0⟩
      exact scReaches_mono (scReaches_dispatchFromPre (M := S) (x := x) (hk_lt _ (by decide)) (hk_lt _ (by decide))
        (by decide) (scAcceptArm M) Pre hPres PArm 1
        (fun i o sa hfa hExa hpa hPCa ⟨hotha, hPCa0, hXa, hCa, hka, hsta⟩ => by
          have hi_eq : i = pcOf (lsRegBound M.spaceExp x.length) M.numRegs uOut.val := by rw [← hPCa, hPCa0]
          subst hi_eq; exact scReaches_mono (scAcceptArm_spec M hM S hRegs hExp x hfa hExa sa hpa hCa (by omega))
            le_rfl fun sf ⟨hpf, hCf, hnef, hkf, hsf⟩ => ⟨hpf, fun j0 hj0 hc => by rw [hnef j0 hj0 (hc1_ne hc (by
              decide) (by decide)), hotha j0 hj0 hc], by rw [hnef _ (by decide) (by decide), hXa], hCf,
              hkf.trans hka, hsf.trans hsta⟩)
        M.prog.length 0 offB sB hfb hExb hpB (Nat.zero_le _) (by rw [Nat.zero_add, hPCB]; exact hpc_u)
        (by rw [Nat.zero_add]; exact hPL_B) ⟨hothB, hPCB, hXB, hCB, hkB, hsB⟩)
        (by change M.prog.length * (1 + 4) + 1 ≤ M.prog.length * 5 + 1; omega) fun sf ⟨hpf, hex⟩ => ⟨hpf, hex⟩
    · subst hb; rcases hP with ⟨hothB, hXB, hCB, hkB, hsB⟩
      exact scReaches_mono (scReaches_detInc hfb hExb sB hpB (hk_lt _ (by decide))
        (by rw [hXB]; exact lt_of_le_of_lt (by omega : xSeed + 1 ≤ 2 ^ rBits) hD_ltB))
        le_rfl fun sf ⟨hpf, hXf, hnef, hkf, hsf⟩ =>
        ⟨hpf, fun j0 hj0 hc => by rw [hnef _ (hc1_ne hc (by decide) (by decide)), hothB j0 hj0 hc],
          by rw [hXf, hXB], by rw [hnef _ (by decide), hCB], hkf.trans hkB, hsf.trans hsB⟩
    · simp [bs] at hstp; omega
  have hseq := scReaches_seqList (M := S) (x := x) bs off P bList rfl
    hStep s (hFits : SCFits S.prog off (scSeqList bs)) hExit ⟨fun _ _ _ => rfl, hX, hCnt, rfl, hStk⟩ hpc
  exact scReaches_mono hseq (by dsimp only [bList]; simp [bs]; omega)
    fun sf ⟨hpf, hothf, hXf, hCf, hkf, hsf⟩ => ⟨hpf, hXf, by rw [hCf, hAdd_eq], hothf, hkf, hsf⟩
private theorem scNisanTail_spec (S : SCMachine) (hRegs : 48 ≤ S.numRegs) (x : Word) {off rBits cnt : Nat} (hFits :
    SCFits S.prog off scNisanTail) (hExit : off + scNisanTail.len < S.prog.length) (s : SCState) (hpc : s.pc = off)
    (hTwo : s.regs rTwo = 2) (hD : s.regs rD = 2 ^ rBits) (hCnt : s.regs rSqCnt = cnt) (hBd : 2 * cnt < lsRegBound
    S.spaceExp x.length) : SCReachesBounded S x s (fun sf => S.prog[sf.pc]? = some (.det (.halt (decide (2 ^ rBits < 2
    * cnt))))) 2 := by
  have hk_lt : ∀ r0, r0 < 48 → r0 < S.numRegs := fun _ h => Nat.lt_of_lt_of_le h hRegs
  have hlen : scNisanTail.len = 1 + (1 + 1 + 1 + 1) := rfl
  have hfP := scFits_seq (hFits : SCFits S.prog off (.seq (scDet (.mul rGTmp1 rTwo rSqCnt)) (.ifLt rD rGTmp1 (scDet
    (fun _ => .halt true)) (scDet (fun _ => .halt false)))))
  have hfIf := scFits_if_parts (.ifLt rD rGTmp1) (fun nT nE => .det (.branchLt rD rGTmp1 nT nE))
    (scDet (fun _ => .halt true)) (scDet (fun _ => .halt false)) rfl rfl hfP.2
  have h1 := scReaches_detMul hfP.1 (by rw [hlen] at hExit; omega) s hpc (hk_lt _ (by decide))
    (by rw [hTwo, hCnt]; exact hBd)
  exact scReaches_mono (scReaches_seq (R := fun sf => S.prog[sf.pc]? = some (.det (.halt (decide (2 ^ rBits < 2 *
      cnt))))) h1 fun s1 ⟨hp1, hG1, hne1, _, _⟩ => by
    have hD1 : s1.regs rD = 2 ^ rBits := by rw [hne1 _ (by decide), hD]
    have hG1' : s1.regs rGTmp1 = 2 * cnt := by rw [hG1, hTwo, hCnt]
    have hlt2 : off + 1 + 1 < S.prog.length := by rw [hlen] at hExit; omega
    have hlt4 : off + 1 + 1 + 1 + 1 < S.prog.length := by rw [hlen] at hExit; omega
    have hfIf1 : S.prog[off + 1]? = some (.det (.branchLt rD rGTmp1 (off + 1 + 1) (off + 1 + 1 + 1 + 1))) := by
      simpa only [SCBlock.len, scDet] using hfIf.1
    have hs : scStep S.prog S.numRegs (lsRegBound S.spaceExp x.length) (S.memCap x.length) (S.stkCap x.length) x s1 =
        { s1 with pc := if s1.regs rD < s1.regs rGTmp1 then off + 1 + 1 else off + 1 + 1 + 1 + 1 } := by
      dsimp only [scStep]; rw [hp1, hfIf1]; dsimp only [lsExecInstr]
      by_cases hcmp : s1.regs rD < s1.regs rGTmp1 <;> simp [hcmp, hlt2, hlt4]
    refine scReaches_step hs ?_
    have h2 : S.prog[off + 1 + 1]? = some (.det (.halt true)) := scFits_atom hfIf.2.1
    have h4 : S.prog[off + 1 + 1 + 1 + 1]? = some (.det (.halt false)) := by
      simpa only [SCBlock.len, scDet] using scFits_atom hfIf.2.2.2
    dsimp only; rw [hD1, hG1']; by_cases hcmp : 2 ^ rBits < 2 * cnt <;> simp [hcmp, h2, h4]) (by omega) fun _ h => h
private theorem nisan_evalF_time_lt (M : RLMachine) (hM : M.WellFormed) (n k rBits : Nat) (h2k : 2 ^ (k + 1) ≤ 2 ^
    rBits) (hD_lt : 2 ^ rBits < (n + 2) ^ nisanE0 M) : scEvalFBound M k rBits + 9 < (n + 2) ^ (3 * nisanE0 M + 7) :=
    by
  have hm2 : 2 ≤ n + 2 := by omega
  have he0_ge : 20 ≤ nisanE0 M := by have := hM.1; have := hM.2.1; have := hM.2.2.1; dsimp [nisanE0]; nlinarith
  have hm_pow : ∀ a b, a ≤ b → (n + 2) ^ a ≤ (n + 2) ^ b := fun _ _ h => Nat.pow_le_pow_right (by omega) h
  have h10_lt : 5 * M.numRegs + 10 * M.prog.length + 30 ≤ (n + 2) ^ nisanE0 M := by
    have hbd : 5 * M.numRegs + 10 * M.prog.length + 30 ≤ 10 * nisanE0 M := (by
      have := hM.2.1; dsimp [nisanE0];
      nlinarith)
    exact le_trans (le_trans hbd (ten_mul_le_two_pow _ (by omega))) (Nat.pow_le_pow_left hm2 _)
  have hrb_lt : rBits < 2 ^ rBits := Nat.lt_pow_self (n := rBits) (by decide : 1 < 2)
  have hrb2_lt : 15 * rBits ^ 2 + 28 * rBits < 43 * (2 ^ rBits) ^ 2 := by nlinarith
  have hd2 : (2 ^ rBits) ^ 2 < (n + 2) ^ (2 * nisanE0 M) := by
    rw [Nat.mul_comm 2 _, Nat.pow_mul]; exact Nat.pow_lt_pow_left hD_lt (by decide)
  have hbody : 5 * M.numRegs + 10 * M.prog.length + 15 * rBits ^ 2 + 28 * rBits + 30 <
      44 * (n + 2) ^ (2 * nisanE0 M) := by
    have he1 : (n + 2) ^ nisanE0 M ≤ (n + 2) ^ (2 * nisanE0 M) := hm_pow _ _ (by omega); omega
  have h44 : 44 ≤ (n + 2) ^ 6 := le_trans (by decide : 44 ≤ 2 ^ 6) (Nat.pow_le_pow_left hm2 6)
  have hA : 2 ^ (k + 1) - 1 < (n + 2) ^ nisanE0 M := lt_of_le_of_lt (Nat.sub_le _ _) (lt_of_le_of_lt h2k hD_lt)
  have hmul : (2 ^ (k + 1) - 1) * (5 * M.numRegs + 10 * M.prog.length + 15 * rBits ^ 2 + 28 * rBits + 30) <
      (n + 2) ^ nisanE0 M * (44 * (n + 2) ^ (2 * nisanE0 M)) := Nat.mul_lt_mul_of_lt_of_lt hA hbody
  have h44' : (n + 2) ^ nisanE0 M * (44 * (n + 2) ^ (2 * nisanE0 M)) ≤ (n + 2) ^ (3 * nisanE0 M + 6) := by
    calc (n + 2) ^ nisanE0 M * (44 * (n + 2) ^ (2 * nisanE0 M))
        ≤ (n + 2) ^ nisanE0 M * ((n + 2) ^ 6 * (n + 2) ^ (2 * nisanE0 M)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h44)
      _ = (n + 2) ^ (3 * nisanE0 M + 6) := by rw [← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
  have h11 : 11 ≤ (n + 2) ^ (3 * nisanE0 M + 6) := le_trans (by decide : 11 ≤ 2 ^ 6)
    (le_trans (Nat.pow_le_pow_left hm2 6) (hm_pow 6 _ (by omega)))
  have h2m : 2 * (n + 2) ^ (3 * nisanE0 M + 6) ≤ (n + 2) ^ (3 * nisanE0 M + 7) := by
    calc 2 * (n + 2) ^ (3 * nisanE0 M + 6) ≤ (n + 2) * (n + 2) ^ (3 * nisanE0 M + 6) := Nat.mul_le_mul_right _ hm2
      _ = (n + 2) ^ (3 * nisanE0 M + 7) := by rw [← Nat.pow_succ']
  dsimp only [scEvalFBound]; linarith

/-- Explicit `O(log² n)`-space, `poly(n)`-time `SCMachine` simulating any well-formed `RLMachine` `M`. -/
def nisanSCMachine (M : RLMachine) : SCMachine :=
  { numRegs := M.numRegs + 48, spaceExp := nisanSpaceExp M, memCoeff := nisanMemCoeff M, stkCoeff := nisanStkCoeff M,
    timeCoeff := 1, timeExp := nisanTimeExp M, spaceCoeff := nisanSpaceCoeff M, prog := scCompile 0 (scNisanProg M) }

/-- Every `nisanSCMachine M` is `SCMachine.WellFormed`. -/
theorem nisanSCMachine_wf {M : RLMachine} (hM : M.WellFormed) : (nisanSCMachine M).WellFormed := by
  refine ⟨by dsimp [nisanSCMachine]; rw [scCompile_length]; exact scBlock_len_pos _, by dsimp [nisanSCMachine]; omega,
    by dsimp [nisanSCMachine, nisanSpaceExp, nisanE0]; omega, le_rfl,
    by dsimp only [nisanSCMachine, nisanSpaceCoeff, nisanSpaceExp, nisanMemCoeff, nisanStkCoeff, nisanE0]
       exact Nat.mul_pos (by omega) (by omega),
    fun ins hins => ?_, fun n => ?_⟩
  · dsimp only [nisanSCMachine] at hins ⊢
    rw [scCompile_length]; exact scBlock_valid_nisanProg M hM ins hins
  · dsimp only [nisanSCMachine, SCMachine.memCap, SCMachine.stkCap, SCMachine.wordBits,
      SCMachine.spaceBound, nisanSpaceCoeff]
    set L := Nat.log2 (n + 2) + 1
    have hL : 1 ≤ L := by omega
    calc (M.numRegs + 48 + nisanMemCoeff M * L + 2 * (nisanStkCoeff M * L)) * (nisanSpaceExp M * L)
        ≤ ((M.numRegs + 48) * L + nisanMemCoeff M * L + 2 * (nisanStkCoeff M * L)) * (nisanSpaceExp M * L) :=
          Nat.mul_le_mul_right _ (by nlinarith)
      _ = (M.numRegs + 48 + nisanMemCoeff M + 2 * nisanStkCoeff M) * nisanSpaceExp M * L ^ 2 := by ring
private theorem scAcceptSeedLoop_spec (M : RLMachine) (hM : M.WellFormed) (S : SCMachine) (hRegs : S.numRegs =
    M.numRegs + 48) (hExp : S.spaceExp = nisanSpaceExp M) (x : Word) {off k rBits : Nat} (hFits : SCFits S.prog off
    (.whileLt rX rD (scAcceptSeedBody M))) (hExit : off + (SCBlock.whileLt rX rD (scAcceptSeedBody M)).len <
    S.prog.length) (s : SCState) (hpc : s.pc = off) (hInit : NisanInitOut M S x.length k rBits s.regs) (hX0 : s.regs
    rX = 0) (hC0 : s.regs rSqCnt = 0) (hEvalLvl : s.regs rEvalLvl = k) (hKeysL : s.keys.length = k) (hKeysD : ∀ j < k,
    s.keys.getD j 0 = (findGoodToeplitzHash rBits (evalHashTree rBits (rlStep1 M hM x) (nisanKeyList rBits (6 * 2 ^ k)
    (rlStep1 M hM x) j)) (6 * 2 ^ k)).val) (hStk : s.stk = []) : SCReachesBounded S x s (fun sf => sf.pc = off + (1 +
    (scAcceptSeedBody M).len + 1) ∧ sf.regs rSqCnt = nisanAcceptSeedCount rBits k (rlStep1 M hM x) ⟨0,
    M.configCount_pos hM x.length⟩ (rlIsAccept M x.length) ∧ (∀ j0 < 48, j0 ≤ rBoldPow → sf.regs j0 = s.regs j0) ∧
    sf.stk = []) (2 ^ rBits * (scEvalFBound M k rBits + 5 * M.prog.length + 16) + 1) := by
  let keyFn : Nat → Nat := fun j => (findGoodToeplitzHash rBits (evalHashTree rBits (rlStep1 M hM x)
    (nisanKeyList rBits (6 * 2 ^ k) (rlStep1 M hM x) j)) (6 * 2 ^ k)).val
  let fKeys := evalHashTree rBits (rlStep1 M hM x) (nisanKeyList rBits (6 * 2 ^ k) (rlStep1 M hM x) k)
  let cntPrefix : Nat → Nat := fun m => ((List.finRange (2 ^ rBits)).take m).foldl
    (fun cnt sd => if rlIsAccept M x.length (fKeys ⟨0, M.configCount_pos hM x.length⟩ sd) then cnt + 1 else cnt) 0
  have hCnt_succ : ∀ m (hm : m < 2 ^ rBits), cntPrefix (m + 1) =
      cntPrefix m + (if rlIsAccept M x.length (fKeys ⟨0, M.configCount_pos hM x.length⟩ ⟨m, hm⟩) then 1 else 0) := by
    intro m hm; dsimp only [cntPrefix]
    rw [finRange_take_succ (2 ^ rBits) m hm, List.foldl_append, List.foldl_cons, List.foldl_nil]
    split_ifs <;> omega
  have hCnt_le : ∀ m, cntPrefix m ≤ m := by
    intro m; induction m with
    | zero => simp [cntPrefix]
    | succ m ih =>
        by_cases hm : m < 2 ^ rBits
        · rw [hCnt_succ m hm]; split_ifs <;> omega
        · have h1 : (List.finRange (2 ^ rBits)).take (m + 1) = List.finRange (2 ^ rBits) :=
            List.take_of_length_le (by simp; omega)
          have h2 : (List.finRange (2 ^ rBits)).take m = List.finRange (2 ^ rBits) :=
            List.take_of_length_le (by simp; omega)
          dsimp only [cntPrefix] at ih ⊢; rw [h1]; rw [h2] at ih; omega
  have hCnt_full : cntPrefix (2 ^ rBits) = nisanAcceptSeedCount rBits k (rlStep1 M hM x)
      ⟨0, M.configCount_pos hM x.length⟩ (rlIsAccept M x.length) := by
    dsimp only [cntPrefix, nisanAcceptSeedCount]; rw [List.take_of_length_le (by simp)]
  have hWlen : (SCBlock.whileLt rX rD (scAcceptSeedBody M)).len = 1 + (scAcceptSeedBody M).len + 1 := rfl
  rw [hWlen] at hExit; let Inv : (Nat → Nat) → List Nat → List (Nat × Nat) → Prop := fun regs keys stk =>
    ∃ m ≤ 2 ^ rBits, regs rX = m ∧ regs rSqCnt = cntPrefix m ∧ regs rEvalLvl = k ∧
      keys.length = k ∧ (∀ j < k, keys.getD j 0 = keyFn j) ∧
      (∀ j0 < 48, j0 ≤ rBoldPow → regs j0 = s.regs j0) ∧ stk = []
  have hfB := (scFits_while_parts (.whileLt rX rD) (fun nB nE => .det (.branchLt rX rD nB nE))
    (scAcceptSeedBody M) rfl rfl hFits).2.1
  have hw := scReaches_whileLt (M := S) (x := x) (off := off) (iReg := rX) (bndReg := rD)
    (body := scAcceptSeedBody M) hFits (by rw [hWlen]; exact hExit) Inv
    (fun sf => sf.regs rSqCnt = nisanAcceptSeedCount rBits k (rlStep1 M hM x) ⟨0, M.configCount_pos hM x.length⟩
      (rlIsAccept M x.length) ∧ (∀ j0 < 48, j0 ≤ rBoldPow → sf.regs j0 = s.regs j0) ∧ sf.stk = [])
    (scEvalFBound M k rBits + 5 * M.prog.length + 14)
    (fun s0 hp0 ⟨m, hle, hX0', hC0', hL0, hkl0, hkd0, hoth0, hst0⟩ hlt => by
      have hD0 : s0.regs rD = 2 ^ rBits := by rw [hoth0 _ (by decide) (by decide), hInit.d_eq]
      have hm : m < 2 ^ rBits := by rw [hX0', hD0] at hlt; exact hlt
      have hInit0 := nisanInitOut_of_eq M S hInit fun j hj => hoth0 j (by dsimp [rBoldPow] at hj; omega) hj
      refine scReaches_mono (scAcceptSeedBody_spec M hM S hRegs hExp x hfB (by omega) s0 hp0 hInit0 hL0
          hkl0 hkd0 hst0 hX0' hm hC0' (hCnt_le m)) le_rfl fun sf ⟨hpf, hXf, hCf, hothf, hkf, hsf⟩ => ?_
      have hDf : sf.regs rD = 2 ^ rBits := by rw [hothf _ (by decide) (Or.inl (by decide)), hD0]
      refine ⟨hpf, ⟨m + 1, hm, hXf, by rw [hCf, hCnt_succ m hm],
        by rw [hothf _ (by decide) (Or.inr rfl), hL0], by rw [hkf, hkl0], fun j hj => by rw [hkf]; exact hkd0 j hj,
        fun j0 hj0 hc => by rw [hothf j0 hj0 (Or.inl hc), hoth0 j0 hj0 hc], hsf⟩,
        by rw [hDf, hD0, hXf, hX0']; omega⟩)
    (fun sf _ ⟨m, hle, hX0', hC0', _, _, _, hothf, hstf⟩ hn => by
      have hDf : sf.regs rD = 2 ^ rBits := by rw [hothf _ (by decide) (by decide), hInit.d_eq]
      have heq : m = 2 ^ rBits := by rw [hX0', hDf] at hn; omega
      subst heq; exact ⟨by rw [hC0', hCnt_full], hothf, hstf⟩)
    (2 ^ rBits) s hpc ⟨0, Nat.zero_le _, hX0, by rw [hC0]; rfl, hEvalLvl, hKeysL, hKeysD,
      fun _ _ _ => rfl, hStk⟩ (by rw [hInit.d_eq, hX0]; exact Nat.sub_le _ _)
  exact scReaches_mono hw (by rw [Nat.add_assoc _ 14 2]) fun _ h => h
private theorem scFits_eq_off {P : List SCInstr} {o₁ o₂ : Nat} {b : SCBlock}
    (h : SCFits P o₁ b) (heq : o₁ = o₂) : SCFits P o₂ b := heq ▸ h
private theorem nisanSC_decides_core (M : RLMachine) (hM : M.WellFormed) (S : SCMachine) (_hWf : S.WellFormed) (hRegs
    : S.numRegs = M.numRegs + 48) (hExp : S.spaceExp = nisanSpaceExp M) (hMem : S.memCoeff = nisanMemCoeff M) (hStk :
    S.stkCoeff = nisanStkCoeff M) (hTB : ∀ n, S.timeBound n = (n + 2) ^ nisanTimeExp M) (hProg : S.prog = scCompile 0
    (scNisanProg M)) (x : Word) : ∃ k rBits, 2 ^ (k + 1) ≤ 2 ^ rBits ∧ M.timeBound x.length ≤ 2 ^ k ∧ 2 *
    (M.configCount x.length) ^ 4 * (6 * 2 ^ k) ^ 2 ≤ 2 ^ rBits ∧ S.prog[(scRun S x (S.timeBound x.length)).pc]? = some
    (.det (.halt (nisanSCSim rBits k (rlStep1 M hM x) ⟨0, M.configCount_pos hM x.length⟩
      (rlIsAccept M x.length)))) := by
  have hFitsProg : SCFits S.prog 0 (scNisanProg M) := by rw [hProg]; exact scFits_refl (scNisanProg M)
  have hfSim : SCFits S.prog 0 (scNisanSim M) := (scFits_seq hFitsProg).1
  have hlenProg : S.prog.length = (scNisanSim M).len + 1 := by rw [hProg, scCompile_length]; rfl
  have hlenSim : (scNisanSim M).len = (scInitParams M).len + ((scFindGoodKeys M).len +
      (1 + (1 + (1 + ((1 + (scAcceptSeedBody M).len + 1) + scNisanTail.len))))) := rfl
  have hExitSim : (scInitParams M).len + ((scFindGoodKeys M).len +
      (1 + (1 + (1 + ((1 + (scAcceptSeedBody M).len + 1) + scNisanTail.len))))) < S.prog.length := by omega
  dsimp only [scNisanSim, scSeqList] at hfSim
  obtain ⟨hf0, hf1r⟩ := scFits_seq hfSim; obtain ⟨hf1, hf2r⟩ := scFits_seq hf1r
  obtain ⟨hf2, hf3r⟩ := scFits_seq hf2r; obtain ⟨hf3, hf4r⟩ := scFits_seq hf3r
  obtain ⟨hf4, hf5r⟩ := scFits_seq hf4r; obtain ⟨hf5, hf6⟩ := scFits_seq hf5r
  let o1 := (scInitParams M).len; let o2 := o1 + (scFindGoodKeys M).len; let o5 := o2 + 3
  have hWlen5 : (SCBlock.whileLt rX rD (scAcceptSeedBody M)).len = 1 + (scAcceptSeedBody M).len + 1 := rfl
  let o6 := o5 + (1 + (scAcceptSeedBody M).len + 1)
  have hf1' : SCFits S.prog o1 (scFindGoodKeys M) := scFits_eq_off hf1 (by dsimp only [o1]; omega)
  have hf2' : SCFits S.prog o2 (scDet (.copy rEvalLvl rK)) := scFits_eq_off hf2 (by dsimp only [o2, o1]; omega)
  have hf3' : SCFits S.prog (o2 + 1) (scDet (.setConst rSqCnt 0)) :=
    scFits_eq_off hf3 (by dsimp only [o2, o1, SCBlock.len, scDet]; omega)
  have hf4' : SCFits S.prog (o2 + 2) (scDet (.setConst rX 0)) :=
    scFits_eq_off hf4 (by dsimp only [o2, o1, SCBlock.len, scDet]; omega)
  have hf5' : SCFits S.prog o5 (.whileLt rX rD (scAcceptSeedBody M)) :=
    scFits_eq_off hf5 (by dsimp only [o5, o2, o1, SCBlock.len, scDet]; omega)
  have hf6' : SCFits S.prog o6 scNisanTail :=
    scFits_eq_off hf6 (by dsimp only [o6, o5, o2, o1, SCBlock.len, scDet]; omega)
  have h0 := scInitParams_spec M hM S hRegs hExp hMem hStk x hf0 (by omega) scInit rfl rfl
  obtain ⟨t0, ht0, hp1, k, rBits, hInit1, hk1, hstk1⟩ := h0
  let s1 := scIter S x scInit t0
  obtain ⟨hD_pos, h2k_lt_D, hk_lt_D, _, hD3_ltB, _⟩ := nisan_init_bounds_B M hM S hExp hInit1
  have hD_ltB : 2 ^ rBits < lsRegBound S.spaceExp x.length :=
    lt_of_le_of_lt (Nat.le_self_pow (by decide : 3 ≠ 0) (2 ^ rBits)) hD3_ltB
  have h2k1_le : 2 ^ (k + 1) ≤ 2 ^ rBits := by
    have hk := Nat.pow_pos (a := 2) (n := k) (by decide)
    have hN4 : 1 ≤ (M.configCount x.length) ^ 4 := Nat.pow_pos (M.configCount_pos hM x.length)
    calc 2 ^ (k + 1) = 2 * 2 ^ k := by ring
      _ ≤ 2 * (M.configCount x.length) ^ 4 * (6 * 2 ^ k) ^ 2 := by nlinarith
      _ ≤ 2 ^ rBits := hInit1.d_ge
  have hk_lt : ∀ r0, r0 < 48 → r0 < S.numRegs := fun _ h => Nat.lt_of_lt_of_le h (by omega)
  have ha1 := scFindGoodKeys_spec M hM S hRegs hExp x hf1' (by dsimp only [o1]; omega)
    s1 (by simpa only [Nat.zero_add] using hp1) hInit1 hk1 hstk1
  let keyFn : Nat → Nat := fun j => (findGoodToeplitzHash rBits (evalHashTree rBits (rlStep1 M hM x)
    (nisanKeyList rBits (6 * 2 ^ k) (rlStep1 M hM x) j)) (6 * 2 ^ k)).val
  have h234 : SCReachesBounded S x s1 (fun s4 => s4.pc = o2 + 3 ∧ s4.regs rEvalLvl = k ∧ s4.regs rSqCnt = 0 ∧
      s4.regs rX = 0 ∧ s4.keys.length = k ∧ (∀ j < k, s4.keys.getD j 0 = keyFn j) ∧
      (∀ j0 < 48, j0 ≤ rBoldPow → s4.regs j0 = s1.regs j0) ∧ s4.stk = [])
      (scFindGoodKeysBound M x.length k rBits + 3) :=
    scReaches_seq (R := fun s4 => s4.pc = o2 + 3 ∧ s4.regs rEvalLvl = k ∧ s4.regs rSqCnt = 0 ∧ s4.regs rX = 0 ∧
        s4.keys.length = k ∧ (∀ j < k, s4.keys.getD j 0 = keyFn j) ∧
        (∀ j0 < 48, j0 ≤ rBoldPow → s4.regs j0 = s1.regs j0) ∧ s4.stk = [])
      (b₂ := 1 + (1 + 1)) ha1 fun s2 ⟨hp2, hL2, hkl2, hkd2, hoth2, hstk2⟩ => by
      have hk_bd : k < lsRegBound S.spaceExp x.length := lt_trans hk_lt_D hD_ltB
      have hK2 : s2.regs rK = k := by rw [hoth2 _ (by decide) (by decide), hInit1.k_eq]
      have h2 := scReaches_detCopy hf2' (by dsimp only [o2, o1]; omega) s2 hp2 (hk_lt _ (by decide))
        (by rw [hK2]; exact hk_bd)
      refine scReaches_seq h2 fun s2b ⟨hp2b, hL2b, hne2b, hk2b, hst2b⟩ => ?_
      have h3 := scReaches_detSetConst hf3' (by dsimp only [o2, o1]; omega) s2b hp2b (hk_lt _ (by decide))
        (lt_trans hD_pos hD_ltB)
      refine scReaches_seq h3 fun s3 ⟨hp3, hC3, hne3, hk3, hst3⟩ => ?_
      refine scReaches_mono (scReaches_detSetConst hf4' (by dsimp only [o2, o1]; omega) s3 hp3
        (hk_lt _ (by decide)) (lt_trans hD_pos hD_ltB)) le_rfl fun s4 ⟨hp4, hX4, hne4, hk4, hst4⟩ =>
        ⟨by omega, by rw [hne4 _ (by decide), hne3 _ (by decide), hL2b, hK2], by rw [hne4 _ (by decide), hC3],
          hX4, by rw [hk4, hk3, hk2b, hkl2], fun j hj => by rw [hk4, hk3, hk2b]; exact hkd2 j hj,
          fun j0 hj0 hc => by
            rw [hne4 _ (by dsimp [rBoldPow, rX] at hc ⊢; omega), hne3 _ (by dsimp [rBoldPow, rSqCnt] at hc ⊢; omega),
              hne2b _ (by dsimp [rBoldPow, rEvalLvl] at hc ⊢; omega), hoth2 j0 hj0 hc],
          hst4.trans (hst3.trans (hst2b.trans hstk2))⟩
  have h2345 : SCReachesBounded S x s1 (fun s5 => s5.pc = o6 ∧ s5.regs rSqCnt = nisanAcceptSeedCount rBits k
      (rlStep1 M hM x) ⟨0, M.configCount_pos hM x.length⟩ (rlIsAccept M x.length) ∧
      (∀ j0 < 48, j0 ≤ rBoldPow → s5.regs j0 = s1.regs j0) ∧ s5.stk = [])
      (scFindGoodKeysBound M x.length k rBits + 3 +
        (2 ^ rBits * (scEvalFBound M k rBits + 5 * M.prog.length + 16) + 1)) := by
    refine scReaches_seq h234 fun s4 ⟨hp4, hL4, hC4, hX4, hkl4, hkd4, hoth4, hst4⟩ => ?_
    have hInit4 := nisanInitOut_of_eq M S hInit1 fun j hj => hoth4 j (by dsimp [rBoldPow] at hj; omega) hj
    have hloop := scAcceptSeedLoop_spec M hM S hRegs hExp x hf5' (by dsimp only [o5, o2, o1]; rw [hWlen5]; omega)
      s4 hp4 hInit4 hX4 hC4 hL4 hkl4 hkd4 hst4
    exact scReaches_mono hloop le_rfl fun sf ⟨hpf, hCf, hothf, hstf⟩ =>
      ⟨hpf, hCf, fun j0 hj0 hc => by rw [hothf j0 hj0 hc, hoth4 j0 hj0 hc], hstf⟩
  have h56 : SCReachesBounded S x s1
      (fun sf => S.prog[sf.pc]? = some (.det (.halt (nisanSCSim rBits k (rlStep1 M hM x)
        ⟨0, M.configCount_pos hM x.length⟩ (rlIsAccept M x.length)))))
      (scFindGoodKeysBound M x.length k rBits + 3 +
        (2 ^ rBits * (scEvalFBound M k rBits + 5 * M.prog.length + 16) + 1) + 2) := by
    refine scReaches_seq (b₂ := 2) h2345 fun s5 ⟨hp5, hC5, hoth5, _⟩ => ?_
    have hBd : 2 * nisanAcceptSeedCount rBits k (rlStep1 M hM x)
        ⟨0, M.configCount_pos hM x.length⟩ (rlIsAccept M x.length) < lsRegBound S.spaceExp x.length := by
      have hcnt_le : nisanAcceptSeedCount rBits k (rlStep1 M hM x)
          ⟨0, M.configCount_pos hM x.length⟩ (rlIsAccept M x.length) ≤ 2 ^ rBits := by
        let fKeys := evalHashTree rBits (rlStep1 M hM x) (nisanKeyList rBits (6 * 2 ^ k) (rlStep1 M hM x) k)
        simpa [nisanAcceptSeedCount] using foldl_cond_inc_le_length (List.finRange (2 ^ rBits))
          (fun sd => rlIsAccept M x.length (fKeys ⟨0, M.configCount_pos hM x.length⟩ sd)) 0
      have h2_le_D : 2 ≤ 2 ^ rBits :=
        le_trans (by rw [Nat.pow_succ]; exact Nat.le_mul_of_pos_left 2 (Nat.pow_pos (by decide))) h2k1_le
      have h2D : 2 * 2 ^ rBits ≤ (2 ^ rBits) ^ 3 := by
        simpa [pow_succ, Nat.mul_assoc] using le_trans (Nat.mul_le_mul_right _ h2_le_D)
          (Nat.le_mul_of_pos_right (2 ^ rBits * 2 ^ rBits) (Nat.pow_pos (by decide)))
      exact lt_of_le_of_lt (le_trans (Nat.mul_le_mul_left 2 hcnt_le) h2D) hD3_ltB
    exact scNisanTail_spec S (by omega) x hf6' (by dsimp only [o6, o5, o2, o1]; omega) s5 hp5
      (by rw [hoth5 _ (by decide) (by decide), hInit1.two_eq])
      (by rw [hoth5 _ (by decide) (by decide), hInit1.d_eq]) hC5 hBd
  obtain ⟨t1, ht1, hhalt⟩ := h56; have hm := nisan_word_bounds M hM x.length; have hm2 : 2 ≤ x.length + 2 := (by omega)
  have hS_num_le : M.numRegs + 1 ≤ M.spaceExp * (M.numRegs + 1) := Nat.le_mul_of_pos_left _ hM.2.1
  have he0_ge : 20 ≤ nisanE0 M := by have := hM.1; have := hM.2.2.1; dsimp [nisanE0]; omega
  have hm_pow : ∀ a b, a ≤ b → (x.length + 2) ^ a ≤ (x.length + 2) ^ b := fun _ _ h => Nat.pow_le_pow_right (by omega) h
  have h2p : ∀ e, 2 * (x.length + 2) ^ e ≤ (x.length + 2) ^ (e + 1) := fun e =>
    le_trans (Nat.mul_le_mul_right _ hm2) (by rw [← Nat.pow_succ'])
  have hb_init : 5 * (x.length + 2) ^ nisanE0 M + 4 * M.timeBound x.length + 2 * M.spaceExp + 2 * M.numRegs +
      2 * M.timeExp + 40 < (x.length + 2) ^ (14 * nisanE0 M) := by
    have hT_e0 : M.timeBound x.length ≤ (x.length + 2) ^ nisanE0 M :=
      le_trans hm.2.2.2.1 (hm_pow _ _ (by dsimp [nisanE0]; omega))
    have hSp_le : M.spaceExp ≤ M.spaceExp * (M.numRegs + 1) := Nat.le_mul_of_pos_right _ (by omega)
    have hlin : 2 * M.spaceExp + 2 * M.numRegs + 2 * M.timeExp + 40 ≤ 10 * nisanE0 M := by dsimp [nisanE0]; omega
    have h10 : 10 * nisanE0 M ≤ (x.length + 2) ^ nisanE0 M :=
      le_trans (ten_mul_le_two_pow _ (by omega)) (Nat.pow_le_pow_left hm2 _)
    have h10' : 10 * (x.length + 2) ^ nisanE0 M < (x.length + 2) ^ (nisanE0 M + 4) :=
      lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (by decide : 10 < 2 ^ 4) (Nat.pow_pos (by omega)))
        (le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hm2 4)) (by rw [← Nat.pow_add, Nat.add_comm 4]))
    have hle14 := hm_pow (nisanE0 M + 4) (14 * nisanE0 M) (by omega); linarith
  have hb_keys := nisan_findGoodKeys_time_lt M hM S hInit1
  have hb_loop : 2 ^ rBits * (scEvalFBound M k rBits + 5 * M.prog.length + 16) + 1 <
      (x.length + 2) ^ (14 * nisanE0 M) := by
    have hEF := nisan_evalF_time_lt M hM x.length k rBits h2k1_le hInit1.d_lt_e0
    have hPLbd : 5 * M.prog.length + 7 ≤ 10 * nisanE0 M := by dsimp [nisanE0]; omega
    have hPL : 5 * M.prog.length + 7 ≤ (x.length + 2) ^ (3 * nisanE0 M + 7) := le_trans (le_trans hPLbd
      (ten_mul_le_two_pow _ (by omega))) (le_trans (Nat.pow_le_pow_left hm2 _) (hm_pow _ _ (by omega)))
    have hsum_bd : scEvalFBound M k rBits + 5 * M.prog.length + 16 < 2 * (x.length + 2) ^ (3 * nisanE0 M + 7) := by
      linarith
    have hmul := Nat.mul_lt_mul_of_lt_of_lt hInit1.d_lt_e0 hsum_bd
    have h2' : (x.length + 2) ^ nisanE0 M * (2 * (x.length + 2) ^ (3 * nisanE0 M + 7)) ≤
        (x.length + 2) ^ (4 * nisanE0 M + 8) := le_trans (Nat.mul_le_mul_left _ (h2p _))
      (by rw [← Nat.pow_add]; exact hm_pow _ _ (by omega))
    have h1_lt : 1 < (x.length + 2) ^ (4 * nisanE0 M + 8) :=
      lt_of_lt_of_le (by decide : 1 < 2 ^ 8) (le_trans (Nat.pow_le_pow_left hm2 8) (hm_pow 8 _ (by omega)))
    have := h2p (4 * nisanE0 M + 8); have := hm_pow (4 * nisanE0 M + 9) (14 * nisanE0 M) (by omega); linarith
  have htot : t1 + t0 ≤ S.timeBound x.length := by
    have h6_lt : 6 < (x.length + 2) ^ (14 * nisanE0 M) :=
      lt_of_lt_of_le (by decide : 6 < 2 ^ 20) (le_trans (Nat.pow_le_pow_left hm2 20) (hm_pow 20 _ (by omega)))
    have h4 : 4 * (x.length + 2) ^ (14 * nisanE0 M) ≤ S.timeBound x.length := by
      rw [hTB x.length, show nisanTimeExp M = 4 + 14 * nisanE0 M by dsimp [nisanTimeExp]; omega, Nat.pow_add]
      exact Nat.mul_le_mul_right _ (le_trans (by decide : 4 ≤ 2 ^ 4) (Nat.pow_le_pow_left hm2 4))
    linarith
  have hiter_halt : S.prog[(scIter S x scInit (t1 + t0)).pc]? = some (.det (.halt (nisanSCSim rBits k (rlStep1 M hM x)
      ⟨0, M.configCount_pos hM x.length⟩ (rlIsAccept M x.length)))) := by
    dsimp only [scIter] at hhalt ⊢; rw [Function.iterate_add_apply]; exact hhalt
  have hrun_eq : scRun S x (S.timeBound x.length) = scIter S x scInit (t1 + t0) := by
    dsimp only [scRun, scIter]; rw [← Nat.sub_add_cancel htot, Function.iterate_add_apply]
    exact scIter_halt_absorbing S x (scIter S x scInit (t1 + t0)) _ hiter_halt (S.timeBound x.length - (t1 + t0))
  exact ⟨k, rBits, h2k1_le, hInit1.t_le_twoK, hInit1.d_ge, by rw [hrun_eq]; exact hiter_halt⟩
private theorem nisanSCMachine_decides (M : RLMachine) (hM : M.WellFormed) (x : Word) :
    let S := nisanSCMachine M
    ∃ k rBits, 2 ^ (k + 1) ≤ 2 ^ rBits ∧ M.timeBound x.length ≤ 2 ^ k ∧
      2 * (M.configCount x.length) ^ 4 * (6 * 2 ^ k) ^ 2 ≤ 2 ^ rBits ∧
      S.prog[(scRun S x (S.timeBound x.length)).pc]? =
        some (.det (.halt (nisanSCSim rBits k (rlStep1 M hM x) ⟨0, M.configCount_pos hM x.length⟩
          (rlIsAccept M x.length)))) :=
  nisanSC_decides_core M hM (nisanSCMachine M) (nisanSCMachine_wf hM) rfl rfl rfl rfl
    (fun n => by dsimp [nisanSCMachine, SCMachine.timeBound]; rw [Nat.one_mul]) rfl x

/-- **Nisan (1994) Main Derandomization Theorem (`BPL ⊆ SC²` and `RL ⊆ SC²`):**
Every bounded-error randomized logspace language and every one-sided randomized logspace
language is decidable simultaneously in deterministic polynomial time and `O(log² n)` space. -/
theorem nisan_1994_bpl_and_rl_subset_sc2 :
    (∀ L : Word → Bool, InBPL L → InSC2 L) ∧ (∀ L : Word → Bool, InRL L → InSC2 L) := by
  have hBPL : ∀ L : Word → Bool, InBPL L → InSC2 L := fun L ⟨M, hM, hComp⟩ => by
    refine ⟨nisanSCMachine M, nisanSCMachine_wf hM, fun x => ⟨fun t _ =>
      scRun_bitSpace_le (nisanSCMachine M) (nisanSCMachine_wf hM) x t, ?_⟩⟩
    obtain ⟨k, rBits, _, hT, hD_ge, hProg⟩ := nisanSCMachine_decides M hM x; obtain ⟨hHalt, hTrue, hFalse⟩ := hComp x
    have hSim := nisan_sc_sim_correct (M.configCount_pos hM x.length) rBits k (M.timeBound x.length)
      (rlStep1 M hM x) ⟨0, M.configCount_pos hM x.length⟩ (rlIsHalted M x.length) (rlIsAccept M x.length)
      (rlStep1_absorbing M hM x) hT hHalt hD_ge
    have heq : nisanSCSim rBits k (rlStep1 M hM x) ⟨0, M.configCount_pos hM x.length⟩
        (rlIsAccept M x.length) = L x := by
      cases hLx : L x with | true => exact hSim.1 (hTrue hLx) | false => exact hSim.2 (hFalse hLx)
    exact (congrArg (fun b => (nisanSCMachine M).prog[(scRun (nisanSCMachine M) x
      ((nisanSCMachine M).timeBound x.length)).pc]? = some (.det (.halt b))) heq).mp hProg
  exact ⟨hBPL, fun L hRL => hBPL L (inRL_subset_inBPL L hRL)⟩

/-! ## Section 2: Complexity-Class Contrasts (`NL ⊆ NC² ⊆ DSPACE(log² n)`, Savitch vs. Nisan) -/
private theorem two_pow_le_imp_le_log2 : ∀ m y : Nat, 2 ^ m ≤ y → m ≤ Nat.log2 y
  | 0, _, _ => Nat.zero_le _
  | m + 1, y, hy => by
      have hy2 : 2 ≤ y := le_trans (by decide : 2 ≤ 2 ^ 1)
        (le_trans (Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : 1 ≤ m + 1)) hy)
      have := two_pow_le_imp_le_log2 m (y / 2) (by rw [Nat.pow_succ] at hy; omega); rw [Nat.log2_def]; simp [hy2]; omega

/-- **Quasipolynomial vs. Polynomial Separation:** Savitch's deterministic `n^{O(log n)}`
time simulation of `NL` strictly dominates every fixed polynomial `C · (n + 2)^k`, in sharp
contrast to Nisan's `poly(n)`-time `O(log² n)`-space simulation of `RL`/`BPL`. -/
theorem quasipolynomial_dominates_polynomial (C k : Nat) :
    ∃ N₀ : Nat, ∀ n ≥ N₀, C * (n + 2) ^ k < (n + 2) ^ (Nat.log2 (n + 2)) := by
  refine ⟨2 ^ (C + k + 2), fun n hn => ?_⟩
  have hlog_ge : C + k + 2 ≤ Nat.log2 (n + 2) := two_pow_le_imp_le_log2 (C + k + 2) (n + 2) (by omega)
  have hCm : C < n + 2 := lt_of_lt_of_le (Nat.lt_pow_self (n := C) (by decide : 1 < 2))
    (le_trans (Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : C ≤ C + k + 2)) (by omega))
  exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hCm (Nat.pow_pos (by omega)))
    (by rw [← Nat.pow_succ']; exact Nat.pow_le_pow_right (by omega) (by omega))

/-- **Nisan (1994) Complexity-Class Contrast Theorem:** Packages the randomized/nondeterministic
inclusion chain `L ⊆ RL ⊆ BPL ⊆ SC²` alongside `RL ⊆ NL` and the strict quasipolynomial
separation separating Savitch's `n^{O(log n)}` theorem from Nisan's `poly(n)` `SC²` simulation. -/
theorem nisan94_vs_savitch_and_nisan92_contrast : (∀ L : Word → Bool, InL L → InRL L) ∧ (∀ L : Word → Bool, InRL L →
    InBPL L) ∧ (∀ L : Word → Bool, InBPL L → InSC2 L) ∧ (∀ L : Word → Bool, InRL L → InSC2 L) ∧ (∀ L : Word → Bool,
    InRL L → InNL L) ∧ (∀ C k : Nat, ∃ N₀ : Nat, ∀ n ≥ N₀, C * (n + 2) ^ k < (n + 2) ^ (Nat.log2 (n + 2))) :=
  ⟨inL_subset_inRL, inRL_subset_inBPL, nisan_1994_bpl_and_rl_subset_sc2.1,
    nisan_1994_bpl_and_rl_subset_sc2.2, inRL_subset_inNL, quasipolynomial_dominates_polynomial⟩

end PNP.NisanRLInSC
