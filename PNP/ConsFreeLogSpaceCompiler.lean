/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.ConsFreeLogSpaceMachine

/-!
# Interleaved Frame-Register Compiler for `LOGSPACE` (`PNP.ConsFreeLogSpaceCompiler`)

This module defines the structured logarithmic-width frame-register statement language (`FrameOp`,
`LSStmt`, `LSStmtProg`), the interleaved `W`-frame binary-tape layout (`framesCells`), and the
verified compiler translating any `LSStmtProg` into `InBM_L`.
-/

set_option autoImplicit false

namespace PNP.ConsFreePrograms

open PNP.BinaryMachine hiding Word
open PNP.SATTimeSpaceTradeoff hiding Word encSym encSym_length encSymList encSymList_length decSym decSymListAux
open PNP.LeivantMarionTieredPSpace hiding Word

private theorem take_succ_eq_cf {α : Type} :
    ∀ (xs : List α) (k : Nat) (hk : k < xs.length),
      xs.take (k + 1) = xs.take k ++ [xs[k]]
  | _ :: _, 0, _ => rfl
  | x :: xs, k + 1, hk => by
      simp only [List.take_succ_cons, List.getElem_cons_succ, List.cons_append]
      exact congrArg (x :: ·) (take_succ_eq_cf xs k (Nat.lt_of_succ_lt_succ hk))

private theorem drop_eq_cons_cf {α : Type} :
    ∀ (xs : List α) (k : Nat) (hk : k < xs.length),
      xs.drop k = xs[k] :: xs.drop (k + 1)
  | _ :: _, 0, _ => rfl
  | _ :: xs, k + 1, hk => drop_eq_cons_cf xs k (Nat.lt_of_succ_lt_succ hk)

/-! ## Section 4: Compiling Tail-Recursive `CONS`-Free Programs into `LOGSPACE` (`tailCF_implies_inBM_L`) -/

/-- Eight single-pass bitwise operations over `R` fixed-width `W`-bit registers (`W ≥ 1`):
clearing, setting to `1`, copying, incrementing/decrementing, equality, strict order, and
nonzero test. -/
inductive FrameOp (R : Nat) : Type where
  | setZero (r : Fin R)
  | setOne (r : Fin R)
  | copy (src dst : Fin R)
  | inc (r : Fin R)
  | dec (r : Fin R)
  | cmpEq (r1 r2 : Fin R)
  | cmpLt (r1 r2 : Fin R)
  | cmpNz (r : Fin R)
  deriving DecidableEq, Repr

private def FrameOp.r1 {R : Nat} : FrameOp R → Fin R
  | .setZero r => r
  | .setOne r => r
  | .copy src _ => src
  | .inc r => r
  | .dec r => r
  | .cmpEq r1 _ => r1
  | .cmpLt r1 _ => r1
  | .cmpNz r => r

private def FrameOp.r2 {R : Nat} : FrameOp R → Fin R
  | .setZero r => r
  | .setOne r => r
  | .copy _ dst => dst
  | .inc r => r
  | .dec r => r
  | .cmpEq _ r2 => r2
  | .cmpLt _ r2 => r2
  | .cmpNz r => r

private def FrameOp.initFlag {R : Nat} : FrameOp R → Bool
  | .setZero _ => true
  | .setOne _ => true
  | .copy _ _ => true
  | .inc _ => true
  | .dec _ => true
  | .cmpEq _ _ => true
  | .cmpLt _ _ => false
  | .cmpNz _ => false

private def FrameOp.bitStep {R : Nat} (op : FrameOp R) (flag b1 b2 : Bool) :
    Bool × Bool × Bool :=
  match op with
  | .setZero _ => (false, b2, true)
  | .setOne _ => (flag, b2, false)
  | .copy _ _ => (b1, b1, true)
  | .inc _ => (xor b1 flag, b2, b1 && flag)
  | .dec _ => (xor b1 flag, b2, (!b1) && flag)
  | .cmpEq _ _ => (b1, b2, flag && (b1 == b2))
  | .cmpLt _ _ => (b1, b2, if b1 == b2 then flag else !b1)
  | .cmpNz _ => (b1, b2, flag || b1)

private def updateReg {R : Nat} (regs : Fin R → Nat) (r : Fin R) (val : Nat) : Fin R → Nat :=
  fun i => if i = r then val else regs i

/-- Ideal mathematical semantics of `FrameOp R` on `W`-bit register maps (`regs i < 2 ^ W`). -/
def FrameOp.denote {R : Nat} (W : Nat) (op : FrameOp R) (regs : Fin R → Nat) :
    Bool × (Fin R → Nat) :=
  match op with
  | .setZero r => (true, updateReg regs r 0)
  | .setOne r => (true, updateReg regs r (if W = 0 then 0 else 1))
  | .copy src dst => (true, updateReg regs dst (regs src))
  | .inc r => (true, updateReg regs r ((regs r + 1) % 2 ^ W))
  | .dec r => (true, updateReg regs r (if regs r = 0 then 2 ^ W - 1 else regs r - 1))
  | .cmpEq r1 r2 => (decide (regs r1 = regs r2), regs)
  | .cmpLt r1 r2 => (decide (regs r1 < regs r2), regs)
  | .cmpNz r => (decide (regs r ≠ 0), regs)

private def runFrameBit {R : Nat} (op : FrameOp R) :
    Nat → Bool → Nat → Nat → Bool × Nat × Nat
  | 0, flag, _, _ => (flag, 0, 0)
  | W + 1, flag, a, b =>
      let b1 := a % 2 == 1
      let b2 := b % 2 == 1
      let st := op.bitStep flag b1 b2
      let rest := runFrameBit op W st.2.2 (a / 2) (b / 2)
      (rest.1, (if st.1 then 1 else 0) + 2 * rest.2.1,
        (if st.2.1 then 1 else 0) + 2 * rest.2.2)

private theorem runFrameBit_setZero {R : Nat} (r : Fin R) :
    ∀ (W : Nat) (flag : Bool) (a b : Nat), b < 2 ^ W →
      runFrameBit (.setZero r) W flag a b = (if W = 0 then flag else true, 0, b)
  | 0, flag, _, b, hb => by
      simp only [Nat.pow_zero] at hb
      have : b = 0 := by omega
      subst this; rfl
  | W + 1, flag, a, b, hb => by
      have ih := runFrameBit_setZero r W true (a / 2) (b / 2) (by rw [Nat.pow_succ'] at hb; omega)
      simp only [runFrameBit, FrameOp.bitStep, ih, Prod.mk.injEq]
      have hdiv := Nat.div_add_mod b 2
      have hmod := Nat.mod_lt b (by decide : 0 < 2)
      refine ⟨by cases W <;> rfl, rfl, ?_⟩
      rcases Nat.mod_two_eq_zero_or_one b with hb2 | hb2 <;> simp [hb2] <;> omega

private theorem runFrameBit_setOne {R : Nat} (r : Fin R) :
    ∀ (W : Nat) (flag : Bool) (a b : Nat), b < 2 ^ W →
      runFrameBit (.setOne r) W flag a b = (if W = 0 then flag else false,
        if W = 0 then 0 else if flag then 1 else 0, b)
  | 0, flag, _, b, hb => by
      simp only [Nat.pow_zero] at hb
      have : b = 0 := by omega
      subst this; rfl
  | W + 1, flag, a, b, hb => by
      have ih := runFrameBit_setOne r W false (a / 2) (b / 2) (by rw [Nat.pow_succ'] at hb; omega)
      simp only [runFrameBit, FrameOp.bitStep, ih]
      have hdiv := Nat.div_add_mod b 2
      have hmod := Nat.mod_lt b (by decide : 0 < 2)
      cases W <;> cases flag <;> cases hm : b % 2 == 1 <;> simp_all <;> omega

private theorem runFrameBit_copy {R : Nat} (src dst : Fin R) :
    ∀ (W : Nat) (flag : Bool) (a b : Nat), a < 2 ^ W →
      runFrameBit (.copy src dst) W flag a b = (if W = 0 then flag else true, a, a)
  | 0, flag, a, _, ha => by
      simp only [Nat.pow_zero] at ha
      have : a = 0 := by omega
      subst this; rfl
  | W + 1, flag, a, b, ha => by
      have ih := runFrameBit_copy src dst W true (a / 2) (b / 2) (by rw [Nat.pow_succ'] at ha; omega)
      simp only [runFrameBit, FrameOp.bitStep, ih]
      have hdiv := Nat.div_add_mod a 2
      have hmod := Nat.mod_lt a (by decide : 0 < 2)
      cases W <;> cases hm : a % 2 == 1 <;> simp_all <;> omega

private theorem runFrameBit_inc {R : Nat} (r : Fin R) :
    ∀ (W : Nat) (flag : Bool) (a b : Nat), a < 2 ^ W → b < 2 ^ W →
      runFrameBit (.inc r) W flag a b =
        (if flag then decide (a + 1 = 2 ^ W) else false,
         if flag then (a + 1) % 2 ^ W else a, b)
  | 0, flag, a, b, ha, hb => by
      simp only [Nat.pow_zero] at ha hb
      have ha0 : a = 0 := by omega
      have hb0 : b = 0 := by omega
      subst ha0; subst hb0
      cases flag <;> rfl
  | W + 1, flag, a, b, ha, hb => by
      have hpow : 2 ^ (W + 1) = 2 * 2 ^ W := by rw [Nat.pow_succ']
      have ha' : a / 2 < 2 ^ W := by omega
      have hb' : b / 2 < 2 ^ W := by omega
      have ih_t := runFrameBit_inc r W true (a / 2) (b / 2) ha' hb'
      have ih_f := runFrameBit_inc r W false (a / 2) (b / 2) ha' hb'
      have hdivA := Nat.div_add_mod a 2
      have hdivB := Nat.div_add_mod b 2
      have hmodA := Nat.mod_lt a (by decide : 0 < 2)
      have hmodB := Nat.mod_lt b (by decide : 0 < 2)
      simp only [runFrameBit, FrameOp.bitStep, Prod.mk.injEq]
      cases flag
      · simp only [Bool.false_eq_true, ↓reduceIte, Bool.bne_false, Bool.and_false, ih_f]
        refine ⟨trivial, ?_, ?_⟩
        · rcases Nat.mod_two_eq_zero_or_one a with ha2 | ha2 <;> simp [ha2] <;> omega
        · rcases Nat.mod_two_eq_zero_or_one b with hb2 | hb2 <;> simp [hb2] <;> omega
      · rcases Nat.mod_two_eq_zero_or_one a with ha2 | ha2
        · simp only [ha2, show (0 == 1) = false by decide, Bool.bne_true, Bool.not_false,
            Bool.false_and, ih_f]
          have hlt : a + 1 < 2 ^ (W + 1) := by omega
          refine ⟨by simp; omega, ?_, ?_⟩
          · rw [Nat.mod_eq_of_lt hlt]; simp; omega
          · rcases Nat.mod_two_eq_zero_or_one b with hb2 | hb2 <;> simp [hb2] <;> omega
        · simp only [ha2, beq_self_eq_true, Bool.bne_true, Bool.not_true, Bool.true_and, ih_t]
          refine ⟨?_, ?_, ?_⟩
          · by_cases heq : a / 2 + 1 = 2 ^ W <;> simp [heq] <;> omega
          · by_cases heq : a / 2 + 1 = 2 ^ W
            · have : a + 1 = 2 ^ (W + 1) := by omega
              simp [heq, this]
            · have hlt_d : a / 2 + 1 < 2 ^ W := by omega
              have hlt : a + 1 < 2 ^ (W + 1) := by omega
              rw [Nat.mod_eq_of_lt hlt_d, Nat.mod_eq_of_lt hlt]
              simp; omega
          · rcases Nat.mod_two_eq_zero_or_one b with hb2 | hb2 <;> simp [hb2] <;> omega

private theorem runFrameBit_dec {R : Nat} (r : Fin R) :
    ∀ (W : Nat) (flag : Bool) (a b : Nat), a < 2 ^ W → b < 2 ^ W →
      runFrameBit (.dec r) W flag a b =
        (if flag then decide (a = 0) else false,
         if flag then (if a = 0 then 2 ^ W - 1 else a - 1) else a, b)
  | 0, flag, a, b, ha, hb => by
      simp only [Nat.pow_zero] at ha hb
      have ha0 : a = 0 := by omega
      have hb0 : b = 0 := by omega
      subst ha0; subst hb0
      cases flag <;> rfl
  | W + 1, flag, a, b, ha, hb => by
      have hpow : 2 ^ (W + 1) = 2 * 2 ^ W := by rw [Nat.pow_succ']
      have ha' : a / 2 < 2 ^ W := by omega
      have hb' : b / 2 < 2 ^ W := by omega
      have ih_t := runFrameBit_dec r W true (a / 2) (b / 2) ha' hb'
      have ih_f := runFrameBit_dec r W false (a / 2) (b / 2) ha' hb'
      have hdivA := Nat.div_add_mod a 2
      have hdivB := Nat.div_add_mod b 2
      have hmodA := Nat.mod_lt a (by decide : 0 < 2)
      have hmodB := Nat.mod_lt b (by decide : 0 < 2)
      simp only [runFrameBit, FrameOp.bitStep, Prod.mk.injEq]
      cases flag
      · simp only [Bool.false_eq_true, ↓reduceIte, Bool.bne_false, Bool.and_false, ih_f]
        refine ⟨trivial, ?_, ?_⟩
        · rcases Nat.mod_two_eq_zero_or_one a with ha2 | ha2 <;> simp [ha2] <;> omega
        · rcases Nat.mod_two_eq_zero_or_one b with hb2 | hb2 <;> simp [hb2] <;> omega
      · rcases Nat.mod_two_eq_zero_or_one a with ha2 | ha2
        · simp only [ha2, show (0 == 1) = false by decide, Bool.not_false, Bool.true_and,
            Bool.bne_true, ih_t]
          refine ⟨?_, ?_, ?_⟩
          · by_cases hd0 : a / 2 = 0 <;> simp [hd0] <;> omega
          · by_cases hd0 : a / 2 = 0
            · have ha0 : a = 0 := by omega
              simp [ha0]; omega
            · have hne : a ≠ 0 := by omega
              have hn1 : ¬ a ≤ 1 := by omega
              simp [hn1, hne]; omega
          · rcases Nat.mod_two_eq_zero_or_one b with hb2 | hb2 <;> simp [hb2] <;> omega
        · simp only [ha2, beq_self_eq_true, Bool.not_true, Bool.false_and, Bool.bne_true, ih_f]
          have hne : a ≠ 0 := by omega
          refine ⟨by simp [hne], ?_, ?_⟩
          · simp [hne]; omega
          · rcases Nat.mod_two_eq_zero_or_one b with hb2 | hb2 <;> simp [hb2] <;> omega

private theorem runFrameBit_cmpEq {R : Nat} (r1 r2 : Fin R) :
    ∀ (W : Nat) (flag : Bool) (a b : Nat), a < 2 ^ W → b < 2 ^ W →
      runFrameBit (.cmpEq r1 r2) W flag a b = (flag && decide (a = b), a, b)
  | 0, flag, a, b, ha, hb => by
      simp only [Nat.pow_zero] at ha hb
      have ha0 : a = 0 := by omega
      have hb0 : b = 0 := by omega
      subst ha0; subst hb0
      simp [runFrameBit]
  | W + 1, flag, a, b, ha, hb => by
      have hpow : 2 ^ (W + 1) = 2 * 2 ^ W := by rw [Nat.pow_succ']
      have ha' : a / 2 < 2 ^ W := by omega
      have hb' : b / 2 < 2 ^ W := by omega
      have hdivA := Nat.div_add_mod a 2
      have hdivB := Nat.div_add_mod b 2
      have hmodA := Nat.mod_lt a (by decide : 0 < 2)
      have hmodB := Nat.mod_lt b (by decide : 0 < 2)
      simp only [runFrameBit, FrameOp.bitStep,
        runFrameBit_cmpEq r1 r2 W (flag && ((a % 2 == 1) == (b % 2 == 1))) (a / 2) (b / 2) ha' hb',
        Prod.mk.injEq]
      rcases Nat.mod_two_eq_zero_or_one a with ha2 | ha2 <;>
        rcases Nat.mod_two_eq_zero_or_one b with hb2 | hb2 <;>
        refine ⟨?_, ?_, ?_⟩
      all_goals
        simp_all
        try (cases flag <;> by_cases hdv : a / 2 = b / 2 <;> simp [hdv] <;> omega)
        try omega

private theorem runFrameBit_cmpLt {R : Nat} (r1 r2 : Fin R) :
    ∀ (W : Nat) (flag : Bool) (a b : Nat), a < 2 ^ W → b < 2 ^ W →
      runFrameBit (.cmpLt r1 r2) W flag a b = (if a = b then flag else decide (a < b), a, b)
  | 0, flag, a, b, ha, hb => by
      simp only [Nat.pow_zero] at ha hb
      have ha0 : a = 0 := by omega
      have hb0 : b = 0 := by omega
      subst ha0; subst hb0
      simp [runFrameBit]
  | W + 1, flag, a, b, ha, hb => by
      have hpow : 2 ^ (W + 1) = 2 * 2 ^ W := by rw [Nat.pow_succ']
      have ha' : a / 2 < 2 ^ W := by omega
      have hb' : b / 2 < 2 ^ W := by omega
      have hdivA := Nat.div_add_mod a 2
      have hdivB := Nat.div_add_mod b 2
      simp only [runFrameBit, FrameOp.bitStep,
        runFrameBit_cmpLt r1 r2 W (if (a % 2 == 1) == (b % 2 == 1) then flag else !(a % 2 == 1))
          (a / 2) (b / 2) ha' hb',
        Prod.mk.injEq]
      rcases Nat.mod_two_eq_zero_or_one a with ha2 | ha2 <;>
        rcases Nat.mod_two_eq_zero_or_one b with hb2 | hb2
      · refine ⟨?_, by simp [ha2]; omega, by simp [hb2]; omega⟩
        simp only [ha2, hb2]
        by_cases hdv : a / 2 = b / 2 <;> by_cases hab : a = b <;> simp [hdv, hab] <;> omega
      · refine ⟨?_, by simp [ha2]; omega, by simp [hb2]; omega⟩
        simp only [ha2, hb2]
        by_cases hdv : a / 2 = b / 2 <;> by_cases hab : a = b <;> simp [hdv, hab] <;> omega
      · refine ⟨?_, by simp [ha2]; omega, by simp [hb2]; omega⟩
        simp only [ha2, hb2]
        by_cases hdv : a / 2 = b / 2 <;> by_cases hab : a = b <;> simp [hdv, hab] <;> omega
      · refine ⟨?_, by simp [ha2]; omega, by simp [hb2]; omega⟩
        simp only [ha2, hb2]
        by_cases hdv : a / 2 = b / 2 <;> by_cases hab : a = b <;> simp [hdv, hab] <;> omega

private theorem runFrameBit_cmpNz {R : Nat} (r : Fin R) :
    ∀ (W : Nat) (flag : Bool) (a b : Nat), a < 2 ^ W → b < 2 ^ W →
      runFrameBit (.cmpNz r) W flag a b = (flag || decide (a ≠ 0), a, b)
  | 0, flag, a, b, ha, hb => by
      simp only [Nat.pow_zero] at ha hb
      have ha0 : a = 0 := by omega
      have hb0 : b = 0 := by omega
      subst ha0; subst hb0
      simp [runFrameBit]
  | W + 1, flag, a, b, ha, hb => by
      have hpow : 2 ^ (W + 1) = 2 * 2 ^ W := by rw [Nat.pow_succ']
      have ha' : a / 2 < 2 ^ W := by omega
      have hb' : b / 2 < 2 ^ W := by omega
      have hdivA := Nat.div_add_mod a 2
      have hdivB := Nat.div_add_mod b 2
      simp only [runFrameBit, FrameOp.bitStep,
        runFrameBit_cmpNz r W (flag || (a % 2 == 1)) (a / 2) (b / 2) ha' hb',
        Prod.mk.injEq]
      rcases Nat.mod_two_eq_zero_or_one a with ha2 | ha2 <;>
        rcases Nat.mod_two_eq_zero_or_one b with hb2 | hb2 <;>
        refine ⟨?_, ?_, ?_⟩
      all_goals
        simp_all
        try (by_cases ha0 : a = 0 <;> cases flag <;> simp [ha0] <;> omega)
        try omega

private def frameSlice (R : Nat) (regs : Fin R → Nat) : List BinaryMachine.Symbol :=
  (List.finRange R).map fun r => some (regs r % 2 == 1)

private theorem frameSlice_length (R : Nat) (regs : Fin R → Nat) :
    (frameSlice R regs).length = R := by
  simp [frameSlice]

/-- Interleaved `W`-frame bit layout for `R` registers (`W` frames of `R` LSB-first cells). -/
def framesCells (R : Nat) : Nat → (Fin R → Nat) → List BinaryMachine.Symbol
  | 0, _ => []
  | W + 1, regs => frameSlice R regs ++ framesCells R W (fun r => regs r / 2)

private theorem framesCells_length (R W : Nat) (regs : Fin R → Nat) :
    (framesCells R W regs).length = R * W := by
  induction W generalizing regs with
  | zero => simp [framesCells]
  | succ W ih =>
      simp only [framesCells, List.length_append, frameSlice_length, ih, Nat.mul_succ]
      ring

private theorem framesCells_none_free (R W : Nat) (regs : Fin R → Nat) :
    ∀ s ∈ framesCells R W regs, s ≠ none := by
  induction W generalizing regs with
  | zero =>
      intro s hs
      simp [framesCells] at hs
  | succ W ih =>
      intro s hs
      simp only [framesCells, List.mem_append, frameSlice, List.mem_map] at hs
      rcases hs with ⟨r, _, rfl⟩ | hs
      · exact fun h => by cases h
      · exact ih _ s hs

private theorem framesCells_two_pow (R W : Nat) :
    framesCells R (W + 1) (fun r => if r.1 = 0 then 2 ^ W else 0) =
      framesCells R W (fun _ => 0) ++
        ((List.finRange R).map fun r => some (decide (r.1 = 0))) := by
  induction W with
  | zero =>
      simp only [framesCells, frameSlice, Nat.pow_zero, List.append_nil, List.nil_append,
        List.map_inj_left]
      intro a _
      by_cases h : a.1 = 0 <;> simp [h]
  | succ W ih =>
      have h0 : frameSlice R (fun r : Fin R => if r.1 = 0 then 2 ^ (W + 1) else 0) =
          frameSlice R (fun _ : Fin R => 0) := by
        simp only [frameSlice, List.map_inj_left]
        intro r _
        by_cases hr : r.1 = 0 <;> simp [hr, Nat.pow_succ']
      have hdiv : (fun r : Fin R => (if r.1 = 0 then 2 ^ (W + 1) else 0) / 2) =
          fun r : Fin R => if r.1 = 0 then 2 ^ W else 0 := by
        funext r
        by_cases hr : r.1 = 0 <;> simp [hr, Nat.pow_succ']
      conv_lhs =>
        rw [framesCells, h0, hdiv, ih]
      conv_rhs =>
        rw [framesCells, List.append_assoc]

/-- Structured tail-recursive register-statement program over `R` `W`-bit registers and `F`
mutually tail-recursive procedures. -/
inductive LSStmt (R F : Nat) : Type where
  | halt (b : Bool)
  | call (f' : Fin F)
  | seqOp (op : FrameOp R) (onT onF : LSStmt R F)
  | readBit (r : Fin R) (onT onF : LSStmt R F)
  deriving DecidableEq, Repr

/-- Complete register-statement program over `R ≥ 1` registers and `F ≥ 1` procedures. -/
structure LSStmtProg where
  -- Number of registers (`reg[0]` holds input length `n`).
  numRegs : Nat
  -- Positivity of `numRegs`.
  numRegs_pos : 0 < numRegs
  -- Number of procedure labels (`0` is entry).
  numProcs : Nat
  -- Positivity of `numProcs`.
  numProcs_pos : 0 < numProcs
  -- Body statement for each procedure.
  bodies : Fin numProcs → LSStmt numRegs numProcs

/-- Collect every subtree of an `LSStmt` (for enumerating control states). -/
def LSStmt.subterms {R F : Nat} : LSStmt R F → List (LSStmt R F)
  | s@(.halt _) => [s]
  | s@(.call _) => [s]
  | s@(.seqOp _ onT onF) => s :: (onT.subterms ++ onF.subterms)
  | s@(.readBit _ onT onF) => s :: (onT.subterms ++ onF.subterms)

private theorem LSStmt.mem_subterms_self {R F : Nat} (s : LSStmt R F) : s ∈ s.subterms := by
  cases s <;> simp [LSStmt.subterms]

private theorem LSStmt.subterms_seqOp {R F : Nat} {op : FrameOp R} {onT onF : LSStmt R F} :
    onT ∈ (LSStmt.seqOp op onT onF).subterms ∧ onF ∈ (LSStmt.seqOp op onT onF).subterms := by
  simp [LSStmt.subterms, LSStmt.mem_subterms_self]

private theorem LSStmt.subterms_readBit {R F : Nat} {r : Fin R} {onT onF : LSStmt R F} :
    onT ∈ (LSStmt.readBit r onT onF).subterms ∧ onF ∈ (LSStmt.readBit r onT onF).subterms := by
  simp [LSStmt.subterms, LSStmt.mem_subterms_self]

/-- Ideal `fuel`-bounded operational evaluator for `LSStmtProg` on input `x` and `W`-bit
register state `(stmt, regs)`. -/
def evalLSStmt (P : LSStmtProg) (x : Word) (W : Nat) :
    Nat → LSStmt P.numRegs P.numProcs → (Fin P.numRegs → Nat) → Option Bool
  | 0, _, _ => none
  | _ + 1, .halt b, _ => some b
  | fuel + 1, .call f', regs => evalLSStmt P x W fuel (P.bodies f') regs
  | fuel + 1, .seqOp op onT onF, regs =>
      let res := op.denote W regs
      evalLSStmt P x W fuel (if res.1 then onT else onF) res.2
  | fuel + 1, .readBit r onT onF, regs =>
      let b := decide (regs r < x.length) && x[regs r]?.getD false
      evalLSStmt P x W fuel (if b then onT else onF) regs

private inductive OpCaller (N : Nat) : Type where
  | initInc
  | stmtOp (idx : Fin N)
  | readCopy (idx : Fin N)
  | readCheck (idx : Fin N)
  | readDec (idx : Fin N)
  deriving DecidableEq

private def OpCaller.toNat {N : Nat} : OpCaller N → Nat
  | .initInc => 0
  | .stmtOp idx => 1 + 4 * idx.1
  | .readCopy idx => 2 + 4 * idx.1
  | .readCheck idx => 3 + 4 * idx.1
  | .readDec idx => 4 + 4 * idx.1

private def OpCaller.ofNat (N : Nat) (k : Nat) : OpCaller N :=
  if k = 0 then .initInc
  else
    let q := (k - 1) / 4
    if h : q < N then
      match (k - 1) % 4 with
      | 0 => .stmtOp ⟨q, h⟩
      | 1 => .readCopy ⟨q, h⟩
      | 2 => .readCheck ⟨q, h⟩
      | _ => .readDec ⟨q, h⟩
    else .initInc

private theorem OpCaller.toNat_lt {N : Nat} (c : OpCaller N) : c.toNat < 1 + 4 * N := by
  cases c with
  | initInc => simp [OpCaller.toNat]
  | stmtOp idx => simp [OpCaller.toNat]
  | readCopy idx => simp [OpCaller.toNat]; have := idx.2; omega
  | readCheck idx => simp [OpCaller.toNat]; have := idx.2; omega
  | readDec idx => simp [OpCaller.toNat]; have := idx.2; omega

private theorem OpCaller.ofNat_toNat {N : Nat} (c : OpCaller N) :
    OpCaller.ofNat N c.toNat = c := by
  cases c with
  | initInc => rfl
  | stmtOp idx =>
      simp [OpCaller.toNat, OpCaller.ofNat, Nat.mul_comm 4 idx.1, idx.2]
  | readCopy idx =>
      have hq : (1 + 4 * idx.1) / 4 = idx.1 := by omega
      have hm : (1 + 4 * idx.1) % 4 = 1 := by omega
      simp [OpCaller.toNat, OpCaller.ofNat, hq, hm, idx.2]
  | readCheck idx =>
      have hq : (2 + 4 * idx.1) / 4 = idx.1 := by omega
      have hm : (2 + 4 * idx.1) % 4 = 2 := by omega
      simp [OpCaller.toNat, OpCaller.ofNat, hq, hm, idx.2]
  | readDec idx =>
      have hq : (3 + 4 * idx.1) / 4 = idx.1 := by omega
      have hm : (3 + 4 * idx.1) % 4 = 3 := by omega
      simp [OpCaller.toNat, OpCaller.ofNat, hq, hm, idx.2]

private inductive LSExecState (N R' : Nat) : Type where
  | initStart
  | initWriteZero (r : Fin R')
  | initCheckIn
  | initRewindIn
  | initAppendWrite (r : Fin R')
  | evalStmt (idx : Fin N)
  | readRewind (idx : Fin N) (b : Bool)
  | opEnter (c : OpCaller N) (flag : Bool)
  | opCheckHead (c : OpCaller N) (flag : Bool)
  | opScanFwd (c : OpCaller N) (r : Fin R') (flag b1 b2 : Bool)
  | opScanBwd (c : OpCaller N) (r : Fin R') (o1 o2 flag : Bool)
  | opWriteFwd (c : OpCaller N) (r : Fin R') (o1 o2 flag : Bool)
  | opRewindHead (c : OpCaller N) (flag : Bool)
  | opRewindLoop (c : OpCaller N) (flag : Bool)
  deriving DecidableEq

private def bool3ToNat (b1 b2 b3 : Bool) : Nat :=
  (if b1 then 1 else 0) + 2 * (if b2 then 1 else 0) + 4 * (if b3 then 1 else 0)

private def bool3OfNat (k : Nat) : Bool × Bool × Bool :=
  (k % 2 == 1, (k / 2) % 2 == 1, (k / 4) % 2 == 1)

private theorem bool3OfNat_toNat (b1 b2 b3 : Bool) :
    bool3OfNat (bool3ToNat b1 b2 b3) = (b1, b2, b3) := by
  cases b1 <;> cases b2 <;> cases b3 <;> rfl

private theorem bool3ToNat_lt (b1 b2 b3 : Bool) : bool3ToNat b1 b2 b3 < 8 := by
  cases b1 <;> cases b2 <;> cases b3 <;> decide

private def LSExecState.toNat {N R' : Nat} (_ : 0 < N) (_ : 0 < R')
    (s : LSExecState N R') : Nat :=
  let M := max (1 + 4 * N) N
  let pack (tag c r b : Nat) := tag + 14 * (c + M * (r + R' * b))
  match s with
  | .initStart => pack 0 0 0 0
  | .initWriteZero r => pack 1 0 r.1 0
  | .initCheckIn => pack 2 0 0 0
  | .initRewindIn => pack 3 0 0 0
  | .initAppendWrite r => pack 4 0 r.1 0
  | .evalStmt idx => pack 5 idx.1 0 0
  | .readRewind idx b => pack 6 idx.1 0 (if b then 1 else 0)
  | .opEnter c flag => pack 7 c.toNat 0 (if flag then 1 else 0)
  | .opCheckHead c flag => pack 8 c.toNat 0 (if flag then 1 else 0)
  | .opScanFwd c r flag b1 b2 => pack 9 c.toNat r.1 (bool3ToNat flag b1 b2)
  | .opScanBwd c r o1 o2 flag => pack 10 c.toNat r.1 (bool3ToNat o1 o2 flag)
  | .opWriteFwd c r o1 o2 flag => pack 11 c.toNat r.1 (bool3ToNat o1 o2 flag)
  | .opRewindHead c flag => pack 12 c.toNat 0 (if flag then 1 else 0)
  | .opRewindLoop c flag => pack 13 c.toNat 0 (if flag then 1 else 0)

private def LSExecState.ofNat (N R' : Nat) (hN : 0 < N) (hR : 0 < R') (k : Nat) :
    LSExecState N R' :=
  let M := max (1 + 4 * N) N
  let tag := k % 14
  let q1 := k / 14
  let cIdx := q1 % M
  let q2 := q1 / M
  let rIdx := q2 % R'
  let b := q2 / R'
  let rFin : Fin R' := if h : rIdx < R' then ⟨rIdx, h⟩ else ⟨0, hR⟩
  let nFin : Fin N := if h : cIdx < N then ⟨cIdx, h⟩ else ⟨0, hN⟩
  let caller := OpCaller.ofNat N cIdx
  let b3 := bool3OfNat b
  match tag with
  | 0 => .initStart
  | 1 => .initWriteZero rFin
  | 2 => .initCheckIn
  | 3 => .initRewindIn
  | 4 => .initAppendWrite rFin
  | 5 => .evalStmt nFin
  | 6 => .readRewind nFin (b % 2 == 1)
  | 7 => .opEnter caller (b % 2 == 1)
  | 8 => .opCheckHead caller (b % 2 == 1)
  | 9 => .opScanFwd caller rFin b3.1 b3.2.1 b3.2.2
  | 10 => .opScanBwd caller rFin b3.1 b3.2.1 b3.2.2
  | 11 => .opWriteFwd caller rFin b3.1 b3.2.1 b3.2.2
  | 12 => .opRewindHead caller (b % 2 == 1)
  | _ => .opRewindLoop caller (b % 2 == 1)

private def lsExecNumStates (N R' : Nat) : Nat :=
  14 * max (1 + 4 * N) N * R' * 8

private theorem lsExecNumStates_pos {N R' : Nat} (_hN : 0 < N) (hR : 0 < R') :
    0 < lsExecNumStates N R' := by
  have hm : 0 < max (1 + 4 * N) N := by omega
  unfold lsExecNumStates
  exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) hm) hR) (by decide)

private theorem LSExecState.toNat_lt {N R' : Nat} (hN : 0 < N) (hR : 0 < R')
    (s : LSExecState N R') : s.toNat hN hR < lsExecNumStates N R' := by
  have hm : 0 < max (1 + 4 * N) N := by omega
  have hpack : ∀ tag c r b, tag < 14 → c < max (1 + 4 * N) N → r < R' → b < 8 →
      tag + 14 * (c + max (1 + 4 * N) N * (r + R' * b)) < lsExecNumStates N R' := by
    intro tag c r b h1 h2 h3 h4
    have hc1 : r + R' * b < R' * 8 := by nlinarith
    have hc2 : c + max (1 + 4 * N) N * (r + R' * b) < max (1 + 4 * N) N * (R' * 8) := by
      nlinarith
    unfold lsExecNumStates
    nlinarith
  cases s with
  | initStart => exact hpack 0 0 0 0 (by decide) hm hR (by decide)
  | initWriteZero r => exact hpack 1 0 r.1 0 (by decide) hm r.2 (by decide)
  | initCheckIn => exact hpack 2 0 0 0 (by decide) hm hR (by decide)
  | initRewindIn => exact hpack 3 0 0 0 (by decide) hm hR (by decide)
  | initAppendWrite r => exact hpack 4 0 r.1 0 (by decide) hm r.2 (by decide)
  | evalStmt idx =>
      exact hpack 5 idx.1 0 0 (by decide) (lt_of_lt_of_le idx.2 (le_max_right _ _)) hR (by decide)
  | readRewind idx b =>
      exact hpack 6 idx.1 0 (if b then 1 else 0) (by decide)
        (lt_of_lt_of_le idx.2 (le_max_right _ _)) hR (by cases b <;> decide)
  | opEnter c flag =>
      exact hpack 7 c.toNat 0 (if flag then 1 else 0) (by decide)
        (lt_of_lt_of_le c.toNat_lt (le_max_left _ _)) hR (by cases flag <;> decide)
  | opCheckHead c flag =>
      exact hpack 8 c.toNat 0 (if flag then 1 else 0) (by decide)
        (lt_of_lt_of_le c.toNat_lt (le_max_left _ _)) hR (by cases flag <;> decide)
  | opScanFwd c r flag b1 b2 =>
      exact hpack 9 c.toNat r.1 (bool3ToNat flag b1 b2) (by decide)
        (lt_of_lt_of_le c.toNat_lt (le_max_left _ _)) r.2 (bool3ToNat_lt flag b1 b2)
  | opScanBwd c r o1 o2 flag =>
      exact hpack 10 c.toNat r.1 (bool3ToNat o1 o2 flag) (by decide)
        (lt_of_lt_of_le c.toNat_lt (le_max_left _ _)) r.2 (bool3ToNat_lt o1 o2 flag)
  | opWriteFwd c r o1 o2 flag =>
      exact hpack 11 c.toNat r.1 (bool3ToNat o1 o2 flag) (by decide)
        (lt_of_lt_of_le c.toNat_lt (le_max_left _ _)) r.2 (bool3ToNat_lt o1 o2 flag)
  | opRewindHead c flag =>
      exact hpack 12 c.toNat 0 (if flag then 1 else 0) (by decide)
        (lt_of_lt_of_le c.toNat_lt (le_max_left _ _)) hR (by cases flag <;> decide)
  | opRewindLoop c flag =>
      exact hpack 13 c.toNat 0 (if flag then 1 else 0) (by decide)
        (lt_of_lt_of_le c.toNat_lt (le_max_left _ _)) hR (by cases flag <;> decide)

private theorem LSExecState.ofNat_toNat {N R' : Nat} (hN : 0 < N) (hR : 0 < R')
    (s : LSExecState N R') : LSExecState.ofNat N R' hN hR (s.toNat hN hR) = s := by
  have hm : 0 < max (1 + 4 * N) N := by omega
  have hunpack : ∀ (tag c r b : Nat), tag < 14 → c < max (1 + 4 * N) N → r < R' →
      let k := tag + 14 * (c + max (1 + 4 * N) N * (r + R' * b))
      k % 14 = tag ∧ (k / 14) % max (1 + 4 * N) N = c ∧
      ((k / 14) / max (1 + 4 * N) N) % R' = r ∧
      ((k / 14) / max (1 + 4 * N) N) / R' = b := by
    intro tag c r b h1 h2 h3
    have hq1 : (tag + 14 * (c + max (1 + 4 * N) N * (r + R' * b))) / 14 =
        c + max (1 + 4 * N) N * (r + R' * b) := by
      rw [Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt h1, Nat.zero_add]
    have hq2 : (c + max (1 + 4 * N) N * (r + R' * b)) / max (1 + 4 * N) N = r + R' * b := by
      rw [Nat.add_mul_div_left _ _ hm, Nat.div_eq_of_lt h2, Nat.zero_add]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h1]
    · rw [hq1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h2]
    · rw [hq1, hq2, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h3]
    · rw [hq1, hq2, Nat.add_mul_div_left _ _ hR, Nat.div_eq_of_lt h3, Nat.zero_add]
  cases s with
  | initStart =>
      obtain ⟨ht, hc, hr, hb⟩ := hunpack 0 0 0 0 (by decide) hm hR
      dsimp only [LSExecState.toNat, LSExecState.ofNat]; rw [ht]; rfl
  | initWriteZero r =>
      obtain ⟨ht, hc, hr, hb⟩ := hunpack 1 0 r.1 0 (by decide) hm r.2
      dsimp only [LSExecState.toNat, LSExecState.ofNat]; rw [ht, hr]; simp [r.2]
  | initCheckIn =>
      obtain ⟨ht, hc, hr, hb⟩ := hunpack 2 0 0 0 (by decide) hm hR
      dsimp only [LSExecState.toNat, LSExecState.ofNat]; rw [ht]; rfl
  | initRewindIn =>
      obtain ⟨ht, hc, hr, hb⟩ := hunpack 3 0 0 0 (by decide) hm hR
      dsimp only [LSExecState.toNat, LSExecState.ofNat]; rw [ht]; rfl
  | initAppendWrite r =>
      obtain ⟨ht, hc, hr, hb⟩ := hunpack 4 0 r.1 0 (by decide) hm r.2
      dsimp only [LSExecState.toNat, LSExecState.ofNat]; rw [ht, hr]; simp [r.2]
  | evalStmt idx =>
      obtain ⟨ht, hc, hr, hb⟩ := hunpack 5 idx.1 0 0 (by decide)
        (lt_of_lt_of_le idx.2 (le_max_right _ _)) hR
      dsimp only [LSExecState.toNat, LSExecState.ofNat]; rw [ht, hc]; simp [idx.2]
  | readRewind idx b =>
      obtain ⟨ht, hc, hr, hb⟩ := hunpack 6 idx.1 0 (if b then 1 else 0) (by decide)
        (lt_of_lt_of_le idx.2 (le_max_right _ _)) hR
      dsimp only [LSExecState.toNat, LSExecState.ofNat]; rw [ht, hc, hb]
      cases b <;> simp [idx.2]
  | opEnter c flag =>
      obtain ⟨ht, hc, hr, hb⟩ := hunpack 7 c.toNat 0 (if flag then 1 else 0) (by decide)
        (lt_of_lt_of_le c.toNat_lt (le_max_left _ _)) hR
      dsimp only [LSExecState.toNat, LSExecState.ofNat]; rw [ht, hc, hb]
      cases flag <;> simp [OpCaller.ofNat_toNat]
  | opCheckHead c flag =>
      obtain ⟨ht, hc, hr, hb⟩ := hunpack 8 c.toNat 0 (if flag then 1 else 0) (by decide)
        (lt_of_lt_of_le c.toNat_lt (le_max_left _ _)) hR
      dsimp only [LSExecState.toNat, LSExecState.ofNat]; rw [ht, hc, hb]
      cases flag <;> simp [OpCaller.ofNat_toNat]
  | opScanFwd c r flag b1 b2 =>
      obtain ⟨ht, hc, hr, hb⟩ := hunpack 9 c.toNat r.1 (bool3ToNat flag b1 b2) (by decide)
        (lt_of_lt_of_le c.toNat_lt (le_max_left _ _)) r.2
      dsimp only [LSExecState.toNat, LSExecState.ofNat]; rw [ht, hc, hr, hb]
      simp [r.2, OpCaller.ofNat_toNat, bool3OfNat_toNat]
  | opScanBwd c r o1 o2 flag =>
      obtain ⟨ht, hc, hr, hb⟩ := hunpack 10 c.toNat r.1 (bool3ToNat o1 o2 flag) (by decide)
        (lt_of_lt_of_le c.toNat_lt (le_max_left _ _)) r.2
      dsimp only [LSExecState.toNat, LSExecState.ofNat]; rw [ht, hc, hr, hb]
      simp [r.2, OpCaller.ofNat_toNat, bool3OfNat_toNat]
  | opWriteFwd c r o1 o2 flag =>
      obtain ⟨ht, hc, hr, hb⟩ := hunpack 11 c.toNat r.1 (bool3ToNat o1 o2 flag) (by decide)
        (lt_of_lt_of_le c.toNat_lt (le_max_left _ _)) r.2
      dsimp only [LSExecState.toNat, LSExecState.ofNat]; rw [ht, hc, hr, hb]
      simp [r.2, OpCaller.ofNat_toNat, bool3OfNat_toNat]
  | opRewindHead c flag =>
      obtain ⟨ht, hc, hr, hb⟩ := hunpack 12 c.toNat 0 (if flag then 1 else 0) (by decide)
        (lt_of_lt_of_le c.toNat_lt (le_max_left _ _)) hR
      dsimp only [LSExecState.toNat, LSExecState.ofNat]; rw [ht, hc, hb]
      cases flag <;> simp [OpCaller.ofNat_toNat]
  | opRewindLoop c flag =>
      obtain ⟨ht, hc, hr, hb⟩ := hunpack 13 c.toNat 0 (if flag then 1 else 0) (by decide)
        (lt_of_lt_of_le c.toNat_lt (le_max_left _ _)) hR
      dsimp only [LSExecState.toNat, LSExecState.ofNat]; rw [ht, hc, hb]
      cases flag <;> simp [OpCaller.ofNat_toNat]

private def allStmtsList (P : LSStmtProg) : List (LSStmt P.numRegs P.numProcs) :=
  (List.finRange P.numProcs).flatMap fun f => (P.bodies f).subterms

private theorem allStmtsList_pos (P : LSStmtProg) : 0 < (allStmtsList P).length := by
  have hmem : P.bodies ⟨0, P.numProcs_pos⟩ ∈ allStmtsList P := by
    simp only [allStmtsList, List.mem_flatMap]
    exact ⟨⟨0, P.numProcs_pos⟩, List.mem_finRange _, (P.bodies _).mem_subterms_self⟩
  exact List.length_pos_of_mem hmem

private theorem LSStmt.subterms_trans {R F : Nat} :
    ∀ {s₁ s₂ s₃ : LSStmt R F}, s₁ ∈ s₂.subterms → s₂ ∈ s₃.subterms → s₁ ∈ s₃.subterms
  | _, _, .halt _, h1, h2 => by
      simp only [LSStmt.subterms, List.mem_singleton] at h2
      subst h2; exact h1
  | _, _, .call _, h1, h2 => by
      simp only [LSStmt.subterms, List.mem_singleton] at h2
      subst h2; exact h1
  | s₁, s₂, .seqOp _ onT onF, h1, h2 => by
      simp only [LSStmt.subterms, List.mem_cons, List.mem_append] at h2
      rcases h2 with rfl | hT | hF
      · exact h1
      · exact List.mem_cons_of_mem _ (List.mem_append_left _ (LSStmt.subterms_trans h1 hT))
      · exact List.mem_cons_of_mem _ (List.mem_append_right _ (LSStmt.subterms_trans h1 hF))
  | s₁, s₂, .readBit _ onT onF, h1, h2 => by
      simp only [LSStmt.subterms, List.mem_cons, List.mem_append] at h2
      rcases h2 with rfl | hT | hF
      · exact h1
      · exact List.mem_cons_of_mem _ (List.mem_append_left _ (LSStmt.subterms_trans h1 hT))
      · exact List.mem_cons_of_mem _ (List.mem_append_right _ (LSStmt.subterms_trans h1 hF))

private theorem allStmtsList_mem (P : LSStmtProg) (f : Fin P.numProcs) :
    P.bodies f ∈ allStmtsList P := by
  simp only [allStmtsList, List.mem_flatMap]
  exact ⟨f, List.mem_finRange f, (P.bodies f).mem_subterms_self⟩

private theorem allStmtsList_seqOp (P : LSStmtProg) {op onT onF}
    (h : LSStmt.seqOp op onT onF ∈ allStmtsList P) :
    onT ∈ allStmtsList P ∧ onF ∈ allStmtsList P := by
  simp only [allStmtsList, List.mem_flatMap] at h ⊢
  rcases h with ⟨f, hf, hsub⟩
  have hsub2 := LSStmt.subterms_seqOp (op := op) (onT := onT) (onF := onF)
  exact ⟨⟨f, hf, LSStmt.subterms_trans hsub2.1 hsub⟩,
    ⟨f, hf, LSStmt.subterms_trans hsub2.2 hsub⟩⟩

private theorem allStmtsList_readBit (P : LSStmtProg) {r onT onF}
    (h : LSStmt.readBit r onT onF ∈ allStmtsList P) :
    onT ∈ allStmtsList P ∧ onF ∈ allStmtsList P := by
  simp only [allStmtsList, List.mem_flatMap] at h ⊢
  rcases h with ⟨f, hf, hsub⟩
  have hsub2 := LSStmt.subterms_readBit (r := r) (onT := onT) (onF := onF)
  exact ⟨⟨f, hf, LSStmt.subterms_trans hsub2.1 hsub⟩,
    ⟨f, hf, LSStmt.subterms_trans hsub2.2 hsub⟩⟩

private def stmtIdx (P : LSStmtProg) (s : LSStmt P.numRegs P.numProcs) :
    Fin (allStmtsList P).length :=
  let i := (allStmtsList P).idxOf s
  if h : i < (allStmtsList P).length then ⟨i, h⟩ else ⟨0, allStmtsList_pos P⟩

private def getStmt (P : LSStmtProg) (idx : Fin (allStmtsList P).length) :
    LSStmt P.numRegs P.numProcs :=
  (allStmtsList P).get idx

private theorem stmtIdx_get (P : LSStmtProg) {s : LSStmt P.numRegs P.numProcs}
    (hs : s ∈ allStmtsList P) : getStmt P (stmtIdx P s) = s := by
  have hlt : (allStmtsList P).idxOf s < (allStmtsList P).length := List.idxOf_lt_length_iff.mpr hs
  simp only [getStmt, stmtIdx, hlt, ↓reduceDIte, List.get_eq_getElem]
  exact List.getElem_idxOf hlt

private def liftReg (R : Nat) (r : Fin R) : Fin (R + 1) := ⟨r.1, Nat.lt_succ_of_lt r.2⟩

private def scrReg (R : Nat) : Fin (R + 1) := ⟨R, Nat.lt_succ_self R⟩

private def liftOp {R : Nat} : FrameOp R → FrameOp (R + 1)
  | .setZero r => .setZero (liftReg R r)
  | .setOne r => .setOne (liftReg R r)
  | .copy s d => .copy (liftReg R s) (liftReg R d)
  | .inc r => .inc (liftReg R r)
  | .dec r => .dec (liftReg R r)
  | .cmpEq r1 r2 => .cmpEq (liftReg R r1) (liftReg R r2)
  | .cmpLt r1 r2 => .cmpLt (liftReg R r1) (liftReg R r2)
  | .cmpNz r => .cmpNz (liftReg R r)

private def callerOp (P : LSStmtProg) :
    OpCaller (allStmtsList P).length → FrameOp (P.numRegs + 1)
  | .initInc => .inc ⟨0, Nat.succ_pos _⟩
  | .stmtOp idx =>
      match getStmt P idx with
      | .seqOp op _ _ => liftOp op
      | _ => .setZero (scrReg P.numRegs)
  | .readCopy idx =>
      match getStmt P idx with
      | .readBit r _ _ => .copy (liftReg P.numRegs r) (scrReg P.numRegs)
      | _ => .setZero (scrReg P.numRegs)
  | .readCheck _ => .cmpNz (scrReg P.numRegs)
  | .readDec _ => .dec (scrReg P.numRegs)

private def lsStmtTrans (P : LSStmtProg) :
    LSExecState (allStmtsList P).length (P.numRegs + 1) →
    LSInputSym → BinaryMachine.Symbol →
    Sum Bool (LSExecState (allStmtsList P).length (P.numRegs + 1) ×
      LSMove × BinaryMachine.Symbol × LSMove)
  | .initStart, _, _ =>
      .inr (.initWriteZero ⟨0, Nat.succ_pos _⟩, .stay, none, .right)
  | .initWriteZero r, _, _ =>
      if h : r.1 + 1 < P.numRegs + 1 then
        .inr (.initWriteZero ⟨r.1 + 1, h⟩, .stay, some false, .right)
      else
        .inr (.opRewindHead .initInc false, .stay, some false, .right)
  | .initCheckIn, inSym, _ =>
      if inSym = .rightEnd then .inr (.initRewindIn, .stay, none, .stay)
      else .inr (.opEnter .initInc true, .stay, none, .stay)
  | .initRewindIn, inSym, _ =>
      if inSym = .leftEnd then
        .inr (.evalStmt (stmtIdx P (P.bodies ⟨0, P.numProcs_pos⟩)), .stay, none, .stay)
      else .inr (.initRewindIn, .left, none, .stay)
  | .initAppendWrite r, _, _ =>
      let sym := some (decide (r.1 = 0))
      if h : r.1 + 1 < P.numRegs + 1 then
        .inr (.initAppendWrite ⟨r.1 + 1, h⟩, .stay, sym, .right)
      else
        .inr (.opRewindHead .initInc false, .stay, sym, .right)
  | .evalStmt idx, _, _ =>
      match getStmt P idx with
      | .halt b => .inl b
      | .call f' => .inr (.evalStmt (stmtIdx P (P.bodies f')), .stay, none, .stay)
      | .seqOp op _ _ => .inr (.opEnter (.stmtOp idx) op.initFlag, .stay, none, .stay)
      | .readBit _ _ _ => .inr (.opEnter (.readCopy idx) true, .stay, none, .stay)
  | .readRewind idx b, inSym, _ =>
      if inSym = .leftEnd then
        match getStmt P idx with
        | .readBit _ onT onF =>
            .inr (.evalStmt (stmtIdx P (if b then onT else onF)), .stay, none, .stay)
        | _ => .inl false
      else .inr (.readRewind idx b, .left, none, .stay)
  | .opEnter c flag, _, _ =>
      .inr (.opCheckHead c flag, .stay, none, .right)
  | .opCheckHead c flag, _, wSym =>
      match wSym with
      | none =>
          match c, flag with
          | .initInc, true => .inr (.initAppendWrite ⟨0, Nat.succ_pos _⟩, .stay, none, .stay)
          | _, _ => .inr (.opRewindHead c flag, .stay, none, .stay)
      | some _ => .inr (.opScanFwd c ⟨0, Nat.succ_pos _⟩ flag false false, .stay, wSym, .stay)
  | .opScanFwd c r flag b1 b2, _, wSym =>
      let op := callerOp P c
      let cur := (wSym == some true)
      let b1' := if r = op.r1 then cur else b1
      let b2' := if r = op.r2 then cur else b2
      if h : r.1 + 1 < P.numRegs + 1 then
        .inr (.opScanFwd c ⟨r.1 + 1, h⟩ flag b1' b2', .stay, wSym, .right)
      else
        let st := op.bitStep flag b1' b2'
        .inr (.opScanBwd c r st.1 st.2.1 st.2.2, .stay, wSym, .stay)
  | .opScanBwd c r o1 o2 flag, _, wSym =>
      if 0 < r.1 then
        .inr (.opScanBwd c ⟨r.1 - 1, by omega⟩ o1 o2 flag, .stay, wSym, .left)
      else
        .inr (.opWriteFwd c ⟨0, Nat.succ_pos _⟩ o1 o2 flag, .stay, wSym, .stay)
  | .opWriteFwd c r o1 o2 flag, _, wSym =>
      let op := callerOp P c
      let wSym' := if r = op.r1 then some o1 else if r = op.r2 then some o2 else wSym
      if h : r.1 + 1 < P.numRegs + 1 then
        .inr (.opWriteFwd c ⟨r.1 + 1, h⟩ o1 o2 flag, .stay, wSym', .right)
      else
        .inr (.opCheckHead c flag, .stay, wSym', .right)
  | .opRewindHead c flag, _, wSym =>
      .inr (.opRewindLoop c flag, .stay, wSym, .left)
  | .opRewindLoop c flag, inSym, wSym =>
      match wSym with
      | some _ => .inr (.opRewindLoop c flag, .stay, wSym, .left)
      | none =>
          match c with
          | .initInc => .inr (.initCheckIn, .right, none, .stay)
          | .stmtOp idx =>
              match getStmt P idx with
              | .seqOp op onT onF =>
                  let takeT := match op with
                    | .cmpEq _ _ | .cmpLt _ _ | .cmpNz _ => flag
                    | _ => true
                  .inr (.evalStmt (stmtIdx P (if takeT then onT else onF)), .stay, none, .stay)
              | _ => .inl false
          | .readCopy idx =>
              .inr (.opEnter (.readCheck idx) (FrameOp.cmpNz (scrReg P.numRegs)).initFlag,
                .right, none, .stay)
          | .readCheck idx =>
              if !flag then
                let b := (inSym == .bit true)
                .inr (.readRewind idx b, .stay, none, .stay)
              else
                .inr (.opEnter (.readDec idx) (FrameOp.dec (scrReg P.numRegs)).initFlag,
                  .stay, none, .stay)
          | .readDec idx =>
              .inr (.opEnter (.readCheck idx) (FrameOp.cmpNz (scrReg P.numRegs)).initFlag,
                .right, none, .stay)

private def compileLSStmtProg (P : LSStmtProg) : LogSpaceProg :=
  let N := (allStmtsList P).length
  let R' := P.numRegs + 1
  let hN := allStmtsList_pos P
  let hR : 0 < R' := Nat.succ_pos _
  { numStates := lsExecNumStates N R'
    numStates_pos := lsExecNumStates_pos hN hR
    trans := fun q inSym wSym =>
      match lsStmtTrans P (LSExecState.ofNat N R' hN hR q.1) inSym wSym with
      | .inl b => .halt b
      | .inr (s', inM, wS, wM) => .cont ⟨s'.toNat hN hR, s'.toNat_lt hN hR⟩ inM wS wM }

private def tapeSplit (pre xs : List BinaryMachine.Symbol) (idx : Nat)
    (post : List BinaryMachine.Symbol) : BinaryMachine.TapeData :=
  if h : idx < xs.length then
    ((xs.take idx).reverse ++ pre, xs[idx], xs.drop (idx + 1) ++ post)
  else
    (xs.reverse ++ pre, post.head?.getD none, post.tail)

private theorem tapeSplit_space (pre xs : List BinaryMachine.Symbol) (idx : Nat)
    (post : List BinaryMachine.Symbol) (q : Nat) :
    SpaceBounded (pre.length + xs.length + post.length + 1) (q, tapeSplit pre xs idx post) := by
  unfold SpaceBounded tapeSplit
  split_ifs with h
  · dsimp only
    have htake : (xs.take idx).length = idx := List.length_take_of_le (Nat.le_of_lt h)
    have hdrop : (xs.drop (idx + 1)).length = xs.length - (idx + 1) := List.length_drop
    simp only [List.length_append, List.length_reverse, htake, hdrop]
    omega
  · dsimp only
    simp only [List.length_append, List.length_reverse, List.length_tail]
    omega

private theorem tapeSplit_zero_cons (pre : List BinaryMachine.Symbol)
    (hd : BinaryMachine.Symbol) (tl post : List BinaryMachine.Symbol) :
    tapeSplit pre (hd :: tl) 0 post = (pre, hd, tl ++ post) := rfl

private theorem tapeSplit_end (pre xs post : List BinaryMachine.Symbol) :
    tapeSplit pre xs xs.length post = (xs.reverse ++ pre, post.head?.getD none, post.tail) := by
  simp [tapeSplit]

private theorem tapeSplit_append_end (pre xs ys post : List BinaryMachine.Symbol) :
    tapeSplit pre (xs ++ ys) (xs.length + ys.length) post =
      tapeSplit (ys.reverse ++ xs.reverse ++ pre) [] 0 post := by
  simp [tapeSplit, List.append_assoc]

private theorem tapeSplit_right (pre xs : List BinaryMachine.Symbol) (idx : Nat)
    (post : List BinaryMachine.Symbol) (h : idx < xs.length) :
    BinaryMachine.right (tapeSplit pre xs idx post) = tapeSplit pre xs (idx + 1) post := by
  simp only [tapeSplit, h, ↓reduceDIte, BinaryMachine.right]
  have htake : (xs.take (idx + 1)).reverse = xs[idx] :: (xs.take idx).reverse := by
    rw [take_succ_eq_cf xs idx h, List.reverse_append, List.reverse_singleton, List.singleton_append]
  by_cases h1 : idx + 1 < xs.length
  · have hdrop : xs.drop (idx + 1) = xs[idx + 1] :: xs.drop (idx + 2) :=
      drop_eq_cons_cf xs (idx + 1) h1
    simp only [h1, ↓reduceDIte, hdrop, List.cons_append, List.head?_cons, Option.getD_some,
      List.tail_cons, htake, List.cons_append]
  · have heq : idx + 1 = xs.length := by omega
    have hdrop : xs.drop (idx + 1) = [] := List.drop_of_length_le (by omega)
    have htake_full : xs.take (idx + 1) = xs := by rw [heq, List.take_length]
    rw [htake_full] at htake
    simp only [h1, ↓reduceDIte, hdrop, List.nil_append, htake]
    rfl

private theorem tapeSplit_left (pre xs : List BinaryMachine.Symbol) (idx : Nat)
    (p : BinaryMachine.Symbol) (ps : List BinaryMachine.Symbol) (h : idx + 1 ≤ xs.length) :
    BinaryMachine.left (tapeSplit pre xs (idx + 1) (p :: ps)) =
      tapeSplit pre xs idx (p :: ps) := by
  have hlt : idx < xs.length := by omega
  have htake : (xs.take (idx + 1)).reverse = xs[idx] :: (xs.take idx).reverse := by
    rw [take_succ_eq_cf xs idx hlt, List.reverse_append, List.reverse_singleton,
      List.singleton_append]
  by_cases h1 : idx + 1 < xs.length
  · have hdrop_lt : xs.drop (idx + 1) = xs[idx + 1] :: xs.drop (idx + 2) :=
      drop_eq_cons_cf xs (idx + 1) h1
    simp only [tapeSplit, h1, ↓reduceDIte, hlt, BinaryMachine.left, htake, List.cons_append,
      List.tail_cons, List.head?_cons, Option.getD_some, hdrop_lt]
  · have heq : idx + 1 = xs.length := by omega
    have htake_full : xs.take (idx + 1) = xs := by rw [heq, List.take_length]
    have hdrop_nil : xs.drop (idx + 1) = [] := List.drop_of_length_le (by omega)
    rw [htake_full] at htake
    simp only [tapeSplit, h1, ↓reduceDIte, hlt, BinaryMachine.left, htake, List.cons_append,
      List.tail_cons, List.head?_cons, Option.getD_some, hdrop_nil, List.nil_append]

private theorem take_set_of_le_cf {α : Type _} (xs : List α) (i j : Nat) (v : α) (h : j ≤ i) :
    (xs.set i v).take j = xs.take j := by
  induction xs generalizing i j with
  | nil => rfl
  | cons a tl ih =>
      rcases i with _ | i <;> rcases j with _ | j
      · rfl
      · exfalso; omega
      · rfl
      · simp only [List.set_cons_succ, List.take_succ_cons, ih i j (by omega)]

private theorem drop_set_of_lt_cf {α : Type _} (xs : List α) (i j : Nat) (v : α) (h : i < j) :
    (xs.set i v).drop j = xs.drop j := by
  induction xs generalizing i j with
  | nil => rfl
  | cons a tl ih =>
      rcases j with _ | j
      · exfalso; omega
      · rcases i with _ | i
        · simp [List.set_cons_zero]
        · simp only [List.set_cons_succ, List.drop_succ_cons, ih i j (by omega)]

private theorem tapeSplit_write (pre xs : List BinaryMachine.Symbol) (idx : Nat)
    (post : List BinaryMachine.Symbol) (sym : BinaryMachine.Symbol) (h : idx < xs.length) :
    BinaryMachine.write sym (tapeSplit pre xs idx post) =
      tapeSplit pre (xs.set idx sym) idx post := by
  have hlt : idx < (xs.set idx sym).length := by simpa using h
  have htake : (xs.set idx sym).take idx = xs.take idx :=
    take_set_of_le_cf xs idx idx sym le_rfl
  have hdrop : (xs.set idx sym).drop (idx + 1) = xs.drop (idx + 1) :=
    drop_set_of_lt_cf xs idx (idx + 1) sym (Nat.lt_succ_self _)
  simp only [tapeSplit, h, hlt, ↓reduceDIte, BinaryMachine.write, htake, hdrop,
    List.getElem_set_self]

private def compileLSStateCfg (P : LSStmtProg)
    (s : LSExecState (allStmtsList P).length (P.numRegs + 1)) (inPos : Nat)
    (work : BinaryMachine.TapeData) : LogSpaceConfig :=
  ⟨s.toNat (allStmtsList_pos P) (Nat.succ_pos P.numRegs), inPos, work⟩

private theorem compileLS_step_cont (P : LSStmtProg) (x : Word)
    (s s' : LSExecState (allStmtsList P).length (P.numRegs + 1))
    (inPos : Nat) (work : BinaryMachine.TapeData)
    (inM : LSMove) (wS : BinaryMachine.Symbol) (wM : LSMove)
    (htr : lsStmtTrans P s (readLSInput x inPos) work.2.1 = .inr (s', inM, wS, wM)) :
    stepLSConfig (compileLSStmtProg P) x (compileLSStateCfg P s inPos work) =
      .inr (compileLSStateCfg P s' (inM.applyInput x.length inPos)
        (wM.applyWork (BinaryMachine.write wS work))) := by
  have hlt := s.toNat_lt (allStmtsList_pos P) (Nat.succ_pos P.numRegs)
  dsimp only [stepLSConfig, compileLSStmtProg, compileLSStateCfg]
  simp only [hlt, ↓reduceDIte]
  rw [LSExecState.ofNat_toNat]
  rw [htr]

private theorem compileLS_step_halt (P : LSStmtProg) (x : Word)
    (s : LSExecState (allStmtsList P).length (P.numRegs + 1))
    (inPos : Nat) (work : BinaryMachine.TapeData) (b : Bool)
    (htr : lsStmtTrans P s (readLSInput x inPos) work.2.1 = .inl b) :
    stepLSConfig (compileLSStmtProg P) x (compileLSStateCfg P s inPos work) = .inl b := by
  have hlt := s.toNat_lt (allStmtsList_pos P) (Nat.succ_pos P.numRegs)
  dsimp only [stepLSConfig, compileLSStmtProg, compileLSStateCfg]
  simp only [hlt, ↓reduceDIte]
  rw [LSExecState.ofNat_toNat]
  rw [htr]

private def SpaceRunTo (P : LSStmtProg) (x : Word) (S : Nat) (c₁ c₂ : LogSpaceConfig) : Prop :=
  ∃ t : Nat, runLSFrom (compileLSStmtProg P) x t c₁ = .inr c₂ ∧
    ∀ u ≤ t, match runLSFrom (compileLSStmtProg P) x u c₁ with
      | .inr cfg => SpaceBounded S (cfg.state, cfg.work)
      | .inl _ => True

private theorem SpaceRunTo.refl {P : LSStmtProg} {x : Word} {S : Nat} {c : LogSpaceConfig}
    (hs : SpaceBounded S (c.state, c.work)) : SpaceRunTo P x S c c :=
  ⟨0, rfl, fun u hu => by
    have : u = 0 := Nat.le_zero.mp hu
    subst this; exact hs⟩

private theorem SpaceRunTo.step {P : LSStmtProg} {x : Word} {S : Nat} {c₁ c₂ : LogSpaceConfig}
    (hstep : stepLSConfig (compileLSStmtProg P) x c₁ = .inr c₂)
    (hs₁ : SpaceBounded S (c₁.state, c₁.work))
    (hs₂ : SpaceBounded S (c₂.state, c₂.work)) : SpaceRunTo P x S c₁ c₂ :=
  ⟨1, by simp [runLSFrom, hstep], fun u hu => by
    rcases u with _ | u
    · exact hs₁
    · have : u = 0 := by omega
      subst this
      simp [runLSFrom, hstep, hs₂]⟩

private theorem SpaceRunTo.trans {P : LSStmtProg} {x : Word} {S : Nat}
    {c₁ c₂ c₃ : LogSpaceConfig}
    (h₁ : SpaceRunTo P x S c₁ c₂) (h₂ : SpaceRunTo P x S c₂ c₃) :
    SpaceRunTo P x S c₁ c₃ := by
  rcases h₁ with ⟨t₁, hr₁, hs₁⟩
  rcases h₂ with ⟨t₂, hr₂, hs₂⟩
  refine ⟨t₁ + t₂, ?_, ?_⟩
  · rw [runLSFrom_add, hr₁]; exact hr₂
  · intro u hu
    by_cases hu1 : u ≤ t₁
    · exact hs₁ u hu1
    · have hu_eq : u = t₁ + (u - t₁) := (Nat.add_sub_of_le (Nat.le_of_not_ge hu1)).symm
      rw [hu_eq, runLSFrom_add, hr₁]
      exact hs₂ (u - t₁) (by omega)

private theorem spaceRun_halt {P : LSStmtProg} {x : Word} {S : Nat} {c₁ c₂ : LogSpaceConfig}
    {b : Bool} (hrun : SpaceRunTo P x S c₁ c₂)
    (hhalt : stepLSConfig (compileLSStmtProg P) x c₂ = .inl b) :
    ∃ t : Nat, runLSFrom (compileLSStmtProg P) x t c₁ = .inl b ∧
      ∀ u ≤ t, match runLSFrom (compileLSStmtProg P) x u c₁ with
        | .inr cfg => SpaceBounded S (cfg.state, cfg.work)
        | .inl _ => True := by
  rcases hrun with ⟨t, hr, hs⟩
  refine ⟨t + 1, ?_, ?_⟩
  · rw [runLSFrom_add, hr]; simp [runLSFrom, hhalt]
  · intro u hu
    by_cases hu1 : u ≤ t
    · exact hs u hu1
    · have hu_eq : u = t + 1 := by omega
      subst hu_eq
      rw [runLSFrom_add, hr]
      simp [runLSFrom, hhalt]

private theorem spaceRun_compile_step {P : LSStmtProg} {x : Word} {S : Nat}
    (s s' : LSExecState (allStmtsList P).length (P.numRegs + 1))
    (inPos : Nat) (work : BinaryMachine.TapeData)
    (inM : LSMove) (wS : BinaryMachine.Symbol) (wM : LSMove)
    (htr : lsStmtTrans P s (readLSInput x inPos) work.2.1 = .inr (s', inM, wS, wM))
    (hs1 : SpaceBounded S ((compileLSStateCfg P s inPos work).state, work))
    (hs2 : SpaceBounded S ((compileLSStateCfg P s' (inM.applyInput x.length inPos)
      (wM.applyWork (BinaryMachine.write wS work))).state,
      wM.applyWork (BinaryMachine.write wS work))) :
    SpaceRunTo P x S (compileLSStateCfg P s inPos work)
      (compileLSStateCfg P s' (inM.applyInput x.length inPos)
        (wM.applyWork (BinaryMachine.write wS work))) :=
  SpaceRunTo.step (compileLS_step_cont P x s s' inPos work inM wS wM htr) hs1 hs2

private theorem spaceBounded_mono {S₁ S₂ : Nat} {c : BinaryMachine.Config}
    (hle : S₁ ≤ S₂) (h : SpaceBounded S₁ c) : SpaceBounded S₂ c := by
  unfold SpaceBounded at h ⊢; omega

private theorem spaceBounded_state_irrel {S q₁ q₂ : Nat} {w : BinaryMachine.TapeData}
    (h : SpaceBounded S (q₁, w)) : SpaceBounded S (q₂, w) := h

private theorem spaceBounded_tapeSplit (pre xs : List BinaryMachine.Symbol) (idx : Nat)
    (post : List BinaryMachine.Symbol) {S q : Nat}
    (hS : pre.length + xs.length + post.length + 1 ≤ S) :
    SpaceBounded S (q, tapeSplit pre xs idx post) :=
  spaceBounded_mono hS (tapeSplit_space pre xs idx post q)

private theorem frameSlice_getElem (R : Nat) (regs : Fin R → Nat) (k : Nat) (hk : k < R)
    (xs : List BinaryMachine.Symbol) (h : k < xs.length) (hxs : xs = frameSlice R regs) :
    xs[k]'h = some (regs ⟨k, hk⟩ % 2 == 1) := by
  subst hxs
  simp [frameSlice]

private theorem frameSlice_set_bit (R : Nat) (regs : Fin R → Nat) (r1 r2 : Fin R)
    (o1 o2 : Bool) (k : Nat) (hk : k < R) :
    let w' := (fun i : Fin R => if i = r1 then (if o1 then 1 else 0) + 2 * (regs i / 2)
      else if i = r2 then (if o2 then 1 else 0) + 2 * (regs i / 2) else regs i)
    let fs := frameSlice R regs
    (if ⟨k, hk⟩ = r1 then some o1 else if ⟨k, hk⟩ = r2 then some o2
      else fs[k]'(by simp [fs, frameSlice_length, hk])) =
      some (w' ⟨k, hk⟩ % 2 == 1) := by
  intro w' fs
  rw [frameSlice_getElem R regs k hk fs _ rfl]
  by_cases h1 : (⟨k, hk⟩ : Fin R) = r1
  · subst h1
    cases o1 <;> simp [w']
  · by_cases h2 : (⟨k, hk⟩ : Fin R) = r2
    · subst h2
      cases o2 <;> simp [w', h1]
    · simp [w', h1, h2]

private theorem opScanFwd_down (P : LSStmtProg) (x : Word) (S : Nat)
    (c : OpCaller (allStmtsList P).length) (pos : Nat)
    (pre post : List BinaryMachine.Symbol) (regs : Fin (P.numRegs + 1) → Nat) (flag : Bool)
    (hS : pre.length + (P.numRegs + 1) + post.length + 1 ≤ S) :
    ∀ (d k : Nat) (hk : k < P.numRegs + 1), P.numRegs - k = d → ∀ (b1 b2 : Bool),
      ((callerOp P c).r1.1 < k → b1 = (regs (callerOp P c).r1 % 2 == 1)) →
      ((callerOp P c).r2.1 < k → b2 = (regs (callerOp P c).r2 % 2 == 1)) →
      SpaceRunTo P x S
        (compileLSStateCfg P (.opScanFwd c ⟨k, hk⟩ flag b1 b2) pos
          (tapeSplit pre (frameSlice (P.numRegs + 1) regs) k post))
        (compileLSStateCfg P (.opScanBwd c ⟨P.numRegs, Nat.lt_succ_self _⟩
          ((callerOp P c).bitStep flag (regs (callerOp P c).r1 % 2 == 1)
            (regs (callerOp P c).r2 % 2 == 1)).1
          ((callerOp P c).bitStep flag (regs (callerOp P c).r1 % 2 == 1)
            (regs (callerOp P c).r2 % 2 == 1)).2.1
          ((callerOp P c).bitStep flag (regs (callerOp P c).r1 % 2 == 1)
            (regs (callerOp P c).r2 % 2 == 1)).2.2)
          pos (tapeSplit pre (frameSlice (P.numRegs + 1) regs) P.numRegs post)) := by
  intro d
  induction d with
  | zero =>
      intro k hk hd b1 b2 hb1 hb2
      have hk_eq : k = P.numRegs := by omega
      subst hk_eq
      have hlen : P.numRegs < (frameSlice (P.numRegs + 1) regs).length := by
        simp [frameSlice_length]
      have hhead : (tapeSplit pre (frameSlice (P.numRegs + 1) regs) P.numRegs post).2.1 =
          some (regs ⟨P.numRegs, hk⟩ % 2 == 1) := by
        rw [tapeSplit]
        simp only [hlen, ↓reduceDIte]
        exact frameSlice_getElem (P.numRegs + 1) regs P.numRegs hk _ hlen rfl
      have hlt_false : ¬ (P.numRegs + 1 < P.numRegs + 1) := Nat.lt_irrefl _
      let b1' := if (⟨P.numRegs, hk⟩ : Fin (P.numRegs + 1)) = (callerOp P c).r1 then
          (regs ⟨P.numRegs, hk⟩ % 2 == 1) else b1
      let b2' := if (⟨P.numRegs, hk⟩ : Fin (P.numRegs + 1)) = (callerOp P c).r2 then
          (regs ⟨P.numRegs, hk⟩ % 2 == 1) else b2
      have hb1' : b1' = (regs (callerOp P c).r1 % 2 == 1) := by
        by_cases h1 : (⟨P.numRegs, hk⟩ : Fin (P.numRegs + 1)) = (callerOp P c).r1
        · simp [b1', h1]
        · have hlt1 : (callerOp P c).r1.1 < P.numRegs := by
            have := (callerOp P c).r1.2
            have hne : (callerOp P c).r1.1 ≠ P.numRegs := fun heq => h1 (Fin.ext heq.symm)
            omega
          simpa [b1', h1] using hb1 hlt1
      have hb2' : b2' = (regs (callerOp P c).r2 % 2 == 1) := by
        by_cases h2 : (⟨P.numRegs, hk⟩ : Fin (P.numRegs + 1)) = (callerOp P c).r2
        · simp [b2', h2]
        · have hlt2 : (callerOp P c).r2.1 < P.numRegs := by
            have := (callerOp P c).r2.2
            have hne : (callerOp P c).r2.1 ≠ P.numRegs := fun heq => h2 (Fin.ext heq.symm)
            omega
          simpa [b2', h2] using hb2 hlt2
      let st' := (callerOp P c).bitStep flag b1' b2'
      have htr : lsStmtTrans P (.opScanFwd c ⟨P.numRegs, hk⟩ flag b1 b2)
          (readLSInput x pos)
          (tapeSplit pre (frameSlice (P.numRegs + 1) regs) P.numRegs post).2.1 =
          .inr (.opScanBwd c ⟨P.numRegs, hk⟩ st'.1 st'.2.1 st'.2.2, .stay,
            (tapeSplit pre (frameSlice (P.numRegs + 1) regs) P.numRegs post).2.1, .stay) := by
        dsimp only [lsStmtTrans]
        rw [hhead]
        simp only [b1', b2', st', hlt_false, ↓reduceDIte]
        cases (regs ⟨P.numRegs, hk⟩ % 2 == 1) <;> rfl
      have hwr : BinaryMachine.write
          (tapeSplit pre (frameSlice (P.numRegs + 1) regs) P.numRegs post).2.1
          (tapeSplit pre (frameSlice (P.numRegs + 1) regs) P.numRegs post) =
          tapeSplit pre (frameSlice (P.numRegs + 1) regs) P.numRegs post := by
        rcases tapeSplit pre (frameSlice (P.numRegs + 1) regs) P.numRegs post with ⟨l, h0, r⟩
        rfl
      have hsp : pre.length + (frameSlice (P.numRegs + 1) regs).length + post.length + 1 ≤ S := by
        simpa only [frameSlice_length] using hS
      have hstep := spaceRun_compile_step _ _ pos _ _ _ _ htr
        (spaceBounded_tapeSplit _ _ _ _ hsp)
        (by rw [LSMove.applyWork, hwr]; exact spaceBounded_tapeSplit _ _ _ _ hsp)
      simpa [st', hb1', hb2', hwr, LSMove.applyInput, LSMove.applyWork] using hstep
  | succ d ih =>
      intro k hk hd b1 b2 hb1 hb2
      have hlt_k : k + 1 < P.numRegs + 1 := by omega
      have hlen : k < (frameSlice (P.numRegs + 1) regs).length := by
        simp [frameSlice_length, hk]
      have hhead : (tapeSplit pre (frameSlice (P.numRegs + 1) regs) k post).2.1 =
          some (regs ⟨k, hk⟩ % 2 == 1) := by
        rw [tapeSplit]
        simp only [hlen, ↓reduceDIte]
        exact frameSlice_getElem (P.numRegs + 1) regs k hk _ hlen rfl
      let b1' := if (⟨k, hk⟩ : Fin (P.numRegs + 1)) = (callerOp P c).r1 then
          (regs ⟨k, hk⟩ % 2 == 1) else b1
      let b2' := if (⟨k, hk⟩ : Fin (P.numRegs + 1)) = (callerOp P c).r2 then
          (regs ⟨k, hk⟩ % 2 == 1) else b2
      have htr : lsStmtTrans P (.opScanFwd c ⟨k, hk⟩ flag b1 b2)
          (readLSInput x pos)
          (tapeSplit pre (frameSlice (P.numRegs + 1) regs) k post).2.1 =
          .inr (.opScanFwd c ⟨k + 1, hlt_k⟩ flag b1' b2', .stay,
            (tapeSplit pre (frameSlice (P.numRegs + 1) regs) k post).2.1, .right) := by
        dsimp only [lsStmtTrans]
        rw [hhead]
        simp only [b1', b2', hlt_k, ↓reduceDIte]
        cases (regs ⟨k, hk⟩ % 2 == 1) <;> rfl
      have hwr_r : LSMove.right.applyWork (BinaryMachine.write
          (tapeSplit pre (frameSlice (P.numRegs + 1) regs) k post).2.1
          (tapeSplit pre (frameSlice (P.numRegs + 1) regs) k post)) =
          tapeSplit pre (frameSlice (P.numRegs + 1) regs) (k + 1) post := by
        dsimp only [LSMove.applyWork]
        rw [show BinaryMachine.write
          (tapeSplit pre (frameSlice (P.numRegs + 1) regs) k post).2.1
          (tapeSplit pre (frameSlice (P.numRegs + 1) regs) k post) =
          tapeSplit pre (frameSlice (P.numRegs + 1) regs) k post by
            rcases tapeSplit pre (frameSlice (P.numRegs + 1) regs) k post with ⟨l, h0, r⟩; rfl]
        exact tapeSplit_right pre (frameSlice (P.numRegs + 1) regs) k post hlen
      have hsp : pre.length + (frameSlice (P.numRegs + 1) regs).length + post.length + 1 ≤ S := by
        simpa only [frameSlice_length] using hS
      have hstep1 := spaceRun_compile_step _ _ pos _ _ _ _ htr
        (spaceBounded_tapeSplit _ _ _ _ hsp)
        (by rw [hwr_r]; exact spaceBounded_tapeSplit _ _ _ _ hsp)
      rw [hwr_r] at hstep1
      have hb1_next : (callerOp P c).r1.1 < k + 1 →
          b1' = (regs (callerOp P c).r1 % 2 == 1) := by
        intro hr
        by_cases hkr : (⟨k, hk⟩ : Fin (P.numRegs + 1)) = (callerOp P c).r1
        · simp [b1', hkr]
        · have hlt1 : (callerOp P c).r1.1 < k := by
            have hne : k ≠ (callerOp P c).r1.1 := fun heq => hkr (Fin.ext heq)
            omega
          simpa [b1', hkr] using hb1 hlt1
      have hb2_next : (callerOp P c).r2.1 < k + 1 →
          b2' = (regs (callerOp P c).r2 % 2 == 1) := by
        intro hr
        by_cases hkr : (⟨k, hk⟩ : Fin (P.numRegs + 1)) = (callerOp P c).r2
        · simp [b2', hkr]
        · have hlt2 : (callerOp P c).r2.1 < k := by
            have hne : k ≠ (callerOp P c).r2.1 := fun heq => hkr (Fin.ext heq)
            omega
          simpa [b2', hkr] using hb2 hlt2
      exact hstep1.trans (ih (k + 1) hlt_k (by omega) b1' b2' hb1_next hb2_next)

private theorem opScanFwd_run (P : LSStmtProg) (x : Word) (S : Nat)
    (c : OpCaller (allStmtsList P).length) (pos : Nat)
    (pre post : List BinaryMachine.Symbol) (regs : Fin (P.numRegs + 1) → Nat) (flag : Bool)
    (hS : pre.length + (P.numRegs + 1) + post.length + 1 ≤ S)
    (k : Nat) (hk : k < P.numRegs + 1) (b1 b2 : Bool)
    (hb1 : (callerOp P c).r1.1 < k → b1 = (regs (callerOp P c).r1 % 2 == 1))
    (hb2 : (callerOp P c).r2.1 < k → b2 = (regs (callerOp P c).r2 % 2 == 1)) :
    let st := (callerOp P c).bitStep flag (regs (callerOp P c).r1 % 2 == 1)
      (regs (callerOp P c).r2 % 2 == 1)
    SpaceRunTo P x S
      (compileLSStateCfg P (.opScanFwd c ⟨k, hk⟩ flag b1 b2) pos
        (tapeSplit pre (frameSlice (P.numRegs + 1) regs) k post))
      (compileLSStateCfg P (.opScanBwd c ⟨P.numRegs, Nat.lt_succ_self _⟩ st.1 st.2.1 st.2.2)
        pos (tapeSplit pre (frameSlice (P.numRegs + 1) regs) P.numRegs post)) :=
  opScanFwd_down P x S c pos pre post regs flag hS (P.numRegs - k) k hk rfl b1 b2 hb1 hb2

private theorem opScanBwd_run (P : LSStmtProg) (x : Word) (S : Nat)
    (c : OpCaller (allStmtsList P).length) (pos : Nat)
    (pre : List BinaryMachine.Symbol) (p : BinaryMachine.Symbol) (ps : List BinaryMachine.Symbol)
    (regs : Fin (P.numRegs + 1) → Nat) (o1 o2 flag : Bool)
    (hS : pre.length + (P.numRegs + 1) + (p :: ps).length + 1 ≤ S) :
    ∀ (k : Nat) (hk : k < P.numRegs + 1),
      SpaceRunTo P x S
        (compileLSStateCfg P (.opScanBwd c ⟨k, hk⟩ o1 o2 flag) pos
          (tapeSplit pre (frameSlice (P.numRegs + 1) regs) k (p :: ps)))
        (compileLSStateCfg P (.opWriteFwd c ⟨0, Nat.succ_pos _⟩ o1 o2 flag) pos
          (tapeSplit pre (frameSlice (P.numRegs + 1) regs) 0 (p :: ps)))
  | 0, hk => by
      have htr : lsStmtTrans P (.opScanBwd c ⟨0, hk⟩ o1 o2 flag) (readLSInput x pos)
          (tapeSplit pre (frameSlice (P.numRegs + 1) regs) 0 (p :: ps)).2.1 =
          .inr (.opWriteFwd c ⟨0, Nat.succ_pos _⟩ o1 o2 flag, .stay,
            (tapeSplit pre (frameSlice (P.numRegs + 1) regs) 0 (p :: ps)).2.1, .stay) := by
        dsimp only [lsStmtTrans]
        simp
      have hwr : BinaryMachine.write
          (tapeSplit pre (frameSlice (P.numRegs + 1) regs) 0 (p :: ps)).2.1
          (tapeSplit pre (frameSlice (P.numRegs + 1) regs) 0 (p :: ps)) =
          tapeSplit pre (frameSlice (P.numRegs + 1) regs) 0 (p :: ps) := by
        rcases tapeSplit pre (frameSlice (P.numRegs + 1) regs) 0 (p :: ps) with ⟨l, h0, r⟩; rfl
      have hsp : pre.length + (frameSlice (P.numRegs + 1) regs).length +
          (p :: ps).length + 1 ≤ S := by simpa only [frameSlice_length] using hS
      have hstep := spaceRun_compile_step _ _ pos _ _ _ _ htr
        (spaceBounded_tapeSplit pre (frameSlice (P.numRegs + 1) regs) 0 (p :: ps) hsp)
        (by rw [LSMove.applyWork, hwr]; exact spaceBounded_tapeSplit _ _ _ _ hsp)
      simpa [hwr, LSMove.applyInput, LSMove.applyWork] using hstep
  | k + 1, hk => by
      have hpos : 0 < k + 1 := Nat.succ_pos k
      have htr : lsStmtTrans P (.opScanBwd c ⟨k + 1, hk⟩ o1 o2 flag) (readLSInput x pos)
          (tapeSplit pre (frameSlice (P.numRegs + 1) regs) (k + 1) (p :: ps)).2.1 =
          .inr (.opScanBwd c ⟨k, by omega⟩ o1 o2 flag, .stay,
            (tapeSplit pre (frameSlice (P.numRegs + 1) regs) (k + 1) (p :: ps)).2.1, .left) := by
        simp [lsStmtTrans, hpos]
      have hle : k + 1 ≤ (frameSlice (P.numRegs + 1) regs).length := by
        rw [frameSlice_length]; exact Nat.le_of_lt hk
      have hwl : LSMove.left.applyWork (BinaryMachine.write
          (tapeSplit pre (frameSlice (P.numRegs + 1) regs) (k + 1) (p :: ps)).2.1
          (tapeSplit pre (frameSlice (P.numRegs + 1) regs) (k + 1) (p :: ps))) =
          tapeSplit pre (frameSlice (P.numRegs + 1) regs) k (p :: ps) := by
        dsimp only [LSMove.applyWork]
        rw [show BinaryMachine.write
          (tapeSplit pre (frameSlice (P.numRegs + 1) regs) (k + 1) (p :: ps)).2.1
          (tapeSplit pre (frameSlice (P.numRegs + 1) regs) (k + 1) (p :: ps)) =
          tapeSplit pre (frameSlice (P.numRegs + 1) regs) (k + 1) (p :: ps) by
            rcases tapeSplit pre (frameSlice (P.numRegs + 1) regs) (k + 1) (p :: ps) with
              ⟨l, h0, r⟩; rfl]
        exact tapeSplit_left pre (frameSlice (P.numRegs + 1) regs) k p ps hle
      have hsp : pre.length + (frameSlice (P.numRegs + 1) regs).length +
          (p :: ps).length + 1 ≤ S := by simpa only [frameSlice_length] using hS
      have hstep1 := spaceRun_compile_step _ _ pos _ _ _ _ htr
        (spaceBounded_tapeSplit _ _ _ _ hsp)
        (by rw [hwl]; exact spaceBounded_tapeSplit _ _ _ _ hsp)
      rw [hwl, LSMove.applyInput] at hstep1
      exact hstep1.trans (opScanBwd_run P x S c pos pre p ps regs o1 o2 flag hS k (by omega))

private def mixSlice (R : Nat) (regs w' : Fin R → Nat) (k : Nat) :
    List BinaryMachine.Symbol :=
  (List.finRange R).map fun i => some ((if i.1 < k then w' i else regs i) % 2 == 1)

private theorem mixSlice_length (R : Nat) (regs w' : Fin R → Nat) (k : Nat) :
    (mixSlice R regs w' k).length = R := by
  simp [mixSlice]

private theorem mixSlice_zero (R : Nat) (regs w' : Fin R → Nat) :
    mixSlice R regs w' 0 = frameSlice R regs := by
  simp [mixSlice, frameSlice]

private theorem mixSlice_full (R : Nat) (regs w' : Fin R → Nat) :
    mixSlice R regs w' R = frameSlice R w' := by
  simp only [mixSlice, frameSlice, List.map_inj_left]
  intro i _
  simp [i.2]

private theorem mixSlice_getElem (R : Nat) (regs w' : Fin R → Nat) (k : Nat) (hk : k < R)
    (xs : List BinaryMachine.Symbol) (h : k < xs.length) (hxs : xs = mixSlice R regs w' k) :
    xs[k]'h = some (regs ⟨k, hk⟩ % 2 == 1) := by
  subst hxs
  simp [mixSlice]

private theorem mixSlice_set_succ (R : Nat) (regs w' : Fin R → Nat) (k : Nat) (hk : k < R) :
    (mixSlice R regs w' k).set k (some (w' ⟨k, hk⟩ % 2 == 1)) = mixSlice R regs w' (k + 1) := by
  apply List.ext_getElem (by simp [mixSlice_length])
  intro j hj1 hj2
  have hj : j < R := by simpa [mixSlice_length] using hj1
  by_cases hjk : j = k
  · subst hjk
    simp [mixSlice]
  · have hlt_iff : (j < k) ↔ (j < k + 1) := by omega
    simp [mixSlice, List.getElem_set_ne (by omega : k ≠ j), hlt_iff]

private theorem opWriteFwd_run (P : LSStmtProg) (x : Word) (S : Nat)
    (c : OpCaller (allStmtsList P).length) (pos : Nat)
    (pre post : List BinaryMachine.Symbol) (regs : Fin (P.numRegs + 1) → Nat)
    (o1 o2 flag : Bool) (hS : pre.length + (P.numRegs + 1) + post.length + 1 ≤ S) :
    let op := callerOp P c
    let w' : Fin (P.numRegs + 1) → Nat := fun i =>
      if i = op.r1 then (if o1 then 1 else 0) + 2 * (regs i / 2)
      else if i = op.r2 then (if o2 then 1 else 0) + 2 * (regs i / 2)
      else regs i
    ∀ (d k : Nat) (hk : k < P.numRegs + 1), P.numRegs - k = d →
      SpaceRunTo P x S
        (compileLSStateCfg P (.opWriteFwd c ⟨k, hk⟩ o1 o2 flag) pos
          (tapeSplit pre (mixSlice (P.numRegs + 1) regs w' k) k post))
        (compileLSStateCfg P (.opCheckHead c flag) pos
          (tapeSplit pre (frameSlice (P.numRegs + 1) w') (P.numRegs + 1) post)) := by
  intro op w' d
  induction d with
  | zero =>
      intro k hk hd
      have hk_eq : k = P.numRegs := by omega
      subst hk_eq
      have hlt_false : ¬ (P.numRegs + 1 < P.numRegs + 1) := Nat.lt_irrefl _
      have hlen : P.numRegs < (mixSlice (P.numRegs + 1) regs w' P.numRegs).length := by
        simp [mixSlice_length]
      have hhead : (tapeSplit pre (mixSlice (P.numRegs + 1) regs w' P.numRegs) P.numRegs post).2.1 =
          some (regs ⟨P.numRegs, hk⟩ % 2 == 1) := by
        rw [tapeSplit]; simp only [hlen, ↓reduceDIte]
        exact mixSlice_getElem (P.numRegs + 1) regs w' P.numRegs hk _ hlen rfl
      let wSym' := if (⟨P.numRegs, hk⟩ : Fin (P.numRegs + 1)) = op.r1 then some o1
        else if (⟨P.numRegs, hk⟩ : Fin (P.numRegs + 1)) = op.r2 then some o2
        else (tapeSplit pre (mixSlice (P.numRegs + 1) regs w' P.numRegs) P.numRegs post).2.1
      have hwSym' : wSym' = some (w' ⟨P.numRegs, hk⟩ % 2 == 1) := by
        dsimp only [wSym', w']
        rw [hhead]
        by_cases h1 : (⟨P.numRegs, hk⟩ : Fin (P.numRegs + 1)) = op.r1
        · rw [← h1]; cases o1 <;> simp
        · by_cases h2 : (⟨P.numRegs, hk⟩ : Fin (P.numRegs + 1)) = op.r2
          · rw [← h2]; cases o2 <;> simp [h1]
          · simp [h1, h2]
      have htr : lsStmtTrans P (.opWriteFwd c ⟨P.numRegs, hk⟩ o1 o2 flag) (readLSInput x pos)
          (tapeSplit pre (mixSlice (P.numRegs + 1) regs w' P.numRegs) P.numRegs post).2.1 =
          .inr (.opCheckHead c flag, .stay, wSym', .right) := by
        dsimp only [lsStmtTrans, op, wSym']
        simp only [hlt_false, ↓reduceDIte]
      have hwr_r : LSMove.right.applyWork (BinaryMachine.write wSym'
          (tapeSplit pre (mixSlice (P.numRegs + 1) regs w' P.numRegs) P.numRegs post)) =
          tapeSplit pre (frameSlice (P.numRegs + 1) w') (P.numRegs + 1) post := by
        dsimp only [LSMove.applyWork]
        rw [tapeSplit_write _ _ _ _ _ hlen,
          tapeSplit_right _ _ _ _ (by simpa using hlen),
          hwSym', mixSlice_set_succ _ _ _ _ hk, mixSlice_full]
      have hsp1 : pre.length + (mixSlice (P.numRegs + 1) regs w' P.numRegs).length +
          post.length + 1 ≤ S := by simpa only [mixSlice_length] using hS
      have hsp2 : pre.length + (frameSlice (P.numRegs + 1) w').length +
          post.length + 1 ≤ S := by simpa only [frameSlice_length] using hS
      have hstep := spaceRun_compile_step _ _ pos _ _ _ _ htr
        (spaceBounded_tapeSplit _ _ _ _ hsp1)
        (by rw [hwr_r]; exact spaceBounded_tapeSplit _ _ _ _ hsp2)
      simpa [hwr_r, LSMove.applyInput] using hstep
  | succ d ih =>
      intro k hk hd
      have hlt_k : k + 1 < P.numRegs + 1 := by omega
      have hlen : k < (mixSlice (P.numRegs + 1) regs w' k).length := by
        simp [mixSlice_length, hk]
      have hhead : (tapeSplit pre (mixSlice (P.numRegs + 1) regs w' k) k post).2.1 =
          some (regs ⟨k, hk⟩ % 2 == 1) := by
        rw [tapeSplit]; simp only [hlen, ↓reduceDIte]
        exact mixSlice_getElem (P.numRegs + 1) regs w' k hk _ hlen rfl
      let wSym' := if (⟨k, hk⟩ : Fin (P.numRegs + 1)) = op.r1 then some o1
        else if (⟨k, hk⟩ : Fin (P.numRegs + 1)) = op.r2 then some o2
        else (tapeSplit pre (mixSlice (P.numRegs + 1) regs w' k) k post).2.1
      have hwSym' : wSym' = some (w' ⟨k, hk⟩ % 2 == 1) := by
        dsimp only [wSym', w']
        rw [hhead]
        by_cases h1 : (⟨k, hk⟩ : Fin (P.numRegs + 1)) = op.r1
        · rw [← h1]; cases o1 <;> simp
        · by_cases h2 : (⟨k, hk⟩ : Fin (P.numRegs + 1)) = op.r2
          · rw [← h2]; cases o2 <;> simp [h1]
          · simp [h1, h2]
      have htr : lsStmtTrans P (.opWriteFwd c ⟨k, hk⟩ o1 o2 flag) (readLSInput x pos)
          (tapeSplit pre (mixSlice (P.numRegs + 1) regs w' k) k post).2.1 =
          .inr (.opWriteFwd c ⟨k + 1, hlt_k⟩ o1 o2 flag, .stay, wSym', .right) := by
        dsimp only [lsStmtTrans, op, wSym']
        simp only [hlt_k, ↓reduceDIte]
      have hwr_r : LSMove.right.applyWork (BinaryMachine.write wSym'
          (tapeSplit pre (mixSlice (P.numRegs + 1) regs w' k) k post)) =
          tapeSplit pre (mixSlice (P.numRegs + 1) regs w' (k + 1)) (k + 1) post := by
        dsimp only [LSMove.applyWork]
        rw [tapeSplit_write _ _ _ _ _ hlen,
          tapeSplit_right _ _ _ _ (by simpa using hlen),
          hwSym', mixSlice_set_succ _ _ _ _ hk]
      have hsp1 : pre.length + (mixSlice (P.numRegs + 1) regs w' k).length +
          post.length + 1 ≤ S := by simpa only [mixSlice_length] using hS
      have hsp2 : pre.length + (mixSlice (P.numRegs + 1) regs w' (k + 1)).length +
          post.length + 1 ≤ S := by simpa only [mixSlice_length] using hS
      have hstep1 := spaceRun_compile_step _ _ pos _ _ _ _ htr
        (spaceBounded_tapeSplit _ _ _ _ hsp1)
        (by rw [hwr_r]; exact spaceBounded_tapeSplit _ _ _ _ hsp2)
      rw [hwr_r, LSMove.applyInput] at hstep1
      exact hstep1.trans (ih (k + 1) hlt_k (by omega))

private theorem tapeSplit_zero_append (pre xs ys post : List BinaryMachine.Symbol)
    (hpos : 0 < xs.length) :
    tapeSplit pre (xs ++ ys) 0 post = tapeSplit pre xs 0 (ys ++ post) := by
  rcases xs with _ | ⟨a, tl⟩
  · simp at hpos
  · simp [tapeSplit]

private theorem tapeSplit_end_append (pre xs ys post : List BinaryMachine.Symbol) :
    tapeSplit pre xs xs.length (ys ++ post) = tapeSplit (xs.reverse ++ pre) ys 0 post := by
  rcases ys with _ | ⟨a, tl⟩
  · simp [tapeSplit]
  · simp [tapeSplit]

private theorem head?_cons_tail_cf (xs : List BinaryMachine.Symbol) (hpos : 0 < xs.length) :
    xs.head?.getD none :: xs.tail = xs := by
  cases xs with
  | nil => simp at hpos
  | cons a tl => rfl

private theorem bool_add_two_mul_div2 (b : Bool) (n : Nat) :
    ((if b then 1 else 0) + 2 * n) / 2 = n := by
  cases b <;> dsimp <;> omega

private theorem opCheckHead_run (P : LSStmtProg) (x : Word) (S : Nat)
    (c : OpCaller (allStmtsList P).length) (pos : Nat) :
    ∀ (W : Nat) (pre : List BinaryMachine.Symbol) (regs : Fin (P.numRegs + 1) → Nat) (flag : Bool),
      pre.length + (P.numRegs + 1) * W + 2 ≤ S →
      let op := callerOp P c
      let res := runFrameBit op W flag (regs op.r1) (regs op.r2)
      let w' : Fin (P.numRegs + 1) → Nat := fun i =>
        if i = op.r1 then res.2.1 else if i = op.r2 then res.2.2 else regs i
      SpaceRunTo P x S
        (compileLSStateCfg P (.opCheckHead c flag) pos
          (tapeSplit pre (framesCells (P.numRegs + 1) W regs) 0 [none]))
        (compileLSStateCfg P (.opCheckHead c res.1) pos
          (tapeSplit ((framesCells (P.numRegs + 1) W w').reverse ++ pre) [] 0 [none]))
  | 0, pre, regs, flag, hS => by
      dsimp only [framesCells, runFrameBit, List.reverse_nil, List.nil_append]
      have hsp : pre.length + ([] : List BinaryMachine.Symbol).length +
          ([none] : List BinaryMachine.Symbol).length + 1 ≤ S := by
        simp only [List.length_nil, List.length_singleton]; omega
      exact SpaceRunTo.refl (spaceBounded_tapeSplit pre [] 0 [none] hsp)
  | W + 1, pre, regs, flag, hS => by
      dsimp only
      let op := callerOp P c
      let b1 := regs op.r1 % 2 == 1
      let b2 := regs op.r2 % 2 == 1
      let st := op.bitStep flag b1 b2
      let rest := runFrameBit op W st.2.2 (regs op.r1 / 2) (regs op.r2 / 2)
      let w₀' : Fin (P.numRegs + 1) → Nat := fun i =>
        if i = op.r1 then (if st.1 then 1 else 0) + 2 * (regs i / 2)
        else if i = op.r2 then (if st.2.1 then 1 else 0) + 2 * (regs i / 2)
        else regs i
      let w' : Fin (P.numRegs + 1) → Nat := fun i =>
        if i = op.r1 then (if st.1 then 1 else 0) + 2 * rest.2.1
        else if i = op.r2 then (if st.2.1 then 1 else 0) + 2 * rest.2.2
        else regs i
      let tailCells := framesCells (P.numRegs + 1) W (fun r => regs r / 2)
      let pTail := tailCells ++ [none]
      have h_split_eq : tapeSplit pre (framesCells (P.numRegs + 1) (W + 1) regs) 0 [none] =
          tapeSplit pre (frameSlice (P.numRegs + 1) regs) 0 pTail := by
        dsimp only [framesCells, pTail, tailCells]
        exact tapeSplit_zero_append pre (frameSlice (P.numRegs + 1) regs)
          (framesCells (P.numRegs + 1) W (fun r => regs r / 2)) [none]
          (by simp [frameSlice_length])
      have hlen_fs : 0 < (frameSlice (P.numRegs + 1) regs).length := by simp [frameSlice_length]
      have hhead : (tapeSplit pre (frameSlice (P.numRegs + 1) regs) 0 pTail).2.1 =
          some (regs ⟨0, Nat.succ_pos _⟩ % 2 == 1) := by
        rw [tapeSplit]; simp only [hlen_fs, ↓reduceDIte]
        exact frameSlice_getElem (P.numRegs + 1) regs 0 (Nat.succ_pos _) _ hlen_fs rfl
      have htr : lsStmtTrans P (.opCheckHead c flag) (readLSInput x pos)
          (tapeSplit pre (frameSlice (P.numRegs + 1) regs) 0 pTail).2.1 =
          .inr (.opScanFwd c ⟨0, Nat.succ_pos _⟩ flag false false, .stay,
            (tapeSplit pre (frameSlice (P.numRegs + 1) regs) 0 pTail).2.1, .stay) := by
        dsimp only [lsStmtTrans]; rw [hhead]
      have hS_head : pre.length + (P.numRegs + 1) + pTail.length + 1 ≤ S := by
        dsimp only [pTail, tailCells]
        rw [List.length_append, framesCells_length, List.length_singleton]
        nlinarith
      have hS_fs : pre.length + (frameSlice (P.numRegs + 1) regs).length + pTail.length + 1 ≤ S := by
        simpa only [frameSlice_length] using hS_head
      have hwr : BinaryMachine.write
          (tapeSplit pre (frameSlice (P.numRegs + 1) regs) 0 pTail).2.1
          (tapeSplit pre (frameSlice (P.numRegs + 1) regs) 0 pTail) =
          tapeSplit pre (frameSlice (P.numRegs + 1) regs) 0 pTail := by
        rcases tapeSplit pre (frameSlice (P.numRegs + 1) regs) 0 pTail with ⟨l, h0, r⟩; rfl
      have hstep0 := spaceRun_compile_step _ _ pos _ _ _ _ htr
        (spaceBounded_tapeSplit _ _ _ _ hS_fs)
        (by rw [LSMove.applyWork, hwr]; exact spaceBounded_tapeSplit _ _ _ _ hS_fs)
      rw [hwr, LSMove.applyInput, LSMove.applyWork] at hstep0
      have hfwd := opScanFwd_run P x S c pos pre pTail regs flag hS_head 0 (Nat.succ_pos _)
        false false (fun h => by exfalso; omega) (fun h => by exfalso; omega)
      have hpTail_pos : 0 < pTail.length := by simp [pTail]
      have hpTail_cons : pTail.head?.getD none :: pTail.tail = pTail :=
        head?_cons_tail_cf pTail hpTail_pos
      have hbwd := opScanBwd_run P x S c pos pre (pTail.head?.getD none) pTail.tail regs
        st.1 st.2.1 st.2.2 (by rw [hpTail_cons]; exact hS_head) P.numRegs (Nat.lt_succ_self _)
      rw [hpTail_cons] at hbwd
      have hwrf := opWriteFwd_run P x S c pos pre pTail regs st.1 st.2.1 st.2.2
        hS_head P.numRegs 0 (Nat.succ_pos _) rfl
      rw [mixSlice_zero] at hwrf
      have h_shift_in : tapeSplit pre (frameSlice (P.numRegs + 1) w₀') (P.numRegs + 1) pTail =
          tapeSplit ((frameSlice (P.numRegs + 1) w₀').reverse ++ pre) tailCells 0 [none] := by
        rw [show tapeSplit pre (frameSlice (P.numRegs + 1) w₀') (P.numRegs + 1) pTail =
          tapeSplit pre (frameSlice (P.numRegs + 1) w₀')
            (frameSlice (P.numRegs + 1) w₀').length (tailCells ++ [none]) by
            rw [frameSlice_length]]
        exact tapeSplit_end_append pre (frameSlice (P.numRegs + 1) w₀') tailCells [none]
      have h_tail_run := opCheckHead_run P x S c pos W
        ((frameSlice (P.numRegs + 1) w₀').reverse ++ pre) (fun r => regs r / 2) st.2.2
        (by rw [List.length_append, List.length_reverse, frameSlice_length]; nlinarith)
      have h_wslice : frameSlice (P.numRegs + 1) w₀' = frameSlice (P.numRegs + 1) w' := by
        simp only [frameSlice, List.map_inj_left]
        intro i _
        by_cases h1 : i = op.r1
        · subst h1; simp [w₀', w']
        · by_cases h2 : i = op.r2
          · subst h2; simp [w₀', w', h1]
          · simp [w₀', w', h1, h2]
      have h_tail_wdiv : (fun i : Fin (P.numRegs + 1) =>
          if i = op.r1 then rest.2.1 else if i = op.r2 then rest.2.2 else regs i / 2) =
          (fun r => w' r / 2) := by
        funext i
        by_cases h1 : i = op.r1
        · subst h1; simp [w', bool_add_two_mul_div2]
        · by_cases h2 : i = op.r2
          · subst h2; simp [w', h1, bool_add_two_mul_div2]
          · simp [w', h1, h2]
      have h_fc_eq : (framesCells (P.numRegs + 1) W
          (fun i => if i = op.r1 then rest.2.1 else if i = op.r2 then rest.2.2 else regs i / 2)).reverse ++
          ((frameSlice (P.numRegs + 1) w₀').reverse ++ pre) =
          (framesCells (P.numRegs + 1) (W + 1) w').reverse ++ pre := by
        rw [h_tail_wdiv, h_wslice, framesCells, List.reverse_append, List.append_assoc]
      have hpass1 := hstep0.trans (hfwd.trans (hbwd.trans hwrf))
      dsimp only [op, b1, b2, st, rest] at hpass1 h_shift_in h_tail_run h_fc_eq ⊢
      rw [h_split_eq]
      rw [h_shift_in] at hpass1
      rw [h_fc_eq] at h_tail_run
      exact hpass1.trans h_tail_run

private theorem tapeSplit_left_end (pre xs : List BinaryMachine.Symbol) (hpos : 0 < xs.length) :
    BinaryMachine.left (tapeSplit pre xs xs.length []) =
      tapeSplit pre xs (xs.length - 1) [none] := by
  have hlt : xs.length - 1 < xs.length := by omega
  have hdrop : xs.drop ((xs.length - 1) + 1) = [] := List.drop_of_length_le (by omega)
  have hxs : xs = xs.take (xs.length - 1) ++ [xs[xs.length - 1]] := by
    have heq := List.take_append_drop (xs.length - 1) xs
    rw [drop_eq_cons_cf xs (xs.length - 1) hlt,
      List.drop_of_length_le (by omega)] at heq
    exact heq.symm
  have htake : xs.reverse = xs[xs.length - 1] :: (xs.take (xs.length - 1)).reverse := by
    conv_lhs => rw [hxs, List.reverse_append, List.reverse_singleton, List.singleton_append]
  simp only [tapeSplit, Nat.lt_irrefl, hlt, ↓reduceDIte, List.head?_nil, Option.getD_none,
    List.tail_nil, BinaryMachine.left, htake, List.cons_append, List.tail_cons,
    List.head?_cons, Option.getD_some, hdrop, List.nil_append]

private theorem tapeSplit_left_zero (a : BinaryMachine.Symbol)
    (pre xs post : List BinaryMachine.Symbol) (hpos : 0 < xs.length) :
    BinaryMachine.left (tapeSplit (a :: pre) xs 0 post) = (pre, a, xs ++ post) := by
  simp only [tapeSplit, hpos, ↓reduceDIte, List.take_zero, List.reverse_nil, List.nil_append,
    BinaryMachine.left, List.tail_cons, List.head?_cons, Option.getD_some]
  have hcons : xs[0] :: xs.drop 1 = xs := (drop_eq_cons_cf xs 0 hpos).symm
  rw [← List.cons_append, hcons]

private theorem opRewindLoop_run (P : LSStmtProg) (x : Word) (S : Nat)
    (c : OpCaller (allStmtsList P).length) (pos : Nat)
    (xs : List BinaryMachine.Symbol) (hnone : ∀ s ∈ xs, s ≠ none) (flag : Bool)
    (hS : xs.length + 3 ≤ S) :
    ∀ (k : Nat), k < xs.length →
      SpaceRunTo P x S
        (compileLSStateCfg P (.opRewindLoop c flag) pos (tapeSplit [none] xs k [none]))
        (compileLSStateCfg P (.opRewindLoop c flag) pos ([], none, xs ++ [none]))
  | 0, hk => by
      have hxs_pos : 0 < xs.length := by omega
      have hne : xs[0]'hk ≠ none := hnone _ (List.getElem_mem hk)
      obtain ⟨b, hb⟩ : ∃ b, xs[0]'hk = some b := Option.ne_none_iff_exists'.mp hne
      have hhead : (tapeSplit [none] xs 0 [none]).2.1 = some b := by
        simp [tapeSplit, hk, hb]
      have htr : lsStmtTrans P (.opRewindLoop c flag) (readLSInput x pos)
          (tapeSplit [none] xs 0 [none]).2.1 =
          .inr (.opRewindLoop c flag, .stay,
            (tapeSplit [none] xs 0 [none]).2.1, .left) := by
        dsimp only [lsStmtTrans]
        rw [hhead]
      have hwl : LSMove.left.applyWork (BinaryMachine.write
          (tapeSplit [none] xs 0 [none]).2.1 (tapeSplit [none] xs 0 [none])) =
          ([], none, xs ++ [none]) := by
        dsimp only [LSMove.applyWork]
        rw [show BinaryMachine.write (tapeSplit [none] xs 0 [none]).2.1
          (tapeSplit [none] xs 0 [none]) = tapeSplit [none] xs 0 [none] by
            rcases tapeSplit [none] xs 0 [none] with ⟨l, h0, r⟩; rfl]
        exact tapeSplit_left_zero none [] xs [none] hxs_pos
      have hs1 : SpaceBounded S ((compileLSStateCfg P (.opRewindLoop c flag) pos
          (tapeSplit [none] xs 0 [none])).state, tapeSplit [none] xs 0 [none]) :=
        spaceBounded_tapeSplit [none] xs 0 [none]
          (by simp only [List.length_singleton]; omega)
      have hs2 : SpaceBounded S ((compileLSStateCfg P (.opRewindLoop c flag) pos
          ([], none, xs ++ [none])).state, ([], none, xs ++ [none])) := by
        unfold SpaceBounded
        simp only [List.length_nil, List.length_append, List.length_singleton, Nat.zero_add]
        omega
      have hstep := spaceRun_compile_step _ _ pos _ _ _ _ htr hs1 (by rw [hwl]; exact hs2)
      simpa [hwl, LSMove.applyInput] using hstep
  | k + 1, hk => by
      have hne : xs[k + 1]'hk ≠ none := hnone _ (List.getElem_mem hk)
      obtain ⟨b, hb⟩ : ∃ b, xs[k + 1]'hk = some b := Option.ne_none_iff_exists'.mp hne
      have hhead : (tapeSplit [none] xs (k + 1) [none]).2.1 = some b := by
        simp [tapeSplit, hk, hb]
      have htr : lsStmtTrans P (.opRewindLoop c flag) (readLSInput x pos)
          (tapeSplit [none] xs (k + 1) [none]).2.1 =
          .inr (.opRewindLoop c flag, .stay,
            (tapeSplit [none] xs (k + 1) [none]).2.1, .left) := by
        dsimp only [lsStmtTrans]
        rw [hhead]
      have hwl : LSMove.left.applyWork (BinaryMachine.write
          (tapeSplit [none] xs (k + 1) [none]).2.1 (tapeSplit [none] xs (k + 1) [none])) =
          tapeSplit [none] xs k [none] := by
        dsimp only [LSMove.applyWork]
        rw [show BinaryMachine.write (tapeSplit [none] xs (k + 1) [none]).2.1
          (tapeSplit [none] xs (k + 1) [none]) = tapeSplit [none] xs (k + 1) [none] by
            rcases tapeSplit [none] xs (k + 1) [none] with ⟨l, h0, r⟩; rfl]
        exact tapeSplit_left [none] xs k none [] (by omega)
      have hsp : ([none] : List BinaryMachine.Symbol).length + xs.length +
          ([none] : List BinaryMachine.Symbol).length + 1 ≤ S := by
        simp only [List.length_singleton]; omega
      have hstep1 := spaceRun_compile_step _ _ pos _ _ _ _ htr
        (spaceBounded_tapeSplit _ _ _ _ hsp)
        (by rw [hwl]; exact spaceBounded_tapeSplit _ _ _ _ hsp)
      rw [hwl, LSMove.applyInput] at hstep1
      exact hstep1.trans (opRewindLoop_run P x S c pos xs hnone flag hS k (by omega))

private theorem opRewindHead_run (P : LSStmtProg) (x : Word) (S : Nat)
    (c : OpCaller (allStmtsList P).length) (pos : Nat)
    (xs : List BinaryMachine.Symbol) (hpos : 0 < xs.length)
    (hnone : ∀ s ∈ xs, s ≠ none) (flag : Bool) (hS : xs.length + 3 ≤ S) :
    SpaceRunTo P x S
      (compileLSStateCfg P (.opRewindHead c flag) pos
        ((xs.reverse ++ [none], none, []) : BinaryMachine.TapeData))
      (compileLSStateCfg P (.opRewindLoop c flag) pos ([], none, xs ++ [none])) := by
  have htr : lsStmtTrans P (.opRewindHead c flag) (readLSInput x pos)
      ((xs.reverse ++ [none], none, []) : BinaryMachine.TapeData).2.1 =
      .inr (.opRewindLoop c flag, .stay, none, .left) := rfl
  have hwl : LSMove.left.applyWork (BinaryMachine.write none
      ((xs.reverse ++ [none], none, []) : BinaryMachine.TapeData)) =
      tapeSplit [none] xs (xs.length - 1) [none] := by
    dsimp only [LSMove.applyWork]
    have hts : BinaryMachine.write none
        ((xs.reverse ++ [none], none, []) : BinaryMachine.TapeData) =
        tapeSplit [none] xs xs.length [] := by
      dsimp [BinaryMachine.write]
      simp [tapeSplit]
    rw [hts]
    exact tapeSplit_left_end [none] xs hpos
  have hs1 : SpaceBounded S ((compileLSStateCfg P (.opRewindHead c flag) pos
      ((xs.reverse ++ [none], none, []) : BinaryMachine.TapeData)).state,
      ((xs.reverse ++ [none], none, []) : BinaryMachine.TapeData)) := by
    unfold SpaceBounded; simp; omega
  have hsp : ([none] : List BinaryMachine.Symbol).length + xs.length +
      ([none] : List BinaryMachine.Symbol).length + 1 ≤ S := by
    simp only [List.length_singleton]; omega
  have hstep1 := spaceRun_compile_step _ _ pos _ _ _ _ htr hs1
    (by rw [hwl]; exact spaceBounded_tapeSplit _ _ _ _ hsp)
  rw [hwl, LSMove.applyInput] at hstep1
  exact hstep1.trans (opRewindLoop_run P x S c pos xs hnone flag hS (xs.length - 1) (by omega))

private def FrameOp.takeFlag {R : Nat} (op : FrameOp R) (flag : Bool) : Bool :=
  match op with
  | .cmpEq _ _ | .cmpLt _ _ | .cmpNz _ => flag
  | _ => true

private theorem runFrameBit_denote {R : Nat} (W : Nat) (hW : 0 < W) (op : FrameOp R)
    (regs : Fin R → Nat) (hregs : ∀ i, regs i < 2 ^ W) :
    let res := runFrameBit op W op.initFlag (regs op.r1) (regs op.r2)
    let w' : Fin R → Nat := fun i =>
      if i = op.r1 then res.2.1 else if i = op.r2 then res.2.2 else regs i
    op.takeFlag res.1 = (op.denote W regs).1 ∧ w' = (op.denote W regs).2 := by
  have hne : W ≠ 0 := by omega
  cases op with
  | setZero r =>
      simp only [FrameOp.initFlag, FrameOp.r1, FrameOp.r2, FrameOp.takeFlag, FrameOp.denote,
        runFrameBit_setZero r W true (regs r) (regs r) (hregs r), hne, ↓reduceIte, true_and]
      funext i
      by_cases h1 : i = r <;> simp [updateReg, h1]
  | setOne r =>
      simp only [FrameOp.initFlag, FrameOp.r1, FrameOp.r2, FrameOp.takeFlag, FrameOp.denote,
        runFrameBit_setOne r W true (regs r) (regs r) (hregs r), hne, ↓reduceIte, true_and]
      funext i
      by_cases h1 : i = r <;> simp [updateReg, h1]
  | copy src dst =>
      simp only [FrameOp.initFlag, FrameOp.r1, FrameOp.r2, FrameOp.takeFlag, FrameOp.denote,
        runFrameBit_copy src dst W true (regs src) (regs dst) (hregs src), true_and]
      funext i
      by_cases h1 : i = src <;> by_cases h2 : i = dst <;> simp [updateReg, h1, h2]
  | inc r =>
      simp only [FrameOp.initFlag, FrameOp.r1, FrameOp.r2, FrameOp.takeFlag, FrameOp.denote,
        runFrameBit_inc r W true (regs r) (regs r) (hregs r) (hregs r), ↓reduceIte, true_and]
      funext i
      by_cases h1 : i = r <;> simp [updateReg, h1]
  | dec r =>
      simp only [FrameOp.initFlag, FrameOp.r1, FrameOp.r2, FrameOp.takeFlag, FrameOp.denote,
        runFrameBit_dec r W true (regs r) (regs r) (hregs r) (hregs r), ↓reduceIte, true_and]
      funext i
      by_cases h1 : i = r <;> simp [updateReg, h1]
  | cmpEq r1 r2 =>
      simp only [FrameOp.initFlag, FrameOp.r1, FrameOp.r2, FrameOp.takeFlag, FrameOp.denote,
        runFrameBit_cmpEq r1 r2 W true (regs r1) (regs r2) (hregs r1) (hregs r2), Bool.true_and,
        true_and]
      funext i
      by_cases h12 : r1 = r2
      · subst h12; by_cases h1 : i = r1 <;> simp [h1]
      · by_cases h1 : i = r1 <;> by_cases h2 : i = r2 <;> simp [h1, h2]
        intro heq; exact absurd (h2.trans heq) h1
  | cmpLt r1 r2 =>
      simp only [FrameOp.initFlag, FrameOp.r1, FrameOp.r2, FrameOp.takeFlag, FrameOp.denote,
        runFrameBit_cmpLt r1 r2 W false (regs r1) (regs r2) (hregs r1) (hregs r2)]
      refine ⟨by by_cases heq : regs r1 = regs r2 <;> simp [heq], ?_⟩
      funext i
      by_cases h12 : r1 = r2
      · subst h12; by_cases h1 : i = r1 <;> simp [h1]
      · by_cases h1 : i = r1 <;> by_cases h2 : i = r2 <;> simp [h1, h2]
        intro heq; exact absurd (h2.trans heq) h1
  | cmpNz r =>
      simp only [FrameOp.initFlag, FrameOp.r1, FrameOp.r2, FrameOp.takeFlag, FrameOp.denote,
        runFrameBit_cmpNz r W false (regs r) (regs r) (hregs r) (hregs r), Bool.false_or, true_and]
      funext i
      by_cases h1 : i = r <;> simp [h1]

private def extendRegs {R : Nat} (regs : Fin R → Nat) (scr : Nat) : Fin (R + 1) → Nat :=
  fun i => if h : i.1 < R then regs ⟨i.1, h⟩ else scr

private theorem extendRegs_lift {R : Nat} (regs : Fin R → Nat) (scr : Nat) (r : Fin R) :
    extendRegs regs scr (liftReg R r) = regs r := by
  simp [extendRegs, liftReg, r.2]

private theorem extendRegs_scr {R : Nat} (regs : Fin R → Nat) (scr : Nat) :
    extendRegs regs scr (scrReg R) = scr := by
  simp [extendRegs, scrReg]

private theorem extendRegs_update_lift {R : Nat} (regs : Fin R → Nat) (scr : Nat) (r : Fin R)
    (v : Nat) : updateReg (extendRegs regs scr) (liftReg R r) v = extendRegs (updateReg regs r v) scr := by
  funext i
  dsimp only [updateReg, extendRegs, liftReg]
  by_cases hi : i.1 < R
  · simp only [hi, ↓reduceDIte]
    by_cases hir : (⟨i.1, hi⟩ : Fin R) = r
    · have hil : i = ⟨r.1, Nat.lt_succ_of_lt r.2⟩ := Fin.ext (by simp [← hir])
      simp [hil]
    · have hil : i ≠ ⟨r.1, Nat.lt_succ_of_lt r.2⟩ :=
        fun heq => hir (Fin.ext (by cases heq; rfl))
      simp [hir, hil]
  · have hil : i ≠ ⟨r.1, Nat.lt_succ_of_lt r.2⟩ := fun heq => hi (by cases heq; exact r.2)
    simp [hi, hil]

private theorem extendRegs_update_scr {R : Nat} (regs : Fin R → Nat) (scr v : Nat) :
    updateReg (extendRegs regs scr) (scrReg R) v = extendRegs regs v := by
  funext i
  dsimp only [updateReg, extendRegs, scrReg]
  by_cases hi : i.1 < R
  · have his : i ≠ ⟨R, Nat.lt_succ_self R⟩ := fun heq => by
      have hval : i.1 = R := congrArg Fin.val heq
      rw [hval] at hi
      exact absurd hi (Nat.lt_irrefl R)
    simp [hi, his]
  · have his : i = ⟨R, Nat.lt_succ_self R⟩ :=
      Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ i.2) (Nat.le_of_not_lt hi))
    simp [his]

private theorem extendRegs_lt {R W : Nat} {regs : Fin R → Nat} {scr : Nat}
    (hregs : ∀ r, regs r < 2 ^ W) (hscr : scr < 2 ^ W) : ∀ i, extendRegs regs scr i < 2 ^ W := by
  intro i
  by_cases hi : i.1 < R
  · simp [extendRegs, hi, hregs]
  · simp [extendRegs, hi, hscr]

private theorem liftOp_denote {R : Nat} (W : Nat) (op : FrameOp R) (regs : Fin R → Nat) (scr : Nat) :
    (liftOp op).denote W (extendRegs regs scr) =
      ((op.denote W regs).1, extendRegs (op.denote W regs).2 scr) := by
  cases op with
  | setZero r => simp [liftOp, FrameOp.denote, extendRegs_update_lift]
  | setOne r => simp [liftOp, FrameOp.denote, extendRegs_update_lift]
  | copy s d => simp [liftOp, FrameOp.denote, extendRegs_lift, extendRegs_update_lift]
  | inc r => simp [liftOp, FrameOp.denote, extendRegs_lift, extendRegs_update_lift]
  | dec r => simp [liftOp, FrameOp.denote, extendRegs_lift, extendRegs_update_lift]
  | cmpEq r1 r2 => simp [liftOp, FrameOp.denote, extendRegs_lift]
  | cmpLt r1 r2 => simp [liftOp, FrameOp.denote, extendRegs_lift]
  | cmpNz r => simp [liftOp, FrameOp.denote, extendRegs_lift]

private theorem FrameOp.denote_lt {R W : Nat} (op : FrameOp R) (regs : Fin R → Nat)
    (hregs : ∀ r, regs r < 2 ^ W) : ∀ r, (op.denote W regs).2 r < 2 ^ W := by
  intro r
  cases op with
  | setZero r₀ =>
      dsimp only [FrameOp.denote, updateReg]
      split_ifs <;> [exact Nat.pow_pos (by decide); exact hregs r]
  | setOne r₀ =>
      dsimp only [FrameOp.denote, updateReg]
      split_ifs with h1 h2
      · simp [h2]
      · have hW : 1 ≤ W := Nat.pos_of_ne_zero h2
        calc (1 : Nat) = 2 ^ 0 := rfl
          _ < 2 ^ W := Nat.pow_lt_pow_right (by decide) hW
      · exact hregs r
  | copy src dst =>
      dsimp only [FrameOp.denote, updateReg]
      split_ifs <;> [exact hregs src; exact hregs r]
  | inc r₀ =>
      dsimp only [FrameOp.denote, updateReg]
      split_ifs <;> [exact Nat.mod_lt _ (Nat.pow_pos (by decide)); exact hregs r]
  | dec r₀ =>
      dsimp only [FrameOp.denote, updateReg]
      split_ifs with h1 h2
      · exact Nat.sub_lt (Nat.pow_pos (by decide)) (by decide)
      · have := hregs r₀; omega
      · exact hregs r
  | cmpEq _ _ | cmpLt _ _ | cmpNz _ => exact hregs r

private theorem liftOp_initFlag {R : Nat} (op : FrameOp R) : (liftOp op).initFlag = op.initFlag := by
  cases op <;> rfl

private theorem liftOp_takeFlag {R : Nat} (op : FrameOp R) (b : Bool) :
    (liftOp op).takeFlag b = op.takeFlag b := by
  cases op <;> rfl

private theorem framesCells_start_write (R W : Nat) (hW : 0 < W) (regs : Fin R → Nat)
    (hR : 0 < R) :
    LSMove.right.applyWork (BinaryMachine.write none ([], none, framesCells R W regs ++ [none])) =
      tapeSplit [none] (framesCells R W regs) 0 [none] := by
  let fc := framesCells R W regs
  have hpos : 0 < fc.length := by
    rw [framesCells_length]; exact Nat.mul_pos hR hW
  have hcons : fc = fc[0]'hpos :: fc.drop 1 := by
    simpa only [List.drop_zero] using drop_eq_cons_cf fc 0 hpos
  dsimp only [LSMove.applyWork, BinaryMachine.right, BinaryMachine.write]
  conv_lhs => change ([none], (fc ++ [none]).head?.getD none, (fc ++ [none]).tail)
  have h1 : (fc ++ [none]).head?.getD none = fc[0]'hpos := by
    conv_lhs => rw [hcons, List.cons_append]
    rfl
  have h2 : (fc ++ [none]).tail = fc.drop 1 ++ [none] := by
    conv_lhs => rw [hcons, List.cons_append]
    rfl
  rw [h1, h2]
  simp only [tapeSplit, hpos, ↓reduceDIte, List.take_zero, List.reverse_nil, List.nil_append, fc]

private theorem opPhase_run (P : LSStmtProg) (x : Word) (S W : Nat) (hW : 0 < W)
    (hS : (P.numRegs + 1) * W + 3 ≤ S)
    (c : OpCaller (allStmtsList P).length) (pos : Nat)
    (regs : Fin (P.numRegs + 1) → Nat)
    (hNotAppend : ¬ (c = .initInc ∧
      (runFrameBit (callerOp P c) W (callerOp P c).initFlag
        (regs (callerOp P c).r1) (regs (callerOp P c).r2)).1 = true)) :
    let op := callerOp P c
    let res := runFrameBit op W op.initFlag (regs op.r1) (regs op.r2)
    let w' : Fin (P.numRegs + 1) → Nat := fun i =>
      if i = op.r1 then res.2.1 else if i = op.r2 then res.2.2 else regs i
    SpaceRunTo P x S
      (compileLSStateCfg P (.opEnter c op.initFlag) pos
        ([], none, framesCells (P.numRegs + 1) W regs ++ [none]))
      (compileLSStateCfg P (.opRewindLoop c res.1) pos
        ([], none, framesCells (P.numRegs + 1) W w' ++ [none])) := by
  intro op res w'
  have hfc_pos : 0 < (framesCells (P.numRegs + 1) W regs).length := by
    rw [framesCells_length]; exact Nat.mul_pos (Nat.succ_pos _) hW
  have hfc_pos' : 0 < (framesCells (P.numRegs + 1) W w').length := by
    rw [framesCells_length]; exact Nat.mul_pos (Nat.succ_pos _) hW
  have htr1 : lsStmtTrans P (.opEnter c op.initFlag) (readLSInput x pos) none =
      .inr (.opCheckHead c op.initFlag, .stay, none, .right) := rfl
  have hs_in : SpaceBounded S ((compileLSStateCfg P (.opEnter c op.initFlag) pos
      ([], none, framesCells (P.numRegs + 1) W regs ++ [none])).state,
      ([], none, framesCells (P.numRegs + 1) W regs ++ [none])) := by
    unfold SpaceBounded
    rw [List.length_nil, List.length_append, framesCells_length, List.length_singleton, Nat.zero_add]
    omega
  have hwr1 : LSMove.right.applyWork (BinaryMachine.write none
      ([], none, framesCells (P.numRegs + 1) W regs ++ [none])) =
      tapeSplit [none] (framesCells (P.numRegs + 1) W regs) 0 [none] :=
    framesCells_start_write (P.numRegs + 1) W hW regs (Nat.succ_pos _)
  have hsp1 : ([none] : List BinaryMachine.Symbol).length +
      (framesCells (P.numRegs + 1) W regs).length +
      ([none] : List BinaryMachine.Symbol).length + 1 ≤ S := by
    rw [framesCells_length, List.length_singleton]; omega
  have hstep1 := spaceRun_compile_step _ _ pos _ _ _ _ htr1 hs_in
    (by rw [hwr1]; exact spaceBounded_tapeSplit _ _ _ _ hsp1)
  rw [hwr1, LSMove.applyInput] at hstep1
  have hcheck := opCheckHead_run P x S c pos W [none] regs op.initFlag
    (by simp only [List.length_singleton]; omega)
  have htr_rew : lsStmtTrans P (.opCheckHead c res.1) (readLSInput x pos)
      (tapeSplit ((framesCells (P.numRegs + 1) W w').reverse ++ [none]) [] 0 [none]).2.1 =
      .inr (.opRewindHead c res.1, .stay, none, .stay) := by
    dsimp only [lsStmtTrans, tapeSplit]
    simp only [List.head?_cons, Option.getD_some]
    cases hc : c <;> cases hr : res.1
    all_goals try rfl
    exfalso; exact hNotAppend ⟨hc, hr⟩
  have hrew_eq : tapeSplit ((framesCells (P.numRegs + 1) W w').reverse ++ [none]) [] 0 [none] =
      ((framesCells (P.numRegs + 1) W w').reverse ++ [none], none, []) := by
    simp [tapeSplit]
  have hs_end : SpaceBounded S ((compileLSStateCfg P (.opCheckHead c res.1) pos
      (tapeSplit ((framesCells (P.numRegs + 1) W w').reverse ++ [none]) [] 0 [none])).state,
      tapeSplit ((framesCells (P.numRegs + 1) W w').reverse ++ [none]) [] 0 [none]) := by
    rw [hrew_eq]
    unfold SpaceBounded
    rw [List.length_append, List.length_reverse, framesCells_length, List.length_singleton,
      List.length_nil]
    omega
  have hwr_rew : LSMove.stay.applyWork (BinaryMachine.write none
      (tapeSplit ((framesCells (P.numRegs + 1) W w').reverse ++ [none]) [] 0 [none])) =
      ((framesCells (P.numRegs + 1) W w').reverse ++ [none], none, []) := by
    rw [hrew_eq]; rfl
  have hstep_rew := spaceRun_compile_step _ _ pos _ _ _ _ htr_rew hs_end
    (by rw [hwr_rew, ← hrew_eq]; exact hs_end)
  rw [hwr_rew, LSMove.applyInput] at hstep_rew
  have hrew := opRewindHead_run P x S c pos (framesCells (P.numRegs + 1) W w') hfc_pos'
    (framesCells_none_free _ _ _) res.1 (by rw [framesCells_length]; exact hS)
  exact hstep1.trans (hcheck.trans (hstep_rew.trans hrew))

private def HaltSpaceRun (P : LSStmtProg) (x : Word) (S : Nat) (cfg : LogSpaceConfig) (b : Bool) :
    Prop :=
  ∃ steps : Nat, runLSFrom (compileLSStmtProg P) x steps cfg = .inl b ∧
    ∀ u ≤ steps, match runLSFrom (compileLSStmtProg P) x u cfg with
      | .inr c => SpaceBounded S (c.state, c.work)
      | .inl _ => True

private theorem SpaceRunTo.toHalt {P : LSStmtProg} {x : Word} {S : Nat}
    {c₁ c₂ : LogSpaceConfig} {b : Bool} (h1 : SpaceRunTo P x S c₁ c₂)
    (h2 : HaltSpaceRun P x S c₂ b) : HaltSpaceRun P x S c₁ b := by
  rcases h1 with ⟨t₁, hr₁, hs₁⟩
  rcases h2 with ⟨t₂, hr₂, hs₂⟩
  refine ⟨t₁ + t₂, ?_, ?_⟩
  · rw [runLSFrom_add, hr₁]; exact hr₂
  · intro u hu
    by_cases hu1 : u ≤ t₁
    · exact hs₁ u hu1
    · have hu_eq : u = t₁ + (u - t₁) := (Nat.add_sub_of_le (Nat.le_of_not_ge hu1)).symm
      rw [hu_eq, runLSFrom_add, hr₁]
      exact hs₂ (u - t₁) (by omega)

private theorem readBit_loop_run (P : LSStmtProg) (x : Word) (S W : Nat) (hW : 0 < W)
    (hS : (P.numRegs + 1) * W + 3 ≤ S) (idx : Fin (allStmtsList P).length)
    (regs : Fin P.numRegs → Nat) (hregs : ∀ r, regs r < 2 ^ W) :
    ∀ (v k : Nat), v < 2 ^ W → 1 ≤ k →
      SpaceRunTo P x S
        (compileLSStateCfg P (.opEnter (.readCheck idx) false) (min k (x.length + 1))
          ([], none, framesCells (P.numRegs + 1) W (extendRegs regs v) ++ [none]))
        (compileLSStateCfg P (.readRewind idx
          (readLSInput x (min (v + k) (x.length + 1)) == .bit true))
          (min (v + k) (x.length + 1))
          ([], none, framesCells (P.numRegs + 1) W (extendRegs regs 0) ++ [none]))
  | 0, k, hv, _ => by
      have hphase := opPhase_run P x S W hW hS (.readCheck idx) (min k (x.length + 1))
        (extendRegs regs 0) (fun h => by cases h.1)
      have hden := runFrameBit_denote W hW (FrameOp.cmpNz (scrReg P.numRegs))
        (extendRegs regs 0) (extendRegs_lt hregs hv)
      dsimp only [callerOp] at hphase
      have hres1 : (runFrameBit (FrameOp.cmpNz (scrReg P.numRegs)) W
          (FrameOp.cmpNz (scrReg P.numRegs)).initFlag
          (extendRegs regs 0 (FrameOp.cmpNz (scrReg P.numRegs)).r1)
          (extendRegs regs 0 (FrameOp.cmpNz (scrReg P.numRegs)).r2)).1 = false := by
        simpa [FrameOp.takeFlag, FrameOp.denote, extendRegs_scr] using hden.1
      have hw' : (fun i =>
          if i = (FrameOp.cmpNz (scrReg P.numRegs)).r1 then
            (runFrameBit (FrameOp.cmpNz (scrReg P.numRegs)) W
              (FrameOp.cmpNz (scrReg P.numRegs)).initFlag
              (extendRegs regs 0 (FrameOp.cmpNz (scrReg P.numRegs)).r1)
              (extendRegs regs 0 (FrameOp.cmpNz (scrReg P.numRegs)).r2)).2.1
          else if i = (FrameOp.cmpNz (scrReg P.numRegs)).r2 then
            (runFrameBit (FrameOp.cmpNz (scrReg P.numRegs)) W
              (FrameOp.cmpNz (scrReg P.numRegs)).initFlag
              (extendRegs regs 0 (FrameOp.cmpNz (scrReg P.numRegs)).r1)
              (extendRegs regs 0 (FrameOp.cmpNz (scrReg P.numRegs)).r2)).2.2
          else extendRegs regs 0 i) = extendRegs regs 0 := by
        simpa [FrameOp.denote] using hden.2
      rw [hres1, hw'] at hphase
      have htr_pop : lsStmtTrans P (.opRewindLoop (.readCheck idx) false)
          (readLSInput x (min k (x.length + 1)))
          (([], none, framesCells (P.numRegs + 1) W (extendRegs regs 0) ++ [none]) :
            BinaryMachine.TapeData).2.1 =
          .inr (.readRewind idx (readLSInput x (min k (x.length + 1)) == .bit true),
            .stay, none, .stay) := rfl
      have hs_pop : SpaceBounded S ((compileLSStateCfg P (.opRewindLoop (.readCheck idx) false)
          (min k (x.length + 1))
          ([], none, framesCells (P.numRegs + 1) W (extendRegs regs 0) ++ [none])).state,
          ([], none, framesCells (P.numRegs + 1) W (extendRegs regs 0) ++ [none])) := by
        unfold SpaceBounded
        rw [List.length_nil, List.length_append, framesCells_length, List.length_singleton, Nat.zero_add]
        omega
      have hstep_pop := spaceRun_compile_step _ _ (min k (x.length + 1)) _ _ _ _ htr_pop hs_pop
        (spaceBounded_state_irrel hs_pop)
      simp only [LSMove.applyWork, LSMove.applyInput, BinaryMachine.write, Nat.zero_add] at hstep_pop ⊢
      exact hphase.trans hstep_pop
  | v + 1, k, hv, hk => by
      have hphase1 := opPhase_run P x S W hW hS (.readCheck idx) (min k (x.length + 1))
        (extendRegs regs (v + 1)) (fun h => by cases h.1)
      have hden1 := runFrameBit_denote W hW (FrameOp.cmpNz (scrReg P.numRegs))
        (extendRegs regs (v + 1)) (extendRegs_lt hregs hv)
      dsimp only [callerOp] at hphase1
      have hres1 : (runFrameBit (FrameOp.cmpNz (scrReg P.numRegs)) W
          (FrameOp.cmpNz (scrReg P.numRegs)).initFlag
          (extendRegs regs (v + 1) (FrameOp.cmpNz (scrReg P.numRegs)).r1)
          (extendRegs regs (v + 1) (FrameOp.cmpNz (scrReg P.numRegs)).r2)).1 = true := by
        simpa [FrameOp.takeFlag, FrameOp.denote, extendRegs_scr] using hden1.1
      have hw1 : (fun i =>
          if i = (FrameOp.cmpNz (scrReg P.numRegs)).r1 then
            (runFrameBit (FrameOp.cmpNz (scrReg P.numRegs)) W
              (FrameOp.cmpNz (scrReg P.numRegs)).initFlag
              (extendRegs regs (v + 1) (FrameOp.cmpNz (scrReg P.numRegs)).r1)
              (extendRegs regs (v + 1) (FrameOp.cmpNz (scrReg P.numRegs)).r2)).2.1
          else if i = (FrameOp.cmpNz (scrReg P.numRegs)).r2 then
            (runFrameBit (FrameOp.cmpNz (scrReg P.numRegs)) W
              (FrameOp.cmpNz (scrReg P.numRegs)).initFlag
              (extendRegs regs (v + 1) (FrameOp.cmpNz (scrReg P.numRegs)).r1)
              (extendRegs regs (v + 1) (FrameOp.cmpNz (scrReg P.numRegs)).r2)).2.2
          else extendRegs regs (v + 1) i) = extendRegs regs (v + 1) := by
        simpa [FrameOp.denote] using hden1.2
      rw [hres1, hw1] at hphase1
      have htr_dec : lsStmtTrans P (.opRewindLoop (.readCheck idx) true)
          (readLSInput x (min k (x.length + 1)))
          (([], none, framesCells (P.numRegs + 1) W (extendRegs regs (v + 1)) ++ [none]) :
            BinaryMachine.TapeData).2.1 =
          .inr (.opEnter (.readDec idx) (FrameOp.dec (scrReg P.numRegs)).initFlag,
            .stay, none, .stay) := rfl
      have hs_dec : SpaceBounded S ((compileLSStateCfg P (.opRewindLoop (.readCheck idx) true)
          (min k (x.length + 1))
          ([], none, framesCells (P.numRegs + 1) W (extendRegs regs (v + 1)) ++ [none])).state,
          ([], none, framesCells (P.numRegs + 1) W (extendRegs regs (v + 1)) ++ [none])) := by
        unfold SpaceBounded
        rw [List.length_nil, List.length_append, framesCells_length, List.length_singleton, Nat.zero_add]
        omega
      have hstep_dec := spaceRun_compile_step _ _ (min k (x.length + 1)) _ _ _ _ htr_dec hs_dec
        (spaceBounded_state_irrel hs_dec)
      simp only [LSMove.applyWork, LSMove.applyInput, BinaryMachine.write] at hstep_dec
      have hphase2 := opPhase_run P x S W hW hS (.readDec idx) (min k (x.length + 1))
        (extendRegs regs (v + 1)) (fun h => by cases h.1)
      have hden2 := runFrameBit_denote W hW (FrameOp.dec (scrReg P.numRegs))
        (extendRegs regs (v + 1)) (extendRegs_lt hregs hv)
      dsimp only [callerOp] at hphase2
      have hupd : (FrameOp.dec (scrReg P.numRegs)).denote W (extendRegs regs (v + 1)) =
          (true, extendRegs regs v) := by
        simp [FrameOp.denote, extendRegs_scr, extendRegs_update_scr]
      have hw2 : (fun i =>
          if i = (FrameOp.dec (scrReg P.numRegs)).r1 then
            (runFrameBit (FrameOp.dec (scrReg P.numRegs)) W
              (FrameOp.dec (scrReg P.numRegs)).initFlag
              (extendRegs regs (v + 1) (FrameOp.dec (scrReg P.numRegs)).r1)
              (extendRegs regs (v + 1) (FrameOp.dec (scrReg P.numRegs)).r2)).2.1
          else if i = (FrameOp.dec (scrReg P.numRegs)).r2 then
            (runFrameBit (FrameOp.dec (scrReg P.numRegs)) W
              (FrameOp.dec (scrReg P.numRegs)).initFlag
              (extendRegs regs (v + 1) (FrameOp.dec (scrReg P.numRegs)).r1)
              (extendRegs regs (v + 1) (FrameOp.dec (scrReg P.numRegs)).r2)).2.2
          else extendRegs regs (v + 1) i) = extendRegs regs v := by
        rw [hden2.2, hupd]
      rw [hw2] at hphase2
      let res2 := (runFrameBit (FrameOp.dec (scrReg P.numRegs)) W
        (FrameOp.dec (scrReg P.numRegs)).initFlag
        (extendRegs regs (v + 1) (FrameOp.dec (scrReg P.numRegs)).r1)
        (extendRegs regs (v + 1) (FrameOp.dec (scrReg P.numRegs)).r2)).1
      have htr_next : lsStmtTrans P (.opRewindLoop (.readDec idx) res2)
          (readLSInput x (min k (x.length + 1)))
          (([], none, framesCells (P.numRegs + 1) W (extendRegs regs v) ++ [none]) :
            BinaryMachine.TapeData).2.1 =
          .inr (.opEnter (.readCheck idx) (FrameOp.cmpNz (scrReg P.numRegs)).initFlag,
            .right, none, .stay) := rfl
      have hs_next : SpaceBounded S ((compileLSStateCfg P (.opRewindLoop (.readDec idx) res2)
          (min k (x.length + 1))
          ([], none, framesCells (P.numRegs + 1) W (extendRegs regs v) ++ [none])).state,
          ([], none, framesCells (P.numRegs + 1) W (extendRegs regs v) ++ [none])) := by
        unfold SpaceBounded
        rw [List.length_nil, List.length_append, framesCells_length, List.length_singleton, Nat.zero_add]
        omega
      have hstep_next := spaceRun_compile_step _ _ (min k (x.length + 1)) _ _ _ _ htr_next hs_next
        (spaceBounded_state_irrel hs_next)
      have hmin_eq : LSMove.right.applyInput x.length (min k (x.length + 1)) =
          min (k + 1) (x.length + 1) := by
        dsimp only [LSMove.applyInput]; omega
      simp only [LSMove.applyWork, BinaryMachine.write, hmin_eq, FrameOp.initFlag] at hstep_next
      have hih := readBit_loop_run P x S W hW hS idx regs hregs v (k + 1) (by omega) (by omega)
      rw [show v + (k + 1) = (v + 1) + k by omega] at hih
      exact hphase1.trans (hstep_dec.trans (hphase2.trans (hstep_next.trans hih)))

private theorem spaceBounded_framesWork {S q R W : Nat} {regs : Fin R → Nat}
    (hS : R * W + 2 ≤ S) :
    SpaceBounded S (q, ([], none, framesCells R W regs ++ [none])) := by
  unfold SpaceBounded
  rw [List.length_nil, List.length_append, framesCells_length, List.length_singleton, Nat.zero_add]
  omega

private theorem readLSInput_succ_ne_leftEnd (x : Word) (pos : Nat) :
    readLSInput x (pos + 1) ≠ .leftEnd := by
  dsimp only [readLSInput]
  have h0 : pos + 1 ≠ 0 := Nat.succ_ne_zero pos
  simp only [h0, ↓reduceIte]
  split_ifs <;> intro h <;> cases h

private theorem readRewind_run (P : LSStmtProg) (x : Word) (S W : Nat)
    (hS : (P.numRegs + 1) * W + 3 ≤ S) (idx : Fin (allStmtsList P).length)
    (b : Bool) (regs : Fin (P.numRegs + 1) → Nat) :
    ∀ (pos : Nat), pos ≤ x.length + 1 →
      SpaceRunTo P x S
        (compileLSStateCfg P (.readRewind idx b) pos
          ([], none, framesCells (P.numRegs + 1) W regs ++ [none]))
        (compileLSStateCfg P (.readRewind idx b) 0
          ([], none, framesCells (P.numRegs + 1) W regs ++ [none]))
  | 0, _ => SpaceRunTo.refl (spaceBounded_framesWork (by omega))
  | pos + 1, hpos => by
      have hne_left := readLSInput_succ_ne_leftEnd x pos
      have htr : lsStmtTrans P (.readRewind idx b) (readLSInput x (pos + 1)) none =
          .inr (.readRewind idx b, .left, none, .stay) := by
        dsimp only [lsStmtTrans]
        simp [hne_left]
      have hs : SpaceBounded S ((compileLSStateCfg P (.readRewind idx b) (pos + 1)
          ([], none, framesCells (P.numRegs + 1) W regs ++ [none])).state,
          ([], none, framesCells (P.numRegs + 1) W regs ++ [none])) :=
        spaceBounded_framesWork (by omega)
      have hstep := spaceRun_compile_step _ _ (pos + 1) _ _ _ _ htr hs (spaceBounded_state_irrel hs)
      simp only [LSMove.applyInput, LSMove.applyWork, BinaryMachine.write, Nat.add_sub_cancel] at hstep
      exact hstep.trans (readRewind_run P x S W hS idx b regs pos (by omega))

private theorem readLSInput_bit_eq (x : Word) (v : Nat) :
    (readLSInput x (min (v + 1) (x.length + 1)) == .bit true) =
      (decide (v < x.length) && x[v]?.getD false) := by
  by_cases hv : v < x.length
  · have hmin : min (v + 1) (x.length + 1) = v + 1 := by omega
    rw [hmin]
    dsimp only [readLSInput]
    have hne : v + 1 ≠ 0 := by omega
    have hsub : v + 1 - 1 < x.length := by omega
    simp only [hne, ↓reduceIte, ↓reduceDIte, Nat.add_sub_cancel, List.getElem?_eq_getElem hv,
      Option.getD_some, hv]
    cases x[v] <;> rfl
  · have hmin : min (v + 1) (x.length + 1) = x.length + 1 := by omega
    rw [hmin]
    dsimp only [readLSInput]
    have hne : x.length + 1 ≠ 0 := by omega
    have hnlt : ¬ (x.length + 1 - 1 < x.length) := by omega
    simp only [hne, ↓reduceIte, hnlt, ↓reduceDIte]
    have hnot : ¬ (v < x.length) := hv
    simp [hnot]

private theorem lsStmtTrans_stmtOp_seqOp (P : LSStmtProg) (x : Word) (pos : Nat)
    (idx : Fin (allStmtsList P).length) (op : FrameOp P.numRegs)
    (onT onF : LSStmt P.numRegs P.numProcs) (flag : Bool)
    (hget : getStmt P idx = .seqOp op onT onF) :
    lsStmtTrans P (.opRewindLoop (.stmtOp idx) flag) (readLSInput x pos) none =
      .inr (.evalStmt (stmtIdx P (if op.takeFlag flag then onT else onF)), .stay, none, .stay) := by
  dsimp only [lsStmtTrans]
  rw [hget]
  cases op <;> rfl

private theorem evalLSStmt_run (P : LSStmtProg) (x : Word) (S W : Nat) (hW : 0 < W)
    (hS : (P.numRegs + 1) * W + 3 ≤ S) :
    ∀ (fuel : Nat) (s : LSStmt P.numRegs P.numProcs) (regs : Fin P.numRegs → Nat) (b : Bool),
      s ∈ allStmtsList P → (∀ r, regs r < 2 ^ W) →
      evalLSStmt P x W fuel s regs = some b →
      HaltSpaceRun P x S
        (compileLSStateCfg P (.evalStmt (stmtIdx P s)) 0
          ([], none, framesCells (P.numRegs + 1) W (extendRegs regs 0) ++ [none])) b
  | 0, _, _, _, _, _, hev => by simp [evalLSStmt] at hev
  | _ + 1, .halt b₀, regs, b, hs, _, hev => by
      simp only [evalLSStmt, Option.some.injEq] at hev
      subst hev
      have htr : lsStmtTrans P (.evalStmt (stmtIdx P (.halt b₀))) (readLSInput x 0) none =
          .inl b₀ := by
        dsimp only [lsStmtTrans]
        rw [stmtIdx_get P hs]
      have hs0 : SpaceBounded S ((compileLSStateCfg P (.evalStmt (stmtIdx P (.halt b₀))) 0
          ([], none, framesCells (P.numRegs + 1) W (extendRegs regs 0) ++ [none])).state,
          ([], none, framesCells (P.numRegs + 1) W (extendRegs regs 0) ++ [none])) := by
        unfold SpaceBounded
        rw [List.length_nil, List.length_append, framesCells_length, List.length_singleton, Nat.zero_add]
        omega
      have hstep_halt := compileLS_step_halt P x (.evalStmt (stmtIdx P (.halt b₀))) 0
        ([], none, framesCells (P.numRegs + 1) W (extendRegs regs 0) ++ [none]) b₀ htr
      refine ⟨1, by simp [runLSFrom, hstep_halt], ?_⟩
      intro u hu
      rcases u with _ | u
      · exact hs0
      · have : u = 0 := by omega
        subst this
        simp [runLSFrom, hstep_halt]
  | fuel + 1, .call f', regs, b, hs, hregs, hev => by
      have htr : lsStmtTrans P (.evalStmt (stmtIdx P (.call f'))) (readLSInput x 0) none =
          .inr (.evalStmt (stmtIdx P (P.bodies f')), .stay, none, .stay) := by
        dsimp only [lsStmtTrans]
        rw [stmtIdx_get P hs]
      have hs0 : SpaceBounded S ((compileLSStateCfg P (.evalStmt (stmtIdx P (.call f'))) 0
          ([], none, framesCells (P.numRegs + 1) W (extendRegs regs 0) ++ [none])).state,
          ([], none, framesCells (P.numRegs + 1) W (extendRegs regs 0) ++ [none])) := by
        unfold SpaceBounded
        rw [List.length_nil, List.length_append, framesCells_length, List.length_singleton, Nat.zero_add]
        omega
      have hstep := spaceRun_compile_step _ _ 0 _ _ _ _ htr hs0 (spaceBounded_state_irrel hs0)
      simp only [LSMove.applyInput, LSMove.applyWork, BinaryMachine.write] at hstep
      have hih := evalLSStmt_run P x S W hW hS fuel (P.bodies f') regs b
        (allStmtsList_mem P f') hregs (by simpa [evalLSStmt] using hev)
      exact hstep.toHalt hih
  | fuel + 1, .seqOp op onT onF, regs, b, hs, hregs, hev => by
      have hsub := allStmtsList_seqOp P hs
      have htr1 : lsStmtTrans P (.evalStmt (stmtIdx P (.seqOp op onT onF))) (readLSInput x 0) none =
          .inr (.opEnter (.stmtOp (stmtIdx P (.seqOp op onT onF))) op.initFlag, .stay, none, .stay) := by
        dsimp only [lsStmtTrans]
        rw [stmtIdx_get P hs]
      have hs0 : SpaceBounded S ((compileLSStateCfg P
          (.evalStmt (stmtIdx P (.seqOp op onT onF))) 0
          ([], none, framesCells (P.numRegs + 1) W (extendRegs regs 0) ++ [none])).state,
          ([], none, framesCells (P.numRegs + 1) W (extendRegs regs 0) ++ [none])) := by
        unfold SpaceBounded
        rw [List.length_nil, List.length_append, framesCells_length, List.length_singleton, Nat.zero_add]
        omega
      have hstep1 := spaceRun_compile_step _ _ 0 _ _ _ _ htr1 hs0 (spaceBounded_state_irrel hs0)
      simp only [LSMove.applyInput, LSMove.applyWork, BinaryMachine.write] at hstep1
      have hphase := opPhase_run P x S W hW hS (.stmtOp (stmtIdx P (.seqOp op onT onF))) 0
        (extendRegs regs 0) (fun h => by cases h.1)
      have hcop : callerOp P (.stmtOp (stmtIdx P (.seqOp op onT onF))) = liftOp op := by
        dsimp only [callerOp]; rw [stmtIdx_get P hs]
      have hden := runFrameBit_denote W hW (liftOp op) (extendRegs regs 0)
        (extendRegs_lt hregs (Nat.pow_pos (by decide)))
      dsimp only at hphase hden
      rw [hcop, liftOp_initFlag] at hphase
      rw [liftOp_takeFlag, liftOp_denote] at hden
      set res := runFrameBit (liftOp op) W op.initFlag
        (extendRegs regs 0 (liftOp op).r1) (extendRegs regs 0 (liftOp op).r2)
      have hw_eq : (fun i =>
          if i = (liftOp op).r1 then res.2.1 else if i = (liftOp op).r2 then res.2.2
          else extendRegs regs 0 i) = extendRegs (op.denote W regs).2 0 := by
        simpa [res, liftOp_initFlag] using hden.2
      rw [hw_eq] at hphase
      have htr2 : lsStmtTrans P (.opRewindLoop (.stmtOp (stmtIdx P (.seqOp op onT onF))) res.1)
          (readLSInput x 0)
          (([], none, framesCells (P.numRegs + 1) W (extendRegs (op.denote W regs).2 0) ++ [none]) :
            BinaryMachine.TapeData).2.1 =
          .inr (.evalStmt (stmtIdx P (if op.takeFlag res.1 then onT else onF)),
            .stay, none, .stay) :=
        lsStmtTrans_stmtOp_seqOp P x 0 (stmtIdx P (.seqOp op onT onF)) op onT onF res.1
          (stmtIdx_get P hs)
      have hflag_eq : op.takeFlag res.1 = (op.denote W regs).1 := by
        simpa [res, liftOp_initFlag] using hden.1
      rw [hflag_eq] at htr2
      have hs2 : SpaceBounded S ((compileLSStateCfg P
          (.opRewindLoop (.stmtOp (stmtIdx P (.seqOp op onT onF))) res.1) 0
          ([], none, framesCells (P.numRegs + 1) W (extendRegs (op.denote W regs).2 0) ++
            [none])).state,
          ([], none, framesCells (P.numRegs + 1) W (extendRegs (op.denote W regs).2 0) ++
            [none])) := by
        unfold SpaceBounded
        rw [List.length_nil, List.length_append, framesCells_length, List.length_singleton, Nat.zero_add]
        omega
      have hstep2 := spaceRun_compile_step _ _ 0 _ _ _ _ htr2 hs2 (spaceBounded_state_irrel hs2)
      simp only [LSMove.applyInput, LSMove.applyWork, BinaryMachine.write] at hstep2
      have hih := evalLSStmt_run P x S W hW hS fuel
        (if (op.denote W regs).1 then onT else onF) (op.denote W regs).2 b
        (by split_ifs <;> [exact hsub.1; exact hsub.2])
        (FrameOp.denote_lt op regs hregs)
        (by simpa [evalLSStmt] using hev)
      exact (hstep1.trans (hphase.trans hstep2)).toHalt hih
  | fuel + 1, .readBit r onT onF, regs, b, hs, hregs, hev => by
      have hsub := allStmtsList_readBit P hs
      have htr1 : lsStmtTrans P (.evalStmt (stmtIdx P (.readBit r onT onF))) (readLSInput x 0) none =
          .inr (.opEnter (.readCopy (stmtIdx P (.readBit r onT onF))) true, .stay, none, .stay) := by
        dsimp only [lsStmtTrans]; rw [stmtIdx_get P hs]
      have hs0 : SpaceBounded S ((compileLSStateCfg P
          (.evalStmt (stmtIdx P (.readBit r onT onF))) 0
          ([], none, framesCells (P.numRegs + 1) W (extendRegs regs 0) ++ [none])).state,
          ([], none, framesCells (P.numRegs + 1) W (extendRegs regs 0) ++ [none])) := by
        unfold SpaceBounded
        rw [List.length_nil, List.length_append, framesCells_length, List.length_singleton, Nat.zero_add]
        omega
      have hstep1 := spaceRun_compile_step _ _ 0 _ _ _ _ htr1 hs0 (spaceBounded_state_irrel hs0)
      simp only [LSMove.applyInput, LSMove.applyWork, BinaryMachine.write] at hstep1
      have hphase := opPhase_run P x S W hW hS (.readCopy (stmtIdx P (.readBit r onT onF))) 0
        (extendRegs regs 0) (fun h => by cases h.1)
      have hcop : callerOp P (.readCopy (stmtIdx P (.readBit r onT onF))) =
          .copy (liftReg P.numRegs r) (scrReg P.numRegs) := by
        dsimp only [callerOp]; rw [stmtIdx_get P hs]
      have hden := runFrameBit_denote W hW (FrameOp.copy (liftReg P.numRegs r) (scrReg P.numRegs))
        (extendRegs regs 0) (extendRegs_lt hregs (Nat.pow_pos (by decide)))
      dsimp only at hphase hden
      rw [hcop] at hphase
      have hw_copy : (fun i =>
          if i = (FrameOp.copy (liftReg P.numRegs r) (scrReg P.numRegs)).r1 then
            (runFrameBit (FrameOp.copy (liftReg P.numRegs r) (scrReg P.numRegs)) W
              (FrameOp.copy (liftReg P.numRegs r) (scrReg P.numRegs)).initFlag
              (extendRegs regs 0 (FrameOp.copy (liftReg P.numRegs r) (scrReg P.numRegs)).r1)
              (extendRegs regs 0 (FrameOp.copy (liftReg P.numRegs r) (scrReg P.numRegs)).r2)).2.1
          else if i = (FrameOp.copy (liftReg P.numRegs r) (scrReg P.numRegs)).r2 then
            (runFrameBit (FrameOp.copy (liftReg P.numRegs r) (scrReg P.numRegs)) W
              (FrameOp.copy (liftReg P.numRegs r) (scrReg P.numRegs)).initFlag
              (extendRegs regs 0 (FrameOp.copy (liftReg P.numRegs r) (scrReg P.numRegs)).r1)
              (extendRegs regs 0 (FrameOp.copy (liftReg P.numRegs r) (scrReg P.numRegs)).r2)).2.2
          else extendRegs regs 0 i) = extendRegs regs (regs r) := by
        rw [hden.2]
        simp [FrameOp.denote, extendRegs_lift, extendRegs_update_scr]
      rw [hw_copy] at hphase
      set flg := (runFrameBit (FrameOp.copy (liftReg P.numRegs r) (scrReg P.numRegs)) W
        (FrameOp.copy (liftReg P.numRegs r) (scrReg P.numRegs)).initFlag
        (extendRegs regs 0 (FrameOp.copy (liftReg P.numRegs r) (scrReg P.numRegs)).r1)
        (extendRegs regs 0 (FrameOp.copy (liftReg P.numRegs r) (scrReg P.numRegs)).r2)).1
      have htr2 : lsStmtTrans P (.opRewindLoop (.readCopy (stmtIdx P (.readBit r onT onF))) flg)
          (readLSInput x 0)
          (([], none, framesCells (P.numRegs + 1) W (extendRegs regs (regs r)) ++ [none]) :
            BinaryMachine.TapeData).2.1 =
          .inr (.opEnter (.readCheck (stmtIdx P (.readBit r onT onF))) false,
            .right, none, .stay) := rfl
      have hs2 : SpaceBounded S ((compileLSStateCfg P
          (.opRewindLoop (.readCopy (stmtIdx P (.readBit r onT onF))) flg) 0
          ([], none, framesCells (P.numRegs + 1) W (extendRegs regs (regs r)) ++ [none])).state,
          ([], none, framesCells (P.numRegs + 1) W (extendRegs regs (regs r)) ++ [none])) := by
        unfold SpaceBounded
        rw [List.length_nil, List.length_append, framesCells_length, List.length_singleton, Nat.zero_add]
        omega
      have hstep2 := spaceRun_compile_step _ _ 0 _ _ _ _ htr2 hs2 (spaceBounded_state_irrel hs2)
      simp only [LSMove.applyInput, LSMove.applyWork, BinaryMachine.write,
        show min (0 + 1) (x.length + 1) = min 1 (x.length + 1) from rfl] at hstep2
      have hloop := readBit_loop_run P x S W hW hS (stmtIdx P (.readBit r onT onF))
        regs hregs (regs r) 1 (hregs r) (le_refl _)
      rw [readLSInput_bit_eq] at hloop
      set bit := decide (regs r < x.length) && x[regs r]?.getD false
      have hrew := readRewind_run P x S W hS (stmtIdx P (.readBit r onT onF)) bit
        (extendRegs regs 0) (min (regs r + 1) (x.length + 1)) (Nat.min_le_right _ _)
      have htr3 : lsStmtTrans P (.readRewind (stmtIdx P (.readBit r onT onF)) bit)
          (readLSInput x 0) none =
          .inr (.evalStmt (stmtIdx P (if bit then onT else onF)), .stay, none, .stay) := by
        dsimp only [lsStmtTrans, readLSInput]
        simp only [↓reduceIte]
        rw [stmtIdx_get P hs]
      have hs3 : SpaceBounded S ((compileLSStateCfg P
          (.readRewind (stmtIdx P (.readBit r onT onF)) bit) 0
          ([], none, framesCells (P.numRegs + 1) W (extendRegs regs 0) ++ [none])).state,
          ([], none, framesCells (P.numRegs + 1) W (extendRegs regs 0) ++ [none])) := by
        unfold SpaceBounded
        rw [List.length_nil, List.length_append, framesCells_length, List.length_singleton, Nat.zero_add]
        omega
      have hstep3 := spaceRun_compile_step _ _ 0 _ _ _ _ htr3 hs3 (spaceBounded_state_irrel hs3)
      simp only [LSMove.applyInput, LSMove.applyWork, BinaryMachine.write] at hstep3
      have hih := evalLSStmt_run P x S W hW hS fuel (if bit then onT else onF) regs b
        (by split_ifs <;> [exact hsub.1; exact hsub.2]) hregs
        (by simpa [evalLSStmt, bit] using hev)
      exact (hstep1.trans (hphase.trans (hstep2.trans (hloop.trans (hrew.trans hstep3))))).toHalt hih

private theorem lt_two_pow_log2_succ (k : Nat) : k < 2 ^ (Nat.log2 k + 1) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
      rw [Nat.log2_def]
      split_ifs with hk
      · have hlt : k / 2 < k := Nat.div_lt_self (by omega) (by decide)
        have ih' := ih (k / 2) hlt
        rw [Nat.pow_succ']
        omega
      · omega

private theorem log2_mono_cf {a b : Nat} (h : a ≤ b) : Nat.log2 a ≤ Nat.log2 b := by
  induction b using Nat.strong_induction_on generalizing a with
  | h b ih =>
      rw [Nat.log2_def]
      split_ifs with ha
      · have hb : 2 ≤ b := by omega
        conv_rhs => rw [Nat.log2_def]
        simp only [hb, ↓reduceIte]
        exact Nat.succ_le_succ
          (ih (b / 2) (Nat.div_lt_self (by omega) (by decide)) (Nat.div_le_div_right h))
      · exact Nat.zero_le _

private theorem log2_two_pow_cf : ∀ w : Nat, Nat.log2 (2 ^ w) = w
  | 0 => by decide
  | w + 1 => by
      have hge : 2 ≤ 2 * 2 ^ w := by
        have := Nat.one_le_two_pow (n := w)
        omega
      rw [Nat.pow_succ', Nat.log2_def]
      simp only [hge, ↓reduceIte, Nat.mul_div_cancel_left _ (by decide : 0 < 2),
        log2_two_pow_cf w]

private theorem log2_succ_lt_cf {k : Nat} (h : k + 1 < 2 ^ (Nat.log2 k + 1)) :
    Nat.log2 (k + 1) = Nat.log2 k := by
  have h1 : Nat.log2 k ≤ Nat.log2 (k + 1) := log2_mono_cf (Nat.le_succ k)
  by_contra hne
  have hge : Nat.log2 k + 1 ≤ Nat.log2 (k + 1) := by omega
  have hp1 : 2 ^ (Nat.log2 k + 1) ≤ 2 ^ Nat.log2 (k + 1) := Nat.pow_le_pow_right (by decide) hge
  have hp2 : 2 ^ Nat.log2 (k + 1) ≤ k + 1 := Nat.log2_self_le (Nat.succ_ne_zero k)
  omega

private theorem frameSlice_zeros (R : Nat) :
    frameSlice R (fun _ => 0) = List.replicate R (some false) := by
  apply List.ext_getElem (by simp [frameSlice_length])
  intro i hi1 _
  have hi : i < R := by simpa [frameSlice_length] using hi1
  simp [frameSlice]

private theorem initWriteZero_run (P : LSStmtProg) (x : Word) (S : Nat)
    (hS : (P.numRegs + 1) + 3 ≤ S) :
    ∀ (d k : Nat) (hk : k < P.numRegs + 1), P.numRegs - k = d →
      SpaceRunTo P x S
        (compileLSStateCfg P (.initWriteZero ⟨k, hk⟩) 0
          (List.replicate k (some false) ++ [none], none, []))
        (compileLSStateCfg P (.opRewindHead .initInc false) 0
          ((frameSlice (P.numRegs + 1) (fun _ => 0)).reverse ++ [none], none, []))
  | 0, k, hk, hd => by
      have hk_eq : k = P.numRegs := by omega
      subst hk_eq
      have hlt_false : ¬ (P.numRegs + 1 < P.numRegs + 1) := Nat.lt_irrefl _
      have htr : lsStmtTrans P (.initWriteZero ⟨P.numRegs, hk⟩) (readLSInput x 0) none =
          .inr (.opRewindHead .initInc false, .stay, some false, .right) := by
        dsimp only [lsStmtTrans]; simp only [hlt_false, ↓reduceDIte]
      have hwr : LSMove.right.applyWork (BinaryMachine.write (some false)
          (List.replicate P.numRegs (some false) ++ [none], none, [])) =
          ((frameSlice (P.numRegs + 1) (fun _ => 0)).reverse ++ [none], none, []) := by
        dsimp only [LSMove.applyWork, BinaryMachine.right, BinaryMachine.write]
        rw [frameSlice_zeros, List.reverse_replicate, List.replicate_succ]
        rfl
      have hs1 : SpaceBounded S ((compileLSStateCfg P (.initWriteZero ⟨P.numRegs, hk⟩) 0
          (List.replicate P.numRegs (some false) ++ [none], none, [])).state,
          (List.replicate P.numRegs (some false) ++ [none], none, [])) := by
        unfold SpaceBounded; simp; omega
      have hs2 : SpaceBounded S ((compileLSStateCfg P (.opRewindHead .initInc false) 0
          ((frameSlice (P.numRegs + 1) (fun _ => 0)).reverse ++ [none], none, [])).state,
          ((frameSlice (P.numRegs + 1) (fun _ => 0)).reverse ++ [none], none, [])) := by
        unfold SpaceBounded; simp [frameSlice_length]; omega
      have hstep := spaceRun_compile_step _ _ 0 _ _ _ _ htr hs1 (by rw [hwr]; exact hs2)
      simpa [hwr, LSMove.applyInput] using hstep
  | d + 1, k, hk, hd => by
      have hlt_k : k + 1 < P.numRegs + 1 := by omega
      have htr : lsStmtTrans P (.initWriteZero ⟨k, hk⟩) (readLSInput x 0) none =
          .inr (.initWriteZero ⟨k + 1, hlt_k⟩, .stay, some false, .right) := by
        dsimp only [lsStmtTrans]; simp only [hlt_k, ↓reduceDIte]
      have hwr : LSMove.right.applyWork (BinaryMachine.write (some false)
          (List.replicate k (some false) ++ [none], none, [])) =
          (List.replicate (k + 1) (some false) ++ [none], none, []) := by
        dsimp only [LSMove.applyWork, BinaryMachine.right, BinaryMachine.write]
        rw [List.replicate_succ]
        rfl
      have hs1 : SpaceBounded S ((compileLSStateCfg P (.initWriteZero ⟨k, hk⟩) 0
          (List.replicate k (some false) ++ [none], none, [])).state,
          (List.replicate k (some false) ++ [none], none, [])) := by
        unfold SpaceBounded; simp; omega
      have hs2 : SpaceBounded S ((compileLSStateCfg P (.initWriteZero ⟨k + 1, hlt_k⟩) 0
          (List.replicate (k + 1) (some false) ++ [none], none, [])).state,
          (List.replicate (k + 1) (some false) ++ [none], none, [])) := by
        unfold SpaceBounded; simp; omega
      have hstep := spaceRun_compile_step _ _ 0 _ _ _ _ htr hs1 (by rw [hwr]; exact hs2)
      rw [hwr, LSMove.applyInput] at hstep
      exact hstep.trans (initWriteZero_run P x S hS d (k + 1) hlt_k (by omega))

private theorem initStart_to_initCheckIn (P : LSStmtProg) (x : Word) (S : Nat)
    (hS : (P.numRegs + 1) + 3 ≤ S) :
    SpaceRunTo P x S initialLSConfig
      (compileLSStateCfg P .initCheckIn 1
        ([], none, framesCells (P.numRegs + 1) 1 (fun _ => 0) ++ [none])) := by
  have hinit_eq : initialLSConfig = compileLSStateCfg P .initStart 0 ([], none, []) := rfl
  rw [hinit_eq]
  have htr1 : lsStmtTrans P .initStart (readLSInput x 0) none =
      .inr (.initWriteZero ⟨0, Nat.succ_pos _⟩, .stay, none, .right) := rfl
  have hs0 : SpaceBounded S ((compileLSStateCfg P .initStart 0 ([], none, [])).state, ([], none, [])) := by
    unfold SpaceBounded; simp; omega
  have hs1 : SpaceBounded S ((compileLSStateCfg P (.initWriteZero ⟨0, Nat.succ_pos _⟩) 0
      (List.replicate 0 (some false) ++ [none], none, [])).state,
      (List.replicate 0 (some false) ++ [none], none, [])) := by
    unfold SpaceBounded; simp; omega
  have hwr1 : LSMove.right.applyWork (BinaryMachine.write none ([], none, [])) =
      (List.replicate 0 (some false) ++ [none], none, []) := rfl
  have hstep1 := spaceRun_compile_step _ _ 0 _ _ _ _ htr1 hs0 (by rw [hwr1]; exact hs1)
  rw [hwr1, LSMove.applyInput] at hstep1
  have hloop := initWriteZero_run P x S hS P.numRegs 0 (Nat.succ_pos _) rfl
  have hfc1 : frameSlice (P.numRegs + 1) (fun _ => 0) = framesCells (P.numRegs + 1) 1 (fun _ => 0) := by
    simp [framesCells]
  rw [hfc1] at hloop
  have hfc_pos : 0 < (framesCells (P.numRegs + 1) 1 (fun _ => 0)).length := by
    rw [framesCells_length]; omega
  have hrew := opRewindHead_run P x S .initInc 0 (framesCells (P.numRegs + 1) 1 (fun _ => 0))
    hfc_pos (framesCells_none_free _ _ _) false (by rw [framesCells_length]; omega)
  have htr2 : lsStmtTrans P (.opRewindLoop .initInc false) (readLSInput x 0)
      (([], none, framesCells (P.numRegs + 1) 1 (fun _ => 0) ++ [none]) :
        BinaryMachine.TapeData).2.1 =
      .inr (.initCheckIn, .right, none, .stay) := rfl
  have hs2 : SpaceBounded S ((compileLSStateCfg P (.opRewindLoop .initInc false) 0
      ([], none, framesCells (P.numRegs + 1) 1 (fun _ => 0) ++ [none])).state,
      ([], none, framesCells (P.numRegs + 1) 1 (fun _ => 0) ++ [none])) :=
    spaceBounded_framesWork (by omega)
  have hstep2 := spaceRun_compile_step _ _ 0 _ _ _ _ htr2 hs2 (spaceBounded_state_irrel hs2)
  have hmin : LSMove.right.applyInput x.length 0 = 1 := by
    dsimp only [LSMove.applyInput]; omega
  simp only [LSMove.applyWork, BinaryMachine.write, hmin] at hstep2
  exact hstep1.trans (hloop.trans (hrew.trans hstep2))

private theorem take_finRange_append_cf (R k : Nat) (hk : k < R) :
    ((List.finRange R).take (k + 1)).map (fun r => some (decide (r.1 = 0))) =
      ((List.finRange R).take k).map (fun r => some (decide (r.1 = 0))) ++
        [some (decide (k = 0))] := by
  have hk_len : k < (List.finRange R).length := by simpa using hk
  rw [take_succ_eq_cf (List.finRange R) k hk_len, List.map_append, List.map_singleton,
    List.getElem_finRange]
  rfl

private theorem initAppendWrite_run (P : LSStmtProg) (x : Word) (S : Nat) (pos : Nat)
    (baseRev : List BinaryMachine.Symbol)
    (hS : (P.numRegs + 1) + baseRev.length + 2 ≤ S) :
    ∀ (d k : Nat) (hk : k < P.numRegs + 1), P.numRegs - k = d →
      SpaceRunTo P x S
        (compileLSStateCfg P (.initAppendWrite ⟨k, hk⟩) pos
          ((((List.finRange (P.numRegs + 1)).take k).map
            fun r => some (decide (r.1 = 0))).reverse ++ baseRev ++ [none], none, []))
        (compileLSStateCfg P (.opRewindHead .initInc false) pos
          ((((List.finRange (P.numRegs + 1)).map
            fun r => some (decide (r.1 = 0))).reverse ++ baseRev) ++ [none], none, []))
  | 0, k, hk, hd => by
      have hk_eq : k = P.numRegs := by omega
      subst hk_eq
      have hlt_false : ¬ (P.numRegs + 1 < P.numRegs + 1) := Nat.lt_irrefl _
      have htr : lsStmtTrans P (.initAppendWrite ⟨P.numRegs, hk⟩) (readLSInput x pos) none =
          .inr (.opRewindHead .initInc false, .stay, some (decide (P.numRegs = 0)), .right) := by
        dsimp only [lsStmtTrans]; simp only [hlt_false, ↓reduceDIte]
      have hwr : LSMove.right.applyWork (BinaryMachine.write (some (decide (P.numRegs = 0)))
          ((((List.finRange (P.numRegs + 1)).take P.numRegs).map
            fun r => some (decide (r.1 = 0))).reverse ++ baseRev ++ [none], none, [])) =
          ((((List.finRange (P.numRegs + 1)).map
            fun r => some (decide (r.1 = 0))).reverse ++ baseRev) ++ [none], none, []) := by
        dsimp only [LSMove.applyWork, BinaryMachine.right, BinaryMachine.write]
        have hfull : (List.finRange (P.numRegs + 1)).take (P.numRegs + 1) =
            List.finRange (P.numRegs + 1) :=
          List.take_of_length_le (by simp [List.length_finRange])
        have hsucc := take_finRange_append_cf (P.numRegs + 1) P.numRegs hk
        rw [hfull] at hsucc
        rw [hsucc, List.reverse_append, List.reverse_singleton, List.singleton_append,
          List.append_assoc, List.append_assoc]
        rfl
      have hlen_pre : ((((List.finRange (P.numRegs + 1)).take P.numRegs).map
          fun (r : Fin (P.numRegs + 1)) => some (decide (r.1 = 0))).reverse ++ baseRev ++ [none]).length ≤
          P.numRegs + baseRev.length + 1 := by
        simp; omega
      have hs1 : SpaceBounded S ((compileLSStateCfg P (.initAppendWrite ⟨P.numRegs, hk⟩) pos
          ((((List.finRange (P.numRegs + 1)).take P.numRegs).map
            fun r => some (decide (r.1 = 0))).reverse ++ baseRev ++ [none], none, [])).state,
          ((((List.finRange (P.numRegs + 1)).take P.numRegs).map
            fun r => some (decide (r.1 = 0))).reverse ++ baseRev ++ [none], none, [])) := by
        unfold SpaceBounded; simp only [List.length_nil]; omega
      have hs2 : SpaceBounded S ((compileLSStateCfg P (.opRewindHead .initInc false) pos
          ((((List.finRange (P.numRegs + 1)).map
            fun r => some (decide (r.1 = 0))).reverse ++ baseRev) ++ [none], none, [])).state,
          ((((List.finRange (P.numRegs + 1)).map
            fun r => some (decide (r.1 = 0))).reverse ++ baseRev) ++ [none], none, [])) := by
        unfold SpaceBounded; simp [List.length_finRange]; omega
      have hstep := spaceRun_compile_step _ _ pos _ _ _ _ htr hs1 (by rw [hwr]; exact hs2)
      rw [hwr, LSMove.applyInput] at hstep
      exact hstep
  | d + 1, k, hk, hd => by
      have hlt_k : k + 1 < P.numRegs + 1 := by omega
      have htr : lsStmtTrans P (.initAppendWrite ⟨k, hk⟩) (readLSInput x pos) none =
          .inr (.initAppendWrite ⟨k + 1, hlt_k⟩, .stay, some (decide (k = 0)), .right) := by
        dsimp only [lsStmtTrans]; simp only [hlt_k, ↓reduceDIte]
      have hwr : LSMove.right.applyWork (BinaryMachine.write (some (decide (k = 0)))
          ((((List.finRange (P.numRegs + 1)).take k).map
            fun r => some (decide (r.1 = 0))).reverse ++ baseRev ++ [none], none, [])) =
          ((((List.finRange (P.numRegs + 1)).take (k + 1)).map
            fun r => some (decide (r.1 = 0))).reverse ++ baseRev ++ [none], none, []) := by
        dsimp only [LSMove.applyWork, BinaryMachine.right, BinaryMachine.write]
        rw [take_finRange_append_cf (P.numRegs + 1) k hk, List.reverse_append,
          List.reverse_singleton, List.singleton_append]
        rfl
      have hlen1 : ((((List.finRange (P.numRegs + 1)).take k).map
          fun (r : Fin (P.numRegs + 1)) => some (decide (r.1 = 0))).reverse ++ baseRev ++ [none]).length ≤
          k + baseRev.length + 1 := by
        simp; omega
      have hlen2 : ((((List.finRange (P.numRegs + 1)).take (k + 1)).map
          fun (r : Fin (P.numRegs + 1)) => some (decide (r.1 = 0))).reverse ++ baseRev ++ [none]).length ≤
          (k + 1) + baseRev.length + 1 := by
        simp; omega
      have hs1 : SpaceBounded S ((compileLSStateCfg P (.initAppendWrite ⟨k, hk⟩) pos
          ((((List.finRange (P.numRegs + 1)).take k).map
            fun r => some (decide (r.1 = 0))).reverse ++ baseRev ++ [none], none, [])).state,
          ((((List.finRange (P.numRegs + 1)).take k).map
            fun r => some (decide (r.1 = 0))).reverse ++ baseRev ++ [none], none, [])) := by
        unfold SpaceBounded; simp only [List.length_nil]; omega
      have hs2 : SpaceBounded S ((compileLSStateCfg P (.initAppendWrite ⟨k + 1, hlt_k⟩) pos
          ((((List.finRange (P.numRegs + 1)).take (k + 1)).map
            fun r => some (decide (r.1 = 0))).reverse ++ baseRev ++ [none], none, [])).state,
          ((((List.finRange (P.numRegs + 1)).take (k + 1)).map
            fun r => some (decide (r.1 = 0))).reverse ++ baseRev ++ [none], none, [])) := by
        unfold SpaceBounded; simp only [List.length_nil]; omega
      have hstep := spaceRun_compile_step _ _ pos _ _ _ _ htr hs1 (by rw [hwr]; exact hs2)
      rw [hwr, LSMove.applyInput] at hstep
      exact hstep.trans (initAppendWrite_run P x S pos baseRev hS d (k + 1) hlt_k (by omega))

private theorem initLoop_run (P : LSStmtProg) (x : Word) (S : Nat)
    (hS : (P.numRegs + 1) * (Nat.log2 x.length + 1) + 3 ≤ S) :
    ∀ (d k : Nat), k ≤ x.length → x.length - k = d →
      SpaceRunTo P x S
        (compileLSStateCfg P .initCheckIn (k + 1)
          ([], none, framesCells (P.numRegs + 1) (Nat.log2 k + 1)
            (fun r => if r.1 = 0 then k else 0) ++ [none]))
        (compileLSStateCfg P .initCheckIn (x.length + 1)
          ([], none, framesCells (P.numRegs + 1) (Nat.log2 x.length + 1)
            (fun r => if r.1 = 0 then x.length else 0) ++ [none]))
  | 0, k, hkx, hd => by
      have hk_eq : k = x.length := by omega
      subst hk_eq
      apply SpaceRunTo.refl
      exact spaceBounded_framesWork (by omega)
  | d + 1, k, hkx, hd => by
      have hlt_x : k < x.length := by omega
      let Wk := Nat.log2 k + 1
      let rk : Fin (P.numRegs + 1) → Nat := fun r => if r.1 = 0 then k else 0
      have hWk_pos : 0 < Wk := Nat.succ_pos _
      have hWk_le : Wk ≤ Nat.log2 x.length + 1 := Nat.succ_le_succ (log2_mono_cf hkx)
      have hS_k : (P.numRegs + 1) * Wk + 3 ≤ S := by nlinarith
      have hnot_re : readLSInput x (k + 1) ≠ .rightEnd := by
        dsimp only [readLSInput]
        have h0 : k + 1 ≠ 0 := Nat.succ_ne_zero k
        have hsub : k + 1 - 1 < x.length := by omega
        simp only [h0, ↓reduceIte, hsub, ↓reduceDIte]
        intro h; cases h
      have htr1 : lsStmtTrans P .initCheckIn (readLSInput x (k + 1)) none =
          .inr (.opEnter .initInc true, .stay, none, .stay) := by
        dsimp only [lsStmtTrans]; simp [hnot_re]
      have hs1 : SpaceBounded S ((compileLSStateCfg P .initCheckIn (k + 1)
          ([], none, framesCells (P.numRegs + 1) Wk rk ++ [none])).state,
          ([], none, framesCells (P.numRegs + 1) Wk rk ++ [none])) :=
        spaceBounded_framesWork (by omega)
      have hstep1 := spaceRun_compile_step _ _ (k + 1) _ _ _ _ htr1 hs1 (spaceBounded_state_irrel hs1)
      simp only [LSMove.applyInput, LSMove.applyWork, BinaryMachine.write] at hstep1
      have htr2 : lsStmtTrans P (.opEnter .initInc true) (readLSInput x (k + 1)) none =
          .inr (.opCheckHead .initInc true, .stay, none, .right) := rfl
      have hwr2 : LSMove.right.applyWork (BinaryMachine.write none
          ([], none, framesCells (P.numRegs + 1) Wk rk ++ [none])) =
          tapeSplit [none] (framesCells (P.numRegs + 1) Wk rk) 0 [none] :=
        framesCells_start_write (P.numRegs + 1) Wk hWk_pos rk (Nat.succ_pos _)
      have hsp2 : ([none] : List BinaryMachine.Symbol).length +
          (framesCells (P.numRegs + 1) Wk rk).length +
          ([none] : List BinaryMachine.Symbol).length + 1 ≤ S := by
        rw [framesCells_length, List.length_singleton]; omega
      have hstep2 := spaceRun_compile_step _ _ (k + 1) _ _ _ _ htr2 (spaceBounded_state_irrel hs1)
        (by rw [hwr2]; exact spaceBounded_tapeSplit _ _ _ _ hsp2)
      rw [hwr2, LSMove.applyInput] at hstep2
      have hcheck := opCheckHead_run P x S .initInc (k + 1) Wk [none] rk true
        (by simp only [List.length_singleton]; omega)
      have hrk_lt : ∀ r : Fin (P.numRegs + 1), rk r < 2 ^ Wk := by
        intro r
        dsimp only [rk]
        split_ifs
        · exact lt_two_pow_log2_succ k
        · exact Nat.pow_pos (by decide)
      have hinc := runFrameBit_inc (⟨0, Nat.succ_pos _⟩ : Fin (P.numRegs + 1)) Wk true
        (rk ⟨0, Nat.succ_pos _⟩) (rk ⟨0, Nat.succ_pos _⟩) (hrk_lt _) (hrk_lt _)
      have hrk0 : rk ⟨0, Nat.succ_pos _⟩ = k := rfl
      rw [hrk0] at hinc
      have h_w_eq : (fun i =>
          if i = (callerOp P .initInc).r1 then
            (runFrameBit (callerOp P .initInc) Wk true
              (rk (callerOp P .initInc).r1) (rk (callerOp P .initInc).r2)).2.1
          else if i = (callerOp P .initInc).r2 then
            (runFrameBit (callerOp P .initInc) Wk true
              (rk (callerOp P .initInc).r1) (rk (callerOp P .initInc).r2)).2.2
          else rk i) = fun r => if r.1 = 0 then (k + 1) % 2 ^ Wk else 0 := by
        funext i
        dsimp only [callerOp, FrameOp.r1, FrameOp.r2]
        rw [hrk0, hinc]
        by_cases hi0 : i.1 = 0
        · have hi : i = ⟨0, Nat.succ_pos _⟩ := Fin.ext hi0
          dsimp only [rk]
          split_ifs <;> first | rfl | contradiction
        · have hi : i ≠ ⟨0, Nat.succ_pos _⟩ := fun h => hi0 (congrArg Fin.val h)
          dsimp only [rk]
          split_ifs <;> first | rfl | contradiction
      have h_flg_eq : (runFrameBit (callerOp P .initInc) Wk true
          (rk (callerOp P .initInc).r1) (rk (callerOp P .initInc).r2)).1 =
          decide (k + 1 = 2 ^ Wk) := by
        dsimp only [callerOp, FrameOp.r1, FrameOp.r2]
        rw [hrk0, hinc]
        rfl
      dsimp only at hcheck
      rw [h_w_eq, h_flg_eq] at hcheck
      have hk_le_pow : k + 1 ≤ 2 ^ Wk := lt_two_pow_log2_succ k
      have hmin_next : LSMove.right.applyInput x.length (k + 1) = (k + 1) + 1 := by
        dsimp only [LSMove.applyInput]; omega
      by_cases hk_eq_pow : k + 1 = 2 ^ Wk
      · have hres1 : decide (k + 1 = 2 ^ Wk) = true := decide_eq_true hk_eq_pow
        have hw_zeros : (fun (r : Fin (P.numRegs + 1)) =>
            if r.1 = 0 then (k + 1) % 2 ^ Wk else 0) = fun _ => 0 := by
          funext i; rw [hk_eq_pow, Nat.mod_self]; split_ifs <;> rfl
        have hW_next : Nat.log2 (k + 1) + 1 = Wk + 1 := by
          rw [hk_eq_pow, log2_two_pow_cf]
        have hW_next_le : Wk + 1 ≤ Nat.log2 x.length + 1 := by
          rw [← hW_next]; exact Nat.succ_le_succ (log2_mono_cf (by omega))
        have hS_next : (P.numRegs + 1) * (Wk + 1) + 3 ≤ S := by nlinarith
        have htr3 : lsStmtTrans P (.opCheckHead .initInc true) (readLSInput x (k + 1)) none =
            .inr (.initAppendWrite ⟨0, Nat.succ_pos _⟩, .stay, none, .stay) := rfl
        have hs3 : SpaceBounded S ((compileLSStateCfg P (.opCheckHead .initInc true) (k + 1)
            ((framesCells (P.numRegs + 1) Wk (fun _ => 0)).reverse ++ [none], none, [])).state,
            ((framesCells (P.numRegs + 1) Wk (fun _ => 0)).reverse ++ [none], none, [])) := by
          unfold SpaceBounded; simp [framesCells_length]; omega
        have hstep3 := spaceRun_compile_step _ _ (k + 1) _ _ _ _ htr3 hs3
          (spaceBounded_state_irrel hs3)
        simp only [LSMove.applyInput, LSMove.applyWork, BinaryMachine.write] at hstep3
        have happ := initAppendWrite_run P x S (k + 1)
          (framesCells (P.numRegs + 1) Wk (fun _ => 0)).reverse
          (by rw [List.length_reverse, framesCells_length]; nlinarith) P.numRegs 0 (Nat.succ_pos _) rfl
        simp only [List.take_zero, List.map_nil, List.reverse_nil, List.nil_append] at happ
        have hfc_next : framesCells (P.numRegs + 1) (Wk + 1) (fun r => if r.1 = 0 then k + 1 else 0) =
            framesCells (P.numRegs + 1) Wk (fun _ => 0) ++
              ((List.finRange (P.numRegs + 1)).map fun r => some (decide (r.1 = 0))) := by
          rw [hk_eq_pow, ← framesCells_two_pow]
        have hrev_next : ((List.finRange (P.numRegs + 1)).map
            fun r => some (decide (r.1 = 0))).reverse ++
            (framesCells (P.numRegs + 1) Wk (fun _ => 0)).reverse =
            (framesCells (P.numRegs + 1) (Wk + 1)
              (fun r => if r.1 = 0 then k + 1 else 0)).reverse := by
          rw [hfc_next, List.reverse_append]
        rw [hrev_next] at happ
        have hfc_pos : 0 < (framesCells (P.numRegs + 1) (Wk + 1)
            (fun r => if r.1 = 0 then k + 1 else 0)).length := by
          rw [framesCells_length]; exact Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
        have hrew := opRewindHead_run P x S .initInc (k + 1)
          (framesCells (P.numRegs + 1) (Wk + 1) (fun r => if r.1 = 0 then k + 1 else 0))
          hfc_pos (framesCells_none_free _ _ _) false (by rw [framesCells_length]; exact hS_next)
        have htr4 : lsStmtTrans P (.opRewindLoop .initInc false) (readLSInput x (k + 1))
            (([], none, framesCells (P.numRegs + 1) (Wk + 1)
              (fun r => if r.1 = 0 then k + 1 else 0) ++ [none]) : BinaryMachine.TapeData).2.1 =
            .inr (.initCheckIn, .right, none, .stay) := rfl
        have hs4 : SpaceBounded S ((compileLSStateCfg P (.opRewindLoop .initInc false) (k + 1)
            ([], none, framesCells (P.numRegs + 1) (Wk + 1)
              (fun r => if r.1 = 0 then k + 1 else 0) ++ [none])).state,
            ([], none, framesCells (P.numRegs + 1) (Wk + 1)
              (fun r => if r.1 = 0 then k + 1 else 0) ++ [none])) :=
          spaceBounded_framesWork (by omega)
        have hstep4 := spaceRun_compile_step _ _ (k + 1) _ _ _ _ htr4 hs4
          (spaceBounded_state_irrel hs4)
        simp only [LSMove.applyWork, BinaryMachine.write, hmin_next] at hstep4
        rw [hres1, hw_zeros] at hcheck
        simp only [tapeSplit, List.length_nil, Nat.not_lt_zero, ↓reduceDIte, List.reverse_nil,
          List.head?_cons, Option.getD_some, List.tail_cons] at hcheck
        have hih := initLoop_run P x S hS d (k + 1) (by omega) (by omega)
        rw [hW_next] at hih
        exact hstep1.trans (hstep2.trans (hcheck.trans
          (hstep3.trans (happ.trans (hrew.trans (hstep4.trans hih))))))
      · have hk_lt_pow : k + 1 < 2 ^ Wk := by omega
        have hres1 : decide (k + 1 = 2 ^ Wk) = false := decide_eq_false hk_eq_pow
        have hw_next : (fun (r : Fin (P.numRegs + 1)) =>
            if r.1 = 0 then (k + 1) % 2 ^ Wk else 0) =
            fun r => if r.1 = 0 then k + 1 else 0 := by
          funext i
          rw [Nat.mod_eq_of_lt hk_lt_pow]
        have hW_same : Nat.log2 (k + 1) + 1 = Wk := by
          dsimp only [Wk]; rw [log2_succ_lt_cf hk_lt_pow]
        have htr3 : lsStmtTrans P (.opCheckHead .initInc false) (readLSInput x (k + 1)) none =
            .inr (.opRewindHead .initInc false, .stay, none, .stay) := rfl
        have hs3 : SpaceBounded S ((compileLSStateCfg P (.opCheckHead .initInc false) (k + 1)
            ((framesCells (P.numRegs + 1) Wk
              (fun r => if r.1 = 0 then k + 1 else 0)).reverse ++ [none], none, [])).state,
            ((framesCells (P.numRegs + 1) Wk
              (fun r => if r.1 = 0 then k + 1 else 0)).reverse ++ [none], none, [])) := by
          unfold SpaceBounded; simp [framesCells_length]; omega
        have hstep3 := spaceRun_compile_step _ _ (k + 1) _ _ _ _ htr3 hs3
          (spaceBounded_state_irrel hs3)
        simp only [LSMove.applyInput, LSMove.applyWork, BinaryMachine.write] at hstep3
        have hfc_pos : 0 < (framesCells (P.numRegs + 1) Wk
            (fun r => if r.1 = 0 then k + 1 else 0)).length := by
          rw [framesCells_length]; exact Nat.mul_pos (Nat.succ_pos _) hWk_pos
        have hrew := opRewindHead_run P x S .initInc (k + 1)
          (framesCells (P.numRegs + 1) Wk (fun r => if r.1 = 0 then k + 1 else 0))
          hfc_pos (framesCells_none_free _ _ _) false (by rw [framesCells_length]; exact hS_k)
        have htr4 : lsStmtTrans P (.opRewindLoop .initInc false) (readLSInput x (k + 1))
            (([], none, framesCells (P.numRegs + 1) Wk
              (fun r => if r.1 = 0 then k + 1 else 0) ++ [none]) : BinaryMachine.TapeData).2.1 =
            .inr (.initCheckIn, .right, none, .stay) := rfl
        have hs4 : SpaceBounded S ((compileLSStateCfg P (.opRewindLoop .initInc false) (k + 1)
            ([], none, framesCells (P.numRegs + 1) Wk
              (fun r => if r.1 = 0 then k + 1 else 0) ++ [none])).state,
            ([], none, framesCells (P.numRegs + 1) Wk
              (fun r => if r.1 = 0 then k + 1 else 0) ++ [none])) :=
          spaceBounded_framesWork (by omega)
        have hstep4 := spaceRun_compile_step _ _ (k + 1) _ _ _ _ htr4 hs4
          (spaceBounded_state_irrel hs4)
        simp only [LSMove.applyWork, BinaryMachine.write, hmin_next] at hstep4
        rw [hres1, hw_next] at hcheck
        simp only [tapeSplit, List.length_nil, Nat.not_lt_zero, ↓reduceDIte, List.reverse_nil,
          List.head?_cons, Option.getD_some, List.tail_cons] at hcheck
        have hih := initLoop_run P x S hS d (k + 1) (by omega) (by omega)
        rw [hW_same] at hih
        exact hstep1.trans (hstep2.trans (hcheck.trans
          (hstep3.trans (hrew.trans (hstep4.trans hih)))))

private theorem initRewindIn_run (P : LSStmtProg) (x : Word) (S W : Nat)
    (hS : (P.numRegs + 1) * W + 3 ≤ S) (regs : Fin (P.numRegs + 1) → Nat) :
    ∀ (pos : Nat), pos ≤ x.length + 1 →
      SpaceRunTo P x S
        (compileLSStateCfg P .initRewindIn pos
          ([], none, framesCells (P.numRegs + 1) W regs ++ [none]))
        (compileLSStateCfg P (.evalStmt (stmtIdx P (P.bodies ⟨0, P.numProcs_pos⟩))) 0
          ([], none, framesCells (P.numRegs + 1) W regs ++ [none]))
  | 0, _ => by
      have htr : lsStmtTrans P .initRewindIn (readLSInput x 0) none =
          .inr (.evalStmt (stmtIdx P (P.bodies ⟨0, P.numProcs_pos⟩)), .stay, none, .stay) := rfl
      have hs : SpaceBounded S ((compileLSStateCfg P .initRewindIn 0
          ([], none, framesCells (P.numRegs + 1) W regs ++ [none])).state,
          ([], none, framesCells (P.numRegs + 1) W regs ++ [none])) :=
        spaceBounded_framesWork (by omega)
      have hstep := spaceRun_compile_step _ _ 0 _ _ _ _ htr hs (spaceBounded_state_irrel hs)
      simpa [LSMove.applyInput, LSMove.applyWork, BinaryMachine.write] using hstep
  | pos + 1, hpos => by
      have hne_left := readLSInput_succ_ne_leftEnd x pos
      have htr : lsStmtTrans P .initRewindIn (readLSInput x (pos + 1)) none =
          .inr (.initRewindIn, .left, none, .stay) := by
        dsimp only [lsStmtTrans]; simp [hne_left]
      have hs : SpaceBounded S ((compileLSStateCfg P .initRewindIn (pos + 1)
          ([], none, framesCells (P.numRegs + 1) W regs ++ [none])).state,
          ([], none, framesCells (P.numRegs + 1) W regs ++ [none])) :=
        spaceBounded_framesWork (by omega)
      have hstep := spaceRun_compile_step _ _ (pos + 1) _ _ _ _ htr hs (spaceBounded_state_irrel hs)
      simp only [LSMove.applyInput, LSMove.applyWork, BinaryMachine.write, Nat.add_sub_cancel] at hstep
      exact hstep.trans (initRewindIn_run P x S W hS regs pos (by omega))

/-- Any predicate decided by an `LSStmtProg` using `(Nat.log2 |x| + 1)`-bit frame arithmetic
belongs to `InBM_L`. -/
theorem lsStmtProg_computes_in_inBM_L (P : LSStmtProg) (L : Word → Bool)
    (hP : ∀ x : Word, ∃ fuel : Nat,
      evalLSStmt P x (Nat.log2 x.length + 1) fuel
        (P.bodies ⟨0, P.numProcs_pos⟩) (fun r => if r.1 = 0 then x.length else 0) = some (L x)) :
    InBM_L L := by
  refine ⟨compileLSStmtProg P, P.numRegs + 1, 2, fun x => ?_⟩
  obtain ⟨fuel, hfuel⟩ := hP x
  let W := Nat.log2 x.length + 1
  let S := (P.numRegs + 1) * W + 3
  let S_tgt := (P.numRegs + 1) * (Nat.log2 (x.length + 1) + 1) + (2 + 1)
  have hS_le : S ≤ S_tgt := by
    have hlog := log2_mono_cf (Nat.le_succ x.length)
    dsimp only [S, S_tgt, W]
    nlinarith
  have hW_pos : 0 < W := Nat.succ_pos _
  have hinit1 : SpaceRunTo P x S initialLSConfig
      (compileLSStateCfg P .initCheckIn (0 + 1)
        ([], none, framesCells (P.numRegs + 1) (Nat.log2 0 + 1)
          (fun r => if r.1 = 0 then 0 else 0) ++ [none])) := by
    have h0_eq : (fun _ : Fin (P.numRegs + 1) => 0) = fun r => if r.1 = 0 then 0 else 0 := by
      funext r; split_ifs <;> rfl
    have hbase := initStart_to_initCheckIn P x S (by dsimp only [S, W]; nlinarith)
    rwa [h0_eq] at hbase
  have hinit2 := initLoop_run P x S (by dsimp only [S, W]; omega) x.length 0 (Nat.zero_le _) rfl
  have hre : readLSInput x (x.length + 1) = .rightEnd := by
    dsimp only [readLSInput]
    have h0 : x.length + 1 ≠ 0 := Nat.succ_ne_zero _
    have hnlt : ¬ (x.length + 1 - 1 < x.length) := by omega
    simp only [h0, ↓reduceIte, hnlt, ↓reduceDIte]
  have htr_re : lsStmtTrans P .initCheckIn (readLSInput x (x.length + 1)) none =
      .inr (.initRewindIn, .stay, none, .stay) := by
    dsimp only [lsStmtTrans]; rw [hre]; rfl
  let rf : Fin (P.numRegs + 1) → Nat := fun r => if r.1 = 0 then x.length else 0
  have hs_re : SpaceBounded S ((compileLSStateCfg P .initCheckIn (x.length + 1)
      ([], none, framesCells (P.numRegs + 1) W rf ++ [none])).state,
      ([], none, framesCells (P.numRegs + 1) W rf ++ [none])) :=
    spaceBounded_framesWork (by omega)
  have hstep_re := spaceRun_compile_step _ _ (x.length + 1) _ _ _ _ htr_re hs_re
    (spaceBounded_state_irrel hs_re)
  simp only [LSMove.applyInput, LSMove.applyWork, BinaryMachine.write] at hstep_re
  have hrew := initRewindIn_run P x S W (by dsimp only [S, W]; omega) rf (x.length + 1) (le_refl _)
  let r0 : Fin P.numRegs → Nat := fun r => if r.1 = 0 then x.length else 0
  have hrf_eq : rf = extendRegs r0 0 := by
    funext i
    dsimp only [rf, r0, extendRegs]
    have := P.numRegs_pos
    split_ifs <;> first | rfl | (exfalso; omega)
  have hr0_lt : ∀ r, r0 r < 2 ^ W := fun r => by
    dsimp only [r0]
    split_ifs
    · exact lt_two_pow_log2_succ x.length
    · exact Nat.pow_pos (by decide)
  have heval := evalLSStmt_run P x S W hW_pos (by dsimp only [S, W]; omega) fuel
    (P.bodies ⟨0, P.numProcs_pos⟩) r0 (L x) (allStmtsList_mem P ⟨0, P.numProcs_pos⟩) hr0_lt hfuel
  rw [← hrf_eq] at heval
  have hfull := (hinit1.trans (hinit2.trans (hstep_re.trans hrew))).toHalt heval
  rcases hfull with ⟨steps, hrun, hspace⟩
  refine ⟨steps, ?_, fun t ht => ?_⟩
  · unfold evalLS runLSOutcome; rw [hrun]
  · have hsp := hspace t ht
    dsimp only [runLSOutcome]
    cases hr : runLSFrom (compileLSStmtProg P) x t initialLSConfig with
    | inl _ => trivial
    | inr cfg =>
        rw [hr] at hsp
        exact spaceBounded_mono hS_le hsp

end PNP.ConsFreePrograms
