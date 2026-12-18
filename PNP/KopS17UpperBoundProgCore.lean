/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.KopS17FExprStdLibCore

/-!
# Verified `FExpr` Arithmetic, Digit Extraction, and Enumeration Library (Kop & Simonsen 2017, Sec. 5.2)

Self-contained core-Lean, choice-free correctness and polynomial `FRuns` cost proofs for the
arithmetic, digit-extraction, and Cartesian enumeration functions (`prog[9..19]`) of `stdLibFns`:
`natAdd`, `natMul`, `natPow`, `natLt`, `natSub`, `natDivMod`, `divPow`, `getDigit`, `mapCons`,
`enumRange`, and `enumNatList`.

## Contents

1. **Unary `Nat` Arithmetic (`natAdd_runs`, `natMul_runs`, `natPow_runs`, `natLt_runs`, `natSub_runs`):**
   - Verified `FRuns` bounds for addition, multiplication, exponentiation, comparison, and subtraction.
2. **Euclidean Division and Base-`b` Digit Extraction (`natDivMod_runs`, `divPow_runs`, `getDigit_runs`):**
   - Verified `FRuns` bounds for `(a / b, a % b)`, `code / base ^ j`, and `getDigit base code j`.
3. **Cartesian Product Enumeration (`mapCons_runs`, `enumRange_runs`, `enumNatList_runs`):**
   - Verified `FRuns` bounds matching `enumNatList` for Algorithm 5.2 statement enumeration.
-/

set_option autoImplicit false

namespace PNP.KopS17

open PNP.Huet80AbstractRewritingCore

/-! ## Section 1: Unary `Nat` Arithmetic (`prog[9..13]`) -/

/-- Correctness and quadratic cost bound for `bodyNatAdd` (`prog[9]`). -/
theorem natAdd_runs {prog : List FExpr} (hlib : HasStdLib prog) :
    forall a b : Nat,
      FRuns prog [.pair (encNat a) (encNat b)] bodyNatAdd (encNat (a + b))
        (2000 * retScale prog * (a + b + 1) ^ 2) := by
  let P := retScale prog; have hP : 1 <= P := one_le_retScale prog
  intro a
  induction a with
  | zero =>
    intro b
    let S := 0 + b + 1; let X := P * S
    have hS : 1 <= S := Nat.succ_le_succ (Nat.zero_le _); have hX : 1 <= X := Nat.mul_pos hP hS
    have ha : (encNat 0).size <= 1 * X := by rw [Nat.one_mul]; exact hX
    have hb : (encNat b).size <= 2 * X := lift_X prog (encNat_size_le_two (by simp [S]))
    have hp0 : (Val.pair (encNat 0) (encNat b)).size <= 4 * X := pair_size_le_X ha hb hX
    have he0 : envSize [.pair (encNat 0) (encNat b)] <= 4 * X := envSize_single_le hp0
    have he1 : envSize [encNat 0, encNat b, .pair (encNat 0) (encNat b)] <= 7 * X :=
      envSize_cons_le ha (envSize_cons_le hb he0)
    have hres : encNat (0 + b) = encNat b := by rw [Nat.zero_add]
    rw [hres]
    exact (FRuns.matchPairX (FRuns.varX 0 rfl he0)
      (FRuns.matchNilX (FRuns.varX 0 rfl he1) (FRuns.varX 1 rfl he1) hX) hp0).mono
      (close_base (d := 2) (by decide) hS (by decide))
  | succ a' ih =>
    intro b
    let S := (a' + 1) + b + 1; let S' := a' + b + 1; let X := P * S
    have hS : 1 <= S := Nat.succ_le_succ (Nat.zero_le _); have hX : 1 <= X := Nat.mul_pos hP hS
    have hR : progRetTags prog <= X := Nat.le_trans (progRetTags_le_retScale prog) (const_le_mul_of_pos hS)
    have hstep : S' + 1 <= S := by
      dsimp only [S', S]; rw [Nat.add_assoc a' 1 b, Nat.add_comm 1 b, <- Nat.add_assoc a' b 1]; exact Nat.le_refl _
    have ha : (encNat (a' + 1)).size <= 2 * X := lift_X prog (encNat_size_le_two (by
      dsimp only [S]; rw [Nat.add_assoc (a' + 1) b 1, Nat.add_comm b 1, <- Nat.add_assoc]; exact Nat.le_add_right _ _))
    have ha' : (encNat a').size <= 2 * X := Nat.le_trans (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_succ _)) ha
    have hb : (encNat b).size <= 2 * X := lift_X prog (encNat_size_le_two (by
      dsimp only [S]; exact Nat.add_le_add_right (Nat.le_add_left b (a' + 1)) 1))
    have hnil : Val.nil.size <= 1 * X := by rw [Nat.one_mul]; exact hX
    have hp0 : (Val.pair (encNat (a' + 1)) (encNat b)).size <= 5 * X := pair_size_le_X ha hb hX
    have he0 : envSize [.pair (encNat (a' + 1)) (encNat b)] <= 5 * X := envSize_single_le hp0
    have he1 : envSize [encNat (a' + 1), encNat b, .pair (encNat (a' + 1)) (encNat b)] <= 9 * X :=
      envSize_cons_le ha (envSize_cons_le hb he0)
    have he2 : envSize [.nil, encNat a', encNat (a' + 1), encNat b, .pair (encNat (a' + 1)) (encNat b)] <= 12 * X :=
      envSize_cons_le hnil (envSize_cons_le ha' he1)
    have harg : (Val.pair (encNat a') (encNat b)).size <= 5 * X := pair_size_le_X ha' hb hX
    have hc := FRuns.callX hlib.h9 (FRuns.pairX (FRuns.varX 3 rfl he2) (FRuns.varX 1 rfl he2) hX) (ih b) harg hR
    have hres : encNat (a' + 1 + b) = .pair .nil (encNat (a' + b)) := by rw [Nat.succ_add]; rfl
    rw [hres]
    refine (FRuns.matchPairX (FRuns.varX 0 rfl he0)
      (FRuns.matchPairX (FRuns.varX 0 rfl he1) (FRuns.fSuccX hc hX) ha) hp0).mono ?_
    simp only [Nat.zero_add]
    exact close_step1 hstep hS (Nat.le_refl 1) (Nat.le_refl _) (by decide)

/-- Correctness and cubic cost bound for `bodyNatMul` (`prog[10]`). -/
theorem natMul_runs {prog : List FExpr} (hlib : HasStdLib prog) :
    forall a b : Nat,
      FRuns prog [.pair (encNat a) (encNat b)] bodyNatMul (encNat (a * b))
        (4000 * retScale prog * (a * b + a + b + 1) ^ 3) := by
  let P := retScale prog; have hP : 1 <= P := one_le_retScale prog
  intro a
  induction a with
  | zero =>
    intro b
    let S := 0 * b + 0 + b + 1; let X := P * S
    have hS : 1 <= S := Nat.succ_le_succ (Nat.zero_le _); have hX : 1 <= X := Nat.mul_pos hP hS
    have ha : (encNat 0).size <= 1 * X := by rw [Nat.one_mul]; exact hX
    have hb : (encNat b).size <= 2 * X := lift_X prog (encNat_size_le_two (by simp [S]))
    have hp0 : (Val.pair (encNat 0) (encNat b)).size <= 4 * X := pair_size_le_X ha hb hX
    have he0 : envSize [.pair (encNat 0) (encNat b)] <= 4 * X := envSize_single_le hp0
    have he1 : envSize [encNat 0, encNat b, .pair (encNat 0) (encNat b)] <= 7 * X :=
      envSize_cons_le ha (envSize_cons_le hb he0)
    have hres : encNat (0 * b) = .nil := by rw [Nat.zero_mul]; rfl
    rw [hres]
    exact (FRuns.matchPairX (FRuns.varX 0 rfl he0)
      (FRuns.matchNilX (FRuns.varX 0 rfl he1) (FRuns.nilX hX) hX) hp0).mono
      (close_base (d := 3) (by decide) hS (by decide))
  | succ a' ih =>
    intro b
    let S := (a' + 1) * b + (a' + 1) + b + 1; let S' := a' * b + a' + b + 1; let X := P * S
    have hS : 1 <= S := Nat.succ_le_succ (Nat.zero_le _); have hX : 1 <= X := Nat.mul_pos hP hS
    have hR : progRetTags prog <= X := Nat.le_trans (progRetTags_le_retScale prog) (const_le_mul_of_pos hS)
    have hstep : S' + 1 <= S := by
      dsimp only [S', S]
      have h1 : a' * b <= (a' + 1) * b := Nat.mul_le_mul_right b (Nat.le_succ a')
      have h2 := Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add h1 (Nat.le_refl (a' + 1))) b) 1
      have h3 : a' * b + a' + b + 1 + 1 = a' * b + (a' + 1) + b + 1 := by
        rw [Nat.add_assoc (a' * b + a') b 1, Nat.add_comm b 1, <- Nat.add_assoc (a' * b + a') 1 b,
          Nat.add_assoc (a' * b) a' 1]
      rw [h3]; exact h2
    have hadd_le : b + a' * b + 1 <= S := by
      dsimp only [S]; rw [Nat.succ_mul, Nat.add_comm (a' * b) b]
      exact Nat.add_le_add_right (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)) 1
    have ha : (encNat (a' + 1)).size <= 2 * X := lift_X prog (encNat_size_le_two (by
      dsimp only [S]
      exact Nat.add_le_add_right (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _)) 1))
    have ha' : (encNat a').size <= 2 * X := Nat.le_trans (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_succ _)) ha
    have hb : (encNat b).size <= 2 * X := lift_X prog (encNat_size_le_two (by
      dsimp only [S]; exact Nat.add_le_add_right (Nat.le_add_left _ _) 1))
    have hprod : (encNat (a' * b)).size <= 2 * X := lift_X prog (encNat_size_le_two (by
      dsimp only [S]
      exact Nat.add_le_add_right (Nat.le_trans (Nat.mul_le_mul_right b (Nat.le_succ a'))
        (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))) 1))
    have hnil : Val.nil.size <= 1 * X := by rw [Nat.one_mul]; exact hX
    have hp0 : (Val.pair (encNat (a' + 1)) (encNat b)).size <= 5 * X := pair_size_le_X ha hb hX
    have he0 : envSize [.pair (encNat (a' + 1)) (encNat b)] <= 5 * X := envSize_single_le hp0
    have he1 : envSize [encNat (a' + 1), encNat b, .pair (encNat (a' + 1)) (encNat b)] <= 9 * X :=
      envSize_cons_le ha (envSize_cons_le hb he0)
    have he2 : envSize [.nil, encNat a', encNat (a' + 1), encNat b, .pair (encNat (a' + 1)) (encNat b)] <= 12 * X :=
      envSize_cons_le hnil (envSize_cons_le ha' he1)
    have harg1 : (Val.pair (encNat a') (encNat b)).size <= 5 * X := pair_size_le_X ha' hb hX
    have harg2 : (Val.pair (encNat b) (encNat (a' * b))).size <= 5 * X := pair_size_le_X hb hprod hX
    have hc1 := FRuns.callX hlib.h10 (FRuns.pairX (FRuns.varX 3 rfl he2) (FRuns.varX 1 rfl he2) hX) (ih b) harg1 hR
    have hc2 := FRuns.callX hlib.h9 (FRuns.pairX hc1 (FRuns.varX 3 rfl he2) hX) (natAdd_runs hlib b (a' * b)) harg2 hR
    have hres : encNat ((a' + 1) * b) = encNat (b + a' * b) := by rw [Nat.succ_mul, Nat.add_comm]
    rw [hres]
    refine (FRuns.matchPairX (FRuns.varX 0 rfl he0) (FRuns.matchPairX (FRuns.varX 0 rfl he1) hc2 ha) hp0).mono ?_
    simp only [Nat.zero_add, Nat.add_zero]
    exact close_step2 hstep hS (by decide) (Nat.le_refl _)
      (Nat.mul_le_mul_left (2000 * P) (Nat.pow_le_pow_left hadd_le 2)) (by decide)

/-- Correctness and quartic cost bound for `bodyNatPow` (`prog[11]`). -/
theorem natPow_runs {prog : List FExpr} (hlib : HasStdLib prog) (b : Nat) :
    forall e : Nat,
      FRuns prog [.pair (encNat b) (encNat e)] bodyNatPow (encNat (b ^ e))
        (40000 * retScale prog * (b ^ e + b + 2 * e + 2) ^ 4) := by
  let P := retScale prog; have hP : 1 <= P := one_le_retScale prog
  intro e
  induction e with
  | zero =>
    let S := b ^ 0 + b + 2 * 0 + 2; let X := P * S
    have hS : 1 <= S := Nat.succ_le_succ (Nat.zero_le _); have hX : 1 <= X := Nat.mul_pos hP hS
    have hb : (encNat b).size <= 2 * X := lift_X prog (encNat_size_le_two (by
      dsimp only [S]; exact Nat.le_trans (Nat.add_le_add_left (by decide : 1 <= 2) b)
        (Nat.add_le_add_right (Nat.le_add_left b _) 2)))
    have he : (encNat 0).size <= 1 * X := by rw [Nat.one_mul]; exact hX
    have hp0 : (Val.pair (encNat b) (encNat 0)).size <= 4 * X := pair_size_le_X hb he hX
    have he0 : envSize [.pair (encNat b) (encNat 0)] <= 4 * X := envSize_single_le hp0
    have he1 : envSize [encNat b, encNat 0, .pair (encNat b) (encNat 0)] <= 7 * X :=
      envSize_cons_le hb (envSize_cons_le he he0)
    exact (FRuns.matchPairX (FRuns.varX 0 rfl he0)
      (FRuns.matchNilX (FRuns.varX 1 rfl he1) (FRuns.fSuccX (FRuns.nilX hX) hX) hX) hp0).mono
      (close_base (d := 4) (by decide) hS (by decide))
  | succ e' ih =>
    let S := b ^ (e' + 1) + b + 2 * (e' + 1) + 2
    let S' := b ^ e' + b + 2 * e' + 2; let X := P * S
    have hS : 1 <= S := Nat.succ_le_succ (Nat.zero_le _); have hX : 1 <= X := Nat.mul_pos hP hS
    have hR : progRetTags prog <= X := Nat.le_trans (progRetTags_le_retScale prog) (const_le_mul_of_pos hS)
    have hstep : S' + 1 <= S := by
      dsimp only [S', S]
      cases b with
      | zero =>
        have hz : 0 ^ e' <= 1 := by cases e' with | zero => exact Nat.le_refl 1 | succ _ => exact Nat.zero_le 1
        rw [Nat.add_zero, Nat.add_zero, Nat.mul_add, Nat.mul_one]
        have h1 : 0 ^ e' + 2 * e' + 2 + 1 <= 1 + 2 * e' + 2 + 1 :=
          Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right hz _) 2) 1
        have h2 : 1 + 2 * e' + 2 + 1 = 2 * e' + 2 + 2 := by
          rw [Nat.add_comm 1 (2 * e'), Nat.add_assoc (2 * e') 1 2, Nat.add_assoc (2 * e') 3 1]
        rw [h2] at h1; exact Nat.le_trans h1 (Nat.add_le_add_right (Nat.le_add_left _ _) 2)
      | succ b' =>
        have hp : (b' + 1) ^ e' <= (b' + 1) ^ (e' + 1) := Nat.pow_le_pow_right (Nat.zero_lt_succ b') (Nat.le_succ e')
        rw [Nat.mul_add, Nat.mul_one]
        have h1 : (b' + 1) ^ e' + (b' + 1) + 2 * e' + 2 + 1 <=
            (b' + 1) ^ (e' + 1) + (b' + 1) + 2 * e' + 2 + 1 :=
          Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right hp _) _) 2) 1
        have h2 : (b' + 1) ^ (e' + 1) + (b' + 1) + 2 * e' + 2 + 1 <=
            (b' + 1) ^ (e' + 1) + (b' + 1) + (2 * e' + 2) + 2 := by
          rw [Nat.add_assoc ((b' + 1) ^ (e' + 1) + (b' + 1)) (2 * e') 2]
          exact Nat.add_le_add_left (by decide : 1 <= 2) _
        exact Nat.le_trans h1 h2
    have hmul_le : b * b ^ e' + b + b ^ e' + 1 <= 2 * S := by
      have hpow_eq : b * b ^ e' = b ^ (e' + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
      rw [hpow_eq]
      have h1 : b ^ (e' + 1) + b + 1 <= S := by
        dsimp only [S]
        have ha : b ^ (e' + 1) + b <= b ^ (e' + 1) + b + 2 * (e' + 1) := Nat.le_add_right _ _
        exact Nat.add_le_add ha (by decide : 1 <= 2)
      have h2 : b ^ e' <= S := Nat.le_trans (Nat.le_trans (Nat.le_add_right _ _)
        (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ 2))) (Nat.le_trans (Nat.le_succ _) hstep)
      have hre : b ^ (e' + 1) + b + b ^ e' + 1 = (b ^ (e' + 1) + b + 1) + b ^ e' := by
        rw [Nat.add_assoc (b ^ (e' + 1) + b) (b ^ e') 1, Nat.add_comm (b ^ e') 1, <- Nat.add_assoc]
      rw [hre, Nat.two_mul]; exact Nat.add_le_add h1 h2
    have hb : (encNat b).size <= 2 * X := lift_X prog (encNat_size_le_two (by
      dsimp only [S]; exact Nat.le_trans (Nat.add_le_add_left (by decide : 1 <= 2) b)
        (Nat.add_le_add_right (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _)) 2)))
    have he : (encNat (e' + 1)).size <= 2 * X := lift_X prog (encNat_size_le_two (by
      dsimp only [S]
      have h1 : e' + 1 <= 2 * (e' + 1) := by rw [Nat.two_mul]; exact Nat.le_add_right _ _
      exact Nat.le_trans (Nat.add_le_add h1 (by decide : 1 <= 2)) (Nat.add_le_add_right (Nat.le_add_left _ _) 2)))
    have he' : (encNat e').size <= 2 * X := Nat.le_trans (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_succ _)) he
    have hpe : (encNat (b ^ e')).size <= 2 * X := lift_X prog (encNat_size_le_two (by
      have hle : b ^ e' + 1 <= S' := by
        dsimp only [S']; exact Nat.le_trans (Nat.add_le_add_left (by decide : 1 <= 2) _)
          (Nat.add_le_add_right (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)) 2)
      exact Nat.le_trans hle (Nat.le_trans (Nat.le_succ _) hstep)))
    have hnil : Val.nil.size <= 1 * X := by rw [Nat.one_mul]; exact hX
    have hp0 : (Val.pair (encNat b) (encNat (e' + 1))).size <= 5 * X := pair_size_le_X hb he hX
    have he0 : envSize [.pair (encNat b) (encNat (e' + 1))] <= 5 * X := envSize_single_le hp0
    have he1 : envSize [encNat b, encNat (e' + 1), .pair (encNat b) (encNat (e' + 1))] <= 9 * X :=
      envSize_cons_le hb (envSize_cons_le he he0)
    have he2 : envSize [.nil, encNat e', encNat b, encNat (e' + 1), .pair (encNat b) (encNat (e' + 1))] <= 12 * X :=
      envSize_cons_le hnil (envSize_cons_le he' he1)
    have harg1 : (Val.pair (encNat b) (encNat e')).size <= 5 * X := pair_size_le_X hb he' hX
    have harg2 : (Val.pair (encNat b) (encNat (b ^ e'))).size <= 5 * X := pair_size_le_X hb hpe hX
    have hc1 := FRuns.callX hlib.h11 (FRuns.pairX (FRuns.varX 1 rfl he2) (FRuns.varX 2 rfl he2) hX) ih harg1 hR
    have hc2 := FRuns.callX hlib.h10 (FRuns.pairX hc1 (FRuns.varX 2 rfl he2) hX) (natMul_runs hlib b (b ^ e')) harg2 hR
    have hres : encNat (b ^ (e' + 1)) = encNat (b * b ^ e') := by rw [Nat.pow_succ, Nat.mul_comm]
    rw [hres]
    refine (FRuns.matchPairX (FRuns.varX 0 rfl he0) (FRuns.matchPairX (FRuns.varX 1 rfl he1) hc2 he) hp0).mono ?_
    simp only [Nat.zero_add, Nat.add_zero]
    have hsub : 4000 * P * (b * b ^ e' + b + b ^ e' + 1) ^ 3 <= 32000 * P * S ^ 3 := by
      have hp3 : (b * b ^ e' + b + b ^ e' + 1) ^ 3 <= (2 * S) ^ 3 := Nat.pow_le_pow_left hmul_le 3
      rw [Nat.mul_pow] at hp3
      have hmul := Nat.mul_le_mul_left (4000 * P) hp3
      have heq : 4000 * P * (2 ^ 3 * S ^ 3) = 32000 * P * S ^ 3 := by
        rw [<- Nat.mul_assoc, Nat.mul_assoc 4000 P 8, Nat.mul_comm P 8, <- Nat.mul_assoc 4000 8 P]
      rw [heq] at hmul; exact hmul
    exact close_step2 hstep hS (by decide) (Nat.le_refl _) hsub (by decide)

/-- Correctness and quadratic cost bound for `bodyNatLt` (`prog[12]`). -/
theorem natLt_runs {prog : List FExpr} (hlib : HasStdLib prog) :
    forall b a : Nat,
      FRuns prog [.pair (encNat a) (encNat b)] bodyNatLt (encBool (decide (a < b)))
        (2000 * retScale prog * (a + b + 1) ^ 2) := by
  let P := retScale prog; have hP : 1 <= P := one_le_retScale prog
  intro b
  induction b with
  | zero =>
    intro a
    let S := a + 0 + 1; let X := P * S
    have hS : 1 <= S := Nat.succ_le_succ (Nat.zero_le _); have hX : 1 <= X := Nat.mul_pos hP hS
    have ha : (encNat a).size <= 2 * X := lift_X prog (encNat_size_le_two (by simp [S]))
    have hb : (encNat 0).size <= 1 * X := by rw [Nat.one_mul]; exact hX
    have hp0 : (Val.pair (encNat a) (encNat 0)).size <= 4 * X := pair_size_le_X ha hb hX
    have he0 : envSize [.pair (encNat a) (encNat 0)] <= 4 * X := envSize_single_le hp0
    have he1 : envSize [encNat a, encNat 0, .pair (encNat a) (encNat 0)] <= 7 * X :=
      envSize_cons_le ha (envSize_cons_le hb he0)
    have hlt0 : decide (a < 0) = false := decide_eq_false (Nat.not_lt_zero a)
    rw [hlt0]
    exact (FRuns.matchPairX (FRuns.varX 0 rfl he0)
      (FRuns.matchNilX (FRuns.varX 1 rfl he1) (FRuns.fFalseX hX) hX) hp0).mono
      (close_base (d := 2) (by decide) hS (by decide))
  | succ b' ih =>
    intro a
    let S := a + (b' + 1) + 1; let X := P * S
    have hS : 1 <= S := Nat.succ_le_succ (Nat.zero_le _); have hX : 1 <= X := Nat.mul_pos hP hS
    have hR : progRetTags prog <= X := Nat.le_trans (progRetTags_le_retScale prog) (const_le_mul_of_pos hS)
    have ha : (encNat a).size <= 2 * X := lift_X prog (encNat_size_le_two (by
      dsimp only [S]; exact Nat.add_le_add_right (Nat.le_add_right a _) 1))
    have hb : (encNat (b' + 1)).size <= 2 * X := lift_X prog (encNat_size_le_two (by
      dsimp only [S]; exact Nat.add_le_add_right (Nat.le_add_left _ a) 1))
    have hb' : (encNat b').size <= 2 * X := Nat.le_trans (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_succ _)) hb
    have hnil : Val.nil.size <= 1 * X := by rw [Nat.one_mul]; exact hX
    have hp0 : (Val.pair (encNat a) (encNat (b' + 1))).size <= 5 * X := pair_size_le_X ha hb hX
    have he0 : envSize [.pair (encNat a) (encNat (b' + 1))] <= 5 * X := envSize_single_le hp0
    have he1 : envSize [encNat a, encNat (b' + 1), .pair (encNat a) (encNat (b' + 1))] <= 9 * X :=
      envSize_cons_le ha (envSize_cons_le hb he0)
    have he2 : envSize [.nil, encNat b', encNat a, encNat (b' + 1), .pair (encNat a) (encNat (b' + 1))] <= 12 * X :=
      envSize_cons_le hnil (envSize_cons_le hb' he1)
    cases a with
    | zero =>
      have hlt : decide (0 < b' + 1) = true := decide_eq_true (Nat.zero_lt_succ b')
      rw [hlt]
      exact (FRuns.matchPairX (FRuns.varX 0 rfl he0) (FRuns.matchPairX (FRuns.varX 1 rfl he1)
        (FRuns.matchNilX (FRuns.varX 2 rfl he2) (FRuns.fTrueX hX) hX) hb) hp0).mono
        (close_base (d := 2) (by decide) hS (by decide))
    | succ a' =>
      let S' := a' + b' + 1
      have hstep : S' + 1 <= S := by
        dsimp only [S', S]
        have h1 : a' + b' + 1 <= (a' + 1) + (b' + 1) := by
          rw [Nat.add_assoc a' 1 (b' + 1), Nat.add_comm 1 (b' + 1), <- Nat.add_assoc a' (b' + 1) 1,
            <- Nat.add_assoc a' b' 1]
          exact Nat.le_succ _
        exact Nat.add_le_add_right h1 1
      have ha' : (encNat a').size <= 2 * X := Nat.le_trans (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_succ _)) ha
      have he3 : envSize [.nil, encNat a', .nil, encNat b', encNat (a' + 1), encNat (b' + 1),
          .pair (encNat (a' + 1)) (encNat (b' + 1))] <= 15 * X := envSize_cons_le hnil (envSize_cons_le ha' he2)
      have harg : (Val.pair (encNat a') (encNat b')).size <= 5 * X := pair_size_le_X ha' hb' hX
      have hdec : decide (a' + 1 < b' + 1) = decide (a' < b') := by
        cases h0 : decide (a' < b') with
        | true => exact decide_eq_true (Nat.succ_lt_succ (of_decide_eq_true h0))
        | false => exact decide_eq_false (fun h => of_decide_eq_false h0 (Nat.lt_of_succ_lt_succ h))
      rw [hdec]
      have hc := FRuns.callX hlib.h12 (FRuns.pairX (FRuns.varX 3 rfl he3) (FRuns.varX 1 rfl he3) hX) (ih a') harg hR
      refine (FRuns.matchPairX (FRuns.varX 0 rfl he0) (FRuns.matchPairX (FRuns.varX 1 rfl he1)
        (FRuns.matchPairX (FRuns.varX 2 rfl he2) hc ha) hb) hp0).mono ?_
      simp only [Nat.zero_add, Nat.add_zero]
      exact close_step1 hstep hS (Nat.le_refl 1) (Nat.le_refl _) (by decide)

/-- Correctness and quadratic cost bound for `bodyNatSub` (`prog[13]`). -/
theorem natSub_runs {prog : List FExpr} (hlib : HasStdLib prog) :
    forall b a : Nat,
      FRuns prog [.pair (encNat a) (encNat b)] bodyNatSub (encNat (a - b))
        (2000 * retScale prog * (a + b + 1) ^ 2) := by
  let P := retScale prog; have hP : 1 <= P := one_le_retScale prog
  intro b
  induction b with
  | zero =>
    intro a
    let S := a + 0 + 1; let X := P * S
    have hS : 1 <= S := Nat.succ_le_succ (Nat.zero_le _); have hX : 1 <= X := Nat.mul_pos hP hS
    have ha : (encNat a).size <= 2 * X := lift_X prog (encNat_size_le_two (by simp [S]))
    have hb : (encNat 0).size <= 1 * X := by rw [Nat.one_mul]; exact hX
    have hp0 : (Val.pair (encNat a) (encNat 0)).size <= 4 * X := pair_size_le_X ha hb hX
    have he0 : envSize [.pair (encNat a) (encNat 0)] <= 4 * X := envSize_single_le hp0
    have he1 : envSize [encNat a, encNat 0, .pair (encNat a) (encNat 0)] <= 7 * X :=
      envSize_cons_le ha (envSize_cons_le hb he0)
    rw [Nat.sub_zero]
    exact (FRuns.matchPairX (FRuns.varX 0 rfl he0)
      (FRuns.matchNilX (FRuns.varX 1 rfl he1) (FRuns.varX 0 rfl he1) hX) hp0).mono
      (close_base (d := 2) (by decide) hS (by decide))
  | succ b' ih =>
    intro a
    let S := a + (b' + 1) + 1; let X := P * S
    have hS : 1 <= S := Nat.succ_le_succ (Nat.zero_le _); have hX : 1 <= X := Nat.mul_pos hP hS
    have hR : progRetTags prog <= X := Nat.le_trans (progRetTags_le_retScale prog) (const_le_mul_of_pos hS)
    have ha : (encNat a).size <= 2 * X := lift_X prog (encNat_size_le_two (by
      dsimp only [S]; exact Nat.add_le_add_right (Nat.le_add_right a _) 1))
    have hb : (encNat (b' + 1)).size <= 2 * X := lift_X prog (encNat_size_le_two (by
      dsimp only [S]; exact Nat.add_le_add_right (Nat.le_add_left _ a) 1))
    have hb' : (encNat b').size <= 2 * X := Nat.le_trans (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_succ _)) hb
    have hnil : Val.nil.size <= 1 * X := by rw [Nat.one_mul]; exact hX
    have hp0 : (Val.pair (encNat a) (encNat (b' + 1))).size <= 5 * X := pair_size_le_X ha hb hX
    have he0 : envSize [.pair (encNat a) (encNat (b' + 1))] <= 5 * X := envSize_single_le hp0
    have he1 : envSize [encNat a, encNat (b' + 1), .pair (encNat a) (encNat (b' + 1))] <= 9 * X :=
      envSize_cons_le ha (envSize_cons_le hb he0)
    have he2 : envSize [.nil, encNat b', encNat a, encNat (b' + 1), .pair (encNat a) (encNat (b' + 1))] <= 12 * X :=
      envSize_cons_le hnil (envSize_cons_le hb' he1)
    cases a with
    | zero =>
      rw [Nat.zero_sub]
      exact (FRuns.matchPairX (FRuns.varX 0 rfl he0) (FRuns.matchPairX (FRuns.varX 1 rfl he1)
        (FRuns.matchNilX (FRuns.varX 2 rfl he2) (FRuns.nilX hX) hX) hb) hp0).mono
        (close_base (d := 2) (by decide) hS (by decide))
    | succ a' =>
      let S' := a' + b' + 1
      have hstep : S' + 1 <= S := by
        dsimp only [S', S]
        have h1 : a' + b' + 1 <= (a' + 1) + (b' + 1) := by
          rw [Nat.add_assoc a' 1 (b' + 1), Nat.add_comm 1 (b' + 1), <- Nat.add_assoc a' (b' + 1) 1,
            <- Nat.add_assoc a' b' 1]
          exact Nat.le_succ _
        exact Nat.add_le_add_right h1 1
      have ha' : (encNat a').size <= 2 * X := Nat.le_trans (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_succ _)) ha
      have he3 : envSize [.nil, encNat a', .nil, encNat b', encNat (a' + 1), encNat (b' + 1),
          .pair (encNat (a' + 1)) (encNat (b' + 1))] <= 15 * X := envSize_cons_le hnil (envSize_cons_le ha' he2)
      have harg : (Val.pair (encNat a') (encNat b')).size <= 5 * X := pair_size_le_X ha' hb' hX
      rw [Nat.succ_sub_succ]
      have hc := FRuns.callX hlib.h13 (FRuns.pairX (FRuns.varX 3 rfl he3) (FRuns.varX 1 rfl he3) hX) (ih a') harg hR
      refine (FRuns.matchPairX (FRuns.varX 0 rfl he0) (FRuns.matchPairX (FRuns.varX 1 rfl he1)
        (FRuns.matchPairX (FRuns.varX 2 rfl he2) hc ha) hb) hp0).mono ?_
      simp only [Nat.zero_add, Nat.add_zero]
      exact close_step1 hstep hS (Nat.le_refl 1) (Nat.le_refl _) (by decide)

/-! ## Section 2: Euclidean Division and Base-`b` Digit Extraction (`prog[14..16]`) -/

/-- Correctness and cubic cost bound for `bodyNatDivMod` (`prog[14]`). -/
theorem natDivMod_runs {prog : List FExpr} (hlib : HasStdLib prog) :
    forall a b : Nat,
      FRuns prog [.pair (encNat a) (encNat b)] bodyNatDivMod (.pair (encNat (a / b)) (encNat (a % b)))
        (8000 * retScale prog * (a + b + 1) ^ 3) := by
  let P := retScale prog; have hP : 1 <= P := one_le_retScale prog
  have hgen : forall n a b : Nat, a <= n ->
      FRuns prog [.pair (encNat a) (encNat b)] bodyNatDivMod (.pair (encNat (a / b)) (encNat (a % b)))
        (8000 * P * (a + b + 1) ^ 3) := by
    intro n
    induction n with
    | zero =>
      intro a b ha0
      have hae : a = 0 := Nat.eq_zero_of_le_zero ha0; subst hae
      let S := 0 + b + 1; let X := P * S
      have hS : 1 <= S := Nat.succ_le_succ (Nat.zero_le _); have hX : 1 <= X := Nat.mul_pos hP hS
      have hR : progRetTags prog <= X := Nat.le_trans (progRetTags_le_retScale prog) (const_le_mul_of_pos hS)
      have ha : (encNat 0).size <= 1 * X := by rw [Nat.one_mul]; exact hX
      have hb : (encNat b).size <= 2 * X := lift_X prog (encNat_size_le_two (by simp [S]))
      have hp0 : (Val.pair (encNat 0) (encNat b)).size <= 4 * X := pair_size_le_X ha hb hX
      have he0 : envSize [.pair (encNat 0) (encNat b)] <= 4 * X := envSize_single_le hp0
      have he1 : envSize [encNat 0, encNat b, .pair (encNat 0) (encNat b)] <= 7 * X :=
        envSize_cons_le ha (envSize_cons_le hb he0)
      cases b with
      | zero =>
        exact (FRuns.matchPairX (FRuns.varX 0 rfl he0) (FRuns.matchNilX (FRuns.varX 1 rfl he1)
          (FRuns.pairX (FRuns.varX 0 rfl he1) (FRuns.nilX hX) hX) hX) hp0).mono
          (close_base (d := 3) (by decide) hS (by decide))
      | succ b' =>
        have hb' : (encNat b').size <= 2 * X := Nat.le_trans (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_succ _)) hb
        have hnil : Val.nil.size <= 1 * X := by rw [Nat.one_mul]; exact hX
        have he2 : envSize [.nil, encNat b', encNat 0, encNat (b' + 1), .pair (encNat 0) (encNat (b' + 1))] <= 10 * X :=
          envSize_cons_le hnil (envSize_cons_le hb' he1)
        have he3 : envSize [.nil, .nil, .nil, encNat b', encNat 0, encNat (b' + 1),
            .pair (encNat 0) (encNat (b' + 1))] <= 12 * X := envSize_cons_le hnil (envSize_cons_le hnil he2)
        have hbool : (Val.pair .nil .nil).size <= 3 * X := const_le_mul_of_pos (c := 3) hX
        have hc1 := FRuns.callX hlib.h12 (FRuns.pairX (FRuns.varX 3 rfl he2) (FRuns.varX 2 rfl he2) hX)
          (natLt_runs hlib (b' + 1) 0) hp0 hR
        have hlt : decide (0 < b' + 1) = true := decide_eq_true (Nat.zero_lt_succ b')
        rw [hlt] at hc1; simp only [Nat.zero_div, Nat.zero_mod]
        refine (FRuns.matchPairX (FRuns.varX 0 rfl he0) (FRuns.matchPairX (FRuns.varX 1 rfl he1)
          (FRuns.matchPairX hc1 (FRuns.pairX (FRuns.varX 4 rfl he3) (FRuns.nilX hX) hX) hbool) hb) hp0).mono ?_
        simp only [Nat.zero_add, Nat.add_zero]
        have hSeq : b' + 1 + 1 = S := by dsimp only [S]; rw [Nat.zero_add]
        rw [hSeq]
        have h1 : 2000 * P * S ^ 2 <= 2000 * P * S ^ 3 :=
          Nat.mul_le_mul_left (2000 * P) (Nat.pow_le_pow_right hS (by decide : 2 <= 3))
        refine Nat.le_trans (Nat.add_le_add h1 (lin_to_poly (K := 6000) (d := 3) (by decide) hS (by decide))) ?_
        rw [<- Nat.add_mul, <- Nat.add_mul]
        exact Nat.mul_le_mul_right (S ^ 3) (Nat.mul_le_mul_right P (by decide : 2000 + 6000 <= 8000))
    | succ k ih =>
      intro a b hak
      let S := a + b + 1; let X := P * S
      have hS : 1 <= S := Nat.succ_le_succ (Nat.zero_le _); have hX : 1 <= X := Nat.mul_pos hP hS
      have hR : progRetTags prog <= X := Nat.le_trans (progRetTags_le_retScale prog) (const_le_mul_of_pos hS)
      have ha : (encNat a).size <= 2 * X := lift_X prog (encNat_size_le_two (by
        dsimp only [S]; exact Nat.add_le_add_right (Nat.le_add_right a b) 1))
      have hb : (encNat b).size <= 2 * X := lift_X prog (encNat_size_le_two (by
        dsimp only [S]; exact Nat.add_le_add_right (Nat.le_add_left b a) 1))
      have hp0 : (Val.pair (encNat a) (encNat b)).size <= 5 * X := pair_size_le_X ha hb hX
      have he0 : envSize [.pair (encNat a) (encNat b)] <= 5 * X := envSize_single_le hp0
      have he1 : envSize [encNat a, encNat b, .pair (encNat a) (encNat b)] <= 9 * X :=
        envSize_cons_le ha (envSize_cons_le hb he0)
      cases b with
      | zero =>
        simp only [Nat.div_zero, Nat.mod_zero]
        exact (FRuns.matchPairX (FRuns.varX 0 rfl he0) (FRuns.matchNilX (FRuns.varX 1 rfl he1)
          (FRuns.pairX (FRuns.varX 0 rfl he1) (FRuns.nilX hX) hX) hX) hp0).mono
          (close_base (d := 3) (by decide) hS (by decide))
      | succ b' =>
        have hb' : (encNat b').size <= 2 * X := Nat.le_trans (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_succ _)) hb
        have hnil : Val.nil.size <= 1 * X := by rw [Nat.one_mul]; exact hX
        have he2 : envSize [.nil, encNat b', encNat a, encNat (b' + 1), .pair (encNat a) (encNat (b' + 1))] <= 12 * X :=
          envSize_cons_le hnil (envSize_cons_le hb' he1)
        have hcLt := FRuns.callX hlib.h12 (FRuns.pairX (FRuns.varX 3 rfl he2) (FRuns.varX 2 rfl he2) hX)
          (natLt_runs hlib (b' + 1) a) hp0 hR
        cases hlt : decide (a < b' + 1) with
        | true =>
          have hltp := of_decide_eq_true hlt
          rw [hlt] at hcLt; rw [Nat.div_eq_of_lt hltp, Nat.mod_eq_of_lt hltp]
          have hbool : (Val.pair .nil .nil).size <= 3 * X := const_le_mul_of_pos (c := 3) hX
          have he3 : envSize [.nil, .nil, .nil, encNat b', encNat a, encNat (b' + 1),
              .pair (encNat a) (encNat (b' + 1))] <= 14 * X := envSize_cons_le hnil (envSize_cons_le hnil he2)
          refine (FRuns.matchPairX (FRuns.varX 0 rfl he0) (FRuns.matchPairX (FRuns.varX 1 rfl he1)
            (FRuns.matchPairX hcLt (FRuns.pairX (FRuns.varX 4 rfl he3) (FRuns.nilX hX) hX) hbool) hb) hp0).mono ?_
          simp only [Nat.zero_add, Nat.add_zero]
          have h1 : 2000 * P * S ^ 2 <= 2000 * P * S ^ 3 :=
            Nat.mul_le_mul_left (2000 * P) (Nat.pow_le_pow_right hS (by decide : 2 <= 3))
          refine Nat.le_trans (Nat.add_le_add h1 (lin_to_poly (K := 6000) (d := 3) (by decide) hS (by decide))) ?_
          rw [<- Nat.add_mul, <- Nat.add_mul]
          exact Nat.mul_le_mul_right (S ^ 3) (Nat.mul_le_mul_right P (by decide : 2000 + 6000 <= 8000))
        | false =>
          have hge : b' + 1 <= a := Nat.le_of_not_lt (of_decide_eq_false hlt)
          rw [hlt] at hcLt
          have hsub_lt : a - (b' + 1) < a :=
            Nat.sub_lt (Nat.lt_of_lt_of_le (Nat.zero_lt_succ b') hge) (Nat.zero_lt_succ b')
          have hsub_k : a - (b' + 1) <= k := Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hsub_lt hak)
          let S' := (a - (b' + 1)) + (b' + 1) + 1
          have hstep : S' + 1 <= S := by
            have hcomm : S' + 1 = (a - (b' + 1)).succ + (b' + 1) + 1 := by
              dsimp only [S']
              change a - (b' + 1) + (b' + 1) + 1 + 1 = a - (b' + 1) + 1 + (b' + 1) + 1
              rw [Nat.add_assoc (a - (b' + 1)) 1 (b' + 1), Nat.add_comm 1 (b' + 1),
                <- Nat.add_assoc (a - (b' + 1)) (b' + 1) 1]
            rw [hcomm]; exact Nat.add_le_add_right (Nat.add_le_add_right hsub_lt (b' + 1)) 1
          have hsub_a : a - (b' + 1) <= a := Nat.sub_le a (b' + 1)
          have hsub_enc : (encNat (a - (b' + 1))).size <= 2 * X := lift_X prog (encNat_size_le_two (by
            dsimp only [S]; exact Nat.add_le_add_right (Nat.le_trans hsub_a (Nat.le_add_right a _)) 1))
          have hq_enc : (encNat ((a - (b' + 1)) / (b' + 1))).size <= 2 * X := lift_X prog (encNat_size_le_two (by
            dsimp only [S]
            exact Nat.add_le_add_right
              (Nat.le_trans (Nat.div_le_self _ _) (Nat.le_trans hsub_a (Nat.le_add_right a _))) 1))
          have hr_enc : (encNat ((a - (b' + 1)) % (b' + 1))).size <= 2 * X := lift_X prog (encNat_size_le_two (by
            dsimp only [S]
            exact Nat.add_le_add_right (Nat.le_trans (Nat.mod_le _ _) (Nat.le_trans hsub_a (Nat.le_add_right a _))) 1))
          have hqr : (Val.pair (encNat ((a - (b' + 1)) / (b' + 1)))
              (encNat ((a - (b' + 1)) % (b' + 1)))).size <= 5 * X :=
            pair_size_le_X hq_enc hr_enc hX
          have hargRec : (Val.pair (encNat (a - (b' + 1))) (encNat (b' + 1))).size <= 5 * X :=
            pair_size_le_X hsub_enc hb hX
          have he3 : envSize [.pair (encNat ((a - (b' + 1)) / (b' + 1))) (encNat ((a - (b' + 1)) % (b' + 1))),
              .nil, encNat b', encNat a, encNat (b' + 1), .pair (encNat a) (encNat (b' + 1))] <= 17 * X :=
            envSize_cons_le hqr he2
          have he4 : envSize [encNat ((a - (b' + 1)) / (b' + 1)), encNat ((a - (b' + 1)) % (b' + 1)),
              .pair (encNat ((a - (b' + 1)) / (b' + 1))) (encNat ((a - (b' + 1)) % (b' + 1))),
              .nil, encNat b', encNat a, encNat (b' + 1), .pair (encNat a) (encNat (b' + 1))] <= 21 * X :=
            envSize_cons_le hq_enc (envSize_cons_le hr_enc he3)
          have hcSub := FRuns.callX hlib.h13 (FRuns.pairX (FRuns.varX 3 rfl he2) (FRuns.varX 2 rfl he2) hX)
            (natSub_runs hlib (b' + 1) a) hp0 hR
          have hcRec := FRuns.callX hlib.h14 (FRuns.pairX (FRuns.varX 3 rfl he2) hcSub hX)
            (ih (a - (b' + 1)) (b' + 1) hsub_k) hargRec hR
          have hdiv_eq : a / (b' + 1) = (a - (b' + 1)) / (b' + 1) + 1 := by
            rw [Nat.div_eq_sub_div (Nat.zero_lt_succ b') hge]
          have hmod_eq : a % (b' + 1) = (a - (b' + 1)) % (b' + 1) := by
            rw [Nat.mod_eq_sub_mod hge]
          rw [hdiv_eq, hmod_eq]
          refine (FRuns.matchPairX (FRuns.varX 0 rfl he0) (FRuns.matchPairX (FRuns.varX 1 rfl he1)
            (FRuns.matchNilX hcLt (FRuns.letEX hcRec
              (FRuns.matchPairX (FRuns.varX 0 rfl he3)
                (FRuns.pairX (FRuns.varX 1 rfl he4)
                  (FRuns.fSuccX (FRuns.varX 0 rfl he4) hX) hX) hqr) hqr) hX) hb) hp0).mono ?_
          simp only [Nat.zero_add, Nat.add_zero]
          have hre : 2000 * P * S ^ 2 + (2000 * P * S ^ 2 + 8000 * P * S' ^ 3) =
              8000 * P * S' ^ 3 + 4000 * P * S ^ 2 := by
            rw [<- Nat.add_assoc, Nat.add_comm (2000 * P * S ^ 2 + 2000 * P * S ^ 2) (8000 * P * S' ^ 3),
              <- Nat.add_mul (2000 * P) (2000 * P), <- Nat.add_mul 2000 2000 P]
          rw [hre]
          exact close_step2 hstep hS (by decide) (Nat.le_refl _) (Nat.le_refl _) (by decide)
  intro a b; exact hgen a a b (Nat.le_refl a)

/-- Correctness and quartic cost bound for `bodyDivPow` (`prog[15]`). -/
theorem divPow_runs {prog : List FExpr} (hlib : HasStdLib prog) (base : Nat) :
    forall j code : Nat,
      FRuns prog [.pair (encNat code) (.pair (encNat base) (encNat j))] bodyDivPow (encNat (code / base ^ j))
        (12000 * retScale prog * (code + base + j + 1) ^ 4) := by
  let P := retScale prog; have hP : 1 <= P := one_le_retScale prog
  intro j
  induction j with
  | zero =>
    intro code
    let S := code + base + 0 + 1; let X := P * S
    have hS : 1 <= S := Nat.succ_le_succ (Nat.zero_le _); have hX : 1 <= X := Nat.mul_pos hP hS
    have hc : (encNat code).size <= 2 * X := lift_X prog (encNat_size_le_two (by
      dsimp only [S]; exact Nat.add_le_add_right (Nat.le_add_right code base) 1))
    have hb : (encNat base).size <= 2 * X := lift_X prog (encNat_size_le_two (by
      dsimp only [S]; exact Nat.add_le_add_right (Nat.le_add_left base code) 1))
    have hj : (encNat 0).size <= 1 * X := by rw [Nat.one_mul]; exact hX
    have hbj : (Val.pair (encNat base) (encNat 0)).size <= 4 * X := pair_size_le_X hb hj hX
    have hp0 : (Val.pair (encNat code) (.pair (encNat base) (encNat 0))).size <= 7 * X := pair_size_le_X hc hbj hX
    have he0 : envSize [.pair (encNat code) (.pair (encNat base) (encNat 0))] <= 7 * X := envSize_single_le hp0
    have he1 : envSize [encNat code, .pair (encNat base) (encNat 0),
        .pair (encNat code) (.pair (encNat base) (encNat 0))] <= 13 * X := envSize_cons_le hc (envSize_cons_le hbj he0)
    have he2 : envSize [encNat base, encNat 0, encNat code, .pair (encNat base) (encNat 0),
        .pair (encNat code) (.pair (encNat base) (encNat 0))] <= 16 * X := envSize_cons_le hb (envSize_cons_le hj he1)
    rw [Nat.pow_zero, Nat.div_one]
    exact (FRuns.matchPairX (FRuns.varX 0 rfl he0) (FRuns.matchPairX (FRuns.varX 1 rfl he1)
      (FRuns.matchNilX (FRuns.varX 1 rfl he2) (FRuns.varX 2 rfl he2) hX) hbj) hp0).mono
      (close_base (d := 4) (by decide) hS (by decide))
  | succ j' ih =>
    intro code
    let S := code + base + (j' + 1) + 1; let S' := (code / base) + base + j' + 1; let X := P * S
    have hS : 1 <= S := Nat.succ_le_succ (Nat.zero_le _); have hX : 1 <= X := Nat.mul_pos hP hS
    have hR : progRetTags prog <= X := Nat.le_trans (progRetTags_le_retScale prog) (const_le_mul_of_pos hS)
    have hstep : S' + 1 <= S := by
      dsimp only [S', S]
      have h1 := Nat.add_le_add_right (Nat.add_le_add_right (Nat.div_le_self code base) base) j'
      have h2 := Nat.add_le_add_right (Nat.succ_le_succ h1) 1
      have h3 : (code + base + j').succ = code + base + (j' + 1) := Nat.add_assoc (code + base) j' 1
      rw [h3] at h2; exact h2
    have hcb : code + base + 1 <= S := Nat.add_le_add_right (Nat.le_add_right (code + base) (j' + 1)) 1
    have hc : (encNat code).size <= 2 * X := lift_X prog (encNat_size_le_two (by
      dsimp only [S]; exact Nat.add_le_add_right (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)) 1))
    have hb : (encNat base).size <= 2 * X := lift_X prog (encNat_size_le_two (by
      dsimp only [S]; exact Nat.add_le_add_right (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _)) 1))
    have hj : (encNat (j' + 1)).size <= 2 * X := lift_X prog (encNat_size_le_two (by
      dsimp only [S]; exact Nat.add_le_add_right (Nat.le_add_left _ _) 1))
    have hj' : (encNat j').size <= 2 * X := Nat.le_trans (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_succ _)) hj
    have hq : (encNat (code / base)).size <= 2 * X := lift_X prog (encNat_size_le_two (by
      dsimp only [S]
      exact Nat.add_le_add_right (Nat.le_trans (Nat.div_le_self _ _)
        (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))) 1))
    have hr : (encNat (code % base)).size <= 2 * X := lift_X prog (encNat_size_le_two (by
      dsimp only [S]
      exact Nat.add_le_add_right (Nat.le_trans (Nat.mod_le _ _)
        (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))) 1))
    have hnil : Val.nil.size <= 1 * X := by rw [Nat.one_mul]; exact hX
    have hbj : (Val.pair (encNat base) (encNat (j' + 1))).size <= 5 * X := pair_size_le_X hb hj hX
    have hp0 : (Val.pair (encNat code) (.pair (encNat base) (encNat (j' + 1)))).size <= 8 * X :=
      pair_size_le_X hc hbj hX
    have he0 : envSize [.pair (encNat code) (.pair (encNat base) (encNat (j' + 1)))] <= 8 * X := envSize_single_le hp0
    have he1 : envSize [encNat code, .pair (encNat base) (encNat (j' + 1)),
        .pair (encNat code) (.pair (encNat base) (encNat (j' + 1)))] <= 15 * X :=
      envSize_cons_le hc (envSize_cons_le hbj he0)
    have he2 : envSize [encNat base, encNat (j' + 1), encNat code, .pair (encNat base) (encNat (j' + 1)),
        .pair (encNat code) (.pair (encNat base) (encNat (j' + 1)))] <= 19 * X :=
      envSize_cons_le hb (envSize_cons_le hj he1)
    have he3 : envSize [.nil, encNat j', encNat base, encNat (j' + 1), encNat code,
        .pair (encNat base) (encNat (j' + 1)),
        .pair (encNat code) (.pair (encNat base) (encNat (j' + 1)))] <= 22 * X :=
      envSize_cons_le hnil (envSize_cons_le hj' he2)
    have hqr : (Val.pair (encNat (code / base)) (encNat (code % base))).size <= 5 * X := pair_size_le_X hq hr hX
    have he4 : envSize [encNat (code / base), encNat (code % base), .nil, encNat j', encNat base, encNat (j' + 1),
        encNat code, .pair (encNat base) (encNat (j' + 1)),
        .pair (encNat code) (.pair (encNat base) (encNat (j' + 1)))] <= 26 * X :=
      envSize_cons_le hq (envSize_cons_le hr he3)
    have hdmArg : (Val.pair (encNat code) (encNat base)).size <= 5 * X := pair_size_le_X hc hb hX
    have hrecArg : (Val.pair (encNat (code / base)) (.pair (encNat base) (encNat j'))).size <= 8 * X :=
      pair_size_le_X hq (pair_size_le_X hb hj' hX) hX
    have hdm := FRuns.callX hlib.h14 (FRuns.pairX (FRuns.varX 2 rfl he3) (FRuns.varX 4 rfl he3) hX)
      (natDivMod_runs hlib code base) hdmArg hR
    have hfst := FRuns.fFstX hdm he4 hqr
    have hrec := FRuns.callX hlib.h15
      (FRuns.pairX (FRuns.pairX (FRuns.varX 1 rfl he3) (FRuns.varX 2 rfl he3) hX) hfst hX) (ih (code / base)) hrecArg hR
    have hdiv_eq : code / base ^ (j' + 1) = (code / base) / base ^ j' := by
      rw [Nat.pow_succ, Nat.mul_comm (base ^ j') base, <- Nat.div_div_eq_div_mul]
    rw [hdiv_eq]
    refine (FRuns.matchPairX (FRuns.varX 0 rfl he0) (FRuns.matchPairX (FRuns.varX 1 rfl he1)
      (FRuns.matchPairX (FRuns.varX 1 rfl he2) hrec hj) hbj) hp0).mono ?_
    simp only [Nat.zero_add, Nat.add_zero]
    rw [Nat.add_comm (8000 * P * (code + base + 1) ^ 3)]
    exact close_step2 hstep hS (by decide) (Nat.le_refl _)
      (Nat.mul_le_mul_left (8000 * P) (Nat.pow_le_pow_left hcb 3)) (by decide)

/-- Correctness and quartic cost bound for `bodyGetDigit` (`prog[16]`). -/
theorem getDigit_runs {prog : List FExpr} (hlib : HasStdLib prog) (base code j : Nat) :
    FRuns prog [.pair (encNat base) (.pair (encNat code) (encNat j))] bodyGetDigit
      (encNat (getDigit base code j)) (24000 * retScale prog * (code + base + j + 1) ^ 4) := by
  let P := retScale prog; have hP : 1 <= P := one_le_retScale prog
  let S := code + base + j + 1; let X := P * S
  have hS : 1 <= S := Nat.succ_le_succ (Nat.zero_le _); have hX : 1 <= X := Nat.mul_pos hP hS
  have hR : progRetTags prog <= X := Nat.le_trans (progRetTags_le_retScale prog) (const_le_mul_of_pos hS)
  have hc : (encNat code).size <= 2 * X := lift_X prog (encNat_size_le_two (by
    dsimp only [S]; exact Nat.add_le_add_right (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)) 1))
  have hb : (encNat base).size <= 2 * X := lift_X prog (encNat_size_le_two (by
    dsimp only [S]; exact Nat.add_le_add_right (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _)) 1))
  have hj : (encNat j).size <= 2 * X := lift_X prog (encNat_size_le_two (by
    dsimp only [S]; exact Nat.add_le_add_right (Nat.le_add_left _ _) 1))
  let q0 := code / base ^ j
  have hq0_le : q0 <= code := Nat.div_le_self _ _
  have hq0 : (encNat q0).size <= 2 * X := lift_X prog (encNat_size_le_two (by
    dsimp only [S]
    exact Nat.add_le_add_right (Nat.le_trans hq0_le (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))) 1))
  have hq1 : (encNat (q0 / base)).size <= 2 * X := lift_X prog (encNat_size_le_two (by
    dsimp only [S]
    exact Nat.add_le_add_right (Nat.le_trans (Nat.div_le_self _ _) (Nat.le_trans hq0_le
      (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))) 1))
  have hr1 : (encNat (q0 % base)).size <= 2 * X := lift_X prog (encNat_size_le_two (by
    dsimp only [S]
    exact Nat.add_le_add_right (Nat.le_trans (Nat.mod_le _ _) (Nat.le_trans hq0_le
      (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))) 1))
  have hcj : (Val.pair (encNat code) (encNat j)).size <= 5 * X := pair_size_le_X hc hj hX
  have hp0 : (Val.pair (encNat base) (.pair (encNat code) (encNat j))).size <= 8 * X := pair_size_le_X hb hcj hX
  have he0 : envSize [.pair (encNat base) (.pair (encNat code) (encNat j))] <= 8 * X := envSize_single_le hp0
  have he1 : envSize [encNat base, .pair (encNat code) (encNat j),
      .pair (encNat base) (.pair (encNat code) (encNat j))] <= 15 * X := envSize_cons_le hb (envSize_cons_le hcj he0)
  have he2 : envSize [encNat code, encNat j, encNat base, .pair (encNat code) (encNat j),
      .pair (encNat base) (.pair (encNat code) (encNat j))] <= 19 * X := envSize_cons_le hc (envSize_cons_le hj he1)
  have hqr : (Val.pair (encNat (q0 / base)) (encNat (q0 % base))).size <= 5 * X := pair_size_le_X hq1 hr1 hX
  have he3 : envSize [encNat (q0 / base), encNat (q0 % base), encNat code, encNat j, encNat base,
      .pair (encNat code) (encNat j), .pair (encNat base) (.pair (encNat code) (encNat j))] <= 23 * X :=
    envSize_cons_le hq1 (envSize_cons_le hr1 he2)
  have harg1 : (Val.pair (encNat code) (.pair (encNat base) (encNat j))).size <= 8 * X :=
    pair_size_le_X hc (pair_size_le_X hb hj hX) hX
  have harg2 : (Val.pair (encNat q0) (encNat base)).size <= 5 * X := pair_size_le_X hq0 hb hX
  have hdp := FRuns.callX hlib.h15
    (FRuns.pairX (FRuns.pairX (FRuns.varX 1 rfl he2) (FRuns.varX 2 rfl he2) hX) (FRuns.varX 0 rfl he2) hX)
    (divPow_runs hlib base j code) harg1 hR
  have hdm := FRuns.callX hlib.h14 (FRuns.pairX (FRuns.varX 2 rfl he2) hdp hX) (natDivMod_runs hlib q0 base) harg2 hR
  have hsnd := FRuns.fSndX hdm he3 hqr
  refine (FRuns.matchPairX (FRuns.varX 0 rfl he0) (FRuns.matchPairX (FRuns.varX 1 rfl he1) hsnd hcj) hp0).mono ?_
  simp only [Nat.zero_add, Nat.add_zero]
  have hqS : q0 + base + 1 <= S :=
    Nat.add_le_add_right (Nat.le_trans (Nat.add_le_add_right hq0_le base) (Nat.le_add_right _ _)) 1
  have hdm_b : 8000 * P * (q0 + base + 1) ^ 3 <= 8000 * P * S ^ 4 :=
    Nat.le_trans (Nat.mul_le_mul_left (8000 * P) (Nat.pow_le_pow_left hqS 3))
      (Nat.mul_le_mul_left (8000 * P) (Nat.pow_le_pow_right hS (by decide : 3 <= 4)))
  refine Nat.le_trans (Nat.add_le_add (Nat.add_le_add_left hdm_b _)
    (lin_to_poly (K := 4000) (d := 4) (by decide) hS (by decide))) ?_
  rw [<- Nat.add_mul, <- Nat.add_mul, <- Nat.add_mul, <- Nat.add_mul]
  exact Nat.mul_le_mul_right (S ^ 4) (Nat.mul_le_mul_right P (by decide : 12000 + 8000 + 4000 <= 24000))

/-! ## Section 3: Cartesian Product Enumeration (`prog[17..19]`) -/

/-- Correctness and quadratic cost bound for `bodyMapCons` (`prog[17]`). -/
theorem mapCons_runs {prog : List FExpr} (hlib : HasStdLib prog) (x : Val) :
    forall xss : Val,
      FRuns prog [.pair x xss] bodyMapCons (valMapCons x xss)
        (2000 * retScale prog * ((x.size + 1) * xss.size + x.size) ^ 2) := by
  let P := retScale prog; have hP : 1 <= P := one_le_retScale prog
  intro xss
  induction xss with
  | nil =>
    let S := (x.size + 1) * Val.nil.size + x.size; let X := P * S
    have hS : 1 <= S := Nat.le_trans (Val.size_pos x) (Nat.le_add_left _ _)
    have hX : 1 <= X := Nat.mul_pos hP hS
    have hx : x.size <= 1 * X := lift_X prog (by rw [Nat.one_mul]; exact Nat.le_add_left _ _)
    have hxss : Val.nil.size <= 1 * X := by rw [Nat.one_mul]; exact hX
    have hp0 : (Val.pair x .nil).size <= 3 * X := pair_size_le_X hx hxss hX
    have he0 : envSize [.pair x .nil] <= 3 * X := envSize_single_le hp0
    have he1 : envSize [x, .nil, .pair x .nil] <= 5 * X := envSize_cons_le hx (envSize_cons_le hxss he0)
    exact (FRuns.matchPairX (FRuns.varX 0 rfl he0)
      (FRuns.matchNilX (FRuns.varX 1 rfl he1) (FRuns.nilX hX) hX) hp0).mono
      (close_base (d := 2) (by decide) hS (by decide))
  | pair hd tl _ ih =>
    let S := (x.size + 1) * (Val.pair hd tl).size + x.size
    let S' := (x.size + 1) * tl.size + x.size; let X := P * S
    have hS : 1 <= S := Nat.le_trans (Val.size_pos x) (Nat.le_add_left _ _)
    have hX : 1 <= X := Nat.mul_pos hP hS
    have hR : progRetTags prog <= X := Nat.le_trans (progRetTags_le_retScale prog) (const_le_mul_of_pos hS)
    have htl_lt : tl.size + 1 <= (Val.pair hd tl).size := Nat.add_le_add_right (Nat.le_add_left _ _) 1
    have hstep : S' + 1 <= S := by
      dsimp only [S', S]
      have h1 : (x.size + 1) * (tl.size + 1) <= (x.size + 1) * (Val.pair hd tl).size :=
        Nat.mul_le_mul_left _ htl_lt
      rw [Nat.mul_add, Nat.mul_one] at h1
      have h2 : (x.size + 1) * tl.size + 1 <= (x.size + 1) * (Val.pair hd tl).size :=
        Nat.le_trans (Nat.add_le_add_left (Nat.le_add_left 1 x.size) _) h1
      have h3 := Nat.add_le_add_right h2 x.size
      rw [Nat.add_assoc _ 1 x.size, Nat.add_comm 1 x.size, <- Nat.add_assoc] at h3
      exact h3
    have hx : x.size <= 1 * X := lift_X prog (by rw [Nat.one_mul]; exact Nat.le_add_left _ _)
    have hxss : (Val.pair hd tl).size <= 1 * X := lift_X prog (by
      rw [Nat.one_mul]; exact Nat.le_trans (by
        have h := Nat.mul_le_mul_right (Val.pair hd tl).size (Nat.le_add_left 1 x.size)
        rw [Nat.one_mul] at h; exact h) (Nat.le_add_right _ _))
    have hhd : hd.size <= 1 * X := Nat.le_trans (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_succ _)) hxss
    have htl : tl.size <= 1 * X := Nat.le_trans (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_succ _)) hxss
    have hp0 : (Val.pair x (.pair hd tl)).size <= 3 * X := pair_size_le_X hx hxss hX
    have he0 : envSize [.pair x (.pair hd tl)] <= 3 * X := envSize_single_le hp0
    have he1 : envSize [x, .pair hd tl, .pair x (.pair hd tl)] <= 5 * X := envSize_cons_le hx (envSize_cons_le hxss he0)
    have he2 : envSize [hd, tl, x, .pair hd tl, .pair x (.pair hd tl)] <= 7 * X :=
      envSize_cons_le hhd (envSize_cons_le htl he1)
    have harg : (Val.pair x tl).size <= 3 * X := pair_size_le_X hx htl hX
    have hc := FRuns.callX hlib.h17 (FRuns.pairX (FRuns.varX 1 rfl he2) (FRuns.varX 2 rfl he2) hX) ih harg hR
    refine (FRuns.matchPairX (FRuns.varX 0 rfl he0) (FRuns.matchPairX (FRuns.varX 1 rfl he1)
      (FRuns.pairX hc (FRuns.pairX (FRuns.varX 0 rfl he2) (FRuns.varX 2 rfl he2) hX) hX) hxss) hp0).mono ?_
    simp only [Nat.zero_add, Nat.add_zero]
    exact close_step1 hstep hS (Nat.le_refl 1) (Nat.le_refl _) (by decide)

/-- Correctness and cubic cost bound for `bodyEnumRange` (`prog[18]`). -/
theorem enumRange_runs {prog : List FExpr} (hlib : HasStdLib prog) (sub : Val) :
    forall rem cur : Nat,
      FRuns prog [.pair (encNat cur) (.pair (encNat rem) sub)] bodyEnumRange (valEnumRange sub cur rem)
        (16000 * retScale prog * ((rem + 1) * ((2 * (cur + rem) + 2) * sub.size) + cur + rem + 2) ^ 3) := by
  let P := retScale prog; have hP : 1 <= P := one_le_retScale prog
  intro rem
  induction rem with
  | zero =>
    intro cur
    let S := (0 + 1) * ((2 * (cur + 0) + 2) * sub.size) + cur + 0 + 2; let X := P * S
    have hS : 1 <= S := Nat.succ_le_succ (Nat.zero_le _); have hX : 1 <= X := Nat.mul_pos hP hS
    have hcur : (encNat cur).size <= 2 * X := lift_X prog (encNat_size_le_two (by
      dsimp only [S]; exact Nat.le_trans (Nat.add_le_add_left (by decide : 1 <= 2) cur)
        (Nat.add_le_add_right (Nat.le_add_left cur _) 2)))
    have hrem : (encNat 0).size <= 1 * X := by rw [Nat.one_mul]; exact hX
    have hsub : sub.size <= 1 * X := lift_X prog (by
      rw [Nat.one_mul]; dsimp only [S]
      have h1 : sub.size <= (2 * (cur + 0) + 2) * sub.size := by
        have h := Nat.mul_le_mul_right sub.size (by decide : 1 <= 2)
        rw [Nat.one_mul] at h
        exact Nat.le_trans h (Nat.mul_le_mul_right sub.size (Nat.le_add_left 2 _))
      rw [Nat.one_mul]
      exact Nat.le_trans h1 (Nat.le_trans (Nat.le_add_right _ _)
        (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))))
    have hrs : (Val.pair (encNat 0) sub).size <= 3 * X := pair_size_le_X hrem hsub hX
    have hp0 : (Val.pair (encNat cur) (.pair (encNat 0) sub)).size <= 6 * X := pair_size_le_X hcur hrs hX
    have he0 : envSize [.pair (encNat cur) (.pair (encNat 0) sub)] <= 6 * X := envSize_single_le hp0
    have he1 : envSize [encNat cur, .pair (encNat 0) sub, .pair (encNat cur) (.pair (encNat 0) sub)] <= 11 * X :=
      envSize_cons_le hcur (envSize_cons_le hrs he0)
    have he2 : envSize [encNat 0, sub, encNat cur, .pair (encNat 0) sub,
        .pair (encNat cur) (.pair (encNat 0) sub)] <= 13 * X := envSize_cons_le hrem (envSize_cons_le hsub he1)
    exact (FRuns.matchPairX (FRuns.varX 0 rfl he0) (FRuns.matchPairX (FRuns.varX 1 rfl he1)
      (FRuns.matchNilX (FRuns.varX 0 rfl he2) (FRuns.nilX hX) hX) hrs) hp0).mono
      (close_base (d := 3) (by decide) hS (by decide))
  | succ r ih =>
    intro cur
    let B := (2 * (cur + (r + 1)) + 2) * sub.size
    let S := (r + 1 + 1) * B + cur + (r + 1) + 2
    let S' := (r + 1) * ((2 * ((cur + 1) + r) + 2) * sub.size) + (cur + 1) + r + 2
    let X := P * S
    have hsum : cur + 1 + r = cur + (r + 1) := by rw [Nat.add_assoc, Nat.add_comm 1 r]
    have hS : 1 <= S := Nat.succ_le_succ (Nat.zero_le _); have hX : 1 <= X := Nat.mul_pos hP hS
    have hR : progRetTags prog <= X := Nat.le_trans (progRetTags_le_retScale prog) (const_le_mul_of_pos hS)
    have hB_pos : 1 <= B := Nat.mul_pos (Nat.succ_le_succ (Nat.zero_le _)) sub.size_pos
    have hstep : S' + 1 <= S := by
      have hS'_eq : S' = (r + 1) * B + cur + (r + 1) + 2 := by
        dsimp only [S', B]; rw [hsum]
        rw [Nat.add_assoc ((r + 1) * B) (cur + 1) r, hsum, <- Nat.add_assoc ((r + 1) * B) cur (r + 1)]
      have hS_eq : S = (r + 1) * B + cur + (r + 1) + 2 + B := by
        dsimp only [S]; rw [Nat.succ_mul (r + 1) B]
        rw [Nat.add_assoc ((r + 1) * B) B cur, Nat.add_comm B cur, <- Nat.add_assoc ((r + 1) * B) cur B,
          Nat.add_assoc ((r + 1) * B + cur) B (r + 1), Nat.add_comm B (r + 1),
          <- Nat.add_assoc ((r + 1) * B + cur) (r + 1) B,
          Nat.add_assoc ((r + 1) * B + cur + (r + 1)) B 2, Nat.add_comm B 2,
          <- Nat.add_assoc ((r + 1) * B + cur + (r + 1)) 2 B]
      rw [hS'_eq, hS_eq]; exact Nat.add_le_add_left hB_pos _
    have hcur : (encNat cur).size <= 2 * X := lift_X prog (encNat_size_le_two (by
      dsimp only [S]; exact Nat.le_trans (Nat.add_le_add_left (by decide : 1 <= 2) cur)
        (Nat.add_le_add_right (Nat.le_trans (Nat.le_add_left cur _) (Nat.le_add_right _ _)) 2)))
    have hcur1 : (encNat (cur + 1)).size <= 2 * X := lift_X prog (encNat_size_le_two (by
      dsimp only [S]
      have h1 : cur + 1 + 1 <= cur + (r + 1) + 2 :=
        Nat.add_le_add (Nat.add_le_add_left (Nat.succ_le_succ (Nat.zero_le r)) cur) (by decide : 1 <= 2)
      rw [Nat.add_assoc ((r + 1 + 1) * B) cur (r + 1)]
      exact Nat.le_trans h1 (Nat.add_le_add_right (Nat.le_add_left _ _) 2)))
    have hrem : (encNat (r + 1)).size <= 2 * X := lift_X prog (encNat_size_le_two (by
      dsimp only [S]; exact Nat.le_trans (Nat.add_le_add_left (by decide : 1 <= 2) _)
        (Nat.add_le_add_right (Nat.le_add_left _ _) 2)))
    have hr : (encNat r).size <= 2 * X := Nat.le_trans (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_succ _)) hrem
    have hsub : sub.size <= 1 * X := lift_X prog (by
      rw [Nat.one_mul]; dsimp only [S, B]
      have h1 : 1 <= 2 * (cur + (r + 1)) + 2 := Nat.succ_le_succ (Nat.zero_le _)
      have h2 : 1 <= r + 1 + 1 := Nat.succ_le_succ (Nat.zero_le _)
      have ha : sub.size <= (2 * (cur + (r + 1)) + 2) * sub.size := by
        have h := Nat.mul_le_mul_right sub.size h1; rw [Nat.one_mul] at h; exact h
      have hb : (2 * (cur + (r + 1)) + 2) * sub.size <=
          (r + 1 + 1) * ((2 * (cur + (r + 1)) + 2) * sub.size) := by
        have h := Nat.mul_le_mul_right ((2 * (cur + (r + 1)) + 2) * sub.size) h2; rw [Nat.one_mul] at h; exact h
      exact Nat.le_trans ha (Nat.le_trans hb (Nat.le_trans (Nat.le_add_right _ _)
        (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))))
    have hnil : Val.nil.size <= 1 * X := by rw [Nat.one_mul]; exact hX
    have hrs : (Val.pair (encNat (r + 1)) sub).size <= 4 * X := pair_size_le_X hrem hsub hX
    have hp0 : (Val.pair (encNat cur) (.pair (encNat (r + 1)) sub)).size <= 7 * X := pair_size_le_X hcur hrs hX
    have he0 : envSize [.pair (encNat cur) (.pair (encNat (r + 1)) sub)] <= 7 * X := envSize_single_le hp0
    have he1 : envSize [encNat cur, .pair (encNat (r + 1)) sub,
        .pair (encNat cur) (.pair (encNat (r + 1)) sub)] <= 13 * X := envSize_cons_le hcur (envSize_cons_le hrs he0)
    have he2 : envSize [encNat (r + 1), sub, encNat cur, .pair (encNat (r + 1)) sub,
        .pair (encNat cur) (.pair (encNat (r + 1)) sub)] <= 16 * X := envSize_cons_le hrem (envSize_cons_le hsub he1)
    have he3 : envSize [.nil, encNat r, encNat (r + 1), sub, encNat cur, .pair (encNat (r + 1)) sub,
        .pair (encNat cur) (.pair (encNat (r + 1)) sub)] <= 19 * X := envSize_cons_le hnil (envSize_cons_le hr he2)
    have hmc_sz : ((encNat cur).size + 1) * sub.size + (encNat cur).size <= S := by
      rw [encNat_size]
      have h1 : (2 * cur + 2) * sub.size <= B := Nat.mul_le_mul_right sub.size
        (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (Nat.le_add_right cur (r + 1))) 2)
      have h2 : 2 * cur + 1 <= B + cur + (r + 1) + 2 := by
        have h2c : 2 * cur <= B := Nat.le_trans (Nat.le_add_right (2 * cur) 2)
          (Nat.le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (Nat.le_add_right cur (r + 1))) 2)
            (const_le_mul_of_pos sub.size_pos))
        exact Nat.add_le_add
          (Nat.le_trans h2c (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))) (by decide : 1 <= 2)
      have h3 : B + B <= (r + 1 + 1) * B := by
        rw [<- Nat.two_mul]; exact Nat.mul_le_mul_right B (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le r)))
      dsimp only [S]
      have h4 : (2 * cur + 1 + 1) * sub.size + (2 * cur + 1) <= B + (B + cur + (r + 1) + 2) :=
        Nat.add_le_add h1 h2
      have heq : B + (B + cur + (r + 1) + 2) = (B + B) + cur + (r + 1) + 2 := by simp only [Nat.add_assoc]
      rw [heq] at h4
      exact Nat.le_trans h4 (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right h3 cur) (r + 1)) 2)
    have hmc_v : (valMapCons (encNat cur) sub).size <= 1 * X := lift_X prog (by
      rw [Nat.one_mul]; exact Nat.le_trans (valMapCons_size_le _ _) (Nat.le_trans (Nat.le_add_right _ _) hmc_sz))
    have hrec_v : (valEnumRange sub (cur + 1) r).size <= 1 * X := lift_X prog (by
      rw [Nat.one_mul]
      have h1 := valEnumRange_size_le sub r (cur + 1); rw [hsum] at h1
      dsimp only [S, B]
      have h2 : r * B <= (r + 1 + 1) * B := Nat.mul_le_mul_right B (Nat.le_trans (Nat.le_succ r) (Nat.le_succ _))
      exact Nat.le_trans h1 (Nat.add_le_add
        (Nat.le_trans h2 (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))) (by decide : 1 <= 2)))
    have hmc_val_le : (valMapCons (encNat cur) sub).size <= B := by
      refine Nat.le_trans (valMapCons_size_le _ _) (Nat.mul_le_mul_right sub.size ?_)
      rw [encNat_size]; exact Nat.add_le_add_right (Nat.mul_le_mul_left 2 (Nat.le_add_right cur (r + 1))) 2
    have hrec_val_le : (valEnumRange sub (cur + 1) r).size <= r * B + 1 := by
      have h1 := valEnumRange_size_le sub r (cur + 1); rw [hsum] at h1; exact h1
    have happ_sz : (valMapCons (encNat cur) sub).size + (valEnumRange sub (cur + 1) r).size <= S := by
      have h1 := Nat.add_le_add hmc_val_le hrec_val_le
      have h2 : B + (r * B + 1) <= (r + 1 + 1) * B + 1 := by
        rw [<- Nat.add_assoc, Nat.add_comm B (r * B), <- Nat.succ_mul]
        exact Nat.add_le_add_right (Nat.mul_le_mul_right B (Nat.le_succ (r + 1))) 1
      dsimp only [S]
      exact Nat.le_trans h1 (Nat.le_trans h2 (Nat.add_le_add
        (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)) (by decide : 1 <= 2)))
    have hargMC : (Val.pair (encNat cur) sub).size <= 4 * X := pair_size_le_X hcur hsub hX
    have hargRec : (Val.pair (encNat (cur + 1)) (.pair (encNat r) sub)).size <= 7 * X :=
      pair_size_le_X hcur1 (pair_size_le_X hr hsub hX) hX
    have hargApp : (Val.pair (valMapCons (encNat cur) sub) (valEnumRange sub (cur + 1) r)).size <= 3 * X :=
      pair_size_le_X hmc_v hrec_v hX
    have hcMC := FRuns.callX hlib.h17 (FRuns.pairX (FRuns.varX 3 rfl he3) (FRuns.varX 4 rfl he3) hX)
      (mapCons_runs hlib (encNat cur) sub) hargMC hR
    have hcRec := FRuns.callX hlib.h18
      (FRuns.pairX (FRuns.pairX (FRuns.varX 3 rfl he3) (FRuns.varX 1 rfl he3) hX)
        (FRuns.fSuccX (FRuns.varX 4 rfl he3) hX) hX)
      (ih (cur + 1)) hargRec hR
    have hcApp := FRuns.callX hlib.h2 (FRuns.pairX hcRec hcMC hX)
      (listAppend_runs hlib (valMapCons (encNat cur) sub) (valEnumRange sub (cur + 1) r)) hargApp hR
    unfold valEnumRange
    refine (FRuns.matchPairX (FRuns.varX 0 rfl he0) (FRuns.matchPairX (FRuns.varX 1 rfl he1)
      (FRuns.matchPairX (FRuns.varX 0 rfl he2) hcApp hrem) hrs) hp0).mono ?_
    simp only [Nat.zero_add, Nat.add_zero]
    have h2sub : 2000 * P * (((encNat cur).size + 1) * sub.size + (encNat cur).size) ^ 2 +
        2000 * P * ((valMapCons (encNat cur) sub).size + (valEnumRange sub (cur + 1) r).size) ^ 2 <=
        4000 * P * S ^ 2 := by
      have ha := Nat.mul_le_mul_left (2000 * P) (Nat.pow_le_pow_left hmc_sz 2)
      have hb := Nat.mul_le_mul_left (2000 * P) (Nat.pow_le_pow_left happ_sz 2)
      refine Nat.le_trans (Nat.add_le_add ha hb) ?_
      rw [<- Nat.add_mul, <- Nat.add_mul]; exact Nat.le_refl _
    rw [Nat.add_assoc (16000 * P * S' ^ 3)]
    exact close_step2 hstep hS (by decide) (Nat.le_refl _) h2sub (by decide)

/-- Length bound on `enumNatList bounds` when every bound is at most `U`. -/
theorem enumNatList_length_le_pow (U : Nat) :
    forall bounds : List Nat,
      (forall b, Membership.mem bounds b -> b <= U) ->
      (enumNatList bounds).length <= U ^ bounds.length
  | [], _ => Nat.le_refl 1
  | c :: cs, hall => by
    simp only [enumNatList, List.length_flatMap, List.length_map, List.length_cons, Nat.pow_succ]
    have hsum : forall (n m : Nat), ((List.range n).map (fun _ => m)).sum = n * m := by
      intro n m; induction n with
      | zero => simp
      | succ k ih => rw [List.range_succ, List.map_append, List.sum_append, ih]; simp [Nat.succ_mul]
    rw [hsum, Nat.mul_comm (U ^ cs.length) U]
    exact Nat.mul_le_mul (hall c (List.mem_cons_self ..))
      (enumNatList_length_le_pow U cs (fun b hb => hall b (List.mem_cons_of_mem c hb)))

/-- Size bound on `encList (encList encNat) (enumNatList bounds)` under uniform bound `U`. -/
theorem enumNatList_val_size_le (U : Nat) :
    forall bounds : List Nat,
      (forall b, Membership.mem bounds b -> b <= U) ->
      (encList (encList encNat) (enumNatList bounds)).size <=
        U ^ bounds.length * (bounds.length * (2 * U + 2) + 2) + 1 := by
  intro bounds hall
  have helem : forall xs, Membership.mem (enumNatList bounds) xs ->
      (encList encNat xs).size <= bounds.length * (2 * U + 2) + 1 := by
    intro xs hxs
    match (mem_enumNatList_iff bounds xs).mp hxs with
    | Exists.intro hlen hok =>
      rw [<- hlen]
      refine encList_size_le encNat (2 * U + 1) xs (fun x hx => ?_)
      match List.getElem_of_mem hx with
      | Exists.intro i (Exists.intro hi heq) =>
        have hi' : i < bounds.length := by rw [<- hlen]; exact hi
        have hlt := hok i hi'; rw [heq] at hlt
        have hle : x <= U := Nat.le_trans (Nat.le_of_lt hlt) (hall _ (List.getElem_mem hi'))
        rw [encNat_size]; exact Nat.add_le_add_right (Nat.mul_le_mul_left 2 hle) 1
  have h1 := encList_size_le (encList encNat) (bounds.length * (2 * U + 2) + 1) (enumNatList bounds) helem
  exact Nat.le_trans h1 (Nat.add_le_add_right (Nat.mul_le_mul_right _ (enumNatList_length_le_pow U bounds hall)) 1)

/-- Correctness and polynomial cost bound for `bodyEnumNatList` (`prog[19]`). -/
theorem enumNatList_runs {prog : List FExpr} (hlib : HasStdLib prog) (U : Nat) (hU : 1 <= U) :
    forall bounds : List Nat,
      (forall b, Membership.mem bounds b -> b <= U) ->
      let Q := U ^ bounds.length
      let S := (U + 1) * ((2 * U + 2) * (Q * (bounds.length * (2 * U + 2) + 2) + 1)) + U + 2
      FRuns prog [encList encNat bounds] bodyEnumNatList (encList (encList encNat) (enumNatList bounds))
        (20000 * retScale prog * (bounds.length + 1) * S ^ 3) := by
  let P := retScale prog; have hP : 1 <= P := one_le_retScale prog
  intro bounds
  induction bounds with
  | nil =>
    intro _ Q S
    have hS : 1 <= S := Nat.succ_le_succ (Nat.zero_le _); have hX : 1 <= P * S := Nat.mul_pos hP hS
    have he0 : envSize [.nil] <= 1 * (P * S) := envSize_single_le (by rw [Nat.one_mul]; exact hX)
    refine (FRuns.matchNilX (FRuns.varX 0 rfl he0) (FRuns.pairX (FRuns.nilX hX) (FRuns.nilX hX) hX) hX).mono ?_
    change 0 + (20 * 1 + (1 + 1 + 1) + 1) * (P * S) <= 20000 * P * (0 + 1) * S ^ 3
    rw [Nat.zero_add, Nat.zero_add, Nat.mul_one, Nat.mul_one]
    exact lin_to_poly (K := 20000) (d := 3) (by decide) hS (by decide)
  | cons c cs ih =>
    intro hall Q S
    have hcU : c <= U := hall c (List.mem_cons_self ..)
    have hcs_all : forall b, Membership.mem cs b -> b <= U := fun b hb => hall b (List.mem_cons_of_mem c hb)
    have hS : 1 <= S := Nat.succ_le_succ (Nat.zero_le _); let X := P * S; have hX : 1 <= X := Nat.mul_pos hP hS
    have hR : progRetTags prog <= X := Nat.le_trans (progRetTags_le_retScale prog) (const_le_mul_of_pos hS)
    let Q' := U ^ cs.length
    have hQ'Q : Q' <= Q := Nat.pow_le_pow_right hU (Nat.le_succ cs.length)
    let S' := (U + 1) * ((2 * U + 2) * (Q' * (cs.length * (2 * U + 2) + 2) + 1)) + U + 2
    have hS'S : S' <= S := by
      dsimp only [S', S]
      refine Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left (U + 1)
        (Nat.mul_le_mul_left (2 * U + 2) (Nat.add_le_add_right (Nat.mul_le_mul hQ'Q
          (Nat.add_le_add_right (Nat.mul_le_mul_right (2 * U + 2) (Nat.le_succ cs.length)) 2)) 1))) U) 2
    let sub := encList (encList encNat) (enumNatList cs)
    have hsub_le : sub.size <= Q' * (cs.length * (2 * U + 2) + 2) + 1 := enumNatList_val_size_le U cs hcs_all
    have hsub_leS : sub.size <= Q * ((c :: cs).length * (2 * U + 2) + 2) + 1 :=
      Nat.le_trans hsub_le (Nat.add_le_add_right (Nat.mul_le_mul hQ'Q
        (Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.le_succ cs.length)) 2)) 1)
    have h2u : 1 <= 2 * U + 2 := Nat.succ_le_succ (Nat.zero_le _)
    have hu1 : 1 <= U + 1 := Nat.succ_le_succ (Nat.zero_le _)
    have hsub_X : sub.size <= 1 * X := lift_X prog (by
      rw [Nat.one_mul]; dsimp only [S]
      have h1 : Q * ((c :: cs).length * (2 * U + 2) + 2) + 1 <=
          (2 * U + 2) * (Q * ((c :: cs).length * (2 * U + 2) + 2) + 1) := by
        have h := Nat.mul_le_mul_right (Q * ((c :: cs).length * (2 * U + 2) + 2) + 1) h2u
        rw [Nat.one_mul] at h; exact h
      have h2 : (2 * U + 2) * (Q * ((c :: cs).length * (2 * U + 2) + 2) + 1) <=
          (U + 1) * ((2 * U + 2) * (Q * ((c :: cs).length * (2 * U + 2) + 2) + 1)) := by
        have h := Nat.mul_le_mul_right ((2 * U + 2) * (Q * ((c :: cs).length * (2 * U + 2) + 2) + 1)) hu1
        rw [Nat.one_mul] at h; exact h
      exact Nat.le_trans hsub_leS (Nat.le_trans h1 (Nat.le_trans h2
        (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))))
    have hcs_sz : (encList encNat cs).size <= S := by
      have h1 := encList_size_le encNat (2 * U + 1) cs (fun b hb => by
        rw [encNat_size]; exact Nat.add_le_add_right (Nat.mul_le_mul_left 2 (hcs_all b hb)) 1)
      have hQ1 : 1 <= Q := Nat.pow_pos hU
      have h2a : cs.length * (2 * U + 2) <= (c :: cs).length * (2 * U + 2) + 2 :=
        Nat.le_trans (Nat.mul_le_mul_right (2 * U + 2) (Nat.le_succ cs.length)) (Nat.le_add_right _ 2)
      have h2b : (c :: cs).length * (2 * U + 2) + 2 <= Q * ((c :: cs).length * (2 * U + 2) + 2) := by
        have h := Nat.mul_le_mul_right ((c :: cs).length * (2 * U + 2) + 2) hQ1; rw [Nat.one_mul] at h; exact h
      have h2 : cs.length * (2 * U + 2) + 1 <= Q * ((c :: cs).length * (2 * U + 2) + 2) + 1 :=
        Nat.add_le_add_right (Nat.le_trans h2a h2b) 1
      have h3 : Q * ((c :: cs).length * (2 * U + 2) + 2) + 1 <= S := by
        dsimp only [S]
        have ha := Nat.mul_le_mul_right (Q * ((c :: cs).length * (2 * U + 2) + 2) + 1) h2u
        rw [Nat.one_mul] at ha
        have hb := Nat.mul_le_mul_right ((2 * U + 2) * (Q * ((c :: cs).length * (2 * U + 2) + 2) + 1)) hu1
        rw [Nat.one_mul] at hb
        exact Nat.le_trans ha (Nat.le_trans hb (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))
      exact Nat.le_trans h1 (Nat.le_trans h2 h3)
    have hc_X : (encNat c).size <= 2 * X := lift_X prog (encNat_size_le_two (by
      dsimp only [S]; exact Nat.le_trans (Nat.add_le_add hcU (by decide : 1 <= 2))
        (Nat.add_le_add_right (Nat.le_add_left U _) 2)))
    have hcs_X : (encList encNat cs).size <= 1 * X := lift_X prog (by rw [Nat.one_mul]; exact hcs_sz)
    have hccs_X : (Val.pair (encNat c) (encList encNat cs)).size <= 4 * X := pair_size_le_X hc_X hcs_X hX
    have he0 : envSize [encList encNat (c :: cs)] <= 4 * X := envSize_single_le hccs_X
    have he1 : envSize [encNat c, encList encNat cs, encList encNat (c :: cs)] <= 7 * X :=
      envSize_cons_le hc_X (envSize_cons_le hcs_X he0)
    have hnil : Val.nil.size <= 1 * X := by rw [Nat.one_mul]; exact hX
    have hargER : (Val.pair .nil (.pair (encNat c) sub)).size <= 6 * X :=
      pair_size_le_X hnil (pair_size_le_X hc_X hsub_X hX) hX
    have hcRec := FRuns.callX hlib.h19 (FRuns.varX 1 rfl he1) (ih hcs_all) hcs_X hR
    have hcER := FRuns.callX hlib.h18
      (FRuns.pairX (FRuns.pairX hcRec (FRuns.varX 0 rfl he1) hX) (FRuns.nilX hX) hX)
      (enumRange_runs hlib sub c 0) hargER hR
    have heq_res : valEnumRange sub 0 c = encList (encList encNat) (enumNatList (c :: cs)) := by
      dsimp only [sub]; rw [valEnumRange_encList]
      simp only [Nat.zero_add, enumNatList]
    rw [<- heq_res]
    refine (FRuns.matchPairX (FRuns.varX 0 rfl he0) hcER hccs_X).mono ?_
    simp only [Nat.zero_add, Nat.add_zero]
    have hRecB : 20000 * P * (cs.length + 1) * S' ^ 3 <= 20000 * P * (cs.length + 1) * S ^ 3 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hS'S 3)
    have hER_S : (c + 1) * ((2 * c + 2) * sub.size) + c + 2 <= S := by
      dsimp only [S]
      exact Nat.add_le_add_right (Nat.add_le_add (Nat.mul_le_mul (Nat.succ_le_succ hcU)
        (Nat.mul_le_mul (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hcU) 2) hsub_leS)) hcU) 2
    have hERB : 16000 * P * ((c + 1) * ((2 * c + 2) * sub.size) + c + 2) ^ 3 <= 16000 * P * S ^ 3 :=
      Nat.mul_le_mul_left (16000 * P) (Nat.pow_le_pow_left hER_S 3)
    have htot : 20000 * P * (cs.length + 1) * S ^ 3 + 16000 * P * S ^ 3 + 4000 * P * S ^ 3 =
        20000 * P * ((c :: cs).length + 1) * S ^ 3 := by
      have h20k : 16000 + 4000 = 20000 := by decide
      rw [Nat.add_assoc (20000 * P * (cs.length + 1) * S ^ 3), <- Nat.add_mul (16000 * P) (4000 * P),
        <- Nat.add_mul 16000 4000 P, h20k, <- Nat.add_mul (20000 * P * (cs.length + 1)) (20000 * P)]
      have h1 : 20000 * P * (cs.length + 1) + 20000 * P = 20000 * P * ((cs.length + 1) + 1) := by
        conv => rhs; rw [Nat.mul_add, Nat.mul_one]
      rw [h1]; rfl
    exact Nat.le_trans (Nat.add_le_add (Nat.add_le_add hRecB hERB)
      (lin_to_poly (K := 4000) (d := 3) (by decide) hS (by decide))) (Nat.le_of_eq htot)

end PNP.KopS17
