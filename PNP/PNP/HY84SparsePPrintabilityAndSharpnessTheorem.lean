/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PNP.HY84SparseNPAndEEquivCore

/-!
# `P`-Printability of Sparse Sets in `P`, Unambiguous Exponential Collapse, `P`-Isomorphism, and Sharpness

This module completes the Hartmanis–Yesha (1984) density-complexity theory over the concrete
clocked word machine `WProg`, establishing:

1. **Upward Padding (`hy84_E_eq_NE_implies_EXP_eq_NEXP`):** Polynomial-length padding lifts
   `E = NE` upward to `EXP = NEXP`.
2. **Flagship Theorem 2 — `P`-Printability of Sparse Sets in `P` vs `UP`/`UE`/`E = NE`:**
   - Corollaries `hy84_E_eq_NE_implies_sparseP_pPrintable` and
     `hy84_P_eq_NP_implies_sparseP_pPrintable`.
   - Concrete unambiguous classes `InUNTimeWithWitness`, `InUP`, `InUE` and exact padding
     `inUE_iff_toTally_inUP`.
   - Exact three-way equivalence `hy84_oneSparse_P_pPrintable_iff_E_eq_UE`:
     `E = UE ↔ TALLY ∩ UP ⊆ P ↔ (∀ S, IsOneSparse S → InP S → IsPPrintable S)`.
3. **`P`-Rankable Closure, `P`-Printable Closure, and `P`-Isomorphism to Tally Sets:**
   - Exact universal rank `rankOf_univ`, complement closure `isPRankable_compl`,
     `isPRankable_implies_inP`, `isPPrintable_inter_inP`, `isPPrintable_union`, and
     exact `P`-isomorphism `isPPrintable_implies_pIsomorphic_tally`.
4. **Four Unconditional Separations & Sharpness / `decide` Witnesses:**
   - `{0,1}^* ∈ P ∩ IsPRankable` yet `¬ IsSparse` and `¬ IsPPrintable`;
   - Concrete `simProg` diagonalization constructing a `1`-sparse tally language
     `diagTally ∈ InE \ InP` (hence `¬ IsPPrintable` and `¬ IsPRankable`);
   - Concrete `n = 2` non-unique-census sharpness counterexample proving that `c < censusEq S n`
     renders `tallyBitLang` ambiguous;
   - Concrete `n = 3` executable `decide` witnesses verifying `censusEq`, `tallyCountLang`,
     `tallyBitLang`, `reconstructSliceExec`, and `rankOf`.

## Literature Attribution
Juris Hartmanis & Yaacov Yesha (1984), *"Computation times of NP sets of different densities"*,
*Theoretical Computer Science* **34**(1–2):17–32, `doi:10.1016/0304-3975(84)90111-7`.
-/

namespace PNP.HY84

/-! ## Section 1. Upward Padding Translation (`E = NE → EXP = NEXP`) -/

/-- `WProg` computing `tally (2 ^ m)` from `tally m` by repeated doubling. -/
def progPow2Of : WProg :=
  .loopBits (.var 0) (.const [true]) (.binary .appendW (.var 1) (.var 1))

/-- Evaluation of `progPow2Of` on `tally m`: outputs `tally (2 ^ m)` in `O(2 ^ m)` steps. -/
theorem evalTo_progPow2Of (m : Nat) :
    ∃ u ≤ 9 * 2 ^ m + 10, EvalTo progPow2Of [tally m] (tally (2 ^ m)) u := by
  have hloop : ∀ (k a : Nat), 1 ≤ a →
      ∃ u ≤ 8 * a * (2 ^ k - 1),
        EvalLoopTo (tally k) (.binary .appendW (.var 1) (.var 1)) [tally m]
          (tally a) (tally (a * 2 ^ k)) u := by
    intro k
    induction k with
    | zero =>
      intro a _
      refine ⟨0, by simp, ?_⟩
      have h0 : tally 0 = [] := rfl
      rw [h0, pow_zero, Nat.mul_one]
      exact evalLoopTo_nil _ _ _
    | succ k ih =>
      intro a ha
      have hstep : EvalTo (.binary .appendW (.var 1) (.var 1)) ([true] :: tally a :: [tally m])
          (tally (2 * a)) (1 + 1 + (a + a + 1)) := by
        have happ : tally a ++ tally a = tally (2 * a) := by
          simp only [tally, ← List.replicate_add, show a + a = 2 * a by omega]
        simpa [evalWBinOp, wBinOpCost, happ] using
          evalTo_binary (op := .appendW) (evalTo_var 1 ([true] :: tally a :: [tally m]))
            (evalTo_var 1 ([true] :: tally a :: [tally m]))
      rcases ih (2 * a) (by omega) with ⟨uR, huR, hrest⟩
      have htl : tally (k + 1) = true :: tally k := rfl
      have hmul : a * 2 ^ (k + 1) = 2 * a * 2 ^ k := by rw [pow_succ]; ring
      rw [htl, hmul]
      refine ⟨_, ?_, evalLoopTo_cons hstep hrest⟩
      have hpow_pos : 1 ≤ 2 ^ k := Nat.one_le_pow _ _ (by omega)
      have hpow2 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ]; ring
      have hexp1 : 8 * (2 * a) * (2 ^ k - 1) + 16 * a = 8 * a * (2 * 2 ^ k) := by
        have : 16 * a * (2 ^ k - 1) + 16 * a = 16 * a * 2 ^ k := by
          rw [← Nat.mul_add_one, Nat.sub_add_cancel hpow_pos]
        have h1 : 8 * (2 * a) * (2 ^ k - 1) = 16 * a * (2 ^ k - 1) := by ring
        have h2 : 8 * a * (2 * 2 ^ k) = 16 * a * 2 ^ k := by ring
        omega
      have hexp2 : 8 * a * (2 ^ (k + 1) - 1) + 8 * a = 8 * a * (2 * 2 ^ k) := by
        rw [hpow2, ← Nat.mul_add_one, Nat.sub_add_cancel (by omega)]
      omega
  rcases hloop m 1 le_rfl with ⟨uL, huL, hlp⟩
  have h1 : [true] = tally 1 := rfl
  have hinit : EvalTo (.const [true]) [tally m] (tally 1) 2 := by
    rw [← h1]; exact evalTo_const [true] [tally m]
  have hfull := evalTo_loopBits (evalTo_var 0 [tally m]) hinit hlp
  rw [Nat.one_mul] at hfull
  refine ⟨_, ?_, by simpa [progPow2Of] using hfull⟩
  have hm_le : m ≤ 2 ^ m := le_of_lt Nat.lt_two_pow_self
  have hsub : 2 ^ m - 1 ≤ 2 ^ m := Nat.sub_le _ _
  omega

/-- Polynomial-length padded language `padLang k L`: accepts `pairWord x (tally ((|x| + 1)^k))`
if and only if `L x = true`. -/
def padLang (k : Nat) (L : Lang) : Lang :=
  fun y => decide (y = pairWord (fstWord y) (tally (((fstWord y).length + 1) ^ k))) && L (fstWord y)

/-- Canonical padded inputs `pairWord x (tally ((x.length + 1)^k))` reflect membership in `L`. -/
@[simp] theorem padLang_pairWord (k : Nat) (L : Lang) (x : Word) :
    padLang k L (pairWord x (tally ((x.length + 1) ^ k))) = L x := by
  simp [padLang]

/-- **Upward Padding Translation (`E = NE → EXP = NEXP`):**
If `E = NE`, then every language in `NEXP` is decidable in `EXP`. -/
theorem hy84_E_eq_NE_implies_EXP_eq_NEXP (hENE : ∀ L : Lang, InNE L → InE L) :
    ∀ L : Lang, InNEXP L → InEXP L := by
  intro L hNEXP
  rcases hNEXP with ⟨cw, dw, cs, ds, p, htot, hiff⟩
  set k := max dw ds + 1
  rcases evalTo_progPowUnary k with ⟨Cp1, hCp1⟩
  rcases evalTo_progPolyUnary cw dw with ⟨Cp2, hCp2⟩
  -- Step 1: `padLang k L ∈ InNE`.
  have hPadNE : InNE (padLang k L) := by
    set pPad : WProg :=
      .letE (.unary .fstW (.var 0))
        (.ite (.binary .eqWord (.var 1)
            (.binary .pairW (.var 0)
              (call1 (progPowUnary k) (.unary (.consBit true) (.unary .toUnaryLen (.var 0))))))
          (.ite (call2 progLenLe (.var 2)
              (call1 progPow2Of (call1 (progPolyUnary cw dw) (.unary .toUnaryLen (.var 0)))))
            (call2 p (.var 0) (.var 2))
            (.const [false]))
          (.const [false]))
    set Ctime := cw + cs + Cp1 + Cp2 + k + dw + 20
    have hrun : ∀ (y w : Word), w.length ≤ 2 ^ (cw * (y.length + 1)) →
        ∃ (b : Bool) (u : Nat), u ≤ 2 ^ (Ctime * (y.length + 1)) ∧
          EvalTo pPad [y, w] [b] u ∧
          (b = true ↔
            y = pairWord (fstWord y) (tally (((fstWord y).length + 1) ^ k)) ∧
            w.length ≤ 2 ^ (cw * ((fstWord y).length + 1) ^ dw) ∧
            ∃ up ≤ 2 ^ (cs * ((fstWord y).length + 1) ^ ds),
              EvalTo p [fstWord y, w] [true] up) := by
      intro y w hw
      set x := fstWord y
      have hx_le : x.length ≤ y.length := fstWord_length_le y
      set e1 := [x, y, w]
      have hfst : EvalTo (.unary .fstW (.var 0)) [y, w] x (1 + (y.length + 1)) := by
        simpa [evalWUnOp, wUnOpCost, x] using evalTo_unary (op := .fstW) (evalTo_var 0 [y, w])
      have htoU : EvalTo (.unary .toUnaryLen (.var 0)) e1 (tally x.length) (1 + (x.length + 1)) := by
        simpa [evalWUnOp, wUnOpCost, e1] using evalTo_unary (op := .toUnaryLen) (evalTo_var 0 e1)
      have hinc : EvalTo (.unary (.consBit true) (.unary .toUnaryLen (.var 0))) e1
          (tally (x.length + 1)) (1 + (x.length + 1) + 1) := by
        have htl : true :: tally x.length = tally (x.length + 1) := rfl
        simpa [evalWUnOp, wUnOpCost, htl] using evalTo_unary (op := .consBit true) htoU
      rcases hCp1 (x.length + 1) with ⟨uP1, huP1, heP1⟩
      have hcallP1 := evalTo_call1 hinc heP1
      set expected := pairWord x (tally ((x.length + 1) ^ k))
      have hexp_l : expected.length = 2 * x.length + (x.length + 1) ^ k + 1 := by
        simp [expected, pairWord_length]
      have hmkE := evalTo_binary (op := .pairW) (evalTo_var 0 e1) hcallP1
      have heqE := evalTo_binary (op := .eqWord) (evalTo_var 1 e1) hmkE
      have hpowK_exp : (x.length + 2) ^ (k + 2) ≤ 2 ^ ((k + 2) * (y.length + 1)) := by
        have h1 : x.length + 2 ≤ 2 ^ (y.length + 1) := by
          have : y.length + 1 < 2 ^ (y.length + 1) := Nat.lt_two_pow_self; omega
        calc (x.length + 2) ^ (k + 2) ≤ (2 ^ (y.length + 1)) ^ (k + 2) := Nat.pow_le_pow_left h1 _
          _ = 2 ^ ((y.length + 1) * (k + 2)) := by rw [← pow_mul]
          _ = 2 ^ ((k + 2) * (y.length + 1)) := by rw [mul_comm]
      have hxk_le_pow : (x.length + 1) ^ k ≤ (x.length + 2) ^ (k + 2) :=
        le_trans (Nat.pow_le_pow_left (by omega) k) (Nat.pow_le_pow_right (by omega) (by omega))
      have hCp1_exp : Cp1 * (x.length + 2) ^ (k + 2) ≤ 2 ^ ((Cp1 + k + 2) * (y.length + 1)) := by
        have h1 : Cp1 ≤ 2 ^ (Cp1 * (y.length + 1)) :=
          le_trans (le_of_lt Nat.lt_two_pow_self)
            (Nat.pow_le_pow_right (by omega) (Nat.le_mul_of_pos_right _ (by omega)))
        calc Cp1 * (x.length + 2) ^ (k + 2)
            ≤ 2 ^ (Cp1 * (y.length + 1)) * 2 ^ ((k + 2) * (y.length + 1)) :=
              Nat.mul_le_mul h1 hpowK_exp
          _ = 2 ^ (Cp1 * (y.length + 1) + (k + 2) * (y.length + 1)) := (pow_add _ _ _).symm
          _ = 2 ^ ((Cp1 + k + 2) * (y.length + 1)) := by ring_nf
      have hsub1 : (Cp1 + k + 2) * (y.length + 1) + 10 ≤ Ctime * (y.length + 1) := by
        have : (Cp1 + k + 12) * (y.length + 1) ≤ Ctime * (y.length + 1) :=
          Nat.mul_le_mul_right _ (by simp only [Ctime]; omega)
        have h2 : (Cp1 + k + 12) * (y.length + 1) =
            (Cp1 + k + 2) * (y.length + 1) + 10 * (y.length + 1) := by ring
        omega
      by_cases hy : y = expected
      · have hxk_le_y : (x.length + 1) ^ k ≤ y.length := by
          have := congrArg List.length hy; rw [hexp_l] at this; omega
        have hxdw : (x.length + 1) ^ dw ≤ y.length + 1 :=
          le_trans (Nat.pow_le_pow_right (by omega) (show dw ≤ k by omega)) (by omega)
        have hxds : (x.length + 1) ^ ds ≤ y.length + 1 :=
          le_trans (Nat.pow_le_pow_right (by omega) (show ds ≤ k by omega)) (by omega)
        have hcw_le : cw * (x.length + 1) ^ dw ≤ cw * (y.length + 1) :=
          Nat.mul_le_mul_left cw hxdw
        have hcs_le : cs * (x.length + 1) ^ ds ≤ cs * (y.length + 1) :=
          Nat.mul_le_mul_left cs hxds
        rcases hCp2 x.length with ⟨uP2, huP2, heP2⟩
        have hcallP2 := evalTo_call1 htoU heP2
        rcases evalTo_progPow2Of (cw * (x.length + 1) ^ dw) with ⟨uPow, huPow, hePow⟩
        have hcallPow := evalTo_call1 hcallP2 hePow
        have hlenLe := evalTo_progLenLe_exact w (tally (2 ^ (cw * (x.length + 1) ^ dw)))
        have hcallLen := evalTo_call2 (evalTo_var 2 e1) hcallPow hlenLe
        have hpowDW_exp : (x.length + 1) ^ (dw + 3) ≤ 2 ^ ((dw + 3) * (y.length + 1)) := by
          have h1 : x.length + 1 ≤ 2 ^ (y.length + 1) := by
            have : y.length + 1 < 2 ^ (y.length + 1) := Nat.lt_two_pow_self; omega
          calc (x.length + 1) ^ (dw + 3) ≤ (2 ^ (y.length + 1)) ^ (dw + 3) := Nat.pow_le_pow_left h1 _
            _ = 2 ^ ((y.length + 1) * (dw + 3)) := by rw [← pow_mul]
            _ = 2 ^ ((dw + 3) * (y.length + 1)) := by rw [mul_comm]
        have hCp2_exp : Cp2 * (x.length + 1) ^ (dw + 3) ≤ 2 ^ ((Cp2 + dw + 3) * (y.length + 1)) := by
          have h1 : Cp2 ≤ 2 ^ (Cp2 * (y.length + 1)) :=
            le_trans (le_of_lt Nat.lt_two_pow_self)
              (Nat.pow_le_pow_right (by omega) (Nat.le_mul_of_pos_right _ (by omega)))
          calc Cp2 * (x.length + 1) ^ (dw + 3)
              ≤ 2 ^ (Cp2 * (y.length + 1)) * 2 ^ ((dw + 3) * (y.length + 1)) :=
                Nat.mul_le_mul h1 hpowDW_exp
            _ = 2 ^ (Cp2 * (y.length + 1) + (dw + 3) * (y.length + 1)) := (pow_add _ _ _).symm
            _ = 2 ^ ((Cp2 + dw + 3) * (y.length + 1)) := by ring_nf
        set Bexp := 2 ^ ((cw + cs + Cp1 + Cp2 + k + dw + 5) * (y.length + 1))
        have hB_big : 2 ^ 15 * Bexp ≤ 2 ^ (Ctime * (y.length + 1)) := by
          have h15 : 15 ≤ 15 * (y.length + 1) := Nat.le_mul_of_pos_right 15 (by omega)
          have hsum : 15 + (cw + cs + Cp1 + Cp2 + k + dw + 5) * (y.length + 1) ≤
              Ctime * (y.length + 1) := by
            have : (cw + cs + Cp1 + Cp2 + k + dw + 5) * (y.length + 1) + 15 * (y.length + 1) =
                Ctime * (y.length + 1) := by simp only [Ctime]; ring
            omega
          calc 2 ^ 15 * Bexp = 2 ^ (15 + (cw + cs + Cp1 + Cp2 + k + dw + 5) * (y.length + 1)) :=
                (pow_add _ _ _).symm
            _ ≤ 2 ^ (Ctime * (y.length + 1)) := Nat.pow_le_pow_right (by omega) hsum
        have h215 : (2 ^ 15 : Nat) = 32768 := by decide
        have hcw_B : 2 ^ (cw * (y.length + 1)) ≤ Bexp :=
          Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_right _ (by omega))
        have hcs_B : 2 ^ (cs * (y.length + 1)) ≤ Bexp :=
          Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_right _ (by omega))
        have hCp1_B : 2 ^ ((Cp1 + k + 2) * (y.length + 1)) ≤ Bexp :=
          Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_right _ (by omega))
        have hCp2_B : 2 ^ ((Cp2 + dw + 3) * (y.length + 1)) ≤ Bexp :=
          Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_right _ (by omega))
        have h1_B : 1 ≤ Bexp := Nat.one_le_pow _ _ (by omega)
        have hy_B : y.length + 1 ≤ Bexp :=
          le_trans (le_of_lt Nat.lt_two_pow_self)
            (Nat.pow_le_pow_right (by omega) (Nat.le_mul_of_pos_left _ (by omega)))
        have hcwX_B : 2 ^ (cw * (x.length + 1) ^ dw) ≤ Bexp :=
          le_trans (Nat.pow_le_pow_right (by omega) hcw_le) hcw_B
        have hpowK_B : (x.length + 2) ^ (k + 2) ≤ Bexp :=
          le_trans hpowK_exp
            (Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_right _ (by omega)))
        have huP1_B : uP1 ≤ Bexp := le_trans (le_trans huP1 hCp1_exp) hCp1_B
        have huP2_B : uP2 ≤ Bexp := le_trans (le_trans huP2 hCp2_exp) hCp2_B
        by_cases hwx : w.length ≤ 2 ^ (cw * (x.length + 1) ^ dw)
        · rcases htot x w hwx with ⟨b, uS, huS, heS⟩
          have hcallS := evalTo_call2 (evalTo_var 0 e1) (evalTo_var 2 e1) heS
          have hi2 := evalTo_ite_true (f := .const [false]) hcallLen
            (by simp [tally_length, hwx]) hcallS
          have hi1 := evalTo_ite_true (f := .const [false]) heqE
            (by simp [evalWBinOp, e1, expected, hy]) hi2
          have hfull := evalTo_letE hfst hi1
          have huS_B : uS ≤ Bexp :=
            le_trans huS (le_trans (Nat.pow_le_pow_right (by omega) hcs_le) hcs_B)
          refine ⟨b, _, ?_, by simpa [pPad] using hfull, ?_⟩
          · simp only [evalWBinOp, wBinOpCost, e1, pairWord_length, tally_length,
              List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
            have hmaxY : max y.length (2 * x.length + (x.length + 1) ^ k + 1) ≤ y.length + 4 * Bexp := by
              omega
            omega
          · constructor
            · intro hb; subst hb
              exact ⟨hy, hwx, uS, huS, heS⟩
            · rintro ⟨_, _, up, _, hep⟩
              have ⟨hval, _⟩ := evalW_deterministic (heS uS le_rfl) (hep up le_rfl)
              injection hval
        · have hi2 := evalTo_ite_false (t := call2 p (.var 0) (.var 2)) hcallLen
            (by simp [tally_length, hwx]) (evalTo_const [false] e1)
          have hi1 := evalTo_ite_true (f := .const [false]) heqE
            (by simp [evalWBinOp, e1, expected, hy]) hi2
          have hfull := evalTo_letE hfst hi1
          refine ⟨false, _, ?_, by simpa [pPad] using hfull, ?_⟩
          · simp only [evalWBinOp, wBinOpCost, e1, pairWord_length, tally_length,
              List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
            have hmaxY : max y.length (2 * x.length + (x.length + 1) ^ k + 1) ≤ y.length + 4 * Bexp := by
              omega
            omega
          · constructor
            · intro h; cases h
            · rintro ⟨_, hwx', _⟩; exact absurd hwx' hwx
      · have hi1 := evalTo_ite_false
          (t := .ite (call2 progLenLe (.var 2)
              (call1 progPow2Of (call1 (progPolyUnary cw dw) (.unary .toUnaryLen (.var 0)))))
            (call2 p (.var 0) (.var 2)) (.const [false]))
          heqE (by simp [evalWBinOp, e1, expected, beq_false_of_ne hy]) (evalTo_const [false] e1)
        have hfull := evalTo_letE hfst hi1
        set Bexp := 2 ^ ((Cp1 + k + 2) * (y.length + 1))
        have hB_big : 2 ^ 10 * Bexp ≤ 2 ^ (Ctime * (y.length + 1)) := by
          calc 2 ^ 10 * Bexp = 2 ^ (10 + (Cp1 + k + 2) * (y.length + 1)) := (pow_add _ _ _).symm
            _ ≤ 2 ^ (Ctime * (y.length + 1)) := Nat.pow_le_pow_right (by omega) (by omega)
        have h210 : (2 ^ 10 : Nat) = 1024 := by decide
        have hy_B : y.length + 1 ≤ Bexp :=
          le_trans (le_of_lt Nat.lt_two_pow_self)
            (Nat.pow_le_pow_right (by omega) (Nat.le_mul_of_pos_left _ (by omega)))
        have hpowK_B : (x.length + 2) ^ (k + 2) ≤ Bexp :=
          le_trans hpowK_exp (Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_right _ (by omega)))
        have huP1_B : uP1 ≤ Bexp := le_trans huP1 hCp1_exp
        have h1_B : 1 ≤ Bexp := Nat.one_le_pow _ _ (by omega)
        refine ⟨false, _, ?_, by simpa [pPad] using hfull, ?_⟩
        · simp only [evalWBinOp, wBinOpCost, e1, pairWord_length, tally_length,
            List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
          have hmaxY : max y.length (2 * x.length + (x.length + 1) ^ k + 1) ≤ y.length + 4 * Bexp := by
            omega
          omega
        · constructor
          · intro h; cases h
          · rintro ⟨hy', _⟩; exact absurd hy' hy
    refine ⟨cw, Ctime, pPad, fun y w hw => ?_, fun y => ?_⟩
    · rcases hrun y w hw with ⟨b, u, hu, he, _⟩
      exact ⟨b, u, hu, he⟩
    · constructor
      · intro hpad
        simp only [padLang, Bool.and_eq_true, decide_eq_true_eq] at hpad
        rcases hpad with ⟨hy, hLx⟩
        rcases (hiff (fstWord y)).mp hLx with ⟨w, hwx, up, hup, hep⟩
        have hxk_le : ((fstWord y).length + 1) ^ k ≤ y.length := by
          have := congrArg List.length hy; simp only [pairWord_length, tally_length] at this; omega
        have hxdw : ((fstWord y).length + 1) ^ dw ≤ y.length + 1 :=
          le_trans (Nat.pow_le_pow_right (by omega) (show dw ≤ k by omega)) (by omega)
        have hwy : w.length ≤ 2 ^ (cw * (y.length + 1)) :=
          le_trans hwx (Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left cw hxdw))
        rcases hrun y w hwy with ⟨b, u, hu, he, hbiff⟩
        have hb : b = true := hbiff.mpr ⟨hy, hwx, up, hup, hep⟩
        subst hb
        exact ⟨w, hwy, u, hu, he⟩
      · rintro ⟨w, hwy, u, _, he⟩
        rcases hrun y w hwy with ⟨b, u', _, he', hbiff⟩
        have ⟨hval, _⟩ := evalW_deterministic (he u le_rfl) (he' u' le_rfl)
        injection hval with hb
        rcases hbiff.mp hb.symm with ⟨hy, hwx, up, hup, hep⟩
        simp only [padLang, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨hy, (hiff (fstWord y)).mpr ⟨w, hwx, up, hup, hep⟩⟩
  -- Step 2: Apply `E = NE` to get `padLang k L ∈ InE`, then compose with padding to get `InEXP L`.
  rcases hENE (padLang k L) hPadNE with ⟨ce, pe, hpe⟩
  refine ⟨5 * ce + Cp1 + k + 20, k + 2,
    call1 pe (.binary .pairW (.var 0)
      (call1 (progPowUnary k) (.unary (.consBit true) (.unary .toUnaryLen (.var 0))))),
    fun x => ?_⟩
  have htoU : EvalTo (.unary .toUnaryLen (.var 0)) [x] (tally x.length) (1 + (x.length + 1)) := by
    simpa [evalWUnOp, wUnOpCost] using evalTo_unary (op := .toUnaryLen) (evalTo_var 0 [x])
  have hinc : EvalTo (.unary (.consBit true) (.unary .toUnaryLen (.var 0))) [x]
      (tally (x.length + 1)) (1 + (x.length + 1) + 1) := by
    have htl : true :: tally x.length = tally (x.length + 1) := rfl
    simpa [evalWUnOp, wUnOpCost, htl] using evalTo_unary (op := .consBit true) htoU
  rcases hCp1 (x.length + 1) with ⟨uP1, huP1, heP1⟩
  have hcallP1 := evalTo_call1 hinc heP1
  set y := pairWord x (tally ((x.length + 1) ^ k))
  have hy_l : y.length = 2 * x.length + (x.length + 1) ^ k + 1 := by simp [y, pairWord_length]
  have hmkY := evalTo_binary (op := .pairW) (evalTo_var 0 [x]) hcallP1
  rcases hpe y with ⟨uE, huE, heE⟩
  have hfull := evalTo_call1 hmkY heE
  simp only [y, padLang_pairWord] at hfull
  refine ⟨_, ?_, hfull⟩
  set M := (x.length + 1) ^ (k + 2)
  have hM1 : 1 ≤ M := Nat.one_le_pow _ _ (by omega)
  have hxk_M : (x.length + 1) ^ k ≤ M := Nat.pow_le_pow_right (by omega) (by omega)
  have hx1_M : x.length + 1 ≤ M := Nat.le_self_pow (by omega) _
  have hy_4M : y.length + 1 ≤ 5 * M := by omega
  have huE_exp : uE ≤ 2 ^ (5 * ce * M) := by
    calc uE ≤ 2 ^ (ce * (y.length + 1)) := huE
      _ ≤ 2 ^ (ce * (5 * M)) := Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left ce hy_4M)
      _ = 2 ^ (5 * ce * M) := by ring_nf
  have hx2_le : x.length + 2 ≤ 2 * (x.length + 1) := by omega
  have huP1_le : uP1 ≤ Cp1 * 2 ^ (k + 2) * M := by
    have h1 : (x.length + 2) ^ (k + 2) ≤ (2 * (x.length + 1)) ^ (k + 2) := Nat.pow_le_pow_left hx2_le _
    have h2 : (2 * (x.length + 1)) ^ (k + 2) = 2 ^ (k + 2) * M := by simp only [M]; rw [Nat.mul_pow]
    calc uP1 ≤ Cp1 * (x.length + 2) ^ (k + 2) := huP1
      _ ≤ Cp1 * (2 ^ (k + 2) * M) := Nat.mul_le_mul_left Cp1 (by omega)
      _ = Cp1 * 2 ^ (k + 2) * M := by ring
  have hCp1_exp : Cp1 * 2 ^ (k + 2) * M ≤ 2 ^ ((Cp1 + k + 4) * M) := by
    have h1 : Cp1 ≤ 2 ^ (Cp1 * M) :=
      le_trans (le_of_lt Nat.lt_two_pow_self)
        (Nat.pow_le_pow_right (by omega) (Nat.le_mul_of_pos_right _ hM1))
    have h2 : 2 ^ (k + 2) ≤ 2 ^ ((k + 2) * M) :=
      Nat.pow_le_pow_right (by omega) (Nat.le_mul_of_pos_right _ hM1)
    have h3 : M ≤ 2 ^ (2 * M) :=
      le_trans (le_of_lt Nat.lt_two_pow_self) (Nat.pow_le_pow_right (by omega) (by omega))
    calc Cp1 * 2 ^ (k + 2) * M
        ≤ (2 ^ (Cp1 * M) * 2 ^ ((k + 2) * M)) * 2 ^ (2 * M) :=
          Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3
      _ = 2 ^ (Cp1 * M + (k + 2) * M + 2 * M) := by rw [← pow_add, ← pow_add]
      _ = 2 ^ ((Cp1 + k + 4) * M) := by ring_nf
  set Bexp := 2 ^ ((5 * ce + Cp1 + k + 4) * M)
  have hB_big : 2 ^ 16 * Bexp ≤ 2 ^ ((5 * ce + Cp1 + k + 20) * M) := by
    have h16 : 16 ≤ 16 * M := Nat.le_mul_of_pos_right 16 hM1
    have hsum : 16 + (5 * ce + Cp1 + k + 4) * M ≤ (5 * ce + Cp1 + k + 20) * M := by
      have : (5 * ce + Cp1 + k + 4) * M + 16 * M = (5 * ce + Cp1 + k + 20) * M := by ring
      omega
    calc 2 ^ 16 * Bexp = 2 ^ (16 + (5 * ce + Cp1 + k + 4) * M) := (pow_add _ _ _).symm
      _ ≤ 2 ^ ((5 * ce + Cp1 + k + 20) * M) := Nat.pow_le_pow_right (by omega) hsum
  have h216 : (2 ^ 16 : Nat) = 65536 := by decide
  have huE_B : uE ≤ Bexp :=
    le_trans huE_exp (Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_right M (by omega)))
  have huP1_B : uP1 ≤ Bexp :=
    le_trans (le_trans huP1_le hCp1_exp)
      (Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_right M (by omega)))
  have hM_B : M ≤ Bexp :=
    le_trans (le_of_lt Nat.lt_two_pow_self)
      (Nat.pow_le_pow_right (by omega) (Nat.le_mul_of_pos_left M (by omega)))
  have h1_B : 1 ≤ Bexp := Nat.one_le_pow _ _ (by omega)
  dsimp only
  simp only [wBinOpCost, tally_length, List.getD_cons_zero]
  have hM_def : (x.length + 1) ^ (k + 2) = M := rfl
  rw [hM_def]
  omega

/-! ## Section 2. `P`-Printability of Sparse Sets in `P` vs `UP` / `UE` / `E = NE` -/

/-- Immediate corollary of `hy84_four_way_collapse`: if `E = NE`, then every sparse language in `P`
is `P`-printable. -/
theorem hy84_E_eq_NE_implies_sparseP_pPrintable (hENE : ∀ L : Lang, InNE L → InE L) :
    ∀ S : Lang, IsSparse S → InP S → IsPPrintable S :=
  fun S hSp hP => hy84_four_way_collapse.2.1.mp (hy84_four_way_collapse.1.mp hENE)
    S hSp (inP_subset_inNP hP)

/-- Immediate corollary: if `P = NP`, then every sparse language in `P` is `P`-printable. -/
theorem hy84_P_eq_NP_implies_sparseP_pPrintable (hPNP : ∀ L : Lang, InNP L → InP L) :
    ∀ S : Lang, IsSparse S → InP S → IsPPrintable S :=
  hy84_E_eq_NE_implies_sparseP_pPrintable (hy84_P_eq_NP_implies_E_eq_NE hPNP)

/-- Unambiguous nondeterministic time class over `WProg`: at most one witness of length `≤ W(|x|)`
is accepted on any input `x`. -/
def InUNTimeWithWitness (W T : Nat → Nat) (L : Lang) : Prop :=
  ∃ p : WProg,
    (∀ x w : Word, w.length ≤ W x.length →
      ∃ (b : Bool) (u : Nat), u ≤ T x.length ∧ EvalTo p [x, w] [b] u) ∧
    (∀ x : Word, L x = true ↔
      ∃ w : Word, w.length ≤ W x.length ∧
        ∃ u ≤ T x.length, EvalTo p [x, w] [true] u) ∧
    (∀ x w₁ w₂ : Word, w₁.length ≤ W x.length → w₂.length ≤ W x.length →
      (∃ u₁ ≤ T x.length, EvalTo p [x, w₁] [true] u₁) →
      (∃ u₂ ≤ T x.length, EvalTo p [x, w₂] [true] u₂) → w₁ = w₂)

/-- Unambiguous polynomial time `UP` over `WProg`. -/
def InUP (L : Lang) : Prop :=
  ∃ cw dw c d : Nat,
    InUNTimeWithWitness (fun n => cw * (n + 1) ^ dw) (fun n => c * (n + 1) ^ d) L

/-- Unambiguous linear-exponential time `UE = UTIME(2^{O(n)})` over `WProg`. -/
def InUE (L : Lang) : Prop :=
  ∃ cw c : Nat,
    InUNTimeWithWitness (fun n => 2 ^ (cw * (n + 1))) (fun n => 2 ^ (c * (n + 1))) L

/-- Every `InUP` language belongs to `InNP`. -/
theorem inUP_subset_inNP {L : Lang} (hL : InUP L) : InNP L := by
  rcases hL with ⟨cw, dw, c, d, p, htot, hiff, _⟩
  exact ⟨cw, dw, c, d, p, htot, hiff⟩

/-- Every `InUE` language belongs to `InNE`. -/
theorem inUE_subset_inNE {L : Lang} (hL : InUE L) : InNE L := by
  rcases hL with ⟨cw, c, p, htot, hiff, _⟩
  exact ⟨cw, c, p, htot, hiff⟩

/-- Every `InP` language belongs to `InUP` (with unique empty witness `[]`). -/
theorem inP_subset_inUP {L : Lang} (hL : InP L) : InUP L := by
  rcases hL with ⟨c, d, p, hp⟩
  refine ⟨0, 0, c + 3, d, call1 p (.var 0), ?_, ?_, ?_⟩
  · intro x w _
    rcases hp x with ⟨u, hu, he⟩
    dsimp only at hu he
    refine ⟨L x, _, ?_, evalTo_call1 (evalTo_var 0 [x, w]) he⟩
    have h1 : 1 ≤ (x.length + 1) ^ d := Nat.one_le_pow _ _ (by omega)
    have hdist : (c + 3) * (x.length + 1) ^ d = c * (x.length + 1) ^ d + 3 * (x.length + 1) ^ d := by
      ring
    dsimp only; omega
  · intro x
    rcases hp x with ⟨u, hu, he⟩
    dsimp only at hu he
    have h1 : 1 ≤ (x.length + 1) ^ d := Nat.one_le_pow _ _ (by omega)
    have hdist : (c + 3) * (x.length + 1) ^ d = c * (x.length + 1) ^ d + 3 * (x.length + 1) ^ d := by
      ring
    constructor
    · intro hLx
      rw [hLx] at he
      refine ⟨[], by simp, _, ?_, evalTo_call1 (evalTo_var 0 [x, []]) he⟩
      dsimp only; omega
    · rintro ⟨w, _, u', _, he'⟩
      have he0 := evalTo_call1 (evalTo_var 0 [x, w]) he
      have ⟨hval, _⟩ := evalW_deterministic (he' u' le_rfl) (he0 (1 + u + 1) le_rfl)
      injection hval with hb
      exact hb.symm
  · intro _ w₁ w₂ hw₁ hw₂ _ _
    simp only [Nat.zero_mul, Nat.le_zero, List.length_eq_zero_iff] at hw₁ hw₂
    rw [hw₁, hw₂]

/-- Every `InE` language belongs to `InUE` (accepting only the unique empty witness `[]`). -/
theorem inE_subset_inUE {L : Lang} (hL : InE L) : InUE L := by
  rcases hL with ⟨c, p, hp⟩
  refine ⟨0, c + 4, .ite (.unary .isNil (.var 1)) (call1 p (.var 0)) (.const [false]), ?_, ?_, ?_⟩
  · intro x w _
    have hisNil : EvalTo (.unary .isNil (.var 1)) [x, w] [w.isEmpty] 2 := by
      simpa [evalWUnOp, wUnOpCost] using evalTo_unary (op := .isNil) (evalTo_var 1 [x, w])
    have hpow : 2 ^ (c * (x.length + 1)) * 16 ≤ 2 ^ ((c + 4) * (x.length + 1)) := by
      have h16 : (16 : Nat) = 2 ^ 4 := by decide
      rw [h16, ← pow_add]
      apply Nat.pow_le_pow_right (by omega)
      have : (c + 4) * (x.length + 1) = c * (x.length + 1) + 4 * (x.length + 1) := by ring
      omega
    have hpos : 1 ≤ 2 ^ (c * (x.length + 1)) := Nat.one_le_pow _ _ (by omega)
    cases w with
    | nil =>
      rcases hp x with ⟨u, hu, he⟩
      dsimp only at hu he
      have hite := evalTo_ite_true (f := .const [false]) hisNil rfl
        (evalTo_call1 (evalTo_var 0 [x, []]) he)
      refine ⟨L x, _, ?_, hite⟩
      dsimp only; omega
    | cons b bs =>
      have hite := evalTo_ite_false (t := call1 p (.var 0)) hisNil rfl
        (evalTo_const [false] [x, b :: bs])
      refine ⟨false, _, ?_, hite⟩
      dsimp only; simp only [List.length_singleton]; omega
  · intro x
    have hpow : 2 ^ (c * (x.length + 1)) * 16 ≤ 2 ^ ((c + 4) * (x.length + 1)) := by
      have h16 : (16 : Nat) = 2 ^ 4 := by decide
      rw [h16, ← pow_add]
      apply Nat.pow_le_pow_right (by omega)
      have : (c + 4) * (x.length + 1) = c * (x.length + 1) + 4 * (x.length + 1) := by ring
      omega
    have hpos : 1 ≤ 2 ^ (c * (x.length + 1)) := Nat.one_le_pow _ _ (by omega)
    constructor
    · intro hLx
      rcases hp x with ⟨u, hu, he⟩
      dsimp only at hu he
      rw [hLx] at he
      have hisNil : EvalTo (.unary .isNil (.var 1)) [x, []] [true] 2 := by
        simpa [evalWUnOp, wUnOpCost] using evalTo_unary (op := .isNil) (evalTo_var 1 [x, []])
      have hite := evalTo_ite_true (f := .const [false]) hisNil rfl
        (evalTo_call1 (evalTo_var 0 [x, []]) he)
      refine ⟨[], by simp, _, ?_, hite⟩
      dsimp only; omega
    · rintro ⟨w, _, u', _, he'⟩
      cases w with
      | nil =>
        rcases hp x with ⟨u, _, he⟩
        dsimp only at he
        have hisNil : EvalTo (.unary .isNil (.var 1)) [x, []] [true] 2 := by
          simpa [evalWUnOp, wUnOpCost] using evalTo_unary (op := .isNil) (evalTo_var 1 [x, []])
        have hite := evalTo_ite_true (f := .const [false]) hisNil rfl
          (evalTo_call1 (evalTo_var 0 [x, []]) he)
        have ⟨hval, _⟩ := evalW_deterministic (he' u' le_rfl) (hite (2 + (1 + u + 1) + 1) le_rfl)
        injection hval with hb
        exact hb.symm
      | cons b bs =>
        have hisNil : EvalTo (.unary .isNil (.var 1)) [x, b :: bs] [false] 2 := by
          simpa [evalWUnOp, wUnOpCost] using evalTo_unary (op := .isNil) (evalTo_var 1 [x, b :: bs])
        have hite := evalTo_ite_false (t := call1 p (.var 0)) hisNil rfl
          (evalTo_const [false] [x, b :: bs])
        have ⟨hval, _⟩ := evalW_deterministic (he' u' le_rfl) (hite (2 + 2 + 1) le_rfl)
        cases hval
  · intro x w₁ w₂ _ _ ⟨u₁, _, he₁⟩ ⟨u₂, _, he₂⟩
    have hnil : ∀ w u, EvalTo (.ite (.unary .isNil (.var 1)) (call1 p (.var 0)) (.const [false]))
        [x, w] [true] u → w = [] := by
      intro w u hew
      cases w with
      | nil => rfl
      | cons b bs =>
        have hisNil : EvalTo (.unary .isNil (.var 1)) [x, b :: bs] [false] 2 := by
          simpa [evalWUnOp, wUnOpCost] using evalTo_unary (op := .isNil) (evalTo_var 1 [x, b :: bs])
        have hite := evalTo_ite_false (t := call1 p (.var 0)) hisNil rfl
          (evalTo_const [false] [x, b :: bs])
        have ⟨hval, _⟩ := evalW_deterministic (hew u le_rfl) (hite (2 + 2 + 1) le_rfl)
        cases hval
    rw [hnil w₁ u₁ he₁, hnil w₂ u₂ he₂]

/-- Forward unambiguous padding: `L ∈ InUE → toTally L ∈ InUP`. -/
theorem inUE_implies_toTally_inUP {L : Lang} (hUE : InUE L) : InUP (toTally L) := by
  rcases hUE with ⟨cw, c, p, htot, hiff, huniq⟩
  rcases evalTo_progPowUnary cw with ⟨Cp, hCp⟩
  let capProg : WProg := call1 (progPowUnary cw) (call1 progPow2Succ (.var 0))
  let bodyProg : WProg :=
    .letE (call1 progInvDyadic (.var 0))
      (.ite (call2 progLenLe (.var 2) capProg)
        (call2 p (.var 0) (.var 2))
        (.const [false]))
  let vProg : WProg := .ite (.unary .isTally (.var 0)) bodyProg (.const [false])
  set Ctot := Cp * 3 ^ (cw + 2) + 2 ^ c + 30 * 2 ^ cw + 200
  set Dtot := max c cw + 4
  have hrun : ∀ (y w : Word), w.length ≤ 2 ^ cw * (y.length + 1) ^ cw →
      ∃ (b : Bool) (u : Nat), u ≤ Ctot * (y.length + 1) ^ Dtot ∧
        EvalTo vProg [y, w] [b] u ∧
        (b = true ↔ isTallyWord y = true ∧
          w.length ≤ 2 ^ (cw * ((invDyadic y.length).length + 1)) ∧
          ∃ up ≤ 2 ^ (c * ((invDyadic y.length).length + 1)),
            EvalTo p [invDyadic y.length, w] [true] up) := by
    intro y w hw
    set M := (y.length + 1) ^ Dtot
    have hM1 : 1 ≤ M := Nat.one_le_pow _ _ (by omega)
    have hM_lin : y.length + 1 ≤ M := Nat.le_self_pow (by omega) _
    have hM_sq : (y.length + 1) ^ 2 ≤ M := Nat.pow_le_pow_right (by omega) (by omega)
    have hM_cw : (y.length + 1) ^ cw ≤ M := Nat.pow_le_pow_right (by omega) (by omega)
    have hM_cw2 : (y.length + 1) ^ (cw + 2) ≤ M := Nat.pow_le_pow_right (by omega) (by omega)
    have hM_c : (y.length + 1) ^ c ≤ M := Nat.pow_le_pow_right (by omega) (by omega)
    have hdist : Ctot * M = Cp * 3 ^ (cw + 2) * M + 2 ^ c * M + 30 * (2 ^ cw * M) + 200 * M := by
      simp only [Ctot]; ring
    have hisT : EvalTo (.unary .isTally (.var 0)) [y, w] [isTallyWord y] (1 + (y.length + 1)) := by
      simpa [evalWUnOp, wUnOpCost] using evalTo_unary (op := .isTally) (evalTo_var 0 [y, w])
    cases hty : isTallyWord y with
    | false =>
      have hite := evalTo_ite_false (t := bodyProg) hisT (by simp [hty]) (evalTo_const [false] [y, w])
      refine ⟨false, _, ?_, hite, by simp⟩
      simp only [List.length_singleton]; omega
    | true =>
      set x := invDyadic y.length
      set cap := 2 ^ (cw * (x.length + 1))
      rcases evalTo_progInvDyadic y with ⟨uinv, huinv, heinv⟩
      have hinvC := evalTo_call1 (evalTo_var 0 [y, w]) heinv
      rcases evalTo_progPow2Succ x with ⟨up2, hup2, hep2⟩
      rcases hCp (2 ^ (x.length + 1)) with ⟨upw, hupw, hepw⟩
      have hpow_eq : (2 ^ (x.length + 1)) ^ cw = cap := by
        rw [← Nat.pow_mul, mul_comm (x.length + 1) cw]
      rw [hpow_eq] at hepw
      have hcapE : EvalTo capProg [x, y, w] (tally cap) ((1 + up2 + 1) + upw + 1) :=
        evalTo_call1 (evalTo_call1 (evalTo_var 0 [x, y, w]) hep2) hepw
      have hlenE := evalTo_call2 (evalTo_var 2 [x, y, w]) hcapE (evalTo_progLenLe_exact w (tally cap))
      have h2x0 : 2 ^ x.length ≤ y.length + 1 := by
        rw [invDyadic_length]; exact Nat.pow_log_le_self 2 (by omega)
      have h2x : 2 ^ (x.length + 1) ≤ 2 * (y.length + 1) := by
        rw [pow_succ]; omega
      have hcap_le : cap ≤ 2 ^ cw * M := by
        have h0 : cap ≤ 2 ^ cw * (y.length + 1) ^ cw := by
          calc cap = 2 ^ (cw * (Nat.log 2 (y.length + 1) + 1)) := by simp [cap, x, invDyadic_length]
            _ ≤ (2 * (y.length + 1)) ^ cw := two_pow_log_le_poly cw y.length
            _ = 2 ^ cw * (y.length + 1) ^ cw := Nat.mul_pow _ _ _
        exact le_trans h0 (Nat.mul_le_mul_left _ hM_cw)
      have hw_le : w.length ≤ 2 ^ cw * M := le_trans hw (Nat.mul_le_mul_left _ hM_cw)
      have hupw_le : upw ≤ Cp * 3 ^ (cw + 2) * M := by
        have h3 : 2 ^ (x.length + 1) + 1 ≤ 3 * (y.length + 1) := by omega
        calc upw ≤ Cp * (2 ^ (x.length + 1) + 1) ^ (cw + 2) := hupw
          _ ≤ Cp * (3 * (y.length + 1)) ^ (cw + 2) :=
            Nat.mul_le_mul_left Cp (Nat.pow_le_pow_left h3 _)
          _ = Cp * 3 ^ (cw + 2) * (y.length + 1) ^ (cw + 2) := by rw [Nat.mul_pow]; ring
          _ ≤ Cp * 3 ^ (cw + 2) * M := Nat.mul_le_mul_left _ hM_cw2
      have hx_le : x.length ≤ y.length := invDyadic_length_le y.length
      have huinv_le : uinv ≤ 6 * (y.length + 1) ^ 2 + 5 := by
        have : (y.length + 1) * (y.length + 6) ≤ 6 * (y.length + 1) ^ 2 := by nlinarith
        omega
      by_cases hwc : w.length ≤ cap
      · rcases htot x w hwc with ⟨b, up, hup, hep⟩
        have hpC := evalTo_call2 (evalTo_var 0 [x, y, w]) (evalTo_var 2 [x, y, w]) hep
        have hite_len := evalTo_ite_true (f := .const [false]) hlenE
          (by simp only [tally_length, hwc, decide_true, wordToBool]) hpC
        have hbody := evalTo_letE hinvC hite_len
        have hite_t := evalTo_ite_true (f := .const [false]) hisT (by simp [hty]) hbody
        have hup_le : up ≤ 2 ^ c * M := by
          have h0 : 2 ^ (c * (x.length + 1)) ≤ 2 ^ c * (y.length + 1) ^ c := by
            calc 2 ^ (c * (x.length + 1))
                = 2 ^ (c * (Nat.log 2 (y.length + 1) + 1)) := by simp [x, invDyadic_length]
              _ ≤ (2 * (y.length + 1)) ^ c := two_pow_log_le_poly c y.length
              _ = 2 ^ c * (y.length + 1) ^ c := Nat.mul_pow _ _ _
          exact le_trans hup (le_trans h0 (Nat.mul_le_mul_left _ hM_c))
        refine ⟨b, _, ?_, hite_t, ?_⟩
        · simp only [List.getD_cons_zero, List.getD_cons_succ, tally_length]
          omega
        · constructor
          · intro hb; subst hb; exact ⟨rfl, hwc, up, hup, hep⟩
          · rintro ⟨_, _, up', _, hep'⟩
            have ⟨hval, _⟩ := evalW_deterministic (hep up le_rfl) (hep' up' le_rfl)
            injection hval
      · have hite_len := evalTo_ite_false (t := call2 p (.var 0) (.var 2)) hlenE
          (by simp only [tally_length, hwc, decide_false, wordToBool]) (evalTo_const [false] [x, y, w])
        have hbody := evalTo_letE hinvC hite_len
        have hite_t := evalTo_ite_true (f := .const [false]) hisT (by simp [hty]) hbody
        refine ⟨false, _, ?_, hite_t, ?_⟩
        · simp only [List.getD_cons_zero, List.getD_cons_succ, tally_length, List.length_singleton]
          omega
        · constructor
          · intro h; cases h
          · rintro ⟨_, hwc', _⟩; exact absurd hwc' hwc
  refine ⟨2 ^ cw, cw, Ctot, Dtot, vProg, fun y w hw => ?_, fun y => ?_, fun y w₁ w₂ hw₁ hw₂ h₁ h₂ => ?_⟩
  · rcases hrun y w hw with ⟨b, u, hu, he, _⟩
    exact ⟨b, u, hu, he⟩
  · constructor
    · intro hT
      simp only [toTally, Bool.and_eq_true] at hT
      rcases (hiff (invDyadic y.length)).mp hT.2 with ⟨w, hwc, up, hup, hep⟩
      have hw_poly : w.length ≤ 2 ^ cw * (y.length + 1) ^ cw := by
        calc w.length ≤ 2 ^ (cw * (Nat.log 2 (y.length + 1) + 1)) := by
              simpa [invDyadic_length] using hwc
          _ ≤ (2 * (y.length + 1)) ^ cw := two_pow_log_le_poly cw y.length
          _ = 2 ^ cw * (y.length + 1) ^ cw := Nat.mul_pow _ _ _
      rcases hrun y w hw_poly with ⟨b, u, hu, he, hchar⟩
      have hb : b = true := hchar.mpr ⟨hT.1, hwc, up, hup, hep⟩
      subst hb
      exact ⟨w, hw_poly, u, hu, he⟩
    · rintro ⟨w, hw, u, _, he⟩
      rcases hrun y w hw with ⟨b, u', _, he', hchar⟩
      have ⟨hval, _⟩ := evalW_deterministic (he u le_rfl) (he' u' le_rfl)
      injection hval with hb
      rcases hchar.mp hb.symm with ⟨hty, hwc, up, hup, hep⟩
      simp only [toTally, hty, Bool.true_and]
      exact (hiff (invDyadic y.length)).mpr ⟨w, hwc, up, hup, hep⟩
  · rcases h₁ with ⟨u₁, _, he₁⟩
    rcases h₂ with ⟨u₂, _, he₂⟩
    rcases hrun y w₁ hw₁ with ⟨b₁, u₁', _, he₁', hchar₁⟩
    rcases hrun y w₂ hw₂ with ⟨b₂, u₂', _, he₂', hchar₂⟩
    have ⟨hv₁, _⟩ := evalW_deterministic (he₁ u₁ le_rfl) (he₁' u₁' le_rfl)
    have ⟨hv₂, _⟩ := evalW_deterministic (he₂ u₂ le_rfl) (he₂' u₂' le_rfl)
    injection hv₁ with hb₁
    injection hv₂ with hb₂
    rcases hchar₁.mp hb₁.symm with ⟨_, hwc₁, hp₁⟩
    rcases hchar₂.mp hb₂.symm with ⟨_, hwc₂, hp₂⟩
    exact huniq (invDyadic y.length) w₁ w₂ hwc₁ hwc₂ hp₁ hp₂

/-- Reverse unambiguous padding: `toTally L ∈ InUP → L ∈ InUE`. -/
theorem toTally_inUP_implies_inUE {L : Lang} (hUP : InUP (toTally L)) : InUE L := by
  rcases hUP with ⟨cw, dw, c, d, p, htot, hiff, huniq⟩
  rcases evalTo_progPolyUnary cw dw with ⟨Cp, hCp⟩
  let vProg : WProg :=
    .letE (call1 progDyadicTally (.var 0))
      (.ite (call2 progLenLe (.var 2) (call1 (progPolyUnary cw dw) (.var 0)))
        (call2 p (.var 0) (.var 2))
        (.const [false]))
  set E_w := cw + dw
  set E_t := Cp + cw + dw + c + d + 20
  have hrun : ∀ (x w : Word), w.length ≤ 2 ^ (E_w * (x.length + 1)) →
      ∃ (b : Bool) (u : Nat), u ≤ 2 ^ (E_t * (x.length + 1)) ∧
        EvalTo vProg [x, w] [b] u ∧
        (b = true ↔ w.length ≤ cw * (dyadic x + 1) ^ dw ∧
          ∃ up ≤ c * (dyadic x + 1) ^ d, EvalTo p [tally (dyadic x), w] [true] up) := by
    intro x w hw
    set y := tally (dyadic x)
    set cap := cw * (dyadic x + 1) ^ dw
    set B := 2 ^ ((Cp + cw + dw + c + d + 12) * (x.length + 1))
    have hdyad : dyadic x + 1 ≤ 2 ^ (x.length + 1) := (dyadic_bounds x).2.le
    have hbase_le : 2 ^ (x.length + 1) ≤ B :=
      Nat.pow_le_pow_right (by omega) (by nlinarith)
    have h12 : 128 * B ≤ 2 ^ (E_t * (x.length + 1)) := by
      have h128 : (128 : Nat) = 2 ^ 7 := by decide
      calc 128 * B = 2 ^ 7 * B := by rw [h128]
        _ = 2 ^ (7 + (Cp + cw + dw + c + d + 12) * (x.length + 1)) := (Nat.pow_add 2 _ _).symm
        _ ≤ 2 ^ (E_t * (x.length + 1)) := Nat.pow_le_pow_right (by omega) (by simp only [E_t]; nlinarith)
    have hB1 : 1 ≤ B := Nat.one_le_two_pow
    rcases evalTo_progDyadicTally x with ⟨ud, hud, hed⟩
    have hedC := evalTo_call1 (evalTo_var 0 [x, w]) hed
    rcases hCp (dyadic x) with ⟨uc, huc, hec⟩
    have hcapE := evalTo_call1 (evalTo_var 0 [y, x, w]) hec
    have hlenE := evalTo_call2 (evalTo_var 2 [y, x, w]) hcapE (evalTo_progLenLe_exact w (tally cap))
    have huc_b : uc ≤ B :=
      le_trans (le_trans huc (poly_of_exp_le_exp hdyad))
        (Nat.pow_le_pow_right (by omega) (by nlinarith))
    have hcap_b : cap ≤ B :=
      le_trans (poly_of_exp_le_exp hdyad)
        (Nat.pow_le_pow_right (by omega) (by nlinarith))
    have hw_b : w.length ≤ B :=
      le_trans hw (Nat.pow_le_pow_right (by omega) (by simp only [E_w]; nlinarith))
    have hud_b : ud ≤ 42 * B := by
      have h1 : 2 ^ x.length ≤ 2 ^ (x.length + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    by_cases hwc : w.length ≤ cap
    · have hwy : w.length ≤ cw * (y.length + 1) ^ dw := by simpa only [y, tally_length] using hwc
      rcases htot y w hwy with ⟨b, up, hup, hep⟩
      have hup_d : up ≤ c * (dyadic x + 1) ^ d := by simpa only [y, tally_length] using hup
      have hup_b : up ≤ B :=
        le_trans (le_trans hup_d (poly_of_exp_le_exp hdyad))
          (Nat.pow_le_pow_right (by omega) (by nlinarith))
      have hpC := evalTo_call2 (evalTo_var 0 [y, x, w]) (evalTo_var 2 [y, x, w]) hep
      have hite := evalTo_ite_true (f := .const [false]) hlenE
        (by simp only [tally_length, hwc, decide_true, wordToBool]) hpC
      have hfull := evalTo_letE hedC hite
      refine ⟨b, _, ?_, hfull, ?_⟩
      · simp only [List.getD_cons_zero, List.getD_cons_succ, y, tally_length]
        omega
      · constructor
        · intro hb; subst hb; exact ⟨hwc, up, hup_d, hep⟩
        · rintro ⟨_, up', _, hep'⟩
          have ⟨hval, _⟩ := evalW_deterministic (hep up le_rfl) (hep' up' le_rfl)
          injection hval
    · have hite := evalTo_ite_false (t := call2 p (.var 0) (.var 2)) hlenE
        (by simp only [tally_length, hwc, decide_false, wordToBool]) (evalTo_const [false] [y, x, w])
      have hfull := evalTo_letE hedC hite
      refine ⟨false, _, ?_, hfull, ?_⟩
      · simp only [List.getD_cons_zero, List.getD_cons_succ, tally_length, List.length_singleton]
        omega
      · constructor
        · intro h; cases h
        · rintro ⟨hwc', _⟩; exact absurd hwc' hwc
  refine ⟨E_w, E_t, vProg, fun x w hw => ?_, fun x => ?_, fun x w₁ w₂ hw₁ hw₂ h₁ h₂ => ?_⟩
  · rcases hrun x w hw with ⟨b, u, hu, he, _⟩
    exact ⟨b, u, hu, he⟩
  · constructor
    · intro hLx
      have hT : toTally L (tally (dyadic x)) = true := by
        simp only [toTally, isTallyWord_tally, tally_length, invDyadic_dyadic, Bool.true_and, hLx]
      rcases (hiff (tally (dyadic x))).mp hT with ⟨w, hwy, up, hup, hep⟩
      simp only [tally_length] at hwy hup
      have hw_exp : w.length ≤ 2 ^ (E_w * (x.length + 1)) :=
        le_trans hwy (poly_of_exp_le_exp (dyadic_bounds x).2.le)
      rcases hrun x w hw_exp with ⟨b, u, hu, he, hchar⟩
      have hb : b = true := hchar.mpr ⟨hwy, up, hup, hep⟩
      subst hb
      exact ⟨w, hw_exp, u, hu, he⟩
    · rintro ⟨w, hw, u, _, he⟩
      rcases hrun x w hw with ⟨b, u', _, he', hchar⟩
      have ⟨hval, _⟩ := evalW_deterministic (he u le_rfl) (he' u' le_rfl)
      injection hval with hb
      rcases hchar.mp hb.symm with ⟨hwc, up, hup, hep⟩
      have hT : toTally L (tally (dyadic x)) = true :=
        (hiff (tally (dyadic x))).mpr ⟨w, by simpa using hwc, up, by simpa using hup, hep⟩
      simpa [toTally] using hT
  · rcases h₁ with ⟨u₁, _, he₁⟩
    rcases h₂ with ⟨u₂, _, he₂⟩
    rcases hrun x w₁ hw₁ with ⟨b₁, u₁', _, he₁', hchar₁⟩
    rcases hrun x w₂ hw₂ with ⟨b₂, u₂', _, he₂', hchar₂⟩
    have ⟨hv₁, _⟩ := evalW_deterministic (he₁ u₁ le_rfl) (he₁' u₁' le_rfl)
    have ⟨hv₂, _⟩ := evalW_deterministic (he₂ u₂ le_rfl) (he₂' u₂' le_rfl)
    injection hv₁ with hb₁
    injection hv₂ with hb₂
    rcases hchar₁.mp hb₁.symm with ⟨hwc₁, up₁, hup₁, hep₁⟩
    rcases hchar₂.mp hb₂.symm with ⟨hwc₂, up₂, hup₂, hep₂⟩
    exact huniq (tally (dyadic x)) w₁ w₂ (by simpa using hwc₁) (by simpa using hwc₂)
      ⟨up₁, by simpa using hup₁, hep₁⟩ ⟨up₂, by simpa using hup₂, hep₂⟩

/-- Exact unambiguous exponential-vs-tally padding equivalence: `InUE L ↔ InUP (toTally L)`. -/
theorem inUE_iff_toTally_inUP (L : Lang) : InUE L ↔ InUP (toTally L) :=
  ⟨inUE_implies_toTally_inUP, toTally_inUP_implies_inUE⟩

/-- Uniqueness property of `1`-sparse languages: any two words of the same length in `S` are equal. -/
theorem oneSparse_eq_of_mem {S : Lang} (h1 : IsOneSparse S) {n : Nat} {w₁ w₂ : Word}
    (hl₁ : w₁.length = n) (hS₁ : S w₁ = true) (hl₂ : w₂.length = n) (hS₂ : S w₂ = true) :
    w₁ = w₂ := by
  have hm₁ : w₁ ∈ sliceEq S n := (mem_sliceEq S n w₁).mpr ⟨hl₁, hS₁⟩
  have hm₂ : w₂ ∈ sliceEq S n := (mem_sliceEq S n w₂).mpr ⟨hl₂, hS₂⟩
  have hlen : (sliceEq S n).length ≤ 1 := h1 n
  cases h : sliceEq S n with
  | nil => rw [h] at hm₁; simp at hm₁
  | cons a tl =>
    rw [h] at hlen hm₁ hm₂
    cases tl with
    | nil =>
      simp only [List.mem_singleton] at hm₁ hm₂
      rw [hm₁, hm₂]
    | cons _ _ => simp at hlen

/-- For a `1`-sparse language `S`, `sliceEq S n` is either `[]` or `[w]` for the unique word
`w ∈ S` of length `n`. -/
theorem oneSparse_sliceEq_eq_singleton {S : Lang} (h1 : IsOneSparse S) {n : Nat} {w : Word}
    (hl : w.length = n) (hS : S w = true) : sliceEq S n = [w] := by
  have hm : w ∈ sliceEq S n := (mem_sliceEq S n w).mpr ⟨hl, hS⟩
  have hlen : (sliceEq S n).length ≤ 1 := h1 n
  cases h : sliceEq S n with
  | nil => rw [h] at hm; simp at hm
  | cons a tl =>
    rw [h] at hlen hm
    cases tl with
    | nil =>
      simp only [List.mem_singleton] at hm
      rw [hm]
    | cons _ _ => simp at hlen

/-- Tally existence oracle for a `1`-sparse language `S`: `{ 1^n | censusEq S n ≥ 1 }`. -/
def oneExistsTally (S : Lang) : Lang :=
  fun y => isTallyWord y && decide (1 ≤ censusEq S y.length)

/-- Tally bit-extraction oracle for a `1`-sparse language `S`:
`{ 1^{enc2 n j} | j < n ∧ 1 ≤ censusEq S n ∧ ((sliceEq S n).getD 0 []).getD j false = true }`. -/
def oneBitTally (S : Lang) : Lang :=
  fun y =>
    let p := dec2 y.length
    isTallyWord y && decide (p.2 < p.1 ∧ 1 ≤ censusEq S p.1 ∧
      ((sliceEq S p.1).getD 0 []).getD p.2 false = true)

/-- `oneExistsTally S` is a tally language. -/
theorem isTally_oneExistsTally (S : Lang) : IsTally (oneExistsTally S) := by
  intro w hw; simp only [oneExistsTally, Bool.and_eq_true] at hw; exact hw.1

/-- `oneBitTally S` is a tally language. -/
theorem isTally_oneBitTally (S : Lang) : IsTally (oneBitTally S) := by
  intro w hw; simp only [oneBitTally, Bool.and_eq_true] at hw; exact hw.1

/-- For every `1`-sparse language `S ∈ InP`, `oneExistsTally S` belongs to `InUP`. -/
theorem oneExistsTally_inUP {S : Lang} (h1 : IsOneSparse S) (hP : InP S) :
    InUP (oneExistsTally S) := by
  rcases hP with ⟨c, d, pS, hpS⟩
  let vProg : WProg :=
    .ite (.unary .isTally (.var 0))
      (.ite (.binary .eqWord (.unary .toUnaryLen (.var 1)) (.var 0))
        (call1 pS (.var 1))
        (.const [false]))
      (.const [false])
  have hrun : ∀ (y w : Word), w.length ≤ y.length →
      ∃ (b : Bool) (u : Nat), u ≤ (c + 20) * (y.length + 1) ^ (d + 1) ∧
        EvalTo vProg [y, w] [b] u ∧
        (b = true ↔ isTallyWord y = true ∧ w.length = y.length ∧ S w = true) := by
    intro y w hw
    have hisT : EvalTo (.unary .isTally (.var 0)) [y, w] [isTallyWord y] (1 + (y.length + 1)) := by
      simpa [evalWUnOp, wUnOpCost] using evalTo_unary (op := .isTally) (evalTo_var 0 [y, w])
    have h1p : 1 ≤ (y.length + 1) ^ (d + 1) := Nat.one_le_pow _ _ (by omega)
    have hlin : y.length + 1 ≤ (y.length + 1) ^ (d + 1) := Nat.le_self_pow (by omega) _
    have hdist : (c + 20) * (y.length + 1) ^ (d + 1) =
        c * (y.length + 1) ^ (d + 1) + 20 * (y.length + 1) ^ (d + 1) := by ring
    cases hty : isTallyWord y with
    | false =>
      have hite := evalTo_ite_false
        (t := .ite (.binary .eqWord (.unary .toUnaryLen (.var 1)) (.var 0))
          (call1 pS (.var 1)) (.const [false]))
        hisT (by simp [hty]) (evalTo_const [false] [y, w])
      refine ⟨false, _, ?_, hite, by simp⟩
      simp only [List.length_singleton]; omega
    | true =>
      have htoU : EvalTo (.unary .toUnaryLen (.var 1)) [y, w] (tally w.length) (1 + (w.length + 1)) := by
        simpa [evalWUnOp, wUnOpCost] using evalTo_unary (op := .toUnaryLen) (evalTo_var 1 [y, w])
      have heqE := evalTo_binary (op := .eqWord) htoU (evalTo_var 0 [y, w])
      have hy_t : y = tally y.length := eq_tally_of_isTallyWord hty
      have heq_iff : (tally w.length == y) = decide (w.length = y.length) := by
        rw [hy_t]
        by_cases h : w.length = y.length
        · simp [h]
        · have hne : tally w.length ≠ tally y.length := fun heq => h (by simpa using congrArg List.length heq)
          simp [h, beq_false_of_ne hne]
      by_cases hlen : w.length = y.length
      · rcases hpS w with ⟨uS, huS, heS⟩
        dsimp only at huS heS
        have hcallS := evalTo_call1 (evalTo_var 1 [y, w]) heS
        have hi2 := evalTo_ite_true (f := .const [false]) heqE
          (by
            simp only [evalWBinOp, List.getD_cons_zero, hlen]
            rw [← hy_t, beq_self_eq_true]; rfl) hcallS
        have hi1 := evalTo_ite_true (f := .const [false]) hisT (by simp [hty]) hi2
        have huS_le : uS ≤ c * (y.length + 1) ^ (d + 1) := by
          rw [hlen] at huS
          exact le_trans huS (Nat.mul_le_mul_left c (Nat.pow_le_pow_right (by omega) (by omega)))
        refine ⟨S w, _, ?_, hi1, ?_⟩
        · simp only [wBinOpCost, tally_length, List.getD_cons_zero]; omega
        · simp [hlen]
      · have hi2 := evalTo_ite_false (t := call1 pS (.var 1)) heqE
          (by simp [evalWBinOp, heq_iff, hlen]) (evalTo_const [false] [y, w])
        have hi1 := evalTo_ite_true (f := .const [false]) hisT (by simp [hty]) hi2
        refine ⟨false, _, ?_, hi1, ?_⟩
        · simp only [wBinOpCost, tally_length, List.getD_cons_zero, List.length_singleton]; omega
        · simp [hlen]
  refine ⟨1, 1, c + 20, d + 1, vProg, fun y w hw => ?_, fun y => ?_, fun y w₁ w₂ hw₁ hw₂ h₁ h₂ => ?_⟩
  · have hw1 : w.length ≤ y.length + 1 := by simpa using hw
    by_cases hle : w.length ≤ y.length
    · rcases hrun y w hle with ⟨b, u, hu, he, _⟩; exact ⟨b, u, hu, he⟩
    · have hweq : w.length = y.length + 1 := by omega
      have hisT : EvalTo (.unary .isTally (.var 0)) [y, w] [isTallyWord y] (1 + (y.length + 1)) := by
        simpa [evalWUnOp, wUnOpCost] using evalTo_unary (op := .isTally) (evalTo_var 0 [y, w])
      have h1p : 1 ≤ (y.length + 1) ^ (d + 1) := Nat.one_le_pow _ _ (by omega)
      have hlin : y.length + 1 ≤ (y.length + 1) ^ (d + 1) := Nat.le_self_pow (by omega) _
      have hdist : (c + 20) * (y.length + 1) ^ (d + 1) =
          c * (y.length + 1) ^ (d + 1) + 20 * (y.length + 1) ^ (d + 1) := by ring
      cases hty : isTallyWord y with
      | false =>
        have hite := evalTo_ite_false
          (t := .ite (.binary .eqWord (.unary .toUnaryLen (.var 1)) (.var 0))
            (call1 pS (.var 1)) (.const [false]))
          hisT (by simp [hty]) (evalTo_const [false] [y, w])
        refine ⟨false, _, ?_, hite⟩
        simp only [List.length_singleton]; omega
      | true =>
        have htoU : EvalTo (.unary .toUnaryLen (.var 1)) [y, w] (tally w.length) (1 + (w.length + 1)) := by
          simpa [evalWUnOp, wUnOpCost] using evalTo_unary (op := .toUnaryLen) (evalTo_var 1 [y, w])
        have heqE := evalTo_binary (op := .eqWord) htoU (evalTo_var 0 [y, w])
        have hne : tally w.length ≠ y := fun heq => by
          have := congrArg List.length heq; simp at this; omega
        have hi2 := evalTo_ite_false (t := call1 pS (.var 1)) heqE
          (by simp [evalWBinOp, beq_false_of_ne hne]) (evalTo_const [false] [y, w])
        have hi1 := evalTo_ite_true (f := .const [false]) hisT (by simp [hty]) hi2
        refine ⟨false, _, ?_, hi1⟩
        simp only [wBinOpCost, tally_length, List.getD_cons_zero, List.length_singleton]; omega
  · constructor
    · intro hEx
      simp only [oneExistsTally, Bool.and_eq_true, decide_eq_true_eq] at hEx
      have hne : sliceEq S y.length ≠ [] := by
        intro hnil
        have h0 : censusEq S y.length = 0 := by simp [censusEq, hnil]
        omega
      cases hs : sliceEq S y.length with
      | nil => exact absurd hs hne
      | cons w _ =>
        have hm : w ∈ sliceEq S y.length := by rw [hs]; exact List.mem_cons_self
        have ⟨hwl, hSw⟩ := (mem_sliceEq S y.length w).mp hm
        rcases hrun y w (le_of_eq hwl) with ⟨b, u, hu, he, hchar⟩
        have hb : b = true := hchar.mpr ⟨hEx.1, hwl, hSw⟩
        subst hb
        exact ⟨w, by simp [hwl], u, hu, he⟩
    · rintro ⟨w, hw, u, _, he⟩
      have hw1 : w.length ≤ y.length + 1 := by simpa using hw
      by_cases hle : w.length ≤ y.length
      · rcases hrun y w hle with ⟨b, u', _, he', hchar⟩
        have ⟨hval, _⟩ := evalW_deterministic (he u le_rfl) (he' u' le_rfl)
        injection hval with hb
        rcases hchar.mp hb.symm with ⟨hty, hwl, hSw⟩
        have hm : w ∈ sliceEq S y.length := (mem_sliceEq S y.length w).mpr ⟨hwl, hSw⟩
        have hpos : 1 ≤ censusEq S y.length := by
          have := List.length_pos_of_mem hm; exact this
        simp [oneExistsTally, hty, hpos]
      · exfalso
        have hisT : EvalTo (.unary .isTally (.var 0)) [y, w] [isTallyWord y] (1 + (y.length + 1)) := by
          simpa [evalWUnOp, wUnOpCost] using evalTo_unary (op := .isTally) (evalTo_var 0 [y, w])
        cases hty : isTallyWord y with
        | false =>
          have hite := evalTo_ite_false
            (t := .ite (.binary .eqWord (.unary .toUnaryLen (.var 1)) (.var 0))
              (call1 pS (.var 1)) (.const [false]))
            hisT (by simp [hty]) (evalTo_const [false] [y, w])
          have ⟨hval, _⟩ := evalW_deterministic (he u le_rfl) (hite _ le_rfl)
          cases hval
        | true =>
          have htoU : EvalTo (.unary .toUnaryLen (.var 1)) [y, w] (tally w.length) (1 + (w.length + 1)) := by
            simpa [evalWUnOp, wUnOpCost] using evalTo_unary (op := .toUnaryLen) (evalTo_var 1 [y, w])
          have heqE := evalTo_binary (op := .eqWord) htoU (evalTo_var 0 [y, w])
          have hne : tally w.length ≠ y := fun heq => by
            have := congrArg List.length heq; simp at this; omega
          have hi2 := evalTo_ite_false (t := call1 pS (.var 1)) heqE
            (by simp [evalWBinOp, beq_false_of_ne hne]) (evalTo_const [false] [y, w])
          have hi1 := evalTo_ite_true (f := .const [false]) hisT (by simp [hty]) hi2
          have ⟨hval, _⟩ := evalW_deterministic (he u le_rfl) (hi1 _ le_rfl)
          cases hval
  · rcases h₁ with ⟨u₁, _, he₁⟩
    rcases h₂ with ⟨u₂, _, he₂⟩
    have hacc : ∀ w u, w.length ≤ 1 * (y.length + 1) ^ 1 → EvalTo vProg [y, w] [true] u →
        w.length = y.length ∧ S w = true := by
      intro w u hw hew
      by_cases hle : w.length ≤ y.length
      · rcases hrun y w hle with ⟨b, u', _, he', hchar⟩
        have ⟨hval, _⟩ := evalW_deterministic (hew u le_rfl) (he' u' le_rfl)
        injection hval with hb
        exact (hchar.mp hb.symm).2
      · exfalso
        have hisT : EvalTo (.unary .isTally (.var 0)) [y, w] [isTallyWord y] (1 + (y.length + 1)) := by
          simpa [evalWUnOp, wUnOpCost] using evalTo_unary (op := .isTally) (evalTo_var 0 [y, w])
        cases hty : isTallyWord y with
        | false =>
          have hite := evalTo_ite_false
            (t := .ite (.binary .eqWord (.unary .toUnaryLen (.var 1)) (.var 0))
              (call1 pS (.var 1)) (.const [false]))
            hisT (by simp [hty]) (evalTo_const [false] [y, w])
          have ⟨hval, _⟩ := evalW_deterministic (hew u le_rfl) (hite _ le_rfl)
          cases hval
        | true =>
          have htoU : EvalTo (.unary .toUnaryLen (.var 1)) [y, w] (tally w.length) (1 + (w.length + 1)) := by
            simpa [evalWUnOp, wUnOpCost] using evalTo_unary (op := .toUnaryLen) (evalTo_var 1 [y, w])
          have heqE := evalTo_binary (op := .eqWord) htoU (evalTo_var 0 [y, w])
          have hne : tally w.length ≠ y := fun heq => by
            have := congrArg List.length heq; simp at this; omega
          have hi2 := evalTo_ite_false (t := call1 pS (.var 1)) heqE
            (by simp [evalWBinOp, beq_false_of_ne hne]) (evalTo_const [false] [y, w])
          have hi1 := evalTo_ite_true (f := .const [false]) hisT (by simp [hty]) hi2
          have ⟨hval, _⟩ := evalW_deterministic (hew u le_rfl) (hi1 _ le_rfl)
          cases hval
    have ⟨hl₁, hS₁⟩ := hacc w₁ u₁ hw₁ he₁
    have ⟨hl₂, hS₂⟩ := hacc w₂ u₂ hw₂ he₂
    exact oneSparse_eq_of_mem h1 hl₁ hS₁ hl₂ hS₂

/-- For every `1`-sparse language `S ∈ InP`, `oneBitTally S` belongs to `InUP`. -/
theorem oneBitTally_inUP {S : Lang} (h1 : IsOneSparse S) (hP : InP S) :
    InUP (oneBitTally S) := by
  rcases hP with ⟨c, d, pS, hpS⟩
  let vProg : WProg :=
    .ite (.unary .isTally (.var 0))
      (.letE (call1 progDec2 (.var 0))
        (.letE (.unary .fstW (.var 0))
          (.letE (.unary .sndW (.var 1))
            (.ite (call2 progLenLe (.unary (.consBit true) (.var 0)) (.var 1))
              (.ite (.binary .eqWord (.unary .toUnaryLen (.var 4)) (.var 1))
                (.ite (call1 pS (.var 4))
                  (.unary .headBit (.loopBits (.var 0) (.var 4) (.unary .tailW (.var 1))))
                  (.const [false]))
                (.const [false]))
              (.const [false])))))
      (.const [false])
  have hrun : ∀ (y w : Word), w.length ≤ y.length + 1 →
      ∃ (b : Bool) (u : Nat), u ≤ (c + 120) * (y.length + 1) ^ (d + 2) ∧
        EvalTo vProg [y, w] [b] u ∧
        (b = true ↔ isTallyWord y = true ∧ (dec2 y.length).2 < (dec2 y.length).1 ∧
          w.length = (dec2 y.length).1 ∧ S w = true ∧ w.getD (dec2 y.length).2 false = true) := by
    intro y w hw
    set p := dec2 y.length
    set n := p.1
    set j := p.2
    have hn_le : n ≤ y.length := dec2_fst_le y.length
    have hj_le : j ≤ y.length := dec2_snd_le y.length
    have h1p : 1 ≤ (y.length + 1) ^ (d + 2) := Nat.one_le_pow _ _ (by omega)
    have hlin : y.length + 1 ≤ (y.length + 1) ^ (d + 2) := Nat.le_self_pow (by omega) _
    have hsq : (y.length + 1) ^ 2 ≤ (y.length + 1) ^ (d + 2) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    have hdist : (c + 120) * (y.length + 1) ^ (d + 2) =
        c * (y.length + 1) ^ (d + 2) + 120 * (y.length + 1) ^ (d + 2) := by ring
    have hisT : EvalTo (.unary .isTally (.var 0)) [y, w] [isTallyWord y] (1 + (y.length + 1)) := by
      simpa [evalWUnOp, wUnOpCost] using evalTo_unary (op := .isTally) (evalTo_var 0 [y, w])
    cases hty : isTallyWord y with
    | false =>
      have hite := evalTo_ite_false
        (t := .letE (call1 progDec2 (.var 0))
          (.letE (.unary .fstW (.var 0))
            (.letE (.unary .sndW (.var 1))
              (.ite (call2 progLenLe (.unary (.consBit true) (.var 0)) (.var 1))
                (.ite (.binary .eqWord (.unary .toUnaryLen (.var 4)) (.var 1))
                  (.ite (call1 pS (.var 4))
                    (.unary .headBit (.loopBits (.var 0) (.var 4) (.unary .tailW (.var 1))))
                    (.const [false]))
                  (.const [false]))
                (.const [false])))))
        hisT (by simp [hty]) (evalTo_const [false] [y, w])
      refine ⟨false, _, ?_, hite, by simp⟩
      simp only [List.length_singleton]; omega
    | true =>
      rcases evalTo_progDec2 y with ⟨uD, huD, heD⟩
      have hcallD := evalTo_call1 (evalTo_var 0 [y, w]) heD
      set pW := pairWord (tally n) (tally j)
      have hpW_l : pW.length = 2 * n + j + 1 := by simp [pW, pairWord_length]
      set e1 := [pW, y, w]
      have hfst : EvalTo (.unary .fstW (.var 0)) e1 (tally n) (1 + (pW.length + 1)) := by
        simpa [evalWUnOp, wUnOpCost, e1, pW] using evalTo_unary (op := .fstW) (evalTo_var 0 e1)
      set e2 := tally n :: e1
      have hsnd : EvalTo (.unary .sndW (.var 1)) e2 (tally j) (1 + (pW.length + 1)) := by
        simpa [evalWUnOp, wUnOpCost, e2, e1, pW] using evalTo_unary (op := .sndW) (evalTo_var 1 e2)
      set e3 := tally j :: e2
      have hj1 : EvalTo (.unary (.consBit true) (.var 0)) e3 (tally (j + 1)) (1 + 1) := by
        have htl : true :: tally j = tally (j + 1) := rfl
        simpa [evalWUnOp, wUnOpCost, e3, htl] using evalTo_unary (op := .consBit true) (evalTo_var 0 e3)
      have hchkJ := evalTo_call2 hj1 (evalTo_var 1 e3) (evalTo_progLenLe_exact (tally (j + 1)) (tally n))
      by_cases hjn : j < n
      · have htoU : EvalTo (.unary .toUnaryLen (.var 4)) e3 (tally w.length) (1 + (w.length + 1)) := by
          simpa [evalWUnOp, wUnOpCost, e3, e2, e1] using evalTo_unary (op := .toUnaryLen) (evalTo_var 4 e3)
        have heqE := evalTo_binary (op := .eqWord) htoU (evalTo_var 1 e3)
        have heq_iff : (tally w.length == tally n) = decide (w.length = n) := by
          by_cases h : w.length = n
          · simp [h]
          · have hne : tally w.length ≠ tally n := fun heq => h (by simpa using congrArg List.length heq)
            simp [h, beq_false_of_ne hne]
        by_cases hwl : w.length = n
        · rcases hpS w with ⟨uS, huS, heS⟩
          dsimp only at huS heS
          have hcallS := evalTo_call1 (evalTo_var 4 e3) heS
          have huS_le : uS ≤ c * (y.length + 1) ^ (d + 2) := by
            rw [hwl] at huS
            have h1 : (n + 1) ^ d ≤ (y.length + 1) ^ (d + 2) :=
              le_trans (Nat.pow_le_pow_left (by omega) d) (Nat.pow_le_pow_right (by omega) (by omega))
            exact le_trans huS (Nat.mul_le_mul_left c h1)
          cases hSw : S w with
          | true =>
            rw [hSw] at hcallS
            have hdrop := evalLoop_dropTail (tally j) e3 w
            have hlp := evalTo_loopBits (evalTo_var 0 e3) (evalTo_var 4 e3)
              (by simpa [e3, e2, e1, tally_length] using hdrop)
            have hhead := evalTo_unary (op := .headBit) hlp
            have hhead_eq : evalWUnOp .headBit (w.drop j) = [w.getD j false] := by
              have hne : w.drop j ≠ [] := by
                intro h; have := congrArg List.length h; simp at this; omega
              cases hd : w.drop j with
              | nil => exact absurd hd hne
              | cons b bs =>
                have hget : w.getD j false = b := by
                  have h0 : (w.drop j)[0]? = some b := by rw [hd]; rfl
                  rw [List.getElem?_drop, Nat.add_zero] at h0
                  rw [List.getD_eq_getElem?_getD, h0]; rfl
                simp only [evalWUnOp, hget]
            have hi3 := evalTo_ite_true (f := .const [false]) hcallS rfl
              (by simpa [hhead_eq] using hhead)
            have hi2 := evalTo_ite_true (f := .const [false]) heqE
              (by simp [evalWBinOp, e3, e2, hwl]) hi3
            have hi1 := evalTo_ite_true (f := .const [false]) hchkJ
              (by simp [tally_length, show j + 1 ≤ n by omega]) hi2
            have hlet := evalTo_letE hcallD (evalTo_letE hfst (evalTo_letE hsnd hi1))
            have hfull := evalTo_ite_true (f := .const [false]) hisT (by simp [hty]) hlet
            refine ⟨w.getD j false, _, ?_, hfull, ?_⟩
            · simp only [wBinOpCost, wUnOpCost, e3, e2, e1, tally_length, List.getD_cons_zero,
                List.getD_cons_succ]
              omega
            · simp [hjn, hwl, n, j, p]
          | false =>
            rw [hSw] at hcallS
            have hi3 := evalTo_ite_false
              (t := .unary .headBit (.loopBits (.var 0) (.var 4) (.unary .tailW (.var 1))))
              hcallS rfl (evalTo_const [false] e3)
            have hi2 := evalTo_ite_true (f := .const [false]) heqE
              (by simp [evalWBinOp, e3, e2, hwl]) hi3
            have hi1 := evalTo_ite_true (f := .const [false]) hchkJ
              (by simp [tally_length, show j + 1 ≤ n by omega]) hi2
            have hlet := evalTo_letE hcallD (evalTo_letE hfst (evalTo_letE hsnd hi1))
            have hfull := evalTo_ite_true (f := .const [false]) hisT (by simp [hty]) hlet
            refine ⟨false, _, ?_, hfull, ?_⟩
            · simp only [wBinOpCost, e3, e2, e1, tally_length, List.getD_cons_zero,
                List.getD_cons_succ, List.length_singleton]
              omega
            · simp
        · have hi2 := evalTo_ite_false
            (t := .ite (call1 pS (.var 4))
              (.unary .headBit (.loopBits (.var 0) (.var 4) (.unary .tailW (.var 1))))
              (.const [false]))
            heqE (by simp [evalWBinOp, e3, e2, heq_iff, hwl]) (evalTo_const [false] e3)
          have hi1 := evalTo_ite_true (f := .const [false]) hchkJ
            (by simp [tally_length, show j + 1 ≤ n by omega]) hi2
          have hlet := evalTo_letE hcallD (evalTo_letE hfst (evalTo_letE hsnd hi1))
          have hfull := evalTo_ite_true (f := .const [false]) hisT (by simp [hty]) hlet
          refine ⟨false, _, ?_, hfull, ?_⟩
          · simp only [wBinOpCost, e3, e2, e1, tally_length, List.getD_cons_zero,
              List.getD_cons_succ, List.length_singleton]
            omega
          · simp [hwl, n, p]
      · have hi1 := evalTo_ite_false
          (t := .ite (.binary .eqWord (.unary .toUnaryLen (.var 4)) (.var 1))
            (.ite (call1 pS (.var 4))
              (.unary .headBit (.loopBits (.var 0) (.var 4) (.unary .tailW (.var 1))))
              (.const [false]))
            (.const [false]))
          hchkJ (by simp [tally_length, show ¬ j + 1 ≤ n by omega]) (evalTo_const [false] e3)
        have hlet := evalTo_letE hcallD (evalTo_letE hfst (evalTo_letE hsnd hi1))
        have hfull := evalTo_ite_true (f := .const [false]) hisT (by simp [hty]) hlet
        refine ⟨false, _, ?_, hfull, ?_⟩
        · simp only [e3, e2, e1, tally_length, List.getD_cons_zero,
            List.getD_cons_succ, List.length_singleton]
          omega
        · simp [hjn, n, j, p]
  refine ⟨1, 1, c + 120, d + 2, vProg, fun y w hw => ?_, fun y => ?_, fun y w₁ w₂ hw₁ hw₂ h₁ h₂ => ?_⟩
  · rcases hrun y w (by simpa using hw) with ⟨b, u, hu, he, _⟩
    exact ⟨b, u, hu, he⟩
  · constructor
    · intro hB
      simp only [oneBitTally, Bool.and_eq_true, decide_eq_true_eq] at hB
      rcases hB with ⟨hty, hjn, hpos, hbit⟩
      have hne : sliceEq S (dec2 y.length).1 ≠ [] := by
        intro hnil
        have h0 : censusEq S (dec2 y.length).1 = 0 := by simp [censusEq, hnil]
        omega
      cases hs : sliceEq S (dec2 y.length).1 with
      | nil => exact absurd hs hne
      | cons w _ =>
        have hm : w ∈ sliceEq S (dec2 y.length).1 := by rw [hs]; exact List.mem_cons_self
        have ⟨hwl, hSw⟩ := (mem_sliceEq S (dec2 y.length).1 w).mp hm
        rw [hs, List.getD_cons_zero] at hbit
        have hw_le : w.length ≤ y.length + 1 := by
          have := dec2_fst_le y.length; omega
        rcases hrun y w hw_le with ⟨b, u, hu, he, hchar⟩
        have hb : b = true := hchar.mpr ⟨hty, hjn, hwl, hSw, hbit⟩
        subst hb
        exact ⟨w, by simp [hw_le], u, hu, he⟩
    · rintro ⟨w, hw, u, _, he⟩
      rcases hrun y w (by simpa using hw) with ⟨b, u', _, he', hchar⟩
      have ⟨hval, _⟩ := evalW_deterministic (he u le_rfl) (he' u' le_rfl)
      injection hval with hb
      rcases hchar.mp hb.symm with ⟨hty, hjn, hwl, hSw, hbit⟩
      have hs : sliceEq S (dec2 y.length).1 = [w] := oneSparse_sliceEq_eq_singleton h1 hwl hSw
      dsimp only [oneBitTally]
      rw [hty]
      simp only [censusEq, hs, List.length_singleton, List.getD_cons_zero]
      simp only [hjn, le_refl, hbit, and_self, decide_true, Bool.and_self]
  · rcases h₁ with ⟨u₁, _, he₁⟩
    rcases h₂ with ⟨u₂, _, he₂⟩
    rcases hrun y w₁ (by simpa using hw₁) with ⟨b₁, u₁', _, he₁', hchar₁⟩
    rcases hrun y w₂ (by simpa using hw₂) with ⟨b₂, u₂', _, he₂', hchar₂⟩
    have ⟨hv₁, _⟩ := evalW_deterministic (he₁ u₁ le_rfl) (he₁' u₁' le_rfl)
    have ⟨hv₂, _⟩ := evalW_deterministic (he₂ u₂ le_rfl) (he₂' u₂' le_rfl)
    injection hv₁ with hb₁
    injection hv₂ with hb₂
    rcases hchar₁.mp hb₁.symm with ⟨_, _, hwl₁, hSw₁, _⟩
    rcases hchar₂.mp hb₂.symm with ⟨_, _, hwl₂, hSw₂, _⟩
    exact oneSparse_eq_of_mem h1 hwl₁ hSw₁ hwl₂ hSw₂

/-- Loop body reconstructing the unique `k`-bit word of a `1`-sparse language from `oneBitTally S`. -/
def progOneWordStep (pBit : WProg) : WProg :=
  .letE (.unary .fstW (.var 1))
    (.letE (.unary .tailW (.unary .sndW (.var 2)))
      (.letE (call1 pBit (call1 progEnc2 (.binary .pairW (.var 4) (.var 0))))
        (.binary .pairW
          (.ite (.var 0) (.unary (.consBit true) (.var 2)) (.unary (.consBit false) (.var 2)))
          (.var 1))))

/-- `WProg` reconstructing the unique length-`k` word of a `1`-sparse language `S` on `[tally k]`
given a decider `pBit` for `oneBitTally S`. -/
def progOneWord (pBit : WProg) : WProg :=
  .unary .fstW
    (.loopBits (.var 0) (.binary .pairW (.const []) (.var 0)) (progOneWordStep pBit))

/-- Loop body for `progPrintOneSparse pEx pBit`: steps `k` downward from `n` to `0`, prepending
the reconstructed unique length-`k` word whenever `pEx (tally k) = [true]`. -/
def progPrintOneSparseStep (pEx pBit : WProg) : WProg :=
  .letE (.unary .fstW (.var 1))
    (.letE (.unary .tailW (.unary .sndW (.var 2)))
      (.ite (call1 pEx (.var 0))
        (.binary .pairW (.binary .pairW (call1 (progOneWord pBit) (.var 0)) (.var 1)) (.var 0))
        (.binary .pairW (.var 1) (.var 0))))

/-- `WProg` printing `encodeWordList (sliceLe S n)` for any `1`-sparse language `S` given deciders
`pEx` for `oneExistsTally S` and `pBit` for `oneBitTally S`. -/
def progPrintOneSparse (pEx pBit : WProg) : WProg :=
  .unary .fstW
    (.loopBits (.unary (.consBit true) (.var 0))
      (.binary .pairW (.const []) (.unary (.consBit true) (.var 0)))
      (progPrintOneSparseStep pEx pBit))

/-- Forward direction of Flagship Theorem 2:
if `TALLY ∩ UP ⊆ P`, then every `1`-sparse language in `P` is `P`-printable. -/
theorem tallyUP_subset_P_implies_oneSparseP_pPrintable
    (hTallyUP : ∀ T : Lang, IsTally T → InUP T → InP T) :
    ∀ S : Lang, IsOneSparse S → InP S → IsPPrintable S := by
  intro S h1 hP
  rcases hTallyUP _ (isTally_oneExistsTally S) (oneExistsTally_inUP h1 hP) with ⟨c1, d1, pEx, hpEx⟩
  rcases hTallyUP _ (isTally_oneBitTally S) (oneBitTally_inUP h1 hP) with ⟨c2, d2, pBit, hpBit⟩
  -- Step 1: Evaluate `progOneWord pBit` on `[tally k]` when `sliceEq S k = [w]`.
  have hWord : ∀ (k : Nat) (w : Word), sliceEq S k = [w] →
      ∃ u ≤ (k + 1) * (c2 * ((2 * k + 1) ^ 2 + 1) ^ d2 + 40 * (2 * k + 1) ^ 3 + 120) + 20,
        EvalTo (progOneWord pBit) [tally k] w u := by
    intro k w hsw
    have hwl : w.length = k := ((mem_sliceEq S k w).mp (by rw [hsw]; exact List.mem_cons_self)).1
    have hloop : ∀ (r : Nat) (suf : Word), r + suf.length = k →
        ∃ u ≤ r * (c2 * ((2 * k + 1) ^ 2 + 1) ^ d2 + 40 * (2 * k + 1) ^ 3 + 120),
          EvalLoopTo (tally r) (progOneWordStep pBit) [tally k]
            (pairWord suf (tally r))
            (pairWord ((List.range r).map (fun j => w.getD j false) ++ suf) []) u := by
      intro r
      induction r with
      | zero =>
        intro suf _
        refine ⟨0, by simp, ?_⟩
        have h0 : tally 0 = [] := rfl
        rw [h0]; simpa using evalLoopTo_nil _ _ _
      | succ r ih =>
        intro suf hrs
        set acc := pairWord suf (tally (r + 1))
        have hacc_l : acc.length = 2 * suf.length + (r + 1) + 1 := by simp [acc, pairWord_length]
        set e0 := [true] :: acc :: [tally k]
        have hfst : EvalTo (.unary .fstW (.var 1)) e0 suf (1 + (acc.length + 1)) := by
          simpa [evalWUnOp, wUnOpCost, e0, acc] using evalTo_unary (op := .fstW) (evalTo_var 1 e0)
        set e1 := suf :: e0
        have hsnd : EvalTo (.unary .sndW (.var 2)) e1 (tally (r + 1)) (1 + (acc.length + 1)) := by
          simpa [evalWUnOp, wUnOpCost, e1, e0, acc] using evalTo_unary (op := .sndW) (evalTo_var 2 e1)
        have htlR : EvalTo (.unary .tailW (.unary .sndW (.var 2))) e1 (tally r)
            (1 + (acc.length + 1) + 1) := by
          have htl : (tally (r + 1)).tail = tally r := rfl
          simpa [evalWUnOp, wUnOpCost, htl] using evalTo_unary (op := .tailW) hsnd
        set e2 := tally r :: e1
        have hpQ := evalTo_binary (op := .pairW) (evalTo_var 4 e2) (evalTo_var 0 e2)
        rcases evalTo_progEnc2 k r with ⟨uE, huE, heE⟩
        have hcallE := evalTo_call1 (by simpa [evalWBinOp, e2, e1, e0] using hpQ) heE
        rcases hpBit (tally (enc2 k r)) with ⟨uB, huB, heB⟩
        dsimp only at huB heB
        have hcallB := evalTo_call1 hcallE heB
        have hbit_eq : oneBitTally S (tally (enc2 k r)) = w.getD r false := by
          have hrk : r < k := by omega
          simp [oneBitTally, censusEq, hsw, hrk]
        rw [hbit_eq] at hcallB
        set b := w.getD r false
        set e3 := [b] :: e2
        have hconsB : EvalTo (.ite (.var 0) (.unary (.consBit true) (.var 2))
            (.unary (.consBit false) (.var 2))) e3 (b :: suf) (1 + (1 + 1) + 1) := by
          cases hb : b with
          | true =>
            have h1 : EvalTo (.unary (.consBit true) (.var 2)) e3 (true :: suf) (1 + 1) := by
              simpa [evalWUnOp, wUnOpCost, e3, e2, e1] using
                evalTo_unary (op := .consBit true) (evalTo_var 2 e3)
            exact evalTo_ite_true (f := .unary (.consBit false) (.var 2))
              (by simpa [e3, hb] using evalTo_var 0 e3) rfl h1
          | false =>
            have h1 : EvalTo (.unary (.consBit false) (.var 2)) e3 (false :: suf) (1 + 1) := by
              simpa [evalWUnOp, wUnOpCost, e3, e2, e1] using
                evalTo_unary (op := .consBit false) (evalTo_var 2 e3)
            exact evalTo_ite_false (t := .unary (.consBit true) (.var 2))
              (by simpa [e3, hb] using evalTo_var 0 e3) rfl h1
        have hpairO := evalTo_binary (op := .pairW) hconsB (evalTo_var 1 e3)
        have hstep := evalTo_letE hfst (evalTo_letE htlR (evalTo_letE hcallB hpairO))
        rcases ih (b :: suf) (by simp; omega) with ⟨uR, huR, hrest⟩
        have hlist_eq : (List.range (r + 1)).map (fun j => w.getD j false) ++ suf =
            (List.range r).map (fun j => w.getD j false) ++ (b :: suf) := by
          simp [List.range_succ, b]
        have htl : tally (r + 1) = true :: tally r := rfl
        rw [htl, hlist_eq]
        refine ⟨_, ?_, evalLoopTo_cons
          (by simpa [progOneWordStep, evalWBinOp, e3, e2, e1, e0, acc] using hstep) hrest⟩
        have henc_le : enc2 k r ≤ (2 * k + 1) ^ 2 :=
          le_trans (enc2_le k r) (Nat.pow_le_pow_left (by omega) 2)
        have huB_le : uB ≤ c2 * ((2 * k + 1) ^ 2 + 1) ^ d2 := by
          simp only [tally_length] at huB
          exact le_trans huB (Nat.mul_le_mul_left c2 (Nat.pow_le_pow_left (by omega) d2))
        have huE_le : uE ≤ 30 * (2 * k + 1) ^ 3 + 30 := by
          have := Nat.pow_le_pow_left (show k + r + 1 ≤ 2 * k + 1 by omega) 3; omega
        have hcube : 2 * k + 1 ≤ (2 * k + 1) ^ 3 := Nat.le_self_pow (by omega) _
        have hdist : (r + 1) * (c2 * ((2 * k + 1) ^ 2 + 1) ^ d2 + 40 * (2 * k + 1) ^ 3 + 120) =
            r * (c2 * ((2 * k + 1) ^ 2 + 1) ^ d2 + 40 * (2 * k + 1) ^ 3 + 120) +
              (c2 * ((2 * k + 1) ^ 2 + 1) ^ d2 + 40 * (2 * k + 1) ^ 3 + 120) := by rw [Nat.succ_mul]
        simp only [wBinOpCost, tally_length, List.length_cons]
        omega
    have hinit := evalTo_binary (op := .pairW) (evalTo_const [] [tally k]) (evalTo_var 0 [tally k])
    rcases hloop k [] (by simp) with ⟨uL, huL, hlp⟩
    have hmap_w : (List.range k).map (fun j => w.getD j false) ++ [] = w := by
      simp only [List.append_nil, ← hwl]
      exact list_range_map_getD false w
    rw [hmap_w] at hlp
    have hlp' := evalTo_loopBits (evalTo_var 0 [tally k]) (by simpa [evalWBinOp] using hinit) hlp
    have hout := evalTo_unary (op := .fstW) hlp'
    refine ⟨_, ?_, by simpa [progOneWord, evalWUnOp, wUnOpCost] using hout⟩
    have hcube : 2 * k + 1 ≤ (2 * k + 1) ^ 3 := Nat.le_self_pow (by omega) _
    have hdist : (k + 1) * (c2 * ((2 * k + 1) ^ 2 + 1) ^ d2 + 40 * (2 * k + 1) ^ 3 + 120) =
        k * (c2 * ((2 * k + 1) ^ 2 + 1) ^ d2 + 40 * (2 * k + 1) ^ 3 + 120) +
          (c2 * ((2 * k + 1) ^ 2 + 1) ^ d2 + 40 * (2 * k + 1) ^ 3 + 120) := by rw [Nat.succ_mul]
    simp only [wBinOpCost, tally_length, List.length_nil, hwl]
    omega
  -- Step 2: Evaluate `progPrintOneSparse pEx pBit` on `[tally n]`.
  set D := 2 * max d1 d2 + 5
  set C := c1 + c2 * 9 ^ d2 + 600
  refine ⟨progPrintOneSparse pEx pBit, C + 200, D + 1, fun n => ?_⟩
  set M := (n + 1) ^ D
  have hM1 : 1 ≤ M := Nat.one_le_pow _ _ (by omega)
  have hM_lin : n + 1 ≤ M := Nat.le_self_pow (by simp only [D]; omega) _
  have hM_sq : (n + 1) ^ 2 ≤ M := Nat.pow_le_pow_right (by omega) (by simp only [D]; omega)
  have hM_cu : (n + 1) ^ 3 ≤ M := Nat.pow_le_pow_right (by omega) (by simp only [D]; omega)
  have hM_d1 : (n + 1) ^ d1 ≤ M := Nat.pow_le_pow_right (by omega) (by simp only [D]; omega)
  have hM_2d2 : (n + 1) ^ (2 * d2 + 1) ≤ M := Nat.pow_le_pow_right (by omega) (by simp only [D]; omega)
  have hloop : ∀ (k : Nat) (suf : List Word), k ≤ n + 1 →
      (encodeWordList suf).length ≤ (n + 1 - k) * (2 * n + 1) →
      ∃ u ≤ k * (C * M),
        EvalLoopTo (tally k) (progPrintOneSparseStep pEx pBit) [tally n]
          (pairWord (encodeWordList suf) (tally k))
          (pairWord (encodeWordList ((List.range k).flatMap (sliceEq S) ++ suf)) []) u := by
    intro k
    induction k with
    | zero =>
      intro suf _ _
      refine ⟨0, by simp, ?_⟩
      have h0 : tally 0 = [] := rfl
      rw [h0]; simpa using evalLoopTo_nil _ _ _
    | succ k ih =>
      intro suf hk_le hsuf_l
      set enc := encodeWordList suf
      set acc := pairWord enc (tally (k + 1))
      have hacc_l : acc.length = 2 * enc.length + (k + 1) + 1 := by simp [acc, pairWord_length]
      set e0 := [true] :: acc :: [tally n]
      have hfst : EvalTo (.unary .fstW (.var 1)) e0 enc (1 + (acc.length + 1)) := by
        simpa [evalWUnOp, wUnOpCost, e0, acc] using evalTo_unary (op := .fstW) (evalTo_var 1 e0)
      set e1 := enc :: e0
      have hsnd : EvalTo (.unary .sndW (.var 2)) e1 (tally (k + 1)) (1 + (acc.length + 1)) := by
        simpa [evalWUnOp, wUnOpCost, e1, e0, acc] using evalTo_unary (op := .sndW) (evalTo_var 2 e1)
      have htlK : EvalTo (.unary .tailW (.unary .sndW (.var 2))) e1 (tally k)
          (1 + (acc.length + 1) + 1) := by
        have htl : (tally (k + 1)).tail = tally k := rfl
        simpa [evalWUnOp, wUnOpCost, htl] using evalTo_unary (op := .tailW) hsnd
      set e2 := tally k :: e1
      rcases hpEx (tally k) with ⟨uEx, huEx, heEx⟩
      dsimp only at huEx heEx
      have hcallEx := evalTo_call1 (evalTo_var 0 e2) heEx
      have huEx_M : uEx ≤ c1 * M := by
        simp only [tally_length] at huEx
        exact le_trans huEx (Nat.mul_le_mul_left c1 (le_trans (Nat.pow_le_pow_left (by omega) d1) hM_d1))
      have henc_M : enc.length ≤ 3 * M := by
        have : (n + 1 - (k + 1)) * (2 * n + 1) ≤ (n + 1) * (2 * (n + 1)) :=
          Nat.mul_le_mul (by omega) (by omega)
        have h2 : (n + 1) * (2 * (n + 1)) = 2 * (n + 1) ^ 2 := by ring
        omega
      have hdistK : (k + 1) * (C * M) = k * (C * M) + C * M := by rw [Nat.succ_mul]
      have hdistC : C * M = c1 * M + c2 * 9 ^ d2 * M + 600 * M := by simp only [C]; ring
      have hlist_eq : (List.range (k + 1)).flatMap (sliceEq S) ++ suf =
          (List.range k).flatMap (sliceEq S) ++ (sliceEq S k ++ suf) := by
        simp [List.range_succ, List.flatMap_append, List.append_assoc]
      have htl : tally (k + 1) = true :: tally k := rfl
      cases hEx : oneExistsTally S (tally k) with
      | true =>
        rw [hEx] at hcallEx
        have hpos : 1 ≤ censusEq S k := by simpa [oneExistsTally] using hEx
        have hne : sliceEq S k ≠ [] := by
          intro hnil
          have h0 : censusEq S k = 0 := by simp [censusEq, hnil]
          omega
        cases hsw : sliceEq S k with
        | nil => exact absurd hsw hne
        | cons wk tl =>
          have htl_nil : tl = [] := by
            have hle := h1 k
            simp [censusEq, hsw] at hle
            exact hle
          subst htl_nil
          have hwk_l : wk.length = k :=
            ((mem_sliceEq S k wk).mp (by rw [hsw]; exact List.mem_cons_self)).1
          rcases hWord k wk hsw with ⟨uW, huW, heW⟩
          have hcallW := evalTo_call1 (evalTo_var 0 e2) heW
          have hconsE := evalTo_binary (op := .pairW) hcallW (evalTo_var 1 e2)
          have hpairO := evalTo_binary (op := .pairW) hconsE (evalTo_var 0 e2)
          have hite := evalTo_ite_true (f := .binary .pairW (.var 1) (.var 0)) hcallEx rfl hpairO
          have hstep := evalTo_letE hfst (evalTo_letE htlK hite)
          have hsuf_next : (encodeWordList (sliceEq S k ++ suf)).length ≤ (n + 1 - k) * (2 * n + 1) := by
            rw [hsw, List.singleton_append, encodeWordList, pairWord_length, hwk_l]
            have hsub : n + 1 - k = n + 1 - (k + 1) + 1 := by omega
            rw [hsub, Nat.add_mul, Nat.one_mul]
            simp only [enc] at hsuf_l
            omega
          rcases ih (sliceEq S k ++ suf) (by omega) hsuf_next with ⟨uR, huR, hrest⟩
          rw [htl, hlist_eq]
          refine ⟨_, ?_, evalLoopTo_cons
            (by simpa [progPrintOneSparseStep, evalWBinOp, e2, e1, e0, acc, enc, hsw, encodeWordList]
              using hstep) hrest⟩
          have h2k_sq : (2 * k + 1) ^ 2 + 1 ≤ 9 * (n + 1) ^ 2 := by
            have : 2 * k + 1 ≤ 2 * (n + 1) := by omega
            have h1 : (2 * k + 1) ^ 2 ≤ (2 * (n + 1)) ^ 2 := Nat.pow_le_pow_left this 2
            have h2 : (2 * (n + 1)) ^ 2 = 4 * (n + 1) ^ 2 := by ring
            have h3 : 1 ≤ (n + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
            omega
          have huW_M : uW ≤ c2 * 9 ^ d2 * M + 480 * M := by
            have hd2_b : ((2 * k + 1) ^ 2 + 1) ^ d2 ≤ 9 ^ d2 * (n + 1) ^ (2 * d2) := by
              calc ((2 * k + 1) ^ 2 + 1) ^ d2 ≤ (9 * (n + 1) ^ 2) ^ d2 := Nat.pow_le_pow_left h2k_sq d2
                _ = 9 ^ d2 * ((n + 1) ^ 2) ^ d2 := Nat.mul_pow _ _ _
                _ = 9 ^ d2 * (n + 1) ^ (2 * d2) := by rw [← pow_mul (n + 1) 2 d2]
            have hterm1 : (k + 1) * (c2 * ((2 * k + 1) ^ 2 + 1) ^ d2) ≤ c2 * 9 ^ d2 * M := by
              calc (k + 1) * (c2 * ((2 * k + 1) ^ 2 + 1) ^ d2)
                  ≤ (n + 1) * (c2 * (9 ^ d2 * (n + 1) ^ (2 * d2))) :=
                    Nat.mul_le_mul (by omega) (Nat.mul_le_mul_left c2 hd2_b)
                _ = c2 * 9 ^ d2 * ((n + 1) ^ (2 * d2) * (n + 1)) := by ring
                _ = c2 * 9 ^ d2 * (n + 1) ^ (2 * d2 + 1) := by rw [← pow_succ]
                _ ≤ c2 * 9 ^ d2 * M := Nat.mul_le_mul_left _ hM_2d2
            have hterm2 : (k + 1) * (40 * (2 * k + 1) ^ 3 + 120) ≤ 450 * M := by
              have h2k : (2 * k + 1) ^ 3 ≤ 8 * (n + 1) ^ 3 := by
                have h1 : (2 * k + 1) ^ 3 ≤ (2 * (n + 1)) ^ 3 := Nat.pow_le_pow_left (by omega) 3
                have h2 : (2 * (n + 1)) ^ 3 = 8 * (n + 1) ^ 3 := by ring
                omega
              have h4 : (n + 1) ^ 4 ≤ M := Nat.pow_le_pow_right (by omega) (by simp only [D]; omega)
              have h14 : 1 ≤ (n + 1) ^ 3 := Nat.one_le_pow _ _ (by omega)
              have hprod : (k + 1) * (40 * (2 * k + 1) ^ 3 + 120) ≤
                  (n + 1) * (450 * (n + 1) ^ 3) := by
                apply Nat.mul_le_mul (by omega)
                omega
              have hring : (n + 1) * (450 * (n + 1) ^ 3) = 450 * (n + 1) ^ 4 := by ring
              have h450 : 450 * (n + 1) ^ 4 ≤ 450 * M := Nat.mul_le_mul_left 450 h4
              omega
            have hdistW : (k + 1) * (c2 * ((2 * k + 1) ^ 2 + 1) ^ d2 + 40 * (2 * k + 1) ^ 3 + 120) =
                (k + 1) * (c2 * ((2 * k + 1) ^ 2 + 1) ^ d2) +
                  (k + 1) * (40 * (2 * k + 1) ^ 3 + 120) := by ring
            omega
          have henc_rfl : (encodeWordList suf).length = enc.length := rfl
          simp only [wBinOpCost, pairWord_length, tally_length, hwk_l, henc_rfl]
          omega
      | false =>
        rw [hEx] at hcallEx
        have hsw : sliceEq S k = [] := by
          have h0 : censusEq S k = 0 := by
            by_contra hne
            have : oneExistsTally S (tally k) = true := by simp [oneExistsTally]; omega
            rw [hEx] at this; cases this
          exact List.eq_nil_of_length_eq_zero h0
        have hpairO := evalTo_binary (op := .pairW) (evalTo_var 1 e2) (evalTo_var 0 e2)
        have hite := evalTo_ite_false
          (t := .binary .pairW (.binary .pairW (call1 (progOneWord pBit) (.var 0)) (.var 1)) (.var 0))
          hcallEx rfl hpairO
        have hstep := evalTo_letE hfst (evalTo_letE htlK hite)
        have hsuf_next : (encodeWordList (sliceEq S k ++ suf)).length ≤ (n + 1 - k) * (2 * n + 1) := by
          rw [hsw, List.nil_append]
          exact le_trans hsuf_l (Nat.mul_le_mul_right _ (by omega))
        rcases ih (sliceEq S k ++ suf) (by omega) hsuf_next with ⟨uR, huR, hrest⟩
        rw [htl, hlist_eq]
        refine ⟨_, ?_, evalLoopTo_cons
          (by simpa [progPrintOneSparseStep, evalWBinOp, e2, e1, e0, acc, enc, hsw]
            using hstep) hrest⟩
        have henc_rfl : (encodeWordList suf).length = enc.length := rfl
        simp only [wBinOpCost, tally_length, henc_rfl]
        omega
  have htN1 : EvalTo (.unary (.consBit true) (.var 0)) [tally n] (tally (n + 1)) (1 + 1) := by
    have htl : true :: tally n = tally (n + 1) := rfl
    simpa [evalWUnOp, wUnOpCost, htl] using evalTo_unary (op := .consBit true) (evalTo_var 0 [tally n])
  have hinit := evalTo_binary (op := .pairW) (evalTo_const [] [tally n]) htN1
  rcases hloop (n + 1) [] le_rfl (by simp [encodeWordList]) with ⟨uL, huL, hlp⟩
  have hsl_eq : (List.range (n + 1)).flatMap (sliceEq S) ++ [] = sliceLe S n := by
    simp [sliceLe_eq_flatMap]
  rw [hsl_eq] at hlp
  have hlp' := evalTo_loopBits htN1 (by simpa [evalWBinOp, encodeWordList] using hinit) hlp
  have hout := evalTo_unary (op := .fstW) hlp'
  refine ⟨_, ?_, by simpa [progPrintOneSparse, evalWUnOp, wUnOpCost] using hout⟩
  have hfin_len : (encodeWordList (sliceLe S n)).length ≤ 3 * M := by
    have henc := encodeWordList_length_le (ws := sliceLe S n) (m := n)
      (fun w hw => ((mem_sliceLe S n w).mp hw).1)
    have h2 : (sliceLe S n).length ≤ n + 1 := by
      have haux : ∀ m : Nat, (sliceLe S m).length ≤ m + 1 := by
        intro m
        induction m with
        | zero =>
          have h0 : sliceLe S 0 = sliceEq S 0 := by simp [sliceLe, sliceEq, allWordsLe]
          have := h1 0
          simp only [censusEq] at this
          rw [h0]; omega
        | succ m ih =>
          rw [sliceLe_succ, List.length_append]
          have := h1 (m + 1)
          simp only [censusEq] at this
          omega
      exact haux n
    have h3 : (n + 1) * (2 * n + 1) ≤ 2 * (n + 1) ^ 2 := by nlinarith
    exact le_trans henc (le_trans (Nat.mul_le_mul_right _ h2) (by omega))
  have hpow : (n + 1) ^ (D + 1) = (n + 1) * M := by rw [pow_succ, mul_comm]
  rw [hpow]
  have hdist1 : (C + 200) * ((n + 1) * M) = (n + 1) * (C * M) + (n + 1) * (200 * M) := by ring
  have h200 : 200 * M ≤ (n + 1) * (200 * M) := Nat.le_mul_of_pos_left _ (by omega)
  simp only [wBinOpCost, tally_length, List.length_nil]
  omega

/-- Witness-graph language for a tally `UP` verifier `p` with witness bound `cw * (m + 1)^dw` and
time bound `cs * (m + 1)^ds`. Every accepted string has the fixed-length encoding
`pairWord (tally (cap - w.length)) (pairWord w (tally m))`, whose total length
`2 * (cw * (m + 1)^dw) + m + 2` is independent of `w.length` and strictly increasing in `m`. -/
def oneSparseWitnessLang (cw dw cs ds : Nat) (p : WProg) : Lang :=
  fun z =>
    let pad := fstWord z
    let rest := sndWord z
    let w := fstWord rest
    let tM := sndWord rest
    let m := tM.length
    let cap := cw * (m + 1) ^ dw
    isTallyWord tM && isTallyWord pad &&
      (z == pairWord pad (pairWord w tM)) &&
      decide (pad.length + w.length = cap) &&
      match evalW (cs * (m + 1) ^ ds) p [tM, w] with
      | some ([true], _) => true
      | _ => false

/-- Length formula for canonical padded witness encodings:
`2 * (cap - w.length) + 2 * w.length + m + 2 = 2 * cap + m + 2` whenever `w.length ≤ cap`. -/
theorem paddedWitness_length {cap m : Nat} {w : Word} (hw : w.length ≤ cap) :
    (pairWord (tally (cap - w.length)) (pairWord w (tally m))).length = 2 * cap + m + 2 := by
  simp only [pairWord_length, tally_length]
  omega

/-- For any unambiguous `InUP` verifier `p`, `oneSparseWitnessLang cw dw cs ds p` is `1`-sparse. -/
theorem oneSparseWitnessLang_isOneSparse {cw dw cs ds : Nat} {p : WProg}
    (huniq : ∀ x w₁ w₂ : Word, w₁.length ≤ cw * (x.length + 1) ^ dw →
      w₂.length ≤ cw * (x.length + 1) ^ dw →
      (∃ u₁ ≤ cs * (x.length + 1) ^ ds, EvalTo p [x, w₁] [true] u₁) →
      (∃ u₂ ≤ cs * (x.length + 1) ^ ds, EvalTo p [x, w₂] [true] u₂) → w₁ = w₂)
    (htot : ∀ x w : Word, w.length ≤ cw * (x.length + 1) ^ dw →
      ∃ (b : Bool) (u : Nat), u ≤ cs * (x.length + 1) ^ ds ∧ EvalTo p [x, w] [b] u) :
    IsOneSparse (oneSparseWitnessLang cw dw cs ds p) := by
  intro N
  have huniqZ : ∀ z₁ z₂ : Word, z₁.length = N → z₂.length = N →
      oneSparseWitnessLang cw dw cs ds p z₁ = true →
      oneSparseWitnessLang cw dw cs ds p z₂ = true → z₁ = z₂ := by
    intro z₁ z₂ hN₁ hN₂ hz₁ hz₂
    have parse : ∀ z, oneSparseWitnessLang cw dw cs ds p z = true →
        let pad := fstWord z; let w := fstWord (sndWord z); let tM := sndWord (sndWord z)
        let m := tM.length; let cap := cw * (m + 1) ^ dw
        tM = tally m ∧ pad = tally (cap - w.length) ∧ z = pairWord pad (pairWord w tM) ∧
        w.length ≤ cap ∧ z.length = 2 * cap + m + 2 ∧
        ∃ u ≤ cs * (m + 1) ^ ds, EvalTo p [tally m, w] [true] u := by
      intro z hz
      simp only [oneSparseWitnessLang, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hz
      rcases hz with ⟨⟨⟨⟨htM, hpad⟩, hzEq⟩, hsum⟩, hev⟩
      set pad := fstWord z
      set w := fstWord (sndWord z)
      set tM := sndWord (sndWord z)
      set m := tM.length
      set cap := cw * (m + 1) ^ dw
      have htM_eq : tM = tally m := eq_tally_of_isTallyWord htM
      have hpad_l : pad.length = cap - w.length := by omega
      have hpad_eq : pad = tally (cap - w.length) := by
        rw [← hpad_l]; exact eq_tally_of_isTallyWord hpad
      have hwl : w.length ≤ cap := by omega
      have hzl : z.length = 2 * cap + m + 2 := by
        rw [hzEq, hpad_eq, htM_eq, paddedWitness_length hwl]
      have hacc : ∃ u ≤ cs * (m + 1) ^ ds, EvalTo p [tally m, w] [true] u := by
        rcases htot (tally m) w (by simpa using hwl) with ⟨b, u, hu, he⟩
        simp only [tally_length] at hu
        have he1 := he (cs * (m + 1) ^ ds) hu
        rw [htM_eq] at hev
        rw [he1] at hev
        cases b with
        | true => exact ⟨u, hu, he⟩
        | false => simp at hev
      exact ⟨htM_eq, hpad_eq, hzEq, hwl, hzl, hacc⟩
    rcases parse z₁ hz₁ with ⟨ht₁, hp₁, hze₁, hwl₁, hzl₁, hacc₁⟩
    rcases parse z₂ hz₂ with ⟨ht₂, hp₂, hze₂, hwl₂, hzl₂, hacc₂⟩
    set m₁ := (sndWord (sndWord z₁)).length
    set m₂ := (sndWord (sndWord z₂)).length
    have hm_eq : m₁ = m₂ := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have h1 : cw * (m₁ + 1) ^ dw ≤ cw * (m₂ + 1) ^ dw :=
          Nat.mul_le_mul_left cw (Nat.pow_le_pow_left (by omega) dw)
        omega
      · have h1 : cw * (m₂ + 1) ^ dw ≤ cw * (m₁ + 1) ^ dw :=
          Nat.mul_le_mul_left cw (Nat.pow_le_pow_left (by omega) dw)
        omega
    rw [hm_eq] at ht₁ hp₁ hwl₁ hacc₁
    have hw_eq : fstWord (sndWord z₁) = fstWord (sndWord z₂) :=
      huniq (tally m₂) _ _ (by simpa using hwl₁) (by simpa using hwl₂)
        (by simpa using hacc₁) (by simpa using hacc₂)
    rw [hze₁, hze₂, hp₁, hp₂, ht₁, ht₂, hw_eq]
  cases h : sliceEq (oneSparseWitnessLang cw dw cs ds p) N with
  | nil => simp [censusEq, h]
  | cons a tl =>
    cases tl with
    | nil => simp [censusEq, h]
    | cons b rest =>
      exfalso
      have hpw := sliceEq_pairwise_shortlexLt (oneSparseWitnessLang cw dw cs ds p) N
      rw [h, List.pairwise_cons] at hpw
      have hab_lt : shortlexLt a b := hpw.1 b (List.mem_cons_self)
      have ha := (mem_sliceEq _ N a).mp (by rw [h]; exact List.mem_cons_self)
      have hb := (mem_sliceEq _ N b).mp (by rw [h]; exact List.mem_cons_of_mem a List.mem_cons_self)
      have heq := huniqZ a b ha.1 hb.1 ha.2 hb.2
      rw [heq] at hab_lt
      exact Nat.lt_irrefl _ hab_lt

/-- For any total polynomial-time verifier `p`, `oneSparseWitnessLang cw dw cs ds p` belongs to `InP`. -/
theorem oneSparseWitnessLang_inP {cw dw cs ds : Nat} {p : WProg}
    (htot : ∀ x w : Word, w.length ≤ cw * (x.length + 1) ^ dw →
      ∃ (b : Bool) (u : Nat), u ≤ cs * (x.length + 1) ^ ds ∧ EvalTo p [x, w] [b] u) :
    InP (oneSparseWitnessLang cw dw cs ds p) := by
  rcases evalTo_progPolyUnary cw dw with ⟨Cp, hCp⟩
  let decP : WProg :=
    .letE (.unary .fstW (.var 0))
      (.letE (.unary .sndW (.var 1))
        (.letE (.unary .fstW (.var 0))
          (.letE (.unary .sndW (.var 1))
            (.ite (.unary .isTally (.var 0))
              (.ite (.unary .isTally (.var 3))
                (.ite (.binary .eqWord (.var 4) (.binary .pairW (.var 3) (.binary .pairW (.var 1) (.var 0))))
                  (.ite (.binary .eqWord (.binary .appendW (.var 3) (.unary .toUnaryLen (.var 1)))
                      (call1 (progPolyUnary cw dw) (.var 0)))
                    (call2 p (.var 0) (.var 1))
                    (.const [false]))
                  (.const [false]))
                (.const [false]))
              (.const [false])))))
  refine ⟨4 * Cp + cs + 100, max (dw + 3) ds + 2, decP, fun z => ?_⟩
  set pad := fstWord z
  set rest := sndWord z
  set w := fstWord rest
  set tM := sndWord rest
  set m := tM.length
  set cap := cw * (m + 1) ^ dw
  have hpad_le : pad.length ≤ z.length := fstWord_length_le z
  have hrest_le : rest.length ≤ z.length := sndWord_length_le z
  have hw_le : w.length ≤ z.length := le_trans (fstWord_length_le rest) hrest_le
  have hm_le : m ≤ z.length := le_trans (sndWord_length_le rest) hrest_le
  set D := max (dw + 3) ds + 2
  set M := (z.length + 1) ^ D
  have hM1 : 1 ≤ M := Nat.one_le_pow _ _ (by omega)
  have hM_lin : z.length + 1 ≤ M := Nat.le_self_pow (by simp only [D]; omega) _
  have hM_dw3 : (z.length + 1) ^ (dw + 3) ≤ M := Nat.pow_le_pow_right (by omega) (by simp only [D]; omega)
  have hM_ds : (z.length + 1) ^ ds ≤ M := Nat.pow_le_pow_right (by omega) (by simp only [D]; omega)
  have hdist : (4 * Cp + cs + 100) * M = 4 * (Cp * M) + cs * M + 100 * M := by ring
  have h1 : EvalTo (.unary .fstW (.var 0)) [z] pad (1 + (z.length + 1)) := by
    simpa [evalWUnOp, wUnOpCost, pad] using evalTo_unary (op := .fstW) (evalTo_var 0 [z])
  set e1 := [pad, z]
  have h2 : EvalTo (.unary .sndW (.var 1)) e1 rest (1 + (z.length + 1)) := by
    simpa [evalWUnOp, wUnOpCost, e1, rest] using evalTo_unary (op := .sndW) (evalTo_var 1 e1)
  set e2 := rest :: e1
  have h3 : EvalTo (.unary .fstW (.var 0)) e2 w (1 + (rest.length + 1)) := by
    simpa [evalWUnOp, wUnOpCost, e2, w] using evalTo_unary (op := .fstW) (evalTo_var 0 e2)
  set e3 := w :: e2
  have h4 : EvalTo (.unary .sndW (.var 1)) e3 tM (1 + (rest.length + 1)) := by
    simpa [evalWUnOp, wUnOpCost, e3, e2, tM] using evalTo_unary (op := .sndW) (evalTo_var 1 e3)
  set e4 := tM :: e3
  have htM_E : EvalTo (.unary .isTally (.var 0)) e4 [isTallyWord tM] (1 + (m + 1)) := by
    simpa [evalWUnOp, wUnOpCost, e4, m] using evalTo_unary (op := .isTally) (evalTo_var 0 e4)
  have wrap : ∀ (body : WProg) (b : Bool) (ub : Nat),
      body = .ite (.unary .isTally (.var 0))
        (.ite (.unary .isTally (.var 3))
          (.ite (.binary .eqWord (.var 4) (.binary .pairW (.var 3) (.binary .pairW (.var 1) (.var 0))))
            (.ite (.binary .eqWord (.binary .appendW (.var 3) (.unary .toUnaryLen (.var 1)))
                (call1 (progPolyUnary cw dw) (.var 0)))
              (call2 p (.var 0) (.var 1))
              (.const [false]))
            (.const [false]))
          (.const [false]))
        (.const [false]) →
      EvalTo body e4 [b] ub →
      EvalTo decP [z] [b]
        ((1 + (z.length + 1)) + ((1 + (z.length + 1)) +
          ((1 + (rest.length + 1)) + ((1 + (rest.length + 1)) + ub + 1) + 1) + 1) + 1) := by
    intro body b ub hb hev; subst hb
    exact evalTo_letE h1 (evalTo_letE h2 (evalTo_letE h3 (evalTo_letE h4 hev)))
  cases htm : isTallyWord tM with
  | false =>
    have hi1 := evalTo_ite_false
      (t := .ite (.unary .isTally (.var 3))
        (.ite (.binary .eqWord (.var 4) (.binary .pairW (.var 3) (.binary .pairW (.var 1) (.var 0))))
          (.ite (.binary .eqWord (.binary .appendW (.var 3) (.unary .toUnaryLen (.var 1)))
              (call1 (progPolyUnary cw dw) (.var 0)))
            (call2 p (.var 0) (.var 1)) (.const [false]))
          (.const [false]))
        (.const [false]))
      htM_E (by simp [htm]) (evalTo_const [false] e4)
    refine ⟨_, ?_, by simpa [oneSparseWitnessLang, pad, rest, w, tM, m, htm] using wrap _ false _ rfl hi1⟩
    have hr1 : (sndWord z).length = rest.length := rfl
    have hr2 : (sndWord (sndWord z)).length = m := rfl
    have hM_def : (z.length + 1) ^ D = M := rfl
    dsimp only; rw [hr1, hr2, hM_def]; omega
  | true =>
    have htM_eq : tM = tally m := eq_tally_of_isTallyWord htm
    have hpad_E : EvalTo (.unary .isTally (.var 3)) e4 [isTallyWord pad] (1 + (pad.length + 1)) := by
      simpa [evalWUnOp, wUnOpCost, e4, e3, e2, e1] using evalTo_unary (op := .isTally) (evalTo_var 3 e4)
    cases hpd : isTallyWord pad with
    | false =>
      have hi2 := evalTo_ite_false
        (t := .ite (.binary .eqWord (.var 4) (.binary .pairW (.var 3) (.binary .pairW (.var 1) (.var 0))))
          (.ite (.binary .eqWord (.binary .appendW (.var 3) (.unary .toUnaryLen (.var 1)))
              (call1 (progPolyUnary cw dw) (.var 0)))
            (call2 p (.var 0) (.var 1)) (.const [false]))
          (.const [false]))
        hpad_E (by simp [hpd]) (evalTo_const [false] e4)
      have hi1 := evalTo_ite_true (f := .const [false]) htM_E (by simp [htm]) hi2
      refine ⟨_, ?_, by simpa [oneSparseWitnessLang, pad, rest, w, tM, m, htm, hpd] using wrap _ false _ rfl hi1⟩
      have hr0 : (fstWord z).length = pad.length := rfl
      have hr1 : (sndWord z).length = rest.length := rfl
      have hr2 : (sndWord (sndWord z)).length = m := rfl
      have hM_def : (z.length + 1) ^ D = M := rfl
      dsimp only; rw [hr0, hr1, hr2, hM_def]; omega
    | true =>
      have hpad_eq : pad = tally pad.length := eq_tally_of_isTallyWord hpd
      have hp1 := evalTo_binary (op := .pairW) (evalTo_var 1 e4) (evalTo_var 0 e4)
      have hp2 := evalTo_binary (op := .pairW) (evalTo_var 3 e4) hp1
      have heqZ := evalTo_binary (op := .eqWord) (evalTo_var 4 e4) hp2
      by_cases hzEq : z = pairWord pad (pairWord w tM)
      · have htoU : EvalTo (.unary .toUnaryLen (.var 1)) e4 (tally w.length) (1 + (w.length + 1)) := by
          simpa [evalWUnOp, wUnOpCost, e4, e3] using evalTo_unary (op := .toUnaryLen) (evalTo_var 1 e4)
        have happ := evalTo_binary (op := .appendW) (evalTo_var 3 e4) htoU
        have happ_eq : pad ++ tally w.length = tally (pad.length + w.length) := by
          rw [hpad_eq]; simp [tally]
        rcases hCp m with ⟨uCp, huCp, heCp⟩
        have hvar0 : EvalTo (.var 0) e4 (tally m) 1 := by
          have : e4.getD 0 [] = tally m := by simp [e4, htM_eq]
          rw [← this]; exact evalTo_var 0 e4
        have hcallCp := evalTo_call1 hvar0 heCp
        have heqCap := evalTo_binary (op := .eqWord) happ hcallCp
        have huCp_M : uCp ≤ Cp * M :=
          le_trans huCp (Nat.mul_le_mul_left Cp (le_trans (Nat.pow_le_pow_left (by omega) _) hM_dw3))
        have hcap_le_uCp : cap ≤ m + uCp := by
          have := evalW_singleton_length_le (heCp uCp le_rfl)
          simpa [tally_length] using this
        have hsum_iff : (tally (pad.length + w.length) == tally cap) = decide (pad.length + w.length = cap) := by
          by_cases h : pad.length + w.length = cap
          · simp [h]
          · have hne : tally (pad.length + w.length) ≠ tally cap := fun heq =>
              h (by simpa using congrArg List.length heq)
            simp [h, beq_false_of_ne hne]
        by_cases hsum : pad.length + w.length = cap
        · have hwl_cap : w.length ≤ cw * (tM.length + 1) ^ dw := by simp only [cap, m] at hsum; omega
          rcases htot tM w hwl_cap with ⟨b, uS, huS, heS⟩
          have hcallS := evalTo_call2 (evalTo_var 0 e4) (evalTo_var 1 e4) heS
          have huS_M : uS ≤ cs * M :=
            le_trans huS (Nat.mul_le_mul_left cs (le_trans (Nat.pow_le_pow_left (by omega) ds) hM_ds))
          have hi4 := evalTo_ite_true (f := .const [false]) heqCap
            (by
              simp only [evalWBinOp, e4, e3, e2, e1, List.getD_cons_zero, List.getD_cons_succ, happ_eq]
              change wordToBool [tally (pad.length + w.length) == tally cap] = true
              rw [hsum_iff]; simp [hsum, wordToBool]) hcallS
          have hi3 := evalTo_ite_true (f := .const [false]) heqZ
            (by simp [evalWBinOp, e4, e3, e2, e1, hzEq]) hi4
          have hi2 := evalTo_ite_true (f := .const [false]) hpad_E (by simp [hpd]) hi3
          have hi1 := evalTo_ite_true (f := .const [false]) htM_E (by simp [htm]) hi2
          have hout_eq : oneSparseWitnessLang cw dw cs ds p z = b := by
            have heval := heS (cs * (m + 1) ^ ds) huS
            have hbeq : (z == pairWord pad (pairWord w tM)) = true := by
              rw [← hzEq, beq_self_eq_true]
            simp only [oneSparseWitnessLang, pad, rest, w, tM, m, cap, htm, hpd, hbeq,
              hsum, decide_true, Bool.true_and, heval]
            cases b <;> rfl
          dsimp only; rw [hout_eq]
          refine ⟨_, ?_, wrap _ b _ rfl hi1⟩
          have hM_def : (z.length + 1) ^ D = M := rfl
          simp only [evalWBinOp, wBinOpCost, e4, e3, e2, e1, pairWord_length, tally_length,
            List.length_append, List.getD_cons_zero, List.getD_cons_succ, hsum, hM_def]
          omega
        · have hi4 := evalTo_ite_false (t := call2 p (.var 0) (.var 1)) heqCap
            (by
              simp only [evalWBinOp, e4, e3, e2, e1, List.getD_cons_zero, List.getD_cons_succ, happ_eq]
              change wordToBool [tally (pad.length + w.length) == tally cap] = false
              rw [hsum_iff]; simp [hsum, wordToBool]) (evalTo_const [false] e4)
          have hi3 := evalTo_ite_true (f := .const [false]) heqZ
            (by simp [evalWBinOp, e4, e3, e2, e1, hzEq]) hi4
          have hi2 := evalTo_ite_true (f := .const [false]) hpad_E (by simp [hpd]) hi3
          have hi1 := evalTo_ite_true (f := .const [false]) htM_E (by simp [htm]) hi2
          have hfalse_eq : oneSparseWitnessLang cw dw cs ds p z = false := by
            simp only [oneSparseWitnessLang, pad, rest, w, tM, m, cap, htm, hpd, hsum,
              decide_false, Bool.and_false, Bool.false_and]
          dsimp only; rw [hfalse_eq]
          refine ⟨_, ?_, wrap _ false _ rfl hi1⟩
          have hM_def : (z.length + 1) ^ D = M := rfl
          simp only [evalWBinOp, wBinOpCost, e4, e3, e2, e1, pairWord_length, tally_length,
            List.length_append, List.getD_cons_zero, List.getD_cons_succ, List.length_singleton, hM_def]
          have hmax1 : max (pad.length + w.length) cap ≤ 2 * z.length + m + uCp := by omega
          have htM_rfl : tM.length = m := rfl
          rw [htM_rfl]
          omega
      · have hi3 := evalTo_ite_false
          (t := .ite (.binary .eqWord (.binary .appendW (.var 3) (.unary .toUnaryLen (.var 1)))
              (call1 (progPolyUnary cw dw) (.var 0)))
            (call2 p (.var 0) (.var 1)) (.const [false]))
          heqZ (by simp [evalWBinOp, e4, e3, e2, e1, beq_false_of_ne hzEq]) (evalTo_const [false] e4)
        have hi2 := evalTo_ite_true (f := .const [false]) hpad_E (by simp [hpd]) hi3
        have hi1 := evalTo_ite_true (f := .const [false]) htM_E (by simp [htm]) hi2
        have hfalse_eq : oneSparseWitnessLang cw dw cs ds p z = false := by
          simp only [oneSparseWitnessLang, pad, rest, w, tM, htm, hpd, beq_false_of_ne hzEq,
            Bool.and_false, Bool.false_and]
        dsimp only; rw [hfalse_eq]
        refine ⟨_, ?_, wrap _ false _ rfl hi1⟩
        have hM_def : (z.length + 1) ^ D = M := rfl
        simp only [evalWBinOp, wBinOpCost, e4, e3, e2, e1, pairWord_length, List.length_singleton,
          List.getD_cons_zero, List.getD_cons_succ, hM_def]
        omega

/-- Loop body scanning an encoded list `encodeWordList ws` for an entry whose nested tag
`sndWord (sndWord z)` equals `x`. -/
def progScanTagStep : WProg :=
  .letE (.unary .fstW (.var 1))
    (.ite (.unary .isNil (.var 0))
      (.var 2)
      (.letE (.unary .fstW (.var 0))
        (.letE (.unary .sndW (.var 1))
          (.ite (.binary .eqWord (.unary .sndW (.unary .sndW (.var 1))) (.var 6))
            (.binary .pairW (.var 0) (.const [true]))
            (.binary .pairW (.var 0) (.unary .sndW (.var 4)))))))

/-- 2-argument `WProg` checking whether any `z ∈ ws` satisfies `sndWord (sndWord z) = x`. -/
def progScanTag : WProg :=
  .unary .sndW
    (.loopBits (.var 0) (.binary .pairW (.var 0) (.const [false])) progScanTagStep)

/-- Evaluation of `progScanTag` on `[encodeWordList ws, x]`. -/
theorem evalTo_progScanTag (ws : List Word) (x : Word) :
    ∃ u ≤ (encodeWordList ws).length * (20 * (encodeWordList ws).length + x.length + 40) +
        4 * (encodeWordList ws).length + 20,
      EvalTo progScanTag [encodeWordList ws, x]
        [ws.any (fun z => sndWord (sndWord z) == x)] u := by
  set L := encodeWordList ws
  have hloop : ∀ (bs : Word) (xs : List Word) (found : Bool),
      xs.length ≤ bs.length → (encodeWordList xs).length ≤ L.length →
      ∃ u ≤ bs.length * (20 * L.length + x.length + 40),
        EvalLoopTo bs progScanTagStep [L, x]
          (pairWord (encodeWordList xs) [found])
          (pairWord [] [found || xs.any (fun z => sndWord (sndWord z) == x)]) u := by
    intro bs
    induction bs with
    | nil =>
      intro xs found hge _
      have hnil : xs = [] := List.eq_nil_of_length_eq_zero (by simpa using hge)
      subst hnil
      exact ⟨0, by simp, by simpa [encodeWordList] using evalLoopTo_nil _ _ _⟩
    | cons b bs ih =>
      intro xs found hge hleL
      cases xs with
      | nil =>
        set acc := pairWord [] [found]
        have hrem : EvalTo (.unary .fstW (.var 1)) ([b] :: acc :: [L, x]) []
            (1 + (acc.length + 1)) := by
          simpa [evalWUnOp, wUnOpCost, acc] using
            evalTo_unary (op := .fstW) (evalTo_var 1 ([b] :: acc :: [L, x]))
        have hisNil : EvalTo (.unary .isNil (.var 0)) ([] :: [b] :: acc :: [L, x]) [true] 2 := by
          simpa [evalWUnOp, wUnOpCost] using
            evalTo_unary (op := .isNil) (evalTo_var 0 ([] :: [b] :: acc :: [L, x]))
        have hstep := evalTo_letE hrem (evalTo_ite_true
          (f := .letE (.unary .fstW (.var 0))
            (.letE (.unary .sndW (.var 1))
              (.ite (.binary .eqWord (.unary .sndW (.unary .sndW (.var 1))) (.var 6))
                (.binary .pairW (.var 0) (.const [true]))
                (.binary .pairW (.var 0) (.unary .sndW (.var 4))))))
          hisNil rfl (evalTo_var 2 ([] :: [b] :: acc :: [L, x])))
        rcases ih [] found (by simp) (by simp [encodeWordList]) with ⟨u₂, hu₂, hrest⟩
        refine ⟨_, ?_, evalLoopTo_cons (by simpa [progScanTagStep, acc, encodeWordList] using hstep) hrest⟩
        simp only [List.length_cons]; nlinarith
      | cons hd tl =>
        set enc := encodeWordList (hd :: tl)
        set encTl := encodeWordList tl
        set acc := pairWord enc [found]
        have hne_nil : enc.isEmpty = false := by
          cases he : enc with
          | nil => have := congrArg List.length he; simp [enc, encodeWordList] at this
          | cons _ _ => rfl
        have henc_l : enc.length = 2 * hd.length + encTl.length + 1 := by
          simp [enc, encTl, encodeWordList]
        have hhd_le : hd.length ≤ L.length := by omega
        have htl_le : encTl.length ≤ L.length := by omega
        have hacc_l : acc.length = 2 * enc.length + 2 := by simp [acc, pairWord_length]
        have hrem : EvalTo (.unary .fstW (.var 1)) ([b] :: acc :: [L, x]) enc (1 + (acc.length + 1)) := by
          simpa [evalWUnOp, wUnOpCost, acc] using
            evalTo_unary (op := .fstW) (evalTo_var 1 ([b] :: acc :: [L, x]))
        set e1 := enc :: [b] :: acc :: [L, x]
        have hisNil : EvalTo (.unary .isNil (.var 0)) e1 [false] 2 := by
          simpa [evalWUnOp, wUnOpCost, e1, hne_nil] using evalTo_unary (op := .isNil) (evalTo_var 0 e1)
        have hhd : EvalTo (.unary .fstW (.var 0)) e1 hd (1 + (enc.length + 1)) := by
          simpa [evalWUnOp, wUnOpCost, e1, enc, encodeWordList] using
            evalTo_unary (op := .fstW) (evalTo_var 0 e1)
        set e2 := hd :: e1
        have htlE : EvalTo (.unary .sndW (.var 1)) e2 encTl (1 + (enc.length + 1)) := by
          simpa [evalWUnOp, wUnOpCost, e2, e1, enc, encodeWordList] using
            evalTo_unary (op := .sndW) (evalTo_var 1 e2)
        set e3 := encTl :: e2
        have hs1 := evalTo_unary (op := .sndW) (evalTo_var 1 e3)
        have hs2 := evalTo_unary (op := .sndW) hs1
        have heqE := evalTo_binary (op := .eqWord) hs2 (evalTo_var 6 e3)
        have hsnd1_le : (sndWord hd).length ≤ hd.length := sndWord_length_le hd
        have hsnd2_le : (sndWord (sndWord hd)).length ≤ hd.length :=
          le_trans (sndWord_length_le _) hsnd1_le
        have he3_0 : e3.getD 0 [] = encTl := rfl
        have he3_1 : e3.getD 1 [] = hd := rfl
        have he3_6 : e3.getD 6 [] = x := rfl
        cases htag : (sndWord (sndWord hd) == x) with
        | true =>
          have htrue := evalTo_binary (op := .pairW) (evalTo_var 0 e3) (evalTo_const [true] e3)
          have hite := evalTo_ite_true (f := .binary .pairW (.var 0) (.unary .sndW (.var 4)))
            heqE (by simp [evalWBinOp, evalWUnOp, e3, e2, e1, htag]) htrue
          have hstep := evalTo_letE hrem (evalTo_ite_false (t := .var 2) hisNil rfl
            (evalTo_letE hhd (evalTo_letE htlE hite)))
          rcases ih tl true (by simp at hge; omega) htl_le with ⟨u₂, hu₂, hrest⟩
          have hbool : (found || (hd :: tl).any (fun z => sndWord (sndWord z) == x)) =
              (true || tl.any (fun z => sndWord (sndWord z) == x)) := by simp [htag]
          rw [hbool]
          refine ⟨_, ?_, evalLoopTo_cons
            (by simpa [progScanTagStep, evalWBinOp, e3, e2, e1, acc, encTl] using hstep) hrest⟩
          have htl_rfl : (encodeWordList tl).length = encTl.length := rfl
          simp only [List.length_cons, evalWUnOp, wUnOpCost, wBinOpCost, List.length_nil, htl_rfl]
          have hmax : max (sndWord (sndWord hd)).length x.length ≤ L.length + x.length := by omega
          nlinarith
        | false =>
          have hsndA : EvalTo (.unary .sndW (.var 4)) e3 [found] (1 + (acc.length + 1)) := by
            simpa [evalWUnOp, wUnOpCost, e3, e2, e1, acc] using
              evalTo_unary (op := .sndW) (evalTo_var 4 e3)
          have hfalse := evalTo_binary (op := .pairW) (evalTo_var 0 e3) hsndA
          have hite := evalTo_ite_false (t := .binary .pairW (.var 0) (.const [true]))
            heqE (by simp [evalWBinOp, evalWUnOp, e3, e2, e1, htag]) hfalse
          have hstep := evalTo_letE hrem (evalTo_ite_false (t := .var 2) hisNil rfl
            (evalTo_letE hhd (evalTo_letE htlE hite)))
          rcases ih tl found (by simp at hge; omega) htl_le with ⟨u₂, hu₂, hrest⟩
          have hbool : (found || (hd :: tl).any (fun z => sndWord (sndWord z) == x)) =
              (found || tl.any (fun z => sndWord (sndWord z) == x)) := by simp [htag]
          rw [hbool]
          refine ⟨_, ?_, evalLoopTo_cons
            (by simpa [progScanTagStep, evalWBinOp, e3, e2, e1, acc, encTl] using hstep) hrest⟩
          have htl_rfl : (encodeWordList tl).length = encTl.length := rfl
          simp only [List.length_cons, evalWUnOp, wUnOpCost, wBinOpCost, List.length_nil, htl_rfl]
          have hmax : max (sndWord (sndWord hd)).length x.length ≤ L.length + x.length := by omega
          nlinarith
  have hinit := evalTo_binary (op := .pairW) (evalTo_var 0 [L, x]) (evalTo_const [false] [L, x])
  rcases hloop L ws false (length_le_encodeWordList_length ws) le_rfl with ⟨uL, huL, hlp⟩
  have hlp' := evalTo_loopBits (evalTo_var 0 [L, x]) (by simpa [evalWBinOp] using hinit) hlp
  have hout := evalTo_unary (op := .sndW) hlp'
  refine ⟨_, ?_, by simpa [progScanTag, evalWUnOp, wUnOpCost] using hout⟩
  simp only [wBinOpCost, List.length_singleton]
  omega

/-- Reverse direction of Flagship Theorem 2:
if every `1`-sparse language in `P` is `P`-printable, then `TALLY ∩ UP ⊆ P`. -/
theorem oneSparseP_pPrintable_implies_tallyUP_subset_P
    (h1Print : ∀ S : Lang, IsOneSparse S → InP S → IsPPrintable S) :
    ∀ T : Lang, IsTally T → InUP T → InP T := by
  intro T hT hUP
  rcases hUP with ⟨cw, dw, cs, ds, p, htot, hiff, huniq⟩
  set S_T := oneSparseWitnessLang cw dw cs ds p
  have h1S : IsOneSparse S_T := oneSparseWitnessLang_isOneSparse huniq htot
  have hPS : InP S_T := oneSparseWitnessLang_inP htot
  rcases h1Print S_T h1S hPS with ⟨pPr, cP, dP, hpPr⟩
  rcases evalTo_progPolyUnary cw dw with ⟨Cp, hCp⟩
  let lenExpr : WProg :=
    .letE (call1 (progPolyUnary cw dw) (.var 0))
      (.binary .appendW (.binary .appendW (.var 0) (.var 0))
        (.unary (.consBit true) (.unary (.consBit true) (.var 1))))
  let decT : WProg :=
    .ite (.unary .isTally (.var 0))
      (call2 progScanTag (call1 pPr lenExpr) (.var 0))
      (.const [false])
  set E_len := dw + 1
  set E_tot := 2 * (dP * E_len + E_len) + dw + 6
  set C_tot := 80 * (cP + 2) ^ 2 * (2 * cw + 4) ^ (2 * dP + 2) + 20 * Cp + 500
  refine ⟨C_tot, E_tot, decT, fun x => ?_⟩
  have hisT : EvalTo (.unary .isTally (.var 0)) [x] [isTallyWord x] (1 + (x.length + 1)) := by
    simpa [evalWUnOp, wUnOpCost] using evalTo_unary (op := .isTally) (evalTo_var 0 [x])
  set m := x.length
  have h1p : 1 ≤ (m + 1) ^ E_tot := Nat.one_le_pow _ _ (by omega)
  have hlin : m + 1 ≤ (m + 1) ^ E_tot := Nat.le_self_pow (by simp only [E_tot]; omega) _
  cases htx : isTallyWord x with
  | false =>
    have hTx : T x = false := by
      cases h : T x with
      | false => rfl
      | true => have := hT x h; rw [htx] at this; cases this
    have hite := evalTo_ite_false (t := call2 progScanTag (call1 pPr lenExpr) (.var 0))
      hisT (by simp [htx]) (evalTo_const [false] [x])
    dsimp only
    rw [hTx]
    refine ⟨_, ?_, hite⟩
    have hCpos : 500 ≤ C_tot := by simp only [C_tot]; omega
    have h500 : 500 * (m + 1) ^ E_tot ≤ C_tot * (m + 1) ^ E_tot := Nat.mul_le_mul_right _ hCpos
    simp only [List.length_singleton]; omega
  | true =>
    have hx_eq : x = tally m := eq_tally_of_isTallyWord htx
    set cap := cw * (m + 1) ^ dw
    set N := 2 * cap + m + 2
    rcases hCp m with ⟨uCp, huCp, heCp⟩
    have hvar0 : EvalTo (.var 0) [x] (tally m) 1 := by
      have : [x].getD 0 [] = tally m := by simp [hx_eq]
      rw [← this]; exact evalTo_var 0 [x]
    have hcallCp := evalTo_call1 hvar0 heCp
    set e1 := [tally cap, x]
    have h2cap : EvalTo (.binary .appendW (.var 0) (.var 0)) e1 (tally (2 * cap))
        (1 + 1 + (cap + cap + 1)) := by
      have happ : tally cap ++ tally cap = tally (2 * cap) := by
        simp only [tally, ← List.replicate_add, show cap + cap = 2 * cap by omega]
      simpa [evalWBinOp, wBinOpCost, e1, happ] using
        evalTo_binary (op := .appendW) (evalTo_var 0 e1) (evalTo_var 0 e1)
    have hm1 : EvalTo (.unary (.consBit true) (.var 1)) e1 (tally (m + 1)) (1 + 1) := by
      have htl : true :: tally m = tally (m + 1) := rfl
      simpa [evalWUnOp, wUnOpCost, e1, hx_eq, htl] using evalTo_unary (op := .consBit true) (evalTo_var 1 e1)
    have hm2 : EvalTo (.unary (.consBit true) (.unary (.consBit true) (.var 1))) e1 (tally (m + 2))
        (1 + 1 + 1) := by
      have htl : true :: tally (m + 1) = tally (m + 2) := rfl
      simpa [evalWUnOp, wUnOpCost, htl] using evalTo_unary (op := .consBit true) hm1
    have hN_E : EvalTo (.binary .appendW (.binary .appendW (.var 0) (.var 0))
        (.unary (.consBit true) (.unary (.consBit true) (.var 1)))) e1 (tally N)
        ((1 + 1 + (cap + cap + 1)) + (1 + 1 + 1) + (2 * cap + (m + 2) + 1)) := by
      have happ : tally (2 * cap) ++ tally (m + 2) = tally N := by
        simp only [tally, ← List.replicate_add, N]; rfl
      simpa [evalWBinOp, wBinOpCost, happ] using evalTo_binary (op := .appendW) h2cap hm2
    have hlenE : EvalTo lenExpr [x] (tally N) _ := evalTo_letE hcallCp hN_E
    rcases hpPr N with ⟨uPr, huPr, hePr⟩
    have hcallPr := evalTo_call1 hlenE hePr
    rcases evalTo_progScanTag (sliceLe S_T N) x with ⟨uSc, huSc, heSc⟩
    have hcallSc := evalTo_call2 hcallPr (evalTo_var 0 [x]) heSc
    have hite := evalTo_ite_true (f := .const [false]) hisT (by simp [htx]) hcallSc
    have hany_eq : (sliceLe S_T N).any (fun z => sndWord (sndWord z) == x) = T x := by
      cases hTx : T x with
      | true =>
        simp only [List.any_eq_true, beq_iff_eq]
        rcases (hiff x).mp hTx with ⟨w, hwx, up, hup, hep⟩
        dsimp only at hwx hup
        have hwx' : w.length ≤ cap := hwx
        set z := pairWord (tally (cap - w.length)) (pairWord w x)
        have hzl : z.length = N := by
          simp only [z, hx_eq, paddedWitness_length hwx', N]
        have hzS : S_T z = true := by
          have heval := hep (cs * (x.length + 1) ^ ds) hup
          simp only [S_T, oneSparseWitnessLang, z, fstWord_pairWord, sndWord_pairWord, htx,
            isTallyWord_tally, beq_self_eq_true, tally_length, show cap - w.length + w.length = cap by omega,
            heval, cap, m]
          simp
        exact ⟨z, (mem_sliceLe S_T N z).mpr ⟨le_of_eq hzl, hzS⟩, by simp [z]⟩
      | false =>
        by_contra hne
        have hany : (sliceLe S_T N).any (fun z => sndWord (sndWord z) == x) = true := by
          cases h : (sliceLe S_T N).any (fun z => sndWord (sndWord z) == x) with
          | true => rfl
          | false => exact absurd h hne
        rcases List.any_eq_true.mp hany with ⟨z, hzMem, htag⟩
        have htagEq : sndWord (sndWord z) = x := by simpa using htag
        have hzS : S_T z = true := ((mem_sliceLe S_T N z).mp hzMem).2
        simp only [S_T, oneSparseWitnessLang, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hzS
        rcases hzS with ⟨⟨⟨⟨_, _⟩, _⟩, hsum⟩, hev⟩
        rw [htagEq] at hsum hev
        set w := fstWord (sndWord z)
        have hwx : w.length ≤ cw * (x.length + 1) ^ dw := by omega
        rcases htot x w hwx with ⟨b, up, hup, hep⟩
        have he1 := hep (cs * (x.length + 1) ^ ds) hup
        rw [he1] at hev
        cases b with
        | false => simp at hev
        | true =>
          have hTx' : T x = true := (hiff x).mpr ⟨w, hwx, up, hup, hep⟩
          rw [hTx] at hTx'; cases hTx'
    rw [hany_eq] at hite
    refine ⟨_, ?_, hite⟩
    -- Polynomial time bound: `N + 1 ≤ (2 * cw + 4) * (m + 1)^E_len`.
    have hN_le : N + 1 ≤ (2 * cw + 4) * (m + 1) ^ E_len := by
      have h1 : (m + 1) ^ dw ≤ (m + 1) ^ E_len := Nat.pow_le_pow_right (by omega) (by simp only [E_len]; omega)
      have h2 : m + 1 ≤ (m + 1) ^ E_len := Nat.le_self_pow (by simp only [E_len]; omega) _
      have h3 : 1 ≤ (m + 1) ^ E_len := Nat.one_le_pow _ _ (by omega)
      have h4 : 2 * cap ≤ 2 * cw * (m + 1) ^ E_len := by
        simpa only [cap, ← Nat.mul_assoc] using Nat.mul_le_mul_left (2 * cw) h1
      have h5 : (2 * cw + 4) * (m + 1) ^ E_len = 2 * cw * (m + 1) ^ E_len + 4 * (m + 1) ^ E_len := by ring
      simp only [N]; omega
    have huPr_le : uPr ≤ cP * (2 * cw + 4) ^ dP * (m + 1) ^ (dP * E_len) := by
      calc uPr ≤ cP * (N + 1) ^ dP := huPr
        _ ≤ cP * ((2 * cw + 4) * (m + 1) ^ E_len) ^ dP := Nat.mul_le_mul_left cP (Nat.pow_le_pow_left hN_le dP)
        _ = cP * ((2 * cw + 4) ^ dP * ((m + 1) ^ E_len) ^ dP) := by rw [Nat.mul_pow]
        _ = cP * (2 * cw + 4) ^ dP * (m + 1) ^ (E_len * dP) := by rw [← pow_mul]; ring
        _ = cP * (2 * cw + 4) ^ dP * (m + 1) ^ (dP * E_len) := by rw [mul_comm E_len dP]
    set B := (cP + 2) * (2 * cw + 4) ^ (dP + 1) * (m + 1) ^ (dP * E_len + E_len)
    have hL_len : (encodeWordList (sliceLe S_T N)).length ≤ B := by
      have h1 := evalW_singleton_length_le (hePr uPr le_rfl)
      rw [tally_length] at h1
      have hN_B : N ≤ (2 * cw + 4) ^ (dP + 1) * (m + 1) ^ (dP * E_len + E_len) := by
        have ha : 2 * cw + 4 ≤ (2 * cw + 4) ^ (dP + 1) := Nat.le_self_pow (by omega) _
        have hb : (m + 1) ^ E_len ≤ (m + 1) ^ (dP * E_len + E_len) :=
          Nat.pow_le_pow_right (by omega) (by omega)
        exact le_trans (by omega) (le_trans hN_le (Nat.mul_le_mul ha hb))
      have hu_B : uPr ≤ cP * (2 * cw + 4) ^ (dP + 1) * (m + 1) ^ (dP * E_len + E_len) := by
        have ha : (2 * cw + 4) ^ dP ≤ (2 * cw + 4) ^ (dP + 1) := Nat.pow_le_pow_right (by omega) (by omega)
        have hb : (m + 1) ^ (dP * E_len) ≤ (m + 1) ^ (dP * E_len + E_len) :=
          Nat.pow_le_pow_right (by omega) (by omega)
        exact le_trans huPr_le (Nat.mul_le_mul (Nat.mul_le_mul_left cP ha) hb)
      have hB_exp : B = cP * (2 * cw + 4) ^ (dP + 1) * (m + 1) ^ (dP * E_len + E_len) +
          2 * ((2 * cw + 4) ^ (dP + 1) * (m + 1) ^ (dP * E_len + E_len)) := by simp only [B]; ring
      omega
    have hB_sq : B * B ≤ (cP + 2) ^ 2 * (2 * cw + 4) ^ (2 * dP + 2) * (m + 1) ^ E_tot := by
      have hpow1 : ((2 * cw + 4) ^ (dP + 1)) ^ 2 = (2 * cw + 4) ^ (2 * dP + 2) := by
        rw [← pow_mul, show (dP + 1) * 2 = 2 * dP + 2 by omega]
      have hpow2 : ((m + 1) ^ (dP * E_len + E_len)) ^ 2 = (m + 1) ^ (2 * (dP * E_len + E_len)) := by
        rw [← pow_mul, mul_comm]
      have hpow3 : (m + 1) ^ (2 * (dP * E_len + E_len)) ≤ (m + 1) ^ E_tot :=
        Nat.pow_le_pow_right (by omega) (by simp only [E_tot]; omega)
      have hsq : B * B = (cP + 2) ^ 2 * ((2 * cw + 4) ^ (dP + 1)) ^ 2 *
          ((m + 1) ^ (dP * E_len + E_len)) ^ 2 := by simp only [B]; ring
      rw [hsq, hpow1, hpow2]
      exact Nat.mul_le_mul_left _ hpow3
    set Pbig := (cP + 2) ^ 2 * (2 * cw + 4) ^ (2 * dP + 2) * (m + 1) ^ E_tot
    have hB_Pbig : B ≤ Pbig := by
      have hB1 : 1 ≤ B := by
        have h1 : 1 ≤ (cP + 2) * (2 * cw + 4) ^ (dP + 1) :=
          Nat.mul_pos (by omega) (Nat.one_le_pow _ _ (by omega))
        have h2 : 1 ≤ (m + 1) ^ (dP * E_len + E_len) := Nat.one_le_pow _ _ (by omega)
        exact Nat.mul_pos h1 h2
      exact le_trans (Nat.le_mul_of_pos_left B hB1) hB_sq
    have hL_sq : (encodeWordList (sliceLe S_T N)).length * (encodeWordList (sliceLe S_T N)).length ≤ Pbig :=
      le_trans (Nat.mul_le_mul hL_len hL_len) hB_sq
    have hL_m : (encodeWordList (sliceLe S_T N)).length * m ≤ Pbig := by
      have hm_le_B : m ≤ B := by
        have h1 : 1 ≤ (cP + 2) * (2 * cw + 4) ^ (dP + 1) :=
          Nat.mul_pos (by omega) (Nat.one_le_pow _ _ (by omega))
        have h2 : m ≤ (m + 1) ^ (dP * E_len + E_len) :=
          le_trans (by omega) (Nat.le_self_pow (by simp only [E_len]; omega) (m + 1))
        calc m = 1 * m := (Nat.one_mul m).symm
          _ ≤ ((cP + 2) * (2 * cw + 4) ^ (dP + 1)) * (m + 1) ^ (dP * E_len + E_len) :=
              Nat.mul_le_mul h1 h2
      exact le_trans (Nat.mul_le_mul hL_len hm_le_B) hB_sq
    have huSc_le : uSc ≤ 65 * Pbig + 20 := by
      set L := (encodeWordList (sliceLe S_T N)).length
      have hmul : L * (20 * L + x.length + 40) = 20 * (L * L) + L * m + 40 * L := by simp only [m]; ring
      have hL_P : L ≤ Pbig := le_trans hL_len hB_Pbig
      omega
    have huCp_le : uCp ≤ Cp * (m + 1) ^ E_tot :=
      le_trans huCp (Nat.mul_le_mul_left Cp (Nat.pow_le_pow_right (by omega) (by simp only [E_tot]; omega)))
    have hcap_le_Pbig : cap ≤ Pbig := by
      have : cap ≤ N := by simp only [N]; omega
      have hN_B : N ≤ B := by
        have h1 : 1 ≤ cP + 2 := by omega
        have h2 : (2 * cw + 4) ≤ (2 * cw + 4) ^ (dP + 1) := Nat.le_self_pow (by omega) _
        have h3 : (m + 1) ^ E_len ≤ (m + 1) ^ (dP * E_len + E_len) :=
          Nat.pow_le_pow_right (by omega) (by omega)
        have h4 : (2 * cw + 4) * (m + 1) ^ E_len ≤
            ((cP + 2) * (2 * cw + 4) ^ (dP + 1)) * (m + 1) ^ (dP * E_len + E_len) :=
          Nat.mul_le_mul (le_trans h2 (Nat.le_mul_of_pos_left _ h1)) h3
        exact le_trans (by omega) (le_trans hN_le h4)
      exact le_trans this (le_trans hN_B hB_Pbig)
    have hdistC : C_tot * (m + 1) ^ E_tot = 80 * Pbig + 20 * (Cp * (m + 1) ^ E_tot) + 500 * (m + 1) ^ E_tot := by
      simp only [C_tot, Pbig]; ring
    have huPr_Pbig : uPr ≤ Pbig := by
      have h1 : uPr ≤ B := by
        have ha : (2 * cw + 4) ^ dP ≤ (2 * cw + 4) ^ (dP + 1) := Nat.pow_le_pow_right (by omega) (by omega)
        have hb : (m + 1) ^ (dP * E_len) ≤ (m + 1) ^ (dP * E_len + E_len) :=
          Nat.pow_le_pow_right (by omega) (by omega)
        have hc : cP ≤ cP + 2 := by omega
        exact le_trans huPr_le (Nat.mul_le_mul (Nat.mul_le_mul hc ha) hb)
      exact le_trans h1 hB_Pbig
    simp only [List.getD_cons_zero]
    omega

/-- **Flagship Theorem 2 (Hartmanis–Yesha 1984 / `1`-Sparse `P`-Printability vs `E = UE`):**
Over the concrete clocked word machine `WProg`, the following three statements are equivalent:
1. `E = UE` (`∀ L, InUE L → InE L`),
2. Every tally language in `UP` is in `P` (`∀ T, IsTally T → InUP T → InP T`),
3. Every `1`-sparse language in `P` is `P`-printable (`∀ S, IsOneSparse S → InP S → IsPPrintable S`). -/
theorem hy84_oneSparse_P_pPrintable_iff_E_eq_UE :
    ((∀ L : Lang, InUE L → InE L) ↔ (∀ T : Lang, IsTally T → InUP T → InP T)) ∧
    ((∀ T : Lang, IsTally T → InUP T → InP T) ↔
      (∀ S : Lang, IsOneSparse S → InP S → IsPPrintable S)) ∧
    ((∀ S : Lang, IsOneSparse S → InP S → IsPPrintable S) ↔ (∀ L : Lang, InUE L → InE L)) := by
  have h12 : (∀ L : Lang, InUE L → InE L) → (∀ T : Lang, IsTally T → InUP T → InP T) := by
    intro hUE T hT hUP
    have hE : InE (fromTally T) :=
      hUE (fromTally T) ((inUE_iff_toTally_inUP (fromTally T)).mpr (by rwa [toTally_fromTally hT]))
    simpa [toTally_fromTally hT] using (inE_iff_toTally_inP (fromTally T)).mp hE
  have h23 : (∀ T : Lang, IsTally T → InUP T → InP T) →
      (∀ S : Lang, IsOneSparse S → InP S → IsPPrintable S) :=
    tallyUP_subset_P_implies_oneSparseP_pPrintable
  have h32 : (∀ S : Lang, IsOneSparse S → InP S → IsPPrintable S) →
      (∀ T : Lang, IsTally T → InUP T → InP T) :=
    oneSparseP_pPrintable_implies_tallyUP_subset_P
  have h21 : (∀ T : Lang, IsTally T → InUP T → InP T) → (∀ L : Lang, InUE L → InE L) := by
    intro hTallyUP L hUE
    exact (inE_iff_toTally_inP L).mpr
      (hTallyUP (toTally L) (isTally_toTally L) ((inUE_iff_toTally_inUP L).mp hUE))
  exact ⟨⟨h12, h21⟩, ⟨h23, h32⟩, ⟨fun h => h21 (h32 h), fun h => h23 (h12 h)⟩⟩

/-! ## Section 3: `P`-Rankable Closure and `P`-Printable Intersection Closure -/

/-- Exact value `invDyadic 0 = []`. -/
@[simp] theorem invDyadic_zero : invDyadic 0 = [] := by
  simp only [invDyadic, Nat.zero_add, natToBin_of_ne_zero (by omega : (1 : Nat) ≠ 0)]
  simp

/-- Exact value `natToBin 1 = [true]`. -/
@[simp] theorem natToBin_one : natToBin 1 = [true] := by
  rw [natToBin_of_ne_zero (by omega)]
  simp

/-- Helper: `List.range n` is strictly increasing under `<`. -/
theorem pairwise_lt_range (n : Nat) : (List.range n).Pairwise (· < ·) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.pairwise_append]
    refine ⟨ih, by simp, fun a ha b hb => ?_⟩
    simp only [List.mem_range] at ha
    simp only [List.mem_singleton] at hb
    omega

/-- Helper: partitioning a list by a Boolean predicate preserves total length. -/
theorem list_filter_add_not {α : Type} (l : List α) (p : α → Bool) :
    (l.filter p).length + (l.filter (fun x => !p x)).length = l.length := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    cases h : p a <;> simp [h] <;> omega

/-- Exact universal shortlex rank: `rankOf (fun _ => true) w = 2 ^ w.length + valMSB w`. -/
theorem rankOf_univ (w : Word) : rankOf (fun _ => true) w = 2 ^ w.length + valMSB w := by
  set l₁ := (allWordsLe w.length).filter (fun u => shortlexLeBool u w)
  set l₂ := (List.range (dyadic w + 1)).map invDyadic
  have hp₁ : l₁.Pairwise shortlexLt :=
    (allWordsLe_pairwise_shortlexLt w.length).filter _
  have hp₂ : l₂.Pairwise shortlexLt := by
    rw [List.pairwise_map]
    exact (pairwise_lt_range (dyadic w + 1)).imp (fun {a b} h => by simpa [shortlexLt] using h)
  have hmem : ∀ u : Word, u ∈ l₁ ↔ u ∈ l₂ := by
    intro u
    simp only [l₁, l₂, List.mem_filter, mem_allWordsLe, shortlexLeBool_eq_true, List.mem_map,
      List.mem_range]
    constructor
    · rintro ⟨_, hle⟩
      exact ⟨dyadic u, by omega, invDyadic_dyadic u⟩
    · rintro ⟨k, hk, rfl⟩
      have hle : dyadic (invDyadic k) ≤ dyadic w := by simp; omega
      have hlen : (invDyadic k).length ≤ w.length := by
        by_contra hgt
        have hlt : shortlexLt w (invDyadic k) :=
          (shortlexLt_iff_len_or_valMSB w (invDyadic k)).mpr (Or.inl (by omega))
        unfold shortlexLt at hlt
        omega
      exact ⟨hlen, hle⟩
  have heq : l₁ = l₂ := eq_of_pairwise_shortlexLt_of_mem_iff hp₁ hp₂ hmem
  have hrank : rankOf (fun _ => true) w = l₁.length := by
    simp [rankOf, sliceLe, l₁]
  rw [hrank, heq]
  simp [l₂]

/-- Complementary rank conservation:
`rankOf S w + rankOf (complLang S) w = 2 ^ w.length + valMSB w`. -/
theorem rankOf_add_compl (S : Lang) (w : Word) :
    rankOf S w + rankOf (complLang S) w = 2 ^ w.length + valMSB w := by
  set base := (allWordsLe w.length).filter (fun u => shortlexLeBool u w)
  have hS : (sliceLe S w.length).filter (fun u => shortlexLeBool u w) = base.filter S := by
    simp only [sliceLe, base, List.filter_filter]
    congr 1; funext u; exact Bool.and_comm _ _
  have hC : (sliceLe (complLang S) w.length).filter (fun u => shortlexLeBool u w) =
      base.filter (fun u => !S u) := by
    simp only [sliceLe, complLang, base, List.filter_filter]
    congr 1; funext u; exact Bool.and_comm _ _
  have huniv : base.length = 2 ^ w.length + valMSB w := by
    have h := rankOf_univ w
    simpa [rankOf, sliceLe, base] using h
  simp only [rankOf, hS, hC]
  rw [list_filter_add_not base S, huniv]

/-- `P`-rankable languages are closed under complementation. -/
theorem isPRankable_compl {S : Lang} (hS : IsPRankable S) : IsPRankable (complLang S) := by
  rcases hS with ⟨pRk, c, d, hpRk⟩
  let pC : WProg := .binary .subBin (.unary (.consBit true) (.var 0)) (call1 pRk (.var 0))
  refine ⟨pC, c + 10, d + 2, fun w => ?_⟩
  rcases hpRk w with ⟨uR, huR, heR⟩
  have hcons : EvalTo (.unary (.consBit true) (.var 0)) [w] (true :: w) (1 + 1) := by
    simpa [evalWUnOp, wUnOpCost] using evalTo_unary (op := .consBit true) (evalTo_var 0 [w])
  have hcall := evalTo_call1 (evalTo_var 0 [w]) heR
  have hsub := evalTo_binary (op := .subBin) hcons hcall
  have hval_out : evalWBinOp .subBin (true :: w) (natToBin (rankOf S w)) =
      natToBin (rankOf (complLang S) w) := by
    have hsum := rankOf_add_compl S w
    have hconsV : valMSB (true :: w) = 2 ^ w.length + valMSB w := by simp [valMSB_cons]
    simp only [evalWBinOp, hconsV, valMSB_natToBin]
    congr 1; omega
  have hlenR : (natToBin (rankOf S w)).length ≤ w.length + 1 := by
    apply natToBin_length_le_of_lt_pow
    have hsum := rankOf_add_compl S w
    have hlt := valMSB_lt_two_pow w
    rw [pow_succ]; omega
  refine ⟨_, ?_, by simpa [pC, hval_out] using hsub⟩
  have h1 : 1 ≤ (w.length + 1) ^ (d + 2) := Nat.one_le_pow _ _ (by omega)
  have hlin : w.length + 1 ≤ (w.length + 1) ^ (d + 2) := Nat.le_self_pow (by omega) _
  have hd_le : (w.length + 1) ^ d ≤ (w.length + 1) ^ (d + 2) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  have hcu : uR ≤ c * (w.length + 1) ^ (d + 2) := le_trans huR (Nat.mul_le_mul_left c hd_le)
  have hdist : (c + 10) * (w.length + 1) ^ (d + 2) =
      c * (w.length + 1) ^ (d + 2) + 10 * (w.length + 1) ^ (d + 2) := by ring
  simp only [wBinOpCost, List.length_cons]
  omega

/-- Exact rank at `invDyadic 0 = []`. -/
theorem rankOf_invDyadic_zero (S : Lang) :
    rankOf S (invDyadic 0) = if S [] then 1 else 0 := by
  rw [invDyadic_zero]
  cases h : S [] <;> simp [rankOf, sliceLe, allWordsLe, allWords, shortlexLeBool, h]

/-- Exact one-step recurrence of `rankOf S` along the shortlex enumeration `invDyadic d`. -/
theorem rankOf_invDyadic_succ (S : Lang) (d : Nat) :
    rankOf S (invDyadic (d + 1)) =
      rankOf S (invDyadic d) + if S (invDyadic (d + 1)) then 1 else 0 := by
  set w₀ := invDyadic d
  set w₁ := invDyadic (d + 1)
  set l₀ := (sliceLe S w₀.length).filter (fun u => shortlexLeBool u w₀)
  set l₁ := (sliceLe S w₁.length).filter (fun u => shortlexLeBool u w₁)
  have hp₀ : l₀.Pairwise shortlexLt := (sliceLe_pairwise_shortlexLt S w₀.length).filter _
  have hp₁ : l₁.Pairwise shortlexLt := (sliceLe_pairwise_shortlexLt S w₁.length).filter _
  have hlen_of_dy : ∀ (u v : Word), dyadic u ≤ dyadic v → u.length ≤ v.length := by
    intro u v hle
    by_contra hgt
    have hlt : shortlexLt v u := (shortlexLt_iff_len_or_valMSB v u).mpr (Or.inl (by omega))
    unfold shortlexLt at hlt; omega
  have hmem₀ : ∀ u : Word, u ∈ l₀ ↔ S u = true ∧ dyadic u ≤ d := by
    intro u
    simp only [l₀, List.mem_filter, mem_sliceLe, shortlexLeBool_eq_true, w₀, dyadic_invDyadic]
    exact ⟨fun ⟨⟨_, hS⟩, hd⟩ => ⟨hS, hd⟩, fun ⟨hS, hd⟩ =>
      ⟨⟨hlen_of_dy u (invDyadic d) (by simpa using hd), hS⟩, hd⟩⟩
  have hmem₁ : ∀ u : Word, u ∈ l₁ ↔ S u = true ∧ dyadic u ≤ d + 1 := by
    intro u
    simp only [l₁, List.mem_filter, mem_sliceLe, shortlexLeBool_eq_true, w₁, dyadic_invDyadic]
    exact ⟨fun ⟨⟨_, hS⟩, hd⟩ => ⟨hS, hd⟩, fun ⟨hS, hd⟩ =>
      ⟨⟨hlen_of_dy u (invDyadic (d + 1)) (by simpa using hd), hS⟩, hd⟩⟩
  cases hSw₁ : S w₁ with
  | false =>
    have heq : l₁ = l₀ := by
      apply eq_of_pairwise_shortlexLt_of_mem_iff hp₁ hp₀
      intro u
      rw [hmem₁, hmem₀]
      constructor
      · rintro ⟨hSu, hd⟩
        refine ⟨hSu, ?_⟩
        by_contra hgt
        have hdeq : dyadic u = d + 1 := by omega
        have hueq : u = w₁ := dyadic_injective (by simpa [w₁] using hdeq)
        rw [hueq, hSw₁] at hSu; cases hSu
      · rintro ⟨hSu, hd⟩; exact ⟨hSu, by omega⟩
    simp [rankOf, l₁, l₀, heq]
  | true =>
    have hp₀' : (l₀ ++ [w₁]).Pairwise shortlexLt := by
      rw [List.pairwise_append]
      refine ⟨hp₀, by simp, fun a ha b hb => ?_⟩
      simp only [List.mem_singleton] at hb; subst hb
      have hd := (hmem₀ a).mp ha
      unfold shortlexLt; simp only [w₁, dyadic_invDyadic]; omega
    have heq : l₁ = l₀ ++ [w₁] := by
      apply eq_of_pairwise_shortlexLt_of_mem_iff hp₁ hp₀'
      intro u
      rw [hmem₁, List.mem_append, List.mem_singleton, hmem₀]
      constructor
      · rintro ⟨hSu, hd⟩
        by_cases hlt : dyadic u ≤ d
        · exact Or.inl ⟨hSu, hlt⟩
        · right
          have hdeq : dyadic u = d + 1 := by omega
          exact dyadic_injective (by simpa [w₁] using hdeq)
      · rintro (⟨hSu, hd⟩ | rfl)
        · exact ⟨hSu, by omega⟩
        · exact ⟨hSw₁, by simp [w₁]⟩
    simp [rankOf, l₁, l₀, heq]

/-- Monotonicity of `rankOf S` along the shortlex order. -/
theorem rankOf_invDyadic_mono (S : Lang) {a b : Nat} (h : a ≤ b) :
    rankOf S (invDyadic a) ≤ rankOf S (invDyadic b) := by
  induction b with
  | zero =>
    have : a = 0 := by omega
    subst this; exact le_rfl
  | succ b ih =>
    by_cases heq : a = b + 1
    · subst heq; exact le_rfl
    · have h1 := ih (by omega)
      rw [rankOf_invDyadic_succ]
      omega

/-- Exact predecessor identity: for any nonempty word `w`,
`rankOf S w = rankOf S (invDyadic (dyadic w - 1)) + if S w then 1 else 0`. -/
theorem rankOf_prevShortlex (S : Lang) {w : Word} (hne : w ≠ []) :
    rankOf S w = rankOf S (invDyadic (dyadic w - 1)) + if S w then 1 else 0 := by
  have hpos : 1 ≤ dyadic w := by
    have hl : 1 ≤ w.length := List.length_pos_of_ne_nil hne
    have h2 : 2 ≤ 2 ^ w.length := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ w.length := Nat.pow_le_pow_right (by omega) hl
    simp only [dyadic]; omega
  have h1 := rankOf_invDyadic_succ S (dyadic w - 1)
  have hadd : dyadic w - 1 + 1 = dyadic w := by omega
  rw [hadd, invDyadic_dyadic] at h1
  exact h1

/-- Every word belonging to `S` has positive rank (`1 ≤ rankOf S w`). -/
theorem rankOf_pos_of_mem {S : Lang} {w : Word} (h : S w = true) : 1 ≤ rankOf S w := by
  cases w with
  | nil =>
    have h0 := rankOf_invDyadic_zero S
    rw [invDyadic_zero] at h0
    simp [h0, h]
  | cons a tl =>
    rw [rankOf_prevShortlex S (List.cons_ne_nil a tl), h]
    simp only [↓reduceIte]; omega

/-- Every `P`-rankable language belongs to `P`: membership of `w` is decided by comparing
`rankOf S w` with `rankOf S (prevShortlex w)`. -/
theorem isPRankable_implies_inP {S : Lang} (hS : IsPRankable S) : InP S := by
  rcases hS with ⟨pRk, c, d, hpRk⟩
  let prevE : WProg :=
    .unary .tailW (.binary .subBin (.unary (.consBit true) (.var 0)) (.const [true]))
  let decP : WProg :=
    .ite (.unary .isNil (.var 0))
      (.unary .notBit (.unary .isNil (call1 pRk (.var 0))))
      (.unary .notBit (.binary .eqWord (call1 pRk (.var 0)) (call1 pRk prevE)))
  refine ⟨2 * c + 20, d + 2, decP, fun w => ?_⟩
  have hisN : EvalTo (.unary .isNil (.var 0)) [w] [w.isEmpty] (1 + 1) := by
    simpa [evalWUnOp, wUnOpCost] using evalTo_unary (op := .isNil) (evalTo_var 0 [w])
  rcases hpRk w with ⟨uR, huR, heR⟩
  have hcallW := evalTo_call1 (evalTo_var 0 [w]) heR
  have h1p : 1 ≤ (w.length + 1) ^ (d + 2) := Nat.one_le_pow _ _ (by omega)
  have hlin : w.length + 1 ≤ (w.length + 1) ^ (d + 2) := Nat.le_self_pow (by omega) _
  have hd_le : (w.length + 1) ^ d ≤ (w.length + 1) ^ (d + 2) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  have hcu : uR ≤ c * (w.length + 1) ^ (d + 2) := le_trans huR (Nat.mul_le_mul_left c hd_le)
  have hdist : (2 * c + 20) * (w.length + 1) ^ (d + 2) =
      2 * (c * (w.length + 1) ^ (d + 2)) + 20 * (w.length + 1) ^ (d + 2) := by ring
  cases w with
  | nil =>
    have h0 : rankOf S [] = if S [] then 1 else 0 := by
      have := rankOf_invDyadic_zero S
      rwa [invDyadic_zero] at this
    have hnil := evalTo_unary (op := .isNil) hcallW
    have hnot := evalTo_unary (op := .notBit) hnil
    have hite := evalTo_ite_true
      (f := .unary .notBit (.binary .eqWord (call1 pRk (.var 0)) (call1 pRk prevE)))
      hisN rfl hnot
    have hout : evalWUnOp .notBit (evalWUnOp .isNil (natToBin (rankOf S []))) = [S []] := by
      rw [h0]
      cases S [] <;> simp [evalWUnOp]
    refine ⟨_, ?_, by simpa [decP, hout] using hite⟩
    simp only [wUnOpCost, List.length_nil] at *; omega
  | cons a tl =>
    set w := a :: tl
    set prev := invDyadic (dyadic w - 1)
    have hne : w ≠ [] := List.cons_ne_nil a tl
    have hdy_pos : 1 ≤ dyadic w := by
      have h2 : 2 ≤ 2 ^ w.length := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ w.length := Nat.pow_le_pow_right (by omega) (by simp [w])
      simp only [dyadic]; omega
    have hcons : EvalTo (.unary (.consBit true) (.var 0)) [w] (true :: w) (1 + 1) := by
      simpa [evalWUnOp, wUnOpCost] using evalTo_unary (op := .consBit true) (evalTo_var 0 [w])
    have hsub := evalTo_binary (op := .subBin) hcons (evalTo_const [true] [w])
    have hsub_val : evalWBinOp .subBin (true :: w) [true] = natToBin (dyadic w) := by
      have h1 : valMSB (true :: w) = 2 ^ w.length + valMSB w := by simp [valMSB_cons]
      have h2 : valMSB [true] = 1 := by decide
      simp only [evalWBinOp, h1, h2, dyadic]
    have htail := evalTo_unary (op := .tailW) (by simpa [hsub_val] using hsub)
    have htail_val : evalWUnOp .tailW (natToBin (dyadic w)) = prev := by
      simp only [evalWUnOp, prev, invDyadic, show dyadic w - 1 + 1 = dyadic w by omega]
    have hprevE : EvalTo prevE [w] prev
        (4 + wBinOpCost WBinOp.subBin (true :: w) [true] + wUnOpCost WUnOp.tailW (natToBin (dyadic w))) := by
      simpa [prevE, htail_val] using htail
    rcases hpRk prev with ⟨uP, huP, heP⟩
    have hcallP := evalTo_call1 hprevE heP
    have heqE := evalTo_binary (op := .eqWord) hcallW hcallP
    have hnot := evalTo_unary (op := .notBit) heqE
    have hite := evalTo_ite_false (t := .unary .notBit (.unary .isNil (call1 pRk (.var 0))))
      hisN rfl hnot
    have hprev_len : prev.length ≤ w.length := by
      by_contra hgt
      have hlt : shortlexLt w prev := (shortlexLt_iff_len_or_valMSB w prev).mpr (Or.inl (by omega))
      unfold shortlexLt at hlt; simp only [prev, dyadic_invDyadic] at hlt; omega
    have huP_le : uP ≤ c * (w.length + 1) ^ (d + 2) :=
      le_trans huP (Nat.mul_le_mul_left c
        (le_trans (Nat.pow_le_pow_left (by omega) d) hd_le))
    have hlenW : (natToBin (rankOf S w)).length ≤ w.length + 1 := by
      apply natToBin_length_le_of_lt_pow
      have hsum := rankOf_add_compl S w
      have hlt := valMSB_lt_two_pow w
      rw [pow_succ]; omega
    have hlenP : (natToBin (rankOf S prev)).length ≤ w.length + 1 := by
      apply natToBin_length_le_of_lt_pow
      have hsum := rankOf_add_compl S prev
      have hlt := valMSB_lt_two_pow prev
      have hpow : 2 ^ (prev.length + 1) ≤ 2 ^ (w.length + 1) :=
        Nat.pow_le_pow_right (by omega) (by omega)
      rw [pow_succ] at hpow ⊢; omega
    have hout : evalWUnOp .notBit (evalWBinOp .eqWord (natToBin (rankOf S w)) (natToBin (rankOf S prev))) =
        [S w] := by
      have hrec := rankOf_prevShortlex S hne
      cases hSw : S w with
      | false =>
        have hreq : rankOf S w = rankOf S prev := by simpa [prev, hSw] using hrec
        simp [evalWUnOp, evalWBinOp, hreq]
      | true =>
        have hrne : natToBin (rankOf S w) ≠ natToBin (rankOf S prev) := by
          intro heq
          have hv := congrArg valMSB heq
          simp only [valMSB_natToBin, prev] at hv
          simp only [hSw, ↓reduceIte] at hrec; omega
        simp [evalWUnOp, evalWBinOp, beq_false_of_ne hrne]
    refine ⟨_, ?_, by simpa [decP, hout] using hite⟩
    simp only [wUnOpCost, wBinOpCost, List.length_cons, List.length_nil] at *
    have hmax1 : max (w.length + 1) 1 ≤ w.length + 1 := by omega
    have hmax2 : max (natToBin (rankOf S w)).length (natToBin (rankOf S prev)).length ≤ w.length + 1 := by omega
    omega

/-- One step of reversing an encoded word list: pops `(hd, tl)` from `fstW acc` and prepends
`hd` onto `sndW acc`. -/
def progRevWordListStep : WProg :=
  .letE (.unary .fstW (.var 1))
    (.ite (.unary .isNil (.var 0))
      (.var 2)
      (.binary .pairW (.unary .sndW (.var 0))
        (.binary .pairW (.unary .fstW (.var 0)) (.unary .sndW (.var 2)))))

/-- Concrete `WProg` reversing an encoded word list `encodeWordList ws` into
`encodeWordList ws.reverse`. -/
def progRevWordList : WProg :=
  .unary .sndW (.loopBits (.var 0) (.binary .pairW (.var 0) (.const [])) progRevWordListStep)

/-- Exact evaluation and quadratic step bound for `progRevWordList`. -/
theorem evalTo_progRevWordList (ws : List Word) :
    ∃ u ≤ (encodeWordList ws).length * (30 * (encodeWordList ws).length + 24) +
        4 * (encodeWordList ws).length + 16,
      EvalTo progRevWordList [encodeWordList ws] (encodeWordList ws.reverse) u := by
  set L := encodeWordList ws
  have hloop : ∀ (bs : Word) (rem rev : List Word),
      rem.length ≤ bs.length →
      (encodeWordList rem).length + (encodeWordList rev).length ≤ L.length →
      ∃ u ≤ bs.length * (30 * L.length + 24),
        EvalLoopTo bs progRevWordListStep [L]
          (pairWord (encodeWordList rem) (encodeWordList rev))
          (pairWord [] (encodeWordList (rem.reverse ++ rev))) u := by
    intro bs
    induction bs with
    | nil =>
      intro rem rev hge _
      have hrem : rem = [] := by simpa using hge
      subst hrem
      exact ⟨0, by simp, evalLoopTo_nil _ _ _⟩
    | cons b bs ih =>
      intro rem rev hge hlen
      set acc := pairWord (encodeWordList rem) (encodeWordList rev)
      set e0 := [[b], acc, L]
      have hacc_le : acc.length ≤ 2 * L.length + 2 := by
        simp only [acc, pairWord_length]; omega
      have hfst : EvalTo (.unary .fstW (.var 1)) e0 (encodeWordList rem) (1 + (acc.length + 1)) := by
        simpa [evalWUnOp, wUnOpCost, e0, acc] using evalTo_unary (op := .fstW) (evalTo_var 1 e0)
      set e1 := encodeWordList rem :: e0
      have hisNil : EvalTo (.unary .isNil (.var 0)) e1 [(encodeWordList rem).isEmpty] (1 + 1) := by
        simpa [evalWUnOp, wUnOpCost, e1] using evalTo_unary (op := .isNil) (evalTo_var 0 e1)
      cases rem with
      | nil =>
        have hite := evalTo_ite_true
          (f := .binary .pairW (.unary .sndW (.var 0))
            (.binary .pairW (.unary .fstW (.var 0)) (.unary .sndW (.var 2))))
          hisNil rfl (evalTo_var 2 e1)
        have hstep := evalTo_letE hfst hite
        rcases ih [] rev (by simp) (by simpa using hlen) with ⟨u₂, hu₂, hrest⟩
        refine ⟨_, ?_, evalLoopTo_cons (by simpa [progRevWordListStep, e1, e0, acc] using hstep) hrest⟩
        simp only [List.length_cons, Nat.succ_mul] at *; omega
      | cons hd tl =>
        have hne_enc : (encodeWordList (hd :: tl)).isEmpty = false := by
          simp [encodeWordList, pairWord]
        have hsndR : EvalTo (.unary .sndW (.var 0)) e1 (encodeWordList tl)
            (1 + ((encodeWordList (hd :: tl)).length + 1)) := by
          simpa [evalWUnOp, wUnOpCost, e1, encodeWordList] using
            evalTo_unary (op := .sndW) (evalTo_var 0 e1)
        have hhdR : EvalTo (.unary .fstW (.var 0)) e1 hd
            (1 + ((encodeWordList (hd :: tl)).length + 1)) := by
          simpa [evalWUnOp, wUnOpCost, e1, encodeWordList] using
            evalTo_unary (op := .fstW) (evalTo_var 0 e1)
        have hsndA : EvalTo (.unary .sndW (.var 2)) e1 (encodeWordList rev) (1 + (acc.length + 1)) := by
          simpa [evalWUnOp, wUnOpCost, e1, e0, acc] using
            evalTo_unary (op := .sndW) (evalTo_var 2 e1)
        have hp1 := evalTo_binary (op := .pairW) hhdR hsndA
        have hp2 := evalTo_binary (op := .pairW) hsndR hp1
        have hite := evalTo_ite_false (t := .var 2) hisNil (by simp [hne_enc]) hp2
        have hstep := evalTo_letE hfst hite
        have hlen_next : (encodeWordList tl).length + (encodeWordList (hd :: rev)).length ≤ L.length := by
          simp only [encodeWordList, pairWord_length] at hlen ⊢; omega
        rcases ih tl (hd :: rev) (by simp at hge; omega) hlen_next with ⟨u₂, hu₂, hrest⟩
        have hrev_eq : (hd :: tl).reverse ++ rev = tl.reverse ++ (hd :: rev) := by simp
        rw [hrev_eq]
        refine ⟨_, ?_, evalLoopTo_cons
          (by simpa [progRevWordListStep, evalWBinOp, e1, e0, acc, encodeWordList] using hstep) hrest⟩
        have hhd_le : hd.length ≤ L.length := by
          simp only [encodeWordList, pairWord_length] at hlen; omega
        have htl_le : (encodeWordList tl).length ≤ L.length := by
          simp only [encodeWordList, pairWord_length] at hlen; omega
        have hrev_le : (encodeWordList rev).length ≤ L.length := by omega
        have he_eq : (encodeWordList (hd :: tl)).length =
            2 * hd.length + (encodeWordList tl).length + 1 := by
          simp [encodeWordList, pairWord_length]
        simp only [wBinOpCost, pairWord_length, List.length_cons, Nat.succ_mul] at *
        omega
  have hinit := evalTo_binary (op := .pairW) (evalTo_var 0 [L]) (evalTo_const [] [L])
  rcases hloop L ws [] (length_le_encodeWordList_length ws) (by simp [L, encodeWordList]) with
    ⟨uL, huL, hlp⟩
  have hlp' := evalTo_loopBits (evalTo_var 0 [L]) (by simpa [evalWBinOp, encodeWordList] using hinit) hlp
  have hout := evalTo_unary (op := .sndW) hlp'
  refine ⟨_, ?_, by simpa [progRevWordList, evalWUnOp, wUnOpCost, encodeWordList] using hout⟩
  have hrev_len : (encodeWordList ws.reverse).length = L.length := by
    have haux : ∀ l : List Word, (encodeWordList l.reverse).length = (encodeWordList l).length := by
      intro l
      induction l with
      | nil => rfl
      | cons a tl ih =>
        rw [List.reverse_cons, encodeWordList_append, List.length_append, ih]
        simp [encodeWordList, pairWord_length]; omega
    exact haux ws
  simp only [wBinOpCost, List.length_nil, hrev_len] at *
  omega

/-- `P`-printable languages are closed under intersection with any language in `P`. -/
theorem isPPrintable_inter_inP {S A : Lang} (hS : IsPPrintable S) (hA : InP A) :
    IsPPrintable (fun w => S w && A w) := by
  rcases hS with ⟨pS, cS, dS, hpS⟩
  rcases hA with ⟨cA, dA, pA, hpA⟩
  let step : WProg :=
    .letE (.unary .fstW (.var 1))
      (.ite (.unary .isNil (.var 0))
        (.var 2)
        (.letE (.unary .fstW (.var 0))
          (.letE (.unary .sndW (.var 1))
            (.ite (call1 pA (.var 1))
              (.binary .pairW (.var 0) (.binary .pairW (.var 1) (.unary .sndW (.var 4))))
              (.binary .pairW (.var 0) (.unary .sndW (.var 4)))))))
  let pOut : WProg :=
    .letE (call1 pS (.var 0))
      (call1 progRevWordList
        (.unary .sndW (.loopBits (.var 0) (.binary .pairW (.var 0) (.const [])) step)))
  set D := 2 * dS + dA + 6
  set C := 200 * (cS + 2) ^ 2 * (cA + 2) + 200
  refine ⟨pOut, C, D, fun n => ?_⟩
  rcases hpS n with ⟨uS, huS, heS⟩
  set ws := sliceLe S n
  set L := encodeWordList ws
  have hL_le : L.length ≤ n + uS := by
    have := evalW_singleton_length_le (heS uS le_rfl)
    simpa [tally_length, L, ws] using this
  have hloop : ∀ (bs : Word) (rem rev : List Word),
      rem.length ≤ bs.length →
      (∀ w ∈ rem, w.length ≤ n) →
      (encodeWordList rem).length + (encodeWordList rev).length ≤ L.length →
      ∃ u ≤ bs.length * (cA * (n + 1) ^ dA + 30 * L.length + 30),
        EvalLoopTo bs step [L, tally n]
          (pairWord (encodeWordList rem) (encodeWordList rev))
          (pairWord [] (encodeWordList ((rem.filter A).reverse ++ rev))) u := by
    intro bs
    induction bs with
    | nil =>
      intro rem rev hge _ _
      have hrem : rem = [] := by simpa using hge
      subst hrem
      exact ⟨0, by simp, evalLoopTo_nil _ _ _⟩
    | cons b bs ih =>
      intro rem rev hge hwn hlen
      set acc := pairWord (encodeWordList rem) (encodeWordList rev)
      set e0 := [[b], acc, L, tally n]
      have hacc_le : acc.length ≤ 2 * L.length + 2 := by simp only [acc, pairWord_length]; omega
      have hfst : EvalTo (.unary .fstW (.var 1)) e0 (encodeWordList rem) (1 + (acc.length + 1)) := by
        simpa [evalWUnOp, wUnOpCost, e0, acc] using evalTo_unary (op := .fstW) (evalTo_var 1 e0)
      set e1 := encodeWordList rem :: e0
      have hisNil : EvalTo (.unary .isNil (.var 0)) e1 [(encodeWordList rem).isEmpty] (1 + 1) := by
        simpa [evalWUnOp, wUnOpCost, e1] using evalTo_unary (op := .isNil) (evalTo_var 0 e1)
      cases rem with
      | nil =>
        have hite := evalTo_ite_true
          (f := .letE (.unary .fstW (.var 0))
            (.letE (.unary .sndW (.var 1))
              (.ite (call1 pA (.var 1))
                (.binary .pairW (.var 0) (.binary .pairW (.var 1) (.unary .sndW (.var 4))))
                (.binary .pairW (.var 0) (.unary .sndW (.var 4))))))
          hisNil rfl (evalTo_var 2 e1)
        have hstep := evalTo_letE hfst hite
        rcases ih [] rev (by simp) (by simp) (by simpa using hlen) with ⟨u₂, hu₂, hrest⟩
        refine ⟨_, ?_, evalLoopTo_cons (by simpa [step, e1, e0, acc] using hstep) hrest⟩
        simp only [List.length_cons, Nat.succ_mul] at *; omega
      | cons hd tl =>
        have hne_enc : (encodeWordList (hd :: tl)).isEmpty = false := by
          simp [encodeWordList, pairWord]
        have hhdR : EvalTo (.unary .fstW (.var 0)) e1 hd
            (1 + ((encodeWordList (hd :: tl)).length + 1)) := by
          simpa [evalWUnOp, wUnOpCost, e1, encodeWordList] using
            evalTo_unary (op := .fstW) (evalTo_var 0 e1)
        set e2 := hd :: e1
        have htlR : EvalTo (.unary .sndW (.var 1)) e2 (encodeWordList tl)
            (1 + ((encodeWordList (hd :: tl)).length + 1)) := by
          simpa [evalWUnOp, wUnOpCost, e2, e1, encodeWordList] using
            evalTo_unary (op := .sndW) (evalTo_var 1 e2)
        set e3 := encodeWordList tl :: e2
        have hhd_n : hd.length ≤ n := hwn hd List.mem_cons_self
        rcases hpA hd with ⟨uA, huA, heA⟩
        dsimp only at huA heA
        have huA_n : uA ≤ cA * (n + 1) ^ dA :=
          le_trans huA (Nat.mul_le_mul_left cA (Nat.pow_le_pow_left (by omega) dA))
        have hcallA := evalTo_call1 (evalTo_var 1 e3) heA
        have hsndA : EvalTo (.unary .sndW (.var 4)) e3 (encodeWordList rev) (1 + (acc.length + 1)) := by
          simpa [evalWUnOp, wUnOpCost, e3, e2, e1, e0, acc] using
            evalTo_unary (op := .sndW) (evalTo_var 4 e3)
        have hhd_le : hd.length ≤ L.length := by
          simp only [encodeWordList, pairWord_length] at hlen; omega
        have htl_le : (encodeWordList tl).length ≤ L.length := by
          simp only [encodeWordList, pairWord_length] at hlen; omega
        have hrev_le : (encodeWordList rev).length ≤ L.length := by omega
        cases hAhd : A hd with
        | true =>
          rw [hAhd] at hcallA
          have hp1 := evalTo_binary (op := .pairW) (evalTo_var 1 e3) hsndA
          have hp2 := evalTo_binary (op := .pairW) (evalTo_var 0 e3) hp1
          have hite := evalTo_ite_true
            (f := .binary .pairW (.var 0) (.unary .sndW (.var 4))) hcallA rfl hp2
          have hstep := evalTo_letE hfst (evalTo_ite_false (t := .var 2) hisNil (by simp [hne_enc])
            (evalTo_letE hhdR (evalTo_letE htlR hite)))
          have hlen_next : (encodeWordList tl).length + (encodeWordList (hd :: rev)).length ≤ L.length := by
            simp only [encodeWordList, pairWord_length] at hlen ⊢; omega
          rcases ih tl (hd :: rev) (by simp at hge; omega)
            (fun w hw => hwn w (List.mem_cons_of_mem hd hw)) hlen_next with ⟨u₂, hu₂, hrest⟩
          have hfilt : ((hd :: tl).filter A).reverse ++ rev = (tl.filter A).reverse ++ (hd :: rev) := by
            simp [hAhd]
          rw [hfilt]
          refine ⟨_, ?_, evalLoopTo_cons
            (by simpa [step, evalWBinOp, e3, e2, e1, e0, acc, encodeWordList] using hstep) hrest⟩
          have he_eq : (encodeWordList (hd :: tl)).length =
              2 * hd.length + (encodeWordList tl).length + 1 := by
            simp [encodeWordList, pairWord_length]
          simp only [wBinOpCost, pairWord_length, List.length_cons, Nat.succ_mul] at *
          omega
        | false =>
          rw [hAhd] at hcallA
          have hp2 := evalTo_binary (op := .pairW) (evalTo_var 0 e3) hsndA
          have hite := evalTo_ite_false
            (t := .binary .pairW (.var 0) (.binary .pairW (.var 1) (.unary .sndW (.var 4))))
            hcallA rfl hp2
          have hstep := evalTo_letE hfst (evalTo_ite_false (t := .var 2) hisNil (by simp [hne_enc])
            (evalTo_letE hhdR (evalTo_letE htlR hite)))
          have hlen_next : (encodeWordList tl).length + (encodeWordList rev).length ≤ L.length := by
            simp only [encodeWordList, pairWord_length] at hlen; omega
          rcases ih tl rev (by simp at hge; omega)
            (fun w hw => hwn w (List.mem_cons_of_mem hd hw)) hlen_next with ⟨u₂, hu₂, hrest⟩
          have hfilt : ((hd :: tl).filter A).reverse ++ rev = (tl.filter A).reverse ++ rev := by
            simp [hAhd]
          rw [hfilt]
          refine ⟨_, ?_, evalLoopTo_cons
            (by simpa [step, evalWBinOp, e3, e2, e1, e0, acc, encodeWordList] using hstep) hrest⟩
          have he_eq : (encodeWordList (hd :: tl)).length =
              2 * hd.length + (encodeWordList tl).length + 1 := by
            simp [encodeWordList, pairWord_length]
          simp only [wBinOpCost, List.length_cons, Nat.succ_mul] at *
          omega
  have hcallS := evalTo_call1 (evalTo_var 0 [tally n]) heS
  have hinit := evalTo_binary (op := .pairW) (evalTo_var 0 [L, tally n]) (evalTo_const [] [L, tally n])
  rcases hloop L ws [] (length_le_encodeWordList_length ws)
    (fun w hw => ((mem_sliceLe S n w).mp hw).1) (by simp [L, encodeWordList]) with ⟨uL, huL, hlp⟩
  have hlp' := evalTo_loopBits (evalTo_var 0 [L, tally n])
    (by simpa [evalWBinOp, encodeWordList] using hinit) hlp
  have hsnd := evalTo_unary (op := .sndW) hlp'
  rcases evalTo_progRevWordList (ws.filter A).reverse with ⟨uRv, huRv, heRv⟩
  have hcallRv := evalTo_call1 (by simpa [evalWUnOp, wUnOpCost, encodeWordList] using hsnd) heRv
  have hlet := evalTo_letE hcallS hcallRv
  have hfilt_eq : (ws.filter A).reverse.reverse = sliceLe (fun w => S w && A w) n := by
    rw [List.reverse_reverse]
    simp only [ws, sliceLe, List.filter_filter]
    congr 1; funext w; exact Bool.and_comm _ _
  rw [hfilt_eq] at hlet
  refine ⟨_, ?_, hlet⟩
  have hsub_len : (encodeWordList (ws.filter A).reverse).length ≤ L.length := by
    have haux : ∀ l : List Word, (encodeWordList (l.filter A).reverse).length ≤ (encodeWordList l).length := by
      intro l
      induction l with
      | nil => simp [encodeWordList]
      | cons a tl ih =>
        cases h : A a with
        | false =>
          simp only [List.filter_cons, h, Bool.false_eq_true, ↓reduceIte, encodeWordList, pairWord_length]
          omega
        | true =>
          simp only [List.filter_cons, h, ↓reduceIte, List.reverse_cons, encodeWordList_append,
            encodeWordList, pairWord_length, List.length_append, List.length_nil]
          omega
    exact haux ws
  set M := (n + 1) ^ D
  have h1p : 1 ≤ M := Nat.one_le_pow _ _ (by omega)
  have hL_B : L.length ≤ (cS + 2) * (n + 1) ^ (dS + 1) := by
    have h1 : n ≤ (n + 1) ^ (dS + 1) := le_trans (Nat.le_succ n) (Nat.le_self_pow (by omega) _)
    have h2 : (n + 1) ^ dS ≤ (n + 1) ^ (dS + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    have h3 : (cS + 2) * (n + 1) ^ (dS + 1) = cS * (n + 1) ^ (dS + 1) + 2 * (n + 1) ^ (dS + 1) := by ring
    have h4 : uS ≤ cS * (n + 1) ^ (dS + 1) := le_trans huS (Nat.mul_le_mul_left cS h2)
    omega
  have hB_sq : ((cS + 2) * (n + 1) ^ (dS + 1)) ^ 2 ≤ (cS + 2) ^ 2 * M := by
    have h1 : ((cS + 2) * (n + 1) ^ (dS + 1)) ^ 2 = (cS + 2) ^ 2 * (n + 1) ^ (2 * dS + 2) := by
      rw [Nat.mul_pow, ← pow_mul]; congr 2; omega
    rw [h1]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by simp only [D]; omega))
  have hL_sq : L.length * L.length ≤ (cS + 2) ^ 2 * M := by
    have hsq : L.length * L.length = L.length ^ 2 := by ring
    rw [hsq]
    exact le_trans (Nat.pow_le_pow_left hL_B 2) hB_sq
  have hL_cA : L.length * (cA * (n + 1) ^ dA) ≤ (cS + 2) ^ 2 * (cA + 2) * M := by
    have h1 : (cS + 2) ≤ (cS + 2) ^ 2 := Nat.le_self_pow (by omega) _
    have h2 : cA ≤ cA + 2 := by omega
    have h3 : (n + 1) ^ (dS + 1) * (n + 1) ^ dA = (n + 1) ^ (dS + 1 + dA) := (pow_add _ _ _).symm
    have h4 : (n + 1) ^ (dS + 1 + dA) ≤ M := Nat.pow_le_pow_right (by omega) (by simp only [D]; omega)
    calc L.length * (cA * (n + 1) ^ dA)
        ≤ ((cS + 2) * (n + 1) ^ (dS + 1)) * ((cA + 2) * (n + 1) ^ dA) :=
          Nat.mul_le_mul hL_B (Nat.mul_le_mul_right _ h2)
      _ = (cS + 2) * (cA + 2) * ((n + 1) ^ (dS + 1) * (n + 1) ^ dA) := by ring
      _ ≤ (cS + 2) ^ 2 * (cA + 2) * M :=
          Nat.mul_le_mul (Nat.mul_le_mul_right _ h1) (by rw [h3]; exact h4)
  have hL_M : L.length ≤ (cS + 2) ^ 2 * M := by
    have h1 : (cS + 2) ≤ (cS + 2) ^ 2 := Nat.le_self_pow (by omega) _
    have h2 : (n + 1) ^ (dS + 1) ≤ M := Nat.pow_le_pow_right (by omega) (by simp only [D]; omega)
    exact le_trans hL_B (Nat.mul_le_mul h1 h2)
  have huS_M : uS ≤ (cS + 2) ^ 2 * M := by
    have h1 : cS ≤ (cS + 2) ^ 2 := by nlinarith
    have h2 : (n + 1) ^ dS ≤ M := Nat.pow_le_pow_right (by omega) (by simp only [D]; omega)
    exact le_trans huS (Nat.mul_le_mul h1 h2)
  have hP1 : (cS + 2) ^ 2 * M ≤ (cS + 2) ^ 2 * (cA + 2) * M :=
    le_trans (Nat.le_mul_of_pos_right _ (by omega : 0 < cA + 2)) (by
      have : (cS + 2) ^ 2 * M * (cA + 2) = (cS + 2) ^ 2 * (cA + 2) * M := by ring
      rw [this])
  set Pbig := (cS + 2) ^ 2 * (cA + 2) * M
  have hmulL : L.length * (cA * (n + 1) ^ dA + 30 * L.length + 30) =
      L.length * (cA * (n + 1) ^ dA) + 30 * (L.length * L.length) + 30 * L.length := by ring
  have hmulR : (encodeWordList (ws.filter A).reverse).length *
      (30 * (encodeWordList (ws.filter A).reverse).length + 24) ≤
      30 * (L.length * L.length) + 24 * L.length := by
    have h1 := Nat.mul_le_mul hsub_len (Nat.add_le_add_right (Nat.mul_le_mul_left 30 hsub_len) 24)
    have h2 : L.length * (30 * L.length + 24) = 30 * (L.length * L.length) + 24 * L.length := by ring
    omega
  have hdistC : C * M = 200 * Pbig + 200 * M := by simp only [C, Pbig]; ring
  simp only [wBinOpCost, List.length_nil] at *
  omega


/-! ## Section 4: Unconditional Separations and Sharpness Witnesses -/

/-- Every polynomial `a * (n + 1) ^ b` is eventually bounded by `2 ^ n` for all sufficiently
large `n`. -/
theorem exists_forall_poly_le_two_pow (a b : Nat) :
    ∃ N₀ : Nat, ∀ n : Nat, N₀ ≤ n → a * (n + 1) ^ b ≤ 2 ^ n := by
  induction b generalizing a with
  | zero =>
    refine ⟨a, fun n hn => ?_⟩
    simp only [pow_zero, Nat.mul_one]
    exact le_trans (le_of_lt Nat.lt_two_pow_self) (Nat.pow_le_pow_right (by omega) hn)
  | succ b ih =>
    rcases ih (a * 2 ^ (b + 1)) with ⟨M₁, hM₁⟩
    refine ⟨2 * max M₁ 1, fun n hn => ?_⟩
    set m := n / 2
    have hm1 : M₁ ≤ m := by omega
    have hm_pos : 1 ≤ m := by omega
    have h2m : 2 * m ≤ n := by omega
    have hn1 : n + 1 ≤ 2 * (m + 1) := by omega
    have hpow1 : a * (n + 1) ^ (b + 1) ≤ a * (2 * (m + 1)) ^ (b + 1) :=
      Nat.mul_le_mul_left a (Nat.pow_le_pow_left hn1 (b + 1))
    have hsplit : a * (2 * (m + 1)) ^ (b + 1) =
        (a * 2 ^ (b + 1) * (m + 1) ^ b) * (m + 1) := by
      rw [Nat.mul_pow, pow_succ]; ring
    have hleft : a * 2 ^ (b + 1) * (m + 1) ^ b ≤ 2 ^ m := hM₁ m hm1
    have hright : m + 1 ≤ 2 ^ m := Nat.lt_two_pow_self
    calc a * (n + 1) ^ (b + 1)
        ≤ (a * 2 ^ (b + 1) * (m + 1) ^ b) * (m + 1) := by rw [← hsplit]; exact hpow1
      _ ≤ 2 ^ m * 2 ^ m := Nat.mul_le_mul hleft hright
      _ = 2 ^ (2 * m) := by rw [← pow_add, show m + m = 2 * m by omega]
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) h2m

/-- The universal language `{0, 1}^*` accepting every binary word. -/
def univLang : Lang := fun _ => true

/-- **Unconditional Separation 1 (`InP ∩ IsPRankable ⊄ IsPPrintable`):**
The universal language `{0, 1}^*` belongs to `P`, is exponentially dense, and is `P`-rankable
(`rankOf univLang w = 2 ^ |w| + valMSB w`, computed in 2 steps by `consBit true`), yet is neither
polynomially sparse nor `P`-printable. -/
theorem univ_inP_isPRankable_not_pPrintable :
    InP univLang ∧ IsExpDense univLang ∧ IsPRankable univLang ∧
      ¬ IsSparse univLang ∧ ¬ IsPPrintable univLang := by
  have hInP : InP univLang := by
    refine ⟨4, 0, .const [true], fun x => ?_⟩
    refine ⟨[true].length + 1, by simp, evalTo_const [true] [x]⟩
  have hDense : IsExpDense univLang := by
    refine ⟨1, le_rfl, fun n _ => ?_⟩
    have hu : univLang = (fun _ => true) := rfl
    simp [censusEq, sliceEq, hu]
  have hRank : IsPRankable univLang := by
    refine ⟨.unary (.consBit true) (.var 0), 4, 0, fun w => ?_⟩
    have hu : univLang = (fun _ => true) := rfl
    have hval : evalWUnOp (.consBit true) w = natToBin (rankOf univLang w) := by
      simp only [evalWUnOp, hu, rankOf_univ, natToBin_two_pow_add_valMSB]
    refine ⟨1 + 1, by simp, ?_⟩
    simpa [wUnOpCost, hval] using evalTo_unary (op := .consBit true) (evalTo_var 0 [w])
  have hNotSp : ¬ IsSparse univLang := isExpDense_implies_not_isSparse hDense
  have hNotPr : ¬ IsPPrintable univLang := fun h => hNotSp (isPPrintable_implies_isSparse h)
  exact ⟨hInP, hDense, hRank, hNotSp, hNotPr⟩

/-- Total `EvalTo` rule for `WProg.simProg` (covering both halting and timeout/invalid-code paths). -/
theorem evalTo_simProg_total {cE aE bE : WProg} {env : List Word}
    {c a b : Word} {u₁ u₂ u₃ : Nat}
    (hc : EvalTo cE env c u₁) (ha : EvalTo aE env a u₂) (hb : EvalTo bE env b u₃) :
    EvalTo (.simProg cE aE bE) env
      (match decodeProg (valMSB c) with
        | none => []
        | some p =>
          match evalW b.length p [a] with
          | none => []
          | some (r, _) => r)
      (u₁ + u₂ + u₃ + b.length + 1) := by
  intro fuel hf
  cases fuel with
  | zero => omega
  | succ fuel =>
    simp only [evalW, hc fuel (by omega), ha (fuel - u₁) (by omega),
      hb (fuel - u₁ - u₂) (by omega), show u₁ + u₂ + u₃ + b.length + 1 ≤ fuel + 1 by omega,
      ↓reduceIte]
    rfl

/-- Concrete diagonal tally language in `E \ P`: on tally input `1^n`, decodes program index
`k = (dec2 n).1`, simulates program `k` on input `1^n` for `2 ^ n` steps, and flips its Boolean
output. -/
def diagTally : Lang :=
  fun x =>
    isTallyWord x &&
      !(wordToBool
        (match decodeProg (dec2 x.length).1 with
          | none => []
          | some p =>
            match evalW (2 ^ x.length) p [x] with
            | none => []
            | some (r, _) => r))

/-- Concrete `WProg` deciding `diagTally` in deterministic linear-exponential time `2 ^ (O(n))`. -/
def progDiagTally : WProg :=
  .ite (.unary .isTally (.var 0))
    (.unary .notBit
      (.simProg
        (.loopBits (.unary .fstW (call1 progDec2 (.var 0))) (.const []) (.unary .incBin (.var 1)))
        (.var 0)
        (call1 progPow2Of (.var 0))))
    (.const [false])

/-- Helper: incrementing a binary counter `k` times from `[]` yields `natToBin k` in `O(k^2)` steps. -/
theorem evalLoop_incBin (bs : Word) (env : List Word) (k : Nat) :
    ∃ u ≤ bs.length * (bs.length + k + 4),
      EvalLoopTo bs (.unary .incBin (.var 1)) env (natToBin k) (natToBin (k + bs.length)) u := by
  induction bs generalizing k with
  | nil => exact ⟨0, by simp, evalLoopTo_nil _ _ _⟩
  | cons b bs ih =>
    set e0 := [b] :: natToBin k :: env
    have hstep : EvalTo (.unary .incBin (.var 1)) e0 (natToBin (k + 1)) (1 + ((natToBin k).length + 1)) := by
      simpa [evalWUnOp, wUnOpCost, e0] using evalTo_unary (op := .incBin) (evalTo_var 1 e0)
    rcases ih (k + 1) with ⟨u₂, hu₂, hrest⟩
    have hadd : k + 1 + bs.length = k + (b :: bs).length := by simp; omega
    rw [hadd] at hrest
    refine ⟨_, ?_, evalLoopTo_cons hstep hrest⟩
    have hlen : (natToBin k).length ≤ k := natToBin_length_le_self k
    simp only [List.length_cons] at *
    nlinarith

/-- **Unconditional Separation 2 (`TALLY ∩ E ⊄ P`, hence `SPARSE ⊄ IsPPrintable`):**
`diagTally` is a `1`-sparse tally language belonging to `E = DTIME(2^{O(n)})`, yet outside `P`,
not `P`-printable, and not `P`-rankable. -/
theorem exists_tally_inE_outside_P :
    ∃ T : Lang,
      IsTally T ∧ IsOneSparse T ∧ IsSparse T ∧ InE T ∧
        ¬ InP T ∧ ¬ IsPPrintable T ∧ ¬ IsPRankable T := by
  have hTally : IsTally diagTally := by
    intro x hx; simp [diagTally] at hx; exact hx.1
  have hOne : IsOneSparse diagTally := isTally_implies_isOneSparse hTally
  have hSparse : IsSparse diagTally := isTally_implies_isSparse hTally
  have hInE : InE diagTally := by
    refine ⟨8, progDiagTally, fun x => ?_⟩
    set n := x.length
    have hisT : EvalTo (.unary .isTally (.var 0)) [x] [isTallyWord x] (1 + (n + 1)) := by
      simpa [evalWUnOp, wUnOpCost, n] using evalTo_unary (op := .isTally) (evalTo_var 0 [x])
    have hpow_big : 2 ^ (8 * (n + 1)) = 256 * (2 ^ n) ^ 8 := by
      calc 2 ^ (8 * (n + 1)) = 2 ^ (8 + 8 * n) := by congr 1; omega
        _ = 2 ^ 8 * 2 ^ (8 * n) := pow_add 2 8 (8 * n)
        _ = 256 * (2 ^ n) ^ 8 := by rw [show 8 * n = n * 8 by omega, pow_mul]; norm_num
    have h2n_pos : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    have hlin_2n : n ≤ 2 ^ n := le_of_lt Nat.lt_two_pow_self
    have hsq_2n : (n + 1) ^ 2 ≤ 4 * (2 ^ n) ^ 2 := by nlinarith
    have h2n_le_pow8 : (2 ^ n) ^ 2 ≤ (2 ^ n) ^ 8 := Nat.pow_le_pow_right (by omega) (by omega)
    have h2n_le_sq : 2 ^ n ≤ (2 ^ n) ^ 2 := Nat.le_self_pow (by omega) _
    cases htx : isTallyWord x with
    | false =>
      have hite := evalTo_ite_false
        (t := .unary .notBit
          (.simProg
            (.loopBits (.unary .fstW (call1 progDec2 (.var 0))) (.const []) (.unary .incBin (.var 1)))
            (.var 0)
            (call1 progPow2Of (.var 0))))
        hisT (by simp [htx]) (evalTo_const [false] [x])
      refine ⟨_, ?_, by simpa [progDiagTally, diagTally, htx] using hite⟩
      nlinarith
    | true =>
      have hx_eq : x = tally n := eq_tally_of_isTallyWord htx
      set k := (dec2 n).1
      set j := (dec2 n).2
      have hk_le : k ≤ n := dec2_fst_le n
      have hj_le : j ≤ n := dec2_snd_le n
      rcases evalTo_progDec2 (tally n) with ⟨uD, huD, heD⟩
      rw [tally_length] at huD heD
      have hvar0 : EvalTo (.var 0) [x] (tally n) 1 := by
        have : [x].getD 0 [] = tally n := by simp [hx_eq]
        rw [← this]; exact evalTo_var 0 [x]
      have hcallD := evalTo_call1 hvar0 heD
      have hfst : EvalTo (.unary .fstW (call1 progDec2 (.var 0))) [x] (tally k)
          ((1 + uD + 1) + ((pairWord (tally k) (tally j)).length + 1)) := by
        simpa [evalWUnOp, wUnOpCost, k, j] using evalTo_unary (op := .fstW) hcallD
      rcases evalLoop_incBin (tally k) [x] 0 with ⟨uInc, huInc, hlp⟩
      have hlp' := evalTo_loopBits hfst (evalTo_const [] [x]) (by simpa [natToBin_zero] using hlp)
      rcases evalTo_progPow2Of n with ⟨uP2, huP2, heP2⟩
      have hcallP2 := evalTo_call1 hvar0 heP2
      have hsim := evalTo_simProg_total hlp' (evalTo_var 0 [x]) hcallP2
      have hnot := evalTo_unary (op := .notBit) hsim
      have hite := evalTo_ite_true (f := .const [false]) hisT (by simp [htx]) hnot
      have hval_out : evalWUnOp .notBit
          (match decodeProg k with
            | none => []
            | some p =>
              match evalW (2 ^ n) p [x] with
              | none => []
              | some (r, _) => r) = [diagTally x] := by
        simp only [evalWUnOp, diagTally, htx, Bool.true_and, k, n]
      refine ⟨_, ?_, by simpa [progDiagTally, hval_out] using hite⟩
      simp only [wUnOpCost, pairWord_length, tally_length, List.length_nil] at *
      have huD_le : uD ≤ 20 * (n + 1) ^ 2 + 20 := by nlinarith
      have huInc_le : uInc ≤ 2 * (n + 1) ^ 2 + 4 * (n + 1) := by nlinarith
      nlinarith
  have hNotP : ¬ InP diagTally := by
    rintro ⟨c, d, p, hp⟩
    rcases exists_forall_poly_le_two_pow c d with ⟨N₀, hN₀⟩
    set n := enc2 (encodeProg p) N₀
    have hn_ge : N₀ ≤ n := by
      have h := dec2_snd_le n
      simpa [n, dec2_enc2] using h
    have htime : c * (n + 1) ^ d ≤ 2 ^ n := hN₀ n hn_ge
    rcases hp (tally n) with ⟨u, hu, he⟩
    dsimp only at hu he
    rw [tally_length] at hu
    have heval : evalW (2 ^ n) p [tally n] = some ([diagTally (tally n)], u) :=
      he (2 ^ n) (le_trans hu htime)
    have hdiag : diagTally (tally n) = !(diagTally (tally n)) := by
      conv_lhs => unfold diagTally
      simp only [isTallyWord_tally, Bool.true_and, tally_length, n, dec2_enc2,
        decodeProg_encodeProg, heval, wordToBool_singleton]
    cases h : diagTally (tally n) <;> simp [h] at hdiag
  have hNotPr : ¬ IsPPrintable diagTally := fun h => hNotP (isPPrintable_implies_inP h)
  have hNotRk : ¬ IsPRankable diagTally := fun h => hNotP (isPRankable_implies_inP h)
  exact ⟨diagTally, hTally, hOne, hSparse, hInE, hNotP, hNotPr, hNotRk⟩

/-- Two-element length-`2` language `{00, 11}` demonstrating why exact census `c = |S^{=n}|`
is necessary for the Hartmanis–Yesha bit-extraction tally language `tallyBitLang`. -/
def demoAmbig : Lang := fun w => w == [false, false] || w == [true, true]

/-- **Unconditional Separation 3 (Non-Unique-Census Sharpness for `tallyBitLang`):**
At `n = 2`, `demoAmbig` has exact census `2`, so querying `tallyBitLang` at an under-counted
census `c = 1 < 2` admits two distinct valid sorted `1`-subsets (`[[false, false]]` and
`[[true, true]]`) that disagree on bit `0`, making `tallyBitLang demoAmbig 1^{enc4 2 1 0 0} = true`
even though bit `0` of the true `0`-th word `[false, false]` is `false`. At the exact census
`c = 2`, `tallyBitLang` agrees with every bit of `sliceEq demoAmbig 2`. -/
theorem non_unique_census_sharpness_n2 :
    censusEq demoAmbig 2 = 2 ∧
    ValidSliceSubset demoAmbig 2 1 [[false, false]] ∧
    ValidSliceSubset demoAmbig 2 1 [[true, true]] ∧
    ([[false, false]].getD 0 []).getD 0 false = false ∧
    ([[true, true]].getD 0 []).getD 0 false = true ∧
    tallyBitLang demoAmbig (tally (enc4 2 1 0 0)) = true ∧
    ((sliceEq demoAmbig 2).getD 0 []).getD 0 false = false ∧
    (∀ i < 2, ∀ j < 2,
      tallyBitLang demoAmbig (tally (enc4 2 2 i j)) =
        ((sliceEq demoAmbig 2).getD i []).getD j false) := by
  have hc : censusEq demoAmbig 2 = 2 := by decide
  have hv1 : ValidSliceSubset demoAmbig 2 1 [[false, false]] := by
    simp [ValidSliceSubset, demoAmbig]
  have hv2 : ValidSliceSubset demoAmbig 2 1 [[true, true]] := by
    simp [ValidSliceSubset, demoAmbig]
  have hbit1 : tallyBitLang demoAmbig (tally (enc4 2 1 0 0)) = true :=
    (tallyBitLang_enc4_iff demoAmbig 2 1 0 0).mpr ⟨[[true, true]], hv2, by omega, by omega, rfl⟩
  refine ⟨hc, hv1, hv2, by decide, by decide, hbit1, by decide, fun i hi j hj => ?_⟩
  have h := tallyBitLang_exact_census demoAmbig 2 i j (by omega) hj
  simpa [hc] using h

/-- Concrete length-`3` sparse witness language `{001, 010, 111}` for executable `decide`
verification of census, bit-extraction, list reconstruction, and ranking. -/
def demoSparse3 : Lang :=
  fun w => w == [false, false, true] || w == [false, true, false] || w == [true, true, true]

/-- **Executable `decide` Witnesses at `n = 3`:**
Kernel-checked verification of `censusEq`, `sliceEq`, `tallyCountLang`, `tallyBitLang` at the exact
census `c* = 3`, `reconstructSliceExec`, and `rankOf` on `demoSparse3 = {001, 010, 111}`. -/
theorem demoSparse3_decide_witnesses :
    censusEq demoSparse3 3 = 3 ∧
    sliceEq demoSparse3 3 = [[false, false, true], [false, true, false], [true, true, true]] ∧
    (∀ c ≤ 4, tallyCountLang demoSparse3 (tally (enc2 3 c)) = decide (c ≤ 3)) ∧
    (∀ i < 3, ∀ j < 3,
      tallyBitLang demoSparse3 (tally (enc4 3 3 i j)) =
        ((sliceEq demoSparse3 3).getD i []).getD j false) ∧
    reconstructSliceExec
      (fun n c => tallyCountLang demoSparse3 (tally (enc2 n c)))
      (fun n c i j => tallyBitLang demoSparse3 (tally (enc4 n c i j))) 5 3 =
      sliceEq demoSparse3 3 ∧
    rankOf demoSparse3 [false, false, true] = 1 ∧
    rankOf demoSparse3 [false, true, false] = 2 ∧
    rankOf demoSparse3 [true, true, true] = 3 := by
  have hc : censusEq demoSparse3 3 = 3 := by decide
  have hsl : sliceEq demoSparse3 3 =
      [[false, false, true], [false, true, false], [true, true, true]] := by decide
  have hrk : rankOf demoSparse3 [false, false, true] = 1 ∧
      rankOf demoSparse3 [false, true, false] = 2 ∧
      rankOf demoSparse3 [true, true, true] = 3 := by decide
  have hcnt : ∀ c ≤ 4, tallyCountLang demoSparse3 (tally (enc2 3 c)) = decide (c ≤ 3) := by
    intro c _
    simp [tallyCountLang, hc]
  have hbit : ∀ i < 3, ∀ j < 3,
      tallyBitLang demoSparse3 (tally (enc4 3 3 i j)) =
        ((sliceEq demoSparse3 3).getD i []).getD j false := by
    intro i hi j hj
    have h := tallyBitLang_exact_census demoSparse3 3 i j (by omega) hj
    simpa [hc] using h
  have hrec := reconstructSliceExec_eq_sliceEq demoSparse3 5 3 (by omega)
  exact ⟨hc, hsl, hcnt, hbit, hrec, hrk.1, hrk.2.1, hrk.2.2⟩

end PNP.HY84
