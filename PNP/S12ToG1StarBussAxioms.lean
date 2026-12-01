import PNP.S12ToG1StarBussBasic

/-!
# Cobham `lrn` Step Axioms, `G_1^*` Order/Min Combinators, & Core `BussBasicAx` Compilation

This module completes the propositional `G_1^*` compilation of all 14 pure `PV1EqAx` defining
equations and establishes the order, decidability, `addBvMin`, parity, and `bitLen` foundation for
Buss's `BASIC` axioms (Krajíček and Pudlák 1990; Krajíček 1995, Ch. 9):

1. **Section 1 — Cobham `lrnStepEven`, `lrnStepOdd`, and Choice-Free `PV1EqAxData`:**
   - Shifted `halfTerm` prefix equivalence `g0StarB_lrnPrev_eq_halfTerm`.
   - Uniform parity-indexed `lrn` step theorem `g1StarB_pv1Eq_lrnStep` (`lrnStepEven`,
     `lrnStepOdd`).
   - Choice-free `Type` reification `PV1EqAxData`, `pv1EqAx_to_nonempty_data`, and
     `g1StarB_pv1EqAxData`.
2. **Section 2 — `G_1^*` Order/Disjunction Bridges & `addBvMin` Propositional Order Laws:**
   - `G_1^*` `.le`, `.disj`, and dual `circuitSigma ↔ circuitPi` `polyCost` bridges (`g1StarB_proveLeR`,
     `gStarB_orR_poly`, `g1StarB_circuit_lem`, `g1StarB_proveImpLeLeR`, `g1StarB_proveImpConjLeLeR`,
     `g1StarB_proveImpConjLeEqR`).
   - Propositional `addBvMin` order laws (`g0StarB_le_split_mid`, `g0StarB_addBvMin_le_left`).
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.S12ToG1Star

open PNP.PV1BoundedArithmetic
open PNP.BussS12Witnessing
open PNP.QuantifiedFregeG
open PNP.S12FreeCutElimination
open PNP.KPTStudentTeacherAndT12PLS hiding evalTermPure bitLenTerm bitLen_le_self

/-! ## Section 1: Cobham `lrnStepEven`, `lrnStepOdd`, and Choice-Free `PV1EqAxData` -/

/-- Unfold the final iteration (`d = W0`, shift `0`) of `compileLRNLoop` when `W0 = d' + 1`. -/
theorem compileLRNLoop_last_eq {W0 Wout Ws0 Ws1 Wbd : Nat} (c : QCircuit)
    (xw : Fin W0 → Nat) (zw : Nat) (hx : ∀ j, xw j < c.size) (hz : zw < c.size)
    (s0 : ∀ (c' : QCircuit) (curW : Fin W0 → Nat) (prevW : Fin Wout → Nat),
      c.LogicExtends c' → (∀ j, curW j < c'.size) → (∀ j, prevW j < c'.size) → CWireVec c' Ws0)
    (s1 : ∀ (c' : QCircuit) (curW : Fin W0 → Nat) (prevW : Fin Wout → Nat),
      c.LogicExtends c' → (∀ j, curW j < c'.size) → (∀ j, prevW j < c'.size) → CWireVec c' Ws1)
    (bd : ∀ (c' : QCircuit) (curW : Fin W0 → Nat),
      c.LogicExtends c' → (∀ j, curW j < c'.size) → CWireVec c' Wbd)
    (hw : Wbd ≤ Wout) (bs : Fin Wout → Nat) (hbs : ∀ j, bs j < c.size)
    (d' : Nat) (hW0 : W0 = d' + 1) (hdPrev : d' ≤ W0) (h0Lt : 0 < W0) :
    compileLRNLoop c xw zw hx hz s0 s1 bd hw bs hbs W0 (Nat.le_refl W0) =
      compileLRNStep c xw zw hx hz s0 s1 bd
        (compileLRNLoop c xw zw hx hz s0 s1 bd hw bs hbs d' hdPrev) 0 h0Lt := by
  have hGen : ∀ (w : Nat) (hwEq : w = d' + 1) (hdw : w ≤ W0),
      compileLRNLoop c xw zw hx hz s0 s1 bd hw bs hbs w hdw =
        compileLRNStep c xw zw hx hz s0 s1 bd
          (compileLRNLoop c xw zw hx hz s0 s1 bd hw bs hbs d' hdPrev) 0 h0Lt := by
    intro w hwEq hdw
    subst hwEq
    dsimp only [compileLRNLoop]
    have hSub : ∀ (u₁ u₂ : Nat) (h₁ : u₁ < W0) (h₂ : u₂ < W0), u₁ = u₂ →
        compileLRNStep c xw zw hx hz s0 s1 bd
          (compileLRNLoop c xw zw hx hz s0 s1 bd hw bs hbs d' hdPrev) u₁ h₁ =
          compileLRNStep c xw zw hx hz s0 s1 bd
            (compileLRNLoop c xw zw hx hz s0 s1 bd hw bs hbs d' hdPrev) u₂ h₂
      | _, _, _, _, rfl => rfl
    exact hSub (W0 - (d' + 1)) 0 _ h0Lt (by omega)
  exact hGen W0 hW0 (Nat.le_refl W0)

/-- Propositional unfolding of `compileTerm c m env (halfTerm x)`. -/
theorem compileHalfTerm_eq {ctx : Nat} (c : QCircuit) (m : Fin ctx → Nat)
    (env : ∀ i : Fin ctx, BitVecQ (m i)) (x : PV1Term false ctx) :
    (compileTerm c m env (halfTerm x)).circuit =
      (addConstFalse (compileTerm c m env x).circuit).circuit ∧
    (compileTerm c m env (halfTerm x)).wires =
      shiftRightWires 1 (compileTerm c m env x).wires
        (addConstFalse (compileTerm c m env x).circuit).wire := by
  simp only [halfTerm, compileTerm, compileTermFam, compileFunc, compileFuncCore, Fin.cases_zero]
  exact ⟨rfl, rfl⟩

/-- Polynomial `polyCost` envelope for `g0StarB_lrnPrev_eq_halfTerm`. -/
def lrnPrevHalfPoly {ctx k : Nat} (base : PV1Func false k) (step0 step1 : PV1Func false (k + 2))
    (bound : PV1Func false (k + 1)) (x : PV1Term false ctx)
    (ys : Fin k → PV1Term false ctx) : PolyBound :=
  let mArgs := (termBitPoly x).max (maxPolyFin (fun j => termBitPoly (ys j)))
  let pArgs := (termCongrPoly x).add (sumPolyFin (fun j => termCongrPoly (ys j)))
  let wArgs := ((termBitPoly x).add (sumPolyFin (fun j => termBitPoly (ys j)))).add
    ((lenPoly (.lrn base step0 step1 bound)).comp mArgs)
  let pLrn := (funcCongrPoly (.lrn base step0 step1 bound)).comp mArgs
  ((pArgs.add pLrn).add ((PolyBound.const 32).mul wArgs)).add (PolyBound.const 200000)

/-- Pure `PolyBound` lower bounds on `lrnPrevHalfPoly` (zero circuits in scope). -/
theorem lrnPrevHalfPoly_eval_ge {ctx k : Nat} {m : Fin ctx → Nat}
    (base : PV1Func false k) (step0 step1 : PV1Func false (k + 2))
    (bound : PV1Func false (k + 1)) (x : PV1Term false ctx)
    (ys : Fin k → PV1Term false ctx) {M : Nat} (hM : maxBitBound m ≤ M) :
    let mArgsP := (termBitPoly x).max (maxPolyFin (fun j => termBitPoly (ys j)))
    let MArgs := mArgsP.eval M
    let lOut := (lenPoly base).max (lenPoly bound)
    let lIn := PolyBound.id.max lOut
    let MStep := lIn.eval MArgs
    let lStep := ((lenPoly step0).max (lenPoly step1)).comp lIn
    let wSum := ((PolyBound.id.add lOut).add lStep).add (PolyBound.const 4)
    let sqCoeff := (PolyBound.const 700).mul (PolyBound.const 10000)
    let sqCost := ((wSum.mul wSum).mul sqCoeff).mul (PolyBound.const 10)
    PolyBound.id.eval MArgs + lOut.eval MArgs + lStep.eval MArgs + 5 ≤ wSum.eval MArgs ∧
      sqCost.eval MArgs = ((wSum.eval MArgs * wSum.eval MArgs) * ((700 + 1) * (10000 + 1))) * (10 + 1) ∧
      ((funcCongrPoly base).eval MArgs + sqCost.eval MArgs + 300001) +
          PolyBound.id.eval MArgs * ((funcCongrPoly step0).eval MStep +
            (funcCongrPoly step1).eval MStep + (funcCongrPoly bound).eval MArgs +
            sqCost.eval MArgs) ≤
        ((funcCongrPoly (.lrn base step0 step1 bound)).comp mArgsP).eval M ∧
      ((termCongrPoly x).eval M + sumFinVec (fun j => (termCongrPoly (ys j)).eval M) +
          ((funcCongrPoly (.lrn base step0 step1 bound)).comp mArgsP).eval M) +
          32 * (termWidth m x +
            sumFinVec (fun j => Nat.max (termWidth m (ys j)) (termWidth m (ys j))) +
            lOut.eval MArgs) + 200000 ≤
        (lrnPrevHalfPoly base step0 step1 bound x ys).eval M := by
  dsimp only
  let mArgsP := (termBitPoly x).max (maxPolyFin (fun j => termBitPoly (ys j)))
  let MArgs := mArgsP.eval M
  let lOut := (lenPoly base).max (lenPoly bound)
  let lIn := PolyBound.id.max lOut
  let MStep := lIn.eval MArgs
  let lStep := ((lenPoly step0).max (lenPoly step1)).comp lIn
  let wSum := ((PolyBound.id.add lOut).add lStep).add (PolyBound.const 4)
  let sqCoeff := (PolyBound.const 700).mul (PolyBound.const 10000)
  let sqCost := ((wSum.mul wSum).mul sqCoeff).mul (PolyBound.const 10)
  let pS0 := (funcCongrPoly step0).comp lIn
  let pS1 := (funcCongrPoly step1).comp lIn
  let pBd := funcCongrPoly bound
  let perStep := ((pS0.add pS1).add pBd).add sqCost
  let initCost := ((funcCongrPoly base).add sqCost).add (PolyBound.const 300000)
  have hwSumParts : PolyBound.id.eval MArgs + lOut.eval MArgs + lStep.eval MArgs + 5 ≤
      wSum.eval MArgs := by
    have h1 := PolyBound.le_eval_add PolyBound.id lOut MArgs
    have h2 := PolyBound.le_eval_add (PolyBound.id.add lOut) lStep MArgs
    have h3 := PolyBound.le_eval_add ((PolyBound.id.add lOut).add lStep) (PolyBound.const 4) MArgs
    dsimp only [wSum]
    simp only [PolyBound.eval_const] at h3
    omega
  have hSqEq : sqCost.eval MArgs =
      ((wSum.eval MArgs * wSum.eval MArgs) * ((700 + 1) * (10000 + 1))) * (10 + 1) := by
    simp only [sqCost, sqCoeff, PolyBound.eval_mul, PolyBound.eval_const]
  have hS0Comp : (funcCongrPoly step0).eval MStep ≤ pS0.eval MArgs := PolyBound.le_eval_comp _ _ _
  have hS1Comp : (funcCongrPoly step1).eval MStep ≤ pS1.eval MArgs := PolyBound.le_eval_comp _ _ _
  have hInitPoly : (funcCongrPoly base).eval MArgs + sqCost.eval MArgs + 300001 ≤
      initCost.eval MArgs := by
    have h1 := PolyBound.le_eval_add (funcCongrPoly base) sqCost MArgs
    have h2 := PolyBound.le_eval_add ((funcCongrPoly base).add sqCost) (PolyBound.const 300000) MArgs
    dsimp only [initCost]
    simp only [PolyBound.eval_const] at h2
    omega
  have hPerPoly : (funcCongrPoly step0).eval MStep + (funcCongrPoly step1).eval MStep +
      (funcCongrPoly bound).eval MArgs + sqCost.eval MArgs ≤ perStep.eval MArgs := by
    have h1 := PolyBound.le_eval_add pS0 pS1 MArgs
    have h2 := PolyBound.le_eval_add (pS0.add pS1) pBd MArgs
    have h3 := PolyBound.le_eval_add ((pS0.add pS1).add pBd) sqCost MArgs
    dsimp only [perStep, pBd] at h1 h2 h3 ⊢
    omega
  have hLrnEval : ((funcCongrPoly base).eval MArgs + sqCost.eval MArgs + 300001) +
      PolyBound.id.eval MArgs * ((funcCongrPoly step0).eval MStep +
        (funcCongrPoly step1).eval MStep + (funcCongrPoly bound).eval MArgs +
        sqCost.eval MArgs) ≤
      ((funcCongrPoly (.lrn base step0 step1 bound)).comp mArgsP).eval M := by
    have h1 : initCost.eval MArgs + PolyBound.id.eval MArgs * perStep.eval MArgs ≤
        (funcCongrPoly (.lrn base step0 step1 bound)).eval MArgs := by
      simp only [funcCongrPoly]
      rw [← PolyBound.eval_mul]
      exact PolyBound.le_eval_add initCost (PolyBound.id.mul perStep) MArgs
    exact Nat.le_trans
      (Nat.add_le_add hInitPoly (Nat.mul_le_mul_left _ hPerPoly))
      (Nat.le_trans h1 (PolyBound.le_eval_comp _ _ M))
  have hPYs : sumFinVec (fun j => (termCongrPoly (ys j)).eval M) ≤
      (sumPolyFin (fun j => termCongrPoly (ys j))).eval M :=
    sumFinVec_le_sumPolyFin _ _ M (fun _ => Nat.le_refl _)
  have hWYs : sumFinVec (fun j => Nat.max (termWidth m (ys j)) (termWidth m (ys j))) ≤
      (sumPolyFin (fun j => termBitPoly (ys j))).eval M :=
    sumFinVec_le_sumPolyFin _ _ M fun j => by
      have hm : (termWidth m (ys j)).max (termWidth m (ys j)) = termWidth m (ys j) :=
        Nat.max_self _
      change (termWidth m (ys j)).max (termWidth m (ys j)) ≤ (termBitPoly (ys j)).eval M
      rw [hm]
      exact Nat.le_trans (termWidth_le_poly m (ys j)) ((termBitPoly (ys j)).eval_mono hM)
  have hWx : termWidth m x ≤ (termBitPoly x).eval M :=
    Nat.le_trans (termWidth_le_poly m x) ((termBitPoly x).eval_mono hM)
  have hOutComp : lOut.eval MArgs ≤
      ((lenPoly (.lrn base step0 step1 bound)).comp mArgsP).eval M :=
    PolyBound.le_eval_comp (lenPoly (.lrn base step0 step1 bound)) mArgsP M
  let pArgs := (termCongrPoly x).add (sumPolyFin (fun j => termCongrPoly (ys j)))
  let wArgs := ((termBitPoly x).add (sumPolyFin (fun j => termBitPoly (ys j)))).add
    ((lenPoly (.lrn base step0 step1 bound)).comp mArgsP)
  let pLrn := (funcCongrPoly (.lrn base step0 step1 bound)).comp mArgsP
  have hpA := PolyBound.le_eval_add (termCongrPoly x)
    (sumPolyFin (fun j => termCongrPoly (ys j))) M
  have hwA1 := PolyBound.le_eval_add (termBitPoly x)
    (sumPolyFin (fun j => termBitPoly (ys j))) M
  have hwA2 := PolyBound.le_eval_add
    ((termBitPoly x).add (sumPolyFin (fun j => termBitPoly (ys j))))
    ((lenPoly (.lrn base step0 step1 bound)).comp mArgsP) M
  have ha1 := PolyBound.le_eval_add pArgs pLrn M
  have ha2 := PolyBound.le_eval_add (pArgs.add pLrn) ((PolyBound.const 32).mul wArgs) M
  have ha3 := PolyBound.le_eval_add ((pArgs.add pLrn).add ((PolyBound.const 32).mul wArgs))
    (PolyBound.const 200000) M
  have h32 : 32 * (termWidth m x +
      sumFinVec (fun j => Nat.max (termWidth m (ys j)) (termWidth m (ys j))) +
      lOut.eval MArgs) ≤ 33 * wArgs.eval M :=
    Nat.mul_le_mul (by omega) (by dsimp only [wArgs]; omega)
  have hFin : ((termCongrPoly x).eval M + sumFinVec (fun j => (termCongrPoly (ys j)).eval M) +
      pLrn.eval M) + 32 * (termWidth m x +
        sumFinVec (fun j => Nat.max (termWidth m (ys j)) (termWidth m (ys j))) +
        lOut.eval MArgs) + 200000 ≤
      (lrnPrevHalfPoly base step0 step1 bound x ys).eval M := by
    simp only [lrnPrevHalfPoly]
    dsimp only [pArgs, wArgs, pLrn, mArgsP] at hpA ha1 ha2 ha3 h32 ⊢
    simp only [PolyBound.eval_mul, PolyBound.eval_const] at ha2 ha3
    clear hwSumParts hSqEq hS0Comp hS1Comp hInitPoly hPerPoly hLrnEval hwA1 hwA2 hWx hWYs hOutComp
    omega
  exact ⟨hwSumParts, hSqEq, hLrnEval, hFin⟩

/-- Pure `Nat` budget bound for `g0StarB_lrnPrev_eq_halfTerm` (zero circuits in scope). -/
theorem lrnPrevHalf_arith (Px PYs Wx WYs PBase W0 WoutL WoutH WbaL WbaH
    Ws0L Ws1L WbdL Ws0H Ws1H WbdH P0 P1 Pbd d' Wsum IdVal SqCost C701 C10001 C11
    PLrn Out PInit S KOut LOut : Nat)
    (hPI : PInit = ((PBase + (Nat.max WoutL WoutH * 5800 + 5800) +
        8 * Nat.max WbaL WbaH + 8 * Nat.max WoutL WoutH + 32) +
      ((1 + 1) * ((W0 + WoutH + 1) * 20000) + 20000) +
      Nat.max WoutL WoutH * 4320 + 16 * Nat.max WoutL WoutH + 16 * Nat.max WoutH WoutH + 4500))
    (hSEq : S = W0 + WoutL + Ws0L + Ws1L + WbdL + W0 + WoutH + Ws0H + Ws1H + WbdH + 2)
    (_hKO : KOut = Nat.max WoutL WoutH)
    (hdId : d' ≤ IdVal)
    (h0 : W0 ≤ Wsum) (hOutL : WoutL ≤ Wsum) (hOutH : WoutH ≤ Wsum)
    (hS0L : Ws0L ≤ Wsum) (hS0H : Ws0H ≤ Wsum) (hS1L : Ws1L ≤ Wsum) (hS1H : Ws1H ≤ Wsum)
    (hBdL : WbdL ≤ WoutL) (hBdH : WbdH ≤ WoutH)
    (hBaL : WbaL ≤ WoutL) (hBaH : WbaH ≤ WoutH)
    (hWpos : 4 ≤ Wsum)
    (h701 : 700 ≤ C701) (h10001 : 10000 ≤ C10001) (h11 : 10 ≤ C11)
    (hSq : ((Wsum * Wsum) * (C701 * C10001)) * C11 ≤ SqCost)
    (hPLrn : (PBase + SqCost + 300001) + IdVal * (P0 + P1 + Pbd + SqCost) ≤ PLrn)
    (hW0x : W0 ≤ Wx) (hKOLOut : KOut ≤ LOut)
    (hOut : (Px + PYs + PLrn) + 32 * (Wx + WYs + LOut) + 200000 ≤ Out) :
    Px + ((PYs + 8 * WYs) +
      ((32 + KOut + KOut * 7) + (PInit + d' * (P0 + P1 + Pbd + S * S * 410000))) +
      WYs + 7 * WYs) + 8 * Nat.max W0 W0 ≤ Out := by
  have hMain := lrn_congr_poly_arith W0 WoutL Ws0L Ws1L WbdL W0 WoutH Ws0H Ws1H WbdH d'
    PBase P0 P1 Pbd Wsum IdVal SqCost C701 C10001 C11
    hdId h0 h0 hOutL hOutH hS0L hS0H hS1L hS1H hBdL hBdH hWpos h701 h10001 h11 hSq
  have hmOut : Nat.max WoutL WoutH ≤ W0 + WoutL + W0 + WoutH + 4 :=
    Nat.max_le.mpr ⟨by omega, by omega⟩
  have hmBa : Nat.max WbaL WbaH ≤ W0 + WoutL + W0 + WoutH + 4 :=
    Nat.max_le.mpr ⟨by omega, by omega⟩
  have hmSelfH : Nat.max WoutH WoutH = WoutH := Nat.max_self WoutH
  have hmSelf0 : Nat.max W0 W0 = W0 := Nat.max_self W0
  have hPInitLe : PInit ≤ PBase +
      (W0 + WoutL + W0 + WoutH + 4) * (W0 + WoutL + W0 + WoutH + 4) * 180000 + 180000 := by
    let U := W0 + WoutL + W0 + WoutH + 4
    have hU4 : 4 * U ≤ U * U := Nat.mul_le_mul_right U (by dsimp only [U]; omega)
    have hSub : (Nat.max WoutL WoutH * 5800 + 5800) +
        8 * Nat.max WbaL WbaH + 8 * Nat.max WoutL WoutH + 32 +
        ((1 + 1) * ((W0 + WoutH + 1) * 20000) + 20000) +
        Nat.max WoutL WoutH * 4320 + 16 * Nat.max WoutL WoutH + 16 * WoutH + 4500 ≤
          (4 * U) * 15000 + 180000 := by
      dsimp only [U] at hmOut hmBa ⊢
      clear hMain hSq hPLrn hOut hPI hSEq _hKO
      omega
    have hMul : (4 * U) * 15000 ≤ (U * U) * 180000 := Nat.mul_le_mul hU4 (by omega)
    rw [hPI, hmSelfH]
    have hLin : ∀ (M1 UU : Nat), M1 ≤ (4 * U) * 15000 + 180000 → (4 * U) * 15000 ≤ UU →
        PBase + M1 ≤ PBase + UU + 180000 := by
      intro M1 UU _ _; clear hSub hMul hU4 hMain hSq hPLrn hOut hPI hSEq _hKO; omega
    have hAssoc : (PBase + (Nat.max WoutL WoutH * 5800 + 5800) +
        8 * Nat.max WbaL WbaH + 8 * Nat.max WoutL WoutH + 32) +
        ((1 + 1) * ((W0 + WoutH + 1) * 20000) + 20000) +
        Nat.max WoutL WoutH * 4320 + 16 * Nat.max WoutL WoutH + 16 * WoutH + 4500 =
      PBase + ((Nat.max WoutL WoutH * 5800 + 5800) +
        8 * Nat.max WbaL WbaH + 8 * Nat.max WoutL WoutH + 32 +
        ((1 + 1) * ((W0 + WoutH + 1) * 20000) + 20000) +
        Nat.max WoutL WoutH * 4320 + 16 * Nat.max WoutL WoutH + 16 * WoutH + 4500) := by
      clear hSub hMul hU4 hMain hSq hPLrn hOut hPI hSEq _hKO; omega
    rw [hAssoc]
    exact hLin _ ((U * U) * 180000) hSub hMul
  have hLoopLe : PInit + d' * (P0 + P1 + Pbd + S * S * 410000) ≤ PLrn := by
    rw [hSEq]
    exact Nat.le_trans (Nat.add_le_add_right hPInitLe _) (Nat.le_trans hMain hPLrn)
  rw [hmSelf0]
  have hFin : ∀ L : Nat, L ≤ PLrn → W0 ≤ Wx → KOut ≤ LOut →
      (Px + PYs + PLrn) + 32 * (Wx + WYs + LOut) + 200000 ≤ Out →
      Px + ((PYs + 8 * WYs) + ((32 + KOut + KOut * 7) + L) + WYs + 7 * WYs) + 8 * W0 ≤ Out := by
    intro L _ _ _ _; clear hLoopLe hPInitLe hMain hSq hPLrn hmOut hmBa hPI hSEq _hKO; omega
  exact hFin _ hLoopLe hW0x hKOLOut hOut

/-- Shifted prefix congruence proving that `d'` iterations of `compileLRNLoop` inside `tL` agree
bitwise in `G_0^*` with
`compileTerm cTH m env (.app (.lrn base step0 step1 bound) (Fin.cases (halfTerm x) ys))`. -/
def g0StarB_lrnPrev_eq_halfTerm {ctx k d' : Nat} {cTH cTot : QCircuit} {m : Fin ctx → Nat}
    (env : ∀ i : Fin ctx, BitVecQ (m i)) (hA : ∀ i, BitVecAtom (env i))
    (M : Nat) (hM : maxBitBound m ≤ M)
    (base : PV1Func false k) (step0 step1 : PV1Func false (k + 2))
    (bound : PV1Func false (k + 1)) (x : PV1Term false ctx) (ys : Fin k → PV1Term false ctx)
    (hWx : termWidth m x = d' + 1) (hdPrevL : d' ≤ termWidth m (Fin.cases x ys 0))
    (eL : (compileTerm QCircuit.empty m env
      (.app (.lrn base step0 step1 bound) (Fin.cases x ys))).circuit.Extends cTot)
    (eTH : (compileTerm cTH m env
      (.app (.lrn base step0 step1 bound) (Fin.cases (halfTerm x) ys))).circuit.Extends cTot)
    {b : Nat} {Γ Δ : List QForm} (BCont : Nat)
    (hDef : ∀ φ ∈ circuitDefList cTot b, φ ∈ Γ) :
    let stepArgsL := fun (i : Fin (k + 1)) (c' : QCircuit) => compileTerm c' m env (Fin.cases x ys i)
    let rArgsL := compileTermFam QCircuit.empty stepArgsL
    let wsL : Fin (k + 1) → Nat := fun i => termWidth m (Fin.cases x ys i)
    let WbaL := funcOutWidth base (fun i => wsL i.succ)
    let WbdL := funcOutWidth bound wsL
    let WoutL := Nat.max WbaL WbdL
    let rBaseL := compileFuncCore base rArgsL.circuit (fun i => rArgsL.wires i.succ)
      (fun i => rArgsL.lt i.succ)
    let h1L := rArgsL.circuit.size_le_of_extends (rArgsL.circuit.extends_of_logicExtends rBaseL.ext)
    let rZL := addConstFalse rBaseL.circuit
    let h2L := rBaseL.circuit.size_le_of_extends (rBaseL.circuit.extends_of_logicExtends rZL.ext)
    let eZL := rArgsL.circuit.logicExtends_trans rBaseL.ext rZL.ext
    let basePadL := padWireVec WoutL rBaseL.wires rZL.wire
    let hBasePadL := padWireVec_lt WoutL (fun j => Nat.lt_of_lt_of_le (rBaseL.lt j) h2L) rZL.lt
    let hxZL : ∀ j, rArgsL.wires 0 j < rZL.circuit.size :=
      fun j => Nat.lt_of_lt_of_le (rArgsL.lt 0 j) (Nat.le_trans h1L h2L)
    let step0FnL := fun (c' : QCircuit) (curW : Fin (wsL 0) → Nat) (prevW : Fin WoutL → Nat)
        (he : rZL.circuit.LogicExtends c') (hc : ∀ j, curW j < c'.size)
        (hp : ∀ j, prevW j < c'.size) =>
      let hSz := rArgsL.circuit.size_le_of_extends
        (rArgsL.circuit.extends_of_logicExtends (rArgsL.circuit.logicExtends_trans eZL he))
      compileFuncCore step0 c' (consWires curW (consWires prevW (fun i => rArgsL.wires i.succ)))
        (consWires_lt hc (consWires_lt hp (fun i j => Nat.lt_of_lt_of_le (rArgsL.lt i.succ j) hSz)))
    let step1FnL := fun (c' : QCircuit) (curW : Fin (wsL 0) → Nat) (prevW : Fin WoutL → Nat)
        (he : rZL.circuit.LogicExtends c') (hc : ∀ j, curW j < c'.size)
        (hp : ∀ j, prevW j < c'.size) =>
      let hSz := rArgsL.circuit.size_le_of_extends
        (rArgsL.circuit.extends_of_logicExtends (rArgsL.circuit.logicExtends_trans eZL he))
      compileFuncCore step1 c' (consWires curW (consWires prevW (fun i => rArgsL.wires i.succ)))
        (consWires_lt hc (consWires_lt hp (fun i j => Nat.lt_of_lt_of_le (rArgsL.lt i.succ j) hSz)))
    let boundFnL := fun (c' : QCircuit) (curW : Fin (wsL 0) → Nat)
        (he : rZL.circuit.LogicExtends c') (hc : ∀ j, curW j < c'.size) =>
      let hSz := rArgsL.circuit.size_le_of_extends
        (rArgsL.circuit.extends_of_logicExtends (rArgsL.circuit.logicExtends_trans eZL he))
      let rB := compileFuncCore bound c' (consWires curW (fun i => rArgsL.wires i.succ))
        (consWires_lt hc (fun i j => Nat.lt_of_lt_of_le (rArgsL.lt i.succ j) hSz))
      (⟨rB.circuit, fun j => rB.wires ⟨j.val, by
          have hEq : consBounds (wsL 0) (fun i => wsL i.succ) = wsL := by
            funext i; cases i using Fin.cases <;> rfl
          rw [hEq]; exact j.isLt⟩,
        rB.ext, fun j => rB.lt _⟩ : CWireVec c' WbdL)
    let rPrevL := compileLRNLoop rZL.circuit (rArgsL.wires 0) rZL.wire hxZL rZL.lt
      step0FnL step1FnL boundFnL (Nat.le_max_right WbaL WbdL) basePadL hBasePadL d' hdPrevL
    GStarBounded 0
      (bvEqList (circuitBitVec b rPrevL.wires)
        (circuitBitVec b (compileTerm cTH m env
          (.app (.lrn base step0 step1 bound) (Fin.cases (halfTerm x) ys))).wires) ++ Γ)
      Δ BCont →
    GStarBounded 0 Γ Δ
      (BCont + polyCost ((lrnPrevHalfPoly base step0 step1 bound x ys).eval M) Γ Δ) := by
  intro stepArgsL rArgsL wsL WbaL WbdL WoutL rBaseL h1L rZL h2L eZL basePadL hBasePadL hxZL
    step0FnL step1FnL boundFnL rPrevL dCont
  have hWsEqL : consBounds (wsL 0) (fun i => wsL i.succ) = wsL := by
    funext i; cases i using Fin.cases <;> rfl
  have WbdEqL : funcOutWidth bound (consBounds (wsL 0) (fun i => wsL i.succ)) = WbdL := by
    dsimp only [WbdL]; rw [hWsEqL]
  let stepArgsH := fun (i : Fin (k + 1)) (c' : QCircuit) =>
    compileTerm c' m env (Fin.cases (halfTerm x) ys i)
  let rArgsH := compileTermFam cTH stepArgsH
  let wsH : Fin (k + 1) → Nat := fun i => termWidth m (Fin.cases (halfTerm x) ys i)
  have hWsEqH : consBounds (wsH 0) (fun i => wsH i.succ) = wsH := by
    funext i; cases i using Fin.cases <;> rfl
  let WbaH := funcOutWidth base (fun i => wsH i.succ)
  let WbdH := funcOutWidth bound wsH
  have WbdEqH : funcOutWidth bound (consBounds (wsH 0) (fun i => wsH i.succ)) = WbdH := by
    dsimp only [WbdH]; rw [hWsEqH]
  let WoutH := Nat.max WbaH WbdH
  let rBaseH := compileFuncCore base rArgsH.circuit (fun i => rArgsH.wires i.succ)
    (fun i => rArgsH.lt i.succ)
  let h1H := rArgsH.circuit.size_le_of_extends (rArgsH.circuit.extends_of_logicExtends rBaseH.ext)
  let rZH := addConstFalse rBaseH.circuit
  let h2H := rBaseH.circuit.size_le_of_extends (rBaseH.circuit.extends_of_logicExtends rZH.ext)
  let eZH := rArgsH.circuit.logicExtends_trans rBaseH.ext rZH.ext
  let basePadH := padWireVec WoutH rBaseH.wires rZH.wire
  let hBasePadH := padWireVec_lt WoutH (fun j => Nat.lt_of_lt_of_le (rBaseH.lt j) h2H) rZH.lt
  let hxZH : ∀ j, rArgsH.wires 0 j < rZH.circuit.size :=
    fun j => Nat.lt_of_lt_of_le (rArgsH.lt 0 j) (Nat.le_trans h1H h2H)
  let step0FnH := fun (c' : QCircuit) (curW : Fin (wsH 0) → Nat) (prevW : Fin WoutH → Nat)
      (he : rZH.circuit.LogicExtends c') (hc : ∀ j, curW j < c'.size)
      (hp : ∀ j, prevW j < c'.size) =>
    let hSz := rArgsH.circuit.size_le_of_extends
      (rArgsH.circuit.extends_of_logicExtends (rArgsH.circuit.logicExtends_trans eZH he))
    compileFuncCore step0 c' (consWires curW (consWires prevW (fun i => rArgsH.wires i.succ)))
      (consWires_lt hc (consWires_lt hp (fun i j => Nat.lt_of_lt_of_le (rArgsH.lt i.succ j) hSz)))
  let step1FnH := fun (c' : QCircuit) (curW : Fin (wsH 0) → Nat) (prevW : Fin WoutH → Nat)
      (he : rZH.circuit.LogicExtends c') (hc : ∀ j, curW j < c'.size)
      (hp : ∀ j, prevW j < c'.size) =>
    let hSz := rArgsH.circuit.size_le_of_extends
      (rArgsH.circuit.extends_of_logicExtends (rArgsH.circuit.logicExtends_trans eZH he))
    compileFuncCore step1 c' (consWires curW (consWires prevW (fun i => rArgsH.wires i.succ)))
      (consWires_lt hc (consWires_lt hp (fun i j => Nat.lt_of_lt_of_le (rArgsH.lt i.succ j) hSz)))
  let boundFnH := fun (c' : QCircuit) (curW : Fin (wsH 0) → Nat)
      (he : rZH.circuit.LogicExtends c') (hc : ∀ j, curW j < c'.size) =>
    let hSz := rArgsH.circuit.size_le_of_extends
      (rArgsH.circuit.extends_of_logicExtends (rArgsH.circuit.logicExtends_trans eZH he))
    let rB := compileFuncCore bound c' (consWires curW (fun i => rArgsH.wires i.succ))
      (consWires_lt hc (fun i j => Nat.lt_of_lt_of_le (rArgsH.lt i.succ j) hSz))
    (⟨rB.circuit, fun j => rB.wires ⟨j.val, by rw [WbdEqH]; exact j.isLt⟩,
      rB.ext, fun j => rB.lt _⟩ : CWireVec c' WbdH)
  let rEndL := compileLRNLoop rZL.circuit (rArgsL.wires 0) rZL.wire hxZL rZL.lt
    step0FnL step1FnL boundFnL (Nat.le_max_right WbaL WbdL) basePadL hBasePadL (wsL 0) (Nat.le_refl _)
  let rEndH := compileLRNLoop rZH.circuit (rArgsH.wires 0) rZH.wire hxZH rZH.lt
    step0FnH step1FnH boundFnH (Nat.le_max_right WbaH WbdH) basePadH hBasePadH (wsH 0) (Nat.le_refl _)
  have eEndL : rEndL.circuit.Extends cTot := eL
  have eEndH : rEndH.circuit.Extends cTot := eTH
  have hLoopExt : ∀ {W0 Wout Ws0 Ws1 Wbd : Nat} (c : QCircuit) (xw : Fin W0 → Nat) (zw : Nat)
      (hx : ∀ j, xw j < c.size) (hz : zw < c.size)
      (s0 : ∀ (c' : QCircuit) (curW : Fin W0 → Nat) (prevW : Fin Wout → Nat),
        c.LogicExtends c' → (∀ j, curW j < c'.size) → (∀ j, prevW j < c'.size) → CWireVec c' Ws0)
      (s1 : ∀ (c' : QCircuit) (curW : Fin W0 → Nat) (prevW : Fin Wout → Nat),
        c.LogicExtends c' → (∀ j, curW j < c'.size) → (∀ j, prevW j < c'.size) → CWireVec c' Ws1)
      (bd : ∀ (c' : QCircuit) (curW : Fin W0 → Nat),
        c.LogicExtends c' → (∀ j, curW j < c'.size) → CWireVec c' Wbd)
      (hw : Wbd ≤ Wout) (bs : Fin Wout → Nat) (hbs : ∀ j, bs j < c.size)
      (d₀ : Nat) (hd₀ : d₀ ≤ W0) (d : Nat) (hd : d ≤ W0), d₀ ≤ d →
      (compileLRNLoop c xw zw hx hz s0 s1 bd hw bs hbs d₀ hd₀).circuit.Extends
        (compileLRNLoop c xw zw hx hz s0 s1 bd hw bs hbs d hd).circuit := by
    intro W0 Wout Ws0 Ws1 Wbd c xw zw hx hz s0 s1 bd hw bs hbs d₀ hd₀ d
    induction d with
    | zero =>
        intro _ hle
        have h0 : d₀ = 0 := by omega
        subst h0; exact c.extends_refl
    | succ d0 ih =>
        intro hd hle
        if hlt : d₀ < d0 + 1 then
          let rP := compileLRNLoop c xw zw hx hz s0 s1 bd hw bs hbs d0 (by omega)
          exact (compileLRNLoop c xw zw hx hz s0 s1 bd hw bs hbs d₀ hd₀).circuit.extends_trans
            (ih (by omega) (by omega))
            (rP.circuit.extends_of_logicExtends
              (compileLRNStep_extends_prev c xw zw hx hz s0 s1 bd rP (W0 - (d0 + 1)) (by omega)))
        else
          have heq : d₀ = d0 + 1 := by omega
          subst heq
          exact (compileLRNLoop c xw zw hx hz s0 s1 bd hw bs hbs (d0 + 1) hd).circuit.extends_refl
  have ePrevL : rPrevL.circuit.Extends cTot :=
    rPrevL.circuit.extends_trans
      (hLoopExt _ _ _ _ _ _ _ _ _ _ _ d' hdPrevL (wsL 0) (Nat.le_refl _) hdPrevL) eEndL
  have h1b : 1 ≤ wsH 0 := by dsimp only [wsH]; change 1 ≤ termWidth m x; omega
  have hdb : 1 + d' ≤ wsH 0 := by dsimp only [wsH]; change 1 + d' ≤ termWidth m x; omega
  have hLoop1Ext : (compileLRNLoop rZH.circuit (rArgsH.wires 0) rZH.wire hxZH rZH.lt
      step0FnH step1FnH boundFnH (Nat.le_max_right WbaH WbdH) basePadH hBasePadH 1 h1b).circuit.Extends
      cTot :=
    (compileLRNLoop rZH.circuit (rArgsH.wires 0) rZH.wire hxZH rZH.lt
      step0FnH step1FnH boundFnH (Nat.le_max_right WbaH WbdH) basePadH hBasePadH 1 h1b).circuit.extends_trans
      (hLoopExt _ _ _ _ _ _ _ _ _ _ _ 1 h1b (wsH 0) (Nat.le_refl _) h1b) eEndH
  have hLoopEqH : compileLRNLoop rZH.circuit (rArgsH.wires 0) rZH.wire hxZH rZH.lt
      step0FnH step1FnH boundFnH (Nat.le_max_right WbaH WbdH) basePadH hBasePadH (1 + d') hdb = rEndH := by
    have hGen : ∀ (d₁ d₂ : Nat) (hd₁ : d₁ ≤ wsH 0) (hd₂ : d₂ ≤ wsH 0), d₁ = d₂ →
        compileLRNLoop rZH.circuit (rArgsH.wires 0) rZH.wire hxZH rZH.lt
          step0FnH step1FnH boundFnH (Nat.le_max_right WbaH WbdH) basePadH hBasePadH d₁ hd₁ =
          compileLRNLoop rZH.circuit (rArgsH.wires 0) rZH.wire hxZH rZH.lt
            step0FnH step1FnH boundFnH (Nat.le_max_right WbaH WbdH) basePadH hBasePadH d₂ hd₂
      | _, _, _, _, rfl => rfl
    exact hGen (1 + d') (wsH 0) hdb (Nat.le_refl _)
      (by dsimp only [wsH]; change 1 + d' = termWidth m x; omega)
  have eZTotL : rZL.circuit.Extends cTot :=
    rZL.circuit.extends_trans (rZL.circuit.extends_of_logicExtends rEndL.ext) eEndL
  have eZTotH : rZH.circuit.Extends cTot :=
    rZH.circuit.extends_trans (rZH.circuit.extends_of_logicExtends rEndH.ext) eEndH
  have eBaseL : rBaseL.circuit.Extends cTot :=
    rBaseL.circuit.extends_trans (rBaseL.circuit.extends_of_logicExtends rZL.ext) eZTotL
  have eBaseH : rBaseH.circuit.Extends cTot :=
    rBaseH.circuit.extends_trans (rBaseH.circuit.extends_of_logicExtends rZH.ext) eZTotH
  have eArgsL : rArgsL.circuit.Extends cTot :=
    rArgsL.circuit.extends_trans (rArgsL.circuit.extends_of_logicExtends rBaseL.ext) eBaseL
  have eArgsH : rArgsH.circuit.Extends cTot :=
    rArgsH.circuit.extends_trans (rArgsH.circuit.extends_of_logicExtends rBaseH.ext) eBaseH
  let stepYs := fun (j : Fin k) (c' : QCircuit) => compileTerm c' m env (ys j)
  let rXL := compileTerm QCircuit.empty m env x
  let rYsL := compileTermFam rXL.circuit stepYs
  have eXL : rXL.circuit.Extends cTot := rXL.circuit.extends_trans rYsL.ext eArgsL
  let rXH := compileTerm cTH m env x
  let rHZH := addConstFalse rXH.circuit
  have hHalf := compileHalfTerm_eq cTH m env x
  let rYsH := compileTermFam (stepArgsH 0 cTH).circuit stepYs
  have eHalfH : (compileTerm cTH m env (halfTerm x)).circuit.Extends cTot :=
    (compileTerm cTH m env (halfTerm x)).circuit.extends_trans rYsH.ext eArgsH
  have eHZH : rHZH.circuit.Extends cTot := hHalf.1 ▸ eHalfH
  have eXH : rXH.circuit.Extends cTot :=
    rXH.circuit.extends_trans (rXH.circuit.extends_of_logicExtends rHZH.ext) eHZH
  have mHZH : qIff (.fvar (b + rHZH.wire)) .bot ∈ Γ := mem_addConstFalse eHZH hDef
  let mArgsP := (termBitPoly x).max (maxPolyFin (fun j => termBitPoly (ys j)))
  let MArgs := mArgsP.eval M
  have hMx : termWidth m x ≤ MArgs :=
    Nat.le_trans (termWidth_le_poly m x)
      (Nat.le_trans ((termBitPoly x).eval_mono hM) (PolyBound.le_eval_max_left _ _ M))
  have hMYs : maxBitBound (fun j => termWidth m (ys j)) ≤ MArgs :=
    maxBitBound_le fun j =>
      Nat.le_trans (termWidth_le_poly m (ys j))
        (Nat.le_trans ((termBitPoly (ys j)).eval_mono hM)
          (Nat.le_trans (le_eval_maxPolyFin (fun r => termBitPoly (ys r)) j M)
            (PolyBound.le_eval_max_right _ _ M)))
  have hML : maxBitBound wsL ≤ MArgs :=
    maxBitBound_le fun i => by
      cases i using Fin.cases with
      | zero => exact hMx
      | succ j => exact Nat.le_trans (le_maxBitBound (fun r => termWidth m (ys r)) j) hMYs
  have hMH : maxBitBound wsH ≤ MArgs :=
    maxBitBound_le fun i => by
      cases i using Fin.cases with
      | zero => exact hMx
      | succ j => exact Nat.le_trans (le_maxBitBound (fun r => termWidth m (ys r)) j) hMYs
  let lOut := (lenPoly base).max (lenPoly bound)
  let lIn := PolyBound.id.max lOut
  let MStep := lIn.eval MArgs
  have hWbaLLe : WbaL ≤ lOut.eval MArgs :=
    Nat.le_trans (funcOutWidth_le_lenPoly base _)
      (Nat.le_trans ((lenPoly base).eval_mono hMYs) (PolyBound.le_eval_max_left _ _ MArgs))
  have hWbdLLe : WbdL ≤ lOut.eval MArgs :=
    Nat.le_trans (funcOutWidth_le_lenPoly bound _)
      (Nat.le_trans ((lenPoly bound).eval_mono hML) (PolyBound.le_eval_max_right _ _ MArgs))
  have hWbdHLe : WbdH ≤ lOut.eval MArgs :=
    Nat.le_trans (funcOutWidth_le_lenPoly bound _)
      (Nat.le_trans ((lenPoly bound).eval_mono hMH) (PolyBound.le_eval_max_right _ _ MArgs))
  have hWoutLLe : WoutL ≤ lOut.eval MArgs := Nat.max_le.mpr ⟨hWbaLLe, hWbdLLe⟩
  have hWoutHLe : WoutH ≤ lOut.eval MArgs := Nat.max_le.mpr ⟨hWbaLLe, hWbdHLe⟩
  have hMArgsLeStep : MArgs ≤ MStep := by
    have hIdL : MArgs + 1 ≤ MStep := by
      rw [← PolyBound.eval_id MArgs]
      exact PolyBound.le_eval_max_left PolyBound.id lOut MArgs
    omega
  have hOutLeStep : lOut.eval MArgs ≤ MStep := PolyBound.le_eval_max_right PolyBound.id lOut MArgs
  have hMStepL : maxBitBound (consBounds (wsL 0) (consBounds WoutL (fun i => wsL i.succ))) ≤ MStep := by
    rw [maxBitBound_consBounds, maxBitBound_consBounds]
    exact Nat.max_le.mpr ⟨Nat.le_trans hMx hMArgsLeStep,
      Nat.max_le.mpr ⟨Nat.le_trans hWoutLLe hOutLeStep, Nat.le_trans hMYs hMArgsLeStep⟩⟩
  have hMStepH : maxBitBound (consBounds (wsH 0) (consBounds WoutH (fun i => wsH i.succ))) ≤ MStep := by
    rw [maxBitBound_consBounds, maxBitBound_consBounds]
    exact Nat.max_le.mpr ⟨Nat.le_trans hMx hMArgsLeStep,
      Nat.max_le.mpr ⟨Nat.le_trans hWoutHLe hOutLeStep, Nat.le_trans hMYs hMArgsLeStep⟩⟩
  let EX := bvEqList (circuitBitVec b rXL.wires) (circuitBitVec b rXH.wires)
  let EYs := famEqList b b rYsL.wires rYsH.wires
  let Γ1 := EX ++ Γ
  let Γ2 := EYs ++ Γ1
  have hTopH : qIff (.fvar (b + rArgsH.wires 0 ⟨d', by change d' < termWidth m x; omega⟩))
      .bot ∈ Γ2 := by
    have hEqW : rArgsH.wires 0 ⟨d', by change d' < termWidth m x; omega⟩ =
        rHZH.wire := by
      have hc := congrFun hHalf.2 ⟨d', by change d' < termWidth m x; omega⟩
      have hn : ¬(d' + 1 < termWidth m x) := by omega
      change (compileTerm cTH m env (halfTerm x)).wires ⟨d', _⟩ = rHZH.wire
      simpa only [shiftRightWires, hn, ↓reduceDIte] using hc
    rw [hEqW]
    exact List.mem_append_right _ (List.mem_append_right _ mHZH)
  have hShiftXH : ∀ j (hj : j < d'),
      qIff (.fvar (b + rArgsL.wires 0 ⟨j + 1, by change j + 1 < termWidth m x; omega⟩))
        (.fvar (b + rArgsH.wires 0 ⟨j, by change j < termWidth m x; omega⟩)) ∈ Γ2 := by
    intro j hj
    have hj1 : j + 1 < termWidth m x := by omega
    have hEqW : rArgsH.wires 0 ⟨j, by change j < termWidth m x; omega⟩ =
        rXH.wires ⟨j + 1, hj1⟩ := by
      have hc := congrFun hHalf.2 ⟨j, by change j < termWidth m x; omega⟩
      change (compileTerm cTH m env (halfTerm x)).wires ⟨j, _⟩ = rXH.wires ⟨j + 1, hj1⟩
      simpa only [shiftRightWires, hj1, ↓reduceDIte] using hc
    rw [hEqW]
    have hm := mem_accumList_of_lt
      (bvBitEq (circuitBitVec b rXL.wires) (circuitBitVec b rXH.wires))
      (show j + 1 < (termWidth m x).max (termWidth m x) by
        have hms : (termWidth m x).max (termWidth m x) = termWidth m x := Nat.max_self _
        rw [hms]; exact hj1)
    have hBit : bvBitEq (circuitBitVec b rXL.wires) (circuitBitVec b rXH.wires) (j + 1) =
        qIff (.fvar (b + rXL.wires ⟨j + 1, hj1⟩)) (.fvar (b + rXH.wires ⟨j + 1, hj1⟩)) := by
      simp only [bvBitEq, bitAt, circuitBitVec, hj1, ↓reduceDIte]
    rw [hBit] at hm
    exact List.mem_append_right _ (List.mem_append_left _ hm)
  let KYs := sumFinVec (fun j => Nat.max (termWidth m (ys j)) (termWidth m (ys j)))
  let KOut := Nat.max WoutL WoutH
  let dLeaf := dCont.weakenSubLPolyBase (Γ₂ := Γ2) (K := KOut) (Q := KOut * 7)
    (fun _ h => List.mem_append_right _ (List.mem_append_right _ h))
    (by simp only [Γ2, Γ1, List.length_append]; omega)
    (by simp only [Γ2, Γ1, qListSize_append]; omega)
    (Nat.le_of_eq (accumList_length _ _))
    (qListSize_accumList_le _ 7 _ (fun r _ => Nat.le_of_eq
      (qSize_bvBitEq (bitVecAtom_circuitBitVec b _) (bitVecAtom_circuitBitVec b _) r)))
  let dShift := (g0StarB_compileLRNLoop_half_shift d' hWx hWx
    (hx₁ := hxZL) (hx₂ := hxZH) (hz₁ := rZL.lt) (hz₂ := rZH.lt)
    (Nat.le_max_right WbaL WbdL) (Nat.le_max_right WbaH WbdH) h1b
    (((funcCongrPoly base).eval MArgs + (Nat.max WoutL WoutH * 5800 + 5800) +
        8 * Nat.max WbaL WbaH + 8 * Nat.max WoutL WoutH + 32) +
      ((1 + 1) * ((wsH 0 + WoutH + 1) * 20000) + 20000) +
      Nat.max WoutL WoutH * 4320 + 16 * Nat.max WoutL WoutH + 16 * Nat.max WoutH WoutH + 4500)
    ((funcCongrPoly step0).eval MStep)
    ((funcCongrPoly step1).eval MStep)
    ((funcCongrPoly bound).eval MArgs)
    (Γ := Γ2) (Δ := Δ)
    (fun φ hφ => List.mem_append_right _ (List.mem_append_right _ (hDef φ hφ)))
    (fun φ hφ => List.mem_append_right _ (List.mem_append_right _ (hDef φ hφ)))
    (List.mem_append_right _ (List.mem_append_right _ (mem_addConstFalse eZTotL hDef)))
    (List.mem_append_right _ (List.mem_append_right _ (mem_addConstFalse eZTotH hDef)))
    hTopH hShiftXH
    (fun B' dB' =>
      g0StarB_chain_bvEq
        (bitVecAtom_circuitBitVec b basePadL)
        (bitVecAtom_circuitBitVec b basePadH)
        (bitVecAtom_circuitBitVec b
          (compileLRNLoop rZH.circuit (rArgsH.wires 0) rZH.wire hxZH rZH.lt
            step0FnH step1FnH boundFnH (Nat.le_max_right WbaH WbdH) basePadH hBasePadH 1 h1b).wires)
        (fun {Γ'} B1 hSub1 dB1 =>
          g0StarB_pipe_bvEq
            (bitVecAtom_circuitBitVec b rBaseL.wires)
            (bitVecAtom_circuitBitVec b rBaseH.wires)
            (bitVecAtom_circuitBitVec b basePadL)
            (bitVecAtom_circuitBitVec b basePadH)
            (fun B1' dB1' =>
              g0StarB_compileFunc_bvEq_congr base
                (fun i => rArgsL.wires i.succ) (fun i => rArgsH.wires i.succ)
                (fun i => rArgsL.lt i.succ) (fun i => rArgsH.lt i.succ)
                MArgs hMYs hMYs eBaseL eBaseH B1'
                (fun φ hφ => hSub1 φ (List.mem_append_right _ (List.mem_append_right _ (hDef φ hφ))))
                (fun φ hφ => hSub1 φ (List.mem_append_right _ (List.mem_append_right _ (hDef φ hφ))))
                (fun j r hr => hSub1 _ (List.mem_append_left _
                  (mem_famEqList b b rYsL.wires rYsH.wires j hr))) dB1')
            (fun B1'' dB1'' =>
              g0StarB_padWireVec_congr (Nat.le_max_left WbaL WbdL) (Nat.le_max_left WbaH WbdH)
                rBaseL.wires rBaseH.wires rZL.wire rZH.wire b b B1''
                (List.mem_append_right _ (hSub1 _ (List.mem_append_right _
                  (List.mem_append_right _ (mem_addConstFalse eZTotL hDef)))))
                (List.mem_append_right _ (hSub1 _ (List.mem_append_right _
                  (List.mem_append_right _ (mem_addConstFalse eZTotH hDef)))))
                (fun r hr => List.mem_append_left _ (mem_accumList_of_lt _ hr)) dB1'')
            dB1)
        (fun {Γ'} B2 hSub2 dB2 =>
          g0StarB_compileLRNLoop_zero_prefix d' 1 h1b
            (by dsimp only [wsH]; change 1 ≤ termWidth m x - d'; omega)
            hLoop1Ext B2
            (fun φ hφ => hSub2 φ (List.mem_append_right _ (List.mem_append_right _ (hDef φ hφ))))
            (hSub2 _ (List.mem_append_right _ (List.mem_append_right _
              (mem_addConstFalse eZTotH hDef))))
            (fun r hr hd'r => by
              have hrEq : r = d' := by dsimp only [wsH] at hr; change r < termWidth m x at hr; omega
              have hFinEq : (⟨r, hr⟩ : Fin (wsH 0)) =
                  ⟨d', by dsimp only [wsH]; change d' < termWidth m x; omega⟩ := by
                ext; exact hrEq
              rw [hFinEq]
              exact hSub2 _ hTopH)
            dB2)
        dB')
    (fun {_ _ cur₁ cur₂ prev₁ prev₂ _ _ _ _ _ _} ex0a ex0b {_} B' hSub hcEq hpEq dB' =>
      g0StarB_compileFunc_bvEq_congr step0
        (consWires cur₁ (consWires prev₁ (fun i => rArgsL.wires i.succ)))
        (consWires cur₂ (consWires prev₂ (fun i => rArgsH.wires i.succ))) _ _
        MStep hMStepL hMStepH ex0a ex0b B'
        (fun φ hφ => hSub φ (List.mem_append_right _ (List.mem_append_right _ (hDef φ hφ))))
        (fun φ hφ => hSub φ (List.mem_append_right _ (List.mem_append_right _ (hDef φ hφ))))
        (bvBitEq_consWires hcEq (bvBitEq_consWires hpEq
          (fun j r hr => hSub _ (List.mem_append_left _
            (mem_famEqList b b rYsL.wires rYsH.wires j hr))))) dB')
    (fun {_ _ cur₁ cur₂ prev₁ prev₂ _ _ _ _ _ _} ex1a ex1b {_} B' hSub hcEq hpEq dB' =>
      g0StarB_compileFunc_bvEq_congr step1
        (consWires cur₁ (consWires prev₁ (fun i => rArgsL.wires i.succ)))
        (consWires cur₂ (consWires prev₂ (fun i => rArgsH.wires i.succ))) _ _
        MStep hMStepL hMStepH ex1a ex1b B'
        (fun φ hφ => hSub φ (List.mem_append_right _ (List.mem_append_right _ (hDef φ hφ))))
        (fun φ hφ => hSub φ (List.mem_append_right _ (List.mem_append_right _ (hDef φ hφ))))
        (bvBitEq_consWires hcEq (bvBitEq_consWires hpEq
          (fun j r hr => hSub _ (List.mem_append_left _
            (mem_famEqList b b rYsL.wires rYsH.wires j hr))))) dB')
    (fun {_ _ cur₁ cur₂ _ _ _ _} exba exbb {_} B' hSub hcEq dB' =>
      g0StarB_compileFunc_bvEq_congr bound
        (consWires cur₁ (fun i => rArgsL.wires i.succ))
        (consWires cur₂ (fun i => rArgsH.wires i.succ)) _ _
        MArgs
        (by change maxBitBound (consBounds (wsL 0) (fun i => wsL i.succ)) ≤ MArgs
            rw [hWsEqL]; exact hML)
        (by change maxBitBound (consBounds (wsH 0) (fun i => wsH i.succ)) ≤ MArgs
            rw [hWsEqH]; exact hMH)
        exba exbb B'
        (fun φ hφ => hSub φ (List.mem_append_right _ (List.mem_append_right _ (hDef φ hφ))))
        (fun φ hφ => hSub φ (List.mem_append_right _ (List.mem_append_right _ (hDef φ hφ))))
        (bvBitEq_consWires hcEq
          (fun j r hr => hSub _ (List.mem_append_left _
            (mem_famEqList b b rYsL.wires rYsH.wires j hr))))
        (dB'.castL (by
          dsimp only [boundFnL, boundFnH, compileFunc]
          rw [bvEqList_castWidth_eq WbdEqL.symm WbdEqH.symm b b _ _]
          rfl)))
    d' (Nat.le_refl d') hdPrevL hdb ePrevL (hLoopEqH.symm ▸ eEndH) _
    (dLeaf.castL (by
      change bvEqList (circuitBitVec b rPrevL.wires) (circuitBitVec b rEndH.wires) ++ Γ2 = _
      rw [← hLoopEqH]
      rfl))).mono
    ((Nat.add_assoc BCont _ _).le.trans (Nat.add_le_add_left (polyCost_add_self Γ2 Δ) BCont))
  let dStep2 := g0StarB_seq_ctx (K₁ := KYs) (Q₁ := 7 * KYs)
    (Nat.le_of_eq (famEqList_length b b rYsL.wires rYsH.wires))
    (qListSize_famEqList_le b b rYsL.wires rYsH.wires)
    (fun B dB => g0StarB_compileTermFam_congr stepYs stepYs eArgsL eArgsH
      (fun j => (termCongrPoly (ys j)).eval M) B
      (fun j c₁' c₂' ex₁ ex₂ {Γ''} B'' hSub dB'' =>
        g0StarB_compileTerm_sameEnv_congr (ys j) env hA M hM ex₁ ex₂ B''
          (fun φ hφ => hSub φ (List.mem_append_right _ (hDef φ hφ)))
          (fun φ hφ => hSub φ (List.mem_append_right _ (hDef φ hφ))) dB'')
      dB)
    dShift
  let dStep1 := g0StarB_seq_bvEq
    (bitVecAtom_circuitBitVec b rXL.wires) (bitVecAtom_circuitBitVec b rXH.wires)
    (fun B dB => g0StarB_compileTerm_sameEnv_congr x env hA M hM eXL eXH B hDef hDef dB)
    dStep2
  have ⟨hwSumParts, hSqEq, hPLrn, hOut⟩ :=
    lrnPrevHalfPoly_eval_ge base step0 step1 bound x ys hM
  let lStep := ((lenPoly step0).max (lenPoly step1)).comp lIn
  let wSumP := ((PolyBound.id.add lOut).add lStep).add (PolyBound.const 4)
  have hParts : PolyBound.id.eval MArgs + lOut.eval MArgs + lStep.eval MArgs + 5 ≤
      wSumP.eval MArgs := hwSumParts
  have hS0LLe : funcOutWidth step0 (consBounds (wsL 0) (consBounds WoutL (fun i => wsL i.succ))) ≤
      lStep.eval MArgs :=
    Nat.le_trans (funcOutWidth_le_lenPoly step0 _)
      (Nat.le_trans ((lenPoly step0).eval_mono hMStepL)
        (Nat.le_trans (PolyBound.le_eval_max_left _ _ MStep) (PolyBound.le_eval_comp _ _ MArgs)))
  have hS0HLe : funcOutWidth step0 (consBounds (wsH 0) (consBounds WoutH (fun i => wsH i.succ))) ≤
      lStep.eval MArgs :=
    Nat.le_trans (funcOutWidth_le_lenPoly step0 _)
      (Nat.le_trans ((lenPoly step0).eval_mono hMStepH)
        (Nat.le_trans (PolyBound.le_eval_max_left _ _ MStep) (PolyBound.le_eval_comp _ _ MArgs)))
  have hS1LLe : funcOutWidth step1 (consBounds (wsL 0) (consBounds WoutL (fun i => wsL i.succ))) ≤
      lStep.eval MArgs :=
    Nat.le_trans (funcOutWidth_le_lenPoly step1 _)
      (Nat.le_trans ((lenPoly step1).eval_mono hMStepL)
        (Nat.le_trans (PolyBound.le_eval_max_right _ _ MStep) (PolyBound.le_eval_comp _ _ MArgs)))
  have hS1HLe : funcOutWidth step1 (consBounds (wsH 0) (consBounds WoutH (fun i => wsH i.succ))) ≤
      lStep.eval MArgs :=
    Nat.le_trans (funcOutWidth_le_lenPoly step1 _)
      (Nat.le_trans ((lenPoly step1).eval_mono hMStepH)
        (Nat.le_trans (PolyBound.le_eval_max_right _ _ MStep) (PolyBound.le_eval_comp _ _ MArgs)))
  have hdId : d' ≤ PolyBound.id.eval MArgs := by
    rw [PolyBound.eval_id]; omega
  have h0Id : wsL 0 ≤ PolyBound.id.eval MArgs := by
    rw [PolyBound.eval_id]; dsimp only [wsL]; change termWidth m x ≤ MArgs + 1; omega
  exact dStep1.mono (Nat.add_le_add_left (polyCost_mono
    (lrnPrevHalf_arith
      ((termCongrPoly x).eval M)
      (sumFinVec (fun j => (termCongrPoly (ys j)).eval M))
      (termWidth m x) KYs
      ((funcCongrPoly base).eval MArgs)
      (wsL 0) WoutL WoutH WbaL WbaH
      _ _ WbdL _ _ WbdH
      ((funcCongrPoly step0).eval MStep) ((funcCongrPoly step1).eval MStep)
      ((funcCongrPoly bound).eval MArgs) d'
      (wSumP.eval MArgs)
      (PolyBound.id.eval MArgs) _ (700 + 1) (10000 + 1) (10 + 1)
      (((funcCongrPoly (.lrn base step0 step1 bound)).comp mArgsP).eval M)
      ((lrnPrevHalfPoly base step0 step1 bound x ys).eval M)
      _ _ KOut (lOut.eval MArgs)
      rfl rfl rfl hdId
      (Nat.le_trans h0Id (by omega))
      (Nat.le_trans hWoutLLe (by omega)) (Nat.le_trans hWoutHLe (by omega))
      (Nat.le_trans hS0LLe (by omega)) (Nat.le_trans hS0HLe (by omega))
      (Nat.le_trans hS1LLe (by omega)) (Nat.le_trans hS1HLe (by omega))
      (Nat.le_max_right _ _) (Nat.le_max_right _ _)
      (Nat.le_max_left _ _) (Nat.le_max_left _ _)
      (by omega) (by omega) (by omega) (by omega)
      (Nat.le_of_eq hSqEq.symm) hPLrn
      (Nat.le_refl _) (Nat.max_le.mpr ⟨hWoutLLe, hWoutHLe⟩) hOut) Γ Δ) BCont)

/-- Polynomial `polyCost` envelope for `g0StarB_notIsZero_from_eqZero`. -/
def notIsZeroFromEqZeroPoly {ctx : Nat} (x : PV1Term false ctx) : PolyBound :=
  let w := (termBitPoly x).add (PolyBound.const 2)
  ((termCongrPoly x).add ((PolyBound.const 20000).mul (w.mul w))).add (PolyBound.const 40000)

/-- Pure `Nat` arithmetic helper for `g0StarB_notIsZero_from_eqZero` (zero circuits in scope). -/
theorem notIsZeroFromEqZero_arith (Wx Px Bw Wval Out : Nat)
    (h1 : Wx ≤ Bw) (hW : Bw + 3 ≤ Wval)
    (hOut : Px + 20001 * (Wval * Wval) + 40000 ≤ Out) :
    (Px + ((Wx + 1) * (Wx + 1) * 17000 + 30000) + 8 * Wx) + 2 + 2 ≤ Out := by
  have hm : (Wx + 1) * (Wx + 2) ≤ Wval * Wval :=
    Nat.mul_le_mul (by omega) (by omega)
  have hSub : (Wx + 1) * (Wx + 1) * 17000 + 8 * Wx ≤ ((Wx + 1) * (Wx + 2)) * 17000 := by
    rw [Nat.mul_add (Wx + 1) Wx 2, Nat.mul_add (Wx + 1) Wx 1]
    clear hOut hm; omega
  have hMul : ((Wx + 1) * (Wx + 2)) * 17000 ≤ 20001 * (Wval * Wval) := by
    rw [Nat.mul_comm _ 17000]
    exact Nat.mul_le_mul (by omega) hm
  have hSq := Nat.le_trans hSub hMul
  clear hm hSub hMul
  omega

/-- Derive `.neg (.fvar (bR + (addIsZero cCur curW hcur).wire))` from unpacked `¬(x = 0)` at `bZ`
when `curW = (compileTerm cX m env x).wires`. -/
def g0StarB_notIsZero_from_eqZero {ctx W : Nat} {cCur cX cTotR : QCircuit} {m : Fin ctx → Nat}
    (env : ∀ i : Fin ctx, BitVecQ (m i)) (hA : ∀ i, BitVecAtom (env i))
    (M : Nat) (hM : maxBitBound m ≤ M) (x : PV1Term false ctx)
    {curW : Fin W → Nat} {hcur : ∀ j, curW j < cCur.size}
    (hW : termWidth m x = W)
    (hCurEq : (fun j : Fin (termWidth m x) => curW ⟨j.val, hW ▸ j.isLt⟩) =
      (compileTerm cX m env x).wires)
    (eZR : (addIsZero cCur curW hcur).circuit.Extends cTotR)
    (eXR : (compileTerm cX m env x).circuit.Extends cTotR)
    {bZ bR : Nat} {Γ Δ : List QForm}
    (hDefZ : ∀ φ ∈ circuitDefList (compileEqCircuit m env x zeroTerm).1 bZ, φ ∈ Γ)
    (hDefR : ∀ φ ∈ circuitDefList cTotR bR, φ ∈ Γ)
    (hLitZ : .neg (.fvar (bZ + (compileEqCircuit m env x zeroTerm).2)) ∈ Γ) :
    GStarBounded 0 Γ (.neg (.fvar (bR + (addIsZero cCur curW hcur).wire)) :: Δ)
      (polyCost ((notIsZeroFromEqZeroPoly x).eval M) Γ Δ) := by
  let cZ := (compileEqCircuit m env x zeroTerm).1
  let rXZ := compileTerm QCircuit.empty m env x
  let rZZ := compileTerm rXZ.circuit m env zeroTerm
  let hsZ := rXZ.circuit.size_le_of_extends rZZ.ext
  have ⟨eXZ, _⟩ := compileEqCircuit_parts_ext m env x zeroTerm
  have eEqZ : (addBvEqFlex rZZ.circuit rXZ.wires rZZ.wires
      (fun j => Nat.lt_of_lt_of_le (rXZ.lt j) hsZ) rZZ.lt).circuit.Extends cZ :=
    cZ.extends_refl
  let rXR := compileTerm cX m env x
  let goal := QForm.neg (.fvar (bR + (addIsZero cCur curW hcur).wire))
  let E := bvEqList (circuitBitVec bZ rXZ.wires) (circuitBitVec bR rXR.wires)
  have hEqCur : bvEqList (circuitBitVec bZ rXZ.wires) (circuitBitVec bR curW) = E := by
    dsimp only [E, rXR]
    rw [← hCurEq]
    exact (bvEqList_castWidth_eq rfl hW bZ bR rXZ.wires curW).symm
  let dNz := ((g0StarB_notIsZero_of_notEqZero hW eEqZ eZR
    (Γ := E ++ Γ) (Δ := Δ)
    (fun φ hφ => List.mem_append_right _ (hDefZ φ hφ))
    (fun φ hφ => List.mem_append_right _ (hDefR φ hφ))
    (List.mem_append_right _ hLitZ)
    (fun k hk => by
      have hm := mem_accumList_of_lt
        (bvBitEq (circuitBitVec bZ rXZ.wires) (circuitBitVec bR curW)) hk
      change bvBitEq (circuitBitVec bZ rXZ.wires) (circuitBitVec bR curW) k ∈ E ++ Γ
      rw [← hEqCur]
      exact List.mem_append_left _ hm)).mono
    (polyCost_mono_consR _ (E ++ Γ) Δ goal)).mono (Nat.le_add_left _ 0)
  let dAll := ((g0StarB_seq_bvEq
    (bitVecAtom_circuitBitVec bZ rXZ.wires) (bitVecAtom_circuitBitVec bR rXR.wires)
    (fun B dB => g0StarB_compileTerm_sameEnv_congr x env hA M hM eXZ eXR B hDefZ hDefR dB)
    dNz).mono (by rw [Nat.zero_add])).dropRPoly
    (R := goal) (Rsz := 2) (Nat.le_refl 2)
  have hWxLe : termWidth m x ≤ (termBitPoly x).eval M :=
    Nat.le_trans (termWidth_le_poly m x) ((termBitPoly x).eval_mono hM)
  have hmSelf : Nat.max (termWidth m x) (termWidth m x) = termWidth m x := Nat.max_self _
  let w := (termBitPoly x).add (PolyBound.const 2)
  have hw := PolyBound.le_eval_add (termBitPoly x) (PolyBound.const 2) M
  have ha1 := PolyBound.le_eval_add (termCongrPoly x) ((PolyBound.const 20000).mul (w.mul w)) M
  have ha2 := PolyBound.le_eval_add
    ((termCongrPoly x).add ((PolyBound.const 20000).mul (w.mul w))) (PolyBound.const 40000) M
  have hOutGe : (termCongrPoly x).eval M + 20001 * (w.eval M * w.eval M) + 40000 ≤
      (notIsZeroFromEqZeroPoly x).eval M := by
    simp only [notIsZeroFromEqZeroPoly]
    dsimp only [w] at ha1 ha2 ⊢
    simp only [PolyBound.eval_mul, PolyBound.eval_const] at ha1 ha2
    clear dAll dNz hEqCur eEqZ eXZ hsZ rZZ rXZ cZ rXR goal E hDefZ hDefR hLitZ hWxLe hmSelf hw
    omega
  exact dAll.mono (polyCost_mono (by
    rw [hmSelf]
    exact notIsZeroFromEqZero_arith (termWidth m x) ((termCongrPoly x).eval M)
      ((termBitPoly x).eval M) (w.eval M) ((notIsZeroFromEqZeroPoly x).eval M)
      hWxLe (by simp only [PolyBound.eval_const] at hw; exact hw) hOutGe) Γ Δ)

/-- Polynomial `polyCost` envelope for `g0StarB_lrnBound_eq_vTerm`. -/
def lrnBoundVTermPoly {ctx k : Nat} (bound : PV1Func false (k + 1))
    (x : PV1Term false ctx) (ys : Fin k → PV1Term false ctx) : PolyBound :=
  let mArgs := (termBitPoly x).max (maxPolyFin (fun j => termBitPoly (ys j)))
  let pArgs := (termCongrPoly x).add (sumPolyFin (fun j => termCongrPoly (ys j)))
  let wArgs := ((termBitPoly x).add (sumPolyFin (fun j => termBitPoly (ys j)))).add
    ((lenPoly bound).comp mArgs)
  ((pArgs.add ((funcCongrPoly bound).comp mArgs)).add ((PolyBound.const 48).mul wArgs)).add
    (PolyBound.const 1000)

/-- Left-only width-reindex invariance for `bvEqList` (leaves the right wire vector untouched). -/
theorem bvEqList_castWidth_left {Wa₁ Wa₂ Wb : Nat} (ha : Wa₁ = Wa₂)
    (b₁ b₂ : Nat) (u : Fin Wa₂ → Nat) (hu : ∀ j : Fin Wa₁, j.val < Wa₂) (v : Fin Wb → Nat) :
    bvEqList (circuitBitVec b₁ (fun j : Fin Wa₁ => u ⟨j.val, hu j⟩)) (circuitBitVec b₂ v) =
      bvEqList (circuitBitVec b₁ u) (circuitBitVec b₂ v) := by
  subst ha
  rfl

/-- Pure `Nat` budget helper for `g0StarB_lrnBound_eq_vTerm` (zero circuits in scope). -/
theorem lrnBoundVTerm_arith (Px PYs PBd Wx KYs WB Out : Nat)
    (hOut : (Px + PYs) + PBd + 48 * (Wx + KYs + WB) + 1000 ≤ Out) :
    Px + ((PYs + 8 * KYs) + ((32 + WB + WB * 7) + PBd) + KYs + 7 * KYs) +
      8 * Nat.max Wx Wx ≤ Out := by
  have hmX : Nat.max Wx Wx = Wx := Nat.max_self Wx
  rw [hmX]
  have hRe : Px + ((PYs + 8 * KYs) + ((32 + WB + WB * 7) + PBd) + KYs + 7 * KYs) + 8 * Wx =
      ((Px + PYs) + PBd) + (8 * Wx + (8 * KYs + KYs + 7 * KYs) + (WB + WB * 7)) + 32 := by ac_rfl
  rw [hRe]
  have hW : 8 * Wx + (8 * KYs + KYs + 7 * KYs) + (WB + WB * 7) ≤ 48 * (Wx + KYs + WB) := by
    have hL : 8 * Wx + (8 * KYs + KYs + 7 * KYs) + (WB + WB * 7) ≤ 16 * (Wx + KYs + WB) := by
      clear hOut hRe hmX; omega
    exact Nat.le_trans hL (Nat.mul_le_mul_right _ (Nat.le_of_ble_eq_true rfl))
  have hC : 32 ≤ 1000 := Nat.le_of_ble_eq_true rfl
  exact Nat.le_trans (Nat.add_le_add (Nat.add_le_add (Nat.le_refl _) hW) hC) hOut

/-- Bitwise agreement in `G_0^*` between `rBd = boundFnL rRaw.circuit curW ...` inside `tL` and
`compileTerm cV m env (.app bound (Fin.cases x ys))`. -/
def g0StarB_lrnBound_eq_vTerm {ctx k : Nat} {cRaw cV cTot : QCircuit} {m : Fin ctx → Nat}
    (env : ∀ i : Fin ctx, BitVecQ (m i)) (hA : ∀ i, BitVecAtom (env i))
    (M : Nat) (hM : maxBitBound m ≤ M)
    (bound : PV1Func false (k + 1)) (x : PV1Term false ctx) (ys : Fin k → PV1Term false ctx)
    {curW : Fin (termWidth m (@Fin.cases k (fun _ => PV1Term false ctx) x ys 0)) → Nat}
    {restW : ∀ j : Fin k,
      Fin (termWidth m (@Fin.cases k (fun _ => PV1Term false ctx) x ys j.succ)) → Nat}
    (hCurEq : curW = (compileTerm QCircuit.empty m env x).wires)
    (hRestEq : restW = (compileTermFam (compileTerm QCircuit.empty m env x).circuit
      (fun j c' => compileTerm c' m env (ys j))).wires)
    {hcur : ∀ j, curW j < cRaw.size}
    {hrest : ∀ i j, restW i j < cRaw.size}
    {huCast : ∀ j : Fin (funcOutWidth bound (fun i => termWidth m (Fin.cases x ys i))),
      j.val < funcOutWidth bound
        (consBounds (termWidth m (@Fin.cases k (fun _ => PV1Term false ctx) x ys 0))
          (fun i => termWidth m (@Fin.cases k (fun _ => PV1Term false ctx) x ys i.succ)))}
    (eArgsL : (compileTermFam (compileTerm QCircuit.empty m env x).circuit
      (fun j c' => compileTerm c' m env (ys j))).circuit.Extends cTot)
    (eBdL : (compileFuncCore bound cRaw (consWires curW restW)
      (consWires_lt hcur hrest)).circuit.Extends cTot)
    (eVR : (compileTerm cV m env (.app bound (Fin.cases x ys))).circuit.Extends cTot)
    {b : Nat} {Γ Δ : List QForm} (BCont : Nat)
    (hDef : ∀ φ ∈ circuitDefList cTot b, φ ∈ Γ)
    (dCont : GStarBounded 0
      (bvEqList
        (circuitBitVec b (fun j : Fin (funcOutWidth bound (fun i => termWidth m (Fin.cases x ys i))) =>
          (compileFuncCore bound cRaw (consWires curW restW)
            (consWires_lt hcur hrest)).wires ⟨j.val, huCast j⟩))
        (circuitBitVec b (compileTerm cV m env (.app bound (Fin.cases x ys))).wires) ++ Γ)
      Δ BCont) :
    GStarBounded 0 Γ Δ
      (BCont + polyCost ((lrnBoundVTermPoly bound x ys).eval M) Γ Δ) := by
  let ws : Fin (k + 1) → Nat := fun i => termWidth m (Fin.cases x ys i)
  have hWsEq : consBounds (termWidth m x) (fun j => termWidth m (ys j)) = ws := by
    funext i; cases i using Fin.cases <;> rfl
  have hWbdEq : funcOutWidth bound (consBounds (termWidth m x) (fun j => termWidth m (ys j))) =
      funcOutWidth bound ws := congrArg (funcOutWidth bound) hWsEq
  let stepYs := fun (j : Fin k) (c' : QCircuit) => compileTerm c' m env (ys j)
  let rXL := compileTerm QCircuit.empty m env x
  let rYsL := compileTermFam rXL.circuit stepYs
  have eXL : rXL.circuit.Extends cTot := rXL.circuit.extends_trans rYsL.ext eArgsL
  let rXV := compileTerm cV m env x
  let rYsV := compileTermFam rXV.circuit stepYs
  let stepArgs := fun (i : Fin (k + 1)) (c' : QCircuit) =>
    compileTerm c' m env (Fin.cases x ys i)
  let rArgsV := compileTermFam cV stepArgs
  let rOutV := compileFunc rArgsV.circuit bound rArgsV.wires rArgsV.lt
  have eOutV : rOutV.circuit.Extends cTot := eVR
  have eArgsV : rArgsV.circuit.Extends cTot :=
    rArgsV.circuit.extends_trans (rArgsV.circuit.extends_of_logicExtends rOutV.ext) eOutV
  have eYsV : rYsV.circuit.Extends cTot := eArgsV
  have eXV : rXV.circuit.Extends cTot := rXV.circuit.extends_trans rYsV.ext eYsV
  let mArgsP := (termBitPoly x).max (maxPolyFin (fun j => termBitPoly (ys j)))
  let MArgs := mArgsP.eval M
  have hMx : termWidth m x ≤ MArgs :=
    Nat.le_trans (termWidth_le_poly m x)
      (Nat.le_trans ((termBitPoly x).eval_mono hM) (PolyBound.le_eval_max_left _ _ M))
  have hMYs : maxBitBound (fun j => termWidth m (ys j)) ≤ MArgs :=
    maxBitBound_le fun j =>
      Nat.le_trans (termWidth_le_poly m (ys j))
        (Nat.le_trans ((termBitPoly (ys j)).eval_mono hM)
          (Nat.le_trans (le_eval_maxPolyFin (fun r => termBitPoly (ys r)) j M)
            (PolyBound.le_eval_max_right _ _ M)))
  have hMArgs : maxBitBound ws ≤ MArgs := by
    rw [← hWsEq, maxBitBound_consBounds]
    exact Nat.max_le.mpr ⟨hMx, hMYs⟩
  let KYs := sumFinVec (fun j => Nat.max (termWidth m (ys j)) (termWidth m (ys j)))
  let Wbd0 := funcOutWidth bound
    (consBounds (termWidth m ((Fin.cases x ys : Fin (k + 1) → PV1Term false ctx) 0))
      (fun j => termWidth m ((Fin.cases x ys : Fin (k + 1) → PV1Term false ctx) j.succ)))
  let Wbd := funcOutWidth bound ws
  let KOut := Nat.max Wbd0 Wbd
  have hKOutSelf : KOut = Wbd := by
    change Nat.max (funcOutWidth bound (consBounds (termWidth m x) (fun j => termWidth m (ys j)))) Wbd = Wbd
    rw [hWbdEq]
    exact Nat.max_self _
  have hPYs : sumFinVec (fun j => (termCongrPoly (ys j)).eval M) ≤
      (sumPolyFin (fun j => termCongrPoly (ys j))).eval M :=
    sumFinVec_le_sumPolyFin _ _ M (fun _ => Nat.le_refl _)
  have hKYs : KYs ≤ (sumPolyFin (fun j => termBitPoly (ys j))).eval M :=
    sumFinVec_le_sumPolyFin _ _ M fun j => by
      have hm : (termWidth m (ys j)).max (termWidth m (ys j)) = termWidth m (ys j) :=
        Nat.max_self _
      change (termWidth m (ys j)).max (termWidth m (ys j)) ≤ (termBitPoly (ys j)).eval M
      rw [hm]
      exact Nat.le_trans (termWidth_le_poly m (ys j)) ((termBitPoly (ys j)).eval_mono hM)
  have hWxLe : termWidth m x ≤ (termBitPoly x).eval M :=
    Nat.le_trans (termWidth_le_poly m x) ((termBitPoly x).eval_mono hM)
  have hWbdLe : Wbd ≤ ((lenPoly bound).comp mArgsP).eval M :=
    Nat.le_trans (funcOutWidth_le_lenPoly bound ws)
      (Nat.le_trans ((lenPoly bound).eval_mono hMArgs) (PolyBound.le_eval_comp _ _ M))
  have hBdComp : (funcCongrPoly bound).eval MArgs ≤ ((funcCongrPoly bound).comp mArgsP).eval M :=
    PolyBound.le_eval_comp _ _ M
  let pArgsP := (termCongrPoly x).add (sumPolyFin (fun j => termCongrPoly (ys j)))
  let wXYP := (termBitPoly x).add (sumPolyFin (fun j => termBitPoly (ys j)))
  let wArgsP := wXYP.add ((lenPoly bound).comp mArgsP)
  let pBdP := (funcCongrPoly bound).comp mArgsP
  have hp0 := PolyBound.le_eval_add (termCongrPoly x) (sumPolyFin (fun j => termCongrPoly (ys j))) M
  have hw0 := PolyBound.le_eval_add (termBitPoly x) (sumPolyFin (fun j => termBitPoly (ys j))) M
  have hw1 := PolyBound.le_eval_add wXYP ((lenPoly bound).comp mArgsP) M
  have ha1 := PolyBound.le_eval_add pArgsP pBdP M
  have ha2 := PolyBound.le_eval_add (pArgsP.add pBdP) ((PolyBound.const 48).mul wArgsP) M
  have ha3 := PolyBound.le_eval_add ((pArgsP.add pBdP).add ((PolyBound.const 48).mul wArgsP))
    (PolyBound.const 1000) M
  have h48 : 48 * (termWidth m x + KYs + Wbd) ≤ 49 * wArgsP.eval M :=
    Nat.mul_le_mul (by omega) (by dsimp only [wArgsP, wXYP] at hw0 hw1 ⊢; omega)
  have hOutGe : ((termCongrPoly x).eval M + sumFinVec (fun j => (termCongrPoly (ys j)).eval M)) +
      (funcCongrPoly bound).eval MArgs + 48 * (termWidth m x + KYs + Wbd) + 1000 ≤
      (lrnBoundVTermPoly bound x ys).eval M := by
    simp only [lrnBoundVTermPoly]
    dsimp only [pArgsP, wXYP, wArgsP, pBdP, mArgsP] at hp0 hw0 hw1 ha1 ha2 ha3 h48 hBdComp ⊢
    simp only [PolyBound.eval_mul, PolyBound.eval_const] at ha2 ha3
    exact Nat.le_trans
      (Nat.add_le_add
        (Nat.le_trans
          (Nat.add_le_add
            (Nat.le_trans (Nat.add_le_add
              (Nat.le_trans (Nat.add_le_add (Nat.le_refl _) hPYs) hp0) hBdComp) ha1)
            h48)
          ha2)
        (Nat.le_of_ble_eq_true rfl))
      ha3
  let EX := bvEqList (circuitBitVec b rXL.wires) (circuitBitVec b rXV.wires)
  let EYs := famEqList b b rYsL.wires rYsV.wires
  let Γ1 := EX ++ Γ
  let Γ2 := EYs ++ Γ1
  have hConsMem : ∀ (i : Fin (k + 1)) (r : Nat),
      r < Nat.max (consBounds (termWidth m x) (fun j => termWidth m (ys j)) i) (ws i) →
      bvBitEq (circuitBitVec b (consWires curW restW i))
        (circuitBitVec b (rArgsV.wires i)) r ∈ Γ2 := by
    intro i r hr
    cases i using Fin.cases with
    | zero =>
        change bvBitEq (circuitBitVec b curW) (circuitBitVec b rXV.wires) r ∈ Γ2
        rw [hCurEq]
        exact List.mem_append_right _ (List.mem_append_left _ (mem_accumList_of_lt _ hr))
    | succ j =>
        change bvBitEq (circuitBitVec b (restW j)) (circuitBitVec b (rYsV.wires j)) r ∈ Γ2
        rw [hRestEq]
        exact List.mem_append_left _ (mem_famEqList b b rYsL.wires rYsV.wires j hr)
  let rBd0 := compileFunc cRaw bound (consWires curW restW) (consWires_lt hcur hrest)
  have eBd0 : rBd0.circuit.Extends cTot := eBdL
  let uBdCast : Fin Wbd → Nat := fun j => rBd0.wires ⟨j.val, huCast j⟩
  let dContCast : GStarBounded 0
      (bvEqList (circuitBitVec b rBd0.wires) (circuitBitVec b rOutV.wires) ++ Γ) Δ BCont :=
    dCont.castL (congrArg (fun l => l ++ Γ)
      (bvEqList_castWidth_left hWbdEq.symm b b rBd0.wires huCast rOutV.wires))
  let dLeaf := dContCast.weakenSubLPolyBase (Γ₂ := Γ2) (K := KOut) (Q := KOut * 7)
    (fun _ h => List.mem_append_right _ (List.mem_append_right _ h))
    (by simp only [Γ2, Γ1, List.length_append]; omega)
    (by simp only [Γ2, Γ1, qListSize_append]; omega)
    (Nat.le_of_eq (accumList_length _ _))
    (qListSize_accumList_le _ 7 _ (fun r _ => Nat.le_of_eq
      (qSize_bvBitEq (bitVecAtom_circuitBitVec b rBd0.wires)
        (bitVecAtom_circuitBitVec b rOutV.wires) r)))
  let dBd := (g0StarB_compileFunc_bvEq_congr bound (consWires curW restW) rArgsV.wires
    (consWires_lt hcur hrest) rArgsV.lt
    MArgs (by
      change maxBitBound (consBounds (termWidth m x) (fun i => termWidth m (ys i))) ≤ MArgs
      rw [hWsEq]; exact hMArgs) hMArgs eBd0 eOutV
    (BCont + polyCost (32 + KOut + KOut * 7) Γ2 Δ)
    (fun φ hφ => List.mem_append_right _ (List.mem_append_right _ (hDef φ hφ)))
    (fun φ hφ => List.mem_append_right _ (List.mem_append_right _ (hDef φ hφ)))
    hConsMem dLeaf).mono
    ((Nat.add_assoc BCont _ _).le.trans (Nat.add_le_add_left (polyCost_add_self Γ2 Δ) BCont))
  let d2 := g0StarB_seq_ctx (K₁ := KYs) (Q₁ := 7 * KYs)
    (Nat.le_of_eq (famEqList_length b b rYsL.wires rYsV.wires))
    (qListSize_famEqList_le b b rYsL.wires rYsV.wires)
    (fun B dB => g0StarB_compileTermFam_congr stepYs stepYs eArgsL eYsV
      (fun j => (termCongrPoly (ys j)).eval M) B
      (fun j c₁' c₂' ex₁ ex₂ {Γ'} B' hSub dB' =>
        g0StarB_compileTerm_sameEnv_congr (ys j) env hA M hM ex₁ ex₂ B'
          (fun φ hφ => hSub φ (List.mem_append_right _ (hDef φ hφ)))
          (fun φ hφ => hSub φ (List.mem_append_right _ (hDef φ hφ))) dB')
      dB)
    dBd
  let d1 := g0StarB_seq_bvEq
    (bitVecAtom_circuitBitVec b rXL.wires) (bitVecAtom_circuitBitVec b rXV.wires)
    (fun B dB => g0StarB_compileTerm_sameEnv_congr x env hA M hM eXL eXV B
      (fun φ hφ => hDef φ hφ) (fun φ hφ => hDef φ hφ) dB)
    d2
  exact d1.mono (Nat.add_le_add_left (polyCost_mono (by
    dsimp only [KOut] at hKOutSelf ⊢
    rw [hKOutSelf]
    exact lrnBoundVTerm_arith _ _ _ _ _ Wbd _ hOutGe) Γ Δ) BCont)

/-- Polynomial `polyCost` envelope for `g0StarB_lrnRaw_eq_uTerm`. -/
def lrnRawUTermPoly (par : Bool) {ctx k : Nat} (base : PV1Func false k)
    (step0 step1 : PV1Func false (k + 2)) (bound : PV1Func false (k + 1))
    (x : PV1Term false ctx) (ys : Fin k → PV1Term false ctx) : PolyBound :=
  let stepFn := if par then step1 else step0
  let mArgs := (termBitPoly x).max (maxPolyFin (fun j => termBitPoly (ys j)))
  let lOut := (lenPoly base).max (lenPoly bound)
  let lIn := PolyBound.id.max lOut
  let lInM := lIn.comp mArgs
  let lRaw := (((lenPoly step0).max (lenPoly step1)).comp lInM).add (PolyBound.const 2)
  let pArgs := ((termCongrPoly x).add (lrnPrevHalfPoly base step0 step1 bound x ys)).add
    (sumPolyFin (fun j => termCongrPoly (ys j)))
  let wArgs := (((termBitPoly x).add (lOut.comp mArgs)).add
    (sumPolyFin (fun j => termBitPoly (ys j)))).add lRaw
  let pStep := (funcCongrPoly stepFn).comp lInM
  ((((extractParPoly x).add pArgs).add pStep).add
    ((PolyBound.const 20000).mul wArgs)).add (PolyBound.const 100000)

/-- Pure `Nat` budget helper for `g0StarB_lrnRaw_eq_uTerm` (zero circuits in scope). -/
theorem lrnRawUTerm_arith (PPar Px PPrev PYs PStep Wx WO WY WR WRaw WsFnL WsFnU KOut Out : Nat)
    (h1 : WRaw ≤ WR) (h2 : WsFnL ≤ WRaw) (h3 : WsFnU ≤ WR) (h4 : KOut ≤ WR)
    (hOut : PPar + (Px + PPrev + PYs) + PStep + 20000 * (Wx + WO + WY + WR) + 100000 ≤ Out) :
    PPar + (Px + (PPrev + ((PYs + 8 * WY) +
        ((32 + KOut + KOut * 7) +
          (((WRaw + 1) * 10500 + 10500) + PStep +
            KOut * 4320 + 16 * Nat.max WRaw WsFnL +
            16 * Nat.max WsFnL WsFnU + 4500)) +
        WY + 7 * WY) + 8 * WO) + 8 * Nat.max Wx Wx) + 2 + 6 ≤ Out := by
  have hmA : Nat.max WRaw WsFnL = WRaw := Nat.max_eq_left h2
  have hmB : Nat.max WsFnL WsFnU ≤ WR := Nat.max_le.mpr ⟨Nat.le_trans h2 h1, h3⟩
  have hmC : Nat.max Wx Wx = Wx := Nat.max_self Wx
  rw [hmA, hmC]
  have hRe :
      PPar + (Px + (PPrev + ((PYs + 8 * WY) +
        ((32 + KOut + KOut * 7) +
          (((WRaw + 1) * 10500 + 10500) + PStep +
            KOut * 4320 + 16 * WRaw + 16 * Nat.max WsFnL WsFnU + 4500)) +
        WY + 7 * WY) + 8 * WO) + 8 * Wx) + 2 + 6 =
      (PPar + (Px + PPrev + PYs) + PStep) +
        ((8 * Wx + 8 * WO + (8 * WY + WY + 7 * WY)) +
          (WRaw * 10500 + KOut * 4320 + (KOut + KOut * 7) + 16 * WRaw +
            16 * Nat.max WsFnL WsFnU)) +
        (32 + (1 * 10500 + 10500) + 4500 + 2 + 6) := by
    rw [Nat.add_mul WRaw 1 10500]
    ac_rfl
  rw [hRe]
  have hW3 : 8 * Wx + 8 * WO + (8 * WY + WY + 7 * WY) ≤ 20000 * (Wx + WO + WY) := by
    have hL : 8 * Wx + 8 * WO + (8 * WY + WY + 7 * WY) = 8 * Wx + 8 * WO + 16 * WY := by
      clear hOut hRe hmA hmB hmC h1 h2 h3 h4; omega
    have hLe : 8 * Wx + 8 * WO + 16 * WY ≤ 16 * (Wx + WO + WY) := by
      clear hOut hRe hmA hmB hmC h1 h2 h3 h4 hL; omega
    rw [hL]
    exact Nat.le_trans hLe (Nat.mul_le_mul_right _ (Nat.le_of_ble_eq_true rfl))
  have hWR : WRaw * 10500 + KOut * 4320 + (KOut + KOut * 7) + 16 * WRaw +
      16 * Nat.max WsFnL WsFnU ≤ 20000 * WR := by
    have hk : KOut + KOut * 7 = KOut * 8 := by
      clear hOut hRe hmA hmB hmC h1 h2 h3 h4 hW3; omega
    rw [hk, Nat.mul_comm 16 WRaw, Nat.mul_comm 16 (Nat.max WsFnL WsFnU)]
    have hs1 : WRaw * 10500 + KOut * 4320 + KOut * 8 + WRaw * 16 +
        Nat.max WsFnL WsFnU * 16 ≤
        WR * 10500 + WR * 4320 + WR * 8 + WR * 16 + WR * 16 :=
      Nat.add_le_add
        (Nat.add_le_add
          (Nat.add_le_add
            (Nat.add_le_add (Nat.mul_le_mul_right _ h1) (Nat.mul_le_mul_right _ h4))
            (Nat.mul_le_mul_right _ h4))
          (Nat.mul_le_mul_right _ h1))
        (Nat.mul_le_mul_right _ hmB)
    have hs2 : WR * 10500 + WR * 4320 + WR * 8 + WR * 16 + WR * 16 =
        WR * (10500 + 4320 + 8 + 16 + 16) := by simp only [← Nat.mul_add]
    rw [hs2, Nat.mul_comm WR] at hs1
    exact Nat.le_trans hs1 (Nat.mul_le_mul_right WR (Nat.le_of_ble_eq_true rfl))
  have hMid : (8 * Wx + 8 * WO + (8 * WY + WY + 7 * WY)) +
      (WRaw * 10500 + KOut * 4320 + (KOut + KOut * 7) + 16 * WRaw +
        16 * Nat.max WsFnL WsFnU) ≤ 20000 * (Wx + WO + WY + WR) := by
    rw [Nat.mul_add 20000 (Wx + WO + WY) WR]
    exact Nat.add_le_add hW3 hWR
  have hC : 32 + (1 * 10500 + 10500) + 4500 + 2 + 6 ≤ 100000 := Nat.le_of_ble_eq_true rfl
  exact Nat.le_trans
    (Nat.add_le_add (Nat.add_le_add (Nat.le_refl _) hMid) hC) hOut

/-- Bitwise agreement in `G_0^*` between `rRaw` inside `compileLRNStep` at `s = 0` and
`compileTerm cU m env (.app stepFn (Fin.cases x (Fin.cases tHalf ys)))`. -/
def g0StarB_lrnRaw_eq_uTerm (par : Bool) {ctx k d' : Nat} {cU cTot : QCircuit}
    {m : Fin ctx → Nat} (env : ∀ i : Fin ctx, BitVecQ (m i)) (hA : ∀ i, BitVecAtom (env i))
    (M : Nat) (hM : maxBitBound m ≤ M)
    (base : PV1Func false k) (step0 step1 : PV1Func false (k + 2))
    (bound : PV1Func false (k + 1)) (x : PV1Term false ctx) (ys : Fin k → PV1Term false ctx)
    (hWx : termWidth m x = d' + 1) (hdPrevL : d' ≤ termWidth m (Fin.cases x ys 0))
    (h0Lt : 0 < termWidth m (Fin.cases x ys 0))
    (eL : (compileTerm QCircuit.empty m env
      (.app (.lrn base step0 step1 bound) (Fin.cases x ys))).circuit.Extends cTot)
    (eUR : (compileTerm cU m env
      (.app (if par then step1 else step0)
        (Fin.cases x (Fin.cases
          (.app (.lrn base step0 step1 bound) (Fin.cases (halfTerm x) ys)) ys)))).circuit.Extends
      cTot)
    {bP bR : Nat} {Γ Δ : List QForm} (BCont : Nat)
    (hDefP : ∀ φ ∈ circuitDefList (compileEqCircuit m env x (s0Term (halfTerm x))).1 bP, φ ∈ Γ)
    (hDefR : ∀ φ ∈ circuitDefList cTot bR, φ ∈ Γ)
    (hLitP : (if par then .neg (.fvar (bP + (compileEqCircuit m env x (s0Term (halfTerm x))).2))
      else .fvar (bP + (compileEqCircuit m env x (s0Term (halfTerm x))).2)) ∈ Γ) :
    let stepArgsL := fun (i : Fin (k + 1)) (c' : QCircuit) => compileTerm c' m env (Fin.cases x ys i)
    let rArgsL := compileTermFam QCircuit.empty stepArgsL
    let wsL : Fin (k + 1) → Nat := fun i => termWidth m (Fin.cases x ys i)
    let WbaL := funcOutWidth base (fun i => wsL i.succ)
    let WbdL := funcOutWidth bound wsL
    let WoutL := Nat.max WbaL WbdL
    let rBaseL := compileFuncCore base rArgsL.circuit (fun i => rArgsL.wires i.succ)
      (fun i => rArgsL.lt i.succ)
    let h1L := rArgsL.circuit.size_le_of_extends (rArgsL.circuit.extends_of_logicExtends rBaseL.ext)
    let rZL := addConstFalse rBaseL.circuit
    let h2L := rBaseL.circuit.size_le_of_extends (rBaseL.circuit.extends_of_logicExtends rZL.ext)
    let eZL := rArgsL.circuit.logicExtends_trans rBaseL.ext rZL.ext
    let basePadL := padWireVec WoutL rBaseL.wires rZL.wire
    let hBasePadL := padWireVec_lt WoutL (fun j => Nat.lt_of_lt_of_le (rBaseL.lt j) h2L) rZL.lt
    let hxZL : ∀ j, rArgsL.wires 0 j < rZL.circuit.size :=
      fun j => Nat.lt_of_lt_of_le (rArgsL.lt 0 j) (Nat.le_trans h1L h2L)
    let step0FnL := fun (c' : QCircuit) (curW : Fin (wsL 0) → Nat) (prevW : Fin WoutL → Nat)
        (he : rZL.circuit.LogicExtends c') (hc : ∀ j, curW j < c'.size)
        (hp : ∀ j, prevW j < c'.size) =>
      let hSz := rArgsL.circuit.size_le_of_extends
        (rArgsL.circuit.extends_of_logicExtends (rArgsL.circuit.logicExtends_trans eZL he))
      compileFuncCore step0 c' (consWires curW (consWires prevW (fun i => rArgsL.wires i.succ)))
        (consWires_lt hc (consWires_lt hp (fun i j => Nat.lt_of_lt_of_le (rArgsL.lt i.succ j) hSz)))
    let step1FnL := fun (c' : QCircuit) (curW : Fin (wsL 0) → Nat) (prevW : Fin WoutL → Nat)
        (he : rZL.circuit.LogicExtends c') (hc : ∀ j, curW j < c'.size)
        (hp : ∀ j, prevW j < c'.size) =>
      let hSz := rArgsL.circuit.size_le_of_extends
        (rArgsL.circuit.extends_of_logicExtends (rArgsL.circuit.logicExtends_trans eZL he))
      compileFuncCore step1 c' (consWires curW (consWires prevW (fun i => rArgsL.wires i.succ)))
        (consWires_lt hc (consWires_lt hp (fun i j => Nat.lt_of_lt_of_le (rArgsL.lt i.succ j) hSz)))
    let boundFnL := fun (c' : QCircuit) (curW : Fin (wsL 0) → Nat)
        (he : rZL.circuit.LogicExtends c') (hc : ∀ j, curW j < c'.size) =>
      let hSz := rArgsL.circuit.size_le_of_extends
        (rArgsL.circuit.extends_of_logicExtends (rArgsL.circuit.logicExtends_trans eZL he))
      let rB := compileFuncCore bound c' (consWires curW (fun i => rArgsL.wires i.succ))
        (consWires_lt hc (fun i j => Nat.lt_of_lt_of_le (rArgsL.lt i.succ j) hSz))
      (⟨rB.circuit, fun j => rB.wires ⟨j.val, by
          have hEq : consBounds (wsL 0) (fun i => wsL i.succ) = wsL := by
            funext i; cases i using Fin.cases <;> rfl
          rw [hEq]; exact j.isLt⟩,
        rB.ext, fun j => rB.lt _⟩ : CWireVec c' WbdL)
    let rPrevL := compileLRNLoop rZL.circuit (rArgsL.wires 0) rZL.wire hxZL rZL.lt
      step0FnL step1FnL boundFnL (Nat.le_max_right WbaL WbdL) basePadL hBasePadL d' hdPrevL
    let h1S := rZL.circuit.size_le_of_extends (rZL.circuit.extends_of_logicExtends rPrevL.ext)
    let curW : Fin (wsL 0) → Nat := shiftRightWires 0 (rArgsL.wires 0) rZL.wire
    let hcur1 : ∀ j, curW j < rPrevL.circuit.size :=
      fun j => Nat.lt_of_lt_of_le (shiftRightWires_lt 0 hxZL rZL.lt j) h1S
    let rZero := addIsZero rPrevL.circuit curW hcur1
    let h2S := rPrevL.circuit.size_le_of_extends (rPrevL.circuit.extends_of_logicExtends rZero.ext)
    let eZS := rZL.circuit.logicExtends_trans rPrevL.ext rZero.ext
    let rS0 := step0FnL rZero.circuit curW rPrevL.wires eZS
      (fun j => Nat.lt_of_lt_of_le (hcur1 j) h2S) (fun j => Nat.lt_of_lt_of_le (rPrevL.lt j) h2S)
    let h3S := rZero.circuit.size_le_of_extends (rZero.circuit.extends_of_logicExtends rS0.ext)
    let eS0S := rZL.circuit.logicExtends_trans eZS rS0.ext
    let rS1 := step1FnL rS0.circuit curW rPrevL.wires eS0S
      (fun j => Nat.lt_of_lt_of_le (hcur1 j) (Nat.le_trans h2S h3S))
      (fun j => Nat.lt_of_lt_of_le (rPrevL.lt j) (Nat.le_trans h2S h3S))
    let h4S := rS0.circuit.size_le_of_extends (rS0.circuit.extends_of_logicExtends rS1.ext)
    let curBit0 := rArgsL.wires 0 ⟨0, h0Lt⟩
    let hBit0 : curBit0 < rS1.circuit.size :=
      Nat.lt_of_lt_of_le (hxZL ⟨0, h0Lt⟩)
        (Nat.le_trans h1S (Nat.le_trans h2S (Nat.le_trans h3S h4S)))
    let Ws0L := funcOutWidth step0 (consBounds (wsL 0) (consBounds WoutL (fun i => wsL i.succ)))
    let Ws1L := funcOutWidth step1 (consBounds (wsL 0) (consBounds WoutL (fun i => wsL i.succ)))
    let rRaw := addBvIte rS1.circuit (Nat.max Ws0L Ws1L) curBit0 rS1.wires rS0.wires hBit0
      rS1.lt (fun j => Nat.lt_of_lt_of_le (rS0.lt j) h4S)
    GStarBounded 0
      (bvEqList (circuitBitVec bR rRaw.wires)
        (circuitBitVec bR (compileTerm cU m env
          (.app (if par then step1 else step0)
            (Fin.cases x (Fin.cases
              (.app (.lrn base step0 step1 bound) (Fin.cases (halfTerm x) ys)) ys)))).wires) ++ Γ)
      Δ BCont →
    GStarBounded 0 Γ Δ
      (BCont + polyCost ((lrnRawUTermPoly par base step0 step1 bound x ys).eval M) Γ Δ) := by
  intro stepArgsL rArgsL wsL WbaL WbdL WoutL rBaseL h1L rZL h2L eZL basePadL hBasePadL hxZL
    step0FnL step1FnL boundFnL rPrevL h1S curW hcur1 rZero h2S eZS rS0 h3S eS0S rS1 h4S
    curBit0 hBit0 Ws0L Ws1L rRaw dCont
  let stepFn := if par then step1 else step0
  let tHalf := PV1Term.app (.lrn base step0 step1 bound) (Fin.cases (halfTerm x) ys)
  let uTerm := PV1Term.app stepFn (Fin.cases x (Fin.cases tHalf ys))
  have hLast := compileLRNLoop_last_eq rZL.circuit (rArgsL.wires 0) rZL.wire hxZL rZL.lt
    step0FnL step1FnL boundFnL (Nat.le_max_right WbaL WbdL) basePadL hBasePadL d' hWx hdPrevL h0Lt
  let rStepL := compileLRNStep rZL.circuit (rArgsL.wires 0) rZL.wire hxZL rZL.lt
    step0FnL step1FnL boundFnL rPrevL 0 h0Lt
  have eStepL : rStepL.circuit.Extends cTot := by
    have eEnd : (compileLRNLoop rZL.circuit (rArgsL.wires 0) rZL.wire hxZL rZL.lt
        step0FnL step1FnL boundFnL (Nat.le_max_right WbaL WbdL) basePadL hBasePadL
        (wsL 0) (Nat.le_refl _)).circuit.Extends cTot := eL
    rw [hLast] at eEnd
    exact eEnd
  let eS1S := rZL.circuit.logicExtends_trans eS0S rS1.ext
  let h5S := rS1.circuit.size_le_of_extends (rS1.circuit.extends_of_logicExtends rRaw.ext)
  let eRawS := rZL.circuit.logicExtends_trans eS1S rRaw.ext
  let rBd := boundFnL rRaw.circuit curW eRawS
    (fun j => Nat.lt_of_lt_of_le (hcur1 j) (Nat.le_trans h2S (Nat.le_trans h3S (Nat.le_trans h4S h5S))))
  let h6S := rRaw.circuit.size_le_of_extends (rRaw.circuit.extends_of_logicExtends rBd.ext)
  let rMin := addBvMin rBd.circuit WoutL rRaw.wires rBd.wires
    (fun j => Nat.lt_of_lt_of_le (rRaw.lt j) h6S) rBd.lt
  let h7S := rBd.circuit.size_le_of_extends (rBd.circuit.extends_of_logicExtends rMin.ext)
  let rNext := addBvIte rMin.circuit WoutL rZero.wire rPrevL.wires rMin.wires
    (Nat.lt_of_lt_of_le rZero.lt
      (Nat.le_trans h3S (Nat.le_trans h4S (Nat.le_trans h5S (Nat.le_trans h6S h7S)))))
    (fun j => Nat.lt_of_lt_of_le (rPrevL.lt j)
      (Nat.le_trans h2S (Nat.le_trans h3S (Nat.le_trans h4S (Nat.le_trans h5S (Nat.le_trans h6S h7S))))))
    rMin.lt
  have eNext : rNext.circuit.Extends cTot := eStepL
  have eMin : rMin.circuit.Extends cTot :=
    rMin.circuit.extends_trans (rMin.circuit.extends_of_logicExtends rNext.ext) eNext
  have eBd : rBd.circuit.Extends cTot :=
    rBd.circuit.extends_trans (rBd.circuit.extends_of_logicExtends rMin.ext) eMin
  have eRaw : rRaw.circuit.Extends cTot :=
    rRaw.circuit.extends_trans (rRaw.circuit.extends_of_logicExtends rBd.ext) eBd
  have eS1 : rS1.circuit.Extends cTot :=
    rS1.circuit.extends_trans (rS1.circuit.extends_of_logicExtends rRaw.ext) eRaw
  have eS0 : rS0.circuit.Extends cTot :=
    rS0.circuit.extends_trans (rS0.circuit.extends_of_logicExtends rS1.ext) eS1
  have eArgsL : rArgsL.circuit.Extends cTot :=
    rArgsL.circuit.extends_trans (rArgsL.circuit.extends_of_logicExtends eZL)
      (rZL.circuit.extends_trans (rZL.circuit.extends_of_logicExtends rPrevL.ext)
        (rPrevL.circuit.extends_trans (rPrevL.circuit.extends_of_logicExtends rZero.ext)
          (rZero.circuit.extends_trans (rZero.circuit.extends_of_logicExtends rS0.ext) eS0)))
  let stepYs := fun (j : Fin k) (c' : QCircuit) => compileTerm c' m env (ys j)
  let rXL := compileTerm QCircuit.empty m env x
  let rYsL := compileTermFam rXL.circuit stepYs
  have eXL : rXL.circuit.Extends cTot := rXL.circuit.extends_trans rYsL.ext eArgsL
  have hCurEq : curW = rXL.wires := by
    dsimp only [curW]
    rw [shiftRightWires_zero]
    rfl
  let stepArgsU := fun (i : Fin (k + 2)) (c' : QCircuit) =>
    compileTerm c' m env (Fin.cases x (Fin.cases tHalf ys) i)
  let rArgsU := compileTermFam cU stepArgsU
  let rOutU := compileFuncCore stepFn rArgsU.circuit rArgsU.wires rArgsU.lt
  have eOutU : rOutU.circuit.Extends cTot := eUR
  have eArgsU : rArgsU.circuit.Extends cTot :=
    rArgsU.circuit.extends_trans (rArgsU.circuit.extends_of_logicExtends rOutU.ext) eOutU
  let rXU := compileTerm cU m env x
  let rTHU := compileTerm rXU.circuit m env tHalf
  let rYsU := compileTermFam rTHU.circuit stepYs
  have eTHU : rTHU.circuit.Extends cTot := rTHU.circuit.extends_trans rYsU.ext eArgsU
  have eXU : rXU.circuit.Extends cTot := rXU.circuit.extends_trans rTHU.ext eTHU
  let mArgsP := (termBitPoly x).max (maxPolyFin (fun j => termBitPoly (ys j)))
  let MArgs := mArgsP.eval M
  have hMx : termWidth m x ≤ MArgs :=
    Nat.le_trans (termWidth_le_poly m x)
      (Nat.le_trans ((termBitPoly x).eval_mono hM) (PolyBound.le_eval_max_left _ _ M))
  have hMYs : maxBitBound (fun j => termWidth m (ys j)) ≤ MArgs :=
    maxBitBound_le fun j =>
      Nat.le_trans (termWidth_le_poly m (ys j))
        (Nat.le_trans ((termBitPoly (ys j)).eval_mono hM)
          (Nat.le_trans (le_eval_maxPolyFin (fun r => termBitPoly (ys r)) j M)
            (PolyBound.le_eval_max_right _ _ M)))
  have hML : maxBitBound wsL ≤ MArgs :=
    maxBitBound_le fun i => by
      cases i using Fin.cases with
      | zero => exact hMx
      | succ j => exact Nat.le_trans (le_maxBitBound (fun r => termWidth m (ys r)) j) hMYs
  let lOut := (lenPoly base).max (lenPoly bound)
  let lIn := PolyBound.id.max lOut
  let MStep := lIn.eval MArgs
  have hWbaLLe : WbaL ≤ lOut.eval MArgs :=
    Nat.le_trans (funcOutWidth_le_lenPoly base _)
      (Nat.le_trans ((lenPoly base).eval_mono hMYs) (PolyBound.le_eval_max_left _ _ MArgs))
  have hWbdLLe : WbdL ≤ lOut.eval MArgs :=
    Nat.le_trans (funcOutWidth_le_lenPoly bound _)
      (Nat.le_trans ((lenPoly bound).eval_mono hML) (PolyBound.le_eval_max_right _ _ MArgs))
  have hWoutLLe : WoutL ≤ lOut.eval MArgs := Nat.max_le.mpr ⟨hWbaLLe, hWbdLLe⟩
  let wsH : Fin (k + 1) → Nat := fun i => termWidth m (Fin.cases (halfTerm x) ys i)
  have hMH : maxBitBound wsH ≤ MArgs :=
    maxBitBound_le fun i => by
      cases i using Fin.cases with
      | zero => exact hMx
      | succ j => exact Nat.le_trans (le_maxBitBound (fun r => termWidth m (ys r)) j) hMYs
  have hWbdHLe : funcOutWidth bound wsH ≤ lOut.eval MArgs :=
    Nat.le_trans (funcOutWidth_le_lenPoly bound _)
      (Nat.le_trans ((lenPoly bound).eval_mono hMH) (PolyBound.le_eval_max_right _ _ MArgs))
  have hTHLe : termWidth m tHalf ≤ lOut.eval MArgs := Nat.max_le.mpr ⟨hWbaLLe, hWbdHLe⟩
  have hMArgsLeStep : MArgs ≤ MStep := by
    have hIdL : MArgs + 1 ≤ MStep := by
      rw [← PolyBound.eval_id MArgs]
      exact PolyBound.le_eval_max_left PolyBound.id lOut MArgs
    omega
  have hOutLeStep : lOut.eval MArgs ≤ MStep := PolyBound.le_eval_max_right PolyBound.id lOut MArgs
  have hMStepL : maxBitBound (consBounds (wsL 0) (consBounds WoutL (fun i => wsL i.succ))) ≤ MStep := by
    rw [maxBitBound_consBounds, maxBitBound_consBounds]
    exact Nat.max_le.mpr ⟨Nat.le_trans hMx hMArgsLeStep,
      Nat.max_le.mpr ⟨Nat.le_trans hWoutLLe hOutLeStep, Nat.le_trans hMYs hMArgsLeStep⟩⟩
  let wsU : Fin (k + 2) → Nat := fun i => termWidth m (Fin.cases x (Fin.cases tHalf ys) i)
  have hWsU : wsU = consBounds (termWidth m x)
      (consBounds (termWidth m tHalf) (fun j => termWidth m (ys j))) := by
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ i1 =>
        cases i1 using Fin.cases with
        | zero => rfl
        | succ _ => rfl
  have hMStepU : maxBitBound wsU ≤ MStep := by
    rw [hWsU, maxBitBound_consBounds, maxBitBound_consBounds]
    exact Nat.max_le.mpr ⟨Nat.le_trans hMx hMArgsLeStep,
      Nat.max_le.mpr ⟨Nat.le_trans hTHLe hOutLeStep, Nat.le_trans hMYs hMArgsLeStep⟩⟩
  let lit0 := if par then QForm.fvar (bR + curBit0) else QForm.neg (.fvar (bR + curBit0))
  let Γ0 := lit0 :: Γ
  let EX := bvEqList (circuitBitVec bR rXL.wires) (circuitBitVec bR rXU.wires)
  let EPrev := bvEqList (circuitBitVec bR rPrevL.wires) (circuitBitVec bR rTHU.wires)
  let EYs := famEqList bR bR rYsL.wires rYsU.wires
  let Γ1 := EX ++ Γ0
  let Γ2 := EPrev ++ Γ1
  let Γ3 := EYs ++ Γ2
  let WRaw := Nat.max Ws0L Ws1L
  let WsFnU := funcOutWidth stepFn wsU
  have hConsEq : ∀ (i : Fin (k + 2)) (r : Nat),
      r < Nat.max (consBounds (wsL 0) (consBounds WoutL (fun j => wsL j.succ)) i) (wsU i) →
      bvBitEq
        (circuitBitVec bR (consWires curW (consWires rPrevL.wires (fun j => rArgsL.wires j.succ)) i))
        (circuitBitVec bR (rArgsU.wires i)) r ∈ Γ3 := by
    intro i r hr
    cases i using Fin.cases with
    | zero =>
        change bvBitEq (circuitBitVec bR curW) (circuitBitVec bR rXU.wires) r ∈ Γ3
        rw [hCurEq]
        exact List.mem_append_right _ (List.mem_append_right _
          (List.mem_append_left _ (mem_accumList_of_lt _ hr)))
    | succ i1 =>
        cases i1 using Fin.cases with
        | zero =>
            exact List.mem_append_right _
              (List.mem_append_left _ (mem_accumList_of_lt _ hr))
        | succ j =>
            exact List.mem_append_left _ (mem_famEqList bR bR rYsL.wires rYsU.wires j hr)
  let KOut := Nat.max WRaw WsFnU
  let dLeaf := dCont.weakenSubLPolyBase (Γ₂ := Γ3) (K := KOut) (Q := KOut * 7)
    (fun _ h => List.mem_append_right _ (List.mem_append_right _
      (List.mem_append_right _ (List.mem_cons_of_mem _ h))))
    (by simp only [Γ3, Γ2, Γ1, Γ0, List.length_append, List.length_cons]; omega)
    (by simp only [Γ3, Γ2, Γ1, Γ0, qListSize_append, qListSize]; omega)
    (Nat.le_of_eq (accumList_length _ _))
    (qListSize_accumList_le _ 7 _ (fun r _ => Nat.le_of_eq
      (qSize_bvBitEq (bitVecAtom_circuitBitVec bR _) (bitVecAtom_circuitBitVec bR _) r)))
  have hDef3 : ∀ φ ∈ circuitDefList cTot bR, φ ∈ Γ3 :=
    fun φ hφ => List.mem_append_right _ (List.mem_append_right _
      (List.mem_append_right _ (List.mem_cons_of_mem _ (hDefR φ hφ))))
  have hLit3 : lit0 ∈ Γ3 :=
    List.mem_append_right _ (List.mem_append_right _
      (List.mem_append_right _ List.mem_cons_self))
  let WsFnL := funcOutWidth stepFn (consBounds (wsL 0) (consBounds WoutL (fun j => wsL j.succ)))
  have hWsFnLLe : WsFnL ≤ WRaw := by
    dsimp only [WsFnL, stepFn, WRaw, Ws0L, Ws1L]
    cases par
    · exact Nat.le_max_left _ _
    · exact Nat.le_max_right _ _
  let dBranch : GStarBounded 0 Γ3 Δ
      (BCont + polyCost ((32 + KOut + KOut * 7) +
        (((WRaw + 1) * 10500 + 10500) + (funcCongrPoly stepFn).eval MStep +
          KOut * 4320 + 16 * Nat.max WRaw WsFnL +
          16 * Nat.max WsFnL WsFnU + 4500)) Γ3 Δ) := by
    cases par with
    | false =>
        dsimp only [stepFn, lit0, WsFnL, WsFnU, uTerm] at hLit3 dLeaf ⊢
        simp only [Bool.false_eq_true, ↓reduceIte] at hLit3 dLeaf ⊢
        exact (g0StarB_chain_bvEq
          (bitVecAtom_circuitBitVec bR rRaw.wires)
          (bitVecAtom_circuitBitVec bR rS0.wires)
          (bitVecAtom_circuitBitVec bR rOutU.wires)
          (fun {_} B1 hSub1 dB1 =>
            g0StarB_addBvIte_false (Nat.le_max_left Ws0L Ws1L) eRaw B1
              (fun φ hφ => hSub1 φ (hDef3 φ hφ)) (hSub1 _ hLit3) dB1)
          (fun {_} B2 hSub2 dB2 =>
            g0StarB_compileFunc_bvEq_congr step0
              (consWires curW (consWires rPrevL.wires (fun j => rArgsL.wires j.succ)))
              rArgsU.wires _ rArgsU.lt MStep hMStepL hMStepU eS0 eOutU B2
              (fun φ hφ => hSub2 φ (hDef3 φ hφ)) (fun φ hφ => hSub2 φ (hDef3 φ hφ))
              (fun i r hr => hSub2 _ (hConsEq i r hr)) dB2)
          dLeaf).mono
          ((Nat.add_assoc BCont _ _).le.trans (Nat.add_le_add_left (polyCost_add_self Γ3 Δ) BCont))
    | true =>
        dsimp only [stepFn, lit0, WsFnL, WsFnU, uTerm] at hLit3 dLeaf ⊢
        simp only [↓reduceIte] at hLit3 dLeaf ⊢
        exact (g0StarB_chain_bvEq
          (bitVecAtom_circuitBitVec bR rRaw.wires)
          (bitVecAtom_circuitBitVec bR rS1.wires)
          (bitVecAtom_circuitBitVec bR rOutU.wires)
          (fun {_} B1 hSub1 dB1 =>
            g0StarB_addBvIte_true (Nat.le_max_right Ws0L Ws1L) eRaw B1
              (fun φ hφ => hSub1 φ (hDef3 φ hφ)) (hSub1 _ hLit3) dB1)
          (fun {_} B2 hSub2 dB2 =>
            g0StarB_compileFunc_bvEq_congr step1
              (consWires curW (consWires rPrevL.wires (fun j => rArgsL.wires j.succ)))
              rArgsU.wires _ rArgsU.lt MStep hMStepL hMStepU eS1 eOutU B2
              (fun φ hφ => hSub2 φ (hDef3 φ hφ)) (fun φ hφ => hSub2 φ (hDef3 φ hφ))
              (fun i r hr => hSub2 _ (hConsEq i r hr)) dB2)
          dLeaf).mono
          ((Nat.add_assoc BCont _ _).le.trans (Nat.add_le_add_left (polyCost_add_self Γ3 Δ) BCont))
  let KYs := sumFinVec (fun j => Nat.max (termWidth m (ys j)) (termWidth m (ys j)))
  let d3 := g0StarB_seq_ctx (K₁ := KYs) (Q₁ := 7 * KYs)
    (Nat.le_of_eq (famEqList_length bR bR rYsL.wires rYsU.wires))
    (qListSize_famEqList_le bR bR rYsL.wires rYsU.wires)
    (fun B dB => g0StarB_compileTermFam_congr stepYs stepYs eArgsL eArgsU
      (fun j => (termCongrPoly (ys j)).eval M) B
      (fun j c₁' c₂' ex₁ ex₂ {Γ'} B' hSub dB' =>
        g0StarB_compileTerm_sameEnv_congr (ys j) env hA M hM ex₁ ex₂ B'
          (fun φ hφ => hSub φ (List.mem_append_right _ (List.mem_append_right _
            (List.mem_cons_of_mem _ (hDefR φ hφ)))))
          (fun φ hφ => hSub φ (List.mem_append_right _ (List.mem_append_right _
            (List.mem_cons_of_mem _ (hDefR φ hφ))))) dB')
      dB)
    dBranch
  let d2 := g0StarB_seq_bvEq
    (bitVecAtom_circuitBitVec bR rPrevL.wires) (bitVecAtom_circuitBitVec bR rTHU.wires)
    (fun B dB => g0StarB_lrnPrev_eq_halfTerm env hA M hM base step0 step1 bound x ys
      hWx hdPrevL eL eTHU B
      (fun φ hφ => List.mem_append_right _ (List.mem_cons_of_mem _ (hDefR φ hφ))) dB)
    d3
  let d1 := g0StarB_seq_bvEq
    (bitVecAtom_circuitBitVec bR rXL.wires) (bitVecAtom_circuitBitVec bR rXU.wires)
    (fun B dB => g0StarB_compileTerm_sameEnv_congr x env hA M hM eXL eXU B
      (fun φ hφ => List.mem_cons_of_mem _ (hDefR φ hφ))
      (fun φ hφ => List.mem_cons_of_mem _ (hDefR φ hφ)) dB)
    d2
  let dPar := g0StarB_extract_par_lsb par env hA M hM x hWx h0Lt eXL hDefP hDefR hLitP (Δ := Δ)
  have hLitQF : IsQFree lit0 = true := by dsimp only [lit0]; cases par <;> rfl
  have hLitSz : qSize lit0 ≤ 2 := by
    dsimp only [lit0]
    cases par
    · exact Nat.le_refl 2
    · exact Nat.le_succ 1
  let dAll := g0StarB_cut_single_cont lit0 2 hLitQF hLitSz dPar d1
  -- Bound the polynomial budget:
  let lInM := lIn.comp mArgsP
  let lRawP := (((lenPoly step0).max (lenPoly step1)).comp lInM).add (PolyBound.const 2)
  have hMStepLe : MStep ≤ lInM.eval M := PolyBound.le_eval_comp lIn mArgsP M
  have hWs0Le : Ws0L ≤ (((lenPoly step0).max (lenPoly step1)).comp lInM).eval M :=
    Nat.le_trans (funcOutWidth_le_lenPoly step0 _)
      (Nat.le_trans ((lenPoly step0).eval_mono (Nat.le_trans hMStepL hMStepLe))
        (Nat.le_trans (PolyBound.le_eval_max_left _ _ _) (PolyBound.le_eval_comp _ _ M)))
  have hWs1Le : Ws1L ≤ (((lenPoly step0).max (lenPoly step1)).comp lInM).eval M :=
    Nat.le_trans (funcOutWidth_le_lenPoly step1 _)
      (Nat.le_trans ((lenPoly step1).eval_mono (Nat.le_trans hMStepL hMStepLe))
        (Nat.le_trans (PolyBound.le_eval_max_right _ _ _) (PolyBound.le_eval_comp _ _ M)))
  have hWRawLe : WRaw ≤ lRawP.eval M :=
    Nat.le_trans (Nat.max_le.mpr ⟨hWs0Le, hWs1Le⟩)
      (Nat.le_trans (Nat.le_add_right _ (PolyBound.const 2 |>.eval M))
        (PolyBound.le_eval_add (((lenPoly step0).max (lenPoly step1)).comp lInM)
          (PolyBound.const 2) M))
  have hWsFnULe : WsFnU ≤ lRawP.eval M := by
    have h0 : WsFnU ≤ (((lenPoly step0).max (lenPoly step1)).comp lInM).eval M := by
      dsimp only [WsFnU, stepFn]
      cases par
      · exact Nat.le_trans (funcOutWidth_le_lenPoly step0 _)
          (Nat.le_trans ((lenPoly step0).eval_mono (Nat.le_trans hMStepU hMStepLe))
            (Nat.le_trans (PolyBound.le_eval_max_left _ _ _) (PolyBound.le_eval_comp _ _ M)))
      · exact Nat.le_trans (funcOutWidth_le_lenPoly step1 _)
          (Nat.le_trans ((lenPoly step1).eval_mono (Nat.le_trans hMStepU hMStepLe))
            (Nat.le_trans (PolyBound.le_eval_max_right _ _ _) (PolyBound.le_eval_comp _ _ M)))
    exact Nat.le_trans h0
      (Nat.le_trans (Nat.le_add_right _ (PolyBound.const 2 |>.eval M))
        (PolyBound.le_eval_add (((lenPoly step0).max (lenPoly step1)).comp lInM)
          (PolyBound.const 2) M))
  have hPStepLe : (funcCongrPoly stepFn).eval MStep ≤ ((funcCongrPoly stepFn).comp lInM).eval M :=
    Nat.le_trans ((funcCongrPoly stepFn).eval_mono hMStepLe) (PolyBound.le_eval_comp _ _ M)
  have hPYs : sumFinVec (fun j => (termCongrPoly (ys j)).eval M) ≤
      (sumPolyFin (fun j => termCongrPoly (ys j))).eval M :=
    sumFinVec_le_sumPolyFin _ _ M (fun _ => Nat.le_refl _)
  have hKYs : KYs ≤ (sumPolyFin (fun j => termBitPoly (ys j))).eval M :=
    sumFinVec_le_sumPolyFin _ _ M fun j => by
      have hm : (termWidth m (ys j)).max (termWidth m (ys j)) = termWidth m (ys j) :=
        Nat.max_self _
      change (termWidth m (ys j)).max (termWidth m (ys j)) ≤ (termBitPoly (ys j)).eval M
      rw [hm]
      exact Nat.le_trans (termWidth_le_poly m (ys j)) ((termBitPoly (ys j)).eval_mono hM)
  have hWxP : termWidth m x ≤ (termBitPoly x).eval M :=
    Nat.le_trans (termWidth_le_poly m x) ((termBitPoly x).eval_mono hM)
  have hOutComp : lOut.eval MArgs ≤ (lOut.comp mArgsP).eval M := PolyBound.le_eval_comp _ _ M
  let pArgsP := ((termCongrPoly x).add (lrnPrevHalfPoly base step0 step1 bound x ys)).add
    (sumPolyFin (fun j => termCongrPoly (ys j)))
  let wArgsP := (((termBitPoly x).add (lOut.comp mArgsP)).add
    (sumPolyFin (fun j => termBitPoly (ys j)))).add lRawP
  let pStepP := (funcCongrPoly stepFn).comp lInM
  have hp1 := PolyBound.le_eval_add (termCongrPoly x)
    (lrnPrevHalfPoly base step0 step1 bound x ys) M
  have hp2 := PolyBound.le_eval_add
    ((termCongrPoly x).add (lrnPrevHalfPoly base step0 step1 bound x ys))
    (sumPolyFin (fun j => termCongrPoly (ys j))) M
  have hw1 := PolyBound.le_eval_add (termBitPoly x) (lOut.comp mArgsP) M
  have hw2 := PolyBound.le_eval_add ((termBitPoly x).add (lOut.comp mArgsP))
    (sumPolyFin (fun j => termBitPoly (ys j))) M
  have hw3 := PolyBound.le_eval_add
    (((termBitPoly x).add (lOut.comp mArgsP)).add (sumPolyFin (fun j => termBitPoly (ys j))))
    lRawP M
  have ha1 := PolyBound.le_eval_add (extractParPoly x) pArgsP M
  have ha2 := PolyBound.le_eval_add ((extractParPoly x).add pArgsP) pStepP M
  have ha3 := PolyBound.le_eval_add (((extractParPoly x).add pArgsP).add pStepP)
    ((PolyBound.const 20000).mul wArgsP) M
  have ha4 := PolyBound.le_eval_add
    ((((extractParPoly x).add pArgsP).add pStepP).add ((PolyBound.const 20000).mul wArgsP))
    (PolyBound.const 100000) M
  have h20k : 20000 * (termWidth m x + Nat.max WoutL (termWidth m tHalf) + KYs +
      Nat.max WRaw (Nat.max WsFnL WsFnU)) ≤ 20001 * wArgsP.eval M :=
    Nat.mul_le_mul (by omega) (by
      have hm1 : Nat.max WoutL (termWidth m tHalf) ≤ (lOut.comp mArgsP).eval M :=
        Nat.max_le.mpr ⟨Nat.le_trans hWoutLLe hOutComp, Nat.le_trans hTHLe hOutComp⟩
      have hm2 : Nat.max WRaw (Nat.max WsFnL WsFnU) ≤ lRawP.eval M :=
        Nat.max_le.mpr ⟨hWRawLe, Nat.max_le.mpr ⟨Nat.le_trans hWsFnLLe hWRawLe, hWsFnULe⟩⟩
      dsimp only [wArgsP]; omega)
  have hOutGe :
      (extractParPoly x).eval M +
        ((termCongrPoly x).eval M +
          (lrnPrevHalfPoly base step0 step1 bound x ys).eval M +
          sumFinVec (fun j => (termCongrPoly (ys j)).eval M)) +
        (funcCongrPoly stepFn).eval MStep +
        20000 * (termWidth m x + Nat.max WoutL (termWidth m tHalf) + KYs +
          Nat.max WRaw (Nat.max WsFnL WsFnU)) + 100000 ≤
        (lrnRawUTermPoly par base step0 step1 bound x ys).eval M := by
    simp only [lrnRawUTermPoly]
    dsimp only [pArgsP, wArgsP, pStepP, stepFn, mArgsP, lInM, lRawP, lIn, lOut]
      at hp1 hp2 ha1 ha2 ha3 ha4 h20k hPStepLe ⊢
    simp only [PolyBound.eval_mul, PolyBound.eval_const] at ha3 ha4
    have hLin : ∀ (PP PX PV PY PY' PS PS' W20 WA PA0 PA A1 A2 A3 Out : Nat),
        PY ≤ PY' → PS ≤ PS' → PX + PV ≤ PA0 → PA0 + PY' ≤ PA →
        PP + PA ≤ A1 → A1 + PS' ≤ A2 → W20 ≤ 20001 * WA →
        A2 + 20001 * WA ≤ A3 → A3 + 100001 ≤ Out →
        PP + (PX + PV + PY) + PS + W20 + 100000 ≤ Out := by
      intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _; omega
    exact hLin _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      hPYs hPStepLe hp1 hp2 ha1 ha2 h20k ha3 ha4
  exact dAll.mono (Nat.add_le_add_left (polyCost_mono
    (lrnRawUTerm_arith
      ((extractParPoly x).eval M)
      ((termCongrPoly x).eval M)
      ((lrnPrevHalfPoly base step0 step1 bound x ys).eval M)
      (sumFinVec (fun j => (termCongrPoly (ys j)).eval M))
      ((funcCongrPoly stepFn).eval MStep)
      (termWidth m x) (Nat.max WoutL (termWidth m tHalf)) KYs
      (Nat.max WRaw (Nat.max WsFnL WsFnU)) WRaw WsFnL WsFnU KOut
      ((lrnRawUTermPoly par base step0 step1 bound x ys).eval M)
      (Nat.le_max_left _ _) hWsFnLLe
      (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
      (Nat.max_le.mpr ⟨Nat.le_max_left _ _,
        Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)⟩)
      hOutGe) Γ Δ) BCont)

/-- Polynomial `pBody` envelope for `g1StarB_pv1Eq_lrnStep`. -/
def lrnStepBodyPoly (par : Bool) {ctx k : Nat} (base : PV1Func false k)
    (step0 step1 : PV1Func false (k + 2)) (bound : PV1Func false (k + 1))
    (x : PV1Term false ctx) (ys : Fin k → PV1Term false ctx) : PolyBound :=
  let stepFn := if par then step1 else step0
  let tHalf := PV1Term.app (.lrn base step0 step1 bound) (Fin.cases (halfTerm x) ys)
  let uTerm := PV1Term.app stepFn (Fin.cases x (Fin.cases tHalf ys))
  let vTerm := PV1Term.app bound (Fin.cases x ys)
  let mArgs := (termBitPoly x).max (maxPolyFin (fun j => termBitPoly (ys j)))
  let lOut := ((lenPoly base).max (lenPoly bound)).comp mArgs
  let lInM := (PolyBound.id.max ((lenPoly base).max (lenPoly bound))).comp mArgs
  let lRaw := ((lenPoly step0).max (lenPoly step1)).comp lInM
  let wCap := (((PolyBound.const 2).mul lOut).add lRaw).add (PolyBound.const 6)
  let pMin := ((lrnRawUTermPoly par base step0 step1 bound x ys).add
    (lrnBoundVTermPoly bound x ys)).add (minTermBridgePoly uTerm vTerm wCap)
  (((notIsZeroFromEqZeroPoly x).add pMin).add ((PolyBound.const 30000).mul wCap)).add
    (PolyBound.const 100000)

/-- Pure `Nat` budget helper for `g1StarB_pv1Eq_lrnStep` (zero circuits in scope). -/
theorem lrnStepBody_arith (PNz PU PV PBr Wout KW WC Out : Nat)
    (hWout : Wout ≤ WC) (hKW : KW ≤ WC)
    (hOut : PNz + (PU + PV + PBr) + 30000 * WC + 100000 ≤ Out) :
    PNz + ((32 + KW + KW * 7) +
      (((Wout + 1) * 10500 + 10500) + (PU + PV + PBr) +
        KW * 4320 + 16 * Nat.max Wout Wout + 16 * KW + 4500)) + 2 + 6 ≤ Out := by
  have hm : Nat.max Wout Wout = Wout := Nat.max_self Wout
  rw [hm]
  have hRe :
      PNz + ((32 + KW + KW * 7) +
        (((Wout + 1) * 10500 + 10500) + (PU + PV + PBr) +
          KW * 4320 + 16 * Wout + 16 * KW + 4500)) + 2 + 6 =
      (PNz + (PU + PV + PBr)) +
        (Wout * 10500 + KW * 4320 + (KW + KW * 7) + 16 * Wout + 16 * KW) +
        (32 + (1 * 10500 + 10500) + 4500 + 2 + 6) := by
    rw [Nat.add_mul Wout 1 10500]
    ac_rfl
  rw [hRe]
  have hMid : Wout * 10500 + KW * 4320 + (KW + KW * 7) + 16 * Wout + 16 * KW ≤ 30000 * WC := by
    have hk : KW + KW * 7 = KW * 8 := by clear hOut hRe hm hWout hKW; omega
    rw [hk, Nat.mul_comm 16 Wout, Nat.mul_comm 16 KW]
    have hs1 : Wout * 10500 + KW * 4320 + KW * 8 + Wout * 16 + KW * 16 ≤
        WC * 10500 + WC * 4320 + WC * 8 + WC * 16 + WC * 16 :=
      Nat.add_le_add
        (Nat.add_le_add
          (Nat.add_le_add
            (Nat.add_le_add (Nat.mul_le_mul_right _ hWout) (Nat.mul_le_mul_right _ hKW))
            (Nat.mul_le_mul_right _ hKW))
          (Nat.mul_le_mul_right _ hWout))
        (Nat.mul_le_mul_right _ hKW)
    have hs2 : WC * 10500 + WC * 4320 + WC * 8 + WC * 16 + WC * 16 =
        WC * (10500 + 4320 + 8 + 16 + 16) := by simp only [← Nat.mul_add]
    rw [hs2, Nat.mul_comm WC] at hs1
    exact Nat.le_trans hs1 (Nat.mul_le_mul_right WC (Nat.le_of_ble_eq_true rfl))
  have hC : 32 + (1 * 10500 + 10500) + 4500 + 2 + 6 ≤ 100000 := Nat.le_of_ble_eq_true rfl
  exact Nat.le_trans
    (Nat.add_le_add (Nat.add_le_add (Nat.le_refl _) hMid) hC) hOut

/-- Uniform parity-indexed `G_1^*` derivation of `PV1EqAx.lrnStepEven` (`par = false`) and
`PV1EqAx.lrnStepOdd` (`par = true`). -/
def g1StarB_pv1Eq_lrnStep (par : Bool) {ctx k : Nat} {m : Fin ctx → Nat}
    (env : ∀ i : Fin ctx, BitVecQ (m i)) (hA : ∀ i, BitVecAtom (env i))
    {M : Nat} (hM : maxBitBound m ≤ M)
    (base : PV1Func false k) (step0 step1 : PV1Func false (k + 2))
    (bound : PV1Func false (k + 1)) (x : PV1Term false ctx) (ys : Fin k → PV1Term false ctx)
    (Γ Δ : List QForm) :
    let stepFn := if par then step1 else step0
    let tHalf := PV1Term.app (.lrn base step0 step1 bound) (Fin.cases (halfTerm x) ys)
    let tL := PV1Term.app (.lrn base step0 step1 bound) (Fin.cases x ys)
    let tR := minTerm (.app stepFn (Fin.cases x (Fin.cases tHalf ys))) (.app bound (Fin.cases x ys))
    GStarBounded 1 Γ
      (translateBussFormPol true m env
        (.impl (.conj (.neg (.eq x zeroTerm)) (parForm par x)) (.eq tL tR)) :: Δ)
      (polyCost
        ((impConjParEqPoly (lrnStepBodyPoly par base step0 step1 bound x ys) x tL tR).eval M)
        Γ Δ) := by
  dsimp only
  let stepFn := if par then step1 else step0
  let tHalf := PV1Term.app (.lrn base step0 step1 bound) (Fin.cases (halfTerm x) ys)
  let uTerm := PV1Term.app stepFn (Fin.cases x (Fin.cases tHalf ys))
  let vTerm := PV1Term.app bound (Fin.cases x ys)
  let tL := PV1Term.app (.lrn base step0 step1 bound) (Fin.cases x ys)
  let tR := minTerm uTerm vTerm
  exact g1StarB_proveImpConjNegEqParEqR par env hA hM x tL tR
    (lrnStepBodyPoly par base step0 step1 bound x ys) Γ Δ
    (fun d' hWx bZ bP bR {Γ' Δ'} B' hLitZ hLitP hDefZ hDefP hDefR dB => by
      let cTotR := (compileEqCircuit m env tL tR).1
      have ⟨e₁R, e₂R⟩ := compileEqCircuit_parts_ext m env tL tR
      let stepArgsL := fun (i : Fin (k + 1)) (c' : QCircuit) =>
        compileTerm c' m env (Fin.cases x ys i)
      let rArgsL := compileTermFam QCircuit.empty stepArgsL
      let wsL : Fin (k + 1) → Nat := fun i => termWidth m (Fin.cases x ys i)
      let WbaL := funcOutWidth base (fun i => wsL i.succ)
      let WbdL := funcOutWidth bound wsL
      let WoutL := Nat.max WbaL WbdL
      let rBaseL := compileFuncCore base rArgsL.circuit (fun i => rArgsL.wires i.succ)
        (fun i => rArgsL.lt i.succ)
      let h1L := rArgsL.circuit.size_le_of_extends (rArgsL.circuit.extends_of_logicExtends rBaseL.ext)
      let rZL := addConstFalse rBaseL.circuit
      let h2L := rBaseL.circuit.size_le_of_extends (rBaseL.circuit.extends_of_logicExtends rZL.ext)
      let eZL := rArgsL.circuit.logicExtends_trans rBaseL.ext rZL.ext
      let basePadL := padWireVec WoutL rBaseL.wires rZL.wire
      let hBasePadL := padWireVec_lt WoutL (fun j => Nat.lt_of_lt_of_le (rBaseL.lt j) h2L) rZL.lt
      let hxZL : ∀ j, rArgsL.wires 0 j < rZL.circuit.size :=
        fun j => Nat.lt_of_lt_of_le (rArgsL.lt 0 j) (Nat.le_trans h1L h2L)
      let step0FnL := fun (c' : QCircuit) (curW : Fin (wsL 0) → Nat) (prevW : Fin WoutL → Nat)
          (he : rZL.circuit.LogicExtends c') (hc : ∀ j, curW j < c'.size)
          (hp : ∀ j, prevW j < c'.size) =>
        let hSz := rArgsL.circuit.size_le_of_extends
          (rArgsL.circuit.extends_of_logicExtends (rArgsL.circuit.logicExtends_trans eZL he))
        compileFuncCore step0 c' (consWires curW (consWires prevW (fun i => rArgsL.wires i.succ)))
          (consWires_lt hc (consWires_lt hp (fun i j => Nat.lt_of_lt_of_le (rArgsL.lt i.succ j) hSz)))
      let step1FnL := fun (c' : QCircuit) (curW : Fin (wsL 0) → Nat) (prevW : Fin WoutL → Nat)
          (he : rZL.circuit.LogicExtends c') (hc : ∀ j, curW j < c'.size)
          (hp : ∀ j, prevW j < c'.size) =>
        let hSz := rArgsL.circuit.size_le_of_extends
          (rArgsL.circuit.extends_of_logicExtends (rArgsL.circuit.logicExtends_trans eZL he))
        compileFuncCore step1 c' (consWires curW (consWires prevW (fun i => rArgsL.wires i.succ)))
          (consWires_lt hc (consWires_lt hp (fun i j => Nat.lt_of_lt_of_le (rArgsL.lt i.succ j) hSz)))
      let boundFnL := fun (c' : QCircuit) (curW : Fin (wsL 0) → Nat)
          (he : rZL.circuit.LogicExtends c') (hc : ∀ j, curW j < c'.size) =>
        let hSz := rArgsL.circuit.size_le_of_extends
          (rArgsL.circuit.extends_of_logicExtends (rArgsL.circuit.logicExtends_trans eZL he))
        let rB := compileFuncCore bound c' (consWires curW (fun i => rArgsL.wires i.succ))
          (consWires_lt hc (fun i j => Nat.lt_of_lt_of_le (rArgsL.lt i.succ j) hSz))
        (⟨rB.circuit, fun j => rB.wires ⟨j.val, by
            have hEq : consBounds (wsL 0) (fun i => wsL i.succ) = wsL := by
              funext i; cases i using Fin.cases <;> rfl
            rw [hEq]; exact j.isLt⟩,
          rB.ext, fun j => rB.lt _⟩ : CWireVec c' WbdL)
      have hdPrevL : d' ≤ wsL 0 := by dsimp only [wsL]; change d' ≤ termWidth m x; omega
      have h0Lt : 0 < wsL 0 := by dsimp only [wsL]; change 0 < termWidth m x; omega
      let rPrevL := compileLRNLoop rZL.circuit (rArgsL.wires 0) rZL.wire hxZL rZL.lt
        step0FnL step1FnL boundFnL (Nat.le_max_right WbaL WbdL) basePadL hBasePadL d' hdPrevL
      have hLast := compileLRNLoop_last_eq rZL.circuit (rArgsL.wires 0) rZL.wire hxZL rZL.lt
        step0FnL step1FnL boundFnL (Nat.le_max_right WbaL WbdL) basePadL hBasePadL
        d' hWx hdPrevL h0Lt
      let h1S := rZL.circuit.size_le_of_extends (rZL.circuit.extends_of_logicExtends rPrevL.ext)
      let curW : Fin (wsL 0) → Nat := shiftRightWires 0 (rArgsL.wires 0) rZL.wire
      let hcur1 : ∀ j, curW j < rPrevL.circuit.size :=
        fun j => Nat.lt_of_lt_of_le (shiftRightWires_lt 0 hxZL rZL.lt j) h1S
      let rZero := addIsZero rPrevL.circuit curW hcur1
      let h2S := rPrevL.circuit.size_le_of_extends (rPrevL.circuit.extends_of_logicExtends rZero.ext)
      let eZS := rZL.circuit.logicExtends_trans rPrevL.ext rZero.ext
      let rS0 := step0FnL rZero.circuit curW rPrevL.wires eZS
        (fun j => Nat.lt_of_lt_of_le (hcur1 j) h2S) (fun j => Nat.lt_of_lt_of_le (rPrevL.lt j) h2S)
      let h3S := rZero.circuit.size_le_of_extends (rZero.circuit.extends_of_logicExtends rS0.ext)
      let eS0S := rZL.circuit.logicExtends_trans eZS rS0.ext
      let rS1 := step1FnL rS0.circuit curW rPrevL.wires eS0S
        (fun j => Nat.lt_of_lt_of_le (hcur1 j) (Nat.le_trans h2S h3S))
        (fun j => Nat.lt_of_lt_of_le (rPrevL.lt j) (Nat.le_trans h2S h3S))
      let h4S := rS0.circuit.size_le_of_extends (rS0.circuit.extends_of_logicExtends rS1.ext)
      let eS1S := rZL.circuit.logicExtends_trans eS0S rS1.ext
      let curBit0 := rArgsL.wires 0 ⟨0, h0Lt⟩
      let hBit0 : curBit0 < rS1.circuit.size :=
        Nat.lt_of_lt_of_le (hxZL ⟨0, h0Lt⟩)
          (Nat.le_trans h1S (Nat.le_trans h2S (Nat.le_trans h3S h4S)))
      let Ws0L := funcOutWidth step0 (consBounds (wsL 0) (consBounds WoutL (fun i => wsL i.succ)))
      let Ws1L := funcOutWidth step1 (consBounds (wsL 0) (consBounds WoutL (fun i => wsL i.succ)))
      let rRaw := addBvIte rS1.circuit (Nat.max Ws0L Ws1L) curBit0 rS1.wires rS0.wires hBit0
        rS1.lt (fun j => Nat.lt_of_lt_of_le (rS0.lt j) h4S)
      let h5S := rS1.circuit.size_le_of_extends (rS1.circuit.extends_of_logicExtends rRaw.ext)
      let eRawS := rZL.circuit.logicExtends_trans eS1S rRaw.ext
      let rBd := boundFnL rRaw.circuit curW eRawS
        (fun j => Nat.lt_of_lt_of_le (hcur1 j)
          (Nat.le_trans h2S (Nat.le_trans h3S (Nat.le_trans h4S h5S))))
      let h6S := rRaw.circuit.size_le_of_extends (rRaw.circuit.extends_of_logicExtends rBd.ext)
      let rMin := addBvMin rBd.circuit WoutL rRaw.wires rBd.wires
        (fun j => Nat.lt_of_lt_of_le (rRaw.lt j) h6S) rBd.lt
      let h7S := rBd.circuit.size_le_of_extends (rBd.circuit.extends_of_logicExtends rMin.ext)
      let rNext := addBvIte rMin.circuit WoutL rZero.wire rPrevL.wires rMin.wires
        (Nat.lt_of_lt_of_le rZero.lt
          (Nat.le_trans h3S (Nat.le_trans h4S (Nat.le_trans h5S (Nat.le_trans h6S h7S)))))
        (fun j => Nat.lt_of_lt_of_le (rPrevL.lt j)
          (Nat.le_trans h2S (Nat.le_trans h3S (Nat.le_trans h4S
            (Nat.le_trans h5S (Nat.le_trans h6S h7S))))))
        rMin.lt
      have hWiresL : (compileTerm QCircuit.empty m env tL).wires = rNext.wires := by
        change (compileLRNLoop rZL.circuit (rArgsL.wires 0) rZL.wire hxZL rZL.lt
          step0FnL step1FnL boundFnL (Nat.le_max_right WbaL WbdL) basePadL hBasePadL
          (wsL 0) (Nat.le_refl _)).wires = rNext.wires
        rw [hLast]
        rfl
      have eNext : rNext.circuit.Extends cTotR := by
        have eEnd : (compileLRNLoop rZL.circuit (rArgsL.wires 0) rZL.wire hxZL rZL.lt
            step0FnL step1FnL boundFnL (Nat.le_max_right WbaL WbdL) basePadL hBasePadL
            (wsL 0) (Nat.le_refl _)).circuit.Extends cTotR := e₁R
        rw [hLast] at eEnd
        exact eEnd
      have eMin : rMin.circuit.Extends cTotR :=
        rMin.circuit.extends_trans (rMin.circuit.extends_of_logicExtends rNext.ext) eNext
      have eBd : rBd.circuit.Extends cTotR :=
        rBd.circuit.extends_trans (rBd.circuit.extends_of_logicExtends rMin.ext) eMin
      have eRaw : rRaw.circuit.Extends cTotR :=
        rRaw.circuit.extends_trans (rRaw.circuit.extends_of_logicExtends rBd.ext) eBd
      have eS1 : rS1.circuit.Extends cTotR :=
        rS1.circuit.extends_trans (rS1.circuit.extends_of_logicExtends rRaw.ext) eRaw
      have eS0 : rS0.circuit.Extends cTotR :=
        rS0.circuit.extends_trans (rS0.circuit.extends_of_logicExtends rS1.ext) eS1
      have eZero : rZero.circuit.Extends cTotR :=
        rZero.circuit.extends_trans (rZero.circuit.extends_of_logicExtends rS0.ext) eS0
      have eArgsL : rArgsL.circuit.Extends cTotR :=
        rArgsL.circuit.extends_trans (rArgsL.circuit.extends_of_logicExtends eZL)
          (rZL.circuit.extends_trans (rZL.circuit.extends_of_logicExtends rPrevL.ext)
            (rPrevL.circuit.extends_trans (rPrevL.circuit.extends_of_logicExtends rZero.ext) eZero))
      let stepYs := fun (j : Fin k) (c' : QCircuit) => compileTerm c' m env (ys j)
      let rXL := compileTerm QCircuit.empty m env x
      let rYsL := compileTermFam rXL.circuit stepYs
      have eXL : rXL.circuit.Extends cTotR := rXL.circuit.extends_trans rYsL.ext eArgsL
      have hCurEq0 : curW = rArgsL.wires 0 := shiftRightWires_zero (rArgsL.wires 0) rZL.wire
      let mArgsP := (termBitPoly x).max (maxPolyFin (fun j => termBitPoly (ys j)))
      let MArgs := mArgsP.eval M
      have hMx : termWidth m x ≤ MArgs :=
        Nat.le_trans (termWidth_le_poly m x)
          (Nat.le_trans ((termBitPoly x).eval_mono hM) (PolyBound.le_eval_max_left _ _ M))
      have hMYs : maxBitBound (fun j => termWidth m (ys j)) ≤ MArgs :=
        maxBitBound_le fun j =>
          Nat.le_trans (termWidth_le_poly m (ys j))
            (Nat.le_trans ((termBitPoly (ys j)).eval_mono hM)
              (Nat.le_trans (le_eval_maxPolyFin (fun r => termBitPoly (ys r)) j M)
                (PolyBound.le_eval_max_right _ _ M)))
      have hML : maxBitBound wsL ≤ MArgs :=
        maxBitBound_le fun i => by
          cases i using Fin.cases with
          | zero => exact hMx
          | succ j => exact Nat.le_trans (le_maxBitBound (fun r => termWidth m (ys r)) j) hMYs
      let lOutP := (lenPoly base).max (lenPoly bound)
      let lOutM := lOutP.comp mArgsP
      let lInP := PolyBound.id.max lOutP
      let lInM := lInP.comp mArgsP
      let lRawM := ((lenPoly step0).max (lenPoly step1)).comp lInM
      let wCap := (((PolyBound.const 2).mul lOutM).add lRawM).add (PolyBound.const 6)
      have hWbaLLe : WbaL ≤ lOutM.eval M :=
        Nat.le_trans (funcOutWidth_le_lenPoly base _)
          (Nat.le_trans ((lenPoly base).eval_mono hMYs)
            (Nat.le_trans (PolyBound.le_eval_max_left _ _ MArgs) (PolyBound.le_eval_comp _ _ M)))
      have hWbdLLe : WbdL ≤ lOutM.eval M :=
        Nat.le_trans (funcOutWidth_le_lenPoly bound _)
          (Nat.le_trans ((lenPoly bound).eval_mono hML)
            (Nat.le_trans (PolyBound.le_eval_max_right _ _ MArgs) (PolyBound.le_eval_comp _ _ M)))
      have hWoutLLe : WoutL ≤ lOutM.eval M := Nat.max_le.mpr ⟨hWbaLLe, hWbdLLe⟩
      have hMStepL : maxBitBound (consBounds (wsL 0) (consBounds WoutL (fun i => wsL i.succ))) ≤
          lInM.eval M := by
        rw [maxBitBound_consBounds, maxBitBound_consBounds]
        have hId : MArgs ≤ lInM.eval M :=
          Nat.le_trans (Nat.le_succ (mArgsP.eval M))
            (Nat.le_trans
              (Nat.le_trans (PolyBound.eval_id (mArgsP.eval M)).symm.le
                (PolyBound.le_eval_max_left PolyBound.id lOutP (mArgsP.eval M)))
              (PolyBound.le_eval_comp lInP mArgsP M))
        have hOutIn : WoutL ≤ lInM.eval M := by
          have hW : WoutL ≤ lOutP.eval (mArgsP.eval M) :=
            Nat.max_le.mpr
              ⟨Nat.le_trans (funcOutWidth_le_lenPoly base _)
                (Nat.le_trans ((lenPoly base).eval_mono hMYs)
                  (PolyBound.le_eval_max_left _ _ (mArgsP.eval M))),
               Nat.le_trans (funcOutWidth_le_lenPoly bound _)
                (Nat.le_trans ((lenPoly bound).eval_mono hML)
                  (PolyBound.le_eval_max_right _ _ (mArgsP.eval M)))⟩
          exact Nat.le_trans hW
            (Nat.le_trans (PolyBound.le_eval_max_right PolyBound.id lOutP (mArgsP.eval M))
              (PolyBound.le_eval_comp lInP mArgsP M))
        exact Nat.max_le.mpr ⟨Nat.le_trans hMx hId,
          Nat.max_le.mpr ⟨hOutIn, Nat.le_trans hMYs hId⟩⟩
      have hWRawLe : Nat.max Ws0L Ws1L ≤ lRawM.eval M :=
        Nat.max_le.mpr
          ⟨Nat.le_trans (funcOutWidth_le_lenPoly step0 _)
            (Nat.le_trans ((lenPoly step0).eval_mono hMStepL)
              (Nat.le_trans (PolyBound.le_eval_max_left _ _ _) (PolyBound.le_eval_comp _ _ M))),
           Nat.le_trans (funcOutWidth_le_lenPoly step1 _)
            (Nat.le_trans ((lenPoly step1).eval_mono hMStepL)
              (Nat.le_trans (PolyBound.le_eval_max_right _ _ _) (PolyBound.le_eval_comp _ _ M)))⟩
      have hWCap : WoutL + Nat.max Ws0L Ws1L + WbdL ≤ wCap.eval M := by
        have hw1 := PolyBound.le_eval_add ((PolyBound.const 2).mul lOutM) lRawM M
        have hw2 := PolyBound.le_eval_add (((PolyBound.const 2).mul lOutM).add lRawM)
          (PolyBound.const 6) M
        dsimp only [wCap]
        simp only [PolyBound.eval_mul, PolyBound.eval_const] at hw1 hw2
        have hLin : ∀ (A B C L R W1 W2 : Nat),
            A ≤ L → C ≤ L → B ≤ R → (2 + 1) * L + R ≤ W1 → W1 + (6 + 1) ≤ W2 →
            A + B + C ≤ W2 := by
          intro _ _ _ _ _ _ _ _ _ _ _ _; omega
        exact hLin WoutL (Nat.max Ws0L Ws1L) WbdL (lOutM.eval M) (lRawM.eval M)
          _ _ hWoutLLe hWbdLLe hWRawLe hw1 hw2
      let nzLit := QForm.neg (.fvar (bR + rZero.wire))
      let dNz := g0StarB_notIsZero_from_eqZero env hA M hM x rfl hCurEq0 eZero eXL
        hDefZ hDefR hLitZ (Δ := Δ')
      let r₂R := compileTerm (compileTerm QCircuit.empty m env tL).circuit m env tR
      have hmWout : Nat.max WoutL (termWidth m tR) ≤ wCap.eval M := by
        have hWtR : termWidth m tR ≤ wCap.eval M := by
          have hmU : termWidth m uTerm ≤ lRawM.eval M := by
            let wsU : Fin (k + 2) → Nat :=
              fun i => termWidth m (Fin.cases x (Fin.cases tHalf ys) i)
            have hWsU : wsU = consBounds (termWidth m x)
                (consBounds (termWidth m tHalf) (fun j => termWidth m (ys j))) := by
              funext i
              cases i using Fin.cases with
              | zero => rfl
              | succ i1 => cases i1 using Fin.cases <;> rfl
            have hTH : termWidth m tHalf ≤ lOutP.eval MArgs := by
              let wsH : Fin (k + 1) → Nat := fun i => termWidth m (Fin.cases (halfTerm x) ys i)
              have hMH : maxBitBound wsH ≤ MArgs :=
                maxBitBound_le fun i => by
                  cases i using Fin.cases with
                  | zero => exact hMx
                  | succ j =>
                      exact Nat.le_trans (le_maxBitBound (fun r => termWidth m (ys r)) j) hMYs
              exact Nat.max_le.mpr
                ⟨Nat.le_trans (funcOutWidth_le_lenPoly base _)
                  (Nat.le_trans ((lenPoly base).eval_mono hMYs)
                    (PolyBound.le_eval_max_left _ _ MArgs)),
                 Nat.le_trans (funcOutWidth_le_lenPoly bound _)
                  (Nat.le_trans ((lenPoly bound).eval_mono hMH)
                    (PolyBound.le_eval_max_right _ _ MArgs))⟩
            have hMStepU : maxBitBound wsU ≤ lInM.eval M := by
              rw [hWsU, maxBitBound_consBounds, maxBitBound_consBounds]
              have hId : MArgs ≤ lInM.eval M :=
                Nat.le_trans (Nat.le_succ (mArgsP.eval M))
                  (Nat.le_trans
                    (Nat.le_trans (PolyBound.eval_id (mArgsP.eval M)).symm.le
                      (PolyBound.le_eval_max_left PolyBound.id lOutP (mArgsP.eval M)))
                    (PolyBound.le_eval_comp lInP mArgsP M))
              have hTHIn : termWidth m tHalf ≤ lInM.eval M :=
                Nat.le_trans hTH
                  (Nat.le_trans (PolyBound.le_eval_max_right PolyBound.id lOutP (mArgsP.eval M))
                    (PolyBound.le_eval_comp lInP mArgsP M))
              exact Nat.max_le.mpr ⟨Nat.le_trans hMx hId,
                Nat.max_le.mpr ⟨hTHIn, Nat.le_trans hMYs hId⟩⟩
            dsimp only [uTerm, stepFn, termWidth]
            cases par
            · exact Nat.le_trans (funcOutWidth_le_lenPoly step0 wsU)
                (Nat.le_trans ((lenPoly step0).eval_mono hMStepU)
                  (Nat.le_trans (PolyBound.le_eval_max_left _ _ _) (PolyBound.le_eval_comp _ _ M)))
            · exact Nat.le_trans (funcOutWidth_le_lenPoly step1 wsU)
                (Nat.le_trans ((lenPoly step1).eval_mono hMStepU)
                  (Nat.le_trans (PolyBound.le_eval_max_right _ _ _) (PolyBound.le_eval_comp _ _ M)))
          have hmV : termWidth m vTerm ≤ lOutM.eval M := hWbdLLe
          have hMinW : termWidth m tR = Nat.max (termWidth m uTerm) (termWidth m vTerm) := rfl
          rw [hMinW]
          have hw1 := PolyBound.le_eval_add ((PolyBound.const 2).mul lOutM) lRawM M
          have hw2 := PolyBound.le_eval_add (((PolyBound.const 2).mul lOutM).add lRawM)
            (PolyBound.const 6) M
          dsimp only [wCap]
          simp only [PolyBound.eval_mul, PolyBound.eval_const] at hw1 hw2
          have hLin : ∀ (U V L R W1 W2 : Nat),
              U ≤ R → V ≤ L → (2 + 1) * L + R ≤ W1 → W1 + (6 + 1) ≤ W2 →
              U ≤ W2 ∧ V ≤ W2 := by
            intro _ _ _ _ _ _ _ _ _ _; exact ⟨by omega, by omega⟩
          exact Nat.max_le.mpr
            (hLin (termWidth m uTerm) (termWidth m vTerm) (lOutM.eval M) (lRawM.eval M)
              _ _ hmU hmV hw1 hw2)
        exact Nat.max_le.mpr ⟨Nat.le_trans (Nat.le_add_right _ _)
          (Nat.le_trans (Nat.le_add_right _ _) hWCap), hWtR⟩
      let KW := Nat.max WoutL (termWidth m tR)
      let dCont' : GStarBounded 0
          (bvEqList (circuitBitVec bR rNext.wires) (circuitBitVec bR r₂R.wires) ++ (nzLit :: Γ'))
          Δ' (B' + polyCost (32 + KW + KW * 7) (nzLit :: Γ') Δ') :=
        (dB.castL (by rw [hWiresL]; rfl)).weakenMidLPoly nzLit (K := KW) (Q := KW * 7)
          (Nat.le_of_eq (accumList_length _ _))
          (qListSize_accumList_le _ 7 _ (fun r _ => Nat.le_of_eq
            (qSize_bvBitEq (bitVecAtom_circuitBitVec bR _) (bitVecAtom_circuitBitVec bR _) r)))
      let dIte := (g0StarB_chain_bvEq
        (bitVecAtom_circuitBitVec bR rNext.wires)
        (bitVecAtom_circuitBitVec bR rMin.wires)
        (bitVecAtom_circuitBitVec bR r₂R.wires)
        (fun {_} B1 hSub1 dB1 =>
          g0StarB_addBvIte_false (Nat.le_refl WoutL) eNext B1
            (fun φ hφ => hSub1 φ (List.mem_cons_of_mem _ (hDefR φ hφ)))
            (hSub1 _ List.mem_cons_self) dB1)
        (fun {_} B2 hSub2 dB2 =>
          g0StarB_addBvMin_eq_minTerm env hA M hM uTerm vTerm wCap
            (Nat.le_max_right WbaL WbdL) hWCap eMin e₂R
            ((lrnRawUTermPoly par base step0 step1 bound x ys).eval M)
            ((lrnBoundVTermPoly bound x ys).eval M) B2
            (fun φ hφ => hSub2 φ (List.mem_cons_of_mem _ (hDefR φ hφ)))
            (fun cU exU {_} BU hSubU dBU =>
              g0StarB_lrnRaw_eq_uTerm par env hA M hM base step0 step1 bound x ys
                hWx hdPrevL h0Lt e₁R exU BU
                (fun φ hφ => hSubU φ (hSub2 φ (List.mem_cons_of_mem _ (hDefP φ hφ))))
                (fun φ hφ => hSubU φ (hSub2 φ (List.mem_cons_of_mem _ (hDefR φ hφ))))
                (hSubU _ (hSub2 _ (List.mem_cons_of_mem _ hLitP))) dBU)
            (fun cV exV {_} BV hSubV dBV =>
              g0StarB_lrnBound_eq_vTerm env hA M hM bound x ys
                hCurEq0 rfl
                (hcur := fun j => Nat.lt_of_lt_of_le (hcur1 j)
                  (Nat.le_trans h2S (Nat.le_trans h3S (Nat.le_trans h4S h5S))))
                (hrest := fun i j => Nat.lt_of_lt_of_le (rArgsL.lt i.succ j)
                  (rArgsL.circuit.size_le_of_extends
                    (rArgsL.circuit.extends_of_logicExtends
                      (rArgsL.circuit.logicExtends_trans eZL eRawS))))
                eArgsL eBd exV BV
                (fun φ hφ => hSubV φ (hSub2 φ (List.mem_cons_of_mem _ (hDefR φ hφ)))) dBV)
            dB2)
        dCont').mono
        ((Nat.add_assoc B' _ _).le.trans
          (Nat.add_le_add_left (polyCost_add_self (nzLit :: Γ') Δ') B'))
      let dCut := g0StarB_cut_single_cont nzLit 2 rfl (Nat.le_refl 2) dNz dIte
      let pMin := ((lrnRawUTermPoly par base step0 step1 bound x ys).add
        (lrnBoundVTermPoly bound x ys)).add (minTermBridgePoly uTerm vTerm wCap)
      have hp1 := PolyBound.le_eval_add (lrnRawUTermPoly par base step0 step1 bound x ys)
        (lrnBoundVTermPoly bound x ys) M
      have hp2 := PolyBound.le_eval_add
        ((lrnRawUTermPoly par base step0 step1 bound x ys).add (lrnBoundVTermPoly bound x ys))
        (minTermBridgePoly uTerm vTerm wCap) M
      have ha1 := PolyBound.le_eval_add (notIsZeroFromEqZeroPoly x) pMin M
      have ha2 := PolyBound.le_eval_add ((notIsZeroFromEqZeroPoly x).add pMin)
        ((PolyBound.const 30000).mul wCap) M
      have ha3 := PolyBound.le_eval_add
        (((notIsZeroFromEqZeroPoly x).add pMin).add ((PolyBound.const 30000).mul wCap))
        (PolyBound.const 100000) M
      have hOutGe :
          (notIsZeroFromEqZeroPoly x).eval M +
            ((lrnRawUTermPoly par base step0 step1 bound x ys).eval M +
              (lrnBoundVTermPoly bound x ys).eval M +
              (minTermBridgePoly uTerm vTerm wCap).eval M) +
            30000 * wCap.eval M + 100000 ≤
            (lrnStepBodyPoly par base step0 step1 bound x ys).eval M := by
        simp only [lrnStepBodyPoly]
        dsimp only [pMin, uTerm, vTerm, stepFn, tHalf, wCap, lOutM, lOutP, lInM, lInP,
          lRawM, mArgsP] at hp1 hp2 ha1 ha2 ha3 ⊢
        simp only [PolyBound.eval_mul, PolyBound.eval_const] at ha2 ha3
        have hLin : ∀ (A B C D E PMin A1 A2 Out : Nat),
            B + C ≤ B + C + 0 →
            (B + C) + D ≤ PMin →
            A + PMin ≤ A1 →
            A1 + 30001 * E ≤ A2 →
            A2 + 100001 ≤ Out →
            A + (B + C + D) + 30000 * E + 100000 ≤ Out := by
          intro A B C D E PMin1 A1 A2 Out _ _ _ _ _; omega
        exact hLin
          ((notIsZeroFromEqZeroPoly x).eval M)
          ((lrnRawUTermPoly par base step0 step1 bound x ys).eval M)
          ((lrnBoundVTermPoly bound x ys).eval M)
          ((minTermBridgePoly uTerm vTerm wCap).eval M)
          (wCap.eval M)
          (((lrnRawUTermPoly par base step0 step1 bound x ys).add
            (lrnBoundVTermPoly bound x ys)).add (minTermBridgePoly uTerm vTerm wCap) |>.eval M)
          _ _ _ (Nat.le_refl _)
          (Nat.le_trans (Nat.add_le_add_right hp1 _) hp2)
          ha1 ha2 ha3
      exact dCut.mono (Nat.add_le_add_left (polyCost_mono
        (lrnStepBody_arith
          ((notIsZeroFromEqZeroPoly x).eval M)
          ((lrnRawUTermPoly par base step0 step1 bound x ys).eval M)
          ((lrnBoundVTermPoly bound x ys).eval M)
          ((minTermBridgePoly uTerm vTerm wCap).eval M)
          WoutL KW (wCap.eval M)
          ((lrnStepBodyPoly par base step0 step1 bound x ys).eval M)
          (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _) hWCap))
          hmWout hOutGe) Γ' Δ') B'))

/-- `G_1^*` derivation of `PV1EqAx.lrnStepEven`. -/
def g1StarB_pv1Eq_lrnStepEven {ctx k : Nat} {m : Fin ctx → Nat}
    (env : ∀ i : Fin ctx, BitVecQ (m i)) (hA : ∀ i, BitVecAtom (env i))
    {M : Nat} (hM : maxBitBound m ≤ M)
    (base : PV1Func false k) (step0 step1 : PV1Func false (k + 2))
    (bound : PV1Func false (k + 1)) (x : PV1Term false ctx) (ys : Fin k → PV1Term false ctx)
    (Γ Δ : List QForm) :
    let tHalf := PV1Term.app (.lrn base step0 step1 bound) (Fin.cases (halfTerm x) ys)
    let tL := PV1Term.app (.lrn base step0 step1 bound) (Fin.cases x ys)
    let tR := minTerm (.app step0 (Fin.cases x (Fin.cases tHalf ys))) (.app bound (Fin.cases x ys))
    GStarBounded 1 Γ
      (translateBussFormPol true m env
        (.impl (.conj (.neg (.eq x zeroTerm)) (.eq x (s0Term (halfTerm x)))) (.eq tL tR)) :: Δ)
      (polyCost
        ((impConjParEqPoly (lrnStepBodyPoly false base step0 step1 bound x ys) x tL tR).eval M)
        Γ Δ) :=
  g1StarB_pv1Eq_lrnStep false env hA hM base step0 step1 bound x ys Γ Δ

/-- `G_1^*` derivation of `PV1EqAx.lrnStepOdd`. -/
def g1StarB_pv1Eq_lrnStepOdd {ctx k : Nat} {m : Fin ctx → Nat}
    (env : ∀ i : Fin ctx, BitVecQ (m i)) (hA : ∀ i, BitVecAtom (env i))
    {M : Nat} (hM : maxBitBound m ≤ M)
    (base : PV1Func false k) (step0 step1 : PV1Func false (k + 2))
    (bound : PV1Func false (k + 1)) (x : PV1Term false ctx) (ys : Fin k → PV1Term false ctx)
    (Γ Δ : List QForm) :
    let tHalf := PV1Term.app (.lrn base step0 step1 bound) (Fin.cases (halfTerm x) ys)
    let tL := PV1Term.app (.lrn base step0 step1 bound) (Fin.cases x ys)
    let tR := minTerm (.app step1 (Fin.cases x (Fin.cases tHalf ys))) (.app bound (Fin.cases x ys))
    GStarBounded 1 Γ
      (translateBussFormPol true m env
        (.impl (.conj (.neg (.eq x zeroTerm)) (.neg (.eq x (s0Term (halfTerm x)))))
          (.eq tL tR)) :: Δ)
      (polyCost
        ((impConjParEqPoly (lrnStepBodyPoly true base step0 step1 bound x ys) x tL tR).eval M)
        Γ Δ) :=
  g1StarB_pv1Eq_lrnStep true env hA hM base step0 step1 bound x ys Γ Δ

/-- Computational `Type` witness for the 14 pure `PV1EqAx false ctx` defining equations, enabling
choice-free structural compilation into `G_1^*`. -/
inductive PV1EqAxData (ctx : Nat) : PV1QFFormula false ctx → Type
  | zeroAx {k : Nat} (args : Fin k → PV1Term false ctx) :
      PV1EqAxData ctx (.eq (.app (.zero k) args) zeroTerm)
  | projAx {k : Nat} (i : Fin k) (args : Fin k → PV1Term false ctx) :
      PV1EqAxData ctx (.eq (.app (.proj i) args) (args i))
  | halfS0 (t : PV1Term false ctx) :
      PV1EqAxData ctx (.eq (halfTerm (s0Term t)) t)
  | halfS1 (t : PV1Term false ctx) :
      PV1EqAxData ctx (.eq (halfTerm (s1Term t)) t)
  | condZero (t e : PV1Term false ctx) :
      PV1EqAxData ctx (.eq (condTerm zeroTerm t e) e)
  | condNz (c t e : PV1Term false ctx) :
      PV1EqAxData ctx (.impl (.neg (.eq c zeroTerm)) (.eq (condTerm c t e) t))
  | eqBTrue (t₁ t₂ : PV1Term false ctx) :
      PV1EqAxData ctx (.impl (.eq t₁ t₂) (.eq (.app .eqB (vec2 t₁ t₂)) oneTerm))
  | eqBFalse (t₁ t₂ : PV1Term false ctx) :
      PV1EqAxData ctx (.impl (.neg (.eq t₁ t₂)) (.eq (.app .eqB (vec2 t₁ t₂)) zeroTerm))
  | leBTrue (t₁ t₂ : PV1Term false ctx) :
      PV1EqAxData ctx (.impl (.le t₁ t₂) (.eq (.app .leB (vec2 t₁ t₂)) oneTerm))
  | leBFalse (t₁ t₂ : PV1Term false ctx) :
      PV1EqAxData ctx (.impl (.neg (.le t₁ t₂)) (.eq (.app .leB (vec2 t₁ t₂)) zeroTerm))
  | compAx {k₀ k : Nat} (g : PV1Func false k₀) (hs : Fin k₀ → PV1Func false k)
      (args : Fin k → PV1Term false ctx) :
      PV1EqAxData ctx (.eq (.app (.comp g hs) args) (.app g (fun j => .app (hs j) args)))
  | lrnBase {k : Nat} (base : PV1Func false k) (step0 step1 : PV1Func false (k + 2))
      (bound : PV1Func false (k + 1)) (ys : Fin k → PV1Term false ctx) :
      PV1EqAxData ctx (.eq (.app (.lrn base step0 step1 bound) (Fin.cases zeroTerm ys)) (.app base ys))
  | lrnStepEven {k : Nat} (base : PV1Func false k) (step0 step1 : PV1Func false (k + 2))
      (bound : PV1Func false (k + 1)) (x : PV1Term false ctx) (ys : Fin k → PV1Term false ctx) :
      PV1EqAxData ctx
        (.impl (.conj (.neg (.eq x zeroTerm)) (.eq x (s0Term (halfTerm x))))
          (.eq (.app (.lrn base step0 step1 bound) (Fin.cases x ys))
            (minTerm (.app step0 (Fin.cases x (Fin.cases (.app (.lrn base step0 step1 bound)
              (Fin.cases (halfTerm x) ys)) ys)))
              (.app bound (Fin.cases x ys)))))
  | lrnStepOdd {k : Nat} (base : PV1Func false k) (step0 step1 : PV1Func false (k + 2))
      (bound : PV1Func false (k + 1)) (x : PV1Term false ctx) (ys : Fin k → PV1Term false ctx) :
      PV1EqAxData ctx
        (.impl (.conj (.neg (.eq x zeroTerm)) (.neg (.eq x (s0Term (halfTerm x)))))
          (.eq (.app (.lrn base step0 step1 bound) (Fin.cases x ys))
            (minTerm (.app step1 (Fin.cases x (Fin.cases (.app (.lrn base step0 step1 bound)
              (Fin.cases (halfTerm x) ys)) ys)))
              (.app bound (Fin.cases x ys)))))

/-- Choice-free `Prop → Nonempty Type` reification of `PV1EqAx false ctx φ`. -/
theorem pv1EqAx_to_nonempty_data {ctx : Nat} {φ : PV1QFFormula false ctx}
    (h : PV1EqAx false ctx φ) : Nonempty (PV1EqAxData ctx φ) := by
  cases h with
  | zeroAx args => exact ⟨.zeroAx args⟩
  | projAx i args => exact ⟨.projAx i args⟩
  | halfS0 t => exact ⟨.halfS0 t⟩
  | halfS1 t => exact ⟨.halfS1 t⟩
  | condZero t e => exact ⟨.condZero t e⟩
  | condNz c t e => exact ⟨.condNz c t e⟩
  | eqBTrue t₁ t₂ => exact ⟨.eqBTrue t₁ t₂⟩
  | eqBFalse t₁ t₂ => exact ⟨.eqBFalse t₁ t₂⟩
  | leBTrue t₁ t₂ => exact ⟨.leBTrue t₁ t₂⟩
  | leBFalse t₁ t₂ => exact ⟨.leBFalse t₁ t₂⟩
  | compAx g hs args => exact ⟨.compAx g hs args⟩
  | lrnBase base step0 step1 bound ys => exact ⟨.lrnBase base step0 step1 bound ys⟩
  | lrnStepEven base step0 step1 bound x ys => exact ⟨.lrnStepEven base step0 step1 bound x ys⟩
  | lrnStepOdd base step0 step1 bound x ys => exact ⟨.lrnStepOdd base step0 step1 bound x ys⟩
  | oracleFDom hb _ _ => nomatch hb
  | oracleGDom hb _ _ => nomatch hb

/-- Uniform `PolyBound` envelope for any `PV1EqAxData` defining equation. -/
def pv1EqAxPoly {ctx : Nat} {φ : PV1QFFormula false ctx} : PV1EqAxData ctx φ → PolyBound
  | .zeroAx args => proveEqPoly (PolyBound.const 0) (.app (.zero _) args) zeroTerm
  | .projAx i args => proveEqPoly (termCongrPoly (args i)) (.app (.proj i) args) (args i)
  | .halfS0 t => proveEqPoly (halfSuccBodyPoly t) (halfTerm (s0Term t)) t
  | .halfS1 t => proveEqPoly (halfSuccBodyPoly t) (halfTerm (s1Term t)) t
  | .condZero t e => proveEqPoly (condZeroBodyPoly t e) (condTerm zeroTerm t e) e
  | .condNz c t e => impAtomEqPoly (condNzBodyPoly c t e) c zeroTerm (condTerm c t e) t
  | .eqBTrue t₁ t₂ =>
      impAtomEqPoly (binPredAxBodyPoly t₁ t₂) t₁ t₂ (.app .eqB (vec2 t₁ t₂)) oneTerm
  | .eqBFalse t₁ t₂ =>
      impAtomEqPoly (binPredAxBodyPoly t₁ t₂) t₁ t₂ (.app .eqB (vec2 t₁ t₂)) zeroTerm
  | .leBTrue t₁ t₂ =>
      impAtomEqPoly (binPredAxBodyPoly t₁ t₂) t₁ t₂ (.app .leB (vec2 t₁ t₂)) oneTerm
  | .leBFalse t₁ t₂ =>
      impAtomEqPoly (binPredAxBodyPoly t₁ t₂) t₁ t₂ (.app .leB (vec2 t₁ t₂)) zeroTerm
  | .compAx g hs args =>
      proveEqPoly (compAxBodyPoly g hs args) (.app (.comp g hs) args)
        (.app g (fun j => .app (hs j) args))
  | .lrnBase base step0 step1 bound ys =>
      proveEqPoly (lrnBaseBodyPoly base step0 step1 bound ys)
        (.app (.lrn base step0 step1 bound) (Fin.cases zeroTerm ys)) (.app base ys)
  | .lrnStepEven base step0 step1 bound x ys =>
      impConjParEqPoly (lrnStepBodyPoly false base step0 step1 bound x ys) x
        (.app (.lrn base step0 step1 bound) (Fin.cases x ys))
        (minTerm (.app step0 (Fin.cases x (Fin.cases (.app (.lrn base step0 step1 bound)
          (Fin.cases (halfTerm x) ys)) ys))) (.app bound (Fin.cases x ys)))
  | .lrnStepOdd base step0 step1 bound x ys =>
      impConjParEqPoly (lrnStepBodyPoly true base step0 step1 bound x ys) x
        (.app (.lrn base step0 step1 bound) (Fin.cases x ys))
        (minTerm (.app step1 (Fin.cases x (Fin.cases (.app (.lrn base step0 step1 bound)
          (Fin.cases (halfTerm x) ys)) ys))) (.app bound (Fin.cases x ys)))

/-- Constructive `G_1^*` compilation of every `PV1EqAxData` defining equation of Cobham `PV₁`. -/
def g1StarB_pv1EqAxData {ctx : Nat} {m : Fin ctx → Nat}
    (env : ∀ i : Fin ctx, BitVecQ (m i)) (hA : ∀ i, BitVecAtom (env i))
    {M : Nat} (hM : maxBitBound m ≤ M)
    {φ : PV1QFFormula false ctx} (d : PV1EqAxData ctx φ) (Γ Δ : List QForm) :
    GStarBounded 1 Γ (translateBussFormPol true m env (ofPV1QF φ) :: Δ)
      (polyCost ((pv1EqAxPoly d).eval M) Γ Δ) :=
  match d with
  | .zeroAx args => g1StarB_pv1Eq_zeroAx env hA hM args Γ Δ
  | .projAx i args => g1StarB_pv1Eq_projAx env hA hM i args Γ Δ
  | .halfS0 t => g1StarB_pv1Eq_halfS0 env hA hM t Γ Δ
  | .halfS1 t => g1StarB_pv1Eq_halfS1 env hA hM t Γ Δ
  | .condZero t e => g1StarB_pv1Eq_condZero env hA hM t e Γ Δ
  | .condNz c t e => g1StarB_pv1Eq_condNz env hA hM c t e Γ Δ
  | .eqBTrue t₁ t₂ => g1StarB_pv1Eq_eqBTrue env hA hM t₁ t₂ Γ Δ
  | .eqBFalse t₁ t₂ => g1StarB_pv1Eq_eqBFalse env hA hM t₁ t₂ Γ Δ
  | .leBTrue t₁ t₂ => g1StarB_pv1Eq_leBTrue env hA hM t₁ t₂ Γ Δ
  | .leBFalse t₁ t₂ => g1StarB_pv1Eq_leBFalse env hA hM t₁ t₂ Γ Δ
  | .compAx g hs args => g1StarB_pv1Eq_compAx env hA hM g hs args Γ Δ
  | .lrnBase base step0 step1 bound ys =>
      g1StarB_pv1Eq_lrnBase env hA hM base step0 step1 bound ys Γ Δ
  | .lrnStepEven base step0 step1 bound x ys =>
      g1StarB_pv1Eq_lrnStepEven env hA hM base step0 step1 bound x ys Γ Δ
  | .lrnStepOdd base step0 step1 bound x ys =>
      g1StarB_pv1Eq_lrnStepOdd env hA hM base step0 step1 bound x ys Γ Δ

/-! ## Section 2: `G_1^*` Order/Disjunction Bridges, `addBvMin` Order Laws, & Core `BussBasicAx` -/

/-- Extended `LeChain` for `compileLeCircuit m env t₁ t₂` up to any `N ≥ max W₁ W₂`. -/
def leChain_compileLe {ctx : Nat} (m : Fin ctx → Nat) (env : ∀ i : Fin ctx, BitVecQ (m i))
    (t₁ t₂ : PV1Term false ctx) (N : Nat)
    (hN : Nat.max (termWidth m t₁) (termWidth m t₂) ≤ N) (b : Nat) (Γ : List QForm)
    (hDef : ∀ φ ∈ circuitDefList (compileLeCircuit m env t₁ t₂).1 b, φ ∈ Γ) :
    LeChain Γ
      (circuitBitVec b (compileTerm QCircuit.empty m env t₁).wires)
      (circuitBitVec b (compileTerm (compileTerm QCircuit.empty m env t₁).circuit m env t₂).wires)
      N 9000 :=
  let r₁ := compileTerm QCircuit.empty m env t₁
  let r₂ := compileTerm r₁.circuit m env t₂
  let hSz := r₁.circuit.size_le_of_extends r₂.ext
  let eLe : (addBvLeFlex r₂.circuit r₁.wires r₂.wires
      (fun j => Nat.lt_of_lt_of_le (r₁.lt j) hSz) r₂.lt).circuit.Extends
      (compileLeCircuit m env t₁ t₂).1 := ⟨[], rfl⟩
  ((leChain_addBvLeFlex r₁.wires r₂.wires (fun j => Nat.lt_of_lt_of_le (r₁.lt j) hSz) r₂.lt
    eLe b Γ hDef).extend (Nat.le_refl _) N hN).monoP (Nat.le_of_ble_eq_true rfl)

/-- The top wire of `leChain_compileLe` equals `.fvar (b + (compileLeCircuit m env t₁ t₂).2)`. -/
@[simp] theorem leChain_compileLe_wire_top {ctx : Nat} (m : Fin ctx → Nat)
    (env : ∀ i : Fin ctx, BitVecQ (m i)) (t₁ t₂ : PV1Term false ctx) (N : Nat)
    (hN : Nat.max (termWidth m t₁) (termWidth m t₂) ≤ N) (b : Nat) (Γ : List QForm)
    (hDef : ∀ φ ∈ circuitDefList (compileLeCircuit m env t₁ t₂).1 b, φ ∈ Γ) :
    (leChain_compileLe m env t₁ t₂ N hN b Γ hDef).wire N =
      .fvar (b + (compileLeCircuit m env t₁ t₂).2) := by
  have hm : N.min ((termWidth m t₁).max (termWidth m t₂)) =
      (termWidth m t₁).max (termWidth m t₂) := by
    simp only [Nat.min_def]
    split <;> omega
  dsimp only [leChain_compileLe, LeChain.monoP, LeChain.extend]
  rw [hm]
  rfl

/-- Polynomial `polyCost` envelope for `g1StarB_proveLeR`. -/
def proveLePoly {ctx : Nat} (pBody : PolyBound) (t₁ t₂ : PV1Term false ctx) : PolyBound :=
  (pBody.add ((PolyBound.const 16).mul (atomDualPoly t₁ t₂))).add (PolyBound.const 500)

/-- Pure `Nat` budget collapse helper for `g1StarB_proveLeR` (zero circuits in scope). -/
theorem proveLePoly_arith (cs ml P2 qd M : Nat) (pBody aD : PolyBound)
    (hSz : cs ≤ aD.eval M) (hLf : ml ≤ 1) (hQd : qd ≤ cs * (2 * ml + 9))
    (hP2 : P2 + 60 ≤ aD.eval M) (Γ Δ E : List QForm) (w : QForm)
    (hEL : E.length = cs) (hEQ : qListSize E ≤ qd) (hwSz : qSize w = 1) :
    polyCost (pBody.eval M) (E ++ Γ) (w :: Δ) + polyCost P2 Γ Δ ≤
      polyCost
        (((pBody.add ((PolyBound.const 16).mul aD)).add (PolyBound.const 500)).eval M) Γ Δ := by
  have hQdLe : qd ≤ 11 * aD.eval M := by
    have hm := Nat.mul_le_mul hSz (by omega : 2 * ml + 9 ≤ 11)
    rw [Nat.mul_comm (aD.eval M) 11] at hm
    exact Nat.le_trans hQd hm
  have hCol := polyCost_collapse_ext (pBody.eval M) P2
    (aD.eval M + 1) (11 * aD.eval M + 1) Γ Δ E [w]
    (by simp only [List.length_singleton, hEL]; omega)
    (by simp only [qListSize, hwSz]; omega)
  refine Nat.le_trans hCol (polyCost_mono ?_ Γ Δ)
  have ha1 := PolyBound.le_eval_add pBody ((PolyBound.const 16).mul aD) M
  have ha2 := PolyBound.le_eval_add (pBody.add ((PolyBound.const 16).mul aD))
    (PolyBound.const 500) M
  have hmD : 16 * aD.eval M ≤ ((PolyBound.const 16).mul aD).eval M := by
    rw [PolyBound.eval_mul, PolyBound.eval_const]; omega
  simp only [PolyBound.eval_const] at ha2
  clear hCol hQdLe hQd hSz hEL hEQ hwSz
  omega

/-- High-level `G_1^*` inequality prover: packs `compileLeCircuit` via `g1StarB_packSigmaR_auto`
from a `G_0^*` wire proof of `.fvar (b + (compileLeCircuit m env t₁ t₂).2)`. -/
def g1StarB_proveLeR {ctx : Nat} {m : Fin ctx → Nat}
    (env : ∀ i : Fin ctx, BitVecQ (m i)) (hA : ∀ i, BitVecAtom (env i))
    {M : Nat} (hM : maxBitBound m ≤ M)
    (t₁ t₂ : PV1Term false ctx) (pBody : PolyBound) (Γ Δ : List QForm)
    (hBody : ∀ (b : Nat) {Γ' Δ' : List QForm},
      (∀ a ∈ Γ, a ∈ Γ') →
      (∀ φ ∈ circuitDefList (compileLeCircuit m env t₁ t₂).1 b, φ ∈ Γ') →
      GStarBounded 0 Γ' (.fvar (b + (compileLeCircuit m env t₁ t₂).2) :: Δ')
        (polyCost (pBody.eval M) Γ' Δ')) :
    GStarBounded 1 Γ (translateBussFormPol true m env (.le t₁ t₂) :: Δ)
      (polyCost ((proveLePoly pBody t₁ t₂).eval M) Γ Δ) :=
  let hSpec := compileLeCircuit_spec (fun _ => false) m env (fun i => bitVecQFree_of_atom (hA i)) t₁ t₂
  let b := freshBase (compileLeCircuit m env t₁ t₂).1 Γ Δ
  let dG0 := (hBody b (fun _ ha => List.mem_append_right _ ha)
    (fun _ hφ => List.mem_append_left _ hφ)).mono (polyCost_mono_consR _ _ Δ _)
  let dPack := g1StarB_packSigmaR_auto
    (compileLeCircuit m env t₁ t₂).1 (compileLeCircuit m env t₁ t₂).2 Γ Δ _ hSpec.1 hSpec.2.2.1
    (dG0.monoRank (Nat.zero_le 1))
  let hb := atomDualPoly_bounds (compileLeCircuit m env t₁ t₂).1.size
    (compileLeCircuit m env t₁ t₂).1.maxLeafSize (atomCircuitPoly t₁ t₂) M
    (Nat.le_trans hSpec.2.1 ((atomCircuitPoly t₁ t₂).eval_mono hM))
    (Nat.le_trans hSpec.2.2.2.2.1 (envMaxQSize_of_atom m env hA))
  dPack.mono (proveLePoly_arith
    (compileLeCircuit m env t₁ t₂).1.size (compileLeCircuit m env t₁ t₂).1.maxLeafSize
    (circuitPackBudget (compileLeCircuit m env t₁ t₂).1)
    (qListSize (circuitDefList (compileLeCircuit m env t₁ t₂).1 b)) M
    pBody (atomDualPoly t₁ t₂) hb.2.2.2
    (Nat.le_trans hSpec.2.2.2.2.1 (envMaxQSize_of_atom m env hA))
    (qListSize_circuitDefListAux_le b (compileLeCircuit m env t₁ t₂).1.gatesRev)
    hb.1 Γ Δ (circuitDefList (compileLeCircuit m env t₁ t₂).1 b)
    (.fvar (b + (compileLeCircuit m env t₁ t₂).2))
    (circuitDefListAux_length b (compileLeCircuit m env t₁ t₂).1.gatesRev)
    (Nat.le_refl _) rfl)

/-- Right disjunction introduction `.orR` in `G_r^*` with `polyCost` accounting. -/
def gStarB_orR_poly {r : Nat} {Γ Δ : List QForm} (A B : QForm) {P : Nat} (ASz BSz : Nat)
    (hA : qSize A ≤ ASz) (hB : qSize B ≤ BSz)
    (d : GStarBounded r Γ (A :: B :: Δ) (polyCost P Γ (A :: B :: Δ))) :
    GStarBounded r Γ (.or A B :: Δ) (polyCost (P + 2 * ASz + 2 * BSz + 12) Γ Δ) :=
  ⟨.orR A B d.proof, by
    have hd := d.size_le
    let P' := P + 2 * ASz + 2 * BSz + 12
    have hSeq : seqSize Γ (.or A B :: Δ) ≤ polyCost (ASz + BSz + 4) Γ Δ := by
      have hs := seqSize_le_polyCost Γ (.or A B :: Δ)
      have he := polyCost_ext (P₁ := 1) (P₂ := ASz + BSz + 4) (K := 1) (Q := ASz + BSz + 1)
        Γ Δ [] [.or A B]
        (by simp) (by simp only [qListSize, qSize]; omega) (by omega) (by omega)
      simp only [List.nil_append, List.cons_append] at he
      exact Nat.le_trans hs (Nat.le_trans he (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))))
    have hSub := polyCost_add_ext (P₁ := ASz + BSz + 4) (P₂ := P) (P := P')
      (K₁ := 0) (Q₁ := 0) (K₂ := 2) (Q₂ := ASz + BSz) Γ Δ [] [] [] [A, B]
      (by simp) (by simp [qListSize])
      (by simp) (by simp only [qListSize]; omega)
      (by dsimp only [P']; omega) (by dsimp only [P']; omega)
      (by dsimp only [P']; omega) (by dsimp only [P']; omega) (by dsimp only [P']; omega)
    simp only [List.nil_append, List.cons_append] at hSub
    dsimp only [gStarSize]
    exact Nat.le_trans (Nat.add_le_add hSeq hd) hSub⟩

/-- Wrap `g1Star_circuitPi_to_circuitSigma` in `GStarBounded 1` with `polyCost` envelope. -/
def g1StarB_circuitPi_to_Sigma_poly (c : QCircuit) (outWire : Nat) (Γ Δ : List QForm)
    (hout : outWire < c.size) (hqf : c.inputsQFree = true) :
    GStarBounded 1 (circuitPi c outWire :: Γ) (circuitSigma c outWire :: Δ)
      (polyCost (100 * (c.size + 1) * (2 * c.maxLeafSize + 20) + 200)
        (circuitPi c outWire :: Γ) (circuitSigma c outWire :: Δ)) :=
  ⟨g1Star_circuitPi_to_circuitSigma c outWire Γ Δ hout hqf, by
    have h0 := g1Star_circuitPi_to_circuitSigma_size c outWire Γ Δ hout hqf
    let K := (c.size + 1) * (2 * c.maxLeafSize + 20)
    let P := 100 * (c.size + 1) * (2 * c.maxLeafSize + 20) + 200
    have hcs : c.size ≤ K :=
      Nat.le_trans (Nat.le_succ c.size)
        (Nat.le_mul_of_pos_right (c.size + 1) (by omega : 0 < 2 * c.maxLeafSize + 20))
    have hKP : K ≤ P := by
      have h1 : K ≤ 100 * K := Nat.le_mul_of_pos_left K (Nat.le_of_ble_eq_true rfl)
      have hEq : 100 * K = 100 * (c.size + 1) * (2 * c.maxLeafSize + 20) := by
        dsimp only [K]; ac_rfl
      rw [hEq] at h1
      exact Nat.le_trans h1 (Nat.le_add_right _ 200)
    have h100P : 100 ≤ P :=
      Nat.le_trans (Nat.le_of_ble_eq_true rfl : 100 ≤ 200) (Nat.le_add_left 200 _)
    have hLen : (c.size + Γ.length + Δ.length + 12) ^ 2 ≤
        ((circuitPi c outWire :: Γ).length + (circuitSigma c outWire :: Δ).length + P + 20) ^ 2 :=
      Nat.pow_le_pow_left (by
        simp only [List.length_cons]
        clear h100P h0
        omega) 2
    have hSeq : seqSize Γ Δ + K ≤
        seqSize (circuitPi c outWire :: Γ) (circuitSigma c outWire :: Δ) + P + 20 := by
      simp only [seqSize, qListSize]
      clear h100P hLen h0
      omega
    refine Nat.le_trans h0 ?_
    dsimp only [polyCost]
    exact Nat.le_trans
      (Nat.mul_le_mul (Nat.mul_le_mul_left 100 hLen) hSeq)
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h100P))⟩

/-- Wrap `g1Star_circuitSigma_to_circuitPi` in `GStarBounded 1` with `polyCost` envelope. -/
def g1StarB_circuitSigma_to_Pi_poly (c : QCircuit) (outWire : Nat) (Γ Δ : List QForm)
    (hout : outWire < c.size) (hqf : c.inputsQFree = true) :
    GStarBounded 1 (circuitSigma c outWire :: Γ) (circuitPi c outWire :: Δ)
      (polyCost (5200 * (c.size + 1) * (120 * c.maxLeafSize + 75) + 5200)
        (circuitSigma c outWire :: Γ) (circuitPi c outWire :: Δ)) :=
  ⟨g1Star_circuitSigma_to_circuitPi c outWire Γ Δ hout hqf, by
    have h0 := g1Star_circuitSigma_to_circuitPi_size c outWire Γ Δ hout hqf
    let K := (c.size + 1) * (120 * c.maxLeafSize + 75)
    let P := 5200 * (c.size + 1) * (120 * c.maxLeafSize + 75) + 5200
    have hcs : c.size ≤ K :=
      Nat.le_trans (Nat.le_succ c.size)
        (Nat.le_mul_of_pos_right (c.size + 1) (by omega : 0 < 120 * c.maxLeafSize + 75))
    have hKP : K ≤ P := by
      have h1 : K ≤ 5200 * K := Nat.le_mul_of_pos_left K (Nat.le_of_ble_eq_true rfl)
      have hEq : 5200 * K = 5200 * (c.size + 1) * (120 * c.maxLeafSize + 75) := by
        dsimp only [K]; ac_rfl
      rw [hEq] at h1
      exact Nat.le_trans h1 (Nat.le_add_right _ 5200)
    have h5200P : 5200 ≤ P := Nat.le_add_left 5200 _
    have hLen : (c.size + Γ.length + Δ.length + 12) ^ 2 ≤
        ((circuitSigma c outWire :: Γ).length + (circuitPi c outWire :: Δ).length + P + 20) ^ 2 :=
      Nat.pow_le_pow_left (by
        simp only [List.length_cons]
        clear h5200P h0
        omega) 2
    have hSeq : seqSize Γ Δ + K ≤
        seqSize (circuitSigma c outWire :: Γ) (circuitPi c outWire :: Δ) + P + 20 := by
      simp only [seqSize, qListSize]
      clear h5200P hLen h0
      omega
    refine Nat.le_trans h0 ?_
    dsimp only [polyCost]
    exact Nat.le_trans
      (Nat.mul_le_mul (Nat.mul_le_mul_left 5200 hLen) hSeq)
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h5200P))⟩

/-- Excluded middle `⊢ circuitSigma c w ∨ ¬(circuitPi c w)` in `G_1^*` for any quantifier-free
Boolean circuit `c`. -/
def g1StarB_circuit_lem (c : QCircuit) (outWire : Nat) (Γ Δ : List QForm)
    (hout : outWire < c.size) (hqf : c.inputsQFree = true) (DSz : Nat)
    (hSigSz : qSize (circuitSigma c outWire) ≤ DSz)
    (hPiSz : qSize (circuitPi c outWire) ≤ DSz)
    (hLeaf : c.maxLeafSize ≤ 1) (hCs : c.size ≤ DSz) :
    GStarBounded 1 Γ (.or (circuitSigma c outWire) (.neg (circuitPi c outWire)) :: Δ)
      (polyCost (3000 * DSz + 5000) Γ Δ) := by
  let S := circuitSigma c outWire
  let P := circuitPi c outWire
  let d0 := g1StarB_circuitPi_to_Sigma_poly c outWire Γ Δ hout hqf
  let d1 : GStarBounded 1 (P :: Γ) (S :: Δ) (polyCost (2500 * (DSz + 1) + 300) (P :: Γ) Δ) :=
    (d0.mono (polyCost_mono (by
      have hm : (c.size + 1) * (2 * c.maxLeafSize + 20) ≤ (DSz + 1) * 22 :=
        Nat.mul_le_mul (Nat.add_le_add_right hCs 1) (by omega)
      have hL : 100 * (c.size + 1) * (2 * c.maxLeafSize + 20) ≤ 2400 * (DSz + 1) := by
        rw [Nat.mul_assoc 100 (c.size + 1) _]
        refine Nat.le_trans (Nat.mul_le_mul_left 100 hm) ?_
        rw [← Nat.mul_assoc, Nat.mul_comm 100 (DSz + 1), Nat.mul_assoc,
          Nat.mul_comm 2400 (DSz + 1)]
        exact Nat.mul_le_mul_left (DSz + 1) (Nat.le_of_ble_eq_true rfl)
      exact Nat.add_le_add_right hL 200) (P :: Γ) (S :: Δ))).dropRPoly hSigSz
      |>.mono (polyCost_mono (by
        have hSub : 2 * DSz ≤ 100 * (DSz + 1) :=
          Nat.le_trans (Nat.mul_le_mul_left 2 (Nat.le_succ DSz))
            (Nat.mul_le_mul_right (DSz + 1) (Nat.le_of_ble_eq_true rfl))
        have hs : 2400 * (DSz + 1) + 100 * (DSz + 1) = 2500 * (DSz + 1) := by
          rw [← Nat.add_mul]
        have hc : (200 : Nat) + 2 ≤ 300 := Nat.le_of_ble_eq_true rfl
        exact (fun (X Y Z C2 C3 : Nat) (h1 : 2 * DSz ≤ Y) (h2 : X + Y = Z) (h3 : C2 + 2 ≤ C3) =>
          (by clear hs hc hSub d0 S P hout hqf hSigSz hPiSz hLeaf hCs; omega :
            (X + C2) + DSz + 2 ≤ Z + C3))
          (2400 * (DSz + 1)) (100 * (DSz + 1)) (2500 * (DSz + 1)) 200 300 hSub hs hc) (P :: Γ) Δ)
  let dNR : GStarProof 1 Γ (S :: .neg P :: Δ) :=
    .exchangeR (Δ₁ := []) (.neg P) S (.negR P d1.proof)
  let d2 : GStarBounded 1 Γ (S :: .neg P :: Δ)
      (polyCost (2500 * (DSz + 1) + 4 * DSz + 600) Γ (S :: .neg P :: Δ)) :=
    ⟨dNR, by
      have hd1 := d1.size_le
      let PB := 2500 * (DSz + 1) + 300
      let PT := 2500 * (DSz + 1) + 4 * DSz + 600
      have hS1 : seqSize Γ (S :: .neg P :: Δ) + seqSize Γ (.neg P :: S :: Δ) ≤
          polyCost 4 Γ (S :: .neg P :: Δ) := by
        have hEq : seqSize Γ (.neg P :: S :: Δ) = seqSize Γ (S :: .neg P :: Δ) := by
          clear hd1 PB PT; simp only [seqSize, qListSize]; omega
        rw [hEq]
        dsimp only [polyCost]
        have hA : 1 ≤ (Γ.length + (S :: .neg P :: Δ).length + 4 + 20) ^ 2 :=
          one_le_sq_add20 _
        have h2 : seqSize Γ (S :: .neg P :: Δ) + seqSize Γ (S :: .neg P :: Δ) ≤
            4 * (seqSize Γ (S :: .neg P :: Δ) + 4 + 20) := by
          clear hd1 PB PT hA hEq; omega
        exact Nat.le_trans h2 (by
          have hm := Nat.mul_le_mul_right (seqSize Γ (S :: .neg P :: Δ) + 4 + 20)
            (Nat.le_mul_of_pos_right 4 hA)
          simpa only [Nat.mul_assoc] using hm)
      have h4PT : 4 + 0 ≤ PT :=
        Nat.le_trans (Nat.le_of_ble_eq_true rfl : 4 + 0 ≤ 600) (Nat.le_add_left 600 _)
      have hPB1 : PB + 1 ≤ PT :=
        (fun (Z C3 C6 : Nat) (h : C3 + 1 ≤ C6) =>
          (by clear hd1 hS1 h4PT PB PT dNR d1 d0; omega : (Z + C3) + 1 ≤ Z + 4 * DSz + C6))
          (2500 * (DSz + 1)) 300 600 (Nat.le_of_ble_eq_true rfl)
      have hPBD : PB + DSz ≤ PT :=
        (fun (Z C3 C6 : Nat) (h : C3 ≤ C6) =>
          (by clear hd1 hS1 h4PT hPB1 PB PT dNR d1 d0; omega : (Z + C3) + DSz ≤ Z + 4 * DSz + C6))
          (2500 * (DSz + 1)) 300 600 (Nat.le_of_ble_eq_true rfl)
      have hSumP : 4 + PB ≤ PT :=
        (fun (Z C3 C6 : Nat) (h : 4 + C3 ≤ C6) =>
          (by clear hd1 hS1 h4PT hPB1 hPBD PB PT dNR d1 d0; omega : 4 + (Z + C3) ≤ Z + 4 * DSz + C6))
          (2500 * (DSz + 1)) 300 600 (Nat.le_of_ble_eq_true rfl)
      have hSub := polyCost_add_ext (P₁ := 4) (P₂ := PB) (P := PT)
        (K₁ := 0) (Q₁ := 0) (K₂ := 1) (Q₂ := DSz)
        Γ (S :: .neg P :: Δ) [] [] [P] []
        (by simp) (by simp [qListSize]) (by simp)
        (by dsimp only [P]; clear hd1 PB PT hS1 h4PT hPB1 hPBD hSumP dNR d1 d0; simp only [qListSize]; omega)
        h4PT h4PT hPB1 hPBD hSumP
      simp only [List.nil_append, List.cons_append] at hSub
      have hd1R : polyCost PB (P :: Γ) Δ ≤ polyCost PB (P :: Γ) (S :: .neg P :: Δ) := by
        dsimp only [polyCost]
        exact Nat.mul_le_mul
          (Nat.mul_le_mul_left PB (Nat.pow_le_pow_left
            (Nat.add_le_add_right (Nat.add_le_add_right
              (Nat.add_le_add_left (by simp only [List.length_cons]; omega) _) PB) 20) 2))
          (Nat.add_le_add_right (Nat.add_le_add_right
            (by clear hd1 PB PT hSub hS1 h4PT hPB1 hPBD hSumP dNR d1 d0; simp only [seqSize, qListSize]; omega)
            PB) 20)
      dsimp only [dNR, gStarSize]
      rw [← Nat.add_assoc]
      exact Nat.le_trans (Nat.add_le_add hS1 (Nat.le_trans hd1 hd1R)) hSub⟩
  exact (gStarB_orR_poly S (.neg P) DSz (DSz + 1) hSigSz
    (by dsimp only [P]; simp only [qSize]; omega) d2).mono
    (polyCost_mono (by
      rw [Nat.mul_add 2500 DSz 1, Nat.mul_add 2 DSz 1]
      have h1 : 2500 * DSz + 4 * DSz + 2 * DSz + 2 * DSz = 2508 * DSz := by
        simp only [← Nat.add_mul]
      have h2 : 2508 * DSz ≤ 3000 * DSz := Nat.mul_le_mul_right DSz (Nat.le_of_ble_eq_true rfl)
      have h3 : 2500 * 1 + 600 + 2 * 1 + 12 ≤ 5000 := Nat.le_of_ble_eq_true rfl
      exact (fun (A B C D E F : Nat)
          (u1 : A + 4 * DSz + 2 * DSz + 2 * DSz = B)
          (u2 : B ≤ C) (u3 : D + E + 2 * 1 + 12 ≤ F) =>
        (by clear h3 h2 h1 d2 dNR d1 d0 S P hout hqf hSigSz hPiSz hLeaf hCs; omega :
          (A + D + 4 * DSz + E) + 2 * DSz + (2 * DSz + 2 * 1) + 12 ≤ C + F))
        (2500 * DSz) (2508 * DSz) (3000 * DSz) (2500 * 1) 600 5000 h1 h2 h3) Γ Δ)

/-- Polynomial `polyCost` envelope for conditional atomic inequality `(l₁ ≤ l₂) → (r₁ ≤ r₂)`. -/
def impAtomLePoly {ctx : Nat} (pBody : PolyBound) (l₁ l₂ r₁ r₂ : PV1Term false ctx) : PolyBound :=
  ((unpackAtomPoly (proveLePoly pBody r₁ r₂) l₁ l₂).add
    ((atomDualPoly l₁ l₂).add ((PolyBound.const 2).mul (atomDualPoly r₁ r₂)))).add
    (PolyBound.const 20)

/-- High-level `G_1^*` combinator for `(l₁ ≤ l₂) → (r₁ ≤ r₂)`. -/
def g1StarB_proveImpLeLeR {ctx : Nat} {m : Fin ctx → Nat}
    (env : ∀ i : Fin ctx, BitVecQ (m i)) (hA : ∀ i, BitVecAtom (env i))
    {M : Nat} (hM : maxBitBound m ≤ M)
    (l₁ l₂ r₁ r₂ : PV1Term false ctx) (pBody : PolyBound) (Γ Δ : List QForm)
    (hBody : ∀ (bL bR : Nat) {Γ' Δ' : List QForm},
      .fvar (bL + (compileLeCircuit m env l₁ l₂).2) ∈ Γ' →
      (∀ φ ∈ circuitDefList (compileLeCircuit m env l₁ l₂).1 bL, φ ∈ Γ') →
      (∀ φ ∈ circuitDefList (compileLeCircuit m env r₁ r₂).1 bR, φ ∈ Γ') →
      GStarBounded 0 Γ' (.fvar (bR + (compileLeCircuit m env r₁ r₂).2) :: Δ')
        (polyCost (pBody.eval M) Γ' Δ')) :
    GStarBounded 1 Γ
      (translateBussFormPol true m env (.impl (.le l₁ l₂) (.le r₁ r₂)) :: Δ)
      (polyCost ((impAtomLePoly pBody l₁ l₂ r₁ r₂).eval M) Γ Δ) :=
  let hSzL := (qSize_atomPol_le_dualPoly hA hM false l₁ l₂).2
  let hSzR := (qSize_atomPol_le_dualPoly hA hM true r₁ r₂).2
  let dLe := (g1StarB_proveLeR env hA hM r₁ r₂ pBody
    (.fvar (freshBase (compileLeCircuit m env l₁ l₂).1 Γ
        (translateBussFormPol true m env (.le r₁ r₂) :: Δ) +
        (compileLeCircuit m env l₁ l₂).2) ::
      (circuitDefList (compileLeCircuit m env l₁ l₂).1
        (freshBase (compileLeCircuit m env l₁ l₂).1 Γ
          (translateBussFormPol true m env (.le r₁ r₂) :: Δ)) ++ Γ))
    Δ
    (fun bR {_ _} hSubL hDefR =>
      hBody _ bR (hSubL _ List.mem_cons_self)
        (fun _ hφ => hSubL _ (List.mem_cons_of_mem _ (List.mem_append_left _ hφ)))
        hDefR)).mono (polyCost_mono_consR _ _ Δ (translateBussFormPol true m env (.le r₁ r₂)))
  let dUn := g1StarB_unpackLeFalseL env hA hM l₁ l₂ (proveLePoly pBody r₁ r₂) Γ
    (translateBussFormPol true m env (.le r₁ r₂) :: Δ) dLe
  (gStarB_impR_polyR
    (translateBussFormPol false m env (.le l₁ l₂))
    (translateBussFormPol true m env (.le r₁ r₂))
    ((atomDualPoly l₁ l₂).eval M + 1) ((atomDualPoly r₁ r₂).eval M)
    (Nat.le_trans hSzL (Nat.le_succ _)) hSzR dUn).mono
    (impAtomEqPoly_arith M _ _ (unpackAtomPoly (proveLePoly pBody r₁ r₂) l₁ l₂)
      (atomDualPoly l₁ l₂) (atomDualPoly r₁ r₂) (Nat.le_refl _) (Nat.le_refl _))

/-- Polynomial `polyCost` envelope for `((a₁ ≤ a₂) ∧ (b₁ ≤ b₂)) → C` with RHS envelope `pR`. -/
def impConjLeWrapperPoly {ctx : Nat} (pR : PolyBound) (a₁ a₂ b₁ b₂ r₁ r₂ : PV1Term false ctx) :
    PolyBound :=
  let pU2 := unpackAtomPoly pR b₁ b₂
  let pU1 := unpackAtomPoly (pU2.add (PolyBound.const 40)) a₁ a₂
  ((pU1.add (((PolyBound.const 2).mul (atomDualPoly a₁ a₂)).add
    ((PolyBound.const 2).mul (atomDualPoly b₁ b₂)))).add
    ((PolyBound.const 2).mul (atomDualPoly r₁ r₂))).add (PolyBound.const 100)

/-- Pure `Nat` budget collapse for `impConjLeWrapperPoly`. -/
theorem impConjLeWrapper_arith (M ASz BSz RSz : Nat) (pU1 aA aB aR : PolyBound)
    (hA : ASz ≤ aA.eval M + 1) (hB : BSz ≤ aB.eval M + 1) (hR : RSz ≤ aR.eval M)
    {Γ Δ : List QForm} :
    polyCost ((pU1.eval M + ASz + BSz + 10) + (ASz + BSz + 1) + 2 * RSz + 12) Γ Δ ≤
      polyCost
        ((((pU1.add (((PolyBound.const 2).mul aA).add ((PolyBound.const 2).mul aB))).add
          ((PolyBound.const 2).mul aR)).add (PolyBound.const 100)).eval M) Γ Δ := by
  apply polyCost_mono
  have hmA : 2 * aA.eval M ≤ ((PolyBound.const 2).mul aA).eval M := by
    rw [PolyBound.eval_mul, PolyBound.eval_const]; omega
  have hmB : 2 * aB.eval M ≤ ((PolyBound.const 2).mul aB).eval M := by
    rw [PolyBound.eval_mul, PolyBound.eval_const]; omega
  have hmR : 2 * aR.eval M ≤ ((PolyBound.const 2).mul aR).eval M := by
    rw [PolyBound.eval_mul, PolyBound.eval_const]; omega
  have ha0 := PolyBound.le_eval_add ((PolyBound.const 2).mul aA) ((PolyBound.const 2).mul aB) M
  have ha1 := PolyBound.le_eval_add pU1
    (((PolyBound.const 2).mul aA).add ((PolyBound.const 2).mul aB)) M
  have ha2 := PolyBound.le_eval_add
    (pU1.add (((PolyBound.const 2).mul aA).add ((PolyBound.const 2).mul aB)))
    ((PolyBound.const 2).mul aR) M
  have ha3 := PolyBound.le_eval_add
    ((pU1.add (((PolyBound.const 2).mul aA).add ((PolyBound.const 2).mul aB))).add
      ((PolyBound.const 2).mul aR)) (PolyBound.const 100) M
  simp only [PolyBound.eval_const] at ha3
  omega

/-- Pure `PolyBound` helper `p.eval M + 33 ≤ (p.add (.const 40)).eval M` with zero `let` unfolding. -/
theorem poly_add_40_ge (p : PolyBound) (M : Nat) :
    p.eval M + 33 ≤ (p.add (PolyBound.const 40)).eval M := by
  have h := PolyBound.le_eval_add p (PolyBound.const 40) M
  simp only [PolyBound.eval_const] at h
  omega

/-- Pure `qSize (.and A₁ A₂)` helper with opaque `A₁, A₂, b₁, b₂` (zero circuit `whnf`). -/
theorem qSize_and_le_of_bounds (A₁ A₂ : QForm) (b₁ b₂ : Nat)
    (h1 : qSize A₁ ≤ b₁) (h2 : qSize A₂ ≤ b₂) :
    qSize (.and A₁ A₂) ≤ b₁ + b₂ + 1 := by
  simp only [qSize]; omega

/-- High-level `G_1^*` combinator for `((a₁ ≤ a₂) ∧ (b₁ ≤ b₂)) → (r₁ ≤ r₂)`. -/
def g1StarB_proveImpConjLeLeR {ctx : Nat} {m : Fin ctx → Nat}
    (env : ∀ i : Fin ctx, BitVecQ (m i)) (hA : ∀ i, BitVecAtom (env i))
    {M : Nat} (hM : maxBitBound m ≤ M)
    (a₁ a₂ b₁ b₂ r₁ r₂ : PV1Term false ctx) (pBody : PolyBound) (Γ Δ : List QForm)
    (hBody : ∀ (bA bB bR : Nat) {Γ' Δ' : List QForm},
      .fvar (bA + (compileLeCircuit m env a₁ a₂).2) ∈ Γ' →
      .fvar (bB + (compileLeCircuit m env b₁ b₂).2) ∈ Γ' →
      (∀ φ ∈ circuitDefList (compileLeCircuit m env a₁ a₂).1 bA, φ ∈ Γ') →
      (∀ φ ∈ circuitDefList (compileLeCircuit m env b₁ b₂).1 bB, φ ∈ Γ') →
      (∀ φ ∈ circuitDefList (compileLeCircuit m env r₁ r₂).1 bR, φ ∈ Γ') →
      GStarBounded 0 Γ' (.fvar (bR + (compileLeCircuit m env r₁ r₂).2) :: Δ')
        (polyCost (pBody.eval M) Γ' Δ')) :
    GStarBounded 1 Γ
      (translateBussFormPol true m env (.impl (.conj (.le a₁ a₂) (.le b₁ b₂)) (.le r₁ r₂)) :: Δ)
      (polyCost
        ((impConjLeWrapperPoly (proveLePoly pBody r₁ r₂) a₁ a₂ b₁ b₂ r₁ r₂).eval M) Γ Δ) :=
  let A₁ := translateBussFormPol false m env (.le a₁ a₂)
  let A₂ := translateBussFormPol false m env (.le b₁ b₂)
  let Goal := translateBussFormPol true m env (.le r₁ r₂)
  let cA := (compileLeCircuit m env a₁ a₂).1
  let wA := (compileLeCircuit m env a₁ a₂).2
  let cB := (compileLeCircuit m env b₁ b₂).1
  let wB := (compileLeCircuit m env b₁ b₂).2
  let bA := freshBase cA (A₂ :: Γ) (Goal :: Δ)
  let ΓA := QForm.fvar (bA + wA) :: (circuitDefList cA bA ++ (A₂ :: Γ))
  let ΓASwap := A₂ :: (QForm.fvar (bA + wA) :: circuitDefList cA bA ++ Γ)
  let bB := freshBase cB (QForm.fvar (bA + wA) :: circuitDefList cA bA ++ Γ) (Goal :: Δ)
  let ΓAB := QForm.fvar (bB + wB) ::
    (circuitDefList cB bB ++ (QForm.fvar (bA + wA) :: circuitDefList cA bA ++ Γ))
  let dIn := (g1StarB_proveLeR env hA hM r₁ r₂ pBody ΓAB Δ
    (fun bR {_ _} hSubAB hDefR =>
      hBody bA bB bR
        (hSubAB _ (List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self)))
        (hSubAB _ List.mem_cons_self)
        (fun _ hφ => hSubAB _ (List.mem_cons_of_mem _ (List.mem_append_right _
          (List.mem_cons_of_mem _ (List.mem_append_left _ hφ)))))
        (fun _ hφ => hSubAB _ (List.mem_cons_of_mem _ (List.mem_append_left _ hφ)))
        hDefR)).mono (polyCost_mono_consR _ _ Δ Goal)
  let pU2 := unpackAtomPoly (proveLePoly pBody r₁ r₂) b₁ b₂
  let dUnB : GStarBounded 1 ΓASwap (Goal :: Δ) (polyCost (pU2.eval M) ΓASwap (Goal :: Δ)) :=
    g1StarB_unpackLeFalseL env hA hM b₁ b₂ (proveLePoly pBody r₁ r₂)
      (QForm.fvar (bA + wA) :: circuitDefList cA bA ++ Γ) (Goal :: Δ) dIn
  let dPulled := (dUnB.pullMidLPoly (QForm.fvar (bA + wA) :: circuitDefList cA bA) A₂).mono
    (polyCost_mono (poly_add_40_ge pU2 M) ΓA (Goal :: Δ))
  let dUnA := g1StarB_unpackLeFalseL env hA hM a₁ a₂ (pU2.add (PolyBound.const 40))
    (A₂ :: Γ) (Goal :: Δ) dPulled
  let hSz1 : qSize A₁ ≤ (atomDualPoly a₁ a₂).eval M + 1 :=
    Nat.le_trans (qSize_atomPol_le_dualPoly hA hM false a₁ a₂).2 (Nat.le_succ _)
  let hSz2 : qSize A₂ ≤ (atomDualPoly b₁ b₂).eval M + 1 :=
    Nat.le_trans (qSize_atomPol_le_dualPoly hA hM false b₁ b₂).2 (Nat.le_succ _)
  let hSzR : qSize Goal ≤ (atomDualPoly r₁ r₂).eval M :=
    (qSize_atomPol_le_dualPoly hA hM true r₁ r₂).2
  let dAnd := gStarB_andL_poly A₁ A₂ _ _ hSz1 hSz2 dUnA
  (gStarB_impR_polyR (.and A₁ A₂) Goal _ _
    (qSize_and_le_of_bounds A₁ A₂ _ _ hSz1 hSz2) hSzR dAnd).mono
    (impConjLeWrapper_arith M _ _ _
      (unpackAtomPoly (pU2.add (PolyBound.const 40)) a₁ a₂)
      (atomDualPoly a₁ a₂) (atomDualPoly b₁ b₂) (atomDualPoly r₁ r₂)
      (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _))

/-- High-level `G_1^*` combinator for `((a₁ ≤ a₂) ∧ (b₁ ≤ b₂)) → (r₁ = r₂)`. -/
def g1StarB_proveImpConjLeEqR {ctx : Nat} {m : Fin ctx → Nat}
    (env : ∀ i : Fin ctx, BitVecQ (m i)) (hA : ∀ i, BitVecAtom (env i))
    {M : Nat} (hM : maxBitBound m ≤ M)
    (a₁ a₂ b₁ b₂ r₁ r₂ : PV1Term false ctx) (pBody : PolyBound) (Γ Δ : List QForm)
    (hBv : ∀ (bA bB bR : Nat) {Γ' Δ' : List QForm} (B' : Nat),
      .fvar (bA + (compileLeCircuit m env a₁ a₂).2) ∈ Γ' →
      .fvar (bB + (compileLeCircuit m env b₁ b₂).2) ∈ Γ' →
      (∀ φ ∈ circuitDefList (compileLeCircuit m env a₁ a₂).1 bA, φ ∈ Γ') →
      (∀ φ ∈ circuitDefList (compileLeCircuit m env b₁ b₂).1 bB, φ ∈ Γ') →
      (∀ φ ∈ circuitDefList (compileEqCircuit m env r₁ r₂).1 bR, φ ∈ Γ') →
      GStarBounded 0
        (bvEqList (circuitBitVec bR (compileTerm QCircuit.empty m env r₁).wires)
          (circuitBitVec bR
            (compileTerm (compileTerm QCircuit.empty m env r₁).circuit m env r₂).wires) ++ Γ')
        Δ' B' →
      GStarBounded 0 Γ' Δ' (B' + polyCost (pBody.eval M) Γ' Δ')) :
    GStarBounded 1 Γ
      (translateBussFormPol true m env (.impl (.conj (.le a₁ a₂) (.le b₁ b₂)) (.eq r₁ r₂)) :: Δ)
      (polyCost
        ((impConjLeWrapperPoly (proveEqPoly pBody r₁ r₂) a₁ a₂ b₁ b₂ r₁ r₂).eval M) Γ Δ) :=
  let A₁ := translateBussFormPol false m env (.le a₁ a₂)
  let A₂ := translateBussFormPol false m env (.le b₁ b₂)
  let Goal := translateBussFormPol true m env (.eq r₁ r₂)
  let cA := (compileLeCircuit m env a₁ a₂).1
  let wA := (compileLeCircuit m env a₁ a₂).2
  let cB := (compileLeCircuit m env b₁ b₂).1
  let wB := (compileLeCircuit m env b₁ b₂).2
  let bA := freshBase cA (A₂ :: Γ) (Goal :: Δ)
  let ΓA := QForm.fvar (bA + wA) :: (circuitDefList cA bA ++ (A₂ :: Γ))
  let ΓASwap := A₂ :: (QForm.fvar (bA + wA) :: circuitDefList cA bA ++ Γ)
  let bB := freshBase cB (QForm.fvar (bA + wA) :: circuitDefList cA bA ++ Γ) (Goal :: Δ)
  let ΓAB := QForm.fvar (bB + wB) ::
    (circuitDefList cB bB ++ (QForm.fvar (bA + wA) :: circuitDefList cA bA ++ Γ))
  let dIn := (g1StarB_proveEqR env hA hM r₁ r₂ pBody ΓAB Δ
    (fun bR {_ _} B' hSubAB hDefR dB =>
      hBv bA bB bR B'
        (hSubAB _ (List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self)))
        (hSubAB _ List.mem_cons_self)
        (fun _ hφ => hSubAB _ (List.mem_cons_of_mem _ (List.mem_append_right _
          (List.mem_cons_of_mem _ (List.mem_append_left _ hφ)))))
        (fun _ hφ => hSubAB _ (List.mem_cons_of_mem _ (List.mem_append_left _ hφ)))
        hDefR dB)).mono (polyCost_mono_consR _ _ Δ Goal)
  let pU2 := unpackAtomPoly (proveEqPoly pBody r₁ r₂) b₁ b₂
  let dUnB : GStarBounded 1 ΓASwap (Goal :: Δ) (polyCost (pU2.eval M) ΓASwap (Goal :: Δ)) :=
    g1StarB_unpackLeFalseL env hA hM b₁ b₂ (proveEqPoly pBody r₁ r₂)
      (QForm.fvar (bA + wA) :: circuitDefList cA bA ++ Γ) (Goal :: Δ) dIn
  let dPulled := (dUnB.pullMidLPoly (QForm.fvar (bA + wA) :: circuitDefList cA bA) A₂).mono
    (polyCost_mono (poly_add_40_ge pU2 M) ΓA (Goal :: Δ))
  let dUnA := g1StarB_unpackLeFalseL env hA hM a₁ a₂ (pU2.add (PolyBound.const 40))
    (A₂ :: Γ) (Goal :: Δ) dPulled
  let hSz1 : qSize A₁ ≤ (atomDualPoly a₁ a₂).eval M + 1 :=
    Nat.le_trans (qSize_atomPol_le_dualPoly hA hM false a₁ a₂).2 (Nat.le_succ _)
  let hSz2 : qSize A₂ ≤ (atomDualPoly b₁ b₂).eval M + 1 :=
    Nat.le_trans (qSize_atomPol_le_dualPoly hA hM false b₁ b₂).2 (Nat.le_succ _)
  let hSzR : qSize Goal ≤ (atomDualPoly r₁ r₂).eval M :=
    (qSize_atomPol_le_dualPoly hA hM true r₁ r₂).1
  let dAnd := gStarB_andL_poly A₁ A₂ _ _ hSz1 hSz2 dUnA
  (gStarB_impR_polyR (.and A₁ A₂) Goal _ _
    (qSize_and_le_of_bounds A₁ A₂ _ _ hSz1 hSz2) hSzR dAnd).mono
    (impConjLeWrapper_arith M _ _ _
      (unpackAtomPoly (pU2.add (PolyBound.const 40)) a₁ a₂)
      (atomDualPoly a₁ a₂) (atomDualPoly b₁ b₂) (atomDualPoly r₁ r₂)
      (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _))

/-! ### `addBvMin` Propositional Order Laws (`min_le_left`, `min_le_right`, `min_mono`) -/

/-- Midpoint order dichotomy `u ≤ w → (u ≤ v ∨ v ≤ w)` on three `LeChain`s of equal length `N`. -/
def g0StarB_le_split_mid {W₁ W₂ W₃ N P₁ P₂ P₃ : Nat}
    {u : BitVecQ W₁} {v : BitVecQ W₂} {w : BitVecQ W₃}
    (hu : BitVecAtom u) (hv : BitVecAtom v) (hw : BitVecAtom w) {Γ Δ : List QForm}
    (chUW : LeChain Γ u w N P₁) (chUV : LeChain Γ u v N P₂) (chVW : LeChain Γ v w N P₃) :
    GStarBounded 0 Γ (.imp (chUW.wire N) (.or (chUV.wire N) (chVW.wire N)) :: Δ)
      (polyCost ((N + 1) * (P₁ + P₂ + P₃ + 7100) + P₁ + P₂ + P₃ + 7100) Γ Δ) := by
  let F : Nat → QForm := fun k =>
    .imp (chUW.wire (Nat.min k N)) (.or (chUV.wire (Nat.min k N)) (chVW.wire (Nat.min k N)))
  have hQF : ∀ k, IsQFree (F k) = true := fun k => by
    have h1 := (chUW.wire_atom _ (Nat.min_le_right k N)).1
    have h2 := (chUV.wire_atom _ (Nat.min_le_right k N)).1
    have h3 := (chVW.wire_atom _ (Nat.min_le_right k N)).1
    simp only [F, IsQFree, noQuant, lcQ, Bool.and_eq_true] at h1 h2 h3 ⊢
    exact ⟨⟨h1.1, ⟨h2.1, h3.1⟩⟩, ⟨h1.2, ⟨h2.2, h3.2⟩⟩⟩
  have hSz : ∀ k ≤ N, qSize (F k) ≤ 5 := fun k _ => by
    simp only [F, qSize, (chUW.wire_atom _ (Nat.min_le_right k N)).2,
      (chUV.wire_atom _ (Nat.min_le_right k N)).2,
      (chVW.wire_atom _ (Nat.min_le_right k N)).2]
    exact Nat.le_refl 5
  refine (g0StarB_chainLoop F hQF (P₁ + P₂ + P₃ + 7050) 5 N hSz Γ Δ
    (fun Δ' =>
      have hF0 : F 0 = .imp (chUW.wire 0) (.or (chUV.wire 0) (chVW.wire 0)) := by
        simp only [F, Nat.zero_min]
      (chUV.cutBase (fun _ h => h)
        ((g0StarBRuleR (k := 3) ![chUW.wire 0, chUV.wire 0, chVW.wire 0]
          (fun r => by
            fin_cases r
            · exact (chUW.wire_atom 0 (Nat.zero_le _)).1
            · exact (chUV.wire_atom 0 (Nat.zero_le _)).1
            · exact (chVW.wire_atom 0 (Nat.zero_le _)).1)
          [BoolForm.iff (.var 1) .top] (.imp (.var 0) (.or (.var 1) (.var 2)))
          (qIff (chUV.wire 0) .top :: Γ) Δ' (by decide)
          (fun g hg => by rcases List.mem_singleton.mp hg with rfl; exact List.mem_cons_self)
          1 (Nat.le_refl 1)
          (fun r => by
            fin_cases r
            · exact Nat.le_of_eq (chUW.wire_atom 0 (Nat.zero_le _)).2
            · exact Nat.le_of_eq (chUV.wire_atom 0 (Nat.zero_le _)).2
            · exact Nat.le_of_eq (chVW.wire_atom 0 (Nat.zero_le _)).2)
          (by decide) (by decide)
          ⟨(fun g hg => by rcases List.mem_singleton.mp hg with rfl; decide), by decide⟩).castRPoly
          (by apply congrArg (· :: Δ'); rw [hF0]; rfl))).mono
        (polyCost_mono (by
          have hc : 12 + (400 * 1 + 1000) ≤ 7050 := Nat.le_of_ble_eq_true rfl
          omega) _ _))
    (fun m hm Δ' =>
      have hFm : F m = .imp (chUW.wire m) (.or (chUV.wire m) (chVW.wire m)) := by
        simp only [F, Nat.min_eq_left (Nat.le_of_lt hm)]
      have hFm1 : F (m + 1) = .imp (chUW.wire (m + 1)) (.or (chUV.wire (m + 1)) (chVW.wire (m + 1))) := by
        simp only [F, Nat.min_eq_left (Nat.succ_le_of_lt hm)]
      let sUW := bvLeStepForm (bitAt u m) (bitAt w m) (chUW.wire m)
      let sUV := bvLeStepForm (bitAt u m) (bitAt v m) (chUV.wire m)
      let sVW := bvLeStepForm (bitAt v m) (bitAt w m) (chVW.wire m)
      let qUW := qIff (chUW.wire (m + 1)) sUW
      let qUV := qIff (chUV.wire (m + 1)) sUV
      let qVW := qIff (chVW.wire (m + 1)) sVW
      have hsUW_qf : IsQFree sUW = true :=
        isQFree_bvLeStepForm (isQFree_bitAt hu m) (isQFree_bitAt hw m) (chUW.wire_atom m (Nat.le_of_lt hm)).1
      have hsUV_qf : IsQFree sUV = true :=
        isQFree_bvLeStepForm (isQFree_bitAt hu m) (isQFree_bitAt hv m) (chUV.wire_atom m (Nat.le_of_lt hm)).1
      have hsVW_qf : IsQFree sVW = true :=
        isQFree_bvLeStepForm (isQFree_bitAt hv m) (isQFree_bitAt hw m) (chVW.wire_atom m (Nat.le_of_lt hm)).1
      have hsUW_sz : qSize sUW = 11 :=
        qSize_bvLeStepForm (qSize_bitAt hu m) (qSize_bitAt hw m) (chUW.wire_atom m (Nat.le_of_lt hm)).2
      have hsUV_sz : qSize sUV = 11 :=
        qSize_bvLeStepForm (qSize_bitAt hu m) (qSize_bitAt hv m) (chUV.wire_atom m (Nat.le_of_lt hm)).2
      have hsVW_sz : qSize sVW = 11 :=
        qSize_bvLeStepForm (qSize_bitAt hv m) (qSize_bitAt hw m) (chVW.wire_atom m (Nat.le_of_lt hm)).2
      let midF := QForm.imp sUW (.or sUV sVW)
      have hMidQF : IsQFree midF = true := by
        simp only [midF, IsQFree, noQuant, lcQ, Bool.and_eq_true] at hsUW_qf hsUV_qf hsVW_qf ⊢
        exact ⟨⟨hsUW_qf.1, ⟨hsUV_qf.1, hsVW_qf.1⟩⟩, ⟨hsUW_qf.2, ⟨hsUV_qf.2, hsVW_qf.2⟩⟩⟩
      have hMidSz : qSize midF ≤ 40 := by simp only [midF, qSize, hsUW_sz, hsUV_sz, hsVW_sz]; decide
      (chUW.cutStep hu hw m hm (fun _ h => List.mem_append_right _ h)
        (chUV.cutStep hu hv m hm (fun _ h => List.mem_cons_of_mem _ (List.mem_append_right _ h))
          (chVW.cutStep hv hw m hm
            (fun _ h => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ h)))
            (g0StarBCutPolyGen 40 hMidQF hMidSz
              ((g0StarBRule (k := 6)
                ![bitAt u m, bitAt v m, bitAt w m, chUW.wire m, chUV.wire m, chVW.wire m]
                (fun r => by
                  fin_cases r
                  · exact isQFree_bitAt hu m
                  · exact isQFree_bitAt hv m
                  · exact isQFree_bitAt hw m
                  · exact (chUW.wire_atom m (Nat.le_of_lt hm)).1
                  · exact (chUV.wire_atom m (Nat.le_of_lt hm)).1
                  · exact (chVW.wire_atom m (Nat.le_of_lt hm)).1)
                [.imp (.var 3) (.or (.var 4) (.var 5))]
                (.imp (bvLeStepBF (.var 0) (.var 2) (.var 3))
                  (.or (bvLeStepBF (.var 0) (.var 1) (.var 4)) (bvLeStepBF (.var 1) (.var 2) (.var 5))))
                (qVW :: qUV :: qUW :: (accumList F (m + 1) ++ Γ)) (F (m + 1) :: Δ') (by decide)
                (fun g hg => by
                  rcases List.mem_singleton.mp hg with rfl
                  exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                    (List.mem_append_left _ (by
                      change QForm.imp (chUW.wire m) (.or (chUV.wire m) (chVW.wire m)) ∈ accumList F (m + 1)
                      rw [← hFm]; exact mem_accumList_of_lt F (Nat.lt_succ_self m))))))
                1 (Nat.le_refl 1)
                (fun r => by
                  fin_cases r
                  · exact Nat.le_of_eq (qSize_bitAt hu m)
                  · exact Nat.le_of_eq (qSize_bitAt hv m)
                  · exact Nat.le_of_eq (qSize_bitAt hw m)
                  · exact Nat.le_of_eq (chUW.wire_atom m (Nat.le_of_lt hm)).2
                  · exact Nat.le_of_eq (chUV.wire_atom m (Nat.le_of_lt hm)).2
                  · exact Nat.le_of_eq (chVW.wire_atom m (Nat.le_of_lt hm)).2)
                (by decide) (by decide)
                ⟨(fun g hg => by rcases List.mem_singleton.mp hg with rfl; decide), by decide⟩).castR
                (by rfl))
              ((g0StarBRuleR (k := 6)
                ![chUW.wire (m + 1), chUV.wire (m + 1), chVW.wire (m + 1), sUW, sUV, sVW]
                (fun r => by
                  fin_cases r
                  · exact (chUW.wire_atom (m + 1) (Nat.succ_le_of_lt hm)).1
                  · exact (chUV.wire_atom (m + 1) (Nat.succ_le_of_lt hm)).1
                  · exact (chVW.wire_atom (m + 1) (Nat.succ_le_of_lt hm)).1
                  · exact hsUW_qf
                  · exact hsUV_qf
                  · exact hsVW_qf)
                [BoolForm.iff (.var 0) (.var 3), BoolForm.iff (.var 1) (.var 4),
                 BoolForm.iff (.var 2) (.var 5), .imp (.var 3) (.or (.var 4) (.var 5))]
                (.imp (.var 0) (.or (.var 1) (.var 2)))
                (midF :: qVW :: qUV :: qUW :: (accumList F (m + 1) ++ Γ)) Δ' (by decide)
                (fun g hg => by
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
                  rcases hg with rfl | rfl | rfl | rfl
                  · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_of_mem _ List.mem_cons_self))
                  · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
                  · exact List.mem_cons_of_mem _ List.mem_cons_self
                  · exact List.mem_cons_self)
                11 (by decide)
                (fun r => by
                  fin_cases r
                  · exact Nat.le_trans (Nat.le_of_eq (chUW.wire_atom (m + 1) (Nat.succ_le_of_lt hm)).2) (by decide)
                  · exact Nat.le_trans (Nat.le_of_eq (chUV.wire_atom (m + 1) (Nat.succ_le_of_lt hm)).2) (by decide)
                  · exact Nat.le_trans (Nat.le_of_eq (chVW.wire_atom (m + 1) (Nat.succ_le_of_lt hm)).2) (by decide)
                  · exact Nat.le_of_eq hsUW_sz
                  · exact Nat.le_of_eq hsUV_sz
                  · exact Nat.le_of_eq hsVW_sz)
                (by decide) (by decide)
                ⟨(fun g hg => by
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
                  rcases hg with rfl | rfl | rfl | rfl <;> decide), by decide⟩).castRPoly
                (by apply congrArg (· :: Δ'); rw [hFm1]; rfl)))))).mono
        (polyCost_mono (by
          have hc : (400 * 1 + 1000) + (400 * 11 + 1000) + 40 + 5 + 35 + 35 + 35 ≤ 7050 :=
            Nat.le_of_ble_eq_true rfl
          have hEq : P₁ + (P₂ + (P₃ + ((400 * 1 + 1000) + (400 * 11 + 1000) + 40 + 5) + 35) + 35) + 35 =
              (P₁ + P₂ + P₃) + ((400 * 1 + 1000) + (400 * 11 + 1000) + 40 + 5 + 35 + 35 + 35) := by
            ac_rfl
          rw [hEq]
          exact Nat.add_le_add_left hc _) _ _))).castR
      (by simp only [F, Nat.min_self])
    |>.mono (polyCost_mono (chainLoop_coeff_le3 N (P₁ + P₂ + P₃ + 7050) 5 P₁ P₂ P₃ 7100
      (by
        have hc : 7050 + 3 * 5 + 10 ≤ 7100 := Nat.le_of_ble_eq_true rfl
        have hEq : P₁ + P₂ + P₃ + 7050 + 3 * 5 + 10 = (P₁ + P₂ + P₃) + (7050 + 3 * 5 + 10) := by
          ac_rfl
        rw [hEq]
        exact Nat.add_le_add_left hc _)) Γ Δ)

/-- From `bvEqList u v` in `Γ`, derive `ch.wire N` on any `LeChain Γ u v N PStep` (`leRefl` wrapper). -/
def g0StarB_leRefl_of_bvEq {W₁ W₂ N PStep : Nat} {u : BitVecQ W₁} {v : BitVecQ W₂}
    (hu : BitVecAtom u) (hv : BitVecAtom v) {Γ Δ : List QForm}
    (ch : LeChain Γ u v N PStep) (hEq : ∀ k < Nat.max W₁ W₂, bvBitEq u v k ∈ Γ) :
    GStarBounded 0 Γ (ch.wire N :: Δ)
      (polyCost ((N + 1) * (PStep + 3500) + PStep + 3500) Γ Δ) := by
  let dBody : GStarBounded 0 (bvEqListN u v N ++ Γ) (ch.wire N :: Δ)
      (polyCost ((N + 1) * (PStep + 1460) + PStep + 1460) (bvEqListN u v N ++ Γ) (ch.wire N :: Δ)) :=
    (g0StarB_leRefl hu hv
      (ch.weaken (Γ' := bvEqListN u v N ++ Γ) (fun _ h => List.mem_append_right _ h))
      (fun k hk => List.mem_append_left _ (mem_accumList_of_lt _ hk))).mono
      (polyCost_mono_consR _ _ Δ (ch.wire N))
  let dDrop := dBody.dropAppendLPoly (K := N) (Q := N * 7)
    (Nat.le_of_eq (accumList_length _ N))
    (qListSize_accumList_le _ 7 N (fun k _ => Nat.le_of_eq (qSize_bvBitEq hu hv k)))
  let dExt := (g0StarB_bvEq_extend hu hv N _ hEq dDrop).mono
    ((polyCost_add_self Γ (ch.wire N :: Δ)).trans (polyCost_mono (by
      have h1 : (N + 1) * (PStep + 1460) + N + N * 7 + N * 1409 ≤ (N + 1) * (PStep + 3000) := by
        rw [Nat.mul_add (N + 1) PStep 1460, Nat.mul_add (N + 1) PStep 3000]
        have hSub : (N + 1) * 1460 + N + N * 7 + N * 1409 ≤ (N + 1) * 3000 := by
          have hL : (N + 1) * 1460 + N * 1 + N * 7 + N * 1409 ≤
              (N + 1) * 1460 + (N + 1) * 1 + (N + 1) * 7 + (N + 1) * 1409 :=
            Nat.add_le_add
              (Nat.add_le_add
                (Nat.add_le_add (Nat.le_refl _) (Nat.mul_le_mul_right 1 (Nat.le_succ N)))
                (Nat.mul_le_mul_right 7 (Nat.le_succ N)))
              (Nat.mul_le_mul_right 1409 (Nat.le_succ N))
          have hS : (N + 1) * 1460 + (N + 1) * 1 + (N + 1) * 7 + (N + 1) * 1409 =
              (N + 1) * 2877 := by
            have hc0 : (1460 : Nat) + 1 + 7 + 1409 = 2877 := rfl
            simp only [← Nat.mul_add, hc0]
          rw [Nat.mul_one] at hL
          rw [hS] at hL
          exact Nat.le_trans hL (Nat.mul_le_mul_left (N + 1) (Nat.le_of_ble_eq_true rfl))
        exact (fun (A B C D E F : Nat) (hs : B + C + D + E ≤ F) =>
          (by clear hSub; omega : A + B + C + D + E ≤ A + F))
          ((N + 1) * PStep) ((N + 1) * 1460) N (N * 7) (N * 1409) ((N + 1) * 3000) hSub
      have hC : (1460 : Nat) + 1401 ≤ 3000 := Nat.le_of_ble_eq_true rfl
      exact (fun (A B C D E F G C3 : Nat) (u1 : A + C + D + E ≤ G) (u2 : B + F ≤ C3) =>
        (by clear h1 hC dDrop dBody; omega : ((A + PStep + B) + C + D) + (E + F) ≤ G + PStep + C3))
        ((N + 1) * (PStep + 1460)) 1460 N (N * 7) (N * 1409) 1401 ((N + 1) * (PStep + 3000)) 3000 h1 hC)
      Γ (ch.wire N :: Δ)))
  exact (dExt.dropRPoly (Nat.le_of_eq (ch.wire_atom N (Nat.le_refl N)).2)).mono
    (polyCost_mono (by
      have hm1 : (N + 1) * (PStep + 3000) ≤ (N + 1) * (PStep + 3500) :=
        Nat.mul_le_mul_left (N + 1) (Nat.add_le_add_left (Nat.le_of_ble_eq_true rfl) PStep)
      have hm2 : (3000 : Nat) + 1 + 2 ≤ 3500 := Nat.le_of_ble_eq_true rfl
      rw [Nat.add_assoc ((N + 1) * (PStep + 3000) + PStep) 3000 1,
        Nat.add_assoc ((N + 1) * (PStep + 3000) + PStep) (3000 + 1) 2]
      exact Nat.add_le_add (Nat.add_le_add_right hm1 PStep) hm2) Γ Δ)

/-- Transfer `ch₁.wire N ∈ Γ` to `ch₂.wire N` via `g0StarB_leCongr` when `u₁ = u₂` and `v₁ = v₂`. -/
def g0StarB_leCongr_mp {W₁ W₂ W₃ W₄ N P₁ P₂ : Nat}
    {u₁ : BitVecQ W₁} {v₁ : BitVecQ W₂} {u₂ : BitVecQ W₃} {v₂ : BitVecQ W₄}
    (hu₁ : BitVecAtom u₁) (hv₁ : BitVecAtom v₁) (hu₂ : BitVecAtom u₂) (hv₂ : BitVecAtom v₂)
    {Γ Δ : List QForm}
    (ch₁ : LeChain Γ u₁ v₁ N P₁) (ch₂ : LeChain Γ u₂ v₂ N P₂)
    (h1 : ch₁.wire N ∈ Γ)
    (hU : ∀ k < Nat.max W₁ W₃, bvBitEq u₁ u₂ k ∈ Γ)
    (hV : ∀ k < Nat.max W₂ W₄, bvBitEq v₁ v₂ k ∈ Γ) :
    GStarBounded 0 Γ (ch₂.wire N :: Δ)
      (polyCost ((N + 1) * (P₁ + P₂ + 12000) + P₁ + P₂ + 12000) Γ Δ) := by
  let ΓU := bvEqListN u₁ u₂ N ++ Γ
  let ΓUV := bvEqListN v₁ v₂ N ++ ΓU
  let qI := qIff (ch₁.wire N) (ch₂.wire N)
  have h1QF := (ch₁.wire_atom N (Nat.le_refl N)).1
  have h2QF := (ch₂.wire_atom N (Nat.le_refl N)).1
  have h1Sz := (ch₁.wire_atom N (Nat.le_refl N)).2
  have h2Sz := (ch₂.wire_atom N (Nat.le_refl N)).2
  let dC := g0StarB_leCongr hu₁ hv₁ hu₂ hv₂
    (ch₁.weaken (Γ' := ΓUV) (fun _ h => List.mem_append_right _ (List.mem_append_right _ h)))
    (ch₂.weaken (Γ' := ΓUV) (fun _ h => List.mem_append_right _ (List.mem_append_right _ h)))
    (fun k hk => List.mem_append_right _ (List.mem_append_left _ (mem_accumList_of_lt _ hk)))
    (fun k hk => List.mem_append_left _ (mem_accumList_of_lt _ hk))
    (Δ := ch₂.wire N :: Δ)
  let dMP := g0StarBRuleR (k := 2) ![ch₁.wire N, ch₂.wire N]
    (fun r => by fin_cases r; exact h1QF; exact h2QF)
    [BoolForm.iff (.var 0) (.var 1), .var 0] (.var 1) (qI :: ΓUV) Δ (by decide)
    (fun g hg => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_append_right _ h1)))
    1 (Nat.le_refl 1)
    (fun r => by fin_cases r; exact Nat.le_of_eq h1Sz; exact Nat.le_of_eq h2Sz)
    (by decide) (by decide)
    ⟨(fun g hg => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl <;> decide), by decide⟩
  let dIn := (g0StarBCutPolyGen 7 (isQFree_qIff h1QF h2QF)
    (by simp only [qIff, qSize, h1Sz, h2Sz]; decide)
    dC (dMP.castRPoly rfl)).dropAppendLPoly (K := N) (Q := N * 7)
    (Nat.le_of_eq (accumList_length _ N))
    (qListSize_accumList_le _ 7 N (fun k _ => Nat.le_of_eq (qSize_bvBitEq hv₁ hv₂ k)))
  let dV := ((g0StarB_bvEq_extend hv₁ hv₂ N _
    (fun k hk => List.mem_append_right _ (hV k hk)) dIn).mono
    (polyCost_add_self ΓU _)).dropAppendLPoly (K := N) (Q := N * 7)
    (Nat.le_of_eq (accumList_length _ N))
    (qListSize_accumList_le _ 7 N (fun k _ => Nat.le_of_eq (qSize_bvBitEq hu₁ hu₂ k)))
  let dU := ((g0StarB_bvEq_extend hu₁ hu₂ N _ hU dV).mono
    (polyCost_add_self Γ _)).dropRPoly (Nat.le_of_eq h2Sz)
  refine dU.mono (polyCost_mono ?_ Γ Δ)
  have hSub : (N + 1) * 7000 + N + N * 7 + N * 1409 + N + N * 7 + N * 1409 ≤
      (N + 1) * 10000 := by
    have hL : (N + 1) * 7000 + N * 1 + N * 7 + N * 1409 + N * 1 + N * 7 + N * 1409 ≤
        (N + 1) * 7000 + (N + 1) * 1 + (N + 1) * 7 + (N + 1) * 1409 +
          (N + 1) * 1 + (N + 1) * 7 + (N + 1) * 1409 :=
      Nat.add_le_add
        (Nat.add_le_add
          (Nat.add_le_add
            (Nat.add_le_add
              (Nat.add_le_add
                (Nat.add_le_add (Nat.le_refl _) (Nat.mul_le_mul_right 1 (Nat.le_succ N)))
                (Nat.mul_le_mul_right 7 (Nat.le_succ N)))
              (Nat.mul_le_mul_right 1409 (Nat.le_succ N)))
            (Nat.mul_le_mul_right 1 (Nat.le_succ N)))
          (Nat.mul_le_mul_right 7 (Nat.le_succ N)))
        (Nat.mul_le_mul_right 1409 (Nat.le_succ N))
    have hS : (N + 1) * 7000 + (N + 1) * 1 + (N + 1) * 7 + (N + 1) * 1409 +
        (N + 1) * 1 + (N + 1) * 7 + (N + 1) * 1409 = (N + 1) * 9834 := by
      have hc0 : (7000 : Nat) + 1 + 7 + 1409 + 1 + 7 + 1409 = 9834 := rfl
      simp only [← Nat.mul_add, hc0]
    rw [Nat.mul_one] at hL
    rw [hS] at hL
    exact Nat.le_trans hL (Nat.mul_le_mul_left (N + 1) (Nat.le_of_ble_eq_true rfl))
  have hC : (7000 : Nat) + (400 * 1 + 1000) + 7 + 5 + 1401 + 1401 + 1 + 2 ≤ 12000 :=
    Nat.le_of_ble_eq_true rfl
  rw [Nat.mul_add (N + 1) (P₁ + P₂) 7000, Nat.mul_add (N + 1) (P₁ + P₂) 12000]
  have h10 : (N + 1) * 10000 ≤ (N + 1) * 12000 :=
    Nat.mul_le_mul_left (N + 1) (Nat.le_of_ble_eq_true rfl)
  exact (fun (NP N7 N12 C7 CM C14 C12 D7 D14 : Nat)
      (u1 : N7 + N + D7 + D14 + N + D7 + D14 ≤ N12)
      (u2 : C7 + CM + 7 + 5 + C14 + C14 + 1 + 2 ≤ C12) =>
    (by
      clear h10 hC hSub dU dV dIn dMP dC qI ΓUV ΓU h2Sz h1Sz h2QF h1QF
      omega :
      ((((((NP + N7 + P₁ + P₂ + C7) + CM + 7 + 5) + N + D7) + (D14 + C14)) + N + D7) +
        (D14 + C14)) + 1 + 2 ≤ NP + N12 + P₁ + P₂ + C12))
    ((N + 1) * (P₁ + P₂)) ((N + 1) * 7000) ((N + 1) * 12000)
    7000 (400 * 1 + 1000) 1401 12000 (N * 7) (N * 1409)
    (Nat.le_trans hSub h10) hC

/-- Linear combination helper for `addBvMin_le_left_arith_aux` with opaque summands. -/
private theorem addBvMin_comb_helper
    (N TMinA TMinB1 c26 TP1 TP2 g1 g2 g3 g4 c10 c14 d1 d2 d3 d4 SP S7 S26 R7 R3 R1 RP R2 ROut : Nat)
    (uMinA : TMinA ≤ R7) (uMinB : TMinB1 + c26 ≤ R3) (uMinS : R7 + R3 = R1)
    (uP1 : TP1 ≤ SP + SP + S7)
    (uP2 : TP2 ≤ SP + SP + S26)
    (uP4 : SP + SP + SP + SP ≤ RP)
    (k1 : g1 + (N + N * 7 + N + N * 7) + g2 ≤ d1)
    (k2 : g3 ≤ d2) (k3 : g4 + g4 ≤ d3)
    (k4 : c10 + c14 + c14 + 1 + 10 + 1 + 2 ≤ d4)
    (kT : d1 + d2 + d3 + d4 + S7 + S26 ≤ R2)
    (uEq : ROut = RP + R1 + R2) :
    ((((TMinA + TMinB1 + c26) + TP1 + g1) +
        ((g3 + c10) + (TP2 + N + N * 7 + (g4 + c14) + N + N * 7 + (g4 + c14)) + g2) +
        1 + 10) + 1 + 2) ≤ ROut := by
  omega

/-- Constant cut overhead bound `Base + (400 * 1 + 1000) + 3 + 5 ≤ Base + 2000`. -/
private theorem cut_or_budget_le (Base : Nat) :
    Base + (400 * 1 + 1000) + 3 + 5 ≤ Base + 2000 := by
  rw [Nat.add_assoc Base (400 * 1 + 1000) 3, Nat.add_assoc Base (400 * 1 + 1000 + 3) 5]
  have hc0 : (400 : Nat) * 1 + 1000 = 1400 := rfl
  have hc1 : (1400 : Nat) + 3 = 1403 := rfl
  have hc2 : (1403 : Nat) + 5 = 1408 := rfl
  have hEq : 400 * 1 + 1000 + 3 + 5 = 1408 := by rw [hc0, hc1, hc2]
  exact Nat.add_le_add_left
    (Nat.le_trans (Nat.le_of_eq hEq) (Nat.le_of_ble_eq_true rfl)) Base

/-- Auxiliary `Nat` budget bound for `g0StarB_addBvMin_le_left` with opaque `S`. -/
theorem addBvMin_le_left_arith_aux (W W₁ W₂ N PStep S : Nat)
    (hSEq : W + W₁ + W₂ + N + 4 = S) :
    ((((Nat.max W W₁ + 1) * ((W₁ + W₂ + 1) * 24500 + 26500) +
        (W₁ + W₂ + 1) * 24500 + 26500) +
      ((N + 1) * (PStep + 3500) + PStep + 3500) + 8 * Nat.max W W₁) +
    (((W + 1) * 10500 + 10500) +
      (((N + 1) * (9000 + (PStep + 1500) + 1500) +
          9000 + (PStep + 1500) + 1500 + 2000) +
        N + N * 7 + (N * 1409 + 1401) + N + N * 7 + (N * 1409 + 1401)) +
      8 * Nat.max W W₂) + 1 + 10) + 1 + 2 ≤
    S * S * (PStep + 300000) := by
  have hS4 : 4 ≤ S := by omega
  have h1S : 1 ≤ S := by omega
  have hm1 : Nat.max W W₁ ≤ S := Nat.max_le.mpr ⟨by omega, by omega⟩
  have hm2 : Nat.max W W₂ ≤ S := Nat.max_le.mpr ⟨by omega, by omega⟩
  have hN1 : N + 1 ≤ S := by omega
  have hNS : N ≤ S := by omega
  have hW12 : W₁ + W₂ + 1 ≤ S := by omega
  have hMW1 : Nat.max W W₁ + 1 ≤ 2 * S := by omega
  have hW1 : W + 1 ≤ S := by omega
  have h4SS : 4 * S ≤ S * S := Nat.mul_le_mul_right S hS4
  have hp : (W₁ + W₂ + 1) * 24500 + 26500 ≤ S * 35000 := by
    have h26 : 26500 ≤ S * 10500 := by
      rw [Nat.mul_comm S 10500]
      exact Nat.le_trans (Nat.le_of_ble_eq_true rfl : 26500 ≤ 42000)
        (by
          have hc0 : (10500 : Nat) * 4 = 42000 := rfl
          rw [← hc0]
          exact Nat.mul_le_mul_left 10500 hS4)
    have h24 := Nat.mul_le_mul_right 24500 hW12
    have hs : S * 24500 + S * 10500 = S * 35000 := by
      have hc0 : (24500 : Nat) + 10500 = 35000 := rfl
      rw [← Nat.mul_add, hc0]
    exact Nat.le_trans (Nat.add_le_add h24 h26) (Nat.le_of_eq hs)
  have hm' : (Nat.max W W₁ + 1) * ((W₁ + W₂ + 1) * 24500 + 26500) ≤ S * S * 70000 := by
    have hm : (Nat.max W W₁ + 1) * ((W₁ + W₂ + 1) * 24500 + 26500) ≤ (2 * S) * (S * 35000) :=
      Nat.mul_le_mul hMW1 hp
    have hmEq : (2 * S) * (S * 35000) = S * S * 70000 := by
      have hc0 : (2 : Nat) * 35000 = 70000 := rfl
      calc (2 * S) * (S * 35000)
          = S * (2 * (S * 35000)) := by rw [Nat.mul_comm 2 S, Nat.mul_assoc]
        _ = S * (S * (2 * 35000)) := by
              rw [← Nat.mul_assoc 2 S 35000, Nat.mul_comm 2 S, Nat.mul_assoc S 2 35000]
        _ = S * S * 70000 := by rw [hc0, ← Nat.mul_assoc S S 70000]
    exact Nat.le_trans hm (Nat.le_of_eq hmEq)
  have hp3 : (W₁ + W₂ + 1) * 24500 + 26500 ≤ S * S * 30000 := by
    have h1 : S * 35000 ≤ (4 * S) * 10000 := by
      have hc0 : (4 : Nat) * 10000 = 40000 := rfl
      rw [Nat.mul_comm 4 S, Nat.mul_assoc, hc0]
      exact Nat.mul_le_mul_left S (Nat.le_of_ble_eq_true rfl)
    exact Nat.le_trans hp (Nat.le_trans h1 (Nat.mul_le_mul h4SS (Nat.le_of_ble_eq_true rfl)))
  have hSumMin : S * S * 70000 + S * S * 30000 = S * S * 100000 := by
    have hc0 : (70000 : Nat) + 30000 = 100000 := rfl
    rw [← Nat.mul_add, hc0]
  have hP1 : (N + 1) * (PStep + 3500) + PStep + 3500 ≤ S * PStep + S * PStep + S * 7000 := by
    rw [Nat.mul_add (N + 1) PStep 3500]
    have ha := Nat.mul_le_mul_right PStep hN1
    have hb : PStep ≤ S * PStep := by simpa only [Nat.one_mul] using Nat.mul_le_mul_right PStep h1S
    have hc : (N + 1) * 3500 + 3500 ≤ S * 7000 := by
      have c1 := Nat.mul_le_mul_right 3500 hN1
      have c2 : 3500 ≤ S * 3500 := by simpa only [Nat.one_mul] using Nat.mul_le_mul_right 3500 h1S
      have hc0 : (3500 : Nat) + 3500 = 7000 := rfl
      have cs : S * 3500 + S * 3500 = S * 7000 := by rw [← Nat.mul_add, hc0]
      exact Nat.le_trans (Nat.add_le_add c1 c2) (Nat.le_of_eq cs)
    exact (fun (x y z w c0 : Nat) (h1 : x ≤ y) (h2 : PStep ≤ y) (h3 : z + c0 ≤ w) =>
      (by clear hSumMin hp3 hm' hp hSEq h4SS hW1 hMW1 hW12 hNS hN1 hm2 hm1 h1S hS4 ha hb hc; omega :
        x + z + PStep + c0 ≤ y + y + w))
      ((N + 1) * PStep) (S * PStep) ((N + 1) * 3500) (S * 7000) 3500 ha hb hc
  have hP2 : (N + 1) * (9000 + (PStep + 1500) + 1500) + 9000 + (PStep + 1500) + 1500 + 2000 ≤
      S * PStep + S * PStep + S * 26000 := by
    have hrw : 9000 + (PStep + 1500) + 1500 = PStep + 12000 :=
      (fun (c9 c1 c12 : Nat) (h : c9 + c1 + c1 = c12) =>
        (by clear hSumMin hp3 hm' hp hSEq hP1 h4SS hW1 hMW1 hW12 hNS hN1 hm2 hm1 h1S hS4; omega :
          c9 + (PStep + c1) + c1 = PStep + c12))
        9000 1500 12000 rfl
    rw [hrw, Nat.mul_add (N + 1) PStep 12000]
    have ha := Nat.mul_le_mul_right PStep hN1
    have hb : PStep ≤ S * PStep := by simpa only [Nat.one_mul] using Nat.mul_le_mul_right PStep h1S
    have hc : (N + 1) * 12000 + 14000 ≤ S * 26000 := by
      have c1 := Nat.mul_le_mul_right 12000 hN1
      have c2 : 14000 ≤ S * 14000 := by simpa only [Nat.one_mul] using Nat.mul_le_mul_right 14000 h1S
      have hc0 : (12000 : Nat) + 14000 = 26000 := rfl
      have cs : S * 12000 + S * 14000 = S * 26000 := by rw [← Nat.mul_add, hc0]
      exact Nat.le_trans (Nat.add_le_add c1 c2) (Nat.le_of_eq cs)
    exact (fun (x y z w a9 a15 a20 a14 : Nat)
        (hSum : a9 + a15 + a15 + a20 = a14)
        (h1 : x ≤ y) (h2 : PStep ≤ y) (h3 : z + a14 ≤ w) =>
      (by clear hSumMin hp3 hm' hp hSEq hrw ha hb hc hP1 h4SS hW1 hMW1 hW12 hNS hN1 hm2 hm1 h1S hS4; omega :
        x + z + a9 + (PStep + a15) + a15 + a20 ≤ y + y + w))
        ((N + 1) * PStep) (S * PStep) ((N + 1) * 12000) (S * 26000)
        9000 1500 2000 14000 rfl ha hb hc
  have hP4 : S * PStep + S * PStep + S * PStep + S * PStep ≤ S * S * PStep := by
    have h4 : S * PStep + S * PStep + S * PStep + S * PStep = (4 * S) * PStep := by
      have hs : S + S + S + S = 4 * S := by
        clear hP2 hP1 hSumMin hp3 hm' hp h4SS hW1 hMW1 hW12 hNS hN1 hm2 hm1 h1S hS4 hSEq; omega
      simp only [← Nat.add_mul, hs]
    rw [h4]; exact Nat.mul_le_mul_right PStep h4SS
  have hs1 : 8 * Nat.max W W₁ + (N + N * 7 + N + N * 7) + 8 * Nat.max W W₂ ≤ S * 32 := by
    clear hP4 hP2 hP1 hSumMin hp3 hm' hp h4SS hW1 hMW1 hW12 hN1 h1S hS4
    omega
  have hs2 : (W + 1) * 10500 ≤ S * 10500 := Nat.mul_le_mul_right 10500 hW1
  have hs3 : N * 1409 + N * 1409 ≤ S * 2818 := by
    have hm := Nat.mul_le_mul_right 1409 hNS
    have hc0 : (1409 : Nat) + 1409 = 2818 := rfl
    have hs : S * 1409 + S * 1409 = S * 2818 := by rw [← Nat.mul_add, hc0]
    exact Nat.le_trans (Nat.add_le_add hm hm) (Nat.le_of_eq hs)
  have hs4 : 10500 + 1401 + 1401 + 1 + 10 + 1 + 2 ≤ S * 15000 := by
    have hc0 : (10500 : Nat) + 1401 + 1401 + 1 + 10 + 1 + 2 = 13316 := rfl
    have hc : 10500 + 1401 + 1401 + 1 + 10 + 1 + 2 ≤ 15000 := by
      rw [hc0]; exact Nat.le_of_ble_eq_true rfl
    exact Nat.le_trans hc (by simpa only [Nat.one_mul] using Nat.mul_le_mul_right 15000 h1S)
  have hTot : S * 32 + S * 10500 + S * 2818 + S * 15000 + S * 7000 + S * 26000 ≤
      S * S * 200000 := by
    have hc0 : (32 : Nat) + 10500 + 2818 + 15000 + 7000 + 26000 = 61350 := rfl
    have hEq : S * 32 + S * 10500 + S * 2818 + S * 15000 + S * 7000 + S * 26000 =
        S * 61350 := by simp only [← Nat.mul_add, hc0]
    have h1 : S * 61350 ≤ S * 200000 :=
      Nat.mul_le_mul_left S (Nat.le_of_ble_eq_true rfl)
    have h2 : S * 200000 ≤ (S * S) * 200000 :=
      Nat.mul_le_mul_right 200000 (Nat.le_mul_of_pos_left S h1S)
    exact Nat.le_trans (Nat.le_of_eq hEq) (Nat.le_trans h1 h2)
  have hSplitRHS : S * S * (PStep + 300000) =
      S * S * PStep + S * S * 100000 + S * S * 200000 := by
    rw [Nat.mul_add (S * S) PStep 300000]
    have hc0 : (100000 : Nat) + 200000 = 300000 := rfl
    have h3 : S * S * 100000 + S * S * 200000 = S * S * 300000 := by rw [← Nat.mul_add, hc0]
    rw [← h3, Nat.add_assoc]
  exact addBvMin_comb_helper N
    ((Nat.max W W₁ + 1) * ((W₁ + W₂ + 1) * 24500 + 26500))
    ((W₁ + W₂ + 1) * 24500) 26500
    ((N + 1) * (PStep + 3500) + PStep + 3500)
    ((N + 1) * (9000 + (PStep + 1500) + 1500) + 9000 + (PStep + 1500) + 1500 + 2000)
    (8 * Nat.max W W₁) (8 * Nat.max W W₂) ((W + 1) * 10500) (N * 1409) 10500 1401
    (S * 32) (S * 10500) (S * 2818) (S * 15000)
    (S * PStep) (S * 7000) (S * 26000)
    (S * S * 70000) (S * S * 30000) (S * S * 100000) (S * S * PStep) (S * S * 200000)
    (S * S * (PStep + 300000))
    hm' hp3 hSumMin hP1 hP2 hP4 hs1 hs2 hs3 hs4 hTot hSplitRHS

/-- Pure `Nat` budget helper for `g0StarB_addBvMin_le_left`. -/
theorem addBvMin_le_left_arith (W W₁ W₂ N PStep : Nat) :
    ((((Nat.max W W₁ + 1) * ((W₁ + W₂ + 1) * 24500 + 26500) +
        (W₁ + W₂ + 1) * 24500 + 26500) +
      ((N + 1) * (PStep + 3500) + PStep + 3500) + 8 * Nat.max W W₁) +
    (((W + 1) * 10500 + 10500) +
      (((N + 1) * (9000 + (PStep + 1500) + 1500) +
          9000 + (PStep + 1500) + 1500 + 2000) +
        N + N * 7 + (N * 1409 + 1401) + N + N * 7 + (N * 1409 + 1401)) +
      8 * Nat.max W W₂) + 1 + 10) + 1 + 2 ≤
    (W + W₁ + W₂ + N + 4) * (W + W₁ + W₂ + N + 4) * (PStep + 300000) :=
  addBvMin_le_left_arith_aux W W₁ W₂ N PStep (W + W₁ + W₂ + N + 4) rfl

/-- Accumulate `N` reflexive bit-equalities `bvEqListN u u N` in `G_0^*` (continuation style). -/
def g0StarB_bvEq_reflN {W : Nat} {u : BitVecQ W} (hu : BitVecAtom u) (N BCont : Nat)
    {Γ Δ : List QForm} (dCont : GStarBounded 0 (bvEqListN u u N ++ Γ) Δ BCont) :
    GStarBounded 0 Γ Δ (BCont + polyCost (N * 1409 + 1401) Γ Δ) :=
  g0StarBAccumCuts (bvBitEq u u) (isQFree_bvBitEq hu hu) 1400 7 BCont N
    (fun k _ => Nat.le_of_eq (qSize_bvBitEq hu hu k))
    (fun k _ =>
      (g0StarBRule (k := 1) ![bitAt u k] (fun r => by fin_cases r; exact isQFree_bitAt hu k)
        [] (BoolForm.iff (.var 0) (.var 0)) _ _ (by decide) (fun _ h => nomatch h)
        1 (Nat.le_refl 1) (fun r => by fin_cases r; exact Nat.le_of_eq (qSize_bitAt hu k))
        (by decide) (by decide) ⟨(fun _ h => nomatch h), by decide⟩).castR rfl)
    dCont

/-- `min(u, v) ≤ u` in `G_0^*` on any `LeChain` of length `N ≥ max W₁ W₂` when `W₂ ≤ W`. -/
def g0StarB_addBvMin_le_left {W W₁ W₂ N PStep : Nat} {c cTot : QCircuit}
    {u : Fin W₁ → Nat} {v : Fin W₂ → Nat} {hu : ∀ j, u j < c.size} {hv : ∀ j, v j < c.size}
    (hW₂ : W₂ ≤ W) (hN : Nat.max W₁ W₂ ≤ N)
    (hExt : (addBvMin c W u v hu hv).circuit.Extends cTot)
    {b : Nat} {Γ Δ : List QForm} (hDef : ∀ φ ∈ circuitDefList cTot b, φ ∈ Γ)
    (ch : LeChain Γ (circuitBitVec b (addBvMin c W u v hu hv).wires) (circuitBitVec b u) N PStep) :
    GStarBounded 0 Γ (ch.wire N :: Δ)
      (polyCost ((W + W₁ + W₂ + N + 4) * (W + W₁ + W₂ + N + 4) * (PStep + 300000)) Γ Δ) := by
  let rLe := addBvLeFlex c u v hu hv
  have eLe : rLe.circuit.Extends cTot := by
    dsimp only [addBvMin] at hExt
    let h1 := c.size_le_of_extends (c.extends_of_logicExtends rLe.ext)
    let rIte := addBvIte rLe.circuit W rLe.wire u v rLe.lt
      (fun j => Nat.lt_of_lt_of_le (hu j) h1) (fun j => Nat.lt_of_lt_of_le (hv j) h1)
    exact rLe.circuit.extends_trans (rLe.circuit.extends_of_logicExtends rIte.ext) hExt
  let minV := circuitBitVec b (addBvMin c W u v hu hv).wires
  let uV := circuitBitVec b u
  let vV := circuitBitVec b v
  have hMin := bitVecAtom_circuitBitVec b (addBvMin c W u v hu hv).wires
  have hU := bitVecAtom_circuitBitVec b u
  have hV := bitVecAtom_circuitBitVec b v
  let condF := QForm.fvar (b + rLe.wire)
  let ΓT := condF :: Γ
  let dTLeaf : GStarBounded 0 (bvEqList minV uV ++ ΓT) (ch.wire N :: Δ)
      (0 + polyCost ((N + 1) * (PStep + 3500) + PStep + 3500)
        (bvEqList minV uV ++ ΓT) (ch.wire N :: Δ)) :=
    (g0StarB_leRefl_of_bvEq hMin hU
      (ch.weaken (Γ' := bvEqList minV uV ++ ΓT)
        (fun _ h => List.mem_append_right _ (List.mem_cons_of_mem _ h)))
      (Δ := Δ) (fun k hk => List.mem_append_left _ (mem_accumList_of_lt _ hk))).mono
      (by
        rw [Nat.zero_add]
        exact polyCost_mono_consR _ _ Δ (ch.wire N))
  let dTrue := (g0StarB_seq_bvEq hMin hU
    (fun B1 dB1 => g0StarB_addBvMin_true hW₂ hExt (Γ := ΓT) (Δ := ch.wire N :: Δ) B1
      (fun φ hφ => List.mem_cons_of_mem _ (hDef φ hφ)) List.mem_cons_self dB1)
    dTLeaf).mono (Nat.zero_add _).le
  let ΓF := QForm.neg condF :: Γ
  let dFIn : GStarBounded 0 (bvEqList minV vV ++ ΓF) (ch.wire N :: Δ)
      (0 + polyCost (((N + 1) * (9000 + (PStep + 1500) + 1500) +
          9000 + (PStep + 1500) + 1500 + 2000) +
        N + N * 7 + (N * 1409 + 1401) + N + N * 7 + (N * 1409 + 1401))
        (bvEqList minV vV ++ ΓF) (ch.wire N :: Δ)) := by
    let Γ0 := bvEqList minV vV ++ ΓF
    let Γ1 := bvEqListN minV vV N ++ Γ0
    let Γ2 := bvEqListN uV uV N ++ Γ1
    let chUV := ((leChain_addBvLeFlex u v hu hv eLe b Γ2
      (fun φ hφ => List.mem_append_right _ (List.mem_append_right _
        (List.mem_append_right _ (List.mem_cons_of_mem _ (hDef φ hφ)))))).extend
      (Nat.le_refl _) N hN).monoP (P₂ := 9000) (Nat.le_of_ble_eq_true rfl)
    have hwUV : chUV.wire N = condF := by
      have hm : N.min (W₁.max W₂) = W₁.max W₂ := by simp only [Nat.min_def]; split <;> omega
      dsimp only [chUV, LeChain.monoP, LeChain.extend]; rw [hm]; rfl
    let chVU := (ch.weaken (Γ' := Γ2)
      (fun _ h => List.mem_append_right _ (List.mem_append_right _
        (List.mem_append_right _ (List.mem_cons_of_mem _ h))))).congr hMin hU hV hU
      (fun k hk => List.mem_append_right _ (List.mem_append_left _ (mem_accumList_of_lt _ hk)))
      (fun k hk => List.mem_append_left _ (mem_accumList_of_lt _ hk))
    let dTot := g0StarB_leTotal hU hV chUV chVU (Δ := ch.wire N :: Δ)
    let orF := QForm.or (chUV.wire N) (ch.wire N)
    let dOrElim := g0StarBRuleR (k := 2) ![condF, ch.wire N]
      (fun r => by fin_cases r; rfl; exact (ch.wire_atom N (Nat.le_refl N)).1)
      [.or (.var 0) (.var 1), .neg (.var 0)] (.var 1) (orF :: Γ2) Δ (by decide)
      (fun g hg => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
        rcases hg with rfl | rfl
        · dsimp only [BoolForm.inst, orF]; rw [← hwUV]; exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_append_right _
            (List.mem_append_right _ List.mem_cons_self))))
      1 (Nat.le_refl 1)
      (fun r => by fin_cases r; rfl; exact Nat.le_of_eq (ch.wire_atom N (Nat.le_refl N)).2)
      (by decide) (by decide)
      ⟨(fun g hg => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
        rcases hg with rfl | rfl <;> decide), by decide⟩
    have hOrQF : IsQFree orF = true := by
      have h2 := (ch.wire_atom N (Nat.le_refl N)).1
      dsimp only [orF]; rw [hwUV]
      simp only [IsQFree, noQuant, lcQ, Bool.and_eq_true] at h2 ⊢
      exact ⟨⟨rfl, h2.1⟩, ⟨rfl, h2.2⟩⟩
    have hOrSz : qSize orF ≤ 3 := by
      have h2 := (ch.wire_atom N (Nat.le_refl N)).2
      dsimp only [orF]; rw [hwUV]; simp only [qSize, h2]; exact Nat.le_refl 3
    let dC0 := (g0StarBCutPolyGen 3 hOrQF hOrSz dTot
      (dOrElim.castRPoly rfl)).mono
      (polyCost_mono
        (cut_or_budget_le ((N + 1) * (9000 + (PStep + 1500) + 1500) + 9000 + (PStep + 1500) + 1500))
        Γ2 (ch.wire N :: Δ))
      |>.dropAppendLPoly (K := N) (Q := N * 7)
      (Nat.le_of_eq (accumList_length _ N))
      (qListSize_accumList_le _ 7 N (fun k _ => Nat.le_of_eq (qSize_bvBitEq hU hU k)))
    let dC1 := ((g0StarB_bvEq_reflN hU N _ dC0).mono
      (polyCost_add_self Γ1 (ch.wire N :: Δ))).dropAppendLPoly (K := N) (Q := N * 7)
      (Nat.le_of_eq (accumList_length _ N))
      (qListSize_accumList_le _ 7 N (fun k _ => Nat.le_of_eq (qSize_bvBitEq hMin hV k)))
    exact (g0StarB_bvEq_extend hMin hV N _
      (fun k hk => List.mem_append_left _ (mem_accumList_of_lt _ hk)) dC1).mono
      (by
        rw [Nat.zero_add]
        exact polyCost_add_self Γ0 (ch.wire N :: Δ))
  let dFalse := (g0StarB_seq_bvEq hMin hV
    (fun B1 dB1 => g0StarB_addBvMin_false hW₂ hExt (Γ := ΓF) (Δ := ch.wire N :: Δ) B1
      (fun φ hφ => List.mem_cons_of_mem _ (hDef φ hφ)) List.mem_cons_self dB1)
    dFIn).mono (Nat.zero_add _).le
  let dSplit := (g0StarB_caseSplit condF 1 rfl (Nat.le_refl 1) dTrue dFalse).dropRPoly
    (Nat.le_of_eq (ch.wire_atom N (Nat.le_refl N)).2)
  exact dSplit.mono (polyCost_mono (addBvMin_le_left_arith W W₁ W₂ N PStep) Γ Δ)

end PNP.S12ToG1Star
