/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.DaviaudPT25TractableWitnessProgCore

/-!
# Complexity-Theoretic `Proposition 3.3` Reduction and General Big-O in `PSPACE` (`Theorem 3.1`)

This module builds on `PNP.DaviaudPT25TractableWitnessProgCore` to complete the polynomial-space
upper bound for the general Big-O problem of max-plus automata (`Theorem 3.1`) of:
- Laure Daviaud, David Purser, and Marie Tcheng, *"The Big-O Problem for Max-Plus Automata is
  Decidable (PSPACE-Complete)"*, *Logical Methods in Computer Science* **21**(3):3:1-3:35 (2025),
  `doi:10.46298/lmcs-21(3:3)2025` (`arXiv:2304.05229v4`).

## Main Results

1. **Clamped Reduction Entries, Length Bounds, and Bit-Stream Primitives (`Section 1`):**
   - Exact entrywise formulas for the clamped totalized/determinized pair `(A', B')` from
     `prop3_3_clamp_equiv`, length bound `(encodeMaxPlusPair A' B').length + 1 <= 8 * (n + 1)^4`,
     and composable sequential bit-stream specification `writeBitsAt`.
2. **Deterministic Sequential 2-Bit Emitter (`Section 2`):**
   - `emitDetTotalPairProg` (`emitDetTotalPairProg_isDet`, `emitDetTotalPairProg_eval`) writing
     `initTape alpha h3 (encodeMaxPlusPair A' B')` onto the output tape within space
     `polyBound 8 4 x.length`.
3. **General `PSPACE` Reduction and `Theorem 3.1` (`Section 3`):**
   - `prop3_3_pspace_reduction : InPSPACE SimplifiedBigOLang -> InPSPACE BigOLang` by composing
     `parsePairProg`, `emitDetTotalPairProg`, `rewind`, and `simDetTMProg`, then intersecting
     with `domSubLang_inPSPACE` via `inPSPACE_inter` and `prop3_3_clamp_equiv`.
   - `thm3_1_bigO_inPSPACE : InPSPACE BigOLang` by applying `prop3_3_pspace_reduction` to
     `thm3_2_simplified_bigO_inPSPACE`.
-/

set_option autoImplicit false

namespace PNP.DaviaudPT25

/-! ## Section 1: Clamped Pair Entry Formulas, Length Bounds, and Bit-Stream Primitives -/

private theorem boolSym_true_ne_false_bp {alpha : Nat} (hA : 3 <= alpha) :
    Not (boolSym hA true = boolSym hA false) := by
  intro h; have h21 : (2 : Nat) = 1 := congrArg Fin.val h; omega

private theorem boolSym_false_ne_true_bp {alpha : Nat} (hA : 3 <= alpha) :
    Not (boolSym hA false = boolSym hA true) :=
  fun h => boolSym_true_ne_false_bp hA h.symm

private def omegaBarBits : OmegaBar -> List Bool
  | .negInf => [false, false]
  | .zero => [false, true]
  | .one => [true, false]

private theorem length_omegaBarBits (v : OmegaBar) : (omegaBarBits v).length = 2 := by
  cases v <;> rfl

private theorem encodeNMax_clamp01 (w : NMax) :
    encodeNMax (clamp01 w) = omegaBarBits (NMax.bar w) := by
  cases w with
  | negInf => rfl
  | fin n => cases n <;> rfl

private theorem omegaBar_max_comm (a b : OmegaBar) : OmegaBar.max a b = OmegaBar.max b a := by
  cases a <;> cases b <;> rfl

private theorem omegaBar_max_assoc (a b c : OmegaBar) :
    OmegaBar.max (OmegaBar.max a b) c = OmegaBar.max a (OmegaBar.max b c) := by
  cases a <;> cases b <;> cases c <;> rfl

private theorem omegaBar_max_bot_left (a : OmegaBar) : OmegaBar.max .negInf a = a := by
  cases a <;> rfl

private theorem omegaBar_max_bot_right (a : OmegaBar) : OmegaBar.max a .negInf = a := by
  cases a <;> rfl

private theorem nmax_bar_finMax {n : Nat} (f : Fin n -> NMax) :
    NMax.bar (finMax n NMax.negInf NMax.max f) =
      finMax n OmegaBar.negInf OmegaBar.max (fun i => NMax.bar (f i)) :=
  finMax_map NMax.negInf NMax.max OmegaBar.negInf OmegaBar.max NMax.bar rfl nmax_bar_max f

private theorem finFoldAux_omegaBar_shift {n : Nat} (f : Fin n -> OmegaBar) (acc : OmegaBar) :
    forall (k : Nat) (hk : k <= n),
      finFoldAux acc (fun i a => OmegaBar.max a (f i)) k hk =
        OmegaBar.max acc (finFoldAux OmegaBar.negInf (fun i a => OmegaBar.max a (f i)) k hk) := by
  intro k; induction k with
  | zero => intro _; dsimp only [finFoldAux]; exact (omegaBar_max_bot_right acc).symm
  | succ k ih =>
    intro hk; dsimp only [finFoldAux]
    rw [ih (Nat.le_of_succ_le hk), omegaBar_max_assoc]

private theorem finMax_omegaBar_succ {n : Nat} (f : Fin (n + 1) -> OmegaBar) :
    finMax (n + 1) OmegaBar.negInf OmegaBar.max f =
      OmegaBar.max (f 0) (finMax n OmegaBar.negInf OmegaBar.max (fun i => f i.succ)) := by
  apply OmegaBar.le_antisymm
  . refine finMax_le srOmegaBar f _ (fun i => ?_)
    cases i using Fin.cases with
    | zero => exact OmegaBar.le_max_left _ _
    | succ j => exact OmegaBar.le_trans (le_finMax srOmegaBar (fun r => f r.succ) j) (OmegaBar.le_max_right _ _)
  . exact OmegaBar.max_le (le_finMax srOmegaBar f 0)
      (finMax_le srOmegaBar _ _ (fun j => le_finMax srOmegaBar f j.succ))

private theorem finMax_omegaBar_eq_negInf {n : Nat} (f : Fin n -> OmegaBar)
    (hf : forall i, f i = OmegaBar.negInf) :
    finMax n OmegaBar.negInf OmegaBar.max f = OmegaBar.negInf :=
  OmegaBar.le_antisymm (finMax_le srOmegaBar f .negInf (fun i => by rw [hf i]; trivial)) trivial

private theorem omegaAddSym_bar {alpha : Nat} (hA : 5 <= alpha) (x y : OmegaBar) :
    omegaAddSym hA (omegaBarSym hA x) (omegaBarSym hA y) = omegaBarSym hA (OmegaBar.add x y) := by
  dsimp only [omegaBarSym]; rw [omegaAddSym_spec, <- Omega.ofBar_add]

private theorem omegaMaxSym_bar {alpha : Nat} (hA : 5 <= alpha) (x y : OmegaBar) :
    omegaMaxSym hA (omegaBarSym hA x) (omegaBarSym hA y) = omegaBarSym hA (OmegaBar.max x y) := by
  dsimp only [omegaBarSym]; rw [omegaMaxSym_spec, <- Omega.ofBar_max]

private def redA {sigmaSize qASize : Nat} (A : MaxPlusAutomaton sigmaSize qASize) :
    MaxPlusAutomaton (sigmaSize * (qASize + 1)) (qASize + 2) :=
  clampAut (MaxPlusAutomaton.detReduceA (MaxPlusAutomaton.totalizeZero (clampAut A)))

private def redB {sigmaSize qASize qBSize : Nat} (B : MaxPlusAutomaton sigmaSize qBSize) :
    MaxPlusAutomaton (sigmaSize * (qASize + 1)) (qBSize + 1) :=
  MaxPlusAutomaton.detReduceB (qASize + 1) (MaxPlusAutomaton.totalizeZero (clampAut B))

private def packPair {a b : Nat} (i : Fin a) (j : Fin b) : Fin (a * b) :=
  Fin.mk (i.val * b + j.val) (Nat.lt_of_lt_of_le
    (by rw [Nat.succ_mul]; exact Nat.add_lt_add_left j.isLt _) (Nat.mul_le_mul_right b i.isLt))

private def row0ValBar {sigmaSize qASize : Nat} (A : MaxPlusAutomaton sigmaSize qASize)
    (a : Fin sigmaSize) (u0 : Fin qASize) : OmegaBar :=
  finMax qASize OmegaBar.negInf OmegaBar.max
    (fun p0 => OmegaBar.add (NMax.bar (A.init p0)) (NMax.bar (A.trans a p0 u0)))

private def final0ValBar {sigmaSize qASize : Nat} (A : MaxPlusAutomaton sigmaSize qASize) : OmegaBar :=
  OmegaBar.max OmegaBar.zero
    (finMax qASize OmegaBar.negInf OmegaBar.max
      (fun p0 => OmegaBar.add (NMax.bar (A.init p0)) (NMax.bar (A.final p0))))

private theorem redA_init_encode {sigmaSize qASize : Nat} (A : MaxPlusAutomaton sigmaSize qASize) :
    encodeNMaxVec (qASize + 2) (redA A).init =
      omegaBarBits .zero ++ omegaBarBits .negInf ++
        encodeFinList qASize (fun _ => omegaBarBits .negInf) := by
  dsimp only [encodeNMaxVec, encodeFinList, redA, clampAut, MaxPlusAutomaton.detReduceA]
  simp only [Fin.cases_zero, Fin.cases_succ, List.append_assoc]
  rfl

private theorem redA_final_encode {sigmaSize qASize : Nat} (A : MaxPlusAutomaton sigmaSize qASize) :
    encodeNMaxVec (qASize + 2) (redA A).final =
      omegaBarBits (final0ValBar A) ++ omegaBarBits .zero ++
        encodeFinList qASize (fun q0 => omegaBarBits (NMax.bar (A.final q0))) := by
  dsimp only [encodeNMaxVec, encodeFinList]
  have h0 : encodeNMax ((redA A).final 0) = omegaBarBits (final0ValBar A) := by
    dsimp only [redA, clampAut, MaxPlusAutomaton.detReduceA, Fin.cases_zero]
    rw [encodeNMax_clamp01, nmax_bar_finMax, finMax_omegaBar_succ]
    congr 1; dsimp only [final0ValBar, MaxPlusAutomaton.totalizeZero, Fin.cases_zero, Fin.cases_succ]
    congr 1; congr 1; funext p0
    rw [lem4_2_add, nmax_bar_clamp01, nmax_bar_clamp01]
  have h1 : encodeNMax ((redA A).final (Fin.succ 0)) = omegaBarBits .zero := rfl
  have hrest : (fun i : Fin qASize => encodeNMax ((redA A).final i.succ.succ)) =
      (fun q0 : Fin qASize => omegaBarBits (NMax.bar (A.final q0))) := by
    funext q0
    dsimp only [redA, clampAut, MaxPlusAutomaton.detReduceA, MaxPlusAutomaton.totalizeZero, Fin.cases_succ]
    rw [encodeNMax_clamp01, nmax_bar_clamp01]
  rw [h0, h1, hrest, List.append_assoc]

private theorem redB_init_encode {sigmaSize qASize qBSize : Nat}
    (B : MaxPlusAutomaton sigmaSize qBSize) :
    encodeNMaxVec (qBSize + 1) (redB (qASize := qASize) B).init =
      omegaBarBits .zero ++ encodeFinList qBSize (fun i => omegaBarBits (NMax.bar (B.init i))) := by
  dsimp only [encodeNMaxVec, encodeFinList, redB, MaxPlusAutomaton.detReduceB,
    MaxPlusAutomaton.totalizeZero, Fin.cases_zero, Fin.cases_succ]
  congr 1; congr 1; funext i; exact encodeNMax_clamp01 (B.init i)

private theorem redB_final_encode {sigmaSize qASize qBSize : Nat}
    (B : MaxPlusAutomaton sigmaSize qBSize) :
    encodeNMaxVec (qBSize + 1) (redB (qASize := qASize) B).final =
      omegaBarBits .zero ++ encodeFinList qBSize (fun j => omegaBarBits (NMax.bar (B.final j))) := by
  dsimp only [encodeNMaxVec, encodeFinList, redB, MaxPlusAutomaton.detReduceB,
    MaxPlusAutomaton.totalizeZero, Fin.cases_zero, Fin.cases_succ]
  congr 1; congr 1; funext j; exact encodeNMax_clamp01 (B.final j)

private theorem redB_trans_pack {sigmaSize qASize qBSize : Nat}
    (B : MaxPlusAutomaton sigmaSize qBSize) (a : Fin sigmaSize) (u : Fin (qASize + 1)) :
    (redB (qASize := qASize) B).trans (packPair a u) =
      (MaxPlusAutomaton.totalizeZero (clampAut B)).trans a := by
  have hq : Not (qASize + 1 = 0) := Nat.succ_ne_zero qASize
  have hdiv : (a.val * (qASize + 1) + u.val) / (qASize + 1) = a.val := by
    rw [Nat.mul_comm, Nat.mul_add_div (Nat.succ_pos qASize), Nat.div_eq_of_lt u.isLt, Nat.add_zero]
  dsimp only [redB, MaxPlusAutomaton.detReduceB]
  congr 1; apply Fin.ext
  change (if h : qASize + 1 = 0 then _ else Fin.mk ((a.val * (qASize + 1) + u.val) / (qASize + 1)) _).val = a.val
  rw [dite_eq_right_of_eq_false (eq_false hq)]
  exact hdiv

private theorem redB_trans_mat_encode {sigmaSize qASize qBSize : Nat}
    (B : MaxPlusAutomaton sigmaSize qBSize) (a : Fin sigmaSize) (u : Fin (qASize + 1)) :
    encodeNMaxMat (qBSize + 1) (qBSize + 1) ((redB (qASize := qASize) B).trans (packPair a u)) =
      (omegaBarBits .zero ++ encodeFinList qBSize (fun _ => omegaBarBits .negInf)) ++
        encodeFinList qBSize (fun i =>
          omegaBarBits .negInf ++ encodeFinList qBSize (fun j => omegaBarBits (NMax.bar (B.trans a i j)))) := by
  rw [redB_trans_pack]
  dsimp only [encodeNMaxMat, encodeNMaxVec, encodeFinList, MaxPlusAutomaton.totalizeZero,
    Fin.cases_zero, Fin.cases_succ]
  congr 1; congr 1; funext i; congr 1; congr 1; funext j
  exact encodeNMax_clamp01 (B.trans a i j)

private theorem redA_trans_zero_encode {sigmaSize qASize : Nat}
    (A : MaxPlusAutomaton sigmaSize qASize) (a : Fin sigmaSize) :
    encodeNMaxMat (qASize + 2) (qASize + 2)
      ((redA A).trans (packPair a (Fin.mk 0 (Nat.succ_pos qASize)))) =
      (omegaBarBits .negInf ++ omegaBarBits .zero ++ encodeFinList qASize (fun _ => omegaBarBits .negInf)) ++
      (omegaBarBits .negInf ++ omegaBarBits .zero ++ encodeFinList qASize (fun _ => omegaBarBits .negInf)) ++
      encodeFinList qASize (fun _ =>
        omegaBarBits .negInf ++ omegaBarBits .negInf ++ encodeFinList qASize (fun _ => omegaBarBits .negInf)) := by
  have hq : Not (qASize + 1 = 0) := Nat.succ_ne_zero qASize
  have hdiv : (a.val * (qASize + 1) + 0) / (qASize + 1) = a.val := by
    rw [Nat.add_zero, Nat.mul_div_cancel _ (Nat.succ_pos qASize)]
  have hmod : (a.val * (qASize + 1) + 0) % (qASize + 1) = 0 := by
    rw [Nat.add_zero, Nat.mul_mod_left]
  have huEq : (Fin.mk ((a.val * (qASize + 1) + 0) % (qASize + 1)) (Nat.mod_lt _ (Nat.succ_pos qASize))) =
      (0 : Fin (qASize + 1)) := Fin.ext hmod
  have hrow0 : encodeNMaxVec (qASize + 2)
      ((redA A).trans (packPair a (Fin.mk 0 (Nat.succ_pos qASize))) 0) =
      omegaBarBits .negInf ++ omegaBarBits .zero ++ encodeFinList qASize (fun _ => omegaBarBits .negInf) := by
    dsimp only [encodeNMaxVec, encodeFinList]
    rw [List.append_assoc]
    have hc0 : encodeNMax ((redA A).trans (packPair a (Fin.mk 0 (Nat.succ_pos qASize))) 0 0) =
        omegaBarBits .negInf := rfl
    have hc1 : encodeNMax ((redA A).trans (packPair a (Fin.mk 0 (Nat.succ_pos qASize))) 0 (Fin.succ 0)) =
        omegaBarBits .zero := by
      change encodeNMax (clamp01 (if (0 : Fin (qASize + 1)) =
        (if h : qASize + 1 = 0 then _ else Fin.mk ((a.val * (qASize + 1) + 0) % (qASize + 1)) _)
        then _ else _)) = omegaBarBits .zero
      rw [dite_eq_right_of_eq_false (eq_false hq), huEq, ite_eq_left rfl, encodeNMax_clamp01, nmax_bar_finMax,
        finMax_omegaBar_succ]
      have htail : forall (x : Fin sigmaSize) (z : Fin (qASize + 1)), z = 0 ->
          finMax qASize OmegaBar.negInf OmegaBar.max (fun p0 : Fin qASize =>
            NMax.bar (NMax.add ((MaxPlusAutomaton.totalizeZero (clampAut A)).init p0.succ)
              ((MaxPlusAutomaton.totalizeZero (clampAut A)).trans x p0.succ z))) = OmegaBar.negInf := fun x z hz => by
        subst hz; refine finMax_omegaBar_eq_negInf _ (fun p0 => ?_)
        dsimp only [MaxPlusAutomaton.totalizeZero, Fin.cases_succ, Fin.cases_zero]
        rw [lem4_2_add]; cases NMax.bar ((clampAut A).init p0) <;> rfl
      have hhd : forall (x : Fin sigmaSize) (z : Fin (qASize + 1)), z = 0 ->
          NMax.bar (NMax.add ((MaxPlusAutomaton.totalizeZero (clampAut A)).init 0)
            ((MaxPlusAutomaton.totalizeZero (clampAut A)).trans x 0 z)) = OmegaBar.zero := fun x z hz => by
        subst hz; rfl
      rw [hhd _ _ (Fin.ext (Nat.zero_mod _)), htail _ _ (Fin.ext (Nat.zero_mod _))]; rfl
    have hrest : (fun s0 : Fin qASize =>
        encodeNMax ((redA A).trans (packPair a (Fin.mk 0 (Nat.succ_pos qASize))) 0 s0.succ.succ)) =
        (fun _ => omegaBarBits .negInf) := by
      funext s0
      change encodeNMax (clamp01 (if s0.succ =
        (if h : qASize + 1 = 0 then _ else Fin.mk ((a.val * (qASize + 1) + 0) % (qASize + 1)) _)
        then _ else _)) = omegaBarBits .negInf
      rw [dite_eq_right_of_eq_false (eq_false hq), huEq, ite_eq_right (Fin.succ_ne_zero s0)]; rfl
    rw [hc0, hc1, hrest]
  have hrow1 : encodeNMaxVec (qASize + 2)
      ((redA A).trans (packPair a (Fin.mk 0 (Nat.succ_pos qASize))) (Fin.succ 0)) =
      omegaBarBits .negInf ++ omegaBarBits .zero ++ encodeFinList qASize (fun _ => omegaBarBits .negInf) := by
    dsimp only [encodeNMaxVec, encodeFinList]; rw [List.append_assoc]
    have hc0 : encodeNMax ((redA A).trans (packPair a (Fin.mk 0 (Nat.succ_pos qASize))) (Fin.succ 0) 0) =
        omegaBarBits .negInf := rfl
    have hc1 : encodeNMax ((redA A).trans (packPair a (Fin.mk 0 (Nat.succ_pos qASize))) (Fin.succ 0) (Fin.succ 0)) =
        omegaBarBits .zero := by
      change encodeNMax (clamp01 (if (0 : Fin (qASize + 1)) =
        (if h : qASize + 1 = 0 then _ else Fin.mk ((a.val * (qASize + 1) + 0) % (qASize + 1)) _)
        then _ else _)) = omegaBarBits .zero
      rw [dite_eq_right_of_eq_false (eq_false hq), huEq, ite_eq_left rfl]; rfl
    have hrest : (fun s0 : Fin qASize =>
        encodeNMax ((redA A).trans (packPair a (Fin.mk 0 (Nat.succ_pos qASize))) (Fin.succ 0) s0.succ.succ)) =
        (fun _ => omegaBarBits .negInf) := by
      funext s0
      change encodeNMax (clamp01 (if s0.succ =
        (if h : qASize + 1 = 0 then _ else Fin.mk ((a.val * (qASize + 1) + 0) % (qASize + 1)) _)
        then _ else _)) = omegaBarBits .negInf
      rw [dite_eq_right_of_eq_false (eq_false hq), huEq, ite_eq_right (Fin.succ_ne_zero s0)]; rfl
    rw [hc0, hc1, hrest]
  have hrow2 : (fun r0 : Fin qASize => encodeNMaxVec (qASize + 2)
      ((redA A).trans (packPair a (Fin.mk 0 (Nat.succ_pos qASize))) r0.succ.succ)) =
      (fun _ => omegaBarBits .negInf ++ omegaBarBits .negInf ++
        encodeFinList qASize (fun _ => omegaBarBits .negInf)) := by
    funext r0; dsimp only [encodeNMaxVec, encodeFinList]; rw [List.append_assoc]
    have hc0 : encodeNMax ((redA A).trans (packPair a (Fin.mk 0 (Nat.succ_pos qASize))) r0.succ.succ 0) =
        omegaBarBits .negInf := rfl
    have hc1 : encodeNMax ((redA A).trans (packPair a (Fin.mk 0 (Nat.succ_pos qASize))) r0.succ.succ (Fin.succ 0)) =
        omegaBarBits .negInf := by
      change encodeNMax (clamp01 (if (0 : Fin (qASize + 1)) =
        (if h : qASize + 1 = 0 then _ else Fin.mk ((a.val * (qASize + 1) + 0) % (qASize + 1)) _)
        then _ else _)) = omegaBarBits .negInf
      rw [dite_eq_right_of_eq_false (eq_false hq), huEq, ite_eq_left rfl]; rfl
    have hrest : (fun s0 : Fin qASize =>
        encodeNMax ((redA A).trans (packPair a (Fin.mk 0 (Nat.succ_pos qASize))) r0.succ.succ s0.succ.succ)) =
        (fun _ => omegaBarBits .negInf) := by
      funext s0
      change encodeNMax (clamp01 (if s0.succ =
        (if h : qASize + 1 = 0 then _ else Fin.mk ((a.val * (qASize + 1) + 0) % (qASize + 1)) _)
        then _ else _)) = omegaBarBits .negInf
      rw [dite_eq_right_of_eq_false (eq_false hq), huEq, ite_eq_right (Fin.succ_ne_zero s0)]; rfl
    rw [hc0, hc1, hrest]
  dsimp only [encodeNMaxMat, encodeFinList]
  rw [hrow0, hrow1, hrow2, <- List.append_assoc]

private theorem redA_trans_succ_encode {sigmaSize qASize : Nat}
    (A : MaxPlusAutomaton sigmaSize qASize) (a : Fin sigmaSize) (u0 : Fin qASize) :
    encodeNMaxMat (qASize + 2) (qASize + 2) ((redA A).trans (packPair a u0.succ)) =
      (omegaBarBits .negInf ++ omegaBarBits .negInf ++
        encodeFinList qASize (fun s0 => if s0 = u0 then omegaBarBits (row0ValBar A a u0) else omegaBarBits .negInf)) ++
      (omegaBarBits .negInf ++ omegaBarBits .negInf ++
        encodeFinList qASize (fun _ => omegaBarBits .negInf)) ++
      encodeFinList qASize (fun r0 =>
        omegaBarBits .negInf ++ omegaBarBits .negInf ++
          encodeFinList qASize (fun s0 =>
            if s0 = u0 then omegaBarBits (NMax.bar (A.trans a r0 u0)) else omegaBarBits .negInf)) := by
  have hq : Not (qASize + 1 = 0) := Nat.succ_ne_zero qASize
  have hdiv : (a.val * (qASize + 1) + u0.succ.val) / (qASize + 1) = a.val := by
    rw [Nat.mul_comm, Nat.mul_add_div (Nat.succ_pos qASize), Nat.div_eq_of_lt u0.succ.isLt, Nat.add_zero]
  have hmod : (a.val * (qASize + 1) + u0.succ.val) % (qASize + 1) = u0.succ.val := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt u0.succ.isLt]
  have haEq : (Fin.mk ((a.val * (qASize + 1) + u0.succ.val) / (qASize + 1)) (by omega)) = a := Fin.ext hdiv
  have huEq : (Fin.mk ((a.val * (qASize + 1) + u0.succ.val) % (qASize + 1)) (Nat.mod_lt _ (Nat.succ_pos qASize))) =
      u0.succ := Fin.ext hmod
  have hrow0 : encodeNMaxVec (qASize + 2) ((redA A).trans (packPair a u0.succ) 0) =
      omegaBarBits .negInf ++ omegaBarBits .negInf ++
        encodeFinList qASize
          (fun s0 => if s0 = u0 then omegaBarBits (row0ValBar A a u0) else omegaBarBits .negInf) := by
    dsimp only [encodeNMaxVec, encodeFinList]; rw [List.append_assoc]
    have hc0 : encodeNMax ((redA A).trans (packPair a u0.succ) 0 0) = omegaBarBits .negInf := rfl
    have hc1 : encodeNMax ((redA A).trans (packPair a u0.succ) 0 (Fin.succ 0)) = omegaBarBits .negInf := by
      change encodeNMax (clamp01 (if (0 : Fin (qASize + 1)) =
        (if h : qASize + 1 = 0 then _ else Fin.mk ((a.val * (qASize + 1) + u0.succ.val) % (qASize + 1)) _)
        then _ else _)) = omegaBarBits .negInf
      rw [dite_eq_right_of_eq_false (eq_false hq), huEq, ite_eq_right (Fin.succ_ne_zero u0).symm]; rfl
    have hrest : (fun s0 : Fin qASize => encodeNMax ((redA A).trans (packPair a u0.succ) 0 s0.succ.succ)) =
        (fun s0 => if s0 = u0 then omegaBarBits (row0ValBar A a u0) else omegaBarBits .negInf) := by
      funext s0
      change encodeNMax (clamp01 (if s0.succ =
        (if h : qASize + 1 = 0 then _ else Fin.mk ((a.val * (qASize + 1) + u0.succ.val) % (qASize + 1)) _)
        then _ else _)) = _
      rw [dite_eq_right_of_eq_false (eq_false hq), huEq]
      by_cases hsu : s0 = u0
      . subst hsu; rw [ite_eq_left rfl, ite_eq_left rfl, encodeNMax_clamp01, nmax_bar_finMax, finMax_omegaBar_succ]
        have hhead : forall (x : Fin sigmaSize) (z : Fin (qASize + 1)), Not (z = 0) ->
            NMax.bar (NMax.add ((MaxPlusAutomaton.totalizeZero (clampAut A)).init 0)
              ((MaxPlusAutomaton.totalizeZero (clampAut A)).trans x 0 z)) = OmegaBar.negInf := fun _ z hz => by
          cases z using Fin.cases with | zero => exact absurd rfl hz | succ _ => rfl
        rw [hhead _ _ (by intro h; have hv := congrArg Fin.val h; change s0.val + 1 = 0 at hv; omega),
          omegaBar_max_bot_left]
        congr 1; dsimp only [row0ValBar]; congr 1; funext p0
        have htr : forall (x : Fin sigmaSize) (z : Fin (qASize + 1)), x = a -> z = s0.succ ->
            NMax.bar (NMax.add ((MaxPlusAutomaton.totalizeZero (clampAut A)).init p0.succ)
              ((MaxPlusAutomaton.totalizeZero (clampAut A)).trans x p0.succ z)) =
            OmegaBar.add (NMax.bar (A.init p0)) (NMax.bar (A.trans a p0 s0)) := fun x z hx hz => by
          subst hx; subst hz; dsimp only [MaxPlusAutomaton.totalizeZero, Fin.cases_succ, clampAut]
          rw [lem4_2_add, nmax_bar_clamp01, nmax_bar_clamp01]
        refine htr _ _ (Fin.ext ?_) (Fin.ext rfl)
        change (if h : qASize + 1 = 0 then _ else Fin.mk ((a.val * (qASize + 1) + s0.succ.val) / (qASize + 1)) _).val =
          a.val
        rw [dite_eq_right_of_eq_false (eq_false hq)]; exact hdiv
      . rw [ite_eq_right (fun h => hsu (Fin.succ_inj.mp h)), ite_eq_right hsu]; rfl
    rw [hc0, hc1, hrest]
  have hrow1 : encodeNMaxVec (qASize + 2) ((redA A).trans (packPair a u0.succ) (Fin.succ 0)) =
      omegaBarBits .negInf ++ omegaBarBits .negInf ++ encodeFinList qASize (fun _ => omegaBarBits .negInf) := by
    dsimp only [encodeNMaxVec, encodeFinList]; rw [List.append_assoc]
    have hc0 : encodeNMax ((redA A).trans (packPair a u0.succ) (Fin.succ 0) 0) = omegaBarBits .negInf := rfl
    have hc1 : encodeNMax ((redA A).trans (packPair a u0.succ) (Fin.succ 0) (Fin.succ 0)) = omegaBarBits .negInf := by
      change encodeNMax (clamp01 (if (0 : Fin (qASize + 1)) =
        (if h : qASize + 1 = 0 then _ else Fin.mk ((a.val * (qASize + 1) + u0.succ.val) % (qASize + 1)) _)
        then _ else _)) = omegaBarBits .negInf
      rw [dite_eq_right_of_eq_false (eq_false hq), huEq, ite_eq_right (Fin.succ_ne_zero u0).symm]; rfl
    have hrest : (fun s0 : Fin qASize => encodeNMax ((redA A).trans (packPair a u0.succ) (Fin.succ 0) s0.succ.succ)) =
        (fun _ => omegaBarBits .negInf) := by
      funext s0
      change encodeNMax (clamp01 (if s0.succ =
        (if h : qASize + 1 = 0 then _ else Fin.mk ((a.val * (qASize + 1) + u0.succ.val) % (qASize + 1)) _)
        then _ else _)) = omegaBarBits .negInf
      rw [dite_eq_right_of_eq_false (eq_false hq), huEq]
      by_cases hsu : s0 = u0
      . subst hsu; rw [ite_eq_left rfl]; rfl
      . rw [ite_eq_right (fun h => hsu (Fin.succ_inj.mp h))]; rfl
    rw [hc0, hc1, hrest]
  have hrow2 : (fun r0 : Fin qASize => encodeNMaxVec (qASize + 2) ((redA A).trans (packPair a u0.succ) r0.succ.succ)) =
      (fun r0 => omegaBarBits .negInf ++ omegaBarBits .negInf ++
        encodeFinList qASize (fun s0 =>
          if s0 = u0 then omegaBarBits (NMax.bar (A.trans a r0 u0)) else omegaBarBits .negInf)) := by
    funext r0; dsimp only [encodeNMaxVec, encodeFinList]; rw [List.append_assoc]
    have hc0 : encodeNMax ((redA A).trans (packPair a u0.succ) r0.succ.succ 0) = omegaBarBits .negInf := rfl
    have hc1 : encodeNMax ((redA A).trans (packPair a u0.succ) r0.succ.succ (Fin.succ 0)) = omegaBarBits .negInf := by
      change encodeNMax (clamp01 (if (0 : Fin (qASize + 1)) =
        (if h : qASize + 1 = 0 then _ else Fin.mk ((a.val * (qASize + 1) + u0.succ.val) % (qASize + 1)) _)
        then _ else _)) = omegaBarBits .negInf
      rw [dite_eq_right_of_eq_false (eq_false hq), huEq, ite_eq_right (Fin.succ_ne_zero u0).symm]; rfl
    have hrest : (fun s0 : Fin qASize =>
        encodeNMax ((redA A).trans (packPair a u0.succ) r0.succ.succ s0.succ.succ)) =
        (fun s0 => if s0 = u0 then omegaBarBits (NMax.bar (A.trans a r0 u0)) else omegaBarBits .negInf) := by
      funext s0
      change encodeNMax (clamp01 (if s0.succ =
        (if h : qASize + 1 = 0 then _ else Fin.mk ((a.val * (qASize + 1) + u0.succ.val) % (qASize + 1)) _)
        then _ else _)) = _
      rw [dite_eq_right_of_eq_false (eq_false hq), huEq]
      by_cases hsu : s0 = u0
      . subst hsu; rw [ite_eq_left rfl, ite_eq_left rfl]
        have htr : forall x : Fin sigmaSize, x = a ->
            encodeNMax (clamp01 ((MaxPlusAutomaton.totalizeZero (clampAut A)).trans x r0.succ s0.succ)) =
              omegaBarBits (NMax.bar (A.trans a r0 s0)) := fun x hx => by
          subst hx; dsimp only [MaxPlusAutomaton.totalizeZero, Fin.cases_succ, clampAut]
          rw [encodeNMax_clamp01, nmax_bar_clamp01]
        refine htr _ (Fin.ext ?_)
        change (if h : qASize + 1 = 0 then _ else Fin.mk ((a.val * (qASize + 1) + s0.succ.val) / (qASize + 1)) _).val =
          a.val
        rw [dite_eq_right_of_eq_false (eq_false hq)]; exact hdiv
      . rw [ite_eq_right (fun h => hsu (Fin.succ_inj.mp h)), ite_eq_right hsu]; rfl
    rw [hc0, hc1, hrest]
  dsimp only [encodeNMaxMat, encodeFinList]
  rw [hrow0, hrow1, hrow2, <- List.append_assoc]

private def encodeFinPrefix (n : Nat) (f : Fin n -> List Bool) : (k : Nat) -> k <= n -> List Bool
  | 0, _ => []
  | k + 1, hk => encodeFinPrefix n f k (Nat.le_of_succ_le hk) ++ f (Fin.mk k hk)

private theorem encodeFinPrefix_succ_eq : forall (n : Nat) (f : Fin (n + 1) -> List Bool) (k : Nat) (hk : k <= n),
    encodeFinPrefix (n + 1) f (k + 1) (Nat.succ_le_succ hk) =
      f 0 ++ encodeFinPrefix n (fun i => f i.succ) k hk := by
  intro n f k; induction k with
  | zero => intro _; simp only [encodeFinPrefix, List.nil_append, List.append_nil]; rfl
  | succ k ih =>
    intro hk
    change encodeFinPrefix (n + 1) f (k + 1) (Nat.succ_le_succ (Nat.le_of_succ_le hk)) ++
      f (Fin.mk (k + 1) (Nat.succ_le_succ hk)) =
      f 0 ++ (encodeFinPrefix n (fun i => f i.succ) k (Nat.le_of_succ_le hk) ++ f (Fin.mk k hk).succ)
    rw [ih (Nat.le_of_succ_le hk), List.append_assoc]; rfl

private theorem encodeFinPrefix_full : forall (n : Nat) (f : Fin n -> List Bool),
    encodeFinPrefix n f n (Nat.le_refl n) = encodeFinList n f := by
  intro n; induction n with
  | zero => intro _; rfl
  | succ n ih =>
    intro f; rw [encodeFinPrefix_succ_eq n f n (Nat.le_refl n), ih (fun i => f i.succ)]; rfl

private theorem encodeFinPrefix_congr {n1 n2 : Nat} (f1 : Fin n1 -> List Bool)
    (f2 : Fin n2 -> List Bool) (k : Nat) (h1 : k <= n1) (h2 : k <= n2)
    (heq : forall (j : Nat) (hj1 : j < n1) (hj2 : j < n2), f1 (Fin.mk j hj1) = f2 (Fin.mk j hj2)) :
    encodeFinPrefix n1 f1 k h1 = encodeFinPrefix n2 f2 k h2 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    dsimp only [encodeFinPrefix]
    rw [ih (Nat.le_of_succ_le h1) (Nat.le_of_succ_le h2), heq k h1 h2]

private theorem encodeFinPrefix_eq_of_eq (n : Nat) (f : Fin n -> List Bool) {k1 k2 : Nat}
    (heq : k1 = k2) (h1 : k1 <= n) (h2 : k2 <= n) :
    encodeFinPrefix n f k1 h1 = encodeFinPrefix n f k2 h2 := by
  subst heq; rfl

private theorem encodeFinPrefix_add (n : Nat) (f : Fin n -> List Bool) (a b : Nat) (hab : a + b <= n) :
    encodeFinPrefix n f (a + b) hab =
      encodeFinPrefix n f a (by omega) ++
        encodeFinPrefix b (fun j => f (Fin.mk (a + j.val) (by omega))) b (Nat.le_refl b) := by
  induction b with
  | zero => simp only [Nat.add_zero, encodeFinPrefix, List.append_nil]
  | succ b ih =>
    have hstep : encodeFinPrefix n f (a + (b + 1)) hab =
        encodeFinPrefix n f (a + b) (by omega) ++ f (Fin.mk (a + b) (by omega)) := rfl
    rw [hstep, ih (by omega), List.append_assoc]
    congr 1
    dsimp only [encodeFinPrefix]
    congr 1
    exact encodeFinPrefix_congr _ _ b (Nat.le_refl b) (Nat.le_of_succ_le (Nat.le_refl _)) (fun _ _ _ => rfl)

private theorem encodeFinList_mul (a b : Nat) (f : Fin (a * b) -> List Bool) :
    encodeFinList (a * b) f = encodeFinList a (fun i => encodeFinList b (fun j => f (packPair i j))) := by
  rw [<- encodeFinPrefix_full (a * b) f, <- encodeFinPrefix_full a]
  have haux : forall (k : Nat) (hk : k <= a),
      encodeFinPrefix (a * b) f (k * b) (Nat.mul_le_mul_right b hk) =
        encodeFinPrefix a (fun i => encodeFinList b (fun j => f (packPair i j))) k hk := by
    intro k; induction k with
    | zero => intro _; simp only [Nat.zero_mul, encodeFinPrefix]
    | succ k ih =>
      intro hk
      have hmul : (k + 1) * b = k * b + b := by rw [Nat.add_mul, Nat.one_mul]
      have h1 := encodeFinPrefix_add (a * b) f (k * b) b (by rw [<- hmul]; exact Nat.mul_le_mul_right b hk)
      have h2 := encodeFinPrefix_eq_of_eq (a * b) f hmul (Nat.mul_le_mul_right b hk)
        (by rw [<- hmul]; exact Nat.mul_le_mul_right b hk)
      rw [h2, h1, ih (Nat.le_of_succ_le hk)]
      dsimp only [encodeFinPrefix]; congr 1
      rw [<- encodeFinPrefix_full b]
      exact encodeFinPrefix_congr _ _ b (Nat.le_refl b) (Nat.le_refl b) (fun _ _ _ => rfl)
  exact haux a (Nat.le_refl a)

private theorem encodeUnary_eq_append (n : Nat) :
    encodeUnary n = encodeFinList n (fun _ => [true]) ++ [false] := by
  induction n with
  | zero => rfl
  | succ n ih => dsimp only [encodeUnary, encodeFinList]; rw [ih]; rfl

private theorem length_encodeFinList_const (c : Nat) : forall (n : Nat) (f : Fin n -> List Bool),
    (forall i, (f i).length = c) -> (encodeFinList n f).length = n * c := by
  intro n; induction n with
  | zero => intro _ _; rw [Nat.zero_mul]; rfl
  | succ n ih =>
    intro f hf; dsimp only [encodeFinList]; rw [List.length_append, hf 0, ih (fun i => f i.succ) (fun i => hf i.succ)]
    rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]

private theorem length_encodeNMax_redA_entry {sigmaSize qASize : Nat} (A : MaxPlusAutomaton sigmaSize qASize) :
    (forall p, (encodeNMax ((redA A).init p)).length = 2) /\
    (forall q, (encodeNMax ((redA A).final q)).length = 2) /\
    (forall x p q, (encodeNMax ((redA A).trans x p q)).length = 2) := by
  refine And.intro (fun p => ?_) (And.intro (fun q => ?_) (fun x p q => ?_))
  . dsimp only [redA, clampAut]; rw [encodeNMax_clamp01, length_omegaBarBits]
  . dsimp only [redA, clampAut]; rw [encodeNMax_clamp01, length_omegaBarBits]
  . dsimp only [redA, clampAut]; rw [encodeNMax_clamp01, length_omegaBarBits]

private theorem length_encodeNMax_redB_entry {sigmaSize qASize qBSize : Nat}
    (B : MaxPlusAutomaton sigmaSize qBSize) :
    (forall i, (encodeNMax ((redB (qASize := qASize) B).init i)).length = 2) /\
    (forall j, (encodeNMax ((redB (qASize := qASize) B).final j)).length = 2) /\
    (forall x i j, (encodeNMax ((redB (qASize := qASize) B).trans x i j)).length = 2) := by
  have hcl : forall w : NMax, (encodeNMax (clamp01 w)).length = 2 := fun w => by
    rw [encodeNMax_clamp01, length_omegaBarBits]
  refine And.intro (fun i => ?_) (And.intro (fun j => ?_) (fun x i j => ?_))
  . dsimp only [redB, MaxPlusAutomaton.detReduceB, MaxPlusAutomaton.totalizeZero]
    cases i using Fin.cases with | zero => rfl | succ i' => exact hcl _
  . dsimp only [redB, MaxPlusAutomaton.detReduceB, MaxPlusAutomaton.totalizeZero]
    cases j using Fin.cases with | zero => rfl | succ j' => exact hcl _
  . dsimp only [redB, MaxPlusAutomaton.detReduceB, MaxPlusAutomaton.totalizeZero]
    cases i using Fin.cases with
    | zero => cases j using Fin.cases <;> rfl
    | succ i' => cases j using Fin.cases with | zero => rfl | succ j' => exact hcl _

private theorem redPair_arith_bound {s qA qB n : Nat} (hb : s + qA + qB + 3 <= n) :
    s * (qA + 1) + 1 + (qA + 2 + 1) + (qB + 1 + 1) +
      (qA + 2) * 2 + (qA + 2) * 2 + s * (qA + 1) * ((qA + 2) * ((qA + 2) * 2)) +
      (qB + 1) * 2 + (qB + 1) * 2 + s * (qA + 1) * ((qB + 1) * ((qB + 1) * 2)) + 1 <=
      8 * (n + 1) ^ 4 := by
  let m := n + 1
  have hm4 : 4 <= m := by omega
  have hm4eq : m ^ 4 = (m * m) * (m * m) := by
    rw [show (4 : Nat) = 2 + 2 from rfl, Nat.pow_add, Nat.pow_two]
  have hSig' : s * (qA + 1) <= m * m := Nat.mul_le_mul (by omega) (by omega)
  have hQA2Sq : (qA + 2) * (qA + 2) <= m * m := Nat.mul_le_mul (by omega) (by omega)
  have hQB1Sq : (qB + 1) * (qB + 1) <= m * m := Nat.mul_le_mul (by omega) (by omega)
  have hmul3 : forall x y : Nat, x * (y * (y * 2)) = 2 * (x * (y * y)) := by
    intro x y
    calc x * (y * (y * 2))
        = x * ((y * y) * 2) := by rw [<- Nat.mul_assoc y y 2]
      _ = (x * (y * y)) * 2 := by rw [<- Nat.mul_assoc]
      _ = 2 * (x * (y * y)) := Nat.mul_comm _ _
  have hTrA : s * (qA + 1) * ((qA + 2) * ((qA + 2) * 2)) <= 2 * m ^ 4 := by
    rw [hmul3, hm4eq]; exact Nat.mul_le_mul_left 2 (Nat.mul_le_mul hSig' hQA2Sq)
  have hTrB : s * (qA + 1) * ((qB + 1) * ((qB + 1) * 2)) <= 2 * m ^ 4 := by
    rw [hmul3, hm4eq]; exact Nat.mul_le_mul_left 2 (Nat.mul_le_mul hSig' hQB1Sq)
  have hm1_le_mm : m <= m * m := by
    have := Nat.mul_le_mul_left m (show 1 <= m by omega); rw [Nat.mul_one] at this; exact this
  have hmm_le_m4 : m * m <= m ^ 4 := by
    rw [hm4eq]
    have h1 : 1 <= m * m := by have := Nat.mul_le_mul hm4 hm4; omega
    have := Nat.mul_le_mul_left (m * m) h1; rw [Nat.mul_one] at this; exact this
  have h5m_le : 5 * m <= m ^ 4 := by
    have h1 : 5 <= m * m := by have := Nat.mul_le_mul hm4 hm4; omega
    have h2 : 5 * m <= (m * m) * m := Nat.mul_le_mul_right m h1
    have h3 : (m * m) * m <= (m * m) * (m * m) := Nat.mul_le_mul_left (m * m) hm1_le_mm
    rw [hm4eq]; exact Nat.le_trans h2 h3
  have hSig4 : s * (qA + 1) <= m ^ 4 := Nat.le_trans hSig' hmm_le_m4
  change s * (qA + 1) + 1 + (qA + 2 + 1) + (qB + 1 + 1) +
    (qA + 2) * 2 + (qA + 2) * 2 + s * (qA + 1) * ((qA + 2) * ((qA + 2) * 2)) +
    (qB + 1) * 2 + (qB + 1) * 2 + s * (qA + 1) * ((qB + 1) * ((qB + 1) * 2)) + 1 <= 8 * m ^ 4
  omega

private theorem redPair_length_bound {sigmaSize qASize qBSize : Nat}
    (A : MaxPlusAutomaton sigmaSize qASize) (B : MaxPlusAutomaton sigmaSize qBSize) :
    (encodeMaxPlusPair (redA A) (redB (qASize := qASize) B)).length + 1 <=
      8 * ((encodeMaxPlusPair A B).length + 1) ^ 4 := by
  have hb := encodeMaxPlusPair_length_bounds A B
  generalize hn : (encodeMaxPlusPair A B).length = n at hb |-
  have hEA := length_encodeNMax_redA_entry A
  have hEB := length_encodeNMax_redB_entry (qASize := qASize) B
  have hVec : forall m (f : Fin m -> NMax), (forall i, (encodeNMax (f i)).length = 2) ->
      (encodeNMaxVec m f).length = m * 2 :=
    fun m f hf => length_encodeFinList_const 2 m _ hf
  have hMat : forall m (M : Mat NMax m m), (forall i j, (encodeNMax (M i j)).length = 2) ->
      (encodeNMaxMat m m M).length = m * (m * 2) :=
    fun m M hM => length_encodeFinList_const (m * 2) m _ (fun i => hVec m (M i) (hM i))
  have hTr : forall s m (T : Fin s -> Mat NMax m m), (forall a i j, (encodeNMax (T a i j)).length = 2) ->
      (encodeNMaxTrans s m T).length = s * (m * (m * 2)) :=
    fun s m T hT => length_encodeFinList_const (m * (m * 2)) s _ (fun a => hMat m (T a) (hT a))
  dsimp only [encodeMaxPlusPair]
  simp only [List.length_append, length_encodeUnary]
  rw [hVec _ _ hEA.1, hVec _ _ hEA.2.1, hTr _ _ _ hEA.2.2,
      hVec _ _ hEB.1, hVec _ _ hEB.2.1, hTr _ _ _ hEB.2.2]
  exact redPair_arith_bound (by omega : sigmaSize + qASize + qBSize + 3 <= n)

private theorem polyBound_compose_red (cM dM n : Nat) {L : Nat} (hL : L + 1 <= 8 * (n + 1) ^ 4) :
    polyBound cM dM L <= polyBound (cM * 8 ^ dM + 8) (4 * dM + 4) n /\
    polyBound 8 4 n <= polyBound (cM * 8 ^ dM + 8) (4 * dM + 4) n := by
  have h1 : (L + 1) ^ dM <= (8 * (n + 1) ^ 4) ^ dM := Nat.pow_le_pow_left hL dM
  rw [Nat.mul_pow, <- Nat.pow_mul] at h1
  have hpos : 1 <= (n + 1) ^ 4 := Nat.pow_pos (Nat.succ_pos n)
  have hexp : (n + 1) ^ (4 * dM) <= (n + 1) ^ (4 * dM + 4) := by
    rw [Nat.pow_add]; have := Nat.mul_le_mul_left ((n + 1) ^ (4 * dM)) hpos; rw [Nat.mul_one] at this; exact this
  have hpow8 : 1 <= 8 ^ dM := Nat.pow_pos (by omega)
  have hc1 : cM <= cM * 8 ^ dM := by
    have := Nat.mul_le_mul_left cM hpow8; rw [Nat.mul_one] at this; exact this
  have hterm : cM * (L + 1) ^ dM <= (cM * 8 ^ dM) * (n + 1) ^ (4 * dM + 4) := by
    have ha := Nat.mul_le_mul_left cM h1
    rw [<- Nat.mul_assoc] at ha
    exact Nat.le_trans ha (Nat.mul_le_mul_left (cM * 8 ^ dM) hexp)
  have hexp4 : (n + 1) ^ 4 <= (n + 1) ^ (4 * dM + 4) := by
    rw [Nat.add_comm (4 * dM) 4, Nat.pow_add]
    have := Nat.mul_le_mul_left ((n + 1) ^ 4) (Nat.pow_pos (Nat.succ_pos n) (n := 4 * dM))
    rw [Nat.mul_one] at this; exact this
  have h8term : 8 * (n + 1) ^ 4 <= 8 * (n + 1) ^ (4 * dM + 4) := Nat.mul_le_mul_left 8 hexp4
  dsimp only [polyBound]
  rw [Nat.add_mul]
  exact And.intro (by omega) (by omega)

/-! ### Sequential Bit-Stream Specification and `eqUnaryLen` -/

private def writeBitsAt {alpha : Nat} (h3 : 3 <= alpha) (f : Nat -> Fin alpha) (pos : Nat) :
    List Bool -> Nat -> Fin alpha
  | [] => f
  | b :: bs => writeBitsAt h3 (writeTape f pos (boolSym h3 b)) (pos + 1) bs

private theorem writeBitsAt_append {alpha : Nat} (h3 : 3 <= alpha) (f : Nat -> Fin alpha) (pos : Nat)
    (xs ys : List Bool) :
    writeBitsAt h3 f pos (xs ++ ys) = writeBitsAt h3 (writeBitsAt h3 f pos xs) (pos + xs.length) ys := by
  induction xs generalizing f pos with
  | nil => simp only [List.nil_append, List.length_nil, Nat.add_zero, writeBitsAt]
  | cons b tl ih =>
    dsimp only [List.cons_append, writeBitsAt, List.length_cons]
    rw [ih (writeTape f pos (boolSym h3 b)) (pos + 1)]
    have ha : pos + 1 + tl.length = pos + (tl.length + 1) := by omega
    rw [ha]

private theorem writeBitsAt_eq {alpha : Nat} (h3 : 3 <= alpha) (f : Nat -> Fin alpha) (pos : Nat)
    (bs : List Bool) (i : Nat) :
    writeBitsAt h3 f pos bs i =
      if pos <= i /\ i < pos + bs.length then initTape alpha h3 bs (i - pos) else f i := by
  induction bs generalizing f pos with
  | nil =>
    dsimp only [writeBitsAt, List.length_nil]
    exact (ite_eq_right (fun h => by omega)).symm
  | cons b tl ih =>
    dsimp only [writeBitsAt, List.length_cons]
    rw [ih (writeTape f pos (boolSym h3 b)) (pos + 1)]
    by_cases hgt : pos + 1 <= i /\ i < pos + 1 + tl.length
    . rw [ite_eq_left hgt, ite_eq_left (by omega)]
      have hsub : i - pos = (i - (pos + 1)) + 1 := by omega
      rw [hsub]; rfl
    . rw [ite_eq_right hgt]
      by_cases heq : i = pos
      . subst heq
        rw [writeTape_self, ite_eq_left (by omega), Nat.sub_self]
        cases b <;> rfl
      . rw [writeTape_ne _ _ heq, ite_eq_right (fun h => hgt (by omega))]

private theorem writeBitsAt_zero_eq_initTape {alpha : Nat} (h3 : 3 <= alpha) (bs : List Bool) :
    writeBitsAt h3 (fun _ => Fin.mk 0 (by omega)) 0 bs = initTape alpha h3 bs := by
  funext i; rw [writeBitsAt_eq]
  by_cases hi : i < bs.length
  . rw [ite_eq_left (And.intro (Nat.zero_le i) (by omega)), Nat.sub_zero]
  . rw [ite_eq_right (fun h => hi (by omega))]
    apply Fin.ext; exact (initTape_of_ge h3 bs i (by omega)).symm

private def eqUnaryLen {k alpha : Nat} (h3 : 3 <= alpha) (t1 t2 tRes : Fin k) : MProg k alpha :=
  .seq (.write tRes (boolSym h3 true))
    (.seq (.whileSym t1 (fun a => decide (Not (a.val = 0)))
            (.seq (.cond t2 (fun b => decide (Not (b.val = 0)))
                    (.move t2 .right)
                    (.write tRes (boolSym h3 false)))
                  (.move t1 .right)))
      (.seq (.cond t2 (fun b => decide (b.val = 0)) .skip (.write tRes (boolSym h3 false)))
            (.seq (rewind t1) (rewind t2))))

private theorem eqUnaryLen_isDet {k alpha : Nat} (h3 : 3 <= alpha) (t1 t2 tRes : Fin k) :
    (eqUnaryLen h3 t1 t2 tRes).isDet = true := by
  dsimp only [eqUnaryLen, MProg.isDet, MProg.write, MProg.move]
  rw [MProg.cond_isDet rfl rfl, MProg.cond_isDet rfl rfl, rewind_isDet, rewind_isDet]; rfl

private theorem eqUnaryLen_eval {k alpha S n1 n2 : Nat} (h3 : 3 <= alpha) {t1 t2 tRes : Fin k}
    {st : MState k alpha}
    (h12 : Not (t1 = t2)) (h1R : Not (t1 = tRes)) (h2R : Not (t2 = tRes))
    (hsp : st.InSpace S) (hh1 : st.heads t1 = 0) (hh2 : st.heads t2 = 0)
    (hn1 : n1 < S) (hn2 : n2 < S)
    (hu1 : IsUnaryLen (st.tapes t1) n1) (hu2 : IsUnaryLen (st.tapes t2) n2) :
    EvalMProg S (eqUnaryLen h3 t1 t2 tRes) st
      (st.write tRes (boolSym h3 (decide (n1 = n2)))) := by
  let m2 (i : Nat) : Nat := if i <= n2 then i else n2
  let inv (i : Nat) : MState k alpha :=
    ((st.write tRes (boolSym h3 (decide (i <= n2)))).setHead t1 i).setHead t2 (m2 i)
  have hspInv : forall i, i <= n1 -> (inv i).InSpace S := fun i hi =>
    MState.inSpace_setHead t2 (m2 i)
      (MState.inSpace_setHead t1 i
        (evalMProg_inSpace (EvalMProg.write (t := tRes) (v := boolSym h3 (decide (i <= n2))) hsp)).2 (by omega))
      (by dsimp only [m2]; by_cases h : i <= n2
          . rw [ite_eq_left h]; omega
          . rw [ite_eq_right h]; omega)
  have hinit : EvalMProg S (.write tRes (boolSym h3 true)) st (inv 0) := by
    have h0 : inv 0 = st.write tRes (boolSym h3 true) := by
      dsimp only [inv, m2]; rw [decide_eq_true (Nat.zero_le n2), ite_eq_left (Nat.zero_le n2)]
      have ha : (st.write tRes (boolSym h3 true)).heads t1 = 0 := hh1
      have hb : (st.write tRes (boolSym h3 true)).heads t2 = 0 := hh2
      have h1 : (st.write tRes (boolSym h3 true)).setHead t1 0 = st.write tRes (boolSym h3 true) := by
        rw [<- ha, MState.setHead_same]
      rw [h1, <- hb, MState.setHead_same]
    rw [h0]; exact EvalMProg.write hsp
  let body : MProg k alpha :=
    .seq (.cond t2 (fun b => decide (Not (b.val = 0))) (.move t2 .right) (.write tRes (boolSym h3 false)))
         (.move t1 .right)
  have hloop : forall rem i : Nat, i + rem = n1 ->
      EvalMProg S (.whileSym t1 (fun a => decide (Not (a.val = 0))) body) (inv i) (inv n1) := by
    intro rem; induction rem with
    | zero =>
      intro i hi; have heq : i = n1 := by omega
      subst heq
      have hp : decide (Not (((inv i).read t1).val = 0)) = false := decide_eq_false (fun h => h (by
        dsimp only [MState.read, inv, MState.setHead, MState.write]
        rw [ite_eq_right h12, ite_eq_left rfl, ite_eq_right h1R]; exact hu1.2))
      exact EvalMProg.whileSymDone (hspInv i (Nat.le_refl i)) hp
    | succ rem ih =>
      intro i hi; have hilt : i < n1 := by omega
      have hspi := hspInv i (Nat.le_of_lt hilt)
      have hp1 : decide (Not (((inv i).read t1).val = 0)) = true := decide_eq_true (by
        dsimp only [MState.read, inv, MState.setHead, MState.write]
        rw [ite_eq_right h12, ite_eq_left rfl, ite_eq_right h1R]; exact hu1.1 i hilt)
      have hr2 : (inv i).read t2 = st.tapes t2 (m2 i) := by
        dsimp only [MState.read, inv, MState.setHead, MState.write]; rw [ite_eq_left rfl, ite_eq_right h2R]
      have hstepBody : EvalMProg S body (inv i) (inv (i + 1)) := by
        by_cases hlt2 : i < n2
        . have hmin1 : m2 i = i := ite_eq_left (Nat.le_of_lt hlt2)
          have hmin2 : m2 (i + 1) = i + 1 := ite_eq_left hlt2
          have hp2 : decide (Not (((inv i).read t2).val = 0)) = true := by
            rw [hr2, hmin1]; exact decide_eq_true (hu2.1 i hlt2)
          have hm2 := EvalMProg.move (t := t2) (mv := .right) hspi (by
            dsimp only [inv, MState.setHead, applyMove]; rw [ite_eq_left rfl, hmin1]; omega)
          have hm1 := EvalMProg.move (t := t1) (mv := .right) (evalMProg_inSpace hm2).2 (by
            dsimp only [MState.move, inv, MState.setHead, applyMove]
            rw [ite_eq_right h12, ite_eq_right h12, ite_eq_left rfl]; omega)
          have hnxt : ((inv i).move t2 .right).move t1 .right = inv (i + 1) := by
            dsimp only [inv, MState.move, MState.setHead, MState.write, applyMove]
            rw [decide_eq_true (Nat.le_of_lt hlt2), decide_eq_true (Nat.succ_le_of_lt hlt2), hmin1, hmin2]
            congr 1; funext t'; by_cases h1 : t' = t1
            . subst h1; simp only [ite_true, ite_eq_right h12]
            . by_cases h2 : t' = t2
              . subst h2; simp only [ite_true, ite_eq_right h1]
              . simp only [ite_eq_right h1, ite_eq_right h2]
          rw [hnxt] at hm1
          exact EvalMProg.seq (EvalMProg.condTrue hspi hp2 hm2) hm1
        . have hmin1 : m2 i = n2 := by
            dsimp only [m2]; by_cases h : i <= n2
            . rw [ite_eq_left h]; omega
            . exact ite_eq_right h
          have hmin2 : m2 (i + 1) = n2 := ite_eq_right (by omega)
          have hp2 : decide (Not (((inv i).read t2).val = 0)) = false := by
            rw [hr2, hmin1]; exact decide_eq_false (fun h => h hu2.2)
          have hwr := EvalMProg.write (t := tRes) (v := boolSym h3 false) hspi
          have hm1 := EvalMProg.move (t := t1) (mv := .right) (evalMProg_inSpace hwr).2 (by
            dsimp only [MState.write, inv, MState.setHead, applyMove]
            rw [ite_eq_right h12, ite_eq_left rfl]; omega)
          have hnxt : ((inv i).write tRes (boolSym h3 false)).move t1 .right = inv (i + 1) := by
            dsimp only [inv, MState.move, MState.write, MState.setHead, applyMove]
            rw [decide_eq_false (by omega : Not (i + 1 <= n2)), hmin1, hmin2]
            congr 1
            . funext t'; by_cases h1 : t' = t1
              . subst h1; simp only [ite_true, ite_eq_right h12]
              . by_cases h2 : t' = t2
                . subst h2; simp only [ite_true, ite_eq_right h1]
                . simp only [ite_eq_right h1, ite_eq_right h2]
            . funext t'; by_cases hr : t' = tRes
              . subst hr; simp only [ite_true]
                have hhdR : st.heads t' =
                    (if t' = t2 then n2 else if t' = t1 then i else st.heads t') := by
                  rw [ite_eq_right (fun h => h2R h.symm), ite_eq_right (fun h => h1R h.symm)]
                rw [<- hhdR]; funext j; by_cases hj : j = st.heads t'
                . subst hj; rw [writeTape_self, writeTape_self]
                . rw [writeTape_ne _ _ hj, writeTape_ne _ _ hj, writeTape_ne _ _ hj]
              . simp only [ite_eq_right hr]
          rw [hnxt] at hm1
          exact EvalMProg.seq (EvalMProg.condFalse hspi hp2 hwr) hm1
      exact EvalMProg.whileSymStep hspi hp1 hstepBody (ih (i + 1) (by omega))
  have hL := hloop n1 0 (Nat.zero_add n1)
  have hspN := (evalMProg_inSpace hL).2
  let stAfter := ((st.write tRes (boolSym h3 (decide (n1 = n2)))).setHead t1 n1).setHead t2 (m2 n1)
  have hr2N : (inv n1).read t2 = st.tapes t2 (m2 n1) := by
    dsimp only [MState.read, inv, MState.setHead, MState.write]; rw [ite_eq_left rfl, ite_eq_right h2R]
  have htail : EvalMProg S (.cond t2 (fun b => decide (b.val = 0)) .skip (.write tRes (boolSym h3 false)))
      (inv n1) stAfter := by
    by_cases hlt : n1 < n2
    . have hmin : m2 n1 = n1 := ite_eq_left (Nat.le_of_lt hlt)
      have hp : decide (((inv n1).read t2).val = 0) = false := by
        rw [hr2N, hmin]; exact decide_eq_false (hu2.1 n1 hlt)
      have hwr := EvalMProg.write (t := tRes) (v := boolSym h3 false) hspN
      have heq : (inv n1).write tRes (boolSym h3 false) = stAfter := by
        dsimp only [inv, stAfter, MState.write, MState.setHead]
        rw [decide_eq_false (by omega : Not (n1 = n2))]
        congr 1; funext t'; by_cases hr : t' = tRes
        . subst hr; simp only [ite_true]
          have hhdR : st.heads t' =
              (if t' = t2 then m2 n1 else if t' = t1 then n1 else st.heads t') := by
            rw [ite_eq_right (fun h => h2R h.symm), ite_eq_right (fun h => h1R h.symm)]
          rw [<- hhdR]; funext j; by_cases hj : j = st.heads t'
          . subst hj; rw [writeTape_self, writeTape_self]
          . rw [writeTape_ne _ _ hj, writeTape_ne _ _ hj, writeTape_ne _ _ hj]
        . simp only [ite_eq_right hr]
      rw [heq] at hwr; exact EvalMProg.condFalse hspN hp hwr
    . have hmin : m2 n1 = n2 := by
        dsimp only [m2]; by_cases h : n1 <= n2
        . rw [ite_eq_left h]; omega
        . exact ite_eq_right h
      have hp : decide (((inv n1).read t2).val = 0) = true := by
        rw [hr2N, hmin]; exact decide_eq_true hu2.2
      have hdec : decide (n1 <= n2) = decide (n1 = n2) := by
        by_cases heq : n1 = n2
        . rw [decide_eq_true (by omega), decide_eq_true heq]
        . rw [decide_eq_false (by omega), decide_eq_false heq]
      have heq : inv n1 = stAfter := by dsimp only [inv, stAfter]; rw [hdec]
      rw [heq] at hspN hp |-; exact EvalMProg.condTrue hspN hp (EvalMProg.skip hspN)
  have hrw1 := rewind_eval (t := t1) (evalMProg_inSpace htail).2
  have hrw2 := rewind_eval (t := t2) (evalMProg_inSpace hrw1).2
  have hend : (stAfter.setHead t1 0).setHead t2 0 = st.write tRes (boolSym h3 (decide (n1 = n2))) := by
    dsimp only [stAfter, MState.setHead]; congr 1; funext t'
    by_cases h2 : t' = t2
    . subst h2; rw [ite_eq_left rfl]; exact hh2.symm
    . by_cases h1 : t' = t1
      . subst h1; rw [ite_eq_right h2, ite_eq_left rfl]; exact hh1.symm
      . rw [ite_eq_right h2, ite_eq_right h1, ite_eq_right h2, ite_eq_right h1]; rfl
  rw [hend] at hrw2; exact EvalMProg.seq hinit (EvalMProg.seq hL (EvalMProg.seq htail (EvalMProg.seq hrw1 hrw2)))

/-! ### Composable Bit-Stream Emitters (`EmitsBits`) -/

private def EmitsBits {k alpha : Nat} (h3 : 3 <= alpha) (S : Nat) (tOut : Fin k)
    (p : MProg k alpha) (bits : List Bool) (st : MState k alpha) : Prop :=
  EvalMProg S p st
    ((st.setHead tOut (st.heads tOut + bits.length)).setTape tOut
      (writeBitsAt h3 (st.tapes tOut) (st.heads tOut) bits))

private theorem emitsBits_seq {k alpha S : Nat} {h3 : 3 <= alpha} {tOut : Fin k}
    {p1 p2 : MProg k alpha} {xs ys : List Bool} {st : MState k alpha}
    (h1 : EmitsBits h3 S tOut p1 xs st)
    (h2 : EmitsBits h3 S tOut p2 ys
      ((st.setHead tOut (st.heads tOut + xs.length)).setTape tOut
        (writeBitsAt h3 (st.tapes tOut) (st.heads tOut) xs))) :
    EmitsBits h3 S tOut (.seq p1 p2) (xs ++ ys) st := by
  dsimp only [EmitsBits] at h1 h2 |-
  have heq : ((((st.setHead tOut (st.heads tOut + xs.length)).setTape tOut
      (writeBitsAt h3 (st.tapes tOut) (st.heads tOut) xs)).setHead tOut
      (((st.setHead tOut (st.heads tOut + xs.length)).setTape tOut
        (writeBitsAt h3 (st.tapes tOut) (st.heads tOut) xs)).heads tOut + ys.length)).setTape tOut
      (writeBitsAt h3
        (((st.setHead tOut (st.heads tOut + xs.length)).setTape tOut
          (writeBitsAt h3 (st.tapes tOut) (st.heads tOut) xs)).tapes tOut)
        (((st.setHead tOut (st.heads tOut + xs.length)).setTape tOut
          (writeBitsAt h3 (st.tapes tOut) (st.heads tOut) xs)).heads tOut) ys)) =
      (st.setHead tOut (st.heads tOut + (xs ++ ys).length)).setTape tOut
        (writeBitsAt h3 (st.tapes tOut) (st.heads tOut) (xs ++ ys)) := by
    dsimp only [MState.setHead, MState.setTape]
    rw [ite_eq_left rfl, ite_eq_left rfl, List.length_append, Nat.add_assoc, writeBitsAt_append]
    congr 1
    . funext t'; by_cases ho : t' = tOut
      . subst ho; simp only [ite_true]
      . simp only [ite_eq_right ho]
    . funext t'; by_cases ho : t' = tOut
      . subst ho; simp only [ite_true]
      . simp only [ite_eq_right ho]
  rw [heq] at h2; exact EvalMProg.seq h1 h2

private def emitBit {k alpha : Nat} (h3 : 3 <= alpha) (tOut : Fin k) (b : Bool) : MProg k alpha :=
  .modify tOut (fun _ => boolSym h3 b) (fun _ => .right)

private theorem emitBit_isDet {k alpha : Nat} (h3 : 3 <= alpha) (tOut : Fin k) (b : Bool) :
    (emitBit h3 tOut b).isDet = true := rfl

private theorem emitBit_eval {k alpha S : Nat} (h3 : 3 <= alpha) {tOut : Fin k} (b : Bool)
    {st : MState k alpha} (hsp : st.InSpace S) (hb : st.heads tOut + 1 < S) :
    EmitsBits h3 S tOut (emitBit h3 tOut b) [b] st := by
  dsimp only [EmitsBits, emitBit, List.length_singleton, writeBitsAt]
  have hm := EvalMProg.modify (t := tOut) (w := fun _ => boolSym h3 b) (mv := fun _ => .right) hsp
    (by dsimp only [applyMove]; omega)
  exact hm

private def emitBar {k alpha : Nat} (h3 : 3 <= alpha) (tOut : Fin k) (v : OmegaBar) : MProg k alpha :=
  match v with
  | .negInf => .seq (emitBit h3 tOut false) (emitBit h3 tOut false)
  | .zero => .seq (emitBit h3 tOut false) (emitBit h3 tOut true)
  | .one => .seq (emitBit h3 tOut true) (emitBit h3 tOut false)

private theorem emitBar_isDet {k alpha : Nat} (h3 : 3 <= alpha) (tOut : Fin k) (v : OmegaBar) :
    (emitBar h3 tOut v).isDet = true := by
  cases v <;> rfl

private theorem emitBar_eval {k alpha S : Nat} (h3 : 3 <= alpha) {tOut : Fin k} (v : OmegaBar)
    {st : MState k alpha} (hsp : st.InSpace S) (hb : st.heads tOut + 2 < S) :
    EmitsBits h3 S tOut (emitBar h3 tOut v) (omegaBarBits v) st := by
  cases v with
  | negInf =>
    have h1 := emitBit_eval (tOut := tOut) h3 false hsp (by omega)
    exact emitsBits_seq h1 (emitBit_eval (tOut := tOut) h3 false (evalMProg_inSpace h1).2
      (by dsimp only [MState.setTape, MState.setHead]; rw [ite_eq_left rfl]; omega))
  | zero =>
    have h1 := emitBit_eval (tOut := tOut) h3 false hsp (by omega)
    exact emitsBits_seq h1 (emitBit_eval (tOut := tOut) h3 true (evalMProg_inSpace h1).2
      (by dsimp only [MState.setTape, MState.setHead]; rw [ite_eq_left rfl]; omega))
  | one =>
    have h1 := emitBit_eval (tOut := tOut) h3 true hsp (by omega)
    exact emitsBits_seq h1 (emitBit_eval (tOut := tOut) h3 false (evalMProg_inSpace h1).2
      (by dsimp only [MState.setTape, MState.setHead]; rw [ite_eq_left rfl]; omega))

private def emitBarCell {k alpha : Nat} (hA : 5 <= alpha) (src tOut : Fin k) : MProg k alpha :=
  .branchSym src (fun a => emitBar (by omega) tOut (Omega.bar (omegaOfSym a)))

private theorem emitBarCell_isDet {k alpha : Nat} (hA : 5 <= alpha) (src tOut : Fin k) :
    (emitBarCell hA src tOut).isDet = true := by
  dsimp only [emitBarCell, MProg.isDet]; rw [List.all_eq_true]
  intro a _; exact emitBar_isDet (by omega) tOut _

private theorem emitBarCell_eval {k alpha S : Nat} (hA : 5 <= alpha) {src tOut : Fin k}
    {v : OmegaBar} {st : MState k alpha} (hsp : st.InSpace S) (hsrc : st.read src = omegaBarSym hA v)
    (hb : st.heads tOut + 2 < S) :
    EmitsBits (by omega) S tOut (emitBarCell hA src tOut) (omegaBarBits v) st := by
  refine EvalMProg.branchSym hsp ?_
  rw [hsrc]; dsimp only [omegaBarSym]; rw [omegaOfSym_omegaSym, Omega.bar_ofBar]
  exact emitBar_eval (by omega) v hsp hb

private theorem emitsBits_forUnary_const {k alpha S n : Nat} (h3 : 3 <= alpha)
    {tLim tOut : Fin k} {body : MProg k alpha} {bits : List Bool} {st : MState k alpha}
    (hne : Not (tLim = tOut)) (hsp : st.InSpace S) (hhL : st.heads tLim = 0)
    (hn : n < S) (hu : IsUnaryLen (st.tapes tLim) n)
    (hBound : st.heads tOut + n * bits.length < S)
    (hBody : forall (s : MState k alpha), s.InSpace S -> s.heads tOut + bits.length < S ->
      (forall t, Not (t = tLim) -> Not (t = tOut) -> s.heads t = st.heads t) ->
      (forall t, Not (t = tOut) -> s.tapes t = st.tapes t) ->
      EmitsBits h3 S tOut body bits s) :
    EmitsBits h3 S tOut (forUnary tLim body) (encodeFinList n (fun _ => bits)) st := by
  let inv (i : Nat) : MState k alpha :=
    ((st.setHead tLim i).setHead tOut (st.heads tOut + i * bits.length)).setTape tOut
      (writeBitsAt h3 (st.tapes tOut) (st.heads tOut) (encodeFinList i (fun _ => bits)))
  have hlen : forall i, (encodeFinList i (fun _ => bits)).length = i * bits.length := fun i =>
    length_encodeFinList_const bits.length i _ (fun _ => rfl)
  have hstepBits : forall i, encodeFinList (i + 1) (fun _ => bits) = encodeFinList i (fun _ => bits) ++ bits := by
    intro i; induction i with
    | zero => dsimp only [encodeFinList]; rw [List.nil_append, List.append_nil]
    | succ i ih =>
      change bits ++ encodeFinList (i + 1) (fun _ => bits) = (bits ++ encodeFinList i (fun _ => bits)) ++ bits
      rw [ih, List.append_assoc]
  have hinv0 : inv 0 = st := by
    dsimp only [inv, encodeFinList, writeBitsAt]; rw [Nat.zero_mul, Nat.add_zero]
    rw [<- hhL, st.setHead_same tLim, st.setHead_same tOut, st.setTape_same tOut]
  have hfor : EvalMProg S (forUnary tLim body) (inv 0) ((inv n).setHead tLim 0) := by
    refine forUnary_eval (inv := inv) (by rw [hinv0]; exact hsp) (by rw [hinv0]; exact hhL)
      hn (by rw [hinv0]; exact hu) ?_
    intro i hi hspi hhdi htpi
    have hmul : (i + 1) * bits.length <= n * bits.length := Nat.mul_le_mul_right _ hi
    rw [Nat.add_mul, Nat.one_mul] at hmul
    have hb := hBody (inv i) hspi
      (by dsimp only [inv, MState.setTape, MState.setHead]; rw [ite_eq_left rfl]; omega)
      (fun t htl hto => by dsimp only [inv, MState.setTape, MState.setHead]; rw [ite_eq_right hto, ite_eq_right htl])
      (fun t hto => by dsimp only [inv, MState.setTape, MState.setHead]; exact ite_eq_right hto)
    refine Exists.intro _ (And.intro hb (And.intro ?_ (And.intro ?_ ?_)))
    . dsimp only [MState.setTape, MState.setHead]; rw [ite_eq_right hne]; exact hhdi
    . dsimp only [MState.setTape, MState.setHead]; rw [ite_eq_right hne]; exact htpi
    . have hhO : (inv i).heads tOut = st.heads tOut + i * bits.length := by
        dsimp only [inv, MState.setTape, MState.setHead]; exact ite_eq_left rfl
      have htpO : (inv i).tapes tOut =
          writeBitsAt h3 (st.tapes tOut) (st.heads tOut) (encodeFinList i (fun _ => bits)) := by
        dsimp only [inv, MState.setTape]; exact ite_eq_left rfl
      rw [hhO, htpO, <- hlen i, <- writeBitsAt_append, <- hstepBits i, hlen i]
      dsimp only [inv, MState.move, MState.setHead, MState.setTape, applyMove]
      congr 1
      . funext t'; by_cases hl : t' = tLim
        . subst hl; simp only [ite_true, ite_eq_right hne]
        . by_cases ho : t' = tOut
          . subst ho; simp only [ite_true, ite_eq_right hl]; rw [Nat.add_mul, Nat.one_mul, Nat.add_assoc]
          . simp only [ite_eq_right hl, ite_eq_right ho]
      . funext t'; by_cases ho : t' = tOut
        . subst ho; simp only [ite_true]
        . simp only [ite_eq_right ho]
  rw [hinv0] at hfor
  have hend : (inv n).setHead tLim 0 =
      (st.setHead tOut (st.heads tOut + (encodeFinList n (fun _ => bits)).length)).setTape tOut
        (writeBitsAt h3 (st.tapes tOut) (st.heads tOut) (encodeFinList n (fun _ => bits))) := by
    rw [hlen n]; dsimp only [inv, MState.setHead, MState.setTape]; congr 1
    funext t'; by_cases hl : t' = tLim
    . subst hl; rw [ite_eq_left rfl, ite_eq_right hne, hhL]
    . rw [ite_eq_right hl]; by_cases ho : t' = tOut
      . subst ho; simp only [ite_true]
      . simp only [ite_eq_right ho, ite_eq_right hl]
  rw [hend] at hfor; exact hfor

/-! ## Section 2: Deterministic Sequential 2-Bit Pair Emitter (`emitDetTotalPairProg`) -/

private def redT : PairParserTapes 24 := stdParserTapes (k := 24) (by omega)
private def redState : Fin 24 := Fin.mk 12 (by omega)
private def redZero : Fin 24 := Fin.mk 13 (by omega)
private def redQ3 : Fin 24 := Fin.mk 14 (by omega)
private def redQ4 : Fin 24 := Fin.mk 15 (by omega)
private def redOut : Fin 24 := Fin.mk 16 (by omega)
private def redAIdx : Fin 24 := Fin.mk 17 (by omega)
private def redUIdx : Fin 24 := Fin.mk 18 (by omega)
private def redPIdx : Fin 24 := Fin.mk 19 (by omega)
private def redAcc : Fin 24 := Fin.mk 20 (by omega)
private def redSIdx : Fin 24 := Fin.mk 21 (by omega)
private def redTmp : Fin 24 := Fin.mk 22 (by omega)
private def redEq : Fin 24 := Fin.mk 23 (by omega)

private theorem fin_ne_of_lt_ge_bp {k m : Nat} {a b : Fin k} (ha : a.val < m) (hb : m <= b.val) :
    Not (a = b) := fun h => by rw [h] at ha; omega

private theorem read_write_self {k alpha : Nat} (st : MState k alpha) (t : Fin k) (v : Fin alpha) :
    (st.write t v).read t = v := by
  dsimp only [MState.read, MState.write]; rw [ite_eq_left rfl, writeTape_self]

private theorem read_write_ne {k alpha : Nat} (st : MState k alpha) {t1 t2 : Fin k}
    (hne : Not (t2 = t1)) (v : Fin alpha) : (st.write t1 v).read t2 = st.read t2 := by
  dsimp only [MState.read, MState.write]; rw [ite_eq_right hne]

private theorem setHead_tapes {k alpha : Nat} (st : MState k alpha) (t : Fin k) (p : Nat) :
    (st.setHead t p).tapes = st.tapes := rfl

private theorem setTape_heads {k alpha : Nat} (st : MState k alpha) (t : Fin k) (f : Nat -> Fin alpha) :
    (st.setTape t f).heads = st.heads := rfl

private def PresBelow {alpha : Nat} (cut : Nat) (s1 s2 : MState 24 alpha) : Prop :=
  (forall t : Fin 24, t.val < cut -> Not (t = redOut) -> s2.heads t = s1.heads t /\ s2.tapes t = s1.tapes t) /\
  (forall t : Fin 24, cut <= t.val -> Not (t = redOut) -> s2.heads t = s1.heads t)

private theorem PresBelow.refl {alpha : Nat} (cut : Nat) (s : MState 24 alpha) : PresBelow cut s s :=
  And.intro (fun _ _ _ => And.intro rfl rfl) (fun _ _ _ => rfl)

private theorem PresBelow.trans {alpha : Nat} {cut : Nat} {s1 s2 s3 : MState 24 alpha}
    (h12 : PresBelow cut s1 s2) (h23 : PresBelow cut s2 s3) : PresBelow cut s1 s3 :=
  And.intro
    (fun t ht ho => And.intro ((h23.1 t ht ho).1.trans (h12.1 t ht ho).1) ((h23.1 t ht ho).2.trans (h12.1 t ht ho).2))
    (fun t ht ho => (h23.2 t ht ho).trans (h12.2 t ht ho))

private theorem PresBelow.mono {alpha : Nat} {c1 c2 : Nat} {s1 s2 : MState 24 alpha}
    (hle : c1 <= c2) (h : PresBelow c2 s1 s2) : PresBelow c1 s1 s2 :=
  And.intro
    (fun t ht ho => h.1 t (Nat.lt_of_lt_of_le ht hle) ho)
    (fun t ht ho => by
      by_cases hlt : t.val < c2
      . exact (h.1 t hlt ho).1
      . exact h.2 t (by omega) ho)

private theorem PresBelow.head {alpha : Nat} {cut : Nat} {s1 s2 : MState 24 alpha}
    (h : PresBelow cut s1 s2) (t : Fin 24) (ho : Not (t = redOut)) : s2.heads t = s1.heads t := by
  by_cases hlt : t.val < cut
  . exact (h.1 t hlt ho).1
  . exact h.2 t (by omega) ho

private def EmitsBelow {alpha : Nat} (h3 : 3 <= alpha) (S cut : Nat) (p : MProg 24 alpha)
    (bits : List Bool) (st : MState 24 alpha) : Prop :=
  exists st' : MState 24 alpha,
    EvalMProg S p st st' /\
    st'.heads redOut = st.heads redOut + bits.length /\
    st'.tapes redOut = writeBitsAt h3 (st.tapes redOut) (st.heads redOut) bits /\
    PresBelow cut st st'

private theorem emitsBelow_of_emitsBits {alpha S : Nat} {h3 : 3 <= alpha} {p : MProg 24 alpha}
    {bits : List Bool} {st : MState 24 alpha} (h : EmitsBits h3 S redOut p bits st) :
    EmitsBelow h3 S 24 p bits st := by
  refine Exists.intro _ (And.intro h (And.intro ?_ (And.intro ?_ ?_)))
  . dsimp only [MState.setTape, MState.setHead]; exact ite_eq_left rfl
  . dsimp only [MState.setTape]; exact ite_eq_left rfl
  . refine And.intro (fun t _ ho => ?_) (fun t _ ho => ?_)
    . dsimp only [MState.setTape, MState.setHead]; exact And.intro (ite_eq_right ho) (ite_eq_right ho)
    . dsimp only [MState.setTape, MState.setHead]; exact ite_eq_right ho

private theorem emitsBelow_mono {alpha S c1 c2 : Nat} {h3 : 3 <= alpha} {p : MProg 24 alpha}
    {bits : List Bool} {st : MState 24 alpha} (hle : c1 <= c2) (h : EmitsBelow h3 S c2 p bits st) :
    EmitsBelow h3 S c1 p bits st := by
  cases h with | intro st' h' =>
  exact Exists.intro st' (And.intro h'.1 (And.intro h'.2.1 (And.intro h'.2.2.1 (h'.2.2.2.mono hle))))

private theorem emitsBelow_seq {alpha S cut : Nat} {h3 : 3 <= alpha} {p1 p2 : MProg 24 alpha}
    {xs ys : List Bool} {st : MState 24 alpha}
    (h1 : EmitsBelow h3 S cut p1 xs st)
    (h2 : forall st1, EvalMProg S p1 st st1 ->
      st1.heads redOut = st.heads redOut + xs.length ->
      st1.tapes redOut = writeBitsAt h3 (st.tapes redOut) (st.heads redOut) xs ->
      PresBelow cut st st1 ->
      EmitsBelow h3 S cut p2 ys st1) :
    EmitsBelow h3 S cut (.seq p1 p2) (xs ++ ys) st := by
  cases h1 with | intro st1 h1' =>
  cases h2 st1 h1'.1 h1'.2.1 h1'.2.2.1 h1'.2.2.2 with | intro st2 h2' =>
  refine Exists.intro st2 (And.intro (EvalMProg.seq h1'.1 h2'.1) (And.intro ?_ (And.intro ?_
    (h1'.2.2.2.trans h2'.2.2.2))))
  . rw [h2'.2.1, h1'.2.1, List.length_append, Nat.add_assoc]
  . rw [h2'.2.2.1, h1'.2.2.1, h1'.2.1, <- writeBitsAt_append]

private theorem emitsBelow_forIdx {alpha S n : Nat} (h3 : 3 <= alpha)
    {tLim tIdx : Fin 24} {body : MProg 24 alpha} {f : Fin n -> List Bool} {st : MState 24 alpha}
    (hLlt : tLim.val < tIdx.val) (hOlt : redOut.val < tIdx.val) (hneLO : Not (tLim = redOut))
    (hsp : st.InSpace S) (hhL : st.heads tLim = 0) (hhI : st.heads tIdx = 0)
    (hn : n < S) (hu : IsUnaryLen (st.tapes tLim) n)
    (hStep : forall (i : Nat) (hi : i < n) (s : MState 24 alpha),
      s.InSpace S -> s.heads tLim = i -> s.tapes tLim = st.tapes tLim ->
      s.heads tIdx = 0 -> IsUnaryLen (s.tapes tIdx) i ->
      s.heads redOut = st.heads redOut + (encodeFinPrefix n f i (Nat.le_of_lt hi)).length ->
      s.tapes redOut = writeBitsAt h3 (st.tapes redOut) (st.heads redOut)
        (encodeFinPrefix n f i (Nat.le_of_lt hi)) ->
      (forall t : Fin 24, t.val < tIdx.val -> Not (t = redOut) -> s.tapes t = st.tapes t) ->
      (forall t : Fin 24, Not (t = tLim) -> Not (t = redOut) -> s.heads t = st.heads t) ->
      EmitsBelow h3 S (tIdx.val + 1) body (f (Fin.mk i hi)) s) :
    EmitsBelow h3 S tIdx.val (forIdx h3 tLim tIdx body) (encodeFinList n f) st := by
  have hneLI : Not (tLim = tIdx) := fun h => by rw [h] at hLlt; omega
  let R (i : Nat) (s : MState 24 alpha) : Prop :=
    exists hi : i <= n,
      s.heads redOut = st.heads redOut + (encodeFinPrefix n f i hi).length /\
      s.tapes redOut = writeBitsAt h3 (st.tapes redOut) (st.heads redOut) (encodeFinPrefix n f i hi) /\
      (forall t : Fin 24, t.val < tIdx.val -> Not (t = redOut) -> s.tapes t = st.tapes t) /\
      (forall t : Fin 24, Not (t = tLim) -> Not (t = redOut) -> s.heads t = st.heads t)
  have hR0 : R 0 st := Exists.intro (Nat.zero_le n)
    (And.intro (by dsimp only [encodeFinPrefix, List.length_nil]; omega)
      (And.intro rfl (And.intro (fun _ _ _ => rfl) (fun _ _ _ => rfl))))
  have hIndep : forall i s1 s2,
      (forall t, Not (t = tIdx) -> s1.tapes t = s2.tapes t) ->
      (forall t, Not (t = tLim) -> s1.heads t = s2.heads t) -> R i s1 -> R i s2 := by
    intro i s1 s2 htp hhd hR1
    cases hR1 with | intro hi h1 =>
    have hO : Not (redOut = tIdx) := fun h => by rw [h] at hOlt; omega
    have hOL : Not (redOut = tLim) := fun h => hneLO h.symm
    refine Exists.intro hi (And.intro (by rw [<- hhd redOut hOL]; exact h1.1)
      (And.intro (by rw [<- htp redOut hO]; exact h1.2.1)
        (And.intro (fun t ht ho => (htp t (fun h => by rw [h] at ht; omega)).symm.trans (h1.2.2.1 t ht ho))
          (fun t htl ho => (hhd t htl).symm.trans (h1.2.2.2 t htl ho)))))
  cases forIdx_eval h3 (tLim := tLim) (tIdx := tIdx) (body := body) (R := R) hneLI hsp hhL hhI hn hu hR0 hIndep
      (fun i s hi hspi hhLi htpLi hhIi huIi hRi => by
        cases hRi with | intro hle h1 =>
        cases hStep i hi s hspi hhLi htpLi hhIi huIi h1.1 h1.2.1 h1.2.2.1 h1.2.2.2 with | intro s' hs' =>
        have hLimP := hs'.2.2.2.1 tLim (by omega) hneLO
        have hIdxP := hs'.2.2.2.1 tIdx (by omega) (fun h => by rw [h] at hOlt; omega)
        refine Exists.intro s' (And.intro hs'.1 (And.intro ?_
          (And.intro (hLimP.1.trans hhLi) (And.intro (hLimP.2.trans htpLi)
            (And.intro (hIdxP.1.trans hhIi) hIdxP.2)))))
        refine Exists.intro hi (And.intro ?_ (And.intro ?_ (And.intro ?_ ?_)))
        . rw [hs'.2.1, h1.1]; dsimp only [encodeFinPrefix]; rw [List.length_append, Nat.add_assoc]
        . rw [hs'.2.2.1, h1.2.1, h1.1, <- writeBitsAt_append]; rfl
        . intro t ht ho; exact (hs'.2.2.2.1 t (by omega) ho).2.trans (h1.2.2.1 t ht ho)
        . intro t htl ho; exact (hs'.2.2.2.head t ho).trans (h1.2.2.2 t htl ho)) with | intro stEnd hEnd =>
  cases hEnd.2.1 with | intro hle hR =>
  refine Exists.intro stEnd (And.intro hEnd.1 (And.intro ?_ (And.intro ?_ ?_)))
  . rw [hR.1, encodeFinPrefix_full]
  . rw [hR.2.1, encodeFinPrefix_full]
  . refine And.intro (fun t ht ho => And.intro ?_ (hR.2.2.1 t ht ho)) (fun t _ ho => ?_)
    . by_cases htl : t = tLim
      . subst htl; exact hEnd.2.2.1.trans hhL.symm
      . exact hR.2.2.2 t htl ho
    . by_cases htl : t = tLim
      . subst htl; exact hEnd.2.2.1.trans hhL.symm
      . exact hR.2.2.2 t htl ho

private def emitBarVecStep {alpha : Nat} (hA : 5 <= alpha) (tLim tSrc : Fin 24) : MProg 24 alpha :=
  forUnary tLim (.seq (emitBarCell hA tSrc redOut) (.move tSrc .right))

private theorem emitBarVecStep_isDet {alpha : Nat} (hA : 5 <= alpha) (tLim tSrc : Fin 24) :
    (emitBarVecStep hA tLim tSrc).isDet = true := by
  dsimp only [emitBarVecStep]
  refine forUnary_isDet ?_
  dsimp only [MProg.isDet, MProg.move]; rw [emitBarCell_isDet]; rfl

private theorem emitBarVecStep_eval {alpha S n base : Nat} (hA : 5 <= alpha)
    {tLim tSrc : Fin 24} {f : Fin n -> OmegaBar} {st : MState 24 alpha}
    (hLS : Not (tLim = tSrc)) (hLO : Not (tLim = redOut)) (hSO : Not (tSrc = redOut))
    (hsp : st.InSpace S) (hhL : st.heads tLim = 0) (hhS : st.heads tSrc = base)
    (hn : n < S) (hu : IsUnaryLen (st.tapes tLim) n)
    (hSrcBound : base + n < S) (hOutBound : st.heads redOut + n * 2 < S)
    (hSrc : forall j : Fin n, st.tapes tSrc (base + j.val) = omegaBarSym hA (f j)) :
    EvalMProg S (emitBarVecStep hA tLim tSrc) st
      (((st.setHead tSrc (base + n)).setHead redOut (st.heads redOut + n * 2)).setTape redOut
        (writeBitsAt (by omega) (st.tapes redOut) (st.heads redOut)
          (encodeFinList n (fun j => omegaBarBits (f j))))) := by
  have h3 : 3 <= alpha := by omega
  let pref (k : Nat) (hk : k <= n) : List Bool := encodeFinPrefix n (fun j => omegaBarBits (f j)) k hk
  have hplen : forall k (hk : k <= n), (pref k hk).length = k * 2 := by
    intro k; induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk; dsimp only [pref, encodeFinPrefix]
      rw [List.length_append, ih (Nat.le_of_succ_le hk), length_omegaBarBits, Nat.add_mul, Nat.one_mul]
  let inv (i : Nat) : MState 24 alpha :=
    if hi : i <= n then
      (((st.setHead tLim i).setHead tSrc (base + i)).setHead redOut (st.heads redOut + i * 2)).setTape redOut
        (writeBitsAt h3 (st.tapes redOut) (st.heads redOut) (pref i hi))
    else st
  have hinv0 : inv 0 = st := by
    dsimp only [inv]; rw [dite_eq_left_of_eq_true (eq_true (Nat.zero_le n))]
    dsimp only [pref, encodeFinPrefix, writeBitsAt]; rw [Nat.add_zero, Nat.zero_mul, Nat.add_zero]
    rw [<- hhL, st.setHead_same tLim, <- hhS, st.setHead_same tSrc, st.setHead_same redOut, st.setTape_same redOut]
  have hfor : EvalMProg S (emitBarVecStep hA tLim tSrc) (inv 0) ((inv n).setHead tLim 0) := by
    refine forUnary_eval (inv := inv) (by rw [hinv0]; exact hsp) (by rw [hinv0]; exact hhL)
      hn (by rw [hinv0]; exact hu) ?_
    intro i hi hspi hhdi htpi
    have hle : i <= n := Nat.le_of_lt hi
    have hinvEq : inv i =
        (((st.setHead tLim i).setHead tSrc (base + i)).setHead redOut (st.heads redOut + i * 2)).setTape redOut
          (writeBitsAt h3 (st.tapes redOut) (st.heads redOut) (pref i hle)) := by
      dsimp only [inv]; exact dite_eq_left_of_eq_true (eq_true hle)
    have hread : (inv i).read tSrc = omegaBarSym hA (f (Fin.mk i hi)) := by
      rw [hinvEq]; dsimp only [MState.read, MState.setTape, MState.setHead]
      rw [ite_eq_right hSO, ite_eq_left rfl, ite_eq_right hSO]
      exact hSrc (Fin.mk i hi)
    have hhO : (inv i).heads redOut = st.heads redOut + i * 2 := by
      rw [hinvEq]; dsimp only [MState.setTape, MState.setHead]; exact ite_eq_left rfl
    have hemit := emitBarCell_eval hA (src := tSrc) (tOut := redOut) hspi hread (by rw [hhO]; omega)
    have hsp1 := (evalMProg_inSpace hemit).2
    have hmv := EvalMProg.move (t := tSrc) (mv := .right) hsp1 (by
      rw [hinvEq]; dsimp only [MState.setTape, MState.setHead, applyMove]
      rw [ite_eq_right hSO, ite_eq_right hSO, ite_eq_left rfl]; omega)
    refine Exists.intro _ (And.intro (EvalMProg.seq hemit hmv) (And.intro ?_ (And.intro ?_ ?_)))
    . dsimp only [MState.move, MState.setTape, MState.setHead]; rw [ite_eq_right hLS, ite_eq_right hLO]; exact hhdi
    . dsimp only [MState.move, MState.setTape, MState.setHead]; rw [ite_eq_right hLO]; exact htpi
    . have htpO : (inv i).tapes redOut =
          writeBitsAt h3 (st.tapes redOut) (st.heads redOut) (pref i hle) := by
        rw [hinvEq]; dsimp only [MState.setTape]; exact ite_eq_left rfl
      have hinvN : inv (i + 1) =
          (((st.setHead tLim (i + 1)).setHead tSrc (base + (i + 1))).setHead redOut
            (st.heads redOut + (i + 1) * 2)).setTape redOut
            (writeBitsAt h3 (st.tapes redOut) (st.heads redOut) (pref (i + 1) hi)) := by
        dsimp only [inv]; exact dite_eq_left_of_eq_true (eq_true hi)
      rw [hinvN, hhO, htpO, <- hplen i hle, <- writeBitsAt_append, hplen i hle, hinvEq]
      dsimp only [MState.move, MState.setHead, MState.setTape, applyMove]
      congr 1
      . funext t'; by_cases hl : t' = tLim
        . subst hl; simp only [ite_true, ite_eq_right hLS, ite_eq_right hLO]
        . by_cases hs : t' = tSrc
          . subst hs; simp only [ite_true, ite_eq_right hl, ite_eq_right hSO]; omega
          . by_cases ho : t' = redOut
            . subst ho; simp only [ite_true, ite_eq_right hl, ite_eq_right hs, length_omegaBarBits]
              rw [Nat.add_mul, Nat.one_mul, Nat.add_assoc]
            . simp only [ite_eq_right hl, ite_eq_right hs, ite_eq_right ho]
      . funext t'; by_cases ho : t' = redOut
        . subst ho; simp only [ite_true]; rfl
        . simp only [ite_eq_right ho]
  rw [hinv0] at hfor
  have hend : (inv n).setHead tLim 0 =
      ((st.setHead tSrc (base + n)).setHead redOut (st.heads redOut + n * 2)).setTape redOut
        (writeBitsAt h3 (st.tapes redOut) (st.heads redOut)
          (encodeFinList n (fun j => omegaBarBits (f j)))) := by
    dsimp only [inv]; rw [dite_eq_left_of_eq_true (eq_true (Nat.le_refl n))]
    have hpf : pref n (Nat.le_refl n) = encodeFinList n (fun j => omegaBarBits (f j)) := encodeFinPrefix_full n _
    rw [hpf]; dsimp only [MState.setHead, MState.setTape]; congr 1
    funext t'; by_cases hl : t' = tLim
    . subst hl; rw [ite_eq_left rfl, ite_eq_right hLO, ite_eq_right hLS, hhL]
    . rw [ite_eq_right hl]; by_cases ho : t' = redOut
      . subst ho; simp only [ite_true]
      . by_cases hs : t' = tSrc
        . subst hs; simp only [ite_true, ite_eq_right ho]
        . simp only [ite_eq_right ho, ite_eq_right hs, ite_eq_right hl]
  rw [hend] at hfor; exact hfor

private def emitBarVecRewind {alpha : Nat} (hA : 5 <= alpha) (tLim tSrc : Fin 24) : MProg 24 alpha :=
  .seq (emitBarVecStep hA tLim tSrc) (rewind tSrc)

private theorem emitBarVecRewind_isDet {alpha : Nat} (hA : 5 <= alpha) (tLim tSrc : Fin 24) :
    (emitBarVecRewind hA tLim tSrc).isDet = true := by
  dsimp only [emitBarVecRewind, MProg.isDet]; rw [emitBarVecStep_isDet, rewind_isDet]; rfl

private theorem emitBarVecRewind_eval {alpha S n : Nat} (hA : 5 <= alpha)
    {tLim tSrc : Fin 24} {f : Fin n -> OmegaBar} {st : MState 24 alpha}
    (hLS : Not (tLim = tSrc)) (hLO : Not (tLim = redOut)) (hSO : Not (tSrc = redOut))
    (hsp : st.InSpace S) (hhL : st.heads tLim = 0) (hhS : st.heads tSrc = 0)
    (hn : n < S) (hu : IsUnaryLen (st.tapes tLim) n)
    (hOutBound : st.heads redOut + n * 2 < S)
    (hSrc : forall j : Fin n, st.tapes tSrc j.val = omegaBarSym hA (f j)) :
    EmitsBits (by omega) S redOut (emitBarVecRewind hA tLim tSrc)
      (encodeFinList n (fun j => omegaBarBits (f j))) st := by
  have h1 := emitBarVecStep_eval (base := 0) hA hLS hLO hSO hsp hhL hhS hn hu (by omega) hOutBound
    (fun j => by rw [Nat.zero_add]; exact hSrc j)
  have h2 := rewind_eval (t := tSrc) (evalMProg_inSpace h1).2
  have hlen : (encodeFinList n (fun j => omegaBarBits (f j))).length = n * 2 :=
    length_encodeFinList_const 2 n _ (fun j => length_omegaBarBits (f j))
  have hend : ((((st.setHead tSrc (0 + n)).setHead redOut (st.heads redOut + n * 2)).setTape redOut
      (writeBitsAt (by omega) (st.tapes redOut) (st.heads redOut)
        (encodeFinList n (fun j => omegaBarBits (f j))))).setHead tSrc 0) =
      (st.setHead redOut (st.heads redOut + (encodeFinList n (fun j => omegaBarBits (f j))).length)).setTape redOut
        (writeBitsAt (by omega) (st.tapes redOut) (st.heads redOut)
          (encodeFinList n (fun j => omegaBarBits (f j)))) := by
    rw [hlen]; dsimp only [MState.setHead, MState.setTape]; congr 1
    funext t'; by_cases hs : t' = tSrc
    . subst hs; rw [ite_eq_left rfl, ite_eq_right hSO, hhS]
    . rw [ite_eq_right hs]; by_cases ho : t' = redOut
      . subst ho; simp only [ite_true]
      . simp only [ite_eq_right ho, ite_eq_right hs]
  rw [hend] at h2; exact EvalMProg.seq h1 h2

/-! ### Dimensions, Initial/Final Vectors, and `B'` Transitions -/

private def emitDims {alpha : Nat} (h3 : 3 <= alpha) : MProg 24 alpha :=
  .seq
    (.seq
      (.seq (forUnary redT.tSig (.seq (forUnary redT.tQA (emitBit h3 redOut true)) (emitBit h3 redOut true)))
            (emitBit h3 redOut false))
      (.seq (.seq (.seq (forUnary redT.tQA (emitBit h3 redOut true)) (emitBit h3 redOut true))
                  (emitBit h3 redOut true))
            (emitBit h3 redOut false)))
    (.seq (.seq (forUnary redT.tQB (emitBit h3 redOut true)) (emitBit h3 redOut true))
          (emitBit h3 redOut false))

private theorem emitDims_isDet {alpha : Nat} (h3 : 3 <= alpha) :
    (emitDims h3).isDet = true := by
  dsimp only [emitDims, MProg.isDet]
  rw [forUnary_isDet (by dsimp only [MProg.isDet]; rw [forUnary_isDet rfl]; rfl),
      forUnary_isDet rfl, forUnary_isDet rfl]; rfl

private theorem encodeFinList_const_succ (n : Nat) (bits : List Bool) :
    encodeFinList (n + 1) (fun _ => bits) = encodeFinList n (fun _ => bits) ++ bits := by
  induction n with
  | zero => dsimp only [encodeFinList]; rw [List.nil_append, List.append_nil]
  | succ n ih =>
    change bits ++ encodeFinList (n + 1) (fun _ => bits) = (bits ++ encodeFinList n (fun _ => bits)) ++ bits
    rw [ih, List.append_assoc]

private theorem emitDims_eval {alpha S : Nat} (h3 : 3 <= alpha) {P : MaxPlusPair} {st : MState 24 alpha}
    (hsp : st.InSpace S) (hhSig : st.heads redT.tSig = 0) (hhQA : st.heads redT.tQA = 0)
    (hhQB : st.heads redT.tQB = 0)
    (hSig : IsUnaryLen (st.tapes redT.tSig) P.sigmaSize)
    (hQA : IsUnaryLen (st.tapes redT.tQA) P.qASize)
    (hQB : IsUnaryLen (st.tapes redT.tQB) P.qBSize)
    (hSigS : P.sigmaSize < S) (hQAS : P.qASize < S) (hQBS : P.qBSize < S)
    (hBound : st.heads redOut +
      (encodeUnary (P.sigmaSize * (P.qASize + 1)) ++ encodeUnary (P.qASize + 2) ++
        encodeUnary (P.qBSize + 1)).length < S) :
    EmitsBits h3 S redOut (emitDims h3)
      (encodeUnary (P.sigmaSize * (P.qASize + 1)) ++ encodeUnary (P.qASize + 2) ++
        encodeUnary (P.qBSize + 1)) st := by
  have hL : (encodeUnary (P.sigmaSize * (P.qASize + 1)) ++ encodeUnary (P.qASize + 2) ++
      encodeUnary (P.qBSize + 1)).length =
      P.sigmaSize * (P.qASize + 1) + 1 + (P.qASize + 2 + 1) + (P.qBSize + 1 + 1) := by
    simp only [List.length_append, length_encodeUnary]
  have h1 : EmitsBits h3 S redOut
      (forUnary redT.tSig (.seq (forUnary redT.tQA (emitBit h3 redOut true)) (emitBit h3 redOut true)))
      (encodeFinList P.sigmaSize (fun _ => encodeFinList P.qASize (fun _ => [true]) ++ [true])) st := by
    refine emitsBits_forUnary_const h3 (by decide) hsp hhSig hSigS hSig ?_ ?_
    . rw [List.length_append, length_encodeFinList_const 1 _ _ (fun _ => rfl), List.length_singleton, Nat.mul_one]
      omega
    . intro s hspi hsb hhs htps
      rw [List.length_append, length_encodeFinList_const 1 _ _ (fun _ => rfl),
          List.length_singleton, Nat.mul_one] at hsb
      have ha : EmitsBits h3 S redOut (forUnary redT.tQA (emitBit h3 redOut true))
          (encodeFinList P.qASize (fun _ => [true])) s :=
        emitsBits_forUnary_const h3 (by decide) hspi
          ((hhs redT.tQA (by decide) (by decide)).trans hhQA) hQAS
          (by rw [htps redT.tQA (by decide)]; exact hQA)
          (by rw [List.length_singleton, Nat.mul_one]; omega)
          (fun s' hs' hbd _ _ => emitBit_eval (tOut := redOut) h3 true hs' hbd)
      refine emitsBits_seq ha (emitBit_eval (tOut := redOut) h3 true (evalMProg_inSpace ha).2 ?_)
      dsimp only [MState.setTape, MState.setHead]
      rw [ite_eq_left rfl, length_encodeFinList_const 1 _ _ (fun _ => rfl), Nat.mul_one]; omega
  have h1Eq : encodeFinList P.sigmaSize (fun _ => encodeFinList P.qASize (fun _ => [true]) ++ [true]) =
      encodeFinList (P.sigmaSize * (P.qASize + 1)) (fun _ => [true]) := by
    rw [encodeFinList_mul]; congr 1; funext _; exact (encodeFinList_const_succ P.qASize [true]).symm
  rw [h1Eq] at h1
  have h2 := emitsBits_seq h1 (emitBit_eval (tOut := redOut) h3 false (evalMProg_inSpace h1).2 (by
    dsimp only [MState.setTape, MState.setHead]
    rw [ite_eq_left rfl, length_encodeFinList_const 1 _ _ (fun _ => rfl), Nat.mul_one]; omega))
  rw [<- encodeUnary_eq_append] at h2
  have h3p : EmitsBits h3 S redOut (forUnary redT.tQA (emitBit h3 redOut true))
      (encodeFinList P.qASize (fun _ => [true])) _ :=
    emitsBits_forUnary_const h3 (by decide) (evalMProg_inSpace h2).2
      (by dsimp only [MState.setTape, MState.setHead]; rw [ite_eq_right (by decide)]; exact hhQA) hQAS
      (by dsimp only [MState.setTape]; rw [ite_eq_right (by decide)]; exact hQA)
      (by dsimp only [MState.setTape, MState.setHead]
          rw [ite_eq_left rfl, length_encodeUnary, List.length_singleton, Nat.mul_one]; omega)
      (fun s' hs' hbd _ _ => emitBit_eval (tOut := redOut) h3 true hs' hbd)
  have h3a := emitsBits_seq h3p (emitBit_eval (tOut := redOut) h3 true (evalMProg_inSpace h3p).2 (by
    dsimp only [MState.setTape, MState.setHead]
    rw [ite_eq_left rfl, ite_eq_left rfl, length_encodeUnary,
        length_encodeFinList_const 1 _ _ (fun _ => rfl), Nat.mul_one]; omega))
  have h3b := emitsBits_seq h3a (emitBit_eval (tOut := redOut) h3 true (evalMProg_inSpace h3a).2 (by
    dsimp only [MState.setTape, MState.setHead]
    rw [ite_eq_left rfl, ite_eq_left rfl, length_encodeUnary, List.length_append,
        length_encodeFinList_const 1 _ _ (fun _ => rfl), List.length_singleton, Nat.mul_one]; omega))
  have h3c := emitsBits_seq h3b (emitBit_eval (tOut := redOut) h3 false (evalMProg_inSpace h3b).2 (by
    dsimp only [MState.setTape, MState.setHead]
    rw [ite_eq_left rfl, ite_eq_left rfl, length_encodeUnary, List.length_append, List.length_append,
        length_encodeFinList_const 1 _ _ (fun _ => rfl), List.length_singleton, Nat.mul_one]; omega))
  have h3Eq : encodeFinList P.qASize (fun _ => [true]) ++ [true] ++ [true] ++ [false] =
      encodeUnary (P.qASize + 2) := by
    rw [encodeUnary_eq_append, encodeFinList_const_succ (P.qASize + 1), encodeFinList_const_succ P.qASize]
  rw [h3Eq] at h3c
  have h23 := emitsBits_seq h2 h3c
  have h4p : EmitsBits h3 S redOut (forUnary redT.tQB (emitBit h3 redOut true))
      (encodeFinList P.qBSize (fun _ => [true])) _ :=
    emitsBits_forUnary_const h3 (by decide) (evalMProg_inSpace h23).2
      (by dsimp only [MState.setTape, MState.setHead]; rw [ite_eq_right (by decide)]; exact hhQB) hQBS
      (by dsimp only [MState.setTape]; rw [ite_eq_right (by decide)]; exact hQB)
      (by dsimp only [MState.setTape, MState.setHead]
          rw [ite_eq_left rfl, List.length_append, length_encodeUnary, length_encodeUnary,
              List.length_singleton, Nat.mul_one]; omega)
      (fun s' hs' hbd _ _ => emitBit_eval (tOut := redOut) h3 true hs' hbd)
  have h4a := emitsBits_seq h4p (emitBit_eval (tOut := redOut) h3 true (evalMProg_inSpace h4p).2 (by
    dsimp only [MState.setTape, MState.setHead]
    rw [ite_eq_left rfl, ite_eq_left rfl, List.length_append, length_encodeUnary, length_encodeUnary,
        length_encodeFinList_const 1 _ _ (fun _ => rfl), Nat.mul_one]; omega))
  have h4b := emitsBits_seq h4a (emitBit_eval (tOut := redOut) h3 false (evalMProg_inSpace h4a).2 (by
    dsimp only [MState.setTape, MState.setHead]
    rw [ite_eq_left rfl, ite_eq_left rfl, List.length_append, List.length_append, length_encodeUnary,
        length_encodeUnary, length_encodeFinList_const 1 _ _ (fun _ => rfl),
        List.length_singleton, Nat.mul_one]; omega))
  have h4Eq : encodeFinList P.qBSize (fun _ => [true]) ++ [true] ++ [false] = encodeUnary (P.qBSize + 1) := by
    rw [encodeUnary_eq_append, encodeFinList_const_succ P.qBSize]
  rw [h4Eq] at h4b
  have hAll := emitsBits_seq h23 h4b
  exact hAll

private def emitAInit {alpha : Nat} (h3 : 3 <= alpha) : MProg 24 alpha :=
  .seq (.seq (emitBar h3 redOut .zero) (emitBar h3 redOut .negInf))
       (forUnary redT.tQA (emitBar h3 redOut .negInf))

private theorem emitAInit_isDet {alpha : Nat} (h3 : 3 <= alpha) : (emitAInit h3).isDet = true := by
  dsimp only [emitAInit, MProg.isDet]
  rw [emitBar_isDet, emitBar_isDet, forUnary_isDet (emitBar_isDet h3 _ _)]; rfl

private theorem emitAInit_eval {alpha S : Nat} (h3 : 3 <= alpha) {P : MaxPlusPair} {st : MState 24 alpha}
    (hsp : st.InSpace S) (hhQA : st.heads redT.tQA = 0) (hQA : IsUnaryLen (st.tapes redT.tQA) P.qASize)
    (hQAS : P.qASize < S)
    (hBound : st.heads redOut + (encodeNMaxVec (P.qASize + 2) (redA P.autA).init).length < S) :
    EmitsBits h3 S redOut (emitAInit h3) (encodeNMaxVec (P.qASize + 2) (redA P.autA).init) st := by
  rw [redA_init_encode] at hBound |-
  rw [List.length_append, List.length_append, length_omegaBarBits, length_omegaBarBits,
      length_encodeFinList_const 2 _ _ (fun _ => rfl)] at hBound
  have h1 := emitBar_eval (tOut := redOut) h3 .zero hsp (by omega)
  have h2 := emitBar_eval (tOut := redOut) h3 .negInf (evalMProg_inSpace h1).2
    (by dsimp only [MState.setTape, MState.setHead]; rw [ite_eq_left rfl, length_omegaBarBits]; omega)
  have h12 := emitsBits_seq h1 h2
  have h3p : EmitsBits h3 S redOut (forUnary redT.tQA (emitBar h3 redOut .negInf))
      (encodeFinList P.qASize (fun _ => omegaBarBits .negInf)) _ :=
    emitsBits_forUnary_const h3 (by decide) (evalMProg_inSpace h12).2
      (by dsimp only [MState.setTape, MState.setHead]; rw [ite_eq_right (by decide)]; exact hhQA) hQAS
      (by dsimp only [MState.setTape]; rw [ite_eq_right (by decide)]; exact hQA)
      (by change ((st.setHead redOut (st.heads redOut + (omegaBarBits .zero ++ omegaBarBits .negInf).length)).heads
            redOut) + P.qASize * (omegaBarBits .negInf).length < S
          rw [MState.setHead_heads_self, List.length_append, length_omegaBarBits, length_omegaBarBits]; omega)
      (fun s' hs' hbd _ _ =>
        emitBar_eval (tOut := redOut) h3 .negInf hs' (by rw [length_omegaBarBits] at hbd; exact hbd))
  exact emitsBits_seq h12 h3p

private def emitAFinal {alpha : Nat} (hA : 5 <= alpha) : MProg 24 alpha :=
  have h3 : 3 <= alpha := by omega
  .seq (.write redAcc (omegaBarSym hA .zero))
    (.seq (forUnary redT.tQA
            (.seq (copyCell redT.tInitA redTmp)
              (.seq (combineCell redT.tFinalA redTmp (omegaAddSym hA))
                (.seq (combineCell redTmp redAcc (omegaMaxSym hA))
                  (.seq (.move redT.tInitA .right) (.move redT.tFinalA .right))))))
      (.seq (rewind redT.tInitA)
        (.seq (rewind redT.tFinalA)
          (.seq (.seq (emitBarCell hA redAcc redOut) (emitBar h3 redOut .zero))
                (emitBarVecRewind hA redT.tQA redT.tFinalA)))))

private theorem emitAFinal_isDet {alpha : Nat} (hA : 5 <= alpha) : (emitAFinal hA).isDet = true := by
  dsimp only [emitAFinal, MProg.isDet]
  have hb : (MProg.seq (copyCell redT.tInitA redTmp)
      (.seq (combineCell redT.tFinalA redTmp (omegaAddSym hA))
        (.seq (combineCell redTmp redAcc (omegaMaxSym hA))
          (.seq (.move redT.tInitA .right) (.move redT.tFinalA .right))))).isDet = true := by
    dsimp only [MProg.isDet, MProg.move]
    rw [copyCell_isDet, combineCell_isDet, combineCell_isDet]; rfl
  rw [forUnary_isDet hb, rewind_isDet, rewind_isDet, emitBarCell_isDet, emitBar_isDet, emitBarVecRewind_isDet]; rfl

private theorem emitAFinal_eval {alpha S : Nat} (hA : 5 <= alpha) {P : MaxPlusPair} {st : MState 24 alpha}
    (hsp : st.InSpace S)
    (hhQA : st.heads redT.tQA = 0) (hhIA : st.heads redT.tInitA = 0) (hhFA : st.heads redT.tFinalA = 0)
    (hQA : IsUnaryLen (st.tapes redT.tQA) P.qASize)
    (hIA : forall p : Fin P.qASize, st.tapes redT.tInitA p.val = omegaBarSym hA (NMax.bar (P.autA.init p)))
    (hFA : forall q : Fin P.qASize, st.tapes redT.tFinalA q.val = omegaBarSym hA (NMax.bar (P.autA.final q)))
    (hQAS : P.qASize < S)
    (hBound : st.heads redOut + (encodeNMaxVec (P.qASize + 2) (redA P.autA).final).length < S) :
    EmitsBelow (by omega) S 20 (emitAFinal hA) (encodeNMaxVec (P.qASize + 2) (redA P.autA).final) st := by
  have h3 : 3 <= alpha := by omega
  rw [redA_final_encode] at hBound |-
  rw [List.length_append, List.length_append, length_omegaBarBits, length_omegaBarBits,
      length_encodeFinList_const 2 _ _ (fun q0 => length_omegaBarBits _)] at hBound
  let fTerm (p : Fin P.qASize) : OmegaBar := OmegaBar.add (NMax.bar (P.autA.init p)) (NMax.bar (P.autA.final p))
  let accAt (k : Nat) (hk : k <= P.qASize) : OmegaBar :=
    finFoldAux OmegaBar.zero (fun p a => OmegaBar.max a (fTerm p)) k hk
  let st0 := st.write redAcc (omegaBarSym hA .zero)
  have hw0 : EvalMProg S (.write redAcc (omegaBarSym hA .zero)) st st0 := EvalMProg.write hsp
  have hsp0 := (evalMProg_inSpace hw0).2
  let R (k : Nat) (s : MState 24 alpha) : Prop :=
    exists hk : k <= P.qASize,
      s.heads redT.tInitA = k /\ s.heads redT.tFinalA = k /\
      s.read redAcc = omegaBarSym hA (accAt k hk) /\
      (forall t : Fin 24, t.val < 20 -> s.tapes t = st.tapes t) /\
      (forall t : Fin 24, Not (t = redT.tQA) -> Not (t = redT.tInitA) -> Not (t = redT.tFinalA) ->
        s.heads t = st.heads t)
  have hloop : forall rem i (s : MState 24 alpha), i + rem = P.qASize -> s.InSpace S ->
      s.heads redT.tQA = i -> s.tapes redT.tQA = st.tapes redT.tQA -> R i s ->
      exists sEnd : MState 24 alpha,
        EvalMProg S (.whileSym redT.tQA (fun a => decide (Not (a.val = 0)))
          (.seq (.seq (copyCell redT.tInitA redTmp)
            (.seq (combineCell redT.tFinalA redTmp (omegaAddSym hA))
              (.seq (combineCell redTmp redAcc (omegaMaxSym hA))
                (.seq (.move redT.tInitA .right) (.move redT.tFinalA .right)))))
            (.move redT.tQA .right))) s sEnd /\ R P.qASize sEnd := by
    intro rem; induction rem with
    | zero =>
      intro i s hi hspi hhqi htpqi hRi
      have hie : i = P.qASize := by omega
      subst hie
      have hp : decide (Not ((s.read redT.tQA).val = 0)) = false := decide_eq_false (fun h => h (by
        dsimp only [MState.read]; rw [hhqi, htpqi]; exact hQA.2))
      exact Exists.intro s (And.intro (EvalMProg.whileSymDone hspi hp) hRi)
    | succ rem ih =>
      intro i s hi hspi hhqi htpqi hRi
      have hilt : i < P.qASize := by omega
      cases hRi with | intro hle hR =>
      have hp : decide (Not ((s.read redT.tQA).val = 0)) = true := decide_eq_true (by
        dsimp only [MState.read]; rw [hhqi, htpqi]; exact hQA.1 i hilt)
      have hc1 := copyCell_eval (src := redT.tInitA) (dst := redTmp) hspi
      have hsp1 := (evalMProg_inSpace hc1).2
      have hc2 := combineCell_eval (src := redT.tFinalA) (dst := redTmp) (f := omegaAddSym hA) hsp1
      have hsp2 := (evalMProg_inSpace hc2).2
      have hc3 := combineCell_eval (src := redTmp) (dst := redAcc) (f := omegaMaxSym hA) hsp2
      have hsp3 := (evalMProg_inSpace hc3).2
      have hm1 := EvalMProg.move (t := redT.tInitA) (mv := .right) hsp3 (by
        dsimp only [MState.write, applyMove]; rw [hR.1]; omega)
      have hm2 := EvalMProg.move (t := redT.tFinalA) (mv := .right) (evalMProg_inSpace hm1).2 (by
        dsimp only [MState.move, MState.write, applyMove]; rw [ite_eq_right (by decide), hR.2.1]; omega)
      have hm3 := EvalMProg.move (t := redT.tQA) (mv := .right) (evalMProg_inSpace hm2).2 (by
        dsimp only [MState.move, MState.write, applyMove]
        rw [ite_eq_right (by decide), ite_eq_right (by decide), hhqi]; omega)
      have hreadI : s.read redT.tInitA = omegaBarSym hA (NMax.bar (P.autA.init (Fin.mk i hilt))) := by
        dsimp only [MState.read]; rw [hR.1, hR.2.2.2.1 redT.tInitA (by decide)]; exact hIA (Fin.mk i hilt)
      have hreadF : (s.write redTmp (s.read redT.tInitA)).read redT.tFinalA =
          omegaBarSym hA (NMax.bar (P.autA.final (Fin.mk i hilt))) := by
        rw [read_write_ne _ (by decide)]; dsimp only [MState.read]
        rw [hR.2.1, hR.2.2.2.1 redT.tFinalA (by decide)]; exact hFA (Fin.mk i hilt)
      have hreadT1 : (s.write redTmp (s.read redT.tInitA)).read redTmp =
          omegaBarSym hA (NMax.bar (P.autA.init (Fin.mk i hilt))) := by
        rw [read_write_self, hreadI]
      have hreadT2 : ((s.write redTmp (s.read redT.tInitA)).write redTmp
          (omegaAddSym hA ((s.write redTmp (s.read redT.tInitA)).read redT.tFinalA)
            ((s.write redTmp (s.read redT.tInitA)).read redTmp))).read redTmp =
          omegaBarSym hA (fTerm (Fin.mk i hilt)) := by
        rw [read_write_self, hreadF, hreadT1, omegaAddSym_bar]
        dsimp only [fTerm]; congr 1
        cases NMax.bar (P.autA.init (Fin.mk i hilt)) <;> cases NMax.bar (P.autA.final (Fin.mk i hilt)) <;> rfl
      have hreadAccPrev : ((s.write redTmp (s.read redT.tInitA)).write redTmp
          (omegaAddSym hA ((s.write redTmp (s.read redT.tInitA)).read redT.tFinalA)
            ((s.write redTmp (s.read redT.tInitA)).read redTmp))).read redAcc =
          omegaBarSym hA (accAt i hle) := by
        rw [read_write_ne _ (by decide), read_write_ne _ (by decide)]; exact hR.2.2.1
      have hRN : R (i + 1) ((((((s.write redTmp (s.read redT.tInitA)).write redTmp
          (omegaAddSym hA ((s.write redTmp (s.read redT.tInitA)).read redT.tFinalA)
            ((s.write redTmp (s.read redT.tInitA)).read redTmp))).write redAcc
          (omegaMaxSym hA
            (((s.write redTmp (s.read redT.tInitA)).write redTmp
              (omegaAddSym hA ((s.write redTmp (s.read redT.tInitA)).read redT.tFinalA)
                ((s.write redTmp (s.read redT.tInitA)).read redTmp))).read redTmp)
            (((s.write redTmp (s.read redT.tInitA)).write redTmp
              (omegaAddSym hA ((s.write redTmp (s.read redT.tInitA)).read redT.tFinalA)
                ((s.write redTmp (s.read redT.tInitA)).read redTmp))).read redAcc))).move
          redT.tInitA .right).move redT.tFinalA .right).move redT.tQA .right) := by
        refine Exists.intro hilt (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ ?_))))
        . dsimp only [MState.move, MState.write, applyMove]
          rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left rfl, hR.1]
        . dsimp only [MState.move, MState.write, applyMove]
          rw [ite_eq_right (by decide), ite_eq_left rfl, ite_eq_right (by decide), hR.2.1]
        . have hmvAcc : forall (u : MState 24 alpha),
              (((u.move redT.tInitA .right).move redT.tFinalA .right).move redT.tQA .right).read redAcc =
                u.read redAcc := fun u => by
            dsimp only [MState.read, MState.move]
            rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide)]
          rw [hmvAcc, read_write_self, hreadT2, hreadAccPrev, omegaMaxSym_bar]
          dsimp only [accAt, finFoldAux]; congr 1
          exact omegaBar_max_comm _ _
        . intro t ht; dsimp only [MState.move, MState.write]
          rw [ite_eq_right (fin_ne_of_lt_ge_bp ht (by decide)),
              ite_eq_right (fin_ne_of_lt_ge_bp ht (by decide)),
              ite_eq_right (fin_ne_of_lt_ge_bp ht (by decide))]
          exact hR.2.2.2.1 t ht
        . intro t hq hi' hf'; dsimp only [MState.move, MState.write]
          rw [ite_eq_right hq, ite_eq_right hf', ite_eq_right hi']; exact hR.2.2.2.2 t hq hi' hf'
      cases ih (i + 1) _ (by omega) (evalMProg_inSpace hm3).2
        (by dsimp only [MState.move, MState.write, applyMove]
            rw [ite_eq_left rfl, ite_eq_right (by decide), ite_eq_right (by decide), hhqi])
        (by dsimp only [MState.move, MState.write]
            rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide)]; exact htpqi)
        hRN with | intro sEnd hsEnd =>
      exact Exists.intro sEnd (And.intro
        (EvalMProg.whileSymStep hspi hp
          (EvalMProg.seq (EvalMProg.seq hc1 (EvalMProg.seq hc2 (EvalMProg.seq hc3 (EvalMProg.seq hm1 hm2)))) hm3)
          hsEnd.1) hsEnd.2)
  have hR0 : R 0 st0 := Exists.intro (Nat.zero_le P.qASize)
    (And.intro hhIA (And.intro hhFA
      (And.intro (by dsimp only [st0, MState.read, MState.write]; rw [ite_eq_left rfl, writeTape_self]; rfl)
        (And.intro
          (fun t ht => by dsimp only [st0, MState.write]; exact ite_eq_right (fin_ne_of_lt_ge_bp ht (by decide)))
          (fun _ _ _ _ => rfl)))))
  cases hloop P.qASize 0 st0 (Nat.zero_add P.qASize) hsp0 hhQA
      (by dsimp only [st0, MState.write]; exact ite_eq_right (by decide)) hR0 with | intro sL hsL =>
  cases hsL.2 with | intro _ hRL =>
  have hrQ := rewind_eval (t := redT.tQA) (evalMProg_inSpace hsL.1).2
  have hrI := rewind_eval (t := redT.tInitA) (evalMProg_inSpace hrQ).2
  have hrF := rewind_eval (t := redT.tFinalA) (evalMProg_inSpace hrI).2
  let sMid := ((sL.setHead redT.tQA 0).setHead redT.tInitA 0).setHead redT.tFinalA 0
  have hAccVal : accAt P.qASize (Nat.le_refl P.qASize) = final0ValBar P.autA := by
    dsimp only [accAt, final0ValBar, finMax, finFold]
    exact finFoldAux_omegaBar_shift fTerm .zero P.qASize (Nat.le_refl _)
  have hReadMid : sMid.read redAcc = omegaBarSym hA (final0ValBar P.autA) := by
    rw [<- hAccVal]; dsimp only [sMid, MState.read, MState.setHead]
    rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide)]; exact hRL.2.2.1
  have hMidOutH : sMid.heads redOut = st.heads redOut := by
    dsimp only [sMid, MState.setHead]
    rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide)]
    exact hRL.2.2.2.2 redOut (by decide) (by decide) (by decide)
  have hMidOutT : sMid.tapes redOut = st.tapes redOut := hRL.2.2.2.1 redOut (by decide)
  have he1 := emitBarCell_eval hA (src := redAcc) (tOut := redOut) (evalMProg_inSpace hrF).2 hReadMid
    (by rw [hMidOutH]; omega)
  have he2 := emitBar_eval (tOut := redOut) h3 .zero (evalMProg_inSpace he1).2
    (by change sMid.heads redOut + (omegaBarBits (final0ValBar P.autA)).length + 2 < S
        rw [hMidOutH, length_omegaBarBits]; omega)
  have he12 := emitsBits_seq he1 he2
  have he3 := emitBarVecRewind_eval hA (tLim := redT.tQA) (tSrc := redT.tFinalA)
    (f := fun q0 => NMax.bar (P.autA.final q0))
    (by decide) (by decide) (by decide) (evalMProg_inSpace he12).2
    (by dsimp only [MState.setTape, MState.setHead, sMid]
        rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left rfl])
    (by dsimp only [MState.setTape, MState.setHead, sMid]; rw [ite_eq_right (by decide), ite_eq_left rfl])
    hQAS (by rw [MState.setTape_tapes_ne _ _ (by decide)]; change IsUnaryLen (sL.tapes redT.tQA) P.qASize
             rw [hRL.2.2.2.1 redT.tQA (by decide)]; exact hQA)
    (by change sMid.heads redOut + (omegaBarBits (final0ValBar P.autA) ++ omegaBarBits .zero).length + P.qASize * 2 < S
        rw [hMidOutH, List.length_append, length_omegaBarBits, length_omegaBarBits]; omega)
    (fun q0 => by rw [MState.setTape_tapes_ne _ _ (by decide)]; change sL.tapes redT.tFinalA q0.val = _
                  rw [hRL.2.2.2.1 redT.tFinalA (by decide)]; exact hFA q0)
  have heAll := emitsBits_seq he12 he3
  have hEvalFull : EvalMProg S (emitAFinal hA) st _ :=
    EvalMProg.seq hw0 (EvalMProg.seq (EvalMProg.seq hsL.1 hrQ)
      (EvalMProg.seq hrI (EvalMProg.seq hrF heAll)))
  refine Exists.intro _ (And.intro hEvalFull (And.intro ?_ (And.intro ?_ ?_)))
  . change sMid.heads redOut + _ = st.heads redOut + _; rw [hMidOutH]
  . change writeBitsAt h3 (sMid.tapes redOut) (sMid.heads redOut) _ = _; rw [hMidOutH, hMidOutT]
  . have hhdMid : forall t : Fin 24, Not (t = redOut) -> sMid.heads t = st.heads t := by
      intro t ho; dsimp only [sMid, MState.setHead]
      by_cases hf : t = redT.tFinalA
      . subst hf; rw [ite_eq_left rfl]; exact hhFA.symm
      . by_cases hi' : t = redT.tInitA
        . subst hi'; rw [ite_eq_right hf, ite_eq_left rfl]; exact hhIA.symm
        . by_cases hq : t = redT.tQA
          . subst hq; rw [ite_eq_right hf, ite_eq_right hi', ite_eq_left rfl]; exact hhQA.symm
          . rw [ite_eq_right hf, ite_eq_right hi', ite_eq_right hq]; exact hRL.2.2.2.2 t hq hi' hf
    refine And.intro (fun t ht ho => And.intro ?_ ?_) (fun t _ ho => ?_)
    . dsimp only [MState.setTape, MState.setHead]; rw [ite_eq_right ho]; exact hhdMid t ho
    . dsimp only [MState.setTape, sMid]; rw [ite_eq_right ho]; exact hRL.2.2.2.1 t ht
    . dsimp only [MState.setTape, MState.setHead]; rw [ite_eq_right ho]; exact hhdMid t ho

private def emitBInit {alpha : Nat} (hA : 5 <= alpha) : MProg 24 alpha :=
  .seq (emitBar (by omega) redOut .zero) (emitBarVecRewind hA redT.tQB redT.tInitB)

private theorem emitBInit_isDet {alpha : Nat} (hA : 5 <= alpha) : (emitBInit hA).isDet = true := by
  dsimp only [emitBInit, MProg.isDet]; rw [emitBar_isDet, emitBarVecRewind_isDet]; rfl

private theorem emitBInit_eval {alpha S : Nat} (hA : 5 <= alpha) {P : MaxPlusPair} {st : MState 24 alpha}
    (hsp : st.InSpace S) (hhQB : st.heads redT.tQB = 0) (hhIB : st.heads redT.tInitB = 0)
    (hQB : IsUnaryLen (st.tapes redT.tQB) P.qBSize)
    (hIB : forall i : Fin P.qBSize, st.tapes redT.tInitB i.val = omegaBarSym hA (NMax.bar (P.autB.init i)))
    (hQBS : P.qBSize < S)
    (hBound : st.heads redOut + (encodeNMaxVec (P.qBSize + 1) (redB (qASize := P.qASize) P.autB).init).length < S) :
    EmitsBits (by omega) S redOut (emitBInit hA)
      (encodeNMaxVec (P.qBSize + 1) (redB (qASize := P.qASize) P.autB).init) st := by
  rw [redB_init_encode] at hBound |-
  rw [List.length_append, length_omegaBarBits,
      length_encodeFinList_const 2 _ _ (fun i => length_omegaBarBits _)] at hBound
  have h1 := emitBar_eval (tOut := redOut) (by omega) .zero hsp (by omega)
  have h2 := emitBarVecRewind_eval hA (tLim := redT.tQB) (tSrc := redT.tInitB)
    (f := fun i => NMax.bar (P.autB.init i))
    (by decide) (by decide) (by decide) (evalMProg_inSpace h1).2
    (by dsimp only [MState.setTape, MState.setHead]; rw [ite_eq_right (by decide)]; exact hhQB)
    (by dsimp only [MState.setTape, MState.setHead]; rw [ite_eq_right (by decide)]; exact hhIB)
    hQBS (by dsimp only [MState.setTape]; rw [ite_eq_right (by decide)]; exact hQB)
    (by dsimp only [MState.setTape, MState.setHead]; rw [ite_eq_left rfl, length_omegaBarBits]; omega)
    (fun i => by dsimp only [MState.setTape]; rw [ite_eq_right (by decide)]; exact hIB i)
  exact emitsBits_seq h1 h2

private def emitBFinal {alpha : Nat} (hA : 5 <= alpha) : MProg 24 alpha :=
  .seq (emitBar (by omega) redOut .zero) (emitBarVecRewind hA redT.tQB redT.tFinalB)

private theorem emitBFinal_isDet {alpha : Nat} (hA : 5 <= alpha) : (emitBFinal hA).isDet = true := by
  dsimp only [emitBFinal, MProg.isDet]; rw [emitBar_isDet, emitBarVecRewind_isDet]; rfl

private theorem emitBFinal_eval {alpha S : Nat} (hA : 5 <= alpha) {P : MaxPlusPair} {st : MState 24 alpha}
    (hsp : st.InSpace S) (hhQB : st.heads redT.tQB = 0) (hhFB : st.heads redT.tFinalB = 0)
    (hQB : IsUnaryLen (st.tapes redT.tQB) P.qBSize)
    (hFB : forall j : Fin P.qBSize, st.tapes redT.tFinalB j.val = omegaBarSym hA (NMax.bar (P.autB.final j)))
    (hQBS : P.qBSize < S)
    (hBound : st.heads redOut + (encodeNMaxVec (P.qBSize + 1) (redB (qASize := P.qASize) P.autB).final).length < S) :
    EmitsBits (by omega) S redOut (emitBFinal hA)
      (encodeNMaxVec (P.qBSize + 1) (redB (qASize := P.qASize) P.autB).final) st := by
  rw [redB_final_encode] at hBound |-
  rw [List.length_append, length_omegaBarBits,
      length_encodeFinList_const 2 _ _ (fun j => length_omegaBarBits _)] at hBound
  have h1 := emitBar_eval (tOut := redOut) (by omega) .zero hsp (by omega)
  have h2 := emitBarVecRewind_eval hA (tLim := redT.tQB) (tSrc := redT.tFinalB)
    (f := fun j => NMax.bar (P.autB.final j))
    (by decide) (by decide) (by decide) (evalMProg_inSpace h1).2
    (by dsimp only [MState.setTape, MState.setHead]; rw [ite_eq_right (by decide)]; exact hhQB)
    (by dsimp only [MState.setTape, MState.setHead]; rw [ite_eq_right (by decide)]; exact hhFB)
    hQBS (by dsimp only [MState.setTape]; rw [ite_eq_right (by decide)]; exact hQB)
    (by dsimp only [MState.setTape, MState.setHead]; rw [ite_eq_left rfl, length_omegaBarBits]; omega)
    (fun j => by dsimp only [MState.setTape]; rw [ite_eq_right (by decide)]; exact hFB j)
  exact emitsBits_seq h1 h2

private def emitBTransMatA {alpha : Nat} (hA : 5 <= alpha) : MProg 24 alpha :=
  have h3 : 3 <= alpha := by omega
  .seq (.seq (emitBar h3 redOut .zero) (forUnary redT.tQB (emitBar h3 redOut .negInf)))
    (.seq (seek3D redAIdx redT.tQB redZero redT.tQ2 redZero redT.tTransB)
      (.seq (forUnary redT.tQB (.seq (emitBar h3 redOut .negInf) (emitBarVecStep hA redT.tQ2 redT.tTransB)))
        (rewind redT.tTransB)))

private theorem emitBTransMatA_isDet {alpha : Nat} (hA : 5 <= alpha) : (emitBTransMatA hA).isDet = true := by
  dsimp only [emitBTransMatA, MProg.isDet]
  rw [emitBar_isDet, forUnary_isDet (emitBar_isDet _ _ _), seek3D_isDet,
      forUnary_isDet (by dsimp only [MProg.isDet]; rw [emitBar_isDet, emitBarVecStep_isDet]; rfl), rewind_isDet]; rfl

private theorem emitBTransMatA_eval {alpha S : Nat} (hA : 5 <= alpha) {P : MaxPlusPair}
    (a : Fin P.sigmaSize) {st : MState 24 alpha}
    (hsp : st.InSpace S)
    (hhA : st.heads redAIdx = 0) (hhQB : st.heads redT.tQB = 0) (hhQ2 : st.heads redT.tQ2 = 0)
    (hhZ : st.heads redZero = 0) (hhTB : st.heads redT.tTransB = 0)
    (huA : IsUnaryLen (st.tapes redAIdx) a.val) (huQB : IsUnaryLen (st.tapes redT.tQB) P.qBSize)
    (huQ2 : IsUnaryLen (st.tapes redT.tQ2) P.qBSize) (huZ : IsUnaryLen (st.tapes redZero) 0)
    (hTB : forall (a' : Fin P.sigmaSize) (i j : Fin P.qBSize),
      st.tapes redT.tTransB ((a'.val * P.qBSize + i.val) * P.qBSize + j.val) =
        omegaBarSym hA (NMax.bar (P.autB.trans a' i j)))
    (hSigS : P.sigmaSize < S) (hQBS : P.qBSize < S)
    (hTBS : P.sigmaSize * (P.qBSize * P.qBSize) < S)
    (hOutBound : st.heads redOut + (P.qBSize + 1) * ((P.qBSize + 1) * 2) < S) :
    EmitsBits (by omega) S redOut (emitBTransMatA hA)
      ((omegaBarBits .zero ++ encodeFinList P.qBSize (fun _ => omegaBarBits .negInf)) ++
        encodeFinList P.qBSize (fun i =>
          omegaBarBits .negInf ++ encodeFinList P.qBSize (fun j => omegaBarBits (NMax.bar (P.autB.trans a i j)))))
      st := by
  have h3 : 3 <= alpha := by omega
  have hRowLen : 2 + P.qBSize * 2 = (P.qBSize + 1) * 2 := by omega
  have hTotLen : (P.qBSize + 1) * ((P.qBSize + 1) * 2) = (2 + P.qBSize * 2) + P.qBSize * (2 + P.qBSize * 2) := by
    rw [hRowLen, Nat.add_mul, Nat.one_mul, Nat.add_comm]
  have h0 := emitBar_eval (tOut := redOut) h3 .zero hsp (by omega)
  have h1 : EmitsBits h3 S redOut (forUnary redT.tQB (emitBar h3 redOut .negInf))
      (encodeFinList P.qBSize (fun _ => omegaBarBits .negInf)) _ :=
    emitsBits_forUnary_const h3 (by decide) (evalMProg_inSpace h0).2
      (by dsimp only [MState.setTape, MState.setHead]; rw [ite_eq_right (by decide)]; exact hhQB) hQBS
      (by dsimp only [MState.setTape]; rw [ite_eq_right (by decide)]; exact huQB)
      (by dsimp only [MState.setTape, MState.setHead]
          rw [ite_eq_left rfl, length_omegaBarBits, length_omegaBarBits]; omega)
      (fun s' hs' hbd _ _ =>
        emitBar_eval (tOut := redOut) h3 .negInf hs' (by rw [length_omegaBarBits] at hbd; exact hbd))
  have h01 := emitsBits_seq h0 h1
  let row0Bits := omegaBarBits .zero ++ encodeFinList P.qBSize (fun _ => omegaBarBits .negInf)
  have hR0Len : row0Bits.length = 2 + P.qBSize * 2 := by
    dsimp only [row0Bits]; rw [List.length_append, length_omegaBarBits, length_encodeFinList_const 2 _ _ (fun _ => rfl)]
  let st1 := (st.setHead redOut (st.heads redOut + row0Bits.length)).setTape redOut
    (writeBitsAt h3 (st.tapes redOut) (st.heads redOut) row0Bits)
  have hsp1 : st1.InSpace S := (evalMProg_inSpace h01).2
  have haMulLe : (a.val + 1) * (P.qBSize * P.qBSize) <= P.sigmaSize * (P.qBSize * P.qBSize) :=
    Nat.mul_le_mul_right _ a.isLt
  have hSeekBound : a.val * P.qBSize * P.qBSize < S := by
    rw [Nat.mul_assoc]; rw [Nat.add_mul, Nat.one_mul] at haMulLe; omega
  have hSeek := seek3D_eval (S := S) (a := a.val) (bStride := P.qBSize) (b := 0) (cStride := P.qBSize) (c := 0)
    (tA := redAIdx) (tBStride := redT.tQB) (tB := redZero) (tCStride := redT.tQ2) (tC := redZero) (tDst := redT.tTransB)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    hsp1
    (by dsimp only [st1, MState.setTape, MState.setHead]; rw [ite_eq_right (by decide)]; exact hhA)
    (by dsimp only [st1, MState.setTape, MState.setHead]; rw [ite_eq_right (by decide)]; exact hhQB)
    (by dsimp only [st1, MState.setTape, MState.setHead]; rw [ite_eq_right (by decide)]; exact hhZ)
    (by dsimp only [st1, MState.setTape, MState.setHead]; rw [ite_eq_right (by decide)]; exact hhQ2)
    (by dsimp only [st1, MState.setTape, MState.setHead]; rw [ite_eq_right (by decide)]; exact hhZ)
    (by have := a.isLt; omega) hQBS (by omega) hQBS (by omega)
    (by dsimp only [st1, MState.setTape]; rw [ite_eq_right (by decide)]; exact huA)
    (by dsimp only [st1, MState.setTape]; rw [ite_eq_right (by decide)]; exact huQB)
    (by dsimp only [st1, MState.setTape]; rw [ite_eq_right (by decide)]; exact huZ)
    (by dsimp only [st1, MState.setTape]; rw [ite_eq_right (by decide)]; exact huQ2)
    (by dsimp only [st1, MState.setTape]; rw [ite_eq_right (by decide)]; exact huZ)
    (by dsimp only [st1, MState.setTape, MState.setHead]
        rw [ite_eq_right (by decide), hhTB, Nat.zero_add, Nat.add_zero, Nat.add_zero]; exact hSeekBound)
  have hSeekOff : st1.heads redT.tTransB + ((a.val * P.qBSize + 0) * P.qBSize + 0) = a.val * P.qBSize * P.qBSize := by
    dsimp only [st1, MState.setTape, MState.setHead]
    rw [ite_eq_right (by decide), hhTB, Nat.zero_add, Nat.add_zero, Nat.add_zero]
  rw [hSeekOff] at hSeek
  let rowBits (i : Fin P.qBSize) : List Bool :=
    omegaBarBits .negInf ++ encodeFinList P.qBSize (fun j => omegaBarBits (NMax.bar (P.autB.trans a i j)))
  have hRowBitsLen : forall i : Fin P.qBSize, (rowBits i).length = 2 + P.qBSize * 2 := fun i => by
    dsimp only [rowBits]
    rw [List.length_append, length_omegaBarBits, length_encodeFinList_const 2 _ _ (fun _ => length_omegaBarBits _)]
  let pref (k : Nat) (hk : k <= P.qBSize) : List Bool := encodeFinPrefix P.qBSize rowBits k hk
  have hPrefLen : forall k (hk : k <= P.qBSize), (pref k hk).length = k * (2 + P.qBSize * 2) := by
    intro k; induction k with
    | zero => intro _; rw [Nat.zero_mul]; rfl
    | succ k ih =>
      intro hk; dsimp only [pref, encodeFinPrefix]
      rw [List.length_append, ih (Nat.le_of_succ_le hk), hRowBitsLen, Nat.add_mul, Nat.one_mul]
  let inv (i : Nat) : MState 24 alpha :=
    if hi : i <= P.qBSize then
      (((st1.setHead redT.tQB i).setHead redT.tTransB (a.val * P.qBSize * P.qBSize + i * P.qBSize)).setHead
        redOut (st1.heads redOut + i * (2 + P.qBSize * 2))).setTape redOut
        (writeBitsAt h3 (st1.tapes redOut) (st1.heads redOut) (pref i hi))
    else st1
  have hst1H : st1.heads redOut = st.heads redOut + (2 + P.qBSize * 2) := by
    dsimp only [st1, MState.setTape, MState.setHead]; rw [ite_eq_left rfl, hR0Len]
  have hinv0 : inv 0 = st1.setHead redT.tTransB (a.val * P.qBSize * P.qBSize) := by
    dsimp only [inv]; rw [dite_eq_left_of_eq_true (eq_true (Nat.zero_le P.qBSize))]
    dsimp only [pref, encodeFinPrefix, writeBitsAt]; rw [Nat.zero_mul, Nat.add_zero, Nat.zero_mul, Nat.add_zero]
    have hq0 : st1.heads redT.tQB = 0 := by
      dsimp only [st1, MState.setTape, MState.setHead]; rw [ite_eq_right (by decide)]; exact hhQB
    rw [<- hq0, st1.setHead_same redT.tQB]
    have ho0 : (st1.setHead redT.tTransB (a.val * P.qBSize * P.qBSize)).heads redOut = st1.heads redOut :=
      MState.setHead_heads_ne _ _ (by decide)
    rw [<- ho0, MState.setHead_same]
    have ht0 : (st1.setHead redT.tTransB (a.val * P.qBSize * P.qBSize)).tapes redOut = st1.tapes redOut := rfl
    rw [<- ht0, MState.setTape_same]
  have hfor : EvalMProg S
      (forUnary redT.tQB (.seq (emitBar h3 redOut .negInf) (emitBarVecStep hA redT.tQ2 redT.tTransB)))
      (inv 0) ((inv P.qBSize).setHead redT.tQB 0) := by
    refine forUnary_eval (inv := inv) (by rw [hinv0]; exact (evalMProg_inSpace hSeek).2)
      (by rw [hinv0]; dsimp only [st1, MState.setTape, MState.setHead]
          rw [ite_eq_right (by decide), ite_eq_right (by decide)]; exact hhQB)
      hQBS (by rw [hinv0]; change IsUnaryLen (st1.tapes redT.tQB) P.qBSize
               dsimp only [st1]; rw [MState.setTape_tapes_ne _ _ (by decide)]; exact huQB) ?_
    intro i hi hspi hhdi htpi
    have hle : i <= P.qBSize := Nat.le_of_lt hi
    have hinvEq : inv i =
        (((st1.setHead redT.tQB i).setHead redT.tTransB (a.val * P.qBSize * P.qBSize + i * P.qBSize)).setHead
          redOut (st1.heads redOut + i * (2 + P.qBSize * 2))).setTape redOut
          (writeBitsAt h3 (st1.tapes redOut) (st1.heads redOut) (pref i hle)) := by
      dsimp only [inv]; exact dite_eq_left_of_eq_true (eq_true hle)
    have hmulO : (i + 1) * (2 + P.qBSize * 2) <= P.qBSize * (2 + P.qBSize * 2) := Nat.mul_le_mul_right _ hi
    rw [Nat.add_mul, Nat.one_mul] at hmulO
    have hhOi : (inv i).heads redOut = st1.heads redOut + i * (2 + P.qBSize * 2) := by
      rw [hinvEq]; dsimp only [MState.setTape, MState.setHead]; exact ite_eq_left rfl
    have heNeg := emitBar_eval (tOut := redOut) h3 .negInf hspi (by rw [hhOi, hst1H]; omega)
    have hmulB : (i + 1) * P.qBSize <= P.qBSize * P.qBSize := Nat.mul_le_mul_right _ hi
    rw [Nat.add_mul, Nat.one_mul] at hmulB
    have hBndSrc : a.val * P.qBSize * P.qBSize + i * P.qBSize + P.qBSize < S := by
      rw [Nat.add_mul, Nat.one_mul] at haMulLe; rw [Nat.mul_assoc]; omega
    have heRow := emitBarVecStep_eval (base := a.val * P.qBSize * P.qBSize + i * P.qBSize) hA
      (tLim := redT.tQ2) (tSrc := redT.tTransB) (f := fun j => NMax.bar (P.autB.trans a (Fin.mk i hi) j))
      (by decide) (by decide) (by decide) (evalMProg_inSpace heNeg).2
      (by rw [hinvEq]; dsimp only [MState.setTape, MState.setHead]
          rw [ite_eq_right (show Not (redT.tQ2 = redOut) by decide),
              ite_eq_right (show Not (redT.tQ2 = redOut) by decide),
              ite_eq_right (show Not (redT.tQ2 = redT.tTransB) by decide),
              ite_eq_right (show Not (redT.tQ2 = redT.tQB) by decide)]
          dsimp only [st1, MState.setTape, MState.setHead]
          rw [ite_eq_right (show Not (redT.tQ2 = redOut) by decide)]; exact hhQ2)
      (by rw [hinvEq]; dsimp only [MState.setTape, MState.setHead]
          rw [ite_eq_right (show Not (redT.tTransB = redOut) by decide),
              ite_eq_right (show Not (redT.tTransB = redOut) by decide), ite_eq_left rfl])
      hQBS (by rw [MState.setTape_tapes_ne _ _ (by decide)]
               change IsUnaryLen ((inv i).tapes redT.tQ2) P.qBSize
               rw [hinvEq, MState.setTape_tapes_ne _ _ (by decide)]
               change IsUnaryLen (st1.tapes redT.tQ2) P.qBSize
               dsimp only [st1]; rw [MState.setTape_tapes_ne _ _ (by decide)]; exact huQ2)
      hBndSrc
      (by change ((inv i).setHead redOut ((inv i).heads redOut + (omegaBarBits .negInf).length)).heads redOut +
            P.qBSize * 2 < S
          rw [MState.setHead_heads_self, hhOi, hst1H, length_omegaBarBits]; omega)
      (fun j => by
        rw [MState.setTape_tapes_ne _ _ (by decide)]
        change (inv i).tapes redT.tTransB _ = _
        rw [hinvEq, MState.setTape_tapes_ne _ _ (by decide)]
        change st1.tapes redT.tTransB _ = _
        dsimp only [st1]; rw [MState.setTape_tapes_ne _ _ (by decide)]
        have hidx : a.val * P.qBSize * P.qBSize + i * P.qBSize + j.val =
            (a.val * P.qBSize + i) * P.qBSize + j.val := by rw [Nat.add_mul]
        rw [hidx]; exact hTB a (Fin.mk i hi) j)
    refine Exists.intro _ (And.intro (EvalMProg.seq heNeg heRow) (And.intro ?_ (And.intro ?_ ?_)))
    . dsimp only [MState.setTape, MState.setHead]
      rw [ite_eq_right (show Not (redT.tQB = redOut) by decide),
          ite_eq_right (show Not (redT.tQB = redT.tTransB) by decide),
          ite_eq_right (show Not (redT.tQB = redOut) by decide)]; exact hhdi
    . rw [MState.setTape_tapes_ne _ _ (by decide), setHead_tapes, setHead_tapes,
          MState.setTape_tapes_ne _ _ (by decide), setHead_tapes]; exact htpi
    . have hinvN : inv (i + 1) =
          (((st1.setHead redT.tQB (i + 1)).setHead redT.tTransB
            (a.val * P.qBSize * P.qBSize + (i + 1) * P.qBSize)).setHead
            redOut (st1.heads redOut + (i + 1) * (2 + P.qBSize * 2))).setTape redOut
            (writeBitsAt h3 (st1.tapes redOut) (st1.heads redOut) (pref (i + 1) hi)) := by
        dsimp only [inv]; exact dite_eq_left_of_eq_true (eq_true hi)
      rw [hinvN, hinvEq]; dsimp only [MState.move, MState.setHead, MState.setTape, applyMove]
      congr 1
      . funext t'; by_cases hq : t' = redT.tQB
        . subst hq; simp only [ite_true, ite_eq_right (show Not (redT.tQB = redOut) by decide),
            ite_eq_right (show Not (redT.tQB = redT.tTransB) by decide)]
        . by_cases ho : t' = redOut
          . subst ho; simp only [ite_true, ite_eq_right hq, length_omegaBarBits]
            rw [Nat.add_mul, Nat.one_mul]; omega
          . by_cases htb : t' = redT.tTransB
            . subst htb; simp only [ite_true, ite_eq_right hq, ite_eq_right ho]
              rw [Nat.add_mul, Nat.one_mul, Nat.add_assoc]
            . simp only [ite_eq_right hq, ite_eq_right ho, ite_eq_right htb]
      . funext t'; by_cases ho : t' = redOut
        . subst ho; simp only [ite_true, length_omegaBarBits]
          have hStepPref : pref (i + 1) hi = pref i hle ++ rowBits (Fin.mk i hi) := rfl
          rw [hStepPref, writeBitsAt_append, hPrefLen i hle]
          dsimp only [rowBits]; rw [writeBitsAt_append, length_omegaBarBits]
        . simp only [ite_eq_right ho]
  rw [hinv0] at hfor
  have hrew := rewind_eval (t := redT.tTransB) (evalMProg_inSpace hfor).2
  have hend : ((inv P.qBSize).setHead redT.tQB 0).setHead redT.tTransB 0 =
      (st.setHead redOut (st.heads redOut + (row0Bits ++ encodeFinList P.qBSize rowBits).length)).setTape redOut
        (writeBitsAt h3 (st.tapes redOut) (st.heads redOut) (row0Bits ++ encodeFinList P.qBSize rowBits)) := by
    dsimp only [inv]; rw [dite_eq_left_of_eq_true (eq_true (Nat.le_refl P.qBSize))]
    have hpf : pref P.qBSize (Nat.le_refl P.qBSize) = encodeFinList P.qBSize rowBits := encodeFinPrefix_full P.qBSize _
    have hfl : (encodeFinList P.qBSize rowBits).length = P.qBSize * (2 + P.qBSize * 2) :=
      length_encodeFinList_const (2 + P.qBSize * 2) P.qBSize rowBits hRowBitsLen
    rw [hpf, List.length_append, hfl, hR0Len, writeBitsAt_append, hR0Len]
    dsimp only [st1, MState.setHead, MState.setTape]; rw [ite_eq_left rfl, ite_eq_left rfl, hR0Len]
    congr 1
    . funext t'; by_cases htb : t' = redT.tTransB
      . subst htb; rw [ite_eq_left rfl, ite_eq_right (by decide), hhTB]
      . by_cases hq : t' = redT.tQB
        . subst hq; rw [ite_eq_right htb, ite_eq_left rfl, ite_eq_right (by decide), hhQB]
        . by_cases ho : t' = redOut
          . subst ho; simp only [ite_true, ite_eq_right htb, ite_eq_right hq, Nat.add_assoc]
          . simp only [ite_eq_right htb, ite_eq_right hq, ite_eq_right ho]
    . funext t'; by_cases ho : t' = redOut
      . subst ho; simp only [ite_true]
      . simp only [ite_eq_right ho]
  rw [hend] at hrew
  exact EvalMProg.seq h01 (EvalMProg.seq hSeek (EvalMProg.seq hfor hrew))

private def emitBTrans {alpha : Nat} (hA : 5 <= alpha) : MProg 24 alpha :=
  .seq (writeBaseZero (by omega) redT.tQB redT.tQ2)
    (forIdx (by omega) redT.tSig redAIdx (.seq (emitBTransMatA hA) (forUnary redT.tQA (emitBTransMatA hA))))

private theorem emitBTrans_isDet {alpha : Nat} (hA : 5 <= alpha) : (emitBTrans hA).isDet = true := by
  dsimp only [emitBTrans, MProg.isDet]
  rw [writeBaseZero_isDet, forIdx_isDet _ (by
    dsimp only [MProg.isDet]; rw [emitBTransMatA_isDet, forUnary_isDet (emitBTransMatA_isDet hA)]; rfl)]; rfl

private theorem emitBTrans_eval {alpha S : Nat} (hA : 5 <= alpha) {P : MaxPlusPair} {st : MState 24 alpha}
    (hsp : st.InSpace S)
    (hhSig : st.heads redT.tSig = 0) (hhQA : st.heads redT.tQA = 0) (hhQB : st.heads redT.tQB = 0)
    (hhQ2 : st.heads redT.tQ2 = 0) (hhTB : st.heads redT.tTransB = 0)
    (hhZ : st.heads redZero = 0) (hhA : st.heads redAIdx = 0)
    (huSig : IsUnaryLen (st.tapes redT.tSig) P.sigmaSize)
    (huQA : IsUnaryLen (st.tapes redT.tQA) P.qASize)
    (huQB : IsUnaryLen (st.tapes redT.tQB) P.qBSize)
    (huZ : IsUnaryLen (st.tapes redZero) 0)
    (hTB : forall (a : Fin P.sigmaSize) (i j : Fin P.qBSize),
      st.tapes redT.tTransB ((a.val * P.qBSize + i.val) * P.qBSize + j.val) =
        omegaBarSym hA (NMax.bar (P.autB.trans a i j)))
    (hSigS : P.sigmaSize < S) (hQAS : P.qASize < S) (hQBS : P.qBSize < S)
    (hTBS : P.sigmaSize * (P.qBSize * P.qBSize) < S)
    (hOutBound : st.heads redOut +
      (encodeNMaxTrans (P.sigmaSize * (P.qASize + 1)) (P.qBSize + 1)
        (redB (qASize := P.qASize) P.autB).trans).length < S) :
    exists st' : MState 24 alpha,
      EvalMProg S (emitBTrans hA) st st' /\
      st'.heads redOut = st.heads redOut +
        (encodeNMaxTrans (P.sigmaSize * (P.qASize + 1)) (P.qBSize + 1)
          (redB (qASize := P.qASize) P.autB).trans).length /\
      st'.tapes redOut = writeBitsAt (by omega) (st.tapes redOut) (st.heads redOut)
        (encodeNMaxTrans (P.sigmaSize * (P.qASize + 1)) (P.qBSize + 1)
          (redB (qASize := P.qASize) P.autB).trans) /\
      (forall t : Fin 24, Not (t = redOut) -> st'.heads t = st.heads t) /\
      (forall t : Fin 24, t.val < 17 -> Not (t = redOut) -> Not (t = redT.tQ2) -> st'.tapes t = st.tapes t) := by
  have h3 : 3 <= alpha := by omega
  have hEnc : encodeNMaxTrans (P.sigmaSize * (P.qASize + 1)) (P.qBSize + 1)
      (redB (qASize := P.qASize) P.autB).trans =
      encodeFinList P.sigmaSize (fun a =>
        ((omegaBarBits .zero ++ encodeFinList P.qBSize (fun _ => omegaBarBits .negInf)) ++
          encodeFinList P.qBSize (fun i =>
            omegaBarBits .negInf ++ encodeFinList P.qBSize (fun j => omegaBarBits (NMax.bar (P.autB.trans a i j))))) ++
        encodeFinList P.qASize (fun _ =>
          (omegaBarBits .zero ++ encodeFinList P.qBSize (fun _ => omegaBarBits .negInf)) ++
            encodeFinList P.qBSize (fun i =>
              omegaBarBits .negInf ++
                encodeFinList P.qBSize (fun j => omegaBarBits (NMax.bar (P.autB.trans a i j)))))) := by
    dsimp only [encodeNMaxTrans]; rw [encodeFinList_mul]
    congr 1; funext a; dsimp only [encodeFinList]
    rw [redB_trans_mat_encode P.autB a 0]; congr 1; congr 1; funext u0
    exact redB_trans_mat_encode P.autB a u0.succ
  rw [hEnc] at hOutBound |-
  let matBits (a : Fin P.sigmaSize) : List Bool :=
    (omegaBarBits .zero ++ encodeFinList P.qBSize (fun _ => omegaBarBits .negInf)) ++
      encodeFinList P.qBSize (fun i =>
        omegaBarBits .negInf ++ encodeFinList P.qBSize (fun j => omegaBarBits (NMax.bar (P.autB.trans a i j))))
  have hMatLen : forall a : Fin P.sigmaSize, (matBits a).length = (P.qBSize + 1) * ((P.qBSize + 1) * 2) := fun a => by
    dsimp only [matBits]
    rw [List.length_append, List.length_append, length_omegaBarBits,
        length_encodeFinList_const 2 _ _ (fun _ => rfl),
        length_encodeFinList_const (2 + P.qBSize * 2) _ _ (fun i => by
          rw [List.length_append, length_omegaBarBits,
              length_encodeFinList_const 2 _ _ (fun _ => length_omegaBarBits _)])]
    have h1 : 2 + P.qBSize * 2 = (P.qBSize + 1) * 2 := by omega
    rw [h1, Nat.add_mul P.qBSize 1 ((P.qBSize + 1) * 2), Nat.one_mul]; exact Nat.add_comm _ _
  let aBits (a : Fin P.sigmaSize) : List Bool := matBits a ++ encodeFinList P.qASize (fun _ => matBits a)
  have hABitsLen : forall a : Fin P.sigmaSize,
      (aBits a).length = (P.qASize + 1) * ((P.qBSize + 1) * ((P.qBSize + 1) * 2)) := fun a => by
    dsimp only [aBits]
    rw [List.length_append, hMatLen a, length_encodeFinList_const _ _ _ (fun _ => hMatLen a),
        Nat.add_mul P.qASize 1, Nat.one_mul]
    exact Nat.add_comm _ _
  have hTotLen : (encodeFinList P.sigmaSize aBits).length =
      P.sigmaSize * ((P.qASize + 1) * ((P.qBSize + 1) * ((P.qBSize + 1) * 2))) :=
    length_encodeFinList_const _ _ aBits hABitsLen
  have hPrefLen : forall k (hk : k <= P.sigmaSize),
      (encodeFinPrefix P.sigmaSize aBits k hk).length =
        k * ((P.qASize + 1) * ((P.qBSize + 1) * ((P.qBSize + 1) * 2))) := by
    intro k; induction k with
    | zero => intro _; rw [Nat.zero_mul]; rfl
    | succ k ih =>
      intro hk; dsimp only [encodeFinPrefix]
      rw [List.length_append, ih (Nat.le_of_succ_le hk), hABitsLen, Nat.add_mul k 1, Nat.one_mul]
  have hCopy := writeBaseZero_eval h3 (tLen := redT.tQB) (tDst := redT.tQ2) (by decide) hsp hhQB hhQ2 hQBS huQB
  let st1 := st.setTape redT.tQ2 (fun i =>
    if i < P.qBSize then Fin.mk 1 (by omega) else if i = P.qBSize then Fin.mk 0 (by omega) else st.tapes redT.tQ2 i)
  have huQ2 : IsUnaryLen (st1.tapes redT.tQ2) P.qBSize := by
    dsimp only [st1, MState.setTape]; rw [ite_eq_left rfl]
    exact (isBaseNum_writeBaseZero h3 (Nat.le_refl 1) (st.tapes redT.tQ2)).1.toUnaryLen
  have hLoop : EmitsBelow h3 S 17
      (forIdx h3 redT.tSig redAIdx (.seq (emitBTransMatA hA) (forUnary redT.tQA (emitBTransMatA hA))))
      (encodeFinList P.sigmaSize aBits) st1 := by
    refine emitsBelow_forIdx h3 (tLim := redT.tSig) (tIdx := redAIdx) (f := aBits)
      (by decide) (by decide) (by decide) (evalMProg_inSpace hCopy).2 hhSig hhA hSigS
      (by dsimp only [st1, MState.setTape]; rw [ite_eq_right (by decide)]; exact huSig) ?_
    intro i hi s hspi _ _ hhAi huAi hhOi _ htpS hhdS
    have hmul : (i + 1) * ((P.qASize + 1) * ((P.qBSize + 1) * ((P.qBSize + 1) * 2))) <=
        P.sigmaSize * ((P.qASize + 1) * ((P.qBSize + 1) * ((P.qBSize + 1) * 2))) := Nat.mul_le_mul_right _ hi
    rw [Nat.add_mul, Nat.one_mul] at hmul
    have hBndA : s.heads redOut + (P.qASize + 1) * ((P.qBSize + 1) * ((P.qBSize + 1) * 2)) < S := by
      rw [hhOi, hPrefLen i (Nat.le_of_lt hi)]
      have : st1.heads redOut = st.heads redOut := rfl
      rw [this]; rw [hTotLen] at hOutBound; omega
    have hMat0 : EmitsBits h3 S redOut (emitBTransMatA hA) (matBits (Fin.mk i hi)) s := by
      refine emitBTransMatA_eval hA (Fin.mk i hi) hspi hhAi
        ((hhdS redT.tQB (by decide) (by decide)).trans hhQB)
        ((hhdS redT.tQ2 (by decide) (by decide)).trans hhQ2)
        ((hhdS redZero (by decide) (by decide)).trans hhZ)
        ((hhdS redT.tTransB (by decide) (by decide)).trans hhTB)
        huAi (by rw [htpS redT.tQB (by decide) (by decide)]; dsimp only [st1, MState.setTape]
                 rw [ite_eq_right (by decide)]; exact huQB)
        (by rw [htpS redT.tQ2 (by decide) (by decide)]; exact huQ2)
        (by rw [htpS redZero (by decide) (by decide)]; dsimp only [st1, MState.setTape]
            rw [ite_eq_right (by decide)]; exact huZ)
        (fun a' i' j' => by
          rw [htpS redT.tTransB (by decide) (by decide)]; dsimp only [st1, MState.setTape]
          rw [ite_eq_right (by decide)]; exact hTB a' i' j')
        hSigS hQBS hTBS ?_
      rw [Nat.add_mul, Nat.one_mul] at hBndA; omega
    refine emitsBelow_mono (by omega) (emitsBelow_of_emitsBits (emitsBits_seq hMat0 ?_))
    refine emitsBits_forUnary_const h3 (by decide) (evalMProg_inSpace hMat0).2
      (by dsimp only [MState.setTape, MState.setHead]
          rw [ite_eq_right (by decide)]; exact (hhdS redT.tQA (by decide) (by decide)).trans hhQA)
      hQAS (by rw [MState.setTape_tapes_ne _ _ (by decide), setHead_tapes, htpS redT.tQA (by decide) (by decide)]
               dsimp only [st1]; rw [MState.setTape_tapes_ne _ _ (by decide)]; exact huQA)
      (by dsimp only [MState.setTape, MState.setHead]; rw [ite_eq_left rfl, hMatLen (Fin.mk i hi)]
          rw [Nat.add_mul, Nat.one_mul] at hBndA; omega) ?_
    intro s' hs' hbd hhs' htps'
    refine emitBTransMatA_eval hA (Fin.mk i hi) hs'
      ((hhs' redAIdx (by decide) (by decide)).trans
        (by rw [setTape_heads, MState.setHead_heads_ne _ _ (by decide)]; exact hhAi))
      ((hhs' redT.tQB (by decide) (by decide)).trans
        (by rw [setTape_heads, MState.setHead_heads_ne _ _ (by decide)]
            exact (hhdS redT.tQB (by decide) (by decide)).trans hhQB))
      ((hhs' redT.tQ2 (by decide) (by decide)).trans
        (by rw [setTape_heads, MState.setHead_heads_ne _ _ (by decide)]
            exact (hhdS redT.tQ2 (by decide) (by decide)).trans hhQ2))
      ((hhs' redZero (by decide) (by decide)).trans
        (by rw [setTape_heads, MState.setHead_heads_ne _ _ (by decide)]
            exact (hhdS redZero (by decide) (by decide)).trans hhZ))
      ((hhs' redT.tTransB (by decide) (by decide)).trans
        (by rw [setTape_heads, MState.setHead_heads_ne _ _ (by decide)]
            exact (hhdS redT.tTransB (by decide) (by decide)).trans hhTB))
      (by rw [htps' redAIdx (by decide), MState.setTape_tapes_ne _ _ (by decide), setHead_tapes]; exact huAi)
      (by rw [htps' redT.tQB (by decide), MState.setTape_tapes_ne _ _ (by decide), setHead_tapes,
              htpS redT.tQB (by decide) (by decide)]
          dsimp only [st1]; rw [MState.setTape_tapes_ne _ _ (by decide)]; exact huQB)
      (by rw [htps' redT.tQ2 (by decide), MState.setTape_tapes_ne _ _ (by decide), setHead_tapes,
              htpS redT.tQ2 (by decide) (by decide)]; exact huQ2)
      (by rw [htps' redZero (by decide), MState.setTape_tapes_ne _ _ (by decide), setHead_tapes,
              htpS redZero (by decide) (by decide)]
          dsimp only [st1]; rw [MState.setTape_tapes_ne _ _ (by decide)]; exact huZ)
      (fun a' i' j' => by
        rw [htps' redT.tTransB (by decide), MState.setTape_tapes_ne _ _ (by decide), setHead_tapes,
            htpS redT.tTransB (by decide) (by decide)]
        dsimp only [st1]; rw [MState.setTape_tapes_ne _ _ (by decide)]; exact hTB a' i' j')
      hSigS hQBS hTBS (by rw [hMatLen (Fin.mk i hi)] at hbd; exact hbd)
  cases hLoop with | intro st' hst' =>
  refine Exists.intro st' (And.intro (EvalMProg.seq hCopy hst'.1) (And.intro hst'.2.1 (And.intro ?_ (And.intro ?_ ?_))))
  . rw [hst'.2.2.1]; dsimp only [st1, MState.setTape]; rw [ite_eq_right (by decide)]
  . intro t ho; exact hst'.2.2.2.head t ho
  . intro t ht ho hq2
    exact (hst'.2.2.2.1 t ht ho).2.trans (by dsimp only [st1, MState.setTape]; exact ite_eq_right hq2)

/-! ### `A'` Transitions and Full `emitDetTotalPairProg` Emitter -/

private def emitSparseRow {alpha : Nat} (hA : 5 <= alpha) : MProg 24 alpha :=
  have h3 : 3 <= alpha := by omega
  .seq (.seq (emitBar h3 redOut .negInf) (emitBar h3 redOut .negInf))
    (forIdx h3 redQ3 redSIdx
      (.seq (eqUnaryLen h3 redSIdx redUIdx redEq)
        (.cond redEq (fun b => decide (b = boolSym h3 true))
          (emitBarCell hA redAcc redOut) (emitBar h3 redOut .negInf))))

private theorem emitSparseRow_isDet {alpha : Nat} (hA : 5 <= alpha) : (emitSparseRow hA).isDet = true := by
  dsimp only [emitSparseRow, MProg.isDet]
  have hb : (MProg.seq (eqUnaryLen (by omega) redSIdx redUIdx redEq)
      (.cond redEq (fun b => decide (b = boolSym (by omega) true))
        (emitBarCell hA redAcc redOut) (emitBar (by omega) redOut .negInf))).isDet = true := by
    dsimp only [MProg.isDet]
    rw [eqUnaryLen_isDet, MProg.cond_isDet (emitBarCell_isDet hA _ _) (emitBar_isDet _ _ _)]; rfl
  rw [emitBar_isDet, forIdx_isDet _ hb]; rfl

private theorem emitSparseRow_eval {alpha S qA : Nat} (hA : 5 <= alpha) (u0 : Fin qA) (v : OmegaBar)
    {st : MState 24 alpha} (hsp : st.InSpace S)
    (hhQ3 : st.heads redQ3 = 0) (hhU : st.heads redUIdx = 0) (hhS : st.heads redSIdx = 0)
    (huQ3 : IsUnaryLen (st.tapes redQ3) qA) (huU : IsUnaryLen (st.tapes redUIdx) u0.val)
    (hAcc : st.read redAcc = omegaBarSym hA v)
    (hQAS : qA < S) (hOutBound : st.heads redOut + (qA + 2) * 2 < S) :
    EmitsBelow (by omega) S 21 (emitSparseRow hA)
      (omegaBarBits .negInf ++ omegaBarBits .negInf ++
        encodeFinList qA (fun s0 => if s0 = u0 then omegaBarBits v else omegaBarBits .negInf)) st := by
  have h3 : 3 <= alpha := by omega
  let rowF (s0 : Fin qA) : List Bool := if s0 = u0 then omegaBarBits v else omegaBarBits .negInf
  have hRowFLen : forall s0 : Fin qA, (rowF s0).length = 2 := fun s0 => by
    dsimp only [rowF]; by_cases h : s0 = u0
    . rw [ite_eq_left h, length_omegaBarBits]
    . rw [ite_eq_right h, length_omegaBarBits]
  have hPrefLen : forall k (hk : k <= qA), (encodeFinPrefix qA rowF k hk).length = k * 2 := by
    intro k; induction k with
    | zero => intro _; rw [Nat.zero_mul]; rfl
    | succ k ih =>
      intro hk; dsimp only [encodeFinPrefix]
      rw [List.length_append, ih (Nat.le_of_succ_le hk), hRowFLen, Nat.add_mul k 1, Nat.one_mul]
  have h0 := emitBar_eval (tOut := redOut) h3 .negInf hsp (by omega)
  have h1 := emitBar_eval (tOut := redOut) h3 .negInf (evalMProg_inSpace h0).2
    (by rw [setTape_heads, MState.setHead_heads_self, length_omegaBarBits]; omega)
  have h01 := emitsBelow_mono (by omega : 21 <= 24) (emitsBelow_of_emitsBits (emitsBits_seq h0 h1))
  refine emitsBelow_seq h01 (fun st1 hEv1 hhO1 _ hP1 => ?_)
  have hsp1 : st1.InSpace S := (evalMProg_inSpace hEv1).2
  have hhQ3_1 : st1.heads redQ3 = 0 := (hP1.head redQ3 (by decide)).trans hhQ3
  have hhS_1 : st1.heads redSIdx = 0 := (hP1.head redSIdx (by decide)).trans hhS
  have hhU_1 : st1.heads redUIdx = 0 := (hP1.head redUIdx (by decide)).trans hhU
  have huQ3_1 : IsUnaryLen (st1.tapes redQ3) qA := by rw [(hP1.1 redQ3 (by decide) (by decide)).2]; exact huQ3
  have huU_1 : IsUnaryLen (st1.tapes redUIdx) u0.val := by rw [(hP1.1 redUIdx (by decide) (by decide)).2]; exact huU
  have hAcc_1 : st1.read redAcc = omegaBarSym hA v := by
    dsimp only [MState.read]; rw [(hP1.1 redAcc (by decide) (by decide)).1, (hP1.1 redAcc (by decide) (by decide)).2]
    exact hAcc
  refine emitsBelow_forIdx h3 (tLim := redQ3) (tIdx := redSIdx) (f := rowF)
    (by decide) (by decide) (by decide) hsp1 hhQ3_1 hhS_1 hQAS huQ3_1 ?_
  intro i hi s hspi _ _ hhSi huSi hhOi _ htpS hhdS
  have hEq := eqUnaryLen_eval h3 (n1 := i) (n2 := u0.val) (t1 := redSIdx) (t2 := redUIdx) (tRes := redEq)
    (by decide) (by decide) (by decide) hspi hhSi
    ((hhdS redUIdx (by decide) (by decide)).trans hhU_1) (by omega) (by have := u0.isLt; omega) huSi
    (by rw [htpS redUIdx (by decide) (by decide)]; exact huU_1)
  let s1 := s.write redEq (boolSym h3 (decide (i = u0.val)))
  have hspS1 : s1.InSpace S := (evalMProg_inSpace hEq).2
  have hReadEq : s1.read redEq = boolSym h3 (decide (i = u0.val)) := read_write_self s redEq _
  have hhO_s1 : s1.heads redOut + 2 < S := by
    change s.heads redOut + 2 < S
    rw [hhOi, hhO1, List.length_append, length_omegaBarBits, hPrefLen i (Nat.le_of_lt hi)]
    omega
  have hEmit : EvalMProg S
      (.cond redEq (fun b => decide (b = boolSym h3 true)) (emitBarCell hA redAcc redOut) (emitBar h3 redOut .negInf))
      s1 ((s1.setHead redOut (s1.heads redOut + (rowF (Fin.mk i hi)).length)).setTape redOut
            (writeBitsAt h3 (s1.tapes redOut) (s1.heads redOut) (rowF (Fin.mk i hi)))) := by
    by_cases hiu : Fin.mk i hi = u0
    . have hvEq : i = u0.val := congrArg Fin.val hiu
      have hp : decide (s1.read redEq = boolSym h3 true) = true := by
        rw [hReadEq, decide_eq_true hvEq]; exact decide_eq_true rfl
      have hReadAcc : s1.read redAcc = omegaBarSym hA v := by
        rw [read_write_ne _ (by decide)]; dsimp only [MState.read]
        rw [hhdS redAcc (by decide) (by decide), htpS redAcc (by decide) (by decide)]; exact hAcc_1
      have hc := emitBarCell_eval hA (src := redAcc) (tOut := redOut) hspS1 hReadAcc hhO_s1
      have hrEq : rowF (Fin.mk i hi) = omegaBarBits v := ite_eq_left hiu
      rw [hrEq]; exact EvalMProg.condTrue hspS1 hp hc
    . have hvNe : Not (i = u0.val) := fun h => hiu (Fin.ext h)
      have hp : decide (s1.read redEq = boolSym h3 true) = false := by
        rw [hReadEq, decide_eq_false hvNe]; exact decide_eq_false (boolSym_false_ne_true_bp h3)
      have hc := emitBar_eval (tOut := redOut) h3 .negInf hspS1 hhO_s1
      have hrEq : rowF (Fin.mk i hi) = omegaBarBits .negInf := ite_eq_right hiu
      rw [hrEq]; exact EvalMProg.condFalse hspS1 hp hc
  refine Exists.intro _ (And.intro (EvalMProg.seq hEq hEmit) (And.intro ?_ (And.intro ?_ ?_)))
  . rw [setTape_heads, MState.setHead_heads_self]; rfl
  . rw [MState.setTape_tapes_self]; dsimp only [s1, MState.write]; rw [ite_eq_right (by decide)]
  . refine And.intro (fun t ht ho => And.intro ?_ ?_) (fun t _ ho => ?_)
    . rw [setTape_heads, MState.setHead_heads_ne _ _ ho]; rfl
    . rw [MState.setTape_tapes_ne _ _ ho, setHead_tapes]; dsimp only [s1, MState.write]
      exact ite_eq_right (fin_ne_of_lt_ge_bp ht (by decide))
    . rw [setTape_heads, MState.setHead_heads_ne _ _ ho]; rfl

private def computeRow0Val {alpha : Nat} (hA : 5 <= alpha) : MProg 24 alpha :=
  have h3 : 3 <= alpha := by omega
  .seq (.write redAcc (omegaBarSym hA .negInf))
    (forIdx h3 redT.tQ2 redPIdx
      (.seq (seek1D redPIdx redT.tInitA)
        (.seq (copyCell redT.tInitA redTmp)
          (.seq (rewind redT.tInitA)
            (.seq (seek3D redAIdx redQ3 redPIdx redQ4 redUIdx redT.tTransA)
              (.seq (combineCell redT.tTransA redTmp (omegaAddSym hA))
                (.seq (rewind redT.tTransA)
                  (combineCell redTmp redAcc (omegaMaxSym hA)))))))))

private theorem computeRow0Val_isDet {alpha : Nat} (hA : 5 <= alpha) : (computeRow0Val hA).isDet = true := by
  dsimp only [computeRow0Val, MProg.isDet]
  have hb : (MProg.seq (seek1D redPIdx redT.tInitA)
      (.seq (copyCell redT.tInitA redTmp)
        (.seq (rewind redT.tInitA)
          (.seq (seek3D redAIdx redQ3 redPIdx redQ4 redUIdx redT.tTransA)
            (.seq (combineCell redT.tTransA redTmp (omegaAddSym hA))
              (.seq (rewind redT.tTransA)
                (combineCell redTmp redAcc (omegaMaxSym hA)))))))).isDet = true := by
    dsimp only [MProg.isDet]
    rw [seek1D_isDet, copyCell_isDet, rewind_isDet, seek3D_isDet,
        combineCell_isDet, rewind_isDet, combineCell_isDet]; rfl
  rw [forIdx_isDet _ hb]; rfl

private theorem computeRow0Val_eval {alpha S : Nat} (hA : 5 <= alpha) {P : MaxPlusPair}
    (a : Fin P.sigmaSize) (u0 : Fin P.qASize) {st : MState 24 alpha} (hsp : st.InSpace S)
    (hhQ2 : st.heads redT.tQ2 = 0) (hhQ3 : st.heads redQ3 = 0) (hhQ4 : st.heads redQ4 = 0)
    (hhIA : st.heads redT.tInitA = 0) (hhTA : st.heads redT.tTransA = 0)
    (hhA : st.heads redAIdx = 0) (hhU : st.heads redUIdx = 0) (hhP : st.heads redPIdx = 0)
    (huQ2 : IsUnaryLen (st.tapes redT.tQ2) P.qASize)
    (huQ3 : IsUnaryLen (st.tapes redQ3) P.qASize)
    (huQ4 : IsUnaryLen (st.tapes redQ4) P.qASize)
    (huA : IsUnaryLen (st.tapes redAIdx) a.val) (huU : IsUnaryLen (st.tapes redUIdx) u0.val)
    (hIA : forall p0 : Fin P.qASize, st.tapes redT.tInitA p0.val = omegaBarSym hA (NMax.bar (P.autA.init p0)))
    (hTA : forall (a' : Fin P.sigmaSize) (p0 q0 : Fin P.qASize),
      st.tapes redT.tTransA ((a'.val * P.qASize + p0.val) * P.qASize + q0.val) =
        omegaBarSym hA (NMax.bar (P.autA.trans a' p0 q0)))
    (hSigS : P.sigmaSize < S) (hQAS : P.qASize < S) (hTAS : P.sigmaSize * (P.qASize * P.qASize) < S) :
    exists st' : MState 24 alpha,
      EvalMProg S (computeRow0Val hA) st st' /\
      st'.read redAcc = omegaBarSym hA (row0ValBar P.autA a u0) /\
      (forall t : Fin 24, t.val < 19 -> st'.tapes t = st.tapes t) /\
      (forall t : Fin 24, st'.heads t = st.heads t) := by
  have h3 : 3 <= alpha := by omega
  let fTerm (p0 : Fin P.qASize) : OmegaBar := OmegaBar.add (NMax.bar (P.autA.init p0)) (NMax.bar (P.autA.trans a p0 u0))
  let accAt (k : Nat) (hk : k <= P.qASize) : OmegaBar :=
    finFoldAux OmegaBar.negInf (fun p0 acc => OmegaBar.max acc (fTerm p0)) k hk
  have hw0 := EvalMProg.write (t := redAcc) (v := omegaBarSym hA .negInf) hsp
  let st0 := st.write redAcc (omegaBarSym hA .negInf)
  let R (k : Nat) (s : MState 24 alpha) : Prop :=
    exists hk : k <= P.qASize,
      s.read redAcc = omegaBarSym hA (accAt k hk) /\
      (forall t : Fin 24, t.val < 19 -> s.tapes t = st.tapes t) /\
      (forall t : Fin 24, Not (t = redT.tQ2) -> s.heads t = st.heads t)
  have hR0 : R 0 st0 := Exists.intro (Nat.zero_le P.qASize)
    (And.intro (read_write_self st redAcc _)
      (And.intro (fun t ht => by dsimp only [st0, MState.write]; exact ite_eq_right (fin_ne_of_lt_ge_bp ht (by decide)))
        (fun _ _ => rfl)))
  have hIndep : forall i s1 s2,
      (forall t, Not (t = redPIdx) -> s1.tapes t = s2.tapes t) ->
      (forall t, Not (t = redT.tQ2) -> s1.heads t = s2.heads t) -> R i s1 -> R i s2 := by
    intro i s1 s2 htp hhd hR1
    cases hR1 with | intro hk h1 =>
    refine Exists.intro hk (And.intro ?_
      (And.intro (fun t ht => (htp t (fin_ne_of_lt_ge_bp ht (by decide))).symm.trans (h1.2.1 t ht))
        (fun t hq => (hhd t hq).symm.trans (h1.2.2 t hq))))
    dsimp only [MState.read]; rw [<- hhd redAcc (by decide), <- htp redAcc (by decide)]; exact h1.1
  cases forIdx_eval h3 (tLim := redT.tQ2) (tIdx := redPIdx) (R := R) (by decide)
      (evalMProg_inSpace hw0).2 hhQ2 hhP hQAS
      (by dsimp only [st0, MState.write]; rw [ite_eq_right (by decide)]; exact huQ2) hR0 hIndep
      (fun i s hi hspi hhQ2i htpQ2i hhPi huPi hRi => by
        cases hRi with | intro hle hR =>
        have hhIA_s : s.heads redT.tInitA = 0 := (hR.2.2 redT.tInitA (by decide)).trans hhIA
        have hhTA_s : s.heads redT.tTransA = 0 := (hR.2.2 redT.tTransA (by decide)).trans hhTA
        have hS1 := seek1D_eval (S := S) (n := i) (tIdx := redPIdx) (tDst := redT.tInitA) (by decide) hspi hhPi
          (by omega) huPi (by rw [hhIA_s]; omega)
        have hC1 := copyCell_eval (src := redT.tInitA) (dst := redTmp) (evalMProg_inSpace hS1).2
        have hRw1 := rewind_eval (t := redT.tInitA) (evalMProg_inSpace hC1).2
        let s1 := ((s.setHead redT.tInitA (s.heads redT.tInitA + i)).write redTmp
          ((s.setHead redT.tInitA (s.heads redT.tInitA + i)).read redT.tInitA)).setHead redT.tInitA 0
        have hReadTmp1 : s1.read redTmp = omegaBarSym hA (NMax.bar (P.autA.init (Fin.mk i hi))) := by
          have hSetRd0 : forall (u : MState 24 alpha),
              (u.setHead redT.tInitA 0).read redTmp = u.read redTmp := fun u => by
            dsimp only [MState.read, MState.setHead]; rw [ite_eq_right (by decide)]
          dsimp only [s1]; rw [hSetRd0, read_write_self]
          dsimp only [MState.read]; rw [MState.setHead_heads_self, setHead_tapes, hhIA_s, Nat.zero_add,
              hR.2.1 redT.tInitA (by decide)]
          exact hIA (Fin.mk i hi)
        have hS1Eq : forall t : Fin 24, t.val < 20 -> s1.tapes t = s.tapes t := fun t ht => by
          dsimp only [s1]; rw [setHead_tapes]; dsimp only [MState.write]
          rw [ite_eq_right (fin_ne_of_lt_ge_bp ht (by decide)), setHead_tapes]
        have hS1Hd : forall t : Fin 24, s1.heads t = s.heads t := fun t => by
          dsimp only [s1, MState.setHead, MState.write]
          by_cases hti : t = redT.tInitA
          . subst hti; rw [ite_eq_left rfl, hhIA_s]
          . rw [ite_eq_right hti, ite_eq_right hti]
        have hIdxLt : (a.val * P.qASize + i) * P.qASize + u0.val < S := by
          have h1 : a.val * P.qASize + i + 1 <= P.sigmaSize * P.qASize := by
            have ha1 : (a.val + 1) * P.qASize <= P.sigmaSize * P.qASize := Nat.mul_le_mul_right _ a.isLt
            rw [Nat.add_mul, Nat.one_mul] at ha1; omega
          have h2 : (a.val * P.qASize + i + 1) * P.qASize <= P.sigmaSize * (P.qASize * P.qASize) := by
            rw [<- Nat.mul_assoc]; exact Nat.mul_le_mul_right _ h1
          rw [Nat.add_mul, Nat.one_mul] at h2; have := u0.isLt; omega
        have hS3 := seek3D_eval (S := S) (a := a.val) (bStride := P.qASize) (b := i) (cStride := P.qASize) (c := u0.val)
          (tA := redAIdx) (tBStride := redQ3) (tB := redPIdx) (tCStride := redQ4) (tC := redUIdx) (tDst := redT.tTransA)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (evalMProg_inSpace hRw1).2
          ((hS1Hd redAIdx).trans ((hR.2.2 redAIdx (by decide)).trans hhA))
          ((hS1Hd redQ3).trans ((hR.2.2 redQ3 (by decide)).trans hhQ3))
          ((hS1Hd redPIdx).trans hhPi)
          ((hS1Hd redQ4).trans ((hR.2.2 redQ4 (by decide)).trans hhQ4))
          ((hS1Hd redUIdx).trans ((hR.2.2 redUIdx (by decide)).trans hhU))
          (by have := a.isLt; omega) hQAS (by omega) hQAS (by have := u0.isLt; omega)
          (by rw [hS1Eq redAIdx (by decide), hR.2.1 redAIdx (by decide)]; exact huA)
          (by rw [hS1Eq redQ3 (by decide), hR.2.1 redQ3 (by decide)]; exact huQ3)
          (by rw [hS1Eq redPIdx (by decide)]; exact huPi)
          (by rw [hS1Eq redQ4 (by decide), hR.2.1 redQ4 (by decide)]; exact huQ4)
          (by rw [hS1Eq redUIdx (by decide), hR.2.1 redUIdx (by decide)]; exact huU)
          (by rw [hS1Hd redT.tTransA, hhTA_s, Nat.zero_add]; exact hIdxLt)
        have hC2 := combineCell_eval (src := redT.tTransA) (dst := redTmp) (f := omegaAddSym hA)
          (evalMProg_inSpace hS3).2
        have hRw2 := rewind_eval (t := redT.tTransA) (evalMProg_inSpace hC2).2
        have hC3 := combineCell_eval (src := redTmp) (dst := redAcc) (f := omegaMaxSym hA) (evalMProg_inSpace hRw2).2
        let offA := s1.heads redT.tTransA + ((a.val * P.qASize + i) * P.qASize + u0.val)
        have hReadTA : (s1.setHead redT.tTransA offA).read redT.tTransA =
            omegaBarSym hA (NMax.bar (P.autA.trans a (Fin.mk i hi) u0)) := by
          dsimp only [MState.read, offA]
          rw [MState.setHead_heads_self, setHead_tapes, hS1Hd redT.tTransA, hhTA_s, Nat.zero_add,
              hS1Eq redT.tTransA (by decide), hR.2.1 redT.tTransA (by decide)]
          exact hTA a (Fin.mk i hi) u0
        have hReadTmp2 : (((s1.setHead redT.tTransA offA).write redTmp
            (omegaAddSym hA ((s1.setHead redT.tTransA offA).read redT.tTransA)
              ((s1.setHead redT.tTransA offA).read redTmp))).setHead redT.tTransA 0).read redTmp =
            omegaBarSym hA (fTerm (Fin.mk i hi)) := by
          have hSetRd : forall (u : MState 24 alpha),
              (u.setHead redT.tTransA 0).read redTmp = u.read redTmp := fun u => by
            dsimp only [MState.read, MState.setHead]; rw [ite_eq_right (by decide)]
          have hSetRd1 : (s1.setHead redT.tTransA offA).read redTmp = s1.read redTmp := by
            dsimp only [MState.read, MState.setHead]; rw [ite_eq_right (by decide)]
          rw [hSetRd, read_write_self, hReadTA, hSetRd1, hReadTmp1, omegaAddSym_bar]
          dsimp only [fTerm]; congr 1
          cases NMax.bar (P.autA.init (Fin.mk i hi)) <;> cases NMax.bar (P.autA.trans a (Fin.mk i hi) u0) <;> rfl
        have hReadAccPrev : (((s1.setHead redT.tTransA offA).write redTmp
            (omegaAddSym hA ((s1.setHead redT.tTransA offA).read redT.tTransA)
              ((s1.setHead redT.tTransA offA).read redTmp))).setHead redT.tTransA 0).read redAcc =
            omegaBarSym hA (accAt i hle) := by
          have h1' : forall (u : MState 24 alpha), (u.setHead redT.tTransA 0).read redAcc = u.read redAcc := fun u => by
            dsimp only [MState.read, MState.setHead]; rw [ite_eq_right (by decide)]
          rw [h1', read_write_ne _ (by decide)]
          dsimp only [MState.read, MState.setHead]; rw [ite_eq_right (by decide)]
          dsimp only [s1, MState.read, MState.setHead, MState.write]
          rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide)]; exact hR.1
        refine Exists.intro _ (And.intro
          (EvalMProg.seq hS1 (EvalMProg.seq hC1 (EvalMProg.seq hRw1
            (EvalMProg.seq hS3 (EvalMProg.seq hC2 (EvalMProg.seq hRw2 hC3))))))
          (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ ?_)))))
        . refine Exists.intro hi (And.intro ?_ (And.intro ?_ ?_))
          . rw [read_write_self, hReadTmp2, hReadAccPrev, omegaMaxSym_bar]
            dsimp only [accAt, finFoldAux]; congr 1; exact omegaBar_max_comm _ _
          . intro t ht; dsimp only [MState.write]
            rw [ite_eq_right (fin_ne_of_lt_ge_bp ht (by decide)), setHead_tapes]
            dsimp only [MState.write]; rw [ite_eq_right (fin_ne_of_lt_ge_bp ht (by decide)), setHead_tapes]
            exact (hS1Eq t (by omega)).trans (hR.2.1 t ht)
          . intro t hq
            have hwH : forall (u : MState 24 alpha) (tk : Fin 24) (v : Fin alpha), (u.write tk v).heads t = u.heads t :=
              fun _ _ _ => rfl
            rw [hwH]
            by_cases htt : t = redT.tTransA
            . subst htt; rw [MState.setHead_heads_self]; exact hhTA.symm
            . rw [MState.setHead_heads_ne _ _ htt, hwH, MState.setHead_heads_ne _ _ htt, hS1Hd t]; exact hR.2.2 t hq
        . have hwH : forall (u : MState 24 alpha) (tk : Fin 24) (v : Fin alpha),
              (u.write tk v).heads redT.tQ2 = u.heads redT.tQ2 := fun _ _ _ => rfl
          rw [hwH, MState.setHead_heads_ne _ _ (by decide), hwH, MState.setHead_heads_ne _ _ (by decide),
              hS1Hd redT.tQ2]; exact hhQ2i
        . dsimp only [MState.write]; rw [ite_eq_right (by decide), setHead_tapes]
          dsimp only [MState.write]; rw [ite_eq_right (by decide), setHead_tapes]
          exact (hS1Eq redT.tQ2 (by decide)).trans htpQ2i
        . have hwH : forall (u : MState 24 alpha) (tk : Fin 24) (v : Fin alpha),
              (u.write tk v).heads redPIdx = u.heads redPIdx := fun _ _ _ => rfl
          rw [hwH, MState.setHead_heads_ne _ _ (by decide), hwH, MState.setHead_heads_ne _ _ (by decide),
              hS1Hd redPIdx]; exact hhPi
        . dsimp only [MState.write]; rw [ite_eq_right (by decide), setHead_tapes]
          dsimp only [MState.write]; rw [ite_eq_right (by decide), setHead_tapes]
          exact hS1Eq redPIdx (by decide)) with | intro stEnd hEnd =>
  cases hEnd.2.1 with | intro _ hRE =>
  refine Exists.intro stEnd (And.intro (EvalMProg.seq hw0 hEnd.1) (And.intro hRE.1 (And.intro hRE.2.1 ?_)))
  intro t; by_cases hq : t = redT.tQ2
  . subst hq; exact hEnd.2.2.1.trans hhQ2.symm
  . exact hRE.2.2 t hq

private def emitATransMatZero {alpha : Nat} (h3 : 3 <= alpha) : MProg 24 alpha :=
  let row01 := .seq (.seq (emitBar h3 redOut .negInf) (emitBar h3 redOut .zero))
                    (forUnary redT.tQA (emitBar h3 redOut .negInf))
  let rowZero := .seq (.seq (emitBar h3 redOut .negInf) (emitBar h3 redOut .negInf))
                      (forUnary redT.tQ2 (emitBar h3 redOut .negInf))
  .seq (.seq row01 row01) (forUnary redT.tQA rowZero)

private theorem emitATransMatZero_isDet {alpha : Nat} (h3 : 3 <= alpha) :
    (emitATransMatZero h3).isDet = true := by
  dsimp only [emitATransMatZero, MProg.isDet]
  rw [emitBar_isDet, emitBar_isDet, forUnary_isDet (emitBar_isDet h3 _ _),
      forUnary_isDet (by dsimp only [MProg.isDet]; rw [emitBar_isDet, forUnary_isDet (emitBar_isDet h3 _ _)]; rfl)]; rfl

private theorem emitATransMatZero_eval {alpha S : Nat} (h3 : 3 <= alpha) {P : MaxPlusPair}
    (a : Fin P.sigmaSize) {st : MState 24 alpha} (hsp : st.InSpace S)
    (hhQA : st.heads redT.tQA = 0) (hhQ2 : st.heads redT.tQ2 = 0)
    (huQA : IsUnaryLen (st.tapes redT.tQA) P.qASize)
    (huQ2 : IsUnaryLen (st.tapes redT.tQ2) P.qASize)
    (hQAS : P.qASize < S)
    (hOutBound : st.heads redOut + (P.qASize + 2) * ((P.qASize + 2) * 2) < S) :
    EmitsBits h3 S redOut (emitATransMatZero h3)
      (encodeNMaxMat (P.qASize + 2) (P.qASize + 2)
        ((redA P.autA).trans (packPair a (Fin.mk 0 (Nat.succ_pos P.qASize))))) st := by
  rw [redA_trans_zero_encode]
  let row01Bits := omegaBarBits .negInf ++ omegaBarBits .zero ++
    encodeFinList P.qASize (fun _ => omegaBarBits .negInf)
  let rowZBits := omegaBarBits .negInf ++ omegaBarBits .negInf ++
    encodeFinList P.qASize (fun _ => omegaBarBits .negInf)
  have hL01 : row01Bits.length = (P.qASize + 2) * 2 := by
    dsimp only [row01Bits]
    rw [List.length_append, List.length_append, length_omegaBarBits, length_omegaBarBits,
        length_encodeFinList_const 2 _ _ (fun _ => rfl)]; omega
  have hLZ : rowZBits.length = (P.qASize + 2) * 2 := by
    dsimp only [rowZBits]
    rw [List.length_append, List.length_append, length_omegaBarBits,
        length_encodeFinList_const 2 _ _ (fun _ => rfl)]; omega
  have hMatSz : (P.qASize + 2) * ((P.qASize + 2) * 2) =
      (P.qASize + 2) * 2 + (P.qASize + 2) * 2 + P.qASize * ((P.qASize + 2) * 2) := by
    rw [Nat.add_mul P.qASize 2]; omega
  have hEmitRow01 : forall (s : MState 24 alpha), s.InSpace S -> s.heads redT.tQA = 0 ->
      IsUnaryLen (s.tapes redT.tQA) P.qASize -> s.heads redOut + (P.qASize + 2) * 2 < S ->
      EmitsBits h3 S redOut (.seq (.seq (emitBar h3 redOut .negInf) (emitBar h3 redOut .zero))
        (forUnary redT.tQA (emitBar h3 redOut .negInf))) row01Bits s := by
    intro s hs hhQ huQ hbd
    have e1 := emitBar_eval (tOut := redOut) h3 .negInf hs (by omega)
    have e2 := emitBar_eval (tOut := redOut) h3 .zero (evalMProg_inSpace e1).2
      (by rw [setTape_heads, MState.setHead_heads_self, length_omegaBarBits]; omega)
    have e12 := emitsBits_seq e1 e2
    refine emitsBits_seq e12 (emitsBits_forUnary_const h3 (by decide) (evalMProg_inSpace e12).2
      (by rw [setTape_heads, MState.setHead_heads_ne _ _ (by decide)]; exact hhQ) hQAS
      (by rw [MState.setTape_tapes_ne _ _ (by decide), setHead_tapes]; exact huQ)
      (by rw [setTape_heads, MState.setHead_heads_self, List.length_append, length_omegaBarBits,
              length_omegaBarBits]; omega)
      (fun s' hs' hbd' _ _ =>
      emitBar_eval (tOut := redOut) h3 .negInf hs' (by rw [length_omegaBarBits] at hbd'; exact hbd')))
  have r1 := hEmitRow01 st hsp hhQA huQA (by omega)
  have r2 := hEmitRow01 _ (evalMProg_inSpace r1).2
    (by rw [setTape_heads, MState.setHead_heads_ne _ _ (by decide)]; exact hhQA)
    (by rw [MState.setTape_tapes_ne _ _ (by decide), setHead_tapes]; exact huQA)
    (by rw [setTape_heads, MState.setHead_heads_self, hL01]; omega)
  have r12 := emitsBits_seq r1 r2
  refine emitsBits_seq r12 (emitsBits_forUnary_const h3 (by decide) (evalMProg_inSpace r12).2
    (by rw [setTape_heads, MState.setHead_heads_ne _ _ (by decide)]; exact hhQA) hQAS
    (by rw [MState.setTape_tapes_ne _ _ (by decide), setHead_tapes]; exact huQA)
    (by rw [setTape_heads, MState.setHead_heads_self, List.length_append, hL01, hLZ]; omega) ?_)
  intro s hs hbd hhs htps
  rw [hLZ] at hbd
  have e1 := emitBar_eval (tOut := redOut) h3 .negInf hs (by omega)
  have e2 := emitBar_eval (tOut := redOut) h3 .negInf (evalMProg_inSpace e1).2
    (by rw [setTape_heads, MState.setHead_heads_self, length_omegaBarBits]; omega)
  have e12 := emitsBits_seq e1 e2
  refine emitsBits_seq e12 (emitsBits_forUnary_const h3 (by decide) (evalMProg_inSpace e12).2
    (by rw [setTape_heads, MState.setHead_heads_ne _ _ (by decide)]
        exact (hhs redT.tQ2 (by decide) (by decide)).trans
          (by rw [setTape_heads, MState.setHead_heads_ne _ _ (by decide)]; exact hhQ2)) hQAS
    (by rw [MState.setTape_tapes_ne _ _ (by decide), setHead_tapes, htps redT.tQ2 (by decide),
            MState.setTape_tapes_ne _ _ (by decide), setHead_tapes]; exact huQ2)
    (by rw [setTape_heads, MState.setHead_heads_self, List.length_append, length_omegaBarBits]; omega)
    (fun s' hs' hbd' _ _ =>
      emitBar_eval (tOut := redOut) h3 .negInf hs' (by rw [length_omegaBarBits] at hbd'; exact hbd')))

private def emitATransRow2Plus {alpha : Nat} (hA : 5 <= alpha) : MProg 24 alpha :=
  .seq (seek3D redAIdx redQ3 redPIdx redQ4 redUIdx redT.tTransA)
    (.seq (copyCell redT.tTransA redAcc)
      (.seq (rewind redT.tTransA) (emitSparseRow hA)))

private theorem emitATransRow2Plus_isDet {alpha : Nat} (hA : 5 <= alpha) :
    (emitATransRow2Plus hA).isDet = true := by
  dsimp only [emitATransRow2Plus, MProg.isDet]
  rw [seek3D_isDet, copyCell_isDet, rewind_isDet, emitSparseRow_isDet]; rfl

private theorem emitATransRow2Plus_eval {alpha S : Nat} (hA : 5 <= alpha) {P : MaxPlusPair}
    (a : Fin P.sigmaSize) (u0 r0 : Fin P.qASize) {st : MState 24 alpha} (hsp : st.InSpace S)
    (hhQ3 : st.heads redQ3 = 0) (hhQ4 : st.heads redQ4 = 0) (hhTA : st.heads redT.tTransA = 0)
    (hhA : st.heads redAIdx = 0) (hhU : st.heads redUIdx = 0) (hhP : st.heads redPIdx = 0)
    (hhS : st.heads redSIdx = 0)
    (huQ3 : IsUnaryLen (st.tapes redQ3) P.qASize) (huQ4 : IsUnaryLen (st.tapes redQ4) P.qASize)
    (huA : IsUnaryLen (st.tapes redAIdx) a.val) (huU : IsUnaryLen (st.tapes redUIdx) u0.val)
    (huP : IsUnaryLen (st.tapes redPIdx) r0.val)
    (hTA : forall (a' : Fin P.sigmaSize) (p0 q0 : Fin P.qASize),
      st.tapes redT.tTransA ((a'.val * P.qASize + p0.val) * P.qASize + q0.val) =
        omegaBarSym hA (NMax.bar (P.autA.trans a' p0 q0)))
    (hSigS : P.sigmaSize < S) (hQAS : P.qASize < S) (hTAS : P.sigmaSize * (P.qASize * P.qASize) < S)
    (hOutBound : st.heads redOut + (P.qASize + 2) * 2 < S) :
    EmitsBelow (by omega) S 20 (emitATransRow2Plus hA)
      (omegaBarBits .negInf ++ omegaBarBits .negInf ++
        encodeFinList P.qASize (fun s0 =>
          if s0 = u0 then omegaBarBits (NMax.bar (P.autA.trans a r0 u0)) else omegaBarBits .negInf)) st := by
  have h3 : 3 <= alpha := by omega
  have hIdxLt : (a.val * P.qASize + r0.val) * P.qASize + u0.val < S := by
    have h1 : a.val * P.qASize + r0.val + 1 <= P.sigmaSize * P.qASize := by
      have ha1 : (a.val + 1) * P.qASize <= P.sigmaSize * P.qASize := Nat.mul_le_mul_right _ a.isLt
      rw [Nat.add_mul, Nat.one_mul] at ha1; have := r0.isLt; omega
    have h2 : (a.val * P.qASize + r0.val + 1) * P.qASize <= P.sigmaSize * (P.qASize * P.qASize) := by
      rw [<- Nat.mul_assoc]; exact Nat.mul_le_mul_right _ h1
    rw [Nat.add_mul, Nat.one_mul] at h2; have := u0.isLt; omega
  have hS3 := seek3D_eval (S := S) (a := a.val) (bStride := P.qASize) (b := r0.val) (cStride := P.qASize) (c := u0.val)
    (tA := redAIdx) (tBStride := redQ3) (tB := redPIdx) (tCStride := redQ4) (tC := redUIdx) (tDst := redT.tTransA)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    hsp hhA hhQ3 hhP hhQ4 hhU (by have := a.isLt; omega) hQAS (by have := r0.isLt; omega) hQAS
    (by have := u0.isLt; omega) huA huQ3 huP huQ4 huU (by rw [hhTA, Nat.zero_add]; exact hIdxLt)
  have hC := copyCell_eval (src := redT.tTransA) (dst := redAcc) (evalMProg_inSpace hS3).2
  have hRw := rewind_eval (t := redT.tTransA) (evalMProg_inSpace hC).2
  let s1 := ((st.setHead redT.tTransA (st.heads redT.tTransA + ((a.val * P.qASize + r0.val) * P.qASize + u0.val))).write
    redAcc ((st.setHead redT.tTransA
      (st.heads redT.tTransA + ((a.val * P.qASize + r0.val) * P.qASize + u0.val))).read redT.tTransA)).setHead
    redT.tTransA 0
  have hS1Hd : forall t : Fin 24, s1.heads t = st.heads t := fun t => by
    dsimp only [s1, MState.setHead, MState.write]
    by_cases ht : t = redT.tTransA
    . subst ht; rw [ite_eq_left rfl, hhTA]
    . rw [ite_eq_right ht, ite_eq_right ht]
  have hS1Tp : forall t : Fin 24, t.val < 20 -> s1.tapes t = st.tapes t := fun t ht => by
    dsimp only [s1]; rw [setHead_tapes]; dsimp only [MState.write]
    rw [ite_eq_right (fin_ne_of_lt_ge_bp ht (by decide)), setHead_tapes]
  have hReadAcc : s1.read redAcc = omegaBarSym hA (NMax.bar (P.autA.trans a r0 u0)) := by
    have h1' : forall (u : MState 24 alpha), (u.setHead redT.tTransA 0).read redAcc = u.read redAcc := fun u => by
      dsimp only [MState.read, MState.setHead]; rw [ite_eq_right (by decide)]
    dsimp only [s1]; rw [h1', read_write_self]; dsimp only [MState.read]
    rw [MState.setHead_heads_self, setHead_tapes, hhTA, Nat.zero_add]; exact hTA a r0 u0
  cases emitSparseRow_eval hA u0 (NMax.bar (P.autA.trans a r0 u0)) (evalMProg_inSpace hRw).2
    ((hS1Hd redQ3).trans hhQ3) ((hS1Hd redUIdx).trans hhU) ((hS1Hd redSIdx).trans hhS)
    (by rw [hS1Tp redQ3 (by decide)]; exact huQ3) (by rw [hS1Tp redUIdx (by decide)]; exact huU)
    hReadAcc hQAS (by rw [hS1Hd redOut]; exact hOutBound) with | intro st' hst' =>
  refine Exists.intro st' (And.intro (EvalMProg.seq hS3 (EvalMProg.seq hC (EvalMProg.seq hRw hst'.1)))
    (And.intro (by rw [hst'.2.1, hS1Hd redOut])
      (And.intro (by rw [hst'.2.2.1, hS1Hd redOut, hS1Tp redOut (by decide)]) ?_)))
  refine And.intro (fun t ht ho => And.intro ((hst'.2.2.2.head t ho).trans (hS1Hd t))
    ((hst'.2.2.2.1 t (by omega) ho).2.trans (hS1Tp t ht)))
    (fun t _ ho => (hst'.2.2.2.head t ho).trans (hS1Hd t))

private def emitATransMatSucc {alpha : Nat} (hA : 5 <= alpha) : MProg 24 alpha :=
  have h3 : 3 <= alpha := by omega
  .seq (.seq (.seq (computeRow0Val hA) (emitSparseRow hA))
             (.seq (.seq (emitBar h3 redOut .negInf) (emitBar h3 redOut .negInf))
                   (forUnary redT.tQ2 (emitBar h3 redOut .negInf))))
    (forIdx h3 redT.tQ2 redPIdx (emitATransRow2Plus hA))

private theorem emitATransMatSucc_isDet {alpha : Nat} (hA : 5 <= alpha) :
    (emitATransMatSucc hA).isDet = true := by
  dsimp only [emitATransMatSucc, MProg.isDet]
  rw [computeRow0Val_isDet, emitSparseRow_isDet, emitBar_isDet, forUnary_isDet (emitBar_isDet _ _ _),
      forIdx_isDet _ (emitATransRow2Plus_isDet hA)]; rfl

private theorem emitATransMatSucc_eval {alpha S : Nat} (hA : 5 <= alpha) {P : MaxPlusPair}
    (a : Fin P.sigmaSize) (u0 : Fin P.qASize) {st : MState 24 alpha} (hsp : st.InSpace S)
    (hhQ2 : st.heads redT.tQ2 = 0) (hhQ3 : st.heads redQ3 = 0) (hhQ4 : st.heads redQ4 = 0)
    (hhIA : st.heads redT.tInitA = 0) (hhTA : st.heads redT.tTransA = 0)
    (hhA : st.heads redAIdx = 0) (hhU : st.heads redUIdx = 0) (hhP : st.heads redPIdx = 0)
    (hhS : st.heads redSIdx = 0)
    (huQ2 : IsUnaryLen (st.tapes redT.tQ2) P.qASize)
    (huQ3 : IsUnaryLen (st.tapes redQ3) P.qASize)
    (huQ4 : IsUnaryLen (st.tapes redQ4) P.qASize)
    (huA : IsUnaryLen (st.tapes redAIdx) a.val) (huU : IsUnaryLen (st.tapes redUIdx) u0.val)
    (hIA : forall p0 : Fin P.qASize, st.tapes redT.tInitA p0.val = omegaBarSym hA (NMax.bar (P.autA.init p0)))
    (hTA : forall (a' : Fin P.sigmaSize) (p0 q0 : Fin P.qASize),
      st.tapes redT.tTransA ((a'.val * P.qASize + p0.val) * P.qASize + q0.val) =
        omegaBarSym hA (NMax.bar (P.autA.trans a' p0 q0)))
    (hSigS : P.sigmaSize < S) (hQAS : P.qASize < S) (hTAS : P.sigmaSize * (P.qASize * P.qASize) < S)
    (hOutBound : st.heads redOut + (P.qASize + 2) * ((P.qASize + 2) * 2) < S) :
    EmitsBelow (by omega) S 19 (emitATransMatSucc hA)
      (encodeNMaxMat (P.qASize + 2) (P.qASize + 2) ((redA P.autA).trans (packPair a u0.succ))) st := by
  have h3 : 3 <= alpha := by omega
  rw [redA_trans_succ_encode]
  let r0Bits := omegaBarBits .negInf ++ omegaBarBits .negInf ++
    encodeFinList P.qASize (fun s0 => if s0 = u0 then omegaBarBits (row0ValBar P.autA a u0) else omegaBarBits .negInf)
  let r1Bits := omegaBarBits .negInf ++ omegaBarBits .negInf ++
    encodeFinList P.qASize (fun _ => omegaBarBits .negInf)
  let r2Bits (r0 : Fin P.qASize) : List Bool :=
    omegaBarBits .negInf ++ omegaBarBits .negInf ++
      encodeFinList P.qASize (fun s0 =>
        if s0 = u0 then omegaBarBits (NMax.bar (P.autA.trans a r0 u0)) else omegaBarBits .negInf)
  have hLR0 : r0Bits.length = (P.qASize + 2) * 2 := by
    dsimp only [r0Bits]
    rw [List.length_append, List.length_append, length_omegaBarBits,
        length_encodeFinList_const 2 _ _ (fun s0 => by
          by_cases h : s0 = u0
          . rw [ite_eq_left h]; exact length_omegaBarBits _
          . rw [ite_eq_right h]; exact length_omegaBarBits _)]
    omega
  have hLR1 : r1Bits.length = (P.qASize + 2) * 2 := by
    dsimp only [r1Bits]
    rw [List.length_append, List.length_append, length_omegaBarBits,
        length_encodeFinList_const 2 _ _ (fun _ => rfl)]; omega
  have hLR2 : forall r0 : Fin P.qASize, (r2Bits r0).length = (P.qASize + 2) * 2 := fun r0 => by
    dsimp only [r2Bits]
    rw [List.length_append, List.length_append, length_omegaBarBits,
        length_encodeFinList_const 2 _ _ (fun s0 => by
          by_cases h : s0 = u0
          . rw [ite_eq_left h]; exact length_omegaBarBits _
          . rw [ite_eq_right h]; exact length_omegaBarBits _)]
    omega
  have hMatSz : (P.qASize + 2) * ((P.qASize + 2) * 2) =
      (P.qASize + 2) * 2 + (P.qASize + 2) * 2 + P.qASize * ((P.qASize + 2) * 2) := by
    rw [Nat.add_mul P.qASize 2]; omega
  have hPref2Len : forall k (hk : k <= P.qASize),
      (encodeFinPrefix P.qASize r2Bits k hk).length = k * ((P.qASize + 2) * 2) := by
    intro k; induction k with
    | zero => intro _; rw [Nat.zero_mul]; rfl
    | succ k ih =>
      intro hk; dsimp only [encodeFinPrefix]
      rw [List.length_append, ih (Nat.le_of_succ_le hk), hLR2, Nat.add_mul k 1, Nat.one_mul]
  have hRow0 : EmitsBelow h3 S 19 (.seq (computeRow0Val hA) (emitSparseRow hA)) r0Bits st := by
    cases computeRow0Val_eval hA a u0 hsp hhQ2 hhQ3 hhQ4 hhIA hhTA hhA hhU hhP huQ2 huQ3 huQ4 huA huU hIA hTA
        hSigS hQAS hTAS with | intro s1 hs1 =>
    cases emitSparseRow_eval hA u0 (row0ValBar P.autA a u0) (evalMProg_inSpace hs1.1).2
        ((hs1.2.2.2 redQ3).trans hhQ3) ((hs1.2.2.2 redUIdx).trans hhU) ((hs1.2.2.2 redSIdx).trans hhS)
        (by rw [hs1.2.2.1 redQ3 (by decide)]; exact huQ3) (by rw [hs1.2.2.1 redUIdx (by decide)]; exact huU)
        hs1.2.1 hQAS (by rw [hs1.2.2.2 redOut]; omega) with | intro s2 hs2 =>
    refine Exists.intro s2 (And.intro (EvalMProg.seq hs1.1 hs2.1)
      (And.intro (by rw [hs2.2.1, hs1.2.2.2 redOut])
        (And.intro (by rw [hs2.2.2.1, hs1.2.2.2 redOut, hs1.2.2.1 redOut (by decide)]) ?_)))
    refine And.intro (fun t ht ho => And.intro ((hs2.2.2.2.head t ho).trans (hs1.2.2.2 t))
      ((hs2.2.2.2.1 t (by omega) ho).2.trans (hs1.2.2.1 t ht)))
      (fun t _ ho => (hs2.2.2.2.head t ho).trans (hs1.2.2.2 t))
  have hRow01 : EmitsBelow h3 S 19
      (.seq (.seq (computeRow0Val hA) (emitSparseRow hA))
        (.seq (.seq (emitBar h3 redOut .negInf) (emitBar h3 redOut .negInf))
              (forUnary redT.tQ2 (emitBar h3 redOut .negInf))))
      (r0Bits ++ r1Bits) st := by
    refine emitsBelow_seq hRow0 (fun s1 hEv1 hhO1 _ hP1 => ?_)
    have hsp1 := (evalMProg_inSpace hEv1).2
    have e1 := emitBar_eval (tOut := redOut) h3 .negInf hsp1 (by rw [hhO1, hLR0]; omega)
    have e2 := emitBar_eval (tOut := redOut) h3 .negInf (evalMProg_inSpace e1).2
      (by rw [setTape_heads, MState.setHead_heads_self, hhO1, hLR0, length_omegaBarBits]; omega)
    have e12 := emitsBits_seq e1 e2
    refine emitsBelow_mono (by omega : 19 <= 24) (emitsBelow_of_emitsBits (emitsBits_seq e12 ?_))
    refine emitsBits_forUnary_const h3 (by decide) (evalMProg_inSpace e12).2
      (by rw [setTape_heads, MState.setHead_heads_ne _ _ (by decide)]; exact (hP1.head redT.tQ2 (by decide)).trans hhQ2)
      hQAS (by rw [MState.setTape_tapes_ne _ _ (by decide), setHead_tapes,
                   (hP1.1 redT.tQ2 (by decide) (by decide)).2]; exact huQ2)
      (by rw [setTape_heads, MState.setHead_heads_self, hhO1, hLR0, List.length_append,
              length_omegaBarBits]; omega)
      (fun s' hs' hbd' _ _ =>
        emitBar_eval (tOut := redOut) h3 .negInf hs' (by rw [length_omegaBarBits] at hbd'; exact hbd'))
  refine emitsBelow_seq hRow01 (fun s1 hEv1 hhO1 _ hP1 => ?_)
  refine emitsBelow_forIdx h3 (tLim := redT.tQ2) (tIdx := redPIdx) (f := r2Bits)
    (by decide) (by decide) (by decide) (evalMProg_inSpace hEv1).2
    ((hP1.head redT.tQ2 (by decide)).trans hhQ2) ((hP1.head redPIdx (by decide)).trans hhP)
    hQAS (by rw [(hP1.1 redT.tQ2 (by decide) (by decide)).2]; exact huQ2) ?_
  intro i hi s hspi _ _ hhPi huPi hhOi _ htpS hhdS
  have hmul : (i + 1) * ((P.qASize + 2) * 2) <= P.qASize * ((P.qASize + 2) * 2) := Nat.mul_le_mul_right _ hi
  rw [Nat.add_mul, Nat.one_mul] at hmul
  refine emitATransRow2Plus_eval hA a u0 (Fin.mk i hi) hspi
    ((hhdS redQ3 (by decide) (by decide)).trans ((hP1.head redQ3 (by decide)).trans hhQ3))
    ((hhdS redQ4 (by decide) (by decide)).trans ((hP1.head redQ4 (by decide)).trans hhQ4))
    ((hhdS redT.tTransA (by decide) (by decide)).trans ((hP1.head redT.tTransA (by decide)).trans hhTA))
    ((hhdS redAIdx (by decide) (by decide)).trans ((hP1.head redAIdx (by decide)).trans hhA))
    ((hhdS redUIdx (by decide) (by decide)).trans ((hP1.head redUIdx (by decide)).trans hhU))
    hhPi
    ((hhdS redSIdx (by decide) (by decide)).trans ((hP1.head redSIdx (by decide)).trans hhS))
    (by rw [htpS redQ3 (by decide) (by decide), (hP1.1 redQ3 (by decide) (by decide)).2]; exact huQ3)
    (by rw [htpS redQ4 (by decide) (by decide), (hP1.1 redQ4 (by decide) (by decide)).2]; exact huQ4)
    (by rw [htpS redAIdx (by decide) (by decide), (hP1.1 redAIdx (by decide) (by decide)).2]; exact huA)
    (by rw [htpS redUIdx (by decide) (by decide), (hP1.1 redUIdx (by decide) (by decide)).2]; exact huU)
    huPi
    (fun a' p0 q0 => by
      rw [htpS redT.tTransA (by decide) (by decide), (hP1.1 redT.tTransA (by decide) (by decide)).2]
      exact hTA a' p0 q0)
    hSigS hQAS hTAS
    (by rw [hhOi, hhO1, List.length_append, hLR0, hLR1, hPref2Len i (Nat.le_of_lt hi)]; omega)

private def emitATrans {alpha : Nat} (hA : 5 <= alpha) : MProg 24 alpha :=
  have h3 : 3 <= alpha := by omega
  .seq (writeBaseZero h3 redT.tQA redT.tQ2)
    (.seq (writeBaseZero h3 redT.tQA redQ3)
      (.seq (writeBaseZero h3 redT.tQA redQ4)
        (forIdx h3 redT.tSig redAIdx
          (.seq (emitATransMatZero h3) (forIdx h3 redT.tQA redUIdx (emitATransMatSucc hA))))))

private theorem emitATrans_isDet {alpha : Nat} (hA : 5 <= alpha) : (emitATrans hA).isDet = true := by
  dsimp only [emitATrans, MProg.isDet]
  have hb : (MProg.seq (emitATransMatZero (by omega))
      (forIdx (by omega) redT.tQA redUIdx (emitATransMatSucc hA))).isDet = true := by
    dsimp only [MProg.isDet]; rw [emitATransMatZero_isDet, forIdx_isDet _ (emitATransMatSucc_isDet hA)]; rfl
  rw [writeBaseZero_isDet, writeBaseZero_isDet, writeBaseZero_isDet, forIdx_isDet _ hb]; rfl

private theorem emitATrans_eval {alpha S : Nat} (hA : 5 <= alpha) {P : MaxPlusPair} {st : MState 24 alpha}
    (hsp : st.InSpace S)
    (hhSig : st.heads redT.tSig = 0) (hhQA : st.heads redT.tQA = 0) (hhQ2 : st.heads redT.tQ2 = 0)
    (hhQ3 : st.heads redQ3 = 0) (hhQ4 : st.heads redQ4 = 0)
    (hhIA : st.heads redT.tInitA = 0) (hhTA : st.heads redT.tTransA = 0)
    (hhA : st.heads redAIdx = 0) (hhU : st.heads redUIdx = 0)
    (hhP : st.heads redPIdx = 0) (hhS : st.heads redSIdx = 0)
    (huSig : IsUnaryLen (st.tapes redT.tSig) P.sigmaSize)
    (huQA : IsUnaryLen (st.tapes redT.tQA) P.qASize)
    (hIA : forall p0 : Fin P.qASize, st.tapes redT.tInitA p0.val = omegaBarSym hA (NMax.bar (P.autA.init p0)))
    (hTA : forall (a : Fin P.sigmaSize) (p0 q0 : Fin P.qASize),
      st.tapes redT.tTransA ((a.val * P.qASize + p0.val) * P.qASize + q0.val) =
        omegaBarSym hA (NMax.bar (P.autA.trans a p0 q0)))
    (hSigS : P.sigmaSize < S) (hQAS : P.qASize < S) (hTAS : P.sigmaSize * (P.qASize * P.qASize) < S)
    (hOutBound : st.heads redOut +
      (encodeNMaxTrans (P.sigmaSize * (P.qASize + 1)) (P.qASize + 2) (redA P.autA).trans).length < S) :
    exists st' : MState 24 alpha,
      EvalMProg S (emitATrans hA) st st' /\
      st'.heads redOut = st.heads redOut +
        (encodeNMaxTrans (P.sigmaSize * (P.qASize + 1)) (P.qASize + 2) (redA P.autA).trans).length /\
      st'.tapes redOut = writeBitsAt (by omega) (st.tapes redOut) (st.heads redOut)
        (encodeNMaxTrans (P.sigmaSize * (P.qASize + 1)) (P.qASize + 2) (redA P.autA).trans) /\
      (forall t : Fin 24, Not (t = redOut) -> st'.heads t = st.heads t) /\
      (forall t : Fin 24, t.val < 14 -> Not (t = redT.tQ2) -> st'.tapes t = st.tapes t) := by
  have h3 : 3 <= alpha := by omega
  let mat0 (a : Fin P.sigmaSize) : List Bool :=
    encodeNMaxMat (P.qASize + 2) (P.qASize + 2) ((redA P.autA).trans (packPair a (Fin.mk 0 (Nat.succ_pos P.qASize))))
  let matS (a : Fin P.sigmaSize) (u0 : Fin P.qASize) : List Bool :=
    encodeNMaxMat (P.qASize + 2) (P.qASize + 2) ((redA P.autA).trans (packPair a u0.succ))
  let aBits (a : Fin P.sigmaSize) : List Bool := mat0 a ++ encodeFinList P.qASize (matS a)
  have hEnc : encodeNMaxTrans (P.sigmaSize * (P.qASize + 1)) (P.qASize + 2) (redA P.autA).trans =
      encodeFinList P.sigmaSize aBits := by
    dsimp only [encodeNMaxTrans]; rw [encodeFinList_mul]; rfl
  rw [hEnc] at hOutBound |-
  have hMatLen : forall x : Fin (P.sigmaSize * (P.qASize + 1)),
      (encodeNMaxMat (P.qASize + 2) (P.qASize + 2) ((redA P.autA).trans x)).length =
        (P.qASize + 2) * ((P.qASize + 2) * 2) := fun x =>
    length_encodeFinList_const _ _ _ (fun p =>
      length_encodeFinList_const 2 _ _ (fun q => (length_encodeNMax_redA_entry P.autA).2.2 x p q))
  have hABitsLen : forall a : Fin P.sigmaSize,
      (aBits a).length = (P.qASize + 1) * ((P.qASize + 2) * ((P.qASize + 2) * 2)) := fun a => by
    dsimp only [aBits, mat0, matS]
    rw [List.length_append, hMatLen _, length_encodeFinList_const _ _ _ (fun u0 => hMatLen _),
        Nat.add_mul P.qASize 1, Nat.one_mul]
    exact Nat.add_comm _ _
  have hTotLen : (encodeFinList P.sigmaSize aBits).length =
      P.sigmaSize * ((P.qASize + 1) * ((P.qASize + 2) * ((P.qASize + 2) * 2))) :=
    length_encodeFinList_const _ _ aBits hABitsLen
  have hPrefALen : forall k (hk : k <= P.sigmaSize),
      (encodeFinPrefix P.sigmaSize aBits k hk).length =
        k * ((P.qASize + 1) * ((P.qASize + 2) * ((P.qASize + 2) * 2))) := by
    intro k; induction k with
    | zero => intro _; rw [Nat.zero_mul]; rfl
    | succ k ih =>
      intro hk; dsimp only [encodeFinPrefix]
      rw [List.length_append, ih (Nat.le_of_succ_le hk), hABitsLen, Nat.add_mul k 1, Nat.one_mul]
  have hPrefULen : forall (a : Fin P.sigmaSize) (k : Nat) (hk : k <= P.qASize),
      (encodeFinPrefix P.qASize (matS a) k hk).length = k * ((P.qASize + 2) * ((P.qASize + 2) * 2)) := by
    intro a k; induction k with
    | zero => intro _; rw [Nat.zero_mul]; rfl
    | succ k ih =>
      intro hk; dsimp only [encodeFinPrefix]
      rw [List.length_append, ih (Nat.le_of_succ_le hk), hMatLen _, Nat.add_mul k 1, Nat.one_mul]
  let fW (g : Nat -> Fin alpha) (i : Nat) : Fin alpha :=
    if i < P.qASize then Fin.mk 1 (by omega) else if i = P.qASize then Fin.mk 0 (by omega) else g i
  have hc2 := writeBaseZero_eval h3 (tLen := redT.tQA) (tDst := redT.tQ2) (by decide) hsp hhQA hhQ2 hQAS huQA
  let st01 := st.setTape redT.tQ2 (fW (st.tapes redT.tQ2))
  have hc3 := writeBaseZero_eval h3 (tLen := redT.tQA) (tDst := redQ3) (by decide) (evalMProg_inSpace hc2).2
    hhQA hhQ3 hQAS (by rw [MState.setTape_tapes_ne _ _ (by decide)]; exact huQA)
  let st02 := st01.setTape redQ3 (fW (st01.tapes redQ3))
  have hc4 := writeBaseZero_eval h3 (tLen := redT.tQA) (tDst := redQ4) (by decide) (evalMProg_inSpace hc3).2
    hhQA hhQ4 hQAS
      (by rw [MState.setTape_tapes_ne _ _ (by decide), MState.setTape_tapes_ne _ _ (by decide)]; exact huQA)
  let st1 := st02.setTape redQ4 (fW (st02.tapes redQ4))
  have hst1Tp : forall t : Fin 24, Not (t = redT.tQ2) -> Not (t = redQ3) -> Not (t = redQ4) ->
      st1.tapes t = st.tapes t := fun t h2 h3' h4 => by
    dsimp only [st1, st02, st01]
    rw [MState.setTape_tapes_ne _ _ h4, MState.setTape_tapes_ne _ _ h3', MState.setTape_tapes_ne _ _ h2]
  have huQ2_1 : IsUnaryLen (st1.tapes redT.tQ2) P.qASize := by
    dsimp only [st1, st02, st01]; rw [MState.setTape_tapes_ne _ _ (by decide), MState.setTape_tapes_ne _ _ (by decide),
      MState.setTape_tapes_self]
    exact (isBaseNum_writeBaseZero h3 (Nat.le_refl 1) _).1.toUnaryLen
  have huQ3_1 : IsUnaryLen (st1.tapes redQ3) P.qASize := by
    dsimp only [st1, st02, st01]; rw [MState.setTape_tapes_ne _ _ (by decide), MState.setTape_tapes_self]
    exact (isBaseNum_writeBaseZero h3 (Nat.le_refl 1) _).1.toUnaryLen
  have huQ4_1 : IsUnaryLen (st1.tapes redQ4) P.qASize := by
    dsimp only [st1, st02, st01]; rw [MState.setTape_tapes_self]
    exact (isBaseNum_writeBaseZero h3 (Nat.le_refl 1) _).1.toUnaryLen
  have hLoopA : EmitsBelow h3 S 17
      (forIdx h3 redT.tSig redAIdx
        (.seq (emitATransMatZero h3) (forIdx h3 redT.tQA redUIdx (emitATransMatSucc hA))))
      (encodeFinList P.sigmaSize aBits) st1 := by
    refine emitsBelow_forIdx h3 (tLim := redT.tSig) (tIdx := redAIdx) (f := aBits)
      (by decide) (by decide) (by decide) (evalMProg_inSpace hc4).2 hhSig hhA hSigS
      (by rw [hst1Tp redT.tSig (by decide) (by decide) (by decide)]; exact huSig) ?_
    intro i hi s hspi _ _ hhAi huAi hhOi _ htpS hhdS
    have hmulA : (i + 1) * ((P.qASize + 1) * ((P.qASize + 2) * ((P.qASize + 2) * 2))) <=
        P.sigmaSize * ((P.qASize + 1) * ((P.qASize + 2) * ((P.qASize + 2) * 2))) := Nat.mul_le_mul_right _ hi
    rw [Nat.add_mul, Nat.one_mul] at hmulA
    have hBndA : s.heads redOut + (P.qASize + 1) * ((P.qASize + 2) * ((P.qASize + 2) * 2)) < S := by
      rw [hhOi, hPrefALen i (Nat.le_of_lt hi)]
      have : st1.heads redOut = st.heads redOut := rfl
      rw [this]; rw [hTotLen] at hOutBound; omega
    have hMat0 : EmitsBelow h3 S 18 (emitATransMatZero h3) (mat0 (Fin.mk i hi)) s := by
      refine emitsBelow_mono (by omega : 18 <= 24) (emitsBelow_of_emitsBits ?_)
      refine emitATransMatZero_eval h3 (Fin.mk i hi) hspi
        ((hhdS redT.tQA (by decide) (by decide)).trans hhQA)
        ((hhdS redT.tQ2 (by decide) (by decide)).trans hhQ2)
        (by rw [htpS redT.tQA (by decide) (by decide), hst1Tp redT.tQA (by decide) (by decide) (by decide)]; exact huQA)
        (by rw [htpS redT.tQ2 (by decide) (by decide)]; exact huQ2_1)
        hQAS (by rw [Nat.add_mul, Nat.one_mul] at hBndA; omega)
    refine emitsBelow_seq hMat0 (fun s1 hEv1 hhO1 _ hP1 => ?_)
    refine emitsBelow_forIdx h3 (tLim := redT.tQA) (tIdx := redUIdx) (f := matS (Fin.mk i hi))
      (by decide) (by decide) (by decide) (evalMProg_inSpace hEv1).2
      ((hP1.head redT.tQA (by decide)).trans ((hhdS redT.tQA (by decide) (by decide)).trans hhQA))
      ((hP1.head redUIdx (by decide)).trans ((hhdS redUIdx (by decide) (by decide)).trans hhU))
      hQAS (by rw [(hP1.1 redT.tQA (by decide) (by decide)).2, htpS redT.tQA (by decide) (by decide),
                   hst1Tp redT.tQA (by decide) (by decide) (by decide)]; exact huQA) ?_
    intro j hj s2 hsp2 _ _ hhUj huUj hhO2 _ htp2 hhd2
    have hmulU : (j + 1) * ((P.qASize + 2) * ((P.qASize + 2) * 2)) <=
        P.qASize * ((P.qASize + 2) * ((P.qASize + 2) * 2)) := Nat.mul_le_mul_right _ hj
    rw [Nat.add_mul, Nat.one_mul] at hmulU
    refine emitATransMatSucc_eval hA (Fin.mk i hi) (Fin.mk j hj) hsp2
      ((hhd2 redT.tQ2 (by decide) (by decide)).trans ((hP1.head redT.tQ2 (by decide)).trans
        ((hhdS redT.tQ2 (by decide) (by decide)).trans hhQ2)))
      ((hhd2 redQ3 (by decide) (by decide)).trans ((hP1.head redQ3 (by decide)).trans
        ((hhdS redQ3 (by decide) (by decide)).trans hhQ3)))
      ((hhd2 redQ4 (by decide) (by decide)).trans ((hP1.head redQ4 (by decide)).trans
        ((hhdS redQ4 (by decide) (by decide)).trans hhQ4)))
      ((hhd2 redT.tInitA (by decide) (by decide)).trans ((hP1.head redT.tInitA (by decide)).trans
        ((hhdS redT.tInitA (by decide) (by decide)).trans hhIA)))
      ((hhd2 redT.tTransA (by decide) (by decide)).trans ((hP1.head redT.tTransA (by decide)).trans
        ((hhdS redT.tTransA (by decide) (by decide)).trans hhTA)))
      ((hhd2 redAIdx (by decide) (by decide)).trans ((hP1.head redAIdx (by decide)).trans hhAi))
      hhUj
      ((hhd2 redPIdx (by decide) (by decide)).trans ((hP1.head redPIdx (by decide)).trans
        ((hhdS redPIdx (by decide) (by decide)).trans hhP)))
      ((hhd2 redSIdx (by decide) (by decide)).trans ((hP1.head redSIdx (by decide)).trans
        ((hhdS redSIdx (by decide) (by decide)).trans hhS)))
      (by rw [htp2 redT.tQ2 (by decide) (by decide), (hP1.1 redT.tQ2 (by decide) (by decide)).2,
              htpS redT.tQ2 (by decide) (by decide)]; exact huQ2_1)
      (by rw [htp2 redQ3 (by decide) (by decide), (hP1.1 redQ3 (by decide) (by decide)).2,
              htpS redQ3 (by decide) (by decide)]; exact huQ3_1)
      (by rw [htp2 redQ4 (by decide) (by decide), (hP1.1 redQ4 (by decide) (by decide)).2,
              htpS redQ4 (by decide) (by decide)]; exact huQ4_1)
      (by rw [htp2 redAIdx (by decide) (by decide), (hP1.1 redAIdx (by decide) (by decide)).2]; exact huAi)
      huUj
      (fun p0 => by
        rw [htp2 redT.tInitA (by decide) (by decide), (hP1.1 redT.tInitA (by decide) (by decide)).2,
            htpS redT.tInitA (by decide) (by decide), hst1Tp redT.tInitA (by decide) (by decide) (by decide)]
        exact hIA p0)
      (fun a' p0 q0 => by
        rw [htp2 redT.tTransA (by decide) (by decide), (hP1.1 redT.tTransA (by decide) (by decide)).2,
            htpS redT.tTransA (by decide) (by decide), hst1Tp redT.tTransA (by decide) (by decide) (by decide)]
        exact hTA a' p0 q0)
      hSigS hQAS hTAS
      (by rw [hhO2, hhO1, hMatLen _, hPrefULen (Fin.mk i hi) j (Nat.le_of_lt hj)]
          rw [Nat.add_mul, Nat.one_mul] at hBndA; omega)
  cases hLoopA with | intro st' hst' =>
  refine Exists.intro st' (And.intro (EvalMProg.seq hc2 (EvalMProg.seq hc3 (EvalMProg.seq hc4 hst'.1)))
    (And.intro hst'.2.1 (And.intro ?_ (And.intro ?_ ?_))))
  . rw [hst'.2.2.1, hst1Tp redOut (by decide) (by decide) (by decide)]; rfl
  . intro t ho; exact hst'.2.2.2.head t ho
  . intro t ht hq2
    exact (hst'.2.2.2.1 t (by omega) (fin_ne_of_lt_ge_bp ht (by decide))).2.trans
      (hst1Tp t hq2 (fin_ne_of_lt_ge_bp ht (by decide)) (fin_ne_of_lt_ge_bp ht (by decide)))

/-- Deterministic sequential 2-bit `MProg` emitter writing the clamped totalized/determinized
    pair `encodeMaxPlusPair (redA A) (redB B)` from parsed tapes onto output tape `16` and
    rewinding the output tape head to `0`. -/
def emitDetTotalPairProg {alpha : Nat} (hA : 5 <= alpha) : MProg 24 alpha :=
  have h3 : 3 <= alpha := by omega
  .seq
    (.seq (.seq (.seq (.seq (.seq (.seq (emitDims h3) (emitAInit h3)) (emitAFinal hA)) (emitATrans hA))
                (emitBInit hA))
          (emitBFinal hA))
      (emitBTrans hA))
    (rewind redOut)

/-- `emitDetTotalPairProg` is deterministic. -/
theorem emitDetTotalPairProg_isDet {alpha : Nat} (hA : 5 <= alpha) :
    (emitDetTotalPairProg hA).isDet = true := by
  dsimp only [emitDetTotalPairProg, MProg.isDet]
  rw [emitDims_isDet, emitAInit_isDet, emitAFinal_isDet, emitATrans_isDet,
      emitBInit_isDet, emitBFinal_isDet, emitBTrans_isDet, rewind_isDet]; rfl

private theorem emitDetTotalPairProg_eval {alpha S : Nat} (hA : 5 <= alpha) {P : MaxPlusPair}
    {st : MState 24 alpha} (hsp : st.InSpace S)
    (hParsed : ParsedPairTapes hA redT.tSig redT.tQA redT.tQB redT.tInitA redT.tFinalA redT.tTransA
      redT.tInitB redT.tFinalB redT.tTransB P st)
    (hhQ2 : st.heads redT.tQ2 = 0) (hhQ3 : st.heads redQ3 = 0) (hhQ4 : st.heads redQ4 = 0)
    (hhZ : st.heads redZero = 0) (huZ : IsUnaryLen (st.tapes redZero) 0)
    (hhOut : st.heads redOut = 0) (htpOut : st.tapes redOut = fun _ => Fin.mk 0 (by omega))
    (hhA : st.heads redAIdx = 0) (hhU : st.heads redUIdx = 0)
    (hhP : st.heads redPIdx = 0) (hhS : st.heads redSIdx = 0)
    (hSigS : P.sigmaSize < S) (hQAS : P.qASize < S) (hQBS : P.qBSize < S)
    (hTAS : P.sigmaSize * (P.qASize * P.qASize) < S)
    (hTBS : P.sigmaSize * (P.qBSize * P.qBSize) < S)
    (hOutBound : (encodeMaxPlusPair (redA P.autA) (redB (qASize := P.qASize) P.autB)).length < S) :
    exists stEnd : MState 24 alpha,
      EvalMProg S (emitDetTotalPairProg hA) st stEnd /\
      stEnd.heads redOut = 0 /\
      stEnd.tapes redOut = initTape alpha (by omega)
        (encodeMaxPlusPair (redA P.autA) (redB (qASize := P.qASize) P.autB)) /\
      stEnd.heads redState = st.heads redState /\
      stEnd.tapes redState = st.tapes redState := by
  have h3 : 3 <= alpha := by omega
  let b1 := encodeUnary (P.sigmaSize * (P.qASize + 1)) ++ encodeUnary (P.qASize + 2) ++ encodeUnary (P.qBSize + 1)
  let b2 := encodeNMaxVec (P.qASize + 2) (redA P.autA).init
  let b3 := encodeNMaxVec (P.qASize + 2) (redA P.autA).final
  let b4 := encodeNMaxTrans (P.sigmaSize * (P.qASize + 1)) (P.qASize + 2) (redA P.autA).trans
  let b5 := encodeNMaxVec (P.qBSize + 1) (redB (qASize := P.qASize) P.autB).init
  let b6 := encodeNMaxVec (P.qBSize + 1) (redB (qASize := P.qASize) P.autB).final
  let b7 := encodeNMaxTrans (P.sigmaSize * (P.qASize + 1)) (P.qBSize + 1) (redB (qASize := P.qASize) P.autB).trans
  have hFullBits : encodeMaxPlusPair (redA P.autA) (redB (qASize := P.qASize) P.autB) =
      b1 ++ b2 ++ b3 ++ b4 ++ b5 ++ b6 ++ b7 := rfl
  have hLenAll : b1.length + b2.length + b3.length + b4.length + b5.length + b6.length + b7.length < S := by
    rw [hFullBits] at hOutBound; simp only [List.length_append] at hOutBound; exact hOutBound
  have hH := hParsed.hHeads
  have he1 : EmitsBelow h3 S 24 (emitDims h3) b1 st :=
    emitsBelow_of_emitsBits (emitDims_eval h3 hsp hH.1 hH.2.1 hH.2.2.1 hParsed.hSig hParsed.hQA hParsed.hQB
      hSigS hQAS hQBS (by change st.heads redOut + b1.length < S; rw [hhOut]; omega))
  have he12 : EmitsBelow h3 S 24 (.seq (emitDims h3) (emitAInit h3)) (b1 ++ b2) st :=
    emitsBelow_seq he1 (fun s1 hEv1 hhO1 _ hP1 => emitsBelow_of_emitsBits (emitAInit_eval h3
      (evalMProg_inSpace hEv1).2 ((hP1.head redT.tQA (by decide)).trans hH.2.1)
      (by rw [(hP1.1 redT.tQA (by decide) (by decide)).2]; exact hParsed.hQA) hQAS
      (by change s1.heads redOut + b2.length < S; rw [hhO1, hhOut]; omega)))
  have he123 : EmitsBelow h3 S 20 (.seq (.seq (emitDims h3) (emitAInit h3)) (emitAFinal hA)) (b1 ++ b2 ++ b3) st :=
    emitsBelow_seq (emitsBelow_mono (by omega : 20 <= 24) he12) (fun s2 hEv2 hhO2 _ hP2 =>
      emitAFinal_eval hA (evalMProg_inSpace hEv2).2
        ((hP2.head redT.tQA (by decide)).trans hH.2.1)
        ((hP2.head redT.tInitA (by decide)).trans hH.2.2.2.1)
        ((hP2.head redT.tFinalA (by decide)).trans hH.2.2.2.2.1)
        (by rw [(hP2.1 redT.tQA (by decide) (by decide)).2]; exact hParsed.hQA)
        (fun p => by rw [(hP2.1 redT.tInitA (by decide) (by decide)).2]; exact hParsed.hInitA p)
        (fun q => by rw [(hP2.1 redT.tFinalA (by decide) (by decide)).2]; exact hParsed.hFinalA q)
        hQAS (by change s2.heads redOut + b3.length < S; rw [hhO2, hhOut, List.length_append]; omega))
  cases he123 with | intro s3 hs3 =>
  cases emitATrans_eval hA (evalMProg_inSpace hs3.1).2
    ((hs3.2.2.2.head redT.tSig (by decide)).trans hH.1)
    ((hs3.2.2.2.head redT.tQA (by decide)).trans hH.2.1)
    ((hs3.2.2.2.head redT.tQ2 (by decide)).trans hhQ2)
    ((hs3.2.2.2.head redQ3 (by decide)).trans hhQ3)
    ((hs3.2.2.2.head redQ4 (by decide)).trans hhQ4)
    ((hs3.2.2.2.head redT.tInitA (by decide)).trans hH.2.2.2.1)
    ((hs3.2.2.2.head redT.tTransA (by decide)).trans hH.2.2.2.2.2.1)
    ((hs3.2.2.2.head redAIdx (by decide)).trans hhA)
    ((hs3.2.2.2.head redUIdx (by decide)).trans hhU)
    ((hs3.2.2.2.head redPIdx (by decide)).trans hhP)
    ((hs3.2.2.2.head redSIdx (by decide)).trans hhS)
    (by rw [(hs3.2.2.2.1 redT.tSig (by decide) (by decide)).2]; exact hParsed.hSig)
    (by rw [(hs3.2.2.2.1 redT.tQA (by decide) (by decide)).2]; exact hParsed.hQA)
    (fun p0 => by rw [(hs3.2.2.2.1 redT.tInitA (by decide) (by decide)).2]; exact hParsed.hInitA p0)
    (fun a p0 q0 => by rw [(hs3.2.2.2.1 redT.tTransA (by decide) (by decide)).2]; exact hParsed.hTransA a p0 q0)
    hSigS hQAS hTAS (by change s3.heads redOut + b4.length < S
                        rw [hs3.2.1, hhOut, List.length_append, List.length_append]; omega) with | intro s4 hs4 =>
  have hs4Hd : forall t : Fin 24, Not (t = redOut) -> s4.heads t = st.heads t := fun t ho =>
    (hs4.2.2.2.1 t ho).trans (hs3.2.2.2.head t ho)
  have hs4Tp : forall t : Fin 24, t.val < 14 -> Not (t = redT.tQ2) -> s4.tapes t = st.tapes t := fun t ht hq2 =>
    (hs4.2.2.2.2 t ht hq2).trans (hs3.2.2.2.1 t (by omega) (fin_ne_of_lt_ge_bp ht (by decide))).2
  have hs4OutH : s4.heads redOut = (b1 ++ b2 ++ b3 ++ b4).length := by
    rw [List.length_append]; change s4.heads redOut = (b1 ++ b2 ++ b3).length + b4.length
    rw [hs4.2.1, hs3.2.1, hhOut, Nat.zero_add]
  have hs4OutT : s4.tapes redOut = writeBitsAt h3 (st.tapes redOut) 0 (b1 ++ b2 ++ b3 ++ b4) := by
    have hwa := writeBitsAt_append h3 (st.tapes redOut) 0 (b1 ++ b2 ++ b3) b4
    rw [Nat.zero_add] at hwa
    rw [hs4.2.2.1, hs3.2.2.1, hs3.2.1, hhOut, Nat.zero_add]; exact hwa.symm
  have he5 := emitBInit_eval hA (evalMProg_inSpace hs4.1).2
    ((hs4Hd redT.tQB (by decide)).trans hH.2.2.1)
    ((hs4Hd redT.tInitB (by decide)).trans hH.2.2.2.2.2.2.1)
    (by rw [hs4Tp redT.tQB (by decide) (by decide)]; exact hParsed.hQB)
    (fun i => by rw [hs4Tp redT.tInitB (by decide) (by decide)]; exact hParsed.hInitB i)
    hQBS (by change s4.heads redOut + b5.length < S; rw [hs4OutH]; simp only [List.length_append]; omega)
  have he6 := emitBFinal_eval hA (evalMProg_inSpace he5).2
    (by rw [setTape_heads, MState.setHead_heads_ne _ _ (by decide)]; exact (hs4Hd redT.tQB (by decide)).trans hH.2.2.1)
    (by rw [setTape_heads, MState.setHead_heads_ne _ _ (by decide)]
        exact (hs4Hd redT.tFinalB (by decide)).trans hH.2.2.2.2.2.2.2.1)
    (by rw [MState.setTape_tapes_ne _ _ (by decide), setHead_tapes, hs4Tp redT.tQB (by decide) (by decide)]
        exact hParsed.hQB)
    (fun j => by rw [MState.setTape_tapes_ne _ _ (by decide), setHead_tapes, hs4Tp redT.tFinalB (by decide) (by decide)]
                 exact hParsed.hFinalB j)
    hQBS (by change ((s4.setHead redOut (s4.heads redOut + b5.length)).setTape redOut _).heads redOut + b6.length < S
             rw [setTape_heads, MState.setHead_heads_self, hs4OutH]; simp only [List.length_append]; omega)
  let s6 := (s4.setHead redOut (s4.heads redOut + (b5 ++ b6).length)).setTape redOut
    (writeBitsAt h3 (s4.tapes redOut) (s4.heads redOut) (b5 ++ b6))
  have he56 : EvalMProg S (.seq (emitBInit hA) (emitBFinal hA)) s4 s6 := emitsBits_seq he5 he6
  have hs6OutH : s6.heads redOut = (b1 ++ b2 ++ b3 ++ b4 ++ b5 ++ b6).length := by
    dsimp only [s6]; rw [setTape_heads, MState.setHead_heads_self, hs4OutH]
    simp only [List.length_append]; omega
  have hs6OutT : s6.tapes redOut = writeBitsAt h3 (st.tapes redOut) 0 (b1 ++ b2 ++ b3 ++ b4 ++ b5 ++ b6) := by
    have hwa := writeBitsAt_append h3 (st.tapes redOut) 0 (b1 ++ b2 ++ b3 ++ b4) (b5 ++ b6)
    rw [Nat.zero_add] at hwa
    dsimp only [s6]; rw [MState.setTape_tapes_self, hs4OutT, hs4OutH, <- hwa, <- List.append_assoc]
  have hs6Hd : forall t : Fin 24, Not (t = redOut) -> s6.heads t = st.heads t := fun t ho => by
    dsimp only [s6]; rw [setTape_heads, MState.setHead_heads_ne _ _ ho]; exact hs4Hd t ho
  have hs6Tp : forall t : Fin 24, t.val < 14 -> Not (t = redT.tQ2) -> s6.tapes t = st.tapes t := fun t ht hq2 => by
    dsimp only [s6]; rw [MState.setTape_tapes_ne _ _ (fin_ne_of_lt_ge_bp ht (by decide)), setHead_tapes]
    exact hs4Tp t ht hq2
  cases emitBTrans_eval hA (evalMProg_inSpace he56).2
    ((hs6Hd redT.tSig (by decide)).trans hH.1)
    ((hs6Hd redT.tQA (by decide)).trans hH.2.1)
    ((hs6Hd redT.tQB (by decide)).trans hH.2.2.1)
    ((hs6Hd redT.tQ2 (by decide)).trans hhQ2)
    ((hs6Hd redT.tTransB (by decide)).trans hH.2.2.2.2.2.2.2.2)
    ((hs6Hd redZero (by decide)).trans hhZ)
    ((hs6Hd redAIdx (by decide)).trans hhA)
    (by rw [hs6Tp redT.tSig (by decide) (by decide)]; exact hParsed.hSig)
    (by rw [hs6Tp redT.tQA (by decide) (by decide)]; exact hParsed.hQA)
    (by rw [hs6Tp redT.tQB (by decide) (by decide)]; exact hParsed.hQB)
    (by rw [hs6Tp redZero (by decide) (by decide)]; exact huZ)
    (fun a i j => by rw [hs6Tp redT.tTransB (by decide) (by decide)]; exact hParsed.hTransB a i j)
    hSigS hQAS hQBS hTBS (by rw [hs6OutH]; simp only [List.length_append]; omega) with | intro s7 hs7 =>
  have hRew := rewind_eval (t := redOut) (evalMProg_inSpace hs7.1).2
  have hEv6 : EvalMProg S
      (.seq (.seq (.seq (.seq (.seq (emitDims h3) (emitAInit h3)) (emitAFinal hA)) (emitATrans hA))
        (emitBInit hA)) (emitBFinal hA)) st s6 := by
    have h4ev : EvalMProg S (.seq (.seq (.seq (emitDims h3) (emitAInit h3)) (emitAFinal hA)) (emitATrans hA)) st s4 :=
      EvalMProg.seq hs3.1 hs4.1
    have h5ev := EvalMProg.seq h4ev he5
    have heq6 : (((s4.setHead redOut (s4.heads redOut + b5.length)).setTape redOut
        (writeBitsAt h3 (s4.tapes redOut) (s4.heads redOut) b5)).setHead redOut
          (((s4.setHead redOut (s4.heads redOut + b5.length)).setTape redOut
            (writeBitsAt h3 (s4.tapes redOut) (s4.heads redOut) b5)).heads redOut + b6.length)).setTape redOut
          (writeBitsAt h3
            (((s4.setHead redOut (s4.heads redOut + b5.length)).setTape redOut
              (writeBitsAt h3 (s4.tapes redOut) (s4.heads redOut) b5)).tapes redOut)
            (((s4.setHead redOut (s4.heads redOut + b5.length)).setTape redOut
              (writeBitsAt h3 (s4.tapes redOut) (s4.heads redOut) b5)).heads redOut) b6) = s6 := by
      dsimp only [s6, MState.setHead, MState.setTape]
      rw [ite_eq_left rfl, ite_eq_left rfl, List.length_append, Nat.add_assoc, writeBitsAt_append]
      congr 1
      . funext t'; by_cases ho : t' = redOut
        . subst ho; simp only [ite_true]
        . simp only [ite_eq_right ho]
      . funext t'; by_cases ho : t' = redOut
        . subst ho; simp only [ite_true]
        . simp only [ite_eq_right ho]
    have he6' : EvalMProg S (emitBFinal hA)
        ((s4.setHead redOut (s4.heads redOut + b5.length)).setTape redOut
          (writeBitsAt h3 (s4.tapes redOut) (s4.heads redOut) b5)) s6 := by
      rw [<- heq6]; exact he6
    exact EvalMProg.seq h5ev he6'
  refine Exists.intro (s7.setHead redOut 0)
    (And.intro (EvalMProg.seq (EvalMProg.seq hEv6 hs7.1) hRew)
      (And.intro (MState.setHead_heads_self _ _ _) (And.intro ?_ (And.intro ?_ ?_))))
  . have hwa := writeBitsAt_append h3 (st.tapes redOut) 0 (b1 ++ b2 ++ b3 ++ b4 ++ b5 ++ b6) b7
    rw [Nat.zero_add] at hwa
    rw [setHead_tapes, hs7.2.2.1, hs6OutT, hs6OutH]
    change writeBitsAt h3 (writeBitsAt h3 (st.tapes redOut) 0 (b1 ++ b2 ++ b3 ++ b4 ++ b5 ++ b6))
      (b1 ++ b2 ++ b3 ++ b4 ++ b5 ++ b6).length b7 = _
    rw [<- hwa, htpOut, writeBitsAt_zero_eq_initTape]; rfl
  . rw [MState.setHead_heads_ne _ _ (by decide)]
    exact (hs7.2.2.2.1 redState (by decide)).trans (hs6Hd redState (by decide))
  . rw [setHead_tapes]
    exact (hs7.2.2.2.2 redState (by decide) (by decide) (by decide)).trans (hs6Tp redState (by decide) (by decide))

/-! ## Section 3: Complexity-Theoretic `Proposition 3.3` and `Theorem 3.1` (`BigOLang in PSPACE`) -/

private def ReducedBigOLang : Lang := fun x =>
  exists (sigmaSize qASize qBSize : Nat)
    (A : MaxPlusAutomaton sigmaSize qASize) (B : MaxPlusAutomaton sigmaSize qBSize),
    x = encodeMaxPlusPair A B /\
    SimplifiedBigOLang (encodeMaxPlusPair (redA A) (redB (qASize := qASize) B))

private theorem reducedBigOLang_inPSPACE (hSimp : InPSPACE SimplifiedBigOLang) :
    InPSPACE ReducedBigOLang := by
  cases hSimp with | intro M hM => cases hM with | intro cM hM => cases hM with | intro dM hDecM =>
  let alpha := Nat.max 5 (Nat.max M.alphaSize M.numStates)
  have hA5 : 5 <= alpha := Nat.le_max_left _ _
  have hA3 : 3 <= alpha := by omega
  have hLeA : M.alphaSize <= alpha := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
  have hLeQ : M.numStates <= alpha := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)
  let rejSym : Fin alpha := Fin.mk M.reject.val (Nat.lt_of_lt_of_le M.reject.isLt hLeQ)
  let prog : MProg 24 alpha :=
    .seq (parsePairProg hA5 redT)
      (.cond redT.tOk (fun b => decide (b = boolSym hA3 true))
        (.seq (emitDetTotalPairProg hA5) (simDetTMProg redOut redState M hLeA hLeQ))
        (.write redState rejSym))
  have hpDet : prog.isDet = true := by
    dsimp only [prog, MProg.isDet]
    rw [parsePairProg_isDet, MProg.cond_isDet
      (by dsimp only [MProg.isDet]; rw [emitDetTotalPairProg_isDet, simDetTMProg_isDet]; rfl) rfl]; rfl
  refine inPSPACE_of_MProg (c := cM * 8 ^ dM + 8) (d := 4 * dM + 4)
    (by omega) hA3 prog hpDet redState (fun q => decide (q.val = M.accept.val)) ReducedBigOLang ?_
  intro x
  let S := polyBound (cM * 8 ^ dM + 8) (4 * dM + 4) x.length
  have h84Le : polyBound 8 4 x.length <= S :=
    (polyBound_compose_red cM dM x.length (L := 0) (by
      have hpos : 1 <= (x.length + 1) ^ 4 := Nat.pow_pos (Nat.succ_pos x.length) (n := 4)
      omega)).2
  have hxLtS : x.length < S := by
    have := polyBound_ge_succ (c := 8) (d := 4) (n := x.length) (by omega) (by omega); omega
  let st0 := initMState (k := 24) (by omega) hA3 x
  have hsp0 : st0.InSpace S := initMState_inSpace _ hA3 x (by omega) (by omega)
  have htIn0 : st0.tapes redT.tIn = initTape alpha hA3 x := by
    dsimp only [st0, initMState, redT, stdParserTapes]; exact ite_eq_left rfl
  cases parsePairProg_eval hA5 redT (stdParserTapes_distinct (k := 24) (by omega)) x hsp0 htIn0 hxLtS
      (fun _ => rfl) with | intro st1 hst1 =>
  have hPres1 : forall t : Fin 24, 12 <= t.val -> st1.heads t = 0 /\ st1.tapes t = fun _ => Fin.mk 0 (by omega) := by
    intro t ht
    have hne : forall i : Fin 12, Not (t = redT.idx i) := fun i h => by
      have hv := congrArg Fin.val h
      have hi : (redT.idx i).val = i.val := by
        cases i with | mk iv hiv =>
        match iv with
        | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 => rfl
      omega
    have hp := hst1.2.2.2.2.2.1 t hne
    refine And.intro hp.1 (hp.2.trans ?_)
    dsimp only [st0, initMState]; exact ite_eq_right (by omega)
  cases hDec : decodeMaxPlusPair x with
  | none =>
    have hOkF : st1.read redT.tOk = boolSym hA3 false := by have h := hst1.2.2.2.2.2.2; rw [hDec] at h; exact h
    have hsp1 := (evalMProg_inSpace hst1.1).2
    have hCond := EvalMProg.condFalse (pred := fun b => decide (b = boolSym hA3 true))
      (pT := .seq (emitDetTotalPairProg hA5) (simDetTMProg redOut redState M hLeA hLeQ))
      (pF := .write redState rejSym) hsp1
      (by rw [hOkF]; exact decide_eq_false (boolSym_false_ne_true_bp hA3))
      (EvalMProg.write (t := redState) (v := rejSym) hsp1)
    refine Exists.intro (st1.write redState rejSym) (And.intro (EvalMProg.seq hst1.1 hCond) ?_)
    rw [read_write_self]
    constructor
    . intro h; exact False.elim (M.hAccRej (Fin.ext (of_decide_eq_true h)).symm)
    . intro hR
      cases hR with | intro s h1 => cases h1 with | intro qA h2 => cases h2 with | intro qB h3 =>
      cases h3 with | intro A h4 => cases h4 with | intro B h5 =>
      rw [h5.1, decodeMaxPlusPair_encodeMaxPlusPair] at hDec; cases hDec
  | some P =>
    have hSpec : st1.read redT.tOk = boolSym hA3 true /\
        ParsedPairTapes hA5 redT.tSig redT.tQA redT.tQB redT.tInitA redT.tFinalA redT.tTransA
          redT.tInitB redT.tFinalB redT.tTransB P st1 := by
      have h := hst1.2.2.2.2.2.2; rw [hDec] at h; exact h
    have hxEq : x = encodeMaxPlusPair P.autA P.autB := encodeMaxPlusPair_of_decodeMaxPlusPair hDec
    have hBnds := encodeMaxPlusPair_length_bounds P.autA P.autB
    rw [<- hxEq] at hBnds
    let y := encodeMaxPlusPair (redA P.autA) (redB (qASize := P.qASize) P.autB)
    have hyLen : y.length + 1 <= 8 * (x.length + 1) ^ 4 := by
      dsimp only [y]; rw [hxEq]; exact redPair_length_bound P.autA P.autB
    have hComp := polyBound_compose_red cM dM x.length hyLen
    have hyLtS : y.length < S := by
      have h1 : polyBound 8 4 x.length = 8 * (x.length + 1) ^ 4 + 8 := rfl
      omega
    have hsp1 := (evalMProg_inSpace hst1.1).2
    cases emitDetTotalPairProg_eval hA5 hsp1 hSpec.2 hst1.2.2.2.1
      (hPres1 redQ3 (by decide)).1 (hPres1 redQ4 (by decide)).1
      (hPres1 redZero (by decide)).1
      (And.intro (fun _ hj => by omega) (by rw [(hPres1 redZero (by decide)).2]))
      (hPres1 redOut (by decide)).1 (hPres1 redOut (by decide)).2
      (hPres1 redAIdx (by decide)).1 (hPres1 redUIdx (by decide)).1
      (hPres1 redPIdx (by decide)).1 (hPres1 redSIdx (by decide)).1
      (by omega) (by omega) (by omega) (by omega) (by omega) hyLtS with | intro st2 hst2 =>
    cases hDecM y with | intro tM htM =>
    have hHalt : (M.run tM (initCfg M.hAlpha M.start y)).state = M.accept \/
        (M.run tM (initCfg M.hAlpha M.start y)).state = M.reject := by
      cases htM.2 with | inl ha => exact Or.inl ha.1 | inr hr => exact Or.inr hr.1
    have htpOut2 : st2.tapes redOut = fun i => Fin.mk (initTape M.alphaSize M.hAlpha y i).val
        (Nat.lt_of_lt_of_le (initTape M.alphaSize M.hAlpha y i).isLt hLeA) := by
      rw [hst2.2.2.1]; funext i; apply Fin.ext; exact initTape_val_eq hA3 M.hAlpha y i
    have hSim := simDetTMProg_eval (S := S) (tTape := redOut) (tState := redState) M hLeA hLeQ (by decide) y (by omega)
      (fun j hj => Nat.lt_of_lt_of_le (htM.1 j hj) hComp.1) hHalt st2 (evalMProg_inSpace hst2.1).2
      hst2.2.1 htpOut2
    have hCond := EvalMProg.condTrue (pred := fun b => decide (b = boolSym hA3 true))
      (pT := .seq (emitDetTotalPairProg hA5) (simDetTMProg redOut redState M hLeA hLeQ))
      (pF := .write redState rejSym) hsp1
      (by rw [hSpec.1]; exact decide_eq_true rfl)
      (EvalMProg.seq hst2.1 hSim)
    refine Exists.intro _ (And.intro (EvalMProg.seq hst1.1 hCond) ?_)
    rw [read_write_self]
    cases htM.2 with
    | inl ha =>
      constructor
      . intro _; exact Exists.intro P.sigmaSize (Exists.intro P.qASize (Exists.intro P.qBSize
          (Exists.intro P.autA (Exists.intro P.autB (And.intro hxEq ha.2)))))
      . intro _; exact decide_eq_true (congrArg Fin.val ha.1)
    | inr hr =>
      constructor
      . intro h; exact False.elim (M.hAccRej ((Fin.ext (of_decide_eq_true h)).symm.trans hr.1))
      . intro hR
        cases hR with | intro s h1 => cases h1 with | intro qA h2 => cases h2 with | intro qB h3 =>
        cases h3 with | intro A h4 => cases h4 with | intro B h5 =>
        have heq := encodeMaxPlusPair_inj (hxEq.symm.trans h5.1); cases heq
        exact False.elim (hr.2 h5.2)

/-- Complexity-theoretic `Proposition 3.3`: reducing general Big-O (`BigOLang`) in polynomial space
    to the simplified Big-O problem (`SimplifiedBigOLang`) via `DomSubLang` and clamped determinization. -/
theorem prop3_3_pspace_reduction (hSimp : InPSPACE SimplifiedBigOLang) : InPSPACE BigOLang := by
  have hInter : InPSPACE (fun x => DomSubLang x /\ ReducedBigOLang x) :=
    inPSPACE_inter domSubLang_inPSPACE (reducedBigOLang_inPSPACE hSimp)
  have hEq : (fun x => DomSubLang x /\ ReducedBigOLang x) = BigOLang := by
    funext x; apply propext; constructor
    . intro h
      cases h.1 with | intro s h1 => cases h1 with | intro qA h2 => cases h2 with | intro qB h3 =>
      cases h3 with | intro A h4 => cases h4 with | intro B h5 =>
      cases h.2 with | intro s' h1' => cases h1' with | intro qA' h2' => cases h2' with | intro qB' h3' =>
      cases h3' with | intro A' h4' => cases h4' with | intro B' h5' =>
      have heq := encodeMaxPlusPair_inj (h5.1.symm.trans h5'.1); cases heq
      have hCl := prop3_3_clamp_equiv A B
      have hBig' : MaxPlusAutomaton.BigO (redA A) (redB (qASize := qA) B) :=
        (mem_simplifiedBigOLang_encode_iff hCl.1 hCl.2.1).mp h5'.2
      exact Exists.intro s (Exists.intro qA (Exists.intro qB
        (Exists.intro A (Exists.intro B (And.intro h5.1 (hCl.2.2.mpr (And.intro h5.2 hBig')))))))
    . intro h
      cases h with | intro s h1 => cases h1 with | intro qA h2 => cases h2 with | intro qB h3 =>
      cases h3 with | intro A h4 => cases h4 with | intro B h5 =>
      have hCl := prop3_3_clamp_equiv A B
      have hSplit := hCl.2.2.mp h5.2
      refine And.intro
        (Exists.intro s (Exists.intro qA (Exists.intro qB
          (Exists.intro A (Exists.intro B (And.intro h5.1 hSplit.1))))))
        (Exists.intro s (Exists.intro qA (Exists.intro qB
          (Exists.intro A (Exists.intro B (And.intro h5.1
            ((mem_simplifiedBigOLang_encode_iff hCl.1 hCl.2.1).mpr hSplit.2)))))))
  rw [<- hEq]; exact hInter

/-- Theorem 3.1 (Upper Bound): the general Big-O problem for max-plus automata lies in `PSPACE`. -/
theorem thm3_1_bigO_inPSPACE : InPSPACE BigOLang :=
  prop3_3_pspace_reduction thm3_2_simplified_bigO_inPSPACE

end PNP.DaviaudPT25


