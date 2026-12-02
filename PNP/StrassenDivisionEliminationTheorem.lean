/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.StrassenTruncatedSeriesInversionCore
import PNP.SchwartzZippelAndPITCore
import PNP.BerkowitzNC2DeterminantCore
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Strassen's Division-Elimination Theorem, Generic Shift Points, & Determinant Compilation

This module assembles `PNP.StrassenHomogenizationCore` and
`PNP.StrassenTruncatedSeriesInversionCore` into Volker Strassen's complete *Vermeidung von
Divisionen* theorem (*J. Reine Angew. Math.* 264:184–202, 1973,
`doi:10.1515/crll.1973.264.184`), together with generic point existence over infinite and
large finite fields, the sharp `𝔽₂` vs. `𝔽₃` small-field obstruction, and concrete applications:

1. **Full Division Elimination at Any Valid Shift Point (`Section 1`):**
   - Compiles any well-formed `DivArithCircuit F n` valid at an arbitrary shift point
     `a : Fin n → F` (`C.DefinedAtPoint a`) into a syntactically homogeneous shifted circuit
     `strassenShiftedHomogCircuit C a d` of size `≤ 3 * (d + 1)^2 * C.size`, then sums its
     `d + 1` homogeneous components and unshifts `X ↦ X - a` to yield
     `strassenElimDivAt C a d : ArithCircuit F n` (and its `IdealProofSystem.AlgCircuit` image).
   - Proves **`strassen_division_elimination_at_point`**: for EVERY field `F`, EVERY valid shift
     point `a`, and EVERY formal polynomial `f ∈ MvPolynomial (Fin n) F` of `totalDegree ≤ d`
     computed by `C` in `FractionRing (MvPolynomial (Fin n) F)`, `(strassenElimDivAt C a d).toMvPoly = f`
     identically with size `≤ 3 * (d + 1)^2 * C.size + d + 2 * n`.
2. **Schwartz–Zippel Generic Shift-Point Existence & Small-Field Obstruction (`Section 2`):**
   - Proves **`exists_generic_shift_point_grid`** and **`exists_generic_shift_point_infinite`**
     via `PNP.SchwartzZippelPIT.schwartz_zippel_nonzero_point_exists`, deducing
     **`strassen_division_elimination_infinite_field`** and
     **`strassen_division_elimination_large_finite_field`** (both for canonical denominators and
     for sharp reduced rational witnesses `ReducedRationalWitness`).
   - Proves **`f2_small_field_obstruction`**: over `𝔽₂ = ZMod 2`, `x² + x` is formally nonzero
     (`totalDegree = 2`) yet vanishes everywhere on `𝔽₂¹`, so the 4-gate rational circuit
     `(x² + x) / (x² + x)` equals `1` in `FractionRing` yet has zero valid shift points over `𝔽₂`,
     whereas over `𝔽₃ = ZMod 3` (`|𝔽₃| = 3 > 2`) it is valid at `a = 1` and compiles division-free.
3. **Concrete Rational-to-Division-Free Applications (`Section 3`):**
   - **Geometric Sum (`strassen_geom_sum_div_free`):** compiles an `O(log d)` repeated-squaring
     circuit with 1 division computing `(1 - X^{d+1}) / (1 - X)` into an explicit division-free
     circuit for `∑_{k=0}^d X^k`.
   - **Shifted Rational Cancellation (`strassen_shifted_cancel_div_free`):** compiles
     `((X - 1)² - 1) / X` (undefined at `0`!) around shift point `a = 1` into a division-free
     circuit computing `X - 2` globally (including at `x = 0`).
   - **Gaussian Elimination / Schur-Complement Determinant (`strassen_det_div_free_ub`):**
     builds an explicit `O(n^3)` division circuit `gaussianDetDivCircuit F n` computing `det(X)`
     via recursive Schur complements, proves it is valid at the identity matrix `I_n` over EVERY
     field `F` (including `𝔽₂`), and compiles it via Strassen's theorem into an explicit `O(n^5)`
     division-free circuit for `detPoly F n`, paired directly with `BerkowitzNC2DeterminantCore`.
-/

namespace PNP.StrassenDivisionEliminationTheorem

open scoped BigOperators Matrix
open MvPolynomial
open PNP.StrassenHomogenizationCore
open PNP.StrassenTruncatedSeriesInversionCore

private lemma ite_pos_m3 {α : Sort _} {c : Prop} {inst : Decidable c} (hc : c) {a b : α} :
    @ite α c inst a b = a := by
  cases inst with
  | isFalse h => exact absurd hc h
  | isTrue _ => rfl

private lemma ite_neg_m3 {α : Sort _} {c : Prop} {inst : Decidable c} (hc : ¬ c) {a b : α} :
    @ite α c inst a b = b := by
  cases inst with
  | isTrue h => exact absurd h hc
  | isFalse _ => rfl

private lemma getD_append_left_m3 {α : Type*} (l₁ l₂ : List α) (i : Nat) (d : α)
    (hi : i < l₁.length) : (l₁ ++ l₂).getD i d = l₁.getD i d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

private lemma getD_append_right_m3 {α : Type*} (l₁ l₂ : List α) (i : Nat) (d : α)
    (hi : l₁.length ≤ i) : (l₁ ++ l₂).getD i d = l₂.getD (i - l₁.length) d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_right hi]

/-! ## Section 1: Strassen's Division-Elimination Theorem at Any Valid Shift Point -/

/-- Sequential homogeneous gate compiler translating a `DivArithCircuit F n` around shift point
`a : Fin n → F` up to total degree `d` using at most `3 * (d + 1)^2` gates per input gate. -/
def strassenCompileDivGates {F : Type*} [Field F] {n : Nat} (a : Fin n → F) (d : Nat) :
    List (DivArithGate F n) →
      List F →
      List (HomogGate F n) →
      List (Fin (d + 1) → Nat) →
      List (HomogGate F n) × List (Fin (d + 1) → Nat)
  | [], _, outGs, wMap => (outGs, wMap)
  | .const c :: gs, pVals, outGs, wMap =>
    let base := outGs.length
    let layer : List (HomogGate F n) := List.ofFn fun k : Fin (d + 1) =>
      if k.val = 0 then .const c else .zeroDeg k.val
    strassenCompileDivGates a d gs (pVals ++ [c]) (outGs ++ layer)
      (wMap ++ [(fun k : Fin (d + 1) => base + k.val)])
  | .var j :: gs, pVals, outGs, wMap =>
    let base := outGs.length
    let layer : List (HomogGate F n) := List.ofFn fun k : Fin (d + 1) =>
      if k.val = 0 then .const (a j)
      else if k.val = 1 then .var j
      else .zeroDeg k.val
    strassenCompileDivGates a d gs (pVals ++ [a j]) (outGs ++ layer)
      (wMap ++ [(fun k : Fin (d + 1) => base + k.val)])
  | .add u v :: gs, pVals, outGs, wMap =>
    let base := outGs.length
    let wu := wMap.getD u (fun _ => 0)
    let wv := wMap.getD v (fun _ => 0)
    let layer : List (HomogGate F n) := List.ofFn fun k : Fin (d + 1) => .add (wu k) (wv k)
    strassenCompileDivGates a d gs (pVals ++ [pVals.getD u 0 + pVals.getD v 0])
      (outGs ++ layer) (wMap ++ [(fun k : Fin (d + 1) => base + k.val)])
  | .sub u v :: gs, pVals, outGs, wMap =>
    let base := outGs.length
    let wu := wMap.getD u (fun _ => 0)
    let wv := wMap.getD v (fun _ => 0)
    let layer : List (HomogGate F n) := List.ofFn fun k : Fin (d + 1) => .sub (wu k) (wv k)
    strassenCompileDivGates a d gs (pVals ++ [pVals.getD u 0 - pVals.getD v 0])
      (outGs ++ layer) (wMap ++ [(fun k : Fin (d + 1) => base + k.val)])
  | .mul u v :: gs, pVals, outGs, wMap =>
    let wu := wMap.getD u (fun _ => 0)
    let wv := wMap.getD v (fun _ => 0)
    let (outGs', wOut) := emitTruncMulHomog d wu wv outGs
    strassenCompileDivGates a d gs (pVals ++ [pVals.getD u 0 * pVals.getD v 0])
      outGs' (wMap ++ [wOut])
  | .div u v :: gs, pVals, outGs, wMap =>
    let c := pVals.getD v 0
    let wu := wMap.getD u (fun _ => 0)
    let wv := wMap.getD v (fun _ => 0)
    let (outGs', wOut) := emitTruncDivHomog d c wu wv outGs
    strassenCompileDivGates a d gs (pVals ++ [pVals.getD u 0 / c])
      outGs' (wMap ++ [wOut])

/-- Shifted multi-output syntactically homogeneous circuit produced by Strassen's compiler
around point `a : Fin n → F` up to degree `d`. -/
def strassenShiftedHomogCircuit {F : Type*} [Field F] {n : Nat}
    (C : DivArithCircuit F n) (a : Fin n → F) (d : Nat) : HomogMultiCircuit F n (d + 1) :=
  let (gs, wMap) := strassenCompileDivGates a d C.gates [] [] []
  { gates := gs
    outs := wMap.getD C.out (fun _ => 0)
    outDegs := fun k => k.val }

/-- Complete Strassen division-elimination compiler at shift point `a`: compiles shifted
homogeneous components, sums degrees `0..d`, and unshifts `X ↦ X - a`. -/
def strassenElimDivAt {F : Type*} [Field F] {n : Nat}
    (C : DivArithCircuit F n) (a : Fin n → F) (d : Nat) : ArithCircuit F n :=
  shiftArithCircuit (-a) (strassenShiftedHomogCircuit C a d).sumOutputsToArith

private lemma homogComp_X_add_C {F : Type*} [CommRing F] {n : Nat}
    (j : Fin n) (c : F) (k : Nat) :
    homogComp k (MvPolynomial.X j + MvPolynomial.C c : MvPolynomial (Fin n) F) =
      if k = 0 then MvPolynomial.C c
      else if k = 1 then MvPolynomial.X j
      else 0 := by
  rw [homogComp_add, homogComp_X, homogComp_C]
  split_ifs with h0 h1 <;> simp_all

private lemma truncMul_comp_zero_C {F : Type*} [CommRing F] {n d : Nat}
    {u v : TruncSeries F n d} {cu cv : F}
    (hu : u.comp 0 = MvPolynomial.C cu) (hv : v.comp 0 = MvPolynomial.C cv) :
    (u * v).comp 0 = MvPolynomial.C (cu * cv) := by
  rw [TruncSeries.comp_mul]
  simp only [Fin.val_zero, Nat.zero_add, Finset.sum_range_one, Nat.sub_zero]
  have h0 : (⟨min 0 d, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩ : Fin (d + 1)) = 0 :=
    Fin.ext (Nat.zero_min d)
  simp only [h0, hu, hv, map_mul]

private lemma strassenCompileDivGates_spec {F : Type*} [Field F] [DecidableEq F] {n : Nat}
    (a : Fin n → F) (d : Nat) :
    ∀ (gs : List (DivArithGate F n))
      (pVals : List F)
      (fVals : List (FractionRing (MvPolynomial (Fin n) F)))
      (outGs : List (HomogGate F n))
      (wMap : List (Fin (d + 1) → Nat))
      (pFinal : List F)
      (fFinal : List (FractionRing (MvPolynomial (Fin n) F))),
      pVals.length = fVals.length →
      wMap.length = fVals.length →
      homogGatesValid [] outGs = true →
      (∀ i < fVals.length,
        ∃ hr : DefinedAtOriginFrac (shiftFracEquiv a (fVals.getD i 0)),
          (truncFrac d (shiftFracEquiv a (fVals.getD i 0)) hr).comp 0 =
            MvPolynomial.C (pVals.getD i 0) ∧
          ∀ k : Fin (d + 1),
            wMap.getD i (fun _ => 0) k < outGs.length ∧
            (evalHomogDegs [] outGs).getD (wMap.getD i (fun _ => 0) k) 0 = k.val ∧
            (evalHomogGates MvPolynomial.C MvPolynomial.X [] outGs).getD
                (wMap.getD i (fun _ => 0) k) 0 =
              (truncFrac d (shiftFracEquiv a (fVals.getD i 0)) hr).comp k) →
      divArithGatesValid fVals.length gs = true →
      evalPointWires? a pVals gs = some pFinal →
      evalFracWires? fVals gs = some fFinal →
      let res := strassenCompileDivGates a d gs pVals outGs wMap
      ∃ ext : List (HomogGate F n),
        res.1 = outGs ++ ext ∧
        ext.length ≤ 3 * (d + 1) ^ 2 * gs.length ∧
        homogGatesValid [] res.1 = true ∧
        res.2.length = fFinal.length ∧
        ∀ i < fFinal.length,
          ∃ hr : DefinedAtOriginFrac (shiftFracEquiv a (fFinal.getD i 0)),
            (truncFrac d (shiftFracEquiv a (fFinal.getD i 0)) hr).comp 0 =
              MvPolynomial.C (pFinal.getD i 0) ∧
            ∀ k : Fin (d + 1),
              res.2.getD i (fun _ => 0) k < res.1.length ∧
              (evalHomogDegs [] res.1).getD (res.2.getD i (fun _ => 0) k) 0 = k.val ∧
              (evalHomogGates MvPolynomial.C MvPolynomial.X [] res.1).getD
                  (res.2.getD i (fun _ => 0) k) 0 =
                (truncFrac d (shiftFracEquiv a (fFinal.getD i 0)) hr).comp k
  | [], pVals, fVals, outGs, wMap, pFinal, fFinal, _, hwLen, hval, hinv, _, hpt, hf => by
    simp only [evalPointWires?, Option.some.injEq] at hpt
    simp only [evalFracWires?, Option.some.injEq] at hf
    subst hpt; subst hf
    exact ⟨[], by simp [strassenCompileDivGates], by simp, hval, hwLen, hinv⟩
  | g :: gs, pVals, fVals, outGs, wMap, pFinal, fFinal, hpLen, hwLen, hval, hinv, hgval, hpt, hf => by
    simp only [divArithGatesValid, Bool.and_eq_true] at hgval
    have d1_le : d + 1 ≤ 3 * (d + 1) ^ 2 := by nlinarith
    have sq_le : (d + 1) ^ 2 ≤ 3 * (d + 1) ^ 2 := by nlinarith
    have stepWire : ∀ (vp : F) (vf : FractionRing (MvPolynomial (Fin n) F))
        (ext1 : List (HomogGate F n)) (wNew : Fin (d + 1) → Nat)
        (hrNew : DefinedAtOriginFrac (shiftFracEquiv a vf)),
        ext1.length ≤ 3 * (d + 1) ^ 2 →
        homogGatesValid [] (outGs ++ ext1) = true →
        (truncFrac d (shiftFracEquiv a vf) hrNew).comp 0 = MvPolynomial.C vp →
        (∀ k : Fin (d + 1),
          wNew k < (outGs ++ ext1).length ∧
          (evalHomogDegs [] (outGs ++ ext1)).getD (wNew k) 0 = k.val ∧
          (evalHomogGates MvPolynomial.C MvPolynomial.X [] (outGs ++ ext1)).getD (wNew k) 0 =
            (truncFrac d (shiftFracEquiv a vf) hrNew).comp k) →
        evalPointWires? a (pVals ++ [vp]) gs = some pFinal →
        evalFracWires? (fVals ++ [vf]) gs = some fFinal →
        let res := strassenCompileDivGates a d gs (pVals ++ [vp]) (outGs ++ ext1) (wMap ++ [wNew])
        ∃ ext : List (HomogGate F n),
          res.1 = outGs ++ ext ∧
          ext.length ≤ 3 * (d + 1) ^ 2 * (g :: gs).length ∧
          homogGatesValid [] res.1 = true ∧
          res.2.length = fFinal.length ∧
          ∀ i < fFinal.length,
            ∃ hr : DefinedAtOriginFrac (shiftFracEquiv a (fFinal.getD i 0)),
              (truncFrac d (shiftFracEquiv a (fFinal.getD i 0)) hr).comp 0 =
                MvPolynomial.C (pFinal.getD i 0) ∧
              ∀ k : Fin (d + 1),
                res.2.getD i (fun _ => 0) k < res.1.length ∧
                (evalHomogDegs [] res.1).getD (res.2.getD i (fun _ => 0) k) 0 = k.val ∧
                (evalHomogGates MvPolynomial.C MvPolynomial.X [] res.1).getD
                    (res.2.getD i (fun _ => 0) k) 0 =
                  (truncFrac d (shiftFracEquiv a (fFinal.getD i 0)) hr).comp k := by
      intro vp vf ext1 wNew hrNew hlen1 hval1 hc0New hwNew hpt' hf'
      have hinv1 : ∀ i < (fVals ++ [vf]).length,
          ∃ hr : DefinedAtOriginFrac (shiftFracEquiv a ((fVals ++ [vf]).getD i 0)),
            (truncFrac d (shiftFracEquiv a ((fVals ++ [vf]).getD i 0)) hr).comp 0 =
              MvPolynomial.C ((pVals ++ [vp]).getD i 0) ∧
            ∀ k : Fin (d + 1),
              (wMap ++ [wNew]).getD i (fun _ => 0) k < (outGs ++ ext1).length ∧
              (evalHomogDegs [] (outGs ++ ext1)).getD
                  ((wMap ++ [wNew]).getD i (fun _ => 0) k) 0 = k.val ∧
              (evalHomogGates MvPolynomial.C MvPolynomial.X [] (outGs ++ ext1)).getD
                  ((wMap ++ [wNew]).getD i (fun _ => 0) k) 0 =
                (truncFrac d (shiftFracEquiv a ((fVals ++ [vf]).getD i 0)) hr).comp k := by
        intro i hi
        by_cases hlt : i < fVals.length
        · rw [getD_append_left_m3 fVals _ i 0 hlt,
            getD_append_left_m3 pVals _ i 0 (by omega),
            getD_append_left_m3 wMap _ i _ (by omega)]
          obtain ⟨hri, hc0i, hwi⟩ := hinv i hlt
          refine ⟨hri, hc0i, fun k => ?_⟩
          have hwik := hwi k
          refine ⟨by rw [List.length_append]; have := hwik.1; omega, ?_, ?_⟩
          · rw [evalHomogDegs_append, evalHomogDegs_prefix_getD _ _ (by
              simp [evalHomogDegs_length]; exact hwik.1)]
            exact hwik.2.1
          · rw [evalHomogGates_append, evalHomogGates_prefix_getD MvPolynomial.C MvPolynomial.X _
              ext1 (by rw [evalHomogGates_length]; simp; exact hwik.1)]
            exact hwik.2.2
        · have hieq : i = fVals.length := by simp at hi; omega
          subst hieq
          rw [getD_append_right_m3 fVals _ _ 0 le_rfl,
            getD_append_right_m3 pVals _ _ 0 (by omega),
            getD_append_right_m3 wMap _ _ _ (by omega),
            hpLen, hwLen, Nat.sub_self]
          exact ⟨hrNew, hc0New, hwNew⟩
      obtain ⟨extT, heqT, hlenT, hvalT, hwlenT, hinvT⟩ :=
        strassenCompileDivGates_spec a d gs (pVals ++ [vp]) (fVals ++ [vf])
          (outGs ++ ext1) (wMap ++ [wNew]) pFinal fFinal
          (by simp [hpLen]) (by simp [hwLen]) hval1 hinv1
          (by simpa [List.length_append] using hgval.2) hpt' hf'
      refine ⟨ext1 ++ extT, by rw [heqT, List.append_assoc], ?_, hvalT, hwlenT, hinvT⟩
      simp only [List.length_append, List.length_cons]
      nlinarith
    cases g with
    | const c =>
      let layer : List (HomogGate F n) := List.ofFn fun k : Fin (d + 1) =>
        if k.val = 0 then .const c else .zeroDeg k.val
      have hlval : ∀ (j : Nat) (hj : j < layer.length),
          (layer[j]'hj).valid (evalHomogDegs [] outGs) = true := by
        intro j hj; simp only [layer, List.getElem_ofFn]; split_ifs <;> rfl
      obtain ⟨hval1, hdeg1, hev1⟩ := evalHomogLayer_spec outGs layer hval hlval
      have hsh : shiftFracEquiv a (algebraMap (MvPolynomial (Fin n) F) _ (MvPolynomial.C c)) =
          algebraMap (MvPolynomial (Fin n) F) _ (MvPolynomial.C c) := by
        rw [shiftFracEquiv_algebraMap, shiftPoly_C]
      have hr : DefinedAtOriginFrac
          (shiftFracEquiv a (algebraMap (MvPolynomial (Fin n) F) _ (MvPolynomial.C c))) := by
        rw [hsh]; exact definedAtOriginFrac_algebraMap _
      have htr : truncFrac d _ hr = truncPolyHom d (MvPolynomial.C c) := by
        have hr' : DefinedAtOriginFrac
            (algebraMap (MvPolynomial (Fin n) F) _ (MvPolynomial.C c)) :=
          definedAtOriginFrac_algebraMap _
        rw [truncFrac_eq_pair hr (p := MvPolynomial.C c) (q := 1) (by simp) (by rw [hsh]; simp)]
        rw [← truncFrac_eq_pair hr' (p := MvPolynomial.C c) (q := 1) (by simp) (by simp)]
        exact truncFrac_algebraMap _ hr'
      exact stepWire c _ layer (fun k : Fin (d + 1) => outGs.length + k.val) hr
        (by simp [layer]; omega) hval1 (by rw [htr]; simp [trunc_C, truncC])
        (fun k => by
          have hk : k.val < layer.length := by simp [layer, k.isLt]
          refine ⟨by rw [List.length_append]; omega, ?_, ?_⟩
          · rw [hdeg1 k.val hk]; simp only [layer, List.getElem_ofFn]
            split_ifs with h0 <;> simp [HomogGate.degStep, h0]
          · rw [hev1 k.val hk, htr]; simp only [layer, List.getElem_ofFn, trunc_C, truncC]
            split_ifs <;> simp [evalHomogGate])
        hpt hf
    | var j =>
      let layer : List (HomogGate F n) := List.ofFn fun k : Fin (d + 1) =>
        if k.val = 0 then .const (a j)
        else if k.val = 1 then .var j
        else .zeroDeg k.val
      have hlval : ∀ (idx : Nat) (hidx : idx < layer.length),
          (layer[idx]'hidx).valid (evalHomogDegs [] outGs) = true := by
        intro idx hidx; simp only [layer, List.getElem_ofFn]; split_ifs <;> rfl
      obtain ⟨hval1, hdeg1, hev1⟩ := evalHomogLayer_spec outGs layer hval hlval
      let pX : MvPolynomial (Fin n) F := MvPolynomial.X j + MvPolynomial.C (a j)
      have hsh : shiftFracEquiv a (algebraMap (MvPolynomial (Fin n) F) _ (MvPolynomial.X j)) =
          algebraMap (MvPolynomial (Fin n) F) _ pX := by
        rw [shiftFracEquiv_algebraMap, shiftPoly_X]
      have hr : DefinedAtOriginFrac
          (shiftFracEquiv a (algebraMap (MvPolynomial (Fin n) F) _ (MvPolynomial.X j))) := by
        rw [hsh]; exact definedAtOriginFrac_algebraMap _
      have htr : truncFrac d _ hr = truncPolyHom d pX := by
        have hr' := definedAtOriginFrac_algebraMap pX
        rw [truncFrac_eq_pair hr (p := pX) (q := 1) (by simp) (by rw [hsh]; simp)]
        rw [← truncFrac_eq_pair hr' (p := pX) (q := 1) (by simp) (by simp)]
        exact truncFrac_algebraMap _ hr'
      exact stepWire (a j) _ layer (fun k : Fin (d + 1) => outGs.length + k.val) hr
        (by simp [layer]; omega) hval1
        (by
          rw [htr]
          change homogComp 0 (MvPolynomial.X j + MvPolynomial.C (a j)) = _
          rw [homogComp_X_add_C]; simp)
        (fun k => by
          have hk : k.val < layer.length := by simp [layer, k.isLt]
          refine ⟨by rw [List.length_append]; omega, ?_, ?_⟩
          · rw [hdeg1 k.val hk]; simp only [layer, List.getElem_ofFn]
            split_ifs with h0 h1
            · simp [HomogGate.degStep, h0]
            · simp [HomogGate.degStep, h1]
            · simp [HomogGate.degStep]
          · rw [hev1 k.val hk, htr]
            change evalHomogGate MvPolynomial.C MvPolynomial.X _ (layer[k.val]'hk) =
              homogComp k.val pX
            simp only [layer, List.getElem_ofFn, pX, homogComp_X_add_C]
            split_ifs <;> simp [evalHomogGate])
        hpt hf
    | add u v =>
      simp only [DivArithGate.valid, Bool.and_eq_true, decide_eq_true_eq] at hgval
      obtain ⟨hru, hc0u, hwu⟩ := hinv u hgval.1.1
      obtain ⟨hrv, hc0v, hwv⟩ := hinv v hgval.1.2
      obtain ⟨hrAdd, htrAdd⟩ := truncFrac_add (d := d) hru hrv
      have hsh : shiftFracEquiv a (fVals.getD u 0 + fVals.getD v 0) =
          shiftFracEquiv a (fVals.getD u 0) + shiftFracEquiv a (fVals.getD v 0) :=
        map_add (shiftFracEquiv a) _ _
      have hr : DefinedAtOriginFrac (shiftFracEquiv a (fVals.getD u 0 + fVals.getD v 0)) := by
        rw [hsh]; exact hrAdd
      have htr : truncFrac d _ hr =
          truncFrac d (shiftFracEquiv a (fVals.getD u 0)) hru +
            truncFrac d (shiftFracEquiv a (fVals.getD v 0)) hrv := by
        rw [← htrAdd]
        obtain ⟨p, q, hq, heq⟩ := hrAdd
        rw [truncFrac_eq_pair hr hq (hsh.trans heq),
          truncFrac_eq_pair ⟨p, q, hq, heq⟩ hq heq]
      let wu := wMap.getD u (fun _ => 0)
      let wv := wMap.getD v (fun _ => 0)
      let layer : List (HomogGate F n) := List.ofFn fun k : Fin (d + 1) => .add (wu k) (wv k)
      have hdl : (evalHomogDegs [] outGs).length = outGs.length := by simp [evalHomogDegs_length]
      have hlval : ∀ (idx : Nat) (hidx : idx < layer.length),
          (layer[idx]'hidx).valid (evalHomogDegs [] outGs) = true := by
        intro idx hidx
        simp only [layer, List.getElem_ofFn, HomogGate.valid, Bool.and_eq_true,
          decide_eq_true_eq, hdl]
        have hu := hwu ⟨idx, by simpa [layer] using hidx⟩
        have hv := hwv ⟨idx, by simpa [layer] using hidx⟩
        exact ⟨⟨hu.1, hv.1⟩, hu.2.1.trans hv.2.1.symm⟩
      obtain ⟨hval1, hdeg1, hev1⟩ := evalHomogLayer_spec outGs layer hval hlval
      exact stepWire _ _ layer (fun k : Fin (d + 1) => outGs.length + k.val) hr
        (by simp [layer]; omega) hval1
        (by rw [htr, TruncSeries.comp_add, hc0u, hc0v, map_add])
        (fun k => by
          have hk : k.val < layer.length := by simp [layer, k.isLt]
          refine ⟨by rw [List.length_append]; omega, ?_, ?_⟩
          · rw [hdeg1 k.val hk]; simp only [layer, List.getElem_ofFn, HomogGate.degStep]
            exact (hwu k).2.1
          · rw [hev1 k.val hk, htr, TruncSeries.comp_add]
            simp only [layer, List.getElem_ofFn, evalHomogGate]
            rw [(hwu k).2.2, (hwv k).2.2])
        hpt hf
    | sub u v =>
      simp only [DivArithGate.valid, Bool.and_eq_true, decide_eq_true_eq] at hgval
      obtain ⟨hru, hc0u, hwu⟩ := hinv u hgval.1.1
      obtain ⟨hrv, hc0v, hwv⟩ := hinv v hgval.1.2
      obtain ⟨hrSub, htrSub⟩ := truncFrac_sub (d := d) hru hrv
      have hsh : shiftFracEquiv a (fVals.getD u 0 - fVals.getD v 0) =
          shiftFracEquiv a (fVals.getD u 0) - shiftFracEquiv a (fVals.getD v 0) :=
        map_sub (shiftFracEquiv a) _ _
      have hr : DefinedAtOriginFrac (shiftFracEquiv a (fVals.getD u 0 - fVals.getD v 0)) := by
        rw [hsh]; exact hrSub
      have htr : truncFrac d _ hr =
          truncFrac d (shiftFracEquiv a (fVals.getD u 0)) hru -
            truncFrac d (shiftFracEquiv a (fVals.getD v 0)) hrv := by
        rw [← htrSub]
        obtain ⟨p, q, hq, heq⟩ := hrSub
        rw [truncFrac_eq_pair hr hq (hsh.trans heq),
          truncFrac_eq_pair ⟨p, q, hq, heq⟩ hq heq]
      let wu := wMap.getD u (fun _ => 0)
      let wv := wMap.getD v (fun _ => 0)
      let layer : List (HomogGate F n) := List.ofFn fun k : Fin (d + 1) => .sub (wu k) (wv k)
      have hdl : (evalHomogDegs [] outGs).length = outGs.length := by simp [evalHomogDegs_length]
      have hlval : ∀ (idx : Nat) (hidx : idx < layer.length),
          (layer[idx]'hidx).valid (evalHomogDegs [] outGs) = true := by
        intro idx hidx
        simp only [layer, List.getElem_ofFn, HomogGate.valid, Bool.and_eq_true,
          decide_eq_true_eq, hdl]
        have hu := hwu ⟨idx, by simpa [layer] using hidx⟩
        have hv := hwv ⟨idx, by simpa [layer] using hidx⟩
        exact ⟨⟨hu.1, hv.1⟩, hu.2.1.trans hv.2.1.symm⟩
      obtain ⟨hval1, hdeg1, hev1⟩ := evalHomogLayer_spec outGs layer hval hlval
      exact stepWire _ _ layer (fun k : Fin (d + 1) => outGs.length + k.val) hr
        (by simp [layer]; omega) hval1
        (by rw [htr, TruncSeries.comp_sub, hc0u, hc0v, map_sub])
        (fun k => by
          have hk : k.val < layer.length := by simp [layer, k.isLt]
          refine ⟨by rw [List.length_append]; omega, ?_, ?_⟩
          · rw [hdeg1 k.val hk]; simp only [layer, List.getElem_ofFn, HomogGate.degStep]
            exact (hwu k).2.1
          · rw [hev1 k.val hk, htr, TruncSeries.comp_sub]
            simp only [layer, List.getElem_ofFn, evalHomogGate]
            rw [(hwu k).2.2, (hwv k).2.2])
        hpt hf
    | mul u v =>
      simp only [DivArithGate.valid, Bool.and_eq_true, decide_eq_true_eq] at hgval
      obtain ⟨hru, hc0u, hwu⟩ := hinv u hgval.1.1
      obtain ⟨hrv, hc0v, hwv⟩ := hinv v hgval.1.2
      obtain ⟨hrMul, htrMul⟩ := truncFrac_mul (d := d) hru hrv
      have hsh : shiftFracEquiv a (fVals.getD u 0 * fVals.getD v 0) =
          shiftFracEquiv a (fVals.getD u 0) * shiftFracEquiv a (fVals.getD v 0) :=
        map_mul (shiftFracEquiv a) _ _
      have hr : DefinedAtOriginFrac (shiftFracEquiv a (fVals.getD u 0 * fVals.getD v 0)) := by
        rw [hsh]; exact hrMul
      have htr : truncFrac d _ hr =
          truncFrac d (shiftFracEquiv a (fVals.getD u 0)) hru *
            truncFrac d (shiftFracEquiv a (fVals.getD v 0)) hrv := by
        rw [← htrMul]
        obtain ⟨p, q, hq, heq⟩ := hrMul
        rw [truncFrac_eq_pair hr hq (hsh.trans heq),
          truncFrac_eq_pair ⟨p, q, hq, heq⟩ hq heq]
      let wu := wMap.getD u (fun _ => 0)
      let wv := wMap.getD v (fun _ => 0)
      obtain ⟨extM, heqM, hlenM, hvalM, hdegM, hevM⟩ :=
        emitTruncMulHomog_spec d wu wv outGs hval
          (fun j => ⟨(hwu j).1, (hwu j).2.1⟩)
          (fun j => ⟨(hwv j).1, (hwv j).2.1⟩)
      set resM := emitTruncMulHomog d wu wv outGs
      have hstep := stepWire _ _ extM resM.2 hr (by omega) (heqM ▸ hvalM)
        (by rw [htr]; exact truncMul_comp_zero_C hc0u hc0v)
        (fun k => by
          refine ⟨heqM ▸ (hdegM k).1, heqM ▸ (hdegM k).2, ?_⟩
          rw [← heqM, hevM k, htr, TruncSeries.comp_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [(hwu _).2.2, (hwv _).2.2])
        hpt hf
      dsimp only [strassenCompileDivGates]
      rw [show (emitTruncMulHomog d (wMap.getD u (fun _ => 0)) (wMap.getD v (fun _ => 0)) outGs).1 =
          outGs ++ extM from heqM]
      exact hstep
    | div u v =>
      simp only [DivArithGate.valid, Bool.and_eq_true, decide_eq_true_eq] at hgval
      dsimp only [evalPointWires?] at hpt
      by_cases hd0 : pVals.getD v 0 = 0
      · rw [ite_pos_m3 hd0] at hpt; cases hpt
      · rw [ite_neg_m3 hd0] at hpt
        dsimp only [evalFracWires?] at hf
        by_cases hfd0 : fVals.getD v 0 = 0
        · rw [ite_pos_m3 hfd0] at hf; cases hf
        · rw [ite_neg_m3 hfd0] at hf
          obtain ⟨hru, hc0u, hwu⟩ := hinv u hgval.1.1
          obtain ⟨hrv, hc0v, hwv⟩ := hinv v hgval.1.2
          let c := pVals.getD v 0
          obtain ⟨hrDiv, htrDiv⟩ := truncFrac_div (d := d) hru hrv hc0v hd0
          have hsh : shiftFracEquiv a (fVals.getD u 0 / fVals.getD v 0) =
              shiftFracEquiv a (fVals.getD u 0) / shiftFracEquiv a (fVals.getD v 0) :=
            map_div₀ (shiftFracEquiv a) _ _
          have hr : DefinedAtOriginFrac (shiftFracEquiv a (fVals.getD u 0 / fVals.getD v 0)) := by
            rw [hsh]; exact hrDiv
          have htr : truncFrac d _ hr =
              truncFrac d (shiftFracEquiv a (fVals.getD u 0)) hru *
                seriesInv d c (truncFrac d (shiftFracEquiv a (fVals.getD v 0)) hrv) := by
            rw [← htrDiv]
            obtain ⟨p, q, hq, heq⟩ := hrDiv
            rw [truncFrac_eq_pair hr hq (hsh.trans heq),
              truncFrac_eq_pair ⟨p, q, hq, heq⟩ hq heq]
          let wu := wMap.getD u (fun _ => 0)
          let wv := wMap.getD v (fun _ => 0)
          obtain ⟨extD, heqD, hlenD, hvalD, hinvD⟩ :=
            emitTruncDivHomog_spec d c
              (truncFrac d (shiftFracEquiv a (fVals.getD u 0)) hru)
              (truncFrac d (shiftFracEquiv a (fVals.getD v 0)) hrv)
              wu wv outGs hval hwu hwv
          set resD := emitTruncDivHomog d c wu wv outGs
          have hc0New : (truncFrac d _ hr).comp 0 = MvPolynomial.C (pVals.getD u 0 / c) := by
            rw [htr, truncMul_comp_zero_C hc0u (seriesInv_comp_zero c _), div_eq_mul_inv]
          have hstep := stepWire (pVals.getD u 0 / c) (fVals.getD u 0 / fVals.getD v 0)
            extD resD.2 hr hlenD (heqD ▸ hvalD) hc0New
            (fun k => by
              refine ⟨heqD ▸ (hinvD k).1, heqD ▸ (hinvD k).2.1, ?_⟩
              rw [← heqD, (hinvD k).2.2, htr])
            hpt hf
          dsimp only [strassenCompileDivGates]
          rw [show (emitTruncDivHomog d (pVals.getD v 0) (wMap.getD u (fun _ => 0))
              (wMap.getD v (fun _ => 0)) outGs).1 = outGs ++ extD from heqD]
          exact hstep

/-- Shifted homogeneous compilation theorem: `strassenShiftedHomogCircuit C a d` is a well-formed
syntactically homogeneous multi-output circuit of size `≤ 3 * (d + 1)^2 * C.size` computing all
shifted homogeneous components `homogComp k (shiftPoly a f)` whenever `C` computes `f`. -/
theorem strassenShiftedHomogCircuit_spec {F : Type*} [Field F] [DecidableEq F] {n : Nat}
    (C : DivArithCircuit F n) (a : Fin n → F) (d : Nat)
    (hWF : C.WellFormed = true) (hDef : C.DefinedAtPoint a) :
    let H := strassenShiftedHomogCircuit C a d
    H.WellFormed = true ∧
    H.size ≤ 3 * (d + 1) ^ 2 * C.size ∧
    ∀ f : MvPolynomial (Fin n) F,
      C.evalFrac? = some (algebraMap (MvPolynomial (Fin n) F) _ f) →
      ∀ k : Fin (d + 1), H.evalOut k = homogComp k.val (shiftPoly a f) := by
  simp only [DivArithCircuit.WellFormed, Bool.and_eq_true, decide_eq_true_eq] at hWF
  simp only [DivArithCircuit.DefinedAtPoint, DivArithCircuit.evalPoint?, Option.isSome_map,
    Option.isSome_iff_exists] at hDef
  obtain ⟨pFinal, hpt⟩ := hDef
  obtain ⟨fFinal, hf, hfl, hpl, _, _, _⟩ :=
    evalPointWires?_to_evalFracWires? a C.gates [] [] [] pFinal rfl rfl
      (fun _ h => nomatch h) hWF.1 hpt
  obtain ⟨ext, heq, hlen, hval, _, hinv⟩ :=
    strassenCompileDivGates_spec a d C.gates [] [] [] [] pFinal fFinal rfl rfl rfl
      (fun _ h => nomatch h) hWF.1 hpt hf
  set H := strassenShiftedHomogCircuit C a d
  have hgs : H.gates = ext := by simpa [H, strassenShiftedHomogCircuit] using heq
  have houtLt : C.out < fFinal.length := by rw [hfl, hpl]; simpa using hWF.2
  obtain ⟨hrOut, _, hwOut⟩ := hinv C.out houtLt
  have hHWF : H.WellFormed = true := by
    simp only [HomogMultiCircuit.WellFormed, Bool.and_eq_true, List.all_eq_true,
      List.mem_finRange, true_implies, decide_eq_true_eq]
    exact ⟨hval, fun k => ⟨(hwOut k).1, (hwOut k).2.1⟩⟩
  refine ⟨hHWF, by simpa [HomogMultiCircuit.size, DivArithCircuit.size, hgs] using hlen,
    fun f hC k => ?_⟩
  simp only [DivArithCircuit.evalFrac?, hf, Option.map_some, Option.some.injEq] at hC
  have hev := (hwOut k).2.2
  have hsh : shiftFracEquiv a (fFinal.getD C.out 0) =
      algebraMap (MvPolynomial (Fin n) F) _ (shiftPoly a f) := by
    rw [hC, shiftFracEquiv_algebraMap]
  have htr : truncFrac d (shiftFracEquiv a (fFinal.getD C.out 0)) hrOut =
      truncPolyHom d (shiftPoly a f) := by
    have hr' := definedAtOriginFrac_algebraMap (shiftPoly a f)
    rw [truncFrac_eq_pair hrOut (p := shiftPoly a f) (q := 1) (by simp) (by rw [hsh]; simp)]
    rw [← truncFrac_eq_pair hr' (p := shiftPoly a f) (q := 1) (by simp) (by simp)]
    exact truncFrac_algebraMap _ hr'
  change (evalHomogGates MvPolynomial.C MvPolynomial.X [] H.gates).getD (H.outs k) 0 = _
  dsimp only [H, strassenShiftedHomogCircuit]
  rw [hev, htr]
  rfl

/-- **Strassen's Division-Elimination Theorem at Any Valid Shift Point
(`strassen_division_elimination_at_point`):**
For EVERY field `F`, EVERY well-formed arithmetic circuit with division `C : DivArithCircuit F n`
valid at shift point `a : Fin n → F` (`C.DefinedAtPoint a`), and EVERY degree bound `d`:
1. `C' := strassenElimDivAt C a d` is a well-formed division-free `ArithCircuit F n`,
2. `C'.size ≤ 3 * (d + 1)^2 * C.size + d + 2 * n` (and `≤ 3 * (d + 1)^2 * (C.size + n + 1)`),
3. Whenever `C` formally computes `f ∈ MvPolynomial (Fin n) F` (`C.evalFrac? = some (algebraMap f)`)
   of total degree `≤ d`, `C'.toMvPoly = f` identically in `MvPolynomial (Fin n) F` and
   `C'.eval x = MvPolynomial.eval x f` at every point `x : Fin n → F`. -/
theorem strassen_division_elimination_at_point {F : Type*} [Field F] [DecidableEq F] {n : Nat}
    (C : DivArithCircuit F n) (a : Fin n → F) (d : Nat)
    (hWF : C.WellFormed = true) (hDef : C.DefinedAtPoint a) :
    let C' := strassenElimDivAt C a d
    C'.WellFormed = true ∧
    C'.size ≤ 3 * (d + 1) ^ 2 * C.size + d + 2 * n ∧
    C'.size ≤ 3 * (d + 1) ^ 2 * (C.size + n + 1) ∧
    ∀ f : MvPolynomial (Fin n) F,
      f.totalDegree ≤ d →
      C.evalFrac? = some (algebraMap (MvPolynomial (Fin n) F) _ f) →
      C'.toMvPoly = f ∧ ∀ x : Fin n → F, C'.eval x = MvPolynomial.eval x f := by
  obtain ⟨hHWF, hHsize, hHout⟩ := strassenShiftedHomogCircuit_spec C a d hWF hDef
  set H := strassenShiftedHomogCircuit C a d
  obtain ⟨hSWF, hSsize, hSpoly⟩ := H.sumOutputsToArith_spec hHWF
  obtain ⟨hUWF, hUsize, hUpoly⟩ := shiftArithCircuit_spec (-a) H.sumOutputsToArith hSWF
  have hbd1 : (strassenElimDivAt C a d).size ≤ 3 * (d + 1) ^ 2 * C.size + d + 2 * n := by
    change (shiftArithCircuit (-a) H.sumOutputsToArith).size ≤ _
    omega
  have hbd2 : (strassenElimDivAt C a d).size ≤ 3 * (d + 1) ^ 2 * (C.size + n + 1) := by
    have h1 : 1 ≤ (d + 1) ^ 2 := by nlinarith
    have h2 : d ≤ 3 * (d + 1) ^ 2 := by nlinarith
    have h3 : 2 * n ≤ 3 * (d + 1) ^ 2 * n := by nlinarith
    nlinarith
  refine ⟨hUWF, hbd1, hbd2, fun f hdeg hC => ?_⟩
  have hpoly : (strassenElimDivAt C a d).toMvPoly = f := by
    change (shiftArithCircuit (-a) H.sumOutputsToArith).toMvPoly = f
    rw [hUpoly, hSpoly]
    simp_rw [hHout f hC]
    rw [sum_homogComp_fin_eq (by rw [totalDegree_shiftPoly]; exact hdeg), shiftPoly_neg_cancel]
  exact ⟨hpoly, fun x => by rw [← eval_toMvPoly_eq_eval, hpoly]⟩

/-- `PNP.IdealProofSystem.AlgCircuit` corollary of `strassen_division_elimination_at_point`:
compiles any division circuit valid at `a` into a standard division-free `AlgCircuit F n`
with `numGates ≤ 6 * (d + 1)^2 * C.size + 2 * d + 4 * n + 1`. -/
theorem strassen_division_elimination_algCircuit {F : Type} [Field F] [DecidableEq F] {n : Nat}
    (C : DivArithCircuit F n) (a : Fin n → F) (d : Nat)
    (hWF : C.WellFormed = true) (hDef : C.DefinedAtPoint a) :
    let A := (strassenElimDivAt C a d).toAlgCircuit
    A.WellFormed = true ∧
    A.numGates ≤ 6 * (d + 1) ^ 2 * C.size + 2 * d + 4 * n + 1 ∧
    ∀ f : MvPolynomial (Fin n) F,
      f.totalDegree ≤ d →
      C.evalFrac? = some (algebraMap (MvPolynomial (Fin n) F) _ f) →
      A.toMvPoly = f := by
  obtain ⟨hWF', hbd1, _, hpoly⟩ := strassen_division_elimination_at_point C a d hWF hDef
  obtain ⟨hAWF, hAnum, hApoly⟩ := (strassenElimDivAt C a d).toAlgCircuit_spec hWF'
  refine ⟨hAWF, ?_, fun f hdeg hC => by rw [hApoly, (hpoly f hdeg hC).1]⟩
  nlinarith

/-! ## Section 2: Schwartz–Zippel Generic Shift Points & Small-Field Obstruction -/

private lemma list_prod_ne_zero_and_deg {R : Type*} [CommRing R] [IsDomain R] {n : Nat} :
    ∀ dens : List (MvPolynomial (Fin n) R),
      (∀ q ∈ dens, q ≠ 0) →
      dens.prod ≠ 0 ∧ dens.prod.totalDegree ≤ (dens.map MvPolynomial.totalDegree).sum
  | [], _ => ⟨one_ne_zero, by simp⟩
  | q :: qs, h => by
    have hq : q ≠ 0 := h q List.mem_cons_self
    obtain ⟨hqs_nz, hqs_deg⟩ :=
      list_prod_ne_zero_and_deg qs (fun r hr => h r (List.mem_cons_of_mem _ hr))
    refine ⟨by rw [List.prod_cons]; exact mul_ne_zero hq hqs_nz, ?_⟩
    rw [List.prod_cons, List.map_cons, List.sum_cons]
    exact (MvPolynomial.totalDegree_mul q qs.prod).trans (Nat.add_le_add_left hqs_deg _)

private lemma eval_list_prod_ne_zero {R : Type*} [CommRing R] {n : Nat} (a : Fin n → R) :
    ∀ (dens : List (MvPolynomial (Fin n) R)),
      MvPolynomial.eval a dens.prod ≠ 0 →
      ∀ q ∈ dens, MvPolynomial.eval a q ≠ 0
  | [], _, _, h => by simp at h
  | q :: qs, hprod, r, hr => by
    rw [List.prod_cons, map_mul] at hprod
    simp only [List.mem_cons] at hr
    rcases hr with rfl | hr'
    · exact left_ne_zero_of_mul hprod
    · exact eval_list_prod_ne_zero a qs (right_ne_zero_of_mul hprod) r hr'

/-- **Schwartz–Zippel / DeMillo–Lipton Generic Shift-Point Existence over Grids
(`exists_generic_shift_point_grid`):**
For any finite collection `dens` of nonzero multivariate polynomials over a field `F` whose
total degrees sum to `D`, and any finite subset `S ⊆ F` with `D < |S|`, there exists a grid
point `a ∈ S^n` at which every `q ∈ dens` is nonzero. -/
theorem exists_generic_shift_point_grid {F : Type} [Field F] [DecidableEq F] {n D : Nat}
    (dens : List (MvPolynomial (Fin n) F))
    (hnz : ∀ q ∈ dens, q ≠ 0)
    (hdeg : (dens.map MvPolynomial.totalDegree).sum ≤ D)
    {S : Finset F} (hS : D < S.card) :
    ∃ a ∈ PNP.SchwartzZippelPIT.gridPoints n S, ∀ q ∈ dens, MvPolynomial.eval a q ≠ 0 := by
  obtain ⟨hP_nz, hP_deg⟩ := list_prod_ne_zero_and_deg dens hnz
  obtain ⟨a, ha_mem, ha_nz⟩ :=
    PNP.SchwartzZippelPIT.schwartz_zippel_nonzero_point_exists hP_nz (hP_deg.trans hdeg) hS
  exact ⟨a, ha_mem, eval_list_prod_ne_zero a dens ha_nz⟩

/-- **Generic Shift-Point Existence over Infinite Fields (`exists_generic_shift_point_infinite`):**
Over any infinite field `F`, any finite list of nonzero polynomials has a common non-vanishing
point `a : Fin n → F`. -/
theorem exists_generic_shift_point_infinite {F : Type} [Field F] [Infinite F] [DecidableEq F]
    {n : Nat} (dens : List (MvPolynomial (Fin n) F)) (hnz : ∀ q ∈ dens, q ≠ 0) :
    ∃ a : Fin n → F, ∀ q ∈ dens, MvPolynomial.eval a q ≠ 0 := by
  let D := (dens.map MvPolynomial.totalDegree).sum
  obtain ⟨S, hScard⟩ := Infinite.exists_subset_card_eq F (D + 1)
  obtain ⟨a, _, ha⟩ := exists_generic_shift_point_grid dens hnz le_rfl (S := S) (by omega)
  exact ⟨a, ha⟩

/-- **Strassen's Division-Elimination Theorem over Infinite Fields
(`strassen_division_elimination_infinite_field`):**
Over EVERY infinite field `F`, EVERY well-formed, formally defined `DivArithCircuit F n`
computing a formal polynomial `f ∈ MvPolynomial (Fin n) F` of `totalDegree ≤ d` has an explicit
division-free `ArithCircuit F n` computing `f` identically with size
`≤ 3 * (d + 1)^2 * C.size + d + 2 * n`. -/
theorem strassen_division_elimination_infinite_field {F : Type} [Field F] [Infinite F]
    [DecidableEq F] {n : Nat} (C : DivArithCircuit F n) (d : Nat)
    (f : MvPolynomial (Fin n) F) (hWF : C.WellFormed = true)
    (hdeg : f.totalDegree ≤ d)
    (hC : C.evalFrac? = some (algebraMap (MvPolynomial (Fin n) F) _ f)) :
    ∃ C' : ArithCircuit F n,
      C'.WellFormed = true ∧
      C'.size ≤ 3 * (d + 1) ^ 2 * C.size + d + 2 * n ∧
      C'.toMvPoly = f := by
  have hDefFrac : C.DefinedInFrac := by simp [DivArithCircuit.DefinedInFrac, hC]
  have hdens_nz := canonDenomList_ne_zero hWF hDefFrac
  obtain ⟨a, ha⟩ := exists_generic_shift_point_infinite C.canonDenomList hdens_nz
  have hDefPt : C.DefinedAtPoint a := definedAtPoint_of_eval_canonDenoms_ne_zero hWF ha
  obtain ⟨hWF', hbd1, _, hpoly⟩ := strassen_division_elimination_at_point C a d hWF hDefPt
  exact ⟨strassenElimDivAt C a d, hWF', hbd1, (hpoly f hdeg hC).1⟩

/-- **Strassen's Division-Elimination Theorem over Large Finite Fields (Canonical Denominators):**
Over any finite field `F` with `(C.canonDenomList.map totalDegree).sum < |F|`, every formally
defined `DivArithCircuit F n` computing `f` of `totalDegree ≤ d` compiles to a division-free
`ArithCircuit F n` computing `f` identically in `≤ 3 * (d + 1)^2 * C.size + d + 2 * n` gates. -/
theorem strassen_division_elimination_large_finite_field {F : Type} [Field F] [Fintype F]
    [DecidableEq F] {n : Nat} (C : DivArithCircuit F n) (d : Nat)
    (f : MvPolynomial (Fin n) F) (hWF : C.WellFormed = true)
    (hdeg : f.totalDegree ≤ d)
    (hC : C.evalFrac? = some (algebraMap (MvPolynomial (Fin n) F) _ f))
    (hcard : (C.canonDenomList.map MvPolynomial.totalDegree).sum < Fintype.card F) :
    ∃ C' : ArithCircuit F n,
      C'.WellFormed = true ∧
      C'.size ≤ 3 * (d + 1) ^ 2 * C.size + d + 2 * n ∧
      C'.toMvPoly = f := by
  have hDefFrac : C.DefinedInFrac := by simp [DivArithCircuit.DefinedInFrac, hC]
  have hdens_nz := canonDenomList_ne_zero hWF hDefFrac
  obtain ⟨a, _, ha⟩ := exists_generic_shift_point_grid C.canonDenomList hdens_nz le_rfl
    (S := Finset.univ) (by simpa using hcard)
  have hDefPt : C.DefinedAtPoint a := definedAtPoint_of_eval_canonDenoms_ne_zero hWF ha
  obtain ⟨hWF', hbd1, _, hpoly⟩ := strassen_division_elimination_at_point C a d hWF hDefPt
  exact ⟨strassenElimDivAt C a d, hWF', hbd1, (hpoly f hdeg hC).1⟩

/-- **Sharp Finite-Field Strassen Elimination via Reduced Denominator Witness:**
Over any finite field `F` with a `ReducedRationalWitness C` whose denominator degrees sum
to `D < |F|`, `C` compiles to a division-free `ArithCircuit F n` computing `f` identically in
`≤ 3 * (d + 1)^2 * C.size + d + 2 * n` gates. -/
theorem strassen_division_elimination_finite_field_reduced {F : Type} [Field F] [Fintype F]
    [DecidableEq F] {n D : Nat} (C : DivArithCircuit F n) (d : Nat)
    (f : MvPolynomial (Fin n) F) (hWF : C.WellFormed = true)
    (hdeg : f.totalDegree ≤ d)
    (hC : C.evalFrac? = some (algebraMap (MvPolynomial (Fin n) F) _ f))
    (W : ReducedRationalWitness C)
    (hWdeg : (W.nonvanishingPolys.map MvPolynomial.totalDegree).sum ≤ D)
    (hcard : D < Fintype.card F) :
    ∃ C' : ArithCircuit F n,
      C'.WellFormed = true ∧
      C'.size ≤ 3 * (d + 1) ^ 2 * C.size + d + 2 * n ∧
      C'.toMvPoly = f := by
  have hnz := W.nonvanishingPolys_ne_zero hWF
  obtain ⟨a, _, ha⟩ := exists_generic_shift_point_grid W.nonvanishingPolys hnz hWdeg
    (S := Finset.univ) (by simpa using hcard)
  have hDefPt : C.DefinedAtPoint a := definedAtPoint_of_reduced_witness hWF W ha
  obtain ⟨hWF', hbd1, _, hpoly⟩ := strassen_division_elimination_at_point C a d hWF hDefPt
  exact ⟨strassenElimDivAt C a d, hWF', hbd1, (hpoly f hdeg hC).1⟩

/-- The univariate polynomial `x² + x` over an arbitrary ring `R`. -/
noncomputable def quadObstructionPoly (R : Type*) [CommRing R] : MvPolynomial (Fin 1) R :=
  MvPolynomial.X 0 * MvPolynomial.X 0 + MvPolynomial.X 0

/-- 4-gate division circuit computing `(x² + x) / (x² + x)` over any field `F`. -/
def quadObstructionCircuit (F : Type*) : DivArithCircuit F 1 where
  gates := [.var 0, .mul 0 0, .add 1 0, .div 2 2]
  out := 3

private lemma zmod3_quad_one_ne_zero : (1 : ZMod 3) * 1 + 1 ≠ 0 := by decide

private lemma zmod2_quad_zero (x : ZMod 2) : x * x + x = 0 := by
  fin_cases x <;> decide

/-- Over every nontrivial commutative ring `R`, `quadObstructionPoly R = X₀² + X₀` is formally
nonzero of `totalDegree = 2`. -/
theorem quadObstructionPoly_ne_zero_and_deg (R : Type*) [CommRing R] [Nontrivial R] :
    quadObstructionPoly R ≠ 0 ∧ (quadObstructionPoly R).totalDegree = 2 := by
  let m2 : Fin 1 →₀ Nat := Finsupp.single 0 2
  have hcoeff2 : (quadObstructionPoly R).coeff m2 = 1 := by
    have hm2 : (MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) R) * MvPolynomial.X 0 =
        MvPolynomial.monomial m2 (1 : R) := by
      rw [← pow_two, MvPolynomial.X_pow_eq_monomial]
    have hne : Finsupp.single (0 : Fin 1) 1 ≠ m2 := by
      intro h; have := congrArg (fun f : Fin 1 →₀ Nat => f 0) h; simp [m2] at this
    rw [quadObstructionPoly, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hm2,
      MvPolynomial.coeff_monomial, MvPolynomial.coeff_X]
    simp [hne]
  have hnz : quadObstructionPoly R ≠ 0 := by
    intro h0; rw [h0, AddMonoidAlgebra.coeff_zero] at hcoeff2; exact zero_ne_one hcoeff2
  have hle : (quadObstructionPoly R).totalDegree ≤ 2 := by
    unfold quadObstructionPoly
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
    · exact (MvPolynomial.totalDegree_mul _ _).trans (by simp [MvPolynomial.totalDegree_X])
    · rw [MvPolynomial.totalDegree_X]; omega
  have hge : 2 ≤ (quadObstructionPoly R).totalDegree := by
    have hmem : m2 ∈ (quadObstructionPoly R).support := by
      rw [MvPolynomial.mem_support_iff, hcoeff2]; exact one_ne_zero
    have hsup : m2.degree ≤ (quadObstructionPoly R).totalDegree :=
      Finset.le_sup (f := fun s : Fin 1 →₀ Nat => s.degree) hmem
    have hdeg2 : m2.degree = 2 := by simp [m2]
    omega
  exact ⟨hnz, le_antisymm hle hge⟩

/-- **Sharp `𝔽₂` vs. `𝔽₃` Small-Field Obstruction (`f2_small_field_obstruction`):**
1. Over `𝔽₂ = ZMod 2`, `x² + x` is formally nonzero (`totalDegree = 2`) yet vanishes at EVERY
   point of `𝔽₂¹`, so the well-formed 4-gate division circuit `(x² + x) / (x² + x)` formally
   computes `1` in `FractionRing (MvPolynomial (Fin 1) (ZMod 2))` yet is defined at ZERO points
   of `𝔽₂¹` (showing why `|F| > D` is strictly necessary for generic shift-point evaluation!).
2. Over `𝔽₃ = ZMod 3` (`|𝔽₃| = 3 > 2`), the IDENTICAL circuit IS defined at `a = fun _ => 1`
   (`1² + 1 = 2 ≠ 0`), and `strassenElimDivAt` compiles it directly to a division-free circuit
   computing `1`. -/
theorem f2_small_field_obstruction :
    (quadObstructionPoly (ZMod 2) ≠ 0 ∧
      (quadObstructionPoly (ZMod 2)).totalDegree = 2 ∧
      (∀ a : Fin 1 → ZMod 2, MvPolynomial.eval a (quadObstructionPoly (ZMod 2)) = 0) ∧
      (quadObstructionCircuit (ZMod 2)).WellFormed = true ∧
      (quadObstructionCircuit (ZMod 2)).evalFrac? =
        some (algebraMap (MvPolynomial (Fin 1) (ZMod 2)) _ 1) ∧
      (∀ a : Fin 1 → ZMod 2, ¬ (quadObstructionCircuit (ZMod 2)).DefinedAtPoint a)) ∧
    ((quadObstructionCircuit (ZMod 3)).WellFormed = true ∧
      (quadObstructionCircuit (ZMod 3)).DefinedAtPoint (fun _ => (1 : ZMod 3)) ∧
      (quadObstructionCircuit (ZMod 3)).evalFrac? =
        some (algebraMap (MvPolynomial (Fin 1) (ZMod 3)) _ 1) ∧
      (strassenElimDivAt (quadObstructionCircuit (ZMod 3)) (fun _ => (1 : ZMod 3)) 0).toMvPoly =
        1) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hf2_poly := quadObstructionPoly_ne_zero_and_deg (ZMod 2)
  have hf3_poly := quadObstructionPoly_ne_zero_and_deg (ZMod 3)
  have hf2_eval : ∀ a : Fin 1 → ZMod 2, MvPolynomial.eval a (quadObstructionPoly (ZMod 2)) = 0 := by
    intro a
    simp only [quadObstructionPoly, map_add, map_mul, MvPolynomial.eval_X]
    exact zmod2_quad_zero (a 0)
  have hf_frac : ∀ (F : Type) [Field F],
      quadObstructionPoly F ≠ 0 →
      (quadObstructionCircuit F).evalFrac? = some (algebraMap (MvPolynomial (Fin 1) F) _ 1) := by
    intro F _ hnz
    have hnz' : algebraMap (MvPolynomial (Fin 1) F)
        (FractionRing (MvPolynomial (Fin 1) F)) (quadObstructionPoly F) ≠ 0 := fun h0 =>
      hnz (IsFractionRing.injective (MvPolynomial (Fin 1) F)
        (FractionRing (MvPolynomial (Fin 1) F)) (by rw [map_zero]; exact h0))
    let xF : FractionRing (MvPolynomial (Fin 1) F) :=
      algebraMap (MvPolynomial (Fin 1) F) _ (MvPolynomial.X 0)
    have hq : xF * xF + xF = algebraMap (MvPolynomial (Fin 1) F) _ (quadObstructionPoly F) := by
      simp [xF, quadObstructionPoly]
    have hpre : evalFracWires? [] (quadObstructionCircuit F).gates =
        evalFracWires? [xF, xF * xF, xF * xF + xF] [.div 2 2] := by
      unfold quadObstructionCircuit
      conv_lhs => rw [evalFracWires?, evalFracWires?, evalFracWires?]
      simp only [List.nil_append, List.cons_append, List.getD_cons_zero, List.getD_cons_succ, xF]
    unfold DivArithCircuit.evalFrac?
    rw [hpre]
    dsimp only [evalFracWires?]
    have hget2 : ([xF, xF * xF, xF * xF + xF] : List _).getD 2 0 =
        algebraMap (MvPolynomial (Fin 1) F) _ (quadObstructionPoly F) := by
      simpa using hq
    rw [hget2, ite_neg_m3 hnz']
    simp only [Option.map_some, Option.some.injEq, quadObstructionCircuit]
    have hget3 : ([xF, xF * xF, xF * xF + xF,
        algebraMap (MvPolynomial (Fin 1) F) (FractionRing (MvPolynomial (Fin 1) F))
            (quadObstructionPoly F) /
          algebraMap (MvPolynomial (Fin 1) F) _ (quadObstructionPoly F)] : List _).getD 3 0 =
        algebraMap (MvPolynomial (Fin 1) F) _ (quadObstructionPoly F) /
          algebraMap (MvPolynomial (Fin 1) F) _ (quadObstructionPoly F) := rfl
    rw [List.cons_append, List.cons_append, List.cons_append, List.nil_append, hget3,
      div_self hnz', map_one]
  have hf2_undef : ∀ a : Fin 1 → ZMod 2, ¬ (quadObstructionCircuit (ZMod 2)).DefinedAtPoint a := by
    intro a hdef
    have hz : a 0 * a 0 + a 0 = 0 := zmod2_quad_zero (a 0)
    unfold DivArithCircuit.DefinedAtPoint DivArithCircuit.evalPoint? quadObstructionCircuit at hdef
    simp only [evalPointWires?, List.nil_append, List.cons_append, List.getD_cons_zero,
      List.getD_cons_succ] at hdef
    rw [ite_pos_m3 hz] at hdef
    simp at hdef
  have hf3_def : (quadObstructionCircuit (ZMod 3)).DefinedAtPoint (fun _ => (1 : ZMod 3)) := by
    unfold DivArithCircuit.DefinedAtPoint DivArithCircuit.evalPoint? quadObstructionCircuit
    simp only [evalPointWires?, List.nil_append, List.cons_append, List.getD_cons_zero,
      List.getD_cons_succ]
    rw [ite_neg_m3 zmod3_quad_one_ne_zero]
    rfl
  have hf3_frac := hf_frac (ZMod 3) hf3_poly.1
  have hf3_elim := (strassen_division_elimination_at_point (quadObstructionCircuit (ZMod 3))
    (fun _ => (1 : ZMod 3)) 0 rfl hf3_def).2.2.2 1 (by simp) hf3_frac
  exact ⟨⟨hf2_poly.1, hf2_poly.2, hf2_eval, rfl, hf_frac (ZMod 2) hf2_poly.1, hf2_undef⟩,
    ⟨rfl, hf3_def, hf3_frac, hf3_elim.1⟩⟩

/-! ## Section 3: Concrete Applications (Geometric Sum, Shifted Cancellation, & Determinant) -/

/-- Repeated-squaring gate emitter computing `X_0 ^ m` in `≤ 2 * Nat.log2 m + 2` gates. -/
def emitPowDivGates {F : Type*} (xW oneW : Nat) :
    Nat → List (DivArithGate F 1) → List (DivArithGate F 1) × Nat
  | 0, gs => (gs, oneW)
  | m + 1, gs =>
    let half := (m + 1) / 2
    let (gs₁, hW) := emitPowDivGates xW oneW half gs
    let sqW := gs₁.length
    let gs₂ := gs₁ ++ [.mul hW hW]
    if (m + 1) % 2 = 0 then (gs₂, sqW)
    else (gs₂ ++ [.mul xW sqW], gs₂.length)
termination_by m => m
decreasing_by omega

/-- Explicit `O(log d)`-size division circuit (with exactly 1 division gate!) computing the
rational geometric sum `(1 - X_0^{d+1}) / (1 - X_0) = ∑_{k=0}^d X_0^k`. -/
def geomSumDivCircuit (F : Type*) [Field F] (d : Nat) : DivArithCircuit F 1 :=
  let initGs : List (DivArithGate F 1) := [.const 1, .var 0]
  let (gs₁, powW) := emitPowDivGates (F := F) 1 0 (d + 1) initGs
  let numW := gs₁.length
  let denW := gs₁.length + 1
  let divW := gs₁.length + 2
  { gates := gs₁ ++ [.sub 0 powW, .sub 0 1, .div numW denW]
    out := divW }

private lemma divArithGatesValid_append {F : Type*} {n : Nat}
    (gs₁ gs₂ : List (DivArithGate F n)) (idx : Nat) :
    divArithGatesValid idx (gs₁ ++ gs₂) =
      (divArithGatesValid idx gs₁ && divArithGatesValid (idx + gs₁.length) gs₂) := by
  induction gs₁ generalizing idx with
  | nil => simp [divArithGatesValid]
  | cons g gs₁ ih =>
    simp only [List.cons_append, divArithGatesValid, ih (idx + 1), List.length_cons, Bool.and_assoc]
    rw [show idx + 1 + gs₁.length = idx + (gs₁.length + 1) by omega]

private lemma evalPointWires?_append {F : Type*} [Field F] [DecidableEq F] {n : Nat}
    (a : Fin n → F) (gs₁ gs₂ : List (DivArithGate F n)) (acc mid : List F)
    (h1 : evalPointWires? a acc gs₁ = some mid) :
    evalPointWires? a acc (gs₁ ++ gs₂) = evalPointWires? a mid gs₂ := by
  induction gs₁ generalizing acc with
  | nil => simp [evalPointWires?] at h1; subst h1; rfl
  | cons g gs₁ ih =>
    cases g with
    | const _ | var _ | add _ _ | sub _ _ | mul _ _ => exact ih _ h1
    | div u v =>
      simp only [List.cons_append]
      dsimp only [evalPointWires?] at h1 ⊢
      by_cases hd0 : acc.getD v 0 = 0
      · rw [ite_pos_m3 hd0] at h1; cases h1
      · rw [ite_neg_m3 hd0] at h1 ⊢
        exact ih _ h1

private lemma evalFracWires?_append {F : Type*} [Field F] {n : Nat}
    (gs₁ gs₂ : List (DivArithGate F n))
    (acc mid : List (FractionRing (MvPolynomial (Fin n) F)))
    (h1 : evalFracWires? acc gs₁ = some mid) :
    evalFracWires? acc (gs₁ ++ gs₂) = evalFracWires? mid gs₂ := by
  induction gs₁ generalizing acc with
  | nil => simp [evalFracWires?] at h1; subst h1; rfl
  | cons g gs₁ ih =>
    cases g with
    | const _ | var _ | add _ _ | sub _ _ | mul _ _ => exact ih _ h1
    | div u v =>
      simp only [List.cons_append]
      dsimp only [evalFracWires?] at h1 ⊢
      by_cases hd0 : acc.getD v 0 = 0
      · rw [ite_pos_m3 hd0] at h1; cases h1
      · rw [ite_neg_m3 hd0] at h1 ⊢
        exact ih _ h1

private lemma evalPointWires?_length {F : Type*} [Field F] [DecidableEq F] {n : Nat}
    (a : Fin n → F) :
    ∀ (gs : List (DivArithGate F n)) (acc pFinal : List F),
      evalPointWires? a acc gs = some pFinal → pFinal.length = acc.length + gs.length
  | [], acc, pFinal, h => by simp [evalPointWires?] at h; subst h; simp
  | g :: gs, acc, pFinal, h => by
    cases g with
    | const _ | var _ | add _ _ | sub _ _ | mul _ _ =>
      have := evalPointWires?_length a gs _ pFinal h; simp at this ⊢; omega
    | div u v =>
      dsimp only [evalPointWires?] at h
      by_cases hd0 : acc.getD v 0 = 0
      · rw [ite_pos_m3 hd0] at h; cases h
      · rw [ite_neg_m3 hd0] at h
        have := evalPointWires?_length a gs _ pFinal h; simp at this ⊢; omega

private lemma evalPointWires?_prefix_getD {F : Type*} [Field F] [DecidableEq F] {n : Nat}
    (a : Fin n → F) :
    ∀ (gs : List (DivArithGate F n)) (acc pFinal : List F),
      evalPointWires? a acc gs = some pFinal →
      ∀ i < acc.length, pFinal.getD i 0 = acc.getD i 0
  | [], acc, pFinal, h, _, _ => by simp [evalPointWires?] at h; subst h; rfl
  | g :: gs, acc, pFinal, h, i, hi => by
    have step : ∀ (x : F), evalPointWires? a (acc ++ [x]) gs = some pFinal →
        pFinal.getD i 0 = acc.getD i 0 := fun x hx => by
      rw [evalPointWires?_prefix_getD a gs (acc ++ [x]) pFinal hx i (by simp; omega),
        getD_append_left_m3 acc [x] i 0 hi]
    cases g with
    | const _ | var _ | add _ _ | sub _ _ | mul _ _ => exact step _ h
    | div u v =>
      dsimp only [evalPointWires?] at h
      by_cases hd0 : acc.getD v 0 = 0
      · rw [ite_pos_m3 hd0] at h; cases h
      · rw [ite_neg_m3 hd0] at h; exact step _ h

private lemma evalFracWires?_length_m3 {F : Type*} [Field F] {n : Nat} :
    ∀ (gs : List (DivArithGate F n))
      (acc fFinal : List (FractionRing (MvPolynomial (Fin n) F))),
      evalFracWires? acc gs = some fFinal → fFinal.length = acc.length + gs.length
  | [], acc, fFinal, h => by simp [evalFracWires?] at h; subst h; simp
  | g :: gs, acc, fFinal, h => by
    cases g with
    | const _ | var _ | add _ _ | sub _ _ | mul _ _ =>
      have := evalFracWires?_length_m3 gs _ fFinal h; simp at this ⊢; omega
    | div u v =>
      dsimp only [evalFracWires?] at h
      by_cases hd0 : acc.getD v 0 = 0
      · rw [ite_pos_m3 hd0] at h; cases h
      · rw [ite_neg_m3 hd0] at h
        have := evalFracWires?_length_m3 gs _ fFinal h; simp at this ⊢; omega

private lemma evalFracWires?_prefix_getD_m3 {F : Type*} [Field F] {n : Nat} :
    ∀ (gs : List (DivArithGate F n))
      (acc fFinal : List (FractionRing (MvPolynomial (Fin n) F))),
      evalFracWires? acc gs = some fFinal →
      ∀ i < acc.length, fFinal.getD i 0 = acc.getD i 0
  | [], acc, fFinal, h, _, _ => by simp [evalFracWires?] at h; subst h; rfl
  | g :: gs, acc, fFinal, h, i, hi => by
    have step : ∀ (x : FractionRing (MvPolynomial (Fin n) F)),
        evalFracWires? (acc ++ [x]) gs = some fFinal → fFinal.getD i 0 = acc.getD i 0 := fun x hx => by
      rw [evalFracWires?_prefix_getD_m3 gs (acc ++ [x]) fFinal hx i (by simp; omega),
        getD_append_left_m3 acc [x] i 0 hi]
    cases g with
    | const _ | var _ | add _ _ | sub _ _ | mul _ _ => exact step _ h
    | div u v =>
      dsimp only [evalFracWires?] at h
      by_cases hd0 : acc.getD v 0 = 0
      · rw [ite_pos_m3 hd0] at h; cases h
      · rw [ite_neg_m3 hd0] at h; exact step _ h

private lemma emitPowDivGates_spec {F : Type*} [Field F] [DecidableEq F] (xW oneW : Nat) :
    ∀ (m : Nat) (gs : List (DivArithGate F 1))
      (pVals : List F) (fVals : List (FractionRing (MvPolynomial (Fin 1) F))),
      divArithGatesValid 0 gs = true →
      evalPointWires? (fun _ => (0 : F)) [] gs = some pVals →
      evalFracWires? [] gs = some fVals →
      xW < gs.length → oneW < gs.length →
      fVals.getD xW 0 = algebraMap (MvPolynomial (Fin 1) F) _ (MvPolynomial.X 0) →
      fVals.getD oneW 0 = 1 →
      let res := emitPowDivGates (F := F) xW oneW m gs
      ∃ ext pOut fOut,
        res.1 = gs ++ ext ∧
        ext.length ≤ 2 * (Nat.log2 m + 1) ∧
        (ext.countP fun | .div _ _ => true | _ => false) = 0 ∧
        divArithGatesValid 0 res.1 = true ∧
        res.2 < res.1.length ∧
        evalPointWires? (fun _ => (0 : F)) [] res.1 = some pOut ∧
        evalFracWires? [] res.1 = some fOut ∧
        fOut.getD res.2 0 =
          algebraMap (MvPolynomial (Fin 1) F) _ ((MvPolynomial.X 0) ^ m) := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro gs pVals fVals hval hp hf hxW h1W hfx hf1
    cases m with
    | zero =>
      dsimp only
      rw [emitPowDivGates]
      refine ⟨[], pVals, fVals, by simp, by simp, rfl, hval, h1W, hp, hf, ?_⟩
      simpa using hf1
    | succ k =>
      let half := (k + 1) / 2
      have hhalf_lt : half < k + 1 := Nat.div_lt_self (Nat.succ_pos k) (by omega)
      obtain ⟨ext₁, p₁, f₁, heq₁, hlen₁, hdiv₁, hval₁, hout₁, hp₁, hf₁, hpow₁⟩ :=
        ih half hhalf_lt gs pVals fVals hval hp hf hxW h1W hfx hf1
      set res₁ := emitPowDivGates (F := F) xW oneW half gs
      have hp₁_len : p₁.length = res₁.1.length := by
        simpa using evalPointWires?_length _ res₁.1 [] p₁ hp₁
      have hf₁_len : f₁.length = res₁.1.length := by
        simpa using evalFracWires?_length_m3 res₁.1 [] f₁ hf₁
      have hlog : half = 0 ∨ Nat.log2 half + 1 ≤ Nat.log2 (k + 1) := by
        by_cases h0 : half = 0
        · exact Or.inl h0
        · right
          rw [Nat.log2_eq_log_two, Nat.log2_eq_log_two]
          have h1 : 2 ^ Nat.log 2 half ≤ half := Nat.pow_log_le_self 2 h0
          have h2 : 2 ^ (Nat.log 2 half + 1) ≤ k + 1 := by rw [pow_succ]; omega
          exact Nat.le_log_of_pow_le (by omega) h2
      have hsq_val : divArithGatesValid 0 (res₁.1 ++ [.mul res₁.2 res₁.2]) = true := by
        rw [divArithGatesValid_append, hval₁, Bool.true_and]
        simp [divArithGatesValid, DivArithGate.valid, hout₁]
      have hsq_pt : evalPointWires? (fun _ => (0 : F)) [] (res₁.1 ++ [.mul res₁.2 res₁.2]) =
          some (p₁ ++ [p₁.getD res₁.2 0 * p₁.getD res₁.2 0]) := by
        rw [evalPointWires?_append _ res₁.1 _ [] p₁ hp₁]; rfl
      have hsq_fr : evalFracWires? [] (res₁.1 ++ [.mul res₁.2 res₁.2]) =
          some (f₁ ++ [f₁.getD res₁.2 0 * f₁.getD res₁.2 0]) := by
        rw [evalFracWires?_append res₁.1 _ [] f₁ hf₁]; rfl
      have hsq_val_eq : f₁.getD res₁.2 0 * f₁.getD res₁.2 0 =
          algebraMap (MvPolynomial (Fin 1) F) _ ((MvPolynomial.X 0) ^ (2 * half)) := by
        rw [hpow₁, ← map_mul, ← pow_add, two_mul]
      have hxW₁ : xW < res₁.1.length := by rw [heq₁, List.length_append]; omega
      have hfx₁ : f₁.getD xW 0 = algebraMap (MvPolynomial (Fin 1) F) _ (MvPolynomial.X 0) := by
        have hp' : evalFracWires? [] (gs ++ ext₁) = some f₁ := heq₁ ▸ hf₁
        rw [evalFracWires?_append gs ext₁ [] fVals hf] at hp'
        rw [evalFracWires?_prefix_getD_m3 ext₁ fVals f₁ hp' xW (by
          rw [evalFracWires?_length_m3 gs [] fVals hf]; simpa using hxW)]
        exact hfx
      have hlen_half : ext₁.length + 2 ≤ 2 * (Nat.log2 (k + 1) + 1) := by
        rcases hlog with h0 | hle
        · have he0 : ext₁.length = 0 := by
            have : res₁ = (gs, oneW) := by simp [res₁, h0, emitPowDivGates]
            have : gs = gs ++ ext₁ := (congrArg Prod.fst this).symm.trans heq₁
            have hll := congrArg List.length this
            simp only [List.length_append] at hll; omega
          omega
        · omega
      dsimp only
      rw [emitPowDivGates]
      dsimp only
      by_cases heven : (k + 1) % 2 = 0
      · rw [ite_pos_m3 heven]
        refine ⟨ext₁ ++ [.mul res₁.2 res₁.2], _, _, by rw [heq₁, List.append_assoc],
          by simp; omega, by simp [hdiv₁], hsq_val, by simp, hsq_pt, hsq_fr, ?_⟩
        change (f₁ ++ [f₁.getD res₁.2 0 * f₁.getD res₁.2 0]).getD res₁.1.length 0 = _
        rw [getD_append_right_m3 f₁ _ _ 0 (by omega), hf₁_len, Nat.sub_self, List.getD_cons_zero,
          hsq_val_eq]
        have hk2 : 2 * half = k + 1 := by omega
        rw [hk2]
      · rw [ite_neg_m3 heven]
        let gs₂ := res₁.1 ++ [.mul res₁.2 res₁.2]
        let f₂ := f₁ ++ [f₁.getD res₁.2 0 * f₁.getD res₁.2 0]
        let p₂ := p₁ ++ [p₁.getD res₁.2 0 * p₁.getD res₁.2 0]
        have hodd_val : divArithGatesValid 0 (gs₂ ++ [.mul xW res₁.1.length]) = true := by
          rw [divArithGatesValid_append, hsq_val, Bool.true_and]
          simp [divArithGatesValid, DivArithGate.valid, gs₂]
          omega
        have hodd_pt : evalPointWires? (fun _ => (0 : F)) [] (gs₂ ++ [.mul xW res₁.1.length]) =
            some (p₂ ++ [p₂.getD xW 0 * p₂.getD res₁.1.length 0]) := by
          rw [evalPointWires?_append _ gs₂ _ [] p₂ hsq_pt]; rfl
        have hodd_fr : evalFracWires? [] (gs₂ ++ [.mul xW res₁.1.length]) =
            some (f₂ ++ [f₂.getD xW 0 * f₂.getD res₁.1.length 0]) := by
          rw [evalFracWires?_append gs₂ _ [] f₂ hsq_fr]; rfl
        refine ⟨ext₁ ++ [.mul res₁.2 res₁.2] ++ [.mul xW res₁.1.length], _, _,
          by change gs₂ ++ [DivArithGate.mul xW res₁.1.length] = _
             simp [gs₂, heq₁, List.append_assoc],
          by simp; omega, by simp [hdiv₁],
          hodd_val, by change gs₂.length < (gs₂ ++ [DivArithGate.mul xW res₁.1.length]).length; simp,
          hodd_pt, hodd_fr, ?_⟩
        have hf₂_len : f₂.length = gs₂.length := by simp [f₂, gs₂, hf₁_len]
        change (f₂ ++ [f₂.getD xW 0 * f₂.getD res₁.1.length 0]).getD gs₂.length 0 = _
        rw [getD_append_right_m3 f₂ _ _ 0 (by omega), hf₂_len, Nat.sub_self, List.getD_cons_zero]
        have hx2 : f₂.getD xW 0 = algebraMap (MvPolynomial (Fin 1) F) _ (MvPolynomial.X 0) := by
          dsimp only [f₂]
          rw [getD_append_left_m3 f₁ _ xW 0 (by omega)]
          exact hfx₁
        have hsq2 : f₂.getD res₁.1.length 0 =
            algebraMap (MvPolynomial (Fin 1) F) _ ((MvPolynomial.X 0) ^ (2 * half)) := by
          dsimp only [f₂]
          rw [getD_append_right_m3 f₁ _ _ 0 (by omega), hf₁_len, Nat.sub_self,
            List.getD_cons_zero, hsq_val_eq]
        rw [hx2, hsq2, ← map_mul, ← pow_succ']
        have hk2 : 2 * half + 1 = k + 1 := by omega
        rw [hk2]

/-- **Application 1 — Rational Geometric Sum Compiled Division-Free
(`strassen_geom_sum_div_free`):**
For every field `F` and degree `d`, `geomSumDivCircuit F d` has size `≤ 2 * Nat.log2 (d + 1) + 7`,
uses strictly 1 division gate, formally computes `∑_{k=0}^d X_0^k = (1 - X_0^{d+1}) / (1 - X_0)`,
is defined at `0`, and compiles via Strassen's theorem into an explicit division-free circuit
computing `∑_{k=0}^d X_0^k` identically in `MvPolynomial (Fin 1) F`. -/
theorem strassen_geom_sum_div_free (F : Type*) [Field F] [DecidableEq F] (d : Nat) :
    let C := geomSumDivCircuit F d
    let target : MvPolynomial (Fin 1) F := ∑ k ∈ Finset.range (d + 1), (MvPolynomial.X 0) ^ k
    let C' := strassenElimDivAt C (fun _ => 0) d
    C.WellFormed = true ∧
    C.divCount = 1 ∧
    C.size ≤ 2 * Nat.log2 (d + 1) + 7 ∧
    C.DefinedAtPoint (fun _ => 0) ∧
    C.evalFrac? = some (algebraMap (MvPolynomial (Fin 1) F) _ target) ∧
    C'.WellFormed = true ∧
    C'.toMvPoly = target := by
  let initGs : List (DivArithGate F 1) := [.const 1, .var 0]
  have hinit_val : divArithGatesValid 0 initGs = true := rfl
  have hinit_pt : evalPointWires? (fun _ => (0 : F)) [] initGs = some [1, 0] := rfl
  have hinit_fr : evalFracWires? [] initGs =
      some [algebraMap (MvPolynomial (Fin 1) F) _ (MvPolynomial.C 1),
        algebraMap (MvPolynomial (Fin 1) F) _ (MvPolynomial.X 0)] := rfl
  obtain ⟨ext, p₁, f₁, heq₁, hlen₁, hdiv₁, hval₁, hout₁, hp₁, hf₁, hpow₁⟩ :=
    emitPowDivGates_spec (F := F) 1 0 (d + 1) initGs [1, 0] _ hinit_val hinit_pt hinit_fr
      (by simp [initGs]) (by simp [initGs]) rfl (by simp)
  set res₁ := emitPowDivGates (F := F) 1 0 (d + 1) initGs
  have hp₁_len : p₁.length = res₁.1.length := by
    simpa using evalPointWires?_length _ res₁.1 [] p₁ hp₁
  have hf₁_len : f₁.length = res₁.1.length := by
    simpa using evalFracWires?_length_m3 res₁.1 [] f₁ hf₁
  have hp₁_0 : p₁.getD 0 0 = 1 := by
    have hp' : evalPointWires? (fun _ => (0 : F)) [] (initGs ++ ext) = some p₁ := heq₁ ▸ hp₁
    rw [evalPointWires?_append _ initGs ext [] [1, 0] hinit_pt] at hp'
    exact evalPointWires?_prefix_getD _ ext [1, 0] p₁ hp' 0 (by simp)
  have hp₁_1 : p₁.getD 1 0 = 0 := by
    have hp' : evalPointWires? (fun _ => (0 : F)) [] (initGs ++ ext) = some p₁ := heq₁ ▸ hp₁
    rw [evalPointWires?_append _ initGs ext [] [1, 0] hinit_pt] at hp'
    exact evalPointWires?_prefix_getD _ ext [1, 0] p₁ hp' 1 (by simp)
  have hf₁_0 : f₁.getD 0 0 = 1 := by
    have hf' : evalFracWires? [] (initGs ++ ext) = some f₁ := heq₁ ▸ hf₁
    rw [evalFracWires?_append initGs ext [] _ hinit_fr] at hf'
    simpa using evalFracWires?_prefix_getD_m3 ext _ f₁ hf' 0 (by simp)
  have hf₁_1 : f₁.getD 1 0 = algebraMap (MvPolynomial (Fin 1) F) _ (MvPolynomial.X 0) := by
    have hf' : evalFracWires? [] (initGs ++ ext) = some f₁ := heq₁ ▸ hf₁
    rw [evalFracWires?_append initGs ext [] _ hinit_fr] at hf'
    exact evalFracWires?_prefix_getD_m3 ext _ f₁ hf' 1 (by simp)
  have hlen_ge : 2 ≤ res₁.1.length := by rw [heq₁, List.length_append]; simp [initGs]
  let C := geomSumDivCircuit F d
  let target : MvPolynomial (Fin 1) F := ∑ k ∈ Finset.range (d + 1), (MvPolynomial.X 0) ^ k
  let tailGs : List (DivArithGate F 1) :=
    [.sub 0 res₁.2, .sub 0 1, .div res₁.1.length (res₁.1.length + 1)]
  have hC_wf : C.WellFormed = true := by
    change (divArithGatesValid 0 (res₁.1 ++ tailGs) &&
      decide (res₁.1.length + 2 < (res₁.1 ++ tailGs).length)) = true
    rw [Bool.and_eq_true, decide_eq_true_eq, divArithGatesValid_append, hval₁, Bool.true_and]
    refine ⟨?_, by simp [tailGs]⟩
    simp only [tailGs, divArithGatesValid, DivArithGate.valid, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, trivial⟩
  have hC_div : C.divCount = 1 := by
    unfold DivArithCircuit.divCount C geomSumDivCircuit
    dsimp only
    rw [show (emitPowDivGates (F := F) 1 0 (d + 1) [.const 1, .var 0]).1 = initGs ++ ext from heq₁,
      List.countP_append, List.countP_append]
    simp only [initGs, List.countP_cons, List.countP_nil, Bool.false_eq_true, ↓reduceIte,
      Nat.zero_add]
    rw [List.countP_congr (q := fun | .div _ _ => true | _ => false)
      (fun g _ => by cases g <;> rfl), hdiv₁]
  have hC_sz : C.size ≤ 2 * Nat.log2 (d + 1) + 7 := by
    simp only [DivArithCircuit.size, C, geomSumDivCircuit, List.length_append, List.length_cons,
      List.length_nil]
    rw [heq₁, List.length_append]
    simp only [initGs, List.length_cons, List.length_nil]
    omega
  have hC_def : C.DefinedAtPoint (fun _ => 0) := by
    simp only [DivArithCircuit.DefinedAtPoint, DivArithCircuit.evalPoint?, C, geomSumDivCircuit]
    rw [evalPointWires?_append _ res₁.1 _ [] p₁ hp₁]
    dsimp only [evalPointWires?]
    have hden_val : (p₁ ++ [p₁.getD 0 0 - p₁.getD res₁.2 0] ++
        [(p₁ ++ [p₁.getD 0 0 - p₁.getD res₁.2 0]).getD 0 0 -
          (p₁ ++ [p₁.getD 0 0 - p₁.getD res₁.2 0]).getD 1 0]).getD (res₁.1.length + 1) 0 = 1 := by
      rw [getD_append_right_m3 _ _ _ 0 (by simp [hp₁_len]), List.length_append,
        List.length_singleton, hp₁_len, Nat.sub_self, List.getD_cons_zero,
        getD_append_left_m3 p₁ _ 0 0 (by omega), getD_append_left_m3 p₁ _ 1 0 (by omega),
        hp₁_0, hp₁_1, sub_zero]
    rw [hden_val, ite_neg_m3 (one_ne_zero (α := F))]
    rfl
  have h1mx_nz : (1 - MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) F) ≠ 0 := by
    intro h0
    have hc := congrArg (fun p : MvPolynomial (Fin 1) F => p.coeff 0) h0
    simp at hc
  have h1mx_frac_nz :
      algebraMap (MvPolynomial (Fin 1) F) (FractionRing (MvPolynomial (Fin 1) F))
        (1 - MvPolynomial.X 0) ≠ 0 := fun h0 =>
    h1mx_nz (IsFractionRing.injective (MvPolynomial (Fin 1) F)
      (FractionRing (MvPolynomial (Fin 1) F)) (by rw [map_zero]; exact h0))
  have hC_frac : C.evalFrac? = some (algebraMap (MvPolynomial (Fin 1) F) _ target) := by
    simp only [DivArithCircuit.evalFrac?, C, geomSumDivCircuit]
    rw [evalFracWires?_append res₁.1 _ [] f₁ hf₁]
    dsimp only [evalFracWires?]
    set fA := f₁ ++ [f₁.getD 0 0 - f₁.getD res₁.2 0]
    set fB := fA ++ [fA.getD 0 0 - fA.getD 1 0]
    have hnum : fB.getD res₁.1.length 0 =
        algebraMap (MvPolynomial (Fin 1) F) _ (1 - (MvPolynomial.X 0) ^ (d + 1)) := by
      dsimp only [fB, fA]
      rw [getD_append_left_m3 _ _ _ 0 (by simp [hf₁_len]),
        getD_append_right_m3 f₁ _ _ 0 (by omega), hf₁_len, Nat.sub_self, List.getD_cons_zero,
        hf₁_0, hpow₁, map_sub, map_one]
    have hden : fB.getD (res₁.1.length + 1) 0 =
        algebraMap (MvPolynomial (Fin 1) F) _ (1 - MvPolynomial.X 0) := by
      dsimp only [fB, fA]
      rw [getD_append_right_m3 _ _ _ 0 (by simp [hf₁_len]), List.length_append,
        List.length_singleton, hf₁_len, Nat.sub_self, List.getD_cons_zero,
        getD_append_left_m3 f₁ _ 0 0 (by omega), getD_append_left_m3 f₁ _ 1 0 (by omega),
        hf₁_0, hf₁_1, map_sub, map_one]
    rw [hden, ite_neg_m3 h1mx_frac_nz]
    simp only [Option.map_some, Option.some.injEq]
    have hlenB : fB.length = res₁.1.length + 2 := by simp [fB, fA, hf₁_len]
    change (fB ++ [fB.getD res₁.1.length 0 /
        algebraMap (MvPolynomial (Fin 1) F) _ (1 - MvPolynomial.X 0)]).getD
        (res₁.1.length + 2) 0 = _
    rw [getD_append_right_m3 fB _ _ 0 (by omega), hlenB, Nat.sub_self, List.getD_cons_zero, hnum]
    rw [div_eq_iff h1mx_frac_nz, ← map_mul, mul_comm, one_sub_mul_geom_sum]
  have htdeg : target.totalDegree ≤ d := by
    refine (MvPolynomial.totalDegree_finsetSum _ _).trans ?_
    refine Finset.sup_le fun k hk => ?_
    have hk_le : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    exact (MvPolynomial.totalDegree_pow _ _).trans (by rw [MvPolynomial.totalDegree_X]; omega)
  obtain ⟨hWF', _, _, hpoly'⟩ := strassen_division_elimination_at_point C (fun _ => 0) d hC_wf hC_def
  exact ⟨hC_wf, hC_div, hC_sz, hC_def, hC_frac, hWF', (hpoly' target htdeg hC_frac).1⟩

/-- 6-gate division circuit computing `((X_0 - 1)^2 - 1) / X_0 = X_0 - 2`, undefined at `0`
yet defined at `a = 1` over EVERY field `F`. -/
def shiftedCancelDivCircuit (F : Type*) [Field F] : DivArithCircuit F 1 where
  gates := [.var 0, .const 1, .sub 0 1, .mul 2 2, .sub 3 1, .div 4 0]
  out := 5

/-- **Application 2 — Shifted Rational Cancellation Undefined at Origin
(`strassen_shifted_cancel_div_free`):**
Over every field `F`, `shiftedCancelDivCircuit F` is **undefined at `0`**, formally computes
`X_0 - 2` in `FractionRing`, IS defined at shift point `a = 1`, and compiles via
`strassenElimDivAt` to a division-free circuit computing `X_0 - 2` globally (including at `0`). -/
theorem strassen_shifted_cancel_div_free (F : Type*) [Field F] [DecidableEq F] :
    let C := shiftedCancelDivCircuit F
    let target : MvPolynomial (Fin 1) F := MvPolynomial.X 0 - MvPolynomial.C 2
    let C' := strassenElimDivAt C (fun _ => 1) 1
    C.WellFormed = true ∧
    ¬ C.DefinedAtPoint (fun _ => 0) ∧
    C.DefinedAtPoint (fun _ => 1) ∧
    C.evalFrac? = some (algebraMap (MvPolynomial (Fin 1) F) _ target) ∧
    C'.WellFormed = true ∧
    C'.toMvPoly = target ∧
    C'.eval (fun _ => 0) = (-2 : F) := by
  let C := shiftedCancelDivCircuit F
  let target : MvPolynomial (Fin 1) F := MvPolynomial.X 0 - MvPolynomial.C 2
  have hWF : C.WellFormed = true := rfl
  have hundef : ¬ C.DefinedAtPoint (fun _ => 0) := by
    intro h
    unfold DivArithCircuit.DefinedAtPoint DivArithCircuit.evalPoint? C shiftedCancelDivCircuit at h
    simp only [evalPointWires?, List.nil_append, List.cons_append, List.getD_cons_zero,
      List.getD_cons_succ] at h
    simp at h
  have hdef1 : C.DefinedAtPoint (fun _ => 1) := by
    unfold DivArithCircuit.DefinedAtPoint DivArithCircuit.evalPoint? C shiftedCancelDivCircuit
    simp only [evalPointWires?, List.nil_append, List.cons_append, List.getD_cons_zero,
      List.getD_cons_succ]
    rw [ite_neg_m3 (one_ne_zero (α := F))]
    rfl
  have hx_nz : algebraMap (MvPolynomial (Fin 1) F) (FractionRing (MvPolynomial (Fin 1) F))
      (MvPolynomial.X 0) ≠ 0 := fun h0 => by
    have h : (MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) F) = 0 :=
      IsFractionRing.injective (MvPolynomial (Fin 1) F)
        (FractionRing (MvPolynomial (Fin 1) F)) (by rw [map_zero]; exact h0)
    have hc := congrArg (fun p : MvPolynomial (Fin 1) F => p.coeff (Finsupp.single 0 1)) h
    simp at hc
  have hfrac : C.evalFrac? = some (algebraMap (MvPolynomial (Fin 1) F) _ target) := by
    let xF : FractionRing (MvPolynomial (Fin 1) F) :=
      algebraMap (MvPolynomial (Fin 1) F) _ (MvPolynomial.X 0)
    let c1F : FractionRing (MvPolynomial (Fin 1) F) :=
      algebraMap (MvPolynomial (Fin 1) F) _ (MvPolynomial.C 1)
    let numF : FractionRing (MvPolynomial (Fin 1) F) := (xF - c1F) * (xF - c1F) - c1F
    have hpre : evalFracWires? [] C.gates =
        evalFracWires? [xF, c1F, xF - c1F, (xF - c1F) * (xF - c1F), numF] [.div 4 0] := by
      change evalFracWires? [] (([.var 0, .const 1, .sub 0 1, .mul 2 2, .sub 3 1] :
        List (DivArithGate F 1)) ++ [.div 4 0]) = _
      exact evalFracWires?_append _ _ [] [xF, c1F, xF - c1F, (xF - c1F) * (xF - c1F), numF]
        (by simp [evalFracWires?, xF, c1F, numF])
    unfold DivArithCircuit.evalFrac?
    rw [hpre]
    dsimp only [evalFracWires?]
    have hget0 : ([xF, c1F, xF - c1F, (xF - c1F) * (xF - c1F), numF] : List _).getD 0 0 = xF := rfl
    have hget4 : ([xF, c1F, xF - c1F, (xF - c1F) * (xF - c1F), numF] : List _).getD 4 0 =
        numF := rfl
    rw [hget0, ite_neg_m3 hx_nz]
    simp only [Option.map_some, Option.some.injEq, C, shiftedCancelDivCircuit, hget4]
    have hget5 : ([xF, c1F, xF - c1F, (xF - c1F) * (xF - c1F), numF, numF / xF] : List _).getD 5 0 =
        numF / xF := rfl
    rw [List.cons_append, List.cons_append, List.cons_append, List.cons_append, List.cons_append,
      List.nil_append, hget5]
    rw [div_eq_iff hx_nz]
    dsimp only [numF, xF, c1F]
    rw [← map_mul]
    have hpoly : (MvPolynomial.X 0 - MvPolynomial.C 1 : MvPolynomial (Fin 1) F) *
        (MvPolynomial.X 0 - MvPolynomial.C 1) - MvPolynomial.C 1 = target * MvPolynomial.X 0 := by
      dsimp only [target]
      rw [show (2 : F) = 1 + 1 by ring, map_add, map_one]
      ring
    simpa [map_sub, map_mul, map_one] using congrArg
      (algebraMap (MvPolynomial (Fin 1) F) (FractionRing (MvPolynomial (Fin 1) F))) hpoly
  have htdeg : target.totalDegree ≤ 1 := by
    dsimp only [target]
    rw [sub_eq_add_neg]
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
    · rw [MvPolynomial.totalDegree_X]
    · rw [← map_neg, MvPolynomial.totalDegree_C]; omega
  obtain ⟨hWF', _, _, hpoly'⟩ := strassen_division_elimination_at_point C (fun _ => 1) 1 hWF hdef1
  have ⟨hp', hev'⟩ := hpoly' target htdeg hfrac
  refine ⟨hWF, hundef, hdef1, hfrac, hWF', hp', ?_⟩
  rw [hev' (fun _ => 0)]
  simp [target]

/-- Exact `(m + 1) × (m + 1)` Schur-complement determinant factorization over any field `K`
whenever the top-left pivot `M 0 0` is nonzero:
`M.det = M 0 0 * (Matrix.of fun i j => M i.succ j.succ - M i.succ 0 * M 0 j.succ / M 0 0).det`. -/
theorem det_succ_eq_topLeft_mul_schur {K : Type*} [Field K] {m : Nat}
    (M : Matrix (Fin (m + 1)) (Fin (m + 1)) K) (h0 : M 0 0 ≠ 0) :
    M.det = M 0 0 *
      (Matrix.of fun i j : Fin m => M i.succ j.succ - M i.succ 0 * M 0 j.succ / M 0 0).det := by
  let e : Fin 1 ⊕ Fin m ≃ Fin (m + 1) :=
    { toFun := Sum.elim (fun _ => 0) Fin.succ
      invFun := Fin.cases (Sum.inl 0) Sum.inr
      left_inv := fun x => by cases x with | inl a => fin_cases a; rfl | inr b => simp
      right_inv := fun x => by refine Fin.cases ?_ ?_ x <;> simp }
  let A : Matrix (Fin 1) (Fin 1) K := Matrix.of fun _ _ => M 0 0
  let B : Matrix (Fin 1) (Fin m) K := Matrix.of fun _ j => M 0 j.succ
  let C : Matrix (Fin m) (Fin 1) K := Matrix.of fun i _ => M i.succ 0
  let D : Matrix (Fin m) (Fin m) K := Matrix.of fun i j => M i.succ j.succ
  let Ainv : Matrix (Fin 1) (Fin 1) K := Matrix.of fun _ _ => (M 0 0)⁻¹
  have hAinvL : Ainv * A = 1 := by
    ext i j; fin_cases i; fin_cases j
    simp [Ainv, A, Matrix.mul_apply, inv_mul_cancel₀ h0]
  have hAinvR : A * Ainv = 1 := by
    ext i j; fin_cases i; fin_cases j
    simp [Ainv, A, Matrix.mul_apply, mul_inv_cancel₀ h0]
  let _ : Invertible A := ⟨Ainv, hAinvL, hAinvR⟩
  have hsub : M.submatrix e e = Matrix.fromBlocks A B C D := by
    ext x y; cases x <;> cases y <;> simp [e, A, B, C, D]
  have hdet_sub : (M.submatrix e e).det = M.det := Matrix.det_reindex_self e.symm M
  rw [← hdet_sub, hsub, Matrix.det_fromBlocks₁₁ A B C D]
  have hdetA : A.det = M 0 0 := by simp [A]
  have hschur : D - C * ⅟A * B =
      Matrix.of fun i j : Fin m => M i.succ j.succ - M i.succ 0 * M 0 j.succ / M 0 0 := by
    ext i j
    simp only [D, C, B, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_one, Matrix.of_apply]
    change M i.succ j.succ - M i.succ 0 * Ainv 0 0 * M 0 j.succ = _
    simp only [Ainv, Matrix.of_apply]
    ring
  rw [hdetA, hschur]

/-- Emit one Schur-complement matrix update (`3 * m^2` gates) for an `(m + 1) × (m + 1)` matrix
wire table `matW`. Returns the updated gate list and the new `m × m` wire table. -/
def emitSchurUpdateGates {F : Type*} {V : Nat} (m : Nat)
    (matW : Fin (m + 1) → Fin (m + 1) → Nat) (gs : List (DivArithGate F V)) :
    List (DivArithGate F V) × (Fin m → Fin m → Nat) :=
  let base := gs.length
  let pW := matW 0 0
  let block : List (DivArithGate F V) :=
    (List.finRange (m * m)).flatMap fun idx =>
      let i : Fin m := ⟨idx.val / m, Nat.div_lt_of_lt_mul idx.isLt⟩
      let j : Fin m := ⟨idx.val % m, Nat.mod_lt _ (by
        have := idx.isLt; rcases Nat.eq_zero_or_pos m with rfl | hm <;> omega)⟩
      let off := base + 3 * idx.val
      [.mul (matW i.succ 0) (matW 0 j.succ), .div off pW, .sub (matW i.succ j.succ) (off + 1)]
  (gs ++ block, fun i j => base + 3 * (PNP.AlgebraicNaturalProofsCore.flatMatIdx i j).val + 2)

/-- Recursive Gaussian-elimination / Schur-complement determinant emitter (`≤ m^3 + 1` gates). -/
def emitGaussianDetAux {F : Type*} [Field F] {V : Nat} :
    (m : Nat) → (Fin m → Fin m → Nat) → List (DivArithGate F V) → List (DivArithGate F V) × Nat
  | 0, _, gs => (gs ++ [.const 1], gs.length)
  | m + 1, matW, gs =>
    let pW := matW 0 0
    let (gs₁, subMatW) := emitSchurUpdateGates m matW gs
    let (gs₂, subDetW) := emitGaussianDetAux m subMatW gs₁
    (gs₂ ++ [.mul pW subDetW], gs₂.length)

/-- Explicit `O(n^3)` rational Gaussian-elimination division circuit computing `det(X)` on
`n * n` matrix variables (`size ≤ n^3 + n^2 + 1`). -/
def gaussianDetDivCircuit (F : Type*) [Field F] (n : Nat) : DivArithCircuit F (n * n) :=
  let initGs : List (DivArithGate F (n * n)) :=
    (List.finRange (n * n)).map fun idx => .var idx
  let matW : Fin n → Fin n → Nat := fun i j =>
    (PNP.AlgebraicNaturalProofsCore.flatMatIdx i j).val
  let (gsFinal, outW) := emitGaussianDetAux n matW initGs
  { gates := gsFinal, out := outW }

/-- Explicit division-free determinant circuit obtained by applying Strassen's division-elimination
theorem to `gaussianDetDivCircuit F n` around the identity matrix `I_n`. -/
def strassenDetDivFreeCircuit (F : Type) [Field F] (n : Nat) : ArithCircuit F (n * n) :=
  strassenElimDivAt (gaussianDetDivCircuit F n)
    (PNP.AlgebraicNaturalProofsCore.flatMat (1 : Matrix (Fin n) (Fin n) F)) n

private lemma flatMatIdx_div_mod {m : Nat} (i j : Fin m) :
    (PNP.AlgebraicNaturalProofsCore.flatMatIdx i j).val / m = i.val ∧
    (PNP.AlgebraicNaturalProofsCore.flatMatIdx i j).val % m = j.val := by
  have hm : 0 < m := Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
  have hj : j.val < m := j.isLt
  dsimp only [PNP.AlgebraicNaturalProofsCore.flatMatIdx]
  constructor
  · rw [Nat.mul_comm i.val m, Nat.mul_add_div hm, Nat.div_eq_of_lt hj, Nat.add_zero]
  · rw [Nat.mul_comm i.val m, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]

private lemma emitSchurUpdateGates_spec {F : Type*} [Field F] [DecidableEq F] {V m : Nat}
    (a : Fin V → F) (matW : Fin (m + 1) → Fin (m + 1) → Nat)
    (gs : List (DivArithGate F V))
    (pVals : List F) (fVals : List (FractionRing (MvPolynomial (Fin V) F)))
    (M : Matrix (Fin (m + 1)) (Fin (m + 1)) (FractionRing (MvPolynomial (Fin V) F)))
    (hvalid : divArithGatesValid 0 gs = true)
    (hp : evalPointWires? a [] gs = some pVals)
    (hf : evalFracWires? [] gs = some fVals)
    (hmat_lt : ∀ i j : Fin (m + 1), matW i j < gs.length)
    (hmat_pt : ∀ i j : Fin (m + 1), pVals.getD (matW i j) 0 = (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) F) i j)
    (hmat_fr : ∀ i j : Fin (m + 1), fVals.getD (matW i j) 0 = M i j)
    (hM00 : M 0 0 ≠ 0) :
    let res := emitSchurUpdateGates m matW gs
    ∃ ext pOut fOut,
      res.1 = gs ++ ext ∧
      ext.length = 3 * (m * m) ∧
      divArithGatesValid 0 res.1 = true ∧
      evalPointWires? a [] res.1 = some pOut ∧
      evalFracWires? [] res.1 = some fOut ∧
      (∀ i j : Fin m, res.2 i j < res.1.length) ∧
      (∀ i j : Fin m, pOut.getD (res.2 i j) 0 = (1 : Matrix (Fin m) (Fin m) F) i j) ∧
      (∀ i j : Fin m, fOut.getD (res.2 i j) 0 =
        M i.succ j.succ - M i.succ 0 * M 0 j.succ / M 0 0) := by
  have hpLen : pVals.length = gs.length := by simpa using evalPointWires?_length a gs [] pVals hp
  have hfLen : fVals.length = gs.length := by simpa using evalFracWires?_length_m3 gs [] fVals hf
  let pW := matW 0 0
  have hpair : ∀ (l : List (Fin (m * m))) (curGs : List (DivArithGate F V))
      (curP : List F) (curF : List (FractionRing (MvPolynomial (Fin V) F))) (k : Nat),
      curGs.length = gs.length + 3 * k →
      curP.length = curGs.length →
      curF.length = curGs.length →
      divArithGatesValid 0 curGs = true →
      (∀ (t : Nat) (ht : t < l.length), (l[t]'ht).val = k + t) →
      (∀ i j : Fin (m + 1), curP.getD (matW i j) 0 = (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) F) i j) →
      (∀ i j : Fin (m + 1), curF.getD (matW i j) 0 = M i j) →
      let blk := l.flatMap fun idx =>
        let i : Fin m := ⟨idx.val / m, Nat.div_lt_of_lt_mul idx.isLt⟩
        let j : Fin m := ⟨idx.val % m, Nat.mod_lt _ (by
          have := idx.isLt; rcases Nat.eq_zero_or_pos m with rfl | hm <;> omega)⟩
        let off := gs.length + 3 * idx.val
        [.mul (matW i.succ 0) (matW 0 j.succ), .div off pW, .sub (matW i.succ j.succ) (off + 1)]
      ∃ pOut fOut,
        blk.length = 3 * l.length ∧
        divArithGatesValid 0 (curGs ++ blk) = true ∧
        evalPointWires? a curP blk = some pOut ∧
        evalFracWires? curF blk = some fOut ∧
        (∀ (t : Nat) (ht : t < l.length),
          let idx := l[t]'ht
          let i : Fin m := ⟨idx.val / m, Nat.div_lt_of_lt_mul idx.isLt⟩
          let j : Fin m := ⟨idx.val % m, Nat.mod_lt _ (by
            have := idx.isLt; rcases Nat.eq_zero_or_pos m with rfl | hm <;> omega)⟩
          pOut.getD (gs.length + 3 * idx.val + 2) 0 = (1 : Matrix (Fin m) (Fin m) F) i j ∧
          fOut.getD (gs.length + 3 * idx.val + 2) 0 =
            M i.succ j.succ - M i.succ 0 * M 0 j.succ / M 0 0) := by
    intro l
    induction l with
    | nil =>
      intro curGs curP curF k _ _ _ hcv _ _ _
      exact ⟨curP, curF, rfl, by simpa using hcv, rfl, rfl, fun _ h => by simp at h⟩
    | cons idx ls ih =>
      intro curGs curP curF k hcl hpl hfl hcv hseq hcp hcf
      have hidx_eq : idx.val = k := by
        have h0 := hseq 0 (by simp)
        simp only [List.getElem_cons_zero, Nat.add_zero] at h0
        exact h0
      let i : Fin m := ⟨idx.val / m, Nat.div_lt_of_lt_mul idx.isLt⟩
      let j : Fin m := ⟨idx.val % m, Nat.mod_lt _ (by
        have := idx.isLt; rcases Nat.eq_zero_or_pos m with rfl | hm <;> omega)⟩
      let off := gs.length + 3 * idx.val
      have hoff : off = curGs.length := by omega
      let tri : List (DivArithGate F V) :=
        [.mul (matW i.succ 0) (matW 0 j.succ), .div off pW, .sub (matW i.succ j.succ) (off + 1)]
      have htri_val : divArithGatesValid 0 (curGs ++ tri) = true := by
        rw [divArithGatesValid_append, hcv, Bool.true_and]
        simp only [tri, divArithGatesValid, DivArithGate.valid, Bool.and_eq_true, decide_eq_true_eq]
        have h1 := hmat_lt i.succ 0; have h2 := hmat_lt 0 j.succ
        have h3 := hmat_lt 0 0; have h4 := hmat_lt i.succ j.succ
        exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, trivial⟩
      let vp1 := curP.getD (matW i.succ 0) 0 * curP.getD (matW 0 j.succ) 0
      let vp2 := vp1 / curP.getD pW 0
      let vp3 := curP.getD (matW i.succ j.succ) 0 - vp2
      let nextP := curP ++ [vp1] ++ [vp2] ++ [vp3]
      have hcp00 : curP.getD pW 0 = 1 := by simpa [pW] using hcp 0 0
      have hpW_val : (curP ++ [vp1]).getD pW 0 = 1 := by
        rw [getD_append_left_m3 curP _ pW 0 (by have := hmat_lt 0 0; omega), hcp00]
      have hvp2_eq : vp2 = vp1 / 1 := by dsimp only [vp2]; rw [hcp00]
      have htri_pt : evalPointWires? a curP tri = some nextP := by
        dsimp only [tri, evalPointWires?]
        rw [hpW_val, ite_neg_m3 (one_ne_zero (α := F))]
        have hget1 : (curP ++ [vp1]).getD off 0 = vp1 := by
          rw [getD_append_right_m3 curP _ off 0 (by omega), show off - curP.length = 0 by omega]
          rfl
        have hget2 : (curP ++ [vp1] ++ [vp1 / 1]).getD (matW i.succ j.succ) 0 =
            curP.getD (matW i.succ j.succ) 0 := by
          rw [getD_append_left_m3 _ _ _ 0 (by simp; have := hmat_lt i.succ j.succ; omega),
            getD_append_left_m3 _ _ _ 0 (by have := hmat_lt i.succ j.succ; omega)]
        have hget3 : (curP ++ [vp1] ++ [vp1 / 1]).getD (off + 1) 0 = vp2 := by
          rw [getD_append_right_m3 _ _ _ 0 (by simp; omega),
            show off + 1 - (curP ++ [vp1]).length = 0 by simp; omega, List.getD_cons_zero]
          exact hvp2_eq.symm
        rw [hget1, hget2, hget3, ← hvp2_eq]
      let vf1 := curF.getD (matW i.succ 0) 0 * curF.getD (matW 0 j.succ) 0
      let vf2 := vf1 / curF.getD pW 0
      let vf3 := curF.getD (matW i.succ j.succ) 0 - vf2
      let nextF := curF ++ [vf1] ++ [vf2] ++ [vf3]
      have hcf00 : curF.getD pW 0 = M 0 0 := hcf 0 0
      have hfW_val : (curF ++ [vf1]).getD pW 0 = M 0 0 := by
        rw [getD_append_left_m3 curF _ pW 0 (by have := hmat_lt 0 0; omega), hcf00]
      have hvf2_eq : vf2 = vf1 / M 0 0 := by dsimp only [vf2]; rw [hcf00]
      have htri_fr : evalFracWires? curF tri = some nextF := by
        dsimp only [tri, evalFracWires?]
        rw [hfW_val, ite_neg_m3 hM00]
        have hget1 : (curF ++ [vf1]).getD off 0 = vf1 := by
          rw [getD_append_right_m3 curF _ off 0 (by omega), show off - curF.length = 0 by omega]
          rfl
        have hget2 : (curF ++ [vf1] ++ [vf1 / M 0 0]).getD (matW i.succ j.succ) 0 =
            curF.getD (matW i.succ j.succ) 0 := by
          rw [getD_append_left_m3 _ _ _ 0 (by simp; have := hmat_lt i.succ j.succ; omega),
            getD_append_left_m3 _ _ _ 0 (by have := hmat_lt i.succ j.succ; omega)]
        have hget3 : (curF ++ [vf1] ++ [vf1 / M 0 0]).getD (off + 1) 0 = vf2 := by
          rw [getD_append_right_m3 _ _ _ 0 (by simp; omega),
            show off + 1 - (curF ++ [vf1]).length = 0 by simp; omega, List.getD_cons_zero]
          exact hvf2_eq.symm
        rw [hget1, hget2, hget3, ← hvf2_eq]
      have hnextP_mat : ∀ r s : Fin (m + 1),
          nextP.getD (matW r s) 0 = (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) F) r s := fun r s => by
        have hlt := hmat_lt r s
        dsimp only [nextP]
        rw [getD_append_left_m3 _ _ _ 0 (by simp; omega),
          getD_append_left_m3 _ _ _ 0 (by simp; omega),
          getD_append_left_m3 _ _ _ 0 (by omega)]
        exact hcp r s
      have hnextF_mat : ∀ r s : Fin (m + 1), nextF.getD (matW r s) 0 = M r s := fun r s => by
        have hlt := hmat_lt r s
        dsimp only [nextF]
        rw [getD_append_left_m3 _ _ _ 0 (by simp; omega),
          getD_append_left_m3 _ _ _ 0 (by simp; omega),
          getD_append_left_m3 _ _ _ 0 (by omega)]
        exact hcf r s
      obtain ⟨pOut, fOut, hblen, hval_out, hp_out, hf_out, hget_out⟩ :=
        ih (curGs ++ tri) nextP nextF (k + 1)
          (by simp [tri, hcl]; omega) (by simp [nextP, tri, hpl])
          (by simp [nextF, tri, hfl]) htri_val
          (fun t ht => by
            have := hseq (t + 1) (by simp; omega)
            simp only [List.getElem_cons_succ] at this
            omega)
          hnextP_mat hnextF_mat
      refine ⟨pOut, fOut, by rw [List.flatMap_cons, List.length_append, hblen]; simp; omega,
        by rw [List.flatMap_cons, ← List.append_assoc]; exact hval_out,
        by
          simp only [List.flatMap_cons]
          rw [evalPointWires?_append a tri _ curP nextP htri_pt]; exact hp_out,
        by
          simp only [List.flatMap_cons]
          rw [evalFracWires?_append tri _ curF nextF htri_fr]; exact hf_out,
        fun t ht => ?_⟩
      cases t with
      | zero =>
        simp only [List.getElem_cons_zero]
        have hp_pre : pOut.getD (off + 2) 0 = nextP.getD (off + 2) 0 :=
          evalPointWires?_prefix_getD a _ nextP pOut hp_out (off + 2) (by simp [nextP]; omega)
        have hf_pre : fOut.getD (off + 2) 0 = nextF.getD (off + 2) 0 :=
          evalFracWires?_prefix_getD_m3 _ nextF fOut hf_out (off + 2) (by simp [nextF]; omega)
        have hnp3 : nextP.getD (off + 2) 0 = vp3 := by
          dsimp only [nextP]
          rw [getD_append_right_m3 _ _ _ 0 (by simp; omega),
            show off + 2 - (curP ++ [vp1] ++ [vp2]).length = 0 by simp; omega]; rfl
        have hnf3 : nextF.getD (off + 2) 0 = vf3 := by
          dsimp only [nextF]
          rw [getD_append_right_m3 _ _ _ 0 (by simp; omega),
            show off + 2 - (curF ++ [vf1] ++ [vf2]).length = 0 by simp; omega]; rfl
        change pOut.getD (off + 2) 0 = (1 : Matrix (Fin m) (Fin m) F) i j ∧
          fOut.getD (off + 2) 0 = M i.succ j.succ - M i.succ 0 * M 0 j.succ / M 0 0
        rw [hp_pre, hf_pre, hnp3, hnf3]
        constructor
        · dsimp only [vp3, vp2, vp1, pW]
          rw [hcp i.succ j.succ, hcp i.succ 0, hcp 0 j.succ, hcp 0 0]
          simp [Matrix.one_apply]
        · dsimp only [vf3, vf2, vf1, pW]
          rw [hcf i.succ j.succ, hcf i.succ 0, hcf 0 j.succ, hcf 0 0]
      | succ t' =>
        have ht' : t' < ls.length := by simp at ht; omega
        exact hget_out t' ht'
  obtain ⟨pOut, fOut, hblen, hval_out, hp_out, hf_out, hget_out⟩ :=
    hpair (List.finRange (m * m)) gs pVals fVals 0 (by simp) hpLen hfLen hvalid
      (fun t ht => by simp [List.getElem_finRange]) hmat_pt hmat_fr
  dsimp only [emitSchurUpdateGates]
  refine ⟨_, pOut, fOut, rfl, by simpa using hblen, hval_out,
    by rw [evalPointWires?_append a gs _ [] pVals hp]; exact hp_out,
    by rw [evalFracWires?_append gs _ [] fVals hf]; exact hf_out, ?_, ?_, ?_⟩
  · intro i j
    rw [List.length_append, hblen, List.length_finRange]
    have hlt := (PNP.AlgebraicNaturalProofsCore.flatMatIdx i j).isLt
    omega
  · intro i j
    let idx := PNP.AlgebraicNaturalProofsCore.flatMatIdx i j
    let fr := List.finRange (m * m)
    have hget := (hget_out idx.val (by simp)).1
    have hfr_idx : fr[idx.val]'(by simp [fr]) = idx := by apply Fin.ext; simp [fr]
    have hstep : ∀ (x : Fin (m * m)), x = idx →
        pOut.getD (gs.length + 3 * x.val + 2) 0 =
          (1 : Matrix (Fin m) (Fin m) F)
            ⟨x.val / m, Nat.div_lt_of_lt_mul x.isLt⟩
            ⟨x.val % m, Nat.mod_lt _ (by
              have := x.isLt; rcases Nat.eq_zero_or_pos m with rfl | hm <;> omega)⟩ →
        pOut.getD (gs.length + 3 * idx.val + 2) 0 = (1 : Matrix (Fin m) (Fin m) F) i j := by
      rintro _ rfl h
      have hdm := flatMatIdx_div_mod i j
      rw [h]
      exact congrArg₂ (fun a b : Fin m => (1 : Matrix (Fin m) (Fin m) F) a b)
        (Fin.ext hdm.1) (Fin.ext hdm.2)
    exact hstep _ hfr_idx hget
  · intro i j
    let idx := PNP.AlgebraicNaturalProofsCore.flatMatIdx i j
    let fr := List.finRange (m * m)
    have hget := (hget_out idx.val (by simp)).2
    have hfr_idx : fr[idx.val]'(by simp [fr]) = idx := by apply Fin.ext; simp [fr]
    have hstep : ∀ (x : Fin (m * m)), x = idx →
        fOut.getD (gs.length + 3 * x.val + 2) 0 =
          M (⟨x.val / m, Nat.div_lt_of_lt_mul x.isLt⟩ : Fin m).succ
              (⟨x.val % m, Nat.mod_lt _ (by
                have := x.isLt; rcases Nat.eq_zero_or_pos m with rfl | hm <;> omega)⟩ : Fin m).succ -
            M (⟨x.val / m, Nat.div_lt_of_lt_mul x.isLt⟩ : Fin m).succ 0 *
              M 0 (⟨x.val % m, Nat.mod_lt _ (by
                have := x.isLt; rcases Nat.eq_zero_or_pos m with rfl | hm <;> omega)⟩ : Fin m).succ /
              M 0 0 →
        fOut.getD (gs.length + 3 * idx.val + 2) 0 =
          M i.succ j.succ - M i.succ 0 * M 0 j.succ / M 0 0 := by
      rintro _ rfl h
      have hdm := flatMatIdx_div_mod i j
      rw [h]
      exact congrArg₂ (fun a b : Fin m => M a.succ b.succ - M a.succ 0 * M 0 b.succ / M 0 0)
        (Fin.ext hdm.1) (Fin.ext hdm.2)
    exact hstep _ hfr_idx hget

private lemma emitGaussianDetAux_spec {F : Type*} [Field F] [DecidableEq F] {V : Nat}
    (a : Fin V → F) :
    ∀ (m : Nat) (matW : Fin m → Fin m → Nat) (gs : List (DivArithGate F V))
      (pVals : List F) (fVals : List (FractionRing (MvPolynomial (Fin V) F)))
      (M : Matrix (Fin m) (Fin m) (FractionRing (MvPolynomial (Fin V) F))),
      divArithGatesValid 0 gs = true →
      evalPointWires? a [] gs = some pVals →
      evalFracWires? [] gs = some fVals →
      (∀ i j : Fin m, matW i j < gs.length) →
      (∀ i j : Fin m, pVals.getD (matW i j) 0 = (1 : Matrix (Fin m) (Fin m) F) i j) →
      (∀ i j : Fin m, fVals.getD (matW i j) 0 = M i j) →
      let res := emitGaussianDetAux m matW gs
      ∃ ext pOut fOut,
        res.1 = gs ++ ext ∧
        ext.length ≤ m ^ 3 + 1 ∧
        divArithGatesValid 0 res.1 = true ∧
        res.2 < res.1.length ∧
        evalPointWires? a [] res.1 = some pOut ∧
        evalFracWires? [] res.1 = some fOut ∧
        fOut.getD res.2 0 = M.det := by
  intro m
  induction m with
  | zero =>
    intro matW gs pVals fVals M hval hp hf _ _ _
    have hpLen : pVals.length = gs.length := by simpa using evalPointWires?_length a gs [] pVals hp
    have hfLen : fVals.length = gs.length := by simpa using evalFracWires?_length_m3 gs [] fVals hf
    dsimp only [emitGaussianDetAux]
    refine ⟨[.const 1], pVals ++ [1], fVals ++ [algebraMap (MvPolynomial (Fin V) F) _ (MvPolynomial.C 1)],
      rfl, by simp, ?_, by simp,
      by rw [evalPointWires?_append a gs _ [] pVals hp]; rfl,
      by rw [evalFracWires?_append gs _ [] fVals hf]; rfl, ?_⟩
    · rw [divArithGatesValid_append, hval, Bool.true_and]; rfl
    · rw [getD_append_right_m3 fVals _ _ 0 (by omega), hfLen, Nat.sub_self, List.getD_cons_zero]
      simp [Matrix.det_isEmpty]
  | succ k ih =>
    intro matW gs pVals fVals M hval hp hf hlt hpt hfr
    have hM00 : M 0 0 ≠ 0 := by
      have hp00 : pVals.getD (matW 0 0) 0 = 1 := by simpa using hpt 0 0
      obtain ⟨fFinal, hf', _, _, _, hall, _⟩ :=
        evalPointWires?_to_evalFracWires? a gs [] [] [] pVals rfl rfl (fun _ h => nomatch h) hval hp
      have hfeq : fFinal = fVals := by rw [hf] at hf'; exact Option.some.inj hf'.symm
      subst hfeq
      have hlenP : pVals.length = gs.length := by simpa using evalPointWires?_length a gs [] pVals hp
      obtain ⟨hq, hfq, hpq⟩ := hall (matW 0 0) (by rw [hlenP]; exact hlt 0 0)
      intro h0
      rw [hfr 0 0, h0] at hfq
      have hnum0 : ((canonNumDenWires [] gs).getD (matW 0 0) (0, 1)).1 = 0 := by
        have hq' : algebraMap (MvPolynomial (Fin V) F) (FractionRing (MvPolynomial (Fin V) F))
            ((canonNumDenWires [] gs).getD (matW 0 0) (0, 1)).2 ≠ 0 := fun hq0 => by
          have : ((canonNumDenWires [] gs).getD (matW 0 0) (0, 1)).2 = 0 :=
            IsFractionRing.injective (MvPolynomial (Fin V) F)
              (FractionRing (MvPolynomial (Fin V) F)) (by rw [map_zero]; exact hq0)
          exact hq (by rw [this]; simp)
        have h1 : algebraMap (MvPolynomial (Fin V) F) (FractionRing (MvPolynomial (Fin V) F))
            ((canonNumDenWires [] gs).getD (matW 0 0) (0, 1)).1 = 0 :=
          (div_eq_zero_iff.mp hfq.symm).resolve_right hq'
        exact IsFractionRing.injective (MvPolynomial (Fin V) F)
          (FractionRing (MvPolynomial (Fin V) F)) (by rw [map_zero]; exact h1)
      rw [hnum0, map_zero, zero_div] at hpq
      rw [hp00] at hpq
      exact one_ne_zero hpq
    let S : Matrix (Fin k) (Fin k) (FractionRing (MvPolynomial (Fin V) F)) :=
      Matrix.of fun i j => M i.succ j.succ - M i.succ 0 * M 0 j.succ / M 0 0
    obtain ⟨ext₁, p₁, f₁, heq₁, hlen₁, hval₁, hp₁, hf₁, hsub_lt, hsub_pt, hsub_fr⟩ :=
      emitSchurUpdateGates_spec a matW gs pVals fVals M hval hp hf hlt hpt hfr hM00
    set res₁ := emitSchurUpdateGates k matW gs
    obtain ⟨ext₂, p₂, f₂, heq₂, hlen₂, hval₂, hout₂, hp₂, hf₂, hdet₂⟩ :=
      ih res₁.2 res₁.1 p₁ f₁ S hval₁ hp₁ hf₁ hsub_lt hsub_pt hsub_fr
    set res₂ := emitGaussianDetAux k res₁.2 res₁.1
    have hp₂_len : p₂.length = res₂.1.length := by
      simpa using evalPointWires?_length a res₂.1 [] p₂ hp₂
    have hf₂_len : f₂.length = res₂.1.length := by
      simpa using evalFracWires?_length_m3 res₂.1 [] f₂ hf₂
    have h00_lt : matW 0 0 < res₂.1.length := by
      rw [heq₂, heq₁, List.length_append, List.length_append]; have := hlt 0 0; omega
    have hval_fin : divArithGatesValid 0 (res₂.1 ++ [.mul (matW 0 0) res₂.2]) = true := by
      rw [divArithGatesValid_append, hval₂, Bool.true_and]
      simp [divArithGatesValid, DivArithGate.valid, h00_lt, hout₂]
    have hf₂_00 : f₂.getD (matW 0 0) 0 = M 0 0 := by
      have hf' : evalFracWires? [] (gs ++ (ext₁ ++ ext₂)) = some f₂ := by
        rw [← List.append_assoc, ← heq₁, ← heq₂]; exact hf₂
      rw [evalFracWires?_append gs (ext₁ ++ ext₂) [] fVals hf] at hf'
      rw [evalFracWires?_prefix_getD_m3 (ext₁ ++ ext₂) fVals f₂ hf' (matW 0 0) (by
        rw [evalFracWires?_length_m3 gs [] fVals hf]; simpa using hlt 0 0)]
      exact hfr 0 0
    dsimp only [emitGaussianDetAux]
    refine ⟨ext₁ ++ ext₂ ++ [.mul (matW 0 0) res₂.2],
      p₂ ++ [p₂.getD (matW 0 0) 0 * p₂.getD res₂.2 0],
      f₂ ++ [f₂.getD (matW 0 0) 0 * f₂.getD res₂.2 0],
      ?_, ?_, hval_fin,
      by change res₂.1.length < (res₂.1 ++ [DivArithGate.mul (matW 0 0) res₂.2]).length; simp,
      by change evalPointWires? a [] (res₂.1 ++ [DivArithGate.mul (matW 0 0) res₂.2]) = _
         rw [evalPointWires?_append a res₂.1 _ [] p₂ hp₂]; rfl,
      by change evalFracWires? [] (res₂.1 ++ [DivArithGate.mul (matW 0 0) res₂.2]) = _
         rw [evalFracWires?_append res₂.1 _ [] f₂ hf₂]; rfl, ?_⟩
    · change res₂.1 ++ [.mul (matW 0 0) res₂.2] = _
      simp [heq₂, heq₁, List.append_assoc]
    · simp only [List.length_append, List.length_singleton, hlen₁]
      have hcube : (k + 1) ^ 3 + 1 = k ^ 3 + 3 * k ^ 2 + 3 * k + 2 := by ring
      nlinarith
    · change (f₂ ++ [f₂.getD (matW 0 0) 0 * f₂.getD res₂.2 0]).getD res₂.1.length 0 = M.det
      rw [getD_append_right_m3 f₂ _ _ 0 (by omega), hf₂_len, Nat.sub_self, List.getD_cons_zero,
        hf₂_00, hdet₂]
      exact (det_succ_eq_topLeft_mul_schur M hM00).symm

/-- The formal `n × n` determinant polynomial `detPoly F n` has `totalDegree ≤ n`. -/
theorem totalDegree_detPoly_le (F : Type) [CommRing F] (n : Nat) :
    (PNP.MultilinearFormulaAndLogProdCore.detPoly F n).totalDegree ≤ n := by
  rw [PNP.MultilinearFormulaAndLogProdCore.detPoly_eq_sum_perm]
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans ?_
  refine Finset.sup_le fun σ _ => ?_
  have hsmul : ∀ (z : Int) (p : MvPolynomial (Fin (n * n)) F), (z • p).totalDegree ≤ p.totalDegree := by
    intro z p
    rw [zsmul_eq_mul]
    exact (MvPolynomial.totalDegree_mul _ _).trans (by
      have h0 : ((z : MvPolynomial (Fin (n * n)) F)).totalDegree = 0 := by
        rw [← map_intCast (MvPolynomial.C : F →+* MvPolynomial (Fin (n * n)) F) z,
          MvPolynomial.totalDegree_C]
      rw [h0, Nat.zero_add])
  refine (hsmul _ _).trans ?_
  refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
  have hle : ∑ i : Fin n,
      (MvPolynomial.X (PNP.AlgebraicNaturalProofsCore.flatMatIdx i (σ i)) :
        MvPolynomial (Fin (n * n)) F).totalDegree ≤ ∑ _i : Fin n, 1 := by
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases hF : Nontrivial F
    · rw [MvPolynomial.totalDegree_X]
    · have := not_nontrivial_iff_subsingleton.mp hF
      rw [Subsingleton.elim (MvPolynomial.X _ : MvPolynomial (Fin (n * n)) F) 0]
      simp
  simpa using hle

/-- **Application 3 — Gaussian Elimination / Schur Complement → Division-Free Determinant Circuit
(`strassen_det_div_free_ub`):**
Over EVERY field `F` (including `𝔽₂`!), the `O(n^3)` rational Gaussian-elimination division
circuit `gaussianDetDivCircuit F n`:
1. Is well-formed of size `≤ n^3 + n^2 + 1`,
2. Is defined at the identity matrix `I_n` (`flatMat 1`),
3. Formally computes `detPoly F n` in `FractionRing (MvPolynomial (Fin (n * n)) F)`, and
4. Compiles via Strassen's division-elimination theorem into an explicit division-free
   `ArithCircuit F (n * n)` (`strassenDetDivFreeCircuit F n`) computing `detPoly F n` identically
   in `MvPolynomial (Fin (n * n)) F` with `O(n^5)` gate count
   `≤ 3 * (n + 1)^2 * (n^3 + n^2 + 1) + n + 2 * (n * n)`! -/
theorem strassen_det_div_free_ub (F : Type) [Field F] [DecidableEq F] (n : Nat) :
    let G := gaussianDetDivCircuit F n
    let D := strassenDetDivFreeCircuit F n
    let I_n := PNP.AlgebraicNaturalProofsCore.flatMat (1 : Matrix (Fin n) (Fin n) F)
    G.WellFormed = true ∧
    G.size ≤ n ^ 3 + n ^ 2 + 1 ∧
    G.DefinedAtPoint I_n ∧
    G.evalFrac? = some (algebraMap (MvPolynomial (Fin (n * n)) F) _
      (PNP.MultilinearFormulaAndLogProdCore.detPoly F n)) ∧
    D.WellFormed = true ∧
    D.size ≤ 3 * (n + 1) ^ 2 * (n ^ 3 + n ^ 2 + 1) + n + 2 * (n * n) ∧
    D.toMvPoly = PNP.MultilinearFormulaAndLogProdCore.detPoly F n := by
  let I_n := PNP.AlgebraicNaturalProofsCore.flatMat (1 : Matrix (Fin n) (Fin n) F)
  let initGs : List (DivArithGate F (n * n)) := (List.finRange (n * n)).map fun idx => .var idx
  have hinit_aux : ∀ (l : List (Fin (n * n))) (pAcc : List F)
      (fAcc : List (FractionRing (MvPolynomial (Fin (n * n)) F))),
      divArithGatesValid pAcc.length (l.map fun idx => DivArithGate.var (F := F) idx) = true ∧
      evalPointWires? I_n pAcc (l.map fun idx => DivArithGate.var (F := F) idx) =
        some (pAcc ++ l.map I_n) ∧
      evalFracWires? fAcc (l.map fun idx => DivArithGate.var (F := F) idx) =
        some (fAcc ++ l.map fun idx => algebraMap (MvPolynomial (Fin (n * n)) F) _ (MvPolynomial.X idx)) := by
    intro l
    induction l with
    | nil => intro pAcc fAcc; simp [divArithGatesValid, evalPointWires?, evalFracWires?]
    | cons idx ls ih =>
      intro pAcc fAcc
      obtain ⟨hv, hp, hf⟩ := ih (pAcc ++ [I_n idx])
        (fAcc ++ [algebraMap (MvPolynomial (Fin (n * n)) F) _ (MvPolynomial.X idx)])
      refine ⟨?_, ?_, ?_⟩
      · simp only [List.map_cons, divArithGatesValid, DivArithGate.valid, Bool.true_and]
        simpa [List.length_append] using hv
      · simp only [List.map_cons, evalPointWires?]
        simpa [List.append_assoc] using hp
      · simp only [List.map_cons, evalFracWires?]
        simpa [List.append_assoc] using hf
  obtain ⟨hinit_val, hinit_pt, hinit_fr⟩ := hinit_aux (List.finRange (n * n)) [] []
  simp only [List.length_nil, List.nil_append] at hinit_val hinit_pt hinit_fr
  let matW : Fin n → Fin n → Nat := fun i j => (PNP.AlgebraicNaturalProofsCore.flatMatIdx i j).val
  let M : Matrix (Fin n) (Fin n) (FractionRing (MvPolynomial (Fin (n * n)) F)) :=
    Matrix.of fun i j =>
      algebraMap (MvPolynomial (Fin (n * n)) F) _
        (MvPolynomial.X (PNP.AlgebraicNaturalProofsCore.flatMatIdx i j))
  have hmat_lt : ∀ i j : Fin n, matW i j < initGs.length := fun i j => by
    simp [initGs, matW, (PNP.AlgebraicNaturalProofsCore.flatMatIdx i j).isLt]
  have hmat_pt : ∀ i j : Fin n,
      ((List.finRange (n * n)).map I_n).getD (matW i j) 0 = (1 : Matrix (Fin n) (Fin n) F) i j := by
    intro i j
    have hlt : matW i j < ((List.finRange (n * n)).map I_n).length := by
      simp [matW, (PNP.AlgebraicNaturalProofsCore.flatMatIdx i j).isLt]
    rw [List.getD_eq_getElem _ _ hlt, List.getElem_map, List.getElem_finRange]
    exact PNP.AlgebraicNaturalProofsCore.flatMat_flatMatIdx (1 : Matrix (Fin n) (Fin n) F) i j
  have hmat_fr : ∀ i j : Fin n,
      ((List.finRange (n * n)).map fun idx =>
        algebraMap (MvPolynomial (Fin (n * n)) F) (FractionRing (MvPolynomial (Fin (n * n)) F))
          (MvPolynomial.X idx)).getD (matW i j) 0 = M i j := by
    intro i j
    have hlt : matW i j < ((List.finRange (n * n)).map fun idx =>
        algebraMap (MvPolynomial (Fin (n * n)) F) (FractionRing (MvPolynomial (Fin (n * n)) F))
          (MvPolynomial.X idx)).length := by
      simp [matW, (PNP.AlgebraicNaturalProofsCore.flatMatIdx i j).isLt]
    rw [List.getD_eq_getElem _ _ hlt, List.getElem_map, List.getElem_finRange]
    rfl
  obtain ⟨ext, pOut, fOut, heq, hlen, hval, hout, hpOut, hfOut, hdet⟩ :=
    emitGaussianDetAux_spec I_n n matW initGs _ _ M hinit_val hinit_pt hinit_fr
      hmat_lt hmat_pt hmat_fr
  have hMdet : M.det = algebraMap (MvPolynomial (Fin (n * n)) F) _
      (PNP.MultilinearFormulaAndLogProdCore.detPoly F n) := by
    unfold PNP.MultilinearFormulaAndLogProdCore.detPoly
    rw [RingHom.map_det]
    rfl
  let G := gaussianDetDivCircuit F n
  have hG_wf : G.WellFormed = true := by
    simp only [DivArithCircuit.WellFormed, G, gaussianDetDivCircuit, Bool.and_eq_true,
      decide_eq_true_eq]
    exact ⟨hval, hout⟩
  have hG_sz : G.size ≤ n ^ 3 + n ^ 2 + 1 := by
    change (emitGaussianDetAux n matW initGs).1.length ≤ _
    rw [heq, List.length_append]
    have hi : initGs.length = n * n := by simp [initGs]
    rw [hi, show n ^ 2 = n * n by ring]
    omega
  have hG_def : G.DefinedAtPoint I_n := by
    change ((evalPointWires? I_n [] (emitGaussianDetAux n matW initGs).1).map
      (fun vals => vals.getD (emitGaussianDetAux n matW initGs).2 0)).isSome = true
    rw [hpOut]; rfl
  have hG_frac : G.evalFrac? = some (algebraMap (MvPolynomial (Fin (n * n)) F) _
      (PNP.MultilinearFormulaAndLogProdCore.detPoly F n)) := by
    change (evalFracWires? [] (emitGaussianDetAux n matW initGs).1).map
      (fun vals => vals.getD (emitGaussianDetAux n matW initGs).2 0) = _
    rw [hfOut]
    simp only [Option.map_some, Option.some.injEq]
    rw [hdet, hMdet]
  obtain ⟨hD_wf, hD_sz, _, hD_poly⟩ :=
    strassen_division_elimination_at_point G I_n n hG_wf hG_def
  have hD_sz' : (strassenDetDivFreeCircuit F n).size ≤
      3 * (n + 1) ^ 2 * (n ^ 3 + n ^ 2 + 1) + n + 2 * (n * n) := by
    have hmul : 3 * (n + 1) ^ 2 * G.size ≤ 3 * (n + 1) ^ 2 * (n ^ 3 + n ^ 2 + 1) :=
      Nat.mul_le_mul_left _ hG_sz
    change (strassenElimDivAt G I_n n).size ≤ _
    omega
  exact ⟨hG_wf, hG_sz, hG_def, hG_frac, hD_wf, hD_sz',
    (hD_poly _ (totalDegree_detPoly_le F n) hG_frac).1⟩

end PNP.StrassenDivisionEliminationTheorem
