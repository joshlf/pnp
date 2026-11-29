import PNP.PV1ToExtendedFregeCongruence

/-!
# Cobham `PV₁` Defining Equations in Polynomial-Size Extended Frege

This module proves uniform polynomial-size extension-free (`EF0`) derivations for all 14 pure
quantifier-free Cobham defining equations (`PV1EqAx false`) of Stephen Cook's bounded-arithmetic
calculus `PV₁`: `zeroAx`, `projAx`, `halfS0`, `halfS1`, `condZero`, `condNz`, `eqBTrue`,
`eqBFalse`, `leBTrue`, `leBFalse`, `compAx`, `lrnBase`, `lrnStepEven`, and `lrnStepOdd`.

The headline theorem `ef_pv1EqAx` is choice-free (`[propext, Quot.sound]`) and supplies the
axiomatic base layer for the full `PV₁` sequent translation into Extended Frege in
`PNP.PV1ToExtendedFregeTranslation`.
-/

set_option maxHeartbeats 1600000
set_option maxRecDepth 20000

namespace PNP.PV1ToExtendedFregeEqAxioms

open PNP.BoundedDepthFregeAndInterpolation
open PNP.ExtendedFregeTFNPWitnessing
open PNP.PV1BoundedArithmetic
open PNP.PV1ToExtendedFregeCore
open PNP.PV1ToExtendedFregeAxioms
open PNP.PV1ToExtendedFregeVectorAlgebra
open PNP.PV1ToExtendedFregeCongruence

/-! ## Section 1: Uniform Polynomial-Size `EF0` Proofs of All 14 `PV1EqAx` Schemas -/

section PV1Axioms

/-! ### `PolyBound` Composition Helpers -/

private theorem poly_const (c n : ℕ) : c ≤ (PolyBound.const c).eval n := by
  rw [PolyBound.eval_const]; omega

private theorem poly_add {p q : PolyBound} {n a b : ℕ}
    (ha : a ≤ p.eval n) (hb : b ≤ q.eval n) : a + b ≤ (p.add q).eval n :=
  Nat.le_trans (Nat.add_le_add ha hb) (PolyBound.le_eval_add p q n)

private theorem poly_mul {p q : PolyBound} {n a b : ℕ}
    (ha : a ≤ p.eval n) (hb : b ≤ q.eval n) : a * b ≤ (p.mul q).eval n := by
  rw [PolyBound.eval_mul]; exact Nat.mul_le_mul ha hb

private theorem poly_max {p q : PolyBound} {n a b : ℕ}
    (ha : a ≤ p.eval n) (hb : b ≤ q.eval n) : max a b ≤ (p.max q).eval n :=
  Nat.max_le.2
    ⟨Nat.le_trans ha (PolyBound.le_eval_max_left p q n),
     Nat.le_trans hb (PolyBound.le_eval_max_right p q n)⟩

private theorem poly_sub_le {p : PolyBound} {n a b : ℕ} (ha : a ≤ p.eval n) : a - b ≤ p.eval n :=
  Nat.le_trans (Nat.sub_le a b) ha

private theorem poly_comp {p q : PolyBound} {n a : ℕ} (ha : a ≤ q.eval n) : p.eval a ≤ (p.comp q).eval n :=
  Nat.le_trans (p.eval_mono ha) (p.le_eval_comp q n)

private theorem poly_add_left {p q : PolyBound} {n a : ℕ} (ha : a ≤ p.eval n) : a ≤ (p.add q).eval n :=
  Nat.le_trans ha (PolyBound.le_eval_add_left p q n)

private theorem poly_add_right {p q : PolyBound} {n a : ℕ} (ha : a ≤ q.eval n) : a ≤ (p.add q).eval n :=
  Nat.le_trans ha (PolyBound.le_eval_add_right p q n)

private theorem ef0_le_poly {M : ℕ} {hyps : List (FregeFormula M)} {φ : FregeFormula M}
    {B : ℕ} {P : PolyBound} {n : ℕ} (h : B ≤ P.eval n) (d : EF0 hyps φ B) :
    Nonempty (EF0 hyps φ (P.eval n)) := ⟨EF0.le h d⟩

/-! ### Bit-Vector, Constant, Disjunction, and `min` Helpers -/

private theorem vecPadF_eq_of_eq_pad {M w₁ w₂ : ℕ}
    (u : Fin w₁ → FregeFormula M) (v : Fin w₂ → FregeFormula M)
    (h : ∀ j : Fin w₁, u j = vecPadF v j.val) (hw : w₂ ≤ w₁) (r : ℕ) :
    vecPadF u r = vecPadF v r := by
  by_cases hr : r < w₁
  · dsimp only [vecPadF]; rw [dite_eq_left hr]; exact h ⟨r, hr⟩
  · rw [vecPadF_eq_falsum u (Nat.le_of_not_lt hr), vecPadF_eq_falsum v (by omega)]

private theorem vecPadF_trunc {M w₁ w₂ : ℕ} (u : Fin w₂ → FregeFormula M) (hw : w₂ ≤ w₁) (r : ℕ) :
    vecPadF (fun j : Fin w₁ => vecPadF u j.val) r = vecPadF u r :=
  vecPadF_eq_of_eq_pad _ u (fun _ => rfl) hw r

private theorem vecPadF_of_lt {M w : ℕ} (u : Fin w → FregeFormula M) {r : ℕ} (hr : r < w) :
    vecPadF u r = u ⟨r, hr⟩ := by
  dsimp only [vecPadF]; exact dite_eq_left hr

private theorem argVecF_packVecsF_fun {k w M : ℕ}
    (vs : Fin k → Fin w → FregeFormula M) (i : Fin k) :
    argVecF (packVecsF vs) i = vs i :=
  funext fun j => argVecF_packVecsF vs i j

private theorem vecPadF_shiftVecF {M w : ℕ} (u : Fin w → FregeFormula M) (sh r : ℕ) :
    vecPadF (shiftVecF u sh) r = if r < w then vecPadF u (sh + r) else FregeFormula.falsum := by
  by_cases hr : r < w
  · rw [vecPadF, dite_eq_left hr]; simp only [hr, ↓reduceIte]; rfl
  · rw [vecPadF_eq_falsum _ (Nat.le_of_not_lt hr)]; simp only [hr, ↓reduceIte]

private def termOutOf {ctx M : ℕ} {t : PV1Term false ctx} {n : ℕ} {hyps : List (FregeFormula M)}
    {inF inNeg : Fin (ctx * n) → FregeFormula M} {g : ℕ → FregeFormula M}
    (_h : HasGates hyps (pv1FuncCircuit t.toFunc n).gates inF inNeg g) :
    Fin ((lenPoly t.toFunc).eval n) → FregeFormula M :=
  termOutF t n inF inNeg g

private def qfOutOf {ctx M : ℕ} {φ : PV1QFFormula false ctx} {n : ℕ} {hyps : List (FregeFormula M)}
    {inF inNeg : Fin (ctx * n) → FregeFormula M} {g : ℕ → FregeFormula M}
    (_h : HasGates hyps (qfCircuit n φ).gates inF inNeg g) : FregeFormula M :=
  qfOutF n φ inF inNeg g

private def compInFOf {m k M : ℕ} {gF : PV1Func false m} {hsF : Fin m → PV1Func false k}
    {w : ℕ} {hyps : List (FregeFormula M)} {inF inNeg : Fin (k * w) → FregeFormula M}
    {g : ℕ → FregeFormula M}
    (sp : PV1FuncEFSpec (.comp gF hsF) w hyps inF inNeg g) :
    Fin (m * (maxPolyFin fun j => lenPoly (hsF j)).eval w) → FregeFormula M :=
  packVecsF fun j r =>
    vecPadF (outVecF (pv1FuncCircuit (hsF j) w) inF
      (fun v => g (sp.1.offH j + v.val))
      (fun idx => g (sp.1.offH j + k * w + idx))) r.val

private theorem zeroTerm_padBot {ctx M : ℕ} (n : ℕ) {hyps : List (FregeFormula M)}
    {inF inNeg : Fin (ctx * n) → FregeFormula M} {g : ℕ → FregeFormula M}
    (h : HasGates hyps (pv1FuncCircuit (zeroTerm (b := false) (ctx := ctx)).toFunc n).gates
      inF inNeg g) (r : ℕ) :
    vecPadF (termOutF (zeroTerm (b := false) (ctx := ctx)) n inF inNeg g) r =
      FregeFormula.falsum := by
  let wMid := (maxPolyFin fun i : Fin 0 => lenPoly (Fin.elim0 i : PV1Term false ctx).toFunc).eval n
  let sp := pv1FuncCircuit_hasGates
    (.comp (.zero 0) (fun i => (Fin.elim0 i : PV1Term false ctx).toFunc)) n h
  let hz := (pv1FuncCircuit_hasGates (.zero 0) wMid sp.2.2.1).down
  by_cases hr : r < (lenPoly (zeroTerm (b := false) (ctx := ctx)).toFunc).eval n
  · dsimp only [vecPadF, termOutF]
    rw [dite_eq_left hr]
    change outVecF (pv1FuncCircuit
      (.comp (.zero 0) (fun i => (Fin.elim0 i : PV1Term false ctx).toFunc)) n)
      inF inNeg g ⟨r, hr⟩ = FregeFormula.falsum
    rw [sp.2.2.2 ⟨r, hr⟩]
    by_cases hr2 : r < (lenPoly (.zero 0 : PV1Func false 0)).eval wMid
    · dsimp only [vecPadF]; rw [dite_eq_left hr2]; exact hz ⟨r, hr2⟩
    · exact vecPadF_eq_falsum _ (Nat.le_of_not_lt hr2)
  · exact vecPadF_eq_falsum _ (Nat.le_of_not_lt hr)

private theorem oneTerm_pad {ctx M : ℕ} (n : ℕ) {hyps : List (FregeFormula M)}
    {inF inNeg : Fin (ctx * n) → FregeFormula M} {g : ℕ → FregeFormula M}
    (h : HasGates hyps (pv1FuncCircuit (oneTerm (b := false) (ctx := ctx)).toFunc n).gates
      inF inNeg g) :
    vecPadF (termOutF (oneTerm (b := false) (ctx := ctx)) n inF inNeg g) 0 = fregeTop ∧
    ∀ r : ℕ, vecPadF (termOutF (oneTerm (b := false) (ctx := ctx)) n inF inNeg g) (r + 1) =
      FregeFormula.falsum := by
  let wMid := (maxPolyFin fun _ : Fin 1 =>
    lenPoly (zeroTerm (b := false) (ctx := ctx)).toFunc).eval n
  let sp := pv1FuncCircuit_hasGates
    (.comp .s1 (fun _ : Fin 1 => (zeroTerm (b := false) (ctx := ctx)).toFunc)) n h
  let hs1 := (pv1FuncCircuit_hasGates .s1 wMid sp.2.2.1).down
  have hlenOut : 0 < (lenPoly (oneTerm (b := false) (ctx := ctx)).toFunc).eval n :=
    (lenPoly (oneTerm (b := false) (ctx := ctx)).toFunc).eval_pos n
  have hlenS1 : 0 < (lenPoly (.s1 : PV1Func false 1)).eval wMid :=
    (lenPoly (.s1 : PV1Func false 1)).eval_pos wMid
  refine ⟨?_, fun r => ?_⟩
  · dsimp only [vecPadF, termOutF]; rw [dite_eq_left hlenOut]
    change outVecF (pv1FuncCircuit
      (.comp .s1 (fun _ : Fin 1 => (zeroTerm (b := false) (ctx := ctx)).toFunc)) n)
      inF inNeg g ⟨0, hlenOut⟩ = fregeTop
    rw [sp.2.2.2 ⟨0, hlenOut⟩]
    dsimp only [vecPadF]; rw [dite_eq_left hlenS1]
    exact hs1 ⟨0, hlenS1⟩
  · by_cases hr : r + 1 < (lenPoly (oneTerm (b := false) (ctx := ctx)).toFunc).eval n
    · dsimp only [vecPadF, termOutF]; rw [dite_eq_left hr]
      change outVecF (pv1FuncCircuit
        (.comp .s1 (fun _ : Fin 1 => (zeroTerm (b := false) (ctx := ctx)).toFunc)) n)
        inF inNeg g ⟨r + 1, hr⟩ = FregeFormula.falsum
      rw [sp.2.2.2 ⟨r + 1, hr⟩]
      by_cases hr2 : r + 1 < (lenPoly (.s1 : PV1Func false 1)).eval wMid
      · rw [vecPadF, dite_eq_left hr2, hs1 ⟨r + 1, hr2⟩]
        dsimp only
        by_cases hr3 : r < wMid
        · rw [vecPadF, dite_eq_left hr3]
          erw [argVecF_packVecsF]
          exact zeroTerm_padBot n (sp.2.1 ⟨0, Nat.one_pos⟩) r
        · exact vecPadF_eq_falsum _ (Nat.le_of_not_lt hr3)
      · exact vecPadF_eq_falsum _ (Nat.le_of_not_lt hr2)
    · exact vecPadF_eq_falsum _ (Nat.le_of_not_lt hr)

private theorem halfTerm_pad {ctx M : ℕ} (n : ℕ) (t : PV1Term false ctx)
    {hyps : List (FregeFormula M)} {inF inNeg : Fin (ctx * n) → FregeFormula M}
    {g : ℕ → FregeFormula M}
    (h : HasGates hyps (pv1FuncCircuit (halfTerm t).toFunc n).gates inF inNeg g) :
    let sp := pv1FuncCircuit_hasGates (.comp .half (fun _ : Fin 1 => t.toFunc)) n h
    ∀ r : ℕ, vecPadF (termOutF (halfTerm t) n inF inNeg g) r =
      vecPadF (termOutF t n inF (fun v => g (sp.1.offH ⟨0, Nat.one_pos⟩ + v.val))
        (fun idx => g (sp.1.offH ⟨0, Nat.one_pos⟩ + ctx * n + idx))) (r + 1) := by
  intro sp r
  let wMid := (maxPolyFin fun _ : Fin 1 => lenPoly t.toFunc).eval n
  let hh := (pv1FuncCircuit_hasGates .half wMid sp.2.2.1).down
  have hwt : (lenPoly t.toFunc).eval n ≤ wMid :=
    le_eval_maxPolyFin (fun _ : Fin 1 => lenPoly t.toFunc) ⟨0, Nat.one_pos⟩ n
  have hOut : (lenPoly (.half : PV1Func false 1)).eval wMid ≤
      (lenPoly (halfTerm t).toFunc).eval n :=
    (lenPoly (.half : PV1Func false 1)).le_eval_comp _ n
  have hHalfLen : (lenPoly (.half : PV1Func false 1)).eval wMid = wMid + 1 := by
    simp only [lenPoly, PolyBound.eval_id]
  have hr_eq : ∀ j : ℕ,
      vecPadF (outVecF (pv1FuncCircuit .half wMid)
        (packVecsF fun (i : Fin 1) (k : Fin wMid) =>
          vecPadF (outVecF (pv1FuncCircuit t.toFunc n) inF
            (fun v => g (sp.1.offH i + v.val))
            (fun idx => g (sp.1.offH i + ctx * n + idx))) k.val)
        (fun v => g (sp.1.offG + v.val)) (fun idx => g (sp.1.offG + 1 * wMid + idx))) j =
      vecPadF (termOutF t n inF (fun v => g (sp.1.offH ⟨0, Nat.one_pos⟩ + v.val))
        (fun idx => g (sp.1.offH ⟨0, Nat.one_pos⟩ + ctx * n + idx))) (j + 1) := by
    intro j
    by_cases hj : j < (lenPoly (.half : PV1Func false 1)).eval wMid
    · rw [vecPadF, dite_eq_left hj, hh ⟨j, hj⟩]
      by_cases hj1 : j + 1 < wMid
      · rw [vecPadF, dite_eq_left hj1]; erw [argVecF_packVecsF]; rfl
      · rw [vecPadF_eq_falsum _ (Nat.le_of_not_lt hj1), vecPadF_eq_falsum _ (by omega)]
    · rw [vecPadF_eq_falsum _ (Nat.le_of_not_lt hj), vecPadF_eq_falsum _ (by omega)]
  have hOuter := vecPadF_eq_of_eq_pad (termOutF (halfTerm t) n inF inNeg g) _ sp.2.2.2 hOut r
  exact hOuter.trans (hr_eq r)

private theorem s0Term_pad {ctx M : ℕ} (n : ℕ) (t : PV1Term false ctx)
    {hyps : List (FregeFormula M)} {inF inNeg : Fin (ctx * n) → FregeFormula M}
    {g : ℕ → FregeFormula M}
    (h : HasGates hyps (pv1FuncCircuit (s0Term t).toFunc n).gates inF inNeg g) :
    let sp := pv1FuncCircuit_hasGates (.comp .s0 (fun _ : Fin 1 => t.toFunc)) n h
    vecPadF (termOutF (s0Term t) n inF inNeg g) 0 = FregeFormula.falsum ∧
    ∀ r : ℕ, vecPadF (termOutF (s0Term t) n inF inNeg g) (r + 1) =
      vecPadF (termOutF t n inF (fun v => g (sp.1.offH ⟨0, Nat.one_pos⟩ + v.val))
        (fun idx => g (sp.1.offH ⟨0, Nat.one_pos⟩ + ctx * n + idx))) r := by
  intro sp
  let wMid := (maxPolyFin fun _ : Fin 1 => lenPoly t.toFunc).eval n
  let hs := (pv1FuncCircuit_hasGates .s0 wMid sp.2.2.1).down
  have hwt : (lenPoly t.toFunc).eval n ≤ wMid :=
    le_eval_maxPolyFin (fun _ : Fin 1 => lenPoly t.toFunc) ⟨0, Nat.one_pos⟩ n
  have hOut : (lenPoly (.s0 : PV1Func false 1)).eval wMid ≤ (lenPoly (s0Term t).toFunc).eval n :=
    (lenPoly (.s0 : PV1Func false 1)).le_eval_comp _ n
  have hS0Len : (lenPoly (.s0 : PV1Func false 1)).eval wMid = wMid + 1 := by
    simp only [lenPoly, PolyBound.eval_id]
  have hOuter := vecPadF_eq_of_eq_pad (termOutF (s0Term t) n inF inNeg g) _ sp.2.2.2 hOut
  refine ⟨?_, fun r => ?_⟩
  · rw [hOuter 0, vecPadF,
      dite_eq_left (by rw [hS0Len]; omega : 0 < (lenPoly (.s0 : PV1Func false 1)).eval wMid)]
    exact hs ⟨0, by rw [hS0Len]; omega⟩
  · rw [hOuter (r + 1)]
    by_cases hr : r + 1 < (lenPoly (.s0 : PV1Func false 1)).eval wMid
    · rw [vecPadF, dite_eq_left hr, hs ⟨r + 1, hr⟩]
      dsimp only
      by_cases hrw : r < wMid
      · rw [vecPadF, dite_eq_left hrw]; erw [argVecF_packVecsF]; rfl
      · rw [vecPadF_eq_falsum _ (Nat.le_of_not_lt hrw), vecPadF_eq_falsum _ (by omega)]
    · rw [vecPadF_eq_falsum _ (Nat.le_of_not_lt hr), vecPadF_eq_falsum _ (by omega)]

private theorem s1Term_pad {ctx M : ℕ} (n : ℕ) (t : PV1Term false ctx)
    {hyps : List (FregeFormula M)} {inF inNeg : Fin (ctx * n) → FregeFormula M}
    {g : ℕ → FregeFormula M}
    (h : HasGates hyps (pv1FuncCircuit (s1Term t).toFunc n).gates inF inNeg g) :
    let sp := pv1FuncCircuit_hasGates (.comp .s1 (fun _ : Fin 1 => t.toFunc)) n h
    vecPadF (termOutF (s1Term t) n inF inNeg g) 0 = fregeTop ∧
    ∀ r : ℕ, vecPadF (termOutF (s1Term t) n inF inNeg g) (r + 1) =
      vecPadF (termOutF t n inF (fun v => g (sp.1.offH ⟨0, Nat.one_pos⟩ + v.val))
        (fun idx => g (sp.1.offH ⟨0, Nat.one_pos⟩ + ctx * n + idx))) r := by
  intro sp
  let wMid := (maxPolyFin fun _ : Fin 1 => lenPoly t.toFunc).eval n
  let hs := (pv1FuncCircuit_hasGates .s1 wMid sp.2.2.1).down
  have hwt : (lenPoly t.toFunc).eval n ≤ wMid :=
    le_eval_maxPolyFin (fun _ : Fin 1 => lenPoly t.toFunc) ⟨0, Nat.one_pos⟩ n
  have hOut : (lenPoly (.s1 : PV1Func false 1)).eval wMid ≤ (lenPoly (s1Term t).toFunc).eval n :=
    (lenPoly (.s1 : PV1Func false 1)).le_eval_comp _ n
  have hS1Len : (lenPoly (.s1 : PV1Func false 1)).eval wMid = wMid + 1 := by
    simp only [lenPoly, PolyBound.eval_id]
  have hOuter := vecPadF_eq_of_eq_pad (termOutF (s1Term t) n inF inNeg g) _ sp.2.2.2 hOut
  refine ⟨?_, fun r => ?_⟩
  · rw [hOuter 0, vecPadF,
      dite_eq_left (by rw [hS1Len]; omega : 0 < (lenPoly (.s1 : PV1Func false 1)).eval wMid)]
    exact hs ⟨0, by rw [hS1Len]; omega⟩
  · rw [hOuter (r + 1)]
    by_cases hr : r + 1 < (lenPoly (.s1 : PV1Func false 1)).eval wMid
    · rw [vecPadF, dite_eq_left hr, hs ⟨r + 1, hr⟩]
      dsimp only
      by_cases hrw : r < wMid
      · rw [vecPadF, dite_eq_left hrw]; erw [argVecF_packVecsF]; rfl
      · rw [vecPadF_eq_falsum _ (Nat.le_of_not_lt hrw), vecPadF_eq_falsum _ (by omega)]
    · rw [vecPadF_eq_falsum _ (Nat.le_of_not_lt hr), vecPadF_eq_falsum _ (by omega)]

private def efVecDisjF_of_allBot {M w : ℕ} {hyps : List (FregeFormula M)}
    (u : Fin w → FregeFormula M) (h : ∀ r : ℕ, vecPadF u r = FregeFormula.falsum) :
    EF0 hyps (vecDisjF u w).neg ((w + 1) * (96 * coreC + 15) + coreC + 1) :=
  let hiff := EF0.vecDisjF_congr_wide (u := u) (v := (Fin.elim0 : Fin 0 → FregeFormula M))
    (B := coreC) (fun j _ => EF0.retype _ (EF0.iffRefl hyps FregeFormula.falsum) (by
      rw [h j, vecPadF_eq_falsum (Fin.elim0 : Fin 0 → FregeFormula M) (Nat.zero_le j)]))
  EF0.le (by
    rw [max_eq_left (Nat.zero_le w)]
    generalize coreC = C
    have hm : (w + 1) * (C + 95 * C + 15) = (w + 1) * (96 * C + 15) :=
      congrArg ((w + 1) * ·) (by omega)
    omega) (EF0.iffBotE hiff)

private def efVecDisjF_of_bit0 {M w : ℕ} {hyps : List (FregeFormula M)}
    (u : Fin w → FregeFormula M) (hw : 0 < w)
    (hhi : ∀ r : ℕ, 1 ≤ r → vecPadF u r = FregeFormula.falsum) :
    EF0 hyps (fregeIff (vecDisjF u w) (u ⟨0, hw⟩))
      ((w + 1) * (96 * coreC + 15) + 3 * coreC + 2) :=
  let v : Fin 1 → FregeFormula M := fun _ => u ⟨0, hw⟩
  let hiff := EF0.vecDisjF_congr_wide (u := u) (v := v) (B := coreC) (fun j _ =>
    match j with
    | 0 => EF0.retype _ (EF0.iffRefl hyps (u ⟨0, hw⟩)) (by
        dsimp only [vecPadF, v]; rw [dite_eq_left hw, dite_eq_left Nat.one_pos])
    | r + 1 => EF0.retype _ (EF0.iffRefl hyps FregeFormula.falsum) (by
        rw [hhi (r + 1) (by omega), vecPadF_eq_falsum v (by omega)]))
  let hor : EF0 hyps (fregeIff (vecDisjF v 1) (u ⟨0, hw⟩)) coreC :=
    EF0.retype _ (EF0.iffOrBotR hyps (u ⟨0, hw⟩)) (by
      change fregeIff (fregeOr (u ⟨0, hw⟩) FregeFormula.falsum) (u ⟨0, hw⟩) =
        fregeIff (fregeOr (vecPadF v 0) FregeFormula.falsum) (u ⟨0, hw⟩)
      rw [vecPadF, dite_eq_left Nat.one_pos])
  EF0.le (by
    rw [max_eq_left hw]
    generalize coreC = C
    have hm : (w + 1) * (C + 95 * C + 15) = (w + 1) * (96 * C + 15) :=
      congrArg ((w + 1) * ·) (by omega)
    omega) (EF0.iffTrans hiff hor)

private def efNotEqZero_to_vecDisjF {M w w₀ : ℕ} {hyps : List (FregeFormula M)}
    {u : Fin w → FregeFormula M} {z : Fin w₀ → FregeFormula M} {B : ℕ}
    (hz : ∀ r : ℕ, vecPadF z r = FregeFormula.falsum)
    (hne : EF0 hyps (vecEqFormula u z).neg B) :
    EF0 hyps (vecDisjF u w)
      ((max w w₀ + 1) * (30 * coreC) + B + (max w w₀ - w + 1) * (30 * coreC) + 4 * coreC + 4) :=
  let k := max w w₀
  have hzf : z = fun _ : Fin w₀ => FregeFormula.falsum :=
    funext fun j => by
      have := hz j.val; dsimp only [vecPadF] at this; rwa [dite_eq_left j.isLt] at this
  let hdisjK := EF0.iffMPR
    (EF0.retype _ (EF0.vecDisjF_iff_neg_eq_zero (w₀ := w₀) hyps u k) (by rw [← hzf]; rfl)) hne
  let hdrop := EF0.retype _ (EF0.vecDisjF_add hyps u w (k - w) (Nat.le_refl w))
    (by rw [Nat.add_sub_of_le (Nat.le_max_left w w₀)])
  EF0.le (by dsimp only [k]; generalize coreC = C; omega) (EF0.iffMP hdrop hdisjK)

private theorem efNzTerm_to_vecDisjF {ctx : ℕ} (x : PV1Term false ctx) (pW pXH : PolyBound) :
    ∃ P : PolyBound, ∀ {M : ℕ} (n : ℕ) {hyps : List (FregeFormula M)}
      {inF inNeg : Fin (ctx * n) → FregeFormula M} {g : ℕ → FregeFormula M}
      {wPref B0 : ℕ} (prefF : Fin wPref → FregeFormula M)
      (hNegG : HasGates hyps (qfCircuit n (.neg (.eq x zeroTerm))).gates inF inNeg g),
      let spNeg := qfCircuit_hasGates n (.neg (.eq x zeroTerm)) hNegG
      let spEqZ := qfCircuit_hasGates n (.eq x zeroTerm) spNeg.2.1
      wPref ≤ pW.eval n →
      EF0 hyps (qfOutOf hNegG) B0 → B0 ≤ 5 * coreC →
      (∀ r : ℕ, EF0 hyps (fregeIff (vecPadF (termOutOf spEqZ.2.2.1) r) (vecPadF prefF r))
        (pXH.eval n)) →
      Nonempty (EF0 hyps (vecDisjF prefF wPref) (P.eval n)) := by
  let pLx := lenPoly x.toFunc
  let pLz := lenPoly (zeroTerm (b := false) (ctx := ctx)).toFunc
  let pPrem := (((pLx.max pLz).add (PolyBound.const 1)).mul (PolyBound.const (130 * coreC))).add
    (PolyBound.const (40 * coreC + 20))
  let pNz1 := (((((pLx.max pLz).add (PolyBound.const 1)).mul (PolyBound.const (30 * coreC))).add
    pPrem).add (((pLx.max pLz).add (PolyBound.const 1)).mul (PolyBound.const (30 * coreC)))).add
    (PolyBound.const (4 * coreC + 4))
  let pNz := ((((pW.max pLx).add (PolyBound.const 1)).mul
    (pXH.add (PolyBound.const (95 * coreC + 15)))).add pNz1).add (PolyBound.const (coreC + 2))
  refine ⟨pNz, fun {M} n {hyps inF inNeg g wPref B0} prefF hNegG => ?_⟩
  intro spNeg spEqZ hwP dNeg hB0 hBit
  let dNotEqZ0 := EF0.iffMP spNeg.2.2 dNeg
  let dNotEqZ : EF0 hyps (vecEqFormula (termOutOf spEqZ.2.2.1) (termOutOf spEqZ.2.2.2.1)).neg
      (pPrem.eval n) :=
    EF0.le (by
      have h1 := poly_mul (poly_add (poly_max (le_refl (pLx.eval n)) (le_refl (pLz.eval n)))
        (poly_const 1 n)) (poly_const (130 * coreC) n)
      have htot := poly_add h1 (poly_const (40 * coreC + 20) n)
      dsimp only [pPrem, pLx, pLz] at htot ⊢; generalize coreC = C at hB0 htot ⊢; omega)
      (EF0.mp dNotEqZ0 (EF0.impContra (EF0.andElimR spEqZ.2.2.2.2)))
  let dNz1 := efNotEqZero_to_vecDisjF (zeroTerm_padBot n spEqZ.2.2.2.1) dNotEqZ
  have hNz1P :
      (max (pLx.eval n) (pLz.eval n) + 1) * (30 * coreC) + pPrem.eval n +
        ((max (pLx.eval n) (pLz.eval n) - pLx.eval n) + 1) * (30 * coreC) + 4 * coreC + 4 ≤
      pNz1.eval n := by
    have hm := poly_max (le_refl (pLx.eval n)) (le_refl (pLz.eval n))
    have h1 := poly_mul (poly_add hm (poly_const 1 n)) (poly_const (30 * coreC) n)
    have h2 := poly_mul (poly_add (poly_sub_le (b := pLx.eval n) hm) (poly_const 1 n))
      (poly_const (30 * coreC) n)
    rw [Nat.add_assoc _ (4 * coreC) 4]
    exact poly_add (poly_add (poly_add h1 (le_refl _)) h2) (poly_const (4 * coreC + 4) n)
  let hdw := EF0.vecDisjF_congr_wide (u := termOutOf spEqZ.2.2.1) (v := prefF)
    (fun r _ => hBit r)
  refine ⟨EF0.le ?_ (EF0.iffMP hdw dNz1)⟩
  have hm : max ((lenPoly x.toFunc).eval n) wPref ≤ (pW.max pLx).eval n := by
    rw [Nat.max_comm]; exact poly_max hwP (le_refl _)
  have htot := poly_add (poly_add (poly_mul (poly_add hm (poly_const 1 n))
    (poly_add (le_refl (pXH.eval n)) (poly_const (95 * coreC + 15) n))) hNz1P)
    (poly_const (coreC + 2) n)
  rw [← Nat.add_assoc _ (95 * coreC) 15] at htot
  rw [Nat.add_assoc _ coreC 2]
  exact htot

private def schVecLeZeroRecF' : FregeFormula 3 :=
  (FregeFormula.var ⟨1, by decide⟩).neg.imp
    ((fregeOr
        (fregeAnd (FregeFormula.var ⟨0, by decide⟩).neg (FregeFormula.var ⟨1, by decide⟩))
        (fregeAnd
          (fregeIff (FregeFormula.var ⟨0, by decide⟩) (FregeFormula.var ⟨1, by decide⟩))
          (FregeFormula.var ⟨2, by decide⟩))).imp
      (FregeFormula.var ⟨2, by decide⟩))

private def schVecLeZeroRec' : EF0 [] schVecLeZeroRecF' (2 * coreC) :=
  EF0.le (by decide) (ttComplete schVecLeZeroRecF' (by decide))

private def schVecLeZeroBitF' : FregeFormula 3 :=
  (FregeFormula.var ⟨1, by decide⟩).neg.imp
    ((fregeOr
        (fregeAnd (FregeFormula.var ⟨0, by decide⟩).neg (FregeFormula.var ⟨1, by decide⟩))
        (fregeAnd
          (fregeIff (FregeFormula.var ⟨0, by decide⟩) (FregeFormula.var ⟨1, by decide⟩))
          (FregeFormula.var ⟨2, by decide⟩))).imp
      (FregeFormula.var ⟨0, by decide⟩).neg)

private def schVecLeZeroBit' : EF0 [] schVecLeZeroBitF' (2 * coreC) :=
  EF0.le (by decide) (ttComplete schVecLeZeroBitF' (by decide))

private def schMuxBotZeroF' : FregeFormula 4 :=
  (fregeIff (FregeFormula.var ⟨0, by decide⟩)
      (muxF (FregeFormula.var ⟨1, by decide⟩) (FregeFormula.var ⟨2, by decide⟩)
        (FregeFormula.var ⟨3, by decide⟩))).imp
    (((FregeFormula.var ⟨1, by decide⟩).imp (FregeFormula.var ⟨2, by decide⟩).neg).imp
      ((FregeFormula.var ⟨3, by decide⟩).neg.imp (FregeFormula.var ⟨0, by decide⟩).neg))

private def schMuxBotZero' : EF0 [] schMuxBotZeroF' (6 * coreC) :=
  EF0.le (by decide) (ttComplete schMuxBotZeroF' (by decide))

private def efVecLeZeroAboveAux' {M w₁ w₂ : ℕ} {hyps : List (FregeFormula M)}
    (u : Fin w₁ → FregeFormula M) (v : Fin w₂ → FregeFormula M) (W : ℕ) {B_v : ℕ}
    (hzero : ∀ j : ℕ, W ≤ j → EF0 hyps (fregeIff (vecPadF v j) FregeFormula.falsum) B_v) :
    (r : ℕ) →
      EF0 hyps ((vecLeF u v (W + r)).imp (vecLeF u v W)) (r * (B_v + 8 * coreC + 8) + 5) ×'
      ∀ j : ℕ, W ≤ j → j < W + r →
        EF0 hyps ((vecLeF u v (W + r)).imp (vecPadF u j).neg)
          (r * (B_v + 8 * coreC + 8) + 5)
  | 0 =>
      ⟨EF0.le (by omega)
        (EF0.retype ((vecLeF u v (W + 0)).imp (vecLeF u v W)) (EF0.id hyps (vecLeF u v W)) rfl),
       fun _ hWj hj => False.elim (by omega)⟩
  | r + 1 =>
      let ih := efVecLeZeroAboveAux' u v W hzero r
      let hvBot := EF0.iffBotE (hzero (W + r) (Nat.le_add_right W r))
      let σ : Fin 3 → FregeFormula M :=
        Fin.cases (vecPadF u (W + r))
          (Fin.cases (vecPadF v (W + r)) (Fin.cases (vecLeF u v (W + r)) Fin.elim0))
      let dRec0 := EF0.mp hvBot (EF0.inst hyps
        ((vecPadF v (W + r)).neg.imp ((vecLeF u v (W + (r + 1))).imp (vecLeF u v (W + r))))
        schVecLeZeroRec' σ (by rw [← Nat.add_assoc]; rfl))
      let dBit0 := EF0.mp hvBot (EF0.inst hyps
        ((vecPadF v (W + r)).neg.imp ((vecLeF u v (W + (r + 1))).imp (vecPadF u (W + r)).neg))
        schVecLeZeroBit' σ (by rw [← Nat.add_assoc]; rfl))
      have hBnd :
          (B_v + coreC + 1 + 2 * coreC + 1) + (r * (B_v + 8 * coreC + 8) + 5) + 2 * coreC + 2 ≤
          (r + 1) * (B_v + 8 * coreC + 8) + 5 := by
        have hc := coreC_ge; rw [Nat.succ_mul r _]; omega
      ⟨EF0.le hBnd (EF0.impTrans dRec0 ih.1),
       fun j hWj hj =>
         if hjk : j = W + r then
           EF0.le (by have hc := coreC_ge; rw [Nat.succ_mul r _]; omega)
             (EF0.retype _ dBit0 (by subst hjk; rfl))
         else
           EF0.le hBnd (EF0.impTrans dRec0 (ih.2 j hWj (by omega)))⟩

private def efVecLeZeroAbove' {M w₁ w₂ : ℕ} {hyps : List (FregeFormula M)}
    (u : Fin w₁ → FregeFormula M) (v : Fin w₂ → FregeFormula M) (W : ℕ) {B_v : ℕ}
    (hzero : ∀ j : ℕ, W ≤ j → EF0 hyps (fregeIff (vecPadF v j) FregeFormula.falsum) B_v)
    (k : ℕ) (hWk : W ≤ k) :
    EF0 hyps ((vecLeF u v k).imp (vecLeF u v W)) ((k - W) * (B_v + 8 * coreC + 8) + 5) ×'
    ∀ j : ℕ, W ≤ j → j < k →
      EF0 hyps ((vecLeF u v k).imp (vecPadF u j).neg) ((k - W) * (B_v + 8 * coreC + 8) + 5) :=
  let d := efVecLeZeroAboveAux' u v W hzero (k - W)
  ⟨EF0.retype _ d.1 (by rw [Nat.add_sub_of_le hWk]),
   fun j hWj hj => EF0.retype _ (d.2 j hWj (by omega)) (by rw [Nat.add_sub_of_le hWk])⟩

/-! ### `LRN` Zero-Prefix, Prefix-Shift, and Parity Helpers -/

private def efLrnZeroStages {k w Wst Wst0 Wst1 Wbnd Wout M : ℕ}
    {C0 : MultiCircuit ((k + 2) * Wst) Wst0}
    {C1 : MultiCircuit ((k + 2) * Wst) Wst1}
    {Cb : MultiCircuit ((k + 1) * w) Wbnd}
    {hyps : List (FregeFormula M)} {lay : LrnLayout k w Wout}
    {xF : Fin w → FregeFormula M} {ysF : Fin k → Fin w → FregeFormula M}
    {stageF : Fin (w + 1) → Fin Wout → FregeFormula M} {g : ℕ → FregeFormula M}
    (hst : ∀ j : Fin w, LrnStageHasGates C0 C1 Cb hyps (lay.stages j) xF ysF
      (w - (j.val + 1)) (stageF 0) (stageF j.castSucc) (stageF j.succ) g)
    {B_nz : ℕ} (m : ℕ) (hm : m ≤ w)
    (hZero : ∀ i : Fin w, i.val < m →
      EF0 hyps (vecDisjF (shiftVecF xF (w - (i.val + 1))) w).neg B_nz) :
    EF0 hyps (vecEqFormula (stageF ⟨m, by omega⟩) (stageF 0))
      (Wout * (B_nz + (w + 1) * (25 * coreC) + 64 * coreC + 10) + coreC) :=
  match m with
  | 0 =>
      EF0.le (by
        have hc := coreC_ge
        generalize coreC = C at hc ⊢
        have hm1 : Wout * (4 * C) ≤ Wout * (B_nz + (w + 1) * (25 * C) + 64 * C + 10) :=
          Nat.mul_le_mul_left Wout (by omega)
        omega) (EF0.vecEqFormula_refl hyps (stageF 0))
  | r + 1 =>
      let jFin : Fin w := ⟨r, by omega⟩
      let ed := LrnStageHasGates.efData (hst jFin)
      let hbit : ∀ idx : ℕ, idx < max Wout Wout →
          EF0 hyps (fregeIff (vecPadF (stageF ⟨r + 1, by omega⟩) idx)
            (vecPadF (stageF 0) idx)) (B_nz + (w + 1) * (25 * coreC) + 60 * coreC + 10) :=
        fun idx hidx =>
          have hlt : idx < Wout := by rw [Nat.max_self] at hidx; exact hidx
          EF0.retype _ (ed.cur_eq_s0_of_nzFalse (hZero jFin (Nat.lt_succ_self r)) ⟨idx, hlt⟩)
            (by dsimp only [vecPadF]; rw [dite_eq_left hlt, dite_eq_left hlt]; rfl)
      EF0.le (by
        rw [Nat.max_self]; generalize coreC = C
        have hEq : B_nz + (w + 1) * (25 * C) + 60 * C + 10 + 4 * C =
            B_nz + (w + 1) * (25 * C) + 64 * C + 10 := by omega
        rw [hEq]) (EF0.vecEqFormula_of_padEq hbit)

private def efLrnMatchStepBound {k : ℕ}
    (base : PV1Func false k) (step0 step1 : PV1Func false (k + 2)) (bound : PV1Func false (k + 1))
    (w₁ w₂ B_pref B_y B_s0 : ℕ) : ℕ :=
  let Wout₁ := ((lenPoly base).max (lenPoly bound)).eval w₁
  let Wout₂ := ((lenPoly base).max (lenPoly bound)).eval w₂
  let Wst₁ := (PolyBound.id.max ((lenPoly base).max (lenPoly bound))).eval w₁
  let Wst₂ := (PolyBound.id.max ((lenPoly base).max (lenPoly bound))).eval w₂
  let Wst0₁ := (lenPoly step0).eval Wst₁
  let Wst0₂ := (lenPoly step0).eval Wst₂
  let Wst1₁ := (lenPoly step1).eval Wst₁
  let Wst1₂ := (lenPoly step1).eval Wst₂
  let Wbnd₁ := (lenPoly bound).eval w₁
  let Wbnd₂ := (lenPoly bound).eval w₂
  let WrawMax := max (max Wst0₁ Wst1₁) (max Wst0₂ Wst1₂)
  let Mle := max (WrawMax + max Wbnd₁ Wbnd₂) (max w₁ w₂)
  let B_stIn := max Wst₁ Wst₂ *
    ((max w₁ w₂ * (B_pref + 4 * coreC) + coreC) + 1 + B_y +
      max Wst₁ Wst₂ * (5 * coreC) + 5 * coreC + 5) + coreC
  let B_bndIn := (max w₁ w₂ * (B_pref + 4 * coreC) + coreC) + B_y
  let B_st0 := ((funcCongrSlope step0).eval (max Wst₁ Wst₂) * B_stIn +
    (funcCongrBase step0).eval (max Wst₁ Wst₂)) + max Wst0₁ Wst0₂ * (5 * coreC) + coreC + 5
  let B_st1 := ((funcCongrSlope step1).eval (max Wst₁ Wst₂) * B_stIn +
    (funcCongrBase step1).eval (max Wst₁ Wst₂)) + max Wst1₁ Wst1₂ * (5 * coreC) + coreC + 5
  let B_bnd := ((funcCongrSlope bound).eval (max w₁ w₂) * B_bndIn +
    (funcCongrBase bound).eval (max w₁ w₂)) + max Wbnd₁ Wbnd₂ * (5 * coreC) + coreC + 5
  let B_s0p := B_s0 + max Wout₁ Wout₂ * (5 * coreC) + coreC + 5
  let B_lsb := B_pref + coreC
  let B_raw := 2 * B_lsb + B_st1 + B_st0 + 190 * coreC + 30
  let B_le := 2 * (WrawMax + max Wbnd₁ Wbnd₂ + 1) * (3 * B_raw + 3 * B_bnd + 280 * coreC + 60) +
    (Mle + 1) * (400 * coreC) + 10 * coreC + 10
  let B_nz := (max w₁ w₂ + 1) * (B_pref + 95 * coreC + 15) +
    (max w₁ w₂ + 1) * (50 * coreC) + 10 * coreC + 10
  let B_bit := 2 * B_nz + 2 * B_le + (Mle + 1) * (B_bnd + 25 * coreC + 10) +
    B_raw + B_bnd + B_s0p + 350 * coreC + 80
  Wout₂ * (B_bit + 4 * coreC) + coreC

private theorem efLrnMatchStepBound_poly {k : ℕ}
    (base : PV1Func false k) (step0 step1 : PV1Func false (k + 2)) (bound : PV1Func false (k + 1))
    (pW pPref pY pS0 : PolyBound) :
    ∃ P : PolyBound, ∀ {n w₁ w₂ B_pref B_y B_s0 : ℕ},
      w₁ ≤ pW.eval n → w₂ ≤ pW.eval n → B_pref ≤ pPref.eval n →
      B_y ≤ pY.eval n → B_s0 ≤ pS0.eval n →
      efLrnMatchStepBound base step0 step1 bound w₁ w₂ B_pref B_y B_s0 ≤ P.eval n := by
  let pOut := ((lenPoly base).max (lenPoly bound)).comp pW
  let pSt := (PolyBound.id.max ((lenPoly base).max (lenPoly bound))).comp pW
  let pSt0 := (lenPoly step0).comp pSt
  let pSt1 := (lenPoly step1).comp pSt
  let pBnd := (lenPoly bound).comp pW
  let pRaw := (pSt0.max pSt1).max (pSt0.max pSt1)
  let pMle := (pRaw.add (pBnd.max pBnd)).max (pW.max pW)
  let pPrefEq := ((pW.max pW).mul (pPref.add (PolyBound.const (4 * coreC)))).add
    (PolyBound.const coreC)
  let pStIn := ((pSt.max pSt).mul
    (((((pPrefEq.add (PolyBound.const 1)).add pY).add
      ((pSt.max pSt).mul (PolyBound.const (5 * coreC)))).add
      (PolyBound.const (5 * coreC))).add (PolyBound.const 5))).add (PolyBound.const coreC)
  let pBndIn := pPrefEq.add pY
  let pBst0 := (((((funcCongrSlope step0).comp (pSt.max pSt)).mul pStIn).add
    ((funcCongrBase step0).comp (pSt.max pSt))).add
    ((pSt0.max pSt0).mul (PolyBound.const (5 * coreC)))).add (PolyBound.const (coreC + 5))
  let pBst1 := (((((funcCongrSlope step1).comp (pSt.max pSt)).mul pStIn).add
    ((funcCongrBase step1).comp (pSt.max pSt))).add
    ((pSt1.max pSt1).mul (PolyBound.const (5 * coreC)))).add (PolyBound.const (coreC + 5))
  let pBbnd := (((((funcCongrSlope bound).comp (pW.max pW)).mul pBndIn).add
    ((funcCongrBase bound).comp (pW.max pW))).add
    ((pBnd.max pBnd).mul (PolyBound.const (5 * coreC)))).add (PolyBound.const (coreC + 5))
  let pBs0p := (pS0.add ((pOut.max pOut).mul (PolyBound.const (5 * coreC)))).add
    (PolyBound.const (coreC + 5))
  let pLsb := pPref.add (PolyBound.const coreC)
  let pBraw := (((((PolyBound.const 2).mul pLsb).add pBst1).add pBst0).add
    (PolyBound.const (190 * coreC))).add (PolyBound.const 30)
  let pBle := (((((PolyBound.const 2).mul ((pRaw.add (pBnd.max pBnd)).add (PolyBound.const 1))).mul
    ((((PolyBound.const 3).mul pBraw).add ((PolyBound.const 3).mul pBbnd)).add
      (PolyBound.const (280 * coreC + 60)))).add
    ((pMle.add (PolyBound.const 1)).mul (PolyBound.const (400 * coreC)))).add
    (PolyBound.const (10 * coreC))).add (PolyBound.const 10)
  let pBnz := ((((pW.max pW).add (PolyBound.const 1)).mul
    ((pPref.add (PolyBound.const (95 * coreC))).add (PolyBound.const 15))).add
    (((pW.max pW).add (PolyBound.const 1)).mul (PolyBound.const (50 * coreC)))).add
    (PolyBound.const (10 * coreC + 10))
  let pBbit := ((((((((PolyBound.const 2).mul pBnz).add ((PolyBound.const 2).mul pBle)).add
    ((pMle.add (PolyBound.const 1)).mul
      ((pBbnd.add (PolyBound.const (25 * coreC))).add (PolyBound.const 10)))).add
    pBraw).add pBbnd).add pBs0p).add (PolyBound.const (350 * coreC))).add (PolyBound.const 80)
  refine ⟨(pOut.mul (pBbit.add (PolyBound.const (4 * coreC)))).add (PolyBound.const coreC), ?_⟩
  intro n w₁ w₂ B_pref B_y B_s0 hw1 hw2 hP hY hS0
  dsimp only [efLrnMatchStepBound]
  let Wout₁ := ((lenPoly base).max (lenPoly bound)).eval w₁
  let Wout₂ := ((lenPoly base).max (lenPoly bound)).eval w₂
  let Wst₁ := (PolyBound.id.max ((lenPoly base).max (lenPoly bound))).eval w₁
  let Wst₂ := (PolyBound.id.max ((lenPoly base).max (lenPoly bound))).eval w₂
  have hO1 : Wout₁ ≤ pOut.eval n := poly_comp hw1
  have hO2 : Wout₂ ≤ pOut.eval n := poly_comp hw2
  have hS1 : Wst₁ ≤ pSt.eval n := poly_comp hw1
  have hS2 : Wst₂ ≤ pSt.eval n := poly_comp hw2
  have hSt01 : (lenPoly step0).eval Wst₁ ≤ pSt0.eval n := poly_comp hS1
  have hSt02 : (lenPoly step0).eval Wst₂ ≤ pSt0.eval n := poly_comp hS2
  have hSt11 : (lenPoly step1).eval Wst₁ ≤ pSt1.eval n := poly_comp hS1
  have hSt12 : (lenPoly step1).eval Wst₂ ≤ pSt1.eval n := poly_comp hS2
  have hB1 : (lenPoly bound).eval w₁ ≤ pBnd.eval n := poly_comp hw1
  have hB2 : (lenPoly bound).eval w₂ ≤ pBnd.eval n := poly_comp hw2
  have hWmax := poly_max hw1 hw2
  have hStMax := poly_max hS1 hS2
  have hRaw := poly_max (poly_max hSt01 hSt11) (poly_max hSt02 hSt12)
  have hMle := poly_max (poly_add hRaw (poly_max hB1 hB2)) hWmax
  have hPrefEq : max w₁ w₂ * (B_pref + 4 * coreC) + coreC ≤ pPrefEq.eval n :=
    poly_add (poly_mul hWmax (poly_add hP (poly_const (4 * coreC) n))) (poly_const coreC n)
  let B_stIn := max Wst₁ Wst₂ *
    ((max w₁ w₂ * (B_pref + 4 * coreC) + coreC) + 1 + B_y +
      max Wst₁ Wst₂ * (5 * coreC) + 5 * coreC + 5) + coreC
  have hStIn : B_stIn ≤ pStIn.eval n :=
    poly_add (poly_mul hStMax
      (poly_add (poly_add (poly_add (poly_add (poly_add hPrefEq (poly_const 1 n)) hY)
        (poly_mul hStMax (poly_const (5 * coreC) n))) (poly_const (5 * coreC) n))
        (poly_const 5 n))) (poly_const coreC n)
  have hBndIn := poly_add hPrefEq hY
  have hBst0 : ((funcCongrSlope step0).eval (max Wst₁ Wst₂) * B_stIn +
      (funcCongrBase step0).eval (max Wst₁ Wst₂)) +
      max ((lenPoly step0).eval Wst₁) ((lenPoly step0).eval Wst₂) * (5 * coreC) + coreC + 5 ≤
      pBst0.eval n := by
    rw [Nat.add_assoc _ coreC 5]
    exact poly_add (poly_add (poly_add (poly_mul (poly_comp hStMax) hStIn) (poly_comp hStMax))
      (poly_mul (poly_max hSt01 hSt02) (poly_const (5 * coreC) n))) (poly_const (coreC + 5) n)
  have hBst1 : ((funcCongrSlope step1).eval (max Wst₁ Wst₂) * B_stIn +
      (funcCongrBase step1).eval (max Wst₁ Wst₂)) +
      max ((lenPoly step1).eval Wst₁) ((lenPoly step1).eval Wst₂) * (5 * coreC) + coreC + 5 ≤
      pBst1.eval n := by
    rw [Nat.add_assoc _ coreC 5]
    exact poly_add (poly_add (poly_add (poly_mul (poly_comp hStMax) hStIn) (poly_comp hStMax))
      (poly_mul (poly_max hSt11 hSt12) (poly_const (5 * coreC) n))) (poly_const (coreC + 5) n)
  have hBbnd : ((funcCongrSlope bound).eval (max w₁ w₂) *
      ((max w₁ w₂ * (B_pref + 4 * coreC) + coreC) + B_y) +
      (funcCongrBase bound).eval (max w₁ w₂)) +
      max ((lenPoly bound).eval w₁) ((lenPoly bound).eval w₂) * (5 * coreC) + coreC + 5 ≤
      pBbnd.eval n := by
    rw [Nat.add_assoc _ coreC 5]
    exact poly_add (poly_add (poly_add (poly_mul (poly_comp hWmax) hBndIn) (poly_comp hWmax))
      (poly_mul (poly_max hB1 hB2) (poly_const (5 * coreC) n))) (poly_const (coreC + 5) n)
  have hBs0p : B_s0 + max Wout₁ Wout₂ * (5 * coreC) + coreC + 5 ≤ pBs0p.eval n := by
    rw [Nat.add_assoc _ coreC 5]
    exact poly_add (poly_add hS0 (poly_mul (poly_max hO1 hO2) (poly_const (5 * coreC) n)))
      (poly_const (coreC + 5) n)
  have hLsb : B_pref + coreC ≤ pLsb.eval n := poly_add hP (poly_const coreC n)
  let B_st0 := ((funcCongrSlope step0).eval (max Wst₁ Wst₂) * B_stIn +
    (funcCongrBase step0).eval (max Wst₁ Wst₂)) +
    max ((lenPoly step0).eval Wst₁) ((lenPoly step0).eval Wst₂) * (5 * coreC) + coreC + 5
  let B_st1 := ((funcCongrSlope step1).eval (max Wst₁ Wst₂) * B_stIn +
    (funcCongrBase step1).eval (max Wst₁ Wst₂)) +
    max ((lenPoly step1).eval Wst₁) ((lenPoly step1).eval Wst₂) * (5 * coreC) + coreC + 5
  let B_bnd := ((funcCongrSlope bound).eval (max w₁ w₂) *
    ((max w₁ w₂ * (B_pref + 4 * coreC) + coreC) + B_y) +
    (funcCongrBase bound).eval (max w₁ w₂)) +
    max ((lenPoly bound).eval w₁) ((lenPoly bound).eval w₂) * (5 * coreC) + coreC + 5
  let B_raw := 2 * (B_pref + coreC) + B_st1 + B_st0 + 190 * coreC + 30
  have hBraw : B_raw ≤ pBraw.eval n :=
    poly_add (poly_add (poly_add (poly_add (poly_mul (poly_const 2 n) hLsb) hBst1) hBst0)
      (poly_const (190 * coreC) n)) (poly_const 30 n)
  have hBle : 2 * (max (max ((lenPoly step0).eval Wst₁) ((lenPoly step1).eval Wst₁))
        (max ((lenPoly step0).eval Wst₂) ((lenPoly step1).eval Wst₂)) +
        max ((lenPoly bound).eval w₁) ((lenPoly bound).eval w₂) + 1) *
      (3 * B_raw + 3 * B_bnd + 280 * coreC + 60) +
      (max (max (max ((lenPoly step0).eval Wst₁) ((lenPoly step1).eval Wst₁))
        (max ((lenPoly step0).eval Wst₂) ((lenPoly step1).eval Wst₂)) +
        max ((lenPoly bound).eval w₁) ((lenPoly bound).eval w₂)) (max w₁ w₂) + 1) *
        (400 * coreC) + 10 * coreC + 10 ≤ pBle.eval n := by
    rw [Nat.add_assoc _ (280 * coreC) 60]
    exact poly_add (poly_add (poly_add
      (poly_mul (poly_mul (poly_const 2 n) (poly_add (poly_add hRaw (poly_max hB1 hB2))
        (poly_const 1 n)))
        (poly_add (poly_add (poly_mul (poly_const 3 n) hBraw) (poly_mul (poly_const 3 n) hBbnd))
          (poly_const (280 * coreC + 60) n)))
      (poly_mul (poly_add hMle (poly_const 1 n)) (poly_const (400 * coreC) n)))
      (poly_const (10 * coreC) n)) (poly_const 10 n)
  have hBnz : (max w₁ w₂ + 1) * (B_pref + 95 * coreC + 15) +
      (max w₁ w₂ + 1) * (50 * coreC) + 10 * coreC + 10 ≤ pBnz.eval n := by
    rw [Nat.add_assoc _ (10 * coreC) 10]
    exact poly_add (poly_add
      (poly_mul (poly_add hWmax (poly_const 1 n))
        (poly_add (poly_add hP (poly_const (95 * coreC) n)) (poly_const 15 n)))
      (poly_mul (poly_add hWmax (poly_const 1 n)) (poly_const (50 * coreC) n)))
      (poly_const (10 * coreC + 10) n)
  have hBbit := poly_add (poly_add (poly_add (poly_add (poly_add (poly_add (poly_add
    (poly_mul (poly_const 2 n) hBnz) (poly_mul (poly_const 2 n) hBle))
    (poly_mul (poly_add hMle (poly_const 1 n))
      (poly_add (poly_add hBbnd (poly_const (25 * coreC) n)) (poly_const 10 n))))
    hBraw) hBbnd) hBs0p) (poly_const (350 * coreC) n)) (poly_const 80 n)
  exact poly_add (poly_mul hO2 (poly_add hBbit (poly_const (4 * coreC) n))) (poly_const coreC n)

private def efLrnMatchStages {k M : ℕ}
    (base : PV1Func false k) (step0 step1 : PV1Func false (k + 2)) (bound : PV1Func false (k + 1))
    {w₁ w₂ : ℕ} (hw : w₁ ≤ w₂) {hyps : List (FregeFormula M)}
    {inF₁ inNeg₁ : Fin ((k + 1) * w₁) → FregeFormula M} {g₁ : ℕ → FregeFormula M}
    {inF₂ inNeg₂ : Fin ((k + 1) * w₂) → FregeFormula M} {g₂ : ℕ → FregeFormula M}
    (sp₁ : PV1FuncEFSpec (.lrn base step0 step1 bound) w₁ hyps inF₁ inNeg₁ g₁)
    (sp₂ : PV1FuncEFSpec (.lrn base step0 step1 bound) w₂ hyps inF₂ inNeg₂ g₂)
    (d₁ d₂ m : ℕ) (hm1 : d₁ + m ≤ w₁) (hm2 : d₂ + m ≤ w₂)
    {B_pref B_y B_s0 B_init : ℕ}
    (hBase : EF0 hyps (vecEqFormula
      (fun r => wireFormula inF₁ inNeg₁ g₁ (sp₁.1.stageValWires 0 r))
      (fun r => wireFormula inF₂ inNeg₂ g₂ (sp₂.1.stageValWires 0 r))) B_s0)
    (hY : ∀ i : Fin k, EF0 hyps
      (vecEqFormula (argVecF inF₁ i.succ) (argVecF inF₂ i.succ)) B_y)
    (hPref : ∀ t : Fin m, ∀ r : ℕ, r < max w₁ w₂ →
      EF0 hyps (fregeIff
        (vecPadF (shiftVecF (argVecF inF₁ ⟨0, Nat.succ_pos k⟩) (w₁ - (d₁ + t.val + 1))) r)
        (vecPadF (shiftVecF (argVecF inF₂ ⟨0, Nat.succ_pos k⟩) (w₂ - (d₂ + t.val + 1))) r))
        B_pref)
    (hInit : EF0 hyps (vecEqFormula
      (fun r => wireFormula inF₁ inNeg₁ g₁ (sp₁.1.stageValWires ⟨d₁, by omega⟩ r))
      (fun r => wireFormula inF₂ inNeg₂ g₂ (sp₂.1.stageValWires ⟨d₂, by omega⟩ r))) B_init) :
    EF0 hyps (vecEqFormula
      (fun r => wireFormula inF₁ inNeg₁ g₁ (sp₁.1.stageValWires ⟨d₁ + m, by omega⟩ r))
      (fun r => wireFormula inF₂ inNeg₂ g₂ (sp₂.1.stageValWires ⟨d₂ + m, by omega⟩ r)))
      (B_init + m * (5 * efLrnMatchStepBound base step0 step1 bound w₁ w₂ B_pref B_y B_s0 + 1)) :=
  let s1 (j : Fin (w₁ + 1)) (r : Fin (((lenPoly base).max (lenPoly bound)).eval w₁)) :=
    wireFormula inF₁ inNeg₁ g₁ (sp₁.1.stageValWires j r)
  let s2 (j : Fin (w₂ + 1)) (r : Fin (((lenPoly base).max (lenPoly bound)).eval w₂)) :=
    wireFormula inF₂ inNeg₂ g₂ (sp₂.1.stageValWires j r)
  let P (t : Fin (m + 1)) : FregeFormula M :=
    vecEqFormula (s1 ⟨d₁ + t.val, by omega⟩) (s2 ⟨d₂ + t.val, by omega⟩)
  let hStep : ∀ t : Fin m, EF0 hyps ((P t.castSucc).imp (P t.succ))
      (5 * efLrnMatchStepBound base step0 step1 bound w₁ w₂ B_pref B_y B_s0) := fun t =>
    let hypsT := P t.castSucc :: hyps
    let hSub : ∀ φ ∈ hyps, φ ∈ hypsT := fun _ hφ => List.mem_cons_of_mem _ hφ
    let j₁ : Fin w₁ := ⟨d₁ + t.val, by omega⟩
    let j₂ : Fin w₂ := ⟨d₂ + t.val, by omega⟩
    let ed₁ := LrnStageHasGates.efData (LrnStageHasGates.weaken hSub (sp₁.2.2.2.2 j₁))
    let ed₂ := LrnStageHasGates.efData (LrnStageHasGates.weaken hSub (sp₂.2.2.2.2 j₂))
    let Wout₁ := ((lenPoly base).max (lenPoly bound)).eval w₁
    let Wout₂ := ((lenPoly base).max (lenPoly bound)).eval w₂
    let Wst₁ := (PolyBound.id.max ((lenPoly base).max (lenPoly bound))).eval w₁
    let Wst₂ := (PolyBound.id.max ((lenPoly base).max (lenPoly bound))).eval w₂
    have hWout : Wout₁ ≤ Wout₂ := ((lenPoly base).max (lenPoly bound)).eval_mono hw
    have hWbnd : (lenPoly bound).eval w₁ ≤ Wout₁ :=
      PolyBound.le_eval_max_right (lenPoly base) (lenPoly bound) w₁
    have hW1_le_st : w₁ ≤ Wst₁ := Nat.le_trans (Nat.le_succ w₁)
      (by simpa only [PolyBound.eval_id] using
        PolyBound.le_eval_max_left PolyBound.id ((lenPoly base).max (lenPoly bound)) w₁)
    have hW2_le_st : w₂ ≤ Wst₂ := Nat.le_trans (Nat.le_succ w₂)
      (by simpa only [PolyBound.eval_id] using
        PolyBound.le_eval_max_left PolyBound.id ((lenPoly base).max (lenPoly bound)) w₂)
    have hO1_le_st : Wout₁ ≤ Wst₁ :=
      PolyBound.le_eval_max_right PolyBound.id ((lenPoly base).max (lenPoly bound)) w₁
    have hO2_le_st : Wout₂ ≤ Wst₂ :=
      PolyBound.le_eval_max_right PolyBound.id ((lenPoly base).max (lenPoly bound)) w₂
    let hPrefT : ∀ r : ℕ, r < max w₁ w₂ →
        EF0 hypsT (fregeIff (vecPadF ed₁.prefF r) (vecPadF ed₂.prefF r)) B_pref :=
      fun r hr => EF0.weaken hSub (hPref t r hr)
    let dPrefEq := EF0.vecEqFormula_of_padEq hPrefT
    let dPrev : EF0 hypsT (vecEqFormula (s1 j₁.castSucc) (s2 j₂.castSucc)) 1 :=
      EF0.hyp hypsT (P t.castSucc) List.mem_cons_self
    let hYT := fun i => EF0.weaken hSub (hY i)
    let hBaseT := EF0.weaken hSub hBase
    let B_stIn := max Wst₁ Wst₂ *
      ((max w₁ w₂ * (B_pref + 4 * coreC) + coreC) + 1 + B_y +
        max Wst₁ Wst₂ * (5 * coreC) + 5 * coreC + 5) + coreC
    let hStIn : ∀ i : Fin (k + 2),
        EF0 hypsT (vecEqFormula (argVecF ed₁.stInF i) (argVecF ed₂.stInF i)) B_stIn :=
      fun i => i.cases
        (EF0.le (by
          have h1 : max w₁ w₂ ≤ max Wst₁ Wst₂ := Nat.max_le.2
            ⟨Nat.le_trans hW1_le_st (Nat.le_max_left _ _),
             Nat.le_trans hW2_le_st (Nat.le_max_right _ _)⟩
          have h2 := Nat.mul_le_mul_right (5 * coreC) h1
          have h3 := Nat.mul_le_mul_left (max Wst₁ Wst₂) (show
            (max w₁ w₂ * (B_pref + 4 * coreC) + coreC) + max w₁ w₂ * (5 * coreC) + 5 * coreC + 5 ≤
            (max w₁ w₂ * (B_pref + 4 * coreC) + coreC) + 1 + B_y +
              max Wst₁ Wst₂ * (5 * coreC) + 5 * coreC + 5 by omega)
          exact Nat.add_le_add_right h3 coreC)
          (efAlignedVecEqCongr dPrefEq
            (fun r => vecPadF_eq_of_eq_pad _ _ (fun j => argVecF_consVec_zero _ _ j) hW1_le_st r)
            (fun r => vecPadF_eq_of_eq_pad _ _ (fun j => argVecF_consVec_zero _ _ j) hW2_le_st r)))
        (fun j => j.cases
          (EF0.le (by
            have h1 : max Wout₁ Wout₂ ≤ max Wst₁ Wst₂ := Nat.max_le.2
              ⟨Nat.le_trans hO1_le_st (Nat.le_max_left _ _),
               Nat.le_trans hO2_le_st (Nat.le_max_right _ _)⟩
            have h2 := Nat.mul_le_mul_right (5 * coreC) h1
            have h3 := Nat.mul_le_mul_left (max Wst₁ Wst₂) (show
              1 + max Wout₁ Wout₂ * (5 * coreC) + 5 * coreC + 5 ≤
              (max w₁ w₂ * (B_pref + 4 * coreC) + coreC) + 1 + B_y +
                max Wst₁ Wst₂ * (5 * coreC) + 5 * coreC + 5 by omega)
            exact Nat.add_le_add_right h3 coreC)
            (efAlignedVecEqCongr dPrev
              (fun r => vecPadF_eq_of_eq_pad _ _ (fun j => argVecF_consVec_succ _ _ 0 j) hO1_le_st r)
              (fun r => vecPadF_eq_of_eq_pad _ _ (fun j => argVecF_consVec_succ _ _ 0 j) hO2_le_st r)))
          (fun idx => EF0.le (by
            have h1 : max w₁ w₂ ≤ max Wst₁ Wst₂ := Nat.max_le.2
              ⟨Nat.le_trans hW1_le_st (Nat.le_max_left _ _),
               Nat.le_trans hW2_le_st (Nat.le_max_right _ _)⟩
            have h2 := Nat.mul_le_mul_right (5 * coreC) h1
            have h3 := Nat.mul_le_mul_left (max Wst₁ Wst₂) (show
              B_y + max w₁ w₂ * (5 * coreC) + 5 * coreC + 5 ≤
              (max w₁ w₂ * (B_pref + 4 * coreC) + coreC) + 1 + B_y +
                max Wst₁ Wst₂ * (5 * coreC) + 5 * coreC + 5 by omega)
            exact Nat.add_le_add_right h3 coreC)
            (efAlignedVecEqCongr (hYT idx)
              (fun r => vecPadF_eq_of_eq_pad _ _ (fun j => argVecF_consVec_succ _ _ idx.succ j)
                hW1_le_st r)
              (fun r => vecPadF_eq_of_eq_pad _ _ (fun j => argVecF_consVec_succ _ _ idx.succ j)
                hW2_le_st r))))
    let dSt0 := ef_func_congr step0 Wst₁ Wst₂ ed₁.has_st0 ed₂.has_st0 hStIn
    let dSt1 := ef_func_congr step1 Wst₁ Wst₂ ed₁.has_st1 ed₂.has_st1 hStIn
    let B_bndIn := (max w₁ w₂ * (B_pref + 4 * coreC) + coreC) + B_y
    let hBndIn : ∀ i : Fin (k + 1),
        EF0 hypsT (vecEqFormula (argVecF ed₁.bndInF i) (argVecF ed₂.bndInF i)) B_bndIn :=
      fun i => i.cases
        (EF0.le (by omega) (EF0.retype _ dPrefEq (by
          congr 1
          · exact (funext fun j => argVecF_consVec_zero _ _ j).symm
          · exact (funext fun j => argVecF_consVec_zero _ _ j).symm)))
        (fun idx => EF0.le (by omega) (EF0.retype _ (hYT idx) (by
          congr 1
          · exact (funext fun j => argVecF_consVec_succ ed₁.prefF
              (fun i => argVecF inF₁ i.succ) idx j).symm
          · exact (funext fun j => argVecF_consVec_succ ed₂.prefF
              (fun i => argVecF inF₂ i.succ) idx j).symm)))
    let dBnd := ef_func_congr bound w₁ w₂ ed₁.has_bnd ed₂.has_bnd hBndIn
    let dStage : EF0 hypsT (P t.succ)
        (efLrnMatchStepBound base step0 step1 bound w₁ w₂ B_pref B_y B_s0) :=
      ed₁.congr ed₂ hWout hWbnd hPrefT
        (fun r _ => EF0.vecEqFormula_to_padEq dSt0 r)
        (fun r _ => EF0.vecEqFormula_to_padEq dSt1 r)
        (fun r _ => EF0.vecEqFormula_to_padEq dBnd r)
        (fun r _ => EF0.vecEqFormula_to_padEq hBaseT r)
    EF0.deduct dStage
  efChainImp m P hInit hStep

private theorem efLrnPrevEqHalf {k : ℕ}
    (base : PV1Func false k) (step0 step1 : PV1Func false (k + 2)) (bound : PV1Func false (k + 1))
    (pW pXH pY : PolyBound) :
    ∃ P : PolyBound, ∀ {M : ℕ} (n w₁ w₂ : ℕ) (hw1 : 1 ≤ w₁) {hyps : List (FregeFormula M)}
      {inF₁ inNeg₁ : Fin ((k + 1) * w₁) → FregeFormula M} {g₁ : ℕ → FregeFormula M}
      {inF₂ inNeg₂ : Fin ((k + 1) * w₂) → FregeFormula M} {g₂ : ℕ → FregeFormula M}
      (sp₁ : PV1FuncEFSpec (.lrn base step0 step1 bound) w₁ hyps inF₁ inNeg₁ g₁)
      (sp₂ : PV1FuncEFSpec (.lrn base step0 step1 bound) w₂ hyps inF₂ inNeg₂ g₂)
      {B_xh B_y : ℕ},
      w₁ ≤ pW.eval n → w₂ ≤ pW.eval n → B_xh ≤ pXH.eval n → B_y ≤ pY.eval n →
      (∀ r : ℕ, EF0 hyps (fregeIff
        (vecPadF (argVecF inF₁ ⟨0, Nat.succ_pos k⟩) (r + 1))
        (vecPadF (argVecF inF₂ ⟨0, Nat.succ_pos k⟩) r)) B_xh) →
      (∀ i : Fin k, EF0 hyps
        (vecEqFormula (argVecF inF₁ i.succ) (argVecF inF₂ i.succ)) B_y) →
      Nonempty (EF0 hyps (vecEqFormula
        (fun r => wireFormula inF₁ inNeg₁ g₁ (sp₁.1.stageValWires ⟨w₁ - 1, by omega⟩ r))
        (outVecF (pv1FuncCircuit (.lrn base step0 step1 bound) w₂) inF₂ inNeg₂ g₂))
        (P.eval n)) := by
  let pOut := ((lenPoly base).max (lenPoly bound)).comp pW
  let pPref := pXH.add (PolyBound.const (coreC + 1))
  let pYFlip := (pY.add (pW.mul (PolyBound.const (24 * coreC)))).add (PolyBound.const (3 * coreC + 1))
  let pBaseCongr := (((funcCongrSlope base).comp pW).mul pYFlip).add ((funcCongrBase base).comp pW)
  let pBaseS0 := (pOut.mul
    ((pBaseCongr.add (pOut.mul (PolyBound.const (5 * coreC)))).add
      (PolyBound.const (5 * coreC + 5)))).add (PolyBound.const coreC)
  let pNz := ((pW.add (PolyBound.const 1)).mul (pPref.add (PolyBound.const (95 * coreC + 15)))).add
    (PolyBound.const (coreC + 1))
  let pZero := (pOut.mul
    ((pNz.add ((pW.add (PolyBound.const 1)).mul (PolyBound.const (25 * coreC)))).add
      (PolyBound.const (64 * coreC + 10)))).add (PolyBound.const coreC)
  let pInit := (((pZero.add (pOut.mul (PolyBound.const (24 * coreC)))).add
    (PolyBound.const (3 * coreC + 1))).add pBaseS0).add
    ((((PolyBound.const 3).mul pOut).add (PolyBound.const 1)).mul (PolyBound.const (420 * coreC)))
    |>.add (PolyBound.const 2)
  obtain ⟨pStep, hStepP⟩ := efLrnMatchStepBound_poly base step0 step1 bound pW pPref pYFlip pBaseS0
  let pMain := pInit.add (pW.mul (((PolyBound.const 5).mul pStep).add (PolyBound.const 1)))
  let pFinal := (pMain.add (pOut.mul (PolyBound.const (24 * coreC)))).add
    (PolyBound.const (3 * coreC + 1))
  refine ⟨pFinal, fun {M} n w₁ w₂ hw1 {hyps inF₁ inNeg₁ g₁ inF₂ inNeg₂ g₂} sp₁ sp₂
      {B_xh B_y} hw1P hw2P hXHP hYP hXH hY => ?_⟩
  let x₁ := argVecF inF₁ ⟨0, Nat.succ_pos k⟩
  let x₂ := argVecF inF₂ ⟨0, Nat.succ_pos k⟩
  let s1 (j : Fin (w₁ + 1)) (r : Fin (((lenPoly base).max (lenPoly bound)).eval w₁)) :=
    wireFormula inF₁ inNeg₁ g₁ (sp₁.1.stageValWires j r)
  let s2 (j : Fin (w₂ + 1)) (r : Fin (((lenPoly base).max (lenPoly bound)).eval w₂)) :=
    wireFormula inF₂ inNeg₂ g₂ (sp₂.1.stageValWires j r)
  have hO1 : ((lenPoly base).max (lenPoly bound)).eval w₁ ≤ pOut.eval n := poly_comp hw1P
  have hO2 : ((lenPoly base).max (lenPoly bound)).eval w₂ ≤ pOut.eval n := poly_comp hw2P
  have hLrnOut : (fun r => s2 (Fin.last w₂) r) =
      outVecF (pv1FuncCircuit (.lrn base step0 step1 bound) w₂) inF₂ inNeg₂ g₂ :=
    funext fun r => sp₂.2.2.2.1 r
  by_cases hw : w₁ ≤ w₂
  · let d₂ := w₂ - (w₁ - 1)
    let hY12 : ∀ i : Fin k, EF0 hyps
        (vecEqFormula (argVecF inF₁ i.succ) (argVecF inF₂ i.succ)) (pYFlip.eval n) := fun i =>
      EF0.le (poly_add_left (poly_add_left hYP)) (hY i)
    let hBaseRaw := ef_func_congr base w₁ w₂ sp₁.2.1 sp₂.2.1 (fun i =>
      EF0.retype _ (hY12 i) (by
        rw [argVecF_packVecsF_fun, argVecF_packVecsF_fun]))
    have hBaseRawP : (funcCongrSlope base).eval (max w₁ w₂) * pYFlip.eval n +
        (funcCongrBase base).eval (max w₁ w₂) ≤ pBaseCongr.eval n := by
      rw [max_eq_right hw]
      exact poly_add (poly_mul (poly_comp hw2P) (le_refl _)) (poly_comp hw2P)
    let hBase0 : EF0 hyps (vecEqFormula (s1 0) (s2 0)) (pBaseS0.eval n) :=
      EF0.le (by
        have hm1 : max (((lenPoly base).max (lenPoly bound)).eval w₁)
            (((lenPoly base).max (lenPoly bound)).eval w₂) ≤ pOut.eval n := Nat.max_le.2 ⟨hO1, hO2⟩
        have hm2 : max ((lenPoly base).eval w₁) ((lenPoly base).eval w₂) ≤ pOut.eval n :=
          Nat.max_le.2
            ⟨Nat.le_trans (PolyBound.le_eval_max_left _ _ w₁) hO1,
             Nat.le_trans (PolyBound.le_eval_max_left _ _ w₂) hO2⟩
        rw [Nat.add_assoc _ (5 * coreC) 5]
        exact poly_add (poly_mul hm1 (poly_add (poly_add hBaseRawP
          (poly_mul hm2 (poly_const (5 * coreC) n))) (poly_const (5 * coreC + 5) n)))
          (poly_const coreC n))
        (efAlignedVecEqCongr hBaseRaw
          (vecPadF_eq_of_eq_pad (s1 0) _ sp₁.2.2.1 (PolyBound.le_eval_max_left _ _ w₁))
          (vecPadF_eq_of_eq_pad (s2 0) _ sp₂.2.2.1 (PolyBound.le_eval_max_left _ _ w₂)))
    let hZero2 : ∀ i : Fin w₂, i.val < d₂ →
        EF0 hyps (vecDisjF (shiftVecF x₂ (w₂ - (i.val + 1))) w₂).neg (pNz.eval n) := fun i hi =>
      let sh := w₂ - (i.val + 1)
      let hbot : ∀ r : ℕ, r < max w₂ 0 →
          EF0 hyps (fregeIff (vecPadF (shiftVecF x₂ sh) r)
            (vecPadF (Fin.elim0 : Fin 0 → FregeFormula M) r)) (pPref.eval n) := fun r hr =>
        have hr2 : r < w₂ := by rw [max_eq_left (Nat.zero_le w₂)] at hr; exact hr
        have hge : w₁ ≤ sh + r + 1 := by omega
        EF0.le (by
          rw [Nat.add_assoc _ coreC 1]
          exact poly_add hXHP (poly_const (coreC + 1) n))
          (EF0.retype _ (EF0.iffSymm (hXH (sh + r))) (by
            rw [vecPadF_shiftVecF]; simp only [hr2, ↓reduceIte]
            rw [vecPadF_eq_falsum x₁ hge,
              vecPadF_eq_falsum (Fin.elim0 : Fin 0 → FregeFormula M) (Nat.zero_le r)]))
      EF0.le (by
        rw [max_eq_left (Nat.zero_le w₂), Nat.add_assoc _ (95 * coreC) 15,
          Nat.add_assoc _ coreC 1]
        exact poly_add (poly_mul (poly_add hw2P (poly_const 1 n))
          (poly_add (le_refl _) (poly_const (95 * coreC + 15) n))) (poly_const (coreC + 1) n))
        (EF0.iffBotE (EF0.vecDisjF_congr_wide hbot))
    let dZ2 := efLrnZeroStages (stageF := s2) (B_nz := pNz.eval n) sp₂.2.2.2.2 d₂ (by omega) hZero2
    have hZ2P : ((lenPoly base).max (lenPoly bound)).eval w₂ *
          (pNz.eval n + (w₂ + 1) * (25 * coreC) + 64 * coreC + 10) + coreC ≤ pZero.eval n := by
      rw [Nat.add_assoc _ (64 * coreC) 10]
      exact poly_add (poly_mul hO2 (poly_add (poly_add (le_refl _)
        (poly_mul (poly_add hw2P (poly_const 1 n)) (poly_const (25 * coreC) n)))
        (poly_const (64 * coreC + 10) n))) (poly_const coreC n)
    let dZ2Sym := EF0.mp dZ2 (EF0.vecEqFormula_symm hyps (s2 ⟨d₂, by omega⟩) (s2 0))
    let dInit := EF0.mp dZ2Sym (EF0.mp hBase0 (EF0.vecEqFormula_trans hyps (s1 0) (s2 0)
      (s2 ⟨d₂, by omega⟩)))
    have hInitP :
        pBaseS0.eval n +
          (((lenPoly base).max (lenPoly bound)).eval w₂ *
              (pNz.eval n + (w₂ + 1) * (25 * coreC) + 64 * coreC + 10) + coreC +
            (max (((lenPoly base).max (lenPoly bound)).eval w₂)
                (((lenPoly base).max (lenPoly bound)).eval w₂) * (24 * coreC) + 3 * coreC) + 1) +
          ((((lenPoly base).max (lenPoly bound)).eval w₁ +
              ((lenPoly base).max (lenPoly bound)).eval w₂ +
              ((lenPoly base).max (lenPoly bound)).eval w₂ + 1) * (420 * coreC)) + 2 ≤
        pInit.eval n := by
      rw [Nat.max_self]
      have hsym : ((((lenPoly base).max (lenPoly bound)).eval w₂ *
            (pNz.eval n + (w₂ + 1) * (25 * coreC) + 64 * coreC + 10) + coreC) +
          ((((lenPoly base).max (lenPoly bound)).eval w₂) * (24 * coreC) + 3 * coreC) + 1) ≤
          ((pZero.add (pOut.mul (PolyBound.const (24 * coreC)))).add
            (PolyBound.const (3 * coreC + 1))).eval n := by
        have h1 := Nat.add_le_add hZ2P (poly_mul hO2 (poly_const (24 * coreC) n))
        have htot := poly_add (Nat.le_trans h1 (PolyBound.le_eval_add _ _ n))
          (poly_const (3 * coreC + 1) n)
        generalize coreC = C at htot ⊢; omega
      have hsum : ((lenPoly base).max (lenPoly bound)).eval w₁ +
          ((lenPoly base).max (lenPoly bound)).eval w₂ +
          ((lenPoly base).max (lenPoly bound)).eval w₂ + 1 ≤
          (((PolyBound.const 3).mul pOut).add (PolyBound.const 1)).eval n := by
        have h3 : ((lenPoly base).max (lenPoly bound)).eval w₁ +
            ((lenPoly base).max (lenPoly bound)).eval w₂ +
            ((lenPoly base).max (lenPoly bound)).eval w₂ ≤ 3 * pOut.eval n := by omega
        exact poly_add (Nat.le_trans h3 (poly_mul (poly_const 3 n) (le_refl _))) (poly_const 1 n)
      have htr := poly_mul hsum (poly_const (420 * coreC) n)
      have htot := poly_add (poly_add (poly_add hsym (le_refl (pBaseS0.eval n))) htr)
        (poly_const 2 n)
      dsimp only [pInit] at htot ⊢; generalize coreC = C at htot hsym htr hZ2P ⊢; omega
    let hPrefM : ∀ t : Fin (w₁ - 1), ∀ r : ℕ, r < max w₁ w₂ →
        EF0 hyps (fregeIff
          (vecPadF (shiftVecF x₁ (w₁ - (0 + t.val + 1))) r)
          (vecPadF (shiftVecF x₂ (w₂ - (d₂ + t.val + 1))) r)) (pPref.eval n) := fun t r _ =>
      let sh₁ := w₁ - (0 + t.val + 1)
      let sh₂ := w₂ - (d₂ + t.val + 1)
      have hsh : sh₁ = sh₂ + 1 := by dsimp only [sh₁, sh₂, d₂]; omega
      if hr1 : r < w₁ then
        have hr2 : r < w₂ := Nat.lt_of_lt_of_le hr1 hw
        EF0.le (poly_add_left hXHP) (EF0.retype _ (hXH (sh₂ + r)) (by
          rw [vecPadF_shiftVecF, vecPadF_shiftVecF]; simp only [hr1, hr2, ↓reduceIte]
          have he : sh₂ + r + 1 = sh₁ + r := by omega
          rw [he]))
      else if hr2 : r < w₂ then
        have hge : w₁ ≤ sh₂ + r + 1 := by omega
        EF0.le (poly_add_left hXHP) (EF0.retype _ (hXH (sh₂ + r)) (by
          rw [vecPadF_shiftVecF, vecPadF_shiftVecF]; simp only [hr1, hr2, ↓reduceIte]
          rw [vecPadF_eq_falsum x₁ hge]))
      else
        EF0.le (by
          have h1 := poly_const (coreC + 1) n
          have h2 := PolyBound.le_eval_add_right pXH (PolyBound.const (coreC + 1)) n
          dsimp only [pPref]; generalize coreC = C at h1 h2 ⊢; omega)
          (EF0.retype _ (EF0.iffRefl hyps FregeFormula.falsum) (by
            rw [vecPadF_shiftVecF, vecPadF_shiftVecF]; simp only [hr1, hr2, ↓reduceIte]))
    let dInit' : EF0 hyps (vecEqFormula (s1 0) (s2 ⟨d₂, by omega⟩)) (pInit.eval n) :=
      EF0.le (by
        have hle : _ ≤ pInit.eval n := hInitP
        generalize coreC = C at hle ⊢; omega) dInit
    let dMatch := efLrnMatchStages base step0 step1 bound hw sp₁ sp₂ 0 d₂ (w₁ - 1)
      (by omega) (by omega) hBase0 hY12 hPrefM dInit'
    let hStepB := hStepP hw1P hw2P (le_refl _) (le_refl _) (le_refl _)
    have hMainB : pInit.eval n + (w₁ - 1) *
        (5 * efLrnMatchStepBound base step0 step1 bound w₁ w₂
          (pPref.eval n) (pYFlip.eval n) (pBaseS0.eval n) + 1) ≤ pMain.eval n :=
      poly_add (le_refl _) (poly_mul (poly_sub_le hw1P)
        (poly_add (poly_mul (poly_const 5 n) hStepB) (poly_const 1 n)))
    exact ⟨EF0.le (poly_add_left (poly_add_left hMainB)) (EF0.retype _ dMatch (by
      have he1 : (⟨0 + (w₁ - 1), by omega⟩ : Fin (w₁ + 1)) = ⟨w₁ - 1, by omega⟩ :=
        Fin.ext (by simp)
      have he2 : (⟨d₂ + (w₁ - 1), by omega⟩ : Fin (w₂ + 1)) = Fin.last w₂ :=
        Fin.ext (by dsimp only [d₂, Fin.last]; omega)
      exact congrArg₂ vecEqFormula (congrArg s1 he1) ((congrArg s2 he2).trans hLrnOut)))⟩
  · have hw21 : w₂ ≤ w₁ := Nat.le_of_lt (Nat.lt_of_not_ge hw)
    have hw2lt : w₂ < w₁ := Nat.lt_of_not_ge hw
    let d₁ := (w₁ - 1) - w₂
    let hY21 : ∀ i : Fin k, EF0 hyps
        (vecEqFormula (argVecF inF₂ i.succ) (argVecF inF₁ i.succ)) (pYFlip.eval n) := fun i =>
      EF0.le (by
        rw [max_eq_left hw21]
        have h1 : B_y + (w₁ * (24 * coreC) + 3 * coreC) + 1 =
            (B_y + w₁ * (24 * coreC)) + (3 * coreC + 1) := by omega
        rw [h1]
        exact poly_add (poly_add hYP (poly_mul hw1P (poly_const (24 * coreC) n)))
          (poly_const (3 * coreC + 1) n))
        (EF0.mp (hY i) (EF0.vecEqFormula_symm hyps (argVecF inF₁ i.succ) (argVecF inF₂ i.succ)))
    let hBaseRaw := ef_func_congr base w₂ w₁ sp₂.2.1 sp₁.2.1 (fun i =>
      EF0.retype _ (hY21 i) (by
        rw [argVecF_packVecsF_fun, argVecF_packVecsF_fun]))
    have hBaseRawP : (funcCongrSlope base).eval (max w₂ w₁) * pYFlip.eval n +
        (funcCongrBase base).eval (max w₂ w₁) ≤ pBaseCongr.eval n := by
      rw [max_eq_right hw21]
      exact poly_add (poly_mul (poly_comp hw1P) (le_refl _)) (poly_comp hw1P)
    let hBase0 : EF0 hyps (vecEqFormula (s2 0) (s1 0)) (pBaseS0.eval n) :=
      EF0.le (by
        have hm1 : max (((lenPoly base).max (lenPoly bound)).eval w₂)
            (((lenPoly base).max (lenPoly bound)).eval w₁) ≤ pOut.eval n := Nat.max_le.2 ⟨hO2, hO1⟩
        have hm2 : max ((lenPoly base).eval w₂) ((lenPoly base).eval w₁) ≤ pOut.eval n :=
          Nat.max_le.2
            ⟨Nat.le_trans (PolyBound.le_eval_max_left _ _ w₂) hO2,
             Nat.le_trans (PolyBound.le_eval_max_left _ _ w₁) hO1⟩
        rw [Nat.add_assoc _ (5 * coreC) 5]
        exact poly_add (poly_mul hm1 (poly_add (poly_add hBaseRawP
          (poly_mul hm2 (poly_const (5 * coreC) n))) (poly_const (5 * coreC + 5) n)))
          (poly_const coreC n))
        (efAlignedVecEqCongr hBaseRaw
          (vecPadF_eq_of_eq_pad (s2 0) _ sp₂.2.2.1 (PolyBound.le_eval_max_left _ _ w₂))
          (vecPadF_eq_of_eq_pad (s1 0) _ sp₁.2.2.1 (PolyBound.le_eval_max_left _ _ w₁)))
    let hZero1 : ∀ i : Fin w₁, i.val < d₁ →
        EF0 hyps (vecDisjF (shiftVecF x₁ (w₁ - (i.val + 1))) w₁).neg (pNz.eval n) := fun i hi =>
      let sh := w₁ - (i.val + 1)
      let hbot : ∀ r : ℕ, r < max w₁ 0 →
          EF0 hyps (fregeIff (vecPadF (shiftVecF x₁ sh) r)
            (vecPadF (Fin.elim0 : Fin 0 → FregeFormula M) r)) (pPref.eval n) := fun r hr =>
        have hr1 : r < w₁ := by rw [max_eq_left (Nat.zero_le w₁)] at hr; exact hr
        have hge : w₂ ≤ (sh - 1) + r := by dsimp only [sh, d₁] at hi ⊢; omega
        have hshPos : (sh - 1) + r + 1 = sh + r := by dsimp only [sh, d₁] at hi ⊢; omega
        EF0.le (poly_add_left hXHP) (EF0.retype _ (hXH ((sh - 1) + r)) (by
          rw [vecPadF_shiftVecF]; simp only [hr1, ↓reduceIte]
          rw [hshPos, vecPadF_eq_falsum x₂ hge,
            vecPadF_eq_falsum (Fin.elim0 : Fin 0 → FregeFormula M) (Nat.zero_le r)]))
      EF0.le (by
        rw [max_eq_left (Nat.zero_le w₁), Nat.add_assoc _ (95 * coreC) 15,
          Nat.add_assoc _ coreC 1]
        exact poly_add (poly_mul (poly_add hw1P (poly_const 1 n))
          (poly_add (le_refl _) (poly_const (95 * coreC + 15) n))) (poly_const (coreC + 1) n))
        (EF0.iffBotE (EF0.vecDisjF_congr_wide hbot))
    let dZ1 := efLrnZeroStages (stageF := s1) (B_nz := pNz.eval n) sp₁.2.2.2.2 d₁ (by omega) hZero1
    have hZ1P : ((lenPoly base).max (lenPoly bound)).eval w₁ *
          (pNz.eval n + (w₁ + 1) * (25 * coreC) + 64 * coreC + 10) + coreC ≤ pZero.eval n := by
      rw [Nat.add_assoc _ (64 * coreC) 10]
      exact poly_add (poly_mul hO1 (poly_add (poly_add (le_refl _)
        (poly_mul (poly_add hw1P (poly_const 1 n)) (poly_const (25 * coreC) n)))
        (poly_const (64 * coreC + 10) n))) (poly_const coreC n)
    let dZ1Sym := EF0.mp dZ1 (EF0.vecEqFormula_symm hyps (s1 ⟨d₁, by omega⟩) (s1 0))
    let dInit := EF0.mp dZ1Sym (EF0.mp hBase0 (EF0.vecEqFormula_trans hyps (s2 0) (s1 0)
      (s1 ⟨d₁, by omega⟩)))
    have hInitP :
        pBaseS0.eval n +
          (((lenPoly base).max (lenPoly bound)).eval w₁ *
              (pNz.eval n + (w₁ + 1) * (25 * coreC) + 64 * coreC + 10) + coreC +
            (max (((lenPoly base).max (lenPoly bound)).eval w₁)
                (((lenPoly base).max (lenPoly bound)).eval w₁) * (24 * coreC) + 3 * coreC) + 1) +
          ((((lenPoly base).max (lenPoly bound)).eval w₂ +
              ((lenPoly base).max (lenPoly bound)).eval w₁ +
              ((lenPoly base).max (lenPoly bound)).eval w₁ + 1) * (420 * coreC)) + 2 ≤
        pInit.eval n := by
      rw [Nat.max_self]
      have hsym : ((((lenPoly base).max (lenPoly bound)).eval w₁ *
            (pNz.eval n + (w₁ + 1) * (25 * coreC) + 64 * coreC + 10) + coreC) +
          ((((lenPoly base).max (lenPoly bound)).eval w₁) * (24 * coreC) + 3 * coreC) + 1) ≤
          ((pZero.add (pOut.mul (PolyBound.const (24 * coreC)))).add
            (PolyBound.const (3 * coreC + 1))).eval n := by
        have h1 := Nat.add_le_add hZ1P (poly_mul hO1 (poly_const (24 * coreC) n))
        have htot := poly_add (Nat.le_trans h1 (PolyBound.le_eval_add _ _ n))
          (poly_const (3 * coreC + 1) n)
        generalize coreC = C at htot ⊢; omega
      have hsum : ((lenPoly base).max (lenPoly bound)).eval w₂ +
          ((lenPoly base).max (lenPoly bound)).eval w₁ +
          ((lenPoly base).max (lenPoly bound)).eval w₁ + 1 ≤
          (((PolyBound.const 3).mul pOut).add (PolyBound.const 1)).eval n := by
        have h3 : ((lenPoly base).max (lenPoly bound)).eval w₂ +
            ((lenPoly base).max (lenPoly bound)).eval w₁ +
            ((lenPoly base).max (lenPoly bound)).eval w₁ ≤ 3 * pOut.eval n := by omega
        exact poly_add (Nat.le_trans h3 (poly_mul (poly_const 3 n) (le_refl _))) (poly_const 1 n)
      have htr := poly_mul hsum (poly_const (420 * coreC) n)
      have htot := poly_add (poly_add (poly_add hsym (le_refl (pBaseS0.eval n))) htr)
        (poly_const 2 n)
      dsimp only [pInit] at htot ⊢; generalize coreC = C at htot hsym htr hZ1P ⊢; omega
    let hPrefM : ∀ t : Fin w₂, ∀ r : ℕ, r < max w₂ w₁ →
        EF0 hyps (fregeIff
          (vecPadF (shiftVecF x₂ (w₂ - (0 + t.val + 1))) r)
          (vecPadF (shiftVecF x₁ (w₁ - (d₁ + t.val + 1))) r)) (pPref.eval n) := fun t r _ =>
      let sh₂ := w₂ - (0 + t.val + 1)
      let sh₁ := w₁ - (d₁ + t.val + 1)
      have hsh : sh₁ = sh₂ + 1 := by dsimp only [sh₁, sh₂, d₁]; omega
      if hr2 : r < w₂ then
        have hr1 : r < w₁ := Nat.lt_of_lt_of_le hr2 hw21
        EF0.le (by rw [Nat.add_assoc _ coreC 1]; exact poly_add hXHP (poly_const (coreC + 1) n))
          (EF0.retype _ (EF0.iffSymm (hXH (sh₂ + r))) (by
            rw [vecPadF_shiftVecF, vecPadF_shiftVecF]; simp only [hr1, hr2, ↓reduceIte]
            have he : sh₂ + r + 1 = sh₁ + r := by omega
            rw [he]))
      else if hr1 : r < w₁ then
        have hge : w₂ ≤ sh₂ + r := by omega
        EF0.le (by rw [Nat.add_assoc _ coreC 1]; exact poly_add hXHP (poly_const (coreC + 1) n))
          (EF0.retype _ (EF0.iffSymm (hXH (sh₂ + r))) (by
            rw [vecPadF_shiftVecF, vecPadF_shiftVecF]; simp only [hr1, hr2, ↓reduceIte]
            rw [vecPadF_eq_falsum x₂ hge]
            have he : sh₂ + r + 1 = sh₁ + r := by omega
            rw [he]))
      else
        EF0.le (by
          have h1 := poly_const (coreC + 1) n
          have h2 := PolyBound.le_eval_add_right pXH (PolyBound.const (coreC + 1)) n
          dsimp only [pPref]; generalize coreC = C at h1 h2 ⊢; omega)
          (EF0.retype _ (EF0.iffRefl hyps FregeFormula.falsum) (by
            rw [vecPadF_shiftVecF, vecPadF_shiftVecF]; simp only [hr1, hr2, ↓reduceIte]))
    let dInit' : EF0 hyps (vecEqFormula (s2 0) (s1 ⟨d₁, by omega⟩)) (pInit.eval n) :=
      EF0.le (by
        have hle : _ ≤ pInit.eval n := hInitP
        generalize coreC = C at hle ⊢; omega) dInit
    let dMatch := efLrnMatchStages base step0 step1 bound hw21 sp₂ sp₁ 0 d₁ w₂
      (by omega) (by omega) hBase0 hY21 hPrefM dInit'
    let hStepB := hStepP hw2P hw1P (le_refl _) (le_refl _) (le_refl _)
    have hMainB : pInit.eval n + w₂ *
        (5 * efLrnMatchStepBound base step0 step1 bound w₂ w₁
          (pPref.eval n) (pYFlip.eval n) (pBaseS0.eval n) + 1) ≤ pMain.eval n :=
      poly_add (le_refl _) (poly_mul hw2P
        (poly_add (poly_mul (poly_const 5 n) hStepB) (poly_const 1 n)))
    let dFlip := EF0.mp (EF0.le hMainB dMatch) (EF0.vecEqFormula_symm hyps _ _)
    exact ⟨EF0.le (by
      have hm : max (((lenPoly base).max (lenPoly bound)).eval w₂)
          (((lenPoly base).max (lenPoly bound)).eval w₁) ≤ pOut.eval n := Nat.max_le.2 ⟨hO2, hO1⟩
      have htot := poly_add (poly_add (le_refl (pMain.eval n))
          (poly_mul hm (poly_const (24 * coreC) n))) (poly_const (3 * coreC + 1) n)
      dsimp only [pFinal]; generalize coreC = C at htot ⊢; omega)
      (EF0.retype _ dFlip (by
        have he1 : (⟨d₁ + w₂, by omega⟩ : Fin (w₁ + 1)) = ⟨w₁ - 1, by omega⟩ :=
          Fin.ext (by dsimp only [d₁]; omega)
        have he2 : (⟨0 + w₂, by omega⟩ : Fin (w₂ + 1)) = Fin.last w₂ :=
          Fin.ext (by simp [Fin.last])
        exact congrArg₂ vecEqFormula (congrArg s1 he1) ((congrArg s2 he2).trans hLrnOut)))⟩

private def efVecEqS0Half_to_lsbFalse {M w₁ w₂ : ℕ} {hyps : List (FregeFormula M)}
    {x : Fin w₁ → FregeFormula M} {s0h : Fin w₂ → FregeFormula M} {B : ℕ}
    (hs0 : vecPadF s0h 0 = FregeFormula.falsum)
    (heq : EF0 hyps (vecEqFormula x s0h) B) :
    EF0 hyps (vecPadF x 0).neg (B + max w₁ w₂ * (5 * coreC) + 2 * coreC + 6) :=
  let h0 := EF0.retype (fregeIff (vecPadF x 0) FregeFormula.falsum)
    (EF0.vecEqFormula_to_padEq heq 0) (by rw [hs0])
  EF0.le (by generalize coreC = C; omega) (EF0.iffBotE h0)

private def efNotVecEqS0Half_to_lsbTrue {M w₁ w₂ : ℕ} {hyps : List (FregeFormula M)}
    {x : Fin w₁ → FregeFormula M} {s0h : Fin w₂ → FregeFormula M} {B_ne B_hi : ℕ}
    (hs0 : vecPadF s0h 0 = FregeFormula.falsum)
    (hhi : ∀ r : ℕ, EF0 hyps (fregeIff (vecPadF x (r + 1)) (vecPadF s0h (r + 1))) B_hi)
    (hne : EF0 hyps (vecEqFormula x s0h).neg B_ne) :
    EF0 hyps (vecPadF x 0)
      (5 * (max w₁ w₂ * (B_hi + 5 * coreC + 2) + coreC) + B_ne + 2 * coreC + 10) :=
  let hyps0 := (vecPadF x 0).neg :: hyps
  let hSub : ∀ φ ∈ hyps, φ ∈ hyps0 := fun _ hφ => List.mem_cons_of_mem _ hφ
  let hbit : ∀ j : ℕ, j < max w₁ w₂ →
      EF0 hyps0 (fregeIff (vecPadF x j) (vecPadF s0h j)) (B_hi + coreC + 2) := fun j _ =>
    match j with
    | 0 => EF0.le (by generalize coreC = C; omega)
        (EF0.retype _ (EF0.iffBotI (EF0.hyp hyps0 (vecPadF x 0).neg List.mem_cons_self))
          (by rw [hs0]))
    | r + 1 => EF0.le (by omega) (EF0.weaken hSub (hhi r))
  let hImp : EF0 hyps ((vecPadF x 0).neg.imp (vecEqFormula x s0h))
      (5 * (max w₁ w₂ * (B_hi + 5 * coreC + 2) + coreC)) :=
    EF0.deduct (EF0.le (by
      generalize coreC = C
      have he : B_hi + C + 2 + 4 * C = B_hi + 5 * C + 2 := by omega
      rw [he]) (EF0.vecEqFormula_of_padEq hbit))
  let hNN := EF0.mp hne (EF0.impContra hImp)
  EF0.le (by generalize coreC = C; omega) (EF0.notNotE hNN)

/-! ### Proof of All 14 `PV1EqAx` Axioms (`ef_pv1EqAx`) -/

private theorem efLrnStep_lsb {ctx : ℕ} (isOdd : Bool) (x : PV1Term false ctx) (pXH : PolyBound) :
    let parityF := if isOdd then (.neg (.eq x (s0Term (halfTerm x))))
      else (.eq x (s0Term (halfTerm x)))
    ∃ P : PolyBound, ∀ {M : ℕ} (n : ℕ) {hyps : List (FregeFormula M)}
      {inF inPar : Fin (ctx * n) → FregeFormula M} {gPar : ℕ → FregeFormula M}
      {wPref Bpar : ℕ} (prefF : Fin wPref → FregeFormula M),
      HasGates hyps (qfCircuit n parityF).gates inF inPar gPar →
      EF0 hyps (qfOutF n parityF inF inPar gPar) Bpar → Bpar ≤ 10 * coreC →
      (∀ {inNegX : Fin (ctx * n) → FregeFormula M} {gX : ℕ → FregeFormula M},
        HasGates hyps (pv1FuncCircuit x.toFunc n).gates inF inNegX gX →
        ∀ r : ℕ, EF0 hyps (fregeIff (vecPadF (termOutF x n inF inNegX gX) r)
          (vecPadF prefF r)) (pXH.eval n)) →
      Nonempty (EF0 hyps (if isOdd then vecPadF prefF 0 else (vecPadF prefF 0).neg) (P.eval n)) := by
  intro parityF
  let pLx := lenPoly x.toFunc
  let pLs0h := lenPoly (s0Term (halfTerm x)).toFunc
  let pSameX := funcSamePoly x.toFunc
  let pS0hBit := (pSameX.add (pLx.mul (PolyBound.const (5 * coreC)))).add
    (PolyBound.const (2 * coreC + 6))
  let pPremPar := ((pLx.max pLs0h).add (PolyBound.const 1)).mul (PolyBound.const (130 * coreC))
    |>.add (PolyBound.const (40 * coreC + 20))
  let pLsb0 := (pPremPar.add ((pLx.max pLs0h).mul (PolyBound.const (5 * coreC)))).add
    (PolyBound.const (2 * coreC + 6))
  let pLsb1 := ((PolyBound.const 5).mul
    (((pLx.max pLs0h).mul (pS0hBit.add (PolyBound.const (5 * coreC + 2)))).add
      (PolyBound.const coreC))).add pPremPar |>.add (PolyBound.const (2 * coreC + 10))
  let pLsb := ((pLsb0.max pLsb1).add pXH).add (PolyBound.const (4 * coreC + 10))
  refine ⟨pLsb, fun {M} n {hyps inF inPar gPar wPref Bpar} prefF hParG dPar hBpar hX_to_pref => ?_⟩
  have hPremParP : Bpar + ((max (pLx.eval n) (pLs0h.eval n) + 1) * (130 * coreC) +
      (coreC + 2)) + coreC + (coreC + 1) ≤ pPremPar.eval n := by
    have hm := poly_max (le_refl (pLx.eval n)) (le_refl (pLs0h.eval n))
    have ha := poly_mul (poly_add hm (poly_const 1 n)) (poly_const (130 * coreC) n)
    have hb := poly_const (40 * coreC + 20) n
    have hc := PolyBound.le_eval_add
      (((pLx.max pLs0h).add (PolyBound.const 1)).mul (PolyBound.const (130 * coreC)))
      (PolyBound.const (40 * coreC + 20)) n
    dsimp only [pPremPar]; generalize coreC = C at hBpar ha hb hc ⊢; omega
  cases isOdd with
  | false =>
      dsimp only [parityF, Bool.false_eq_true, ↓reduceIte] at hParG dPar ⊢
      let spPar := qfCircuit_hasGates n (.eq x (s0Term (halfTerm x))) hParG
      let dEqP := EF0.iffMP spPar.2.2.2.2 dPar
      have hs0z : vecPadF (termOutOf spPar.2.2.2.1) 0 = FregeFormula.falsum :=
        (s0Term_pad n (halfTerm x) spPar.2.2.2.1).1
      let dNeg0 := efVecEqS0Half_to_lsbFalse hs0z dEqP
      let dX0 := hX_to_pref spPar.2.2.1 0
      let dOut := EF0.mp dNeg0 (EF0.impContra (EF0.andElimR dX0))
      refine ⟨EF0.le ?_ dOut⟩
      have h2 := poly_add (poly_add hPremParP (poly_mul (poly_max (le_refl (pLx.eval n))
          (le_refl (pLs0h.eval n))) (poly_const (5 * coreC) n)))
        (poly_const (2 * coreC + 6) n)
      have h3 := Nat.le_trans h2 (PolyBound.le_eval_max_left pLsb0 pLsb1 n)
      have h4 := poly_add (poly_add h3 (le_refl (pXH.eval n))) (poly_const (4 * coreC + 10) n)
      dsimp only [pLsb, pLsb0, pLx, pLs0h] at h2 h3 h4 ⊢
      generalize coreC = C at h4 ⊢; omega
  | true =>
      dsimp only [parityF, ↓reduceIte] at hParG dPar ⊢
      let spNegP := qfCircuit_hasGates n (.neg (.eq x (s0Term (halfTerm x)))) hParG
      let spPar := qfCircuit_hasGates n (.eq x (s0Term (halfTerm x))) spNegP.2.1
      let dNeP0 := EF0.iffMP spNegP.2.2 dPar
      let dNeP := EF0.mp dNeP0 (EF0.impContra (EF0.andElimR spPar.2.2.2.2))
      let hS0p := s0Term_pad n (halfTerm x) spPar.2.2.2.1
      let spS0 := pv1FuncCircuit_hasGates (.comp .s0 (fun _ : Fin 1 => (halfTerm x).toFunc)) n
        spPar.2.2.2.1
      let hHp := halfTerm_pad n x (spS0.2.1 ⟨0, Nat.one_pos⟩)
      let spH := pv1FuncCircuit_hasGates (.comp .half (fun _ : Fin 1 => x.toFunc)) n
        (spS0.2.1 ⟨0, Nat.one_pos⟩)
      let hHi : ∀ r : ℕ, EF0 hyps
          (fregeIff (vecPadF (termOutOf spPar.2.2.1) (r + 1))
            (vecPadF (termOutOf spPar.2.2.2.1) (r + 1))) (pS0hBit.eval n) := fun r =>
        let dSame := ef_func_same_inputs x.toFunc n spPar.2.2.1 (spH.2.1 ⟨0, Nat.one_pos⟩)
        EF0.le (by
          rw [Nat.max_self]
          have h1 := poly_add (poly_add (le_refl (pSameX.eval n))
            (poly_mul (le_refl (pLx.eval n)) (poly_const (5 * coreC) n)))
            (poly_const (2 * coreC + 6) n)
          dsimp only [pS0hBit, pSameX, pLx] at h1 ⊢
          generalize coreC = C at h1 ⊢; omega)
          (EF0.retype _ (EF0.vecEqFormula_to_padEq dSame (r + 1))
            (congrArg (fregeIff _) ((hHp r).symm.trans (hS0p.2 r).symm)))
      let dPos0 := efNotVecEqS0Half_to_lsbTrue hS0p.1 hHi dNeP
      let dOut := EF0.iffMP (hX_to_pref spPar.2.2.1 0) dPos0
      refine ⟨EF0.le ?_ dOut⟩
      have h2 := poly_add (poly_add (poly_mul (poly_const 5 n)
          (poly_add (poly_mul (poly_max (le_refl (pLx.eval n)) (le_refl (pLs0h.eval n)))
              (poly_add (le_refl (pS0hBit.eval n)) (poly_const (5 * coreC + 2) n)))
            (poly_const coreC n))) hPremParP) (poly_const (2 * coreC + 10) n)
      have h3 := Nat.le_trans h2 (PolyBound.le_eval_max_right pLsb0 pLsb1 n)
      have h4 := poly_add (poly_add h3 (le_refl (pXH.eval n))) (poly_const (4 * coreC + 10) n)
      rw [Nat.add_assoc _ (5 * coreC) 2]
      dsimp only [pLsb, pLsb1, pLx, pLs0h] at h2 h3 h4 ⊢
      generalize coreC = C at h4 ⊢; omega

private theorem efLrnStep_stOnly {k ctx : ℕ} (isOdd : Bool)
    (base : PV1Func false k) (step0 step1 : PV1Func false (k + 2)) (bound : PV1Func false (k + 1))
    (x : PV1Term false ctx) (ys : Fin k → PV1Term false ctx) :
    let stepF := if isOdd then step1 else step0
    let argsX : Fin (k + 1) → PV1Term false ctx := Fin.cases x ys
    let argsH : Fin (k + 1) → PV1Term false ctx := Fin.cases (halfTerm x) ys
    let tLrnX : PV1Term false ctx := .app (.lrn base step0 step1 bound) argsX
    let tLrnH : PV1Term false ctx := .app (.lrn base step0 step1 bound) argsH
    let argsSt : Fin (k + 2) → PV1Term false ctx := Fin.cases x (Fin.cases tLrnH ys)
    let tSt : PV1Term false ctx := .app stepF argsSt
    let tBnd : PV1Term false ctx := .app bound argsX
    let tLeB : PV1Term false ctx := .app .leB (vec2 tSt tBnd)
    let tMin : PV1Term false ctx := minTerm tSt tBnd
    let pMidL := maxPolyFin fun i => lenPoly (argsX i).toFunc
    ∃ pStFinal : PolyBound,
      ∀ {M : ℕ} (n : ℕ) {hyps : List (FregeFormula M)}
        {inF inNegL inNegMin : Fin (ctx * n) → FregeFormula M} {gL gMin : ℕ → FregeFormula M}
        (hLrnX_G : HasGates hyps (pv1FuncCircuit tLrnX.toFunc n).gates inF inNegL gL)
        (hMin_G : HasGates hyps (pv1FuncCircuit tMin.toFunc n).gates inF inNegMin gMin),
        let spCompL := pv1FuncCircuit_hasGates
          (.comp (.lrn base step0 step1 bound) (fun i => (argsX i).toFunc)) n hLrnX_G
        let wMidL := pMidL.eval n
        let spLrnL := pv1FuncCircuit_hasGates (.lrn base step0 step1 bound) wMidL spCompL.2.2.1
        let hwMidL_pos : 1 ≤ wMidL := Nat.le_trans ((lenPoly x.toFunc).eval_pos n)
          (le_eval_maxPolyFin (fun i => lenPoly (argsX i).toFunc) ⟨0, Nat.succ_pos k⟩ n)
        let jLast : Fin wMidL := ⟨wMidL - 1, by omega⟩
        let edLast := LrnStageHasGates.efData (spLrnL.2.2.2.2 jLast)
        let spMin := pv1FuncCircuit_hasGates
          (.comp .cond (fun (i : Fin 3) => (vec3 tLeB tSt tBnd i).toFunc)) n hMin_G
        Nonempty (EF0 hyps (if isOdd then vecEqFormula edLast.st1Out (termOutOf (spMin.2.1 ⟨1, by decide⟩))
          else vecEqFormula edLast.st0Out (termOutOf (spMin.2.1 ⟨1, by decide⟩))) (pStFinal.eval n)) := by
  intro stepF argsX argsH tLrnX tLrnH argsSt tSt tBnd tLeB tMin pMidL
  let pLx := lenPoly x.toFunc
  let pMidH := maxPolyFin fun i => lenPoly (argsH i).toFunc
  let pMidSt := maxPolyFin fun i => lenPoly (argsSt i).toFunc
  let pW := pMidL.max (pMidH.max pMidSt)
  let pSameX := funcSamePoly x.toFunc
  let pSameY := maxPolyFin fun i : Fin k => funcSamePoly (ys i).toFunc
  let pOutSt := (lenPoly (PV1Term.app step0 argsSt).toFunc).max
    (lenPoly (PV1Term.app step1 argsSt).toFunc)
  let pOutLrn := ((lenPoly base).max (lenPoly bound)).comp pW
  let pStW := (PolyBound.id.max ((lenPoly base).max (lenPoly bound))).comp pW
  let pStRaw := ((lenPoly step0).comp pStW).max ((lenPoly step1).comp pStW)
  let pOutAll := ((pOutSt.max pOutLrn).max pStRaw).max pW
  let pXH := (pSameX.add (pLx.mul (PolyBound.const (5 * coreC)))).add
    (PolyBound.const (coreC + 5))
  let pY := (pW.mul ((pSameY.add (pW.mul (PolyBound.const (5 * coreC)))).add
    (PolyBound.const (5 * coreC + 5)))).add (PolyBound.const coreC)
  obtain ⟨pPrev, hPrevEq⟩ := efLrnPrevEqHalf base step0 step1 bound pW pXH pY
  let pStArg := ((pStW.max pW).mul
    ((((pSameX.add pPrev).add pSameY).add ((pOutAll.max pW).mul (PolyBound.const (5 * coreC)))).add
      (PolyBound.const (5 * coreC + 5)))).add (PolyBound.const coreC)
  let pStCongr := ((((funcCongrSlope step0).max (funcCongrSlope step1)).comp (pStW.max pW)).mul
    pStArg).add (((funcCongrBase step0).max (funcCongrBase step1)).comp (pStW.max pW))
  let pStFinal := (pOutAll.mul ((pStCongr.add (pOutAll.mul (PolyBound.const (5 * coreC)))).add
    (PolyBound.const (5 * coreC + 5)))).add (PolyBound.const coreC)
  refine ⟨pStFinal, fun {M} n {hyps inF inNegL inNegMin gL gMin} hLrnX_G hMin_G => ?_⟩
  let spCompL := pv1FuncCircuit_hasGates
    (.comp (.lrn base step0 step1 bound) (fun i => (argsX i).toFunc)) n hLrnX_G
  let wMidL := pMidL.eval n
  have hwMidL_pos : 1 ≤ wMidL := Nat.le_trans ((lenPoly x.toFunc).eval_pos n)
    (le_eval_maxPolyFin (fun i => lenPoly (argsX i).toFunc) ⟨0, Nat.succ_pos k⟩ n)
  have hwMidLP : wMidL ≤ pW.eval n := PolyBound.le_eval_max_left pMidL (pMidH.max pMidSt) n
  let spLrnL := pv1FuncCircuit_hasGates (.lrn base step0 step1 bound) wMidL spCompL.2.2.1
  let jLast : Fin wMidL := ⟨wMidL - 1, by omega⟩
  let edLast := LrnStageHasGates.efData (spLrnL.2.2.2.2 jLast)
  have hShZero : wMidL - (jLast.val + 1) = 0 := by dsimp only [jLast]; omega
  let spMin := pv1FuncCircuit_hasGates
    (.comp .cond (fun (i : Fin 3) => (vec3 tLeB tSt tBnd i).toFunc)) n hMin_G
  let hStCondG : HasGates hyps (pv1FuncCircuit tSt.toFunc n).gates inF _ _ := spMin.2.1 ⟨1, by decide⟩
  let spCompSt := pv1FuncCircuit_hasGates
    (.comp stepF (fun i => (argsSt i).toFunc)) n hStCondG
  let wMidSt := pMidSt.eval n
  have hwMidStP : wMidSt ≤ pW.eval n :=
    Nat.le_trans (PolyBound.le_eval_max_right pMidH pMidSt n) (PolyBound.le_eval_max_right _ _ n)
  let spCompLrnH := pv1FuncCircuit_hasGates
    (.comp (.lrn base step0 step1 bound) (fun i => (argsH i).toFunc)) n (spCompSt.2.1 (Fin.succ 0))
  let wMidH := pMidH.eval n
  have hwMidHP : wMidH ≤ pW.eval n :=
    Nat.le_trans (PolyBound.le_eval_max_left pMidH pMidSt n) (PolyBound.le_eval_max_right _ _ n)
  let spLrnH := pv1FuncCircuit_hasGates (.lrn base step0 step1 bound) wMidH spCompLrnH.2.2.1
  let spHalfIn := pv1FuncCircuit_hasGates (.comp .half (fun _ : Fin 1 => x.toFunc)) n
    (spCompLrnH.2.1 ⟨0, Nat.succ_pos k⟩)
  let hHalfPad := halfTerm_pad n x (spCompLrnH.2.1 ⟨0, Nat.succ_pos k⟩)
  have hXH_arg : ∀ r : ℕ, EF0 hyps (fregeIff
      (vecPadF (argVecF (compInFOf spCompL) ⟨0, Nat.succ_pos k⟩) (r + 1))
      (vecPadF (argVecF (compInFOf spCompLrnH) ⟨0, Nat.succ_pos k⟩) r))
      (pXH.eval n) := fun r => by
    let dSame := ef_func_same_inputs x.toFunc n (spCompL.2.1 ⟨0, Nat.succ_pos k⟩)
      (spHalfIn.2.1 ⟨0, Nat.one_pos⟩)
    refine EF0.le (by
      rw [Nat.max_self, Nat.add_assoc _ coreC 5]
      exact poly_add (poly_add (le_refl _) (poly_mul (le_refl _) (poly_const (5 * coreC) n)))
        (poly_const (coreC + 5) n))
      (EF0.retype _ (EF0.vecEqFormula_to_padEq dSame (r + 1)) ?_)
    have hxL : (lenPoly x.toFunc).eval n ≤ wMidL :=
      le_eval_maxPolyFin (fun i => lenPoly (argsX i).toFunc) ⟨0, Nat.succ_pos k⟩ n
    have hxH : (lenPoly (halfTerm x).toFunc).eval n ≤ wMidH :=
      le_eval_maxPolyFin (fun i => lenPoly (argsH i).toFunc) ⟨0, Nat.succ_pos k⟩ n
    congr 1
    · dsimp only [compInFOf]; rw [argVecF_packVecsF_fun]
      exact (vecPadF_trunc _ hxL (r + 1)).symm
    · dsimp only [compInFOf]; rw [argVecF_packVecsF_fun]
      exact (hHalfPad r).symm.trans (vecPadF_trunc _ hxH r).symm
  have hY_arg : ∀ i : Fin k, EF0 hyps
      (vecEqFormula (argVecF (compInFOf spCompL) i.succ) (argVecF (compInFOf spCompLrnH) i.succ))
      (pY.eval n) := fun i => by
    let dSame := ef_func_same_inputs (ys i).toFunc n (spCompL.2.1 i.succ) (spCompLrnH.2.1 i.succ)
    have h1 : (lenPoly (ys i).toFunc).eval n ≤ wMidL :=
      le_eval_maxPolyFin (fun j => lenPoly (argsX j).toFunc) i.succ n
    have h2 : (lenPoly (ys i).toFunc).eval n ≤ wMidH :=
      le_eval_maxPolyFin (fun j => lenPoly (argsH j).toFunc) i.succ n
    let hSameP : (funcSamePoly (ys i).toFunc).eval n ≤ pSameY.eval n :=
      le_eval_maxPolyFin (fun (j : Fin k) => funcSamePoly (ys j).toFunc) i n
    refine EF0.le (by
      have hm1 : max wMidL wMidH ≤ pW.eval n := Nat.max_le.2 ⟨hwMidLP, hwMidHP⟩
      have hm2 : (lenPoly (ys i).toFunc).eval n ≤ pW.eval n := Nat.le_trans h1 hwMidLP
      rw [Nat.max_self, Nat.add_assoc _ (5 * coreC) 5]
      exact poly_add (poly_mul hm1 (poly_add (poly_add hSameP
        (poly_mul hm2 (poly_const (5 * coreC) n))) (poly_const (5 * coreC + 5) n)))
        (poly_const coreC n))
      (efAlignedVecEqCongr dSame
        (fun r => by dsimp only [compInFOf]; rw [argVecF_packVecsF_fun]; exact vecPadF_trunc _ h1 r)
        (fun r => by dsimp only [compInFOf]; rw [argVecF_packVecsF_fun]; exact vecPadF_trunc _ h2 r))
  obtain ⟨dPrevRaw⟩ := hPrevEq n wMidL wMidH hwMidL_pos spLrnL spLrnH hwMidLP hwMidHP
    (le_refl _) (le_refl _) hXH_arg hY_arg
  let WoutL := ((lenPoly base).max (lenPoly bound)).eval wMidL
  let WstL := (PolyBound.id.max ((lenPoly base).max (lenPoly bound))).eval wMidL
  have hWstLP : WstL ≤ pStW.eval n := poly_comp hwMidLP
  have hWoutLP : WoutL ≤ pOutAll.eval n :=
    Nat.le_trans (Nat.le_trans (poly_comp hwMidLP) (PolyBound.le_eval_max_right pOutSt pOutLrn n))
      (Nat.le_trans (PolyBound.le_eval_max_left _ pStRaw n) (PolyBound.le_eval_max_left _ pW n))
  have hL_le_st : wMidL ≤ WstL := Nat.le_trans (Nat.le_succ wMidL)
    (by simpa only [PolyBound.eval_id] using
      PolyBound.le_eval_max_left PolyBound.id ((lenPoly base).max (lenPoly bound)) wMidL)
  have hO_le_st : WoutL ≤ WstL :=
    PolyBound.le_eval_max_right PolyBound.id ((lenPoly base).max (lenPoly bound)) wMidL
  let hStArgs : ∀ i : Fin (k + 2), EF0 hyps
      (vecEqFormula (argVecF edLast.stInF i) (argVecF (compInFOf spCompSt) i))
      (pStArg.eval n) := fun i =>
    i.cases
      (let dSame := ef_func_same_inputs x.toFunc n (spCompL.2.1 ⟨0, Nat.succ_pos k⟩)
        (spCompSt.2.1 ⟨0, Nat.succ_pos (k + 1)⟩)
       have hxL : (lenPoly x.toFunc).eval n ≤ wMidL :=
         le_eval_maxPolyFin (fun j => lenPoly (argsX j).toFunc) ⟨0, Nat.succ_pos k⟩ n
       have hxS : (lenPoly x.toFunc).eval n ≤ wMidSt :=
         le_eval_maxPolyFin (fun j => lenPoly (argsSt j).toFunc) ⟨0, Nat.succ_pos (k + 1)⟩ n
       EF0.le (by
         have hm1 : max WstL wMidSt ≤ (pStW.max pW).eval n := poly_max hWstLP hwMidStP
         have hm2 : (lenPoly x.toFunc).eval n ≤ (pOutAll.max pW).eval n :=
           Nat.le_trans hxL (Nat.le_trans hwMidLP (PolyBound.le_eval_max_right _ _ n))
         rw [Nat.max_self, Nat.add_assoc _ (5 * coreC) 5]
         exact poly_add (poly_mul hm1 (poly_add (poly_add
           (poly_add_left (poly_add_left (le_refl (pSameX.eval n))))
           (poly_mul hm2 (poly_const (5 * coreC) n))) (poly_const (5 * coreC + 5) n)))
           (poly_const coreC n))
         (efAlignedVecEqCongr dSame
           (fun r => by
             rw [vecPadF_eq_of_eq_pad _ _ (fun j => argVecF_consVec_zero _ _ j) hL_le_st r]
             change vecPadF (shiftVecF (argVecF (compInFOf spCompL) ⟨0, Nat.succ_pos k⟩)
               (wMidL - (jLast.val + 1))) r = _
             rw [hShZero, vecPadF_shiftVecF]
             by_cases hr : r < wMidL
             · rw [ite_eq_left hr, Nat.zero_add]
               dsimp only [compInFOf]; rw [argVecF_packVecsF_fun]; exact vecPadF_trunc _ hxL r
             · rw [ite_eq_right hr]; exact (vecPadF_eq_falsum _ (by omega)).symm)
           (fun r => by
             dsimp only [compInFOf]; rw [argVecF_packVecsF_fun]
             exact vecPadF_trunc _ hxS r)))
      (fun j => j.cases
        (have hH_le_out : (lenPoly (.lrn base step0 step1 bound)).eval wMidH ≤
            (lenPoly tLrnH.toFunc).eval n :=
          (lenPoly (.lrn base step0 step1 bound)).le_eval_comp _ n
         have hH_le_st : (lenPoly tLrnH.toFunc).eval n ≤ wMidSt :=
           le_eval_maxPolyFin (fun j => lenPoly (argsSt j).toFunc) (Fin.succ 0) n
         EF0.le (by
           have hm1 : max WstL wMidSt ≤ (pStW.max pW).eval n := poly_max hWstLP hwMidStP
           have hm2 : max WoutL ((lenPoly (.lrn base step0 step1 bound)).eval wMidH) ≤
               (pOutAll.max pW).eval n :=
             Nat.le_trans (Nat.max_le.2 ⟨hWoutLP, Nat.le_trans (Nat.le_trans (poly_comp hwMidHP)
               (PolyBound.le_eval_max_right pOutSt pOutLrn n))
               (Nat.le_trans (PolyBound.le_eval_max_left _ pStRaw n)
                 (PolyBound.le_eval_max_left _ pW n))⟩) (PolyBound.le_eval_max_left _ _ n)
           rw [Nat.add_assoc _ (5 * coreC) 5]
           exact poly_add (poly_mul hm1 (poly_add (poly_add
             (poly_add_left (poly_add_right (le_refl (pPrev.eval n))))
             (poly_mul hm2 (poly_const (5 * coreC) n))) (poly_const (5 * coreC + 5) n)))
             (poly_const coreC n))
           (efAlignedVecEqCongr dPrevRaw
             (fun r => vecPadF_eq_of_eq_pad _ _ (fun j => argVecF_consVec_succ _ _ 0 j) hO_le_st r)
             (fun r => by
               dsimp only [compInFOf, argsSt]
               rw [argVecF_packVecsF_fun, Fin.cases_succ, Fin.cases_zero,
                  vecPadF_trunc _ hH_le_st r]
               dsimp only [tLrnH, PV1Term.toFunc]
               exact vecPadF_eq_of_eq_pad _ _ spCompLrnH.2.2.2 hH_le_out r)))
        (fun idx =>
          let dSame := ef_func_same_inputs (ys idx).toFunc n (spCompL.2.1 idx.succ)
            (spCompSt.2.1 idx.succ.succ)
          have hyL : (lenPoly (ys idx).toFunc).eval n ≤ wMidL :=
            le_eval_maxPolyFin (fun j => lenPoly (argsX j).toFunc) idx.succ n
          have hyS : (lenPoly (ys idx).toFunc).eval n ≤ wMidSt :=
            le_eval_maxPolyFin (fun j => lenPoly (argsSt j).toFunc) idx.succ.succ n
          let hSameP : (funcSamePoly (ys idx).toFunc).eval n ≤ pSameY.eval n :=
            le_eval_maxPolyFin (fun (j : Fin k) => funcSamePoly (ys j).toFunc) idx n
          EF0.le (by
            have hm1 : max WstL wMidSt ≤ (pStW.max pW).eval n := poly_max hWstLP hwMidStP
            have hm2 : (lenPoly (ys idx).toFunc).eval n ≤ (pOutAll.max pW).eval n :=
              Nat.le_trans hyL (Nat.le_trans hwMidLP (PolyBound.le_eval_max_right _ _ n))
            rw [Nat.max_self, Nat.add_assoc _ (5 * coreC) 5]
            exact poly_add (poly_mul hm1 (poly_add (poly_add
              (poly_add_right hSameP)
              (poly_mul hm2 (poly_const (5 * coreC) n))) (poly_const (5 * coreC + 5) n)))
              (poly_const coreC n))
            (efAlignedVecEqCongr dSame
              (fun r => by
                rw [vecPadF_eq_of_eq_pad _ _ (fun j => argVecF_consVec_succ _ _ idx.succ j)
                  hL_le_st r]
                change vecPadF (argVecF (compInFOf spCompL) idx.succ) r = _
                dsimp only [compInFOf]; rw [argVecF_packVecsF_fun]
                exact vecPadF_trunc _ hyL r)
              (fun r => by
                dsimp only [compInFOf]; rw [argVecF_packVecsF_fun]
                exact vecPadF_trunc _ hyS r))))
  let dStCongr : EF0 hyps
      (if isOdd then vecEqFormula edLast.st1Out (termOutOf hStCondG)
        else vecEqFormula edLast.st0Out (termOutOf hStCondG))
      (pStFinal.eval n) := by
    have hRawAll : pStRaw.eval n ≤ pOutAll.eval n :=
      Nat.le_trans (PolyBound.le_eval_max_right (pOutSt.max pOutLrn) pStRaw n)
        (PolyBound.le_eval_max_left _ pW n)
    have hStAll : pOutSt.eval n ≤ pOutAll.eval n :=
      Nat.le_trans (PolyBound.le_eval_max_left pOutSt pOutLrn n)
        (Nat.le_trans (PolyBound.le_eval_max_left _ pStRaw n) (PolyBound.le_eval_max_left _ pW n))
    have hStRawP : (lenPoly stepF).eval WstL ≤ pOutAll.eval n := by
      cases isOdd <;> [exact Nat.le_trans (Nat.le_trans (poly_comp hWstLP)
        (PolyBound.le_eval_max_left _ _ n)) hRawAll;
        exact Nat.le_trans (Nat.le_trans (poly_comp hWstLP)
        (PolyBound.le_eval_max_right _ _ n)) hRawAll]
    have hOutStP : (lenPoly tSt.toFunc).eval n ≤ pOutAll.eval n := by
      cases isOdd <;> [exact Nat.le_trans (PolyBound.le_eval_max_left _ _ n) hStAll;
        exact Nat.le_trans (PolyBound.le_eval_max_right _ _ n) hStAll]
    have hmW : max WstL wMidSt ≤ (pStW.max pW).eval n := poly_max hWstLP hwMidStP
    let mkStCase (stepG : PV1Func false (k + 2))
        {inNegEd : Fin ((k + 2) * WstL) → FregeFormula M} {gEd : ℕ → FregeFormula M}
        {inNegG : Fin (ctx * n) → FregeFormula M} {gG : ℕ → FregeFormula M}
        (hHas : HasGates hyps (pv1FuncCircuit stepG WstL).gates edLast.stInF inNegEd gEd)
        (hCondG : HasGates hyps (pv1FuncCircuit (PV1Term.app stepG argsSt).toFunc n).gates inF inNegG gG)
        (spStG : PV1FuncEFSpec (.comp stepG (fun i => (argsSt i).toFunc)) n hyps inF inNegG gG)
        (hSl : (funcCongrSlope stepG).eval (max WstL wMidSt) ≤
          (((funcCongrSlope step0).max (funcCongrSlope step1)).comp (pStW.max pW)).eval n)
        (hBs : (funcCongrBase stepG).eval (max WstL wMidSt) ≤
          (((funcCongrBase step0).max (funcCongrBase step1)).comp (pStW.max pW)).eval n)
        (hRawL : (lenPoly stepG).eval WstL ≤ pOutAll.eval n)
        (hAppL : (lenPoly (PV1Term.app stepG argsSt).toFunc).eval n ≤ pOutAll.eval n)
        (hArgsG : ∀ i : Fin (k + 2), EF0 hyps
          (vecEqFormula (argVecF edLast.stInF i) (argVecF (compInFOf spStG) i)) (pStArg.eval n)) :
        EF0 hyps (vecEqFormula (outVecF (pv1FuncCircuit stepG WstL) edLast.stInF inNegEd gEd)
          (termOutOf hCondG)) (pStFinal.eval n) := by
      have hOutG : (lenPoly stepG).eval wMidSt ≤ (lenPoly (PV1Term.app stepG argsSt).toFunc).eval n :=
        (lenPoly stepG).le_eval_comp _ n
      have hRawB : (funcCongrSlope stepG).eval (max WstL wMidSt) * pStArg.eval n +
          (funcCongrBase stepG).eval (max WstL wMidSt) ≤ pStCongr.eval n :=
        poly_add (p := ((funcCongrSlope step0).max (funcCongrSlope step1)).comp (pStW.max pW) |>.mul pStArg)
          (q := ((funcCongrBase step0).max (funcCongrBase step1)).comp (pStW.max pW))
          (poly_mul hSl (le_refl _)) hBs
      have hm1 := Nat.max_le.2 ⟨hRawL, hAppL⟩
      have hm2 := Nat.max_le.2 ⟨hRawL, Nat.le_trans hOutG hAppL⟩
      have hBd : max ((lenPoly stepG).eval WstL) ((lenPoly (PV1Term.app stepG argsSt).toFunc).eval n) *
            (((funcCongrSlope stepG).eval (max WstL wMidSt) * pStArg.eval n +
              (funcCongrBase stepG).eval (max WstL wMidSt)) +
            max ((lenPoly stepG).eval WstL) ((lenPoly stepG).eval wMidSt) * (5 * coreC) +
              5 * coreC + 5) + coreC ≤ pStFinal.eval n := by
        rw [Nat.add_assoc _ (5 * coreC) 5]
        exact poly_add (p := pOutAll.mul ((pStCongr.add (pOutAll.mul (PolyBound.const (5 * coreC)))).add
            (PolyBound.const (5 * coreC + 5)))) (q := PolyBound.const coreC)
          (poly_mul hm1 (poly_add (p := pStCongr.add (pOutAll.mul (PolyBound.const (5 * coreC))))
            (q := PolyBound.const (5 * coreC + 5))
            (poly_add (p := pStCongr) (q := pOutAll.mul (PolyBound.const (5 * coreC)))
              hRawB (poly_mul hm2 (poly_const (5 * coreC) n))) (poly_const (5 * coreC + 5) n)))
          (poly_const coreC n)
      let dRaw := ef_func_congr stepG WstL wMidSt hHas spStG.2.2.1 hArgsG
      let dAl := efAlignedVecEqCongr dRaw (fun _ => rfl)
        (vecPadF_eq_of_eq_pad (termOutOf hCondG) _ spStG.2.2.2 hOutG)
      exact EF0.le hBd dAl
    cases isOdd with
    | false =>
        dsimp only [Bool.false_eq_true, ↓reduceIte, stepF] at tSt hStRawP hOutStP hStCondG spCompSt hStArgs
        exact EF0.retype _ (mkStCase step0 edLast.has_st0 hStCondG spCompSt
          (Nat.le_trans (PolyBound.le_eval_max_left _ _ _) (poly_comp hmW))
          (Nat.le_trans (PolyBound.le_eval_max_left _ _ _) (poly_comp hmW))
          hStRawP hOutStP hStArgs) (ite_eq_right Bool.false_ne_true).symm
    | true =>
        dsimp only [↓reduceIte, stepF] at tSt hStRawP hOutStP hStCondG spCompSt hStArgs
        exact EF0.retype _ (mkStCase step1 edLast.has_st1 hStCondG spCompSt
          (Nat.le_trans (PolyBound.le_eval_max_right _ _ _) (poly_comp hmW))
          (Nat.le_trans (PolyBound.le_eval_max_right _ _ _) (poly_comp hmW))
          hStRawP hOutStP hStArgs) (ite_eq_left (rfl : true = true)).symm
  exact ⟨dStCongr⟩

private theorem efLrnStep_bndOnly {k ctx : ℕ} (isOdd : Bool)
    (base : PV1Func false k) (step0 step1 : PV1Func false (k + 2)) (bound : PV1Func false (k + 1))
    (x : PV1Term false ctx) (ys : Fin k → PV1Term false ctx) :
    let stepF := if isOdd then step1 else step0
    let argsX : Fin (k + 1) → PV1Term false ctx := Fin.cases x ys
    let argsH : Fin (k + 1) → PV1Term false ctx := Fin.cases (halfTerm x) ys
    let tLrnX : PV1Term false ctx := .app (.lrn base step0 step1 bound) argsX
    let tLrnH : PV1Term false ctx := .app (.lrn base step0 step1 bound) argsH
    let tSt : PV1Term false ctx := .app stepF (Fin.cases x (Fin.cases tLrnH ys))
    let tBnd : PV1Term false ctx := .app bound argsX
    let tLeB : PV1Term false ctx := .app .leB (vec2 tSt tBnd)
    let tMin : PV1Term false ctx := minTerm tSt tBnd
    let pMidL := maxPolyFin fun i => lenPoly (argsX i).toFunc
    ∃ pBndFinal : PolyBound,
      ∀ {M : ℕ} (n : ℕ) {hyps : List (FregeFormula M)}
        {inF inNegL inNegMin : Fin (ctx * n) → FregeFormula M} {gL gMin : ℕ → FregeFormula M}
        (hLrnX_G : HasGates hyps (pv1FuncCircuit tLrnX.toFunc n).gates inF inNegL gL)
        (hMin_G : HasGates hyps (pv1FuncCircuit tMin.toFunc n).gates inF inNegMin gMin),
        let spCompL := pv1FuncCircuit_hasGates
          (.comp (.lrn base step0 step1 bound) (fun i => (argsX i).toFunc)) n hLrnX_G
        let wMidL := pMidL.eval n
        let spLrnL := pv1FuncCircuit_hasGates (.lrn base step0 step1 bound) wMidL spCompL.2.2.1
        let hwMidL_pos : 1 ≤ wMidL := Nat.le_trans ((lenPoly x.toFunc).eval_pos n)
          (le_eval_maxPolyFin (fun i => lenPoly (argsX i).toFunc) ⟨0, Nat.succ_pos k⟩ n)
        let jLast : Fin wMidL := ⟨wMidL - 1, by omega⟩
        let edLast := LrnStageHasGates.efData (spLrnL.2.2.2.2 jLast)
        let spMin := pv1FuncCircuit_hasGates
          (.comp .cond (fun (i : Fin 3) => (vec3 tLeB tSt tBnd i).toFunc)) n hMin_G
        Nonempty (EF0 hyps (vecEqFormula edLast.bndOut
          (termOutOf (spMin.2.1 ⟨2, by decide⟩))) (pBndFinal.eval n)) := by
  intro stepF argsX argsH tLrnX tLrnH tSt tBnd tLeB tMin pMidL
  let pSameX := funcSamePoly x.toFunc
  let pSameY := maxPolyFin fun i : Fin k => funcSamePoly (ys i).toFunc
  let pOutB := lenPoly tBnd.toFunc
  let pBndArg := (pMidL.mul ((pSameX.add pSameY).add (pMidL.mul (PolyBound.const (5 * coreC)))
    |>.add (PolyBound.const (5 * coreC + 5)))).add (PolyBound.const coreC)
  let pBndCongr := (((funcCongrSlope bound).comp pMidL).mul pBndArg).add
    ((funcCongrBase bound).comp pMidL)
  let pBndFinal := (pOutB.mul ((pBndCongr.add (pOutB.mul (PolyBound.const (5 * coreC)))).add
    (PolyBound.const (5 * coreC + 5)))).add (PolyBound.const coreC)
  refine ⟨pBndFinal, fun {M} n {hyps inF inNegL inNegMin gL gMin} hLrnX_G hMin_G => ?_⟩
  let spCompL := pv1FuncCircuit_hasGates
    (.comp (.lrn base step0 step1 bound) (fun i => (argsX i).toFunc)) n hLrnX_G
  let wMidL := pMidL.eval n
  have hwMidL_pos : 1 ≤ wMidL := Nat.le_trans ((lenPoly x.toFunc).eval_pos n)
    (le_eval_maxPolyFin (fun i => lenPoly (argsX i).toFunc) ⟨0, Nat.succ_pos k⟩ n)
  let spLrnL := pv1FuncCircuit_hasGates (.lrn base step0 step1 bound) wMidL spCompL.2.2.1
  let jLast : Fin wMidL := ⟨wMidL - 1, by omega⟩
  let edLast := LrnStageHasGates.efData (spLrnL.2.2.2.2 jLast)
  have hShZero : wMidL - (jLast.val + 1) = 0 := by dsimp only [jLast]; omega
  let spMin := pv1FuncCircuit_hasGates
    (.comp .cond (fun (i : Fin 3) => (vec3 tLeB tSt tBnd i).toFunc)) n hMin_G
  let hBndCondG : HasGates hyps (pv1FuncCircuit tBnd.toFunc n).gates inF _ _ := spMin.2.1 ⟨2, by decide⟩
  let spCompB := pv1FuncCircuit_hasGates (.comp bound (fun i => (argsX i).toFunc)) n hBndCondG
  let hBndArgs : ∀ i : Fin (k + 1), EF0 hyps
      (vecEqFormula (argVecF edLast.bndInF i) (argVecF (compInFOf spCompB) i))
      (pBndArg.eval n) := fun i =>
    i.cases
      (let dSame := ef_func_same_inputs x.toFunc n (spCompL.2.1 ⟨0, Nat.succ_pos k⟩)
        (spCompB.2.1 ⟨0, Nat.succ_pos k⟩)
       have hxL : (lenPoly x.toFunc).eval n ≤ wMidL :=
         le_eval_maxPolyFin (fun j => lenPoly (argsX j).toFunc) ⟨0, Nat.succ_pos k⟩ n
       EF0.le (by
         rw [Nat.add_assoc _ (5 * coreC) 5, Nat.max_self]
         exact poly_add (poly_mul (le_refl wMidL) (poly_add (poly_add
           (poly_add_left (le_refl (pSameX.eval n)))
           (poly_mul (Nat.max_le.2 ⟨hxL, hxL⟩) (poly_const (5 * coreC) n)))
           (poly_const (5 * coreC + 5) n))) (poly_const coreC n))
         (efAlignedVecEqCongr dSame
           (fun r => by
             rw [show argVecF edLast.bndInF 0 = edLast.prefF from
               funext fun j => argVecF_consVec_zero _ _ j]
             change vecPadF (shiftVecF (argVecF (compInFOf spCompL) ⟨0, Nat.succ_pos k⟩)
               (wMidL - (jLast.val + 1))) r = _
             rw [hShZero, vecPadF_shiftVecF]
             by_cases hr : r < wMidL
             · rw [ite_eq_left hr, Nat.zero_add]
               dsimp only [compInFOf]; rw [argVecF_packVecsF_fun]; exact vecPadF_trunc _ hxL r
             · rw [ite_eq_right hr]; exact (vecPadF_eq_falsum _ (by omega)).symm)
           (fun r => by
             dsimp only [compInFOf]; rw [argVecF_packVecsF_fun]; exact vecPadF_trunc _ hxL r)))
      (fun idx =>
        let dSame := ef_func_same_inputs (ys idx).toFunc n (spCompL.2.1 idx.succ) (spCompB.2.1 idx.succ)
        have hyL : (lenPoly (ys idx).toFunc).eval n ≤ wMidL :=
          le_eval_maxPolyFin (fun j => lenPoly (argsX j).toFunc) idx.succ n
        let hSameP : (funcSamePoly (ys idx).toFunc).eval n ≤ pSameY.eval n :=
          le_eval_maxPolyFin (fun (j : Fin k) => funcSamePoly (ys j).toFunc) idx n
        EF0.le (by
          rw [Nat.add_assoc _ (5 * coreC) 5, Nat.max_self]
          exact poly_add (poly_mul (le_refl wMidL) (poly_add (poly_add
            (poly_add_right hSameP)
            (poly_mul (Nat.max_le.2 ⟨hyL, hyL⟩) (poly_const (5 * coreC) n)))
            (poly_const (5 * coreC + 5) n))) (poly_const coreC n))
          (efAlignedVecEqCongr dSame
            (fun r => by
              rw [show argVecF edLast.bndInF idx.succ = argVecF (compInFOf spCompL) idx.succ from
                funext fun j => argVecF_consVec_succ edLast.prefF
                  (fun i => argVecF (compInFOf spCompL) i.succ) idx j]
              dsimp only [compInFOf]; rw [argVecF_packVecsF_fun]; exact vecPadF_trunc _ hyL r)
            (fun r => by
              dsimp only [compInFOf]; rw [argVecF_packVecsF_fun]; exact vecPadF_trunc _ hyL r)))
  let dBndRaw := ef_func_congr bound wMidL wMidL edLast.has_bnd spCompB.2.2.1 hBndArgs
  have hOutBndLe : (lenPoly bound).eval wMidL ≤ (lenPoly tBnd.toFunc).eval n :=
    (lenPoly bound).le_eval_comp _ n
  exact ⟨EF0.le (by
    have hRawB : (funcCongrSlope bound).eval (max wMidL wMidL) * pBndArg.eval n +
        (funcCongrBase bound).eval (max wMidL wMidL) ≤ pBndCongr.eval n := by
      rw [Nat.max_self]
      exact poly_add (poly_mul (poly_comp (le_refl wMidL)) (le_refl _)) (poly_comp (le_refl wMidL))
    have hm1 : max ((lenPoly bound).eval wMidL) ((lenPoly tBnd.toFunc).eval n) ≤ pOutB.eval n :=
      Nat.max_le.2 ⟨hOutBndLe, le_refl _⟩
    have hm2 : max ((lenPoly bound).eval wMidL) ((lenPoly bound).eval wMidL) ≤ pOutB.eval n :=
      Nat.max_le.2 ⟨hOutBndLe, hOutBndLe⟩
    rw [Nat.add_assoc _ (5 * coreC) 5]
    exact poly_add (poly_mul hm1 (poly_add (poly_add hRawB
      (poly_mul hm2 (poly_const (5 * coreC) n))) (poly_const (5 * coreC + 5) n)))
      (poly_const coreC n))
    (efAlignedVecEqCongr dBndRaw (fun _ => rfl)
      (vecPadF_eq_of_eq_pad (termOutOf hBndCondG) _ spCompB.2.2.2 hOutBndLe))⟩

private theorem efLrnStep_leBitIff {k ctx : ℕ} (isOdd : Bool)
    (base : PV1Func false k) (step0 step1 : PV1Func false (k + 2)) (bound : PV1Func false (k + 1))
    (x : PV1Term false ctx) (ys : Fin k → PV1Term false ctx) (pLsb pStFinal pBndFinal : PolyBound) :
    let stepF := if isOdd then step1 else step0
    let argsX : Fin (k + 1) → PV1Term false ctx := Fin.cases x ys
    let argsH : Fin (k + 1) → PV1Term false ctx := Fin.cases (halfTerm x) ys
    let tLrnX : PV1Term false ctx := .app (.lrn base step0 step1 bound) argsX
    let tLrnH : PV1Term false ctx := .app (.lrn base step0 step1 bound) argsH
    let tSt : PV1Term false ctx := .app stepF (Fin.cases x (Fin.cases tLrnH ys))
    let tBnd : PV1Term false ctx := .app bound argsX
    let tLeB : PV1Term false ctx := .app .leB (vec2 tSt tBnd)
    let tMin : PV1Term false ctx := minTerm tSt tBnd
    let pMidL := maxPolyFin fun i => lenPoly (argsX i).toFunc
    let pMidMin := maxPolyFin fun (i : Fin 3) => lenPoly (vec3 tLeB tSt tBnd i).toFunc
    ∃ pRawToSt pBndToLe pLeIff : PolyBound,
      ∀ {M : ℕ} (n : ℕ) {hyps : List (FregeFormula M)}
        {inF inNegL inNegMin : Fin (ctx * n) → FregeFormula M} {gL gMin : ℕ → FregeFormula M}
        (hLrnX_G : HasGates hyps (pv1FuncCircuit tLrnX.toFunc n).gates inF inNegL gL)
        (hMin_G : HasGates hyps (pv1FuncCircuit tMin.toFunc n).gates inF inNegMin gMin),
        let spCompL := pv1FuncCircuit_hasGates
          (.comp (.lrn base step0 step1 bound) (fun i => (argsX i).toFunc)) n hLrnX_G
        let wMidL := pMidL.eval n
        let spLrnL := pv1FuncCircuit_hasGates (.lrn base step0 step1 bound) wMidL spCompL.2.2.1
        let hwMidL_pos : 1 ≤ wMidL := Nat.le_trans ((lenPoly x.toFunc).eval_pos n)
          (le_eval_maxPolyFin (fun i => lenPoly (argsX i).toFunc) ⟨0, Nat.succ_pos k⟩ n)
        let jLast : Fin wMidL := ⟨wMidL - 1, by omega⟩
        let edLast := LrnStageHasGates.efData (spLrnL.2.2.2.2 jLast)
        let spMin := pv1FuncCircuit_hasGates
          (.comp .cond (fun (i : Fin 3) => (vec3 tLeB tSt tBnd i).toFunc)) n hMin_G
        let hStCondG : HasGates hyps (pv1FuncCircuit tSt.toFunc n).gates inF _ _ := spMin.2.1 ⟨1, by decide⟩
        let hBndCondG : HasGates hyps (pv1FuncCircuit tBnd.toFunc n).gates inF _ _ := spMin.2.1 ⟨2, by decide⟩
        let wMidMin := pMidMin.eval n
        let hsOutMin0 : Fin wMidMin → FregeFormula M := argVecF (compInFOf spMin) ⟨0, by decide⟩
        20 * coreC + 20 ≤ pBndToLe.eval n ∧
        (EF0 hyps (if isOdd then vecPadF edLast.prefF 0 else (vecPadF edLast.prefF 0).neg) (pLsb.eval n) →
         EF0 hyps (if isOdd then vecEqFormula edLast.st1Out (termOutOf hStCondG)
           else vecEqFormula edLast.st0Out (termOutOf hStCondG)) (pStFinal.eval n) →
         EF0 hyps (vecEqFormula edLast.bndOut (termOutOf hBndCondG)) (pBndFinal.eval n) →
         Nonempty (
           (∀ r : ℕ, EF0 hyps (fregeIff (vecPadF edLast.rawOut r) (vecPadF (termOutOf hStCondG) r))
             (pRawToSt.eval n)) ×'
           (∀ r : ℕ, EF0 hyps (fregeIff (vecPadF edLast.bndOut r) (vecPadF (termOutOf hBndCondG) r))
             (pBndToLe.eval n)) ×'
           EF0 hyps (fregeIff edLast.leBit (vecDisjF hsOutMin0 wMidMin)) (pLeIff.eval n))) := by
  intro stepF argsX argsH tLrnX tLrnH tSt tBnd tLeB tMin pMidL pMidMin
  let pMidLe := maxPolyFin fun (i : Fin 2) => lenPoly (vec2 tSt tBnd i).toFunc
  let pW := pMidL.max (pMidLe.max pMidMin)
  let pSameSt := funcSamePoly tSt.toFunc
  let pSameB := funcSamePoly tBnd.toFunc
  let pOutSt := lenPoly tSt.toFunc
  let pOutB := lenPoly tBnd.toFunc
  let pOutLrn := ((lenPoly base).max (lenPoly bound)).comp pW
  let pStW := (PolyBound.id.max ((lenPoly base).max (lenPoly bound))).comp pW
  let pStRaw := ((lenPoly step0).comp pStW).max ((lenPoly step1).comp pStW)
  let pOutAll := ((pOutSt.max pOutB).max (pOutLrn.max pStRaw)).max pW
  let pRawSt := pLsb.add (PolyBound.const (55 * coreC + 5))
  let pRawToSt := ((pRawSt.add (pStFinal.add (pOutAll.mul (PolyBound.const (5 * coreC)))
    |>.add (PolyBound.const (coreC + 5)))).add
    (pSameSt.add (pOutAll.mul (PolyBound.const (5 * coreC)))
    |>.add (PolyBound.const (coreC + 5)))).add (PolyBound.const (20 * coreC + 20))
  let pBndToLe := ((pBndFinal.add (pOutAll.mul (PolyBound.const (5 * coreC)))
    |>.add (PolyBound.const (coreC + 5))).add
    (pSameB.add (pOutAll.mul (PolyBound.const (5 * coreC)))
    |>.add (PolyBound.const (coreC + 5)))).add (PolyBound.const (20 * coreC + 20))
  let pLeIff := ((((pOutAll.add (PolyBound.const 1)).mul (PolyBound.const (200 * coreC))).add
    (((PolyBound.const 4).mul pOutAll |>.add (PolyBound.const 1)).mul
      ((((PolyBound.const 3).mul pRawToSt).add ((PolyBound.const 3).mul pBndToLe)).add
        (PolyBound.const (280 * coreC + 60))))).add
    (((pW.add (PolyBound.const 1)).mul (PolyBound.const (200 * coreC))).add
      ((pW.add (PolyBound.const 1)).mul (PolyBound.const (96 * coreC + 15))))).add
    (PolyBound.const (80 * coreC + 80))
  refine ⟨pRawToSt, pBndToLe, pLeIff, fun {M} n {hyps inF inNegL inNegMin gL gMin} hLrnX_G hMin_G => ?_⟩
  intro spCompL wMidL spLrnL hwMidL_pos jLast edLast spMin hStCondG hBndCondG wMidMin hsOutMin0
  refine ⟨Nat.le_trans (poly_const (20 * coreC + 20) n) (PolyBound.le_eval_add_right _ _ n),
    fun dLsb dStCongr dBndFinal => ?_⟩
  have hwMidLP : wMidL ≤ pW.eval n := PolyBound.le_eval_max_left pMidL (pMidLe.max pMidMin) n
  have hwMidMinP : wMidMin ≤ pW.eval n :=
    Nat.le_trans (PolyBound.le_eval_max_right pMidLe pMidMin n) (PolyBound.le_eval_max_right _ _ n)
  let spCompLe := pv1FuncCircuit_hasGates
    (.comp .leB (fun (i : Fin 2) => (vec2 tSt tBnd i).toFunc)) n (spMin.2.1 ⟨0, by decide⟩)
  let wMidLe := pMidLe.eval n
  have hwMidLeP : wMidLe ≤ pW.eval n :=
    Nat.le_trans (PolyBound.le_eval_max_left pMidLe pMidMin n) (PolyBound.le_eval_max_right _ _ n)
  let spLeB := pv1FuncCircuit_hasGates .leB wMidLe spCompLe.2.2.1
  let dStLeSame := ef_func_same_inputs tSt.toFunc n hStCondG (spCompLe.2.1 ⟨0, by decide⟩)
  let dBndLeSame := ef_func_same_inputs tBnd.toFunc n hBndCondG (spCompLe.2.1 ⟨1, by decide⟩)
  let WstL := (PolyBound.id.max ((lenPoly base).max (lenPoly bound))).eval wMidL
  have hWstLP : WstL ≤ pStW.eval n := poly_comp hwMidLP
  let Wraw := max ((lenPoly step0).eval WstL) ((lenPoly step1).eval WstL)
  have hWrawP : Wraw ≤ pOutAll.eval n :=
    Nat.le_trans (Nat.le_trans (poly_max (poly_comp hWstLP) (poly_comp hWstLP))
      (PolyBound.le_eval_max_right pOutLrn pStRaw n))
      (Nat.le_trans (PolyBound.le_eval_max_right (pOutSt.max pOutB) _ n) (PolyBound.le_eval_max_left _ pW n))
  have hOutStP' : (lenPoly tSt.toFunc).eval n ≤ pOutAll.eval n :=
    Nat.le_trans (Nat.le_trans (PolyBound.le_eval_max_left pOutSt pOutB n)
      (PolyBound.le_eval_max_left _ (pOutLrn.max pStRaw) n)) (PolyBound.le_eval_max_left _ pW n)
  have hOutBndLe : (lenPoly bound).eval wMidL ≤ (lenPoly tBnd.toFunc).eval n := (lenPoly bound).le_eval_comp _ n
  have hOutBndP : (lenPoly tBnd.toFunc).eval n ≤ pOutAll.eval n :=
    Nat.le_trans (Nat.le_trans (PolyBound.le_eval_max_right pOutSt pOutB n)
      (PolyBound.le_eval_max_left _ (pOutLrn.max pStRaw) n)) (PolyBound.le_eval_max_left _ pW n)
  have hRawStP : pLsb.eval n + 55 * coreC + 5 ≤ pRawSt.eval n := by
    have hA := PolyBound.le_eval_add pLsb (PolyBound.const (55 * coreC + 5)) n
    rw [PolyBound.eval_const] at hA; exact Nat.le_trans (by omega) hA
  let hRawBit : ∀ r : ℕ, EF0 hyps (fregeIff (vecPadF edLast.rawOut r)
      (if isOdd then vecPadF edLast.st1Out r else vecPadF edLast.st0Out r)) (pRawSt.eval n) := fun r => by
    by_cases hr : r < Wraw
    · cases isOdd with
      | false =>
          exact EF0.le hRawStP (EF0.retype _
            (edLast.raw_eq_st0_of_lsbFalse (EF0.retype _ dLsb (ite_eq_right Bool.false_ne_true)) ⟨r, hr⟩)
            (congrArg₂ fregeIff (by rw [vecPadF, dite_eq_left hr]) (ite_eq_right Bool.false_ne_true).symm))
      | true =>
          exact EF0.le hRawStP (EF0.retype _
            (edLast.raw_eq_st1_of_lsbTrue (EF0.retype _ dLsb (ite_eq_left (rfl : true = true))) ⟨r, hr⟩)
            (congrArg₂ fregeIff (by rw [vecPadF, dite_eq_left hr]) (ite_eq_left (rfl : true = true)).symm))
    · have hge : Wraw ≤ r := Nat.le_of_not_lt hr
      have hge0 : (lenPoly step0).eval WstL ≤ r := by dsimp only [Wraw] at hge; omega
      have hge1 : (lenPoly step1).eval WstL ≤ r := by dsimp only [Wraw] at hge; omega
      refine EF0.le (Nat.le_trans (by generalize coreC = C; omega) hRawStP)
        (EF0.retype _ (EF0.iffRefl hyps FregeFormula.falsum) ?_)
      rw [vecPadF_eq_falsum _ hge]
      cases isOdd with
      | false => exact congrArg (fregeIff FregeFormula.falsum) (vecPadF_eq_falsum _ hge0).symm
      | true => exact congrArg (fregeIff FregeFormula.falsum) (vecPadF_eq_falsum _ hge1).symm
  have hStW : max (if isOdd then (lenPoly step1).eval WstL else (lenPoly step0).eval WstL)
      ((lenPoly tSt.toFunc).eval n) ≤ pOutAll.eval n := by
    cases isOdd <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
      exact Nat.max_le.2 ⟨Nat.le_trans (by dsimp only [Wraw]; omega) hWrawP, hOutStP'⟩
  have h2StP : pStFinal.eval n +
      max (if isOdd then (lenPoly step1).eval WstL else (lenPoly step0).eval WstL)
        ((lenPoly tSt.toFunc).eval n) * (5 * coreC) + coreC + 5 ≤
      ((pStFinal.add (pOutAll.mul (PolyBound.const (5 * coreC)))).add
        (PolyBound.const (coreC + 5))).eval n := by
    rw [Nat.add_assoc _ coreC 5]
    exact poly_add (poly_add (le_refl _) (poly_mul hStW (poly_const (5 * coreC) n))) (poly_const (coreC + 5) n)
  let hStBit : ∀ r : ℕ, EF0 hyps (fregeIff
      (if isOdd then vecPadF edLast.st1Out r else vecPadF edLast.st0Out r)
      (vecPadF (termOutOf hStCondG) r))
      (pStFinal.eval n +
        max (if isOdd then (lenPoly step1).eval WstL else (lenPoly step0).eval WstL)
          ((lenPoly tSt.toFunc).eval n) * (5 * coreC) + coreC + 5) := fun r => by
    cases isOdd with
    | false =>
        exact EF0.retype _ (EF0.vecEqFormula_to_padEq
          (EF0.retype _ dStCongr (ite_eq_right Bool.false_ne_true)) r)
          (congrArg (fun z => fregeIff z _) (ite_eq_right Bool.false_ne_true).symm)
    | true =>
        exact EF0.retype _ (EF0.vecEqFormula_to_padEq
          (EF0.retype _ dStCongr (ite_eq_left (rfl : true = true))) r)
          (congrArg (fun z => fregeIff z _) (ite_eq_left (rfl : true = true)).symm)
  let hRawToStCond : ∀ r : ℕ, EF0 hyps
      (fregeIff (vecPadF edLast.rawOut r) (vecPadF (termOutOf hStCondG) r)) (pRawToSt.eval n) := fun r =>
    EF0.le (Nat.le_trans (by omega) (poly_add (poly_add_left
      (q := (pSameSt.add (pOutAll.mul (PolyBound.const (5 * coreC)))).add (PolyBound.const (coreC + 5)))
      (poly_add (le_refl (pRawSt.eval n)) h2StP)) (poly_const (20 * coreC + 20) n)))
      (EF0.iffTrans (hRawBit r) (hStBit r))
  let hRawToStLe : ∀ r : ℕ, EF0 hyps
      (fregeIff (vecPadF edLast.rawOut r)
        (vecPadF (argVecF (compInFOf spCompLe) ⟨0, by decide⟩) r)) (pRawToSt.eval n) := fun r => by
    have hStLeW : (lenPoly tSt.toFunc).eval n ≤ wMidLe :=
      le_eval_maxPolyFin (fun (j : Fin 2) => lenPoly (vec2 tSt tBnd j).toFunc) ⟨0, by decide⟩ n
    have hCP : pSameSt.eval n + max ((lenPoly tSt.toFunc).eval n) ((lenPoly tSt.toFunc).eval n) *
          (5 * coreC) + coreC + 5 ≤
        ((pSameSt.add (pOutAll.mul (PolyBound.const (5 * coreC)))).add (PolyBound.const (coreC + 5))).eval n := by
      rw [Nat.max_self, Nat.add_assoc _ coreC 5]
      exact poly_add (poly_add (le_refl _) (poly_mul hOutStP' (poly_const (5 * coreC) n)))
        (poly_const (coreC + 5) n)
    refine EF0.le (by
      dsimp only [pSameSt] at hCP
      exact Nat.le_trans (by omega) (poly_add (poly_add (poly_add (le_refl (pRawSt.eval n)) h2StP) hCP)
        (poly_const (20 * coreC + 20) n)))
      (EF0.retype _ (EF0.iffTrans (EF0.iffTrans (hRawBit r) (hStBit r))
        (EF0.vecEqFormula_to_padEq dStLeSame r)) (congrArg (fregeIff _) (by
        dsimp only [vec2, compInFOf, termOutOf, termOutF]
        rw [argVecF_packVecsF_fun]; exact (vecPadF_trunc _ hStLeW r).symm)))
  have h2BndP : pBndFinal.eval n +
      max ((lenPoly bound).eval wMidL) ((lenPoly tBnd.toFunc).eval n) * (5 * coreC) + coreC + 5 ≤
      ((pBndFinal.add (pOutAll.mul (PolyBound.const (5 * coreC)))).add (PolyBound.const (coreC + 5))).eval n := by
    have hB1 : max ((lenPoly bound).eval wMidL) ((lenPoly tBnd.toFunc).eval n) ≤ pOutAll.eval n :=
      Nat.max_le.2 ⟨Nat.le_trans hOutBndLe hOutBndP, hOutBndP⟩
    rw [Nat.add_assoc _ coreC 5]
    exact poly_add (poly_add (le_refl _) (poly_mul hB1 (poly_const (5 * coreC) n))) (poly_const (coreC + 5) n)
  let hBndToCond : ∀ r : ℕ, EF0 hyps
      (fregeIff (vecPadF edLast.bndOut r) (vecPadF (termOutOf hBndCondG) r)) (pBndToLe.eval n) := fun r =>
    EF0.le (poly_add_left (poly_add_left h2BndP)) (EF0.vecEqFormula_to_padEq dBndFinal r)
  let hBndToLe : ∀ r : ℕ, EF0 hyps
      (fregeIff (vecPadF edLast.bndOut r)
        (vecPadF (argVecF (compInFOf spCompLe) ⟨1, by decide⟩) r)) (pBndToLe.eval n) := fun r => by
    have hBndLeW : (lenPoly tBnd.toFunc).eval n ≤ wMidLe :=
      le_eval_maxPolyFin (fun (j : Fin 2) => lenPoly (vec2 tSt tBnd j).toFunc) ⟨1, by decide⟩ n
    refine EF0.le (by
      have hCP : pSameB.eval n + max ((lenPoly tBnd.toFunc).eval n) ((lenPoly tBnd.toFunc).eval n) *
            (5 * coreC) + coreC + 5 ≤
          ((pSameB.add (pOutAll.mul (PolyBound.const (5 * coreC)))).add (PolyBound.const (coreC + 5))).eval n := by
        rw [Nat.max_self, Nat.add_assoc _ coreC 5]
        exact poly_add (poly_add (le_refl _) (poly_mul hOutBndP (poly_const (5 * coreC) n))) (poly_const (coreC + 5) n)
      dsimp only [pSameB] at hCP
      exact Nat.le_trans (by omega) (poly_add (poly_add h2BndP hCP) (poly_const (20 * coreC + 20) n)))
      (EF0.retype _ (EF0.iffTrans (EF0.vecEqFormula_to_padEq dBndFinal r)
        (EF0.vecEqFormula_to_padEq dBndLeSame r)) (congrArg (fregeIff _) (by
        dsimp only [vec2, compInFOf, termOutOf, termOutF]
        rw [argVecF_packVecsF_fun]; exact (vecPadF_trunc _ hBndLeW r).symm)))
  have hwMidMin_pos : 0 < wMidMin :=
    Nat.lt_of_lt_of_le ((lenPoly tLeB.toFunc).eval_pos n)
      (le_eval_maxPolyFin (fun (i : Fin 3) => lenPoly (vec3 tLeB tSt tBnd i).toFunc) ⟨0, by decide⟩ n)
  have hLeBOut : (lenPoly (.leB : PV1Func false 2)).eval wMidLe ≤ (lenPoly tLeB.toFunc).eval n :=
    (lenPoly (.leB : PV1Func false 2)).le_eval_comp _ n
  have hLeBLen : (lenPoly (.leB : PV1Func false 2)).eval wMidLe = 2 := by
    simp only [lenPoly, PolyBound.eval_const]
  have hMin0_hi : ∀ r : ℕ, 1 ≤ r → vecPadF hsOutMin0 r = FregeFormula.falsum := fun r hr => by
    have hleM : (lenPoly (vec3 tLeB tSt tBnd ⟨0, by decide⟩).toFunc).eval n ≤ wMidMin :=
      le_eval_maxPolyFin (fun (i : Fin 3) => lenPoly (vec3 tLeB tSt tBnd i).toFunc) ⟨0, by decide⟩ n
    have hOutEq : ∀ j : ℕ, vecPadF (outVecF (pv1FuncCircuit (vec3 tLeB tSt tBnd ⟨0, by decide⟩).toFunc n) inF
        (fun v => gMin (spMin.1.offH ⟨0, by decide⟩ + v.val))
        (fun idx => gMin (spMin.1.offH ⟨0, by decide⟩ + ctx * n + idx))) j = vecPadF
        (outVecF (pv1FuncCircuit (.comp .leB (fun i => (vec2 tSt tBnd i).toFunc)) n) inF
          (fun v => gMin (spMin.1.offH ⟨0, by decide⟩ + v.val))
          (fun idx => gMin (spMin.1.offH ⟨0, by decide⟩ + ctx * n + idx))) j := fun _ => rfl
    dsimp only [hsOutMin0, compInFOf]; rw [argVecF_packVecsF_fun, vecPadF_trunc _ hleM r]
    rw [hOutEq r, vecPadF_eq_of_eq_pad _ _ spCompLe.2.2.2 hLeBOut r]
    by_cases hr1 : r = 1
    · subst hr1; rw [vecPadF,
        dite_eq_left (by rw [hLeBLen]; omega : 1 < (lenPoly (.leB : PV1Func false 2)).eval wMidLe)]
      exact spLeB.2
    · exact vecPadF_eq_falsum _ (by rw [hLeBLen]; omega)
  have hMin0_bit0 : hsOutMin0 ⟨0, hwMidMin_pos⟩ = outVecF (pv1FuncCircuit .leB wMidLe) (compInFOf spCompLe)
      (fun v => gMin (spMin.1.offH ⟨0, by decide⟩ + ctx * n + (spCompLe.1.offG + v.val)))
      (fun idx => gMin (spMin.1.offH ⟨0, by decide⟩ + ctx * n + (spCompLe.1.offG + 2 * wMidLe + idx)))
      ⟨0, by rw [hLeBLen]; omega⟩ := by
    dsimp only [hsOutMin0, compInFOf]; rw [argVecF_packVecsF]
    have h0a : (⟨0, hwMidMin_pos⟩ : Fin wMidMin).val <
        (lenPoly (vec3 tLeB tSt tBnd ⟨0, by decide⟩).toFunc).eval n := (lenPoly tLeB.toFunc).eval_pos n
    rw [vecPadF, dite_eq_left h0a]
    refine Eq.trans (spCompLe.2.2.2 ⟨0, h0a⟩) ?_
    rw [vecPadF, dite_eq_left (by rw [hLeBLen]; omega : 0 < (lenPoly (.leB : PV1Func false 2)).eval wMidLe)]
  let dLeCongr := EF0.vecLeF_congr_wide (fun r _ => hRawToStLe r) (fun r _ => hBndToLe r)
  let dLeBitIff : EF0 hyps (fregeIff edLast.leBit (vecDisjF hsOutMin0 wMidMin)) (pLeIff.eval n) :=
    let d1 := EF0.iffTrans edLast.le_iff dLeCongr
    let d2 := EF0.iffSymm (EF0.retype _ spLeB.1
      (congrArg₂ fregeIff hMin0_bit0.symm (congrArg (vecLeF _ _) (Nat.max_self wMidLe).symm)))
    let d3 := EF0.iffSymm (efVecDisjF_of_bit0 hsOutMin0 hwMidMin_pos hMin0_hi)
    EF0.le (by
      have hm1 : max Wraw ((lenPoly bound).eval wMidL) ≤ pOutAll.eval n :=
        Nat.max_le.2 ⟨hWrawP, Nat.le_trans hOutBndLe hOutBndP⟩
      have hsum : Wraw + (lenPoly bound).eval wMidL + wMidLe + wMidLe + 1 ≤
          (((PolyBound.const 4).mul pOutAll).add (PolyBound.const 1)).eval n := by
        have h4 : Wraw + (lenPoly bound).eval wMidL + wMidLe + wMidLe ≤ 4 * pOutAll.eval n := by
          have := Nat.le_trans hOutBndLe hOutBndP
          have hWleP : wMidLe ≤ pOutAll.eval n :=
            Nat.le_trans hwMidLeP (PolyBound.le_eval_max_right _ pW n)
          omega
        exact poly_add (Nat.le_trans h4 (poly_mul (poly_const 4 n) (le_refl _))) (poly_const 1 n)
      have hA := poly_mul (poly_add hm1 (poly_const 1 n)) (poly_const (200 * coreC) n)
      have hB : (Wraw + (lenPoly bound).eval wMidL + wMidLe + wMidLe + 1) *
          (3 * pRawToSt.eval n + 3 * pBndToLe.eval n + 280 * coreC + 60) ≤
          (((PolyBound.const 4).mul pOutAll |>.add (PolyBound.const 1)).mul
            ((((PolyBound.const 3).mul pRawToSt).add ((PolyBound.const 3).mul pBndToLe)).add
              (PolyBound.const (280 * coreC + 60)))).eval n := by
        rw [Nat.add_assoc _ (280 * coreC) 60]
        exact poly_mul hsum (poly_add (poly_add (poly_mul (poly_const 3 n) (le_refl _))
          (poly_mul (poly_const 3 n) (le_refl _))) (poly_const (280 * coreC + 60) n))
      have hC := poly_mul (poly_add hwMidLeP (poly_const 1 n)) (poly_const (200 * coreC) n)
      have hD := poly_mul (poly_add hwMidMinP (poly_const 1 n)) (poly_const (96 * coreC + 15) n)
      dsimp only [Wraw, WstL, wMidLe, pMidLe] at hA hB
      exact Nat.le_trans (by omega)
        (poly_add (poly_add (poly_add hA hB) (poly_add hC hD)) (poly_const (80 * coreC + 80) n)))
      (EF0.iffTrans (EF0.iffTrans d1 d2) d3)
  exact ⟨⟨hRawToStCond, hBndToCond, dLeBitIff⟩⟩

private theorem efLrnStep_minBitIff {ctx M : ℕ} (n : ℕ) {hyps : List (FregeFormula M)}
    {inF inNegMin : Fin (ctx * n) → FregeFormula M} {gMin : ℕ → FregeFormula M}
    (tSt tBnd : PV1Term false ctx)
    (hMin_G : HasGates hyps (pv1FuncCircuit (minTerm tSt tBnd).toFunc n).gates inF inNegMin gMin) :
    let tLeB : PV1Term false ctx := .app .leB (vec2 tSt tBnd)
    let pMidMin := maxPolyFin fun (i : Fin 3) => lenPoly (vec3 tLeB tSt tBnd i).toFunc
    let wMidMin := pMidMin.eval n
    let spMin := pv1FuncCircuit_hasGates
      (.comp .cond (fun (i : Fin 3) => (vec3 tLeB tSt tBnd i).toFunc)) n hMin_G
    let hsOutMin0 : Fin wMidMin → FregeFormula M := argVecF (compInFOf spMin) ⟨0, by decide⟩
    let hStCondG : HasGates hyps (pv1FuncCircuit tSt.toFunc n).gates inF _ _ := spMin.2.1 ⟨1, by decide⟩
    let hBndCondG : HasGates hyps (pv1FuncCircuit tBnd.toFunc n).gates inF _ _ := spMin.2.1 ⟨2, by decide⟩
    Nonempty (∀ r : ℕ, EF0 hyps
      (fregeIff (vecPadF (termOutOf hMin_G) r)
        (muxF (vecDisjF hsOutMin0 wMidMin) (vecPadF (termOutOf hStCondG) r) (vecPadF (termOutOf hBndCondG) r)))
      ((wMidMin + 6) * (75 * coreC) + 14 * coreC + 10)) := by
  intro tLeB pMidMin wMidMin spMin hsOutMin0 hStCondG hBndCondG
  let spCond := pv1FuncCircuit_hasGates .cond wMidMin spMin.2.2.1
  have hOutR_le : (lenPoly (.cond : PV1Func false 3)).eval wMidMin ≤ (lenPoly (minTerm tSt tBnd).toFunc).eval n :=
    (lenPoly (.cond : PV1Func false 3)).le_eval_comp _ n
  have hCondLen : (lenPoly (.cond : PV1Func false 3)).eval wMidMin = wMidMin + 1 := by
    simp only [lenPoly, PolyBound.eval_id]
  have hStMinW : (lenPoly tSt.toFunc).eval n ≤ wMidMin :=
    le_eval_maxPolyFin (fun (i : Fin 3) => lenPoly (vec3 tLeB tSt tBnd i).toFunc) ⟨1, by decide⟩ n
  have hBndMinW : (lenPoly tBnd.toFunc).eval n ≤ wMidMin :=
    le_eval_maxPolyFin (fun (i : Fin 3) => lenPoly (vec3 tLeB tSt tBnd i).toFunc) ⟨2, by decide⟩ n
  refine ⟨fun r => ?_⟩
  have hOuter := vecPadF_eq_of_eq_pad (termOutOf hMin_G) _ spMin.2.2.2 hOutR_le r
  by_cases hr : r < wMidMin
  · have hrC : r < (lenPoly (.cond : PV1Func false 3)).eval wMidMin := by rw [hCondLen]; omega
    refine EF0.le (by omega) (EF0.retype _ (spCond ⟨r, hrC⟩) ?_)
    refine congrArg₂ fregeIff (by rw [hOuter]; dsimp only [vecPadF]; rw [dite_eq_left hrC]) ?_
    rw [dite_eq_left hr]; congr 1
    · rw [argVecF_packVecsF]; rfl
    · rw [argVecF_packVecsF]; rfl
  · have hge : wMidMin ≤ r := Nat.le_of_not_lt hr
    have hgeSt : (lenPoly tSt.toFunc).eval n ≤ r := Nat.le_trans hStMinW hge
    have hgeBnd : (lenPoly tBnd.toFunc).eval n ≤ r := Nat.le_trans hBndMinW hge
    let hSame := EF0.iffSymm (efMuxSame hyps (vecDisjF hsOutMin0 wMidMin) FregeFormula.falsum)
    have hMuxEq : muxF (vecDisjF hsOutMin0 wMidMin) FregeFormula.falsum FregeFormula.falsum =
        muxF (vecDisjF hsOutMin0 wMidMin) (vecPadF (termOutOf hStCondG) r) (vecPadF (termOutOf hBndCondG) r) := by
      rw [vecPadF_eq_falsum (termOutOf hStCondG) hgeSt, vecPadF_eq_falsum (termOutOf hBndCondG) hgeBnd]
    by_cases hrC : r < (lenPoly (.cond : PV1Func false 3)).eval wMidMin
    · let dBot : EF0 hyps (fregeIff (vecPadF (termOutOf hMin_G) r) FregeFormula.falsum)
          ((wMidMin + 6) * (75 * coreC)) :=
        EF0.retype _ (spCond ⟨r, hrC⟩) (congrArg₂ fregeIff
          (by rw [hOuter]; dsimp only [vecPadF]; rw [dite_eq_left hrC]) (dite_eq_right hr))
      exact EF0.le (by omega) (EF0.retype _ (EF0.iffTrans dBot hSame) (congrArg (fregeIff _) hMuxEq))
    · exact EF0.le (by omega) (EF0.retype _ hSame (congrArg₂ fregeIff
        (hOuter.trans (vecPadF_eq_falsum _ (Nat.le_of_not_lt hrC))).symm hMuxEq))

private theorem bitHi_bnd_pos {Wraw Wbnd WoutL B_out B_bnd B_le B_ed B_raw : ℕ}
    (hWraw : Wraw ≤ B_out) (hWbnd : Wbnd ≤ B_out) (hBnd_ge : coreC ≤ B_bnd) :
    ((B_le + coreC + 1 + (B_ed + coreC + 1) + 2 * coreC + 2) +
        ((max Wraw Wbnd - WoutL) * (coreC + 8 * coreC + 8) + 5) + 2 * coreC + 2) +
      (B_raw + coreC + 1 + coreC + 1) + 2 * coreC + 2 ≤
      B_le + B_ed + (B_out * (B_bnd + 8 * coreC + 8) + 5) + B_raw + 20 * coreC + 25 := by
  have hKm : (max Wraw Wbnd - WoutL) * (coreC + 8 * coreC + 8) ≤ B_out * (B_bnd + 8 * coreC + 8) :=
    Nat.mul_le_mul (Nat.le_trans (Nat.sub_le _ _) (Nat.max_le.2 ⟨hWraw, hWbnd⟩)) (by omega)
  omega

private theorem bitHi_bnd_neg {B_raw B_le B_ed B_out B_bnd : ℕ} :
    B_raw + coreC + 1 + coreC + 1 + 1 + 1 ≤
      B_le + B_ed + (B_out * (B_bnd + 8 * coreC + 8) + 5) + B_raw + 20 * coreC + 25 := by
  omega

private theorem bitHi_bnd_tot {B_min B_le B_ed B_out B_raw B_bnd : ℕ} :
    ((B_bnd + coreC + 1 + coreC + 1 + ((B_le + B_ed + (B_out * (B_bnd + 8 * coreC + 8) + 5) +
      B_raw + 20 * coreC + 25) + (B_min + 6 * coreC + 1) + 1) + 1) + coreC + 1 + coreC + 1) ≤
      B_min + B_le + B_ed + (B_out * (B_bnd + 8 * coreC + 8) + 5) + B_raw + B_bnd + 40 * coreC + 40 := by
  omega

private def efLrnStep_bitHi {M Wraw Wbnd : ℕ} {hyps : List (FregeFormula M)} (WoutL r : ℕ)
    (rawOut : Fin Wraw → FregeFormula M) (bndOut : Fin Wbnd → FregeFormula M)
    (leBit selF stF bndF outL outR : FregeFormula M)
    {B_min B_le B_ed B_out B_raw B_bnd : ℕ}
    (hWraw : Wraw ≤ B_out) (hWbnd : Wbnd ≤ B_out) (hWbnd_le : Wbnd ≤ WoutL) (hge : WoutL ≤ r)
    (hBnd_ge : coreC ≤ B_bnd) (hLBot : outL = FregeFormula.falsum)
    (hZeroBnd : ∀ j : ℕ, WoutL ≤ j → EF0 hyps (fregeIff (vecPadF bndOut j) FregeFormula.falsum) coreC)
    (hRawToSt : EF0 hyps (fregeIff (vecPadF rawOut r) stF) B_raw)
    (hBndToCond : EF0 hyps (fregeIff (vecPadF bndOut r) bndF) B_bnd)
    (dLeBitIff : EF0 hyps (fregeIff leBit selF) B_le)
    (ed_le_iff : EF0 hyps (fregeIff leBit (vecLeF rawOut bndOut (max Wraw Wbnd))) B_ed)
    (hMinBit : EF0 hyps (fregeIff outR (muxF selF stF bndF)) B_min) :
    EF0 hyps (fregeIff outL outR)
      (B_min + B_le + B_ed + (B_out * (B_bnd + 8 * coreC + 8) + 5) + B_raw + B_bnd + 40 * coreC + 40) :=
  let hbndBot : EF0 hyps bndF.neg (B_bnd + coreC + 1 + coreC + 1) := EF0.iffBotE (EF0.iffSymm
    (EF0.retype _ hBndToCond (by rw [vecPadF_eq_falsum bndOut (Nat.le_trans hWbnd_le hge)])))
  let hRawImp : EF0 hyps (selF.imp stF.neg)
      (B_le + B_ed + (B_out * (B_bnd + 8 * coreC + 8) + 5) + B_raw + 20 * coreC + 25) :=
    if hleK : WoutL ≤ max Wraw Wbnd ∧ r < max Wraw Wbnd then
      let hup := (efVecLeZeroAbove' rawOut bndOut WoutL hZeroBnd (max Wraw Wbnd) hleK.1).2 r hge hleK.2
      let hle1 := EF0.impTrans (EF0.andElimR dLeBitIff) (EF0.andElimL ed_le_iff)
      let hraw1 := EF0.impTrans hle1 hup
      let hstNeg := EF0.impTrans hraw1 (EF0.impContra (EF0.andElimR hRawToSt))
      EF0.le (bitHi_bnd_pos hWraw hWbnd hBnd_ge) hstNeg
    else
      have hrRaw : Wraw ≤ r := by
        by_cases hlt : r < max Wraw Wbnd
        · have : ¬ WoutL ≤ max Wraw Wbnd := fun ha => hleK ⟨ha, hlt⟩; omega
        · omega
      let hstBot := EF0.iffBotE (EF0.iffSymm (EF0.retype _ hRawToSt
        (by rw [vecPadF_eq_falsum rawOut hrRaw])))
      let dAx := EF0.mp hstBot (EF0.axK hyps stF.neg selF)
      EF0.le bitHi_bnd_neg dAx
  let σM : Fin 4 → FregeFormula M :=
    Fin.cases outR (Fin.cases selF (Fin.cases stF (Fin.cases bndF Fin.elim0)))
  let hminTgt : FregeFormula M :=
    (fregeIff outR (muxF selF stF bndF)).imp ((selF.imp stF.neg).imp (bndF.neg.imp outR.neg))
  let dMinNeg := EF0.mp hbndBot (EF0.mp hRawImp (EF0.mp hMinBit
    (EF0.inst hyps hminTgt schMuxBotZero' σM rfl)))
  let dAll := EF0.retype (fregeIff outL outR) (EF0.iffSymm (EF0.iffBotI dMinNeg)) (by rw [hLBot])
  EF0.le bitHi_bnd_tot dAll

private theorem efLrnStep_finishMin {k ctx : ℕ} (isOdd : Bool)
    (base : PV1Func false k) (step0 step1 : PV1Func false (k + 2)) (bound : PV1Func false (k + 1))
    (x : PV1Term false ctx) (ys : Fin k → PV1Term false ctx)
    (pNzPref pLsb pStFinal pBndFinal : PolyBound) :
    let stepF := if isOdd then step1 else step0
    let argsX : Fin (k + 1) → PV1Term false ctx := Fin.cases x ys
    let argsH : Fin (k + 1) → PV1Term false ctx := Fin.cases (halfTerm x) ys
    let tLrnX : PV1Term false ctx := .app (.lrn base step0 step1 bound) argsX
    let tLrnH : PV1Term false ctx := .app (.lrn base step0 step1 bound) argsH
    let tSt : PV1Term false ctx := .app stepF (Fin.cases x (Fin.cases tLrnH ys))
    let tBnd : PV1Term false ctx := .app bound argsX
    let tLeB : PV1Term false ctx := .app .leB (vec2 tSt tBnd)
    let tMin : PV1Term false ctx := minTerm tSt tBnd
    let pMidL := maxPolyFin fun i => lenPoly (argsX i).toFunc
    ∃ P : PolyBound, ∀ {M : ℕ} (n : ℕ) {hyps : List (FregeFormula M)}
      {inF inNegL inNegMin : Fin (ctx * n) → FregeFormula M} {gL gMin : ℕ → FregeFormula M}
      (hLrnX_G : HasGates hyps (pv1FuncCircuit tLrnX.toFunc n).gates inF inNegL gL)
      (hMin_G : HasGates hyps (pv1FuncCircuit tMin.toFunc n).gates inF inNegMin gMin),
      let spCompL := pv1FuncCircuit_hasGates
        (.comp (.lrn base step0 step1 bound) (fun i => (argsX i).toFunc)) n hLrnX_G
      let wMidL := pMidL.eval n
      let spLrnL := pv1FuncCircuit_hasGates (.lrn base step0 step1 bound) wMidL spCompL.2.2.1
      let hwMidL_pos : 1 ≤ wMidL := Nat.le_trans ((lenPoly x.toFunc).eval_pos n)
        (le_eval_maxPolyFin (fun i => lenPoly (argsX i).toFunc) ⟨0, Nat.succ_pos k⟩ n)
      let jLast : Fin wMidL := ⟨wMidL - 1, by omega⟩
      let edLast := LrnStageHasGates.efData (spLrnL.2.2.2.2 jLast)
      let spMin := pv1FuncCircuit_hasGates
        (.comp .cond (fun (i : Fin 3) => (vec3 tLeB tSt tBnd i).toFunc)) n hMin_G
      EF0 hyps (vecDisjF edLast.prefF wMidL) (pNzPref.eval n) →
      EF0 hyps (if isOdd then vecPadF edLast.prefF 0 else (vecPadF edLast.prefF 0).neg) (pLsb.eval n) →
      EF0 hyps (if isOdd then vecEqFormula edLast.st1Out (termOutOf (spMin.2.1 ⟨1, by decide⟩))
        else vecEqFormula edLast.st0Out (termOutOf (spMin.2.1 ⟨1, by decide⟩))) (pStFinal.eval n) →
      EF0 hyps (vecEqFormula edLast.bndOut
        (termOutOf (spMin.2.1 ⟨2, by decide⟩))) (pBndFinal.eval n) →
      Nonempty (EF0 hyps (vecEqFormula (termOutOf hLrnX_G) (termOutOf hMin_G)) (P.eval n)) := by
  intro stepF argsX argsH tLrnX tLrnH tSt tBnd tLeB tMin pMidL
  let pMidLe := maxPolyFin fun (i : Fin 2) => lenPoly (vec2 tSt tBnd i).toFunc
  let pMidMin := maxPolyFin fun (i : Fin 3) => lenPoly (vec3 tLeB tSt tBnd i).toFunc
  let pW := pMidL.max (pMidLe.max pMidMin)
  let pOutL := lenPoly tLrnX.toFunc
  let pOutR := lenPoly tMin.toFunc
  let pOutSt := lenPoly tSt.toFunc
  let pOutB := lenPoly tBnd.toFunc
  let pOutLrn := ((lenPoly base).max (lenPoly bound)).comp pW
  let pStW := (PolyBound.id.max ((lenPoly base).max (lenPoly bound))).comp pW
  let pStRaw := ((lenPoly step0).comp pStW).max ((lenPoly step1).comp pStW)
  let pOutAll := (((pOutL.max pOutR).max (pOutSt.max pOutB)).max (pOutLrn.max pStRaw)).max pW
  let pCurMin := (pNzPref.add ((pW.add (PolyBound.const 1)).mul (PolyBound.const (25 * coreC)))).add
    (PolyBound.const (60 * coreC + 10))
  obtain ⟨pRawToSt, pBndToLe, pLeIff, hLeData⟩ :=
    efLrnStep_leBitIff isOdd base step0 step1 bound x ys pLsb pStFinal pBndFinal
  let pBitLo := (((pCurMin.add (PolyBound.const (50 * coreC))).add
    (((PolyBound.const 2).mul pLeIff).add pRawToSt |>.add pBndToLe |>.add
      (PolyBound.const (100 * coreC + 30)))).add
    ((pW.add (PolyBound.const 6)).mul (PolyBound.const (75 * coreC)))).add (PolyBound.const (40 * coreC + 40))
  let pBitHi := ((((((pW.add (PolyBound.const 6)).mul (PolyBound.const (75 * coreC))).add
    (pLeIff.add (((pOutAll.add (PolyBound.const 1)).mul (PolyBound.const (200 * coreC))).add
      (pOutAll.mul (pBndToLe.add (PolyBound.const (8 * coreC + 8))) |>.add (PolyBound.const 5))))).add
    pRawToSt).add pBndToLe).add (PolyBound.const (55 * coreC + 55)))
  let pBit := pBitLo.max pBitHi
  let pEqVec := (pOutAll.mul (pBit.add (PolyBound.const (4 * coreC)))).add (PolyBound.const coreC)
  refine ⟨pEqVec, fun {M} n {hyps inF inNegL inNegMin gL gMin} hLrnX_G hMin_G => ?_⟩
  intro spCompL wMidL spLrnL hwMidL_pos jLast edLast spMin dNzPref dLsb dStCongr dBndFinal
  obtain ⟨hBnd20, hLeEx⟩ := hLeData n hLrnX_G hMin_G
  obtain ⟨hRawToStCond, hBndToCond, dLeBitIff⟩ := hLeEx dLsb dStCongr dBndFinal
  obtain ⟨hMinBit'⟩ := efLrnStep_minBitIff n tSt tBnd hMin_G
  have hwMidLP : wMidL ≤ pW.eval n := PolyBound.le_eval_max_left pMidL (pMidLe.max pMidMin) n
  let wMidMin := pMidMin.eval n
  have hwMidMinP : wMidMin ≤ pW.eval n :=
    Nat.le_trans (PolyBound.le_eval_max_right pMidLe pMidMin n) (PolyBound.le_eval_max_right _ _ n)
  let hStCondG : HasGates hyps (pv1FuncCircuit tSt.toFunc n).gates inF _ _ := spMin.2.1 ⟨1, by decide⟩
  let hBndCondG : HasGates hyps (pv1FuncCircuit tBnd.toFunc n).gates inF _ _ := spMin.2.1 ⟨2, by decide⟩
  let WoutL := ((lenPoly base).max (lenPoly bound)).eval wMidL
  let WstL := (PolyBound.id.max ((lenPoly base).max (lenPoly bound))).eval wMidL
  have hWstLP : WstL ≤ pStW.eval n := poly_comp hwMidLP
  let Wraw := max ((lenPoly step0).eval WstL) ((lenPoly step1).eval WstL)
  have hWrawP : Wraw ≤ pOutAll.eval n :=
    Nat.le_trans (Nat.le_trans (poly_max (poly_comp hWstLP) (poly_comp hWstLP))
      (PolyBound.le_eval_max_right pOutLrn pStRaw n))
      (Nat.le_trans (PolyBound.le_eval_max_right ((pOutL.max pOutR).max (pOutSt.max pOutB)) _ n)
        (PolyBound.le_eval_max_left _ pW n))
  have hOutBndLe : (lenPoly bound).eval wMidL ≤ (lenPoly tBnd.toFunc).eval n := (lenPoly bound).le_eval_comp _ n
  have hOutBndP : (lenPoly tBnd.toFunc).eval n ≤ pOutAll.eval n :=
    Nat.le_trans (Nat.le_trans (PolyBound.le_eval_max_right pOutSt pOutB n)
      (PolyBound.le_eval_max_right (pOutL.max pOutR) _ n))
      (Nat.le_trans (PolyBound.le_eval_max_left _ (pOutLrn.max pStRaw) n) (PolyBound.le_eval_max_left _ pW n))
  let hsOutMin0 : Fin wMidMin → FregeFormula M := argVecF (compInFOf spMin) ⟨0, by decide⟩
  have hOutL_le : WoutL ≤ (lenPoly tLrnX.toFunc).eval n := ((lenPoly base).max (lenPoly bound)).le_eval_comp _ n
  have hWbnd_le : (lenPoly bound).eval wMidL ≤ WoutL :=
    PolyBound.le_eval_max_right (lenPoly base) (lenPoly bound) wMidL
  let hZeroBnd : ∀ j : ℕ, WoutL ≤ j →
      EF0 hyps (fregeIff (vecPadF edLast.bndOut j) FregeFormula.falsum) coreC := fun j hj =>
    EF0.retype _ (EF0.iffRefl hyps FregeFormula.falsum)
      (by rw [vecPadF_eq_falsum edLast.bndOut (Nat.le_trans hWbnd_le hj)])
  let hBit : ∀ r : ℕ, r < max ((lenPoly tLrnX.toFunc).eval n) ((lenPoly tMin.toFunc).eval n) →
      EF0 hyps (fregeIff (vecPadF (termOutOf hLrnX_G) r)
        (vecPadF (termOutOf hMin_G) r)) (pBit.eval n) := fun r _ =>
    if hr : r < WoutL then
      let dL1 : EF0 hyps (fregeIff (vecPadF (termOutOf hLrnX_G) r) (edLast.minOut ⟨r, hr⟩)) (pCurMin.eval n) :=
        EF0.le (by
          rw [Nat.add_assoc _ (60 * coreC) 10]
          exact poly_add (poly_add (le_refl _) (poly_mul (poly_add hwMidLP (poly_const 1 n))
            (poly_const (25 * coreC) n))) (poly_const (60 * coreC + 10) n))
          (EF0.retype _ (edLast.cur_eq_min_of_nzTrue dNzPref ⟨r, hr⟩) (by
            have hrL : r < (lenPoly (.lrn base step0 step1 bound)).eval
                ((maxPolyFin fun j => lenPoly (argsX j).toFunc).eval n) := hr
            rw [vecPadF_eq_of_eq_pad (termOutOf hLrnX_G) _ spCompL.2.2.2 hOutL_le r,
              vecPadF, dite_eq_left hrL]
            refine Eq.trans (congrArg (fregeIff · (edLast.minOut ⟨r, hr⟩))
              (congrArg (wireFormula _ _ _) (congrArg₂ spLrnL.1.stageValWires
                (Fin.ext (by dsimp only [jLast, Fin.last, Fin.succ]; omega)) (Fin.ext rfl))))
              (congrArg (fregeIff · (edLast.minOut ⟨r, hr⟩)) (spLrnL.2.2.2.1 ⟨r, hr⟩))))
      let dMux := EF0.iffTrans (edLast.min_iff ⟨r, hr⟩)
        (EF0.muxCongr dLeBitIff (hRawToStCond r) (hBndToCond r))
      let dAll := EF0.iffTrans (EF0.iffTrans dL1 dMux) (EF0.iffSymm (hMinBit' r))
      EF0.le (by
        have h1 := poly_add (le_refl (pCurMin.eval n)) (poly_const (50 * coreC) n)
        have h2 := poly_add (poly_add (poly_add (poly_mul (poly_const 2 n) (le_refl (pLeIff.eval n)))
          (le_refl (pRawToSt.eval n))) (le_refl (pBndToLe.eval n))) (poly_const (100 * coreC + 30) n)
        have h3 := poly_mul (poly_add hwMidMinP (poly_const 6 n)) (poly_const (75 * coreC) n)
        dsimp only [wMidMin, pMidMin, tLeB] at h3
        have htot := poly_add (poly_add (poly_add h1 h2) h3) (poly_const (40 * coreC + 40) n)
        exact Nat.le_trans (by omega) (Nat.le_trans htot (PolyBound.le_eval_max_left pBitLo pBitHi n))) dAll
    else
      have hge : WoutL ≤ r := Nat.le_of_not_lt hr
      have hLBot : vecPadF (termOutOf hLrnX_G) r = FregeFormula.falsum := by
        rw [vecPadF_eq_of_eq_pad (termOutOf hLrnX_G) _ spCompL.2.2.2 hOutL_le r]
        exact vecPadF_eq_falsum _ hge
      let dAll := efLrnStep_bitHi WoutL r edLast.rawOut edLast.bndOut edLast.leBit
        (vecDisjF hsOutMin0 wMidMin) (vecPadF (termOutOf hStCondG) r) (vecPadF (termOutOf hBndCondG) r)
        (vecPadF (termOutOf hLrnX_G) r) (vecPadF (termOutOf hMin_G) r)
        hWrawP (Nat.le_trans hOutBndLe hOutBndP) hWbnd_le hge
        (Nat.le_trans (by omega : coreC ≤ 20 * coreC + 20) hBnd20) hLBot hZeroBnd
        (hRawToStCond r) (hBndToCond r) dLeBitIff edLast.le_iff (hMinBit' r)
      EF0.le (by
        have h1 := poly_mul (poly_add hwMidMinP (poly_const 6 n)) (poly_const (75 * coreC) n)
        dsimp only [wMidMin, pMidMin, tLeB] at h1
        have hK1 : max Wraw ((lenPoly bound).eval wMidL) + 1 ≤ pOutAll.eval n + 1 :=
          Nat.add_le_add_right (Nat.max_le.2 ⟨hWrawP, Nat.le_trans hOutBndLe hOutBndP⟩) 1
        have hKm : (max Wraw ((lenPoly bound).eval wMidL) + 1) * (200 * coreC) ≤
            (pOutAll.eval n + 1) * (200 * coreC) := Nat.mul_le_mul_right _ hK1
        dsimp only [Wraw, WstL] at hKm
        have h2a := Nat.le_trans hKm (poly_mul (poly_add (le_refl (pOutAll.eval n)) (poly_const 1 n))
          (poly_const (200 * coreC) n))
        have h2b : pOutAll.eval n * (pBndToLe.eval n + 8 * coreC + 8) + 5 ≤
            ((pOutAll.mul (pBndToLe.add (PolyBound.const (8 * coreC + 8)))).add (PolyBound.const 5)).eval n := by
          rw [Nat.add_assoc _ (8 * coreC) 8]
          exact poly_add (poly_mul (le_refl _) (poly_add (le_refl _) (poly_const (8 * coreC + 8) n)))
            (poly_const 5 n)
        have h3 := poly_add (poly_add (poly_add h1 (poly_add (le_refl (pLeIff.eval n)) (poly_add h2a h2b)))
          (le_refl (pRawToSt.eval n))) (le_refl (pBndToLe.eval n))
        have h4 := poly_add h3 (poly_const (55 * coreC + 55) n)
        exact Nat.le_trans (by omega) (Nat.le_trans h4 (PolyBound.le_eval_max_right pBitLo pBitHi n))) dAll
  let dVecEq := EF0.vecEqFormula_of_padEq hBit
  exact ⟨EF0.le (by
    have hmLR : max ((lenPoly tLrnX.toFunc).eval n) ((lenPoly tMin.toFunc).eval n) ≤ pOutAll.eval n :=
      Nat.le_trans (Nat.le_trans (Nat.le_trans (poly_max (le_refl _) (le_refl _))
        (PolyBound.le_eval_max_left _ (pOutSt.max pOutB) n)) (PolyBound.le_eval_max_left _ (pOutLrn.max pStRaw) n))
        (PolyBound.le_eval_max_left _ pW n)
    have h1 := poly_add (poly_mul hmLR (poly_add (le_refl (pBit.eval n)) (poly_const (4 * coreC) n)))
      (poly_const coreC n)
    exact Nat.le_trans (by omega) h1) dVecEq⟩

private theorem ef_pv1EqAx_lrnStep {k ctx : ℕ} (isOdd : Bool)
    (base : PV1Func false k) (step0 step1 : PV1Func false (k + 2)) (bound : PV1Func false (k + 1))
    (x : PV1Term false ctx) (ys : Fin k → PV1Term false ctx) :
    let stepF := if isOdd then step1 else step0
    let parityF := if isOdd then (.neg (.eq x (s0Term (halfTerm x))))
      else (.eq x (s0Term (halfTerm x)))
    let φ : PV1QFFormula false ctx :=
      .impl (.conj (.neg (.eq x zeroTerm)) parityF)
        (.eq (.app (.lrn base step0 step1 bound) (Fin.cases x ys))
          (minTerm (.app stepF (Fin.cases x (Fin.cases
            (.app (.lrn base step0 step1 bound) (Fin.cases (halfTerm x) ys)) ys)))
            (.app bound (Fin.cases x ys))))
    ∃ P : PolyBound, ∀ {M : ℕ} (n : ℕ) {hyps : List (FregeFormula M)}
      {inF inNeg : Fin (ctx * n) → FregeFormula M} {g : ℕ → FregeFormula M},
      HasGates hyps (qfCircuit n φ).gates inF inNeg g →
      Nonempty (EF0 hyps (qfOutF n φ inF inNeg g) (P.eval n)) := by
  intro stepF parityF φ
  let argsX : Fin (k + 1) → PV1Term false ctx := Fin.cases x ys
  let tLrnX : PV1Term false ctx := .app (.lrn base step0 step1 bound) argsX
  let tLrnH : PV1Term false ctx := .app (.lrn base step0 step1 bound) (Fin.cases (halfTerm x) ys)
  let tSt : PV1Term false ctx := .app stepF (Fin.cases x (Fin.cases tLrnH ys))
  let tBnd : PV1Term false ctx := .app bound argsX
  let tMin : PV1Term false ctx := minTerm tSt tBnd
  let pLx := lenPoly x.toFunc
  let pMidL := maxPolyFin fun i => lenPoly (argsX i).toFunc
  let pSameX := funcSamePoly x.toFunc
  let pXH := (pSameX.add (pLx.mul (PolyBound.const (5 * coreC)))).add
    (PolyBound.const (coreC + 5))
  obtain ⟨pNzPref, hNzPrefEx⟩ := efNzTerm_to_vecDisjF x pMidL pXH
  obtain ⟨pLsb, hLsbEx⟩ := efLrnStep_lsb isOdd x pXH
  obtain ⟨pStFinal, hStEx⟩ := efLrnStep_stOnly isOdd base step0 step1 bound x ys
  obtain ⟨pBndFinal, hBndEx⟩ := efLrnStep_bndOnly isOdd base step0 step1 bound x ys
  obtain ⟨pEqVec, hEqVecEx⟩ :=
    efLrnStep_finishMin isOdd base step0 step1 bound x ys pNzPref pLsb pStFinal pBndFinal
  let pOutLR := (lenPoly tLrnX.toFunc).max (lenPoly tMin.toFunc)
  let pRhs := pEqVec.add (((pOutLR.add (PolyBound.const 1)).mul (PolyBound.const (130 * coreC)))
    |>.add (PolyBound.const (coreC + 2)))
  let pTot := ((PolyBound.const 5).mul pRhs).add (PolyBound.const (51 * coreC + 2))
  refine ⟨pTot, fun {M} n {hyps inF inNeg g} hQF => ?_⟩
  let spImpl := qfCircuit_hasGates n φ hQF
  let lhsF := qfOutF n (.conj (.neg (.eq x zeroTerm)) parityF) inF
    (fun v => g (spImpl.1 + v.val)) (fun idx => g (spImpl.1 + ctx * n + idx))
  let rhsF := qfOutF n (.eq tLrnX tMin) inF
    (fun v => g (spImpl.2.1 + v.val)) (fun idx => g (spImpl.2.1 + ctx * n + idx))
  let hyps' := lhsF :: hyps
  let hSub : ∀ ψ ∈ hyps, ψ ∈ hyps' := fun _ hψ => List.mem_cons_of_mem _ hψ
  let hLhsG := HasGates.weaken hSub spImpl.2.2.1
  let hRhsG := HasGates.weaken hSub spImpl.2.2.2.1
  let spConj := qfCircuit_hasGates n (.conj (.neg (.eq x zeroTerm)) parityF) hLhsG
  let dConj := EF0.iffMP spConj.2.2.2.2 (EF0.hyp hyps' lhsF List.mem_cons_self)
  let spEq := qfCircuit_hasGates n (.eq tLrnX tMin) hRhsG
  let hLrnX_G := spEq.2.2.1
  let hMin_G := spEq.2.2.2.1
  let spCompL := pv1FuncCircuit_hasGates
    (.comp (.lrn base step0 step1 bound) (fun i => (argsX i).toFunc)) n hLrnX_G
  let wMidL := pMidL.eval n
  have hwMidL_pos : 1 ≤ wMidL := Nat.le_trans ((lenPoly x.toFunc).eval_pos n)
    (le_eval_maxPolyFin (fun i => lenPoly (argsX i).toFunc) ⟨0, Nat.succ_pos k⟩ n)
  let spLrnL := pv1FuncCircuit_hasGates (.lrn base step0 step1 bound) wMidL spCompL.2.2.1
  let jLast : Fin wMidL := ⟨wMidL - 1, by omega⟩
  let edLast := LrnStageHasGates.efData (spLrnL.2.2.2.2 jLast)
  have hShZero : wMidL - (jLast.val + 1) = 0 := by dsimp only [jLast]; omega
  let hX_to_pref : ∀ {inNegX : Fin (ctx * n) → FregeFormula M} {gX : ℕ → FregeFormula M},
      HasGates hyps' (pv1FuncCircuit x.toFunc n).gates inF inNegX gX →
      ∀ r : ℕ, EF0 hyps' (fregeIff (vecPadF (termOutF x n inF inNegX gX) r)
        (vecPadF edLast.prefF r)) (pXH.eval n) := fun hX r =>
    let dSame := ef_func_same_inputs x.toFunc n hX (spCompL.2.1 ⟨0, Nat.succ_pos k⟩)
    let hbit := EF0.vecEqFormula_to_padEq dSame r
    EF0.le (by
      rw [Nat.max_self, Nat.add_assoc _ coreC 5]
      exact poly_add (poly_add (le_refl _) (poly_mul (le_refl _) (poly_const (5 * coreC) n)))
        (poly_const (coreC + 5) n))
      (EF0.retype _ hbit (by
        have hxle : (lenPoly x.toFunc).eval n ≤ wMidL :=
          le_eval_maxPolyFin (fun i => lenPoly (argsX i).toFunc) ⟨0, Nat.succ_pos k⟩ n
        congr 1
        change vecPadF _ r = vecPadF (shiftVecF (argVecF (compInFOf spCompL) ⟨0, Nat.succ_pos k⟩)
          (wMidL - (jLast.val + 1))) r
        rw [hShZero, vecPadF_shiftVecF, Nat.zero_add]
        split
        · dsimp only [compInFOf]; rw [argVecF_packVecsF_fun]
          exact (vecPadF_trunc _ hxle r).symm
        · next hr => exact vecPadF_eq_falsum _ (Nat.le_trans hxle (Nat.le_of_not_lt hr))))
  let spNegNz := qfCircuit_hasGates n (.neg (.eq x zeroTerm)) spConj.2.2.1
  let spEqNz := qfCircuit_hasGates n (.eq x zeroTerm) spNegNz.2.1
  obtain ⟨dNzPref⟩ := hNzPrefEx n edLast.prefF spConj.2.2.1 (le_refl _)
    (EF0.andElimL dConj) (by have hc := coreC_ge; generalize coreC = C at hc ⊢; omega)
    (fun r => hX_to_pref spEqNz.2.2.1 r)
  let dParRight := EF0.andElimR dConj
  obtain ⟨dLsb⟩ := hLsbEx n edLast.prefF spConj.2.2.2.1 dParRight
    (by have hc := coreC_ge; generalize coreC = C at hc ⊢; omega) hX_to_pref
  obtain ⟨dStCongr⟩ := hStEx n hLrnX_G hMin_G
  obtain ⟨dBndFinal⟩ := hBndEx n hLrnX_G hMin_G
  obtain ⟨dVecEq⟩ := hEqVecEx n hLrnX_G hMin_G dNzPref dLsb dStCongr dBndFinal
  let dRhs : EF0 hyps' rhsF (pRhs.eval n) :=
    EF0.le (by
      have hmLR := poly_max (le_refl ((lenPoly tLrnX.toFunc).eval n))
        (le_refl ((lenPoly tMin.toFunc).eval n))
      have h2 := poly_add (poly_mul (poly_add hmLR (poly_const 1 n)) (poly_const (130 * coreC) n))
        (poly_const (coreC + 2) n)
      have htot := poly_add (le_refl (pEqVec.eval n)) h2
      dsimp only [pRhs, pOutLR] at htot ⊢; generalize coreC = C at h2 htot ⊢; omega)
      (EF0.iffMPR spEq.2.2.2.2 dVecEq)
  let dImp := EF0.iffMPR spImpl.2.2.2.2 (EF0.deduct dRhs)
  exact ⟨EF0.le (by
    have h1 := poly_add (poly_mul (poly_const 5 n) (le_refl (pRhs.eval n)))
      (poly_const (51 * coreC + 2) n)
    dsimp only [pTot] at h1 ⊢; generalize coreC = C at h1 ⊢; omega) dImp⟩

private def efSameTermToCompArg {ctx m M : ℕ} (gF : PV1Func false m)
    (hsF : Fin m → PV1Func false ctx) (j : Fin m) (n : ℕ)
    {hyps : List (FregeFormula M)} {inF inNeg₁ inNeg₂ : Fin (ctx * n) → FregeFormula M}
    {g₁ g₂ : ℕ → FregeFormula M}
    (h₁ : HasGates hyps (pv1FuncCircuit (hsF j) n).gates inF inNeg₁ g₁)
    (spL : PV1FuncEFSpec (.comp gF hsF) n hyps inF inNeg₂ g₂)
    (hLe : (lenPoly (hsF j)).eval n ≤ (maxPolyFin fun i => lenPoly (hsF i)).eval n) :
    ∀ r : ℕ, EF0 hyps (fregeIff (vecPadF (outVecF (pv1FuncCircuit (hsF j) n) inF inNeg₁ g₁) r)
        (vecPadF (argVecF (compInFOf spL) j) r))
      (((funcSamePoly (hsF j)).add ((lenPoly (hsF j)).mul (PolyBound.const (5 * coreC)))).add
        (PolyBound.const (coreC + 5)) |>.eval n) := fun r =>
  let dS := ef_func_same_inputs (hsF j) n h₁ (spL.2.1 j)
  EF0.le (by
    rw [Nat.max_self, Nat.add_assoc _ coreC 5]
    exact poly_add (poly_add (le_refl _) (poly_mul (le_refl _) (poly_const (5 * coreC) n)))
      (poly_const (coreC + 5) n))
    (EF0.retype _ (EF0.vecEqFormula_to_padEq dS r) (congrArg (fregeIff _) (by
      dsimp only [compInFOf]
      rw [argVecF_packVecsF_fun]; exact (vecPadF_trunc _ hLe r).symm)))

private theorem ef_pv1EqAx_eqBTrue {ctx : ℕ} (t₁ t₂ : PV1Term false ctx) :
    ∃ P : PolyBound, ∀ {M : ℕ} (n : ℕ) {hyps : List (FregeFormula M)}
      {inF inNeg : Fin (ctx * n) → FregeFormula M} {g : ℕ → FregeFormula M},
      HasGates hyps (qfCircuit n (.impl (.eq t₁ t₂) (.eq (.app .eqB (vec2 t₁ t₂)) oneTerm))).gates inF inNeg g →
      Nonempty (EF0 hyps
        (qfOutF n (.impl (.eq t₁ t₂) (.eq (.app .eqB (vec2 t₁ t₂)) oneTerm)) inF inNeg g)
        (P.eval n)) := by
  let tL : PV1Term false ctx := .app .eqB (vec2 t₁ t₂)
  let tR : PV1Term false ctx := oneTerm
  let p1 := lenPoly t₁.toFunc; let p2 := lenPoly t₂.toFunc
  let pW := maxPolyFin fun (i : Fin 2) => lenPoly (vec2 t₁ t₂ i).toFunc
  let pM := (lenPoly tL.toFunc).max (lenPoly tR.toFunc)
  let pB1 := ((funcSamePoly t₁.toFunc).add (p1.mul (PolyBound.const (5 * coreC)))).add (PolyBound.const (coreC + 5))
  let pB2 := ((funcSamePoly t₂.toFunc).add (p2.mul (PolyBound.const (5 * coreC)))).add (PolyBound.const (coreC + 5))
  let pBit := ((((p1.max p2).add (PolyBound.const 1)).mul (PolyBound.const (130 * coreC))).add
    ((((p1.add p2).add ((PolyBound.const 2).mul pW)).add (PolyBound.const 1)).mul
      ((((PolyBound.const 2).mul pB1).add ((PolyBound.const 2).mul pB2)).add
        (PolyBound.const (315 * coreC + 30))))).add
    (((pW.add (PolyBound.const 1)).mul (PolyBound.const (130 * coreC))).add (PolyBound.const (20 * coreC + 20)))
  let pRhs := ((pM.mul (pBit.add (PolyBound.const (4 * coreC)))).add (PolyBound.const coreC)).add
    (((pM.add (PolyBound.const 1)).mul (PolyBound.const (130 * coreC))).add (PolyBound.const (coreC + 2)))
  let pTot := ((PolyBound.const 5).mul pRhs).add (PolyBound.const (51 * coreC + 2))
  refine ⟨pTot, fun {M} n {hyps inF inNeg g} hQF => ?_⟩
  let spImpl := qfCircuit_hasGates n (.impl (.eq t₁ t₂) (.eq tL tR)) hQF
  let lhsF := qfOutOf spImpl.2.2.1
  let hyps' := lhsF :: hyps
  let hSub : ∀ ψ ∈ hyps, ψ ∈ hyps' := fun _ hψ => List.mem_cons_of_mem _ hψ
  let spPrem := qfCircuit_hasGates n (.eq t₁ t₂) (HasGates.weaken hSub spImpl.2.2.1)
  let dPrem := EF0.iffMP spPrem.2.2.2.2 (EF0.hyp hyps' lhsF List.mem_cons_self)
  let spEq := qfCircuit_hasGates n (.eq tL tR) (HasGates.weaken hSub spImpl.2.2.2.1)
  let spL := pv1FuncCircuit_hasGates (.comp .eqB (fun (i : Fin 2) => (vec2 t₁ t₂ i).toFunc)) n spEq.2.2.1
  let wMid := pW.eval n
  let spEqB := pv1FuncCircuit_hasGates .eqB wMid spL.2.2.1
  have hOut := (lenPoly (.eqB : PV1Func false 2)).le_eval_comp pW n
  have hLen : (lenPoly (.eqB : PV1Func false 2)).eval wMid = 2 := by simp only [lenPoly, PolyBound.eval_const]
  have h1Le : p1.eval n ≤ wMid := le_eval_maxPolyFin (fun (i : Fin 2) => lenPoly (vec2 t₁ t₂ i).toFunc) ⟨0, by decide⟩ n
  have h2Le : p2.eval n ≤ wMid := le_eval_maxPolyFin (fun (i : Fin 2) => lenPoly (vec2 t₁ t₂ i).toFunc) ⟨1, by decide⟩ n
  let dCongr := EF0.vecEqFormula_congr_wide
    (u₁ := termOutOf spPrem.2.2.1) (v₁ := termOutOf spPrem.2.2.2.1)
    (u₂ := argVecF (compInFOf spL) ⟨0, by decide⟩)
    (v₂ := argVecF (compInFOf spL) ⟨1, by decide⟩)
    (B₁ := pB1.eval n) (B₂ := pB2.eval n)
    (fun r _ => efSameTermToCompArg .eqB _ ⟨0, by decide⟩ n spPrem.2.2.1 spL h1Le r)
    (fun r _ => efSameTermToCompArg .eqB _ ⟨1, by decide⟩ n spPrem.2.2.2.1 spL h2Le r)
  let dBit0 := EF0.iffTopI (EF0.iffMPR spEqB.1 (EF0.iffMP dCongr dPrem))
  let hOne := oneTerm_pad n spEq.2.2.2.1
  have hLOut : ∀ r : ℕ, vecPadF (termOutOf spEq.2.2.1) r =
      vecPadF (outVecF (pv1FuncCircuit .eqB wMid) (compInFOf spL)
        (fun v => g (spImpl.2.1 + ctx * n + (spEq.1 + ctx * n + (spL.1.offG + v.val))))
        (fun idx => g (spImpl.2.1 + ctx * n + (spEq.1 + ctx * n + (spL.1.offG + 2 * wMid + idx))))) r :=
    fun r => vecPadF_eq_of_eq_pad (termOutOf spEq.2.2.1) _ spL.2.2.2 hOut r
  let hBit : ∀ r : ℕ, r < max ((lenPoly tL.toFunc).eval n) ((lenPoly tR.toFunc).eval n) →
      EF0 hyps' (fregeIff (vecPadF (termOutOf spEq.2.2.1) r)
        (vecPadF (termOutOf spEq.2.2.2.1) r)) (pBit.eval n) := fun r _ =>
    match r with
    | 0 => EF0.le (by
        have hA := poly_mul (poly_add (poly_max (le_refl (p1.eval n)) (le_refl (p2.eval n)))
          (poly_const 1 n)) (poly_const (130 * coreC) n)
        have hS : p1.eval n + p2.eval n + wMid + wMid + 1 ≤
            (((p1.add p2).add ((PolyBound.const 2).mul pW)).add (PolyBound.const 1)).eval n := by
          have h2w : wMid + wMid ≤ 2 * wMid := by omega
          rw [Nat.add_assoc (p1.eval n + p2.eval n) wMid wMid]
          exact poly_add (poly_add (poly_add (le_refl _) (le_refl _))
            (Nat.le_trans h2w (poly_mul (poly_const 2 n) (le_refl _)))) (poly_const 1 n)
        have hB : (p1.eval n + p2.eval n + wMid + wMid + 1) *
            (2 * pB1.eval n + 2 * pB2.eval n + 315 * coreC + 30) ≤
            ((((p1.add p2).add ((PolyBound.const 2).mul pW)).add (PolyBound.const 1)).mul
              ((((PolyBound.const 2).mul pB1).add ((PolyBound.const 2).mul pB2)).add
                (PolyBound.const (315 * coreC + 30)))).eval n := by
          rw [Nat.add_assoc _ (315 * coreC) 30]
          exact poly_mul hS (poly_add (poly_add (poly_mul (poly_const 2 n) (le_refl _))
            (poly_mul (poly_const 2 n) (le_refl _))) (poly_const (315 * coreC + 30) n))
        have hC := poly_mul (poly_add (le_refl wMid) (poly_const 1 n))
          (poly_const (130 * coreC) n)
        have htot := poly_add (poly_add hA hB) (poly_add hC (poly_const (20 * coreC + 20) n))
        dsimp only [pBit, p1, p2, wMid, pW] at hA hB hC htot ⊢
        generalize coreC = C at hA hB hC htot ⊢; omega)
        (EF0.retype _ dBit0 (by
          rw [hLOut 0]
          have hO0 : vecPadF (termOutOf spEq.2.2.2.1) 0 = fregeTop := hOne.1
          rw [hO0, vecPadF,
            dite_eq_left (by rw [hLen]; omega : 0 < (lenPoly (.eqB : PV1Func false 2)).eval wMid)]
          rfl))
    | j + 1 => EF0.le (by
        have h1 := poly_const (20 * coreC + 20) n
        have h2 := poly_add_right (p := (pW.add (PolyBound.const 1)).mul
          (PolyBound.const (130 * coreC))) h1
        dsimp only [pBit]
        exact Nat.le_trans (by generalize coreC = C; omega : coreC ≤ 20 * coreC + 20)
          (Nat.le_trans h2 (PolyBound.le_eval_add_right _ _ n)))
        (EF0.retype _ (EF0.iffRefl hyps' FregeFormula.falsum) (by
          rw [hLOut (j + 1)]
          have hOj : vecPadF (termOutOf spEq.2.2.2.1) (j + 1) = FregeFormula.falsum := hOne.2 j
          rw [hOj]
          by_cases hj : j = 0
          · subst hj
            rw [vecPadF,
              dite_eq_left (by rw [hLen]; omega : 1 < (lenPoly (.eqB : PV1Func false 2)).eval wMid)]
            exact congrArg (fregeIff · FregeFormula.falsum) spEqB.2.symm
          · rw [vecPadF_eq_falsum _ (by rw [hLen]; omega)]))
  let dRhs : EF0 hyps' (qfOutOf spImpl.2.2.2.1) (pRhs.eval n) :=
    EF0.le (by
      have hm := poly_max (le_refl ((lenPoly tL.toFunc).eval n))
        (le_refl ((lenPoly tR.toFunc).eval n))
      have h1 := poly_add (poly_mul hm (poly_add (le_refl (pBit.eval n))
        (poly_const (4 * coreC) n))) (poly_const coreC n)
      have h2 := poly_add (poly_mul (poly_add hm (poly_const 1 n)) (poly_const (130 * coreC) n))
        (poly_const (coreC + 2) n)
      have htot := poly_add h1 h2
      dsimp only [pRhs, pM] at htot ⊢; generalize coreC = C at htot ⊢; omega)
      (EF0.iffMPR spEq.2.2.2.2 (EF0.vecEqFormula_of_padEq hBit))
  refine ef0_le_poly ?_ (EF0.iffMPR spImpl.2.2.2.2 (EF0.deduct dRhs))
  have htot := poly_add (poly_mul (poly_const 5 n) (le_refl (pRhs.eval n)))
    (poly_const (51 * coreC + 2) n)
  dsimp only [pTot] at htot ⊢; generalize coreC = C at htot ⊢; omega

private theorem ef_pv1EqAx_eqBFalse {ctx : ℕ} (t₁ t₂ : PV1Term false ctx) :
    ∃ P : PolyBound, ∀ {M : ℕ} (n : ℕ) {hyps : List (FregeFormula M)}
      {inF inNeg : Fin (ctx * n) → FregeFormula M} {g : ℕ → FregeFormula M},
      HasGates hyps (qfCircuit n (.impl (.neg (.eq t₁ t₂)) (.eq (.app .eqB (vec2 t₁ t₂)) zeroTerm))).gates inF inNeg g →
      Nonempty (EF0 hyps
        (qfOutF n (.impl (.neg (.eq t₁ t₂)) (.eq (.app .eqB (vec2 t₁ t₂)) zeroTerm)) inF inNeg g)
        (P.eval n)) := by
  let tL : PV1Term false ctx := .app .eqB (vec2 t₁ t₂)
  let tR : PV1Term false ctx := zeroTerm
  let p1 := lenPoly t₁.toFunc; let p2 := lenPoly t₂.toFunc
  let pW := maxPolyFin fun (i : Fin 2) => lenPoly (vec2 t₁ t₂ i).toFunc
  let pM := (lenPoly tL.toFunc).max (lenPoly tR.toFunc)
  let pB1 := ((funcSamePoly t₁.toFunc).add (p1.mul (PolyBound.const (5 * coreC)))).add
    (PolyBound.const (coreC + 5))
  let pB2 := ((funcSamePoly t₂.toFunc).add (p2.mul (PolyBound.const (5 * coreC)))).add
    (PolyBound.const (coreC + 5))
  let pBit := ((((p1.max p2).add (PolyBound.const 1)).mul (PolyBound.const (130 * coreC))).add
    ((((p1.add p2).add ((PolyBound.const 2).mul pW)).add (PolyBound.const 1)).mul
      ((((PolyBound.const 2).mul pB1).add ((PolyBound.const 2).mul pB2)).add
        (PolyBound.const (315 * coreC + 30))))).add
    (((pW.add (PolyBound.const 1)).mul (PolyBound.const (130 * coreC))).add (PolyBound.const (20 * coreC + 20)))
  let pRhs := ((pM.mul (pBit.add (PolyBound.const (4 * coreC)))).add (PolyBound.const coreC)).add
    (((pM.add (PolyBound.const 1)).mul (PolyBound.const (130 * coreC))).add (PolyBound.const (coreC + 2)))
  let pTot := ((PolyBound.const 5).mul pRhs).add (PolyBound.const (51 * coreC + 2))
  refine ⟨pTot, fun {M} n {hyps inF inNeg g} hQF => ?_⟩
  let spImpl := qfCircuit_hasGates n (.impl (.neg (.eq t₁ t₂)) (.eq tL tR)) hQF
  let lhsF := qfOutOf spImpl.2.2.1
  let hyps' := lhsF :: hyps
  let hSub : ∀ ψ ∈ hyps, ψ ∈ hyps' := fun _ hψ => List.mem_cons_of_mem _ hψ
  let spNeg := qfCircuit_hasGates n (.neg (.eq t₁ t₂)) (HasGates.weaken hSub spImpl.2.2.1)
  let spPrem := qfCircuit_hasGates n (.eq t₁ t₂) spNeg.2.1
  let dPrem := EF0.mp (EF0.iffMP spNeg.2.2 (EF0.hyp hyps' lhsF List.mem_cons_self))
    (EF0.impContra (EF0.andElimR spPrem.2.2.2.2))
  let spEq := qfCircuit_hasGates n (.eq tL tR) (HasGates.weaken hSub spImpl.2.2.2.1)
  let spL := pv1FuncCircuit_hasGates (.comp .eqB (fun (i : Fin 2) => (vec2 t₁ t₂ i).toFunc)) n spEq.2.2.1
  let wMid := pW.eval n
  let spEqB := pv1FuncCircuit_hasGates .eqB wMid spL.2.2.1
  have hOut := (lenPoly (.eqB : PV1Func false 2)).le_eval_comp pW n
  have hLen : (lenPoly (.eqB : PV1Func false 2)).eval wMid = 2 := by simp only [lenPoly, PolyBound.eval_const]
  have h1Le : p1.eval n ≤ wMid := le_eval_maxPolyFin (fun (i : Fin 2) => lenPoly (vec2 t₁ t₂ i).toFunc) ⟨0, by decide⟩ n
  have h2Le : p2.eval n ≤ wMid := le_eval_maxPolyFin (fun (i : Fin 2) => lenPoly (vec2 t₁ t₂ i).toFunc) ⟨1, by decide⟩ n
  let dCongr := EF0.vecEqFormula_congr_wide
    (u₁ := termOutOf spPrem.2.2.1) (v₁ := termOutOf spPrem.2.2.2.1)
    (u₂ := argVecF (compInFOf spL) ⟨0, by decide⟩)
    (v₂ := argVecF (compInFOf spL) ⟨1, by decide⟩)
    (B₁ := pB1.eval n) (B₂ := pB2.eval n)
    (fun r _ => efSameTermToCompArg .eqB _ ⟨0, by decide⟩ n spPrem.2.2.1 spL h1Le r)
    (fun r _ => efSameTermToCompArg .eqB _ ⟨1, by decide⟩ n spPrem.2.2.2.1 spL h2Le r)
  let dNegEq := EF0.mp dPrem (EF0.impContra (EF0.andElimR dCongr))
  let dBit0 := EF0.iffBotI (EF0.mp dNegEq (EF0.impContra (EF0.andElimL spEqB.1)))
  have hLOut : ∀ r : ℕ, vecPadF (termOutOf spEq.2.2.1) r =
      vecPadF (outVecF (pv1FuncCircuit .eqB wMid) (compInFOf spL)
        (fun v => g (spImpl.2.1 + ctx * n + (spEq.1 + ctx * n + (spL.1.offG + v.val))))
        (fun idx => g (spImpl.2.1 + ctx * n + (spEq.1 + ctx * n + (spL.1.offG + 2 * wMid + idx))))) r :=
    fun r => vecPadF_eq_of_eq_pad (termOutOf spEq.2.2.1) _ spL.2.2.2 hOut r
  let hBit : ∀ r : ℕ, r < max ((lenPoly tL.toFunc).eval n) ((lenPoly tR.toFunc).eval n) →
      EF0 hyps' (fregeIff (vecPadF (termOutOf spEq.2.2.1) r)
        (vecPadF (termOutOf spEq.2.2.2.1) r)) (pBit.eval n) := fun r _ =>
    match r with
    | 0 => EF0.le (by
        have hA := poly_mul (poly_add (poly_max (le_refl (p1.eval n)) (le_refl (p2.eval n)))
          (poly_const 1 n)) (poly_const (130 * coreC) n)
        have hS : p1.eval n + p2.eval n + wMid + wMid + 1 ≤
            (((p1.add p2).add ((PolyBound.const 2).mul pW)).add (PolyBound.const 1)).eval n := by
          have h2w : wMid + wMid ≤ 2 * wMid := by omega
          rw [Nat.add_assoc (p1.eval n + p2.eval n) wMid wMid]
          exact poly_add (poly_add (poly_add (le_refl _) (le_refl _))
            (Nat.le_trans h2w (poly_mul (poly_const 2 n) (le_refl _)))) (poly_const 1 n)
        have hB : (p1.eval n + p2.eval n + wMid + wMid + 1) *
            (2 * pB1.eval n + 2 * pB2.eval n + 315 * coreC + 30) ≤
            ((((p1.add p2).add ((PolyBound.const 2).mul pW)).add (PolyBound.const 1)).mul
              ((((PolyBound.const 2).mul pB1).add ((PolyBound.const 2).mul pB2)).add
                (PolyBound.const (315 * coreC + 30)))).eval n := by
          rw [Nat.add_assoc _ (315 * coreC) 30]
          exact poly_mul hS (poly_add (poly_add (poly_mul (poly_const 2 n) (le_refl _))
            (poly_mul (poly_const 2 n) (le_refl _))) (poly_const (315 * coreC + 30) n))
        have hC := poly_mul (poly_add (le_refl wMid) (poly_const 1 n)) (poly_const (130 * coreC) n)
        have htot := poly_add (poly_add hA hB) (poly_add hC (poly_const (20 * coreC + 20) n))
        dsimp only [pBit, p1, p2, wMid, pW] at hA hB hC htot ⊢; generalize coreC = C at hA hB hC htot ⊢; omega)
        (EF0.retype _ dBit0 (by
          rw [hLOut 0]
          have hZ0 : vecPadF (termOutOf spEq.2.2.2.1) 0 = FregeFormula.falsum := zeroTerm_padBot n spEq.2.2.2.1 0
          rw [hZ0, vecPadF, dite_eq_left (by rw [hLen]; omega : 0 < (lenPoly (.eqB : PV1Func false 2)).eval wMid)]
          rfl))
    | j + 1 => EF0.le (by
        have h1 := poly_const (20 * coreC + 20) n
        have h2 := poly_add_right (p := (pW.add (PolyBound.const 1)).mul (PolyBound.const (130 * coreC))) h1
        dsimp only [pBit]
        exact Nat.le_trans (by generalize coreC = C; omega : coreC ≤ 20 * coreC + 20)
          (Nat.le_trans h2 (PolyBound.le_eval_add_right _ _ n)))
        (EF0.retype _ (EF0.iffRefl hyps' FregeFormula.falsum) (by
          rw [hLOut (j + 1)]
          have hZj : vecPadF (termOutOf spEq.2.2.2.1) (j + 1) = FregeFormula.falsum :=
            zeroTerm_padBot n spEq.2.2.2.1 (j + 1)
          rw [hZj]
          by_cases hj : j = 0
          · subst hj
            rw [vecPadF, dite_eq_left (by rw [hLen]; omega : 1 < (lenPoly (.eqB : PV1Func false 2)).eval wMid)]
            exact congrArg (fregeIff · FregeFormula.falsum) spEqB.2.symm
          · rw [vecPadF_eq_falsum _ (by rw [hLen]; omega)]))
  let dRhs : EF0 hyps' (qfOutOf spImpl.2.2.2.1) (pRhs.eval n) := EF0.le (by
      have hm := poly_max (le_refl ((lenPoly tL.toFunc).eval n)) (le_refl ((lenPoly tR.toFunc).eval n))
      have h1 := poly_add (poly_mul hm (poly_add (le_refl (pBit.eval n)) (poly_const (4 * coreC) n)))
        (poly_const coreC n)
      have h2 := poly_add (poly_mul (poly_add hm (poly_const 1 n)) (poly_const (130 * coreC) n))
        (poly_const (coreC + 2) n)
      have htot := poly_add h1 h2
      dsimp only [pRhs, pM] at htot ⊢; generalize coreC = C at htot ⊢; omega)
    (EF0.iffMPR spEq.2.2.2.2 (EF0.vecEqFormula_of_padEq hBit))
  refine ef0_le_poly ?_ (EF0.iffMPR spImpl.2.2.2.2 (EF0.deduct dRhs))
  have htot := poly_add (poly_mul (poly_const 5 n) (le_refl (pRhs.eval n))) (poly_const (51 * coreC + 2) n)
  dsimp only [pTot] at htot ⊢; generalize coreC = C at htot ⊢; omega

private theorem ef_pv1EqAx_leBTrue {ctx : ℕ} (t₁ t₂ : PV1Term false ctx) :
    ∃ P : PolyBound, ∀ {M : ℕ} (n : ℕ) {hyps : List (FregeFormula M)}
      {inF inNeg : Fin (ctx * n) → FregeFormula M} {g : ℕ → FregeFormula M},
      HasGates hyps (qfCircuit n (.impl (.le t₁ t₂) (.eq (.app .leB (vec2 t₁ t₂)) oneTerm))).gates inF inNeg g →
      Nonempty (EF0 hyps
        (qfOutF n (.impl (.le t₁ t₂) (.eq (.app .leB (vec2 t₁ t₂)) oneTerm)) inF inNeg g) (P.eval n)) := by
  let tL : PV1Term false ctx := .app .leB (vec2 t₁ t₂)
  let tR : PV1Term false ctx := oneTerm
  let p1 := lenPoly t₁.toFunc; let p2 := lenPoly t₂.toFunc
  let pW := maxPolyFin fun (i : Fin 2) => lenPoly (vec2 t₁ t₂ i).toFunc
  let pM := (lenPoly tL.toFunc).max (lenPoly tR.toFunc)
  let pB1 := ((funcSamePoly t₁.toFunc).add (p1.mul (PolyBound.const (5 * coreC)))).add (PolyBound.const (coreC + 5))
  let pB2 := ((funcSamePoly t₂.toFunc).add (p2.mul (PolyBound.const (5 * coreC)))).add (PolyBound.const (coreC + 5))
  let pBit := ((((p1.max p2).add (PolyBound.const 1)).mul (PolyBound.const (200 * coreC))).add
    ((((p1.add p2).add ((PolyBound.const 2).mul pW)).add (PolyBound.const 1)).mul
      ((((PolyBound.const 3).mul pB1).add ((PolyBound.const 3).mul pB2)).add (PolyBound.const (280 * coreC + 60))))).add
    (((pW.add (PolyBound.const 1)).mul (PolyBound.const (200 * coreC))).add (PolyBound.const (20 * coreC + 20)))
  let pRhs := ((pM.mul (pBit.add (PolyBound.const (4 * coreC)))).add (PolyBound.const coreC)).add
    (((pM.add (PolyBound.const 1)).mul (PolyBound.const (130 * coreC))).add (PolyBound.const (coreC + 2)))
  let pTot := ((PolyBound.const 5).mul pRhs).add (PolyBound.const (51 * coreC + 2))
  refine ⟨pTot, fun {M} n {hyps inF inNeg g} hQF => ?_⟩
  let spImpl := qfCircuit_hasGates n (.impl (.le t₁ t₂) (.eq tL tR)) hQF
  let lhsF := qfOutOf spImpl.2.2.1
  let hyps' := lhsF :: hyps
  let hSub : ∀ ψ ∈ hyps, ψ ∈ hyps' := fun _ hψ => List.mem_cons_of_mem _ hψ
  let spPrem := qfCircuit_hasGates n (.le t₁ t₂) (HasGates.weaken hSub spImpl.2.2.1)
  let dPrem := EF0.iffMP spPrem.2.2.2.2 (EF0.hyp hyps' lhsF List.mem_cons_self)
  let spEq := qfCircuit_hasGates n (.eq tL tR) (HasGates.weaken hSub spImpl.2.2.2.1)
  let spL := pv1FuncCircuit_hasGates (.comp .leB (fun (i : Fin 2) => (vec2 t₁ t₂ i).toFunc)) n spEq.2.2.1
  let wMid := pW.eval n
  let spLeB := pv1FuncCircuit_hasGates .leB wMid spL.2.2.1
  have hOut := (lenPoly (.leB : PV1Func false 2)).le_eval_comp pW n
  have hLen : (lenPoly (.leB : PV1Func false 2)).eval wMid = 2 := by simp only [lenPoly, PolyBound.eval_const]
  have h1Le : p1.eval n ≤ wMid := le_eval_maxPolyFin (fun (i : Fin 2) => lenPoly (vec2 t₁ t₂ i).toFunc) ⟨0, by decide⟩ n
  have h2Le : p2.eval n ≤ wMid := le_eval_maxPolyFin (fun (i : Fin 2) => lenPoly (vec2 t₁ t₂ i).toFunc) ⟨1, by decide⟩ n
  let dCongr := EF0.vecLeF_congr_wide (u₁ := termOutOf spPrem.2.2.1) (v₁ := termOutOf spPrem.2.2.2.1)
    (u₂ := argVecF (compInFOf spL) ⟨0, by decide⟩) (v₂ := argVecF (compInFOf spL) ⟨1, by decide⟩)
    (B₁ := pB1.eval n) (B₂ := pB2.eval n)
    (fun r _ => efSameTermToCompArg .leB _ ⟨0, by decide⟩ n spPrem.2.2.1 spL h1Le r)
    (fun r _ => efSameTermToCompArg .leB _ ⟨1, by decide⟩ n spPrem.2.2.2.1 spL h2Le r)
  let dCongr' := EF0.retype _ dCongr
    (congrArg (fregeIff _) (congrArg (vecLeF _ _) (Nat.max_self wMid)))
  let dBit0 := EF0.iffTopI (EF0.iffMPR spLeB.1 (EF0.iffMP dCongr' dPrem))
  let hOne := oneTerm_pad n spEq.2.2.2.1
  have hLOut : ∀ r : ℕ, vecPadF (termOutOf spEq.2.2.1) r =
      vecPadF (outVecF (pv1FuncCircuit .leB wMid) (compInFOf spL)
        (fun v => g (spImpl.2.1 + ctx * n + (spEq.1 + ctx * n + (spL.1.offG + v.val))))
        (fun idx => g (spImpl.2.1 + ctx * n + (spEq.1 + ctx * n + (spL.1.offG + 2 * wMid + idx))))) r :=
    fun r => vecPadF_eq_of_eq_pad (termOutOf spEq.2.2.1) _ spL.2.2.2 hOut r
  let hBit : ∀ r : ℕ, r < max ((lenPoly tL.toFunc).eval n) ((lenPoly tR.toFunc).eval n) →
      EF0 hyps' (fregeIff (vecPadF (termOutOf spEq.2.2.1) r)
        (vecPadF (termOutOf spEq.2.2.2.1) r)) (pBit.eval n) := fun r _ =>
    match r with
    | 0 => EF0.le (by
        have hA := poly_mul (poly_add (poly_max (le_refl (p1.eval n)) (le_refl (p2.eval n)))
          (poly_const 1 n)) (poly_const (200 * coreC) n)
        have hS : p1.eval n + p2.eval n + wMid + wMid + 1 ≤
            (((p1.add p2).add ((PolyBound.const 2).mul pW)).add (PolyBound.const 1)).eval n := by
          have h2w : wMid + wMid ≤ 2 * wMid := by omega
          rw [Nat.add_assoc (p1.eval n + p2.eval n) wMid wMid]
          exact poly_add (poly_add (poly_add (le_refl _) (le_refl _))
            (Nat.le_trans h2w (poly_mul (poly_const 2 n) (le_refl _)))) (poly_const 1 n)
        have hB : (p1.eval n + p2.eval n + wMid + wMid + 1) *
            (3 * pB1.eval n + 3 * pB2.eval n + 280 * coreC + 60) ≤
            ((((p1.add p2).add ((PolyBound.const 2).mul pW)).add (PolyBound.const 1)).mul
              ((((PolyBound.const 3).mul pB1).add ((PolyBound.const 3).mul pB2)).add
                (PolyBound.const (280 * coreC + 60)))).eval n := by
          rw [Nat.add_assoc _ (280 * coreC) 60]
          exact poly_mul hS (poly_add (poly_add (poly_mul (poly_const 3 n) (le_refl _))
            (poly_mul (poly_const 3 n) (le_refl _))) (poly_const (280 * coreC + 60) n))
        have hC := poly_mul (poly_add (le_refl wMid) (poly_const 1 n)) (poly_const (200 * coreC) n)
        have htot := poly_add (poly_add hA hB) (poly_add hC (poly_const (20 * coreC + 20) n))
        dsimp only [pBit, p1, p2, wMid, pW] at hA hB hC htot ⊢; generalize coreC = C at hA hB hC htot ⊢; omega)
        (EF0.retype _ dBit0 (by
          rw [hLOut 0]
          have hO0 : vecPadF (termOutOf spEq.2.2.2.1) 0 = fregeTop := hOne.1
          rw [hO0, vecPadF, dite_eq_left (by rw [hLen]; omega : 0 < (lenPoly (.leB : PV1Func false 2)).eval wMid)]
          rfl))
    | j + 1 => EF0.le (by
        have h1 := poly_const (20 * coreC + 20) n
        have h2 := poly_add_right (p := (pW.add (PolyBound.const 1)).mul (PolyBound.const (200 * coreC))) h1
        dsimp only [pBit]
        exact Nat.le_trans (by generalize coreC = C; omega : coreC ≤ 20 * coreC + 20)
          (Nat.le_trans h2 (PolyBound.le_eval_add_right _ _ n)))
        (EF0.retype _ (EF0.iffRefl hyps' FregeFormula.falsum) (by
          rw [hLOut (j + 1)]
          have hOj : vecPadF (termOutOf spEq.2.2.2.1) (j + 1) = FregeFormula.falsum := hOne.2 j
          rw [hOj]
          by_cases hj : j = 0
          · subst hj
            rw [vecPadF, dite_eq_left (by rw [hLen]; omega : 1 < (lenPoly (.leB : PV1Func false 2)).eval wMid)]
            exact congrArg (fregeIff · FregeFormula.falsum) spLeB.2.symm
          · rw [vecPadF_eq_falsum _ (by rw [hLen]; omega)]))
  let dRhs : EF0 hyps' (qfOutOf spImpl.2.2.2.1) (pRhs.eval n) := EF0.le (by
      have hm := poly_max (le_refl ((lenPoly tL.toFunc).eval n)) (le_refl ((lenPoly tR.toFunc).eval n))
      have h1 := poly_add (poly_mul hm (poly_add (le_refl (pBit.eval n)) (poly_const (4 * coreC) n)))
        (poly_const coreC n)
      have h2 := poly_add (poly_mul (poly_add hm (poly_const 1 n)) (poly_const (130 * coreC) n))
        (poly_const (coreC + 2) n)
      have htot := poly_add h1 h2
      dsimp only [pRhs, pM] at htot ⊢; generalize coreC = C at htot ⊢; omega)
      (EF0.iffMPR spEq.2.2.2.2 (EF0.vecEqFormula_of_padEq hBit))
  refine ef0_le_poly ?_ (EF0.iffMPR spImpl.2.2.2.2 (EF0.deduct dRhs))
  have htot := poly_add (poly_mul (poly_const 5 n) (le_refl (pRhs.eval n))) (poly_const (51 * coreC + 2) n)
  dsimp only [pTot] at htot ⊢; generalize coreC = C at htot ⊢; omega

private theorem ef_pv1EqAx_leBFalse {ctx : ℕ} (t₁ t₂ : PV1Term false ctx) :
    ∃ P : PolyBound, ∀ {M : ℕ} (n : ℕ) {hyps : List (FregeFormula M)}
      {inF inNeg : Fin (ctx * n) → FregeFormula M} {g : ℕ → FregeFormula M},
      HasGates hyps (qfCircuit n (.impl (.neg (.le t₁ t₂)) (.eq (.app .leB (vec2 t₁ t₂)) zeroTerm))).gates inF inNeg g →
      Nonempty (EF0 hyps
        (qfOutF n (.impl (.neg (.le t₁ t₂)) (.eq (.app .leB (vec2 t₁ t₂)) zeroTerm)) inF inNeg g)
        (P.eval n)) := by
  let tL : PV1Term false ctx := .app .leB (vec2 t₁ t₂)
  let tR : PV1Term false ctx := zeroTerm
  let p1 := lenPoly t₁.toFunc; let p2 := lenPoly t₂.toFunc
  let pW := maxPolyFin fun (i : Fin 2) => lenPoly (vec2 t₁ t₂ i).toFunc
  let pM := (lenPoly tL.toFunc).max (lenPoly tR.toFunc)
  let pB1 := ((funcSamePoly t₁.toFunc).add (p1.mul (PolyBound.const (5 * coreC)))).add (PolyBound.const (coreC + 5))
  let pB2 := ((funcSamePoly t₂.toFunc).add (p2.mul (PolyBound.const (5 * coreC)))).add (PolyBound.const (coreC + 5))
  let pBit := ((((p1.max p2).add (PolyBound.const 1)).mul (PolyBound.const (200 * coreC))).add
    ((((p1.add p2).add ((PolyBound.const 2).mul pW)).add (PolyBound.const 1)).mul
      ((((PolyBound.const 3).mul pB1).add ((PolyBound.const 3).mul pB2)).add
        (PolyBound.const (280 * coreC + 60))))).add
    (((pW.add (PolyBound.const 1)).mul (PolyBound.const (200 * coreC))).add (PolyBound.const (20 * coreC + 20)))
  let pRhs := ((pM.mul (pBit.add (PolyBound.const (4 * coreC)))).add (PolyBound.const coreC)).add
    (((pM.add (PolyBound.const 1)).mul (PolyBound.const (130 * coreC))).add (PolyBound.const (coreC + 2)))
  let pTot := ((PolyBound.const 5).mul pRhs).add (PolyBound.const (51 * coreC + 2))
  refine ⟨pTot, fun {M} n {hyps inF inNeg g} hQF => ?_⟩
  let spImpl := qfCircuit_hasGates n (.impl (.neg (.le t₁ t₂)) (.eq tL tR)) hQF
  let lhsF := qfOutOf spImpl.2.2.1
  let hyps' := lhsF :: hyps
  let hSub : ∀ ψ ∈ hyps, ψ ∈ hyps' := fun _ hψ => List.mem_cons_of_mem _ hψ
  let spNeg := qfCircuit_hasGates n (.neg (.le t₁ t₂)) (HasGates.weaken hSub spImpl.2.2.1)
  let spPrem := qfCircuit_hasGates n (.le t₁ t₂) spNeg.2.1
  let dPrem := EF0.mp (EF0.iffMP spNeg.2.2 (EF0.hyp hyps' lhsF List.mem_cons_self))
    (EF0.impContra (EF0.andElimR spPrem.2.2.2.2))
  let spEq := qfCircuit_hasGates n (.eq tL tR) (HasGates.weaken hSub spImpl.2.2.2.1)
  let spL := pv1FuncCircuit_hasGates (.comp .leB (fun (i : Fin 2) => (vec2 t₁ t₂ i).toFunc)) n spEq.2.2.1
  let wMid := pW.eval n
  let spLeB := pv1FuncCircuit_hasGates .leB wMid spL.2.2.1
  have hOut := (lenPoly (.leB : PV1Func false 2)).le_eval_comp pW n
  have hLen : (lenPoly (.leB : PV1Func false 2)).eval wMid = 2 := by simp only [lenPoly, PolyBound.eval_const]
  have h1Le : p1.eval n ≤ wMid := le_eval_maxPolyFin (fun (i : Fin 2) => lenPoly (vec2 t₁ t₂ i).toFunc) ⟨0, by decide⟩ n
  have h2Le : p2.eval n ≤ wMid := le_eval_maxPolyFin (fun (i : Fin 2) => lenPoly (vec2 t₁ t₂ i).toFunc) ⟨1, by decide⟩ n
  let dCongr := EF0.vecLeF_congr_wide (u₁ := termOutOf spPrem.2.2.1) (v₁ := termOutOf spPrem.2.2.2.1)
    (u₂ := argVecF (compInFOf spL) ⟨0, by decide⟩) (v₂ := argVecF (compInFOf spL) ⟨1, by decide⟩)
    (B₁ := pB1.eval n) (B₂ := pB2.eval n)
    (fun r _ => efSameTermToCompArg .leB _ ⟨0, by decide⟩ n spPrem.2.2.1 spL h1Le r)
    (fun r _ => efSameTermToCompArg .leB _ ⟨1, by decide⟩ n spPrem.2.2.2.1 spL h2Le r)
  let dCongr' := EF0.retype _ dCongr
    (congrArg (fregeIff _) (congrArg (vecLeF _ _) (Nat.max_self wMid)))
  let dNegLe := EF0.mp dPrem (EF0.impContra (EF0.andElimR dCongr'))
  let dBit0 := EF0.iffBotI (EF0.mp dNegLe (EF0.impContra (EF0.andElimL spLeB.1)))
  have hLOut : ∀ r : ℕ, vecPadF (termOutOf spEq.2.2.1) r =
      vecPadF (outVecF (pv1FuncCircuit .leB wMid) (compInFOf spL)
        (fun v => g (spImpl.2.1 + ctx * n + (spEq.1 + ctx * n + (spL.1.offG + v.val))))
        (fun idx => g (spImpl.2.1 + ctx * n + (spEq.1 + ctx * n + (spL.1.offG + 2 * wMid + idx))))) r :=
    fun r => vecPadF_eq_of_eq_pad (termOutOf spEq.2.2.1) _ spL.2.2.2 hOut r
  let hBit : ∀ r : ℕ, r < max ((lenPoly tL.toFunc).eval n) ((lenPoly tR.toFunc).eval n) →
      EF0 hyps' (fregeIff (vecPadF (termOutOf spEq.2.2.1) r)
        (vecPadF (termOutOf spEq.2.2.2.1) r)) (pBit.eval n) := fun r _ =>
    match r with
    | 0 => EF0.le (by
        have hA := poly_mul (poly_add (poly_max (le_refl (p1.eval n)) (le_refl (p2.eval n)))
          (poly_const 1 n)) (poly_const (200 * coreC) n)
        have hS : p1.eval n + p2.eval n + wMid + wMid + 1 ≤
            (((p1.add p2).add ((PolyBound.const 2).mul pW)).add (PolyBound.const 1)).eval n := by
          have h2w : wMid + wMid ≤ 2 * wMid := by omega
          rw [Nat.add_assoc (p1.eval n + p2.eval n) wMid wMid]
          exact poly_add (poly_add (poly_add (le_refl _) (le_refl _))
            (Nat.le_trans h2w (poly_mul (poly_const 2 n) (le_refl _)))) (poly_const 1 n)
        have hB : (p1.eval n + p2.eval n + wMid + wMid + 1) *
            (3 * pB1.eval n + 3 * pB2.eval n + 280 * coreC + 60) ≤
            ((((p1.add p2).add ((PolyBound.const 2).mul pW)).add (PolyBound.const 1)).mul
              ((((PolyBound.const 3).mul pB1).add ((PolyBound.const 3).mul pB2)).add
                (PolyBound.const (280 * coreC + 60)))).eval n := by
          rw [Nat.add_assoc _ (280 * coreC) 60]
          exact poly_mul hS (poly_add (poly_add (poly_mul (poly_const 3 n) (le_refl _))
            (poly_mul (poly_const 3 n) (le_refl _))) (poly_const (280 * coreC + 60) n))
        have hC := poly_mul (poly_add (le_refl wMid) (poly_const 1 n)) (poly_const (200 * coreC) n)
        have htot := poly_add (poly_add hA hB) (poly_add hC (poly_const (20 * coreC + 20) n))
        dsimp only [pBit, p1, p2, wMid, pW] at hA hB hC htot ⊢; generalize coreC = C at hA hB hC htot ⊢; omega)
        (EF0.retype _ dBit0 (by
          rw [hLOut 0]
          have hZ0 : vecPadF (termOutOf spEq.2.2.2.1) 0 = FregeFormula.falsum := zeroTerm_padBot n spEq.2.2.2.1 0
          rw [hZ0, vecPadF, dite_eq_left (by rw [hLen]; omega : 0 < (lenPoly (.leB : PV1Func false 2)).eval wMid)]
          rfl))
    | j + 1 => EF0.le (by
        have h1 := poly_const (20 * coreC + 20) n
        have h2 := poly_add_right (p := (pW.add (PolyBound.const 1)).mul (PolyBound.const (200 * coreC))) h1
        dsimp only [pBit]
        exact Nat.le_trans (by generalize coreC = C; omega : coreC ≤ 20 * coreC + 20)
          (Nat.le_trans h2 (PolyBound.le_eval_add_right _ _ n)))
        (EF0.retype _ (EF0.iffRefl hyps' FregeFormula.falsum) (by
          rw [hLOut (j + 1)]
          have hZj : vecPadF (termOutOf spEq.2.2.2.1) (j + 1) = FregeFormula.falsum :=
            zeroTerm_padBot n spEq.2.2.2.1 (j + 1)
          rw [hZj]
          by_cases hj : j = 0
          · subst hj
            rw [vecPadF, dite_eq_left (by rw [hLen]; omega : 1 < (lenPoly (.leB : PV1Func false 2)).eval wMid)]
            exact congrArg (fregeIff · FregeFormula.falsum) spLeB.2.symm
          · rw [vecPadF_eq_falsum _ (by rw [hLen]; omega)]))
  let dRhs : EF0 hyps' (qfOutOf spImpl.2.2.2.1) (pRhs.eval n) := EF0.le (by
      have hm := poly_max (le_refl ((lenPoly tL.toFunc).eval n)) (le_refl ((lenPoly tR.toFunc).eval n))
      have h1 := poly_add (poly_mul hm (poly_add (le_refl (pBit.eval n)) (poly_const (4 * coreC) n)))
        (poly_const coreC n)
      have h2 := poly_add (poly_mul (poly_add hm (poly_const 1 n)) (poly_const (130 * coreC) n))
        (poly_const (coreC + 2) n)
      have htot := poly_add h1 h2
      dsimp only [pRhs, pM] at htot ⊢; generalize coreC = C at htot ⊢; omega)
    (EF0.iffMPR spEq.2.2.2.2 (EF0.vecEqFormula_of_padEq hBit))
  refine ef0_le_poly ?_ (EF0.iffMPR spImpl.2.2.2.2 (EF0.deduct dRhs))
  have htot := poly_add (poly_mul (poly_const 5 n) (le_refl (pRhs.eval n))) (poly_const (51 * coreC + 2) n)
  dsimp only [pTot] at htot ⊢; generalize coreC = C at htot ⊢; omega

private theorem ef_pv1EqAx_compAx {ctx m k : ℕ} (gF : PV1Func false m)
    (hsF : Fin m → PV1Func false k) (args : Fin k → PV1Term false ctx) :
    ∃ P : PolyBound, ∀ {M : ℕ} (n : ℕ) {hyps : List (FregeFormula M)}
      {inF inNeg : Fin (ctx * n) → FregeFormula M} {g : ℕ → FregeFormula M},
      HasGates hyps (qfCircuit n (.eq (.app (.comp gF hsF) args)
        (.app gF (fun j => .app (hsF j) args)))).gates inF inNeg g →
      Nonempty (EF0 hyps (qfOutF n (.eq (.app (.comp gF hsF) args)
        (.app gF (fun j => .app (hsF j) args))) inF inNeg g) (P.eval n)) := by
  let tL : PV1Term false ctx := .app (.comp gF hsF) args
  let tR : PV1Term false ctx := .app gF (fun j => .app (hsF j) args)
  let pWa := maxPolyFin fun (i : Fin k) => lenPoly (args i).toFunc
  let pW1 := (maxPolyFin fun (j : Fin m) => lenPoly (hsF j)).comp pWa
  let pW2 := maxPolyFin fun (j : Fin m) => lenPoly (PV1Term.app (hsF j) args).toFunc
  let pWm := pW1.max pW2
  let pSameA := maxPolyFin fun (i : Fin k) => funcSamePoly (args i).toFunc
  let pArg := (pWa.mul ((pSameA.add (pWa.mul (PolyBound.const (5 * coreC)))).add
    (PolyBound.const (5 * coreC + 5)))).add (PolyBound.const coreC)
  let pHsCongr := maxPolyFin fun (j : Fin m) =>
    (((funcCongrSlope (hsF j)).comp pWa).mul pArg).add ((funcCongrBase (hsF j)).comp pWa)
  let pMidArg := (pWm.mul ((pHsCongr.add (pWm.mul (PolyBound.const (5 * coreC)))).add
    (PolyBound.const (5 * coreC + 5)))).add (PolyBound.const coreC)
  let pGCongr := (((funcCongrSlope gF).comp pWm).mul pMidArg).add ((funcCongrBase gF).comp pWm)
  let pM := ((lenPoly tL.toFunc).max (lenPoly tR.toFunc)).max ((lenPoly gF).comp pWm)
  let pTot := ((pM.mul ((pGCongr.add (pM.mul (PolyBound.const (5 * coreC)))).add
    (PolyBound.const (5 * coreC + 5)))).add (PolyBound.const coreC)).add
    (((pM.add (PolyBound.const 1)).mul (PolyBound.const (130 * coreC))).add
      (PolyBound.const (coreC + 2)))
  refine ⟨pTot, fun {M} n {hyps inF inNeg g} hQF => ?_⟩
  let spEq := qfCircuit_hasGates n (.eq tL tR) hQF
  let spL1 := pv1FuncCircuit_hasGates (.comp (.comp gF hsF) (fun (i : Fin k) => (args i).toFunc)) n spEq.2.2.1
  let wA := pWa.eval n
  let spL2 := pv1FuncCircuit_hasGates (.comp gF hsF) wA spL1.2.2.1
  let wM1 := (maxPolyFin fun (j : Fin m) => lenPoly (hsF j)).eval wA
  let spR1 := pv1FuncCircuit_hasGates (.comp gF (fun (j : Fin m) => (PV1Term.app (hsF j) args).toFunc)) n spEq.2.2.2.1
  let wM2 := pW2.eval n
  have hM1P : wM1 ≤ pWm.eval n := Nat.le_trans (poly_comp (le_refl wA)) (PolyBound.le_eval_max_left pW1 pW2 n)
  have hM2P : wM2 ≤ pWm.eval n := PolyBound.le_eval_max_right pW1 pW2 n
  let hMid : ∀ j : Fin m, EF0 hyps
      (vecEqFormula (argVecF (compInFOf spL2) j) (argVecF (compInFOf spR1) j)) (pMidArg.eval n) := fun j =>
    let spRj := pv1FuncCircuit_hasGates (.comp (hsF j) (fun (i : Fin k) => (args i).toFunc)) n (spR1.2.1 j)
    let hArgs : ∀ i : Fin k, EF0 hyps
        (vecEqFormula (argVecF (compInFOf spL1) i) (argVecF (compInFOf spRj) i)) (pArg.eval n) := fun i =>
      let dS := ef_func_same_inputs (args i).toFunc n (spL1.2.1 i) (spRj.2.1 i)
      have hiLe : (lenPoly (args i).toFunc).eval n ≤ wA :=
        le_eval_maxPolyFin (fun (r : Fin k) => lenPoly (args r).toFunc) i n
      have hSP := le_eval_maxPolyFin (fun (r : Fin k) => funcSamePoly (args r).toFunc) i n
      EF0.le (by
        rw [Nat.max_self, Nat.max_self, Nat.add_assoc _ (5 * coreC) 5]
        exact poly_add (poly_mul (le_refl wA) (poly_add (poly_add hSP
          (poly_mul hiLe (poly_const (5 * coreC) n))) (poly_const (5 * coreC + 5) n))) (poly_const coreC n))
        (efAlignedVecEqCongr dS
          (fun r => by
            dsimp only [compInFOf]; rw [argVecF_packVecsF_fun]; exact vecPadF_eq_of_eq_pad _ _ (fun _ => rfl) hiLe r)
          (fun r => by
            dsimp only [compInFOf]; rw [argVecF_packVecsF_fun]
            exact vecPadF_eq_of_eq_pad _ _ (fun _ => rfl) hiLe r))
    let dH := ef_func_congr (hsF j) wA wA (spL2.2.1 j) spRj.2.2.1 hArgs
    have hj1 : (lenPoly (hsF j)).eval wA ≤ wM1 := le_eval_maxPolyFin (fun (r : Fin m) => lenPoly (hsF r)) j wA
    have hjOut : (lenPoly (hsF j)).eval wA ≤ (lenPoly (PV1Term.app (hsF j) args).toFunc).eval n :=
      (lenPoly (hsF j)).le_eval_comp pWa n
    have hj2 : (lenPoly (PV1Term.app (hsF j) args).toFunc).eval n ≤ wM2 :=
      le_eval_maxPolyFin (fun (r : Fin m) => lenPoly (PV1Term.app (hsF r) args).toFunc) j n
    EF0.le (by
      rw [Nat.max_self, Nat.max_self]
      have hm1 : max wM1 wM2 ≤ pWm.eval n := Nat.max_le.2 ⟨hM1P, hM2P⟩
      have hhj : (lenPoly (hsF j)).eval wA ≤ pWm.eval n := Nat.le_trans hj1 hM1P
      have hCongrP : (funcCongrSlope (hsF j)).eval wA * pArg.eval n +
          (funcCongrBase (hsF j)).eval wA ≤ pHsCongr.eval n :=
        Nat.le_trans (poly_add (poly_mul (poly_comp (le_refl wA)) (le_refl _)) (poly_comp (le_refl wA)))
          (le_eval_maxPolyFin (fun (j' : Fin m) =>
            (((funcCongrSlope (hsF j')).comp pWa).mul pArg).add ((funcCongrBase (hsF j')).comp pWa)) j n)
      rw [Nat.add_assoc _ (5 * coreC) 5]
      exact poly_add (poly_mul hm1 (poly_add (poly_add hCongrP
        (poly_mul hhj (poly_const (5 * coreC) n))) (poly_const (5 * coreC + 5) n))) (poly_const coreC n))
      (efAlignedVecEqCongr dH
        (fun r => by
          dsimp only [compInFOf]; rw [argVecF_packVecsF_fun]; exact vecPadF_eq_of_eq_pad _ _ (fun _ => rfl) hj1 r)
        (fun r => by
          dsimp only [compInFOf]; rw [argVecF_packVecsF_fun, vecPadF_eq_of_eq_pad _ _ (fun _ => rfl) hj2 r]
          dsimp only [PV1Term.toFunc]; exact vecPadF_eq_of_eq_pad _ _ spRj.2.2.2 hjOut r))
  let dG := ef_func_congr gF wM1 wM2 spL2.2.2.1 spR1.2.2.1 hMid
  have hLOut1 : (lenPoly gF).eval wM1 ≤ (lenPoly (.comp gF hsF)).eval wA := (lenPoly gF).le_eval_comp _ wA
  have hLOut2 : (lenPoly (.comp gF hsF)).eval wA ≤ (lenPoly tL.toFunc).eval n :=
    (lenPoly (.comp gF hsF)).le_eval_comp pWa n
  have hROut : (lenPoly gF).eval wM2 ≤ (lenPoly tR.toFunc).eval n := (lenPoly gF).le_eval_comp pW2 n
  let dAl := efAlignedVecEqCongr (b₁ := termOutOf spEq.2.2.1) (b₂ := termOutOf spEq.2.2.2.1) dG
    (fun r => by
      dsimp only [termOutOf, termOutF, tL, PV1Term.toFunc]
      rw [vecPadF_eq_of_eq_pad _ _ spL1.2.2.2 hLOut2 r]
      exact vecPadF_eq_of_eq_pad _ _ spL2.2.2.2 hLOut1 r)
    (fun r => by
      dsimp only [termOutOf, termOutF, tR, PV1Term.toFunc]
      exact vecPadF_eq_of_eq_pad _ _ spR1.2.2.2 hROut r)
  refine ef0_le_poly ?_ (EF0.iffMPR spEq.2.2.2.2 dAl)
  have hmLR : max ((lenPoly tL.toFunc).eval n) ((lenPoly tR.toFunc).eval n) ≤ pM.eval n :=
    Nat.le_trans (poly_max (le_refl _) (le_refl _)) (PolyBound.le_eval_max_left _ _ n)
  have hmW : max wM1 wM2 ≤ pWm.eval n := Nat.max_le.2 ⟨hM1P, hM2P⟩
  have hmG : max ((lenPoly gF).eval wM1) ((lenPoly gF).eval wM2) ≤ pM.eval n :=
    Nat.le_trans (Nat.max_le.2 ⟨poly_comp hM1P, poly_comp hM2P⟩)
      (PolyBound.le_eval_max_right _ _ n)
  have hGP : (funcCongrSlope gF).eval (max wM1 wM2) * pMidArg.eval n +
      (funcCongrBase gF).eval (max wM1 wM2) ≤ pGCongr.eval n :=
    poly_add (poly_mul (poly_comp hmW) (le_refl _)) (poly_comp hmW)
  have h1 := poly_add (poly_mul hmLR (poly_add (poly_add hGP
      (poly_mul hmG (poly_const (5 * coreC) n))) (poly_const (5 * coreC + 5) n)))
      (poly_const coreC n)
  have h2 := poly_add (poly_mul (poly_add hmLR (poly_const 1 n)) (poly_const (130 * coreC) n))
    (poly_const (coreC + 2) n)
  have htot := poly_add h1 h2
  rw [Nat.add_assoc _ (5 * coreC) 5]
  dsimp only [pTot] at htot ⊢; generalize coreC = C at htot ⊢; omega

private theorem ef_pv1EqAx_lrnBase {ctx k : ℕ} (base : PV1Func false k)
    (step0 step1 : PV1Func false (k + 2)) (bound : PV1Func false (k + 1))
    (ys : Fin k → PV1Term false ctx) :
    ∃ P : PolyBound, ∀ {M : ℕ} (n : ℕ) {hyps : List (FregeFormula M)}
      {inF inNeg : Fin (ctx * n) → FregeFormula M} {g : ℕ → FregeFormula M},
      HasGates hyps (qfCircuit n (.eq (.app (.lrn base step0 step1 bound)
        (Fin.cases zeroTerm ys)) (.app base ys))).gates inF inNeg g →
      Nonempty (EF0 hyps (qfOutF n (.eq (.app (.lrn base step0 step1 bound)
        (Fin.cases zeroTerm ys)) (.app base ys)) inF inNeg g) (P.eval n)) := by
  let tL : PV1Term false ctx := .app (.lrn base step0 step1 bound) (Fin.cases zeroTerm ys)
  let tR : PV1Term false ctx := .app base ys
  let pW1 := maxPolyFin fun (i : Fin (k + 1)) =>
    lenPoly (Fin.cases (motive := fun _ => PV1Term false ctx) zeroTerm ys i).toFunc
  let pW2 := maxPolyFin fun (i : Fin k) => lenPoly (ys i).toFunc
  let pW := pW1.max pW2
  let pOut := (((lenPoly base).max (lenPoly bound)).comp pW).max ((lenPoly tL.toFunc).max (lenPoly tR.toFunc))
  let pSameY := maxPolyFin fun (i : Fin k) => funcSamePoly (ys i).toFunc
  let pArg := (pW.mul ((pSameY.add (pW.mul (PolyBound.const (5 * coreC)))).add (PolyBound.const (5 * coreC + 5)))).add
    (PolyBound.const coreC)
  let pBCongr := (((funcCongrSlope base).comp pW).mul pArg).add ((funcCongrBase base).comp pW)
  let pNz := ((pW.add (PolyBound.const 1)).mul (PolyBound.const (96 * coreC + 15))).add (PolyBound.const (coreC + 1))
  let pZero := (pOut.mul ((pNz.add ((pW.add (PolyBound.const 1)).mul (PolyBound.const (25 * coreC)))).add
    (PolyBound.const (64 * coreC + 10)))).add (PolyBound.const coreC)
  let pBaseAl := (pOut.mul ((pBCongr.add (pOut.mul (PolyBound.const (5 * coreC)))).add
    (PolyBound.const (5 * coreC + 5)))).add (PolyBound.const coreC)
  let pTr := ((pZero.add pBaseAl).add ((((PolyBound.const 3).mul pOut).add
    (PolyBound.const 1)).mul (PolyBound.const (420 * coreC)))).add (PolyBound.const 2)
  let pFinal := (pOut.mul ((pTr.add (pOut.mul (PolyBound.const (5 * coreC)))).add
    (PolyBound.const (5 * coreC + 5)))).add (PolyBound.const coreC)
  let pTot := pFinal.add (((pOut.add (PolyBound.const 1)).mul (PolyBound.const (130 * coreC))).add
    (PolyBound.const (coreC + 2)))
  refine ⟨pTot, fun {M} n {hyps inF inNeg g} hQF => ?_⟩
  let spEq := qfCircuit_hasGates n (.eq tL tR) hQF
  let spL := pv1FuncCircuit_hasGates (.comp (.lrn base step0 step1 bound) (fun (i : Fin (k + 1)) =>
    (Fin.cases (motive := fun _ => PV1Term false ctx) zeroTerm ys i).toFunc)) n spEq.2.2.1
  let w1 := pW1.eval n
  let spLrn := pv1FuncCircuit_hasGates (.lrn base step0 step1 bound) w1 spL.2.2.1
  let spR := pv1FuncCircuit_hasGates (.comp base (fun (i : Fin k) => (ys i).toFunc)) n spEq.2.2.2.1
  let w2 := pW2.eval n
  have hw1P : w1 ≤ pW.eval n := PolyBound.le_eval_max_left pW1 pW2 n
  have hw2P : w2 ≤ pW.eval n := PolyBound.le_eval_max_right pW1 pW2 n
  let Wout := ((lenPoly base).max (lenPoly bound)).eval w1
  have hWoutP : Wout ≤ pOut.eval n := Nat.le_trans (poly_comp hw1P) (PolyBound.le_eval_max_left _ _ n)
  have hzLe : (lenPoly (zeroTerm (b := false) (ctx := ctx)).toFunc).eval n ≤ w1 := le_eval_maxPolyFin
    (fun (i : Fin (k + 1)) => lenPoly (Fin.cases (motive := fun _ => PV1Term false ctx) zeroTerm ys i).toFunc)
    ⟨0, Nat.succ_pos k⟩ n
  let xF := argVecF (compInFOf spL) ⟨0, Nat.succ_pos k⟩
  have hxBot : ∀ r : ℕ, vecPadF xF r = FregeFormula.falsum := fun r => by
    dsimp only [xF, compInFOf]; rw [argVecF_packVecsF_fun]
    exact (vecPadF_trunc _ hzLe r).trans (zeroTerm_padBot n (spL.2.1 ⟨0, Nat.succ_pos k⟩) r)
  let hZeroAll : ∀ i : Fin w1, i.val < w1 →
      EF0 hyps (vecDisjF (shiftVecF xF (w1 - (i.val + 1))) w1).neg (pNz.eval n) := fun i _ =>
    EF0.le (by
      rw [Nat.add_assoc _ coreC 1]
      exact poly_add (poly_mul (poly_add hw1P (poly_const 1 n)) (poly_const (96 * coreC + 15) n))
        (poly_const (coreC + 1) n))
      (efVecDisjF_of_allBot _ (fun r => by rw [vecPadF_shiftVecF]; split <;> [exact hxBot _; rfl]))
  let stageF : Fin (w1 + 1) → Fin Wout → FregeFormula M := fun s r => wireFormula (compInFOf spL)
    (fun v => g (spEq.1 + ctx * n + (spL.1.offG + v.val)))
    (fun idx => g (spEq.1 + ctx * n + (spL.1.offG + (k + 1) * w1 + idx))) (spLrn.1.stageValWires s r)
  let dZero : EF0 hyps (vecEqFormula (stageF ⟨w1, Nat.lt_succ_self w1⟩) (stageF 0))
      (Wout * (pNz.eval n + (w1 + 1) * (25 * coreC) + 64 * coreC + 10) + coreC) :=
    efLrnZeroStages (stageF := stageF) (B_nz := pNz.eval n) spLrn.2.2.2.2 w1 (le_refl w1) hZeroAll
  have hZeroP : Wout * (pNz.eval n + (w1 + 1) * (25 * coreC) + 64 * coreC + 10) + coreC ≤ pZero.eval n := by
    rw [Nat.add_assoc _ (64 * coreC) 10]
    exact poly_add (poly_mul hWoutP (poly_add (poly_add (le_refl (pNz.eval n))
      (poly_mul (poly_add hw1P (poly_const 1 n)) (poly_const (25 * coreC) n)))
      (poly_const (64 * coreC + 10) n))) (poly_const coreC n)
  let hYArgs : ∀ i : Fin k, EF0 hyps
      (vecEqFormula (argVecF (packVecsF fun (j : Fin k) => argVecF (compInFOf spL) j.succ) i)
        (argVecF (compInFOf spR) i)) (pArg.eval n) := fun i =>
    let dS := ef_func_same_inputs (ys i).toFunc n (spL.2.1 i.succ) (spR.2.1 i)
    have h1 : (lenPoly (ys i).toFunc).eval n ≤ w1 := le_eval_maxPolyFin
      (fun (j : Fin (k + 1)) => lenPoly (Fin.cases (motive := fun _ => PV1Term false ctx) zeroTerm ys j).toFunc)
      i.succ n
    have h2 : (lenPoly (ys i).toFunc).eval n ≤ w2 := le_eval_maxPolyFin (fun (j : Fin k) => lenPoly (ys j).toFunc) i n
    have hSP := le_eval_maxPolyFin (fun (j : Fin k) => funcSamePoly (ys j).toFunc) i n
    EF0.le (by
      have hm1 : max w1 w2 ≤ pW.eval n := Nat.max_le.2 ⟨hw1P, hw2P⟩
      have hm2 : (lenPoly (ys i).toFunc).eval n ≤ pW.eval n := Nat.le_trans h1 hw1P
      rw [Nat.max_self, Nat.add_assoc _ (5 * coreC) 5]
      exact poly_add (poly_mul hm1 (poly_add (poly_add hSP
        (poly_mul hm2 (poly_const (5 * coreC) n))) (poly_const (5 * coreC + 5) n))) (poly_const coreC n))
      (efAlignedVecEqCongr dS
        (fun r => by
          dsimp only [compInFOf]; rw [argVecF_packVecsF_fun, argVecF_packVecsF_fun]
          exact vecPadF_eq_of_eq_pad _ _ (fun _ => rfl) h1 r)
        (fun r => by
          dsimp only [compInFOf]; rw [argVecF_packVecsF_fun]; exact vecPadF_eq_of_eq_pad _ _ (fun _ => rfl) h2 r))
  let dBaseRaw := ef_func_congr base w1 w2 spLrn.2.1 spR.2.2.1 hYArgs
  have hROut : (lenPoly base).eval w2 ≤ (lenPoly tR.toFunc).eval n := (lenPoly base).le_eval_comp pW2 n
  have hLOut : Wout ≤ (lenPoly tL.toFunc).eval n := ((lenPoly base).max (lenPoly bound)).le_eval_comp pW1 n
  have hRP : (lenPoly tR.toFunc).eval n ≤ pOut.eval n :=
    Nat.le_trans (PolyBound.le_eval_max_right _ _ n) (PolyBound.le_eval_max_right _ _ n)
  have hLP : (lenPoly tL.toFunc).eval n ≤ pOut.eval n :=
    Nat.le_trans (PolyBound.le_eval_max_left _ _ n) (PolyBound.le_eval_max_right _ _ n)
  let dBaseAl : EF0 hyps (vecEqFormula (stageF 0) (termOutOf spEq.2.2.2.1)) (pBaseAl.eval n) :=
    EF0.le (by
      have hmW : max w1 w2 ≤ pW.eval n := Nat.max_le.2 ⟨hw1P, hw2P⟩
      have hBP : (funcCongrSlope base).eval (max w1 w2) * pArg.eval n +
          (funcCongrBase base).eval (max w1 w2) ≤ pBCongr.eval n :=
        poly_add (poly_mul (poly_comp hmW) (le_refl _)) (poly_comp hmW)
      have hm1 : max Wout ((lenPoly tR.toFunc).eval n) ≤ pOut.eval n := Nat.max_le.2 ⟨hWoutP, hRP⟩
      have hm2 : max ((lenPoly base).eval w1) ((lenPoly base).eval w2) ≤ pOut.eval n :=
        Nat.max_le.2 ⟨Nat.le_trans (PolyBound.le_eval_max_left _ _ w1) hWoutP, Nat.le_trans hROut hRP⟩
      rw [Nat.add_assoc _ (5 * coreC) 5]
      exact poly_add (poly_mul hm1 (poly_add (poly_add hBP
        (poly_mul hm2 (poly_const (5 * coreC) n))) (poly_const (5 * coreC + 5) n))) (poly_const coreC n))
      (efAlignedVecEqCongr (b₁ := stageF 0) (b₂ := termOutOf spEq.2.2.2.1) dBaseRaw
        (vecPadF_eq_of_eq_pad _ _ spLrn.2.2.1 (PolyBound.le_eval_max_left _ _ w1))
        (fun r => by
          dsimp only [termOutOf, termOutF, tR, PV1Term.toFunc]; exact vecPadF_eq_of_eq_pad _ _ spR.2.2.2 hROut r))
  let dTr := EF0.mp dBaseAl (EF0.mp (EF0.le hZeroP dZero) (EF0.vecEqFormula_trans hyps _ _ _))
  have hTrP : pZero.eval n + pBaseAl.eval n + (Wout + Wout + (lenPoly tR.toFunc).eval n + 1) * (420 * coreC) + 2 ≤
      pTr.eval n := by
    have h3 : Wout + Wout + (lenPoly tR.toFunc).eval n ≤ 3 * pOut.eval n := by omega
    have hsum := poly_add (Nat.le_trans h3 (poly_mul (poly_const 3 n) (le_refl _))) (poly_const 1 n)
    have htot := poly_add (poly_add (poly_add (le_refl (pZero.eval n)) (le_refl (pBaseAl.eval n)))
      (poly_mul hsum (poly_const (420 * coreC) n))) (poly_const 2 n)
    dsimp only [pTr] at htot ⊢; generalize coreC = C at htot ⊢; omega
  let dFinal := efAlignedVecEqCongr (b₁ := termOutOf spEq.2.2.1) (b₂ := termOutOf spEq.2.2.2.1)
    (EF0.le (Nat.le_trans (by generalize coreC = C; omega) hTrP) dTr)
    (fun r => by
      dsimp only [termOutOf, termOutF, tL, PV1Term.toFunc]
      rw [vecPadF_eq_of_eq_pad _ _ spL.2.2.2 hLOut r]
      by_cases hr : r < Wout
      · rw [vecPadF_of_lt _ (show r < (lenPoly (.lrn base step0 step1 bound)).eval w1 from hr), vecPadF_of_lt _ hr]
        exact (spLrn.2.2.2.1 ⟨r, hr⟩).symm
      · exact (vecPadF_eq_falsum _ (Nat.le_of_not_lt hr)).trans (vecPadF_eq_falsum _ (Nat.le_of_not_lt hr)).symm)
    (fun _ => rfl)
  refine ef0_le_poly ?_ (EF0.iffMPR spEq.2.2.2.2 dFinal)
  have hm1 : max ((lenPoly tL.toFunc).eval n) ((lenPoly tR.toFunc).eval n) ≤ pOut.eval n :=
    Nat.max_le.2 ⟨hLP, hRP⟩
  have hm2 : max Wout ((lenPoly tR.toFunc).eval n) ≤ pOut.eval n := Nat.max_le.2 ⟨hWoutP, hRP⟩
  have hF := poly_add (poly_mul hm1 (poly_add (poly_add (le_refl (pTr.eval n))
      (poly_mul hm2 (poly_const (5 * coreC) n))) (poly_const (5 * coreC + 5) n)))
      (poly_const coreC n)
  have hEqB := poly_add (poly_mul (poly_add hm1 (poly_const 1 n)) (poly_const (130 * coreC) n))
    (poly_const (coreC + 2) n)
  have htot := poly_add hF hEqB
  rw [Nat.add_assoc _ (5 * coreC) 5]
  dsimp only [pTot, pFinal] at htot ⊢; generalize coreC = C at htot ⊢; omega

private theorem ef_pv1EqAx_condZero {ctx : ℕ} (t e : PV1Term false ctx) :
    ∃ P : PolyBound, ∀ {M : ℕ} (n : ℕ) {hyps : List (FregeFormula M)}
      {inF inNeg : Fin (ctx * n) → FregeFormula M} {g : ℕ → FregeFormula M},
      HasGates hyps (qfCircuit n (.eq (condTerm zeroTerm t e) e)).gates inF inNeg g →
      Nonempty (EF0 hyps (qfOutF n (.eq (condTerm zeroTerm t e) e) inF inNeg g) (P.eval n)) := by
  let tL : PV1Term false ctx := condTerm zeroTerm t e
  let pW := maxPolyFin fun (i : Fin 3) =>
    lenPoly (vec3 (zeroTerm (b := false) (ctx := ctx)) t e i).toFunc
  let pM := (lenPoly tL.toFunc).max (lenPoly e.toFunc)
  let pS := funcSamePoly e.toFunc
  let pBit := (((pW.add (PolyBound.const 6)).mul (PolyBound.const (75 * coreC))).add
    ((pW.add (PolyBound.const 1)).mul (PolyBound.const (96 * coreC + 15)))).add
    ((pS.add (pM.mul (PolyBound.const (5 * coreC)))).add (PolyBound.const (20 * coreC + 20)))
  let pTot := ((pM.mul (pBit.add (PolyBound.const (4 * coreC)))).add (PolyBound.const coreC)).add
    (((pM.add (PolyBound.const 1)).mul (PolyBound.const (130 * coreC))).add
      (PolyBound.const (coreC + 2)))
  refine ⟨pTot, fun {M} n {hyps inF inNeg g} hQF => ?_⟩
  let spEq := qfCircuit_hasGates n (.eq tL e) hQF
  let spL := pv1FuncCircuit_hasGates
    (.comp .cond (fun (i : Fin 3) => (vec3 zeroTerm t e i).toFunc)) n spEq.2.2.1
  let wMid := pW.eval n
  let spC := pv1FuncCircuit_hasGates .cond wMid spL.2.2.1
  have hOut := (lenPoly (.cond : PV1Func false 3)).le_eval_comp pW n
  have hCLen : (lenPoly (.cond : PV1Func false 3)).eval wMid = wMid + 1 := by
    simp only [lenPoly, PolyBound.eval_id]
  have hzLen : (lenPoly (zeroTerm (b := false) (ctx := ctx)).toFunc).eval n ≤ wMid :=
    le_eval_maxPolyFin (fun (i : Fin 3) => lenPoly (vec3 zeroTerm t e i).toFunc) ⟨0, by decide⟩ n
  have heLen : (lenPoly e.toFunc).eval n ≤ wMid :=
    le_eval_maxPolyFin (fun (i : Fin 3) => lenPoly (vec3 zeroTerm t e i).toFunc) ⟨2, by decide⟩ n
  let hs0 := argVecF (compInFOf spL) ⟨0, by decide⟩
  have h0Bot : ∀ r : ℕ, vecPadF hs0 r = FregeFormula.falsum := fun r => by
    dsimp only [hs0, compInFOf]
    rw [argVecF_packVecsF_fun]
    exact (vecPadF_trunc _ hzLen r).trans (zeroTerm_padBot n (spL.2.1 ⟨0, by decide⟩) r)
  let dDisj0 := efVecDisjF_of_allBot (hyps := hyps) hs0 h0Bot
  let dSameE := ef_func_same_inputs e.toFunc n (spL.2.1 ⟨2, by decide⟩) spEq.2.2.2.1
  let hBit : ∀ r : ℕ, r < max ((lenPoly tL.toFunc).eval n) ((lenPoly e.toFunc).eval n) →
      EF0 hyps (fregeIff (vecPadF (termOutOf spEq.2.2.1) r)
        (vecPadF (termOutOf spEq.2.2.2.1) r)) (pBit.eval n) := fun r _ => by
    have hOuter := vecPadF_eq_of_eq_pad (termOutOf spEq.2.2.1) _ spL.2.2.2 hOut r
    have hESame := EF0.vecEqFormula_to_padEq dSameE r
    have hESameP : pS.eval n + max ((lenPoly e.toFunc).eval n) ((lenPoly e.toFunc).eval n) *
          (5 * coreC) + 20 * coreC + 20 ≤
        ((pS.add (pM.mul (PolyBound.const (5 * coreC)))).add
          (PolyBound.const (20 * coreC + 20))).eval n := by
      rw [Nat.max_self]
      have h1 := poly_add (poly_add (le_refl (pS.eval n))
        (poly_mul (PolyBound.le_eval_max_right (lenPoly tL.toFunc) (lenPoly e.toFunc) n)
          (poly_const (5 * coreC) n))) (poly_const (20 * coreC + 20) n)
      dsimp only [pM]; generalize coreC = C at h1 ⊢; omega
    by_cases hr : r < wMid
    · have hrC : r < (lenPoly (.cond : PV1Func false 3)).eval wMid := by rw [hCLen]; omega
      let d1 : EF0 hyps (fregeIff (vecPadF (termOutOf spEq.2.2.1) r)
          (muxF (vecDisjF hs0 wMid) (argVecF (compInFOf spL) ⟨1, by decide⟩ ⟨r, hr⟩)
            (vecPadF (termOutOf (spL.2.1 ⟨2, by decide⟩)) r)))
          ((wMid + 6) * (75 * coreC)) :=
        EF0.retype _ (spC ⟨r, hrC⟩) (by
          rw [hOuter, vecPadF, dite_eq_left hrC, dite_eq_left hr]
          exact congrArg (fregeIff _) (congrArg (muxF (vecDisjF hs0 wMid) _) (by
            dsimp only [compInFOf, termOutOf, termOutF]; rw [argVecF_packVecsF])))
      let d2 := EF0.iffTrans d1 (EF0.muxFalse _ _ dDisj0)
      let d3 := EF0.iffTrans d2 hESame
      refine EF0.le ?_ d3
      have hA := poly_mul (poly_add (le_refl wMid) (poly_const 6 n)) (poly_const (75 * coreC) n)
      have hB := poly_mul (poly_add (le_refl wMid) (poly_const 1 n))
        (poly_const (96 * coreC + 15) n)
      have htot2 := poly_add (poly_add hA hB)
        (le_refl (((pS.add (pM.mul (PolyBound.const (5 * coreC)))).add
          (PolyBound.const (20 * coreC + 20))).eval n))
      dsimp only [pBit, pS, wMid, pW] at hESameP hA hB htot2 ⊢
      generalize coreC = C at hESameP hA hB htot2 ⊢; omega
    · have hge : wMid ≤ r := Nat.le_of_not_lt hr
      have hgeE : (lenPoly e.toFunc).eval n ≤ r := Nat.le_trans heLen hge
      by_cases hrC : r < (lenPoly (.cond : PV1Func false 3)).eval wMid
      · have d1 : EF0 hyps (fregeIff (vecPadF (termOutOf spEq.2.2.1) r)
            (vecPadF (termOutOf spEq.2.2.2.1) r)) ((wMid + 6) * (75 * coreC)) :=
          EF0.retype _ (spC ⟨r, hrC⟩) (by
            rw [hOuter, vecPadF, dite_eq_left hrC, dite_eq_right hr, vecPadF_eq_falsum _ hgeE])
        refine EF0.le ?_ d1
        have hA := poly_mul (poly_add (le_refl wMid) (poly_const 6 n))
          (poly_const (75 * coreC) n)
        exact poly_add_left (poly_add_left hA)
      · refine EF0.le ?_ (EF0.retype _ (EF0.iffRefl hyps FregeFormula.falsum) (by
          rw [hOuter, vecPadF_eq_falsum _ (Nat.le_of_not_lt hrC),
            vecPadF_eq_falsum _ hgeE]))
        have h1 := poly_const (20 * coreC + 20) n
        have h2 := poly_add_right (p := pS.add (pM.mul (PolyBound.const (5 * coreC)))) h1
        have h3 := poly_add_right
          (p := ((pW.add (PolyBound.const 6)).mul (PolyBound.const (75 * coreC))).add
            ((pW.add (PolyBound.const 1)).mul (PolyBound.const (96 * coreC + 15)))) h2
        dsimp only [pBit] at h3 ⊢; generalize coreC = C at h3 ⊢; omega
  refine ef0_le_poly ?_ (EF0.iffMPR spEq.2.2.2.2 (EF0.vecEqFormula_of_padEq hBit))
  have hm := poly_max (le_refl ((lenPoly tL.toFunc).eval n))
    (le_refl ((lenPoly e.toFunc).eval n))
  have h1 := poly_add (poly_mul hm (poly_add (le_refl (pBit.eval n)) (poly_const (4 * coreC) n)))
    (poly_const coreC n)
  have h2 := poly_add (poly_mul (poly_add hm (poly_const 1 n)) (poly_const (130 * coreC) n))
    (poly_const (coreC + 2) n)
  have htot := poly_add h1 h2
  dsimp only [pTot, pM] at htot ⊢; generalize coreC = C at htot ⊢; omega

private theorem ef_pv1EqAx_condNz {ctx : ℕ} (c t e : PV1Term false ctx) :
    ∃ P : PolyBound, ∀ {M : ℕ} (n : ℕ) {hyps : List (FregeFormula M)}
      {inF inNeg : Fin (ctx * n) → FregeFormula M} {g : ℕ → FregeFormula M},
      HasGates hyps (qfCircuit n (.impl (.neg (.eq c zeroTerm))
        (.eq (condTerm c t e) t))).gates inF inNeg g →
      Nonempty (EF0 hyps (qfOutF n (.impl (.neg (.eq c zeroTerm))
        (.eq (condTerm c t e) t)) inF inNeg g) (P.eval n)) := by
  let tL : PV1Term false ctx := condTerm c t e
  let pLc := lenPoly c.toFunc
  let pW := maxPolyFin fun (i : Fin 3) => lenPoly (vec3 c t e i).toFunc
  let pM := (lenPoly tL.toFunc).max (lenPoly t.toFunc)
  let pSc := funcSamePoly c.toFunc
  let pSt := funcSamePoly t.toFunc
  let pCbit := (pSc.add (pLc.mul (PolyBound.const (5 * coreC)))).add (PolyBound.const (coreC + 5))
  obtain ⟨pNzC, hNzCEx⟩ := efNzTerm_to_vecDisjF c pW pCbit
  let pBit := (((pW.add (PolyBound.const 6)).mul (PolyBound.const (75 * coreC))).add pNzC).add
    ((pSt.add (pM.mul (PolyBound.const (5 * coreC)))).add (PolyBound.const (20 * coreC + 20)))
  let pRhs := ((pM.mul (pBit.add (PolyBound.const (4 * coreC)))).add (PolyBound.const coreC)).add
    (((pM.add (PolyBound.const 1)).mul (PolyBound.const (130 * coreC))).add
      (PolyBound.const (coreC + 2)))
  let pTot := ((PolyBound.const 5).mul pRhs).add (PolyBound.const (51 * coreC + 2))
  refine ⟨pTot, fun {M} n {hyps inF inNeg g} hQF => ?_⟩
  let spImpl := qfCircuit_hasGates n (.impl (.neg (.eq c zeroTerm)) (.eq tL t)) hQF
  let lhsF := qfOutOf spImpl.2.2.1
  let hyps' := lhsF :: hyps
  let hSub : ∀ ψ ∈ hyps, ψ ∈ hyps' := fun _ hψ => List.mem_cons_of_mem _ hψ
  let hNegG := HasGates.weaken hSub spImpl.2.2.1
  let spNeg := qfCircuit_hasGates n (.neg (.eq c zeroTerm)) hNegG
  let spEqZ := qfCircuit_hasGates n (.eq c zeroTerm) spNeg.2.1
  let spEq := qfCircuit_hasGates n (.eq tL t) (HasGates.weaken hSub spImpl.2.2.2.1)
  let spL := pv1FuncCircuit_hasGates
    (.comp .cond (fun (i : Fin 3) => (vec3 c t e i).toFunc)) n spEq.2.2.1
  let wMid := pW.eval n
  let spC := pv1FuncCircuit_hasGates .cond wMid spL.2.2.1
  have hOut := (lenPoly (.cond : PV1Func false 3)).le_eval_comp pW n
  have hCLen : (lenPoly (.cond : PV1Func false 3)).eval wMid = wMid + 1 := by
    simp only [lenPoly, PolyBound.eval_id]
  have hcLen : (lenPoly c.toFunc).eval n ≤ wMid :=
    le_eval_maxPolyFin (fun (i : Fin 3) => lenPoly (vec3 c t e i).toFunc) ⟨0, by decide⟩ n
  have htLen : (lenPoly t.toFunc).eval n ≤ wMid :=
    le_eval_maxPolyFin (fun (i : Fin 3) => lenPoly (vec3 c t e i).toFunc) ⟨1, by decide⟩ n
  let hs0 := argVecF (compInFOf spL) ⟨0, by decide⟩
  obtain ⟨dNzC⟩ := hNzCEx n hs0 hNegG (le_refl _)
    (EF0.hyp hyps' lhsF List.mem_cons_self) (by have hc := coreC_ge; omega) fun r =>
      efSameTermToCompArg .cond _ ⟨0, by decide⟩ n spEqZ.2.2.1 spL hcLen r
  let dSameT := ef_func_same_inputs t.toFunc n (spL.2.1 ⟨1, by decide⟩) spEq.2.2.2.1
  let hBit : ∀ r : ℕ, r < max ((lenPoly tL.toFunc).eval n) ((lenPoly t.toFunc).eval n) →
      EF0 hyps' (fregeIff (vecPadF (termOutOf spEq.2.2.1) r)
        (vecPadF (termOutOf spEq.2.2.2.1) r)) (pBit.eval n) := fun r _ => by
    have hOuter := vecPadF_eq_of_eq_pad (termOutOf spEq.2.2.1) _ spL.2.2.2 hOut r
    have hTSame := EF0.vecEqFormula_to_padEq dSameT r
    have hTSameP : pSt.eval n + max ((lenPoly t.toFunc).eval n) ((lenPoly t.toFunc).eval n) *
          (5 * coreC) + 20 * coreC + 20 ≤
        ((pSt.add (pM.mul (PolyBound.const (5 * coreC)))).add
          (PolyBound.const (20 * coreC + 20))).eval n := by
      rw [Nat.max_self]
      have h1 := poly_add (poly_add (le_refl (pSt.eval n))
        (poly_mul (PolyBound.le_eval_max_right (lenPoly tL.toFunc) (lenPoly t.toFunc) n)
          (poly_const (5 * coreC) n))) (poly_const (20 * coreC + 20) n)
      dsimp only [pM]; generalize coreC = C at h1 ⊢; omega
    by_cases hr : r < wMid
    · have hrC : r < (lenPoly (.cond : PV1Func false 3)).eval wMid := by rw [hCLen]; omega
      let d1 : EF0 hyps' (fregeIff (vecPadF (termOutOf spEq.2.2.1) r)
          (muxF (vecDisjF hs0 wMid) (vecPadF (termOutOf (spL.2.1 ⟨1, by decide⟩)) r)
            (argVecF (compInFOf spL) ⟨2, by decide⟩ ⟨r, hr⟩)))
          ((wMid + 6) * (75 * coreC)) :=
        EF0.retype _ (spC ⟨r, hrC⟩) (congrArg₂ fregeIff
          (by rw [hOuter]; dsimp only [vecPadF]; rw [dite_eq_left hrC])
          (by
            rw [dite_eq_left hr]
            exact congrArg (fun x => muxF (vecDisjF hs0 wMid) x
              (argVecF (compInFOf spL) ⟨2, by decide⟩ ⟨r, hr⟩)) (by
                dsimp only [compInFOf, termOutOf, termOutF]; rw [argVecF_packVecsF])))
      let d3 := EF0.iffTrans (EF0.iffTrans d1 (EF0.muxTrue _ _ dNzC)) hTSame
      refine EF0.le ?_ d3
      have hA := poly_mul (poly_add (le_refl wMid) (poly_const 6 n)) (poly_const (75 * coreC) n)
      have htot := poly_add (poly_add hA (le_refl (pNzC.eval n)))
        (le_refl (((pSt.add (pM.mul (PolyBound.const (5 * coreC)))).add
          (PolyBound.const (20 * coreC + 20))).eval n))
      dsimp only [pBit, pSt] at hTSameP htot ⊢; generalize coreC = C at hTSameP hA htot ⊢; omega
    · have hge : wMid ≤ r := Nat.le_of_not_lt hr
      have hgeT : (lenPoly t.toFunc).eval n ≤ r := Nat.le_trans htLen hge
      by_cases hrC : r < (lenPoly (.cond : PV1Func false 3)).eval wMid
      · let d1 : EF0 hyps' (fregeIff (vecPadF (termOutOf spEq.2.2.1) r)
            (vecPadF (termOutOf spEq.2.2.2.1) r)) ((wMid + 6) * (75 * coreC)) :=
          EF0.retype _ (spC ⟨r, hrC⟩) (congrArg₂ fregeIff
            (by rw [hOuter]; dsimp only [vecPadF]; rw [dite_eq_left hrC])
            ((dite_eq_right hr).trans (vecPadF_eq_falsum _ hgeT).symm))
        refine EF0.le ?_ d1
        exact poly_add_left (poly_add_left (poly_mul (poly_add (le_refl wMid) (poly_const 6 n))
          (poly_const (75 * coreC) n)))
      · refine EF0.le ?_ (EF0.retype _ (EF0.iffRefl hyps' FregeFormula.falsum)
          (congrArg₂ fregeIff
            (hOuter.trans (vecPadF_eq_falsum _ (Nat.le_of_not_lt hrC))).symm
            (vecPadF_eq_falsum _ hgeT).symm))
        have h1 := poly_const (20 * coreC + 20) n
        have h2 := poly_add_right (p := pSt.add (pM.mul (PolyBound.const (5 * coreC)))) h1
        have h3 := poly_add_right
          (p := ((pW.add (PolyBound.const 6)).mul (PolyBound.const (75 * coreC))).add pNzC) h2
        dsimp only [pBit] at h3 ⊢; generalize coreC = C at h3 ⊢; omega
  let dRhs : EF0 hyps' (qfOutOf spImpl.2.2.2.1) (pRhs.eval n) :=
    EF0.le (by
      have hm := poly_max (le_refl ((lenPoly tL.toFunc).eval n))
        (le_refl ((lenPoly t.toFunc).eval n))
      have h1 := poly_add (poly_mul hm (poly_add (le_refl (pBit.eval n))
        (poly_const (4 * coreC) n))) (poly_const coreC n)
      have h2 := poly_add (poly_mul (poly_add hm (poly_const 1 n)) (poly_const (130 * coreC) n))
        (poly_const (coreC + 2) n)
      have htot := poly_add h1 h2
      dsimp only [pRhs, pM] at htot ⊢; generalize coreC = C at htot ⊢; omega)
      (EF0.iffMPR spEq.2.2.2.2 (EF0.vecEqFormula_of_padEq hBit))
  refine ef0_le_poly ?_ (EF0.iffMPR spImpl.2.2.2.2 (EF0.deduct dRhs))
  have htot := poly_add (poly_mul (poly_const 5 n) (le_refl (pRhs.eval n)))
    (poly_const (51 * coreC + 2) n)
  dsimp only [pTot] at htot ⊢; generalize coreC = C at htot ⊢; omega

/-- **Uniform Polynomial-Size `EF0` Proofs of All 14 Pure `PV₁` Defining Equations
(`ef_pv1EqAx`, `[propext, Quot.sound]`):**
every Cobham defining equation `φ` derived by `PV1EqAx false ctx φ` admits an explicit polynomial
bound `P` and extension-free `EF0` derivation of `qfOutF n φ` under any valid `HasGates`
instantiation at bit-width `n`. -/
theorem ef_pv1EqAx {ctx : ℕ} {φ : PV1QFFormula false ctx} (hax : PV1EqAx false ctx φ) :
    ∃ P : PolyBound, ∀ {M : ℕ} (n : ℕ) {hyps : List (FregeFormula M)}
      {inF inNeg : Fin (ctx * n) → FregeFormula M} {g : ℕ → FregeFormula M},
      HasGates hyps (qfCircuit n φ).gates inF inNeg g →
      Nonempty (EF0 hyps (qfOutF n φ inF inNeg g) (P.eval n)) := by
  cases hax with
  | zeroAx args =>
      rename_i k
      let tL : PV1Term false ctx := .app (.zero k) args
      let tR : PV1Term false ctx := zeroTerm
      let pM := (lenPoly tL.toFunc).max (lenPoly tR.toFunc)
      let pTot := ((pM.mul (PolyBound.const (5 * coreC))).add (PolyBound.const coreC)).add
        (((pM.add (PolyBound.const 1)).mul (PolyBound.const (130 * coreC))).add
          (PolyBound.const (coreC + 2)))
      refine ⟨pTot, fun {M} n {hyps inF inNeg g} hQF => ?_⟩
      let spEq := qfCircuit_hasGates n (.eq tL tR) hQF
      let spL := pv1FuncCircuit_hasGates (.comp (.zero k) (fun i => (args i).toFunc)) n spEq.2.2.1
      let wMid := (maxPolyFin fun i => lenPoly (args i).toFunc).eval n
      let hzL := (pv1FuncCircuit_hasGates (.zero k) wMid spL.2.2.1).down
      have hLBot : ∀ r : ℕ, vecPadF (termOutOf spEq.2.2.1) r = FregeFormula.falsum := fun r => by
        have hOut := (lenPoly (.zero k : PV1Func false k)).le_eval_comp
          (maxPolyFin fun i => lenPoly (args i).toFunc) n
        dsimp only [termOutOf, termOutF, tL, PV1Term.toFunc]
        rw [vecPadF_eq_of_eq_pad _ _ spL.2.2.2 hOut r]
        by_cases hr : r < (lenPoly (.zero k : PV1Func false k)).eval wMid
        · dsimp only [vecPadF]; rw [dite_eq_left hr]; exact hzL ⟨r, hr⟩
        · exact vecPadF_eq_falsum _ (Nat.le_of_not_lt hr)
      let dVec := EF0.vecEqFormula_of_padEq (u := termOutOf spEq.2.2.1)
        (v := termOutOf spEq.2.2.2.1) (B := coreC) (fun r _ =>
          EF0.retype _ (EF0.iffRefl hyps FregeFormula.falsum)
            (by rw [hLBot r]; exact congrArg (fregeIff _) (zeroTerm_padBot n spEq.2.2.2.1 r).symm))
      refine ef0_le_poly ?_ (EF0.iffMPR spEq.2.2.2.2 dVec)
      have hm := poly_max (le_refl ((lenPoly tL.toFunc).eval n))
        (le_refl ((lenPoly tR.toFunc).eval n))
      have h1 := poly_add (poly_mul hm (poly_const (5 * coreC) n)) (poly_const coreC n)
      have h2 := poly_add (poly_mul (poly_add hm (poly_const 1 n)) (poly_const (130 * coreC) n))
        (poly_const (coreC + 2) n)
      have htot := poly_add h1 h2
      dsimp only [pTot, pM] at htot ⊢
      have e5 : coreC + 4 * coreC = 5 * coreC := by omega
      rw [e5]; generalize coreC = C at htot ⊢; omega
  | projAx i args =>
      rename_i k
      let tL : PV1Term false ctx := .app (.proj i) args
      let tR : PV1Term false ctx := args i
      let pM := (lenPoly tL.toFunc).max (lenPoly tR.toFunc)
      let pS := funcSamePoly (args i).toFunc
      let pTot := ((pM.mul ((pS.add (pM.mul (PolyBound.const (5 * coreC)))).add
        (PolyBound.const (5 * coreC + 5)))).add (PolyBound.const coreC)).add
        (((pM.add (PolyBound.const 1)).mul (PolyBound.const (130 * coreC))).add
          (PolyBound.const (coreC + 2)))
      refine ⟨pTot, fun {M} n {hyps inF inNeg g} hQF => ?_⟩
      let spEq := qfCircuit_hasGates n (.eq tL tR) hQF
      let spL := pv1FuncCircuit_hasGates (.comp (.proj i) (fun j => (args j).toFunc)) n spEq.2.2.1
      let wMid := (maxPolyFin fun j => lenPoly (args j).toFunc).eval n
      let hpL := (pv1FuncCircuit_hasGates (.proj i) wMid spL.2.2.1).down
      have hOut := (lenPoly (.proj i : PV1Func false k)).le_eval_comp
        (maxPolyFin fun j => lenPoly (args j).toFunc) n
      have hProjLen : (lenPoly (.proj i : PV1Func false k)).eval wMid = wMid + 1 := by
        simp only [lenPoly, PolyBound.eval_id]
      have hiLe : (lenPoly (args i).toFunc).eval n ≤ wMid :=
        le_eval_maxPolyFin (fun j => lenPoly (args j).toFunc) i n
      let dSame := ef_func_same_inputs (args i).toFunc n (spL.2.1 i) spEq.2.2.2.1
      let dAl := efAlignedVecEqCongr (b₁ := termOutOf spEq.2.2.1) (b₂ := termOutOf spEq.2.2.2.1)
        dSame
        (fun r => by
          dsimp only [termOutOf, termOutF, tL, PV1Term.toFunc]
          rw [vecPadF_eq_of_eq_pad _ _ spL.2.2.2 hOut r]
          rw [vecPadF_eq_of_eq_pad _ _ hpL (by rw [hProjLen]; omega) r]
          rw [argVecF_packVecsF_fun]
          exact vecPadF_eq_of_eq_pad _ _ (fun _ => rfl) hiLe r)
        (fun _ => rfl)
      refine ef0_le_poly ?_ (EF0.iffMPR spEq.2.2.2.2 dAl)
      have hm := poly_max (le_refl ((lenPoly tL.toFunc).eval n))
        (le_refl ((lenPoly tR.toFunc).eval n))
      have hri : (lenPoly tR.toFunc).eval n ≤ pM.eval n := PolyBound.le_eval_max_right _ _ n
      rw [Nat.max_self]
      have h1 := poly_add (poly_mul hm (poly_add (poly_add (le_refl (pS.eval n))
          (poly_mul hri (poly_const (5 * coreC) n))) (poly_const (5 * coreC + 5) n)))
          (poly_const coreC n)
      have h2 := poly_add (poly_mul (poly_add hm (poly_const 1 n)) (poly_const (130 * coreC) n))
        (poly_const (coreC + 2) n)
      have htot := poly_add h1 h2
      rw [Nat.add_assoc _ (5 * coreC) 5]
      dsimp only [pTot, pM, pS, tR] at htot ⊢; generalize coreC = C at htot ⊢; omega
  | halfS0 t =>
      let tL : PV1Term false ctx := halfTerm (s0Term t)
      let pM := (lenPoly tL.toFunc).max (lenPoly t.toFunc)
      let pS := funcSamePoly t.toFunc
      let pTot := ((pM.mul ((pS.add (pM.mul (PolyBound.const (5 * coreC)))).add
        (PolyBound.const (5 * coreC + 5)))).add (PolyBound.const coreC)).add
        (((pM.add (PolyBound.const 1)).mul (PolyBound.const (130 * coreC))).add
          (PolyBound.const (coreC + 2)))
      refine ⟨pTot, fun {M} n {hyps inF inNeg g} hQF => ?_⟩
      let spEq := qfCircuit_hasGates n (.eq tL t) hQF
      let spH := pv1FuncCircuit_hasGates (.comp .half (fun _ : Fin 1 => (s0Term t).toFunc)) n
        spEq.2.2.1
      let spS0 := pv1FuncCircuit_hasGates (.comp .s0 (fun _ : Fin 1 => t.toFunc)) n
        (spH.2.1 ⟨0, Nat.one_pos⟩)
      let hHp := halfTerm_pad n (s0Term t) spEq.2.2.1
      let hS0p := s0Term_pad n t (spH.2.1 ⟨0, Nat.one_pos⟩)
      let dSame := ef_func_same_inputs t.toFunc n (spS0.2.1 ⟨0, Nat.one_pos⟩) spEq.2.2.2.1
      let dAl := efAlignedVecEqCongr (b₁ := termOutOf spEq.2.2.1) (b₂ := termOutOf spEq.2.2.2.1)
        dSame (fun r => by dsimp only [termOutOf]; rw [hHp r, hS0p.2 r]; rfl) (fun _ => rfl)
      refine ef0_le_poly ?_ (EF0.iffMPR spEq.2.2.2.2 dAl)
      have hm := poly_max (le_refl ((lenPoly tL.toFunc).eval n))
        (le_refl ((lenPoly t.toFunc).eval n))
      have hri : (lenPoly t.toFunc).eval n ≤ pM.eval n := PolyBound.le_eval_max_right _ _ n
      rw [Nat.max_self]
      have h1 := poly_add (poly_mul hm (poly_add (poly_add (le_refl (pS.eval n))
          (poly_mul hri (poly_const (5 * coreC) n))) (poly_const (5 * coreC + 5) n)))
          (poly_const coreC n)
      have h2 := poly_add (poly_mul (poly_add hm (poly_const 1 n)) (poly_const (130 * coreC) n))
        (poly_const (coreC + 2) n)
      have htot := poly_add h1 h2
      rw [Nat.add_assoc _ (5 * coreC) 5]
      dsimp only [pTot, pM, pS] at htot ⊢; generalize coreC = C at htot ⊢; omega
  | halfS1 t =>
      let tL : PV1Term false ctx := halfTerm (s1Term t)
      let pM := (lenPoly tL.toFunc).max (lenPoly t.toFunc)
      let pS := funcSamePoly t.toFunc
      let pTot := ((pM.mul ((pS.add (pM.mul (PolyBound.const (5 * coreC)))).add
        (PolyBound.const (5 * coreC + 5)))).add (PolyBound.const coreC)).add
        (((pM.add (PolyBound.const 1)).mul (PolyBound.const (130 * coreC))).add
          (PolyBound.const (coreC + 2)))
      refine ⟨pTot, fun {M} n {hyps inF inNeg g} hQF => ?_⟩
      let spEq := qfCircuit_hasGates n (.eq tL t) hQF
      let spH := pv1FuncCircuit_hasGates (.comp .half (fun _ : Fin 1 => (s1Term t).toFunc)) n
        spEq.2.2.1
      let spS1 := pv1FuncCircuit_hasGates (.comp .s1 (fun _ : Fin 1 => t.toFunc)) n
        (spH.2.1 ⟨0, Nat.one_pos⟩)
      let hHp := halfTerm_pad n (s1Term t) spEq.2.2.1
      let hS1p := s1Term_pad n t (spH.2.1 ⟨0, Nat.one_pos⟩)
      let dSame := ef_func_same_inputs t.toFunc n (spS1.2.1 ⟨0, Nat.one_pos⟩) spEq.2.2.2.1
      let dAl := efAlignedVecEqCongr (b₁ := termOutOf spEq.2.2.1) (b₂ := termOutOf spEq.2.2.2.1)
        dSame (fun r => by dsimp only [termOutOf]; rw [hHp r, hS1p.2 r]; rfl) (fun _ => rfl)
      refine ef0_le_poly ?_ (EF0.iffMPR spEq.2.2.2.2 dAl)
      have hm := poly_max (le_refl ((lenPoly tL.toFunc).eval n))
        (le_refl ((lenPoly t.toFunc).eval n))
      have hri : (lenPoly t.toFunc).eval n ≤ pM.eval n := PolyBound.le_eval_max_right _ _ n
      rw [Nat.max_self]
      have h1 := poly_add (poly_mul hm (poly_add (poly_add (le_refl (pS.eval n))
          (poly_mul hri (poly_const (5 * coreC) n))) (poly_const (5 * coreC + 5) n)))
          (poly_const coreC n)
      have h2 := poly_add (poly_mul (poly_add hm (poly_const 1 n)) (poly_const (130 * coreC) n))
        (poly_const (coreC + 2) n)
      have htot := poly_add h1 h2
      rw [Nat.add_assoc _ (5 * coreC) 5]
      dsimp only [pTot, pM, pS] at htot ⊢; generalize coreC = C at htot ⊢; omega
  | condZero t e => exact ef_pv1EqAx_condZero t e
  | condNz c t e => exact ef_pv1EqAx_condNz c t e
  | eqBTrue t₁ t₂ => exact ef_pv1EqAx_eqBTrue t₁ t₂
  | eqBFalse t₁ t₂ => exact ef_pv1EqAx_eqBFalse t₁ t₂
  | leBTrue t₁ t₂ => exact ef_pv1EqAx_leBTrue t₁ t₂
  | leBFalse t₁ t₂ => exact ef_pv1EqAx_leBFalse t₁ t₂
  | compAx gF hsF args => exact ef_pv1EqAx_compAx gF hsF args
  | lrnBase base step0 step1 bound ys => exact ef_pv1EqAx_lrnBase base step0 step1 bound ys
  | lrnStepEven base step0 step1 bound x ys =>
      exact ef_pv1EqAx_lrnStep false base step0 step1 bound x ys
  | lrnStepOdd base step0 step1 bound x ys =>
      exact ef_pv1EqAx_lrnStep true base step0 step1 bound x ys
  | oracleFDom hb _ _ => cases hb
  | oracleGDom hb _ _ => cases hb

end PV1Axioms

end PNP.PV1ToExtendedFregeEqAxioms
